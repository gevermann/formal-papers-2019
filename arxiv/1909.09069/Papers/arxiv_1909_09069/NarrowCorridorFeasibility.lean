module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amin Talaeizadeh, Duarte Antunes, Hossein Nejat Pishkenari, and Aria Alasty, "Optimal-time
Quadcopter Descent Trajectories Avoiding the Vortex Ring and Autorotation States", arXiv:1909.09069
(v1), https://arxiv.org/abs/1909.09069v1. Original paper copyright (c) 2019 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
models, definitions, theorems, and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_1909_09069.PlanarManeuvers

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Constructive Narrow-Corridor 5 m Feasibility and Table 1–2 Infimal Time Hierarchy

This module constructs an explicit 50-cycle piecewise-`C¹` VRS-safe 5 m descent trajectory
inside the narrowest horizontal corridor `table2NarrowBounds` (`Y ∈ [-2, 2]`, Section IV-B, Table 2)
and derives the unconditional infimal-time inequalities ordering all six Table 1 and Table 2 regimes
of Talaeizadeh, Antunes, Nejat Pishkenari, and Alasty, *Optimal-time Quadcopter Descent
Trajectories Avoiding the Vortex Ring and Autorotation States* (`arXiv:1909.09069v1`).

## Main declarations

* `Papers.arxiv_1909_09069.exists_feasible_fiveMeter_narrow`: constructive 50-cycle piecewise-`C¹`
  5 m hover-to-hover zig-zag trajectory inside `table2NarrowBounds` (`Y ∈ [-2, 2]`), proving joint
  intended-domain non-vacuity for every regime in Tables 1 and 2.
* `Papers.arxiv_1909_09069.infPlanarDescentTime_table2Medium_le_narrow`,
  `Papers.arxiv_1909_09069.infPlanarDescentTime_table2Wide_le_medium`,
  `Papers.arxiv_1909_09069.infPlanarDescentTime_table1_le_wide`,
  `Papers.arxiv_1909_09069.infPlanarDescentTime_table1_freeY_le_fixedY`,
  `Papers.arxiv_1909_09069.infPlanarDescentTime_table2FlipFixedY_le_table1`,
  `Papers.arxiv_1909_09069.infPlanarDescentTime_table2FlipFreeY_le_table2FlipFixedY`: infimal-time
  monotonicity across the six Table 1 and Table 2 bounds and terminal conditions.

## Source correspondence

* Section IV-B (`\label{sec:2Danal}`), Table 1 (`\label{table:ICBound}`), Table 2
  (`\label{table:review}`), and lines 600–678: all declarations in this module.
-/

@[expose] public section

namespace Papers.arxiv_1909_09069

open MeasureTheory Set

noncomputable section

private lemma vrsSlope_gt_three_tenths : (0.3 : ℝ) < vrsSlope := by
  have hlt := Real.lt_tan vrsCriticalAngle_pos
    (by linarith [vrsCriticalAngle_lt_pi_div_four, Real.pi_pos])
  rw [← vrsSlope_def] at hlt
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have hlow : (0.3 : ℝ) < vrsCriticalAngle := by
    rw [vrsCriticalAngle_eq_pi_div_nine]
    linarith
  linarith

-- Elementary phase builder on `[0, τ]` with constant roll rate `ω₀` and `f_coll = g / cos φ`
-- when `V_Z ≡ 0` and `Z ≡ z₀`: `V̇_Y = g tan φ`, `V̇_Z = 0`, `φ̇ = ω₀`.
-- Starting from `(y₀, vy₀, z₀, 0, phi₀)`.
private lemma rollSpinPhase_feasible (y₀ vy₀ z₀ phi₀ omega₀ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hcos_pos : ∀ t ∈ Icc 0 τ, 0 < Real.cos (phi₀ + omega₀ * t))
    (hcos_ge : ∀ t ∈ Icc 0 τ, standardGravity / 20 ≤ Real.cos (phi₀ + omega₀ * t))
    (homega : |omega₀| ≤ 1)
    (hyBounds : ∀ t ∈ Icc 0 τ,
      -2 ≤ y₀ + ∫ u in (0 : ℝ)..t,
        (vy₀ + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (phi₀ + omega₀ * v)) ∧
      y₀ + ∫ u in (0 : ℝ)..t,
        (vy₀ + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (phi₀ + omega₀ * v)) ≤ 2 ∧
      -10 ≤ vy₀ + ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (phi₀ + omega₀ * u) ∧
      vy₀ + ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (phi₀ + omega₀ * u) ≤ 10)
    (hz : -15 ≤ z₀ ∧ z₀ ≤ 15)
    (hphi : ∀ t ∈ Icc 0 τ,
      -(Real.pi / 3) ≤ phi₀ + omega₀ * t ∧ phi₀ + omega₀ * t ≤ Real.pi / 3)
    (hvrs : ∀ t ∈ Icc 0 τ,
      -Real.sin (phi₀ + omega₀ * t) *
        (vy₀ + ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (phi₀ + omega₀ * u)) ≤
        |Real.cos (phi₀ + omega₀ * t) *
          (vy₀ + ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (phi₀ + omega₀ * u))| *
          vrsSlope) :
    let vy : ℝ → ℝ := fun s ↦
      vy₀ + ∫ u in (0 : ℝ)..s, standardGravity * Real.tan (phi₀ + omega₀ * u)
    let y : ℝ → ℝ := fun s ↦ y₀ + ∫ u in (0 : ℝ)..s, vy u
    let S : ℝ → PlanarState := fun t ↦ mkPlanarState (y t) (vy t) z₀ 0 (phi₀ + omega₀ * t)
    let U : ℝ → PlanarControl :=
      fun t ↦ mkPlanarControl (standardGravity / Real.cos (phi₀ + omega₀ * t)) omega₀
    IsFeasiblePlanarDescentProcess standardGravity table2NarrowBounds
      (mkPlanarState y₀ vy₀ z₀ 0 phi₀) τ S U := by
  intro vy y S U
  have hcos_ne : ∀ t ∈ Icc 0 τ, Real.cos (phi₀ + omega₀ * t) ≠ 0 :=
    fun t ht ↦ (hcos_pos t ht).ne'
  have hcont_arg : Continuous (fun u : ℝ ↦ phi₀ + omega₀ * u) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hcont_tan : ContinuousOn (fun u ↦ standardGravity * Real.tan (phi₀ + omega₀ * u))
      (Icc 0 τ) := by
    have htan_div :
        (fun u ↦ standardGravity * Real.tan (phi₀ + omega₀ * u)) =
          fun u ↦ standardGravity *
            (Real.sin (phi₀ + omega₀ * u) / Real.cos (phi₀ + omega₀ * u)) := by
      funext u
      rw [Real.tan_eq_sin_div_cos]
    rw [htan_div]
    refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ hcos_ne)
    · exact Real.continuous_sin.comp_continuousOn hcont_arg.continuousOn
    · exact Real.continuous_cos.comp_continuousOn hcont_arg.continuousOn
  have hint_tan_sub : ∀ s ∈ Icc 0 τ,
      IntervalIntegrable (fun u ↦ standardGravity * Real.tan (phi₀ + omega₀ * u)) volume 0 s :=
    fun s hs ↦ (hcont_tan.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
  have hcont_vy : ContinuousOn vy (Icc 0 τ) := by
    have hint_τ : IntervalIntegrable (fun u ↦ standardGravity * Real.tan (phi₀ + omega₀ * u))
        volume 0 τ :=
      hcont_tan.intervalIntegrable_of_Icc hτ
    have hc := intervalIntegral.continuousOn_primitive_interval' hint_τ left_mem_uIcc
    rw [uIcc_of_le hτ] at hc
    exact continuousOn_const.add hc
  have hcont_y : ContinuousOn y (Icc 0 τ) := by
    have hint_vy_τ : IntervalIntegrable vy volume 0 τ := hcont_vy.intervalIntegrable_of_Icc hτ
    have hc := intervalIntegral.continuousOn_primitive_interval' hint_vy_τ left_mem_uIcc
    rw [uIcc_of_le hτ] at hc
    exact continuousOn_const.add hc
  have hcont_S : ContinuousOn S (Icc 0 τ) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.continuous.comp_continuousOn
      ?_
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · simpa [S] using hcont_y
    · simpa [S] using hcont_vy
    · simpa [S] using continuousOn_const
    · simpa [S] using continuousOn_const
    · simpa [S] using hcont_arg.continuousOn
  have hdyn_cont : ContinuousOn (fun t ↦ planarDynamics standardGravity (S t) (U t))
      (Icc 0 τ) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.continuous.comp_continuousOn
      ?_
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · simpa [planarDynamics_def, S] using hcont_vy
    · have htan : ContinuousOn (fun t ↦ standardGravity * Real.sin (phi₀ + omega₀ * t) /
          Real.cos (phi₀ + omega₀ * t)) (Icc 0 τ) := by
        refine (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn
          hcont_arg.continuousOn)).div
          (Real.continuous_cos.comp_continuousOn hcont_arg.continuousOn) hcos_ne
      refine htan.congr fun t _ ↦ ?_
      simp [S, U, div_mul_eq_mul_div]
    · exact continuousOn_const.congr fun t _ ↦ rfl
    · refine (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 τ)).congr
        fun t ht ↦ ?_
      have hne := hcos_ne t ht
      change -(standardGravity / Real.cos (phi₀ + omega₀ * t)) *
        Real.cos (phi₀ + omega₀ * t) + standardGravity = 0
      field_simp
      ring
    · simpa [planarDynamics_def, U] using continuousOn_const
  refine ⟨hτ, ⟨?_, hcont_S, ?_, hdyn_cont.intervalIntegrable_of_Icc hτ,
      by simp [planarRunningCost_def, intervalIntegrable_const], ∅, fun t ht ↦ ?_⟩,
      fun t ht ↦ ?_⟩
  · ext i
    fin_cases i <;> simp [S, y, vy]
  · intro t ht
    have hc_pos := hcos_pos t ht
    have hf_le : standardGravity / Real.cos (phi₀ + omega₀ * t) ≤ 20 := by
      rw [div_le_iff₀ hc_pos]
      have := hcos_ge t ht
      linarith
    rw [PlanarBounds.mem_admissibleControlSet_iff, PlanarBounds.admitsControl_iff,
      table2NarrowBounds_def, table1Bounds_def]
    simp only [mkPlanarControl_collectiveAccel, mkPlanarControl_rollRate, U]
    rw [abs_le] at homega
    have hf_ge : -20 ≤ standardGravity / Real.cos (phi₀ + omega₀ * t) := by
      have hnn : 0 ≤ standardGravity / Real.cos (phi₀ + omega₀ * t) :=
        div_nonneg standardGravity_pos.le hc_pos.le
      linarith
    exact ⟨hf_ge, hf_le, homega.1, homega.2⟩
  · have ht_Ioo : t ∈ Ioo 0 τ := ht.1
    have hmem_nhds : Icc 0 τ ∈ nhds t := Icc_mem_nhds ht_Ioo.1 ht_Ioo.2
    have hvy_deriv : HasDerivAt vy (standardGravity * Real.tan (phi₀ + omega₀ * t)) t := by
      have hcont_nhds : ContinuousAt (fun u ↦ standardGravity * Real.tan (phi₀ + omega₀ * u)) t :=
        hcont_tan.continuousAt hmem_nhds
      have hmeas : StronglyMeasurableAtFilter
          (fun u ↦ standardGravity * Real.tan (phi₀ + omega₀ * u)) (nhds t) volume :=
        (hcont_tan.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht_Ioo
      have hint_sub := hint_tan_sub t (Ioo_subset_Icc_self ht_Ioo)
      exact (intervalIntegral.integral_hasDerivAt_right hint_sub hmeas hcont_nhds).const_add vy₀
    have hy_deriv : HasDerivAt y (vy t) t := by
      have hcont_vy_t : ContinuousAt vy t := hcont_vy.continuousAt hmem_nhds
      have hint_vy_t : IntervalIntegrable vy volume 0 t :=
        (hcont_vy.mono (Icc_subset_Icc_right ht_Ioo.2.le)).intervalIntegrable_of_Icc ht_Ioo.1.le
      have hmeas_vy : StronglyMeasurableAtFilter vy (nhds t) volume :=
        (hcont_vy.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht_Ioo
      exact (intervalIntegral.integral_hasDerivAt_right hint_vy_t hmeas_vy hcont_vy_t).const_add y₀
    have hphi_deriv : HasDerivAt (fun s ↦ phi₀ + omega₀ * s) omega₀ t := by
      have hd := ((hasDerivAt_id t).const_mul omega₀).const_add phi₀
      simpa using hd
    have hstate_deriv := hasDerivAt_mkPlanarState hy_deriv hvy_deriv (hasDerivAt_const t z₀)
      (hasDerivAt_const t 0) hphi_deriv
    have heq_dyn : mkPlanarState (vy t) (standardGravity * Real.tan (phi₀ + omega₀ * t)) 0 0
        omega₀ = planarDynamics standardGravity (S t) (U t) := by
      have hne := hcos_ne t (Ioo_subset_Icc_self ht_Ioo)
      ext i
      fin_cases i <;> simp [S, U, planarDynamics_def, Real.tan_eq_sin_div_cos]
      · field_simp
      · field_simp
        ring
    have heq_dyn' : planarDynamics standardGravity (S t) (U t) =
        mkPlanarState (vy t) (standardGravity * Real.tan (phi₀ + omega₀ * t)) 0 0 omega₀ :=
      heq_dyn.symm
    change HasDerivAt S (planarDynamics standardGravity (S t) (U t)) t
    rw [heq_dyn']
    exact hstate_deriv
  · rcases hyBounds t ht with ⟨hy1, hy2, hvy1, hvy2⟩
    rcases hphi t ht with ⟨hp1, hp2⟩
    refine ⟨?_, ?_⟩
    · rw [PlanarBounds.admitsState_iff, table2NarrowBounds_def, table1Bounds_def,
        PlanarBounds.admitsRoll_some]
      refine ⟨hy1, hy2, hvy1, hvy2, hz.1, hz.2, ?_, ?_, hp1, hp2⟩ <;>
        simp [S]
    · rw [isPlanarVRSSafe_iff]
      simpa [S, vy] using hvrs t ht

-- Elementary phase builder at level roll `φ ≡ 0` with constant `V_Y ≡ v₀` and piecewise constant
-- `V̇_Z = a_z` (`f_coll = g - a_z`, `ω_x = 0`): `y(t) = y₀ + v₀ t`, `vy(t) = v₀`,
-- `z(t) = z₀ + vz₀ t + (1/2) a_z t²`, `vz(t) = vz₀ + a_z t`, `φ = 0`.
private lemma levelAccelZPhase_feasible (y₀ v₀ z₀ vz₀ az : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hvy : -10 ≤ v₀ ∧ v₀ ≤ 10)
    (hf : -20 ≤ standardGravity - az ∧ standardGravity - az ≤ 20)
    (hyBounds : ∀ t ∈ Icc 0 τ, -2 ≤ y₀ + v₀ * t ∧ y₀ + v₀ * t ≤ 2)
    (hzBounds : ∀ t ∈ Icc 0 τ,
      -15 ≤ z₀ + vz₀ * t + (1 / 2 : ℝ) * az * t ^ 2 ∧
        z₀ + vz₀ * t + (1 / 2 : ℝ) * az * t ^ 2 ≤ 15)
    (hvzBounds : ∀ t ∈ Icc 0 τ, -10 ≤ vz₀ + az * t ∧ vz₀ + az * t ≤ 10)
    (hvrs : ∀ t ∈ Icc 0 τ, vz₀ + az * t ≤ |v₀| * vrsSlope) :
    let S : ℝ → PlanarState := fun t ↦
      mkPlanarState (y₀ + v₀ * t) v₀ (z₀ + vz₀ * t + (1 / 2 : ℝ) * az * t ^ 2)
        (vz₀ + az * t) 0
    let U : ℝ → PlanarControl := fun _ ↦ mkPlanarControl (standardGravity - az) 0
    IsFeasiblePlanarDescentProcess standardGravity table2NarrowBounds
      (mkPlanarState y₀ v₀ z₀ vz₀ 0) τ S U := by
  intro S U
  have hcont_y : Continuous (fun t ↦ y₀ + v₀ * t) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hcont_z : Continuous (fun t ↦ z₀ + vz₀ * t + (1 / 2 : ℝ) * az * t ^ 2) :=
    (continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_pow 2))
  have hcont_vz : Continuous (fun t ↦ vz₀ + az * t) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hcont_S : Continuous S := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.continuous.comp ?_
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · simpa [S] using hcont_y
    · simpa [S] using continuous_const
    · simpa [S] using hcont_z
    · simpa [S] using hcont_vz
    · simpa [S] using continuous_const
  have hcont_dyn : Continuous (fun t ↦ planarDynamics standardGravity (S t) (U t)) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.continuous.comp ?_
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · simpa [planarDynamics_def, S] using continuous_const
    · simpa [planarDynamics_def, S] using continuous_const
    · simpa [planarDynamics_def, S] using hcont_vz
    · simpa [planarDynamics_def, S, U] using continuous_const
    · simpa [planarDynamics_def, S, U] using continuous_const
  refine ⟨hτ, ⟨?_, hcont_S.continuousOn, ?_, hcont_dyn.intervalIntegrable 0 τ,
      by simp [planarRunningCost_def, intervalIntegrable_const], ∅, fun t _ ↦ ?_⟩,
      fun t ht ↦ ?_⟩
  · ext i
    fin_cases i <;> simp [S]
  · intro t _
    rw [PlanarBounds.mem_admissibleControlSet_iff, PlanarBounds.admitsControl_iff,
      table2NarrowBounds_def, table1Bounds_def]
    simp only [U, mkPlanarControl_collectiveAccel, mkPlanarControl_rollRate]
    exact ⟨hf.1, hf.2, by norm_num, by norm_num⟩
  · have hy_d : HasDerivAt (fun s ↦ y₀ + v₀ * s) v₀ t := by
      simpa using ((hasDerivAt_id t).const_mul v₀).const_add y₀
    have hvz_d : HasDerivAt (fun s ↦ vz₀ + az * s) az t := by
      simpa using ((hasDerivAt_id t).const_mul az).const_add vz₀
    have hz_d : HasDerivAt (fun s ↦ z₀ + vz₀ * s + (1 / 2 : ℝ) * az * s ^ 2)
        (vz₀ + az * t) t := by
      have hlin : HasDerivAt (fun s ↦ z₀ + vz₀ * s) vz₀ t := by
        simpa using ((hasDerivAt_id t).const_mul vz₀).const_add z₀
      have hquad : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * az * s ^ 2) (az * t) t := by
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        have hmul := hsq.const_mul ((1 / 2 : ℝ) * az)
        have hval : (1 / 2 : ℝ) * az * (2 * t) = az * t := by ring
        simpa only [hval] using hmul
      exact hlin.add hquad
    have hs_d := hasDerivAt_mkPlanarState hy_d (hasDerivAt_const t v₀) hz_d hvz_d
      (hasDerivAt_const t 0)
    have hdyn_eq : planarDynamics standardGravity (S t) (U t) =
        mkPlanarState v₀ 0 (vz₀ + az * t) az 0 := by
      ext i
      fin_cases i <;> simp [planarDynamics_def, S, U]
    change HasDerivAt S (planarDynamics standardGravity (S t) (U t)) t
    rw [hdyn_eq]
    exact hs_d
  · rcases hyBounds t ht with ⟨hy1, hy2⟩
    rcases hzBounds t ht with ⟨hz1, hz2⟩
    rcases hvzBounds t ht with ⟨hvz1, hvz2⟩
    refine ⟨?_, ?_⟩
    · rw [PlanarBounds.admitsState_iff, table2NarrowBounds_def, table1Bounds_def,
        PlanarBounds.admitsRoll_some]
      simp only [S, mkPlanarState_posY, mkPlanarState_velY, mkPlanarState_posZ,
        mkPlanarState_velZ, mkPlanarState_roll]
      exact ⟨hy1, hy2, hvy.1, hvy.2, hz1, hz2, hvz1, hvz2,
        by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · rw [← mkPlanarState_eta (S t)]
      simp only [S, mkPlanarState_posY, mkPlanarState_velY, mkPlanarState_posZ,
        mkPlanarState_velZ, mkPlanarState_roll, isPlanarVRSSafe_zero_roll_iff]
      exact hvrs t ht

private lemma hcos_band_02 : ∀ θ ∈ Icc (0 : ℝ) 0.2, 0.8 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 := by
  intro θ hθ
  refine ⟨?_, Real.cos_le_one θ⟩
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have hcos_02 : 0.8 ≤ Real.cos 0.2 := by
    have hsq := Real.one_sub_sq_div_two_le_cos (x := (0.2 : ℝ))
    linarith
  have hle : Real.cos 0.2 ≤ Real.cos θ :=
    Real.strictAntiOn_cos.antitoneOn ⟨hθ.1, by linarith [hθ.2]⟩ ⟨by norm_num, by linarith⟩ hθ.2
  linarith

private lemma hcos_band_neg02 : ∀ θ ∈ Icc (-0.2 : ℝ) 0, 0.8 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 := by
  intro θ hθ
  simpa only [Real.cos_neg] using hcos_band_02 (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩

private lemma htan_band_02 : ∀ θ ∈ Icc (0 : ℝ) 0.2,
    0 ≤ Real.tan θ ∧ Real.tan θ ≤ 0.25 ∧ θ ≤ Real.tan θ := by
  intro θ hθ
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have hcos_ge := (hcos_band_02 θ hθ).1
  have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ.1
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2])
  have htan_nn : 0 ≤ Real.tan θ := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg hsin_nn (by linarith)
  have htan_div : Real.tan θ ≤ θ / 0.8 := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_le_div₀ hθ.1 hsin_le (by norm_num) hcos_ge
  have htan_025 : Real.tan θ ≤ 0.25 := by
    have hdiv : θ / 0.8 ≤ 0.25 :=
      (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.8)).mpr (by linarith [hθ.2])
    exact htan_div.trans hdiv
  exact ⟨htan_nn, htan_025, Real.le_tan hθ.1 (by linarith [hθ.2])⟩

private lemma cont_gTan_02 :
    ContinuousOn (fun u : ℝ ↦ standardGravity * Real.tan u) (Icc 0 0.2) := by
  have hfn : (fun u : ℝ ↦ standardGravity * Real.tan u) =
      fun u ↦ standardGravity * (Real.sin u / Real.cos u) := by
    funext u; rw [Real.tan_eq_sin_div_cos]
  rw [hfn]
  exact continuousOn_const.mul (Real.continuous_sin.continuousOn.div
    Real.continuous_cos.continuousOn fun u hu ↦ by linarith [(hcos_band_02 u hu).1])

private lemma hint_gTan_02 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 0.2) :
    IntervalIntegrable (fun u ↦ standardGravity * Real.tan u) volume 0 s :=
  (cont_gTan_02.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1

private def vy₁Const : ℝ := ∫ u in (0 : ℝ)..0.2, standardGravity * Real.tan u

private def y₁Const : ℝ :=
  ∫ u in (0 : ℝ)..0.2, ∫ v in (0 : ℝ)..u, standardGravity * Real.tan v

private lemma vy_int_bounds_02 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 0.2) :
    0 ≤ (∫ u in (0 : ℝ)..t, standardGravity * Real.tan u) ∧
      (∫ u in (0 : ℝ)..t, standardGravity * Real.tan u) ≤ 2.5 * t := by
  refine ⟨intervalIntegral.integral_nonneg ht.1 fun u hu ↦
      mul_nonneg standardGravity_pos.le (htan_band_02 u ⟨hu.1, hu.2.trans ht.2⟩).1, ?_⟩
  have hle : ∫ u in (0 : ℝ)..t, standardGravity * Real.tan u ≤ ∫ _ in (0 : ℝ)..t, (2.5 : ℝ) := by
    refine intervalIntegral.integral_mono_on ht.1 (hint_gTan_02 ht) intervalIntegrable_const
      fun u hu ↦ ?_
    have htb := (htan_band_02 u ⟨hu.1, hu.2.trans ht.2⟩).2.1
    rw [standardGravity_def]
    linarith
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  linarith

private lemma vy₁Const_bounds : 0.19 < vy₁Const ∧ vy₁Const ≤ 0.5 := by
  have hlow_int : ∫ u in (0 : ℝ)..0.2, standardGravity * u ≤ vy₁Const := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 0.2)
      (hint_gTan_02 ⟨by norm_num, le_rfl⟩) fun u hu ↦
        mul_le_mul_of_nonneg_left (htan_band_02 u hu).2.2 standardGravity_pos.le
  have hval : ∫ u in (0 : ℝ)..0.2, standardGravity * u = standardGravity * 0.02 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
  have hup : vy₁Const ≤ 2.5 * 0.2 := (vy_int_bounds_02 ⟨by norm_num, le_rfl⟩).2
  rw [hval, standardGravity_def] at hlow_int
  exact ⟨by linarith, by linarith⟩

private lemma prim_gTan_cont_02 :
    ContinuousOn (fun u ↦ ∫ v in (0 : ℝ)..u, standardGravity * Real.tan v) (Icc 0 0.2) := by
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (hint_gTan_02 ⟨by norm_num, le_rfl⟩) left_mem_uIcc
  rwa [uIcc_of_le (by norm_num)] at hc

private lemma y₁Const_bounds : 0 ≤ y₁Const ∧ y₁Const ≤ 0.1 := by
  have hy_nn : 0 ≤ y₁Const :=
    intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦ (vy_int_bounds_02 hu).1
  have hy_le : y₁Const ≤ 0.1 := by
    have hint_vy : IntervalIntegrable (fun u ↦ ∫ v in (0 : ℝ)..u, standardGravity * Real.tan v)
        volume 0 0.2 := prim_gTan_cont_02.intervalIntegrable_of_Icc (by norm_num)
    have hle := intervalIntegral.integral_mono_on (by norm_num) hint_vy
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0.5 : ℝ)) volume 0 0.2)
      fun u hu ↦ by have hb := (vy_int_bounds_02 hu).2; linarith [hu.2]
    have hconst : ∫ _ in (0 : ℝ)..0.2, (0.5 : ℝ) = 0.1 := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      norm_num
    exact hle.trans hconst.le
  exact ⟨hy_nn, hy_le⟩

private lemma sym_vy_phase2 :
    ∫ u in (0 : ℝ)..0.2, standardGravity * Real.tan (0.2 + (-1 : ℝ) * u) = vy₁Const := by
  have harg : (fun u : ℝ ↦ standardGravity * Real.tan (0.2 + (-1 : ℝ) * u)) =
      fun u ↦ standardGravity * Real.tan (0.2 - u) := by
    funext u; ring_nf
  rw [harg, intervalIntegral.integral_comp_sub_left (fun u ↦ standardGravity * Real.tan u) 0.2]
  norm_num [vy₁Const]

private lemma phase5_tan_integral (t : ℝ) :
    ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (0 + (-1 : ℝ) * u) =
      -(∫ u in (0 : ℝ)..t, standardGravity * Real.tan u) := by
  have hneg : (fun u : ℝ ↦ standardGravity * Real.tan (0 + (-1 : ℝ) * u)) =
      fun u ↦ -(standardGravity * Real.tan u) := by
    funext u; simp [Real.tan_neg]
  rw [hneg, intervalIntegral.integral_neg]

private lemma phase6_tan_integral (t : ℝ) :
    ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (-0.2 + (1 : ℝ) * u) =
      -(∫ u in (0.2 - t)..0.2, standardGravity * Real.tan u) := by
  have hneg : (fun u : ℝ ↦ standardGravity * Real.tan (-0.2 + (1 : ℝ) * u)) =
      fun u ↦ -(standardGravity * Real.tan (0.2 - u)) := by
    funext u
    have : -0.2 + (1 : ℝ) * u = -(0.2 - u) := by ring
    rw [this, Real.tan_neg]; ring
  rw [hneg, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left (fun u ↦ standardGravity * Real.tan u) 0.2]
  ring_nf

private lemma phase12_feasible (z₀ : ℝ) (hz : 0 ≤ z₀ ∧ z₀ ≤ 4.95) :
    ∃ (y₂ : ℝ) (S₁₂ : ℝ → PlanarState) (U₁₂ : ℝ → PlanarControl),
      0 ≤ y₂ ∧ y₂ ≤ 0.3 ∧
      IsFeasiblePlanarDescentProcess standardGravity table2NarrowBounds
        (mkPlanarState 0 0 z₀ 0 0) (0.2 + 0.2) S₁₂ U₁₂ ∧
      (∀ t ∈ Icc 0 (0.2 + 0.2),
        0 ≤ (S₁₂ t).posY ∧ (S₁₂ t).posY ≤ y₂ ∧ (S₁₂ t).posZ = z₀) ∧
      S₁₂ (0.2 + 0.2) = mkPlanarState y₂ (2 * vy₁Const) z₀ 0 0 := by
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have hP1 : IsFeasiblePlanarDescentProcess standardGravity table2NarrowBounds
      (mkPlanarState 0 0 z₀ 0 0) 0.2 _ _ :=
    rollSpinPhase_feasible 0 0 z₀ 0 1 (by norm_num)
      (fun t ht ↦ by simp only [zero_add, one_mul]; linarith [(hcos_band_02 t ht).1])
      (fun t ht ↦ by
        simp only [zero_add, one_mul, standardGravity_def]
        linarith [(hcos_band_02 t ht).1])
      (by norm_num)
      (fun t ht ↦ by
        simp only [zero_add, one_mul]
        have hy_nn :
            0 ≤ ∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..u, standardGravity * Real.tan v :=
          intervalIntegral.integral_nonneg ht.1 fun u hu ↦
            (vy_int_bounds_02 ⟨hu.1, hu.2.trans ht.2⟩).1
        have hy_le :
            (∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..u, standardGravity * Real.tan v) ≤ 2 := by
          have hint_vy :
              IntervalIntegrable (fun u ↦ ∫ v in (0 : ℝ)..u, standardGravity * Real.tan v)
                volume 0 t :=
            (prim_gTan_cont_02.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
          have hle := intervalIntegral.integral_mono_on ht.1 hint_vy
            (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0.5 : ℝ)) volume 0 t)
            fun u hu ↦ by
              have hb := (vy_int_bounds_02 ⟨hu.1, hu.2.trans ht.2⟩).2
              linarith [hu.2, ht.2]
          have h05 : (∫ _ in (0 : ℝ)..t, (0.5 : ℝ)) ≤ 2 := by
            simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            linarith [ht.2]
          exact hle.trans h05
        have hvb := vy_int_bounds_02 ht
        exact ⟨by linarith, hy_le, by linarith, by linarith [ht.2]⟩)
      ⟨by linarith, by linarith⟩
      (fun t ht ↦ by simp only [zero_add, one_mul]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht ↦ by
        simp only [zero_add, one_mul]
        have hsin_nn : 0 ≤ Real.sin t :=
          Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])
        have hvy_nn := (vy_int_bounds_02 ht).1
        have h1 :
            -Real.sin t * (∫ u in (0 : ℝ)..t, standardGravity * Real.tan u) ≤ 0 := by nlinarith
        have h2 :
            0 ≤ |Real.cos t * (∫ u in (0 : ℝ)..t, standardGravity * Real.tan u)| * vrsSlope :=
          mul_nonneg (abs_nonneg _) vrsSlope_pos.le
        exact h1.trans h2)
  have hP1_y : ∀ t ∈ Icc (0 : ℝ) 0.2,
      0 ≤ (0 + ∫ u in (0 : ℝ)..t, (0 + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0 + 1 * v)))
      ∧ (0 + ∫ u in (0 : ℝ)..t, (0 + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0 + 1 * v))) ≤
        y₁Const := by
    intro t ht
    simp only [zero_add, one_mul]
    refine ⟨intervalIntegral.integral_nonneg ht.1 fun u hu ↦
        (vy_int_bounds_02 ⟨hu.1, hu.2.trans ht.2⟩).1, ?_⟩
    have hsplit : y₁Const - ∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..u, standardGravity * Real.tan v =
        ∫ u in t..0.2, ∫ v in (0 : ℝ)..u, standardGravity * Real.tan v := by
      have h1 : IntervalIntegrable (fun u ↦ ∫ v in (0 : ℝ)..u, standardGravity * Real.tan v)
          volume 0 t :=
        (prim_gTan_cont_02.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have h2 : IntervalIntegrable (fun u ↦ ∫ v in (0 : ℝ)..u, standardGravity * Real.tan v)
          volume t 0.2 :=
        (prim_gTan_cont_02.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
      have hy₁_def : ∫ u in (0 : ℝ)..0.2, ∫ v in (0 : ℝ)..u, standardGravity * Real.tan v =
          y₁Const := rfl
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hnn : 0 ≤ ∫ u in t..0.2, ∫ v in (0 : ℝ)..u, standardGravity * Real.tan v :=
      intervalIntegral.integral_nonneg ht.2 fun u hu ↦
        (vy_int_bounds_02 ⟨ht.1.trans hu.1, hu.2⟩).1
    linarith
  have hcont_P2_tan : ContinuousOn
      (fun u ↦ standardGravity * Real.tan (0.2 + (-1 : ℝ) * u)) (Icc 0 0.2) :=
    cont_gTan_02.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hP2_int : ∀ t ∈ Icc (0 : ℝ) 0.2,
      0 ≤ (∫ u in (0 : ℝ)..t, standardGravity * Real.tan (0.2 + (-1 : ℝ) * u)) ∧
        (∫ u in (0 : ℝ)..t, standardGravity * Real.tan (0.2 + (-1 : ℝ) * u)) ≤ 0.5 := by
    intro t ht
    refine ⟨intervalIntegral.integral_nonneg ht.1 fun u hu ↦
        mul_nonneg standardGravity_pos.le
          (htan_band_02 (0.2 + (-1 : ℝ) * u) ⟨by linarith [hu.2, ht.2], by linarith [hu.1]⟩).1,
        ?_⟩
    have hle := intervalIntegral.integral_mono_on ht.1
      ((hcont_P2_tan.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (2.5 : ℝ)) volume 0 t)
      fun u hu ↦ by
        have htb := (htan_band_02 (0.2 + (-1 : ℝ) * u)
          ⟨by linarith [hu.2, ht.2], by linarith [hu.1]⟩).2.1
        rw [standardGravity_def]; linarith
    have hc : ∫ _ in (0 : ℝ)..t, (2.5 : ℝ) ≤ 0.5 := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; linarith [ht.2]
    exact hle.trans hc
  have hcont_P2_vy : ContinuousOn (fun u ↦ vy₁Const +
      ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0.2 + (-1 : ℝ) * v)) (Icc 0 0.2) := by
    have hint_tan2 : IntervalIntegrable
        (fun u ↦ standardGravity * Real.tan (0.2 + (-1 : ℝ) * u)) volume 0 0.2 :=
      hcont_P2_tan.intervalIntegrable_of_Icc (by norm_num)
    have hc := intervalIntegral.continuousOn_primitive_interval' hint_tan2 left_mem_uIcc
    rw [uIcc_of_le (by norm_num)] at hc
    exact continuousOn_const.add hc
  have hP2_y_bounds : ∀ t ∈ Icc (0 : ℝ) 0.2,
      0 ≤ (∫ u in (0 : ℝ)..t,
        (vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0.2 + (-1 : ℝ) * v))) ∧
      (∫ u in (0 : ℝ)..t,
        (vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0.2 + (-1 : ℝ) * v))) ≤ 0.2 := by
    intro t ht
    have hint_vy : IntervalIntegrable (fun u ↦ vy₁Const +
        ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0.2 + (-1 : ℝ) * v)) volume 0 t :=
      (hcont_P2_vy.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    refine ⟨intervalIntegral.integral_nonneg ht.1 fun u hu ↦ ?_, ?_⟩
    · have hi := hP2_int u ⟨hu.1, hu.2.trans ht.2⟩; linarith [vy₁Const_bounds.1]
    · have hle := intervalIntegral.integral_mono_on ht.1 hint_vy
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 t)
        fun u hu ↦ by
          have hi := hP2_int u ⟨hu.1, hu.2.trans ht.2⟩; linarith [vy₁Const_bounds.2]
      have hc : ∫ _ in (0 : ℝ)..t, (1 : ℝ) ≤ 0.2 := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]; exact ht.2
      exact hle.trans hc
  have hP2 : IsFeasiblePlanarDescentProcess standardGravity table2NarrowBounds
      (mkPlanarState y₁Const vy₁Const z₀ 0 0.2) 0.2 _ _ :=
    rollSpinPhase_feasible y₁Const vy₁Const z₀ 0.2 (-1) (by norm_num)
      (fun t ht ↦ by
        have hsub : 0.2 + (-1 : ℝ) * t ∈ Icc 0 0.2 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        linarith [(hcos_band_02 _ hsub).1])
      (fun t ht ↦ by
        have hsub : 0.2 + (-1 : ℝ) * t ∈ Icc 0 0.2 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rw [standardGravity_def]; linarith [(hcos_band_02 _ hsub).1])
      (by norm_num)
      (fun t ht ↦ by
        have hy := hP2_y_bounds t ht
        have hi := hP2_int t ht
        exact ⟨by linarith [y₁Const_bounds.1], by linarith [y₁Const_bounds.2],
          by linarith [vy₁Const_bounds.1], by linarith [vy₁Const_bounds.2]⟩)
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
      (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (fun t ht ↦ by
        have hsub : 0.2 + (-1 : ℝ) * t ∈ Icc 0 0.2 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hsin_nn : 0 ≤ Real.sin (0.2 + (-1 : ℝ) * t) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hsub.1 (by linarith [hsub.2])
        have hi := hP2_int t ht
        have hvy_nn : 0 ≤ vy₁Const +
            ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (0.2 + (-1 : ℝ) * u) := by
          linarith [vy₁Const_bounds.1]
        have h1 : -Real.sin (0.2 + (-1 : ℝ) * t) * (vy₁Const +
            ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (0.2 + (-1 : ℝ) * u)) ≤ 0 := by
          nlinarith
        have h2 : 0 ≤ |Real.cos (0.2 + (-1 : ℝ) * t) * (vy₁Const +
            ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (0.2 + (-1 : ℝ) * u))| *
              vrsSlope := mul_nonneg (abs_nonneg _) vrsSlope_pos.le
        exact h1.trans h2)
  set y₂ : ℝ := y₁Const + ∫ u in (0 : ℝ)..0.2,
    (vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0.2 + (-1 : ℝ) * v))
  have hy₂_bounds : 0 ≤ y₂ ∧ y₂ ≤ 0.3 := by
    have hb := hP2_y_bounds 0.2 ⟨by norm_num, le_rfl⟩
    dsimp [y₂]
    exact ⟨by linarith [y₁Const_bounds.1], by linarith [y₁Const_bounds.2]⟩
  have hP2_y : ∀ t ∈ Icc (0 : ℝ) 0.2,
      y₁Const ≤ y₁Const + ∫ u in (0 : ℝ)..t,
        (vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0.2 + (-1 : ℝ) * v)) ∧
      y₁Const + ∫ u in (0 : ℝ)..t,
        (vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0.2 + (-1 : ℝ) * v)) ≤ y₂ := by
    intro t ht
    refine ⟨by linarith [(hP2_y_bounds t ht).1], ?_⟩
    have hsplit : y₂ - (y₁Const + ∫ u in (0 : ℝ)..t,
        (vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0.2 + (-1 : ℝ) * v))) =
        ∫ u in t..0.2,
          (vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0.2 + (-1 : ℝ) * v)) := by
      have h1 : IntervalIntegrable (fun u ↦ vy₁Const +
          ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0.2 + (-1 : ℝ) * v)) volume 0 t :=
        (hcont_P2_vy.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have h2 : IntervalIntegrable (fun u ↦ vy₁Const +
          ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0.2 + (-1 : ℝ) * v)) volume t 0.2 :=
        (hcont_P2_vy.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
      dsimp [y₂]
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hnn : 0 ≤ ∫ u in t..0.2,
        (vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0.2 + (-1 : ℝ) * v)) :=
      intervalIntegral.integral_nonneg ht.2 fun u hu ↦ by
        have hi := hP2_int u ⟨ht.1.trans hu.1, hu.2⟩; linarith [vy₁Const_bounds.1]
    linarith
  have hP1_end : (fun t ↦ mkPlanarState (0 + ∫ u in (0 : ℝ)..t,
        (0 + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0 + 1 * v)))
      (0 + ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (0 + 1 * u)) z₀ 0 (0 + 1 * t)) 0.2 =
      mkPlanarState y₁Const vy₁Const z₀ 0 0.2 := by
    ext i; fin_cases i <;> simp [y₁Const, vy₁Const]
  have hP2_rw := hP2
  rw [← hP1_end] at hP2_rw
  obtain ⟨hP12, _⟩ := concat_feasiblePlanarDescentProcess hP1 hP2_rw
  have hP12_end_eq :
      (fun t ↦ if t ≤ 0.2 then
        mkPlanarState (0 + ∫ u in (0 : ℝ)..t,
          (0 + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0 + 1 * v)))
          (0 + ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (0 + 1 * u)) z₀ 0 (0 + 1 * t)
      else
        mkPlanarState (y₁Const + ∫ u in (0 : ℝ)..(t - 0.2),
          (vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0.2 + (-1 : ℝ) * v)))
          (vy₁Const + ∫ u in (0 : ℝ)..(t - 0.2), standardGravity * Real.tan (0.2 + (-1 : ℝ) * u))
          z₀ 0 (0.2 + (-1 : ℝ) * (t - 0.2))) (0.2 + 0.2) =
      mkPlanarState y₂ (2 * vy₁Const) z₀ 0 0 := by
    have hgt : ¬ (0.2 + 0.2 : ℝ) ≤ 0.2 := by norm_num
    simp only [hgt, ↓reduceIte]
    have hsub : (0.2 + 0.2 - 0.2 : ℝ) = 0.2 := by ring
    rw [hsub]
    have hvy2 : vy₁Const + ∫ u in (0 : ℝ)..0.2, standardGravity * Real.tan (0.2 + (-1 : ℝ) * u) =
        2 * vy₁Const := by
      rw [sym_vy_phase2]; ring
    refine PlanarState.ext_coords ?_ ?_ rfl rfl ?_
    · rfl
    · simp only [mkPlanarState_velY]
      exact hvy2
    · simp only [mkPlanarState_roll]
      ring
  refine ⟨y₂, _, _, hy₂_bounds.1, hy₂_bounds.2, hP12, ?_, hP12_end_eq⟩
  intro t ht
  split_ifs with h1
  · have hy := hP1_y t ⟨ht.1, h1⟩
    have hy₁_le_y₂ : y₁Const ≤ y₂ := (hP2_y 0.2 ⟨by norm_num, le_rfl⟩).1
    simp only [mkPlanarState_posY, mkPlanarState_posZ]
    exact ⟨hy.1, hy.2.trans hy₁_le_y₂, trivial⟩
  · have hmem : t - 0.2 ∈ Icc (0 : ℝ) 0.2 := ⟨by linarith, by linarith [ht.2]⟩
    have hy := hP2_y (t - 0.2) hmem
    simp only [mkPlanarState_posY, mkPlanarState_posZ]
    exact ⟨y₁Const_bounds.1.trans hy.1, hy.2, trivial⟩

private lemma phase34_feasible (y₂ z₀ : ℝ) (hy₂ : 0 ≤ y₂ ∧ y₂ ≤ 0.3)
    (hz : 0 ≤ z₀ ∧ z₀ ≤ 4.95) :
    ∃ (y₄ : ℝ) (S₃₄ : ℝ → PlanarState) (U₃₄ : ℝ → PlanarControl),
      y₂ ≤ y₄ ∧ y₄ ≤ 1.3 ∧
      IsFeasiblePlanarDescentProcess standardGravity table2NarrowBounds
        (mkPlanarState y₂ (2 * vy₁Const) z₀ 0 0) (0.5 + 0.5) S₃₄ U₃₄ ∧
      (∀ t ∈ Icc 0 (0.5 + 0.5),
        y₂ ≤ (S₃₄ t).posY ∧ (S₃₄ t).posY ≤ y₄ ∧
        z₀ ≤ (S₃₄ t).posZ ∧ (S₃₄ t).posZ ≤ z₀ + 0.05) ∧
      S₃₄ (0.5 + 0.5) = mkPlanarState y₄ (2 * vy₁Const) (z₀ + 0.05) 0 0 := by
  have hv2_vrs : (0.1 : ℝ) ≤ |2 * vy₁Const| * vrsSlope := by
    have habs : |2 * vy₁Const| = 2 * vy₁Const := abs_of_pos (by linarith [vy₁Const_bounds.1])
    rw [habs]
    have hs := vrsSlope_gt_three_tenths
    nlinarith [vy₁Const_bounds.1]
  have hP3 : IsFeasiblePlanarDescentProcess standardGravity table2NarrowBounds
      (mkPlanarState y₂ (2 * vy₁Const) z₀ 0 0) 0.5 _ _ :=
    levelAccelZPhase_feasible y₂ (2 * vy₁Const) z₀ 0 0.2 (by norm_num)
      ⟨by linarith [vy₁Const_bounds.1], by linarith [vy₁Const_bounds.2]⟩
      (by rw [standardGravity_def]; norm_num)
      (fun t ht ↦ by
        have hpos : 0 ≤ 2 * vy₁Const * t := mul_nonneg (by linarith [vy₁Const_bounds.1]) ht.1
        have hup : 2 * vy₁Const * t ≤ 1 * 0.5 :=
          mul_le_mul (by linarith [vy₁Const_bounds.2]) ht.2 ht.1 (by norm_num)
        exact ⟨by linarith [hy₂.1], by linarith [hy₂.2]⟩)
      (fun t ht ↦ by
        have hsq : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ 0.25 := ⟨sq_nonneg t, by nlinarith [ht.1, ht.2]⟩
        exact ⟨by linarith [hz.1, ht.1], by linarith [hz.2, ht.1]⟩)
      (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht ↦ (by linarith [ht.2] : 0 + 0.2 * t ≤ 0.1).trans hv2_vrs)
  set y₃ : ℝ := y₂ + 2 * vy₁Const * 0.5
  have hy₃_bounds : y₂ ≤ y₃ ∧ y₃ ≤ 0.8 := by
    dsimp [y₃]
    exact ⟨by linarith [vy₁Const_bounds.1], by linarith [hy₂.2, vy₁Const_bounds.2]⟩
  have hP4 : IsFeasiblePlanarDescentProcess standardGravity table2NarrowBounds
      (mkPlanarState y₃ (2 * vy₁Const) (z₀ + 0.025) 0.1 0) 0.5 _ _ :=
    levelAccelZPhase_feasible y₃ (2 * vy₁Const) (z₀ + 0.025) 0.1 (-0.2) (by norm_num)
      ⟨by linarith [vy₁Const_bounds.1], by linarith [vy₁Const_bounds.2]⟩
      (by rw [standardGravity_def]; norm_num)
      (fun t ht ↦ by
        have hpos : 0 ≤ 2 * vy₁Const * t := mul_nonneg (by linarith [vy₁Const_bounds.1]) ht.1
        have hup : 2 * vy₁Const * t ≤ 1 * 0.5 :=
          mul_le_mul (by linarith [vy₁Const_bounds.2]) ht.2 ht.1 (by norm_num)
        exact ⟨by linarith [hy₂.1, hy₃_bounds.1], by linarith [hy₃_bounds.2]⟩)
      (fun t ht ↦ by
        have hsq : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ 0.25 := ⟨sq_nonneg t, by nlinarith [ht.1, ht.2]⟩
        exact ⟨by linarith [hz.1, ht.1, ht.2], by linarith [hz.2, ht.1, ht.2]⟩)
      (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (fun t ht ↦ by
        have hle : 0.1 + (-0.2) * t ≤ 0.1 := by linarith [ht.1]
        exact hle.trans hv2_vrs)
  set y₄ : ℝ := y₃ + 2 * vy₁Const * 0.5
  have hy₄_bounds : y₃ ≤ y₄ ∧ y₄ ≤ 1.3 := by
    dsimp [y₄]
    exact ⟨by linarith [vy₁Const_bounds.1], by linarith [hy₃_bounds.2, vy₁Const_bounds.2]⟩
  have hP3_end : mkPlanarState (y₂ + 2 * vy₁Const * 0.5) (2 * vy₁Const)
      (z₀ + 0 * 0.5 + (1 / 2 : ℝ) * 0.2 * 0.5 ^ 2) (0 + 0.2 * 0.5) 0 =
      mkPlanarState y₃ (2 * vy₁Const) (z₀ + 0.025) 0.1 0 := by
    ext i; fin_cases i <;> simp [y₃] <;> norm_num
  have hP4_rw := hP4
  rw [← hP3_end] at hP4_rw
  obtain ⟨hP34, _⟩ := concat_feasiblePlanarDescentProcess hP3 hP4_rw
  have hP34_end_eq :
      (fun t ↦ if t ≤ 0.5 then
        mkPlanarState (y₂ + 2 * vy₁Const * t) (2 * vy₁Const)
          (z₀ + 0 * t + (1 / 2 : ℝ) * 0.2 * t ^ 2) (0 + 0.2 * t) 0
      else
        mkPlanarState (y₃ + 2 * vy₁Const * (t - 0.5)) (2 * vy₁Const)
          (z₀ + 0.025 + 0.1 * (t - 0.5) + (1 / 2 : ℝ) * (-0.2) * (t - 0.5) ^ 2)
          (0.1 + (-0.2) * (t - 0.5)) 0) (0.5 + 0.5) =
      mkPlanarState y₄ (2 * vy₁Const) (z₀ + 0.05) 0 0 := by
    have hgt : ¬ (0.5 + 0.5 : ℝ) ≤ 0.5 := by norm_num
    simp only [hgt, ↓reduceIte]
    refine PlanarState.ext_coords ?_ ?_ ?_ ?_ rfl
    · simp only [mkPlanarState_posY, y₄]
      ring
    · simp only [mkPlanarState_velY]
    · simp only [mkPlanarState_posZ]
      ring
    · simp only [mkPlanarState_velZ]
      ring
  refine ⟨y₄, _, _, hy₃_bounds.1.trans hy₄_bounds.1, hy₄_bounds.2, hP34, ?_, hP34_end_eq⟩
  intro t ht
  split_ifs with h1
  · have hpos : 0 ≤ 2 * vy₁Const * t := mul_nonneg (by linarith [vy₁Const_bounds.1]) ht.1
    have hle_y₃ : 2 * vy₁Const * t ≤ 2 * vy₁Const * 0.5 :=
      mul_le_mul_of_nonneg_left h1 (by linarith [vy₁Const_bounds.1])
    have hsq : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ 0.25 := ⟨sq_nonneg t, by nlinarith [ht.1, h1]⟩
    simp only [mkPlanarState_posY, mkPlanarState_posZ]
    have hy₃_step : y₂ + 2 * vy₁Const * t ≤ y₃ := by dsimp [y₃]; linarith
    exact ⟨by linarith, hy₃_step.trans hy₄_bounds.1,
      by linarith [ht.1], by linarith⟩
  · have hmem : t - 0.5 ∈ Icc (0 : ℝ) 0.5 := ⟨by linarith, by linarith [ht.2]⟩
    have hpos : 0 ≤ 2 * vy₁Const * (t - 0.5) :=
      mul_nonneg (by linarith [vy₁Const_bounds.1]) hmem.1
    have hle_y₄ : 2 * vy₁Const * (t - 0.5) ≤ 2 * vy₁Const * 0.5 :=
      mul_le_mul_of_nonneg_left hmem.2 (by linarith [vy₁Const_bounds.1])
    have hsq : 0 ≤ (t - 0.5) ^ 2 ∧ (t - 0.5) ^ 2 ≤ 0.25 :=
      ⟨sq_nonneg _, by nlinarith [hmem.1, hmem.2]⟩
    have hz_quad : z₀ + 0.025 + 0.1 * (t - 0.5) + (1 / 2 : ℝ) * (-0.2) * (t - 0.5) ^ 2 ≤
        z₀ + 0.05 := by
      nlinarith [sq_nonneg (t - 0.5 - 0.5)]
    simp only [mkPlanarState_posY, mkPlanarState_posZ]
    refine ⟨by linarith [hy₃_bounds.1], by dsimp [y₄]; linarith,
      by linarith, hz_quad⟩

private lemma phase56_feasible (y₄ z₀ : ℝ) (hy₄ : 0 ≤ y₄ ∧ y₄ ≤ 1.3)
    (hz : 0 ≤ z₀ ∧ z₀ ≤ 4.95) :
    ∃ (yHalf : ℝ) (S₅₆ : ℝ → PlanarState) (U₅₆ : ℝ → PlanarControl),
      y₄ ≤ yHalf ∧ yHalf ≤ 1.6 ∧
      IsFeasiblePlanarDescentProcess standardGravity table2NarrowBounds
        (mkPlanarState y₄ (2 * vy₁Const) (z₀ + 0.05) 0 0) (0.2 + 0.2) S₅₆ U₅₆ ∧
      (∀ t ∈ Icc 0 (0.2 + 0.2),
        y₄ ≤ (S₅₆ t).posY ∧ (S₅₆ t).posY ≤ yHalf ∧ (S₅₆ t).posZ = z₀ + 0.05) ∧
      S₅₆ (0.2 + 0.2) = mkPlanarState yHalf 0 (z₀ + 0.05) 0 0 := by
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have hP5_vy_bounds : ∀ t ∈ Icc (0 : ℝ) 0.2,
      0 ≤ 2 * vy₁Const + ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (0 + (-1 : ℝ) * u) ∧
        2 * vy₁Const + ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (0 + (-1 : ℝ) * u) ≤ 1 := by
    intro t ht
    rw [phase5_tan_integral t]
    have hi := vy_int_bounds_02 ht
    have hsub_le : ∫ u in (0 : ℝ)..t, standardGravity * Real.tan u ≤ vy₁Const := by
      have hdiff : vy₁Const - ∫ u in (0 : ℝ)..t, standardGravity * Real.tan u =
          ∫ u in t..0.2, standardGravity * Real.tan u := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals (hint_gTan_02 ht)
          ((cont_gTan_02.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)
        have hvy_def : ∫ x in (0 : ℝ)..0.2, standardGravity * Real.tan x = vy₁Const := rfl
        linarith
      have hnn : 0 ≤ ∫ u in t..0.2, standardGravity * Real.tan u :=
        intervalIntegral.integral_nonneg ht.2 fun u hu ↦
          mul_nonneg standardGravity_pos.le (htan_band_02 u ⟨ht.1.trans hu.1, hu.2⟩).1
      linarith
    exact ⟨by linarith [vy₁Const_bounds.1], by linarith [vy₁Const_bounds.2]⟩
  have hcont_P5_vy : ContinuousOn (fun u ↦ 2 * vy₁Const +
      ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0 + (-1 : ℝ) * v)) (Icc 0 0.2) := by
    refine (prim_gTan_cont_02.neg.const_add (2 * vy₁Const)).congr fun u _ ↦ ?_
    rw [phase5_tan_integral u]
    rfl
  have hP5_y_bounds : ∀ t ∈ Icc (0 : ℝ) 0.2,
      0 ≤ (∫ u in (0 : ℝ)..t,
        (2 * vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0 + (-1 : ℝ) * v))) ∧
      (∫ u in (0 : ℝ)..t,
        (2 * vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0 + (-1 : ℝ) * v))) ≤
        0.2 := by
    intro t ht
    have hint_vy : IntervalIntegrable (fun u ↦ 2 * vy₁Const +
        ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0 + (-1 : ℝ) * v)) volume 0 t :=
      (hcont_P5_vy.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    refine ⟨intervalIntegral.integral_nonneg ht.1 fun u hu ↦
        (hP5_vy_bounds u ⟨hu.1, hu.2.trans ht.2⟩).1, ?_⟩
    have hle := intervalIntegral.integral_mono_on ht.1 hint_vy
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 t)
      fun u hu ↦ (hP5_vy_bounds u ⟨hu.1, hu.2.trans ht.2⟩).2
    have hc : ∫ _ in (0 : ℝ)..t, (1 : ℝ) ≤ 0.2 := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]; exact ht.2
    exact hle.trans hc
  have hP5 : IsFeasiblePlanarDescentProcess standardGravity table2NarrowBounds
      (mkPlanarState y₄ (2 * vy₁Const) (z₀ + 0.05) 0 0) 0.2 _ _ :=
    rollSpinPhase_feasible y₄ (2 * vy₁Const) (z₀ + 0.05) 0 (-1) (by norm_num)
      (fun t ht ↦ by
        have hsub : 0 + (-1 : ℝ) * t ∈ Icc (-0.2) 0 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        linarith [(hcos_band_neg02 _ hsub).1])
      (fun t ht ↦ by
        have hsub : 0 + (-1 : ℝ) * t ∈ Icc (-0.2) 0 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rw [standardGravity_def]; linarith [(hcos_band_neg02 _ hsub).1])
      (by norm_num)
      (fun t ht ↦ by
        have hy := hP5_y_bounds t ht; have hvb := hP5_vy_bounds t ht
        exact ⟨by linarith [hy₄.1], by linarith [hy₄.2], by linarith, by linarith⟩)
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
      (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (fun t ht ↦ by
        have hvb := hP5_vy_bounds t ht
        have hneg_arg : 0 + (-1 : ℝ) * t = -t := by ring
        have hsin_le : Real.sin t ≤ t := Real.sin_le ht.1
        have hcos_ge := (hcos_band_02 t ht).1
        have hs := vrsSlope_gt_three_tenths
        have hcos_vrs : (0.2 : ℝ) ≤ Real.cos t * vrsSlope := by nlinarith
        have hnn : 0 ≤ 2 * vy₁Const +
            ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (0 + (-1 : ℝ) * u) := hvb.1
        have hsin_eq : -Real.sin (0 + (-1 : ℝ) * t) = Real.sin t := by
          rw [hneg_arg, Real.sin_neg, neg_neg]
        have hcos_eq : Real.cos (0 + (-1 : ℝ) * t) = Real.cos t := by
          rw [hneg_arg, Real.cos_neg]
        rw [hsin_eq, hcos_eq]
        have habs :
            |Real.cos t * (2 * vy₁Const +
                ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (0 + (-1 : ℝ) * u))| =
              Real.cos t * (2 * vy₁Const +
                ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (0 + (-1 : ℝ) * u)) :=
          abs_of_nonneg (mul_nonneg (by linarith) hnn)
        calc
          Real.sin t * (2 * vy₁Const +
              ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (0 + (-1 : ℝ) * u))
              ≤ (Real.cos t * vrsSlope) *
                  (2 * vy₁Const +
                    ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (0 + (-1 : ℝ) * u)) :=
                mul_le_mul_of_nonneg_right ((hsin_le.trans ht.2).trans hcos_vrs) hnn
          _ = |Real.cos t * (2 * vy₁Const +
                  ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (0 + (-1 : ℝ) * u))| *
                vrsSlope := by rw [habs]; ring)
  set y₅ : ℝ := y₄ + ∫ u in (0 : ℝ)..0.2,
    (2 * vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0 + (-1 : ℝ) * v))
  have hy₅_bounds : y₄ ≤ y₅ ∧ y₅ ≤ 1.5 := by
    have hb := hP5_y_bounds 0.2 ⟨by norm_num, le_rfl⟩
    dsimp [y₅]; exact ⟨by linarith, by linarith [hy₄.2]⟩
  have hP5_y : ∀ t ∈ Icc (0 : ℝ) 0.2,
      y₄ ≤ y₄ + ∫ u in (0 : ℝ)..t,
        (2 * vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0 + (-1 : ℝ) * v)) ∧
      y₄ + ∫ u in (0 : ℝ)..t,
        (2 * vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0 + (-1 : ℝ) * v)) ≤
        y₅ := by
    intro t ht
    refine ⟨by linarith [(hP5_y_bounds t ht).1], ?_⟩
    have hsplit : y₅ - (y₄ + ∫ u in (0 : ℝ)..t,
        (2 * vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0 + (-1 : ℝ) * v))) =
        ∫ u in t..0.2,
          (2 * vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0 + (-1 : ℝ) * v)) := by
      have h1 : IntervalIntegrable (fun u ↦ 2 * vy₁Const +
          ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0 + (-1 : ℝ) * v)) volume 0 t :=
        (hcont_P5_vy.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have h2 : IntervalIntegrable (fun u ↦ 2 * vy₁Const +
          ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0 + (-1 : ℝ) * v)) volume t 0.2 :=
        (hcont_P5_vy.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
      dsimp [y₅]
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hnn : 0 ≤ ∫ u in t..0.2,
        (2 * vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0 + (-1 : ℝ) * v)) :=
      intervalIntegral.integral_nonneg ht.2 fun u hu ↦
        (hP5_vy_bounds u ⟨ht.1.trans hu.1, hu.2⟩).1
    linarith
  have hP6_vy_bounds : ∀ t ∈ Icc (0 : ℝ) 0.2,
      0 ≤ vy₁Const + ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (-0.2 + (1 : ℝ) * u) ∧
        vy₁Const + ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (-0.2 + (1 : ℝ) * u) ≤ 0.5 := by
    intro t ht
    rw [phase6_tan_integral t]
    have hsplit : vy₁Const - ∫ u in (0.2 - t)..0.2, standardGravity * Real.tan u =
        ∫ u in (0 : ℝ)..(0.2 - t), standardGravity * Real.tan u := by
      have h2 : IntervalIntegrable (fun u ↦ standardGravity * Real.tan u)
          volume (0.2 - t) 0.2 :=
        (cont_gTan_02.mono (Icc_subset_Icc_left (by linarith [ht.2]))).intervalIntegrable_of_Icc
          (by linarith [ht.1])
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_gTan_02 (s := 0.2 - t)
          ⟨(by linarith [ht.2] : (0 : ℝ) ≤ 0.2 - t), (by linarith [ht.1] : 0.2 - t ≤ 0.2)⟩)
        h2
      have hvy_def : ∫ x in (0 : ℝ)..0.2, standardGravity * Real.tan x = vy₁Const := rfl
      linarith [hadd]
    have hi := vy_int_bounds_02 (t := 0.2 - t)
      ⟨(by linarith [ht.2] : (0 : ℝ) ≤ 0.2 - t), (by linarith [ht.1] : 0.2 - t ≤ 0.2)⟩
    have hdiff_eq : vy₁Const + -∫ u in (0.2 - t)..0.2, standardGravity * Real.tan u =
        ∫ u in (0 : ℝ)..(0.2 - t), standardGravity * Real.tan u := by linarith [hsplit]
    rw [hdiff_eq]
    exact ⟨hi.1, by linarith [hi.2, ht.1]⟩
  have hcont_P6_tan : ContinuousOn
      (fun u ↦ standardGravity * Real.tan (-0.2 + (1 : ℝ) * u)) (Icc 0 0.2) := by
    have hfn : (fun u : ℝ ↦ standardGravity * Real.tan (-0.2 + (1 : ℝ) * u)) =
        fun u ↦ -(standardGravity * Real.tan (0.2 - u)) := by
      funext u
      have h1 : -0.2 + (1 : ℝ) * u = -(0.2 - u) := by ring
      rw [h1, Real.tan_neg]
      ring
    rw [hfn]
    exact (cont_gTan_02.comp (continuous_const.sub continuous_id).continuousOn
      fun u hu ↦ by
        change 0 ≤ 0.2 - u ∧ 0.2 - u ≤ 0.2
        exact ⟨by linarith [hu.2], by linarith [hu.1]⟩).neg
  have hcont_P6_vy : ContinuousOn (fun u ↦ vy₁Const +
      ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (-0.2 + (1 : ℝ) * v)) (Icc 0 0.2) := by
    have hint_tan6 : IntervalIntegrable
        (fun u ↦ standardGravity * Real.tan (-0.2 + (1 : ℝ) * u)) volume 0 0.2 :=
      hcont_P6_tan.intervalIntegrable_of_Icc (by norm_num)
    have hc := intervalIntegral.continuousOn_primitive_interval' hint_tan6 left_mem_uIcc
    rw [uIcc_of_le (by norm_num)] at hc
    exact continuousOn_const.add hc
  have hP6_y_bounds : ∀ t ∈ Icc (0 : ℝ) 0.2,
      0 ≤ (∫ u in (0 : ℝ)..t,
        (vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (-0.2 + (1 : ℝ) * v))) ∧
      (∫ u in (0 : ℝ)..t,
        (vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (-0.2 + (1 : ℝ) * v))) ≤ 0.1 := by
    intro t ht
    have hint_vy : IntervalIntegrable (fun u ↦ vy₁Const +
        ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (-0.2 + (1 : ℝ) * v)) volume 0 t :=
      (hcont_P6_vy.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    refine ⟨intervalIntegral.integral_nonneg ht.1 fun u hu ↦
        (hP6_vy_bounds u ⟨hu.1, hu.2.trans ht.2⟩).1, ?_⟩
    have hle := intervalIntegral.integral_mono_on ht.1 hint_vy
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0.5 : ℝ)) volume 0 t)
      fun u hu ↦ (hP6_vy_bounds u ⟨hu.1, hu.2.trans ht.2⟩).2
    have hc : ∫ _ in (0 : ℝ)..t, (0.5 : ℝ) ≤ 0.1 := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; linarith [ht.2]
    exact hle.trans hc
  have hP6 : IsFeasiblePlanarDescentProcess standardGravity table2NarrowBounds
      (mkPlanarState y₅ vy₁Const (z₀ + 0.05) 0 (-0.2)) 0.2 _ _ :=
    rollSpinPhase_feasible y₅ vy₁Const (z₀ + 0.05) (-0.2) 1 (by norm_num)
      (fun t ht ↦ by
        have hsub : -0.2 + (1 : ℝ) * t ∈ Icc (-0.2) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        linarith [(hcos_band_neg02 _ hsub).1])
      (fun t ht ↦ by
        have hsub : -0.2 + (1 : ℝ) * t ∈ Icc (-0.2) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [standardGravity_def]; linarith [(hcos_band_neg02 _ hsub).1])
      (by norm_num)
      (fun t ht ↦ by
        have hy := hP6_y_bounds t ht; have hvb := hP6_vy_bounds t ht
        exact ⟨by linarith [hy₄.1, hy₅_bounds.1], by linarith [hy₅_bounds.2],
          by linarith, by linarith⟩)
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
      (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht ↦ by
        have hvb := hP6_vy_bounds t ht
        have hsub : 0.2 - t ∈ Icc (0 : ℝ) 0.2 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have harg : -0.2 + (1 : ℝ) * t = -(0.2 - t) := by ring
        have hsin_le : Real.sin (0.2 - t) ≤ 0.2 - t := Real.sin_le hsub.1
        have hcos_ge := (hcos_band_02 _ hsub).1
        have hs := vrsSlope_gt_three_tenths
        have hcos_vrs : 0.2 - t ≤ Real.cos (0.2 - t) * vrsSlope := by nlinarith [hsub.2]
        have hnn : 0 ≤ vy₁Const +
            ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (-0.2 + (1 : ℝ) * u) := hvb.1
        have hsin_eq : -Real.sin (-0.2 + (1 : ℝ) * t) = Real.sin (0.2 - t) := by
          rw [harg, Real.sin_neg, neg_neg]
        have hcos_eq : Real.cos (-0.2 + (1 : ℝ) * t) = Real.cos (0.2 - t) := by
          rw [harg, Real.cos_neg]
        rw [hsin_eq, hcos_eq]
        have habs : |Real.cos (0.2 - t) * (vy₁Const +
            ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (-0.2 + (1 : ℝ) * u))| =
            Real.cos (0.2 - t) * (vy₁Const +
              ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (-0.2 + (1 : ℝ) * u)) :=
          abs_of_nonneg (mul_nonneg (by linarith) hnn)
        calc
          Real.sin (0.2 - t) *
              (vy₁Const + ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (-0.2 + (1 : ℝ) * u))
              ≤ (Real.cos (0.2 - t) * vrsSlope) *
                  (vy₁Const + ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (-0.2 + (1 : ℝ) * u)) :=
                mul_le_mul_of_nonneg_right (hsin_le.trans hcos_vrs) hnn
          _ = |Real.cos (0.2 - t) *
                  (vy₁Const +
                    ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (-0.2 + (1 : ℝ) * u))| *
                vrsSlope := by rw [habs]; ring)
  set yHalf : ℝ := y₅ + ∫ u in (0 : ℝ)..0.2,
    (vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (-0.2 + (1 : ℝ) * v))
  have hyHalf_bounds : y₅ ≤ yHalf ∧ yHalf ≤ 1.6 := by
    have hb := hP6_y_bounds 0.2 ⟨by norm_num, le_rfl⟩
    dsimp [yHalf]; exact ⟨by linarith, by linarith [hy₅_bounds.2]⟩
  have hP6_y : ∀ t ∈ Icc (0 : ℝ) 0.2,
      y₅ ≤ y₅ + ∫ u in (0 : ℝ)..t,
        (vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (-0.2 + (1 : ℝ) * v)) ∧
      y₅ + ∫ u in (0 : ℝ)..t,
        (vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (-0.2 + (1 : ℝ) * v)) ≤
        yHalf := by
    intro t ht
    refine ⟨by linarith [(hP6_y_bounds t ht).1], ?_⟩
    have hsplit : yHalf - (y₅ + ∫ u in (0 : ℝ)..t,
        (vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (-0.2 + (1 : ℝ) * v))) =
        ∫ u in t..0.2,
          (vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (-0.2 + (1 : ℝ) * v)) := by
      have h1 : IntervalIntegrable (fun u ↦ vy₁Const +
          ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (-0.2 + (1 : ℝ) * v)) volume 0 t :=
        (hcont_P6_vy.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have h2 : IntervalIntegrable (fun u ↦ vy₁Const +
          ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (-0.2 + (1 : ℝ) * v)) volume t 0.2 :=
        (hcont_P6_vy.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
      dsimp [yHalf]
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hnn : 0 ≤ ∫ u in t..0.2,
        (vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (-0.2 + (1 : ℝ) * v)) :=
      intervalIntegral.integral_nonneg ht.2 fun u hu ↦
        (hP6_vy_bounds u ⟨ht.1.trans hu.1, hu.2⟩).1
    linarith
  have hP5_end : mkPlanarState (y₄ + ∫ u in (0 : ℝ)..0.2,
        (2 * vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0 + (-1 : ℝ) * v)))
      (2 * vy₁Const + ∫ u in (0 : ℝ)..0.2, standardGravity * Real.tan (0 + (-1 : ℝ) * u))
      (z₀ + 0.05) 0 (0 + (-1 : ℝ) * 0.2) =
      mkPlanarState y₅ vy₁Const (z₀ + 0.05) 0 (-0.2) := by
    have hvy5 : 2 * vy₁Const + ∫ u in (0 : ℝ)..0.2, standardGravity * Real.tan (0 + (-1 : ℝ) * u) =
        vy₁Const := by
      rw [phase5_tan_integral 0.2]
      have hvy_def : ∫ u in (0 : ℝ)..0.2, standardGravity * Real.tan u = vy₁Const := rfl
      linarith
    refine PlanarState.ext_coords rfl ?_ rfl rfl ?_
    · simp only [mkPlanarState_velY]
      exact hvy5
    · simp only [mkPlanarState_roll]
      ring
  have hP6_rw := hP6
  rw [← hP5_end] at hP6_rw
  obtain ⟨hP56, _⟩ := concat_feasiblePlanarDescentProcess hP5 hP6_rw
  have hP56_end_eq :
      (fun t ↦ if t ≤ 0.2 then
        mkPlanarState (y₄ + ∫ u in (0 : ℝ)..t,
          (2 * vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (0 + (-1 : ℝ) * v)))
          (2 * vy₁Const + ∫ u in (0 : ℝ)..t, standardGravity * Real.tan (0 + (-1 : ℝ) * u))
          (z₀ + 0.05) 0 (0 + (-1 : ℝ) * t)
      else
        mkPlanarState (y₅ + ∫ u in (0 : ℝ)..(t - 0.2),
          (vy₁Const + ∫ v in (0 : ℝ)..u, standardGravity * Real.tan (-0.2 + (1 : ℝ) * v)))
          (vy₁Const + ∫ u in (0 : ℝ)..(t - 0.2), standardGravity * Real.tan (-0.2 + (1 : ℝ) * u))
          (z₀ + 0.05) 0 (-0.2 + (1 : ℝ) * (t - 0.2))) (0.2 + 0.2) =
      mkPlanarState yHalf 0 (z₀ + 0.05) 0 0 := by
    have hgt : ¬ (0.2 + 0.2 : ℝ) ≤ 0.2 := by norm_num
    simp only [hgt, ↓reduceIte]
    have hsub : (0.2 + 0.2 - 0.2 : ℝ) = 0.2 := by ring
    rw [hsub]
    have hvy6 :
        vy₁Const + ∫ u in (0 : ℝ)..0.2, standardGravity * Real.tan (-0.2 + (1 : ℝ) * u) = 0 := by
      rw [phase6_tan_integral 0.2, sub_self]
      have hvy_def : ∫ u in (0 : ℝ)..0.2, standardGravity * Real.tan u = vy₁Const := rfl
      linarith
    refine PlanarState.ext_coords rfl ?_ rfl rfl ?_
    · simp only [mkPlanarState_velY]
      exact hvy6
    · simp only [mkPlanarState_roll]
      ring
  refine ⟨yHalf, _, _, hy₅_bounds.1.trans hyHalf_bounds.1, hyHalf_bounds.2, hP56, ?_, hP56_end_eq⟩
  intro t ht
  split_ifs with h1
  · have hy := hP5_y t ⟨ht.1, h1⟩
    simp only [mkPlanarState_posY, mkPlanarState_posZ]
    exact ⟨hy.1, hy.2.trans hyHalf_bounds.1, trivial⟩
  · have hmem : t - 0.2 ∈ Icc (0 : ℝ) 0.2 := ⟨by linarith, by linarith [ht.2]⟩
    have hy := hP6_y (t - 0.2) hmem
    simp only [mkPlanarState_posY, mkPlanarState_posZ]
    exact ⟨hy₅_bounds.1.trans hy.1, hy.2, trivial⟩

-- Construct a single horizontal ramp+descend+decelerate half-step on `Z ∈ [0, 4.95]`:
-- starting at `(0, 0, z₀, 0, 0)`, ends at `(yHalf, 0, z₀ + 0.05, 0, 0)` with `yHalf ∈ [0, 1.6]`,
-- maintaining `0 ≤ Y(t) ≤ yHalf` and `z₀ ≤ Z(t) ≤ z₀ + 0.05` on `[0, tf]`.
private lemma vertical_halfStep_feasible_narrow (z₀ : ℝ) (hz : 0 ≤ z₀ ∧ z₀ ≤ 4.95) :
    ∃ (tf yHalf : ℝ) (S : ℝ → PlanarState) (U : ℝ → PlanarControl),
      0 ≤ yHalf ∧ yHalf ≤ 1.6 ∧
      IsFeasiblePlanarDescentProcess standardGravity table2NarrowBounds
        (mkPlanarState 0 0 z₀ 0 0) tf S U ∧
        (∀ t ∈ Icc 0 tf, 0 ≤ (S t).posY ∧ (S t).posY ≤ yHalf ∧
          z₀ ≤ (S t).posZ ∧ (S t).posZ ≤ z₀ + 0.05) ∧
        S tf = mkPlanarState yHalf 0 (z₀ + 0.05) 0 0 := by
  obtain ⟨y₂, S₁₂, U₁₂, hy₂0, hy₂3, h₁₂, hbox₁₂, h₁₂_end⟩ := phase12_feasible z₀ hz
  obtain ⟨y₄, S₃₄, U₃₄, hy₂₄, hy₄13, h₃₄, hbox₃₄, h₃₄_end⟩ :=
    phase34_feasible y₂ z₀ ⟨hy₂0, hy₂3⟩ hz
  obtain ⟨yHalf, S₅₆, U₅₆, hy₄H, hyH16, h₅₆, hbox₅₆, h₅₆_end⟩ :=
    phase56_feasible y₄ z₀ ⟨hy₂0.trans hy₂₄, hy₄13⟩ hz
  have h₃₄_rw := h₃₄
  rw [← h₁₂_end] at h₃₄_rw
  obtain ⟨h₁₂₃₄, h₁₂₃₄_end⟩ := concat_feasiblePlanarDescentProcess h₁₂ h₃₄_rw
  rw [h₃₄_end] at h₁₂₃₄_end
  have h₅₆_rw := h₅₆
  rw [← h₁₂₃₄_end] at h₅₆_rw
  obtain ⟨hall, hall_end⟩ := concat_feasiblePlanarDescentProcess h₁₂₃₄ h₅₆_rw
  rw [h₅₆_end] at hall_end
  refine ⟨_, yHalf, _, _, hy₂0.trans (hy₂₄.trans hy₄H), hyH16, hall, ?_, hall_end⟩
  intro t ht
  by_cases h2 : t ≤ 0.2 + 0.2 + (0.5 + 0.5)
  · simp only [h2, ↓reduceIte]
    by_cases h1 : t ≤ 0.2 + 0.2
    · simp only [h1, ↓reduceIte]
      rcases hbox₁₂ t ⟨ht.1, h1⟩ with ⟨hy1, hy2, hz0⟩
      exact ⟨hy1, hy2.trans (hy₂₄.trans hy₄H), by linarith, by linarith⟩
    · simp only [h1, ↓reduceIte]
      rcases hbox₃₄ (t - (0.2 + 0.2)) ⟨by linarith, by linarith [h2]⟩ with ⟨hy1, hy2, hz1, hz2⟩
      exact ⟨hy₂0.trans hy1, hy2.trans hy₄H, hz1, hz2⟩
  · simp only [h2, ↓reduceIte]
    rcases hbox₅₆ (t - (0.2 + 0.2 + (0.5 + 0.5))) ⟨by linarith, by linarith [ht.2]⟩ with
      ⟨hy1, hy2, hz0⟩
    exact ⟨(hy₂0.trans hy₂₄).trans hy1, hy2, by linarith, by linarith⟩

-- A single closed-in-`Y` zig-zag cycle descending `0.10 m` from `(0, 0, z₀, 0, 0)` to
-- `(0, 0, z₀ + 0.1, 0, 0)` inside `table2NarrowBounds` (`Y ∈ [-2, 2]`), whenever `z₀ ∈ [0, 4.9]`.
private lemma vertical_cycle_feasible_narrow (z₀ : ℝ) (hz : 0 ≤ z₀ ∧ z₀ ≤ 4.9) :
    ∃ (tf : ℝ) (S : ℝ → PlanarState) (U : ℝ → PlanarControl),
      IsFeasiblePlanarDescentProcess standardGravity table2NarrowBounds
        (mkPlanarState 0 0 z₀ 0 0) tf S U ∧
        S tf = mkPlanarState 0 0 (z₀ + 0.1) 0 0 := by
  obtain ⟨tf₁, yHalf, S₁, U₁, hy0, hy16, hfeas₁, hbox₁, hS₁_end⟩ :=
    vertical_halfStep_feasible_narrow z₀ ⟨hz.1, by linarith [hz.2]⟩
  have hzBounds : ∀ t ∈ Icc 0 tf₁,
      table2NarrowBounds.zMin ≤ (S₁ t).posZ + 0.05 ∧
        (S₁ t).posZ + 0.05 ≤ table2NarrowBounds.zMax := by
    intro t ht
    rcases hbox₁ t ht with ⟨-, -, hz1, hz2⟩
    rw [table2NarrowBounds_def, table1Bounds_def]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hshift := shiftZ_feasiblePlanarDescentProcess 0.05 hfeas₁ hzBounds
  have hvySym : table2NarrowBounds.vyMin = -table2NarrowBounds.vyMax := by
    simp [table2NarrowBounds_def, table1Bounds_def]
  have hphiSym : ∀ phi, PlanarBounds.AdmitsRoll table2NarrowBounds.phiBounds phi →
      PlanarBounds.AdmitsRoll table2NarrowBounds.phiBounds (-phi) := by
    intro phi hp
    simp only [table2NarrowBounds_def, table1Bounds_def, PlanarBounds.admitsRoll_some] at hp ⊢
    exact ⟨by linarith, by linarith⟩
  have homegaSym : table2NarrowBounds.omegaMin = -table2NarrowBounds.omegaMax := by
    simp [table2NarrowBounds_def, table1Bounds_def]
  have hyBounds : ∀ t ∈ Icc 0 tf₁,
      table2NarrowBounds.yMin ≤ yHalf - (S₁ t + mkPlanarState 0 0 0.05 0 0).posY ∧
        yHalf - (S₁ t + mkPlanarState 0 0 0.05 0 0).posY ≤ table2NarrowBounds.yMax := by
    intro t ht
    rcases hbox₁ t ht with ⟨hy1, hy2, -, -⟩
    rw [table2NarrowBounds_def, table1Bounds_def, PlanarState.posY_def]
    simp only [PiLp.add_apply, mkPlanarState_apply_zero, add_zero]
    rw [PlanarState.posY_def] at hy1 hy2
    exact ⟨by linarith, by linarith⟩
  have hrefl := reflectY_feasiblePlanarDescentProcess yHalf hvySym hphiSym homegaSym hyBounds hshift
  have hinit_eq : mkPlanarState
      (yHalf - (mkPlanarState 0 0 z₀ 0 0 + mkPlanarState 0 0 0.05 0 0).posY)
      (-(mkPlanarState 0 0 z₀ 0 0 + mkPlanarState 0 0 0.05 0 0).velY)
      (mkPlanarState 0 0 z₀ 0 0 + mkPlanarState 0 0 0.05 0 0).posZ
      (mkPlanarState 0 0 z₀ 0 0 + mkPlanarState 0 0 0.05 0 0).velZ
      (-(mkPlanarState 0 0 z₀ 0 0 + mkPlanarState 0 0 0.05 0 0).roll) =
      S₁ tf₁ := by
    rw [hS₁_end]
    ext i
    fin_cases i <;> simp [PlanarState.posY_def, PlanarState.velY_def, PlanarState.posZ_def,
      PlanarState.velZ_def, PlanarState.roll_def]
  rw [hinit_eq] at hrefl
  obtain ⟨hcyc, hcyc_end⟩ := concat_feasiblePlanarDescentProcess hfeas₁ hrefl
  refine ⟨tf₁ + tf₁, _, _, hcyc, ?_⟩
  dsimp only at hcyc_end
  rw [hcyc_end, hS₁_end]
  ext i
  fin_cases i <;> simp [PlanarState.posY_def, PlanarState.velY_def, PlanarState.posZ_def,
    PlanarState.velZ_def, PlanarState.roll_def]; ring

/-- **Existence of a feasible 5 m descent trajectory in the narrow corridor (`Y ∈ [-2, 2]`):**
demonstrates joint intended-domain non-vacuity of `IsFeasiblePlanarDescentProcess` for
`table2NarrowBounds` (and hence for every wider box in Tables 1 and 2). -/
theorem exists_feasible_fiveMeter_narrow :
    ∃ (tf : ℝ) (S : ℝ → PlanarState) (U : ℝ → PlanarControl),
      IsFeasiblePlanarDescentProcess standardGravity table2NarrowBounds
        (mkPlanarState 0 0 0 0 0) tf S U ∧
        IsFiveMeterHoverFixedY (S tf) := by
  have hsteps : ∀ k : ℕ, k ≤ 50 →
      ∃ (tf : ℝ) (S : ℝ → PlanarState) (U : ℝ → PlanarControl),
        IsFeasiblePlanarDescentProcess standardGravity table2NarrowBounds
          (mkPlanarState 0 0 0 0 0) tf S U ∧
          S tf = mkPlanarState 0 0 ((k : ℝ) * 0.1) 0 0 := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨0, fun _ ↦ mkPlanarState 0 0 0 0 0,
        fun _ ↦ mkPlanarControl standardGravity 0, ?_, by simp⟩
      refine ⟨le_rfl, ⟨rfl, continuousOn_const, fun _ _ ↦ ?_,
          intervalIntegrable_const, intervalIntegrable_const, ∅, fun t ht ↦ ?_⟩,
          fun _ _ ↦ ⟨?_, ?_⟩⟩
      · rw [PlanarBounds.mem_admissibleControlSet_iff, PlanarBounds.admitsControl_iff,
          table2NarrowBounds_def, table1Bounds_def, standardGravity_def]
        norm_num
      · exfalso
        have : (0 : ℝ) < 0 := ht.1.1.trans ht.1.2
        exact lt_irrefl 0 this
      · rw [PlanarBounds.admitsState_iff, table2NarrowBounds_def, table1Bounds_def,
          PlanarBounds.admitsRoll_some]
        simp only [mkPlanarState_posY, mkPlanarState_velY, mkPlanarState_posZ,
          mkPlanarState_velZ, mkPlanarState_roll]
        refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by norm_num, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      · rw [isPlanarVRSSafe_zero_roll_iff]
        norm_num
    | succ k ih =>
      obtain ⟨tf₀, S₀, U₀, hfeas₀, hS₀_end⟩ := ih (Nat.le_of_succ_le hk)
      have hk49 : 0 ≤ (k : ℝ) * 0.1 ∧ (k : ℝ) * 0.1 ≤ 4.9 := by
        have hk_le : (k : ℝ) ≤ 49 := by exact_mod_cast Nat.le_pred_of_lt hk
        exact ⟨by positivity, by linarith⟩
      obtain ⟨tf₁, S₁, U₁, hfeas₁, hS₁_end⟩ := vertical_cycle_feasible_narrow ((k : ℝ) * 0.1) hk49
      have hfeas₁_rw := hfeas₁
      rw [← hS₀_end] at hfeas₁_rw
      obtain ⟨hcat, hcat_end⟩ := concat_feasiblePlanarDescentProcess hfeas₀ hfeas₁_rw
      refine ⟨tf₀ + tf₁, _, _, hcat, ?_⟩
      dsimp only at hcat_end
      rw [hcat_end, hS₁_end]
      push_cast
      ring_nf
  obtain ⟨tf, S, U, hfeas, hS_end⟩ := hsteps 50 le_rfl
  refine ⟨tf, S, U, hfeas, ?_⟩
  rw [isFiveMeterHoverFixedY_iff, hS_end]
  norm_num

/-- `table2MediumBounds` (`Y ∈ [-5, 5]`) infimal 5 m descent time is at most
`table2NarrowBounds` (`Y ∈ [-2, 2]`). -/
theorem infPlanarDescentTime_table2Medium_le_narrow :
    infPlanarDescentTime standardGravity table2MediumBounds (mkPlanarState 0 0 0 0 0)
        IsFiveMeterHoverFreeY ≤
      infPlanarDescentTime standardGravity table2NarrowBounds (mkPlanarState 0 0 0 0 0)
        IsFiveMeterHoverFreeY := by
  obtain ⟨tf, S, U, hfeas, hterm⟩ := exists_feasible_fiveMeter_narrow
  exact infPlanarDescentTime_anti subbox_table2Narrow_table2Medium (fun _ h ↦ h)
    ⟨tf, S, U, hfeas, isFiveMeterHoverFixedY_imp_freeY hterm⟩

/-- `table2WideBounds` (`Y ∈ [-10, 10]`) infimal 5 m descent time is at most
`table2MediumBounds` (`Y ∈ [-5, 5]`). -/
theorem infPlanarDescentTime_table2Wide_le_medium :
    infPlanarDescentTime standardGravity table2WideBounds (mkPlanarState 0 0 0 0 0)
        IsFiveMeterHoverFreeY ≤
      infPlanarDescentTime standardGravity table2MediumBounds (mkPlanarState 0 0 0 0 0)
        IsFiveMeterHoverFreeY := by
  obtain ⟨tf, S, U, hfeas, hterm⟩ := exists_feasible_fiveMeter_narrow
  exact infPlanarDescentTime_anti subbox_table2Medium_table2Wide (fun _ h ↦ h)
    ⟨tf, S, U, hfeas.mono_bounds subbox_table2Narrow_table2Medium,
      isFiveMeterHoverFixedY_imp_freeY hterm⟩

/-- `table1Bounds` (`Y ∈ [-15, 15]`) free-`Y` infimal 5 m descent time is at most
`table2WideBounds` (`Y ∈ [-10, 10]`) infimal 5 m descent time. -/
theorem infPlanarDescentTime_table1_le_wide :
    infPlanarDescentTime standardGravity table1Bounds (mkPlanarState 0 0 0 0 0)
        IsFiveMeterHoverFreeY ≤
      infPlanarDescentTime standardGravity table2WideBounds (mkPlanarState 0 0 0 0 0)
        IsFiveMeterHoverFreeY := by
  obtain ⟨tf, S, U, hfeas, hterm⟩ := exists_feasible_fiveMeter_narrow
  have hwide := (hfeas.mono_bounds subbox_table2Narrow_table2Medium).mono_bounds
    subbox_table2Medium_table2Wide
  exact infPlanarDescentTime_anti subbox_table2Wide_table1 (fun _ h ↦ h)
    ⟨tf, S, U, hwide, isFiveMeterHoverFixedY_imp_freeY hterm⟩

/-- Free terminal `Y` yields infimal 5 m descent time at most fixed terminal `Y = 0` under
`table1Bounds`. -/
theorem infPlanarDescentTime_table1_freeY_le_fixedY :
    infPlanarDescentTime standardGravity table1Bounds (mkPlanarState 0 0 0 0 0)
        IsFiveMeterHoverFreeY ≤
      infPlanarDescentTime standardGravity table1Bounds (mkPlanarState 0 0 0 0 0)
        IsFiveMeterHoverFixedY := by
  obtain ⟨tf, S, U, hfeas, hterm⟩ := exists_feasible_fiveMeter_narrow
  have ht1 := ((hfeas.mono_bounds subbox_table2Narrow_table2Medium).mono_bounds
    subbox_table2Medium_table2Wide).mono_bounds subbox_table2Wide_table1
  refine infPlanarDescentTime_anti ?_ (fun _ h ↦ isFiveMeterHoverFixedY_imp_freeY h)
    ⟨tf, S, U, ht1, hterm⟩
  exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
    PlanarBounds.subRollBounds_refl _, le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- Allowing flip maneuvers (`table2FlipFixedYBounds`) reduces or preserves the fixed-`Y` infimal
5 m descent time compared with `table1Bounds`. -/
theorem infPlanarDescentTime_table2FlipFixedY_le_table1 :
    infPlanarDescentTime standardGravity table2FlipFixedYBounds (mkPlanarState 0 0 0 0 0)
        IsFiveMeterHoverFixedY ≤
      infPlanarDescentTime standardGravity table1Bounds (mkPlanarState 0 0 0 0 0)
        IsFiveMeterHoverFixedY := by
  obtain ⟨tf, S, U, hfeas, hterm⟩ := exists_feasible_fiveMeter_narrow
  have ht1 := ((hfeas.mono_bounds subbox_table2Narrow_table2Medium).mono_bounds
    subbox_table2Medium_table2Wide).mono_bounds subbox_table2Wide_table1
  exact infPlanarDescentTime_anti subbox_table1_table2FlipFixedY (fun _ h ↦ h)
    ⟨tf, S, U, ht1, hterm⟩

/-- Allowing both flips and free terminal `Y` (`table2FlipFreeYBounds`) gives infimal 5 m descent
time at most fixed-`Y` flip descent (`table2FlipFixedYBounds`). -/
theorem infPlanarDescentTime_table2FlipFreeY_le_table2FlipFixedY :
    infPlanarDescentTime standardGravity table2FlipFreeYBounds (mkPlanarState 0 0 0 0 0)
        IsFiveMeterHoverFreeY ≤
      infPlanarDescentTime standardGravity table2FlipFixedYBounds (mkPlanarState 0 0 0 0 0)
        IsFiveMeterHoverFixedY := by
  obtain ⟨tf, S, U, hfeas, hterm⟩ := exists_feasible_fiveMeter_narrow
  have hff := (((hfeas.mono_bounds subbox_table2Narrow_table2Medium).mono_bounds
    subbox_table2Medium_table2Wide).mono_bounds subbox_table2Wide_table1).mono_bounds
    subbox_table1_table2FlipFixedY
  exact infPlanarDescentTime_anti subbox_table2FlipFixedY_table2FlipFreeY
    (fun _ h ↦ isFiveMeterHoverFixedY_imp_freeY h) ⟨tf, S, U, hff, hterm⟩

end

end Papers.arxiv_1909_09069
