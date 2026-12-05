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

public import Papers.arxiv_1904_03030.FrequencyConstraints
public import Papers.arxiv_1904_03030.StochasticUC

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compiled Source Discrepancy Counterexamples and Exact Repaired Formulations

This module proves explicit, fully instantiated Lean 4 counterexamples and repaired positive
counterparts for the two mathematical discrepancies identified in `arXiv:1904.03030v1`
(`main00.tex`):

1. Endpoint-only minimum online/offline time constraints (`min_on_endpoint_counterexample`,
   `min_off_endpoint_counterexample`) versus the full-interval repaired constraints
   `IsMinOnlineTime` / `IsMinOfflineTime` in `StochasticUC.lean`.
2. Nonconvexity of the three-variable frequency nadir magnitude surface `(R_g, F_g, M) ↦ |Δf_max|`
   on the underdamped domain (`not_convexOn_abs_freqNadir_threeVar`), contrasted with the convex
   PWL epigraph surrogate and the exact antitonicity-based bound-extraction repair
   (`convexOn_pwlFit_epigraph_and_boundExtraction_exact`).

## Main declarations

* `min_on_endpoint_counterexample` — `IsEndpointStochUCFeasible` with `minUpDur = 3` admits
  `[0, 1, 0, 1]` violating `IsMinOnlineTime`.
* `min_off_endpoint_counterexample` — `IsEndpointStochUCFeasible` with `minDownDur = 3` admits
  `[1, 0, 1, 0]` violating `IsMinOfflineTime`.
* `not_convexOn_abs_freqNadir_threeVar` — explicit rational midpoint counterexample at
  `T = 6`, `D = 3/5`, `ΔP = 1` between `(4, 3, 8)` and `(5, 1/2, 25)` at `(9/2, 7/4, 33/2)`.
* `convexOn_pwlFit_epigraph_and_boundExtraction_exact` — global convexity of `pwlMax3D`, exact
  epigraph threshold equivalence, and unconditional soundness of bound extraction.

## Source correspondence

Corresponds to `arXiv:1904.03030v1` (`main00.tex`):
* `\label{eq:min_on}`, `\label{eq:min_off}` — endpoint-vs-interval counterexamples
  `min_on_endpoint_counterexample` and `min_off_endpoint_counterexample`.
* `\label{subsec:PWL}`, `\label{subsec:new_approach}` — nonconvexity counterexample
  `not_convexOn_abs_freqNadir_threeVar` and repaired epigraph/bound-extraction theorem
  `convexOn_pwlFit_epigraph_and_boundExtraction_exact`.

## Formalization Notes

* Enforcing `\label{eq:min_on}` and `\label{eq:min_off}` only at the clamped upper endpoint
  `\tau_i^{1/0}` permits interior switching when `T_i^{1/0} \ge 3`, demonstrated on
  `IsEndpointStochUCFeasible` schedules by `min_on_endpoint_counterexample` and
  `min_off_endpoint_counterexample`.
* Claiming in `\label{subsec:PWL}` that `(R_g, F_g, M) ↦ |Δf_max|` is convex fails on
  the underdamped domain (`not_convexOn_abs_freqNadir_threeVar`); convexity holds for the PWL
  maximum `pwlMax3D`, and the paper's bound-extraction formulation remains unconditionally sound.
-/

@[expose] public section

namespace Papers.arxiv_1904_03030

/-! ### 1. Minimum Online/Offline Endpoint Counterexamples (`T = 4`, `minDur = 3`) -/

section MinDurationErrata

private def epLines : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}

private noncomputable def epPMin : Fin 2 → ℝ
  | 0 => 10 | 1 => 20

private noncomputable def epPMax : Fin 2 → ℝ
  | 0 => 50 | 1 => 200

private def epRamp : Fin 2 → ℝ
  | 0 => 100 | 1 => 200

private noncomputable def epCostDA : Fin 2 → ℝ
  | 0 => 20 | 1 => 10

private def epOnMinUp : Fin 2 → ℕ
  | 0 => 3 | 1 => 3

private def epOnMinDown : Fin 2 → ℕ
  | 0 => 1 | 1 => 3

private def epOnUInit : Fin 2 → ℝ
  | 0 => 0 | 1 => 1

private def epOnPInit : Fin 2 → ℝ
  | 0 => 0 | 1 => 80

private noncomputable def epUnitCap : Fin 2 → ℝ
  | 0 => 50 | 1 => 250

private noncomputable def epDroop : Fin 2 → ℝ
  | 0 => 1 / 20 | 1 => 1 / 50

private noncomputable def epInertia : Fin 2 → ℝ
  | 0 => 5 | 1 => 6

private noncomputable def epParams : StochUCParams (Fin 2) (Fin 2) Unit Unit 4 where
  lines := epLines
  genBus := id
  windBus := fun _ ↦ 0
  susceptance := fun _ _ ↦ 10
  lineCap := fun _ _ ↦ 100
  prob := fun _ ↦ 1
  demand := fun _ _ ↦ 50
  windRealization := fun _ _ _ ↦ 20
  avail := fun _ _ _ ↦ 1
  outageLoss := fun _ _ ↦ 1 / 50
  costStartUp := fun _ ↦ 100
  costShutDown := fun _ ↦ 50
  costDA := epCostDA
  costResUp := fun _ ↦ 10
  costResDn := fun _ ↦ 5
  voll := 1000
  pMin := epPMin
  pMax := epPMax
  resUpCap := fun _ ↦ 50
  resDnCap := fun _ ↦ 50
  rampUp := epRamp
  rampDn := epRamp
  minUpDur := epOnMinUp
  minDownDur := epOnMinDown
  uInit := epOnUInit
  pInit := epOnPInit
  rUpInit := fun _ _ ↦ 0
  rDnInit := fun _ _ ↦ 0
  unitCap := epUnitCap
  gainFactor := fun _ ↦ 1
  hpFraction := fun _ ↦ 1 / 4
  droopConst := epDroop
  inertiaConst := epInertia
  vsmCap := 100
  droopConvCap := 100
  vsmInertia := 4
  sysDamping := 3
  baseFreq := 50
  rocofLim := 1 / 2
  qssLim := 1 / 5
  fLim := fun _ _ ↦ 6
  rLim := fun _ _ ↦ 22
  mLim := fun _ _ ↦ 8

private def epOnU0 : Fin 4 → ℝ
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1

private def epOnU : Fin 2 → Fin 4 → ℝ
  | 0, t => epOnU0 t
  | 1, _ => 1

private def epOnY : Fin 2 → Fin 4 → ℝ
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 1
  | 1, _ => 0

private def epOnZ : Fin 2 → Fin 4 → ℝ
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 0
  | 1, _ => 0

private def epOnP : Fin 2 → Fin 4 → ℝ
  | 0, t => 20 * epOnU0 t
  | 1, t => 80 - 20 * epOnU0 t

private def epOnDeltaDA : Fin 2 → Fin 4 → ℝ
  | 0, _ => 0
  | 1, t => 3 - 2 * epOnU0 t

private noncomputable def epOnSchedule : StochUCSchedule (Fin 2) (Fin 2) Unit Unit 4 where
  p := epOnP
  u := epOnU
  y := epOnY
  z := epOnZ
  w := fun _ _ ↦ 20
  deltaDA := epOnDeltaDA
  deltaRT := fun n _ t ↦ epOnDeltaDA n t
  rUp := fun _ _ _ ↦ 0
  rDn := fun _ _ _ ↦ 0
  wSpill := fun _ _ _ ↦ 0
  lShed := fun _ _ _ ↦ 0
  kGain := fun i _ t ↦ (epUnitCap i / 500) * epOnU i t
  fSys := fun _ t ↦ (25 / 4 : ℝ) + (1 / 2 : ℝ) * epOnU0 t
  rSys := fun _ t ↦ (25 : ℝ) + 2 * epOnU0 t
  mSys := fun _ t ↦ (6 : ℝ) + epOnU0 t

private def epOffMinUp : Fin 2 → ℕ
  | 0 => 1 | 1 => 3

private def epOffMinDown : Fin 2 → ℕ
  | 0 => 3 | 1 => 3

private def epOffUInit : Fin 2 → ℝ
  | 0 => 1 | 1 => 1

private def epOffPInit : Fin 2 → ℝ
  | 0 => 20 | 1 => 60

private noncomputable def epOffParams : StochUCParams (Fin 2) (Fin 2) Unit Unit 4 :=
  { epParams with
    minUpDur := epOffMinUp
    minDownDur := epOffMinDown
    uInit := epOffUInit
    pInit := epOffPInit }

private def epOffU0 : Fin 4 → ℝ
  | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 0

private def epOffU : Fin 2 → Fin 4 → ℝ
  | 0, t => epOffU0 t
  | 1, _ => 1

private def epOffY : Fin 2 → Fin 4 → ℝ
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 0
  | 1, _ => 0

private def epOffZ : Fin 2 → Fin 4 → ℝ
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 0 | 0, 3 => 1
  | 1, _ => 0

private def epOffP : Fin 2 → Fin 4 → ℝ
  | 0, t => 20 * epOffU0 t
  | 1, t => 80 - 20 * epOffU0 t

private def epOffDeltaDA : Fin 2 → Fin 4 → ℝ
  | 0, _ => 0
  | 1, t => 3 - 2 * epOffU0 t

private noncomputable def epOffSchedule : StochUCSchedule (Fin 2) (Fin 2) Unit Unit 4 where
  p := epOffP
  u := epOffU
  y := epOffY
  z := epOffZ
  w := fun _ _ ↦ 20
  deltaDA := epOffDeltaDA
  deltaRT := fun n _ t ↦ epOffDeltaDA n t
  rUp := fun _ _ _ ↦ 0
  rDn := fun _ _ _ ↦ 0
  wSpill := fun _ _ _ ↦ 0
  lShed := fun _ _ _ ↦ 0
  kGain := fun i _ t ↦ (epUnitCap i / 500) * epOffU i t
  fSys := fun _ t ↦ (25 / 4 : ℝ) + (1 / 2 : ℝ) * epOffU0 t
  rSys := fun _ t ↦ (25 : ℝ) + 2 * epOffU0 t
  mSys := fun _ t ↦ (6 : ℝ) + epOffU0 t

private lemma epParams_totalSysCap : totalSysCap epParams = 500 := by
  rw [totalSysCap_def, Fin.sum_univ_two]
  simp [epParams, epUnitCap]
  norm_num

private lemma epOffParams_totalSysCap : totalSysCap epOffParams = 500 := by
  rw [totalSysCap_def, Fin.sum_univ_two]
  simp [epOffParams, epParams, epUnitCap]
  norm_num

private lemma ep_convUnits_0 : convUnitsAtBus epParams.genBus (0 : Fin 2) = {0} := by
  ext i; rw [mem_convUnitsAtBus, Finset.mem_singleton]; fin_cases i <;> decide

private lemma ep_convUnits_1 : convUnitsAtBus epParams.genBus (1 : Fin 2) = {1} := by
  ext i; rw [mem_convUnitsAtBus, Finset.mem_singleton]; fin_cases i <;> decide

private lemma ep_windUnits_0 : windUnitsAtBus epParams.windBus (0 : Fin 2) = {()} := by
  ext ⟨⟩; rw [mem_windUnitsAtBus, Finset.mem_singleton]; simp [epParams]

private lemma ep_windUnits_1 : windUnitsAtBus epParams.windBus (1 : Fin 2) = ∅ := by
  ext ⟨⟩; rw [mem_windUnitsAtBus]; simp [epParams]

private lemma ep_outNeighbors_0 : outNeighbors epParams.lines (0 : Fin 2) = {1} := by
  ext m; rw [mem_outNeighbors, Finset.mem_singleton]; fin_cases m <;> decide

private lemma ep_outNeighbors_1 : outNeighbors epParams.lines (1 : Fin 2) = {0} := by
  ext m; rw [mem_outNeighbors, Finset.mem_singleton]; fin_cases m <;> decide

private lemma ep_underdamped (M Rg Fg : ℝ) (hM : 0 < M) (hD : 0 ≤ 3 + Fg)
    (hDR : 0 < 3 + Rg) (hFR : Fg < Rg) (hsq : (M + 2 * (3 + Fg)) ^ 2 < 4 * M * 2 * (3 + Rg)) :
    IsUnderdampedSys M 2 3 Rg Fg := by
  rw [isUnderdampedSys_iff, dampingRatio_def]
  refine ⟨hM, by norm_num, hDR, hD, hFR, ?_⟩
  rw [div_lt_one (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos hM two_pos) hDR)))]
  rw [← sq_lt_sq₀ (add_nonneg hM.le (mul_nonneg two_pos.le hD))
    (mul_nonneg two_pos.le (Real.sqrt_nonneg _))]
  rw [mul_pow, Real.sq_sqrt (mul_pos (mul_pos hM two_pos) hDR).le]
  linarith

private lemma ep_exact_freq_off :
    IsUnderdampedSys 10 2 3 25 (25 / 4) ∧
      IsExactFreqConstrained entsoeThresholds 10 2 3 25 (25 / 4) (1 / 50) := by
  have hUnd : IsUnderdampedSys 10 2 3 25 (25 / 4) :=
    ep_underdamped 10 25 (25 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  refine ⟨hUnd, ?_⟩
  rw [isExactFreqConstrained_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [isNadirConstrained_iff, freqNadir_def, entsoeThresholds_baseFreq,
      entsoeThresholds_nadirLim]
    have hexp_le : Real.exp (-dampingRatio 10 2 3 25 (25 / 4) * naturalFreq 10 2 3 25 *
        nadirTime 10 2 3 25 (25 / 4)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hpos : 0 < dampingRatio 10 2 3 25 (25 / 4) * naturalFreq 10 2 3 25 *
          nadirTime 10 2 3 25 (25 / 4) :=
        mul_pos (mul_pos hUnd.dampingRatio_pos hUnd.naturalFreq_pos) (nadirTime_pos hUnd)
      linarith
    have hA_lt : Real.sqrt (2 * (25 - 25 / 4) / 10) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hval_nonneg : 0 ≤ 1 + Real.sqrt (2 * (25 - 25 / 4) / 10) *
        Real.exp (-dampingRatio 10 2 3 25 (25 / 4) * naturalFreq 10 2 3 25 *
          nadirTime 10 2 3 25 (25 / 4)) := by positivity
    have h1_lt : 1 + Real.sqrt (2 * (25 - 25 / 4) / 10) *
        Real.exp (-dampingRatio 10 2 3 25 (25 / 4) * naturalFreq 10 2 3 25 *
          nadirTime 10 2 3 25 (25 / 4)) < 3 := by
      have := mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg (2 * (25 - 25 / 4) / 10))
      linarith
    rw [show (50 : ℝ) * (-((1 / 50 : ℝ) / (3 + 25)) * (1 + Real.sqrt (2 * (25 - 25 / 4) / 10) *
          Real.exp (-dampingRatio 10 2 3 25 (25 / 4) * naturalFreq 10 2 3 25 *
            nadirTime 10 2 3 25 (25 / 4)))) =
        -((1 / 28 : ℝ) * (1 + Real.sqrt (2 * (25 - 25 / 4) / 10) *
          Real.exp (-dampingRatio 10 2 3 25 (25 / 4) * naturalFreq 10 2 3 25 *
            nadirTime 10 2 3 25 (25 / 4)))) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) hval_nonneg)]
    linarith
  · rw [isRocofConstrained_iff, entsoeThresholds_baseFreq, entsoeThresholds_rocofLim]
    norm_num
  · rw [isQssConstrained_iff, entsoeThresholds_baseFreq, entsoeThresholds_qssLim]
    norm_num

private lemma ep_exact_freq_on :
    IsUnderdampedSys 11 2 3 27 (27 / 4) ∧
      IsExactFreqConstrained entsoeThresholds 11 2 3 27 (27 / 4) (1 / 50) := by
  have hUnd : IsUnderdampedSys 11 2 3 27 (27 / 4) :=
    ep_underdamped 11 27 (27 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  refine ⟨hUnd, ?_⟩
  rw [isExactFreqConstrained_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [isNadirConstrained_iff, freqNadir_def, entsoeThresholds_baseFreq,
      entsoeThresholds_nadirLim]
    have hexp_le : Real.exp (-dampingRatio 11 2 3 27 (27 / 4) * naturalFreq 11 2 3 27 *
        nadirTime 11 2 3 27 (27 / 4)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hpos : 0 < dampingRatio 11 2 3 27 (27 / 4) * naturalFreq 11 2 3 27 *
          nadirTime 11 2 3 27 (27 / 4) :=
        mul_pos (mul_pos hUnd.dampingRatio_pos hUnd.naturalFreq_pos) (nadirTime_pos hUnd)
      linarith
    have hA_lt : Real.sqrt (2 * (27 - 27 / 4) / 11) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hval_nonneg : 0 ≤ 1 + Real.sqrt (2 * (27 - 27 / 4) / 11) *
        Real.exp (-dampingRatio 11 2 3 27 (27 / 4) * naturalFreq 11 2 3 27 *
          nadirTime 11 2 3 27 (27 / 4)) := by positivity
    have h1_lt : 1 + Real.sqrt (2 * (27 - 27 / 4) / 11) *
        Real.exp (-dampingRatio 11 2 3 27 (27 / 4) * naturalFreq 11 2 3 27 *
          nadirTime 11 2 3 27 (27 / 4)) < 3 := by
      have := mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg (2 * (27 - 27 / 4) / 11))
      linarith
    rw [show (50 : ℝ) * (-((1 / 50 : ℝ) / (3 + 27)) * (1 + Real.sqrt (2 * (27 - 27 / 4) / 11) *
          Real.exp (-dampingRatio 11 2 3 27 (27 / 4) * naturalFreq 11 2 3 27 *
            nadirTime 11 2 3 27 (27 / 4)))) =
        -((1 / 30 : ℝ) * (1 + Real.sqrt (2 * (27 - 27 / 4) / 11) *
          Real.exp (-dampingRatio 11 2 3 27 (27 / 4) * naturalFreq 11 2 3 27 *
            nadirTime 11 2 3 27 (27 / 4)))) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) hval_nonneg)]
    linarith
  · rw [isRocofConstrained_iff, entsoeThresholds_baseFreq, entsoeThresholds_rocofLim]
    norm_num
  · rw [isQssConstrained_iff, entsoeThresholds_baseFreq, entsoeThresholds_qssLim]
    norm_num

private lemma epOnSchedule_isEndpointMinOnline :
    IsEndpointMinOnline (by decide : 0 < 4) epParams epOnSchedule := by
  rw [isEndpointMinOnline_iff]
  intro i t
  rcases i with ⟨_ | _ | _, hi⟩
  · have hi0 : (⟨0, hi⟩ : Fin 2) = 0 := rfl
    rw [hi0]
    rcases t with ⟨_ | _ | _ | _ | _, ht⟩
    · have hm : minDurEndpoint (by decide : 0 < 4) (epParams.minUpDur 0) ⟨0, ht⟩ = 2 := by
        ext; simp [minDurEndpoint_def, epParams, epOnMinUp]
      rw [hm]; simp [prevPeriod_def, epParams, epOnUInit, epOnSchedule, epOnU, epOnU0]
    · have hm : minDurEndpoint (by decide : 0 < 4) (epParams.minUpDur 0) ⟨1, ht⟩ = 3 := by
        ext; simp [minDurEndpoint_def, epParams, epOnMinUp]
      rw [hm]; simp [prevPeriod_def, epParams, epOnUInit, epOnSchedule, epOnU, epOnU0]
    · have hm : minDurEndpoint (by decide : 0 < 4) (epParams.minUpDur 0) ⟨2, ht⟩ = 3 := by
        ext; simp [minDurEndpoint_def, epParams, epOnMinUp]
      rw [hm]; simp [prevPeriod_def, epParams, epOnUInit, epOnSchedule, epOnU, epOnU0]
    · have hm : minDurEndpoint (by decide : 0 < 4) (epParams.minUpDur 0) ⟨3, ht⟩ = 3 := by
        ext; simp [minDurEndpoint_def, epParams, epOnMinUp]
      rw [hm]; simp [prevPeriod_def, epParams, epOnUInit, epOnSchedule, epOnU, epOnU0]
    · omega
  · have hi1 : (⟨1, hi⟩ : Fin 2) = 1 := rfl
    rw [hi1]
    fin_cases t <;> simp [prevPeriod_def, epParams, epOnUInit, epOnSchedule, epOnU]
  · omega

private lemma epOnSchedule_isEndpointMinOffline :
    IsEndpointMinOffline (by decide : 0 < 4) epParams epOnSchedule := by
  rw [isEndpointMinOffline_iff]
  intro i t
  rcases i with ⟨_ | _ | _, hi⟩
  · have hi0 : (⟨0, hi⟩ : Fin 2) = 0 := rfl
    rw [hi0]
    rcases t with ⟨_ | _ | _ | _ | _, ht⟩
    · have hm : minDurEndpoint (by decide : 0 < 4) (epParams.minDownDur 0) ⟨0, ht⟩ = 0 := by
        ext; simp [minDurEndpoint_def, epParams, epOnMinDown]
      rw [hm]; simp [prevPeriod_def, epParams, epOnUInit, epOnSchedule, epOnU, epOnU0]
    · have hm : minDurEndpoint (by decide : 0 < 4) (epParams.minDownDur 0) ⟨1, ht⟩ = 1 := by
        ext; simp [minDurEndpoint_def, epParams, epOnMinDown]
      rw [hm]; simp [prevPeriod_def, epParams, epOnUInit, epOnSchedule, epOnU, epOnU0]
    · have hm : minDurEndpoint (by decide : 0 < 4) (epParams.minDownDur 0) ⟨2, ht⟩ = 2 := by
        ext; simp [minDurEndpoint_def, epParams, epOnMinDown]
      rw [hm]; simp [prevPeriod_def, epParams, epOnUInit, epOnSchedule, epOnU, epOnU0]
    · have hm : minDurEndpoint (by decide : 0 < 4) (epParams.minDownDur 0) ⟨3, ht⟩ = 3 := by
        ext; simp [minDurEndpoint_def, epParams, epOnMinDown]
      rw [hm]; simp [prevPeriod_def, epParams, epOnUInit, epOnSchedule, epOnU, epOnU0]
    · omega
  · have hi1 : (⟨1, hi⟩ : Fin 2) = 1 := rfl
    rw [hi1]
    fin_cases t <;> simp [prevPeriod_def, epParams, epOnUInit, epOnSchedule, epOnU]
  · omega

private lemma epOffSchedule_isEndpointMinOnline :
    IsEndpointMinOnline (by decide : 0 < 4) epOffParams epOffSchedule := by
  rw [isEndpointMinOnline_iff]
  intro i t
  rcases i with ⟨_ | _ | _, hi⟩
  · have hi0 : (⟨0, hi⟩ : Fin 2) = 0 := rfl
    rw [hi0]
    rcases t with ⟨_ | _ | _ | _ | _, ht⟩
    · have hm : minDurEndpoint (by decide : 0 < 4) (epOffParams.minUpDur 0) ⟨0, ht⟩ = 0 := by
        ext; simp [minDurEndpoint_def, epOffParams, epOffMinUp]
      rw [hm]; simp [prevPeriod_def, epOffParams, epOffUInit, epOffSchedule, epOffU, epOffU0]
    · have hm : minDurEndpoint (by decide : 0 < 4) (epOffParams.minUpDur 0) ⟨1, ht⟩ = 1 := by
        ext; simp [minDurEndpoint_def, epOffParams, epOffMinUp]
      rw [hm]; simp [prevPeriod_def, epOffParams, epOffUInit, epOffSchedule, epOffU, epOffU0]
    · have hm : minDurEndpoint (by decide : 0 < 4) (epOffParams.minUpDur 0) ⟨2, ht⟩ = 2 := by
        ext; simp [minDurEndpoint_def, epOffParams, epOffMinUp]
      rw [hm]; simp [prevPeriod_def, epOffParams, epOffUInit, epOffSchedule, epOffU, epOffU0]
    · have hm : minDurEndpoint (by decide : 0 < 4) (epOffParams.minUpDur 0) ⟨3, ht⟩ = 3 := by
        ext; simp [minDurEndpoint_def, epOffParams, epOffMinUp]
      rw [hm]; simp [prevPeriod_def, epOffParams, epOffUInit, epOffSchedule, epOffU, epOffU0]
    · omega
  · have hi1 : (⟨1, hi⟩ : Fin 2) = 1 := rfl
    rw [hi1]
    fin_cases t <;> simp [prevPeriod_def, epOffParams, epOffUInit, epOffSchedule, epOffU]
  · omega

private lemma epOffSchedule_isEndpointMinOffline :
    IsEndpointMinOffline (by decide : 0 < 4) epOffParams epOffSchedule := by
  rw [isEndpointMinOffline_iff]
  intro i t
  rcases i with ⟨_ | _ | _, hi⟩
  · have hi0 : (⟨0, hi⟩ : Fin 2) = 0 := rfl
    rw [hi0]
    rcases t with ⟨_ | _ | _ | _ | _, ht⟩
    · have hm : minDurEndpoint (by decide : 0 < 4) (epOffParams.minDownDur 0) ⟨0, ht⟩ = 2 := by
        ext; simp [minDurEndpoint_def, epOffParams, epOffMinDown]
      rw [hm]; simp [prevPeriod_def, epOffParams, epOffUInit, epOffSchedule, epOffU, epOffU0]
    · have hm : minDurEndpoint (by decide : 0 < 4) (epOffParams.minDownDur 0) ⟨1, ht⟩ = 3 := by
        ext; simp [minDurEndpoint_def, epOffParams, epOffMinDown]
      rw [hm]; simp [prevPeriod_def, epOffParams, epOffUInit, epOffSchedule, epOffU, epOffU0]
    · have hm : minDurEndpoint (by decide : 0 < 4) (epOffParams.minDownDur 0) ⟨2, ht⟩ = 3 := by
        ext; simp [minDurEndpoint_def, epOffParams, epOffMinDown]
      rw [hm]; simp [prevPeriod_def, epOffParams, epOffUInit, epOffSchedule, epOffU, epOffU0]
    · have hm : minDurEndpoint (by decide : 0 < 4) (epOffParams.minDownDur 0) ⟨3, ht⟩ = 3 := by
        ext; simp [minDurEndpoint_def, epOffParams, epOffMinDown]
      rw [hm]; simp [prevPeriod_def, epOffParams, epOffUInit, epOffSchedule, epOffU, epOffU0]
    · omega
  · have hi1 : (⟨1, hi⟩ : Fin 2) = 1 := rfl
    rw [hi1]
    fin_cases t <;> simp [prevPeriod_def, epOffParams, epOffUInit, epOffSchedule, epOffU]
  · omega

private lemma epOnSchedule_isEndpointStochUCFeasible :
    IsEndpointStochUCFeasible (by decide : 0 < 4) epParams epOnSchedule := by
  rw [isEndpointStochUCFeasible_iff, isEndpointBaseUCFeasible_iff, isLinearFreqConstrained_iff]
  refine ⟨⟨?_, ?_, epOnSchedule_isEndpointMinOnline, epOnSchedule_isEndpointMinOffline,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [isDayAheadPowerBalanced_iff]
    intro n t
    rcases n with ⟨_ | _ | _, hn⟩
    · have hn0 : (⟨0, hn⟩ : Fin 2) = 0 := rfl
      rw [hn0, ep_convUnits_0, ep_windUnits_0, ep_outNeighbors_0]
      fin_cases t <;> simp [epParams, epOnSchedule, epOnP, epOnU0, epOnDeltaDA] <;> norm_num
    · have hn1 : (⟨1, hn⟩ : Fin 2) = 1 := rfl
      rw [hn1, ep_convUnits_1, ep_windUnits_1, ep_outNeighbors_1]
      fin_cases t <;> simp [epParams, epOnSchedule, epOnP, epOnU0, epOnDeltaDA] <;> norm_num
    · omega
  · rw [isDayAheadFlowBounded_iff]
    intro e he t
    simp only [epParams, epLines, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> fin_cases t <;>
      simp [epParams, epOnSchedule, epOnDeltaDA, epOnU0] <;> norm_num
  · rw [isStartUpShutDownValid_iff]
    constructor <;> intro i t <;> fin_cases i <;> fin_cases t <;>
      simp [prevPeriod_def, epParams, epOnUInit, epOnSchedule, epOnU, epOnU0, epOnY, epOnZ]
  · rw [isRealTimeBalanced_iff]
    intro n _ t
    rcases n with ⟨_ | _ | _, hn⟩
    · have hn0 : (⟨0, hn⟩ : Fin 2) = 0 := rfl
      rw [hn0, ep_convUnits_0, ep_windUnits_0, ep_outNeighbors_0]
      simp [epParams, epOnSchedule]
    · have hn1 : (⟨1, hn⟩ : Fin 2) = 1 := rfl
      rw [hn1, ep_convUnits_1, ep_windUnits_1, ep_outNeighbors_1]
      simp [epParams, epOnSchedule]
    · omega
  · rw [isDispatchReserveBounded_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i _ t <;> fin_cases i <;> fin_cases t <;>
      simp [epParams, epPMin, epPMax, epOnSchedule, epOnP, epOnU, epOnU0] <;> norm_num
  · rw [isRampBounded_iff]
    constructor <;> intro i _ t <;> fin_cases i <;> fin_cases t <;>
      simp [prevPeriod_def, epParams, epRamp, epOnPInit, epOnSchedule, epOnP, epOnU0] <;> norm_num
  · rw [isRealTimeFlowBounded_iff]
    intro e he _ t
    simp only [epParams, epLines, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> fin_cases t <;>
      simp [epParams, epOnSchedule, epOnDeltaDA, epOnU0] <;> norm_num
  · rw [isSpillShedBounded_iff]
    exact ⟨fun _ _ _ ↦ by simp [epParams, epOnSchedule],
      fun _ _ _ ↦ by simp [epParams, epOnSchedule]⟩
  · rw [isFreqParamDefined_iff]
    have hcap := epParams_totalSysCap
    refine ⟨fun i _ t ↦ ?_, fun _ t ↦ ?_, fun _ t ↦ ?_, fun _ t ↦ ?_⟩
    · change (epUnitCap i / 500) * epOnU i t =
          ((epParams.unitCap i * epParams.gainFactor i) / totalSysCap epParams) *
            epOnU i t * epParams.avail i () t
      rw [hcap]; simp [epParams]
    · rw [Fin.sum_univ_two]
      fin_cases t <;>
        simp [epParams, epDroop, epUnitCap, epOnSchedule, epOnU, epOnU0] <;> norm_num
    · rw [Fin.sum_univ_two]
      fin_cases t <;>
        simp [epParams, epDroop, epUnitCap, epOnSchedule, epOnU, epOnU0] <;> norm_num
    · rw [Fin.sum_univ_two]
      fin_cases t <;>
        simp [epParams, epInertia, epUnitCap, epOnSchedule, epOnU, epOnU0] <;> norm_num
  · rw [isVarDomainValid_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i t; fin_cases i <;> fin_cases t <;> simp [epOnSchedule, epOnP, epOnU0] <;> norm_num
    · intro _ _; simp [epOnSchedule]
    · intro n t; fin_cases n <;> fin_cases t <;> simp [epOnSchedule, epOnDeltaDA, epOnU0] <;>
        norm_num
    · intro i _ t; fin_cases i <;> fin_cases t <;>
        simp [epOnSchedule, epUnitCap, epOnU, epOnU0] <;> norm_num
    · intro _ _ _; simp [epOnSchedule]
    · intro _ _ _; simp [epOnSchedule]
    · intro _ _ _; simp [epOnSchedule]
    · intro _ t; fin_cases t <;> simp [epOnSchedule, epOnU0] <;> norm_num
    · intro i
      refine ⟨?_, ?_, ?_⟩ <;> rw [PaperLib.UnitCommitment.isBinaryVec_iff] <;> intro t <;>
        fin_cases i <;> fin_cases t <;>
        simp [epOnSchedule, epOnU, epOnU0, epOnY, epOnZ]
  · intro _ t; fin_cases t <;> simp [epParams, epOnSchedule, epOnU0] <;> norm_num
  · intro _ t; fin_cases t <;> simp [epParams, epOnSchedule, epOnU0] <;> norm_num
  · intro _ t; fin_cases t <;> simp [epParams, epOnSchedule, epOnU0] <;> norm_num

private lemma epOffSchedule_isEndpointStochUCFeasible :
    IsEndpointStochUCFeasible (by decide : 0 < 4) epOffParams epOffSchedule := by
  rw [isEndpointStochUCFeasible_iff, isEndpointBaseUCFeasible_iff, isLinearFreqConstrained_iff]
  refine ⟨⟨?_, ?_, epOffSchedule_isEndpointMinOnline, epOffSchedule_isEndpointMinOffline,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [isDayAheadPowerBalanced_iff]
    intro n t
    have hcu0 : convUnitsAtBus epOffParams.genBus (0 : Fin 2) = {0} := ep_convUnits_0
    have hcu1 : convUnitsAtBus epOffParams.genBus (1 : Fin 2) = {1} := ep_convUnits_1
    have hwu0 : windUnitsAtBus epOffParams.windBus (0 : Fin 2) = {()} := ep_windUnits_0
    have hwu1 : windUnitsAtBus epOffParams.windBus (1 : Fin 2) = ∅ := ep_windUnits_1
    have hon0 : outNeighbors epOffParams.lines (0 : Fin 2) = {1} := ep_outNeighbors_0
    have hon1 : outNeighbors epOffParams.lines (1 : Fin 2) = {0} := ep_outNeighbors_1
    rcases n with ⟨_ | _ | _, hn⟩
    · have hn0 : (⟨0, hn⟩ : Fin 2) = 0 := rfl
      rw [hn0, hcu0, hwu0, hon0]
      fin_cases t <;> simp [epOffParams, epParams, epOffSchedule, epOffP, epOffU0, epOffDeltaDA] <;>
        norm_num
    · have hn1 : (⟨1, hn⟩ : Fin 2) = 1 := rfl
      rw [hn1, hcu1, hwu1, hon1]
      fin_cases t <;> simp [epOffParams, epParams, epOffSchedule, epOffP, epOffU0, epOffDeltaDA] <;>
        norm_num
    · omega
  · rw [isDayAheadFlowBounded_iff]
    intro e he t
    simp only [epOffParams, epParams, epLines, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> fin_cases t <;>
      simp [epOffParams, epParams, epOffSchedule, epOffDeltaDA, epOffU0] <;> norm_num
  · rw [isStartUpShutDownValid_iff]
    constructor <;> intro i t <;> fin_cases i <;> fin_cases t <;>
      simp [prevPeriod_def, epOffParams, epOffUInit, epOffSchedule, epOffU, epOffU0,
        epOffY, epOffZ]
  · rw [isRealTimeBalanced_iff]
    intro n _ t
    have hcu0 : convUnitsAtBus epOffParams.genBus (0 : Fin 2) = {0} := ep_convUnits_0
    have hcu1 : convUnitsAtBus epOffParams.genBus (1 : Fin 2) = {1} := ep_convUnits_1
    have hwu0 : windUnitsAtBus epOffParams.windBus (0 : Fin 2) = {()} := ep_windUnits_0
    have hwu1 : windUnitsAtBus epOffParams.windBus (1 : Fin 2) = ∅ := ep_windUnits_1
    have hon0 : outNeighbors epOffParams.lines (0 : Fin 2) = {1} := ep_outNeighbors_0
    have hon1 : outNeighbors epOffParams.lines (1 : Fin 2) = {0} := ep_outNeighbors_1
    rcases n with ⟨_ | _ | _, hn⟩
    · have hn0 : (⟨0, hn⟩ : Fin 2) = 0 := rfl
      rw [hn0, hcu0, hwu0, hon0]
      simp [epOffParams, epParams, epOffSchedule]
    · have hn1 : (⟨1, hn⟩ : Fin 2) = 1 := rfl
      rw [hn1, hcu1, hwu1, hon1]
      simp [epOffParams, epParams, epOffSchedule]
    · omega
  · rw [isDispatchReserveBounded_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i _ t <;> fin_cases i <;> fin_cases t <;>
      simp [epOffParams, epParams, epPMin, epPMax, epOffSchedule, epOffP, epOffU, epOffU0] <;>
      norm_num
  · rw [isRampBounded_iff]
    constructor <;> intro i _ t <;> fin_cases i <;> fin_cases t <;>
      simp [prevPeriod_def, epOffParams, epParams, epRamp, epOffPInit, epOffSchedule,
        epOffP, epOffU0] <;> norm_num
  · rw [isRealTimeFlowBounded_iff]
    intro e he _ t
    simp only [epOffParams, epParams, epLines, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> fin_cases t <;>
      simp [epOffParams, epParams, epOffSchedule, epOffDeltaDA, epOffU0] <;> norm_num
  · rw [isSpillShedBounded_iff]
    exact ⟨fun _ _ _ ↦ by simp [epOffParams, epParams, epOffSchedule],
      fun _ _ _ ↦ by simp [epOffParams, epParams, epOffSchedule]⟩
  · rw [isFreqParamDefined_iff]
    have hcap := epOffParams_totalSysCap
    refine ⟨fun i _ t ↦ ?_, fun _ t ↦ ?_, fun _ t ↦ ?_, fun _ t ↦ ?_⟩
    · change (epUnitCap i / 500) * epOffU i t =
          ((epOffParams.unitCap i * epOffParams.gainFactor i) / totalSysCap epOffParams) *
            epOffU i t * epOffParams.avail i () t
      rw [hcap]; simp [epOffParams, epParams]
    · rw [Fin.sum_univ_two]
      fin_cases t <;> simp [epOffParams, epParams, epDroop, epUnitCap, epOffSchedule, epOffU,
        epOffU0] <;> norm_num
    · rw [Fin.sum_univ_two]
      fin_cases t <;> simp [epOffParams, epParams, epDroop, epUnitCap, epOffSchedule, epOffU,
        epOffU0] <;> norm_num
    · rw [Fin.sum_univ_two]
      fin_cases t <;> simp [epOffParams, epParams, epInertia, epUnitCap, epOffSchedule, epOffU,
        epOffU0] <;> norm_num
  · rw [isVarDomainValid_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i t; fin_cases i <;> fin_cases t <;> simp [epOffSchedule, epOffP, epOffU0] <;>
        norm_num
    · intro _ _; simp [epOffSchedule]
    · intro n t; fin_cases n <;> fin_cases t <;> simp [epOffSchedule, epOffDeltaDA, epOffU0] <;>
        norm_num
    · intro i _ t; fin_cases i <;> fin_cases t <;>
        simp [epOffSchedule, epUnitCap, epOffU, epOffU0] <;> norm_num
    · intro _ _ _; simp [epOffSchedule]
    · intro _ _ _; simp [epOffSchedule]
    · intro _ _ _; simp [epOffSchedule]
    · intro _ t; fin_cases t <;> simp [epOffSchedule, epOffU0] <;> norm_num
    · intro i
      refine ⟨?_, ?_, ?_⟩ <;> rw [PaperLib.UnitCommitment.isBinaryVec_iff] <;> intro t <;>
        fin_cases i <;> fin_cases t <;>
        simp [epOffSchedule, epOffU, epOffU0, epOffY, epOffZ]
  · intro _ t; fin_cases t <;> simp [epOffParams, epParams, epOffSchedule, epOffU0] <;> norm_num
  · intro _ t; fin_cases t <;> simp [epOffParams, epParams, epOffSchedule, epOffU0] <;> norm_num
  · intro _ t; fin_cases t <;> simp [epOffParams, epParams, epOffSchedule, epOffU0] <;> norm_num

/-- Endpoint-only minimum online time formulation with `T = 4`, `minUpDur 0 = 3`, and
`minDownDur 0 = 1` admits a non-degenerate two-bus, two-generator, positive-demand,
positive-outage, nonzero-line-flow UC schedule satisfying `IsEndpointStochUCFeasible`,
underdamped dynamics, and `IsExactFreqConstrained entsoeThresholds` whose switching unit starts
up at `t = 1` and immediately shuts down at `t = 2`, violating `IsMinOnlineTime`. -/
theorem min_on_endpoint_counterexample :
    ∃ (P : StochUCParams (Fin 2) (Fin 2) Unit Unit 4)
      (S : StochUCSchedule (Fin 2) (Fin 2) Unit Unit 4),
      IsSymmetricGrid P ∧
      P.lines.Nonempty ∧
      Optimization.IsProbWeights P.prob ∧
      (∀ i, 1 ≤ P.minUpDur i ∧ 1 ≤ P.minDownDur i ∧ 0 < P.pMin i ∧ P.pMin i < P.pMax i) ∧
      (∀ n t, 0 < P.demand n t) ∧
      (∀ ξ t, 0 < P.outageLoss ξ t) ∧
      0 < ucExpectedCost P S ∧
      (∀ ξ t,
        IsUnderdampedSys (S.mSys ξ t + P.vsmInertia) 2 P.sysDamping (S.rSys ξ t) (S.fSys ξ t) ∧
        IsExactFreqConstrained entsoeThresholds (S.mSys ξ t + P.vsmInertia) 2 P.sysDamping
          (S.rSys ξ t) (S.fSys ξ t) (P.outageLoss ξ t)) ∧
      IsEndpointStochUCFeasible (by decide : 0 < 4) P S ∧
      ¬ IsMinOnlineTime P S := by
  refine ⟨epParams, epOnSchedule, ?_, ⟨(0, 1), by simp [epParams, epLines]⟩, ?_, ?_,
    fun _ _ ↦ by simp [epParams], fun _ _ ↦ by simp [epParams], ?_, ?_,
    epOnSchedule_isEndpointStochUCFeasible, ?_⟩
  · rw [isSymmetricGrid_iff]
    refine ⟨fun n m ↦ ?_, fun _ _ ↦ rfl⟩
    fin_cases n <;> fin_cases m <;> decide
  · rw [Optimization.isProbWeights_iff]
    exact ⟨fun _ ↦ by simp [epParams], by simp [epParams]⟩
  · intro i
    fin_cases i <;> simp [epParams, epOnMinUp, epOnMinDown, epPMin, epPMax] <;> norm_num
  · rw [ucExpectedCost_def, dayAheadCost_def, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Fin.sum_univ_two, scenarioPeriodRecourseCost_def, epParams, epOnSchedule, epCostDA,
      epOnP, epOnU0, epOnY, epOnZ]
    norm_num
  · intro _ t
    rcases t with ⟨_ | _ | _ | _ | _, ht⟩
    · have hm : epOnSchedule.mSys () ⟨0, ht⟩ + epParams.vsmInertia = 10 := by
        simp [epOnSchedule, epOnU0, epParams]; norm_num
      have hr : epOnSchedule.rSys () ⟨0, ht⟩ = 25 := by
        simp [epOnSchedule, epOnU0]
      have hf : epOnSchedule.fSys () ⟨0, ht⟩ = 25 / 4 := by
        simp [epOnSchedule, epOnU0]
      change IsUnderdampedSys (epOnSchedule.mSys () ⟨0, ht⟩ + epParams.vsmInertia) 2
          epParams.sysDamping (epOnSchedule.rSys () ⟨0, ht⟩) (epOnSchedule.fSys () ⟨0, ht⟩) ∧
        IsExactFreqConstrained entsoeThresholds
          (epOnSchedule.mSys () ⟨0, ht⟩ + epParams.vsmInertia) 2 epParams.sysDamping
          (epOnSchedule.rSys () ⟨0, ht⟩) (epOnSchedule.fSys () ⟨0, ht⟩)
          (epParams.outageLoss () ⟨0, ht⟩)
      rw [hm, hr, hf]; exact ep_exact_freq_off
    · have hm : epOnSchedule.mSys () ⟨1, ht⟩ + epParams.vsmInertia = 11 := by
        simp [epOnSchedule, epOnU0, epParams]; norm_num
      have hr : epOnSchedule.rSys () ⟨1, ht⟩ = 27 := by
        simp [epOnSchedule, epOnU0]; norm_num
      have hf : epOnSchedule.fSys () ⟨1, ht⟩ = 27 / 4 := by
        simp [epOnSchedule, epOnU0]; norm_num
      change IsUnderdampedSys (epOnSchedule.mSys () ⟨1, ht⟩ + epParams.vsmInertia) 2
          epParams.sysDamping (epOnSchedule.rSys () ⟨1, ht⟩) (epOnSchedule.fSys () ⟨1, ht⟩) ∧
        IsExactFreqConstrained entsoeThresholds
          (epOnSchedule.mSys () ⟨1, ht⟩ + epParams.vsmInertia) 2 epParams.sysDamping
          (epOnSchedule.rSys () ⟨1, ht⟩) (epOnSchedule.fSys () ⟨1, ht⟩)
          (epParams.outageLoss () ⟨1, ht⟩)
      rw [hm, hr, hf]; exact ep_exact_freq_on
    · have hm : epOnSchedule.mSys () ⟨2, ht⟩ + epParams.vsmInertia = 10 := by
        simp [epOnSchedule, epOnU0, epParams]; norm_num
      have hr : epOnSchedule.rSys () ⟨2, ht⟩ = 25 := by
        simp [epOnSchedule, epOnU0]
      have hf : epOnSchedule.fSys () ⟨2, ht⟩ = 25 / 4 := by
        simp [epOnSchedule, epOnU0]
      change IsUnderdampedSys (epOnSchedule.mSys () ⟨2, ht⟩ + epParams.vsmInertia) 2
          epParams.sysDamping (epOnSchedule.rSys () ⟨2, ht⟩) (epOnSchedule.fSys () ⟨2, ht⟩) ∧
        IsExactFreqConstrained entsoeThresholds
          (epOnSchedule.mSys () ⟨2, ht⟩ + epParams.vsmInertia) 2 epParams.sysDamping
          (epOnSchedule.rSys () ⟨2, ht⟩) (epOnSchedule.fSys () ⟨2, ht⟩)
          (epParams.outageLoss () ⟨2, ht⟩)
      rw [hm, hr, hf]; exact ep_exact_freq_off
    · have hm : epOnSchedule.mSys () ⟨3, ht⟩ + epParams.vsmInertia = 11 := by
        simp [epOnSchedule, epOnU0, epParams]; norm_num
      have hr : epOnSchedule.rSys () ⟨3, ht⟩ = 27 := by
        simp [epOnSchedule, epOnU0]; norm_num
      have hf : epOnSchedule.fSys () ⟨3, ht⟩ = 27 / 4 := by
        simp [epOnSchedule, epOnU0]; norm_num
      change IsUnderdampedSys (epOnSchedule.mSys () ⟨3, ht⟩ + epParams.vsmInertia) 2
          epParams.sysDamping (epOnSchedule.rSys () ⟨3, ht⟩) (epOnSchedule.fSys () ⟨3, ht⟩) ∧
        IsExactFreqConstrained entsoeThresholds
          (epOnSchedule.mSys () ⟨3, ht⟩ + epParams.vsmInertia) 2 epParams.sysDamping
          (epOnSchedule.rSys () ⟨3, ht⟩) (epOnSchedule.fSys () ⟨3, ht⟩)
          (epParams.outageLoss () ⟨3, ht⟩)
      rw [hm, hr, hf]; exact ep_exact_freq_on
    · omega
  · rw [isMinOnlineTime_iff]
    intro hOn
    have hbad := hOn 0 1 2 (by decide) (by simp [epParams, epOnMinUp])
    simp [prevPeriod_def, epParams, epOnUInit, epOnSchedule, epOnU, epOnU0] at hbad
    norm_num at hbad

/-- Endpoint-only minimum offline time formulation with `T = 4`, `minUpDur 0 = 1`, and
`minDownDur 0 = 3` admits a non-degenerate two-bus, two-generator, positive-demand,
positive-outage, nonzero-line-flow UC schedule satisfying `IsEndpointStochUCFeasible`,
underdamped dynamics, and `IsExactFreqConstrained entsoeThresholds` whose switching unit shuts
down at `t = 1` and immediately restarts at `t = 2`, violating `IsMinOfflineTime`. -/
theorem min_off_endpoint_counterexample :
    ∃ (P : StochUCParams (Fin 2) (Fin 2) Unit Unit 4)
      (S : StochUCSchedule (Fin 2) (Fin 2) Unit Unit 4),
      IsSymmetricGrid P ∧
      P.lines.Nonempty ∧
      Optimization.IsProbWeights P.prob ∧
      (∀ i, 1 ≤ P.minUpDur i ∧ 1 ≤ P.minDownDur i ∧ 0 < P.pMin i ∧ P.pMin i < P.pMax i) ∧
      (∀ n t, 0 < P.demand n t) ∧
      (∀ ξ t, 0 < P.outageLoss ξ t) ∧
      0 < ucExpectedCost P S ∧
      (∀ ξ t,
        IsUnderdampedSys (S.mSys ξ t + P.vsmInertia) 2 P.sysDamping (S.rSys ξ t) (S.fSys ξ t) ∧
        IsExactFreqConstrained entsoeThresholds (S.mSys ξ t + P.vsmInertia) 2 P.sysDamping
          (S.rSys ξ t) (S.fSys ξ t) (P.outageLoss ξ t)) ∧
      IsEndpointStochUCFeasible (by decide : 0 < 4) P S ∧
      ¬ IsMinOfflineTime P S := by
  refine ⟨epOffParams, epOffSchedule, ?_, ⟨(0, 1), by simp [epOffParams, epParams, epLines]⟩, ?_,
    ?_, fun _ _ ↦ by simp [epOffParams, epParams], fun _ _ ↦ by simp [epOffParams, epParams], ?_,
    ?_, epOffSchedule_isEndpointStochUCFeasible, ?_⟩
  · rw [isSymmetricGrid_iff]
    refine ⟨fun n m ↦ ?_, fun _ _ ↦ rfl⟩
    fin_cases n <;> fin_cases m <;> decide
  · rw [Optimization.isProbWeights_iff]
    exact ⟨fun _ ↦ by simp [epOffParams, epParams], by simp [epOffParams, epParams]⟩
  · intro i
    fin_cases i <;>
      simp [epOffParams, epParams, epOffMinUp, epOffMinDown, epPMin, epPMax] <;> norm_num
  · rw [ucExpectedCost_def, dayAheadCost_def, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Fin.sum_univ_two, scenarioPeriodRecourseCost_def, epOffParams, epParams,
      epOffSchedule, epCostDA, epOffP, epOffU0, epOffY, epOffZ]
    norm_num
  · intro _ t
    rcases t with ⟨_ | _ | _ | _ | _, ht⟩
    · have hm : epOffSchedule.mSys () ⟨0, ht⟩ + epOffParams.vsmInertia = 11 := by
        simp [epOffSchedule, epOffU0, epOffParams, epParams]; norm_num
      have hr : epOffSchedule.rSys () ⟨0, ht⟩ = 27 := by
        simp [epOffSchedule, epOffU0]; norm_num
      have hf : epOffSchedule.fSys () ⟨0, ht⟩ = 27 / 4 := by
        simp [epOffSchedule, epOffU0]; norm_num
      change IsUnderdampedSys (epOffSchedule.mSys () ⟨0, ht⟩ + epOffParams.vsmInertia) 2
          epOffParams.sysDamping (epOffSchedule.rSys () ⟨0, ht⟩) (epOffSchedule.fSys () ⟨0, ht⟩) ∧
        IsExactFreqConstrained entsoeThresholds
          (epOffSchedule.mSys () ⟨0, ht⟩ + epOffParams.vsmInertia) 2 epOffParams.sysDamping
          (epOffSchedule.rSys () ⟨0, ht⟩) (epOffSchedule.fSys () ⟨0, ht⟩)
          (epOffParams.outageLoss () ⟨0, ht⟩)
      rw [hm, hr, hf]; exact ep_exact_freq_on
    · have hm : epOffSchedule.mSys () ⟨1, ht⟩ + epOffParams.vsmInertia = 10 := by
        simp [epOffSchedule, epOffU0, epOffParams, epParams]; norm_num
      have hr : epOffSchedule.rSys () ⟨1, ht⟩ = 25 := by
        simp [epOffSchedule, epOffU0]
      have hf : epOffSchedule.fSys () ⟨1, ht⟩ = 25 / 4 := by
        simp [epOffSchedule, epOffU0]
      change IsUnderdampedSys (epOffSchedule.mSys () ⟨1, ht⟩ + epOffParams.vsmInertia) 2
          epOffParams.sysDamping (epOffSchedule.rSys () ⟨1, ht⟩) (epOffSchedule.fSys () ⟨1, ht⟩) ∧
        IsExactFreqConstrained entsoeThresholds
          (epOffSchedule.mSys () ⟨1, ht⟩ + epOffParams.vsmInertia) 2 epOffParams.sysDamping
          (epOffSchedule.rSys () ⟨1, ht⟩) (epOffSchedule.fSys () ⟨1, ht⟩)
          (epOffParams.outageLoss () ⟨1, ht⟩)
      rw [hm, hr, hf]; exact ep_exact_freq_off
    · have hm : epOffSchedule.mSys () ⟨2, ht⟩ + epOffParams.vsmInertia = 11 := by
        simp [epOffSchedule, epOffU0, epOffParams, epParams]; norm_num
      have hr : epOffSchedule.rSys () ⟨2, ht⟩ = 27 := by
        simp [epOffSchedule, epOffU0]; norm_num
      have hf : epOffSchedule.fSys () ⟨2, ht⟩ = 27 / 4 := by
        simp [epOffSchedule, epOffU0]; norm_num
      change IsUnderdampedSys (epOffSchedule.mSys () ⟨2, ht⟩ + epOffParams.vsmInertia) 2
          epOffParams.sysDamping (epOffSchedule.rSys () ⟨2, ht⟩) (epOffSchedule.fSys () ⟨2, ht⟩) ∧
        IsExactFreqConstrained entsoeThresholds
          (epOffSchedule.mSys () ⟨2, ht⟩ + epOffParams.vsmInertia) 2 epOffParams.sysDamping
          (epOffSchedule.rSys () ⟨2, ht⟩) (epOffSchedule.fSys () ⟨2, ht⟩)
          (epOffParams.outageLoss () ⟨2, ht⟩)
      rw [hm, hr, hf]; exact ep_exact_freq_on
    · have hm : epOffSchedule.mSys () ⟨3, ht⟩ + epOffParams.vsmInertia = 10 := by
        simp [epOffSchedule, epOffU0, epOffParams, epParams]; norm_num
      have hr : epOffSchedule.rSys () ⟨3, ht⟩ = 25 := by
        simp [epOffSchedule, epOffU0]
      have hf : epOffSchedule.fSys () ⟨3, ht⟩ = 25 / 4 := by
        simp [epOffSchedule, epOffU0]
      change IsUnderdampedSys (epOffSchedule.mSys () ⟨3, ht⟩ + epOffParams.vsmInertia) 2
          epOffParams.sysDamping (epOffSchedule.rSys () ⟨3, ht⟩) (epOffSchedule.fSys () ⟨3, ht⟩) ∧
        IsExactFreqConstrained entsoeThresholds
          (epOffSchedule.mSys () ⟨3, ht⟩ + epOffParams.vsmInertia) 2 epOffParams.sysDamping
          (epOffSchedule.rSys () ⟨3, ht⟩) (epOffSchedule.fSys () ⟨3, ht⟩)
          (epOffParams.outageLoss () ⟨3, ht⟩)
      rw [hm, hr, hf]; exact ep_exact_freq_off
    · omega
  · rw [isMinOfflineTime_iff]
    intro hOff
    have hbad := hOff 0 1 2 (by decide) (by simp [epOffParams, epOffMinDown])
    simp [prevPeriod_def, epOffParams, epOffUInit, epOffSchedule, epOffU, epOffU0] at hbad
    norm_num at hbad

end MinDurationErrata

/-! ### 2. Nadir Nonconvexity Counterexample and Sound PWL/Bound-Extraction Counterparts -/

section NadirConvexityErratum

private lemma underdamped_witness_point (M Rg Fg : ℝ) (hM : 0 < M) (hD : 0 ≤ (3 / 5 : ℝ) + Fg)
    (hDR : 0 < (3 / 5 : ℝ) + Rg) (hFR : Fg < Rg)
    (hsq : (M + 6 * ((3 / 5 : ℝ) + Fg)) ^ 2 < 4 * M * 6 * ((3 / 5 : ℝ) + Rg)) :
    IsUnderdampedSys M 6 (3 / 5) Rg Fg := by
  rw [isUnderdampedSys_iff, dampingRatio_def]
  refine ⟨hM, by norm_num, hDR, hD, hFR, ?_⟩
  rw [div_lt_one (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos hM (by norm_num)) hDR)))]
  rw [← sq_lt_sq₀ (add_nonneg hM.le (mul_nonneg (by norm_num) hD))
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
  rw [mul_pow, Real.sq_sqrt (mul_pos (mul_pos hM (by norm_num)) hDR).le]
  linarith

private lemma exp_lower_poly5 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

private lemma exp_lower_poly4 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

private lemma exp_upper_poly4 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * 5 / 96 := by
  have h := Real.exp_bound' hx0 hx1 (n := 4) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

private lemma abs_freqNadir_x1_lt :
    |freqNadir 8 6 (3 / 5) 4 3 1| <
      5 / 23 * (1 + (867 / 1000) / (18546211841 / 2400000000)) := by
  have hUnd : IsUnderdampedSys 8 6 (3 / 5) 4 3 :=
    underdamped_witness_point 8 4 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hA_sq : (6 : ℝ) * (4 - 3) / 8 = 3 / 4 := by norm_num
  have hA_ub : Real.sqrt (6 * (4 - 3) / 8) < 867 / 1000 := by
    rw [hA_sq, Real.sqrt_lt' (by norm_num)]; norm_num
  have hA_lb : 866 / 1000 < Real.sqrt (6 * (4 - 3) / 8) := by
    rw [hA_sq, Real.lt_sqrt (by norm_num)]; norm_num
  have hMT_eq : (8 : ℝ) * 6 * (3 / 5 + 4) = 1104 / 5 := by norm_num
  have h_zeta_wn : dampingRatio 8 6 (3 / 5) 4 3 * naturalFreq 8 6 (3 / 5) 4 = 37 / 120 := by
    rw [dampingRatio_def, naturalFreq_def, Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
    have h48 : (0 : ℝ) < 8 * 6 := by norm_num
    have hDR : (0 : ℝ) < 3 / 5 + 4 := by norm_num
    have h48s : Real.sqrt (8 * 6) ≠ 0 := (Real.sqrt_pos.mpr h48).ne'
    have hDRs : Real.sqrt (3 / 5 + 4) ≠ 0 := (Real.sqrt_pos.mpr hDR).ne'
    have hnum : (8 : ℝ) + 6 * (3 / 5 + 3) = 148 / 5 := by norm_num
    rw [hnum]
    calc (148 / 5 : ℝ) / (2 * (Real.sqrt (8 * 6) * Real.sqrt (3 / 5 + 4))) *
          (Real.sqrt (3 / 5 + 4) / Real.sqrt (8 * 6))
        = (74 / 5) / (Real.sqrt (8 * 6) * Real.sqrt (8 * 6)) := by field_simp; ring
      _ = (74 / 5) / (8 * 6) := by rw [Real.mul_self_sqrt h48.le]
      _ = 37 / 120 := by norm_num
  have h_z_t_wn : dampingRatio 8 6 (3 / 5) 4 3 * 6 * naturalFreq 8 6 (3 / 5) 4 = 37 / 20 := by
    have hmul : dampingRatio 8 6 (3 / 5) 4 3 * 6 * naturalFreq 8 6 (3 / 5) 4 =
        6 * (dampingRatio 8 6 (3 / 5) 4 3 * naturalFreq 8 6 (3 / 5) 4) := by ring
    rw [hmul, h_zeta_wn]; norm_num
  have h_arg_lt : (dampingRatio 8 6 (3 / 5) 4 3 * 6 * naturalFreq 8 6 (3 / 5) 4 - 1) /
      Real.sqrt (6 * (4 - 3) / 8) < 425 / 433 := by
    rw [h_z_t_wn, show (37 / 20 - 1 : ℝ) = 17 / 20 by norm_num,
      div_lt_iff₀ (lt_trans (by norm_num) hA_lb)]
    nlinarith
  have h_arg_ge : (-1 : ℝ) ≤ (dampingRatio 8 6 (3 / 5) 4 3 * 6 * naturalFreq 8 6 (3 / 5) 4 - 1) /
      Real.sqrt (6 * (4 - 3) / 8) := by
    rw [h_z_t_wn, le_div_iff₀ (lt_trans (by norm_num) hA_lb)]
    linarith
  have h_cos_lt : (dampingRatio 8 6 (3 / 5) 4 3 * 6 * naturalFreq 8 6 (3 / 5) 4 - 1) /
      Real.sqrt (6 * (4 - 3) / 8) < Real.cos (19 / 100) := by
    have hcos := Real.one_sub_sq_div_two_lt_cos (x := (19 / 100 : ℝ)) (by norm_num)
    have hnum : (425 / 433 : ℝ) < 1 - (19 / 100 : ℝ) ^ 2 / 2 := by norm_num
    linarith
  have h_arccos_gt : (19 / 100 : ℝ) <
      Real.arccos ((dampingRatio 8 6 (3 / 5) 4 3 * 6 * naturalFreq 8 6 (3 / 5) 4 - 1) /
        Real.sqrt (6 * (4 - 3) / 8)) := by
    have harc := Real.arccos_cos (by norm_num : (0 : ℝ) ≤ 19 / 100)
      (by linarith [Real.two_le_pi])
    rw [← harc]
    exact Real.arccos_lt_arccos h_arg_ge h_cos_lt (Real.cos_le_one _)
  have h_denom_lt : Real.sqrt (176 / 25) < 133 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h_denom_pos : 0 < Real.sqrt (176 / 25) := Real.sqrt_pos.mpr (by norm_num)
  have h_z_over_s_eq :
      dampingRatio 8 6 (3 / 5) 4 3 * naturalFreq 8 6 (3 / 5) 4 / dampedFreq 8 6 (3 / 5) 4 3 =
        (148 / 5) / Real.sqrt (176 / 25) := by
    rw [dampedFreq_def]
    have hwn_ne : naturalFreq 8 6 (3 / 5) 4 ≠ 0 := hUnd.naturalFreq_pos.ne'
    have hζ_sq : dampingRatio 8 6 (3 / 5) 4 3 ^ 2 = ((148 / 5 : ℝ) ^ 2) / (4 * (1104 / 5)) := by
      rw [dampingRatio_def, div_pow, mul_pow, hMT_eq, Real.sq_sqrt (by norm_num)]
      norm_num
    have h_1_sub : 1 - dampingRatio 8 6 (3 / 5) 4 3 ^ 2 = (176 / 25) / (4 * (1104 / 5)) := by
      rw [hζ_sq]; norm_num
    have hsqrt_4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_1_sub : Real.sqrt (1 - dampingRatio 8 6 (3 / 5) 4 3 ^ 2) =
        Real.sqrt (176 / 25) / (2 * Real.sqrt (1104 / 5)) := by
      rw [h_1_sub, Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num), hsqrt_4]
    have hζ_val : dampingRatio 8 6 (3 / 5) 4 3 = (148 / 5) / (2 * Real.sqrt (1104 / 5)) := by
      rw [dampingRatio_def, hMT_eq]; norm_num
    have hmt_ne : (2 * Real.sqrt (1104 / 5) : ℝ) ≠ 0 :=
      (mul_pos two_pos (Real.sqrt_pos.mpr (by norm_num))).ne'
    calc dampingRatio 8 6 (3 / 5) 4 3 * naturalFreq 8 6 (3 / 5) 4 /
          (naturalFreq 8 6 (3 / 5) 4 * Real.sqrt (1 - dampingRatio 8 6 (3 / 5) 4 3 ^ 2))
        = dampingRatio 8 6 (3 / 5) 4 3 / Real.sqrt (1 - dampingRatio 8 6 (3 / 5) 4 3 ^ 2) := by
          field_simp
      _ = ((148 / 5 : ℝ) / (2 * Real.sqrt (1104 / 5))) /
            (Real.sqrt (176 / 25) / (2 * Real.sqrt (1104 / 5))) := by
          rw [hsqrt_1_sub, hζ_val]
      _ = (148 / 5) / Real.sqrt (176 / 25) := by field_simp
  have h_z_over_s_gt : 1480 / 133 <
      dampingRatio 8 6 (3 / 5) 4 3 * naturalFreq 8 6 (3 / 5) 4 / dampedFreq 8 6 (3 / 5) 4 3 := by
    rw [h_z_over_s_eq, lt_div_iff₀ h_denom_pos]
    have h_lt1 : Real.sqrt (176 / 25) < 133 / 50 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hm := mul_lt_mul_of_pos_left h_lt1 (by norm_num : (0 : ℝ) < 1480 / 133)
    linarith [show (1480 / 133 : ℝ) * (133 / 50) = 148 / 5 by norm_num]
  have h_exp_arg_gt : (211 / 100 : ℝ) <
      dampingRatio 8 6 (3 / 5) 4 3 * naturalFreq 8 6 (3 / 5) 4 * nadirTime 8 6 (3 / 5) 4 3 := by
    rw [nadirTime_def, ← mul_div_assoc, mul_comm _ (Real.arccos _), mul_div_assoc,
      mul_comm (Real.arccos _)]
    have hmul : (1480 / 133 : ℝ) * (19 / 100) <
        (dampingRatio 8 6 (3 / 5) 4 3 * naturalFreq 8 6 (3 / 5) 4 / dampedFreq 8 6 (3 / 5) 4 3) *
          Real.arccos ((dampingRatio 8 6 (3 / 5) 4 3 * 6 * naturalFreq 8 6 (3 / 5) 4 - 1) /
            Real.sqrt (6 * (4 - 3) / 8)) :=
      mul_lt_mul'' h_z_over_s_gt h_arccos_gt (by norm_num) (by norm_num)
    linarith [show (211 / 100 : ℝ) < (1480 / 133) * (19 / 100) by norm_num]
  have hexp_gt : (18546211841 / 2400000000 : ℝ) <
      Real.exp (dampingRatio 8 6 (3 / 5) 4 3 * naturalFreq 8 6 (3 / 5) 4 *
        nadirTime 8 6 (3 / 5) 4 3) := by
    have hpoly := exp_lower_poly5 (x := 211 / 100) (by norm_num)
    have hexp_mono := Real.exp_lt_exp.mpr h_exp_arg_gt
    have hnum : (18546211841 / 2400000000 : ℝ) ≤
        1 + (211 / 100) + (211 / 100) ^ 2 / 2 + (211 / 100) ^ 3 / 6 + (211 / 100) ^ 4 / 24 := by
      norm_num
    linarith
  have h_inv_exp : Real.exp (-dampingRatio 8 6 (3 / 5) 4 3 * naturalFreq 8 6 (3 / 5) 4 *
      nadirTime 8 6 (3 / 5) 4 3) < (18546211841 / 2400000000 : ℝ)⁻¹ := by
    rw [show -dampingRatio 8 6 (3 / 5) 4 3 * naturalFreq 8 6 (3 / 5) 4 *
        nadirTime 8 6 (3 / 5) 4 3 =
        -(dampingRatio 8 6 (3 / 5) 4 3 * naturalFreq 8 6 (3 / 5) 4 *
          nadirTime 8 6 (3 / 5) 4 3) by ring, Real.exp_neg]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp_gt
  rw [freqNadir_def]
  have hval_nonneg : 0 ≤ (1 / ((3 / 5 : ℝ) + 4)) * (1 + Real.sqrt (6 * (4 - 3) / 8) *
      Real.exp (-dampingRatio 8 6 (3 / 5) 4 3 * naturalFreq 8 6 (3 / 5) 4 *
        nadirTime 8 6 (3 / 5) 4 3)) := by positivity
  rw [show -((1 : ℝ) / (3 / 5 + 4)) * (1 + Real.sqrt (6 * (4 - 3) / 8) *
        Real.exp (-dampingRatio 8 6 (3 / 5) 4 3 * naturalFreq 8 6 (3 / 5) 4 *
          nadirTime 8 6 (3 / 5) 4 3)) =
      -((1 / ((3 / 5 : ℝ) + 4)) * (1 + Real.sqrt (6 * (4 - 3) / 8) *
        Real.exp (-dampingRatio 8 6 (3 / 5) 4 3 * naturalFreq 8 6 (3 / 5) 4 *
          nadirTime 8 6 (3 / 5) 4 3))) by ring,
    abs_neg, abs_of_nonneg hval_nonneg]
  have hprod_lt : Real.sqrt (6 * (4 - 3) / 8) *
      Real.exp (-dampingRatio 8 6 (3 / 5) 4 3 * naturalFreq 8 6 (3 / 5) 4 *
        nadirTime 8 6 (3 / 5) 4 3) <
      (867 / 1000 : ℝ) * (18546211841 / 2400000000 : ℝ)⁻¹ :=
    mul_lt_mul'' hA_ub h_inv_exp (Real.sqrt_nonneg _) (Real.exp_pos _).le
  rw [show (1 : ℝ) / (3 / 5 + 4) = 5 / 23 by norm_num, div_eq_mul_inv]
  nlinarith

private lemma abs_freqNadir_x2_lt :
    |freqNadir 25 6 (3 / 5) 5 (1 / 2) 1| < 5 / 28 * (1 + (26 / 25) / (155933 / 46875)) := by
  have hUnd : IsUnderdampedSys 25 6 (3 / 5) 5 (1 / 2) :=
    underdamped_witness_point 25 5 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hA_sq : (6 : ℝ) * (5 - 1 / 2) / 25 = 27 / 25 := by norm_num
  have hA_ub : Real.sqrt (6 * (5 - 1 / 2) / 25) < 26 / 25 := by
    rw [hA_sq, Real.sqrt_lt' (by norm_num)]; norm_num
  have hA_pos : 0 < Real.sqrt (6 * (5 - 1 / 2) / 25) := Real.sqrt_pos.mpr (by norm_num)
  have hMT_eq : (25 : ℝ) * 6 * (3 / 5 + 5) = 840 := by norm_num
  have h_z_t_wn : dampingRatio 25 6 (3 / 5) 5 (1 / 2) * 6 * naturalFreq 25 6 (3 / 5) 5 =
      79 / 125 := by
    rw [dampingRatio_def, naturalFreq_def, Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
    have h150 : (0 : ℝ) < 25 * 6 := by norm_num
    have hDR : (0 : ℝ) < 3 / 5 + 5 := by norm_num
    have h150s : Real.sqrt (25 * 6) ≠ 0 := (Real.sqrt_pos.mpr h150).ne'
    have hDRs : Real.sqrt (3 / 5 + 5) ≠ 0 := (Real.sqrt_pos.mpr hDR).ne'
    have hnum : (25 : ℝ) + 6 * (3 / 5 + 1 / 2) = 158 / 5 := by norm_num
    rw [hnum]
    calc (158 / 5 : ℝ) / (2 * (Real.sqrt (25 * 6) * Real.sqrt (3 / 5 + 5))) * 6 *
          (Real.sqrt (3 / 5 + 5) / Real.sqrt (25 * 6))
        = (474 / 5) / (Real.sqrt (25 * 6) * Real.sqrt (25 * 6)) := by field_simp; ring
      _ = (474 / 5) / (25 * 6) := by rw [Real.mul_self_sqrt h150.le]
      _ = 79 / 125 := by norm_num
  have h_arg_lt : (dampingRatio 25 6 (3 / 5) 5 (1 / 2) * 6 *
      naturalFreq 25 6 (3 / 5) 5 - 1) /
      Real.sqrt (6 * (5 - 1 / 2) / 25) < -(7 / 20) := by
    rw [h_z_t_wn, show (79 / 125 - 1 : ℝ) = -(46 / 125) by norm_num, div_lt_iff₀ hA_pos]
    nlinarith [hA_ub]
  have h_cos_lt : (dampingRatio 25 6 (3 / 5) 5 (1 / 2) * 6 *
      naturalFreq 25 6 (3 / 5) 5 - 1) /
      Real.sqrt (6 * (5 - 1 / 2) / 25) < Real.cos (Real.pi / 2 + 7 / 20) := by
    have hcos_eq : Real.cos (Real.pi / 2 + 7 / 20) = -Real.sin (7 / 20) := by
      rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    have hsin_lt : Real.sin (7 / 20) < 7 / 20 := Real.sin_lt (by norm_num)
    linarith
  have h_arg_ge : (-1 : ℝ) ≤ (dampingRatio 25 6 (3 / 5) 5 (1 / 2) * 6 *
      naturalFreq 25 6 (3 / 5) 5 - 1) /
      Real.sqrt (6 * (5 - 1 / 2) / 25) := by
    have hA_gt_half : (1 / 2 : ℝ) < Real.sqrt (6 * (5 - 1 / 2) / 25) := by
      rw [hA_sq, Real.lt_sqrt (by norm_num)]; norm_num
    rw [h_z_t_wn, le_div_iff₀ hA_pos]
    linarith
  have h_arccos_gt : (7683 / 4000 : ℝ) <
      Real.arccos ((dampingRatio 25 6 (3 / 5) 5 (1 / 2) * 6 *
        naturalFreq 25 6 (3 / 5) 5 - 1) / Real.sqrt (6 * (5 - 1 / 2) / 25)) := by
    have hle_pi : Real.pi / 2 + 7 / 20 ≤ Real.pi := by linarith [Real.two_le_pi]
    have harc := Real.arccos_cos (by linarith [Real.pi_pos] : 0 ≤ Real.pi / 2 + 7 / 20) hle_pi
    have hlt := Real.arccos_lt_arccos h_arg_ge h_cos_lt (Real.cos_le_one _)
    rw [harc] at hlt
    linarith [Real.pi_gt_d4]
  have h_denom_lt : Real.sqrt (59036 / 25) < 243 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h_denom_pos : 0 < Real.sqrt (59036 / 25) := Real.sqrt_pos.mpr (by norm_num)
  have h_z_over_s_eq :
      dampingRatio 25 6 (3 / 5) 5 (1 / 2) * naturalFreq 25 6 (3 / 5) 5 /
        dampedFreq 25 6 (3 / 5) 5 (1 / 2) =
        (158 / 5) / Real.sqrt (59036 / 25) := by
    rw [dampedFreq_def]
    have hwn_ne : naturalFreq 25 6 (3 / 5) 5 ≠ 0 := hUnd.naturalFreq_pos.ne'
    have hζ_sq : dampingRatio 25 6 (3 / 5) 5 (1 / 2) ^ 2 = ((158 / 5 : ℝ) ^ 2) / (4 * 840) := by
      rw [dampingRatio_def, div_pow, mul_pow, hMT_eq, Real.sq_sqrt (by norm_num)]
      norm_num
    have h_1_sub : 1 - dampingRatio 25 6 (3 / 5) 5 (1 / 2) ^ 2 = (59036 / 25) / (4 * 840) := by
      rw [hζ_sq]; norm_num
    have hsqrt_4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_1_sub : Real.sqrt (1 - dampingRatio 25 6 (3 / 5) 5 (1 / 2) ^ 2) =
        Real.sqrt (59036 / 25) / (2 * Real.sqrt 840) := by
      rw [h_1_sub, Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num), hsqrt_4]
    have hζ_val : dampingRatio 25 6 (3 / 5) 5 (1 / 2) = (158 / 5) / (2 * Real.sqrt 840) := by
      rw [dampingRatio_def, hMT_eq]; norm_num
    have hmt_ne : (2 * Real.sqrt 840 : ℝ) ≠ 0 :=
      (mul_pos two_pos (Real.sqrt_pos.mpr (by norm_num))).ne'
    calc dampingRatio 25 6 (3 / 5) 5 (1 / 2) * naturalFreq 25 6 (3 / 5) 5 /
          (naturalFreq 25 6 (3 / 5) 5 * Real.sqrt (1 - dampingRatio 25 6 (3 / 5) 5 (1 / 2) ^ 2))
        = dampingRatio 25 6 (3 / 5) 5 (1 / 2) /
            Real.sqrt (1 - dampingRatio 25 6 (3 / 5) 5 (1 / 2) ^ 2) := by field_simp
      _ = ((158 / 5 : ℝ) / (2 * Real.sqrt 840)) /
            (Real.sqrt (59036 / 25) / (2 * Real.sqrt 840)) := by
          rw [hsqrt_1_sub, hζ_val]
      _ = (158 / 5) / Real.sqrt (59036 / 25) := by field_simp
  have h_z_over_s_gt : 158 / 243 <
      dampingRatio 25 6 (3 / 5) 5 (1 / 2) * naturalFreq 25 6 (3 / 5) 5 /
        dampedFreq 25 6 (3 / 5) 5 (1 / 2) := by
    rw [h_z_over_s_eq, lt_div_iff₀ h_denom_pos]
    linarith [mul_lt_mul_of_pos_left h_denom_lt (by norm_num : (0 : ℝ) < 158 / 243)]
  have h_exp_arg_gt : (31 / 25 : ℝ) <
      dampingRatio 25 6 (3 / 5) 5 (1 / 2) * naturalFreq 25 6 (3 / 5) 5 *
        nadirTime 25 6 (3 / 5) 5 (1 / 2) := by
    rw [nadirTime_def, ← mul_div_assoc, mul_comm _ (Real.arccos _), mul_div_assoc,
      mul_comm (Real.arccos _)]
    have hmul : (158 / 243 : ℝ) * (7683 / 4000) <
        (dampingRatio 25 6 (3 / 5) 5 (1 / 2) * naturalFreq 25 6 (3 / 5) 5 /
          dampedFreq 25 6 (3 / 5) 5 (1 / 2)) *
          Real.arccos ((dampingRatio 25 6 (3 / 5) 5 (1 / 2) * 6 *
            naturalFreq 25 6 (3 / 5) 5 - 1) / Real.sqrt (6 * (5 - 1 / 2) / 25)) :=
      mul_lt_mul'' h_z_over_s_gt h_arccos_gt (by norm_num) (by norm_num)
    linarith [show (31 / 25 : ℝ) < (158 / 243) * (7683 / 4000) by norm_num]
  have hexp_gt : (155933 / 46875 : ℝ) <
      Real.exp (dampingRatio 25 6 (3 / 5) 5 (1 / 2) * naturalFreq 25 6 (3 / 5) 5 *
        nadirTime 25 6 (3 / 5) 5 (1 / 2)) := by
    have hpoly := exp_lower_poly4 (x := 31 / 25) (by norm_num)
    have hexp_mono := Real.exp_lt_exp.mpr h_exp_arg_gt
    have hnum : (155933 / 46875 : ℝ) ≤
        1 + (31 / 25) + (31 / 25) ^ 2 / 2 + (31 / 25) ^ 3 / 6 := by norm_num
    linarith
  have h_inv_exp : Real.exp (-dampingRatio 25 6 (3 / 5) 5 (1 / 2) * naturalFreq 25 6 (3 / 5) 5 *
      nadirTime 25 6 (3 / 5) 5 (1 / 2)) < (155933 / 46875 : ℝ)⁻¹ := by
    rw [show -dampingRatio 25 6 (3 / 5) 5 (1 / 2) * naturalFreq 25 6 (3 / 5) 5 *
        nadirTime 25 6 (3 / 5) 5 (1 / 2) =
        -(dampingRatio 25 6 (3 / 5) 5 (1 / 2) * naturalFreq 25 6 (3 / 5) 5 *
          nadirTime 25 6 (3 / 5) 5 (1 / 2)) by ring, Real.exp_neg]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp_gt
  rw [freqNadir_def]
  have hval_nonneg : 0 ≤ (1 / ((3 / 5 : ℝ) + 5)) * (1 + Real.sqrt (6 * (5 - 1 / 2) / 25) *
      Real.exp (-dampingRatio 25 6 (3 / 5) 5 (1 / 2) * naturalFreq 25 6 (3 / 5) 5 *
        nadirTime 25 6 (3 / 5) 5 (1 / 2))) := by positivity
  rw [show -((1 : ℝ) / (3 / 5 + 5)) * (1 + Real.sqrt (6 * (5 - 1 / 2) / 25) *
        Real.exp (-dampingRatio 25 6 (3 / 5) 5 (1 / 2) * naturalFreq 25 6 (3 / 5) 5 *
          nadirTime 25 6 (3 / 5) 5 (1 / 2))) =
      -((1 / ((3 / 5 : ℝ) + 5)) * (1 + Real.sqrt (6 * (5 - 1 / 2) / 25) *
        Real.exp (-dampingRatio 25 6 (3 / 5) 5 (1 / 2) * naturalFreq 25 6 (3 / 5) 5 *
          nadirTime 25 6 (3 / 5) 5 (1 / 2)))) by ring,
    abs_neg, abs_of_nonneg hval_nonneg]
  have hprod_lt : Real.sqrt (6 * (5 - 1 / 2) / 25) *
      Real.exp (-dampingRatio 25 6 (3 / 5) 5 (1 / 2) * naturalFreq 25 6 (3 / 5) 5 *
        nadirTime 25 6 (3 / 5) 5 (1 / 2)) <
      (26 / 25 : ℝ) * (155933 / 46875 : ℝ)⁻¹ :=
    mul_lt_mul'' hA_ub h_inv_exp (Real.sqrt_nonneg _) (Real.exp_pos _).le
  rw [show (1 : ℝ) / (3 / 5 + 5) = 5 / 28 by norm_num, div_eq_mul_inv]
  nlinarith

private lemma abs_freqNadir_xm_gt :
    10 / 51 * (1 + (765 / 823) / (39900584529521 / 19200000000000) ^ 2) <
      |freqNadir (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) 1| := by
  have hUnd : IsUnderdampedSys (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) :=
    underdamped_witness_point (33 / 2) (9 / 2) (7 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hMT_eq : (33 / 2 : ℝ) * 6 * (3 / 5 + 9 / 2) = 5049 / 10 := by norm_num
  have h_denom_gt : 329 / 10 < Real.sqrt (27081 / 25) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h_denom_lt : Real.sqrt (27081 / 25) < 823 / 25 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h_denom_pos : 0 < Real.sqrt (27081 / 25) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_1_sub : Real.sqrt (1 - dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) ^ 2) =
      Real.sqrt (27081 / 25) / (2 * Real.sqrt (5049 / 10)) := by
    have hζ_sq : dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) ^ 2 =
        ((153 / 5 : ℝ) ^ 2) / (4 * (5049 / 10)) := by
      rw [dampingRatio_def, div_pow, mul_pow, hMT_eq, Real.sq_sqrt (by norm_num)]
      norm_num
    have h_1_sub : 1 - dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) ^ 2 =
        (27081 / 25) / (4 * (5049 / 10)) := by
      rw [hζ_sq]; norm_num
    rw [h_1_sub, Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num), hsqrt_4]
  have hζ_val : dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) =
      (153 / 5) / (2 * Real.sqrt (5049 / 10)) := by
    rw [dampingRatio_def, hMT_eq]; norm_num
  have h_z_over_s_eq :
      dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) * naturalFreq (33 / 2) 6 (3 / 5) (9 / 2) /
        dampedFreq (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) =
        (153 / 5) / Real.sqrt (27081 / 25) := by
    rw [dampedFreq_def]
    have hwn_ne : naturalFreq (33 / 2) 6 (3 / 5) (9 / 2) ≠ 0 := hUnd.naturalFreq_pos.ne'
    have hmt_ne : (2 * Real.sqrt (5049 / 10) : ℝ) ≠ 0 :=
      (mul_pos two_pos (Real.sqrt_pos.mpr (by norm_num))).ne'
    calc dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) *
          naturalFreq (33 / 2) 6 (3 / 5) (9 / 2) /
          (naturalFreq (33 / 2) 6 (3 / 5) (9 / 2) *
            Real.sqrt (1 - dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) ^ 2))
        = dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) /
            Real.sqrt (1 - dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) ^ 2) := by field_simp
      _ = ((153 / 5 : ℝ) / (2 * Real.sqrt (5049 / 10))) /
            (Real.sqrt (27081 / 25) / (2 * Real.sqrt (5049 / 10))) := by
          rw [hsqrt_1_sub, hζ_val]
      _ = (153 / 5) / Real.sqrt (27081 / 25) := by field_simp
  have h_z_over_s_lt :
      dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) * naturalFreq (33 / 2) 6 (3 / 5) (9 / 2) /
        dampedFreq (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) < 306 / 329 := by
    rw [h_z_over_s_eq, div_lt_iff₀ h_denom_pos]
    linarith [mul_lt_mul_of_pos_left h_denom_gt (by norm_num : (0 : ℝ) < 306 / 329)]
  have h_c2_eq :
      (dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) -
          6 * naturalFreq (33 / 2) 6 (3 / 5) (9 / 2)) /
        Real.sqrt (1 - dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) ^ 2) =
        -((153 / 5) / Real.sqrt (27081 / 25)) := by
    have h6wn : 6 * naturalFreq (33 / 2) 6 (3 / 5) (9 / 2) =
        6 * ((3 / 5 + 9 / 2) / Real.sqrt (5049 / 10)) := by
      rw [naturalFreq_def]
      have hnum : (3 / 5 + 9 / 2 : ℝ) / ((33 / 2) * 6) =
          (3 / 5 + 9 / 2) ^ 2 / (5049 / 10) := by norm_num
      rw [hnum, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
    have hmt_ne : Real.sqrt (5049 / 10) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [hsqrt_1_sub, hζ_val, h6wn]
    field_simp
    norm_num
  have h_neg_c2_gt : 765 / 823 <
      -((dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) -
          6 * naturalFreq (33 / 2) 6 (3 / 5) (9 / 2)) /
        Real.sqrt (1 - dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) ^ 2)) := by
    rw [h_c2_eq, neg_neg, lt_div_iff₀ h_denom_pos]
    linarith [mul_lt_mul_of_pos_left h_denom_lt (by norm_num : (0 : ℝ) < 765 / 823)]
  set t0 : ℝ := (Real.pi / 2) / dampedFreq (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4)
  have ht0_nonneg : 0 ≤ t0 := div_nonneg (div_nonneg Real.pi_pos.le two_pos.le)
    hUnd.dampedFreq_pos.le
  have h_exp_arg_lt :
      dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) * naturalFreq (33 / 2) 6 (3 / 5) (9 / 2) *
        t0 < 731 / 500 := by
    have hpi_half_pos : 0 < Real.pi / 2 := div_pos Real.pi_pos two_pos
    have h_z_nonneg : 0 ≤ dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) *
        naturalFreq (33 / 2) 6 (3 / 5) (9 / 2) / dampedFreq (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) :=
      div_nonneg (mul_pos hUnd.dampingRatio_pos hUnd.naturalFreq_pos).le hUnd.dampedFreq_pos.le
    rw [show dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) *
        naturalFreq (33 / 2) 6 (3 / 5) (9 / 2) * t0 =
      (dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) * naturalFreq (33 / 2) 6 (3 / 5) (9 / 2) /
        dampedFreq (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4)) * (Real.pi / 2) by dsimp [t0]; ring]
    have hpi_lt : Real.pi / 2 < 3927 / 2500 := by linarith [Real.pi_lt_d4]
    have hmul := mul_lt_mul'' h_z_over_s_lt hpi_lt h_z_nonneg hpi_half_pos.le
    linarith [show (306 / 329 : ℝ) * (3927 / 2500) < 731 / 500 by norm_num]
  have hexp_half_lt : Real.exp (731 / 1000) ≤ 39900584529521 / 19200000000000 := by
    have hb := exp_upper_poly4 (x := 731 / 1000) (by norm_num) (by norm_num)
    have hnum : 1 + (731 / 1000 : ℝ) + (731 / 1000) ^ 2 / 2 + (731 / 1000) ^ 3 / 6 +
        (731 / 1000) ^ 4 * 5 / 96 = 39900584529521 / 19200000000000 := by norm_num
    linarith
  have hexp_lt :
      Real.exp (dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) *
          naturalFreq (33 / 2) 6 (3 / 5) (9 / 2) * t0) <
        (39900584529521 / 19200000000000 : ℝ) ^ 2 := by
    have h2 : Real.exp (731 / 500 : ℝ) = Real.exp (731 / 1000) ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    have hexp_mono := Real.exp_lt_exp.mpr h_exp_arg_lt
    have hsq : Real.exp (731 / 1000) ^ 2 ≤ (39900584529521 / 19200000000000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp_half_lt 2
    linarith
  have h_inv_exp :
      ((39900584529521 / 19200000000000 : ℝ) ^ 2)⁻¹ <
        Real.exp (-dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) *
          naturalFreq (33 / 2) 6 (3 / 5) (9 / 2) * t0) := by
    rw [show -dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) *
        naturalFreq (33 / 2) 6 (3 / 5) (9 / 2) * t0 =
        -(dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) *
          naturalFreq (33 / 2) 6 (3 / 5) (9 / 2) * t0) by ring, Real.exp_neg]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr hexp_lt
  have h_dev_gt :
      10 / 51 * (1 + (765 / 823) / (39900584529521 / 19200000000000) ^ 2) <
        |freqDeviation (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) 1 t0| := by
    rw [freqDeviation_def, show dampedFreq (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) * t0 = Real.pi / 2 by
      dsimp [t0]; exact mul_div_cancel₀ _ hUnd.dampedFreq_pos.ne',
      Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one, zero_add]
    have hprod_gt :
        (765 / 823 : ℝ) * ((39900584529521 / 19200000000000 : ℝ) ^ 2)⁻¹ <
          Real.exp (-dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) *
            naturalFreq (33 / 2) 6 (3 / 5) (9 / 2) * t0) *
            (-((dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) -
                6 * naturalFreq (33 / 2) 6 (3 / 5) (9 / 2)) /
              Real.sqrt (1 - dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) ^ 2))) := by
      rw [mul_comm (Real.exp _)]
      exact mul_lt_mul'' h_neg_c2_gt h_inv_exp (by norm_num) (by positivity)
    have hpos_val :
        0 ≤ (10 / 51 : ℝ) * (1 - Real.exp (-dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) *
            naturalFreq (33 / 2) 6 (3 / 5) (9 / 2) * t0) *
          ((dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) -
              6 * naturalFreq (33 / 2) 6 (3 / 5) (9 / 2)) /
            Real.sqrt (1 - dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) ^ 2))) := by
      have hnonneg_prod : 0 ≤ Real.exp (-dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) *
          naturalFreq (33 / 2) 6 (3 / 5) (9 / 2) * t0) *
          (-((dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) -
              6 * naturalFreq (33 / 2) 6 (3 / 5) (9 / 2)) /
            Real.sqrt (1 - dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) ^ 2))) := by
        linarith [show (0 : ℝ) ≤ (765 / 823) * ((39900584529521 / 19200000000000 : ℝ) ^ 2)⁻¹ by
          positivity]
      linarith
    have hcoef : (1 : ℝ) / (3 / 5 + 9 / 2) = 10 / 51 := by norm_num
    rw [hcoef, show -(10 / 51 : ℝ) * (1 - Real.exp (-dampingRatio (33 / 2) 6 (3 / 5) (9 / 2)
        (7 / 4) * naturalFreq (33 / 2) 6 (3 / 5) (9 / 2) * t0) *
        ((dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) -
            6 * naturalFreq (33 / 2) 6 (3 / 5) (9 / 2)) /
          Real.sqrt (1 - dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) ^ 2))) =
      -((10 / 51 : ℝ) * (1 - Real.exp (-dampingRatio (33 / 2) 6 (3 / 5) (9 / 2)
          (7 / 4) * naturalFreq (33 / 2) 6 (3 / 5) (9 / 2) * t0) *
          ((dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) -
              6 * naturalFreq (33 / 2) 6 (3 / 5) (9 / 2)) /
            Real.sqrt (1 - dampingRatio (33 / 2) 6 (3 / 5) (9 / 2) (7 / 4) ^ 2)))) by ring,
      abs_neg, abs_of_nonneg hpos_val, div_eq_mul_inv]
    nlinarith
  exact h_dev_gt.trans_le (abs_freqDeviation_le_abs_freqNadir hUnd 1 ht0_nonneg)

/-- For physical turbine time constant `T = 6` s, damping `D = 3 / 5` p.u., and disturbance
`ΔP = 1` p.u., the three-variable frequency nadir magnitude `(R_g, F_g, M) ↦ |freqNadir M T D
R_g F_g ΔP|` is **not** convex on the underdamped domain `{(R_g, F_g, M) | IsUnderdampedSys M T D
R_g F_g}`, failing the midpoint Jensen inequality between `(4, 3, 8)` and `(5, 1/2, 25)` at
`(9/2, 7/4, 33/2)`. -/
theorem not_convexOn_abs_freqNadir_threeVar :
    ¬ ConvexOn ℝ {x : ℝ × ℝ × ℝ | IsUnderdampedSys x.2.2 6 (3 / 5) x.1 x.2.1}
      (fun x ↦ |freqNadir x.2.2 6 (3 / 5) x.1 x.2.1 1|) := by
  intro hConv
  have hx1 : (4, 3, 8) ∈ {x : ℝ × ℝ × ℝ | IsUnderdampedSys x.2.2 6 (3 / 5) x.1 x.2.1} :=
    underdamped_witness_point 8 4 3 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hx2 : (5, 1 / 2, 25) ∈ {x : ℝ × ℝ × ℝ | IsUnderdampedSys x.2.2 6 (3 / 5) x.1 x.2.1} :=
    underdamped_witness_point 25 5 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hmid := hConv.2 hx1 hx2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hpt : (1 / 2 : ℝ) • ((4 : ℝ), (3 : ℝ), (8 : ℝ)) +
      (1 / 2 : ℝ) • ((5 : ℝ), (1 / 2 : ℝ), (25 : ℝ)) =
      ((9 / 2 : ℝ), (7 / 4 : ℝ), (33 / 2 : ℝ)) := by
    ext <;> simp <;> norm_num
  rw [hpt] at hmid
  dsimp only at hmid
  have hu1 := abs_freqNadir_x1_lt
  have hu2 := abs_freqNadir_x2_lt
  have hlm := abs_freqNadir_xm_gt
  have hgap :
      (1 / 2 : ℝ) * (5 / 23 * (1 + (867 / 1000) / (18546211841 / 2400000000))) +
        (1 / 2 : ℝ) * (5 / 28 * (1 + (26 / 25) / (155933 / 46875))) <
        10 / 51 * (1 + (765 / 823) / (39900584529521 / 19200000000000) ^ 2) := by
    norm_num
  have hsmul1 : (1 / 2 : ℝ) • |freqNadir 8 6 (3 / 5) 4 3 1| =
      (1 / 2 : ℝ) * |freqNadir 8 6 (3 / 5) 4 3 1| := smul_eq_mul _ _
  have hsmul2 : (1 / 2 : ℝ) • |freqNadir 25 6 (3 / 5) 5 (1 / 2) 1| =
      (1 / 2 : ℝ) * |freqNadir 25 6 (3 / 5) 5 (1 / 2) 1| := smul_eq_mul _ _
  rw [hsmul1, hsmul2] at hmid
  linarith

/-- Global convexity of the piecewise-linear maximum `pwlMax3D Ψ`, exact epigraph MILP threshold
equivalence under `0 < th.baseFreq`, and unconditional soundness of the bound-extraction
nadir constraint `IsBoundExtractedNadir` via four-variable antitonicity `abs_freqNadir_antitone`
across all underdamped operating points. -/
theorem convexOn_pwlFit_epigraph_and_boundExtraction_exact
    {V : Type*} [Fintype V] [Nonempty V] (Ψ : V → PwlPlane3D) (th : FreqThresholds)
    (hfb : 0 < th.baseFreq) :
    ConvexOn ℝ Set.univ (pwlMax3D Ψ) ∧
      (∀ x : ℝ × ℝ × ℝ,
        (∃ t3 : ℝ, (∀ ν : V, (Ψ ν).eval x ≤ t3) ∧ th.baseFreq * t3 ≤ th.nadirLim) ↔
          th.baseFreq * pwlMax3D Ψ x ≤ th.nadirLim) ∧
      (∀ {M_lim M T D_lim D R_lim Rg F_lim Fg dP : ℝ},
        IsUnderdampedSys M_lim T D_lim R_lim F_lim →
        IsNadirConstrained th M_lim T D_lim R_lim F_lim dP →
        IsUnderdampedSys M T D Rg Fg →
        D_lim ≤ D →
        IsBoundExtractedNadir F_lim R_lim M_lim Fg Rg M →
        IsNadirConstrained th M T D Rg Fg dP) :=
  ⟨convexOn_pwlMax3D Ψ, fun _ ↦ epigraph_pwlMax3D_iff hfb,
    fun hlim hnad hsys hD hext ↦
      isNadirConstrained_of_isBoundExtractedNadir hlim hnad hsys hD hext⟩

end NadirConvexityErratum

end Papers.arxiv_1904_03030
