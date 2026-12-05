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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Case Study Integration, Frequency-Security Bridges, and Non-Vacuity Witnesses

This module integrates the frequency-dynamics, frequency-constraint, uncertainty, and stochastic
unit commitment formulations for the IEEE RTS-96 low-inertia case study and proves end-to-end
soundness, economic monotonicity, benchmark arithmetic, and intended-domain non-vacuity and strict
cost-separation witnesses under standard Lean axioms.

## Main declarations

* **End-to-end stochastic UC to exact frequency security bridge**:
  `effSysInertia`, `effTurbineFrac`, `effDroopGain`, `effDamping`, `stochUC_aggregates_eq`,
  `isExactFreqConstrained_of_isStochUCFeasible`.
* **Constraint gaps and economic monotonicity**:
  `nadirGap`, `rocofGap`, `qssGap`, `nadirGap_le_zero_iff`, `rocofGap_le_zero_iff`,
  `qssGap_le_zero_iff`, `nadirGap_antitone`, `baseFeasibleSchedules`, `stochFeasibleSchedules`,
  `stochFeasibleSchedules_subset_baseFeasibleSchedules`, `ucOptCost_base_le_stoch`,
  `csInf_ucExpectedCost_base_le_stoch`.
* **Plant parameters, RTS-96 structural counts, and day-3 economic tables**:
  `ThermalType`, `PlantType`, `thermalInertiaH`, `thermalGainK`, `thermalHpFractionF`,
  `thermalDroopR`, `thermalDampingD`, `plantInertiaH`, `plantGainK`, `plantHpFractionF`,
  `plantDroopR`, `plantDampingD`, `rts96BusCount`, `rts96GenCount`, `rts96WindCount`,
  `rts96VsmWindCount`, `rts96DroopWindCount`, `rts96ContingencyGenCount`,
  `rts96WindScenarioCount`, `rts96HorizonHours`, `rts96ContingencyHour`,
  `day3_cost_totals_eq`, `day3_cost_relative_increases`.
* **Intended-domain non-vacuity and strict cost separation**:
  `exists_nondegenerate_stochUC_and_exact_freq_feasible`,
  `exists_baseUC_strictly_cheaper_than_stochUC`.

## Source correspondence

Corresponds to `arXiv:1904.03030v1` (`main00.tex`):
* `\label{sec:CaseStudy}`, `\label{tab:gen_param}` — plant parameters `ThermalType`, `PlantType`,
  and modified IEEE RTS-96 counts `rts96BusCount` through `rts96ContingencyHour`.
* `\label{tab:commitment_comp}`, `\label{tab:price_breakdown}` — day-3 cost identities
  `day3_cost_totals_eq`, `day3_cost_relative_increases`, and strict cost separation witness
  `exists_baseUC_strictly_cheaper_than_stochUC`.
* `\label{fig:IC_lim_values}` — constraint gaps `nadirGap`, `rocofGap`, `qssGap`, threshold
  equivalences, and antitonicity `nadirGap_antitone`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1904_03030

/-! ### 1. End-to-End Bridge: `StochUC` Solution + Bound Extraction → Exact Frequency Security -/

section EndToEndBridge

variable {N I J Ξ : Type*} {T : ℕ}

/-- Effective aggregate system inertia `M_{ξt} + M_v` at scenario `ξ` and period `t`. -/
def effSysInertia (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T)
    (ξ : Ξ) (t : Fin T) : ℝ :=
  S.mSys ξ t + P.vsmInertia

lemma effSysInertia_def (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T)
    (ξ : Ξ) (t : Fin T) :
    effSysInertia P S ξ t = S.mSys ξ t + P.vsmInertia := rfl

/-- Effective aggregate high-pressure turbine power fraction `F_{ξt}` at `(ξ, t)`. -/
def effTurbineFrac (S : StochUCSchedule N I J Ξ T) (ξ : Ξ) (t : Fin T) : ℝ :=
  S.fSys ξ t

lemma effTurbineFrac_def (S : StochUCSchedule N I J Ξ T) (ξ : Ξ) (t : Fin T) :
    effTurbineFrac S ξ t = S.fSys ξ t := rfl

/-- Effective aggregate governor droop gain `R_{ξt}` at `(ξ, t)`. -/
def effDroopGain (S : StochUCSchedule N I J Ξ T) (ξ : Ξ) (t : Fin T) : ℝ :=
  S.rSys ξ t

lemma effDroopGain_def (S : StochUCSchedule N I J Ξ T) (ξ : Ξ) (t : Fin T) :
    effDroopGain S ξ t = S.rSys ξ t := rfl

/-- Effective aggregate system damping `D` from the UC parameter bundle. -/
def effDamping (P : StochUCParams N I J Ξ T) : ℝ :=
  P.sysDamping

lemma effDamping_def (P : StochUCParams N I J Ξ T) :
    effDamping P = P.sysDamping := rfl

/-- Effective capacity-scaled gain `k_{iξt}^{\mathrm{eff}}` of conventional generator `i` at
scenario `ξ` and period `t`. -/
noncomputable def effUnitGain [Fintype I] (P : StochUCParams N I J Ξ T)
    (S : StochUCSchedule N I J Ξ T) (ξ : Ξ) (t : Fin T) (i : I) : ℝ :=
  ((P.unitCap i * P.gainFactor i) / totalSysCap P) * S.u i t * P.avail i ξ t

lemma effUnitGain_def [Fintype I] (P : StochUCParams N I J Ξ T) (S : StochUCSchedule N I J Ξ T)
    (ξ : Ξ) (t : Fin T) (i : I) :
    effUnitGain P S ξ t i =
      ((P.unitCap i * P.gainFactor i) / totalSysCap P) * S.u i t * P.avail i ξ t := rfl

/-- Exact parameter aggregation bridge: whenever `IsFreqParamDefined P S` holds, the UC aggregate
decision variables `S.fSys ξ t`, `S.rSys ξ t`, and `S.mSys ξ t + P.vsmInertia` equal the
multi-machine aggregate parameters `aggTurbineFraction`, `aggDroopGain`, and `aggInertia` evaluated
at the capacity-scaled unit gains `effUnitGain P S ξ t` (with synchronous CoI inertia
`Mg = 2 * ∑ i, H_{g,i} * k_{iξt}` and single VSM virtual inertia `P.vsmInertia`). -/
theorem stochUC_aggregates_eq [Fintype I] {P : StochUCParams N I J Ξ T}
    {S : StochUCSchedule N I J Ξ T} (hFreq : IsFreqParamDefined P S) (ξ : Ξ) (t : Fin T) :
    S.fSys ξ t = aggTurbineFraction P.droopConst (effUnitGain P S ξ t) P.hpFraction ∧
      S.rSys ξ t = aggDroopGain P.droopConst (effUnitGain P S ξ t) ∧
      effSysInertia P S ξ t =
        aggInertia (∑ i : I, 2 * P.inertiaConst i * effUnitGain P S ξ t i)
          (fun _ : Unit ↦ P.vsmInertia) := by
  rw [isFreqParamDefined_iff] at hFreq
  rcases hFreq with ⟨hk, hf, hr, hm⟩
  have hk_eq : ∀ i : I, S.kGain i ξ t = effUnitGain P S ξ t i := fun i ↦ hk i ξ t
  refine ⟨?_, ?_, ?_⟩
  · rw [hf ξ t, aggTurbineFraction_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hk_eq i, mul_comm (effUnitGain P S ξ t i) (P.hpFraction i)]
  · rw [hr ξ t, aggDroopGain_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hk_eq i]
  · rw [effSysInertia_def, hm ξ t, aggInertia_def]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hk_eq i]

/-- End-to-end soundness theorem linking any feasible frequency-constrained stochastic unit
commitment schedule `S` (with underdamped nadir-bound reference `(P.mLim, D_lim, P.rLim, P.fLim)`)
to exact nonlinear frequency security `IsExactFreqConstrained` and full time-domain trajectory and
derivative safety bounds across all scenarios `ξ : Ξ`, periods `t : Fin T`, and continuous
post-contingency times `τ ≥ 0`. -/
theorem isExactFreqConstrained_of_isStochUCFeasible [Fintype N] [Fintype I] [Fintype J]
    {P : StochUCParams N I J Ξ T} {S : StochUCSchedule N I J Ξ T} {th : FreqThresholds}
    {T_turb : ℝ} {D_lim : Ξ → Fin T → ℝ}
    (hFeas : IsStochUCFeasible P S)
    (hth : th.baseFreq = P.baseFreq ∧ th.rocofLim = P.rocofLim ∧
      th.qssLim = P.qssLim ∧ 0 < th.baseFreq)
    (hdP_nonneg : ∀ ξ t, 0 ≤ P.outageLoss ξ t)
    (hLimUnd : ∀ ξ t,
      IsUnderdampedSys (P.mLim ξ t) T_turb (D_lim ξ t) (P.rLim ξ t) (P.fLim ξ t))
    (hLimNad : ∀ ξ t,
      IsNadirConstrained th (P.mLim ξ t) T_turb (D_lim ξ t) (P.rLim ξ t) (P.fLim ξ t)
        (P.outageLoss ξ t))
    (hSysUnd : ∀ ξ t,
      IsUnderdampedSys (S.mSys ξ t + P.vsmInertia) T_turb P.sysDamping (S.rSys ξ t) (S.fSys ξ t))
    (hDamp : ∀ ξ t, D_lim ξ t ≤ P.sysDamping) :
    (∀ ξ t,
      IsExactFreqConstrained th (S.mSys ξ t + P.vsmInertia) T_turb P.sysDamping
        (S.rSys ξ t) (S.fSys ξ t) (P.outageLoss ξ t)) ∧
      (∀ ξ t τ, 0 ≤ τ →
        |th.baseFreq *
          freqDeviation (S.mSys ξ t + P.vsmInertia) T_turb P.sysDamping
            (S.rSys ξ t) (S.fSys ξ t) (P.outageLoss ξ t) τ| ≤ th.nadirLim ∧
        |th.baseFreq *
          deriv (freqDeviation (S.mSys ξ t + P.vsmInertia) T_turb P.sysDamping
            (S.rSys ξ t) (S.fSys ξ t) (P.outageLoss ξ t)) τ| ≤ th.rocofLim) := by
  rw [isStochUCFeasible_iff] at hFeas
  rw [isLinearFreqConstrained_iff] at hFeas
  rcases hFeas with ⟨_, hRocof, hNad, hQss⟩
  rcases hth with ⟨hfb_eq, hroc_eq, hqss_eq, hfb_pos⟩
  have hExact : ∀ ξ t,
      IsExactFreqConstrained th (S.mSys ξ t + P.vsmInertia) T_turb P.sysDamping
        (S.rSys ξ t) (S.fSys ξ t) (P.outageLoss ξ t) := fun ξ t ↦ by
    obtain ⟨hf_le, hr_le, hm_le⟩ := hNad ξ t
    have hExt : IsBoundExtractedNadir (P.fLim ξ t) (P.rLim ξ t) (P.mLim ξ t)
        (S.fSys ξ t) (S.rSys ξ t) (S.mSys ξ t + P.vsmInertia) := by
      rw [isBoundExtractedNadir_iff]
      exact ⟨hf_le, hr_le, hm_le⟩
    have hRoc' : P.outageLoss ξ t ≤ (th.rocofLim / th.baseFreq) * (S.mSys ξ t + P.vsmInertia) := by
      rw [hfb_eq, hroc_eq]
      exact hRocof ξ t
    have hQss' : P.outageLoss ξ t ≤ (th.qssLim / th.baseFreq) * (P.sysDamping + S.rSys ξ t) := by
      rw [hfb_eq, hqss_eq]
      exact hQss ξ t
    exact isExactFreqConstrained_of_linear_bounds hfb_pos (hdP_nonneg ξ t) (hLimUnd ξ t)
      (hLimNad ξ t) (hSysUnd ξ t) (hDamp ξ t) hExt hRoc' hQss'
  refine ⟨hExact, fun ξ t τ hτ ↦ ?_⟩
  obtain ⟨hN, hR, _⟩ := (isExactFreqConstrained_iff.mp (hExact ξ t))
  exact ⟨(isNadirConstrained_iff_forall_trajectory (hSysUnd ξ t)).mp hN τ hτ,
    (isRocofConstrained_iff_forall_deriv (hSysUnd ξ t)).mp hR τ hτ⟩

end EndToEndBridge

/-! ### 2. Relative Constraint Gaps and Economic Cost Monotonicity -/

section ConstraintGapsAndEconomics

/-- Relative frequency nadir constraint gap `η_nadir = |f_b Δf_max| / Δf_lim - 1`. -/
noncomputable def nadirGap (th : FreqThresholds) (M T D Rg Fg dP : ℝ) : ℝ :=
  |th.baseFreq * freqNadir M T D Rg Fg dP| / th.nadirLim - 1

lemma nadirGap_def (th : FreqThresholds) (M T D Rg Fg dP : ℝ) :
    nadirGap th M T D Rg Fg dP = |th.baseFreq * freqNadir M T D Rg Fg dP| / th.nadirLim - 1 := rfl

/-- Relative Rate of Change of Frequency constraint gap `η_rocof = |f_b ḟ_max| / ḟ_lim - 1`. -/
noncomputable def rocofGap (th : FreqThresholds) (M dP : ℝ) : ℝ :=
  |th.baseFreq * maxRocof M dP| / th.rocofLim - 1

lemma rocofGap_def (th : FreqThresholds) (M dP : ℝ) :
    rocofGap th M dP = |th.baseFreq * maxRocof M dP| / th.rocofLim - 1 := rfl

/-- Relative quasi-steady-state frequency deviation gap `η_qss = |f_b Δf_ss| / Δf_{ss,lim} - 1`. -/
noncomputable def qssGap (th : FreqThresholds) (D Rg dP : ℝ) : ℝ :=
  |th.baseFreq * steadyStateFreqDev D Rg dP| / th.qssLim - 1

lemma qssGap_def (th : FreqThresholds) (D Rg dP : ℝ) :
    qssGap th D Rg dP = |th.baseFreq * steadyStateFreqDev D Rg dP| / th.qssLim - 1 := rfl

/-- Nonpositive nadir gap `η_nadir ≤ 0` is equivalent to `IsNadirConstrained` whenever
`0 < th.nadirLim`. -/
theorem nadirGap_le_zero_iff {th : FreqThresholds} {M T D Rg Fg dP : ℝ}
    (hlim : 0 < th.nadirLim) :
    nadirGap th M T D Rg Fg dP ≤ 0 ↔ IsNadirConstrained th M T D Rg Fg dP := by
  rw [nadirGap_def, isNadirConstrained_iff, sub_nonpos, div_le_one hlim]

/-- Nonpositive RoCoF gap `η_rocof ≤ 0` is equivalent to `IsRocofConstrained` whenever
`0 < th.rocofLim`. -/
theorem rocofGap_le_zero_iff {th : FreqThresholds} {M dP : ℝ} (hlim : 0 < th.rocofLim) :
    rocofGap th M dP ≤ 0 ↔ IsRocofConstrained th M dP := by
  rw [rocofGap_def, isRocofConstrained_iff_maxRocof, sub_nonpos, div_le_one hlim]

/-- Nonpositive quasi-steady-state gap `η_qss ≤ 0` is equivalent to `IsQssConstrained` whenever
`0 < th.qssLim`. -/
theorem qssGap_le_zero_iff {th : FreqThresholds} {D Rg dP : ℝ} (hlim : 0 < th.qssLim) :
    qssGap th D Rg dP ≤ 0 ↔ IsQssConstrained th D Rg dP := by
  rw [qssGap_def, isQssConstrained_iff_steadyStateFreqDev, sub_nonpos, div_le_one hlim]

/-- Joint four-variable antitonicity of `nadirGap` in `(M, D, R_g, F_g)` within the underdamped
regime under positive nadir threshold `0 < th.nadirLim`. -/
theorem nadirGap_antitone {th : FreqThresholds} {M₁ M₂ T D₁ D₂ Rg₁ Rg₂ Fg₁ Fg₂ dP : ℝ}
    (h₁ : IsUnderdampedSys M₁ T D₁ Rg₁ Fg₁) (h₂ : IsUnderdampedSys M₂ T D₂ Rg₂ Fg₂)
    (hM : M₁ ≤ M₂) (hD : D₁ ≤ D₂) (hR : Rg₁ ≤ Rg₂) (hF : Fg₁ ≤ Fg₂) (hlim : 0 < th.nadirLim) :
    nadirGap th M₂ T D₂ Rg₂ Fg₂ dP ≤ nadirGap th M₁ T D₁ Rg₁ Fg₁ dP := by
  rw [nadirGap_def, nadirGap_def, sub_le_sub_iff_right]
  refine div_le_div_of_nonneg_right ?_ hlim.le
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_freqNadir_antitone h₁ h₂ hM hD hR hF dP) (abs_nonneg _)

/-- Feasible schedule set of the base stochastic unit commitment problem (without frequency-security
constraints). -/
def baseFeasibleSchedules {N I J Ξ : Type*} {T : ℕ} [Fintype N] [Fintype I] [Fintype J]
    (P : StochUCParams N I J Ξ T) : Set (StochUCSchedule N I J Ξ T) :=
  {S | IsBaseUCFeasible P S}

/-- Feasible schedule set of the frequency-constrained stochastic unit commitment problem. -/
def stochFeasibleSchedules {N I J Ξ : Type*} {T : ℕ} [Fintype N] [Fintype I] [Fintype J]
    (P : StochUCParams N I J Ξ T) : Set (StochUCSchedule N I J Ξ T) :=
  {S | IsStochUCFeasible P S}

/-- Inclusion `stochFeasibleSchedules P ⊆ baseFeasibleSchedules P`: adding linear frequency
constraints restricts the feasible region. -/
theorem stochFeasibleSchedules_subset_baseFeasibleSchedules {N I J Ξ : Type*} {T : ℕ}
    [Fintype N] [Fintype I] [Fintype J] (P : StochUCParams N I J Ξ T) :
    stochFeasibleSchedules P ⊆ baseFeasibleSchedules P := fun _ hS ↦
  hS.isBaseUCFeasible

/-- Optimal-value monotonicity: any optimal schedule `S_base` minimizing `ucExpectedCost P` over
`baseFeasibleSchedules P` achieves expected cost no greater than any frequency-constrained
feasible schedule `S_fc ∈ stochFeasibleSchedules P`. -/
theorem ucOptCost_base_le_stoch {N I J Ξ : Type*} {T : ℕ}
    [Fintype N] [Fintype I] [Fintype J] [Fintype Ξ]
    {P : StochUCParams N I J Ξ T} {S_base S_fc : StochUCSchedule N I J Ξ T}
    (hMin : IsMinOn (ucExpectedCost P) (baseFeasibleSchedules P) S_base)
    (hFc : S_fc ∈ stochFeasibleSchedules P) :
    ucExpectedCost P S_base ≤ ucExpectedCost P S_fc :=
  hMin (stochFeasibleSchedules_subset_baseFeasibleSchedules P hFc)

/-- Infimal expected cost monotonicity `sInf (ucExpectedCost P '' baseFeasibleSchedules P) ≤
sInf (ucExpectedCost P '' stochFeasibleSchedules P)` whenever `stochFeasibleSchedules P` is
nonempty and the base expected cost image is bounded below. -/
theorem csInf_ucExpectedCost_base_le_stoch {N I J Ξ : Type*} {T : ℕ}
    [Fintype N] [Fintype I] [Fintype J] [Fintype Ξ]
    {P : StochUCParams N I J Ξ T}
    (hNe : (stochFeasibleSchedules P).Nonempty)
    (hBdd : BddBelow (ucExpectedCost P '' baseFeasibleSchedules P)) :
    sInf (ucExpectedCost P '' baseFeasibleSchedules P) ≤
      sInf (ucExpectedCost P '' stochFeasibleSchedules P) :=
  csInf_le_csInf hBdd (hNe.image (ucExpectedCost P))
    (Set.image_mono (stochFeasibleSchedules_subset_baseFeasibleSchedules P))

end ConstraintGapsAndEconomics

/-! ### 3. Plant Parameters, IEEE RTS-96 Case Study Counts, and Economic Tables -/

section CaseStudyTables

/-- Synchronous thermal plant technology types listed in the case study parameter table. -/
inductive ThermalType
  | nuclear
  | ccgt
  | ocgt
  deriving DecidableEq, Repr

/-- Generation and grid-forming converter types listed in the case study parameter table. -/
inductive PlantType
  | nuclear
  | ccgt
  | ocgt
  | vsm
  | droop
  deriving DecidableEq, Repr

/-- Inertia constant `H_g` (in s) for synchronous thermal plant types: Nuclear `4.5`, CCGT `7.0`,
OCGT `5.5`. -/
noncomputable def thermalInertiaH : ThermalType → ℝ
  | .nuclear => 9 / 2
  | .ccgt => 7
  | .ocgt => 11 / 2

/-- Mechanical gain factor `K_g` (p.u.) for synchronous thermal plant types: Nuclear `0.98`,
CCGT `1.1`, OCGT `0.95`. -/
noncomputable def thermalGainK : ThermalType → ℝ
  | .nuclear => 49 / 50
  | .ccgt => 11 / 10
  | .ocgt => 19 / 20

/-- High-pressure turbine power fraction `F_g` (p.u.) for synchronous thermal plant types: Nuclear
`0.25`, CCGT `0.15`, OCGT `0.35`. -/
noncomputable def thermalHpFractionF : ThermalType → ℝ
  | .nuclear => 1 / 4
  | .ccgt => 3 / 20
  | .ocgt => 7 / 20

/-- Governor droop constant `R_g` (p.u.) for synchronous thermal plant types: Nuclear `0.04`,
CCGT `0.01`, OCGT `0.03`. -/
noncomputable def thermalDroopR : ThermalType → ℝ
  | .nuclear => 1 / 25
  | .ccgt => 1 / 100
  | .ocgt => 3 / 100

/-- Synchronous load-damping parameter `D_g` (p.u.) for thermal plant types (`0.6`). -/
noncomputable def thermalDampingD : ThermalType → ℝ
  | .nuclear => 3 / 5
  | .ccgt => 3 / 5
  | .ocgt => 3 / 5

/-- Inertia constant `H_g` (s) across all plant types, returning `none` for droop converters. -/
noncomputable def plantInertiaH : PlantType → Option ℝ
  | .nuclear => some (thermalInertiaH .nuclear)
  | .ccgt => some (thermalInertiaH .ccgt)
  | .ocgt => some (thermalInertiaH .ocgt)
  | .vsm => some 6
  | .droop => none

/-- Gain factor `K_g` (p.u.) across all plant types (`1.0` for VSM and droop converters). -/
noncomputable def plantGainK : PlantType → Option ℝ
  | .nuclear => some (thermalGainK .nuclear)
  | .ccgt => some (thermalGainK .ccgt)
  | .ocgt => some (thermalGainK .ocgt)
  | .vsm => some 1
  | .droop => some 1

/-- High-pressure turbine power fraction `F_g` (p.u.) across plant types, returning `none` for
converter technologies. -/
noncomputable def plantHpFractionF : PlantType → Option ℝ
  | .nuclear => some (thermalHpFractionF .nuclear)
  | .ccgt => some (thermalHpFractionF .ccgt)
  | .ocgt => some (thermalHpFractionF .ocgt)
  | .vsm => none
  | .droop => none

/-- Droop constant `R_g` (p.u.) across all plant types, returning `none` for VSM converters and
`0.05` for droop converters. -/
noncomputable def plantDroopR : PlantType → Option ℝ
  | .nuclear => some (thermalDroopR .nuclear)
  | .ccgt => some (thermalDroopR .ccgt)
  | .ocgt => some (thermalDroopR .ocgt)
  | .vsm => none
  | .droop => some (1 / 20)

/-- Damping parameter `D_g` (p.u.) across all plant types, returning `none` for droop converters
and `0.6` for VSM converters. -/
noncomputable def plantDampingD : PlantType → Option ℝ
  | .nuclear => some (thermalDampingD .nuclear)
  | .ccgt => some (thermalDampingD .ccgt)
  | .ocgt => some (thermalDampingD .ocgt)
  | .vsm => some (3 / 5)
  | .droop => none

/-- Physical positivity and strict unit-interval turbine-fraction bounds (`0 < H`, `0 < K`,
`0 < F < 1`, `0 < R`, `0 < D`) for every synchronous thermal plant type. -/
theorem thermalPlantParams_pos (tp : ThermalType) :
    0 < thermalInertiaH tp ∧ 0 < thermalGainK tp ∧ 0 < thermalHpFractionF tp ∧
      thermalHpFractionF tp < 1 ∧ 0 < thermalDroopR tp ∧ 0 < thermalDampingD tp := by
  cases tp <;> simp [thermalInertiaH, thermalGainK, thermalHpFractionF, thermalDroopR,
    thermalDampingD] <;> norm_num

/-- Modified two-area IEEE RTS-96 bus count (`48` buses). -/
def rts96BusCount : ℕ := 48

/-- Number of synchronous generators in the modified IEEE RTS-96 case study (`20` units). -/
def rts96GenCount : ℕ := 20

/-- Number of wind farms in the modified IEEE RTS-96 case study (`16` farms). -/
def rts96WindCount : ℕ := 16

/-- Number of VSM-controlled grid-forming wind farms (`4` farms). -/
def rts96VsmWindCount : ℕ := 4

/-- Number of droop-controlled grid-forming wind farms (`2` farms). -/
def rts96DroopWindCount : ℕ := 2

/-- Number of credible single-generator contingencies (`4` units: indices `1, 6, 8, 10`). -/
def rts96ContingencyGenCount : ℕ := 4

/-- Number of wind power realization scenarios (`10` scenarios). -/
def rts96WindScenarioCount : ℕ := 10

/-- Five-day scheduling horizon length in hours (`T = 120` h). -/
def rts96HorizonHours : ℕ := 120

/-- Zero-indexed contingency hour corresponding to 1-indexed hour `67` (day 3, hour 19). -/
def rts96ContingencyHour : ℕ := 66

/-- Consistency checks on the modified IEEE RTS-96 case study counts: `4 + 2 = 6 ≤ 16`
grid-forming wind farms, `(4 + 1) * 10 = 50` scenarios, and `66 + 1 = 67 < 120`. -/
theorem rts96_counts_consistent :
    rts96VsmWindCount + rts96DroopWindCount = 6 ∧
      rts96VsmWindCount + rts96DroopWindCount ≤ rts96WindCount ∧
      (rts96ContingencyGenCount + 1) * rts96WindScenarioCount = 50 ∧
      rts96ContingencyHour + 1 = 67 ∧
      rts96ContingencyHour < rts96HorizonHours := by
  decide

/-- Day-3 operational cost component summations (USD) without frequency constraints
(`788 + 405561 + 4196 = 410545`) and with frequency constraints
(`2248 + 420886 + 9249 = 432383`). -/
theorem day3_cost_totals_eq :
    (788 : ℝ) + 405561 + 4196 = 410545 ∧ (2248 : ℝ) + 420886 + 9249 = 432383 := by
  norm_num

/-- Rigorous verification of the reported day-3 relative cost increases (`5.32%` total, `185%`
start-up, `3.78%` operation, `120%` reserves) within reported rounding precision. -/
theorem day3_cost_relative_increases :
    |(432383 - 410545 : ℝ) / 410545 - 532 / 10000| < 1 / 10000 ∧
      |(2248 - 788 : ℝ) / 788 - 185 / 100| < 5 / 1000 ∧
      |(420886 - 405561 : ℝ) / 405561 - 378 / 10000| < 1 / 10000 ∧
      |(9249 - 4196 : ℝ) / 4196 - 120 / 100| < 5 / 1000 := by
  norm_num

end CaseStudyTables

/-! ### 4. Intended-Domain Non-Vacuity and Strict Cost Separation Witnesses -/

section NonVacuityAndCostSeparation

private def witnessEdges : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 0), (1, 2), (2, 1)}
private def witnessThermalType : Fin 3 → ThermalType | 0 => .nuclear | 1 => .ccgt | 2 => .ocgt
private def witnessUnitCap : Fin 3 → ℝ | 0 => 400 | 1 => 300 | 2 => 100
private def witnessPMin : Fin 3 → ℝ | 0 => 100 | 1 => 50 | 2 => 20
private def witnessPMax : Fin 3 → ℝ | 0 => 400 | 1 => 300 | 2 => 100
private def witnessUInit : Fin 3 → ℝ := fun _ ↦ 1
private def witnessPInit : Fin 3 → ℝ | 0 => 200 | 1 => 100 | 2 => 30
private def witnessCostDA : Fin 3 → ℝ | 0 => 10 | 1 => 20 | 2 => 40
private def witnessCostResUp : Fin 3 → ℝ | 0 => 30 | 1 => 35 | 2 => 50

private def witnessDemand : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 230 | 0, 1 => 250 | 0, 2 => 250
  | 1, 0 => 100 | 1, 1 => 100 | 1, 2 => 120
  | 2, 0 => 70  | 2, 1 => 70  | 2, 2 => 30

private def witnessAvail : Fin 3 → (Option (Fin 2) × Fin 2) → Fin 3 → ℝ
  | 2, (some 0, _), 1 => 0 | 2, (some 0, _), 2 => 0
  | 1, (some 1, _), 1 => 0 | 1, (some 1, _), 2 => 0
  | _, _, _ => 1

private noncomputable def witnessOutageLoss : (Option (Fin 2) × Fin 2) → Fin 3 → ℝ
  | (some 0, _), 1 => 1 / 50 | (some 1, _), 1 => 1 / 40 | _, _ => 0

private def witnessWindBus : Fin 2 → Fin 3 | 0 => 0 | 1 => 2

private def witnessWindDA : Fin 2 → Fin 3 → ℝ
  | 0, 0 => 40 | 0, 1 => 60 | 0, 2 => 40
  | 1, 0 => 30 | 1, 1 => 40 | 1, 2 => 20

private def witnessWindReal : Fin 2 → (Option (Fin 2) × Fin 2) → Fin 3 → ℝ
  | 0, (_, 1), t => witnessWindDA 0 t + 15
  | 1, (_, 1), t => witnessWindDA 1 t + 10
  | j, _, t => witnessWindDA j t

private noncomputable def witnessProb : (Option (Fin 2) × Fin 2) → ℝ :=
  normalizeScenarioWeights
    (jointScenarioProb (contingencyProb (fun _ : Fin 2 ↦ failureRate 1000) 1)
      (windScenarioProb (Fin 2)))

private noncomputable def witnessParams :
    StochUCParams (Fin 3) (Fin 3) (Fin 2) (Option (Fin 2) × Fin 2) 3 where
  lines := witnessEdges
  genBus := id
  windBus := witnessWindBus
  susceptance := fun _ _ ↦ 100
  lineCap := fun _ _ ↦ 200
  prob := witnessProb
  demand := witnessDemand
  windRealization := witnessWindReal
  avail := witnessAvail
  outageLoss := witnessOutageLoss
  costStartUp := fun _ ↦ 100
  costShutDown := fun _ ↦ 50
  costDA := witnessCostDA
  costResUp := witnessCostResUp
  costResDn := fun _ ↦ 5
  voll := 1000
  pMin := witnessPMin
  pMax := witnessPMax
  resUpCap := fun _ ↦ 150
  resDnCap := fun _ ↦ 50
  rampUp := fun _ ↦ 180
  rampDn := fun _ ↦ 150
  minUpDur := fun _ ↦ 1
  minDownDur := fun _ ↦ 1
  uInit := witnessUInit
  pInit := witnessPInit
  rUpInit := fun _ _ ↦ 0
  rDnInit := fun _ _ ↦ 0
  unitCap := witnessUnitCap
  gainFactor := fun i ↦ thermalGainK (witnessThermalType i)
  hpFraction := fun i ↦ thermalHpFractionF (witnessThermalType i)
  droopConst := fun i ↦ thermalDroopR (witnessThermalType i)
  inertiaConst := fun i ↦ thermalInertiaH (witnessThermalType i)
  vsmCap := 150
  droopConvCap := 50
  vsmInertia := 9 / 5
  sysDamping := 2
  baseFreq := 50
  rocofLim := 1 / 2
  qssLim := 1 / 5
  fLim := fun _ _ ↦ 2
  rLim := fun _ _ ↦ 9
  mLim := fun _ _ ↦ 5

private def witnessU : Fin 3 → Fin 3 → ℝ
  | 0, _ => 1 | 1, _ => 1 | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 0

private def witnessZ : Fin 3 → Fin 3 → ℝ
  | 2, 2 => 1 | _, _ => 0

private def witnessP : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 200 | 0, 1 => 200 | 0, 2 => 220
  | 1, 0 => 100 | 1, 1 => 100 | 1, 2 => 120
  | 2, 0 => 30  | 2, 1 => 20  | 2, 2 => 0

private noncomputable def witnessDeltaDA : Fin 3 → Fin 3 → ℝ
  | 0, _ => 1 / 5 | 1, _ => 1 / 10 | 2, _ => 0

private def witnessRUp : Fin 3 → (Option (Fin 2) × Fin 2) → Fin 3 → ℝ
  | 0, (some 0, _), 1 => 20
  | 0, (some 1, _), 1 => 100
  | 0, (some 1, _), 2 => 120
  | _, _, _ => 0

private def witnessRDn : Fin 3 → (Option (Fin 2) × Fin 2) → Fin 3 → ℝ
  | 0, (some 1, _), _ => 0
  | 0, (_, 1), _ => 10
  | _, _, _ => 0

private def witnessWSpill : Fin 2 → (Option (Fin 2) × Fin 2) → Fin 3 → ℝ
  | 0, (some 1, 1), _ => 15
  | 0, (_, 1), _ => 5
  | 1, (_, 1), _ => 10
  | _, _, _ => 0

private noncomputable def witnessDeltaRT : Fin 3 → (Option (Fin 2) × Fin 2) → Fin 3 → ℝ
  | 0, (some 0, _), 1 => 2 / 5
  | 2, (some 0, _), 1 => -1 / 5
  | 0, (some 1, _), 1 => 6 / 5
  | 0, (some 1, _), 2 => 7 / 5
  | n, _, t => witnessDeltaDA n t

private noncomputable def witnessKGain : Fin 3 → (Option (Fin 2) × Fin 2) → Fin 3 → ℝ :=
  fun i ξ t ↦
    ((witnessParams.unitCap i * witnessParams.gainFactor i) / totalSysCap witnessParams) *
      witnessU i t * witnessAvail i ξ t

private noncomputable def witnessFSys : (Option (Fin 2) × Fin 2) → Fin 3 → ℝ :=
  fun ξ t ↦ ∑ i : Fin 3,
    (witnessParams.hpFraction i * witnessKGain i ξ t) / witnessParams.droopConst i

private noncomputable def witnessRSys : (Option (Fin 2) × Fin 2) → Fin 3 → ℝ :=
  fun ξ t ↦ ∑ i : Fin 3, witnessKGain i ξ t / witnessParams.droopConst i

private noncomputable def witnessMSys : (Option (Fin 2) × Fin 2) → Fin 3 → ℝ :=
  fun ξ t ↦ ∑ i : Fin 3, 2 * witnessParams.inertiaConst i * witnessKGain i ξ t

private noncomputable def witnessSchedule :
    StochUCSchedule (Fin 3) (Fin 3) (Fin 2) (Option (Fin 2) × Fin 2) 3 where
  p := witnessP
  u := witnessU
  y := fun _ _ ↦ 0
  z := witnessZ
  w := witnessWindDA
  deltaDA := witnessDeltaDA
  deltaRT := witnessDeltaRT
  rUp := witnessRUp
  rDn := witnessRDn
  wSpill := witnessWSpill
  lShed := fun _ _ _ ↦ 0
  kGain := witnessKGain
  fSys := witnessFSys
  rSys := witnessRSys
  mSys := witnessMSys

private lemma witnessParams_totalSysCap : totalSysCap witnessParams = 1000 := by
  rw [totalSysCap_def]
  simp [witnessParams, Fin.sum_univ_three, witnessUnitCap]
  norm_num

private lemma witness_active_params (ξ : Option (Fin 2) × Fin 2) (t : Fin 3) :
    ((witnessSchedule.fSys ξ t = 1021 / 120 ∧ witnessSchedule.rSys ξ t = 1379 / 30 ∧
        witnessSchedule.mSys ξ t + witnessParams.vsmInertia = 10993 / 1000) ∨
      (witnessSchedule.fSys ξ t = 37 / 5 ∧ witnessSchedule.rSys ξ t = 214 / 5 ∧
        witnessSchedule.mSys ξ t + witnessParams.vsmInertia = 2487 / 250) ∨
      (witnessSchedule.fSys ξ t = 427 / 120 ∧ witnessSchedule.rSys ξ t = 389 / 30 ∧
        witnessSchedule.mSys ξ t + witnessParams.vsmInertia = 6373 / 1000) ∨
      (witnessSchedule.fSys ξ t = 49 / 20 ∧ witnessSchedule.rSys ξ t = 49 / 5 ∧
        witnessSchedule.mSys ξ t + witnessParams.vsmInertia = 666 / 125)) := by
  rcases ξ with ⟨c, ω⟩
  have hcap : totalSysCap witnessParams = 1000 := witnessParams_totalSysCap
  have hk_rw : ∀ i : Fin 3, witnessKGain i (c, ω) t =
      ((witnessParams.unitCap i * witnessParams.gainFactor i) / 1000) *
        witnessU i t * witnessAvail i (c, ω) t := by
    intro i; simp [witnessKGain, hcap]
  have hm_eq : witnessSchedule.mSys (c, ω) t + witnessParams.vsmInertia =
      (∑ i : Fin 3, 2 * witnessParams.inertiaConst i * witnessKGain i (c, ω) t) + 9 / 5 := rfl
  have hf_eq : witnessSchedule.fSys (c, ω) t =
      ∑ i : Fin 3, (witnessParams.hpFraction i * witnessKGain i (c, ω) t) /
        witnessParams.droopConst i := rfl
  have hr_eq : witnessSchedule.rSys (c, ω) t =
      ∑ i : Fin 3, witnessKGain i (c, ω) t / witnessParams.droopConst i := rfl
  rw [hf_eq, hr_eq, hm_eq]
  simp only [Fin.sum_univ_three, hk_rw, witnessParams, witnessUnitCap, witnessThermalType,
    thermalGainK, thermalHpFractionF, thermalDroopR, thermalInertiaH]
  rcases c with _ | k
  · fin_cases t <;> fin_cases ω <;> simp only [witnessU, witnessAvail]
    · left; norm_num
    · left; norm_num
    · left; norm_num
    · left; norm_num
    · right; left; norm_num
    · right; left; norm_num
  · fin_cases k <;> fin_cases t <;> fin_cases ω <;> simp only [witnessU, witnessAvail]
    · left; norm_num
    · left; norm_num
    · right; left; norm_num
    · right; left; norm_num
    · right; left; norm_num
    · right; left; norm_num
    · left; norm_num
    · left; norm_num
    · right; right; left; norm_num
    · right; right; left; norm_num
    · right; right; right; norm_num
    · right; right; right; norm_num

private lemma witness_isUnderdamped (M D Rg Fg : ℝ) (hM : 0 < M) (hD : 0 ≤ D + Fg)
    (hDR : 0 < D + Rg) (hFR : Fg < Rg) (hsq : (M + 2 * (D + Fg)) ^ 2 < 4 * M * 2 * (D + Rg)) :
    IsUnderdampedSys M 2 D Rg Fg := by
  rw [isUnderdampedSys_iff, dampingRatio_def]
  refine ⟨hM, by norm_num, hDR, hD, hFR, ?_⟩
  rw [div_lt_one (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos hM (by norm_num)) hDR)))]
  rw [← sq_lt_sq₀ (add_nonneg hM.le (mul_nonneg (by norm_num) hD))
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
  rw [mul_pow, Real.sq_sqrt (mul_pos (mul_pos hM (by norm_num)) hDR).le]
  linarith

private lemma witness_convUnits_0 : convUnitsAtBus witnessParams.genBus (0 : Fin 3) = {0} := by
  ext i; rw [mem_convUnitsAtBus, Finset.mem_singleton]; fin_cases i <;> decide

private lemma witness_convUnits_1 : convUnitsAtBus witnessParams.genBus (1 : Fin 3) = {1} := by
  ext i; rw [mem_convUnitsAtBus, Finset.mem_singleton]; fin_cases i <;> decide

private lemma witness_convUnits_2 : convUnitsAtBus witnessParams.genBus (2 : Fin 3) = {2} := by
  ext i; rw [mem_convUnitsAtBus, Finset.mem_singleton]; fin_cases i <;> decide

private lemma witness_windUnits_0 :
    windUnitsAtBus witnessParams.windBus (0 : Fin 3) = {0} := by
  ext j; rw [mem_windUnitsAtBus, Finset.mem_singleton]; fin_cases j <;> decide

private lemma witness_windUnits_1 :
    windUnitsAtBus witnessParams.windBus (1 : Fin 3) = ∅ := by
  ext j; rw [mem_windUnitsAtBus]; simp only [Finset.notMem_empty, iff_false]; fin_cases j <;> decide

private lemma witness_windUnits_2 :
    windUnitsAtBus witnessParams.windBus (2 : Fin 3) = {1} := by
  ext j; rw [mem_windUnitsAtBus, Finset.mem_singleton]; fin_cases j <;> decide

private lemma witness_outNeighbors_0 : outNeighbors witnessParams.lines (0 : Fin 3) = {1} := by
  ext m; rw [mem_outNeighbors, Finset.mem_singleton]; fin_cases m <;> decide

private lemma witness_outNeighbors_1 :
    outNeighbors witnessParams.lines (1 : Fin 3) = {0, 2} := by
  ext m; rw [mem_outNeighbors, Finset.mem_insert, Finset.mem_singleton]; fin_cases m <;> decide

private lemma witness_outNeighbors_2 : outNeighbors witnessParams.lines (2 : Fin 3) = {1} := by
  ext m; rw [mem_outNeighbors, Finset.mem_singleton]; fin_cases m <;> decide

private lemma witness_isVarDomainValid : IsVarDomainValid witnessSchedule := by
  rw [isVarDomainValid_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t
    rcases i with ⟨_ | _ | _ | _, hi⟩ <;> rcases t with ⟨_ | _ | _ | _, ht⟩ <;>
      first | omega | simp [witnessSchedule, witnessP]
  · intro j t
    rcases j with ⟨_ | _ | _, hj⟩ <;> rcases t with ⟨_ | _ | _ | _, ht⟩ <;>
      first | omega | simp [witnessSchedule, witnessWindDA]
  · intro n t
    rcases n with ⟨_ | _ | _ | _, hn⟩ <;> rcases t with ⟨_ | _ | _ | _, ht⟩ <;>
      first | omega | simp [witnessSchedule, witnessDeltaDA]
  · intro i ⟨c, ω⟩ t
    have hcap : totalSysCap witnessParams = 1000 := witnessParams_totalSysCap
    change 0 ≤ ((witnessParams.unitCap i * witnessParams.gainFactor i) /
        totalSysCap witnessParams) * witnessU i t * witnessAvail i (c, ω) t
    rw [hcap]
    have hg : 0 ≤ witnessParams.unitCap i * witnessParams.gainFactor i := by
      fin_cases i <;> simp [witnessParams, witnessUnitCap, witnessThermalType, thermalGainK] <;>
        norm_num
    have hu : 0 ≤ witnessU i t := by fin_cases i <;> fin_cases t <;> simp [witnessU]
    have ha : 0 ≤ witnessAvail i (c, ω) t := by
      rcases i with ⟨_ | _ | _ | _, hi⟩ <;> rcases c with _ | ⟨_ | _ | _, hk⟩ <;>
        rcases t with ⟨_ | _ | _ | _, ht⟩ <;> first | omega | simp [witnessAvail]
    exact mul_nonneg (mul_nonneg (div_nonneg hg (by norm_num)) hu) ha
  · intro i ⟨c, ω⟩ t
    rcases i with ⟨_ | _ | _ | _, hi⟩ <;> rcases c with _ | ⟨_ | _ | _, hk⟩ <;>
      rcases ω with ⟨_ | _ | _, hω⟩ <;> rcases t with ⟨_ | _ | _ | _, ht⟩ <;>
      first | omega | simp [witnessSchedule, witnessRUp, witnessRDn]
  · intro _ _ _; simp [witnessSchedule]
  · intro j ⟨c, ω⟩ t
    rcases j with ⟨_ | _ | _, hj⟩ <;> rcases c with _ | ⟨_ | _ | _, hk⟩ <;>
      rcases ω with ⟨_ | _ | _, hω⟩ <;> rcases t with ⟨_ | _ | _ | _, ht⟩ <;>
      first | omega | simp [witnessSchedule, witnessWSpill]
  · intro ξ t
    rcases witness_active_params ξ t with ⟨hf, hr, hm⟩ | ⟨hf, hr, hm⟩ |
      ⟨hf, hr, hm⟩ | ⟨hf, hr, hm⟩ <;>
      simp only [witnessParams] at hm <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  · intro i
    refine ⟨?_, ?_, ?_⟩ <;> rw [PaperLib.UnitCommitment.isBinaryVec_iff] <;> intro t <;>
      rcases i with ⟨_ | _ | _ | _, hi⟩ <;> rcases t with ⟨_ | _ | _ | _, ht⟩ <;>
      first | omega | simp [witnessSchedule, witnessU, witnessZ]

private lemma witness_rocof_qss_lim :
    (∀ ξ t, witnessParams.outageLoss ξ t ≤
      witnessParams.rocofLim / witnessParams.baseFreq *
        (witnessSchedule.mSys ξ t + witnessParams.vsmInertia)) ∧
    (∀ ξ t, witnessParams.fLim ξ t ≤ witnessSchedule.fSys ξ t ∧
      witnessParams.rLim ξ t ≤ witnessSchedule.rSys ξ t ∧
      witnessParams.mLim ξ t ≤ witnessSchedule.mSys ξ t + witnessParams.vsmInertia) ∧
    (∀ ξ t, witnessParams.outageLoss ξ t ≤
      witnessParams.qssLim / witnessParams.baseFreq *
        (witnessParams.sysDamping + witnessSchedule.rSys ξ t)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨c, ω⟩ t
    have hM_ge : 5 ≤ witnessSchedule.mSys (c, ω) t + witnessParams.vsmInertia := by
      rcases witness_active_params (c, ω) t with ⟨_, _, hm⟩ | ⟨_, _, hm⟩ |
        ⟨_, _, hm⟩ | ⟨_, _, hm⟩ <;> linarith
    have hdP_le : witnessParams.outageLoss (c, ω) t ≤ 1 / 40 := by
      rcases c with _ | k
      · simp [witnessParams, witnessOutageLoss]
      · fin_cases k <;> fin_cases t <;> simp [witnessParams, witnessOutageLoss]; norm_num
    have hrhs : (witnessParams.rocofLim / witnessParams.baseFreq) * 5 = 1 / 20 := by
      simp [witnessParams]; norm_num
    have hmono : (witnessParams.rocofLim / witnessParams.baseFreq) * 5 ≤
        (witnessParams.rocofLim / witnessParams.baseFreq) *
          (witnessSchedule.mSys (c, ω) t + witnessParams.vsmInertia) := by
      refine mul_le_mul_of_nonneg_left hM_ge ?_
      simp [witnessParams]; norm_num
    linarith
  · intro ξ t
    rcases witness_active_params ξ t with ⟨hf, hr, hm⟩ | ⟨hf, hr, hm⟩ |
      ⟨hf, hr, hm⟩ | ⟨hf, hr, hm⟩ <;>
      refine ⟨?_, ?_, ?_⟩ <;> simp [witnessParams] at hm ⊢ <;> linarith
  · intro ξ t
    have hR_ge : 9 ≤ witnessSchedule.rSys ξ t := by
      rcases witness_active_params ξ t with ⟨_, hr, _⟩ | ⟨_, hr, _⟩ |
        ⟨_, hr, _⟩ | ⟨_, hr, _⟩ <;> linarith
    have hdP_le : witnessParams.outageLoss ξ t ≤ 1 / 40 := by
      rcases ξ with ⟨_ | k, ω⟩
      · simp [witnessParams, witnessOutageLoss]
      · fin_cases k <;> fin_cases t <;> simp [witnessParams, witnessOutageLoss]; norm_num
    have hd_nonneg : 0 ≤ witnessParams.qssLim / witnessParams.baseFreq := by
      simp [witnessParams]; norm_num
    have hmono : (witnessParams.qssLim / witnessParams.baseFreq) * (witnessParams.sysDamping + 9) ≤
        (witnessParams.qssLim / witnessParams.baseFreq) *
          (witnessParams.sysDamping + witnessSchedule.rSys ξ t) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hR_ge _) hd_nonneg
    have hrhs :
        (witnessParams.qssLim / witnessParams.baseFreq) * (witnessParams.sysDamping + 9) =
          11 / 250 := by
      simp [witnessParams]; norm_num
    linarith

private lemma witness_isRealTimeBalanced : IsRealTimeBalanced witnessParams witnessSchedule := by
  rw [isRealTimeBalanced_iff]
  intro n ⟨c, ω⟩ t
  rcases n with ⟨_ | _ | _ | _, hn⟩
  · have hn0 : (⟨0, hn⟩ : Fin 3) = 0 := rfl
    rw [hn0, witness_convUnits_0, witness_windUnits_0, witness_outNeighbors_0]
    simp only [Finset.sum_singleton, witnessParams, witnessSchedule]
    rcases c with _ | k
    · fin_cases ω <;> fin_cases t <;>
        simp [witnessRUp, witnessRDn, witnessP, witnessAvail, witnessDeltaDA, witnessDeltaRT,
          witnessWindReal, witnessWindDA, witnessWSpill] <;> norm_num
    · fin_cases k <;> fin_cases ω <;> fin_cases t <;>
        simp [witnessRUp, witnessRDn, witnessP, witnessAvail, witnessDeltaDA, witnessDeltaRT,
          witnessWindReal, witnessWindDA, witnessWSpill] <;> norm_num
  · have hn1 : (⟨1, hn⟩ : Fin 3) = 1 := rfl
    rw [hn1, witness_convUnits_1, witness_windUnits_1, witness_outNeighbors_1]
    simp only [Finset.sum_singleton, Finset.sum_empty,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), witnessParams, witnessSchedule]
    rcases c with _ | k
    · fin_cases ω <;> fin_cases t <;>
        simp [witnessRUp, witnessRDn, witnessP, witnessAvail, witnessDeltaDA, witnessDeltaRT]
    · fin_cases k <;> fin_cases ω <;> fin_cases t <;>
        simp [witnessRUp, witnessRDn, witnessP, witnessAvail, witnessDeltaDA, witnessDeltaRT] <;>
        norm_num
  · have hn2 : (⟨2, hn⟩ : Fin 3) = 2 := rfl
    rw [hn2, witness_convUnits_2, witness_windUnits_2, witness_outNeighbors_2]
    simp only [Finset.sum_singleton, witnessParams, witnessSchedule]
    rcases c with _ | k
    · fin_cases ω <;> fin_cases t <;>
        simp [witnessRUp, witnessRDn, witnessP, witnessAvail, witnessDeltaDA, witnessDeltaRT,
          witnessWindReal, witnessWindDA, witnessWSpill]
    · fin_cases k <;> fin_cases ω <;> fin_cases t <;>
        simp [witnessRUp, witnessRDn, witnessP, witnessAvail, witnessDeltaDA, witnessDeltaRT,
          witnessWindReal, witnessWindDA, witnessWSpill] <;> norm_num
  · omega

private lemma witness_isDispatchReserveBounded :
    IsDispatchReserveBounded witnessParams witnessSchedule := by
  rw [isDispatchReserveBounded_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i ⟨c, ω⟩ t
    rcases c with _ | k
    · fin_cases i <;> fin_cases ω <;> fin_cases t <;>
        simp [witnessParams, witnessSchedule, witnessP, witnessU, witnessRUp, witnessPMax] <;>
        norm_num
    · fin_cases i <;> fin_cases k <;> fin_cases ω <;> fin_cases t <;>
        simp [witnessParams, witnessSchedule, witnessP, witnessU, witnessRUp, witnessPMax] <;>
        norm_num
  · intro i ⟨c, ω⟩ t
    rcases c with _ | k
    · fin_cases i <;> fin_cases ω <;> fin_cases t <;>
        simp [witnessParams, witnessSchedule, witnessP, witnessU, witnessRDn, witnessPMin] <;>
        norm_num
    · fin_cases i <;> fin_cases k <;> fin_cases ω <;> fin_cases t <;>
        simp [witnessParams, witnessSchedule, witnessP, witnessU, witnessRDn, witnessPMin] <;>
        norm_num
  · intro i ⟨c, ω⟩ t
    rcases c with _ | k
    · fin_cases i <;> fin_cases ω <;> fin_cases t <;>
        simp [witnessParams, witnessSchedule, witnessRUp, witnessAvail]
    · fin_cases i <;> fin_cases k <;> fin_cases ω <;> fin_cases t <;>
        simp [witnessParams, witnessSchedule, witnessRUp, witnessAvail] <;> norm_num
  · intro i ⟨c, ω⟩ t
    rcases c with _ | k
    · fin_cases i <;> fin_cases ω <;> fin_cases t <;>
        simp [witnessParams, witnessSchedule, witnessRDn, witnessAvail] <;> norm_num
    · fin_cases i <;> fin_cases k <;> fin_cases ω <;> fin_cases t <;>
        simp [witnessParams, witnessSchedule, witnessRDn, witnessAvail] <;> norm_num

private lemma witness_isStochUCFeasible : IsStochUCFeasible witnessParams witnessSchedule := by
  classical
  rw [isStochUCFeasible_iff, isBaseUCFeasible_iff, isLinearFreqConstrained_iff]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, witness_isRealTimeBalanced, witness_isDispatchReserveBounded,
      ?_, ?_, ?_, ?_, witness_isVarDomainValid⟩,
    witness_rocof_qss_lim.1, witness_rocof_qss_lim.2.1, witness_rocof_qss_lim.2.2⟩
  · rw [isDayAheadPowerBalanced_iff]
    intro n t
    rcases n with ⟨_ | _ | _ | _, hn⟩
    · have hn0 : (⟨0, hn⟩ : Fin 3) = 0 := rfl
      rw [hn0, witness_convUnits_0, witness_windUnits_0, witness_outNeighbors_0]
      simp only [Finset.sum_singleton]
      fin_cases t <;> simp [witnessParams, witnessSchedule, witnessP, witnessWindDA,
        witnessDemand, witnessDeltaDA] <;> norm_num
    · have hn1 : (⟨1, hn⟩ : Fin 3) = 1 := rfl
      rw [hn1, witness_convUnits_1, witness_windUnits_1, witness_outNeighbors_1]
      simp only [Finset.sum_singleton, Finset.sum_empty,
        Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
      fin_cases t <;> simp [witnessParams, witnessSchedule, witnessP,
        witnessDemand, witnessDeltaDA] <;> norm_num
    · have hn2 : (⟨2, hn⟩ : Fin 3) = 2 := rfl
      rw [hn2, witness_convUnits_2, witness_windUnits_2, witness_outNeighbors_2]
      simp only [Finset.sum_singleton]
      fin_cases t <;> simp [witnessParams, witnessSchedule, witnessP, witnessWindDA,
        witnessDemand, witnessDeltaDA] <;> norm_num
    · omega
  · rw [isDayAheadFlowBounded_iff]
    intro e he t
    simp only [witnessParams, witnessEdges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> fin_cases t <;>
      simp [witnessParams, witnessSchedule, witnessDeltaDA] <;> norm_num
  · rw [isMinOnlineTime_iff]
    intro i t τ _ hhi
    simp only [witnessParams] at hhi
    have hEq : τ = t := Fin.ext (by omega)
    subst hEq
    fin_cases i <;> fin_cases τ <;>
      simp [prevPeriod_def, witnessSchedule, witnessU, witnessParams, witnessUInit]
  · rw [isMinOfflineTime_iff]
    intro i t τ _ hhi
    simp only [witnessParams] at hhi
    have hEq : τ = t := Fin.ext (by omega)
    subst hEq
    fin_cases i <;> fin_cases τ <;>
      simp [prevPeriod_def, witnessSchedule, witnessU, witnessParams, witnessUInit]
  · rw [isStartUpShutDownValid_iff]
    constructor <;> intro i t <;> fin_cases i <;> fin_cases t <;>
      simp [prevPeriod_def, witnessSchedule, witnessU, witnessZ, witnessParams, witnessUInit]
  · rw [isRampBounded_iff]
    constructor
    · intro i ⟨c, ω⟩ t
      rcases c with _ | k
      · fin_cases i <;> fin_cases ω <;> fin_cases t <;>
          simp [prevPeriod_def, witnessParams, witnessSchedule, witnessP, witnessPInit,
            witnessRUp] <;> norm_num
      · fin_cases i <;> fin_cases k <;> fin_cases ω <;> fin_cases t <;>
          simp [prevPeriod_def, witnessParams, witnessSchedule, witnessP, witnessPInit,
            witnessRUp] <;> norm_num
    · intro i ⟨c, ω⟩ t
      rcases c with _ | k
      · fin_cases i <;> fin_cases ω <;> fin_cases t <;>
          simp [prevPeriod_def, witnessParams, witnessSchedule, witnessP, witnessPInit,
            witnessRDn] <;> norm_num
      · fin_cases i <;> fin_cases k <;> fin_cases ω <;> fin_cases t <;>
          simp [prevPeriod_def, witnessParams, witnessSchedule, witnessP, witnessPInit,
            witnessRDn] <;> norm_num
  · rw [isRealTimeFlowBounded_iff]
    intro e he ⟨c, ω⟩ t
    simp only [witnessParams, witnessEdges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases c with _ | k
    · rcases he with rfl | rfl | rfl | rfl <;> fin_cases ω <;> fin_cases t <;>
        simp [witnessParams, witnessSchedule, witnessDeltaRT, witnessDeltaDA] <;> norm_num
    · rcases he with rfl | rfl | rfl | rfl <;> fin_cases k <;> fin_cases ω <;> fin_cases t <;>
        simp [witnessParams, witnessSchedule, witnessDeltaRT, witnessDeltaDA] <;> norm_num
  · rw [isSpillShedBounded_iff]
    constructor
    · intro j ⟨c, ω⟩ t
      rcases c with _ | k
      · fin_cases j <;> fin_cases ω <;> fin_cases t <;>
          simp [witnessParams, witnessSchedule, witnessWSpill, witnessWindReal, witnessWindDA] <;>
          norm_num
      · fin_cases j <;> fin_cases k <;> fin_cases ω <;> fin_cases t <;>
          simp [witnessParams, witnessSchedule, witnessWSpill, witnessWindReal, witnessWindDA] <;>
          norm_num
    · intro n ⟨c, ω⟩ t
      rcases n with ⟨_ | _ | _ | _, hn⟩
      · fin_cases t <;> simp [witnessParams, witnessSchedule, witnessDemand]
      · fin_cases t <;> simp [witnessParams, witnessSchedule, witnessDemand]
      · fin_cases t <;> simp [witnessParams, witnessSchedule, witnessDemand]
      · omega
  · rw [isFreqParamDefined_iff]
    refine ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Non-degenerate intended-domain existence theorem: there exists a 3-bus, 3-unit (Nuclear,
CCGT, OCGT), 2-wind-farm, 6-scenario (`Option (Fin 2) × Fin 2`), 3-period symmetric grid
instance `P` with normalized scenario weights `Optimization.IsProbWeights P.prob` and a schedule
`S` with nontrivial commitment transitions, nonzero wind spillage, nonzero upward/downward reserve
deployments, nonzero real-time DC angle redispatch, and positive expected cost `0 < ucExpectedCost
P S` satisfying `IsStochUCFeasible P S`, underdamped dynamics, `IsExactFreqConstrained
entsoeThresholds`, strictly negative gaps `nadirGap < 0`, `rocofGap < 0`, `qssGap < 0`, and
`S.fSys ξ t < S.rSys ξ t` for every `(ξ, t)`. -/
theorem exists_nondegenerate_stochUC_and_exact_freq_feasible :
    ∃ (P : StochUCParams (Fin 3) (Fin 3) (Fin 2) (Option (Fin 2) × Fin 2) 3)
      (S : StochUCSchedule (Fin 3) (Fin 3) (Fin 2) (Option (Fin 2) × Fin 2) 3),
      IsSymmetricGrid P ∧
      Optimization.IsProbWeights P.prob ∧
      IsStochUCFeasible P S ∧
      0 < ucExpectedCost P S ∧
      (∃ i t, S.u i t = 0) ∧
      (∃ i t, S.u i t = 1) ∧
      (∃ ξ t, 0 < P.outageLoss ξ t) ∧
      (∀ ξ t,
        IsUnderdampedSys (S.mSys ξ t + P.vsmInertia) 2 P.sysDamping (S.rSys ξ t) (S.fSys ξ t) ∧
        IsExactFreqConstrained entsoeThresholds (S.mSys ξ t + P.vsmInertia) 2 P.sysDamping
          (S.rSys ξ t) (S.fSys ξ t) (P.outageLoss ξ t) ∧
        nadirGap entsoeThresholds (S.mSys ξ t + P.vsmInertia) 2 P.sysDamping
          (S.rSys ξ t) (S.fSys ξ t) (P.outageLoss ξ t) < 0 ∧
        rocofGap entsoeThresholds (S.mSys ξ t + P.vsmInertia) (P.outageLoss ξ t) < 0 ∧
        qssGap entsoeThresholds P.sysDamping (S.rSys ξ t) (P.outageLoss ξ t) < 0 ∧
        S.fSys ξ t < S.rSys ξ t) := by
  have hprob : Optimization.IsProbWeights witnessParams.prob :=
    isProbWeights_normalizeScenarioWeights
      (fun ξ ↦ jointScenarioProb_nonneg
        (contingencyProb_nonneg (fun _ ↦ failureRate_nonneg (by norm_num)) 1)
        (isProbWeights_windScenarioProb (Fin 2)).nonneg ξ)
      ⟨(none, 0), jointScenarioProb_pos
        (fun c ↦ contingencyProb_pos (fun _ ↦ failureRate_pos (by norm_num)) 1 c)
        (fun ω ↦ by simp [windScenarioProb_apply]) (none, 0)⟩
  refine ⟨witnessParams, witnessSchedule, ?_, hprob, witness_isStochUCFeasible, ?_,
    ⟨2, 2, rfl⟩, ⟨0, 0, rfl⟩, ⟨(some 0, 0), 1, by simp [witnessParams, witnessOutageLoss]⟩, ?_⟩
  · rw [isSymmetricGrid_iff]
    refine ⟨fun n m ↦ ?_, fun _ _ ↦ rfl⟩
    fin_cases n <;> fin_cases m <;> decide
  · rw [ucExpectedCost_def]
    have hda : dayAheadCost witnessParams witnessSchedule = 14650 := by
      rw [dayAheadCost_def, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [witnessParams, witnessSchedule, witnessCostDA, witnessP, witnessZ]
      norm_num
    have hrec_ge : ∀ (t : Fin 3) (ξ : Option (Fin 2) × Fin 2),
        -50 ≤ scenarioPeriodRecourseCost witnessParams witnessSchedule ξ t := fun t ⟨c, ω⟩ ↦ by
      rw [scenarioPeriodRecourseCost_def]
      rcases c with _ | k
      · fin_cases ω <;> fin_cases t <;>
          simp [Fin.sum_univ_three, witnessParams, witnessSchedule, witnessCostResUp,
            witnessRUp, witnessRDn] <;> norm_num
      · fin_cases k <;> fin_cases ω <;> fin_cases t <;>
          simp [Fin.sum_univ_three, witnessParams, witnessSchedule, witnessCostResUp,
            witnessRUp, witnessRDn] <;> norm_num
    have hsum_rec_ge : ∀ t : Fin 3,
        -50 ≤ ∑ ξ : Option (Fin 2) × Fin 2,
          witnessParams.prob ξ * scenarioPeriodRecourseCost witnessParams witnessSchedule ξ t :=
      fun t ↦ by
        have h1 : (∑ ξ : Option (Fin 2) × Fin 2, witnessParams.prob ξ * (-50 : ℝ)) ≤
            ∑ ξ : Option (Fin 2) × Fin 2, witnessParams.prob ξ *
              scenarioPeriodRecourseCost witnessParams witnessSchedule ξ t :=
          Finset.sum_le_sum fun ξ _ ↦
            mul_le_mul_of_nonneg_left (hrec_ge t ξ) (hprob.nonneg ξ)
        rw [← Finset.sum_mul, hprob.sum_eq_one, one_mul] at h1
        exact h1
    have htot_rec : -150 ≤ ∑ t : Fin 3, ∑ ξ : Option (Fin 2) × Fin 2,
        witnessParams.prob ξ * scenarioPeriodRecourseCost witnessParams witnessSchedule ξ t := by
      have h3 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3)))
        fun t _ ↦ hsum_rec_ge t
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      norm_num at h3
      exact h3
    rw [hda]
    linarith
  · have hAllUnd : ∀ ξ t,
        IsUnderdampedSys (witnessSchedule.mSys ξ t + witnessParams.vsmInertia) 2
          witnessParams.sysDamping (witnessSchedule.rSys ξ t) (witnessSchedule.fSys ξ t) :=
      fun ξ t ↦ by
        simp only [witnessParams]
        rcases witness_active_params ξ t with ⟨hf, hr, hm⟩ | ⟨hf, hr, hm⟩ |
          ⟨hf, hr, hm⟩ | ⟨hf, hr, hm⟩ <;> simp only [witnessParams] at hm <;> rw [hf, hr, hm] <;>
          exact witness_isUnderdamped _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num)
    have hLimUnd : IsUnderdampedSys 5 2 2 9 2 :=
      witness_isUnderdamped 5 2 9 2 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    have hdP_nonneg : ∀ ξ t, 0 ≤ witnessParams.outageLoss ξ t := fun ⟨c, _⟩ t ↦ by
      rcases c with _ | k
      · simp [witnessParams, witnessOutageLoss]
      · fin_cases k <;> fin_cases t <;> simp [witnessParams, witnessOutageLoss]
    have hdP_le : ∀ ξ t, witnessParams.outageLoss ξ t ≤ 1 / 40 := fun ⟨c, _⟩ t ↦ by
      rcases c with _ | k
      · simp [witnessParams, witnessOutageLoss]
      · fin_cases k <;> fin_cases t <;> simp [witnessParams, witnessOutageLoss]; norm_num
    have hlim_strict : ∀ ξ t, entsoeThresholds.baseFreq *
        |freqNadir 5 2 2 9 2 (witnessParams.outageLoss ξ t)| < entsoeThresholds.nadirLim :=
      fun ξ t ↦ by
        rw [freqNadir_def, entsoeThresholds_baseFreq, entsoeThresholds_nadirLim]
        have hA_lt : Real.sqrt (2 * (9 - 2) / 5) < 17 / 10 := by
          rw [show (2 : ℝ) * (9 - 2) / 5 = 14 / 5 by norm_num, Real.sqrt_lt' (by norm_num)]
          norm_num
        have hexp_le : Real.exp (-dampingRatio 5 2 2 9 2 * naturalFreq 5 2 2 9 *
            nadirTime 5 2 2 9 2) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have hpos : 0 < dampingRatio 5 2 2 9 2 * naturalFreq 5 2 2 9 * nadirTime 5 2 2 9 2 :=
            mul_pos (mul_pos hLimUnd.dampingRatio_pos hLimUnd.naturalFreq_pos)
              (nadirTime_pos hLimUnd)
          linarith
        have hval_nonneg : 0 ≤ 1 + Real.sqrt (2 * (9 - 2) / 5) *
            Real.exp (-dampingRatio 5 2 2 9 2 * naturalFreq 5 2 2 9 *
              nadirTime 5 2 2 9 2) := by positivity
        have h1_lt : 1 + Real.sqrt (2 * (9 - 2) / 5) *
            Real.exp (-dampingRatio 5 2 2 9 2 * naturalFreq 5 2 2 9 *
              nadirTime 5 2 2 9 2) < 27 / 10 := by
          have := mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg (2 * (9 - 2) / 5))
          linarith
        have hcoef_le : witnessParams.outageLoss ξ t / (2 + 9) ≤ (1 / 40) / 11 := by
          linarith [hdP_le ξ t]
        have hcoef_nonneg : 0 ≤ witnessParams.outageLoss ξ t / (2 + 9) := by
          have := hdP_nonneg ξ t; positivity
        rw [show -(witnessParams.outageLoss ξ t / (2 + 9)) *
            (1 + Real.sqrt (2 * (9 - 2) / 5) *
              Real.exp (-dampingRatio 5 2 2 9 2 * naturalFreq 5 2 2 9 *
                nadirTime 5 2 2 9 2)) =
            -((witnessParams.outageLoss ξ t / (2 + 9)) *
              (1 + Real.sqrt (2 * (9 - 2) / 5) *
                Real.exp (-dampingRatio 5 2 2 9 2 * naturalFreq 5 2 2 9 *
                  nadirTime 5 2 2 9 2))) by ring,
          abs_neg, abs_of_nonneg (mul_nonneg hcoef_nonneg hval_nonneg)]
        nlinarith
    have hEndToEnd := isExactFreqConstrained_of_isStochUCFeasible
      (th := entsoeThresholds) (T_turb := 2) (D_lim := fun _ _ ↦ 2)
      witness_isStochUCFeasible ⟨rfl, rfl, rfl, entsoeThresholds_baseFreq_pos⟩
      hdP_nonneg (fun _ _ ↦ hLimUnd)
      (fun ξ t ↦ isNadirConstrained_iff.mpr (by
        change |entsoeThresholds.baseFreq * freqNadir 5 2 2 9 2 (witnessParams.outageLoss ξ t)| ≤
          entsoeThresholds.nadirLim
        rw [abs_mul, abs_of_pos entsoeThresholds_baseFreq_pos]
        exact (hlim_strict ξ t).le))
      hAllUnd (fun _ _ ↦ by simp [witnessParams])
    intro ξ t
    have hNadirStrict : |entsoeThresholds.baseFreq *
        freqNadir (witnessSchedule.mSys ξ t + witnessParams.vsmInertia) 2
          witnessParams.sysDamping (witnessSchedule.rSys ξ t) (witnessSchedule.fSys ξ t)
          (witnessParams.outageLoss ξ t)| < entsoeThresholds.nadirLim := by
      have hanti := abs_freqNadir_antitone hLimUnd (hAllUnd ξ t)
        (by rcases witness_active_params ξ t with ⟨_, _, hm⟩ | ⟨_, _, hm⟩ |
          ⟨_, _, hm⟩ | ⟨_, _, hm⟩ <;> linarith)
        (by simp [witnessParams])
        (by rcases witness_active_params ξ t with ⟨_, hr, _⟩ | ⟨_, hr, _⟩ |
          ⟨_, hr, _⟩ | ⟨_, hr, _⟩ <;> linarith)
        (by rcases witness_active_params ξ t with ⟨hf, _, _⟩ | ⟨hf, _, _⟩ |
          ⟨hf, _, _⟩ | ⟨hf, _, _⟩ <;> linarith)
        (witnessParams.outageLoss ξ t)
      rw [abs_mul, abs_of_pos entsoeThresholds_baseFreq_pos]
      exact (mul_le_mul_of_nonneg_left hanti entsoeThresholds_baseFreq_pos.le).trans_lt
        (hlim_strict ξ t)
    have hRocofStrict : |entsoeThresholds.baseFreq *
        maxRocof (witnessSchedule.mSys ξ t + witnessParams.vsmInertia)
          (witnessParams.outageLoss ξ t)| < entsoeThresholds.rocofLim := by
      have hM_ge : 5 ≤ witnessSchedule.mSys ξ t + witnessParams.vsmInertia := by
        rcases witness_active_params ξ t with ⟨_, _, hm⟩ | ⟨_, _, hm⟩ |
          ⟨_, _, hm⟩ | ⟨_, _, hm⟩ <;> linarith
      rw [maxRocof_def, entsoeThresholds_baseFreq, entsoeThresholds_rocofLim,
        show (50 : ℝ) * -(witnessParams.outageLoss ξ t /
          (witnessSchedule.mSys ξ t + witnessParams.vsmInertia)) =
          -(50 * witnessParams.outageLoss ξ t /
            (witnessSchedule.mSys ξ t + witnessParams.vsmInertia)) by ring,
        abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (hdP_nonneg ξ t))
          (by linarith)),
        div_lt_iff₀ (by linarith)]
      linarith [hdP_le ξ t]
    have hQssStrict : |entsoeThresholds.baseFreq *
        steadyStateFreqDev witnessParams.sysDamping (witnessSchedule.rSys ξ t)
          (witnessParams.outageLoss ξ t)| < entsoeThresholds.qssLim := by
      have hR_ge : 9 ≤ witnessSchedule.rSys ξ t := by
        rcases witness_active_params ξ t with ⟨_, hr, _⟩ | ⟨_, hr, _⟩ |
          ⟨_, hr, _⟩ | ⟨_, hr, _⟩ <;> linarith
      rw [steadyStateFreqDev_def, entsoeThresholds_baseFreq, entsoeThresholds_qssLim]
      change |50 * -(witnessParams.outageLoss ξ t / (2 + witnessSchedule.rSys ξ t))| < 1 / 5
      rw [show (50 : ℝ) * -(witnessParams.outageLoss ξ t / (2 + witnessSchedule.rSys ξ t)) =
          -(50 * witnessParams.outageLoss ξ t / (2 + witnessSchedule.rSys ξ t)) by ring,
        abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (hdP_nonneg ξ t))
          (by linarith)),
        div_lt_iff₀ (by linarith)]
      linarith [hdP_le ξ t]
    refine ⟨hAllUnd ξ t, hEndToEnd.1 ξ t, ?_, ?_, ?_, ?_⟩
    · rw [nadirGap_def, sub_lt_zero, div_lt_one entsoeThresholds_nadirLim_pos]
      exact hNadirStrict
    · rw [rocofGap_def, sub_lt_zero, div_lt_one entsoeThresholds_rocofLim_pos]
      exact hRocofStrict
    · rw [qssGap_def, sub_lt_zero, div_lt_one entsoeThresholds_qssLim_pos]
      exact hQssStrict
    · rcases witness_active_params ξ t with ⟨hf, hr, _⟩ | ⟨hf, hr, _⟩ |
        ⟨hf, hr, _⟩ | ⟨hf, hr, _⟩ <;> linarith

private def sepPMin : Fin 2 → ℝ := fun _ ↦ 20
private def sepPMax : Fin 2 → ℝ := fun _ ↦ 100
private def sepCostDA : Fin 2 → ℝ
  | 0 => 10 | 1 => 50

private noncomputable def sepGainK : Fin 2 → ℝ
  | 0 => 49 / 50 | 1 => 11 / 10

private noncomputable def sepHpF : Fin 2 → ℝ
  | 0 => 1 / 4 | 1 => 3 / 20

private noncomputable def sepDroopR : Fin 2 → ℝ
  | 0 => 1 / 25 | 1 => 1 / 100

private noncomputable def sepInertiaH : Fin 2 → ℝ
  | 0 => 9 / 2 | 1 => 7

private noncomputable def sepParams : StochUCParams (Fin 2) (Fin 2) (Fin 1) (Fin 1) 1 where
  lines := {(0, 1), (1, 0)}
  genBus := id
  windBus := fun _ ↦ 0
  susceptance := fun _ _ ↦ 100
  lineCap := fun _ _ ↦ 100
  prob := fun _ ↦ 1
  demand := fun n _ ↦ if n = 0 then 50 else 0
  windRealization := fun _ _ _ ↦ 0
  avail := fun _ _ _ ↦ 1
  outageLoss := fun _ _ ↦ 2 / 25
  costStartUp := fun _ ↦ 0
  costShutDown := fun _ ↦ 0
  costDA := sepCostDA
  costResUp := fun _ ↦ 10
  costResDn := fun _ ↦ 0
  voll := 1000
  pMin := sepPMin
  pMax := sepPMax
  resUpCap := fun _ ↦ 50
  resDnCap := fun _ ↦ 50
  rampUp := fun _ ↦ 100
  rampDn := fun _ ↦ 100
  minUpDur := fun _ ↦ 1
  minDownDur := fun _ ↦ 1
  uInit := fun _ ↦ 1
  pInit := fun i ↦ if i = 0 then 50 else 0
  rUpInit := fun _ _ ↦ 0
  rDnInit := fun _ _ ↦ 0
  unitCap := fun _ ↦ 100
  gainFactor := sepGainK
  hpFraction := sepHpF
  droopConst := sepDroopR
  inertiaConst := sepInertiaH
  vsmCap := 0
  droopConvCap := 0
  vsmInertia := 0
  sysDamping := 2
  baseFreq := 50
  rocofLim := 1 / 2
  qssLim := 1 / 5
  fLim := fun _ _ ↦ 0
  rLim := fun _ _ ↦ 0
  mLim := fun _ _ ↦ 8

private def sepBaseU : Fin 2 → Fin 1 → ℝ
  | 0, _ => 1 | 1, _ => 0

private def sepBaseP : Fin 2 → Fin 1 → ℝ
  | 0, _ => 50 | 1, _ => 0

private noncomputable def sepBaseSchedule :
    StochUCSchedule (Fin 2) (Fin 2) (Fin 1) (Fin 1) 1 where
  p := sepBaseP
  u := sepBaseU
  y := fun _ _ ↦ 0
  z := fun i _ ↦ if i = 0 then 0 else 1
  w := fun _ _ ↦ 0
  deltaDA := fun _ _ ↦ 0
  deltaRT := fun _ _ _ ↦ 0
  rUp := fun _ _ _ ↦ 0
  rDn := fun _ _ _ ↦ 0
  wSpill := fun _ _ _ ↦ 0
  lShed := fun _ _ _ ↦ 0
  kGain := fun i ξ t ↦
    ((sepParams.unitCap i * sepParams.gainFactor i) / totalSysCap sepParams) *
      sepBaseU i t * sepParams.avail i ξ t
  fSys := fun _ _ ↦ (1 / 4) * (49 / 100) / (1 / 25)
  rSys := fun _ _ ↦ (49 / 100) / (1 / 25)
  mSys := fun _ _ ↦ 2 * (9 / 2) * (49 / 100)

private lemma sepParams_totalSysCap : totalSysCap sepParams = 200 := by
  rw [totalSysCap_def]
  simp [sepParams]
  norm_num

private lemma sep_convUnits_0 : convUnitsAtBus sepParams.genBus (0 : Fin 2) = {0} := by
  ext i; rw [mem_convUnitsAtBus, Finset.mem_singleton]; fin_cases i <;> decide

private lemma sep_convUnits_1 : convUnitsAtBus sepParams.genBus (1 : Fin 2) = {1} := by
  ext i; rw [mem_convUnitsAtBus, Finset.mem_singleton]; fin_cases i <;> decide

private lemma sep_windUnits_0 : windUnitsAtBus sepParams.windBus (0 : Fin 2) = {0} := by
  ext j; rw [mem_windUnitsAtBus, Finset.mem_singleton]; fin_cases j; decide

private lemma sep_windUnits_1 : windUnitsAtBus sepParams.windBus (1 : Fin 2) = ∅ := by
  ext j; rw [mem_windUnitsAtBus]; simp only [Finset.notMem_empty, iff_false]; fin_cases j; decide

private lemma sep_outNeighbors_0 : outNeighbors sepParams.lines (0 : Fin 2) = {1} := by
  ext m; rw [mem_outNeighbors, Finset.mem_singleton]; fin_cases m <;> decide

private lemma sep_outNeighbors_1 : outNeighbors sepParams.lines (1 : Fin 2) = {0} := by
  ext m; rw [mem_outNeighbors, Finset.mem_singleton]; fin_cases m <;> decide

private lemma sepBaseSchedule_isBaseFeasible : IsBaseUCFeasible sepParams sepBaseSchedule := by
  classical
  rw [isBaseUCFeasible_iff]
  have hcap : totalSysCap sepParams = 200 := sepParams_totalSysCap
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isDayAheadPowerBalanced_iff]
    intro n t
    rcases n with ⟨_ | _ | _, hn⟩
    · have hn0 : (⟨0, hn⟩ : Fin 2) = 0 := rfl
      rw [hn0, sep_convUnits_0, sep_windUnits_0, sep_outNeighbors_0]
      simp [sepParams, sepBaseSchedule, sepBaseP]
    · have hn1 : (⟨1, hn⟩ : Fin 2) = 1 := rfl
      rw [hn1, sep_convUnits_1, sep_windUnits_1, sep_outNeighbors_1]
      simp [sepParams, sepBaseSchedule, sepBaseP]
    · omega
  · rw [isDayAheadFlowBounded_iff]
    intro e he t
    simp only [sepParams, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [sepParams, sepBaseSchedule]
  · rw [isMinOnlineTime_iff]
    intro i t τ _ hhi
    simp only [sepParams] at hhi
    have hEq : τ = t := Fin.ext (by omega)
    subst hEq
    fin_cases i <;> fin_cases τ <;>
      simp [prevPeriod_def, sepParams, sepBaseSchedule, sepBaseU]
  · rw [isMinOfflineTime_iff]
    intro i t τ _ hhi
    simp only [sepParams] at hhi
    have hEq : τ = t := Fin.ext (by omega)
    subst hEq
    fin_cases i <;> fin_cases τ <;>
      simp [prevPeriod_def, sepParams, sepBaseSchedule, sepBaseU]
  · rw [isStartUpShutDownValid_iff]
    constructor <;> intro i t <;> fin_cases i <;> fin_cases t <;>
      simp [prevPeriod_def, sepParams, sepBaseSchedule, sepBaseU]
  · rw [isRealTimeBalanced_iff]
    intro n ξ t
    rcases n with ⟨_ | _ | _, hn⟩
    · have hn0 : (⟨0, hn⟩ : Fin 2) = 0 := rfl
      rw [hn0, sep_convUnits_0, sep_windUnits_0, sep_outNeighbors_0]
      simp [sepParams, sepBaseSchedule]
    · have hn1 : (⟨1, hn⟩ : Fin 2) = 1 := rfl
      rw [hn1, sep_convUnits_1, sep_windUnits_1, sep_outNeighbors_1]
      simp [sepParams, sepBaseSchedule]
    · omega
  · rw [isDispatchReserveBounded_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i ξ t <;> fin_cases i <;> fin_cases t <;>
      simp [sepParams, sepBaseSchedule, sepBaseP, sepBaseU, sepPMin, sepPMax] <;> norm_num
  · rw [isRampBounded_iff]
    constructor <;> intro i ξ t <;> fin_cases i <;> fin_cases t <;>
      simp [prevPeriod_def, sepParams, sepBaseSchedule, sepBaseP]
  · rw [isRealTimeFlowBounded_iff]
    intro e he ξ t
    simp only [sepParams, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [sepParams, sepBaseSchedule]
  · rw [isSpillShedBounded_iff]
    constructor
    · intro j ξ t; simp [sepParams, sepBaseSchedule]
    · intro n ξ t; fin_cases n <;> simp [sepParams, sepBaseSchedule]
  · rw [isFreqParamDefined_iff]
    have hk0 : ∀ ξ t, sepBaseSchedule.kGain 0 ξ t = 49 / 100 := fun ξ t ↦ by
      have ht0 : t = 0 := Fin.eq_zero t
      subst ht0
      have hk : sepBaseSchedule.kGain 0 ξ 0 =
          ((100 * (49 / 50 : ℝ)) / totalSysCap sepParams) * 1 * 1 := rfl
      rw [hk, hcap]; norm_num
    have hk1 : ∀ ξ t, sepBaseSchedule.kGain 1 ξ t = 0 := fun ξ t ↦ by
      have hval : sepBaseSchedule.kGain 1 ξ t =
          ((sepParams.unitCap 1 * sepParams.gainFactor 1) / totalSysCap sepParams) *
            0 * sepParams.avail 1 ξ t := rfl
      rw [hval]; ring
    refine ⟨fun _ _ _ ↦ rfl, fun ξ t ↦ ?_, fun ξ t ↦ ?_, fun ξ t ↦ ?_⟩
    · change (1 / 4 : ℝ) * (49 / 100) / (1 / 25) =
          ∑ i : Fin 2, (sepParams.hpFraction i * sepBaseSchedule.kGain i ξ t) /
            sepParams.droopConst i
      rw [Fin.sum_univ_two, hk0, hk1]; simp only [sepParams, sepHpF, sepDroopR]; norm_num
    · change (49 / 100 : ℝ) / (1 / 25) =
          ∑ i : Fin 2, sepBaseSchedule.kGain i ξ t / sepParams.droopConst i
      rw [Fin.sum_univ_two, hk0, hk1]; simp only [sepParams, sepDroopR]; norm_num
    · change 2 * (9 / 2 : ℝ) * (49 / 100) =
          ∑ i : Fin 2, 2 * sepParams.inertiaConst i * sepBaseSchedule.kGain i ξ t
      rw [Fin.sum_univ_two, hk0, hk1]; simp only [sepParams, sepInertiaH]; norm_num
  · rw [isVarDomainValid_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i t; fin_cases i <;> simp [sepBaseSchedule, sepBaseP]
    · intro j t; simp [sepBaseSchedule]
    · intro n t; simp [sepBaseSchedule]
    · intro i ξ t
      change 0 ≤ ((sepParams.unitCap i * sepParams.gainFactor i) / totalSysCap sepParams) *
        sepBaseU i t * sepParams.avail i ξ t
      rw [hcap]
      fin_cases i
      · simp [sepParams, sepGainK, sepBaseU]; norm_num
      · simp [sepParams, sepGainK, sepBaseU]
    · intro i ξ t; simp [sepBaseSchedule]
    · intro n ξ t; simp [sepBaseSchedule]
    · intro j ξ t; simp [sepBaseSchedule]
    · intro ξ t; simp [sepBaseSchedule]; norm_num
    · intro i
      refine ⟨?_, ?_, ?_⟩ <;> rw [PaperLib.UnitCommitment.isBinaryVec_iff] <;> intro t
      · fin_cases i
        · simp [sepBaseSchedule, sepBaseU]
        · simp [sepBaseSchedule, sepBaseU]
      · simp [sepBaseSchedule]
      · fin_cases i <;> simp [sepBaseSchedule]

/-- Strict economic cost separation witness: there exists a physical two-bus, two-unit
(Nuclear + CCGT) stochastic UC instance `P` with normalized weights and symmetric grid together
with a base-feasible schedule `S_base` whose expected cost `500` is strictly lower than the
expected cost `≥ 1000` of every frequency-constrained feasible schedule `S_fc`, because frequency
security forces committing the more expensive high-inertia unit at its technical minimum `20` MW. -/
theorem exists_baseUC_strictly_cheaper_than_stochUC :
    ∃ (P : StochUCParams (Fin 2) (Fin 2) (Fin 1) (Fin 1) 1)
      (S_base : StochUCSchedule (Fin 2) (Fin 2) (Fin 1) (Fin 1) 1),
      IsSymmetricGrid P ∧
      Optimization.IsProbWeights P.prob ∧
      IsBaseUCFeasible P S_base ∧
      ¬ IsStochUCFeasible P S_base ∧
      ∀ S_fc : StochUCSchedule (Fin 2) (Fin 2) (Fin 1) (Fin 1) 1,
        IsStochUCFeasible P S_fc → ucExpectedCost P S_base < ucExpectedCost P S_fc := by
  refine ⟨sepParams, sepBaseSchedule, ?_, ?_, sepBaseSchedule_isBaseFeasible, ?_, ?_⟩
  · rw [isSymmetricGrid_iff]
    refine ⟨fun n m ↦ ?_, fun _ _ ↦ rfl⟩
    fin_cases n <;> fin_cases m <;> decide
  · rw [Optimization.isProbWeights_def]
    exact ⟨fun _ ↦ by simp [sepParams], by simp [sepParams]⟩
  · intro hFeas
    rw [isStochUCFeasible_iff, isLinearFreqConstrained_iff] at hFeas
    have hm := (hFeas.2.2.1 0 0).2.2
    simp [sepParams, sepBaseSchedule] at hm
    norm_num at hm
  · intro S_fc hFc
    have hBaseCost : ucExpectedCost sepParams sepBaseSchedule = 500 := by
      rw [ucExpectedCost_def, dayAheadCost_def, Fin.sum_univ_one]
      simp [scenarioPeriodRecourseCost_def, sepParams, sepBaseSchedule, sepCostDA, sepBaseP]
      norm_num
    have hFeas' := hFc
    rw [isStochUCFeasible_iff, isBaseUCFeasible_iff, isLinearFreqConstrained_iff] at hFeas'
    rcases hFeas' with ⟨⟨_, _, _, _, _, _, hRes, _, _, _, hFreq, hDom⟩, _, hNad, _⟩
    have hu_bin :=
      (PaperLib.UnitCommitment.isBinaryVec_iff (S_fc.u 1)).mp (hDom.2.2.2.2.2.2.2.2 1).1 0
    have hu0_bin :=
      (PaperLib.UnitCommitment.isBinaryVec_iff (S_fc.u 0)).mp (hDom.2.2.2.2.2.2.2.2 0).1 0
    have hu1_eq : S_fc.u 1 0 = 1 := by
      have hm_le := (hNad 0 0).2.2
      have hm_eq := hFreq.2.2.2 0 0
      have hk0 := hFreq.1 0 0 0
      have hk1 := hFreq.1 1 0 0
      have hcap := sepParams_totalSysCap
      rw [Fin.sum_univ_two] at hm_eq
      rw [hm_eq, hk0, hk1, hcap] at hm_le
      rcases hu_bin with hu1_0 | hu1_1
      · rcases hu0_bin with hu0_0 | hu0_1 <;>
          simp only [sepParams, sepGainK, sepInertiaH, hu1_0] at hm_le
        · rw [hu0_0] at hm_le; norm_num at hm_le
        · rw [hu0_1] at hm_le; norm_num at hm_le
      · exact hu1_1
    have hp1_ge : 20 ≤ S_fc.p 1 0 := by
      have hpmin := hRes.2.1 1 0 0
      have hrdn := (hDom.2.2.2.2.1 1 0 0).2
      simp [sepParams, sepPMin, hu1_eq] at hpmin
      linarith
    have hp0_nonneg : 0 ≤ S_fc.p 0 0 := hDom.1 0 0
    have hy0_nonneg : 0 ≤ S_fc.y 0 0 := by
      rcases (PaperLib.UnitCommitment.isBinaryVec_iff (S_fc.y 0)).mp
        (hDom.2.2.2.2.2.2.2.2 0).2.1 0 with h | h <;> linarith
    have hy1_nonneg : 0 ≤ S_fc.y 1 0 := by
      rcases (PaperLib.UnitCommitment.isBinaryVec_iff (S_fc.y 1)).mp
        (hDom.2.2.2.2.2.2.2.2 1).2.1 0 with h | h <;> linarith
    have hz0_nonneg : 0 ≤ S_fc.z 0 0 := by
      rcases (PaperLib.UnitCommitment.isBinaryVec_iff (S_fc.z 0)).mp
        (hDom.2.2.2.2.2.2.2.2 0).2.2 0 with h | h <;> linarith
    have hz1_nonneg : 0 ≤ S_fc.z 1 0 := by
      rcases (PaperLib.UnitCommitment.isBinaryVec_iff (S_fc.z 1)).mp
        (hDom.2.2.2.2.2.2.2.2 1).2.2 0 with h | h <;> linarith
    have hrec_nonneg : 0 ≤ scenarioPeriodRecourseCost sepParams S_fc 0 0 := by
      rw [scenarioPeriodRecourseCost_def, Fin.sum_univ_two, Fin.sum_univ_two]
      have hru0 := (hDom.2.2.2.2.1 0 0 0).1
      have hru1 := (hDom.2.2.2.2.1 1 0 0).1
      have hls0 := hDom.2.2.2.2.2.1 0 0 0
      have hls1 := hDom.2.2.2.2.2.1 1 0 0
      simp only [sepParams]
      linarith
    have hfc_ge : 1000 ≤ ucExpectedCost sepParams S_fc := by
      rw [ucExpectedCost_def, dayAheadCost_def, Fin.sum_univ_one, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [sepParams, sepCostDA, zero_mul, zero_add]
      have hp : 1000 ≤ 10 * S_fc.p 0 0 + 50 * S_fc.p 1 0 +
          1 * scenarioPeriodRecourseCost sepParams S_fc 0 0 := by linarith
      exact hp
    linarith

end NonVacuityAndCostSeparation

end Papers.arxiv_1904_03030
