module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sogol Babaeinejadsarookolaee, Adam
   Birchfield, Richard D. Christie, Carleton Coffrin, Christopher DeMarco, Ruisheng Diao, Michael
   Ferris, Stéphane Fliscounakis, Scott Greene, Renke Huang, Cédric Josz, Roman Korab, Bernard
   Lesieutre, Jean Maeght, Terrence W. K. Mak, Daniel K. Molzahn, Thomas J. Overbye, Patrick
   Panciatici, Byungkwon Park, Jonathan Snodgrass, Ahmad Tbaileh, Pascal Van Hentenryck, Ray
   Zimmerman (Contributors to the IEEE PES PGLib-OPF Task Force), "The Power Grid Library for
   Benchmarking AC Optimal Power Flow Algorithms", arXiv:1908.02788v2 (2021-01-04; initially
   submitted 2019-08-07), https://arxiv.org/abs/1908.02788v2. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical models and properties translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1908_02788.Network

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Data-Driven Completion Models for PGLib-OPF Networks

Probabilistic and analytical parameter-completion models from Section 5 (`\label{sec:data_models}`)
of `arXiv:1908.02788` (`main.tex`), used to populate missing
generator capability bounds, marginal generation costs, branch thermal ratings, and voltage angle
difference limits in PGLib-OPF benchmark networks:

1. **Generator fuel categories (`GF-Stat`)**: the five fuel categories `FuelCategory` (`PEL`, `NG`,
   `COW`, `NUC`, `SYNC`) and synchronous-condenser identification `classifySyncOrFuel` mapping
   generators with zero active bounds `(0, 0)` to `.sync`.
2. **Active generation capability (`AG-Stat`, Table III)**: MLE exponential laws
   `ProbabilityTheory.expMeasure` for `PEL`, `NG`, `COW` and normal law
   `ProbabilityTheory.gaussianReal` for `NUC` (`nameplateCapacityMeasure`), strict tail positivity
   `nameplateCapacityMeasure_Ioi_ne_zero` on `{p | p0 < p}` for every dispatchable fuel category,
   and conditional rejection-sampling probability law `agStatCondMeasure` concentrated above `p0`.
3. **Reactive generation capability (`RG-AM50`)**: pessimistic `±50%` nameplate clipping operators
   `rgAM50Lower` and `rgAM50Upper`, interval-intersection characterization `Icc_rgAM50_eq_inter`,
   exactness on accurate bounds, and nonemptiness criteria.
4. **Generation cost model (`AC-Stat`, Table IV)**: fuel-indexed Gaussian marginal cost laws
   `genCostMeasure` (\$/MWh), probability-measure and expectation/variance identities, and strict
   ordering of expected marginal costs `SYNC < NUC < COW < NG < PEL`.
5. **Branch thermal limit models (`TL-Stat` Eq. `(4)` and `TL-UB` Eq. `(5)`)**: statistical
   estimator `tlStat` with positivity and line-length scale invariance `tlStat_scale_length`,
   phasor law-of-cosines limit `tlUBSq` / `tlUB` with unconditional nonnegativity, exactness and
   upper-bound validity on nominal zero-charging branches at upper bus voltages, explicit
   exceedance under off-nominal transformer tap ratios, and universal Pi-circuit upper bounds
   `exactBranchFlowUpperBound` and `exactBranchFlowToUpperBound`.
6. **Default voltage angle difference bounds (`±30° = ±π/6`)**: radian constant
   `defaultAngleBoundRad` with trigonometric evaluations and thermal-limit subsumption criteria on
   lossless non-phase-shifting branches.

## Main declarations

- `Papers.arxiv_1908_02788.FuelCategory`, `Papers.arxiv_1908_02788.classifySyncOrFuel`
- `Papers.arxiv_1908_02788.pelRate`, `Papers.arxiv_1908_02788.ngRate`,
  `Papers.arxiv_1908_02788.cowRate`, `Papers.arxiv_1908_02788.nucMean`,
  `Papers.arxiv_1908_02788.nucStd`
- `Papers.arxiv_1908_02788.nameplateCapacityMeasure`,
  `Papers.arxiv_1908_02788.nameplateCapacityMeasure_Ioi_ne_zero`,
  `Papers.arxiv_1908_02788.agStatCondMeasure`,
  `Papers.arxiv_1908_02788.isProbabilityMeasure_agStatCondMeasure`,
  `Papers.arxiv_1908_02788.ae_gt_agStatCondMeasure`
- `Papers.arxiv_1908_02788.rgAM50Lower`, `Papers.arxiv_1908_02788.rgAM50Upper`,
  `Papers.arxiv_1908_02788.Icc_rgAM50_eq_inter`
- `Papers.arxiv_1908_02788.genCostMean`, `Papers.arxiv_1908_02788.genCostStd`,
  `Papers.arxiv_1908_02788.genCostMeasure`, `Papers.arxiv_1908_02788.genCostMean_strict_order`
- `Papers.arxiv_1908_02788.tlStat`, `Papers.arxiv_1908_02788.tlStat_pos`,
  `Papers.arxiv_1908_02788.tlStat_scale_length`
- `Papers.arxiv_1908_02788.Network.angleDiffMax`, `Papers.arxiv_1908_02788.Network.tlUBSq`,
  `Papers.arxiv_1908_02788.Network.tlUB`, `Papers.arxiv_1908_02788.Network.tlUBSq_nonneg`,
  `Papers.arxiv_1908_02788.Network.exactBranchFlowUpperBound`,
  `Papers.arxiv_1908_02788.Network.exactBranchFlowToUpperBound`
- `Papers.arxiv_1908_02788.defaultAngleBoundRad`,
  `Papers.arxiv_1908_02788.Network.abs_arg_le_defaultAngleBoundRad_of_thermal`

## Source correspondence

- Section 5.1.1 (`\label{sec:data_models}`, lines 645--661, `GF-Stat`): `FuelCategory`,
  `classifySyncOrFuel`, `Network.classifyGeneratorFuel`.
- Section 5.1.2 & Table III (`\label{tbl:gen:cap:model}`, lines 669--712, `AG-Stat`):
  `pelRate`, `ngRate`, `cowRate`, `nucMean`, `nucStd`, `nameplateCapacityMeasure`,
  `nameplateCapacityMeasure_Ioi_ne_zero`, `agStatCondMeasure`,
  `isProbabilityMeasure_agStatCondMeasure`, `ae_gt_agStatCondMeasure`.
- Section 5.1.2 (line 727, `RG-AM50`): `rgAM50Lower`, `rgAM50Upper`, `Icc_rgAM50_eq_inter`,
  `rgAM50_tightens_bounds`, `rgAM50Lower_eq_self`, `rgAM50Upper_eq_self`,
  `rgAM50Lower_le_rgAM50Upper`.
- Section 5.1.3 & Table IV (`\label{tbl:gen:cost:model}`, lines 730--756, `AC-Stat`):
  `genCostMean`, `genCostStd`, `genCostMeasure`, `isProbabilityMeasure_genCostMeasure`,
  `integral_id_genCostMeasure`, `genCostMean_strict_order`.
- Section 5.2.1, Eq. `(4)` (lines 762--772, `TL-Stat`): `tlStat`, `Network.tlStatBranch`,
  `tlStat_pos`, `tlStat_scale_length`.
- Section 5.2.2, Eq. `(5)` (`\label{eq:thermal:limit}`, lines 773--782, `TL-UB`):
  `Network.angleDiffMax`, `Network.tlUBSq`, `Network.tlUB`, `Network.tlUBSq_nonneg`,
  `Network.tlUB_eq_norm_of_nominal_upper_voltages`,
  `Network.norm_le_tlUB_of_nominal_upper_voltages`,
  `Network.tlUB_lt_norm_of_offNominalTap`, `Network.exactBranchFlowUpperBound`,
  `Network.norm_le_exactBranchFlowUpperBound`.
- Section 5.3 (lines 792--795): `defaultAngleBoundRad`, `cos_defaultAngleBoundRad`,
  `sin_defaultAngleBoundRad`, `tan_defaultAngleBoundRad`,
  `Network.abs_arg_le_defaultAngleBoundRad_of_thermal`.
-/

@[expose] public section

namespace Papers.arxiv_1908_02788

/-! ### Section 5.1.1: Generator Fuel Category Model (`GF-Stat`) -/

/-- Generator fuel categories in the `GF-Stat` classification model: the four primary dispatchable
fuel types (`PEL`, `NG`, `COW`, `NUC`) together with synchronous condensers (`SYNC`) having zero
active generation capability. -/
inductive FuelCategory : Type
  /-- Petroleum (`PEL`, Distillate Fuel Oil). -/
  | pel
  /-- Natural Gas (`NG`). -/
  | ng
  /-- Coal (`COW`). -/
  | cow
  /-- Nuclear Fuel (`NUC`). -/
  | nuc
  /-- Synchronous Condenser (`SYNC`), modeled with zero active generation bounds. -/
  | sync
  deriving DecidableEq, Repr

/-- Finite enumeration instance for the five `GF-Stat` fuel categories. -/
instance instFintypeFuelCategory : Fintype FuelCategory where
  elems := {.pel, .ng, .cow, .nuc, .sync}
  complete f := by cases f <;> simp

/-- Synchronous-condenser override rule of `GF-Stat`: assigns `.sync` when both lower and upper
active generation bounds vanish (`pMin = 0 ∧ pMax = 0`), and retains `fallback` otherwise. -/
noncomputable def classifySyncOrFuel (pMin pMax : ℝ) (fallback : FuelCategory) : FuelCategory :=
  let _ := Classical.propDecidable
  if pMin = 0 ∧ pMax = 0 then .sync else fallback

lemma classifySyncOrFuel_def (pMin pMax : ℝ) (fallback : FuelCategory) :
    classifySyncOrFuel pMin pMax fallback =
      have := Classical.propDecidable (pMin = 0 ∧ pMax = 0)
      if pMin = 0 ∧ pMax = 0 then .sync else fallback :=
  rfl

@[simp, grind =]
theorem classifySyncOrFuel_zero_zero (fallback : FuelCategory) :
    classifySyncOrFuel 0 0 fallback = .sync := by
  classical
  simp [classifySyncOrFuel_def]

/-- Any generator whose active capability bounds are not both zero preserves its `fallback` fuel
category under `classifySyncOrFuel`. -/
theorem classifySyncOrFuel_eq_fallback_of_not_both_zero {pMin pMax : ℝ}
    (h : ¬ (pMin = 0 ∧ pMax = 0)) (fallback : FuelCategory) :
    classifySyncOrFuel pMin pMax fallback = fallback := by
  classical
  rw [classifySyncOrFuel_def, ite_eq_right h]

@[simp, grind =]
theorem classifySyncOrFuel_of_pMin_ne_zero {pMin pMax : ℝ} (h : pMin ≠ 0)
    (fallback : FuelCategory) :
    classifySyncOrFuel pMin pMax fallback = fallback :=
  classifySyncOrFuel_eq_fallback_of_not_both_zero (fun h0 ↦ h h0.1) fallback

@[simp, grind =]
theorem classifySyncOrFuel_of_pMax_ne_zero {pMin pMax : ℝ} (h : pMax ≠ 0)
    (fallback : FuelCategory) :
    classifySyncOrFuel pMin pMax fallback = fallback :=
  classifySyncOrFuel_eq_fallback_of_not_both_zero (fun h0 ↦ h h0.2) fallback

namespace Network

/-- Applies the `GF-Stat` synchronous-condenser rule to generator `k` of network `G` using its
active power bounds `pGenMin k` and `pGenMax k`. -/
noncomputable def classifyGeneratorFuel {Bus Gen Branch : Type*} (G : Network Bus Gen Branch)
    (k : Gen) (fallback : FuelCategory) : FuelCategory :=
  classifySyncOrFuel (G.pGenMin k) (G.pGenMax k) fallback

lemma classifyGeneratorFuel_def {Bus Gen Branch : Type*} (G : Network Bus Gen Branch) (k : Gen)
    (fallback : FuelCategory) :
    G.classifyGeneratorFuel k fallback = classifySyncOrFuel (G.pGenMin k) (G.pGenMax k) fallback :=
  rfl

@[simp, grind =] lemma classifyGeneratorFuel_apply {Bus Gen Branch : Type*}
    (G : Network Bus Gen Branch) (k : Gen) (fallback : FuelCategory) :
    G.classifyGeneratorFuel k fallback =
      classifySyncOrFuel ((G.sGenMin k).re) ((G.sGenMax k).re) fallback := rfl

end Network

/-! ### Section 5.1.2: Active Generation Capability Model (`AG-Stat`, Table III) -/

/-- Maximum-likelihood exponential rate parameter `λ̂ = 0.023254` MW⁻¹ for petroleum (`PEL`)
nameplate capacity in Table III. -/
noncomputable def pelRate : ℝ := 23254 / 1000000

/-- Maximum-likelihood exponential rate parameter `λ̂ = 0.009188` MW⁻¹ for natural gas (`NG`)
nameplate capacity in Table III. -/
noncomputable def ngRate : ℝ := 9188 / 1000000

/-- Maximum-likelihood exponential rate parameter `λ̂ = 0.003201` MW⁻¹ for coal (`COW`) nameplate
capacity in Table III. -/
noncomputable def cowRate : ℝ := 3201 / 1000000

/-- Maximum-likelihood Gaussian mean parameter `μ̂ = 1044.56` MW for nuclear (`NUC`) nameplate
capacity in Table III. -/
noncomputable def nucMean : ℝ := 104456 / 100

/-- Maximum-likelihood Gaussian standard deviation parameter `σ̂ = 219.27` MW for nuclear (`NUC`)
nameplate capacity in Table III. -/
noncomputable def nucStd : ℝ := 21927 / 100

lemma pelRate_def : pelRate = 23254 / 1000000 := rfl
lemma ngRate_def : ngRate = 9188 / 1000000 := rfl
lemma cowRate_def : cowRate = 3201 / 1000000 := rfl
lemma nucMean_def : nucMean = 104456 / 100 := rfl
lemma nucStd_def : nucStd = 21927 / 100 := rfl

/-- Positivity of the petroleum exponential rate `pelRate`. -/
theorem pelRate_pos : 0 < pelRate := by norm_num [pelRate_def]

/-- Positivity of the natural gas exponential rate `ngRate`. -/
theorem ngRate_pos : 0 < ngRate := by norm_num [ngRate_def]

/-- Positivity of the coal exponential rate `cowRate`. -/
theorem cowRate_pos : 0 < cowRate := by norm_num [cowRate_def]

/-- Positivity of the nuclear mean nameplate capacity `nucMean`. -/
theorem nucMean_pos : 0 < nucMean := by norm_num [nucMean_def]

/-- Positivity of the nuclear standard deviation `nucStd`. -/
theorem nucStd_pos : 0 < nucStd := by norm_num [nucStd_def]

/-- Strict ordering `cowRate < ngRate < pelRate` of the Table III exponential rate parameters,
corresponding to expected nameplate capacities increasing from petroleum to natural gas to coal. -/
theorem cowRate_lt_ngRate_lt_pelRate : cowRate < ngRate ∧ ngRate < pelRate := by
  norm_num [cowRate_def, ngRate_def, pelRate_def]

/-- Unconditional nameplate capacity probability distribution (in MW) associated to each fuel
category in `AG-Stat` (Table III): exponential laws for `PEL`, `NG`, `COW`, Gaussian law
`N(1044.56, 219.27²)` for `NUC`, and Dirac point mass at `0` for `SYNC`. -/
noncomputable def nameplateCapacityMeasure : FuelCategory → MeasureTheory.Measure ℝ
  | .pel => ProbabilityTheory.expMeasure pelRate
  | .ng => ProbabilityTheory.expMeasure ngRate
  | .cow => ProbabilityTheory.expMeasure cowRate
  | .nuc => ProbabilityTheory.gaussianReal nucMean ⟨nucStd ^ 2, sq_nonneg nucStd⟩
  | .sync => MeasureTheory.Measure.dirac 0

lemma nameplateCapacityMeasure_def (f : FuelCategory) :
    nameplateCapacityMeasure f =
      match f with
      | .pel => ProbabilityTheory.expMeasure pelRate
      | .ng => ProbabilityTheory.expMeasure ngRate
      | .cow => ProbabilityTheory.expMeasure cowRate
      | .nuc => ProbabilityTheory.gaussianReal nucMean ⟨nucStd ^ 2, sq_nonneg nucStd⟩
      | .sync => MeasureTheory.Measure.dirac 0 :=
  rfl

@[simp, grind =] lemma nameplateCapacityMeasure_pel :
    nameplateCapacityMeasure .pel = ProbabilityTheory.expMeasure pelRate := rfl
@[simp, grind =] lemma nameplateCapacityMeasure_ng :
    nameplateCapacityMeasure .ng = ProbabilityTheory.expMeasure ngRate := rfl
@[simp, grind =] lemma nameplateCapacityMeasure_cow :
    nameplateCapacityMeasure .cow = ProbabilityTheory.expMeasure cowRate := rfl
@[simp, grind =] lemma nameplateCapacityMeasure_nuc :
    nameplateCapacityMeasure .nuc =
      ProbabilityTheory.gaussianReal nucMean ⟨nucStd ^ 2, sq_nonneg nucStd⟩ := rfl
@[simp, grind =] lemma nameplateCapacityMeasure_sync :
    nameplateCapacityMeasure .sync = MeasureTheory.Measure.dirac 0 := rfl

/-- Every fuel category's nameplate capacity model in `AG-Stat` is a valid probability measure on
`ℝ`. -/
theorem isProbabilityMeasure_nameplateCapacityMeasure (f : FuelCategory) :
    MeasureTheory.IsProbabilityMeasure (nameplateCapacityMeasure f) := by
  cases f with
  | pel => exact ProbabilityTheory.isProbabilityMeasure_expMeasure pelRate_pos
  | ng => exact ProbabilityTheory.isProbabilityMeasure_expMeasure ngRate_pos
  | cow => exact ProbabilityTheory.isProbabilityMeasure_expMeasure cowRate_pos
  | nuc => exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  | sync => exact MeasureTheory.Measure.dirac.isProbabilityMeasure

/-- Probability-measure instance for `nameplateCapacityMeasure`. -/
instance instIsProbabilityMeasureNameplateCapacityMeasure (f : FuelCategory) :
    MeasureTheory.IsProbabilityMeasure (nameplateCapacityMeasure f) :=
  isProbabilityMeasure_nameplateCapacityMeasure f

private lemma expMeasure_Ioi_ne_zero {r : ℝ} (hr : 0 < r) (p0 : ℝ) :
    ProbabilityTheory.expMeasure r (Set.Ioi p0) ≠ 0 := by
  rw [TauCeti.Probability.measure_Ioi_expMeasure hr p0]
  have hpos : 0 < (if 0 ≤ p0 then Real.exp (-(r * p0)) else 1) := by
    split_ifs
    · exact Real.exp_pos _
    · exact one_pos
  exact (ENNReal.ofReal_pos.mpr hpos).ne'

/-- For every dispatchable fuel category `f ≠ .sync` and every threshold `p0 : ℝ`, the `AG-Stat`
rejection-sampling acceptance event `Set.Ioi p0 = {p | p0 < p}` has strictly positive probability
under `nameplateCapacityMeasure f`. -/
theorem nameplateCapacityMeasure_Ioi_ne_zero {f : FuelCategory} (hf : f ≠ .sync) (p0 : ℝ) :
    nameplateCapacityMeasure f (Set.Ioi p0) ≠ 0 := by
  cases f with
  | pel => exact expMeasure_Ioi_ne_zero pelRate_pos p0
  | ng => exact expMeasure_Ioi_ne_zero ngRate_pos p0
  | cow => exact expMeasure_Ioi_ne_zero cowRate_pos p0
  | nuc =>
    rw [nameplateCapacityMeasure_nuc]
    have hv : (⟨nucStd ^ 2, sq_nonneg nucStd⟩ : NNReal) ≠ 0 := by
      intro h
      have hsq : nucStd ^ 2 = 0 := congrArg NNReal.toReal h
      exact (pow_ne_zero 2 nucStd_pos.ne') hsq
    have hreal :
        0 < (ProbabilityTheory.gaussianReal nucMean ⟨nucStd ^ 2, sq_nonneg nucStd⟩).real
          (Set.Ioi p0) := by
      rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf nucMean hv p0]
      exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
    intro hzero
    simp [MeasureTheory.measureReal_def, hzero] at hreal
  | sync => exact False.elim (hf rfl)

/-- Conditional nameplate capacity law of `AG-Stat`: the distribution of a sampled capacity
`p^{gu}` from `nameplateCapacityMeasure f` conditioned on exceeding the present output or lower
threshold `p0` (`p^{gu} ∈ Set.Ioi p0`). -/
noncomputable def agStatCondMeasure (f : FuelCategory) (p0 : ℝ) : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.cond (nameplateCapacityMeasure f) (Set.Ioi p0)

lemma agStatCondMeasure_def (f : FuelCategory) (p0 : ℝ) :
    agStatCondMeasure f p0 = ProbabilityTheory.cond (nameplateCapacityMeasure f) (Set.Ioi p0) :=
  rfl

/-- For every dispatchable fuel category `f ≠ .sync` and any present output `p0 : ℝ`, the
rejection-sampled `AG-Stat` law `agStatCondMeasure f p0` is a genuine probability measure. -/
theorem isProbabilityMeasure_agStatCondMeasure {f : FuelCategory} (hf : f ≠ .sync) (p0 : ℝ) :
    MeasureTheory.IsProbabilityMeasure (agStatCondMeasure f p0) :=
  ProbabilityTheory.cond_isProbabilityMeasure (nameplateCapacityMeasure_Ioi_ne_zero hf p0)

/-- Under `agStatCondMeasure f p0`, sampled nameplate capacities strictly exceed `p0` almost
everywhere. -/
theorem ae_gt_agStatCondMeasure (f : FuelCategory) (p0 : ℝ) :
    ∀ᵐ p ∂agStatCondMeasure f p0, p0 < p :=
  ProbabilityTheory.ae_cond_mem measurableSet_Ioi

/-! ### Section 5.1.2: Reactive Generation Capability Model (`RG-AM50`) -/

/-- Lower reactive generation bound under `RG-AM50`: retains `qMin` unless it falls below `-50%` of
nameplate capacity `pNameplate`, clipping it to `-(pNameplate / 2)`. -/
noncomputable def rgAM50Lower (qMin pNameplate : ℝ) : ℝ := max qMin (-(pNameplate / 2))

/-- Upper reactive generation bound under `RG-AM50`: retains `qMax` unless it exceeds `+50%` of
nameplate capacity `pNameplate`, clipping it to `pNameplate / 2`. -/
noncomputable def rgAM50Upper (qMax pNameplate : ℝ) : ℝ := min qMax (pNameplate / 2)

lemma rgAM50Lower_def (qMin pNameplate : ℝ) :
    rgAM50Lower qMin pNameplate = max qMin (-(pNameplate / 2)) := rfl
lemma rgAM50Upper_def (qMax pNameplate : ℝ) :
    rgAM50Upper qMax pNameplate = min qMax (pNameplate / 2) := rfl

@[simp, grind =] lemma rgAM50Lower_apply (qMin pNameplate : ℝ) :
    rgAM50Lower qMin pNameplate = max qMin (-(pNameplate / 2)) := rfl
@[simp, grind =] lemma rgAM50Upper_apply (qMax pNameplate : ℝ) :
    rgAM50Upper qMax pNameplate = min qMax (pNameplate / 2) := rfl

/-- The `RG-AM50` reactive capability interval is the exact intersection of the original reactive
interval `[qMin, qMax]` with the `±50%` nameplate band `[-(pNameplate / 2), pNameplate / 2]`. -/
theorem Icc_rgAM50_eq_inter (qMin qMax pNameplate : ℝ) :
    Set.Icc (rgAM50Lower qMin pNameplate) (rgAM50Upper qMax pNameplate) =
      Set.Icc qMin qMax ∩ Set.Icc (-(pNameplate / 2)) (pNameplate / 2) :=
  Set.Icc_inter_Icc.symm

/-- Membership in the `RG-AM50` reactive interval holds iff `q` satisfies both the given bounds
`qMin ≤ q ≤ qMax` and the `±50%` nameplate bound `|q| ≤ pNameplate / 2`. -/
theorem mem_Icc_rgAM50_iff (qMin qMax pNameplate q : ℝ) :
    q ∈ Set.Icc (rgAM50Lower qMin pNameplate) (rgAM50Upper qMax pNameplate) ↔
      (qMin ≤ q ∧ q ≤ qMax) ∧ |q| ≤ pNameplate / 2 := by
  rw [Icc_rgAM50_eq_inter, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Icc, abs_le]

/-- Pessimistic tightening property of `RG-AM50`: any reactive output `q` feasible for the
`RG-AM50` bounds satisfies both the original bounds `[qMin, qMax]` and `|q| ≤ pNameplate / 2`. -/
theorem rgAM50_tightens_bounds {qMin qMax pNameplate q : ℝ}
    (hLow : rgAM50Lower qMin pNameplate ≤ q) (hHigh : q ≤ rgAM50Upper qMax pNameplate) :
    (qMin ≤ q ∧ q ≤ qMax) ∧ |q| ≤ pNameplate / 2 :=
  (mem_Icc_rgAM50_iff qMin qMax pNameplate q).mp ⟨hLow, hHigh⟩

/-- `RG-AM50` preserves an accurate lower reactive bound satisfying `-(pNameplate / 2) ≤ qMin`. -/
theorem rgAM50Lower_eq_self {qMin pNameplate : ℝ} (h : -(pNameplate / 2) ≤ qMin) :
    rgAM50Lower qMin pNameplate = qMin :=
  max_eq_left h

/-- `RG-AM50` preserves an accurate upper reactive bound satisfying `qMax ≤ pNameplate / 2`. -/
theorem rgAM50Upper_eq_self {qMax pNameplate : ℝ} (h : qMax ≤ pNameplate / 2) :
    rgAM50Upper qMax pNameplate = qMax :=
  min_eq_left h

/-- Nonemptiness (`rgAM50Lower ≤ rgAM50Upper`) of the `RG-AM50` reactive interval whenever
`0 ≤ pNameplate`, `qMin ≤ qMax`, and `[qMin, qMax]` intersects `[-(pNameplate/2), pNameplate/2]`. -/
theorem rgAM50Lower_le_rgAM50Upper {qMin qMax pNameplate : ℝ} (hp : 0 ≤ pNameplate)
    (hq : qMin ≤ qMax) (hLow : qMin ≤ pNameplate / 2) (hHigh : -(pNameplate / 2) ≤ qMax) :
    rgAM50Lower qMin pNameplate ≤ rgAM50Upper qMax pNameplate :=
  max_le (le_min hq hLow) (le_min hHigh (by linarith))

/-! ### Section 5.1.3: Generation Cost Model (`AC-Stat`, Table IV) -/

/-- Gaussian mean parameter `μ̂` (\$/MWh) of marginal generation cost by fuel category in Table IV
(`AC-Stat`), with `0` for synchronous condensers. -/
noncomputable def genCostMean : FuelCategory → ℝ
  | .pel => 1113398 / 10000
  | .ng => 342731 / 10000
  | .cow => 247919 / 10000
  | .nuc => 72504 / 10000
  | .sync => 0

/-- Gaussian standard deviation parameter `σ̂` (\$/MWh) of marginal generation cost by fuel category
in Table IV (`AC-Stat`), with `0` for synchronous condensers. -/
noncomputable def genCostStd : FuelCategory → ℝ
  | .pel => 96736 / 10000
  | .ng => 109810 / 10000
  | .cow => 80866 / 10000
  | .nuc => 7534 / 10000
  | .sync => 0

lemma genCostMean_def : genCostMean = fun
    | .pel => 1113398 / 10000 | .ng => 342731 / 10000 | .cow => 247919 / 10000
    | .nuc => 72504 / 10000 | .sync => 0 := rfl

lemma genCostStd_def : genCostStd = fun
    | .pel => 96736 / 10000 | .ng => 109810 / 10000 | .cow => 80866 / 10000
    | .nuc => 7534 / 10000 | .sync => 0 := rfl

@[simp, grind =] lemma genCostMean_pel : genCostMean .pel = 1113398 / 10000 := rfl
@[simp, grind =] lemma genCostMean_ng : genCostMean .ng = 342731 / 10000 := rfl
@[simp, grind =] lemma genCostMean_cow : genCostMean .cow = 247919 / 10000 := rfl
@[simp, grind =] lemma genCostMean_nuc : genCostMean .nuc = 72504 / 10000 := rfl
@[simp, grind =] lemma genCostMean_sync : genCostMean .sync = 0 := rfl

@[simp, grind =] lemma genCostStd_pel : genCostStd .pel = 96736 / 10000 := rfl
@[simp, grind =] lemma genCostStd_ng : genCostStd .ng = 109810 / 10000 := rfl
@[simp, grind =] lemma genCostStd_cow : genCostStd .cow = 80866 / 10000 := rfl
@[simp, grind =] lemma genCostStd_nuc : genCostStd .nuc = 7534 / 10000 := rfl
@[simp, grind =] lemma genCostStd_sync : genCostStd .sync = 0 := rfl

/-- Every fuel category has nonnegative mean marginal cost under `AC-Stat`. -/
theorem genCostMean_nonneg (f : FuelCategory) : 0 ≤ genCostMean f := by cases f <;> norm_num

/-- Every fuel category has nonnegative marginal cost standard deviation under `AC-Stat`. -/
theorem genCostStd_nonneg (f : FuelCategory) : 0 ≤ genCostStd f := by cases f <;> norm_num

/-- Every dispatchable fuel category `f ≠ .sync` has strictly positive marginal cost standard
deviation in Table IV. -/
theorem genCostStd_pos {f : FuelCategory} (hf : f ≠ .sync) : 0 < genCostStd f := by
  cases f with | sync => exact False.elim (hf rfl) | _ => norm_num

/-- Strict ordering `SYNC < NUC < COW < NG < PEL` of expected marginal generation costs (\$/MWh) in
Table IV (`AC-Stat`). -/
theorem genCostMean_strict_order :
    genCostMean .sync < genCostMean .nuc ∧ genCostMean .nuc < genCostMean .cow ∧
      genCostMean .cow < genCostMean .ng ∧ genCostMean .ng < genCostMean .pel := by norm_num

/-- Normal probability law `N(genCostMean f, genCostStd f ^ 2)` on `ℝ` (\$/MWh) for linear marginal
generation cost `c_{1k}` in `AC-Stat` (Table IV). -/
noncomputable def genCostMeasure (f : FuelCategory) : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gaussianReal (genCostMean f) ⟨genCostStd f ^ 2, sq_nonneg (genCostStd f)⟩

lemma genCostMeasure_def (f : FuelCategory) :
    genCostMeasure f =
      ProbabilityTheory.gaussianReal (genCostMean f) ⟨genCostStd f ^ 2, sq_nonneg (genCostStd f)⟩ :=
  rfl

@[simp, grind =] theorem genCostMeasure_sync :
    genCostMeasure .sync = MeasureTheory.Measure.dirac 0 := by
  rw [genCostMeasure_def, genCostMean_sync]
  exact (congrArg (ProbabilityTheory.gaussianReal 0)
    (by ext; change genCostStd .sync ^ 2 = 0; norm_num [genCostStd_sync])).trans
    (ProbabilityTheory.gaussianReal_zero_var 0)

/-- `genCostMeasure f` is a probability measure on `ℝ` for every fuel category `f`. -/
theorem isProbabilityMeasure_genCostMeasure (f : FuelCategory) :
    MeasureTheory.IsProbabilityMeasure (genCostMeasure f) :=
  ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _

/-- Probability-measure instance for `genCostMeasure`. -/
instance instIsProbabilityMeasureGenCostMeasure (f : FuelCategory) :
    MeasureTheory.IsProbabilityMeasure (genCostMeasure f) :=
  isProbabilityMeasure_genCostMeasure f

/-- Expected linear marginal cost under `genCostMeasure f` equals `genCostMean f`. -/
@[simp, grind =] theorem integral_id_genCostMeasure (f : FuelCategory) :
    (∫ c, c ∂genCostMeasure f) = genCostMean f :=
  ProbabilityTheory.integral_id_gaussianReal

/-! ### Section 5.2.1: Statistical Thermal Limit Model (`TL-Stat`, Eq. `(4)`) -/

/-- Statistical branch thermal limit estimator `TL-Stat` from Eq. `(4)`:
`s^u = v̇ * exp(-5.0886) * (x / r)^0.4772`. -/
noncomputable def tlStat (vNom r x : ℝ) : ℝ :=
  vNom * Real.exp (-50886 / 10000) * (x / r) ^ (4772 / 10000 : ℝ)

lemma tlStat_def (vNom r x : ℝ) :
    tlStat vNom r x = vNom * Real.exp (-50886 / 10000) * (x / r) ^ (4772 / 10000 : ℝ) := rfl

@[simp, grind =] lemma tlStat_apply (vNom r x : ℝ) :
    tlStat vNom r x = vNom * Real.exp (-50886 / 10000) * (x / r) ^ (4772 / 10000 : ℝ) := rfl

/-- Nonnegativity of `tlStat` for nonnegative nominal voltage `vNom`, strictly positive
resistance `r`, and nonnegative reactance `x`. -/
theorem tlStat_nonneg {vNom r x : ℝ} (hv : 0 ≤ vNom) (hr : 0 < r) (hx : 0 ≤ x) :
    0 ≤ tlStat vNom r x := by
  rw [tlStat_def]
  have hdiv : 0 ≤ x / r := div_nonneg hx hr.le
  positivity

/-- Strict positivity of `tlStat` when nominal voltage `vNom`, series resistance `r`, and series
reactance `x` are strictly positive. -/
theorem tlStat_pos {vNom r x : ℝ} (hv : 0 < vNom) (hr : 0 < r) (hx : 0 < x) :
    0 < tlStat vNom r x := by
  rw [tlStat_def]
  have hdiv : 0 < x / r := div_pos hx hr
  positivity

/-- Line-length scale invariance of `TL-Stat` (Section 5.2.1): for nonzero resistance `r ≠ 0`,
scaling both resistance `r` and reactance `x` by any nonzero length factor `α ≠ 0` leaves
`tlStat vNom (α * r) (α * x)` unchanged. -/
theorem tlStat_scale_length {vNom r x α : ℝ} (hr : r ≠ 0) (hα : α ≠ 0) :
    tlStat vNom (α * r) (α * x) = tlStat vNom r x := by
  have hr_eq : (α * x) / (α * r) = x / r := by
    field_simp [hr, hα]
  rw [tlStat_def, tlStat_def, hr_eq]

namespace Network

/-- Specialization of `tlStat` to branch `l` of network `G` using the nominal base voltage at its
`fromBus`. -/
noncomputable def tlStatBranch {Bus Gen Branch : Type*} (G : Network Bus Gen Branch)
    (l : Branch) : ℝ := tlStat (G.vNom (G.fromBus l)) (G.r l) (G.x l)

lemma tlStatBranch_def {Bus Gen Branch : Type*} (G : Network Bus Gen Branch) (l : Branch) :
    G.tlStatBranch l = tlStat (G.vNom (G.fromBus l)) (G.r l) (G.x l) := rfl

@[simp, grind =] lemma tlStatBranch_apply {Bus Gen Branch : Type*} (G : Network Bus Gen Branch)
    (l : Branch) : G.tlStatBranch l = tlStat (G.vNom (G.fromBus l)) (G.r l) (G.x l) := rfl

end Network

/-! ### Section 5.2.2: Thermal Limit Upper Bound (`TL-UB`, Eq. `(5)`) -/

/-- Complex phasor law of cosines for series apparent power flow: for any series admittance `Y : ℂ`
and endpoint phasors `vi vj : ℂ`, the squared norm of `star Y * (‖vi‖² - vi * star vj)` equals
`‖vi‖² * ‖Y‖² * (‖vi‖² + ‖vj‖² - 2 * ‖vi‖ * ‖vj‖ * cos(arg(vi * star vj)))`. -/
theorem norm_sq_seriesApparentFlow_eq (Y vi vj : ℂ) :
    ‖star Y * ((‖vi‖ : ℂ) ^ 2 - vi * star vj)‖ ^ 2 =
      ‖vi‖ ^ 2 * ‖Y‖ ^ 2 *
        (‖vi‖ ^ 2 + ‖vj‖ ^ 2 - 2 * ‖vi‖ * ‖vj‖ * Real.cos (vi * star vj).arg) := by
  have hvi : (‖vi‖ : ℂ) ^ 2 = vi * star vi := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
  have hsub : (‖vi‖ : ℂ) ^ 2 - vi * star vj = vi * star (vi - vj) := by
    rw [hvi, star_sub, mul_sub]
  have hnorm_diff : ‖vi - vj‖ ^ 2 = ‖vi‖ ^ 2 + ‖vj‖ ^ 2 - 2 * (vi * star vj).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hre : (vi * star vj).re = ‖vi‖ * ‖vj‖ * Real.cos (vi * star vj).arg := by
    rw [← Complex.norm_mul_cos_arg, norm_mul, norm_star]
  rw [hsub, norm_mul, norm_mul, norm_star, norm_star]
  calc
    (‖Y‖ * (‖vi‖ * ‖vi - vj‖)) ^ 2 = ‖vi‖ ^ 2 * ‖Y‖ ^ 2 * ‖vi - vj‖ ^ 2 := by ring
    _ = ‖vi‖ ^ 2 * ‖Y‖ ^ 2 *
          (‖vi‖ ^ 2 + ‖vj‖ ^ 2 - 2 * ‖vi‖ * ‖vj‖ * Real.cos (vi * star vj).arg) := by
      rw [hnorm_diff, hre]
      ring

namespace Network

section ThermalLimitUpperBound

variable {Bus Gen Branch : Type*} (G : Network Bus Gen Branch)

/-- Maximum absolute voltage angle difference bound `θ^{\Delta m}_l = max(|θ^{\Delta l}_l|,
|θ^{\Delta u}_l|)` of branch `l` in Section 5.2.2. -/
def angleDiffMax (l : Branch) : ℝ :=
  max |G.angleMin l| |G.angleMax l|

/-- Squared `TL-UB` thermal limit formula from Eq. `(5)` (`\label{eq:thermal:limit}`):
`(v^u_i)² * ‖Y_l‖² * ((v^u_i)² + (v^u_j)² - 2 * v^u_i * v^u_j * cos(θ^{\Delta m}_l))`. -/
noncomputable def tlUBSq (l : Branch) : ℝ :=
  G.vMax (G.fromBus l) ^ 2 * ‖G.branchAdmittance l‖ ^ 2 *
    (G.vMax (G.fromBus l) ^ 2 + G.vMax (G.toBus l) ^ 2 -
      2 * G.vMax (G.fromBus l) * G.vMax (G.toBus l) * Real.cos (G.angleDiffMax l))

/-- Branch thermal limit `s^u_l` defined as the nonnegative square root of `tlUBSq` in Eq. `(5)`
(`TL-UB`). -/
noncomputable def tlUB (l : Branch) : ℝ :=
  Real.sqrt (G.tlUBSq l)

lemma angleDiffMax_def (l : Branch) : G.angleDiffMax l = max |G.angleMin l| |G.angleMax l| := rfl
lemma tlUB_def (l : Branch) : G.tlUB l = Real.sqrt (G.tlUBSq l) := rfl

lemma tlUBSq_def (l : Branch) :
    G.tlUBSq l =
      G.vMax (G.fromBus l) ^ 2 * ‖G.branchAdmittance l‖ ^ 2 *
        (G.vMax (G.fromBus l) ^ 2 + G.vMax (G.toBus l) ^ 2 -
          2 * G.vMax (G.fromBus l) * G.vMax (G.toBus l) * Real.cos (G.angleDiffMax l)) := rfl

@[simp, grind =] lemma angleDiffMax_apply (l : Branch) :
    G.angleDiffMax l = max |G.angleMin l| |G.angleMax l| := rfl
@[simp, grind =] lemma tlUB_apply (l : Branch) : G.tlUB l = Real.sqrt (G.tlUBSq l) := rfl

@[simp, grind =] lemma tlUBSq_apply (l : Branch) :
    G.tlUBSq l =
      G.vMax (G.fromBus l) ^ 2 * ‖G.branchAdmittance l‖ ^ 2 *
        (G.vMax (G.fromBus l) ^ 2 + G.vMax (G.toBus l) ^ 2 -
          2 * G.vMax (G.fromBus l) * G.vMax (G.toBus l) * Real.cos (G.angleDiffMax l)) := rfl

/-- Nonnegativity of `angleDiffMax`. -/
theorem angleDiffMax_nonneg (l : Branch) : 0 ≤ G.angleDiffMax l :=
  le_max_of_le_left (abs_nonneg _)

/-- Any angle difference `θ ∈ [angleMin l, angleMax l]` has `|θ| ≤ angleDiffMax l`. -/
theorem abs_le_angleDiffMax {l : Branch} {θ : ℝ} (hMin : G.angleMin l ≤ θ)
    (hMax : θ ≤ G.angleMax l) : |θ| ≤ G.angleDiffMax l := by
  rw [angleDiffMax_def, abs_le]
  exact ⟨(neg_le_neg (le_max_of_le_left (neg_le_abs _))).trans (by simpa using hMin),
    hMax.trans ((le_abs_self _).trans (le_max_right _ _))⟩

/-- Unconditional nonnegativity of the RHS `tlUBSq` of Eq. `(5)` for every network and branch. -/
theorem tlUBSq_nonneg (l : Branch) : 0 ≤ G.tlUBSq l := by
  rw [tlUBSq_def]
  have hcs : G.vMax (G.toBus l) ^ 2 *
      (Real.cos (G.angleDiffMax l) ^ 2 + Real.sin (G.angleDiffMax l) ^ 2) =
      G.vMax (G.toBus l) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  refine mul_nonneg (by positivity) ?_
  nlinarith [hcs,
    sq_nonneg (G.vMax (G.fromBus l) - G.vMax (G.toBus l) * Real.cos (G.angleDiffMax l)),
    sq_nonneg (G.vMax (G.toBus l) * Real.sin (G.angleDiffMax l))]

/-- Nonnegativity of `tlUB`. -/
theorem tlUB_nonneg (l : Branch) : 0 ≤ G.tlUB l := Real.sqrt_nonneg _

/-- Exact recovery of Eq. `(5)` `(s^u_l)² = tlUBSq` for every network and branch. -/
theorem tlUB_sq (l : Branch) : G.tlUB l ^ 2 = G.tlUBSq l :=
  Real.sq_sqrt (G.tlUBSq_nonneg l)

private lemma nominal_zero_charge_flow_eq {l : Branch} (hb : G.bCharge l = 0)
    (ht : G.tapRatio l = 1) (hθ : G.phaseShift l = 0) (v : Bus → ℂ) :
    (star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
        ((‖v (G.fromBus l)‖ : ℂ) ^ 2 / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
      star (G.branchAdmittance l) *
        (v (G.fromBus l) * star (v (G.toBus l)) / G.branchTransformer l) =
      star (G.branchAdmittance l) *
        ((‖v (G.fromBus l)‖ : ℂ) ^ 2 - v (G.fromBus l) * star (v (G.toBus l))) := by
  rw [hb, G.branchTransformer_of_nominal ht hθ]
  simp [mul_sub]

/-- Geometric exactness of `TL-UB` (Eq. `(5)`): on a nominal unit-tap (`t_l = 1`, `θ^t_l = 0`),
zero-charging (`b^c_l = 0`) branch at upper bus voltage magnitudes `‖V_i‖ = v^u_i`, `‖V_j‖ = v^u_j`
and extremal voltage angle difference `|arg(V_i V_j^*)| = θ^{\Delta m}_l`, the forward branch
apparent power magnitude from Eq. `(2f)` equals `G.tlUB l`. -/
theorem tlUB_eq_norm_of_nominal_upper_voltages {l : Branch} {v : Bus → ℂ} (hb : G.bCharge l = 0)
    (ht : G.tapRatio l = 1) (hθ : G.phaseShift l = 0)
    (hvi : ‖v (G.fromBus l)‖ = G.vMax (G.fromBus l))
    (hvj : ‖v (G.toBus l)‖ = G.vMax (G.toBus l))
    (harg : |(v (G.fromBus l) * star (v (G.toBus l))).arg| = G.angleDiffMax l) :
    ‖(star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
        ((‖v (G.fromBus l)‖ : ℂ) ^ 2 / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
      star (G.branchAdmittance l) *
        (v (G.fromBus l) * star (v (G.toBus l)) / G.branchTransformer l)‖ =
      G.tlUB l := by
  rw [G.nominal_zero_charge_flow_eq hb ht hθ v, tlUB_def, eq_comm, Real.sqrt_eq_iff_eq_sq
    (G.tlUBSq_nonneg l) (norm_nonneg _), norm_sq_seriesApparentFlow_eq, hvi, hvj,
    ← Real.cos_abs (v (G.fromBus l) * star (v (G.toBus l))).arg, harg, tlUBSq_def]

/-- Upper-bound validity of `TL-UB` at upper bus voltage magnitudes: on a nominal unit-tap
(`t_l = 1`, `θ^t_l = 0`), zero-charging (`b^c_l = 0`) branch with `‖V_i‖ = v^u_i`, `‖V_j‖ = v^u_j`,
`angleDiffMax l ≤ π`, and `arg(V_i V_j^*) ∈ [angleMin l, angleMax l]`, the forward apparent power
magnitude from Eq. `(2f)` does not exceed `G.tlUB l`. -/
theorem norm_le_tlUB_of_nominal_upper_voltages {l : Branch} {v : Bus → ℂ} (hb : G.bCharge l = 0)
    (ht : G.tapRatio l = 1) (hθ : G.phaseShift l = 0)
    (hvi : ‖v (G.fromBus l)‖ = G.vMax (G.fromBus l))
    (hvj : ‖v (G.toBus l)‖ = G.vMax (G.toBus l))
    (hMin : G.angleMin l ≤ (v (G.fromBus l) * star (v (G.toBus l))).arg)
    (hMax : (v (G.fromBus l) * star (v (G.toBus l))).arg ≤ G.angleMax l)
    (hpi : G.angleDiffMax l ≤ Real.pi) :
    ‖(star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
        ((‖v (G.fromBus l)‖ : ℂ) ^ 2 / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
      star (G.branchAdmittance l) *
        (v (G.fromBus l) * star (v (G.toBus l)) / G.branchTransformer l)‖ ≤
      G.tlUB l := by
  rw [G.nominal_zero_charge_flow_eq hb ht hθ v, tlUB_def,
    Real.le_sqrt (norm_nonneg _) (G.tlUBSq_nonneg l), norm_sq_seriesApparentFlow_eq]
  have habs : |(v (G.fromBus l) * star (v (G.toBus l))).arg| ≤ G.angleDiffMax l :=
    G.abs_le_angleDiffMax hMin hMax
  have hcos : Real.cos (G.angleDiffMax l) ≤
      Real.cos (v (G.fromBus l) * star (v (G.toBus l))).arg := by
    rw [← Real.cos_abs (v (G.fromBus l) * star (v (G.toBus l))).arg]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, habs.trans hpi⟩
      ⟨G.angleDiffMax_nonneg l, hpi⟩ habs
  have hvi0 : 0 ≤ G.vMax (G.fromBus l) := hvi ▸ norm_nonneg _
  have hvj0 : 0 ≤ G.vMax (G.toBus l) := hvj ▸ norm_nonneg _
  rw [hvi, hvj, tlUBSq_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [mul_nonneg hvi0 hvj0]

/-- Off-nominal transformer exceedance phenomenon for `TL-UB`: on a zero-charging, zero-phase-shift
transformer branch with equal positive upper bus voltage bounds `v^u_i = v^u_j = v^u > 0`, nonzero
admittance, and off-nominal tap ratio `t_l ≠ 0` satisfying
`√(2 - 2 cos(θ^{\Delta m}_l)) < |1 / t_l² - 1 / t_l|` (for instance `t_l = 1 / 2` under `±30°`
angle bounds), even the zero-angle-difference flat profile `V_i = V_j = v^u` produces a forward
apparent power flow strictly exceeding `G.tlUB l`. -/
theorem tlUB_lt_norm_of_offNominalTap {l : Branch} {v : Bus → ℂ} (hb : G.bCharge l = 0)
    (ht : G.tapRatio l ≠ 0) (hθ : G.phaseShift l = 0)
    (hY : G.branchAdmittance l ≠ 0)
    (hvMax : G.vMax (G.fromBus l) = G.vMax (G.toBus l))
    (hvPos : 0 < G.vMax (G.fromBus l))
    (hvi : v (G.fromBus l) = (G.vMax (G.fromBus l) : ℂ))
    (hvj : v (G.toBus l) = (G.vMax (G.toBus l) : ℂ))
    (htap : Real.sqrt (2 - 2 * Real.cos (G.angleDiffMax l)) <
      |1 / G.tapRatio l ^ 2 - 1 / G.tapRatio l|) :
    G.tlUB l <
      ‖(star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
          ((‖v (G.fromBus l)‖ : ℂ) ^ 2 / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
        star (G.branchAdmittance l) *
          (v (G.fromBus l) * star (v (G.toBus l)) / G.branchTransformer l)‖ := by
  have hT : G.branchTransformer l = (G.tapRatio l : ℂ) := by
    apply Complex.ext <;> simp [hθ]
  have hnormT : (‖G.branchTransformer l‖ : ℂ) ^ 2 = (G.tapRatio l : ℂ) ^ 2 := by
    rw [G.norm_branchTransformer l]
    exact_mod_cast sq_abs (G.tapRatio l)
  have hnorm_vi : ‖v (G.fromBus l)‖ = G.vMax (G.fromBus l) := by
    rw [hvi, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hvPos]
  have hflow :
      (star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
          ((‖v (G.fromBus l)‖ : ℂ) ^ 2 / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
        star (G.branchAdmittance l) *
          (v (G.fromBus l) * star (v (G.toBus l)) / G.branchTransformer l) =
        star (G.branchAdmittance l) * (G.vMax (G.fromBus l) : ℂ) ^ 2 *
          ((1 / G.tapRatio l ^ 2 - 1 / G.tapRatio l : ℝ) : ℂ) := by
    have htC : (G.tapRatio l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    rw [hb, hnormT, hT, hnorm_vi, hvi, hvj, ← hvMax]
    push_cast
    simp only [zero_div, mul_zero, sub_zero, Complex.star_def, Complex.conj_ofReal]
    field_simp [htC]
  have hnorm_flow :
      ‖star (G.branchAdmittance l) * (G.vMax (G.fromBus l) : ℂ) ^ 2 *
          ((1 / G.tapRatio l ^ 2 - 1 / G.tapRatio l : ℝ) : ℂ)‖ =
        G.vMax (G.fromBus l) ^ 2 * ‖G.branchAdmittance l‖ *
          |1 / G.tapRatio l ^ 2 - 1 / G.tapRatio l| := by
    rw [norm_mul, norm_mul, norm_star, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hvPos]
    ring
  have htlUB :
      G.tlUB l =
        G.vMax (G.fromBus l) ^ 2 * ‖G.branchAdmittance l‖ *
          Real.sqrt (2 - 2 * Real.cos (G.angleDiffMax l)) := by
    have hnonneg : 0 ≤ 2 - 2 * Real.cos (G.angleDiffMax l) := by
      linarith [Real.cos_le_one (G.angleDiffMax l)]
    have hsq_factor :
        G.tlUBSq l =
          (G.vMax (G.fromBus l) ^ 2 * ‖G.branchAdmittance l‖) ^ 2 *
            (2 - 2 * Real.cos (G.angleDiffMax l)) := by
      rw [tlUBSq_def, ← hvMax]
      ring
    rw [tlUB_def, hsq_factor, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg (sq_nonneg _) (norm_nonneg _))]
  rw [hflow, hnorm_flow, htlUB]
  have hpos_coeff : 0 < G.vMax (G.fromBus l) ^ 2 * ‖G.branchAdmittance l‖ :=
    mul_pos (pow_pos hvPos 2) (norm_pos_iff.mpr hY)
  exact mul_lt_mul_of_pos_left htap hpos_coeff

/-- Universal transformer-and-charging-aware upper bound on forward branch apparent power magnitude
`‖S_{lij}‖` in Eq. `(2f)`, valid for arbitrary nonzero tap ratios `t_l ≠ 0`, phase shifts `θ^t_l`,
and line charging susceptances `b^c_l`. -/
noncomputable def exactBranchFlowUpperBound (l : Branch) : ℝ :=
  ‖star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)‖ *
      (G.vMax (G.fromBus l) ^ 2 / G.tapRatio l ^ 2) +
    ‖G.branchAdmittance l‖ *
      (G.vMax (G.fromBus l) * G.vMax (G.toBus l) / |G.tapRatio l|)

/-- Universal transformer-and-charging-aware upper bound on reverse branch apparent power magnitude
`‖S_{lji}‖` in Eq. `(2g)`, valid for arbitrary nonzero tap ratios `t_l ≠ 0`, phase shifts `θ^t_l`,
and line charging susceptances `b^c_l`. -/
noncomputable def exactBranchFlowToUpperBound (l : Branch) : ℝ :=
  ‖star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)‖ *
      G.vMax (G.toBus l) ^ 2 +
    ‖G.branchAdmittance l‖ *
      (G.vMax (G.fromBus l) * G.vMax (G.toBus l) / |G.tapRatio l|)

lemma exactBranchFlowUpperBound_def (l : Branch) :
    G.exactBranchFlowUpperBound l =
      ‖star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)‖ *
          (G.vMax (G.fromBus l) ^ 2 / G.tapRatio l ^ 2) +
        ‖G.branchAdmittance l‖ *
          (G.vMax (G.fromBus l) * G.vMax (G.toBus l) / |G.tapRatio l|) := rfl

lemma exactBranchFlowToUpperBound_def (l : Branch) :
    G.exactBranchFlowToUpperBound l =
      ‖star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)‖ *
          G.vMax (G.toBus l) ^ 2 +
        ‖G.branchAdmittance l‖ *
          (G.vMax (G.fromBus l) * G.vMax (G.toBus l) / |G.tapRatio l|) := rfl

@[simp, grind =] lemma exactBranchFlowUpperBound_apply (l : Branch) :
    G.exactBranchFlowUpperBound l =
      ‖star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)‖ *
          (G.vMax (G.fromBus l) ^ 2 / G.tapRatio l ^ 2) +
        ‖G.branchAdmittance l‖ *
          (G.vMax (G.fromBus l) * G.vMax (G.toBus l) / |G.tapRatio l|) := rfl

@[simp, grind =] lemma exactBranchFlowToUpperBound_apply (l : Branch) :
    G.exactBranchFlowToUpperBound l =
      ‖star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)‖ *
          G.vMax (G.toBus l) ^ 2 +
        ‖G.branchAdmittance l‖ *
          (G.vMax (G.fromBus l) * G.vMax (G.toBus l) / |G.tapRatio l|) := rfl

/-- For every branch with nonzero tap ratio `t_l ≠ 0` and bus voltage profile `v` satisfying
`‖v_i‖ ≤ v^u_i` and `‖v_j‖ ≤ v^u_j`, the forward Pi-circuit apparent power magnitude from Eq.
`(2f)` is bounded above by `G.exactBranchFlowUpperBound l`. -/
theorem norm_le_exactBranchFlowUpperBound {l : Branch} {v : Bus → ℂ} (ht : G.tapRatio l ≠ 0)
    (hvi : ‖v (G.fromBus l)‖ ≤ G.vMax (G.fromBus l))
    (hvj : ‖v (G.toBus l)‖ ≤ G.vMax (G.toBus l)) :
    ‖(star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
        ((‖v (G.fromBus l)‖ : ℂ) ^ 2 / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
      star (G.branchAdmittance l) *
        (v (G.fromBus l) * star (v (G.toBus l)) / G.branchTransformer l)‖ ≤
      G.exactBranchFlowUpperBound l := by
  rw [exactBranchFlowUpperBound_def]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      norm_norm, norm_norm, G.norm_branchTransformer l, sq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hvi 2)
      (sq_pos_of_ne_zero ht).le
  · rw [norm_mul, norm_star, norm_div, norm_mul, norm_star, G.norm_branchTransformer l]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact div_le_div_of_nonneg_right
      (mul_le_mul hvi hvj (norm_nonneg _) ((norm_nonneg _).trans hvi)) (abs_pos.mpr ht).le

/-- For every branch with nonzero tap ratio `t_l ≠ 0` and bus voltage profile `v` satisfying
`‖v_i‖ ≤ v^u_i` and `‖v_j‖ ≤ v^u_j`, the reverse Pi-circuit apparent power magnitude from Eq.
`(2g)` is bounded above by `G.exactBranchFlowToUpperBound l`. -/
theorem norm_le_exactBranchFlowToUpperBound {l : Branch} {v : Bus → ℂ} (ht : G.tapRatio l ≠ 0)
    (hvi : ‖v (G.fromBus l)‖ ≤ G.vMax (G.fromBus l))
    (hvj : ‖v (G.toBus l)‖ ≤ G.vMax (G.toBus l)) :
    ‖(star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
        (‖v (G.toBus l)‖ : ℂ) ^ 2 -
      star (G.branchAdmittance l) *
        (star (v (G.fromBus l)) * v (G.toBus l) / star (G.branchTransformer l))‖ ≤
      G.exactBranchFlowToUpperBound l := by
  rw [exactBranchFlowToUpperBound_def]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_pow, Complex.norm_real, norm_norm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hvj 2) (norm_nonneg _)
  · rw [norm_mul, norm_star, norm_div, norm_mul, norm_star, norm_star, G.norm_branchTransformer l]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact div_le_div_of_nonneg_right
      (mul_le_mul hvi hvj (norm_nonneg _) ((norm_nonneg _).trans hvi)) (abs_pos.mpr ht).le

end ThermalLimitUpperBound

end Network

/-! ### Section 5.3: Default Voltage Angle Difference Bounds (`±30° = ±π/6`) -/

/-- Default PGLib-OPF voltage angle difference bound `30° = π / 6` radians (Section 5.3). -/
noncomputable def defaultAngleBoundRad : ℝ := Real.pi / 6

lemma defaultAngleBoundRad_def : defaultAngleBoundRad = Real.pi / 6 := rfl

/-- Positivity of `defaultAngleBoundRad` (`0 < π / 6`). -/
theorem defaultAngleBoundRad_pos : 0 < defaultAngleBoundRad := by
  rw [defaultAngleBoundRad_def]; positivity

/-- `defaultAngleBoundRad` lies strictly inside the steady-state angular stability quadrant
`π / 6 < π / 2`. -/
theorem defaultAngleBoundRad_lt_pi_div_two : defaultAngleBoundRad < Real.pi / 2 := by
  rw [defaultAngleBoundRad_def]; linarith [Real.pi_pos]

/-- `defaultAngleBoundRad` does not exceed `π`. -/
theorem defaultAngleBoundRad_le_pi : defaultAngleBoundRad ≤ Real.pi := by
  rw [defaultAngleBoundRad_def]; linarith [Real.pi_pos]

/-- Exact cosine `cos(30°) = √3 / 2`. -/
@[simp, grind =] theorem cos_defaultAngleBoundRad :
    Real.cos defaultAngleBoundRad = Real.sqrt 3 / 2 := by
  rw [defaultAngleBoundRad_def, Real.cos_pi_div_six]

/-- Exact sine `sin(30°) = 1 / 2`. -/
@[simp, grind =] theorem sin_defaultAngleBoundRad : Real.sin defaultAngleBoundRad = 1 / 2 := by
  rw [defaultAngleBoundRad_def, Real.sin_pi_div_six]

/-- Exact tangent `tan(30°) = 1 / √3`. -/
@[simp, grind =] theorem tan_defaultAngleBoundRad :
    Real.tan defaultAngleBoundRad = 1 / Real.sqrt 3 := by
  rw [Real.tan_eq_sin_div_cos, sin_defaultAngleBoundRad, cos_defaultAngleBoundRad]; field_simp

namespace Network

/-- Section 5.3 thermal-limit subsumption criterion: on any lossless (`r_l = 0`, `x_l ≠ 0`),
non-phase-shifting (`θ^t_l = 0`, `t_l ≠ 0`) Pi-circuit branch (with arbitrary line charging
`b^c_l`) whose thermal limit satisfies
`s^u_l ≤ (1 / 2) * (‖Y_l‖ / |t_l|) * v^l_i * v^l_j` with positive lower voltage bounds, every
steady-state voltage profile (`|arg(V_i V_j^*)| ≤ π / 2`, `v^l_i ≤ ‖V_i‖`, `v^l_j ≤ ‖V_j‖`)
satisfying the forward thermal constraint `‖S_{lij}‖ ≤ s^u_l` automatically obeys the `±30°`
voltage angle difference bound `|arg(V_i V_j^*)| ≤ defaultAngleBoundRad`. -/
theorem abs_arg_le_defaultAngleBoundRad_of_thermal {Bus Gen Branch : Type*}
    (G : Network Bus Gen Branch) {l : Branch} {v : Bus → ℂ}
    (hr : G.r l = 0) (hx : G.x l ≠ 0) (ht : G.tapRatio l ≠ 0) (hθ : G.phaseShift l = 0)
    (hvi_pos : 0 < G.vMin (G.fromBus l)) (hvj_pos : 0 < G.vMin (G.toBus l))
    (hvi : G.vMin (G.fromBus l) ≤ ‖v (G.fromBus l)‖)
    (hvj : G.vMin (G.toBus l) ≤ ‖v (G.toBus l)‖)
    (hstab : |(v (G.fromBus l) * star (v (G.toBus l))).arg| ≤ Real.pi / 2)
    (hsMax :
      G.sMax l ≤
        (1 / 2) * (‖G.branchAdmittance l‖ / |G.tapRatio l|) *
          G.vMin (G.fromBus l) * G.vMin (G.toBus l))
    (htherm :
      ‖(star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
          ((‖v (G.fromBus l)‖ : ℂ) ^ 2 / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
        star (G.branchAdmittance l) *
          (v (G.fromBus l) * star (v (G.toBus l)) / G.branchTransformer l)‖ ≤
        G.sMax l) :
    |(v (G.fromBus l) * star (v (G.toBus l))).arg| ≤ defaultAngleBoundRad := by
  let vi := v (G.fromBus l)
  let vj := v (G.toBus l)
  have hY_re : (G.branchAdmittance l).re = 0 := by simp [hr]
  have hnormY : ‖G.branchAdmittance l‖ = |(G.branchAdmittance l).im| := by
    rw [Complex.norm_def, Complex.normSq_apply, hY_re]
    simp [ ← sq, Real.sqrt_sq_eq_abs]
  have hY_ne : G.branchAdmittance l ≠ 0 := by
    rw [G.branchAdmittance_eq_inv l]
    exact inv_ne_zero ((G.branchImpedance_ne_zero_iff l).mpr (by rw [hr]; positivity))
  have hnormY_pos : 0 < ‖G.branchAdmittance l‖ := norm_pos_iff.mpr hY_ne
  have hT : G.branchTransformer l = (G.tapRatio l : ℂ) := by
    apply Complex.ext <;> simp [hθ]
  have hre_eq :
      (((star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
          ((‖vi‖ : ℂ) ^ 2 / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
        star (G.branchAdmittance l) * (vi * star vj / G.branchTransformer l)).re) =
        -((G.branchAdmittance l).im * ((vi * star vj).im / G.tapRatio l)) := by
    let s : ℝ := ‖vi‖ ^ 2 / ‖G.branchTransformer l‖ ^ 2
    have hscalar : ((‖vi‖ : ℂ) ^ 2 / (‖G.branchTransformer l‖ : ℂ) ^ 2) = (s : ℂ) := by
      dsimp [s]
      push_cast
      rfl
    rw [hscalar, hT]
    simp [Complex.div_ofReal_re, Complex.div_ofReal_im, hr]
  have him_prod : |(vi * star vj).im| = ‖vi‖ * ‖vj‖ * |Real.sin (vi * star vj).arg| := by
    rw [← Complex.norm_mul_sin_arg, abs_mul, abs_norm, norm_mul, norm_star]
  have habs_re :
      (‖G.branchAdmittance l‖ / |G.tapRatio l|) * ‖vi‖ * ‖vj‖ *
          |Real.sin (vi * star vj).arg| ≤ G.sMax l := by
    have hle_norm :
        |((star (G.branchAdmittance l) - Complex.I * ((G.bCharge l : ℂ) / 2)) *
            ((‖vi‖ : ℂ) ^ 2 / (‖G.branchTransformer l‖ : ℂ) ^ 2) -
          star (G.branchAdmittance l) * (vi * star vj / G.branchTransformer l)).re| ≤
          G.sMax l := (Complex.abs_re_le_norm _).trans htherm
    rw [hre_eq, abs_neg, abs_mul, abs_div, ← hnormY, him_prod] at hle_norm
    linarith [show (‖G.branchAdmittance l‖ / |G.tapRatio l|) * ‖vi‖ * ‖vj‖ *
        |Real.sin (vi * star vj).arg| =
      ‖G.branchAdmittance l‖ * (‖vi‖ * ‖vj‖ * |Real.sin (vi * star vj).arg| / |G.tapRatio l|) by
        ring]
  have hcoeff_pos :
      0 < (‖G.branchAdmittance l‖ / |G.tapRatio l|) * G.vMin (G.fromBus l) *
        G.vMin (G.toBus l) := by
    have ht_pos : 0 < |G.tapRatio l| := abs_pos.mpr ht
    positivity
  have hlower :
      (‖G.branchAdmittance l‖ / |G.tapRatio l|) * G.vMin (G.fromBus l) * G.vMin (G.toBus l) *
          |Real.sin (vi * star vj).arg| ≤
        (‖G.branchAdmittance l‖ / |G.tapRatio l|) * ‖vi‖ * ‖vj‖ *
          |Real.sin (vi * star vj).arg| := by
    have ht_pos : 0 ≤ ‖G.branchAdmittance l‖ / |G.tapRatio l| := by positivity
    have hprod_v : G.vMin (G.fromBus l) * G.vMin (G.toBus l) ≤ ‖vi‖ * ‖vj‖ :=
      mul_le_mul hvi hvj hvj_pos.le (hvi_pos.le.trans hvi)
    have hcoeff_le :
        (‖G.branchAdmittance l‖ / |G.tapRatio l|) * G.vMin (G.fromBus l) * G.vMin (G.toBus l) ≤
          (‖G.branchAdmittance l‖ / |G.tapRatio l|) * ‖vi‖ * ‖vj‖ := by
      nlinarith [mul_le_mul_of_nonneg_left hprod_v ht_pos]
    exact mul_le_mul_of_nonneg_right hcoeff_le (abs_nonneg _)
  have hsin_le : |Real.sin (vi * star vj).arg| ≤ 1 / 2 := by
    nlinarith [(hlower.trans habs_re).trans hsMax]
  have hsin_abs : Real.sin |(vi * star vj).arg| = |Real.sin (vi * star vj).arg| := by
    have hnonneg : 0 ≤ Real.sin |(vi * star vj).arg| :=
      Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    rcases le_or_gt 0 (vi * star vj).arg with harg0 | harg0
    · rw [abs_of_nonneg harg0, abs_of_nonneg (abs_of_nonneg harg0 ▸ hnonneg)]
    · rw [abs_of_neg harg0, Real.sin_neg] at hnonneg ⊢
      linarith [abs_of_nonpos (neg_nonneg.mp hnonneg)]
  rw [← hsin_abs, ← sin_defaultAngleBoundRad] at hsin_le
  exact (Real.strictMonoOn_sin.le_iff_le
    ⟨by linarith [abs_nonneg (vi * star vj).arg, Real.pi_pos], hstab⟩
    ⟨by linarith [defaultAngleBoundRad_pos, Real.pi_pos],
      defaultAngleBoundRad_lt_pi_div_two.le⟩).mp hsin_le

end Network

end Papers.arxiv_1908_02788
