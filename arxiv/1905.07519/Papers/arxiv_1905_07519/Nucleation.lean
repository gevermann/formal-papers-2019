module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Noii, Fadi Aldakheel, Thomas Wick,
   Peter Wriggers, "An Adaptive Global-Local Approach for Phase-Field Modeling of Anisotropic
   Brittle Fracture", arXiv:1905.07519, https://arxiv.org/abs/1905.07519, DOI:
   https://doi.org/10.1016/j.cma.2019.112744. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homogeneous Global Phase-Field, Voigt–Reuss–Hill Effective Moduli, and Critical Nucleation

Homogeneous global crack phase-field solution `d_G = 1 / (1 + 2 (1 - κ) H)` (Section 4.4),
measure-theoretic Voigt–Reuss–Hill effective elastic moduli with Cauchy–Schwarz inequality
`E_Reuss ≤ E_Hill ≤ E_Voigt`, and the 1D anisotropic critical nucleation strain `ε_c`, critical
stress `σ_c`, anisotropic effective modulus `E_eff = Ē + χ sin⁴(φ)`, global peak optimality, and
Griffith small-length-scale divergence `σ_c(l) → +∞` as `l → 0⁺` (Section 5.3).

## Main declarations

- **Homogeneous global phase-field**: `Papers.arxiv_1905_07519.homogeneousPhaseField`,
  `Papers.arxiv_1905_07519.homogeneousPhaseField_bounds`,
  `Papers.arxiv_1905_07519.homogeneousPhaseField_iff_stationary`,
  `Papers.arxiv_1905_07519.homogeneousPhaseField_anti`,
  `Papers.arxiv_1905_07519.tendsto_homogeneousPhaseField_atTop`.
- **Voigt–Reuss–Hill effective moduli**: `Papers.arxiv_1905_07519.voigtModulus`,
  `Papers.arxiv_1905_07519.reussModulus`, `Papers.arxiv_1905_07519.hillModulus`,
  `Papers.arxiv_1905_07519.reussModulus_le_voigtModulus`,
  `Papers.arxiv_1905_07519.reussModulus_le_hillModulus_le_voigtModulus`.
- **1D critical nucleation stress & strain**: `Papers.arxiv_1905_07519.anisoEffectiveModulus`,
  `Papers.arxiv_1905_07519.anisoEffectiveModulus_zero`, `Papers.arxiv_1905_07519.epsCrit`,
  `Papers.arxiv_1905_07519.sigmaCrit`, `Papers.arxiv_1905_07519.sigmaUniaxial`,
  `Papers.arxiv_1905_07519.sigmaUniaxial_epsCrit`,
  `Papers.arxiv_1905_07519.sigmaUniaxial_le_sigmaCrit`,
  `Papers.arxiv_1905_07519.tendsto_sigmaCrit_zero`, and concrete two-phase heterogeneous L-shaped
  panel witness `Papers.arxiv_1905_07519.exists_heterogeneous_nucleation_witness`.

## Source correspondence

Formalizes the homogeneous phase-field post-processing and nucleation bounds from
`arXiv:1905.07519`:
- `sec4.tex` Section 4.4 (`\label{homo_phf_sol}`): homogeneous global crack phase-field solution
  `d_G = 1 / (1 + 2 (1 - κ) H)` and limiting behavior as `H → 0` and `H → +∞`.
- `sec5.tex` Section 5.3 (`\label{critical_stress}` and Voigt–Reuss–Hill definitions): effective
  elastic modulus bounds, anisotropic effective modulus `E_eff = χ sin⁴(φ) + Ē`, 1D critical
  nucleation strain `ε_c` and stress `σ_c`, global peak stress proof, and Griffith limit as
  `l → 0⁺`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology

namespace Papers.arxiv_1905_07519

/-! ### 1. Homogeneous Global Crack Phase-Field Solution -/

section HomogeneousPhaseField

/-- Homogeneous global crack phase-field solution `d_G(H) = 1 / (1 + 2 (1 - κ) H)` obtained when
the gradient transition zone vanishes (`∇d_G = 0`). -/
def homogeneousPhaseField (kappa H : ℝ) : ℝ :=
  1 / (1 + 2 * (1 - kappa) * H)

theorem homogeneousPhaseField_def (kappa H : ℝ) :
    homogeneousPhaseField kappa H = 1 / (1 + 2 * (1 - kappa) * H) := by rfl

@[simp, grind =]
theorem homogeneousPhaseField_zero (kappa : ℝ) : homogeneousPhaseField kappa 0 = 1 := by
  simp [homogeneousPhaseField]

/-- Physical bounds `0 < d_G(H) ≤ 1` for `κ ≤ 1` and `H ≥ 0`. -/
theorem homogeneousPhaseField_bounds {kappa H : ℝ} (hk : kappa ≤ 1) (hH : 0 ≤ H) :
    0 < homogeneousPhaseField kappa H ∧ homogeneousPhaseField kappa H ≤ 1 := by
  rw [homogeneousPhaseField]
  have hden : 1 ≤ 1 + 2 * (1 - kappa) * H := by nlinarith
  have hpos : 0 < 1 + 2 * (1 - kappa) * H := by linarith
  exact ⟨div_pos one_pos hpos, (div_le_one hpos).mpr hden⟩

/-- The homogeneous phase-field value `d_G(H)` is the unique solution of the homogeneous stationary
phase-field equation `2 (1 - κ) d H + (d - 1) = 0`. -/
theorem homogeneousPhaseField_iff_stationary {kappa H d : ℝ} (hk : kappa ≤ 1) (hH : 0 ≤ H) :
    2 * (1 - kappa) * d * H + (d - 1) = 0 ↔ d = homogeneousPhaseField kappa H := by
  rw [homogeneousPhaseField]
  have hpos : 0 < 1 + 2 * (1 - kappa) * H := by nlinarith
  rw [eq_div_iff hpos.ne']
  constructor <;> intro h <;> linarith

/-- Monotonicity: larger driving history `H` yields a smaller (more damaged) `d_G(H)`. -/
theorem homogeneousPhaseField_anti {kappa H₁ H₂ : ℝ} (hk : kappa ≤ 1) (hH₁ : 0 ≤ H₁)
    (h12 : H₁ ≤ H₂) : homogeneousPhaseField kappa H₂ ≤ homogeneousPhaseField kappa H₁ := by
  rw [homogeneousPhaseField, homogeneousPhaseField]
  have hpos₁ : 0 < 1 + 2 * (1 - kappa) * H₁ := by nlinarith
  have hle : 1 + 2 * (1 - kappa) * H₁ ≤ 1 + 2 * (1 - kappa) * H₂ := by nlinarith
  exact one_div_le_one_div_of_le hpos₁ hle

/-- Asymptotic complete-fracture limit `d_G(H) → 0` as `H → +∞` (for `κ < 1`). -/
theorem tendsto_homogeneousPhaseField_atTop {kappa : ℝ} (hk : kappa < 1) :
    Tendsto (homogeneousPhaseField kappa) atTop (𝓝 0) := by
  unfold homogeneousPhaseField
  have hc : 0 < 2 * (1 - kappa) := by linarith
  have hden : Tendsto (fun H : ℝ ↦ 1 + 2 * (1 - kappa) * H) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop hc)
  exact tendsto_const_nhds.div_atTop hden

end HomogeneousPhaseField

/-! ### 2. Voigt–Reuss–Hill Effective Elastic Moduli -/

section VoigtReussHill

/-- Voigt volume-average modulus `E_Voigt = (1 / |B|) ∫_B E dx`. -/
def voigtModulus {α : Type*} [MeasurableSpace α] (μ : Measure α) (B : Set α) (E : α → ℝ) : ℝ :=
  (μ.real B)⁻¹ * ∫ x in B, E x ∂μ

/-- Reuss harmonic-average modulus `E_Reuss = ((1 / |B|) ∫_B E⁻¹ dx)⁻¹`. -/
def reussModulus {α : Type*} [MeasurableSpace α] (μ : Measure α) (B : Set α) (E : α → ℝ) : ℝ :=
  ((μ.real B)⁻¹ * ∫ x in B, (E x)⁻¹ ∂μ)⁻¹

/-- Voigt–Reuss–Hill effective modulus `Ē = (E_Voigt + E_Reuss) / 2`. -/
def hillModulus {α : Type*} [MeasurableSpace α] (μ : Measure α) (B : Set α) (E : α → ℝ) : ℝ :=
  (voigtModulus μ B E + reussModulus μ B E) / 2

theorem voigtModulus_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (B : Set α) (E : α → ℝ) :
    voigtModulus μ B E = (μ.real B)⁻¹ * ∫ x in B, E x ∂μ := by rfl

theorem reussModulus_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (B : Set α) (E : α → ℝ) :
    reussModulus μ B E = ((μ.real B)⁻¹ * ∫ x in B, (E x)⁻¹ ∂μ)⁻¹ := by rfl

theorem hillModulus_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (B : Set α) (E : α → ℝ) :
    hillModulus μ B E = (voigtModulus μ B E + reussModulus μ B E) / 2 := by rfl

/-- Classical Voigt–Reuss bound `E_Reuss ≤ E_Voigt` via Cauchy–Schwarz on `√E` and `1 / √E`. -/
theorem reussModulus_le_voigtModulus {α : Type*} [MeasurableSpace α] {μ : Measure α} {B : Set α}
    {E : α → ℝ} (hBpos : 0 < μ.real B) (hEpos : ∀ᵐ x ∂μ.restrict B, 0 < E x)
    (hEint : IntegrableOn E B μ) (hEinv : IntegrableOn (fun x ↦ (E x)⁻¹) B μ) :
    reussModulus μ B E ≤ voigtModulus μ B E := by
  let ν : Measure α := μ.restrict B
  have hfin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    have hlt : μ B ≠ ⊤ := by
      intro htop
      have : μ.real B = 0 := by simp [Measure.real, htop]
      linarith
    simpa [ν, Measure.restrict_apply_univ] using hlt.lt_top
  have hsq1 : Integrable (fun x ↦ ‖Real.sqrt (E x)‖ ^ 2) ν := by
    refine hEint.congr ?_
    filter_upwards [hEpos] with x hx
    exact (by rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hx.le] :
      ‖Real.sqrt (E x)‖ ^ 2 = E x).symm
  have hsq2 : Integrable (fun x ↦ ‖Real.sqrt (E x)⁻¹‖ ^ 2) ν := by
    refine hEinv.congr ?_
    filter_upwards [hEpos] with x hx
    exact (by rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (inv_nonneg.mpr hx.le)] :
      ‖Real.sqrt (E x)⁻¹‖ ^ 2 = (E x)⁻¹).symm
  have hf_lp : MemLp (fun x ↦ Real.sqrt (E x)) (ENNReal.ofReal 2) ν := by
    rw [show (ENNReal.ofReal 2 : ENNReal) = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq_norm
      (Real.continuous_sqrt.comp_aestronglyMeasurable hEint.aestronglyMeasurable)).mpr hsq1
  have hg_lp : MemLp (fun x ↦ Real.sqrt (E x)⁻¹) (ENNReal.ofReal 2) ν := by
    rw [show (ENNReal.ofReal 2 : ENNReal) = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq_norm
      (Real.continuous_sqrt.comp_aestronglyMeasurable hEinv.aestronglyMeasurable)).mpr hsq2
  have hprod_eq : (fun x ↦ Real.sqrt (E x) * Real.sqrt (E x)⁻¹) =ᵐ[ν] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hEpos] with x hx
    rw [← Real.sqrt_mul hx.le, mul_inv_cancel₀ hx.ne', Real.sqrt_one]
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := (2 : ℝ)) (q := (2 : ℝ))
    Real.HolderConjugate.two_two
    (ae_of_all ν fun x ↦ Real.sqrt_nonneg (E x))
    (ae_of_all ν fun x ↦ Real.sqrt_nonneg (E x)⁻¹)
    hf_lp hg_lp
  have hL : ∫ x, Real.sqrt (E x) * Real.sqrt (E x)⁻¹ ∂ν = μ.real B := by
    rw [integral_congr_ae hprod_eq]
    simp [ν, Measure.real]
  have hR1 : ∫ x, Real.sqrt (E x) ^ (2 : ℝ) ∂ν = ∫ x in B, E x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hEpos] with x hx
    rw [Real.rpow_two, Real.sq_sqrt hx.le]
  have hR2 : ∫ x, Real.sqrt (E x)⁻¹ ^ (2 : ℝ) ∂ν = ∫ x in B, (E x)⁻¹ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hEpos] with x hx
    rw [Real.rpow_two, Real.sq_sqrt (inv_nonneg.mpr hx.le)]
  rw [hL, hR1, hR2, one_div] at hcs
  have hint1_nn : 0 ≤ ∫ x in B, E x ∂μ :=
    integral_nonneg_of_ae (hEpos.mono fun _ hx ↦ hx.le)
  have hint2_nn : 0 ≤ ∫ x in B, (E x)⁻¹ ∂μ :=
    integral_nonneg_of_ae (hEpos.mono fun _ hx ↦ inv_nonneg.mpr hx.le)
  have hsq_ineq : (μ.real B) ^ 2 ≤ (∫ x in B, E x ∂μ) * (∫ x in B, (E x)⁻¹ ∂μ) := by
    have hpow := pow_le_pow_left₀ hBpos.le hcs 2
    rw [mul_pow] at hpow
    have hr1 : ((∫ x in B, E x ∂μ) ^ (2 : ℝ)⁻¹) ^ 2 = ∫ x in B, E x ∂μ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hint1_nn]; norm_num
    have hr2 : ((∫ x in B, (E x)⁻¹ ∂μ) ^ (2 : ℝ)⁻¹) ^ 2 = ∫ x in B, (E x)⁻¹ ∂μ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hint2_nn]; norm_num
    rw [hr1, hr2] at hpow
    exact hpow
  have hint2_pos : 0 < ∫ x in B, (E x)⁻¹ ∂μ := by
    by_contra hle
    push Not at hle
    have hzero : ∫ x in B, (E x)⁻¹ ∂μ = 0 := le_antisymm hle hint2_nn
    rw [hzero, mul_zero] at hsq_ineq
    nlinarith
  have hden_pos : 0 < (μ.real B)⁻¹ * ∫ x in B, (E x)⁻¹ ∂μ := mul_pos (inv_pos.mpr hBpos) hint2_pos
  rw [reussModulus, voigtModulus, inv_le_iff_one_le_mul₀' hden_pos]
  calc (1 : ℝ)
      = (μ.real B)⁻¹ * (μ.real B)⁻¹ * (μ.real B) ^ 2 := by field_simp
    _ ≤ (μ.real B)⁻¹ * (μ.real B)⁻¹ * ((∫ x in B, E x ∂μ) * (∫ x in B, (E x)⁻¹ ∂μ)) :=
        mul_le_mul_of_nonneg_left hsq_ineq (by positivity)
    _ = ((μ.real B)⁻¹ * ∫ x in B, (E x)⁻¹ ∂μ) * ((μ.real B)⁻¹ * ∫ x in B, E x ∂μ) := by ring

/-- The Hill average is sandwiched between the Reuss and Voigt bounds:
`E_Reuss ≤ E_Hill ≤ E_Voigt`. -/
theorem reussModulus_le_hillModulus_le_voigtModulus {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {B : Set α} {E : α → ℝ} (hBpos : 0 < μ.real B)
    (hEpos : ∀ᵐ x ∂μ.restrict B, 0 < E x)
    (hEint : IntegrableOn E B μ) (hEinv : IntegrableOn (fun x ↦ (E x)⁻¹) B μ) :
    reussModulus μ B E ≤ hillModulus μ B E ∧ hillModulus μ B E ≤ voigtModulus μ B E := by
  have h := reussModulus_le_voigtModulus hBpos hEpos hEint hEinv
  rw [hillModulus]
  exact ⟨by linarith, by linarith⟩

end VoigtReussHill

/-! ### 3. 1D Critical Nucleation Strain, Critical Stress, and Griffith Limit -/

section CriticalNucleation

/-- Anisotropic effective uniaxial modulus `E_eff = χ sin⁴(φ) + Ē`, where `a = sin φ` is the
transverse fiber projection and `Ē` is the Hill effective modulus. -/
def anisoEffectiveModulus (chi phi hillE : ℝ) : ℝ :=
  chi * (Real.sin phi) ^ 4 + hillE

theorem anisoEffectiveModulus_def (chi phi hillE : ℝ) :
    anisoEffectiveModulus chi phi hillE = chi * (Real.sin phi) ^ 4 + hillE := by rfl

/-- When `χ = 0`, `E_eff` reduces to the isotropic effective modulus `Ē` (Section 5.3). -/
@[simp, grind =]
theorem anisoEffectiveModulus_zero (phi hillE : ℝ) :
    anisoEffectiveModulus 0 phi hillE = hillE := by
  simp [anisoEffectiveModulus]

theorem anisoEffectiveModulus_pos {chi phi hillE : ℝ} (hchi : 0 ≤ chi) (hE : 0 < hillE) :
    0 < anisoEffectiveModulus chi phi hillE := by
  rw [anisoEffectiveModulus]
  have hpow : 0 ≤ (Real.sin phi) ^ 4 := by positivity
  nlinarith

/-- Critical nucleation strain `ε_c = (√3 / 3) √(G_c / (l E_eff))` for an anisotropic effective
modulus `E_eff = Ē + χ a⁴`. -/
def epsCrit (Gc l Eeff : ℝ) : ℝ :=
  (Real.sqrt 3 / 3) * Real.sqrt (Gc / (l * Eeff))

/-- Critical nucleation stress `σ_c = (3 √3 / 16) √(G_c E_eff / l)`. -/
def sigmaCrit (Gc l Eeff : ℝ) : ℝ :=
  (3 * Real.sqrt 3 / 16) * Real.sqrt (Gc * Eeff / l)

/-- 1D homogeneous uniaxial degraded stress–strain response (zero residual stiffness limit `κ = 0`):
`σ(ε) = d_G(H(ε))² E_eff ε` with `H(ε) = l E_eff ε² / (2 G_c)`. -/
def sigmaUniaxial (Gc l Eeff eps : ℝ) : ℝ :=
  (homogeneousPhaseField 0 (l * Eeff * eps ^ 2 / (2 * Gc))) ^ 2 * Eeff * eps

theorem epsCrit_def (Gc l Eeff : ℝ) :
    epsCrit Gc l Eeff = (Real.sqrt 3 / 3) * Real.sqrt (Gc / (l * Eeff)) := by rfl

theorem sigmaCrit_def (Gc l Eeff : ℝ) :
    sigmaCrit Gc l Eeff = (3 * Real.sqrt 3 / 16) * Real.sqrt (Gc * Eeff / l) := by rfl

theorem sigmaUniaxial_def (Gc l Eeff eps : ℝ) :
    sigmaUniaxial Gc l Eeff eps =
      (homogeneousPhaseField 0 (l * Eeff * eps ^ 2 / (2 * Gc))) ^ 2 * Eeff * eps := by rfl

theorem epsCrit_pos {Gc l Eeff : ℝ} (hGc : 0 < Gc) (hl : 0 < l) (hE : 0 < Eeff) :
    0 < epsCrit Gc l Eeff := by
  rw [epsCrit]; positivity

theorem sigmaCrit_pos {Gc l Eeff : ℝ} (hGc : 0 < Gc) (hl : 0 < l) (hE : 0 < Eeff) :
    0 < sigmaCrit Gc l Eeff := by
  rw [sigmaCrit]; positivity

private lemma homogeneousPhaseField_at_epsCrit {Gc l Eeff : ℝ}
    (hGc : 0 < Gc) (hl : 0 < l) (hE : 0 < Eeff) :
    homogeneousPhaseField 0 (l * Eeff * (epsCrit Gc l Eeff) ^ 2 / (2 * Gc)) = 3 / 4 := by
  rw [homogeneousPhaseField, epsCrit, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- At the critical strain `ε_c`, the uniaxial homogeneous stress achieves `σ_c`. -/
theorem sigmaUniaxial_epsCrit {Gc l Eeff : ℝ}
    (hGc : 0 < Gc) (hl : 0 < l) (hE : 0 < Eeff) :
    sigmaUniaxial Gc l Eeff (epsCrit Gc l Eeff) = sigmaCrit Gc l Eeff := by
  rw [sigmaUniaxial, homogeneousPhaseField_at_epsCrit hGc hl hE, epsCrit, sigmaCrit]
  have hsqrt : Real.sqrt (Gc / (l * Eeff)) * Eeff = Real.sqrt (Gc * Eeff / l) := by
    calc Real.sqrt (Gc / (l * Eeff)) * Eeff
        = Real.sqrt (Gc / (l * Eeff)) * Real.sqrt (Eeff ^ 2) := by rw [Real.sqrt_sq hE.le]
      _ = Real.sqrt (Gc / (l * Eeff) * Eeff ^ 2) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (Gc * Eeff / l) := by congr 1; field_simp
  calc (3 / 4 : ℝ) ^ 2 * Eeff * (Real.sqrt 3 / 3 * Real.sqrt (Gc / (l * Eeff)))
      = (3 * Real.sqrt 3 / 16) * (Real.sqrt (Gc / (l * Eeff)) * Eeff) := by ring
    _ = (3 * Real.sqrt 3 / 16) * Real.sqrt (Gc * Eeff / l) := by rw [hsqrt]

/-- Global optimality: for all nonnegative uniaxial strains `ε ≥ 0`, the degraded stress satisfies
`σ(ε) ≤ σ_c`, attaining its unique maximum at `ε = ε_c`. -/
theorem sigmaUniaxial_le_sigmaCrit {Gc l Eeff eps : ℝ}
    (hGc : 0 < Gc) (hl : 0 < l) (hE : 0 < Eeff) (heps : 0 ≤ eps) :
    sigmaUniaxial Gc l Eeff eps ≤ sigmaCrit Gc l Eeff := by
  rw [sigmaUniaxial, homogeneousPhaseField, sigmaCrit]
  set c : ℝ := l * Eeff / Gc
  have hc : 0 < c := by positivity
  have hH : 1 + 2 * (1 - 0) * (l * Eeff * eps ^ 2 / (2 * Gc)) = 1 + c * eps ^ 2 := by
    simp only [c]; field_simp; ring
  rw [hH]
  set s : ℝ := Real.sqrt c * eps
  have hs0 : 0 ≤ s := by positivity
  have hs2 : s ^ 2 = c * eps ^ 2 := by
    simp only [s, mul_pow, Real.sq_sqrt hc.le]
  have hpoly : 0 ≤ (3 * s ^ 2 - 1) ^ 2 * (3 * s ^ 4 + 14 * s ^ 2 + 27) := by positivity
  have hsq_bound : (16 * s) ^ 2 ≤ (3 * Real.sqrt 3 * (1 + s ^ 2) ^ 2) ^ 2 := by
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (16 * s) ^ 2 = 256 * s ^ 2 := by ring
      _ ≤ 27 * (1 + s ^ 2) ^ 4 := by linarith
      _ = 9 * (Real.sqrt 3) ^ 2 * (1 + s ^ 2) ^ 4 := by rw [h3]; ring
      _ = (3 * Real.sqrt 3 * (1 + s ^ 2) ^ 2) ^ 2 := by ring
  have hlin_bound : 16 * s ≤ 3 * Real.sqrt 3 * (1 + s ^ 2) ^ 2 := by
    have hnn1 : 0 ≤ 16 * s := by positivity
    have hnn2 : 0 ≤ 3 * Real.sqrt 3 * (1 + s ^ 2) ^ 2 := by positivity
    nlinarith
  have hfrac : s / (1 + s ^ 2) ^ 2 ≤ 3 * Real.sqrt 3 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hscale : Eeff / Real.sqrt c = Real.sqrt (Gc * Eeff / l) := by
    rw [eq_comm, eq_div_iff (Real.sqrt_pos.mpr hc).ne', ← Real.sqrt_mul (by positivity)]
    have hmul : Gc * Eeff / l * c = Eeff ^ 2 := by
      simp only [c]; field_simp
    rw [hmul, Real.sqrt_sq hE.le]
  calc (1 / (1 + c * eps ^ 2)) ^ 2 * Eeff * eps
      = (s / (1 + s ^ 2) ^ 2) * (Eeff / Real.sqrt c) := by
          rw [hs2]
          have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
          simp only [s]
          field_simp
    _ ≤ (3 * Real.sqrt 3 / 16) * (Eeff / Real.sqrt c) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
    _ = 3 * Real.sqrt 3 / 16 * Real.sqrt (Gc * Eeff / l) := by rw [hscale]

/-- Griffith nucleation limit: as the regularization length scale `l → 0⁺`, the critical stress
`σ_c(l)` diverges to `+∞`. -/
theorem tendsto_sigmaCrit_zero {Gc Eeff : ℝ} (hGc : 0 < Gc) (hE : 0 < Eeff) :
    Tendsto (fun l : ℝ ↦ sigmaCrit Gc l Eeff) (𝓝[>] 0) atTop := by
  unfold sigmaCrit
  have h1 : Tendsto (fun l : ℝ ↦ (Gc * Eeff) * l⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (mul_pos hGc hE)
  have h2 : Tendsto (fun l : ℝ ↦ Real.sqrt (Gc * Eeff / l)) (𝓝[>] 0) atTop := by
    have hdiv : (fun l : ℝ ↦ Real.sqrt (Gc * Eeff / l)) =
        fun l : ℝ ↦ Real.sqrt ((Gc * Eeff) * l⁻¹) := by
      ext l; rw [div_eq_mul_inv]
    rw [hdiv]
    exact Real.tendsto_sqrt_atTop.comp h1
  exact h2.const_mul_atTop (by positivity)

/-- Concrete two-phase heterogeneous intended-domain witness for the L-shaped panel nucleation
benchmark (`E_matrix = 25.85`, `E_inclusion = 258.5`, `G_c = 9 × 10⁻⁵`, `χ = 50`, `φ = -π / 12`):
constructs an explicit Lebesgue-measurable two-phase modulus field on `B = (0, 1)` with hard
inclusion phase on `(0, 1/10)`, evaluates `E_Voigt`, `E_Reuss`, and `E_Hill`, verifies the strict
hierarchy `E_Reuss < E_Hill < E_Voigt`, and confirms peak nucleation `σ(ε_c) = σ_c` at
`E_eff = χ sin⁴(φ) + E_Hill`. -/
theorem exists_heterogeneous_nucleation_witness :
    let B : Set ℝ := Set.Ioo 0 1
    let incl : Set ℝ := Set.Ioo 0 (1 / 10)
    let E : ℝ → ℝ := Set.piecewise incl (fun _ ↦ (258.5 : ℝ)) (fun _ ↦ (25.85 : ℝ))
    let Ebar := hillModulus volume B E
    let Eeff := anisoEffectiveModulus 50 (-Real.pi / 12) Ebar
    reussModulus volume B E < Ebar ∧
    Ebar < voigtModulus volume B E ∧
    sigmaUniaxial 9e-5 1 Eeff (epsCrit 9e-5 1 Eeff) = sigmaCrit 9e-5 1 Eeff := by
  classical
  dsimp only
  let B : Set ℝ := Set.Ioo 0 1
  let incl : Set ℝ := Set.Ioo 0 (1 / 10)
  let mat : Set ℝ := Set.Ico (1 / 10) 1
  let E : ℝ → ℝ := Set.piecewise incl (fun _ ↦ (258.5 : ℝ)) (fun _ ↦ (25.85 : ℝ))
  have hBreal : volume.real B = 1 := by
    simp [B, Measure.real, Real.volume_Ioo]
  have hDisj : Disjoint incl mat := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  have hUnion : B = incl ∪ mat := by
    ext x
    simp only [B, incl, mat, Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
    constructor
    · rintro ⟨hx0, hx1⟩
      rcases lt_or_ge x (1 / 10 : ℝ) with h | h
      · exact Or.inl ⟨hx0, h⟩
      · exact Or.inr ⟨h, hx1⟩
    · rintro (⟨hx0, hx⟩ | ⟨hx, hx1⟩)
      · exact ⟨hx0, by linarith⟩
      · exact ⟨by linarith, hx1⟩
  have hInclReal : volume.real incl = 1 / 10 := by
    simp [incl, Measure.real, Real.volume_Ioo]
  have hMatReal : volume.real mat = 9 / 10 := by
    simp [mat, Measure.real, Real.volume_Ico]
    norm_num
  have hInclMeas : MeasurableSet incl := measurableSet_Ioo
  have hMatMeas : MeasurableSet mat := measurableSet_Ico
  have hEqIncl : ∀ x ∈ incl, E x = (258.5 : ℝ) := fun x hx ↦ by
    simp [E, Set.piecewise_eq_of_mem _ _ _ hx]
  have hEqMat : ∀ x ∈ mat, E x = (25.85 : ℝ) := fun x hx ↦ by
    have hnot : x ∉ incl := fun h ↦ by linarith [h.2, hx.1]
    simp [E, Set.piecewise_eq_of_notMem _ _ _ hnot]
  have hVoigt : voigtModulus volume B E = (1 / 10 : ℝ) * 258.5 + (9 / 10 : ℝ) * 25.85 := by
    rw [voigtModulus, hBreal, inv_one, one_mul, hUnion, setIntegral_union hDisj hMatMeas]
    · have hi1 : ∫ x in incl, E x ∂volume = (1 / 10 : ℝ) * 258.5 := by
        rw [setIntegral_congr_fun hInclMeas hEqIncl, setIntegral_const, smul_eq_mul, hInclReal]
      have hi2 : ∫ x in mat, E x ∂volume = (9 / 10 : ℝ) * 25.85 := by
        rw [setIntegral_congr_fun hMatMeas hEqMat, setIntegral_const, smul_eq_mul, hMatReal]
      rw [hi1, hi2]
    · exact (integrableOn_const (by simp [incl, Real.volume_Ioo])).congr_fun
        (fun x hx ↦ (hEqIncl x hx).symm) hInclMeas
    · exact (integrableOn_const (by simp [mat, Real.volume_Ico])).congr_fun
        (fun x hx ↦ (hEqMat x hx).symm) hMatMeas
  have hInvIncl : ∀ x ∈ incl, (E x)⁻¹ = (258.5 : ℝ)⁻¹ := fun x hx ↦ by rw [hEqIncl x hx]
  have hInvMat : ∀ x ∈ mat, (E x)⁻¹ = (25.85 : ℝ)⁻¹ := fun x hx ↦ by rw [hEqMat x hx]
  have hReuss : reussModulus volume B E =
      ((1 / 10 : ℝ) * (258.5 : ℝ)⁻¹ + (9 / 10 : ℝ) * (25.85 : ℝ)⁻¹)⁻¹ := by
    rw [reussModulus, hBreal, inv_one, one_mul, hUnion, setIntegral_union hDisj hMatMeas]
    · have hi1 : ∫ x in incl, (E x)⁻¹ ∂volume = (1 / 10 : ℝ) * (258.5 : ℝ)⁻¹ := by
        rw [setIntegral_congr_fun hInclMeas hInvIncl, setIntegral_const, smul_eq_mul, hInclReal]
      have hi2 : ∫ x in mat, (E x)⁻¹ ∂volume = (9 / 10 : ℝ) * (25.85 : ℝ)⁻¹ := by
        rw [setIntegral_congr_fun hMatMeas hInvMat, setIntegral_const, smul_eq_mul, hMatReal]
      rw [hi1, hi2]
    · exact (integrableOn_const (by simp [incl, Real.volume_Ioo])).congr_fun
        (fun x hx ↦ (hInvIncl x hx).symm) hInclMeas
    · exact (integrableOn_const (by simp [mat, Real.volume_Ico])).congr_fun
        (fun x hx ↦ (hInvMat x hx).symm) hMatMeas
  have hEbar_pos : 0 < hillModulus volume B E := by
    rw [hillModulus, hReuss, hVoigt]
    norm_num
  have hEeff_pos : 0 < anisoEffectiveModulus 50 (-Real.pi / 12) (hillModulus volume B E) :=
    anisoEffectiveModulus_pos (by norm_num) hEbar_pos
  refine ⟨?_, ?_, sigmaUniaxial_epsCrit (by norm_num) one_pos hEeff_pos⟩
  · change reussModulus volume B E < hillModulus volume B E
    rw [hillModulus, hReuss, hVoigt]
    norm_num
  · change hillModulus volume B E < voigtModulus volume B E
    rw [hillModulus, hReuss, hVoigt]
    norm_num

end CriticalNucleation

end Papers.arxiv_1905_07519
