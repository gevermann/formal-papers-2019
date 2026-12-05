module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irineo Cabreros, John D. Storey, "Causal
   models on probability spaces", arXiv:1907.01672 (v1), https://arxiv.org/abs/1907.01672v1.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_1907_01672.TwoVariables
public import Papers.arxiv_1907_01672.ObservableCausalSystem

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Canonical Two-Variable Causal Models on the Square Space

This module formalizes the canonical square-space construction `([0,1]^2, \mathcal{B}_2, \mu_2)`
and every concrete two-variable geometric example, numerical probability and expectation
calculation, randomization model, and observable causal system from Sections 2, 3, and 5.4 of
Irineo Cabreros and John D. Storey, *"Causal models on probability spaces"*
(`arXiv:1907.01672v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_01672.SquareSpace`, `Papers.arxiv_1907_01672.squareMeasure`:
  the unit square probability space `([0,1]^2, \mathcal{B}_2, \mu_2)` equipped with two-dimensional
  Lebesgue measure.
* `Papers.arxiv_1907_01672.upperHalf`, `Papers.arxiv_1907_01672.leftHalf`,
  `Papers.arxiv_1907_01672.lowerRightQuad`, `Papers.arxiv_1907_01672.upperRightTriangle`:
  canonical geometric events on `SquareSpace` with exact Lebesgue area calculations.
* `Papers.arxiv_1907_01672.squareX`, `Papers.arxiv_1907_01672.squareY`,
  `Papers.arxiv_1907_01672.squareProdY`: binary random variables on `SquareSpace`, including
  marginal laws, dependence of `(squareX, squareY)` with `AOE = 1 / 2`, and independence of
  `(squareX, squareProdY)`.
* `Papers.arxiv_1907_01672.tildeY₀`, `Papers.arxiv_1907_01672.tildeY₁`,
  `Papers.arxiv_1907_01672.barY₀`, `Papers.arxiv_1907_01672.barY₁`,
  `Papers.arxiv_1907_01672.checkY₀`, `Papers.arxiv_1907_01672.checkY₁`: three distinct
  potential-outcome pairs consistent with `(squareX, squareY)`, demonstrating non-causality
  (`ACE = 0`), confounding with sign reversal (`ACE = -1 / 4` vs. `AOE = 1 / 2`), and causality
  with `ACE = 0` and identical marginal potential-outcome laws.
* `Papers.arxiv_1907_01672.unitCoinRV`, `Papers.arxiv_1907_01672.tildeRand`,
  `Papers.arxiv_1907_01672.barRand`, `Papers.arxiv_1907_01672.checkRand`: experimental
  randomizations on `[0,1]^2 × [0,1]` recovering `AOE = ACE` and `P_{Y_x} = P_{Ỹ | X̃ = x}`.
* `Papers.arxiv_1907_01672.squareObs`, `Papers.arxiv_1907_01672.mkSquareOCS`,
  `Papers.arxiv_1907_01672.tildeOCS`, `Papers.arxiv_1907_01672.barOCS`,
  `Papers.arxiv_1907_01672.checkOCS`: two-variable observable causal systems on `SquareSpace`,
  set-causality classification, complete and partial identified regions, and full contraction
  recovery.

## Source correspondence

* Section 2 (`sec:review`, Figures `fig:rv`, `fig:mult`, `fig:prod_space`): `SquareSpace`,
  `squareMeasure`, `upperHalf`, `leftHalf`, `upperRightTriangle`, `squareX`, `squareY`,
  `squareProdY`, `not_indepFun_squareX_squareY`, `indepFun_squareX_squareProdY`.
* Sections 3.1–3.3 (`sec:smoking_lung`, `sec:potential_outcomes`, `sec:causal_effects`, Figure
  `fig:tilde_bar_check`): `avgObservedEffect_squareX_squareY`, `tildeY₀`, `tildeY₁`, `barY₀`,
  `barY₁`, `checkY₀`, `checkY₁`, `switchedOutcome_tilde`, `switchedOutcome_bar`,
  `switchedOutcome_check`, `not_isCausal_tilde`, `isCausal_bar`, `isCausal_check`,
  `probLaw_checkY₀_eq_checkY₁`.
* Section 3.4 (`sec:randomization`, Figure `fig:randomization`): `unitCoinRV`,
  `squareUnitRandomization`, `tildeRand`, `barRand`, `checkRand`.
* Section 5.4 (`sec:detailed_example`, Figures `fig:completes`, `fig:partial`): `squareObs`,
  `mkSquareOCS`, `tildeOCS`, `barOCS`, `checkOCS`, `identifiedSet` characterizations on
  `Set.univ`, `{0}`, and `{1}`.

## Formalization Notes

None in Sections 2, 3, or 5.4.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_1907_01672

/-! ### Section 1: Canonical Square Space and Planar Regions -/

section SquareGeometry

/-- The canonical square sample space `[0,1]^2` modeled as `unitInterval × unitInterval`. -/
abbrev SquareSpace : Type := unitInterval × unitInterval

/-- The two-dimensional Lebesgue probability measure `μ₂` on `SquareSpace`. -/
noncomputable def squareMeasure : Measure SquareSpace :=
  (volume : Measure unitInterval).prod (volume : Measure unitInterval)

/-- Unfolding identity for `squareMeasure`. -/
theorem squareMeasure_def :
    squareMeasure = (volume : Measure unitInterval).prod (volume : Measure unitInterval) := rfl

/-- `squareMeasure` is a probability measure on `SquareSpace`. -/
instance instIsProbabilityMeasureSquareMeasure : IsProbabilityMeasure squareMeasure := by
  rw [squareMeasure_def]; infer_instance

/-- The upper half `[0,1] × [1/2, 1]` of `SquareSpace`, forming the `1`-fiber of `squareX`. -/
def upperHalf : Set SquareSpace := {ω | (1 / 2 : ℝ) ≤ (ω.2 : ℝ)}

/-- Unfolding identity for `upperHalf`. -/
theorem upperHalf_def : upperHalf = {ω : SquareSpace | (1 / 2 : ℝ) ≤ (ω.2 : ℝ)} := rfl

/-- Membership characterization for `upperHalf`. -/
theorem mem_upperHalf_iff {ω : SquareSpace} : ω ∈ upperHalf ↔ (1 / 2 : ℝ) ≤ (ω.2 : ℝ) :=
  Iff.rfl

/-- The upper half of `SquareSpace` is measurable. -/
theorem measurableSet_upperHalf : MeasurableSet upperHalf :=
  measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_snd)

/-- The left half `[0, 1/2) × [0,1]` of `SquareSpace`, forming the `1`-fiber of `squareProdY`. -/
def leftHalf : Set SquareSpace := {ω | (ω.1 : ℝ) < 1 / 2}

/-- Unfolding identity for `leftHalf`. -/
theorem leftHalf_def : leftHalf = {ω : SquareSpace | (ω.1 : ℝ) < 1 / 2} := rfl

/-- Membership characterization for `leftHalf`. -/
theorem mem_leftHalf_iff {ω : SquareSpace} : ω ∈ leftHalf ↔ (ω.1 : ℝ) < 1 / 2 := Iff.rfl

/-- The left half of `SquareSpace` is measurable. -/
theorem measurableSet_leftHalf : MeasurableSet leftHalf :=
  measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const

/-- The lower-right quadrant `[1/2, 1] × [0, 1/2)` of `SquareSpace`. -/
def lowerRightQuad : Set SquareSpace :=
  {ω | (ω.2 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ (ω.1 : ℝ)}

/-- Unfolding identity for `lowerRightQuad`. -/
theorem lowerRightQuad_def :
    lowerRightQuad = {ω : SquareSpace | (ω.2 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ (ω.1 : ℝ)} := rfl

/-- Membership characterization for `lowerRightQuad`. -/
theorem mem_lowerRightQuad_iff {ω : SquareSpace} :
    ω ∈ lowerRightQuad ↔ (ω.2 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ (ω.1 : ℝ) := Iff.rfl

/-- The lower-right quadrant of `SquareSpace` is measurable. -/
theorem measurableSet_lowerRightQuad : MeasurableSet lowerRightQuad :=
  (measurableSet_lt (measurable_subtype_coe.comp measurable_snd) measurable_const).inter
    (measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst))

/-- The upper-right triangle `{ω | 1 ≤ ω.1 + ω.2}` in `SquareSpace` with vertices
`(0, 1)`, `(1, 1)`, and `(1, 0)`. -/
def upperRightTriangle : Set SquareSpace := {ω | 1 ≤ (ω.1 : ℝ) + (ω.2 : ℝ)}

/-- Unfolding identity for `upperRightTriangle`. -/
theorem upperRightTriangle_def :
    upperRightTriangle = {ω : SquareSpace | 1 ≤ (ω.1 : ℝ) + (ω.2 : ℝ)} := rfl

/-- Membership characterization for `upperRightTriangle`. -/
theorem mem_upperRightTriangle_iff {ω : SquareSpace} :
    ω ∈ upperRightTriangle ↔ 1 ≤ (ω.1 : ℝ) + (ω.2 : ℝ) := Iff.rfl

/-- The upper-right triangle of `SquareSpace` is measurable. -/
theorem measurableSet_upperRightTriangle : MeasurableSet upperRightTriangle :=
  measurableSet_le measurable_const
    ((measurable_subtype_coe.comp measurable_fst).add
      (measurable_subtype_coe.comp measurable_snd))

private theorem lintegral_Ici_coe_eq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫⁻ v : unitInterval in {v : unitInterval | a ≤ (v : ℝ)},
        ENNReal.ofReal (v : ℝ) ∂volume) =
      ENNReal.ofReal ((1 - a ^ 2) / 2) := by
  have hsub_eq : {v : unitInterval | a ≤ (v : ℝ)} = Subtype.val ⁻¹' Set.Ici a := rfl
  have hint_unit : Integrable (fun v : unitInterval ↦ (v : ℝ))
      ((volume : Measure unitInterval).restrict {v : unitInterval | a ≤ (v : ℝ)}) := by
    refine Integrable.of_mem_Icc 0 1 (measurable_subtype_coe.aemeasurable) ?_
    exact ae_of_all _ fun v ↦ ⟨unitInterval.nonneg v, unitInterval.le_one v⟩
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_unit
    (ae_of_all _ fun v ↦ unitInterval.nonneg v)]
  congr 1
  rw [hsub_eq, unitInterval.measurePreserving_coe.setIntegral_preimage_emb
    unitInterval.measurableEmbedding_coe (fun x : ℝ ↦ x) (Set.Ici a)]
  have hset : unitInterval ∩ Set.Ici a = Set.Icc a 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
    exact ⟨fun ⟨⟨_, hx1⟩, hxa⟩ ↦ ⟨hxa, hx1⟩, fun ⟨hxa, hx1⟩ ↦ ⟨⟨ha0.trans hxa, hx1⟩, hxa⟩⟩
  rw [Measure.restrict_restrict measurableSet_Ici, Set.inter_comm, hset,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha1]
  have hderiv : ∀ x ∈ Set.uIcc a 1, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := fun x _ ↦ by
    convert HasDerivAt.mul_const (hasDerivAt_pow 2 x) (2⁻¹ : ℝ) using 1
    · ext t; ring
    · ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable a 1)]
  ring

private theorem squareMeasure_real_compl_of_half {A : Set SquareSpace}
    (hA : MeasurableSet A) (hm : squareMeasure.real A = 1 / 2) :
    squareMeasure.real Aᶜ = 1 / 2 := by
  have h := measureReal_add_measureReal_compl₀ (μ := squareMeasure) hA.nullMeasurableSet
  have huniv : squareMeasure.real Set.univ = 1 := by simp [Measure.real]
  rw [hm, huniv] at h; linarith

private theorem squareMeasure_real_inter_compl_add {A B : Set SquareSpace}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    squareMeasure.real (A ∩ B) + squareMeasure.real (Aᶜ ∩ B) = squareMeasure.real B := by
  have hdisj : Disjoint (A ∩ B) (Aᶜ ∩ B) := by
    rw [Set.disjoint_left]; exact fun _ h1 h2 ↦ h2.1 h1.1
  have hunion : (A ∩ B) ∪ (Aᶜ ∩ B) = B := by
    ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  rw [← measureReal_union hdisj (hA.compl.inter hB), hunion]

private theorem squareMeasure_upperHalf :
    squareMeasure upperHalf = ENNReal.ofReal (1 / 2) := by
  let halfI : unitInterval := ⟨1 / 2, by norm_num⟩
  have hprod : upperHalf = Set.univ ×ˢ Set.Ici halfI := by
    ext ⟨u, v⟩; simp [mem_upperHalf_iff, halfI, ← Subtype.coe_le_coe]
  rw [squareMeasure_def, hprod, Measure.prod_prod, measure_univ, one_mul,
    unitInterval.volume_Ici]
  norm_num [halfI]

/-- Area of `upperHalf` in `SquareSpace` is `1 / 2`. -/
theorem squareMeasure_real_upperHalf : squareMeasure.real upperHalf = 1 / 2 := by
  rw [Measure.real, squareMeasure_upperHalf, ENNReal.toReal_ofReal (by norm_num)]

/-- Area of `upperHalfᶜ` in `SquareSpace` is `1 / 2`. -/
theorem squareMeasure_real_upperHalf_compl : squareMeasure.real upperHalfᶜ = 1 / 2 :=
  squareMeasure_real_compl_of_half measurableSet_upperHalf squareMeasure_real_upperHalf

private theorem squareMeasure_leftHalf :
    squareMeasure leftHalf = ENNReal.ofReal (1 / 2) := by
  let halfI : unitInterval := ⟨1 / 2, by norm_num⟩
  have hprod : leftHalf = Set.Iio halfI ×ˢ Set.univ := by
    ext ⟨u, v⟩; simp [mem_leftHalf_iff, halfI, ← Subtype.coe_lt_coe]
  rw [squareMeasure_def, hprod, Measure.prod_prod, measure_univ, mul_one,
    unitInterval.volume_Iio]

/-- Area of `leftHalf` in `SquareSpace` is `1 / 2`. -/
theorem squareMeasure_real_leftHalf : squareMeasure.real leftHalf = 1 / 2 := by
  rw [Measure.real, squareMeasure_leftHalf, ENNReal.toReal_ofReal (by norm_num)]

/-- Area of `leftHalfᶜ` in `SquareSpace` is `1 / 2`. -/
theorem squareMeasure_real_leftHalf_compl : squareMeasure.real leftHalfᶜ = 1 / 2 :=
  squareMeasure_real_compl_of_half measurableSet_leftHalf squareMeasure_real_leftHalf

private theorem squareMeasure_lowerRightQuad :
    squareMeasure lowerRightQuad = ENNReal.ofReal (1 / 4) := by
  let halfI : unitInterval := ⟨1 / 2, by norm_num⟩
  have hprod : lowerRightQuad = Set.Ici halfI ×ˢ Set.Iio halfI := by
    ext ⟨u, v⟩
    simp only [mem_lowerRightQuad_iff, Set.mem_prod, Set.mem_Ici, Set.mem_Iio,
      ← Subtype.coe_le_coe, ← Subtype.coe_lt_coe, halfI]
    exact and_comm
  rw [squareMeasure_def, hprod, Measure.prod_prod, unitInterval.volume_Ici,
    unitInterval.volume_Iio, ← ENNReal.ofReal_mul (by norm_num [halfI])]
  norm_num [halfI]

/-- Area of `lowerRightQuad` in `SquareSpace` is `1 / 4`. -/
theorem squareMeasure_real_lowerRightQuad : squareMeasure.real lowerRightQuad = 1 / 4 := by
  rw [Measure.real, squareMeasure_lowerRightQuad, ENNReal.toReal_ofReal (by norm_num)]

private theorem squareMeasure_upperRightTriangle :
    squareMeasure upperRightTriangle = ENNReal.ofReal (1 / 2) := by
  rw [squareMeasure_def, Measure.prod_apply_symm measurableSet_upperRightTriangle]
  have hfiber : ∀ v : unitInterval,
      (volume : Measure unitInterval) ((fun u : unitInterval ↦ (u, v)) ⁻¹' upperRightTriangle) =
        ENNReal.ofReal (v : ℝ) := fun v ↦ by
    have hpre : (fun u : unitInterval ↦ (u, v)) ⁻¹' upperRightTriangle =
        Set.Ici (unitInterval.symm v) := by
      ext u; simp only [Set.mem_preimage, mem_upperRightTriangle_iff, Set.mem_Ici,
        ← Subtype.coe_le_coe, unitInterval.coe_symm_eq]
      constructor <;> intro h <;> linarith
    rw [hpre, unitInterval.volume_Ici, unitInterval.coe_symm_eq]; simp
  simp_rw [hfiber]
  have hlin := lintegral_Ici_coe_eq (a := 0) le_rfl zero_le_one
  have huniv : {v : unitInterval | (0 : ℝ) ≤ (v : ℝ)} = Set.univ := by
    ext v; simp [unitInterval.nonneg v]
  rw [huniv, Measure.restrict_univ] at hlin
  simpa using hlin

/-- Area of `upperRightTriangle` in `SquareSpace` is `1 / 2`. -/
theorem squareMeasure_real_upperRightTriangle :
    squareMeasure.real upperRightTriangle = 1 / 2 := by
  rw [Measure.real, squareMeasure_upperRightTriangle, ENNReal.toReal_ofReal (by norm_num)]

/-- Area of `upperRightTriangleᶜ` in `SquareSpace` is `1 / 2`. -/
theorem squareMeasure_real_upperRightTriangle_compl :
    squareMeasure.real upperRightTriangleᶜ = 1 / 2 :=
  squareMeasure_real_compl_of_half measurableSet_upperRightTriangle
    squareMeasure_real_upperRightTriangle

private theorem squareMeasure_upperHalf_inter_upperRightTriangle :
    squareMeasure (upperHalf ∩ upperRightTriangle) = ENNReal.ofReal (3 / 8) := by
  rw [squareMeasure_def,
    Measure.prod_apply_symm (measurableSet_upperHalf.inter measurableSet_upperRightTriangle)]
  have hfiber : ∀ v : unitInterval,
      (volume : Measure unitInterval)
          ((fun u : unitInterval ↦ (u, v)) ⁻¹' (upperHalf ∩ upperRightTriangle)) =
        ({v : unitInterval | (1 / 2 : ℝ) ≤ (v : ℝ)} : Set unitInterval).indicator
          (fun v ↦ ENNReal.ofReal (v : ℝ)) v := by
    intro v
    by_cases hv : (1 / 2 : ℝ) ≤ (v : ℝ)
    · have hpre : (fun u : unitInterval ↦ (u, v)) ⁻¹' (upperHalf ∩ upperRightTriangle) =
          Set.Ici (unitInterval.symm v) := by
        ext u; simp only [Set.mem_preimage, Set.mem_inter_iff, mem_upperHalf_iff,
          mem_upperRightTriangle_iff, Set.mem_Ici, ← Subtype.coe_le_coe,
          unitInterval.coe_symm_eq]
        exact ⟨fun ⟨_, h⟩ ↦ by linarith, fun hu ↦ ⟨hv, by linarith⟩⟩
      rw [hpre, Set.indicator_of_mem hv, unitInterval.volume_Ici, unitInterval.coe_symm_eq]; simp
    · have hpre :
          (fun u : unitInterval ↦ (u, v)) ⁻¹' (upperHalf ∩ upperRightTriangle) = ∅ := by
        ext u; simp only [Set.mem_preimage, Set.mem_inter_iff, mem_upperHalf_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hv' _ ↦ hv hv'
      rw [hpre, Set.indicator_of_notMem hv, measure_empty]
  simp_rw [hfiber]
  rw [lintegral_indicator (measurableSet_le measurable_const measurable_subtype_coe)]
  have hlin := lintegral_Ici_coe_eq (a := 1 / 2) (by norm_num) (by norm_num)
  norm_num at hlin ⊢; exact hlin

/-- Area of `upperHalf ∩ upperRightTriangle` in `SquareSpace` is `3 / 8`. -/
theorem squareMeasure_real_upperHalf_inter_upperRightTriangle :
    squareMeasure.real (upperHalf ∩ upperRightTriangle) = 3 / 8 := by
  rw [Measure.real, squareMeasure_upperHalf_inter_upperRightTriangle,
    ENNReal.toReal_ofReal (by norm_num)]

/-- Area of `upperHalfᶜ ∩ upperRightTriangle` in `SquareSpace` is `1 / 8`. -/
theorem squareMeasure_real_upperHalf_compl_inter_upperRightTriangle :
    squareMeasure.real (upperHalfᶜ ∩ upperRightTriangle) = 1 / 8 := by
  have h := squareMeasure_real_inter_compl_add measurableSet_upperHalf
    measurableSet_upperRightTriangle
  rw [squareMeasure_real_upperHalf_inter_upperRightTriangle,
    squareMeasure_real_upperRightTriangle] at h
  linarith

/-- Area of `upperHalf ∩ upperRightTriangleᶜ` in `SquareSpace` is `1 / 8`. -/
theorem squareMeasure_real_upperHalf_inter_upperRightTriangle_compl :
    squareMeasure.real (upperHalf ∩ upperRightTriangleᶜ) = 1 / 8 := by
  have h := squareMeasure_real_inter_compl_add measurableSet_upperRightTriangle
    measurableSet_upperHalf
  rw [Set.inter_comm, Set.inter_comm upperRightTriangleᶜ,
    squareMeasure_real_upperHalf_inter_upperRightTriangle, squareMeasure_real_upperHalf] at h
  linarith

/-- Area of `upperHalfᶜ ∩ upperRightTriangleᶜ` in `SquareSpace` is `3 / 8`. -/
theorem squareMeasure_real_upperHalf_compl_inter_upperRightTriangle_compl :
    squareMeasure.real (upperHalfᶜ ∩ upperRightTriangleᶜ) = 3 / 8 := by
  have h := squareMeasure_real_inter_compl_add measurableSet_upperRightTriangle
    measurableSet_upperHalf.compl
  rw [Set.inter_comm upperRightTriangle, Set.inter_comm upperRightTriangleᶜ,
    squareMeasure_real_upperHalf_compl_inter_upperRightTriangle,
    squareMeasure_real_upperHalf_compl] at h
  linarith

/-- Area of `upperHalf ∪ upperRightTriangle` in `SquareSpace` is `5 / 8`. -/
theorem squareMeasure_real_upperHalf_union_upperRightTriangle :
    squareMeasure.real (upperHalf ∪ upperRightTriangle) = 5 / 8 := by
  have hdisj : Disjoint upperHalf (upperHalfᶜ ∩ upperRightTriangle) := by
    rw [Set.disjoint_left]; exact fun _ h1 h2 ↦ h2.1 h1
  have hunion : upperHalf ∪ (upperHalfᶜ ∩ upperRightTriangle) = upperHalf ∪ upperRightTriangle := by
    ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  rw [← hunion, measureReal_union hdisj
      (measurableSet_upperHalf.compl.inter measurableSet_upperRightTriangle),
    squareMeasure_real_upperHalf, squareMeasure_real_upperHalf_compl_inter_upperRightTriangle]
  norm_num

/-- Area of `(upperHalf ∩ upperRightTriangle) ∪ lowerRightQuad` in `SquareSpace` is `5 / 8`. -/
theorem squareMeasure_real_upperHalf_inter_upperRightTriangle_union_lowerRightQuad :
    squareMeasure.real ((upperHalf ∩ upperRightTriangle) ∪ lowerRightQuad) = 5 / 8 := by
  have hdisj : Disjoint (upperHalf ∩ upperRightTriangle) lowerRightQuad := by
    rw [Set.disjoint_left]; intro ω h1 h2
    simp only [Set.mem_inter_iff, mem_upperHalf_iff, mem_lowerRightQuad_iff] at h1 h2
    linarith [h1.1, h2.1]
  rw [measureReal_union hdisj measurableSet_lowerRightQuad,
    squareMeasure_real_upperHalf_inter_upperRightTriangle, squareMeasure_real_lowerRightQuad]
  norm_num

end SquareGeometry

/-! ### Section 2: Binary Random Variables, Dependence, Independence, and AOE -/

section ObservedVariables

private theorem isBinaryRV_indicator_one {α : Type*} (S : Set α) :
    IsBinaryRV (S.indicator 1) := fun ω ↦ by
  by_cases h : ω ∈ S
  · exact Or.inr (Set.indicator_of_mem h _)
  · exact Or.inl (Set.indicator_of_notMem h _)

private theorem indicator_one_preimage_one {α : Type*} (S : Set α) :
    (S.indicator (1 : α → ℝ)) ⁻¹' {1} = S := by
  ext ω; by_cases h : ω ∈ S <;> simp [h]

private theorem indicator_one_preimage_zero {α : Type*} (S : Set α) :
    (S.indicator (1 : α → ℝ)) ⁻¹' {0} = Sᶜ := by
  ext ω; by_cases h : ω ∈ S <;> simp [h]

/-- Binary random variable `X` on `SquareSpace`, equal to `1` on `upperHalf` and `0` on
`upperHalfᶜ`. -/
noncomputable def squareX : SquareSpace → ℝ := upperHalf.indicator 1

/-- Unfolding identity for `squareX`. -/
theorem squareX_def : squareX = upperHalf.indicator 1 := rfl

/-- `squareX` is measurable on `SquareSpace`. -/
theorem measurable_squareX : Measurable squareX :=
  measurable_const.indicator measurableSet_upperHalf

/-- `squareX` takes values exclusively in `{0, 1}`. -/
theorem isBinaryRV_squareX : IsBinaryRV squareX := isBinaryRV_indicator_one upperHalf

/-- The `1`-fiber of `squareX` is `upperHalf`. -/
@[simp, grind =]
theorem squareX_preimage_one : squareX ⁻¹' {1} = upperHalf :=
  indicator_one_preimage_one upperHalf

/-- The `0`-fiber of `squareX` is `upperHalfᶜ`. -/
@[simp, grind =]
theorem squareX_preimage_zero : squareX ⁻¹' {0} = upperHalfᶜ :=
  indicator_one_preimage_zero upperHalf

/-- Binary random variable `Y` on `SquareSpace`, equal to `1` on `upperRightTriangle` and `0`
elsewhere. -/
noncomputable def squareY : SquareSpace → ℝ := upperRightTriangle.indicator 1

/-- Unfolding identity for `squareY`. -/
theorem squareY_def : squareY = upperRightTriangle.indicator 1 := rfl

/-- `squareY` is measurable on `SquareSpace`. -/
theorem measurable_squareY : Measurable squareY :=
  measurable_const.indicator measurableSet_upperRightTriangle

/-- `squareY` takes values exclusively in `{0, 1}`. -/
theorem isBinaryRV_squareY : IsBinaryRV squareY := isBinaryRV_indicator_one upperRightTriangle

/-- The `1`-fiber of `squareY` is `upperRightTriangle`. -/
@[simp, grind =]
theorem squareY_preimage_one : squareY ⁻¹' {1} = upperRightTriangle :=
  indicator_one_preimage_one upperRightTriangle

/-- The `0`-fiber of `squareY` is `upperRightTriangleᶜ`. -/
@[simp, grind =]
theorem squareY_preimage_zero : squareY ⁻¹' {0} = upperRightTriangleᶜ :=
  indicator_one_preimage_zero upperRightTriangle

/-- Binary random variable on `SquareSpace` depending only on the horizontal coordinate, equal to
`1` on `leftHalf` and `0` elsewhere. -/
noncomputable def squareProdY : SquareSpace → ℝ := leftHalf.indicator 1

/-- Unfolding identity for `squareProdY`. -/
theorem squareProdY_def : squareProdY = leftHalf.indicator 1 := rfl

/-- `squareProdY` is measurable on `SquareSpace`. -/
theorem measurable_squareProdY : Measurable squareProdY :=
  measurable_const.indicator measurableSet_leftHalf

/-- `squareProdY` takes values exclusively in `{0, 1}`. -/
theorem isBinaryRV_squareProdY : IsBinaryRV squareProdY := isBinaryRV_indicator_one leftHalf

/-- The `1`-fiber of `squareProdY` is `leftHalf`. -/
@[simp, grind =]
theorem squareProdY_preimage_one : squareProdY ⁻¹' {1} = leftHalf :=
  indicator_one_preimage_one leftHalf

/-- The `0`-fiber of `squareProdY` is `leftHalfᶜ`. -/
@[simp, grind =]
theorem squareProdY_preimage_zero : squareProdY ⁻¹' {0} = leftHalfᶜ :=
  indicator_one_preimage_zero leftHalf

/-- Under `squareMeasure`, `squareX` assigns probability `1 / 2` to `0`. -/
theorem probLaw_squareX_real_zero : (probLaw squareMeasure squareX).real {0} = 1 / 2 := by
  rw [probLaw_real_apply measurable_squareX (measurableSet_singleton 0), squareX_preimage_zero,
    squareMeasure_real_upperHalf_compl]

/-- Under `squareMeasure`, `squareX` assigns probability `1 / 2` to `1`. -/
theorem probLaw_squareX_real_one : (probLaw squareMeasure squareX).real {1} = 1 / 2 := by
  rw [probLaw_real_apply measurable_squareX (measurableSet_singleton 1), squareX_preimage_one,
    squareMeasure_real_upperHalf]

/-- Under `squareMeasure`, `squareY` assigns probability `1 / 2` to `0`. -/
theorem probLaw_squareY_real_zero : (probLaw squareMeasure squareY).real {0} = 1 / 2 := by
  rw [probLaw_real_apply measurable_squareY (measurableSet_singleton 0), squareY_preimage_zero,
    squareMeasure_real_upperRightTriangle_compl]

/-- Under `squareMeasure`, `squareY` assigns probability `1 / 2` to `1`. -/
theorem probLaw_squareY_real_one : (probLaw squareMeasure squareY).real {1} = 1 / 2 := by
  rw [probLaw_real_apply measurable_squareY (measurableSet_singleton 1), squareY_preimage_one,
    squareMeasure_real_upperRightTriangle]

/-- Under `squareMeasure`, `squareProdY` assigns probability `1 / 2` to `0`. -/
theorem probLaw_squareProdY_real_zero :
    (probLaw squareMeasure squareProdY).real {0} = 1 / 2 := by
  rw [probLaw_real_apply measurable_squareProdY (measurableSet_singleton 0),
    squareProdY_preimage_zero, squareMeasure_real_leftHalf_compl]

/-- Under `squareMeasure`, `squareProdY` assigns probability `1 / 2` to `1`. -/
theorem probLaw_squareProdY_real_one :
    (probLaw squareMeasure squareProdY).real {1} = 1 / 2 := by
  rw [probLaw_real_apply measurable_squareProdY (measurableSet_singleton 1),
    squareProdY_preimage_one, squareMeasure_real_leftHalf]

/-- The random variables `squareX` and `squareY` are dependent under `squareMeasure`. -/
theorem not_indepFun_squareX_squareY :
    ¬ ProbabilityTheory.IndepFun squareX squareY squareMeasure := by
  rw [indepFun_iff_jointProbLaw_prod measurable_squareX measurable_squareY]
  intro hrect
  have h11 := hrect {1} {1} (measurableSet_singleton 1) (measurableSet_singleton 1)
  rw [jointProbLaw_prod_apply measurable_squareX measurable_squareY
      (measurableSet_singleton 1) (measurableSet_singleton 1),
    probLaw_apply measurable_squareX (measurableSet_singleton 1),
    probLaw_apply measurable_squareY (measurableSet_singleton 1),
    squareX_preimage_one, squareY_preimage_one,
    squareMeasure_upperHalf_inter_upperRightTriangle,
    squareMeasure_upperHalf, squareMeasure_upperRightTriangle] at h11
  have hreal := congr_arg ENNReal.toReal h11
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)] at hreal
  norm_num at hreal

/-- The product-coordinate binary random variables `squareX` and `squareProdY` are independent
under `squareMeasure`. -/
theorem indepFun_squareX_squareProdY :
    ProbabilityTheory.IndepFun squareX squareProdY squareMeasure := by
  let sx : Set unitInterval := {v : unitInterval | (1 / 2 : ℝ) ≤ (v : ℝ)}
  let sy : Set unitInterval := {u : unitInterval | (u : ℝ) < 1 / 2}
  let fx : unitInterval → ℝ := sx.indicator 1
  let fy : unitInterval → ℝ := sy.indicator 1
  have hfx : Measurable fx :=
    measurable_const.indicator (measurableSet_le measurable_const measurable_subtype_coe)
  have hfy : Measurable fy :=
    measurable_const.indicator (measurableSet_lt measurable_subtype_coe measurable_const)
  have hx_eq : squareX = fun ω : SquareSpace ↦ fx ω.2 := by
    ext ω; rw [squareX_def]; dsimp only [fx]
    by_cases h : (1 / 2 : ℝ) ≤ (ω.2 : ℝ)
    · rw [Set.indicator_of_mem (h : ω ∈ upperHalf), Set.indicator_of_mem (h : ω.2 ∈ sx)]; rfl
    · rw [Set.indicator_of_notMem (h : ω ∉ upperHalf), Set.indicator_of_notMem (h : ω.2 ∉ sx)]
  have hy_eq : squareProdY = fun ω : SquareSpace ↦ fy ω.1 := by
    ext ω; rw [squareProdY_def]; dsimp only [fy]
    by_cases h : (ω.1 : ℝ) < 1 / 2
    · rw [Set.indicator_of_mem (h : ω ∈ leftHalf), Set.indicator_of_mem (h : ω.1 ∈ sy)]; rfl
    · rw [Set.indicator_of_notMem (h : ω ∉ leftHalf), Set.indicator_of_notMem (h : ω.1 ∉ sy)]
  rw [hx_eq, hy_eq, squareMeasure_def]
  exact (indepFun_fst_snd_prod (volume : Measure unitInterval) (volume : Measure unitInterval)
    hfy hfx).symm

private theorem squareMeasure_squareX_one_ne_zero :
    squareMeasure (squareX ⁻¹' {1}) ≠ 0 := by
  rw [squareX_preimage_one, squareMeasure_upperHalf]
  exact ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)

private theorem squareMeasure_squareX_zero_ne_zero :
    squareMeasure (squareX ⁻¹' {0}) ≠ 0 := by
  intro h0
  have hreal : squareMeasure.real (squareX ⁻¹' {0}) = 0 := by
    rw [Measure.real, h0, ENNReal.toReal_zero]
  rw [squareX_preimage_zero, squareMeasure_real_upperHalf_compl] at hreal
  norm_num at hreal

/-- Conditional expectation `𝔼[squareY | squareX = 1]` on `SquareSpace` equals `3 / 4`. -/
theorem integral_cond_squareX_one_squareY :
    ∫ ω, squareY ω ∂(squareMeasure[|squareX ⁻¹' {1}]) = 3 / 4 := by
  let _ : IsProbabilityMeasure (squareMeasure[|squareX ⁻¹' {1}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure squareMeasure_squareX_one_ne_zero
  rw [isBinaryRV_squareY.integral_eq_measureReal_one measurable_squareY,
    ← map_measureReal_apply measurable_squareY (measurableSet_singleton 1), ← condProbLaw_def,
    condProbLaw_real_singleton (measurable_squareX (measurableSet_singleton 1))
      squareMeasure_squareX_one_ne_zero measurable_squareY (measurableSet_singleton 1),
    squareX_preimage_one, squareY_preimage_one,
    squareMeasure_real_upperHalf_inter_upperRightTriangle, squareMeasure_real_upperHalf]
  norm_num

/-- Conditional expectation `𝔼[squareY | squareX = 0]` on `SquareSpace` equals `1 / 4`. -/
theorem integral_cond_squareX_zero_squareY :
    ∫ ω, squareY ω ∂(squareMeasure[|squareX ⁻¹' {0}]) = 1 / 4 := by
  let _ : IsProbabilityMeasure (squareMeasure[|squareX ⁻¹' {0}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure squareMeasure_squareX_zero_ne_zero
  rw [isBinaryRV_squareY.integral_eq_measureReal_one measurable_squareY,
    ← map_measureReal_apply measurable_squareY (measurableSet_singleton 1), ← condProbLaw_def,
    condProbLaw_real_singleton (measurable_squareX (measurableSet_singleton 0))
      squareMeasure_squareX_zero_ne_zero measurable_squareY (measurableSet_singleton 1),
    squareX_preimage_zero, squareY_preimage_one,
    squareMeasure_real_upperHalf_compl_inter_upperRightTriangle,
    squareMeasure_real_upperHalf_compl]
  norm_num

/-- The Average Observed Effect of `squareX` on `squareY` under `squareMeasure` equals `1 / 2`. -/
theorem avgObservedEffect_squareX_squareY :
    avgObservedEffect squareMeasure squareX squareY = 1 / 2 := by
  rw [avgObservedEffect_def, integral_cond_squareX_one_squareY,
    integral_cond_squareX_zero_squareY]
  norm_num

end ObservedVariables

/-! ### Section 3: Three Consistent Potential-Outcome Pairs on `SquareSpace` -/

section PotentialOutcomeExamples

private theorem probLaw_eq_of_isBinaryRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y₁ Y₂ : Ω → ℝ}
    (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hbin₁ : IsBinaryRV Y₁) (hbin₂ : IsBinaryRV Y₂)
    (h1 : P.real (Y₁ ⁻¹' {1}) = P.real (Y₂ ⁻¹' {1})) :
    probLaw P Y₁ = probLaw P Y₂ := by
  have h1_enn : P (Y₁ ⁻¹' {1}) = P (Y₂ ⁻¹' {1}) :=
    (measureReal_eq_measureReal_iff (measure_ne_top P _) (measure_ne_top P _)).mp h1
  have h0_real : P.real (Y₁ ⁻¹' {0}) = P.real (Y₂ ⁻¹' {0}) := by
    have hs1 := hbin₁.measureReal_zero_add_one (P := P) hY₁
    have hs2 := hbin₂.measureReal_zero_add_one (P := P) hY₂
    linarith
  have h0_enn : P (Y₁ ⁻¹' {0}) = P (Y₂ ⁻¹' {0}) :=
    (measureReal_eq_measureReal_iff (measure_ne_top P _) (measure_ne_top P _)).mp h0_real
  ext B hB
  rw [probLaw_apply hY₁ hB, probLaw_apply hY₂ hB]
  by_cases h0B : (0 : ℝ) ∈ B <;> by_cases h1B : (1 : ℝ) ∈ B
  · have hu : ∀ {Y : Ω → ℝ}, IsBinaryRV Y → Y ⁻¹' B = Y ⁻¹' {0} ∪ Y ⁻¹' {1} := fun hb ↦ by
      ext ω; rcases hb ω with h | h <;> simp [h, h0B, h1B]
    have hd : ∀ {Y : Ω → ℝ}, Disjoint (Y ⁻¹' {0}) (Y ⁻¹' {1}) := fun {Y} ↦ by
      rw [Set.disjoint_left]; intro ω h0 h1; exact zero_ne_one (h0.symm.trans h1)
    rw [hu hbin₁, hu hbin₂, measure_union hd (hY₁ (measurableSet_singleton 1)),
      measure_union hd (hY₂ (measurableSet_singleton 1)), h0_enn, h1_enn]
  · have hu : ∀ {Y : Ω → ℝ}, IsBinaryRV Y → Y ⁻¹' B = Y ⁻¹' {0} := fun hb ↦ by
      ext ω; rcases hb ω with h | h <;> simp [h, h0B, h1B]
    rw [hu hbin₁, hu hbin₂, h0_enn]
  · have hu : ∀ {Y : Ω → ℝ}, IsBinaryRV Y → Y ⁻¹' B = Y ⁻¹' {1} := fun hb ↦ by
      ext ω; rcases hb ω with h | h <;> simp [h, h0B, h1B]
    rw [hu hbin₁, hu hbin₂, h1_enn]
  · have hu : ∀ {Y : Ω → ℝ}, IsBinaryRV Y → Y ⁻¹' B = ∅ := fun hb ↦ by
      ext ω; rcases hb ω with h | h <;> simp [h, h0B, h1B]
    rw [hu hbin₁, hu hbin₂]

/-- First consistent control potential outcome `Ỹ₀` on `SquareSpace`, equal to `squareY`. -/
noncomputable def tildeY₀ : SquareSpace → ℝ := squareY

/-- First consistent treated potential outcome `Ỹ₁` on `SquareSpace`, equal to `squareY`. -/
noncomputable def tildeY₁ : SquareSpace → ℝ := squareY

/-- Unfolding identity for `tildeY₀`. -/
theorem tildeY₀_def : tildeY₀ = squareY := rfl

/-- Unfolding identity for `tildeY₁`. -/
theorem tildeY₁_def : tildeY₁ = squareY := rfl

/-- `tildeY₀` is measurable. -/
theorem measurable_tildeY₀ : Measurable tildeY₀ := measurable_squareY

/-- `tildeY₁` is measurable. -/
theorem measurable_tildeY₁ : Measurable tildeY₁ := measurable_squareY

/-- `tildeY₀` is binary `{0, 1}`-valued. -/
theorem isBinaryRV_tildeY₀ : IsBinaryRV tildeY₀ := isBinaryRV_squareY

/-- `tildeY₁` is binary `{0, 1}`-valued. -/
theorem isBinaryRV_tildeY₁ : IsBinaryRV tildeY₁ := isBinaryRV_squareY

/-- `(tildeY₀, tildeY₁)` is consistent with `(squareX, squareY)`. -/
theorem switchedOutcome_tilde : switchedOutcome squareX tildeY₀ tildeY₁ = squareY :=
  (isBinaryRV_squareX.eq_switchedOutcome_iff.mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩).symm

/-- The potential outcome pair `(tildeY₀, tildeY₁)` is not causal under `squareMeasure`. -/
theorem not_isCausal_tilde : ¬ IsCausal squareMeasure tildeY₀ tildeY₁ := by
  rw [tildeY₀_def, tildeY₁_def]; exact not_isCausal_self squareMeasure squareY

/-- The Average Causal Effect of `(tildeY₀, tildeY₁)` under `squareMeasure` is `0`. -/
theorem avgCausalEffect_tilde : avgCausalEffect squareMeasure tildeY₀ tildeY₁ = 0 := by
  rw [avgCausalEffect_def, tildeY₀_def, tildeY₁_def, sub_self]

/-- Second consistent control potential outcome `Ȳ₀` on `SquareSpace`, equal to `1` on
`upperHalf ∪ upperRightTriangle`. -/
noncomputable def barY₀ : SquareSpace → ℝ := (upperHalf ∪ upperRightTriangle).indicator 1

/-- Second consistent treated potential outcome `Ȳ₁` on `SquareSpace`, equal to `1` on
`upperHalf ∩ upperRightTriangle`. -/
noncomputable def barY₁ : SquareSpace → ℝ := (upperHalf ∩ upperRightTriangle).indicator 1

/-- Unfolding identity for `barY₀`. -/
theorem barY₀_def : barY₀ = (upperHalf ∪ upperRightTriangle).indicator 1 := rfl

/-- Unfolding identity for `barY₁`. -/
theorem barY₁_def : barY₁ = (upperHalf ∩ upperRightTriangle).indicator 1 := rfl

/-- `barY₀` is measurable. -/
theorem measurable_barY₀ : Measurable barY₀ :=
  measurable_const.indicator (measurableSet_upperHalf.union measurableSet_upperRightTriangle)

/-- `barY₁` is measurable. -/
theorem measurable_barY₁ : Measurable barY₁ :=
  measurable_const.indicator (measurableSet_upperHalf.inter measurableSet_upperRightTriangle)

/-- `barY₀` is binary `{0, 1}`-valued. -/
theorem isBinaryRV_barY₀ : IsBinaryRV barY₀ :=
  isBinaryRV_indicator_one (upperHalf ∪ upperRightTriangle)

/-- `barY₁` is binary `{0, 1}`-valued. -/
theorem isBinaryRV_barY₁ : IsBinaryRV barY₁ :=
  isBinaryRV_indicator_one (upperHalf ∩ upperRightTriangle)

/-- The `1`-fiber of `barY₀` is `upperHalf ∪ upperRightTriangle`. -/
@[simp, grind =]
theorem barY₀_preimage_one : barY₀ ⁻¹' {1} = upperHalf ∪ upperRightTriangle :=
  indicator_one_preimage_one (upperHalf ∪ upperRightTriangle)

/-- The `1`-fiber of `barY₁` is `upperHalf ∩ upperRightTriangle`. -/
@[simp, grind =]
theorem barY₁_preimage_one : barY₁ ⁻¹' {1} = upperHalf ∩ upperRightTriangle :=
  indicator_one_preimage_one (upperHalf ∩ upperRightTriangle)

/-- `(barY₀, barY₁)` is consistent with `(squareX, squareY)`. -/
theorem switchedOutcome_bar : switchedOutcome squareX barY₀ barY₁ = squareY := by
  refine (isBinaryRV_squareX.eq_switchedOutcome_iff.mpr ⟨?_, ?_⟩).symm
  · intro ω h0
    rw [squareX_preimage_zero, Set.mem_compl_iff] at h0
    by_cases hy : ω ∈ upperRightTriangle
    · rw [squareY_def, barY₀_def, Set.indicator_of_mem hy,
        Set.indicator_of_mem (Or.inr hy : ω ∈ upperHalf ∪ upperRightTriangle)]
    · rw [squareY_def, barY₀_def, Set.indicator_of_notMem hy,
        Set.indicator_of_notMem (by simp [h0, hy])]
  · intro ω h1
    rw [squareX_preimage_one] at h1
    by_cases hy : ω ∈ upperRightTriangle
    · rw [squareY_def, barY₁_def, Set.indicator_of_mem hy,
        Set.indicator_of_mem (⟨h1, hy⟩ : ω ∈ upperHalf ∩ upperRightTriangle)]
    · rw [squareY_def, barY₁_def, Set.indicator_of_notMem hy,
        Set.indicator_of_notMem (fun (h : ω ∈ upperHalf ∩ upperRightTriangle) ↦ hy h.2)]

/-- Expectation of `barY₀` under `squareMeasure` is `5 / 8`. -/
theorem integral_barY₀ : ∫ ω, barY₀ ω ∂squareMeasure = 5 / 8 := by
  rw [isBinaryRV_barY₀.integral_eq_measureReal_one measurable_barY₀, barY₀_preimage_one,
    squareMeasure_real_upperHalf_union_upperRightTriangle]

/-- Expectation of `barY₁` under `squareMeasure` is `3 / 8`. -/
theorem integral_barY₁ : ∫ ω, barY₁ ω ∂squareMeasure = 3 / 8 := by
  rw [isBinaryRV_barY₁.integral_eq_measureReal_one measurable_barY₁, barY₁_preimage_one,
    squareMeasure_real_upperHalf_inter_upperRightTriangle]

/-- The Average Causal Effect of `(barY₀, barY₁)` under `squareMeasure` is `-1 / 4`. -/
theorem avgCausalEffect_bar : avgCausalEffect squareMeasure barY₀ barY₁ = -1 / 4 := by
  rw [avgCausalEffect_def, integral_barY₁, integral_barY₀]; norm_num

/-- The potential outcome pair `(barY₀, barY₁)` is causal under `squareMeasure`. -/
theorem isCausal_bar : IsCausal squareMeasure barY₀ barY₁ :=
  isCausal_of_avgCausalEffect_ne_zero measurable_barY₀ measurable_barY₁
    (by rw [avgCausalEffect_bar]; norm_num)

/-- Under `(barY₀, barY₁)`, the Average Causal Effect (`-1 / 4`) has opposite sign to the
Average Observed Effect (`1 / 2`). -/
theorem avgCausalEffect_bar_opposite_sign_aoe :
    avgCausalEffect squareMeasure barY₀ barY₁ < 0 ∧
      0 < avgObservedEffect squareMeasure squareX squareY := by
  rw [avgCausalEffect_bar, avgObservedEffect_squareX_squareY]; norm_num

/-- Third consistent control potential outcome `Y̌₀` on `SquareSpace`, equal to `barY₀`. -/
noncomputable def checkY₀ : SquareSpace → ℝ := barY₀

/-- Third consistent treated potential outcome `Y̌₁` on `SquareSpace`, equal to `1` on
`(upperHalf ∩ upperRightTriangle) ∪ lowerRightQuad`. -/
noncomputable def checkY₁ : SquareSpace → ℝ :=
  ((upperHalf ∩ upperRightTriangle) ∪ lowerRightQuad).indicator 1

/-- Unfolding identity for `checkY₀`. -/
theorem checkY₀_def : checkY₀ = (upperHalf ∪ upperRightTriangle).indicator 1 := rfl

/-- Unfolding identity for `checkY₁`. -/
theorem checkY₁_def :
    checkY₁ = ((upperHalf ∩ upperRightTriangle) ∪ lowerRightQuad).indicator 1 := rfl

/-- `checkY₀` is measurable. -/
theorem measurable_checkY₀ : Measurable checkY₀ := measurable_barY₀

/-- `checkY₁` is measurable. -/
theorem measurable_checkY₁ : Measurable checkY₁ :=
  measurable_const.indicator
    ((measurableSet_upperHalf.inter measurableSet_upperRightTriangle).union
      measurableSet_lowerRightQuad)

/-- `checkY₀` is binary `{0, 1}`-valued. -/
theorem isBinaryRV_checkY₀ : IsBinaryRV checkY₀ := isBinaryRV_barY₀

/-- `checkY₁` is binary `{0, 1}`-valued. -/
theorem isBinaryRV_checkY₁ : IsBinaryRV checkY₁ :=
  isBinaryRV_indicator_one ((upperHalf ∩ upperRightTriangle) ∪ lowerRightQuad)

/-- The `1`-fiber of `checkY₀` is `upperHalf ∪ upperRightTriangle`. -/
@[simp, grind =]
theorem checkY₀_preimage_one : checkY₀ ⁻¹' {1} = upperHalf ∪ upperRightTriangle :=
  barY₀_preimage_one

/-- The `1`-fiber of `checkY₁` is `(upperHalf ∩ upperRightTriangle) ∪ lowerRightQuad`. -/
@[simp, grind =]
theorem checkY₁_preimage_one :
    checkY₁ ⁻¹' {1} = (upperHalf ∩ upperRightTriangle) ∪ lowerRightQuad :=
  indicator_one_preimage_one ((upperHalf ∩ upperRightTriangle) ∪ lowerRightQuad)

/-- `(checkY₀, checkY₁)` is consistent with `(squareX, squareY)`. -/
theorem switchedOutcome_check : switchedOutcome squareX checkY₀ checkY₁ = squareY := by
  refine (isBinaryRV_squareX.eq_switchedOutcome_iff.mpr ⟨?_, ?_⟩).symm
  · intro ω h0
    have hbar := (isBinaryRV_squareX.eq_switchedOutcome_iff.mp switchedOutcome_bar.symm).1 h0
    simpa [checkY₀_def, barY₀_def] using hbar
  · intro ω h1
    rw [squareX_preimage_one] at h1
    have hnot : ω ∉ lowerRightQuad := fun hq ↦ by
      rw [mem_upperHalf_iff] at h1; rw [mem_lowerRightQuad_iff] at hq; linarith
    by_cases hy : ω ∈ upperRightTriangle
    · rw [squareY_def, checkY₁_def, Set.indicator_of_mem hy,
        Set.indicator_of_mem (Or.inl ⟨h1, hy⟩ :
          ω ∈ (upperHalf ∩ upperRightTriangle) ∪ lowerRightQuad)]
    · rw [squareY_def, checkY₁_def, Set.indicator_of_notMem hy,
        Set.indicator_of_notMem (by simp [hy, hnot])]

/-- Expectation of `checkY₀` under `squareMeasure` is `5 / 8`. -/
theorem integral_checkY₀ : ∫ ω, checkY₀ ω ∂squareMeasure = 5 / 8 := integral_barY₀

/-- Expectation of `checkY₁` under `squareMeasure` is `5 / 8`. -/
theorem integral_checkY₁ : ∫ ω, checkY₁ ω ∂squareMeasure = 5 / 8 := by
  rw [isBinaryRV_checkY₁.integral_eq_measureReal_one measurable_checkY₁, checkY₁_preimage_one,
    squareMeasure_real_upperHalf_inter_upperRightTriangle_union_lowerRightQuad]

/-- The Average Causal Effect of `(checkY₀, checkY₁)` under `squareMeasure` is `0`. -/
theorem avgCausalEffect_check : avgCausalEffect squareMeasure checkY₀ checkY₁ = 0 := by
  rw [avgCausalEffect_def, integral_checkY₁, integral_checkY₀, sub_self]

/-- The potential outcome pair `(checkY₀, checkY₁)` is causal under `squareMeasure` despite
having `avgCausalEffect = 0`. -/
theorem isCausal_check : IsCausal squareMeasure checkY₀ checkY₁ := by
  refine ⟨upperHalf ∩ upperRightTriangleᶜ,
    measurableSet_upperHalf.inter measurableSet_upperRightTriangle.compl, ?_, ?_⟩
  · intro h0
    have hreal : squareMeasure.real (upperHalf ∩ upperRightTriangleᶜ) = 0 := by
      simp [Measure.real, h0]
    rw [squareMeasure_real_upperHalf_inter_upperRightTriangle_compl] at hreal; norm_num at hreal
  · intro ω hω
    have hnotq : ω ∉ lowerRightQuad := fun hq ↦ by
      have h1 : ω ∈ upperHalf := hω.1
      rw [mem_upperHalf_iff] at h1; rw [mem_lowerRightQuad_iff] at hq; linarith
    have hc0 : checkY₀ ω = 1 := by
      rw [checkY₀_def]; exact Set.indicator_of_mem (Or.inl hω.1) _
    have hnot : ω ∉ upperRightTriangle := hω.2
    have hc1 : checkY₁ ω = 0 := by
      rw [checkY₁_def]; exact Set.indicator_of_notMem (by simp [hnot, hnotq]) _
    rw [hc0, hc1]; exact one_ne_zero

/-- The potential outcomes `checkY₀` and `checkY₁` induce identical marginal probability laws
under `squareMeasure` despite `(checkY₀, checkY₁)` being causal. -/
theorem probLaw_checkY₀_eq_checkY₁ :
    probLaw squareMeasure checkY₀ = probLaw squareMeasure checkY₁ := by
  refine probLaw_eq_of_isBinaryRV measurable_checkY₀ measurable_checkY₁
    isBinaryRV_checkY₀ isBinaryRV_checkY₁ ?_
  rw [checkY₀_preimage_one, checkY₁_preimage_one,
    squareMeasure_real_upperHalf_union_upperRightTriangle,
    squareMeasure_real_upperHalf_inter_upperRightTriangle_union_lowerRightQuad]

end PotentialOutcomeExamples

/-! ### Section 4: Experimental Randomization on `[0,1]^2 × [0,1]` -/

section SquareRandomization

/-- Fair coin-flip randomization variable on `unitInterval`, taking value `0` on `[0, 1/2]` and
`1` on `(1/2, 1]`. -/
noncomputable def unitCoinRV : unitInterval → ℝ :=
  {u : unitInterval | (1 / 2 : ℝ) < (u : ℝ)}.indicator 1

/-- Unfolding identity for `unitCoinRV`. -/
theorem unitCoinRV_def :
    unitCoinRV = ({u : unitInterval | (1 / 2 : ℝ) < (u : ℝ)} : Set unitInterval).indicator 1 := rfl

/-- `unitCoinRV` is measurable on `unitInterval`. -/
theorem measurable_unitCoinRV : Measurable unitCoinRV :=
  measurable_const.indicator (measurableSet_lt measurable_const measurable_subtype_coe)

/-- `unitCoinRV` is a binary random variable on `unitInterval`. -/
theorem isBinaryRV_unitCoinRV : IsBinaryRV unitCoinRV :=
  isBinaryRV_indicator_one {u : unitInterval | (1 / 2 : ℝ) < (u : ℝ)}

/-- The `0`-fiber of `unitCoinRV` is `[0, 1/2]` in `unitInterval`. -/
theorem unitCoinRV_preimage_zero : unitCoinRV ⁻¹' {0} = Set.Iic ⟨1 / 2, by norm_num⟩ := by
  rw [unitCoinRV_def, indicator_one_preimage_zero]
  ext u; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Set.mem_Iic, ← Subtype.coe_le_coe]

/-- The `1`-fiber of `unitCoinRV` is `(1/2, 1]` in `unitInterval`. -/
theorem unitCoinRV_preimage_one : unitCoinRV ⁻¹' {1} = Set.Ioi ⟨1 / 2, by norm_num⟩ := by
  rw [unitCoinRV_def, indicator_one_preimage_one]
  ext u; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, ← Subtype.coe_lt_coe]

/-- Under Lebesgue measure on `unitInterval`, `unitCoinRV = 0` has probability `1 / 2`. -/
theorem volume_real_unitCoinRV_zero :
    (volume : Measure unitInterval).real (unitCoinRV ⁻¹' {0}) = 1 / 2 := by
  rw [unitCoinRV_preimage_zero, Measure.real, unitInterval.volume_Iic,
    ENNReal.toReal_ofReal (by norm_num)]

/-- Under Lebesgue measure on `unitInterval`, `unitCoinRV = 1` has probability `1 / 2`. -/
theorem volume_real_unitCoinRV_one :
    (volume : Measure unitInterval).real (unitCoinRV ⁻¹' {1}) = 1 / 2 := by
  rw [unitCoinRV_preimage_one, Measure.real, unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- Experimental randomization on `SquareSpace × unitInterval` (`[0,1]^3`) driven by `unitCoinRV`
for any measurable potential outcome pair `(Y₀, Y₁)`. -/
noncomputable def squareUnitRandomization {Y₀ Y₁ : SquareSpace → ℝ}
    (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁) :
    ExperimentalRandomization squareMeasure (volume : Measure unitInterval) where
  Y₀ := Y₀
  Y₁ := Y₁
  X_R := unitCoinRV
  measurable_Y₀ := hY₀
  measurable_Y₁ := hY₁
  measurable_X_R := measurable_unitCoinRV
  binary_X_R := isBinaryRV_unitCoinRV
  prob_zero_pos := by rw [volume_real_unitCoinRV_zero]; norm_num
  prob_zero_lt_one := by rw [volume_real_unitCoinRV_zero]; norm_num
  prob_one_pos := by rw [volume_real_unitCoinRV_one]; norm_num
  prob_one_lt_one := by rw [volume_real_unitCoinRV_one]; norm_num

/-- Experimental randomization of `(tildeY₀, tildeY₁)` on `SquareSpace × unitInterval`. -/
noncomputable def tildeRand :
    ExperimentalRandomization squareMeasure (volume : Measure unitInterval) :=
  squareUnitRandomization measurable_tildeY₀ measurable_tildeY₁

/-- Experimental randomization of `(barY₀, barY₁)` on `SquareSpace × unitInterval`. -/
noncomputable def barRand :
    ExperimentalRandomization squareMeasure (volume : Measure unitInterval) :=
  squareUnitRandomization measurable_barY₀ measurable_barY₁

/-- Experimental randomization of `(checkY₀, checkY₁)` on `SquareSpace × unitInterval`. -/
noncomputable def checkRand :
    ExperimentalRandomization squareMeasure (volume : Measure unitInterval) :=
  squareUnitRandomization measurable_checkY₀ measurable_checkY₁

/-- On `tildeRand`, the randomized Average Observed Effect equals `0`. -/
theorem avgObservedEffect_tildeRand :
    avgObservedEffect tildeRand.prodMeasure tildeRand.randX tildeRand.randY = 0 := by
  rw [tildeRand.avgObservedEffect_rand_eq_avgCausalEffect
    (isBinaryRV_tildeY₀.integrable measurable_tildeY₀)
    (isBinaryRV_tildeY₁.integrable measurable_tildeY₁)]
  exact avgCausalEffect_tilde

/-- On `barRand`, the randomized Average Observed Effect equals `-1 / 4`. -/
theorem avgObservedEffect_barRand :
    avgObservedEffect barRand.prodMeasure barRand.randX barRand.randY = -1 / 4 := by
  rw [barRand.avgObservedEffect_rand_eq_avgCausalEffect
    (isBinaryRV_barY₀.integrable measurable_barY₀)
    (isBinaryRV_barY₁.integrable measurable_barY₁)]
  exact avgCausalEffect_bar

/-- On `checkRand`, the randomized Average Observed Effect equals `0`. -/
theorem avgObservedEffect_checkRand :
    avgObservedEffect checkRand.prodMeasure checkRand.randX checkRand.randY = 0 := by
  rw [checkRand.avgObservedEffect_rand_eq_avgCausalEffect
    (isBinaryRV_checkY₀.integrable measurable_checkY₀)
    (isBinaryRV_checkY₁.integrable measurable_checkY₁)]
  exact avgCausalEffect_check

/-- Law recovery on `tildeRand`: conditioning `tildeRand.randY` on `tildeRand.randX` recovers
the marginal law of `tildeY₀` or `tildeY₁`. -/
theorem condProbLaw_tildeRand_eq_probLaw (b : Bool) :
    condProbLaw tildeRand.prodMeasure tildeRand.randX (if b then 1 else 0) tildeRand.randY =
      probLaw squareMeasure (if b then tildeY₁ else tildeY₀) :=
  tildeRand.condProbLaw_randY_eq_probLaw b

/-- Law recovery on `barRand`: conditioning `barRand.randY` on `barRand.randX` recovers the
marginal law of `barY₀` or `barY₁`. -/
theorem condProbLaw_barRand_eq_probLaw (b : Bool) :
    condProbLaw barRand.prodMeasure barRand.randX (if b then 1 else 0) barRand.randY =
      probLaw squareMeasure (if b then barY₁ else barY₀) :=
  barRand.condProbLaw_randY_eq_probLaw b

/-- Law recovery on `checkRand`: conditioning `checkRand.randY` on `checkRand.randX` recovers
the marginal law of `checkY₀` or `checkY₁`. -/
theorem condProbLaw_checkRand_eq_probLaw (b : Bool) :
    condProbLaw checkRand.prodMeasure checkRand.randX (if b then 1 else 0) checkRand.randY =
      probLaw squareMeasure (if b then checkY₁ else checkY₀) :=
  checkRand.condProbLaw_randY_eq_probLaw b

/-- Under experimental randomization of `(checkY₀, checkY₁)`, the two conditional laws given
`randX = 0` and `randX = 1` coincide despite `checkY₀` and `checkY₁` being causal. -/
theorem condProbLaw_checkRand_zero_eq_one :
    condProbLaw checkRand.prodMeasure checkRand.randX 0 checkRand.randY =
      condProbLaw checkRand.prodMeasure checkRand.randX 1 checkRand.randY := by
  rw [checkRand.condProbLaw_randY_zero, checkRand.condProbLaw_randY_one]
  exact probLaw_checkY₀_eq_checkY₁

end SquareRandomization

/-! ### Section 5: Two-Variable Observable Causal Systems and Identified Regions -/

section DetailedOCSExample

/-- Two-variable observable family `![squareX, squareY]` on `SquareSpace`. -/
noncomputable def squareObs : Fin 2 → SquareSpace → ℝ := ![squareX, squareY]

/-- Unfolding identity for `squareObs`. -/
theorem squareObs_def : squareObs = ![squareX, squareY] := rfl

/-- Evaluates `squareObs` at index `0` as `squareX`. -/
@[simp, grind =] theorem squareObs_zero : squareObs 0 = squareX := rfl

/-- Evaluates `squareObs` at index `1` as `squareY`. -/
@[simp, grind =] theorem squareObs_one : squareObs 1 = squareY := rfl

/-- Every coordinate observable in `squareObs` is measurable. -/
theorem measurable_squareObs : ∀ j, Measurable (squareObs j) := fun j ↦ by
  fin_cases j
  · exact measurable_squareX
  · exact measurable_squareY

/-- Every coordinate observable in `squareObs` is a binary `{0, 1}`-valued random variable. -/
theorem isBinaryRV_squareObs : ∀ j, IsBinaryRV (squareObs j) := fun j ↦ by
  fin_cases j
  · exact isBinaryRV_squareX
  · exact isBinaryRV_squareY

/-- Every coordinate observable in `squareObs` has finite range. -/
instance instFiniteRangeSquareObs : ∀ j, Finite (Set.range (squareObs j)) := fun j ↦
  (isBinaryRV_squareObs j).finite_range.to_subtype

private def squareOrigin : SquareSpace := (0, 0)
private def squareCorner : SquareSpace := (1, 1)

private theorem squareX_origin : squareX squareOrigin = 0 := by
  have h : squareOrigin ∉ upperHalf := by simp [squareOrigin, mem_upperHalf_iff]
  simp [squareX_def, Set.indicator_of_notMem h]

private theorem squareY_origin : squareY squareOrigin = 0 := by
  have h : squareOrigin ∉ upperRightTriangle := by simp [squareOrigin, mem_upperRightTriangle_iff]
  simp [squareY_def, Set.indicator_of_notMem h]

private theorem squareX_corner : squareX squareCorner = 1 := by
  have h : squareCorner ∈ upperHalf := by simp [squareCorner, mem_upperHalf_iff]; norm_num
  simp [squareX_def, Set.indicator_of_mem h]

private theorem squareY_corner : squareY squareCorner = 1 := by
  have h : squareCorner ∈ upperRightTriangle := by simp [squareCorner, mem_upperRightTriangle_iff]
  simp [squareY_def, Set.indicator_of_mem h]

/-- The exact range of `squareObs 0` (`squareX`) is `{0, 1}`. -/
theorem range_squareObs_zero : Set.range (squareObs 0) = ({0, 1} : Set ℝ) := by
  refine Set.Subset.antisymm (isBinaryRV_squareX.range_subset) fun y hy ↦ ?_
  rcases hy with rfl | rfl
  · exact ⟨squareOrigin, squareX_origin⟩
  · exact ⟨squareCorner, squareX_corner⟩

/-- The exact range of `squareObs 1` (`squareY`) is `{0, 1}`. -/
theorem range_squareObs_one : Set.range (squareObs 1) = ({0, 1} : Set ℝ) := by
  refine Set.Subset.antisymm (isBinaryRV_squareY.range_subset) fun y hy ↦ ?_
  rcases hy with rfl | rfl
  · exact ⟨squareOrigin, squareY_origin⟩
  · exact ⟨squareCorner, squareY_corner⟩

/-- Both `0` and `1` belong to the range of every coordinate observable of `squareObs`. -/
theorem mem_range_squareObs (j : Fin 2) (b : Bool) :
    (if b then (1 : ℝ) else 0) ∈ Set.range (squareObs j) := by
  fin_cases j <;> cases b
  · exact ⟨squareOrigin, squareX_origin⟩
  · exact ⟨squareCorner, squareX_corner⟩
  · exact ⟨squareOrigin, squareY_origin⟩
  · exact ⟨squareCorner, squareY_corner⟩

/-- Canonical partial assignment on `Set.univ` assigning `x` to `squareObs 0` and `y` to
`squareObs 1`. -/
noncomputable def squareUnivAssign (x y : Bool) : PartialAssignment squareObs Set.univ :=
  fun j ↦ ⟨if (if j.1 = 0 then x else y) then 1 else 0, mem_range_squareObs j.1 _⟩

/-- Evaluates `squareUnivAssign x y` at index `0`. -/
@[simp, grind =] theorem coe_squareUnivAssign_zero (x y : Bool) :
    (squareUnivAssign x y ⟨0, Set.mem_univ 0⟩ : ℝ) = if x then 1 else 0 := rfl

/-- Evaluates `squareUnivAssign x y` at index `1`. -/
@[simp, grind =] theorem coe_squareUnivAssign_one (x y : Bool) :
    (squareUnivAssign x y ⟨1, Set.mem_univ 1⟩ : ℝ) = if y then 1 else 0 := rfl

/-- Canonical partial assignment on `{0}` assigning `b` (`0` for `false`, `1` for `true`) to
`squareObs 0`. -/
noncomputable def squareAssignZero (b : Bool) : PartialAssignment squareObs {0} :=
  fun j ↦ ⟨if b then 1 else 0, by
    have hj : j.1 = 0 := Set.mem_singleton_iff.mp j.2
    rw [hj]; exact mem_range_squareObs 0 b⟩

/-- Evaluates `squareAssignZero b` at index `0`. -/
@[simp, grind =] theorem coe_squareAssignZero (b : Bool) :
    (squareAssignZero b ⟨0, Set.mem_singleton 0⟩ : ℝ) = if b then 1 else 0 := rfl

/-- Canonical partial assignment on `{1}` assigning `b` (`0` for `false`, `1` for `true`) to
`squareObs 1`. -/
noncomputable def squareAssignOne (b : Bool) : PartialAssignment squareObs {1} :=
  fun j ↦ ⟨if b then 1 else 0, by
    have hj : j.1 = 1 := Set.mem_singleton_iff.mp j.2
    rw [hj]; exact mem_range_squareObs 1 b⟩

/-- Evaluates `squareAssignOne b` at index `1`. -/
@[simp, grind =] theorem coe_squareAssignOne (b : Bool) :
    (squareAssignOne b ⟨1, Set.mem_singleton 1⟩ : ℝ) = if b then 1 else 0 := rfl

/-- Every partial assignment on `{0}` equals `squareAssignZero false` or `squareAssignZero true`. -/
theorem eq_squareAssignZero (xS : PartialAssignment squareObs {0}) :
    xS = squareAssignZero false ∨ xS = squareAssignZero true := by
  have h01 : (xS ⟨0, Set.mem_singleton 0⟩ : ℝ) = 0 ∨ (xS ⟨0, Set.mem_singleton 0⟩ : ℝ) = 1 := by
    rcases (xS ⟨0, Set.mem_singleton 0⟩).2 with ⟨ω, hω⟩
    rw [← hω]; exact isBinaryRV_squareX ω
  rcases h01 with h0 | h1
  · left; funext ⟨j, hj⟩; have hj0 : j = 0 := by simpa using hj
    subst hj0; exact Subtype.ext (by simpa using h0)
  · right; funext ⟨j, hj⟩; have hj0 : j = 0 := by simpa using hj
    subst hj0; exact Subtype.ext (by simpa using h1)

/-- Constructs a concrete `ObservableCausalSystem squareObs` from any measurable potential
outcome pair `(Y₀, Y₁)` consistent with `(squareX, squareY)`. -/
noncomputable def mkSquareOCS (Y₀ Y₁ : SquareSpace → ℝ)
    (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hswitch : switchedOutcome squareX Y₀ Y₁ = squareY) :
    ObservableCausalSystem squareObs where
  complete i x ω := match i with
    | ⟨0, _⟩ => (x 0 : ℝ)
    | ⟨1, _⟩ => if (x 0 : ℝ) = 0 then Y₀ ω else Y₁ ω
  measurable_complete i x := by
    fin_cases i
    · exact measurable_const
    · dsimp only; split_ifs; exacts [hY₀, hY₁]
  obs_consistent ω x hx i := by
    have hall := (fullIndicator_eq_one_iff squareObs x ω).mp hx
    have hx0 : squareX ω = (x 0 : ℝ) := by simpa using hall 0
    have hx1 : squareY ω = (x 1 : ℝ) := by simpa using hall 1
    have hcons := isBinaryRV_squareX.eq_switchedOutcome_iff.mp hswitch.symm
    fin_cases i
    · rfl
    · dsimp only; split_ifs with hz
      · exact (hcons.1 (hx0.trans hz)).symm.trans hx1
      · exact (hcons.2 ((isBinaryRV_squareX ω).resolve_left (hx0 ▸ hz))).symm.trans hx1

private theorem mkSquareOCS_complete_one (Y₀ Y₁ : SquareSpace → ℝ)
    (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hswitch : switchedOutcome squareX Y₀ Y₁ = squareY) (x : FullAssignment squareObs)
    (ω : SquareSpace) :
    (mkSquareOCS Y₀ Y₁ hY₀ hY₁ hswitch).complete 1 x ω =
      if (x 0 : ℝ) = 0 then Y₀ ω else Y₁ ω := rfl

/-- On `mkSquareOCS`, contracting `Y` over `S = {0}` with `X = 0` recovers `Y₀`. -/
theorem mkSquareOCS_partialOutcome_zero (Y₀ Y₁ : SquareSpace → ℝ)
    (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hswitch : switchedOutcome squareX Y₀ Y₁ = squareY) :
    (mkSquareOCS Y₀ Y₁ hY₀ hY₁ hswitch).partialOutcome 1 {0} (squareAssignZero false) = Y₀ := by
  funext ω
  rw [partialOutcome_apply_eq_complete, mkSquareOCS_complete_one,
    mergeComplement_of_mem _ _ (Set.mem_singleton 0), coe_squareAssignZero]
  simp

/-- On `mkSquareOCS`, contracting `Y` over `S = {0}` with `X = 1` recovers `Y₁`. -/
theorem mkSquareOCS_partialOutcome_one (Y₀ Y₁ : SquareSpace → ℝ)
    (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hswitch : switchedOutcome squareX Y₀ Y₁ = squareY) :
    (mkSquareOCS Y₀ Y₁ hY₀ hY₁ hswitch).partialOutcome 1 {0} (squareAssignZero true) = Y₁ := by
  funext ω
  rw [partialOutcome_apply_eq_complete, mkSquareOCS_complete_one,
    mergeComplement_of_mem _ _ (Set.mem_singleton 0), coe_squareAssignZero]
  simp

/-- Generalized set-causality of `{0}` for `1` in `mkSquareOCS Y₀ Y₁` coincides with two-variable
causality `IsCausal squareMeasure Y₀ Y₁`. -/
theorem isSetCausal_mkSquareOCS_iff (Y₀ Y₁ : SquareSpace → ℝ)
    (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hswitch : switchedOutcome squareX Y₀ Y₁ = squareY) :
    IsSetCausal squareMeasure (mkSquareOCS Y₀ Y₁ hY₀ hY₁ hswitch) {0} 1 ↔
      IsCausal squareMeasure Y₀ Y₁ := by
  have hpo0 := mkSquareOCS_partialOutcome_zero Y₀ Y₁ hY₀ hY₁ hswitch
  have hpo1 := mkSquareOCS_partialOutcome_one Y₀ Y₁ hY₀ hY₁ hswitch
  have hassign_ne : squareAssignZero false ≠ squareAssignZero true := fun heq ↦ by
    have hval := congr_arg Subtype.val (congr_fun heq ⟨0, Set.mem_singleton 0⟩)
    simp at hval
  rw [isSetCausal_iff, isCausal_iff]
  constructor
  · rintro ⟨x₁, x₂, hne, F, hF_meas, hPF, hdiff⟩
    rcases eq_squareAssignZero x₁ with rfl | rfl <;> rcases eq_squareAssignZero x₂ with rfl | rfl
    · exact False.elim (hne rfl)
    · exact ⟨F, hF_meas, hPF, fun ω hω ↦ by simpa [hpo0, hpo1] using hdiff ω hω⟩
    · exact ⟨F, hF_meas, hPF, fun ω hω h01 ↦
        hdiff ω hω (by simpa [hpo0, hpo1] using h01.symm)⟩
    · exact False.elim (hne rfl)
  · rintro ⟨F, hF_meas, hPF, hdiff⟩
    exact ⟨squareAssignZero false, squareAssignZero true, hassign_ne, F, hF_meas, hPF,
      fun ω hω ↦ by simpa [hpo0, hpo1] using hdiff ω hω⟩

/-- Observable causal system on `squareObs` realizing `(tildeY₀, tildeY₁)`. -/
noncomputable def tildeOCS : ObservableCausalSystem squareObs :=
  mkSquareOCS tildeY₀ tildeY₁ measurable_tildeY₀ measurable_tildeY₁ switchedOutcome_tilde

/-- Observable causal system on `squareObs` realizing `(barY₀, barY₁)`. -/
noncomputable def barOCS : ObservableCausalSystem squareObs :=
  mkSquareOCS barY₀ barY₁ measurable_barY₀ measurable_barY₁ switchedOutcome_bar

/-- Observable causal system on `squareObs` realizing `(checkY₀, checkY₁)`. -/
noncomputable def checkOCS : ObservableCausalSystem squareObs :=
  mkSquareOCS checkY₀ checkY₁ measurable_checkY₀ measurable_checkY₁ switchedOutcome_check

/-- In `tildeOCS`, `{0}` is not causal for `1`. -/
theorem not_isSetCausal_tildeOCS : ¬ IsSetCausal squareMeasure tildeOCS {0} 1 := by
  rw [tildeOCS, isSetCausal_mkSquareOCS_iff]; exact not_isCausal_tilde

/-- In `barOCS`, `{0}` is causal for `1`. -/
theorem isSetCausal_barOCS : IsSetCausal squareMeasure barOCS {0} 1 := by
  rw [barOCS, isSetCausal_mkSquareOCS_iff]; exact isCausal_bar

/-- In `checkOCS`, `{0}` is causal for `1`. -/
theorem isSetCausal_checkOCS : IsSetCausal squareMeasure checkOCS {0} 1 := by
  rw [checkOCS, isSetCausal_mkSquareOCS_iff]; exact isCausal_check

/-- Full contraction over `S = ∅` on any `ObservableCausalSystem squareObs` recovers `squareX` at
index `0`. -/
theorem squareObs_partialOutcome_empty_zero (ocs : ObservableCausalSystem squareObs)
    (x₀ : PartialAssignment squareObs ∅) :
    ocs.partialOutcome 0 ∅ x₀ = squareX := by simp

/-- Full contraction over `S = ∅` on any `ObservableCausalSystem squareObs` recovers `squareY` at
index `1`. -/
theorem squareObs_partialOutcome_empty_one (ocs : ObservableCausalSystem squareObs)
    (x₀ : PartialAssignment squareObs ∅) :
    ocs.partialOutcome 1 ∅ x₀ = squareY := by simp

private theorem squareX_eq_one_iff {ω : SquareSpace} : squareX ω = 1 ↔ ω ∈ upperHalf := by
  rw [← squareX_preimage_one]; rfl

private theorem squareX_eq_zero_iff {ω : SquareSpace} : squareX ω = 0 ↔ ω ∈ upperHalfᶜ := by
  rw [← squareX_preimage_zero]; rfl

private theorem squareY_eq_one_iff {ω : SquareSpace} :
    squareY ω = 1 ↔ ω ∈ upperRightTriangle := by
  rw [← squareY_preimage_one]; rfl

private theorem squareY_eq_zero_iff {ω : SquareSpace} :
    squareY ω = 0 ↔ ω ∈ upperRightTriangleᶜ := by
  rw [← squareY_preimage_zero]; rfl

private theorem identifiedSet_squareObs_univ_eq (i : Fin 2) (x y : Bool) :
    identifiedSet squareObs i Set.univ (squareUnivAssign x y) =
      (if x then upperHalf else upperHalfᶜ) ∩
        (if y then upperRightTriangle else upperRightTriangleᶜ) := by
  rw [identifiedSet_eq_indicatorSet measurable_squareObs i Set.univ]
  ext ω; rw [mem_indicatorSet_iff, Set.mem_inter_iff]; constructor
  · intro h
    have h0 : squareX ω = if x then 1 else 0 := by simpa using h ⟨0, Set.mem_univ 0⟩
    have h1 : squareY ω = if y then 1 else 0 := by simpa using h ⟨1, Set.mem_univ 1⟩
    constructor
    · cases x
      · exact squareX_eq_zero_iff.mp (by simpa using h0)
      · exact squareX_eq_one_iff.mp (by simpa using h0)
    · cases y
      · exact squareY_eq_zero_iff.mp (by simpa using h1)
      · exact squareY_eq_one_iff.mp (by simpa using h1)
  · rintro ⟨hx, hy⟩ ⟨j, _⟩; fin_cases j
    · cases x <;> [simpa using squareX_eq_zero_iff.mpr hx; simpa using squareX_eq_one_iff.mpr hx]
    · cases y <;> [simpa using squareY_eq_zero_iff.mpr hy; simpa using squareY_eq_one_iff.mpr hy]

/-- Identified locus for complete assignment `(0, 0)` is `upperHalfᶜ ∩ upperRightTriangleᶜ`. -/
theorem identifiedSet_squareObs_univ_false_false (i : Fin 2) :
    identifiedSet squareObs i Set.univ (squareUnivAssign false false) =
      upperHalfᶜ ∩ upperRightTriangleᶜ := by
  simpa using identifiedSet_squareObs_univ_eq i false false

/-- Identified locus for complete assignment `(0, 1)` is `upperHalfᶜ ∩ upperRightTriangle`. -/
theorem identifiedSet_squareObs_univ_false_true (i : Fin 2) :
    identifiedSet squareObs i Set.univ (squareUnivAssign false true) =
      upperHalfᶜ ∩ upperRightTriangle := by
  simpa using identifiedSet_squareObs_univ_eq i false true

/-- Identified locus for complete assignment `(1, 0)` is `upperHalf ∩ upperRightTriangleᶜ`. -/
theorem identifiedSet_squareObs_univ_true_false (i : Fin 2) :
    identifiedSet squareObs i Set.univ (squareUnivAssign true false) =
      upperHalf ∩ upperRightTriangleᶜ := by
  simpa using identifiedSet_squareObs_univ_eq i true false

/-- Identified locus for complete assignment `(1, 1)` is `upperHalf ∩ upperRightTriangle`. -/
theorem identifiedSet_squareObs_univ_true_true (i : Fin 2) :
    identifiedSet squareObs i Set.univ (squareUnivAssign true true) =
      upperHalf ∩ upperRightTriangle := by
  simpa using identifiedSet_squareObs_univ_eq i true true

/-- Area of the complete identified locus for `(0, 0)` is `3 / 8`. -/
theorem squareMeasure_real_identifiedSet_univ_false_false (i : Fin 2) :
    squareMeasure.real (identifiedSet squareObs i Set.univ (squareUnivAssign false false)) =
      3 / 8 := by
  rw [identifiedSet_squareObs_univ_false_false,
    squareMeasure_real_upperHalf_compl_inter_upperRightTriangle_compl]

/-- Area of the complete identified locus for `(0, 1)` is `1 / 8`. -/
theorem squareMeasure_real_identifiedSet_univ_false_true (i : Fin 2) :
    squareMeasure.real (identifiedSet squareObs i Set.univ (squareUnivAssign false true)) =
      1 / 8 := by
  rw [identifiedSet_squareObs_univ_false_true,
    squareMeasure_real_upperHalf_compl_inter_upperRightTriangle]

/-- Area of the complete identified locus for `(1, 0)` is `1 / 8`. -/
theorem squareMeasure_real_identifiedSet_univ_true_false (i : Fin 2) :
    squareMeasure.real (identifiedSet squareObs i Set.univ (squareUnivAssign true false)) =
      1 / 8 := by
  rw [identifiedSet_squareObs_univ_true_false,
    squareMeasure_real_upperHalf_inter_upperRightTriangle_compl]

/-- Area of the complete identified locus for `(1, 1)` is `3 / 8`. -/
theorem squareMeasure_real_identifiedSet_univ_true_true (i : Fin 2) :
    squareMeasure.real (identifiedSet squareObs i Set.univ (squareUnivAssign true true)) =
      3 / 8 := by
  rw [identifiedSet_squareObs_univ_true_true, squareMeasure_real_upperHalf_inter_upperRightTriangle]

private theorem identifiedSet_squareObs_zero_eq (i : Fin 2) (b : Bool) :
    identifiedSet squareObs i {0} (squareAssignZero b) = if b then upperHalf else upperHalfᶜ := by
  rw [identifiedSet_eq_indicatorSet measurable_squareObs i {0}]
  ext ω; rw [mem_indicatorSet_iff]; constructor
  · intro h
    have h0 : squareX ω = if b then 1 else 0 := by simpa using h ⟨0, Set.mem_singleton 0⟩
    cases b
    · exact squareX_eq_zero_iff.mp (by simpa using h0)
    · exact squareX_eq_one_iff.mp (by simpa using h0)
  · intro hx ⟨j, hj⟩
    have hj0 : j = 0 := Set.mem_singleton_iff.mp hj
    subst hj0
    cases b <;> [simpa using squareX_eq_zero_iff.mpr hx; simpa using squareX_eq_one_iff.mpr hx]

private theorem identifiedSet_squareObs_one_eq (i : Fin 2) (b : Bool) :
    identifiedSet squareObs i {1} (squareAssignOne b) =
      if b then upperRightTriangle else upperRightTriangleᶜ := by
  rw [identifiedSet_eq_indicatorSet measurable_squareObs i {1}]
  ext ω; rw [mem_indicatorSet_iff]; constructor
  · intro h
    have h1 : squareY ω = if b then 1 else 0 := by simpa using h ⟨1, Set.mem_singleton 1⟩
    cases b
    · exact squareY_eq_zero_iff.mp (by simpa using h1)
    · exact squareY_eq_one_iff.mp (by simpa using h1)
  · intro hy ⟨j, hj⟩
    have hj1 : j = 1 := Set.mem_singleton_iff.mp hj
    subst hj1
    cases b <;> [simpa using squareY_eq_zero_iff.mpr hy; simpa using squareY_eq_one_iff.mpr hy]

/-- Identified locus for partial assignment `X = 0` (`S = {0}`) is `upperHalfᶜ`. -/
theorem identifiedSet_squareObs_zero_false (i : Fin 2) :
    identifiedSet squareObs i {0} (squareAssignZero false) = upperHalfᶜ := by
  simpa using identifiedSet_squareObs_zero_eq i false

/-- Identified locus for partial assignment `X = 1` (`S = {0}`) is `upperHalf`. -/
theorem identifiedSet_squareObs_zero_true (i : Fin 2) :
    identifiedSet squareObs i {0} (squareAssignZero true) = upperHalf := by
  simpa using identifiedSet_squareObs_zero_eq i true

/-- Identified locus for partial assignment `Y = 0` (`S = {1}`) is `upperRightTriangleᶜ`. -/
theorem identifiedSet_squareObs_one_false (i : Fin 2) :
    identifiedSet squareObs i {1} (squareAssignOne false) = upperRightTriangleᶜ := by
  simpa using identifiedSet_squareObs_one_eq i false

/-- Identified locus for partial assignment `Y = 1` (`S = {1}`) is `upperRightTriangle`. -/
theorem identifiedSet_squareObs_one_true (i : Fin 2) :
    identifiedSet squareObs i {1} (squareAssignOne true) = upperRightTriangle := by
  simpa using identifiedSet_squareObs_one_eq i true

/-- Area of the partial identified locus for `X = 0` is `1 / 2`. -/
theorem squareMeasure_real_identifiedSet_zero_false (i : Fin 2) :
    squareMeasure.real (identifiedSet squareObs i {0} (squareAssignZero false)) = 1 / 2 := by
  rw [identifiedSet_squareObs_zero_false, squareMeasure_real_upperHalf_compl]

/-- Area of the partial identified locus for `X = 1` is `1 / 2`. -/
theorem squareMeasure_real_identifiedSet_zero_true (i : Fin 2) :
    squareMeasure.real (identifiedSet squareObs i {0} (squareAssignZero true)) = 1 / 2 := by
  rw [identifiedSet_squareObs_zero_true, squareMeasure_real_upperHalf]

/-- Area of the partial identified locus for `Y = 0` is `1 / 2`. -/
theorem squareMeasure_real_identifiedSet_one_false (i : Fin 2) :
    squareMeasure.real (identifiedSet squareObs i {1} (squareAssignOne false)) = 1 / 2 := by
  rw [identifiedSet_squareObs_one_false, squareMeasure_real_upperRightTriangle_compl]

/-- Area of the partial identified locus for `Y = 1` is `1 / 2`. -/
theorem squareMeasure_real_identifiedSet_one_true (i : Fin 2) :
    squareMeasure.real (identifiedSet squareObs i {1} (squareAssignOne true)) = 1 / 2 := by
  rw [identifiedSet_squareObs_one_true, squareMeasure_real_upperRightTriangle]

end DetailedOCSExample

end Papers.arxiv_1907_01672
