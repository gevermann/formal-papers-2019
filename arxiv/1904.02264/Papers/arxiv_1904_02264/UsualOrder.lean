module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "Some Results on the
   Additivity and Multiplication Order Preserving Properties of Stochastic Orders" (manuscript
   title: "Some Results On the Primary Order Preserving Properties of Stochastic Orders"),
   arXiv:1904.02264 (v5), https://arxiv.org/abs/1904.02264, DOI:
   https://doi.org/10.3390/math10224362. Original paper copyright (c) 2019-2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1904_02264.Defs
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.StochasticOrder

/-!
# Order-Preserving Properties of the Usual Stochastic Order and Monotone Transformations

Formalizes Section 2 (Example 2.3 and Theorem 2.5 for `≤_st`, `≤_hr`, and `≤_lr`) and Section 3
(Theorem 3.1, Example 3.2, and Counterexamples 3.3, 3.4, and 3.5) of Mohsen Soltanifar,
*Some Results On the Primary Order Preserving Properties of Stochastic Orders*
(`arXiv:1904.02264v5`, *Mathematics* 2022, 10(22), 4362).

## Main declarations

* `Papers.arxiv_1904_02264.stochOrderLe_gaussianReal_iff`: Example 2.3 characterization of normal
  usual stochastic ordering (`N(μ₁, v₁) ≤_st N(μ₂, v₂) ↔ μ₁ ≤ μ₂ ∧ v₁ = v₂`).
* `Papers.arxiv_1904_02264.stochOrderLe_map_refl`,
  `Papers.arxiv_1904_02264.stochOrderLe_map_antisymm`,
  `Papers.arxiv_1904_02264.stochOrderLe_map_trans`: partial-order properties of `≤_st` up to
  equality in distribution.
* `Papers.arxiv_1904_02264.stochOrderLe_map_of_monotone`,
  `Papers.arxiv_1904_02264.hazardRateOrder_map_of_monotone`,
  `Papers.arxiv_1904_02264.likelihoodRatioOrder_map_of_monotone` (plus `*_comp_*` and
  `*_map_of_monotoneOn_Ioi` variants for positive laws): Theorem 2.5 monotone-map preservation.
* `Papers.arxiv_1904_02264.stochOrderLe_add_of_indepFun`,
  `Papers.arxiv_1904_02264.stochOrderLe_mul_of_indepFun`: Theorem 3.1 additivity and
  multiplicativity of `≤_st`.
* `Papers.arxiv_1904_02264.exGaussianMeasure`,
  `Papers.arxiv_1904_02264.stochOrderLe_exGaussianMeasure`,
  `Papers.arxiv_1904_02264.stochOrderLe_exGaussian_of_indepFun`: Example 3.2 Ex-Gaussian
  reaction-time sufficient condition.
* `Papers.arxiv_1904_02264.not_stochOrderLe_add_without_indep`: Counterexample 3.3 (necessity of
  independence for `≤_st` additivity).
* `Papers.arxiv_1904_02264.not_stochOrderLe_mul_without_indep`: Counterexample 3.4 (lognormal
  counterexample proving necessity of independence for `≤_st` multiplication).
* `Papers.arxiv_1904_02264.not_stochOrderLe_mul_without_pos`: Counterexample 3.5 (Gaussian ×
  Rademacher counterexample proving necessity of positivity of `Z` for `≤_st` multiplication).

## Source correspondence

Compiled source: `ManuscriptFile.tex` (`arXiv:1904.02264v5`):
* Section 2, Example 2.3 (lines 88–91): `stochOrderLe_gaussianReal_iff`.
* Section 2, Theorem 2.5 (lines 110–113): `stochOrderLe_map_of_monotone`,
  `hazardRateOrder_map_of_monotone`, `likelihoodRatioOrder_map_of_monotone`, their `*_comp_*`
  corollaries, and `*_map_of_monotoneOn_Ioi` variants for positive random variables.
* Section 3, Theorem 3.1 (lines 139–142): `cdf_conv_eq_integral`, `cdf_add_of_indepFun`,
  `stochOrderLe_conv_right`, `stochOrderLe_add_of_indepFun`, `cdf_mul_of_indepFun_nonneg`,
  `stochOrderLe_mul_of_indepFun`.
* Section 3, Example 3.2 (lines 144–147): `exGaussianMeasure`, `stochOrderLe_exGaussianMeasure`,
  `stochOrderLe_exGaussian_of_indepFun`.
* Section 3, Counterexample 3.3 & Figure 1(a) (lines 149–152): `gaussian_counterexample_laws`,
  `gaussian_counterexample_stochOrderLe`, `gaussian_counterexample_sum_laws`,
  `gaussian_counterexample_cdf_crossing`, `not_stochOrderLe_add_without_indep`.
* Section 3, Counterexample 3.4 (lines 154–157): `logNormal_counterexample_laws`,
  `logNormal_counterexample_stochOrderLe`, `not_stochOrderLe_mul_without_indep`.
* Section 3, Counterexample 3.5 & Figure 1(b) (lines 159–162): `rademacherMeasure`,
  `cdf_gaussian_mul_rademacher`, `gaussian_rademacher_cdf_crossing`,
  `not_stochOrderLe_mul_without_pos`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1904_02264

/-! ### Partial-Order Properties and Monotone-Map Preservation (Section 2) -/

section MonotonePreservation

/-- Reflexivity of the usual stochastic order for random variables. -/
theorem stochOrderLe_map_refl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    StochOrderLe (P.map X) (P.map X) :=
  stochOrderLe_refl (P.map X)

/-- Antisymmetry of the usual stochastic order up to equality in distribution (`P.map X = P.map Y`).
-/
theorem stochOrderLe_map_antisymm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : StochOrderLe (P.map X) (P.map Y)) (hYX : StochOrderLe (P.map Y) (P.map X)) :
    P.map X = P.map Y := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  exact Measure.eq_of_cdf_le_cdf_le (P.map X) (P.map Y)
    (stochOrderLe_iff_cdf_le.mp hXY) (stochOrderLe_iff_cdf_le.mp hYX)

/-- Transitivity of the usual stochastic order for random variables. -/
theorem stochOrderLe_map_trans {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z : Ω → ℝ} (hXY : StochOrderLe (P.map X) (P.map Y))
    (hYZ : StochOrderLe (P.map Y) (P.map Z)) :
    StochOrderLe (P.map X) (P.map Z) :=
  stochOrderLe_trans hXY hYZ

/-- Any monotone function `φ : ℝ → ℝ` preserves the usual stochastic order on Borel probability
measures. -/
theorem stochOrderLe_map_of_monotone {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {φ : ℝ → ℝ} (hφ : Monotone φ)
    (hμν : StochOrderLe μ ν) :
    StochOrderLe (μ.map φ) (ν.map φ) :=
  stochOrderLe_iff_cdf_le.mpr
    (Measure.cdf_map_le_cdf_map_of_monotone hφ (stochOrderLe_iff_cdf_le.mp hμν))

/-- If `X ≤_st Y` and `φ : ℝ → ℝ` is monotone, then `φ ∘ X ≤_st φ ∘ Y`. -/
theorem stochOrderLe_comp_of_monotone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {φ : ℝ → ℝ} (hφ : Monotone φ) (hXY : StochOrderLe (P.map X) (P.map Y)) :
    StochOrderLe (P.map (φ ∘ X)) (P.map (φ ∘ Y)) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  rw [← AEMeasurable.map_map_of_aemeasurable hφ.measurable.aemeasurable hX,
    ← AEMeasurable.map_map_of_aemeasurable hφ.measurable.aemeasurable hY]
  exact stochOrderLe_map_of_monotone hφ hXY

/-- Adding a deterministic real constant `c` preserves the usual stochastic order
(`X + c ≤_st Y + c`). -/
theorem stochOrderLe_add_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : StochOrderLe (P.map X) (P.map Y)) (c : ℝ) :
    StochOrderLe (P.map (fun ω ↦ X ω + c)) (P.map (fun ω ↦ Y ω + c)) :=
  stochOrderLe_comp_of_monotone hX hY (real_add_monotone c) hXY

/-- Multiplying by a nonnegative deterministic real constant `c` preserves the usual stochastic
order (`X * c ≤_st Y * c`). -/
theorem stochOrderLe_mul_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : StochOrderLe (P.map X) (P.map Y)) {c : ℝ} (hc : 0 ≤ c) :
    StochOrderLe (P.map (fun ω ↦ X ω * c)) (P.map (fun ω ↦ Y ω * c)) :=
  stochOrderLe_comp_of_monotone hX hY (fun _ _ h ↦ mul_le_mul_of_nonneg_right h hc) hXY

end MonotonePreservation

/-! ### Additivity and Multiplicativity of Usual Stochastic Order (Theorem 3.1) -/

section AdditivityAndMultiplicativity

/-- Convolution CDF identity for Borel probability measures on `ℝ`:
`cdf (μ ∗ η) t = ∫ z, cdf μ (t - z) ∂η`. -/
theorem cdf_conv_eq_integral {μ η : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] (t : ℝ) :
    cdf (μ ∗ η) t = ∫ z, cdf μ (t - z) ∂η := by
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ t} :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hInd_meas : Measurable ({p : ℝ × ℝ | p.1 + p.2 ≤ t}.indicator (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator hS
  have hInd_int : Integrable ({p : ℝ × ℝ | p.1 + p.2 ≤ t}.indicator (fun _ ↦ (1 : ℝ)))
      (μ.prod η) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hInd_meas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p.1 + p.2 ≤ t
    · simp [hp]
    · simp [hp]
  rw [cdf_eq_real, Measure.conv, measureReal_def,
    Measure.map_apply measurable_add measurableSet_Iic, ← measureReal_def]
  have hpre : (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Iic t = {p : ℝ × ℝ | p.1 + p.2 ≤ t} := rfl
  rw [hpre, ← integral_indicator_one hS]
  change ∫ p : ℝ × ℝ, {p : ℝ × ℝ | p.1 + p.2 ≤ t}.indicator (fun _ ↦ (1 : ℝ)) p ∂(μ.prod η) = _
  rw [integral_prod_symm _ hInd_int]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  have hslice : (fun x : ℝ ↦ {p : ℝ × ℝ | p.1 + p.2 ≤ t}.indicator (fun _ ↦ (1 : ℝ)) (x, z)) =
      (Iic (t - z)).indicator (1 : ℝ → ℝ) := by
    ext x
    by_cases hx : x ≤ t - z
    · have hxz : x + z ≤ t := by linarith
      simp [hx, hxz]
    · have hxz : ¬ x + z ≤ t := by linarith
      simp [hx, hxz]
  rw [hslice, integral_indicator_one measurableSet_Iic, cdf_eq_real]

/-- Independent-sum CDF identity: for independent `X, Z`,
`cdf (P.map (X + Z)) t = ∫ z, cdf (P.map X) (t - z) ∂(P.map Z)`. -/
theorem cdf_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hX : AEMeasurable X P) (hZ : AEMeasurable Z P)
    (hXZ : IndepFun X Z P) (t : ℝ) :
    cdf (P.map (X + Z)) t = ∫ z, cdf (P.map X) (t - z) ∂(P.map Z) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  have hconv : P.map (X + Z) = P.map X ∗ P.map Z := by
    rw [Measure.conv, ← hXZ.map_prod_eq_prod_map_map hX hZ,
      AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable (hX.prodMk hZ)]
    rfl
  rw [hconv]
  exact cdf_conv_eq_integral t

/-- Convolution on the right by a Borel probability measure preserves the usual stochastic order
`StochOrderLe`. -/
theorem stochOrderLe_conv_right {μ ν η : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (hμν : StochOrderLe μ ν) :
    StochOrderLe (μ ∗ η) (ν ∗ η) := by
  rw [stochOrderLe_iff_cdf_le]
  intro t
  rw [cdf_conv_eq_integral, cdf_conv_eq_integral]
  have hint : ∀ m : Measure ℝ, Integrable (fun z : ℝ ↦ cdf m (t - z)) η := fun m ↦ by
    have hmeas : Measurable (fun z : ℝ ↦ cdf m (t - z)) :=
      (monotone_cdf m).measurable.comp (measurable_const.sub measurable_id)
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (cdf_nonneg m _)]
    exact cdf_le_one m _
  exact integral_mono (hint ν) (hint μ) fun z ↦ (stochOrderLe_iff_cdf_le.mp hμν) (t - z)

/-- Additivity of the usual stochastic order: if `X ≤_st Y` and `Z` is independent of both `X`
and `Y`, then `X + Z ≤_st Y + Z`. -/
theorem stochOrderLe_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXZ : IndepFun X Z P) (hYZ : IndepFun Y Z P)
    (hXY : StochOrderLe (P.map X) (P.map Y)) :
    StochOrderLe (P.map (X + Z)) (P.map (Y + Z)) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  have hconvX : P.map (X + Z) = P.map X ∗ P.map Z := by
    rw [Measure.conv, ← hXZ.map_prod_eq_prod_map_map hX hZ,
      AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable (hX.prodMk hZ)]
    rfl
  have hconvY : P.map (Y + Z) = P.map Y ∗ P.map Z := by
    rw [Measure.conv, ← hYZ.map_prod_eq_prod_map_map hY hZ,
      AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable (hY.prodMk hZ)]
    rfl
  rw [hconvX, hconvY]
  exact stochOrderLe_conv_right hXY

/-- Product CDF identity for independent `X` and `0 ≤_st Z`, separating `{Z > 0}` from any atom
at `{Z = 0}`: `cdf (P.map (X * Z)) t` equals
`(∫ z in Ioi 0, cdf (P.map X) (t / z) ∂(P.map Z)) + if 0 ≤ t then (P.map Z).real {0} else 0`. -/
theorem cdf_mul_of_indepFun_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hX : AEMeasurable X P) (hZ : AEMeasurable Z P)
    (hXZ : IndepFun X Z P) (hZ0 : StochOrderLe (Measure.dirac 0) (P.map Z)) (t : ℝ) :
    cdf (P.map (X * Z)) t =
      (∫ z in Ioi 0, cdf (P.map X) (t / z) ∂(P.map Z)) +
        if 0 ≤ t then (P.map Z).real {0} else 0 := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  have hZ_Iio : (P.map Z) (Iio 0) = 0 := stochOrderLe_dirac_zero_iff.mp hZ0
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 ≤ t} :=
    measurableSet_le (measurable_fst.mul measurable_snd) measurable_const
  have hInd_meas : Measurable ({p : ℝ × ℝ | p.1 * p.2 ≤ t}.indicator (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator hS
  have hInd_int : Integrable ({p : ℝ × ℝ | p.1 * p.2 ≤ t}.indicator (fun _ ↦ (1 : ℝ)))
      ((P.map X).prod (P.map Z)) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hInd_meas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p.1 * p.2 ≤ t <;> simp [hp]
  have hmap_mul : P.map (X * Z) = ((P.map X).prod (P.map Z)).map (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
    rw [← hXZ.map_prod_eq_prod_map_map hX hZ,
      AEMeasurable.map_map_of_aemeasurable measurable_mul.aemeasurable (hX.prodMk hZ)]
    rfl
  rw [hmap_mul, cdf_eq_real, measureReal_def,
    Measure.map_apply measurable_mul measurableSet_Iic, ← measureReal_def]
  have hpre : (fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Iic t = {p : ℝ × ℝ | p.1 * p.2 ≤ t} := rfl
  rw [hpre, ← integral_indicator_one hS]
  change ∫ p : ℝ × ℝ, {p : ℝ × ℝ | p.1 * p.2 ≤ t}.indicator (fun _ ↦ (1 : ℝ)) p
      ∂((P.map X).prod (P.map Z)) = _
  rw [integral_prod_symm _ hInd_int]
  set g : ℝ → ℝ := fun z ↦
    ∫ x, {p : ℝ × ℝ | p.1 * p.2 ≤ t}.indicator (fun _ ↦ (1 : ℝ)) (x, z) ∂(P.map X)
  have hg_int : Integrable g (P.map Z) := hInd_int.integral_prod_right
  have hg_Ioi : ∀ z ∈ Ioi (0 : ℝ), g z = cdf (P.map X) (t / z) := fun z hz ↦ by
    have hslice : (fun x : ℝ ↦ {p : ℝ × ℝ | p.1 * p.2 ≤ t}.indicator (fun _ ↦ (1 : ℝ)) (x, z)) =
        (Iic (t / z)).indicator (1 : ℝ → ℝ) := by
      ext x
      by_cases hx : x ≤ t / z
      · have hxz : x * z ≤ t := (le_div_iff₀ hz).mp hx
        simp [hx, hxz]
      · have hxz : ¬ x * z ≤ t := fun h ↦ hx ((le_div_iff₀ hz).mpr h)
        simp [hx, hxz]
    dsimp only [g]
    rw [hslice, integral_indicator_one measurableSet_Iic, cdf_eq_real]
  have hg_zero : g 0 = if 0 ≤ t then 1 else 0 := by
    dsimp only [g]
    split_ifs with ht
    · have h1 : (fun x : ℝ ↦ {p : ℝ × ℝ | p.1 * p.2 ≤ t}.indicator (fun _ ↦ (1 : ℝ)) (x, 0)) =
          fun _ ↦ (1 : ℝ) := by ext x; simp [ht]
      rw [h1, integral_const, probReal_univ, smul_eq_mul, mul_one]
    · have h0 : (fun x : ℝ ↦ {p : ℝ × ℝ | p.1 * p.2 ≤ t}.indicator (fun _ ↦ (1 : ℝ)) (x, 0)) =
          fun _ ↦ (0 : ℝ) := by ext x; simp [ht]
      rw [h0, integral_zero]
  have hIci_ae : (Ici (0 : ℝ) : Set ℝ) =ᵐ[P.map Z] univ := by
    rw [ae_eq_univ, compl_Ici]
    exact hZ_Iio
  have hsplit : Ici (0 : ℝ) = Ioi (0 : ℝ) ∪ ({0} : Set ℝ) := by
    ext z; simp [le_iff_lt_or_eq, eq_comm]
  have hdisj : Disjoint (Ioi (0 : ℝ)) ({0} : Set ℝ) := by
    simp [Set.disjoint_singleton_right]
  have hsing : ∫ z in ({0} : Set ℝ), g z ∂(P.map Z) =
      if 0 ≤ t then (P.map Z).real {0} else 0 := by
    rw [setIntegral_congr_fun (measurableSet_singleton 0) (f := g) (g := fun _ ↦ g 0)
        (fun z hz ↦ by rw [mem_singleton_iff.mp hz]),
      setIntegral_const, hg_zero, smul_eq_mul]
    split_ifs <;> simp
  calc ∫ z, g z ∂(P.map Z)
      = ∫ z in Ici 0, g z ∂(P.map Z) := by
        rw [setIntegral_congr_set hIci_ae, setIntegral_univ]
    _ = (∫ z in Ioi 0, g z ∂(P.map Z)) + ∫ z in ({0} : Set ℝ), g z ∂(P.map Z) := by
        rw [hsplit, setIntegral_union hdisj (measurableSet_singleton 0)
          hg_int.integrableOn hg_int.integrableOn]
    _ = (∫ z in Ioi 0, cdf (P.map X) (t / z) ∂(P.map Z)) +
          if 0 ≤ t then (P.map Z).real {0} else 0 := by
        rw [setIntegral_congr_fun measurableSet_Ioi hg_Ioi, hsing]

/-- Multiplicativity of the usual stochastic order: if `X ≤_st Y`, `0 ≤_st Z`, and `Z` is
independent of both `X` and `Y`, then `X * Z ≤_st Y * Z`. -/
theorem stochOrderLe_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXZ : IndepFun X Z P) (hYZ : IndepFun Y Z P)
    (hXY : StochOrderLe (P.map X) (P.map Y))
    (hZ0 : StochOrderLe (Measure.dirac 0) (P.map Z)) :
    StochOrderLe (P.map (X * Z)) (P.map (Y * Z)) := by
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  rw [stochOrderLe_iff_cdf_le]
  intro t
  rw [cdf_mul_of_indepFun_nonneg hX hZ hXZ hZ0 t, cdf_mul_of_indepFun_nonneg hY hZ hYZ hZ0 t]
  have hint : ∀ m : Measure ℝ, IntegrableOn (fun z : ℝ ↦ cdf m (t / z)) (Ioi 0) (P.map Z) :=
    fun m ↦ by
      have hmeas : Measurable (fun z : ℝ ↦ cdf m (t / z)) :=
        (monotone_cdf m).measurable.comp (measurable_const.div measurable_id)
      refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (cdf_nonneg m _)]
      exact cdf_le_one m _
  have hmono :
      ∫ z in Ioi 0, cdf (P.map Y) (t / z) ∂(P.map Z) ≤
        ∫ z in Ioi 0, cdf (P.map X) (t / z) ∂(P.map Z) :=
    setIntegral_mono_on (hint (P.map Y)) (hint (P.map X)) measurableSet_Ioi
      fun z _ ↦ (stochOrderLe_iff_cdf_le.mp hXY) (t / z)
  linarith

end AdditivityAndMultiplicativity

/-! ### Counterexample 3.3: Necessity of Independence for Additivity -/

section IndependenceCounterexample

/-- Variance parameter `1 / 2` as an element of `ℝ≥0` for the Gaussian additivity counterexample. -/
noncomputable def halfNNReal : ℝ≥0 :=
  ⟨1 / 2, by norm_num⟩

/-- Definitional unfolding of `halfNNReal`. -/
theorem halfNNReal_def : halfNNReal = ⟨1 / 2, by norm_num⟩ := by rfl

/-- Real coercion of `halfNNReal`. -/
@[simp, grind =]
theorem halfNNReal_coe : (halfNNReal : ℝ) = 1 / 2 := by
  rw [halfNNReal_def]
  rfl

/-- Nonzero witness for `halfNNReal`. -/
theorem halfNNReal_ne_zero : halfNNReal ≠ 0 := by
  intro h
  have h1 : (halfNNReal : ℝ) = 0 := congrArg NNReal.toReal h
  rw [halfNNReal_coe] at h1
  norm_num at h1

/-- Product probability measure `N(0, 1/2) × N(1, 1/2)` on `ℝ × ℝ` witnessing the necessity of
independence for additivity of the usual stochastic order. -/
noncomputable def gaussianCounterexampleMeasure : Measure (ℝ × ℝ) :=
  (gaussianReal 0 halfNNReal).prod (gaussianReal 1 halfNNReal)

/-- Definitional unfolding of `gaussianCounterexampleMeasure`. -/
theorem gaussianCounterexampleMeasure_def :
    gaussianCounterexampleMeasure =
      (gaussianReal 0 halfNNReal).prod (gaussianReal 1 halfNNReal) := by
  rfl

/-- `gaussianCounterexampleMeasure` is a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_gaussianCounterexampleMeasure :
    IsProbabilityMeasure gaussianCounterexampleMeasure := by
  rw [gaussianCounterexampleMeasure_def]
  infer_instance

/-- Marginal laws and independence of `X = Prod.fst ~ N(0, 1/2)` and `Y = Prod.snd ~ N(1, 1/2)`
under `gaussianCounterexampleMeasure`. -/
theorem gaussian_counterexample_laws :
    HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 halfNNReal) gaussianCounterexampleMeasure ∧
      HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 1 halfNNReal) gaussianCounterexampleMeasure ∧
      IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) gaussianCounterexampleMeasure := by
  refine ⟨⟨measurable_fst.aemeasurable, ?_⟩, ⟨measurable_snd.aemeasurable, ?_⟩, ?_⟩
  · rw [gaussianCounterexampleMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
  · rw [gaussianCounterexampleMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]
  · rw [gaussianCounterexampleMeasure_def]
    exact indepFun_prod measurable_id measurable_id

/-- Under `gaussianCounterexampleMeasure`, `X ~ N(0, 1/2)` and `Y ~ N(1, 1/2)` satisfy
`X ≤_st Y`. -/
theorem gaussian_counterexample_stochOrderLe :
    StochOrderLe (gaussianCounterexampleMeasure.map (Prod.fst : ℝ × ℝ → ℝ))
      (gaussianCounterexampleMeasure.map (Prod.snd : ℝ × ℝ → ℝ)) := by
  obtain ⟨hX, hY, _⟩ := gaussian_counterexample_laws
  rw [hX.map_eq, hY.map_eq, stochOrderLe_iff_cdf_le]
  intro t
  rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 1 halfNNReal_ne_zero t,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 halfNNReal_ne_zero t, sub_zero]
  have hsqrt : (0 : ℝ) < Real.sqrt (halfNNReal : ℝ) := by
    rw [halfNNReal_coe]
    positivity
  exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
    (div_le_div_of_nonneg_right (by linarith) hsqrt.le)

/-- Taking `Z = -X` under `gaussianCounterexampleMeasure` yields `X + Z = 0 ~ δ_0` and
`Y + Z = Y - X ~ N(1, 1)`. -/
theorem gaussian_counterexample_sum_laws :
    HasLaw ((Prod.fst : ℝ × ℝ → ℝ) + (-(Prod.fst : ℝ × ℝ → ℝ)))
        (Measure.dirac 0) gaussianCounterexampleMeasure ∧
      HasLaw ((Prod.snd : ℝ × ℝ → ℝ) + (-(Prod.fst : ℝ × ℝ → ℝ)))
        (gaussianReal 1 1) gaussianCounterexampleMeasure := by
  have : IsProbabilityMeasure gaussianCounterexampleMeasure :=
    isProbabilityMeasure_gaussianCounterexampleMeasure
  obtain ⟨hX, hY, hXY⟩ := gaussian_counterexample_laws
  have hnegX : HasLaw (-(Prod.fst : ℝ × ℝ → ℝ))
      (gaussianReal 0 halfNNReal) gaussianCounterexampleMeasure := by
    simpa using gaussianReal_neg hX
  have hind : IndepFun (Prod.snd : ℝ × ℝ → ℝ) (-(Prod.fst : ℝ × ℝ → ℝ))
      gaussianCounterexampleMeasure :=
    hXY.symm.comp measurable_id measurable_neg
  refine ⟨⟨(measurable_fst.add measurable_fst.neg).aemeasurable, ?_⟩,
    ⟨(measurable_snd.add measurable_fst.neg).aemeasurable, ?_⟩⟩
  · have h0 : ((Prod.fst : ℝ × ℝ → ℝ) + (-(Prod.fst : ℝ × ℝ → ℝ))) = fun _ ↦ (0 : ℝ) := by
      ext p; simp
    rw [h0, Measure.map_const, measure_univ, one_smul]
  · have hsum := gaussianReal_add_gaussianReal_of_indepFun hind hY hnegX
    have hv : halfNNReal + halfNNReal = (1 : ℝ≥0) := by
      ext
      simp only [NNReal.coe_add, halfNNReal_coe, NNReal.coe_one]
      norm_num
    simpa [add_zero, hv] using hsum

/-- CDF crossing of `X + (-X) ~ δ_0` and `Y + (-X) ~ N(1, 1)`: `F_0(t) = 0 < Φ(t - 1) = F_{Y-X}(t)`
for `t < 0` and `F_0(t) = 1 > Φ(t - 1) = F_{Y-X}(t)` for `t ≥ 0`. -/
theorem gaussian_counterexample_cdf_crossing :
    (∀ t : ℝ, t < 0 →
      cdf (gaussianCounterexampleMeasure.map
          ((Prod.fst : ℝ × ℝ → ℝ) + (-(Prod.fst : ℝ × ℝ → ℝ)))) t = 0 ∧
        0 < cdf (gaussianCounterexampleMeasure.map
          ((Prod.snd : ℝ × ℝ → ℝ) + (-(Prod.fst : ℝ × ℝ → ℝ)))) t) ∧
    (∀ t : ℝ, 0 ≤ t →
      cdf (gaussianCounterexampleMeasure.map
          ((Prod.fst : ℝ × ℝ → ℝ) + (-(Prod.fst : ℝ × ℝ → ℝ)))) t = 1 ∧
        cdf (gaussianCounterexampleMeasure.map
          ((Prod.snd : ℝ × ℝ → ℝ) + (-(Prod.fst : ℝ × ℝ → ℝ)))) t < 1) := by
  obtain ⟨h0, h1⟩ := gaussian_counterexample_sum_laws
  rw [h0.map_eq, h1.map_eq]
  refine ⟨fun t ht ↦ ⟨?_, TauCeti.Probability.cdf_gaussianReal_pos 1 one_ne_zero t⟩,
    fun t ht ↦ ⟨?_, TauCeti.Probability.cdf_gaussianReal_lt_one 1 one_ne_zero t⟩⟩
  · have hS := survivalFun_dirac (0 : ℝ) t
    rw [survivalFun_def, ite_eq_left ht] at hS
    linarith
  · have hS := survivalFun_dirac (0 : ℝ) t
    rw [survivalFun_def, ite_eq_right (not_lt.mpr ht)] at hS
    linarith

/-- Without independence, `X ≤_st Y` does not imply `X + Z ≤_st Y + Z`. -/
theorem not_stochOrderLe_add_without_indep :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y Z : Ω → ℝ),
      Measurable X ∧ Measurable Y ∧ Measurable Z ∧
        StochOrderLe (P.map X) (P.map Y) ∧ ¬ StochOrderLe (P.map (X + Z)) (P.map (Y + Z)) := by
  refine ⟨ℝ × ℝ, inferInstance, gaussianCounterexampleMeasure,
    isProbabilityMeasure_gaussianCounterexampleMeasure,
    Prod.fst, Prod.snd, -Prod.fst, measurable_fst, measurable_snd, measurable_fst.neg,
    gaussian_counterexample_stochOrderLe, ?_⟩
  intro hle
  have hcross := gaussian_counterexample_cdf_crossing.1 (-1) (by norm_num)
  have hcdf := (stochOrderLe_iff_cdf_le.mp hle) (-1)
  linarith [hcross.1, hcross.2]

end IndependenceCounterexample

/-! ### Normal Stochastic Order Characterization (Example 2.3) -/

section NormalExample

/-- **Example 2.3**: Two normal distributions satisfy `N(μ₁, v₁) ≤_st N(μ₂, v₂)` if and only if
`μ₁ ≤ μ₂` and `v₁ = v₂`. -/
theorem stochOrderLe_gaussianReal_iff {μ₁ μ₂ : ℝ} {v₁ v₂ : ℝ≥0} :
    StochOrderLe (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂) ↔ μ₁ ≤ μ₂ ∧ v₁ = v₂ := by
  constructor
  · intro hst
    have hcdf := stochOrderLe_iff_cdf_le.mp hst
    by_cases hv₁ : v₁ = 0
    · by_cases hv₂ : v₂ = 0
      · subst hv₁; subst hv₂
        rw [gaussianReal_zero_var, gaussianReal_zero_var, stochOrderLe_dirac_iff] at hst
        exact ⟨hst, rfl⟩
      · exfalso
        have hlt := hcdf (μ₁ - 1)
        rw [hv₁, gaussianReal_zero_var] at hlt
        have hS := survivalFun_dirac μ₁ (μ₁ - 1)
        rw [survivalFun_def, ite_eq_left (by linarith : μ₁ - 1 < μ₁)] at hS
        have hpos := TauCeti.Probability.cdf_gaussianReal_pos μ₂ hv₂ (μ₁ - 1)
        linarith
    · by_cases hv₂ : v₂ = 0
      · exfalso
        have hlt := hcdf μ₂
        rw [hv₂, gaussianReal_zero_var] at hlt
        have hS := survivalFun_dirac μ₂ μ₂
        rw [survivalFun_def, ite_eq_right (lt_irrefl μ₂)] at hS
        have hlt1 := TauCeti.Probability.cdf_gaussianReal_lt_one μ₁ hv₁ μ₂
        linarith
      · have hs₁ : (0 : ℝ) < Real.sqrt (v₁ : ℝ) :=
          Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁))
        have hs₂ : (0 : ℝ) < Real.sqrt (v₂ : ℝ) :=
          Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂))
        have hlin : ∀ t : ℝ, (t - μ₂) / Real.sqrt (v₂ : ℝ) ≤ (t - μ₁) / Real.sqrt (v₁ : ℝ) := by
          intro t
          have ht := hcdf t
          rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ₂ hv₂ t,
            TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ₁ hv₁ t] at ht
          exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le.mp ht
        have hcross : ∀ t : ℝ,
            (Real.sqrt (v₁ : ℝ) - Real.sqrt (v₂ : ℝ)) * t ≤
              Real.sqrt (v₁ : ℝ) * μ₂ - Real.sqrt (v₂ : ℝ) * μ₁ := by
          intro t
          have ht := (div_le_div_iff₀ hs₂ hs₁).mp (hlin t)
          linarith
        have hsqrt_eq : Real.sqrt (v₁ : ℝ) = Real.sqrt (v₂ : ℝ) := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · set d : ℝ := Real.sqrt (v₂ : ℝ) - Real.sqrt (v₁ : ℝ) with hd_def
            have hd : 0 < d := by rw [hd_def]; linarith
            let c := Real.sqrt (v₁ : ℝ) * μ₂ - Real.sqrt (v₂ : ℝ) * μ₁
            have h := hcross (-(|c| + 1) / d)
            have hmul : (Real.sqrt (v₁ : ℝ) - Real.sqrt (v₂ : ℝ)) * (-(|c| + 1) / d) =
                |c| + 1 := by
              have hneg : Real.sqrt (v₁ : ℝ) - Real.sqrt (v₂ : ℝ) = -d := by rw [hd_def]; ring
              rw [hneg]
              field_simp [hd.ne']
            linarith [le_abs_self c]
          · set d : ℝ := Real.sqrt (v₁ : ℝ) - Real.sqrt (v₂ : ℝ) with hd_def
            have hd : 0 < d := by rw [hd_def]; linarith
            let c := Real.sqrt (v₁ : ℝ) * μ₂ - Real.sqrt (v₂ : ℝ) * μ₁
            have h := hcross ((|c| + 1) / d)
            have hmul : (Real.sqrt (v₁ : ℝ) - Real.sqrt (v₂ : ℝ)) * ((|c| + 1) / d) =
                |c| + 1 := by
              rw [← hd_def]
              field_simp [hd.ne']
            linarith [le_abs_self c]
        have hv_eq : v₁ = v₂ := by
          ext
          have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hsqrt_eq
          simpa only [Real.sq_sqrt (NNReal.coe_nonneg _)] using hsq
        have hμ : μ₁ ≤ μ₂ := by
          have h0 := hcross 0
          rw [hsqrt_eq, sub_self, zero_mul] at h0
          nlinarith
        exact ⟨hμ, hv_eq⟩
  · rintro ⟨hμ, rfl⟩
    by_cases hv : v₁ = 0
    · subst hv
      rw [gaussianReal_zero_var, gaussianReal_zero_var, stochOrderLe_dirac_iff]
      exact hμ
    · rw [stochOrderLe_iff_cdf_le]
      intro t
      rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ₂ hv t,
        TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ₁ hv t]
      have hs : (0 : ℝ) < Real.sqrt (v₁ : ℝ) :=
        Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
      exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
        (div_le_div_of_nonneg_right (by linarith) hs.le)

end NormalExample

/-! ### Theorem 2.5: Monotone-Map Preservation for `≤_st`, `≤_hr`, and `≤_lr` -/

section MonotonePreservationAllOrders

private lemma isUpperSet_eq_Ioi_or_Ici {U : Set ℝ} (hU : IsUpperSet U)
    (hne : U.Nonempty) (hnu : U ≠ univ) :
    U = Ioi (sInf U) ∨ U = Ici (sInf U) := by
  have hbdd : BddBelow U := by
    obtain ⟨x₀, hx₀⟩ : (Uᶜ).Nonempty := nonempty_compl.mpr hnu
    refine ⟨x₀, fun u hu ↦ ?_⟩
    by_contra hlt
    exact hx₀ (hU (le_of_not_ge hlt) hu)
  by_cases hmem : sInf U ∈ U
  · right
    ext x
    constructor
    · exact fun hx ↦ csInf_le hbdd hx
    · exact fun hx ↦ hU hx hmem
  · left
    ext x
    constructor
    · intro hx
      exact lt_of_le_of_ne (csInf_le hbdd hx) (fun heq ↦ hmem (heq ▸ hx))
    · intro hx
      obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt hne hx
      exact hU hux.le hu

private lemma tendsto_survivalFun_sub_inv (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    Tendsto (fun n : ℕ ↦ survivalFun μ (c - 1 / ((n : ℝ) + 1))) atTop (𝓝 (μ.real (Ici c))) := by
  have hIci : Ici c = ⋂ n : ℕ, Ioi (c - 1 / ((n : ℝ) + 1)) := by
    ext x
    simp only [mem_Ici, mem_iInter, mem_Ioi]
    constructor
    · intro hx n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro h
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      linarith [h n]
  have hanti : Antitone (fun n : ℕ ↦ Ioi (c - 1 / ((n : ℝ) + 1))) := by
    intro m n hmn x hx
    simp only [mem_Ioi] at hx ⊢
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    linarith
  have hlim_enn : Tendsto (fun n : ℕ ↦ μ (Ioi (c - 1 / ((n : ℝ) + 1)))) atTop (𝓝 (μ (Ici c))) := by
    rw [hIci]
    exact tendsto_measure_iInter_atTop (fun n ↦ measurableSet_Ioi.nullMeasurableSet) hanti
      ⟨0, measure_ne_top μ _⟩
  have hlim_real := (ENNReal.continuousAt_toReal (measure_ne_top μ (Ici c))).tendsto.comp hlim_enn
  refine hlim_real.congr fun n ↦ ?_
  rw [Function.comp_apply, survivalFun_eq_measureReal_Ioi, measureReal_def]

private lemma upperSet_measureReal_le_of_stochOrderLe {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hst : StochOrderLe μ ν)
    {U : Set ℝ} (hU : IsUpperSet U) :
    μ.real U ≤ ν.real U := by
  by_cases hne : U.Nonempty
  · by_cases hnu : U = univ
    · simp [hnu]
    · rcases isUpperSet_eq_Ioi_or_Ici hU hne hnu with hIoi | hIci
      · rw [hIoi, ← survivalFun_eq_measureReal_Ioi, ← survivalFun_eq_measureReal_Ioi]
        exact (stochOrderLe_iff.mp hst) (sInf U)
      · rw [hIci]
        exact le_of_tendsto_of_tendsto
          (tendsto_survivalFun_sub_inv μ (sInf U))
          (tendsto_survivalFun_sub_inv ν (sInf U))
          (Eventually.of_forall fun n ↦ (stochOrderLe_iff.mp hst) _)
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma upperSet_mul_le_of_hazardRateOrder {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hhr : HazardRateOrder μ ν)
    {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsUpperSet V) (hUV : U ⊆ V) :
    μ.real U * ν.real V ≤ μ.real V * ν.real U := by
  by_cases hU_ne : U.Nonempty
  · by_cases hV_u : V = univ
    · subst hV_u
      simp only [probReal_univ, mul_one, one_mul]
      exact upperSet_measureReal_le_of_stochOrderLe hhr.stochOrderLe hU
    · have hV_ne : V.Nonempty := hU_ne.mono hUV
      have hU_nu : U ≠ univ := fun h ↦ hV_u (eq_univ_of_subset (h ▸ hUV) (by simp))
      have hV_bdd : BddBelow V := by
        obtain ⟨x₀, hx₀⟩ : (Vᶜ).Nonempty := nonempty_compl.mpr hV_u
        exact ⟨x₀, fun v hv ↦ by by_contra hlt; exact hx₀ (hV (le_of_not_ge hlt) hv)⟩
      have hinf_le : sInf V ≤ sInf U := csInf_le_csInf hV_bdd hU_ne hUV
      rcases isUpperSet_eq_Ioi_or_Ici hU hU_ne hU_nu with hU_Ioi | hU_Ici <;>
        rcases isUpperSet_eq_Ioi_or_Ici hV hV_ne hV_u with hV_Ioi | hV_Ici
      · rw [hU_Ioi, hV_Ioi, ← survivalFun_eq_measureReal_Ioi, ← survivalFun_eq_measureReal_Ioi,
          ← survivalFun_eq_measureReal_Ioi, ← survivalFun_eq_measureReal_Ioi]
        exact (hazardRateOrder_iff.mp hhr) hinf_le
      · rw [hU_Ioi, hV_Ici, ← survivalFun_eq_measureReal_Ioi, ← survivalFun_eq_measureReal_Ioi]
        refine le_of_tendsto_of_tendsto
          (tendsto_const_nhds.mul (tendsto_survivalFun_sub_inv ν (sInf V)))
          ((tendsto_survivalFun_sub_inv μ (sInf V)).mul tendsto_const_nhds)
          (Eventually.of_forall fun n ↦ (hazardRateOrder_iff.mp hhr) ?_)
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · have hlt : sInf V < sInf U := by
          refine lt_of_le_of_ne hinf_le fun heq ↦ ?_
          have hmem_U : sInf U ∈ U := hU_Ici.symm.subset self_mem_Ici
          have hmem_V : sInf V ∈ V := heq ▸ hUV hmem_U
          have hmem_Ioi : sInf V ∈ Ioi (sInf V) := hV_Ioi.subset hmem_V
          exact lt_irrefl (sInf V) hmem_Ioi
        rw [hU_Ici, hV_Ioi, ← survivalFun_eq_measureReal_Ioi, ← survivalFun_eq_measureReal_Ioi]
        refine le_of_tendsto_of_tendsto
          ((tendsto_survivalFun_sub_inv μ (sInf U)).mul tendsto_const_nhds)
          (tendsto_const_nhds.mul (tendsto_survivalFun_sub_inv ν (sInf U))) ?_
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        filter_upwards [eventually_ge_atTop N] with n hn
        have hdiv_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by gcongr)
        exact (hazardRateOrder_iff.mp hhr) (by linarith)
      · rw [hU_Ici, hV_Ici]
        refine le_of_tendsto_of_tendsto
          ((tendsto_survivalFun_sub_inv μ (sInf U)).mul (tendsto_survivalFun_sub_inv ν (sInf V)))
          ((tendsto_survivalFun_sub_inv μ (sInf V)).mul (tendsto_survivalFun_sub_inv ν (sInf U)))
          (Eventually.of_forall fun n ↦ (hazardRateOrder_iff.mp hhr) (by linarith))
  · rw [not_nonempty_iff_eq_empty.mp hU_ne]
    simp

private lemma measure_eq_inter_of_compl_null {m : Measure ℝ} {A S : Set ℝ}
    (hA : MeasurableSet A) (hS : MeasurableSet S) (hm : m Sᶜ = 0) :
    m A = m (A ∩ S) := by
  have hdiff : A \ (A ∩ S) ⊆ Sᶜ := fun x hx hxS ↦ hx.2 ⟨hx.1, hxS⟩
  have hnull := measure_mono_null hdiff hm
  have hunion : (A ∩ S) ∪ (A \ (A ∩ S)) = A := Set.union_sdiff_cancel inter_subset_left
  calc m A = m ((A ∩ S) ∪ (A \ (A ∩ S))) := by rw [hunion]
    _ = m (A ∩ S) + m (A \ (A ∩ S)) :=
        measure_union disjoint_sdiff_self_right (hA.diff (hA.inter hS))
    _ = m (A ∩ S) := by rw [hnull, add_zero]

/-- **Theorem 2.5 (`≤_st` on positive laws)**: Any function monotone on `(0, ∞)` preserves
`StochOrderLe` for probability measures supported on `(0, ∞)`. -/
theorem stochOrderLe_map_of_monotoneOn_Ioi {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Iic 0) = 0) (hν0 : ν (Iic 0) = 0)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_mono : MonotoneOn φ (Ioi 0))
    (hμν : StochOrderLe μ ν) :
    StochOrderLe (μ.map φ) (ν.map φ) := by
  have : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
  rw [stochOrderLe_iff]
  intro t
  have hU_upper : IsUpperSet (φ ⁻¹' Ioi t ∩ Ioi 0) := by
    intro x y hxy hx
    have hy0 : (0 : ℝ) < y := lt_of_lt_of_le hx.2 hxy
    exact ⟨lt_of_lt_of_le hx.1 (hφ_mono hx.2 hy0 hxy), hy0⟩
  have hμ_eq : survivalFun (μ.map φ) t = μ.real (φ ⁻¹' Ioi t ∩ Ioi 0) := by
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
      Measure.map_apply hφ_meas measurableSet_Ioi,
      measure_eq_inter_of_compl_null (hφ_meas measurableSet_Ioi) measurableSet_Ioi
        (by simpa [compl_Ioi] using hμ0),
      ← measureReal_def]
  have hν_eq : survivalFun (ν.map φ) t = ν.real (φ ⁻¹' Ioi t ∩ Ioi 0) := by
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
      Measure.map_apply hφ_meas measurableSet_Ioi,
      measure_eq_inter_of_compl_null (hφ_meas measurableSet_Ioi) measurableSet_Ioi
        (by simpa [compl_Ioi] using hν0),
      ← measureReal_def]
  rw [hμ_eq, hν_eq]
  exact upperSet_measureReal_le_of_stochOrderLe hμν hU_upper

/-- **Theorem 2.5 (`≤_hr` branch)**: Any monotone function `φ : ℝ → ℝ` preserves full-line
`HazardRateOrder` on Borel probability measures. -/
theorem hazardRateOrder_map_of_monotone {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {φ : ℝ → ℝ} (hφ : Monotone φ)
    (hμν : HazardRateOrder μ ν) :
    HazardRateOrder (μ.map φ) (ν.map φ) := by
  rw [hazardRateOrder_iff]
  intro s t hst
  have hU : IsUpperSet (φ ⁻¹' Ioi t) := fun x y hxy hx ↦ lt_of_lt_of_le hx (hφ hxy)
  have hV : IsUpperSet (φ ⁻¹' Ioi s) := fun x y hxy hx ↦ lt_of_lt_of_le hx (hφ hxy)
  have hUV : φ ⁻¹' Ioi t ⊆ φ ⁻¹' Ioi s := fun x hx ↦ lt_of_le_of_lt hst hx
  have hmap : ∀ (m : Measure ℝ) [IsProbabilityMeasure m] (r : ℝ),
      survivalFun (m.map φ) r = m.real (φ ⁻¹' Ioi r) := by
    intro m _ r
    have : IsProbabilityMeasure (m.map φ) :=
      (Measure.isProbabilityMeasure_map_iff hφ.measurable.aemeasurable).mpr inferInstance
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
      Measure.map_apply hφ.measurable measurableSet_Ioi, ← measureReal_def]
  rw [hmap μ t, hmap ν s, hmap μ s, hmap ν t]
  exact upperSet_mul_le_of_hazardRateOrder hμν hU hV hUV

/-- **Theorem 2.5 (`≤_hr` random-variable form)**: If `X ≤_hr Y` and `φ : ℝ → ℝ` is monotone,
then `φ ∘ X ≤_hr φ ∘ Y`. -/
theorem hazardRateOrder_comp_of_monotone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {φ : ℝ → ℝ} (hφ : Monotone φ) (hXY : HazardRateOrder (P.map X) (P.map Y)) :
    HazardRateOrder (P.map (φ ∘ X)) (P.map (φ ∘ Y)) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  rw [← AEMeasurable.map_map_of_aemeasurable hφ.measurable.aemeasurable hX,
    ← AEMeasurable.map_map_of_aemeasurable hφ.measurable.aemeasurable hY]
  exact hazardRateOrder_map_of_monotone hφ hXY

/-- **Theorem 2.5 (`≤_hr` on positive laws)**: Any function monotone on `(0, ∞)` preserves
`HazardRateOrder` for probability measures supported on `(0, ∞)`. -/
theorem hazardRateOrder_map_of_monotoneOn_Ioi {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Iic 0) = 0) (hν0 : ν (Iic 0) = 0)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_mono : MonotoneOn φ (Ioi 0))
    (hμν : HazardRateOrder μ ν) :
    HazardRateOrder (μ.map φ) (ν.map φ) := by
  rw [hazardRateOrder_iff]
  intro s t hst
  have hU : IsUpperSet (φ ⁻¹' Ioi t ∩ Ioi 0) := fun x y hxy hx ↦
    ⟨lt_of_lt_of_le hx.1 (hφ_mono hx.2 (lt_of_lt_of_le hx.2 hxy) hxy), lt_of_lt_of_le hx.2 hxy⟩
  have hV : IsUpperSet (φ ⁻¹' Ioi s ∩ Ioi 0) := fun x y hxy hx ↦
    ⟨lt_of_lt_of_le hx.1 (hφ_mono hx.2 (lt_of_lt_of_le hx.2 hxy) hxy), lt_of_lt_of_le hx.2 hxy⟩
  have hUV : φ ⁻¹' Ioi t ∩ Ioi 0 ⊆ φ ⁻¹' Ioi s ∩ Ioi 0 := fun x hx ↦
    ⟨lt_of_le_of_lt hst hx.1, hx.2⟩
  have hmap : ∀ (m : Measure ℝ) [IsProbabilityMeasure m], m (Iic 0) = 0 → ∀ r : ℝ,
      survivalFun (m.map φ) r = m.real (φ ⁻¹' Ioi r ∩ Ioi 0) := by
    intro m _ hm0 r
    have : IsProbabilityMeasure (m.map φ) :=
      (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
      Measure.map_apply hφ_meas measurableSet_Ioi,
      measure_eq_inter_of_compl_null (hφ_meas measurableSet_Ioi) measurableSet_Ioi
        (by simpa [compl_Ioi] using hm0),
      ← measureReal_def]
  rw [hmap μ hμ0 t, hmap ν hν0 s, hmap μ hμ0 s, hmap ν hν0 t]
  exact upperSet_mul_le_of_hazardRateOrder hμν hU hV hUV

private lemma likelihoodRatioOrder_pushforward_core {μ ν : Measure ℝ}
    (hμν : LikelihoodRatioOrder μ ν) {S : Set ℝ} (hS : MeasurableSet S)
    (hμS : μ Sᶜ = 0) (hνS : ν Sᶜ = 0)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_mono : MonotoneOn φ S) :
    LikelihoodRatioOrder (μ.map φ) (ν.map φ) := by
  rw [likelihoodRatioOrder_iff]
  intro A B hA hB hAB
  set A' := (φ ⁻¹' (A \ B)) ∩ S
  set B' := (φ ⁻¹' (B \ A)) ∩ S
  set C := (φ ⁻¹' (A ∩ B)) ∩ S
  have hA'_m : MeasurableSet A' := (hφ_meas (hA.diff hB)).inter hS
  have hB'_m : MeasurableSet B' := (hφ_meas (hB.diff hA)).inter hS
  have hC_m : MeasurableSet C := (hφ_meas (hA.inter hB)).inter hS
  have hdisj_AC : Disjoint A' C :=
    disjoint_left.mpr fun x hxA hxC ↦ hxA.1.2 hxC.1.2
  have hdisj_BC : Disjoint B' C :=
    disjoint_left.mpr fun x hxB hxC ↦ hxB.1.2 hxC.1.1
  have hlt_imp : ∀ {x y : ℝ}, x ∈ S → y ∈ S → φ x < φ y → x ≤ y := fun hxS hyS hlt ↦ by
    by_contra hgt
    exact not_lt_of_ge (hφ_mono hyS hxS (le_of_not_ge hgt)) hlt
  have hA'_B' : ∀ x ∈ A', ∀ y ∈ B', x ≤ y := fun x hx y hy ↦
    hlt_imp hx.2 hy.2 (lt_of_le_of_ne (hAB (φ x) hx.1.1 (φ y) hy.1.1)
      fun heq ↦ hx.1.2 (heq ▸ hy.1.1))
  have hA'_C : ∀ x ∈ A', ∀ y ∈ C, x ≤ y := fun x hx y hy ↦
    hlt_imp hx.2 hy.2 (lt_of_le_of_ne (hAB (φ x) hx.1.1 (φ y) hy.1.2)
      fun heq ↦ hx.1.2 (heq ▸ hy.1.2))
  have hC_B' : ∀ x ∈ C, ∀ y ∈ B', x ≤ y := fun x hx y hy ↦
    hlt_imp hx.2 hy.2 (lt_of_le_of_ne (hAB (φ x) hx.1.1 (φ y) hy.1.1)
      fun heq ↦ hy.1.2 (heq ▸ hx.1.1))
  have hmap_eq : ∀ (m : Measure ℝ), m Sᶜ = 0 → ∀ (E : Set ℝ), MeasurableSet E →
      m.map φ E = m (φ ⁻¹' E ∩ S) := fun m hmS E hE ↦ by
    rw [Measure.map_apply hφ_meas hE]
    exact measure_eq_inter_of_compl_null (hφ_meas hE) hS hmS
  have hA_split : φ ⁻¹' A ∩ S = A' ∪ C := by
    ext x; simp only [A', C, mem_inter_iff, mem_preimage, mem_union, Set.mem_sdiff]; tauto
  have hB_split : φ ⁻¹' B ∩ S = B' ∪ C := by
    ext x; simp only [B', C, mem_inter_iff, mem_preimage, mem_union, Set.mem_sdiff]; tauto
  rw [hmap_eq μ hμS B hB, hmap_eq ν hνS A hA, hmap_eq μ hμS A hA, hmap_eq ν hνS B hB,
    hA_split, hB_split,
    measure_union hdisj_AC hC_m, measure_union hdisj_AC hC_m,
    measure_union hdisj_BC hC_m, measure_union hdisj_BC hC_m]
  have h1 : μ B' * ν A' ≤ μ A' * ν B' := (likelihoodRatioOrder_iff.mp hμν) hA'_m hB'_m hA'_B'
  have h2 : μ B' * ν C ≤ μ C * ν B' := (likelihoodRatioOrder_iff.mp hμν) hC_m hB'_m hC_B'
  have h3 : μ C * ν A' ≤ μ A' * ν C := (likelihoodRatioOrder_iff.mp hμν) hA'_m hC_m hA'_C
  calc (μ B' + μ C) * (ν A' + ν C)
      = μ B' * ν A' + μ B' * ν C + μ C * ν A' + μ C * ν C := by ring
    _ ≤ μ A' * ν B' + μ C * ν B' + μ A' * ν C + μ C * ν C := by gcongr
    _ = (μ A' + μ C) * (ν B' + ν C) := by ring

/-- **Theorem 2.5 (`≤_lr` branch)**: Any monotone function `φ : ℝ → ℝ` preserves
`LikelihoodRatioOrder` on Borel measures. -/
theorem likelihoodRatioOrder_map_of_monotone {μ ν : Measure ℝ}
    {φ : ℝ → ℝ} (hφ : Monotone φ) (hμν : LikelihoodRatioOrder μ ν) :
    LikelihoodRatioOrder (μ.map φ) (ν.map φ) :=
  likelihoodRatioOrder_pushforward_core hμν MeasurableSet.univ (by simp) (by simp)
    hφ.measurable (fun _ _ _ _ h ↦ hφ h)

/-- **Theorem 2.5 (`≤_lr` random-variable form)**: If `X ≤_lr Y` and `φ : ℝ → ℝ` is monotone,
then `φ ∘ X ≤_lr φ ∘ Y`. -/
theorem likelihoodRatioOrder_comp_of_monotone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {φ : ℝ → ℝ} (hφ : Monotone φ) (hXY : LikelihoodRatioOrder (P.map X) (P.map Y)) :
    LikelihoodRatioOrder (P.map (φ ∘ X)) (P.map (φ ∘ Y)) := by
  rw [← AEMeasurable.map_map_of_aemeasurable hφ.measurable.aemeasurable hX,
    ← AEMeasurable.map_map_of_aemeasurable hφ.measurable.aemeasurable hY]
  exact likelihoodRatioOrder_map_of_monotone hφ hXY

/-- **Theorem 2.5 (`≤_lr` on positive laws)**: Any function monotone on `(0, ∞)` preserves
`LikelihoodRatioOrder` for measures supported on `(0, ∞)`. -/
theorem likelihoodRatioOrder_map_of_monotoneOn_Ioi {μ ν : Measure ℝ}
    (hμ0 : μ (Iic 0) = 0) (hν0 : ν (Iic 0) = 0)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_mono : MonotoneOn φ (Ioi 0))
    (hμν : LikelihoodRatioOrder μ ν) :
    LikelihoodRatioOrder (μ.map φ) (ν.map φ) :=
  likelihoodRatioOrder_pushforward_core hμν measurableSet_Ioi
    (by simpa [compl_Ioi] using hμ0) (by simpa [compl_Ioi] using hν0) hφ_meas hφ_mono

end MonotonePreservationAllOrders

/-! ### Ex-Gaussian Reaction-Time Sufficiency (Example 3.2) -/

section ExGaussianExample

/-- Ex-Gaussian distribution `ExG(μ, v, τ) = N(μ, v) ∗ Exp(τ)`. -/
noncomputable def exGaussianMeasure (μ : ℝ) (v : ℝ≥0) (τ : ℝ) : Measure ℝ :=
  gaussianReal μ v ∗ expMeasure τ

/-- Definitional unfolding of `exGaussianMeasure`. -/
theorem exGaussianMeasure_def (μ : ℝ) (v : ℝ≥0) (τ : ℝ) :
    exGaussianMeasure μ v τ = gaussianReal μ v ∗ expMeasure τ := by
  rfl

/-- **Example 3.2 (measure form)**: If `μ₁ ≤ μ₂`, `v₁ = v₂`, and `0 < τ₂ ≤ τ₁`, then
`ExG(μ₁, v₁, τ₁) ≤_st ExG(μ₂, v₂, τ₂)`. -/
theorem stochOrderLe_exGaussianMeasure {μ₁ μ₂ : ℝ} {v₁ v₂ : ℝ≥0} {τ₁ τ₂ : ℝ}
    (hμ : μ₁ ≤ μ₂) (hv : v₁ = v₂) (hτ₂ : 0 < τ₂) (hτ : τ₂ ≤ τ₁) :
    StochOrderLe (exGaussianMeasure μ₁ v₁ τ₁) (exGaussianMeasure μ₂ v₂ τ₂) := by
  have hτ₁ : 0 < τ₁ := lt_of_lt_of_le hτ₂ hτ
  have : IsProbabilityMeasure (expMeasure τ₁) := isProbabilityMeasure_expMeasure hτ₁
  have : IsProbabilityMeasure (expMeasure τ₂) := isProbabilityMeasure_expMeasure hτ₂
  have hg : StochOrderLe (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂) :=
    stochOrderLe_gaussianReal_iff.mpr ⟨hμ, hv⟩
  have he : StochOrderLe (expMeasure τ₁) (expMeasure τ₂) :=
    (stochOrderLe_expMeasure_iff hτ₁ hτ₂).mpr hτ
  rw [exGaussianMeasure_def, exGaussianMeasure_def]
  have h1 : StochOrderLe (gaussianReal μ₁ v₁ ∗ expMeasure τ₁)
      (gaussianReal μ₂ v₂ ∗ expMeasure τ₁) := stochOrderLe_conv_right hg
  have h2 : StochOrderLe (gaussianReal μ₂ v₂ ∗ expMeasure τ₁)
      (gaussianReal μ₂ v₂ ∗ expMeasure τ₂) := by
    rw [Measure.conv_comm (gaussianReal μ₂ v₂) (expMeasure τ₁),
      Measure.conv_comm (gaussianReal μ₂ v₂) (expMeasure τ₂)]
    exact stochOrderLe_conv_right he
  exact stochOrderLe_trans h1 h2

/-- **Example 3.2 (random-variable form)**: For independent Gaussian and exponential components
`N₁ + E₁` and `N₂ + E₂`, `μ₁ ≤ μ₂ ∧ v₁ = v₂ ∧ 0 < τ₂ ≤ τ₁` implies `N₁ + E₁ ≤_st N₂ + E₂`. -/
theorem stochOrderLe_exGaussian_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N₁ E₁ N₂ E₂ : Ω → ℝ} {μ₁ μ₂ : ℝ} {v₁ v₂ : ℝ≥0} {τ₁ τ₂ : ℝ}
    (hN₁ : HasLaw N₁ (gaussianReal μ₁ v₁) P) (hE₁ : HasLaw E₁ (expMeasure τ₁) P)
    (hN₂ : HasLaw N₂ (gaussianReal μ₂ v₂) P) (hE₂ : HasLaw E₂ (expMeasure τ₂) P)
    (hind₁ : IndepFun N₁ E₁ P) (hind₂ : IndepFun N₂ E₂ P)
    (hμ : μ₁ ≤ μ₂) (hv : v₁ = v₂) (hτ₂ : 0 < τ₂) (hτ : τ₂ ≤ τ₁) :
    StochOrderLe (P.map (N₁ + E₁)) (P.map (N₂ + E₂)) := by
  have hconv₁ : P.map (N₁ + E₁) = exGaussianMeasure μ₁ v₁ τ₁ := by
    rw [exGaussianMeasure_def, ← hN₁.map_eq, ← hE₁.map_eq, Measure.conv,
      ← hind₁.map_prod_eq_prod_map_map hN₁.aemeasurable hE₁.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable
        (hN₁.aemeasurable.prodMk hE₁.aemeasurable)]
    rfl
  have hconv₂ : P.map (N₂ + E₂) = exGaussianMeasure μ₂ v₂ τ₂ := by
    rw [exGaussianMeasure_def, ← hN₂.map_eq, ← hE₂.map_eq, Measure.conv,
      ← hind₂.map_prod_eq_prod_map_map hN₂.aemeasurable hE₂.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable
        (hN₂.aemeasurable.prodMk hE₂.aemeasurable)]
    rfl
  rw [hconv₁, hconv₂]
  exact stochOrderLe_exGaussianMeasure hμ hv hτ₂ hτ

end ExGaussianExample

/-! ### Counterexamples 3.4 and 3.5 for `≤_st` Multiplicativity -/

section MultiplicativityCounterexamples

/-- **Counterexample 3.4 (laws)**: Pushing `gaussianCounterexampleMeasure` through
`(u, v) ↦ (exp u, exp v)` produces independent lognormal variables `X ~ logN(0, 1/2)` and
`Y ~ logN(1, 1/2)`. -/
theorem logNormal_counterexample_laws :
    HasLaw (fun p : ℝ × ℝ ↦ Real.exp p.1)
        (TauCeti.Probability.logNormalMeasure 0 halfNNReal) gaussianCounterexampleMeasure ∧
      HasLaw (fun p : ℝ × ℝ ↦ Real.exp p.2)
        (TauCeti.Probability.logNormalMeasure 1 halfNNReal) gaussianCounterexampleMeasure ∧
      IndepFun (fun p : ℝ × ℝ ↦ Real.exp p.1) (fun p : ℝ × ℝ ↦ Real.exp p.2)
        gaussianCounterexampleMeasure := by
  obtain ⟨hX, hY, hind⟩ := gaussian_counterexample_laws
  refine ⟨⟨(Real.continuous_exp.measurable.comp measurable_fst).aemeasurable, ?_⟩,
    ⟨(Real.continuous_exp.measurable.comp measurable_snd).aemeasurable, ?_⟩,
    hind.comp Real.continuous_exp.measurable Real.continuous_exp.measurable⟩
  · rw [TauCeti.Probability.logNormalMeasure_map_exp, ← hX.map_eq,
      Measure.map_map Real.continuous_exp.measurable measurable_fst]
    rfl
  · rw [TauCeti.Probability.logNormalMeasure_map_exp, ← hY.map_eq,
      Measure.map_map Real.continuous_exp.measurable measurable_snd]
    rfl

/-- **Counterexample 3.4 (`X ≤_st Y`)**: `logN(0, 1/2) ≤_st logN(1, 1/2)` by Theorem 2.5
applied to `Real.exp`. -/
theorem logNormal_counterexample_stochOrderLe :
    StochOrderLe (gaussianCounterexampleMeasure.map fun p : ℝ × ℝ ↦ Real.exp p.1)
      (gaussianCounterexampleMeasure.map fun p : ℝ × ℝ ↦ Real.exp p.2) := by
  have : IsProbabilityMeasure gaussianCounterexampleMeasure :=
    isProbabilityMeasure_gaussianCounterexampleMeasure
  exact stochOrderLe_comp_of_monotone measurable_fst.aemeasurable measurable_snd.aemeasurable
    Real.exp_monotone gaussian_counterexample_stochOrderLe

/-- **Counterexample 3.4**: Without independence, `X ≤_st Y` and `0 < Z` do not imply
`X * Z ≤_st Y * Z` (taking `X ~ logN(0, 1/2)`, `Y ~ logN(1, 1/2)`, and `Z = X⁻¹`). -/
theorem not_stochOrderLe_mul_without_indep :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y Z : Ω → ℝ),
      Measurable X ∧ Measurable Y ∧ Measurable Z ∧ (∀ ω, 0 < Z ω) ∧
        StochOrderLe (P.map X) (P.map Y) ∧ ¬ StochOrderLe (P.map (X * Z)) (P.map (Y * Z)) := by
  let X : ℝ × ℝ → ℝ := fun p ↦ Real.exp p.1
  let Y : ℝ × ℝ → ℝ := fun p ↦ Real.exp p.2
  let Z : ℝ × ℝ → ℝ := fun p ↦ (Real.exp p.1)⁻¹
  have hX : Measurable X := Real.continuous_exp.measurable.comp measurable_fst
  have hY : Measurable Y := Real.continuous_exp.measurable.comp measurable_snd
  have hZ : Measurable Z := (Real.continuous_exp.measurable.comp measurable_fst).inv
  refine ⟨ℝ × ℝ, inferInstance, gaussianCounterexampleMeasure,
    isProbabilityMeasure_gaussianCounterexampleMeasure, X, Y, Z, hX, hY, hZ,
    fun p ↦ inv_pos.mpr (Real.exp_pos p.1), logNormal_counterexample_stochOrderLe, ?_⟩
  intro hle
  have : IsProbabilityMeasure gaussianCounterexampleMeasure :=
    isProbabilityMeasure_gaussianCounterexampleMeasure
  have hXZ_pos : ∀ p : ℝ × ℝ, 0 < (X * Z) p := fun p ↦
    mul_pos (Real.exp_pos p.1) (inv_pos.mpr (Real.exp_pos p.1))
  have hYZ_pos : ∀ p : ℝ × ℝ, 0 < (Y * Z) p := fun p ↦
    mul_pos (Real.exp_pos p.2) (inv_pos.mpr (Real.exp_pos p.1))
  have hXZ_Iic : (gaussianCounterexampleMeasure.map (X * Z)) (Iic 0) = 0 := by
    rw [Measure.map_apply (hX.mul hZ) measurableSet_Iic]
    have hempty : (X * Z) ⁻¹' Iic 0 = ∅ := by
      ext p
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact hXZ_pos p
    rw [hempty, measure_empty]
  have hYZ_Iic : (gaussianCounterexampleMeasure.map (Y * Z)) (Iic 0) = 0 := by
    rw [Measure.map_apply (hY.mul hZ) measurableSet_Iic]
    have hempty : (Y * Z) ⁻¹' Iic 0 = ∅ := by
      ext p
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact hYZ_pos p
    rw [hempty, measure_empty]
  have : IsProbabilityMeasure (gaussianCounterexampleMeasure.map (X * Z)) :=
    (Measure.isProbabilityMeasure_map_iff (hX.mul hZ).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (gaussianCounterexampleMeasure.map (Y * Z)) :=
    (Measure.isProbabilityMeasure_map_iff (hY.mul hZ).aemeasurable).mpr inferInstance
  have hlog := stochOrderLe_map_of_monotoneOn_Ioi hXZ_Iic hYZ_Iic Real.measurable_log
    (fun _ hx _ _ hxy ↦ Real.log_le_log hx hxy) hle
  rw [Measure.map_map Real.measurable_log (hX.mul hZ),
    Measure.map_map Real.measurable_log (hY.mul hZ)] at hlog
  have h1 : Real.log ∘ (X * Z) = (Prod.fst : ℝ × ℝ → ℝ) + (-(Prod.fst : ℝ × ℝ → ℝ)) := by
    ext p
    simp [X, Z]
  have h2 : Real.log ∘ (Y * Z) = (Prod.snd : ℝ × ℝ → ℝ) + (-(Prod.fst : ℝ × ℝ → ℝ)) := by
    ext p
    simp only [Function.comp_apply, Pi.mul_apply, Y, Z, Pi.add_apply, Pi.neg_apply]
    rw [Real.log_mul (Real.exp_pos _).ne' (inv_pos.mpr (Real.exp_pos _)).ne',
      Real.log_inv, Real.log_exp, Real.log_exp]
  rw [h1, h2] at hlog
  have hcross := gaussian_counterexample_cdf_crossing.1 (-1) (by norm_num)
  have hcdf := (stochOrderLe_iff_cdf_le.mp hlog) (-1)
  linarith [hcross.1, hcross.2]

/-- Symmetric Rademacher law `0.5 (δ_{-1} + δ_{+1})` on `ℝ` used in Counterexample 3.5. -/
noncomputable def rademacherMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac (-1 : ℝ) + ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℝ)

/-- Definitional unfolding of `rademacherMeasure`. -/
theorem rademacherMeasure_def :
    rademacherMeasure =
      ENNReal.ofReal (1 / 2) • Measure.dirac (-1 : ℝ) +
        ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℝ) := by
  rfl

/-- `rademacherMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_rademacherMeasure : IsProbabilityMeasure rademacherMeasure := by
  refine ⟨?_⟩
  rw [rademacherMeasure_def]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- **Counterexample 3.5 (exact CDF formula)**: For independent `X ~ N(μ, v)` and
`Z ~ 0.5 (δ_{-1} + δ_{+1})`, `F_{X * Z}(t) = (1/2) * (F_{N(μ, v)}(t) + F_{N(-μ, v)}(t))`. -/
theorem cdf_gaussian_mul_rademacher {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) (hZ : HasLaw Z rademacherMeasure P)
    (hXZ : IndepFun X Z P) (t : ℝ) :
    cdf (P.map (X * Z)) t =
      (1 / 2 : ℝ) * (cdf (gaussianReal μ v) t + cdf (gaussianReal (-μ) v) t) := by
  have : IsProbabilityMeasure rademacherMeasure := isProbabilityMeasure_rademacherMeasure
  have hmap_mul : P.map (X * Z) =
      ((gaussianReal μ v).prod rademacherMeasure).map (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
    rw [← hX.map_eq, ← hZ.map_eq, ← hXZ.map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable measurable_mul.aemeasurable
        (hX.aemeasurable.prodMk hZ.aemeasurable)]
    rfl
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 ≤ t} :=
    measurableSet_le (measurable_fst.mul measurable_snd) measurable_const
  have hInd_int : Integrable ({p : ℝ × ℝ | p.1 * p.2 ≤ t}.indicator (fun _ ↦ (1 : ℝ)))
      ((gaussianReal μ v).prod rademacherMeasure) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (measurable_const.indicator hS).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p.1 * p.2 ≤ t <;> simp [hp]
  rw [hmap_mul, cdf_eq_real, measureReal_def,
    Measure.map_apply measurable_mul measurableSet_Iic, ← measureReal_def]
  have hpre : (fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Iic t = {p : ℝ × ℝ | p.1 * p.2 ≤ t} := rfl
  rw [hpre, ← integral_indicator_one hS]
  change ∫ p : ℝ × ℝ, {p : ℝ × ℝ | p.1 * p.2 ≤ t}.indicator (fun _ ↦ (1 : ℝ)) p
      ∂((gaussianReal μ v).prod rademacherMeasure) = _
  rw [integral_prod_symm _ hInd_int]
  set g : ℝ → ℝ := fun z ↦
    ∫ x, {p : ℝ × ℝ | p.1 * p.2 ≤ t}.indicator (fun _ ↦ (1 : ℝ)) (x, z) ∂(gaussianReal μ v)
  have hg_int : Integrable g rademacherMeasure := hInd_int.integral_prod_right
  have hg_one : g 1 = cdf (gaussianReal μ v) t := by
    have hslice : (fun x : ℝ ↦
        {p : ℝ × ℝ | p.1 * p.2 ≤ t}.indicator (fun _ ↦ (1 : ℝ)) (x, 1)) =
        (Iic t).indicator (1 : ℝ → ℝ) := by
      ext x; by_cases hx : x ≤ t <;> simp [hx]
    dsimp only [g]
    rw [hslice, integral_indicator_one measurableSet_Iic, cdf_eq_real]
  have hg_neg_one : g (-1) = cdf (gaussianReal (-μ) v) t := by
    have hneg_law : (gaussianReal μ v).map (fun x : ℝ ↦ -x) = gaussianReal (-μ) v :=
      gaussianReal_map_neg
    have hslice : (fun x : ℝ ↦
        {p : ℝ × ℝ | p.1 * p.2 ≤ t}.indicator (fun _ ↦ (1 : ℝ)) (x, -1)) =
        ((fun x : ℝ ↦ -x) ⁻¹' Iic t).indicator (1 : ℝ → ℝ) := by
      ext x
      by_cases hx : -x ≤ t
      · rw [Set.indicator_of_mem (show (x, (-1 : ℝ)) ∈ {p : ℝ × ℝ | p.1 * p.2 ≤ t} by
            simp only [mem_ofPred_eq]; linarith),
          Set.indicator_of_mem (show x ∈ (fun y : ℝ ↦ -y) ⁻¹' Iic t from hx), Pi.one_apply]
      · rw [Set.indicator_of_notMem (show (x, (-1 : ℝ)) ∉ {p : ℝ × ℝ | p.1 * p.2 ≤ t} by
            simp only [mem_ofPred_eq]; linarith),
          Set.indicator_of_notMem (show x ∉ (fun y : ℝ ↦ -y) ⁻¹' Iic t from hx)]
    dsimp only [g]
    rw [hslice, integral_indicator_one (measurable_neg measurableSet_Iic), measureReal_def,
      ← Measure.map_apply measurable_neg measurableSet_Iic, hneg_law, ← measureReal_def,
      cdf_eq_real]
  have h1 : Integrable g (ENNReal.ofReal (1 / 2) • Measure.dirac (-1 : ℝ)) :=
    hg_int.mono_measure (by rw [rademacherMeasure_def]; exact Measure.le_add_right le_rfl)
  have h2 : Integrable g (ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℝ)) :=
    hg_int.mono_measure (by rw [rademacherMeasure_def]; exact Measure.le_add_left le_rfl)
  rw [rademacherMeasure_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure]
  simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul,
    integral_dirac, hg_neg_one, hg_one]
  ring

/-- **Counterexample 3.5 (exact CDF crossing at `t = -1`)**:
`F_{N(0,1) * Z}(-1) < F_{N(1,1) * Z}(-1)` for `Z ~ 0.5 (δ_{-1} + δ_{+1})`. -/
theorem gaussian_rademacher_cdf_crossing :
    (1 / 2 : ℝ) * (cdf (gaussianReal 0 1) (-1) + cdf (gaussianReal (-0) 1) (-1)) <
      (1 / 2 : ℝ) * (cdf (gaussianReal 1 1) (-1) + cdf (gaussianReal (-1) 1) (-1)) := by
  have h1 : cdf (gaussianReal 1 1) (-1) = cdf (gaussianReal 0 1) (-2) := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 1 one_ne_zero (-1)]
    norm_num
  have h2 : cdf (gaussianReal (-1) 1) (-1) = cdf (gaussianReal 0 1) 0 := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (-1) one_ne_zero (-1)]
    norm_num
  rw [neg_zero, h1, h2]
  have hsub1 : cdf (gaussianReal 0 1) (-1) - cdf (gaussianReal 0 1) (-2) =
      ∫ x in (-2 : ℝ)..(-1), gaussianPDFReal 0 1 x := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero (-1),
      TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero (-2),
      TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (-2) (-1)]
    ring
  have hsub2 : cdf (gaussianReal 0 1) 0 - cdf (gaussianReal 0 1) (-1) =
      ∫ x in (-2 : ℝ)..(-1), gaussianPDFReal 0 1 (x + 1) := by
    have hshift : (∫ x in (-2 : ℝ)..(-1), gaussianPDFReal 0 1 (x + 1)) =
        ∫ x in (-1 : ℝ)..0, gaussianPDFReal 0 1 x := by
      rw [intervalIntegral.integral_comp_add_right (f := gaussianPDFReal 0 1) (1 : ℝ)]
      norm_num
    rw [hshift, TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero 0,
      TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero (-1),
      TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (-1) 0]
    ring
  have hcont_g : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  have hlt_int : (∫ x in (-2 : ℝ)..(-1), gaussianPDFReal 0 1 x) <
      ∫ x in (-2 : ℝ)..(-1), gaussianPDFReal 0 1 (x + 1) := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num : (-2 : ℝ) < -1)
      hcont_g.continuousOn
      (hcont_g.comp (continuous_id.add continuous_const)).continuousOn
      (fun x hx ↦ ?_) ⟨-3 / 2, by constructor <;> norm_num, ?_⟩
    · simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [hx.1, hx.2]
    · simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
      refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
      norm_num
  linarith

/-- **Counterexample 3.5**: Positivity of `Z` is necessary for `≤_st` multiplicativity
(`X ~ N(0, 1)`, `Y ~ N(1, 1)`, `Z ~ 0.5 (δ_{-1} + δ_{+1})` independent). -/
theorem not_stochOrderLe_mul_without_pos :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y Z : Ω → ℝ),
      Measurable X ∧ Measurable Y ∧ Measurable Z ∧
        IndepFun X Z P ∧ IndepFun Y Z P ∧
        StochOrderLe (P.map X) (P.map Y) ∧ ¬ StochOrderLe (P.map (X * Z)) (P.map (Y * Z)) := by
  let P : Measure ((ℝ × ℝ) × ℝ) :=
    ((gaussianReal 0 1).prod (gaussianReal 1 1)).prod rademacherMeasure
  have : IsProbabilityMeasure rademacherMeasure := isProbabilityMeasure_rademacherMeasure
  have hP : IsProbabilityMeasure P := inferInstance
  let X : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ p.1.1
  let Y : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ p.1.2
  let Z : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ p.2
  have hX_meas : Measurable X := measurable_fst.comp measurable_fst
  have hY_meas : Measurable Y := measurable_snd.comp measurable_fst
  have hZ_meas : Measurable Z := measurable_snd
  have hX_law : HasLaw X (gaussianReal 0 1) P := ⟨hX_meas.aemeasurable, by
    change (((gaussianReal 0 1).prod (gaussianReal 1 1)).prod rademacherMeasure).map
        (Prod.fst ∘ Prod.fst) = gaussianReal 0 1
    rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hY_law : HasLaw Y (gaussianReal 1 1) P := ⟨hY_meas.aemeasurable, by
    change (((gaussianReal 0 1).prod (gaussianReal 1 1)).prod rademacherMeasure).map
        (Prod.snd ∘ Prod.fst) = gaussianReal 1 1
    rw [← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hZ_law : HasLaw Z rademacherMeasure P := ⟨hZ_meas.aemeasurable, by
    change (((gaussianReal 0 1).prod (gaussianReal 1 1)).prod rademacherMeasure).map Prod.snd =
      rademacherMeasure
    rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hXZ : IndepFun X Z P := indepFun_prod measurable_fst measurable_id
  have hYZ : IndepFun Y Z P := indepFun_prod measurable_snd measurable_id
  have hXY : StochOrderLe (P.map X) (P.map Y) := by
    rw [hX_law.map_eq, hY_law.map_eq, stochOrderLe_gaussianReal_iff]
    exact ⟨by norm_num, rfl⟩
  refine ⟨(ℝ × ℝ) × ℝ, inferInstance, P, hP, X, Y, Z, hX_meas, hY_meas, hZ_meas, hXZ, hYZ, hXY, ?_⟩
  intro hle
  have hcdf := (stochOrderLe_iff_cdf_le.mp hle) (-1)
  rw [cdf_gaussian_mul_rademacher hX_law hZ_law hXZ (-1),
    cdf_gaussian_mul_rademacher hY_law hZ_law hYZ (-1)] at hcdf
  linarith [gaussian_rademacher_cdf_crossing]

end MultiplicativityCounterexamples

end Papers.arxiv_1904_02264
