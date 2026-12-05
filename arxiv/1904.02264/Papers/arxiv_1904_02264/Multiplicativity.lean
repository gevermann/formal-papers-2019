module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "Some Results on the
   Additivity and Multiplication Order Preserving Properties of Stochastic Orders",
   arXiv:1904.02264 (v5), https://arxiv.org/abs/1904.02264, DOI:
   https://doi.org/10.3390/math10224362. Original paper copyright (c) 2019–2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_02264.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_1904_02264.Characterizations
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Multiplicativity of Stochastic Orders and Counterexamples

Formalizes Section 4, Theorem 4.1(ii) (`ManuscriptFile.tex:172-175, 216-226`: multiplicativity of
`≤_m`, `≤_ss`, `≤_Lt`, and `≤_icx` for independent `0 ≤_st Z`), the corresponding MGF order
duality of Definition 2.4(v) (`ManuscriptFile.tex:101`), Remark 4.2 (`ManuscriptFile.tex:228-230`:
showing `≤_icx` multiplicativity fails when `0 ≤_st Z` is weakened to `0 ≤_icx Z`), and
Counterexample 4.3 (`ManuscriptFile.tex:231-235`: the `Exp(1)`, `Exp(1/2)`, `Bernoulli(1/2)`
counterexample proving `≤_conv` is not multiplicative) from Mohsen Soltanifar, *Some Results on
the Additivity and Multiplication Order Preserving Properties of Stochastic Orders*
(`arXiv:1904.02264v5`, *Mathematics* 2022, 10(22), 4362).

All results are proved under standard Lean axioms.

## Main declarations

* Theorem 4.1(ii) (multiplicativity):
  - `Papers.arxiv_1904_02264.momentOrder_mul_of_indepFun`
  - `Papers.arxiv_1904_02264.starshapedOrder_mul_of_indepFun`
  - `Papers.arxiv_1904_02264.mgf_mul_of_indepFun_nonneg`,
    `Papers.arxiv_1904_02264.laplaceOrder_mul_of_indepFun`
  - `Papers.arxiv_1904_02264.mgfOrder_mul_of_indepFun`
  - `Papers.arxiv_1904_02264.isIncreasingConvexOrder_mul_of_indepFun`
* Remark 4.2 and Counterexample 4.3:
  - `Papers.arxiv_1904_02264.not_isIncreasingConvexOrder_mul_of_icx_nonneg`
  - `Papers.arxiv_1904_02264.halfUnitInterval`,
    `Papers.arxiv_1904_02264.convMulCounterexampleMeasure`,
    `Papers.arxiv_1904_02264.convMulCounterexample_laws`,
    `Papers.arxiv_1904_02264.convMulCounterexample_laplaceRatio_XY`,
    `Papers.arxiv_1904_02264.convMulCounterexample_isConvolutionDominated_XY`,
    `Papers.arxiv_1904_02264.convMulCounterexample_laplaceRatio_XZ_YZ`,
    `Papers.arxiv_1904_02264.convMulCounterexample_deriv_laplaceRatio_XZ_YZ`,
    `Papers.arxiv_1904_02264.not_isConvolutionDominated_mul_of_indepFun`

## Source correspondence

Compiled source: `ManuscriptFile.tex` (`arXiv:1904.02264v5`):
* Section 4, Theorem 4.1(ii) (lines 172–175, 216–226): `momentOrder_mul_of_indepFun`,
  `starshapedOrder_mul_of_indepFun`, `laplaceOrder_mul_of_indepFun`,
  `isIncreasingConvexOrder_mul_of_indepFun`.
* Section 2, Definition 2.4(v) (line 101): `mgfOrder_mul_of_indepFun`.
* Section 4, Remark 4.2 (lines 228–230):
  `not_isIncreasingConvexOrder_mul_of_icx_nonneg`.
* Section 4, Counterexample 4.3 (lines 231–235):
  `convMulCounterexample_isConvolutionDominated_XY`,
  `convMulCounterexample_laplaceRatio_XZ_YZ`,
  `convMulCounterexample_deriv_laplaceRatio_XZ_YZ`,
  `not_isConvolutionDominated_mul_of_indepFun`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_1904_02264

/-! ### Private Helpers -/

private lemma ae_nonneg_of_Iio_zero_mul {μ : Measure ℝ} (hμ0 : μ (Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  have hset : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by ext x; simp
  rw [ae_iff, hset]
  exact hμ0

private lemma isProbMap_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    IsProbabilityMeasure (P.map X) :=
  (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance

private lemma map_mul_eq_prod_map_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hXZ : IndepFun X Z P) :
    P.map (X * Z) = ((P.map X).prod (P.map Z)).map (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  rw [← hXZ.map_prod_eq_prod_map_map hX hZ,
    AEMeasurable.map_map_of_aemeasurable measurable_mul.aemeasurable (hX.prodMk hZ)]
  rfl

private lemma map_mul_Iio_zero {μ η : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hμ0 : μ (Iio 0) = 0) (hη0 : η (Iio 0) = 0) :
    ((μ.prod η).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) (Iio 0) = 0 := by
  rw [Measure.map_apply measurable_mul measurableSet_Iio]
  have hsub : (fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Iio 0 ⊆ (Iio 0 ×ˢ univ) ∪ (univ ×ˢ Iio 0) := by
    intro p hp
    simp only [mem_preimage, mem_Iio, mem_union, mem_prod, mem_univ, and_true, true_and] at hp ⊢
    by_contra! hge
    linarith [mul_nonneg hge.1 hge.2]
  exact measure_mono_null hsub <| measure_union_null
    (by simp [Measure.prod_prod, hμ0]) (by simp [Measure.prod_prod, hη0])

private lemma expMeasure_Iio_zero_mul (r : ℝ) : expMeasure r (Iio 0) = 0 := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iio]
  refine setLIntegral_eq_zero measurableSet_Iio fun x hx ↦ ?_
  simp [exponentialPDF_eq, not_le.mpr (mem_Iio.mp hx)]

/-! ### Theorem 4.1(ii): Multiplicativity of `≤_m`, `≤_Lt` (and `≤_mgf`), `≤_icx`, and `≤_ss` -/

section Multiplicativity

/-- Multiplicativity of the moment order: if `X ≤_m Y`, `0 ≤_m Z`, and `Z` is independent of both
`X` and `Y`, then `X * Z ≤_m Y * Z`. -/
theorem momentOrder_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXZ : IndepFun X Z P) (hYZ : IndepFun Y Z P)
    (hXY : MomentOrder (P.map X) (P.map Y))
    (hZ0 : MomentOrder (Measure.dirac 0) (P.map Z)) :
    MomentOrder (P.map (X * Z)) (P.map (Y * Z)) := by
  have := isProbMap_mul hX; have := isProbMap_mul hY; have := isProbMap_mul hZ
  rw [map_mul_eq_prod_map_of_indepFun hX hZ hXZ, map_mul_eq_prod_map_of_indepFun hY hZ hYZ]
  refine momentOrder_iff.mpr
    ⟨map_mul_Iio_zero hXY.measure_Iio_zero_left hZ0.measure_Iio_zero_right,
     map_mul_Iio_zero hXY.measure_Iio_zero_right hZ0.measure_Iio_zero_right, fun m ↦ ?_⟩
  have hcalc : ∀ ρ : Measure ℝ, [IsProbabilityMeasure ρ] → ρ (Iio 0) = 0 →
      ∫⁻ x, ENNReal.ofReal (x ^ m) ∂((ρ.prod (P.map Z)).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) =
        (∫⁻ x, ENNReal.ofReal (x ^ m) ∂ρ) * (∫⁻ z, ENNReal.ofReal (z ^ m) ∂(P.map Z)) := by
    intro ρ _ hρ0
    rw [lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ m))
      (by fun_prop) measurable_mul]
    have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(ρ.prod (P.map Z)), 0 ≤ p.1 ∧ 0 ≤ p.2 :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_nonneg_of_Iio_zero_mul hρ0)).and
      (Measure.quasiMeasurePreserving_snd.ae
        (ae_nonneg_of_Iio_zero_mul hZ0.measure_Iio_zero_right))
    have hmul : (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((p.1 * p.2) ^ m)) =ᵐ[ρ.prod (P.map Z)]
        fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 ^ m) * ENNReal.ofReal (p.2 ^ m) := by
      filter_upwards [hae_prod] with p hp
      rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hp.1 m)]
    rw [lintegral_congr_ae hmul,
      lintegral_prod_mul (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ m))
        (g := fun z : ℝ ↦ ENNReal.ofReal (z ^ m)) (by fun_prop) (by fun_prop)]
  rw [hcalc (P.map X) hXY.measure_Iio_zero_left, hcalc (P.map Y) hXY.measure_Iio_zero_right]
  exact mul_le_mul_left (hXY.lintegral_pow_le m) _

/-- Conditioning identity for the Laplace transform of an independent product `X * Z` with
nonnegative-support laws:
`mgf id (P.map (X * Z)) (-s) = ∫ z, mgf id (P.map X) (-(s * z)) ∂(P.map Z)` for all `s > 0`. -/
theorem mgf_mul_of_indepFun_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hXZ : IndepFun X Z P)
    (hX0 : (P.map X) (Iio 0) = 0) (hZ0 : (P.map Z) (Iio 0) = 0) {s : ℝ} (hs : 0 < s) :
    mgf id (P.map (X * Z)) (-s) = ∫ z, mgf id (P.map X) (-(s * z)) ∂(P.map Z) := by
  have := isProbMap_mul hX; have := isProbMap_mul hZ
  rw [map_mul_eq_prod_map_of_indepFun hX hZ hXZ, mgf]
  simp only [id_eq]
  have hmeas_exp : Measurable (fun x : ℝ ↦ Real.exp (-s * x)) := by fun_prop
  rw [integral_map measurable_mul.aemeasurable hmeas_exp.aestronglyMeasurable]
  have hint : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-s * (p.1 * p.2)))
      ((P.map X).prod (P.map Z)) := by
    have hae : ∀ᵐ p : ℝ × ℝ ∂((P.map X).prod (P.map Z)), 0 ≤ p.1 ∧ 0 ≤ p.2 :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_nonneg_of_Iio_zero_mul hX0)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_nonneg_of_Iio_zero_mul hZ0))
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
    filter_upwards [hae] with p hp
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have hprod : 0 ≤ p.1 * p.2 := mul_nonneg hp.1 hp.2
    nlinarith
  rw [integral_prod_symm _ hint]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  simp only [mgf, id_eq]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  congr 1
  ring

/-- Multiplicativity of the Laplace transform order: if `X ≤_Lt Y`, `0 ≤_Lt Z`, and `Z` is
independent of both `X` and `Y`, then `X * Z ≤_Lt Y * Z`. -/
theorem laplaceOrder_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXZ : IndepFun X Z P) (hYZ : IndepFun Y Z P)
    (hXY : LaplaceOrder (P.map X) (P.map Y))
    (hZ0 : LaplaceOrder (Measure.dirac 0) (P.map Z)) :
    LaplaceOrder (P.map (X * Z)) (P.map (Y * Z)) := by
  have := isProbMap_mul hX; have := isProbMap_mul hY; have := isProbMap_mul hZ
  have hZ_Iio : (P.map Z) (Iio 0) = 0 := hZ0.measure_Iio_zero_right
  refine laplaceOrder_iff.mpr ⟨?_, ?_, fun s hs ↦ ?_⟩
  · rw [map_mul_eq_prod_map_of_indepFun hX hZ hXZ]
    exact map_mul_Iio_zero hXY.measure_Iio_zero_left hZ_Iio
  · rw [map_mul_eq_prod_map_of_indepFun hY hZ hYZ]
    exact map_mul_Iio_zero hXY.measure_Iio_zero_right hZ_Iio
  · rw [mgf_mul_of_indepFun_nonneg hX hZ hXZ hXY.measure_Iio_zero_left hZ_Iio hs,
      mgf_mul_of_indepFun_nonneg hY hZ hYZ hXY.measure_Iio_zero_right hZ_Iio hs]
    have hint : ∀ ρ : Measure ℝ, [IsProbabilityMeasure ρ] → ρ (Iio 0) = 0 →
        Integrable (fun z : ℝ ↦ mgf id ρ (-(s * z))) (P.map Z) := fun ρ _ hρ0 ↦ by
      have hint2 : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(s * p.2) * p.1))
          (ρ.prod (P.map Z)) := by
        have hae : ∀ᵐ p : ℝ × ℝ ∂(ρ.prod (P.map Z)), 0 ≤ p.1 ∧ 0 ≤ p.2 :=
          (Measure.quasiMeasurePreserving_fst.ae (ae_nonneg_of_Iio_zero_mul hρ0)).and
          (Measure.quasiMeasurePreserving_snd.ae (ae_nonneg_of_Iio_zero_mul hZ_Iio))
        refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
        filter_upwards [hae] with p hp
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have hprod : 0 ≤ p.2 * p.1 := mul_nonneg hp.2 hp.1
        nlinarith
      simpa only [mgf, id_eq] using hint2.integral_prod_right
    refine integral_mono_ae (hint (P.map Y) hXY.measure_Iio_zero_right)
      (hint (P.map X) hXY.measure_Iio_zero_left) ?_
    filter_upwards [ae_nonneg_of_Iio_zero_mul hZ_Iio] with z hz
    rcases hz.eq_or_lt with rfl | hz_pos
    · simp [mgf, probReal_univ]
    · exact hXY.mgf_neg_le (mul_pos hs hz_pos)

/-- Multiplicativity of the moment generating function order: if `X ≤_mgf Y`, `0 ≤_st Z`
(nonnegative scaling factor), and `Z` is independent of both `X` and `Y`, then
`X * Z ≤_mgf Y * Z`. -/
theorem mgfOrder_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXZ : IndepFun X Z P) (hYZ : IndepFun Y Z P)
    (hXY : MgfOrder (P.map X) (P.map Y))
    (hZ0 : StochOrderLe (Measure.dirac 0) (P.map Z)) :
    MgfOrder (P.map (X * Z)) (P.map (Y * Z)) := by
  have := isProbMap_mul hZ
  have hZ_Iio : (P.map Z) (Iio 0) = 0 := stochOrderLe_dirac_zero_iff.mp hZ0
  have hZ_Lt : LaplaceOrder (Measure.dirac 0) (P.map Z) := by
    refine laplaceOrder_iff.mpr ⟨by simp [Measure.dirac_apply'], hZ_Iio, fun s hs ↦ ?_⟩
    simp only [mgf, id_eq, integral_dirac, mul_zero, Real.exp_zero]
    have hle : ∫ x, Real.exp (-s * x) ∂(P.map Z) ≤ ∫ _ : ℝ, (1 : ℝ) ∂(P.map Z) := by
      refine integral_mono_ae (integrable_exp_neg_mul_of_Iio_zero hZ_Iio hs)
        (integrable_const (1 : ℝ)) ?_
      filter_upwards [ae_nonneg_of_Iio_zero_mul hZ_Iio] with z hz
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    simpa [integral_const, probReal_univ] using hle
  have hneg_XY : LaplaceOrder (P.map (-Y)) (P.map (-X)) :=
    (mgfOrder_map_iff_laplaceOrder_neg hX hY).mp hXY
  have hneg_XZ : IndepFun (-X) Z P := hXZ.comp measurable_neg measurable_id
  have hneg_YZ : IndepFun (-Y) Z P := hYZ.comp measurable_neg measurable_id
  have hres := laplaceOrder_mul_of_indepFun hY.neg hX.neg hZ hneg_YZ hneg_XZ hneg_XY hZ_Lt
  have hrewX : (-X) * Z = -(X * Z) := by ext ω; simp [neg_mul]
  have hrewY : (-Y) * Z = -(Y * Z) := by ext ω; simp [neg_mul]
  rw [hrewY, hrewX] at hres
  exact (mgfOrder_map_iff_laplaceOrder_neg (hX.mul hZ) (hY.mul hZ)).mpr hres

private lemma integrable_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hX : Integrable X P) (hZ : Integrable Z P) (hXZ : IndepFun X Z P) :
    Integrable (X * Z) P := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hZm : AEMeasurable Z P := hZ.aestronglyMeasurable.aemeasurable
  have hXi : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hXm).mpr hX
  have hZi : Integrable id (P.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id hZm).mpr hZ
  have hmap : Integrable id (P.map (X * Z)) := by
    rw [map_mul_eq_prod_map_of_indepFun hXm hZm hXZ,
      integrable_map_measure aestronglyMeasurable_id measurable_mul.aemeasurable]
    exact hXi.mul_prod hZi
  exact (integrable_map_measure aestronglyMeasurable_id (hXm.mul hZm)).mp hmap

private lemma setIntegral_one_sub_cdf_div (ρ : Measure ℝ) (x : ℝ) {z : ℝ} (hz : 0 < z) :
    ∫ t in Ioi x, (1 - cdf ρ (t / z)) = z * ∫ u in Ioi (x / z), (1 - cdf ρ u) := by
  have hchg := Measure.integral_comp_div
    (fun u : ℝ ↦ (Ioi (x / z)).indicator (fun w : ℝ ↦ 1 - cdf ρ w) u) z
  have hpre_ind :
      (fun t : ℝ ↦ (Ioi (x / z)).indicator (fun w : ℝ ↦ 1 - cdf ρ w) (t / z)) =
        (Ioi x).indicator (fun t : ℝ ↦ 1 - cdf ρ (t / z)) := by
    ext t
    by_cases ht : x < t
    · have hdiv : x / z < t / z := div_lt_div_of_pos_right ht hz
      simp [ht, hdiv]
    · have hdiv : ¬ x / z < t / z := fun h ↦ ht ((div_lt_div_iff_of_pos_right hz).mp h)
      simp [ht, hdiv]
  rw [hpre_ind, integral_indicator measurableSet_Ioi,
    integral_indicator measurableSet_Ioi, abs_of_pos hz, smul_eq_mul] at hchg
  exact hchg

private lemma callPayoff_mul_pos (x y : ℝ) {z : ℝ} (hz : 0 < z) :
    callPayoff x (y * z) = z * callPayoff (x / z) y := by
  rw [callPayoff_apply, callPayoff_apply, mul_max_of_nonneg _ _ hz.le, mul_zero,
    mul_sub, mul_div_cancel₀ x hz.ne', mul_comm z y]

private lemma integrable_callPayoff_mul {ρ η : Measure ℝ}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]
    (hρ : Integrable id ρ) (hη : Integrable id η) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ callPayoff x (p.1 * p.2)) (ρ.prod η) := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (ρ.prod η) := hρ.mul_prod hη
  refine (hprod.norm.add (integrable_const |x|)).mono'
    ((lipschitzWith_one_callPayoff_right x).continuous.comp continuous_mul).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (callPayoff_nonneg x _), callPayoff_apply]
  change max (p.1 * p.2 - x) 0 ≤ |p.1 * p.2| + |x|
  exact max_le (by linarith [le_abs_self (p.1 * p.2), neg_le_abs x]) (by positivity)

private lemma setIntegral_callPayoff_mul_eq_div {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : Integrable id ρ) (x : ℝ) {z : ℝ} (hz : 0 < z) :
    ∫ y, callPayoff x (y * z) ∂ρ = ∫ t in Ioi x, (1 - cdf ρ (t / z)) := by
  have hcall := callPriceMeasure_eq_setIntegral_survivalFun hρ (x / z)
  simp only [survivalFun_def] at hcall
  rw [setIntegral_one_sub_cdf_div ρ x hz, ← hcall, callPriceMeasure_apply, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y ↦ callPayoff_mul_pos x y hz)

private lemma setIntegral_one_sub_cdf_mul_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hX : Integrable X P) (hZ : Integrable Z P) (hXZ : IndepFun X Z P)
    (hZ0 : StochOrderLe (Measure.dirac 0) (P.map Z)) (x : ℝ) :
    ∫ t in Ioi x, (1 - cdf (P.map (X * Z)) t) =
      (∫ z in Ioi 0, (∫ t in Ioi x, (1 - cdf (P.map X) (t / z))) ∂(P.map Z)) +
        max (-x) 0 * (P.map Z).real {0} := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  have hZm : AEMeasurable Z P := hZ.aestronglyMeasurable.aemeasurable
  have := isProbMap_mul hXm; have := isProbMap_mul hZm; have := isProbMap_mul (hXm.mul hZm)
  have hXi : Integrable id (P.map X) := (integrable_map_measure aestronglyMeasurable_id hXm).mpr hX
  have hZi : Integrable id (P.map Z) := (integrable_map_measure aestronglyMeasurable_id hZm).mpr hZ
  have hXZi : Integrable id (P.map (X * Z)) :=
    (integrable_map_measure aestronglyMeasurable_id (hXm.mul hZm)).mpr
      (integrable_mul_of_indepFun hX hZ hXZ)
  have hZ_Iio : (P.map Z) (Iio 0) = 0 := stochOrderLe_dirac_zero_iff.mp hZ0
  have hcall := callPriceMeasure_eq_setIntegral_survivalFun hXZi x
  simp only [survivalFun_def] at hcall
  rw [← hcall, callPriceMeasure_apply, map_mul_eq_prod_map_of_indepFun hXm hZm hXZ,
    integral_map measurable_mul.aemeasurable
      (lipschitzWith_one_callPayoff_right x).continuous.aestronglyMeasurable,
    integral_prod_symm _ (integrable_callPayoff_mul hXi hZi x)]
  set g : ℝ → ℝ := fun z ↦ ∫ y, callPayoff x (y * z) ∂(P.map X)
  have hg_int : Integrable g (P.map Z) := (integrable_callPayoff_mul hXi hZi x).integral_prod_right
  have hIci_ae : (Ici (0 : ℝ) : Set ℝ) =ᵐ[P.map Z] univ := by
    rw [ae_eq_univ, compl_Ici]
    exact hZ_Iio
  have hsplit : Ici (0 : ℝ) = Ioi (0 : ℝ) ∪ ({0} : Set ℝ) := by
    ext z; simp [le_iff_lt_or_eq, eq_comm]
  have hdisj : Disjoint (Ioi (0 : ℝ)) ({0} : Set ℝ) := by
    simp [Set.disjoint_singleton_right]
  have hg_zero : g 0 = max (-x) 0 := by
    simp only [g, mul_zero, callPayoff_apply, zero_sub, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  have hsing : ∫ z in ({0} : Set ℝ), g z ∂(P.map Z) = max (-x) 0 * (P.map Z).real {0} := by
    rw [setIntegral_congr_fun (measurableSet_singleton 0) (f := g) (g := fun _ ↦ g 0)
        (fun z hz ↦ by rw [mem_singleton_iff.mp hz]),
      setIntegral_const, hg_zero, smul_eq_mul, mul_comm]
  calc ∫ z, g z ∂(P.map Z)
      = ∫ z in Ici 0, g z ∂(P.map Z) := by
        rw [setIntegral_congr_set hIci_ae, setIntegral_univ]
    _ = (∫ z in Ioi 0, g z ∂(P.map Z)) + ∫ z in ({0} : Set ℝ), g z ∂(P.map Z) := by
        rw [hsplit, setIntegral_union hdisj (measurableSet_singleton 0)
          hg_int.integrableOn hg_int.integrableOn]
    _ = (∫ z in Ioi 0, (∫ t in Ioi x, (1 - cdf (P.map X) (t / z))) ∂(P.map Z)) +
          max (-x) 0 * (P.map Z).real {0} := by
        rw [setIntegral_congr_fun measurableSet_Ioi
          (fun z hz ↦ setIntegral_callPayoff_mul_eq_div hXi x (mem_Ioi.mp hz)), hsing]

/-- Multiplicativity of the increasing convex order for nonnegative independent scaling:
if `X ≤_icx Y`, `0 ≤_st Z` with `Z` integrable, and `Z` is independent of both `X` and `Y`, then
`X * Z ≤_icx Y * Z`. -/
theorem isIncreasingConvexOrder_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : Integrable Z P)
    (hXZ : IndepFun X Z P) (hYZ : IndepFun Y Z P)
    (hXY : IsIncreasingConvexOrder (P.map X) (P.map Y))
    (hZ0 : StochOrderLe (Measure.dirac 0) (P.map Z)) :
    IsIncreasingConvexOrder (P.map (X * Z)) (P.map (Y * Z)) := by
  have hZm : AEMeasurable Z P := hZ.aestronglyMeasurable.aemeasurable
  have := isProbMap_mul hX; have := isProbMap_mul hY; have := isProbMap_mul hZm
  have hXi : Integrable id (P.map X) :=
    (hasFiniteFirstMoment_iff.mp hXY.hasFiniteFirstMoment_left).2
  have hYi : Integrable id (P.map Y) :=
    (hasFiniteFirstMoment_iff.mp hXY.hasFiniteFirstMoment_right).2
  have hX_int : Integrable X P := (integrable_map_measure aestronglyMeasurable_id hX).mp hXi
  have hY_int : Integrable Y P := (integrable_map_measure aestronglyMeasurable_id hY).mp hYi
  have hZi : Integrable id (P.map Z) := (integrable_map_measure aestronglyMeasurable_id hZm).mpr hZ
  have h1 := (isIncreasingConvexOrder_iff_forall_setIntegral_one_sub_cdf hXi hYi).mp hXY
  refine (isIncreasingConvexOrder_map_iff_forall_setIntegral_one_sub_cdf
    (integrable_mul_of_indepFun hX_int hZ hXZ)
    (integrable_mul_of_indepFun hY_int hZ hYZ)).mpr fun x ↦ ?_
  rw [setIntegral_one_sub_cdf_mul_nonneg hX_int hZ hXZ hZ0 x,
    setIntegral_one_sub_cdf_mul_nonneg hY_int hZ hYZ hZ0 x]
  have hint_Ioi : ∀ (W : Ω → ℝ), Integrable W P →
      IntegrableOn (fun z : ℝ ↦ ∫ t in Ioi x, (1 - cdf (P.map W) (t / z))) (Ioi 0) (P.map Z) := by
    intro W hW
    have hWm : AEMeasurable W P := hW.aestronglyMeasurable.aemeasurable
    have := isProbMap_mul hWm
    have hWi : Integrable id (P.map W) :=
      (integrable_map_measure aestronglyMeasurable_id hWm).mpr hW
    refine (integrable_callPayoff_mul hWi hZi x).integral_prod_right.integrableOn.congr_fun
      (fun z hz ↦ setIntegral_callPayoff_mul_eq_div hWi x (mem_Ioi.mp hz)) measurableSet_Ioi
  have hmono :
      ∫ z in Ioi 0, (∫ t in Ioi x, (1 - cdf (P.map X) (t / z))) ∂(P.map Z) ≤
        ∫ z in Ioi 0, (∫ t in Ioi x, (1 - cdf (P.map Y) (t / z))) ∂(P.map Z) := by
    refine setIntegral_mono_on (hint_Ioi X hX_int) (hint_Ioi Y hY_int) measurableSet_Ioi
      fun z hz ↦ ?_
    have hz_pos : 0 < z := mem_Ioi.mp hz
    rw [setIntegral_one_sub_cdf_div (P.map X) x hz_pos,
      setIntegral_one_sub_cdf_div (P.map Y) x hz_pos]
    exact mul_le_mul_of_nonneg_left (h1 (x / z)) hz_pos.le
  linarith

/-- **Theorem 4.1(ii) (starshaped order)**: If `X ≤_ss Y`, `Z` is almost surely nonnegative
(`0 ≤_st Z`), and `Z` is independent of both `X` and `Y`, then `X * Z ≤_ss Y * Z`. -/
theorem starshapedOrder_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω)
    (hXZ : IndepFun X Z P) (hYZ : IndepFun Y Z P)
    (hXY : StarshapedOrder (P.map X) (P.map Y)) :
    StarshapedOrder (P.map (X * Z)) (P.map (Y * Z)) := by
  have := isProbMap_mul hX; have := isProbMap_mul hY; have := isProbMap_mul hZ
  have hZm0 : (P.map Z) (Iio 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hZ measurableSet_Iio]
    have hset : Z ⁻¹' Iio 0 = {ω : Ω | ¬ 0 ≤ Z ω} := by ext ω; simp
    rw [hset]
    exact ae_iff.mp hZ0
  rw [map_mul_eq_prod_map_of_indepFun hX hZ hXZ, map_mul_eq_prod_map_of_indepFun hY hZ hYZ,
    starshapedOrder_iff]
  refine ⟨map_mul_Iio_zero hXY.measure_Iio_zero_left hZm0,
    map_mul_Iio_zero hXY.measure_Iio_zero_right hZm0, ?_⟩
  intro g hg
  let gpos : ℝ → ℝ := fun t ↦ g (max t 0)
  have hgpos_mono : Monotone gpos := fun a b hab ↦
    hg.monotoneOn_Ici (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
  have hgpos_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (gpos t)) :=
    ENNReal.measurable_ofReal.comp hgpos_mono.measurable
  have hprod_eval : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ (Iio 0) = 0 →
      ∫⁻ t, ENNReal.ofReal (g t) ∂((μ.prod (P.map Z)).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) =
        ∫⁻ z, (∫⁻ x, ENNReal.ofReal (g (x * z)) ∂μ) ∂(P.map Z) := by
    intro μ _ hμ0
    have hmul0 : ((μ.prod (P.map Z)).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) (Iio 0) = 0 :=
      map_mul_Iio_zero hμ0 hZm0
    have hcongr1 :
        ∫⁻ t, ENNReal.ofReal (g t) ∂((μ.prod (P.map Z)).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) =
          ∫⁻ t, ENNReal.ofReal (gpos t) ∂((μ.prod (P.map Z)).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) :=
      lintegral_congr_ae ((ae_nonneg_of_Iio_zero_mul hmul0).mono fun t ht ↦ by
        simp [gpos, max_eq_left ht])
    rw [hcongr1, lintegral_map hgpos_meas measurable_mul,
      lintegral_prod_symm (fun p : ℝ × ℝ ↦ ENNReal.ofReal (gpos (p.1 * p.2)))
        (hgpos_meas.comp measurable_mul).aemeasurable]
    refine lintegral_congr_ae ((ae_nonneg_of_Iio_zero_mul hZm0).mono fun z hz ↦ ?_)
    refine lintegral_congr_ae ((ae_nonneg_of_Iio_zero_mul hμ0).mono fun x hx ↦ ?_)
    simp [gpos, max_eq_left (mul_nonneg hx hz)]
  rw [hprod_eval (P.map X) hXY.measure_Iio_zero_left,
    hprod_eval (P.map Y) hXY.measure_Iio_zero_right]
  exact lintegral_mono_ae ((ae_nonneg_of_Iio_zero_mul hZm0).mono fun z hz ↦
    hXY.lintegral_le (hg.comp_mul_right hz))

end Multiplicativity

/-! ### Remark 4.2 and Counterexample 4.3 -/

section Counterexamples

/-- Probability parameter `1 / 2` in the unit interval `I = Set.Icc (0 : ℝ) 1` for the symmetric
Bernoulli counterexamples. -/
noncomputable def halfUnitInterval : I :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional unfolding of `halfUnitInterval`. -/
theorem halfUnitInterval_def :
    halfUnitInterval = ⟨1 / 2, by norm_num, by norm_num⟩ := by rfl

/-- Real coercion of `halfUnitInterval`. -/
@[simp, grind =]
theorem halfUnitInterval_coe : (halfUnitInterval : ℝ) = 1 / 2 := by
  rw [halfUnitInterval_def]

private lemma bernoulliMeasure_half_eq (a b : ℝ) :
    bernoulliMeasure a b halfUnitInterval =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac a + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac b := by
  have h1 : unitInterval.toNNReal halfUnitInterval = (1 / 2 : ℝ≥0) := by
    ext
    simp [halfUnitInterval_coe]
  have h2 : unitInterval.toNNReal (unitInterval.symm halfUnitInterval) = (1 / 2 : ℝ≥0) := by
    ext
    rw [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, halfUnitInterval_coe]
    norm_num
  rw [bernoulliMeasure_def, h1, h2]
  rfl

private lemma integral_bernoulliMeasure_half (a b : ℝ) (f : ℝ → ℝ) :
    ∫ z, f z ∂(bernoulliMeasure a b halfUnitInterval) = (1 / 2 : ℝ) * f a + (1 / 2 : ℝ) * f b := by
  have hint1 : Integrable f (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hint2 : Integrable f (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [bernoulliMeasure_half_eq, integral_add_measure hint1 hint2,
    integral_smul_measure, integral_smul_measure]
  simp only [ENNReal.coe_toReal, smul_eq_mul, integral_dirac]
  norm_num

/-- Counterexample showing that if `0 ≤_st Z` is weakened to `0 ≤_icx Z`, multiplicativity of
`≤_icx` fails: taking constants `X = -1`, `Y = 0` and symmetric Rademacher
`Z ~ (1/2) δ_1 + (1/2) δ_{-1}` gives `X ≤_icx Y` and `0 ≤_icx Z` (by Jensen's inequality since
`E[Z] = 0`), while `X * Z = -Z ~ Z` and `Y * Z = 0` fail `X * Z ≤_icx Y * Z` because
`E[max(Z, 0)] = 1/2 > 0 = E[max(0, 0)]`. -/
theorem not_isIncreasingConvexOrder_mul_of_icx_nonneg :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y Z : Ω → ℝ),
      Integrable X P ∧ Integrable Y P ∧ Integrable Z P ∧
        IndepFun X Z P ∧ IndepFun Y Z P ∧
        IsIncreasingConvexOrder (P.map X) (P.map Y) ∧
        IsIncreasingConvexOrder (Measure.dirac 0) (P.map Z) ∧
        ¬ IsIncreasingConvexOrder (P.map (X * Z)) (P.map (Y * Z)) := by
  let P : Measure ℝ := bernoulliMeasure (1 : ℝ) (-1 : ℝ) halfUnitInterval
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hP_map_id : P.map (id : ℝ → ℝ) = P := Measure.map_id
  have hP_int : Integrable (id : ℝ → ℝ) P := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) aestronglyMeasurable_id ?_
    have hsupp : P ({1, -1} : Set ℝ)ᶜ = 0 := by
      have hm : MeasurableSet ({1, -1} : Set ℝ) :=
        (measurableSet_singleton 1).union (measurableSet_singleton (-1))
      rw [prob_compl_eq_zero_iff hm]
      exact bernoulliMeasure_apply_of_mem_of_mem halfUnitInterval hm (by simp) (by simp)
    have hae : ∀ᵐ z ∂P, z ∈ ({1, -1} : Set ℝ) := by
      rw [ae_iff]
      exact hsupp
    filter_upwards [hae] with z hz
    rcases hz with rfl | rfl <;> norm_num
  have hP_mean : ∫ z, z ∂P = 0 := by
    change ∫ z, z ∂(bernoulliMeasure (1 : ℝ) (-1 : ℝ) halfUnitInterval) = 0
    rw [integral_bernoulliMeasure_half]
    norm_num
  have h0_icx_P : IsIncreasingConvexOrder (Measure.dirac 0) P := by
    refine isIncreasingConvexOrder_iff.mpr
      ⟨hasFiniteFirstMoment_iff.mpr ⟨inferInstance, integrable_dirac (by simp)⟩,
       hasFiniteFirstMoment_iff.mpr ⟨hP_prob, hP_int⟩, fun f _ hf_conv _ hf_intP ↦ ?_⟩
    rw [integral_dirac]
    have hj := ConvexOn.map_integral_le hf_conv (ConvexOn.continuousOn isOpen_univ hf_conv)
      isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hP_int hf_intP
    simp only [id_eq] at hj
    rwa [hP_mean] at hj
  have hmap_neg : P.map (fun z : ℝ ↦ (-1 : ℝ) * z) = P := by
    have heq : (fun z : ℝ ↦ (-1 : ℝ) * z) = Neg.neg := by ext z; ring
    rw [heq]
    change (bernoulliMeasure (1 : ℝ) (-1 : ℝ) halfUnitInterval).map Neg.neg =
      bernoulliMeasure (1 : ℝ) (-1 : ℝ) halfUnitInterval
    rw [map_bernoulliMeasure, neg_neg, bernoulliMeasure_half_eq, bernoulliMeasure_half_eq, add_comm]
  refine ⟨ℝ, inferInstance, P, hP_prob, fun _ ↦ (-1 : ℝ), fun _ ↦ (0 : ℝ), id,
    integrable_const _, integrable_const _, hP_int,
    indepFun_const_left _ _, indepFun_const_left _ _, ?_, ?_, ?_⟩
  · rw [Measure.map_const, Measure.map_const, measure_univ, one_smul, one_smul]
    exact isIncreasingConvexOrder_dirac_of_le (by norm_num)
  · rwa [hP_map_id]
  · intro hicx
    have hmulX : ((fun _ : ℝ ↦ (-1 : ℝ)) * id) = fun z : ℝ ↦ (-1 : ℝ) * z := rfl
    have hmulY : ((fun _ : ℝ ↦ (0 : ℝ)) * id) = fun _ : ℝ ↦ (0 : ℝ) := by ext z; simp
    rw [hmulX, hmulY, hmap_neg, Measure.map_const, measure_univ, one_smul] at hicx
    have h0_int : Integrable (id : ℝ → ℝ) (Measure.dirac 0) := integrable_dirac (by simp)
    have hcall_all : ∀ x : ℝ, callPriceMeasure P x ≤ callPriceMeasure (Measure.dirac 0) x :=
      ((tfae_isIncreasingConvexOrder_real hP_int h0_int).out 1 3).mp hicx
    have hcall := hcall_all 0
    have h0_call : callPriceMeasure (Measure.dirac 0) 0 = 0 := by
      simp [callPriceMeasure_apply, callPayoff_apply]
    have hP_call : callPriceMeasure P 0 = 1 / 2 := by
      rw [callPriceMeasure_apply]
      change ∫ z, callPayoff 0 z ∂(bernoulliMeasure (1 : ℝ) (-1 : ℝ) halfUnitInterval) = 1 / 2
      rw [integral_bernoulliMeasure_half]
      simp only [callPayoff_apply, sub_zero]
      norm_num
    linarith

/-- Product probability space `Exp(1) × Exp(1/2) × Bernoulli(1/2)` witnessing failure of
multiplicativity for the convolution order. -/
noncomputable def convMulCounterexampleMeasure : Measure ((ℝ × ℝ) × ℝ) :=
  ((expMeasure 1).prod (expMeasure (1 / 2))).prod
    (bernoulliMeasure (1 : ℝ) (0 : ℝ) halfUnitInterval)

/-- Definitional unfolding of `convMulCounterexampleMeasure`. -/
theorem convMulCounterexampleMeasure_def :
    convMulCounterexampleMeasure =
      ((expMeasure 1).prod (expMeasure (1 / 2))).prod
        (bernoulliMeasure (1 : ℝ) (0 : ℝ) halfUnitInterval) := by
  rfl

/-- `convMulCounterexampleMeasure` is a probability measure. -/
theorem isProbabilityMeasure_convMulCounterexampleMeasure :
    IsProbabilityMeasure convMulCounterexampleMeasure := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (expMeasure (1 / 2)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  rw [convMulCounterexampleMeasure_def]
  infer_instance

/-- Marginal laws and independence of `X ~ Exp(1)`, `Y ~ Exp(1/2)`, and `Z ~ Bernoulli(1/2)`
under `convMulCounterexampleMeasure`. -/
theorem convMulCounterexample_laws :
    HasLaw (fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.1) (expMeasure 1) convMulCounterexampleMeasure ∧
      HasLaw (fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.2) (expMeasure (1 / 2)) convMulCounterexampleMeasure ∧
      HasLaw (fun ω : (ℝ × ℝ) × ℝ ↦ ω.2) (bernoulliMeasure (1 : ℝ) (0 : ℝ) halfUnitInterval)
        convMulCounterexampleMeasure ∧
      IndepFun (fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.1) (fun ω ↦ ω.2) convMulCounterexampleMeasure ∧
      IndepFun (fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.2) (fun ω ↦ ω.2) convMulCounterexampleMeasure := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (expMeasure (1 / 2)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  refine ⟨⟨(measurable_fst.comp measurable_fst).aemeasurable, ?_⟩,
    ⟨(measurable_snd.comp measurable_fst).aemeasurable, ?_⟩,
    ⟨measurable_snd.aemeasurable, ?_⟩, ?_, ?_⟩
  · change convMulCounterexampleMeasure.map (Prod.fst ∘ Prod.fst) = expMeasure 1
    rw [convMulCounterexampleMeasure_def,
      ← Measure.map_map measurable_fst measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul,
      Measure.map_fst_prod, measure_univ, one_smul]
  · change convMulCounterexampleMeasure.map (Prod.snd ∘ Prod.fst) = expMeasure (1 / 2)
    rw [convMulCounterexampleMeasure_def,
      ← Measure.map_map measurable_snd measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul,
      Measure.map_snd_prod, measure_univ, one_smul]
  · rw [convMulCounterexampleMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]
  · rw [convMulCounterexampleMeasure_def]
    exact indepFun_prod measurable_fst measurable_id
  · rw [convMulCounterexampleMeasure_def]
    exact indepFun_prod measurable_snd measurable_id

/-- Laplace-transform ratio for `X ~ Exp(1)` and `Y ~ Exp(1/2)`:
`φ_{X,Y}(s) = (s + 1) / (2s + 1)` for all `s > 0`. -/
theorem convMulCounterexample_laplaceRatio_XY {s : ℝ} (hs : 0 < s) :
    laplaceRatio (expMeasure 1) (expMeasure (1 / 2)) s = (s + 1) / (2 * s + 1) := by
  rw [laplaceRatio_apply,
    TauCeti.Probability.mgf_id_expMeasure (by norm_num : (0 : ℝ) < 1 / 2) (by linarith),
    TauCeti.Probability.mgf_id_expMeasure one_pos (by linarith)]
  have h1 : 1 - -s = 1 + s := by ring
  have h2 : (1 : ℝ) / 2 - -s = (2 * s + 1) / 2 := by ring
  rw [h1, h2]
  have h1' : 1 + s ≠ 0 := by linarith
  have h2' : 2 * s + 1 ≠ 0 := by linarith
  field_simp [h1', h2']
  ring

/-- `X ~ Exp(1)` is convolution-dominated by `Y ~ Exp(1/2)`. -/
theorem convMulCounterexample_isConvolutionDominated_XY :
    IsConvolutionDominated (expMeasure 1) (expMeasure (1 / 2)) :=
  (expMeasure_satisfies_all_six_orders (r₁ := 1) (r₂ := 1 / 2) (by norm_num)
    (by norm_num)).2.2.2.2.1

private lemma mgf_expMeasure_mul_bernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W Z : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hW : HasLaw W (expMeasure r) P)
    (hZ : HasLaw Z (bernoulliMeasure (1 : ℝ) (0 : ℝ) halfUnitInterval) P)
    (hWZ : IndepFun W Z P) {s : ℝ} (hs : 0 < s) :
    mgf id (P.map (W * Z)) (-s) = 1 / 2 + (1 / 2) * (r / (r + s)) := by
  have hW0 : (P.map W) (Iio 0) = 0 := by rw [hW.map_eq]; exact expMeasure_Iio_zero_mul r
  have hZ0 : (P.map Z) (Iio 0) = 0 := by
    rw [hZ.map_eq]
    exact bernoulliMeasure_apply_of_notMem_of_notMem halfUnitInterval measurableSet_Iio
      (by norm_num) (by norm_num)
  rw [mgf_mul_of_indepFun_nonneg hW.aemeasurable hZ.aemeasurable hWZ hW0 hZ0 hs,
    hW.map_eq, hZ.map_eq, integral_bernoulliMeasure_half]
  simp only [mul_one, mul_zero, neg_zero]
  rw [TauCeti.Probability.mgf_id_expMeasure hr (by linarith),
    TauCeti.Probability.mgf_id_expMeasure hr (by linarith)]
  have hden : r - -s = r + s := by ring
  rw [hden, sub_zero, div_self hr.ne']
  ring

/-- Laplace-transform ratio after multiplication by `Z ~ Bernoulli(1/2)`:
`φ_{X*Z, Y*Z}(s) = (s^2 + 2s + 1) / (s^2 + (5/2)s + 1)` for all `s > 0`. -/
theorem convMulCounterexample_laplaceRatio_XZ_YZ {s : ℝ} (hs : 0 < s) :
    laplaceRatio
      (convMulCounterexampleMeasure.map (fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.1 * ω.2))
      (convMulCounterexampleMeasure.map (fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.2 * ω.2)) s =
      (s ^ 2 + 2 * s + 1) / (s ^ 2 + (5 / 2) * s + 1) := by
  have : IsProbabilityMeasure convMulCounterexampleMeasure :=
    isProbabilityMeasure_convMulCounterexampleMeasure
  obtain ⟨hX, hY, hZ, hXZ, hYZ⟩ := convMulCounterexample_laws
  rw [laplaceRatio_apply]
  have hLX := mgf_expMeasure_mul_bernoulli one_pos hX hZ hXZ hs
  have hLY := mgf_expMeasure_mul_bernoulli (by norm_num : (0 : ℝ) < 1 / 2) hY hZ hYZ hs
  change mgf id (convMulCounterexampleMeasure.map
      ((fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.2) * (fun ω ↦ ω.2))) (-s) /
    mgf id (convMulCounterexampleMeasure.map
      ((fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.1) * (fun ω ↦ ω.2))) (-s) = _
  rw [hLX, hLY]
  have h1 : 1 + s ≠ 0 := by linarith
  have h2 : (1 : ℝ) / 2 + s ≠ 0 := by linarith
  have h3 : s ^ 2 + 5 / 2 * s + 1 ≠ 0 := by nlinarith
  field_simp [h1, h2, h3]
  ring

/-- Derivative of `φ_{X*Z, Y*Z}` on `(0, ∞)`:
`φ'_{X*Z, Y*Z}(s) = (1/2) * (s^2 - 1) / (s^2 + (5/2)s + 1)^2`, which is strictly positive for
`s > 1` (violating complete monotonicity `(-1)^1 φ'(s) ≥ 0`). -/
theorem convMulCounterexample_deriv_laplaceRatio_XZ_YZ {s : ℝ} (hs : 0 < s) :
    deriv (laplaceRatio
      (convMulCounterexampleMeasure.map (fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.1 * ω.2))
      (convMulCounterexampleMeasure.map (fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.2 * ω.2))) s =
      (1 / 2) * (s ^ 2 - 1) / (s ^ 2 + (5 / 2) * s + 1) ^ 2 := by
  have hev : laplaceRatio
      (convMulCounterexampleMeasure.map (fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.1 * ω.2))
      (convMulCounterexampleMeasure.map (fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.2 * ω.2)) =ᶠ[𝓝 s]
      fun t : ℝ ↦ (t ^ 2 + 2 * t + 1) / (t ^ 2 + (5 / 2) * t + 1) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun t ht ↦
      convMulCounterexample_laplaceRatio_XZ_YZ ht
  rw [hev.deriv_eq]
  have hden : s ^ 2 + (5 / 2) * s + 1 ≠ 0 := by nlinarith
  have hd_num : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 2 * t + 1) (2 * s + 2) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by simpa using (hasDerivAt_pow 2 s)
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 2 * t + 1) (2 * s + 2 + 0) s :=
      (h1.add h2).add (hasDerivAt_const s (1 : ℝ))
    simpa only [add_zero] using h3
  have hd_den : HasDerivAt (fun t : ℝ ↦ t ^ 2 + (5 / 2) * t + 1) (2 * s + 5 / 2) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by simpa using (hasDerivAt_pow 2 s)
    have h2 : HasDerivAt (fun t : ℝ ↦ (5 / 2) * t) (5 / 2) s := by
      simpa using (hasDerivAt_id s).const_mul (5 / 2 : ℝ)
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + (5 / 2) * t + 1) (2 * s + 5 / 2 + 0) s :=
      (h1.add h2).add (hasDerivAt_const s (1 : ℝ))
    simpa only [add_zero] using h3
  have hquot : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + 2 * t + 1) / (t ^ 2 + (5 / 2) * t + 1))
      (((2 * s + 2) * (s ^ 2 + (5 / 2) * s + 1) - (s ^ 2 + 2 * s + 1) * (2 * s + 5 / 2)) /
        (s ^ 2 + (5 / 2) * s + 1) ^ 2) s :=
    hd_num.div hd_den hden
  rw [hquot.deriv]
  field_simp [hden]
  ring

/-- The convolution order is **not** multiplicative, even for nonnegative independent random
variables `X ~ Exp(1)`, `Y ~ Exp(1/2)`, `Z ~ Bernoulli(1/2)` with `0 ≤_st Z` and `X ≤_conv Y`. -/
theorem not_isConvolutionDominated_mul_of_indepFun :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y Z : Ω → ℝ),
      Measurable X ∧ Measurable Y ∧ Measurable Z ∧
        IndepFun X Z P ∧ IndepFun Y Z P ∧
        StochOrderLe (Measure.dirac 0) (P.map Z) ∧
        IsConvolutionDominated (P.map X) (P.map Y) ∧
        ¬ IsConvolutionDominated (P.map (X * Z)) (P.map (Y * Z)) := by
  have hP : IsProbabilityMeasure convMulCounterexampleMeasure :=
    isProbabilityMeasure_convMulCounterexampleMeasure
  obtain ⟨hX, hY, hZ, hXZ, hYZ⟩ := convMulCounterexample_laws
  have hZ0 : (convMulCounterexampleMeasure.map (fun ω : (ℝ × ℝ) × ℝ ↦ ω.2)) (Iio 0) = 0 := by
    rw [hZ.map_eq]
    exact bernoulliMeasure_apply_of_notMem_of_notMem halfUnitInterval measurableSet_Iio
      (by norm_num) (by norm_num)
  have hZ_st : StochOrderLe (Measure.dirac 0)
      (convMulCounterexampleMeasure.map (fun ω : (ℝ × ℝ) × ℝ ↦ ω.2)) := by
    have := isProbMap_mul measurable_snd.aemeasurable (P := convMulCounterexampleMeasure)
    exact stochOrderLe_dirac_zero_iff.mpr hZ0
  refine ⟨(ℝ × ℝ) × ℝ, inferInstance, convMulCounterexampleMeasure, hP,
    fun ω ↦ ω.1.1, fun ω ↦ ω.1.2, fun ω ↦ ω.2,
    measurable_fst.comp measurable_fst, measurable_snd.comp measurable_fst, measurable_snd,
    hXZ, hYZ, hZ_st, ?_, ?_⟩
  · rw [hX.map_eq, hY.map_eq]
    exact convMulCounterexample_isConvolutionDominated_XY
  · intro hconv
    have hX_meas : Measurable (fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.1) := measurable_fst.comp measurable_fst
    have hY_meas : Measurable (fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.2) := measurable_snd.comp measurable_fst
    have := isProbMap_mul (hX_meas.mul measurable_snd).aemeasurable
      (P := convMulCounterexampleMeasure)
    have := isProbMap_mul (hY_meas.mul measurable_snd).aemeasurable
      (P := convMulCounterexampleMeasure)
    have hXZ0 : (convMulCounterexampleMeasure.map
        ((fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.1) * (fun ω ↦ ω.2))) (Iio 0) = 0 := by
      have := isProbMap_mul hX_meas.aemeasurable (P := convMulCounterexampleMeasure)
      have := isProbMap_mul measurable_snd.aemeasurable (P := convMulCounterexampleMeasure)
      rw [map_mul_eq_prod_map_of_indepFun hX_meas.aemeasurable measurable_snd.aemeasurable hXZ]
      exact map_mul_Iio_zero (by rw [hX.map_eq]; exact expMeasure_Iio_zero_mul 1) hZ0
    have hYZ0 : (convMulCounterexampleMeasure.map
        ((fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.2) * (fun ω ↦ ω.2))) (Iio 0) = 0 := by
      have := isProbMap_mul hY_meas.aemeasurable (P := convMulCounterexampleMeasure)
      have := isProbMap_mul measurable_snd.aemeasurable (P := convMulCounterexampleMeasure)
      rw [map_mul_eq_prod_map_of_indepFun hY_meas.aemeasurable measurable_snd.aemeasurable hYZ]
      exact map_mul_Iio_zero (by rw [hY.map_eq]; exact expMeasure_Iio_zero_mul (1 / 2)) hZ0
    have hcm := (isConvolutionDominated_iff_forall_iteratedDeriv_laplaceRatio_of_nonneg
      hXZ0 hYZ0).mp hconv 1 2 (by norm_num)
    simp only [pow_one, iteratedDeriv_one] at hcm
    have hd := convMulCounterexample_deriv_laplaceRatio_XZ_YZ (s := 2) (by norm_num)
    change (-1 : ℝ) * deriv (laplaceRatio
      (convMulCounterexampleMeasure.map (fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.1 * ω.2))
      (convMulCounterexampleMeasure.map (fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.2 * ω.2))) 2 ≥ 0 at hcm
    rw [hd] at hcm
    norm_num at hcm

end Counterexamples

end Papers.arxiv_1904_02264
