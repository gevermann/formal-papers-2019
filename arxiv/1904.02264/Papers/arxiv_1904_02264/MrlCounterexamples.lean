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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1904_02264.Defs
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_1904_02264.Characterizations
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Mean Residual Life Order and Counterexample 4.7

Formalizes Section 4, Counterexample 4.7 from Mohsen Soltanifar, *Some Results on the Additivity
and Multiplication Order Preserving Properties of Stochastic Orders* (`arXiv:1904.02264v5`,
*Mathematics* 2022, 10(22), 4362):

* **General Gaussian MRL comparison** (`mrlOrder_gaussianReal`): for `μ₁ ≤ μ₂` and `0 < v₁ ≤ v₂`,
  `N(μ₁, v₁) ≤_mrl N(μ₂, v₂)`.
* **Counterexample 4.7** (`ManuscriptFile.tex:254-257`): `≤_mrl` is not additive, witnessed by
  `X ~ N(0, 1)`, `Y ~ N(1, 2)`, and independent `Z ~ LogNormal(1/4, 1)`
  (`not_mrlOrder_conv_gaussian_logNormal`, `not_mrlOrder_add_of_indepFun`).

Counterexample 4.8 (non-multiplicativity of `≤_mrl` and the integrability analysis of its
source witness) is formalized in `Papers.arxiv_1904_02264.MrlMulCounterexample`.

All results are proved under standard Lean axioms.

## Source correspondence

Compiled source: `ManuscriptFile.tex` (`arXiv:1904.02264v5`):
* Section 4, Counterexample 4.7 (lines 254–257): `mrlOrder_gaussianReal`,
  `not_mrlOrder_conv_gaussian_logNormal`, `not_mrlOrder_add_of_indepFun`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1904_02264

/-! ### Shared Survival and Convolution Helpers -/

private lemma survivalFun_eq_measureReal_Ioi (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    survivalFun μ t = μ.real (Ioi t) := by
  rw [survivalFun_def, cdf_eq_real, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

private lemma survivalFun_conv {μ η : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] (t : ℝ) :
    survivalFun (μ ∗ η) t = ∫ z, survivalFun μ (t - z) ∂η := by
  rw [survivalFun_eq_measureReal_Ioi, Measure.conv,
    map_measureReal_apply measurable_add measurableSet_Ioi,
    measureReal_def, Measure.prod_apply_symm (measurable_add measurableSet_Ioi)]
  have hset_eq : ∀ z : ℝ,
      (fun x : ℝ ↦ (x, z)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Ioi t) = Ioi (t - z) := by
    intro z; ext x; simp [sub_lt_iff_lt_add]
  have hmeas_int : Integrable (fun z : ℝ ↦ survivalFun μ (t - z)) η := by
    refine Integrable.of_bound
      ((antitone_survivalFun μ).measurable.comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable
      1 (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (survivalFun_nonneg μ _)]
    exact survivalFun_le_one μ _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z ↦ survivalFun_nonneg μ _)
    hmeas_int.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun z ↦ ?_
  rw [hset_eq z, survivalFun_eq_measureReal_Ioi, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma integrable_id_conv {μ η : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hμ : Integrable id μ) (hη : Integrable id η) :
    Integrable id (μ ∗ η) := by
  rw [Measure.conv, integrable_map_measure aestronglyMeasurable_id measurable_add.aemeasurable]
  exact (hμ.comp_fst (ν := η)).add (hη.comp_snd (μ := μ))

private lemma integrable_id_logNormal_quarter :
    Integrable id (logNormalMeasure (1 / 4) 1) := by
  change Integrable (fun x : ℝ ↦ x) (logNormalMeasure (1 / 4) 1)
  have h := integrable_pow_logNormalMeasure (1 / 4) 1 1
  simpa only [pow_one] using h

private lemma mrlTailIntegral_le_zero_add_max {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (a : ℝ) :
    mrlTailIntegral μ a ≤ mrlTailIntegral μ 0 + max (-a) 0 := by
  rcases le_or_gt 0 a with ha | ha
  · have hle : mrlTailIntegral μ a ≤ mrlTailIntegral μ 0 := antitone_mrlTailIntegral hμ ha
    linarith [le_max_right (-a) 0]
  · have hsplit : mrlTailIntegral μ a =
        (∫ u in Ioc a 0, survivalFun μ u) + mrlTailIntegral μ 0 := by
      rw [mrlTailIntegral_def, mrlTailIntegral_def,
        ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (integrableOn_survivalFun_Ioc μ a 0) (integrableOn_survivalFun_Ioi hμ 0),
        Ioc_union_Ioi_eq_Ioi ha.le]
    have hioc : ∫ u in Ioc a 0, survivalFun μ u ≤ -a := by
      have h1 : ∫ u in Ioc a 0, survivalFun μ u ≤ ∫ _ in Ioc a 0, (1 : ℝ) :=
        setIntegral_mono_on (integrableOn_survivalFun_Ioc μ a 0)
          (integrableOn_const (by simp)) measurableSet_Ioc fun u _ ↦ survivalFun_le_one μ u
      simpa [Real.volume_real_Ioc_of_le ha.le] using h1
    rw [hsplit, max_eq_left (by linarith : 0 ≤ -a)]
    linarith

private lemma mrlTailIntegral_conv {μ η : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hμ : Integrable id μ) (hη : Integrable id η) (t : ℝ) :
    mrlTailIntegral (μ ∗ η) t = ∫ z, mrlTailIntegral μ (t - z) ∂η := by
  have hconv_int : Integrable id (μ ∗ η) := integrable_id_conv hμ hη
  have hS_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (survivalFun μ (p.1 - p.2))) :=
    ((antitone_survivalFun μ).measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  have hL :
      ENNReal.ofReal (mrlTailIntegral (μ ∗ η) t) =
        ∫⁻ z, ENNReal.ofReal (mrlTailIntegral μ (t - z)) ∂η := by
    have hI_int := integrableOn_survivalFun_Ioi hconv_int t
    rw [mrlTailIntegral_def,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u ↦ survivalFun_nonneg _ u)
        hI_int.aestronglyMeasurable,
      ENNReal.ofReal_toReal
        ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u ↦ survivalFun_nonneg _ u)).mp
          hI_int.hasFiniteIntegral).ne]
    have hcongr1 :
        ∫⁻ u in Ioi t, ENNReal.ofReal (survivalFun (μ ∗ η) u) =
          ∫⁻ u in Ioi t, ∫⁻ z, ENNReal.ofReal (survivalFun μ (u - z)) ∂η := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [survivalFun_conv]
      have hmeas_z : Integrable (fun z : ℝ ↦ survivalFun μ (u - z)) η := by
        refine Integrable.of_bound
          ((antitone_survivalFun μ).measurable.comp
            (measurable_const.sub measurable_id)).aestronglyMeasurable
          1 (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_of_nonneg (survivalFun_nonneg μ _)]
        exact survivalFun_le_one μ _
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z ↦ survivalFun_nonneg μ _)
        hmeas_z.aestronglyMeasurable,
        ENNReal.ofReal_toReal
          ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z ↦ survivalFun_nonneg μ _)).mp
            hmeas_z.hasFiniteIntegral).ne]
    rw [hcongr1, lintegral_lintegral_swap hS_meas.aemeasurable]
    refine lintegral_congr fun z ↦ ?_
    have hshift :
        ∫⁻ u in Ioi t, ENNReal.ofReal (survivalFun μ (u - z)) =
          ∫⁻ v in Ioi (t - z), ENNReal.ofReal (survivalFun μ v) := by
      have h1 := lintegral_add_right_eq_self (μ := volume)
        (f := fun v : ℝ ↦ (Ioi (t - z)).indicator (fun w ↦ ENNReal.ofReal (survivalFun μ w)) v)
        (-z)
      rw [lintegral_indicator measurableSet_Ioi] at h1
      rw [← h1, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : t < u
      · have hu' : t - z < u + -z := by linarith
        rw [Set.indicator_of_mem (show u ∈ Ioi t from hu),
          Set.indicator_of_mem (show u + -z ∈ Ioi (t - z) from hu'), sub_eq_add_neg]
      · have hu' : ¬ t - z < u + -z := by linarith
        rw [Set.indicator_of_notMem (show u ∉ Ioi t from hu),
          Set.indicator_of_notMem (show u + -z ∉ Ioi (t - z) from hu')]
    rw [hshift]
    have hIz := integrableOn_survivalFun_Ioi hμ (t - z)
    rw [mrlTailIntegral_def,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun v ↦ survivalFun_nonneg μ v)
        hIz.aestronglyMeasurable,
      ENNReal.ofReal_toReal
        ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun v ↦ survivalFun_nonneg μ v)).mp
          hIz.hasFiniteIntegral).ne]
  have hI_nn : 0 ≤ mrlTailIntegral (μ ∗ η) t := by
    rw [mrlTailIntegral_def]
    exact setIntegral_nonneg measurableSet_Ioi fun u _ ↦ survivalFun_nonneg _ u
  have hIz_nn : ∀ z : ℝ, 0 ≤ mrlTailIntegral μ (t - z) := fun z ↦ by
    rw [mrlTailIntegral_def]
    exact setIntegral_nonneg measurableSet_Ioi fun u _ ↦ survivalFun_nonneg μ u
  have hIz_meas : AEStronglyMeasurable (fun z : ℝ ↦ mrlTailIntegral μ (t - z)) η :=
    ((continuous_mrlTailIntegral hμ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hIz_nn) hIz_meas, ← hL,
    ENNReal.toReal_ofReal hI_nn]

/-! ### Part 1: General Gaussian Mean Residual Life Order -/

section GaussianMrl

private lemma survivalFun_gaussianReal_eq_cdf (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    survivalFun (gaussianReal m v) t = cdf (gaussianReal 0 1) ((m - t) / √(v : ℝ)) := by
  rw [survivalFun_def, cdf_gaussianReal_eq_cdf_zero_one m hv t,
    ← cdf_gaussianReal_zero_one_neg]
  congr 1
  ring

private lemma survivalFun_gaussianReal_zero_one_eq_cdf (z : ℝ) :
    survivalFun (gaussianReal 0 1) z = cdf (gaussianReal 0 1) (-z) := by
  simpa using survivalFun_gaussianReal_eq_cdf 0 one_ne_zero z

private lemma survivalFun_gaussianReal_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    0 < survivalFun (gaussianReal m v) t := by
  rw [survivalFun_def]
  exact sub_pos.mpr (cdf_gaussianReal_lt_one m hv t)

private lemma hasDerivAt_survivalFun_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    HasDerivAt (survivalFun (gaussianReal m v)) (-gaussianPDFReal m v t) t := by
  have h : survivalFun (gaussianReal m v) = fun x ↦ 1 - cdf (gaussianReal m v) x :=
    funext (survivalFun_def (gaussianReal m v))
  rw [h]
  simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_cdf_gaussianReal m hv t)

private lemma hasDerivAt_gaussianPDFReal_zero_one (z : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-z * gaussianPDFReal 0 1 z) z := by
  have hdef : gaussianPDFReal 0 1 =
      fun x : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
    ext x
    rw [gaussianPDFReal_def]
    simp [neg_div]
  rw [hdef]
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2)))
      (Real.exp (-(z ^ 2 / 2)) * (-z)) z := by
    have hpow : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-z) z := by
      convert (((hasDerivAt_pow 2 z).div_const 2).fun_neg) using 1
      ring
    exact hpow.exp
  convert hexp.const_mul (√(2 * Real.pi))⁻¹ using 1
  ring

private lemma tendsto_gaussianPDFReal_zero_one_atTop :
    Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have harg : Tendsto (fun z : ℝ ↦ -(z ^ 2 / 2)) atTop atBot := by
    have hsq : Tendsto (fun z : ℝ ↦ z ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const zero_lt_two
    exact tendsto_neg_atTop_atBot.comp hsq
  have hexp : Tendsto (fun z : ℝ ↦ Real.exp (-(z ^ 2 / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp harg
  simpa [gaussianPDFReal_def, neg_div] using hexp.const_mul (√(2 * Real.pi))⁻¹

private lemma mul_survivalFun_gaussianReal_zero_one_le (b : ℝ) :
    b * survivalFun (gaussianReal 0 1) b ≤ gaussianPDFReal 0 1 b := by
  have hint_pdf : IntegrableOn (gaussianPDFReal 0 1) (Ioi b) :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hlim_S : Tendsto (fun R : ℝ ↦ ∫ u in b..R, gaussianPDFReal 0 1 u) atTop
      (𝓝 (survivalFun (gaussianReal 0 1) b)) := by
    have h1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (μ := volume)
      (f := gaussianPDFReal 0 1) b hint_pdf tendsto_id
    rwa [integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero b,
      zero_sub, NNReal.coe_one, Real.sqrt_one, div_one,
      ← survivalFun_gaussianReal_zero_one_eq_cdf] at h1
  have hle_R : ∀ᶠ R in atTop,
      b * (∫ u in b..R, gaussianPDFReal 0 1 u) ≤ gaussianPDFReal 0 1 b := by
    filter_upwards [eventually_ge_atTop b] with R hR
    have hftc : ∫ u in b..R, u * gaussianPDFReal 0 1 u =
        gaussianPDFReal 0 1 b - gaussianPDFReal 0 1 R := by
      have hd : ∀ x ∈ uIcc b R,
          HasDerivAt (fun u ↦ -gaussianPDFReal 0 1 u) (x * gaussianPDFReal 0 1 x) x := fun x _ ↦ by
        simpa using (hasDerivAt_gaussianPDFReal_zero_one x).fun_neg
      have hint : IntervalIntegrable (fun u ↦ u * gaussianPDFReal 0 1 u) volume b R :=
        (continuous_id.mul (by unfold gaussianPDFReal; fun_prop)).intervalIntegrable b R
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      ring
    have hmono : b * (∫ u in b..R, gaussianPDFReal 0 1 u) ≤
        ∫ u in b..R, u * gaussianPDFReal 0 1 u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hR
        ((by unfold gaussianPDFReal; fun_prop :
          Continuous fun u ↦ b * gaussianPDFReal 0 1 u).intervalIntegrable b R)
        ((continuous_id.mul (by unfold gaussianPDFReal; fun_prop)).intervalIntegrable b R)
        fun u hu ↦ mul_le_mul_of_nonneg_right hu.1 (gaussianPDFReal_nonneg 0 1 u)
    linarith [gaussianPDFReal_nonneg 0 1 R]
  exact le_of_tendsto (hlim_S.const_mul b) hle_R

private lemma hasDerivAt_stdGaussianTailAux (x : ℝ) :
    HasDerivAt (fun u ↦ gaussianPDFReal 0 1 u - u * survivalFun (gaussianReal 0 1) u)
      (-survivalFun (gaussianReal 0 1) x) x := by
  have h1 := hasDerivAt_gaussianPDFReal_zero_one x
  have h2 := (hasDerivAt_id' x).fun_mul (hasDerivAt_survivalFun_gaussianReal 0 one_ne_zero x)
  have h3 := h1.fun_sub h2
  have hval :
      -x * gaussianPDFReal 0 1 x -
        (1 * survivalFun (gaussianReal 0 1) x + x * -gaussianPDFReal 0 1 x) =
        -survivalFun (gaussianReal 0 1) x := by ring
  rw [hval] at h3
  exact h3

private lemma mrlTailIntegral_gaussianReal_zero_one (z : ℝ) :
    mrlTailIntegral (gaussianReal 0 1) z =
      gaussianPDFReal 0 1 z - z * survivalFun (gaussianReal 0 1) z := by
  set g : ℝ → ℝ := fun x ↦ gaussianPDFReal 0 1 x - x * survivalFun (gaussianReal 0 1) x
  have hg_deriv : ∀ x : ℝ, HasDerivAt (fun u ↦ -g u) (survivalFun (gaussianReal 0 1) x) x :=
    fun x ↦ by simpa [g] using (hasDerivAt_stdGaussianTailAux x).fun_neg
  have hS_cont : Continuous (survivalFun (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_survivalFun_gaussianReal 0 one_ne_zero x).continuousAt
  have hint_S : IntegrableOn (survivalFun (gaussianReal 0 1)) (Ioi z) :=
    integrableOn_survivalFun_Ioi ((memLp_id_gaussianReal 1).integrable le_rfl) z
  have hlim1 : Tendsto (fun R : ℝ ↦ ∫ u in z..R, survivalFun (gaussianReal 0 1) u) atTop
      (𝓝 (mrlTailIntegral (gaussianReal 0 1) z)) := by
    rw [mrlTailIntegral_def]
    exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (μ := volume) z hint_S tendsto_id
  have hg_zero : Tendsto g atTop (𝓝 0) := by
    have hprod_zero : Tendsto (fun b : ℝ ↦ b * survivalFun (gaussianReal 0 1) b) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ tendsto_gaussianPDFReal_zero_one_atTop
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
        exact mul_nonneg hb (survivalFun_nonneg _ b)
      · exact Eventually.of_forall mul_survivalFun_gaussianReal_zero_one_le
    simpa [g] using tendsto_gaussianPDFReal_zero_one_atTop.sub hprod_zero
  have hlim2 : Tendsto (fun R : ℝ ↦ ∫ u in z..R, survivalFun (gaussianReal 0 1) u) atTop
      (𝓝 (g z)) := by
    have hsub : Tendsto (fun R : ℝ ↦ g z - g R) atTop (𝓝 (g z)) := by
      simpa using (tendsto_const_nhds (x := g z)).sub hg_zero
    refine hsub.congr fun R ↦ ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hg_deriv x)
      (hS_cont.intervalIntegrable z R)]
    ring
  exact tendsto_nhds_unique hlim1 hlim2

private lemma mrlTailIntegral_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    mrlTailIntegral (gaussianReal m v) t =
      √(v : ℝ) * mrlTailIntegral (gaussianReal 0 1) ((t - m) / √(v : ℝ)) := by
  set σ : ℝ := √(v : ℝ)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hS_eq : ∀ u : ℝ,
      survivalFun (gaussianReal m v) u = survivalFun (gaussianReal 0 1) ((u - m) / σ) := by
    intro u
    rw [survivalFun_gaussianReal_eq_cdf m hv u, survivalFun_gaussianReal_zero_one_eq_cdf]
    congr 1; ring
  have hint_mv : IntegrableOn (survivalFun (gaussianReal m v)) (Ioi t) :=
    integrableOn_survivalFun_Ioi ((memLp_id_gaussianReal 1).integrable le_rfl) t
  have hint_01 : IntegrableOn (survivalFun (gaussianReal 0 1)) (Ioi ((t - m) / σ)) :=
    integrableOn_survivalFun_Ioi ((memLp_id_gaussianReal 1).integrable le_rfl) ((t - m) / σ)
  have hlim1 : Tendsto (fun R : ℝ ↦ ∫ u in t..R, survivalFun (gaussianReal m v) u) atTop
      (𝓝 (mrlTailIntegral (gaussianReal m v) t)) := by
    rw [mrlTailIntegral_def]
    exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (μ := volume) t hint_mv tendsto_id
  have hR_tendsto : Tendsto (fun R : ℝ ↦ (R - m) / σ) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-m) tendsto_id).atTop_div_const hσ
  have hlim2 : Tendsto (fun R : ℝ ↦ ∫ u in t..R, survivalFun (gaussianReal m v) u) atTop
      (𝓝 (σ * mrlTailIntegral (gaussianReal 0 1) ((t - m) / σ))) := by
    have hbase : Tendsto
        (fun R : ℝ ↦ σ * ∫ s in ((t - m) / σ)..((R - m) / σ), survivalFun (gaussianReal 0 1) s)
        atTop (𝓝 (σ * mrlTailIntegral (gaussianReal 0 1) ((t - m) / σ))) := by
      rw [mrlTailIntegral_def]
      exact (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (μ := volume)
        ((t - m) / σ) hint_01 hR_tendsto).const_mul σ
    refine hbase.congr fun R ↦ ?_
    simp_rw [hS_eq]
    rw [intervalIntegral.integral_comp_sub_right
        (fun y : ℝ ↦ survivalFun (gaussianReal 0 1) (y / σ)) m,
      intervalIntegral.integral_comp_div (f := survivalFun (gaussianReal 0 1)) hσ.ne',
      smul_eq_mul]
  exact tendsto_nhds_unique hlim1 hlim2

private lemma meanResidualLife_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    meanResidualLife (gaussianReal m v) t =
      √(v : ℝ) * meanResidualLife (gaussianReal 0 1) ((t - m) / √(v : ℝ)) := by
  rw [meanResidualLife_def, meanResidualLife_def, ← mrlTailIntegral_def, ← mrlTailIntegral_def,
    mrlTailIntegral_gaussianReal m hv t, survivalFun_gaussianReal_eq_cdf m hv t,
    survivalFun_gaussianReal_zero_one_eq_cdf, mul_div_assoc]
  congr 3
  ring

private noncomputable def stdGaussianHazard (z : ℝ) : ℝ :=
  gaussianPDFReal 0 1 z / survivalFun (gaussianReal 0 1) z

private lemma meanResidualLife_gaussianReal_zero_one_eq (z : ℝ) :
    meanResidualLife (gaussianReal 0 1) z = stdGaussianHazard z - z := by
  have hS : 0 < survivalFun (gaussianReal 0 1) z := survivalFun_gaussianReal_pos 0 one_ne_zero z
  rw [meanResidualLife_def, ← mrlTailIntegral_def, mrlTailIntegral_gaussianReal_zero_one z,
    sub_div, mul_div_cancel_right₀ z hS.ne', stdGaussianHazard]

private lemma meanResidualLife_gaussianReal_zero_one_pos (z : ℝ) :
    0 < meanResidualLife (gaussianReal 0 1) z := by
  have hS : 0 < survivalFun (gaussianReal 0 1) z := survivalFun_gaussianReal_pos 0 one_ne_zero z
  have hI : 0 < mrlTailIntegral (gaussianReal 0 1) z :=
    (mrlTailIntegral_pos_iff_survivalFun_pos ((memLp_id_gaussianReal 1).integrable le_rfl) z).mpr hS
  rw [meanResidualLife_def, ← mrlTailIntegral_def]
  exact div_pos hI hS

private lemma stdGaussianHazard_pos (z : ℝ) : 0 < stdGaussianHazard z :=
  div_pos (gaussianPDFReal_pos 0 1 z one_ne_zero) (survivalFun_gaussianReal_pos 0 one_ne_zero z)

private lemma hasDerivAt_stdGaussianHazard (z : ℝ) :
    HasDerivAt stdGaussianHazard
      (stdGaussianHazard z * meanResidualLife (gaussianReal 0 1) z) z := by
  have hS : survivalFun (gaussianReal 0 1) z ≠ 0 :=
    (survivalFun_gaussianReal_pos 0 one_ne_zero z).ne'
  have hd : HasDerivAt (fun x ↦ gaussianPDFReal 0 1 x / survivalFun (gaussianReal 0 1) x)
      (((-z * gaussianPDFReal 0 1 z) * survivalFun (gaussianReal 0 1) z -
        gaussianPDFReal 0 1 z * (-gaussianPDFReal 0 1 z)) /
          (survivalFun (gaussianReal 0 1) z) ^ 2) z :=
    (hasDerivAt_gaussianPDFReal_zero_one z).fun_div
      (hasDerivAt_survivalFun_gaussianReal 0 one_ne_zero z) hS
  have hval :
      ((-z * gaussianPDFReal 0 1 z) * survivalFun (gaussianReal 0 1) z -
        gaussianPDFReal 0 1 z * (-gaussianPDFReal 0 1 z)) /
          (survivalFun (gaussianReal 0 1) z) ^ 2 =
        stdGaussianHazard z * meanResidualLife (gaussianReal 0 1) z := by
    rw [meanResidualLife_gaussianReal_zero_one_eq, stdGaussianHazard]
    field_simp [hS]
    ring
  rw [hval] at hd
  exact hd

private lemma monotone_stdGaussianHazard : Monotone stdGaussianHazard := by
  refine monotone_of_deriv_nonneg
    (fun z ↦ (hasDerivAt_stdGaussianHazard z).differentiableAt) fun z ↦ ?_
  rw [(hasDerivAt_stdGaussianHazard z).deriv]
  exact mul_nonneg (stdGaussianHazard_pos z).le (meanResidualLife_gaussianReal_zero_one_pos z).le

private lemma stdGaussianHazard_mul_mrl_le_one (z : ℝ) :
    stdGaussianHazard z * meanResidualLife (gaussianReal 0 1) z ≤ 1 := by
  have hS_pos : 0 < survivalFun (gaussianReal 0 1) z :=
    survivalFun_gaussianReal_pos 0 one_ne_zero z
  have hbound : ∀ u ∈ Ioi z,
      stdGaussianHazard z * survivalFun (gaussianReal 0 1) u ≤ gaussianPDFReal 0 1 u := by
    intro u hu
    have hmono : stdGaussianHazard z ≤ stdGaussianHazard u :=
      monotone_stdGaussianHazard (le_of_lt hu)
    rw [stdGaussianHazard] at hmono
    exact (le_div_iff₀ (survivalFun_gaussianReal_pos 0 one_ne_zero u)).mp hmono
  have hint_S : IntegrableOn (survivalFun (gaussianReal 0 1)) (Ioi z) :=
    integrableOn_survivalFun_Ioi ((memLp_id_gaussianReal 1).integrable le_rfl) z
  have hint_pdf : IntegrableOn (gaussianPDFReal 0 1) (Ioi z) :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hint_le : stdGaussianHazard z * mrlTailIntegral (gaussianReal 0 1) z ≤
      survivalFun (gaussianReal 0 1) z := by
    rw [mrlTailIntegral_def, ← integral_const_mul,
      survivalFun_gaussianReal_zero_one_eq_cdf]
    have hpdf_eq : ∫ u in Ioi z, gaussianPDFReal 0 1 u = cdf (gaussianReal 0 1) (-z) := by
      simpa using integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero z
    rw [← hpdf_eq]
    exact setIntegral_mono_on (hint_S.const_mul _) hint_pdf measurableSet_Ioi hbound
  rw [meanResidualLife_def, ← mrlTailIntegral_def, ← mul_div_assoc]
  exact (div_le_one hS_pos).mpr hint_le

private lemma hasDerivAt_meanResidualLife_gaussianReal_zero_one (z : ℝ) :
    HasDerivAt (meanResidualLife (gaussianReal 0 1))
      (stdGaussianHazard z * meanResidualLife (gaussianReal 0 1) z - 1) z :=
  ((hasDerivAt_stdGaussianHazard z).fun_sub (hasDerivAt_id z)).congr_of_eventuallyEq
    (Eventually.of_forall meanResidualLife_gaussianReal_zero_one_eq)

private lemma antitone_meanResidualLife_gaussianReal_zero_one :
    Antitone (meanResidualLife (gaussianReal 0 1)) := by
  refine antitone_of_deriv_nonpos
    (fun z ↦ (hasDerivAt_meanResidualLife_gaussianReal_zero_one z).differentiableAt) fun z ↦ ?_
  rw [(hasDerivAt_meanResidualLife_gaussianReal_zero_one z).deriv]
  linarith [stdGaussianHazard_mul_mrl_le_one z]

private lemma hasDerivAt_const_div {a σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ a / x) (-a / σ ^ 2) σ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ a * x⁻¹) (-(a * (σ ^ 2)⁻¹)) σ := by
    simpa [mul_neg] using (hasDerivAt_inv hσ).const_mul a
  have hfun : (fun x : ℝ ↦ a / x) = fun x : ℝ ↦ a * x⁻¹ := funext fun x ↦ div_eq_mul_inv a x
  rw [hfun, show -a / σ ^ 2 = -(a * (σ ^ 2)⁻¹) by ring]
  exact h1

private lemma monotoneOn_scale_mrl_gaussianReal_zero_one (a : ℝ) :
    MonotoneOn (fun σ : ℝ ↦ σ * meanResidualLife (gaussianReal 0 1) (a / σ)) (Ioi 0) := by
  set F : ℝ → ℝ := fun σ ↦ σ * meanResidualLife (gaussianReal 0 1) (a / σ)
  have hderiv : ∀ σ ∈ Ioi (0 : ℝ),
      HasDerivAt F
        (stdGaussianHazard (a / σ) *
          (1 - (a / σ) * meanResidualLife (gaussianReal 0 1) (a / σ))) σ := by
    intro σ hσ
    have hσ_ne : σ ≠ 0 := ne_of_gt hσ
    have hcomp : HasDerivAt (fun x : ℝ ↦ meanResidualLife (gaussianReal 0 1) (a / x))
        ((stdGaussianHazard (a / σ) * meanResidualLife (gaussianReal 0 1) (a / σ) - 1) *
          (-a / σ ^ 2)) σ :=
      (hasDerivAt_meanResidualLife_gaussianReal_zero_one (a / σ)).comp σ
        (hasDerivAt_const_div hσ_ne)
    have hmul := (hasDerivAt_id' σ).fun_mul hcomp
    have hval :
        1 * meanResidualLife (gaussianReal 0 1) (a / σ) +
          σ * ((stdGaussianHazard (a / σ) * meanResidualLife (gaussianReal 0 1) (a / σ) - 1) *
            (-a / σ ^ 2)) =
          stdGaussianHazard (a / σ) *
            (1 - (a / σ) * meanResidualLife (gaussianReal 0 1) (a / σ)) := by
      rw [meanResidualLife_gaussianReal_zero_one_eq]
      field_simp [hσ_ne]
      ring
    rw [hval] at hmul
    exact hmul
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun σ hσ ↦ (hderiv σ hσ).continuousAt.continuousWithinAt)
    (fun σ hσ ↦ (hderiv σ (interior_subset hσ)).differentiableAt.differentiableWithinAt)
    fun σ hσ ↦ ?_
  have hσ_pos : 0 < σ := interior_subset hσ
  rw [(hderiv σ hσ_pos).deriv]
  refine mul_nonneg (stdGaussianHazard_pos _).le ?_
  set z := a / σ
  rcases le_or_gt z 0 with hz | hz
  · have hm : 0 ≤ meanResidualLife (gaussianReal 0 1) z :=
      (meanResidualLife_gaussianReal_zero_one_pos z).le
    nlinarith
  · have hz_lt : z < stdGaussianHazard z := by
      linarith [meanResidualLife_gaussianReal_zero_one_eq z,
        meanResidualLife_gaussianReal_zero_one_pos z]
    have hm : 0 < meanResidualLife (gaussianReal 0 1) z :=
      meanResidualLife_gaussianReal_zero_one_pos z
    have h1 : z * meanResidualLife (gaussianReal 0 1) z ≤
        stdGaussianHazard z * meanResidualLife (gaussianReal 0 1) z :=
      mul_le_mul_of_nonneg_right hz_lt.le hm.le
    linarith [stdGaussianHazard_mul_mrl_le_one z]

/-- **Gaussian mean residual life comparison** (Section 4, Counterexample 4.7):
for nonzero variances, `N(μ₁, v₁) ≤_mrl N(μ₂, v₂)` whenever `μ₁ ≤ μ₂` and `v₁ ≤ v₂`. -/
theorem mrlOrder_gaussianReal {μ₁ μ₂ : ℝ} {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hμ : μ₁ ≤ μ₂) (hv : v₁ ≤ v₂) :
    MrlOrder (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂) := by
  rw [mrlOrder_iff_forall_le (survivalFun_gaussianReal_pos μ₁ hv₁)
    (survivalFun_gaussianReal_pos μ₂ hv₂)]
  intro t
  rw [meanResidualLife_gaussianReal μ₁ hv₁ t, meanResidualLife_gaussianReal μ₂ hv₂ t]
  have hσ₁ : 0 < √(v₁ : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁))
  have hσ₂ : 0 < √(v₂ : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂))
  have hσ_le : √(v₁ : ℝ) ≤ √(v₂ : ℝ) := Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr hv)
  have hstep1 :
      √(v₁ : ℝ) * meanResidualLife (gaussianReal 0 1) ((t - μ₁) / √(v₁ : ℝ)) ≤
        √(v₁ : ℝ) * meanResidualLife (gaussianReal 0 1) ((t - μ₂) / √(v₁ : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ hσ₁.le
    exact antitone_meanResidualLife_gaussianReal_zero_one
      (div_le_div_of_nonneg_right (by linarith) hσ₁.le)
  have hstep2 :
      √(v₁ : ℝ) * meanResidualLife (gaussianReal 0 1) ((t - μ₂) / √(v₁ : ℝ)) ≤
        √(v₂ : ℝ) * meanResidualLife (gaussianReal 0 1) ((t - μ₂) / √(v₂ : ℝ)) :=
    monotoneOn_scale_mrl_gaussianReal_zero_one (t - μ₂) hσ₁ hσ₂ hσ_le
  exact hstep1.trans hstep2

end GaussianMrl

/-! ### Part 2: Counterexample 4.7 (Non-Additivity of `≤_mrl`) -/

section Counterexample4_7

private lemma hasDerivAt_mrlTailIntegral_gaussianReal_zero_one (x : ℝ) :
    HasDerivAt (mrlTailIntegral (gaussianReal 0 1)) (-survivalFun (gaussianReal 0 1) x) x :=
  (hasDerivAt_stdGaussianTailAux x).congr_of_eventuallyEq
    (Eventually.of_forall mrlTailIntegral_gaussianReal_zero_one)

private lemma mrlTailIntegral_gaussianReal_strict_lt (u : ℝ) :
    mrlTailIntegral (gaussianReal 0 1) u < mrlTailIntegral (gaussianReal 1 2) u := by
  have hstep1 :
      mrlTailIntegral (gaussianReal 0 1) u < mrlTailIntegral (gaussianReal 1 1) u := by
    have hanti : StrictAnti (mrlTailIntegral (gaussianReal 0 1)) := by
      refine strictAnti_of_deriv_neg fun x ↦ ?_
      rw [(hasDerivAt_mrlTailIntegral_gaussianReal_zero_one x).deriv]
      linarith [survivalFun_gaussianReal_pos 0 one_ne_zero x]
    rw [mrlTailIntegral_gaussianReal 1 one_ne_zero u, NNReal.coe_one, Real.sqrt_one, one_mul,
      div_one]
    exact hanti (by linarith)
  have hstep2 :
      mrlTailIntegral (gaussianReal 1 1) u < mrlTailIntegral (gaussianReal 1 2) u := by
    set a := u - 1
    set G : ℝ → ℝ := fun σ ↦ σ * mrlTailIntegral (gaussianReal 0 1) (a / σ)
    have hG_deriv : ∀ σ ∈ Ioi (0 : ℝ), HasDerivAt G (gaussianPDFReal 0 1 (a / σ)) σ := by
      intro σ hσ
      have hσ_ne : σ ≠ 0 := ne_of_gt hσ
      have hcomp : HasDerivAt (fun x : ℝ ↦ mrlTailIntegral (gaussianReal 0 1) (a / x))
          ((-survivalFun (gaussianReal 0 1) (a / σ)) * (-a / σ ^ 2)) σ :=
        (hasDerivAt_mrlTailIntegral_gaussianReal_zero_one (a / σ)).comp σ
          (hasDerivAt_const_div hσ_ne)
      have hmul := (hasDerivAt_id' σ).fun_mul hcomp
      have hval :
          1 * mrlTailIntegral (gaussianReal 0 1) (a / σ) +
            σ * ((-survivalFun (gaussianReal 0 1) (a / σ)) * (-a / σ ^ 2)) =
            gaussianPDFReal 0 1 (a / σ) := by
        rw [mrlTailIntegral_gaussianReal_zero_one (a / σ)]
        field_simp [hσ_ne]
        ring
      rw [hval] at hmul
      exact hmul
    have hG_mono : StrictMonoOn G (Ioi 0) :=
      strictMonoOn_of_deriv_pos (convex_Ioi 0)
        (fun σ hσ ↦ (hG_deriv σ hσ).continuousAt.continuousWithinAt)
        fun σ hσ ↦ by
          have hσ_pos : 0 < σ := interior_subset hσ
          rw [(hG_deriv σ hσ_pos).deriv]
          exact gaussianPDFReal_pos 0 1 (a / σ) one_ne_zero
    rw [mrlTailIntegral_gaussianReal 1 one_ne_zero u,
      mrlTailIntegral_gaussianReal 1 (by norm_num : (2 : ℝ≥0) ≠ 0) u]
    have h12 : √((1 : ℝ≥0) : ℝ) < √((2 : ℝ≥0) : ℝ) := by
      simp only [NNReal.coe_one, NNReal.coe_ofNat, Real.sqrt_one]
      exact (Real.lt_sqrt zero_le_one).mpr (by norm_num)
    have h2pos : 0 < √((2 : ℝ≥0) : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    exact hG_mono (by simp) h2pos h12
  exact hstep1.trans hstep2

private lemma mrlTailIntegral_conv_lt_at_zero :
    mrlTailIntegral (gaussianReal 0 1 ∗ logNormalMeasure (1 / 4) 1) 0 <
      mrlTailIntegral (gaussianReal 1 2 ∗ logNormalMeasure (1 / 4) 1) 0 := by
  set μZ := logNormalMeasure (1 / 4) 1
  have hZ_int : Integrable id μZ := integrable_id_logNormal_quarter
  have h0_int : Integrable id (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
  have h1_int : Integrable id (gaussianReal 1 2) := (memLp_id_gaussianReal 1).integrable le_rfl
  rw [mrlTailIntegral_conv h0_int hZ_int 0, mrlTailIntegral_conv h1_int hZ_int 0]
  have hint_shift : ∀ (m : ℝ) (v : ℝ≥0),
      Integrable (fun z : ℝ ↦ mrlTailIntegral (gaussianReal m v) (0 - z)) μZ := by
    intro m v
    have hmv_int : Integrable id (gaussianReal m v) := (memLp_id_gaussianReal 1).integrable le_rfl
    have hnn : ∀ z : ℝ, 0 ≤ mrlTailIntegral (gaussianReal m v) (0 - z) := fun z ↦ by
      rw [mrlTailIntegral_def]
      exact setIntegral_nonneg measurableSet_Ioi fun u _ ↦ survivalFun_nonneg _ u
    exact ((integrable_const _).add hZ_int.pos_part).mono'
      ((continuous_mrlTailIntegral hmv_int).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (hnn z)]
        have hb := mrlTailIntegral_le_zero_add_max hmv_int (0 - z)
        simpa using hb)
  have hf_int := hint_shift 0 1
  have hg_int := hint_shift 1 2
  have hdiff_pos :
      0 < ∫ z, (mrlTailIntegral (gaussianReal 1 2) (0 - z) -
        mrlTailIntegral (gaussianReal 0 1) (0 - z)) ∂μZ := by
    rw [integral_pos_iff_support_of_nonneg
      (fun z ↦ sub_nonneg.mpr (mrlTailIntegral_gaussianReal_strict_lt (0 - z)).le)
      (hg_int.sub hf_int)]
    have hsupp : Function.support
        (fun z ↦ mrlTailIntegral (gaussianReal 1 2) (0 - z) -
          mrlTailIntegral (gaussianReal 0 1) (0 - z)) = univ := by
      ext z
      simp only [Function.mem_support, mem_univ, iff_true]
      exact (sub_pos.mpr (mrlTailIntegral_gaussianReal_strict_lt (0 - z))).ne'
    rw [hsupp, measure_univ]
    exact zero_lt_one
  rw [integral_sub hg_int hf_int] at hdiff_pos
  linarith

private lemma survivalFun_logNormal_of_pos {x : ℝ} (hx : 0 < x) :
    survivalFun (logNormalMeasure (1 / 4) 1) x =
      survivalFun (gaussianReal 0 1) (Real.log x - 1 / 4) := by
  rw [survivalFun_def, cdf_logNormalMeasure_eq (1 / 4) one_ne_zero x,
    ite_eq_right (not_le.mpr hx), survivalFun_def, cdf_gaussianReal_zero_one]
  simp

private lemma survivalFun_logNormal_pos (x : ℝ) :
    0 < survivalFun (logNormalMeasure (1 / 4) 1) x := by
  rw [survivalFun_def]
  exact sub_pos.mpr (cdf_logNormalMeasure_lt_one (1 / 4) one_ne_zero x)

private lemma mills_lower_bound {a : ℝ} (ha : 1 ≤ a) :
    gaussianPDFReal 0 1 a / (9 * a) ≤ survivalFun (gaussianReal 0 1) a := by
  have ha_pos : 0 < a := by linarith
  have h1 := mul_gaussianPDFReal_add_le_measureReal_Ioi_gaussianReal
    (m := 0) (v := 1) (s := a) (t := a⁻¹) (by linarith)
  rw [← survivalFun_eq_measureReal_Ioi] at h1
  refine le_trans ?_ h1
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hexp_ratio : Real.exp (-a ^ 2 / 2) / 9 ≤ Real.exp (-(a + a⁻¹) ^ 2 / 2) := by
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 2 < 9 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]; nlinarith [Real.exp_pos 1]
    have hexp_ge : (9 : ℝ)⁻¹ ≤ Real.exp (-2) := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos 2) he2.le
    have hsq_le : (a + a⁻¹) ^ 2 / 2 ≤ a ^ 2 / 2 + 2 := by
      have hinv_le : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
      have hinv_sq : (a⁻¹) ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr ha_pos.le]
      have hmul : a * a⁻¹ = 1 := mul_inv_cancel₀ ha_pos.ne'
      nlinarith
    have hmono : Real.exp (-2) * Real.exp (-a ^ 2 / 2) ≤
        Real.exp (-(a + a⁻¹) ^ 2 / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-a ^ 2 / 2) / 9
        = 9⁻¹ * Real.exp (-a ^ 2 / 2) := by ring
      _ ≤ Real.exp (-2) * Real.exp (-a ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hexp_ge (Real.exp_nonneg _)
      _ ≤ Real.exp (-(a + a⁻¹) ^ 2 / 2) := hmono
  have hpos_c : 0 ≤ (√(2 * Real.pi))⁻¹ * a⁻¹ := by positivity
  calc (√(2 * Real.pi))⁻¹ * Real.exp (-a ^ 2 / 2) / (9 * a)
      = (√(2 * Real.pi))⁻¹ * a⁻¹ * (Real.exp (-a ^ 2 / 2) / 9) := by ring
    _ ≤ (√(2 * Real.pi))⁻¹ * a⁻¹ * Real.exp (-(a + a⁻¹) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hexp_ratio hpos_c
    _ = a⁻¹ * ((√(2 * Real.pi))⁻¹ * Real.exp (-(a + a⁻¹) ^ 2 / 2)) := by ring

private lemma tendsto_survivalFun_logNormal_shift_sqrt :
    Tendsto (fun t : ℝ ↦ survivalFun (logNormalMeasure (1 / 4) 1) (t + √t) /
      survivalFun (logNormalMeasure (1 / 4) 1) t) atTop (𝓝 1) := by
  set μZ := logNormalMeasure (1 / 4) 1
  have hlog_div : Tendsto (fun t : ℝ ↦ 9 * Real.log t / √t) atTop (𝓝 0) := by
    have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have h9 := h0.const_mul (9 : ℝ)
    rw [mul_zero] at h9
    refine h9.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.sqrt_eq_rpow]
    ring
  refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_ hlog_div)
  filter_upwards [eventually_ge_atTop (16 : ℝ)] with t ht
  have ht_pos : 0 < t := by linarith
  have hst_pos : 0 < √t := Real.sqrt_pos.mpr ht_pos
  have hS_pos : 0 < survivalFun μZ t := survivalFun_logNormal_pos t
  have hratio_le : survivalFun μZ (t + √t) / survivalFun μZ t ≤ 1 :=
    (div_le_one hS_pos).mpr (antitone_survivalFun μZ (by linarith))
  rw [Real.norm_of_nonpos (sub_nonpos.mpr hratio_le), neg_sub]
  have ha_ge : 1 ≤ Real.log t - 1 / 4 := by
    have he2 : Real.exp 2 < 16 := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith [Real.exp_pos 1]
    have hlog : 2 ≤ Real.log t := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log (Real.exp_pos 2) (le_trans he2.le ht)
    linarith
  set a := Real.log t - 1 / 4
  set b := Real.log (t + √t) - 1 / 4
  have hab : a ≤ b := by
    dsimp only [a, b]
    linarith [Real.log_le_log ht_pos (by linarith : t ≤ t + √t)]
  have hba_le : b - a ≤ (√t)⁻¹ := by
    have hsub : b - a = Real.log ((t + √t) / t) := by
      dsimp only [a, b]
      rw [Real.log_div (by linarith) ht_pos.ne']
      ring
    have hfrac : (t + √t) / t = 1 + (√t)⁻¹ := by
      have hsq : √t * √t = t := Real.mul_self_sqrt ht_pos.le
      field_simp [ht_pos.ne', hst_pos.ne']
      linarith
    rw [hsub, hfrac]
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (√t)⁻¹)]
  have hdiff : survivalFun μZ t - survivalFun μZ (t + √t) ≤ (b - a) * gaussianPDFReal 0 1 a := by
    rw [survivalFun_logNormal_of_pos ht_pos, survivalFun_logNormal_of_pos (by linarith)]
    have hftc : survivalFun (gaussianReal 0 1) a - survivalFun (gaussianReal 0 1) b =
        ∫ u in a..b, gaussianPDFReal 0 1 u := by
      have hd : ∀ x ∈ uIcc a b,
          HasDerivAt (fun u ↦ -survivalFun (gaussianReal 0 1) u) (gaussianPDFReal 0 1 x) x :=
        fun x _ ↦ by simpa using (hasDerivAt_survivalFun_gaussianReal 0 one_ne_zero x).fun_neg
      have hpdf_cont : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hpdf_cont.intervalIntegrable a b)]
      ring
    rw [hftc]
    have hmono : ∫ u in a..b, gaussianPDFReal 0 1 u ≤ ∫ _ in a..b, gaussianPDFReal 0 1 a := by
      have hpdf_cont : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
      refine intervalIntegral.integral_mono_on hab (hpdf_cont.intervalIntegrable a b)
        intervalIntegrable_const fun u hu ↦ ?_
      rw [gaussianPDFReal_def]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      simp only [NNReal.coe_one, mul_one, sub_zero]
      nlinarith [hu.1, ha_ge]
    simpa using hmono
  have hmills : gaussianPDFReal 0 1 a / (9 * a) ≤ survivalFun μZ t := by
    rw [survivalFun_logNormal_of_pos ht_pos]
    exact mills_lower_bound ha_ge
  have h1sub : 1 - survivalFun μZ (t + √t) / survivalFun μZ t =
      (survivalFun μZ t - survivalFun μZ (t + √t)) / survivalFun μZ t := by
    field_simp [hS_pos.ne']
  rw [h1sub]
  have hφ_pos : 0 < gaussianPDFReal 0 1 a := gaussianPDFReal_pos 0 1 a one_ne_zero
  have ha_pos : 0 < a := by linarith
  have hstep1 :
      (survivalFun μZ t - survivalFun μZ (t + √t)) / survivalFun μZ t ≤
        (b - a) * gaussianPDFReal 0 1 a / (gaussianPDFReal 0 1 a / (9 * a)) :=
    div_le_div₀ (mul_nonneg (sub_nonneg.mpr hab) hφ_pos.le) hdiff
      (div_pos hφ_pos (by positivity)) hmills
  have hsimp :
      (b - a) * gaussianPDFReal 0 1 a / (gaussianPDFReal 0 1 a / (9 * a)) =
        9 * a * (b - a) := by
    field_simp [hφ_pos.ne', ha_pos.ne']
  rw [hsimp] at hstep1
  have ha_lt_log : a ≤ Real.log t := by dsimp only [a]; linarith
  calc (survivalFun μZ t - survivalFun μZ (t + √t)) / survivalFun μZ t
      ≤ 9 * a * (b - a) := hstep1
    _ ≤ 9 * Real.log t * (√t)⁻¹ :=
        mul_le_mul (by linarith) hba_le (sub_nonneg.mpr hab) (by linarith)
    _ = 9 * Real.log t / √t := by rw [div_eq_mul_inv]

private noncomputable def fourthRoot (t : ℝ) : ℝ := √(√t)

private lemma fourthRoot_pos {t : ℝ} (ht : 0 < t) : 0 < fourthRoot t :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ht)

private lemma fourthRoot_sq (t : ℝ) : (fourthRoot t) ^ 2 = √t :=
  Real.sq_sqrt (Real.sqrt_nonneg t)

private lemma tendsto_fourthRoot_atTop : Tendsto fourthRoot atTop atTop :=
  Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop

private lemma mrlTailIntegral_logNormal_pos (t : ℝ) :
    0 < mrlTailIntegral (logNormalMeasure (1 / 4) 1) t :=
  (mrlTailIntegral_pos_iff_survivalFun_pos integrable_id_logNormal_quarter t).mpr
    (survivalFun_logNormal_pos t)

private lemma mrlTailIntegral_ge_len_mul_survivalFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {t δ : ℝ} (hδ : 0 ≤ δ) :
    δ * survivalFun μ (t + δ) ≤ mrlTailIntegral μ t := by
  have h1 : δ * survivalFun μ (t + δ) = ∫ _ in Ioc t (t + δ), survivalFun μ (t + δ) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
    ring
  rw [h1, mrlTailIntegral_def]
  have hmono_set :
      ∫ u in Ioc t (t + δ), survivalFun μ u ≤ ∫ u in Ioi t, survivalFun μ u :=
    setIntegral_mono_set (s := Ioc t (t + δ)) (integrableOn_survivalFun_Ioi hμ t)
      (ae_of_all _ fun u ↦ survivalFun_nonneg μ u)
      (Eventually.of_forall fun _ hx ↦ hx.1)
  refine le_trans ?_ hmono_set
  refine setIntegral_mono_on (integrableOn_const (by simp))
    (integrableOn_survivalFun_Ioc μ t (t + δ)) measurableSet_Ioc fun u hu ↦
    antitone_survivalFun μ hu.2

private lemma mrlTailIntegral_sub_le_len_mul_survivalFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {t δ : ℝ} (hδ : 0 ≤ δ) :
    mrlTailIntegral μ t - mrlTailIntegral μ (t + δ) ≤ δ * survivalFun μ t := by
  have hsplit : mrlTailIntegral μ t =
      (∫ u in Ioc t (t + δ), survivalFun μ u) + mrlTailIntegral μ (t + δ) := by
    rw [mrlTailIntegral_def, mrlTailIntegral_def,
      ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (integrableOn_survivalFun_Ioc μ t (t + δ)) (integrableOn_survivalFun_Ioi hμ (t + δ)),
      Ioc_union_Ioi_eq_Ioi (by linarith)]
  have hle : ∫ u in Ioc t (t + δ), survivalFun μ u ≤ ∫ _ in Ioc t (t + δ), survivalFun μ t :=
    setIntegral_mono_on (integrableOn_survivalFun_Ioc μ t (t + δ))
      (integrableOn_const (by simp)) measurableSet_Ioc fun u hu ↦
      antitone_survivalFun μ hu.1.le
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith),
    add_sub_cancel_left] at hle
  linarith

private lemma tendsto_mrlTailIntegral_logNormal_shift_add :
    Tendsto (fun t : ℝ ↦
      mrlTailIntegral (logNormalMeasure (1 / 4) 1) (t + fourthRoot t) /
        mrlTailIntegral (logNormalMeasure (1 / 4) 1) t) atTop (𝓝 1) := by
  set μZ := logNormalMeasure (1 / 4) 1
  have hZ_int : Integrable id μZ := integrable_id_logNormal_quarter
  have hbound_lim :
      Tendsto (fun t : ℝ ↦ (fourthRoot t)⁻¹ * (survivalFun μZ t / survivalFun μZ (t + √t)))
        atTop (𝓝 0) := by
    have hinv_q : Tendsto (fun t : ℝ ↦ (fourthRoot t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_fourthRoot_atTop
    have hS_inv : Tendsto (fun t : ℝ ↦ survivalFun μZ t / survivalFun μZ (t + √t))
        atTop (𝓝 1) := by
      have h := tendsto_survivalFun_logNormal_shift_sqrt.inv₀ one_ne_zero
      simpa only [inv_div, inv_one] using h
    simpa only [zero_mul] using hinv_q.mul hS_inv
  refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_ hbound_lim)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht_pos : 0 < t := by linarith
  have hq_pos : 0 < fourthRoot t := fourthRoot_pos ht_pos
  have hI_pos : 0 < mrlTailIntegral μZ t := mrlTailIntegral_logNormal_pos t
  have hratio_le : mrlTailIntegral μZ (t + fourthRoot t) / mrlTailIntegral μZ t ≤ 1 :=
    (div_le_one hI_pos).mpr (antitone_mrlTailIntegral hZ_int (by linarith))
  rw [Real.norm_of_nonpos (sub_nonpos.mpr hratio_le), neg_sub]
  have h1sub : 1 - mrlTailIntegral μZ (t + fourthRoot t) / mrlTailIntegral μZ t =
      (mrlTailIntegral μZ t - mrlTailIntegral μZ (t + fourthRoot t)) / mrlTailIntegral μZ t := by
    field_simp [hI_pos.ne']
  rw [h1sub]
  have hnum := mrlTailIntegral_sub_le_len_mul_survivalFun hZ_int (t := t) hq_pos.le
  have hden := mrlTailIntegral_ge_len_mul_survivalFun hZ_int (t := t) (Real.sqrt_nonneg t)
  have hden_pos : 0 < √t * survivalFun μZ (t + √t) :=
    mul_pos (Real.sqrt_pos.mpr ht_pos) (survivalFun_logNormal_pos _)
  have hstep := div_le_div₀ (mul_nonneg hq_pos.le (survivalFun_nonneg μZ t)) hnum hden_pos hden
  refine hstep.trans_eq ?_
  have hsq : √t = fourthRoot t * fourthRoot t := by
    rw [← sq, fourthRoot_sq t]
  rw [hsq]
  field_simp [hq_pos.ne', (survivalFun_logNormal_pos (t + √t)).ne']

private lemma tendsto_mrlTailIntegral_logNormal_shift_sub :
    Tendsto (fun t : ℝ ↦
      mrlTailIntegral (logNormalMeasure (1 / 4) 1) (t - fourthRoot t) /
        mrlTailIntegral (logNormalMeasure (1 / 4) 1) t) atTop (𝓝 1) := by
  set μZ := logNormalMeasure (1 / 4) 1
  have hZ_int : Integrable id μZ := integrable_id_logNormal_quarter
  have hs_tendsto : Tendsto (fun t : ℝ ↦ t - fourthRoot t) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const zero_lt_two)
    filter_upwards [eventually_ge_atTop (16 : ℝ)] with t ht
    have hq_le : fourthRoot t ≤ t / 2 := by
      have hst : √t ≤ t / 2 := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      have hqq : fourthRoot t ≤ √t := by
        rw [fourthRoot, Real.sqrt_le_left (Real.sqrt_nonneg t)]
        have h1 : 1 ≤ √t := Real.one_le_sqrt.mpr (by linarith)
        nlinarith
      linarith
    dsimp only [id_eq]
    linarith
  have hbound_lim :
      Tendsto (fun t : ℝ ↦
        2 * (fourthRoot (t - fourthRoot t))⁻¹ *
          (survivalFun μZ (t - fourthRoot t) /
            survivalFun μZ (t - fourthRoot t + √(t - fourthRoot t)))) atTop (𝓝 0) := by
    have hinv_q : Tendsto (fun t : ℝ ↦ (fourthRoot (t - fourthRoot t))⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_fourthRoot_atTop).comp hs_tendsto
    have hS_inv : Tendsto (fun t : ℝ ↦
        survivalFun μZ (t - fourthRoot t) /
          survivalFun μZ (t - fourthRoot t + √(t - fourthRoot t))) atTop (𝓝 1) := by
      have h := (tendsto_survivalFun_logNormal_shift_sqrt.inv₀ one_ne_zero).comp hs_tendsto
      simpa only [Function.comp_def, inv_div, inv_one] using h
    simpa only [mul_zero, zero_mul] using (hinv_q.const_mul 2).mul hS_inv
  have hinv_lim : Tendsto (fun t : ℝ ↦
      mrlTailIntegral μZ t / mrlTailIntegral μZ (t - fourthRoot t)) atTop (𝓝 1) := by
    refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' ?_ hbound_lim)
    filter_upwards [eventually_ge_atTop (16 : ℝ)] with t ht
    set s := t - fourthRoot t
    have ht_pos : 0 < t := by linarith
    have hq_pos : 0 < fourthRoot t := fourthRoot_pos ht_pos
    have hs_ge_half : t / 2 ≤ s := by
      have hst : √t ≤ t / 2 := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      have hqq : fourthRoot t ≤ √t := by
        rw [fourthRoot, Real.sqrt_le_left (Real.sqrt_nonneg t)]
        have h1 : 1 ≤ √t := Real.one_le_sqrt.mpr (by linarith)
        nlinarith
      dsimp only [s]; linarith
    have hs_pos : 0 < s := by linarith
    have hqs_pos : 0 < fourthRoot s := fourthRoot_pos hs_pos
    have hqt_le : fourthRoot t ≤ 2 * fourthRoot s := by
      have hsq1 : √t ≤ √(2 * s) := Real.sqrt_le_sqrt (by linarith)
      have hsq2 : √(2 * s) ≤ 4 * √s := by
        rw [Real.sqrt_mul zero_le_two]
        have : √2 ≤ 4 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
        nlinarith [Real.sqrt_nonneg s]
      calc fourthRoot t = √(√t) := rfl
        _ ≤ √(4 * √s) := Real.sqrt_le_sqrt (hsq1.trans hsq2)
        _ = 2 * fourthRoot s := by
            rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
            rfl
    have hIs_pos : 0 < mrlTailIntegral μZ s := mrlTailIntegral_logNormal_pos s
    have hratio_le : mrlTailIntegral μZ t / mrlTailIntegral μZ s ≤ 1 :=
      (div_le_one hIs_pos).mpr (antitone_mrlTailIntegral hZ_int (by dsimp only [s]; linarith))
    rw [Real.norm_of_nonpos (sub_nonpos.mpr hratio_le), neg_sub]
    have h1sub : 1 - mrlTailIntegral μZ t / mrlTailIntegral μZ s =
        (mrlTailIntegral μZ s - mrlTailIntegral μZ (s + fourthRoot t)) / mrlTailIntegral μZ s := by
      have hst_eq : s + fourthRoot t = t := by dsimp only [s]; ring
      rw [hst_eq]
      field_simp [hIs_pos.ne']
    rw [h1sub]
    have hnum : mrlTailIntegral μZ s - mrlTailIntegral μZ (s + fourthRoot t) ≤
        2 * fourthRoot s * survivalFun μZ s := by
      refine (mrlTailIntegral_sub_le_len_mul_survivalFun hZ_int (t := s) hq_pos.le).trans ?_
      exact mul_le_mul_of_nonneg_right hqt_le (survivalFun_nonneg μZ s)
    have hden := mrlTailIntegral_ge_len_mul_survivalFun hZ_int (t := s) (Real.sqrt_nonneg s)
    have hden_pos : 0 < √s * survivalFun μZ (s + √s) :=
      mul_pos (Real.sqrt_pos.mpr hs_pos) (survivalFun_logNormal_pos _)
    have hnum_nn : 0 ≤ 2 * fourthRoot s * survivalFun μZ s :=
      mul_nonneg (mul_nonneg zero_le_two hqs_pos.le) (survivalFun_nonneg μZ s)
    have hstep := div_le_div₀ hnum_nn hnum hden_pos hden
    refine hstep.trans_eq ?_
    have hsq : √s = fourthRoot s * fourthRoot s := by
      rw [← sq, fourthRoot_sq s]
    rw [hsq]
    field_simp [hqs_pos.ne', (survivalFun_logNormal_pos (s + √s)).ne']
  have h := hinv_lim.inv₀ one_ne_zero
  simpa only [inv_div, inv_one] using h

private lemma tendsto_exp_neg_fourthRoot_div_mrlTailIntegral_logNormal :
    Tendsto (fun t : ℝ ↦ Real.exp (-fourthRoot t) / mrlTailIntegral (logNormalMeasure (1 / 4) 1) t)
      atTop (𝓝 0) := by
  set μZ := logNormalMeasure (1 / 4) 1
  have hZ_int : Integrable id μZ := integrable_id_logNormal_quarter
  have hL_o : Tendsto (fun t : ℝ ↦ Real.log (2 * t) / (2 * t) ^ ((1 : ℝ) / 8)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero.comp
      (tendsto_id.const_mul_atTop zero_lt_two)
  have hL_div_q : Tendsto (fun t : ℝ ↦ Real.log (2 * t) / fourthRoot t) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero.comp
      (tendsto_id.const_mul_atTop zero_lt_two)
    have h2 := h1.const_mul ((2 : ℝ) ^ ((1 : ℝ) / 4))
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hq_rpow : fourthRoot t = t ^ ((1 : ℝ) / 4) := by
      rw [fourthRoot, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
      norm_num
    dsimp only [Function.comp_apply, id_eq]
    rw [hq_rpow, Real.mul_rpow zero_le_two ht.le]
    have h2ne : (2 : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
    field_simp [h2ne]
  have hLsq_div_q : Tendsto (fun t : ℝ ↦ (Real.log (2 * t)) ^ 2 / fourthRoot t) atTop (𝓝 0) := by
    have hsq := (hL_o.mul hL_o).const_mul ((2 : ℝ) ^ ((1 : ℝ) / 4))
    rw [mul_zero, mul_zero] at hsq
    refine hsq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hq_rpow : fourthRoot t = t ^ ((1 : ℝ) / 4) := by
      rw [fourthRoot, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
      norm_num
    have hrpow_sq : (2 * t) ^ ((1 : ℝ) / 8) * (2 * t) ^ ((1 : ℝ) / 8) =
        (2 : ℝ) ^ ((1 : ℝ) / 4) * t ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add (by linarith), show (1 : ℝ) / 8 + 1 / 8 = 1 / 4 by norm_num,
        Real.mul_rpow zero_le_two ht.le]
    rw [hq_rpow]
    have h2ne : (2 : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
    have hmul : (Real.log (2 * t) / (2 * t) ^ ((1 : ℝ) / 8)) *
        (Real.log (2 * t) / (2 * t) ^ ((1 : ℝ) / 8)) =
        (Real.log (2 * t)) ^ 2 / ((2 : ℝ) ^ ((1 : ℝ) / 4) * t ^ ((1 : ℝ) / 4)) := by
      rw [div_mul_div_comm, ← sq, hrpow_sq]
    rw [hmul]
    field_simp [h2ne]
  have hdom_lim :
      Tendsto (fun t : ℝ ↦ (9 * √(2 * Real.pi)) * Real.exp (-(fourthRoot t / 4))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -(fourthRoot t / 4)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_fourthRoot_atTop.atTop_div_const (by norm_num))
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (9 * √(2 * Real.pi))
  refine squeeze_zero' ?_ ?_ hdom_lim
  · exact Eventually.of_forall fun t ↦
      div_nonneg (Real.exp_nonneg _) (mrlTailIntegral_logNormal_pos t).le
  · filter_upwards [eventually_ge_atTop (4 : ℝ),
      hL_div_q.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      hLsq_div_q.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht hL1 hL2
    have ht_pos : 0 < t := by linarith
    have hq_pos : 0 < fourthRoot t := fourthRoot_pos ht_pos
    set L := Real.log (2 * t)
    have hL_ge : 1 ≤ L := by
      have he : Real.exp 1 < 8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hI_ge : survivalFun (gaussianReal 0 1) L ≤ mrlTailIntegral μZ t := by
      have h1 := mrlTailIntegral_ge_len_mul_survivalFun hZ_int (t := t) zero_le_one
      rw [one_mul] at h1
      have h2 : survivalFun μZ (2 * t) ≤ survivalFun μZ (t + 1) :=
        antitone_survivalFun μZ (by linarith)
      rw [survivalFun_logNormal_of_pos (by linarith)] at h2
      have h3 : survivalFun (gaussianReal 0 1) L ≤
          survivalFun (gaussianReal 0 1) (L - 1 / 4) :=
        antitone_survivalFun (gaussianReal 0 1) (by linarith)
      exact (h3.trans h2).trans h1
    have hmills : gaussianPDFReal 0 1 L / (9 * L) ≤ mrlTailIntegral μZ t :=
      (mills_lower_bound hL_ge).trans hI_ge
    have hmills_pos : 0 < gaussianPDFReal 0 1 L / (9 * L) :=
      div_pos (gaussianPDFReal_pos 0 1 L one_ne_zero) (by linarith)
    have hstep1 : Real.exp (-fourthRoot t) / mrlTailIntegral μZ t ≤
        Real.exp (-fourthRoot t) / (gaussianPDFReal 0 1 L / (9 * L)) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) hmills_pos hmills
    have hsimp : Real.exp (-fourthRoot t) / (gaussianPDFReal 0 1 L / (9 * L)) =
        (9 * √(2 * Real.pi)) * (L * Real.exp (L ^ 2 / 2 - fourthRoot t)) := by
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      rw [Real.exp_sub, neg_div, Real.exp_neg, Real.exp_neg]
      have hpi : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hexp1 : Real.exp (L ^ 2 / 2) ≠ 0 := Real.exp_ne_zero _
      have hexp2 : Real.exp (fourthRoot t) ≠ 0 := Real.exp_ne_zero _
      field_simp [hpi, hexp1, hexp2]
    rw [hsimp] at hstep1
    refine hstep1.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hL_le_q4 : L ≤ fourthRoot t / 4 := by
      have : L / fourthRoot t < 1 / 4 := hL1
      rw [div_lt_iff₀ hq_pos] at this
      linarith
    have hLsq_le_q : L ^ 2 ≤ fourthRoot t := by
      have : L ^ 2 / fourthRoot t < 1 := hL2
      rw [div_lt_iff₀ hq_pos] at this
      linarith
    have hL_le_exp : L ≤ Real.exp (fourthRoot t / 4) :=
      le_trans hL_le_q4 (by linarith [Real.add_one_le_exp (fourthRoot t / 4)])
    calc L * Real.exp (L ^ 2 / 2 - fourthRoot t)
        ≤ Real.exp (fourthRoot t / 4) * Real.exp (L ^ 2 / 2 - fourthRoot t) :=
          mul_le_mul_of_nonneg_right hL_le_exp (Real.exp_nonneg _)
      _ = Real.exp (fourthRoot t / 4 + (L ^ 2 / 2 - fourthRoot t)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(fourthRoot t / 4)) := Real.exp_le_exp.mpr (by linarith)

private lemma tendsto_mrlTailIntegral_conv_gaussian_logNormal_div
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (fun t : ℝ ↦
      mrlTailIntegral (gaussianReal m v ∗ logNormalMeasure (1 / 4) 1) t /
        mrlTailIntegral (logNormalMeasure (1 / 4) 1) t) atTop (𝓝 1) := by
  set μZ := logNormalMeasure (1 / 4) 1
  set νW := gaussianReal m v
  set C₀ : ℝ := mrlTailIntegral μZ 0
  have hZ_int : Integrable id μZ := integrable_id_logNormal_quarter
  have hW_int : Integrable id νW := (memLp_id_gaussianReal 1).integrable le_rfl
  have hconv_eq : ∀ t : ℝ,
      mrlTailIntegral (νW ∗ μZ) t = ∫ w, mrlTailIntegral μZ (t - w) ∂νW := by
    intro t
    rw [Measure.conv_comm]
    exact mrlTailIntegral_conv hZ_int hW_int t
  have hIz_int : ∀ t : ℝ, Integrable (fun w : ℝ ↦ mrlTailIntegral μZ (t - w)) νW := by
    intro t
    have hnn : ∀ w : ℝ, 0 ≤ mrlTailIntegral μZ (t - w) := fun w ↦ by
      rw [mrlTailIntegral_def]
      exact setIntegral_nonneg measurableSet_Ioi fun u _ ↦ survivalFun_nonneg μZ u
    have hdom : Integrable (fun w : ℝ ↦ C₀ + (|t| + |w|)) νW :=
      (integrable_const _).add ((integrable_const _).add hW_int.norm)
    refine hdom.mono'
      ((continuous_mrlTailIntegral hZ_int).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (hnn w)]
    have h1 := mrlTailIntegral_le_zero_add_max hZ_int (t - w)
    have h2 : max (-(t - w)) 0 ≤ |t| + |w| := by
      refine max_le ?_ (by positivity)
      linarith [neg_le_abs t, le_abs_self w]
    linarith
  have htail_dom_int : Integrable (fun w : ℝ ↦ Real.exp w * (C₀ + |w|)) νW := by
    have hexp1 : Integrable (fun w : ℝ ↦ Real.exp (1 * w)) νW :=
      integrable_exp_mul_gaussianReal 1
    have hexp2 : Integrable (fun w : ℝ ↦ Real.exp (2 * w)) νW :=
      integrable_exp_mul_gaussianReal 2
    have hdom : Integrable (fun w : ℝ ↦ C₀ * Real.exp (1 * w) + (Real.exp (2 * w) + 1)) νW :=
      (hexp1.const_mul C₀).add (hexp2.add (integrable_const 1))
    have hC0_nn : 0 ≤ C₀ := (mrlTailIntegral_logNormal_pos 0).le
    refine hdom.mono'
      (by fun_prop : Continuous fun w : ℝ ↦ Real.exp w * (C₀ + |w|)).aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg w) (by positivity))]
    have habs_le : |w| ≤ Real.exp w + Real.exp (-w) := by
      rcases le_or_gt 0 w with hw | hw
      · rw [abs_of_nonneg hw]
        linarith [Real.add_one_le_exp w, Real.exp_nonneg (-w)]
      · rw [abs_of_neg hw]
        linarith [Real.add_one_le_exp (-w), Real.exp_nonneg w]
    have hprod_le : Real.exp w * |w| ≤ Real.exp (2 * w) + 1 := by
      calc Real.exp w * |w|
          ≤ Real.exp w * (Real.exp w + Real.exp (-w)) :=
            mul_le_mul_of_nonneg_left habs_le (Real.exp_nonneg w)
        _ = Real.exp (2 * w) + 1 := by
            rw [mul_add, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, two_mul]
    rw [one_mul, mul_add]
    linarith
  set K : ℝ := ∫ w, Real.exp w * (C₀ + |w|) ∂νW
  have hlow_lim : Tendsto (fun t : ℝ ↦
      (mrlTailIntegral μZ (t + fourthRoot t) / mrlTailIntegral μZ t) *
        νW.real (Icc (-fourthRoot t) (fourthRoot t))) atTop (𝓝 1) := by
    have hprob_lim : Tendsto (fun t : ℝ ↦ νW.real (Icc (-fourthRoot t) (fourthRoot t)))
        atTop (𝓝 1) := by
      have hcdf_eq : ∀ t : ℝ, 0 ≤ t →
          νW.real (Icc (-fourthRoot t) (fourthRoot t)) =
            cdf (gaussianReal 0 1) ((fourthRoot t - m) / √(v : ℝ)) -
              cdf (gaussianReal 0 1) ((-fourthRoot t - m) / √(v : ℝ)) := by
        intro t _
        have hq_nn : 0 ≤ fourthRoot t := Real.sqrt_nonneg _
        exact measureReal_gaussianReal_eq_cdf_zero_one m hv (by linarith)
          Ioo_subset_Icc_self Subset.rfl
      have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
      have hhi : Tendsto (fun t : ℝ ↦ cdf (gaussianReal 0 1) ((fourthRoot t - m) / √(v : ℝ)))
          atTop (𝓝 1) :=
        (tendsto_cdf_atTop (gaussianReal 0 1)).comp
          ((tendsto_atTop_add_const_right atTop (-m) tendsto_fourthRoot_atTop).atTop_div_const hσ)
      have hlo : Tendsto (fun t : ℝ ↦ cdf (gaussianReal 0 1) ((-fourthRoot t - m) / √(v : ℝ)))
          atTop (𝓝 0) :=
        (tendsto_cdf_atBot (gaussianReal 0 1)).comp
          ((tendsto_atBot_add_const_right atTop (-m)
            (tendsto_neg_atTop_atBot.comp tendsto_fourthRoot_atTop)).atBot_div_const hσ)
      have hsub := hhi.sub hlo
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hcdf_eq t ht).symm
    simpa only [mul_one] using tendsto_mrlTailIntegral_logNormal_shift_add.mul hprob_lim
  have hup_lim : Tendsto (fun t : ℝ ↦
      mrlTailIntegral μZ (t - fourthRoot t) / mrlTailIntegral μZ t +
        K * (Real.exp (-fourthRoot t) / mrlTailIntegral μZ t)) atTop (𝓝 1) := by
    have h2 := tendsto_exp_neg_fourthRoot_div_mrlTailIntegral_logNormal.const_mul K
    rw [mul_zero] at h2
    simpa only [add_zero] using tendsto_mrlTailIntegral_logNormal_shift_sub.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
    rw [hconv_eq t]
    have hI_pos : 0 < mrlTailIntegral μZ t := mrlTailIntegral_logNormal_pos t
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hI_pos.le
    have hset_le : mrlTailIntegral μZ (t + fourthRoot t) *
        νW.real (Icc (-fourthRoot t) (fourthRoot t)) ≤
        ∫ w in Icc (-fourthRoot t) (fourthRoot t), mrlTailIntegral μZ (t - w) ∂νW := by
      have hc : mrlTailIntegral μZ (t + fourthRoot t) *
          νW.real (Icc (-fourthRoot t) (fourthRoot t)) =
          ∫ _ in Icc (-fourthRoot t) (fourthRoot t), mrlTailIntegral μZ (t + fourthRoot t) ∂νW := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [hc]
      refine setIntegral_mono_on (integrableOn_const (by simp)) (hIz_int t).integrableOn
        measurableSet_Icc fun w hw ↦ antitone_mrlTailIntegral hZ_int (by linarith [hw.1])
    refine hset_le.trans ?_
    exact setIntegral_le_integral (hIz_int t)
      (ae_of_all _ fun w ↦ (mrlTailIntegral_logNormal_pos _).le)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hconv_eq t]
    have hI_pos : 0 < mrlTailIntegral μZ t := mrlTailIntegral_logNormal_pos t
    have hsplit : ∫ w, mrlTailIntegral μZ (t - w) ∂νW =
        (∫ w in Iic (fourthRoot t), mrlTailIntegral μZ (t - w) ∂νW) +
          (∫ w in Ioi (fourthRoot t), mrlTailIntegral μZ (t - w) ∂νW) := by
      rw [← setIntegral_union (disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr hx1 hx2)
        measurableSet_Ioi (hIz_int t).integrableOn (hIz_int t).integrableOn,
        Iic_union_Ioi, setIntegral_univ]
    have hpart1 : ∫ w in Iic (fourthRoot t), mrlTailIntegral μZ (t - w) ∂νW ≤
        mrlTailIntegral μZ (t - fourthRoot t) := by
      have h1 : ∫ w in Iic (fourthRoot t), mrlTailIntegral μZ (t - w) ∂νW ≤
          ∫ _ in Iic (fourthRoot t), mrlTailIntegral μZ (t - fourthRoot t) ∂νW :=
        setIntegral_mono_on (hIz_int t).integrableOn (integrableOn_const (by simp))
          measurableSet_Iic fun w hw ↦ antitone_mrlTailIntegral hZ_int (by linarith [mem_Iic.mp hw])
      rw [setIntegral_const, smul_eq_mul] at h1
      have hprob_le : νW.real (Iic (fourthRoot t)) ≤ 1 := by
        calc νW.real (Iic (fourthRoot t)) ≤ νW.real univ := measureReal_mono (subset_univ _)
          _ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]
      nlinarith [mrlTailIntegral_logNormal_pos (t - fourthRoot t)]
    have hpart2 : ∫ w in Ioi (fourthRoot t), mrlTailIntegral μZ (t - w) ∂νW ≤
        K * Real.exp (-fourthRoot t) := by
      have h1 : ∫ w in Ioi (fourthRoot t), mrlTailIntegral μZ (t - w) ∂νW ≤
          ∫ w in Ioi (fourthRoot t),
            Real.exp (-fourthRoot t) * (Real.exp w * (C₀ + |w|)) ∂νW := by
        refine setIntegral_mono_on (hIz_int t).integrableOn
          (htail_dom_int.const_mul _).integrableOn measurableSet_Ioi fun w hw ↦ ?_
        have hgt : fourthRoot t < w := hw
        have hw_pos : 0 < w := lt_of_le_of_lt (Real.sqrt_nonneg _) hgt
        have hbound := mrlTailIntegral_le_zero_add_max hZ_int (t - w)
        have hmax : max (-(t - w)) 0 ≤ |w| := by
          rw [abs_of_pos hw_pos]
          exact max_le (by linarith) hw_pos.le
        have hC0_nn : 0 ≤ C₀ := (mrlTailIntegral_logNormal_pos 0).le
        have hexp_ge : 1 ≤ Real.exp (-fourthRoot t) * Real.exp w := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith)
        calc mrlTailIntegral μZ (t - w)
            ≤ C₀ + |w| := by linarith
          _ = 1 * (C₀ + |w|) := (one_mul _).symm
          _ ≤ (Real.exp (-fourthRoot t) * Real.exp w) * (C₀ + |w|) :=
              mul_le_mul_of_nonneg_right hexp_ge (by positivity)
          _ = Real.exp (-fourthRoot t) * (Real.exp w * (C₀ + |w|)) := by ring
      rw [integral_const_mul] at h1
      have h2 : ∫ w in Ioi (fourthRoot t), Real.exp w * (C₀ + |w|) ∂νW ≤ K :=
        setIntegral_le_integral htail_dom_int
          (ae_of_all _ fun w ↦ mul_nonneg (Real.exp_nonneg w)
            (add_nonneg (mrlTailIntegral_logNormal_pos 0).le (abs_nonneg w)))
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg (-fourthRoot t))
      linarith
    rw [hsplit, add_div, ← mul_div_assoc]
    exact add_le_add (div_le_div_of_nonneg_right hpart1 hI_pos.le)
      (div_le_div_of_nonneg_right hpart2 hI_pos.le)

/-- **Counterexample 4.7 (measure form)**: `N(0, 1) ≤_mrl N(1, 2)`, yet convolving both with
`LogNormal(1/4, 1)` destroys the mean residual life order. -/
theorem not_mrlOrder_conv_gaussian_logNormal :
    ¬ MrlOrder (gaussianReal 0 1 ∗ logNormalMeasure (1 / 4) 1)
        (gaussianReal 1 2 ∗ logNormalMeasure (1 / 4) 1) := by
  set μZ := logNormalMeasure (1 / 4) 1
  set μX := gaussianReal 0 1 ∗ μZ
  set μY := gaussianReal 1 2 ∗ μZ
  have hZ_int : Integrable id μZ := integrable_id_logNormal_quarter
  have hX_int : Integrable id μX :=
    integrable_id_conv ((memLp_id_gaussianReal 1).integrable le_rfl) hZ_int
  have hY_int : Integrable id μY :=
    integrable_id_conv ((memLp_id_gaussianReal 1).integrable le_rfl) hZ_int
  have hY_Spos : ∀ t : ℝ, 0 < survivalFun μY t := by
    intro t
    rw [survivalFun_conv]
    have hf_int : Integrable (fun z : ℝ ↦ survivalFun (gaussianReal 1 2) (t - z)) μZ := by
      refine Integrable.of_bound
        ((antitone_survivalFun _).measurable.comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable
        1 (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (survivalFun_nonneg _ _)]
      exact survivalFun_le_one _ _
    rw [integral_pos_iff_support_of_nonneg (fun z ↦ survivalFun_nonneg _ _) hf_int]
    have hsupp : Function.support (fun z : ℝ ↦ survivalFun (gaussianReal 1 2) (t - z)) = univ := by
      ext z
      simp only [Function.mem_support, mem_univ, iff_true]
      exact (survivalFun_gaussianReal_pos 1 (by norm_num) (t - z)).ne'
    rw [hsupp, measure_univ]
    exact zero_lt_one
  intro hmrl
  have hanti : Antitone (mrlTailRatio μX μY) :=
    (mrlOrder_iff_antitone_mrlTailRatio hX_int hY_int hY_Spos).mp hmrl
  have hlim : Tendsto (mrlTailRatio μX μY) atTop (𝓝 1) := by
    have hdiv := (tendsto_mrlTailIntegral_conv_gaussian_logNormal_div 0 one_ne_zero).div
      (tendsto_mrlTailIntegral_conv_gaussian_logNormal_div 1 (by norm_num : (2 : ℝ≥0) ≠ 0))
      one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr fun t ↦ ?_
    dsimp only [Pi.div_apply, μX, μY]
    rw [mrlTailRatio_def, div_div_div_cancel_right₀ (mrlTailIntegral_logNormal_pos t).ne']
  have hr0_lt : mrlTailRatio μX μY 0 < 1 := by
    rw [mrlTailRatio_def]
    have hIY0 : 0 < mrlTailIntegral μY 0 :=
      (mrlTailIntegral_pos_iff_survivalFun_pos hY_int 0).mpr (hY_Spos 0)
    exact (div_lt_one hIY0).mpr mrlTailIntegral_conv_lt_at_zero
  have hlim_le : (1 : ℝ) ≤ mrlTailRatio μX μY 0 :=
    le_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hanti ht)
  linarith

/-- **Counterexample 4.7 (random-variable form)** (`ManuscriptFile.tex:254-257`):
there exist integrable random variables `X ~ N(0, 1)`, `Y ~ N(1, 2)`, and `Z ~ LogNormal(1/4, 1)`
such that `X` and `Z` are independent, `Y` and `Z` are independent, `X ≤_mrl Y`, yet
`¬ (X + Z ≤_mrl Y + Z)`. -/
theorem not_mrlOrder_add_of_indepFun :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y Z : Ω → ℝ),
      Measurable X ∧ Measurable Y ∧ Measurable Z ∧
      Integrable X P ∧ Integrable Y P ∧ Integrable Z P ∧
      P.map X = gaussianReal 0 1 ∧
      P.map Y = gaussianReal 1 2 ∧
      P.map Z = logNormalMeasure (1 / 4) 1 ∧
      IndepFun X Z P ∧ IndepFun Y Z P ∧
      MrlOrder (P.map X) (P.map Y) ∧
      ¬ MrlOrder (P.map (X + Z)) (P.map (Y + Z)) := by
  let μ₁ := gaussianReal 0 1
  let μ₂ := gaussianReal 1 2
  let η := logNormalMeasure (1 / 4) 1
  let P : Measure ((ℝ × ℝ) × ℝ) := (μ₁.prod μ₂).prod η
  let X : (ℝ × ℝ) × ℝ → ℝ := Prod.fst ∘ Prod.fst
  let Y : (ℝ × ℝ) × ℝ → ℝ := Prod.snd ∘ Prod.fst
  let Z : (ℝ × ℝ) × ℝ → ℝ := Prod.snd
  have hXm : Measurable X := measurable_fst.comp measurable_fst
  have hYm : Measurable Y := measurable_snd.comp measurable_fst
  have hZm : Measurable Z := measurable_snd
  have hX_law : P.map X = μ₁ := by
    simp [P, X, ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod]
  have hY_law : P.map Y = μ₂ := by
    simp [P, Y, ← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod,
      Measure.map_snd_prod]
  have hZ_law : P.map Z = η := by
    simp [P, Z, Measure.map_snd_prod]
  have hIndepXZ : IndepFun X Z P := indepFun_prod measurable_fst measurable_id
  have hIndepYZ : IndepFun Y Z P := indepFun_prod measurable_snd measurable_id
  refine ⟨(ℝ × ℝ) × ℝ, inferInstance, P, inferInstance, X, Y, Z,
    hXm, hYm, hZm, ?_, ?_, ?_, hX_law, hY_law, hZ_law, hIndepXZ, hIndepYZ, ?_, ?_⟩
  · exact (integrable_map_measure aestronglyMeasurable_id hXm.aemeasurable).mp
      (hX_law ▸ (memLp_id_gaussianReal 1).integrable le_rfl)
  · exact (integrable_map_measure aestronglyMeasurable_id hYm.aemeasurable).mp
      (hY_law ▸ (memLp_id_gaussianReal 1).integrable le_rfl)
  · exact (integrable_map_measure aestronglyMeasurable_id hZm.aemeasurable).mp
      (hZ_law ▸ integrable_id_logNormal_quarter)
  · rw [hX_law, hY_law]
    exact mrlOrder_gaussianReal one_ne_zero (by norm_num) (by norm_num) (by norm_num)
  · have hXZ : P.map (X + Z) = μ₁ ∗ η := by
      have hprod : P.map (fun ω ↦ (X ω, Z ω)) = μ₁.prod η := by
        rw [← hX_law, ← hZ_law]
        exact (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hZm.aemeasurable).mp hIndepXZ
      rw [Measure.conv, ← hprod, Measure.map_map measurable_add (hXm.prodMk hZm)]
      rfl
    have hYZ : P.map (Y + Z) = μ₂ ∗ η := by
      have hprod : P.map (fun ω ↦ (Y ω, Z ω)) = μ₂.prod η := by
        rw [← hY_law, ← hZ_law]
        exact (indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable hZm.aemeasurable).mp hIndepYZ
      rw [Measure.conv, ← hprod, Measure.map_map measurable_add (hYm.prodMk hZm)]
      rfl
    rw [hXZ, hYZ]
    exact not_mrlOrder_conv_gaussian_logNormal

end Counterexample4_7

end Papers.arxiv_1904_02264
