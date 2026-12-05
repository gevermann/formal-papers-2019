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
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_1904_02264.Characterizations
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Counterexample 4.8: Non-Multiplicativity of Mean Residual Life Order

Formalizes Section 4, Counterexample 4.8 from Mohsen Soltanifar, *Some Results on the Additivity
and Multiplication Order Preserving Properties of Stochastic Orders* (`arXiv:1904.02264v5`,
*Mathematics* 2022, 10(22), 4362):

* **Source-witness divergence** (`counterexample4_8_source_witness_not_integrable`): for
  `Z₀ ~ LogNormal(1/4, 1)`, the exponentiated variable `Z = exp(Z₀)` has infinite mean
  (`¬ Integrable id ((logNormalMeasure (1/4) 1).map Real.exp)`). Consequently, for any independent
  pair `(X, Z)` with `X ~ N(0, 1)` and `Z ~ exp(Z₀)`, the product `X * Z` is not integrable and
  its integrated survival tail `∫ u in Ioi t, S_{X Z}(u)` diverges for every `t : ℝ`.
* **Non-multiplicativity of `≤_mrl`** (`not_mrlOrder_mul_of_indepFun`): proved via an integrable
  strictly-positive independent witness (`X ~ Exp(2)`, `Y ~ Exp(1)`, and
  `Z ~ (39/40) δ₁ + (1/40) δ₄₀`).

All results are proved under standard Lean axioms.

## Source correspondence

Compiled source: `ManuscriptFile.tex` (`arXiv:1904.02264v5`):
* Section 4, Counterexample 4.8 (lines 259–262):
  `counterexample4_8_source_witness_not_integrable`, `not_mrlOrder_mul_of_indepFun`.

## Formalization notes

In Counterexample 4.8 (`ManuscriptFile.tex:259-262`), `Z = exp(Z₀)` with `Z₀ ~ LogNormal(1/4, 1)`
fails integrability (`E[exp(Z₀)] = ∞`), so the integrated survival tail defining `≤_mrl` diverges
for `X Z` and `Y Z`. We establish this divergence formally and prove non-multiplicativity via an
integrable strictly-positive witness. See `Papers/arxiv-1904.02264/README.md`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1904_02264

section Counterexample4_8

private lemma survivalFun_eq_measureReal_Ioi' (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    survivalFun μ t = μ.real (Ioi t) := by
  rw [survivalFun_def, cdf_eq_real, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

/-- **Counterexample 4.8 source-witness defect** (`ManuscriptFile.tex:259-262`):
for `Z₀ ~ LogNormal(1/4, 1)`, the exponentiated variable `Z = exp(Z₀)` has infinite mean
(`¬ Integrable id ((logNormalMeasure (1/4) 1).map Real.exp)`). Consequently, for any independent
pair `(X, Z)` with `X ~ N(0, 1)` and `Z ~ exp(Z₀)`, the product `X * Z` is not integrable and
its integrated survival tail `∫ u in Ioi t, S_{X Z}(u)` diverges for every `t : ℝ`. -/
theorem counterexample4_8_source_witness_not_integrable :
    (¬ Integrable id ((logNormalMeasure (1 / 4) 1).map Real.exp)) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X Z : Ω → ℝ},
      AEMeasurable X P → AEMeasurable Z P →
      P.map X = gaussianReal 0 1 →
      P.map Z = (logNormalMeasure (1 / 4) 1).map Real.exp →
      IndepFun X Z P →
      ¬ Integrable (fun ω ↦ X ω * Z ω) P ∧
        ∀ t : ℝ, ¬ IntegrableOn (survivalFun (P.map (fun ω ↦ X ω * Z ω))) (Ioi t) := by
  have hZ_not_int : ¬ Integrable id ((logNormalMeasure (1 / 4) 1).map Real.exp) := by
    intro h
    rw [integrable_map_measure aestronglyMeasurable_id Real.measurable_exp.aemeasurable] at h
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (1 * x)) (logNormalMeasure (1 / 4) 1) := by
      simpa using h
    exact not_integrable_exp_mul_logNormalMeasure (1 / 4) one_ne_zero zero_lt_one h1
  have hZ_lin_top :
      ∫⁻ z, ‖z‖ₑ ∂((logNormalMeasure (1 / 4) 1).map Real.exp) = ⊤ := by
    by_contra hne
    exact hZ_not_int ⟨aestronglyMeasurable_id, Ne.lt_top hne⟩
  have hZ_pos_ae : ∀ᵐ z ∂((logNormalMeasure (1 / 4) 1).map Real.exp), 0 < z := by
    rw [ae_map_iff Real.measurable_exp.aemeasurable measurableSet_Ioi]
    exact ae_of_all _ fun x ↦ Real.exp_pos x
  refine ⟨hZ_not_int, ?_⟩
  intro Ω _ P _ X Z hXm hZm hX_law hZ_law hIndep
  have hXZ_prod : P.map (fun ω ↦ (X ω, Z ω)) =
      (gaussianReal 0 1).prod ((logNormalMeasure (1 / 4) 1).map Real.exp) := by
    rw [← hX_law, ← hZ_law]
    exact (indepFun_iff_map_prod_eq_prod_map_map hXm hZm).mp hIndep
  constructor
  · intro hint
    have hfin : ∫⁻ ω, ‖X ω * Z ω‖ₑ ∂P < ⊤ := hint.hasFiniteIntegral
    have hmap_lin :
        ∫⁻ ω, ‖X ω * Z ω‖ₑ ∂P =
          ∫⁻ p : ℝ × ℝ, ‖p.1 * p.2‖ₑ ∂(P.map (fun ω ↦ (X ω, Z ω))) := by
      rw [lintegral_map' (by fun_prop : Measurable fun p : ℝ × ℝ ↦ ‖p.1 * p.2‖ₑ).aemeasurable
        (hXm.prodMk hZm)]
    rw [hmap_lin, hXZ_prod] at hfin
    have hprod_lin :
        ∫⁻ p : ℝ × ℝ, ‖p.1 * p.2‖ₑ ∂((gaussianReal 0 1).prod
          ((logNormalMeasure (1 / 4) 1).map Real.exp)) =
        (∫⁻ x : ℝ, ‖x‖ₑ ∂gaussianReal 0 1) *
          (∫⁻ z : ℝ, ‖z‖ₑ ∂((logNormalMeasure (1 / 4) 1).map Real.exp)) := by
      have hfactor : ∀ p : ℝ × ℝ, ‖p.1 * p.2‖ₑ = ‖p.1‖ₑ * ‖p.2‖ₑ := fun p ↦ eNorm_mul p.1 p.2
      simp_rw [hfactor]
      rw [lintegral_prod_mul measurable_eNorm.aemeasurable measurable_eNorm.aemeasurable]
    rw [hprod_lin, hZ_lin_top] at hfin
    have hX_pos : 0 < ∫⁻ x : ℝ, ‖x‖ₑ ∂gaussianReal 0 1 := by
      have hI : 0 < gaussianReal 0 1 (Ioi (1 : ℝ)) := by
        have hpos : 0 < (gaussianReal 0 1).real (Ioi (1 : ℝ)) := by
          rw [← survivalFun_eq_measureReal_Ioi', survivalFun_def]
          exact sub_pos.mpr (cdf_gaussianReal_lt_one 0 one_ne_zero 1)
        exact (ENNReal.toReal_pos_iff.mp hpos).1
      calc (0 : ℝ≥0∞) < gaussianReal 0 1 (Ioi (1 : ℝ)) := hI
        _ = ∫⁻ _ in Ioi (1 : ℝ), (1 : ℝ≥0∞) ∂gaussianReal 0 1 := by simp
        _ ≤ ∫⁻ x in Ioi (1 : ℝ), ‖x‖ₑ ∂gaussianReal 0 1 := by
            refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (lt_trans zero_lt_one hx)]
            exact ENNReal.one_le_ofReal.mpr (le_of_lt hx)
        _ ≤ ∫⁻ x, ‖x‖ₑ ∂gaussianReal 0 1 := setLIntegral_le_lintegral _ _
    rw [ENNReal.mul_top hX_pos.ne'] at hfin
    exact lt_irrefl ⊤ hfin
  · intro t hint
    set t₀ : ℝ := max t 0
    have ht₀_nn : 0 ≤ t₀ := le_max_right t 0
    have hint₀ : IntegrableOn (survivalFun (P.map (fun ω ↦ X ω * Z ω))) (Ioi t₀) :=
      hint.mono_set (Ioi_subset_Ioi (le_max_left t 0))
    have hfin₀ : ∫⁻ u in Ioi t₀, ENNReal.ofReal (survivalFun (P.map (fun ω ↦ X ω * Z ω)) u) < ⊤ :=
      (hasFiniteIntegral_iff_ofReal
        (ae_of_all _ fun u ↦ survivalFun_nonneg _ u)).mp hint₀.hasFiniteIntegral
    set μZ' := (logNormalMeasure (1 / 4) 1).map Real.exp
    have : IsProbabilityMeasure μZ' :=
      (Measure.isProbabilityMeasure_map_iff Real.measurable_exp.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (P.map (fun ω ↦ X ω * Z ω)) :=
      (Measure.isProbabilityMeasure_map_iff (hXm.mul hZm)).mpr inferInstance
    set c : ℝ := survivalFun (gaussianReal 0 1) 1
    have hc_pos : 0 < c := by
      dsimp only [c]
      rw [survivalFun_def]
      exact sub_pos.mpr (cdf_gaussianReal_lt_one 0 one_ne_zero 1)
    have hS_lower : ∀ u : ℝ, 0 < u →
        c * survivalFun μZ' u ≤ survivalFun (P.map (fun ω ↦ X ω * Z ω)) u := by
      intro u hu
      have hmap_xz :
          survivalFun (P.map (fun ω ↦ X ω * Z ω)) u =
            P.real ((fun ω ↦ X ω * Z ω) ⁻¹' Ioi u) := by
        rw [survivalFun_eq_measureReal_Ioi', measureReal_def, measureReal_def,
          Measure.map_apply_of_aemeasurable
            (show AEMeasurable (fun ω ↦ X ω * Z ω) P from hXm.mul hZm) measurableSet_Ioi]
      rw [hmap_xz]
      have hsub : (fun ω ↦ (X ω, Z ω)) ⁻¹' (Ioi (1 : ℝ) ×ˢ Ioi u) ⊆
          (fun ω ↦ X ω * Z ω) ⁻¹' Ioi u := by
        intro ω hω
        simp only [mem_preimage, mem_prod, mem_Ioi] at hω ⊢
        nlinarith [hω.1, hω.2]
      have hmeas_prod : MeasurableSet (Ioi (1 : ℝ) ×ˢ Ioi u) :=
        measurableSet_Ioi.prod measurableSet_Ioi
      have hmono : P.real ((fun ω ↦ (X ω, Z ω)) ⁻¹' (Ioi (1 : ℝ) ×ˢ Ioi u)) ≤
          P.real ((fun ω ↦ X ω * Z ω) ⁻¹' Ioi u) :=
        measureReal_mono hsub
      have hprod_eval :
          P.real ((fun ω ↦ (X ω, Z ω)) ⁻¹' (Ioi (1 : ℝ) ×ˢ Ioi u)) = c * survivalFun μZ' u := by
        rw [measureReal_def,
          ← Measure.map_apply_of_aemeasurable (hXm.prodMk hZm) hmeas_prod, hXZ_prod,
          Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
          ← survivalFun_eq_measureReal_Ioi', ← survivalFun_eq_measureReal_Ioi']
      linarith
    have hlayer : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (survivalFun μZ' u) = ⊤ := by
      have hS_eq : ∀ u : ℝ,
          ENNReal.ofReal (survivalFun μZ' u) =
            ∫⁻ z, (Ioi u).indicator (1 : ℝ → ℝ≥0∞) z ∂μZ' := by
        intro u
        rw [lintegral_indicator_one measurableSet_Ioi, survivalFun_eq_measureReal_Ioi',
          measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp_rw [hS_eq]
      have hmeas_ind :
          Measurable (fun p : ℝ × ℝ ↦ (Ioi p.1).indicator (1 : ℝ → ℝ≥0∞) p.2) := by
        have heq : (fun p : ℝ × ℝ ↦ (Ioi p.1).indicator (1 : ℝ → ℝ≥0∞) p.2) =
            {p : ℝ × ℝ | p.1 < p.2}.indicator (1 : ℝ × ℝ → ℝ≥0∞) := by
          ext ⟨u, z⟩
          by_cases h : u < z
          · simp [Set.indicator_of_mem, h]
          · simp [Set.indicator_of_notMem, h]
        rw [heq]
        exact measurable_const.indicator (isOpen_lt continuous_fst continuous_snd).measurableSet
      rw [lintegral_lintegral_swap hmeas_ind.aemeasurable]
      have hinner : ∀ᵐ z ∂μZ',
          ∫⁻ u in Ioi (0 : ℝ), (Ioi u).indicator (1 : ℝ → ℝ≥0∞) z = ‖z‖ₑ := by
        filter_upwards [hZ_pos_ae] with z hz
        have hcongr : ∀ u : ℝ,
            (Ioi u).indicator (1 : ℝ → ℝ≥0∞) z =
              (Iio z).indicator (1 : ℝ → ℝ≥0∞) u := by
          intro u
          by_cases h : u < z
          · simp [Set.indicator_of_mem, h]
          · simp [Set.indicator_of_notMem, h]
        simp_rw [hcongr]
        rw [setLIntegral_indicator measurableSet_Iio,
          show ∫⁻ a in Iio z ∩ Ioi (0 : ℝ), (1 : ℝ → ℝ≥0∞) a =
              ∫⁻ _ in Iio z ∩ Ioi (0 : ℝ), (1 : ℝ≥0∞) from rfl,
          lintegral_one, Measure.restrict_apply_univ,
          show Iio z ∩ Ioi (0 : ℝ) = Ioo 0 z by ext u; simp [and_comm],
          Real.volume_Ioo, sub_zero, Real.eNorm_eq_ofReal_abs, abs_of_pos hz]
      rw [lintegral_congr_ae hinner, hZ_lin_top]
    have htail_top : ∫⁻ u in Ioi t₀, ENNReal.ofReal (survivalFun μZ' u) = ⊤ := by
      have hsplit :
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (survivalFun μZ' u) =
            (∫⁻ u in Ioc (0 : ℝ) t₀, ENNReal.ofReal (survivalFun μZ' u)) +
              (∫⁻ u in Ioi t₀, ENNReal.ofReal (survivalFun μZ' u)) := by
        rw [← lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
          Ioc_union_Ioi_eq_Ioi ht₀_nn]
      have hfin_ioc : ∫⁻ u in Ioc (0 : ℝ) t₀, ENNReal.ofReal (survivalFun μZ' u) < ⊤ := by
        calc ∫⁻ u in Ioc (0 : ℝ) t₀, ENNReal.ofReal (survivalFun μZ' u)
            ≤ ∫⁻ _ in Ioc (0 : ℝ) t₀, (1 : ℝ≥0∞) := by
              refine setLIntegral_mono' measurableSet_Ioc fun u _ ↦ ?_
              exact ENNReal.ofReal_le_one.mpr (survivalFun_le_one μZ' u)
          _ = volume (Ioc (0 : ℝ) t₀) := by simp
          _ < ⊤ := measure_Ioc_lt_top
      rw [hsplit] at hlayer
      by_contra hne
      exact (ENNReal.add_lt_top.mpr ⟨hfin_ioc, Ne.lt_top hne⟩).ne hlayer
    have hcontra :
        ENNReal.ofReal c * (∫⁻ u in Ioi t₀, ENNReal.ofReal (survivalFun μZ' u)) ≤
          ∫⁻ u in Ioi t₀, ENNReal.ofReal (survivalFun (P.map (fun ω ↦ X ω * Z ω)) u) := by
      rw [← lintegral_const_mul _ ((antitone_survivalFun μZ').measurable.ennreal_ofReal)]
      refine setLIntegral_mono' measurableSet_Ioi fun u hu ↦ ?_
      rw [← ENNReal.ofReal_mul hc_pos.le]
      exact ENNReal.ofReal_le_ofReal (hS_lower u (lt_of_le_of_lt ht₀_nn hu))
    rw [htail_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'] at hcontra
    exact not_lt_of_ge hcontra hfin₀

private lemma integrable_id_expMeasure' {r : ℝ} (hr : 0 < r) : Integrable id (expMeasure r) := by
  change Integrable (fun x : ℝ ↦ x) (expMeasure r)
  have h := integrable_pow_expMeasure hr 1
  simpa only [pow_one] using h

private lemma survivalFun_expMeasure' {r : ℝ} (hr : 0 < r) (t : ℝ) :
    survivalFun (expMeasure r) t = if 0 ≤ t then Real.exp (-r * t) else 1 := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [survivalFun_eq_measureReal_Ioi', measureReal_Ioi_expMeasure hr t]
  split_ifs with ht
  · congr 1; ring
  · rfl

private lemma mrlTailIntegral_expMeasure {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    mrlTailIntegral (expMeasure r) t = Real.exp (-r * t) / r := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hexp_int : Integrable id (expMeasure r) := integrable_id_expMeasure' hr
  have hcongr : mrlTailIntegral (expMeasure r) t = ∫ u in Ioi t, Real.exp (-r * u) := by
    rw [mrlTailIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [survivalFun_expMeasure' hr u, ite_eq_left (le_trans ht (le_of_lt hu))]
  rw [hcongr]
  have hint_exp : IntegrableOn (fun u : ℝ ↦ Real.exp (-r * u)) (Ioi t) := by
    refine (integrableOn_survivalFun_Ioi hexp_int t).congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    rw [survivalFun_expMeasure' hr u, ite_eq_left (le_trans ht (le_of_lt hu))]
  have hlim1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (μ := volume) t hint_exp
    tendsto_id
  have hlim2 : Tendsto (fun R : ℝ ↦ ∫ u in t..R, Real.exp (-r * u)) atTop
      (𝓝 (Real.exp (-r * t) / r)) := by
    have hR : Tendsto (fun R : ℝ ↦ (Real.exp (-r * t) - Real.exp (-r * R)) / r) atTop
        (𝓝 (Real.exp (-r * t) / r)) := by
      have hzero : Tendsto (fun R : ℝ ↦ Real.exp (-r * R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      simpa using ((tendsto_const_nhds.sub hzero).div_const r)
    refine hR.congr fun R ↦ ?_
    have hd : ∀ x ∈ uIcc t R,
        HasDerivAt (fun u : ℝ ↦ -(Real.exp (-r * u) / r)) (Real.exp (-r * x)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ -r * u) (-r) x := by
        simpa using (hasDerivAt_id x).const_mul (-r)
      convert (h1.exp.div_const r).fun_neg using 1
      field_simp [hr.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-r * u)).intervalIntegrable t R)]
    ring
  exact tendsto_nhds_unique hlim1 hlim2

private lemma hazardRateOrder_expMeasure' {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hle : r₂ ≤ r₁) : HazardRateOrder (expMeasure r₁) (expMeasure r₂) := by
  have : IsProbabilityMeasure (expMeasure r₁) := isProbabilityMeasure_expMeasure hr₁
  have : IsProbabilityMeasure (expMeasure r₂) := isProbabilityMeasure_expMeasure hr₂
  rw [hazardRateOrder_iff]
  intro s t hst
  rw [survivalFun_expMeasure' hr₁ s, survivalFun_expMeasure' hr₁ t,
    survivalFun_expMeasure' hr₂ s, survivalFun_expMeasure' hr₂ t]
  split_ifs with hs ht ht'
  · rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · rw [one_mul, mul_one]
    exact Real.exp_le_exp.mpr (by nlinarith)
  · linarith
  · linarith

private noncomputable def mrlMulMixLaw : Measure ℝ :=
  ((39 : ℝ≥0∞) / 40) • Measure.dirac (1 : ℝ) + ((1 : ℝ≥0∞) / 40) • Measure.dirac (40 : ℝ)

private instance isProbabilityMeasure_mrlMulMixLaw : IsProbabilityMeasure mrlMulMixLaw := by
  refine ⟨?_⟩
  rw [mrlMulMixLaw, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, measure_univ, measure_univ,
    mul_one, mul_one, ← ENNReal.add_div, show (39 : ℝ≥0∞) + 1 = 40 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

private lemma ae_pos_mrlMulMixLaw : ∀ᵐ z ∂mrlMulMixLaw, 0 < z := by
  rw [ae_iff]
  have hset : {z : ℝ | ¬ 0 < z} = Iic 0 := by ext z; simp
  have h1 : (Measure.dirac (1 : ℝ)) (Iic 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iic]; simp
  have h40 : (Measure.dirac (40 : ℝ)) (Iic 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iic]; simp
  rw [hset, mrlMulMixLaw, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h1, h40, mul_zero, mul_zero, add_zero]

private lemma map_mul_expMeasure_mrlMulMixLaw {r : ℝ} (hr : 0 < r) :
    ((expMeasure r).prod mrlMulMixLaw).map (fun p : ℝ × ℝ ↦ p.1 * p.2) =
      ((39 : ℝ≥0∞) / 40) • expMeasure r + ((1 : ℝ≥0∞) / 40) • expMeasure (r / 40) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hdirac : ∀ (c : ℝ), 0 < c →
      ((expMeasure r).prod (Measure.dirac c)).map (fun p : ℝ × ℝ ↦ p.1 * p.2) =
        expMeasure (r / c) := by
    intro c hc
    ext s hs
    rw [Measure.map_apply measurable_mul hs, Measure.prod_apply (measurable_mul hs)]
    have hstep :
        ∫⁻ x, (Measure.dirac c) (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s))
            ∂expMeasure r =
          (expMeasure r) ((fun x : ℝ ↦ c * x) ⁻¹' s) := by
      have hcongr : ∀ x : ℝ,
          (Measure.dirac c) (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s)) =
            ((fun x : ℝ ↦ c * x) ⁻¹' s).indicator (1 : ℝ → ℝ≥0∞) x := by
        intro x
        have hm : MeasurableSet (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s)) :=
          (measurable_const_mul x) hs
        rw [Measure.dirac_apply' _ hm]
        by_cases hx : c * x ∈ s
        · have hx' : c ∈ Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s) := by
            simpa [mul_comm] using hx
          simp [Set.indicator_of_mem, hx', hx]
        · have hx' : c ∉ Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' s) := by
            simpa [mul_comm] using hx
          simp [Set.indicator_of_notMem, hx', hx]
      simp_rw [hcongr]
      rw [lintegral_indicator_one ((measurable_const_mul c) hs)]
    rw [hstep, ← Measure.map_apply (measurable_const_mul c) hs,
      expMeasure_map_const_mul hc]
  ext s hs
  rw [mrlMulMixLaw, Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right,
    Measure.map_apply measurable_mul hs,
    FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply,
    FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply,
    ← Measure.map_apply measurable_mul hs, ← Measure.map_apply measurable_mul hs,
    hdirac 1 zero_lt_one, div_one, hdirac 40 (by norm_num)]

private lemma survivalFun_expMix {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    survivalFun (((39 : ℝ≥0∞) / 40) • expMeasure r + ((1 : ℝ≥0∞) / 40) • expMeasure (r / 40)) t =
      (39 / 40 : ℝ) * Real.exp (-r * t) + (1 / 40 : ℝ) * Real.exp (-(r / 40) * t) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (expMeasure (r / 40)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  have : IsProbabilityMeasure
      (((39 : ℝ≥0∞) / 40) • expMeasure r + ((1 : ℝ≥0∞) / 40) • expMeasure (r / 40)) := by
    rw [← map_mul_expMeasure_mrlMulMixLaw hr]
    exact (Measure.isProbabilityMeasure_map_iff measurable_mul.aemeasurable).mpr inferInstance
  rw [survivalFun_eq_measureReal_Ioi', measureReal_def, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add
      (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    ← survivalFun_eq_measureReal_Ioi', ← survivalFun_eq_measureReal_Ioi',
    survivalFun_expMeasure' hr t, survivalFun_expMeasure' (by positivity) t,
    ite_eq_left ht, ite_eq_left ht]
  have h39 : ((39 : ℝ≥0∞) / 40).toReal = 39 / 40 := by
    rw [ENNReal.toReal_div]; norm_num
  have h1 : ((1 : ℝ≥0∞) / 40).toReal = 1 / 40 := by
    rw [ENNReal.toReal_div]; norm_num
  rw [h39, h1]

private lemma mrlTailIntegral_expMix {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    mrlTailIntegral
        (((39 : ℝ≥0∞) / 40) • expMeasure r + ((1 : ℝ≥0∞) / 40) • expMeasure (r / 40)) t =
      (39 / 40 : ℝ) * (Real.exp (-r * t) / r) +
        (1 / 40 : ℝ) * (Real.exp (-(r / 40) * t) / (r / 40)) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (expMeasure (r / 40)) :=
    isProbabilityMeasure_expMeasure (by positivity)
  have h1_int : Integrable id (expMeasure r) := integrable_id_expMeasure' hr
  have h2_int : Integrable id (expMeasure (r / 40)) :=
    integrable_id_expMeasure' (by positivity : 0 < r / 40)
  have hcongr :
      mrlTailIntegral
          (((39 : ℝ≥0∞) / 40) • expMeasure r + ((1 : ℝ≥0∞) / 40) • expMeasure (r / 40)) t =
        ∫ u in Ioi t, ((39 / 40 : ℝ) * survivalFun (expMeasure r) u +
          (1 / 40 : ℝ) * survivalFun (expMeasure (r / 40)) u) := by
    rw [mrlTailIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu_nn : 0 ≤ u := le_trans ht (le_of_lt hu)
    rw [survivalFun_expMix hr hu_nn, survivalFun_expMeasure' hr u,
      survivalFun_expMeasure' (by positivity) u, ite_eq_left hu_nn, ite_eq_left hu_nn]
  rw [hcongr,
    integral_add ((integrableOn_survivalFun_Ioi h1_int t).const_mul _)
      ((integrableOn_survivalFun_Ioi h2_int t).const_mul _),
    integral_const_mul, integral_const_mul, ← mrlTailIntegral_def, ← mrlTailIntegral_def,
    mrlTailIntegral_expMeasure hr ht, mrlTailIntegral_expMeasure (by positivity) ht]

/-- **Counterexample 4.8 (random-variable form)** (`ManuscriptFile.tex:259-262`):
`≤_mrl` is not multiplicative: there exist strictly positive integrable random variables
`X, Y, Z` with `X` independent of `Z`, `Y` independent of `Z`, `X * Z` and `Y * Z` integrable,
`X ≤_mrl Y`, yet `¬ (X * Z ≤_mrl Y * Z)`. -/
theorem not_mrlOrder_mul_of_indepFun :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y Z : Ω → ℝ),
      Measurable X ∧ Measurable Y ∧ Measurable Z ∧
      (∀ᵐ ω ∂P, 0 < X ω) ∧ (∀ᵐ ω ∂P, 0 < Y ω) ∧ (∀ᵐ ω ∂P, 0 < Z ω) ∧
      Integrable X P ∧ Integrable Y P ∧ Integrable Z P ∧
      Integrable (X * Z) P ∧ Integrable (Y * Z) P ∧
      IndepFun X Z P ∧ IndepFun Y Z P ∧
      MrlOrder (P.map X) (P.map Y) ∧
      ¬ MrlOrder (P.map (X * Z)) (P.map (Y * Z)) := by
  let μ₁ := expMeasure (2 : ℝ)
  let μ₂ := expMeasure (1 : ℝ)
  let η := mrlMulMixLaw
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_expMeasure (by norm_num)
  have : IsProbabilityMeasure μ₂ := isProbabilityMeasure_expMeasure zero_lt_one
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
  have hX_int : Integrable X P :=
    (integrable_map_measure aestronglyMeasurable_id hXm.aemeasurable).mp
      (hX_law ▸ integrable_id_expMeasure' (by norm_num))
  have hY_int : Integrable Y P :=
    (integrable_map_measure aestronglyMeasurable_id hYm.aemeasurable).mp
      (hY_law ▸ integrable_id_expMeasure' zero_lt_one)
  have hZ_bdd : ∀ᵐ ω ∂P, Z ω ≤ 40 ∧ 0 < Z ω := by
    have hle : ∀ᵐ z ∂η, z ≤ 40 ∧ 0 < z := by
      rw [ae_iff]
      have hset : {z : ℝ | ¬ (z ≤ 40 ∧ 0 < z)} = (Iic (40 : ℝ) ∩ Ioi 0)ᶜ := by
        ext z
        simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_Iic, mem_Ioi]
      have hmeas : MeasurableSet (Iic (40 : ℝ) ∩ Ioi 0)ᶜ :=
        (measurableSet_Iic.inter measurableSet_Ioi).compl
      have h1 : (Measure.dirac (1 : ℝ)) (Iic (40 : ℝ) ∩ Ioi 0)ᶜ = 0 := by
        rw [Measure.dirac_apply' _ hmeas]; simp
      have h40 : (Measure.dirac (40 : ℝ)) (Iic (40 : ℝ) ∩ Ioi 0)ᶜ = 0 := by
        rw [Measure.dirac_apply' _ hmeas]; simp
      rw [hset, show η = ((39 : ℝ≥0∞) / 40) • Measure.dirac (1 : ℝ) +
        ((1 : ℝ≥0∞) / 40) • Measure.dirac (40 : ℝ) from rfl,
        FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h1, h40,
        mul_zero, mul_zero, add_zero]
    exact (ae_map_iff hZm.aemeasurable (measurableSet_Iic.inter measurableSet_Ioi)).mp
      (hZ_law ▸ hle)
  have hZ_int : Integrable Z P := by
    refine Integrable.of_bound hZm.aestronglyMeasurable 40 ?_
    filter_upwards [hZ_bdd] with ω hω
    rw [Real.norm_of_nonneg hω.2.le]
    exact hω.1
  have hXZ_law : P.map (X * Z) =
      ((39 : ℝ≥0∞) / 40) • expMeasure 2 + ((1 : ℝ≥0∞) / 40) • expMeasure (2 / 40) := by
    have hprod : P.map (fun ω ↦ (X ω, Z ω)) = μ₁.prod η := by
      rw [← hX_law, ← hZ_law]
      exact (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hZm.aemeasurable).mp hIndepXZ
    have hcomp : P.map (X * Z) = (P.map (fun ω ↦ (X ω, Z ω))).map (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
      rw [Measure.map_map measurable_mul (hXm.prodMk hZm)]
      rfl
    rw [hcomp, hprod]
    exact map_mul_expMeasure_mrlMulMixLaw (by norm_num)
  have hYZ_law : P.map (Y * Z) =
      ((39 : ℝ≥0∞) / 40) • expMeasure 1 + ((1 : ℝ≥0∞) / 40) • expMeasure (1 / 40) := by
    have hprod : P.map (fun ω ↦ (Y ω, Z ω)) = μ₂.prod η := by
      rw [← hY_law, ← hZ_law]
      exact (indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable hZm.aemeasurable).mp hIndepYZ
    have hcomp : P.map (Y * Z) = (P.map (fun ω ↦ (Y ω, Z ω))).map (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
      rw [Measure.map_map measurable_mul (hYm.prodMk hZm)]
      rfl
    rw [hcomp, hprod]
    exact map_mul_expMeasure_mrlMulMixLaw zero_lt_one
  refine ⟨(ℝ × ℝ) × ℝ, inferInstance, P, inferInstance, X, Y, Z,
    hXm, hYm, hZm, ?_, ?_, ?_, hX_int, hY_int, hZ_int, ?_, ?_, hIndepXZ, hIndepYZ, ?_, ?_⟩
  · exact (ae_map_iff hXm.aemeasurable measurableSet_Ioi).mp (hX_law ▸ ae_pos_expMeasure 2)
  · exact (ae_map_iff hYm.aemeasurable measurableSet_Ioi).mp (hY_law ▸ ae_pos_expMeasure 1)
  · exact (ae_map_iff hZm.aemeasurable measurableSet_Ioi).mp (hZ_law ▸ ae_pos_mrlMulMixLaw)
  · refine (hX_int.norm.const_mul 40).mono' (hXm.mul hZm).aestronglyMeasurable ?_
    filter_upwards [hZ_bdd] with ω hω
    rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg hω.2.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hω.1 (norm_nonneg _)
  · refine (hY_int.norm.const_mul 40).mono' (hYm.mul hZm).aestronglyMeasurable ?_
    filter_upwards [hZ_bdd] with ω hω
    rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg hω.2.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hω.1 (norm_nonneg _)
  · rw [hX_law, hY_law]
    exact mrlOrder_of_hazardRateOrder
      (integrable_id_expMeasure' (by norm_num)) (integrable_id_expMeasure' zero_lt_one)
      (hazardRateOrder_expMeasure' (by norm_num) zero_lt_one (by norm_num))
  · intro hmrl
    rw [hXZ_law, hYZ_law] at hmrl
    have hSXZ : survivalFun (((39 : ℝ≥0∞) / 40) • expMeasure 2 +
        ((1 : ℝ≥0∞) / 40) • expMeasure (2 / 40)) 2 =
        (39 / 40 : ℝ) * Real.exp (-4) + (1 / 40 : ℝ) * Real.exp (-(1 / 10)) := by
      rw [survivalFun_expMix (by norm_num) (by norm_num)]
      norm_num
    have hIXZ : mrlTailIntegral (((39 : ℝ≥0∞) / 40) • expMeasure 2 +
        ((1 : ℝ≥0∞) / 40) • expMeasure (2 / 40)) 2 =
        (39 / 80 : ℝ) * Real.exp (-4) + (1 / 2 : ℝ) * Real.exp (-(1 / 10)) := by
      rw [mrlTailIntegral_expMix (by norm_num) (by norm_num)]
      ring_nf
    have hSYZ : survivalFun (((39 : ℝ≥0∞) / 40) • expMeasure 1 +
        ((1 : ℝ≥0∞) / 40) • expMeasure (1 / 40)) 2 =
        (39 / 40 : ℝ) * Real.exp (-2) + (1 / 40 : ℝ) * Real.exp (-(1 / 20)) := by
      rw [survivalFun_expMix zero_lt_one (by norm_num)]
      norm_num
    have hIYZ : mrlTailIntegral (((39 : ℝ≥0∞) / 40) • expMeasure 1 +
        ((1 : ℝ≥0∞) / 40) • expMeasure (1 / 40)) 2 =
        (39 / 40 : ℝ) * Real.exp (-2) + Real.exp (-(1 / 20)) := by
      rw [mrlTailIntegral_expMix zero_lt_one (by norm_num)]
      ring_nf
    have hSXZ_pos : 0 < survivalFun (((39 : ℝ≥0∞) / 40) • expMeasure 2 +
        ((1 : ℝ≥0∞) / 40) • expMeasure (2 / 40)) 2 := by
      rw [hSXZ]; positivity
    obtain ⟨hSYZ_pos, hle⟩ := (mrlOrder_iff.mp hmrl) 2 hSXZ_pos
    rw [meanResidualLife_def, meanResidualLife_def, ← mrlTailIntegral_def, ← mrlTailIntegral_def,
      div_le_div_iff₀ hSXZ_pos hSYZ_pos, hSXZ, hIXZ, hSYZ, hIYZ] at hle
    have he_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2_eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have he4_eq : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have he2_gt : (7.29 : ℝ) < Real.exp 2 := by rw [he2_eq]; nlinarith only [he_gt]
    have he2_lt : Real.exp 2 < 7.4 := by rw [he2_eq]; nlinarith only [he_lt, Real.exp_pos 1]
    have he4_gt : (53 : ℝ) < Real.exp 4 := by rw [he4_eq]; nlinarith only [he2_gt]
    have hem2_gt : (5 / 37 : ℝ) < Real.exp (-2) := by
      rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 2)]
      linarith only [he2_lt]
    have hem2_lt : Real.exp (-2) < 100 / 729 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
      linarith only [he2_gt]
    have hem4_lt : Real.exp (-4) < 1 / 53 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)]
      linarith only [he4_gt]
    have hem10_gt : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10)) := by
      linarith only [Real.add_one_le_exp (-(1 / 10 : ℝ))]
    have hem10_le : Real.exp (-(1 / 10)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hem20_gt : (19 / 20 : ℝ) ≤ Real.exp (-(1 / 20)) := by
      linarith only [Real.add_one_le_exp (-(1 / 20 : ℝ))]
    have hem20_le : Real.exp (-(1 / 20)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hLHS_gt : (69 / 1000 : ℝ) <
        ((39 / 80 : ℝ) * Real.exp (-4) + (1 / 2 : ℝ) * Real.exp (-(1 / 10))) *
          ((39 / 40 : ℝ) * Real.exp (-2) + (1 / 40 : ℝ) * Real.exp (-(1 / 20))) := by
      have ha : (9 / 20 : ℝ) <
          (39 / 80 : ℝ) * Real.exp (-4) + (1 / 2 : ℝ) * Real.exp (-(1 / 10)) := by
        linarith only [Real.exp_pos (-4 : ℝ), hem10_gt]
      have hb : (155 / 1000 : ℝ) <
          (39 / 40 : ℝ) * Real.exp (-2) + (1 / 40 : ℝ) * Real.exp (-(1 / 20)) := by
        linarith only [hem2_gt, hem20_gt]
      nlinarith only [ha, hb]
    have hRHS_lt :
        ((39 / 40 : ℝ) * Real.exp (-2) + Real.exp (-(1 / 20))) *
          ((39 / 40 : ℝ) * Real.exp (-4) + (1 / 40 : ℝ) * Real.exp (-(1 / 10))) < 50 / 1000 := by
      have ha : (39 / 40 : ℝ) * Real.exp (-2) + Real.exp (-(1 / 20)) < 114 / 100 := by
        linarith only [hem2_lt, hem20_le]
      have hb : (39 / 40 : ℝ) * Real.exp (-4) + (1 / 40 : ℝ) * Real.exp (-(1 / 10)) <
          435 / 10000 := by
        linarith only [hem4_lt, hem10_le]
      have ha0 : 0 < (39 / 40 : ℝ) * Real.exp (-2) + Real.exp (-(1 / 20)) := by positivity
      have hb0 : 0 < (39 / 40 : ℝ) * Real.exp (-4) + (1 / 40 : ℝ) * Real.exp (-(1 / 10)) := by
        positivity
      nlinarith only [ha, hb, ha0, hb0]
    linarith only [hle, hLHS_gt, hRHS_lt]

end Counterexample4_8

end Papers.arxiv_1904_02264
