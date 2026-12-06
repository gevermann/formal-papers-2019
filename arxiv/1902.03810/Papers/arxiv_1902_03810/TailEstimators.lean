module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavlina Jordanova, "Tails and
   probabilities for p-outside values", arXiv:1902.03810, https://arxiv.org/abs/1902.03810.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_1902_03810.AsymptoticFences
public import Papers.arxiv_1902_03810.ParticularLaws3

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.LogLogistic.Quantile
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Pareto.Quantile
import TauCeti.Probability.Independence.InfinitePi

/-!
# Regular Variation of Right Tails and Distribution-Sensitive Quartile Tail-Index Estimators

This module formalizes the tail-classification and parameter-estimation results for extreme right
$0.25$-outside values:

1. **Regular vs. slow variation of right tails**:
   the survival functions $t \mapsto 1 - F(t)$ of the Pareto, Fréchet, Log-logistic, and
   Hill-horror distributions are regularly varying at infinity with index $-\alpha$ ($\alpha > 0$),
   whereas the survival function of the $H_1(\alpha)$ $p$-max-stable distribution is slowly
   varying and hence not regularly varying of any negative index $-\beta < 0$.
2. **Sample relative frequency and quartile tail-index estimators**:
   the empirical right-outside relative frequency $\hat{p}_R(p, n) = n_R(p, n) / n$ and the five
   distribution-sensitive quartile estimators $\hat{\alpha}_{\mathrm{Par}, n}$,
   $\hat{\alpha}_{\mathrm{Fr}, n}$, $\hat{\alpha}_{\mathrm{HH}, n}$,
   $\hat{\alpha}_{H_1, n}$, and $\hat{\alpha}_{\mathrm{LL}, n}$, expressed both in terms of
   $F_n^\leftarrow(3/4) + 3(F_n^\leftarrow(3/4) - F_n^\leftarrow(1/4))$ and via
   `empiricalRightFence x n (1 / 4)`.
3. **Exact population inversion, strong consistency, and joint realization**:
   for every $\alpha > 0$, each estimator satisfies non-degenerate population log bounds, recovers
   $\alpha$ identically at the population quartile fence and outside probability, and converges
   almost surely to $\alpha$ along $n = 4k - 1$ for any i.i.d. sequence from the corresponding law
   (together with the general-scale limit for `paretoMeasure δ α` and a concrete infinite-product
   realization on `Measure.infinitePi (fun _ : ℕ ↦ paretoMeasure 1 2)`).

## Main declarations

* `Papers.arxiv_1902_03810.isRegularlyVarying_one_sub_cdf_paretoMeasure`,
  `Papers.arxiv_1902_03810.isRegularlyVarying_one_sub_cdf_frechetScaleMeasure`,
  `Papers.arxiv_1902_03810.isRegularlyVarying_one_sub_cdf_logLogisticMeasure`,
  `Papers.arxiv_1902_03810.isRegularlyVarying_one_sub_cdf_hillHorrorMeasure`,
  `Papers.arxiv_1902_03810.isSlowlyVarying_one_sub_cdf_h1Measure`, and
  `Papers.arxiv_1902_03810.not_isRegularlyVarying_neg_one_sub_cdf_h1Measure`.
* `Papers.arxiv_1902_03810.empiricalRightOutsideProb` and the quartile tail estimators
  `paretoTailEstimator`, `frechetTailEstimator`, `hillHorrorTailEstimator`, `h1TailEstimator`,
  and `logLogisticTailEstimator`.
* Strong-consistency theorems `tendsto_paretoTailEstimator_ae`,
  `tendsto_paretoTailEstimator_scale_ae`, `tendsto_frechetTailEstimator_ae`,
  `tendsto_hillHorrorTailEstimator_ae`, `tendsto_h1TailEstimator_ae`,
  `tendsto_logLogisticTailEstimator_ae`, and `paretoMeasure_one_two_infinitePi_realization`.

## Source correspondence

Corresponds to Section 5 (Eq. (38), Examples 1–5, Eqs. (39)–(43), lines 1022–1147) and Section 1
(line 99) of Pavlina Jordanova, *Tails and probabilities for $p$-outside values*
(`arXiv:1902.03810`, `May_2019_Tails_and_probabilities_for_p_outliers.tex`), under standard Lean
axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_1902_03810

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal

/-! ### Hill-Horror Inverse Map, CDF, and Regularity Infrastructure -/

section HillHorrorAux

private def hillHorrorMap (α e : ℝ) : ℝ := e * Real.exp (e / α)

private lemma continuous_hillHorrorMap (α : ℝ) : Continuous (hillHorrorMap α) := by
  unfold hillHorrorMap; fun_prop

private lemma strictMonoOn_hillHorrorMap {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (hillHorrorMap α) (Ici 0) := by
  intro a ha b _ hab
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 < b := lt_of_le_of_lt ha0 hab
  unfold hillHorrorMap
  have hexp_le : Real.exp (a / α) ≤ Real.exp (b / α) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hab.le hα.le)
  calc a * Real.exp (a / α) < b * Real.exp (a / α) :=
        mul_lt_mul_of_pos_right hab (Real.exp_pos _)
    _ ≤ b * Real.exp (b / α) := mul_le_mul_of_nonneg_left hexp_le hb0.le

private lemma exists_hillHorrorMap_eq {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    ∃ e ∈ Icc 0 t, hillHorrorMap α e = t := by
  have h0 : hillHorrorMap α 0 = 0 := by simp [hillHorrorMap]
  have ht_le : t ≤ hillHorrorMap α t := by
    unfold hillHorrorMap
    nlinarith [Real.one_le_exp (div_nonneg ht hα.le)]
  exact intermediate_value_Icc ht (continuous_hillHorrorMap α).continuousOn ⟨by linarith, ht_le⟩

private def hillHorrorInv (α t : ℝ) : ℝ :=
  if h : 0 < α ∧ 0 ≤ t then Classical.choose (exists_hillHorrorMap_eq h.1 h.2) else 0

private lemma hillHorrorInv_nonneg {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    0 ≤ hillHorrorInv α t := by
  unfold hillHorrorInv; rw [dite_eq_left ⟨hα, ht⟩]
  exact (Classical.choose_spec (exists_hillHorrorMap_eq hα ht)).1.1

private lemma hillHorrorMap_hillHorrorInv {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    hillHorrorMap α (hillHorrorInv α t) = t := by
  unfold hillHorrorInv; rw [dite_eq_left ⟨hα, ht⟩]
  exact (Classical.choose_spec (exists_hillHorrorMap_eq hα ht)).2

private lemma hillHorrorInv_hillHorrorMap {α e : ℝ} (hα : 0 < α) (he : 0 ≤ e) :
    hillHorrorInv α (hillHorrorMap α e) = e := by
  have ht : 0 ≤ hillHorrorMap α e := mul_nonneg he (Real.exp_pos _).le
  exact (strictMonoOn_hillHorrorMap hα).injOn (hillHorrorInv_nonneg hα ht) he
    (hillHorrorMap_hillHorrorInv hα ht)

private lemma hillHorrorInv_pos {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    0 < hillHorrorInv α t := by
  refine (hillHorrorInv_nonneg hα ht.le).lt_of_ne' fun h0 ↦ ?_
  have hm := hillHorrorMap_hillHorrorInv hα ht.le
  rw [h0, show hillHorrorMap α 0 = 0 by simp [hillHorrorMap]] at hm
  exact ht.ne hm

private lemma strictMonoOn_hillHorrorInv {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (hillHorrorInv α) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ h12
  by_contra! hle
  have hm := (strictMonoOn_hillHorrorMap hα).monotoneOn
    (hillHorrorInv_nonneg hα ht₂) (hillHorrorInv_nonneg hα ht₁) hle
  rw [hillHorrorMap_hillHorrorInv hα ht₁, hillHorrorMap_hillHorrorInv hα ht₂] at hm
  linarith

private lemma tendsto_hillHorrorInv_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (hillHorrorInv α) atTop atTop := by
  refine tendsto_atTop.mpr fun B ↦ ?_
  let B' := max 0 B
  have hB' : 0 ≤ B' := le_max_left 0 B
  have hmap_nn : 0 ≤ hillHorrorMap α B' := mul_nonneg hB' (Real.exp_pos _).le
  filter_upwards [eventually_ge_atTop (hillHorrorMap α B')] with t ht
  calc B ≤ B' := le_max_right 0 B
    _ = hillHorrorInv α (hillHorrorMap α B') := (hillHorrorInv_hillHorrorMap hα hB').symm
    _ ≤ hillHorrorInv α t :=
      (strictMonoOn_hillHorrorInv hα).monotoneOn hmap_nn (hmap_nn.trans ht) ht

private lemma continuousAt_hillHorrorInv {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    ContinuousAt (hillHorrorInv α) t := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let a' := max 0 a
    have ha'_nn : 0 ≤ a' := le_max_left 0 a
    have hm_lt : hillHorrorMap α a' < t := by
      simpa [hillHorrorMap_hillHorrorInv hα ht.le] using
        strictMonoOn_hillHorrorMap hα ha'_nn (hillHorrorInv_nonneg hα ht.le)
          (max_lt (hillHorrorInv_pos hα ht) ha)
    filter_upwards [Ioi_mem_nhds ht, Ioi_mem_nhds hm_lt] with s hs_pos hs_gt
    refine (le_max_right 0 a).trans_lt ?_
    by_contra! hle
    have hm := (strictMonoOn_hillHorrorMap hα).monotoneOn
      (hillHorrorInv_nonneg hα hs_pos.le) ha'_nn hle
    rw [hillHorrorMap_hillHorrorInv hα hs_pos.le] at hm
    exact not_lt_of_ge hm hs_gt
  · have hb_pos : 0 < b := (hillHorrorInv_pos hα ht).trans hb
    have hm_gt : t < hillHorrorMap α b := by
      simpa [hillHorrorMap_hillHorrorInv hα ht.le] using
        strictMonoOn_hillHorrorMap hα (hillHorrorInv_nonneg hα ht.le) hb_pos.le hb
    filter_upwards [Ioi_mem_nhds ht, Iio_mem_nhds hm_gt] with s hs_pos hs_lt
    by_contra! hge
    have hm := (strictMonoOn_hillHorrorMap hα).monotoneOn
      hb_pos.le (hillHorrorInv_nonneg hα hs_pos.le) hge
    rw [hillHorrorMap_hillHorrorInv hα hs_pos.le] at hm
    exact not_lt_of_ge hm hs_lt

private lemma hasDerivAt_hillHorrorMap {α e : ℝ} (hα : 0 < α) :
    HasDerivAt (hillHorrorMap α) ((1 + e / α) * Real.exp (e / α)) e := by
  unfold hillHorrorMap
  have hd_div : HasDerivAt (fun u : ℝ ↦ u / α) (1 / α) e := by
    simpa using (hasDerivAt_id e).div_const α
  refine ((hasDerivAt_id e).mul hd_div.exp).congr_deriv ?_
  dsimp only [id_eq]
  field_simp [hα.ne']

private lemma hasDerivAt_hillHorrorInv {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    HasDerivAt (hillHorrorInv α)
      (((1 + hillHorrorInv α t / α) * Real.exp (hillHorrorInv α t / α))⁻¹) t := by
  have he_pos : 0 < hillHorrorInv α t := hillHorrorInv_pos hα ht
  have hc_pos : 0 < (1 + hillHorrorInv α t / α) * Real.exp (hillHorrorInv α t / α) := by
    positivity
  refine (hasDerivAt_hillHorrorMap hα).of_local_left_inverse
    (continuousAt_hillHorrorInv hα ht) hc_pos.ne' ?_
  filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
  exact hillHorrorMap_hillHorrorInv hα hs.le

private lemma cdf_hillHorrorMeasure_eq {α : ℝ} (hα : 0 < α) (x : ℝ) :
    cdf (hillHorrorMeasure α) x =
      if x ≤ 0 then 0 else 1 - Real.exp (-hillHorrorInv α x) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (hillHorrorMeasure α) := isProbabilityMeasure_hillHorrorMeasure hα
  have hm : Measurable (hillHorrorMap α) := (continuous_hillHorrorMap α).measurable
  rw [cdf_eq_real, hillHorrorMeasure_of_pos hα]
  change ((expMeasure 1).map (hillHorrorMap α)).real (Iic x) = _
  rw [map_measureReal_apply hm measurableSet_Iic]
  split_ifs with hx
  · have hsub : hillHorrorMap α ⁻¹' Iic x ⊆ {e : ℝ | ¬ 0 < e} := fun e he he_pos ↦
      not_lt_of_ge ((mem_preimage.mp he).trans hx) (mul_pos he_pos (Real.exp_pos _))
    rw [measureReal_def, measure_mono_null hsub (ae_iff.mp (ae_pos_expMeasure 1)),
      ENNReal.toReal_zero]
  · have hx_pos : 0 < x := not_le.mp hx
    have he_pos : 0 < hillHorrorInv α x := hillHorrorInv_pos hα hx_pos
    have hae : (hillHorrorMap α ⁻¹' Iic x) =ᵐ[expMeasure 1] Iic (hillHorrorInv α x) := by
      filter_upwards [ae_pos_expMeasure 1] with e he
      simp only [mem_preimage, mem_Iic]
      conv_lhs => rhs; rw [← hillHorrorMap_hillHorrorInv hα hx_pos.le]
      exact (strictMonoOn_hillHorrorMap hα).le_iff_le he.le he_pos.le
    rw [measureReal_congr hae, ← cdf_eq_real, cdf_expMeasure_eq one_pos,
      ite_eq_left he_pos.le, one_mul]

private lemma continuous_cdf_hillHorrorMeasure {α : ℝ} (hα : 0 < α) :
    Continuous (cdf (hillHorrorMeasure α)) := by
  let _ : IsProbabilityMeasure (hillHorrorMeasure α) := isProbabilityMeasure_hillHorrorMeasure hα
  have hm : Measurable (hillHorrorMap α) := (continuous_hillHorrorMap α).measurable
  have : NullSingletonClass (hillHorrorMeasure α) := by
    constructor; intro x
    rw [hillHorrorMeasure_of_pos hα]
    change ((expMeasure 1).map (hillHorrorMap α)) {x} = 0
    rw [Measure.map_apply hm (measurableSet_singleton x)]
    by_cases hx : 0 < x
    · have hsub : hillHorrorMap α ⁻¹' {x} ⊆ {hillHorrorInv α x} ∪ {e : ℝ | ¬ 0 < e} :=
        fun e he ↦ by
          simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq] at he ⊢
          by_cases he_pos : 0 < e
          · exact Or.inl (he ▸ (hillHorrorInv_hillHorrorMap hα he_pos.le).symm)
          · exact Or.inr he_pos
      exact measure_mono_null hsub
        (measure_union_null (measure_singleton _) (ae_iff.mp (ae_pos_expMeasure 1)))
    · have hsub : hillHorrorMap α ⁻¹' {x} ⊆ {e : ℝ | ¬ 0 < e} := fun e he he_pos ↦
        hx ((mem_preimage.mp he) ▸ mul_pos he_pos (Real.exp_pos _))
      exact measure_mono_null hsub (ae_iff.mp (ae_pos_expMeasure 1))
  exact Measure.continuous_cdf_of_noAtoms (hillHorrorMeasure α)

end HillHorrorAux

/-! ### 1. Regular vs. Slow Variation of Right Survival Functions -/

section RegularVariation

private lemma isRegularlyVarying_of_tendsto_div {f g : ℝ → ℝ} {ρ : ℝ}
    (hg : IsRegularlyVarying g ρ) (hlim : Tendsto (fun t ↦ f t / g t) atTop (𝓝 1)) :
    IsRegularlyVarying f ρ := by
  rw [isRegularlyVarying_iff]
  have hf_pos : ∀ᶠ t in atTop, 0 < f t := by
    filter_upwards [hg.eventually_pos,
        hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with t hgt hfg
    exact (div_pos_iff_of_pos_right hgt).mp (by linarith)
  refine ⟨hf_pos, fun c hc ↦ ?_⟩
  have hmul_top : Tendsto (fun t : ℝ ↦ c * t) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_id
  have hprod := ((hlim.comp hmul_top).mul (hg.tendsto_div hc)).mul (hlim.inv₀ one_ne_zero)
  rw [one_mul, inv_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hg.eventually_pos, hmul_top.eventually hg.eventually_pos, hf_pos]
    with t hgt hgct hft
  dsimp only [Function.comp_def]
  field_simp [hgt.ne', hgct.ne', hft.ne']

private lemma tendsto_one_sub_exp_neg_div_nhdsNE_zero :
    Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) 1 0 :=
    (((hasDerivAt_id (0 : ℝ)).neg).exp.const_sub (1 : ℝ)).congr_deriv (by norm_num)
  refine (hasDerivAt_iff_tendsto_slope_zero.mp hd).congr' ?_
  filter_upwards with u
  simp [smul_eq_mul, div_eq_inv_mul]

/-- For `δ > 0` and `α > 0`, the right survival function `t ↦ 1 - cdf (paretoMeasure δ α) t` is
regularly varying at infinity with index `-α`. -/
theorem isRegularlyVarying_one_sub_cdf_paretoMeasure {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    IsRegularlyVarying (fun t ↦ 1 - cdf (paretoMeasure δ α) t) (-α) := by
  have hrv : IsRegularlyVarying (fun t : ℝ ↦ t ^ (-α) * δ ^ α) (-α) :=
    (isSlowlyVarying_const (Real.rpow_pos_of_pos hδ α)).rpow_mul (-α)
  refine hrv.congr ?_
  filter_upwards [eventually_ge_atTop δ] with t ht
  have ht_pos : 0 < t := hδ.trans_le ht
  rw [cdf_paretoMeasure_eq hδ hα t, ite_eq_right (not_lt.mpr ht), sub_sub_cancel,
    Real.div_rpow hδ.le ht_pos.le, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le, mul_comm]

/-- For `α > 0` and `s > 0`, the right survival function
`t ↦ 1 - cdf (frechetScaleMeasure α s) t` is regularly varying at infinity with index `-α`. -/
theorem isRegularlyVarying_one_sub_cdf_frechetScaleMeasure {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    IsRegularlyVarying (fun t ↦ 1 - cdf (frechetScaleMeasure α s) t) (-α) := by
  have hrv : IsRegularlyVarying (fun t : ℝ ↦ t ^ (-α) * s ^ α) (-α) :=
    (isSlowlyVarying_const (Real.rpow_pos_of_pos hs α)).rpow_mul (-α)
  refine isRegularlyVarying_of_tendsto_div hrv ?_
  have hu_lim : Tendsto (fun t : ℝ ↦ (t / s) ^ (-α)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_rpow_neg_atTop hα).comp (tendsto_id.atTop_div_const hs), ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (Real.rpow_pos_of_pos (div_pos ht hs) (-α)).ne'
  refine (tendsto_one_sub_exp_neg_div_nhdsNE_zero.comp hu_lim).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_def]
  rw [cdf_frechetScaleMeasure_of_pos hα hs ht, Real.div_rpow ht.le hs.le,
    Real.rpow_neg hs.le, div_inv_eq_mul]

/-- For `σ > 0` and `α > 0`, the right survival function
`t ↦ 1 - cdf (logLogisticMeasure σ α) t` is regularly varying at infinity with index `-α`. -/
theorem isRegularlyVarying_one_sub_cdf_logLogisticMeasure {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    IsRegularlyVarying (fun t ↦ 1 - cdf (logLogisticMeasure σ α) t) (-α) := by
  have hrv : IsRegularlyVarying (fun t : ℝ ↦ t ^ (-α) * σ ^ α) (-α) :=
    (isSlowlyVarying_const (Real.rpow_pos_of_pos hσ α)).rpow_mul (-α)
  refine isRegularlyVarying_of_tendsto_div hrv ?_
  have hu_zero : Tendsto (fun t : ℝ ↦ (t / σ) ^ (-α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp (tendsto_id.atTop_div_const hσ)
  have hden : Tendsto (fun t : ℝ ↦ (1 + (t / σ) ^ (-α))⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hu_zero).inv₀ (by norm_num)
  refine hden.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [one_sub_cdf_logLogisticMeasure hσ hα ht.le]
  have hpos : 0 < t / σ := div_pos ht hσ
  have h1 : t ^ (-α) * σ ^ α = (t / σ) ^ (-α) := by
    rw [Real.div_rpow ht.le hσ.le, Real.rpow_neg hσ.le, div_inv_eq_mul]
  have hpow : (t / σ) ^ α * (t / σ) ^ (-α) = 1 := by
    rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero]
  rw [h1]
  have hne1 : 1 + (t / σ) ^ (-α) ≠ 0 := by positivity
  have hne2 : 1 + (t / σ) ^ α ≠ 0 := by positivity
  have hne3 : (t / σ) ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  field_simp [hne1, hne2, hne3]
  nlinarith [hpow]

/-- For `α > 0`, the right survival function `t ↦ 1 - cdf (hillHorrorMeasure α) t` of the
Hill-horror distribution is regularly varying at infinity with index `-α`. -/
theorem isRegularlyVarying_one_sub_cdf_hillHorrorMeasure {α : ℝ} (hα : 0 < α) :
    IsRegularlyVarying (fun t ↦ 1 - cdf (hillHorrorMeasure α) t) (-α) := by
  rw [isRegularlyVarying_iff]
  refine ⟨?_, fun c hc ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [cdf_hillHorrorMeasure_eq hα t, ite_eq_right (not_le.mpr ht), sub_sub_cancel]
    exact Real.exp_pos _
  · let e := hillHorrorInv α
    have he_top : Tendsto e atTop atTop := tendsto_hillHorrorInv_atTop hα
    have hlog_eq : ∀ t : ℝ, 0 < t →
        Real.log (e (c * t) / e t) + (e (c * t) - e t) / α = Real.log c := fun t ht ↦ by
      have hct : 0 < c * t := mul_pos hc ht
      have het : 0 < e t := hillHorrorInv_pos hα ht
      have hect : 0 < e (c * t) := hillHorrorInv_pos hα hct
      have hm1 : e t * Real.exp (e t / α) = t := hillHorrorMap_hillHorrorInv hα ht.le
      have hm2 : e (c * t) * Real.exp (e (c * t) / α) = c * t :=
        hillHorrorMap_hillHorrorInv hα hct.le
      have hdiv : (e (c * t) / e t) * Real.exp ((e (c * t) - e t) / α) = c := by
        rw [sub_div, Real.exp_sub]
        field_simp [het.ne', (Real.exp_pos (e t / α)).ne', ht.ne']
        nlinarith [hm1, hm2]
      conv_rhs => rw [← hdiv]
      rw [Real.log_mul (div_pos hect het).ne' (Real.exp_pos _).ne', Real.log_exp]
    have hbound : ∀ t : ℝ, 0 < t → |e (c * t) / e t - 1| ≤ α * |Real.log c| / e t := fun t ht ↦ by
      have het : 0 < e t := hillHorrorInv_pos hα ht
      have hect : 0 < e (c * t) := hillHorrorInv_pos hα (mul_pos hc ht)
      set r := e (c * t) / e t
      have hr_pos : 0 < r := div_pos hect het
      have hid : (e (c * t) - e t) / α = (e t / α) * (r - 1) := by
        dsimp [r]; field_simp [het.ne', hα.ne']
      have heq := hlog_eq t ht; rw [hid] at heq
      have hsame : (e t / α) * |r - 1| ≤ |Real.log c| := by
        rcases le_or_gt 1 r with h1 | h1
        · rw [abs_of_nonneg (sub_nonneg.mpr h1), ← heq]
          exact (by nlinarith [Real.log_nonneg h1] :
            (e t / α) * (r - 1) ≤ Real.log r + (e t / α) * (r - 1)).trans (le_abs_self _)
        · rw [abs_of_neg (sub_neg.mpr h1), mul_neg, ← heq]
          exact (by nlinarith [Real.log_neg hr_pos h1] :
            -((e t / α) * (r - 1)) ≤ -(Real.log r + (e t / α) * (r - 1))).trans (neg_le_abs _)
      rw [le_div_iff₀ het]
      have hmul := mul_le_mul_of_nonneg_left hsame hα.le
      have hsimp : α * (e t / α * |r - 1|) = |r - 1| * e t := by field_simp [hα.ne']
      linarith
    have hr_lim : Tendsto (fun t ↦ e (c * t) / e t) atTop (𝓝 1) := by
      have hsub : Tendsto (fun t ↦ e (c * t) / e t - 1) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_
          ((tendsto_const_nhds (x := α * |Real.log c|)).div_atTop he_top)
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        simpa [Real.norm_eq_abs] using hbound t ht
      simpa using hsub.add_const (1 : ℝ)
    have hdiff_lim : Tendsto (fun t ↦ -(e (c * t) - e t)) atTop (𝓝 (-α * Real.log c)) := by
      have hlog_r : Tendsto (fun t ↦ Real.log (e (c * t) / e t)) atTop (𝓝 0) := by
        simpa using hr_lim.log one_ne_zero
      have hlin : Tendsto (fun t ↦ -α * (Real.log c - Real.log (e (c * t) / e t)))
          atTop (𝓝 (-α * Real.log c)) := by
        simpa using (tendsto_const_nhds.sub hlog_r).const_mul (-α)
      refine hlin.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have heq := hlog_eq t ht; field_simp [hα.ne'] at heq; linarith
    have hexp_lim : Tendsto (fun t ↦ Real.exp (-(e (c * t) - e t))) atTop (𝓝 (c ^ (-α))) := by
      rw [Real.rpow_def_of_pos hc, mul_comm (Real.log c) (-α)]
      exact Real.continuous_exp.continuousAt.tendsto.comp hdiff_lim
    refine hexp_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hct : 0 < c * t := mul_pos hc ht
    rw [cdf_hillHorrorMeasure_eq hα t, cdf_hillHorrorMeasure_eq hα (c * t),
      ite_eq_right (not_le.mpr ht), ite_eq_right (not_le.mpr hct), sub_sub_cancel, sub_sub_cancel,
      ← Real.exp_sub]
    dsimp [e]; congr 1; ring

/-- For `α > 0`, the right survival function `t ↦ 1 - cdf (h1Measure α) t` of the $H_1(\alpha)$
$p$-max-stable distribution is slowly varying at infinity. -/
theorem isSlowlyVarying_one_sub_cdf_h1Measure {α : ℝ} (hα : 0 < α) :
    IsSlowlyVarying (fun t ↦ 1 - cdf (h1Measure α) t) := by
  rw [← isRegularlyVarying_zero_iff]
  have hrv : IsRegularlyVarying (fun t : ℝ ↦ (Real.log t) ^ (-α)) 0 :=
    (isSlowlyVarying_log.rpow_const (-α)).isRegularlyVarying
  refine isRegularlyVarying_of_tendsto_div hrv ?_
  have hu_lim : Tendsto (fun t : ℝ ↦ (Real.log t) ^ (-α)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(tendsto_rpow_neg_atTop hα).comp Real.tendsto_log_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact (Real.rpow_pos_of_pos (Real.log_pos ht) (-α)).ne'
  refine (tendsto_one_sub_exp_neg_div_nhdsNE_zero.comp hu_lim).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  dsimp only [Function.comp_def]
  rw [cdf_h1Measure_eq hα t, ite_eq_right (not_le.mpr ht)]

/-- For `α > 0` and `β > 0`, the right survival function `t ↦ 1 - cdf (h1Measure α) t` is not
regularly varying of index `-β`. -/
theorem not_isRegularlyVarying_neg_one_sub_cdf_h1Measure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ¬ IsRegularlyVarying (fun t ↦ 1 - cdf (h1Measure α) t) (-β) := by
  intro hrv
  linarith [((isSlowlyVarying_one_sub_cdf_h1Measure hα).isRegularlyVarying).index_unique hrv]

end RegularVariation

/-! ### 2. Sample Relative Frequency and Quartile Tail-Index Estimators -/

section Estimators

/-- Sample relative frequency $\hat{p}_R(p, n) = n_R(p, n) / n$ of right $p$-outside values among
the first `n` observations of `x`. -/
def empiricalRightOutsideProb (x : ℕ → ℝ) (p : ℝ) (n : ℕ) : ℝ :=
  (rightOutsideCount x p n : ℝ) / (n : ℝ)

/-- Unfolding identity for `Papers.arxiv_1902_03810.empiricalRightOutsideProb`. -/
theorem empiricalRightOutsideProb_def (x : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    empiricalRightOutsideProb x p n = (rightOutsideCount x p n : ℝ) / (n : ℝ) := by rfl

/-- Quartile spread representation of the empirical right fence at `p = 1 / 4`:
`empiricalRightFence x n (1 / 4) = F_n^\leftarrow(3 / 4) + 3 (F_n^\leftarrow(3 / 4) -
F_n^\leftarrow(1 / 4))`. -/
theorem empiricalRightFence_one_fourth (x : ℕ → ℝ) (n : ℕ) :
    empiricalRightFence x n (1 / 4) =
      empiricalQuantile x n (3 / 4) +
        3 * (empiricalQuantile x n (3 / 4) - empiricalQuantile x n (1 / 4)) := by
  rw [empiricalRightFence_eq_add_spread x n (by norm_num : (1 / 4 : ℝ) ≠ 0),
    show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
    show (3 / 4 : ℝ) / (1 / 4) = 3 by norm_num]

/-- Distribution-sensitive quartile tail-index estimator $\hat{\alpha}_{\mathrm{Par}, n}$ for the
Pareto distribution. -/
def paretoTailEstimator (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  -Real.log (empiricalRightOutsideProb x (1 / 4) n) /
    Real.log (empiricalQuantile x n (3 / 4) +
      3 * (empiricalQuantile x n (3 / 4) - empiricalQuantile x n (1 / 4)))

/-- Unfolding identity for `Papers.arxiv_1902_03810.paretoTailEstimator`. -/
theorem paretoTailEstimator_def (x : ℕ → ℝ) (n : ℕ) :
    paretoTailEstimator x n =
      -Real.log (empiricalRightOutsideProb x (1 / 4) n) /
        Real.log (empiricalQuantile x n (3 / 4) +
          3 * (empiricalQuantile x n (3 / 4) - empiricalQuantile x n (1 / 4))) := by rfl

/-- Representation of `paretoTailEstimator` in terms of `empiricalRightFence x n (1 / 4)`. -/
theorem paretoTailEstimator_eq_empiricalRightFence (x : ℕ → ℝ) (n : ℕ) :
    paretoTailEstimator x n =
      -Real.log (empiricalRightOutsideProb x (1 / 4) n) /
        Real.log (empiricalRightFence x n (1 / 4)) := by
  rw [paretoTailEstimator_def, ← empiricalRightFence_one_fourth]

/-- Distribution-sensitive quartile tail-index estimator $\hat{\alpha}_{\mathrm{Fr}, n}$ for the
Fréchet distribution. -/
def frechetTailEstimator (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  -Real.log (-Real.log (1 - empiricalRightOutsideProb x (1 / 4) n)) /
    Real.log (empiricalQuantile x n (3 / 4) +
      3 * (empiricalQuantile x n (3 / 4) - empiricalQuantile x n (1 / 4)))

/-- Unfolding identity for `Papers.arxiv_1902_03810.frechetTailEstimator`. -/
theorem frechetTailEstimator_def (x : ℕ → ℝ) (n : ℕ) :
    frechetTailEstimator x n =
      -Real.log (-Real.log (1 - empiricalRightOutsideProb x (1 / 4) n)) /
        Real.log (empiricalQuantile x n (3 / 4) +
          3 * (empiricalQuantile x n (3 / 4) - empiricalQuantile x n (1 / 4))) := by rfl

/-- Representation of `frechetTailEstimator` in terms of `empiricalRightFence x n (1 / 4)`. -/
theorem frechetTailEstimator_eq_empiricalRightFence (x : ℕ → ℝ) (n : ℕ) :
    frechetTailEstimator x n =
      -Real.log (-Real.log (1 - empiricalRightOutsideProb x (1 / 4) n)) /
        Real.log (empiricalRightFence x n (1 / 4)) := by
  rw [frechetTailEstimator_def, ← empiricalRightFence_one_fourth]

/-- Distribution-sensitive quartile tail-index estimator $\hat{\alpha}_{\mathrm{HH}, n}$ for the
Hill-horror distribution. -/
def hillHorrorTailEstimator (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.log (empiricalRightOutsideProb x (1 / 4) n) /
    Real.log (-Real.log (empiricalRightOutsideProb x (1 / 4) n) /
      (empiricalQuantile x n (3 / 4) +
        3 * (empiricalQuantile x n (3 / 4) - empiricalQuantile x n (1 / 4))))

/-- Unfolding identity for `Papers.arxiv_1902_03810.hillHorrorTailEstimator`. -/
theorem hillHorrorTailEstimator_def (x : ℕ → ℝ) (n : ℕ) :
    hillHorrorTailEstimator x n =
      Real.log (empiricalRightOutsideProb x (1 / 4) n) /
        Real.log (-Real.log (empiricalRightOutsideProb x (1 / 4) n) /
          (empiricalQuantile x n (3 / 4) +
            3 * (empiricalQuantile x n (3 / 4) - empiricalQuantile x n (1 / 4)))) := by rfl

/-- Representation of `hillHorrorTailEstimator` in terms of `empiricalRightFence x n (1 / 4)`. -/
theorem hillHorrorTailEstimator_eq_empiricalRightFence (x : ℕ → ℝ) (n : ℕ) :
    hillHorrorTailEstimator x n =
      Real.log (empiricalRightOutsideProb x (1 / 4) n) /
        Real.log (-Real.log (empiricalRightOutsideProb x (1 / 4) n) /
          empiricalRightFence x n (1 / 4)) := by
  rw [hillHorrorTailEstimator_def, ← empiricalRightFence_one_fourth]

/-- Distribution-sensitive quartile tail-parameter estimator $\hat{\alpha}_{H_1, n}$ for the
$H_1(\alpha)$ $p$-max-stable distribution. -/
def h1TailEstimator (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  -Real.log (-Real.log (1 - empiricalRightOutsideProb x (1 / 4) n)) /
    Real.log (Real.log (empiricalQuantile x n (3 / 4) +
      3 * (empiricalQuantile x n (3 / 4) - empiricalQuantile x n (1 / 4))))

/-- Unfolding identity for `Papers.arxiv_1902_03810.h1TailEstimator`. -/
theorem h1TailEstimator_def (x : ℕ → ℝ) (n : ℕ) :
    h1TailEstimator x n =
      -Real.log (-Real.log (1 - empiricalRightOutsideProb x (1 / 4) n)) /
        Real.log (Real.log (empiricalQuantile x n (3 / 4) +
          3 * (empiricalQuantile x n (3 / 4) - empiricalQuantile x n (1 / 4)))) := by rfl

/-- Representation of `h1TailEstimator` in terms of `empiricalRightFence x n (1 / 4)`. -/
theorem h1TailEstimator_eq_empiricalRightFence (x : ℕ → ℝ) (n : ℕ) :
    h1TailEstimator x n =
      -Real.log (-Real.log (1 - empiricalRightOutsideProb x (1 / 4) n)) /
        Real.log (Real.log (empiricalRightFence x n (1 / 4))) := by
  rw [h1TailEstimator_def, ← empiricalRightFence_one_fourth]

/-- Distribution-sensitive quartile tail-index estimator $\hat{\alpha}_{\mathrm{LL}, n}$ for the
Log-logistic distribution. -/
def logLogisticTailEstimator (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.log (1 / empiricalRightOutsideProb x (1 / 4) n - 1) /
    Real.log (empiricalQuantile x n (3 / 4) +
      3 * (empiricalQuantile x n (3 / 4) - empiricalQuantile x n (1 / 4)))

/-- Unfolding identity for `Papers.arxiv_1902_03810.logLogisticTailEstimator`. -/
theorem logLogisticTailEstimator_def (x : ℕ → ℝ) (n : ℕ) :
    logLogisticTailEstimator x n =
      Real.log (1 / empiricalRightOutsideProb x (1 / 4) n - 1) /
        Real.log (empiricalQuantile x n (3 / 4) +
          3 * (empiricalQuantile x n (3 / 4) - empiricalQuantile x n (1 / 4))) := by rfl

/-- Representation of `logLogisticTailEstimator` in terms of `empiricalRightFence x n (1 / 4)`. -/
theorem logLogisticTailEstimator_eq_empiricalRightFence (x : ℕ → ℝ) (n : ℕ) :
    logLogisticTailEstimator x n =
      Real.log (1 / empiricalRightOutsideProb x (1 / 4) n - 1) /
        Real.log (empiricalRightFence x n (1 / 4)) := by
  rw [logLogisticTailEstimator_def, ← empiricalRightFence_one_fourth]

end Estimators

/-! ### 3. Exact Population Inversion and Strong Consistency Along $n = 4k - 1$ -/

section Consistency

private lemma tendsto_quartile_fence_and_outsideProb_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {c d : ℝ} (hcont : Continuous (cdf μ)) (hc_pos : 0 < c) (hd_pos : 0 < d)
    (hc : HasDerivAt (cdf μ) c (μ.quantile (1 / 4)))
    (hd : HasDerivAt (cdf μ) d (μ.quantile (3 / 4)))
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun k : ℕ ↦ empiricalRightFence (fun m ↦ X m ω) (4 * k - 1) (1 / 4))
        atTop (𝓝 (rightFence μ (1 / 4))) ∧
      Tendsto (fun k : ℕ ↦ empiricalRightOutsideProb (fun m ↦ X m ω) (1 / 4) (4 * k - 1))
        atTop (𝓝 (rightOutsideProb μ (1 / 4))) := by
  have h14 : (1 : ℝ) / (((3 : ℕ) : ℝ) + 1) = 1 / 4 := by norm_num
  have h34 : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) + 1) = 3 / 4 := by norm_num
  have hc' : HasDerivAt (cdf μ) c (μ.quantile (1 / (((3 : ℕ) : ℝ) + 1))) := by rwa [h14]
  have hd' : HasDerivAt (cdf μ) d (μ.quantile (((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) + 1))) := by
    rwa [h34]
  have hq₁ := upperQuantile_eq_quantile_of_hasDerivAt_cdf μ (by norm_num) (by norm_num) hc_pos hc'
  have hq₂ := upperQuantile_eq_quantile_of_hasDerivAt_cdf μ (by norm_num) (by norm_num) hd_pos hd'
  have hR := tendsto_empiricalRightFence_ae (s := 3) (by omega) hindep hlaw hq₁ hq₂
  have hp := tendsto_rightOutsideCount_div_ae (s := 3) (by omega) hcont hc_pos hd_pos hc' hd'
    hindep hlaw
  rw [h14] at hR hp
  filter_upwards [hR, hp] with ω hRω hpω using ⟨hRω, hpω⟩

private lemma tendsto_neg_log_neg_log_one_sub {f : ℕ → ℝ} {q : ℝ} (hq_mem : q ∈ Ioo (0 : ℝ) 1)
    (hf : Tendsto f atTop (𝓝 q)) :
    Tendsto (fun k ↦ -Real.log (-Real.log (1 - f k))) atTop
      (𝓝 (-Real.log (-Real.log (1 - q)))) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq_mem.2
  have hnlog : 0 < -Real.log (1 - q) := neg_pos.mpr (Real.log_neg h1q (by linarith [hq_mem.1]))
  exact ((((tendsto_const_nhds.sub hf).log h1q.ne').neg).log hnlog.ne').neg

private lemma quantile_three_fourths_le_rightFence (μ : Measure ℝ) :
    μ.quantile (3 / 4) ≤ rightFence μ (1 / 4) := by
  simpa [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num] using
    quantile_le_rightFence μ (p := 1 / 4) (by norm_num) (by norm_num)

/-! #### 3.1 Pareto Case -/

private lemma continuous_cdf_paretoMeasure {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    Continuous (cdf (paretoMeasure δ α)) := by
  let _ : IsProbabilityMeasure (paretoMeasure δ α) := isProbabilityMeasure_paretoMeasure hδ hα
  have : NullSingletonClass (paretoMeasure δ α) := by
    rw [paretoMeasure_eq_withDensity_ofReal]; infer_instance
  exact Measure.continuous_cdf_of_noAtoms (paretoMeasure δ α)

private lemma hasDerivAt_cdf_paretoMeasure {δ α x : ℝ} (hδ : 0 < δ) (hα : 0 < α) (hx : δ < x) :
    ∃ c > 0, HasDerivAt (cdf (paretoMeasure δ α)) c x := by
  have hx_pos : 0 < x := hδ.trans hx
  refine ⟨α * δ ^ α * x ^ (-α - 1), by positivity, ?_⟩
  have heq : cdf (paretoMeasure δ α) =ᶠ[𝓝 x] fun y : ℝ ↦ 1 - δ ^ α * y ^ (-α) := by
    filter_upwards [Ioi_mem_nhds hx] with y (hy : δ < y)
    rw [cdf_paretoMeasure_eq hδ hα y, ite_eq_right (not_lt.mpr hy.le),
      Real.div_rpow hδ.le (hδ.trans hy).le, div_eq_mul_inv, ← Real.rpow_neg (hδ.trans hy).le]
  have h1 :=
    (Real.hasDerivAt_rpow_const (x := x) (p := -α) (Or.inl hx_pos.ne')).const_mul (δ ^ α)
  exact (((hasDerivAt_const x (1 : ℝ)).sub h1).congr_deriv (by ring)).congr_of_eventuallyEq heq

private lemma lt_quantile_paretoMeasure {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) (u : ℝ)
    (hu : u ∈ Ioo (0 : ℝ) 1) : δ < (paretoMeasure δ α).quantile u := by
  rw [quantile_paretoMeasure hδ hα hu]
  have h1u : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hgt1 : 1 < (1 - u) ^ (-1 / α) := (Real.one_lt_rpow_iff_of_pos h1u.1).mpr
    (Or.inr ⟨h1u.2, div_neg_of_neg_of_pos (by norm_num) hα⟩)
  nlinarith

/-- Population right-fence bound, outside-probability equation, and exact parameter inversion for
`paretoMeasure δ α` (`δ, α > 0`) at `p = 1 / 4`. -/
theorem paretoMeasure_quarter_population {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α) :
    δ < rightFence (paretoMeasure δ α) (1 / 4) ∧
      0 < rightOutsideProb (paretoMeasure δ α) (1 / 4) ∧
      rightOutsideProb (paretoMeasure δ α) (1 / 4) =
        (δ / rightFence (paretoMeasure δ α) (1 / 4)) ^ α ∧
      -Real.log (rightOutsideProb (paretoMeasure δ α) (1 / 4)) =
        α * (Real.log (rightFence (paretoMeasure δ α) (1 / 4)) - Real.log δ) := by
  let _ : IsProbabilityMeasure (paretoMeasure δ α) := isProbabilityMeasure_paretoMeasure hδ hα
  set R := rightFence (paretoMeasure δ α) (1 / 4)
  have hR_gt : δ < R :=
    (lt_quantile_paretoMeasure hδ hα (3 / 4) ⟨by norm_num, by norm_num⟩).trans_le
      (quantile_three_fourths_le_rightFence _)
  have hR_pos : 0 < R := hδ.trans hR_gt
  have hq_eq : rightOutsideProb (paretoMeasure δ α) (1 / 4) = (δ / R) ^ α := by
    rw [rightOutsideProb_eq_one_sub_cdf, cdf_paretoMeasure_eq hδ hα R,
      ite_eq_right (not_lt.mpr hR_gt.le), sub_sub_cancel]
  have hq_pos : 0 < rightOutsideProb (paretoMeasure δ α) (1 / 4) :=
    hq_eq ▸ Real.rpow_pos_of_pos (div_pos hδ hR_pos) α
  refine ⟨hR_gt, hq_pos, hq_eq, ?_⟩
  rw [hq_eq, Real.log_rpow (div_pos hδ hR_pos), Real.log_div hδ.ne' hR_pos.ne']; ring

/-- For `paretoMeasure 1 α` (`α > 0`), `1 < rightFence (paretoMeasure 1 α) (1 / 4)`,
`0 < rightOutsideProb (paretoMeasure 1 α) (1 / 4)`, and the population Pareto quartile formula
recovers `α` identically. -/
theorem paretoTailEstimator_population {α : ℝ} (hα : 0 < α) :
    1 < rightFence (paretoMeasure 1 α) (1 / 4) ∧
      0 < rightOutsideProb (paretoMeasure 1 α) (1 / 4) ∧
      -Real.log (rightOutsideProb (paretoMeasure 1 α) (1 / 4)) /
        Real.log (rightFence (paretoMeasure 1 α) (1 / 4)) = α := by
  obtain ⟨hR, hq, _, hlog⟩ := paretoMeasure_quarter_population one_pos hα
  refine ⟨hR, hq, ?_⟩
  rw [hlog, Real.log_one, sub_zero, mul_div_cancel_right₀ α (Real.log_pos hR).ne']

/-- General-scale strong consistency of `paretoTailEstimator` along `n = 4 * k - 1` for an i.i.d.
sequence with law `paretoMeasure δ α` (`δ, α > 0`) whenever
`rightFence (paretoMeasure δ α) (1 / 4) ≠ 1`. -/
theorem tendsto_paretoTailEstimator_scale_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {δ α : ℝ}
    (hδ : 0 < δ) (hα : 0 < α) (hR_ne : rightFence (paretoMeasure δ α) (1 / 4) ≠ 1)
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) (paretoMeasure δ α) P) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ paretoTailEstimator (fun m ↦ X m ω) (4 * k - 1))
      atTop (𝓝 (α * (Real.log (rightFence (paretoMeasure δ α) (1 / 4)) - Real.log δ) /
        Real.log (rightFence (paretoMeasure δ α) (1 / 4)))) := by
  let _ : IsProbabilityMeasure (paretoMeasure δ α) := isProbabilityMeasure_paretoMeasure hδ hα
  obtain ⟨c, hc_pos, hc⟩ := hasDerivAt_cdf_paretoMeasure hδ hα
    (lt_quantile_paretoMeasure hδ hα (1 / 4) ⟨by norm_num, by norm_num⟩)
  obtain ⟨d, hd_pos, hd⟩ := hasDerivAt_cdf_paretoMeasure hδ hα
    (lt_quantile_paretoMeasure hδ hα (3 / 4) ⟨by norm_num, by norm_num⟩)
  obtain ⟨hR_gt, hq_pos, _, hlog⟩ := paretoMeasure_quarter_population hδ hα
  have hR_pos : 0 < rightFence (paretoMeasure δ α) (1 / 4) := hδ.trans hR_gt
  filter_upwards [tendsto_quartile_fence_and_outsideProb_ae
      (continuous_cdf_paretoMeasure hδ hα) hc_pos hd_pos hc hd hindep hlaw] with ω ⟨hRω, hqω⟩
  rw [← hlog]; simp_rw [paretoTailEstimator_eq_empiricalRightFence]
  exact ((hqω.log hq_pos.ne').neg).div (hRω.log hR_pos.ne')
    (Real.log_ne_zero_of_pos_of_ne_one hR_pos hR_ne)

/-- Strong consistency of `paretoTailEstimator` along `n = 4 * k - 1` for an i.i.d. sequence with
unit-scale law `paretoMeasure 1 α` (`α > 0`). -/
theorem tendsto_paretoTailEstimator_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) (paretoMeasure 1 α) P) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ paretoTailEstimator (fun m ↦ X m ω) (4 * k - 1))
      atTop (𝓝 α) := by
  obtain ⟨hR, _, _⟩ := paretoTailEstimator_population hα
  have hlim := tendsto_paretoTailEstimator_scale_ae one_pos hα hR.ne' hindep hlaw
  rwa [Real.log_one, sub_zero, mul_div_cancel_right₀ α (Real.log_pos hR).ne'] at hlim

/-! #### 3.2 Fréchet Case -/

private lemma hasDerivAt_cdf_frechetScaleMeasure {α s x : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hx : 0 < x) :
    ∃ c > 0, HasDerivAt (cdf (frechetScaleMeasure α s)) c x := by
  set c := Real.exp (-(s ^ α * x ^ (-α))) * (α * s ^ α * x ^ (-α - 1))
  refine ⟨c, by positivity, ?_⟩
  have heq : cdf (frechetScaleMeasure α s) =ᶠ[𝓝 x]
      fun y : ℝ ↦ Real.exp (-(s ^ α * y ^ (-α))) := by
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    rw [cdf_frechetScaleMeasure_of_pos hα hs hy, Real.div_rpow hy.le hs.le,
      Real.rpow_neg hs.le, div_inv_eq_mul, mul_comm]
  have hd_pow := ((Real.hasDerivAt_rpow_const (x := x) (p := -α) (Or.inl hx.ne')).const_mul
    (s ^ α)).neg
  have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (-(s ^ α * y ^ (-α)))) c x :=
    hd_pow.exp.congr_deriv (by dsimp [c]; ring)
  exact hd.congr_of_eventuallyEq heq

private lemma one_lt_quantile_frechetScaleMeasure_three_fourths {α : ℝ} (hα : 0 < α) :
    1 < (frechetScaleMeasure α 1).quantile (3 / 4) := by
  rw [quantile_frechetScaleMeasure hα one_pos ⟨by norm_num, by norm_num⟩, one_mul,
    show -Real.log (3 / 4 : ℝ) = Real.log (4 / 3) by
      rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]]
  have hl_lt1 : Real.log (4 / 3 : ℝ) < 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  exact (Real.one_lt_rpow_iff_of_pos (Real.log_pos (by norm_num))).mpr
    (Or.inr ⟨hl_lt1, div_neg_of_neg_of_pos (by norm_num) hα⟩)

/-- For `frechetScaleMeasure α 1` (`α > 0`), `1 < rightFence (frechetScaleMeasure α 1) (1 / 4)`,
`rightOutsideProb (frechetScaleMeasure α 1) (1 / 4) ∈ (0, 1)`, and the population Fréchet quartile
formula recovers `α` identically. -/
theorem frechetTailEstimator_population {α : ℝ} (hα : 0 < α) :
    1 < rightFence (frechetScaleMeasure α 1) (1 / 4) ∧
      rightOutsideProb (frechetScaleMeasure α 1) (1 / 4) ∈ Ioo 0 1 ∧
      -Real.log (-Real.log (1 - rightOutsideProb (frechetScaleMeasure α 1) (1 / 4))) /
        Real.log (rightFence (frechetScaleMeasure α 1) (1 / 4)) = α := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α 1) :=
    isProbabilityMeasure_frechetScaleMeasure hα one_pos
  set R := rightFence (frechetScaleMeasure α 1) (1 / 4)
  have hR : 1 < R :=
    (one_lt_quantile_frechetScaleMeasure_three_fourths hα).trans_le
      (quantile_three_fourths_le_rightFence _)
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hpow_pos : 0 < R ^ (-α) := Real.rpow_pos_of_pos hR_pos (-α)
  have hq_eq : rightOutsideProb (frechetScaleMeasure α 1) (1 / 4) =
      1 - Real.exp (-R ^ (-α)) := by
    rw [rightOutsideProb_eq_one_sub_cdf, cdf_frechetScaleMeasure_of_pos hα one_pos hR_pos, div_one]
  have hq_mem : rightOutsideProb (frechetScaleMeasure α 1) (1 / 4) ∈ Ioo 0 1 := by
    rw [hq_eq]
    exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpow_pos)),
      by linarith [Real.exp_pos (-R ^ (-α))]⟩
  refine ⟨hR, hq_mem, ?_⟩
  rw [hq_eq, sub_sub_cancel, Real.log_exp, neg_neg, Real.log_rpow hR_pos]
  field_simp [(Real.log_pos hR).ne']

/-- Strong consistency of `frechetTailEstimator` along `n = 4 * k - 1` for an i.i.d. sequence with
law `frechetScaleMeasure α 1` (`α > 0`). -/
theorem tendsto_frechetTailEstimator_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) (frechetScaleMeasure α 1) P) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ frechetTailEstimator (fun m ↦ X m ω) (4 * k - 1))
      atTop (𝓝 α) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure α 1) :=
    isProbabilityMeasure_frechetScaleMeasure hα one_pos
  have hq1_pos : 0 < (frechetScaleMeasure α 1).quantile (1 / 4) := by
    rw [quantile_frechetScaleMeasure hα one_pos ⟨by norm_num, by norm_num⟩]
    exact mul_pos one_pos
      (Real.rpow_pos_of_pos (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))) _)
  obtain ⟨c, hc_pos, hc⟩ := hasDerivAt_cdf_frechetScaleMeasure hα one_pos hq1_pos
  obtain ⟨d, hd_pos, hd⟩ := hasDerivAt_cdf_frechetScaleMeasure hα one_pos
    (zero_lt_one.trans (one_lt_quantile_frechetScaleMeasure_three_fourths hα))
  obtain ⟨hR, hq_mem, hinv⟩ := frechetTailEstimator_population hα
  filter_upwards [tendsto_quartile_fence_and_outsideProb_ae
      (continuous_cdf_frechetScaleMeasure hα one_pos) hc_pos hd_pos hc hd hindep hlaw]
    with ω ⟨hRω, hqω⟩
  rw [← hinv]; simp_rw [frechetTailEstimator_eq_empiricalRightFence]
  exact (tendsto_neg_log_neg_log_one_sub hq_mem hqω).div
    (hRω.log (zero_lt_one.trans hR).ne') (Real.log_pos hR).ne'

/-! #### 3.3 Hill-Horror Case -/

private lemma hasDerivAt_cdf_hillHorrorMeasure {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    ∃ c > 0, HasDerivAt (cdf (hillHorrorMeasure α)) c x := by
  let e := hillHorrorInv α x
  let d := (1 + e / α) * Real.exp (e / α)
  have he_pos : 0 < e := hillHorrorInv_pos hα hx
  have hd_pos : 0 < d := by dsimp [d]; positivity
  refine ⟨Real.exp (-e) * d⁻¹, by positivity, ?_⟩
  have heq : cdf (hillHorrorMeasure α) =ᶠ[𝓝 x]
      fun y : ℝ ↦ 1 - Real.exp (-hillHorrorInv α y) := by
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    rw [cdf_hillHorrorMeasure_eq hα y, ite_eq_right (not_le.mpr hy)]
  have hd_tot : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-hillHorrorInv α y))
      (Real.exp (-e) * d⁻¹) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_hillHorrorInv hα hx).neg.exp)).congr_deriv
      (by dsimp [e, d]; ring)
  exact hd_tot.congr_of_eventuallyEq heq

/-- For `hillHorrorMeasure α` (`α > 0`), `rightOutsideProb (hillHorrorMeasure α) (1 / 4) ∈ (0, 1)`,
`-log (rightOutsideProb (hillHorrorMeasure α) (1 / 4)) < rightFence (hillHorrorMeasure α) (1 / 4)`,
and the population Hill-horror quartile formula recovers `α` identically. -/
theorem hillHorrorTailEstimator_population {α : ℝ} (hα : 0 < α) :
    rightOutsideProb (hillHorrorMeasure α) (1 / 4) ∈ Ioo 0 1 ∧
      -Real.log (rightOutsideProb (hillHorrorMeasure α) (1 / 4)) <
        rightFence (hillHorrorMeasure α) (1 / 4) ∧
      Real.log (rightOutsideProb (hillHorrorMeasure α) (1 / 4)) /
        Real.log (-Real.log (rightOutsideProb (hillHorrorMeasure α) (1 / 4)) /
          rightFence (hillHorrorMeasure α) (1 / 4)) = α := by
  let _ : IsProbabilityMeasure (hillHorrorMeasure α) := isProbabilityMeasure_hillHorrorMeasure hα
  set R := rightFence (hillHorrorMeasure α) (1 / 4)
  have hq3_pos : 0 < (hillHorrorMeasure α).quantile (3 / 4) := by
    rw [quantile_hillHorrorMeasure hα ⟨by norm_num, by norm_num⟩]
    exact div_pos (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num)))
      (Real.rpow_pos_of_pos (by norm_num) _)
  have hR_pos : 0 < R := hq3_pos.trans_le (quantile_three_fourths_le_rightFence _)
  set e := hillHorrorInv α R
  have he_pos : 0 < e := hillHorrorInv_pos hα hR_pos
  have hm : e * Real.exp (e / α) = R := hillHorrorMap_hillHorrorInv hα hR_pos.le
  have hq_eq : rightOutsideProb (hillHorrorMeasure α) (1 / 4) = Real.exp (-e) := by
    rw [rightOutsideProb_eq_one_sub_cdf, cdf_hillHorrorMeasure_eq hα R,
      ite_eq_right (not_le.mpr hR_pos), sub_sub_cancel]
  have hq_mem : rightOutsideProb (hillHorrorMeasure α) (1 / 4) ∈ Ioo 0 1 := by
    rw [hq_eq]; exact ⟨Real.exp_pos (-e), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he_pos)⟩
  have hnlog : -Real.log (rightOutsideProb (hillHorrorMeasure α) (1 / 4)) = e := by
    rw [hq_eq, Real.log_exp, neg_neg]
  have he_lt_R : e < R := by nlinarith [hm, Real.one_lt_exp_iff.mpr (div_pos he_pos hα)]
  refine ⟨hq_mem, hnlog ▸ he_lt_R, ?_⟩
  have hdiv : e / R = Real.exp (-(e / α)) := by
    rw [Real.exp_neg]; field_simp [hR_pos.ne', (Real.exp_pos (e / α)).ne']; linarith [hm]
  rw [hnlog, hq_eq, Real.log_exp, hdiv, Real.log_exp]
  field_simp [he_pos.ne', hα.ne']

/-- Strong consistency of `hillHorrorTailEstimator` along `n = 4 * k - 1` for an i.i.d. sequence
with law `hillHorrorMeasure α` (`α > 0`). -/
theorem tendsto_hillHorrorTailEstimator_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) (hillHorrorMeasure α) P) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ hillHorrorTailEstimator (fun m ↦ X m ω) (4 * k - 1))
      atTop (𝓝 α) := by
  let _ : IsProbabilityMeasure (hillHorrorMeasure α) := isProbabilityMeasure_hillHorrorMeasure hα
  have hq_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < (hillHorrorMeasure α).quantile u := fun u hu ↦ by
    rw [quantile_hillHorrorMeasure hα hu]
    exact div_pos (neg_pos.mpr (Real.log_neg (by linarith [hu.2]) (by linarith [hu.1])))
      (Real.rpow_pos_of_pos (by linarith [hu.2]) _)
  obtain ⟨c, hc_pos, hc⟩ := hasDerivAt_cdf_hillHorrorMeasure hα
    (hq_pos (1 / 4) ⟨by norm_num, by norm_num⟩)
  obtain ⟨d, hd_pos, hd⟩ := hasDerivAt_cdf_hillHorrorMeasure hα
    (hq_pos (3 / 4) ⟨by norm_num, by norm_num⟩)
  obtain ⟨hq_mem, hnlog_lt, hinv⟩ := hillHorrorTailEstimator_population hα
  set q := rightOutsideProb (hillHorrorMeasure α) (1 / 4)
  set R := rightFence (hillHorrorMeasure α) (1 / 4)
  have hnlog_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq_mem.1 hq_mem.2)
  have hR_pos : 0 < R := hnlog_pos.trans hnlog_lt
  have hratio_pos : 0 < -Real.log q / R := div_pos hnlog_pos hR_pos
  have hden_neg : Real.log (-Real.log q / R) < 0 :=
    Real.log_neg hratio_pos ((div_lt_one hR_pos).mpr hnlog_lt)
  filter_upwards [tendsto_quartile_fence_and_outsideProb_ae
      (continuous_cdf_hillHorrorMeasure hα) hc_pos hd_pos hc hd hindep hlaw] with ω ⟨hRω, hqω⟩
  rw [← hinv]; simp_rw [hillHorrorTailEstimator_eq_empiricalRightFence]
  exact (hqω.log hq_mem.1.ne').div
    ((((hqω.log hq_mem.1.ne').neg).div hRω hR_pos.ne').log hratio_pos.ne') hden_neg.ne

/-! #### 3.4 $H_1$ $p$-Max-Stable Case -/

private lemma hasDerivAt_cdf_h1Measure {α x : ℝ} (hα : 0 < α) (hx : 1 < x) :
    ∃ c > 0, HasDerivAt (cdf (h1Measure α)) c x := by
  have hx_pos : 0 < x := zero_lt_one.trans hx
  obtain ⟨b, hb_pos, hb⟩ := hasDerivAt_cdf_frechetScaleMeasure hα one_pos (Real.log_pos hx)
  refine ⟨b * x⁻¹, by positivity, ?_⟩
  have heq : cdf (h1Measure α) =ᶠ[𝓝 x]
      fun y : ℝ ↦ cdf (frechetScaleMeasure α 1) (Real.log y) := by
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 1 < y)
    rw [cdf_h1Measure_eq hα y, ite_eq_right (not_le.mpr hy),
      cdf_frechetScaleMeasure_of_pos hα one_pos (Real.log_pos hy), div_one]
  exact (hb.comp x (Real.hasDerivAt_log hx_pos.ne')).congr_of_eventuallyEq heq

/-- For `h1Measure α` (`α > 0`), `Real.exp 1 < rightFence (h1Measure α) (1 / 4)`,
`rightOutsideProb (h1Measure α) (1 / 4) =
  1 - exp (-(log (rightFence (h1Measure α) (1 / 4))) ^ (-α))`,
`rightOutsideProb (h1Measure α) (1 / 4) ∈ (0, 1)`, and the population $H_1$ quartile formula
recovers `α` identically. -/
theorem h1TailEstimator_population {α : ℝ} (hα : 0 < α) :
    Real.exp 1 < rightFence (h1Measure α) (1 / 4) ∧
      rightOutsideProb (h1Measure α) (1 / 4) =
        1 - Real.exp (-(Real.log (rightFence (h1Measure α) (1 / 4))) ^ (-α)) ∧
      rightOutsideProb (h1Measure α) (1 / 4) ∈ Ioo 0 1 ∧
      -Real.log (-Real.log (1 - rightOutsideProb (h1Measure α) (1 / 4))) /
        Real.log (Real.log (rightFence (h1Measure α) (1 / 4))) = α := by
  let _ : IsProbabilityMeasure (h1Measure α) := isProbabilityMeasure_h1Measure hα
  set R := rightFence (h1Measure α) (1 / 4)
  have hq3_gt : Real.exp 1 < (h1Measure α).quantile (3 / 4) := by
    have hfr := one_lt_quantile_frechetScaleMeasure_three_fourths hα
    rw [quantile_frechetScaleMeasure hα one_pos ⟨by norm_num, by norm_num⟩, one_mul] at hfr
    rw [quantile_h1Measure hα ⟨by norm_num, by norm_num⟩]
    exact Real.exp_lt_exp.mpr hfr
  have hR_gt_e : Real.exp 1 < R := hq3_gt.trans_le (quantile_three_fourths_le_rightFence _)
  have hR_gt1 : 1 < R := (Real.one_lt_exp_iff.mpr zero_lt_one).trans hR_gt_e
  have hlogR_gt1 : 1 < Real.log R := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hR_gt_e
  have hlogR_pos : 0 < Real.log R := zero_lt_one.trans hlogR_gt1
  have hq_eq : rightOutsideProb (h1Measure α) (1 / 4) =
      1 - Real.exp (-(Real.log R) ^ (-α)) := by
    rw [rightOutsideProb_eq_one_sub_cdf, cdf_h1Measure_eq hα R, ite_eq_right (not_le.mpr hR_gt1)]
  have hpow_pos : 0 < (Real.log R) ^ (-α) := Real.rpow_pos_of_pos hlogR_pos (-α)
  have hq_mem : rightOutsideProb (h1Measure α) (1 / 4) ∈ Ioo 0 1 := by
    rw [hq_eq]
    exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpow_pos)),
      by linarith [Real.exp_pos (-(Real.log R) ^ (-α))]⟩
  refine ⟨hR_gt_e, hq_eq, hq_mem, ?_⟩
  rw [hq_eq, sub_sub_cancel, Real.log_exp, neg_neg, Real.log_rpow hlogR_pos]
  field_simp [(Real.log_pos hlogR_gt1).ne']

/-- Strong consistency of `h1TailEstimator` along `n = 4 * k - 1` for an i.i.d. sequence with law
`h1Measure α` (`α > 0`). -/
theorem tendsto_h1TailEstimator_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) (h1Measure α) P) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ h1TailEstimator (fun m ↦ X m ω) (4 * k - 1))
      atTop (𝓝 α) := by
  let _ : IsProbabilityMeasure (h1Measure α) := isProbabilityMeasure_h1Measure hα
  have hq_gt1 : ∀ u ∈ Ioo (0 : ℝ) 1, 1 < (h1Measure α).quantile u := fun u hu ↦ by
    rw [quantile_h1Measure hα hu, Real.one_lt_exp_iff]
    exact Real.rpow_pos_of_pos (neg_pos.mpr (Real.log_neg hu.1 hu.2)) _
  obtain ⟨c, hc_pos, hc⟩ := hasDerivAt_cdf_h1Measure hα (hq_gt1 (1 / 4) ⟨by norm_num, by norm_num⟩)
  obtain ⟨d, hd_pos, hd⟩ := hasDerivAt_cdf_h1Measure hα (hq_gt1 (3 / 4) ⟨by norm_num, by norm_num⟩)
  obtain ⟨hR_gt_e, _, hq_mem, hinv⟩ := h1TailEstimator_population hα
  set R := rightFence (h1Measure α) (1 / 4)
  have hR_pos : 0 < R := (Real.exp_pos 1).trans hR_gt_e
  have hlogR_gt1 : 1 < Real.log R := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hR_gt_e
  filter_upwards [tendsto_quartile_fence_and_outsideProb_ae
      (continuous_cdf_h1Measure hα) hc_pos hd_pos hc hd hindep hlaw] with ω ⟨hRω, hqω⟩
  rw [← hinv]; simp_rw [h1TailEstimator_eq_empiricalRightFence]
  exact (tendsto_neg_log_neg_log_one_sub hq_mem hqω).div
    ((hRω.log hR_pos.ne').log (zero_lt_one.trans hlogR_gt1).ne') (Real.log_pos hlogR_gt1).ne'

/-! #### 3.5 Log-Logistic Case -/

private lemma hasDerivAt_cdf_logLogisticMeasure {σ α x : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hx : 0 < x) :
    ∃ c > 0, HasDerivAt (cdf (logLogisticMeasure σ α)) c x := by
  let g : ℝ → ℝ := fun y ↦ 1 + σ ^ α * y ^ (-α)
  have hg_pos : 0 < g x := by dsimp [g]; positivity
  set c := (α * σ ^ α * x ^ (-α - 1)) / (g x) ^ 2
  refine ⟨c, by positivity, ?_⟩
  have heq : cdf (logLogisticMeasure σ α) =ᶠ[𝓝 x] fun y : ℝ ↦ (g y)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    rw [cdf_logLogisticMeasure_eq hσ hα y, ite_eq_right (not_le.mpr hy),
      Real.div_rpow hy.le hσ.le, Real.rpow_neg hσ.le, div_inv_eq_mul, mul_comm]
  have hd_g : HasDerivAt g (-(α * σ ^ α * x ^ (-α - 1))) x := by
    have h1 := (Real.hasDerivAt_rpow_const (x := x) (p := -α) (Or.inl hx.ne')).const_mul (σ ^ α)
    exact ((hasDerivAt_const x (1 : ℝ)).add h1).congr_deriv (by ring)
  have hd : HasDerivAt (fun y : ℝ ↦ (g y)⁻¹) c x :=
    (hd_g.inv hg_pos.ne').congr_deriv (by dsimp [c]; ring)
  exact hd.congr_of_eventuallyEq heq

/-- For `logLogisticMeasure 1 α` (`α > 0`), `1 < rightFence (logLogisticMeasure 1 α) (1 / 4)`,
`rightOutsideProb (logLogisticMeasure 1 α) (1 / 4) =
  1 / (1 + (rightFence (logLogisticMeasure 1 α) (1 / 4)) ^ α)`,
`rightOutsideProb (logLogisticMeasure 1 α) (1 / 4) ∈ (0, 1)`, and the population Log-logistic
quartile formula recovers `α` identically. -/
theorem logLogisticTailEstimator_population {α : ℝ} (hα : 0 < α) :
    1 < rightFence (logLogisticMeasure 1 α) (1 / 4) ∧
      rightOutsideProb (logLogisticMeasure 1 α) (1 / 4) =
        1 / (1 + (rightFence (logLogisticMeasure 1 α) (1 / 4)) ^ α) ∧
      rightOutsideProb (logLogisticMeasure 1 α) (1 / 4) ∈ Ioo 0 1 ∧
      Real.log (1 / rightOutsideProb (logLogisticMeasure 1 α) (1 / 4) - 1) /
        Real.log (rightFence (logLogisticMeasure 1 α) (1 / 4)) = α := by
  let _ : IsProbabilityMeasure (logLogisticMeasure 1 α) :=
    isProbabilityMeasure_logLogisticMeasure one_pos hα
  set R := rightFence (logLogisticMeasure 1 α) (1 / 4)
  have hq3_gt1 : 1 < (logLogisticMeasure 1 α).quantile (3 / 4) := by
    rw [quantile_logLogisticMeasure one_pos hα ⟨by norm_num, by norm_num⟩, one_mul,
      show (3 / 4 : ℝ) / (1 - 3 / 4) = 3 by norm_num]
    exact Real.one_lt_rpow (by norm_num) (inv_pos.mpr hα)
  have hR : 1 < R := hq3_gt1.trans_le (quantile_three_fourths_le_rightFence _)
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hq_eq : rightOutsideProb (logLogisticMeasure 1 α) (1 / 4) = 1 / (1 + R ^ α) := by
    rw [rightOutsideProb_eq_one_sub_cdf, one_sub_cdf_logLogisticMeasure one_pos hα hR_pos.le,
      div_one, one_div]
  have hq_mem : rightOutsideProb (logLogisticMeasure 1 α) (1 / 4) ∈ Ioo 0 1 := by
    rw [hq_eq]
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr
      (by linarith [Real.rpow_pos_of_pos hR_pos α])⟩
  refine ⟨hR, hq_eq, hq_mem, ?_⟩
  have hodds : 1 / rightOutsideProb (logLogisticMeasure 1 α) (1 / 4) - 1 = R ^ α := by
    rw [hq_eq, one_div_one_div, add_sub_cancel_left]
  rw [hodds, Real.log_rpow hR_pos, mul_div_cancel_right₀ α (Real.log_pos hR).ne']

/-- Strong consistency of `logLogisticTailEstimator` along `n = 4 * k - 1` for an i.i.d. sequence
with law `logLogisticMeasure 1 α` (`α > 0`). -/
theorem tendsto_logLogisticTailEstimator_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) (logLogisticMeasure 1 α) P) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ logLogisticTailEstimator (fun m ↦ X m ω) (4 * k - 1))
      atTop (𝓝 α) := by
  let _ : IsProbabilityMeasure (logLogisticMeasure 1 α) :=
    isProbabilityMeasure_logLogisticMeasure one_pos hα
  have hq_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < (logLogisticMeasure 1 α).quantile u := fun u hu ↦ by
    rw [quantile_logLogisticMeasure one_pos hα hu]
    exact mul_pos one_pos (Real.rpow_pos_of_pos (div_pos hu.1 (sub_pos.mpr hu.2)) _)
  obtain ⟨c, hc_pos, hc⟩ := hasDerivAt_cdf_logLogisticMeasure one_pos hα
    (hq_pos (1 / 4) ⟨by norm_num, by norm_num⟩)
  obtain ⟨d, hd_pos, hd⟩ := hasDerivAt_cdf_logLogisticMeasure one_pos hα
    (hq_pos (3 / 4) ⟨by norm_num, by norm_num⟩)
  obtain ⟨hR, _, hq_mem, hinv⟩ := logLogisticTailEstimator_population hα
  set q := rightOutsideProb (logLogisticMeasure 1 α) (1 / 4)
  set R := rightFence (logLogisticMeasure 1 α) (1 / 4)
  have hodds_pos : 0 < 1 / q - 1 := sub_pos.mpr ((one_lt_div hq_mem.1).mpr hq_mem.2)
  filter_upwards [tendsto_quartile_fence_and_outsideProb_ae
      (continuous_cdf_logLogisticMeasure one_pos hα) hc_pos hd_pos hc hd hindep hlaw]
    with ω ⟨hRω, hqω⟩
  rw [← hinv]; simp_rw [logLogisticTailEstimator_eq_empiricalRightFence]
  exact (((tendsto_const_nhds.div hqω hq_mem.1.ne').sub tendsto_const_nhds).log hodds_pos.ne').div
    (hRω.log (zero_lt_one.trans hR).ne') (Real.log_pos hR).ne'

end Consistency

/-! ### 4. Joint Intended-Domain Realization on $\mathrm{Pareto}(1, 2)^{\mathbb{N}}$ -/

section ConcreteNonVacuity

/-- Concrete end-to-end realization on `Measure.infinitePi (fun _ : ℕ ↦ paretoMeasure 1 2)`
jointly establishing regular variation of index `-2`, the closed-form quartile right fence
`8 - 2 * √3` and outside probability `3 / (4 * (4 * √3 - 3) ^ 2)`, and almost sure convergence
along `n = 4 * k - 1` of the empirical right fence, empirical right-outside relative frequency,
and `paretoTailEstimator` to `2`. -/
theorem paretoMeasure_one_two_infinitePi_realization :
    IsRegularlyVarying (fun t ↦ 1 - cdf (paretoMeasure 1 2) t) (-2) ∧
      rightFence (paretoMeasure 1 2) (1 / 4) = 8 - 2 * √3 ∧
      rightOutsideProb (paretoMeasure 1 2) (1 / 4) = 3 / (4 * (4 * √3 - 3) ^ 2) ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ paretoMeasure 1 2),
        Tendsto (fun k : ℕ ↦ empiricalRightFence ω (4 * k - 1) (1 / 4))
          atTop (𝓝 (8 - 2 * √3)) ∧
        Tendsto (fun k : ℕ ↦ empiricalRightOutsideProb ω (1 / 4) (4 * k - 1))
          atTop (𝓝 (3 / (4 * (4 * √3 - 3) ^ 2))) ∧
        Tendsto (fun k : ℕ ↦ paretoTailEstimator ω (4 * k - 1))
          atTop (𝓝 2) := by
  let μ := paretoMeasure 1 2
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure one_pos two_pos
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hq3 : μ.quantile (1 - 1 / 4) = 2 := by
    rw [quantile_paretoMeasure one_pos two_pos ⟨by norm_num, by norm_num⟩,
      show (1 : ℝ) - (1 - 1 / 4) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num,
      Real.inv_rpow (by norm_num), ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * (-1 / 2) = -1 by norm_num, Real.rpow_neg_one, inv_inv, one_mul]
  have hq1 : μ.quantile (1 / 4) = 2 / √3 := by
    rw [quantile_paretoMeasure one_pos two_pos ⟨by norm_num, by norm_num⟩, one_mul,
      show (1 : ℝ) - 1 / 4 = 3 / (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.div_rpow (by norm_num) (by norm_num), ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul (by norm_num), show ((2 : ℕ) : ℝ) * (-1 / 2) = -1 by norm_num,
      Real.rpow_neg_one, show (-1 : ℝ) / 2 = -(1 / 2) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_eq_rpow, div_inv_eq_mul,
      inv_mul_eq_div]
  have hR_val : rightFence μ (1 / 4) = 8 - 2 * √3 := by
    rw [rightFence_def, hq3, hq1]
    have hrt3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hrt3_ne : (√3 : ℝ) ≠ 0 := by positivity
    field_simp [hrt3_ne]; nlinarith [hrt3]
  have hq_val : rightOutsideProb μ (1 / 4) = 3 / (4 * (4 * √3 - 3) ^ 2) := by
    rw [rightOutsideProb_paretoMeasure_quarter one_pos two_pos,
      show (3 : ℝ) ^ (1 / (2 : ℝ)) = √3 by rw [Real.sqrt_eq_rpow], Real.rpow_two]
  have hindep : iIndepFun (fun (m : ℕ) (ω : ℕ → ℝ) ↦ ω m) P :=
    iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)
  have hlaw : ∀ m : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω m) μ P := fun m ↦
    ⟨(measurable_pi_apply m).aemeasurable,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) m).map_eq⟩
  obtain ⟨c, hc_pos, hc⟩ := hasDerivAt_cdf_paretoMeasure one_pos two_pos
    (lt_quantile_paretoMeasure one_pos two_pos (1 / 4) ⟨by norm_num, by norm_num⟩)
  obtain ⟨d, hd_pos, hd⟩ := hasDerivAt_cdf_paretoMeasure one_pos two_pos
    (lt_quantile_paretoMeasure one_pos two_pos (3 / 4) ⟨by norm_num, by norm_num⟩)
  refine ⟨isRegularlyVarying_one_sub_cdf_paretoMeasure one_pos two_pos, hR_val, hq_val, ?_⟩
  filter_upwards [tendsto_quartile_fence_and_outsideProb_ae
      (continuous_cdf_paretoMeasure one_pos two_pos) hc_pos hd_pos hc hd hindep hlaw,
      tendsto_paretoTailEstimator_ae two_pos hindep hlaw] with ω ⟨hRω, hqω⟩ hαω
  rw [hR_val] at hRω; rw [hq_val] at hqω; exact ⟨hRω, hqω, hαω⟩

end ConcreteNonVacuity

end Papers.arxiv_1902_03810
