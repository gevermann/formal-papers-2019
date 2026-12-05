module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidyn Kassymov, Michael Ruzhansky,
   Durvudkhan Suragan, "Reverse integral Hardy inequality on metric measure spaces",
   arXiv:1911.11187 (v1), https://arxiv.org/abs/1911.11187. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1911_11187.Defs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Reverse Hölder and Reverse Integral Minkowski Inequalities

Sound upstream integral inequalities and variational extremum identity from Section 2 of
Aidyn Kassymov, Michael Ruzhansky, and Durvudkhan Suragan, *Reverse integral Hardy inequality on
metric measure spaces*, `arXiv:1911.11187v1`.

## Main declarations

* `Papers.arxiv_1911_11187.ennreal_reverse_holder_lintegral`: extended-real reverse Hölder
  inequality for $p \in (0, 1)$ and $p' = p / (p - 1) < 0$.
* `Papers.arxiv_1911_11187.reverse_holder_real`: reverse Hölder inequality for non-negative
  real-valued measurable functions $f \in L^p(X, \mu)$ with $0 < \int_X g^{p'} \, d\mu < +\infty$.
* `Papers.arxiv_1911_11187.ennreal_reverse_minkowski_lintegral`: reverse integral Minkowski
  inequality for $q < 0$ on sigma-finite measure spaces.
* `Papers.arxiv_1911_11187.reverse_minkowski_metric`: reverse integral Minkowski inequality for
  $q < 0$ on sigma-finite Borel metric measure spaces and non-negative real-valued measurable
  kernels $F : X \times Y \to \mathbb{R}$.
* `Papers.arxiv_1911_11187.hardyLowerFactor_isLUB`: variational identity showing that
  $\alpha \mapsto (-\alpha p')^{-1/q} (1 + \alpha p')^{-1/p'}$ on $(0, -1/p')$ attains its
  least upper bound `hardyLowerFactor p q` at $\alpha_1 = -1 / (p' + q)$.

## Source correspondence

* Theorem 2.1, Eq. `(2.1)` (`main.tex:302-307`, citing Adams–Fournier
  Theorem 2.12): `ennreal_reverse_holder_lintegral`, `reverse_holder_real`, and
  `reverse_holder_real_nonvacuous`.
* Theorem 2.2, Eq. `(2.2)` (`main.tex:309-339`): `ennreal_reverse_minkowski_lintegral`,
  `reverse_minkowski_metric`, and `reverse_minkowski_metric_nonvacuous`.
* Variational optimization in Step 2 (`main.tex:469-490`, `main.tex:612`):
  `hardyLowerFactor_isLUB`.

Both reverse Hölder ($p \in (0, 1)$) and reverse integral Minkowski ($q < 0$, under the
extended-real convention $0^q = +\infty$ and $(+\infty)^q = 0$) hold unconditionally on
sigma-finite Borel metric measure spaces.
-/

public section

namespace Papers.arxiv_1911_11187

open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology

universe u v

private lemma ennreal_rpow_anti_of_nonpos {a b : ℝ≥0∞} {q : ℝ} (hq : q ≤ 0) (hab : a ≤ b) :
    b ^ q ≤ a ^ q := by
  have hnq : 0 ≤ -q := neg_nonneg.mpr hq
  have h1 : a ^ (-q) ≤ b ^ (-q) := ENNReal.rpow_le_rpow hab hnq
  have ha : a ^ q = (a ^ (-q))⁻¹ := by
    rw [← ENNReal.rpow_neg, neg_neg]
  have hb : b ^ q = (b ^ (-q))⁻¹ := by
    rw [← ENNReal.rpow_neg, neg_neg]
  rw [ha, hb]
  exact ENNReal.inv_le_inv.mpr h1

private lemma ennreal_rpow_lt_top_of_neg {a : ℝ≥0∞} {q : ℝ} (hq : q < 0) (ha0 : a ≠ 0) :
    a ^ q < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  rcases ENNReal.rpow_eq_top_iff.mp htop with ⟨ha, _⟩ | ⟨_, hqpos⟩
  · exact ha0 ha
  · linarith

/-- Extended-real reverse Hölder inequality on an arbitrary measure space: for $p \in (0, 1)$,
$p' = \frac{p}{p - 1} < 0$, and a.e.-measurable $f, g : X \to [0, +\infty]$ satisfying
$0 < \int_X g^{p'}\,d\mu < +\infty$,
$$\left(\int_X f^p\,d\mu\right)^{1/p} \left(\int_X g^{p'}\,d\mu\right)^{1/p'}
  \le \int_X f g\,d\mu.$$ -/
theorem ennreal_reverse_holder_lintegral {X : Type u} [MeasurableSpace X] (μ : Measure X)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {f g : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hg_pos : 0 < ∫⁻ x, g x ^ conjugateExponent p ∂μ)
    (hg_lt_top : ∫⁻ x, g x ^ conjugateExponent p ∂μ < ⊤) :
    (∫⁻ x, f x ^ p ∂μ) ^ (1 / p) *
      (∫⁻ x, g x ^ conjugateExponent p ∂μ) ^ (1 / conjugateExponent p) ≤
        ∫⁻ x, f x * g x ∂μ := by
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2
  have hp' : conjugateExponent p < 0 := conjugateExponent_neg hp0 hp1
  let fm : X → ℝ≥0∞ := hf.mk f
  let gm : X → ℝ≥0∞ := hg.mk g
  have hfm_meas : Measurable fm := hf.measurable_mk
  have hgm_meas : Measurable gm := hg.measurable_mk
  have hfm_ae : f =ᵐ[μ] fm := hf.ae_eq_mk
  have hgm_ae : g =ᵐ[μ] gm := hg.ae_eq_mk
  have hfp_eq : ∫⁻ x, f x ^ p ∂μ = ∫⁻ x, fm x ^ p ∂μ :=
    lintegral_congr_ae (hfm_ae.mono fun _ hx ↦ by simp [hx])
  have hgp'_eq : ∫⁻ x, g x ^ conjugateExponent p ∂μ = ∫⁻ x, gm x ^ conjugateExponent p ∂μ :=
    lintegral_congr_ae (hgm_ae.mono fun _ hx ↦ by simp [hx])
  have hfg_eq : ∫⁻ x, f x * g x ∂μ = ∫⁻ x, fm x * gm x ∂μ :=
    lintegral_congr_ae (hfm_ae.mp (hgm_ae.mono fun _ hxg hxf ↦ by simp [hxf, hxg]))
  rw [hfp_eq, hgp'_eq, hfg_eq]
  rw [hgp'_eq] at hg_pos hg_lt_top
  have hgm_ne_zero : ∀ᵐ x ∂μ, gm x ≠ 0 := by
    have hae := ae_lt_top (hgm_meas.pow_const (conjugateExponent p)) hg_lt_top.ne
    filter_upwards [hae] with x hx h0
    rw [h0, ENNReal.zero_rpow_of_neg hp'] at hx
    exact lt_irrefl ⊤ hx
  let E : Set X := {x | gm x = ⊤}
  have hE_meas : MeasurableSet E := hgm_meas (measurableSet_singleton ⊤)
  by_cases hE_pos : 0 < ∫⁻ x in E, fm x ^ p ∂μ
  · have htop : ∫⁻ x, fm x * gm x ∂μ = ⊤ := by
      have hpos_set : 0 < μ (E ∩ {x | fm x ≠ 0}) := by
        by_contra h0
        have hnull : μ (E ∩ {x | fm x ≠ 0}) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
        have hint0 : ∫⁻ x in E, fm x ^ p ∂μ = 0 := by
          rw [lintegral_eq_zero_iff (hfm_meas.pow_const p)]
          change ∀ᵐ x ∂(μ.restrict E), fm x ^ p = 0
          rw [ae_restrict_iff' hE_meas]
          have hae0 : ∀ᵐ x ∂μ, x ∉ E ∩ {x | fm x ≠ 0} := by
            have hset : {x | ¬ x ∉ E ∩ {x | fm x ≠ 0}} = E ∩ {x | fm x ≠ 0} := by
              ext x
              simp
            rw [ae_iff, hset]
            exact hnull
          filter_upwards [hae0] with x hx hxE
          have hfx0 : fm x = 0 := by
            by_contra hne
            exact hx ⟨hxE, hne⟩
          rw [hfx0, ENNReal.zero_rpow_of_pos hp0]
        exact hE_pos.ne' hint0
      have hge :
          ∫⁻ x in E ∩ {x | fm x ≠ 0}, (⊤ : ℝ≥0∞) ∂μ ≤ ∫⁻ x, fm x * gm x ∂μ := by
        calc
          ∫⁻ x in E ∩ {x | fm x ≠ 0}, (⊤ : ℝ≥0∞) ∂μ =
              ∫⁻ x in E ∩ {x | fm x ≠ 0}, fm x * gm x ∂μ := by
            refine setLIntegral_congr_fun
              (hE_meas.inter (hfm_meas (measurableSet_singleton 0).compl)) fun x hx ↦ ?_
            rw [hx.1, ENNReal.mul_top hx.2]
          _ ≤ ∫⁻ x, fm x * gm x ∂μ := setLIntegral_le_lintegral _ _
      rw [lintegral_const, Measure.restrict_apply_univ, ENNReal.top_mul hpos_set.ne'] at hge
      exact top_le_iff.mp hge
    rw [htop]
    exact le_top
  · have hE_zero : ∫⁻ x in E, fm x ^ p ∂μ = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hE_pos)
    have hfp_compl : ∫⁻ x, fm x ^ p ∂μ = ∫⁻ x in Eᶜ, fm x ^ p ∂μ := by
      rw [← lintegral_add_compl (fun x ↦ fm x ^ p) hE_meas, hE_zero, zero_add]
    let ν : Measure X := μ.restrict Eᶜ
    have hgm_pos_ν : ∀ᵐ x ∂ν, gm x ≠ 0 ∧ gm x ≠ ⊤ := by
      rw [ae_restrict_iff' hE_meas.compl]
      filter_upwards [hgm_ne_zero] with x hx0 hxE
      exact ⟨hx0, hxE⟩
    have hpt : (fun x ↦ fm x ^ p) =ᵐ[ν] fun x ↦ (fm x * gm x) ^ p * gm x ^ (-p) := by
      filter_upwards [hgm_pos_ν] with x ⟨hx0, hxtop⟩
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc, ← ENNReal.rpow_add p (-p) hx0 hxtop,
        add_neg_cancel, ENNReal.rpow_zero, mul_one]
    have hconj : (1 / p).HolderConjugate (1 / (1 - p)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨one_lt_one_div hp0 hp1, ?_⟩
      simp only [one_div, inv_inv]
      ring
    have hholder :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj
        ((hfm_meas.mul hgm_meas).pow_const p).aemeasurable
        (hgm_meas.pow_const (-p)).aemeasurable
    have h1 :
        ∫⁻ x, ((fm x * gm x) ^ p) ^ (1 / p) ∂ν ≤ ∫⁻ x, fm x * gm x ∂μ := by
      have heq :
          (∫⁻ x, ((fm x * gm x) ^ p) ^ (1 / p) ∂ν) = ∫⁻ x, fm x * gm x ∂ν := by
        refine lintegral_congr fun x ↦ ?_
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      rw [heq]
      exact setLIntegral_le_lintegral _ _
    have h2 :
        ∫⁻ x, (gm x ^ (-p)) ^ (1 / (1 - p)) ∂ν ≤ ∫⁻ x, gm x ^ conjugateExponent p ∂μ := by
      have heq :
          (∫⁻ x, (gm x ^ (-p)) ^ (1 / (1 - p)) ∂ν) =
            ∫⁻ x, gm x ^ conjugateExponent p ∂ν := by
        refine lintegral_congr fun x ↦ ?_
        rw [← ENNReal.rpow_mul]
        congr 1
        have hsub : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
        have hsub' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne
        rw [conjugateExponent_def]
        field_simp
        ring
      rw [heq]
      exact setLIntegral_le_lintegral _ _
    have hfp_le :
        ∫⁻ x, fm x ^ p ∂μ ≤
          (∫⁻ x, fm x * gm x ∂μ) ^ p *
            (∫⁻ x, gm x ^ conjugateExponent p ∂μ) ^ (1 - p) := by
      rw [hfp_compl, lintegral_congr_ae hpt]
      refine hholder.trans ?_
      simp only [one_div, inv_inv]
      have h1' : (∫⁻ x, ((fm * gm) x ^ p) ^ p⁻¹ ∂ν) ^ p ≤
          (∫⁻ x, fm x * gm x ∂μ) ^ p := ENNReal.rpow_le_rpow (by simpa [one_div] using h1) hp0.le
      have h2' : (∫⁻ x, (gm x ^ (-p)) ^ (1 - p)⁻¹ ∂ν) ^ (1 - p) ≤
          (∫⁻ x, gm x ^ conjugateExponent p ∂μ) ^ (1 - p) :=
        ENNReal.rpow_le_rpow (by simpa [one_div] using h2) (sub_nonneg.mpr hp1.le)
      exact mul_le_mul h1' h2' bot_le bot_le
    let G : ℝ≥0∞ := ∫⁻ x, gm x ^ conjugateExponent p ∂μ
    have hG0 : G ≠ 0 := hg_pos.ne'
    have hGtop : G ≠ ⊤ := hg_lt_top.ne
    have hrpow :
        (∫⁻ x, fm x ^ p ∂μ) ^ (1 / p) ≤
          (∫⁻ x, fm x * gm x ∂μ) * G ^ (-(1 / conjugateExponent p)) := by
      calc
        (∫⁻ x, fm x ^ p ∂μ) ^ (1 / p) ≤
            ((∫⁻ x, fm x * gm x ∂μ) ^ p * G ^ (1 - p)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hfp_le (one_div_nonneg.mpr hp0.le)
        _ = ((∫⁻ x, fm x * gm x ∂μ) ^ p) ^ (1 / p) * (G ^ (1 - p)) ^ (1 / p) :=
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le)
        _ = (∫⁻ x, fm x * gm x ∂μ) * G ^ (-(1 / conjugateExponent p)) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
            ← ENNReal.rpow_mul]
          congr 2
          rw [conjugateExponent_def, one_div_div]
          field_simp
          ring
    calc
      (∫⁻ x, fm x ^ p ∂μ) ^ (1 / p) * G ^ (1 / conjugateExponent p) ≤
          ((∫⁻ x, fm x * gm x ∂μ) * G ^ (-(1 / conjugateExponent p))) *
            G ^ (1 / conjugateExponent p) := by
        gcongr
      _ = (∫⁻ x, fm x * gm x ∂μ) *
          (G ^ (-(1 / conjugateExponent p)) * G ^ (1 / conjugateExponent p)) := mul_assoc _ _ _
      _ = ∫⁻ x, fm x * gm x ∂μ := by
        rw [← ENNReal.rpow_add _ _ hG0 hGtop, neg_add_cancel, ENNReal.rpow_zero, mul_one]

/-- Reverse Hölder inequality for non-negative real-valued measurable functions on a measure space
(including every metric measure space): for $p \in (0, 1)$, $p' = \frac{p}{p - 1} < 0$,
$f \in L^p(X, \mu)$ (`Integrable (fun x ↦ f x ^ p) μ`), and $0 < \int_X g^{p'}\,d\mu < +\infty$,
$$\left(\int_X f(x)^p\,d\mu(x)\right)^{1/p}
  \left(\int_X g(x)^{p'}\,d\mu(x)\right)^{1/p'}
  \le \int_X f(x) g(x)\,d\mu(x).$$ -/
theorem reverse_holder_real {X : Type u} [MeasurableSpace X]
    (μ : Measure X) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {f g : X → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hg_meas : Measurable g)
    (hf_lp : Integrable (fun x ↦ f x ^ p) μ)
    (hg_pos : 0 < ∫⁻ x, ENNReal.ofReal (g x) ^ conjugateExponent p ∂μ)
    (hg_lt_top : ∫⁻ x, ENNReal.ofReal (g x) ^ conjugateExponent p ∂μ < ⊤) :
    ENNReal.ofReal ((∫ x, f x ^ p ∂μ) ^ (1 / p)) *
      (∫⁻ x, ENNReal.ofReal (g x) ^ conjugateExponent p ∂μ) ^ (1 / conjugateExponent p) ≤
        ∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ := by
  have hfp_nonneg : 0 ≤ fun x ↦ f x ^ p := fun x ↦ Real.rpow_nonneg (hf0 x) p
  have hfp_int_nonneg : 0 ≤ ∫ x, f x ^ p ∂μ := integral_nonneg hfp_nonneg
  have hfp_eq :
      ENNReal.ofReal ((∫ x, f x ^ p ∂μ) ^ (1 / p)) =
        (∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) ^ (1 / p) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg hfp_int_nonneg (one_div_nonneg.mpr hp.1.le),
      ofReal_integral_eq_lintegral_ofReal hf_lp (Filter.Eventually.of_forall hfp_nonneg)]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    exact (ENNReal.ofReal_rpow_of_nonneg (hf0 x) hp.1.le).symm
  have hfm_aemeas : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) μ := by
    have hfun : (fun x ↦ ENNReal.ofReal (f x)) =
        fun x ↦ (ENNReal.ofReal (f x ^ p)) ^ (1 / p) := by
      ext x
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hf0 x) p)
        (one_div_nonneg.mpr hp.1.le), ← Real.rpow_mul (hf0 x),
        mul_one_div_cancel hp.1.ne', Real.rpow_one]
    rw [hfun]
    exact (hf_lp.aemeasurable.ennreal_ofReal).pow_const (1 / p)
  have hmul :
      (∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ) =
        ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g x) ∂μ :=
    lintegral_congr fun x ↦ ENNReal.ofReal_mul (hf0 x)
  rw [hfp_eq, hmul]
  exact ennreal_reverse_holder_lintegral μ hp hfm_aemeas
    (ENNReal.measurable_ofReal.comp hg_meas).aemeasurable hg_pos hg_lt_top

/-- Global $L^1(\mathbb{R}^2)$ integrability of $(1 + \|x\|^2)^{-2}$ with respect to Lebesgue
volume. -/
theorem integrable_inv_one_add_norm_sq_sq :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((1 + ‖x‖ ^ 2) ^ 2)⁻¹) volume := by
  refine (integrable_fun_norm_addHaar (f := fun y : ℝ ↦ ((1 + y ^ 2) ^ 2)⁻¹)
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))).mpr ?_
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by simp
  rw [hdim]
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext y
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hy
      rcases le_or_gt y 1 with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr h
    · rintro (⟨hy, _⟩ | hy)
      · exact hy
      · linarith
  rw [hsplit]
  have hcont : Continuous fun y : ℝ ↦ y ^ 1 • ((1 + y ^ 2) ^ 2)⁻¹ :=
    (continuous_id.pow 1).smul
      (((continuous_const.add (continuous_id.pow 2)).pow 2).inv₀ fun y ↦ by dsimp; positivity)
  refine IntegrableOn.union ?_ ?_
  · exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  · have hrpow : IntegrableOn (fun y : ℝ ↦ y ^ (-3 : ℝ)) (Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    refine hrpow.mono' hcont.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with y hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    have hy_nonneg : 0 ≤ y * ((1 + y ^ 2) ^ 2)⁻¹ :=
      mul_nonneg hy0.le (inv_nonneg.mpr (by positivity))
    rw [pow_one, smul_eq_mul, Real.norm_of_nonneg hy_nonneg]
    have hy3 : y ^ (-3 : ℝ) = (y ^ 3)⁻¹ := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy0.le, Real.rpow_natCast]
    rw [hy3]
    have hy3_ne : y ^ 3 ≠ 0 := (pow_pos hy0 3).ne'
    calc
      y * ((1 + y ^ 2) ^ 2)⁻¹ ≤ ((1 + y ^ 2) ^ 2 * (y ^ 3)⁻¹) * ((1 + y ^ 2) ^ 2)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (by positivity))
        calc
          y = (y * y ^ 3) * (y ^ 3)⁻¹ := by field_simp
          _ ≤ (1 + y ^ 2) ^ 2 * (y ^ 3)⁻¹ :=
            mul_le_mul_of_nonneg_right (by nlinarith) (inv_nonneg.mpr (pow_pos hy0 3).le)
      _ = (y ^ 3)⁻¹ := by
        have hpos : (1 + y ^ 2) ^ 2 ≠ 0 := by positivity
        field_simp

/-- Concrete non-vacuity check for `reverse_holder_real` on $\mathbb{R}^2$ with Lebesgue volume,
$p = 1/2$, and strictly positive radial functions. -/
theorem reverse_holder_real_nonvacuous :
    ∃ (f g : EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ x, 0 ≤ f x) ∧ Measurable g ∧
      Integrable (fun x ↦ f x ^ (1 / 2 : ℝ)) volume ∧
      0 < ∫⁻ x, ENNReal.ofReal (g x) ^ conjugateExponent (1 / 2) ∂volume ∧
      (∫⁻ x, ENNReal.ofReal (g x) ^ conjugateExponent (1 / 2) ∂volume) < ⊤ ∧
      0 < ENNReal.ofReal ((∫ x, f x ^ (1 / 2 : ℝ) ∂volume) ^ (1 / (1 / 2 : ℝ))) := by
  let μ₂ : Measure (EuclideanSpace ℝ (Fin 2)) := volume
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := B.indicator fun _ ↦ (1 : ℝ)
  let g₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ 2
  have hp' : conjugateExponent (1 / 2 : ℝ) = -1 := by
    rw [conjugateExponent_def]
    norm_num
  have hgp'_eq :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (g₀ x) ^ conjugateExponent (1 / 2)) =
        fun x ↦ ENNReal.ofReal (((1 + ‖x‖ ^ 2) ^ 2)⁻¹) := by
    ext x
    have hpos : 0 < g₀ x := by dsimp [g₀]; positivity
    rw [hp', ENNReal.ofReal_rpow_of_pos hpos, Real.rpow_neg_one]
  have hf_rpow : (fun x ↦ f₀ x ^ (1 / 2 : ℝ)) = f₀ := by
    ext x
    dsimp [f₀]
    by_cases hx : x ∈ B <;> simp [hx]
  refine ⟨f₀, g₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
  · exact ((continuous_const.add (continuous_norm.pow 2)).pow 2).measurable
  · rw [hf_rpow]
    have hfin : μ₂ B ≠ ⊤ :=
      (measure_ball_lt_top (μ := μ₂) (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1)).ne
    exact (integrableOn_const (μ := μ₂) (hs := hfin)).integrable_indicator
      measurableSet_ball
  · rw [hgp'_eq]
    have hball_pos : 0 < μ₂ B := Metric.measure_ball_pos μ₂ 0 zero_lt_one
    have hle :
        ∫⁻ _ in B, ENNReal.ofReal (1 / 4 : ℝ) ∂μ₂ ≤
          ∫⁻ x, ENNReal.ofReal (((1 + ‖x‖ ^ 2) ^ 2)⁻¹) ∂μ₂ := by
      calc
        ∫⁻ _ in B, ENNReal.ofReal (1 / 4 : ℝ) ∂μ₂ ≤
            ∫⁻ x in B, ENNReal.ofReal (((1 + ‖x‖ ^ 2) ^ 2)⁻¹) ∂μ₂ := by
          refine setLIntegral_mono
            (ENNReal.measurable_ofReal.comp
              (((continuous_const.add (continuous_norm.pow 2)).pow 2).inv₀
                fun _ ↦ by dsimp; positivity).measurable) fun x hx ↦ ?_
          have hnorm : ‖x‖ < 1 := by simpa [B] using hx
          have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
          have hbd : (1 + ‖x‖ ^ 2) ^ 2 ≤ 4 := by nlinarith [norm_nonneg x]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [one_div]
          exact inv_anti₀ (by positivity) hbd
        _ ≤ ∫⁻ x, ENNReal.ofReal (((1 + ‖x‖ ^ 2) ^ 2)⁻¹) ∂μ₂ :=
          setLIntegral_le_lintegral B _
    refine lt_of_lt_of_le ?_ hle
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_pos (by norm_num) hball_pos.ne'
  · rw [hgp'_eq, ← ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_norm_sq_sq
      (Filter.Eventually.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  · rw [hf_rpow]
    have hint : ∫ x, f₀ x ∂μ₂ = μ₂.real B := integral_indicator_one measurableSet_ball
    rw [hint]
    have hpos : 0 < μ₂.real B :=
      ENNReal.toReal_pos (Metric.measure_ball_pos μ₂ 0 zero_lt_one).ne'
        (measure_ball_lt_top (μ := μ₂) (x := 0) (r := 1)).ne
    exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hpos _)

/-- Reverse integral Minkowski inequality for negative exponent $q < 0$ on sigma-finite measure
spaces: for every measurable $F : X \times Y \to [0, +\infty]$,
$$\int_Y \left(\int_X F(x, y)^q\,d\mu(x)\right)^{1/q} d\nu(y)
  \le \left[\int_X \left(\int_Y F(x, y)\,d\nu(y)\right)^q d\mu(x)\right]^{1/q}.$$ -/
theorem ennreal_reverse_minkowski_lintegral {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [SigmaFinite μ] [SigmaFinite ν] {q : ℝ} (hq : q < 0)
    {F : X × Y → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, (∫⁻ x, F (x, y) ^ q ∂μ) ^ (1 / q) ∂ν) ≤
      (∫⁻ x, (∫⁻ y, F (x, y) ∂ν) ^ q ∂μ) ^ (1 / q) := by
  have h1q : 1 / q < 0 := one_div_neg.mpr hq
  have hqm1 : q - 1 < 0 := by linarith
  let A : X → ℝ≥0∞ := fun x ↦ ∫⁻ y, F (x, y) ∂ν
  have hA_meas : Measurable A := hF.lintegral_prod_right'
  let S : ℝ≥0∞ := ∫⁻ x, A x ^ q ∂μ
  by_cases hS0 : S = 0
  · dsimp [S, A] at hS0
    rw [hS0, ENNReal.zero_rpow_of_neg h1q]
    exact le_top
  by_cases hStop : S = ⊤
  · have hRHS : (∫⁻ y, (∫⁻ x, F (x, y) ^ q ∂μ) ^ (1 / q) ∂ν) = 0 := by
      by_contra hpos_iff
      have hpos : 0 < ∫⁻ y, (∫⁻ x, F (x, y) ^ q ∂μ) ^ (1 / q) ∂ν :=
        pos_iff_ne_zero.mpr hpos_iff
      let h : Y → ℝ≥0∞ := fun y ↦ ∫⁻ x, F (x, y) ^ q ∂μ
      have hh_meas : Measurable h := (hF.pow_const q).lintegral_prod_left'
      have hfin_pos : 0 < ν {y | h y < ⊤} := by
        by_contra h0
        have hnull : ν {y | h y < ⊤} = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
        have hint0 : ∫⁻ y, h y ^ (1 / q) ∂ν = 0 := by
          rw [lintegral_eq_zero_iff (hh_meas.pow_const (1 / q))]
          change ∀ᵐ y ∂ν, h y ^ (1 / q) = 0
          have hae : ∀ᵐ y ∂ν, y ∉ {y | h y < ⊤} := by
            have hset : {y | ¬ y ∉ {y | h y < ⊤}} = {y | h y < ⊤} := by
              ext y
              simp
            rw [ae_iff, hset]
            exact hnull
          filter_upwards [hae] with y hy
          have htop : h y = ⊤ := top_le_iff.mp (le_of_not_gt hy)
          rw [htop, ENNReal.top_rpow_of_neg h1q]
        exact hpos.ne' hint0
      have hcov : {y | h y < ⊤} = ⋃ p : ℕ × ℕ, {y | h y ≤ p.1} ∩ spanningSets ν p.2 := by
        ext y
        simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, Prod.exists]
        constructor
        · intro hy
          obtain ⟨m, hm⟩ := exists_nat_gt (h y).toReal
          have hym : h y ≤ m := by
            rw [← ENNReal.ofReal_toReal hy.ne]
            exact (ENNReal.ofReal_le_ofReal hm.le).trans (by simp)
          have hmem : y ∈ ⋃ k, spanningSets ν k := by simp [iUnion_spanningSets]
          rw [mem_iUnion] at hmem
          obtain ⟨k, hk⟩ := hmem
          exact ⟨m, k, hym, hk⟩
        · rintro ⟨m, _, hym, _⟩
          exact lt_of_le_of_lt hym (ENNReal.natCast_lt_top m)
      have hex : ∃ p : ℕ × ℕ, 0 < ν ({y | h y ≤ p.1} ∩ spanningSets ν p.2) := by
        by_contra hall
        push Not at hall
        have hle : ν {y | h y < ⊤} ≤ ∑' p : ℕ × ℕ, ν ({y | h y ≤ p.1} ∩ spanningSets ν p.2) := by
          conv_lhs => rw [hcov]
          exact measure_iUnion_le _
        have h0 : (∑' p : ℕ × ℕ, ν ({y | h y ≤ p.1} ∩ spanningSets ν p.2)) = 0 :=
          tsum_eq_zero_iff.mpr fun p ↦ nonpos_iff_eq_zero.mp (hall p)
        exact hfin_pos.not_ge (hle.trans_eq h0)
      obtain ⟨⟨m, k⟩, hE_pos⟩ := hex
      let E : Set Y := {y | h y ≤ m} ∩ spanningSets ν k
      have hE_meas : MeasurableSet E :=
        (hh_meas measurableSet_Iic).inter (measurableSet_spanningSets ν k)
      have hE_lt_top : ν E < ⊤ :=
        lt_of_le_of_lt (measure_mono inter_subset_right) (measure_spanningSets_lt_top ν k)
      let p₀ : ℝ := q / (q - 1)
      have hp₀_mem : p₀ ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨div_pos_of_neg_of_neg hq hqm1, ?_⟩
        rw [div_lt_one_of_neg hqm1]
        linarith
      have hp₀_conj : conjugateExponent p₀ = q := by
        rw [conjugateExponent_def]
        dsimp [p₀]
        have hne : q - 1 ≠ 0 := hqm1.ne
        field_simp
        ring
      have hAq_bound : ∀ x : X, A x ^ q ≤ ν E ^ (q - 1) * ∫⁻ y in E, F (x, y) ^ q ∂ν := by
        intro x
        have hc_ne_zero : ν E ^ (q - 1) ≠ 0 := by
          intro h0
          rcases ENNReal.rpow_eq_zero_iff.mp h0 with ⟨he0, _⟩ | ⟨hetop, _⟩
          · exact hE_pos.ne' he0
          · exact hE_lt_top.ne hetop
        by_cases hFx_top : (∫⁻ y in E, F (x, y) ^ q ∂ν) = ⊤
        · rw [hFx_top, ENNReal.mul_top hc_ne_zero]
          exact le_top
        by_cases hFx_zero : (∫⁻ y in E, F (x, y) ^ q ∂ν) = 0
        · have hAx_top : A x = ⊤ := by
            have hmeas_x : Measurable fun y ↦ F (x, y) :=
              hF.comp (measurable_const.prodMk measurable_id)
            rw [lintegral_eq_zero_iff (hmeas_x.pow_const q)] at hFx_zero
            change ∀ᵐ y ∂(ν.restrict E), F (x, y) ^ q = 0 at hFx_zero
            rw [ae_restrict_iff' hE_meas] at hFx_zero
            have hae_top : (fun y ↦ F (x, y)) =ᵐ[ν.restrict E] fun _ ↦ ⊤ := by
              change ∀ᵐ y ∂(ν.restrict E), F (x, y) = ⊤
              rw [ae_restrict_iff' hE_meas]
              filter_upwards [hFx_zero] with y hy hyE
              have h0 := hy hyE
              rcases ENNReal.rpow_eq_zero_iff.mp h0 with ⟨_, hqpos⟩ | ⟨htop, _⟩
              · linarith
              · exact htop
            have hge : ∫⁻ y in E, F (x, y) ∂ν ≤ A x := setLIntegral_le_lintegral _ _
            rw [lintegral_congr_ae hae_top, lintegral_const, Measure.restrict_apply_univ,
              ENNReal.top_mul hE_pos.ne'] at hge
            exact top_le_iff.mp hge
          rw [hAx_top, ENNReal.top_rpow_of_neg hq]
          exact bot_le
        · have hmeas_x : Measurable fun y ↦ F (x, y) :=
            hF.comp (measurable_const.prodMk measurable_id)
          have hrh :=
            ennreal_reverse_holder_lintegral (ν.restrict E) hp₀_mem
              (f := fun _ ↦ (1 : ℝ≥0∞)) (g := fun y ↦ F (x, y))
              measurable_const.aemeasurable hmeas_x.aemeasurable
              (by rw [hp₀_conj]; exact pos_iff_ne_zero.mpr hFx_zero)
              (by rw [hp₀_conj]; exact lt_top_iff_ne_top.mpr hFx_top)
          simp only [ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ, one_mul,
            hp₀_conj] at hrh
          have hAle :
              ν E ^ (1 / p₀) * (∫⁻ y in E, F (x, y) ^ q ∂ν) ^ (1 / q) ≤ A x :=
            hrh.trans (setLIntegral_le_lintegral E _)
          have hrpow := ennreal_rpow_anti_of_nonpos hq.le hAle
          rw [ENNReal.mul_rpow_of_ne_zero
            (by intro h0; rcases ENNReal.rpow_eq_zero_iff.mp h0 with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact hE_pos.ne' h1
                · exact hE_lt_top.ne h2)
            (by intro h0; rcases ENNReal.rpow_eq_zero_iff.mp h0 with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact hFx_zero h1
                · exact hFx_top h2)] at hrpow
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne,
            ENNReal.rpow_one] at hrpow
          have hexp : (1 / p₀) * q = q - 1 := by
            dsimp [p₀]
            rw [one_div_div, div_mul_cancel₀ _ hq.ne]
          rwa [hexp] at hrpow
      have hS_lt_top : S < ⊤ := by
        calc
          S ≤ ∫⁻ x, ν E ^ (q - 1) * ∫⁻ y in E, F (x, y) ^ q ∂ν ∂μ := lintegral_mono hAq_bound
          _ = ν E ^ (q - 1) * ∫⁻ x, ∫⁻ y in E, F (x, y) ^ q ∂ν ∂μ :=
            lintegral_const_mul _ ((hF.pow_const q).lintegral_prod_right')
          _ = ν E ^ (q - 1) * ∫⁻ y in E, h y ∂ν := by
            rw [lintegral_lintegral_swap (hF.pow_const q).aemeasurable]
          _ ≤ ν E ^ (q - 1) * ∫⁻ _ in E, (m : ℝ≥0∞) ∂ν := by
            have hle_m : ∫⁻ y in E, h y ∂ν ≤ ∫⁻ _ in E, (m : ℝ≥0∞) ∂ν :=
              setLIntegral_mono measurable_const fun y hy ↦ hy.1
            gcongr
          _ = ν E ^ (q - 1) * ((m : ℝ≥0∞) * ν E) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
          _ < ⊤ := by
            refine ENNReal.mul_lt_top ?_
              (ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) hE_lt_top)
            exact ennreal_rpow_lt_top_of_neg hqm1 hE_pos.ne'
      exact hS_lt_top.ne hStop
    dsimp [S, A] at hStop
    rw [hStop, ENNReal.top_rpow_of_neg h1q, hRHS]
  · have hS_lt_top : S < ⊤ := lt_top_iff_ne_top.mpr hStop
    have hA_ne_zero : ∀ᵐ x ∂μ, A x ≠ 0 := by
      have hae := ae_lt_top (hA_meas.pow_const q) hStop
      filter_upwards [hae] with x hx h0
      rw [h0, ENNReal.zero_rpow_of_neg hq] at hx
      exact lt_irrefl ⊤ hx
    have hAq_ae :
        (fun x ↦ A x ^ q) =ᵐ[μ] fun x ↦ ∫⁻ y, A x ^ (q - 1) * F (x, y) ∂ν := by
      filter_upwards [hA_ne_zero] with x hx0
      have hfactor : A x ^ q = A x ^ (q - 1) * A x := by
        by_cases hxtop : A x = ⊤
        · rw [hxtop, ENNReal.top_rpow_of_neg hq, ENNReal.top_rpow_of_neg hqm1, zero_mul]
        · conv_lhs => rw [← sub_add_cancel q 1]
          rw [ENNReal.rpow_add (q - 1) 1 hx0 hxtop, ENNReal.rpow_one]
      have hne_top : A x ^ (q - 1) ≠ ⊤ :=
        (ennreal_rpow_lt_top_of_neg hqm1 hx0).ne
      rw [hfactor]
      exact (lintegral_const_mul' (A x ^ (q - 1)) (fun y ↦ F (x, y)) hne_top).symm
    have hswap : S = ∫⁻ y, ∫⁻ x, A x ^ (q - 1) * F (x, y) ∂μ ∂ν := by
      dsimp [S]
      rw [lintegral_congr_ae hAq_ae]
      exact lintegral_lintegral_swap
        (((hA_meas.pow_const (q - 1)).comp measurable_fst).mul hF).aemeasurable
    let p₀ : ℝ := q / (q - 1)
    have hp₀_mem : p₀ ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨div_pos_of_neg_of_neg hq hqm1, ?_⟩
      rw [div_lt_one_of_neg hqm1]
      linarith
    have hp₀_conj : conjugateExponent p₀ = q := by
      rw [conjugateExponent_def]
      dsimp [p₀]
      have hne : q - 1 ≠ 0 := hqm1.ne
      field_simp
      ring
    have h1p₀ : 1 / p₀ = (q - 1) / q := by
      dsimp [p₀]
      exact one_div_div q (q - 1)
    have hy_bound :
        ∀ y : Y,
          S ^ ((q - 1) / q) * (∫⁻ x, F (x, y) ^ q ∂μ) ^ (1 / q) ≤
            ∫⁻ x, A x ^ (q - 1) * F (x, y) ∂μ := by
      intro y
      have hmeas_y : Measurable fun x ↦ F (x, y) :=
        hF.comp (measurable_id.prodMk measurable_const)
      by_cases hFy_top : (∫⁻ x, F (x, y) ^ q ∂μ) = ⊤
      · rw [hFy_top, ENNReal.top_rpow_of_neg h1q, mul_zero]
        exact bot_le
      by_cases hFy_zero : (∫⁻ x, F (x, y) ^ q ∂μ) = 0
      · have hF_top_ae : ∀ᵐ x ∂μ, F (x, y) = ⊤ := by
          rw [lintegral_eq_zero_iff (hmeas_y.pow_const q)] at hFy_zero
          change ∀ᵐ x ∂μ, F (x, y) ^ q = 0 at hFy_zero
          filter_upwards [hFy_zero] with x hx
          rcases ENNReal.rpow_eq_zero_iff.mp hx with ⟨_, hqpos⟩ | ⟨htop, _⟩
          · linarith
          · exact htop
        have hpos_A : 0 < μ {x | A x ≠ 0 ∧ A x ≠ ⊤} := by
          by_contra h0
          have hnull : μ {x | A x ≠ 0 ∧ A x ≠ ⊤} = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
          have hS_zero : S = 0 := by
            dsimp [S]
            rw [lintegral_eq_zero_iff (hA_meas.pow_const q)]
            change ∀ᵐ x ∂μ, A x ^ q = 0
            have hae_out : ∀ᵐ x ∂μ, x ∉ {x | A x ≠ 0 ∧ A x ≠ ⊤} := by
              have hset : {x | ¬ x ∉ {x | A x ≠ 0 ∧ A x ≠ ⊤}} = {x | A x ≠ 0 ∧ A x ≠ ⊤} := by
                ext x
                simp
              rw [ae_iff, hset]
              exact hnull
            filter_upwards [hA_ne_zero, hae_out] with x hx0 hxnot
            have hxtop : A x = ⊤ := by
              by_contra hnt
              exact hxnot ⟨hx0, hnt⟩
            rw [hxtop, ENNReal.top_rpow_of_neg hq]
          exact hS0 hS_zero
        have hmeas_set : MeasurableSet {x | A x ≠ 0 ∧ A x ≠ ⊤} :=
          (hA_meas (measurableSet_singleton 0).compl).inter
            (hA_meas (measurableSet_singleton ⊤).compl)
        have hae_prod_top :
            (fun x ↦ A x ^ (q - 1) * F (x, y)) =ᵐ[μ.restrict {x | A x ≠ 0 ∧ A x ≠ ⊤}]
              fun _ ↦ ⊤ := by
          change ∀ᵐ x ∂(μ.restrict {x | A x ≠ 0 ∧ A x ≠ ⊤}), A x ^ (q - 1) * F (x, y) = ⊤
          rw [ae_restrict_iff' hmeas_set]
          filter_upwards [hF_top_ae] with x hFx hxA
          rw [hFx, ENNReal.mul_top]
          intro hpow0
          rcases ENNReal.rpow_eq_zero_iff.mp hpow0 with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hxA.1 h1
          · exact hxA.2 h2
        have hge :
            ∫⁻ x in {x | A x ≠ 0 ∧ A x ≠ ⊤}, A x ^ (q - 1) * F (x, y) ∂μ ≤
              ∫⁻ x, A x ^ (q - 1) * F (x, y) ∂μ :=
          setLIntegral_le_lintegral _ _
        rw [lintegral_congr_ae hae_prod_top, lintegral_const, Measure.restrict_apply_univ,
          ENNReal.top_mul hpos_A.ne'] at hge
        rw [top_le_iff.mp hge]
        exact le_top
      · have hrh :=
          ennreal_reverse_holder_lintegral μ hp₀_mem
            (f := fun x ↦ A x ^ (q - 1)) (g := fun x ↦ F (x, y))
            (hA_meas.pow_const (q - 1)).aemeasurable hmeas_y.aemeasurable
            (by rw [hp₀_conj]; exact pos_iff_ne_zero.mpr hFy_zero)
            (by rw [hp₀_conj]; exact lt_top_iff_ne_top.mpr hFy_top)
        have hfp₀ : (∫⁻ x, (A x ^ (q - 1)) ^ p₀ ∂μ) = S := by
          dsimp [S]
          refine lintegral_congr fun x ↦ ?_
          rw [← ENNReal.rpow_mul]
          congr 1
          dsimp [p₀]
          exact mul_div_cancel₀ q hqm1.ne
        rwa [hfp₀, h1p₀, hp₀_conj] at hrh
    have hint_le :
        S ^ ((q - 1) / q) * (∫⁻ y, (∫⁻ x, F (x, y) ^ q ∂μ) ^ (1 / q) ∂ν) ≤ S := by
      rw [← lintegral_const_mul _ (((hF.pow_const q).lintegral_prod_left').pow_const (1 / q))]
      conv_rhs => rw [hswap]
      exact lintegral_mono hy_bound
    have hmul_le :
        S ^ (-((q - 1) / q)) *
            (S ^ ((q - 1) / q) * ∫⁻ y, (∫⁻ x, F (x, y) ^ q ∂μ) ^ (1 / q) ∂ν) ≤
          S ^ (-((q - 1) / q)) * S := by
      gcongr
    have hleft :
        S ^ (-((q - 1) / q)) *
            (S ^ ((q - 1) / q) * ∫⁻ y, (∫⁻ x, F (x, y) ^ q ∂μ) ^ (1 / q) ∂ν) =
          ∫⁻ y, (∫⁻ x, F (x, y) ^ q ∂μ) ^ (1 / q) ∂ν := by
      rw [← mul_assoc, ← ENNReal.rpow_add _ _ hS0 hS_lt_top.ne, neg_add_cancel, ENNReal.rpow_zero,
        one_mul]
    have hright : S ^ (-((q - 1) / q)) * S = S ^ (1 / q) := by
      nth_rw 2 [← ENNReal.rpow_one S]
      rw [← ENNReal.rpow_add _ _ hS0 hS_lt_top.ne]
      congr 1
      have hqne : q ≠ 0 := hq.ne
      field_simp
      ring
    rwa [hleft, hright] at hmul_le

/-- Reverse integral Minkowski inequality for negative exponent $q < 0$ on sigma-finite measure
spaces (including sigma-finite Borel metric measure spaces) for non-negative real-valued measurable
kernels $F : X \times Y \to \mathbb{R}$, expressing the inner $Y$-integral via the Bochner integral
when slices are integrable. -/
theorem reverse_minkowski_metric {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    {q : ℝ} (hq : q < 0) {F : X × Y → ℝ} (hF0 : ∀ z, 0 ≤ F z) (hF : Measurable F)
    (hF_int : ∀ x, Integrable (fun y ↦ F (x, y)) ν) :
    (∫⁻ y, (∫⁻ x, ENNReal.ofReal (F (x, y)) ^ q ∂μ) ^ (1 / q) ∂ν) ≤
      (∫⁻ x, ENNReal.ofReal (∫ y, F (x, y) ∂ν) ^ q ∂μ) ^ (1 / q) := by
  have heq :
      (∫⁻ x, ENNReal.ofReal (∫ y, F (x, y) ∂ν) ^ q ∂μ) =
        ∫⁻ x, (∫⁻ y, ENNReal.ofReal (F (x, y)) ∂ν) ^ q ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hF_int x)
      (Filter.Eventually.of_forall fun y ↦ hF0 (x, y))]
  rw [heq]
  exact ennreal_reverse_minkowski_lintegral μ ν hq (ENNReal.measurable_ofReal.comp hF)

/-- Concrete non-vacuity check for `reverse_minkowski_metric` on $\mathbb{R}^2 \times \mathbb{R}^2$
with $q = -1$ and a strictly positive rational kernel. -/
theorem reverse_minkowski_metric_nonvacuous :
    ∃ F : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ z, 0 ≤ F z) ∧ Measurable F ∧
      (∀ x, Integrable (fun y ↦ F (x, y)) volume) ∧
      0 < ∫⁻ y, (∫⁻ x, ENNReal.ofReal (F (x, y)) ^ (-1 : ℝ) ∂volume) ^ (1 / (-1 : ℝ)) ∂volume := by
  let μ₂ : Measure (EuclideanSpace ℝ (Fin 2)) := volume
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ ((1 + ‖u‖ ^ 2) ^ 2)⁻¹
  have hg_cont : Continuous g :=
    (((continuous_const.add (continuous_norm.pow 2)).pow 2).inv₀ fun u ↦ by dsimp; positivity)
  have hg_pos : ∀ u, 0 < g u := fun u ↦ by dsimp [g]; positivity
  have hg_int : Integrable g μ₂ := integrable_inv_one_add_norm_sq_sq
  refine ⟨fun z ↦ (1 + ‖z.1‖ ^ 2) ^ 2 * g z.2, ?_, ?_, ?_, ?_⟩
  · intro z
    exact mul_nonneg (by positivity) (hg_pos z.2).le
  · exact ((continuous_const.add (continuous_norm.comp continuous_fst |>.pow 2)).pow 2).mul
      (hg_cont.comp continuous_snd) |>.measurable
  · intro x
    exact hg_int.const_mul ((1 + ‖x‖ ^ 2) ^ 2)
  · have hball_pos : 0 < μ₂ B := Metric.measure_ball_pos μ₂ 0 zero_lt_one
    have hC_lt : ∫⁻ x, ENNReal.ofReal (g x) ∂μ₂ < ⊤ :=
      (ofReal_integral_eq_lintegral_ofReal hg_int
        (Filter.Eventually.of_forall fun u ↦ (hg_pos u).le)) ▸ ENNReal.ofReal_lt_top
    let Cg : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (g x) ∂μ₂
    have hle_B :
        ∫⁻ _ in B, (ENNReal.ofReal 4 * Cg) ^ (-1 : ℝ) ∂μ₂ ≤
          ∫⁻ y, (∫⁻ x, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ 2 * g y) ^ (-1 : ℝ) ∂μ₂) ^
            (1 / (-1 : ℝ)) ∂μ₂ := by
      calc
        ∫⁻ _ in B, (ENNReal.ofReal 4 * Cg) ^ (-1 : ℝ) ∂μ₂ ≤
            ∫⁻ y in B, (∫⁻ x, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ 2 * g y) ^ (-1 : ℝ) ∂μ₂) ^
              (1 / (-1 : ℝ)) ∂μ₂ := by
          refine setLIntegral_mono ?_ fun y hy ↦ ?_
          · have hm : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
                ENNReal.ofReal ((1 + ‖p.1‖ ^ 2) ^ 2 * g p.2) ^ (-1 : ℝ) :=
              (ENNReal.measurable_ofReal.comp
                (((continuous_const.add
                  (continuous_norm.comp continuous_fst |>.pow 2)).pow 2).mul
                  (hg_cont.comp continuous_snd)).measurable).pow_const (-1)
            exact hm.lintegral_prod_left'.pow_const (1 / (-1 : ℝ))
          · rw [show (1 / (-1 : ℝ)) = -1 by norm_num]
            have hnorm : ‖y‖ < 1 := by simpa [B] using hy
            have hsq : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
            have hbd : (1 + ‖y‖ ^ 2) ^ 2 ≤ 4 := by nlinarith [norm_nonneg y]
            have hinv_int :
                (∫⁻ x, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ 2 * g y) ^ (-1 : ℝ) ∂μ₂) ≤
                  ENNReal.ofReal 4 * Cg := by
              have heq :
                  (∫⁻ x, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ 2 * g y) ^ (-1 : ℝ) ∂μ₂) =
                    ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ 2) * Cg := by
                dsimp [Cg]
                rw [← lintegral_const_mul _ (f := fun x ↦ ENNReal.ofReal (g x))
                  (ENNReal.measurable_ofReal.comp hg_cont.measurable)]
                refine lintegral_congr fun x ↦ ?_
                have hp1 : 0 < (1 + ‖x‖ ^ 2) ^ 2 := by positivity
                have hp2 : 0 < g y := hg_pos y
                rw [ENNReal.ofReal_rpow_of_pos (mul_pos hp1 hp2), Real.rpow_neg_one,
                  ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 + ‖y‖ ^ 2) ^ 2)]
                congr 1
                dsimp [g]
                field_simp
              rw [heq]
              have hle4 : ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ 2) ≤ ENNReal.ofReal 4 :=
                ENNReal.ofReal_le_ofReal hbd
              gcongr
            exact ennreal_rpow_anti_of_nonpos (by norm_num) hinv_int
        _ ≤ _ := setLIntegral_le_lintegral B _
    refine lt_of_lt_of_le ?_ hle_B
    rw [lintegral_const, Measure.restrict_apply_univ]
    refine ENNReal.mul_pos ?_ hball_pos.ne'
    intro h0
    rcases ENNReal.rpow_eq_zero_iff.mp h0 with ⟨_, hpos⟩ | ⟨htop, _⟩
    · norm_num at hpos
    · exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC_lt).ne htop

/-- Variational extremum identity: on $\alpha \in (0, -1/p')$ for $p \in (0, 1)$ and $q < 0$,
the function $k(\alpha) = (-\alpha p')^{-1/q} (1 + \alpha p')^{-1/p'}$ has least upper bound equal
to `hardyLowerFactor p q`, attained at $\alpha_1 = -\frac{1}{p' + q} \in (0, -1/p')$. -/
theorem hardyLowerFactor_isLUB {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q < 0) :
    let p' := conjugateExponent p
    let k := fun α : ℝ ↦ (-α * p') ^ (-(1 / q)) * (1 + α * p') ^ (-(1 / p'))
    (-1 / (p' + q)) ∈ Ioo 0 (-(1 / p')) ∧
      k (-1 / (p' + q)) = hardyLowerFactor p q ∧
      IsLUB (k '' Ioo 0 (-(1 / p'))) (hardyLowerFactor p q) := by
  dsimp only
  let p' := conjugateExponent p
  let k := fun α : ℝ ↦ (-α * p') ^ (-(1 / q)) * (1 + α * p') ^ (-(1 / p'))
  have hp' : p' < 0 := conjugateExponent_neg hp.1 hp.2
  have hsum : p' + q < 0 := add_neg hp' hq
  have ha1 : 0 < -(1 / q) := neg_pos.mpr (one_div_neg.mpr hq)
  have ha2 : 0 < -(1 / p') := neg_pos.mpr (one_div_neg.mpr hp')
  have hA : 0 < -(1 / q) + -(1 / p') := add_pos ha1 ha2
  let α₁ : ℝ := -1 / (p' + q)
  have hα₁_mem : α₁ ∈ Ioo 0 (-(1 / p')) := by
    dsimp [α₁]
    refine ⟨div_pos_of_neg_of_neg (by norm_num) hsum, ?_⟩
    have hp'ne : p' ≠ 0 := hp'.ne
    have hsumne : p' + q ≠ 0 := hsum.ne
    have h1 : -1 / (p' + q) = 1 / (-(p' + q)) := by field_simp
    have h2 : -(1 / p') = 1 / (-p') := by field_simp
    rw [h1, h2]
    exact one_div_lt_one_div_of_lt (neg_pos.mpr hp') (by linarith)
  have hk_α₁ : k α₁ = hardyLowerFactor p q := by
    dsimp [k, α₁, p']
    rw [hardyLowerFactor_def]
    have h1 : -(-1 / (conjugateExponent p + q)) * conjugateExponent p =
        conjugateExponent p / (conjugateExponent p + q) := by
      have : conjugateExponent p + q ≠ 0 := hsum.ne
      field_simp
    have h2 : 1 + (-1 / (conjugateExponent p + q)) * conjugateExponent p =
        q / (conjugateExponent p + q) := by
      have : conjugateExponent p + q ≠ 0 := hsum.ne
      field_simp
      ring
    rw [h1, h2]
  refine ⟨hα₁_mem, hk_α₁, ?_, ?_⟩
  · rintro _ ⟨α, hα, rfl⟩
    let t : ℝ := -α * p'
    have ht0 : 0 < t := mul_pos_of_neg_of_neg (neg_neg_of_pos hα.1) hp'
    have ht1 : 0 < 1 + α * p' := by
      have hlt : α < -(1 / p') := hα.2
      have hmul := mul_lt_mul_of_neg_right hlt hp'
      have hrhs : -(1 / p') * p' = -1 := by
        have : p' ≠ 0 := hp'.ne
        field_simp
      linarith
    let A : ℝ := -(1 / q) + -(1 / p')
    let w₁ : ℝ := (-(1 / q)) / A
    let w₂ : ℝ := (-(1 / p')) / A
    have hw₁_pos : 0 < w₁ := div_pos ha1 hA
    have hw₂_pos : 0 < w₂ := div_pos ha2 hA
    have hw_sum : w₁ + w₂ = 1 := by
      dsimp [w₁, w₂]
      rw [← add_div, div_self hA.ne']
    have hw₁_eq : w₁ = p' / (p' + q) := by
      dsimp only [w₁, A]
      rw [div_eq_iff hA.ne']
      have hp'ne : p' ≠ 0 := hp'.ne
      have hqne : q ≠ 0 := hq.ne
      have hsumne : p' + q ≠ 0 := hsum.ne
      field_simp
      ring
    have hw₂_eq : w₂ = q / (p' + q) := by
      dsimp only [w₂, A]
      rw [div_eq_iff hA.ne']
      have hp'ne : p' ≠ 0 := hp'.ne
      have hqne : q ≠ 0 := hq.ne
      have hsumne : p' + q ≠ 0 := hsum.ne
      field_simp
      ring
    have hamgm :=
      Real.geom_mean_le_arith_mean2_weighted hw₁_pos.le hw₂_pos.le
        (div_nonneg ht0.le hw₁_pos.le) (div_nonneg ht1.le hw₂_pos.le) hw_sum
    have harith : w₁ * (t / w₁) + w₂ * ((1 + α * p') / w₂) = 1 := by
      rw [mul_div_cancel₀ _ hw₁_pos.ne', mul_div_cancel₀ _ hw₂_pos.ne']
      dsimp [t]
      ring
    rw [harith] at hamgm
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg (div_nonneg ht0.le hw₁_pos.le) _)
        (Real.rpow_nonneg (div_nonneg ht1.le hw₂_pos.le) _)) hamgm hA.le
    rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg (div_nonneg ht0.le hw₁_pos.le) _)
      (Real.rpow_nonneg (div_nonneg ht1.le hw₂_pos.le) _),
      ← Real.rpow_mul (div_nonneg ht0.le hw₁_pos.le),
      ← Real.rpow_mul (div_nonneg ht1.le hw₂_pos.le)] at hpow
    have hm1 : w₁ * A = -(1 / q) := div_mul_cancel₀ _ hA.ne'
    have hm2 : w₂ * A = -(1 / p') := div_mul_cancel₀ _ hA.ne'
    rw [hm1, hm2, Real.div_rpow ht0.le hw₁_pos.le, Real.div_rpow ht1.le hw₂_pos.le] at hpow
    have hdenom_pos : 0 < w₁ ^ (-(1 / q)) * w₂ ^ (-(1 / p')) :=
      mul_pos (Real.rpow_pos_of_pos hw₁_pos _) (Real.rpow_pos_of_pos hw₂_pos _)
    have hfrac :
        t ^ (-(1 / q)) * (1 + α * p') ^ (-(1 / p')) /
          (w₁ ^ (-(1 / q)) * w₂ ^ (-(1 / p'))) ≤ 1 := by
      simpa [div_mul_div_comm] using hpow
    rw [div_le_one hdenom_pos] at hfrac
    dsimp [k]
    rw [hardyLowerFactor_def]
    change t ^ (-(1 / q)) * (1 + α * p') ^ (-(1 / p')) ≤
      (p' / (p' + q)) ^ (-(1 / q)) * (q / (p' + q)) ^ (-(1 / p'))
    rwa [← hw₁_eq, ← hw₂_eq]
  · intro b hb
    rw [← hk_α₁]
    exact hb ⟨α₁, hα₁_mem, rfl⟩

end Papers.arxiv_1911_11187
