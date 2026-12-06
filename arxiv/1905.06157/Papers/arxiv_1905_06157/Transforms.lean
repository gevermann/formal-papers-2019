module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shehu Maitama, Weidong Zhao, "New
   Laplace-type integral transform for solving steady heat-transfer problem", arXiv:1905.06157
   (v1), https://arxiv.org/abs/1905.06157, DOI: https://doi.org/10.2298/TSCI180110160M. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_06157.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Convolution, Differentiation, Integration, and Multiple-Shift Properties of the NL-TI Transform

Formalizes the operational rules of the two-parameter Laplace-type integral transform
$\Theta[v](s, u) = \int_{(0, \infty)} e^{-(s/u)t} v(t)\,dt$ established by Maitama and Zhao
(`arXiv:1905.06157v1`).

## Main declarations

- `Papers.arxiv_1905_06157.nlTransformIntegrable_causalConv`,
  `Papers.arxiv_1905_06157.nlTransform_causalConv`,
  `Papers.arxiv_1905_06157.nlTransform_causalConv_of_mem_expOrderSet`: convolution theorem
  $\Theta[v * w](s, u) = \Theta[v](s, u)\,\Theta[w](s, u)$.
- `Papers.arxiv_1905_06157.nlTransform_deriv_of_tendsto`,
  `Papers.arxiv_1905_06157.nlTransform_deriv`,
  `Papers.arxiv_1905_06157.nlTransform_deriv_two`,
  `Papers.arxiv_1905_06157.nlTransform_deriv_three`,
  `Papers.arxiv_1905_06157.nlTransform_iteratedDeriv_of_tendsto`,
  `Papers.arxiv_1905_06157.nlTransform_iteratedDeriv`: first-, second-, third-, and $n$-th-order
  derivative formulas $\Theta[v^{(n)}](s, u) = (s/u)^n \Theta[v](s, u) -
  \sum_{k=0}^{n-1} (s/u)^{n-(k+1)} v^{(k)}(0+)$.
- `Papers.arxiv_1905_06157.nlTransform_intervalIntegral`,
  `Papers.arxiv_1905_06157.nlTransform_intervalIntegral_of_expBound`: transform of the primitive
  $\Theta\bigl[\int_0^t v(\zeta)\,d\zeta\bigr](s, u) = \frac{u}{s} \Theta[v](s, u)$.
- `Papers.arxiv_1905_06157.hasDerivAt_nlTransform`,
  `Papers.arxiv_1905_06157.nlTransform_pow_mul`: multiple-shift property
  $\Theta[t^n v(t)](s, u) = (-u)^n \frac{d^n}{ds^n} \Theta[v](s, u)$.

## Source correspondence

In `main.tex` (`arXiv:1905.06157v1`):
- Theorem 1.3 (eqs. 11–13, lines 290–332): `nlTransformIntegrable_causalConv`,
  `nlTransform_causalConv`, `nlTransform_causalConv_of_mem_expOrderSet`.
- Theorem 1.4 (eqs. 14–20, lines 334–376): `nlTransform_deriv_of_tendsto`,
  `nlTransform_deriv`, `nlTransform_deriv_two`, `nlTransform_deriv_three`,
  `nlTransform_iteratedDeriv_of_tendsto`, `nlTransform_iteratedDeriv`.
- Property 3 (eqs. 32–34, lines 529–550): `nlTransform_intervalIntegral`,
  `nlTransform_intervalIntegral_of_expBound`.
- Property 4 (eqs. 35–40, lines 552–605): `hasDerivAt_nlTransform`,
  `nlTransform_pow_mul`.
-/

public section

namespace Papers.arxiv_1905_06157

open MeasureTheory Set Filter
open scoped Topology

/-! ### Convolution Theorem (Theorem 1.3) -/

private lemma causalConv_kernel_eq_on_quadrant {v w : ℝ → ℝ} (σ : ℝ) {t τ : ℝ}
    (hτ : 0 < τ) :
    (Ioo (0 : ℝ) t).indicator (fun r ↦ Real.exp (-σ * t) * (v r * w (t - r))) τ =
      (Ioi (0 : ℝ)).indicator (fun r ↦ Real.exp (-σ * r) * v r) τ *
      (Ioi (0 : ℝ)).indicator (fun ϑ ↦ Real.exp (-σ * ϑ) * w ϑ) (t - τ) := by
  by_cases hτt : τ < t
  · have hsub : 0 < t - τ := sub_pos.mpr hτt
    simp only [indicator_of_mem (show τ ∈ Ioo (0 : ℝ) t from ⟨hτ, hτt⟩),
      indicator_of_mem (show τ ∈ Ioi (0 : ℝ) from hτ),
      indicator_of_mem (show t - τ ∈ Ioi (0 : ℝ) from hsub)]
    calc Real.exp (-σ * t) * (v τ * w (t - τ))
        = Real.exp (-σ * τ + -σ * (t - τ)) * (v τ * w (t - τ)) := by congr 2; ring
      _ = (Real.exp (-σ * τ) * v τ) * (Real.exp (-σ * (t - τ)) * w (t - τ)) := by
            rw [Real.exp_add]; ring
  · have hnot1 : τ ∉ Ioo (0 : ℝ) t := fun h ↦ hτt h.2
    have hnot2 : t - τ ∉ Ioi (0 : ℝ) := fun h ↦ hτt (sub_pos.mp h)
    simp [indicator_of_notMem hnot1, indicator_of_notMem hnot2]

private lemma integrable_causalConv_prod {v w : ℝ → ℝ} {s u : ℝ}
    (hv : NLTransformIntegrable v s u) (hw : NLTransformIntegrable w s u) :
    Integrable
      (fun p : ℝ × ℝ ↦ (Ioo (0 : ℝ) p.1).indicator
        (fun τ ↦ Real.exp (-(s / u) * p.1) * (v τ * w (p.1 - τ))) p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [nlTransformIntegrable_iff] at hv hw
  set σ : ℝ := s / u
  set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let f : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun τ ↦ Real.exp (-σ * τ) * v τ)
  let g : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun ϑ ↦ Real.exp (-σ * ϑ) * w ϑ)
  have hf_int : Integrable f volume := (integrable_indicator_iff measurableSet_Ioi).mpr hv
  have hg_int : Integrable g volume := (integrable_indicator_iff measurableSet_Ioi).mpr hw
  let K : ℝ × ℝ → ℝ := fun p ↦ (Ioo (0 : ℝ) p.1).indicator
    (fun τ ↦ Real.exp (-σ * p.1) * (v τ * w (p.1 - τ))) p.2
  have hK_eq : ∀ᵐ p ∂(μ.prod μ), K p = f p.2 * g (p.1 - p.2) := by
    have hmem : ∀ᵐ p ∂(μ.prod μ), p.2 ∈ Ioi (0 : ℝ) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hmem] with p hp
    exact causalConv_kernel_eq_on_quadrant σ hp
  have hprod_le : μ.prod μ ≤ volume.prod volume :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hmeas : AEStronglyMeasurable K (μ.prod μ) :=
    (((hf_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mono_measure hprod_le).mul
      ((hg_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub volume volume)).mono_measure
          hprod_le)).congr (hK_eq.mono fun _ h ↦ h.symm)
  have hfin : HasFiniteIntegral K (μ.prod μ) := by
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod]
    · have hinner : ∀ t : ℝ, (∫⁻ τ : ℝ, ‖K (t, τ)‖ₑ ∂μ) =
          ∫⁻ τ in Ioi (0 : ℝ), ‖f τ‖ₑ * ‖g (t - τ)‖ₑ := by
        intro t
        refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
        dsimp [K]
        rw [causalConv_kernel_eq_on_quadrant σ hτ, eNorm_mul]
      simp_rw [hinner]
      rw [lintegral_lintegral_swap]
      · have hswap_inner : ∀ τ : ℝ, 0 < τ →
            (∫⁻ t in Ioi (0 : ℝ), ‖f τ‖ₑ * ‖g (t - τ)‖ₑ) =
              ‖f τ‖ₑ * ∫⁻ ϑ in Ioi (0 : ℝ), ‖g ϑ‖ₑ := by
          intro τ hτ
          rw [lintegral_const_mul']
          · congr 1
            have hcongr : ∀ t ∈ Ioi (0 : ℝ), ‖g (t - τ)‖ₑ =
                (Ioi τ).indicator (fun t' ↦ ‖g (t' - τ)‖ₑ) t := by
              intro t _
              by_cases htt : τ < t
              · simp [indicator_of_mem (show t ∈ Ioi τ from htt)]
              · have hnot : t - τ ∉ Ioi (0 : ℝ) := by
                  simp only [mem_Ioi, not_lt]; linarith
                simp [g, indicator_of_notMem (show t ∉ Ioi τ from htt), indicator_of_notMem hnot]
            rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
              ← lintegral_indicator measurableSet_Ioi]
            have hshift : (Ioi τ).indicator (fun t' : ℝ ↦ ‖g (t' - τ)‖ₑ) =
                fun t' : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun ϑ ↦ ‖g ϑ‖ₑ) (t' - τ) := by
              ext t'
              by_cases htt : τ < t'
              · have hsub : 0 < t' - τ := sub_pos.mpr htt
                simp [indicator_of_mem (show t' ∈ Ioi τ from htt),
                  indicator_of_mem (show t' - τ ∈ Ioi (0 : ℝ) from hsub)]
              · have hnot : t' - τ ∉ Ioi (0 : ℝ) := by
                  simp only [mem_Ioi, not_lt]; linarith
                simp [indicator_of_notMem (show t' ∉ Ioi τ from htt), indicator_of_notMem hnot]
            have hdrop : (Ioi (0 : ℝ)).indicator
                (fun t' : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun ϑ ↦ ‖g ϑ‖ₑ) (t' - τ)) =
                fun t' : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun ϑ ↦ ‖g ϑ‖ₑ) (t' - τ) := by
              ext t'
              by_cases hsub : 0 < t' - τ
              · have ht' : 0 < t' := by linarith
                simp [indicator_of_mem (show t' ∈ Ioi (0 : ℝ) from ht')]
              · have hnot : t' - τ ∉ Ioi (0 : ℝ) := hsub
                simp [indicator_of_notMem hnot]
            rw [hshift, hdrop,
              lintegral_sub_right_eq_self (fun ϑ ↦ (Ioi (0 : ℝ)).indicator (fun r ↦ ‖g r‖ₑ) ϑ) τ,
              lintegral_indicator measurableSet_Ioi]
          · exact eNorm_ne_top
        have hg_lt : (∫⁻ ϑ in Ioi (0 : ℝ), ‖g ϑ‖ₑ) < ⊤ :=
          lt_of_le_of_lt (setLIntegral_le_lintegral _ _)
            (hasFiniteIntegral_iff_eNorm.mp hg_int.hasFiniteIntegral)
        have hf_lt : (∫⁻ τ in Ioi (0 : ℝ), ‖f τ‖ₑ) < ⊤ :=
          lt_of_le_of_lt (setLIntegral_le_lintegral _ _)
            (hasFiniteIntegral_iff_eNorm.mp hf_int.hasFiniteIntegral)
        have houter : (∫⁻ τ in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ‖f τ‖ₑ * ‖g (t - τ)‖ₑ) =
            (∫⁻ τ in Ioi (0 : ℝ), ‖f τ‖ₑ) * ∫⁻ ϑ in Ioi (0 : ℝ), ‖g ϑ‖ₑ := by
          rw [← lintegral_mul_const']
          · refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ hswap_inner τ hτ
          · exact hg_lt.ne
        rw [houter]
        exact ENNReal.mul_lt_top hf_lt hg_lt
      · exact ((hf_int.aemeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd).mono_measure hprod_le).eNorm.mul
          ((hg_int.aemeasurable.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_sub volume volume)).mono_measure hprod_le).eNorm
    · exact hmeas.eNorm
  exact ⟨hmeas, hfin⟩

/-- Integrability of the causal convolution under the NL-TI transform: if $v$ and $w$ are NL-TI
integrable at $(s, u)$, then $v * w$ is also NL-TI integrable at $(s, u)$. -/
theorem nlTransformIntegrable_causalConv {v w : ℝ → ℝ} {s u : ℝ}
    (hv : NLTransformIntegrable v s u) (hw : NLTransformIntegrable w s u) :
    NLTransformIntegrable (causalConv v w) s u := by
  have hprod := integrable_causalConv_prod hv hw
  have hleft := hprod.integral_prod_left
  rw [nlTransformIntegrable_iff]
  refine hleft.congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
    integral_const_mul, causalConv_def]

/-- Convolution theorem for the NL-TI transform: if $v$ and $w$ are NL-TI integrable at $(s, u)$,
then $\Theta[v * w](s, u) = \Theta[v](s, u)\,\Theta[w](s, u)$. -/
theorem nlTransform_causalConv {v w : ℝ → ℝ} {s u : ℝ}
    (hv : NLTransformIntegrable v s u) (hw : NLTransformIntegrable w s u) :
    nlTransform (causalConv v w) s u = nlTransform v s u * nlTransform w s u := by
  set σ : ℝ := s / u
  set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hprod := integrable_causalConv_prod hv hw
  have hlhs : nlTransform (causalConv v w) s u =
      ∫ p : ℝ × ℝ, (Ioo (0 : ℝ) p.1).indicator
        (fun τ ↦ Real.exp (-σ * p.1) * (v τ * w (p.1 - τ))) p.2 ∂(μ.prod μ) := by
    rw [integral_prod _ hprod, nlTransform_eq_integral]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
      integral_const_mul, causalConv_def]
  have hrhs : ∫ p : ℝ × ℝ, (Ioo (0 : ℝ) p.1).indicator
        (fun τ ↦ Real.exp (-σ * p.1) * (v τ * w (p.1 - τ))) p.2 ∂(μ.prod μ) =
      nlTransform v s u * nlTransform w s u := by
    rw [integral_prod_symm _ hprod, nlTransform_eq_integral, nlTransform_eq_integral,
      ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    have hinner : (∫ t in Ioi (0 : ℝ), (Ioo (0 : ℝ) t).indicator
          (fun r ↦ Real.exp (-σ * t) * (v r * w (t - r))) τ) =
        ∫ t in Ioi (0 : ℝ), (Ioi τ).indicator
          (fun t' ↦ (Real.exp (-σ * τ) * v τ) * (Real.exp (-σ * (t' - τ)) * w (t' - τ))) t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      by_cases htt : τ < t
      · rw [indicator_of_mem (show τ ∈ Ioo (0 : ℝ) t from ⟨hτ, htt⟩),
          indicator_of_mem (show t ∈ Ioi τ from htt)]
        calc Real.exp (-σ * t) * (v τ * w (t - τ))
            = Real.exp (-σ * τ + -σ * (t - τ)) * (v τ * w (t - τ)) := by congr 2; ring
          _ = (Real.exp (-σ * τ) * v τ) * (Real.exp (-σ * (t - τ)) * w (t - τ)) := by
                rw [Real.exp_add]; ring
      · rw [indicator_of_notMem (fun (h : τ ∈ Ioo (0 : ℝ) t) ↦ htt h.2),
          indicator_of_notMem (show t ∉ Ioi τ from htt)]
    rw [hinner, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi (le_of_lt hτ)), integral_const_mul]
    congr 1
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have hshift : (Ioi τ).indicator (fun t' : ℝ ↦ Real.exp (-σ * (t' - τ)) * w (t' - τ)) =
        fun t' : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun ϑ ↦ Real.exp (-σ * ϑ) * w ϑ) (t' - τ) := by
      ext t'
      by_cases htt : τ < t'
      · simp [indicator_of_mem (show t' ∈ Ioi τ from htt),
          indicator_of_mem (show t' - τ ∈ Ioi (0 : ℝ) from sub_pos.mpr htt)]
      · have hnot : t' - τ ∉ Ioi (0 : ℝ) := by
          simp only [mem_Ioi, not_lt]; linarith
        simp [indicator_of_notMem (show t' ∉ Ioi τ from htt), indicator_of_notMem hnot]
    rw [hshift, integral_sub_right_eq_self
      (fun ϑ : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun r ↦ Real.exp (-σ * r) * w r) ϑ) τ]
  rw [hlhs, hrhs]

/-- Convolution theorem for measurable functions in `ExpOrderSet`: if $v, w$ are measurable on
$(0, \infty)$ with exponential bounds $|v(t)| < C_1 e^{t / \xi_2}$ and
$|w(t)| < C_2 e^{t / \eta_2}$ for $t \ge 0$, then
$\Theta[v * w](s, u) = \Theta[v](s, u)\,\Theta[w](s, u)$ for $s / u > \max(1/\xi_2, 1/\eta_2)$. -/
theorem nlTransform_causalConv_of_mem_expOrderSet {v w : ℝ → ℝ}
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Ioi 0)))
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioi 0)))
    {C₁ ξ₂ C₂ η₂ s u : ℝ}
    (hv : ∀ t ≥ 0, |v t| < C₁ * Real.exp (t / ξ₂))
    (hw : ∀ t ≥ 0, |w t| < C₂ * Real.exp (t / η₂))
    (hs₁ : 1 / ξ₂ < s / u) (hs₂ : 1 / η₂ < s / u) :
    nlTransform (causalConv v w) s u = nlTransform v s u * nlTransform w s u :=
  nlTransform_causalConv
    (nlTransformIntegrable_of_mem_expOrderSet hv_meas hs₁ hv)
    (nlTransformIntegrable_of_mem_expOrderSet hw_meas hs₂ hw)

/-! ### Derivatives of the NL-TI Transform (Theorem 1.4) -/

private lemma tendsto_exp_neg_mul_zero_of_integrableOn_of_tendsto {f : ℝ → ℝ} {σ f₀ : ℝ}
    (hf_lim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 f₀))
    (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-σ * t) * f t) (Ioi 0))
    (hf'_int : IntegrableOn (fun t ↦ Real.exp (-σ * t) * deriv f t) (Ioi 0)) :
    Tendsto (fun t ↦ Real.exp (-σ * t) * f t) atTop (𝓝 0) ∧
      (∫ t in Ioi (0 : ℝ), (Real.exp (-σ * t) * deriv f t - σ * (Real.exp (-σ * t) * f t))) =
        -f₀ := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-σ * t) * f t
  let g' : ℝ → ℝ := fun t ↦ Real.exp (-σ * t) * deriv f t - σ * g t
  have hg_lim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 f₀) := by
    have hexp0 :
        Tendsto (fun t : ℝ ↦ Real.exp (-σ * t)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-σ * 0))) :=
      ((Continuous.continuousAt
        (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-σ * t))).tendsto).mono_left
        nhdsWithin_le_nhds
    simpa [g] using hexp0.mul hf_lim
  have hg'_int : IntegrableOn g' (Ioi 0) := hf'_int.sub (hf_int.const_mul σ)
  have hftc_ab : ∀ {a b : ℝ}, 0 < a → a ≤ b → (∫ t in a..b, g' t) = g b - g a := by
    intro a b ha hab
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) ?_
    · have ht_pos : 0 < t := lt_of_lt_of_le ha (uIcc_of_le hab ▸ ht).1
      have hfd : HasDerivAt f (deriv f t) t :=
        hf_diff.hasDerivAt (Ioi_mem_nhds ht_pos)
      have hed : HasDerivAt (fun x : ℝ ↦ Real.exp (-σ * x))
          (Real.exp (-σ * t) * (-σ * 1)) t :=
        ((hasDerivAt_id t).const_mul (-σ)).exp
      refine (hed.mul hfd).congr_deriv ?_
      dsimp [g', g]; ring
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact hg'_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le))
  have hftc_0b : ∀ {b : ℝ}, 0 < b → (∫ t in Ioc (0 : ℝ) b, g' t) = g b - f₀ := by
    intro b hb
    have hlim_rhs : Tendsto (fun a : ℝ ↦ g b - g a) (𝓝[>] (0 : ℝ)) (𝓝 (g b - f₀)) :=
      tendsto_const_nhds.sub hg_lim
    have hlim_lhs : Tendsto (fun a : ℝ ↦ ∫ t in a..b, g' t) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ t in Ioc (0 : ℝ) b, g' t)) := by
      have hev : (fun a : ℝ ↦ ∫ t in a..b, g' t) =ᶠ[𝓝[>] (0 : ℝ)]
          fun a : ℝ ↦ ∫ t in Ioc (0 : ℝ) b, (Ioc a b).indicator g' t := by
        filter_upwards [Ioo_mem_nhdsGT hb] with a ha
        rw [intervalIntegral.integral_of_le ha.2.le, setIntegral_indicator measurableSet_Ioc,
          inter_eq_right.mpr (Ioc_subset_Ioc_left ha.1.le)]
      rw [tendsto_congr' hev]
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g' t‖) ?_ ?_ ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT hb] with a _
        exact ((hg'_int.mono_set Ioc_subset_Ioi_self).indicator
          measurableSet_Ioc).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT hb] with a _
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
        exact norm_indicator_le_norm_self g' t
      · exact (hg'_int.mono_set Ioc_subset_Ioi_self).norm
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hev_ind : (fun a : ℝ ↦ (Ioc a b).indicator g' t) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ g' t := by
          filter_upwards [Ioo_mem_nhdsGT ht.1] with a ha
          exact indicator_of_mem (show t ∈ Ioc a b from ⟨ha.2, ht.2⟩) g'
        exact tendsto_const_nhds.congr' hev_ind.symm
    have hev_eq : (fun a : ℝ ↦ ∫ t in a..b, g' t) =ᶠ[𝓝[>] (0 : ℝ)] fun a : ℝ ↦ g b - g a := by
      filter_upwards [Ioo_mem_nhdsGT hb] with a ha
      exact hftc_ab ha.1 ha.2.le
    exact tendsto_nhds_unique (hlim_lhs.congr' hev_eq) hlim_rhs
  have hlim_top : Tendsto g atTop (𝓝 (f₀ + ∫ t in Ioi (0 : ℝ), g' t)) := by
    have hlim_int : Tendsto (fun b : ℝ ↦ ∫ t in Ioc (0 : ℝ) b, g' t) atTop
        (𝓝 (∫ t in Ioi (0 : ℝ), g' t)) := by
      have heq : (fun b : ℝ ↦ ∫ t in Ioc (0 : ℝ) b, g' t) =
          fun b : ℝ ↦ ∫ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) b).indicator g' t := by
        ext b
        rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
      rw [heq]
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g' t‖) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun b ↦
          (hg'_int.indicator measurableSet_Ioc).aestronglyMeasurable
      · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun t ↦
          norm_indicator_le_norm_self g' t
      · exact hg'_int.norm
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hev_ind : (fun b : ℝ ↦ (Ioc (0 : ℝ) b).indicator g' t) =ᶠ[atTop] fun _ ↦ g' t := by
          filter_upwards [eventually_ge_atTop t] with b hb
          exact indicator_of_mem (show t ∈ Ioc (0 : ℝ) b from ⟨ht, hb⟩) g'
        exact tendsto_const_nhds.congr' hev_ind.symm
    have hev_g : g =ᶠ[atTop] fun b : ℝ ↦ f₀ + ∫ t in Ioc (0 : ℝ) b, g' t := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      linarith [hftc_0b hb]
    exact (tendsto_const_nhds.add hlim_int).congr' hev_g.symm
  set L : ℝ := f₀ + ∫ t in Ioi (0 : ℝ), g' t
  have hL : L = 0 := by
    by_contra hne
    have hpos : 0 < |L| / 2 := half_pos (abs_pos.mpr hne)
    rw [Metric.tendsto_atTop] at hlim_top
    obtain ⟨M, hM⟩ := hlim_top (|L| / 2) hpos
    let M₀ : ℝ := max M 1
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ |L| / 2) (Ioi M₀) := by
      refine (hf_int.mono_set (Ioi_subset_Ioi hM₀_pos.le)).norm.mono'
        aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hdist := hM t (le_trans (le_max_left M 1) (le_of_lt ht))
      rw [Real.dist_eq] at hdist
      have habs : |L| - |g t| ≤ |g t - L| := by
        simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub L (g t)
      rw [Real.norm_eq_abs, abs_of_pos hpos, Real.norm_eq_abs]
      linarith
    have hnot : ¬ IntegrableOn (fun _ : ℝ ↦ |L| / 2) (Ioi M₀) := by
      rw [integrableOn_const_iff]
      push Not
      exact ⟨eNorm_ne_zero.mpr (ne_of_gt hpos), by simp⟩
    exact hnot hconst_int
  refine ⟨hL ▸ hlim_top, ?_⟩
  linarith

/-- First derivative property of the NL-TI transform using the right-hand limit $v(0+)$:
$\Theta[v'](s, u) = \frac{s}{u} \Theta[v](s, u) - v_0$ when $\lim_{t \to 0^+} v(t) = v_0$. -/
theorem nlTransform_deriv_of_tendsto {v : ℝ → ℝ} {v₀ s u : ℝ}
    (hv_lim : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 v₀))
    (hv_diff : DifferentiableOn ℝ v (Ioi 0))
    (hv_int : NLTransformIntegrable v s u)
    (hv'_int : NLTransformIntegrable (deriv v) s u) :
    nlTransform (deriv v) s u = (s / u) * nlTransform v s u - v₀ := by
  rw [nlTransformIntegrable_iff] at hv_int hv'_int
  have h := (tendsto_exp_neg_mul_zero_of_integrableOn_of_tendsto
    hv_lim hv_diff hv_int hv'_int).2
  rw [integral_sub hv'_int (hv_int.const_mul (s / u)), integral_const_mul,
    ← nlTransform_eq_integral, ← nlTransform_eq_integral] at h
  linarith

/-- First derivative property of the NL-TI transform:
$\Theta[v'](s, u) = \frac{s}{u} \Theta[v](s, u) - v(0)$. -/
theorem nlTransform_deriv {v : ℝ → ℝ} {s u : ℝ}
    (hv_cont : ContinuousOn v (Ici 0))
    (hv_diff : DifferentiableOn ℝ v (Ioi 0))
    (hv_int : NLTransformIntegrable v s u)
    (hv'_int : NLTransformIntegrable (deriv v) s u) :
    nlTransform (deriv v) s u = (s / u) * nlTransform v s u - v 0 :=
  nlTransform_deriv_of_tendsto
    ((hv_cont.continuousWithinAt le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
    hv_diff hv_int hv'_int

/-- Second derivative property of the NL-TI transform:
$\Theta[v''](s, u) = \frac{s^2}{u^2} \Theta[v](s, u) - \frac{s}{u} v(0) - v'(0)$. -/
theorem nlTransform_deriv_two {v : ℝ → ℝ} {s u : ℝ}
    (hv_cont : ContinuousOn v (Ici 0))
    (hv'_cont : ContinuousOn (deriv v) (Ici 0))
    (hv_diff : DifferentiableOn ℝ v (Ioi 0))
    (hv'_diff : DifferentiableOn ℝ (deriv v) (Ioi 0))
    (hv_int : NLTransformIntegrable v s u)
    (hv'_int : NLTransformIntegrable (deriv v) s u)
    (hv''_int : NLTransformIntegrable (iteratedDeriv 2 v) s u) :
    nlTransform (iteratedDeriv 2 v) s u =
      (s ^ 2 / u ^ 2) * nlTransform v s u - (s / u) * v 0 - deriv v 0 := by
  have h2 : iteratedDeriv 2 v = deriv (deriv v) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2, nlTransform_deriv hv'_cont hv'_diff hv'_int (h2 ▸ hv''_int),
    nlTransform_deriv hv_cont hv_diff hv_int hv'_int]
  ring

/-- Third derivative property of the NL-TI transform:
$\Theta[v'''](s, u) = \frac{s^3}{u^3} \Theta[v](s, u) - \frac{s^2}{u^2} v(0) -
\frac{s}{u} v'(0) - v''(0)$. -/
theorem nlTransform_deriv_three {v : ℝ → ℝ} {s u : ℝ}
    (hv_cont : ContinuousOn v (Ici 0))
    (hv'_cont : ContinuousOn (deriv v) (Ici 0))
    (hv''_cont : ContinuousOn (iteratedDeriv 2 v) (Ici 0))
    (hv_diff : DifferentiableOn ℝ v (Ioi 0))
    (hv'_diff : DifferentiableOn ℝ (deriv v) (Ioi 0))
    (hv''_diff : DifferentiableOn ℝ (iteratedDeriv 2 v) (Ioi 0))
    (hv_int : NLTransformIntegrable v s u)
    (hv'_int : NLTransformIntegrable (deriv v) s u)
    (hv''_int : NLTransformIntegrable (iteratedDeriv 2 v) s u)
    (hv'''_int : NLTransformIntegrable (iteratedDeriv 3 v) s u) :
    nlTransform (iteratedDeriv 3 v) s u =
      (s ^ 3 / u ^ 3) * nlTransform v s u - (s ^ 2 / u ^ 2) * v 0 -
        (s / u) * deriv v 0 - iteratedDeriv 2 v 0 := by
  have h3 : iteratedDeriv 3 v = deriv (iteratedDeriv 2 v) := iteratedDeriv_succ
  rw [h3, nlTransform_deriv hv''_cont hv''_diff hv''_int (h3 ▸ hv'''_int),
    nlTransform_deriv_two hv_cont hv'_cont hv_diff hv'_diff hv_int hv'_int hv''_int]
  ring

/-- General $n$-th derivative property of the NL-TI transform using right-hand limits
$\lim_{t \to 0^+} v^{(k)}(t) = v_0(k)$:
$\Theta[v^{(n)}](s, u) = \left(\frac{s}{u}\right)^n \Theta[v](s, u) -
\sum_{k=0}^{n-1} \left(\frac{s}{u}\right)^{n - (k + 1)} v_0(k)$. -/
theorem nlTransform_iteratedDeriv_of_tendsto (v : ℝ → ℝ) (v₀ : ℕ → ℝ) (n : ℕ) (s u : ℝ)
    (hv_lim : ∀ k < n, Tendsto (iteratedDeriv k v) (𝓝[>] (0 : ℝ)) (𝓝 (v₀ k)))
    (hv_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k v) (Ioi 0))
    (hv_int : ∀ k ≤ n, NLTransformIntegrable (iteratedDeriv k v) s u) :
    nlTransform (iteratedDeriv n v) s u =
      (s / u) ^ n * nlTransform v s u -
        ∑ k ∈ Finset.range n, (s / u) ^ (n - (k + 1)) * v₀ k := by
  induction n with
  | zero =>
    simp
  | succ m ihm =>
    have hstep : iteratedDeriv (m + 1) v = deriv (iteratedDeriv m v) := iteratedDeriv_succ
    rw [hstep, nlTransform_deriv_of_tendsto (hv_lim m (Nat.lt_succ_self m))
      (hv_diff m (Nat.lt_succ_self m)) (hv_int m (Nat.le_succ m))
      (hstep ▸ hv_int (m + 1) le_rfl)]
    rw [ihm (fun k hk ↦ hv_lim k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hv_diff k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hv_int k (Nat.le_succ_of_le hk))]
    rw [Finset.sum_range_succ, mul_sub, Finset.mul_sum, ← mul_assoc, ← pow_succ']
    have hsum_congr : ∑ k ∈ Finset.range m,
          (s / u) * ((s / u) ^ (m - (k + 1)) * v₀ k) =
        ∑ k ∈ Finset.range m, (s / u) ^ (m + 1 - (k + 1)) * v₀ k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.mp hk
      have hexp : m + 1 - (k + 1) = (m - (k + 1)) + 1 := by omega
      rw [hexp, pow_succ']; ring
    rw [hsum_congr]
    simp only [Nat.sub_self, pow_zero, one_mul]
    ring

/-- General $n$-th derivative property of the NL-TI transform:
$\Theta[v^{(n)}](s, u) = \left(\frac{s}{u}\right)^n \Theta[v](s, u) -
\sum_{k=0}^{n-1} \left(\frac{s}{u}\right)^{n - (k + 1)} v^{(k)}(0)$. -/
theorem nlTransform_iteratedDeriv (v : ℝ → ℝ) (n : ℕ) (s u : ℝ)
    (hv_cont : ∀ k < n, ContinuousOn (iteratedDeriv k v) (Ici 0))
    (hv_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k v) (Ioi 0))
    (hv_int : ∀ k ≤ n, NLTransformIntegrable (iteratedDeriv k v) s u) :
    nlTransform (iteratedDeriv n v) s u =
      (s / u) ^ n * nlTransform v s u -
        ∑ k ∈ Finset.range n, (s / u) ^ (n - (k + 1)) * iteratedDeriv k v 0 :=
  nlTransform_iteratedDeriv_of_tendsto v (fun k ↦ iteratedDeriv k v 0) n s u
    (fun k hk ↦ ((hv_cont k hk).continuousWithinAt le_rfl).mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self))
    hv_diff hv_int

/-! ### Integral Property (Property 3) -/

/-- NL-TI transform of the indefinite integral $w(t) = \int_0^t v(\zeta)\,d\zeta$:
$\Theta\bigl[\int_0^t v(\zeta)\,d\zeta\bigr](s, u) = \frac{u}{s} \Theta[v](s, u)$
for $s \ne 0$ and $u \ne 0$. -/
theorem nlTransform_intervalIntegral {v : ℝ → ℝ} {s u : ℝ} (hs : s ≠ 0) (hu : u ≠ 0)
    (hv_cont : ContinuousOn v (Ici 0))
    (hv_int : NLTransformIntegrable v s u)
    (hw_int : NLTransformIntegrable (fun t ↦ ∫ ζ in (0 : ℝ)..t, v ζ) s u) :
    nlTransform (fun t ↦ ∫ ζ in (0 : ℝ)..t, v ζ) s u = (u / s) * nlTransform v s u := by
  let w : ℝ → ℝ := fun t ↦ ∫ ζ in (0 : ℝ)..t, v ζ
  have hw0 : w 0 = 0 := intervalIntegral.integral_same
  have hw_cont : ContinuousOn w (Ici 0) := by
    intro t ht
    have hcc : ContinuousOn (fun x ↦ ∫ ζ in Icc (0 : ℝ) x, v ζ) (Icc 0 (t + 1)) :=
      intervalIntegral.continuousOn_primitive_Icc
        ((hv_cont.mono Icc_subset_Ici_self).integrableOn_Icc)
    have hcc' : ContinuousOn w (Icc 0 (t + 1)) := by
      refine hcc.congr fun x hx ↦ ?_
      dsimp [w]
      rw [intervalIntegral.integral_of_le hx.1, integral_Icc_eq_integral_Ioc]
    have hsub : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t := by
      rw [mem_nhdsWithin]
      refine ⟨Iio (t + 1), isOpen_Iio, by simp, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
    exact (hcc' t ⟨ht, by linarith⟩).mono_left (nhdsWithin_le_iff.mpr hsub)
  have hw_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt w (v t) t := by
    intro t ht
    have hcont_at : ContinuousAt v t := hv_cont.continuousAt (Ici_mem_nhds ht)
    have hint : IntervalIntegrable v volume 0 t :=
      (hv_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_of_lt ht)
    have hsm : StronglyMeasurableAtFilter v (𝓝 t) volume :=
      ⟨Ioi 0, Ioi_mem_nhds ht,
        (hv_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
    exact intervalIntegral.integral_hasDerivAt_right hint hsm hcont_at
  have hw_diff : DifferentiableOn ℝ w (Ioi 0) :=
    fun t ht ↦ (hw_deriv t ht).differentiableAt.differentiableWithinAt
  have hderiv_eq : EqOn (deriv w) v (Ioi 0) :=
    fun t ht ↦ (hw_deriv t ht).deriv
  have hw'_int : NLTransformIntegrable (deriv w) s u := by
    rw [nlTransformIntegrable_iff] at hv_int ⊢
    exact hv_int.congr_fun
      (fun t ht ↦ by rw [hderiv_eq ht]) measurableSet_Ioi
  have hstep := nlTransform_deriv hw_cont hw_diff hw_int hw'_int
  rw [hw0, sub_zero] at hstep
  have hnl_eq : nlTransform (deriv w) s u = nlTransform v s u := by
    rw [nlTransform_eq_integral, nlTransform_eq_integral]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hderiv_eq ht]
  rw [hnl_eq] at hstep
  have hsu : s / u ≠ 0 := div_ne_zero hs hu
  calc nlTransform w s u
      = (u / s) * ((s / u) * nlTransform w s u) := by field_simp [hs, hu]
    _ = (u / s) * nlTransform v s u := by rw [← hstep]

/-- Sufficient exponential-bound version of Property 3: if $v$ is continuous on $[0, \infty)$ with
$|v(t)| \le C e^{\beta t}$ for $t \ge 0$, then
$\Theta\bigl[\int_0^t v(\zeta)\,d\zeta\bigr](s, u) = \frac{u}{s} \Theta[v](s, u)$
whenever $s \ne 0$, $u \ne 0$, $0 < s / u$, and $\beta < s / u$. -/
theorem nlTransform_intervalIntegral_of_expBound {v : ℝ → ℝ} {C β s u : ℝ}
    (hs : s ≠ 0) (hu : u ≠ 0) (hsu : 0 < s / u) (hβ : β < s / u)
    (hv_cont : ContinuousOn v (Ici 0))
    (hbound : ∀ t ≥ 0, |v t| ≤ C * Real.exp (β * t)) :
    nlTransform (fun t ↦ ∫ ζ in (0 : ℝ)..t, v ζ) s u = (u / s) * nlTransform v s u := by
  have hv_int : NLTransformIntegrable v s u :=
    nlTransformIntegrable_of_integrableOn_expBound le_rfl hβ
      ((hv_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      (by rw [Ioo_self]; exact integrableOn_empty) hbound
  let γ₁ : ℝ := (max β 0 + s / u) / 2
  let γ₂ : ℝ := (γ₁ + s / u) / 2
  have hβ_lt_γ₁ : β < γ₁ := by
    dsimp [γ₁]
    linarith [le_max_left β 0, max_lt hβ hsu]
  have hγ₁_pos : 0 < γ₁ := by
    dsimp [γ₁]
    linarith [le_max_right β 0, max_lt hβ hsu]
  have hγ₁_lt_γ₂ : γ₁ < γ₂ := by dsimp [γ₂, γ₁]; linarith [max_lt hβ hsu]
  have hγ₂_lt_su : γ₂ < s / u := by dsimp [γ₂, γ₁]; linarith [max_lt hβ hsu]
  have hδ : 0 < γ₂ - γ₁ := sub_pos.mpr hγ₁_lt_γ₂
  let w : ℝ → ℝ := fun t ↦ ∫ ζ in (0 : ℝ)..t, v ζ
  have hw_cont : ContinuousOn w (Ici 0) := by
    intro t ht
    have hcc : ContinuousOn (fun x ↦ ∫ ζ in Icc (0 : ℝ) x, v ζ) (Icc 0 (t + 1)) :=
      intervalIntegral.continuousOn_primitive_Icc
        ((hv_cont.mono Icc_subset_Ici_self).integrableOn_Icc)
    have hcc' : ContinuousOn w (Icc 0 (t + 1)) := by
      refine hcc.congr fun x hx ↦ ?_
      dsimp [w]
      rw [intervalIntegral.integral_of_le hx.1, integral_Icc_eq_integral_Ioc]
    have hsub : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t := by
      rw [mem_nhdsWithin]
      refine ⟨Iio (t + 1), isOpen_Iio, by simp, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
    exact (hcc' t ⟨ht, by linarith⟩).mono_left (nhdsWithin_le_iff.mpr hsub)
  have hC_nonneg : 0 ≤ C := by
    have h0 := hbound 0 le_rfl
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  have hw_bound : ∀ t ≥ 0, |w t| ≤ (C / (γ₂ - γ₁)) * Real.exp (γ₂ * t) := by
    intro t ht
    have hint1 : IntervalIntegrable v volume 0 t :=
      (hv_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
    have hint2 : IntervalIntegrable (fun _ : ℝ ↦ C * Real.exp (γ₁ * t)) volume 0 t :=
      intervalIntegrable_const
    have hle : |w t| ≤ ∫ _ in (0 : ℝ)..t, C * Real.exp (γ₁ * t) := by
      calc |w t| ≤ ∫ ζ in (0 : ℝ)..t, |v ζ| :=
            intervalIntegral.abs_integral_le_integral_abs ht
        _ ≤ ∫ _ in (0 : ℝ)..t, C * Real.exp (γ₁ * t) := by
            refine intervalIntegral.integral_mono_on ht hint1.abs hint2 fun ζ hζ ↦ ?_
            have hβγ : β * ζ ≤ γ₁ * t := by
              calc β * ζ ≤ γ₁ * ζ := mul_le_mul_of_nonneg_right hβ_lt_γ₁.le hζ.1
                _ ≤ γ₁ * t := mul_le_mul_of_nonneg_left hζ.2 hγ₁_pos.le
            exact le_trans (hbound ζ hζ.1)
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hβγ) hC_nonneg)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    have hexp_lin : t ≤ Real.exp ((γ₂ - γ₁) * t) / (γ₂ - γ₁) := by
      have h1 := Real.add_one_le_exp ((γ₂ - γ₁) * t)
      rw [le_div_iff₀ hδ]
      linarith
    calc |w t| ≤ t * (C * Real.exp (γ₁ * t)) := hle
      _ ≤ (Real.exp ((γ₂ - γ₁) * t) / (γ₂ - γ₁)) * (C * Real.exp (γ₁ * t)) :=
          mul_le_mul_of_nonneg_right hexp_lin (by positivity)
      _ = (C / (γ₂ - γ₁)) * (Real.exp ((γ₂ - γ₁) * t) * Real.exp (γ₁ * t)) := by ring
      _ = (C / (γ₂ - γ₁)) * Real.exp (γ₂ * t) := by
          rw [← Real.exp_add]; congr 2; ring
  have hw_int : NLTransformIntegrable w s u :=
    nlTransformIntegrable_of_integrableOn_expBound le_rfl hγ₂_lt_su
      ((hw_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      (by rw [Ioo_self]; exact integrableOn_empty) hw_bound
  exact nlTransform_intervalIntegral hs hu hv_cont hv_int hw_int

/-! ### Multiple-Shift Property (Property 4) -/

private lemma pow_mul_exp_bound {C β γ : ℝ} (hC : 0 ≤ C) (hβγ : β < γ) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    t ^ n * (C * Real.exp (β * t)) ≤
      (C * (n.factorial : ℝ) / (γ - β) ^ n) * Real.exp (γ * t) := by
  have hδ : 0 < γ - β := sub_pos.mpr hβγ
  have h1 := Real.pow_div_factorial_le_exp ((γ - β) * t) (by positivity) n
  have hn_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h2 : t ^ n ≤ ((n.factorial : ℝ) / (γ - β) ^ n) * Real.exp ((γ - β) * t) := by
    rw [mul_pow] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 hn_pos.le
    rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ n)]
    linarith [mul_comm ((γ - β) ^ n) (t ^ n)]
  calc t ^ n * (C * Real.exp (β * t))
      ≤ (((n.factorial : ℝ) / (γ - β) ^ n) * Real.exp ((γ - β) * t)) *
          (C * Real.exp (β * t)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (C * (n.factorial : ℝ) / (γ - β) ^ n) *
          (Real.exp ((γ - β) * t) * Real.exp (β * t)) := by ring
    _ = (C * (n.factorial : ℝ) / (γ - β) ^ n) * Real.exp (γ * t) := by
        rw [← Real.exp_add]; congr 2; ring

/-- First-order frequency derivative of the NL-TI transform:
$\frac{\partial}{\partial s} \Theta[v](s, u) = -\frac{1}{u} \Theta[t v(t)](s, u)$
for $u > 0$ and $\beta u < s$. -/
theorem hasDerivAt_nlTransform {v : ℝ → ℝ} {C β s u : ℝ}
    (hmeas : AEStronglyMeasurable v (volume.restrict (Ioi 0)))
    (hu : 0 < u) (hβ : β * u < s)
    (hbound : ∀ t ≥ 0, |v t| ≤ C * Real.exp (β * t)) :
    HasDerivAt (fun s' ↦ nlTransform v s' u)
      (-(1 / u) * nlTransform (fun t ↦ t * v t) s u) s := by
  have hC_nonneg : 0 ≤ C := by
    have h0 := hbound 0 le_rfl
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  set δ : ℝ := (s - β * u) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hβ)
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun s' t ↦ Real.exp (-(s' / u) * t) * v t
  let F' : ℝ → ℝ → ℝ := fun s' t ↦ -(1 / u) * (Real.exp (-(s' / u) * t) * (t * v t))
  set γ : ℝ := β + δ / (2 * u)
  have hβ_lt_γ : β < γ := lt_add_of_pos_right β (div_pos hδ (by positivity))
  have hγ_lt : γ < (s - δ) / u := by
    dsimp [γ, δ]
    rw [lt_div_iff₀ hu]
    field_simp [hu.ne']
    linarith
  let M : ℝ := (1 / u) * (C * (1 : ℕ).factorial / (γ - β) ^ 1)
  let bound : ℝ → ℝ := fun t ↦ M * Real.exp (-(((s - δ) / u - γ) * t))
  have hF_int : Integrable (F s) μ := by
    have h1 := nlTransformIntegrable_of_integrableOn_expBound le_rfl
      ((lt_div_iff₀ hu).mpr hβ) hmeas (by rw [Ioo_self]; exact integrableOn_empty) hbound
    rwa [nlTransformIntegrable_iff] at h1
  have hbound_int : Integrable bound μ := by
    have hneg : -((s - δ) / u - γ) < 0 := by linarith
    have h1 : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-((s - δ) / u - γ) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi hneg 0).const_mul M
    refine h1.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp [bound]; ring_nf
  have hF_meas : ∀ᶠ s' in 𝓝 s, AEStronglyMeasurable (F s') μ := by
    filter_upwards [Metric.ball_mem_nhds s hδ] with s' hs'
    rw [Metric.mem_ball, Real.dist_eq] at hs'
    have hβ' : β < s' / u := by
      rw [lt_div_iff₀ hu]
      dsimp [δ] at hs'
      linarith [(abs_lt.mp hs').1]
    have h1 := nlTransformIntegrable_of_integrableOn_expBound le_rfl hβ' hmeas
      (by rw [Ioo_self]; exact integrableOn_empty) hbound
    rw [nlTransformIntegrable_iff] at h1
    exact h1.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    have h1 := ((Continuous.aestronglyMeasurable
      (show Continuous (fun t : ℝ ↦ Real.exp (-(s / u) * t) * t) by fun_prop)).mul hmeas).const_mul
        (-(1 / u))
    refine h1.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp [F']; ring
  have h_bound : ∀ᵐ t ∂μ, ∀ s' ∈ Metric.ball s δ, ‖F' s' t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s' hs'
    rw [Metric.mem_ball, Real.dist_eq] at hs'
    have hs'_ge : s - δ ≤ s' := by linarith [(abs_lt.mp hs').1]
    have hdiv_le : (s - δ) / u ≤ s' / u := div_le_div_of_nonneg_right hs'_ge hu.le
    have hpow := pow_mul_exp_bound hC_nonneg hβ_lt_γ 1 (le_of_lt ht)
    simp only [pow_one] at hpow M
    simp only [F', bound, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (one_div_pos.mpr hu), abs_of_pos (Real.exp_pos _), abs_of_pos ht]
    have hu_pos : 0 ≤ 1 / u := (one_div_pos.mpr hu).le
    have hexp_pos : 0 ≤ Real.exp (-((s - δ) / u) * t) := (Real.exp_pos _).le
    have ht_nonneg : 0 ≤ t := ht.le
    calc (1 / u) * (Real.exp (-(s' / u) * t) * (t * |v t|))
        ≤ (1 / u) * (Real.exp (-((s - δ) / u) * t) * (t * (C * Real.exp (β * t)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) hexp_pos) hu_pos
          · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hdiv_le) ht_nonneg)
          · exact mul_le_mul_of_nonneg_left (hbound t ht_nonneg) ht_nonneg
      _ ≤ (1 / u) * (Real.exp (-((s - δ) / u) * t) *
            ((C * (1 : ℕ).factorial / (γ - β)) * Real.exp (γ * t))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hexp_pos) hu_pos
      _ = M * (Real.exp (-((s - δ) / u) * t) * Real.exp (γ * t)) := by dsimp [M]; ring
      _ = M * Real.exp (-(((s - δ) / u - γ) * t)) := by rw [← Real.exp_add]; congr 2; ring
  have h_diff : ∀ᵐ t ∂μ, ∀ s' ∈ Metric.ball s δ, HasDerivAt (F · t) (F' s' t) s' := by
    refine Eventually.of_forall fun t s' _ ↦ ?_
    have hlin : HasDerivAt (fun x : ℝ ↦ -(x / u) * t) (-(t / u)) s' := by
      have h1 := ((hasDerivAt_id s').div_const u).neg.mul_const t
      refine h1.congr_deriv ?_
      ring
    have hmul := hlin.exp.mul_const (v t)
    refine hmul.congr_deriv ?_
    dsimp [F']; ring
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s hδ) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hint_eq : (∫ t, F' s t ∂μ) = -(1 / u) * nlTransform (fun t ↦ t * v t) s u := by
    dsimp [F', μ]
    rw [integral_const_mul, nlTransform_eq_integral]
  have hF_eq : (fun s' ↦ ∫ t, F s' t ∂μ) = fun s' ↦ nlTransform v s' u := by
    ext s'; dsimp [F, μ]; rw [nlTransform_eq_integral]
  rw [hF_eq, hint_eq] at key
  exact key

/-- Multiple-shift property of the NL-TI transform:
$\Theta[t^n v(t)](s, u) = (-u)^n \frac{d^n}{ds^n} \Theta[v](s, u)$
for $u > 0$ and $\beta u < s$. -/
theorem nlTransform_pow_mul {v : ℝ → ℝ} {C β s u : ℝ} (n : ℕ)
    (hmeas : AEStronglyMeasurable v (volume.restrict (Ioi 0)))
    (hu : 0 < u) (hβ : β * u < s)
    (hbound : ∀ t ≥ 0, |v t| ≤ C * Real.exp (β * t)) :
    nlTransform (fun t ↦ t ^ n * v t) s u =
      (-u) ^ n * iteratedDeriv n (fun s' ↦ nlTransform v s' u) s := by
  have hC_nonneg : 0 ≤ C := by
    have h0 := hbound 0 le_rfl
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  have hiter : ∀ (m : ℕ) {β₀ s₀ : ℝ}, β₀ * u < s₀ →
      (∀ t ≥ 0, |v t| ≤ C * Real.exp (β₀ * t)) →
      iteratedDeriv m (fun s' ↦ nlTransform v s' u) s₀ =
        (-1 / u) ^ m * nlTransform (fun t ↦ t ^ m * v t) s₀ u := by
    intro m
    induction m with
    | zero =>
      intro β₀ s₀ _ _
      simp
    | succ m ihm =>
      intro β₀ s₀ hβ₀ hb₀
      set β₁ : ℝ := (β₀ + s₀ / u) / 2
      have hβ₀_lt_β₁ : β₀ < β₁ := by
        dsimp [β₁]
        have h1 : β₀ < s₀ / u := (lt_div_iff₀ hu).mpr hβ₀
        linarith
      have hβ₁_lt_s₀ : β₁ * u < s₀ := by
        have h1 : β₀ < s₀ / u := (lt_div_iff₀ hu).mpr hβ₀
        have h2 : β₁ < s₀ / u := by dsimp [β₁]; linarith
        exact (lt_div_iff₀ hu).mp h2
      rw [iteratedDeriv_succ]
      have hev : (fun s' ↦ iteratedDeriv m (fun s'' ↦ nlTransform v s'' u) s') =ᶠ[𝓝 s₀]
          fun s' ↦ (-1 / u) ^ m * nlTransform (fun t ↦ t ^ m * v t) s' u := by
        filter_upwards [Ioi_mem_nhds hβ₁_lt_s₀] with s' hs'
        exact ihm (lt_trans (mul_lt_mul_of_pos_right hβ₀_lt_β₁ hu) hs') hb₀
      rw [hev.deriv_eq]
      have hm_meas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ m * v t) (volume.restrict (Ioi 0)) :=
        (Continuous.aestronglyMeasurable (by fun_prop)).mul hmeas
      have hm_bound : ∀ t ≥ 0, |t ^ m * v t| ≤
          (C * (m.factorial : ℝ) / (β₁ - β₀) ^ m) * Real.exp (β₁ * t) := by
        intro t ht
        rw [abs_mul, abs_of_nonneg (pow_nonneg ht m)]
        exact le_trans (mul_le_mul_of_nonneg_left (hb₀ t ht) (pow_nonneg ht m))
          (pow_mul_exp_bound hC_nonneg hβ₀_lt_β₁ m ht)
      have hd := (hasDerivAt_nlTransform hm_meas hu hβ₁_lt_s₀ hm_bound).const_mul ((-1 / u) ^ m)
      change deriv (fun y ↦ (-1 / u) ^ m * nlTransform (fun t ↦ t ^ m * v t) y u) s₀ = _
      rw [hd.deriv]
      have hfn : (fun t : ℝ ↦ t * (t ^ m * v t)) = fun t : ℝ ↦ t ^ (m + 1) * v t := by
        ext t; rw [pow_succ']; ring
      rw [hfn, pow_succ']
      ring
  rw [hiter n hβ hbound]
  have hcancel : (-u) ^ n * (-1 / u) ^ n = 1 := by
    rw [← mul_pow]
    have h1 : -u * (-1 / u) = 1 := by field_simp [hu.ne']
    rw [h1, one_pow]
  calc nlTransform (fun t ↦ t ^ n * v t) s u
      = 1 * nlTransform (fun t ↦ t ^ n * v t) s u := (one_mul _).symm
    _ = ((-u) ^ n * (-1 / u) ^ n) * nlTransform (fun t ↦ t ^ n * v t) s u := by rw [hcancel]
    _ = (-u) ^ n * ((-1 / u) ^ n * nlTransform (fun t ↦ t ^ n * v t) s u) := by ring

end Papers.arxiv_1905_06157
