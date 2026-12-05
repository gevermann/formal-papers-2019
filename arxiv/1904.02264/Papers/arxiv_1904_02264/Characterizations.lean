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

public import Papers.arxiv_1904_02264.Defs
public import TauCeti.Analysis.CompletelyMonotone.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
import TauCeti.Probability.Moments.Determinacy

/-!
# Analytic Characterizations of Stochastic Orders (Lemma 2.6)

Formalizes Section 2, Lemma 2.6 of Mohsen Soltanifar,
*Some Results On the Primary Order Preserving Properties of Stochastic Orders*
(`arXiv:1904.02264v5`, *Mathematics* 2022, 10(22), 4362):
* Lemma 2.6(i): integrated tail-survival characterization of the increasing convex order `≤_icx`.
* Lemma 2.6(ii): upper-ray moment-tail characterization of the starshaped order `≤_ss`.
* Lemma 2.6(iii): complete monotonicity of the Laplace-transform ratio `φ_{X,Y} = L_Y / L_X`
  characterizing the convolution order `≤_conv`, proved unconditionally under standard Lean axioms
  via the open-half-line Hausdorff--Bernstein--Widder theorem
  (`TauCeti.hausdorff_bernstein_widder_onIoi`) and exponential-tilt Laplace determinacy.
* Lemma 2.6(iv): MGF--Laplace negation duality (`mgfOrder_iff_laplaceOrder_neg` in `Defs.lean`).
* Lemma 2.6(v): antitone integrated-survival-tail ratio characterization of the mean residual life
  order `≤_mrl`.

## Main declarations

* `Papers.arxiv_1904_02264.mgf_id_conv`,
  `Papers.arxiv_1904_02264.laplaceRatio_conv_right`,
  `Papers.arxiv_1904_02264.laplaceRatio_mul_chain`
* `Papers.arxiv_1904_02264.isConvolutionDominated_iff_isCompletelyMonotoneOnIoi`,
  `Papers.arxiv_1904_02264.isConvolutionDominated_iff_forall_iteratedDeriv_laplaceRatio`,
  `Papers.arxiv_1904_02264.isConvolutionDominated_map_iff_forall_iteratedDeriv_laplaceRatio`
* `Papers.arxiv_1904_02264.isIncreasingConvexOrder_iff_forall_setIntegral_one_sub_cdf`,
  `Papers.arxiv_1904_02264.isIncreasingConvexOrder_map_iff_forall_setIntegral_one_sub_cdf`
* `Papers.arxiv_1904_02264.starshapedOrder_iff_forall_setLIntegral_Ici`,
  `Papers.arxiv_1904_02264.starshapedOrder_iff_forall_setIntegral_Ici`,
  `Papers.arxiv_1904_02264.starshapedOrder_map_iff_forall_setIntegral_Ici`
* `Papers.arxiv_1904_02264.hasDerivWithinAt_mrlTailIntegral_Ici`,
  `Papers.arxiv_1904_02264.mrlTailIntegral_pos_iff_survivalFun_pos`,
  `Papers.arxiv_1904_02264.mrlOrder_iff_antitoneOn_mrlTailRatio`,
  `Papers.arxiv_1904_02264.mrlOrder_iff_antitone_mrlTailRatio`,
  `Papers.arxiv_1904_02264.mrlOrder_map_iff_antitoneOn_mrlTailRatio`

## Source correspondence

Compiled source: `ManuscriptFile.tex` (`arXiv:1904.02264v5`):
* Section 2, Lemma 2.6(i) (lines 120–121):
  `isIncreasingConvexOrder_iff_forall_setIntegral_one_sub_cdf`,
  `isIncreasingConvexOrder_map_iff_forall_setIntegral_one_sub_cdf`.
* Section 2, Lemma 2.6(ii) (lines 122–123):
  `starshapedOrder_iff_forall_setLIntegral_Ici`,
  `starshapedOrder_iff_forall_setIntegral_Ici`,
  `starshapedOrder_map_iff_forall_setIntegral_Ici`.
* Section 2, Lemma 2.6(iii) (line 123):
  `isConvolutionDominated_iff_isCompletelyMonotoneOnIoi`,
  `isConvolutionDominated_iff_forall_iteratedDeriv_laplaceRatio`,
  `isConvolutionDominated_iff_forall_iteratedDeriv_laplaceRatio_of_nonneg`,
  `isConvolutionDominated_map_iff_forall_iteratedDeriv_laplaceRatio`.
* Section 2, Lemma 2.6(v) (line 125):
  `mrlOrder_iff_antitoneOn_mrlTailRatio`,
  `mrlOrder_iff_antitone_mrlTailRatio`,
  `mrlOrder_map_iff_antitoneOn_mrlTailRatio`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1904_02264

/-! ### Laplace Transform Calculus for Convolution and Exponential Tilts -/

section LaplaceCalculus

/-- Exponential integrability on `ℝ` is preserved by convolution. -/
theorem integrable_exp_neg_mul_conv {μ ν : Measure ℝ} {s : ℝ}
    (hμ : Integrable (fun x : ℝ ↦ Real.exp (-s * x)) μ)
    (hν : Integrable (fun y : ℝ ↦ Real.exp (-s * y)) ν) :
    Integrable (fun x : ℝ ↦ Real.exp (-s * x)) (μ ∗ ν) := by
  have hmeas : Measurable (fun x : ℝ ↦ Real.exp (-s * x)) :=
    Real.continuous_exp.measurable.comp (measurable_const_mul (-s))
  rw [Measure.conv, integrable_map_measure hmeas.aestronglyMeasurable measurable_add.aemeasurable]
  have hcomp : (fun p : ℝ × ℝ ↦ Real.exp (-s * (p.1 + p.2))) =
      fun p : ℝ × ℝ ↦ Real.exp (-s * p.1) * Real.exp (-s * p.2) := by
    ext p; rw [mul_add, Real.exp_add]
  change Integrable (fun p : ℝ × ℝ ↦ Real.exp (-s * (p.1 + p.2))) (μ.prod ν)
  rw [hcomp]
  exact hμ.mul_prod hν

/-- Multiplicativity of the Laplace transform under convolution of probability measures. -/
theorem mgf_id_conv {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : ℝ) :
    mgf id (μ ∗ ν) (-s) = mgf id μ (-s) * mgf id ν (-s) := by
  have hmeas : Measurable (fun x : ℝ ↦ Real.exp (-s * x)) :=
    Real.continuous_exp.measurable.comp (measurable_const_mul (-s))
  rw [mgf, Measure.conv]
  simp only [id_eq]
  rw [integral_map measurable_add.aemeasurable hmeas.aestronglyMeasurable]
  simp only [mul_add, Real.exp_add]
  rw [integral_prod_mul (f := fun x : ℝ ↦ Real.exp (-s * x))
    (g := fun y : ℝ ↦ Real.exp (-s * y))]
  rfl

/-- Cancellation of a common independent summand in `laplaceRatio` on `(0, ∞)`. -/
theorem laplaceRatio_conv_right {μ ν η : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (hη : ∀ s : ℝ, 0 < s → Integrable (fun z : ℝ ↦ Real.exp (-s * z)) η)
    {s : ℝ} (hs : 0 < s) :
    laplaceRatio (μ ∗ η) (ν ∗ η) s = laplaceRatio μ ν s := by
  rw [laplaceRatio_apply, laplaceRatio_apply, mgf_id_conv, mgf_id_conv]
  have hpos : 0 < mgf id η (-s) := mgf_pos (by simpa [id_eq] using hη s hs)
  exact mul_div_mul_right _ _ hpos.ne'

/-- Chain multiplication identity `laplaceRatio μ ρ s = laplaceRatio μ ν s * laplaceRatio ν ρ s`
on `(0, ∞)`. -/
theorem laplaceRatio_mul_chain {μ ν ρ : Measure ℝ}
    [IsProbabilityMeasure ν]
    (hν : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) ν)
    {s : ℝ} (hs : 0 < s) :
    laplaceRatio μ ρ s = laplaceRatio μ ν s * laplaceRatio ν ρ s := by
  rw [laplaceRatio_apply, laplaceRatio_apply, laplaceRatio_apply]
  have hpos : 0 < mgf id ν (-s) := mgf_pos (by simpa [id_eq] using hν s hs)
  field_simp [hpos.ne']

/-- Nonnegative-support probability measures have finite Laplace transforms on `(0, ∞)`. -/
theorem integrable_exp_neg_mul_of_Iio_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Iio 0) = 0) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ ↦ Real.exp (-s * x)) μ := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-s * x)) μ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas ?_
  have hae : ∀ᵐ x ∂μ, 0 ≤ x := by
    have hset : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by ext x; simp
    rw [ae_iff, hset]
    exact hμ0
  filter_upwards [hae] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  nlinarith

/-- Smoothness of `s ↦ mgf id μ (-s)` on `(0, ∞)` whenever `exp (-s * x)` is integrable for all
`s > 0`. -/
theorem contDiffOn_Ioi_mgf_neg {μ : Measure ℝ}
    (hμ : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) μ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ mgf id μ (-s)) (Ioi 0) := by
  have hsub : Iio (0 : ℝ) ⊆ interior (integrableExpSet id μ) := by
    refine isOpen_Iio.subset_interior_iff.mpr fun t ht ↦ ?_
    simpa [integrableExpSet, Set.mem_ofPred_eq, id_eq] using hμ (-t) (neg_pos.mpr ht)
  have han : AnalyticOnNhd ℝ (mgf id μ) (Iio 0) := analyticOnNhd_mgf.mono hsub
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (mgf id μ) (Iio 0) := han.contDiffOn (uniqueDiffOn_Iio 0)
  exact hcd.comp contDiffOn_id.neg fun s hs ↦ neg_lt_zero.mpr hs

/-- Smoothness of `laplaceRatio μ ν` on `(0, ∞)` when both measures have finite Laplace transforms
on `(0, ∞)`. -/
theorem contDiffOn_Ioi_laplaceRatio {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) μ)
    (hν : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) ν) :
    ContDiffOn ℝ (⊤ : ℕ∞) (laplaceRatio μ ν) (Ioi 0) := by
  rw [laplaceRatio_def]
  exact (contDiffOn_Ioi_mgf_neg hν).div (contDiffOn_Ioi_mgf_neg hμ) fun s hs ↦
    (mgf_pos (by simpa [id_eq] using hμ s hs)).ne'

/-- Right-limit at `0` of the Laplace transform of a probability measure with finite Laplace
transform on `(0, ∞)`: `lim_{s → 0⁺} L_μ(s) = 1`. -/
theorem tendsto_mgf_neg_nhdsGT_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) μ) :
    Tendsto (fun s : ℝ ↦ mgf id μ (-s)) (𝓝[>] 0) (𝓝 1) := by
  have hdom_int : Integrable (fun x : ℝ ↦ (1 : ℝ) + Real.exp (-1 * x)) μ :=
    (integrable_const (1 : ℝ)).add (hμ 1 one_pos)
  have hmeas : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-s * x)) μ :=
    Eventually.of_forall fun s ↦
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ᵐ x ∂μ, ‖Real.exp (-s * x)‖ ≤ (1 : ℝ) + Real.exp (-1 * x) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    rcases le_or_gt 0 x with hx | hx
    · have hle : Real.exp (-s * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      linarith [Real.exp_pos (-1 * x)]
    · have hle : Real.exp (-s * x) ≤ Real.exp (-1 * x) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.2])
      linarith
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun s : ℝ ↦ Real.exp (-s * x)) (𝓝[>] 0) (𝓝 (1 : ℝ)) :=
    ae_of_all _ fun x ↦ by
      have hc : Continuous (fun s : ℝ ↦ Real.exp (-s * x)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ ↦ (1 : ℝ) + Real.exp (-1 * x)) hmeas hbound hdom_int hlim
  simpa [mgf, id_eq, integral_const, probReal_univ] using ht

/-- Uniqueness of the two-sided Laplace transform on `(0, ∞)` for measures on `ℝ` with finite
Laplace transforms on `(0, ∞)`. -/
theorem measure_ext_of_forall_mgf_neg_eq {μ ν : Measure ℝ}
    (hμ : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) μ)
    (hν : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) ν)
    (heq : ∀ s : ℝ, 0 < s → mgf id μ (-s) = mgf id ν (-s)) :
    μ = ν := by
  let w : ℝ → ℝ≥0 := fun x ↦ (Real.exp (-x)).toNNReal
  have hw_coe : ∀ x : ℝ, (w x : ℝ) = Real.exp (-x) := fun x ↦
    Real.coe_toNNReal _ (Real.exp_pos _).le
  have hw_meas : Measurable w := (continuous_real_toNNReal.comp (by fun_prop)).measurable
  let μ' : Measure ℝ := μ.withDensity (fun x ↦ (w x : ℝ≥0∞))
  let ν' : Measure ℝ := ν.withDensity (fun x ↦ (w x : ℝ≥0∞))
  have hfin : ∀ ρ : Measure ℝ, (∀ s > 0, Integrable (fun x : ℝ ↦ Real.exp (-s * x)) ρ) →
      IsFiniteMeasure (ρ.withDensity (fun x ↦ (w x : ℝ≥0∞))) := fun ρ hρ ↦ by
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (ρ.withDensity (fun x ↦ (w x : ℝ≥0∞))) := by
      rw [integrable_withDensity_iff_integrable_smul hw_meas]
      simpa [NNReal.smul_def, hw_coe, neg_mul, one_mul] using hρ 1 one_pos
    exact (integrable_const_iff.mp h1).resolve_left one_ne_zero
  have : IsFiniteMeasure μ' := hfin μ hμ
  have : IsFiniteMeasure ν' := hfin ν hν
  have h0_mem : (0 : ℝ) ∈ interior (integrableExpSet id μ') := by
    refine mem_interior.mpr ⟨Ioo (-1 : ℝ) 1, ?_, isOpen_Ioo, by norm_num⟩
    intro t ht
    simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq, μ']
    rw [integrable_withDensity_iff_integrable_smul hw_meas]
    have hEq : (fun x : ℝ ↦ w x • Real.exp (t * x)) = fun x : ℝ ↦ Real.exp (-(1 - t) * x) := by
      ext x
      rw [NNReal.smul_def, smul_eq_mul, hw_coe, ← Real.exp_add]
      congr 1; ring
    rw [hEq]
    exact hμ (1 - t) (by linarith [ht.2])
  have hmgf_eq : mgf id μ' =ᶠ[𝓝 0] mgf id ν' := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with t ht
    have hcalc : ∀ ρ : Measure ℝ, mgf id (ρ.withDensity (fun x ↦ (w x : ℝ≥0∞))) t =
        mgf id ρ (-(1 - t)) := fun ρ ↦ by
      rw [mgf, mgf, integral_withDensity_eq_integral_smul hw_meas]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [id_eq, NNReal.smul_def, smul_eq_mul, hw_coe, ← Real.exp_add]
      congr 1; ring
    rw [hcalc μ, hcalc ν]
    exact heq (1 - t) (by linarith [ht.2])
  have hμ'ν' : μ' = ν' := TauCeti.Measure.ext_of_mgf h0_mem hmgf_eq
  let winv : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp x)
  have hwinv_meas : Measurable winv :=
    ENNReal.measurable_ofReal.comp Real.continuous_exp.measurable
  have hundo : ∀ ρ : Measure ℝ, (ρ.withDensity (fun x ↦ (w x : ℝ≥0∞))).withDensity winv = ρ :=
    fun ρ ↦ by
      rw [← withDensity_mul _ hw_meas.coe_nnreal_ennreal hwinv_meas]
      have h1 : (fun x : ℝ ↦ (w x : ℝ≥0∞)) * winv = 1 := by
        ext x
        simp only [winv, Pi.mul_apply, Pi.one_apply, ← ENNReal.ofReal_coe_nnreal, hw_coe,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          ENNReal.ofReal_one]
      rw [h1, withDensity_one]
  calc μ = μ'.withDensity winv := (hundo μ).symm
    _ = ν'.withDensity winv := by rw [hμ'ν']
    _ = ν := hundo ν

end LaplaceCalculus

/-! ### Lemma 2.6(iii): Complete Monotonicity Criterion for Convolution Order -/

section ConvolutionCharacterization

/-- Complete-monotonicity characterization of the convolution order: for probability measures
`μ, ν` with finite Laplace transforms on `(0, ∞)`, `μ ≤_conv ν` holds if and only if
`laplaceRatio μ ν` is completely monotone on `(0, ∞)`. -/
theorem isConvolutionDominated_iff_isCompletelyMonotoneOnIoi {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) μ)
    (hν : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) ν) :
    IsConvolutionDominated μ ν ↔ TauCeti.IsCompletelyMonotoneOnIoi (laplaceRatio μ ν) := by
  constructor
  · intro hconv
    obtain ⟨η, hη_prob, hη0, rfl⟩ := isConvolutionDominated_iff.mp hconv
    have hEqOn : EqOn (laplaceRatio μ (μ ∗ η))
        (TauCeti.laplaceTransform (η.map Real.toNNReal)) (Ioi 0) := fun s hs ↦ by
      rw [laplaceRatio_apply, mgf_id_conv, laplaceTransform_map_toNNReal_eq_mgf hη0]
      have hpos : 0 < mgf id μ (-s) := mgf_pos (by simpa [id_eq] using hμ s hs)
      exact mul_div_cancel_left₀ _ hpos.ne'
    have : IsFiniteMeasure (η.map Real.toNNReal) := by
      have : IsProbabilityMeasure (η.map Real.toNNReal) :=
        (Measure.isProbabilityMeasure_map_iff continuous_real_toNNReal.measurable.aemeasurable).mpr
          hη_prob
      infer_instance
    exact (TauCeti.isContinuousCompletelyMonotoneOnIoi_laplaceTransform
      (η.map Real.toNNReal)).isCompletelyMonotoneOnIoi.congr hEqOn
  · intro hcm
    obtain ⟨σ, hσ⟩ := (TauCeti.hausdorff_bernstein_widder_onIoi (laplaceRatio μ ν)).mp hcm
    have hσ_univ : σ univ = 1 := by
      let s : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
      have hs_pos : ∀ k : ℕ, 0 < s k := fun k ↦ by dsimp [s]; positivity
      have hmono_fn : ∀ x : ℝ≥0, Monotone fun k : ℕ ↦
          ENNReal.ofReal (Real.exp (-(s k * (x : ℝ)))) := fun x m n hmn ↦ by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        have hs_le : s n ≤ s m := inv_anti₀ (by positivity) (by gcongr)
        nlinarith [NNReal.coe_nonneg x]
      have hsup_one : ∀ x : ℝ≥0,
          (⨆ k : ℕ, ENNReal.ofReal (Real.exp (-(s k * (x : ℝ))))) = 1 := fun x ↦ by
        have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (Real.exp (-(s k * (x : ℝ)))))
            atTop (𝓝 (ENNReal.ofReal 1)) := by
          refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
          have hs0 : Tendsto s atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have hexp : Tendsto (fun k : ℕ ↦ Real.exp (-(s k * (x : ℝ)))) atTop
              (𝓝 (Real.exp (-(0 * (x : ℝ))))) :=
            (Real.continuous_exp.comp
              (continuous_id.mul continuous_const).neg).continuousAt.tendsto.comp hs0
          simpa using hexp
        have hsup_t := tendsto_atTop_iSup (hmono_fn x)
        simpa [ENNReal.ofReal_one] using tendsto_nhds_unique hsup_t htend
      have hlint : ∀ k : ℕ,
          ∫⁻ x : ℝ≥0, ENNReal.ofReal (Real.exp (-(s k * (x : ℝ)))) ∂σ =
            ENNReal.ofReal (laplaceRatio μ ν (s k)) := fun k ↦ by
        rw [hσ.eq_laplaceTransform (hs_pos k), TauCeti.laplaceTransform_apply,
          ofReal_integral_eq_lintegral_ofReal (hσ.integrable (hs_pos k))
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      have hlim_ratio : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (laplaceRatio μ ν (s k)))
          atTop (𝓝 1) := by
        have hs_nhds : Tendsto s atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            (Eventually.of_forall hs_pos)
        have hr : Tendsto (laplaceRatio μ ν) (𝓝[>] 0) (𝓝 (1 / 1)) := by
          rw [laplaceRatio_def]
          exact (tendsto_mgf_neg_nhdsGT_zero hν).div (tendsto_mgf_neg_nhdsGT_zero hμ) one_ne_zero
        have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hr.comp hs_nhds)
        simpa only [Function.comp_def, div_one, ENNReal.ofReal_one] using hcomp
      have hmono_int : Monotone fun k : ℕ ↦ ENNReal.ofReal (laplaceRatio μ ν (s k)) :=
        fun m n hmn ↦ by
          dsimp only
          rw [← hlint m, ← hlint n]
          exact lintegral_mono fun x ↦ hmono_fn x hmn
      calc σ univ = ∫⁻ _ : ℝ≥0, (1 : ℝ≥0∞) ∂σ := (lintegral_one).symm
        _ = ∫⁻ x : ℝ≥0, (⨆ k : ℕ, ENNReal.ofReal (Real.exp (-(s k * (x : ℝ))))) ∂σ := by
            simp_rw [hsup_one]
        _ = ⨆ k : ℕ, ∫⁻ x : ℝ≥0, ENNReal.ofReal (Real.exp (-(s k * (x : ℝ)))) ∂σ :=
            lintegral_iSup (fun k ↦ ENNReal.measurable_ofReal.comp
              (Real.continuous_exp.measurable.comp
                (measurable_const.mul NNReal.continuous_coe.measurable).neg))
              (fun m n hmn x ↦ hmono_fn x hmn)
        _ = ⨆ k : ℕ, ENNReal.ofReal (laplaceRatio μ ν (s k)) := by simp_rw [hlint]
        _ = 1 := tendsto_nhds_unique (tendsto_atTop_iSup hmono_int) hlim_ratio
    have hσ_prob : IsProbabilityMeasure σ := ⟨hσ_univ⟩
    let η : Measure ℝ := σ.map NNReal.toReal
    have hη_prob : IsProbabilityMeasure η :=
      (Measure.isProbabilityMeasure_map_iff NNReal.continuous_coe.measurable.aemeasurable).mpr
        hσ_prob
    have hη0 : η (Iio 0) = 0 := by
      rw [Measure.map_apply NNReal.continuous_coe.measurable measurableSet_Iio]
      have hempty : NNReal.toReal ⁻¹' Iio (0 : ℝ) = ∅ := by
        ext x; simp [not_lt.mpr (NNReal.coe_nonneg x)]
      rw [hempty, measure_empty]
    refine isConvolutionDominated_iff.mpr ⟨η, hη_prob, hη0, ?_⟩
    have hconv_int : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) (μ ∗ η) :=
      fun s hs ↦ integrable_exp_neg_mul_conv (hμ s hs) (integrable_exp_neg_mul_of_Iio_zero hη0 hs)
    refine (measure_ext_of_forall_mgf_neg_eq hconv_int hν fun s hs ↦ ?_).symm
    rw [mgf_id_conv]
    have hη_mgf : mgf id η (-s) = laplaceRatio μ ν s := by
      rw [hσ.eq_laplaceTransform hs, TauCeti.laplaceTransform_apply, mgf]
      simp only [id_eq]
      dsimp only [η]
      have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-s * x)) (σ.map NNReal.toReal) := by
        fun_prop
      rw [integral_map NNReal.continuous_coe.measurable.aemeasurable hmeas]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [neg_mul]
    rw [hη_mgf, laplaceRatio_apply]
    have hpos : 0 < mgf id μ (-s) := mgf_pos (by simpa [id_eq] using hμ s hs)
    exact mul_div_cancel₀ _ hpos.ne'

/-- Iterated-derivative characterization of the convolution order: for probability measures `μ, ν`
with finite Laplace transforms on `(0, ∞)`, `μ ≤_conv ν` holds if and only if
`(-1)^n * (laplaceRatio μ ν)^((n))(s) ≥ 0` for all `s > 0` and `n : ℕ`. -/
theorem isConvolutionDominated_iff_forall_iteratedDeriv_laplaceRatio {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) μ)
    (hν : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) ν) :
    IsConvolutionDominated μ ν ↔
      ∀ n : ℕ, ∀ s : ℝ, 0 < s → 0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n (laplaceRatio μ ν) s := by
  rw [isConvolutionDominated_iff_isCompletelyMonotoneOnIoi hμ hν]
  exact ⟨fun h n s hs ↦ h.neg_one_pow_mul_iteratedDeriv_nonneg n hs,
    fun h ↦ ⟨contDiffOn_Ioi_laplaceRatio hμ hν, h⟩⟩

/-- Nonnegative-support iterated-derivative characterization of the convolution order, requiring
no extra exponential-integrability hypotheses. -/
theorem isConvolutionDominated_iff_forall_iteratedDeriv_laplaceRatio_of_nonneg {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Iio 0) = 0) (hν0 : ν (Iio 0) = 0) :
    IsConvolutionDominated μ ν ↔
      ∀ n : ℕ, ∀ s : ℝ, 0 < s → 0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n (laplaceRatio μ ν) s :=
  isConvolutionDominated_iff_forall_iteratedDeriv_laplaceRatio
    (fun _ hs ↦ integrable_exp_neg_mul_of_Iio_zero hμ0 hs)
    (fun _ hs ↦ integrable_exp_neg_mul_of_Iio_zero hν0 hs)

/-- Random-variable iterated-derivative characterization of the convolution order via the
Laplace-transform ratio on `(0, ∞)`. -/
theorem isConvolutionDominated_map_iff_forall_iteratedDeriv_laplaceRatio
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hX_int : ∀ s : ℝ, 0 < s → Integrable (fun ω ↦ Real.exp (-s * X ω)) P)
    (hY_int : ∀ s : ℝ, 0 < s → Integrable (fun ω ↦ Real.exp (-s * Y ω)) P) :
    IsConvolutionDominated (P.map X) (P.map Y) ↔
      ∀ n : ℕ, ∀ s : ℝ, 0 < s →
        0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n (laplaceRatio (P.map X) (P.map Y)) s := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hX' : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) (P.map X) := fun s hs ↦
    (integrable_map_measure
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      hX).mpr (hX_int s hs)
  have hY' : ∀ s : ℝ, 0 < s → Integrable (fun y : ℝ ↦ Real.exp (-s * y)) (P.map Y) := fun s hs ↦
    (integrable_map_measure
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      hY).mpr (hY_int s hs)
  exact isConvolutionDominated_iff_forall_iteratedDeriv_laplaceRatio hX' hY'

end ConvolutionCharacterization

/-! ### Lemma 2.6(i): Integrated Tail Characterization of `≤_icx` -/

section IncreasingConvexCharacterization

/-- Integrated tail-survival characterization of the increasing convex order on real probability
measures with finite first moments: `μ ≤_icx ν` holds if and only if
`∫ t in Ioi x, (1 - cdf μ t) ≤ ∫ t in Ioi x, (1 - cdf ν t)` for all `x : ℝ`. -/
theorem isIncreasingConvexOrder_iff_forall_setIntegral_one_sub_cdf {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    IsIncreasingConvexOrder μ ν ↔
      ∀ x : ℝ, ∫ t in Ioi x, (1 - cdf μ t) ≤ ∫ t in Ioi x, (1 - cdf ν t) := by
  have h := (tfae_isIncreasingConvexOrder_real hμ hν).out 1 4
  simpa only [survivalFun_def] using h

private lemma isProbabilityMeasure_and_integrable_id_map
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) :
    IsProbabilityMeasure (P.map X) ∧ Integrable id (P.map X) := by
  have hXm : AEMeasurable X P := hX.aestronglyMeasurable.aemeasurable
  exact ⟨(Measure.isProbabilityMeasure_map_iff hXm).mpr inferInstance,
    (integrable_map_measure aestronglyMeasurable_id hXm).mpr hX⟩

/-- Random-variable integrated tail-survival characterization of the increasing convex order: for
integrable random variables `X, Y`, `X ≤_icx Y` holds if and only if
`∫ t in Ioi x, (1 - cdf (P.map X) t) ≤ ∫ t in Ioi x, (1 - cdf (P.map Y) t)` for all `x : ℝ`. -/
theorem isIncreasingConvexOrder_map_iff_forall_setIntegral_one_sub_cdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    IsIncreasingConvexOrder (P.map X) (P.map Y) ↔
      ∀ x : ℝ, ∫ t in Ioi x, (1 - cdf (P.map X) t) ≤ ∫ t in Ioi x, (1 - cdf (P.map Y) t) := by
  obtain ⟨_, hXi⟩ := isProbabilityMeasure_and_integrable_id_map hX
  obtain ⟨_, hYi⟩ := isProbabilityMeasure_and_integrable_id_map hY
  exact isIncreasingConvexOrder_iff_forall_setIntegral_one_sub_cdf hXi hYi

end IncreasingConvexCharacterization

/-! ### Lemma 2.6(ii): Upper-Ray Moment-Tail Characterization of `≤_ss` -/

section StarshapedCharacterization

private lemma ae_nonneg_of_Iio_zero_char {μ : Measure ℝ} (hμ0 : μ (Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  have hset : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by ext x; simp
  rw [ae_iff, hset]
  exact hμ0

private lemma isUpperSet_Ioi_zero_eq_Ioi_or_Ici {U : Set ℝ} (hU : IsUpperSet U)
    (hsub : U ⊆ Ioi 0) (hne : U.Nonempty) :
    0 ≤ sInf U ∧ (U = Ioi (sInf U) ∨ U = Ici (sInf U)) := by
  have hbdd : BddBelow U := ⟨0, fun u hu ↦ le_of_lt (hsub hu)⟩
  have h0 : 0 ≤ sInf U := le_csInf hne fun u hu ↦ le_of_lt (hsub hu)
  refine ⟨h0, ?_⟩
  by_cases hmem : sInf U ∈ U
  · right
    ext x
    exact ⟨fun hx ↦ csInf_le hbdd hx, fun hx ↦ hU hx hmem⟩
  · left
    ext x
    constructor
    · intro hx
      exact lt_of_le_of_ne (csInf_le hbdd hx) fun heq ↦ hmem (heq ▸ hx)
    · intro hx
      obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt hne hx
      exact hU hux.le hu

/-- **Lemma 2.6(ii) (`lintegral` form)**: On nonnegative-support probability measures,
`μ ≤_ss ν` holds if and only if
`∫⁻ t in Ici x, ENNReal.ofReal t ∂μ ≤ ∫⁻ t in Ici x, ENNReal.ofReal t ∂ν` for all `x ≥ 0`. -/
theorem starshapedOrder_iff_forall_setLIntegral_Ici {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Iio 0) = 0) (hν0 : ν (Iio 0) = 0) :
    StarshapedOrder μ ν ↔
      ∀ x : ℝ, 0 ≤ x →
        ∫⁻ t in Ici x, ENNReal.ofReal t ∂μ ≤ ∫⁻ t in Ici x, ENNReal.ofReal t ∂ν := by
  constructor
  · intro h x _
    have hle := h.lintegral_le (isStarshapedOnIci_ite_Ici (c := x))
    have hind : ∀ t : ℝ, ENNReal.ofReal (if x ≤ t then t else 0) =
        (Ici x).indicator (fun t : ℝ ↦ ENNReal.ofReal t) t := fun t ↦ by
      by_cases ht : x ≤ t
      · simp [ht]
      · simp [ht]
    simp_rw [hind, lintegral_indicator measurableSet_Ici] at hle
    exact hle
  · intro hIci
    have hIoi : ∀ x : ℝ, 0 ≤ x →
        ∫⁻ t in Ioi x, ENNReal.ofReal t ∂μ ≤ ∫⁻ t in Ioi x, ENNReal.ofReal t ∂ν := by
      intro x hx
      let f : ℕ → ℝ → ℝ≥0∞ := fun n ↦
        (Ici (x + ((n : ℝ) + 1)⁻¹)).indicator (fun t : ℝ ↦ ENNReal.ofReal t)
      have hf_meas : ∀ n, Measurable (f n) := fun n ↦
        measurable_id.ennreal_ofReal.indicator measurableSet_Ici
      have hf_mono : Monotone f := fun m n hmn t ↦ by
        dsimp only [f]
        by_cases ht : x + ((m : ℝ) + 1)⁻¹ ≤ t
        · have hle : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
            inv_anti₀ (by positivity) (by gcongr)
          have ht' : x + ((n : ℝ) + 1)⁻¹ ≤ t := by linarith
          rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht']
        · rw [Set.indicator_of_notMem ht]
          exact zero_le
      have hsup : ∀ t : ℝ, (⨆ n : ℕ, f n t) =
          (Ioi x).indicator (fun t : ℝ ↦ ENNReal.ofReal t) t := by
        intro t
        by_cases ht : x < t
        · rw [Set.indicator_of_mem ht]
          refine le_antisymm (iSup_le fun n ↦ ?_) ?_
          · dsimp only [f]
            by_cases hnt : x + ((n : ℝ) + 1)⁻¹ ≤ t
            · rw [Set.indicator_of_mem hnt]
            · rw [Set.indicator_of_notMem hnt]; exact zero_le
          · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ht)
            rw [one_div] at hn
            have hnt : x + ((n : ℝ) + 1)⁻¹ ≤ t := by linarith
            calc ENNReal.ofReal t = f n t := by
                  dsimp only [f]; rw [Set.indicator_of_mem hnt]
              _ ≤ ⨆ k : ℕ, f k t := le_iSup (fun k ↦ f k t) n
        · rw [Set.indicator_of_notMem ht]
          refine le_antisymm (iSup_le fun n ↦ ?_) zero_le
          have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
          have hnt : ¬ x + ((n : ℝ) + 1)⁻¹ ≤ t := by linarith
          dsimp only [f]
          rw [Set.indicator_of_notMem hnt]
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      simp_rw [← hsup]
      rw [lintegral_iSup hf_meas hf_mono, lintegral_iSup hf_meas hf_mono]
      refine iSup_mono fun n ↦ ?_
      dsimp only [f]
      rw [lintegral_indicator measurableSet_Ici, lintegral_indicator measurableSet_Ici]
      exact hIci (x + ((n : ℝ) + 1)⁻¹) (by positivity)
    rw [starshapedOrder_iff]
    refine ⟨hμ0, hν0, fun g hg ↦ ?_⟩
    let h : ℝ → ℝ := fun t ↦ if 0 < t then g t / t else 0
    have hh_nn : ∀ t : ℝ, 0 ≤ h t := fun t ↦ by
      dsimp only [h]
      split_ifs with ht
      · exact div_nonneg (hg.nonneg ht.le) ht.le
      · exact le_rfl
    have hh_mono : Monotone h := by
      intro x y hxy
      dsimp only [h]
      by_cases hy : 0 < y
      · by_cases hx : 0 < x
        · simp only [hx, hy, ↓reduceIte]
          exact hg.monotoneOn_div hx hy hxy
        · simp only [hx, hy, ↓reduceIte]
          exact div_nonneg (hg.nonneg hy.le) hy.le
      · have hx : ¬ 0 < x := fun hx' ↦ hy (lt_of_lt_of_le hx' hxy)
        simp [hx, hy]
    have hlayer : ∀ t : ℝ, 0 ≤ t →
        ENNReal.ofReal (g t) =
          ∫⁻ u in Ioi (0 : ℝ), (if u < h t then ENNReal.ofReal t else 0) := fun t ht ↦ by
      have hprod : ENNReal.ofReal (g t) = ENNReal.ofReal t * ENNReal.ofReal (h t) := by
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · simp [hg.map_zero]
        · rw [← ENNReal.ofReal_mul ht]
          congr 1
          simp only [h, ht_pos, ↓reduceIte]
          field_simp [ht_pos.ne']
      rw [hprod]
      have hset : Ioi (0 : ℝ) ∩ {u : ℝ | u < h t} = Ioo 0 (h t) := by
        ext u; simp [mem_Ioo, mem_Ioi]
      have hvol : ∫⁻ u in Ioi (0 : ℝ), (if u < h t then (1 : ℝ≥0∞) else 0) =
          ENNReal.ofReal (h t) := by
        have hind : (fun u : ℝ ↦ if u < h t then (1 : ℝ≥0∞) else 0) =
            (Iio (h t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext u; by_cases hu : u < h t <;> simp [hu]
        rw [hind, lintegral_indicator measurableSet_Iio,
          Measure.restrict_restrict measurableSet_Iio,
          show Iio (h t) ∩ Ioi (0 : ℝ) = Ioo 0 (h t) by ext u; simp [and_comm],
          setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero]
      rw [← hvol, ← lintegral_const_mul _
        (measurable_const.ite (measurableSet_Iio) measurable_const)]
      refine lintegral_congr fun u ↦ ?_
      split_ifs <;> simp
    have hswap : ∀ (m : Measure ℝ) [IsProbabilityMeasure m], m (Iio 0) = 0 →
        ∫⁻ t, ENNReal.ofReal (g t) ∂m =
          ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in {t : ℝ | u < h t}, ENNReal.ofReal t ∂m := by
      intro m _ hm0
      have hmeas_F : Measurable (fun p : ℝ × ℝ ↦
          if p.2 < h p.1 then ENNReal.ofReal p.1 else 0) :=
        Measurable.ite (measurableSet_lt measurable_snd (hh_mono.measurable.comp measurable_fst))
          measurable_fst.ennreal_ofReal measurable_const
      calc ∫⁻ t, ENNReal.ofReal (g t) ∂m
          = ∫⁻ t, (∫⁻ u in Ioi (0 : ℝ), (if u < h t then ENNReal.ofReal t else 0)) ∂m :=
              lintegral_congr_ae ((ae_nonneg_of_Iio_zero_char hm0).mono fun t ht ↦ hlayer t ht)
        _ = ∫⁻ u in Ioi (0 : ℝ), (∫⁻ t, (if u < h t then ENNReal.ofReal t else 0) ∂m) :=
              lintegral_lintegral_swap hmeas_F.aemeasurable
        _ = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in {t : ℝ | u < h t}, ENNReal.ofReal t ∂m := by
              refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
              have hmeas_A : MeasurableSet {t : ℝ | u < h t} :=
                hh_mono.measurable measurableSet_Ioi
              rw [← lintegral_indicator hmeas_A]
              refine lintegral_congr fun t ↦ ?_
              by_cases ht : u < h t <;> simp [ht]
    rw [hswap μ hμ0, hswap ν hν0]
    refine setLIntegral_mono' measurableSet_Ioi fun u hu ↦ ?_
    have hu_pos : 0 < u := hu
    set A : Set ℝ := {t : ℝ | u < h t}
    have hA_upper : IsUpperSet A := fun x y hxy hx ↦ lt_of_lt_of_le hx (hh_mono hxy)
    have hA_sub : A ⊆ Ioi 0 := fun t ht ↦ by
      by_contra hle
      have ht0 : ¬ 0 < t := hle
      have hht : h t = 0 := by simp [h, ht0]
      have : u < 0 := hht ▸ ht
      linarith
    by_cases hne : A.Nonempty
    · obtain ⟨hc0, hIoi_or_Ici⟩ := isUpperSet_Ioi_zero_eq_Ioi_or_Ici hA_upper hA_sub hne
      rcases hIoi_or_Ici with hEq | hEq
      · rw [hEq]; exact hIoi (sInf A) hc0
      · rw [hEq]; exact hIci (sInf A) hc0
    · rw [not_nonempty_iff_eq_empty.mp hne]
      simp

/-- **Lemma 2.6(ii) (Bochner integral form)**: On nonnegative-support probability measures with
finite first moments, `μ ≤_ss ν` holds if and only if
`∫ t in Ici x, t ∂μ ≤ ∫ t in Ici x, t ∂ν` for all `x ≥ 0`. -/
theorem starshapedOrder_iff_forall_setIntegral_Ici {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Iio 0) = 0) (hν0 : ν (Iio 0) = 0)
    (hμ_int : Integrable id μ) (hν_int : Integrable id ν) :
    StarshapedOrder μ ν ↔
      ∀ x : ℝ, 0 ≤ x → ∫ t in Ici x, t ∂μ ≤ ∫ t in Ici x, t ∂ν := by
  rw [starshapedOrder_iff_forall_setLIntegral_Ici hμ0 hν0]
  refine forall_congr' fun x ↦ imp_congr_right fun hx ↦ ?_
  have h1 := ofReal_integral_eq_lintegral_ofReal hμ_int.integrableOn
    ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ hx.trans ht)
  have h2 := ofReal_integral_eq_lintegral_ofReal hν_int.integrableOn
    ((ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ hx.trans ht)
  simp only [id_eq] at h1 h2
  rw [← h1, ← h2]
  exact ENNReal.ofReal_le_ofReal_iff
    (setIntegral_nonneg measurableSet_Ici fun t ht ↦ hx.trans ht)

/-- **Lemma 2.6(ii) (random-variable form)**: For nonnegative integrable random variables `X, Y`,
`X ≤_ss Y` holds if and only if
`∫ t in Ici x, t ∂(P.map X) ≤ ∫ t in Ici x, t ∂(P.map Y)` for all `x ≥ 0`. -/
theorem starshapedOrder_map_iff_forall_setIntegral_Ici
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) (hY0 : ∀ᵐ ω ∂P, 0 ≤ Y ω) :
    StarshapedOrder (P.map X) (P.map Y) ↔
      ∀ x : ℝ, 0 ≤ x → ∫ t in Ici x, t ∂(P.map X) ≤ ∫ t in Ici x, t ∂(P.map Y) := by
  obtain ⟨_, hXi⟩ := isProbabilityMeasure_and_integrable_id_map hX
  obtain ⟨_, hYi⟩ := isProbabilityMeasure_and_integrable_id_map hY
  have hX_Iio : (P.map X) (Iio 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hX.aestronglyMeasurable.aemeasurable measurableSet_Iio]
    have hset : X ⁻¹' Iio 0 = {ω | ¬ 0 ≤ X ω} := by ext ω; simp
    rw [hset, ← ae_iff]; exact hX0
  have hY_Iio : (P.map Y) (Iio 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hY.aestronglyMeasurable.aemeasurable measurableSet_Iio]
    have hset : Y ⁻¹' Iio 0 = {ω | ¬ 0 ≤ Y ω} := by ext ω; simp
    rw [hset, ← ae_iff]; exact hY0
  exact starshapedOrder_iff_forall_setIntegral_Ici hX_Iio hY_Iio hXi hYi

end StarshapedCharacterization

/-! ### Lemma 2.6(v): Decreasing Tail-Ratio Characterization of `≤_mrl` -/

section MrlCharacterization

/-- Right-derivative of `mrlTailIntegral μ`: for any integrable probability measure `μ` on `ℝ`
(with or without atoms), `mrlTailIntegral μ` has right-derivative `-survivalFun μ t` at every
`t : ℝ`. -/
theorem hasDerivWithinAt_mrlTailIntegral_Ici {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (t : ℝ) :
    HasDerivWithinAt (mrlTailIntegral μ) (-survivalFun μ t) (Ici t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hIoi : Ici t \ {t} = Ioi t := by ext u; simp [lt_iff_le_and_ne]
  rw [hIoi, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp (rightContinuous_survivalFun μ t) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun s hs hdist ↦ ?_⟩
  have hts : t < s := hs
  have hs_sub : 0 < s - t := sub_pos.mpr hts
  have hsplit : mrlTailIntegral μ t =
      (∫ u in Ioc t s, survivalFun μ u) + mrlTailIntegral μ s := by
    rw [mrlTailIntegral_def, mrlTailIntegral_def, ← Ioc_union_Ioi_eq_Ioi hts.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (integrableOn_survivalFun_Ioc μ t s) (integrableOn_survivalFun_Ioi hμ s)]
  have hslope_eq : slope (mrlTailIntegral μ) t s - (-survivalFun μ t) =
      -((∫ u in Ioc t s, (survivalFun μ u - survivalFun μ t)) / (s - t)) := by
    rw [slope_def_field,
      integral_sub (integrableOn_survivalFun_Ioc μ t s)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
      setIntegral_const, Real.volume_real_Ioc_of_le hts.le, smul_eq_mul]
    field_simp [hs_sub.ne']
    linarith
  rw [Real.dist_eq, hslope_eq, abs_neg, abs_div, abs_of_pos hs_sub, ← Real.norm_eq_abs]
  have hbound : ‖∫ u in Ioc t s, (survivalFun μ u - survivalFun μ t)‖ ≤ (s - t) * (ε / 2) := by
    calc ‖∫ u in Ioc t s, (survivalFun μ u - survivalFun μ t)‖
        ≤ ∫ u in Ioc t s, ‖survivalFun μ u - survivalFun μ t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioc t s, (ε / 2) := by
          refine setIntegral_mono_on
            ((integrableOn_survivalFun_Ioc μ t s).sub
              (integrableOn_const (hs := measure_Ioc_lt_top.ne))).norm
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu ↦ ?_
          have hdu : dist u t < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]
            rw [Real.dist_eq, abs_of_pos hs_sub] at hdist
            linarith [hu.2]
          exact le_of_lt (hδ hu.1.le hdu)
      _ = (s - t) * (ε / 2) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le hts.le, smul_eq_mul]
  calc ‖∫ u in Ioc t s, (survivalFun μ u - survivalFun μ t)‖ / (s - t)
      ≤ ((s - t) * (ε / 2)) / (s - t) := div_le_div_of_nonneg_right hbound hs_sub.le
    _ = ε / 2 := mul_div_cancel_left₀ _ hs_sub.ne'
    _ < ε := half_lt_self hε

/-- `mrlTailIntegral μ` is continuous on `ℝ` for every integrable probability measure `μ`. -/
theorem continuous_mrlTailIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    Continuous (mrlTailIntegral μ) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε, hε, fun s hs ↦ ?_⟩
  have hdiff : ∀ a b : ℝ, a ≤ b → |mrlTailIntegral μ b - mrlTailIntegral μ a| ≤ b - a := by
    intro a b hab
    have hsplit : mrlTailIntegral μ a =
        (∫ u in Ioc a b, survivalFun μ u) + mrlTailIntegral μ b := by
      rw [mrlTailIntegral_def, mrlTailIntegral_def, ← Ioc_union_Ioi_eq_Ioi hab,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (integrableOn_survivalFun_Ioc μ a b) (integrableOn_survivalFun_Ioi hμ b)]
    have hnn : 0 ≤ ∫ u in Ioc a b, survivalFun μ u :=
      setIntegral_nonneg measurableSet_Ioc fun u _ ↦ survivalFun_nonneg μ u
    have hle : ∫ u in Ioc a b, survivalFun μ u ≤ b - a := by
      calc ∫ u in Ioc a b, survivalFun μ u
          ≤ ∫ _ in Ioc a b, (1 : ℝ) :=
            setIntegral_mono_on (integrableOn_survivalFun_Ioc μ a b)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
              fun u _ ↦ survivalFun_le_one μ u
        _ = b - a := by rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul, mul_one]
    rw [show mrlTailIntegral μ b - mrlTailIntegral μ a = -(∫ u in Ioc a b, survivalFun μ u) by
      linarith, abs_neg, abs_of_nonneg hnn]
    exact hle
  rw [Real.dist_eq] at hs ⊢
  rcases le_total t s with hts | hst
  · exact (hdiff t s hts).trans_lt (by rwa [abs_of_nonneg (sub_nonneg.mpr hts)] at hs)
  · rw [abs_sub_comm]
    exact (hdiff s t hst).trans_lt (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at hs)

/-- `mrlTailIntegral μ` is antitone on `ℝ`. -/
theorem antitone_mrlTailIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    Antitone (mrlTailIntegral μ) := by
  intro a b hab
  have hsplit : mrlTailIntegral μ a =
      (∫ u in Ioc a b, survivalFun μ u) + mrlTailIntegral μ b := by
    rw [mrlTailIntegral_def, mrlTailIntegral_def, ← Ioc_union_Ioi_eq_Ioi hab,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (integrableOn_survivalFun_Ioc μ a b) (integrableOn_survivalFun_Ioi hμ b)]
  have hnn : 0 ≤ ∫ u in Ioc a b, survivalFun μ u :=
    setIntegral_nonneg measurableSet_Ioc fun u _ ↦ survivalFun_nonneg μ u
  linarith

/-- For an integrable probability measure `μ`, the integrated survival tail `mrlTailIntegral μ t` is
strictly positive if and only if `survivalFun μ t` is strictly positive. -/
theorem mrlTailIntegral_pos_iff_survivalFun_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (t : ℝ) :
    0 < mrlTailIntegral μ t ↔ 0 < survivalFun μ t := by
  constructor
  · intro hI
    by_contra hle
    have hS0 : survivalFun μ t = 0 := le_antisymm (not_lt.mp hle) (survivalFun_nonneg μ t)
    have hI0 : mrlTailIntegral μ t = 0 := by
      rw [mrlTailIntegral_def]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
        le_antisymm ((antitone_survivalFun μ (le_of_lt hu)).trans_eq hS0) (survivalFun_nonneg μ u)
    linarith
  · intro hS
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousWithinAt_iff.mp (rightContinuous_survivalFun μ t)
        (survivalFun μ t / 2) (half_pos hS)
    have hle_δ : t ≤ t + δ / 2 := by linarith
    have hsplit : mrlTailIntegral μ t =
        (∫ u in Ioc t (t + δ / 2), survivalFun μ u) + mrlTailIntegral μ (t + δ / 2) := by
      rw [mrlTailIntegral_def, mrlTailIntegral_def, ← Ioc_union_Ioi_eq_Ioi hle_δ,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (integrableOn_survivalFun_Ioc μ t (t + δ / 2))
          (integrableOn_survivalFun_Ioi hμ (t + δ / 2))]
    have htail_nn : 0 ≤ mrlTailIntegral μ (t + δ / 2) := by
      rw [mrlTailIntegral_def]
      exact setIntegral_nonneg measurableSet_Ioi fun u _ ↦ survivalFun_nonneg μ u
    have hbox : (δ / 2) * (survivalFun μ t / 2) ≤ ∫ u in Ioc t (t + δ / 2), survivalFun μ u := by
      calc (δ / 2) * (survivalFun μ t / 2)
          = ∫ _ in Ioc t (t + δ / 2), (survivalFun μ t / 2) := by
              rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
              ring
        _ ≤ ∫ u in Ioc t (t + δ / 2), survivalFun μ u := by
              refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                (integrableOn_survivalFun_Ioc μ t (t + δ / 2)) measurableSet_Ioc fun u hu ↦ ?_
              have hdu : dist u t < δ := by
                rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]
                linarith [hu.2]
              have hdist := hδ hu.1.le hdu
              rw [Real.dist_eq, abs_lt] at hdist
              linarith [hdist.1]
    have hpos : 0 < (δ / 2) * (survivalFun μ t / 2) := by positivity
    linarith

private lemma antitone_of_continuousOn_of_hasDerivWithinAt_Ici_nonpos {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ico a b, ∃ d : ℝ, d ≤ 0 ∧ HasDerivWithinAt f d (Ici x) x) :
    f b ≤ f a := by
  by_contra hlt
  push Not at hlt
  have hab_lt : a < b := lt_of_le_of_ne hab fun heq ↦ by subst heq; exact lt_irrefl _ hlt
  set ε : ℝ := (f b - f a) / (2 * (b - a)) with hε_def
  have hε : 0 < ε := by rw [hε_def]; exact div_pos (sub_pos.mpr hlt) (by linarith)
  let g : ℝ → ℝ := fun x ↦ f x - f a - ε * (x - a)
  have hg_cont : ContinuousOn g (Icc a b) :=
    (hcont.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hg_a : g a = 0 := by simp [g]
  have hg_b : 0 < g b := by
    have : g b = (f b - f a) / 2 := by
      dsimp only [g]; rw [hε_def]; field_simp [(sub_pos.mpr hab_lt).ne']; ring
    linarith
  set S : Set ℝ := {x ∈ Icc a b | g x ≤ 0}
  have hS_ne : S.Nonempty := ⟨a, ⟨left_mem_Icc.mpr hab, hg_a.le⟩⟩
  have hS_bdd : BddAbove S := ⟨b, fun x hx ↦ hx.1.2⟩
  set c : ℝ := sSup S
  have hc_Icc : c ∈ Icc a b :=
    ⟨le_csSup hS_bdd ⟨left_mem_Icc.mpr hab, hg_a.le⟩, csSup_le hS_ne fun x hx ↦ hx.1.2⟩
  have hc_le : g c ≤ 0 := by
    have hS_closed : IsClosed S :=
      hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    exact (hS_closed.csSup_mem hS_ne hS_bdd).2
  have hc_lt : c < b := lt_of_le_of_ne hc_Icc.2 fun heq ↦ by rw [heq] at hc_le; linarith
  have hgt_right : ∀ x ∈ Ioc c b, 0 < g x := fun x hx ↦ by
    by_contra hle
    push Not at hle
    have hxS : x ∈ S := ⟨⟨hc_Icc.1.trans hx.1.le, hx.2⟩, hle⟩
    exact not_lt_of_ge (le_csSup hS_bdd hxS) hx.1
  obtain ⟨d, hd_le, hd_has⟩ := hderiv c ⟨hc_Icc.1, hc_lt⟩
  have hg_deriv : HasDerivWithinAt g (d - ε) (Ici c) c := by
    have h1 : HasDerivWithinAt (fun x ↦ f x - f a) d (Ici c) c := hd_has.sub_const (f a)
    have h2 : HasDerivWithinAt (fun x ↦ ε * (x - a)) ε (Ici c) c := by
      simpa using ((hasDerivWithinAt_id c (Ici c)).sub_const a).const_mul ε
    exact h1.sub h2
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hg_deriv
  have hIoi : Ici c \ {c} = Ioi c := by ext u; simp [lt_iff_le_and_ne, eq_comm]
  rw [hIoi] at hslope
  have hge0 : 0 ≤ d - ε := by
    refine ge_of_tendsto hslope ?_
    have hmem : Ioo c b ∈ 𝓝[>] c := Ioo_mem_nhdsGT hc_lt
    filter_upwards [hmem] with x hx
    rw [slope_def_field]
    have hgx : 0 < g x := hgt_right x ⟨hx.1, hx.2.le⟩
    exact div_nonneg (by linarith) (sub_pos.mpr hx.1).le
  linarith

/-- **Lemma 2.6(v) (general measure form)**: For probability measures `μ, ν` on `ℝ` with finite
first moments, `μ ≤_mrl ν` holds if and only if
`{t | 0 < survivalFun μ t} ⊆ {t | 0 < survivalFun ν t}` and the integrated survival-tail ratio
`mrlTailRatio μ ν` is antitone on `{t | 0 < mrlTailIntegral ν t}`. -/
theorem mrlOrder_iff_antitoneOn_mrlTailRatio {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    MrlOrder μ ν ↔
      (∀ t : ℝ, 0 < survivalFun μ t → 0 < survivalFun ν t) ∧
        AntitoneOn (mrlTailRatio μ ν) {t : ℝ | 0 < mrlTailIntegral ν t} := by
  have hratio_eq : mrlTailRatio μ ν = fun t ↦ mrlTailIntegral μ t / mrlTailIntegral ν t :=
    funext (mrlTailRatio_def μ ν)
  constructor
  · intro hmrl
    have hmrl' := mrlOrder_iff.mp hmrl
    refine ⟨fun t hμt ↦ (hmrl' t hμt).1, fun a ha b hb hab ↦ ?_⟩
    have hIν_pos : ∀ x ∈ Icc a b, 0 < mrlTailIntegral ν x := fun x hx ↦
      lt_of_lt_of_le hb (antitone_mrlTailIntegral hν hx.2)
    have hcont : ContinuousOn (mrlTailRatio μ ν) (Icc a b) := by
      rw [hratio_eq]
      exact (continuous_mrlTailIntegral hμ).continuousOn.div
        (continuous_mrlTailIntegral hν).continuousOn fun x hx ↦ (hIν_pos x hx).ne'
    refine antitone_of_continuousOn_of_hasDerivWithinAt_Ici_nonpos hab hcont fun x hx ↦ ?_
    have hIνx : 0 < mrlTailIntegral ν x := hIν_pos x ⟨hx.1, hx.2.le⟩
    have hd_num := hasDerivWithinAt_mrlTailIntegral_Ici hμ x
    have hd_den := hasDerivWithinAt_mrlTailIntegral_Ici hν x
    have hd : HasDerivWithinAt (mrlTailRatio μ ν)
        (((-survivalFun μ x) * mrlTailIntegral ν x -
          mrlTailIntegral μ x * (-survivalFun ν x)) / (mrlTailIntegral ν x) ^ 2) (Ici x) x := by
      rw [hratio_eq]
      exact hd_num.div hd_den hIνx.ne'
    refine ⟨((-survivalFun μ x) * mrlTailIntegral ν x -
        mrlTailIntegral μ x * (-survivalFun ν x)) / (mrlTailIntegral ν x) ^ 2, ?_, hd⟩
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    rcases (survivalFun_nonneg μ x).eq_or_lt with hSμ0 | hSμ_pos
    · have hIμ0 : mrlTailIntegral μ x = 0 := by
        by_contra hne
        have hIμ_nn : 0 ≤ mrlTailIntegral μ x := by
          rw [mrlTailIntegral_def]
          exact setIntegral_nonneg measurableSet_Ioi fun u _ ↦ survivalFun_nonneg μ u
        have hpos : 0 < mrlTailIntegral μ x := lt_of_le_of_ne hIμ_nn (Ne.symm hne)
        have := (mrlTailIntegral_pos_iff_survivalFun_pos hμ x).mp hpos
        linarith
      rw [← hSμ0, hIμ0]
      norm_num
    · obtain ⟨hSν_pos, hle⟩ := hmrl' x hSμ_pos
      rw [meanResidualLife_def, meanResidualLife_def, div_le_div_iff₀ hSμ_pos hSν_pos,
        ← mrlTailIntegral_def, ← mrlTailIntegral_def] at hle
      linarith
  · rintro ⟨hdom, hanti⟩
    rw [mrlOrder_iff]
    intro t hSμ
    have hSν : 0 < survivalFun ν t := hdom t hSμ
    refine ⟨hSν, ?_⟩
    have hIνt : 0 < mrlTailIntegral ν t := (mrlTailIntegral_pos_iff_survivalFun_pos hν t).mpr hSν
    have hd : HasDerivWithinAt (mrlTailRatio μ ν)
        (((-survivalFun μ t) * mrlTailIntegral ν t -
          mrlTailIntegral μ t * (-survivalFun ν t)) / (mrlTailIntegral ν t) ^ 2) (Ici t) t := by
      rw [hratio_eq]
      exact (hasDerivWithinAt_mrlTailIntegral_Ici hμ t).div
        (hasDerivWithinAt_mrlTailIntegral_Ici hν t) hIνt.ne'
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd
    have hIoi : Ici t \ {t} = Ioi t := by ext u; simp [lt_iff_le_and_ne]
    rw [hIoi] at hslope
    have hpos_ev : ∀ᶠ s in 𝓝[>] t, 0 < mrlTailIntegral ν s := by
      have hcont : ContinuousAt (mrlTailIntegral ν) t :=
        (continuous_mrlTailIntegral hν).continuousAt
      exact nhdsWithin_le_nhds (hcont.eventually (eventually_gt_nhds hIνt))
    have hderiv_nonpos :
        ((-survivalFun μ t) * mrlTailIntegral ν t - mrlTailIntegral μ t * (-survivalFun ν t)) /
            (mrlTailIntegral ν t) ^ 2 ≤ 0 := by
      refine le_of_tendsto hslope ?_
      filter_upwards [eventually_mem_nhdsWithin, hpos_ev] with s hts hIνs
      rw [slope_def_field]
      have hratio : mrlTailRatio μ ν s ≤ mrlTailRatio μ ν t :=
        hanti hIνt hIνs (le_of_lt hts)
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hratio) (sub_pos.mpr hts).le
    have hnum_nonpos :
        (-survivalFun μ t) * mrlTailIntegral ν t -
          mrlTailIntegral μ t * (-survivalFun ν t) ≤ 0 := by
      have hmul := mul_nonpos_of_nonpos_of_nonneg hderiv_nonpos (sq_nonneg (mrlTailIntegral ν t))
      rwa [div_mul_cancel₀ _ (sq_pos_of_pos hIνt).ne'] at hmul
    rw [meanResidualLife_def, meanResidualLife_def, div_le_div_iff₀ hSμ hSν,
      ← mrlTailIntegral_def, ← mrlTailIntegral_def]
    linarith

/-- **Lemma 2.6(v) (global-support form)**: When `survivalFun ν t > 0` for all `t : ℝ`,
`MrlOrder μ ν ↔ Antitone (mrlTailRatio μ ν)`. -/
theorem mrlOrder_iff_antitone_mrlTailRatio {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (hν_pos : ∀ t : ℝ, 0 < survivalFun ν t) :
    MrlOrder μ ν ↔ Antitone (mrlTailRatio μ ν) := by
  rw [mrlOrder_iff_antitoneOn_mrlTailRatio hμ hν]
  have hset : {t : ℝ | 0 < mrlTailIntegral ν t} = univ := by
    ext t
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact (mrlTailIntegral_pos_iff_survivalFun_pos hν t).mpr (hν_pos t)
  simp [hν_pos, hset, antitoneOn_univ]

/-- **Lemma 2.6(v) (random-variable form)**: For integrable random variables `X, Y`,
`X ≤_mrl Y` holds if and only if `{t | 0 < S_X(t)} ⊆ {t | 0 < S_Y(t)}` and
`mrlTailRatio (P.map X) (P.map Y)` is antitone on `{t | 0 < mrlTailIntegral (P.map Y) t}`. -/
theorem mrlOrder_map_iff_antitoneOn_mrlTailRatio
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    MrlOrder (P.map X) (P.map Y) ↔
      (∀ t : ℝ, 0 < survivalFun (P.map X) t → 0 < survivalFun (P.map Y) t) ∧
        AntitoneOn (mrlTailRatio (P.map X) (P.map Y))
          {t : ℝ | 0 < mrlTailIntegral (P.map Y) t} := by
  obtain ⟨_, hXi⟩ := isProbabilityMeasure_and_integrable_id_map hX
  obtain ⟨_, hYi⟩ := isProbabilityMeasure_and_integrable_id_map hY
  exact mrlOrder_iff_antitoneOn_mrlTailRatio hXi hYi

end MrlCharacterization

end Papers.arxiv_1904_02264
