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

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_1904_02264.Characterizations

/-!
# Additivity of Stochastic Orders (and Starshaped Refutation)

Formalizes Section 4, Theorem 4.1(i) (`ManuscriptFile.tex:168-171, 195-215`: additivity of `≤_m`,
`≤_Lt`, `≤_conv`, `≤_icx`, and the formal counterexample refuting additivity of `≤_ss`) together
with the MGF order duality of Definition 2.4(v) (`ManuscriptFile.tex:101`) from Mohsen Soltanifar,
*Some Results on the Additivity and Multiplication Order Preserving Properties of Stochastic
Orders* (`arXiv:1904.02264v5`, *Mathematics* 2022, 10(22), 4362).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1904_02264.momentOrder_conv_right`,
  `Papers.arxiv_1904_02264.momentOrder_add_of_indepFun`
* `Papers.arxiv_1904_02264.laplaceOrder_conv_right`,
  `Papers.arxiv_1904_02264.laplaceOrder_add_of_indepFun`
* `Papers.arxiv_1904_02264.mgfOrder_conv_right`,
  `Papers.arxiv_1904_02264.mgfOrder_add_of_indepFun`
* `Papers.arxiv_1904_02264.isConvolutionDominated_conv_right_via_laplaceRatio`,
  `Papers.arxiv_1904_02264.isConvolutionDominated_conv_right`,
  `Papers.arxiv_1904_02264.isConvolutionDominated_add_of_indepFun`
* `Papers.arxiv_1904_02264.isIncreasingConvexOrder_conv_right`,
  `Papers.arxiv_1904_02264.isIncreasingConvexOrder_add_of_indepFun`
* `Papers.arxiv_1904_02264.starshapedCounterexampleLawY`,
  `Papers.arxiv_1904_02264.starshapedOrder_dirac_one_starshapedCounterexampleLawY`,
  `Papers.arxiv_1904_02264.not_starshapedOrder_conv_dirac_one`,
  `Papers.arxiv_1904_02264.not_starshapedOrder_add_of_indepFun`

## Source correspondence

Compiled source: `ManuscriptFile.tex` (`arXiv:1904.02264v5`):
* Section 4, Theorem 4.1(i) (lines 168–171, 195–215): `momentOrder_add_of_indepFun`,
  `laplaceOrder_add_of_indepFun`, `isConvolutionDominated_conv_right_via_laplaceRatio`,
  `isConvolutionDominated_add_of_indepFun`, `isIncreasingConvexOrder_add_of_indepFun`, and the
  counterexample `not_starshapedOrder_add_of_indepFun` refuting additivity of `≤_ss`.
* Section 2, Definition 2.4(v) (line 101): `mgfOrder_conv_right`, `mgfOrder_add_of_indepFun`.

## Formalization notes

Theorem 4.1(i) (`ManuscriptFile.tex:168-171, 195-215`) lists `≤_ss` alongside `≤_m`, `≤_Lt`,
`≤_conv`, `≤_icx` as additive, whereas `≤_ss` is not closed under independent addition: for
`X ≡ 1`, `Y ~ (1/2) δ_0 + (1/2) δ_2`, and `Z ≡ 1`, we have `X ≤_ss Y` but `¬ (X + Z ≤_ss Y + Z)`
(tested by `g(t) = t · 1_{t ≥ 2}`). See `Papers/arxiv-1904.02264/README.md`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1904_02264

/-! ### Private Measure-Theoretic Helpers -/

private lemma ae_nonneg_of_Iio_zero_add {μ : Measure ℝ} (hμ0 : μ (Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  have hset : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by ext x; simp
  rw [ae_iff, hset]
  exact hμ0

private lemma isProbMap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    IsProbabilityMeasure (P.map X) :=
  (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance

private lemma conv_Iio_zero {μ η : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hμ0 : μ (Iio 0) = 0) (hη0 : η (Iio 0) = 0) :
    (μ ∗ η) (Iio 0) = 0 := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Iio]
  have hsub : (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Iio 0 ⊆ (Iio 0 ×ˢ univ) ∪ (univ ×ˢ Iio 0) := by
    intro p hp
    simp only [mem_preimage, mem_Iio, mem_union, mem_prod, mem_univ, and_true, true_and] at hp ⊢
    by_contra! hge
    linarith [hge.1, hge.2]
  exact measure_mono_null hsub <| measure_union_null
    (by simp [Measure.prod_prod, hμ0]) (by simp [Measure.prod_prod, hη0])

private lemma map_add_eq_conv_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (hXZ : IndepFun X Z P) :
    P.map (X + Z) = P.map X ∗ P.map Z := by
  rw [Measure.conv, ← hXZ.map_prod_eq_prod_map_map hX hZ,
    AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable (hX.prodMk hZ)]
  rfl

private lemma map_neg_conv (μ η : Measure ℝ) [SFinite η] :
    (μ ∗ η).map Neg.neg = μ.map Neg.neg ∗ η.map Neg.neg := by
  have hprod : (μ.map Neg.neg).prod (η.map Neg.neg) =
      (μ.prod η).map (Prod.map Neg.neg Neg.neg) :=
    Measure.map_prod_map μ η measurable_neg measurable_neg
  rw [Measure.conv, Measure.conv, hprod,
    Measure.map_map measurable_neg measurable_add,
    Measure.map_map measurable_add (measurable_neg.prodMap measurable_neg)]
  congr 1
  ext p
  simp [add_comm]

private lemma lintegral_finset_sum_meas {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
      have ha : Measurable (f a) := hf a (Finset.mem_insert_self a t)
      have ht : ∀ i ∈ t, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert hat]
      rw [lintegral_add_left ha, ih ht]

/-! ### Theorem 4.1(i): Additivity of `≤_m`, `≤_Lt` (and `≤_mgf`), `≤_conv`, `≤_icx` -/

section Additivity

/-- Convolution on the right by a nonnegative-support probability measure preserves
`MomentOrder`, proved via binomial expansion of `(x + z) ^ m`. -/
theorem momentOrder_conv_right {μ ν η : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (hμν : MomentOrder μ ν) (hη0 : η (Iio 0) = 0) :
    MomentOrder (μ ∗ η) (ν ∗ η) := by
  refine momentOrder_iff.mpr
    ⟨conv_Iio_zero hμν.measure_Iio_zero_left hη0,
     conv_Iio_zero hμν.measure_Iio_zero_right hη0, fun m ↦ ?_⟩
  have hcalc : ∀ ρ : Measure ℝ, [IsProbabilityMeasure ρ] → ρ (Iio 0) = 0 →
      ∫⁻ x, ENNReal.ofReal (x ^ m) ∂(ρ ∗ η) =
        ∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℝ≥0∞) *
            (∫⁻ x, ENNReal.ofReal (x ^ k) ∂ρ) *
            (∫⁻ z, ENNReal.ofReal (z ^ (m - k)) ∂η) := by
    intro ρ _ hρ0
    rw [Measure.conv,
      lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ m))
        (by fun_prop) measurable_add]
    have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(ρ.prod η), 0 ≤ p.1 ∧ 0 ≤ p.2 :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_nonneg_of_Iio_zero_add hρ0)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_nonneg_of_Iio_zero_add hη0))
    have hbin : (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((p.1 + p.2) ^ m)) =ᵐ[ρ.prod η]
        fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℝ≥0∞) *
            (ENNReal.ofReal (p.1 ^ k) * ENNReal.ofReal (p.2 ^ (m - k))) := by
      filter_upwards [hae_prod] with p hp
      rw [add_pow, ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
        mul_nonneg (mul_nonneg (pow_nonneg hp.1 k) (pow_nonneg hp.2 (m - k)))
          (Nat.cast_nonneg _))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm _ (m.choose k : ℝ),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (pow_nonneg hp.1 k)]
    rw [lintegral_congr_ae hbin, lintegral_finset_sum_meas _ (fun k _ ↦ by fun_prop)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_prod_mul (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ k))
        (g := fun z : ℝ ↦ ENNReal.ofReal (z ^ (m - k))) (by fun_prop) (by fun_prop), mul_assoc]
  rw [hcalc μ hμν.measure_Iio_zero_left, hcalc ν hμν.measure_Iio_zero_right]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul_left (mul_le_mul_right (hμν.lintegral_pow_le k) _) _

/-- Additivity of the moment order: if `X ≤_m Y`, `0 ≤_m Z`, and `Z` is independent of both `X`
and `Y`, then `X + Z ≤_m Y + Z`. -/
theorem momentOrder_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXZ : IndepFun X Z P) (hYZ : IndepFun Y Z P)
    (hXY : MomentOrder (P.map X) (P.map Y))
    (hZ0 : MomentOrder (Measure.dirac 0) (P.map Z)) :
    MomentOrder (P.map (X + Z)) (P.map (Y + Z)) := by
  have := isProbMap hX; have := isProbMap hY; have := isProbMap hZ
  rw [map_add_eq_conv_of_indepFun hX hZ hXZ, map_add_eq_conv_of_indepFun hY hZ hYZ]
  exact momentOrder_conv_right hXY hZ0.measure_Iio_zero_right

/-- Convolution on the right by a nonnegative-support probability measure preserves
`LaplaceOrder`. -/
theorem laplaceOrder_conv_right {μ ν η : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (hμν : LaplaceOrder μ ν) (hη0 : η (Iio 0) = 0) :
    LaplaceOrder (μ ∗ η) (ν ∗ η) := by
  refine laplaceOrder_iff.mpr
    ⟨conv_Iio_zero hμν.measure_Iio_zero_left hη0,
     conv_Iio_zero hμν.measure_Iio_zero_right hη0, fun s hs ↦ ?_⟩
  rw [mgf_id_conv, mgf_id_conv]
  exact mul_le_mul_of_nonneg_right (hμν.mgf_neg_le hs) mgf_nonneg

/-- Additivity of the Laplace transform order: if `X ≤_Lt Y`, `0 ≤_Lt Z`, and `Z` is independent
of both `X` and `Y`, then `X + Z ≤_Lt Y + Z`. -/
theorem laplaceOrder_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXZ : IndepFun X Z P) (hYZ : IndepFun Y Z P)
    (hXY : LaplaceOrder (P.map X) (P.map Y))
    (hZ0 : LaplaceOrder (Measure.dirac 0) (P.map Z)) :
    LaplaceOrder (P.map (X + Z)) (P.map (Y + Z)) := by
  have := isProbMap hX; have := isProbMap hY; have := isProbMap hZ
  rw [map_add_eq_conv_of_indepFun hX hZ hXZ, map_add_eq_conv_of_indepFun hY hZ hYZ]
  exact laplaceOrder_conv_right hXY hZ0.measure_Iio_zero_right

/-- Convolution on the right by a nonpositive-support probability measure preserves `MgfOrder`. -/
theorem mgfOrder_conv_right {μ ν η : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (hμν : MgfOrder μ ν) (hη0 : η (Ioi 0) = 0) :
    MgfOrder (μ ∗ η) (ν ∗ η) := by
  have := isProbMap (P := μ) measurable_neg.aemeasurable
  have := isProbMap (P := ν) measurable_neg.aemeasurable
  have := isProbMap (P := η) measurable_neg.aemeasurable
  have hη_neg0 : (η.map Neg.neg) (Iio 0) = 0 := by
    rw [Measure.map_apply measurable_neg measurableSet_Iio]
    have hpre : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 := by ext x; simp
    rw [hpre, hη0]
  rw [mgfOrder_iff_laplaceOrder_neg, map_neg_conv, map_neg_conv]
  exact laplaceOrder_conv_right (mgfOrder_iff_laplaceOrder_neg.mp hμν) hη_neg0

/-- Additivity of the moment generating function order: if `X ≤_mgf Y`, `Z ≤_mgf 0`, and `Z` is
independent of both `X` and `Y`, then `X + Z ≤_mgf Y + Z`. -/
theorem mgfOrder_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXZ : IndepFun X Z P) (hYZ : IndepFun Y Z P)
    (hXY : MgfOrder (P.map X) (P.map Y))
    (hZ0 : MgfOrder (P.map Z) (Measure.dirac 0)) :
    MgfOrder (P.map (X + Z)) (P.map (Y + Z)) := by
  have := isProbMap hX; have := isProbMap hY; have := isProbMap hZ
  rw [map_add_eq_conv_of_indepFun hX hZ hXZ, map_add_eq_conv_of_indepFun hY hZ hYZ]
  exact mgfOrder_conv_right hXY (mgfOrder_iff.mp hZ0).1

/-- Convolution preservation of `IsConvolutionDominated` proved via Laplace-ratio cancellation on
`(0, ∞)` when all three probability measures have finite Laplace transforms on `(0, ∞)`. -/
theorem isConvolutionDominated_conv_right_via_laplaceRatio {μ ν η : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (hμ : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) μ)
    (hν : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) ν)
    (hη : ∀ s : ℝ, 0 < s → Integrable (fun z : ℝ ↦ Real.exp (-s * z)) η)
    (hμν : IsConvolutionDominated μ ν) :
    IsConvolutionDominated (μ ∗ η) (ν ∗ η) := by
  have h1 := (isConvolutionDominated_iff_forall_iteratedDeriv_laplaceRatio hμ hν).mp hμν
  have hμη : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) (μ ∗ η) :=
    fun s hs ↦ integrable_exp_neg_mul_conv (hμ s hs) (hη s hs)
  have hνη : ∀ s : ℝ, 0 < s → Integrable (fun x : ℝ ↦ Real.exp (-s * x)) (ν ∗ η) :=
    fun s hs ↦ integrable_exp_neg_mul_conv (hν s hs) (hη s hs)
  refine (isConvolutionDominated_iff_forall_iteratedDeriv_laplaceRatio hμη hνη).mpr fun n s hs ↦ ?_
  have hev : laplaceRatio (μ ∗ η) (ν ∗ η) =ᶠ[𝓝 s] laplaceRatio μ ν :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun t ht ↦ laplaceRatio_conv_right hη ht
  rw [hev.iteratedDeriv_eq n]
  exact h1 n s hs

/-- Convolution on the right by an `SFinite` Borel measure preserves `IsConvolutionDominated`. -/
theorem isConvolutionDominated_conv_right {μ ν η : Measure ℝ} [SFinite η]
    (hμν : IsConvolutionDominated μ ν) :
    IsConvolutionDominated (μ ∗ η) (ν ∗ η) :=
  hμν.conv (IsConvolutionDominated.refl η)

/-- Additivity of the convolution order: if `X ≤_conv Y` and `Z` is independent of both `X` and
`Y`, then `X + Z ≤_conv Y + Z`. -/
theorem isConvolutionDominated_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXZ : IndepFun X Z P) (hYZ : IndepFun Y Z P)
    (hXY : IsConvolutionDominated (P.map X) (P.map Y)) :
    IsConvolutionDominated (P.map (X + Z)) (P.map (Y + Z)) := by
  have := isProbMap hZ
  rw [map_add_eq_conv_of_indepFun hX hZ hXZ, map_add_eq_conv_of_indepFun hY hZ hYZ]
  exact isConvolutionDominated_conv_right hXY

private lemma integrable_id_conv {μ η : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hμ : Integrable id μ) (hη : Integrable id η) :
    Integrable id (μ ∗ η) := by
  rw [Measure.conv, integrable_map_measure aestronglyMeasurable_id measurable_add.aemeasurable]
  change Integrable (fun p : ℝ × ℝ ↦ p.1 + p.2) (μ.prod η)
  exact (hμ.comp_fst η).add (hη.comp_snd μ)

private lemma setIntegral_one_sub_cdf_shift (ρ : Measure ℝ) (x z : ℝ) :
    ∫ t in Ioi x, (1 - cdf ρ (t - z)) = ∫ u in Ioi (x - z), (1 - cdf ρ u) := by
  have h1 := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun u : ℝ ↦ (Ioi (x - z)).indicator (fun w : ℝ ↦ 1 - cdf ρ w) u) z
  have hpre : (fun t : ℝ ↦ (Ioi (x - z)).indicator (fun w : ℝ ↦ 1 - cdf ρ w) (t - z)) =
      (Ioi x).indicator (fun t : ℝ ↦ 1 - cdf ρ (t - z)) := by
    ext t
    by_cases ht : x < t
    · have htz : x - z < t - z := by linarith
      simp [ht, htz]
    · have htz : ¬ x - z < t - z := by linarith
      simp [ht, htz]
  rw [hpre, integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi] at h1
  exact h1

private lemma integrable_callPayoff_add {ρ η : Measure ℝ}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]
    (hρ : Integrable id ρ) (hη : Integrable id η) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ callPayoff x (p.1 + p.2)) (ρ.prod η) := by
  have hsum : Integrable (fun p : ℝ × ℝ ↦ p.1 + p.2) (ρ.prod η) :=
    (hρ.comp_fst η).add (hη.comp_snd ρ)
  refine (hsum.norm.add (integrable_const |x|)).mono'
    ((lipschitzWith_one_callPayoff_right x).continuous.comp continuous_add).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (callPayoff_nonneg x _), callPayoff_apply]
  change max (p.1 + p.2 - x) 0 ≤ |p.1 + p.2| + |x|
  exact max_le (by linarith [le_abs_self (p.1 + p.2), neg_le_abs x]) (by positivity)

private lemma setIntegral_one_sub_cdf_shift_eq_call {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : Integrable id ρ) (x z : ℝ) :
    ∫ y, callPayoff x (y + z) ∂ρ = ∫ t in Ioi x, (1 - cdf ρ (t - z)) := by
  rw [setIntegral_one_sub_cdf_shift ρ x z]
  have hcall := callPriceMeasure_eq_setIntegral_survivalFun hρ (x - z)
  simp only [survivalFun_def] at hcall
  rw [← hcall, callPriceMeasure_apply]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [callPayoff_apply]
  congr 1
  ring

private lemma setIntegral_one_sub_cdf_conv {μ η : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hμ : Integrable id μ) (hη : Integrable id η) (x : ℝ) :
    ∫ t in Ioi x, (1 - cdf (μ ∗ η) t) =
      ∫ z, (∫ t in Ioi x, (1 - cdf μ (t - z))) ∂η := by
  have hconv_int : Integrable id (μ ∗ η) := integrable_id_conv hμ hη
  have hcall := callPriceMeasure_eq_setIntegral_survivalFun hconv_int x
  simp only [survivalFun_def] at hcall
  rw [← hcall, callPriceMeasure_apply, Measure.conv,
    integral_map measurable_add.aemeasurable
      (lipschitzWith_one_callPayoff_right x).continuous.aestronglyMeasurable,
    integral_prod_symm _ (integrable_callPayoff_add hμ hη x)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  exact setIntegral_one_sub_cdf_shift_eq_call hμ x z

/-- Convolution on the right by an integrable probability measure preserves
`IsIncreasingConvexOrder`, proved via the integrated tail characterization and Fubini's
theorem. -/
theorem isIncreasingConvexOrder_conv_right {μ ν η : Measure ℝ}
    [IsProbabilityMeasure η] (hη : Integrable id η)
    (hμν : IsIncreasingConvexOrder μ ν) :
    IsIncreasingConvexOrder (μ ∗ η) (ν ∗ η) := by
  obtain ⟨hμ_prob, hμ_int⟩ := hasFiniteFirstMoment_iff.mp hμν.hasFiniteFirstMoment_left
  obtain ⟨hν_prob, hν_int⟩ := hasFiniteFirstMoment_iff.mp hμν.hasFiniteFirstMoment_right
  have := hμ_prob
  have := hν_prob
  have h1 := (isIncreasingConvexOrder_iff_forall_setIntegral_one_sub_cdf hμ_int hν_int).mp hμν
  refine (isIncreasingConvexOrder_iff_forall_setIntegral_one_sub_cdf
    (integrable_id_conv hμ_int hη) (integrable_id_conv hν_int hη)).mpr fun x ↦ ?_
  rw [setIntegral_one_sub_cdf_conv hμ_int hη x, setIntegral_one_sub_cdf_conv hν_int hη x]
  have hint : ∀ ρ : Measure ℝ, [IsProbabilityMeasure ρ] → Integrable id ρ →
      Integrable (fun z : ℝ ↦ ∫ t in Ioi x, (1 - cdf ρ (t - z))) η := fun ρ _ hρ ↦
    (integrable_callPayoff_add hρ hη x).integral_prod_right.congr
      (ae_of_all _ fun z ↦ setIntegral_one_sub_cdf_shift_eq_call hρ x z)
  refine integral_mono (hint μ hμ_int) (hint ν hν_int) fun z ↦ ?_
  rw [setIntegral_one_sub_cdf_shift μ x z, setIntegral_one_sub_cdf_shift ν x z]
  exact h1 (x - z)

/-- Additivity of the increasing convex order: if `X ≤_icx Y`, `Z` is integrable, and `Z` is
independent of both `X` and `Y`, then `X + Z ≤_icx Y + Z`. -/
theorem isIncreasingConvexOrder_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : Integrable Z P)
    (hXZ : IndepFun X Z P) (hYZ : IndepFun Y Z P)
    (hXY : IsIncreasingConvexOrder (P.map X) (P.map Y)) :
    IsIncreasingConvexOrder (P.map (X + Z)) (P.map (Y + Z)) := by
  have hZm : AEMeasurable Z P := hZ.aestronglyMeasurable.aemeasurable
  have := isProbMap hZm
  have hZi : Integrable id (P.map Z) :=
    (integrable_map_measure aestronglyMeasurable_id hZm).mpr hZ
  rw [map_add_eq_conv_of_indepFun hX hZm hXZ, map_add_eq_conv_of_indepFun hY hZm hYZ]
  exact isIncreasingConvexOrder_conv_right hZi hXY

end Additivity

/-! ### Non-Additivity of the Starshaped Order (`≤_ss`) -/

section StarshapedNonAdditivity

/-- Symmetric two-point law `(1/2) δ_0 + (1/2) δ_2` used to refute additivity of `≤_ss`. -/
noncomputable def starshapedCounterexampleLawY : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ)

/-- Definitional unfolding of `starshapedCounterexampleLawY`. -/
theorem starshapedCounterexampleLawY_def :
    starshapedCounterexampleLawY =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ) := by
  rfl

/-- `starshapedCounterexampleLawY` is a probability measure. -/
theorem isProbabilityMeasure_starshapedCounterexampleLawY :
    IsProbabilityMeasure starshapedCounterexampleLawY := by
  refine ⟨?_⟩
  simp [starshapedCounterexampleLawY_def, ENNReal.inv_two_add_inv_two]

/-- `δ_1 ≤_ss (1/2) δ_0 + (1/2) δ_2`: every starshaped function on `[0, ∞)` satisfies
`g(1) = g((1/2) · 2) ≤ (1/2) g(2) = (1/2) g(0) + (1/2) g(2)`. -/
theorem starshapedOrder_dirac_one_starshapedCounterexampleLawY :
    StarshapedOrder (Measure.dirac (1 : ℝ)) starshapedCounterexampleLawY := by
  rw [starshapedOrder_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [Measure.dirac_apply' _ measurableSet_Iio]
    simp
  · simp [starshapedCounterexampleLawY_def]
  · intro g hg
    have h1 : g 1 ≤ (1 / 2 : ℝ) * g 2 := by
      have hsub := (isStarshapedOnIci_iff.mp hg).2
        (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
      simpa using hsub
    have hg0 : g 0 = 0 := hg.map_zero
    rw [lintegral_dirac, starshapedCounterexampleLawY_def, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
      hg0, ENNReal.ofReal_zero, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [hhalf, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact ENNReal.ofReal_le_ofReal h1

/-- Shifting both `δ_1` and `(1/2) δ_0 + (1/2) δ_2` by `δ_1` breaks `≤_ss`, witnessed by
`g(t) = t · 1_{t ≥ 2}` where `E[g(X + 1)] = 2 > 3 / 2 = E[g(Y + 1)]`. -/
theorem not_starshapedOrder_conv_dirac_one :
    ¬ StarshapedOrder (Measure.dirac (1 : ℝ) ∗ Measure.dirac (1 : ℝ))
        (starshapedCounterexampleLawY ∗ Measure.dirac (1 : ℝ)) := by
  intro hss
  have hconvX : Measure.dirac (1 : ℝ) ∗ Measure.dirac (1 : ℝ) = Measure.dirac (2 : ℝ) := by
    rw [Measure.conv, Measure.dirac_prod_dirac, Measure.map_dirac' measurable_add]
    norm_num
  have hconvY : starshapedCounterexampleLawY ∗ Measure.dirac (1 : ℝ) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (3 : ℝ) := by
    have hsmul : ∀ (a : ℝ≥0∞) (x : ℝ),
        (a • Measure.dirac x) ∗ Measure.dirac (1 : ℝ) = a • Measure.dirac (x + 1) := by
      intro a x
      rw [Measure.conv, Measure.prod_smul_left, Measure.dirac_prod_dirac,
        Measure.map_smul, Measure.map_dirac' measurable_add]
      exact measurable_add.aemeasurable
    rw [starshapedCounterexampleLawY_def, Measure.add_conv, hsmul, hsmul]
    norm_num
  let g : ℝ → ℝ := fun t ↦ if 2 ≤ t then t else 0
  have hg : IsStarshapedOnIci g := isStarshapedOnIci_ite_Ici (c := 2)
  have hle := hss.lintegral_le hg
  rw [hconvX, hconvY, lintegral_dirac, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac] at hle
  have hg2 : g 2 = 2 := by dsimp [g]; split_ifs <;> linarith
  have hg1 : g 1 = 0 := by dsimp [g]; split_ifs <;> linarith
  have hg3 : g 3 = 3 := by dsimp [g]; split_ifs <;> linarith
  rw [hg2, hg1, hg3, ENNReal.ofReal_zero, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hle
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [hhalf, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hle
  have hreal : (2 : ℝ) ≤ (1 / 2 : ℝ) * 3 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle
  norm_num at hreal

/-- Formal counterexample showing that the starshaped order `≤_ss` is **not** closed under
independent addition (refuting the `≤_ss` part of Theorem 4.1(i), `ManuscriptFile.tex:168-171`). -/
theorem not_starshapedOrder_add_of_indepFun :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y Z : Ω → ℝ), AEMeasurable X P ∧ AEMeasurable Y P ∧ AEMeasurable Z P ∧
        (∀ᵐ ω ∂P, 0 ≤ X ω) ∧ (∀ᵐ ω ∂P, 0 ≤ Y ω) ∧ (∀ᵐ ω ∂P, 0 ≤ Z ω) ∧
        IndepFun X Z P ∧ IndepFun Y Z P ∧
        StarshapedOrder (P.map X) (P.map Y) ∧
        ¬ StarshapedOrder (P.map (X + Z)) (P.map (Y + Z)) := by
  have := isProbabilityMeasure_starshapedCounterexampleLawY
  let P : Measure (ℝ × ℝ) := (Measure.dirac (1 : ℝ)).prod starshapedCounterexampleLawY
  let X : ℝ × ℝ → ℝ := Prod.fst
  let Y : ℝ × ℝ → ℝ := Prod.snd
  let Z : ℝ × ℝ → ℝ := fun _ ↦ (1 : ℝ)
  have hmapX : P.map X = Measure.dirac (1 : ℝ) := by simp [P, X]
  have hmapY : P.map Y = starshapedCounterexampleLawY := by simp [P, Y]
  have hmapZ : P.map Z = Measure.dirac (1 : ℝ) := by simp [Z]
  have hXZ : IndepFun X Z P := indepFun_const_right X (1 : ℝ)
  have hYZ : IndepFun Y Z P := indepFun_const_right Y (1 : ℝ)
  refine ⟨ℝ × ℝ, inferInstance, P, inferInstance, X, Y, Z,
    measurable_fst.aemeasurable, measurable_snd.aemeasurable, measurable_const.aemeasurable,
    ?_, ?_, ae_of_all _ (fun _ ↦ by norm_num), hXZ, hYZ, ?_, ?_⟩
  · have h0 : (P.map X) (Iio 0) = 0 := by
      rw [hmapX, Measure.dirac_apply' _ measurableSet_Iio]; simp
    exact ae_of_ae_map measurable_fst.aemeasurable (ae_nonneg_of_Iio_zero_add h0)
  · have h0 : (P.map Y) (Iio 0) = 0 := by
      rw [hmapY]
      simp [starshapedCounterexampleLawY_def]
    exact ae_of_ae_map measurable_snd.aemeasurable (ae_nonneg_of_Iio_zero_add h0)
  · rw [hmapX, hmapY]
    exact starshapedOrder_dirac_one_starshapedCounterexampleLawY
  · rw [map_add_eq_conv_of_indepFun measurable_fst.aemeasurable measurable_const.aemeasurable hXZ,
      map_add_eq_conv_of_indepFun measurable_snd.aemeasurable measurable_const.aemeasurable hYZ,
      hmapX, hmapY, hmapZ]
    exact not_starshapedOrder_conv_dirac_one

end StarshapedNonAdditivity

end Papers.arxiv_1904_02264
