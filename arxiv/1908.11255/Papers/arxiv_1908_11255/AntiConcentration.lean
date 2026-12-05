module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vishesh Jain, "Quantitative invertibility of random matrices: a combinatorial perspective",
arXiv:1908.11255v3 (2021-09-03), https://arxiv.org/abs/1908.11255, published in Discrete Analysis
2021:10 (doi:10.19086/da.27994, published 2021-09-06). Original paper copyright (c) 2019-2021
Vishesh Jain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1908_11255.FourierAntiConc

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Complex Anti-Concentration and Single-Vector Invertibility

Uniform anti-concentration on the complex unit sphere and single-vector invertibility via Laplace
tensorization (`arXiv:1908.11255v3`, Section 2.1).

## Main declarations

* `exists_closedBall_le_of_isGoodComplexLaw`: non-degeneracy small-ball bound
  derived directly from `IsGoodComplexLaw`.
* `exists_anticoncentration_of_isGoodComplexLaw`,
  `exists_anticoncentration_of_hasFiniteNonzeroVar`: uniform anti-concentration
  for weighted sums on the complex unit sphere (`Lemma 2.3`).
* `exists_invertibility_single_vector_of_isGoodComplexLaw`,
  `exists_invertibility_single_vector`: single-vector invertibility tail bound
  `P(‖(M + N_n) v‖₂ ≤ c √n) ≤ (1 - c)^n` (`Lemma 2.4`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1908.11255v3`):
- Lemma 2.3:
  `exists_anticoncentration_of_isGoodComplexLaw`,
  `exists_anticoncentration_of_hasFiniteNonzeroVar`.
- Lemma 2.4:
  `exists_invertibility_single_vector_of_isGoodComplexLaw`,
  `exists_invertibility_single_vector`.

-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_1908_11255

open ProbabilityTheory

/-! ### 1. Complex Lévy anti-concentration on the unit sphere (Lemma 2.3) -/

section Anticoncentration

/-- Every `C`-good complex probability law `μ` satisfies a uniform non-degeneracy small-ball bound:
`μ(B(x, (3 * C)⁻¹)) ≤ 1 - (2 * C)⁻¹` for all `x ∈ ℂ`. -/
theorem exists_closedBall_le_of_isGoodComplexLaw {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {C : ℝ} (hC : IsGoodComplexLaw μ C) :
    ∀ x : ℂ, μ.real {z : ℂ | ‖z - x‖ ≤ (3 * C)⁻¹} ≤ 1 - (2 * C)⁻¹ := by
  have hC1 : 1 ≤ C := hC.one_le
  have hC_pos : 0 < C := hC.pos
  intro x
  let A : Set ℂ := {z : ℂ | ‖z - x‖ ≤ (3 * C)⁻¹}
  let W : Set (ℂ × ℂ) := {p : ℂ × ℂ | C⁻¹ ≤ ‖p.1 - p.2‖ ∧ ‖p.1 - p.2‖ ≤ C}
  have hW_meas : MeasurableSet W :=
    (measurableSet_le measurable_const (continuous_norm.measurable.comp
      (measurable_fst.sub measurable_snd))).inter
      (measurableSet_le (continuous_norm.measurable.comp
        (measurable_fst.sub measurable_snd)) measurable_const)
  have hdisj : Disjoint (A ×ˢ A) W := Set.disjoint_left.mpr fun p hpA hpW ↦ by
    have h1 : ‖p.1 - x‖ ≤ (3 * C)⁻¹ := hpA.1
    have h2 : ‖p.2 - x‖ ≤ (3 * C)⁻¹ := hpA.2
    have h3 : C⁻¹ ≤ ‖p.1 - p.2‖ := hpW.1
    have htri : ‖p.1 - p.2‖ ≤ ‖p.1 - x‖ + ‖p.2 - x‖ := by
      calc ‖p.1 - p.2‖ = ‖(p.1 - x) - (p.2 - x)‖ := by ring_nf
        _ ≤ ‖p.1 - x‖ + ‖p.2 - x‖ := norm_sub_le _ _
    have hlt : 2 * (3 * C)⁻¹ < C⁻¹ := by
      rw [mul_inv_rev, show (2 : ℝ) * (C⁻¹ * 3⁻¹) = (2 / 3 : ℝ) * C⁻¹ by ring]
      nlinarith [inv_pos.mpr hC_pos]
    linarith
  have hunion : (μ.prod μ).real (A ×ˢ A) + (μ.prod μ).real W ≤ 1 := by
    rw [← measureReal_union hdisj hW_meas]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hprod : (μ.prod μ).real (A ×ˢ A) = (μ.real A) ^ 2 := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, sq, measureReal_def]
  have hW_ge : C⁻¹ ≤ (μ.prod μ).real W := (isGoodComplexLaw_iff.mp hC).2
  have hsq_le : (μ.real A) ^ 2 ≤ (1 - (2 * C)⁻¹) ^ 2 := by
    have h1 : (μ.real A) ^ 2 ≤ 1 - C⁻¹ := by linarith
    have h2 : 1 - C⁻¹ ≤ (1 - (2 * C)⁻¹) ^ 2 := by
      have hpos_sq : 0 ≤ ((2 * C)⁻¹) ^ 2 := sq_nonneg _
      have hhalf : 2 * (2 * C)⁻¹ = C⁻¹ := by field_simp [hC_pos.ne']
      nlinarith
    exact h1.trans h2
  have hrhs_nn : 0 ≤ 1 - (2 * C)⁻¹ := by
    rw [sub_nonneg]
    exact inv_le_one_of_one_le₀ (by linarith)
  exact (pow_le_pow_iff_left₀ measureReal_nonneg hrhs_nn two_ne_zero).mp hsq_le

private lemma integral_exp_neg_mul_norm_sq_complex {b : ℝ} (hb : 0 < b) :
    ∫ z : ℂ, Real.exp (-b * ‖z‖ ^ 2) = Real.pi / b := by
  have hb_re : 0 < (b : ℂ).re := by simpa using hb
  have hint := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℂ) hb_re 0 0
  have hfin : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  rw [hfin] at hint
  simp only [Nat.cast_ofNat, div_self (two_ne_zero : (2 : ℂ) ≠ 0), Complex.cpow_one,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
    norm_zero, Complex.ofReal_zero, zero_div, Complex.exp_zero, mul_one] at hint
  have hint_c : Integrable (fun z : ℂ ↦ Complex.exp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2)) := by
    simpa only [zero_mul, add_zero] using
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) hb_re 0 0
  have hre : (∫ z : ℂ, Complex.exp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2)).re =
      ∫ z : ℂ, Real.exp (-b * ‖z‖ ^ 2) := by
    have hcomm := (Complex.reCLM.integral_comp_comm hint_c).symm
    change (∫ z : ℂ, Complex.exp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2)).re =
      ∫ z : ℂ, (Complex.exp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2)).re at hcomm
    rw [hcomm]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [show -(b : ℂ) * (‖z‖ : ℂ) ^ 2 = ((-b * ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [← hre, hint]
  rw [show (Real.pi : ℂ) / (b : ℂ) = ((Real.pi / b : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

private lemma integrable_exp_neg_mul_norm_sq_complex {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : ℂ ↦ Real.exp (-b * ‖z‖ ^ 2)) := by
  have hb_re : 0 < (b : ℂ).re := by simpa using hb
  have hint := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) hb_re 0 0
  have hnorm := hint.norm
  convert hnorm using 1
  ext z
  rw [zero_mul, add_zero, show -(b : ℂ) * (‖z‖ : ℂ) ^ 2 = ((-b * ‖z‖ ^ 2 : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_exp_ofReal]

private lemma lawLevyConc_singleton_le {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {n : ℕ} {a : Fin n → ℂ} {i₀ : Fin n} {r δ v₀ u₀ : ℝ} (hδ : 0 < δ) (ha : δ ≤ ‖a i₀‖)
    (hr : r ≤ δ * v₀) (hconc : ∀ x : ℂ, μ.real {z : ℂ | ‖z - x‖ ≤ v₀} ≤ u₀) :
    lawLevyConc a μ r ≤ u₀ := by
  have ha_ne : a i₀ ≠ 0 := norm_pos_iff.mp (hδ.trans_le ha)
  have hrestrict := lawLevyConc_le_restrict a μ {i₀} r
  refine hrestrict.trans ?_
  rw [lawLevyConc_def]
  refine complexLevyConc_le_of_forall fun x ↦ ?_
  let P : Measure (Fin n → ℂ) := Measure.pi fun _ : Fin n ↦ μ
  have hsum_eq : ∀ ω : Fin n → ℂ,
      (∑ i : Fin n, (if i ∈ ({i₀} : Finset (Fin n)) then a i else 0) * ω i) =
        a i₀ * ω i₀ := fun ω ↦ by simp
  simp_rw [hsum_eq]
  have hset : {ω : Fin n → ℂ | ‖a i₀ * ω i₀ - x‖ ≤ r} =
      (Function.eval i₀) ⁻¹' {z : ℂ | ‖z - (a i₀)⁻¹ * x‖ ≤ r / ‖a i₀‖} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.eval]
    have hmul : a i₀ * ω i₀ - x = a i₀ * (ω i₀ - (a i₀)⁻¹ * x) := by
      rw [mul_sub, mul_inv_cancel_left₀ ha_ne]
    rw [hmul, norm_mul, le_div_iff₀ (norm_pos_iff.mpr ha_ne), mul_comm]
  rw [hset]
  have hmp : MeasurePreserving (Function.eval i₀) P μ :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i₀
  have hmeas_set : MeasurableSet {z : ℂ | ‖z - (a i₀)⁻¹ * x‖ ≤ r / ‖a i₀‖} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  rw [measureReal_def, hmp.measure_preimage hmeas_set.nullMeasurableSet, ← measureReal_def]
  by_cases hv₀ : 0 ≤ v₀
  · have hr_div : r / ‖a i₀‖ ≤ v₀ := by
      rw [div_le_iff₀ (norm_pos_iff.mpr ha_ne), mul_comm]
      exact hr.trans (mul_le_mul_of_nonneg_right ha hv₀)
    exact (measureReal_mono fun z hz ↦ le_trans hz hr_div).trans (hconc ((a i₀)⁻¹ * x))
  · push Not at hv₀
    have hempty_mu : {z : ℂ | ‖z - x‖ ≤ v₀} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hv₀.trans_le (norm_nonneg _)
    have hu0 : 0 ≤ u₀ := by
      have h0 := hconc x
      rw [hempty_mu, measureReal_empty] at h0
      exact h0
    have hr_neg : r < 0 := hr.trans_lt (mul_neg_of_pos_of_neg hδ hv₀)
    have hr_div_neg : r / ‖a i₀‖ < 0 := div_neg_of_neg_of_pos hr_neg (norm_pos_iff.mpr ha_ne)
    have hempty_z : {z : ℂ | ‖z - (a i₀)⁻¹ * x‖ ≤ r / ‖a i₀‖} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hr_div_neg.trans_le (norm_nonneg _)
    rw [hempty_z, measureReal_empty]
    exact hu0

private lemma sum_xiNormSq_add_I_smul_ge {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {C : ℝ} (hC : IsGoodComplexLaw μ C) {n : ℕ} {a : Fin n → ℂ} (ha_norm : ‖WithLp.toLp 2 a‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) (ha_max : ∀ i : Fin n, ‖a i‖ ≤ δ)
    {z : ℂ} (hz : ‖z‖ ≤ (2 * C * δ)⁻¹) :
    C⁻¹ ^ 3 * ‖z‖ ^ 2 ≤
      ∑ i : Fin n, (xiNormSq μ (a i * star z) + xiNormSq μ (Complex.I * (a i * star z))) := by
  have hC_pos : 0 < C := hC.pos
  let W : Set (ℂ × ℂ) := {p : ℂ × ℂ | C⁻¹ ≤ ‖p.1 - p.2‖ ∧ ‖p.1 - p.2‖ ≤ C}
  have hW_meas : MeasurableSet W :=
    (measurableSet_le measurable_const (continuous_norm.measurable.comp
      (measurable_fst.sub measurable_snd))).inter
      (measurableSet_le (continuous_norm.measurable.comp
        (measurable_fst.sub measurable_snd)) measurable_const)
  have hint_term : ∀ w : ℂ,
      Integrable (fun p : ℂ × ℂ ↦ torusDist (w * (p.1 - p.2)).re ^ 2) (μ.prod μ) := fun w ↦
    Integrable.of_bound (Continuous.aestronglyMeasurable (by
      have := continuous_torusDist; fun_prop)) (1 / 4) (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have := pow_le_pow_left₀ (torusDist_nonneg _)
        (torusDist_le_half (w * (p.1 - p.2)).re) 2
      linarith)
  have hI_re_eq : ∀ (i : Fin n) (p : ℂ × ℂ),
      ((Complex.I * (a i * star z)) * (p.1 - p.2)).re = -((a i * star z) * (p.1 - p.2)).im := by
    intro i p
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.mul_im]
    ring
  have hint_im : ∀ i : Fin n,
      Integrable (fun p : ℂ × ℂ ↦ torusDist ((a i * star z) * (p.1 - p.2)).im ^ 2)
        (μ.prod μ) := fun i ↦ by
    have hcongr : (fun p : ℂ × ℂ ↦ torusDist ((a i * star z) * (p.1 - p.2)).im ^ 2) =
        fun p : ℂ × ℂ ↦ torusDist ((Complex.I * (a i * star z)) * (p.1 - p.2)).re ^ 2 := by
      ext p
      rw [hI_re_eq i p, torusDist_neg]
    rw [hcongr]
    exact hint_term (Complex.I * (a i * star z))
  let g : ℂ × ℂ → ℝ := fun p ↦
    ∑ i : Fin n,
      (torusDist ((a i * star z) * (p.1 - p.2)).re ^ 2 +
        torusDist ((a i * star z) * (p.1 - p.2)).im ^ 2)
  have hg_int : Integrable g (μ.prod μ) :=
    integrable_finsetSum _ fun i _ ↦ (hint_term (a i * star z)).add (hint_im i)
  have hsum_eq :
      (∑ i : Fin n, (xiNormSq μ (a i * star z) + xiNormSq μ (Complex.I * (a i * star z)))) =
        ∫ p : ℂ × ℂ, g p ∂(μ.prod μ) := by
    have hI_eq : ∀ i : Fin n,
        xiNormSq μ (Complex.I * (a i * star z)) =
          ∫ p : ℂ × ℂ, torusDist ((a i * star z) * (p.1 - p.2)).im ^ 2 ∂(μ.prod μ) := fun i ↦ by
      rw [xiNormSq_def]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only
      rw [hI_re_eq i p, torusDist_neg]
    simp_rw [hI_eq, xiNormSq_def]
    have hint_pair : ∀ i : Fin n,
        (∫ p : ℂ × ℂ, torusDist ((a i * star z) * (p.1 - p.2)).re ^ 2 ∂(μ.prod μ) +
          ∫ p : ℂ × ℂ, torusDist ((a i * star z) * (p.1 - p.2)).im ^ 2 ∂(μ.prod μ)) =
          ∫ p : ℂ × ℂ,
            (torusDist ((a i * star z) * (p.1 - p.2)).re ^ 2 +
              torusDist ((a i * star z) * (p.1 - p.2)).im ^ 2) ∂(μ.prod μ) := fun i ↦
      (integral_add (hint_term (a i * star z)) (hint_im i)).symm
    simp_rw [hint_pair]
    exact (integral_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦
      (hint_term (a i * star z)).add (hint_im i)).symm
  have hpt_W : ∀ p ∈ W, C⁻¹ ^ 2 * ‖z‖ ^ 2 ≤ g p := by
    intro p hp
    have hnorm_a_sq : ∑ i : Fin n, ‖a i‖ ^ 2 = 1 := by
      have hsq := congrArg (· ^ 2) ha_norm
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa using hsq
    have hterm_eq : ∀ i : Fin n,
        torusDist ((a i * star z) * (p.1 - p.2)).re ^ 2 +
          torusDist ((a i * star z) * (p.1 - p.2)).im ^ 2 =
          ‖a i‖ ^ 2 * ‖z‖ ^ 2 * ‖p.1 - p.2‖ ^ 2 := by
      intro i
      let w : ℂ := (a i * star z) * (p.1 - p.2)
      have hw_le : ‖w‖ ≤ 1 / 2 := by
        calc ‖w‖ = ‖a i‖ * ‖z‖ * ‖p.1 - p.2‖ := by
              simp only [w, norm_mul, norm_star]
          _ ≤ δ * (2 * C * δ)⁻¹ * C := by
              gcongr
              · exact ha_max i
              · exact hp.2
          _ = 1 / 2 := by field_simp [hδ.ne', hC_pos.ne']
      have hre_le : |w.re| ≤ 1 / 2 := (Complex.abs_re_le_norm w).trans hw_le
      have him_le : |w.im| ≤ 1 / 2 := (Complex.abs_im_le_norm w).trans hw_le
      rw [torusDist_eq_abs_of_abs_le_half hre_le, torusDist_eq_abs_of_abs_le_half him_le,
        sq_abs, sq_abs]
      have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hsq]
      simp only [w, norm_mul, norm_star, mul_pow]
    have hsum_rew :
        (∑ i : Fin n,
          (torusDist (a i * star z * (p.1 - p.2)).re ^ 2 +
            torusDist (a i * star z * (p.1 - p.2)).im ^ 2)) =
          ∑ i : Fin n, ‖a i‖ ^ 2 * (‖z‖ ^ 2 * ‖p.1 - p.2‖ ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hterm_eq i]
      ring
    change C⁻¹ ^ 2 * ‖z‖ ^ 2 ≤
      ∑ i : Fin n,
        (torusDist (a i * star z * (p.1 - p.2)).re ^ 2 +
          torusDist (a i * star z * (p.1 - p.2)).im ^ 2)
    rw [hsum_rew, ← Finset.sum_mul, hnorm_a_sq, one_mul, mul_comm (‖z‖ ^ 2)]
    have hp_sq : C⁻¹ ^ 2 ≤ ‖p.1 - p.2‖ ^ 2 := pow_le_pow_left₀ (by positivity) hp.1 2
    exact mul_le_mul_of_nonneg_right hp_sq (sq_nonneg _)
  have hg_nonneg : ∀ p : ℂ × ℂ, 0 ≤ g p := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hlower :
      ∫ p : ℂ × ℂ, W.indicator (fun _ ↦ C⁻¹ ^ 2 * ‖z‖ ^ 2) p ∂(μ.prod μ) ≤
        ∫ p : ℂ × ℂ, g p ∂(μ.prod μ) := by
    refine integral_mono ((integrable_const _).indicator hW_meas) hg_int fun p ↦ ?_
    by_cases hp : p ∈ W
    · rw [Set.indicator_of_mem hp]; exact hpt_W p hp
    · rw [Set.indicator_of_notMem hp]; exact hg_nonneg p
  rw [integral_indicator hW_meas, setIntegral_const, smul_eq_mul] at hlower
  have hlower' : (μ.prod μ).real W * (C⁻¹ ^ 2 * ‖z‖ ^ 2) ≤ ∫ p : ℂ × ℂ, g p ∂(μ.prod μ) := by
    simpa only [measureReal_def] using hlower
  rw [hsum_eq]
  calc C⁻¹ ^ 3 * ‖z‖ ^ 2
      = C⁻¹ * (C⁻¹ ^ 2 * ‖z‖ ^ 2) := by ring
    _ ≤ (μ.prod μ).real W * (C⁻¹ ^ 2 * ‖z‖ ^ 2) := by
        gcongr; exact (isGoodComplexLaw_iff.mp hC).2
    _ ≤ ∫ p : ℂ × ℂ, g p ∂(μ.prod μ) := hlower'

private lemma fourierEnergy_le_of_forall_abs_le {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {C : ℝ} (hC : IsGoodComplexLaw μ C) :
    let c₁ : ℝ := 1 / (2 * Real.pi * C ^ 3 + 1)
    let δ₀ : ℝ := Real.sqrt c₁ / (4 * C)
    ∀ {n : ℕ} {a : Fin n → ℂ}, ‖WithLp.toLp 2 a‖ = 1 → (∀ i : Fin n, ‖a i‖ ≤ δ₀) →
      fourierEnergy a μ ^ 2 ≤ 1 - c₁ / 2 := by
  intro c₁ δ₀ n a ha_norm ha_max
  have hC_pos : 0 < C := hC.pos
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  let R₀ : ℝ := (2 * C * δ₀)⁻¹
  have hR₀_sq : R₀ ^ 2 = 4 / c₁ := by
    dsimp [R₀, δ₀]
    rw [inv_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt hc₁_pos.le]
    field_simp [hC_pos.ne', hc₁_pos.ne']
    ring
  let w : Fin (n + n) → ℂ := Fin.append a (Complex.I • a)
  have hdouble : fourierEnergy a μ ^ 2 ≤ fourierEnergy w μ := by
    have hle := fourierEnergy_mul_le_append a (Complex.I • a) μ
    have hI : fourierEnergy (Complex.I • a) μ = fourierEnergy a μ := by
      rw [fourierEnergy_def, fourierEnergy_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      have hsum : ∑ i : Fin n, (Complex.I • a) i * x i = Complex.I * ∑ i : Fin n, a i * x i := by
        simp [Finset.mul_sum, mul_assoc]
      rw [hsum, norm_mul, Complex.norm_I, one_mul]
    rw [hI, ← sq] at hle
    exact hle
  have hfour := fourierEnergy_le_integral_xiNormSq w μ
  let F : ℂ → ℝ := fun z ↦
    Real.exp (-(∑ k : Fin (n + n), xiNormSq μ (w k * star z)) / 2 - Real.pi * ‖z‖ ^ 2)
  have hF_meas : Measurable F := by
    have hmeas_xi : ∀ k : Fin (n + n), Measurable fun z : ℂ ↦ xiNormSq μ (w k * star z) := by
      intro k
      simp_rw [xiNormSq_def]
      refine StronglyMeasurable.measurable ?_
      refine StronglyMeasurable.integral_prod_left (Continuous.stronglyMeasurable ?_)
      have : Continuous torusDist := continuous_torusDist
      fun_prop
    have hmeas_sum : Measurable fun z : ℂ ↦
        -(∑ k : Fin (n + n), xiNormSq μ (w k * star z)) / 2 - Real.pi * ‖z‖ ^ 2 :=
      ((Finset.measurable_sum _ fun k _ ↦ hmeas_xi k).neg.div_const 2).sub (by fun_prop)
    exact Real.continuous_exp.measurable.comp hmeas_sum
  have hF_le_pi : ∀ z : ℂ, F z ≤ Real.exp (-Real.pi * ‖z‖ ^ 2) := fun z ↦ by
    apply Real.exp_le_exp.mpr
    have hnn : 0 ≤ ∑ k : Fin (n + n), xiNormSq μ (w k * star z) :=
      Finset.sum_nonneg fun _ _ ↦ xiNormSq_nonneg μ _
    linarith
  have hF_int : Integrable F :=
    (integrable_exp_neg_mul_norm_sq_complex Real.pi_pos).mono' hF_meas.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hF_le_pi z)
  let b₁ : ℝ := Real.pi + C⁻¹ ^ 3 / 2
  have hb₁_pos : 0 < b₁ := by dsimp [b₁]; positivity
  let b₂ : ℝ := Real.pi / 2
  have hb₂_pos : 0 < b₂ := by dsimp [b₂]; positivity
  let g₁ : ℂ → ℝ := fun z ↦ Real.exp (-b₁ * ‖z‖ ^ 2)
  let g₂ : ℂ → ℝ := fun z ↦ Real.exp (-Real.pi / 2 * R₀ ^ 2) * Real.exp (-b₂ * ‖z‖ ^ 2)
  have hg₁_int : Integrable g₁ := integrable_exp_neg_mul_norm_sq_complex hb₁_pos
  have hg₂_int : Integrable g₂ :=
    (integrable_exp_neg_mul_norm_sq_complex hb₂_pos).const_mul _
  have hpt : ∀ z : ℂ, F z ≤ g₁ z + g₂ z := by
    intro z
    by_cases hz : ‖z‖ ≤ R₀
    · have hsum_w :
          (∑ k : Fin (n + n), xiNormSq μ (w k * star z)) =
            ∑ i : Fin n, (xiNormSq μ (a i * star z) + xiNormSq μ (Complex.I * (a i * star z))) := by
        dsimp [w]
        rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hl : Fin.append a (Complex.I • a) (Fin.castAdd n i) = a i :=
          Fin.append_left a (Complex.I • a) i
        have hr : Fin.append a (Complex.I • a) (Fin.natAdd n i) = (Complex.I • a) i :=
          Fin.append_right a (Complex.I • a) i
        change xiNormSq μ (Fin.append a (Complex.I • a) (Fin.castAdd n i) * star z) +
            xiNormSq μ (Fin.append a (Complex.I • a) (Fin.natAdd n i) * star z) =
          xiNormSq μ (a i * star z) + xiNormSq μ (Complex.I * (a i * star z))
        rw [hl, hr, Pi.smul_apply, smul_eq_mul, mul_assoc]
      have hge := sum_xiNormSq_add_I_smul_ge hC ha_norm hδ₀_pos ha_max hz
      have hle_g₁ : F z ≤ g₁ z := by
        dsimp [F, g₁, b₁]
        apply Real.exp_le_exp.mpr
        have hsum_w' :
            (∑ k : Fin (n + n), xiNormSq μ (w k * (starRingEnd ℂ) z)) =
              ∑ i : Fin n,
                (xiNormSq μ (a i * star z) + xiNormSq μ (Complex.I * (a i * star z))) :=
          hsum_w
        rw [hsum_w']
        linarith
      exact hle_g₁.trans (le_add_of_nonneg_right (by dsimp [g₂]; positivity))
    · push Not at hz
      have hz_sq : R₀ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hz.le 2
      have hle_g₂ : F z ≤ g₂ z := by
        refine (hF_le_pi z).trans ?_
        dsimp [g₂, b₂]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [Real.pi_pos]
      exact hle_g₂.trans (le_add_of_nonneg_left (by dsimp [g₁]; positivity))
  have hint_mono : ∫ z : ℂ, F z ≤ (∫ z : ℂ, g₁ z) + ∫ z : ℂ, g₂ z := by
    have h1 : ∫ z : ℂ, F z ≤ ∫ z : ℂ, (g₁ z + g₂ z) :=
      integral_mono hF_int (hg₁_int.add hg₂_int) hpt
    exact h1.trans_eq (integral_add hg₁_int hg₂_int)
  have hint₁ : ∫ z : ℂ, g₁ z = 1 - c₁ := by
    dsimp [g₁]
    rw [integral_exp_neg_mul_norm_sq_complex hb₁_pos]
    dsimp [b₁, c₁]
    have hden : Real.pi + C⁻¹ ^ 3 / 2 ≠ 0 := by positivity
    have hden2 : 2 * Real.pi * C ^ 3 + 1 ≠ 0 := by positivity
    field_simp [hC_pos.ne', Real.pi_pos.ne', hden, hden2]
    ring
  have hint₂ : ∫ z : ℂ, g₂ z ≤ c₁ / 2 := by
    dsimp [g₂]
    rw [integral_const_mul, integral_exp_neg_mul_norm_sq_complex hb₂_pos]
    have hpi_div : Real.pi / b₂ = 2 := by
      dsimp [b₂]; field_simp [Real.pi_pos.ne']
    rw [hpi_div]
    have hexp_inv : Real.exp (-Real.pi / 2 * R₀ ^ 2) ≤ (1 + Real.pi / 2 * R₀ ^ 2)⁻¹ := by
      have hexp_ge : 1 + Real.pi / 2 * R₀ ^ 2 ≤ Real.exp (Real.pi / 2 * R₀ ^ 2) := by
        linarith [Real.add_one_le_exp (Real.pi / 2 * R₀ ^ 2)]
      rw [show -Real.pi / 2 * R₀ ^ 2 = -(Real.pi / 2 * R₀ ^ 2) by ring, Real.exp_neg]
      exact inv_anti₀ (by positivity) hexp_ge
    have hfrac : (1 + Real.pi / 2 * R₀ ^ 2)⁻¹ * 2 ≤ c₁ / 2 := by
      have hpos1 : 0 < 1 + Real.pi / 2 * R₀ ^ 2 := by positivity
      rw [inv_mul_eq_div, div_le_div_iff₀ hpos1 zero_lt_two]
      have h1 : 4 ≤ Real.pi / 2 * 4 := by linarith [Real.pi_gt_three]
      have h2 : 4 ≤ c₁ * (1 + Real.pi / 2 * R₀ ^ 2) := by
        rw [hR₀_sq]
        have hmul : c₁ * (1 + Real.pi / 2 * (4 / c₁)) = c₁ + Real.pi / 2 * 4 := by
          field_simp [hc₁_pos.ne']
        rw [hmul]
        linarith
      linarith
    exact (mul_le_mul_of_nonneg_right hexp_inv zero_le_two).trans hfrac
  have hcalc : (∫ z : ℂ, g₁ z) + ∫ z : ℂ, g₂ z ≤ 1 - c₁ / 2 := by
    calc (∫ z : ℂ, g₁ z) + ∫ z : ℂ, g₂ z ≤ (1 - c₁) + c₁ / 2 := add_le_add hint₁.le hint₂
      _ = 1 - c₁ / 2 := by ring
  exact ((hdouble.trans hfour).trans hint_mono).trans hcalc

private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hprod : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith

/-- Uniform complex anti-concentration on the unit sphere for `C`-good laws:
there exists `c ∈ (0, 1)` depending only on `C` such that every unit vector `v : Fin n → ℂ`
satisfies `lawLevyConc v μ c ≤ 1 - c`. -/
theorem exists_anticoncentration_of_isGoodComplexLaw {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {C : ℝ} (hC : IsGoodComplexLaw μ C) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (n : ℕ) (v : Fin n → ℂ), ‖WithLp.toLp 2 v‖ = 1 → lawLevyConc v μ c ≤ 1 - c := by
  have hC1 : 1 ≤ C := hC.one_le
  have hC_pos : 0 < C := hC.pos
  let c₁ : ℝ := 1 / (2 * Real.pi * C ^ 3 + 1)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₁_lt1 : c₁ < 1 := by
    dsimp [c₁]
    rw [div_lt_one (by positivity)]
    have : 0 < 2 * Real.pi * C ^ 3 := by positivity
    linarith
  let δ₀ : ℝ := Real.sqrt c₁ / (4 * C)
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  let c : ℝ := min (min (δ₀ * (3 * C)⁻¹) ((2 * C)⁻¹)) (c₁ / 64)
  have hc_pos : 0 < c := by
    dsimp [c]
    exact lt_min (lt_min (mul_pos hδ₀_pos (inv_pos.mpr (by positivity))) (by positivity))
      (by positivity)
  have hc_lt1 : c < 1 := by
    refine (min_le_right _ _).trans_lt ?_
    linarith
  have hc_le_delta : c ≤ δ₀ * (3 * C)⁻¹ := (min_le_left _ _).trans (min_le_left _ _)
  have hc_le_halfC : c ≤ (2 * C)⁻¹ := (min_le_left _ _).trans (min_le_right _ _)
  have hc_le_c1 : c ≤ c₁ / 64 := min_le_right _ _
  refine ⟨c, hc_pos, hc_lt1, fun n v hv ↦ ?_⟩
  by_cases hexists : ∃ i₀ : Fin n, δ₀ ≤ ‖v i₀‖
  · rcases hexists with ⟨i₀, hi₀⟩
    have hball := exists_closedBall_le_of_isGoodComplexLaw hC
    exact (lawLevyConc_singleton_le hδ₀_pos hi₀ hc_le_delta hball).trans (by linarith)
  · push Not at hexists
    have hmax : ∀ i : Fin n, ‖v i‖ ≤ δ₀ := fun i ↦ (hexists i).le
    have hP_sq : fourierEnergy v μ ^ 2 ≤ 1 - c₁ / 2 :=
      fourierEnergy_le_of_forall_abs_le hC hv hmax
    have hsqrt_le : fourierEnergy v μ ≤ 1 - c₁ / 4 := by
      have hP_nn : 0 ≤ fourierEnergy v μ := fourierEnergy_nonneg v μ
      have hrhs_nn : 0 ≤ 1 - c₁ / 4 := by linarith
      have hsq : fourierEnergy v μ ^ 2 ≤ (1 - c₁ / 4) ^ 2 := by
        nlinarith [sq_nonneg c₁]
      exact (pow_le_pow_iff_left₀ hP_nn hrhs_nn two_ne_zero).mp hsq
    have hc_le_small : c ≤ 1 / 256 := by
      have hc1_le : c₁ ≤ 1 / 7 := by
        dsimp [c₁]
        apply one_div_le_one_div_of_le (by positivity)
        have hpi3 : 3 ≤ Real.pi := Real.pi_gt_three.le
        have hC3 : 1 ≤ C ^ 3 := one_le_pow₀ hC1
        nlinarith
      linarith
    have hpi_c : Real.pi * c ^ 2 ≤ c₁ / 16 := by
      have hpi_le4 : Real.pi ≤ 4 := Real.pi_lt_four.le
      calc Real.pi * c ^ 2 = (Real.pi * c) * c := by ring
        _ ≤ (4 * (1 / 256)) * (c₁ / 64) := by gcongr
        _ = (1 / 64) * (c₁ / 64) := by norm_num
        _ ≤ 1 * (c₁ / 16) := by nlinarith
        _ = c₁ / 16 := one_mul _
    have hexp_le : Real.exp (Real.pi * c ^ 2) ≤ 1 + c₁ / 8 := by
      have h1 := exp_le_one_add_two_mul (by positivity : 0 ≤ Real.pi * c ^ 2) (by linarith)
      linarith
    have hprod : Real.exp (Real.pi * c ^ 2) * fourierEnergy v μ ≤ 1 - c := by
      have h1 : Real.exp (Real.pi * c ^ 2) * fourierEnergy v μ ≤ (1 + c₁ / 8) * (1 - c₁ / 4) :=
        mul_le_mul hexp_le hsqrt_le (fourierEnergy_nonneg v μ) (by linarith)
      have h2 : (1 + c₁ / 8) * (1 - c₁ / 4) ≤ 1 - c₁ / 8 := by
        nlinarith [sq_nonneg c₁]
      have hc_le8 : c ≤ c₁ / 8 := hc_le_c1.trans (by linarith)
      linarith
    exact (lawLevyConc_le_exp_mul_fourierEnergy v μ c).trans hprod

/-- Uniform complex anti-concentration on the unit sphere:
for any complex probability law `μ` with finite nonzero variance, there exists `c ∈ (0, 1)`
depending only on `μ` such that `sup_{‖v‖₂ = 1} lawLevyConc v μ c ≤ 1 - c`. -/
theorem exists_anticoncentration_of_hasFiniteNonzeroVar {μ : Measure ℂ}
    (hμ : HasFiniteNonzeroVarComplexLaw μ) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (n : ℕ) (v : Fin n → ℂ), ‖WithLp.toLp 2 v‖ = 1 → lawLevyConc v μ c ≤ 1 - c := by
  have : IsProbabilityMeasure μ := (hasFiniteNonzeroVarComplexLaw_def μ |>.mp hμ).1
  obtain ⟨C, hC⟩ := exists_isGoodComplexLaw_of_hasFiniteNonzeroVar hμ
  exact exists_anticoncentration_of_isGoodComplexLaw hC

end Anticoncentration

/-! ### 2. Invertibility with respect to a single vector (Lemma 2.4) -/

section SingleVectorInvertibility

/-- Single-vector invertibility bound for `C`-good laws:
there exists `c ∈ (0, 1)` depending only on `C` such that for every deterministic `n × n`
matrix `M`, every i.i.d. `C`-good random matrix `N`, and every unit vector `v : Fin n → ℂ`,
`P(‖(M + N) v‖₂ ≤ c √n) ≤ (1 - c)^n`. -/
theorem exists_invertibility_single_vector_of_isGoodComplexLaw {μ : Measure ℂ}
    [IsProbabilityMeasure μ] {C : ℝ} (hC : IsGoodComplexLaw μ C) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (M : Matrix (Fin n) (Fin n) ℂ) (N : Ω → Matrix (Fin n) (Fin n) ℂ),
        IsIIDComplexMatrix N μ P →
        ∀ v : Fin n → ℂ, ‖WithLp.toLp 2 v‖ = 1 →
          P.real {ω | ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ c * Real.sqrt n} ≤ (1 - c) ^ n := by
  obtain ⟨c₂, hc₂_pos, hc₂_lt1, hanti⟩ := exists_anticoncentration_of_isGoodComplexLaw hC
  let c : ℝ := c₂ ^ 2 / 4
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_lt_c2_div : c ≤ c₂ / 4 := by
    dsimp [c]; nlinarith
  have hc_lt1 : c < 1 := by linarith
  refine ⟨c, hc_pos, hc_lt1, fun n Ω _ P _ M N hN v hv ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [EuclideanSpace.norm_eq] at hv
  · have hN_unfold := (isIIDComplexMatrix_iff).mp hN
    let s : ℝ := 2 / c₂ ^ 3
    have hs_pos : 0 < s := by dsimp [s]; positivity
    let X : Fin n → Ω → ℝ := fun i ω ↦ ‖((M + N ω) *ᵥ v) i‖
    have hX_meas : ∀ i : Fin n, Measurable (X i) := fun i ↦ by
      have hcoord : Measurable fun ω ↦ ((M + N ω) *ᵥ v) i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.add_apply]
        exact Finset.measurable_sum _ fun j _ ↦
          (measurable_const.add (hN_unfold.1 i j)).mul measurable_const
      exact continuous_norm.measurable.comp hcoord
    have hX_indep : iIndepFun X P := by
      have hrows := hN.iIndepFun_rows
      let g : Fin n → (Fin n → ℂ) → ℝ := fun i row ↦ ‖(M *ᵥ v) i + ∑ j : Fin n, v j * row j‖
      have hg_meas : ∀ i : Fin n, Measurable (g i) := fun i ↦ by
        refine continuous_norm.measurable.comp (measurable_const.add ?_)
        exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
      have hcomp := hrows.comp g hg_meas
      have heq : (fun i ω ↦ (g i ∘ fun ω j ↦ N ω i j) ω) = X := by
        ext i ω
        simp only [Function.comp_apply, g, X, Matrix.mulVec, dotProduct, Matrix.add_apply, add_mul,
          Finset.sum_add_distrib]
        congr 2
        refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rwa [heq] at hcomp
    have hsmall : ∀ i : Fin n, P.real {ω | |X i ω| ≤ c₂} ≤ 1 - c₂ := by
      intro i
      have hset : {ω | |X i ω| ≤ c₂} =
          {ω | ‖(∑ j : Fin n, v j * N ω i j) - (-(M *ᵥ v) i)‖ ≤ c₂} := by
        ext ω
        simp only [X, Set.mem_ofPred_eq, abs_of_nonneg (norm_nonneg _), sub_neg_eq_add]
        have halg : ((M + N ω) *ᵥ v) i = (∑ j : Fin n, v j * N ω i j) + (M *ᵥ v) i := by
          simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
            add_comm]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [halg]
      rw [hset]
      have hvec_le : P.real {ω | ‖(∑ j : Fin n, v j * N ω i j) - (-(M *ᵥ v) i)‖ ≤ c₂} ≤
          vecLevyConc v (fun j ω ↦ N ω i j) P c₂ := by
        rw [vecLevyConc_def]
        exact measureReal_norm_sub_le_complexLevyConc _ P c₂ _
      have hveq : vecLevyConc v (fun j ω ↦ N ω i j) P c₂ = lawLevyConc v μ c₂ :=
        vecLevyConc_eq_lawLevyConc v (fun j ↦ hN_unfold.1 i j) (hN.iIndepFun_row i)
          (fun j ↦ hN_unfold.2.2 i j) c₂
      exact hvec_le.trans (hveq.trans_le (hanti n v hv))
    have hten := hX_indep.measureReal_sum_sq_le_of_threshold hX_meas hc₂_pos
      (by linarith : 0 ≤ 1 - c₂) hs_pos (c ^ 2) hsmall
    have hset_eq : {ω | ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ c * Real.sqrt n} =
        {ω | ∑ i : Fin n, (X i ω) ^ 2 ≤ c ^ 2 * (n : ℝ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, X]
      have hrhs_nn : 0 ≤ c * Real.sqrt n := mul_nonneg hc_pos.le (Real.sqrt_nonneg _)
      rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hrhs_nn two_ne_zero,
        EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [hset_eq]
    have hexp_neg : Real.exp (-s * c₂ ^ 2) ≤ c₂ / 2 := by
      have hsc : -s * c₂ ^ 2 = -(2 / c₂) := by
        dsimp [s]; field_simp [hc₂_pos.ne']
      rw [hsc, Real.exp_neg]
      have hle_exp : 1 + 2 / c₂ ≤ Real.exp (2 / c₂) := by linarith [Real.add_one_le_exp (2 / c₂)]
      calc (Real.exp (2 / c₂))⁻¹ ≤ (1 + 2 / c₂)⁻¹ := inv_anti₀ (by positivity) hle_exp
        _ = c₂ / (c₂ + 2) := by field_simp [hc₂_pos.ne']
        _ ≤ c₂ / 2 := by gcongr; linarith
    have hexp_pos : Real.exp (s * c ^ 2) ≤ 1 + c₂ / 4 := by
      have hsr : s * c ^ 2 = c₂ / 8 := by
        dsimp [s, c]; field_simp [hc₂_pos.ne']; ring
      rw [hsr]
      have h1 := exp_le_one_add_two_mul (by positivity : 0 ≤ c₂ / 8) (by linarith)
      linarith
    have hbase : Real.exp (s * c ^ 2) * (1 - c₂ + Real.exp (-s * c₂ ^ 2)) ≤ 1 - c := by
      have hsum : 1 - c₂ + Real.exp (-s * c₂ ^ 2) ≤ 1 - c₂ / 2 := by linarith
      have hmul : Real.exp (s * c ^ 2) * (1 - c₂ + Real.exp (-s * c₂ ^ 2)) ≤
          (1 + c₂ / 4) * (1 - c₂ / 2) :=
        mul_le_mul hexp_pos hsum (by positivity) (by linarith)
      have hquad : (1 + c₂ / 4) * (1 - c₂ / 2) ≤ 1 - c₂ / 4 := by nlinarith [sq_nonneg c₂]
      linarith
    have hbase_nn : 0 ≤ Real.exp (s * c ^ 2) * (1 - c₂ + Real.exp (-s * c₂ ^ 2)) := by positivity
    exact hten.trans (pow_le_pow_left₀ hbase_nn hbase n)

/-- Single-vector invertibility bound:
for any complex probability law `μ` with finite nonzero variance, there exists `c ∈ (0, 1)`
depending only on `μ` such that for every deterministic `n × n` matrix `M`, every i.i.d. random
matrix `N` with entry law `μ`, and every unit vector `v : Fin n → ℂ`,
`P(‖(M + N) v‖₂ ≤ c √n) ≤ (1 - c)^n`. -/
theorem exists_invertibility_single_vector {μ : Measure ℂ} (hμ : HasFiniteNonzeroVarComplexLaw μ) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (M : Matrix (Fin n) (Fin n) ℂ) (N : Ω → Matrix (Fin n) (Fin n) ℂ),
        IsIIDComplexMatrix N μ P →
        ∀ v : Fin n → ℂ, ‖WithLp.toLp 2 v‖ = 1 →
          P.real {ω | ‖WithLp.toLp 2 ((M + N ω) *ᵥ v)‖ ≤ c * Real.sqrt n} ≤ (1 - c) ^ n := by
  have : IsProbabilityMeasure μ := (hasFiniteNonzeroVarComplexLaw_def μ |>.mp hμ).1
  obtain ⟨C, hC⟩ := exists_isGoodComplexLaw_of_hasFiniteNonzeroVar hμ
  exact exists_invertibility_single_vector_of_isGoodComplexLaw hC

end SingleVectorInvertibility

end Papers.arxiv_1908_11255
