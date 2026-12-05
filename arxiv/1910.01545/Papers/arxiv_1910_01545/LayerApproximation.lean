module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William H. Guss, Ruslan Salakhutdinov, "On
   Universal Approximation by Neural Networks with Uniform Guarantees on Approximation of
   Infinite Dimensional Maps", arXiv:1910.01545 (v1), https://arxiv.org/abs/1910.01545. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1910_01545.SampleFactorization
public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.UrysohnsLemma

/-!
# Riesz Operator Representation and Infinite-Dimensional Layer Approximation

This module formalizes Appendix Lemma 12 (`\label{lem:linear_operator}`, both the valid Riesz
weak* representation and the repaired dominated Radon–Nikodym integral representation) and Lemma 11
(`Layer Approximation`, `\label{lem:layer_approximation}`, Steps 1–3) of Guss and Salakhutdinov
(`arXiv:1910.01545v1`).

## Main declarations

- `Papers.arxiv_1910_01545.riesz_weakStar_representation`: valid Riesz–Markov–Kakutani and
  weak*-continuity core of Appendix Lemma 12 for bounded linear operators `Q : C(K, ℝ) →L[ℝ]
  C(K', ℝ)` on compact metric spaces.
- `Papers.arxiv_1910_01545.dominated_integral_operator_representation`: repaired Appendix Lemma 12
  under uniform domination by a finite Borel measure `ν`, yielding weak*-continuous Radon–Nikodym
  kernels `W t ∈ L¹(ν)`.
- `Papers.arxiv_1910_01545.exists_functionalLayer_approx_clm` and
  `Papers.arxiv_1910_01545.exists_operatorLayer_approx_clm`: Steps 1 and 2 of Lemma 11 for
  arbitrary continuous linear encoders/decoders using continuous normalized Lebesgue bump kernels
  under `HasFullLebesgueSupport K`.
- `Papers.arxiv_1910_01545.basisLayer_of_affine`: exact (`\natural_0`) basis-layer
  realization `T^{\mathfrak{b}} = Δ^* ∘ Q` (Step 3 of Lemma 11).
- `Papers.arxiv_1910_01545.layer_approximation`: combined Lemma 11
  (`\label{lem:layer_approximation}`).

## Source correspondence

In `arXiv:1910.01545v1`:
- `sections/appendix.tex:9-43` (`Lemma 12`, `\label{lem:linear_operator}`):
  `riesz_weakStar_representation`, `dominated_integral_operator_representation`.
- `sections/proofs.tex:171-188` and `sections/appendix.tex:45-81`
  (`Lemma 11`, `\label{lem:layer_approximation}`):
  `exists_functionalLayer_approx_clm`, `exists_operatorLayer_approx_clm`, `basisLayer_of_affine`,
  `layer_approximation`.

## Formalization notes

Appendix Lemma 12 claims without domination hypotheses that the representing regular measures
`(μ_t)_{t ∈ K'}` of an arbitrary bounded linear operator `Q : C(K) → C(K')` are dominated by a
single measure `ν` (relying on the implication `‖μ_t‖ ≤ ‖μ_r‖ → μ_t ≪ μ_r`, which fails for
distinct Dirac measures). See `Errata.lean` (`dirac_not_absolutelyContinuous_of_ne`,
`no_finite_measure_dominating_identity_operator`). Here `riesz_weakStar_representation` proves the
valid Riesz–Markov–Kakutani + weak* continuity part, and
`dominated_integral_operator_representation` proves the Radon–Nikodym kernel representation under
the explicit domination assumption `|Q f t| ≤ C t * ∫ s, |f s| ∂ν`. Lemma 11 also makes explicit
the `HasFullLebesgueSupport K` condition used when dividing by Lebesgue ball measures in
`sections/appendix.tex:55`, and bypasses Lemma 12 in Step 2 via continuous bump kernels.
-/

public section

namespace Papers.arxiv_1910_01545

open MeasureTheory Metric Set
open scoped NNReal

/-! ### Appendix Lemma 12: Riesz Weak* and Dominated Integral Representations -/

section LinearOperatorRepresentation

/-- **Appendix Lemma 12 (Riesz weak* core, `\label{lem:linear_operator}`)**: For any compact metric
spaces `K, K'` and bounded linear operator `Q : C(K, ℝ) →L[ℝ] C(K', ℝ)`, evaluation at each
`t : K'` is represented by the regular finite Jordan parts `μPos t, μNeg t : Measure K` of
`signedRieszMarkovEquiv ((ContinuousMap.evalCLM ℝ t).comp Q)`, and the map
`t ↦ ∫ s, f s ∂(μPos t) - ∫ s, f s ∂(μNeg t)` is continuous on `K'` for every `f : C(K, ℝ)`. -/
theorem riesz_weakStar_representation {K K' : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [TopologicalSpace K'] (Q : C(K, ℝ) →L[ℝ] C(K', ℝ)) :
    ∃ (μPos μNeg : K' → Measure K),
      (∀ t : K', IsFiniteMeasure (μPos t) ∧ (μPos t).Regular) ∧
      (∀ t : K', IsFiniteMeasure (μNeg t) ∧ (μNeg t).Regular) ∧
      (∀ (t : K') (f : C(K, ℝ)),
        Q f t = (∫ s, f s ∂(μPos t)) - ∫ s, f s ∂(μNeg t)) ∧
      (∀ f : C(K, ℝ),
        Continuous fun t : K' ↦ (∫ s, f s ∂(μPos t)) - ∫ s, f s ∂(μNeg t)) := by
  let μ : K' → RadonSignedMeasure K :=
    fun t ↦ signedRieszMarkovEquiv ((ContinuousMap.evalCLM ℝ t).comp Q)
  let μPos : K' → Measure K := fun t ↦ (μ t).toSignedMeasure.toJordanDecomposition.posPart
  let μNeg : K' → Measure K := fun t ↦ (μ t).toSignedMeasure.toJordanDecomposition.negPart
  have hfinPos : ∀ t : K', IsFiniteMeasure (μPos t) := fun _ ↦ inferInstance
  have hfinNeg : ∀ t : K', IsFiniteMeasure (μNeg t) := fun _ ↦ inferInstance
  have hrep : ∀ (t : K') (f : C(K, ℝ)),
      Q f t = (∫ s, f s ∂(μPos t)) - ∫ s, f s ∂(μNeg t) := fun t f ↦ by
    have h := signedRieszMarkovEquiv_apply_integral ((ContinuousMap.evalCLM ℝ t).comp Q) f
    simpa [μ, μPos, μNeg, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply] using h
  refine ⟨μPos, μNeg,
    fun t ↦ ⟨hfinPos t, Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (μPos t)⟩,
    fun t ↦ ⟨hfinNeg t, Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (μNeg t)⟩,
    hrep, fun f ↦ ?_⟩
  have hfun : (fun t : K' ↦ (∫ s, f s ∂(μPos t)) - ∫ s, f s ∂(μNeg t)) = fun t ↦ Q f t := by
    ext t
    exact (hrep t f).symm
  rw [hfun]
  exact (Q f).continuous

private lemma absolutelyContinuous_of_radonSignedMeasure_le {K : Type*} [MeasurableSpace K]
    {ρ ν : Measure K} [IsFiniteMeasure ρ] [IsFiniteMeasure ν] {C : ℝ}
    (hle : RadonSignedMeasure.ofMeasure ρ ≤ C • RadonSignedMeasure.ofMeasure ν) :
    ρ ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_
  have hle_real := (RadonSignedMeasure.le_iff).mp hle s hs
  have hν_real : ν.real s = 0 := by simp [measureReal_def, hνs]
  rw [RadonSignedMeasure.smul_apply, RadonSignedMeasure.ofMeasure_apply hs,
    RadonSignedMeasure.ofMeasure_apply hs, hν_real, mul_zero] at hle_real
  have hzero_real : ρ.real s = 0 := le_antisymm hle_real measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top ρ s)).mp hzero_real

private lemma radonsigned_abs_le_of_integral_bound {K : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (φ : StrongDual ℝ C(K, ℝ)) (ν : Measure K) [IsFiniteMeasure ν] {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ f : C(K, ℝ), |φ f| ≤ C * ∫ s, |f s| ∂ν) :
    (signedRieszMarkovEquiv φ).toSignedMeasure.toJordanDecomposition.posPart ≪ ν ∧
    (signedRieszMarkovEquiv φ).toSignedMeasure.toJordanDecomposition.negPart ≪ ν := by
  let μ : RadonSignedMeasure K := signedRieszMarkovEquiv φ
  let τ : RadonSignedMeasure K := C • RadonSignedMeasure.ofMeasure ν
  have hτ_nonneg : 0 ≤ τ :=
    smul_nonneg hC (RadonSignedMeasure.ofMeasure_nonneg ν)
  have hμ_le : μ ≤ τ := by
    rw [← sub_nonneg, signedRieszMarkovEquiv_symm_nonneg_iff]
    intro f hf
    have hf_abs : ∀ s : K, |f s| = f s := fun s ↦ abs_of_nonneg (hf s)
    have hint_eq : (∫ s, |f s| ∂ν) = ∫ s, f s ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall hf_abs)
    have hbound : φ f ≤ C * ∫ s, f s ∂ν := by
      rw [← hint_eq]
      exact (le_abs_self (φ f)).trans (hdom f)
    have hval : signedRieszMarkovEquiv.symm (τ - μ) f = C * (∫ s, f s ∂ν) - φ f := by
      simp [τ, μ, map_sub, map_smul, signedRieszMarkovEquiv_symm_ofMeasure]
    rw [hval]
    linarith
  have hneg_μ_le : -μ ≤ τ := by
    rw [← sub_nonneg, signedRieszMarkovEquiv_symm_nonneg_iff]
    intro f hf
    have hf_abs : ∀ s : K, |f s| = f s := fun s ↦ abs_of_nonneg (hf s)
    have hint_eq : (∫ s, |f s| ∂ν) = ∫ s, f s ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall hf_abs)
    have hbound : -φ f ≤ C * ∫ s, f s ∂ν := by
      rw [← hint_eq]
      exact (neg_le_abs (φ f)).trans (hdom f)
    have hval : signedRieszMarkovEquiv.symm (τ - (-μ)) f = C * (∫ s, f s ∂ν) + φ f := by
      simp [τ, μ, map_smul, signedRieszMarkovEquiv_symm_ofMeasure]
    rw [hval]
    linarith
  have hpos_le : μ.posPart ≤ τ := RadonSignedMeasure.posPart_le_of_le hτ_nonneg hμ_le
  have hneg_le : μ.negPart ≤ τ := by
    have h1 := RadonSignedMeasure.posPart_le_of_le hτ_nonneg hneg_μ_le
    rwa [← RadonSignedMeasure.sup_zero_eq_posPart, ← RadonSignedMeasure.negPart_eq_neg_sup_zero]
      at h1
  rw [RadonSignedMeasure.posPart_def] at hpos_le
  rw [RadonSignedMeasure.negPart_def] at hneg_le
  exact ⟨absolutelyContinuous_of_radonSignedMeasure_le hpos_le,
    absolutelyContinuous_of_radonSignedMeasure_le hneg_le⟩

/-- **Appendix Lemma 12 (Repaired dominated form, `\label{lem:linear_operator}`)**: If `K, K'` are
compact metric spaces and `Q : C(K, ℝ) →L[ℝ] C(K', ℝ)` is dominated at each `t : K'` by a single
finite Borel measure `ν` on `K` via `|Q f t| ≤ C t * ∫ s, |f s| ∂ν`, then there exists a family
`W : K' → K → ℝ` with `W t ∈ L¹(ν)` representing `Q` as `Q f t = ∫ s, f s * W t s ∂ν` with
weak* continuity `t ↦ ∫ s, f s * W t s ∂ν`. -/
theorem dominated_integral_operator_representation {K K' : Type*}
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [TopologicalSpace K'] (Q : C(K, ℝ) →L[ℝ] C(K', ℝ))
    (ν : Measure K) [IsFiniteMeasure ν]
    (hdom : ∃ C : K' → ℝ, (∀ t, 0 ≤ C t) ∧ ∀ t (f : C(K, ℝ)), |Q f t| ≤ C t * ∫ s, |f s| ∂ν) :
    ∃ W : K' → K → ℝ,
      (∀ t : K', Integrable (W t) ν) ∧
      (∀ (t : K') (f : C(K, ℝ)), Q f t = ∫ s, f s * W t s ∂ν) ∧
      (∀ f : C(K, ℝ), Continuous fun t : K' ↦ ∫ s, f s * W t s ∂ν) := by
  obtain ⟨C, hC_nonneg, hC_bound⟩ := hdom
  let μ : K' → RadonSignedMeasure K :=
    fun t ↦ signedRieszMarkovEquiv ((ContinuousMap.evalCLM ℝ t).comp Q)
  let μPos : K' → Measure K := fun t ↦ (μ t).toSignedMeasure.toJordanDecomposition.posPart
  let μNeg : K' → Measure K := fun t ↦ (μ t).toSignedMeasure.toJordanDecomposition.negPart
  let W : K' → K → ℝ :=
    fun t s ↦ ((μPos t).rnDeriv ν s).toReal - ((μNeg t).rnDeriv ν s).toReal
  have hac : ∀ t : K', μPos t ≪ ν ∧ μNeg t ≪ ν := fun t ↦
    radonsigned_abs_le_of_integral_bound ((ContinuousMap.evalCLM ℝ t).comp Q) ν (hC_nonneg t)
      (fun f ↦ by simpa [ContinuousLinearMap.comp_apply] using hC_bound t f)
  have hint : ∀ t : K', Integrable (W t) ν := fun t ↦
    ((integrableOn_univ).mp
      (Measure.integrableOn_toReal_rnDeriv (ν := ν) (measure_ne_top (μPos t) univ))).sub
      ((integrableOn_univ).mp
        (Measure.integrableOn_toReal_rnDeriv (ν := ν) (measure_ne_top (μNeg t) univ)))
  have hrep : ∀ (t : K') (f : C(K, ℝ)), Q f t = ∫ s, f s * W t s ∂ν := by
    intro t f
    have hpos_int : Integrable (fun s ↦ f s * ((μPos t).rnDeriv ν s).toReal) ν := by
      have hf_int : Integrable (f : K → ℝ) (μPos t) :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h := (integrable_toReal_rnDeriv_mul_iff (hac t).1 (f := (f : K → ℝ))).mpr hf_int
      simpa [mul_comm] using h
    have hneg_int : Integrable (fun s ↦ f s * ((μNeg t).rnDeriv ν s).toReal) ν := by
      have hf_int : Integrable (f : K → ℝ) (μNeg t) :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h := (integrable_toReal_rnDeriv_mul_iff (hac t).2 (f := (f : K → ℝ))).mpr hf_int
      simpa [mul_comm] using h
    have hpos_eq : ∫ s, f s ∂(μPos t) = ∫ s, f s * ((μPos t).rnDeriv ν s).toReal ∂ν := by
      rw [← integral_toReal_rnDeriv_mul (hac t).1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ mul_comm _ _)
    have hneg_eq : ∫ s, f s ∂(μNeg t) = ∫ s, f s * ((μNeg t).rnDeriv ν s).toReal ∂ν := by
      rw [← integral_toReal_rnDeriv_mul (hac t).2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ mul_comm _ _)
    have hr := signedRieszMarkovEquiv_apply_integral ((ContinuousMap.evalCLM ℝ t).comp Q) f
    change Q f t = (∫ s, f s ∂(μPos t)) - ∫ s, f s ∂(μNeg t) at hr
    rw [hr, hpos_eq, hneg_eq, ← integral_sub hpos_int hneg_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    simp [W, mul_sub]
  refine ⟨W, hint, hrep, fun f ↦ ?_⟩
  have hfun : (fun t : K' ↦ ∫ s, f s * W t s ∂ν) = fun t ↦ Q f t := by
    ext t
    exact (hrep t f).symm
  rw [hfun]
  exact (Q f).continuous

end LinearOperatorRepresentation

/-! ### Continuous Normalized Bump Kernels and Partitions of Unity -/

section BumpKernels

private noncomputable def bumpWeight {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (x₀ : K) (γ : ℝ) : C(K, ℝ) where
  toFun u := max 0 (γ - dist u x₀)
  continuous_toFun :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))

private lemma bumpWeight_nonneg {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (x₀ : K) (γ : ℝ) (u : K) : 0 ≤ bumpWeight x₀ γ u :=
  le_max_left 0 _

private lemma bumpWeight_eq_zero_of_le_dist {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (x₀ : K) {γ : ℝ} {u : K} (h : γ ≤ dist u x₀) : bumpWeight x₀ γ u = 0 :=
  max_eq_left (sub_nonpos.mpr h)

private lemma le_bumpWeight_of_dist_lt {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (x₀ : K) {γ : ℝ} {u : K} (h : dist u x₀ < γ / 2) :
    γ / 2 ≤ bumpWeight x₀ γ u := by
  dsimp [bumpWeight]
  exact le_max_of_le_right (by linarith)

private lemma integral_bumpWeight_pos {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) [CompactSpace K]
    (hsupp : HasFullLebesgueSupport K) (x₀ : K) {γ : ℝ} (hγ : 0 < γ) :
    0 < ∫ u : K, bumpWeight x₀ γ u ∂(lebesgueSubMeasure K) := by
  have : IsFiniteMeasure (lebesgueSubMeasure K) := isFiniteMeasure_lebesgueSubMeasure hK
  have hvol_pos : 0 < volume (K ∩ Metric.ball x₀.1 (γ / 2)) :=
    (hasFullLebesgueSupport_def K).mp hsupp x₀.1 x₀.2 (γ / 2) (half_pos hγ)
  have hemb : MeasurableEmbedding (Subtype.val : K → EuclideanSpace ℝ (Fin d)) :=
    MeasurableEmbedding.subtype_coe hK.measurableSet
  have himg : Subtype.val '' (Metric.ball x₀ (γ / 2) : Set K) =
      K ∩ Metric.ball x₀.1 (γ / 2) := by
    ext z
    simp only [Set.mem_image, Metric.mem_ball, Subtype.exists, Subtype.dist_eq,
      Set.mem_inter_iff]
    constructor
    · rintro ⟨w, hw, hdist, rfl⟩
      exact ⟨hw, hdist⟩
    · rintro ⟨hzK, hdist⟩
      exact ⟨z, hzK, hdist, rfl⟩
  have hmeas_ball : 0 < lebesgueSubMeasure K (Metric.ball x₀ (γ / 2)) := by
    rw [lebesgueSubMeasure_def, hemb.comap_apply, himg]
    exact hvol_pos
  have hreal_pos : 0 < (lebesgueSubMeasure K).real (Metric.ball x₀ (γ / 2)) :=
    ENNReal.toReal_pos hmeas_ball.ne' (measure_ne_top _ _)
  have hind_le :
      (Metric.ball x₀ (γ / 2)).indicator (fun _ ↦ γ / 2) ≤ (bumpWeight x₀ γ : K → ℝ) := by
    intro u
    by_cases hu : u ∈ Metric.ball x₀ (γ / 2)
    · rw [Set.indicator_of_mem hu]
      exact le_bumpWeight_of_dist_lt x₀ (Metric.mem_ball.mp hu)
    · rw [Set.indicator_of_notMem hu]
      exact bumpWeight_nonneg x₀ γ u
  have hint_ind : Integrable ((Metric.ball x₀ (γ / 2)).indicator (fun _ : K ↦ γ / 2))
      (lebesgueSubMeasure K) :=
    (integrable_const _).indicator measurableSet_ball
  have hint_bump : Integrable (bumpWeight x₀ γ) (lebesgueSubMeasure K) :=
    (bumpWeight x₀ γ).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : (γ / 2) * (lebesgueSubMeasure K).real (Metric.ball x₀ (γ / 2)) ≤
      ∫ u : K, bumpWeight x₀ γ u ∂(lebesgueSubMeasure K) := by
    calc (γ / 2) * (lebesgueSubMeasure K).real (Metric.ball x₀ (γ / 2))
      _ = ∫ u : K, (Metric.ball x₀ (γ / 2)).indicator (fun _ ↦ γ / 2) u
            ∂(lebesgueSubMeasure K) := by
          rw [integral_indicator_const (γ / 2) measurableSet_ball, smul_eq_mul, mul_comm]
      _ ≤ ∫ u : K, bumpWeight x₀ γ u ∂(lebesgueSubMeasure K) :=
          integral_mono hint_ind hint_bump hind_le
  exact lt_of_lt_of_le (mul_pos (half_pos hγ) hreal_pos) hle

private noncomputable def normBump {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (x₀ : K) (γ : ℝ) : C(K, ℝ) :=
  (∫ u : K, bumpWeight x₀ γ u ∂(lebesgueSubMeasure K))⁻¹ • bumpWeight x₀ γ

private lemma normBump_nonneg {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) [CompactSpace K]
    (hsupp : HasFullLebesgueSupport K) (x₀ : K) {γ : ℝ} (hγ : 0 < γ) (u : K) :
    0 ≤ normBump x₀ γ u :=
  mul_nonneg (inv_nonneg.mpr (integral_bumpWeight_pos hK hsupp x₀ hγ).le)
    (bumpWeight_nonneg x₀ γ u)

private lemma integral_normBump {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) [CompactSpace K]
    (hsupp : HasFullLebesgueSupport K) (x₀ : K) {γ : ℝ} (hγ : 0 < γ) :
    ∫ u : K, normBump x₀ γ u ∂(lebesgueSubMeasure K) = 1 := by
  have hpos := integral_bumpWeight_pos hK hsupp x₀ hγ
  change ∫ u : K, (∫ v : K, bumpWeight x₀ γ v ∂(lebesgueSubMeasure K))⁻¹ *
      bumpWeight x₀ γ u ∂(lebesgueSubMeasure K) = 1
  rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

private lemma dist_lt_of_normBump_ne_zero {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (x₀ : K) {γ : ℝ} {u : K}
    (hne : normBump x₀ γ u ≠ 0) : dist u x₀ < γ := by
  by_contra hge
  push Not at hge
  apply hne
  change (∫ v : K, bumpWeight x₀ γ v ∂(lebesgueSubMeasure K))⁻¹ * bumpWeight x₀ γ u = 0
  rw [bumpWeight_eq_zero_of_le_dist x₀ hge, mul_zero]

private lemma sum_bumpWeight_pos {d L : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (c : Fin L → K) {γ : ℝ}
    (hcov : ∀ u : K, ∃ i : Fin L, dist u (c i) < γ) (u : K) :
    0 < ∑ i : Fin L, bumpWeight (c i) γ u := by
  obtain ⟨i, hi⟩ := hcov u
  refine Finset.sum_pos' (fun k _ ↦ bumpWeight_nonneg (c k) γ u) ⟨i, Finset.mem_univ i, ?_⟩
  dsimp [bumpWeight]
  exact lt_max_of_lt_right (sub_pos.mpr hi)

private noncomputable def coverPOU {d L : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (c : Fin L → K) {γ : ℝ}
    (hcov : ∀ u : K, ∃ i : Fin L, dist u (c i) < γ) (i : Fin L) : C(K, ℝ) where
  toFun u := bumpWeight (c i) γ u / ∑ k : Fin L, bumpWeight (c k) γ u
  continuous_toFun :=
    (bumpWeight (c i) γ).continuous.div
      (continuous_finsetSum _ fun k _ ↦ (bumpWeight (c k) γ).continuous)
      fun u ↦ (sum_bumpWeight_pos c hcov u).ne'

private lemma coverPOU_nonneg {d L : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (c : Fin L → K) {γ : ℝ}
    (hcov : ∀ u : K, ∃ i : Fin L, dist u (c i) < γ) (i : Fin L) (u : K) :
    0 ≤ coverPOU c hcov i u :=
  div_nonneg (bumpWeight_nonneg (c i) γ u) (sum_bumpWeight_pos c hcov u).le

private lemma sum_coverPOU {d L : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (c : Fin L → K) {γ : ℝ}
    (hcov : ∀ u : K, ∃ i : Fin L, dist u (c i) < γ) (u : K) :
    ∑ i : Fin L, coverPOU c hcov i u = 1 := by
  simp only [coverPOU, ContinuousMap.coe_mk, ← Finset.sum_div]
  exact div_self (sum_bumpWeight_pos c hcov u).ne'

private lemma dist_lt_of_coverPOU_ne_zero {d L : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (c : Fin L → K) {γ : ℝ}
    (hcov : ∀ u : K, ∃ i : Fin L, dist u (c i) < γ) {i : Fin L} {u : K}
    (hne : coverPOU c hcov i u ≠ 0) : dist u (c i) < γ := by
  by_contra hge
  push Not at hge
  apply hne
  change bumpWeight (c i) γ u / ∑ k : Fin L, bumpWeight (c k) γ u = 0
  rw [bumpWeight_eq_zero_of_le_dist (c i) hge, zero_div]

private lemma abs_integral_normBump_sub_le {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) [CompactSpace K]
    (hsupp : HasFullLebesgueSupport K) (x₀ : K) {γ : ℝ} (hγ : 0 < γ)
    {f : C(K, ℝ)} {η : ℝ}
    (hosc : ∀ u : K, dist u x₀ < γ → |f u - f x₀| ≤ η) :
    |(∫ u : K, f u * normBump x₀ γ u ∂(lebesgueSubMeasure K)) - f x₀| ≤ η := by
  have : IsFiniteMeasure (lebesgueSubMeasure K) := isFiniteMeasure_lebesgueSubMeasure hK
  have hint_fn : Integrable (fun u : K ↦ f u * normBump x₀ γ u)
      (lebesgueSubMeasure K) :=
    (f.continuous.mul (normBump x₀ γ).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_const : Integrable (fun u : K ↦ f x₀ * normBump x₀ γ u)
      (lebesgueSubMeasure K) :=
    (continuous_const.mul (normBump x₀ γ).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfx₀ : f x₀ = ∫ u : K, f x₀ * normBump x₀ γ u ∂(lebesgueSubMeasure K) := by
    rw [integral_const_mul, integral_normBump hK hsupp x₀ hγ, mul_one]
  conv_lhs => rw [hfx₀]
  rw [← integral_sub hint_fn hint_const]
  calc |∫ u : K, (f u * normBump x₀ γ u -
          f x₀ * normBump x₀ γ u) ∂(lebesgueSubMeasure K)|
    _ ≤ ∫ u : K, |f u * normBump x₀ γ u -
          f x₀ * normBump x₀ γ u| ∂(lebesgueSubMeasure K) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ u : K, η * normBump x₀ γ u ∂(lebesgueSubMeasure K) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (((normBump x₀ γ).continuous.const_mul η).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [← sub_mul, abs_mul, abs_of_nonneg (normBump_nonneg hK hsupp x₀ hγ u)]
        by_cases h0 : normBump x₀ γ u = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_right
            (hosc u (dist_lt_of_normBump_ne_zero x₀ h0))
            (normBump_nonneg hK hsupp x₀ hγ u)
    _ = η := by
        rw [integral_const_mul, integral_normBump hK hsupp x₀ hγ, mul_one]

private lemma abs_integral_coverPOU_sub_le {d L : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace K]
    (ρ : Measure K) [IsFiniteMeasure ρ]
    (c : Fin L → K) {γ : ℝ}
    (hcov : ∀ u : K, ∃ i : Fin L, dist u (c i) < γ)
    {f : C(K, ℝ)} {η : ℝ}
    (hosc : ∀ (i : Fin L) (u : K), dist u (c i) < γ → |f u - f (c i)| ≤ η) (i : Fin L) :
    |(∫ u : K, f u * coverPOU c hcov i u ∂ρ) -
        f (c i) * ∫ u : K, coverPOU c hcov i u ∂ρ| ≤
      η * ∫ u : K, coverPOU c hcov i u ∂ρ := by
  have hint_fn : Integrable (fun u : K ↦ f u * coverPOU c hcov i u) ρ :=
    (f.continuous.mul (coverPOU c hcov i).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_const : Integrable (fun u : K ↦ f (c i) * coverPOU c hcov i u) ρ :=
    (continuous_const.mul (coverPOU c hcov i).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul (f (c i)) (fun u : K ↦ coverPOU c hcov i u),
    ← integral_sub hint_fn hint_const]
  calc |∫ u : K, (f u * coverPOU c hcov i u - f (c i) * coverPOU c hcov i u) ∂ρ|
    _ ≤ ∫ u : K, |f u * coverPOU c hcov i u - f (c i) * coverPOU c hcov i u| ∂ρ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ u : K, η * coverPOU c hcov i u ∂ρ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (((coverPOU c hcov i).continuous.const_mul η).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [← sub_mul, abs_mul, abs_of_nonneg (coverPOU_nonneg c hcov i u)]
        by_cases h0 : coverPOU c hcov i u = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_right
            (hosc i u (dist_lt_of_coverPOU_ne_zero c hcov h0))
            (coverPOU_nonneg c hcov i u)
    _ = η * ∫ u : K, coverPOU c hcov i u ∂ρ := integral_const_mul _ _

private lemma exists_finset_ball_cover_self {X : Type*} [MetricSpace X] [CompactSpace X]
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ S : Finset X, ∀ u : X, ∃ s ∈ S, dist u s < γ := by
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_univ (X := X)).totallyBounded γ hγ
  refine ⟨ht_fin.toFinset, fun u ↦ ?_⟩
  obtain ⟨s, hs_mem, hu_ball⟩ := mem_iUnion₂.mp (ht_cov (mem_univ u))
  exact ⟨s, ht_fin.mem_toFinset.mpr hs_mem, mem_ball.mp hu_ball⟩

private lemma exists_continuous_density_approx_clm {d M₂ : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hsupp : HasFullLebesgueSupport K)
    {X : Set C(K, ℝ)} (hX : IsCompact X)
    (T : C(K, ℝ) →L[ℝ] (Fin M₂ → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Fin M₂ → C(K, ℝ), ∀ f ∈ X, ∀ j : Fin M₂,
      |(∫ u : K, f u * w j u ∂(lebesgueSubMeasure K)) - T f j| < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : IsFiniteMeasure (lebesgueSubMeasure K) := isFiniteMeasure_lebesgueSubMeasure hK
  rcases isEmpty_or_nonempty K with hEmpty | _
  · refine ⟨0, fun f _ j ↦ ?_⟩
    have hf0 : f = 0 := Subsingleton.elim f 0
    subst hf0
    simpa using hε
  · let μ : Fin M₂ → RadonSignedMeasure K :=
      fun j ↦ signedRieszMarkovEquiv ((ContinuousLinearMap.proj j).comp T)
    let μPos : Fin M₂ → Measure K := fun j ↦ (μ j).toSignedMeasure.toJordanDecomposition.posPart
    let μNeg : Fin M₂ → Measure K := fun j ↦ (μ j).toSignedMeasure.toJordanDecomposition.negPart
    have hfinPos : ∀ j : Fin M₂, IsFiniteMeasure (μPos j) := fun _ ↦ inferInstance
    have hfinNeg : ∀ j : Fin M₂, IsFiniteMeasure (μNeg j) := fun _ ↦ inferInstance
    let B : ℝ := (∑ j : Fin M₂, ((μPos j).real univ + (μNeg j).real univ)) + 1
    have hB_pos : 0 < B := by
      have : 0 ≤ ∑ j : Fin M₂, ((μPos j).real univ + (μNeg j).real univ) :=
        Finset.sum_nonneg fun _ _ ↦ add_nonneg measureReal_nonneg measureReal_nonneg
      linarith
    set η : ℝ := ε / (4 * B)
    have hη_pos : 0 < η := div_pos hε (by positivity)
    obtain ⟨t₀, ht₀_fin, ht₀_cov⟩ :=
      Metric.totallyBounded_iff.mp hX.totallyBounded (η / 2) (by positivity)
    set F₀ : Finset C(K, ℝ) := ht₀_fin.toFinset
    have huc : ∀ g : C(K, ℝ), ∃ γ > 0, ∀ u v : K, dist u v < γ → |g u - g v| ≤ η / 2 := by
      intro g
      obtain ⟨γ, hγ, hγ_uc⟩ :=
        Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous g.continuous)
          (η / 2) (by positivity)
      exact ⟨γ, hγ, fun u v huv ↦ (Real.dist_eq (g u) (g v) ▸ (hγ_uc huv).le)⟩
    choose γ_fn hγ_pos hγ_osc using huc
    set γ : ℝ := (1 : ℝ) ⊓ (if hne : F₀.Nonempty then F₀.inf' hne γ_fn else 1)
    have hγ : 0 < γ := by
      simp only [γ, lt_inf_iff]
      refine ⟨zero_lt_one, ?_⟩
      split_ifs with hne
      · exact (Finset.lt_inf'_iff hne).mpr fun g _ ↦ hγ_pos g
      · exact zero_lt_one
    have hγ_le : ∀ g ∈ F₀, γ ≤ γ_fn g := by
      intro g hg
      have hne : F₀.Nonempty := ⟨g, hg⟩
      calc γ ≤ if hne' : F₀.Nonempty then F₀.inf' hne' γ_fn else 1 := inf_le_right
        _ = F₀.inf' hne γ_fn := by simp [hne]
        _ ≤ γ_fn g := Finset.inf'_le γ_fn hg
    obtain ⟨S, hS_cov⟩ := exists_finset_ball_cover_self (X := K) hγ
    set L : ℕ := S.card
    let e : Fin L ≃ S := S.equivFin.symm
    let c : Fin L → K := fun i ↦ (e i : K)
    have hcov : ∀ u : K, ∃ i : Fin L, dist u (c i) < γ := by
      intro u
      obtain ⟨s, hs, hus⟩ := hS_cov u
      exact ⟨e.symm ⟨s, hs⟩, by simpa [c] using hus⟩
    let w : Fin M₂ → C(K, ℝ) := fun j ↦
      ∑ i : Fin L,
        ((∫ v : K, coverPOU c hcov i v ∂(μPos j)) -
          ∫ v : K, coverPOU c hcov i v ∂(μNeg j)) •
          normBump (c i) γ
    refine ⟨w, fun f hf j ↦ ?_⟩
    have hosc_f : ∀ (i : Fin L) (u : K), dist u (c i) < γ → |f u - f (c i)| ≤ 3 * η / 2 := by
      intro i u hu
      obtain ⟨g, hg_mem_t₀, hfg_ball⟩ := mem_iUnion₂.mp (ht₀_cov hf)
      have hg_mem : g ∈ F₀ := ht₀_fin.mem_toFinset.mpr hg_mem_t₀
      have hfg : ‖f - g‖ ≤ η / 2 := by
        simpa [dist_eq_norm] using (mem_ball.mp hfg_ball).le
      have hfu : |f u - g u| ≤ η / 2 :=
        (Real.norm_eq_abs _ ▸ (f - g).norm_coe_le_norm u).trans hfg
      have hfc : |g (c i) - f (c i)| ≤ η / 2 := by
        rw [abs_sub_comm]
        exact (Real.norm_eq_abs _ ▸ (f - g).norm_coe_le_norm (c i)).trans hfg
      have hgu : |g u - g (c i)| ≤ η / 2 :=
        hγ_osc g u (c i) (hu.trans_le (hγ_le g hg_mem))
      have heq_f : f u - f (c i) = (f u - g u + (g u - g (c i))) + (g (c i) - f (c i)) := by
        ring
      rw [heq_f]
      linarith [abs_add_le (f u - g u) (g u - g (c i)),
        abs_add_le (f u - g u + (g u - g (c i))) (g (c i) - f (c i))]
    let aPos : Fin L → ℝ := fun i ↦ ∫ v : K, coverPOU c hcov i v ∂(μPos j)
    let aNeg : Fin L → ℝ := fun i ↦ ∫ v : K, coverPOU c hcov i v ∂(μNeg j)
    have haPos_nonneg : ∀ i, 0 ≤ aPos i := fun i ↦
      integral_nonneg fun v ↦ coverPOU_nonneg c hcov i v
    have haNeg_nonneg : ∀ i, 0 ≤ aNeg i := fun i ↦
      integral_nonneg fun v ↦ coverPOU_nonneg c hcov i v
    have hsum_aPos : ∑ i : Fin L, aPos i = (μPos j).real univ := by
      have := hfinPos j
      have hint : ∀ i ∈ Finset.univ, Integrable (coverPOU c hcov i) (μPos j) := fun i _ ↦
        (coverPOU c hcov i).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      change ∑ i : Fin L, ∫ v : K, coverPOU c hcov i v ∂(μPos j) = (μPos j).real univ
      rw [← integral_finsetSum Finset.univ hint]
      have h1 : (fun v : K ↦ ∑ i : Fin L, coverPOU c hcov i v) = fun _ ↦ (1 : ℝ) :=
        funext (sum_coverPOU c hcov)
      simp [h1]
    have hsum_aNeg : ∑ i : Fin L, aNeg i = (μNeg j).real univ := by
      have := hfinNeg j
      have hint : ∀ i ∈ Finset.univ, Integrable (coverPOU c hcov i) (μNeg j) := fun i _ ↦
        (coverPOU c hcov i).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      change ∑ i : Fin L, ∫ v : K, coverPOU c hcov i v ∂(μNeg j) = (μNeg j).real univ
      rw [← integral_finsetSum Finset.univ hint]
      have h1 : (fun v : K ↦ ∑ i : Fin L, coverPOU c hcov i v) = fun _ ↦ (1 : ℝ) :=
        funext (sum_coverPOU c hcov)
      simp [h1]
    have hint_w :
        (∫ u : K, f u * w j u ∂(lebesgueSubMeasure K)) =
          ∑ i : Fin L, (aPos i - aNeg i) *
            ∫ u : K, f u * normBump (c i) γ u ∂(lebesgueSubMeasure K) := by
      have hsum_fn : (fun u : K ↦ f u * w j u) =
          fun u ↦ ∑ i : Fin L, (aPos i - aNeg i) * (f u * normBump (c i) γ u) := by
        ext u
        simp only [w, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Finset.mul_sum, aPos, aNeg]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hint_term : ∀ i ∈ Finset.univ,
          Integrable (fun u : K ↦ (aPos i - aNeg i) * (f u * normBump (c i) γ u))
            (lebesgueSubMeasure K) := fun i _ ↦
        (continuous_const.mul (f.continuous.mul (normBump (c i) γ).continuous)
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [hsum_fn, integral_finsetSum Finset.univ hint_term]
      refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
    have hsplitPos :
        (∫ v : K, f v ∂(μPos j)) =
          ∑ i : Fin L, ∫ v : K, f v * coverPOU c hcov i v ∂(μPos j) := by
      have := hfinPos j
      have hint_term : ∀ i ∈ Finset.univ,
          Integrable (fun v : K ↦ f v * coverPOU c hcov i v) (μPos j) := fun i _ ↦
        (f.continuous.mul (coverPOU c hcov i).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← integral_finsetSum Finset.univ hint_term]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [← Finset.mul_sum, sum_coverPOU c hcov v, mul_one]
    have hsplitNeg :
        (∫ v : K, f v ∂(μNeg j)) =
          ∑ i : Fin L, ∫ v : K, f v * coverPOU c hcov i v ∂(μNeg j) := by
      have := hfinNeg j
      have hint_term : ∀ i ∈ Finset.univ,
          Integrable (fun v : K ↦ f v * coverPOU c hcov i v) (μNeg j) := fun i _ ↦
        (f.continuous.mul (coverPOU c hcov i).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← integral_finsetSum Finset.univ hint_term]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [← Finset.mul_sum, sum_coverPOU c hcov v, mul_one]
    have hTf : T f j = (∫ v : K, f v ∂(μPos j)) - ∫ v : K, f v ∂(μNeg j) := by
      have hr := signedRieszMarkovEquiv_apply_integral ((ContinuousLinearMap.proj j).comp T) f
      simpa [μ, μPos, μNeg] using hr
    let bTerm : Fin L → ℝ := fun i ↦
      ∫ u : K, f u * normBump (c i) γ u ∂(lebesgueSubMeasure K)
    let pTerm : Fin L → ℝ := fun i ↦
      ∫ v : K, f v * coverPOU c hcov i v ∂(μPos j)
    let nTerm : Fin L → ℝ := fun i ↦
      ∫ v : K, f v * coverPOU c hcov i v ∂(μNeg j)
    have hdiff_eq :
        (∫ u : K, f u * w j u ∂(lebesgueSubMeasure K)) - T f j =
          ∑ i : Fin L, ((aPos i * (bTerm i - f (c i)) - (pTerm i - f (c i) * aPos i)) -
            (aNeg i * (bTerm i - f (c i)) - (nTerm i - f (c i) * aNeg i))) := by
      rw [hint_w, hTf, hsplitPos, hsplitNeg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (aPos i - aNeg i) * bTerm i - (pTerm i - nTerm i) = _
      ring
    have hterm_le : ∀ i : Fin L,
        |(aPos i * (bTerm i - f (c i)) - (pTerm i - f (c i) * aPos i)) -
          (aNeg i * (bTerm i - f (c i)) - (nTerm i - f (c i) * aNeg i))| ≤
          3 * η * (aPos i + aNeg i) := by
      intro i
      have hb : |bTerm i - f (c i)| ≤ 3 * η / 2 :=
        abs_integral_normBump_sub_le hK hsupp (c i) hγ (hosc_f i)
      have hp : |pTerm i - f (c i) * aPos i| ≤ (3 * η / 2) * aPos i := by
        have := hfinPos j
        exact abs_integral_coverPOU_sub_le (μPos j) c hcov hosc_f i
      have hn : |nTerm i - f (c i) * aNeg i| ≤ (3 * η / 2) * aNeg i := by
        have := hfinNeg j
        exact abs_integral_coverPOU_sub_le (μNeg j) c hcov hosc_f i
      have hpos_part : |aPos i * (bTerm i - f (c i)) - (pTerm i - f (c i) * aPos i)| ≤
          3 * η * aPos i := by
        calc |aPos i * (bTerm i - f (c i)) - (pTerm i - f (c i) * aPos i)|
          _ ≤ |aPos i * (bTerm i - f (c i))| + |pTerm i - f (c i) * aPos i| := abs_sub _ _
          _ = aPos i * |bTerm i - f (c i)| + |pTerm i - f (c i) * aPos i| := by
              rw [abs_mul, abs_of_nonneg (haPos_nonneg i)]
          _ ≤ aPos i * (3 * η / 2) + (3 * η / 2) * aPos i :=
              add_le_add (mul_le_mul_of_nonneg_left hb (haPos_nonneg i)) hp
          _ = 3 * η * aPos i := by ring
      have hneg_part : |aNeg i * (bTerm i - f (c i)) - (nTerm i - f (c i) * aNeg i)| ≤
          3 * η * aNeg i := by
        calc |aNeg i * (bTerm i - f (c i)) - (nTerm i - f (c i) * aNeg i)|
          _ ≤ |aNeg i * (bTerm i - f (c i))| + |nTerm i - f (c i) * aNeg i| := abs_sub _ _
          _ = aNeg i * |bTerm i - f (c i)| + |nTerm i - f (c i) * aNeg i| := by
              rw [abs_mul, abs_of_nonneg (haNeg_nonneg i)]
          _ ≤ aNeg i * (3 * η / 2) + (3 * η / 2) * aNeg i :=
              add_le_add (mul_le_mul_of_nonneg_left hb (haNeg_nonneg i)) hn
          _ = 3 * η * aNeg i := by ring
      calc |(aPos i * (bTerm i - f (c i)) - (pTerm i - f (c i) * aPos i)) -
              (aNeg i * (bTerm i - f (c i)) - (nTerm i - f (c i) * aNeg i))|
        _ ≤ |aPos i * (bTerm i - f (c i)) - (pTerm i - f (c i) * aPos i)| +
            |aNeg i * (bTerm i - f (c i)) - (nTerm i - f (c i) * aNeg i)| := abs_sub _ _
        _ ≤ 3 * η * aPos i + 3 * η * aNeg i := add_le_add hpos_part hneg_part
        _ = 3 * η * (aPos i + aNeg i) := by ring
    calc |(∫ u : K, f u * w j u ∂(lebesgueSubMeasure K)) - T f j|
      _ = |∑ i : Fin L, ((aPos i * (bTerm i - f (c i)) - (pTerm i - f (c i) * aPos i)) -
            (aNeg i * (bTerm i - f (c i)) - (nTerm i - f (c i) * aNeg i)))| := by rw [hdiff_eq]
      _ ≤ ∑ i : Fin L,
            |(aPos i * (bTerm i - f (c i)) - (pTerm i - f (c i) * aPos i)) -
              (aNeg i * (bTerm i - f (c i)) - (nTerm i - f (c i) * aNeg i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin L, 3 * η * (aPos i + aNeg i) := Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = 3 * η * ((μPos j).real univ + (μNeg j).real univ) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_aPos, hsum_aNeg]
      _ ≤ 3 * η * B := by
          have hj_le : (μPos j).real univ + (μNeg j).real univ ≤ B := by
            have hsum_le : (μPos j).real univ + (μNeg j).real univ ≤
                ∑ k : Fin M₂, ((μPos k).real univ + (μNeg k).real univ) :=
              Finset.single_le_sum (f := fun k ↦ (μPos k).real univ + (μNeg k).real univ)
                (fun k _ ↦ add_nonneg measureReal_nonneg measureReal_nonneg) (Finset.mem_univ j)
            linarith
          exact mul_le_mul_of_nonneg_left hj_le (by positivity)
      _ = 3 * (ε / (4 * B)) * B := rfl
      _ = (3 / 4) * ε := by field_simp [hB_pos.ne']
      _ < ε := by linarith

end BumpKernels

/-! ### Lemma 11: Layer Approximation (`lem:layer_approximation`) -/

section LayerApproximation

private noncomputable def affineLinearCLM {M₁ M₂ : ℕ} (Q : NeuralNetwork.AffineLayer M₁ M₂) :
    (Fin M₁ → ℝ) →L[ℝ] (Fin M₂ → ℝ) :=
  Q.weight.mulVecLin.toContinuousLinearMap

@[simp]
private lemma affineLinearCLM_apply {M₁ M₂ : ℕ} (Q : NeuralNetwork.AffineLayer M₁ M₂)
    (y : Fin M₁ → ℝ) :
    affineLinearCLM Q y = Q.weight.mulVec y := rfl

/-- **Lemma 11, Step 1 (Functional layer approximation for arbitrary linear encoders)**: Given a
compact domain `K` with full Lebesgue support, a compact subset `X ⊆ C(K, ℝ)`, any continuous
linear encoder `enc : C(K, ℝ) →L[ℝ] (Fin M₁ → ℝ)`, an affine map `Q : AffineLayer M₁ M₂`, and
`ε > 0`, there exists a `FunctionalLayer K M₂` whose evaluation `ε`-approximately commutes with
`Q.eval ∘ enc` on `X`. -/
theorem exists_functionalLayer_approx_clm {d M₁ M₂ : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hsupp : HasFullLebesgueSupport K)
    {X : Set C(K, ℝ)} (hX : IsCompact X)
    (enc : C(K, ℝ) →L[ℝ] (Fin M₁ → ℝ)) (Q : NeuralNetwork.AffineLayer M₁ M₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Lf : FunctionalLayer K M₂,
      ApproxCommutesOn X ε Lf.eval (fun f ↦ Q.eval (enc f)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : IsFiniteMeasure (lebesgueSubMeasure K) := isFiniteMeasure_lebesgueSubMeasure hK
  obtain ⟨w, hw⟩ := exists_continuous_density_approx_clm hK hsupp hX
    ((affineLinearCLM Q).comp enc) (half_pos hε)
  let Lf : FunctionalLayer K M₂ :=
    { weight := fun j u ↦ w j u
      integrable_weight := fun j ↦
        (w j).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      bias := Q.bias }
  refine ⟨Lf, (approxCommutesOn_def _ _ _ _).mpr ?_⟩
  rcases X.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, hε, fun _ hx ↦ False.elim hx⟩
  · by_cases hM₂ : M₂ = 0
    · refine ⟨0, hε, fun f _ ↦ ?_⟩
      subst hM₂
      have h0 : Lf.eval f = Q.eval (enc f) := Subsingleton.elim _ _
      simp [h0]
    · have : NeZero M₂ := ⟨hM₂⟩
      refine ⟨ε / 2, half_lt_self hε, fun f hf ↦ ?_⟩
      rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      have hdiff : Lf.eval f j - Q.eval (enc f) j =
          (∫ u : K, f u * w j u ∂(lebesgueSubMeasure K)) - ((affineLinearCLM Q).comp enc) f j := by
        simp only [Lf, FunctionalLayer.eval_def, NeuralNetwork.AffineLayer.eval_apply,
          ContinuousLinearMap.comp_apply, affineLinearCLM_apply]
        ring
      rw [Real.norm_eq_abs, Pi.sub_apply, hdiff]
      exact (hw f hf j).le

/-- **Lemma 11, Step 2 (Operator layer approximation for arbitrary linear encoders/decoders)**:
Given compact domains `K, K''` with `HasFullLebesgueSupport K`, compact `X ⊆ C(K, ℝ)`, any
continuous linear maps `enc : C(K, ℝ) →L[ℝ] (Fin M₁ → ℝ)` and
`dec : (Fin M₂ → ℝ) →L[ℝ] C(K'', ℝ)`, an affine map `Q : AffineLayer M₁ M₂`, and `ε > 0`, there
exists an `OperatorLayer K K''` with jointly continuous kernel and continuous bias whose
evaluation `ε`-approximately commutes with `dec ∘ Q.eval ∘ enc` on `X`. -/
theorem exists_operatorLayer_approx_clm {d d'' M₁ M₂ : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hsupp : HasFullLebesgueSupport K)
    {K'' : Set (EuclideanSpace ℝ (Fin d''))} (hK'' : IsCompact K'') [CompactSpace K'']
    {X : Set C(K, ℝ)} (hX : IsCompact X)
    (enc : C(K, ℝ) →L[ℝ] (Fin M₁ → ℝ))
    (dec : (Fin M₂ → ℝ) →L[ℝ] C(K'', ℝ))
    (Q : NeuralNetwork.AffineLayer M₁ M₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ Lo : OperatorLayer K K'',
      ApproxCommutesOn X ε (Lo.eval hK hK'') (fun f ↦ dec (Q.eval (enc f))) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : IsFiniteMeasure (lebesgueSubMeasure K) := isFiniteMeasure_lebesgueSubMeasure hK
  let e : Fin M₂ → C(K'', ℝ) := fun j ↦ dec (Pi.single j 1)
  let Cdec : ℝ := (∑ j : Fin M₂, ‖e j‖) + 1
  have hCdec_pos : 0 < Cdec := by
    have : 0 ≤ ∑ j : Fin M₂, ‖e j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  obtain ⟨w, hw⟩ := exists_continuous_density_approx_clm hK hsupp hX
    ((affineLinearCLM Q).comp enc) (div_pos hε (by positivity : 0 < 2 * Cdec))
  let Lo : OperatorLayer K K'' :=
    { kernel := fun p ↦ ∑ j : Fin M₂, w j p.1 * e j p.2
      continuous_kernel :=
        continuous_finsetSum _ fun j _ ↦
          ((w j).continuous.comp continuous_fst).mul ((e j).continuous.comp continuous_snd)
      bias := dec Q.bias }
  refine ⟨Lo, (approxCommutesOn_def _ _ _ _).mpr ⟨ε / 2, half_lt_self hε, fun f hf ↦ ?_⟩⟩
  rw [dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]
  intro v
  rw [ContinuousMap.coe_sub, Pi.sub_apply, Real.norm_eq_abs, OperatorLayer.eval_apply,
    OperatorLayer.evalAt_def]
  have hkern_eq :
      (∫ u : K, f u * Lo.kernel (u, v) ∂(lebesgueSubMeasure K)) =
        ∑ j : Fin M₂, (∫ u : K, f u * w j u ∂(lebesgueSubMeasure K)) * e j v := by
    have hfun : (fun u : K ↦ f u * Lo.kernel (u, v)) =
        fun u ↦ ∑ j : Fin M₂, (f u * w j u) * e j v := by
      ext u
      simp only [Lo, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hint : ∀ j ∈ Finset.univ,
        Integrable (fun u : K ↦ (f u * w j u) * e j v) (lebesgueSubMeasure K) := fun j _ ↦
      ((f.continuous.mul (w j).continuous).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hfun, integral_finsetSum Finset.univ hint]
    refine Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
  have hdec_eq : dec (Q.eval (enc f)) v =
      (∑ j : Fin M₂, ((affineLinearCLM Q).comp enc) f j * e j v) + dec Q.bias v := by
    have hvec : Q.eval (enc f) =
        (∑ j : Fin M₂, ((affineLinearCLM Q).comp enc) f j • Pi.single j (1 : ℝ)) + Q.bias := by
      rw [NeuralNetwork.AffineLayer.eval_def, ContinuousLinearMap.comp_apply, affineLinearCLM_apply]
      congr 1
      simpa using pi_eq_sum_univ' (Q.weight.mulVec (enc f))
    rw [hvec, map_add, map_sum, ContinuousMap.add_apply, ContinuousMap.coe_sum, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
  have hdiff :
      ((∫ u : K, f u * Lo.kernel (u, v) ∂(lebesgueSubMeasure K)) + Lo.bias v) -
          dec (Q.eval (enc f)) v =
        ∑ j : Fin M₂,
          ((∫ u : K, f u * w j u ∂(lebesgueSubMeasure K)) -
            ((affineLinearCLM Q).comp enc) f j) * e j v := by
    rw [hkern_eq, hdec_eq]
    change (∑ j : Fin M₂, (∫ u : K, f u * w j u ∂(lebesgueSubMeasure K)) * e j v) +
        dec Q.bias v -
      ((∑ j : Fin M₂, ((affineLinearCLM Q).comp enc) f j * e j v) + dec Q.bias v) = _
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff]
  calc |∑ j : Fin M₂,
          ((∫ u : K, f u * w j u ∂(lebesgueSubMeasure K)) -
            ((affineLinearCLM Q).comp enc) f j) * e j v|
    _ ≤ ∑ j : Fin M₂,
          |((∫ u : K, f u * w j u ∂(lebesgueSubMeasure K)) -
            ((affineLinearCLM Q).comp enc) f j) * e j v| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin M₂, (ε / (2 * Cdec)) * ‖e j‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (hw f hf j).le
          (Real.norm_eq_abs _ ▸ (e j).norm_coe_le_norm v) (abs_nonneg _) (by positivity)
    _ = (ε / (2 * Cdec)) * ∑ j : Fin M₂, ‖e j‖ := by rw [← Finset.mul_sum]
    _ ≤ (ε / (2 * Cdec)) * Cdec := by
        exact mul_le_mul_of_nonneg_left (by linarith [show (0 : ℝ) ≤ 1 by norm_num]) (by positivity)
    _ = ε / 2 := by field_simp [hCdec_pos.ne']

/-- **Lemma 11, Step 3 (Exact basis layer factorization)**: For any continuous linear decoder
`dec : (Fin M₂ → ℝ) →L[ℝ] C(K'', ℝ)` and affine map `Q : AffineLayer M₁ M₂`, there is an explicit
`BasisLayer K'' M₁` realizing `dec ∘ Q.eval` identically (`\natural_0`) on `Fin M₁ → ℝ`. -/
noncomputable def basisLayer_of_affine {d'' M₁ M₂ : ℕ}
    {K'' : Set (EuclideanSpace ℝ (Fin d''))}
    (dec : (Fin M₂ → ℝ) →L[ℝ] C(K'', ℝ))
    (Q : NeuralNetwork.AffineLayer M₁ M₂) : BasisLayer K'' M₁ where
  weight := fun i ↦ dec (Q.weight.mulVec (Pi.single i 1))
  bias := dec Q.bias

theorem basisLayer_of_affine_exact {d'' M₁ M₂ : ℕ}
    {K'' : Set (EuclideanSpace ℝ (Fin d''))}
    (dec : (Fin M₂ → ℝ) →L[ℝ] C(K'', ℝ))
    (Q : NeuralNetwork.AffineLayer M₁ M₂) :
    ExactlyCommutesOn univ (basisLayer_of_affine dec Q).eval (fun y ↦ dec (Q.eval y)) := by
  refine (exactlyCommutesOn_def _ _ _).mpr fun y _ ↦ ?_
  ext v
  rw [BasisLayer.eval_apply]
  have hy_sum : y = ∑ i : Fin M₁, y i • Pi.single i (1 : ℝ) := by
    simpa using pi_eq_sum_univ' y
  have hmv : Q.weight.mulVec y =
      ∑ i : Fin M₁, y i • Q.weight.mulVec (Pi.single i (1 : ℝ)) := by
    conv_lhs => rw [hy_sum]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul]
  have hQ_eval : dec (Q.eval y) =
      (∑ i : Fin M₁, y i • dec (Q.weight.mulVec (Pi.single i (1 : ℝ)))) + dec Q.bias := by
    rw [NeuralNetwork.AffineLayer.eval_def, hmv, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ map_smul dec (y i) _
  rw [hQ_eval, ContinuousMap.add_apply, ContinuousMap.coe_sum, Finset.sum_apply]
  simp only [ContinuousMap.smul_apply, smul_eq_mul, basisLayer_of_affine]

/-- **Lemma 11** (`Layer Approximation`, `\label{lem:layer_approximation}`): Let `K ⊆ ℝ^d` and
`K'' ⊆ ℝ^{d''}` be compact domains (`K` having full Lebesgue support), let `X ⊆ C(K, ℝ)` and
`Y ⊆ C(K'', ℝ)` be compact with sample factorizations `sfX : SampleFactorization X M₁ ε₁` and
`sfY : SampleFactorization Y M₂ ε₂`, and let `Q : AffineLayer M₁ M₂` be an affine map. Then for
every `ε > 0`, there exist a `FunctionalLayer K M₂`, an `OperatorLayer K K''`, and a
`BasisLayer K'' M₁` such that the three triangles of diagram `(19)` commute within `ε` (with the
basis layer triangle commuting exactly, `\natural_0`). -/
theorem layer_approximation {d d'' M₁ M₂ : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) [CompactSpace K]
    (hsupp : HasFullLebesgueSupport K)
    {K'' : Set (EuclideanSpace ℝ (Fin d''))} (hK'' : IsCompact K'') [CompactSpace K'']
    {X : Set C(K, ℝ)} (hX : IsCompact X)
    {Y : Set C(K'', ℝ)} {ε₁ ε₂ : ℝ}
    (sfX : SampleFactorization X M₁ ε₁) (sfY : SampleFactorization Y M₂ ε₂)
    (Q : NeuralNetwork.AffineLayer M₁ M₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Lf : FunctionalLayer K M₂) (Lo : OperatorLayer K K'') (Lb : BasisLayer K'' M₁),
      ApproxCommutesOn X ε Lf.eval (fun f ↦ Q.eval (sfX.encode f)) ∧
      ApproxCommutesOn X ε (Lo.eval hK hK'') (fun f ↦ sfY.decode (Q.eval (sfX.encode f))) ∧
      ExactlyCommutesOn univ Lb.eval (fun y ↦ sfY.decode (Q.eval y)) := by
  obtain ⟨Lf, hLf⟩ := exists_functionalLayer_approx_clm hK hsupp hX sfX.encode Q hε
  obtain ⟨Lo, hLo⟩ := exists_operatorLayer_approx_clm hK hsupp hK'' hX sfX.encode sfY.decode Q hε
  exact ⟨Lf, Lo, basisLayer_of_affine sfY.decode Q, hLf, hLo,
    basisLayer_of_affine_exact sfY.decode Q⟩

end LayerApproximation

end Papers.arxiv_1910_01545
