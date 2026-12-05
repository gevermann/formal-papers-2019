module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Billiard, Maxime Derex,
   Ludovic Maisonneuve, and Thomas Rey, "Convergence of knowledge in a cultural evolution
   model with population structure, random social learning and credibility biases",
   arXiv:1911.05482 (v1), https://arxiv.org/abs/1911.05482. Original paper copyright (c) 2019
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_05482.Model
public import Papers.arxiv_1911_05482.SampleError

import Mathlib.Analysis.Convex.Combination

/-!
# Social Learning Regression and Target Function Identification (`τ = 0`)

This file formalizes the continuous lifting `oneStepIdealCont` of `oneStepIdeal` on `C(ℰ, V)`,
its preservation of convex hypothesis classes, the uniform `M`-bound on compact families, and the
identification of both the regression function and the target function under `socialLearningMeasure`
with `(𝒯(k))_i`.

## Main declarations

* `Papers.arxiv_1911_05482.oneStepIdealCont`,
  `Papers.arxiv_1911_05482.oneStepIdealCont_mem_of_convex`: continuous lifting of
  `oneStepIdeal` on `C(ℰ, V)` and convexity preservation.
* `Papers.arxiv_1911_05482.leastSquareError_socialLearningMeasure`,
  `Papers.arxiv_1911_05482.regressionFunction_socialLearningMeasure_ae_eq`,
  `Papers.arxiv_1911_05482.isTargetFunction_oneStepIdealCont`: exact `L^2(ρ_E)` decomposition
  and identification of the social learning regression and target functions with `(𝒯(k))_i`.
* `Papers.arxiv_1911_05482.exists_pos_norm_sub_le_of_isCompact`,
  `Papers.arxiv_1911_05482.ae_norm_sub_le_socialLearningMeasure`: uniform pairwise norm bound
  on compact `ℱ ⊆ C(ℰ, V)` and resulting almost-everywhere bound under `socialLearningMeasure`.

## Source correspondence

Corresponds to the social-learning target calculation at the end of Section 3.4 ("Learning theory")
of `arXiv:1911.05482v1`.

## Formalization notes

In the display evaluating the social-learning regression function `f_{ρ^{i,t}}(e)` (end of
Section 3.4), a trailing `dc` appears after `∑_{j=1}^N Λ^t_{ij} k_j(e)`. This typographical
remnant is omitted in `Papers.arxiv_1911_05482.oneStepIdealCont`.
-/

@[expose] public section

open scoped ENNReal NNReal BigOperators InnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace Papers.arxiv_1911_05482

section CompactSetting

variable {ℰ V : Type*} [MetricSpace ℰ] [CompactSpace ℰ] [MeasurableSpace ℰ]
  [OpensMeasurableSpace ℰ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma memLp_continuousMap_fst (ρ : Measure (ℰ × V)) [IsFiniteMeasure ρ] (f : C(ℰ, V)) :
    MemLp (fun z : ℰ × V ↦ f z.1) 2 ρ :=
  MemLp.of_bound (f.continuous.measurable.comp measurable_fst).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun z ↦ f.norm_coe_le_norm z.1)

private lemma integrable_norm_sub_sq_continuousMap {ρ : Measure (ℰ × V)} [IsFiniteMeasure ρ]
    (hc : MemLp Prod.snd 2 ρ) (f : C(ℰ, V)) :
    Integrable (fun z : ℰ × V ↦ ‖(f : ℰ → V) z.1 - z.2‖ ^ 2) ρ :=
  ((memLp_continuousMap_fst ρ f).sub hc).norm.integrable_sq


end CompactSetting

/-! ### Social learning target function (`τ = 0`) -/

section OneStepIdealContBasic

variable {ℰ V : Type*} [TopologicalSpace ℰ] [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Continuous-map lifting `(𝒯(k))_i = ∑ j, Λ_{ij} • k_j` of `oneStepIdeal` on `C(ℰ, V)`. -/
def oneStepIdealCont {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℝ) (k : Fin N → C(ℰ, V))
    (i : Fin N) : C(ℰ, V) :=
  ∑ j : Fin N, Λ i j • k j

lemma oneStepIdealCont_def {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℝ) (k : Fin N → C(ℰ, V))
    (i : Fin N) :
    oneStepIdealCont Λ k i = ∑ j : Fin N, Λ i j • k j :=
  rfl

@[simp, grind =]
lemma oneStepIdealCont_apply {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℝ) (k : Fin N → C(ℰ, V))
    (i : Fin N) (e : ℰ) :
    oneStepIdealCont Λ k i e = ∑ j : Fin N, Λ i j • k j e := by
  simp [oneStepIdealCont_def]

@[simp, grind =]
lemma coe_oneStepIdealCont {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℝ) (k : Fin N → C(ℰ, V))
    (i : Fin N) :
    (oneStepIdealCont Λ k i : ℰ → V) = oneStepIdeal Λ (fun j ↦ (k j : ℰ → V)) i := by
  ext e
  simp [oneStepIdealCont_apply, oneStepIdeal_apply]

/-- If `Λ` is row-stochastic and `ℱ ⊆ C(ℰ, V)` is convex, then `oneStepIdealCont Λ k i ∈ ℱ`
whenever every `k j ∈ ℱ`. -/
theorem oneStepIdealCont_mem_of_convex {N : ℕ} {Λ : Matrix (Fin N) (Fin N) ℝ}
    (hΛ : Λ ∈ Matrix.rowStochastic ℝ (Fin N)) {ℱ : Set C(ℰ, V)} (hℱ : Convex ℝ ℱ)
    {k : Fin N → C(ℰ, V)} (hk : ∀ j, k j ∈ ℱ) (i : Fin N) :
    oneStepIdealCont Λ k i ∈ ℱ :=
  hℱ.sum_mem (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hΛ)
    (Matrix.sum_row_of_mem_rowStochastic hΛ i) (fun j _ ↦ hk j)

end OneStepIdealContBasic

section SocialLearningTarget

variable {ℰ V : Type*} [MetricSpace ℰ] [CompactSpace ℰ] [MeasurableSpace ℰ]
  [OpensMeasurableSpace ℰ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- General `L^2(ρ_E)` least-square error decomposition for `socialLearningMeasure` and any
measurable square-integrable `f : ℰ → V`. -/
private lemma leastSquareError_socialLearningMeasure_of_memLp {N : ℕ}
    {Λ : Matrix (Fin N) (Fin N) ℝ} (hΛ : Λ ∈ Matrix.rowStochastic ℝ (Fin N))
    (ρ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] (k : Fin N → C(ℰ, V)) (i : Fin N)
    {f : ℰ → V} (hf_meas : Measurable f) (hf_lp : MemLp f 2 ρ_E) :
    leastSquareError (socialLearningMeasure Λ ρ_E (fun j ↦ (k j : ℰ → V)) i) f =
      (∫ e, ‖f e - oneStepIdealCont Λ k i e‖ ^ 2 ∂ρ_E) +
        leastSquareError (socialLearningMeasure Λ ρ_E (fun j ↦ (k j : ℰ → V)) i)
          (oneStepIdealCont Λ k i) := by
  have hk_meas : ∀ j : Fin N, Measurable (k j : ℰ → V) := fun j ↦ (k j).continuous.measurable
  have hkj_lp : ∀ j : Fin N, MemLp (k j : ℰ → V) 2 ρ_E := fun j ↦
    MemLp.of_bound (k j).continuous.aestronglyMeasurable ‖k j‖
      (ae_of_all _ fun e ↦ (k j).norm_coe_le_norm e)
  set K_i : C(ℰ, V) := oneStepIdealCont Λ k i
  have hKi_lp : MemLp (K_i : ℰ → V) 2 ρ_E :=
    MemLp.of_bound K_i.continuous.aestronglyMeasurable ‖K_i‖
      (ae_of_all _ fun e ↦ K_i.norm_coe_le_norm e)
  have h_int_map : ∀ {g : ℰ → V}, Measurable g → MemLp g 2 ρ_E → ∀ j : Fin N,
      Integrable (fun z : ℰ × V ↦ ‖g z.1 - z.2‖ ^ 2)
        (ρ_E.map fun e ↦ (e, (k j : ℰ → V) e)) := by
    intro g hg_m hg_lp j
    have hmeas_pair : Measurable (fun e : ℰ ↦ (e, (k j : ℰ → V) e)) :=
      measurable_id.prodMk (hk_meas j)
    have hmeas_phi : Measurable (fun z : ℰ × V ↦ ‖g z.1 - z.2‖ ^ 2) :=
      (((hg_m.comp measurable_fst).sub measurable_snd).norm).pow_const 2
    exact (integrable_map_measure hmeas_phi.aestronglyMeasurable hmeas_pair.aemeasurable).mpr
      (hg_lp.sub (hkj_lp j)).norm.integrable_sq
  have hint_f : ∀ j : Fin N, Integrable (fun e : ℰ ↦ Λ i j * ‖f e - k j e‖ ^ 2) ρ_E := fun j ↦
    ((hf_lp.sub (hkj_lp j)).norm.integrable_sq).const_mul (Λ i j)
  have hint_K : ∀ j : Fin N, Integrable (fun e : ℰ ↦ Λ i j * ‖K_i e - k j e‖ ^ 2) ρ_E := fun j ↦
    ((hKi_lp.sub (hkj_lp j)).norm.integrable_sq).const_mul (Λ i j)
  have hint_diff : Integrable (fun e : ℰ ↦ ‖f e - K_i e‖ ^ 2) ρ_E :=
    (hf_lp.sub hKi_lp).norm.integrable_sq
  have hint_sumK : Integrable (fun e : ℰ ↦ ∑ j : Fin N, Λ i j * ‖K_i e - k j e‖ ^ 2) ρ_E :=
    integrable_finsetSum _ fun j _ ↦ hint_K j
  rw [leastSquareError_def,
    integral_socialLearningMeasure (fun j ↦ Matrix.nonneg_of_mem_rowStochastic hΛ) ρ_E hk_meas
      (h_int_map hf_meas hf_lp),
    leastSquareError_def,
    integral_socialLearningMeasure (fun j ↦ Matrix.nonneg_of_mem_rowStochastic hΛ) ρ_E hk_meas
      (h_int_map K_i.continuous.measurable hKi_lp)]
  simp only [smul_eq_mul]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ ↦ hint_f j,
    ← integral_finsetSum _ fun j _ ↦ hint_K j,
    ← integral_add hint_diff hint_sumK]
  refine integral_congr_ae (ae_of_all _ fun e ↦ ?_)
  have hpt : ∀ j : Fin N,
      Λ i j * ‖f e - k j e‖ ^ 2 =
        (Λ i j * ‖f e - K_i e‖ ^ 2 +
          2 * ⟪f e - K_i e, Λ i j • K_i e - Λ i j • k j e⟫_ℝ) +
          Λ i j * ‖K_i e - k j e‖ ^ 2 := by
    intro j
    have hsplit : f e - k j e = (f e - K_i e) + (K_i e - k j e) := by abel
    rw [hsplit, norm_add_sq_real, ← smul_sub, real_inner_smul_right]
    ring
  simp_rw [hpt, Finset.sum_add_distrib]
  have hsum1 : ∑ j : Fin N, Λ i j * ‖f e - K_i e‖ ^ 2 = ‖f e - K_i e‖ ^ 2 := by
    rw [← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hΛ i, one_mul]
  have hsum2 : ∑ j : Fin N, 2 * ⟪f e - K_i e, Λ i j • K_i e - Λ i j • k j e⟫_ℝ = 0 := by
    rw [← Finset.mul_sum, ← inner_sum, Finset.sum_sub_distrib, ← Finset.sum_smul,
      Matrix.sum_row_of_mem_rowStochastic hΛ i, one_smul]
    simp [K_i, oneStepIdealCont_apply]
  rw [hsum1, hsum2, add_zero]

/-- Exact least-square error decomposition for `socialLearningMeasure`: for any `f : C(ℰ, V)`,
`ε(f) = ∫ ‖f(e) - (𝒯(k))_i(e)‖^2 dρ_E(e) + ε((𝒯(k))_i)`. -/
theorem leastSquareError_socialLearningMeasure {N : ℕ} {Λ : Matrix (Fin N) (Fin N) ℝ}
    (hΛ : Λ ∈ Matrix.rowStochastic ℝ (Fin N)) (ρ_E : Measure ℰ) [IsProbabilityMeasure ρ_E]
    (k : Fin N → C(ℰ, V)) (i : Fin N) (f : C(ℰ, V)) :
    leastSquareError (socialLearningMeasure Λ ρ_E (fun j ↦ (k j : ℰ → V)) i) f =
      (∫ e, ‖(f : ℰ → V) e - oneStepIdealCont Λ k i e‖ ^ 2 ∂ρ_E) +
        leastSquareError (socialLearningMeasure Λ ρ_E (fun j ↦ (k j : ℰ → V)) i)
          (oneStepIdealCont Λ k i) :=
  leastSquareError_socialLearningMeasure_of_memLp hΛ ρ_E k i f.continuous.measurable
    (MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun e ↦ f.norm_coe_le_norm e))

omit [MeasurableSpace ℰ] [OpensMeasurableSpace ℰ] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- For any compact family `ℱ ⊆ C(ℰ, V)`, there exists a strictly positive constant `M > 0`
uniformly bounding `‖f - g‖` for all `f, g ∈ ℱ`. -/
theorem exists_pos_norm_sub_le_of_isCompact {ℱ : Set C(ℰ, V)} (hℱ_comp : IsCompact ℱ) :
    ∃ M > 0, ∀ f ∈ ℱ, ∀ g ∈ ℱ, ‖f - g‖ ≤ M := by
  obtain ⟨R, hR_pos, hR⟩ := hℱ_comp.isBounded.exists_pos_norm_le
  refine ⟨2 * R, by positivity, fun f hf g hg ↦ ?_⟩
  calc
    ‖f - g‖ ≤ ‖f‖ + ‖g‖ := norm_sub_le f g
    _ ≤ R + R := add_le_add (hR f hf) (hR g hg)
    _ = 2 * R := by ring

/-- If `‖f - k j‖ ≤ M` for all `f ∈ ℱ` and `j : Fin N`, then `‖f(e) - c‖ ≤ M` holds almost
everywhere under `socialLearningMeasure Λ ρ_E (fun j ↦ k j) i`. -/
theorem ae_norm_sub_le_socialLearningMeasure {N : ℕ} (Λ : Matrix (Fin N) (Fin N) ℝ)
    (ρ_E : Measure ℰ) {ℱ : Set C(ℰ, V)} {k : Fin N → C(ℰ, V)} {M : ℝ}
    (hM : ∀ f ∈ ℱ, ∀ j : Fin N, ‖f - k j‖ ≤ M) (i : Fin N) :
    ∀ f ∈ ℱ, ∀ᵐ z ∂(socialLearningMeasure Λ ρ_E (fun j ↦ (k j : ℰ → V)) i),
      ‖(f : ℰ → V) z.1 - z.2‖ ≤ M := by
  intro f hf
  rw [ae_iff]
  have hmeas_bad : MeasurableSet {z : ℰ × V | ¬ ‖(f : ℰ → V) z.1 - z.2‖ ≤ M} :=
    (isClosed_le (((f.continuous.comp continuous_fst).sub continuous_snd).norm)
      continuous_const).measurableSet.compl
  rw [socialLearningMeasure_def, sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [smul_apply, smul_eq_mul,
    Measure.map_apply
      (show Measurable (fun e : ℰ ↦ (e, (k j : ℰ → V) e)) from
        measurable_id.prodMk (k j).continuous.measurable)
      hmeas_bad]
  have hempty :
      (fun e : ℰ ↦ (e, (k j : ℰ → V) e)) ⁻¹'
        {z : ℰ × V | ¬ ‖(f : ℰ → V) z.1 - z.2‖ ≤ M} = ∅ := by
    ext e
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact ((f - k j).norm_coe_le_norm e).trans (hM f hf j)
  rw [hempty, measure_empty, mul_zero]

/-- The regression function of `socialLearningMeasure` coincides `ρ_E`-almost everywhere with
`oneStepIdealCont Λ k i`. -/
theorem regressionFunction_socialLearningMeasure_ae_eq {N : ℕ} {Λ : Matrix (Fin N) (Fin N) ℝ}
    (hΛ : Λ ∈ Matrix.rowStochastic ℝ (Fin N)) (ρ_E : Measure ℰ) [IsProbabilityMeasure ρ_E]
    (k : Fin N → C(ℰ, V)) (i : Fin N) :
    let ρ_soc := socialLearningMeasure Λ ρ_E (fun j ↦ (k j : ℰ → V)) i
    let _ : IsProbabilityMeasure ρ_soc :=
      isProbabilityMeasure_socialLearningMeasure hΛ (fun j ↦ (k j).continuous.measurable) i
    regressionFunction ρ_soc =ᵐ[ρ_E] (oneStepIdealCont Λ k i : ℰ → V) := by
  intro ρ_soc _
  have hk_meas : ∀ j : Fin N, Measurable (k j : ℰ → V) := fun j ↦ (k j).continuous.measurable
  have hfst : ρ_soc.map Prod.fst = ρ_E := socialLearningMeasure_map_fst hΛ hk_meas i
  have hc : MemLp Prod.snd 2 ρ_soc := by
    refine MemLp.of_bound measurable_snd.aestronglyMeasurable (∑ j : Fin N, ‖k j‖) ?_
    have hae0 := ae_norm_sub_le_socialLearningMeasure Λ ρ_E (ℱ := {(0 : C(ℰ, V))}) (k := k)
      (M := ∑ j : Fin N, ‖k j‖)
      (fun f hf j ↦ by
        rw [Set.mem_singleton_iff.mp hf, zero_sub, norm_neg]
        exact Finset.single_le_sum (fun l _ ↦ norm_nonneg (k l)) (Finset.mem_univ j))
      i 0 (Set.mem_singleton 0)
    filter_upwards [hae0] with z hz using by simpa using hz
  set K_i : C(ℰ, V) := oneStepIdealCont Λ k i
  have hdecomp1 := leastSquareError_eq_add_regressionFunction hc (memLp_continuousMap_fst ρ_soc K_i)
  rw [hfst] at hdecomp1
  have hreg_meas : Measurable (regressionFunction ρ_soc) :=
    (stronglyMeasurable_regressionFunction ρ_soc).measurable
  have hreg_lp_E : MemLp (regressionFunction ρ_soc) 2 ρ_E := by
    have hsq_soc : Integrable (fun z : ℰ × V ↦ ‖regressionFunction ρ_soc z.1‖ ^ 2) ρ_soc :=
      (memLp_regressionFunction hc).norm.integrable_sq
    rw [← hfst]
    exact (memLp_two_iff_integrable_sq_norm hreg_meas.aestronglyMeasurable).mpr
      ((integrable_map_measure (hreg_meas.norm.pow_const 2).aestronglyMeasurable
        measurable_fst.aemeasurable).mpr hsq_soc)
  have hdecomp2 :=
    leastSquareError_socialLearningMeasure_of_memLp hΛ ρ_E k i hreg_meas hreg_lp_E
  have hsymm : ∫ e, ‖(K_i : ℰ → V) e - regressionFunction ρ_soc e‖ ^ 2 ∂ρ_E =
      ∫ e, ‖regressionFunction ρ_soc e - K_i e‖ ^ 2 ∂ρ_E := by
    refine integral_congr_ae (ae_of_all _ fun e ↦ ?_)
    dsimp only; rw [norm_sub_rev]
  have hzero_int : ∫ e, ‖regressionFunction ρ_soc e - K_i e‖ ^ 2 ∂ρ_E = 0 := by linarith
  have hKi_lp : MemLp (K_i : ℰ → V) 2 ρ_E :=
    MemLp.of_bound K_i.continuous.aestronglyMeasurable ‖K_i‖
      (ae_of_all _ fun e ↦ K_i.norm_coe_le_norm e)
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun _ ↦ sq_nonneg _) (hreg_lp_E.sub hKi_lp).norm.integrable_sq).mp hzero_int
  filter_upwards [hae_zero] with e he
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

/-- Under pure social learning (`τ = 0`), when `Λ` is row-stochastic and `ℱ ⊆ C(ℰ, V)` is convex
containing every `k j`, `oneStepIdealCont Λ k i` is the target function minimizing
`leastSquareError` over `ℱ`. -/
theorem isTargetFunction_oneStepIdealCont {N : ℕ} {Λ : Matrix (Fin N) (Fin N) ℝ}
    (hΛ : Λ ∈ Matrix.rowStochastic ℝ (Fin N)) (ρ_E : Measure ℰ) [IsProbabilityMeasure ρ_E]
    {ℱ : Set C(ℰ, V)} (hℱ : Convex ℝ ℱ) {k : Fin N → C(ℰ, V)} (hk : ∀ j, k j ∈ ℱ)
    (i : Fin N) :
    IsTargetFunction (socialLearningMeasure Λ ρ_E (fun j ↦ (k j : ℰ → V)) i) ℱ
      (oneStepIdealCont Λ k i) := by
  refine ⟨oneStepIdealCont_mem_of_convex hΛ hℱ hk i, fun f _hf ↦ ?_⟩
  rw [leastSquareError_socialLearningMeasure hΛ ρ_E k i f]
  have hnonneg : 0 ≤ ∫ e, ‖(f : ℰ → V) e - oneStepIdealCont Λ k i e‖ ^ 2 ∂ρ_E :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

end SocialLearningTarget


end Papers.arxiv_1911_05482
