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

public import Papers.arxiv_1911_05482.ErmConcentration
public import Papers.arxiv_1911_05482.SocialLearningKernel

import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Trajectory Invariance and One-Step Concentration Estimates (`τ = 0`)

This file proves the initial-state marginal identity, almost-sure `ℱ`-invariance, and one-step
covering-number concentration tail bounds along the stochastic social learning Markov chain
`socialLearningTrajMeasure`.

## Main declarations

* `Papers.arxiv_1911_05482.socialLearningTrajMeasure_map_zero`,
  `Papers.arxiv_1911_05482.socialLearningTrajMeasure_ae_eval_zero`,
  `Papers.arxiv_1911_05482.socialLearningTrajMeasure_ae_mem_all`: deterministic initial marginal
  and almost-sure `ℱ`-invariance across all discrete times `t : ℕ`.
* `Papers.arxiv_1911_05482.socialLearningStepKernel_real_bad_le`,
  `Papers.arxiv_1911_05482.socialLearningTrajMeasure_real_badStep_le`: one-step kernel and
  trajectory step concentration bounds combining `measureReal_integral_norm_sub_sq_le_ge` with the
  contraction of `consensusDist`.

## Source correspondence

Formalizes the stochastic trajectory properties and one-step concentration estimate (`th:main`)
in Section 3.5 of `arXiv:1911.05482v1`.
-/

@[expose] public section

open scoped ENNReal NNReal BigOperators Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Finset

namespace Papers.arxiv_1911_05482

section ProcessEstimates

variable {ℰ V : Type*} [MetricSpace ℰ] [CompactSpace ℰ] [MeasurableSpace ℰ]
  [OpensMeasurableSpace ℰ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private lemma continuous_integral_norm_sub_sq (ρ_E : Measure ℰ) [IsFiniteMeasure ρ_E]
    (g : C(ℰ, V)) :
    Continuous (fun f : C(ℰ, V) ↦ ∫ e, ‖(f : ℰ → V) e - g e‖ ^ 2 ∂ρ_E) := by
  rw [Metric.continuous_iff]
  intro f₀ ε hε
  set C : ℝ := (2 * ‖f₀‖ + 2 * ‖g‖ + 1) * ρ_E.real Set.univ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC_pos), fun {f} hdist ↦ ?_⟩
  have hf_le1 : ‖f - f₀‖ ≤ 1 := by
    rw [← dist_eq_norm]
    exact hdist.le.trans (min_le_left _ _)
  have hfnorm : ‖f‖ ≤ ‖f₀‖ + 1 := by
    calc
      ‖f‖ = ‖(f - f₀) + f₀‖ := by congr 1; abel
      _ ≤ ‖f - f₀‖ + ‖f₀‖ := norm_add_le _ _
      _ ≤ ‖f₀‖ + 1 := by linarith
  have hi : ∀ h : C(ℰ, V), Integrable (fun e ↦ ‖(h : ℰ → V) e - g e‖ ^ 2) ρ_E := fun h ↦
    Integrable.of_bound ((((h.continuous.sub g.continuous).norm).pow 2).aestronglyMeasurable)
      (‖h - g‖ ^ 2)
      (Eventually.of_forall fun e ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((h - g).norm_coe_le_norm e) 2)
  have hdiff :
      (∫ e, ‖(f : ℰ → V) e - g e‖ ^ 2 ∂ρ_E) - (∫ e, ‖(f₀ : ℰ → V) e - g e‖ ^ 2 ∂ρ_E) =
        ∫ e, (‖(f : ℰ → V) e - g e‖ ^ 2 - ‖(f₀ : ℰ → V) e - g e‖ ^ 2) ∂ρ_E :=
    (integral_sub (hi f) (hi f₀)).symm
  have hpt : ∀ e : ℰ,
      |‖(f : ℰ → V) e - g e‖ ^ 2 - ‖(f₀ : ℰ → V) e - g e‖ ^ 2| ≤
        (2 * ‖f₀‖ + 2 * ‖g‖ + 1) * ‖f - f₀‖ := by
    intro e
    have hsum : ‖(f : ℰ → V) e - g e‖ + ‖(f₀ : ℰ → V) e - g e‖ ≤ 2 * ‖f₀‖ + 2 * ‖g‖ + 1 := by
      have hf1 : ‖(f : ℰ → V) e - g e‖ ≤ ‖f‖ + ‖g‖ :=
        (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm e) (g.norm_coe_le_norm e))
      have hf01 : ‖(f₀ : ℰ → V) e - g e‖ ≤ ‖f₀‖ + ‖g‖ :=
        (norm_sub_le _ _).trans (add_le_add (f₀.norm_coe_le_norm e) (g.norm_coe_le_norm e))
      linarith
    have hadiff : |‖(f : ℰ → V) e - g e‖ - ‖(f₀ : ℰ → V) e - g e‖| ≤ ‖f - f₀‖ :=
      (abs_norm_sub_norm_le _ _).trans
        (by simpa [sub_sub_sub_cancel_right] using (f - f₀).norm_coe_le_norm e)
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖(f : ℰ → V) e - g e‖ +
      ‖(f₀ : ℰ → V) e - g e‖)]
    exact mul_le_mul hsum hadiff (abs_nonneg _) (by positivity)
  have hint :
      |∫ e, (‖(f : ℰ → V) e - g e‖ ^ 2 - ‖(f₀ : ℰ → V) e - g e‖ ^ 2) ∂ρ_E| ≤
        (2 * ‖f₀‖ + 2 * ‖g‖ + 1) * ‖f - f₀‖ * ρ_E.real Set.univ := by
    calc
      |∫ e, (‖(f : ℰ → V) e - g e‖ ^ 2 - ‖(f₀ : ℰ → V) e - g e‖ ^ 2) ∂ρ_E|
        ≤ ∫ e, |‖(f : ℰ → V) e - g e‖ ^ 2 - ‖(f₀ : ℰ → V) e - g e‖ ^ 2| ∂ρ_E := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun e ↦ ‖(f : ℰ → V) e - g e‖ ^ 2 - ‖(f₀ : ℰ → V) e - g e‖ ^ 2)
      _ ≤ ∫ _e, ((2 * ‖f₀‖ + 2 * ‖g‖ + 1) * ‖f - f₀‖) ∂ρ_E :=
          integral_mono ((hi f).sub (hi f₀)).abs (integrable_const _) hpt
      _ = (2 * ‖f₀‖ + 2 * ‖g‖ + 1) * ‖f - f₀‖ * ρ_E.real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  have hlt : ‖f - f₀‖ < ε / C := by
    rw [← dist_eq_norm]
    exact hdist.trans_le (min_le_right _ _)
  rw [Real.dist_eq, hdiff]
  calc
    |∫ e, (‖(f : ℰ → V) e - g e‖ ^ 2 - ‖(f₀ : ℰ → V) e - g e‖ ^ 2) ∂ρ_E|
      ≤ ‖f - f₀‖ * ((2 * ‖f₀‖ + 2 * ‖g‖ + 1) * ρ_E.real Set.univ) := by linarith
    _ ≤ ‖f - f₀‖ * C :=
        mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) (norm_nonneg _)
    _ < (ε / C) * C := mul_lt_mul_of_pos_right hlt hC_pos
    _ = ε := div_mul_cancel₀ ε hC_pos.ne'

/-- The time-`0` marginal of `socialLearningTrajMeasure ... k0` is `Measure.dirac k0`. -/
theorem socialLearningTrajMeasure_map_zero
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (hN : 0 < N) (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : ∀ a b, 0 ≤ Γ a b)
    (c_min : ℝ) (m : ℕ) (f_S : (Fin m → ℰ × V) → C(ℰ, V)) (hf_S : Measurable f_S)
    (k0 : Fin N → C(ℰ, V)) :
    (socialLearningTrajMeasure ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min m f_S hf_S k0).map
        (fun ω ↦ ω 0) =
      Measure.dirac k0 := by
  let _ : ∀ n : ℕ, IsMarkovKernel
      (socialLearningHistoryKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S n) :=
    isMarkovKernel_socialLearningHistoryKernel ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min m f_S hf_S
  have h0 : (fun ω : ℕ → Fin N → C(ℰ, V) ↦ ω 0) =
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Fin N → C(ℰ, V))) ∘
        Preorder.frestrictLe 0 := rfl
  rw [h0, ← Measure.map_map
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Fin N → C(ℰ, V))).measurable
      (Preorder.measurable_frestrictLe 0),
    socialLearningTrajMeasure_def, Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
    Measure.map_map
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Fin N → C(ℰ, V))).measurable
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Fin N → C(ℰ, V))).symm.measurable,
    MeasurableEquiv.self_comp_symm, Measure.map_id]

/-- Under `socialLearningTrajMeasure ... k0`, `ω 0 = k0` almost surely. -/
theorem socialLearningTrajMeasure_ae_eval_zero
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (hN : 0 < N) (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : ∀ a b, 0 ≤ Γ a b)
    (c_min : ℝ) (m : ℕ) (f_S : (Fin m → ℰ × V) → C(ℰ, V)) (hf_S : Measurable f_S)
    (k0 : Fin N → C(ℰ, V)) :
    ∀ᵐ ω ∂(socialLearningTrajMeasure ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min m f_S hf_S k0),
      ω 0 = k0 := by
  set P := socialLearningTrajMeasure ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min m f_S hf_S k0
  have hmap := socialLearningTrajMeasure_map_zero ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min
    m f_S hf_S k0
  have hsingle : P {ω | ω 0 ≠ k0} = 0 := by
    change P ((fun ω : ℕ → Fin N → C(ℰ, V) ↦ ω 0) ⁻¹' {k0}ᶜ) = 0
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton k0).compl, hmap,
      Measure.dirac_apply' _ (measurableSet_singleton k0).compl]
    simp
  exact ae_iff.mpr hsingle

/-- If `ℱ` is compact, `∀ i, k0 i ∈ ℱ`, and `∀ S, f_S S ∈ ℱ`, then almost surely every state
`ω t` along `socialLearningTrajMeasure` belongs to `ℱ^N` for all `t : ℕ`. -/
theorem socialLearningTrajMeasure_ae_mem_all
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (hN : 0 < N) (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : ∀ a b, 0 ≤ Γ a b)
    (c_min : ℝ) (m : ℕ) (f_S : (Fin m → ℰ × V) → C(ℰ, V)) (hf_S : Measurable f_S)
    {ℱ : Set C(ℰ, V)} (hℱ_comp : IsCompact ℱ) (hf_S_mem : ∀ S, f_S S ∈ ℱ)
    {k0 : Fin N → C(ℰ, V)} (hk0 : ∀ i, k0 i ∈ ℱ) :
    ∀ᵐ ω ∂(socialLearningTrajMeasure ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min m f_S hf_S k0),
      ∀ t : ℕ, ∀ i : Fin N, ω t i ∈ ℱ := by
  let _ : ∀ n : ℕ, IsMarkovKernel
      (socialLearningHistoryKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S n) :=
    isMarkovKernel_socialLearningHistoryKernel ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min m f_S hf_S
  have _ : IsMarkovKernel
      (socialLearningStepKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S) :=
    isMarkovKernel_socialLearningStepKernel ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min m f_S hf_S
  set P := socialLearningTrajMeasure ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min m f_S hf_S k0
  have hℱ_meas : MeasurableSet ℱ := hℱ_comp.isClosed.measurableSet
  have hFN_meas : MeasurableSet (Set.univ.pi fun _ : Fin N ↦ ℱ) :=
    MeasurableSet.univ_pi fun _ ↦ hℱ_meas
  refine ae_all_iff.mpr fun t ↦ ?_
  cases t with
  | zero =>
    filter_upwards [socialLearningTrajMeasure_ae_eval_zero ρ_E μ_E penalty hpen L hL hN Γ hΓ
      c_min m f_S hf_S k0] with ω hω0
    intro i
    rw [hω0]
    exact hk0 i
  | succ s =>
    have hpre_eq :
        {ω : ℕ → Fin N → C(ℰ, V) | ¬ ∀ i, ω (s + 1) i ∈ ℱ} =
          (fun ω : ℕ → Fin N → C(ℰ, V) ↦ (Preorder.frestrictLe s ω, ω (s + 1))) ⁻¹'
            (Set.univ ×ˢ (Set.univ.pi fun _ : Fin N ↦ ℱ)ᶜ) := by
      ext ω
      simp
    rw [ae_iff, hpre_eq]
    dsimp only [P]
    rw [← Measure.map_apply
        ((Preorder.measurable_frestrictLe s).prodMk (measurable_pi_apply (s + 1)))
        (MeasurableSet.univ.prod hFN_meas.compl),
      socialLearningTrajMeasure_def,
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.compProd_apply (MeasurableSet.univ.prod hFN_meas.compl)]
    refine (lintegral_eq_zero_iff'
      (Kernel.measurable_kernel_prodMk_left
        (κ := socialLearningHistoryKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S s)
        (MeasurableSet.univ.prod hFN_meas.compl)).aemeasurable).mpr (ae_of_all _ fun h ↦ ?_)
    dsimp only
    rw [socialLearningHistoryKernel_apply]
    have hpre : Prod.mk h ⁻¹' (Set.univ ×ˢ (Set.univ.pi fun _ : Fin N ↦ ℱ)ᶜ) =
        (Set.univ.pi fun _ : Fin N ↦ ℱ)ᶜ := by
      ext k'; simp
    rw [hpre]
    have huniv_val :
        (socialLearningStepKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S
          (h ⟨s, Finset.mem_Iic.mpr le_rfl⟩)) (Set.univ.pi fun _ : Fin N ↦ ℱ) = 1 := by
      have _ : ∀ i : Fin N, IsProbabilityMeasure
          (socialLearningMeasure (socialLearningMatrix Γ
            (credibilityMatrix μ_E penalty L (fun l ↦
              ((h ⟨s, Finset.mem_Iic.mpr le_rfl⟩) l : ℰ → V)) c_min))
            ρ_E (fun l ↦ ((h ⟨s, Finset.mem_Iic.mpr le_rfl⟩) l : ℰ → V)) i) := fun i ↦
        isProbabilityMeasure_socialLearningMeasure (socialLearningMatrix_mem_rowStochastic hN hΓ
          fun a b ↦ (rawCredibility_nonneg μ_E penalty L _ a b).trans (le_max_left _ _))
          (fun l ↦ ((h ⟨s, Finset.mem_Iic.mpr le_rfl⟩) l).continuous.measurable) i
      rw [socialLearningStepKernel_apply ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min m f_S hf_S,
        Measure.pi_pi]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [Measure.map_apply hf_S hℱ_meas]
      have hpre_S : f_S ⁻¹' ℱ = Set.univ := by
        ext S; simp [hf_S_mem S]
      rw [hpre_S]
      exact measure_univ
    rw [measure_compl hFN_meas (measure_ne_top _ _), measure_univ, huniv_val]
    simp

/-- One-step Markov kernel concentration bound (`th:main` one-step estimate): if `k` satisfies
`∀ i, k i ∈ ℱ`, then with failure probability at most `N * N(ℱ, η / (24M)) * exp(-mη / (288M^2))`
under `socialLearningStepKernel ... k`, the next profile `k'` satisfies
`consensusDist ρ_E ℱ k' ≤ √5 * √(N * η) + α_star * consensusDist ρ_E ℱ k`. -/
theorem socialLearningStepKernel_real_bad_le
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (hN : 0 < N) (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : ∀ a b, 0 ≤ Γ a b)
    (c_min : ℝ) (m : ℕ) (f_S : (Fin m → ℰ × V) → C(ℰ, V)) (hf_S : Measurable f_S)
    {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) (hℱ_comp : IsCompact ℱ) (hℱ_conv : Convex ℝ ℱ)
    {M : ℝ} (hM : 0 < M) (hM_le : ∀ f ∈ ℱ, ∀ g ∈ ℱ, ‖f - g‖ ≤ M)
    (hemp : ∀ S, IsEmpiricalTarget S ℱ (f_S S))
    (α_star : ℝ)
    (hcontr : ∀ k : Fin N → C(ℰ, V), (∀ i, k i ∈ ℱ) →
      consensusDist ρ_E ℱ (profileAction (socialLearningMatrix Γ
        (credibilityMatrix μ_E penalty L (fun l ↦ (k l : ℰ → V)) c_min)) k) ≤
          α_star * consensusDist ρ_E ℱ k)
    {η : ℝ} (hη : 0 < η) {k : Fin N → C(ℰ, V)} (hk : ∀ i, k i ∈ ℱ) :
    let r : ℝ≥0 := ⟨η / (24 * M), by positivity⟩
    (socialLearningStepKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S k).real
        {k' | Real.sqrt 5 * Real.sqrt ((N : ℝ) * η) + α_star * consensusDist ρ_E ℱ k <
          consensusDist ρ_E ℱ k'} ≤
      (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) *
        Real.exp (-(m : ℝ) * η / (288 * M ^ 2)) := by
  intro r
  set Λ := socialLearningMatrix Γ
    (credibilityMatrix μ_E penalty L (fun l ↦ (k l : ℰ → V)) c_min)
  have hΛ : Λ ∈ Matrix.rowStochastic ℝ (Fin N) :=
    socialLearningMatrix_mem_rowStochastic hN hΓ fun a b ↦
      (rawCredibility_nonneg μ_E penalty L _ a b).trans (le_max_left _ _)
  set K_T : Fin N → C(ℰ, V) := profileAction Λ k
  let B_i : Fin N → Set C(ℰ, V) := fun i ↦
    {f : C(ℰ, V) | η < ∫ e, ‖(f : ℰ → V) e - K_T i e‖ ^ 2 ∂ρ_E}
  have hB_meas : ∀ i : Fin N, MeasurableSet (B_i i) := fun i ↦
    (isOpen_lt continuous_const (continuous_integral_norm_sub_sq ρ_E (K_T i))).measurableSet
  let Bad : Set (Fin N → C(ℰ, V)) :=
    {k' | Real.sqrt 5 * Real.sqrt ((N : ℝ) * η) + α_star * consensusDist ρ_E ℱ k <
      consensusDist ρ_E ℱ k'}
  have hBad_sub : Bad ⊆ ⋃ i : Fin N, Function.eval i ⁻¹' B_i i := by
    intro k' hk'
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_preimage, B_i, Set.mem_ofPred_eq, not_exists, not_lt]
      at hnot
    have hl2 : profileL2Dist ρ_E k' K_T ≤ Real.sqrt ((N : ℝ) * η) := by
      rw [profileL2Dist_def]
      refine Real.sqrt_le_sqrt ?_
      calc
        ∑ i : Fin N, ∫ e, ‖k' i e - K_T i e‖ ^ 2 ∂ρ_E
          ≤ ∑ _i : Fin N, η := Finset.sum_le_sum fun i _ ↦ hnot i
        _ = (N : ℝ) * η := by simp [nsmul_eq_mul]
    have hdist : profileDist ρ_E k' K_T ≤ Real.sqrt 5 * Real.sqrt ((N : ℝ) * η) :=
      (profileDist_le_sqrt_five_mul_profileL2Dist ρ_E hN k' K_T).trans
        (mul_le_mul_of_nonneg_left hl2 (Real.sqrt_nonneg 5))
    have hcons : consensusDist ρ_E ℱ k' ≤
        Real.sqrt 5 * Real.sqrt ((N : ℝ) * η) + α_star * consensusDist ρ_E ℱ k := by
      calc
        consensusDist ρ_E ℱ k'
          ≤ profileDist ρ_E k' K_T + consensusDist ρ_E ℱ K_T :=
            consensusDist_le_profileDist_add ρ_E hℱ_ne k' K_T
        _ ≤ Real.sqrt 5 * Real.sqrt ((N : ℝ) * η) + α_star * consensusDist ρ_E ℱ k :=
            add_le_add hdist (hcontr k hk)
    exact (not_le.mpr hk') hcons
  let ν : Fin N → Measure C(ℰ, V) := fun i ↦
    (Measure.pi fun _ : Fin m ↦ socialLearningMeasure Λ ρ_E (fun l ↦ (k l : ℰ → V)) i).map f_S
  have hprob_each : ∀ i : Fin N, IsProbabilityMeasure (ν i) := fun i ↦ by
    have _ : IsProbabilityMeasure
        (socialLearningMeasure Λ ρ_E (fun l ↦ (k l : ℰ → V)) i) :=
      isProbabilityMeasure_socialLearningMeasure hΛ (fun l ↦ (k l).continuous.measurable) i
    exact inferInstance
  have hstep_eq :
      socialLearningStepKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S k =
        Measure.pi ν :=
    socialLearningStepKernel_apply ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min m f_S hf_S k
  have hν_bad : ∀ i : Fin N,
      (ν i).real (B_i i) ≤
        ((Metric.coveringNumber r ℱ).toNat : ℝ) * Real.exp (-(m : ℝ) * η / (288 * M ^ 2)) := by
    intro i
    set ρ_i := socialLearningMeasure Λ ρ_E (fun l ↦ (k l : ℰ → V)) i
    have _ : IsProbabilityMeasure ρ_i :=
      isProbabilityMeasure_socialLearningMeasure hΛ (fun l ↦ (k l).continuous.measurable) i
    have hbound_i : ∀ f ∈ ℱ, ∀ᵐ z ∂ρ_i, ‖(f : ℰ → V) z.1 - z.2‖ ≤ M :=
      ae_norm_sub_le_socialLearningMeasure Λ ρ_E (fun f hf j ↦ hM_le f hf (k j) (hk j)) i
    have htarget_i : IsTargetFunction ρ_i ℱ (oneStepIdealCont Λ k i) :=
      isTargetFunction_oneStepIdealCont hΛ ρ_E hℱ_conv hk i
    have hconc := measureReal_integral_norm_sub_sq_le_ge hℱ_ne hℱ_comp hℱ_conv hM hbound_i
      htarget_i hemp hη (m := m)
    have hmap_fst : ρ_i.map Prod.fst = ρ_E :=
      socialLearningMeasure_map_fst hΛ (fun l ↦ (k l).continuous.measurable) i
    have hKi_eq : (oneStepIdealCont Λ k i : ℰ → V) = (K_T i : ℰ → V) := by
      ext e; simp [K_T, oneStepIdealCont_apply, profileAction_apply]
    rw [hmap_fst] at hconc
    simp_rw [hKi_eq] at hconc
    have hgood_meas : MeasurableSet (B_i i)ᶜ := (hB_meas i).compl
    have hcompl_eq :
        (B_i i)ᶜ = {f : C(ℰ, V) | ∫ e, ‖(f : ℰ → V) e - K_T i e‖ ^ 2 ∂ρ_E ≤ η} := by
      ext f; simp [B_i]
    have hgood_ge :
        1 - ((Metric.coveringNumber r ℱ).toNat : ℝ) * Real.exp (-(m : ℝ) * η / (288 * M ^ 2)) ≤
          (ν i).real (B_i i)ᶜ := by
      dsimp only [ν]
      rw [map_measureReal_apply hf_S hgood_meas, hcompl_eq]
      exact hconc
    have hsum1 : (ν i).real (B_i i) + (ν i).real (B_i i)ᶜ = 1 := by
      rw [measureReal_add_measureReal_compl (hB_meas i), probReal_univ]
    linarith
  calc
    (socialLearningStepKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S k).real Bad
      ≤ (Measure.pi ν).real (⋃ i : Fin N, Function.eval i ⁻¹' B_i i) := by
          rw [hstep_eq]
          exact measureReal_mono hBad_sub
    _ ≤ ∑ i : Fin N, (Measure.pi ν).real (Function.eval i ⁻¹' B_i i) :=
          measureReal_iUnion_fintype_le _
    _ = ∑ i : Fin N, (ν i).real (B_i i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hmp := measurePreserving_eval ν i
          rw [measureReal_def, hmp.measure_preimage (hB_meas i).nullMeasurableSet, measureReal_def]
    _ ≤ ∑ _i : Fin N,
          ((Metric.coveringNumber r ℱ).toNat : ℝ) * Real.exp (-(m : ℝ) * η / (288 * M ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ hν_bad i
    _ = (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) *
          Real.exp (-(m : ℝ) * η / (288 * M ^ 2)) := by
          simp [nsmul_eq_mul, mul_assoc]

/-- Trajectory step tail bound: for every `s : ℕ`, the event at step `s → s + 1` that `ω s ∈ ℱ^N`
and `consensusDist ρ_E ℱ (ω (s + 1)) > √5 * √(N * η) + α_star * consensusDist ρ_E ℱ (ω s)` has
probability at most `N * N(ℱ, η / (24M)) * exp(-mη / (288M^2))`. -/
theorem socialLearningTrajMeasure_real_badStep_le
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (hN : 0 < N) (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : ∀ a b, 0 ≤ Γ a b)
    (c_min : ℝ) (m : ℕ) (f_S : (Fin m → ℰ × V) → C(ℰ, V)) (hf_S : Measurable f_S)
    {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) (hℱ_comp : IsCompact ℱ) (hℱ_conv : Convex ℝ ℱ)
    {M : ℝ} (hM : 0 < M) (hM_le : ∀ f ∈ ℱ, ∀ g ∈ ℱ, ‖f - g‖ ≤ M)
    (hemp : ∀ S, IsEmpiricalTarget S ℱ (f_S S))
    (α_star : ℝ)
    (hcontr : ∀ k : Fin N → C(ℰ, V), (∀ i, k i ∈ ℱ) →
      consensusDist ρ_E ℱ (profileAction (socialLearningMatrix Γ
        (credibilityMatrix μ_E penalty L (fun l ↦ (k l : ℰ → V)) c_min)) k) ≤
          α_star * consensusDist ρ_E ℱ k)
    {η : ℝ} (hη : 0 < η) (k0 : Fin N → C(ℰ, V)) (s : ℕ) :
    let P := socialLearningTrajMeasure ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min m f_S hf_S k0
    let r : ℝ≥0 := ⟨η / (24 * M), by positivity⟩
    P.real {ω | (∀ i, ω s i ∈ ℱ) ∧
        Real.sqrt 5 * Real.sqrt ((N : ℝ) * η) + α_star * consensusDist ρ_E ℱ (ω s) <
          consensusDist ρ_E ℱ (ω (s + 1))} ≤
      (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) *
        Real.exp (-(m : ℝ) * η / (288 * M ^ 2)) := by
  intro P r
  let _ : ∀ n : ℕ, IsMarkovKernel
      (socialLearningHistoryKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S n) :=
    isMarkovKernel_socialLearningHistoryKernel ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min m f_S hf_S
  have _ : IsMarkovKernel
      (socialLearningStepKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S) :=
    isMarkovKernel_socialLearningStepKernel ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min m f_S hf_S
  set pBound : ℝ :=
    (N : ℝ) * ((Metric.coveringNumber r ℱ).toNat : ℝ) * Real.exp (-(m : ℝ) * η / (288 * M ^ 2))
  have hpBound_nn : 0 ≤ pBound := by positivity
  set E_pair : Set ((Π _ : Finset.Iic s, Fin N → C(ℰ, V)) × (Fin N → C(ℰ, V))) :=
    {p | (∀ i, p.1 ⟨s, Finset.mem_Iic.mpr le_rfl⟩ i ∈ ℱ) ∧
      Real.sqrt 5 * Real.sqrt ((N : ℝ) * η) +
        α_star * consensusDist ρ_E ℱ (p.1 ⟨s, Finset.mem_Iic.mpr le_rfl⟩) <
        consensusDist ρ_E ℱ p.2}
  have hℱ_meas : MeasurableSet ℱ := hℱ_comp.isClosed.measurableSet
  have hFN_meas : MeasurableSet (Set.univ.pi fun _ : Fin N ↦ ℱ) :=
    MeasurableSet.univ_pi fun _ ↦ hℱ_meas
  have hE_meas : MeasurableSet E_pair := by
    have hm1 : MeasurableSet
        {p : (Π _ : Finset.Iic s, Fin N → C(ℰ, V)) × (Fin N → C(ℰ, V)) |
          p.1 ⟨s, Finset.mem_Iic.mpr le_rfl⟩ ∈ Set.univ.pi fun _ : Fin N ↦ ℱ} :=
      ((measurable_pi_apply (⟨s, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic s)).comp
        measurable_fst) hFN_meas
    have hm_lhs : Measurable
        (fun p : (Π _ : Finset.Iic s, Fin N → C(ℰ, V)) × (Fin N → C(ℰ, V)) ↦
          Real.sqrt 5 * Real.sqrt ((N : ℝ) * η) +
            α_star * consensusDist ρ_E ℱ (p.1 ⟨s, Finset.mem_Iic.mpr le_rfl⟩)) :=
      measurable_const.add (measurable_const.mul
        ((measurable_consensusDist ρ_E hℱ_ne).comp
          ((measurable_pi_apply (⟨s, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic s)).comp
            measurable_fst)))
    have hm_rhs : Measurable
        (fun p : (Π _ : Finset.Iic s, Fin N → C(ℰ, V)) × (Fin N → C(ℰ, V)) ↦
          consensusDist ρ_E ℱ p.2) :=
      (measurable_consensusDist ρ_E hℱ_ne).comp measurable_snd
    have hE_eq :
        E_pair =
          {p : (Π _ : Finset.Iic s, Fin N → C(ℰ, V)) × (Fin N → C(ℰ, V)) |
            p.1 ⟨s, Finset.mem_Iic.mpr le_rfl⟩ ∈ Set.univ.pi fun _ : Fin N ↦ ℱ} ∩
          {p : (Π _ : Finset.Iic s, Fin N → C(ℰ, V)) × (Fin N → C(ℰ, V)) |
            Real.sqrt 5 * Real.sqrt ((N : ℝ) * η) +
              α_star * consensusDist ρ_E ℱ (p.1 ⟨s, Finset.mem_Iic.mpr le_rfl⟩) <
              consensusDist ρ_E ℱ p.2} := by
      ext p
      simp [E_pair]
    rw [hE_eq]
    exact hm1.inter (measurableSet_lt hm_lhs hm_rhs)
  have hpre :
      {ω : ℕ → Fin N → C(ℰ, V) | (∀ i, ω s i ∈ ℱ) ∧
          Real.sqrt 5 * Real.sqrt ((N : ℝ) * η) + α_star * consensusDist ρ_E ℱ (ω s) <
            consensusDist ρ_E ℱ (ω (s + 1))} =
        (fun ω : ℕ → Fin N → C(ℰ, V) ↦ (Preorder.frestrictLe s ω, ω (s + 1))) ⁻¹' E_pair := by
    ext ω
    rfl
  rw [measureReal_def, hpre,
    ← Measure.map_apply ((Preorder.measurable_frestrictLe s).prodMk (measurable_pi_apply (s + 1)))
      hE_meas]
  change (P.map (fun ω ↦ (Preorder.frestrictLe s ω, ω (s + 1))) E_pair).toReal ≤ pBound
  have hcomp_eq :
      P.map (fun ω ↦ (Preorder.frestrictLe s ω, ω (s + 1))) =
        P.map (Preorder.frestrictLe s) ⊗ₘ
          socialLearningHistoryKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S s := by
    dsimp only [P]
    rw [socialLearningTrajMeasure_def]
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
  rw [hcomp_eq, Measure.compProd_apply hE_meas]
  have hle_enn :
      (∫⁻ h, (socialLearningHistoryKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S s h)
          (Prod.mk h ⁻¹' E_pair) ∂(P.map (Preorder.frestrictLe s))) ≤
        ENNReal.ofReal pBound := by
    calc
      ∫⁻ h, (socialLearningHistoryKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S s h)
            (Prod.mk h ⁻¹' E_pair) ∂(P.map (Preorder.frestrictLe s))
        ≤ ∫⁻ _h, ENNReal.ofReal pBound ∂(P.map (Preorder.frestrictLe s)) := by
          refine lintegral_mono fun h ↦ ?_
          rw [socialLearningHistoryKernel_apply]
          by_cases hh : ∀ i, h ⟨s, Finset.mem_Iic.mpr le_rfl⟩ i ∈ ℱ
          · have hslice : Prod.mk h ⁻¹' E_pair =
                {k' | Real.sqrt 5 * Real.sqrt ((N : ℝ) * η) +
                  α_star * consensusDist ρ_E ℱ (h ⟨s, Finset.mem_Iic.mpr le_rfl⟩) <
                  consensusDist ρ_E ℱ k'} := by
              ext k'; simp [E_pair, hh]
            rw [hslice]
            have hreal := socialLearningStepKernel_real_bad_le ρ_E μ_E penalty hpen L hL hN Γ hΓ
              c_min m f_S hf_S hℱ_ne hℱ_comp hℱ_conv hM hM_le hemp α_star hcontr hη hh
            rw [← ofReal_measureReal (measure_ne_top _ _)]
            exact ENNReal.ofReal_le_ofReal hreal
          · have hslice : Prod.mk h ⁻¹' E_pair = ∅ := by
              ext k'; simp [E_pair, hh]
            simp [hslice]
      _ = ENNReal.ofReal pBound := by
          have _ : IsProbabilityMeasure (P.map (Preorder.frestrictLe s)) := inferInstance
          simp
  exact (ENNReal.toReal_le_of_le_ofReal hpBound_nn hle_enn)

end ProcessEstimates

end Papers.arxiv_1911_05482
