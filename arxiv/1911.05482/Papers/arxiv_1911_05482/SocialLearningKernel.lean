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

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Papers.arxiv_1911_05482.IdealizedDynamics
public import Papers.arxiv_1911_05482.SocialLearningTarget

import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Stochastic Social Learning Markov Kernels and Trajectory Measure (`τ = 0`)

This file constructs the finite-product Markov kernel combinator `kernelPiFin`, proves Lipschitz
regularity and Borel measurability of `profileDist` and `consensusDist` on `Fin N → C(ℰ, V)`,
and builds the Markov transition kernels and Ionescu–Tulcea trajectory measure
`socialLearningTrajMeasure` for the pure social learning dynamics (`τ = 0`).

## Main declarations

* `Papers.arxiv_1911_05482.kernelPiFin`,
  `Papers.arxiv_1911_05482.isMarkovKernel_kernelPiFin`,
  `Papers.arxiv_1911_05482.kernelPiFin_apply`: finite-product Markov kernels on `Fin n → β`.
* `Papers.arxiv_1911_05482.profileDist_le_sqrt_five_mul_dist`,
  `Papers.arxiv_1911_05482.lipschitzWith_consensusDist`,
  `Papers.arxiv_1911_05482.continuous_consensusDist`,
  `Papers.arxiv_1911_05482.measurable_consensusDist`: Lipschitz continuity and Borel
  measurability of `profileDist` and `consensusDist` on `Fin N → C(ℰ, V)`.
* `Papers.arxiv_1911_05482.socialLearningMeasureKernel`,
  `Papers.arxiv_1911_05482.socialLearningStepKernel`,
  `Papers.arxiv_1911_05482.socialLearningHistoryKernel`,
  `Papers.arxiv_1911_05482.socialLearningTrajMeasure`: Markov kernels governing one agent's
  social-learning measure `ρ_Λ^i`, the joint `N`-agent independent ERM update `k^t ↦ k^{t+1}`,
  its history lift on `Finset.Iic n → Fin N → C(ℰ, V)`, and the Ionescu–Tulcea trajectory measure
  on `ℕ → Fin N → C(ℰ, V)` started at `Measure.dirac k0`.

## Source correspondence

Formalizes the stochastic discrete-time ERM Markov chain of Sections 2.6 (`eq:LearningAlg`,
`eq:sampling`, `def:socialLearningMeasure`) and 3.5 (`th:main`) at `τ = 0` in `arXiv:1911.05482v1`.
-/

@[expose] public section

open scoped ENNReal NNReal BigOperators Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Finset

namespace Papers.arxiv_1911_05482

/-! ### 1. Finite-product Markov kernels -/

section KernelPiFin

/-- Measurability of `Fin.cons` on finite-dimensional product measurable spaces. -/
lemma measurable_finCons {β : Type*} [MeasurableSpace β] {n : ℕ} :
    Measurable (fun p : β × (Fin n → β) ↦ Fin.cons (α := fun _ ↦ β) p.1 p.2) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  refine Fin.cases measurable_fst (fun i ↦ (measurable_pi_apply i).comp measurable_snd) j

/-- Finite-product Markov kernel on `Fin n → β` built recursively from a family of kernels
`κ : Fin n → Kernel α β`. -/
noncomputable def kernelPiFin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ {n : ℕ}, (Fin n → Kernel α β) → Kernel α (Fin n → β)
  | 0, _ => Kernel.deterministic (fun _ ↦ Fin.elim0) measurable_const
  | n + 1, κ =>
      (κ 0 ×ₖ kernelPiFin (fun i : Fin n ↦ κ i.succ)).map
        (fun p : β × (Fin n → β) ↦ Fin.cons (α := fun _ ↦ β) p.1 p.2)

/-- If each component kernel `κ i` is a Markov kernel, then `kernelPiFin κ` is a Markov
kernel. -/
lemma isMarkovKernel_kernelPiFin {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ {n : ℕ} (κ : Fin n → Kernel α β) [∀ i, IsMarkovKernel (κ i)],
      IsMarkovKernel (kernelPiFin κ)
  | 0, _, _ => by
      rw [kernelPiFin]
      infer_instance
  | n + 1, κ, hκ => by
      have _ : IsMarkovKernel (kernelPiFin (fun i : Fin n ↦ κ i.succ)) :=
        isMarkovKernel_kernelPiFin (fun i : Fin n ↦ κ i.succ)
      rw [kernelPiFin]
      exact Kernel.IsMarkovKernel.map _ measurable_finCons

/-- Evaluating `kernelPiFin κ` at `a : α` yields the finite product measure `Measure.pi`. -/
lemma kernelPiFin_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ {n : ℕ} (κ : Fin n → Kernel α β) [∀ i, IsMarkovKernel (κ i)] (a : α),
      kernelPiFin κ a = Measure.pi fun i ↦ κ i a
  | 0, κ, _, a => by
      rw [kernelPiFin, Kernel.deterministic_apply, Measure.pi_of_empty _ Fin.elim0]
  | n + 1, κ, hκ, a => by
      have ih : kernelPiFin (fun i : Fin n ↦ κ i.succ) a = Measure.pi fun i : Fin n ↦ κ i.succ a :=
        kernelPiFin_apply (fun i : Fin n ↦ κ i.succ) a
      have _ : IsMarkovKernel (kernelPiFin (fun i : Fin n ↦ κ i.succ)) :=
        isMarkovKernel_kernelPiFin (fun i : Fin n ↦ κ i.succ)
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [kernelPiFin, Kernel.map_apply _ measurable_finCons,
        Measure.map_apply measurable_finCons (MeasurableSet.univ_pi hs),
        Kernel.prod_apply, ih]
      have hpre :
          (fun p : β × (Fin n → β) ↦ Fin.cons (α := fun _ ↦ β) p.1 p.2) ⁻¹' (Set.univ.pi s) =
            s 0 ×ˢ Set.univ.pi (fun i : Fin n ↦ s i.succ) := by
        ext ⟨b, f⟩
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
        refine ⟨fun h ↦ ⟨by simpa using h 0, fun i ↦ by simpa using h i.succ⟩, fun ⟨h0, hs⟩ ↦ ?_⟩
        intro j
        exact Fin.cases h0 (fun i ↦ hs i) j
      rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_succ]

end KernelPiFin

/-! ### 2. Lipschitz continuity of profile distances -/

section DistanceRegularity

variable {ℰ V : Type*} [TopologicalSpace ℰ] [CompactSpace ℰ] [MeasurableSpace ℰ]
  [OpensMeasurableSpace ℰ] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Explicit Lipschitz domination of `profileDist ρ_E` by the uniform sup-metric `dist f g`
whenever `ρ_E` is a probability measure: `profileDist ρ_E f g ≤ √5 * dist f g`. -/
theorem profileDist_le_sqrt_five_mul_dist (ρ_E : Measure ℰ) [IsProbabilityMeasure ρ_E]
    {N : ℕ} (f g : Fin N → C(ℰ, V)) :
    profileDist ρ_E f g ≤ Real.sqrt 5 * dist f g := by
  have hsq_nn : 0 ≤ 5 * dist f g ^ 2 := by positivity
  rw [profileDist_def, profileWeightedDist_def, ← Real.sqrt_sq (dist_nonneg (x := f) (y := g)),
    ← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_sqrt ?_
  have hpt_bd : ∀ e : ℰ,
      ‖∑ i : Fin N, (N : ℝ)⁻¹ • (f i e - g i e)‖ ^ 2 + vecSpan (fun i ↦ f i e - g i e) ^ 2 ≤
        5 * dist f g ^ 2 := by
    intro e
    have hpt_norm : ∀ i : Fin N, ‖f i e - g i e‖ ≤ dist f g := fun i ↦
      ((f i - g i).norm_coe_le_norm e).trans
        ((dist_eq_norm (f i) (g i)).symm.trans_le (dist_le_pi_dist f g i))
    have hmean : ‖∑ i : Fin N, (N : ℝ)⁻¹ • (f i e - g i e)‖ ≤ dist f g := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp [dist_nonneg]
      · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        calc
          ‖∑ i : Fin N, (N : ℝ)⁻¹ • (f i e - g i e)‖
            ≤ ∑ i : Fin N, ‖(N : ℝ)⁻¹ • (f i e - g i e)‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin N, (N : ℝ)⁻¹ * dist f g := Finset.sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
              exact mul_le_mul_of_nonneg_left (hpt_norm i) (inv_nonneg.mpr hN_pos.le)
          _ = dist f g := by
              simp [Finset.sum_const, nsmul_eq_mul]
              field_simp [hN_pos.ne']
    have hspan : vecSpan (fun i ↦ f i e - g i e) ≤ 2 * dist f g :=
      (vecSpan_le_iff (by positivity)).mpr fun i j ↦
        (norm_sub_le _ _).trans (by linarith [hpt_norm i, hpt_norm j])
    calc
      ‖∑ i : Fin N, (N : ℝ)⁻¹ • (f i e - g i e)‖ ^ 2 + vecSpan (fun i ↦ f i e - g i e) ^ 2
        ≤ dist f g ^ 2 + (2 * dist f g) ^ 2 :=
          add_le_add (pow_le_pow_left₀ (norm_nonneg _) hmean 2)
            (pow_le_pow_left₀ (vecSpan_nonneg _) hspan 2)
      _ = 5 * dist f g ^ 2 := by ring
  have hi : Integrable (fun e ↦
      ‖∑ i : Fin N, (N : ℝ)⁻¹ • (f i e - g i e)‖ ^ 2 + vecSpan (fun i ↦ f i e - g i e) ^ 2)
      ρ_E :=
    Integrable.of_bound
      ((Continuous.add
        (((continuous_finsetSum _ fun i _ ↦
          ((f i).continuous.sub (g i).continuous).const_smul (N : ℝ)⁻¹).norm).pow 2)
        ((continuous_vecSpan.comp (continuous_pi fun i ↦
          (f i).continuous.sub (g i).continuous)).pow 2)).aestronglyMeasurable)
      (5 * dist f g ^ 2)
      (Eventually.of_forall fun e ↦ by
        have hterm_nn : 0 ≤ ‖∑ i : Fin N, (N : ℝ)⁻¹ • (f i e - g i e)‖ ^ 2 +
            vecSpan (fun i ↦ f i e - g i e) ^ 2 := by positivity
        rw [Real.norm_of_nonneg hterm_nn]
        exact hpt_bd e)
  calc
    ∫ e, (‖∑ i : Fin N, (N : ℝ)⁻¹ • (f i e - g i e)‖ ^ 2 +
        vecSpan (fun i ↦ f i e - g i e) ^ 2) ∂ρ_E
      ≤ ∫ _e, 5 * dist f g ^ 2 ∂ρ_E := integral_mono hi (integrable_const _) hpt_bd
    _ = 5 * dist f g ^ 2 := by simp [probReal_univ]

/-- When `ρ_E` is a probability measure and `ℱ` is nonempty, `consensusDist ρ_E ℱ` is
`√5`-Lipschitz on `Fin N → C(ℰ, V)`. -/
theorem lipschitzWith_consensusDist (ρ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] {N : ℕ}
    {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) :
    LipschitzWith ⟨Real.sqrt 5, Real.sqrt_nonneg 5⟩ (consensusDist ρ_E ℱ (N := N)) := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  rw [Real.dist_eq]
  have h1 : consensusDist ρ_E ℱ f - consensusDist ρ_E ℱ g ≤ profileDist ρ_E f g := by
    linarith [consensusDist_le_profileDist_add ρ_E hℱ_ne f g]
  have h2 : consensusDist ρ_E ℱ g - consensusDist ρ_E ℱ f ≤ profileDist ρ_E f g := by
    rw [profileDist_comm]
    linarith [consensusDist_le_profileDist_add ρ_E hℱ_ne g f]
  exact (abs_le.mpr ⟨by linarith, h1⟩).trans (profileDist_le_sqrt_five_mul_dist ρ_E f g)

/-- Continuity of `consensusDist ρ_E ℱ` on `Fin N → C(ℰ, V)`. -/
theorem continuous_consensusDist (ρ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] {N : ℕ}
    {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) :
    Continuous (consensusDist ρ_E ℱ (N := N)) :=
  (lipschitzWith_consensusDist ρ_E hℱ_ne).continuous

end DistanceRegularity

/-! ### 3. Measurability of social-learning weights and Markov kernel construction -/

section ProcessKernels

variable {ℰ V : Type*} [MetricSpace ℰ] [CompactSpace ℰ] [MeasurableSpace ℰ]
  [OpensMeasurableSpace ℰ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [MeasurableSpace V] [BorelSpace V] in
/-- Borel measurability of `consensusDist ρ_E ℱ` on `Fin N → C(ℰ, V)`. -/
theorem measurable_consensusDist (ρ_E : Measure ℰ) [IsProbabilityMeasure ρ_E]
    {N : ℕ} {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) :
    Measurable (consensusDist ρ_E ℱ (N := N)) :=
  (continuous_consensusDist ρ_E hℱ_ne).measurable

omit [MeasurableSpace ℰ] [OpensMeasurableSpace ℰ] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] in
private lemma continuous_pi_eval_apply {N : ℕ} (j : Fin N) :
    Continuous (fun p : (Fin N → C(ℰ, V)) × ℰ ↦ p.1 j p.2) :=
  continuous_eval.comp ((continuous_apply j).prodMap continuous_id)

private lemma measurable_pi_eval_apply {N : ℕ} (j : Fin N) :
    Measurable (fun p : (Fin N → C(ℰ, V)) × ℰ ↦ p.1 j p.2) :=
  (continuous_pi_eval_apply j).measurable

private lemma measurable_negLogENNReal : Measurable negLogENNReal := by
  have heq : negLogENNReal = fun p : ℝ ↦ if p ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log p) :=
    funext negLogENNReal_def
  rw [heq]
  exact Measurable.ite measurableSet_Iic measurable_const
    (ENNReal.continuous_ofReal.measurable.comp Real.measurable_log.neg)

private lemma measurable_rawCredibility (μ_E : Measure ℰ) [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (i j : Fin N) :
    Measurable (fun k : Fin N → C(ℰ, V) ↦
      rawCredibility μ_E penalty L (fun l ↦ (k l : ℰ → V)) i j) := by
  classical
  have hpen_term :
      Measurable (fun k : Fin N → C(ℰ, V) ↦
        (1 + if i = j then (0 : ℝ≥0∞) else penalty (k j : ℰ → V))⁻¹.toReal) := by
    have hbase : Measurable (fun k : Fin N → C(ℰ, V) ↦
        if i = j then (0 : ℝ≥0∞) else penalty (k j : ℰ → V)) := by
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        exact hpen.comp (measurable_pi_apply j)
    exact ENNReal.measurable_toReal.comp ((measurable_const.add hbase).inv)
  let F_pair : (Fin N → C(ℰ, V)) × ℰ → ℝ≥0∞ := fun p ↦
    if p.1 i p.2 = 0 then 0 else negLogENNReal (L p.2 (p.1 j p.2))
  have hF_meas : Measurable F_pair := by
    have hset : MeasurableSet {p : (Fin N → C(ℰ, V)) × ℰ | p.1 i p.2 = 0} :=
      (measurable_pi_eval_apply i) (measurableSet_singleton 0)
    have hval : Measurable (fun p : (Fin N → C(ℰ, V)) × ℰ ↦
        negLogENNReal (Function.uncurry L.toFun (p.2, p.1 j p.2))) :=
      measurable_negLogENNReal.comp (hL.comp (measurable_snd.prodMk (measurable_pi_eval_apply j)))
    exact Measurable.ite hset measurable_const hval
  have hI_meas : Measurable (fun k : Fin N → C(ℰ, V) ↦ ∫⁻ e, F_pair (k, e) ∂μ_E) :=
    hF_meas.lintegral_prod_right'
  have hexp_meas :
      Measurable (fun k : Fin N → C(ℰ, V) ↦
        (let I := ∫⁻ e in {e | k i e ≠ 0}, negLogENNReal (L e (k j e)) ∂μ_E
         if I = ⊤ then (0 : ℝ) else Real.exp (-I.toReal))) := by
    have hI_eq :
        (fun k : Fin N → C(ℰ, V) ↦
          if (∫⁻ e in {e | k i e ≠ 0}, negLogENNReal (L e (k j e)) ∂μ_E) = ⊤ then (0 : ℝ)
          else Real.exp
            (-(∫⁻ e in {e | k i e ≠ 0}, negLogENNReal (L e (k j e)) ∂μ_E).toReal)) =
          fun k ↦
            if (∫⁻ e, F_pair (k, e) ∂μ_E) = ⊤ then (0 : ℝ)
            else Real.exp (-(∫⁻ e, F_pair (k, e) ∂μ_E).toReal) := by
      ext k
      have hms : MeasurableSet {e : ℰ | k i e ≠ 0} :=
        ((k i).continuous.measurable (measurableSet_singleton 0)).compl
      have hval :
          (∫⁻ e in {e | k i e ≠ 0}, negLogENNReal (L e (k j e)) ∂μ_E) =
            ∫⁻ e, F_pair (k, e) ∂μ_E := by
        rw [← lintegral_indicator hms]
        refine lintegral_congr_ae (ae_of_all _ fun e ↦ ?_)
        by_cases he : k i e = 0 <;> simp [F_pair, he]
      rw [hval]
    change Measurable (fun k : Fin N → C(ℰ, V) ↦
      if (∫⁻ e in {e | k i e ≠ 0}, negLogENNReal (L e (k j e)) ∂μ_E) = ⊤ then (0 : ℝ)
      else Real.exp (-(∫⁻ e in {e | k i e ≠ 0}, negLogENNReal (L e (k j e)) ∂μ_E).toReal))
    rw [hI_eq]
    exact Measurable.ite (hI_meas (measurableSet_singleton ⊤)) measurable_const
      (Real.continuous_exp.measurable.comp (ENNReal.measurable_toReal.comp hI_meas).neg)
  simp_rw [rawCredibility_def]
  exact hpen_term.mul hexp_meas

private lemma measurable_socialLearningMatrix (μ_E : Measure ℰ) [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (c_min : ℝ) (i j : Fin N) :
    Measurable (fun k : Fin N → C(ℰ, V) ↦
      socialLearningMatrix Γ (credibilityMatrix μ_E penalty L (fun l ↦ (k l : ℰ → V)) c_min)
        i j) := by
  have hC : ∀ a b : Fin N, Measurable (fun k : Fin N → C(ℰ, V) ↦
      credibilityMatrix μ_E penalty L (fun l ↦ (k l : ℰ → V)) c_min a b) := fun a b ↦ by
    simp_rw [credibilityMatrix_apply]
    exact (measurable_rawCredibility μ_E penalty hpen L hL a b).max measurable_const
  have hs : Measurable (fun k : Fin N → C(ℰ, V) ↦
      ∑ l : Fin N, Γ i l *
        credibilityMatrix μ_E penalty L (fun r ↦ (k r : ℰ → V)) c_min i l) :=
    Finset.measurable_sum Finset.univ fun l _ ↦ (measurable_const.mul (hC i l))
  have hset : MeasurableSet {k : Fin N → C(ℰ, V) |
      ∑ l : Fin N, Γ i l *
        credibilityMatrix μ_E penalty L (fun r ↦ (k r : ℰ → V)) c_min i l = 0} :=
    hs (measurableSet_singleton 0)
  have hratio : Measurable (fun k : Fin N → C(ℰ, V) ↦
      Γ i j * credibilityMatrix μ_E penalty L (fun r ↦ (k r : ℰ → V)) c_min i j /
        ∑ l : Fin N, Γ i l *
          credibilityMatrix μ_E penalty L (fun r ↦ (k r : ℰ → V)) c_min i l) :=
    (measurable_const.mul (hC i j)).div hs
  simp_rw [socialLearningMatrix_apply]
  exact Measurable.ite hset measurable_const hratio

/-- Markov kernel sending a population continuous knowledge profile `k : Fin N → C(ℰ, V)` to
individual `i`'s social-learning probability measure `ρ_Λ^i` on `ℰ × V`. -/
noncomputable def socialLearningMeasureKernel
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (c_min : ℝ) (i : Fin N) :
    Kernel (Fin N → C(ℰ, V)) (ℰ × V) where
  toFun k :=
    let Λ := socialLearningMatrix Γ
      (credibilityMatrix μ_E penalty L (fun l ↦ (k l : ℰ → V)) c_min)
    socialLearningMeasure Λ ρ_E (fun l ↦ (k l : ℰ → V)) i
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heval :
        (fun k : Fin N → C(ℰ, V) ↦
          (let Λ := socialLearningMatrix Γ
            (credibilityMatrix μ_E penalty L (fun l ↦ (k l : ℰ → V)) c_min)
          socialLearningMeasure Λ ρ_E (fun l ↦ (k l : ℰ → V)) i) s) =
          fun k ↦ ∑ j : Fin N,
            ENNReal.ofReal (socialLearningMatrix Γ
              (credibilityMatrix μ_E penalty L (fun l ↦ (k l : ℰ → V)) c_min) i j) *
            (ρ_E.map fun e ↦ (e, (k j : ℰ → V) e)) s := by
      ext k
      dsimp only
      rw [socialLearningMeasure_def, sum_apply]
      simp [smul_apply, smul_eq_mul]
    rw [heval]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hΛ : Measurable (fun k : Fin N → C(ℰ, V) ↦ ENNReal.ofReal (socialLearningMatrix Γ
        (credibilityMatrix μ_E penalty L (fun l ↦ (k l : ℰ → V)) c_min) i j)) :=
      ENNReal.continuous_ofReal.measurable.comp
        (measurable_socialLearningMatrix μ_E penalty hpen L hL Γ c_min i j)
    have hmap : Measurable (fun k : Fin N → C(ℰ, V) ↦
        (ρ_E.map fun e ↦ (e, (k j : ℰ → V) e)) s) := by
      have heq : (fun k : Fin N → C(ℰ, V) ↦ (ρ_E.map fun e ↦ (e, (k j : ℰ → V) e)) s) =
          fun k ↦ ∫⁻ e, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (e, (k j : ℰ → V) e) ∂ρ_E := by
        ext k
        have hm : Measurable (fun e : ℰ ↦ (e, (k j : ℰ → V) e)) :=
          measurable_id.prodMk (k j).continuous.measurable
        rw [Measure.map_apply hm hs, ← lintegral_indicator_one (hm hs)]
        rfl
      rw [heq]
      have hint : Measurable (fun p : (Fin N → C(ℰ, V)) × ℰ ↦
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2, (p.1 j : ℰ → V) p.2)) :=
        (measurable_one.indicator hs).comp (measurable_snd.prodMk (measurable_pi_eval_apply j))
      exact hint.lintegral_prod_right'
    exact hΛ.mul hmap

lemma socialLearningMeasureKernel_apply
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (c_min : ℝ) (i : Fin N) (k : Fin N → C(ℰ, V)) :
    socialLearningMeasureKernel ρ_E μ_E penalty hpen L hL Γ c_min i k =
      socialLearningMeasure
        (socialLearningMatrix Γ (credibilityMatrix μ_E penalty L (fun l ↦ (k l : ℰ → V)) c_min))
        ρ_E (fun l ↦ (k l : ℰ → V)) i :=
  rfl

lemma isMarkovKernel_socialLearningMeasureKernel
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (hN : 0 < N) (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : ∀ a b, 0 ≤ Γ a b)
    (c_min : ℝ) (i : Fin N) :
    IsMarkovKernel (socialLearningMeasureKernel ρ_E μ_E penalty hpen L hL Γ c_min i) := by
  refine ⟨fun k ↦ ?_⟩
  rw [socialLearningMeasureKernel_apply]
  refine isProbabilityMeasure_socialLearningMeasure (socialLearningMatrix_mem_rowStochastic hN hΓ
    fun a b ↦ (rawCredibility_nonneg μ_E penalty L _ a b).trans (le_max_left _ _))
    (fun l ↦ (k l).continuous.measurable) i

/-- One-step Markov transition kernel on `Fin N → C(ℰ, V)` mapping a profile `k^t` to the joint
law of `k^{t+1} = (f_S(S_1^t), …, f_S(S_N^t))` where `S_i^t ~ (ρ_Λ^{i,t})^⊗m` independently
across individuals `i : Fin N`. -/
noncomputable def socialLearningStepKernel
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (c_min : ℝ) (m : ℕ) (f_S : (Fin m → ℰ × V) → C(ℰ, V)) (hf_S : Measurable f_S) :
    Kernel (Fin N → C(ℰ, V)) (Fin N → C(ℰ, V)) :=
  kernelPiFin fun i : Fin N ↦
    (Kernel.deterministic f_S hf_S) ∘ₖ
      (kernelPiFin fun _ : Fin m ↦
        socialLearningMeasureKernel ρ_E μ_E penalty hpen L hL Γ c_min i)

lemma isMarkovKernel_socialLearningStepKernel
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (hN : 0 < N) (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : ∀ a b, 0 ≤ Γ a b)
    (c_min : ℝ) (m : ℕ) (f_S : (Fin m → ℰ × V) → C(ℰ, V)) (hf_S : Measurable f_S) :
    IsMarkovKernel (socialLearningStepKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S) :=
  let _ : ∀ i : Fin N, IsMarkovKernel
      ((Kernel.deterministic f_S hf_S) ∘ₖ
        (kernelPiFin fun _ : Fin m ↦
          socialLearningMeasureKernel ρ_E μ_E penalty hpen L hL Γ c_min i)) :=
    fun i ↦
      let _ := isMarkovKernel_socialLearningMeasureKernel ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min i
      let _ := isMarkovKernel_kernelPiFin (fun _ : Fin m ↦
        socialLearningMeasureKernel ρ_E μ_E penalty hpen L hL Γ c_min i)
      inferInstance
  isMarkovKernel_kernelPiFin _

lemma socialLearningStepKernel_apply
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (hN : 0 < N) (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : ∀ a b, 0 ≤ Γ a b)
    (c_min : ℝ) (m : ℕ) (f_S : (Fin m → ℰ × V) → C(ℰ, V)) (hf_S : Measurable f_S)
    (k : Fin N → C(ℰ, V)) :
    socialLearningStepKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S k =
      Measure.pi fun i : Fin N ↦
        (Measure.pi fun _ : Fin m ↦
          socialLearningMeasure (socialLearningMatrix Γ
            (credibilityMatrix μ_E penalty L (fun l ↦ (k l : ℰ → V)) c_min))
            ρ_E (fun l ↦ (k l : ℰ → V)) i).map f_S := by
  let _ : ∀ i : Fin N, IsMarkovKernel
      (socialLearningMeasureKernel ρ_E μ_E penalty hpen L hL Γ c_min i) :=
    isMarkovKernel_socialLearningMeasureKernel ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min
  let _ : ∀ i : Fin N, IsMarkovKernel
      ((Kernel.deterministic f_S hf_S) ∘ₖ
        (kernelPiFin fun _ : Fin m ↦
          socialLearningMeasureKernel ρ_E μ_E penalty hpen L hL Γ c_min i)) :=
    fun i ↦
      let _ := isMarkovKernel_kernelPiFin (fun _ : Fin m ↦
        socialLearningMeasureKernel ρ_E μ_E penalty hpen L hL Γ c_min i)
      inferInstance
  rw [socialLearningStepKernel, kernelPiFin_apply]
  congr 1
  ext1 i
  have _ : IsMarkovKernel (kernelPiFin fun _ : Fin m ↦
      socialLearningMeasureKernel ρ_E μ_E penalty hpen L hL Γ c_min i) :=
    isMarkovKernel_kernelPiFin _
  rw [Kernel.deterministic_comp_eq_map, Kernel.map_apply _ hf_S, kernelPiFin_apply]
  simp_rw [socialLearningMeasureKernel_apply]

/-- History-lifted transition kernel from `Finset.Iic n → Fin N → C(ℰ, V)` to `Fin N → C(ℰ, V)`
depending only on the current state `h ⟨n, _⟩`. -/
noncomputable def socialLearningHistoryKernel
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (c_min : ℝ) (m : ℕ) (f_S : (Fin m → ℰ × V) → C(ℰ, V)) (hf_S : Measurable f_S) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, Fin N → C(ℰ, V)) (Fin N → C(ℰ, V)) :=
  (socialLearningStepKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S).comap
    (fun h : Π _ : Finset.Iic n, Fin N → C(ℰ, V) ↦ h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply _)

lemma socialLearningHistoryKernel_apply
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (c_min : ℝ) (m : ℕ) (f_S : (Fin m → ℰ × V) → C(ℰ, V)) (hf_S : Measurable f_S) (n : ℕ)
    (h : Π _ : Finset.Iic n, Fin N → C(ℰ, V)) :
    socialLearningHistoryKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S n h =
      socialLearningStepKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S
        (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩) :=
  Kernel.comap_apply _ _ _

lemma isMarkovKernel_socialLearningHistoryKernel
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (hN : 0 < N) (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : ∀ a b, 0 ≤ Γ a b)
    (c_min : ℝ) (m : ℕ) (f_S : (Fin m → ℰ × V) → C(ℰ, V)) (hf_S : Measurable f_S) (n : ℕ) :
    IsMarkovKernel
      (socialLearningHistoryKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S n) := by
  let _ :=
    isMarkovKernel_socialLearningStepKernel ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min m f_S hf_S
  rw [socialLearningHistoryKernel]
  infer_instance

/-- Ionescu–Tulcea trajectory probability measure on `ℕ → Fin N → C(ℰ, V)` for the stochastic
social learning dynamics (`τ = 0`) started deterministically at `k0`. -/
noncomputable def socialLearningTrajMeasure
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (hN : 0 < N) (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : ∀ a b, 0 ≤ Γ a b)
    (c_min : ℝ) (m : ℕ) (f_S : (Fin m → ℰ × V) → C(ℰ, V)) (hf_S : Measurable f_S)
    (k0 : Fin N → C(ℰ, V)) : Measure (ℕ → Fin N → C(ℰ, V)) :=
  let _ : ∀ n : ℕ, IsMarkovKernel
      (socialLearningHistoryKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S n) :=
    isMarkovKernel_socialLearningHistoryKernel ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min m f_S hf_S
  Kernel.trajMeasure (Measure.dirac k0)
    (socialLearningHistoryKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S)

lemma socialLearningTrajMeasure_def
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (hN : 0 < N) (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : ∀ a b, 0 ≤ Γ a b)
    (c_min : ℝ) (m : ℕ) (f_S : (Fin m → ℰ × V) → C(ℰ, V)) (hf_S : Measurable f_S)
    (k0 : Fin N → C(ℰ, V)) :
    socialLearningTrajMeasure ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min m f_S hf_S k0 =
      let _ : ∀ n : ℕ, IsMarkovKernel
          (socialLearningHistoryKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S n) :=
        isMarkovKernel_socialLearningHistoryKernel ρ_E μ_E penalty hpen L hL hN Γ hΓ
          c_min m f_S hf_S
      Kernel.trajMeasure (Measure.dirac k0)
        (socialLearningHistoryKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S) :=
  rfl

/-- The Ionescu–Tulcea trajectory measure `socialLearningTrajMeasure` is a probability measure. -/
instance instIsProbabilityMeasureSocialLearningTrajMeasure
    (ρ_E μ_E : Measure ℰ) [IsProbabilityMeasure ρ_E] [SFinite μ_E]
    (penalty : (ℰ → V) → ℝ≥0∞) (hpen : Measurable fun f : C(ℰ, V) ↦ penalty (f : ℰ → V))
    (L : LikelihoodLandscape ℰ V) (hL : Measurable (Function.uncurry L.toFun))
    {N : ℕ} (hN : 0 < N) (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : ∀ a b, 0 ≤ Γ a b)
    (c_min : ℝ) (m : ℕ) (f_S : (Fin m → ℰ × V) → C(ℰ, V)) (hf_S : Measurable f_S)
    (k0 : Fin N → C(ℰ, V)) :
    IsProbabilityMeasure
      (socialLearningTrajMeasure ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min m f_S hf_S k0) := by
  let _ : ∀ n : ℕ, IsMarkovKernel
      (socialLearningHistoryKernel ρ_E μ_E penalty hpen L hL Γ c_min m f_S hf_S n) :=
    isMarkovKernel_socialLearningHistoryKernel ρ_E μ_E penalty hpen L hL hN Γ hΓ c_min m f_S hf_S
  rw [socialLearningTrajMeasure_def]
  infer_instance

end ProcessKernels

end Papers.arxiv_1911_05482
