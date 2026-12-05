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

public import Papers.arxiv_1911_05482.ProfileDistances
public import Papers.arxiv_1911_05482.VectorContraction

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Idealized Social Learning Contraction and Deterministic Consensus Convergence

This file formalizes the function-space contraction corollaries, the uniform one-step contraction
of the idealized social learning step `K_𝒯^{t+1} = Λ^t k^t` when `Γ > 0` and `0 < c_min`, and the
uniform and `L^2(ρ_E)` convergence of deterministic inhomogeneous and endogenous social learning
trajectories to a shared consensus knowledge function `fLim ∈ ℱ`.

## Main declarations

* `Papers.arxiv_1911_05482.profileOscillation_profileAction_le`,
  `Papers.arxiv_1911_05482.sInf_profileWeightedDist_funcConsensusSubspace`,
  `Papers.arxiv_1911_05482.primitive_stochastic_function_contraction`,
  `Papers.arxiv_1911_05482.profileWeightedDist_profileAction_consensusProj_le`,
  `Papers.arxiv_1911_05482.consensusDist_profileAction_le`: function-space contraction bounds
  for positive row-stochastic matrices.
* `Papers.arxiv_1911_05482.social_learning_one_step_contraction`,
  `Papers.arxiv_1911_05482.social_learning_consensusDist_contraction`: uniform one-step
  contraction of the idealized social learning step `K_𝒯^{t+1} = Λ^t k^t` when `Γ > 0` and
  `0 < c_min`.
* `Papers.arxiv_1911_05482.inhomogTrajectory`, `Papers.arxiv_1911_05482.idealizedProcess`,
  `Papers.arxiv_1911_05482.inhomogTrajectory_const_tendsto_initial_projection`,
  `Papers.arxiv_1911_05482.inhomogTrajectory_tendsto_shared_knowledge`,
  `Papers.arxiv_1911_05482.idealizedProcess_tendsto_shared_knowledge`: deterministic
  time-homogeneous and inhomogeneous consensus convergence to a shared consensus knowledge
  function `fLim ∈ ℱ`.

## Source correspondence

Corresponds to Corollary 1, Corollary 2, Theorem 1, and Corollary 3 at the end of Section 3.3 of
`arXiv:1911.05482v1`.

## Formalization notes

* In Corollary 1 (Section 3.3), `g_𝒲` on the right-hand side is a typo for `f_𝒲`.
* In Corollary 3 at the end of Section 3.3, when `Λ_t` varies with `t` via state-dependent
  credibility, the invariant complement `𝒲_t` shifts over time, so `K^t` converges to a shared
  consensus profile `(fLim, …, fLim) ∈ ℳ_ℱ` (`fLim ∈ ℱ`) that coincides with the initial
  projection `K^0_ℳ` in the time-homogeneous case (`Λ_t ≡ A`) but need not equal `K^0_ℳ` in
  general (counterexample in `Errata.lean`).
-/

@[expose] public section

open scoped ENNReal BigOperators Matrix Topology
open Filter MeasureTheory

namespace Papers.arxiv_1911_05482

section FunctionSpaceContraction

variable {ℰ V : Type*} [TopologicalSpace ℰ] [CompactSpace ℰ] [MeasurableSpace ℰ]
  [OpensMeasurableSpace ℰ] [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma integrable_of_continuous (ρ_E : Measure ℰ) [IsFiniteMeasure ρ_E] {φ : ℰ → ℝ}
    (hφ : Continuous φ) : Integrable φ ρ_E :=
  let φ_c : C(ℰ, ℝ) := ⟨φ, hφ⟩
  Integrable.of_bound hφ.aestronglyMeasurable ‖φ_c‖
    (Eventually.of_forall fun e ↦ φ_c.norm_coe_le_norm e)

/-- Pointwise contraction of `profileOscillation ρ_E` under `profileAction A` (`cor:function`). -/
theorem profileOscillation_profileAction_le (ρ_E : Measure ℰ) [IsFiniteMeasure ρ_E]
    {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℝ}
    (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N)) {m_A : ℝ} (hA_lo : ∀ i j, m_A ≤ A i j)
    (f : Fin N → C(ℰ, V)) :
    profileOscillation ρ_E (profileAction A f) ≤
      (1 - (N : ℝ) * m_A) * profileOscillation ρ_E f := by
  have hc_nn : 0 ≤ 1 - (N : ℝ) * m_A :=
    sub_nonneg.mpr (natCast_mul_le_one_of_mem_rowStochastic hN hsto hA_lo)
  rw [profileOscillation_def, profileOscillation_def, ← Real.sqrt_sq hc_nn,
    ← Real.sqrt_mul (sq_nonneg _), ← integral_const_mul]
  refine Real.sqrt_le_sqrt (integral_mono
    (integrable_of_continuous ρ_E ((continuous_vecSpan.comp (continuous_pi fun i ↦
      (profileAction A f i).continuous)).pow 2))
    ((integrable_of_continuous ρ_E ((continuous_vecSpan.comp (continuous_pi fun i ↦
      (f i).continuous)).pow 2)).const_mul _) fun e ↦ ?_)
  have hpt : vecSpan (fun i ↦ profileAction A f i e) ≤
      (1 - (N : ℝ) * m_A) * vecSpan (fun i ↦ f i e) := by
    simpa only [profileAction_apply] using vecSpan_sum_smul_le hN hsto hA_lo (fun i ↦ f i e)
  calc
    vecSpan (fun i ↦ profileAction A f i e) ^ 2
      ≤ ((1 - (N : ℝ) * m_A) * vecSpan (fun i ↦ f i e)) ^ 2 :=
        pow_le_pow_left₀ (vecSpan_nonneg _) hpt 2
    _ = (1 - (N : ℝ) * m_A) ^ 2 * vecSpan (fun i ↦ f i e) ^ 2 := mul_pow _ _ 2

/-- Distance from any profile `f` to `funcConsensusSubspace ℰ V N` under `profileWeightedDist ρ_E π`
(`∑ i, π i = 1`) equals `profileOscillation ρ_E f`. -/
theorem sInf_profileWeightedDist_funcConsensusSubspace (ρ_E : Measure ℰ) [IsFiniteMeasure ρ_E]
    {N : ℕ} {π : Fin N → ℝ} (hπ : ∑ i, π i = 1) (f : Fin N → C(ℰ, V)) :
    sInf (profileWeightedDist ρ_E π f '' (funcConsensusSubspace ℰ V N : Set (Fin N → C(ℰ, V)))) =
      profileOscillation ρ_E f := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, fun _ ⟨m, _, hr⟩ ↦ hr ▸ profileWeightedDist_nonneg ρ_E π f m⟩
      ⟨funcConsensusProj π f, funcConsensusProj_mem π f, ?_⟩
    rw [profileWeightedDist_def, profileOscillation_def]
    congr 2
    ext e
    have hmean0 : ∑ i : Fin N, π i • (f i e - funcConsensusProj π f i e) = 0 := by
      simp only [funcConsensusProj_def, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.coe_smul, Pi.smul_apply, smul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_smul, hπ, one_smul, sub_self]
    rw [hmean0, norm_zero, sq, zero_mul, zero_add]
    exact congrArg (· ^ 2) (vecSpan_sub_const (fun i ↦ f i e) ((∑ j : Fin N, π j • f j) e))
  · refine le_csInf ⟨profileWeightedDist ρ_E π f 0, 0, Submodule.zero_mem _, rfl⟩ ?_
    rintro _ ⟨m, ⟨h, rfl⟩, rfl⟩
    rw [profileWeightedDist_def, profileOscillation_def]
    refine Real.sqrt_le_sqrt (integral_mono
      (integrable_of_continuous ρ_E ((continuous_vecSpan.comp (continuous_pi fun i ↦
        (f i).continuous)).pow 2))
      (integrable_of_continuous ρ_E (Continuous.add
        (((continuous_finsetSum _ fun i _ ↦
          ((f i).continuous.sub h.continuous).const_smul (π i)).norm).pow 2)
        ((continuous_vecSpan.comp (continuous_pi fun i ↦
          (f i).continuous.sub h.continuous)).pow 2))) fun e ↦ ?_)
    have hspan : vecSpan (fun i ↦ f i e - h e) = vecSpan (fun i ↦ f i e) :=
      vecSpan_sub_const _ _
    rw [hspan]
    linarith [sq_nonneg ‖∑ i : Fin N, π i • (f i e - h e)‖]

/-- Complete statement of `cor:function`: for a row-stochastic matrix `A` on `Fin N` (`[NeZero N]`)
bounded below by `m_A > 0` with stationary distribution `π`, `(C(ℰ, V))^N = ℳ ⊕ 𝒲` is
`profileAction A`-invariant, and for all `f_ℳ ∈ ℳ` and `f_𝒲 ∈ 𝒲`:
(1) `d_π(f_𝒲, ℳ) = profileOscillation ρ_E f_𝒲`,
(2) `d_π(f_ℳ + f_𝒲, ℳ) = d_π(f_𝒲, ℳ)`,
(3) `d_π(profileAction A (f_ℳ + f_𝒲), ℳ) ≤ (1 - N * m_A) * d_π(f_ℳ + f_𝒲, ℳ)`. -/
theorem primitive_stochastic_function_contraction (ρ_E : Measure ℰ) [IsFiniteMeasure ρ_E]
    {N : ℕ} [NeZero N] {A : Matrix (Fin N) (Fin N) ℝ}
    (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N)) {m_A : ℝ} (hm : 0 < m_A)
    (hA_lo : ∀ i j, m_A ≤ A i j) :
    let hirr := (isPrimitive_of_pos_le hm hA_lo).isIrreducible
    let π := stationaryVec hsto hirr
    let d_set := fun f ↦
      sInf (profileWeightedDist ρ_E π f '' (funcConsensusSubspace ℰ V N : Set (Fin N → C(ℰ, V))))
    IsCompl (funcConsensusSubspace ℰ V N) (funcDisagreementSubspace (ℰ := ℰ) (V := V) π) ∧
      (∀ f ∈ funcConsensusSubspace ℰ V N, profileAction A f ∈ funcConsensusSubspace ℰ V N) ∧
      (∀ f ∈ funcDisagreementSubspace (ℰ := ℰ) (V := V) π,
        profileAction A f ∈ funcDisagreementSubspace (ℰ := ℰ) (V := V) π) ∧
      (∀ f_𝒲 ∈ funcDisagreementSubspace (ℰ := ℰ) (V := V) π,
        d_set f_𝒲 = profileOscillation ρ_E f_𝒲) ∧
      (∀ f_ℳ ∈ funcConsensusSubspace ℰ V N, ∀ f_𝒲 ∈ funcDisagreementSubspace (ℰ := ℰ) (V := V) π,
        d_set (f_ℳ + f_𝒲) = d_set f_𝒲 ∧
          d_set (profileAction A (f_ℳ + f_𝒲)) ≤ (1 - (N : ℝ) * m_A) * d_set (f_ℳ + f_𝒲)) := by
  have hN : 0 < N := NeZero.pos N
  set hirr := (isPrimitive_of_pos_le hm hA_lo).isIrreducible
  set π := stationaryVec hsto hirr
  obtain ⟨_, hπ_sum, hπA⟩ := stationaryVec_spec hsto hirr
  obtain ⟨hinv_M, hinv_W⟩ := funcConsensus_and_disagreement_invariant (ℰ := ℰ) (V := V) hsto hπA
  refine ⟨isCompl_funcConsensusSubspace_funcDisagreementSubspace hπ_sum, hinv_M, hinv_W, ?_, ?_⟩
  · intro f_𝒲 _
    dsimp only
    exact sInf_profileWeightedDist_funcConsensusSubspace ρ_E hπ_sum f_𝒲
  · intro f_ℳ ⟨h, hh⟩ f_𝒲 _
    dsimp only
    rw [sInf_profileWeightedDist_funcConsensusSubspace ρ_E hπ_sum,
      sInf_profileWeightedDist_funcConsensusSubspace ρ_E hπ_sum,
      sInf_profileWeightedDist_funcConsensusSubspace ρ_E hπ_sum]
    refine ⟨?_, profileOscillation_profileAction_le ρ_E hN hsto hA_lo (f_ℳ + f_𝒲)⟩
    rw [profileOscillation_def, profileOscillation_def]
    congr 2
    ext e
    have hadd : (fun i : Fin N ↦ (f_ℳ + f_𝒲) i e) = fun i ↦ f_𝒲 i e + h e := by
      ext i
      simp [hh, add_comm]
    rw [hadd, vecSpan_add_const]

/-- Corollary `lemma:contr`: for a row-stochastic `A` on `Fin N` (`[NeZero N]`) bounded below by
`m_A > 0` with stationary distribution `π` and consensus projection `f_ℳ = funcConsensusProj π f`,
`d_π(profileAction A f, f_ℳ) ≤ (1 - N * m_A) * d_π(f, f_ℳ)`. -/
theorem profileWeightedDist_profileAction_consensusProj_le (ρ_E : Measure ℰ) [IsFiniteMeasure ρ_E]
    {N : ℕ} [NeZero N] {A : Matrix (Fin N) (Fin N) ℝ}
    (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N)) {m_A : ℝ} (hm : 0 < m_A)
    (hA_lo : ∀ i j, m_A ≤ A i j) (f : Fin N → C(ℰ, V)) :
    let π := stationaryVec hsto (isPrimitive_of_pos_le hm hA_lo).isIrreducible
    profileWeightedDist ρ_E π (profileAction A f) (funcConsensusProj π f) ≤
      (1 - (N : ℝ) * m_A) * profileWeightedDist ρ_E π f (funcConsensusProj π f) := by
  have hN : 0 < N := NeZero.pos N
  set hirr := (isPrimitive_of_pos_le hm hA_lo).isIrreducible
  set π := stationaryVec hsto hirr
  obtain ⟨_, hπ_sum, hπA⟩ := stationaryVec_spec hsto hirr
  have hπ_sum' : ∑ i : Fin N, π i = 1 := hπ_sum
  have heq_osc : ∀ g : Fin N → C(ℰ, V),
      profileWeightedDist ρ_E π g (funcConsensusProj π g) = profileOscillation ρ_E g := fun g ↦ by
    rw [profileWeightedDist_def, profileOscillation_def]
    congr 2
    ext e
    have hmean0 : ∑ i : Fin N, π i • (g i e - funcConsensusProj π g i e) = 0 := by
      simp only [funcConsensusProj_def, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.coe_smul, Pi.smul_apply, smul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_smul, hπ_sum', one_smul, sub_self]
    rw [hmean0, norm_zero, sq, zero_mul, zero_add]
    exact congrArg (· ^ 2) (vecSpan_sub_const (fun i ↦ g i e) ((∑ j : Fin N, π j • g j) e))
  change profileWeightedDist ρ_E π (profileAction A f) (funcConsensusProj π f) ≤
    (1 - (N : ℝ) * m_A) * profileWeightedDist ρ_E π f (funcConsensusProj π f)
  rw [← funcConsensusProj_profileAction hπA f, heq_osc (profileAction A f),
    funcConsensusProj_profileAction hπA f, heq_osc f]
  exact profileOscillation_profileAction_le ρ_E hN hsto hA_lo f

/-- Contraction of `consensusDist` under `profileAction Λ` for any row-stochastic matrix `Λ`
bounded below by `m_Λ`, whenever `ℱ` is convex and `∀ i, f i ∈ ℱ`. -/
theorem consensusDist_profileAction_le (ρ_E : Measure ℰ) [IsFiniteMeasure ρ_E]
    {N : ℕ} (hN : 0 < N) {ℱ : Set C(ℰ, V)} (hℱ_conv : Convex ℝ ℱ)
    {Λ : Matrix (Fin N) (Fin N) ℝ} (hsto : Λ ∈ Matrix.rowStochastic ℝ (Fin N))
    {m_Λ : ℝ} (hΛ_lo : ∀ i j, m_Λ ≤ Λ i j) {f : Fin N → C(ℰ, V)} (hf : ∀ i, f i ∈ ℱ) :
    consensusDist ρ_E ℱ (profileAction Λ f) ≤ (1 - (N : ℝ) * m_Λ) * consensusDist ρ_E ℱ f := by
  rw [consensusDist_eq_profileOscillation ρ_E hN hℱ_conv
      (profileAction_mem_of_convex hsto hℱ_conv hf),
    consensusDist_eq_profileOscillation ρ_E hN hℱ_conv hf]
  exact profileOscillation_profileAction_le ρ_E hN hsto hΛ_lo f

/-! #### Theorem `thm:contractionK` and deterministic consensus convergence -/

/-- Theorem `thm:contractionK` (`d_{Λ^t}` form): if `[NeZero N]`, `Γ > 0`, and `0 < c_min`, there
exists `m_underline ∈ (0, 1]` (`m_underline = N * socialLearningLowerBound hN Γ c_min`)
independent of time `t` and profile sequence `k` such that at every step `t`, with
`Λ_t = socialLearningMatrix Γ (credibilityMatrix μ_E penalty L (k t) c_min)`, stationary vector
`π_t`, and `K_𝒯^{t+1} = profileAction Λ_t (k t)`,
`d_{π_t}(K_𝒯^{t+1}, k^t_ℳ) ≤ (1 - m_underline) * d_{π_t}(k^t, k^t_ℳ)`. -/
theorem social_learning_one_step_contraction (ρ_E : Measure ℰ) [IsFiniteMeasure ρ_E]
    (μ_E : Measure ℰ) (penalty : (ℰ → V) → ℝ≥0∞) (L : LikelihoodLandscape ℰ V)
    {N : ℕ} [NeZero N] {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ : ∀ i j, 0 < Γ i j)
    {c_min : ℝ} (hc_min : 0 < c_min) :
    ∃ m_underline ∈ Set.Ioc (0 : ℝ) 1,
      ∀ (k : ℕ → Fin N → C(ℰ, V)) (t : ℕ),
        let Λ_t := socialLearningMatrix Γ
          (credibilityMatrix μ_E penalty L (fun i ↦ (k t i : ℰ → V)) c_min)
        let hsto_t := socialLearningMatrix_mem_rowStochastic (NeZero.pos N)
          (fun i j ↦ (hΓ i j).le)
          (fun i j ↦ hc_min.le.trans
            (le_credibilityMatrix μ_E penalty L (fun l ↦ (k t l : ℰ → V)) c_min i j))
        let hirr_t := (isPrimitive_of_pos_le (socialLearningLowerBound_pos (NeZero.pos N) hΓ hc_min)
          (socialLearningLowerBound_le_socialLearningMatrix μ_E penalty L (NeZero.pos N) hΓ hc_min
            (fun l ↦ (k t l : ℰ → V)))).isIrreducible
        let π_t := stationaryVec hsto_t hirr_t
        profileWeightedDist ρ_E π_t (profileAction Λ_t (k t)) (funcConsensusProj π_t (k t)) ≤
          (1 - m_underline) * profileWeightedDist ρ_E π_t (k t) (funcConsensusProj π_t (k t)) := by
  have hN : 0 < N := NeZero.pos N
  have hm_pos := socialLearningLowerBound_pos hN hΓ hc_min
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨(N : ℝ) * socialLearningLowerBound hN Γ c_min,
    ⟨mul_pos hN_pos hm_pos, natCast_mul_socialLearningLowerBound_le_one hN hΓ hc_min⟩,
    fun k t ↦ ?_⟩
  exact profileWeightedDist_profileAction_consensusProj_le ρ_E
    (socialLearningMatrix_mem_rowStochastic hN (fun i j ↦ (hΓ i j).le)
      (fun i j ↦ hc_min.le.trans
        (le_credibilityMatrix μ_E penalty L (fun l ↦ (k t l : ℰ → V)) c_min i j)))
    hm_pos
    (socialLearningLowerBound_le_socialLearningMatrix μ_E penalty L hN hΓ hc_min
      (fun l ↦ (k t l : ℰ → V))) (k t)

/-- Fixed-metric `consensusDist` form of `thm:contractionK` (with uniform contraction factor
`α_* ∈ (0, 1)` ready for iteration in `th:main`): when `0 < N`, `Γ > 0`, `0 < c_min`, and `ℱ` is
convex, `consensusDist ρ_E ℱ (profileAction Λ_t k) ≤ α_* * consensusDist ρ_E ℱ k` for every
`k : Fin N → C(ℰ, V)` with `∀ i, k i ∈ ℱ`. -/
theorem social_learning_consensusDist_contraction (ρ_E : Measure ℰ) [IsFiniteMeasure ρ_E]
    (μ_E : Measure ℰ) (penalty : (ℰ → V) → ℝ≥0∞) (L : LikelihoodLandscape ℰ V)
    {N : ℕ} (hN : 0 < N) {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ : ∀ i j, 0 < Γ i j)
    {c_min : ℝ} (hc_min : 0 < c_min) {ℱ : Set C(ℰ, V)} (hℱ_conv : Convex ℝ ℱ) :
    ∃ α_star ∈ Set.Ioo (0 : ℝ) 1,
      ∀ k : Fin N → C(ℰ, V), (∀ i, k i ∈ ℱ) →
        let Λ := socialLearningMatrix Γ
          (credibilityMatrix μ_E penalty L (fun i ↦ (k i : ℰ → V)) c_min)
        consensusDist ρ_E ℱ (profileAction Λ k) ≤ α_star * consensusDist ρ_E ℱ k := by
  set mLam := socialLearningLowerBound hN Γ c_min
  have hm_pos : 0 < mLam := socialLearningLowerBound_pos hN hΓ hc_min
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set α_star : ℝ := max (1 - (N : ℝ) * mLam) (1 / 2)
  have hα_pos : 0 < α_star := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hα_lt : α_star < 1 := max_lt (sub_lt_self 1 (mul_pos hN_pos hm_pos)) (by norm_num)
  refine ⟨α_star, ⟨hα_pos, hα_lt⟩, fun k hk ↦ ?_⟩
  have hsto := socialLearningMatrix_mem_rowStochastic hN (fun i j ↦ (hΓ i j).le)
    (fun i j ↦ hc_min.le.trans
      (le_credibilityMatrix μ_E penalty L (fun l ↦ (k l : ℰ → V)) c_min i j))
  have hlo := socialLearningLowerBound_le_socialLearningMatrix μ_E penalty L hN hΓ hc_min
    (fun l ↦ (k l : ℰ → V))
  exact (consensusDist_profileAction_le ρ_E hN hℱ_conv hsto hlo hk).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (consensusDist_nonneg ρ_E ℱ k))

end FunctionSpaceContraction

section InhomogTrajectory

variable {ℰ V : Type*} [TopologicalSpace ℰ] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Inhomogeneous discrete-time trajectory `K 0 = k0`, `K (t + 1) = profileAction (Λ t) (K t)`. -/
def inhomogTrajectory {N : ℕ} (Λ : ℕ → Matrix (Fin N) (Fin N) ℝ) (k0 : Fin N → C(ℰ, V)) :
    ℕ → Fin N → C(ℰ, V)
  | 0 => k0
  | t + 1 => profileAction (Λ t) (inhomogTrajectory Λ k0 t)

@[simp, grind =]
lemma inhomogTrajectory_zero {N : ℕ} (Λ : ℕ → Matrix (Fin N) (Fin N) ℝ) (k0 : Fin N → C(ℰ, V)) :
    inhomogTrajectory Λ k0 0 = k0 :=
  rfl

@[simp, grind =]
lemma inhomogTrajectory_succ {N : ℕ} (Λ : ℕ → Matrix (Fin N) (Fin N) ℝ) (k0 : Fin N → C(ℰ, V))
    (t : ℕ) :
    inhomogTrajectory Λ k0 (t + 1) = profileAction (Λ t) (inhomogTrajectory Λ k0 t) :=
  rfl

end InhomogTrajectory

section IdealizedProcess

variable {ℰ V : Type*} [TopologicalSpace ℰ] [MeasurableSpace ℰ] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- Endogenous deterministic idealized social learning process `K 0 = k0`,
`K (t + 1) = profileAction (socialLearningMatrix Γ (credibilityMatrix … (K t) c_min)) (K t)`. -/
noncomputable def idealizedProcess (μ_E : Measure ℰ) (penalty : (ℰ → V) → ℝ≥0∞)
    (L : LikelihoodLandscape ℰ V) {N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (c_min : ℝ)
    (k0 : Fin N → C(ℰ, V)) : ℕ → Fin N → C(ℰ, V)
  | 0 => k0
  | t + 1 =>
      let K_t := idealizedProcess μ_E penalty L Γ c_min k0 t
      let Λ_t := socialLearningMatrix Γ
        (credibilityMatrix μ_E penalty L (fun l ↦ (K_t l : ℰ → V)) c_min)
      profileAction Λ_t K_t

@[simp, grind =]
lemma idealizedProcess_zero (μ_E : Measure ℰ) (penalty : (ℰ → V) → ℝ≥0∞)
    (L : LikelihoodLandscape ℰ V) {N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (c_min : ℝ)
    (k0 : Fin N → C(ℰ, V)) :
    idealizedProcess μ_E penalty L Γ c_min k0 0 = k0 :=
  rfl

@[simp, grind =]
lemma idealizedProcess_succ (μ_E : Measure ℰ) (penalty : (ℰ → V) → ℝ≥0∞)
    (L : LikelihoodLandscape ℰ V) {N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (c_min : ℝ)
    (k0 : Fin N → C(ℰ, V)) (t : ℕ) :
    idealizedProcess μ_E penalty L Γ c_min k0 (t + 1) =
      let K_t := idealizedProcess μ_E penalty L Γ c_min k0 t
      profileAction (socialLearningMatrix Γ
        (credibilityMatrix μ_E penalty L (fun l ↦ (K_t l : ℰ → V)) c_min)) K_t :=
  rfl

end IdealizedProcess

section DeterministicConsensus

variable {ℰ V : Type*} [TopologicalSpace ℰ] [CompactSpace ℰ] [MeasurableSpace ℰ]
  [OpensMeasurableSpace ℰ] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Time-homogeneous special case (`Λ t = A` for all `t`): `inhomogTrajectory (fun _ ↦ A) k0 t`
converges to `K^0_ℳ = funcConsensusProj π k0` in `profileWeightedDist ρ_E π`. -/
theorem inhomogTrajectory_const_tendsto_initial_projection (ρ_E : Measure ℰ) [IsFiniteMeasure ρ_E]
    {N : ℕ} [NeZero N] {A : Matrix (Fin N) (Fin N) ℝ}
    (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N)) {m_A : ℝ} (hm : 0 < m_A)
    (hA_lo : ∀ i j, m_A ≤ A i j) (k0 : Fin N → C(ℰ, V)) :
    let π := stationaryVec hsto (isPrimitive_of_pos_le hm hA_lo).isIrreducible
    Tendsto (fun t ↦ profileWeightedDist ρ_E π
      (inhomogTrajectory (fun _ ↦ A) k0 t) (funcConsensusProj π k0)) atTop (𝓝 0) := by
  have hN : 0 < N := NeZero.pos N
  set hirr := (isPrimitive_of_pos_le hm hA_lo).isIrreducible
  set π := stationaryVec hsto hirr
  obtain ⟨_, _, hπA⟩ := stationaryVec_spec hsto hirr
  set r : ℝ := max (1 - (N : ℝ) * m_A) (1 / 2)
  have hr_nn : 0 ≤ r := le_trans (by norm_num) (le_max_right _ _)
  have hr_lt : r < 1 :=
    max_lt (sub_lt_self 1 (mul_pos (Nat.cast_pos.mpr hN) hm)) (by norm_num)
  have hproj_inv : ∀ t : ℕ,
      funcConsensusProj π (inhomogTrajectory (fun _ ↦ A) k0 t) = funcConsensusProj π k0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [inhomogTrajectory_succ, funcConsensusProj_profileAction hπA, ih]
  have hbound : ∀ t : ℕ,
      profileWeightedDist ρ_E π (inhomogTrajectory (fun _ ↦ A) k0 t) (funcConsensusProj π k0) ≤
        r ^ t * profileWeightedDist ρ_E π k0 (funcConsensusProj π k0) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [inhomogTrajectory_succ, pow_succ', mul_assoc]
      nth_rw 1 [← hproj_inv t]
      calc
        profileWeightedDist ρ_E π
            (profileAction A (inhomogTrajectory (fun _ ↦ A) k0 t))
            (funcConsensusProj π (inhomogTrajectory (fun _ ↦ A) k0 t))
          ≤ (1 - (N : ℝ) * m_A) * profileWeightedDist ρ_E π
              (inhomogTrajectory (fun _ ↦ A) k0 t)
              (funcConsensusProj π (inhomogTrajectory (fun _ ↦ A) k0 t)) :=
            profileWeightedDist_profileAction_consensusProj_le ρ_E hsto hm hA_lo _
        _ ≤ r * profileWeightedDist ρ_E π
              (inhomogTrajectory (fun _ ↦ A) k0 t)
              (funcConsensusProj π (inhomogTrajectory (fun _ ↦ A) k0 t)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (profileWeightedDist_nonneg _ _ _ _)
        _ ≤ r * (r ^ t * profileWeightedDist ρ_E π k0 (funcConsensusProj π k0)) := by
            rw [hproj_inv t]
            exact mul_le_mul_of_nonneg_left ih hr_nn
  refine squeeze_zero (fun t ↦ profileWeightedDist_nonneg _ _ _ _) hbound ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const
    (profileWeightedDist ρ_E π k0 (funcConsensusProj π k0))

/-- General inhomogeneous consensus theorem: for any sequence `Λ : ℕ → Matrix (Fin N) (Fin N) ℝ`
(`0 < N`) of row-stochastic matrices uniformly bounded below by `m_λ > 0` and any complete target
space `V`, `inhomogTrajectory Λ k0` converges both uniformly in `C(ℰ, V)` (for every agent `i`) and
in `profileDist ρ_E` to a single shared consensus function `f_∞ : C(ℰ, V)` (lying in `ℱ` whenever
`ℱ` is closed and convex and `∀ i, k0 i ∈ ℱ`). -/
theorem inhomogTrajectory_tendsto_shared_knowledge [CompleteSpace V]
    (ρ_E : Measure ℰ) [IsFiniteMeasure ρ_E] {N : ℕ} (hN : 0 < N)
    {Λ : ℕ → Matrix (Fin N) (Fin N) ℝ} (hsto : ∀ t, Λ t ∈ Matrix.rowStochastic ℝ (Fin N))
    {mLam : ℝ} (hm : 0 < mLam) (hΛ_lo : ∀ t i j, mLam ≤ Λ t i j)
    {ℱ : Set C(ℰ, V)} (hℱ_closed : IsClosed ℱ) (hℱ_conv : Convex ℝ ℱ)
    {k0 : Fin N → C(ℰ, V)} (hk0 : ∀ i, k0 i ∈ ℱ) :
    ∃ fLim ∈ ℱ,
      (∀ i : Fin N, Tendsto (fun t ↦ inhomogTrajectory Λ k0 t i) atTop (𝓝 fLim)) ∧
      Tendsto (fun t ↦ profileDist ρ_E (inhomogTrajectory Λ k0 t) (fun _ ↦ fLim)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ consensusDist ρ_E ℱ (inhomogTrajectory Λ k0 t)) atTop (𝓝 0) := by
  set K := inhomogTrajectory Λ k0
  have hK_mem : ∀ t i, K t i ∈ ℱ := by
    intro t
    induction t with
    | zero => exact hk0
    | succ t ih => exact profileAction_mem_of_convex (hsto t) hℱ_conv ih
  set r : ℝ := max (1 - (N : ℝ) * mLam) (1 / 2)
  have hr_nn : 0 ≤ r := le_trans (by norm_num) (le_max_right _ _)
  have hr_lt : r < 1 :=
    max_lt (sub_lt_self 1 (mul_pos (Nat.cast_pos.mpr hN) hm)) (by norm_num)
  set B₀ : ℝ := 2 * ∑ i : Fin N, ‖k0 i‖
  have hB₀_nn : 0 ≤ B₀ := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
  have hspan0 : ∀ e : ℰ, vecSpan (fun i ↦ k0 i e) ≤ B₀ := fun e ↦
    (vecSpan_le_iff hB₀_nn).mpr fun i j ↦ by
      have hi : ‖k0 i e‖ ≤ ∑ l : Fin N, ‖k0 l‖ :=
        ((k0 i).norm_coe_le_norm e).trans
          (Finset.single_le_sum (fun l _ ↦ norm_nonneg (k0 l)) (Finset.mem_univ i))
      have hj : ‖k0 j e‖ ≤ ∑ l : Fin N, ‖k0 l‖ :=
        ((k0 j).norm_coe_le_norm e).trans
          (Finset.single_le_sum (fun l _ ↦ norm_nonneg (k0 l)) (Finset.mem_univ j))
      calc
        ‖k0 i e - k0 j e‖ ≤ ‖k0 i e‖ + ‖k0 j e‖ := norm_sub_le _ _
        _ ≤ B₀ := by dsimp [B₀]; linarith
  have hspan_t : ∀ (t : ℕ) (e : ℰ), vecSpan (fun i ↦ K t i e) ≤ B₀ * r ^ t := by
    intro t
    induction t with
    | zero => intro e; simpa [K] using hspan0 e
    | succ t ih =>
      intro e
      calc
        vecSpan (fun i ↦ K (t + 1) i e)
          = vecSpan (fun i ↦ ∑ j : Fin N, Λ t i j • K t j e) := by
              simp [K, inhomogTrajectory_succ]
        _ ≤ (1 - (N : ℝ) * mLam) * vecSpan (fun i ↦ K t i e) :=
              vecSpan_sum_smul_le hN (hsto t) (hΛ_lo t) _
        _ ≤ r * vecSpan (fun i ↦ K t i e) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (vecSpan_nonneg _)
        _ ≤ r * (B₀ * r ^ t) := mul_le_mul_of_nonneg_left (ih e) hr_nn
        _ = B₀ * r ^ (t + 1) := by rw [pow_succ]; ring
  have hstep_dist : ∀ (i : Fin N) (t : ℕ), dist (K t i) (K (t + 1) i) ≤ B₀ * r ^ t := by
    intro i t
    rw [dist_comm, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (mul_nonneg hB₀_nn (pow_nonneg hr_nn t))).mpr fun e ↦ ?_
    have hdiff : (K (t + 1) i - K t i) e =
        ∑ j : Fin N, Λ t i j • (K t j e - K t i e) := by
      simp only [ContinuousMap.sub_apply, K, inhomogTrajectory_succ, profileAction_apply,
        smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        Matrix.sum_row_of_mem_rowStochastic (hsto t) i, one_smul]
    rw [hdiff]
    calc
      ‖∑ j : Fin N, Λ t i j • (K t j e - K t i e)‖
        ≤ ∑ j : Fin N, ‖Λ t i j • (K t j e - K t i e)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin N, Λ t i j * vecSpan (fun l ↦ K t l e) := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (Matrix.nonneg_of_mem_rowStochastic (hsto t))]
          exact mul_le_mul_of_nonneg_left (norm_sub_le_vecSpan (fun l ↦ K t l e) j i)
            (Matrix.nonneg_of_mem_rowStochastic (hsto t))
      _ = vecSpan (fun l ↦ K t l e) := by
          rw [← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic (hsto t) i, one_mul]
      _ ≤ B₀ * r ^ t := hspan_t t e
  let i₀ : Fin N := ⟨0, hN⟩
  have hcauchy₀ : CauchySeq (fun t ↦ K t i₀) :=
    cauchySeq_of_summable_dist
      (Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (hstep_dist i₀)
        ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left B₀))
  obtain ⟨fLim, hf_lim₀⟩ := cauchySeq_tendsto_of_complete hcauchy₀
  have hf_mem : fLim ∈ ℱ :=
    hℱ_closed.mem_of_tendsto hf_lim₀ (Eventually.of_forall fun t ↦ hK_mem t i₀)
  have hf_lim : ∀ i : Fin N, Tendsto (fun t ↦ K t i) atTop (𝓝 fLim) := fun i ↦ by
    have hdiff_zero : Tendsto (fun t ↦ ‖K t i - K t i₀‖) atTop (𝓝 0) := by
      have hle : ∀ t : ℕ, ‖K t i - K t i₀‖ ≤ B₀ * r ^ t := fun t ↦
        (ContinuousMap.norm_le _ (mul_nonneg hB₀_nn (pow_nonneg hr_nn t))).mpr fun e ↦
          (norm_sub_le_vecSpan (fun l ↦ K t l e) i i₀).trans (hspan_t t e)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hle
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul B₀)
    have hsub_zero : Tendsto (fun t ↦ K t i - K t i₀) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_zero
    have hsum := hsub_zero.add hf_lim₀
    simpa only [sub_add_cancel, zero_add] using hsum
  have hdist_lim : Tendsto (fun t ↦ profileDist ρ_E (K t) (fun _ ↦ fLim)) atTop (𝓝 0) := by
    refine squeeze_zero (fun t ↦ profileDist_nonneg ρ_E (K t) _)
      (fun t ↦ profileDist_le_sqrt_five_mul_profileL2Dist ρ_E hN (K t) (fun _ ↦ fLim)) ?_
    have h_each : ∀ i : Fin N,
        Tendsto (fun t ↦ ∫ e, ‖K t i e - fLim e‖ ^ 2 ∂ρ_E) atTop (𝓝 0) := fun i ↦ by
      have hle : ∀ t : ℕ, ∫ e, ‖K t i e - fLim e‖ ^ 2 ∂ρ_E ≤
          ρ_E.real Set.univ * ‖K t i - fLim‖ ^ 2 := fun t ↦ by
        calc
          ∫ e, ‖K t i e - fLim e‖ ^ 2 ∂ρ_E
            ≤ ∫ _e, ‖K t i - fLim‖ ^ 2 ∂ρ_E :=
              integral_mono
                (integrable_of_continuous ρ_E
                  ((((K t i).continuous.sub fLim.continuous).norm).pow 2))
                (integrable_const _) fun e ↦
                  pow_le_pow_left₀ (norm_nonneg _) ((K t i - fLim).norm_coe_le_norm e) 2
          _ = ρ_E.real Set.univ * ‖K t i - fLim‖ ^ 2 := by
              rw [integral_const, smul_eq_mul]
      have hnorm0 : Tendsto (fun t ↦ ‖K t i - fLim‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp
          (by simpa using (hf_lim i).sub (tendsto_const_nhds (x := fLim)))
      exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hle
        (by simpa using (hnorm0.pow 2).const_mul (ρ_E.real Set.univ))
    have hl2_sq :
        Tendsto (fun t ↦ ∑ i : Fin N, ∫ e, ‖K t i e - fLim e‖ ^ 2 ∂ρ_E) atTop (𝓝 0) := by
      have hsum : ∀ s : Finset (Fin N),
          Tendsto (fun t ↦ ∑ i ∈ s, ∫ e, ‖K t i e - fLim e‖ ^ 2 ∂ρ_E) atTop (𝓝 0) := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s his ih =>
          simp only [Finset.sum_insert his]
          simpa only [zero_add] using (h_each i).add ih
      exact hsum Finset.univ
    have hl2 : Tendsto (fun t ↦ profileL2Dist ρ_E (K t) (fun _ ↦ fLim)) atTop (𝓝 0) := by
      change Tendsto (fun t ↦ Real.sqrt (∑ i : Fin N, ∫ e, ‖K t i e - fLim e‖ ^ 2 ∂ρ_E))
        atTop (𝓝 0)
      rw [← Real.sqrt_zero]
      exact Real.continuous_sqrt.continuousAt.tendsto.comp hl2_sq
    simpa using hl2.const_mul (Real.sqrt 5)
  have hcons_lim : Tendsto (fun t ↦ consensusDist ρ_E ℱ (K t)) atTop (𝓝 0) :=
    squeeze_zero (fun t ↦ consensusDist_nonneg ρ_E ℱ (K t))
      (fun t ↦ consensusDist_le_profileDist ρ_E (K t) (const_mem_sharedKnowledgeContSet hf_mem N))
      hdist_lim
  exact ⟨fLim, hf_mem, hf_lim, hdist_lim, hcons_lim⟩

/-- Repaired deterministic convergence corollary for `idealizedProcess` (`K^{t+1} = Λ_t K^t`):
under `0 < N`, `Γ > 0`, `0 < c_min`, and closed convex `ℱ ⊆ C(ℰ, V)` (`CompleteSpace V`), starting
from any `k0 : Fin N → C(ℰ, V)` with `∀ i, k0 i ∈ ℱ`, `idealizedProcess` converges uniformly in
`C(ℰ, V)` and in `profileDist ρ_E` to a shared consensus knowledge function `f_∞ ∈ ℱ` (so
`consensusDist ρ_E ℱ (K t) → 0`). -/
theorem idealizedProcess_tendsto_shared_knowledge [CompleteSpace V]
    (ρ_E : Measure ℰ) [IsFiniteMeasure ρ_E]
    (μ_E : Measure ℰ) (penalty : (ℰ → V) → ℝ≥0∞) (L : LikelihoodLandscape ℰ V)
    {N : ℕ} (hN : 0 < N) {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ : ∀ i j, 0 < Γ i j)
    {c_min : ℝ} (hc_min : 0 < c_min) {ℱ : Set C(ℰ, V)} (hℱ_closed : IsClosed ℱ)
    (hℱ_conv : Convex ℝ ℱ) {k0 : Fin N → C(ℰ, V)} (hk0 : ∀ i, k0 i ∈ ℱ) :
    ∃ fLim ∈ ℱ,
      (∀ i : Fin N,
        Tendsto (fun t ↦ idealizedProcess μ_E penalty L Γ c_min k0 t i) atTop (𝓝 fLim)) ∧
      Tendsto (fun t ↦ profileDist ρ_E
        (idealizedProcess μ_E penalty L Γ c_min k0 t) (fun _ ↦ fLim)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ consensusDist ρ_E ℱ
        (idealizedProcess μ_E penalty L Γ c_min k0 t)) atTop (𝓝 0) := by
  let K := idealizedProcess μ_E penalty L Γ c_min k0
  let Λ : ℕ → Matrix (Fin N) (Fin N) ℝ := fun t ↦
    socialLearningMatrix Γ (credibilityMatrix μ_E penalty L (fun l ↦ (K t l : ℰ → V)) c_min)
  have heq : inhomogTrajectory Λ k0 = K := by
    ext t i e
    induction t generalizing i e with
    | zero => rfl
    | succ t ih =>
      have hfun : inhomogTrajectory Λ k0 t = K t := by ext j x; exact ih j x
      rw [inhomogTrajectory_succ, hfun]
      rfl
  have hsto : ∀ t, Λ t ∈ Matrix.rowStochastic ℝ (Fin N) := fun t ↦
    socialLearningMatrix_mem_rowStochastic hN (fun i j ↦ (hΓ i j).le)
      (fun i j ↦ hc_min.le.trans
        (le_credibilityMatrix μ_E penalty L (fun l ↦ (K t l : ℰ → V)) c_min i j))
  have hm : 0 < socialLearningLowerBound hN Γ c_min := socialLearningLowerBound_pos hN hΓ hc_min
  have hlo : ∀ t i j, socialLearningLowerBound hN Γ c_min ≤ Λ t i j := fun t ↦
    socialLearningLowerBound_le_socialLearningMatrix μ_E penalty L hN hΓ hc_min
      (fun l ↦ (K t l : ℰ → V))
  simpa only [heq] using
    inhomogTrajectory_tendsto_shared_knowledge ρ_E hN hsto hm hlo hℱ_closed hℱ_conv hk0

end DeterministicConsensus

end Papers.arxiv_1911_05482
