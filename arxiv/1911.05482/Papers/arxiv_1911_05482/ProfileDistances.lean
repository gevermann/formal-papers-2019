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

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_1911_05482.SocialLearningSpectrum

import Mathlib.Analysis.Convex.Combination

/-!
# Continuous Knowledge Profile Subspaces and `L^2(ρ_E)` Split Distances

This file formalizes the continuous profile action `profileAction`, the direct-sum invariant
subspaces `(C(ℰ, V))^N = ℳ ⊕ 𝒲`, the weighted and uniform `L^2(ρ_E)` split distances
`profileWeightedDist` and `profileDist`, the consensus manifold `sharedKnowledgeContSet` and its
distance `consensusDist`, the triangle inequalities, and explicit dimension-free norm equivalence
bounds with the product `L^2(ρ_E)` distance `profileL2Dist`.

## Main declarations

* `Papers.arxiv_1911_05482.sharedKnowledgeContSet`,
  `Papers.arxiv_1911_05482.profileAction`, `Papers.arxiv_1911_05482.funcConsensusSubspace`,
  `Papers.arxiv_1911_05482.funcDisagreementSubspace`,
  `Papers.arxiv_1911_05482.isCompl_funcConsensusSubspace_funcDisagreementSubspace`,
  `Papers.arxiv_1911_05482.funcConsensus_and_disagreement_invariant`: continuous consensus
  manifold `ℳ_ℱ` and `A`-invariant decomposition `(C(ℰ, V))^N = ℳ ⊕ 𝒲`.
* `Papers.arxiv_1911_05482.profileWeightedDist`, `Papers.arxiv_1911_05482.profileDist`,
  `Papers.arxiv_1911_05482.profileL2Dist`, `Papers.arxiv_1911_05482.profileOscillation`,
  `Papers.arxiv_1911_05482.consensusDist`: `L^2(ρ_E)` split distances, oscillation seminorm,
  and product `L^2(ρ_E)` distance `d_{ℱ^N_ρ}`.
* `Papers.arxiv_1911_05482.profileWeightedDist_triangle`,
  `Papers.arxiv_1911_05482.profileDist_triangle`,
  `Papers.arxiv_1911_05482.consensusDist_le_profileDist_add`,
  `Papers.arxiv_1911_05482.consensusDist_eq_profileOscillation`: metric triangle inequalities
  and exact identification `consensusDist ρ_E ℱ f = profileOscillation ρ_E f` on convex `ℱ`.
* `Papers.arxiv_1911_05482.profileDist_le_sqrt_five_mul_profileL2Dist`,
  `Papers.arxiv_1911_05482.profileL2Dist_le_sqrt_two_mul_profileDist`: explicit norm
  equivalence `d ≤ √5 d_{ℱ^N_ρ}` and `d_{ℱ^N_ρ} ≤ √(2 N) d`.

## Source correspondence

Corresponds to the function-space distances and norm equivalence used in Corollary 1, Corollary 2,
and Theorem 2 in Sections 3.3 and 3.5 of `arXiv:1911.05482v1`.

## Formalization notes

The disagreement term uses the pointwise oscillation seminorm `vecSpan` (matching Lemma 4) rather
than an unweighted Euclidean norm on `𝒲`, which can strictly expand under non-symmetric positive
row-stochastic matrices (counterexample in `Errata.lean`).
-/

@[expose] public section

open scoped ENNReal BigOperators Matrix Topology
open Filter MeasureTheory

namespace Papers.arxiv_1911_05482

/-! ### 5. Function-space `L^2(ρ_E)` distances and contraction (`cor:function`, `lemma:contr`) -/

section SharedKnowledgeCont

variable {ℰ V : Type*} [TopologicalSpace ℰ] [TopologicalSpace V]

/-- Consensus manifold `ℳ_ℱ = {(h, …, h) | h ∈ ℱ}` of shared continuous knowledge profiles in
`Fin N → C(ℰ, V)`. -/
def sharedKnowledgeContSet (ℱ : Set C(ℰ, V)) (N : ℕ) : Set (Fin N → C(ℰ, V)) :=
  {k | ∃ h ∈ ℱ, k = fun _ ↦ h}

lemma sharedKnowledgeContSet_def (ℱ : Set C(ℰ, V)) (N : ℕ) :
    sharedKnowledgeContSet ℱ N = {k | ∃ h ∈ ℱ, k = fun _ ↦ h} :=
  rfl

@[simp, grind =]
lemma mem_sharedKnowledgeContSet_iff (ℱ : Set C(ℰ, V)) (N : ℕ) (k : Fin N → C(ℰ, V)) :
    k ∈ sharedKnowledgeContSet ℱ N ↔ ∃ h ∈ ℱ, k = fun _ ↦ h :=
  Iff.rfl

lemma const_mem_sharedKnowledgeContSet {ℱ : Set C(ℰ, V)} {h : C(ℰ, V)} (hh : h ∈ ℱ) (N : ℕ) :
    (fun _ : Fin N ↦ h) ∈ sharedKnowledgeContSet ℱ N :=
  ⟨h, hh, rfl⟩

/-- Coercing `sharedKnowledgeContSet ℱ N` to `Fin N → ℰ → V` matches `sharedKnowledgeSet` on the
image of `ℱ`. -/
theorem coe_mem_sharedKnowledgeSet_iff {ℱ : Set C(ℰ, V)} {N : ℕ} {k : Fin N → C(ℰ, V)} :
    (fun i ↦ (k i : ℰ → V)) ∈ sharedKnowledgeSet ((fun h : C(ℰ, V) ↦ (h : ℰ → V)) '' ℱ) N ↔
      k ∈ sharedKnowledgeContSet ℱ N := by
  rw [mem_sharedKnowledgeSet_iff, mem_sharedKnowledgeContSet_iff]
  refine ⟨fun ⟨_, ⟨h, hh, rfl⟩, hk⟩ ↦ ⟨h, hh, funext fun i ↦ DFunLike.coe_injective
    (congrFun hk i)⟩, fun ⟨h, hh, hk⟩ ↦ ⟨h, ⟨h, hh, rfl⟩, hk ▸ rfl⟩⟩

end SharedKnowledgeCont

section FuncProfileAction

variable {ℰ V : Type*} [TopologicalSpace ℰ] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Matrix row-averaging action `(A f)_i = ∑ j, A i j • f j` on continuous knowledge profiles
`Fin N → C(ℰ, V)`. -/
def profileAction {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → C(ℰ, V)) :
    Fin N → C(ℰ, V) :=
  fun i ↦ ∑ j : Fin N, A i j • f j

lemma profileAction_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → C(ℰ, V)) :
    profileAction A f = fun i ↦ ∑ j : Fin N, A i j • f j :=
  rfl

@[simp, grind =]
lemma profileAction_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → C(ℰ, V))
    (i : Fin N) (e : ℰ) :
    profileAction A f i e = ∑ j : Fin N, A i j • f j e := by
  simp [profileAction_def]

lemma coe_profileAction {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (f : Fin N → C(ℰ, V)) :
    (fun i ↦ (profileAction A f i : ℰ → V)) = oneStepIdeal A (fun j ↦ (f j : ℰ → V)) := by
  ext i e
  simp [profileAction_apply, oneStepIdeal_apply]

lemma profileAction_mem_of_convex {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N)) {ℱ : Set C(ℰ, V)} (hℱ : Convex ℝ ℱ)
    {f : Fin N → C(ℰ, V)} (hf : ∀ j, f j ∈ ℱ) (i : Fin N) :
    profileAction A f i ∈ ℱ :=
  hℱ.sum_mem (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hsto)
    (Matrix.sum_row_of_mem_rowStochastic hsto i) (fun j _ ↦ hf j)

end FuncProfileAction

/-- Submodule `ℳ = {(h, …, h) | h ∈ C(ℰ, V)}` of constant continuous profiles. -/
def funcConsensusSubspace (ℰ V : Type*) [TopologicalSpace ℰ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (N : ℕ) : Submodule ℝ (Fin N → C(ℰ, V)) where
  carrier := {f | ∃ h : C(ℰ, V), f = fun _ ↦ h}
  add_mem' := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₁ + h₂, by ext i e; simp [hh₁, hh₂]⟩
  zero_mem' := ⟨0, rfl⟩
  smul_mem' c _ := fun ⟨h, hh⟩ ↦ ⟨c • h, by ext i e; simp [hh]⟩

section FuncSubspaces

variable {ℰ V : Type*} [TopologicalSpace ℰ] [NormedAddCommGroup V] [NormedSpace ℝ V]

@[simp, grind =]
lemma mem_funcConsensusSubspace_iff {N : ℕ} {f : Fin N → C(ℰ, V)} :
    f ∈ funcConsensusSubspace ℰ V N ↔ ∃ h : C(ℰ, V), f = fun _ ↦ h :=
  Iff.rfl

/-- Complementary disagreement submodule `𝒲 = {f | ∑ i, π i • f i = 0}` in `Fin N → C(ℰ, V)`. -/
def funcDisagreementSubspace {N : ℕ} (π : Fin N → ℝ) : Submodule ℝ (Fin N → C(ℰ, V)) where
  carrier := {f | ∑ i : Fin N, π i • f i = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, smul_add, Finset.sum_add_distrib] at ha hb ⊢
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c {f} hf := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply] at hf ⊢
    have hcomm : ∑ i : Fin N, π i • (c • f i) = c • ∑ i : Fin N, π i • f i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_comm (π i) c (f i)
    rw [hcomm, hf, smul_zero]

@[simp, grind =]
lemma mem_funcDisagreementSubspace_iff {N : ℕ} {π : Fin N → ℝ} {f : Fin N → C(ℰ, V)} :
    f ∈ funcDisagreementSubspace π ↔ ∑ i : Fin N, π i • f i = 0 :=
  Iff.rfl

/-- Projection `f_ℳ = fun _ ↦ ∑ i, π i • f i` onto `funcConsensusSubspace ℰ V N`. -/
def funcConsensusProj {N : ℕ} (π : Fin N → ℝ) (f : Fin N → C(ℰ, V)) : Fin N → C(ℰ, V) :=
  fun _ ↦ ∑ i : Fin N, π i • f i

lemma funcConsensusProj_def {N : ℕ} (π : Fin N → ℝ) (f : Fin N → C(ℰ, V)) :
    funcConsensusProj π f = fun _ ↦ ∑ i : Fin N, π i • f i :=
  rfl

/-- Complementary projection `f_𝒲 = f - funcConsensusProj π f` onto `funcDisagreementSubspace π`. -/
def funcDisagreementProj {N : ℕ} (π : Fin N → ℝ) (f : Fin N → C(ℰ, V)) : Fin N → C(ℰ, V) :=
  f - funcConsensusProj π f

lemma funcDisagreementProj_def {N : ℕ} (π : Fin N → ℝ) (f : Fin N → C(ℰ, V)) :
    funcDisagreementProj π f = f - funcConsensusProj π f :=
  rfl

lemma funcConsensusProj_mem {N : ℕ} (π : Fin N → ℝ) (f : Fin N → C(ℰ, V)) :
    funcConsensusProj π f ∈ funcConsensusSubspace ℰ V N :=
  ⟨∑ i : Fin N, π i • f i, rfl⟩

lemma funcDisagreementProj_mem {N : ℕ} {π : Fin N → ℝ} (hπ : ∑ i, π i = 1)
    (f : Fin N → C(ℰ, V)) : funcDisagreementProj π f ∈ funcDisagreementSubspace π := by
  rw [mem_funcDisagreementSubspace_iff, funcDisagreementProj_def, funcConsensusProj_def]
  simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hπ, one_smul,
    sub_self]

@[simp, grind =]
lemma funcConsensusProj_add_funcDisagreementProj {N : ℕ} (π : Fin N → ℝ) (f : Fin N → C(ℰ, V)) :
    funcConsensusProj π f + funcDisagreementProj π f = f :=
  add_sub_cancel _ _

/-- Direct-sum decomposition `(C(ℰ, V))^N = ℳ ⊕ 𝒲` (`cor:function` (1)) whenever `∑ i, π i = 1`. -/
theorem isCompl_funcConsensusSubspace_funcDisagreementSubspace {N : ℕ} {π : Fin N → ℝ}
    (hπ : ∑ i, π i = 1) :
    IsCompl (funcConsensusSubspace ℰ V N) (funcDisagreementSubspace (ℰ := ℰ) (V := V) π) := by
  refine IsCompl.of_eq ?_ ?_
  · ext f
    simp only [Submodule.mem_inf, mem_funcConsensusSubspace_iff, mem_funcDisagreementSubspace_iff,
      Submodule.mem_bot]
    refine ⟨fun ⟨⟨h, hf⟩, h0⟩ ↦ ?_, fun hf ↦ ⟨⟨0, hf⟩, by simp [hf]⟩⟩
    rw [hf, ← Finset.sum_smul, hπ, one_smul] at h0
    rw [hf, h0]
    rfl
  · ext f
    simp only [Submodule.mem_top, iff_true]
    rw [← funcConsensusProj_add_funcDisagreementProj π f]
    exact Submodule.add_mem_sup (funcConsensusProj_mem π f) (funcDisagreementProj_mem hπ f)

/-- Both `funcConsensusSubspace` and `funcDisagreementSubspace π` are invariant under
`profileAction A` when `A` is row-stochastic and `π ᵥ* A = π` (`cor:function` (1)). -/
theorem funcConsensus_and_disagreement_invariant {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hsto : A ∈ Matrix.rowStochastic ℝ (Fin N)) {π : Fin N → ℝ} (hπA : π ᵥ* A = π) :
    (∀ f ∈ funcConsensusSubspace ℰ V N, profileAction A f ∈ funcConsensusSubspace ℰ V N) ∧
      (∀ f ∈ funcDisagreementSubspace (ℰ := ℰ) (V := V) π,
        profileAction A f ∈ funcDisagreementSubspace (ℰ := ℰ) (V := V) π) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨h, rfl⟩
    refine ⟨h, funext fun i ↦ ContinuousMap.ext fun e ↦ ?_⟩
    rw [profileAction_apply, ← Finset.sum_smul,
      Matrix.sum_row_of_mem_rowStochastic hsto i, one_smul]
  · intro f hf
    rw [mem_funcDisagreementSubspace_iff] at hf ⊢
    calc
      ∑ i : Fin N, π i • profileAction A f i
        = ∑ i : Fin N, ∑ j : Fin N, (π i * A i j) • f j := by
            simp only [profileAction_def, Finset.smul_sum, smul_smul]
      _ = ∑ j : Fin N, (∑ i : Fin N, π i * A i j) • f j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul.symm
      _ = ∑ j : Fin N, (π ᵥ* A) j • f j := rfl
      _ = 0 := by rw [hπA, hf]

lemma funcConsensusProj_profileAction {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {π : Fin N → ℝ}
    (hπA : π ᵥ* A = π) (f : Fin N → C(ℰ, V)) :
    funcConsensusProj π (profileAction A f) = funcConsensusProj π f := by
  rw [funcConsensusProj_def, funcConsensusProj_def]
  refine funext fun _ ↦ ContinuousMap.ext fun e ↦ ?_
  calc
    (∑ i : Fin N, π i • profileAction A f i) e
      = ∑ i : Fin N, ∑ j : Fin N, (π i * A i j) • f j e := by
          simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
            Pi.smul_apply, profileAction_apply, Finset.smul_sum, smul_smul]
    _ = ∑ j : Fin N, (∑ i : Fin N, π i * A i j) • f j e := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul.symm
    _ = (∑ j : Fin N, π j • f j) e := by
          simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
            Pi.smul_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change (π ᵥ* A) j • f j e = π j • f j e
          rw [hπA]

end FuncSubspaces

section ProfileDistancesBasic

variable {ℰ V : Type*} [TopologicalSpace ℰ] [MeasurableSpace ℰ]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Weighted `L^2(ρ_E)` split distance `d_π(f, g)` combining the `π`-consensus difference norm and
the `vecSpan` disagreement seminorm (`cor:function` / `lemma:contr`). -/
noncomputable def profileWeightedDist (ρ_E : Measure ℰ) {N : ℕ} (π : Fin N → ℝ)
    (f g : Fin N → C(ℰ, V)) : ℝ :=
  Real.sqrt (∫ e, (‖∑ i : Fin N, π i • (f i e - g i e)‖ ^ 2 +
    vecSpan (fun i ↦ f i e - g i e) ^ 2) ∂ρ_E)

lemma profileWeightedDist_def (ρ_E : Measure ℰ) {N : ℕ} (π : Fin N → ℝ)
    (f g : Fin N → C(ℰ, V)) :
    profileWeightedDist ρ_E π f g =
      Real.sqrt (∫ e, (‖∑ i : Fin N, π i • (f i e - g i e)‖ ^ 2 +
        vecSpan (fun i ↦ f i e - g i e) ^ 2) ∂ρ_E) :=
  rfl

/-- Time-independent (`Λ`-independent) `L^2(ρ_E)` split distance `d(f, g)` on `Fin N → C(ℰ, V)`
using uniform consensus weights `(N : ℝ)⁻¹`. -/
noncomputable def profileDist (ρ_E : Measure ℰ) {N : ℕ} (f g : Fin N → C(ℰ, V)) : ℝ :=
  profileWeightedDist ρ_E (fun _ ↦ (N : ℝ)⁻¹) f g

lemma profileDist_def (ρ_E : Measure ℰ) {N : ℕ} (f g : Fin N → C(ℰ, V)) :
    profileDist ρ_E f g = profileWeightedDist ρ_E (fun _ ↦ (N : ℝ)⁻¹) f g :=
  rfl

/-- Product `L^2(ρ_E)` distance `d_{ℱ^N_ρ}(f, g) = √(∑ i, ∫ ‖f_i(e) - g_i(e)‖^2 dρ_E)`. -/
noncomputable def profileL2Dist (ρ_E : Measure ℰ) {N : ℕ} (f g : Fin N → C(ℰ, V)) : ℝ :=
  Real.sqrt (∑ i : Fin N, ∫ e, ‖f i e - g i e‖ ^ 2 ∂ρ_E)

omit [NormedSpace ℝ V] in
lemma profileL2Dist_def (ρ_E : Measure ℰ) {N : ℕ} (f g : Fin N → C(ℰ, V)) :
    profileL2Dist ρ_E f g = Real.sqrt (∑ i : Fin N, ∫ e, ‖f i e - g i e‖ ^ 2 ∂ρ_E) :=
  rfl

/-- `L^2(ρ_E)` oscillation seminorm `√(∫ vecSpan (e ↦ f · e)^2 dρ_E)`. -/
noncomputable def profileOscillation (ρ_E : Measure ℰ) {N : ℕ} (f : Fin N → C(ℰ, V)) : ℝ :=
  Real.sqrt (∫ e, vecSpan (fun i ↦ f i e) ^ 2 ∂ρ_E)

omit [NormedSpace ℝ V] in
lemma profileOscillation_def (ρ_E : Measure ℰ) {N : ℕ} (f : Fin N → C(ℰ, V)) :
    profileOscillation ρ_E f = Real.sqrt (∫ e, vecSpan (fun i ↦ f i e) ^ 2 ∂ρ_E) :=
  rfl

/-- Distance `d(f, ℳ_ℱ) = inf_{m ∈ ℳ_ℱ} d(f, m)` from a profile `f` to the shared knowledge
manifold `sharedKnowledgeContSet ℱ N`. -/
noncomputable def consensusDist (ρ_E : Measure ℰ) {N : ℕ} (ℱ : Set C(ℰ, V))
    (f : Fin N → C(ℰ, V)) : ℝ :=
  sInf (profileDist ρ_E f '' sharedKnowledgeContSet ℱ N)

lemma consensusDist_def (ρ_E : Measure ℰ) {N : ℕ} (ℱ : Set C(ℰ, V)) (f : Fin N → C(ℰ, V)) :
    consensusDist ρ_E ℱ f = sInf (profileDist ρ_E f '' sharedKnowledgeContSet ℱ N) :=
  rfl

lemma profileWeightedDist_nonneg (ρ_E : Measure ℰ) {N : ℕ} (π : Fin N → ℝ)
    (f g : Fin N → C(ℰ, V)) : 0 ≤ profileWeightedDist ρ_E π f g :=
  Real.sqrt_nonneg _

@[simp, grind =]
lemma profileWeightedDist_self (ρ_E : Measure ℰ) {N : ℕ} (π : Fin N → ℝ)
    (f : Fin N → C(ℰ, V)) : profileWeightedDist ρ_E π f f = 0 := by
  simp [profileWeightedDist_def, vecSpan_const]

lemma profileWeightedDist_comm (ρ_E : Measure ℰ) {N : ℕ} (π : Fin N → ℝ)
    (f g : Fin N → C(ℰ, V)) : profileWeightedDist ρ_E π f g = profileWeightedDist ρ_E π g f := by
  rw [profileWeightedDist_def, profileWeightedDist_def]
  congr 2
  ext e
  have h1 : (∑ i : Fin N, π i • (f i e - g i e)) = -(∑ i : Fin N, π i • (g i e - f i e)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_neg, neg_sub]
  have h2 : (fun i : Fin N ↦ f i e - g i e) = -(fun i : Fin N ↦ g i e - f i e) := by
    ext i; exact (neg_sub _ _).symm
  rw [h1, norm_neg, h2, vecSpan_neg]

lemma profileDist_nonneg (ρ_E : Measure ℰ) {N : ℕ} (f g : Fin N → C(ℰ, V)) :
    0 ≤ profileDist ρ_E f g :=
  profileWeightedDist_nonneg ρ_E _ f g

@[simp, grind =]
lemma profileDist_self (ρ_E : Measure ℰ) {N : ℕ} (f : Fin N → C(ℰ, V)) :
    profileDist ρ_E f f = 0 :=
  profileWeightedDist_self ρ_E _ f

lemma profileDist_comm (ρ_E : Measure ℰ) {N : ℕ} (f g : Fin N → C(ℰ, V)) :
    profileDist ρ_E f g = profileDist ρ_E g f :=
  profileWeightedDist_comm ρ_E _ f g

end ProfileDistancesBasic

section FunctionSpaceContraction

variable {ℰ V : Type*} [TopologicalSpace ℰ] [CompactSpace ℰ] [MeasurableSpace ℰ]
  [OpensMeasurableSpace ℰ] [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma integrable_of_continuous (ρ_E : Measure ℰ) [IsFiniteMeasure ρ_E] {φ : ℰ → ℝ}
    (hφ : Continuous φ) : Integrable φ ρ_E :=
  let φ_c : C(ℰ, ℝ) := ⟨φ, hφ⟩
  Integrable.of_bound hφ.aestronglyMeasurable ‖φ_c‖
    (Eventually.of_forall fun e ↦ φ_c.norm_coe_le_norm e)

private lemma sqrt_integral_add_le (ρ_E : Measure ℰ) [IsFiniteMeasure ρ_E] {φ ψ θ : ℰ → ℝ}
    (hφ_cont : Continuous φ) (hψ_cont : Continuous ψ) (hθ_cont : Continuous θ)
    (hφ_nn : ∀ e, 0 ≤ φ e) (hψ_nn : ∀ e, 0 ≤ ψ e) (hθ_nn : ∀ e, 0 ≤ θ e)
    (hle : ∀ e, θ e ≤ φ e + ψ e) :
    Real.sqrt (∫ e, θ e ^ 2 ∂ρ_E) ≤
      Real.sqrt (∫ e, φ e ^ 2 ∂ρ_E) + Real.sqrt (∫ e, ψ e ^ 2 ∂ρ_E) := by
  have hi_φ2 : Integrable (fun e ↦ φ e ^ 2) ρ_E := integrable_of_continuous ρ_E (hφ_cont.pow 2)
  have hi_ψ2 : Integrable (fun e ↦ ψ e ^ 2) ρ_E := integrable_of_continuous ρ_E (hψ_cont.pow 2)
  have hi_θ2 : Integrable (fun e ↦ θ e ^ 2) ρ_E := integrable_of_continuous ρ_E (hθ_cont.pow 2)
  have hi_φψ : Integrable (fun e ↦ φ e * ψ e) ρ_E :=
    integrable_of_continuous ρ_E (hφ_cont.mul hψ_cont)
  set A_val := ∫ e, φ e ^ 2 ∂ρ_E
  set B_val := ∫ e, ψ e ^ 2 ∂ρ_E
  set C_val := ∫ e, φ e * ψ e ∂ρ_E
  have hA_nn : 0 ≤ A_val := integral_nonneg fun e ↦ sq_nonneg (φ e)
  have hB_nn : 0 ≤ B_val := integral_nonneg fun e ↦ sq_nonneg (ψ e)
  have hC_nn : 0 ≤ C_val := integral_nonneg fun e ↦ mul_nonneg (hφ_nn e) (hψ_nn e)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A_val - 2 * t * C_val + B_val := fun t ↦ by
    have hpt : (fun e ↦ (t * φ e - ψ e) ^ 2) =
        fun e ↦ (t ^ 2 * φ e ^ 2 - 2 * t * (φ e * ψ e)) + ψ e ^ 2 := by ext e; ring
    have hint : 0 ≤ ∫ e, (t * φ e - ψ e) ^ 2 ∂ρ_E := integral_nonneg fun _ ↦ sq_nonneg _
    have hint_eq :
        ∫ e, (t * φ e - ψ e) ^ 2 ∂ρ_E = t ^ 2 * A_val - 2 * t * C_val + B_val := by
      calc
        ∫ e, (t * φ e - ψ e) ^ 2 ∂ρ_E
          = ∫ e, ((t ^ 2 * φ e ^ 2 - 2 * t * (φ e * ψ e)) + ψ e ^ 2) ∂ρ_E :=
              integral_congr_ae (ae_of_all _ fun e ↦ congrFun hpt e)
        _ = (∫ e, (t ^ 2 * φ e ^ 2 - 2 * t * (φ e * ψ e)) ∂ρ_E) + B_val :=
              integral_add ((hi_φ2.const_mul (t ^ 2)).sub (hi_φψ.const_mul (2 * t))) hi_ψ2
        _ = ((∫ e, t ^ 2 * φ e ^ 2 ∂ρ_E) - ∫ e, 2 * t * (φ e * ψ e) ∂ρ_E) + B_val := by
              rw [integral_sub (hi_φ2.const_mul (t ^ 2)) (hi_φψ.const_mul (2 * t))]
        _ = t ^ 2 * A_val - 2 * t * C_val + B_val := by
              rw [integral_const_mul, integral_const_mul]
    linarith
  have hCS : C_val ≤ Real.sqrt A_val * Real.sqrt B_val := by
    rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
    · by_contra! hC_gt
      have hC_pos : 0 < C_val := lt_of_le_of_lt (mul_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)) hC_gt
      have hq := hquad ((B_val + 1) / (2 * C_val))
      rw [← hA0, mul_zero, zero_sub] at hq
      have hsimp : 2 * ((B_val + 1) / (2 * C_val)) * C_val = B_val + 1 := by
        field_simp [hC_pos.ne']
      linarith
    · have hq := hquad (C_val / A_val)
      have hmul := mul_nonneg hA_pos.le hq
      have hsq_le : C_val ^ 2 ≤ A_val * B_val := by
        have hcalc : A_val * ((C_val / A_val) ^ 2 * A_val - 2 * (C_val / A_val) * C_val + B_val) =
            A_val * B_val - C_val ^ 2 := by
          field_simp [hA_pos.ne']
          ring
        linarith
      calc
        C_val = Real.sqrt (C_val ^ 2) := (Real.sqrt_sq hC_nn).symm
        _ ≤ Real.sqrt (A_val * B_val) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt A_val * Real.sqrt B_val := Real.sqrt_mul hA_nn B_val
  have hθ_le : ∫ e, θ e ^ 2 ∂ρ_E ≤ A_val + 2 * C_val + B_val := by
    have hmono : ∫ e, θ e ^ 2 ∂ρ_E ≤ ∫ e, (φ e + ψ e) ^ 2 ∂ρ_E :=
      integral_mono hi_θ2 (integrable_of_continuous ρ_E ((hφ_cont.add hψ_cont).pow 2)) fun e ↦
        pow_le_pow_left₀ (hθ_nn e) (hle e) 2
    have hexp : (fun e ↦ (φ e + ψ e) ^ 2) =
        fun e ↦ (φ e ^ 2 + 2 * (φ e * ψ e)) + ψ e ^ 2 := by ext e; ring
    have hexp_eq : ∫ e, (φ e + ψ e) ^ 2 ∂ρ_E = A_val + 2 * C_val + B_val := by
      calc
        ∫ e, (φ e + ψ e) ^ 2 ∂ρ_E
          = ∫ e, ((φ e ^ 2 + 2 * (φ e * ψ e)) + ψ e ^ 2) ∂ρ_E :=
              integral_congr_ae (ae_of_all _ fun e ↦ congrFun hexp e)
        _ = (∫ e, (φ e ^ 2 + 2 * (φ e * ψ e)) ∂ρ_E) + B_val :=
              integral_add (hi_φ2.add (hi_φψ.const_mul 2)) hi_ψ2
        _ = ((∫ e, φ e ^ 2 ∂ρ_E) + ∫ e, 2 * (φ e * ψ e) ∂ρ_E) + B_val := by
              rw [integral_add hi_φ2 (hi_φψ.const_mul 2)]
        _ = A_val + 2 * C_val + B_val := by rw [integral_const_mul]
    linarith
  have hrhs_nn : 0 ≤ Real.sqrt A_val + Real.sqrt B_val :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hrhs_nn]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∫ e, θ e ^ 2 ∂ρ_E ≤ A_val + 2 * C_val + B_val := hθ_le
    _ ≤ Real.sqrt A_val ^ 2 + 2 * (Real.sqrt A_val * Real.sqrt B_val) + Real.sqrt B_val ^ 2 := by
        rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
        linarith
    _ = (Real.sqrt A_val + Real.sqrt B_val) ^ 2 := by ring

/-- Triangle inequality for `profileWeightedDist ρ_E π` on any finite measure `ρ_E`. -/
theorem profileWeightedDist_triangle (ρ_E : Measure ℰ) [IsFiniteMeasure ρ_E] {N : ℕ}
    (π : Fin N → ℝ) (f g h : Fin N → C(ℰ, V)) :
    profileWeightedDist ρ_E π f h ≤
      profileWeightedDist ρ_E π f g + profileWeightedDist ρ_E π g h := by
  let ψ_pt (a b : Fin N → C(ℰ, V)) (e : ℰ) : ℝ :=
    Real.sqrt (‖∑ i : Fin N, π i • (a i e - b i e)‖ ^ 2 + vecSpan (fun i ↦ a i e - b i e) ^ 2)
  have hcont (a b : Fin N → C(ℰ, V)) : Continuous (ψ_pt a b) := by
    refine Real.continuous_sqrt.comp (Continuous.add ?_ ?_)
    · exact ((continuous_finsetSum _ fun i _ ↦
        ((a i).continuous.sub (b i).continuous).const_smul (π i)).norm).pow 2
    · exact (continuous_vecSpan.comp (continuous_pi fun i ↦
        (a i).continuous.sub (b i).continuous)).pow 2
  have hsq (a b : Fin N → C(ℰ, V)) :
      (fun e ↦ ψ_pt a b e ^ 2) = fun e ↦
        ‖∑ i : Fin N, π i • (a i e - b i e)‖ ^ 2 + vecSpan (fun i ↦ a i e - b i e) ^ 2 := by
    ext e
    exact Real.sq_sqrt (by positivity)
  have hpt : ∀ e : ℰ, ψ_pt f h e ≤ ψ_pt f g e + ψ_pt g h e := fun e ↦ by
    set a₁ := ‖∑ i : Fin N, π i • (f i e - g i e)‖
    set b₁ := vecSpan (fun i ↦ f i e - g i e)
    set a₂ := ‖∑ i : Fin N, π i • (g i e - h i e)‖
    set b₂ := vecSpan (fun i ↦ g i e - h i e)
    have ha : ‖∑ i : Fin N, π i • (f i e - h i e)‖ ≤ a₁ + a₂ := by
      have hsplit : (∑ i : Fin N, π i • (f i e - h i e)) =
          (∑ i : Fin N, π i • (f i e - g i e)) + (∑ i : Fin N, π i • (g i e - h i e)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_add, sub_add_sub_cancel]
      rw [hsplit]
      exact norm_add_le _ _
    have hb : vecSpan (fun i ↦ f i e - h i e) ≤ b₁ + b₂ := by
      have hsplit : (fun i : Fin N ↦ f i e - h i e) =
          (fun i : Fin N ↦ f i e - g i e) + (fun i : Fin N ↦ g i e - h i e) := by
        ext i; exact (sub_add_sub_cancel _ _ _).symm
      rw [hsplit]
      exact vecSpan_add_le _ _
    have ha₁ : 0 ≤ a₁ := norm_nonneg _
    have hb₁ : 0 ≤ b₁ := vecSpan_nonneg _
    have ha₂ : 0 ≤ a₂ := norm_nonneg _
    have hb₂ : 0 ≤ b₂ := vecSpan_nonneg _
    have hrhs_nn : 0 ≤ ψ_pt f g e + ψ_pt g h e :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hrhs_nn]
    refine Real.sqrt_le_sqrt ?_
    have hprod : a₁ * a₂ + b₁ * b₂ ≤ ψ_pt f g e * ψ_pt g h e := by
      have hnn : 0 ≤ a₁ * a₂ + b₁ * b₂ := by positivity
      rw [← Real.sqrt_sq hnn, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
    have hsum_sq : ‖∑ i : Fin N, π i • (f i e - h i e)‖ ^ 2 +
        vecSpan (fun i ↦ f i e - h i e) ^ 2 ≤ (a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha 2) (pow_le_pow_left₀ (vecSpan_nonneg _) hb 2)
    have hrhs_eq : (ψ_pt f g e + ψ_pt g h e) ^ 2 =
        (a₁ ^ 2 + b₁ ^ 2) + (a₂ ^ 2 + b₂ ^ 2) + 2 * (ψ_pt f g e * ψ_pt g h e) := by
      have hs1 : ψ_pt f g e ^ 2 = a₁ ^ 2 + b₁ ^ 2 := Real.sq_sqrt (by positivity)
      have hs2 : ψ_pt g h e ^ 2 = a₂ ^ 2 + b₂ ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    nlinarith
  have hmain := sqrt_integral_add_le ρ_E (hcont f g) (hcont g h) (hcont f h)
    (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _) hpt
  simpa only [hsq, profileWeightedDist_def] using hmain

/-- Triangle inequality for `profileDist ρ_E`. -/
theorem profileDist_triangle (ρ_E : Measure ℰ) [IsFiniteMeasure ρ_E] {N : ℕ}
    (f g h : Fin N → C(ℰ, V)) :
    profileDist ρ_E f h ≤ profileDist ρ_E f g + profileDist ρ_E g h :=
  profileWeightedDist_triangle ρ_E _ f g h

/-! #### Properties of `consensusDist` and norm equivalence with `profileL2Dist` -/

omit [CompactSpace ℰ] [OpensMeasurableSpace ℰ] in
lemma consensusDist_nonneg (ρ_E : Measure ℰ) {N : ℕ} (ℱ : Set C(ℰ, V)) (f : Fin N → C(ℰ, V)) :
    0 ≤ consensusDist ρ_E ℱ f :=
  Real.sInf_nonneg fun _ ⟨m, _, hr⟩ ↦ hr ▸ profileDist_nonneg ρ_E f m

omit [CompactSpace ℰ] [OpensMeasurableSpace ℰ] in
lemma consensusDist_le_profileDist (ρ_E : Measure ℰ) {N : ℕ} {ℱ : Set C(ℰ, V)}
    (f : Fin N → C(ℰ, V)) {m : Fin N → C(ℰ, V)} (hm : m ∈ sharedKnowledgeContSet ℱ N) :
    consensusDist ρ_E ℱ f ≤ profileDist ρ_E f m :=
  csInf_le ⟨0, fun _ ⟨g, _, hr⟩ ↦ hr ▸ profileDist_nonneg ρ_E f g⟩ ⟨m, hm, rfl⟩

omit [CompactSpace ℰ] [OpensMeasurableSpace ℰ] in
lemma consensusDist_eq_zero_of_mem (ρ_E : Measure ℰ) {N : ℕ} {ℱ : Set C(ℰ, V)}
    {m : Fin N → C(ℰ, V)} (hm : m ∈ sharedKnowledgeContSet ℱ N) :
    consensusDist ρ_E ℱ m = 0 :=
  le_antisymm ((consensusDist_le_profileDist ρ_E m hm).trans_eq (profileDist_self ρ_E m))
    (consensusDist_nonneg ρ_E ℱ m)

/-- Triangle inequality `d(f, ℳ_ℱ) ≤ d(f, g) + d(g, ℳ_ℱ)` for `consensusDist` whenever `ℱ` is
nonempty. -/
theorem consensusDist_le_profileDist_add (ρ_E : Measure ℰ) [IsFiniteMeasure ρ_E] {N : ℕ}
    {ℱ : Set C(ℰ, V)} (hℱ_ne : ℱ.Nonempty) (f g : Fin N → C(ℰ, V)) :
    consensusDist ρ_E ℱ f ≤ profileDist ρ_E f g + consensusDist ρ_E ℱ g := by
  obtain ⟨h₀, hh₀⟩ := hℱ_ne
  have hsub : consensusDist ρ_E ℱ f - profileDist ρ_E f g ≤ consensusDist ρ_E ℱ g := by
    refine le_csInf ⟨profileDist ρ_E g (fun _ ↦ h₀), fun _ ↦ h₀,
      const_mem_sharedKnowledgeContSet hh₀ N, rfl⟩ ?_
    rintro _ ⟨m, hm, rfl⟩
    linarith [consensusDist_le_profileDist ρ_E f hm, profileDist_triangle ρ_E f g m]
  linarith

/-- Whenever `0 < N`, `ℱ` is convex, and every `f i ∈ ℱ`, `consensusDist ρ_E ℱ f` equals
`profileOscillation ρ_E f` (attained at the uniform profile average `∑ i, N⁻¹ • f i ∈ ℱ`). -/
theorem consensusDist_eq_profileOscillation (ρ_E : Measure ℰ) [IsFiniteMeasure ρ_E]
    {N : ℕ} (hN : 0 < N) {ℱ : Set C(ℰ, V)} (hℱ_conv : Convex ℝ ℱ)
    {f : Fin N → C(ℰ, V)} (hf : ∀ i, f i ∈ ℱ) :
    consensusDist ρ_E ℱ f = profileOscillation ρ_E f := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set h_avg : C(ℰ, V) := ∑ i : Fin N, (N : ℝ)⁻¹ • f i
  have hh_avg : h_avg ∈ ℱ :=
    hℱ_conv.sum_mem (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg N))
      (by simp [nsmul_eq_mul, hN_ne]) fun i _ ↦ hf i
  refine le_antisymm ?_ ?_
  · refine (consensusDist_le_profileDist ρ_E f (const_mem_sharedKnowledgeContSet hh_avg N)).trans_eq
      ?_
    rw [profileDist_def, profileWeightedDist_def, profileOscillation_def]
    congr 2
    ext e
    have hmean0 : ∑ i : Fin N, (N : ℝ)⁻¹ • (f i e - h_avg e) = 0 := by
      simp only [h_avg, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
        Pi.smul_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hN_ne, one_smul,
        sub_self]
    rw [hmean0, norm_zero, sq, zero_mul, zero_add, vecSpan_sub_const]
  · refine le_csInf ⟨profileDist ρ_E f (fun _ ↦ h_avg), fun _ ↦ h_avg,
      const_mem_sharedKnowledgeContSet hh_avg N, rfl⟩ ?_
    rintro _ ⟨_, ⟨h, _, rfl⟩, rfl⟩
    rw [profileDist_def, profileWeightedDist_def, profileOscillation_def]
    refine Real.sqrt_le_sqrt (integral_mono
      (integrable_of_continuous ρ_E ((continuous_vecSpan.comp (continuous_pi fun i ↦
        (f i).continuous)).pow 2))
      (integrable_of_continuous ρ_E (Continuous.add
        (((continuous_finsetSum _ fun i _ ↦
          ((f i).continuous.sub h.continuous).const_smul (N : ℝ)⁻¹).norm).pow 2)
        ((continuous_vecSpan.comp (continuous_pi fun i ↦
          (f i).continuous.sub h.continuous)).pow 2))) fun e ↦ ?_)
    rw [vecSpan_sub_const]
    linarith [sq_nonneg ‖∑ i : Fin N, (N : ℝ)⁻¹ • (f i e - h e)‖]

/-- Explicit upper norm equivalence: for `0 < N` and any finite measure `ρ_E`,
`profileDist ρ_E f g ≤ √5 * profileL2Dist ρ_E f g`. -/
theorem profileDist_le_sqrt_five_mul_profileL2Dist (ρ_E : Measure ℰ) [IsFiniteMeasure ρ_E]
    {N : ℕ} (hN : 0 < N) (f g : Fin N → C(ℰ, V)) :
    profileDist ρ_E f g ≤ Real.sqrt 5 * profileL2Dist ρ_E f g := by
  rw [profileDist_def, profileWeightedDist_def, profileL2Dist_def, ← Real.sqrt_mul (by norm_num)]
  have hi_each : ∀ i : Fin N, Integrable (fun e ↦ ‖f i e - g i e‖ ^ 2) ρ_E := fun i ↦
    integrable_of_continuous ρ_E ((((f i).continuous.sub (g i).continuous).norm).pow 2)
  rw [← integral_finsetSum _ fun i _ ↦ hi_each i, ← integral_const_mul]
  refine Real.sqrt_le_sqrt (integral_mono
    (integrable_of_continuous ρ_E (Continuous.add
      (((continuous_finsetSum _ fun i _ ↦
        ((f i).continuous.sub (g i).continuous).const_smul (N : ℝ)⁻¹).norm).pow 2)
      ((continuous_vecSpan.comp (continuous_pi fun i ↦
        (f i).continuous.sub (g i).continuous)).pow 2)))
    ((integrable_finsetSum _ fun i _ ↦ hi_each i).const_mul 5) fun e ↦ ?_)
  set u : Fin N → V := fun i ↦ f i e - g i e
  set S2 : ℝ := ∑ i : Fin N, ‖u i‖ ^ 2
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcs_sum : (∑ i : Fin N, ‖u i‖) ^ 2 ≤ (N : ℝ) * S2 := by
    have hsq_diff : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (‖u i‖ - ‖u j‖) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ i : Fin N, ∑ j : Fin N, (‖u i‖ - ‖u j‖) ^ 2 =
        2 * ((N : ℝ) * S2 - (∑ i : Fin N, ‖u i‖) ^ 2) := by
      have hrow : ∀ i : Fin N, ∑ j : Fin N, (‖u i‖ - ‖u j‖) ^ 2 =
          (N : ℝ) * ‖u i‖ ^ 2 - 2 * ‖u i‖ * (∑ j : Fin N, ‖u j‖) + S2 := fun i ↦ by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        rfl
      simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      dsimp only [S2]
      ring
    linarith
  have hmean_sq : ‖∑ i : Fin N, (N : ℝ)⁻¹ • u i‖ ^ 2 ≤ S2 := by
    have hnorm : ‖∑ i : Fin N, (N : ℝ)⁻¹ • u i‖ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i‖ := by
      rw [← Finset.smul_sum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
    calc
      ‖∑ i : Fin N, (N : ℝ)⁻¹ • u i‖ ^ 2
        ≤ ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (N : ℝ)⁻¹ ^ 2 * (∑ i : Fin N, ‖u i‖) ^ 2 := mul_pow _ _ 2
      _ ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * S2) := mul_le_mul_of_nonneg_left hcs_sum (sq_nonneg _)
      _ = (N : ℝ)⁻¹ * S2 := by field_simp [hN_pos.ne']
      _ ≤ 1 * S2 := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hN1) hS2_nn
      _ = S2 := one_mul S2
  have hspan_le : vecSpan u ≤ 2 * Real.sqrt S2 :=
    (vecSpan_le_iff (by positivity)).mpr fun i j ↦ by
      have hpair : ‖u i - u j‖ ^ 2 ≤ 4 * S2 := by
        have hi : ‖u i‖ ^ 2 ≤ S2 :=
          Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖u k‖) (Finset.mem_univ i)
        have hj : ‖u j‖ ^ 2 ≤ S2 :=
          Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖u k‖) (Finset.mem_univ j)
        have htri : ‖u i - u j‖ ≤ ‖u i‖ + ‖u j‖ := norm_sub_le _ _
        have hsq : ‖u i - u j‖ ^ 2 ≤ (‖u i‖ + ‖u j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖u i‖ - ‖u j‖)]
      calc
        ‖u i - u j‖ = Real.sqrt (‖u i - u j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (4 * S2) := Real.sqrt_le_sqrt hpair
        _ = 2 * Real.sqrt S2 := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 from by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hspan_sq : vecSpan u ^ 2 ≤ 4 * S2 := by
    calc
      vecSpan u ^ 2 ≤ (2 * Real.sqrt S2) ^ 2 := pow_le_pow_left₀ (vecSpan_nonneg u) hspan_le 2
      _ = 4 * Real.sqrt S2 ^ 2 := by ring
      _ = 4 * S2 := by rw [Real.sq_sqrt hS2_nn]
  linarith

/-- Explicit lower norm equivalence: for `0 < N` and any finite measure `ρ_E`,
`profileL2Dist ρ_E f g ≤ √(2 * N) * profileDist ρ_E f g`. -/
theorem profileL2Dist_le_sqrt_two_mul_profileDist (ρ_E : Measure ℰ) [IsFiniteMeasure ρ_E]
    {N : ℕ} (hN : 0 < N) (f g : Fin N → C(ℰ, V)) :
    profileL2Dist ρ_E f g ≤ Real.sqrt (2 * (N : ℝ)) * profileDist ρ_E f g := by
  have hN_nn : 0 ≤ 2 * (N : ℝ) := by positivity
  rw [profileL2Dist_def, profileDist_def, profileWeightedDist_def, ← Real.sqrt_mul hN_nn]
  have hi_each : ∀ i : Fin N, Integrable (fun e ↦ ‖f i e - g i e‖ ^ 2) ρ_E := fun i ↦
    integrable_of_continuous ρ_E ((((f i).continuous.sub (g i).continuous).norm).pow 2)
  rw [← integral_finsetSum _ fun i _ ↦ hi_each i, ← integral_const_mul]
  refine Real.sqrt_le_sqrt (integral_mono
    (integrable_finsetSum _ fun i _ ↦ hi_each i)
    ((integrable_of_continuous ρ_E (Continuous.add
      (((continuous_finsetSum _ fun i _ ↦
        ((f i).continuous.sub (g i).continuous).const_smul (N : ℝ)⁻¹).norm).pow 2)
      ((continuous_vecSpan.comp (continuous_pi fun i ↦
        (f i).continuous.sub (g i).continuous)).pow 2))).const_mul (2 * (N : ℝ))) fun e ↦ ?_)
  set u : Fin N → V := fun i ↦ f i e - g i e
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpt : ∀ k : Fin N,
      ‖u k‖ ^ 2 ≤ 2 * (‖∑ i : Fin N, (N : ℝ)⁻¹ • u i‖ ^ 2 + vecSpan u ^ 2) := fun k ↦ by
    have hid : u k = (∑ i : Fin N, (N : ℝ)⁻¹ • u i) + (∑ i : Fin N, (N : ℝ)⁻¹ • (u k - u i)) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hN_ne, one_smul]
      abel
    have hrem : ‖∑ i : Fin N, (N : ℝ)⁻¹ • (u k - u i)‖ ≤ vecSpan u := by
      calc
        ‖∑ i : Fin N, (N : ℝ)⁻¹ • (u k - u i)‖
          ≤ ∑ i : Fin N, ‖(N : ℝ)⁻¹ • (u k - u i)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin N, (N : ℝ)⁻¹ * vecSpan u := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
            exact mul_le_mul_of_nonneg_left (norm_sub_le_vecSpan u k i) (inv_nonneg.mpr hN_pos.le)
        _ = vecSpan u := by
            simp [Finset.sum_const, nsmul_eq_mul]
            field_simp [hN_ne]
    have htri : ‖u k‖ ≤ ‖∑ i : Fin N, (N : ℝ)⁻¹ • u i‖ + vecSpan u := by
      calc
        ‖u k‖ ≤ ‖∑ i : Fin N, (N : ℝ)⁻¹ • u i‖ + ‖∑ i : Fin N, (N : ℝ)⁻¹ • (u k - u i)‖ := by
          nth_rw 1 [hid]
          exact norm_add_le _ _
        _ ≤ ‖∑ i : Fin N, (N : ℝ)⁻¹ • u i‖ + vecSpan u := add_le_add le_rfl hrem
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖∑ i : Fin N, (N : ℝ)⁻¹ • u i‖ - vecSpan u)]
  calc
    ∑ k : Fin N, ‖u k‖ ^ 2
      ≤ ∑ _k : Fin N, 2 * (‖∑ i : Fin N, (N : ℝ)⁻¹ • u i‖ ^ 2 + vecSpan u ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hpt k
    _ = 2 * (N : ℝ) * (‖∑ i : Fin N, (N : ℝ)⁻¹ • u i‖ ^ 2 + vecSpan u ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

end FunctionSpaceContraction

end Papers.arxiv_1911_05482
