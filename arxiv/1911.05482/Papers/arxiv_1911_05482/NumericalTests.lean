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

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_1911_05482.Model

/-!
# Analytical Properties of the Numerical Benchmark Scenarios

This module formalizes the mathematical objects, benchmark setups, and exact analytical statements
underlying the four numerical scenarios of the cultural evolution model:

1. **Self-inertia benchmark**: the box `boundedBoxFunctions n R` of `[-R, R]`-valued continuous
   maps on `Fin n` (its convexity, nonemptiness, and compactness, together with the concrete
   knowledge setting `test1KnowledgeSetting`), the `2 × 2` structure matrix `selfInertiaMatrix α`,
   positivity and row-stochasticity on `(0, 1)`, complete disconnection and stationarity of
   `test1InitialKnowledge` at `α = 1`, and one-step idealized consensus to the midpoint `4` at
   `α = 1 / 2`.
2. **Professor and audience benchmark**: the `5 × 5` structure matrix `professorAudienceMatrix`,
   initial profile `test2InitialKnowledge`, Euclidean equilibrium shift `equilibriumShift`,
   explicit unique stationary distribution `professorAudienceStationaryVec` (`130 / 137` on the
   professor and `7 / 548` on each student) under uniform credibility, strict dominance of the
   professor's equilibrium proximity over every student's (`Δ_0 < Δ_i`), and the repaired
   Gaussian-concave likelihood landscape `professorConcaveLikelihood`.
3. **Creation of knowledge and population relative entropy**: the Gaussian target likelihood
   landscape `gaussianTargetLikelihood` peaking uniquely at `c = 1`, empirical root-mean-square
   distance `empiricalRmsDist`, population relative entropy `populationRelativeEntropy`, its
   nonpositivity, characterization of its global maximum `0` at the all-ones profile, and exact
   initial value `-1` on the newborn all-zeros profile.
4. **Weakly interacting linguistic communities**: the `4 × 4` block structure matrix
   `twoCommunitiesMatrix` and initial profile `test4InitialLanguage`, positivity, symmetry,
   initial non-consensus, and uniform stationary consensus under constant credibility.

## Main declarations

* `Papers.arxiv_1911_05482.boundedBoxFunctions`,
  `Papers.arxiv_1911_05482.convex_boundedBoxFunctions`,
  `Papers.arxiv_1911_05482.boundedBoxFunctions_nonempty`,
  `Papers.arxiv_1911_05482.isCompact_boundedBoxFunctions`,
  `Papers.arxiv_1911_05482.test1KnowledgeSetting`.
* `Papers.arxiv_1911_05482.selfInertiaMatrix`,
  `Papers.arxiv_1911_05482.test1InitialKnowledge`,
  `Papers.arxiv_1911_05482.selfInertiaMatrix_pos`,
  `Papers.arxiv_1911_05482.selfInertiaMatrix_mem_rowStochastic`,
  `Papers.arxiv_1911_05482.not_hasAccess_selfInertiaMatrix_one_01`,
  `Papers.arxiv_1911_05482.not_hasAccess_selfInertiaMatrix_one_10`,
  `Papers.arxiv_1911_05482.oneStepIdeal_selfInertiaMatrix_one`,
  `Papers.arxiv_1911_05482.oneStepIdeal_selfInertiaMatrix_half`.
* `Papers.arxiv_1911_05482.professorAudienceMatrix`,
  `Papers.arxiv_1911_05482.test2InitialKnowledge`,
  `Papers.arxiv_1911_05482.equilibriumShift`,
  `Papers.arxiv_1911_05482.professorAudienceStationaryVec`,
  `Papers.arxiv_1911_05482.professorAudienceStationaryVec_unique`,
  `Papers.arxiv_1911_05482.equilibriumShift_professor_lt_student`,
  `Papers.arxiv_1911_05482.professorConcaveLikelihood`,
  `Papers.arxiv_1911_05482.professorConcaveLikelihood_student_lt_professor`,
  `Papers.arxiv_1911_05482.printedProfessorConcaveFormula_gt_one`.
* `Papers.arxiv_1911_05482.gaussianTargetLikelihood`,
  `Papers.arxiv_1911_05482.gaussianTargetLikelihood_le_one`,
  `Papers.arxiv_1911_05482.gaussianTargetLikelihood_eq_one_iff`,
  `Papers.arxiv_1911_05482.empiricalRmsDist`,
  `Papers.arxiv_1911_05482.populationRelativeEntropy`,
  `Papers.arxiv_1911_05482.populationRelativeEntropy_nonpos`,
  `Papers.arxiv_1911_05482.populationRelativeEntropy_eq_zero_iff`,
  `Papers.arxiv_1911_05482.populationRelativeEntropy_zero`,
  `Papers.arxiv_1911_05482.populationRelativeEntropy_zero_fin_ten_twentyFive`.
* `Papers.arxiv_1911_05482.twoCommunitiesMatrix`,
  `Papers.arxiv_1911_05482.test4InitialLanguage`,
  `Papers.arxiv_1911_05482.twoCommunitiesMatrix_pos`,
  `Papers.arxiv_1911_05482.isSymm_twoCommunitiesMatrix`,
  `Papers.arxiv_1911_05482.test4InitialLanguage_not_mem_sharedKnowledgeSet`,
  `Papers.arxiv_1911_05482.twoCommunitiesMatrix_socialLearning_stationary`.

## Source correspondence

Corresponds to Section 4 (Tests 1–4, Figures 6–11) of `arXiv:1911.05482v1`.

## Formalization notes

* In Section 4.1 (Test 2), the second likelihood landscape is printed for nonzero concepts as
  `L(e, c) = e^{(e - 6)^2 / 10}`, which exceeds `1` on `{1, ..., 5}` and is independent of `c`;
  the intended `[0, 1]`-valued Gaussian-concave landscape favoring the professor's concept `5`
  over the students' concept `1` is `L(e, c) = exp (-(c - 6)^2 / 10)`, formalized in
  `Papers.arxiv_1911_05482.professorConcaveLikelihood`.
* In Section 4.2 (Test 3), the second branch of `L(e, c)` is printed with a free variable `x` as
  `exp (-(x - 1)^2)` rather than `exp (-(c - 1)^2)`, formalized in
  `Papers.arxiv_1911_05482.gaussianTargetLikelihood`.
-/

@[expose] public section

open scoped ENNReal BigOperators Matrix
open MeasureTheory

namespace Papers.arxiv_1911_05482

/-! ### Finite discrete metric instance and constant-profile credibility helper -/

/-- Canonical discrete metric space structure on `Fin n` induced from `ℕ` via `Fin.val`, whose
underlying topology agrees definitionally with `⊥`. -/
noncomputable scoped instance instMetricSpaceFin (n : ℕ) : MetricSpace (Fin n) :=
  Topology.IsEmbedding.comapMetricSpace (Fin.val : Fin n → ℕ)
    ⟨⟨TopologicalSpace.ext_iff.mpr fun s ↦
        ⟨fun _ ↦ ⟨Fin.val '' s, isOpen_discrete _, Set.preimage_image_eq s Fin.val_injective⟩,
         fun _ ↦ isOpen_discrete s⟩⟩,
     Fin.val_injective⟩

private lemma excessConceptPenalty_const_of_ne_zero {M : ℕ} [NeZero M] {c : ℝ} (hc : c ≠ 0) :
    excessConceptPenalty (fun _ : Fin M ↦ c) = 0 := by
  classical
  rw [excessConceptPenalty_def]
  have himg : ((Finset.univ.image (fun _ : Fin M ↦ c)).erase 0) = {c} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ ?_⟩
    subst hx
    exact ⟨hc, 0, rfl⟩
  simp [himg]

private lemma rawCredibility_constantLikelihood_of_const {N M : ℕ} [NeZero M]
    {v : Fin N → ℝ} (hv : ∀ j, v j ≠ 0) (i j : Fin N) :
    rawCredibility Measure.count excessConceptPenalty (constantLikelihood (Fin M) ℝ)
      (fun a _ ↦ v a) i j = 1 := by
  classical
  rw [rawCredibility_eq_prod_of_count]
  have hpen : excessConceptPenalty (fun _ : Fin M ↦ v j) = 0 :=
    excessConceptPenalty_const_of_ne_zero (hv j)
  have hprod :
      ∏ e ∈ Finset.univ.filter (fun e : Fin M ↦ (fun _ : Fin M ↦ v i) e ≠ 0),
        constantLikelihood (Fin M) ℝ e (v j) = 1 := by
    refine Finset.prod_eq_one fun e _ ↦ constantLikelihood_of_ne_zero (hv j)
  rw [hpen, ite_self, add_zero, inv_one, ENNReal.toReal_one, one_mul, hprod]

private lemma credibilityMatrix_constantLikelihood_of_const {N M : ℕ} [NeZero M]
    {v : Fin N → ℝ} (hv : ∀ j, v j ≠ 0) {c_min : ℝ} (hc_min : c_min ≤ 1) :
    credibilityMatrix Measure.count excessConceptPenalty (constantLikelihood (Fin M) ℝ)
      (fun a _ ↦ v a) c_min = Matrix.of fun _ _ ↦ 1 := by
  ext i j
  rw [credibilityMatrix_apply, Matrix.of_apply, rawCredibility_constantLikelihood_of_const hv i j]
  exact max_eq_left hc_min

/-! ### Test 1: Impact of self-inertia -/

section Test1

/-- The box `{f : C(Fin n, ℝ) | ∀ e, f e ∈ [-R, R]}` of continuous functions from the finite
discrete space `Fin n` into the closed interval `[-R, R]`. -/
def boundedBoxFunctions (n : ℕ) (R : ℝ) : Set C(Fin n, ℝ) :=
  {f | ∀ e, f e ∈ Set.Icc (-R) R}

lemma boundedBoxFunctions_def (n : ℕ) (R : ℝ) :
    boundedBoxFunctions n R = {f | ∀ e, f e ∈ Set.Icc (-R) R} :=
  rfl

@[simp, grind =]
lemma mem_boundedBoxFunctions_iff {n : ℕ} {R : ℝ} {f : C(Fin n, ℝ)} :
    f ∈ boundedBoxFunctions n R ↔ ∀ e, f e ∈ Set.Icc (-R) R :=
  Iff.rfl

/-- The function box `boundedBoxFunctions n R` is convex in `C(Fin n, ℝ)`. -/
theorem convex_boundedBoxFunctions (n : ℕ) (R : ℝ) : Convex ℝ (boundedBoxFunctions n R) := by
  intro f hf g hg a b ha hb hab e
  exact convex_Icc (-R) R (hf e) (hg e) ha hb hab

/-- Whenever `0 ≤ R`, `boundedBoxFunctions n R` is nonempty (containing `0`). -/
theorem boundedBoxFunctions_nonempty (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (boundedBoxFunctions n R).Nonempty :=
  ⟨0, fun _ ↦ ⟨neg_nonpos.mpr hR, hR⟩⟩

/-- Every box `boundedBoxFunctions n R` in `C(Fin n, ℝ)` is compact, as a closed and bounded
subset of the finite-dimensional real normed space `C(Fin n, ℝ)`. -/
theorem isCompact_boundedBoxFunctions (n : ℕ) (R : ℝ) : IsCompact (boundedBoxFunctions n R) := by
  let equivPi : C(Fin n, ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun f ↦ ⇑f
      invFun := fun g ↦ ⟨g, continuous_of_discreteTopology⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ rfl }
  have _ : FiniteDimensional ℝ C(Fin n, ℝ) := Module.Finite.equiv equivPi.symm
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
  · have hset :
        boundedBoxFunctions n R =
          ⋂ e : Fin n, (fun f : C(Fin n, ℝ) ↦ f e) ⁻¹' Set.Icc (-R) R := by
      ext f
      simp [boundedBoxFunctions_def]
    rw [hset]
    refine isClosed_iInter fun e ↦ isClosed_Icc.preimage ?_
    exact (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
      simpa only [NNReal.coe_one, one_mul] using
        ContinuousMap.dist_apply_le_dist (f := f) (g := g) e).continuous
  · refine Metric.isBounded_closedBall (x := (0 : C(Fin n, ℝ))) (r := max R 0) |>.subset ?_
    intro f hf
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (ContinuousMap.norm_le f (le_max_right R 0)).mpr fun e ↦ ?_
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left R 0)).trans (hf e).1,
      (hf e).2.trans (le_max_left R 0)⟩

/-- Knowledge setting for the 5-experience, `[-10, 10]`-concept benchmark with admissible
functions given by `boundedBoxFunctions 5 10`. -/
noncomputable def test1KnowledgeSetting : KnowledgeSetting (Fin 5) ℝ where
  concepts := Set.Icc (-10 : ℝ) 10
  zero_mem_concepts := by norm_num
  functions := (⇑) '' boundedBoxFunctions 5 10
  mem_concepts := by
    rintro f ⟨g, hg, rfl⟩ e
    exact hg e

@[simp, grind =]
lemma mem_test1KnowledgeSetting_functions_iff {f : Fin 5 → ℝ} :
    f ∈ test1KnowledgeSetting.functions ↔ ∀ e, f e ∈ Set.Icc (-10 : ℝ) 10 := by
  refine ⟨?_, fun hf ↦ ⟨⟨f, continuous_of_discreteTopology⟩, hf, rfl⟩⟩
  rintro ⟨g, hg, rfl⟩ e
  exact hg e

/-- Two-individual symmetric structure matrix `[[α, 1 - α], [1 - α, α]]` with self-inertia
parameter `α`. -/
def selfInertiaMatrix (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then α else 1 - α

lemma selfInertiaMatrix_def (α : ℝ) :
    selfInertiaMatrix α = Matrix.of fun i j ↦ if i = j then α else 1 - α :=
  rfl

@[simp, grind =] lemma selfInertiaMatrix_apply_00 (α : ℝ) : selfInertiaMatrix α 0 0 = α := rfl
@[simp, grind =] lemma selfInertiaMatrix_apply_01 (α : ℝ) : selfInertiaMatrix α 0 1 = 1 - α := rfl
@[simp, grind =] lemma selfInertiaMatrix_apply_10 (α : ℝ) : selfInertiaMatrix α 1 0 = 1 - α := rfl
@[simp, grind =] lemma selfInertiaMatrix_apply_11 (α : ℝ) : selfInertiaMatrix α 1 1 = α := rfl

/-- Initial two-individual knowledge profile for the self-inertia test, assigning constant concept
`2` to individual `0` and constant concept `6` to individual `1`. -/
def test1InitialKnowledge (i : Fin 2) (_ : Fin 5) : ℝ :=
  if i = 0 then 2 else 6

lemma test1InitialKnowledge_def (i : Fin 2) (e : Fin 5) :
    test1InitialKnowledge i e = if i = 0 then 2 else 6 :=
  rfl

@[simp, grind =]
lemma test1InitialKnowledge_zero (e : Fin 5) : test1InitialKnowledge 0 e = 2 := rfl

@[simp, grind =]
lemma test1InitialKnowledge_one (e : Fin 5) : test1InitialKnowledge 1 e = 6 := rfl

/-- Both initial knowledge functions in `test1InitialKnowledge` belong to
`test1KnowledgeSetting.functions`. -/
theorem test1InitialKnowledge_mem_functions (i : Fin 2) :
    test1InitialKnowledge i ∈ test1KnowledgeSetting.functions := by
  rw [mem_test1KnowledgeSetting_functions_iff]
  fin_cases i <;> intro e <;> norm_num

/-- For `α ∈ (0, 1)`, every entry of `selfInertiaMatrix α` is strictly positive. -/
theorem selfInertiaMatrix_pos {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (i j : Fin 2) :
    0 < selfInertiaMatrix α i j := by
  rw [selfInertiaMatrix_def, Matrix.of_apply]
  split_ifs
  · exact hα.1
  · exact sub_pos.mpr hα.2

/-- For `α ∈ (0, 1)`, `selfInertiaMatrix α` is row-stochastic. -/
theorem selfInertiaMatrix_mem_rowStochastic {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    selfInertiaMatrix α ∈ Matrix.rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ (selfInertiaMatrix_pos hα i j).le, fun i ↦ ?_⟩
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- At `α = 1`, `selfInertiaMatrix 1` is the `2 × 2` identity matrix. -/
@[simp]
theorem selfInertiaMatrix_one : selfInertiaMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- At `α = 1`, both off-diagonal interaction weights of `selfInertiaMatrix 1` vanish. -/
theorem selfInertiaMatrix_one_offDiag :
    selfInertiaMatrix 1 0 1 = 0 ∧ selfInertiaMatrix 1 1 0 = 0 := by
  simp

/-- At `α = 1`, individual `0` has no positive-path access to individual `1`. -/
theorem not_hasAccess_selfInertiaMatrix_one_01 :
    ¬ Matrix.HasAccess (selfInertiaMatrix 1) 0 1 := by
  rw [selfInertiaMatrix_one, Matrix.hasAccess_def]
  rintro ⟨m, _, hm⟩
  rw [one_pow] at hm
  norm_num at hm

/-- At `α = 1`, individual `1` has no positive-path access to individual `0`. -/
theorem not_hasAccess_selfInertiaMatrix_one_10 :
    ¬ Matrix.HasAccess (selfInertiaMatrix 1) 1 0 := by
  rw [selfInertiaMatrix_one, Matrix.hasAccess_def]
  rintro ⟨m, _, hm⟩
  rw [one_pow] at hm
  norm_num at hm

/-- At `α = 1`, for any credibility matrix `C` with strictly positive diagonal entries, the
resulting social learning matrix is the identity matrix. -/
theorem socialLearningMatrix_selfInertiaMatrix_one {C : Matrix (Fin 2) (Fin 2) ℝ}
    (hC : ∀ i, 0 < C i i) :
    socialLearningMatrix (selfInertiaMatrix 1) C = 1 := by
  ext i j
  rw [socialLearningMatrix_apply, selfInertiaMatrix_one]
  have hsum : ∑ l : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i l * C i l = C i i := by
    fin_cases i <;> simp [Matrix.one_apply]
  rw [hsum, ite_eq_right_iff.mpr fun h ↦ absurd h (hC i).ne']
  fin_cases i <;> fin_cases j <;> simp [(hC _).ne']

/-- At `α = 1`, for any credibility matrix `C` with strictly positive diagonal entries, one-step
idealized social learning leaves `test1InitialKnowledge` fixed. -/
theorem oneStepIdeal_selfInertiaMatrix_one {C : Matrix (Fin 2) (Fin 2) ℝ}
    (hC : ∀ i, 0 < C i i) :
    oneStepIdeal (socialLearningMatrix (selfInertiaMatrix 1) C) test1InitialKnowledge =
      test1InitialKnowledge := by
  rw [socialLearningMatrix_selfInertiaMatrix_one hC]
  ext i e
  rw [oneStepIdeal_apply]
  fin_cases i <;> simp [Matrix.one_apply]

/-- The initial profile `test1InitialKnowledge` is not a shared consensus profile. -/
theorem test1InitialKnowledge_not_mem_sharedKnowledgeSet :
    test1InitialKnowledge ∉ sharedKnowledgeSet Set.univ 2 := by
  rw [mem_sharedKnowledgeSet_iff]
  rintro ⟨f, _, hf⟩
  have h0 := congrFun (congrFun hf 0) 0
  have h1 := congrFun (congrFun hf 1) 0
  simp only [test1InitialKnowledge_zero, test1InitialKnowledge_one] at h0 h1
  linarith

/-- Under constant likelihood, `excessConceptPenalty`, and `c_min = 1 / 10`, the credibility
matrix of `test1InitialKnowledge` is identically `1`. -/
theorem credibilityMatrix_test1InitialKnowledge :
    credibilityMatrix Measure.count excessConceptPenalty (constantLikelihood (Fin 5) ℝ)
      test1InitialKnowledge (1 / 10) = Matrix.of fun _ _ ↦ 1 := by
  have hfun : test1InitialKnowledge = fun i _ ↦ if i = (0 : Fin 2) then (2 : ℝ) else 6 := rfl
  rw [hfun]
  refine credibilityMatrix_constantLikelihood_of_const (fun j ↦ ?_) (by norm_num)
  fin_cases j <;> norm_num

/-- At `α = 1`, under the concrete credibility matrix of `test1InitialKnowledge`, one-step
idealized social learning leaves `test1InitialKnowledge` unchanged outside consensus. -/
theorem oneStepIdeal_selfInertiaMatrix_one_credibility :
    oneStepIdeal
        (socialLearningMatrix (selfInertiaMatrix 1)
          (credibilityMatrix Measure.count excessConceptPenalty (constantLikelihood (Fin 5) ℝ)
            test1InitialKnowledge (1 / 10)))
        test1InitialKnowledge = test1InitialKnowledge := by
  refine oneStepIdeal_selfInertiaMatrix_one fun i ↦ ?_
  rw [credibilityMatrix_test1InitialKnowledge, Matrix.of_apply]
  exact zero_lt_one

/-- At `α = 1 / 2`, under the credibility matrix of `test1InitialKnowledge`, the social learning
matrix equals the uniform averaging matrix `Matrix.completeConsensus (Fin 2)`. -/
theorem socialLearningMatrix_selfInertiaMatrix_half :
    socialLearningMatrix (selfInertiaMatrix (1 / 2))
        (credibilityMatrix Measure.count excessConceptPenalty (constantLikelihood (Fin 5) ℝ)
          test1InitialKnowledge (1 / 10)) =
      Matrix.completeConsensus (Fin 2) := by
  rw [credibilityMatrix_test1InitialKnowledge]
  ext i j
  rw [socialLearningMatrix_apply, Matrix.completeConsensus_apply, Fintype.card_fin]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two]

/-- At `α = 1 / 2`, idealized social learning reaches exact consensus at constant concept `4` in a
single step, belonging both to `sharedKnowledgeSet test1KnowledgeSetting.functions 2` and to
`sharedKnowledgeSet Set.univ 2`. -/
theorem oneStepIdeal_selfInertiaMatrix_half :
    let C := credibilityMatrix Measure.count excessConceptPenalty (constantLikelihood (Fin 5) ℝ)
      test1InitialKnowledge (1 / 10)
    oneStepIdeal (socialLearningMatrix (selfInertiaMatrix (1 / 2)) C) test1InitialKnowledge =
        (fun _ _ ↦ 4) ∧
      (fun _ : Fin 2 ↦ fun _ : Fin 5 ↦ (4 : ℝ)) ∈
        sharedKnowledgeSet test1KnowledgeSetting.functions 2 ∧
      (fun _ : Fin 2 ↦ fun _ : Fin 5 ↦ (4 : ℝ)) ∈
        sharedKnowledgeSet (Set.univ : Set (Fin 5 → ℝ)) 2 := by
  dsimp only
  rw [socialLearningMatrix_selfInertiaMatrix_half]
  refine ⟨?_, ?_, const_mem_sharedKnowledgeSet (Set.mem_univ _) 2⟩
  · ext i e
    rw [oneStepIdeal_apply, Fin.sum_univ_two, Matrix.completeConsensus_apply,
      Matrix.completeConsensus_apply, Fintype.card_fin]
    norm_num
  · refine const_mem_sharedKnowledgeSet ?_ 2
    rw [mem_test1KnowledgeSetting_functions_iff]
    intro _
    norm_num

end Test1

/-! ### Test 2: A professor and its audience -/

section Test2

/-- Structure matrix for a professor (index `0`) and four symmetric students (indices `1..4`),
with `row 0 = [1, 1/100, 1/100, 1/100, 1/100]` and `rows 1..4 = [1, 1/10, 1/10, 1/10, 1/10]`. -/
noncomputable def professorAudienceMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    if j = 0 then 1
    else if i = 0 then 1 / 100
    else 1 / 10

lemma professorAudienceMatrix_def :
    professorAudienceMatrix =
      Matrix.of fun i j ↦
        if j = 0 then 1
        else if i = 0 then 1 / 100
        else 1 / 10 :=
  rfl

@[simp, grind =]
lemma professorAudienceMatrix_col_zero (i : Fin 5) :
    professorAudienceMatrix i 0 = 1 := by
  simp [professorAudienceMatrix_def]

@[grind =]
lemma professorAudienceMatrix_row_zero_of_ne {j : Fin 5} (hj : j ≠ 0) :
    professorAudienceMatrix 0 j = 1 / 100 := by
  simp [professorAudienceMatrix_def, hj]

@[grind =]
lemma professorAudienceMatrix_student_of_ne {i j : Fin 5} (hi : i ≠ 0) (hj : j ≠ 0) :
    professorAudienceMatrix i j = 1 / 10 := by
  simp [professorAudienceMatrix_def, hi, hj]

/-- Every entry of `professorAudienceMatrix` is strictly positive. -/
theorem professorAudienceMatrix_pos (i j : Fin 5) : 0 < professorAudienceMatrix i j := by
  rw [professorAudienceMatrix_def, Matrix.of_apply]
  split_ifs <;> norm_num

/-- Initial knowledge profile in the professor-audience test: the professor (`0`) holds constant
concept `5` and each student (`i ≠ 0`) holds constant concept `1`. -/
def test2InitialKnowledge (i : Fin 5) (_ : Fin 5) : ℝ :=
  if i = 0 then 5 else 1

lemma test2InitialKnowledge_def (i e : Fin 5) :
    test2InitialKnowledge i e = if i = 0 then 5 else 1 :=
  rfl

@[simp, grind =]
lemma test2InitialKnowledge_zero (e : Fin 5) : test2InitialKnowledge 0 e = 5 := rfl

lemma test2InitialKnowledge_of_ne_zero {i : Fin 5} (hi : i ≠ 0) (e : Fin 5) :
    test2InitialKnowledge i e = 1 := by
  simp [test2InitialKnowledge_def, hi]

/-- Euclidean shift `Δ_i = √(∑ e, (k0 i e - k_eq e)^2)` between the initial knowledge `k0 i` of
individual `i` and an equilibrium consensus function `k_eq` on `Fin 5`. -/
noncomputable def equilibriumShift {N : ℕ} (k0 : Fin N → Fin 5 → ℝ) (k_eq : Fin 5 → ℝ)
    (i : Fin N) : ℝ :=
  Real.sqrt (∑ e : Fin 5, (k0 i e - k_eq e) ^ 2)

lemma equilibriumShift_def {N : ℕ} (k0 : Fin N → Fin 5 → ℝ) (k_eq : Fin 5 → ℝ) (i : Fin N) :
    equilibriumShift k0 k_eq i = Real.sqrt (∑ e : Fin 5, (k0 i e - k_eq e) ^ 2) :=
  rfl

/-- Under constant likelihood, `excessConceptPenalty`, and `c_min = 1 / 10`, the credibility
matrix of `test2InitialKnowledge` is identically `1`. -/
theorem credibilityMatrix_test2InitialKnowledge :
    credibilityMatrix Measure.count excessConceptPenalty (constantLikelihood (Fin 5) ℝ)
      test2InitialKnowledge (1 / 10) = Matrix.of fun _ _ ↦ 1 := by
  have hfun : test2InitialKnowledge = fun i _ ↦ if i = (0 : Fin 5) then (5 : ℝ) else 1 := rfl
  rw [hfun]
  refine credibilityMatrix_constantLikelihood_of_const (fun j ↦ ?_) (by norm_num)
  split_ifs <;> norm_num

/-- Explicit stationary probability vector `(130 / 137, 7 / 548, 7 / 548, 7 / 548, 7 / 548)` of
the professor-audience social learning matrix under uniform credibility. -/
noncomputable def professorAudienceStationaryVec (i : Fin 5) : ℝ :=
  if i = 0 then 130 / 137 else 7 / 548

lemma professorAudienceStationaryVec_def (i : Fin 5) :
    professorAudienceStationaryVec i = if i = 0 then 130 / 137 else 7 / 548 :=
  rfl

@[simp, grind =]
lemma professorAudienceStationaryVec_zero : professorAudienceStationaryVec 0 = 130 / 137 := rfl

lemma professorAudienceStationaryVec_of_ne_zero {i : Fin 5} (hi : i ≠ 0) :
    professorAudienceStationaryVec i = 7 / 548 := by
  simp [professorAudienceStationaryVec_def, hi]

/-- Under uniform credibility,
`Λ = socialLearningMatrix professorAudienceMatrix (Matrix.of fun _ _ ↦ 1)` admits
`professorAudienceStationaryVec` as its unique stationary probability vector, with strictly
positive entries summing to `1` and satisfying `π ᵥ* Λ = π`. -/
theorem professorAudienceStationaryVec_unique :
    let Λ := socialLearningMatrix professorAudienceMatrix (Matrix.of fun _ _ ↦ 1)
    (∀ i, 0 < professorAudienceStationaryVec i) ∧
      ∑ i, professorAudienceStationaryVec i = 1 ∧
      professorAudienceStationaryVec ᵥ* Λ = professorAudienceStationaryVec ∧
      ∀ π : Fin 5 → ℝ,
        (∀ i, 0 < π i) → ∑ i, π i = 1 → π ᵥ* Λ = π →
          π = professorAudienceStationaryVec := by
  set Λ := socialLearningMatrix professorAudienceMatrix (Matrix.of fun _ _ ↦ 1)
  have hΛ_stoch : Λ ∈ Matrix.rowStochastic ℝ (Fin 5) :=
    socialLearningMatrix_mem_rowStochastic (by decide)
      (fun i j ↦ (professorAudienceMatrix_pos i j).le) (fun _ _ ↦ zero_le_one)
  have hΛ_pos : ∀ i j, 0 < Λ i j :=
    socialLearningMatrix_pos professorAudienceMatrix_pos (fun _ _ ↦ zero_lt_one)
  have hΛ_irr : Λ.IsIrreducible :=
    (Matrix.isIrreducible_iff_forall_hasAccess fun i j ↦ (hΛ_pos i j).le).mpr
      fun i j ↦ Matrix.hasAccess_of_pos (hΛ_pos i j)
  have hpos : ∀ i, 0 < professorAudienceStationaryVec i := by
    intro i
    rw [professorAudienceStationaryVec_def]
    split_ifs <;> norm_num
  have hsum : ∑ i, professorAudienceStationaryVec i = 1 := by
    simp only [Fin.sum_univ_five, professorAudienceStationaryVec_def, Fin.isValue, Fin.reduceEq,
      ↓reduceIte]
    norm_num
  have hstat : professorAudienceStationaryVec ᵥ* Λ = professorAudienceStationaryVec := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_five, professorAudienceStationaryVec_def,
      Λ, socialLearningMatrix_apply, professorAudienceMatrix_def, Matrix.of_apply, mul_one,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]
    fin_cases j <;> norm_num
  obtain ⟨π₀, _, huniq⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hΛ_stoch hΛ_irr
  refine ⟨hpos, hsum, hstat, fun π hπ_pos hπ_sum hπ_stat ↦ ?_⟩
  exact (huniq π ⟨hπ_pos, hπ_sum, hπ_stat⟩).trans (huniq _ ⟨hpos, hsum, hstat⟩).symm

/-- For the stationary consensus profile `k_eq e = ∑ j, π j * test2InitialKnowledge j e` of the
professor-audience social learning chain, the professor's equilibrium shift `Δ_0` is strictly
smaller than every student's shift `Δ_i` (`i ≠ 0`). -/
theorem equilibriumShift_professor_lt_student {i : Fin 5} (hi : i ≠ 0) :
    let k_eq : Fin 5 → ℝ :=
      fun e ↦ ∑ j : Fin 5, professorAudienceStationaryVec j * test2InitialKnowledge j e
    equilibriumShift test2InitialKnowledge k_eq 0 <
      equilibriumShift test2InitialKnowledge k_eq i := by
  intro k_eq
  have hkeq : ∀ e : Fin 5, k_eq e = 657 / 137 := by
    intro e
    simp only [k_eq, Fin.sum_univ_five, professorAudienceStationaryVec_def,
      test2InitialKnowledge_def, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    norm_num
  rw [equilibriumShift_def, equilibriumShift_def]
  simp only [hkeq, test2InitialKnowledge_zero, test2InitialKnowledge_of_ne_zero hi,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Repaired Gaussian-concave likelihood landscape `L(e, c) = exp (-(c - 6)^2 / 10)` for `c ≠ 0`
(and `1 / 2` at `c = 0`) in the professor-audience test, favoring concepts near `6`. -/
noncomputable def professorConcaveLikelihood : LikelihoodLandscape (Fin 5) ℝ where
  toFun _ c := if c = 0 then 1 / 2 else Real.exp (-(c - 6) ^ 2 / 10)
  mem_Icc _ c := by
    split_ifs
    · constructor <;> norm_num
    · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
      linarith [sq_nonneg (c - 6)]
  at_zero _ := by simp

lemma professorConcaveLikelihood_def (e : Fin 5) (c : ℝ) :
    professorConcaveLikelihood e c =
      if c = 0 then 1 / 2 else Real.exp (-(c - 6) ^ 2 / 10) :=
  rfl

/-- Under `professorConcaveLikelihood`, the professor's initial concept (`5`) has strictly higher
likelihood at every experience than each student's initial concept (`1`). -/
theorem professorConcaveLikelihood_student_lt_professor {i : Fin 5} (hi : i ≠ 0) (e : Fin 5) :
    professorConcaveLikelihood e (test2InitialKnowledge i e) <
      professorConcaveLikelihood e (test2InitialKnowledge 0 e) := by
  rw [test2InitialKnowledge_of_ne_zero hi, test2InitialKnowledge_zero,
    professorConcaveLikelihood_def, professorConcaveLikelihood_def]
  norm_num

/-- On `{1, 2, 3, 4, 5}`, the literal unnegated expression `exp ((x - 6)^2 / 10)` strictly exceeds
`1`, witnessing why a negative exponent in `(c - 6)^2` is required for `[0, 1]`-valued likelihoods.
-/
theorem printedProfessorConcaveFormula_gt_one {x : ℝ}
    (hx : x ∈ ({1, 2, 3, 4, 5} : Set ℝ)) :
    1 < Real.exp ((x - 6) ^ 2 / 10) := by
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    exact Real.one_lt_exp_iff.mpr (by norm_num)

end Test2

/-! ### Test 3: Creation of knowledge and population relative entropy -/

section Test3

/-- Gaussian target likelihood landscape on `Fin 25` assigning `1 / 2` to `c = 0` and
`exp (-(c - 1)^2)` to every nonzero concept `c`. -/
noncomputable def gaussianTargetLikelihood : LikelihoodLandscape (Fin 25) ℝ where
  toFun _ c := if c = 0 then 1 / 2 else Real.exp (-(c - 1) ^ 2)
  mem_Icc _ c := by
    split_ifs
    · constructor <;> norm_num
    · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg (c - 1)))⟩
  at_zero _ := by simp

lemma gaussianTargetLikelihood_def (e : Fin 25) (c : ℝ) :
    gaussianTargetLikelihood e c = if c = 0 then 1 / 2 else Real.exp (-(c - 1) ^ 2) :=
  rfl

/-- Every value of `gaussianTargetLikelihood` is bounded above by `1`. -/
theorem gaussianTargetLikelihood_le_one (e : Fin 25) (c : ℝ) :
    gaussianTargetLikelihood e c ≤ 1 :=
  gaussianTargetLikelihood.le_one e c

/-- `gaussianTargetLikelihood e c` attains its global maximum `1` if and only if `c = 1`. -/
@[simp, grind =]
theorem gaussianTargetLikelihood_eq_one_iff (e : Fin 25) (c : ℝ) :
    gaussianTargetLikelihood e c = 1 ↔ c = 1 := by
  rw [gaussianTargetLikelihood_def]
  by_cases hc : c = 0
  · subst hc
    norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc, Real.exp_eq_one_iff, neg_eq_zero,
      sq_eq_zero_iff, sub_eq_zero]

/-- Empirical root-mean-square distance `d_ℱ(f, g) = √(N_E⁻¹ * ∑ e, (f e - g e)^2)` on
`Fin N_E → ℝ`. -/
noncomputable def empiricalRmsDist {N_E : ℕ} (f g : Fin N_E → ℝ) : ℝ :=
  Real.sqrt ((N_E : ℝ)⁻¹ * ∑ e : Fin N_E, (f e - g e) ^ 2)

lemma empiricalRmsDist_def {N_E : ℕ} (f g : Fin N_E → ℝ) :
    empiricalRmsDist f g = Real.sqrt ((N_E : ℝ)⁻¹ * ∑ e : Fin N_E, (f e - g e) ^ 2) :=
  rfl

private lemma empiricalRmsDist_nonneg {N_E : ℕ} (f g : Fin N_E → ℝ) :
    0 ≤ empiricalRmsDist f g :=
  Real.sqrt_nonneg _

/-- Population relative entropy `RE(k) = -N⁻¹ * ∑ i, d_ℱ(k i, 1)` measuring average proximity of
a population profile `k : Fin N → Fin N_E → ℝ` to the unit target function `fun _ ↦ 1`. -/
noncomputable def populationRelativeEntropy {N N_E : ℕ} (k : Fin N → Fin N_E → ℝ) : ℝ :=
  -(N : ℝ)⁻¹ * ∑ i : Fin N, empiricalRmsDist (k i) (fun _ ↦ 1)

lemma populationRelativeEntropy_def {N N_E : ℕ} (k : Fin N → Fin N_E → ℝ) :
    populationRelativeEntropy k =
      -(N : ℝ)⁻¹ * ∑ i : Fin N, empiricalRmsDist (k i) (fun _ ↦ 1) :=
  rfl

/-- Population relative entropy is nonpositive for every profile `k`. -/
theorem populationRelativeEntropy_nonpos {N N_E : ℕ} (k : Fin N → Fin N_E → ℝ) :
    populationRelativeEntropy k ≤ 0 := by
  rw [populationRelativeEntropy_def]
  refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg N))) ?_
  exact Finset.sum_nonneg fun i _ ↦ empiricalRmsDist_nonneg _ _

/-- For `N > 0` and `N_E > 0`, `populationRelativeEntropy k = 0` if and only if every individual
assigns concept `1` to every experience. -/
theorem populationRelativeEntropy_eq_zero_iff {N N_E : ℕ} (hN : 0 < N) (hNE : 0 < N_E)
    (k : Fin N → Fin N_E → ℝ) :
    populationRelativeEntropy k = 0 ↔ ∀ i e, k i e = 1 := by
  have hN_ne : -(N : ℝ)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne'))
  have hNE_pos : 0 < (N_E : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hNE)
  rw [populationRelativeEntropy_def, mul_eq_zero, or_iff_right hN_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ empiricalRmsDist_nonneg (k i) (fun _ ↦ 1))]
  refine ⟨fun h i e ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    rw [empiricalRmsDist_def, Real.sqrt_eq_zero'] at hi
    have hsum_nn : 0 ≤ ∑ e' : Fin N_E, (k i e' - 1) ^ 2 :=
      Finset.sum_nonneg fun e' _ ↦ sq_nonneg _
    have hprod_eq : (N_E : ℝ)⁻¹ * ∑ e' : Fin N_E, (k i e' - 1) ^ 2 = 0 :=
      le_antisymm hi (mul_nonneg hNE_pos.le hsum_nn)
    have hsum_eq : ∑ e' : Fin N_E, (k i e' - 1) ^ 2 = 0 :=
      (mul_eq_zero.mp hprod_eq).resolve_left hNE_pos.ne'
    have he := (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦ sq_nonneg _).mp hsum_eq e
      (Finset.mem_univ e)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)
  · rw [empiricalRmsDist_def]
    simp [h i]

/-- On any nonempty population (`N > 0`) and nonempty experience space (`N_E > 0`), the newborn
all-zeros knowledge profile has population relative entropy `-1`. -/
theorem populationRelativeEntropy_zero {N N_E : ℕ} (hN : 0 < N) (hNE : 0 < N_E) :
    populationRelativeEntropy (fun (_ : Fin N) (_ : Fin N_E) ↦ (0 : ℝ)) = -1 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNE_ne : (N_E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNE.ne'
  rw [populationRelativeEntropy_def]
  have hdist : empiricalRmsDist (fun _ : Fin N_E ↦ (0 : ℝ)) (fun _ ↦ 1) = 1 := by
    rw [empiricalRmsDist_def]
    simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel₀ hNE_ne]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdist, mul_one,
    neg_mul, inv_mul_cancel₀ hN_ne]

/-- Specialization to the 10-individual, 25-experience newborn state `k^0 = 0`:
`populationRelativeEntropy 0 = -1`. -/
theorem populationRelativeEntropy_zero_fin_ten_twentyFive :
    populationRelativeEntropy (fun (_ : Fin 10) (_ : Fin 25) ↦ (0 : ℝ)) = -1 :=
  populationRelativeEntropy_zero (by decide) (by decide)

end Test3

/-! ### Test 4: Language evolution with two weakly interacting communities -/

section Test4

/-- Block-symmetric structure matrix for two weakly interacting communities `{0, 1}` and `{2, 3}`,
with intra-community weight `1` and inter-community weight `1 / 100`. -/
noncomputable def twoCommunitiesMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if (i.val < 2 ↔ j.val < 2) then 1 else 1 / 100

lemma twoCommunitiesMatrix_def :
    twoCommunitiesMatrix =
      Matrix.of fun i j ↦ if (i.val < 2 ↔ j.val < 2) then 1 else 1 / 100 :=
  rfl

lemma twoCommunitiesMatrix_of_same_community {i j : Fin 4} (h : i.val < 2 ↔ j.val < 2) :
    twoCommunitiesMatrix i j = 1 := by
  rw [twoCommunitiesMatrix_def, Matrix.of_apply, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]

lemma twoCommunitiesMatrix_of_diff_community {i j : Fin 4} (h : ¬ (i.val < 2 ↔ j.val < 2)) :
    twoCommunitiesMatrix i j = 1 / 100 := by
  rw [twoCommunitiesMatrix_def, Matrix.of_apply, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]

/-- Initial language profile in the two-community test: individuals `0, 1` use constant signal `5`
and individuals `2, 3` use constant signal `7`. -/
def test4InitialLanguage (i : Fin 4) (_ : Fin 5) : ℝ :=
  if i.val < 2 then 5 else 7

lemma test4InitialLanguage_def (i : Fin 4) (e : Fin 5) :
    test4InitialLanguage i e = if i.val < 2 then 5 else 7 :=
  rfl

lemma test4InitialLanguage_of_lt_two {i : Fin 4} (hi : i.val < 2) (e : Fin 5) :
    test4InitialLanguage i e = 5 := by
  simp [test4InitialLanguage_def, hi]

lemma test4InitialLanguage_of_ge_two {i : Fin 4} (hi : 2 ≤ i.val) (e : Fin 5) :
    test4InitialLanguage i e = 7 := by
  rw [test4InitialLanguage_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_lt.mpr hi)]

/-- Every entry of `twoCommunitiesMatrix` is strictly positive. -/
theorem twoCommunitiesMatrix_pos (i j : Fin 4) : 0 < twoCommunitiesMatrix i j := by
  rw [twoCommunitiesMatrix_def, Matrix.of_apply]
  split_ifs <;> norm_num

/-- `twoCommunitiesMatrix` is symmetric. -/
theorem isSymm_twoCommunitiesMatrix : twoCommunitiesMatrix.IsSymm := by
  ext i j
  simp [twoCommunitiesMatrix_def, iff_comm]

/-- The initial two-community language profile `test4InitialLanguage` is not in the consensus set
`sharedKnowledgeSet Set.univ 4`. -/
theorem test4InitialLanguage_not_mem_sharedKnowledgeSet :
    test4InitialLanguage ∉ sharedKnowledgeSet Set.univ 4 := by
  rw [mem_sharedKnowledgeSet_iff]
  rintro ⟨f, _, hf⟩
  have h0 := congrFun (congrFun hf 0) 0
  have h2 := congrFun (congrFun hf 2) 0
  simp only [test4InitialLanguage_def, Fin.val_zero, Fin.val_two] at h0 h2
  norm_num at h0 h2
  linarith

/-- Under constant unit credibility (the Cucker–Smale static-influence regime), the social learning
matrix of `twoCommunitiesMatrix` is symmetric, doubly stochastic, and has the uniform vector
`fun _ ↦ 1 / 4` as its unique stationary probability distribution, yielding equilibrium consensus
signal `6`. -/
theorem twoCommunitiesMatrix_socialLearning_stationary :
    let Λ := socialLearningMatrix twoCommunitiesMatrix (Matrix.of fun _ _ ↦ 1)
    let π : Fin 4 → ℝ := fun _ ↦ 1 / 4
    Λ.IsSymm ∧
      Λ ∈ Matrix.rowStochastic ℝ (Fin 4) ∧
      π ᵥ* Λ = π ∧
      (fun e : Fin 5 ↦ ∑ j : Fin 4, π j * test4InitialLanguage j e) = fun _ ↦ 6 := by
  intro Λ π
  have hrow_sum : ∀ i : Fin 4, ∑ l : Fin 4, twoCommunitiesMatrix i l = 101 / 50 := by
    intro i
    fin_cases i <;>
      simp only [Fin.sum_univ_four, twoCommunitiesMatrix_def, Matrix.of_apply] <;>
      norm_num
  have hsymm : Λ.IsSymm := by
    ext i j
    rw [Matrix.transpose_apply]
    dsimp only [Λ]
    rw [socialLearningMatrix_apply, socialLearningMatrix_apply]
    simp only [Matrix.of_apply, mul_one, hrow_sum, isSymm_twoCommunitiesMatrix.apply j i]
  have hstoch : Λ ∈ Matrix.rowStochastic ℝ (Fin 4) :=
    socialLearningMatrix_mem_rowStochastic (by decide)
      (fun i j ↦ (twoCommunitiesMatrix_pos i j).le) (fun _ _ ↦ zero_le_one)
  have hstat : π ᵥ* Λ = π := by
    ext j
    have hcol : ∑ i : Fin 4, Λ i j = 1 := by
      rw [Finset.sum_congr rfl fun i _ ↦ (hsymm.apply j i : Λ i j = Λ j i)]
      exact Matrix.sum_row_of_mem_rowStochastic hstoch j
    simp only [Matrix.vecMul, dotProduct, π, ← Finset.mul_sum, hcol, mul_one]
  refine ⟨hsymm, hstoch, hstat, ?_⟩
  ext e
  simp only [Fin.sum_univ_four, π, test4InitialLanguage_def, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  norm_num

end Test4

end Papers.arxiv_1911_05482
