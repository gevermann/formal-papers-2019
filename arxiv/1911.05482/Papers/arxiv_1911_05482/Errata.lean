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

public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import Papers.arxiv_1911_05482.Model

/-!
# Source Statement Discrepancies and Calculation Notes for `arXiv:1911.05482v1`

This file collects self-contained counterexamples, calculation notes, and repaired observations for
statement discrepancies in `arXiv:1911.05482v1`, formulated directly on the model's canonical
carriers (`Matrix (Fin N) (Fin N) ℝ`, `credibilityMatrix`, `rawCredibility`,
`socialLearningMatrix`, `LikelihoodLandscape`, `oneStepIdeal`, and `sharedKnowledgeSet`).

## Main declarations

* `Papers.arxiv_1911_05482.errataUnitCredibility`: genuine `N × N` credibility matrix on
  `Fin 1` whose entries are identically `1`.
* `Papers.arxiv_1911_05482.errataSignedStructureMatrix`,
  `Papers.arxiv_1911_05482.errata_signed_structure_reachability_counterexample`,
  `Papers.arxiv_1911_05482.errata_socialLearningMatrix_hasAccess_or_of_nonneg`: signed `2 × 2`
  structure matrix satisfying pairwise `Matrix.HasAccess` and positive path-product reachability
  whose normalized `socialLearningMatrix` satisfies neither, together with the repaired
  nonnegativity observation.
* `Papers.arxiv_1911_05482.errata_printed_lambda_lower_bound_neg_witness`,
  `Papers.arxiv_1911_05482.errata_printed_lambda_lower_bound_neg_of_one_lt`: concrete `2 × 2`
  witness and general criterion showing that the printed expression
  `min (1 / N) (m_γ * c_min / (N * (1 - N * m_γ)))` is strictly negative whenever `N * m_γ > 1`,
  paired with the positive lower bound from
  `Papers.arxiv_1911_05482.socialLearningMatrix_ge_of_bounds`.
* `Papers.arxiv_1911_05482.errataThreeByThreeMatrix`,
  `Papers.arxiv_1911_05482.errataThreeByThreeMatrix_unweighted_l2_expansion`: strictly positive
  `3 × 3` row-stochastic social learning matrix whose action on the complementary invariant
  subspace `𝒲` strictly expands the unweighted Euclidean norm while contracting the oscillation
  seminorm by `1 - 3 * (1 / 20)`.
* `Papers.arxiv_1911_05482.errataInhomogMatrixZero`,
  `Papers.arxiv_1911_05482.errataInhomogMatrixOne`,
  `Papers.arxiv_1911_05482.errataInhomogTrajectory`,
  `Papers.arxiv_1911_05482.errata_inhomogeneous_consensus_limit_ne_initial_projection`,
  `Papers.arxiv_1911_05482.errataEndogTrajectory`,
  `Papers.arxiv_1911_05482.errata_endogenous_consensus_limit_ne_initial_projection`: inhomogeneous
  and endogenous credibility-driven social learning trajectories converging to a consensus vector
  distinct from the initial `Λ₀`-projection `K^0_ℳ`.
* `Papers.arxiv_1911_05482.rawCredibility_earthKnowledge_col3_eq_row2`,
  `Papers.arxiv_1911_05482.no_penalty_earthKnowledge_printed_table`: proof that no parsimony
  penalty can simultaneously produce entries `(0, 3) = 1` (or `(1, 3) = 1`) and `(2, 3) = 1 / 2`
  in the flat-versus-round-earth credibility example.
* `Papers.arxiv_1911_05482.test2_printed_likelihood_gt_one`,
  `Papers.arxiv_1911_05482.errataTest2Likelihood`,
  `Papers.arxiv_1911_05482.errataTest2Likelihood_student_lt_professor`: proof that
  `exp(((e - 6)^2) / 10) > 1` on `{1, …, 5}` lies outside `[0, 1]`, whereas the concept-dependent
  negated-exponent Gaussian `exp(-(c - 6)^2 / 10)` defines a valid `LikelihoodLandscape` giving
  the professor (`c = 5`) strictly higher likelihood than each student (`c = 1`).

## Source correspondence

Documents statement discrepancies and calculation notes across Sections 2.4 (Definition 5,
eq. (2.5)), 3.2 (Definition 3, Definition 6, Definition 14, Proposition 3, Lemma 2), 3.3 (Lemma 4,
Corollary 1, Corollary 2, Theorem 1, Corollary 3), 3.5 (Theorem 2), and 4.1 (Test 2) of
`arXiv:1911.05482v1`.

## Formalization notes

1. **Omitted entrywise nonnegativity in social-learning reachability** (Section 3.2, Proposition 3
   at `main.tex:814`): Definition 3 allows arbitrary real entries `γ_{ij} ∈ ℝ`. Without `0 ≤ Γ`, a
   negative row sum reverses entry signs under normalization, and
   `errataSignedStructureMatrix = [[-4, 0], [-1, 2]]` shows that pairwise reachability of `Γ`
   (`∀ i j, Matrix.HasAccess Γ i j ∨ Matrix.HasAccess Γ j i`, and likewise for positive path
   products) need not pass to `Λ` even when `C > 0`. Adding `∀ i j, 0 ≤ Γ i j` restores the
   implication.
2. **Denominator in the proof of Lemma 2** (Section 3.2): the proof writes
   `min (1 / N) (m_γ c_min / (N (1 - N m_γ)))`, which is negative whenever `N m_γ > 1` (since
   Definition 3 imposes no row-sum bound on `Γ`, e.g. `Γ ≡ 1`). Using upper bounds `γ_max` and
   `c_max` gives the positive bound `γ_min c_min / (N γ_max c_max)`.
3. **Unweighted Euclidean norm on `𝒲` in Corollary 1 and Theorem 2** (Sections 3.3 and 3.5):
   when the stationary left eigenvector `π` of `A` is non-uniform, `ℳ = ℝ e` and
   `𝒲 = {x | π ⬝ᵥ x = 0}` are not orthogonal for the unweighted Euclidean inner product, and `A`
   can strictly expand `‖w‖₂` on `𝒲` (`errataThreeByThreeMatrix`), whereas the oscillation norm on
   `𝒲` from Lemma 4 contracts by `1 - N m_A`.
4. **Inhomogeneous consensus limit versus `K^0_ℳ`** (Section 3.3, Corollary 3 after Theorem 1):
   when `Λ_t` varies with `t` (including via endogenous state-dependent credibility `C(K^t)` for
   fixed `Γ > 0` and `c_min > 0`), the invariant complement `𝒲_t` shifts with `t`, so `K^t`
   converges to a consensus element of `ℳ` that in general differs from the time-`0` projection
   `K^0_ℳ`.
5. **Worked flat-versus-round-earth table and Test 2 Gaussian formula** (Sections 2.4 and 4.1):
   in Section 2.4, individuals `1`, `2`, and `3` assign product likelihood `1` to individual `4`,
   so `c̃_{14} = c̃_{24} = c̃_{34}` for every parsimony penalty; in Section 4.1 Test 2, the
   printed formula `exp((e - 6)^2 / 10)` exceeds `1` on `{1, …, 5}` and omits the negative sign
   and concept variable `c` in `exp(-(c - 6)^2 / 10)`.
-/

@[expose] public section

open scoped ENNReal BigOperators Matrix Topology
open Filter MeasureTheory

namespace Papers.arxiv_1911_05482

/-! ### Genuine unit credibility matrix -/

/-- Genuine `N × N` credibility matrix on the one-point experience space `Fin 1` with counting
measure, `excessConceptPenalty`, `constantLikelihood (Fin 1) ℝ`, constant nonzero knowledge
profile `fun _ _ ↦ 1`, and minimal credibility `1 / 2`. -/
noncomputable def errataUnitCredibility (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  credibilityMatrix Measure.count excessConceptPenalty (constantLikelihood (Fin 1) ℝ)
    (N := N) (fun _ _ ↦ (1 : ℝ)) (1 / 2)

lemma errataUnitCredibility_def (N : ℕ) :
    errataUnitCredibility N =
      credibilityMatrix Measure.count excessConceptPenalty (constantLikelihood (Fin 1) ℝ)
        (N := N) (fun _ _ ↦ (1 : ℝ)) (1 / 2) :=
  rfl

private lemma excessConceptPenalty_const_one_fin1 :
    excessConceptPenalty (fun _ : Fin 1 ↦ (1 : ℝ)) = 0 := by
  rw [excessConceptPenalty_def]
  have himg : ((Finset.univ : Finset (Fin 1)).image (fun _ : Fin 1 ↦ (1 : ℝ))).erase 0 = {1} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ ⟨hx ▸ one_ne_zero, 0, hx.symm⟩⟩
  rw [himg, Finset.card_singleton]
  simp

@[simp, grind =]
lemma errataUnitCredibility_apply {N : ℕ} (i j : Fin N) :
    errataUnitCredibility N i j = 1 := by
  classical
  rw [errataUnitCredibility_def, credibilityMatrix_apply, rawCredibility_eq_prod_of_count,
    excessConceptPenalty_const_one_fin1]
  have hprod :
      ∏ e ∈ (Finset.univ : Finset (Fin 1)).filter (fun _ : Fin 1 ↦ (1 : ℝ) ≠ 0),
        constantLikelihood (Fin 1) ℝ e (1 : ℝ) = 1 := by
    refine Finset.prod_eq_one fun e _ ↦ ?_
    exact constantLikelihood_of_ne_zero one_ne_zero
  rw [hprod, ite_self, add_zero, inv_one, ENNReal.toReal_one, one_mul]
  norm_num

/-- Every entry of `errataUnitCredibility N` is strictly positive. -/
theorem errataUnitCredibility_pos {N : ℕ} (i j : Fin N) :
    0 < errataUnitCredibility N i j := by
  rw [errataUnitCredibility_apply]
  exact one_pos

/-- Row-normalizing any row-stochastic structure matrix `Γ` against `errataUnitCredibility N`
recovers `Γ` identically. -/
theorem socialLearningMatrix_errataUnitCredibility_of_mem_rowStochastic {N : ℕ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ : Γ ∈ Matrix.rowStochastic ℝ (Fin N)) :
    socialLearningMatrix Γ (errataUnitCredibility N) = Γ := by
  ext i j
  have hsum : ∑ l : Fin N, Γ i l * errataUnitCredibility N i l = 1 := by
    simp_rw [errataUnitCredibility_apply, mul_one]
    exact Matrix.sum_row_of_mem_rowStochastic hΓ i
  rw [socialLearningMatrix_apply, hsum]
  norm_num

/-! ### 1. Omitted nonnegativity hypothesis in social-learning reachability -/

/-- Signed `2 × 2` structure matrix `[[-4, 0], [-1, 2]]` witnessing that pairwise reachability of
`Γ` does not pass to `socialLearningMatrix Γ C` without `0 ≤ Γ`. -/
def errataSignedStructureMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => -4
    | ⟨0, _⟩, ⟨1, _⟩ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => -1
    | ⟨1, _⟩, ⟨1, _⟩ => 2

lemma errataSignedStructureMatrix_def :
    errataSignedStructureMatrix =
      Matrix.of fun i j ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => -4
        | ⟨0, _⟩, ⟨1, _⟩ => 0
        | ⟨1, _⟩, ⟨0, _⟩ => -1
        | ⟨1, _⟩, ⟨1, _⟩ => 2 :=
  rfl

@[simp, grind =] lemma errataSignedStructureMatrix_apply_00 :
    errataSignedStructureMatrix 0 0 = -4 := rfl
@[simp, grind =] lemma errataSignedStructureMatrix_apply_01 :
    errataSignedStructureMatrix 0 1 = 0 := rfl
@[simp, grind =] lemma errataSignedStructureMatrix_apply_10 :
    errataSignedStructureMatrix 1 0 = -1 := rfl
@[simp, grind =] lemma errataSignedStructureMatrix_apply_11 :
    errataSignedStructureMatrix 1 1 = 2 := rfl

/-- The square of `errataSignedStructureMatrix` has entries `16, 0, 2, 4`. -/
theorem errataSignedStructureMatrix_sq_entries :
    (errataSignedStructureMatrix ^ 2) 0 0 = 16 ∧
      (errataSignedStructureMatrix ^ 2) 0 1 = 0 ∧
      (errataSignedStructureMatrix ^ 2) 1 0 = 2 ∧
      (errataSignedStructureMatrix ^ 2) 1 1 = 4 := by
  simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    errataSignedStructureMatrix_apply_00, errataSignedStructureMatrix_apply_01,
    errataSignedStructureMatrix_apply_10, errataSignedStructureMatrix_apply_11]
  norm_num

/-- Every pair `(i, j)` in `Fin 2` satisfies `Matrix.HasAccess` in at least one direction for
`errataSignedStructureMatrix`. -/
theorem errataSignedStructureMatrix_hasAccess_or (i j : Fin 2) :
    Matrix.HasAccess errataSignedStructureMatrix i j ∨
      Matrix.HasAccess errataSignedStructureMatrix j i := by
  obtain ⟨h00, _, h10, h11⟩ := errataSignedStructureMatrix_sq_entries
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact Or.inl ⟨2, by omega, by rw [h00]; norm_num⟩
  · exact Or.inr ⟨2, by omega, by rw [h10]; norm_num⟩
  · exact Or.inl ⟨2, by omega, by rw [h10]; norm_num⟩
  · exact Or.inl ⟨2, by omega, by rw [h11]; norm_num⟩

/-- Every pair `(i, j)` in `Fin 2` admits a directed chain of strictly positive path-product in at
least one direction for `errataSignedStructureMatrix`. -/
theorem errataSignedStructureMatrix_pos_path_prod_or (i j : Fin 2) :
    (∃ k : ℕ, ∃ v : Fin (k + 2) → Fin 2,
        v 0 = i ∧ v (Fin.last (k + 1)) = j ∧
          0 < ∏ l : Fin (k + 1), errataSignedStructureMatrix (v l.castSucc) (v l.succ)) ∨
      (∃ k : ℕ, ∃ v : Fin (k + 2) → Fin 2,
        v 0 = j ∧ v (Fin.last (k + 1)) = i ∧
          0 < ∏ l : Fin (k + 1), errataSignedStructureMatrix (v l.castSucc) (v l.succ)) := by
  have h00 : ∃ k : ℕ, ∃ v : Fin (k + 2) → Fin 2,
      v 0 = 0 ∧ v (Fin.last (k + 1)) = 0 ∧
        0 < ∏ l : Fin (k + 1), errataSignedStructureMatrix (v l.castSucc) (v l.succ) := by
    refine ⟨1, ![0, 0, 0], rfl, rfl, ?_⟩
    simp [Fin.prod_univ_two]
  have h10 : ∃ k : ℕ, ∃ v : Fin (k + 2) → Fin 2,
      v 0 = 1 ∧ v (Fin.last (k + 1)) = 0 ∧
        0 < ∏ l : Fin (k + 1), errataSignedStructureMatrix (v l.castSucc) (v l.succ) := by
    refine ⟨1, ![1, 0, 0], rfl, rfl, ?_⟩
    simp [Fin.prod_univ_two]
  have h11 : ∃ k : ℕ, ∃ v : Fin (k + 2) → Fin 2,
      v 0 = 1 ∧ v (Fin.last (k + 1)) = 1 ∧
        0 < ∏ l : Fin (k + 1), errataSignedStructureMatrix (v l.castSucc) (v l.succ) := by
    refine ⟨0, ![1, 1], rfl, rfl, ?_⟩
    simp
  fin_cases i <;> fin_cases j
  · exact Or.inl h00
  · exact Or.inr h10
  · exact Or.inl h10
  · exact Or.inl h11

/-- Entries of `socialLearningMatrix errataSignedStructureMatrix (errataUnitCredibility 2)` equal
`[[1, 0], [-1, 2]]`. -/
theorem socialLearningMatrix_errataSignedStructureMatrix_entries :
    let Λ := socialLearningMatrix errataSignedStructureMatrix (errataUnitCredibility 2)
    Λ 0 0 = 1 ∧ Λ 0 1 = 0 ∧ Λ 1 0 = -1 ∧ Λ 1 1 = 2 := by
  simp only [socialLearningMatrix_apply, Fin.sum_univ_two, Fin.isValue,
    errataUnitCredibility_apply, mul_one,
    errataSignedStructureMatrix_apply_00, errataSignedStructureMatrix_apply_01,
    errataSignedStructureMatrix_apply_10, errataSignedStructureMatrix_apply_11]
  norm_num

/-- Closed form for all powers `m : ℕ` of
`socialLearningMatrix errataSignedStructureMatrix (errataUnitCredibility 2)`. -/
theorem socialLearningMatrix_errataSignedStructureMatrix_pow (m : ℕ) :
    let Λ := socialLearningMatrix errataSignedStructureMatrix (errataUnitCredibility 2)
    (Λ ^ m) 0 0 = 1 ∧ (Λ ^ m) 0 1 = 0 ∧
      (Λ ^ m) 1 0 = 1 - (2 : ℝ) ^ m ∧ (Λ ^ m) 1 1 = (2 : ℝ) ^ m := by
  dsimp only
  obtain ⟨h00, h01, h10, h11⟩ := socialLearningMatrix_errataSignedStructureMatrix_entries
  set Λ := socialLearningMatrix errataSignedStructureMatrix (errataUnitCredibility 2)
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨ih00, ih01, ih10, ih11⟩ := ih
    simp only [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      ih00, ih01, ih10, ih11, h00, h01, h10, h11]
    refine ⟨by ring, by ring, by ring, by ring⟩

/-- Neither `0` accesses `1` nor `1` accesses `0` via positive powers of
`socialLearningMatrix errataSignedStructureMatrix (errataUnitCredibility 2)`. -/
theorem not_hasAccess_or_socialLearningMatrix_errataSignedStructureMatrix :
    let Λ := socialLearningMatrix errataSignedStructureMatrix (errataUnitCredibility 2)
    ¬ (Matrix.HasAccess Λ 0 1 ∨ Matrix.HasAccess Λ 1 0) := by
  dsimp only
  rintro (h01 | h10)
  · rw [Matrix.hasAccess_def] at h01
    obtain ⟨m, _, hm⟩ := h01
    have hpow := (socialLearningMatrix_errataSignedStructureMatrix_pow m).2.1
    linarith
  · rw [Matrix.hasAccess_def] at h10
    obtain ⟨m, hm1, hm⟩ := h10
    have hpow := (socialLearningMatrix_errataSignedStructureMatrix_pow m).2.2.1
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm1
    linarith

private lemma errataSignedLambda_path_sign :
    let Λ := socialLearningMatrix errataSignedStructureMatrix (errataUnitCredibility 2)
    let s : Fin 2 → ℝ := ![1, -1]
    ∀ (k : ℕ) (v : Fin (k + 2) → Fin 2),
      (v 0 = 0 → v (Fin.last (k + 1)) = 1 →
        ∏ l : Fin (k + 1), Λ (v l.castSucc) (v l.succ) = 0) ∧
      0 ≤ s (v 0) * s (v (Fin.last (k + 1))) *
        ∏ l : Fin (k + 1), Λ (v l.castSucc) (v l.succ) := by
  dsimp only
  obtain ⟨h00, h01, h10, h11⟩ := socialLearningMatrix_errataSignedStructureMatrix_entries
  set Λ := socialLearningMatrix errataSignedStructureMatrix (errataUnitCredibility 2)
  set s : Fin 2 → ℝ := ![1, -1]
  have hedge : ∀ a b : Fin 2, 0 ≤ s a * s b * Λ a b := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [s, h00, h01, h10, h11]
  have hsq : ∀ a : Fin 2, s a * s a = 1 := by
    intro a; fin_cases a <;> simp [s]
  intro k
  induction k with
  | zero =>
    intro v
    have hprod0 : (∏ l : Fin 1, Λ (v l.castSucc) (v l.succ)) = Λ (v 0) (v 1) :=
      Fin.prod_univ_one _
    have hlast0 : (Fin.last 1 : Fin 2) = 1 := rfl
    rw [hprod0, hlast0]
    refine ⟨fun hv0 hv1 ↦ ?_, hedge (v 0) (v 1)⟩
    rw [hv0, hv1, h01]
  | succ k ih =>
    intro v
    rw [Fin.prod_univ_castSucc]
    let v' : Fin (k + 2) → Fin 2 := fun i ↦ v i.castSucc
    obtain ⟨ih_zero, ih_sign⟩ := ih v'
    have hv'0 : v' 0 = v 0 := rfl
    have hv'last : v' (Fin.last (k + 1)) = v (Fin.last (k + 1)).castSucc := rfl
    have hsucc : (Fin.last (k + 1)).succ = Fin.last (k + 2) := rfl
    have hprod_eq :
        (∏ i : Fin (k + 1), Λ (v i.castSucc.castSucc) (v i.castSucc.succ)) =
          ∏ l : Fin (k + 1), Λ (v' l.castSucc) (v' l.succ) :=
      Finset.prod_congr rfl fun i _ ↦ by dsimp only [v']; rw [Fin.castSucc_succ]
    rw [hprod_eq, hsucc, ← hv'last]
    refine ⟨fun hv0 hvlast ↦ ?_, ?_⟩
    · by_cases hm : v' (Fin.last (k + 1)) = 0
      · rw [hm, hvlast, h01, mul_zero]
      · have hm1 : v' (Fin.last (k + 1)) = 1 := by omega
        rw [ih_zero hv0 hm1, zero_mul]
    · set m := v' (Fin.last (k + 1))
      set P := ∏ l : Fin (k + 1), Λ (v' l.castSucc) (v' l.succ)
      have heq :
          s (v 0) * s (v (Fin.last (k + 2))) * (P * Λ m (v (Fin.last (k + 2)))) =
            (s (v' 0) * s m * P) *
              (s m * s (v (Fin.last (k + 2))) * Λ m (v (Fin.last (k + 2)))) := by
        calc
          s (v 0) * s (v (Fin.last (k + 2))) * (P * Λ m (v (Fin.last (k + 2))))
              = s (v' 0) * (s m * s m) * s (v (Fin.last (k + 2))) * P *
                  Λ m (v (Fin.last (k + 2))) := by
                rw [hv'0, hsq m]; ring
          _ = (s (v' 0) * s m * P) *
                (s m * s (v (Fin.last (k + 2))) * Λ m (v (Fin.last (k + 2)))) := by
                ring
      rw [heq]
      exact mul_nonneg ih_sign (hedge m (v (Fin.last (k + 2))))

/-- Neither `(0, 1)` nor `(1, 0)` admits a directed chain of strictly positive path-product in
`socialLearningMatrix errataSignedStructureMatrix (errataUnitCredibility 2)`. -/
theorem not_pos_path_prod_or_socialLearningMatrix_errataSignedStructureMatrix :
    let Λ := socialLearningMatrix errataSignedStructureMatrix (errataUnitCredibility 2)
    ¬ ((∃ k : ℕ, ∃ v : Fin (k + 2) → Fin 2,
          v 0 = 0 ∧ v (Fin.last (k + 1)) = 1 ∧
            0 < ∏ l : Fin (k + 1), Λ (v l.castSucc) (v l.succ)) ∨
        (∃ k : ℕ, ∃ v : Fin (k + 2) → Fin 2,
          v 0 = 1 ∧ v (Fin.last (k + 1)) = 0 ∧
            0 < ∏ l : Fin (k + 1), Λ (v l.castSucc) (v l.succ))) := by
  dsimp only
  rintro (⟨k, v, hv0, hv1, hpos⟩ | ⟨k, v, hv0, hv1, hpos⟩)
  · have hzero := (errataSignedLambda_path_sign k v).1 hv0 hv1
    linarith
  · have hsign := (errataSignedLambda_path_sign k v).2
    rw [hv0, hv1] at hsign
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at hsign
    linarith

/-- Self-contained counterexample showing that without `0 ≤ Γ`, a signed `2 × 2` structure matrix
`Γ` and a genuine strictly positive `credibilityMatrix` `C` can satisfy both `Matrix.HasAccess`
and positive path-product reachability between all pairs in `Γ` while failing both in
`socialLearningMatrix Γ C`. -/
theorem errata_signed_structure_reachability_counterexample :
    let C := credibilityMatrix Measure.count excessConceptPenalty (constantLikelihood (Fin 1) ℝ)
      (N := 2) (fun _ _ ↦ (1 : ℝ)) (1 / 2)
    let Λ := socialLearningMatrix errataSignedStructureMatrix C
    (∀ i j : Fin 2, C i j = 1) ∧
      (∀ i j : Fin 2, 0 < C i j) ∧
      (∀ i j : Fin 2,
        Matrix.HasAccess errataSignedStructureMatrix i j ∨
          Matrix.HasAccess errataSignedStructureMatrix j i) ∧
      (∀ i j : Fin 2,
        (∃ k : ℕ, ∃ v : Fin (k + 2) → Fin 2,
            v 0 = i ∧ v (Fin.last (k + 1)) = j ∧
              0 < ∏ l : Fin (k + 1), errataSignedStructureMatrix (v l.castSucc) (v l.succ)) ∨
          (∃ k : ℕ, ∃ v : Fin (k + 2) → Fin 2,
            v 0 = j ∧ v (Fin.last (k + 1)) = i ∧
              0 < ∏ l : Fin (k + 1), errataSignedStructureMatrix (v l.castSucc) (v l.succ))) ∧
      ¬ (Matrix.HasAccess Λ 0 1 ∨ Matrix.HasAccess Λ 1 0) ∧
      ¬ ((∃ k : ℕ, ∃ v : Fin (k + 2) → Fin 2,
            v 0 = 0 ∧ v (Fin.last (k + 1)) = 1 ∧
              0 < ∏ l : Fin (k + 1), Λ (v l.castSucc) (v l.succ)) ∨
          (∃ k : ℕ, ∃ v : Fin (k + 2) → Fin 2,
            v 0 = 1 ∧ v (Fin.last (k + 1)) = 0 ∧
              0 < ∏ l : Fin (k + 1), Λ (v l.castSucc) (v l.succ))) :=
  ⟨errataUnitCredibility_apply,
    errataUnitCredibility_pos,
    errataSignedStructureMatrix_hasAccess_or,
    errataSignedStructureMatrix_pos_path_prod_or,
    not_hasAccess_or_socialLearningMatrix_errataSignedStructureMatrix,
    not_pos_path_prod_or_socialLearningMatrix_errataSignedStructureMatrix⟩

private lemma socialLearningMatrix_entry_pos_of_nonneg {N : ℕ} {Γ C : Matrix (Fin N) (Fin N) ℝ}
    (hΓ : ∀ i j, 0 ≤ Γ i j) (hC : ∀ i j, 0 < C i j) {i j : Fin N} (hij : 0 < Γ i j) :
    0 < socialLearningMatrix Γ C i j := by
  have hs : 0 < ∑ l : Fin N, Γ i l * C i l :=
    Finset.sum_pos' (fun l _ ↦ mul_nonneg (hΓ i l) (hC i l).le)
      ⟨j, Finset.mem_univ j, mul_pos hij (hC i j)⟩
  rw [socialLearningMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hs.ne']
  exact div_pos (mul_pos hij (hC i j)) hs

private lemma socialLearningMatrix_pow_pos_of_nonneg {N : ℕ} {Γ C : Matrix (Fin N) (Fin N) ℝ}
    (hΓ : ∀ i j, 0 ≤ Γ i j) (hC : ∀ i j, 0 < C i j) :
    ∀ {m : ℕ} {i j : Fin N}, 0 < (Γ ^ m) i j → 0 < (socialLearningMatrix Γ C ^ m) i j := by
  have hΛ_nn : ∀ a b, 0 ≤ socialLearningMatrix Γ C a b := fun a b ↦ by
    rw [socialLearningMatrix_apply]
    split_ifs
    · positivity
    · exact div_nonneg (mul_nonneg (hΓ a b) (hC a b).le)
        (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hΓ a l) (hC a l).le)
  intro m
  induction m with
  | zero =>
    intro i j hij
    by_cases h : i = j
    · subst h; simp
    · simp [h] at hij
  | succ m ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply] at hij ⊢
    obtain ⟨k, _, hk⟩ := (Finset.sum_pos_iff_of_nonneg fun k _ ↦
      mul_nonneg (Matrix.pow_apply_nonneg hΓ m i k) (hΓ k j)).mp hij
    have hmk : 0 < (Γ ^ m) i k :=
      lt_of_le_of_ne (Matrix.pow_apply_nonneg hΓ m i k) fun h0 ↦ by
        rw [← h0, zero_mul] at hk; exact lt_irrefl _ hk
    have hkj : 0 < Γ k j :=
      lt_of_le_of_ne (hΓ k j) fun h0 ↦ by
        rw [← h0, mul_zero] at hk; exact lt_irrefl _ hk
    exact Finset.sum_pos'
      (fun l _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hΛ_nn m i l) (hΛ_nn l j))
      ⟨k, Finset.mem_univ k,
        mul_pos (ih hmk) (socialLearningMatrix_entry_pos_of_nonneg hΓ hC hkj)⟩

/-- Repaired reachability transfer: when `Γ` is entrywise nonnegative and `C` is entrywise strictly
positive, pairwise `Matrix.HasAccess` in `Γ` implies pairwise `Matrix.HasAccess` in
`socialLearningMatrix Γ C`. -/
theorem errata_socialLearningMatrix_hasAccess_or_of_nonneg {N : ℕ}
    {Γ C : Matrix (Fin N) (Fin N) ℝ} (hΓ : ∀ i j, 0 ≤ Γ i j) (hC : ∀ i j, 0 < C i j)
    (hacc : ∀ i j, Matrix.HasAccess Γ i j ∨ Matrix.HasAccess Γ j i) (i j : Fin N) :
    Matrix.HasAccess (socialLearningMatrix Γ C) i j ∨
      Matrix.HasAccess (socialLearningMatrix Γ C) j i := by
  rcases hacc i j with ⟨m, hm1, hm⟩ | ⟨m, hm1, hm⟩
  · exact Or.inl ⟨m, hm1, socialLearningMatrix_pow_pos_of_nonneg hΓ hC hm⟩
  · exact Or.inr ⟨m, hm1, socialLearningMatrix_pow_pos_of_nonneg hΓ hC hm⟩

/-! ### 2. Printed lower-bound expression when `N * m_γ > 1` -/

/-- Whenever `0 < N`, `0 < m_γ`, `0 < c_min`, and `1 < N * m_γ`, the expression
`min (1 / N) (m_γ * c_min / (N * (1 - N * m_γ)))` is strictly negative. -/
theorem errata_printed_lambda_lower_bound_neg_of_one_lt {N : ℕ} {m_γ c_min : ℝ}
    (hN : 0 < N) (hm : 0 < m_γ) (hc : 0 < c_min) (hNm : 1 < (N : ℝ) * m_γ) :
    min (1 / (N : ℝ)) (m_γ * c_min / ((N : ℝ) * (1 - (N : ℝ) * m_γ))) < 0 := by
  have hden : (N : ℝ) * (1 - (N : ℝ) * m_γ) < 0 :=
    mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hN) (by linarith)
  exact min_lt_iff.mpr (Or.inr (div_neg_of_pos_of_neg (mul_pos hm hc) hden))

/-- Concrete `2 × 2` witness with `Γ = 1`, `m_γ = 1`, and `c_min = 1 / 2`: the printed lower-bound
formula evaluates to `-1 / 4 < 0`, whereas `socialLearningMatrix_ge_of_bounds` yields the strictly
positive uniform lower bound `1 / 4`. -/
theorem errata_printed_lambda_lower_bound_neg_witness :
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let C := errataUnitCredibility 2
    (∀ i j : Fin 2, 0 < Γ i j) ∧
      (∀ i j : Fin 2, 1 ≤ Γ i j) ∧
      Γ 0 0 = 1 ∧
      min ((1 : ℝ) / 2) (1 * (1 / 2) / (2 * (1 - 2 * 1))) = -1 / 4 ∧
      (-1 : ℝ) / 4 < 0 ∧
      (∀ i j : Fin 2, (1 : ℝ) / 4 ≤ socialLearningMatrix Γ C i j) := by
  refine ⟨fun _ _ ↦ one_pos, fun _ _ ↦ le_rfl, rfl, by norm_num, by norm_num, fun i j ↦ ?_⟩
  have hbound := socialLearningMatrix_ge_of_bounds (N := 2) (by omega)
    (Γ := Matrix.of fun _ _ ↦ (1 : ℝ)) (C := errataUnitCredibility 2)
    (γ_min := 1) (γ_max := 1) (c_min := 1 / 2) (c_max := 1)
    one_pos (by norm_num) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    (fun a b ↦ by rw [errataUnitCredibility_apply]; norm_num)
    (fun a b ↦ by rw [errataUnitCredibility_apply]) i j
  exact le_trans (by norm_num) hbound

/-! ### 3. Unweighted Euclidean norm expansion on the complementary invariant subspace -/

/-- Strictly positive `3 × 3` row-stochastic matrix
`[[1/20, 1/20, 9/10], [1/20, 1/20, 9/10], [9/10, 1/20, 1/20]]` whose action on its complementary
eigen-subspace `𝒲` strictly expands the unweighted Euclidean norm. -/
noncomputable def errataThreeByThreeMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1 / 20
    | ⟨0, _⟩, ⟨1, _⟩ => 1 / 20
    | ⟨0, _⟩, ⟨2, _⟩ => 9 / 10
    | ⟨1, _⟩, ⟨0, _⟩ => 1 / 20
    | ⟨1, _⟩, ⟨1, _⟩ => 1 / 20
    | ⟨1, _⟩, ⟨2, _⟩ => 9 / 10
    | ⟨2, _⟩, ⟨0, _⟩ => 9 / 10
    | ⟨2, _⟩, ⟨1, _⟩ => 1 / 20
    | ⟨2, _⟩, ⟨2, _⟩ => 1 / 20

lemma errataThreeByThreeMatrix_def :
    errataThreeByThreeMatrix =
      Matrix.of fun i j ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 1 / 20
        | ⟨0, _⟩, ⟨1, _⟩ => 1 / 20
        | ⟨0, _⟩, ⟨2, _⟩ => 9 / 10
        | ⟨1, _⟩, ⟨0, _⟩ => 1 / 20
        | ⟨1, _⟩, ⟨1, _⟩ => 1 / 20
        | ⟨1, _⟩, ⟨2, _⟩ => 9 / 10
        | ⟨2, _⟩, ⟨0, _⟩ => 9 / 10
        | ⟨2, _⟩, ⟨1, _⟩ => 1 / 20
        | ⟨2, _⟩, ⟨2, _⟩ => 1 / 20 :=
  rfl

@[simp, grind =] lemma errataThreeByThreeMatrix_apply_00 :
    errataThreeByThreeMatrix 0 0 = 1 / 20 := rfl
@[simp, grind =] lemma errataThreeByThreeMatrix_apply_01 :
    errataThreeByThreeMatrix 0 1 = 1 / 20 := rfl
@[simp, grind =] lemma errataThreeByThreeMatrix_apply_02 :
    errataThreeByThreeMatrix 0 2 = 9 / 10 := rfl
@[simp, grind =] lemma errataThreeByThreeMatrix_apply_10 :
    errataThreeByThreeMatrix 1 0 = 1 / 20 := rfl
@[simp, grind =] lemma errataThreeByThreeMatrix_apply_11 :
    errataThreeByThreeMatrix 1 1 = 1 / 20 := rfl
@[simp, grind =] lemma errataThreeByThreeMatrix_apply_12 :
    errataThreeByThreeMatrix 1 2 = 9 / 10 := rfl
@[simp, grind =] lemma errataThreeByThreeMatrix_apply_20 :
    errataThreeByThreeMatrix 2 0 = 9 / 10 := rfl
@[simp, grind =] lemma errataThreeByThreeMatrix_apply_21 :
    errataThreeByThreeMatrix 2 1 = 1 / 20 := rfl
@[simp, grind =] lemma errataThreeByThreeMatrix_apply_22 :
    errataThreeByThreeMatrix 2 2 = 1 / 20 := rfl

/-- Every entry of `errataThreeByThreeMatrix` is bounded below by `1 / 20`. -/
theorem errataThreeByThreeMatrix_ge_one_twentieth (i j : Fin 3) :
    (1 : ℝ) / 20 ≤ errataThreeByThreeMatrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num

/-- `errataThreeByThreeMatrix` is row-stochastic. -/
theorem errataThreeByThreeMatrix_mem_rowStochastic :
    errataThreeByThreeMatrix ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ le_trans (by norm_num) (errataThreeByThreeMatrix_ge_one_twentieth i j),
    fun i ↦ ?_⟩
  fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num

/-- `errataThreeByThreeMatrix` is realized as `socialLearningMatrix` of itself with the genuine
credibility matrix `errataUnitCredibility 3`. -/
theorem socialLearningMatrix_errataThreeByThreeMatrix :
    socialLearningMatrix errataThreeByThreeMatrix (errataUnitCredibility 3) =
      errataThreeByThreeMatrix :=
  socialLearningMatrix_errataUnitCredibility_of_mem_rowStochastic
    errataThreeByThreeMatrix_mem_rowStochastic

/-- Counterexample on `errataThreeByThreeMatrix`: with stationary left `1`-eigenvector
`π = ![343 / 740, 37 / 740, 360 / 740]`, the vector `w = ![360, 0, -343]` lies in the complementary
invariant subspace `{x | π ⬝ᵥ x = 0}` (spanned by the `0`- and `-17 / 20`-eigenvectors of
`errataThreeByThreeMatrix`), yet `errataThreeByThreeMatrix *ᵥ w` has strictly larger unweighted
Euclidean norm than `w`, while its oscillation contracts by `1 - 3 * (1 / 20) = 17 / 20`. -/
theorem errataThreeByThreeMatrix_unweighted_l2_expansion :
    let C := credibilityMatrix Measure.count excessConceptPenalty (constantLikelihood (Fin 1) ℝ)
      (N := 3) (fun _ _ ↦ (1 : ℝ)) (1 / 2)
    let π : Fin 3 → ℝ := ![343 / 740, 37 / 740, 360 / 740]
    let w : Fin 3 → ℝ := ![360, 0, -343]
    socialLearningMatrix errataThreeByThreeMatrix C = errataThreeByThreeMatrix ∧
      errataThreeByThreeMatrix ∈ Matrix.rowStochastic ℝ (Fin 3) ∧
      (∀ i j : Fin 3, (1 : ℝ) / 20 ≤ errataThreeByThreeMatrix i j) ∧
      (∀ i : Fin 3, 0 < π i) ∧
      ∑ i : Fin 3, π i = 1 ∧
      π ᵥ* errataThreeByThreeMatrix = π ∧
      π ⬝ᵥ w = 0 ∧
      π ⬝ᵥ (errataThreeByThreeMatrix *ᵥ w) = 0 ∧
      errataThreeByThreeMatrix *ᵥ ![1, -19, 1] = 0 ∧
      errataThreeByThreeMatrix *ᵥ ![18, 18, -19] = (-17 / 20 : ℝ) • ![18, 18, -19] ∧
      w = (18 : ℝ) • ![1, -19, 1] + (19 : ℝ) • ![18, 18, -19] ∧
      ∑ i : Fin 3, w i ^ 2 < ∑ i : Fin 3, (errataThreeByThreeMatrix *ᵥ w) i ^ 2 ∧
      (∀ i j : Fin 3,
        |(errataThreeByThreeMatrix *ᵥ w) i - (errataThreeByThreeMatrix *ᵥ w) j| ≤
          (1 - 3 * (1 / 20)) * |w 0 - w 2|) := by
  refine ⟨socialLearningMatrix_errataThreeByThreeMatrix,
    errataThreeByThreeMatrix_mem_rowStochastic,
    errataThreeByThreeMatrix_ge_one_twentieth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> norm_num
  · simp [dotProduct, Fin.sum_univ_three]; norm_num
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · ext i; fin_cases i <;> norm_num
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

/-! ### 4. Inhomogeneous and endogenous consensus limits versus `K^0_ℳ` -/

/-- First `2 × 2` social learning matrix `[[1/2, 1/2], [1/4, 3/4]]` for the inhomogeneous consensus
counterexample. -/
noncomputable def errataInhomogMatrixZero : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1 / 2
    | ⟨0, _⟩, ⟨1, _⟩ => 1 / 2
    | ⟨1, _⟩, ⟨0, _⟩ => 1 / 4
    | ⟨1, _⟩, ⟨1, _⟩ => 3 / 4

lemma errataInhomogMatrixZero_def :
    errataInhomogMatrixZero =
      Matrix.of fun i j ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 1 / 2
        | ⟨0, _⟩, ⟨1, _⟩ => 1 / 2
        | ⟨1, _⟩, ⟨0, _⟩ => 1 / 4
        | ⟨1, _⟩, ⟨1, _⟩ => 3 / 4 :=
  rfl

@[simp, grind =] lemma errataInhomogMatrixZero_apply_00 :
    errataInhomogMatrixZero 0 0 = 1 / 2 := rfl
@[simp, grind =] lemma errataInhomogMatrixZero_apply_01 :
    errataInhomogMatrixZero 0 1 = 1 / 2 := rfl
@[simp, grind =] lemma errataInhomogMatrixZero_apply_10 :
    errataInhomogMatrixZero 1 0 = 1 / 4 := rfl
@[simp, grind =] lemma errataInhomogMatrixZero_apply_11 :
    errataInhomogMatrixZero 1 1 = 3 / 4 := rfl

/-- Second `2 × 2` social learning matrix `[[3/4, 1/4], [1/2, 1/2]]` for the inhomogeneous
consensus counterexample. -/
noncomputable def errataInhomogMatrixOne : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 3 / 4
    | ⟨0, _⟩, ⟨1, _⟩ => 1 / 4
    | ⟨1, _⟩, ⟨0, _⟩ => 1 / 2
    | ⟨1, _⟩, ⟨1, _⟩ => 1 / 2

lemma errataInhomogMatrixOne_def :
    errataInhomogMatrixOne =
      Matrix.of fun i j ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 3 / 4
        | ⟨0, _⟩, ⟨1, _⟩ => 1 / 4
        | ⟨1, _⟩, ⟨0, _⟩ => 1 / 2
        | ⟨1, _⟩, ⟨1, _⟩ => 1 / 2 :=
  rfl

@[simp, grind =] lemma errataInhomogMatrixOne_apply_00 :
    errataInhomogMatrixOne 0 0 = 3 / 4 := rfl
@[simp, grind =] lemma errataInhomogMatrixOne_apply_01 :
    errataInhomogMatrixOne 0 1 = 1 / 4 := rfl
@[simp, grind =] lemma errataInhomogMatrixOne_apply_10 :
    errataInhomogMatrixOne 1 0 = 1 / 2 := rfl
@[simp, grind =] lemma errataInhomogMatrixOne_apply_11 :
    errataInhomogMatrixOne 1 1 = 1 / 2 := rfl

/-- Inhomogeneous deterministic trajectory `K^{t+1} = Λ_t *ᵥ K^t` starting from `K^0 = ![0, 1]`
with `Λ_0 = errataInhomogMatrixZero` and `Λ_t = errataInhomogMatrixOne` for `t ≥ 1`. -/
noncomputable def errataInhomogTrajectory : ℕ → Fin 2 → ℝ
  | 0 => ![0, 1]
  | t + 1 =>
      (if t = 0 then errataInhomogMatrixZero else errataInhomogMatrixOne) *ᵥ
        errataInhomogTrajectory t

@[simp, grind =] lemma errataInhomogTrajectory_zero :
    errataInhomogTrajectory 0 = ![0, 1] := rfl

lemma errataInhomogTrajectory_succ (t : ℕ) :
    errataInhomogTrajectory (t + 1) =
      (if t = 0 then errataInhomogMatrixZero else errataInhomogMatrixOne) *ᵥ
        errataInhomogTrajectory t :=
  rfl

/-- Exact closed form of `errataInhomogTrajectory (n + 1)` for all `n : ℕ`. -/
theorem errataInhomogTrajectory_succ_eq (n : ℕ) :
    errataInhomogTrajectory (n + 1) =
      ![(7 : ℝ) / 12, 7 / 12] + ((1 / 4 : ℝ) ^ n) • ![-1 / 12, 1 / 6] := by
  induction n with
  | zero =>
    ext i
    fin_cases i <;>
      simp [errataInhomogTrajectory_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  | succ n ih =>
    rw [errataInhomogTrajectory_succ, ite_eq_right_iff.mpr (by omega), ih]
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_succ] <;>
      ring

/-- Both `errataInhomogMatrixZero` and `errataInhomogMatrixOne` are genuine row-stochastic
`socialLearningMatrix` instances with entries `≥ 1 / 4`, yet `errataInhomogTrajectory` converges to
`![7 / 12, 7 / 12]` rather than the `Λ₀`-invariant consensus projection `![2 / 3, 2 / 3]` of
`K^0 = ![0, 1]`. -/
theorem errata_inhomogeneous_consensus_limit_ne_initial_projection :
    let C := errataUnitCredibility 2
    let π₀ : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let π₁ : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let K0_M : Fin 2 → ℝ := ![2 / 3, 2 / 3]
    let K0_W : Fin 2 → ℝ := ![-2 / 3, 1 / 3]
    errataInhomogMatrixZero ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      errataInhomogMatrixOne ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      socialLearningMatrix errataInhomogMatrixZero C = errataInhomogMatrixZero ∧
      socialLearningMatrix errataInhomogMatrixOne C = errataInhomogMatrixOne ∧
      (∀ i j : Fin 2, (1 : ℝ) / 4 ≤ errataInhomogMatrixZero i j) ∧
      (∀ i j : Fin 2, (1 : ℝ) / 4 ≤ errataInhomogMatrixOne i j) ∧
      π₀ ᵥ* errataInhomogMatrixZero = π₀ ∧
      ∑ i : Fin 2, π₀ i = 1 ∧
      errataInhomogTrajectory 0 = K0_M + K0_W ∧
      errataInhomogMatrixZero *ᵥ K0_M = K0_M ∧
      π₀ ⬝ᵥ K0_W = 0 ∧
      errataInhomogTrajectory 1 = ![1 / 2, 3 / 4] ∧
      π₁ ᵥ* errataInhomogMatrixOne = π₁ ∧
      ∑ i : Fin 2, π₁ i = 1 ∧
      (∀ t : ℕ, 1 ≤ t → π₁ ⬝ᵥ errataInhomogTrajectory t = 7 / 12) ∧
      Tendsto errataInhomogTrajectory atTop (nhds ![(7 : ℝ) / 12, 7 / 12]) ∧
      ![(7 : ℝ) / 12, 7 / 12] ≠ K0_M := by
  have hst0 : errataInhomogMatrixZero ∈ Matrix.rowStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num, fun i ↦ ?_⟩
    fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
  have hst1 : errataInhomogMatrixOne ∈ Matrix.rowStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num, fun i ↦ ?_⟩
    fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
  refine ⟨hst0, hst1,
    socialLearningMatrix_errataUnitCredibility_of_mem_rowStochastic hst0,
    socialLearningMatrix_errataUnitCredibility_of_mem_rowStochastic hst1,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · ext i; fin_cases i <;> norm_num
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · simp [dotProduct, Fin.sum_univ_two]; norm_num
  · ext i; fin_cases i <;> simp [errataInhomogTrajectory_succ_eq] <;> norm_num
  · ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · intro t ht
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [errataInhomogTrajectory_succ_eq]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  · rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simp_rw [errataInhomogTrajectory_succ_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simpa using tendsto_const_nhds.add (hpow.mul_const _)
  · intro h
    have h0 := congrFun h 0
    norm_num at h0

/-- Endogenous idealized trajectory on `Fin 2 → Fin 1 → ℝ` driven by the constant positive
structure matrix `Γ = 1` and state-dependent `credibilityMatrix` with `constantLikelihood (Fin 1) ℝ`
and `c_min = 1 / 2`, starting from `K^0 = ![fun _ ↦ 0, fun _ ↦ 1]`. -/
noncomputable def errataEndogTrajectory : ℕ → Fin 2 → Fin 1 → ℝ
  | 0 => ![fun _ ↦ 0, fun _ ↦ 1]
  | t + 1 =>
      let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
      let C := credibilityMatrix Measure.count excessConceptPenalty
        (constantLikelihood (Fin 1) ℝ) (errataEndogTrajectory t) (1 / 2)
      oneStepIdeal (socialLearningMatrix Γ C) (errataEndogTrajectory t)

@[simp, grind =] lemma errataEndogTrajectory_zero :
    errataEndogTrajectory 0 = ![fun _ ↦ 0, fun _ ↦ 1] := rfl

lemma errataEndogTrajectory_succ (t : ℕ) :
    errataEndogTrajectory (t + 1) =
      oneStepIdeal
        (socialLearningMatrix (Matrix.of fun _ _ ↦ 1)
          (credibilityMatrix Measure.count excessConceptPenalty
            (constantLikelihood (Fin 1) ℝ) (errataEndogTrajectory t) (1 / 2)))
        (errataEndogTrajectory t) :=
  rfl

private lemma excessConceptPenalty_fin1 (f : Fin 1 → ℝ) :
    excessConceptPenalty f = 0 := by
  classical
  rw [excessConceptPenalty_def]
  have hle : (((Finset.univ : Finset (Fin 1)).image f).erase 0).card ≤ 1 :=
    Finset.card_erase_le.trans (Finset.card_image_le.trans (by simp))
  have hsub : (((Finset.univ : Finset (Fin 1)).image f).erase 0).card - 1 = 0 := by omega
  exact_mod_cast hsub

private lemma credibilityMatrix_fin1_of_ne_zero {k : Fin 2 → Fin 1 → ℝ}
    (hk : ∀ j : Fin 2, k j 0 ≠ 0) (i j : Fin 2) :
    credibilityMatrix Measure.count excessConceptPenalty
        (constantLikelihood (Fin 1) ℝ) k (1 / 2) i j = 1 := by
  classical
  rw [credibilityMatrix_apply, rawCredibility_eq_prod_of_count, excessConceptPenalty_fin1]
  have hprod :
      ∏ e ∈ (Finset.univ : Finset (Fin 1)).filter (fun e ↦ k i e ≠ 0),
        constantLikelihood (Fin 1) ℝ e (k j e) = 1 := by
    refine Finset.prod_eq_one fun e _ ↦ ?_
    rw [Subsingleton.elim e 0]
    exact constantLikelihood_of_ne_zero (hk j)
  rw [hprod, ite_self, add_zero, inv_one, ENNReal.toReal_one, one_mul]
  norm_num

/-- Even for a fixed strictly positive structure matrix `Γ = 1` and fixed `c_min = 1 / 2 > 0`, the
endogenous credibility-driven recurrence `errataEndogTrajectory` reaches the consensus profile
`fun _ _ ↦ 7 / 12` for all `t ≥ 2`, whereas the initial `Λ₀`-invariant consensus projection of
`K^0` is `fun _ _ ↦ 3 / 5`. -/
theorem errata_endogenous_consensus_limit_ne_initial_projection :
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let C₀ := credibilityMatrix Measure.count excessConceptPenalty
      (constantLikelihood (Fin 1) ℝ) (errataEndogTrajectory 0) (1 / 2)
    let Λ₀ := socialLearningMatrix Γ C₀
    let π₀ : Fin 2 → ℝ := ![2 / 5, 3 / 5]
    (∀ i j : Fin 2, 0 < Γ i j) ∧
      π₀ ᵥ* Λ₀ = π₀ ∧
      ∑ i : Fin 2, π₀ i = 1 ∧
      (∑ i : Fin 2, π₀ i * errataEndogTrajectory 0 i 0) = 3 / 5 ∧
      errataEndogTrajectory 1 = ![fun _ ↦ (1 : ℝ) / 2, fun _ ↦ 2 / 3] ∧
      (∀ t : ℕ, 2 ≤ t →
        errataEndogTrajectory t = fun _ _ ↦ (7 : ℝ) / 12) ∧
      (fun _ _ ↦ (7 : ℝ) / 12) ∈ sharedKnowledgeSet (ℰ := Fin 1) Set.univ 2 ∧
      ((7 : ℝ) / 12) ≠ 3 / 5 := by
  classical
  dsimp only
  set Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  set C₀ := credibilityMatrix Measure.count excessConceptPenalty
    (constantLikelihood (Fin 1) ℝ) (errataEndogTrajectory 0) (1 / 2)
  have hC₀ : C₀ 0 0 = 1 ∧ C₀ 0 1 = 1 ∧ C₀ 1 0 = 1 / 2 ∧ C₀ 1 1 = 1 := by
    have hraw : ∀ i j : Fin 2,
        C₀ i j = max
          (∏ e ∈ (Finset.univ : Finset (Fin 1)).filter
              (fun e ↦ errataEndogTrajectory 0 i e ≠ 0),
            constantLikelihood (Fin 1) ℝ e (errataEndogTrajectory 0 j e)) (1 / 2) := by
      intro i j
      dsimp only [C₀]
      rw [credibilityMatrix_apply, rawCredibility_eq_prod_of_count, excessConceptPenalty_fin1,
        ite_self, add_zero, inv_one, ENNReal.toReal_one, one_mul]
    have hfilt0 :
        (Finset.univ : Finset (Fin 1)).filter
          (fun e ↦ errataEndogTrajectory 0 0 e ≠ 0) = ∅ := by
      ext e; simp [Subsingleton.elim e 0]
    have hfilt1 :
        (Finset.univ : Finset (Fin 1)).filter
          (fun e ↦ errataEndogTrajectory 0 1 e ≠ 0) = {0} := by
      ext e; simp [Subsingleton.elim e 0]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hraw 0 0, hfilt0, Finset.prod_empty]; norm_num
    · rw [hraw 0 1, hfilt0, Finset.prod_empty]; norm_num
    · rw [hraw 1 0, hfilt1, Finset.prod_singleton, errataEndogTrajectory_zero]
      simp only [Fin.isValue, Matrix.cons_val_zero, LikelihoodLandscape.apply_zero, max_self]
    · rw [hraw 1 1, hfilt1, Finset.prod_singleton, errataEndogTrajectory_zero]
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [constantLikelihood_of_ne_zero one_ne_zero]
      norm_num
  obtain ⟨h00, h01, h10, h11⟩ := hC₀
  have hK1 : errataEndogTrajectory 1 = ![fun _ ↦ (1 : ℝ) / 2, fun _ ↦ 2 / 3] := by
    ext i e
    rw [Subsingleton.elim e 0, errataEndogTrajectory_succ 0, oneStepIdeal_apply]
    change (∑ j : Fin 2, socialLearningMatrix Γ C₀ i j • errataEndogTrajectory 0 j 0) = _
    fin_cases i <;>
      simp only [Fin.sum_univ_two, socialLearningMatrix_apply, Γ, Matrix.of_apply, one_mul,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, h00, h01, h10, h11,
        errataEndogTrajectory_zero, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] <;>
      norm_num
  have hK2 : ∀ n : ℕ, errataEndogTrajectory (n + 2) = fun _ _ ↦ (7 : ℝ) / 12 := by
    intro n
    induction n with
    | zero =>
      ext i e
      rw [Subsingleton.elim e 0, errataEndogTrajectory_succ 1, oneStepIdeal_apply]
      set C₁ := credibilityMatrix Measure.count excessConceptPenalty
        (constantLikelihood (Fin 1) ℝ) (errataEndogTrajectory 1) (1 / 2)
      have hC1 : ∀ a b : Fin 2, C₁ a b = 1 :=
        credibilityMatrix_fin1_of_ne_zero fun j ↦ by
          rw [hK1]; fin_cases j <;> norm_num
      change (∑ j : Fin 2, socialLearningMatrix Γ C₁ i j • errataEndogTrajectory 1 j 0) = 7 / 12
      fin_cases i <;>
        simp only [Fin.sum_univ_two, socialLearningMatrix_apply, Γ, Matrix.of_apply, one_mul,
          Fin.zero_eta, Fin.mk_one, Fin.isValue, hC1, hK1,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] <;>
        norm_num
    | succ n ih =>
      ext i e
      rw [Subsingleton.elim e 0, errataEndogTrajectory_succ (n + 2), oneStepIdeal_apply]
      set Cₙ := credibilityMatrix Measure.count excessConceptPenalty
        (constantLikelihood (Fin 1) ℝ) (errataEndogTrajectory (n + 2)) (1 / 2)
      have hCn : ∀ a b : Fin 2, Cₙ a b = 1 :=
        credibilityMatrix_fin1_of_ne_zero fun j ↦ by rw [ih]; norm_num
      change (∑ j : Fin 2, socialLearningMatrix Γ Cₙ i j •
        errataEndogTrajectory (n + 2) j 0) = 7 / 12
      fin_cases i <;>
        simp only [Fin.sum_univ_two, socialLearningMatrix_apply, Γ, Matrix.of_apply, one_mul,
          Fin.zero_eta, Fin.mk_one, Fin.isValue, hCn, ih, smul_eq_mul] <;>
        norm_num
  refine ⟨fun _ _ ↦ one_pos, ?_, ?_, ?_, hK1, ?_, ?_, by norm_num⟩
  · ext j
    fin_cases j <;>
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, socialLearningMatrix_apply,
        Γ, Matrix.of_apply, one_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        h00, h01, h10, h11, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · simp [Fin.sum_univ_two]
  · intro t ht
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
    exact hK2 n
  · rw [mem_sharedKnowledgeSet_iff]
    exact ⟨fun _ ↦ (7 : ℝ) / 12, Set.mem_univ _, rfl⟩

/-! ### 5. Flat-versus-round-earth credibility table and Test 2 likelihood bound -/

private lemma earthKnowledge_prod_col3_eq_one (i : Fin 4)
    [DecidablePred fun e : Fin 5 ↦ earthKnowledge i e ≠ 0] :
    ∏ e ∈ (Finset.univ : Finset (Fin 5)).filter (fun e ↦ earthKnowledge i e ≠ 0),
      earthLikelihood e (earthKnowledge 3 e) = 1 := by
  refine Finset.prod_eq_one fun e he ↦ ?_
  rw [Finset.mem_filter] at he
  fin_cases i <;> fin_cases e <;>
    simp [earthKnowledge_def, earthLikelihood_def] at he ⊢

/-- For any parsimony penalty `penalty : (Fin 5 → ℝ) → ℝ≥0∞`, individuals `0`, `1`, and `2` in
`earthKnowledge` grant identical `rawCredibility` to individual `3`. -/
theorem rawCredibility_earthKnowledge_col3_eq_row2 (penalty : (Fin 5 → ℝ) → ℝ≥0∞) :
    rawCredibility Measure.count penalty earthLikelihood earthKnowledge 0 3 =
        rawCredibility Measure.count penalty earthLikelihood earthKnowledge 2 3 ∧
      rawCredibility Measure.count penalty earthLikelihood earthKnowledge 1 3 =
        rawCredibility Measure.count penalty earthLikelihood earthKnowledge 2 3 := by
  classical
  rw [rawCredibility_eq_prod_of_count, rawCredibility_eq_prod_of_count,
    rawCredibility_eq_prod_of_count,
    earthKnowledge_prod_col3_eq_one 0,
    earthKnowledge_prod_col3_eq_one 1,
    earthKnowledge_prod_col3_eq_one 2]
  simp

/-- No parsimony penalty `penalty : (Fin 5 → ℝ) → ℝ≥0∞` can simultaneously satisfy
`rawCredibility ... 0 3 = 1` (or `1 3 = 1`) and `rawCredibility ... 2 3 = 1 / 2` in the
flat-versus-round-earth worked example. -/
theorem no_penalty_earthKnowledge_printed_table :
    ¬ ∃ penalty : (Fin 5 → ℝ) → ℝ≥0∞,
      (rawCredibility Measure.count penalty earthLikelihood earthKnowledge 0 3 = 1 ∨
        rawCredibility Measure.count penalty earthLikelihood earthKnowledge 1 3 = 1) ∧
        rawCredibility Measure.count penalty earthLikelihood earthKnowledge 2 3 = 1 / 2 := by
  rintro ⟨penalty, h01, h2⟩
  obtain ⟨h02, h12⟩ := rawCredibility_earthKnowledge_col3_eq_row2 penalty
  rcases h01 with h0 | h1 <;> linarith

/-- On `{1, …, 5}` (modeled via `(e : ℕ) + 1` for `e : Fin 5`), the printed expression
`Real.exp ((((e : ℕ) + 1 : ℝ) - 6) ^ 2 / 10)` strictly exceeds `1` and therefore lies outside
`[0, 1]`, whereas the negated-exponent concept-dependent Gaussian `Real.exp (-(c - 6) ^ 2 / 10)`
lies in `[0, 1]` for every `c : ℝ`. -/
theorem test2_printed_likelihood_gt_one (e : Fin 5) :
    1 < Real.exp ((((e : ℕ) + 1 : ℝ) - 6) ^ 2 / 10) ∧
      Real.exp ((((e : ℕ) + 1 : ℝ) - 6) ^ 2 / 10) ∉ Set.Icc (0 : ℝ) 1 ∧
      ∀ c : ℝ, Real.exp (-(c - 6) ^ 2 / 10) ∈ Set.Icc (0 : ℝ) 1 := by
  have hx : 0 < ((((e : ℕ) + 1 : ℝ) - 6) ^ 2 / 10) := by
    have hlt : ((e : ℕ) : ℝ) < 5 := by exact_mod_cast e.isLt
    have hne : (((e : ℕ) + 1 : ℝ) - 6) ≠ 0 := by linarith
    positivity
  have hgt : 1 < Real.exp ((((e : ℕ) + 1 : ℝ) - 6) ^ 2 / 10) :=
    Real.one_lt_exp_iff.mpr hx
  refine ⟨hgt, fun hmem ↦ not_lt_of_ge hmem.2 hgt, fun c ↦ ?_⟩
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
  linarith [sq_nonneg (c - 6)]

/-- Repaired Gaussian `LikelihoodLandscape` on `Fin 5 × ℝ` for the professor-and-students test
(Section 4.1, Test 2), using `Real.exp (-(c - 6) ^ 2 / 10)` for nonzero concepts `c ≠ 0` so
that the professor's concept (`c = 5`) has strictly higher likelihood than each student's
concept (`c = 1`). -/
noncomputable def errataTest2Likelihood : LikelihoodLandscape (Fin 5) ℝ where
  toFun _ c :=
    if c = 0 then 1 / 2 else Real.exp (-(c - 6) ^ 2 / 10)
  mem_Icc e c := by
    split_ifs
    · constructor <;> norm_num
    · exact (test2_printed_likelihood_gt_one e).2.2 c
  at_zero _ := by simp

lemma errataTest2Likelihood_def (e : Fin 5) (c : ℝ) :
    errataTest2Likelihood e c =
      if c = 0 then 1 / 2 else Real.exp (-(c - 6) ^ 2 / 10) :=
  rfl

@[simp, grind =]
lemma errataTest2Likelihood_of_ne_zero (e : Fin 5) {c : ℝ} (hc : c ≠ 0) :
    errataTest2Likelihood e c = Real.exp (-(c - 6) ^ 2 / 10) := by
  rw [errataTest2Likelihood_def, ite_eq_right_iff.mpr fun h ↦ (hc h).elim]

/-- Under `errataTest2Likelihood`, the professor's concept (`c = 5`) has strictly higher
likelihood at every experience than each student's concept (`c = 1`). -/
theorem errataTest2Likelihood_student_lt_professor (e : Fin 5) :
    errataTest2Likelihood e 1 < errataTest2Likelihood e 5 := by
  rw [errataTest2Likelihood_of_ne_zero e (by norm_num),
    errataTest2Likelihood_of_ne_zero e (by norm_num)]
  norm_num

end Papers.arxiv_1911_05482
