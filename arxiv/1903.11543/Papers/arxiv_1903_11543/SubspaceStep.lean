module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Heavner, Per-Gunnar Martinsson,
   "Efficient nuclear norm approximation via the randomized UTV algorithm", arXiv:1903.11543,
   https://arxiv.org/abs/1903.11543. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Papers.arxiv_1903_11543.Preliminaries

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Power-Iterated QR Subspace Step, Exact Subspace Optimality, and Numerical-Rank Truncation

Power-iterated Gaussian subspace sampling, full orthogonal QR factorizations and leading
column-space inclusion, the single block step `stepNN` (corresponding to `step_nn` in Matlab),
exact singular-subspace optimality, and numerical-rank early threshold stopping bounds from
Nathan Heavner and Per-Gunnar Martinsson, *"Efficient nuclear norm approximation via the randomized
UTV algorithm"* (`arXiv:1903.11543v1`), proved under standard Lean axioms.

## Main declarations

* **Power-iterated subspace sampling and Gaussian sketch law**: `sampleMatrix`, `sampleMatrix_def`,
  `sampleMatrix_zero`, `sampleMatrix_succ`, `transpose_V_mul_sampleMatrix_apply`,
  `transpose_V_mul_sampleMatrix_apply_of_lt`, `transpose_V_mul_sampleMatrix_apply_of_le`,
  `measurable_sampleMatrix`, `gaussianSampleLaw`, `gaussianSampleLaw_def`,
  `isProbabilityMeasure_gaussianSampleLaw`.
* **Full orthogonal QR factor and leading column-space inclusion**: `qrOrthogonalFactor`,
  `qrUpperFactor`, `qrUpperFactor_def`, `isUpperTrapezoidal_qrUpperFactor`,
  `qrUpperFactor_diag_nonneg`, `eq_qrOrthogonalFactor_mul_qrUpperFactor`,
  `transpose_qrOrthogonalFactor_mul_self`, `rowSliceIdx_tailIdx_qrUpperFactor`,
  `isUpperTriangular_rowSliceIdx_leadIdx_qrUpperFactor`,
  `eq_colSliceIdx_leadIdx_qrOrthogonalFactor_mul`, `singularValues_qrUpperFactor_eq`,
  `nuclearNorm_qrUpperFactor_eq`, `range_mulVecLin_le_colSpanLead_qrOrthogonalFactor`,
  `range_mulVecLin_eq_colSpanLead_qrOrthogonalFactor_of_rank_eq`.
* **Single block step (`stepNN`) and exact subspace optimality**: `StepNNResult`, `stepNN`,
  `stepNN_def`, `colSliceIdx_leadIdx_stepNN_T`, `colSliceIdx_tailIdx_stepNN_T`,
  `eq_stepNN_T_iff_colSliceIdx`, `stepNN_eval`, `botLeftBlock_stepNN_T`,
  `isUpperTriangular_topLeftBlock_stepNN_T`, `stepNN_ssPart_eq_topLeftBlock_singularValues`,
  `sum_stepNN_ssPart_eq_nuclearNorm_topLeftBlock`, `isOptimalRotationPair_stepNN`,
  `topRightBlock_stepNN_T_eq_zero`, `stepNN_ssPart_eq_singularValues`,
  `nuclearNorm_eq_sum_stepNN_ssPart_add_botRightBlock`,
  `exists_stepNN_optimal_witness_fin_three_two`.
* **Numerical-rank early threshold stopping**: `singularValues_le_of_numericalRank_le`,
  `nuclearNorm_sub_sum_lead_singularValues`, `sub_sum_lead_singularValues_nonneg`,
  `nuclearNorm_sub_sum_lead_singularValues_le_of_numericalRank_le`,
  `numericalRank_truncation_nuclearNorm_bounds`,
  `nuclearNorm_sub_sum_stepNN_ssPart_bounds_of_numericalRank_le`.

## Source correspondence

Corresponds to `nuc-norm.tex` (`arXiv:1903.11543v1`):
* Section 3.2 (lines 156–170) & Figure 1 right panel (`step_nn`,
  lines 218–223): `sampleMatrix`, `(2q + 1)`-power singular-value amplification,
  `gaussianSampleLaw`, `qrOrthogonalFactor`, `qrUpperFactor`, and leading column-space recovery.
* Section 3.3 (`Computing U`, lines 173–176) & Figure 1 right panel (`step_nn`, lines 217–229):
  `StepNNResult`, `stepNN`, two-panel column-slice equivalence, `A^{(1)}_{21} = 0`, upper
  triangularity and singular-value extraction on `T_{11}`, and exact subspace optimality when
  `range(Y) = colSpanLead(D.V)`.
* Remark 1 (lines 178–180): connection to `Matrix.numericalRank` and nuclear-norm truncation error
  bounds `0 ≤ ‖A‖_* - ∑_{i < k} σ_i(A) ≤ (min(m, n) - k) * tol`.
-/

@[expose] public section

namespace Papers.arxiv_1903_11543

open MeasureTheory TauCeti.Probability
open scoped Matrix InnerProductSpace

/-! ### Private Submatrix and Dimension Helpers -/

section PrivateHelpers

private lemma finrank_colSpanLead_of_mem_orthogonalGroup {d b : ℕ} (hb : b ≤ d)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Module.finrank ℝ (colSpanLead hb Q) = b := by
  have hQQ := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ
  let Q₁ : Matrix (Fin d) (Fin b) ℝ := Q.submatrix id (leadIdx hb)
  have hQ₁_gram : Q₁ᵀ * Q₁ = 1 := by
    ext i j; have hij := congrFun (congrFun hQQ (leadIdx hb i)) (leadIdx hb j)
    simpa only [Q₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, (leadIdx_injective hb).eq_iff] using hij
  have hinj : Function.Injective Q₁.mulVecLin := fun x y hxy ↦ by
    have hmul : (Q₁ᵀ * Q₁) *ᵥ x = (Q₁ᵀ * Q₁) *ᵥ y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact congrArg Q₁ᵀ.mulVec hxy
    simpa only [hQ₁_gram, Matrix.one_mulVec] using hmul
  rw [colSpanLead_def, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

private lemma singularValues_eq_of_rowSliceIdx_tailIdx_eq_zero {p k : ℕ}
    {R : Matrix (Fin p) (Fin k) ℝ} {hk : k ≤ p} (h0 : rowSliceIdx R (tailIdx hk) = 0) :
    (R.toEuclideanLin).singularValues =
      ((rowSliceIdx R (leadIdx hk)).toEuclideanLin).singularValues := by
  refine LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Equiv.sum_comp (finSplitEquiv hk), Fintype.sum_sum_type]
  have hlead : ∑ a : Fin k, ‖((R.toEuclideanLin x).ofLp (finSplitEquiv hk (Sum.inl a)))‖ ^ 2 =
      ∑ a : Fin k, ‖(((rowSliceIdx R (leadIdx hk)).toEuclideanLin x).ofLp a)‖ ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by congr 2
  have htail : ∑ b : Fin (p - k),
      ‖((R.toEuclideanLin x).ofLp (finSplitEquiv hk (Sum.inr b)))‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by
      have hrow : ∀ j : Fin k, R (tailIdx hk b) j = 0 := fun j ↦ by
        simpa only [rowSliceIdx_apply, Matrix.zero_apply] using congrFun (congrFun h0 b) j
      have hb0 : ((R.toEuclideanLin x).ofLp (tailIdx hk b)) = 0 := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hrow]
      simp [finSplitEquiv_inr, hb0]
  rw [hlead, htail, add_zero]

private lemma topLeftBlock_eq_rowSliceIdx_colSliceIdx {m n b : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (hb_m : b ≤ m) (hb_n : b ≤ n) :
    topLeftBlock M hb_m hb_n = rowSliceIdx (colSliceIdx M (leadIdx hb_n)) (leadIdx hb_m) := by
  ext i j; simp only [topLeftBlock_apply, rowSliceIdx_apply, colSliceIdx_apply]

private lemma botLeftBlock_eq_rowSliceIdx_colSliceIdx {m n b : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (hb_m : b ≤ m) (hb_n : b ≤ n) :
    botLeftBlock M hb_m hb_n = rowSliceIdx (colSliceIdx M (leadIdx hb_n)) (tailIdx hb_m) := by
  ext i j; simp only [botLeftBlock_apply, rowSliceIdx_apply, colSliceIdx_apply]

end PrivateHelpers

/-! ### 1. Power-Iterated Subspace Sampling and Gaussian Sketch Law -/

section SubspaceSampling

/-- Power-iterated subspace sampling matrix `Y = (Aᵀ * A) ^ q * (Aᵀ * G)` for an `m × n` real
matrix `A`, an `m × b` test matrix `G`, and `q` steps of subspace iteration. -/
def sampleMatrix {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin m) (Fin b) ℝ)
    (q : ℕ) : Matrix (Fin n) (Fin b) ℝ := (Aᵀ * A) ^ q * (Aᵀ * G)
/-- Definitional unfolding of `sampleMatrix`. -/
theorem sampleMatrix_def {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin b) ℝ) (q : ℕ) : sampleMatrix A G q = (Aᵀ * A) ^ q * (Aᵀ * G) := rfl
/-- At `q = 0` power iterations, `sampleMatrix A G 0 = Aᵀ * G`. -/
@[simp, grind =] theorem sampleMatrix_zero {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin b) ℝ) : sampleMatrix A G 0 = Aᵀ * G := by simp [sampleMatrix_def]
/-- Power-iteration recurrence `sampleMatrix A G (q + 1) = Aᵀ * (A * sampleMatrix A G q)`. -/
@[simp, grind =] theorem sampleMatrix_succ {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin b) ℝ) (q : ℕ) :
    sampleMatrix A G (q + 1) = Aᵀ * (A * sampleMatrix A G q) := by
  rw [sampleMatrix_def, sampleMatrix_def, pow_succ']; simp only [Matrix.mul_assoc]
/-- Sampling against the zero test matrix produces `0`. -/
@[simp, grind =] theorem sampleMatrix_zero_right {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (q : ℕ) : sampleMatrix A (0 : Matrix (Fin m) (Fin b) ℝ) q = 0 := by simp [sampleMatrix_def]
/-- Sampling the zero target matrix produces `0`. -/
@[simp, grind =] theorem sampleMatrix_zero_left {m n b : ℕ} (G : Matrix (Fin m) (Fin b) ℝ)
    (q : ℕ) : sampleMatrix (0 : Matrix (Fin m) (Fin n) ℝ) G q = 0 := by simp [sampleMatrix_def]
/-- Additivity of `sampleMatrix` in the test matrix `G`. -/
theorem sampleMatrix_add {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G₁ G₂ : Matrix (Fin m) (Fin b) ℝ) (q : ℕ) :
    sampleMatrix A (G₁ + G₂) q = sampleMatrix A G₁ q + sampleMatrix A G₂ q := by
  simp only [sampleMatrix_def, Matrix.mul_add]
/-- Scalar homogeneity of `sampleMatrix` in the test matrix `G`. -/
theorem sampleMatrix_smul {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (G : Matrix (Fin m) (Fin b) ℝ) (q : ℕ) :
    sampleMatrix A (c • G) q = c • sampleMatrix A G q := by
  simp only [sampleMatrix_def, Matrix.mul_smul]
/-- Right-multiplication equivariance `sampleMatrix A (G * B) q = sampleMatrix A G q * B`. -/
theorem sampleMatrix_mul_right {m n b l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin m) (Fin b) ℝ) (B : Matrix (Fin b) (Fin l) ℝ) (q : ℕ) :
    sampleMatrix A (G * B) q = sampleMatrix A G q * B := by
  simp only [sampleMatrix_def, Matrix.mul_assoc]

private lemma transpose_sigmaMatrix_mul_apply {m n b : ℕ} (D : Matrix.FullSVD m n)
    (M : Matrix (Fin m) (Fin b) ℝ) (j : Fin n) (k : Fin b) :
    ((D.sigmaMatrix)ᵀ * M) j k = if hj : j.1 < min m n then
      D.s ⟨j.1, hj⟩ * M ⟨j.1, lt_of_lt_of_le hj (min_le_left m n)⟩ k else 0 := by
  rw [Matrix.mul_apply]; split_ifs with hj
  · let i₀ : Fin m := ⟨j.1, lt_of_lt_of_le hj (min_le_left m n)⟩
    rw [Finset.sum_eq_single i₀]
    · simp [i₀, Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply]
    · intro i _ hi; simp [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply,
        show i.1 ≠ j.1 from fun h ↦ hi (Fin.ext h)]
    · exact fun h ↦ absurd (Finset.mem_univ i₀) h
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply, show i.1 ≠ j.1 by omega]

private lemma transpose_sigmaMatrix_mul_self_mul_apply {m n b : ℕ} (D : Matrix.FullSVD m n)
    (Z : Matrix (Fin n) (Fin b) ℝ) (j : Fin n) (k : Fin b) :
    (((D.sigmaMatrix)ᵀ * D.sigmaMatrix) * Z) j k =
      if hj : j.1 < min m n then (D.s ⟨j.1, hj⟩) ^ 2 * Z j k else 0 := by
  rw [Matrix.mul_apply]; split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · let i₀ : Fin m := ⟨j.1, lt_of_lt_of_le hj (min_le_left m n)⟩
      have hdiag : ((D.sigmaMatrix)ᵀ * D.sigmaMatrix) j j = (D.s ⟨j.1, hj⟩) ^ 2 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
        · simp [i₀, Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply, sq]
        · intro i _ hi; simp [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply,
            show i.1 ≠ j.1 from fun h ↦ hi (Fin.ext h)]
        · exact fun h ↦ absurd (Finset.mem_univ i₀) h
      rw [hdiag]
    · intro r _ hrj
      have hoff : ((D.sigmaMatrix)ᵀ * D.sigmaMatrix) j r = 0 := by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hij : i.1 = j.1
        · simp [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply,
            show i.1 ≠ r.1 from fun h ↦ hrj (Fin.ext (h.symm.trans hij))]
        · simp [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply, hij]
      rw [hoff, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hz : ((D.sigmaMatrix)ᵀ * D.sigmaMatrix) j r = 0 := by
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply, show i.1 ≠ j.1 by omega]
    rw [hz, zero_mul]

/-- **Singular-value `(2q + 1)`-power amplification**: in any full SVD `D` of `A`, rotating the
power-iterated sample `sampleMatrix A G q` into the right singular basis scales coordinate
`j < min m n` by `σ_j^{2q + 1}` applied to `((D.U)ᵀ * G)_j` and annihilates coordinates
`j ≥ min m n`. -/
theorem transpose_V_mul_sampleMatrix_apply {m n b : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A) (G : Matrix (Fin m) (Fin b) ℝ)
    (q : ℕ) (j : Fin n) (k : Fin b) :
    ((D.V)ᵀ * sampleMatrix A G q) j k = if hj : j.1 < min m n then
      (D.s ⟨j.1, hj⟩) ^ (2 * q + 1) *
        ((D.U)ᵀ * G) ⟨j.1, lt_of_lt_of_le hj (min_le_left m n)⟩ k else 0 := by
  rcases (Matrix.FullSVD.isFullSVD_iff D A).mp hD with ⟨hU, hV, -, -, hA⟩
  have hUtU : (D.U)ᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hVtV : (D.V)ᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  induction q generalizing j with
  | zero =>
    have h0 : (D.V)ᵀ * sampleMatrix A G 0 = (D.sigmaMatrix)ᵀ * ((D.U)ᵀ * G) := by
      calc (D.V)ᵀ * sampleMatrix A G 0
          = (D.V)ᵀ * ((D.U * D.sigmaMatrix * (D.V)ᵀ)ᵀ * G) := by
            rw [sampleMatrix_zero, hA, Matrix.FullSVD.eval_def]
        _ = ((D.V)ᵀ * D.V) * (D.sigmaMatrix)ᵀ * ((D.U)ᵀ * G) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = (D.sigmaMatrix)ᵀ * ((D.U)ᵀ * G) := by rw [hVtV, Matrix.one_mul]
    rw [h0, transpose_sigmaMatrix_mul_apply]; split_ifs <;> simp
  | succ q ih =>
    have hstep : (D.V)ᵀ * sampleMatrix A G (q + 1) =
        ((D.sigmaMatrix)ᵀ * D.sigmaMatrix) * ((D.V)ᵀ * sampleMatrix A G q) := by
      calc (D.V)ᵀ * sampleMatrix A G (q + 1)
          = (D.V)ᵀ * ((D.U * D.sigmaMatrix * (D.V)ᵀ)ᵀ *
              ((D.U * D.sigmaMatrix * (D.V)ᵀ) * sampleMatrix A G q)) := by
            rw [sampleMatrix_succ, hA, Matrix.FullSVD.eval_def]
        _ = ((D.V)ᵀ * D.V) * (D.sigmaMatrix)ᵀ * ((D.U)ᵀ * D.U) * D.sigmaMatrix *
              ((D.V)ᵀ * sampleMatrix A G q) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = ((D.sigmaMatrix)ᵀ * D.sigmaMatrix) * ((D.V)ᵀ * sampleMatrix A G q) := by
            rw [hVtV, Matrix.one_mul, hUtU, Matrix.mul_one, Matrix.mul_assoc]
    rw [hstep, transpose_sigmaMatrix_mul_self_mul_apply]
    split_ifs with hj
    · rw [ih j, dite_eq_left hj, ← mul_assoc, ← pow_add]; congr 2; omega
    · rfl
/-- Active singular-mode amplification (`j < min m n`):
`((D.V)ᵀ * sampleMatrix A G q) j k = (D.s j) ^ (2 * q + 1) * ((D.U)ᵀ * G) j k`. -/
theorem transpose_V_mul_sampleMatrix_apply_of_lt {m n b : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A) (G : Matrix (Fin m) (Fin b) ℝ)
    (q : ℕ) {j : Fin n} (hj : j.1 < min m n) (k : Fin b) :
    ((D.V)ᵀ * sampleMatrix A G q) j k = (D.s ⟨j.1, hj⟩) ^ (2 * q + 1) *
      ((D.U)ᵀ * G) ⟨j.1, lt_of_lt_of_le hj (min_le_left m n)⟩ k := by
  rw [transpose_V_mul_sampleMatrix_apply hD G q j k, dite_eq_left hj]
/-- Null singular-mode annihilation (`min m n ≤ j`):
`((D.V)ᵀ * sampleMatrix A G q) j k = 0`. -/
theorem transpose_V_mul_sampleMatrix_apply_of_le {m n b : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A) (G : Matrix (Fin m) (Fin b) ℝ)
    (q : ℕ) {j : Fin n} (hj : min m n ≤ j.1) (k : Fin b) :
    ((D.V)ᵀ * sampleMatrix A G q) j k = 0 := by
  rw [transpose_V_mul_sampleMatrix_apply hD G q j k, dite_eq_right (not_lt.mpr hj)]

/-- The subspace sampling map `G ↦ sampleMatrix A G q` is Borel measurable. -/
theorem measurable_sampleMatrix {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (q : ℕ) :
    Measurable (fun G : Matrix (Fin m) (Fin b) ℝ ↦ sampleMatrix A G q) := by
  have hcont : Continuous (fun G : Matrix (Fin m) (Fin b) ℝ ↦ sampleMatrix A G q) := by
    simp only [sampleMatrix_def]
    exact continuous_const.matrix_mul (continuous_const.matrix_mul continuous_id)
  exact hcont.measurable
/-- Probability distribution on `Matrix (Fin n) (Fin b) ℝ` of the power-iterated sample
`Y = (Aᵀ * A) ^ q * (Aᵀ * G)` when `G ~ stdGaussianMatrix m b`. -/
noncomputable def gaussianSampleLaw {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b q : ℕ) : Measure (Matrix (Fin n) (Fin b) ℝ) :=
  (stdGaussianMatrix m b).map (fun G ↦ sampleMatrix A G q)
/-- Definitional unfolding of `gaussianSampleLaw`. -/
theorem gaussianSampleLaw_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b q : ℕ) :
    gaussianSampleLaw A b q = (stdGaussianMatrix m b).map (fun G ↦ sampleMatrix A G q) := rfl
/-- `gaussianSampleLaw A b q` is a probability measure for every `A`, block size `b`, and
iteration count `q`. -/
instance isProbabilityMeasure_gaussianSampleLaw {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b q : ℕ) : IsProbabilityMeasure (gaussianSampleLaw A b q) := by
  rw [gaussianSampleLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_sampleMatrix A q).aemeasurable).mpr
    inferInstance

end SubspaceSampling

/-! ### 2. Full Orthogonal QR Factor and Leading Column-Space Inclusion -/

section OrthogonalQR

/-- Full `p × p` orthogonal factor `Q ∈ O(p)` from a Householder QR factorization `M = Q * R` of
`M : Matrix (Fin p) (Fin k) ℝ`. -/
noncomputable def qrOrthogonalFactor {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) :
    Matrix.orthogonalGroup (Fin p) ℝ :=
  ⟨(Matrix.exists_qr_factorization M).choose,
    (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mpr <| by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using Matrix.mem_unitaryGroup_iff.mp (Matrix.exists_qr_factorization M).choose_spec.1⟩
/-- Upper-trapezoidal `p × k` factor `R = Qᵀ * M` paired with `qrOrthogonalFactor M`. -/
noncomputable def qrUpperFactor {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) :
    Matrix (Fin p) (Fin k) ℝ := (qrOrthogonalFactor M : Matrix (Fin p) (Fin p) ℝ)ᵀ * M
/-- Definitional unfolding of `qrUpperFactor`. -/
theorem qrUpperFactor_def {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) :
    qrUpperFactor M = (qrOrthogonalFactor M : Matrix (Fin p) (Fin p) ℝ)ᵀ * M := rfl
/-- Left-multiplying `M` by `(qrOrthogonalFactor M)ᵀ` recovers `qrUpperFactor M`. -/
@[simp, grind =] theorem transpose_qrOrthogonalFactor_mul_self {p k : ℕ}
    (M : Matrix (Fin p) (Fin k) ℝ) :
    (qrOrthogonalFactor M : Matrix (Fin p) (Fin p) ℝ)ᵀ * M = qrUpperFactor M := rfl
/-- Full QR reconstruction identity `M = qrOrthogonalFactor M * qrUpperFactor M`. -/
theorem eq_qrOrthogonalFactor_mul_qrUpperFactor {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) :
    M = (qrOrthogonalFactor M : Matrix (Fin p) (Fin p) ℝ) * qrUpperFactor M := by
  have hQQ := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp (qrOrthogonalFactor M).2
  rw [qrUpperFactor_def, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]

private lemma qrUpperFactor_eq_choose {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) :
    qrUpperFactor M = (Matrix.exists_qr_factorization M).choose_spec.2.choose := by
  let Q : Matrix (Fin p) (Fin p) ℝ := qrOrthogonalFactor M
  let R₀ : Matrix (Fin p) (Fin k) ℝ := (Matrix.exists_qr_factorization M).choose_spec.2.choose
  have hQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp (qrOrthogonalFactor M).2
  have hM : M = Q * R₀ := (Matrix.exists_qr_factorization M).choose_spec.2.choose_spec.2.2
  calc qrUpperFactor M = Qᵀ * M := rfl
    _ = (Qᵀ * Q) * R₀ := by rw [hM, Matrix.mul_assoc]
    _ = R₀ := by rw [hQ, Matrix.one_mul]

/-- The upper QR factor `qrUpperFactor M` is upper trapezoidal (`R i j = 0` for `j < i`). -/
theorem isUpperTrapezoidal_qrUpperFactor {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) :
    (qrUpperFactor M).IsUpperTrapezoidal := by
  rw [qrUpperFactor_eq_choose]
  exact (Matrix.exists_qr_factorization M).choose_spec.2.choose_spec.1
/-- Diagonal entries of `qrUpperFactor M` are nonnegative (`0 ≤ R i j` when `i.1 = j.1`). -/
theorem qrUpperFactor_diag_nonneg {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ)
    (i : Fin p) (j : Fin k) (hij : (i : ℕ) = (j : ℕ)) : 0 ≤ qrUpperFactor M i j := by
  rw [qrUpperFactor_eq_choose]
  exact (Matrix.exists_qr_factorization M).choose_spec.2.choose_spec.2.1 i j hij

/-- When `k ≤ p`, the trailing `(p - k) × k` row block of `qrUpperFactor M` vanishes identically.
-/
@[simp, grind =] theorem rowSliceIdx_tailIdx_qrUpperFactor {p k : ℕ}
    (M : Matrix (Fin p) (Fin k) ℝ) (hk : k ≤ p) :
    rowSliceIdx (qrUpperFactor M) (tailIdx hk) = 0 := by
  ext i j; rw [rowSliceIdx_apply, Matrix.zero_apply]
  exact (Matrix.isUpperTrapezoidal_iff.mp (isUpperTrapezoidal_qrUpperFactor M))
    (tailIdx hk i) j (by simp only [val_tailIdx]; omega)

/-- When `k ≤ p`, the leading `k × k` row block of `qrUpperFactor M` is upper triangular. -/
theorem isUpperTriangular_rowSliceIdx_leadIdx_qrUpperFactor {p k : ℕ}
    (M : Matrix (Fin p) (Fin k) ℝ) (hk : k ≤ p) :
    (rowSliceIdx (qrUpperFactor M) (leadIdx hk)).IsUpperTriangular := by
  intro i j hji; rw [rowSliceIdx_apply]
  have hlt : (j : ℕ) < (leadIdx hk i : ℕ) := by
    rw [val_leadIdx]; exact Fin.lt_def.mp hji
  exact (Matrix.isUpperTrapezoidal_iff.mp (isUpperTrapezoidal_qrUpperFactor M))
    (leadIdx hk i) j hlt

/-- Thin QR compression: when `k ≤ p`, `M` equals the product of the leading `k` columns of
`qrOrthogonalFactor M` with the leading `k × k` upper-triangular block of `qrUpperFactor M`. -/
theorem eq_colSliceIdx_leadIdx_qrOrthogonalFactor_mul {p k : ℕ}
    (M : Matrix (Fin p) (Fin k) ℝ) (hk : k ≤ p) :
    M = colSliceIdx (qrOrthogonalFactor M : Matrix (Fin p) (Fin p) ℝ) (leadIdx hk) *
      rowSliceIdx (qrUpperFactor M) (leadIdx hk) := by
  conv_lhs => rw [eq_qrOrthogonalFactor_mul_qrUpperFactor M]
  ext i j; rw [Matrix.mul_apply, ← Equiv.sum_comp (finSplitEquiv hk), Fintype.sum_sum_type]
  have htail : ∑ r : Fin (p - k),
      (qrOrthogonalFactor M : Matrix (Fin p) (Fin p) ℝ) i (finSplitEquiv hk (Sum.inr r)) *
        qrUpperFactor M (finSplitEquiv hk (Sum.inr r)) j = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      have hz := congrFun (congrFun (rowSliceIdx_tailIdx_qrUpperFactor M hk) r) j
      simp only [rowSliceIdx_apply, Matrix.zero_apply] at hz
      rw [finSplitEquiv_inr, hz, mul_zero]
  rw [htail, add_zero, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [finSplitEquiv_inl, colSliceIdx_apply,
    rowSliceIdx_apply]

/-- When `k ≤ p`, all `k` singular values of `qrUpperFactor M` agree with those of its leading
`k × k` upper-triangular block. -/
theorem singularValues_qrUpperFactor_eq {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ)
    (hk : k ≤ p) (i : Fin k) :
    ((qrUpperFactor M).toEuclideanLin).singularValues i =
      ((rowSliceIdx (qrUpperFactor M) (leadIdx hk)).toEuclideanLin).singularValues i := by
  rw [singularValues_eq_of_rowSliceIdx_tailIdx_eq_zero (rowSliceIdx_tailIdx_qrUpperFactor M hk)]

/-- When `k ≤ p`, `Matrix.nuclearNorm (qrUpperFactor M)` equals the nuclear norm of its leading
`k × k` upper-triangular block. -/
theorem nuclearNorm_qrUpperFactor_eq {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) (hk : k ≤ p) :
    Matrix.nuclearNorm (qrUpperFactor M) =
      Matrix.nuclearNorm (rowSliceIdx (qrUpperFactor M) (leadIdx hk)) := by
  have hsv := singularValues_eq_of_rowSliceIdx_tailIdx_eq_zero
    (rowSliceIdx_tailIdx_qrUpperFactor M hk)
  rw [Matrix.nuclearNorm_eq_sum_singularValues, Matrix.nuclearNorm_eq_sum_singularValues, hsv]

/-- For every `p × k` matrix `M` with `k ≤ p`, the column space `range(M)` is contained in the
subspace spanned by the leading `k` columns of `qrOrthogonalFactor M`. -/
theorem range_mulVecLin_le_colSpanLead_qrOrthogonalFactor {p k : ℕ}
    (M : Matrix (Fin p) (Fin k) ℝ) (hk : k ≤ p) :
    LinearMap.range M.mulVecLin ≤
      colSpanLead hk (qrOrthogonalFactor M : Matrix (Fin p) (Fin p) ℝ) := by
  rintro y ⟨x, rfl⟩; rw [mem_colSpanLead_iff]
  refine ⟨rowSliceIdx (qrUpperFactor M) (leadIdx hk) *ᵥ x, ?_⟩
  rw [← colSliceIdx_def, Matrix.mulVec_mulVec, ← eq_colSliceIdx_leadIdx_qrOrthogonalFactor_mul]
  rfl

/-- Full-column-rank QR subspace recovery: if `k ≤ p` and `M.rank = k`, then the leading `k`
columns of `qrOrthogonalFactor M` span the exact column space `range(M)`. -/
theorem range_mulVecLin_eq_colSpanLead_qrOrthogonalFactor_of_rank_eq {p k : ℕ}
    {M : Matrix (Fin p) (Fin k) ℝ} (hk : k ≤ p) (hrank : M.rank = k) :
    LinearMap.range M.mulVecLin =
      colSpanLead hk (qrOrthogonalFactor M : Matrix (Fin p) (Fin p) ℝ) := by
  refine Submodule.eq_of_le_of_finrank_eq
    (range_mulVecLin_le_colSpanLead_qrOrthogonalFactor M hk) ?_
  have hdom : Module.finrank ℝ (LinearMap.range M.mulVecLin) = k := hrank
  rw [hdom, finrank_colSpanLead_of_mem_orthogonalGroup hk (qrOrthogonalFactor M).2]

end OrthogonalQR

/-! ### 3. Single Block Step `stepNN` and Exact Subspace Optimality -/

section StepNN

/-- Output bundle of a single block step `stepNN` on an `m × n` real matrix at block size `b`,
recording the left and right orthogonal factors `U ∈ O(m)` and `V ∈ O(n)`, the `m × b` upper QR
factor `R`, the rotated middle matrix `T`, and the `b` extracted singular-value estimates
`ssPart`. -/
@[ext]
structure StepNNResult (m n b : ℕ) where
  /-- Left `m × m` orthogonal factor from QR on the leading `b` columns of `A * V`. -/
  U : Matrix.orthogonalGroup (Fin m) ℝ
  /-- Right `n × n` orthogonal factor from QR on the power-iterated sample `Y`. -/
  V : Matrix.orthogonalGroup (Fin n) ℝ
  /-- Upper-trapezoidal `m × b` QR factor of `(A * V)(:, 1:b)`. -/
  R : Matrix (Fin m) (Fin b) ℝ
  /-- Rotated `m × n` matrix `Uᵀ * A * V`. -/
  T : Matrix (Fin m) (Fin n) ℝ
  /-- Vector of `b` singular-value estimates extracted from `R`. -/
  ssPart : Fin b → ℝ

/-- Single block step of the randomized nuclear-norm algorithm on `A : Matrix (Fin m) (Fin n) ℝ`
for `b ≤ n`, test matrix `G : Matrix (Fin m) (Fin b) ℝ`, and `q` power-iteration steps. -/
noncomputable def stepNN {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hb_n : b ≤ n)
    (G : Matrix (Fin m) (Fin b) ℝ) (q : ℕ) : StepNNResult m n b :=
  let Y := sampleMatrix A G q
  let V := qrOrthogonalFactor Y
  let AV_lead := colSliceIdx (A * (V : Matrix (Fin n) (Fin n) ℝ)) (leadIdx hb_n)
  let U := qrOrthogonalFactor AV_lead
  let R := qrUpperFactor AV_lead
  { U := U, V := V, R := R
    T := (U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (V : Matrix (Fin n) (Fin n) ℝ)
    ssPart := fun i ↦ (R.toEuclideanLin).singularValues i }
/-- Definitional unfolding of `stepNN`. -/
theorem stepNN_def {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hb_n : b ≤ n)
    (G : Matrix (Fin m) (Fin b) ℝ) (q : ℕ) :
    stepNN A hb_n G q =
      let Y := sampleMatrix A G q
      let V := qrOrthogonalFactor Y
      let AV_lead := colSliceIdx (A * (V : Matrix (Fin n) (Fin n) ℝ)) (leadIdx hb_n)
      let U := qrOrthogonalFactor AV_lead
      let R := qrUpperFactor AV_lead
      { U := U, V := V, R := R
        T := (U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A * (V : Matrix (Fin n) (Fin n) ℝ)
        ssPart := fun i ↦ (R.toEuclideanLin).singularValues i } := rfl

/-- Right orthogonal factor `(stepNN A hb_n G q).V`. -/
@[simp, grind =] theorem stepNN_V {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hb_n : b ≤ n)
    (G : Matrix (Fin m) (Fin b) ℝ) (q : ℕ) :
    (stepNN A hb_n G q).V = qrOrthogonalFactor (sampleMatrix A G q) := rfl
/-- Left orthogonal factor `(stepNN A hb_n G q).U` in terms of `(stepNN A hb_n G q).V`. -/
theorem stepNN_U {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hb_n : b ≤ n)
    (G : Matrix (Fin m) (Fin b) ℝ) (q : ℕ) :
    (stepNN A hb_n G q).U =
      qrOrthogonalFactor
        (colSliceIdx (A * ((stepNN A hb_n G q).V : Matrix (Fin n) (Fin n) ℝ)) (leadIdx hb_n)) :=
  rfl
/-- Upper QR factor `(stepNN A hb_n G q).R` in terms of `(stepNN A hb_n G q).V`. -/
theorem stepNN_R {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hb_n : b ≤ n)
    (G : Matrix (Fin m) (Fin b) ℝ) (q : ℕ) :
    (stepNN A hb_n G q).R =
      qrUpperFactor
        (colSliceIdx (A * ((stepNN A hb_n G q).V : Matrix (Fin n) (Fin n) ℝ)) (leadIdx hb_n)) :=
  rfl
/-- Middle matrix `(stepNN A hb_n G q).T = Uᵀ * A * V`. -/
theorem stepNN_T {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hb_n : b ≤ n)
    (G : Matrix (Fin m) (Fin b) ℝ) (q : ℕ) :
    (stepNN A hb_n G q).T =
      ((stepNN A hb_n G q).U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A *
        ((stepNN A hb_n G q).V : Matrix (Fin n) (Fin n) ℝ) := rfl
/-- Pointwise formula for `(stepNN A hb_n G q).ssPart`. -/
@[simp, grind =] theorem stepNN_ssPart_apply {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hb_n : b ≤ n) (G : Matrix (Fin m) (Fin b) ℝ) (q : ℕ) (i : Fin b) :
    (stepNN A hb_n G q).ssPart i = (((stepNN A hb_n G q).R).toEuclideanLin).singularValues i :=
  rfl

/-- Leading `b`-column slice equivalence: `T(:, 1:b) = R`, matching the in-place assignment
`T(:, 1:b) = R` in `step_nn`. -/
theorem colSliceIdx_leadIdx_stepNN_T {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hb_n : b ≤ n) (G : Matrix (Fin m) (Fin b) ℝ) (q : ℕ) :
    colSliceIdx (stepNN A hb_n G q).T (leadIdx hb_n) = (stepNN A hb_n G q).R := by
  rw [stepNN_T, Matrix.mul_assoc, ← mul_colSliceIdx, stepNN_U, stepNN_R,
    transpose_qrOrthogonalFactor_mul_self]
/-- Trailing `(n - b)`-column slice equivalence: `T(:, (b+1):n) = Uᵀ * (A * V)(:, (b+1):n)`,
matching the in-place update `T(:, (b+1):end) = U' * T(:, (b+1):end)` in `step_nn`. -/
theorem colSliceIdx_tailIdx_stepNN_T {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hb_n : b ≤ n) (G : Matrix (Fin m) (Fin b) ℝ) (q : ℕ) :
    colSliceIdx (stepNN A hb_n G q).T (tailIdx hb_n) =
      ((stepNN A hb_n G q).U : Matrix (Fin m) (Fin m) ℝ)ᵀ *
        colSliceIdx (A * ((stepNN A hb_n G q).V : Matrix (Fin n) (Fin n) ℝ)) (tailIdx hb_n) := by
  rw [stepNN_T, Matrix.mul_assoc, ← mul_colSliceIdx]
/-- Two-panel uniqueness characterization: an `m × n` matrix `M` equals `(stepNN A hb_n G q).T`
if and only if its leading `b` columns equal `R` and its trailing `n - b` columns equal
`Uᵀ * (A * V)(:, (b+1):n)`. -/
theorem eq_stepNN_T_iff_colSliceIdx {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hb_n : b ≤ n) (G : Matrix (Fin m) (Fin b) ℝ) (q : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) :
    M = (stepNN A hb_n G q).T ↔
      colSliceIdx M (leadIdx hb_n) = (stepNN A hb_n G q).R ∧
        colSliceIdx M (tailIdx hb_n) =
          ((stepNN A hb_n G q).U : Matrix (Fin m) (Fin m) ℝ)ᵀ *
            colSliceIdx (A * ((stepNN A hb_n G q).V : Matrix (Fin n) (Fin n) ℝ))
              (tailIdx hb_n) := by
  refine ⟨fun h ↦ ⟨h ▸ colSliceIdx_leadIdx_stepNN_T A hb_n G q,
      h ▸ colSliceIdx_tailIdx_stepNN_T A hb_n G q⟩, fun ⟨hlead, htail⟩ ↦ ?_⟩
  ext i j; obtain ⟨c | c, rfl⟩ := (finSplitEquiv hb_n).surjective j
  · simpa only [finSplitEquiv_inl, colSliceIdx_apply] using
      congrFun (congrFun (hlead.trans (colSliceIdx_leadIdx_stepNN_T A hb_n G q).symm) i) c
  · simpa only [finSplitEquiv_inr, colSliceIdx_apply] using
      congrFun (congrFun (htail.trans (colSliceIdx_tailIdx_stepNN_T A hb_n G q).symm) i) c

/-- Exact orthogonal factorization identity `A = U * T * Vᵀ` produced by `stepNN`. -/
theorem stepNN_eval {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hb_n : b ≤ n)
    (G : Matrix (Fin m) (Fin b) ℝ) (q : ℕ) :
    A = ((stepNN A hb_n G q).U : Matrix (Fin m) (Fin m) ℝ) * (stepNN A hb_n G q).T *
      ((stepNN A hb_n G q).V : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  have hU := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp (stepNN A hb_n G q).U.2
  have hV := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp (stepNN A hb_n G q).V.2
  calc A = ((stepNN A hb_n G q).U : Matrix (Fin m) (Fin m) ℝ) *
          ((stepNN A hb_n G q).U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A *
          (((stepNN A hb_n G q).V : Matrix (Fin n) (Fin n) ℝ) *
            ((stepNN A hb_n G q).V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
        rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
    _ = ((stepNN A hb_n G q).U : Matrix (Fin m) (Fin m) ℝ) * (stepNN A hb_n G q).T *
          ((stepNN A hb_n G q).V : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
        simp only [stepNN_T, Matrix.mul_assoc]
/-- The rotated middle matrix `(stepNN A hb_n G q).T` preserves all singular values of `A`. -/
theorem singularValues_stepNN_T {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hb_n : b ≤ n)
    (G : Matrix (Fin m) (Fin b) ℝ) (q : ℕ) :
    (((stepNN A hb_n G q).T).toEuclideanLin).singularValues =
      (A.toEuclideanLin).singularValues := by
  rw [stepNN_T]
  exact singularValues_transpose_orthogonal_mul_orthogonal
    (stepNN A hb_n G q).U A (stepNN A hb_n G q).V
/-- The rotated middle matrix `(stepNN A hb_n G q).T` preserves `Matrix.nuclearNorm A`. -/
theorem nuclearNorm_stepNN_T {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hb_n : b ≤ n)
    (G : Matrix (Fin m) (Fin b) ℝ) (q : ℕ) :
    Matrix.nuclearNorm (stepNN A hb_n G q).T = Matrix.nuclearNorm A := by
  rw [stepNN_T]
  exact nuclearNorm_transpose_orthogonal_mul_orthogonal
    (stepNN A hb_n G q).U A (stepNN A hb_n G q).V

/-- Unconditional bottom-left block annihilation: for `b ≤ m` and `b ≤ n`, the `(m - b) × b`
sub-diagonal block `T_{21}` vanishes identically (`A^{(1)}_{21} = 0`). -/
@[simp, grind =] theorem botLeftBlock_stepNN_T {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hb_m : b ≤ m) (hb_n : b ≤ n) (G : Matrix (Fin m) (Fin b) ℝ) (q : ℕ) :
    botLeftBlock (stepNN A hb_n G q).T hb_m hb_n = 0 := by
  rw [botLeftBlock_eq_rowSliceIdx_colSliceIdx, colSliceIdx_leadIdx_stepNN_T, stepNN_R]
  exact rowSliceIdx_tailIdx_qrUpperFactor _ hb_m
/-- For `b ≤ m` and `b ≤ n`, the top-left `b × b` block `T_{11}` of `(stepNN A hb_n G q).T` is
upper triangular. -/
theorem isUpperTriangular_topLeftBlock_stepNN_T {m n b : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hb_m : b ≤ m) (hb_n : b ≤ n) (G : Matrix (Fin m) (Fin b) ℝ) (q : ℕ) :
    (topLeftBlock (stepNN A hb_n G q).T hb_m hb_n).IsUpperTriangular := by
  rw [topLeftBlock_eq_rowSliceIdx_colSliceIdx, colSliceIdx_leadIdx_stepNN_T, stepNN_R]
  exact isUpperTriangular_rowSliceIdx_leadIdx_qrUpperFactor _ hb_m
/-- For `b ≤ m` and `b ≤ n`, the `b` singular-value estimates `(stepNN A hb_n G q).ssPart` agree
entrywise with the singular values of the `b × b` block `topLeftBlock T hb_m hb_n`. -/
theorem stepNN_ssPart_eq_topLeftBlock_singularValues {m n b : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hb_m : b ≤ m) (hb_n : b ≤ n)
    (G : Matrix (Fin m) (Fin b) ℝ) (q : ℕ) (i : Fin b) :
    (stepNN A hb_n G q).ssPart i =
      ((topLeftBlock (stepNN A hb_n G q).T hb_m hb_n).toEuclideanLin).singularValues i := by
  rw [stepNN_ssPart_apply, topLeftBlock_eq_rowSliceIdx_colSliceIdx, colSliceIdx_leadIdx_stepNN_T,
    stepNN_R]
  exact singularValues_qrUpperFactor_eq _ hb_m i
/-- For `b ≤ m` and `b ≤ n`, the sum of `(stepNN A hb_n G q).ssPart` equals the nuclear norm of
`topLeftBlock (stepNN A hb_n G q).T hb_m hb_n`. -/
theorem sum_stepNN_ssPart_eq_nuclearNorm_topLeftBlock {m n b : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hb_m : b ≤ m) (hb_n : b ≤ n)
    (G : Matrix (Fin m) (Fin b) ℝ) (q : ℕ) :
    ∑ i : Fin b, (stepNN A hb_n G q).ssPart i =
      Matrix.nuclearNorm (topLeftBlock (stepNN A hb_n G q).T hb_m hb_n) := by
  rw [nuclearNorm_eq_sum_min_singularValues]
  refine (Finset.sum_congr rfl fun i _ ↦
    stepNN_ssPart_eq_topLeftBlock_singularValues A hb_m hb_n G q i).trans ?_
  exact (Fintype.sum_equiv (finCongr (min_self b))
    (fun j ↦ ((topLeftBlock (stepNN A hb_n G q).T hb_m hb_n).toEuclideanLin).singularValues j)
    (fun i ↦ ((topLeftBlock (stepNN A hb_n G q).T hb_m hb_n).toEuclideanLin).singularValues i)
    fun _ ↦ rfl).symm

private lemma mul_colSliceIdx_leadIdx_V_eq_of_isFullSVD {m n b : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A)
    (hb_m : b ≤ m) (hb_n : b ≤ n) :
    A * colSliceIdx D.V (leadIdx hb_n) = colSliceIdx D.U (leadIdx hb_m) *
      Matrix.diagonal (fun k : Fin b ↦
        D.s ⟨k.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le k.2 hb_m, lt_of_lt_of_le k.2 hb_n⟩⟩) := by
  rcases (Matrix.FullSVD.isFullSVD_iff D A).mp hD with ⟨-, hV, -, -, hA⟩
  have hVtV : (D.V)ᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hVD : (D.V)ᵀ * colSliceIdx D.V (leadIdx hb_n) =
      Matrix.of fun (r : Fin n) (k : Fin b) ↦ if r = leadIdx hb_n k then 1 else 0 := by
    ext r k; have hrk := congrFun (congrFun hVtV r) (leadIdx hb_n k)
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, colSliceIdx_apply, Matrix.one_apply,
      Matrix.of_apply] using hrk
  have hSD : D.sigmaMatrix * ((D.V)ᵀ * colSliceIdx D.V (leadIdx hb_n)) =
      Matrix.of fun (i : Fin m) (k : Fin b) ↦ if i = leadIdx hb_m k then
        D.s ⟨k.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le k.2 hb_m, lt_of_lt_of_le k.2 hb_n⟩⟩ else 0 := by
    rw [hVD]; ext i k; rw [Matrix.mul_apply, Finset.sum_eq_single (leadIdx hb_n k)]
    · simp only [↓reduceIte, mul_one, Matrix.FullSVD.sigmaMatrix_apply, Matrix.of_apply]
      by_cases hik : i.1 = (leadIdx hb_n k).1
      · have hik' : i.1 = k.1 := by simpa only [val_leadIdx] using hik
        rw [dite_eq_left hik, ite_eq_left (Fin.ext hik')]; congr 1; exact Fin.ext hik'
      · rw [dite_eq_right hik, ite_eq_right (fun h ↦ hik (by simp [h]))]
    · intro r _ hrk; simp [hrk]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  calc A * colSliceIdx D.V (leadIdx hb_n)
      = D.U * (D.sigmaMatrix * ((D.V)ᵀ * colSliceIdx D.V (leadIdx hb_n))) := by
        rw [hA, Matrix.FullSVD.eval_def]; simp only [Matrix.mul_assoc]
    _ = colSliceIdx D.U (leadIdx hb_m) * Matrix.diagonal (fun k : Fin b ↦
          D.s ⟨k.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le k.2 hb_m, lt_of_lt_of_le k.2 hb_n⟩⟩) := by
        rw [hSD]; ext i k; rw [Matrix.mul_apply, Finset.sum_eq_single (leadIdx hb_m k)]
        · simp [colSliceIdx_apply, Matrix.mul_diagonal]
        · intro r _ hrk; simp [hrk]
        · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma range_colSliceIdx_mul_V_eq_colSpanLead_U {m n b : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A)
    (hb_m : b ≤ m) (hb_n : b ≤ n)
    (hs_pos : ∀ k : Fin b,
      0 < D.s ⟨k.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le k.2 hb_m, lt_of_lt_of_le k.2 hb_n⟩⟩)
    {V : Matrix.orthogonalGroup (Fin n) ℝ}
    (hV_span : colSpanLead hb_n (V : Matrix (Fin n) (Fin n) ℝ) = colSpanLead hb_n D.V) :
    LinearMap.range
        (colSliceIdx (A * (V : Matrix (Fin n) (Fin n) ℝ)) (leadIdx hb_n)).mulVecLin =
      colSpanLead hb_m D.U := by
  have himg : ∀ Q : Matrix (Fin n) (Fin n) ℝ,
      LinearMap.range (colSliceIdx (A * Q) (leadIdx hb_n)).mulVecLin =
        (colSpanLead hb_n Q).map A.mulVecLin := fun Q ↦ by
    rw [← mul_colSliceIdx]; ext y
    simp only [colSliceIdx_def, Submodule.mem_map, mem_colSpanLead_iff,
      LinearMap.mem_range, Matrix.mulVecLin_apply]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨_, ⟨c, rfl⟩, by rwa [← Matrix.mulVec_mulVec] at hc⟩,
      fun ⟨_, ⟨c, rfl⟩, hx⟩ ↦ ⟨c, by rwa [← Matrix.mulVec_mulVec]⟩⟩
  have hADV_span : LinearMap.range (colSliceIdx (A * D.V) (leadIdx hb_n)).mulVecLin =
      colSpanLead hb_m D.U := by
    rw [← mul_colSliceIdx, mul_colSliceIdx_leadIdx_V_eq_of_isFullSVD hD hb_m hb_n]; ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, mem_colSpanLead_iff, colSliceIdx_def]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨_, by rwa [← Matrix.mulVec_mulVec] at hc⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    refine ⟨fun k ↦
        (D.s ⟨k.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le k.2 hb_m, lt_of_lt_of_le k.2 hb_n⟩⟩)⁻¹ * c k,
      ?_⟩
    rw [← Matrix.mulVec_mulVec]
    have hdiag : Matrix.diagonal (fun k : Fin b ↦
          D.s ⟨k.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le k.2 hb_m, lt_of_lt_of_le k.2 hb_n⟩⟩) *ᵥ
        (fun k : Fin b ↦
          (D.s ⟨k.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le k.2 hb_m, lt_of_lt_of_le k.2 hb_n⟩⟩)⁻¹ *
            c k) = c := by
      ext k; rw [Matrix.mulVec_diagonal, ← mul_assoc, mul_inv_cancel₀ (hs_pos k).ne', one_mul]
    rwa [hdiag]
  rw [himg (V : Matrix (Fin n) (Fin n) ℝ), hV_span, ← himg D.V, hADV_span]

/-- **Exact subspace optimality of `stepNN`**: if `D` is a full SVD of `A` with strictly positive
leading `b` singular values and the sample matrix `sampleMatrix A G q` has column space equal to
`colSpanLead hb_n D.V`, then `((stepNN A hb_n G q).U, (stepNN A hb_n G q).V)` is an optimal
rotation pair for `D`. -/
theorem isOptimalRotationPair_stepNN {m n b : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A) (hb_m : b ≤ m) (hb_n : b ≤ n)
    (hs_pos : ∀ k : Fin b,
      0 < D.s ⟨k.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le k.2 hb_m, lt_of_lt_of_le k.2 hb_n⟩⟩)
    {G : Matrix (Fin m) (Fin b) ℝ} {q : ℕ}
    (hspan : LinearMap.range (sampleMatrix A G q).mulVecLin = colSpanLead hb_n D.V) :
    IsOptimalRotationPair D hb_m hb_n (stepNN A hb_n G q).U (stepNN A hb_n G q).V := by
  rcases (Matrix.FullSVD.isFullSVD_iff D A).mp hD with ⟨hDU, hDV, -, -, -⟩
  have hY_rank : (sampleMatrix A G q).rank = b := by
    change Module.finrank ℝ (LinearMap.range (sampleMatrix A G q).mulVecLin) = b
    rw [hspan, finrank_colSpanLead_of_mem_orthogonalGroup hb_n hDV]
  have hV_opt : colSpanLead hb_n ((stepNN A hb_n G q).V : Matrix (Fin n) (Fin n) ℝ) =
      colSpanLead hb_n D.V := by
    rw [stepNN_V, ← range_mulVecLin_eq_colSpanLead_qrOrthogonalFactor_of_rank_eq hb_n hY_rank,
      hspan]
  have hAV_span : LinearMap.range
      (colSliceIdx (A * ((stepNN A hb_n G q).V : Matrix (Fin n) (Fin n) ℝ))
        (leadIdx hb_n)).mulVecLin = colSpanLead hb_m D.U :=
    range_colSliceIdx_mul_V_eq_colSpanLead_U hD hb_m hb_n hs_pos hV_opt
  have hAV_rank : (colSliceIdx (A * ((stepNN A hb_n G q).V : Matrix (Fin n) (Fin n) ℝ))
      (leadIdx hb_n)).rank = b := by
    change Module.finrank ℝ (LinearMap.range _) = b
    rw [hAV_span, finrank_colSpanLead_of_mem_orthogonalGroup hb_m hDU]
  have hU_opt : colSpanLead hb_m ((stepNN A hb_n G q).U : Matrix (Fin m) (Fin m) ℝ) =
      colSpanLead hb_m D.U := by
    rw [stepNN_U, ← range_mulVecLin_eq_colSpanLead_qrOrthogonalFactor_of_rank_eq hb_m hAV_rank,
      hAV_span]
  exact isOptimalRotationPair_iff.mpr ⟨hU_opt, hV_opt⟩
/-- Under exact subspace capture by `sampleMatrix A G q`, the top-right off-diagonal block `T_{12}`
of `(stepNN A hb_n G q).T` vanishes identically alongside `T_{21} = 0`. -/
theorem topRightBlock_stepNN_T_eq_zero {m n b : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A) (hb_m : b ≤ m) (hb_n : b ≤ n)
    (hs_pos : ∀ k : Fin b,
      0 < D.s ⟨k.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le k.2 hb_m, lt_of_lt_of_le k.2 hb_n⟩⟩)
    {G : Matrix (Fin m) (Fin b) ℝ} {q : ℕ}
    (hspan : LinearMap.range (sampleMatrix A G q).mulVecLin = colSpanLead hb_n D.V) :
    topRightBlock (stepNN A hb_n G q).T hb_m hb_n = 0 := by
  rw [stepNN_T]
  exact (isOptimalRotationPair_stepNN hD hb_m hb_n hs_pos hspan).topRightBlock_eq_zero hD
/-- Under exact subspace capture by `sampleMatrix A G q`, `(stepNN A hb_n G q).ssPart` recovers
the exact leading `b` singular values of `A`. -/
theorem stepNN_ssPart_eq_singularValues {m n b : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A) (hb_m : b ≤ m) (hb_n : b ≤ n)
    (hs_pos : ∀ k : Fin b,
      0 < D.s ⟨k.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le k.2 hb_m, lt_of_lt_of_le k.2 hb_n⟩⟩)
    {G : Matrix (Fin m) (Fin b) ℝ} {q : ℕ}
    (hspan : LinearMap.range (sampleMatrix A G q).mulVecLin = colSpanLead hb_n D.V)
    (i : Fin b) :
    (stepNN A hb_n G q).ssPart i =
      (A.toEuclideanLin).singularValues (⟨i.1, lt_of_lt_of_le i.2 hb_n⟩ : Fin n) := by
  rw [stepNN_ssPart_eq_topLeftBlock_singularValues A hb_m hb_n G q i, stepNN_T]
  exact (isOptimalRotationPair_stepNN hD hb_m hb_n hs_pos hspan).singularValues_topLeftBlock hD i
/-- Under exact subspace capture by `sampleMatrix A G q`, the nuclear norm of `A` splits exactly
as `(∑ i : Fin b, (stepNN A hb_n G q).ssPart i) + ‖T_{22}‖_*`. -/
theorem nuclearNorm_eq_sum_stepNN_ssPart_add_botRightBlock {m n b : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A)
    (hb_m : b ≤ m) (hb_n : b ≤ n)
    (hs_pos : ∀ k : Fin b,
      0 < D.s ⟨k.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le k.2 hb_m, lt_of_lt_of_le k.2 hb_n⟩⟩)
    {G : Matrix (Fin m) (Fin b) ℝ} {q : ℕ}
    (hspan : LinearMap.range (sampleMatrix A G q).mulVecLin = colSpanLead hb_n D.V) :
    Matrix.nuclearNorm A = (∑ i : Fin b, (stepNN A hb_n G q).ssPart i) +
      Matrix.nuclearNorm (botRightBlock (stepNN A hb_n G q).T hb_m hb_n) := by
  rw [sum_stepNN_ssPart_eq_nuclearNorm_topLeftBlock A hb_m hb_n G q, stepNN_T]
  exact (isOptimalRotationPair_stepNN hD hb_m hb_n hs_pos hspan).nuclearNorm_eq_add hD

/-- Concrete `Fin 3 × Fin 2` witness at block size `b = 1` and power-iteration count `q = 1` with
non-identity orthogonal SVD factors `D.U ≠ 1` and `D.V ≠ 1` satisfying all hypotheses of
`isOptimalRotationPair_stepNN` and recovering `σ₁(A) = 5` and `‖A‖_* = 7`. -/
theorem exists_stepNN_optimal_witness_fin_three_two :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (D : Matrix.FullSVD 3 2) (G : Matrix (Fin 3) (Fin 1) ℝ),
      D.IsFullSVD A ∧ D.U ≠ 1 ∧ D.V ≠ 1 ∧ (∀ k : Fin 1, 0 < D.s ⟨k.1, by omega⟩) ∧
      LinearMap.range (sampleMatrix A G 1).mulVecLin = colSpanLead (by decide : 1 ≤ 2) D.V ∧
      (stepNN A (by decide : 1 ≤ 2) G 1).ssPart 0 = 5 ∧ Matrix.nuclearNorm A = 7 := by
  let D : Matrix.FullSVD 3 2 := ⟨witnessUTVFinThreeTwo.U.1, ![5, 2], witnessUTVFinThreeTwo.V.1⟩
  let A : Matrix (Fin 3) (Fin 2) ℝ := D.eval
  have hD : D.IsFullSVD A := (Matrix.FullSVD.isFullSVD_iff D A).mpr
    ⟨witnessUTVFinThreeTwo.U.2, witnessUTVFinThreeTwo.V.2,
      fun i ↦ by fin_cases i <;> norm_num [D],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num [D], rfl⟩
  let hb₃ : 1 ≤ 3 := by decide
  let hb₂ : 1 ≤ 2 := by decide
  let G : Matrix (Fin 3) (Fin 1) ℝ := colSliceIdx D.U (leadIdx hb₃)
  have hUtU := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp witnessUTVFinThreeTwo.U.2
  have hVVt := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp witnessUTVFinThreeTwo.V.2
  have hUtG : ∀ i : Fin 3, ((D.U)ᵀ * G) i 0 = if i = 0 then 1 else 0 := fun i ↦ by
    simpa only [G, Matrix.mul_apply, Matrix.transpose_apply, colSliceIdx_apply,
      show leadIdx hb₃ 0 = (0 : Fin 3) from rfl, Matrix.one_apply] using
      congrFun (congrFun hUtU i) 0
  have hVtY : ∀ j : Fin 2, ((D.V)ᵀ * sampleMatrix A G 1) j 0 = if j = 0 then 125 else 0 :=
    fun j ↦ by
      have hj : j.1 < min 3 2 := j.2
      rw [transpose_V_mul_sampleMatrix_apply_of_lt hD G 1 hj 0, hUtG]; fin_cases j <;> norm_num [D]
  have hY_eq : sampleMatrix A G 1 = (125 : ℝ) • colSliceIdx D.V (leadIdx hb₂) := by
    have hmul : D.V * ((D.V)ᵀ * sampleMatrix A G 1) = sampleMatrix A G 1 := by
      rw [← Matrix.mul_assoc, hVVt, Matrix.one_mul]
    rw [← hmul]; ext j k; have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hVtY 0, hVtY 1]
    simp [colSliceIdx_apply, show leadIdx hb₂ 0 = (0 : Fin 2) from rfl, mul_comm]
  have hspan : LinearMap.range (sampleMatrix A G 1).mulVecLin = colSpanLead hb₂ D.V := by
    rw [hY_eq]; ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec,
      mem_colSpanLead_iff, colSliceIdx_def]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨(125 : ℝ) • c, by rwa [Matrix.mulVec_smul]⟩,
      fun ⟨c, hc⟩ ↦ ⟨(125 : ℝ)⁻¹ • c, by rw [Matrix.mulVec_smul, smul_smul]; norm_num [hc]⟩⟩
  have hs_pos : ∀ k : Fin 1, 0 < D.s ⟨k.1, by omega⟩ := fun k ↦ by fin_cases k; norm_num [D]
  have hss0 : (stepNN A hb₂ G 1).ssPart 0 = 5 := by
    rw [stepNN_ssPart_eq_singularValues hD hb₃ hb₂ hs_pos hspan 0]
    simpa [D] using (hD.singularValues_eq ⟨0, by decide⟩).symm
  have hnn : Matrix.nuclearNorm A = 7 := by
    rw [hD.toOrderedThinSVD.1.nuclearNorm_eq]; change ∑ i : Fin 2, D.s i = 7
    rw [Fin.sum_univ_two]; norm_num [D]
  have hw := isUTVFactorization_witnessUTVFinThreeTwo
  exact ⟨A, D, G, hD, hw.2.2.1, hw.2.2.2, hs_pos, hspan, hss0, hnn⟩

end StepNN

/-! ### 4. Numerical Rank and Early Threshold Stopping -/

section NumericalRankStopping

/-- If `0 ≤ tol` and `A.numericalRank tol ≤ k`, then every trailing singular value `σ_i(A)` with
`k ≤ i < min m n` is bounded above by `tol`. -/
theorem singularValues_le_of_numericalRank_le {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {tol : ℝ} (htol : 0 ≤ tol) (hrank : A.numericalRank tol ≤ k)
    {i : ℕ} (hi : k ≤ i) (hi_lt : i < min m n) :
    (A.toEuclideanLin).singularValues (⟨i, hi_lt⟩ : Fin (min m n)) ≤ tol :=
  ((A.toEuclideanLin).singularValues_antitone hi).trans
    ((Matrix.numericalRank_le_iff A htol k).mp hrank)

/-- Exact singular-value tail formula for `Matrix.nuclearNorm A` truncated at `k ≤ min m n`. -/
theorem nuclearNorm_sub_sum_lead_singularValues {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hk : k ≤ min m n) :
    Matrix.nuclearNorm A - ∑ i : Fin k, (A.toEuclideanLin).singularValues
        (⟨i.1, lt_of_lt_of_le i.2 (hk.trans (min_le_right m n))⟩ : Fin n) =
      ∑ r : Fin (min m n - k), (A.toEuclideanLin).singularValues (tailIdx hk r) := by
  rw [nuclearNorm_eq_sum_min_singularValues, ← Equiv.sum_comp (finSplitEquiv hk),
    Fintype.sum_sum_type]
  have hlead : ∑ i : Fin k, (A.toEuclideanLin).singularValues (finSplitEquiv hk (Sum.inl i)) =
      ∑ i : Fin k, (A.toEuclideanLin).singularValues
        (⟨i.1, lt_of_lt_of_le i.2 (hk.trans (min_le_right m n))⟩ : Fin n) :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  have htail : ∑ r : Fin (min m n - k),
      (A.toEuclideanLin).singularValues (finSplitEquiv hk (Sum.inr r)) =
      ∑ r : Fin (min m n - k), (A.toEuclideanLin).singularValues (tailIdx hk r) :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hlead, htail, add_sub_cancel_left]

/-- Truncating the singular-value sum at `k ≤ min m n` never overestimates `Matrix.nuclearNorm A`.
-/
theorem sub_sum_lead_singularValues_nonneg {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hk : k ≤ min m n) :
    0 ≤ Matrix.nuclearNorm A - ∑ i : Fin k, (A.toEuclideanLin).singularValues
      (⟨i.1, lt_of_lt_of_le i.2 (hk.trans (min_le_right m n))⟩ : Fin n) := by
  rw [nuclearNorm_sub_sum_lead_singularValues A hk]
  exact Finset.sum_nonneg fun _ _ ↦ (A.toEuclideanLin).singularValues_nonneg _

/-- If `0 ≤ tol`, `k ≤ min m n`, and `A.numericalRank tol ≤ k`, then omitting the trailing
`min m n - k` singular values incurs nuclear-norm error at most `(min m n - k) * tol`. -/
theorem nuclearNorm_sub_sum_lead_singularValues_le_of_numericalRank_le {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {tol : ℝ} (htol : 0 ≤ tol) (hk : k ≤ min m n)
    (hrank : A.numericalRank tol ≤ k) :
    Matrix.nuclearNorm A - ∑ i : Fin k, (A.toEuclideanLin).singularValues
        (⟨i.1, lt_of_lt_of_le i.2 (hk.trans (min_le_right m n))⟩ : Fin n) ≤
      ((min m n - k : ℕ) : ℝ) * tol := by
  rw [nuclearNorm_sub_sum_lead_singularValues A hk]
  calc ∑ r : Fin (min m n - k), (A.toEuclideanLin).singularValues (tailIdx hk r)
      ≤ ∑ _r : Fin (min m n - k), tol := Finset.sum_le_sum fun r _ ↦
        singularValues_le_of_numericalRank_le htol hrank
          (by simp only [val_tailIdx]; omega) (tailIdx hk r).2
    _ = ((min m n - k : ℕ) : ℝ) * tol := by simp

/-- **Numerical-rank early threshold stopping bounds**: when `0 ≤ tol`, `k ≤ min m n`, and
`A.numericalRank tol ≤ k`, every trailing singular value `σ_i(A)` (`k ≤ i < min m n`) is at most
`tol` and the truncated `k`-term singular-value sum approximates `Matrix.nuclearNorm A` within
`[0, (min m n - k) * tol]`. -/
theorem numericalRank_truncation_nuclearNorm_bounds {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {tol : ℝ} (htol : 0 ≤ tol) (hk : k ≤ min m n)
    (hrank : A.numericalRank tol ≤ k) :
    (∀ {i : ℕ}, k ≤ i → ∀ (hi_lt : i < min m n),
      (A.toEuclideanLin).singularValues (⟨i, hi_lt⟩ : Fin (min m n)) ≤ tol) ∧
      0 ≤ Matrix.nuclearNorm A - ∑ i : Fin k, (A.toEuclideanLin).singularValues
        (⟨i.1, lt_of_lt_of_le i.2 (hk.trans (min_le_right m n))⟩ : Fin n) ∧
      Matrix.nuclearNorm A - ∑ i : Fin k, (A.toEuclideanLin).singularValues
          (⟨i.1, lt_of_lt_of_le i.2 (hk.trans (min_le_right m n))⟩ : Fin n) ≤
        ((min m n - k : ℕ) : ℝ) * tol :=
  ⟨fun hi hi_lt ↦ singularValues_le_of_numericalRank_le htol hrank hi hi_lt,
    sub_sum_lead_singularValues_nonneg A hk,
    nuclearNorm_sub_sum_lead_singularValues_le_of_numericalRank_le htol hk hrank⟩

/-- Early termination after an optimal `stepNN` block when `A.numericalRank tol ≤ b`: the single
block sum `∑ i : Fin b, (stepNN A hb_n G q).ssPart i` underestimates `Matrix.nuclearNorm A` by at
most `(min m n - b) * tol`. -/
theorem nuclearNorm_sub_sum_stepNN_ssPart_bounds_of_numericalRank_le {m n b : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {D : Matrix.FullSVD m n} (hD : D.IsFullSVD A)
    (hb_m : b ≤ m) (hb_n : b ≤ n)
    (hs_pos : ∀ k : Fin b,
      0 < D.s ⟨k.1, Nat.lt_min.mpr ⟨lt_of_lt_of_le k.2 hb_m, lt_of_lt_of_le k.2 hb_n⟩⟩)
    {G : Matrix (Fin m) (Fin b) ℝ} {q : ℕ}
    (hspan : LinearMap.range (sampleMatrix A G q).mulVecLin = colSpanLead hb_n D.V)
    {tol : ℝ} (htol : 0 ≤ tol) (hrank : A.numericalRank tol ≤ b) :
    0 ≤ Matrix.nuclearNorm A - ∑ i : Fin b, (stepNN A hb_n G q).ssPart i ∧
      Matrix.nuclearNorm A - ∑ i : Fin b, (stepNN A hb_n G q).ssPart i ≤
        ((min m n - b : ℕ) : ℝ) * tol := by
  have hb_min : b ≤ min m n := le_min hb_m hb_n
  have hsum : ∑ i : Fin b, (stepNN A hb_n G q).ssPart i = ∑ i : Fin b,
      (A.toEuclideanLin).singularValues
        (⟨i.1, lt_of_lt_of_le i.2 (hb_min.trans (min_le_right m n))⟩ : Fin n) :=
    Finset.sum_congr rfl fun i _ ↦ stepNN_ssPart_eq_singularValues hD hb_m hb_n hs_pos hspan i
  rw [hsum]
  exact ⟨sub_sum_lead_singularValues_nonneg A hb_min,
    nuclearNorm_sub_sum_lead_singularValues_le_of_numericalRank_le htol hb_min hrank⟩

end NumericalRankStopping

end Papers.arxiv_1903_11543
