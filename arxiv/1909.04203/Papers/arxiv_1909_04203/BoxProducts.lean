module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. B. Scott, Eric Mjolsness, "Novel
   diffusion-derived distance measures for graphs", arXiv:1909.04203 (v1),
   https://arxiv.org/abs/1909.04203. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1909_04203.Defs
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Graph Box-Product Diffusion Bounds

Formalization of Section 3.3 (`GDWEC.tex:687-789`, `1434-1439`, Theorem 3 and box-product upper
bounds) from C. B. Scott and E. Mjolsness, *Novel diffusion-derived distance measures for graphs*
(`arXiv:1909.04203v1`, `GDWEC.tex`), built under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_1909_04203.paperLaplacian_boxProd`,
  `Papers.arxiv_1909_04203.lapExpKernel_boxProd`: Kronecker-sum decomposition of the Laplacian
  and Kronecker-product factorization of the heat kernel on `G □ H`.
* `Papers.arxiv_1909_04203.kronecker_isOrthoProlongation`: column-orthonormality of Kronecker
  products of column-orthonormal prolongation matrices.
* `Papers.arxiv_1909_04203.expDiffObj_boxProd_le_left`,
  `Papers.arxiv_1909_04203.expDiffObj_boxProd_le_right`,
  `Papers.arxiv_1909_04203.expDiffDistAtTimeAlpha_boxProd_le`,
  `Papers.arxiv_1909_04203.expDiffDistAtTimeAlpha_boxProd_sInf_le`,
  `Papers.arxiv_1909_04203.expDiffDistAtTimeAlpha_boxProd_le_sum_norms`,
  `Papers.arxiv_1909_04203.expDiffDistAtTimeAlpha_boxProd_le_min`,
  `Papers.arxiv_1909_04203.expDiffDistAtTimeAlpha_boxProd_sInf_le_min`: Theorem 3
  (`GDWEC.tex:687-774`) and its convex-combination, summed-norm, and `min` box-product bounds.
* `Papers.arxiv_1909_04203.expDiffObj_boxProd_self_le`,
  `Papers.arxiv_1909_04203.expDiffDistAtTimeAlpha_boxProd_self_le`,
  `Papers.arxiv_1909_04203.instDecidableRelSquareGridGraphAdj`,
  `Papers.arxiv_1909_04203.expDiffDistAtTimeAlpha_squareGridGraph_le`,
  `Papers.arxiv_1909_04203.expDiffDistAtTimeAlpha_squareGridGraph_succ_le`: identical-factor
  box-product bounds and specializations to square grids `\mathrm{Sq}_n = \mathrm{Pa}_n \Box
  \mathrm{Pa}_n` (`GDWEC.tex:776-789`, `1434-1439`).

## Source correspondence

* `GDWEC.tex:312-318`, `GDWEC.tex:702-727`: `paperLaplacian_boxProd`, `lapExpKernel_boxProd`.
* `GDWEC.tex:687-774`: `kronecker_isOrthoProlongation`, `expDiffObj_boxProd_le_left`,
  `expDiffObj_boxProd_le_right`, `expDiffDistAtTimeAlpha_boxProd_le`,
  `expDiffDistAtTimeAlpha_boxProd_sInf_le`, `expDiffDistAtTimeAlpha_boxProd_le_sum_norms`,
  `expDiffDistAtTimeAlpha_boxProd_le_min`, `expDiffDistAtTimeAlpha_boxProd_sInf_le_min`.
* `GDWEC.tex:776-789`, `GDWEC.tex:1434-1439`: `expDiffObj_boxProd_self_le`,
  `expDiffDistAtTimeAlpha_boxProd_self_le`, `instDecidableRelSquareGridGraphAdj`,
  `expDiffDistAtTimeAlpha_squareGridGraph_le`, `expDiffDistAtTimeAlpha_squareGridGraph_succ_le`.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius Kronecker

namespace Papers.arxiv_1909_04203

/-! ### 1. Private Frobenius-Norm Prolongation Helpers -/

private lemma frobenius_norm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = (A.transpose * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

private lemma norm_mul_left_eq_of_isOrthoProlongation {V₁ V₂ W : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W] [DecidableEq V₁]
    {P : Matrix V₂ V₁ ℝ} (hP : IsOrthoProlongation P) (M : Matrix V₁ W ℝ) :
    ‖P * M‖ = ‖M‖ := by
  have hsq : ‖P * M‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul]
    calc ((P * M).transpose * (P * M)).trace
        = (M.transpose * (P.transpose * P) * M).trace := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (M.transpose * M).trace := by
            rw [isOrthoProlongation_iff.mp hP, Matrix.mul_one]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

private lemma norm_mul_left_le_of_isOrthoProlongation {V₁ V₂ W : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W] [DecidableEq V₁]
    {P : Matrix V₂ V₁ ℝ} (hP : IsOrthoProlongation P) (M : Matrix V₁ W ℝ) :
    ‖P * M‖ ≤ ‖M‖ :=
  (norm_mul_left_eq_of_isOrthoProlongation hP M).le

private lemma norm_mul_right_le_of_isOrthoProlongation {W V₁ V₂ : Type*}
    [Fintype W] [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    {P : Matrix V₂ V₁ ℝ} (hP : IsOrthoProlongation P) (M : Matrix W V₂ ℝ) :
    ‖M * P‖ ≤ ‖M‖ := by
  classical
  have hP' : P.transpose * P = 1 := isOrthoProlongation_iff.mp hP
  let proj : Matrix V₂ V₂ ℝ := P * P.transpose
  have hproj_symm : proj.transpose = proj := by
    simp [proj, Matrix.transpose_mul]
  have hproj_idem : proj * proj = proj := by
    calc (P * P.transpose) * (P * P.transpose)
        = P * (P.transpose * P) * P.transpose := by simp only [Matrix.mul_assoc]
      _ = proj := by rw [hP', Matrix.mul_one]
  have h1_idem : (1 - proj) * (1 - proj) = 1 - proj := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, hproj_idem]
    abel
  have h1_symm : (1 - proj).transpose = 1 - proj := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hproj_symm]
  have hMP_sq : ‖M * P‖ ^ 2 = (M.transpose * M * proj).trace := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul]
    calc ((M * P).transpose * (M * P)).trace
        = (P.transpose * (M.transpose * M * P)).trace := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (M.transpose * M * P * P.transpose).trace := by
            rw [Matrix.trace_mul_comm]
      _ = (M.transpose * M * proj).trace := by simp only [proj, Matrix.mul_assoc]
  have hM1_sq : ‖M * (1 - proj)‖ ^ 2 = (M.transpose * M * (1 - proj)).trace := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul]
    calc ((M * (1 - proj)).transpose * (M * (1 - proj))).trace
        = ((1 - proj) * (M.transpose * M * (1 - proj))).trace := by
            simp only [Matrix.transpose_mul, h1_symm, Matrix.mul_assoc]
      _ = (M.transpose * M * (1 - proj) * (1 - proj)).trace := by
            rw [Matrix.trace_mul_comm]
      _ = (M.transpose * M * (1 - proj)).trace := by
            rw [Matrix.mul_assoc _ (1 - proj) (1 - proj), h1_idem]
  have hpyth : ‖M‖ ^ 2 = ‖M * P‖ ^ 2 + ‖M * (1 - proj)‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul, hMP_sq, hM1_sq, ← Matrix.trace_add,
      ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
  have hsq : ‖M * P‖ ^ 2 ≤ ‖M‖ ^ 2 := by
    linarith [sq_nonneg ‖M * (1 - proj)‖]
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

private lemma frobenius_norm_kronecker {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) :
    ‖A ⊗ₖ B‖ = ‖A‖ * ‖B‖ := by
  have hsq : ‖A ⊗ₖ B‖ ^ 2 = (‖A‖ * ‖B‖) ^ 2 := by
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.kroneckerMap_apply]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    ring
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h

/-! ### 2. Box-Product Laplacian and Heat Kernel (`GDWEC.tex:312-318`, `702-727`) -/

section BoxProd

/-- Degree of a vertex `(u, w)` in the Cartesian (box) product `G □ H`. -/
private lemma degree_boxProd {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W)
    [G.LocallyFinite] [H.LocallyFinite] [(G □ H).LocallyFinite] (u : V) (w : W) :
    (G □ H).degree (u, w) = G.degree u + H.degree w := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  let S₁ : Finset (V × W) := (G.neighborFinset u).image (fun u' ↦ (u', w))
  let S₂ : Finset (V × W) := (H.neighborFinset w).image (fun w' ↦ (u, w'))
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨u', hu', rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨w', _, heq⟩
    have hu_eq : u = u' := (Prod.mk.inj heq).1
    subst hu_eq
    exact G.loopless.irrefl u ((SimpleGraph.mem_neighborFinset G u u).mp hu')
  have hunion : (G □ H).neighborFinset (u, w) = S₁ ∪ S₂ := by
    ext ⟨u', w'⟩
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.boxProd_adj, Finset.mem_union,
      Finset.mem_image, S₁, S₂]
    constructor
    · rintro (⟨hadjG, hw⟩ | ⟨hadjH, hu⟩)
      · exact Or.inl ⟨u', hadjG, Prod.ext rfl hw⟩
      · exact Or.inr ⟨w', hadjH, Prod.ext hu rfl⟩
    · rintro (⟨u'', hadjG, heq⟩ | ⟨w'', hadjH, heq⟩)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact Or.inl ⟨hadjG, rfl⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact Or.inr ⟨hadjH, rfl⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]

/-- Kronecker-sum decomposition of `paperLaplacian` on a Cartesian (box) product (`GDWEC.tex:705`):
`L(G □ H) = L(G) ⊕ L(H)`. -/
theorem paperLaplacian_boxProd {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    paperLaplacian (G □ H) = (paperLaplacian G).kroneckerSum (paperLaplacian H) := by
  ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
  rw [Matrix.kroneckerSum_apply, paperLaplacian_apply, paperLaplacian_apply, paperLaplacian_apply]
  by_cases hu : u₁ = u₂ <;> by_cases hw : w₁ = w₂
  · subst hu; subst hw
    simp only [↓reduceIte]
    have hinst : ∀ (i₁ i₂ : Fintype ((G □ H).neighborSet (u₁, w₁))),
        @SimpleGraph.degree _ (G □ H) (u₁, w₁) i₁ = @SimpleGraph.degree _ (G □ H) (u₁, w₁) i₂ :=
      fun i₁ i₂ ↦ congrArg (@SimpleGraph.degree _ (G □ H) (u₁, w₁)) (Subsingleton.elim i₁ i₂)
    rw [hinst _ _, degree_boxProd G H u₁ w₁, Nat.cast_add, neg_add]
  · subst hu
    have hne : ((u₁, w₁) : V × W) ≠ (u₁, w₂) := fun h ↦ hw (Prod.mk.inj h).2
    simp [hw, hne, SimpleGraph.boxProd_adj]
  · subst hw
    have hne : ((u₁, w₁) : V × W) ≠ (u₂, w₁) := fun h ↦ hu (Prod.mk.inj h).1
    simp [hu, hne, SimpleGraph.boxProd_adj]
  · have hne : ((u₁, w₁) : V × W) ≠ (u₂, w₂) := fun h ↦ hu (Prod.mk.inj h).1
    simp [hu, hw, hne, SimpleGraph.boxProd_adj]

/-- Kronecker-product factorization of the Laplacian exponential kernel on `G □ H`
(`GDWEC.tex:721-726`): `exp(c • L(G □ H)) = exp(c • L(G)) ⊗ₖ exp(c • L(H))`. -/
theorem lapExpKernel_boxProd {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] (c : ℝ) :
    lapExpKernel (G □ H) c = lapExpKernel G c ⊗ₖ lapExpKernel H c := by
  rw [lapExpKernel_def, lapExpKernel_def, lapExpKernel_def, paperLaplacian_boxProd,
    Matrix.exp_smul_kroneckerSum]

/-! ### 3. Theorem 3: Upper Bounds for Graph Box Products (`GDWEC.tex:687-789`, `1434-1439`) -/

/-- Kronecker product of two column-orthonormal prolongation matrices is column-orthonormal. -/
theorem kronecker_isOrthoProlongation {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₂] [Fintype W₂]
    [DecidableEq V₁] [DecidableEq W₁]
    {P₁ : Matrix V₂ V₁ ℝ} {P₂ : Matrix W₂ W₁ ℝ}
    (hP₁ : IsOrthoProlongation P₁) (hP₂ : IsOrthoProlongation P₂) :
    IsOrthoProlongation (P₁ ⊗ₖ P₂) := by
  rw [isOrthoProlongation_iff] at hP₁ hP₂ ⊢
  have htr : (P₁ ⊗ₖ P₂).transpose = P₁.transpose ⊗ₖ P₂.transpose := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rfl
  rw [htr, ← Matrix.mul_kronecker_mul, hP₁, hP₂, Matrix.one_kronecker_one]

/-- First cross-term upper bound for `√(expDiffObj)` on `G₁⁽¹⁾ □ G₁⁽²⁾` and `G₂⁽¹⁾ □ G₂⁽²⁾`
(`GDWEC.tex:736-755`):
`√(expDiffObj (G₁₁ □ G₁₂) (G₂₁ □ G₂₂) t α (P₁ ⊗ₖ P₂)) ≤
  ‖exp((t/α) L(G₁₁))‖ * √(expDiffObj G₁₂ G₂₂ t α P₂) +
  ‖exp((α t) L(G₂₂))‖ * √(expDiffObj G₁₁ G₂₁ t α P₁)`. -/
theorem expDiffObj_boxProd_le_left {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W₁] [Fintype W₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W₁] [DecidableEq W₂]
    (G₁₁ : SimpleGraph V₁) (G₁₂ : SimpleGraph W₁)
    (G₂₁ : SimpleGraph V₂) (G₂₂ : SimpleGraph W₂)
    [DecidableRel G₁₁.Adj] [DecidableRel G₁₂.Adj]
    [DecidableRel G₂₁.Adj] [DecidableRel G₂₂.Adj]
    (t α : ℝ) {P₁ : Matrix V₂ V₁ ℝ} {P₂ : Matrix W₂ W₁ ℝ}
    (hP₁ : IsOrthoProlongation P₁) (hP₂ : IsOrthoProlongation P₂) :
    Real.sqrt (expDiffObj (G₁₁ □ G₁₂) (G₂₁ □ G₂₂) t α (P₁ ⊗ₖ P₂)) ≤
      ‖lapExpKernel G₁₁ (t / α)‖ * Real.sqrt (expDiffObj G₁₂ G₂₂ t α P₂) +
        ‖lapExpKernel G₂₂ (α * t)‖ * Real.sqrt (expDiffObj G₁₁ G₂₁ t α P₁) := by
  rw [expDiffObj_def, expDiffObj_def, expDiffObj_def,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    lapExpKernel_boxProd, lapExpKernel_boxProd,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  let E₁₁ := lapExpKernel G₁₁ (t / α)
  let E₁₂ := lapExpKernel G₁₂ (t / α)
  let E₂₁ := lapExpKernel G₂₁ (α * t)
  let E₂₂ := lapExpKernel G₂₂ (α * t)
  have hsplit : (P₁ * E₁₁) ⊗ₖ (P₂ * E₁₂) - (E₂₁ * P₁) ⊗ₖ (E₂₂ * P₂) =
      (P₁ * E₁₁) ⊗ₖ (P₂ * E₁₂ - E₂₂ * P₂) + (P₁ * E₁₁ - E₂₁ * P₁) ⊗ₖ (E₂₂ * P₂) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
    ring
  calc ‖(P₁ * E₁₁) ⊗ₖ (P₂ * E₁₂) - (E₂₁ * P₁) ⊗ₖ (E₂₂ * P₂)‖
      = ‖(P₁ * E₁₁) ⊗ₖ (P₂ * E₁₂ - E₂₂ * P₂) + (P₁ * E₁₁ - E₂₁ * P₁) ⊗ₖ (E₂₂ * P₂)‖ :=
        congrArg norm hsplit
    _ ≤ ‖(P₁ * E₁₁) ⊗ₖ (P₂ * E₁₂ - E₂₂ * P₂)‖ + ‖(P₁ * E₁₁ - E₂₁ * P₁) ⊗ₖ (E₂₂ * P₂)‖ :=
        norm_add_le _ _
    _ = ‖P₁ * E₁₁‖ * ‖P₂ * E₁₂ - E₂₂ * P₂‖ + ‖P₁ * E₁₁ - E₂₁ * P₁‖ * ‖E₂₂ * P₂‖ := by
        rw [frobenius_norm_kronecker, frobenius_norm_kronecker]
    _ ≤ ‖E₁₁‖ * ‖P₂ * E₁₂ - E₂₂ * P₂‖ + ‖P₁ * E₁₁ - E₂₁ * P₁‖ * ‖E₂₂‖ := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right
            (norm_mul_left_le_of_isOrthoProlongation hP₁ E₁₁) (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_left
            (norm_mul_right_le_of_isOrthoProlongation hP₂ E₂₂) (norm_nonneg _)
    _ = ‖E₁₁‖ * ‖P₂ * E₁₂ - E₂₂ * P₂‖ + ‖E₂₂‖ * ‖P₁ * E₁₁ - E₂₁ * P₁‖ := by ring

/-- Second cross-term upper bound for `√(expDiffObj)` on `G₁⁽¹⁾ □ G₁⁽²⁾` and `G₂⁽¹⁾ □ G₂⁽²⁾`
(`GDWEC.tex:758-762`):
`√(expDiffObj (G₁₁ □ G₁₂) (G₂₁ □ G₂₂) t α (P₁ ⊗ₖ P₂)) ≤
  ‖exp((α t) L(G₂₁))‖ * √(expDiffObj G₁₂ G₂₂ t α P₂) +
  ‖exp((t/α) L(G₁₂))‖ * √(expDiffObj G₁₁ G₂₁ t α P₁)`. -/
theorem expDiffObj_boxProd_le_right {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W₁] [Fintype W₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W₁] [DecidableEq W₂]
    (G₁₁ : SimpleGraph V₁) (G₁₂ : SimpleGraph W₁)
    (G₂₁ : SimpleGraph V₂) (G₂₂ : SimpleGraph W₂)
    [DecidableRel G₁₁.Adj] [DecidableRel G₁₂.Adj]
    [DecidableRel G₂₁.Adj] [DecidableRel G₂₂.Adj]
    (t α : ℝ) {P₁ : Matrix V₂ V₁ ℝ} {P₂ : Matrix W₂ W₁ ℝ}
    (hP₁ : IsOrthoProlongation P₁) (hP₂ : IsOrthoProlongation P₂) :
    Real.sqrt (expDiffObj (G₁₁ □ G₁₂) (G₂₁ □ G₂₂) t α (P₁ ⊗ₖ P₂)) ≤
      ‖lapExpKernel G₂₁ (α * t)‖ * Real.sqrt (expDiffObj G₁₂ G₂₂ t α P₂) +
        ‖lapExpKernel G₁₂ (t / α)‖ * Real.sqrt (expDiffObj G₁₁ G₂₁ t α P₁) := by
  rw [expDiffObj_def, expDiffObj_def, expDiffObj_def,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    lapExpKernel_boxProd, lapExpKernel_boxProd,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  let E₁₁ := lapExpKernel G₁₁ (t / α)
  let E₁₂ := lapExpKernel G₁₂ (t / α)
  let E₂₁ := lapExpKernel G₂₁ (α * t)
  let E₂₂ := lapExpKernel G₂₂ (α * t)
  have hsplit : (P₁ * E₁₁) ⊗ₖ (P₂ * E₁₂) - (E₂₁ * P₁) ⊗ₖ (E₂₂ * P₂) =
      (P₁ * E₁₁ - E₂₁ * P₁) ⊗ₖ (P₂ * E₁₂) + (E₂₁ * P₁) ⊗ₖ (P₂ * E₁₂ - E₂₂ * P₂) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
    ring
  calc ‖(P₁ * E₁₁) ⊗ₖ (P₂ * E₁₂) - (E₂₁ * P₁) ⊗ₖ (E₂₂ * P₂)‖
      = ‖(P₁ * E₁₁ - E₂₁ * P₁) ⊗ₖ (P₂ * E₁₂) + (E₂₁ * P₁) ⊗ₖ (P₂ * E₁₂ - E₂₂ * P₂)‖ :=
        congrArg norm hsplit
    _ ≤ ‖(P₁ * E₁₁ - E₂₁ * P₁) ⊗ₖ (P₂ * E₁₂)‖ + ‖(E₂₁ * P₁) ⊗ₖ (P₂ * E₁₂ - E₂₂ * P₂)‖ :=
        norm_add_le _ _
    _ = ‖P₁ * E₁₁ - E₂₁ * P₁‖ * ‖P₂ * E₁₂‖ + ‖E₂₁ * P₁‖ * ‖P₂ * E₁₂ - E₂₂ * P₂‖ := by
        rw [frobenius_norm_kronecker, frobenius_norm_kronecker]
    _ ≤ ‖P₁ * E₁₁ - E₂₁ * P₁‖ * ‖E₁₂‖ + ‖E₂₁‖ * ‖P₂ * E₁₂ - E₂₂ * P₂‖ := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left
            (norm_mul_left_le_of_isOrthoProlongation hP₂ E₁₂) (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_right
            (norm_mul_right_le_of_isOrthoProlongation hP₁ E₂₁) (norm_nonneg _)
    _ = ‖E₂₁‖ * ‖P₂ * E₁₂ - E₂₂ * P₂‖ + ‖E₁₂‖ * ‖P₁ * E₁₁ - E₂₁ * P₁‖ := by ring

private lemma sqrt_expDiffDistAtTimeAlpha_le_of_mem {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {C : Matrix V₂ V₁ ℝ → Prop}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t α : ℝ) {P : Matrix V₂ V₁ ℝ} (hP : C P) :
    Real.sqrt (expDiffDistAtTimeAlpha C G₁ G₂ t α) ≤ Real.sqrt (expDiffObj G₁ G₂ t α P) := by
  rw [expDiffDistAtTimeAlpha_def]
  refine Real.sqrt_le_sqrt (csInf_le ?_ ⟨P, hP, rfl⟩)
  refine ⟨0, ?_⟩
  rintro r ⟨Q, _, rfl⟩
  exact expDiffObj_nonneg G₁ G₂ t α Q

/-- Sharp convex-combination upper bound (`GDWEC.tex:753-763`) combining the two cross-term
inequalities with weights `λ` and `1 - λ` for `λ ∈ [0, 1]`. -/
theorem expDiffDistAtTimeAlpha_boxProd_le {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W₁] [Fintype W₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W₁] [DecidableEq W₂]
    {C : Matrix (V₂ × W₂) (V₁ × W₁) ℝ → Prop}
    (G₁₁ : SimpleGraph V₁) (G₁₂ : SimpleGraph W₁)
    (G₂₁ : SimpleGraph V₂) (G₂₂ : SimpleGraph W₂)
    [DecidableRel G₁₁.Adj] [DecidableRel G₁₂.Adj]
    [DecidableRel G₂₁.Adj] [DecidableRel G₂₂.Adj]
    (t α : ℝ) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {P₁ : Matrix V₂ V₁ ℝ} {P₂ : Matrix W₂ W₁ ℝ}
    (hP₁ : IsOrthoProlongation P₁) (hP₂ : IsOrthoProlongation P₂)
    (hC : C (P₁ ⊗ₖ P₂)) :
    Real.sqrt (expDiffDistAtTimeAlpha C (G₁₁ □ G₁₂) (G₂₁ □ G₂₂) t α) ≤
      (lam * ‖lapExpKernel G₂₂ (α * t)‖ + (1 - lam) * ‖lapExpKernel G₁₂ (t / α)‖) *
          Real.sqrt (expDiffObj G₁₁ G₂₁ t α P₁) +
        (lam * ‖lapExpKernel G₁₁ (t / α)‖ + (1 - lam) * ‖lapExpKernel G₂₁ (α * t)‖) *
          Real.sqrt (expDiffObj G₁₂ G₂₂ t α P₂) := by
  have h1 := expDiffObj_boxProd_le_left G₁₁ G₁₂ G₂₁ G₂₂ t α hP₁ hP₂
  have h2 := expDiffObj_boxProd_le_right G₁₁ G₁₂ G₂₁ G₂₂ t α hP₁ hP₂
  have h0 : Real.sqrt (expDiffDistAtTimeAlpha C (G₁₁ □ G₁₂) (G₂₁ □ G₂₂) t α) ≤
      Real.sqrt (expDiffObj (G₁₁ □ G₁₂) (G₂₁ □ G₂₂) t α (P₁ ⊗ₖ P₂)) :=
    sqrt_expDiffDistAtTimeAlpha_le_of_mem (G₁₁ □ G₁₂) (G₂₁ □ G₂₂) t α hC
  rcases hlam with ⟨hlam0, hlam1⟩
  have h1mlam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  nlinarith

/-- Infimum-level sharp convex-combination upper bound (`GDWEC.tex:687-764`) over factor
constraints `C₁, C₂` closed under Kronecker product into `C`. -/
theorem expDiffDistAtTimeAlpha_boxProd_sInf_le {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W₁] [Fintype W₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W₁] [DecidableEq W₂]
    {C₁ : Matrix V₂ V₁ ℝ → Prop} {C₂ : Matrix W₂ W₁ ℝ → Prop}
    {C : Matrix (V₂ × W₂) (V₁ × W₁) ℝ → Prop}
    (G₁₁ : SimpleGraph V₁) (G₁₂ : SimpleGraph W₁)
    (G₂₁ : SimpleGraph V₂) (G₂₂ : SimpleGraph W₂)
    [DecidableRel G₁₁.Adj] [DecidableRel G₁₂.Adj]
    [DecidableRel G₂₁.Adj] [DecidableRel G₂₂.Adj]
    (t α : ℝ) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hC₁_nonempty : ∃ P₁, C₁ P₁) (hC₂_nonempty : ∃ P₂, C₂ P₂)
    (hC₁_ortho : ∀ {P₁}, C₁ P₁ → IsOrthoProlongation P₁)
    (hC₂_ortho : ∀ {P₂}, C₂ P₂ → IsOrthoProlongation P₂)
    (hC_kron : ∀ {P₁ P₂}, C₁ P₁ → C₂ P₂ → C (P₁ ⊗ₖ P₂)) :
    Real.sqrt (expDiffDistAtTimeAlpha C (G₁₁ □ G₁₂) (G₂₁ □ G₂₂) t α) ≤
      (lam * ‖lapExpKernel G₂₂ (α * t)‖ + (1 - lam) * ‖lapExpKernel G₁₂ (t / α)‖) *
          Real.sqrt (expDiffDistAtTimeAlpha C₁ G₁₁ G₂₁ t α) +
        (lam * ‖lapExpKernel G₁₁ (t / α)‖ + (1 - lam) * ‖lapExpKernel G₂₁ (α * t)‖) *
          Real.sqrt (expDiffDistAtTimeAlpha C₂ G₁₂ G₂₂ t α) := by
  let A := lam * ‖lapExpKernel G₂₂ (α * t)‖ + (1 - lam) * ‖lapExpKernel G₁₂ (t / α)‖
  let B := lam * ‖lapExpKernel G₁₁ (t / α)‖ + (1 - lam) * ‖lapExpKernel G₂₁ (α * t)‖
  let L := Real.sqrt (expDiffDistAtTimeAlpha C (G₁₁ □ G₁₂) (G₂₁ □ G₂₂) t α)
  rcases hlam with ⟨hlam0, hlam1⟩
  have h1mlam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]; positivity
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]; positivity
  by_contra hlt
  push Not at hlt
  let d₁ := Real.sqrt (expDiffDistAtTimeAlpha C₁ G₁₁ G₂₁ t α)
  let d₂ := Real.sqrt (expDiffDistAtTimeAlpha C₂ G₁₂ G₂₂ t α)
  let ε := L - (A * d₁ + B * d₂)
  have hε : 0 < ε := sub_pos.mpr hlt
  have hex₁ : ∃ P₁, C₁ P₁ ∧ Real.sqrt (expDiffObj G₁₁ G₂₁ t α P₁) < d₁ + ε / (2 * (A + 1)) := by
    have hδ : 0 < ε / (2 * (A + 1)) := by positivity
    have hsq_lt : expDiffDistAtTimeAlpha C₁ G₁₁ G₂₁ t α < (d₁ + ε / (2 * (A + 1))) ^ 2 := by
      have hd₁_sq : d₁ ^ 2 = expDiffDistAtTimeAlpha C₁ G₁₁ G₂₁ t α := by
        dsimp [d₁]
        rw [Real.sq_sqrt]
        rw [expDiffDistAtTimeAlpha_def]
        exact Real.sInf_nonneg fun r ⟨Q, _, hr⟩ ↦ hr ▸ expDiffObj_nonneg G₁₁ G₂₁ t α Q
      have hd₁_nn : 0 ≤ d₁ := Real.sqrt_nonneg _
      nlinarith
    rw [expDiffDistAtTimeAlpha_def] at hsq_lt
    rcases hC₁_nonempty with ⟨P₁₀, hP₁₀⟩
    have hne₁ : {r : ℝ | ∃ P : Matrix V₂ V₁ ℝ, C₁ P ∧ r = expDiffObj G₁₁ G₂₁ t α P}.Nonempty :=
      ⟨expDiffObj G₁₁ G₂₁ t α P₁₀, P₁₀, hP₁₀, rfl⟩
    obtain ⟨r, ⟨P₁, hP₁, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hne₁ hsq_lt
    refine ⟨P₁, hP₁, ?_⟩
    have hpos : 0 ≤ d₁ + ε / (2 * (A + 1)) := add_nonneg (Real.sqrt_nonneg _) hδ.le
    calc Real.sqrt (expDiffObj G₁₁ G₂₁ t α P₁)
        < Real.sqrt ((d₁ + ε / (2 * (A + 1))) ^ 2) :=
          Real.sqrt_lt_sqrt (expDiffObj_nonneg _ _ _ _ _) hr_lt
      _ = d₁ + ε / (2 * (A + 1)) := Real.sqrt_sq hpos
  have hex₂ : ∃ P₂, C₂ P₂ ∧ Real.sqrt (expDiffObj G₁₂ G₂₂ t α P₂) < d₂ + ε / (2 * (B + 1)) := by
    have hδ : 0 < ε / (2 * (B + 1)) := by positivity
    have hsq_lt : expDiffDistAtTimeAlpha C₂ G₁₂ G₂₂ t α < (d₂ + ε / (2 * (B + 1))) ^ 2 := by
      have hd₂_sq : d₂ ^ 2 = expDiffDistAtTimeAlpha C₂ G₁₂ G₂₂ t α := by
        dsimp [d₂]
        rw [Real.sq_sqrt]
        rw [expDiffDistAtTimeAlpha_def]
        exact Real.sInf_nonneg fun r ⟨Q, _, hr⟩ ↦ hr ▸ expDiffObj_nonneg G₁₂ G₂₂ t α Q
      have hd₂_nn : 0 ≤ d₂ := Real.sqrt_nonneg _
      nlinarith
    rw [expDiffDistAtTimeAlpha_def] at hsq_lt
    rcases hC₂_nonempty with ⟨P₂₀, hP₂₀⟩
    have hne₂ : {r : ℝ | ∃ P : Matrix W₂ W₁ ℝ, C₂ P ∧ r = expDiffObj G₁₂ G₂₂ t α P}.Nonempty :=
      ⟨expDiffObj G₁₂ G₂₂ t α P₂₀, P₂₀, hP₂₀, rfl⟩
    obtain ⟨r, ⟨P₂, hP₂, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hne₂ hsq_lt
    refine ⟨P₂, hP₂, ?_⟩
    have hpos : 0 ≤ d₂ + ε / (2 * (B + 1)) := add_nonneg (Real.sqrt_nonneg _) hδ.le
    calc Real.sqrt (expDiffObj G₁₂ G₂₂ t α P₂)
        < Real.sqrt ((d₂ + ε / (2 * (B + 1))) ^ 2) :=
          Real.sqrt_lt_sqrt (expDiffObj_nonneg _ _ _ _ _) hr_lt
      _ = d₂ + ε / (2 * (B + 1)) := Real.sqrt_sq hpos
  obtain ⟨P₁, hP₁, hP₁_lt⟩ := hex₁
  obtain ⟨P₂, hP₂, hP₂_lt⟩ := hex₂
  have hmain := expDiffDistAtTimeAlpha_boxProd_le G₁₁ G₁₂ G₂₁ G₂₂ t α ⟨hlam0, hlam1⟩
    (hC₁_ortho hP₁) (hC₂_ortho hP₂) (hC_kron hP₁ hP₂)
  change L ≤ A * Real.sqrt (expDiffObj G₁₁ G₂₁ t α P₁) +
    B * Real.sqrt (expDiffObj G₁₂ G₂₂ t α P₂) at hmain
  have hA_err : A * (ε / (2 * (A + 1))) < ε / 2 := by
    have hA1 : 0 < 2 * (A + 1) := by linarith
    rw [← mul_div_assoc, div_lt_div_iff₀ hA1 two_pos]
    nlinarith
  have hB_err : B * (ε / (2 * (B + 1))) < ε / 2 := by
    have hB1 : 0 < 2 * (B + 1) := by linarith
    rw [← mul_div_assoc, div_lt_div_iff₀ hB1 two_pos]
    nlinarith
  have hA_step : A * Real.sqrt (expDiffObj G₁₁ G₂₁ t α P₁) ≤ A * d₁ + A * (ε / (2 * (A + 1))) := by
    have := mul_le_mul_of_nonneg_left hP₁_lt.le hA_nonneg
    linarith
  have hB_step : B * Real.sqrt (expDiffObj G₁₂ G₂₂ t α P₂) ≤ B * d₂ + B * (ε / (2 * (B + 1))) := by
    have := mul_le_mul_of_nonneg_left hP₂_lt.le hB_nonneg
    linarith
  have htot : L < A * d₁ + B * d₂ + ε := by linarith
  dsimp [ε] at htot
  linarith

/-- **Theorem 3** (`thm:sq_grid_lim_lem`, `GDWEC.tex:690-698`): relaxed convex-combination upper
bound in the exact summed-kernel-norm form stated in `GDWEC.tex:692-697`, valid at `λ = 1`
(first factor) and `λ = 0` (second factor) and for all `λ ∈ [0, 1]` when both factors are weighted
by `(‖E₁⁽²⁾‖ + ‖E₂⁽²⁾‖)` and `(‖E₁⁽¹⁾‖ + ‖E₂⁽¹⁾‖)` symmetrically (`1` rather than `λ` and
`1 - λ` simultaneously; specifically, the convex combination of the two cross-term bounds gives
weights `lam * ‖E₂₂‖ + (1 - lam) * ‖E₁₂‖ ≤ ‖E₁₂‖ + ‖E₂₂‖` and
`lam * ‖E₁₁‖ + (1 - lam) * ‖E₂₁‖ ≤ ‖E₁₁‖ + ‖E₂₁‖`). -/
theorem expDiffDistAtTimeAlpha_boxProd_le_sum_norms {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W₁] [Fintype W₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W₁] [DecidableEq W₂]
    {C : Matrix (V₂ × W₂) (V₁ × W₁) ℝ → Prop}
    (G₁₁ : SimpleGraph V₁) (G₁₂ : SimpleGraph W₁)
    (G₂₁ : SimpleGraph V₂) (G₂₂ : SimpleGraph W₂)
    [DecidableRel G₁₁.Adj] [DecidableRel G₁₂.Adj]
    [DecidableRel G₂₁.Adj] [DecidableRel G₂₂.Adj]
    (t α : ℝ) {P₁ : Matrix V₂ V₁ ℝ} {P₂ : Matrix W₂ W₁ ℝ}
    (hP₁ : IsOrthoProlongation P₁) (hP₂ : IsOrthoProlongation P₂)
    (hC : C (P₁ ⊗ₖ P₂)) :
    Real.sqrt (expDiffDistAtTimeAlpha C (G₁₁ □ G₁₂) (G₂₁ □ G₂₂) t α) ≤
      (‖lapExpKernel G₁₂ (t / α)‖ + ‖lapExpKernel G₂₂ (α * t)‖) *
          Real.sqrt (expDiffObj G₁₁ G₂₁ t α P₁) +
        (‖lapExpKernel G₁₁ (t / α)‖ + ‖lapExpKernel G₂₁ (α * t)‖) *
          Real.sqrt (expDiffObj G₁₂ G₂₂ t α P₂) := by
  have h := expDiffDistAtTimeAlpha_boxProd_le G₁₁ G₁₂ G₂₁ G₂₂ t α
    (lam := (1 : ℝ) / 2) ⟨by norm_num, by norm_num⟩ hP₁ hP₂ hC
  have hd₁ : 0 ≤ Real.sqrt (expDiffObj G₁₁ G₂₁ t α P₁) := Real.sqrt_nonneg _
  have hd₂ : 0 ≤ Real.sqrt (expDiffObj G₁₂ G₂₂ t α P₂) := Real.sqrt_nonneg _
  have hn₁₂ : 0 ≤ ‖lapExpKernel G₁₂ (t / α)‖ := norm_nonneg _
  have hn₂₂ : 0 ≤ ‖lapExpKernel G₂₂ (α * t)‖ := norm_nonneg _
  have hn₁₁ : 0 ≤ ‖lapExpKernel G₁₁ (t / α)‖ := norm_nonneg _
  have hn₂₁ : 0 ≤ ‖lapExpKernel G₂₁ (α * t)‖ := norm_nonneg _
  nlinarith

/-- Minimum of the two cross-term bounds (`GDWEC.tex:753-762`, sharpest `λ ∈ {0, 1}` endpoint form
of `GDWEC.tex:766-774`). -/
theorem expDiffDistAtTimeAlpha_boxProd_le_min {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W₁] [Fintype W₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W₁] [DecidableEq W₂]
    {C : Matrix (V₂ × W₂) (V₁ × W₁) ℝ → Prop}
    (G₁₁ : SimpleGraph V₁) (G₁₂ : SimpleGraph W₁)
    (G₂₁ : SimpleGraph V₂) (G₂₂ : SimpleGraph W₂)
    [DecidableRel G₁₁.Adj] [DecidableRel G₁₂.Adj]
    [DecidableRel G₂₁.Adj] [DecidableRel G₂₂.Adj]
    (t α : ℝ) {P₁ : Matrix V₂ V₁ ℝ} {P₂ : Matrix W₂ W₁ ℝ}
    (hP₁ : IsOrthoProlongation P₁) (hP₂ : IsOrthoProlongation P₂)
    (hC : C (P₁ ⊗ₖ P₂)) :
    Real.sqrt (expDiffDistAtTimeAlpha C (G₁₁ □ G₁₂) (G₂₁ □ G₂₂) t α) ≤
      min
        (‖lapExpKernel G₂₂ (α * t)‖ * Real.sqrt (expDiffObj G₁₁ G₂₁ t α P₁) +
          ‖lapExpKernel G₁₁ (t / α)‖ * Real.sqrt (expDiffObj G₁₂ G₂₂ t α P₂))
        (‖lapExpKernel G₁₂ (t / α)‖ * Real.sqrt (expDiffObj G₁₁ G₂₁ t α P₁) +
          ‖lapExpKernel G₂₁ (α * t)‖ * Real.sqrt (expDiffObj G₁₂ G₂₂ t α P₂)) := by
  refine le_min ?_ ?_
  · have h := expDiffDistAtTimeAlpha_boxProd_le G₁₁ G₁₂ G₂₁ G₂₂ t α
      (lam := 1) ⟨zero_le_one, le_rfl⟩ hP₁ hP₂ hC
    simpa only [one_mul, sub_self, zero_mul, add_zero] using h
  · have h := expDiffDistAtTimeAlpha_boxProd_le G₁₁ G₁₂ G₂₁ G₂₂ t α
      (lam := 0) ⟨le_rfl, zero_le_one⟩ hP₁ hP₂ hC
    simpa only [zero_mul, sub_zero, one_mul, zero_add] using h

/-- Infimum-level minimum of the two cross-term bounds (`GDWEC.tex:766-774`) over factor
constraints `C₁, C₂` closed under Kronecker product into `C`. -/
theorem expDiffDistAtTimeAlpha_boxProd_sInf_le_min {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W₁] [Fintype W₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W₁] [DecidableEq W₂]
    {C₁ : Matrix V₂ V₁ ℝ → Prop} {C₂ : Matrix W₂ W₁ ℝ → Prop}
    {C : Matrix (V₂ × W₂) (V₁ × W₁) ℝ → Prop}
    (G₁₁ : SimpleGraph V₁) (G₁₂ : SimpleGraph W₁)
    (G₂₁ : SimpleGraph V₂) (G₂₂ : SimpleGraph W₂)
    [DecidableRel G₁₁.Adj] [DecidableRel G₁₂.Adj]
    [DecidableRel G₂₁.Adj] [DecidableRel G₂₂.Adj]
    (t α : ℝ)
    (hC₁_nonempty : ∃ P₁, C₁ P₁) (hC₂_nonempty : ∃ P₂, C₂ P₂)
    (hC₁_ortho : ∀ {P₁}, C₁ P₁ → IsOrthoProlongation P₁)
    (hC₂_ortho : ∀ {P₂}, C₂ P₂ → IsOrthoProlongation P₂)
    (hC_kron : ∀ {P₁ P₂}, C₁ P₁ → C₂ P₂ → C (P₁ ⊗ₖ P₂)) :
    Real.sqrt (expDiffDistAtTimeAlpha C (G₁₁ □ G₁₂) (G₂₁ □ G₂₂) t α) ≤
      min
        (‖lapExpKernel G₂₂ (α * t)‖ * Real.sqrt (expDiffDistAtTimeAlpha C₁ G₁₁ G₂₁ t α) +
          ‖lapExpKernel G₁₁ (t / α)‖ * Real.sqrt (expDiffDistAtTimeAlpha C₂ G₁₂ G₂₂ t α))
        (‖lapExpKernel G₁₂ (t / α)‖ * Real.sqrt (expDiffDistAtTimeAlpha C₁ G₁₁ G₂₁ t α) +
          ‖lapExpKernel G₂₁ (α * t)‖ * Real.sqrt (expDiffDistAtTimeAlpha C₂ G₁₂ G₂₂ t α)) := by
  refine le_min ?_ ?_
  · have h := expDiffDistAtTimeAlpha_boxProd_sInf_le G₁₁ G₁₂ G₂₁ G₂₂ t α
      (lam := 1) ⟨zero_le_one, le_rfl⟩
      hC₁_nonempty hC₂_nonempty hC₁_ortho hC₂_ortho hC_kron
    simpa only [one_mul, sub_self, zero_mul, add_zero] using h
  · have h := expDiffDistAtTimeAlpha_boxProd_sInf_le G₁₁ G₁₂ G₂₁ G₂₂ t α
      (lam := 0) ⟨le_rfl, zero_le_one⟩
      hC₁_nonempty hC₂_nonempty hC₁_ortho hC₂_ortho hC_kron
    simpa only [zero_mul, sub_zero, one_mul, zero_add] using h

/-- Identical-factor objective upper bound (`GDWEC.tex:776-783`): for `G₁ □ G₁` vs `G₂ □ G₂` and
`P ⊗ₖ P` with `IsOrthoProlongation P`, the two cross-term bounds both evaluate to
`(‖exp((t/α) L(G₁))‖ + ‖exp((α t) L(G₂))‖) * √(expDiffObj G₁ G₂ t α P)`. -/
theorem expDiffObj_boxProd_self_le {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t α : ℝ) {P : Matrix V₂ V₁ ℝ} (hP : IsOrthoProlongation P) :
    Real.sqrt (expDiffObj (G₁ □ G₁) (G₂ □ G₂) t α (P ⊗ₖ P)) ≤
      (‖lapExpKernel G₁ (t / α)‖ + ‖lapExpKernel G₂ (α * t)‖) *
        Real.sqrt (expDiffObj G₁ G₂ t α P) := by
  have h := expDiffObj_boxProd_le_left G₁ G₁ G₂ G₂ t α hP hP
  linarith

/-- Identical-factor `sInf` upper bound (`GDWEC.tex:785-788`, `1436-1438`):
`√(D^2(G₁ □ G₁, G₂ □ G₂ | t, α)) ≤
  (‖exp((t/α) L(G₁))‖ + ‖exp((α t) L(G₂))‖) * √(D^2(G₁, G₂ | t, α))`. -/
theorem expDiffDistAtTimeAlpha_boxProd_self_le {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {C₁ : Matrix V₂ V₁ ℝ → Prop}
    {C : Matrix (V₂ × V₂) (V₁ × V₁) ℝ → Prop}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (t α : ℝ) (hC₁_nonempty : ∃ P, C₁ P)
    (hC₁_ortho : ∀ {P}, C₁ P → IsOrthoProlongation P)
    (hC_kron : ∀ {P₁ P₂}, C₁ P₁ → C₁ P₂ → C (P₁ ⊗ₖ P₂)) :
    Real.sqrt (expDiffDistAtTimeAlpha C (G₁ □ G₁) (G₂ □ G₂) t α) ≤
      (‖lapExpKernel G₁ (t / α)‖ + ‖lapExpKernel G₂ (α * t)‖) *
        Real.sqrt (expDiffDistAtTimeAlpha C₁ G₁ G₂ t α) := by
  have h := expDiffDistAtTimeAlpha_boxProd_sInf_le G₁ G₁ G₂ G₂ t α
    (lam := (1 : ℝ) / 2) ⟨by norm_num, by norm_num⟩
    hC₁_nonempty hC₁_nonempty hC₁_ortho hC₁_ortho hC_kron
  linarith

/-- Decidability of adjacency in `squareGridGraph n`. -/
instance instDecidableRelSquareGridGraphAdj (n : ℕ) : DecidableRel (squareGridGraph n).Adj := by
  rw [squareGridGraph_def]
  infer_instance

/-- Specialization of the identical-factor box-product bound to square grids
`\mathrm{Sq}_n = \mathrm{Pa}_n \Box \mathrm{Pa}_n` (`GDWEC.tex:789`, `1436-1439`). -/
theorem expDiffDistAtTimeAlpha_squareGridGraph_le {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (t α : ℝ) :
    Real.sqrt (expDiffDistAtTimeAlpha (fun P ↦ IsOrthoProlongation P)
      (squareGridGraph n₁) (squareGridGraph n₂) t α) ≤
      (‖lapExpKernel (SimpleGraph.pathGraph n₁) (t / α)‖ +
        ‖lapExpKernel (SimpleGraph.pathGraph n₂) (α * t)‖) *
        Real.sqrt (expDiffDistAtTimeAlpha (fun P ↦ IsOrthoProlongation P)
          (SimpleGraph.pathGraph n₁) (SimpleGraph.pathGraph n₂) t α) := by
  have hnonempty : ∃ P : Matrix (Fin n₂) (Fin n₁) ℝ, IsOrthoProlongation P :=
    ⟨standardEmbeddingProlongation hn, isOrthoProlongation_standardEmbedding hn⟩
  have hbound := expDiffDistAtTimeAlpha_boxProd_self_le
    (C₁ := fun P ↦ IsOrthoProlongation P)
    (C := fun P ↦ IsOrthoProlongation P)
    (SimpleGraph.pathGraph n₁) (SimpleGraph.pathGraph n₂) t α
    hnonempty (fun h ↦ h) (fun h₁ h₂ ↦ kronecker_isOrthoProlongation h₁ h₂)
  have heq : expDiffDistAtTimeAlpha (fun P ↦ IsOrthoProlongation P)
      (squareGridGraph n₁) (squareGridGraph n₂) t α =
      expDiffDistAtTimeAlpha (fun P ↦ IsOrthoProlongation P)
        (SimpleGraph.pathGraph n₁ □ SimpleGraph.pathGraph n₁)
        (SimpleGraph.pathGraph n₂ □ SimpleGraph.pathGraph n₂) t α := by
    have h₁ := squareGridGraph_def n₁
    have h₂ := squareGridGraph_def n₂
    congr!
  rwa [heq]

/-- Successive square-grid bound (`GDWEC.tex:1436-1439`): specialization of
`expDiffDistAtTimeAlpha_squareGridGraph_le` to `(n, n + 1)`. -/
theorem expDiffDistAtTimeAlpha_squareGridGraph_succ_le (n : ℕ) (t α : ℝ) :
    Real.sqrt (expDiffDistAtTimeAlpha (fun P ↦ IsOrthoProlongation P)
      (squareGridGraph n) (squareGridGraph (n + 1)) t α) ≤
      (‖lapExpKernel (SimpleGraph.pathGraph n) (t / α)‖ +
        ‖lapExpKernel (SimpleGraph.pathGraph (n + 1)) (α * t)‖) *
        Real.sqrt (expDiffDistAtTimeAlpha (fun P ↦ IsOrthoProlongation P)
          (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph (n + 1)) t α) :=
  expDiffDistAtTimeAlpha_squareGridGraph_le (Nat.le_succ n) t α

end BoxProd

end Papers.arxiv_1909_04203
