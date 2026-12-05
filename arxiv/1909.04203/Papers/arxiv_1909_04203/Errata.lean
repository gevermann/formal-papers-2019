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
public import Papers.arxiv_1909_04203.ProlongationConstraints
public import Papers.arxiv_1909_04203.MetricProperties
public import Papers.arxiv_1909_04203.ScaledAndRegularized
public import Papers.arxiv_1909_04203.BoxProducts
public import Papers.arxiv_1909_04203.ProductAndLimits
public import Papers.arxiv_1909_04203.SpectralAssignment
public import Papers.arxiv_1909_04203.AssignmentAlgorithm
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses (`arXiv:1909.04203v1`)

Compiling source discrepancy counterexamples on genuine `SimpleGraph` and `Matrix` carriers for
compiled claims in C. B. Scott and E. Mjolsness, *Novel diffusion-derived distance measures for
graphs* (`arXiv:1909.04203v1`, `GDWEC.tex`), together with intended-domain non-vacuity witnesses
showing that all main theorem hypotheses hold jointly on nontrivial finite graphs and graph
lineages, built under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_1909_04203.counterexample_eqn_D_limit_2_nonzero_limit`: disproof of the
  `t_c → ∞` limit vanishing claim (Section 2.1, `eqn:D_limit_2`, `GDWEC.tex:394-397`) on `K₁` and
  `K₂`, where `expDiffObj K₁ K₂ t 1 [1; 0] = (1 - exp(-2t))^2 / 2 → 1 / 2 ≠ 0`.
* `Papers.arxiv_1909_04203.counterexample_sparsity_ratio_and_zero_exponent`: disproof of the
  inverted sparsity ratio `(n_{coarse} / n_{fine})^s` (Section 2.3, `GDWEC.tex:441`) and the
  `s = 0` "no sparsity constraint" claim (`GDWEC.tex:454`), contrasted with feasibility of
  `IsSparseProlongation 1` on `Matrix (Fin 4) (Fin 2) ℝ`.
* `Papers.arxiv_1909_04203.counterexample_constant_alpha_linear_sq_triangle`: disproof of the
  literal `\tilde{D}^2` triangle inequality statement (Theorem 1, `thm:constant_alpha_thm`,
  `GDWEC.tex:542`) on connected 4-vertex graphs `K₄`, `K₄ \ {01}`, `K₄ \ {01, 02}`.
* `Papers.arxiv_1909_04203.counterexample_boxProd_weighted_bound`,
  `Papers.arxiv_1909_04203.counterexample_boxProd_min_bound`,
  `Papers.arxiv_1909_04203.counterexample_boxProd_special_case_min`: disproofs of the literal
  weighted box-product inequality (Theorem 3, `thm:sq_grid_lim_lem`, `GDWEC.tex:692-697`), its
  `min` consequence (Section 3.3, `GDWEC.tex:766-774`), and the `min(‖E₁‖, ‖E₂‖)` specialization
  (Section 3.3, `eqn:graph_product_special_case`, `GDWEC.tex:780-788`).
* `Papers.arxiv_1909_04203.counterexample_unique_soln_degenerate`: disproof of Lemma 2
  (`lem:unique_soln`, `GDWEC.tex:1067-1101`) for distinct matchings with repeated target
  eigenvalues (`K₁` and `K₃`), where `f_{M₁}(α) = f_{M₂}(α)` for all `α > 0`.
* `Papers.arxiv_1909_04203.counterexample_mono_incr_arbitrary_optimal`: disproof of unqualified
  monotonicity (Lemma 3, `lem:mono_incr`, `GDWEC.tex:1109-1116`) for an arbitrary optimal
  matching when eigenvalues have multiplicity (`K₃` vs `K₃`, swap permutation).
* `Papers.arxiv_1909_04203.counterexample_path_eigen_formula_n_sub_one`: disproof of the
  `n - 1` denominator in Section 5.3.3 (`GDWEC.tex:1297`) (`Pa₂`: `-4` is not an eigenvalue of
  `L(Pa₂)`).
* `Papers.arxiv_1909_04203.counterexample_regLinear_order_typo`: disproof of the literal
  `P L₂ - α L₂ P` order typo in `\tilde{D}_{reg}` (Section 6, `GDWEC.tex:1530`) on `Pa₃` at
  `α = 1`.
* `Papers.arxiv_1909_04203.pathGraphLineage_isGraphLineage`,
  `Papers.arxiv_1909_04203.cycleGraphLineage_isGraphLineage`,
  `Papers.arxiv_1909_04203.squareGridLineage_isGraphLineage`,
  `Papers.arxiv_1909_04203.multiBarbellLineage_isGraphLineage`,
  `Papers.arxiv_1909_04203.nonvacuity_sparse_prolongation_paths`,
  `Papers.arxiv_1909_04203.nonvacuity_spectral_lap_and_slb`: intended-domain non-vacuity
  witnesses for graph lineages, sparse prolongations, triangle-inequality hypotheses, and
  spectral LAP/SLB bounds.
-/

public section

open Filter Topology
open scoped Matrix Matrix.Norms.Frobenius Kronecker

namespace Papers.arxiv_1909_04203

/-! ### 1. Disproof of `t_c → ∞` Limit Vanishing (`GDWEC.tex:394-397`) -/

section LimitAtInfinityCounterexample

private lemma lapExpKernel_completeGraph_one (t : ℝ) :
    lapExpKernel (SimpleGraph.completeGraph (Fin 1)) t = 1 := by
  have hL : paperLaplacian (SimpleGraph.completeGraph (Fin 1)) = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp [paperLaplacian_apply]
  rw [lapExpKernel_def, hL, smul_zero, NormedSpace.exp_zero]

private lemma lapExpKernel_completeGraph_two (t : ℝ) :
    lapExpKernel (SimpleGraph.completeGraph (Fin 2)) t =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        ((Real.exp (-2 * t) - 1) / 2) • (-paperLaplacian (SimpleGraph.completeGraph (Fin 2))) := by
  let s : ℝ := Real.sqrt 2
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_ne : s ≠ 0 := by positivity
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -(1 / s) else 1 / s
  have hU_mul : U * U.transpose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp; rw [hs_sq]
    · field_simp; rw [hs_sq]; norm_num
  have hU_tr_mul : U.transpose * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp; rw [hs_sq]
    · field_simp; rw [hs_sq]; norm_num
  have hU_unit : IsUnit U := ⟨⟨U, U.transpose, hU_mul, hU_tr_mul⟩, rfl⟩
  have hU_inv : U⁻¹ = U.transpose := Matrix.inv_eq_right_inv hU_mul
  have hdeg0 : (SimpleGraph.completeGraph (Fin 2)).degree 0 = 1 := by decide
  have hdeg1 : (SimpleGraph.completeGraph (Fin 2)).degree 1 = 1 := by decide
  let d : Fin 2 → ℝ := fun k ↦ if k = 0 then 0 else -2
  have hL_diag : paperLaplacian (SimpleGraph.completeGraph (Fin 2)) =
      U * Matrix.diagonal d * U.transpose := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [U, d, paperLaplacian_apply, hdeg0, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp; rw [hs_sq]
    · simp [U, d, paperLaplacian_apply, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp; rw [hs_sq]
    · simp [U, d, paperLaplacian_apply, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp; rw [hs_sq]
    · simp [U, d, paperLaplacian_apply, hdeg1, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp; rw [hs_sq]
  have hsmul : t • paperLaplacian (SimpleGraph.completeGraph (Fin 2)) =
      U * Matrix.diagonal (fun k ↦ t * d k) * U⁻¹ := by
    rw [hU_inv, hL_diag, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  let de : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else Real.exp (-2 * t)
  have hexp : lapExpKernel (SimpleGraph.completeGraph (Fin 2)) t =
      U * Matrix.diagonal de * U.transpose := by
    rw [lapExpKernel_def, hsmul, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, hU_inv]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      have hde : de i = Real.exp (t * d i) := by
        fin_cases i <;> simp [d, de, mul_comm]
      rw [hde, Real.exp_eq_exp_ℝ]
      exact NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin 2 ↦ ℝ) i) (continuous_apply i) _
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hexp]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [U, de, paperLaplacian_apply, hdeg0, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp; rw [hs_sq]; ring
  · simp [U, de, paperLaplacian_apply, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp; rw [hs_sq]; ring
  · simp [U, de, paperLaplacian_apply, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp; rw [hs_sq]; ring
  · simp [U, de, paperLaplacian_apply, hdeg1, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp; rw [hs_sq]; ring

/-- Exact evaluation of
`expDiffObj (SimpleGraph.completeGraph (Fin 1)) (SimpleGraph.completeGraph (Fin 2)) t 1 P`
for `P = standardEmbeddingProlongation (by decide) = [1; 0]ᵀ`: it equals
`(1 - Real.exp (-2 * t)) ^ 2 / 2` for every `t : ℝ`. -/
theorem expDiffObj_completeGraph_one_two_standardEmbedding (t : ℝ) :
    expDiffObj (SimpleGraph.completeGraph (Fin 1)) (SimpleGraph.completeGraph (Fin 2)) t 1
        (standardEmbeddingProlongation (by decide : 1 ≤ 2)) =
      (1 - Real.exp (-2 * t)) ^ 2 / 2 := by
  have hdeg0 : (SimpleGraph.completeGraph (Fin 2)).degree 0 = 1 := by decide
  have hdeg1 : (SimpleGraph.completeGraph (Fin 2)).degree 1 = 1 := by decide
  rw [expDiffObj_def, div_one, one_mul, lapExpKernel_completeGraph_one,
    lapExpKernel_completeGraph_two, Matrix.mul_one]
  let P := standardEmbeddingProlongation (by decide : 1 ≤ 2)
  have hP00 : P 0 0 = 1 := by simp [P, standardEmbeddingProlongation_apply]
  have hP10 : P 1 0 = 0 := by simp [P, standardEmbeddingProlongation_apply]
  have hmat0 : (P - ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
      ((Real.exp (-2 * t) - 1) / 2) • (-paperLaplacian (SimpleGraph.completeGraph (Fin 2)))) * P)
      0 0 = (1 - Real.exp (-2 * t)) / 2 := by
    simp [Matrix.add_mul, Matrix.mul_apply, Fin.sum_univ_two, hP00, hP10,
      paperLaplacian_apply, hdeg0]
    ring
  have hmat1 : (P - ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
      ((Real.exp (-2 * t) - 1) / 2) • (-paperLaplacian (SimpleGraph.completeGraph (Fin 2)))) * P)
      1 0 = -(1 - Real.exp (-2 * t)) / 2 := by
    simp [Matrix.add_mul, Matrix.mul_apply, Fin.sum_univ_two, hP00, hP10,
      paperLaplacian_apply, hdeg1]
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one, hmat0, hmat1]
  ring

/-- **Disproof of `GDWEC.tex:394-397` (`eqn:D_limit_2`)**: for `G₁ = K₁`, `G₂ = K₂`, and
`P = [I₁; 0]`, `lim_{t_c → ∞} D²(G₁, G₂ | t_c, α = 1, P) = 1 / 2 ≠ 0`. -/
theorem counterexample_eqn_D_limit_2_nonzero_limit :
    Tendsto
        (fun t : ℝ ↦
          expDiffObj (SimpleGraph.completeGraph (Fin 1)) (SimpleGraph.completeGraph (Fin 2)) t 1
            (standardEmbeddingProlongation (by decide : 1 ≤ 2)))
        atTop (nhds (1 / 2)) ∧
      ¬ Tendsto
        (fun t : ℝ ↦
          expDiffObj (SimpleGraph.completeGraph (Fin 1)) (SimpleGraph.completeGraph (Fin 2)) t 1
            (standardEmbeddingProlongation (by decide : 1 ≤ 2)))
        atTop (nhds 0) := by
  have hlim :
      Tendsto (fun t : ℝ ↦ (1 - Real.exp (-2 * t)) ^ 2 / 2) atTop (nhds (1 / 2)) := by
    have hlin : Tendsto (fun t : ℝ ↦ -2 * t) atTop atBot := by
      simpa [mul_comm] using tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlin
    have hcont : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-2 * t)) ^ 2 / 2) atTop
        (nhds ((1 - 0) ^ 2 / 2)) :=
      ((tendsto_const_nhds.sub hexp0).pow 2).div_const 2
    simpa using hcont
  have hlim' :
      Tendsto
        (fun t : ℝ ↦
          expDiffObj (SimpleGraph.completeGraph (Fin 1)) (SimpleGraph.completeGraph (Fin 2)) t 1
            (standardEmbeddingProlongation (by decide : 1 ≤ 2)))
        atTop (nhds (1 / 2)) := by
    simpa only [expDiffObj_completeGraph_one_two_standardEmbedding] using hlim
  refine ⟨hlim', fun h0 ↦ ?_⟩
  have heq := tendsto_nhds_unique hlim' h0
  norm_num at heq

end LimitAtInfinityCounterexample

/-! ### 2. Disproof of Literal Squared Triangle Inequality (`GDWEC.tex:542`) -/

section ConstantAlphaSqCounterexample

private lemma connected_of_adj_three {G : SimpleGraph (Fin 4)}
    (hadj : ∀ u : Fin 4, u ≠ 3 → G.Adj u 3) : G.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hto3 : ∀ w : Fin 4, G.Reachable w 3 := fun w ↦ by
    by_cases hw : w = 3
    · subst hw; exact SimpleGraph.Reachable.refl 3
    · exact (hadj w hw).reachable
  exact (hto3 u).trans (hto3 v).symm

/-- **Disproof of literal `thm:constant_alpha_thm` (`GDWEC.tex:542`)**: `GDWEC.tex:542` states
that `\tilde{D}^2` (squared) satisfies the triangle inequality at `α = 1`, whereas the proof
establishes it only for `\tilde{D} = √(\tilde{D}^2)`. Taking the three connected 4-vertex graphs
`G₁ = K₄`, `G₂ = K₄ \ {01}`, `G₃ = K₄ \ {01, 02}`, we have `\tilde{D}^2(G₁, G₂ | 1) ≤ 4` and
`\tilde{D}^2(G₂, G₃ | 1) ≤ 4` (witnessed by `P = I`), whereas `\tilde{D}^2(G₁, G₃ | 1) ≥ 10`. -/
theorem counterexample_constant_alpha_linear_sq_triangle :
    let G₁ : SimpleGraph (Fin 4) := SimpleGraph.completeGraph (Fin 4)
    let G₂ : SimpleGraph (Fin 4) :=
      { Adj := fun i j ↦ i ≠ j ∧ ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦
          ⟨hne.symm, fun h01 ↦ h (h01.elim (fun p ↦ Or.inr p.symm) (fun p ↦ Or.inl p.symm))⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
    let G₃ : SimpleGraph (Fin 4) :=
      { Adj := fun i j ↦ i ≠ j ∧ ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∧
            ¬ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0))
        symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦
          ⟨hne.symm,
            fun h01 ↦ h1 (h01.elim (fun p ↦ Or.inr p.symm) (fun p ↦ Or.inl p.symm)),
            fun h02 ↦ h2 (h02.elim (fun p ↦ Or.inr p.symm) (fun p ↦ Or.inl p.symm))⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
    G₁.Connected ∧ G₂.Connected ∧ G₃.Connected ∧
      linearDiffDistAtAlpha IsOrthoProlongation G₁ G₂ 1 +
        linearDiffDistAtAlpha IsOrthoProlongation G₂ G₃ 1 <
      linearDiffDistAtAlpha IsOrthoProlongation G₁ G₃ 1 := by
  classical
  intro G₁ G₂ G₃
  have hc₁ : G₁.Connected := connected_of_adj_three fun u hu ↦ by simp [G₁, hu]
  have hc₂ : G₂.Connected := connected_of_adj_three fun u hu ↦ by
    refine ⟨hu, ?_⟩
    fin_cases u <;> simp_all
  have hc₃ : G₃.Connected := connected_of_adj_three fun u hu ↦ by
    refine ⟨hu, ?_, ?_⟩ <;> · fin_cases u <;> simp_all
  have hd12 : linearDiffDistAtAlpha IsOrthoProlongation G₁ G₂ 1 ≤ 4 := by
    rw [linearDiffDistAtAlpha_def]
    refine le_trans (csInf_le ⟨0, fun _ ⟨Q, _, hr⟩ ↦ hr ▸ linearDiffObj_nonneg G₁ G₂ 1 Q⟩
      ⟨1, isOrthoProlongation_one (Fin 4), rfl⟩) ?_
    rw [linearDiffObj_def, div_one, one_smul, one_smul, Matrix.one_mul, Matrix.mul_one,
      ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    have hdeg1 : ∀ i : Fin 4, G₁.degree i = 3 := by decide
    have hdeg20 : G₂.degree 0 = 2 := by decide
    have hdeg21 : G₂.degree 1 = 2 := by decide
    have hdeg22 : G₂.degree 2 = 3 := by decide
    have hdeg23 : G₂.degree 3 = 3 := by decide
    simp only [Fin.sum_univ_four, Matrix.sub_apply, paperLaplacian_apply,
      hdeg1, hdeg20, hdeg21, hdeg22, hdeg23, G₁, G₂]
    norm_num
  have hd23 : linearDiffDistAtAlpha IsOrthoProlongation G₂ G₃ 1 ≤ 4 := by
    rw [linearDiffDistAtAlpha_def]
    refine le_trans (csInf_le ⟨0, fun _ ⟨Q, _, hr⟩ ↦ hr ▸ linearDiffObj_nonneg G₂ G₃ 1 Q⟩
      ⟨1, isOrthoProlongation_one (Fin 4), rfl⟩) ?_
    rw [linearDiffObj_def, div_one, one_smul, one_smul, Matrix.one_mul, Matrix.mul_one,
      ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    have hdeg20 : G₂.degree 0 = 2 := by decide
    have hdeg21 : G₂.degree 1 = 2 := by decide
    have hdeg22 : G₂.degree 2 = 3 := by decide
    have hdeg23 : G₂.degree 3 = 3 := by decide
    have hdeg30 : G₃.degree 0 = 1 := by decide
    have hdeg31 : G₃.degree 1 = 2 := by decide
    have hdeg32 : G₃.degree 2 = 2 := by decide
    have hdeg33 : G₃.degree 3 = 3 := by decide
    simp only [Fin.sum_univ_four, Matrix.sub_apply, paperLaplacian_apply,
      hdeg20, hdeg21, hdeg22, hdeg23, hdeg30, hdeg31, hdeg32, hdeg33, G₂, G₃]
    norm_num
  have hd13 : 10 ≤ linearDiffDistAtAlpha IsOrthoProlongation G₁ G₃ 1 := by
    rw [linearDiffDistAtAlpha_def]
    have hne : {r : ℝ | ∃ P : Matrix (Fin 4) (Fin 4) ℝ,
        IsOrthoProlongation P ∧ r = linearDiffObj G₁ G₃ 1 P}.Nonempty :=
      ⟨linearDiffObj G₁ G₃ 1 1, 1, isOrthoProlongation_one (Fin 4), rfl⟩
    refine le_csInf hne ?_
    rintro r ⟨P, hP, rfl⟩
    let L₁ := paperLaplacian G₁
    let L₃ := paperLaplacian G₃
    have hPt : IsOrthoProlongation P.transpose :=
      (isOrthoProlongation_transpose_iff_of_card_eq rfl P).mp hP
    have hP_mul_tr : P * P.transpose = 1 := isOrthoProlongation_iff.mp hPt
    have hnormL1 : ‖L₁‖ ^ 2 = 48 := by
      have hdeg1 : ∀ i : Fin 4, G₁.degree i = 3 := by decide
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [Fin.sum_univ_four, L₁, paperLaplacian_apply, hdeg1, G₁]
      norm_num
    have hnormL3 : ‖L₃‖ ^ 2 = 26 := by
      have hdeg30 : G₃.degree 0 = 1 := by decide
      have hdeg31 : G₃.degree 1 = 2 := by decide
      have hdeg32 : G₃.degree 2 = 2 := by decide
      have hdeg33 : G₃.degree 3 = 3 := by decide
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [Fin.sum_univ_four, L₃, paperLaplacian_apply,
        hdeg30, hdeg31, hdeg32, hdeg33, G₃]
      norm_num
    have htrL3 : L₃.trace = -8 := by
      have hdeg30 : G₃.degree 0 = 1 := by decide
      have hdeg31 : G₃.degree 1 = 2 := by decide
      have hdeg32 : G₃.degree 2 = 2 := by decide
      have hdeg33 : G₃.degree 3 = 3 := by decide
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, L₃, paperLaplacian_apply,
        hdeg30, hdeg31, hdeg32, hdeg33]
      norm_num
    let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun _ _ ↦ 1
    have hL1_eq : L₁ = J - (4 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      have hdeg1 : ∀ i : Fin 4, G₁.degree i = 3 := by decide
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [L₁, J, paperLaplacian_apply, hdeg1, G₁] <;> norm_num
    have hquadJ : (P.transpose * L₃ * P * J).trace ≤ 0 := by
      have hpsd :=
        (posSemidef_neg_paperLaplacian G₃).dotProduct_mulVec_nonneg (P *ᵥ (1 : Fin 4 → ℝ))
      rw [star_trivial] at hpsd
      change 0 ≤ (P *ᵥ (1 : Fin 4 → ℝ)) ⬝ᵥ ((-L₃) *ᵥ (P *ᵥ (1 : Fin 4 → ℝ))) at hpsd
      have htr_eq : (P.transpose * L₃ * P * J).trace =
          (P *ᵥ (1 : Fin 4 → ℝ)) ⬝ᵥ (L₃ *ᵥ (P *ᵥ (1 : Fin 4 → ℝ))) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, J, Matrix.of_apply, mul_one,
          Matrix.transpose_apply, dotProduct, Matrix.mulVec, Pi.one_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        calc (∑ j : Fin 4, ∑ l : Fin 4, ∑ k : Fin 4, ∑ i : Fin 4, P i j * L₃ i k * P k l)
            = ∑ j : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ k : Fin 4,
                P i j * (L₃ i k * P k l) := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
          _ = ∑ j : Fin 4, ∑ i : Fin 4, ∑ l : Fin 4, ∑ k : Fin 4, P i j * (L₃ i k * P k l) :=
              Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
          _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, ∑ k : Fin 4, P i j * (L₃ i k * P k l) :=
              Finset.sum_comm
          _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, P i j * (L₃ i k * P k l) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      have hneg : (P *ᵥ (1 : Fin 4 → ℝ)) ⬝ᵥ ((-L₃) *ᵥ (P *ᵥ (1 : Fin 4 → ℝ))) =
          -((P *ᵥ (1 : Fin 4 → ℝ)) ⬝ᵥ (L₃ *ᵥ (P *ᵥ (1 : Fin 4 → ℝ)))) := by
        rw [Matrix.neg_mulVec, dotProduct_neg]
      linarith
    have htr_L3P : (P.transpose * L₃ * P).trace = -8 := by
      calc (P.transpose * L₃ * P).trace
          = (P * (P.transpose * L₃)).trace := by
              rw [Matrix.trace_mul_comm]
        _ = ((P * P.transpose) * L₃).trace := by simp only [Matrix.mul_assoc]
        _ = L₃.trace := by rw [hP_mul_tr, Matrix.one_mul]
        _ = -8 := htrL3
    have hcross : (P.transpose * L₃ * P * L₁).trace ≤ 32 := by
      rw [hL1_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
        Matrix.trace_smul, htr_L3P]
      simp only [smul_eq_mul]
      linarith
    have hnormPL1 : ‖P * L₁‖ ^ 2 = 48 := by
      rw [frobenius_norm_sq_mul_left_of_isOrthoProlongation hP L₁, hnormL1]
    have hnormL3P : ‖L₃ * P‖ ^ 2 = 26 := by
      have hsq : ‖(L₃ * P).transpose‖ ^ 2 = ‖L₃ * P‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
        simp only [Matrix.transpose_apply]
        exact Finset.sum_comm
      rw [← hsq, Matrix.transpose_mul, frobenius_norm_sq_mul_left_of_isOrthoProlongation hPt]
      have hsq3 : ‖L₃.transpose‖ ^ 2 = ‖L₃‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
        simp only [Matrix.transpose_apply]
        exact Finset.sum_comm
      rw [hsq3, hnormL3]
    have hinner : @inner ℝ _ _ (P * L₁) (L₃ * P) = (P.transpose * L₃ * P * L₁).trace := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul]
      have htr_id : ∀ A B : Matrix (Fin 4) (Fin 4) ℝ,
          ∑ i : Fin 4, ∑ j : Fin 4, A i j * B i j = (A.transpose * B).trace := fun A B ↦ by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_comm]
      rw [htr_id]
      calc ((P * L₁).transpose * (L₃ * P)).trace
          = (L₁.transpose * (P.transpose * L₃ * P)).trace := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (L₁ * (P.transpose * L₃ * P)).trace := by rw [(isSymm_paperLaplacian G₁).eq]
        _ = (P.transpose * L₃ * P * L₁).trace := Matrix.trace_mul_comm _ _
    rw [linearDiffObj_def, div_one, one_smul, one_smul, norm_sub_sq_real, hnormPL1, hnormL3P,
      hinner]
    linarith
  exact ⟨hc₁, hc₂, hc₃, by linarith⟩

end ConstantAlphaSqCounterexample

/-! ### 3. Disproofs of Literal Box-Product Inequalities (`GDWEC.tex:692-697`, `766-788`) -/

section BoxProductCounterexample

private lemma lapExpKernel_bot_two :
    lapExpKernel (⊥ : SimpleGraph (Fin 2)) 1 = 1 := by
  have hL : paperLaplacian (⊥ : SimpleGraph (Fin 2)) = 0 := by
    ext i j
    have hdeg : (⊥ : SimpleGraph (Fin 2)).degree i = 0 := by simp
    by_cases hij : i = j <;> simp [paperLaplacian_apply, hij]
  rw [lapExpKernel_def, one_smul, hL, NormedSpace.exp_zero]

private lemma sqrt_expDiffDistAtTimeAlpha_K1_K1 :
    Real.sqrt (expDiffDistAtTimeAlpha IsOrthoProlongation
      (SimpleGraph.completeGraph (Fin 1)) (SimpleGraph.completeGraph (Fin 1)) 1 1) = 0 := by
  rw [Real.sqrt_eq_zero', expDiffDistAtTimeAlpha_def]
  refine csInf_le ⟨0, fun _ ⟨Q, _, hr⟩ ↦ hr ▸ expDiffObj_nonneg _ _ 1 1 Q⟩ ?_
  refine ⟨1, isOrthoProlongation_one (Fin 1), ?_⟩
  rw [expDiffObj_def, div_one, Matrix.one_mul, one_mul, lapExpKernel_completeGraph_one,
    Matrix.mul_one, sub_self, norm_zero, sq, mul_zero]

private lemma pos_sqrt_expDiffDistAtTimeAlpha_K1K2_K1bot2 :
    0 < Real.sqrt (expDiffDistAtTimeAlpha IsOrthoProlongation
      (SimpleGraph.completeGraph (Fin 1) □ SimpleGraph.completeGraph (Fin 2))
      (SimpleGraph.completeGraph (Fin 1) □ (⊥ : SimpleGraph (Fin 2))) 1 1) := by
  classical
  rw [Real.sqrt_pos, expDiffDistAtTimeAlpha_def]
  have hne : {r : ℝ | ∃ P : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ,
      IsOrthoProlongation P ∧ r = expDiffObj
        (SimpleGraph.completeGraph (Fin 1) □ SimpleGraph.completeGraph (Fin 2))
        (SimpleGraph.completeGraph (Fin 1) □ (⊥ : SimpleGraph (Fin 2))) 1 1 P}.Nonempty :=
    ⟨expDiffObj _ _ 1 1 1, 1, isOrthoProlongation_one _, rfl⟩
  have hpos_val : 0 < (1 - Real.exp (-2)) ^ 2 := by
    have hexp : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    positivity
  refine lt_of_lt_of_le hpos_val (le_csInf hne ?_)
  rintro r ⟨P, hP, rfl⟩
  rw [expDiffObj_def, div_one, one_mul, lapExpKernel_boxProd, lapExpKernel_boxProd,
    lapExpKernel_completeGraph_one, lapExpKernel_bot_two, Matrix.one_kronecker_one, Matrix.one_mul]
  have hker :
      (1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ lapExpKernel (SimpleGraph.completeGraph (Fin 2)) 1 - 1 =
        (1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ
          (lapExpKernel (SimpleGraph.completeGraph (Fin 2)) 1 - 1) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁; fin_cases j₁
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hmul :
      P * ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ
          lapExpKernel (SimpleGraph.completeGraph (Fin 2)) 1) - P =
        P * ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ
          lapExpKernel (SimpleGraph.completeGraph (Fin 2)) 1 - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
  have hnorm_kron :
      ‖(1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ
          (lapExpKernel (SimpleGraph.completeGraph (Fin 2)) 1 - 1)‖ ^ 2 =
        ‖lapExpKernel (SimpleGraph.completeGraph (Fin 2)) 1 - 1‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  rw [hmul, hker, frobenius_norm_sq_mul_left_of_isOrthoProlongation hP, hnorm_kron]
  have hexp_diff : lapExpKernel (SimpleGraph.completeGraph (Fin 2)) 1 - 1 =
      ((Real.exp (-2) - 1) / 2) • (-paperLaplacian (SimpleGraph.completeGraph (Fin 2))) := by
    rw [lapExpKernel_completeGraph_two 1]
    simp [mul_one]
  rw [hexp_diff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hdeg0 : (SimpleGraph.completeGraph (Fin 2)).degree 0 = 1 := by decide
  have hdeg1 : (SimpleGraph.completeGraph (Fin 2)).degree 1 = 1 := by decide
  have hnormL : ‖-paperLaplacian (SimpleGraph.completeGraph (Fin 2))‖ ^ 2 = 4 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [paperLaplacian_apply, hdeg0, hdeg1]
    norm_num
  rw [hnormL]
  linarith

/-- **Disproof of literal weighted `thm:sq_grid_lim_lem` (`GDWEC.tex:692-697`)**: taking
`G₁⁽¹⁾ = G₂⁽¹⁾ = K₁`, `G₁⁽²⁾ = K₂`, `G₂⁽²⁾ = (⊥ : SimpleGraph (Fin 2))`, `t = 1`, `α = 1`,
and `λ = 1`, the first factor distance is `0` so the literal RHS `(1) * ... * 0 + (1 - 1) * ...`
equals `0`, whereas the LHS `√(D²(K₁ □ K₂, K₁ □ ⊥₂ | 1, 1))` equals `1 - exp(-2) > 0`. -/
theorem counterexample_boxProd_weighted_bound :
    let G₁₁ : SimpleGraph (Fin 1) := SimpleGraph.completeGraph (Fin 1)
    let G₂₁ : SimpleGraph (Fin 1) := SimpleGraph.completeGraph (Fin 1)
    let G₁₂ : SimpleGraph (Fin 2) := SimpleGraph.completeGraph (Fin 2)
    let G₂₂ : SimpleGraph (Fin 2) := ⊥
    let lam : ℝ := 1
    lam ∈ Set.Icc (0 : ℝ) 1 ∧
      (lam * (‖lapExpKernel G₁₂ (1 / 1)‖ + ‖lapExpKernel G₂₂ (1 * 1)‖) *
          Real.sqrt (expDiffDistAtTimeAlpha IsOrthoProlongation G₁₁ G₂₁ 1 1) +
        (1 - lam) * (‖lapExpKernel G₁₁ (1 / 1)‖ + ‖lapExpKernel G₂₁ (1 * 1)‖) *
          Real.sqrt (expDiffDistAtTimeAlpha IsOrthoProlongation G₁₂ G₂₂ 1 1)) <
        Real.sqrt (expDiffDistAtTimeAlpha IsOrthoProlongation (G₁₁ □ G₁₂) (G₂₁ □ G₂₂) 1 1) := by
  classical
  dsimp only
  have hlam : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hrhs0 :
      ((1 : ℝ) * (‖lapExpKernel (SimpleGraph.completeGraph (Fin 2)) (1 / 1)‖ +
            ‖lapExpKernel (⊥ : SimpleGraph (Fin 2)) (1 * 1)‖) *
          Real.sqrt (expDiffDistAtTimeAlpha IsOrthoProlongation
            (SimpleGraph.completeGraph (Fin 1)) (SimpleGraph.completeGraph (Fin 1)) 1 1) +
        (1 - 1) * (‖lapExpKernel (SimpleGraph.completeGraph (Fin 1)) (1 / 1)‖ +
            ‖lapExpKernel (SimpleGraph.completeGraph (Fin 1)) (1 * 1)‖) *
          Real.sqrt (expDiffDistAtTimeAlpha IsOrthoProlongation
            (SimpleGraph.completeGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) 1 1)) = 0 := by
    simp [sqrt_expDiffDistAtTimeAlpha_K1_K1]
  exact ⟨hlam, by simpa only [hrhs0] using pos_sqrt_expDiffDistAtTimeAlpha_K1K2_K1bot2⟩

/-- **Disproof of literal `min` consequence (`GDWEC.tex:766-774`)**: on the same factors
`K₁, K₁, K₂, ⊥₂` at `t = 1, α = 1`, the first `min` branch vanishes while the box-product
distance is strictly positive. -/
theorem counterexample_boxProd_min_bound :
    let G₁₁ : SimpleGraph (Fin 1) := SimpleGraph.completeGraph (Fin 1)
    let G₂₁ : SimpleGraph (Fin 1) := SimpleGraph.completeGraph (Fin 1)
    let G₁₂ : SimpleGraph (Fin 2) := SimpleGraph.completeGraph (Fin 2)
    let G₂₂ : SimpleGraph (Fin 2) := ⊥
    min
        ((‖lapExpKernel G₁₂ (1 / 1)‖ + ‖lapExpKernel G₂₂ (1 * 1)‖) *
          Real.sqrt (expDiffDistAtTimeAlpha IsOrthoProlongation G₁₁ G₂₁ 1 1))
        ((‖lapExpKernel G₁₁ (1 / 1)‖ + ‖lapExpKernel G₂₁ (1 * 1)‖) *
          Real.sqrt (expDiffDistAtTimeAlpha IsOrthoProlongation G₁₂ G₂₂ 1 1)) <
      Real.sqrt (expDiffDistAtTimeAlpha IsOrthoProlongation (G₁₁ □ G₁₂) (G₂₁ □ G₂₂) 1 1) := by
  classical
  dsimp only
  have hzero :
      (‖lapExpKernel (SimpleGraph.completeGraph (Fin 2)) (1 / 1)‖ +
          ‖lapExpKernel (⊥ : SimpleGraph (Fin 2)) (1 * 1)‖) *
        Real.sqrt (expDiffDistAtTimeAlpha IsOrthoProlongation
          (SimpleGraph.completeGraph (Fin 1)) (SimpleGraph.completeGraph (Fin 1)) 1 1) = 0 := by
    rw [sqrt_expDiffDistAtTimeAlpha_K1_K1, mul_zero]
  exact (min_le_left _ _).trans_lt
    (hzero ▸ pos_sqrt_expDiffDistAtTimeAlpha_K1K2_K1bot2)

/-- **Disproof of literal identical-factor `min` bound (`eqn:graph_product_special_case`,
`GDWEC.tex:780-788`)**: taking `G₁ = K₂`, `G₂ = ⊥₂`, `t = 1`, `α = 1`, and `P₁ = I`, we have
`‖E₁‖^2 = 1 + (1 - δ)^2 < 2 = ‖E₂‖^2` (`δ = 1 - exp(-2)`), `D(K₂, ⊥₂ | 1, 1) = δ`, and
`D(K₂ □ K₂, ⊥₂ □ ⊥₂ | 1, 1) = δ √(2 + (2 - δ)^2) > δ √(1 + (1 - δ)^2) = min(‖E₁‖, ‖E₂‖) D`,
violating both `GDWEC.tex:782` and `GDWEC.tex:787`. -/
theorem counterexample_boxProd_special_case_min :
    let G₁ : SimpleGraph (Fin 2) := SimpleGraph.completeGraph (Fin 2)
    let G₂ : SimpleGraph (Fin 2) := ⊥
    let P₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    IsOrthoProlongation P₁ ∧
      min ‖lapExpKernel G₁ (1 / 1)‖ ‖lapExpKernel G₂ (1 * 1)‖ *
          Real.sqrt (expDiffDistAtTimeAlpha IsOrthoProlongation G₁ G₂ 1 1) <
        Real.sqrt (expDiffDistAtTimeAlpha IsOrthoProlongation (G₁ □ G₁) (G₂ □ G₂) 1 1) ∧
      min ‖lapExpKernel G₁ (1 / 1)‖ ‖lapExpKernel G₂ (1 * 1)‖ *
          ‖P₁ * lapExpKernel G₁ (1 / 1) - lapExpKernel G₂ (1 * 1) * P₁‖ <
        Real.sqrt (expDiffObj (G₁ □ G₁) (G₂ □ G₂) 1 1 (P₁ ⊗ₖ P₁)) := by
  classical
  intro G₁ G₂ P₁
  let E₁ : Matrix (Fin 2) (Fin 2) ℝ := lapExpKernel G₁ 1
  let δ : ℝ := 1 - Real.exp (-2)
  have hδ_pos : 0 < δ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hδ_lt : δ < 1 := by dsimp [δ]; linarith [Real.exp_pos (-2 : ℝ)]
  have hdeg0 : G₁.degree 0 = 1 := by decide
  have hdeg1 : G₁.degree 1 = 1 := by decide
  have hE1_eq : E₁ = (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      ((Real.exp (-2) - 1) / 2) • (-paperLaplacian G₁) := by
    simpa [E₁, mul_one] using lapExpKernel_completeGraph_two 1
  have hE1_00 : E₁ 0 0 = 1 - δ / 2 := by
    rw [hE1_eq]; simp [δ, paperLaplacian_apply, hdeg0]; ring
  have hE1_11 : E₁ 1 1 = 1 - δ / 2 := by
    rw [hE1_eq]; simp [δ, paperLaplacian_apply, hdeg1]; ring
  have hE1_01 : E₁ 0 1 = δ / 2 := by
    rw [hE1_eq]; simp [δ, paperLaplacian_apply, G₁]; ring
  have hE1_10 : E₁ 1 0 = δ / 2 := by
    rw [hE1_eq]; simp [δ, paperLaplacian_apply, G₁]; ring
  have hnormE1_sq : ‖E₁‖ ^ 2 = 1 + (1 - δ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_two, hE1_00, hE1_01, hE1_10, hE1_11]
    ring
  have hnormE2_sq : ‖lapExpKernel G₂ 1‖ ^ 2 = 2 := by
    rw [lapExpKernel_bot_two, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp
    norm_num
  have hmin_sq : (min ‖E₁‖ ‖lapExpKernel G₂ 1‖) ^ 2 = 1 + (1 - δ) ^ 2 := by
    have hle_sq : ‖E₁‖ ^ 2 ≤ ‖lapExpKernel G₂ 1‖ ^ 2 := by
      rw [hnormE1_sq, hnormE2_sq]; nlinarith
    have hle : ‖E₁‖ ≤ ‖lapExpKernel G₂ 1‖ := by
      nlinarith [norm_nonneg E₁, norm_nonneg (lapExpKernel G₂ 1)]
    rw [min_eq_left hle, hnormE1_sq]
  have hE1_sub_norm : ‖E₁ - 1‖ ^ 2 = δ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte,
      hE1_00, hE1_01, hE1_10, hE1_11]
    ring
  have hobj_base : ‖P₁ * E₁ - lapExpKernel G₂ 1 * P₁‖ = δ := by
    dsimp [P₁]
    rw [Matrix.one_mul, lapExpKernel_bot_two, Matrix.one_mul]
    have hsq : ‖E₁ - 1‖ ^ 2 = δ ^ 2 := hE1_sub_norm
    nlinarith [norm_nonneg (E₁ - 1), hδ_pos]
  have hdist_base : expDiffDistAtTimeAlpha IsOrthoProlongation G₁ G₂ 1 1 = δ ^ 2 := by
    rw [expDiffDistAtTimeAlpha_def]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, fun _ ⟨Q, _, hr⟩ ↦ hr ▸ expDiffObj_nonneg _ _ 1 1 Q⟩
        ⟨1, isOrthoProlongation_one _, ?_⟩
      rw [expDiffObj_def, div_one, Matrix.one_mul, one_mul, Matrix.mul_one]
      change δ ^ 2 = ‖lapExpKernel G₁ 1 - lapExpKernel (⊥ : SimpleGraph (Fin 2)) 1‖ ^ 2
      rw [lapExpKernel_bot_two]
      exact hE1_sub_norm.symm
    · have hne : {r : ℝ | ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
          IsOrthoProlongation P ∧ r = expDiffObj G₁ G₂ 1 1 P}.Nonempty :=
        ⟨expDiffObj G₁ G₂ 1 1 1, 1, isOrthoProlongation_one _, rfl⟩
      refine le_csInf hne ?_
      rintro _ ⟨P, hP, rfl⟩
      rw [expDiffObj_def, div_one, one_mul, lapExpKernel_bot_two, Matrix.one_mul]
      have hsub : P * E₁ - P = P * (E₁ - 1) := by rw [Matrix.mul_sub, Matrix.mul_one]
      change ‖P * E₁ - P‖ ^ 2 ≥ δ ^ 2
      rw [hsub, frobenius_norm_sq_mul_left_of_isOrthoProlongation hP, hE1_sub_norm]
  have hkron_norm : ‖E₁ ⊗ₖ E₁ - 1‖ ^ 2 = δ ^ 2 * (2 + (2 - δ) ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, hE1_00, hE1_01, hE1_10, hE1_11]
    norm_num
    ring
  have hbox_obj : ∀ P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
      IsOrthoProlongation P →
      expDiffObj (G₁ □ G₁) (G₂ □ G₂) 1 1 P = δ ^ 2 * (2 + (2 - δ) ^ 2) := by
    intro P hP
    rw [expDiffObj_def, div_one, one_mul, lapExpKernel_boxProd, lapExpKernel_boxProd,
      lapExpKernel_bot_two, Matrix.one_kronecker_one, Matrix.one_mul]
    have hsub : P * (E₁ ⊗ₖ E₁) - P = P * (E₁ ⊗ₖ E₁ - 1) := by rw [Matrix.mul_sub, Matrix.mul_one]
    change ‖P * (E₁ ⊗ₖ E₁) - P‖ ^ 2 = δ ^ 2 * (2 + (2 - δ) ^ 2)
    rw [hsub, frobenius_norm_sq_mul_left_of_isOrthoProlongation hP, hkron_norm]
  have hdist_box :
      expDiffDistAtTimeAlpha IsOrthoProlongation (G₁ □ G₁) (G₂ □ G₂) 1 1 =
        δ ^ 2 * (2 + (2 - δ) ^ 2) := by
    rw [expDiffDistAtTimeAlpha_def]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, fun _ ⟨Q, _, hr⟩ ↦ hr ▸ expDiffObj_nonneg _ _ 1 1 Q⟩
        ⟨1, isOrthoProlongation_one _, (hbox_obj 1 (isOrthoProlongation_one _)).symm⟩
    · have hne : {r : ℝ | ∃ P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ,
          IsOrthoProlongation P ∧ r = expDiffObj (G₁ □ G₁) (G₂ □ G₂) 1 1 P}.Nonempty :=
        ⟨expDiffObj (G₁ □ G₁) (G₂ □ G₂) 1 1 1, 1, isOrthoProlongation_one _, rfl⟩
      exact le_csInf hne fun _ ⟨P, hP, hr⟩ ↦ hr ▸ (hbox_obj P hP).ge
  have hstrict_sq :
      (min ‖E₁‖ ‖lapExpKernel G₂ 1‖ * δ) ^ 2 < δ ^ 2 * (2 + (2 - δ) ^ 2) := by
    rw [mul_pow, hmin_sq]
    have hlt_factor : 1 + (1 - δ) ^ 2 < 2 + (2 - δ) ^ 2 := by nlinarith
    have hδ_sq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
    nlinarith
  have hstrict :
      min ‖E₁‖ ‖lapExpKernel G₂ 1‖ * δ < Real.sqrt (δ ^ 2 * (2 + (2 - δ) ^ 2)) := by
    rw [Real.lt_sqrt (mul_nonneg (le_min (norm_nonneg _) (norm_nonneg _)) hδ_pos.le)]
    exact hstrict_sq
  have hP1 : IsOrthoProlongation (P₁ ⊗ₖ P₁) := by
    dsimp [P₁]
    rw [Matrix.one_kronecker_one]
    exact isOrthoProlongation_one _
  refine ⟨isOrthoProlongation_one (Fin 2), ?_, ?_⟩
  · simp only [div_one, one_mul, hdist_base, Real.sqrt_sq hδ_pos.le, hdist_box]
    exact hstrict
  · simp only [div_one, one_mul]
    rw [show lapExpKernel G₁ 1 = E₁ from rfl, hobj_base, hbox_obj (P₁ ⊗ₖ P₁) hP1]
    exact hstrict

end BoxProductCounterexample

/-! ### 4. Disproofs of Spectral Assignment Degeneracies and Regularized Typo -/

section AssignmentAndPathSpectrumCounterexamples

/-- **Disproof of unconditional `lem:unique_soln` (`GDWEC.tex:1067-1101`)**: on `G₁ = K₁` and
`G₂ = K₃`, two distinct matchings `σ₁ : 0 ↦ 0` and `σ₂ : 0 ↦ 1` assign to the repeated
eigenvalue `-3` of `L(K₃)`, so `A(σ₁) = A(σ₂) = 9`, `C(σ₁) = C(σ₂) = 0`, and
`f_{σ₁}(α) - f_{σ₂}(α) = 0` for all `α > 0`. -/
theorem counterexample_unique_soln_degenerate :
    let σ₁ : Fin 1 ↪ Fin 3 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    let σ₂ : Fin 1 ↪ Fin 3 := ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    let lam₁ : Fin 1 → ℝ := fun _ ↦ 0
    let lam₂ : Fin 3 → ℝ := ![-3, -3, 0]
    σ₁ ≠ σ₂ ∧ Monotone lam₁ ∧ Monotone lam₂ ∧
      ∀ α : ℝ, 0 < α → matchingLinearCost lam₁ lam₂ σ₁ α = matchingLinearCost lam₁ lam₂ σ₂ α := by
  intro σ₁ σ₂ lam₁ lam₂
  refine ⟨?_, fun _ _ _ ↦ le_rfl, ?_, fun α _ ↦ ?_⟩
  · intro h
    have h0 := congrArg (fun σ : Fin 1 ↪ Fin 3 ↦ σ 0) h
    have h0' : (0 : Fin 3) = 1 := h0
    exact absurd h0' (by decide)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [lam₂]
  · have h0 : σ₁ 0 = 0 := rfl
    have h1 : σ₂ 0 = 1 := rfl
    simp [matchingLinearCost_apply, h0, h1, lam₁, lam₂]

/-- **Disproof of unqualified `lem:mono_incr` (`GDWEC.tex:1109-1116`)**: when eigenvalues have
multiplicity (`lam₁ = lam₂ = ![-3, -3, 0]`, the sorted eigenvalues of `K₃`), the crossing matching
`σ = swap 0 1` is globally optimal at every `α > 0` despite `0 < 1` and `σ 1 < σ 0`, and
uncrossing fails to strictly decrease cost. -/
theorem counterexample_mono_incr_arbitrary_optimal :
    let lam : Fin 3 → ℝ := ![-3, -3, 0]
    let σ : Fin 3 ↪ Fin 3 := (Equiv.swap (0 : Fin 3) (1 : Fin 3)).toEmbedding
    Monotone lam ∧ (∀ τ : Fin 3 ↪ Fin 3, ∀ α : ℝ, 0 < α →
        matchingLinearCost lam lam σ α ≤ matchingLinearCost lam lam τ α) ∧ ¬ StrictMono σ := by
  intro lam σ
  have hmono : Monotone lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [lam]
  have hopt : ∀ τ : Fin 3 ↪ Fin 3, ∀ α : ℝ, 0 < α →
      matchingLinearCost lam lam σ α ≤ matchingLinearCost lam lam τ α := by
    intro τ α hα
    have hzero : matchingLinearCost lam lam σ α =
        (1 / α - α) ^ 2 * ((-3 : ℝ) ^ 2 + (-3 : ℝ) ^ 2) := by
      have h2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
      simp only [matchingLinearCost_apply, Fin.sum_univ_three, σ, Equiv.toEmbedding_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right, h2]
      norm_num [lam]
      ring
    have htau_ge : (1 / α - α) ^ 2 * ((-3 : ℝ) ^ 2 + (-3 : ℝ) ^ 2) ≤
        matchingLinearCost lam lam τ α := by
      have hid := matchingLinearCost_sub_eq lam lam
        (Equiv.refl (Fin 3)).toEmbedding τ hα.ne'
      have hquad :
          matchingQuadCoeff lam τ = matchingQuadCoeff lam (Equiv.refl (Fin 3)).toEmbedding := by
        rw [matchingQuadCoeff_def, matchingQuadCoeff_def]
        exact Equiv.sum_comp (Equiv.ofBijective τ (Finite.injective_iff_bijective.mp τ.injective))
          (fun i ↦ (lam i) ^ 2)
      have hmonovary : Monovary lam lam := Monotone.monovary hmono hmono
      have hperm_symm := hmonovary.sum_mul_comp_perm_le_sum_mul
        (σ := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp τ.injective))
      have hcross : matchingCrossCoeff lam lam τ ≤
          matchingCrossCoeff lam lam (Equiv.refl (Fin 3)).toEmbedding := by
        simpa [matchingCrossCoeff_def] using hperm_symm
      have hid_le : matchingLinearCost lam lam (Equiv.refl (Fin 3)).toEmbedding α ≤
          matchingLinearCost lam lam τ α := by
        rw [hquad, sub_self, mul_zero, zero_add] at hid
        linarith
      have hid_val : matchingLinearCost lam lam (Equiv.refl (Fin 3)).toEmbedding α =
          (1 / α - α) ^ 2 * ((-3 : ℝ) ^ 2 + (-3 : ℝ) ^ 2) := by
        simp only [matchingLinearCost_apply, Fin.sum_univ_three]
        norm_num [lam]
        ring
      exact hid_val ▸ hid_le
    linarith
  refine ⟨hmono, hopt, fun hsm ↦ ?_⟩
  have hlt := hsm (by decide : (0 : Fin 3) < 1)
  simp [σ] at hlt

/-- **Disproof of `GDWEC.tex:1297` (`k π / (n - 1)` denominator)**: for `n = 2`, the paper's
equation `-2 + 2 cos(k π / (n - 1))` evaluates at `k = 1` to `-4`, which is not an eigenvalue of
`paperLaplacian (SimpleGraph.pathGraph 2)` (its actual eigenvalues are `0` and `-2`). -/
theorem counterexample_path_eigen_formula_n_sub_one :
    -2 + 2 * Real.cos ((1 : ℝ) * Real.pi / ((2 : ℝ) - 1)) = -4 ∧
      Matrix.mulVec (paperLaplacian (SimpleGraph.pathGraph 2)) (![1, -1] : Fin 2 → ℝ) =
        (-2 : ℝ) • (![1, -1] : Fin 2 → ℝ) ∧
      ∀ v : Fin 2 → ℝ, v ≠ 0 →
        Matrix.mulVec (paperLaplacian (SimpleGraph.pathGraph 2)) v ≠ (-4 : ℝ) • v := by
  have hcos : -2 + 2 * Real.cos ((1 : ℝ) * Real.pi / ((2 : ℝ) - 1)) = -4 := by
    norm_num
  have hadj01 : (SimpleGraph.pathGraph 2).Adj 0 1 := by decide
  have hadj10 : (SimpleGraph.pathGraph 2).Adj 1 0 := by decide
  have hdeg0 : (SimpleGraph.pathGraph 2).degree 0 = 1 := by decide
  have hdeg1 : (SimpleGraph.pathGraph 2).degree 1 = 1 := by decide
  have hL00 : paperLaplacian (SimpleGraph.pathGraph 2) 0 0 = -1 := by
    simp [paperLaplacian_apply, hdeg0]
  have hL01 : paperLaplacian (SimpleGraph.pathGraph 2) 0 1 = 1 := by
    simp [paperLaplacian_apply, hadj01]
  have hL10 : paperLaplacian (SimpleGraph.pathGraph 2) 1 0 = 1 := by
    simp [paperLaplacian_apply, hadj10]
  have hL11 : paperLaplacian (SimpleGraph.pathGraph 2) 1 1 = -1 := by
    simp [paperLaplacian_apply, hdeg1]
  refine ⟨hcos, ?_, fun v hv heq ↦ hv ?_⟩
  · ext i
    fin_cases i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      change paperLaplacian (SimpleGraph.pathGraph 2) 0 0 * 1 +
          paperLaplacian (SimpleGraph.pathGraph 2) 0 1 * -1 = -2 * 1
      rw [hL00, hL01]; norm_num
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      change paperLaplacian (SimpleGraph.pathGraph 2) 1 0 * 1 +
          paperLaplacian (SimpleGraph.pathGraph 2) 1 1 * -1 = -2 * -1
      rw [hL10, hL11]; norm_num
  · have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hL00, hL01, Pi.smul_apply, smul_eq_mul] at h0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hL10, hL11, Pi.smul_apply, smul_eq_mul] at h1
    ext i
    fin_cases i <;> simp <;> linarith

/-- **Disproof of `GDWEC.tex:1530` (`P L₂ - α L₂ P` order typo in `\tilde{D}_{reg}`)**: on
`G₂ = Pa₃` at `α = 1`, swapping vertices `0` and `1` defines an orthogonal prolongation `P` for
which the literal third term `‖P L₂ - α L₂ P‖_F` is strictly positive (and ill-typed when
`n₁ ≠ n₂`), whereas the corrected term `‖L₂ P - α L₂ P‖_F` vanishes at `α = 1`. -/
theorem counterexample_regLinear_order_typo :
    let G₂ : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
    let P : Matrix (Fin 3) (Fin 3) ℝ :=
      subpermOfEmbedding (Equiv.swap (0 : Fin 3) 1).toEmbedding
    IsOrthoProlongation P ∧
      regLinearDiffObj G₂ G₂ 1 1 = 0 ∧
      0 < ‖P * paperLaplacian G₂ - (1 : ℝ) • (paperLaplacian G₂ * P)‖ := by
  dsimp only
  let G₂ : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
  let σ : Fin 3 ↪ Fin 3 := (Equiv.swap (0 : Fin 3) 1).toEmbedding
  let P : Matrix (Fin 3) (Fin 3) ℝ := subpermOfEmbedding σ
  refine ⟨isOrthoProlongation_subpermOfEmbedding σ, ?_, ?_⟩
  · simp [regLinearDiffObj_def]
  · refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 ↦ ?_)
    have hmat : P * paperLaplacian G₂ - (1 : ℝ) • (paperLaplacian G₂ * P) = 0 :=
      norm_eq_zero.mp h0
    have hentry := congrFun (congrFun hmat 0) 1
    have hdeg0 : G₂.degree 0 = 1 := by decide
    have hdeg1 : G₂.degree 1 = 2 := by decide
    have hσ0 : σ 0 = 1 := by decide
    have hσ1 : σ 1 = 0 := by decide
    have hσ2 : σ 2 = 2 := by decide
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_mul, Matrix.mul_apply,
      Fin.sum_univ_three, P, subpermOfEmbedding_apply, hσ0, hσ1, hσ2,
      paperLaplacian_apply, hdeg0, hdeg1, Matrix.zero_apply] at hentry
    norm_num at hentry

private lemma exists_two_le_entrySupportDegree_of_isOrthoProlongation
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (hcard : 1 < Fintype.card V₁) {P : Matrix V₂ V₁ ℝ} (hP : IsOrthoProlongation P) :
    ∃ (i : V₂) (j : V₁), 2 ≤ entrySupportDegree P i j := by
  classical
  rw [isOrthoProlongation_iff] at hP
  obtain ⟨j₁, j₂, hj_ne⟩ := Fintype.one_lt_card_iff.mp hcard
  have hex_col : ∀ j : V₁, ∃ i : V₂, P i j ≠ 0 := fun j ↦ by
    by_contra hall
    push Not at hall
    have h1 := congrFun (congrFun hP j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have h0 : (∑ i : V₂, P.transpose j i * P i j) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
    linarith
  obtain ⟨i₁, hi₁⟩ := hex_col j₁
  obtain ⟨i₂, hi₂⟩ := hex_col j₂
  refine ⟨i₁, j₂, ?_⟩
  rw [entrySupportDegree_def]
  have hpair : ({(i₁, j₁), (i₂, j₂)} : Finset (V₂ × V₁)).card = 2 :=
    Finset.card_pair fun heq ↦ hj_ne (Prod.mk.inj heq).2
  refine hpair ▸ Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁, Or.inl rfl⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂, Or.inr rfl⟩

private lemma not_isSparseProlongation_zero_of_one_lt_card
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (hcard : 1 < Fintype.card V₁) :
    ¬ ∃ P : Matrix V₂ V₁ ℝ, IsSparseProlongation 0 P := by
  rintro ⟨P, hP⟩
  rw [isSparseProlongation_iff] at hP
  obtain ⟨i, j, h2⟩ := exists_two_le_entrySupportDegree_of_isOrthoProlongation hcard hP.1
  have hle := hP.2 i j
  rw [Real.rpow_zero] at hle
  have h2r : (2 : ℝ) ≤ (entrySupportDegree P i j : ℝ) := by exact_mod_cast h2
  linarith

/-- **Disproof of `GDWEC.tex:441` and `GDWEC.tex:454` (sparsity ratio inversion and `s = 0`)**:
1. With the inverted ratio `(n_{coarse} / n_{fine})^s = (2 / 4)^1`, no column-orthonormal
   `P : Matrix (Fin 4) (Fin 2) ℝ` satisfies the entrywise support-degree bound.
2. At `s = 0` (`GDWEC.tex:454`: "When `s = 0`, there is no sparsity constraint"), for any finite
   types `V₁, V₂` with `1 < Fintype.card V₁` (and concretely `(Fin 2, Fin 4)`), no
   `P : Matrix V₂ V₁ ℝ` satisfies `IsSparseProlongation 0 P`, because two distinct unit-norm
   columns force `entrySupportDegree P i₁ j₂ ≥ 2 > 1 = (|V₂| / |V₁|)^0`.
3. By contrast, under the repaired ratio `(|V₂| / |V₁|)^s` at `s = 1`, `IsSparseProlongation 1`
   is nonempty on `Matrix (Fin 4) (Fin 2) ℝ`. -/
theorem counterexample_sparsity_ratio_and_zero_exponent.{u} :
    (¬ ∃ P : Matrix (Fin 4) (Fin 2) ℝ,
      IsOrthoProlongation P ∧
        ∀ (i : Fin 4) (j : Fin 2),
          (entrySupportDegree P i j : ℝ) ≤ ((2 : ℝ) / 4) ^ (1 : ℝ)) ∧
    (∀ {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] [DecidableEq V₁],
      1 < Fintype.card V₁ → ¬ ∃ P : Matrix V₂ V₁ ℝ, IsSparseProlongation 0 P) ∧
    (¬ ∃ P : Matrix (Fin 4) (Fin 2) ℝ, IsSparseProlongation 0 P) ∧
    (∃ P : Matrix (Fin 4) (Fin 2) ℝ, IsSparseProlongation 1 P) := by
  refine ⟨?_, fun hcard ↦ not_isSparseProlongation_zero_of_one_lt_card hcard,
    not_isSparseProlongation_zero_of_one_lt_card (V₁ := Fin 2) (V₂ := Fin 4) (by decide),
    exists_isSparseProlongation_of_two_le_rpow 1 (by decide) (by norm_num)⟩
  rintro ⟨P, hP, hdeg⟩
  obtain ⟨i, j, h2⟩ := exists_two_le_entrySupportDegree_of_isOrthoProlongation (by decide) hP
  have hle := hdeg i j
  rw [Real.rpow_one] at hle
  have h2r : (2 : ℝ) ≤ (entrySupportDegree P i j : ℝ) := by exact_mod_cast h2
  linarith

end AssignmentAndPathSpectrumCounterexamples

/-! ### 5. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

private lemma nat_cast_succ_le_two_mul_rpow {ε : ℝ} (hε : 0 < ε) (l : ℕ) :
    ((l + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ ((l : ℝ) ^ (1 + ε)) := by
  have hpow : (l + 1 : ℝ) ≤ 2 * (2 : ℝ) ^ l := by
    induction l with
    | zero => norm_num
    | succ k ih =>
      have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      calc ((k + 1 : ℕ) : ℝ) + 1
          ≤ 2 * (2 : ℝ) ^ k + 1 := by push_cast; linarith
        _ ≤ 2 * (2 : ℝ) ^ k + 2 * (2 : ℝ) ^ k := by linarith
        _ = 2 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have hle_exp : (l : ℝ) ≤ (l : ℝ) ^ (1 + ε) := by
    rcases eq_or_ne l 0 with rfl | hl0
    · have hexp_pos : (0 : ℝ) < 1 + ε := by linarith
      simp [hexp_pos.ne']
    · have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl0
      simpa using Real.rpow_le_rpow_of_exponent_le hl1 (by linarith : (1 : ℝ) ≤ 1 + ε)
  have hbase : (2 : ℝ) ^ (l : ℝ) ≤ (2 : ℝ) ^ ((l : ℝ) ^ (1 + ε)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle_exp
  calc ((l + 1 : ℕ) : ℝ) = (l : ℝ) + 1 := by push_cast; ring
    _ ≤ 2 * (2 : ℝ) ^ l := hpow
    _ = 2 * (2 : ℝ) ^ (l : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ 2 * (2 : ℝ) ^ ((l : ℝ) ^ (1 + ε)) := mul_le_mul_of_nonneg_left hbase (by norm_num)

private lemma bot_of_fin_one (G : SimpleGraph (Fin (0 + 1))) : G = ⊥ := by
  ext i j
  have hij : i = j := Fin.ext (by omega)
  exact ⟨fun h ↦ absurd hij (SimpleGraph.ne_of_adj G h), fun h ↦ h.elim⟩

private lemma bot_of_fin_one_prod (G : SimpleGraph (Fin (0 + 1) × Fin (0 + 1))) : G = ⊥ := by
  ext i j
  have hij : i = j := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  exact ⟨fun h ↦ absurd hij (SimpleGraph.ne_of_adj G h), fun h ↦ h.elim⟩

/-- `SimpleGraph.pathGraph (l + 1)` forms a valid `IsGraphLineage` starting from `K₁`. -/
theorem pathGraphLineage_isGraphLineage :
    IsGraphLineage (fun l : ℕ ↦ SimpleGraph.pathGraph (l + 1)) := by
  rw [isGraphLineage_iff]
  refine ⟨bot_of_fin_one _, Fintype.card_fin 1,
    fun ε hε ↦ ⟨2, 2, by norm_num, by norm_num, fun l ↦ ?_⟩⟩
  rw [Fintype.card_fin]
  exact nat_cast_succ_le_two_mul_rpow hε l

/-- `SimpleGraph.cycleGraph (l + 1)` forms a valid `IsGraphLineage` starting from `K₁`. -/
theorem cycleGraphLineage_isGraphLineage :
    IsGraphLineage (fun l : ℕ ↦ SimpleGraph.cycleGraph (l + 1)) := by
  rw [isGraphLineage_iff]
  refine ⟨bot_of_fin_one _, Fintype.card_fin 1,
    fun ε hε ↦ ⟨2, 2, by norm_num, by norm_num, fun l ↦ ?_⟩⟩
  rw [Fintype.card_fin]
  exact nat_cast_succ_le_two_mul_rpow hε l

/-- `squareGridGraph (l + 1)` forms a valid `IsGraphLineage`. -/
theorem squareGridLineage_isGraphLineage :
    IsGraphLineage (fun l : ℕ ↦ squareGridGraph (l + 1)) := by
  rw [isGraphLineage_iff]
  refine ⟨bot_of_fin_one_prod _, by simp, fun ε hε ↦ ?_⟩
  obtain ⟨b, C, hb, hC, hpa⟩ := (isGraphLineage_iff.mp pathGraphLineage_isGraphLineage).2.2 ε hε
  refine ⟨b ^ 2, C ^ 2, ?_, by positivity, fun l ↦ ?_⟩
  · nlinarith
  · have hsq := hpa l
    rw [Fintype.card_fin] at hsq
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hmul := mul_le_mul hsq hsq (Nat.cast_nonneg _) (by positivity)
    have hb_pos : 0 < b := by linarith
    have hrpow : (b ^ 2 : ℝ) ^ ((l : ℝ) ^ (1 + ε)) =
        b ^ ((l : ℝ) ^ (1 + ε)) * b ^ ((l : ℝ) ^ (1 + ε)) := by
      have h2 : (b ^ 2 : ℝ) = b ^ (2 : ℝ) := by norm_cast
      rw [h2, ← Real.rpow_mul hb_pos.le, ← Real.rpow_add hb_pos]
      congr 1
      ring
    calc ((l + 1 : ℕ) : ℝ) * ((l + 1 : ℕ) : ℝ)
        ≤ C * b ^ ((l : ℝ) ^ (1 + ε)) * (C * b ^ ((l : ℝ) ^ (1 + ε))) := hmul
      _ = C ^ 2 * (b ^ ((l : ℝ) ^ (1 + ε)) * b ^ ((l : ℝ) ^ (1 + ε))) := by ring
      _ = C ^ 2 * (b ^ 2) ^ ((l : ℝ) ^ (1 + ε)) := by rw [← hrpow]

/-- `multiBarbellGraph (l + 1)` forms a valid `IsGraphLineage`. -/
theorem multiBarbellLineage_isGraphLineage :
    IsGraphLineage (fun l : ℕ ↦ multiBarbellGraph (l + 1)) := by
  rw [isGraphLineage_iff]
  refine ⟨bot_of_fin_one_prod _, by simp, fun ε hε ↦ ?_⟩
  obtain ⟨b, C, hb, hC, hsq_line⟩ :=
    (isGraphLineage_iff.mp squareGridLineage_isGraphLineage).2.2 ε hε
  refine ⟨b, C, hb, hC, fun l ↦ ?_⟩
  simpa [Fintype.card_prod, Fintype.card_fin] using hsq_line l

/-- Joint intended-domain non-vacuity of `IsSparseProlongation 1`,
`linearDiffDistAtAlpha_one_triangle_isSparseProlongation`,
`expDiffDistAtAlpha_one_triangle_isSparseProlongation`,
`tsgdd_triangle_isSparseProlongation`, `regExpDiffDist_triangle_isSparseProlongation`, and
`regLinearDiffDist_triangle_isSparseProlongation` on the non-degenerate triple of path graphs
`(Pa₂, Pa₄, Pa₈)`. -/
theorem nonvacuity_sparse_prolongation_paths :
    (∃ P₂₁ : Matrix (Fin 4) (Fin 2) ℝ, IsSparseProlongation 1 P₂₁) ∧
      (∃ P₃₂ : Matrix (Fin 8) (Fin 4) ℝ, IsSparseProlongation 1 P₃₂) ∧
      Real.sqrt (linearDiffDistAtAlpha (IsSparseProlongation 1)
        (SimpleGraph.pathGraph 2) (SimpleGraph.pathGraph 8) 1) ≤
        Real.sqrt (linearDiffDistAtAlpha (IsSparseProlongation 1)
          (SimpleGraph.pathGraph 2) (SimpleGraph.pathGraph 4) 1) +
        Real.sqrt (linearDiffDistAtAlpha (IsSparseProlongation 1)
          (SimpleGraph.pathGraph 4) (SimpleGraph.pathGraph 8) 1) ∧
      Real.sqrt (expDiffDistAtAlpha (IsSparseProlongation 1)
        (SimpleGraph.pathGraph 2) (SimpleGraph.pathGraph 8) 1) ≤
        Real.sqrt (expDiffDistAtAlpha (IsSparseProlongation 1)
          (SimpleGraph.pathGraph 2) (SimpleGraph.pathGraph 4) 1) +
        Real.sqrt (expDiffDistAtAlpha (IsSparseProlongation 1)
          (SimpleGraph.pathGraph 4) (SimpleGraph.pathGraph 8) 1) ∧
      tsgdd (IsSparseProlongation 1) (1 / 2)
        (SimpleGraph.pathGraph 2) (SimpleGraph.pathGraph 8) ≤
        tsgdd (IsSparseProlongation 1) (1 / 2)
          (SimpleGraph.pathGraph 2) (SimpleGraph.pathGraph 4) +
        tsgdd (IsSparseProlongation 1) (1 / 2)
          (SimpleGraph.pathGraph 4) (SimpleGraph.pathGraph 8) ∧
      regExpDiffDist (IsSparseProlongation 1)
        (SimpleGraph.pathGraph 2) (SimpleGraph.pathGraph 8) ≤
        regExpDiffDist (IsSparseProlongation 1)
          (SimpleGraph.pathGraph 2) (SimpleGraph.pathGraph 4) +
        regExpDiffDist (IsSparseProlongation 1)
          (SimpleGraph.pathGraph 4) (SimpleGraph.pathGraph 8) ∧
      regLinearDiffDist (IsSparseProlongation 1)
        (SimpleGraph.pathGraph 2) (SimpleGraph.pathGraph 8) ≤
        regLinearDiffDist (IsSparseProlongation 1)
          (SimpleGraph.pathGraph 2) (SimpleGraph.pathGraph 4) +
        regLinearDiffDist (IsSparseProlongation 1)
          (SimpleGraph.pathGraph 4) (SimpleGraph.pathGraph 8) := by
  have h₁₂ : ∃ P₂₁ : Matrix (Fin 4) (Fin 2) ℝ, IsSparseProlongation 1 P₂₁ :=
    exists_isSparseProlongation_of_two_le_rpow 1 (by decide) (by norm_num)
  have h₂₃ : ∃ P₃₂ : Matrix (Fin 8) (Fin 4) ℝ, IsSparseProlongation 1 P₃₂ :=
    exists_isSparseProlongation_of_two_le_rpow 1 (by decide) (by norm_num)
  refine ⟨h₁₂, h₂₃,
    linearDiffDistAtAlpha_one_triangle_isSparseProlongation 1
      (SimpleGraph.pathGraph 2) (SimpleGraph.pathGraph 4) (SimpleGraph.pathGraph 8) h₁₂ h₂₃,
    expDiffDistAtAlpha_one_triangle_isSparseProlongation 1
      (SimpleGraph.pathGraph 2) (SimpleGraph.pathGraph 4) (SimpleGraph.pathGraph 8) h₁₂ h₂₃,
    tsgdd_triangle_isSparseProlongation 1 (1 / 2)
      (SimpleGraph.pathGraph 2) (SimpleGraph.pathGraph 4) (SimpleGraph.pathGraph 8)
      (by decide) (by decide) (by decide) h₁₂ h₂₃,
    regExpDiffDist_triangle_isSparseProlongation 1
      (SimpleGraph.pathGraph 2) (SimpleGraph.pathGraph 4) (SimpleGraph.pathGraph 8) h₁₂ h₂₃,
    regLinearDiffDist_triangle_isSparseProlongation 1
      (SimpleGraph.pathGraph 2) (SimpleGraph.pathGraph 4) (SimpleGraph.pathGraph 8) h₁₂ h₂₃⟩

/-- Joint intended-domain non-vacuity of the spectral lower bound, rectangular LAP upper bound,
and primal-dual RLAP strong duality (`spectralLowerBound_le_linearDiffDistAtAlpha`,
`linearDiffDistAtAlpha_le_lap`, `sInf_spectralLowerBound_le_linearDiffDistSq`, and
`exists_optimal_fullAssignment_linear_lap`) on the non-degenerate unequal-size path graphs
`(Pa₂, Pa₄)`. -/
theorem nonvacuity_spectral_lap_and_slb :
    let G₁ : SimpleGraph (Fin 2) := SimpleGraph.pathGraph 2
    let G₂ : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4
    spectralLowerBound G₁ G₂ 1 ≤ linearDiffDistAtAlpha IsOrthoProlongation G₁ G₂ 1 ∧
      linearDiffDistAtAlpha IsOrthoProlongation G₁ G₂ 1 ≤
        Finset.univ.inf'
          (Finset.univ_nonempty_iff.mpr ⟨Fin.castLEEmb (by decide)⟩)
          (fun σ : Fin (Fintype.card (Fin 2)) ↪ Fin (Fintype.card (Fin 4)) ↦
            matchingLinearCost (sortedLapEigenvalues G₁) (sortedLapEigenvalues G₂) σ 1) ∧
      sInf {r : ℝ | ∃ α : ℝ, 0 < α ∧ r = spectralLowerBound G₁ G₂ α} ≤
        linearDiffDistSq IsOrthoProlongation G₁ G₂ ∧
      (∃ (ρ : Fin (Fintype.card (Fin 2)) → Fin (Fintype.card (Fin 4)) → ℝ)
          (u : Fin (Fintype.card (Fin 2)) → ℝ) (v : Fin (Fintype.card (Fin 4)) → ℝ),
        Optimization.IsFullAssignment ρ ∧
          (∑ j, ∑ i, ρ j i *
            ((1 / (1 : ℝ)) * sortedLapEigenvalues G₁ j - 1 * sortedLapEigenvalues G₂ i) ^ 2 =
              ∑ j, u j + ∑ i, v i) ∧
          linearDiffDistAtAlpha IsOrthoProlongation G₁ G₂ 1 ≤
            ∑ j, ∑ i, ρ j i *
              ((1 / (1 : ℝ)) * sortedLapEigenvalues G₁ j -
                1 * sortedLapEigenvalues G₂ i) ^ 2) := by
  dsimp only
  let G₁ : SimpleGraph (Fin 2) := SimpleGraph.pathGraph 2
  let G₂ : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4
  have hcard : Fintype.card (Fin 2) ≤ Fintype.card (Fin 4) := by decide
  obtain ⟨ρ, u, v, hρ, _, _, _, hstrong, _, hbound⟩ :=
    exists_optimal_fullAssignment_linear_lap G₁ G₂ hcard 1
  exact ⟨spectralLowerBound_le_linearDiffDistAtAlpha G₁ G₂ hcard 1,
    linearDiffDistAtAlpha_le_lap G₁ G₂ hcard 1,
    sInf_spectralLowerBound_le_linearDiffDistSq G₁ G₂ hcard,
    ⟨ρ, u, v, hρ, hstrong, hbound⟩⟩

end NonVacuity

end Papers.arxiv_1909_04203
