module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. V. Castelani, R. Lopes, W. V. I.
   Shirabayashi, F. N. C. Sobral, "A robust method based on LOVO functions for solving least
   squares problems", arXiv:1911.13078, https://arxiv.org/abs/1911.13078. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_13078.ProblemSetup

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# LM-LOVO Algorithm: Cauchy Decrease, Step Acceptance, and Sequence Invariants

Formalization of the Levenberg–Marquardt LOVO (`LM-LOVO`) step analysis, acceptance-loop
termination, level-set invariance, sequence specification, and constructive runner from
Section 2 of Castelani–Lopes–Shirabayashi–Sobral (`arXiv:1911.13078`).

## Main declarations

- **Cauchy step & predicted decrease**: `Papers.arxiv_1911_13078.cauchyStepCoeff`,
  `Papers.arxiv_1911_13078.cauchyDirection`,
  `Papers.arxiv_1911_13078.isMinOn_lovoQuadModel_neg_smul_cauchyStepCoeff`,
  `Papers.arxiv_1911_13078.lovoQuadModel_zero_sub_cauchyDirection_ge`,
  `Papers.arxiv_1911_13078.lovoQuadModel_zero_sub_lovoLMStep_ge`.
- **Uniform damping threshold & Lemma 2.4**:
  `Papers.arxiv_1911_13078.exists_ball_subset_of_isCompact_of_isOpen`,
  `Papers.arxiv_1911_13078.exists_uniform_damping_ratio_ge`,
  `Papers.arxiv_1911_13078.exists_accept_pow_lovoRatio`,
  `Papers.arxiv_1911_13078.combLeastSquaresObj_add_lovoLMStep_lt`,
  `Papers.arxiv_1911_13078.mem_lovoLevelSet_add_lovoLMStep`.
- **Algorithm 1 sequence predicate & runner**:
  `Papers.arxiv_1911_13078.IsLMLOVOSeq`, `Papers.arxiv_1911_13078.IsLMLOVOSeq.lam_ge_min`,
  `Papers.arxiv_1911_13078.IsLMLOVOSeq.mem_lovoLevelSet`,
  `Papers.arxiv_1911_13078.IsLMLOVOSeq.strictAnti_obj`,
  `Papers.arxiv_1911_13078.IsLMLOVOSeq.lamAcc_le_max_of_ge`,
  `Papers.arxiv_1911_13078.lovoLMAcceptExp`,
  `Papers.arxiv_1911_13078.canonicalLMLOVOState`,
  `Papers.arxiv_1911_13078.canonicalLMLOVOSeq`,
  `Papers.arxiv_1911_13078.isLMLOVOSeq_canonicalLMLOVOSeq`.

## Source correspondence

- `clss.tex`:
  - Section 2: Proposition `\ref{pro3}` and equations
    `\eqref{eq:dec-dir-cauchy}`–`\eqref{eq:dec-cauchy}` (`cauchyStepCoeff`,
    `cauchyDirection`, `lovoQuadModel_zero_sub_cauchyDirection_ge`,
    `lovoQuadModel_zero_sub_lovoLMStep_ge`); Lemma `\ref{lem2}` (`exists_accept_pow_lovoRatio`,
    proved via the one-sided bound `2 - O(1 / λ) ≤ lovoRatio` from
    `exists_uniform_damping_ratio_ge` without claiming `ρ → 2`); Algorithm `\ref{alg:LOVO-LMcla}`
    (`IsLMLOVOSeq`, `lovoLMAcceptExp`, `canonicalLMLOVOState`, `canonicalLMLOVOSeq`).

## Formalization Notes

None.
-/

public section

open Filter Matrix Set
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_1911_13078

/-! ### 1. Cauchy Step and Predicted Decrease -/

section CauchyDecrease

variable {n r : ℕ}

/-- Exact Cauchy step size minimizing `t ↦ lovoQuadModel F C x γ ((-t) • g)` over `ℝ`, guarded
by `0` when the denominator `‖J_C(x) g‖² + γ ‖g‖²` vanishes. -/
noncomputable def cauchyStepCoeff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ) : ℝ :=
  let g := WithLp.toLp 2 (lovoLMGrad F C x)
  let den := ‖subsetJacobianCLM F C x g‖ ^ 2 + γ * ‖g‖ ^ 2
  if den = 0 then 0 else ‖g‖ ^ 2 / den

/-- Definitional formula for `cauchyStepCoeff`. -/
theorem cauchyStepCoeff_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    cauchyStepCoeff F C x γ =
      let g := WithLp.toLp 2 (lovoLMGrad F C x)
      let den := ‖subsetJacobianCLM F C x g‖ ^ 2 + γ * ‖g‖ ^ 2
      if den = 0 then 0 else ‖g‖ ^ 2 / den := by rfl

/-- When `lovoLMGrad F C x = 0`, `cauchyStepCoeff F C x γ = 0`. -/
@[simp, grind =]
theorem cauchyStepCoeff_eq_zero_of_grad_eq_zero
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    {C : Finset (Fin r)} {x : EuclideanSpace ℝ (Fin n)} (γ : ℝ)
    (hgrad : lovoLMGrad F C x = 0) : cauchyStepCoeff F C x γ = 0 := by
  rw [cauchyStepCoeff_def]
  have hg : WithLp.toLp 2 (lovoLMGrad F C x) = 0 := by rw [hgrad]; rfl
  simp [hg]

/-- Nonnegativity of `cauchyStepCoeff` whenever `0 ≤ γ`. -/
theorem cauchyStepCoeff_nonneg
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 ≤ cauchyStepCoeff F C x γ := by
  rw [cauchyStepCoeff_def]; dsimp only
  split_ifs
  · exact le_rfl
  · positivity

/-- Simplified formula for `cauchyStepCoeff` when `0 < γ` and `lovoLMGrad F C x ≠ 0`. -/
theorem cauchyStepCoeff_of_pos
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    {C : Finset (Fin r)} {x : EuclideanSpace ℝ (Fin n)} {γ : ℝ} (hγ : 0 < γ)
    (hgrad : lovoLMGrad F C x ≠ 0) :
    cauchyStepCoeff F C x γ =
      ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ ^ 2 /
        (‖subsetJacobianCLM F C x (WithLp.toLp 2 (lovoLMGrad F C x))‖ ^ 2 +
          γ * ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ ^ 2) := by
  rw [cauchyStepCoeff_def]; dsimp only
  have hg : WithLp.toLp 2 (lovoLMGrad F C x) ≠ 0 := fun h ↦ hgrad (congrArg WithLp.ofLp h)
  have hden : 0 < ‖subsetJacobianCLM F C x (WithLp.toLp 2 (lovoLMGrad F C x))‖ ^ 2 +
      γ * ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ ^ 2 := by positivity
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hden.ne'

/-- Positivity of `cauchyStepCoeff` when `0 < γ` and `lovoLMGrad F C x ≠ 0`. -/
theorem cauchyStepCoeff_pos
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    {C : Finset (Fin r)} {x : EuclideanSpace ℝ (Fin n)} {γ : ℝ} (hγ : 0 < γ)
    (hgrad : lovoLMGrad F C x ≠ 0) : 0 < cauchyStepCoeff F C x γ := by
  rw [cauchyStepCoeff_of_pos hγ hgrad]
  have hg : WithLp.toLp 2 (lovoLMGrad F C x) ≠ 0 := fun h ↦ hgrad (congrArg WithLp.ofLp h)
  positivity

/-- Cauchy descent direction `(-cauchyStepCoeff F C x γ) • ∇ f_C(x)`. -/
noncomputable def cauchyDirection
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (-cauchyStepCoeff F C x γ) • WithLp.toLp 2 (lovoLMGrad F C x)

/-- Definitional formula for `cauchyDirection`. -/
theorem cauchyDirection_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    cauchyDirection F C x γ =
      (-cauchyStepCoeff F C x γ) • WithLp.toLp 2 (lovoLMGrad F C x) := by rfl

/-- Coordinate evaluation of `cauchyDirection`. -/
@[simp, grind =]
theorem cauchyDirection_apply
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (j : Fin n) :
    cauchyDirection F C x γ j = (-cauchyStepCoeff F C x γ) * lovoLMGrad F C x j := by rfl

/-- Adjoint identity `⟪F_C(x), J_C(x) d⟫ = ⟪∇ f_C(x), d⟫`. -/
theorem inner_subsetResidualVec_subsetJacobianCLM
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x d : EuclideanSpace ℝ (Fin n)) :
    ⟪WithLp.toLp 2 (subsetResidualVec F C x), subsetJacobianCLM F C x d⟫ =
      ⟪WithLp.toLp 2 (lovoLMGrad F C x), d⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, subsetJacobianCLM_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    dotProduct_comm _ (subsetResidualVec F C x), Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, ← PaperLib.Optimization.lmGrad_def, ← lovoLMGrad_def,
    dotProduct_comm]

/-- Exact second-order expansion `m_{k,C}(d) - m_{k,C}(0) = ⟪g, d⟫ + (‖J_C d‖² + γ ‖d‖²) / 2`. -/
theorem lovoQuadModel_sub_zero_eq
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    lovoQuadModel F C x γ d - lovoQuadModel F C x γ 0 =
      ⟪WithLp.toLp 2 (lovoLMGrad F C x), d⟫ +
        (1 / 2 : ℝ) * (‖subsetJacobianCLM F C x d‖ ^ 2 + γ * ‖d‖ ^ 2) := by
  rw [lovoQuadModel_eq_half_norm_sq, lovoQuadModel_zero, subsetResidualObj_eq_half_norm_sq,
    norm_add_sq_real, inner_subsetResidualVec_subsetJacobianCLM]
  ring

private lemma lovoQuadModel_neg_smul_sub_zero
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) (γ t : ℝ) :
    let g := WithLp.toLp 2 (lovoLMGrad F C x)
    lovoQuadModel F C x γ ((-t) • g) - lovoQuadModel F C x γ 0 =
      -t * ‖g‖ ^ 2 + (1 / 2 : ℝ) * t ^ 2 * (‖subsetJacobianCLM F C x g‖ ^ 2 + γ * ‖g‖ ^ 2) := by
  intro g
  rw [lovoQuadModel_sub_zero_eq, inner_smul_right, real_inner_self_eq_norm_sq,
    map_smul, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, neg_sq]
  ring

/-- Global optimality of `cauchyStepCoeff` along the negative gradient ray. -/
theorem isMinOn_lovoQuadModel_neg_smul_cauchyStepCoeff
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) :
    IsMinOn (fun t : ℝ ↦ lovoQuadModel F C x γ ((-t) • WithLp.toLp 2 (lovoLMGrad F C x)))
      Set.univ (cauchyStepCoeff F C x γ) := by
  intro t _
  set g := WithLp.toLp 2 (lovoLMGrad F C x)
  set den := ‖subsetJacobianCLM F C x g‖ ^ 2 + γ * ‖g‖ ^ 2
  by_cases hgrad : lovoLMGrad F C x = 0
  · have hg0 : g = 0 := by change WithLp.toLp 2 (lovoLMGrad F C x) = 0; rw [hgrad]; rfl
    simp [hg0]
  · have hcoeff : cauchyStepCoeff F C x γ = ‖g‖ ^ 2 / den := cauchyStepCoeff_of_pos hγ hgrad
    have hg_ne : g ≠ 0 := fun h ↦ hgrad (congrArg WithLp.ofLp h)
    have hden_pos : 0 < den := by positivity
    have h1 := lovoQuadModel_neg_smul_sub_zero F C x γ t
    have h2 := lovoQuadModel_neg_smul_sub_zero F C x γ (cauchyStepCoeff F C x γ)
    dsimp only at h1 h2
    have hdiff :
        lovoQuadModel F C x γ ((-t) • g) -
            lovoQuadModel F C x γ ((-cauchyStepCoeff F C x γ) • g) =
          (1 / 2 : ℝ) * den * (t - ‖g‖ ^ 2 / den) ^ 2 := by
      rw [← sub_sub_sub_cancel_right (lovoQuadModel F C x γ ((-t) • g))
        (lovoQuadModel F C x γ ((-cauchyStepCoeff F C x γ) • g)) (lovoQuadModel F C x γ 0),
        h1, h2, hcoeff]
      field_simp [hden_pos.ne']; ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * den * (t - ‖g‖ ^ 2 / den) ^ 2 := by positivity
    rw [← hdiff] at hnn
    exact sub_nonneg.mp hnn

/-- Exact model decrease along `cauchyDirection` when `0 < γ` and `lovoLMGrad F C x ≠ 0`. -/
theorem lovoQuadModel_zero_sub_cauchyDirection_eq
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    {C : Finset (Fin r)} {x : EuclideanSpace ℝ (Fin n)} {γ : ℝ} (hγ : 0 < γ)
    (hgrad : lovoLMGrad F C x ≠ 0) :
    let g := WithLp.toLp 2 (lovoLMGrad F C x)
    lovoQuadModel F C x γ 0 - lovoQuadModel F C x γ (cauchyDirection F C x γ) =
      ‖g‖ ^ 4 / (2 * (‖subsetJacobianCLM F C x g‖ ^ 2 + γ * ‖g‖ ^ 2)) := by
  intro g
  have hg_ne : g ≠ 0 := fun h ↦ hgrad (congrArg WithLp.ofLp h)
  have hden_pos : 0 < ‖subsetJacobianCLM F C x g‖ ^ 2 + γ * ‖g‖ ^ 2 := by positivity
  rw [cauchyDirection_def, ← neg_sub, lovoQuadModel_neg_smul_sub_zero,
    cauchyStepCoeff_of_pos hγ hgrad]
  dsimp only [g]; field_simp [hden_pos.ne']; ring

/-- Cauchy decrease lower bound: for `0 < γ` and `θ ≤ 1`,
`θ * ‖g‖² / (2 * (‖J_C‖² + γ)) ≤ m_{k,C}(0) - m_{k,C}(cauchyDirection F C x γ)`. -/
theorem lovoQuadModel_zero_sub_cauchyDirection_ge
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    {θ : ℝ} (hθ : θ ≤ 1) :
    θ * ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ ^ 2 /
        (2 * (‖subsetJacobianCLM F C x‖ ^ 2 + γ)) ≤
      lovoQuadModel F C x γ 0 - lovoQuadModel F C x γ (cauchyDirection F C x γ) := by
  set g := WithLp.toLp 2 (lovoLMGrad F C x)
  by_cases hgrad : lovoLMGrad F C x = 0
  · have hg0 : g = 0 := by change WithLp.toLp 2 (lovoLMGrad F C x) = 0; rw [hgrad]; rfl
    rw [cauchyDirection_def, cauchyStepCoeff_eq_zero_of_grad_eq_zero γ hgrad, neg_zero, zero_smul]
    change θ * ‖g‖ ^ 2 / _ ≤ _; simp [hg0]
  · have hg_ne : g ≠ 0 := fun h ↦ hgrad (congrArg WithLp.ofLp h)
    have hg_pos : 0 < ‖g‖ ^ 2 := by positivity
    have hop : ‖subsetJacobianCLM F C x g‖ ^ 2 ≤ ‖subsetJacobianCLM F C x‖ ^ 2 * ‖g‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2).trans_eq (by ring)
    have hden_le : ‖subsetJacobianCLM F C x g‖ ^ 2 + γ * ‖g‖ ^ 2 ≤
        (‖subsetJacobianCLM F C x‖ ^ 2 + γ) * ‖g‖ ^ 2 := by linarith
    have hden_pos : 0 < ‖subsetJacobianCLM F C x g‖ ^ 2 + γ * ‖g‖ ^ 2 := by positivity
    have hJ_pos : 0 < 2 * (‖subsetJacobianCLM F C x‖ ^ 2 + γ) := by positivity
    have h1 : ‖g‖ ^ 2 / (2 * (‖subsetJacobianCLM F C x‖ ^ 2 + γ)) ≤
        ‖g‖ ^ 4 / (2 * (‖subsetJacobianCLM F C x g‖ ^ 2 + γ * ‖g‖ ^ 2)) := by
      rw [div_le_div_iff₀ hJ_pos (mul_pos two_pos hden_pos)]
      calc ‖g‖ ^ 2 * (2 * (‖subsetJacobianCLM F C x g‖ ^ 2 + γ * ‖g‖ ^ 2))
          ≤ ‖g‖ ^ 2 * (2 * ((‖subsetJacobianCLM F C x‖ ^ 2 + γ) * ‖g‖ ^ 2)) := by gcongr
        _ = ‖g‖ ^ 4 * (2 * (‖subsetJacobianCLM F C x‖ ^ 2 + γ)) := by ring
    have hθ_le : θ * ‖g‖ ^ 2 / (2 * (‖subsetJacobianCLM F C x‖ ^ 2 + γ)) ≤
        1 * ‖g‖ ^ 2 / (2 * (‖subsetJacobianCLM F C x‖ ^ 2 + γ)) := by gcongr
    rw [one_mul] at hθ_le
    rw [lovoQuadModel_zero_sub_cauchyDirection_eq hγ hgrad]
    exact hθ_le.trans h1

/-- Predicted decrease lower bound for `lovoLMStep`: for `0 < γ` and `θ ≤ 1`,
`θ * ‖g‖² / (2 * (‖J_C‖² + γ)) ≤ m_{k,C}(0) - m_{k,C}(lovoLMStep F C x γ)`. -/
theorem lovoQuadModel_zero_sub_lovoLMStep_ge
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    (C : Finset (Fin r)) (x : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    {θ : ℝ} (hθ : θ ≤ 1) :
    θ * ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ ^ 2 /
        (2 * (‖subsetJacobianCLM F C x‖ ^ 2 + γ)) ≤
      lovoQuadModel F C x γ 0 - lovoQuadModel F C x γ (lovoLMStep F C x γ) := by
  have hmin := lovoQuadModel_lovoLMStep_le F C x hγ (cauchyDirection F C x γ)
  have hC := lovoQuadModel_zero_sub_cauchyDirection_ge F C x hγ hθ
  linarith

end CauchyDecrease

/-! ### 2. Ball Margin, Uniform Damping Threshold, and Step Acceptance -/

section DampingThreshold

variable {n r : ℕ}

/-- Any compact set `K` contained in an open set `U` has a uniform open-ball margin `δ > 0`. -/
theorem exists_ball_subset_of_isCompact_of_isOpen
    {E : Type*} [PseudoMetricSpace E] {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, Metric.ball x δ ⊆ U := by
  obtain ⟨δ, hδ_pos, hthick⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨δ, hδ_pos, fun x hx y hy ↦ hthick ?_⟩
  rw [Metric.mem_thickening_iff_exists_edist_lt]
  refine ⟨x, hx, ?_⟩
  rw [Metric.mem_ball] at hy
  rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ_pos]

/-- Uniform damping threshold on the level set `C(x₀)` under `HasLipschitzGradLevelSet`: given
`η > 0`, there exists `lamThresh > 0` such that whenever `x ∈ C(x₀)`, `C ∈ I_{min}(x)`,
`lam ≥ lamThresh`, `η ≤ ‖∇ f_C(x)‖`, and `μ < 1`, we have `μ ≤ lovoRatio F p C x (lam * ‖g‖²)`.
The proof establishes the one-sided bound `1 ≤ lovoRatio`, avoiding assuming `lovoRatio → 2`. -/
theorem exists_uniform_damping_ratio_ge
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hLip : HasLipschitzGradLevelSet F p x₀)
    (hp : p ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ lamThresh : ℝ, 0 < lamThresh ∧
      ∀ ⦃x : EuclideanSpace ℝ (Fin n)⦄ ⦃C : Finset (Fin r)⦄ ⦃lam μ : ℝ⦄,
        x ∈ Optimization.lovoLevelSet (residualSq F) p x₀ →
        C ∈ minimalSubsetFamily F p x →
        lamThresh ≤ lam →
        η ≤ ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ →
        μ < 1 →
        μ ≤ lovoRatio F p C x (lam * ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ ^ 2) := by
  have hC1 : ContDiff ℝ 1 F := (hasLipschitzGradLevelSet_iff F p x₀).mp hLip |>.1
  have hbdd : Bornology.IsBounded (Optimization.lovoLevelSet (residualSq F) p x₀) :=
    (hasLipschitzGradLevelSet_iff F p x₀).mp hLip |>.2.1
  have hcomp := isCompact_lovoLeastSquaresLevelSet hC1.continuous hbdd
  obtain ⟨M, hM_nn, hM⟩ := exists_jacobian_norm_bound_on_levelSet hLip
  obtain ⟨U, hU_open, hU_sub, L, hL_pos, hL⟩ := exists_uniform_lipschitz_grad_on_levelSet hLip
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_ball_subset_of_isCompact_of_isOpen hcomp hU_open hU_sub
  let lamThresh : ℝ := max (1 / (δ * η) + 1) (max 1 (L * (M ^ 2 / η ^ 4 + 1 / η ^ 2)))
  have hlamThresh_ge1 : 1 ≤ lamThresh := le_trans (le_max_left _ _) (le_max_right _ _)
  refine ⟨lamThresh, lt_of_lt_of_le zero_lt_one hlamThresh_ge1, ?_⟩
  intro x C lam μ hx hC hlam hηg hμ
  set g := WithLp.toLp 2 (lovoLMGrad F C x)
  set γ := lam * ‖g‖ ^ 2
  set d := lovoLMStep F C x γ
  have h1_le_lam : 1 ≤ lam := hlamThresh_ge1.trans hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one h1_le_lam
  have hg_pos : 0 < ‖g‖ := lt_of_lt_of_le hη hηg
  have hgrad : lovoLMGrad F C x ≠ 0 := fun h0 ↦ by
    have hg0 : g = 0 := by change WithLp.toLp 2 (lovoLMGrad F C x) = 0; rw [h0]; rfl
    simp [hg0] at hg_pos
  have hγ_pos : 0 < γ := by positivity
  have hd_norm : ‖d‖ ≤ 1 / (lam * ‖g‖) := by
    calc ‖d‖ ≤ ‖g‖ / γ := norm_lovoLMStep_le F C x hγ_pos
      _ = 1 / (lam * ‖g‖) := by dsimp [γ]; field_simp [hlam_pos.ne', hg_pos.ne']
  have hinv_lt_δ : 1 / (lam * ‖g‖) < δ := by
    have hlt_lam : 1 / (δ * η) < lam := by linarith [le_trans (le_max_left _ _) hlam]
    have h1 : 1 < lam * (δ * η) := (div_lt_iff₀ (mul_pos hδ_pos hη)).mp hlt_lam
    have h2 : 1 < δ * (lam * ‖g‖) :=
      (by linarith : 1 < δ * (lam * η)).trans_le (by gcongr)
    exact (div_lt_iff₀ (mul_pos hlam_pos hg_pos)).mpr (by linarith)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • d ∈ U := fun t ht ↦ by
    refine hδ x hx ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    calc t * ‖d‖ ≤ 1 * ‖d‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ = ‖d‖ := one_mul _
      _ ≤ 1 / (lam * ‖g‖) := hd_norm
      _ < δ := hinv_lt_δ
  have hC_mem := (mem_minimalSubsetFamily_iff F).mp hC
  have hdiff : ∀ z ∈ U, DifferentiableAt ℝ (subsetResidualObj F C) z := fun z _ ↦
    (hasGradientAt_subsetResidualObj (hC1.differentiable one_ne_zero z) C).differentiableAt
  have hdesc := Optimization.descent_lemma_of_gradient_lipschitzOn_segment
    zero_le_one hseg hdiff (hL C hC_mem.1)
  rw [one_smul, one_mul, one_pow, mul_one, gradient_subsetResidualObj
    (hC1.differentiable one_ne_zero x) C] at hdesc
  set Δm := lovoQuadModel F C x γ 0 - lovoQuadModel F C x γ d
  have hΔm_pos : 0 < Δm := lovoQuadModel_zero_sub_lovoLMStep_pos F C x hγ_pos hgrad
  have hinner : ⟪g, d⟫ = -(2 * Δm) := by
    have hneg := neg_inner_lovoLMGrad_lovoLMStep_eq F C x hγ_pos
    have hqm := lovoQuadModel_zero_sub_lovoLMStep F C x hγ_pos
    dsimp [Δm, d, g]; linarith
  have hfmin_le := combLeastSquaresObj_le_subsetResidualObj F hp hC_mem.1 (x + d)
  have hactual : 2 * Δm - (L / 2) * ‖d‖ ^ 2 ≤
      combLeastSquaresObj F p x - combLeastSquaresObj F p (x + d) := by
    have hf0 : combLeastSquaresObj F p x = subsetResidualObj F C x := hC_mem.2
    linarith
  have hratio_ge : 2 - ((L / 2) * ‖d‖ ^ 2) / Δm ≤ lovoRatio F p C x γ := by
    rw [lovoRatio_def]
    calc 2 - ((L / 2) * ‖d‖ ^ 2) / Δm
        = (2 * Δm - (L / 2) * ‖d‖ ^ 2) / Δm := by field_simp [hΔm_pos.ne']
      _ ≤ (combLeastSquaresObj F p x - combLeastSquaresObj F p (x + d)) / Δm :=
          div_le_div_of_nonneg_right hactual hΔm_pos.le
  have hΔm_ge : ‖g‖ ^ 2 / (2 * (M ^ 2 + γ)) ≤ Δm := by
    have hC_ge := lovoQuadModel_zero_sub_lovoLMStep_ge F C x hγ_pos (θ := 1) le_rfl
    rw [one_mul] at hC_ge
    have hJM : ‖subsetJacobianCLM F C x‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hM x hx C) 2
    exact (by gcongr : ‖g‖ ^ 2 / (2 * (M ^ 2 + γ)) ≤
      ‖g‖ ^ 2 / (2 * (‖subsetJacobianCLM F C x‖ ^ 2 + γ))).trans hC_ge
  have hd_sq : ‖d‖ ^ 2 ≤ 1 / (lam ^ 2 * ‖g‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) hd_norm 2).trans_eq (by ring)
  have herr_step : ((L / 2) * ‖d‖ ^ 2) / Δm ≤
      ((L / 2) * (1 / (lam ^ 2 * ‖g‖ ^ 2))) / (‖g‖ ^ 2 / (2 * (M ^ 2 + γ))) :=
    div_le_div₀ (by positivity) (by gcongr) (by positivity) hΔm_ge
  have herr_eq :
      ((L / 2) * (1 / (lam ^ 2 * ‖g‖ ^ 2))) / (‖g‖ ^ 2 / (2 * (M ^ 2 + γ))) =
        L * (M ^ 2 / (lam ^ 2 * ‖g‖ ^ 4) + 1 / (lam * ‖g‖ ^ 2)) := by
    dsimp [γ]; field_simp [hlam_pos.ne', hg_pos.ne']
  have hlam_sq : lam ≤ lam ^ 2 := by nlinarith
  have hη_sq : η ^ 2 ≤ ‖g‖ ^ 2 := pow_le_pow_left₀ hη.le hηg 2
  have hη_four : η ^ 4 ≤ ‖g‖ ^ 4 := pow_le_pow_left₀ hη.le hηg 4
  have hthresh_L : L * (M ^ 2 / η ^ 4 + 1 / η ^ 2) ≤ lam :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlam)
  have herr_le : ((L / 2) * ‖d‖ ^ 2) / Δm ≤ 1 := by
    calc ((L / 2) * ‖d‖ ^ 2) / Δm
        ≤ L * (M ^ 2 / (lam ^ 2 * ‖g‖ ^ 4) + 1 / (lam * ‖g‖ ^ 2)) := herr_eq ▸ herr_step
      _ ≤ L * (M ^ 2 / (lam * η ^ 4) + 1 / (lam * η ^ 2)) := by gcongr
      _ = L * (M ^ 2 / η ^ 4 + 1 / η ^ 2) / lam := by field_simp [hlam_pos.ne', hη.ne']
      _ ≤ lam / lam := by gcongr
      _ = 1 := div_self hlam_pos.ne'
  linarith

/-- Finite termination of the inner damping loop: at any non-stationary `x ∈ C(x₀)` and
`C ∈ I_{min}(x)`, some `lamBar`-power scaling yields `μ ≤ lovoRatio`. -/
theorem exists_accept_pow_lovoRatio
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x₀ x : EuclideanSpace ℝ (Fin n)} (hLip : HasLipschitzGradLevelSet F p x₀)
    (hp : p ≤ r) (hx : x ∈ Optimization.lovoLevelSet (residualSq F) p x₀)
    {C : Finset (Fin r)} (hC : C ∈ minimalSubsetFamily F p x)
    (hgrad : lovoLMGrad F C x ≠ 0) {lam lamBar μ : ℝ}
    (hlam : 0 < lam) (hlamBar : 1 < lamBar) (hμ : μ < 1) :
    ∃ m : ℕ,
      μ ≤ lovoRatio F p C x (lamBar ^ m * lam * ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ ^ 2) := by
  set g := WithLp.toLp 2 (lovoLMGrad F C x)
  have hg_ne : g ≠ 0 := fun h ↦ hgrad (congrArg WithLp.ofLp h)
  have hη : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  obtain ⟨lamThresh, _, hThresh⟩ := exists_uniform_damping_ratio_ge hLip hp hη
  have hpow := tendsto_pow_atTop_atTop_of_one_lt hlamBar
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((tendsto_atTop.mp hpow) (lamThresh / lam))
  exact ⟨m, hThresh hx hC ((div_le_iff₀ hlam).mp (hm m le_rfl)) le_rfl hμ⟩

/-- Quantitative sufficient-decrease inequality: `μ ≤ lovoRatio` yields
`μ * (m(0) - m(d)) ≤ f_{min}(x) - f_{min}(x + d)`. -/
theorem combLeastSquaresObj_sub_add_lovoLMStep_ge
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    {p : ℕ} {C : Finset (Fin r)} {x : EuclideanSpace ℝ (Fin n)} {γ μ : ℝ}
    (hγ : 0 < γ) (hgrad : lovoLMGrad F C x ≠ 0) (hρ : μ ≤ lovoRatio F p C x γ) :
    μ * (lovoQuadModel F C x γ 0 - lovoQuadModel F C x γ (lovoLMStep F C x γ)) ≤
      combLeastSquaresObj F p x - combLeastSquaresObj F p (x + lovoLMStep F C x γ) := by
  have hΔm := lovoQuadModel_zero_sub_lovoLMStep_pos F C x hγ hgrad
  rw [lovoRatio_def] at hρ
  exact (le_div_iff₀ hΔm).mp hρ

/-- Strict objective decrease for an accepted LM-LOVO step (`0 < μ`, `μ ≤ lovoRatio`). -/
theorem combLeastSquaresObj_add_lovoLMStep_lt
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r))
    {p : ℕ} {C : Finset (Fin r)} {x : EuclideanSpace ℝ (Fin n)} {γ μ : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hgrad : lovoLMGrad F C x ≠ 0)
    (hρ : μ ≤ lovoRatio F p C x γ) :
    combLeastSquaresObj F p (x + lovoLMStep F C x γ) < combLeastSquaresObj F p x := by
  have hΔm := lovoQuadModel_zero_sub_lovoLMStep_pos F C x hγ hgrad
  have hsub := combLeastSquaresObj_sub_add_lovoLMStep_ge F hγ hgrad hρ
  have hpos : 0 < μ * (lovoQuadModel F C x γ 0 - lovoQuadModel F C x γ (lovoLMStep F C x γ)) :=
    mul_pos hμ hΔm
  linarith

/-- Level-set invariance for an accepted LM-LOVO step. -/
theorem mem_lovoLevelSet_add_lovoLMStep
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)}
    {p : ℕ} {C : Finset (Fin r)} {x₀ x : EuclideanSpace ℝ (Fin n)} {γ μ : ℝ}
    (hx : x ∈ Optimization.lovoLevelSet (residualSq F) p x₀)
    (hμ : 0 < μ) (hγ : 0 < γ) (hgrad : lovoLMGrad F C x ≠ 0)
    (hρ : μ ≤ lovoRatio F p C x γ) :
    x + lovoLMStep F C x γ ∈ Optimization.lovoLevelSet (residualSq F) p x₀ := by
  rw [Optimization.mem_lovoLevelSet_iff] at hx ⊢
  rw [← combLeastSquaresObj_def] at hx ⊢
  exact (combLeastSquaresObj_add_lovoLMStep_lt F hμ hγ hgrad hρ).le.trans hx

end DampingThreshold

/-! ### 3. LM-LOVO Sequence Specification and Constructive Runner -/

section AlgorithmSequence

variable {n r : ℕ}

/-- Specification of an infinite iterate sequence `(x, idx, lam, accExp)` generated by the
damped Levenberg–Marquardt LOVO method starting at `x₀` with damping floor `lamMin`, growth
factor `lamBar`, acceptance threshold `μ`, and gradient tolerance `eps`. -/
def IsLMLOVOSeq (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) (p : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamMin lamBar μ eps : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (idx : ℕ → Finset (Fin r))
    (lam : ℕ → ℝ) (accExp : ℕ → ℕ) : Prop :=
  x 0 = x₀ ∧ 0 < lamMin ∧ 0 < lam 0 ∧ 1 < lamBar ∧ 0 < μ ∧ μ < 1 ∧ 0 ≤ eps ∧ p ≤ r ∧
  ∀ k : ℕ,
    let g := WithLp.toLp 2 (lovoLMGrad F (idx k) (x k))
    let lamAcc := lamBar ^ accExp k * lam k
    let gamma := lamAcc * ‖g‖ ^ 2
    idx k ∈ minimalSubsetFamily F p (x k) ∧
    lovoLMGrad F (idx k) (x k) ≠ 0 ∧
    eps ≤ ‖g‖ ∧
    μ ≤ lovoRatio F p (idx k) (x k) gamma ∧
    (∀ m : ℕ, m < accExp k → lovoRatio F p (idx k) (x k) (lamBar ^ m * lam k * ‖g‖ ^ 2) < μ) ∧
    max lamMin (lamAcc / lamBar) ≤ lam (k + 1) ∧
    lam (k + 1) ≤ lamAcc ∧
    x (k + 1) = x k + lovoLMStep F (idx k) (x k) gamma

/-- Definitional unfolding of `IsLMLOVOSeq`. -/
theorem isLMLOVOSeq_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) (p : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamMin lamBar μ eps : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (idx : ℕ → Finset (Fin r))
    (lam : ℕ → ℝ) (accExp : ℕ → ℕ) :
    IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp =
      (x 0 = x₀ ∧ 0 < lamMin ∧ 0 < lam 0 ∧ 1 < lamBar ∧ 0 < μ ∧ μ < 1 ∧ 0 ≤ eps ∧ p ≤ r ∧
      ∀ k : ℕ,
        let g := WithLp.toLp 2 (lovoLMGrad F (idx k) (x k))
        let lamAcc := lamBar ^ accExp k * lam k
        let gamma := lamAcc * ‖g‖ ^ 2
        idx k ∈ minimalSubsetFamily F p (x k) ∧
        lovoLMGrad F (idx k) (x k) ≠ 0 ∧ eps ≤ ‖g‖ ∧
        μ ≤ lovoRatio F p (idx k) (x k) gamma ∧
        (∀ m : ℕ, m < accExp k →
          lovoRatio F p (idx k) (x k) (lamBar ^ m * lam k * ‖g‖ ^ 2) < μ) ∧
        max lamMin (lamAcc / lamBar) ≤ lam (k + 1) ∧ lam (k + 1) ≤ lamAcc ∧
        x (k + 1) = x k + lovoLMStep F (idx k) (x k) gamma) := by rfl

/-- Characterization of `IsLMLOVOSeq`. -/
theorem isLMLOVOSeq_iff (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) (p : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamMin lamBar μ eps : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (idx : ℕ → Finset (Fin r))
    (lam : ℕ → ℝ) (accExp : ℕ → ℕ) :
    IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp ↔
      x 0 = x₀ ∧ 0 < lamMin ∧ 0 < lam 0 ∧ 1 < lamBar ∧ 0 < μ ∧ μ < 1 ∧ 0 ≤ eps ∧ p ≤ r ∧
      ∀ k : ℕ,
        idx k ∈ minimalSubsetFamily F p (x k) ∧
        lovoLMGrad F (idx k) (x k) ≠ 0 ∧
        eps ≤ ‖WithLp.toLp 2 (lovoLMGrad F (idx k) (x k))‖ ∧
        μ ≤ lovoRatio F p (idx k) (x k)
          (lamBar ^ accExp k * lam k * ‖WithLp.toLp 2 (lovoLMGrad F (idx k) (x k))‖ ^ 2) ∧
        (∀ m : ℕ, m < accExp k →
          lovoRatio F p (idx k) (x k)
            (lamBar ^ m * lam k * ‖WithLp.toLp 2 (lovoLMGrad F (idx k) (x k))‖ ^ 2) < μ) ∧
        max lamMin ((lamBar ^ accExp k * lam k) / lamBar) ≤ lam (k + 1) ∧
        lam (k + 1) ≤ lamBar ^ accExp k * lam k ∧
        x (k + 1) = x k + lovoLMStep F (idx k) (x k)
          (lamBar ^ accExp k * lam k * ‖WithLp.toLp 2 (lovoLMGrad F (idx k) (x k))‖ ^ 2) := by
  rfl

namespace IsLMLOVOSeq

variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
  {x₀ : EuclideanSpace ℝ (Fin n)} {lamMin lamBar μ eps : ℝ}
  {x : ℕ → EuclideanSpace ℝ (Fin n)} {idx : ℕ → Finset (Fin r)}
  {lam : ℕ → ℝ} {accExp : ℕ → ℕ}

/-- Initial iterate equals `x₀`. -/
theorem x_zero (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) :
    x 0 = x₀ := h.1

/-- Damping floor `lamMin` is strictly positive. -/
theorem lamMin_pos (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) :
    0 < lamMin := h.2.1

/-- Initial damping parameter `lam 0` is strictly positive. -/
theorem lam_zero_pos (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) :
    0 < lam 0 := h.2.2.1

/-- Damping growth factor `lamBar` satisfies `1 < lamBar`. -/
theorem one_lt_lamBar (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) :
    1 < lamBar := h.2.2.2.1

/-- Acceptance ratio threshold `μ` is strictly positive. -/
theorem mu_pos (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) :
    0 < μ := h.2.2.2.2.1

/-- Acceptance ratio threshold `μ` is strictly less than `1`. -/
theorem mu_lt_one (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) :
    μ < 1 := h.2.2.2.2.2.1

/-- Gradient stopping tolerance `eps` is nonnegative. -/
theorem eps_nonneg (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) :
    0 ≤ eps := h.2.2.2.2.2.2.1

/-- Trusted-point count satisfies `p ≤ r`. -/
theorem p_le (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) :
    p ≤ r := h.2.2.2.2.2.2.2.1

/-- Selected subset `idx k` belongs to the minimal active subset family at `x k`. -/
theorem idx_mem (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) (k : ℕ) :
    idx k ∈ minimalSubsetFamily F p (x k) := (h.2.2.2.2.2.2.2.2 k).1

/-- Active subset gradient `lovoLMGrad F (idx k) (x k)` is nonzero at every iteration `k`. -/
theorem grad_ne_zero (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) (k : ℕ) :
    lovoLMGrad F (idx k) (x k) ≠ 0 := (h.2.2.2.2.2.2.2.2 k).2.1

/-- Active subset gradient norm stays at least `eps` at every iteration `k`. -/
theorem eps_le_norm_grad (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) (k : ℕ) :
    eps ≤ ‖WithLp.toLp 2 (lovoLMGrad F (idx k) (x k))‖ := (h.2.2.2.2.2.2.2.2 k).2.2.1

/-- Accepted inner-loop damping achieves `μ ≤ lovoRatio` at iteration `k`. -/
theorem mu_le_ratio (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) (k : ℕ) :
    μ ≤ lovoRatio F p (idx k) (x k)
      (lamBar ^ accExp k * lam k * ‖WithLp.toLp 2 (lovoLMGrad F (idx k) (x k))‖ ^ 2) :=
  (h.2.2.2.2.2.2.2.2 k).2.2.2.1

/-- Minimality of `accExp k`: every smaller inner-loop exponent fails `μ ≤ lovoRatio`. -/
theorem ratio_lt_mu_of_lt (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) (k : ℕ) :
    ∀ m : ℕ, m < accExp k →
      lovoRatio F p (idx k) (x k)
        (lamBar ^ m * lam k * ‖WithLp.toLp 2 (lovoLMGrad F (idx k) (x k))‖ ^ 2) < μ :=
  (h.2.2.2.2.2.2.2.2 k).2.2.2.2.1

/-- Lower update bound `max lamMin (lamAcc / lamBar) ≤ lam (k + 1)`. -/
theorem max_le_lam_succ (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) (k : ℕ) :
    max lamMin ((lamBar ^ accExp k * lam k) / lamBar) ≤ lam (k + 1) :=
  (h.2.2.2.2.2.2.2.2 k).2.2.2.2.2.1

/-- Upper update bound `lam (k + 1) ≤ lamAcc`. -/
theorem lam_succ_le (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) (k : ℕ) :
    lam (k + 1) ≤ lamBar ^ accExp k * lam k :=
  (h.2.2.2.2.2.2.2.2 k).2.2.2.2.2.2.1

/-- Iterate update `x (k + 1) = x k + lovoLMStep F (idx k) (x k) (lamAcc * ‖g‖²)`. -/
theorem x_succ_eq (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) (k : ℕ) :
    x (k + 1) = x k + lovoLMStep F (idx k) (x k)
      (lamBar ^ accExp k * lam k * ‖WithLp.toLp 2 (lovoLMGrad F (idx k) (x k))‖ ^ 2) :=
  (h.2.2.2.2.2.2.2.2 k).2.2.2.2.2.2.2

/-- Lower bound `lamMin ≤ lam (k + 1)` for every post-initial iterate. -/
theorem lam_succ_ge_min (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) (k : ℕ) :
    lamMin ≤ lam (k + 1) :=
  (le_max_left _ _).trans (h.max_le_lam_succ k)

/-- Lower bound `lamMin ≤ lam k` for every `0 < k`. -/
theorem lam_ge_min (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp)
    {k : ℕ} (hk : 0 < k) : lamMin ≤ lam k := by
  cases k with
  | zero => exact (Nat.not_lt_zero 0 hk).elim
  | succ m => exact h.lam_succ_ge_min m

/-- Uniform lower bound `min (lam 0) lamMin ≤ lam k` for every `k : ℕ`. -/
theorem min_lam_le (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) (k : ℕ) :
    min (lam 0) lamMin ≤ lam k := by
  cases k with
  | zero => exact min_le_left _ _
  | succ m => exact (min_le_right _ _).trans (h.lam_succ_ge_min m)

/-- Strict positivity `0 < lam k` for every `k : ℕ`. -/
theorem lam_pos (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) (k : ℕ) :
    0 < lam k :=
  lt_of_lt_of_le (lt_min h.lam_zero_pos h.lamMin_pos) (h.min_lam_le k)

/-- Strict monotonicity of the LOVO objective `f_{min}(x_k)` along `IsLMLOVOSeq`. -/
theorem strictAnti_obj (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) :
    StrictAnti (fun k ↦ combLeastSquaresObj F p (x k)) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  rw [h.x_succ_eq k]
  have hg_ne : WithLp.toLp 2 (lovoLMGrad F (idx k) (x k)) ≠ 0 := fun h0 ↦
    h.grad_ne_zero k (congrArg WithLp.ofLp h0)
  have hγ_pos : 0 < lamBar ^ accExp k * lam k *
      ‖WithLp.toLp 2 (lovoLMGrad F (idx k) (x k))‖ ^ 2 := by
    have hlamk := h.lam_pos k; have hlamBar := h.one_lt_lamBar; positivity
  exact combLeastSquaresObj_add_lovoLMStep_lt F h.mu_pos hγ_pos (h.grad_ne_zero k)
    (h.mu_le_ratio k)

/-- Non-increasing monotonicity of the LOVO objective along `IsLMLOVOSeq`. -/
theorem antitone_obj (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) :
    Antitone (fun k ↦ combLeastSquaresObj F p (x k)) :=
  h.strictAnti_obj.antitone

/-- Level-set invariance: every iterate `x k` remains in `C(x₀)`. -/
theorem mem_lovoLevelSet (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp) (k : ℕ) :
    x k ∈ Optimization.lovoLevelSet (residualSq F) p x₀ := by
  rw [Optimization.mem_lovoLevelSet_iff, ← combLeastSquaresObj_def, ← combLeastSquaresObj_def,
    ← h.x_zero]
  exact h.antitone_obj (Nat.zero_le k)

/-- Explicit uniform upper bound on accepted damping parameters over an interval `[k₀, k₁]`
given a threshold `lamThresh` where `μ ≤ lovoRatio` holds whenever `eps' ≤ ‖g_k‖`. -/
theorem lamAcc_le_max_of_thresh
    (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp)
    {eps' lamThresh : ℝ}
    (hThresh : ∀ ⦃k : ℕ⦄ ⦃lamTrial : ℝ⦄, lamThresh ≤ lamTrial →
      eps' ≤ ‖WithLp.toLp 2 (lovoLMGrad F (idx k) (x k))‖ →
      μ ≤ lovoRatio F p (idx k) (x k)
        (lamTrial * ‖WithLp.toLp 2 (lovoLMGrad F (idx k) (x k))‖ ^ 2))
    {k₀ k₁ : ℕ}
    (hge : ∀ k ∈ Icc k₀ k₁, eps' ≤ ‖WithLp.toLp 2 (lovoLMGrad F (idx k) (x k))‖) :
    ∀ k ∈ Icc k₀ k₁,
      lam k ≤ max (lam k₀) (lamBar * lamThresh) ∧
        lamBar ^ accExp k * lam k ≤ max (lam k₀) (lamBar * lamThresh) := by
  have hstep : ∀ k, eps' ≤ ‖WithLp.toLp 2 (lovoLMGrad F (idx k) (x k))‖ →
      lamBar ^ accExp k * lam k ≤ max (lam k) (lamBar * lamThresh) := fun k hk ↦ by
    rcases Nat.eq_zero_or_pos (accExp k) with hm0 | hmpos
    · simp only [hm0, pow_zero, one_mul]; exact le_max_left _ _
    · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
      have hlt : lovoRatio F p (idx k) (x k)
          (lamBar ^ m * lam k * ‖WithLp.toLp 2 (lovoLMGrad F (idx k) (x k))‖ ^ 2) < μ :=
        h.ratio_lt_mu_of_lt k m (by rw [hm_eq]; exact Nat.lt_succ_self m)
      have hlt_thresh : lamBar ^ m * lam k < lamThresh := by
        by_contra hnot; exact hlt.not_ge (hThresh (not_lt.mp hnot) hk)
      have hacc : lamBar ^ accExp k * lam k ≤ lamBar * lamThresh := by
        rw [hm_eq, pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left hlt_thresh.le (by linarith [h.one_lt_lamBar])
      exact hacc.trans (le_max_right _ _)
  have hind : ∀ d : ℕ, k₀ + d ≤ k₁ →
      lam (k₀ + d) ≤ max (lam k₀) (lamBar * lamThresh) ∧
        lamBar ^ accExp (k₀ + d) * lam (k₀ + d) ≤ max (lam k₀) (lamBar * lamThresh) := by
    intro d hd
    induction d with
    | zero =>
      rw [Nat.add_zero]
      have h0 : lam k₀ ≤ max (lam k₀) (lamBar * lamThresh) := le_max_left _ _
      exact ⟨h0, (hstep k₀ (hge k₀ ⟨le_rfl, hd⟩)).trans (max_le h0 (le_max_right _ _))⟩
    | succ d ih =>
      have hprev := ih (Nat.le_of_succ_le hd)
      have hlam_succ : lam (k₀ + d + 1) ≤ max (lam k₀) (lamBar * lamThresh) :=
        (h.lam_succ_le (k₀ + d)).trans hprev.2
      have hacc_succ := (hstep (k₀ + (d + 1)) (hge _ ⟨Nat.le_add_right _ _, hd⟩)).trans
        (max_le hlam_succ (le_max_right _ _))
      exact ⟨hlam_succ, hacc_succ⟩
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk.1
  exact hind d hk.2

/-- Uniform boundedness of `lamAcc` over `[k₀, k₁]` whenever `eps' ≤ ‖g_k‖` on `[k₀, k₁]`. -/
theorem lamAcc_le_max_of_ge
    (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp)
    (hLip : HasLipschitzGradLevelSet F p x₀) {eps' : ℝ} (heps' : 0 < eps') (k₀ : ℕ) :
    ∃ lamMax : ℝ, 0 < lamMax ∧
      ∀ k₁ : ℕ,
        (∀ k ∈ Icc k₀ k₁, eps' ≤ ‖WithLp.toLp 2 (lovoLMGrad F (idx k) (x k))‖) →
        ∀ k ∈ Icc k₀ k₁, lamBar ^ accExp k * lam k ≤ lamMax := by
  obtain ⟨lamThresh, _, hThresh⟩ := exists_uniform_damping_ratio_ge hLip h.p_le heps'
  refine ⟨max (lam k₀) (lamBar * lamThresh),
    lt_of_lt_of_le (h.lam_pos k₀) (le_max_left _ _), fun k₁ hge k hk ↦ ?_⟩
  exact (h.lamAcc_le_max_of_thresh (fun k lamTrial hlam hk ↦
    hThresh (h.mem_lovoLevelSet k) (h.idx_mem k) hlam hk h.mu_lt_one) hge k hk).2

/-- Tail version of `lamAcc_le_max_of_ge`: whenever `eps' ≤ ‖g_k‖` for all `k ≥ k₀`, `lamAcc`
stays uniformly bounded on `k ≥ k₀`. -/
theorem lamAcc_le_max_of_ge_Ici
    (h : IsLMLOVOSeq F p x₀ lamMin lamBar μ eps x idx lam accExp)
    (hLip : HasLipschitzGradLevelSet F p x₀) {eps' : ℝ} (heps' : 0 < eps') {k₀ : ℕ}
    (hge : ∀ k : ℕ, k₀ ≤ k → eps' ≤ ‖WithLp.toLp 2 (lovoLMGrad F (idx k) (x k))‖) :
    ∃ lamMax : ℝ, 0 < lamMax ∧ ∀ k : ℕ, k₀ ≤ k → lamBar ^ accExp k * lam k ≤ lamMax := by
  obtain ⟨lamMax, hpos, hbd⟩ := h.lamAcc_le_max_of_ge hLip heps' k₀
  exact ⟨lamMax, hpos, fun k hk ↦ hbd k (fun j hj ↦ hge j hj.1) k ⟨hk, le_rfl⟩⟩

end IsLMLOVOSeq

/-- Least inner-loop exponent `m` achieving `μ ≤ lovoRatio` under `lamBar`-scaling, evaluated
via `Nat.find` (guarded by `0` when no such exponent exists). -/
noncomputable def lovoLMAcceptExp
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) (p : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (C : Finset (Fin r)) (lam lamBar μ : ℝ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ,
      μ ≤ lovoRatio F p C x (lamBar ^ m * lam * ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ ^ 2)
    then Nat.find h else 0

/-- Acceptance property of `lovoLMAcceptExp` from existence of an accepted exponent. -/
theorem lovoLMAcceptExp_spec_of_exists
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} {C : Finset (Fin r)} {lam lamBar μ : ℝ}
    (h : ∃ m : ℕ,
      μ ≤ lovoRatio F p C x (lamBar ^ m * lam * ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ ^ 2)) :
    μ ≤ lovoRatio F p C x
      (lamBar ^ lovoLMAcceptExp F p x C lam lamBar μ * lam *
        ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ ^ 2) := by
  rw [lovoLMAcceptExp]
  split_ifs with hex
  · exact Nat.find_spec hex
  · exact absurd h hex

/-- Acceptance property of `lovoLMAcceptExp` at any non-stationary iterate in `C(x₀)`. -/
theorem lovoLMAcceptExp_spec
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x₀ x : EuclideanSpace ℝ (Fin n)} (hLip : HasLipschitzGradLevelSet F p x₀)
    (hp : p ≤ r) (hx : x ∈ Optimization.lovoLevelSet (residualSq F) p x₀)
    {C : Finset (Fin r)} (hC : C ∈ minimalSubsetFamily F p x)
    (hgrad : lovoLMGrad F C x ≠ 0) {lam lamBar μ : ℝ}
    (hlam : 0 < lam) (hlamBar : 1 < lamBar) (hμ : μ < 1) :
    μ ≤ lovoRatio F p C x
      (lamBar ^ lovoLMAcceptExp F p x C lam lamBar μ * lam *
        ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ ^ 2) :=
  lovoLMAcceptExp_spec_of_exists
    (exists_accept_pow_lovoRatio hLip hp hx hC hgrad hlam hlamBar hμ)

/-- Minimality of `lovoLMAcceptExp`: every smaller exponent fails `μ ≤ lovoRatio`. -/
theorem lovoLMAcceptExp_min
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} {C : Finset (Fin r)} {lam lamBar μ : ℝ}
    {m : ℕ} (hm : m < lovoLMAcceptExp F p x C lam lamBar μ) :
    lovoRatio F p C x (lamBar ^ m * lam * ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ ^ 2) < μ := by
  rw [lovoLMAcceptExp] at hm
  split_ifs at hm with hex
  · exact not_le.mp (Nat.find_min hex hm)
  · exact absurd hm (Nat.not_lt_zero m)

/-- Canonical selection of an active subset `C ∈ minimalSubsetFamily F p x` when `p ≤ r`. -/
noncomputable def canonicalSubset
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) (p : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin r) :=
  if hp : p ≤ r then Classical.choose (minimalSubsetFamily_nonempty F hp x) else ∅

/-- Membership `canonicalSubset F p x ∈ minimalSubsetFamily F p x` whenever `p ≤ r`. -/
theorem canonicalSubset_mem
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) {p : ℕ} (hp : p ≤ r)
    (x : EuclideanSpace ℝ (Fin n)) :
    canonicalSubset F p x ∈ minimalSubsetFamily F p x := by
  rw [canonicalSubset]; split_ifs
  exact Classical.choose_spec (minimalSubsetFamily_nonempty F hp x)

private noncomputable def canonicalLMLOVOStep
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) (p : ℕ)
    (lamMin lamBar μ eps : ℝ) (st : EuclideanSpace ℝ (Fin n) × ℝ) :
    EuclideanSpace ℝ (Fin n) × ℝ := by
  classical
  let x := st.1; let lam := st.2; let C := canonicalSubset F p x
  let g := WithLp.toLp 2 (lovoLMGrad F C x)
  exact if ‖g‖ < eps ∨ lovoLMGrad F C x = 0 then (x, lam)
    else
      let m := lovoLMAcceptExp F p x C lam lamBar μ
      let lamAcc := lamBar ^ m * lam
      (x + lovoLMStep F C x (lamAcc * ‖g‖ ^ 2), max lamMin (lamAcc / lamBar))

/-- Canonical damped LM-LOVO state `(x_k, λ_k)` evolving by `lovoLMAcceptExp` and freezing once
the stopping condition `‖g_k‖ < eps ∨ lovoLMGrad F C_k x_k = 0` holds. -/
noncomputable def canonicalLMLOVOState
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) (p : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamMin lam₀ lamBar μ eps : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) × ℝ
  | 0 => (x₀, lam₀)
  | k + 1 => canonicalLMLOVOStep F p lamMin lamBar μ eps
      (canonicalLMLOVOState F p x₀ lamMin lam₀ lamBar μ eps k)

/-- Initial state `canonicalLMLOVOState ... 0 = (x₀, lam₀)`. -/
@[simp, grind =]
theorem canonicalLMLOVOState_zero
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) (p : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamMin lam₀ lamBar μ eps : ℝ) :
    canonicalLMLOVOState F p x₀ lamMin lam₀ lamBar μ eps 0 = (x₀, lam₀) := by rfl

/-- Canonical LM-LOVO iterate sequence `x_k`. -/
noncomputable def canonicalLMLOVOSeq
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) (p : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamMin lam₀ lamBar μ eps : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (canonicalLMLOVOState F p x₀ lamMin lam₀ lamBar μ eps k).1

/-- Canonical LM-LOVO damping sequence `λ_k`. -/
noncomputable def canonicalLMLOVOLam
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) (p : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamMin lam₀ lamBar μ eps : ℝ) (k : ℕ) : ℝ :=
  (canonicalLMLOVOState F p x₀ lamMin lam₀ lamBar μ eps k).2

/-- Canonical LM-LOVO active-subset sequence `i_k`. -/
noncomputable def canonicalLMLOVOIdx
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) (p : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamMin lam₀ lamBar μ eps : ℝ) (k : ℕ) :
    Finset (Fin r) :=
  canonicalSubset F p (canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps k)

/-- Canonical LM-LOVO stopping predicate at iteration `k`. -/
def canonicalLMLOVOStopped
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) (p : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamMin lam₀ lamBar μ eps : ℝ) (k : ℕ) : Prop :=
  let x := canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps k
  let C := canonicalLMLOVOIdx F p x₀ lamMin lam₀ lamBar μ eps k
  ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ < eps ∨ lovoLMGrad F C x = 0

/-- Canonical LM-LOVO accepted inner-loop exponent `m_k`. -/
noncomputable def canonicalLMLOVOAccExp
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)) (p : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamMin lam₀ lamBar μ eps : ℝ) (k : ℕ) : ℕ := by
  classical
  exact if canonicalLMLOVOStopped F p x₀ lamMin lam₀ lamBar μ eps k then 0
    else lovoLMAcceptExp F p
      (canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps k)
      (canonicalLMLOVOIdx F p x₀ lamMin lam₀ lamBar μ eps k)
      (canonicalLMLOVOLam F p x₀ lamMin lam₀ lamBar μ eps k) lamBar μ

section CanonicalProps

variable {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin r)} {p : ℕ}
  {x₀ : EuclideanSpace ℝ (Fin n)} {lamMin lam₀ lamBar μ eps : ℝ}

/-- Definitional unfolding of `canonicalLMLOVOSeq`. -/
theorem canonicalLMLOVOSeq_def (k : ℕ) :
    canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps k =
      (canonicalLMLOVOState F p x₀ lamMin lam₀ lamBar μ eps k).1 := by rfl

@[simp, grind =]
theorem canonicalLMLOVOSeq_zero :
    canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps 0 = x₀ := by rfl

/-- Definitional unfolding of `canonicalLMLOVOLam`. -/
theorem canonicalLMLOVOLam_def (k : ℕ) :
    canonicalLMLOVOLam F p x₀ lamMin lam₀ lamBar μ eps k =
      (canonicalLMLOVOState F p x₀ lamMin lam₀ lamBar μ eps k).2 := by rfl

@[simp, grind =]
theorem canonicalLMLOVOLam_zero :
    canonicalLMLOVOLam F p x₀ lamMin lam₀ lamBar μ eps 0 = lam₀ := by rfl

/-- Definitional unfolding of `canonicalLMLOVOIdx`. -/
theorem canonicalLMLOVOIdx_def (k : ℕ) :
    canonicalLMLOVOIdx F p x₀ lamMin lam₀ lamBar μ eps k =
      canonicalSubset F p (canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps k) := by rfl

/-- Characterization of `canonicalLMLOVOStopped`. -/
theorem canonicalLMLOVOStopped_iff (k : ℕ) :
    canonicalLMLOVOStopped F p x₀ lamMin lam₀ lamBar μ eps k ↔
      ‖WithLp.toLp 2 (lovoLMGrad F (canonicalLMLOVOIdx F p x₀ lamMin lam₀ lamBar μ eps k)
        (canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps k))‖ < eps ∨
      lovoLMGrad F (canonicalLMLOVOIdx F p x₀ lamMin lam₀ lamBar μ eps k)
        (canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps k) = 0 := by rfl

/-- For positive tolerance `0 < eps`, the canonical stopping condition is equivalent to
`‖∇ f_{C_k}(x_k)‖ < eps`. -/
theorem canonicalLMLOVOStopped_iff_norm_lt (heps : 0 < eps) (k : ℕ) :
    canonicalLMLOVOStopped F p x₀ lamMin lam₀ lamBar μ eps k ↔
      ‖WithLp.toLp 2 (lovoLMGrad F (canonicalLMLOVOIdx F p x₀ lamMin lam₀ lamBar μ eps k)
        (canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps k))‖ < eps := by
  rw [canonicalLMLOVOStopped_iff]
  refine ⟨fun h ↦ h.elim id fun h0 ↦ ?_, Or.inl⟩
  have hg0 : WithLp.toLp 2 (lovoLMGrad F (canonicalLMLOVOIdx F p x₀ lamMin lam₀ lamBar μ eps k)
      (canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps k)) = 0 := by rw [h0]; rfl
  simpa [hg0] using heps

/-- When stopped at `k`, the canonical accepted inner-loop exponent is `0`. -/
theorem canonicalLMLOVOAccExp_of_stopped {k : ℕ}
    (hk : canonicalLMLOVOStopped F p x₀ lamMin lam₀ lamBar μ eps k) :
    canonicalLMLOVOAccExp F p x₀ lamMin lam₀ lamBar μ eps k = 0 := by
  rw [canonicalLMLOVOAccExp]; split_ifs; rfl

/-- When not stopped at `k`, `canonicalLMLOVOAccExp` equals `lovoLMAcceptExp`. -/
theorem canonicalLMLOVOAccExp_of_not_stopped {k : ℕ}
    (hk : ¬ canonicalLMLOVOStopped F p x₀ lamMin lam₀ lamBar μ eps k) :
    canonicalLMLOVOAccExp F p x₀ lamMin lam₀ lamBar μ eps k =
      lovoLMAcceptExp F p
        (canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps k)
        (canonicalLMLOVOIdx F p x₀ lamMin lam₀ lamBar μ eps k)
        (canonicalLMLOVOLam F p x₀ lamMin lam₀ lamBar μ eps k) lamBar μ := by
  rw [canonicalLMLOVOAccExp]; split_ifs; rfl

/-- Once stopped, `canonicalLMLOVOState` remains constant at the next step. -/
theorem canonicalLMLOVOState_succ_of_stopped {k : ℕ}
    (hk : canonicalLMLOVOStopped F p x₀ lamMin lam₀ lamBar μ eps k) :
    canonicalLMLOVOState F p x₀ lamMin lam₀ lamBar μ eps (k + 1) =
      canonicalLMLOVOState F p x₀ lamMin lam₀ lamBar μ eps k := by
  rw [canonicalLMLOVOState, canonicalLMLOVOStep]; dsimp only
  split_ifs with hstop
  · rfl
  · exact absurd hk hstop

/-- When not stopped, `canonicalLMLOVOState` advances by one LM-LOVO step. -/
theorem canonicalLMLOVOState_succ_of_not_stopped {k : ℕ}
    (hk : ¬ canonicalLMLOVOStopped F p x₀ lamMin lam₀ lamBar μ eps k) :
    let x := canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps k
    let lam := canonicalLMLOVOLam F p x₀ lamMin lam₀ lamBar μ eps k
    let C := canonicalLMLOVOIdx F p x₀ lamMin lam₀ lamBar μ eps k
    let lamAcc := lamBar ^ lovoLMAcceptExp F p x C lam lamBar μ * lam
    canonicalLMLOVOState F p x₀ lamMin lam₀ lamBar μ eps (k + 1) =
      (x + lovoLMStep F C x (lamAcc * ‖WithLp.toLp 2 (lovoLMGrad F C x)‖ ^ 2),
        max lamMin (lamAcc / lamBar)) := by
  rw [canonicalLMLOVOState, canonicalLMLOVOStep]; dsimp only
  split_ifs with hstop
  · exact absurd hstop hk
  · rfl

/-- Stopped status is monotone in the iteration index `k`. -/
theorem canonicalLMLOVOStopped_mono {k m : ℕ} (hkm : k ≤ m)
    (hk : canonicalLMLOVOStopped F p x₀ lamMin lam₀ lamBar μ eps k) :
    canonicalLMLOVOStopped F p x₀ lamMin lam₀ lamBar μ eps m ∧
      canonicalLMLOVOState F p x₀ lamMin lam₀ lamBar μ eps m =
        canonicalLMLOVOState F p x₀ lamMin lam₀ lamBar μ eps k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm; clear hkm
  induction d with
  | zero => exact ⟨hk, rfl⟩
  | succ d ih =>
    have hst : canonicalLMLOVOState F p x₀ lamMin lam₀ lamBar μ eps (k + (d + 1)) =
        canonicalLMLOVOState F p x₀ lamMin lam₀ lamBar μ eps k := by
      rw [← Nat.add_assoc, canonicalLMLOVOState_succ_of_stopped ih.1, ih.2]
    refine ⟨?_, hst⟩
    rw [canonicalLMLOVOStopped_iff, canonicalLMLOVOIdx_def, canonicalLMLOVOSeq_def, hst]
    exact (canonicalLMLOVOStopped_iff k).mp hk

/-- Level-set invariance and damping positivity for `canonicalLMLOVOState`. -/
theorem canonicalLMLOVOState_mem_lovoLevelSet
    (hLip : HasLipschitzGradLevelSet F p x₀) (hp : p ≤ r)
    (hlamMin : 0 < lamMin) (hlam₀ : 0 < lam₀) (hlamBar : 1 < lamBar)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (k : ℕ) :
    canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps k ∈
        Optimization.lovoLevelSet (residualSq F) p x₀ ∧
      0 < canonicalLMLOVOLam F p x₀ lamMin lam₀ lamBar μ eps k := by
  induction k with
  | zero => exact ⟨Optimization.self_mem_lovoLevelSet _ _ _, hlam₀⟩
  | succ k ih =>
    by_cases hstop : canonicalLMLOVOStopped F p x₀ lamMin lam₀ lamBar μ eps k
    · rw [canonicalLMLOVOSeq_def, canonicalLMLOVOLam_def,
        canonicalLMLOVOState_succ_of_stopped hstop]
      exact ih
    · have hstop_not := (canonicalLMLOVOStopped_iff k).not.mp hstop
      rw [not_or] at hstop_not
      set xk := canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps k
      set lamk := canonicalLMLOVOLam F p x₀ lamMin lam₀ lamBar μ eps k
      set Ck := canonicalLMLOVOIdx F p x₀ lamMin lam₀ lamBar μ eps k
      have hC : Ck ∈ minimalSubsetFamily F p xk := canonicalSubset_mem F hp xk
      have hspec := lovoLMAcceptExp_spec hLip hp ih.1 hC hstop_not.2 ih.2 hlamBar hμ1
      have hg_ne : WithLp.toLp 2 (lovoLMGrad F Ck xk) ≠ 0 :=
        fun h0 ↦ hstop_not.2 (congrArg WithLp.ofLp h0)
      have hγ_pos : 0 < lamBar ^ lovoLMAcceptExp F p xk Ck lamk lamBar μ * lamk *
          ‖WithLp.toLp 2 (lovoLMGrad F Ck xk)‖ ^ 2 := by have h1 := ih.2; positivity
      have hst_succ := canonicalLMLOVOState_succ_of_not_stopped hstop
      dsimp only at hst_succ
      rw [canonicalLMLOVOSeq_def, canonicalLMLOVOLam_def, hst_succ]
      exact ⟨mem_lovoLevelSet_add_lovoLMStep ih.1 hμ0 hγ_pos hstop_not.2 hspec,
        lt_of_lt_of_le hlamMin (le_max_left _ _)⟩

/-- Whenever the canonical runner never stops (and `lamMin ≤ lam₀`), it yields a valid
`IsLMLOVOSeq`. -/
theorem isLMLOVOSeq_canonicalLMLOVOSeq
    (hLip : HasLipschitzGradLevelSet F p x₀) (hp : p ≤ r)
    (hlamMin : 0 < lamMin) (hlam₀ : lamMin ≤ lam₀) (hlamBar : 1 < lamBar)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (heps : 0 ≤ eps)
    (hnever : ∀ k : ℕ, ¬ canonicalLMLOVOStopped F p x₀ lamMin lam₀ lamBar μ eps k) :
    IsLMLOVOSeq F p x₀ lamMin lamBar μ eps
      (canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps)
      (canonicalLMLOVOIdx F p x₀ lamMin lam₀ lamBar μ eps)
      (canonicalLMLOVOLam F p x₀ lamMin lam₀ lamBar μ eps)
      (canonicalLMLOVOAccExp F p x₀ lamMin lam₀ lamBar μ eps) := by
  have hlam0_pos : 0 < lam₀ := lt_of_lt_of_le hlamMin hlam₀
  have hlam_ge : ∀ k : ℕ,
      lamMin ≤ canonicalLMLOVOLam F p x₀ lamMin lam₀ lamBar μ eps k := fun k ↦ by
    cases k with
    | zero => exact hlam₀
    | succ k =>
      have hst := canonicalLMLOVOState_succ_of_not_stopped (hnever k)
      dsimp only at hst; rw [canonicalLMLOVOLam_def, hst]; exact le_max_left _ _
  rw [isLMLOVOSeq_iff]
  refine ⟨rfl, hlamMin, hlam0_pos, hlamBar, hμ0, hμ1, heps, hp, fun k ↦ ?_⟩
  have hinv := canonicalLMLOVOState_mem_lovoLevelSet (eps := eps)
    hLip hp hlamMin hlam0_pos hlamBar hμ0 hμ1 k
  have hstop_not := (canonicalLMLOVOStopped_iff k).not.mp (hnever k)
  rw [not_or, not_lt] at hstop_not
  set xk := canonicalLMLOVOSeq F p x₀ lamMin lam₀ lamBar μ eps k
  set lamk := canonicalLMLOVOLam F p x₀ lamMin lam₀ lamBar μ eps k
  set Ck := canonicalLMLOVOIdx F p x₀ lamMin lam₀ lamBar μ eps k
  have hC : Ck ∈ minimalSubsetFamily F p xk := canonicalSubset_mem F hp xk
  have hacc_eq : canonicalLMLOVOAccExp F p x₀ lamMin lam₀ lamBar μ eps k =
      lovoLMAcceptExp F p xk Ck lamk lamBar μ :=
    canonicalLMLOVOAccExp_of_not_stopped (hnever k)
  have hspec := lovoLMAcceptExp_spec hLip hp hinv.1 hC hstop_not.2 hinv.2 hlamBar hμ1
  have hmin : ∀ m : ℕ, m < canonicalLMLOVOAccExp F p x₀ lamMin lam₀ lamBar μ eps k →
      lovoRatio F p Ck xk (lamBar ^ m * lamk * ‖WithLp.toLp 2 (lovoLMGrad F Ck xk)‖ ^ 2) <
        μ := fun m hm ↦ by rw [hacc_eq] at hm; exact lovoLMAcceptExp_min hm
  have hst := canonicalLMLOVOState_succ_of_not_stopped (hnever k)
  dsimp only at hst; rw [← hacc_eq] at hst
  have hlamAcc_ge : lamMin ≤
      lamBar ^ canonicalLMLOVOAccExp F p x₀ lamMin lam₀ lamBar μ eps k * lamk := by
    have hpow1 : (1 : ℝ) ≤ lamBar ^ canonicalLMLOVOAccExp F p x₀ lamMin lam₀ lamBar μ eps k :=
      one_le_pow₀ hlamBar.le
    calc lamMin ≤ lamk := hlam_ge k
      _ = 1 * lamk := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow1 hinv.2.le
  have hdiv_le :
      lamBar ^ canonicalLMLOVOAccExp F p x₀ lamMin lam₀ lamBar μ eps k * lamk / lamBar ≤
        lamBar ^ canonicalLMLOVOAccExp F p x₀ lamMin lam₀ lamBar μ eps k * lamk :=
    div_le_self (mul_nonneg (pow_nonneg (zero_le_one.trans hlamBar.le) _) hinv.2.le) hlamBar.le
  refine ⟨hC, hstop_not.2, hstop_not.1, by rwa [hacc_eq], hmin, ?_, ?_, ?_⟩
  · rw [canonicalLMLOVOLam_def, hst]
  · rw [canonicalLMLOVOLam_def, hst]; exact max_le hlamAcc_ge hdiv_le
  · rw [canonicalLMLOVOSeq_def, hst]

end CanonicalProps

end AlgorithmSequence

end Papers.arxiv_1911_13078
