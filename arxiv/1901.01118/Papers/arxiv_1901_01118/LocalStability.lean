module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Claudio Arancibia-Ibarra, "The Basins of Attraction in a Modified May-Holling-Tanner Predator-Prey
Model with Allee Effect", arXiv:1901.01118v1 (submitted 2018-12-28, 2019),
https://arxiv.org/abs/1901.01118. Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.ODE.Bendixson
public import Papers.arxiv_1901_01118.Trapping

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Jacobian Linearization, Local Stability, and Global Extinction

Jacobian matrix, Fréchet derivative, local stability and instability classification of boundary
and interior equilibria, Hopf stability thresholds `S₁, S₂, S₃, S₄`, and boundary counterexamples
(`arXiv:1901.01118v1`, Subsection 3.1, Lemmas 3.1–3.6).

## Main declarations

* `Papers.arxiv_1901_01118.mhtJacobian`, `Papers.arxiv_1901_01118.hasFDerivAt_mhtField`:
  the `2 × 2` Jacobian matrix and Fréchet derivative of `mhtField p`.
* `Papers.arxiv_1901_01118.det_mhtJacobian_eqOrigin`,
  `Papers.arxiv_1901_01118.det_mhtJacobian_eqCarrying`,
  `Papers.arxiv_1901_01118.det_mhtJacobian_eqAllee`,
  `Papers.arxiv_1901_01118.det_mhtJacobian_eqPredatorOnly`,
  `Papers.arxiv_1901_01118.eqPredatorOnly_not_isLyapunovStable_of_eq_neg_mul`: boundary Jacobian
  determinants, traces, saddle instability, local stability, and instability on the non-hyperbolic
  boundary `M = -C Q` when `1 + M - Q > 0` (Lemma 3.1).
* `Papers.arxiv_1901_01118.mhtJacobian_on_nullcline`,
  `Papers.arxiv_1901_01118.det_mhtJacobian_on_nullcline`,
  `Papers.arxiv_1901_01118.trace_mhtJacobian_on_nullcline`: Jacobian evaluation on
  `v = u + C` at roots of `d(u) = 0`.
* `Papers.arxiv_1901_01118.eqOne_saddle_instability`: saddle instability of `P₁` (Lemma 3.2).
* `Papers.arxiv_1901_01118.hopfThresholdTwo`, `Papers.arxiv_1901_01118.eqTwo_repeller_of_lt`,
  `Papers.arxiv_1901_01118.eqTwo_attractor_of_gt`: Hopf threshold `S₁` and repeller/attractor
  dichotomy for `P₂` (Lemma 3.3).
* `Papers.arxiv_1901_01118.hopfThresholdDouble`,
  `Papers.arxiv_1901_01118.det_and_trace_eqDouble`: saddle-node threshold `S₂` and determinant
  and trace formulas at `(E, E + C)` (Lemma 3.4).
* `Papers.arxiv_1901_01118.hopfThresholdThree`, `Papers.arxiv_1901_01118.eqThree_dichotomy`,
  `Papers.arxiv_1901_01118.hopfThresholdFour`, `Papers.arxiv_1901_01118.eqFour_dichotomy`:
  stability thresholds `S₃, S₄` and repeller/attractor dichotomies for `P₃` and `P₄`
  (Lemmas 3.5–3.6).

## Source correspondence

* `MHT1_A_F_preprint.tex` (Subsection 3.1 "The nature of the equilibrium points"):
  - Jacobian display `J(u, v)`: `mhtJacobian`, `hasFDerivAt_mhtField`.
  - Lemma 3.1: `det_mhtJacobian_eqOrigin`, `det_mhtJacobian_eqCarrying`,
    `det_mhtJacobian_eqAllee`, `det_mhtJacobian_eqPredatorOnly`,
    `eqOrigin_not_isLyapunovStable`, `eqCarrying_not_isLyapunovStable`,
    `eqAllee_not_isLyapunovStable`, `eqPredatorOnly_isLocallyAsymptoticallyStable`,
    `eqPredatorOnly_not_isLyapunovStable`, `eqPredatorOnly_not_isLyapunovStable_of_eq_neg_mul`.
  - Lemma 3.2: `eqOne_saddle_instability`.
  - Lemma 3.3: `hopfThresholdTwo`, `det_and_trace_eqTwo`,
    `eqTwo_repeller_of_lt`, `eqTwo_attractor_of_gt`.
  - Lemma 3.4: `hopfThresholdDouble`, `det_and_trace_eqDouble`.
  - Lemma 3.5: `hopfThresholdThree`, `eqThree_dichotomy`.
  - Lemma 3.6: `hopfThresholdFour`, `eqFour_dichotomy`.

## Formalization notes

* In Lemma 3.1, at the boundary `M = -C Q` with `1 + M - Q > 0`, `det J(0, C) = 0` and `(0, C)` is
  not Lyapunov stable (`eqPredatorOnly_not_isLyapunovStable_of_eq_neg_mul`), so local asymptotic
  stability requires strict `-C Q < M`.
* In Lemmas 3.2 and 3.3, the conditions `1 + M - Q > 0` and `M + C Q > 0` do not imply `0 < Δ`
  (witnessed by `disc_neg_of_sum_pos_prod_pos_witness`), so `0 < discriminant p` is stated
  explicitly; in Lemma 3.3(i), `S₁` uses the exact factor `Q - √Δ`
  (`hopfThresholdTwo_signTypo_witness`).
* In Lemma 3.4, `det J(E, E + C) = 0` and `tr J(E, E + C) = S₂ - S`, so `S < S₂` gives a positive
  nonzero eigenvalue (repelling) and `S > S₂` gives a negative nonzero eigenvalue (attracting),
  reversing the swapped items (i)–(ii) in the statement (and matching Figure 4's caption).
-/

@[expose] public section

open Filter Matrix Set Topology

namespace Papers.arxiv_1901_01118

/-! ### 1. Jacobian Matrix and Fréchet Differentiability -/

/-- Jacobian matrix `J(u, v)` of system `\eqref{hta2}` (`\eqref{mat}`). -/
noncomputable def mhtJacobian (p : Params) (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 - u) * (u - p.M) - p.Q * v + u * (1 + p.M - 2 * u), -p.Q * u;
     p.S * v ^ 2 / (u + p.C) ^ 2, p.S * (u + p.C - 2 * v) / (u + p.C)]

@[simp]
theorem mhtJacobian_zero_zero (p : Params) (u v : ℝ) :
    mhtJacobian p u v 0 0 = (1 - u) * (u - p.M) - p.Q * v + u * (1 + p.M - 2 * u) := rfl

@[simp]
theorem mhtJacobian_zero_one (p : Params) (u v : ℝ) :
    mhtJacobian p u v 0 1 = -p.Q * u := rfl

@[simp]
theorem mhtJacobian_one_zero (p : Params) (u v : ℝ) :
    mhtJacobian p u v 1 0 = p.S * v ^ 2 / (u + p.C) ^ 2 := rfl

@[simp]
theorem mhtJacobian_one_one (p : Params) (u v : ℝ) :
    mhtJacobian p u v 1 1 = p.S * (u + p.C - 2 * v) / (u + p.C) := rfl

/-- Fréchet derivative of `mhtField p` at `(u, v)` whenever `u + C ≠ 0`. -/
theorem hasFDerivAt_mhtField (p : Params) {u v : ℝ} (huc : u + p.C ≠ 0) :
    HasFDerivAt (mhtField p) (ODE.prodMatrixCLM (mhtJacobian p u v)) (u, v) := by
  have hfst_clm : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) :=
    ContinuousLinearMap.fst ℝ ℝ ℝ |>.hasFDerivAt
  have hsnd_clm : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) :=
    ContinuousLinearMap.snd ℝ ℝ ℝ |>.hasFDerivAt
  have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 * ((1 - z.1) * (z.1 - p.M) - p.Q * z.2))
      (mhtJacobian p u v 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
       mhtJacobian p u v 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
    have h1a : HasFDerivAt (fun z : ℝ × ℝ ↦ 1 - z.1)
        ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) := by
      refine (hfst_clm.const_sub (1 : ℝ)).congr_fderiv ?_
      ext <;> simp
    have h1b : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 - p.M)
        ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) := by
      refine (hfst_clm.sub_const p.M).congr_fderiv ?_
      ext <;> simp
    have h1c : HasFDerivAt (fun z : ℝ × ℝ ↦ (1 - z.1) * (z.1 - p.M) - p.Q * z.2)
        (((1 - u) * 1 + (u - p.M) * (-1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (-p.Q) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
      refine ((h1a.mul h1b).sub (hsnd_clm.const_mul p.Q)).congr_fderiv ?_
      ext <;> simp
    refine (hfst_clm.mul h1c).congr_fderiv ?_
    ext <;> simp <;> ring
  have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ p.S * z.2 / (z.1 + p.C) * (z.1 - z.2 + p.C))
      (mhtJacobian p u v 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
       mhtJacobian p u v 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
    have hnum1 : HasFDerivAt (fun z : ℝ × ℝ ↦ p.S * z.2)
        (p.S • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) :=
      hsnd_clm.const_mul p.S
    have hden1 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 + p.C)
        ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) := by
      refine (hfst_clm.add_const p.C).congr_fderiv ?_
      ext <;> simp
    have hquot : HasFDerivAt (fun z : ℝ × ℝ ↦ p.S * z.2 / (z.1 + p.C))
        (((-p.S * v) / (u + p.C) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (p.S / (u + p.C)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
      refine (hnum1.mul ((hasDerivAt_inv huc).hasFDerivAt.comp (u, v) hden1)).congr_fderiv ?_
      ext
      · simp; ring
      · simp; ring
    have hfac : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 - z.2 + p.C)
        ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
      refine ((hfst_clm.sub hsnd_clm).add_const p.C).congr_fderiv ?_
      ext <;> simp
    refine (hquot.mul hfac).congr_fderiv ?_
    ext
    · simp; field_simp [huc]; ring
    · simp; field_simp [huc]; ring
  rw [ODE.prodMatrixCLM_def]
  exact h1.prodMk h2

/-! ### 2. Boundary Equilibria Linearization (Lemma 3.1 `\label{eqax}`) -/

theorem det_mhtJacobian_eqOrigin (p : Params) :
    (mhtJacobian p 0 0).det = -p.M * p.S ∧ (mhtJacobian p 0 0).trace = p.S - p.M := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [mhtJacobian_zero_zero, mhtJacobian_zero_one, mhtJacobian_one_zero,
    mhtJacobian_one_one]
  have hC : p.C ≠ 0 := p.C_pos.ne'
  constructor <;> field_simp [hC] <;> ring

/-- **Lemma 3.1 (`\label{eqax}`, `(0, 0)` strong Allee)**: when `0 < M < 1`, `(0, 0)` is a saddle
point and hence is not Lyapunov stable. -/
theorem eqOrigin_not_isLyapunovStable {p : Params} (hM : p.IsStrongAllee) :
    ¬ ODE.IsLyapunovStable (mhtField p) eqOrigin := by
  have hM_pos : 0 < p.M := hM
  have horig : eqOrigin ∈ stateQuadrant := ⟨le_rfl, le_rfl⟩
  refine ODE.not_isLyapunovStable_of_contDiffAt_det_neg (mhtField_eqOrigin p)
    (((contDiffOn_mhtField p).contDiffAt
      ((isOpen_validHalfPlane p).mem_nhds (stateQuadrant_subset_validHalfPlane p horig))).of_le
      (by norm_num))
    (hasFDerivAt_mhtField p (by simp [p.C_pos.ne'])) ?_
  rw [(det_mhtJacobian_eqOrigin p).1]
  nlinarith [hM_pos, p.S_pos]

theorem det_mhtJacobian_eqCarrying (p : Params) :
    (mhtJacobian p 1 0).det = -(1 - p.M) * p.S ∧
      (mhtJacobian p 1 0).trace = -(1 - p.M) + p.S := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [mhtJacobian_zero_zero, mhtJacobian_zero_one, mhtJacobian_one_zero,
    mhtJacobian_one_one]
  have h1C : 1 + p.C ≠ 0 := by linarith [p.C_pos]
  constructor <;> field_simp [h1C] <;> ring

/-- **Lemma 3.1 (`\label{eqax}`, `(1, 0)`)**: for all `p : Params`, `(1, 0)` is a saddle point
and hence is not Lyapunov stable. -/
theorem eqCarrying_not_isLyapunovStable (p : Params) :
    ¬ ODE.IsLyapunovStable (mhtField p) eqCarrying := by
  have hcarr : eqCarrying ∈ stateQuadrant := ⟨zero_le_one, le_rfl⟩
  refine ODE.not_isLyapunovStable_of_contDiffAt_det_neg (mhtField_eqCarrying p)
    (((contDiffOn_mhtField p).contDiffAt
      ((isOpen_validHalfPlane p).mem_nhds (stateQuadrant_subset_validHalfPlane p hcarr))).of_le
      (by norm_num))
    (hasFDerivAt_mhtField p (by linarith [p.C_pos])) ?_
  rw [(det_mhtJacobian_eqCarrying p).1]
  nlinarith [p.M_lt_one, p.S_pos]

theorem det_mhtJacobian_eqAllee (p : Params) (hMC : p.M + p.C ≠ 0) :
    (mhtJacobian p p.M 0).det = p.S * p.M * (1 - p.M) ∧
      (mhtJacobian p p.M 0).trace = p.M * (1 - p.M) + p.S := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [mhtJacobian_zero_zero, mhtJacobian_zero_one, mhtJacobian_one_zero,
    mhtJacobian_one_one]
  constructor <;> field_simp [hMC] <;> ring

/-- **Planar repeller instability via time reversal**: if `f x₀ = 0`, `ContDiffOn ℝ 1 f U` on an
open neighborhood `U` of `x₀`, `HasFDerivAt f (ODE.prodMatrixCLM M) x₀` with `0 < M.trace` and
`0 < M.det`, then `x₀` is not Lyapunov stable for `f`. -/
private theorem not_isLyapunovStable_of_contDiffOn_trace_pos_det_pos {f : ℝ × ℝ → ℝ × ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {U : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ}
    (hf0 : f x₀ = 0) (hU_open : IsOpen U) (hx₀U : x₀ ∈ U) (hf_c1 : ContDiffOn ℝ 1 f U)
    (hf' : HasFDerivAt f (ODE.prodMatrixCLM M) x₀)
    (htr : 0 < M.trace) (hdet : 0 < M.det) :
    ¬ ODE.IsLyapunovStable f x₀ := by
  have hneg_fderiv : HasFDerivAt (-f) (ODE.prodMatrixCLM (-M)) x₀ := by
    have heq : ODE.prodMatrixCLM (-M) = -ODE.prodMatrixCLM M := by
      ext <;> simp [ODE.prodMatrixCLM_apply]
    rw [heq]
    exact hf'.neg
  have hneg_tr : (-M).trace < 0 := by simp [Matrix.trace_neg, htr]
  have hneg_det : 0 < (-M).det := by simp [Matrix.det_neg, hdet]
  have hlas := ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (by simp [hf0]) hneg_fderiv hneg_tr hneg_det
  obtain ⟨⟨_, hstab_neg⟩, δ₁, hδ₁, hattr_neg⟩ := hlas
  obtain ⟨R, hR, hR_sub⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀U
  let B : ℝ := min (δ₁ / 2) (R / 2)
  have hB : 0 < B := lt_min (half_pos hδ₁) (half_pos hR)
  have hB_lt_R : B < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hB_lt_δ₁ : B < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁)
  obtain ⟨δ₀, hδ₀, hδ₀_stab⟩ := hstab_neg B hB
  let r₀ : ℝ := min (δ₀ / 2) (B / 2)
  have hr₀ : 0 < r₀ := lt_min (half_pos hδ₀) (half_pos hB)
  let y₀ : ℝ × ℝ := x₀ + (r₀, 0)
  have hy₀_norm : ‖y₀ - x₀‖ = r₀ := by
    have hsub : y₀ - x₀ = (r₀, 0) := add_sub_cancel_left x₀ (r₀, 0)
    rw [hsub, Prod.norm_def, Real.norm_of_nonneg hr₀.le, norm_zero, max_eq_left hr₀.le]
  have hclosed_sub_ball : Metric.closedBall x₀ B ⊆ Metric.ball x₀ R :=
    Metric.closedBall_subset_ball hB_lt_R
  have hy₀_ball : y₀ ∈ Metric.ball x₀ R := by
    rw [Metric.mem_ball, dist_eq_norm, hy₀_norm]
    exact ((min_le_right _ _).trans (half_le_self hB.le)).trans_lt hB_lt_R
  obtain ⟨y, hy0, hy_sol, _⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    Metric.isOpen_ball (hf_c1.neg.mono hR_sub)
    hy₀_ball (isCompact_closedBall x₀ B) hclosed_sub_ball
    (fun T y hT hy_init hy_loc t ht ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rw [hy_init, hy₀_norm]
        exact (min_le_right _ _).trans (half_le_self hB.le)
      · have hlt := hδ₀_stab t ht.1 y
          ⟨ht.1, rfl, fun _ _ ↦ mem_univ _,
            fun s hs ↦ ((hy_loc s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩).2).mono Icc_subset_Ici_self⟩
          (by rw [hy_init, hy₀_norm]; exact (min_le_left _ _).trans_lt (half_lt_self hδ₀))
          t ⟨ht.1, le_rfl⟩
        exact hlt.le)
  have hy_global : ODE.IsGlobalForwardODESol (-f) univ (y 0) y :=
    ⟨rfl, fun _ _ ↦ mem_univ _, fun t ht ↦ HasDerivAt.hasDerivWithinAt (hy_sol t ht).2.2⟩
  have hy_tendsto : Tendsto y atTop (𝓝 x₀) :=
    hattr_neg y hy_global (by rw [hy0, hy₀_norm]; exact ((min_le_right _ _).trans
      (half_le_self hB.le)).trans_lt hB_lt_δ₁)
  intro hstab
  obtain ⟨δ₂, hδ₂, hδ₂_stab⟩ := hstab.2 (r₀ / 2) (half_pos hr₀)
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hy_tendsto δ₂ hδ₂
  let T : ℝ := max T₀ 0
  have hT_nn : 0 ≤ T := le_max_right _ _
  have hYT_lt : ‖y T - x₀‖ < δ₂ := by
    rw [← dist_eq_norm]; exact hT₀ T (le_max_left _ _)
  let x : ℝ → ℝ × ℝ := fun s ↦ y (T - s)
  have hx0_lt : ‖x 0 - x₀‖ < δ₂ := by simpa [x] using hYT_lt
  have hx_sol : ODE.IsLocalForwardODESol f univ (x 0) T x := by
    refine ⟨hT_nn, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
    have hTs : T - s ∈ Ici (0 : ℝ) := sub_nonneg.mpr hs.2
    have hdy : HasDerivAt y (-f (y (T - s))) (T - s) := (hy_sol (T - s) hTs).2.2
    have hlin : HasDerivAt (fun r : ℝ ↦ T - r) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub T
    have hcomp := hdy.scomp s hlin
    refine (hcomp.congr_deriv ?_).hasDerivWithinAt
    simp [x]
  have hxT_lt : ‖x T - x₀‖ < r₀ / 2 :=
    hδ₂_stab T hT_nn x hx_sol hx0_lt T ⟨hT_nn, le_rfl⟩
  have hxT_eq : x T = y₀ := by simp [x, sub_self, hy0]
  rw [hxT_eq, hy₀_norm] at hxT_lt
  linarith

/-- **Lemma 3.1 (`\label{eqax}`, `(M, 0)`)**: when `0 < M < 1`, `(M, 0)` is an unstable repeller
(`det > 0` and `trace > 0`) and hence is not Lyapunov stable. -/
theorem eqAllee_not_isLyapunovStable {p : Params} (hM : p.IsStrongAllee) :
    ¬ ODE.IsLyapunovStable (mhtField p) (eqAllee p) := by
  have hM_pos : 0 < p.M := hM
  have hMC : p.M + p.C ≠ 0 := by linarith [hM_pos, p.C_pos]
  have hallee : eqAllee p ∈ stateQuadrant := ⟨hM_pos.le, le_rfl⟩
  refine not_isLyapunovStable_of_contDiffOn_trace_pos_det_pos (mhtField_eqAllee p)
    (isOpen_validHalfPlane p) (stateQuadrant_subset_validHalfPlane p hallee)
    ((contDiffOn_mhtField p).of_le le_top)
    (hasFDerivAt_mhtField p hMC) ?_ ?_
  · rw [(det_mhtJacobian_eqAllee p hMC).2]; nlinarith [hM_pos, p.M_lt_one, p.S_pos]
  · rw [(det_mhtJacobian_eqAllee p hMC).1]
    exact mul_pos (mul_pos p.S_pos hM_pos) (sub_pos.mpr p.M_lt_one)

theorem det_mhtJacobian_eqPredatorOnly (p : Params) :
    (mhtJacobian p 0 p.C).det = p.S * (p.M + p.Q * p.C) ∧
      (mhtJacobian p 0 p.C).trace = -(p.M + p.C * p.Q + p.S) := by
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [mhtJacobian_zero_zero, mhtJacobian_zero_one, mhtJacobian_one_zero,
    mhtJacobian_one_one]
  have hC : p.C ≠ 0 := p.C_pos.ne'
  constructor <;> field_simp [hC] <;> ring

/-- **Lemma 3.1 (`\label{eqax}`, `(0, C)` locally asymptotically stable when `-C Q < M`)**:
when `-C Q < M`, both eigenvalues `-(M + C Q)` and `-S` of `J(0, C)` are strictly negative, so
`(0, C)` is locally asymptotically stable. -/
theorem eqPredatorOnly_isLocallyAsymptoticallyStable {p : Params} (hMC : -p.C * p.Q < p.M) :
    ODE.IsLocallyAsymptoticallyStable (mhtField p) (eqPredatorOnly p) := by
  refine ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz (mhtField_eqPredatorOnly p)
    (hasFDerivAt_mhtField p (by simp [p.C_pos.ne'])) ?_ ?_
  · rw [(det_mhtJacobian_eqPredatorOnly p).2]; linarith [p.S_pos]
  · rw [(det_mhtJacobian_eqPredatorOnly p).1]; exact mul_pos p.S_pos (by linarith)

/-- **Lemma 3.1 (`\label{eqax}`, `(0, C)` saddle when `M < -C Q`)**: when `M < -C Q`,
`det J(0, C) < 0` and `(0, C)` is a saddle point (not Lyapunov stable). -/
theorem eqPredatorOnly_not_isLyapunovStable {p : Params} (hMC : p.M < -p.C * p.Q) :
    ¬ ODE.IsLyapunovStable (mhtField p) (eqPredatorOnly p) := by
  have hpred : eqPredatorOnly p ∈ stateQuadrant := ⟨le_rfl, p.C_pos.le⟩
  refine ODE.not_isLyapunovStable_of_contDiffAt_det_neg (mhtField_eqPredatorOnly p)
    (((contDiffOn_mhtField p).contDiffAt
      ((isOpen_validHalfPlane p).mem_nhds (stateQuadrant_subset_validHalfPlane p hpred))).of_le
      (by norm_num))
    (hasFDerivAt_mhtField p (by simp [p.C_pos.ne'])) ?_
  rw [(det_mhtJacobian_eqPredatorOnly p).1]
  nlinarith [p.S_pos]

/-! ### 3. Interior Equilibria Linearization (Lemmas 3.2–3.6) -/

/-- Jacobian matrix `J(u, u + C)` at any root `u` of `nullclinePoly p u = 0`
(`\section{Main Results}`). -/
theorem mhtJacobian_on_nullcline {p : Params} {u : ℝ} (huC : u + p.C ≠ 0)
    (hpoly : nullclinePoly p u = 0) :
    mhtJacobian p u (u + p.C) =
      !![u * (1 + p.M - 2 * u), -p.Q * u;
         p.S, -p.S] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [mhtJacobian]
    simp only [nullclinePoly_def] at hpoly
    linear_combination -hpoly
  · simp [mhtJacobian]
  · simp [mhtJacobian]
    field_simp [huC]
  · simp [mhtJacobian]
    field_simp [huC]; ring

theorem det_mhtJacobian_on_nullcline {p : Params} {u : ℝ} (huC : u + p.C ≠ 0)
    (hpoly : nullclinePoly p u = 0) :
    (mhtJacobian p u (u + p.C)).det = p.S * u * (-1 - p.M + p.Q + 2 * u) := by
  rw [mhtJacobian_on_nullcline huC hpoly, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

theorem trace_mhtJacobian_on_nullcline {p : Params} {u : ℝ} (huC : u + p.C ≠ 0)
    (hpoly : nullclinePoly p u = 0) :
    (mhtJacobian p u (u + p.C)).trace = u * (1 + p.M - 2 * u) - p.S := by
  rw [mhtJacobian_on_nullcline huC hpoly, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- **Lemma 3.2 (`\label{p1}`)**: when `1 + M - Q > 0`, `M + C Q > 0`, and `Δ > 0`,
`det J(P₁) = -S u₁ √Δ < 0`, so `P₁` is a saddle point and is not Lyapunov stable. -/
theorem eqOne_saddle_instability {p : Params}
    (hsum : 0 < 1 + p.M - p.Q) (hprod : 0 < p.M + p.C * p.Q) (hΔ : 0 < discriminant p) :
    (mhtJacobian p (rootOne p) (rootOne p + p.C)).det =
        -p.S * rootOne p * Real.sqrt (discriminant p) ∧
      (mhtJacobian p (rootOne p) (rootOne p + p.C)).det < 0 ∧
      ¬ ODE.IsLyapunovStable (mhtField p) (eqOne p) := by
  obtain ⟨hu₁, _, _, _⟩ := positiveEquilibria_two_of_disc_pos hsum hprod hΔ
  have hu₁C : rootOne p + p.C ≠ 0 := (add_pos hu₁ p.C_pos).ne'
  have hpoly : nullclinePoly p (rootOne p) = 0 := by
    rw [nullclinePoly_eq_factored hΔ.le]; simp
  have hdet_eq : (mhtJacobian p (rootOne p) (rootOne p + p.C)).det =
      -p.S * rootOne p * Real.sqrt (discriminant p) := by
    rw [det_mhtJacobian_on_nullcline hu₁C hpoly, rootOne_def]
    ring
  have hsqrt : 0 < Real.sqrt (discriminant p) := Real.sqrt_pos.mpr hΔ
  have hdet_neg : (mhtJacobian p (rootOne p) (rootOne p + p.C)).det < 0 := by
    have hpos : 0 < p.S * rootOne p * Real.sqrt (discriminant p) :=
      mul_pos (mul_pos p.S_pos hu₁) hsqrt
    linarith
  refine ⟨hdet_eq, hdet_neg, ?_⟩
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg
    (eqOne_isPositiveEquilibrium hΔ.le hu₁).2
    (((contDiffOn_mhtField p).contDiffAt
      ((isOpen_validHalfPlane p).mem_nhds
        (openFirstQuad_subset_validHalfPlane p (eqOne_isPositiveEquilibrium hΔ.le hu₁).1))).of_le
      (by norm_num))
    (hasFDerivAt_mhtField p hu₁C) hdet_neg

/-- Hopf bifurcation threshold `S₁ = (1 + M - Q + √Δ)(Q - √Δ) / 2` for `P₂` (`\label{p2}`). -/
noncomputable def hopfThresholdTwo (p : Params) : ℝ :=
  (1 + p.M - p.Q + Real.sqrt (discriminant p)) * (p.Q - Real.sqrt (discriminant p)) / 2

theorem hopfThresholdTwo_def (p : Params) :
    hopfThresholdTwo p =
      (1 + p.M - p.Q + Real.sqrt (discriminant p)) * (p.Q - Real.sqrt (discriminant p)) / 2 := rfl

/-- **Lemma 3.3 (`\label{p2}`, determinant and trace at `P₂`)**: whenever `P₂` lies in the open
first quadrant (`Δ > 0` and `u₂ > 0`), `det J(P₂) = S u₂ √Δ > 0` and
`tr J(P₂) = S₁ - S`. -/
theorem det_and_trace_eqTwo {p : Params} (hΔ : 0 < discriminant p) (hu₂ : 0 < rootTwo p) :
    0 < (mhtJacobian p (rootTwo p) (rootTwo p + p.C)).det ∧
      (mhtJacobian p (rootTwo p) (rootTwo p + p.C)).trace = hopfThresholdTwo p - p.S := by
  have hu₂C : rootTwo p + p.C ≠ 0 := (add_pos hu₂ p.C_pos).ne'
  have hpoly : nullclinePoly p (rootTwo p) = 0 := by
    rw [nullclinePoly_eq_factored hΔ.le]; simp
  have hsqrt : 0 < Real.sqrt (discriminant p) := Real.sqrt_pos.mpr hΔ
  refine ⟨?_, ?_⟩
  · rw [det_mhtJacobian_on_nullcline hu₂C hpoly, rootTwo_def]
    have hfac : -1 - p.M + p.Q + 2 * ((1 + p.M - p.Q + Real.sqrt (discriminant p)) / 2) =
        Real.sqrt (discriminant p) := by ring
    rw [hfac]
    exact mul_pos (mul_pos p.S_pos hu₂) hsqrt
  · rw [trace_mhtJacobian_on_nullcline hu₂C hpoly, rootTwo_def, hopfThresholdTwo]
    ring

/-- **Lemma 3.3(i) (`\label{p2}`)**: for `0 < S < S₁`, `P₂` is a repeller (all eigenvalues have
strictly positive real part, and `P₂` is not Lyapunov stable). -/
theorem eqTwo_repeller_of_lt {p : Params} (hΔ : 0 < discriminant p) (hu₂ : 0 < rootTwo p)
    (hS : p.S < hopfThresholdTwo p) :
    (∀ μ : ℂ,
      ((mhtJacobian p (rootTwo p) (rootTwo p + p.C)).map Complex.ofReal).charpoly.eval μ = 0 →
        0 < μ.re) ∧
      ¬ ODE.IsLyapunovStable (mhtField p) (eqTwo p) := by
  obtain ⟨hdet, htr_eq⟩ := det_and_trace_eqTwo hΔ hu₂
  have htr : 0 < (mhtJacobian p (rootTwo p) (rootTwo p + p.C)).trace := by linarith
  have hu₂C : rootTwo p + p.C ≠ 0 := (add_pos hu₂ p.C_pos).ne'
  refine ⟨(ODE.forall_re_pos_of_charpoly_finTwo_iff _).mpr ⟨htr, hdet⟩, ?_⟩
  exact not_isLyapunovStable_of_contDiffOn_trace_pos_det_pos
    (eqTwo_isPositiveEquilibrium hΔ.le hu₂).2
    (isOpen_validHalfPlane p)
    (openFirstQuad_subset_validHalfPlane p (eqTwo_isPositiveEquilibrium hΔ.le hu₂).1)
    ((contDiffOn_mhtField p).of_le le_top)
    (hasFDerivAt_mhtField p hu₂C) htr hdet

/-- **Lemma 3.3(ii) (`\label{p2}`)**: for `S > S₁`, `P₂` is locally asymptotically stable
(an attractor). -/
theorem eqTwo_attractor_of_gt {p : Params} (hΔ : 0 < discriminant p) (hu₂ : 0 < rootTwo p)
    (hS : hopfThresholdTwo p < p.S) :
    ODE.IsLocallyAsymptoticallyStable (mhtField p) (eqTwo p) := by
  obtain ⟨hdet, htr_eq⟩ := det_and_trace_eqTwo hΔ hu₂
  have htr : (mhtJacobian p (rootTwo p) (rootTwo p + p.C)).trace < 0 := by linarith
  have hu₂C : rootTwo p + p.C ≠ 0 := (add_pos hu₂ p.C_pos).ne'
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (eqTwo_isPositiveEquilibrium hΔ.le hu₂).2
    (hasFDerivAt_mhtField p hu₂C) htr hdet

/-- Saddle-node / Bogdanov–Takens trace threshold `S₂ = Q (1 + M - Q) / 2` (`\label{p1p2}`). -/
noncomputable def hopfThresholdDouble (p : Params) : ℝ :=
  p.Q * (1 + p.M - p.Q) / 2

theorem hopfThresholdDouble_def (p : Params) :
    hopfThresholdDouble p = p.Q * (1 + p.M - p.Q) / 2 := rfl

/-- **Lemma 3.4 (`\label{p1p2}`)**: when `Δ = 0` and `1 + M - Q > 0`, `det J(E, E + C) = 0` and
`tr J(E, E + C) = S₂ - S`; hence the nonzero eigenvalue of `J(E, E + C)` is strictly positive
(`S₂ - S > 0`, repelling) for `S < S₂` and strictly negative (`S₂ - S < 0`, attracting) for
`S > S₂`. -/
theorem det_and_trace_eqDouble {p : Params}
    (hsum : 0 < 1 + p.M - p.Q) (hΔ : discriminant p = 0) :
    (mhtJacobian p (midRoot p) (midRoot p + p.C)).det = 0 ∧
      (mhtJacobian p (midRoot p) (midRoot p + p.C)).trace = hopfThresholdDouble p - p.S := by
  have hE : 0 < midRoot p := by simp only [midRoot_def]; linarith
  have hEC : midRoot p + p.C ≠ 0 := (add_pos hE p.C_pos).ne'
  have hpoly : nullclinePoly p (midRoot p) = 0 := by
    rw [nullclinePoly_midRoot, hΔ]; ring
  refine ⟨?_, ?_⟩
  · rw [det_mhtJacobian_on_nullcline hEC hpoly, midRoot_def]
    ring
  · rw [trace_mhtJacobian_on_nullcline hEC hpoly, midRoot_def, hopfThresholdDouble]
    ring

/-- Stability threshold `S₃ = -(1 + M - Q)(1 + M - 2 Q)` for `P₃` (`\label{p3}`). -/
def hopfThresholdThree (p : Params) : ℝ :=
  -(1 + p.M - p.Q) * (1 + p.M - 2 * p.Q)

/-- **Lemma 3.5 (`\label{p3}`)**: when `1 + M - Q > 0` and `M + C Q = 0`, `P₃ = P₂` is a repeller
for `0 < S < S₃` and locally asymptotically stable for `S > S₃`. -/
theorem eqThree_dichotomy {p : Params}
    (hsum : 0 < 1 + p.M - p.Q) (hprod : p.M + p.C * p.Q = 0) :
    hopfThresholdTwo p = hopfThresholdThree p ∧
      (p.S < hopfThresholdThree p → ¬ ODE.IsLyapunovStable (mhtField p) (eqThree p)) ∧
      (hopfThresholdThree p < p.S →
        ODE.IsLocallyAsymptoticallyStable (mhtField p) (eqThree p)) := by
  obtain ⟨hΔ_eq, _, hu₂_eq, heq23, _⟩ := positiveEquilibria_weak_one_P3 hsum hprod
  have hΔ_pos : 0 < discriminant p := by rw [hΔ_eq]; positivity
  have hu₂_pos : 0 < rootTwo p := by rw [hu₂_eq]; exact hsum
  have hS_eq : hopfThresholdTwo p = hopfThresholdThree p := by
    rw [hopfThresholdTwo, hopfThresholdThree, hΔ_eq, Real.sqrt_sq hsum.le]
    ring
  refine ⟨hS_eq, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · rw [← heq23]
    exact (eqTwo_repeller_of_lt hΔ_pos hu₂_pos (hS_eq ▸ hlt)).2
  · rw [← heq23]
    exact eqTwo_attractor_of_gt hΔ_pos hu₂_pos (hS_eq ▸ hgt)

/-- Stability threshold `S₄ = √(-M - C Q) (Q - 2 √(-M - C Q))` for `P₄` (`\label{p4}`). -/
noncomputable def hopfThresholdFour (p : Params) : ℝ :=
  Real.sqrt (-(p.M + p.C * p.Q)) * (p.Q - 2 * Real.sqrt (-(p.M + p.C * p.Q)))

/-- **Lemma 3.6 (`\label{p4}`)**: when `1 + M - Q = 0` and `M + C Q < 0`, `P₄ = P₂` is a repeller
for `0 < S < S₄` and locally asymptotically stable for `S > S₄`. -/
theorem eqFour_dichotomy {p : Params}
    (hsum : 1 + p.M - p.Q = 0) (hprod : p.M + p.C * p.Q < 0) :
    hopfThresholdTwo p = hopfThresholdFour p ∧
      (p.S < hopfThresholdFour p → ¬ ODE.IsLyapunovStable (mhtField p) (eqFour p)) ∧
      (hopfThresholdFour p < p.S → ODE.IsLocallyAsymptoticallyStable (mhtField p) (eqFour p)) := by
  obtain ⟨hΔ_eq, _, hu₂_eq, heq24, _⟩ := positiveEquilibria_weak_one_P4 hsum hprod
  have hΔ_pos : 0 < discriminant p := by rw [hΔ_eq]; linarith
  have hu₂_pos : 0 < rootTwo p := by rw [hu₂_eq]; exact Real.sqrt_pos.mpr (by linarith)
  have hsqrt : Real.sqrt (discriminant p) = 2 * Real.sqrt (-(p.M + p.C * p.Q)) := by
    rw [hΔ_eq, show -4 * (p.M + p.C * p.Q) = 2 ^ 2 * -(p.M + p.C * p.Q) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hS_eq : hopfThresholdTwo p = hopfThresholdFour p := by
    rw [hopfThresholdTwo, hopfThresholdFour, hsum, hsqrt]
    ring
  refine ⟨hS_eq, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · rw [← heq24]
    exact (eqTwo_repeller_of_lt hΔ_pos hu₂_pos (hS_eq ▸ hlt)).2
  · rw [← heq24]
    exact eqTwo_attractor_of_gt hΔ_pos hu₂_pos (hS_eq ▸ hgt)

/-! ### 4. Boundary and Source-Repair Witnesses (Lemmas 3.1–3.3) -/

/-- **Lemma 3.1 boundary instability at `M = -C Q`**: when `M + C Q = 0` and `1 + M - Q > 0`,
`det J(0, C) = 0` and trajectories starting arbitrarily close to `(0, C)` along the predator
nullcline `v = u + C` escape to prey density `(1 + M - Q) / 2`, so `(0, C)` is not Lyapunov
stable. -/
theorem eqPredatorOnly_not_isLyapunovStable_of_eq_neg_mul {p : Params}
    (hsum : 0 < 1 + p.M - p.Q) (hMC : p.M + p.C * p.Q = 0) :
    (mhtJacobian p 0 p.C).det = 0 ∧ ¬ ODE.IsLyapunovStable (mhtField p) (eqPredatorOnly p) := by
  refine ⟨by rw [(det_mhtJacobian_eqPredatorOnly p).1]; linear_combination p.S * hMC, ?_⟩
  intro hstab
  let a : ℝ := (1 + p.M - p.Q) / 2
  have ha : 0 < a := half_pos hsum
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 a ha
  let u₀ : ℝ := min (δ / 2) (a / 2)
  have hu₀ : 0 < u₀ := lt_min (half_pos hδ) (half_pos ha)
  have hu₀_lt_δ : u₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hz₀ : (u₀, u₀ + p.C) ∈ openFirstQuad := ⟨hu₀, add_pos hu₀ p.C_pos⟩
  obtain ⟨γ, hγ0, hγ_all, _⟩ := existsUnique_globalForward_openFirstQuad p hz₀
  have hγ_fst : ∀ t ≥ (0 : ℝ), HasDerivAt (fun s ↦ (γ s).1) (mhtField p (γ t)).1 t :=
    fun t ht ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_all t ht).2
  have hγ_snd : ∀ t ≥ (0 : ℝ), HasDerivAt (fun s ↦ (γ s).2) (mhtField p (γ t)).2 t :=
    fun t ht ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_all t ht).2
  have hγ_init_norm : ‖γ 0 - eqPredatorOnly p‖ < δ := by
    rw [hγ0, eqPredatorOnly_def]
    have hsub : (u₀, u₀ + p.C) - (0, p.C) = (u₀, u₀) := by ext <;> simp
    rw [hsub, Prod.norm_def, Real.norm_of_nonneg hu₀.le, max_self]
    exact hu₀_lt_δ
  have hstay : ∀ t ≥ (0 : ℝ), ‖γ t - eqPredatorOnly p‖ < a := by
    intro t ht
    have hloc : ODE.IsLocalForwardODESol (mhtField p) univ (γ 0) t γ :=
      ⟨ht, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ (hγ_all s hs.1).2.hasDerivWithinAt⟩
    exact hδ_stab t ht γ hloc hγ_init_norm t ⟨ht, le_rfl⟩
  have hu_lt_a : ∀ t ≥ (0 : ℝ), (γ t).1 < a := fun t ht ↦ by
    have h1 : ‖(γ t).1 - 0‖ ≤ ‖γ t - eqPredatorOnly p‖ := by
      simpa [eqPredatorOnly_def] using norm_fst_le (γ t - eqPredatorOnly p)
    have h2 : (γ t).1 ≤ ‖(γ t).1 - 0‖ := by
      rw [sub_zero, Real.norm_eq_abs]; exact le_abs_self _
    linarith [hstay t ht]
  have hu_pos : ∀ t ≥ (0 : ℝ), 0 < (γ t).1 := fun t ht ↦ (hγ_all t ht).1.1
  have hv_le : ∀ t ≥ (0 : ℝ), (γ t).2 ≤ (γ t).1 + p.C := by
    intro T hT
    by_contra hgt
    push Not at hgt
    let g : ℝ → ℝ := fun t ↦ (γ t).2 - ((γ t).1 + p.C)
    have hg0 : g 0 = 0 := by simp [g, hγ0]
    have hg_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt g ((mhtField p (γ t)).2 - (mhtField p (γ t)).1) t :=
      fun t ht ↦ (hγ_snd t ht).sub ((hγ_fst t ht).add_const p.C)
    let S : Set ℝ := {t ∈ Icc 0 T | g t ≤ 0}
    have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hT⟩, hg0.le⟩
    have hS_bdd : BddAbove S := ⟨T, fun t ht ↦ ht.1.2⟩
    let t₀ : ℝ := sSup S
    have ht₀_ge : 0 ≤ t₀ := le_csSup hS_bdd ⟨⟨le_rfl, hT⟩, hg0.le⟩
    have ht₀_le : t₀ ≤ T := csSup_le hS_ne (fun t ht ↦ ht.1.2)
    have hg_cont : ContinuousOn g (Icc 0 T) := fun t ht ↦
      (hg_deriv t ht.1).continuousAt.continuousWithinAt
    have hS_closed : IsClosed S := hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀_le fun heq ↦ by
      have : g T ≤ 0 := heq ▸ ht₀_mem.2
      linarith [show 0 < g T from by dsimp [g]; linarith]
    have hg_pos_after : ∀ s ∈ Ioc t₀ T, 0 < g s := fun s hs ↦ by
      by_contra hle
      push Not at hle
      have hs_mem : s ∈ S := ⟨⟨ht₀_ge.trans hs.1.le, hs.2⟩, hle⟩
      exact (le_csSup hS_bdd hs_mem).not_gt hs.1
    have hg_t₀ : g t₀ = 0 := by
      have hge : 0 ≤ g t₀ := by
        have hlim : Tendsto g (𝓝[>] t₀) (𝓝 (g t₀)) :=
          (hg_deriv t₀ ht₀_ge).continuousAt.continuousWithinAt
        have hev : ∀ᶠ s in 𝓝[>] t₀, 0 ≤ g s := by
          filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with s hs
          exact (hg_pos_after s ⟨hs.1, hs.2.le⟩).le
        exact ge_of_tendsto hlim hev
      exact le_antisymm ht₀_mem.2 hge
    have hg'_neg : (mhtField p (γ t₀)).2 - (mhtField p (γ t₀)).1 < 0 := by
      have hv_eq : (γ t₀).2 = (γ t₀).1 + p.C := by dsimp [g] at hg_t₀; linarith
      have hu0 : 0 < (γ t₀).1 := hu_pos t₀ ht₀_ge
      have hua : (γ t₀).1 < a := hu_lt_a t₀ ht₀_ge
      have hv0 : (mhtField p (γ t₀)).2 = 0 := by rw [mhtField_snd, hv_eq]; ring
      have hu_eq : (mhtField p (γ t₀)).1 = (γ t₀).1 ^ 2 * (1 + p.M - p.Q - (γ t₀).1) := by
        rw [mhtField_fst, hv_eq]
        linear_combination -(γ t₀).1 * hMC
      rw [hv0, hu_eq]
      have hpos : 0 < (γ t₀).1 ^ 2 * (1 + p.M - p.Q - (γ t₀).1) :=
        mul_pos (sq_pos_of_pos hu0) (by dsimp [a] at hua; linarith)
      linarith
    have hderiv_nonneg : 0 ≤ (mhtField p (γ t₀)).2 - (mhtField p (γ t₀)).1 := by
      have hslope := (hasDerivAt_iff_tendsto_slope.mp (hg_deriv t₀ ht₀_ge)).mono_left
        (nhdsWithin_mono t₀ (fun _ (hx : _ ∈ Ioi t₀) ↦ ne_of_gt hx))
      have hev : ∀ᶠ s in 𝓝[>] t₀, 0 ≤ slope g t₀ s := by
        filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with s hs
        rw [slope_def_field, hg_t₀, sub_zero]
        exact div_nonneg (hg_pos_after s ⟨hs.1, hs.2.le⟩).le (sub_pos.mpr hs.1).le
      exact ge_of_tendsto hslope hev
    linarith
  have hu'_ge : ∀ t ≥ (0 : ℝ), a * (γ t).1 ^ 2 ≤ (mhtField p (γ t)).1 := fun t ht ↦ by
    have hu0 : 0 < (γ t).1 := hu_pos t ht
    have hua : (γ t).1 < a := hu_lt_a t ht
    have hv0 : (γ t).2 ≤ (γ t).1 + p.C := hv_le t ht
    have h1 : (γ t).1 * ((1 - (γ t).1) * ((γ t).1 - p.M) - p.Q * ((γ t).1 + p.C)) ≤
        (mhtField p (γ t)).1 := by
      rw [mhtField_fst]
      have : p.Q * (γ t).2 ≤ p.Q * ((γ t).1 + p.C) := mul_le_mul_of_nonneg_left hv0 p.Q_pos.le
      nlinarith
    have h2 : (γ t).1 * ((1 - (γ t).1) * ((γ t).1 - p.M) - p.Q * ((γ t).1 + p.C)) =
        (γ t).1 ^ 2 * (1 + p.M - p.Q - (γ t).1) := by
      linear_combination -(γ t).1 * hMC
    have h3 : a * (γ t).1 ^ 2 ≤ (γ t).1 ^ 2 * (1 + p.M - p.Q - (γ t).1) := by
      have : a ≤ 1 + p.M - p.Q - (γ t).1 := by dsimp [a] at hua ⊢; linarith
      nlinarith [sq_nonneg (γ t).1]
    linarith
  have hu_mono : MonotoneOn (fun t ↦ (γ t).1) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hγ_fst t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hγ_fst t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := interior_subset ht
        rw [(hγ_fst t ht0).deriv]
        exact (mul_nonneg ha.le (sq_nonneg _)).trans (hu'_ge t ht0))
  have hu_ge_u₀ : ∀ t ≥ (0 : ℝ), u₀ ≤ (γ t).1 := fun t ht ↦ by
    have := hu_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    simpa [hγ0] using this
  let T : ℝ := a / (a * u₀ ^ 2) + 1
  have hT_pos : 0 < T := by positivity
  have hlin_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt (fun s ↦ (γ s).1 - a * u₀ ^ 2 * s)
      ((mhtField p (γ t)).1 - a * u₀ ^ 2) t := fun t ht ↦
    ((hγ_fst t ht).sub ((hasDerivAt_id' t).const_mul (a * u₀ ^ 2))).congr_deriv (by ring)
  have hlin_mono : MonotoneOn (fun t ↦ (γ t).1 - a * u₀ ^ 2 * t) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hlin_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hlin_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := interior_subset ht
        rw [(hlin_deriv t ht0).deriv]
        have hsq : u₀ ^ 2 ≤ (γ t).1 ^ 2 := by nlinarith [hu_ge_u₀ t ht0]
        nlinarith [hu'_ge t ht0])
  have hT_ge := hlin_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT_pos.le) hT_pos.le
  have hT_val : a * u₀ ^ 2 * T = a + a * u₀ ^ 2 := by
    dsimp [T]; field_simp [ha.ne', hu₀.ne']
  have huT_lt : (γ T).1 < a := hu_lt_a T hT_pos.le
  simp only [hγ0, mul_zero, sub_zero] at hT_ge
  have hau2_pos : 0 < a * u₀ ^ 2 := by positivity
  linarith

/-- **Lemmas 3.2 and 3.3 discriminant witness**: `1 + M - Q > 0` and `M + C Q > 0` alone do not
imply `0 < Δ` (at `(M, S, Q, C) = (1/2, 1, 1, 1)`, `Δ = -23/4 < 0`). -/
theorem disc_neg_of_sum_pos_prod_pos_witness :
    ∃ p : Params, 0 < 1 + p.M - p.Q ∧ 0 < p.M + p.C * p.Q ∧ discriminant p < 0 := by
  refine ⟨⟨1 / 2, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ?_, ?_, ?_⟩ <;> simp only [discriminant_def] <;> norm_num

/-- **Lemma 3.3(i) sign-typo witness**: at `(M, S, Q, C) = (1/16, 5/32, 1/2, 1/32)`, `Δ = 1/256`,
`S₁ = 35/256 < S = 5/32 < 45/256` (the value with the printed `Q + √Δ` factor), and `P₂` is
locally asymptotically stable. -/
theorem hopfThresholdTwo_signTypo_witness :
    ∃ p : Params,
      0 < discriminant p ∧ 0 < rootTwo p ∧
      hopfThresholdTwo p < p.S ∧
      p.S < (1 + p.M - p.Q + Real.sqrt (discriminant p)) *
        (p.Q + Real.sqrt (discriminant p)) / 2 ∧
      ODE.IsLocallyAsymptoticallyStable (mhtField p) (eqTwo p) := by
  let p : Params :=
    ⟨1 / 16, 5 / 32, 1 / 2, 1 / 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hdisc : discriminant p = (1 / 16 : ℝ) ^ 2 := by simp only [discriminant_def, p]; norm_num
  have hsqrt : Real.sqrt (discriminant p) = 1 / 16 := by rw [hdisc, Real.sqrt_sq (by norm_num)]
  have hΔ : 0 < discriminant p := by rw [hdisc]; norm_num
  have hu₂ : 0 < rootTwo p := by rw [rootTwo_def, hsqrt]; dsimp [p]; norm_num
  have hS1 : hopfThresholdTwo p = 35 / 256 := by rw [hopfThresholdTwo, hsqrt]; dsimp [p]; norm_num
  refine ⟨p, hΔ, hu₂, by rw [hS1]; dsimp [p]; norm_num, by rw [hsqrt]; dsimp [p]; norm_num,
    eqTwo_attractor_of_gt hΔ hu₂ (by rw [hS1]; dsimp [p]; norm_num)⟩

end Papers.arxiv_1901_01118
