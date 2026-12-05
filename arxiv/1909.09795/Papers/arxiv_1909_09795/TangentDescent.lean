module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nguyen Quang Huy, Bui Trong Kien, Gue Myung Lee,
and Nguyen Van Tuyen, "Second-order optimality conditions for multiobjective optimization problems
with constraints", arXiv:1909.09795 (v1), https://arxiv.org/abs/1909.09795. Original paper
copyright (c) 2019 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Optimization.Multiobjective.Basic
public import Papers.arxiv_1909_09795.SecondOrderSubdiff
public import Papers.arxiv_1909_09795.SecondOrderVariations

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Linearized Descent Sets, Second-Order Tangent Null-Sets, and Constrained Foundations

Sufficient linearized condition for second-order descent variations of Gâteaux-$C^{1,1}$ functions,
Lyusternik-type characterization of second-order tangent variations to equality-constraint null-sets
between Banach spaces, and constrained multiobjective problem foundations (feasible sets, weak
Pareto efficiency, empty variation-intersection necessary condition, product variation/normal-cone
reductions, and critical/regular directions) from `arXiv:1909.09795v1` (`main.tex`, Sections 2.2
and 3).

## Main declarations
- `linearizedDescentSet`, `isOpen_linearizedDescentSet`, `convex_linearizedDescentSet`,
  `linearizedDescentSet_subset_secondOrderDescentVar`.
- `secondOrderTangentVar_inter_open_eq`, `mem_secondOrderTangentVar_zeroSet_iff`,
  `mem_secondOrderTangentVar_zeroSet_iff_neg_two_smul`,
  `mem_secondOrderTangentVar_inter_zeroSet_iff`,
  `mem_secondOrderTangentVar_inter_zeroSet_iff_neg_two_smul`.
- `constrainedFeasibleSet`, `isWeaklyEfficient_constrainedFeasibleSet_iff`,
  `iInter_secondOrderDescentVar_inter_eq_empty`.
- `secondOrderAdmissibleVar_inter_open_eq`,
  `secondOrderAdmissibleVar_inter_eq_secondOrderInteriorSet`,
  `secondOrderInteriorSet_univ_prod`, `dualNormalCone_univ_prod`,
  `posCone_univ_prod_sub`, `closure_posCone_univ_prod_sub`.
- `criticalDirections`, `zero_mem_criticalDirections`, `mem_criticalDirections_id_iff`,
  `IsRegularDirection`, `isRegularDirection_zero`, `isRegularDirection_id_iff`.

## Source correspondence
Anchored to `main.tex` (`arXiv:1909.09795v1`):
- Proposition 2.12 (`lines 405–470`): `linearizedDescentSet`, `linearizedDescentSet_def`,
  `mem_linearizedDescentSet_iff`, `isOpen_linearizedDescentSet`, `convex_linearizedDescentSet`,
  `linearizedDescentSet_subset_secondOrderDescentVar`.
- Lemma 2.13 (`lines 473–481`): `secondOrderTangentVar_inter_open_eq`,
  `mem_secondOrderTangentVar_zeroSet_iff`, `mem_secondOrderTangentVar_zeroSet_iff_neg_two_smul`,
  `mem_secondOrderTangentVar_inter_zeroSet_iff`,
  `mem_secondOrderTangentVar_inter_zeroSet_iff_neg_two_smul`.
- Section 3, Definition 3.1, and Lemma 3.2 (`lines 568–608, 685, 765–777`):
  `constrainedFeasibleSet`, `constrainedFeasibleSet_def`, `mem_constrainedFeasibleSet_iff`,
  `constrainedFeasibleSet_eq_inter`, `isWeaklyEfficient_constrainedFeasibleSet_iff`,
  `iInter_secondOrderDescentVar_inter_eq_empty`, `secondOrderAdmissibleVar_inter_open_eq`,
  `secondOrderAdmissibleVar_inter_eq_secondOrderInteriorSet`, `secondOrderInteriorSet_univ_prod`,
  `dualNormalCone_univ_prod`, `posCone_univ_prod_sub`, `closure_posCone_univ_prod_sub`,
  `criticalDirections`, `criticalDirections_def`, `mem_criticalDirections_iff`,
  `zero_mem_criticalDirections`, `mem_criticalDirections_id_iff`, `IsRegularDirection`,
  `isRegularDirection_def`, `isRegularDirection_iff`, `isRegularDirection_zero`,
  `isRegularDirection_id_iff`.
-/

@[expose] public section

open Filter Set VariationalAnalysis
open scoped Topology NNReal Pointwise

namespace Papers.arxiv_1909_09795

private lemma tendsto_inv_smul_sub_of_hasStrictFDerivAt {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Y} {F' : X →L[ℝ] Y} {x z : X} (hF : HasStrictFDerivAt F F' x)
    {u v : ℕ → X} {t : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 x))
    (hdiff : Tendsto (fun n ↦ (1 / t n) • (u n - v n)) atTop (𝓝 z)) :
    Tendsto (fun n ↦ (1 / t n) • (F (u n) - F (v n))) atTop (𝓝 (F' z)) := by
  have hrem : Tendsto (fun n ↦ (1 / t n) • (F (u n) - F (v n) - F' (u n - v n)))
      atTop (𝓝 0) := Metric.tendsto_nhds.mpr fun η hη ↦ by
    let δ : ℝ := η / (2 * (‖z‖ + 1))
    have hδ : 0 < δ := div_pos hη (by positivity)
    have hpair : Tendsto (fun n ↦ (u n, v n)) atTop (𝓝 (x, x)) := hu.prodMk_nhds hv
    have hbd_diff : ∀ᶠ n in atTop, ‖(1 / t n) • (u n - v n)‖ < ‖z‖ + 1 :=
      hdiff.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))
    filter_upwards [hpair.eventually (hF.isLittleO.bound hδ), hbd_diff] with n hlo hlt
    change ‖F (u n) - F (v n) - F' (u n - v n)‖ ≤ δ * ‖u n - v n‖ at hlo
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs]
    calc |1 / t n| * ‖F (u n) - F (v n) - F' (u n - v n)‖
        ≤ |1 / t n| * (δ * ‖u n - v n‖) :=
          mul_le_mul_of_nonneg_left hlo (abs_nonneg _)
      _ = δ * ‖(1 / t n) • (u n - v n)‖ := by
          rw [norm_smul, Real.norm_eq_abs]; ring
      _ ≤ δ * (‖z‖ + 1) := mul_le_mul_of_nonneg_left hlt.le hδ.le
      _ = η / 2 := by dsimp [δ]; field_simp
      _ < η := half_lt_self hη
  have hlin : Tendsto (fun n ↦ F' ((1 / t n) • (u n - v n))) atTop (𝓝 (F' z)) :=
    (F'.continuous.tendsto z).comp hdiff
  have hsum : Tendsto (fun n ↦ (1 / t n) • (F (u n) - F (v n) - F' (u n - v n)) +
      F' ((1 / t n) • (u n - v n))) atTop (𝓝 (F' z)) := by
    simpa only [zero_add] using hrem.add hlin
  refine hsum.congr fun n ↦ ?_
  rw [F'.map_smul, smul_sub, sub_add_cancel]

private lemma tendsto_secondOrder_curve {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (x d wBar : X) {ε : ℕ → ℝ} {w : ℕ → X}
    (hε0 : Tendsto ε atTop (𝓝 0)) (hw0 : Tendsto w atTop (𝓝 0)) :
    Tendsto (fun n ↦ x + ε n • d + (ε n) ^ 2 • (wBar + w n)) atTop (𝓝 x) := by
  have h1 : Tendsto (fun n ↦ ε n • d) atTop (𝓝 0) := by
    simpa using hε0.smul_const d
  have h2 : Tendsto (fun n ↦ (ε n) ^ 2 • (wBar + w n)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n ↦ (ε n) ^ 2) atTop (𝓝 0) := by
      simpa using hε0.pow 2
    simpa using hsq.smul (tendsto_const_nhds.add hw0)
  simpa using (tendsto_const_nhds.add h1).add h2

/-! ### Part 1: Linearized Descent Set and Sufficient Condition for Second-Order Descent -/

section LinearizedDescentSet

section Seminormed

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Linearized second-order descent set `W_f` of `f : X → ℝ` at `x : X` along `d : X`: the set of
all `w : X` satisfying `f'(x) w + (1 / 2) sup_{L ∈ ∂²f(x)(d)} L d < 0`. -/
noncomputable def linearizedDescentSet (f : X → ℝ) (x d : X) : Set X :=
  {w : X | gateauxDeriv ℝ f x w +
    (1 / 2 : ℝ) * sSup ((fun L : X →L[ℝ] ℝ ↦ L d) '' clarkeSecondOrderSubdiff f x d) < 0}

/-- Definitional unfolding of `linearizedDescentSet`. -/
theorem linearizedDescentSet_def (f : X → ℝ) (x d : X) :
    linearizedDescentSet f x d = {w : X | gateauxDeriv ℝ f x w +
      (1 / 2 : ℝ) * sSup ((fun L : X →L[ℝ] ℝ ↦ L d) '' clarkeSecondOrderSubdiff f x d) < 0} :=
  rfl

/-- Membership characterization for `linearizedDescentSet`. -/
@[simp, grind =]
theorem mem_linearizedDescentSet_iff {f : X → ℝ} {x d w : X} :
    w ∈ linearizedDescentSet f x d ↔ gateauxDeriv ℝ f x w +
      (1 / 2 : ℝ) * sSup ((fun L : X →L[ℝ] ℝ ↦ L d) '' clarkeSecondOrderSubdiff f x d) < 0 :=
  Iff.rfl

/-- The linearized descent set `linearizedDescentSet f x d` is open. -/
theorem isOpen_linearizedDescentSet (f : X → ℝ) (x d : X) :
    IsOpen (linearizedDescentSet f x d) := by
  rw [linearizedDescentSet_def]
  exact isOpen_lt ((gateauxDeriv ℝ f x).continuous.add continuous_const) continuous_const

/-- The linearized descent set `linearizedDescentSet f x d` is convex. -/
theorem convex_linearizedDescentSet (f : X → ℝ) (x d : X) :
    Convex ℝ (linearizedDescentSet f x d) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_linearizedDescentSet_iff] at hw₁ hw₂ ⊢
  set c : ℝ := (1 / 2 : ℝ) * sSup ((fun L : X →L[ℝ] ℝ ↦ L d) '' clarkeSecondOrderSubdiff f x d)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hrew : a * gateauxDeriv ℝ f x w₁ + b * gateauxDeriv ℝ f x w₂ + c =
      a * (gateauxDeriv ℝ f x w₁ + c) + b * (gateauxDeriv ℝ f x w₂ + c) := by
    linear_combination c * hab.symm
  rw [hrew]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; linarith
  · linarith [mul_lt_mul_of_pos_left hw₁ ha_pos, mul_le_mul_of_nonneg_left hw₂.le hb]

end Seminormed

/-- Every vector in `linearizedDescentSet f x d` is a second-order descent variation of a
Gâteaux-$C^{1,1}$ function `f` on an open set `D` at `x ∈ D` along any `d` with
`gateauxDeriv ℝ f x d ≤ 0`, when the closed unit dual ball is weak-$*$ sequentially compact. -/
theorem linearizedDescentSet_subset_secondOrderDescentVar {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hB : IsSeqCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1))
    {D : Set X} {f : X → ℝ} {x d : X} (hD : IsOpen D) (hf : IsGateauxC11On D f)
    (hx : x ∈ D) (hd : gateauxDeriv ℝ f x d ≤ 0) :
    linearizedDescentSet f x d ⊆ secondOrderDescentVar D f x d := by
  intro wBar hwBar
  rw [mem_linearizedDescentSet_iff] at hwBar
  by_contra hnot
  rw [mem_secondOrderDescentVar_iff] at hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ εn : ℝ, 0 < εn ∧ εn < 1 / ((n : ℝ) + 1) ∧
      ∃ wn : X, ‖wn‖ < 1 / ((n : ℝ) + 1) ∧
        (x + εn • d + εn ^ 2 • (wBar + wn) ∈ D →
          f x ≤ f (x + εn • d + εn ^ 2 • (wBar + wn))) := fun n ↦ by
    obtain ⟨εn, ⟨hεn_pos, hεn_lt⟩, wn, hwn_lt, hfail⟩ :=
      hnot (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨εn, hεn_pos, hεn_lt, wn, hwn_lt, hfail⟩
  choose ε₀ hε₀_pos hε₀_lt w₀ hw₀_lt hfail₀ using hex
  have hε₀_tend : Tendsto ε₀ atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hε₀_pos n).le) (fun n ↦ (hε₀_lt n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hw₀_tend : Tendsto w₀ atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [sub_zero] using squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hw₀_lt n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨U, hU_nhds, C, _, hC_bd⟩ :=
    exists_nhds_norm_le_of_mem_clarkeSecondOrderSubdiff hD hf hx d
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hD.mem_nhds hx) hU_nhds)
  have hxseq_tend : Tendsto (fun n ↦ x + ε₀ n • d + (ε₀ n) ^ 2 • (wBar + w₀ n)) atTop (𝓝 x) :=
    tendsto_secondOrder_curve x d wBar hε₀_tend hw₀_tend
  have hyseq_tend : Tendsto (fun n ↦ x + ε₀ n • d) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add (hε₀_tend.smul_const d)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp <|
    (hxseq_tend.eventually (Metric.ball_mem_nhds x hr)).and
      (hyseq_tend.eventually (Metric.ball_mem_nhds x hr))
  let ε : ℕ → ℝ := fun m ↦ ε₀ (m + N₀)
  let w : ℕ → X := fun m ↦ w₀ (m + N₀)
  have hε_pos : ∀ m, 0 < ε m := fun m ↦ hε₀_pos (m + N₀)
  have hε_tend : Tendsto ε atTop (𝓝 0) := hε₀_tend.comp (tendsto_add_atTop_nat N₀)
  have hw_tend : Tendsto w atTop (𝓝 0) := hw₀_tend.comp (tendsto_add_atTop_nat N₀)
  have hx_mem_ball : ∀ m, x + ε m • d + (ε m) ^ 2 • (wBar + w m) ∈ Metric.ball x r :=
    fun m ↦ (hN₀ (m + N₀) (Nat.le_add_left N₀ m)).1
  have hy_mem_ball : ∀ m, x + ε m • d ∈ Metric.ball x r :=
    fun m ↦ (hN₀ (m + N₀) (Nat.le_add_left N₀ m)).2
  have hge : ∀ m, f x ≤ f (x + ε m • d + (ε m) ^ 2 • (wBar + w m)) :=
    fun m ↦ hfail₀ (m + N₀) (hball (hx_mem_ball m)).1
  have hmvt : ∀ m : ℕ, ∃ ξ ∈ Metric.ball x r, ‖ξ - x‖ ≤ ‖ε m • d‖ ∧
      ∃ Hn ∈ clarkeSecondOrderSubdiff f ξ d,
        f (x + ε m • d) - f x - ε m * gateauxDeriv ℝ f x d =
          (1 / 2 : ℝ) * (ε m) ^ 2 * Hn d := fun m ↦ by
    have hseg_ball := (convex_ball x r).segment_subset (Metric.mem_ball_self hr) (hy_mem_ball m)
    obtain ⟨ξ, hξ_open, M, hM_mem, hrem⟩ := exists_mem_openSegment_clarkeSecondOrderSubdiff_eq hD
      hf hx (hball (hy_mem_ball m)).1 fun z hz ↦ (hball (hseg_ball hz)).1
    rw [add_sub_cancel_left] at hM_mem hrem
    have hξ_ball : ξ ∈ Metric.ball x r := hseg_ball (openSegment_subset_segment ℝ _ _ hξ_open)
    have hξ_norm : ‖ξ - x‖ ≤ ‖ε m • d‖ := by
      rw [openSegment_eq_image'] at hξ_open
      rcases hξ_open with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
      exact (mul_le_mul_of_nonneg_right ht1.le (norm_nonneg _)).trans_eq (one_mul _)
    rw [clarkeSecondOrderSubdiff_smul_right hD hf (hball hξ_ball).1 (ε m) d] at hM_mem
    rcases hM_mem with ⟨Hn, hHn_mem, rfl⟩
    refine ⟨ξ, hξ_ball, hξ_norm, Hn, hHn_mem, ?_⟩
    rw [map_smul, smul_eq_mul] at hrem
    simp only [smul_apply, map_smul, smul_eq_mul] at hrem
    linarith
  choose ξ hξ_ball hξ_norm Hseq hHseq hH_eq using hmvt
  have hξ_tend : Tendsto ξ atTop (𝓝 x) := tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) hξ_norm <| by
      simpa [norm_smul] using (hε_tend.abs.mul tendsto_const_nhds :
        Tendsto (fun m ↦ |ε m| * ‖d‖) atTop (𝓝 (|0| * ‖d‖)))
  obtain ⟨η₀, _, ψ, hψ_mono, hψ_tend⟩ := (isSeqCompact_preimage_closedBall_of_unit hB C)
    (x := fun m ↦ StrongDual.toWeakDual (Hseq m)) fun m ↦ by
      simpa [mem_preimage, StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall,
        dist_zero_right] using hC_bd (ξ m) (hball (hξ_ball m)).2 (Hseq m) (hHseq m)
  let H₀ : X →L[ℝ] ℝ := WeakDual.toStrongDual η₀
  rw [← (WeakDual.toWeakDual_toStrongDual η₀ : StrongDual.toWeakDual H₀ = η₀)] at hψ_tend
  have hH₀_mem : H₀ ∈ clarkeSecondOrderSubdiff f x d :=
    mem_clarkeSecondOrderSubdiff_of_tendsto_weakDual hD hf hx
      (hξ_tend.comp hψ_mono.tendsto_atTop) (fun k ↦ hHseq (ψ k)) hψ_tend
  have hHd_tend : Tendsto (fun k ↦ Hseq (ψ k) d) atTop (𝓝 (H₀ d)) :=
    (WeakDual.eval_continuous (𝕜 := ℝ) d).continuousAt.tendsto.comp hψ_tend
  let q : ℕ → ℝ := fun m ↦
    (f (x + ε m • d + (ε m) ^ 2 • (wBar + w m)) - f (x + ε m • d)) / (ε m) ^ 2
  have hq_tend : Tendsto q atTop (𝓝 (gateauxDeriv ℝ f x wBar)) := by
    have hdiff_q : Tendsto (fun m ↦ (1 / (ε m) ^ 2) •
        ((x + ε m • d + (ε m) ^ 2 • (wBar + w m)) - (x + ε m • d))) atTop (𝓝 wBar) := by
      have hw_add : Tendsto (fun m ↦ wBar + w m) atTop (𝓝 wBar) := by
        simpa using (tendsto_const_nhds (x := wBar)).add hw_tend
      refine hw_add.congr fun m ↦ ?_
      have hsq_ne : (ε m) ^ 2 ≠ 0 := (sq_pos_of_pos (hε_pos m)).ne'
      rw [add_sub_cancel_left, smul_smul, one_div_mul_cancel hsq_ne, one_smul]
    have hst := tendsto_inv_smul_sub_of_hasStrictFDerivAt (hf.hasStrictFDerivAt hD hx)
      (tendsto_secondOrder_curve x d wBar hε_tend hw_tend)
      (by simpa using (tendsto_const_nhds (x := x)).add (hε_tend.smul_const d)) hdiff_q
    exact hst.congr fun m ↦ by dsimp [q]; ring
  have hineq_m : ∀ m, 0 ≤ gateauxDeriv ℝ f x d + ε m * (q m + (1 / 2 : ℝ) * Hseq m d) := fun m ↦ by
    have hεm : 0 < ε m := hε_pos m
    have hsq_ne : (ε m) ^ 2 ≠ 0 := (sq_pos_of_pos hεm).ne'
    have hq_mul : (ε m) ^ 2 * q m =
        f (x + ε m • d + (ε m) ^ 2 • (wBar + w m)) - f (x + ε m • d) := by
      dsimp [q]; exact mul_div_cancel₀ _ hsq_ne
    have hprod : 0 ≤ ε m * (gateauxDeriv ℝ f x d + ε m * (q m + (1 / 2 : ℝ) * Hseq m d)) := by
      have hid : ε m * (gateauxDeriv ℝ f x d + ε m * (q m + (1 / 2 : ℝ) * Hseq m d)) =
          f (x + ε m • d + (ε m) ^ 2 • (wBar + w m)) - f x := by
        calc ε m * (gateauxDeriv ℝ f x d + ε m * (q m + (1 / 2 : ℝ) * Hseq m d))
            = ε m * gateauxDeriv ℝ f x d + (ε m) ^ 2 * q m +
                (1 / 2 : ℝ) * (ε m) ^ 2 * Hseq m d := by ring
          _ = ε m * gateauxDeriv ℝ f x d +
                (f (x + ε m • d + (ε m) ^ 2 • (wBar + w m)) - f (x + ε m • d)) +
                (f (x + ε m • d) - f x - ε m * gateauxDeriv ℝ f x d) := by
              rw [hq_mul, ← hH_eq m]
          _ = f (x + ε m • d + (ε m) ^ 2 • (wBar + w m)) - f x := by ring
      rw [hid]; linarith [hge m]
    exact nonneg_of_mul_nonneg_right hprod hεm
  have hsub_sum_tend : Tendsto (fun k ↦ q (ψ k) + (1 / 2 : ℝ) * Hseq (ψ k) d) atTop
      (𝓝 (gateauxDeriv ℝ f x wBar + (1 / 2 : ℝ) * H₀ d)) :=
    (hq_tend.comp hψ_mono.tendsto_atTop).add (tendsto_const_nhds.mul hHd_tend)
  have hd_nonneg : 0 ≤ gateauxDeriv ℝ f x d := by
    have htend1 : Tendsto (fun k ↦ gateauxDeriv ℝ f x d +
        ε (ψ k) * (q (ψ k) + (1 / 2 : ℝ) * Hseq (ψ k) d)) atTop
        (𝓝 (gateauxDeriv ℝ f x d + 0 * (gateauxDeriv ℝ f x wBar + (1 / 2 : ℝ) * H₀ d))) :=
      tendsto_const_nhds.add ((hε_tend.comp hψ_mono.tendsto_atTop).mul hsub_sum_tend)
    rw [zero_mul, add_zero] at htend1
    exact ge_of_tendsto htend1 (Eventually.of_forall fun k ↦ hineq_m (ψ k))
  have hd_zero : gateauxDeriv ℝ f x d = 0 := le_antisymm hd hd_nonneg
  have hsecond_nonneg : ∀ k, 0 ≤ q (ψ k) + (1 / 2 : ℝ) * Hseq (ψ k) d := fun k ↦ by
    have hk := hineq_m (ψ k)
    rw [hd_zero, zero_add] at hk
    exact nonneg_of_mul_nonneg_right hk (hε_pos (ψ k))
  have hlim_nonneg : 0 ≤ gateauxDeriv ℝ f x wBar + (1 / 2 : ℝ) * H₀ d :=
    ge_of_tendsto hsub_sum_tend (Eventually.of_forall hsecond_nonneg)
  have hH₀_le_sSup : H₀ d ≤
      sSup ((fun L : X →L[ℝ] ℝ ↦ L d) '' clarkeSecondOrderSubdiff f x d) :=
    le_csSup (bddAbove_image_clarkeSecondOrderSubdiff_apply hD hf hx d d) ⟨H₀, hH₀_mem, rfl⟩
  linarith

end LinearizedDescentSet

/-! ### Part 2: Lyusternik Characterization of Second-Order Tangent Variations to Null-Sets -/

section SecondOrderTangentZeroSet

/-- Restricting `{z : X | P z}` to an open set `D` containing `x` does not change
`secondOrderTangentVar` at `x`. -/
theorem secondOrderTangentVar_inter_open_eq {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {D : Set X} (hD : IsOpen D) {x : X} (hx : x ∈ D) (P : X → Prop) (d : X) :
    secondOrderTangentVar {z ∈ D | P z} x d = secondOrderTangentVar {z : X | P z} x d := by
  refine Subset.antisymm
    (secondOrderTangentVar_mono (Ω₁ := {z ∈ D | P z}) (Ω₂ := {z : X | P z}) (fun _ hz ↦ hz.2) x d)
    fun wBar hwBar ↦ ?_
  obtain ⟨ε, w, hε_pos, hε0, hw0, hP⟩ := mem_secondOrderTangentVar_iff.mp hwBar
  have hcurve := tendsto_secondOrder_curve x d wBar hε0 hw0
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hcurve.eventually (hD.mem_nhds hx))
  exact mem_secondOrderTangentVar_iff.mpr
    ⟨fun m ↦ ε (m + N), fun m ↦ w (m + N), fun m ↦ hε_pos (m + N),
      hε0.comp (tendsto_add_atTop_nat N), hw0.comp (tendsto_add_atTop_nat N),
      fun m ↦ ⟨hN (m + N) (Nat.le_add_left N m), hP (m + N)⟩⟩

section BanachNullSet

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Simplified characterization of `secondOrderTangentVar {z : X | H z = 0} x d` for a strictly
Fréchet differentiable mapping `H : X → Y` between Banach spaces with `H x = 0` and surjective
derivative `H'`: `wBar` belongs to the second-order tangent variation set if and only if
`H' d = 0` and `-(2 : ℝ) • H' wBar ∈ secondOrderWeakDirDeriv H x d`. -/
theorem mem_secondOrderTangentVar_zeroSet_iff_neg_two_smul {H : X → Y} {H' : X →L[ℝ] Y}
    {x d wBar : X} (hx0 : H x = 0) (hH : HasStrictFDerivAt H H' x)
    (hsurj : Function.Surjective H') :
    wBar ∈ secondOrderTangentVar {z : X | H z = 0} x d ↔
      H' d = 0 ∧ -(2 : ℝ) • H' wBar ∈ secondOrderWeakDirDeriv H x d := by
  have hfderiv : fderiv ℝ H x = H' := hH.hasFDerivAt.fderiv
  constructor
  · intro hwBar
    obtain ⟨ε, w, hε_pos, hε0, hw0, hHzero⟩ := mem_secondOrderTangentVar_iff.mp hwBar
    have hx_curve : Tendsto (fun n ↦ x + ε n • d + (ε n) ^ 2 • (wBar + w n)) atTop (𝓝 x) :=
      tendsto_secondOrder_curve x d wBar hε0 hw0
    have hd_zero : H' d = 0 := by
      have hdiff1 : Tendsto (fun n ↦ (1 / ε n) •
          ((x + ε n • d + (ε n) ^ 2 • (wBar + w n)) - x)) atTop (𝓝 d) := by
        have hd_lim : Tendsto (fun n ↦ d + ε n • (wBar + w n)) atTop (𝓝 d) := by
          simpa using (tendsto_const_nhds (x := d)).add
            (hε0.smul ((tendsto_const_nhds (x := wBar)).add hw0))
        refine hd_lim.congr fun n ↦ ?_
        have hne : ε n ≠ 0 := (hε_pos n).ne'
        have hsub1 : x + ε n • d + (ε n) ^ 2 • (wBar + w n) - x =
            ε n • (d + ε n • (wBar + w n)) := by
          simp only [smul_add, sq, mul_smul]; abel
        rw [hsub1, smul_smul, one_div_mul_cancel hne, one_smul]
      have h1 := tendsto_inv_smul_sub_of_hasStrictFDerivAt hH hx_curve
        (tendsto_const_nhds (x := x)) hdiff1
      have hzero_seq : (fun n ↦ (1 / ε n) •
          (H (x + ε n • d + (ε n) ^ 2 • (wBar + w n)) - H x)) = fun _ ↦ (0 : Y) := by
        ext n; rw [hHzero n, hx0, sub_self, smul_zero]
      rw [hzero_seq] at h1
      exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
    refine ⟨hd_zero, mem_secondOrderWeakDirDeriv_iff_exists_seq.mpr ⟨ε, hε_pos, hε0, ?_⟩⟩
    have hy_curve : Tendsto (fun n ↦ x + ε n • d) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add (hε0.smul_const d)
    have hdiff2 : Tendsto (fun n ↦ (1 / ((ε n) ^ 2 / 2)) •
        ((x + ε n • d) - (x + ε n • d + (ε n) ^ 2 • (wBar + w n)))) atTop
        (𝓝 (-(2 : ℝ) • wBar)) := by
      have hw_lim : Tendsto (fun n ↦ -(2 : ℝ) • (wBar + w n)) atTop (𝓝 (-(2 : ℝ) • wBar)) := by
        simpa using ((tendsto_const_nhds (x := wBar)).add hw0).const_smul (-(2 : ℝ))
      refine hw_lim.congr fun n ↦ ?_
      have hne : ε n ≠ 0 := (hε_pos n).ne'
      have hsub : (x + ε n • d) - (x + ε n • d + (ε n) ^ 2 • (wBar + w n)) =
          -((ε n) ^ 2 • (wBar + w n)) := by abel
      rw [hsub, smul_neg, smul_smul, ← neg_smul]
      congr 1; field_simp [hne]
    have h2 := tendsto_inv_smul_sub_of_hasStrictFDerivAt hH hy_curve hx_curve hdiff2
    rw [map_smul] at h2
    refine h2.congr fun n ↦ ?_
    change (1 / ((ε n) ^ 2 / 2)) • (H (x + ε n • d) - H _) = _
    rw [hHzero n, sub_zero, hx0, sub_zero, hfderiv, hd_zero, smul_zero, sub_zero, one_div_div]
  · rintro ⟨hd_zero, hmem_d2⟩
    obtain ⟨ε, hε_pos, hε0, htend_q⟩ := mem_secondOrderWeakDirDeriv_iff_exists_seq.mp hmem_d2
    simp only [hx0, sub_zero, hfderiv, hd_zero, smul_zero] at htend_q
    have htend_half : Tendsto (fun n ↦ (1 / (ε n) ^ 2) • H (x + ε n • d)) atTop
        (𝓝 (-(H' wBar))) := by
      have hsc := htend_q.const_smul (1 / 2 : ℝ)
      rw [smul_smul, show (1 / 2 : ℝ) * -(2 : ℝ) = -1 by norm_num, neg_one_smul] at hsc
      refine hsc.congr fun n ↦ ?_
      rw [smul_smul]; congr 1; ring
    let b : ℕ → X := fun n ↦ x + ε n • d + (ε n) ^ 2 • wBar
    have hb_tend : Tendsto b atTop (𝓝 x) := by
      simpa [b] using tendsto_secondOrder_curve x d wBar hε0
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : X)) atTop (𝓝 0))
    have hy_tend : Tendsto (fun n ↦ x + ε n • d) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add (hε0.smul_const d)
    have hdiff_b : Tendsto (fun n ↦ (1 / (ε n) ^ 2) • (H (b n) - H (x + ε n • d))) atTop
        (𝓝 (H' wBar)) :=
      tendsto_inv_smul_sub_of_hasStrictFDerivAt hH hb_tend hy_tend
        (t := fun n ↦ (ε n) ^ 2) (z := wBar) (tendsto_const_nhds.congr fun n ↦ by
          have hsq_ne : (ε n) ^ 2 ≠ 0 := (sq_pos_of_pos (hε_pos n)).ne'
          dsimp [b]; rw [add_sub_cancel_left, smul_smul, one_div_mul_cancel hsq_ne, one_smul])
    have hHb_div : Tendsto (fun n ↦ (1 / (ε n) ^ 2) • H (b n)) atTop (𝓝 0) := by
      have hsum := hdiff_b.add htend_half
      rw [add_neg_cancel] at hsum
      exact hsum.congr fun n ↦ by rw [← smul_add, sub_add_cancel]
    have hnorm_Hb_div : Tendsto (fun n ↦ ‖H (b n)‖ / (ε n) ^ 2) atTop (𝓝 0) := by
      simpa [norm_smul, div_eq_inv_mul] using hHb_div.norm
    have hrange : H'.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
    let f'symm := H'.nonlinearRightInverseOfSurjective hrange
    let c : ℝ≥0 := f'symm.nnNorm⁻¹ / 2
    have hf'symm_pos : 0 < f'symm.nnNorm :=
      H'.nonlinearRightInverseOfSurjective_nnNorm_pos hrange
    have hf'symm_real : (0 : ℝ) < f'symm.nnNorm := NNReal.coe_pos.mpr hf'symm_pos
    have hc_pos : 0 < c := half_pos (inv_pos.mpr hf'symm_pos)
    obtain ⟨s, hs_nhds, hs_approx⟩ := hH.approximates_deriv_on_nhds (Or.inr hc_pos)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs_nhds
    let ρ : ℕ → ℝ := fun n ↦ 2 * (f'symm.nnNorm : ℝ) * ‖H (b n)‖
    have hρ_div_tend : Tendsto (fun n ↦ ρ n / (ε n) ^ 2) atTop (𝓝 0) := by
      have hmul := tendsto_const_nhds (x := 2 * (f'symm.nnNorm : ℝ)).mul hnorm_Hb_div
      rw [mul_zero] at hmul
      exact hmul.congr fun n ↦ by dsimp [ρ]; ring
    have hρ_tend : Tendsto ρ atTop (𝓝 0) := by
      have hsq : Tendsto (fun n ↦ (ε n) ^ 2) atTop (𝓝 0) := by simpa using hε0.pow 2
      have hmul := hρ_div_tend.mul hsq
      rw [mul_zero] at hmul
      exact hmul.congr fun n ↦ div_mul_cancel₀ _ (sq_pos_of_pos (hε_pos n)).ne'
    have hrad_tend : Tendsto (fun n ↦ dist (b n) x + ρ n) atTop (𝓝 0) := by
      simpa using (tendsto_iff_dist_tendsto_zero.mp hb_tend).add hρ_tend
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hrad_tend.eventually (gt_mem_nhds hr))
    have hsol : ∀ m : ℕ, ∃ z ∈ Metric.closedBall (b (m + N)) (ρ (m + N)), H z = 0 := fun m ↦ by
      let n : ℕ := m + N
      have hcb_sub : Metric.closedBall (b n) (ρ n) ⊆ s := fun z hz ↦ hball <| by
        rw [Metric.mem_ball]
        calc dist z x ≤ dist z (b n) + dist (b n) x := dist_triangle z (b n) x
          _ ≤ ρ n + dist (b n) x := add_le_add_left (Metric.mem_closedBall.mp hz) _
          _ = dist (b n) x + ρ n := add_comm _ _
          _ < r := hN n (Nat.le_add_left N m)
      have hρ_nonneg : 0 ≤ ρ n := by dsimp [ρ]; positivity
      have hsurj_ball := hs_approx.surjOn_closedBall_of_nonlinearRightInverse
        f'symm hρ_nonneg hcb_sub
      have hrad_eq : ((f'symm.nnNorm : ℝ)⁻¹ - (c : ℝ)) * ρ n = ‖H (b n)‖ := by
        have hc_coe : (c : ℝ) = (f'symm.nnNorm : ℝ)⁻¹ / 2 := rfl
        rw [hc_coe]; dsimp [ρ]; field_simp [hf'symm_real.ne']; ring
      have hzero_mem : (0 : Y) ∈
          Metric.closedBall (H (b n)) (((f'symm.nnNorm : ℝ)⁻¹ - (c : ℝ)) * ρ n) := by
        rw [hrad_eq, Metric.mem_closedBall, dist_zero_left]
      exact hsurj_ball hzero_mem
    choose z hz_mem hz_zero using hsol
    refine mem_secondOrderTangentVar_iff.mpr
      ⟨fun m ↦ ε (m + N), fun m ↦ (1 / (ε (m + N)) ^ 2) • (z m - b (m + N)),
        fun m ↦ hε_pos (m + N), hε0.comp (tendsto_add_atTop_nat N), ?_, fun m ↦ ?_⟩
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (hρ_div_tend.comp (tendsto_add_atTop_nat N))
      have hsq_pos : 0 < (ε (m + N)) ^ 2 := sq_pos_of_pos (hε_pos (m + N))
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right
        (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hz_mem m)) hsq_pos.le
    · have hsq_ne : (ε (m + N)) ^ 2 ≠ 0 := (sq_pos_of_pos (hε_pos (m + N))).ne'
      have heq : x + ε (m + N) • d +
          (ε (m + N)) ^ 2 • (wBar + (1 / (ε (m + N)) ^ 2) • (z m - b (m + N))) = z m := by
        dsimp [b]
        rw [smul_add, smul_smul, mul_one_div_cancel hsq_ne, one_smul]; abel
      change H (x + ε (m + N) • d +
        (ε (m + N)) ^ 2 • (wBar + (1 / (ε (m + N)) ^ 2) • (z m - b (m + N)))) = 0
      rw [heq]; exact hz_zero m

/-- Lyusternik-type characterization of the second-order tangent variation set to `{z | H z = 0}`
at `x` (`H x = 0`) for a strictly Fréchet differentiable mapping `H : X → Y` between Banach spaces
with surjective derivative `H'`: `wBar ∈ secondOrderTangentVar {z | H z = 0} x d` if and only if
`H' d = 0`, `secondOrderWeakDirDeriv H x d` is nonempty, and
`0 ∈ (fun y ↦ H' wBar + y) '' ((1 / 2) • secondOrderWeakDirDeriv H x d)`. -/
theorem mem_secondOrderTangentVar_zeroSet_iff {H : X → Y} {H' : X →L[ℝ] Y} {x d wBar : X}
    (hx0 : H x = 0) (hH : HasStrictFDerivAt H H' x) (hsurj : Function.Surjective H') :
    wBar ∈ secondOrderTangentVar {z : X | H z = 0} x d ↔
      H' d = 0 ∧ (secondOrderWeakDirDeriv H x d).Nonempty ∧
        (0 : Y) ∈ (fun y ↦ H' wBar + y) '' ((1 / 2 : ℝ) • secondOrderWeakDirDeriv H x d) := by
  rw [mem_secondOrderTangentVar_zeroSet_iff_neg_two_smul hx0 hH hsurj]
  refine and_congr_right' ⟨fun hmem ↦ ⟨⟨_, hmem⟩, ?_⟩, ?_⟩
  · refine ⟨-(H' wBar), ⟨-(2 : ℝ) • H' wBar, hmem, ?_⟩, add_neg_cancel (H' wBar)⟩
    dsimp only
    rw [smul_smul, show (1 / 2 : ℝ) * -(2 : ℝ) = -1 by norm_num, neg_one_smul]
  · rintro ⟨_, _, ⟨z, hz, rfl⟩, hsum⟩
    have hz_eq : z = -(2 : ℝ) • H' wBar := by
      have h1 : (1 / 2 : ℝ) • z = -(H' wBar) := eq_neg_of_add_eq_zero_right hsum
      have h2 := congrArg ((2 : ℝ) • ·) h1
      simpa [smul_smul, neg_smul] using h2
    rwa [← hz_eq]

/-- Domain-restricted Lyusternik characterization of `secondOrderTangentVar {z ∈ D | H z = 0} x d`
on an open set `D` containing `x` (`H x = 0`). -/
theorem mem_secondOrderTangentVar_inter_zeroSet_iff {D : Set X} {H : X → Y} {H' : X →L[ℝ] Y}
    {x d wBar : X} (hD : IsOpen D) (hx : x ∈ D) (hx0 : H x = 0) (hH : HasStrictFDerivAt H H' x)
    (hsurj : Function.Surjective H') :
    wBar ∈ secondOrderTangentVar {z ∈ D | H z = 0} x d ↔
      H' d = 0 ∧ (secondOrderWeakDirDeriv H x d).Nonempty ∧
        (0 : Y) ∈ (fun y ↦ H' wBar + y) '' ((1 / 2 : ℝ) • secondOrderWeakDirDeriv H x d) := by
  rw [secondOrderTangentVar_inter_open_eq hD hx, mem_secondOrderTangentVar_zeroSet_iff hx0 hH hsurj]

/-- Simplified domain-restricted characterization of `secondOrderTangentVar {z ∈ D | H z = 0} x d`
on an open set `D` containing `x` (`H x = 0`). -/
theorem mem_secondOrderTangentVar_inter_zeroSet_iff_neg_two_smul {D : Set X} {H : X → Y}
    {H' : X →L[ℝ] Y} {x d wBar : X} (hD : IsOpen D) (hx : x ∈ D) (hx0 : H x = 0)
    (hH : HasStrictFDerivAt H H' x) (hsurj : Function.Surjective H') :
    wBar ∈ secondOrderTangentVar {z ∈ D | H z = 0} x d ↔
      H' d = 0 ∧ -(2 : ℝ) • H' wBar ∈ secondOrderWeakDirDeriv H x d := by
  rw [secondOrderTangentVar_inter_open_eq hD hx,
    mem_secondOrderTangentVar_zeroSet_iff_neg_two_smul hx0 hH hsurj]

end BanachNullSet

end SecondOrderTangentZeroSet

/-! ### Part 3: Constrained Multiobjective Problem Foundations and Critical/Regular Directions -/

section ConstrainedMultiobjectiveFoundations

section FeasibleAndEfficiency

/-- Feasible set `{x ∈ D | G x ∈ Q ∧ H x = 0}` of the constrained optimization problem `(P)`. -/
def constrainedFeasibleSet {X Y Z : Type*} [Zero Y] (D : Set X) (G : X → Z) (Q : Set Z)
    (H : X → Y) : Set X :=
  {x ∈ D | G x ∈ Q ∧ H x = 0}

/-- Definitional unfolding of `constrainedFeasibleSet`. -/
theorem constrainedFeasibleSet_def {X Y Z : Type*} [Zero Y] (D : Set X) (G : X → Z) (Q : Set Z)
    (H : X → Y) : constrainedFeasibleSet D G Q H = {x ∈ D | G x ∈ Q ∧ H x = 0} :=
  rfl

/-- Membership characterization for `constrainedFeasibleSet`. -/
@[simp, grind =]
theorem mem_constrainedFeasibleSet_iff {X Y Z : Type*} [Zero Y] {D : Set X} {G : X → Z}
    {Q : Set Z} {H : X → Y} {x : X} :
    x ∈ constrainedFeasibleSet D G Q H ↔ x ∈ D ∧ G x ∈ Q ∧ H x = 0 :=
  Iff.rfl

/-- Decomposition `constrainedFeasibleSet D G Q H = D ∩ Q₁ ∩ Q₂` into `Q₁ = {x ∈ D | G x ∈ Q}`
and `Q₂ = {x ∈ D | H x = 0}`. -/
theorem constrainedFeasibleSet_eq_inter {X Y Z : Type*} [Zero Y] (D : Set X) (G : X → Z)
    (Q : Set Z) (H : X → Y) :
    constrainedFeasibleSet D G Q H = D ∩ {x ∈ D | G x ∈ Q} ∩ {x ∈ D | H x = 0} := by
  ext x; simp only [mem_constrainedFeasibleSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto

/-- Characterization of weak Pareto efficiency on `constrainedFeasibleSet D G Q H` for objective
components `f : Fin m → X → ℝ` via nonexistence of a feasible point with `f j x - f j xHat < 0`
for all `j : Fin m`. -/
theorem isWeaklyEfficient_constrainedFeasibleSet_iff {X Y Z : Type*} [Zero Y] {m : ℕ}
    {D : Set X} {G : X → Z} {Q : Set Z} {H : X → Y} {f : Fin m → X → ℝ} {xHat : X} :
    Multiobjective.IsWeaklyEfficient (constrainedFeasibleSet D G Q H) (fun x j ↦ f j x) xHat ↔
      xHat ∈ constrainedFeasibleSet D G Q H ∧
        ¬ ∃ x ∈ constrainedFeasibleSet D G Q H, ∀ j : Fin m, f j x - f j xHat < 0 := by
  rw [Multiobjective.isWeaklyEfficient_iff]
  simp only [Multiobjective.stronglyDominates_iff, not_exists, not_and, sub_neg]

/-- Necessary variation condition at a weak Pareto efficient solution `xHat` of `(P)`: the
intersection of the second-order descent variations of `f j`, the second-order admissible
variations of `{x ∈ D | G x ∈ Q}`, and the second-order tangent variations of
`{x ∈ D | H x = 0}` is empty along every direction `d : X`. -/
theorem iInter_secondOrderDescentVar_inter_eq_empty {X Y Z : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [Zero Y] {m : ℕ}
    {D : Set X} {G : X → Z} {Q : Set Z} {H : X → Y} {f : Fin m → X → ℝ} {xHat : X}
    (hEff : Multiobjective.IsWeaklyEfficient (constrainedFeasibleSet D G Q H)
      (fun x j ↦ f j x) xHat) (d : X) :
    (⋂ j : Fin m, secondOrderDescentVar D (f j) xHat d) ∩
      secondOrderAdmissibleVar {x ∈ D | G x ∈ Q} xHat d ∩
      secondOrderTangentVar {x ∈ D | H x = 0} xHat d = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro wBar ⟨⟨hw_desc, hw_adm⟩, hw_tan⟩
  rw [Set.mem_iInter] at hw_desc
  obtain ⟨ε_adm, hε_adm_pos, h_adm⟩ := mem_secondOrderAdmissibleVar_iff.mp hw_adm
  obtain ⟨ε, w, hε_pos, hε0, hw0, h_tan⟩ := mem_secondOrderTangentVar_iff.mp hw_tan
  have hw_norm_tend : Tendsto (fun n ↦ ‖w n‖) atTop (𝓝 0) := by simpa using hw0.norm
  have hev_adm : ∀ᶠ n in atTop,
      xHat + ε n • d + (ε n) ^ 2 • (wBar + w n) ∈ {x ∈ D | G x ∈ Q} := by
    filter_upwards [hε0.eventually (Iio_mem_nhds hε_adm_pos),
      hw_norm_tend.eventually (Iio_mem_nhds hε_adm_pos)] with n hε_lt hw_lt
    exact h_adm (ε n) ⟨hε_pos n, hε_lt⟩ (w n) hw_lt
  have hev_desc : ∀ᶠ n in atTop, ∀ j : Fin m,
      f j (xHat + ε n • d + (ε n) ^ 2 • (wBar + w n)) < f j xHat := by
    rw [Filter.eventually_all]
    intro j
    obtain ⟨ε_j, hε_j_pos, h_j⟩ := mem_secondOrderDescentVar_iff.mp (hw_desc j)
    filter_upwards [hε0.eventually (Iio_mem_nhds hε_j_pos),
      hw_norm_tend.eventually (Iio_mem_nhds hε_j_pos)] with n hε_lt hw_lt
    exact (h_j (ε n) ⟨hε_pos n, hε_lt⟩ (w n) hw_lt).2
  obtain ⟨n, hn_adm, hn_desc⟩ := (hev_adm.and hev_desc).exists
  have hxn_feas : xHat + ε n • d + (ε n) ^ 2 • (wBar + w n) ∈
      constrainedFeasibleSet D G Q H :=
    mem_constrainedFeasibleSet_iff.mpr ⟨hn_adm.1, hn_adm.2, (h_tan n).2⟩
  exact hEff.not_stronglyDominates hxn_feas (Multiobjective.stronglyDominates_iff.mpr hn_desc)

end FeasibleAndEfficiency

section AdmissibleAndProductCalculus

/-- Restricting `{x : X | P x}` to an open set `D` containing `xHat` does not change
`secondOrderAdmissibleVar` at `xHat`. -/
theorem secondOrderAdmissibleVar_inter_open_eq {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {D : Set X} (hD : IsOpen D) {xHat : X} (hx : xHat ∈ D) (P : X → Prop)
    (d : X) :
    secondOrderAdmissibleVar {x ∈ D | P x} xHat d =
      secondOrderAdmissibleVar {x : X | P x} xHat d := by
  refine Subset.antisymm
    (secondOrderAdmissibleVar_mono (Ω₁ := {x ∈ D | P x}) (Ω₂ := {x : X | P x})
      (fun _ hz ↦ hz.2) xHat d)
    fun wBar hwBar ↦ ?_
  obtain ⟨ε₁, hε₁, hm₁⟩ := mem_secondOrderAdmissibleVar_iff.mp hwBar
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD xHat hx
  let M : ℝ := ‖d‖ + ‖wBar‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let εBar : ℝ := min (min ε₁ 1) (r / M)
  have hεBar : 0 < εBar := lt_min (lt_min hε₁ zero_lt_one) (div_pos hr hM)
  refine mem_secondOrderAdmissibleVar_iff.mpr ⟨εBar, hεBar, fun ε hε w hw ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt1 : ε < 1 := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε_ltε₁ : ε < ε₁ := hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε_ltM : ε < r / M := hε.2.trans_le (min_le_right _ _)
  have hw_lt1 : ‖w‖ < 1 := hw.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hw_ltε₁ : ‖w‖ < ε₁ := hw.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨hball ?_, hm₁ ε ⟨hε_pos, hε_ltε₁⟩ w hw_ltε₁⟩
  rw [Metric.mem_ball, dist_eq_norm, show xHat + ε • d + ε ^ 2 • (wBar + w) - xHat =
    ε • d + ε ^ 2 • (wBar + w) by abel]
  have hε_sq_le : ε ^ 2 ≤ ε := by nlinarith
  have hww : ‖wBar + w‖ ≤ ‖wBar‖ + 1 := (norm_add_le wBar w).trans (by linarith)
  calc ‖ε • d + ε ^ 2 • (wBar + w)‖
      ≤ ‖ε • d‖ + ‖ε ^ 2 • (wBar + w)‖ := norm_add_le _ _
    _ = ε * ‖d‖ + ε ^ 2 * ‖wBar + w‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hε_pos.le,
          Real.norm_of_nonneg (sq_nonneg ε)]
    _ ≤ ε * ‖d‖ + ε * (‖wBar‖ + 1) := by nlinarith [norm_nonneg (wBar + w)]
    _ = ε * M := by dsimp [M]; ring
    _ < (r / M) * M := mul_lt_mul_of_pos_right hε_ltM hM
    _ = r := div_mul_cancel₀ r hM.ne'

/-- On an open set `D` containing `xHat`, `secondOrderAdmissibleVar {x ∈ D | x ∈ Q} xHat d`
equals `secondOrderInteriorSet Q xHat d`. -/
theorem secondOrderAdmissibleVar_inter_eq_secondOrderInteriorSet {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {D Q : Set X} (hD : IsOpen D) {xHat : X}
    (hx : xHat ∈ D) (d : X) :
    secondOrderAdmissibleVar {x ∈ D | x ∈ Q} xHat d = secondOrderInteriorSet Q xHat d := by
  rw [secondOrderAdmissibleVar_inter_open_eq hD hx,
    ← secondOrderInteriorSet_eq_secondOrderAdmissibleVar]
  rfl

/-- Product reduction for `secondOrderInteriorSet` on `Set.univ ×ˢ Q` in `X × Z`. -/
theorem secondOrderInteriorSet_univ_prod {X Z : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Q : Set Z) (xHat dx : X) (zHat dz : Z) :
    secondOrderInteriorSet (Set.univ ×ˢ Q) (xHat, zHat) (dx, dz) =
      Set.univ ×ˢ secondOrderInteriorSet Q zHat dz := by
  rw [secondOrderInteriorSet_eq_secondOrderAdmissibleVar,
    secondOrderInteriorSet_eq_secondOrderAdmissibleVar]
  ext ⟨wx, wz⟩
  simp only [Set.mem_prod, Set.mem_univ, true_and, mem_secondOrderAdmissibleVar_iff]
  constructor
  · rintro ⟨εBar, hεBar, hmem⟩
    refine ⟨εBar, hεBar, fun ε hε w hw ↦ ?_⟩
    have hw_prod : ‖((0 : X), w)‖ < εBar := by simpa [Prod.norm_def] using hw
    simpa using hmem ε hε ((0 : X), w) hw_prod
  · rintro ⟨εBar, hεBar, hmem⟩
    refine ⟨εBar, hεBar, fun ε hε w hw ↦ ?_⟩
    have hw_snd : ‖w.2‖ < εBar := (norm_snd_le w).trans_lt hw
    simpa using hmem ε hε w.2 hw_snd

/-- Product reduction for `dualNormalCone` on `Set.univ ×ˢ Q` in `X × Z`. -/
theorem dualNormalCone_univ_prod {X Z : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Q : Set Z) (xHat : X) (zHat : Z) :
    dualNormalCone (Set.univ ×ˢ Q) (xHat, zHat) =
      {p : StrongDual ℝ (X × Z) |
        p.comp (.inl ℝ X Z) = 0 ∧ p.comp (.inr ℝ X Z) ∈ dualNormalCone Q zHat} := by
  ext p
  simp only [Set.mem_ofPred_eq, mem_dualNormalCone_iff, Set.mem_prod, Set.mem_univ, true_and]
  constructor
  · rintro ⟨hzHat, hp⟩
    refine ⟨?_, hzHat, fun z hz ↦ ?_⟩
    · ext v
      have hle : p.comp (.inl ℝ X Z) v ≤ 0 := by
        simpa using hp (xHat + v, zHat) hzHat
      have hneg : p (-ContinuousLinearMap.inl ℝ X Z v) ≤ 0 := by
        simpa [sub_eq_add_neg] using hp (xHat - v, zHat) hzHat
      rw [map_neg, neg_nonpos] at hneg
      exact le_antisymm hle hneg
    · simpa using hp (xHat, z) hz
  · rintro ⟨hp_inl, hzHat, hp_inr⟩
    refine ⟨hzHat, fun ⟨x, z⟩ hz ↦ ?_⟩
    have hdecomp : ((x, z) - (xHat, zHat) : X × Z) =
        ContinuousLinearMap.inl ℝ X Z (x - xHat) +
          ContinuousLinearMap.inr ℝ X Z (z - zHat) := by ext <;> simp
    rw [hdecomp, map_add]
    have h1 : p (ContinuousLinearMap.inl ℝ X Z (x - xHat)) = 0 := by
      change (p.comp (.inl ℝ X Z)) (x - xHat) = 0
      rw [hp_inl]; rfl
    rw [h1, zero_add]
    exact hp_inr z hz

/-- Product reduction for `posCone` of `((Set.univ : Set X) ×ˢ Q) - {(xHat, zHat)}`. -/
theorem posCone_univ_prod_sub {X Z : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Z] [Module ℝ Z] (Q : Set Z) (xHat : X) (zHat : Z) :
    posCone (((Set.univ : Set X) ×ˢ Q) - {(xHat, zHat)}) = Set.univ ×ˢ posCone (Q - {zHat}) := by
  ext ⟨vx, vz⟩
  simp only [Set.mem_prod, Set.mem_univ, true_and, mem_posCone_iff, Set.sub_singleton,
    Set.mem_image]
  constructor
  · rintro ⟨t, ht, _, ⟨⟨x, z⟩, hz, rfl⟩, hEq⟩
    exact ⟨t, ht, z - zHat, ⟨z, hz, rfl⟩, congrArg Prod.snd hEq⟩
  · rintro ⟨t, ht, _, ⟨z, hz, rfl⟩, hvz⟩
    refine ⟨t, ht, (xHat + (1 / t) • vx, z) - (xHat, zHat),
      ⟨(xHat + (1 / t) • vx, z), hz, rfl⟩, ?_⟩
    ext
    · dsimp
      rw [add_sub_cancel_left, smul_smul, mul_one_div_cancel ht.ne', one_smul]
    · exact hvz

/-- Product reduction for the closure of `posCone (((Set.univ : Set X) ×ˢ Q) - {(xHat, zHat)})`. -/
theorem closure_posCone_univ_prod_sub {X Z : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Q : Set Z) (xHat : X) (zHat : Z) :
    closure (posCone (((Set.univ : Set X) ×ˢ Q) - {(xHat, zHat)})) =
      Set.univ ×ˢ closure (posCone (Q - {zHat})) := by
  rw [posCone_univ_prod_sub, closure_prod_eq, closure_univ]

end AdmissibleAndProductCalculus

section CriticalAndRegularDirections

private lemma zero_mem_secondOrderWeakDirDeriv_zero {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (H : X → Y) (x : X) :
    (0 : Y) ∈ secondOrderWeakDirDeriv H x 0 := by
  refine mem_secondOrderWeakDirDeriv_iff_exists_seq.mpr
    ⟨fun n : ℕ ↦ 1 / ((n : ℝ) + 1), fun n ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : Y)) atTop (𝓝 0))

/-- Set of critical directions `𝒞(xHat)` of problem `(P)` at `xHat : X`: all directions `d : X`
satisfying `gateauxDeriv ℝ (f j) xHat d ≤ 0` for every `j : Fin m`, `fderiv ℝ H xHat d = 0`, and
`fderiv ℝ G xHat d ∈ closure (posCone (Q - {G xHat}))`. -/
def criticalDirections {X Y Z : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {m : ℕ} (f : Fin m → X → ℝ) (H : X → Y) (G : X → Z) (Q : Set Z) (xHat : X) : Set X :=
  {d : X | (∀ j : Fin m, gateauxDeriv ℝ (f j) xHat d ≤ 0) ∧
    fderiv ℝ H xHat d = 0 ∧ fderiv ℝ G xHat d ∈ closure (posCone (Q - {G xHat}))}

/-- Definitional unfolding of `criticalDirections`. -/
theorem criticalDirections_def {X Y Z : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {m : ℕ} (f : Fin m → X → ℝ) (H : X → Y) (G : X → Z) (Q : Set Z) (xHat : X) :
    criticalDirections f H G Q xHat =
      {d : X | (∀ j : Fin m, gateauxDeriv ℝ (f j) xHat d ≤ 0) ∧
        fderiv ℝ H xHat d = 0 ∧ fderiv ℝ G xHat d ∈ closure (posCone (Q - {G xHat}))} :=
  rfl

/-- Membership characterization for `VariationalAnalysis.criticalDirections`. -/
@[simp, grind =]
theorem mem_criticalDirections_iff {X Y Z : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {m : ℕ} {f : Fin m → X → ℝ} {H : X → Y} {G : X → Z} {Q : Set Z} {xHat d : X} :
    d ∈ criticalDirections f H G Q xHat ↔
      (∀ j : Fin m, gateauxDeriv ℝ (f j) xHat d ≤ 0) ∧
        fderiv ℝ H xHat d = 0 ∧ fderiv ℝ G xHat d ∈ closure (posCone (Q - {G xHat})) :=
  Iff.rfl

/-- Whenever `G xHat ∈ Q`, `0` is a critical direction of `(P)` at `xHat`. -/
theorem zero_mem_criticalDirections {X Y Z : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {m : ℕ} {f : Fin m → X → ℝ} {H : X → Y} {G : X → Z} {Q : Set Z} {xHat : X}
    (hz : G xHat ∈ Q) : (0 : X) ∈ criticalDirections f H G Q xHat := by
  rw [mem_criticalDirections_iff]
  refine ⟨fun _ ↦ by simp, map_zero _, ?_⟩
  rw [map_zero]
  refine subset_closure (subset_posCone _ ?_)
  simpa using Set.sub_mem_sub hz (Set.mem_singleton (G xHat))

/-- Characterization of critical directions for problem `(P₁)` where `G = id`. -/
theorem mem_criticalDirections_id_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {m : ℕ} {f : Fin m → X → ℝ} {H : X → Y} {Q : Set X} {xHat d : X} :
    d ∈ criticalDirections f H (fun x : X ↦ x) Q xHat ↔
      (∀ j : Fin m, gateauxDeriv ℝ (f j) xHat d ≤ 0) ∧
        fderiv ℝ H xHat d = 0 ∧ d ∈ closure (posCone (Q - {xHat})) := by
  rw [mem_criticalDirections_iff, fderiv_fun_id, ContinuousLinearMap.id_apply]

/-- Regularity of a direction `d : X` at `xHat : X` for problem `(P)`: `H''(xHat; d)`,
`G''(xHat; d)`, and `Q°(G xHat, G'(xHat) d)` are all nonempty. -/
def IsRegularDirection {X Y Z : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    (H : X → Y) (G : X → Z) (Q : Set Z) (xHat d : X) : Prop :=
  (secondOrderWeakDirDeriv H xHat d).Nonempty ∧
    (secondOrderWeakDirDeriv G xHat d).Nonempty ∧
    (secondOrderInteriorSet Q (G xHat) (fderiv ℝ G xHat d)).Nonempty

/-- Definitional unfolding of `IsRegularDirection`. -/
theorem isRegularDirection_def {X Y Z : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    (H : X → Y) (G : X → Z) (Q : Set Z) (xHat d : X) :
    IsRegularDirection H G Q xHat d ↔
      (secondOrderWeakDirDeriv H xHat d).Nonempty ∧
        (secondOrderWeakDirDeriv G xHat d).Nonempty ∧
        (secondOrderInteriorSet Q (G xHat) (fderiv ℝ G xHat d)).Nonempty :=
  Iff.rfl

/-- Logical characterization for `VariationalAnalysis.IsRegularDirection`. -/
@[simp, grind =]
theorem isRegularDirection_iff {X Y Z : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {H : X → Y} {G : X → Z} {Q : Set Z} {xHat d : X} :
    IsRegularDirection H G Q xHat d ↔
      (secondOrderWeakDirDeriv H xHat d).Nonempty ∧
        (secondOrderWeakDirDeriv G xHat d).Nonempty ∧
        (secondOrderInteriorSet Q (G xHat) (fderiv ℝ G xHat d)).Nonempty :=
  Iff.rfl

/-- When `Q` is convex with nonempty interior and `G xHat ∈ Q`, `0` is a regular direction at
`xHat`. -/
theorem isRegularDirection_zero {X Y Z : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {H : X → Y} {G : X → Z} {Q : Set Z} {xHat : X}
    (hQ_conv : Convex ℝ Q) (hQ_int : (interior Q).Nonempty) (hz : G xHat ∈ Q) :
    IsRegularDirection H G Q xHat 0 := by
  rw [isRegularDirection_iff, map_zero]
  exact ⟨⟨0, zero_mem_secondOrderWeakDirDeriv_zero H xHat⟩,
    ⟨0, zero_mem_secondOrderWeakDirDeriv_zero G xHat⟩,
    (secondOrderInteriorSet_zero_right hQ_conv hQ_int hz).2⟩

/-- Characterization of regular directions for problem `(P₁)` where `G = id`. -/
theorem isRegularDirection_id_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {H : X → Y} {Q : Set X} {xHat d : X} :
    IsRegularDirection H (fun x : X ↦ x) Q xHat d ↔
      (secondOrderWeakDirDeriv H xHat d).Nonempty ∧ (secondOrderInteriorSet Q xHat d).Nonempty := by
  rw [isRegularDirection_iff, fderiv_fun_id, ContinuousLinearMap.id_apply]
  have hid_ne : (secondOrderWeakDirDeriv (fun x : X ↦ x) xHat d).Nonempty := by
    refine ⟨0, mem_secondOrderWeakDirDeriv_iff_exists_seq.mpr
      ⟨fun n : ℕ ↦ 1 / ((n : ℝ) + 1), fun n ↦ by positivity,
        tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩⟩
    rw [fderiv_fun_id, ContinuousLinearMap.id_apply]
    simp [add_sub_cancel_left]
  exact ⟨fun ⟨hH, _, hQ⟩ ↦ ⟨hH, hQ⟩, fun ⟨hH, hQ⟩ ↦ ⟨hH, hid_ne, hQ⟩⟩

end CriticalAndRegularDirections

end ConstrainedMultiobjectiveFoundations

end Papers.arxiv_1909_09795
