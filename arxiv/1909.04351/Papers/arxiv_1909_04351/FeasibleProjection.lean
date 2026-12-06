module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Licio Romao, Kostas Margellos, Giuseppe
   Notarstefano, Antonis Papachristodoulou, "Subgradient averaging for multi-agent optimisation
   with different constraint sets", arXiv:1909.04351v2, https://arxiv.org/abs/1909.04351. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1909_04351.Defs
public import Papers.arxiv_1909_04351.ProblemDefs

/-!
# Feasible Projections and Comparison Bounds for Subgradient Averaging

This module formalizes the feasible projection construction, diameter bounds, and same-index
comparison inequality for distributed subgradient averaging with distinct local constraint sets:
1. Interior closed-ball existence (`exists_closedBall_subset_feasibleSet`), union diameter bound
   (`exists_union_diam_bound`, `norm_sub_diam_bound`), `infDistSum`, and `feasibleAvg` with
   `feasibleAvg_mem_feasibleSet`, `norm_consensusAvg_sub_feasibleAvg`, and
   `infDistSum_consensusAvg_le`.
2. Index-shift counterexample (`lemma3_i_literal_counterexample`) and repaired same-index feasible
   comparison bounds (`sum_norm_sub_feasibleAvg_le_sharp`, `sum_norm_sub_feasibleAvg_le`).

## Main declarations

* `exists_closedBall_subset_feasibleSet`, `exists_union_diam_bound`, `infDistSum`,
  `infDistSum_nonneg`, `feasibleAvg`, `feasibleAvg_mem_feasibleSet`,
  `norm_consensusAvg_sub_feasibleAvg`, `infDistSum_consensusAvg_le`, `norm_sub_diam_bound`.
* `lemma3_i_literal_counterexample`, `sum_norm_sub_feasibleAvg_le_sharp`,
  `sum_norm_sub_feasibleAvg_le`.

## Source correspondence

Formalizes the feasible-projection construction (Equations (20)–(22)) and Lemma 3(i) in
Appendix 7.4 of Romao, Margellos, Notarstefano, and Papachristodoulou (`arXiv:1909.04351v2`).

## Formalization notes

Appendix 7.4 (Lemma 3(i)) states the feasible-projection comparison bound with iterate time `k + 1`
on the left and projection time `k` on the right, which fails in general
(`lemma3_i_literal_counterexample`). Matching the time index (`k` on both sides) yields
`sum_norm_sub_feasibleAvg_le_sharp` and `sum_norm_sub_feasibleAvg_le`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_1909_04351

/-! ### 1. Feasible Projection and Diameter Bounds -/

section FeasibleProjection

/-- Since `feasibleSet X` has nonempty interior under `ConvexCompactProblem f X`, it contains a
closed Euclidean ball of strictly positive radius. -/
theorem exists_closedBall_subset_feasibleSet {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} (h : ConvexCompactProblem f X) :
    ∃ xbar : EuclideanSpace ℝ (Fin n), ∃ ρ > 0,
      Metric.closedBall xbar ρ ⊆ feasibleSet X := by
  obtain ⟨xbar, hxbar⟩ := h.interior_nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior xbar hxbar
  exact ⟨xbar, ε / 2, half_pos hε,
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans (hball.trans interior_subset)⟩

/-- Every finite family of compact subsets of `ℝⁿ` has a finite nonnegative diameter bound on its
union. -/
theorem exists_union_diam_bound {m n : ℕ} {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hX : ∀ i, IsCompact (X i)) :
    ∃ D ≥ 0, ∀ u ∈ ⋃ i, X i, ∀ w ∈ ⋃ i, X i, ‖u - w‖ ≤ D := by
  obtain ⟨C, hC⟩ := (isCompact_iUnion hX).isBounded.exists_norm_le
  refine ⟨max (2 * C) 0, le_max_right _ _, fun u hu w hw ↦ ?_⟩
  calc ‖u - w‖ ≤ ‖u‖ + ‖w‖ := norm_sub_le u w
    _ ≤ C + C := add_le_add (hC u hu) (hC w hw)
    _ ≤ max (2 * C) 0 := by rw [← two_mul]; exact le_max_left _ _

/-- Sum of Euclidean distances from `v` to the local constraint sets `X i`. -/
@[expose] noncomputable def infDistSum {m n : ℕ} (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, Metric.infDist v (X i)

/-- Definitional unfolding of `infDistSum`. -/
theorem infDistSum_def {m n : ℕ} (X : Fin m → Set (EuclideanSpace ℝ (Fin n))) :
    infDistSum X = fun v ↦ ∑ i, Metric.infDist v (X i) := rfl

/-- Evaluation of `infDistSum`. -/
@[simp, grind =]
theorem infDistSum_apply {m n : ℕ} (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    infDistSum X v = ∑ i, Metric.infDist v (X i) := rfl

/-- Nonnegativity of `infDistSum`. -/
theorem infDistSum_nonneg {m n : ℕ} (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ infDistSum X v :=
  Finset.sum_nonneg fun _ _ ↦ Metric.infDist_nonneg

/-- Feasible convex combination of the agent average `consensusAvg x k` with an interior point
`xbar` using ball radius `ρ` and total distance `infDistSum X (consensusAvg x k)`. -/
@[expose] noncomputable def feasibleAvg {m n : ℕ} (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (xbar : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  let v := consensusAvg x k
  let ε := infDistSum X v
  (ρ / (ε + ρ)) • v + (ε / (ε + ρ)) • xbar

/-- Definitional unfolding of `feasibleAvg`. -/
theorem feasibleAvg_def {m n : ℕ} (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (xbar : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    feasibleAvg X xbar ρ x k =
      let v := consensusAvg x k
      let ε := infDistSum X v
      (ρ / (ε + ρ)) • v + (ε / (ε + ρ)) • xbar := rfl

/-- Evaluation of `feasibleAvg`. -/
@[simp, grind =]
theorem feasibleAvg_apply {m n : ℕ} (X : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (xbar : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    feasibleAvg X xbar ρ x k =
      (ρ / (infDistSum X (consensusAvg x k) + ρ)) • consensusAvg x k +
        (infDistSum X (consensusAvg x k) / (infDistSum X (consensusAvg x k) + ρ)) • xbar := rfl

/-- The convex combination `feasibleAvg X xbar ρ x k` belongs to `feasibleSet X` whenever all `X i`
are closed and convex and `Metric.closedBall xbar ρ ⊆ feasibleSet X` with `0 < ρ`. -/
theorem feasibleAvg_mem_feasibleSet {m n : ℕ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {xbar : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    (hX : ∀ i, IsClosed (X i) ∧ Convex ℝ (X i)) (hρ : 0 < ρ)
    (hball : Metric.closedBall xbar ρ ⊆ feasibleSet X)
    (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    feasibleAvg X xbar ρ x k ∈ feasibleSet X := by
  rw [mem_feasibleSet_iff]; intro i
  have hne : (X i).Nonempty :=
    ⟨xbar, feasibleSet_subset X i (hball (Metric.mem_closedBall_self hρ.le))⟩
  set v := consensusAvg x k; set ε := infDistSum X v; set p := Optimization.metricProj (X i) v
  have hp_mem : p ∈ X i := Optimization.metricProj_mem hne (hX i).1 (hX i).2 v
  have hdist_eq : ‖v - p‖ = Metric.infDist v (X i) := by
    have hp_iInf : ‖v - p‖ = ⨅ w : ↥(X i), ‖v - w.1‖ := by
      dsimp only [p]; rw [Optimization.metricProj_eq_hilbertProjection hne (hX i).1 (hX i).2 v]
      exact GameTheory.norm_sub_hilbertProjection_eq_iInf (X i) hne (hX i).1.isComplete (hX i).2 v
    rw [hp_iInf, Metric.infDist_eq_iInf]; exact iInf_congr fun w ↦ (dist_eq_norm v w.1).symm
  have hd_le_ε : Metric.infDist v (X i) ≤ ε := Finset.single_le_sum
    (f := fun j ↦ Metric.infDist v (X j)) (fun _ _ ↦ Metric.infDist_nonneg) (Finset.mem_univ i)
  have hε_nn : 0 ≤ ε := infDistSum_nonneg X v
  have hden_pos : 0 < ε + ρ := add_pos_of_nonneg_of_pos hε_nn hρ
  rcases eq_or_lt_of_le hε_nn with hε0 | hε_pos
  · have hd0 : Metric.infDist v (X i) = 0 :=
      le_antisymm (hε0 ▸ hd_le_ε) Metric.infDist_nonneg
    have hv_eq_p : v = p := sub_eq_zero.mp (norm_eq_zero.mp (hdist_eq.trans hd0))
    rw [feasibleAvg_apply]
    change (ρ / (ε + ρ)) • v + (ε / (ε + ρ)) • xbar ∈ X i
    rw [← hε0, zero_add, div_self hρ.ne', zero_div, one_smul, zero_smul, add_zero, hv_eq_p]
    exact hp_mem
  · set z := xbar + (ρ / ε) • (v - p)
    have hz_ball : z ∈ Metric.closedBall xbar ρ := by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show z - xbar = (ρ / ε) • (v - p) by dsimp only [z]; abel,
        norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le hε_pos.le), hdist_eq]
      calc (ρ / ε) * Metric.infDist v (X i) ≤ (ρ / ε) * ε :=
            mul_le_mul_of_nonneg_left hd_le_ε (div_nonneg hρ.le hε_pos.le)
        _ = ρ := div_mul_cancel₀ ρ hε_pos.ne'
    have hcomb : feasibleAvg X xbar ρ x k = (ρ / (ε + ρ)) • p + (ε / (ε + ρ)) • z := by
      rw [feasibleAvg_apply]
      calc (ρ / (ε + ρ)) • v + (ε / (ε + ρ)) • xbar
          = (ρ / (ε + ρ)) • (p + (v - p)) + (ε / (ε + ρ)) • xbar := by rw [add_sub_cancel]
        _ = (ρ / (ε + ρ)) • p + ((ε / (ε + ρ)) • xbar + (ρ / (ε + ρ)) • (v - p)) := by
            rw [smul_add]; abel
        _ = (ρ / (ε + ρ)) • p + (ε / (ε + ρ)) • (xbar + (ρ / ε) • (v - p)) := by
            rw [smul_add, smul_smul, show (ε / (ε + ρ)) * (ρ / ε) = ρ / (ε + ρ) by
              field_simp [hε_pos.ne', hden_pos.ne']]
    rw [hcomb]
    refine (hX i).2 hp_mem (feasibleSet_subset X i (hball hz_ball))
      (div_nonneg hρ.le hden_pos.le) (div_nonneg hε_pos.le hden_pos.le) ?_
    field_simp [hden_pos.ne']; ring

/-- Exact distance between `consensusAvg x k` and `feasibleAvg X xbar ρ x k`. -/
theorem norm_consensusAvg_sub_feasibleAvg {m n : ℕ}
    (X : Fin m → Set (EuclideanSpace ℝ (Fin n))) (xbar : EuclideanSpace ℝ (Fin n)) {ρ : ℝ}
    (hρ : 0 < ρ) (x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖consensusAvg x k - feasibleAvg X xbar ρ x k‖ =
      (infDistSum X (consensusAvg x k) / (infDistSum X (consensusAvg x k) + ρ)) *
        ‖consensusAvg x k - xbar‖ := by
  set v := consensusAvg x k; set ε := infDistSum X v
  have hε_nn : 0 ≤ ε := infDistSum_nonneg X v
  have hden_pos : 0 < ε + ρ := add_pos_of_nonneg_of_pos hε_nn hρ
  have hdiff : v - feasibleAvg X xbar ρ x k = (ε / (ε + ρ)) • (v - xbar) := by
    rw [feasibleAvg_apply]
    have hcoeff : 1 - ρ / (ε + ρ) = ε / (ε + ρ) := by field_simp [hden_pos.ne']; ring
    calc v - ((ρ / (ε + ρ)) • v + (ε / (ε + ρ)) • xbar)
        = (1 - ρ / (ε + ρ)) • v - (ε / (ε + ρ)) • xbar := by rw [sub_smul, one_smul]; abel
      _ = (ε / (ε + ρ)) • (v - xbar) := by rw [hcoeff, smul_sub]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg hε_nn hden_pos.le)]

/-- Total distance from `consensusAvg x k` to the local sets `X i` is bounded by the consensus
disagreement `∑ i, ‖x k i - consensusAvg x k‖` when all iterates are locally feasible. -/
theorem infDistSum_consensusAvg_le {m n : ℕ} {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)} {k : ℕ} (hx : ∀ i, x k i ∈ X i) :
    infDistSum X (consensusAvg x k) ≤ ∑ i, ‖x k i - consensusAvg x k‖ := by
  rw [infDistSum_apply]
  refine Finset.sum_le_sum fun i _ ↦ (Metric.infDist_le_dist_of_mem (hx i)).trans_eq ?_
  rw [dist_eq_norm, norm_sub_rev]

/-- Any diameter bound `D` on `⋃ i, X i` extends to `convexHull ℝ (⋃ i, X i)`. -/
theorem norm_sub_diam_bound {m n : ℕ} {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {D : ℝ} (hD : ∀ u ∈ ⋃ i, X i, ∀ w ∈ ⋃ i, X i, ‖u - w‖ ≤ D)
    {y z : EuclideanSpace ℝ (Fin n)} (hy : y ∈ convexHull ℝ (⋃ i, X i))
    (hz : z ∈ convexHull ℝ (⋃ i, X i)) : ‖y - z‖ ≤ D := by
  have h1 : ∀ u ∈ ⋃ i, X i, z ∈ Metric.closedBall u D := fun u hu ↦
    convexHull_min (fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hD u hu w hw)
      (convex_closedBall u D) hz
  have h2 : y ∈ Metric.closedBall z D :=
    convexHull_min (fun u hu ↦ by rw [Metric.mem_closedBall, dist_comm]; exact h1 u hu)
      (convex_closedBall z D) hy
  rwa [Metric.mem_closedBall, dist_eq_norm] at h2

private lemma consensusAvg_mem_convexHull {m n : ℕ} [NeZero m]
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)} {k : ℕ} (hx : ∀ i, x k i ∈ X i) :
    consensusAvg x k ∈ convexHull ℝ (⋃ i, X i) := by
  rw [consensusAvg_apply, Finset.smul_sum]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  refine (convex_convexHull ℝ (⋃ i, X i)).sum_mem
    (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg m)) ?_
    (fun i _ ↦ subset_convexHull ℝ (⋃ r, X r) (Set.mem_iUnion.mpr ⟨i, hx i⟩))
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hm_ne]

end FeasibleProjection

/-! ### 2. Feasible-Projection Comparison: Counterexample and Repaired Bound -/

section Lemma3ItemI

/-- Counterexample showing that mixing iterate index `k + 1` with feasible-projection index `k`
fails even under every standing assumption (`ConvexCompactProblem`, `SubgradBoundOn`,
`NetworkWeightAssump`, `IsIterateStepSize`, and `IsAlg1Trajectory`). -/
theorem lemma3_i_literal_counterexample :
    let X : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Metric.closedBall 0 1
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ v ↦ v 0
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let c : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    ∃ x z g d : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1),
      ConvexCompactProblem f X ∧ SubgradBoundOn (totalObj f) (⋃ i, X i) 2 ∧
        NetworkWeightAssump A 1 (1 / 2) ∧ IsIterateStepSize c ∧
        IsAlg1Trajectory f X A c x z g d ∧
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ⊆ feasibleSet X ∧
        (∀ μ : ℝ,
          μ * ∑ i, ‖x 0 i - consensusAvg x 0‖ < ∑ i, ‖x 1 i - feasibleAvg X 0 1 x 0‖) := by
  classical
  intro X f A c
  let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [e0]
    nlinarith [norm_nonneg e0]
  have he0_inner : ∀ w : EuclideanSpace ℝ (Fin 1), ⟪e0, w⟫_ℝ = w 0 := fun w ↦ by
    rw [PiLp.inner_apply]; simp [e0]
  let step : (Fin 2 → EuclideanSpace ℝ (Fin 1)) → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun xPrev k i ↦ Optimization.metricProj (X i) ((∑ j, A k i j • xPrev j) - c k • e0)
  let x : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := Nat.rec (fun _ ↦ 0) (fun k xPrev ↦ step xPrev k)
  let z : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun k i ↦ ∑ j, A k i j • x k j
  let g : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ e0
  let d : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun k i ↦ ∑ j, A k i j • g k j
  have hd_eq : ∀ k i, d k i = e0 := fun k i ↦ by
    simp only [d, g, A, Fin.sum_univ_two, Matrix.of_apply]; rw [← add_smul]; norm_num
  have hprob : ConvexCompactProblem f X :=
    ⟨fun _ ↦ ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact le_rfl⟩,
     fun _ ↦ ⟨isCompact_closedBall 0 1, convex_closedBall 0 1⟩, ⟨0, mem_interior.mpr
       ⟨Metric.ball 0 1, by rw [feasibleSet_def, Set.subset_iInter_iff]; exact fun _ ↦
         Metric.ball_subset_closedBall, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩⟩⟩
  have hsubg : SubgradBoundOn (totalObj f) (⋃ i, X i) 2 := by
    refine ⟨by norm_num, fun y _ ξ hξ ↦ ?_⟩
    rw [Optimization.mem_hilbertSubdiff_iff] at hξ
    have hdiff : ∀ w : EuclideanSpace ℝ (Fin 1), ⟪ξ - (2 : ℝ) • e0, w - y⟫_ℝ ≤ 0 := fun w ↦ by
      have hw := hξ w; simp only [totalObj_apply, f, Fin.sum_univ_two] at hw
      rw [inner_sub_left, real_inner_smul_left, he0_inner]; simp only [PiLp.sub_apply]; linarith
    have hzero := hdiff (y + (ξ - (2 : ℝ) • e0))
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hzero
    have hξ_eq : ξ = (2 : ℝ) • e0 := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (by nlinarith [sq_nonneg ‖ξ - (2 : ℝ) • e0‖]) (norm_nonneg _)))
    rw [hξ_eq, norm_smul, Real.norm_of_nonneg (by norm_num), he0_norm, mul_one]
  have hA : NetworkWeightAssump A 1 (1 / 2) := by
    refine ⟨by norm_num, by norm_num, fun _ ↦ ?_, fun _ _ ↦ by simp [A],
      fun _ _ _ _ ↦ by simp [A], ⟨le_rfl, fun _ _ _ ↦ Relation.ReflTransGen.single ?_⟩⟩
    · rw [mem_doublyStochastic_iff_sum]
      exact ⟨fun _ _ ↦ by simp [A], fun _ ↦ by simp [A], fun _ ↦ by simp [A]⟩
    · simp only [Digraph.ofArcSet_adj, Set.mem_ofPred_eq, Finset.mem_Icc]
      exact ⟨1, ⟨le_rfl, le_rfl⟩, by simp [A]⟩
  have hc : IsIterateStepSize c := by simpa only [c] using isIterateStepSize_eta_div zero_lt_one
  have htraj : IsAlg1Trajectory f X A c x z g d := by
    refine ⟨fun _ ↦ Metric.mem_closedBall_self zero_le_one, fun _ _ ↦ rfl, fun k i ↦ ?_,
      fun _ _ ↦ rfl, fun k i ↦ ?_⟩
    · rw [Optimization.mem_hilbertSubdiff_iff]; intro y; rw [he0_inner]; simp [f]
    · simp only [x, step, z, hd_eq]
  have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ⊆ feasibleSet X := by
    rw [feasibleSet_def, Set.subset_iInter_iff]; exact fun _ _ h ↦ h
  have hx0 : ∀ i, x 0 i = 0 := fun _ ↦ rfl
  have hv0 : consensusAvg x 0 = 0 := by simp [consensusAvg_apply, hx0]
  have hfv0 : feasibleAvg X 0 1 x 0 = 0 := by
    have h0mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.closedBall 0 1 :=
      Metric.mem_closedBall_self zero_le_one
    have hinf0 : infDistSum X (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
      rw [infDistSum_apply, Fin.sum_univ_two]; simp [X, Metric.infDist_zero_of_mem h0mem]
    rw [feasibleAvg_apply, hv0, hinf0]; simp
  have hx1 : ∀ i, x 1 i = -e0 := fun i ↦ by
    have hneg_mem : -e0 ∈ X i := by rw [Metric.mem_closedBall, dist_zero_right, norm_neg, he0_norm]
    have hc0 : c 0 = 1 := by simp [c]
    have hz0 : (∑ j, A 0 i j • x 0 j) = 0 := by simp [hx0]
    change step (x 0) 0 i = -e0
    simp only [step, hz0, hc0, one_smul, zero_sub]
    exact Optimization.metricProj_eq_self hneg_mem
  refine ⟨x, z, g, d, hprob, hsubg, hA, hc, htraj, hball, fun μ ↦ ?_⟩
  have hrhs : ∑ i, ‖x 0 i - consensusAvg x 0‖ = 0 := by simp [hx0]
  have hlhs : ∑ i, ‖x 1 i - feasibleAvg X 0 1 x 0‖ = 2 := by
    rw [Fin.sum_univ_two, hx1 0, hx1 1, hfv0, sub_zero, norm_neg, he0_norm]; norm_num
  rw [hrhs, mul_zero, hlhs]; norm_num

/-- Sharp same-index feasible-projection comparison bound with constant `(1 / ρ) * m * D + 1`. -/
theorem sum_norm_sub_feasibleAvg_le_sharp {m n : ℕ} [NeZero m]
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {xbar : EuclideanSpace ℝ (Fin n)} {ρ D : ℝ}
    (hρ : 0 < ρ) (hball : Metric.closedBall xbar ρ ⊆ feasibleSet X)
    {x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)} {k : ℕ} (hx : ∀ i, x k i ∈ X i)
    (hD : ∀ u ∈ ⋃ i, X i, ∀ w ∈ ⋃ i, X i, ‖u - w‖ ≤ D) :
    ∑ i, ‖x k i - feasibleAvg X xbar ρ x k‖ ≤
      ((1 / ρ) * (m : ℝ) * D + 1) * ∑ i, ‖x k i - consensusAvg x k‖ := by
  set v := consensusAvg x k; set vbar := feasibleAvg X xbar ρ x k; set ε := infDistSum X v
  have hxbar_ch : xbar ∈ convexHull ℝ (⋃ i, X i) := subset_convexHull ℝ (⋃ i, X i)
    (Set.mem_iUnion.mpr ⟨0, feasibleSet_subset X 0 (hball (Metric.mem_closedBall_self hρ.le))⟩)
  have hdiam : ‖v - xbar‖ ≤ D := norm_sub_diam_bound hD (consensusAvg_mem_convexHull hx) hxbar_ch
  have hD_nn : 0 ≤ D := (norm_nonneg (v - xbar)).trans hdiam
  have hε_nn : 0 ≤ ε := infDistSum_nonneg X v
  have hv_diff : ‖v - vbar‖ ≤ (D / ρ) * ∑ i, ‖x k i - v‖ := by
    rw [norm_consensusAvg_sub_feasibleAvg X xbar hρ x k]
    calc (ε / (ε + ρ)) * ‖v - xbar‖
        ≤ (ε / ρ) * D := mul_le_mul (div_le_div_of_nonneg_left hε_nn hρ
          (le_add_of_nonneg_left hε_nn)) hdiam (norm_nonneg _) (div_nonneg hε_nn hρ.le)
      _ ≤ ((∑ i, ‖x k i - v‖) / ρ) * D := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (infDistSum_consensusAvg_le hx) hρ.le) hD_nn
      _ = (D / ρ) * ∑ i, ‖x k i - v‖ := by ring
  calc ∑ i, ‖x k i - vbar‖
      ≤ ∑ i, (‖x k i - v‖ + ‖v - vbar‖) :=
        Finset.sum_le_sum fun i _ ↦ norm_sub_le_norm_sub_add_norm_sub (x k i) v vbar
    _ = (∑ i, ‖x k i - v‖) + (m : ℝ) * ‖v - vbar‖ := by
        simp [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (∑ i, ‖x k i - v‖) + (m : ℝ) * ((D / ρ) * ∑ i, ‖x k i - v‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hv_diff (Nat.cast_nonneg m))
    _ = ((1 / ρ) * (m : ℝ) * D + 1) * ∑ i, ‖x k i - v‖ := by ring

/-- Feasible-projection comparison bound with constant `(2 / ρ) * m * D + 1`. -/
theorem sum_norm_sub_feasibleAvg_le {m n : ℕ} [NeZero m]
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))} {xbar : EuclideanSpace ℝ (Fin n)} {ρ D : ℝ}
    (hρ : 0 < ρ) (hball : Metric.closedBall xbar ρ ⊆ feasibleSet X)
    {x : ℕ → Fin m → EuclideanSpace ℝ (Fin n)} {k : ℕ} (hx : ∀ i, x k i ∈ X i)
    (hD : ∀ u ∈ ⋃ i, X i, ∀ w ∈ ⋃ i, X i, ‖u - w‖ ≤ D) :
    ∑ i, ‖x k i - feasibleAvg X xbar ρ x k‖ ≤
      ((2 / ρ) * (m : ℝ) * D + 1) * ∑ i, ‖x k i - consensusAvg x k‖ := by
  have hxbar_u : xbar ∈ ⋃ i, X i :=
    Set.mem_iUnion.mpr ⟨0, feasibleSet_subset X 0 (hball (Metric.mem_closedBall_self hρ.le))⟩
  have hD_nn : 0 ≤ D := by simpa only [sub_self, norm_zero] using hD xbar hxbar_u xbar hxbar_u
  have hcoeff : (1 / ρ) * (m : ℝ) * D + 1 ≤ (2 / ρ) * (m : ℝ) * D + 1 := by
    have h12 : 1 / ρ ≤ 2 / ρ := div_le_div_of_nonneg_right one_le_two hρ.le
    have hmD : 0 ≤ (m : ℝ) * D := mul_nonneg (Nat.cast_nonneg m) hD_nn
    nlinarith
  exact (sum_norm_sub_feasibleAvg_le_sharp hρ hball hx hD).trans
    (mul_le_mul_of_nonneg_right hcoeff (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))

end Lemma3ItemI

end Papers.arxiv_1909_04351
