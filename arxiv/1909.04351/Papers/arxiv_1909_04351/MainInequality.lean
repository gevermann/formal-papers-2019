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

public import Papers.arxiv_1909_04351.Consensus
public import Papers.arxiv_1909_04351.SubgradientsAndDomain

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Supermartingale Convergence and Fundamental Descent Inequalities

This module formalizes the quasi-Fejér / deterministic supermartingale convergence lemma and the
one-step and summed descent inequalities for distributed subgradient averaging with distinct local
constraint sets:

1. Deterministic supermartingale / additive quasi-Fejér convergence (`supermartingale_convergence`).
2. One-step projected subgradient-averaging inequality (`alg1_one_step_ineq`, `lemma4_i`).
3. Counterexample to the intermediate one-step descent inequality with total-objective bound `L = 0`
   (`eq38_literal_false_of_total_subgradBound`), and pointwise / summed descent inequalities using a
   uniform local subgradient norm bound `L_ind` on `convexHull ℝ (⋃ j, X j)`
   (`alg1_step_ineq_individual`, `alg1_sum_ineq_individual`, `alg1_sum_ineq_auto`, `lemma4_ii`).

## Main declarations

* `supermartingale_convergence`: deterministic supermartingale / additive quasi-Fejér convergence
  for nonnegative scalar sequences satisfying `l (k + 1) ≤ l k - u k + zeta k` with `Summable zeta`.
* `alg1_one_step_ineq`, `lemma4_i`: one-step quadratic-distance and subgradient-averaging
  variational inequality.
* `eq38_literal_false_of_total_subgradBound`: counterexample showing that the one-step descent
  inequality (38) fails when `L` only bounds subgradients of `totalObj f`.
* `alg1_step_ineq_individual`, `alg1_sum_ineq_individual`, `alg1_sum_ineq_auto`, `lemma4_ii`:
  pointwise and cumulative descent inequalities controlling consensus disagreement via feasible
  projections.

## Source correspondence

Formalizes Lemma 5 (`supermartingale_convergence`) in Appendix 7.5 and Lemma 4 (Equations (23),
(24), and (38)) in Appendix 7.4 of Romao, Margellos, Notarstefano, and Papachristodoulou
(`arXiv:1909.04351v2`).

## Formalization notes

In Appendix 7.4 (Lemma 4), the proof applies the total-objective subgradient bound `L` from
Assumption 1(iii) to individual local subgradients `g_i` and local Lipschitz differences over
`convexHull ℝ (⋃ j, X j)`. `eq38_literal_false_of_total_subgradBound` refutes the resulting
one-step inequality (38) when `L = 0` bounds `totalObj f`, while `alg1_step_ineq_individual`,
`alg1_sum_ineq_individual`, `alg1_sum_ineq_auto`, and `lemma4_ii` use the uniform local bound
`L_ind` proved to exist in `exists_individual_subgradBoundOn_convexHull`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_1909_04351

/-! ### 1. Deterministic Supermartingale Convergence -/

section Supermartingale

private lemma supermartingale_sum_le {l u zeta : ℕ → ℝ}
    (hrec : ∀ k, l (k + 1) ≤ l k - u k + zeta k) (N : ℕ) :
    ∑ k ∈ Finset.range N, u k + l N ≤ l 0 + ∑ k ∈ Finset.range N, zeta k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [hrec N]

private lemma supermartingale_le_add_sum_Ico {l u zeta : ℕ → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hrec : ∀ k, l (k + 1) ≤ l k - u k + zeta k) {m k : ℕ} (hmk : m ≤ k) :
    l k ≤ l m + ∑ j ∈ Finset.Ico m k, zeta j := by
  induction k, hmk using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn]
    linarith [hrec n, hu n]

/-- Additive quasi-Fejér / supermartingale convergence: for nonnegative sequences `l`, `u`,
`zeta : ℕ → ℝ` with `l (k + 1) ≤ l k - u k + zeta k` and `Summable zeta`, `u` is summable and
tends to `0`, and `l` converges to a nonnegative limit. -/
theorem supermartingale_convergence {l u zeta : ℕ → ℝ}
    (hl : ∀ k, 0 ≤ l k) (hu : ∀ k, 0 ≤ u k) (hzeta : ∀ k, 0 ≤ zeta k)
    (hrec : ∀ k, l (k + 1) ≤ l k - u k + zeta k) (hsum : Summable zeta) :
    Summable u ∧ Filter.Tendsto u Filter.atTop (nhds 0) ∧
      ∃ a ≥ 0, Filter.Tendsto l Filter.atTop (nhds a) := by
  have hsum_u : Summable u := by
    refine summable_of_sum_range_le hu (c := l 0 + ∑' k, zeta k) fun N ↦ ?_
    have h1 := supermartingale_sum_le hrec N
    have h2 := Summable.sum_le_tsum (Finset.range N) (fun j _ ↦ hzeta j) hsum
    linarith [hl N]
  have hbdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop l := by
    refine ⟨l 0 + ∑' j, zeta j, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k ↦ ?_)⟩
    have h1 := supermartingale_le_add_sum_Ico hu hrec (Nat.zero_le k)
    have h2 := Summable.sum_le_tsum (Finset.Ico 0 k) (fun j _ ↦ hzeta j) hsum
    linarith
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop l :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall hl)⟩
  have hlimsup_le : ∀ m : ℕ, Filter.limsup l Filter.atTop ≤ l m + ∑' j, zeta (m + j) := by
    intro m
    have hshift : Summable (fun j ↦ zeta (m + j)) := by
      simpa only [Nat.add_comm] using (summable_nat_add_iff m).mpr hsum
    have hev : ∀ᶠ k in Filter.atTop, l k ≤ l m + ∑' j, zeta (m + j) := by
      refine Filter.eventually_atTop.mpr ⟨m, fun k hmk ↦ ?_⟩
      have h1 := supermartingale_le_add_sum_Ico hu hrec hmk
      rw [Finset.sum_Ico_eq_sum_range] at h1
      have h2 := Summable.sum_le_tsum (Finset.range (k - m)) (fun j _ ↦ hzeta (m + j)) hshift
      linarith
    exact Filter.limsup_le_of_le hbdd_below.isCoboundedUnder_le hev
  have htail : Filter.Tendsto (fun m ↦ ∑' j, zeta (m + j)) Filter.atTop (nhds 0) := by
    simpa only [Nat.add_comm] using tendsto_sum_nat_add zeta
  have hsub_tendsto :
      Filter.Tendsto (fun m ↦ Filter.limsup l Filter.atTop - ∑' j, zeta (m + j))
        Filter.atTop (nhds (Filter.limsup l Filter.atTop)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub htail
  obtain ⟨φ, hφ_liminf, hφ_atTop⟩ :=
    exists_seq_tendsto_liminf hbdd_above.isCoboundedUnder_ge hbdd_below
  have hle_liminf : Filter.limsup l Filter.atTop ≤ Filter.liminf l Filter.atTop := by
    refine le_of_tendsto_of_tendsto' (hsub_tendsto.comp hφ_atTop) hφ_liminf fun n ↦ ?_
    have hls := hlimsup_le (φ n)
    dsimp only [Function.comp_apply]
    linarith
  have hl_tendsto : Filter.Tendsto l Filter.atTop (nhds (Filter.limsup l Filter.atTop)) :=
    tendsto_of_le_liminf_of_limsup_le hle_liminf le_rfl hbdd_above hbdd_below
  exact ⟨hsum_u, hsum_u.tendsto_atTop_zero, Filter.limsup l Filter.atTop,
    ge_of_tendsto' hl_tendsto hl, hl_tendsto⟩

end Supermartingale

/-! ### 2. One-Step Variational Inequality -/

section OneStepIneq

private lemma norm_weighted_sum_sq_le {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin m)) (w : Fin m → EuclideanSpace ℝ (Fin n))
    (i : Fin m) :
    ‖∑ j, M i j • w j‖ ^ 2 ≤ ∑ j, M i j * ‖w j‖ ^ 2 := by
  have hnorm_le : ‖∑ j, M i j • w j‖ ≤ ∑ j, M i j * ‖w j‖ := by
    calc ‖∑ j, M i j • w j‖ ≤ ∑ j, ‖M i j • w j‖ := norm_sum_le _ _
      _ = ∑ j, M i j * ‖w j‖ := Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic hM)]
  have hsq_le : ‖∑ j, M i j • w j‖ ^ 2 ≤ (∑ j, M i j * ‖w j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun j ↦ Real.sqrt (M i j)) (fun j ↦ Real.sqrt (M i j) * ‖w j‖)
  have hmul : (∑ j, Real.sqrt (M i j) * (Real.sqrt (M i j) * ‖w j‖)) = ∑ j, M i j * ‖w j‖ :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (nonneg_of_mem_doublyStochastic hM)]
  have ha2 : (∑ j, Real.sqrt (M i j) ^ 2) = 1 := by
    calc ∑ j, Real.sqrt (M i j) ^ 2 = ∑ j, M i j :=
          Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (nonneg_of_mem_doublyStochastic hM)
      _ = 1 := sum_row_of_mem_doublyStochastic hM i
  have hb2 : (∑ j, (Real.sqrt (M i j) * ‖w j‖) ^ 2) = ∑ j, M i j * ‖w j‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_pow, Real.sq_sqrt (nonneg_of_mem_doublyStochastic hM)]
  rw [hmul, ha2, one_mul, hb2] at hcs
  exact hsq_le.trans hcs

/-- Minimal-hypothesis one-step variational inequality for distributed subgradient averaging: for
any `k : ℕ` and any common feasible point `xStar ∈ feasibleSet X`, the descent term, squared
projection error, and next-step squared distance sum to at most the current squared distance. -/
theorem alg1_one_step_ineq {m n : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hX : ∀ i, (X i).Nonempty ∧ IsClosed (X i) ∧ Convex ℝ (X i))
    (hA : ∀ k, A k ∈ doublyStochastic ℝ (Fin m))
    (htraj : IsAlg1Trajectory f X A c x z g d)
    (hxStar : xStar ∈ feasibleSet X) (k : ℕ) :
    2 * c k * ∑ i, ⟪d k i, x (k + 1) i - xStar⟫_ℝ +
        ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 +
        ∑ i, ‖x (k + 1) i - xStar‖ ^ 2 ≤
      ∑ i, ‖x k i - xStar‖ ^ 2 := by
  have hpt : ∀ i : Fin m,
      2 * c k * ⟪d k i, x (k + 1) i - xStar⟫_ℝ + ‖alg1Error x z (k + 1) i‖ ^ 2 +
          ‖x (k + 1) i - xStar‖ ^ 2 ≤
        ∑ j, A k i j * ‖x k j - xStar‖ ^ 2 := fun i ↦ by
    have hvi : ⟪(z k i - c k • d k i) - x (k + 1) i, xStar - x (k + 1) i⟫_ℝ ≤ 0 := by
      rw [htraj.x_succ_eq k i]
      exact Optimization.inner_sub_metricProj_le_zero (hX i).1 (hX i).2.1 (hX i).2.2
        (z k i - c k • d k i) (feasibleSet_subset X i hxStar)
    have hvi' :
        c k * ⟪d k i, x (k + 1) i - xStar⟫_ℝ ≤ ⟪z k i - x (k + 1) i, x (k + 1) i - xStar⟫_ℝ := by
      have hvec1 : (z k i - c k • d k i) - x (k + 1) i = (z k i - x (k + 1) i) - c k • d k i := by
        abel
      have hvec2 : xStar - x (k + 1) i = -(x (k + 1) i - xStar) := by abel
      rw [hvec1, hvec2, inner_sub_left, inner_neg_right, inner_neg_right, real_inner_smul_left]
        at hvi
      linarith
    have hnorm_id : ‖z k i - xStar‖ ^ 2 =
        ‖alg1Error x z (k + 1) i‖ ^ 2 + 2 * ⟪z k i - x (k + 1) i, x (k + 1) i - xStar⟫_ℝ +
          ‖x (k + 1) i - xStar‖ ^ 2 := by
      have hsub : z k i - xStar = (z k i - x (k + 1) i) + (x (k + 1) i - xStar) := by abel
      rw [hsub, norm_add_sq_real, norm_sub_rev (z k i) (x (k + 1) i), alg1Error_succ]
    have hstep1 : 2 * c k * ⟪d k i, x (k + 1) i - xStar⟫_ℝ + ‖alg1Error x z (k + 1) i‖ ^ 2 +
        ‖x (k + 1) i - xStar‖ ^ 2 ≤ ‖z k i - xStar‖ ^ 2 := by
      linarith
    have hz_diff : z k i - xStar = ∑ j, A k i j • (x k j - xStar) := by
      rw [htraj.z_eq k i]
      calc (∑ j, A k i j • x k j) - xStar
          = (∑ j, A k i j • x k j) - (∑ j, A k i j) • xStar := by
            rw [sum_row_of_mem_doublyStochastic (hA k) i, one_smul]
        _ = (∑ j, A k i j • x k j) - ∑ j, A k i j • xStar := by rw [Finset.sum_smul]
        _ = ∑ j, A k i j • (x k j - xStar) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
    have hz_bound : ‖z k i - xStar‖ ^ 2 ≤ ∑ j, A k i j * ‖x k j - xStar‖ ^ 2 := by
      rw [hz_diff]
      exact norm_weighted_sum_sq_le (hA k) (fun j ↦ x k j - xStar) i
    exact hstep1.trans hz_bound
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hrhs : (∑ i, ∑ j, A k i j * ‖x k j - xStar‖ ^ 2) = ∑ j, ‖x k j - xStar‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic (hA k) j, one_mul]
  exact hsum.trans_eq hrhs

/-- One-step variational inequality specialized to a compact convex problem, periodic weight
network, and problem minimizer. -/
theorem lemma4_i {m n T : ℕ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hprob : ConvexCompactProblem f X) (hA : NetworkWeightAssump A T η)
    (htraj : IsAlg1Trajectory f X A c x z g d) (hxStar : IsMinimizer f X xStar) (k : ℕ) :
    2 * c k * ∑ i, ⟪d k i, x (k + 1) i - xStar⟫_ℝ +
        ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 +
        ∑ i, ‖x (k + 1) i - xStar‖ ^ 2 ≤
      ∑ i, ‖x k i - xStar‖ ^ 2 :=
  alg1_one_step_ineq
    (fun i ↦ ⟨hprob.nonempty_set i, hprob.isClosed i, hprob.convex i⟩)
    hA.mem_doublyStochastic htraj hxStar.mem k

end OneStepIneq

/-! ### 3. Pointwise and Summed Descent Inequalities -/

section DescentInequalities

private lemma two_mul_le_eps_sq_add_div {ε a b : ℝ} (hε : 0 < ε) :
    2 * a * b ≤ ε * b ^ 2 + a ^ 2 / ε := by
  have hsq : 0 ≤ (ε * b - a) ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
  have hid : (ε * b - a) ^ 2 / ε = ε * b ^ 2 + a ^ 2 / ε - 2 * a * b := by
    field_simp [hε.ne']; ring
  linarith

private lemma inner_neg_le_mul_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {L : ℝ} (hu : ‖u‖ ≤ L) :
    -⟪u, v⟫_ℝ ≤ L * ‖v‖ := by
  have h1 : -⟪u, v⟫_ℝ = ⟪-u, v⟫_ℝ := (inner_neg_left u v).symm
  have h2 : ⟪-u, v⟫_ℝ ≤ ‖-u‖ * ‖v‖ := real_inner_le_norm (-u) v
  rw [norm_neg] at h2
  exact h1 ▸ h2.trans (mul_le_mul_of_nonneg_right hu (norm_nonneg v))

/-- Pointwise one-step descent inequality for distributed subgradient averaging using a uniform
subgradient norm bound `L_ind` for each local objective `f i` on `convexHull ℝ (⋃ j, X j)`. -/
theorem alg1_step_ineq_individual {m n : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    {xStar xbar : EuclideanSpace ℝ (Fin n)} {ρ L_ind α₁ α₂ : ℝ}
    (hf : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hX : ∀ i, IsClosed (X i) ∧ Convex ℝ (X i))
    (hA : ∀ k, A k ∈ doublyStochastic ℝ (Fin m))
    (htraj : IsAlg1Trajectory f X A c x z g d)
    (hxStar : xStar ∈ feasibleSet X)
    (hρ : 0 < ρ) (hball : Metric.closedBall xbar ρ ⊆ feasibleSet X)
    (hLind : ∀ i, SubgradBoundOn (f i) (convexHull ℝ (⋃ j, X j)) L_ind)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (k : ℕ) (hc : 0 ≤ c k) :
    2 * c k * ∑ i, (f i (feasibleAvg X xbar ρ x (k + 1)) - f i xStar) +
        (1 - α₁ - α₂) * ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 +
        ∑ i, ‖x (k + 1) i - xStar‖ ^ 2 ≤
      ∑ i, ‖x k i - xStar‖ ^ 2 +
        (m : ℝ) * L_ind ^ 2 * ((α₁ + α₂) / (α₁ * α₂)) * c k ^ 2 +
        6 * c k * L_ind * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖ := by
  set vbar := feasibleAvg X xbar ρ x (k + 1)
  have hXne : ∀ i, (X i).Nonempty := fun i ↦
    ⟨xbar, feasibleSet_subset X i (hball (Metric.mem_closedBall_self hρ.le))⟩
  have hX' : ∀ i, (X i).Nonempty ∧ IsClosed (X i) ∧ Convex ℝ (X i) :=
    fun i ↦ ⟨hXne i, (hX i).1, (hX i).2⟩
  have hone := alg1_one_step_ineq hX' hA htraj hxStar k
  have hz_ch : ∀ i, z k i ∈ convexHull ℝ (⋃ j, X j) := fun i ↦
    htraj.z_mem_convexHull (hA k) (fun j ↦ htraj.mem hX' k j) i
  have hvbar_ch : vbar ∈ convexHull ℝ (⋃ j, X j) :=
    subset_convexHull ℝ (⋃ j, X j) (Set.mem_iUnion.mpr
      ⟨0, feasibleSet_subset X 0 (feasibleAvg_mem_feasibleSet hX hρ hball x (k + 1))⟩)
  have hg_norm : ∀ i, ‖g k i‖ ≤ L_ind := fun i ↦ (hLind i).norm_le (hz_ch i) (htraj.g_mem k i)
  have hd_norm : ∀ i, ‖d k i‖ ≤ L_ind := fun i ↦ by
    rw [htraj.d_eq k i]
    calc ‖∑ j, A k i j • g k j‖ ≤ ∑ j, ‖A k i j • g k j‖ := norm_sum_le _ _
      _ = ∑ j, A k i j * ‖g k j‖ := Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic (hA k))]
      _ ≤ ∑ j, A k i j * L_ind := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hg_norm j) (nonneg_of_mem_doublyStochastic (hA k))
      _ = L_ind := by rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic (hA k) i, one_mul]
  have hsplit_d : ∑ i, ⟪d k i, x (k + 1) i - xStar⟫_ℝ =
      (∑ i, ⟪d k i, x (k + 1) i - vbar⟫_ℝ) + ∑ i, ⟪g k i, vbar - xStar⟫_ℝ := by
    have hadd : ∑ i, ⟪d k i, x (k + 1) i - xStar⟫_ℝ =
        (∑ i, ⟪d k i, x (k + 1) i - vbar⟫_ℝ) + ∑ i, ⟪d k i, vbar - xStar⟫_ℝ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← inner_add_right, sub_add_sub_cancel]
    have hd_swap : (∑ i, ⟪d k i, vbar - xStar⟫_ℝ) = ∑ j, ⟪g k j, vbar - xStar⟫_ℝ := by
      calc ∑ i, ⟪d k i, vbar - xStar⟫_ℝ
          = ∑ i, ⟪∑ j, A k i j • g k j, vbar - xStar⟫_ℝ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [htraj.d_eq k i]
        _ = ∑ i, ∑ j, A k i j * ⟪g k j, vbar - xStar⟫_ℝ :=
            Finset.sum_congr rfl fun i _ ↦ by simp only [sum_inner, real_inner_smul_left]
        _ = ∑ j, ∑ i, A k i j * ⟪g k j, vbar - xStar⟫_ℝ := Finset.sum_comm
        _ = ∑ j, (∑ i, A k i j) * ⟪g k j, vbar - xStar⟫_ℝ :=
            Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ j, ⟪g k j, vbar - xStar⟫_ℝ :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [sum_col_of_mem_doublyStochastic (hA k) j, one_mul]
    rw [hadd, hd_swap]
  have hsplit_g : ∑ i, ⟪g k i, vbar - xStar⟫_ℝ =
      (∑ i, ⟪g k i, vbar - x (k + 1) i⟫_ℝ) +
        (∑ i, ⟪g k i, alg1Error x z (k + 1) i⟫_ℝ) +
        ∑ i, ⟪g k i, z k i - xStar⟫_ℝ := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [alg1Error_succ, ← inner_add_right, ← inner_add_right]
    congr 1; abel
  have hp1 : -(L_ind * ∑ i, ‖x (k + 1) i - vbar‖) ≤ ∑ i, ⟪d k i, x (k + 1) i - vbar⟫_ℝ := by
    rw [neg_le, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ inner_neg_le_mul_norm _ _ (hd_norm i)
  have hp2 : -(L_ind * ∑ i, ‖x (k + 1) i - vbar‖) ≤ ∑ i, ⟪g k i, vbar - x (k + 1) i⟫_ℝ := by
    rw [neg_le, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_sub_rev (x (k + 1) i) vbar]
    exact inner_neg_le_mul_norm _ _ (hg_norm i)
  have htwo_c : 0 ≤ 2 * c k := by positivity
  have hp3 : -α₁ * ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 -
        (m : ℝ) * (L_ind ^ 2 / α₁) * c k ^ 2 ≤
      2 * c k * ∑ i, ⟪g k i, alg1Error x z (k + 1) i⟫_ℝ := by
    have hneg_sum : -(2 * c k * ∑ i, ⟪g k i, alg1Error x z (k + 1) i⟫_ℝ) ≤
        α₁ * ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 + (m : ℝ) * (L_ind ^ 2 / α₁) * c k ^ 2 := by
      calc -(2 * c k * ∑ i, ⟪g k i, alg1Error x z (k + 1) i⟫_ℝ)
          = ∑ i, 2 * c k * (-⟪g k i, alg1Error x z (k + 1) i⟫_ℝ) := by
            rw [← mul_neg, ← Finset.sum_neg_distrib, Finset.mul_sum]
        _ ≤ ∑ i, 2 * c k * (L_ind * ‖alg1Error x z (k + 1) i‖) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (inner_neg_le_mul_norm _ _ (hg_norm i)) htwo_c
        _ ≤ ∑ i, (α₁ * ‖alg1Error x z (k + 1) i‖ ^ 2 + (L_ind * c k) ^ 2 / α₁) :=
            Finset.sum_le_sum fun i _ ↦ (by
              simpa only [mul_assoc, mul_left_comm] using
                two_mul_le_eps_sq_add_div hα₁ (a := L_ind * c k) (b := ‖alg1Error x z (k + 1) i‖))
        _ = α₁ * ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 + (m : ℝ) * (L_ind ^ 2 / α₁) * c k ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            ring
    linarith
  have hp4 : 2 * c k * ∑ i, (f i vbar - f i xStar) -
        α₂ * ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 -
        (m : ℝ) * (L_ind ^ 2 / α₂) * c k ^ 2 -
        2 * c k * L_ind * ∑ i, ‖x (k + 1) i - vbar‖ ≤
      2 * c k * ∑ i, ⟪g k i, z k i - xStar⟫_ℝ := by
    have hsubg : ∀ i, f i (z k i) - f i xStar ≤ ⟪g k i, z k i - xStar⟫_ℝ := fun i ↦ by
      have h := Optimization.mem_hilbertSubdiff_iff.mp (htraj.g_mem k i) xStar
      have hrev : -⟪g k i, xStar - z k i⟫_ℝ = ⟪g k i, z k i - xStar⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      linarith
    have hlip : ∀ i, f i vbar - f i (z k i) ≤
        L_ind * (‖alg1Error x z (k + 1) i‖ + ‖x (k + 1) i - vbar‖) := fun i ↦ by
      have h1 : f i vbar - f i (z k i) ≤ |f i vbar - f i (z k i)| := le_abs_self _
      have h2 : |f i vbar - f i (z k i)| ≤ L_ind * ‖vbar - z k i‖ :=
        lipschitzOn_of_subgradBoundOn_convex (hf i) (hLind i) vbar hvbar_ch (z k i) (hz_ch i)
      have h3 : ‖vbar - z k i‖ ≤ ‖alg1Error x z (k + 1) i‖ + ‖x (k + 1) i - vbar‖ := by
        rw [norm_sub_rev,
          show z k i - vbar = (z k i - x (k + 1) i) + (x (k + 1) i - vbar) by abel]
        calc ‖(z k i - x (k + 1) i) + (x (k + 1) i - vbar)‖
            ≤ ‖z k i - x (k + 1) i‖ + ‖x (k + 1) i - vbar‖ := norm_add_le _ _
          _ = ‖alg1Error x z (k + 1) i‖ + ‖x (k + 1) i - vbar‖ := by
              rw [norm_sub_rev, alg1Error_succ]
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (hLind i).nonneg))
    have hsum_lip : 2 * c k * ∑ i, (f i vbar - f i (z k i)) ≤
        α₂ * ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 +
          (m : ℝ) * (L_ind ^ 2 / α₂) * c k ^ 2 +
          2 * c k * L_ind * ∑ i, ‖x (k + 1) i - vbar‖ := by
      calc 2 * c k * ∑ i, (f i vbar - f i (z k i))
          = ∑ i, 2 * c k * (f i vbar - f i (z k i)) := Finset.mul_sum _ _ _
        _ ≤ ∑ i, (2 * (L_ind * c k) * ‖alg1Error x z (k + 1) i‖ +
              2 * c k * L_ind * ‖x (k + 1) i - vbar‖) := Finset.sum_le_sum fun i _ ↦ by
            have hli := mul_le_mul_of_nonneg_left (hlip i) htwo_c
            exact hli.trans_eq (by ring)
        _ ≤ ∑ i, (α₂ * ‖alg1Error x z (k + 1) i‖ ^ 2 + (L_ind * c k) ^ 2 / α₂ +
              2 * c k * L_ind * ‖x (k + 1) i - vbar‖) := Finset.sum_le_sum fun i _ ↦
            add_le_add
              (two_mul_le_eps_sq_add_div hα₂ (a := L_ind * c k) (b := ‖alg1Error x z (k + 1) i‖))
              le_rfl
        _ = α₂ * ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 + (m : ℝ) * (L_ind ^ 2 / α₂) * c k ^ 2 +
              2 * c k * L_ind * ∑ i, ‖x (k + 1) i - vbar‖ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hsum_subg : 2 * c k * ∑ i, (f i vbar - f i xStar) -
        2 * c k * ∑ i, (f i vbar - f i (z k i)) ≤
        2 * c k * ∑ i, ⟪g k i, z k i - xStar⟫_ℝ := by
      have hid : 2 * c k * ∑ i, (f i vbar - f i xStar) -
          2 * c k * ∑ i, (f i vbar - f i (z k i)) =
          2 * c k * ∑ i, (f i (z k i) - f i xStar) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hid]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsubg i) htwo_c
    linarith
  have hp1' : -(2 * c k * L_ind * ∑ i, ‖x (k + 1) i - vbar‖) ≤
      2 * c k * ∑ i, ⟪d k i, x (k + 1) i - vbar⟫_ℝ := by
    have h := mul_le_mul_of_nonneg_left hp1 htwo_c
    linarith
  have hp2' : -(2 * c k * L_ind * ∑ i, ‖x (k + 1) i - vbar‖) ≤
      2 * c k * ∑ i, ⟪g k i, vbar - x (k + 1) i⟫_ℝ := by
    have h := mul_le_mul_of_nonneg_left hp2 htwo_c
    linarith
  have hcomb_all :
      2 * c k * ∑ i, (f i vbar - f i xStar) -
        (α₁ + α₂) * ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 -
        (m : ℝ) * L_ind ^ 2 * ((α₁ + α₂) / (α₁ * α₂)) * c k ^ 2 -
        6 * c k * L_ind * ∑ i, ‖x (k + 1) i - vbar‖ ≤
      2 * c k * ∑ i, ⟪d k i, x (k + 1) i - xStar⟫_ℝ := by
    have hfrac : (m : ℝ) * (L_ind ^ 2 / α₁) * c k ^ 2 + (m : ℝ) * (L_ind ^ 2 / α₂) * c k ^ 2 =
        (m : ℝ) * L_ind ^ 2 * ((α₁ + α₂) / (α₁ * α₂)) * c k ^ 2 := by
      field_simp [hα₁.ne', hα₂.ne']; ring
    rw [hsplit_d, hsplit_g, mul_add, mul_add, mul_add]
    linarith
  linarith

/-- Cumulative summed descent inequality for distributed subgradient averaging using a uniform
individual subgradient bound `L_ind` on `convexHull ℝ (⋃ j, X j)`. -/
theorem alg1_sum_ineq_individual {m n T : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    {xStar xbar : EuclideanSpace ℝ (Fin n)} {ρ L_ind β₁ : ℝ}
    (hprob : ConvexCompactProblem f X) (hA : NetworkWeightAssump A T η)
    (htraj : IsAlg1Trajectory f X A c x z g d)
    (hc_nn : ∀ k, 0 ≤ c k) (hc_anti : Antitone c)
    (hxStar : xStar ∈ feasibleSet X)
    (hρ : 0 < ρ) (hball : Metric.closedBall xbar ρ ⊆ feasibleSet X)
    (hLind : ∀ i, SubgradBoundOn (f i) (convexHull ℝ (⋃ j, X j)) L_ind)
    (hβ₁ : 0 < β₁) :
    ∃ β₂ > 0, ∃ β₃ > 0, ∀ (α₁ α₂ : ℕ → ℝ),
      (∀ k, 0 < α₁ k) → (∀ k, 0 < α₂ k) → ∀ N : ℕ,
      2 * ∑ k ∈ Finset.range (N + 1),
            c k * ∑ i, (f i (feasibleAvg X xbar ρ x (k + 1)) - f i xStar) +
          ∑ k ∈ Finset.range (N + 1),
            (1 - α₁ k - α₂ k - β₁) * ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 +
          ∑ k ∈ Finset.range (N + 1), ∑ i, ‖x (k + 1) i - xStar‖ ^ 2 ≤
        ∑ k ∈ Finset.range (N + 1), ∑ i, ‖x k i - xStar‖ ^ 2 +
          ∑ k ∈ Finset.range (N + 1),
            ((m : ℝ) * L_ind ^ 2 * ((α₁ k + α₂ k) / (α₁ k * α₂ k)) + β₂) * c k ^ 2 +
          β₃ := by
  obtain ⟨D, -, hD⟩ := exists_union_diam_bound hprob.isCompact
  set Lbar : ℝ := 3 * max L_ind 1
  have hLbar : 0 < Lbar := by positivity
  have hX' : ∀ i, (X i).Nonempty ∧ IsClosed (X i) ∧ Convex ℝ (X i) :=
    fun i ↦ ⟨hprob.nonempty_set i, hprob.isClosed i, hprob.convex i⟩
  obtain ⟨β₂, hβ₂, β₃, hβ₃, hweighted⟩ := weighted_sum_norm_sub_feasibleAvg_lt hρ hball hD hA
    (fun k i ↦ htraj.mem hX' k i) htraj.z_eq hc_nn hc_anti hLbar hβ₁
  refine ⟨β₂, hβ₂, β₃, hβ₃, fun α₁ α₂ hα₁ hα₂ N ↦ ?_⟩
  have hstep : ∀ k : ℕ,
      2 * c k * ∑ i, (f i (feasibleAvg X xbar ρ x (k + 1)) - f i xStar) +
          (1 - α₁ k - α₂ k) * ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 +
          ∑ i, ‖x (k + 1) i - xStar‖ ^ 2 ≤
        ∑ i, ‖x k i - xStar‖ ^ 2 +
          (m : ℝ) * L_ind ^ 2 * ((α₁ k + α₂ k) / (α₁ k * α₂ k)) * c k ^ 2 +
          2 * Lbar * (c k * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖) := fun k ↦ by
    have hineq := alg1_step_ineq_individual hprob.convexOn
      (fun i ↦ ⟨hprob.isClosed i, hprob.convex i⟩) hA.mem_doublyStochastic htraj hxStar hρ hball
      hLind (hα₁ k) (hα₂ k) k (hc_nn k)
    have h6L : 6 * L_ind ≤ 2 * Lbar := by dsimp only [Lbar]; linarith [le_max_left L_ind 1]
    have htail : 6 * c k * L_ind * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖ ≤
        2 * Lbar * (c k * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖) := by
      have hprod_nn : 0 ≤ c k * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖ :=
        mul_nonneg (hc_nn k) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      calc 6 * c k * L_ind * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖
          = (6 * L_ind) * (c k * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖) := by ring
        _ ≤ (2 * Lbar) * (c k * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖) :=
            mul_le_mul_of_nonneg_right h6L hprod_nn
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range (N + 1)) ↦ hstep k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hwt := (hweighted N).le
  have hterm1 : (∑ k ∈ Finset.range (N + 1),
        2 * c k * ∑ i, (f i (feasibleAvg X xbar ρ x (k + 1)) - f i xStar)) =
      2 * ∑ k ∈ Finset.range (N + 1),
        c k * ∑ i, (f i (feasibleAvg X xbar ρ x (k + 1)) - f i xStar) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm2 : (∑ k ∈ Finset.range (N + 1),
        (1 - α₁ k - α₂ k) * ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2) -
      β₁ * ∑ k ∈ Finset.range (N + 1), ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 =
      ∑ k ∈ Finset.range (N + 1),
        (1 - α₁ k - α₂ k - β₁) * ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm3 : (∑ k ∈ Finset.range (N + 1),
        (m : ℝ) * L_ind ^ 2 * ((α₁ k + α₂ k) / (α₁ k * α₂ k)) * c k ^ 2) +
      β₂ * ∑ k ∈ Finset.range (N + 1), c k ^ 2 =
      ∑ k ∈ Finset.range (N + 1),
        ((m : ℝ) * L_ind ^ 2 * ((α₁ k + α₂ k) / (α₁ k * α₂ k)) + β₂) * c k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Cumulative summed descent inequality automatically extracting a uniform local subgradient norm
bound `L_ind ≥ 0` on `convexHull ℝ (⋃ j, X j)` from `ConvexCompactProblem f X`. -/
theorem alg1_sum_ineq_auto {m n T : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    {xStar xbar : EuclideanSpace ℝ (Fin n)} {ρ β₁ : ℝ}
    (hprob : ConvexCompactProblem f X) (hA : NetworkWeightAssump A T η)
    (htraj : IsAlg1Trajectory f X A c x z g d)
    (hc_nn : ∀ k, 0 ≤ c k) (hc_anti : Antitone c)
    (hxStar : xStar ∈ feasibleSet X)
    (hρ : 0 < ρ) (hball : Metric.closedBall xbar ρ ⊆ feasibleSet X) (hβ₁ : 0 < β₁) :
    ∃ L_ind ≥ 0, ∃ β₂ > 0, ∃ β₃ > 0, ∀ (α₁ α₂ : ℕ → ℝ),
      (∀ k, 0 < α₁ k) → (∀ k, 0 < α₂ k) → ∀ N : ℕ,
      2 * ∑ k ∈ Finset.range (N + 1),
            c k * ∑ i, (f i (feasibleAvg X xbar ρ x (k + 1)) - f i xStar) +
          ∑ k ∈ Finset.range (N + 1),
            (1 - α₁ k - α₂ k - β₁) * ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 +
          ∑ k ∈ Finset.range (N + 1), ∑ i, ‖x (k + 1) i - xStar‖ ^ 2 ≤
        ∑ k ∈ Finset.range (N + 1), ∑ i, ‖x k i - xStar‖ ^ 2 +
          ∑ k ∈ Finset.range (N + 1),
            ((m : ℝ) * L_ind ^ 2 * ((α₁ k + α₂ k) / (α₁ k * α₂ k)) + β₂) * c k ^ 2 +
          β₃ := by
  obtain ⟨L_ind, hL0, hLind⟩ := exists_individual_subgradBoundOn_convexHull hprob
  exact ⟨L_ind, hL0,
    alg1_sum_ineq_individual hprob hA htraj hc_nn hc_anti hxStar hρ hball hLind hβ₁⟩

/-- Cumulative descent inequality with uniform local subgradient bound `L_ind`, providing positive
constants `β₂, β₃ > 0` and weighting sequences `α₁, α₂ : ℕ → ℝ` in `(0, 1)` satisfying
`0 ≤ 1 - β₁ - α₁ k - α₂ k` for any `β₁ ∈ (0, 1)`. -/
theorem lemma4_ii {m n T : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    {xStar xbar : EuclideanSpace ℝ (Fin n)} {ρ L_ind β₁ : ℝ}
    (hβ₁ : β₁ ∈ Set.Ioo 0 1)
    (hprob : ConvexCompactProblem f X) (hA : NetworkWeightAssump A T η)
    (htraj : IsAlg1Trajectory f X A c x z g d)
    (hc_nn : ∀ k, 0 ≤ c k) (hc_anti : Antitone c)
    (hxStar : IsMinimizer f X xStar)
    (hρ : 0 < ρ) (hball : Metric.closedBall xbar ρ ⊆ feasibleSet X)
    (hLind : ∀ i, SubgradBoundOn (f i) (convexHull ℝ (⋃ j, X j)) L_ind) :
    ∃ β₂ > 0, ∃ β₃ > 0, ∃ (α₁ α₂ : ℕ → ℝ),
      (∀ k, α₁ k ∈ Set.Ioo 0 1) ∧ (∀ k, α₂ k ∈ Set.Ioo 0 1) ∧
        (∀ k, 0 ≤ 1 - β₁ - α₁ k - α₂ k) ∧
        ∀ N : ℕ,
          2 * ∑ k ∈ Finset.range (N + 1),
                c k * ∑ i, (f i (feasibleAvg X xbar ρ x (k + 1)) - f i xStar) +
              ∑ k ∈ Finset.range (N + 1),
                (1 - α₁ k - α₂ k - β₁) * ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 +
              ∑ k ∈ Finset.range (N + 1), ∑ i, ‖x (k + 1) i - xStar‖ ^ 2 ≤
            ∑ k ∈ Finset.range (N + 1), ∑ i, ‖x k i - xStar‖ ^ 2 +
              ∑ k ∈ Finset.range (N + 1),
                ((m : ℝ) * L_ind ^ 2 * ((α₁ k + α₂ k) / (α₁ k * α₂ k)) + β₂) * c k ^ 2 +
              β₃ := by
  let α : ℝ := (1 - β₁) / 4
  have hα_pos : 0 < α := by dsimp [α]; linarith [hβ₁.2]
  have hα_lt : α < 1 := by dsimp [α]; linarith [hβ₁.1]
  have hα_mem : α ∈ Set.Ioo 0 1 := ⟨hα_pos, hα_lt⟩
  have hcomb : 0 ≤ 1 - β₁ - α - α := by dsimp [α]; linarith [hβ₁.2]
  obtain ⟨β₂, hβ₂, β₃, hβ₃, hineq⟩ :=
    alg1_sum_ineq_individual hprob hA htraj hc_nn hc_anti hxStar.mem hρ hball hLind hβ₁.1
  exact ⟨β₂, hβ₂, β₃, hβ₃, fun _ ↦ α, fun _ ↦ α, fun _ ↦ hα_mem, fun _ ↦ hα_mem,
    fun _ ↦ hcomb, hineq (fun _ ↦ α) (fun _ ↦ α) (fun _ ↦ hα_pos) (fun _ ↦ hα_pos)⟩

/-- Counterexample showing that the one-step descent inequality (38) fails when `L` only bounds
subgradients of `totalObj f` on `⋃ i, X i`: for `f₀(x) = x`, `f₁(x) = -x` on `[-1, 1]` (`L = 0`)
and a `2`-periodic network alternating between the identity matrix and uniform averaging, the step
`k = 0` strictly violates the `L = 0` bound for all `α₁, α₂` with `0 ≤ 1 - α₁ - α₂`. -/
theorem eq38_literal_false_of_total_subgradBound :
    let X : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Metric.closedBall 0 1
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i v ↦ if i = 0 then v 0 else -(v 0)
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun k ↦ if Even k then 1 else Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let c : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    ∃ x z g d : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1),
      ConvexCompactProblem f X ∧
        SubgradBoundOn (totalObj f) (⋃ i, X i) 0 ∧
        NetworkWeightAssump A 2 (1 / 2) ∧
        IsIterateStepSize c ∧
        IsAlg1Trajectory f X A c x z g d ∧
        IsMinimizer f X 0 ∧
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ⊆ feasibleSet X ∧
        ∀ α₁ α₂ : ℝ, 0 ≤ 1 - α₁ - α₂ →
          ¬ (2 * c 0 * ∑ i, (f i (feasibleAvg X 0 1 x 1) - f i 0) +
              (1 - α₁ - α₂) * ∑ i, ‖alg1Error x z 1 i‖ ^ 2 +
              ∑ i, ‖x 1 i - 0‖ ^ 2 ≤
            ∑ i, ‖x 0 i - 0‖ ^ 2 +
              (2 : ℝ) * (0 : ℝ) ^ 2 * ((α₁ + α₂) / (α₁ * α₂)) * c 0 ^ 2 +
              6 * c 0 * (0 : ℝ) * ∑ i, ‖x 1 i - feasibleAvg X 0 1 x 1‖) := by
  classical
  intro X f A c
  obtain ⟨hprob, hbd, -, -⟩ := sum_subgrad_bound_zero_individual_nonzero_witness
  set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).norm_eq_one 0
  let gFix : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i = 0 then e₀ else -e₀
  let step : (Fin 2 → EuclideanSpace ℝ (Fin 1)) → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun xPrev k i ↦
      Optimization.metricProj (X i)
        ((∑ j, A k i j • xPrev j) - c k • ∑ j, A k i j • gFix j)
  let x : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := Nat.rec (fun _ ↦ 0) (fun k xPrev ↦ step xPrev k)
  let z : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun k i ↦ ∑ j, A k i j • x k j
  let g : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ i ↦ gFix i
  let d : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun k i ↦ ∑ j, A k i j • g k j
  have hA : NetworkWeightAssump A 2 (1 / 2) := by
    refine ⟨by norm_num, by norm_num, fun k ↦ ?_, fun k i ↦ ?_, fun k i j hij ↦ ?_,
      ⟨by norm_num, fun k u v ↦ Relation.ReflTransGen.single ?_⟩⟩
    · dsimp only [A]
      split_ifs
      · exact one_mem _
      · rw [mem_doublyStochastic_iff_sum]
        exact ⟨fun _ _ ↦ by norm_num, fun _ ↦ by simp, fun _ ↦ by simp⟩
    · dsimp only [A]
      split_ifs <;> norm_num
    · dsimp only [A] at hij ⊢
      split_ifs at hij ⊢
      · by_cases heq : i = j
        · subst heq; norm_num
        · simp [heq] at hij
      · norm_num
    · simp only [Digraph.ofArcSet_adj, Set.mem_ofPred_eq, Finset.mem_Icc]
      by_cases hev : Even (k + 1)
      · have hodd : ¬ Even (k + 2) := by
          rw [show k + 2 = (k + 1) + 1 by omega, Nat.even_add_one]
          exact not_not.mpr hev
        exact ⟨2, ⟨by norm_num, le_rfl⟩, by simp [A, hodd]⟩
      · exact ⟨1, ⟨le_rfl, by norm_num⟩, by simp [A, hev]⟩
  have hc : IsIterateStepSize c := isIterateStepSize_eta_div zero_lt_one
  have htraj : IsAlg1Trajectory f X A c x z g d := by
    refine ⟨fun _ ↦ Metric.mem_closedBall_self zero_le_one, fun _ _ ↦ rfl, fun k i ↦ ?_,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    rw [Optimization.mem_hilbertSubdiff_iff]
    intro y
    fin_cases i <;> simp [f, g, gFix, e₀, EuclideanSpace.inner_single_left]
  have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ⊆ feasibleSet X := by
    rw [feasibleSet_def, Set.subset_iInter_iff]
    exact fun _ _ h ↦ h
  have hmin : IsMinimizer f X 0 := by
    refine ⟨hball (Metric.mem_closedBall_self zero_le_one), fun y _ ↦ ?_⟩
    simp [totalObj_apply, f, Fin.sum_univ_two]
  have hx0 : ∀ i, x 0 i = 0 := fun _ ↦ rfl
  have hz0 : ∀ i, z 0 i = 0 := fun i ↦ by simp [z, hx0]
  have hd0 : d 0 0 = e₀ ∧ d 0 1 = -e₀ := by
    have hev0 : Even 0 := Even.zero
    constructor <;> simp [d, g, gFix, A, hev0, Fin.sum_univ_two]
  have hx1 : x 1 0 = -e₀ ∧ x 1 1 = e₀ := by
    have hc0 : c 0 = 1 := by simp [c]
    have hmem_neg : -e₀ ∈ X 0 := by rw [Metric.mem_closedBall, dist_zero_right, norm_neg, he₀_norm]
    have hmem_pos : e₀ ∈ X 1 := by rw [Metric.mem_closedBall, dist_zero_right, he₀_norm]
    constructor
    · change Optimization.metricProj (X 0) (z 0 0 - c 0 • d 0 0) = -e₀
      rw [hz0 0, hc0, hd0.1, one_smul, zero_sub]
      exact Optimization.metricProj_eq_self hmem_neg
    · change Optimization.metricProj (X 1) (z 0 1 - c 0 • d 0 1) = e₀
      rw [hz0 1, hc0, hd0.2, one_smul, zero_sub, neg_neg]
      exact Optimization.metricProj_eq_self hmem_pos
  refine ⟨x, z, g, d, hprob, hbd, hA, hc, htraj, hmin, hball, fun α₁ α₂ hα hle ↦ ?_⟩
  have hf_sum : ∑ i, (f i (feasibleAvg X 0 1 x 1) - f i 0) = 0 := by
    simp [f, Fin.sum_univ_two]
  have hx1_sq : ∑ i, ‖x 1 i - 0‖ ^ 2 = 2 := by
    rw [Fin.sum_univ_two, hx1.1, hx1.2, sub_zero, sub_zero, norm_neg, he₀_norm]; norm_num
  have herr_sq : ∑ i, ‖alg1Error x z 1 i‖ ^ 2 = 2 := by
    rw [Fin.sum_univ_two, alg1Error_succ, alg1Error_succ, zero_add, hx1.1, hx1.2, hz0 0, hz0 1,
      sub_zero, sub_zero, norm_neg, he₀_norm]; norm_num
  have hx0_sq : ∑ i, ‖x 0 i - 0‖ ^ 2 = 0 := by simp [hx0]
  rw [hf_sum, hx1_sq, herr_sq, hx0_sq] at hle
  linarith

end DescentInequalities

end Papers.arxiv_1909_04351
