/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
César A. Uribe, Hoi-To Wai, and Mahnoosh Alizadeh, "Resilient Distributed Optimization Algorithms
for Resource Allocation", arXiv:1904.02638v2, https://arxiv.org/abs/1904.02638v2. Original paper
copyright (c) 2019 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1904_02638.ResilientPDA
public import Papers.arxiv_1904_02638.RobustMean

/-!
# End-to-End Resilient PD-DRA Convergence and Step-Size Tradeoff

Formalization of the end-to-end closed-loop composition discussed after Theorem 1
(Section 4.1, `cdc_final_arxiv.tex` lines 748–759) together with the dual-iterate
boundedness remark after Lemma 2 (line 709) and a concrete non-degenerate multi-agent
intended-domain witness verifying joint consistency of every hypothesis of Lemma 1, Proposition 1,
Proposition 2, Lemma 2, and Theorem 1:

1. **Dual-iterate uniform boundedness** (`cdc_final_arxiv.tex` line 709):
   `dual_iter_le_of_constraint_le` proves that whenever `gBar t ≤ M` along the trajectory and
   `0 < γ`, `0 < υ`, `γ * υ ≤ 1`, the dual iterates satisfy
   `0 ≤ λ_t^{(k)} ≤ max (λ_t^{(0)}) (M / υ)` uniformly in `k`.
2. **Closed-loop resilient PD-DRA trajectories**:
   `closedLoopResilientIter` couples the primal-dual update `resilientStep` with an arbitrary
   uplink Byzantine attack stream `b : ℕ → Fin N → ℝ^d` and an oblivious robust mean estimator
   `est : (Fin N → ℝ^d) → ℝ^d` (instantiated with `medianTrimmedEstimator` and
   `covTrimmedEstimator`).
   - `closedLoop_median_limsup_bound`: end-to-end `O(α^2 R^2 d)` asymptotic neighborhood bound
     when using the median-anchored trimmed mean estimator (Eq. (17)).
   - `closedLoop_cov_limsup_bound`: end-to-end dimension-free `O(α R^2)` asymptotic neighborhood
     bound when using the bounded-covariance trimmed mean estimator (Proposition 2).
3. **Step-size tradeoff** (`cdc_final_arxiv.tex` lines 752–759):
   `contractionFactor_minimized_at_quarter` proves that `γ ↦ 1 - γ * μ + 2 * γ ^ 2 * L_Φ ^ 2` is
   uniquely minimized at `γ = μ / (4 * L_Φ ^ 2)` with minimum value `1 - μ ^ 2 / (8 * L_Φ ^ 2)`,
   while `asymptoticRadiusCoeff_strictMonoOn` proves that
   `γ ↦ (4 / μ + 2 * γ) / (μ - 2 * γ * L_Φ ^ 2)` is strictly increasing on `(0, μ / (2 * L_Φ ^ 2))`
   with right-hand limit `4 / μ ^ 2` as `γ → 0⁺`.
4. **Joint intended-domain non-vacuity witness**:
   `multiAgent_resilient_witness` constructs a concrete `N = 5`, `|A| = 1` (`|H| = 4`), `d = 2`,
   `T = 1` multi-agent quadratic-utility linear-constraint problem with compact balls
   `C_i = closedBall 0 1`, `U_i(x) = (1 / 2) * ‖x‖^2`, `g_0(x) = ⟪e_0, x⟫ - 1`, `υ = 1`, `α = 1/5`
   and an explicit unbounded-style Byzantine perturbation `b_k = (1000, -1000)`, proving jointly:
   compactness/origin/diameter bounds, Assumption H1, conservative feasibility implying robust
   feasibility (Lemma 1), Lipschitz continuity of `modPddraOp`, unique saddle point, dual
   boundedness, and closed-loop convergence for both the median-trimmed and covariance-trimmed
   estimators.

## Main declarations

- `Papers.arxiv_1904_02638.dual_iter_le_of_constraint_le`.
- `Papers.arxiv_1904_02638.extendHonestProfile`,
  `Papers.arxiv_1904_02638.closedLoopResilientIter`,
  `Papers.arxiv_1904_02638.closedLoop_median_limsup_bound`,
  `Papers.arxiv_1904_02638.closedLoop_cov_limsup_bound`.
- `Papers.arxiv_1904_02638.contractionFactor_minimized_at_quarter`,
  `Papers.arxiv_1904_02638.asymptoticRadiusCoeff_strictMonoOn`,
  `Papers.arxiv_1904_02638.asymptoticRadiusCoeff_tendsto_zero`.
- `Papers.arxiv_1904_02638.multiAgent_resilient_witness`.

## Source correspondence

From `cdc_final_arxiv.tex` (`arXiv:1904.02638v2`):

- Line 709 remark on dual boundedness: `dual_iter_le_of_constraint_le`.
- Section 4.1 (lines 748–751): `closedLoopResilientIter`,
  `closedLoop_median_limsup_bound`, `closedLoop_cov_limsup_bound`.
- Section 4.1 (lines 752–759): `contractionFactor_minimized_at_quarter`,
  `asymptoticRadiusCoeff_strictMonoOn`, `asymptoticRadiusCoeff_tendsto_zero`.

## Formalization notes

Uses the repaired `μ = υ / |H|` and `1 / |H|` primal gradient scaling from `ResilientPDA.lean` and
the repaired constants from `RobustMean.lean`; see `README.md` (`## Formalization Notes`).
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_1904_02638

section DualBoundedness

private lemma dual_step_le_of_le {γ υ lam lamBar gVal M : ℝ} (hγ : 0 < γ) (hυ : 0 < υ)
    (hγυ : γ * υ ≤ 1) (hlamBar : 0 ≤ lamBar) (hlam : lam ≤ lamBar) (hg : gVal ≤ M)
    (hM : M / υ ≤ lamBar) :
    max 0 (lam + γ * (gVal - υ * lam)) ≤ lamBar := by
  refine max_le hlamBar ?_
  have hM' : M ≤ υ * lamBar := ((div_le_iff₀ hυ).mp hM).trans_eq (mul_comm lamBar υ)
  have h1 : 0 ≤ 1 - γ * υ := sub_nonneg.mpr hγυ
  have hrew : lam + γ * (gVal - υ * lam) = (1 - γ * υ) * lam + γ * gVal := by ring
  rw [hrew]
  have h2 : (1 - γ * υ) * lam ≤ (1 - γ * υ) * lamBar := mul_le_mul_of_nonneg_left hlam h1
  have h3 : γ * gVal ≤ γ * (υ * lamBar) :=
    mul_le_mul_of_nonneg_left (hg.trans hM') hγ.le
  linarith

/-- Uniform dual-iterate boundedness along `resilientIter`: if `0 < γ`, `0 < υ`, `γ * υ ≤ 1`,
`0 ≤ lamBar`, `z₀.snd t ≤ lamBar`, `M / υ ≤ lamBar`, and every evaluated constraint satisfies
`gBar t ((|H| / N) • θHat k) ≤ M`, then `0 ≤ (z k).snd t ≤ lamBar` for every `k : ℕ` and `t`. -/
theorem dual_iter_le_of_constraint_le {N d T : ℕ} (H : Finset (Fin N))
    (C : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {υ γ M lamBar : ℝ} (hυ : 0 < υ) (hγ : 0 < γ) (hγυ : γ * υ ≤ 1)
    (hlamBar : 0 ≤ lamBar) (hM : M / υ ≤ lamBar)
    {z₀ : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ H} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hz₀_nn : ∀ t : Fin T, 0 ≤ z₀.snd t) (hz₀_le : ∀ t : Fin T, z₀.snd t ≤ lamBar)
    (θHat : ℕ → EuclideanSpace ℝ (Fin d))
    (hg_le : ∀ k t, gBar t (((H.card : ℝ) / (N : ℝ)) • θHat k) ≤ M) (k : ℕ) (t : Fin T) :
    0 ≤ (resilientIter H C gradU gBar gradG υ γ z₀ θHat k).snd t ∧
      (resilientIter H C gradU gBar gradG υ γ z₀ θHat k).snd t ≤ lamBar := by
  induction k with
  | zero => exact ⟨hz₀_nn t, hz₀_le t⟩
  | succ k ih =>
    change 0 ≤ resilientDualStep H gBar υ γ _ (θHat k) t ∧
      resilientDualStep H gBar υ γ _ (θHat k) t ≤ lamBar
    exact ⟨le_max_left 0 _,
      dual_step_le_of_le hγ hυ hγυ hlamBar ih.2 (hg_le k t) hM⟩

end DualBoundedness

section ClosedLoopResilientPDDRA

/-- Extend an honest-agent primal profile `θH` on `honestSet A` to all `Fin N` by placing `0` on
compromised channels `A` (which are immediately overwritten by `byzantineSignal A`). -/
@[expose] def extendHonestProfile {N d : ℕ} (A : Finset (Fin N))
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ honestSet A} ↦ EuclideanSpace ℝ (Fin d)))
    (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  by classical exact if h : i ∈ honestSet A then θH ⟨i, h⟩ else 0

/-- The honest sample mean of `byzantineSignal A (extendHonestProfile A θH) b` over `honestSet A`
coincides with `honestProfileMean (honestSet A) θH`, independently of the Byzantine messages `b`. -/
theorem honestSampleMean_byzantineSignal_eq {N d : ℕ} (A : Finset (Fin N))
    (θH : PiLp 2 (fun _ : {i : Fin N // i ∈ honestSet A} ↦ EuclideanSpace ℝ (Fin d)))
    (b : Fin N → EuclideanSpace ℝ (Fin d)) :
    honestSampleMean (byzantineSignal A (extendHonestProfile A θH) b) (honestSet A) =
      honestProfileMean (honestSet A) θH := by
  classical
  rw [honestSampleMean_def, ProbabilityTheory.subsetVecMean_def, honestProfileMean_def]
  congr 1
  rw [← Finset.sum_coe_sort (honestSet A)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [byzantineSignal_of_mem_honestSet _ _ i.property]
  simp [extendHonestProfile, i.property]

/-- Closed-loop Resilient PD-DRA trajectory (Algorithm 3): at each round `k`, the coordinator
observes `r_k = byzantineSignal A (extendHonestProfile A z_k.fst) (b k)`, computes
`θHat_k = est r_k`, and executes `resilientStep`. -/
@[expose] noncomputable def closedLoopResilientIter {N d T : ℕ} (A : Finset (Fin N))
    (C : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ γ : ℝ)
    (est : (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (b : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (z₀ : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ honestSet A} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))) :
    ℕ → WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ honestSet A} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))
  | 0 => z₀
  | k + 1 =>
    let zk := closedLoopResilientIter A C gradU gBar gradG υ γ est b z₀ k
    let rk := byzantineSignal A (extendHonestProfile A zk.fst) (b k)
    resilientStep (honestSet A) C gradU gBar gradG υ γ zk (est rk)

/-- The closed-loop trajectory `closedLoopResilientIter` equals `resilientIter` driven by its own
realized estimator sequence `k ↦ est (byzantineSignal A (extendHonestProfile A (z k).fst) (b k))`.
-/
theorem closedLoopResilientIter_eq_resilientIter {N d T : ℕ} (A : Finset (Fin N))
    (C : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ γ : ℝ)
    (est : (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (b : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (z₀ : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ honestSet A} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))) (k : ℕ) :
    let z := closedLoopResilientIter A C gradU gBar gradG υ γ est b z₀
    let θHat : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦
      est (byzantineSignal A (extendHonestProfile A (z n).fst) (b n))
    z k = resilientIter (honestSet A) C gradU gBar gradG υ γ z₀ θHat k := by
  intro z θHat
  induction k with
  | zero => rfl
  | succ k ih =>
    change resilientStep (honestSet A) C gradU gBar gradG υ γ (z k) (θHat k) =
      resilientStep (honestSet A) C gradU gBar gradG υ γ
        (resilientIter (honestSet A) C gradU gBar gradG υ γ z₀ θHat k) (θHat k)
    rw [ih]

/-- Honest-agent cardinality lower bound: if `|A| ≤ α * N`, then `(1 - α) * N ≤ |honestSet A|`. -/
theorem card_honestSet_ge_of_attack_le {N : ℕ} (A : Finset (Fin N)) {α : ℝ}
    (hA : (A.card : ℝ) ≤ α * (N : ℝ)) :
    (1 - α) * (N : ℝ) ≤ ((honestSet A).card : ℝ) := by
  have hcard : (honestSet A).card + A.card = N := by
    rw [honestSet_def]
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    simpa only [Finset.card_univ, Fintype.card_fin] using h1
  have hcast : ((honestSet A).card : ℝ) + (A.card : ℝ) = (N : ℝ) := by exact_mod_cast hcard
  linarith

/-- Feasibility invariance of `closedLoopResilientIter`. -/
theorem mem_closedLoopResilientIter {N d T : ℕ} (A : Finset (Fin N))
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (hne : ∀ i ∈ honestSet A, (C i).Nonempty)
    (hcl : ∀ i ∈ honestSet A, IsClosed (C i))
    (hcv : ∀ i ∈ honestSet A, Convex ℝ (C i))
    (gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (υ γ : ℝ)
    (est : (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (b : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    {z₀ : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ honestSet A} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hz₀ : z₀ ∈ MonotoneOperator.saddleSet (honestPrimalSet (honestSet A) C) (dualNonnegSet T))
    (k : ℕ) :
    closedLoopResilientIter A C gradU gBar gradG υ γ est b z₀ k ∈
      MonotoneOperator.saddleSet (honestPrimalSet (honestSet A) C) (dualNonnegSet T) := by
  let z := closedLoopResilientIter A C gradU gBar gradG υ γ est b z₀
  let θHat : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦
    est (byzantineSignal A (extendHonestProfile A (z n).fst) (b n))
  have hKcl : IsClosed (MonotoneOperator.saddleSet (honestPrimalSet (honestSet A) C)
      (dualNonnegSet T)) :=
    MonotoneOperator.isClosed_saddleSet
      (isClosed_primalProductSet fun i ↦ hcl i.val i.property) (isClosed_dualNonnegSet T)
  have hKcv : Convex ℝ (MonotoneOperator.saddleSet (honestPrimalSet (honestSet A) C)
      (dualNonnegSet T)) :=
    MonotoneOperator.convex_saddleSet
      (convex_primalProductSet fun i ↦ hcv i.val i.property) (convex_dualNonnegSet T)
  have hiter : ∀ n, z (n + 1) =
      Optimization.metricProj
        (MonotoneOperator.saddleSet (honestPrimalSet (honestSet A) C) (dualNonnegSet T))
        (z n - γ • (modPddraOp (honestSet A) gradU gBar gradG υ (z n) +
          combinedPerturb (honestSet A) gBar gradG (z n) (θHat n))) := fun n ↦
    resilientStep_eq_metricProj (honestSet A) hne hcl hcv gradU gBar gradG υ γ (z n) (θHat n)
  exact MonotoneOperator.mem_of_perturbed_proj_iter hKcl hKcv hz₀ hiter k

/-- **End-to-end Resilient PD-DRA with Median-Trimmed Estimator (`O(α^2 R^2 d)` neighborhood):**
combining Proposition 1 (`prop1_median_error_bound_diam`), Lemma 2 (`totalPerturbSq_le`), and
Theorem 1 (`thm1_resilient_pddra_limsup`) for any Byzantine attack stream `b` with
`|A| ≤ α * N`, `0 ≤ α < 1 / 2`, compact convex domains `C_i` (`0 ∈ C_i`, `diam ≤ R`), and
uniformly bounded dual iterates `z_k.snd t ≤ lamBar`. -/
theorem closedLoop_median_limsup_bound {N d T : ℕ} [NeZero N] (A : Finset (Fin N))
    {U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU_cv : ∀ i ∈ honestSet A, ConvexOn ℝ univ (U i))
    (hU_grad : ∀ i ∈ honestSet A, ∀ x, HasFDerivAt (U i) (innerSL ℝ (gradU i x)) x)
    (hg_cv : ∀ t, ConvexOn ℝ univ (gBar t))
    (hg_grad : ∀ t x, HasFDerivAt (gBar t) (innerSL ℝ (gradG t x)) x)
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))} {R B L : ℝ}
    (hC : ∀ i ∈ honestSet A, IsCompactZeroMemDiamLe (C i) R)
    (hB0 : 0 ≤ B) (hL0 : 0 ≤ L)
    (hB : ∀ t x, ‖gradG t x‖ ≤ B)
    (hL : ∀ t x y, ‖gradG t x - gradG t y‖ ≤ L * ‖x - y‖)
    {α υ L_Φ γ lamBar : ℝ} (hα₁ : α < 1 / 2) (hA : (A.card : ℝ) ≤ α * (N : ℝ))
    (hυ : 0 < υ) (hL_Φ : 0 ≤ L_Φ) (hγ : 0 < γ)
    (hγ_step : 2 * γ * L_Φ ^ 2 < υ / ((honestSet A).card : ℝ)) (hlamBar : 0 ≤ lamBar)
    (hlip : ∀ z₁ ∈ MonotoneOperator.saddleSet (honestPrimalSet (honestSet A) C) (dualNonnegSet T),
      ∀ z₂ ∈ MonotoneOperator.saddleSet (honestPrimalSet (honestSet A) C) (dualNonnegSet T),
      ‖modPddraOp (honestSet A) gradU gBar gradG υ z₁ -
          modPddraOp (honestSet A) gradU gBar gradG υ z₂‖ ≤ L_Φ * ‖z₁ - z₂‖)
    {zStar : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ honestSet A} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hzStar_mem : zStar ∈ MonotoneOperator.saddleSet
      (honestPrimalSet (honestSet A) C) (dualNonnegSet T))
    (hzStar_sp : IsSaddlePointOn (honestPrimalSet (honestSet A) C) (dualNonnegSet T)
      (modRegLagrangian (honestSet A) U gBar υ) zStar.fst zStar.snd)
    {z₀ : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ honestSet A} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hz₀ : z₀ ∈ MonotoneOperator.saddleSet (honestPrimalSet (honestSet A) C) (dualNonnegSet T))
    (b : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (hlam_bd : ∀ k t,
      (closedLoopResilientIter A C gradU gBar gradG υ γ
        (fun r ↦ medianTrimmedEstimator r α) b z₀ k).snd t ≤ lamBar) :
    let H := honestSet A
    let μ := υ / (H.card : ℝ)
    let z := closedLoopResilientIter A C gradU gBar gradG υ γ
      (fun r ↦ medianTrimmedEstimator r α) b z₀
    let Ebar := ((lamBar * L * (T : ℝ)) ^ 2 + (B * (T : ℝ)) ^ 2) *
      ((8 * α / (1 - α)) * R * Real.sqrt d) ^ 2
    Filter.limsup (fun k ↦ ‖z k - zStar‖ ^ 2) Filter.atTop ≤
      ((4 / μ + 2 * γ) / (μ - 2 * γ * L_Φ ^ 2)) * Ebar := by
  intro H μ z Ebar
  have hHcard : (1 - α) * (N : ℝ) ≤ (H.card : ℝ) := card_honestSet_ge_of_attack_le A hA
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := lt_of_lt_of_le (mul_pos (by linarith) hN_pos) hHcard
  have hHne : H.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hH_pos)
  have ⟨i₀, hi₀⟩ := hHne
  have hR0 : 0 ≤ R := nonneg_of_isCompactZeroMemDiamLe (hC i₀ hi₀)
  have hne : ∀ i ∈ H, (C i).Nonempty := fun i hi ↦ ⟨0, (hC i hi).2.2.1⟩
  have hcl : ∀ i ∈ H, IsClosed (C i) := fun i hi ↦ (hC i hi).1.isClosed
  have hcv : ∀ i ∈ H, Convex ℝ (C i) := fun i hi ↦ (hC i hi).2.1
  let θHat : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦
    medianTrimmedEstimator (byzantineSignal A (extendHonestProfile A (z n).fst) (b n)) α
  have hz_eq : ∀ n, z n = resilientIter H C gradU gBar gradG υ γ z₀ θHat n := fun n ↦
    closedLoopResilientIter_eq_resilientIter A C gradU gBar gradG υ γ
      (fun r ↦ medianTrimmedEstimator r α) b z₀ n
  have hz_mem : ∀ n, z n ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T) :=
    fun n ↦ mem_closedLoopResilientIter A hne hcl hcv gradU gBar gradG υ γ
      (fun r ↦ medianTrimmedEstimator r α) b hz₀ n
  have hEbar0 : 0 ≤ Ebar := by dsimp only [Ebar]; positivity
  have hE : ∀ k,
      let z' := resilientIter H C gradU gBar gradG υ γ z₀ θHat
      ‖primalPerturb H gradG (z' k).fst (z' k).snd (θHat k)‖ ^ 2 +
        ‖dualPerturb H gBar (z' k).fst (θHat k)‖ ^ 2 ≤ Ebar := by
    intro k z'
    have hzk : z' k = z k := (hz_eq k).symm
    rw [hzk]
    have hpert := totalPerturbSq_le hHne hB0 hL0 hlamBar hg_grad hB hL
      (z := z k) (hz_mem k).2 (hlam_bd k) (θHat k)
    rw [norm_combinedPerturb_sq] at hpert
    have hH_norm : ∀ i ∈ H, ‖byzantineSignal A (extendHonestProfile A (z k).fst) (b k) i‖ ≤ R := by
      intro i hi
      rw [byzantineSignal_of_mem_honestSet _ _ hi]
      have hi' : i ∈ honestSet A := hi
      have hext : extendHonestProfile A (z k).fst i = (z k).fst ⟨i, hi⟩ := by
        simp [extendHonestProfile, hi']
      rw [hext]
      exact norm_le_of_isCompactZeroMemDiamLe (hC i hi) ((hz_mem k).1 ⟨i, hi⟩)
    have hest_bd : ‖θHat k - honestProfileMean H (z k).fst‖ ≤
        (8 * α / (1 - α)) * R * Real.sqrt d := by
      rw [← honestSampleMean_byzantineSignal_eq A (z k).fst (b k)]
      exact prop1_median_error_bound_diam hα₁ hR0 hHcard hH_norm
    have hsq : ‖θHat k - honestProfileMean H (z k).fst‖ ^ 2 ≤
        ((8 * α / (1 - α)) * R * Real.sqrt d) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hest_bd 2
    exact hpert.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hlim := thm1_resilient_pddra_limsup hHne hU_cv hU_grad hg_cv hg_grad hne hcl hcv
    hυ hL_Φ hγ hγ_step hEbar0 hlip hzStar_mem hzStar_sp hz₀ θHat hE
  have hfun : (fun k ↦ ‖z k - zStar‖ ^ 2) =
      fun k ↦ ‖resilientIter H C gradU gBar gradG υ γ z₀ θHat k - zStar‖ ^ 2 := by
    ext k; rw [hz_eq k]
  rw [hfun]
  exact hlim

/-- **End-to-end Resilient PD-DRA with Covariance-Trimmed Estimator (dimension-free `O(α R^2)`
neighborhood):** combining Proposition 2 (`prop2_cov_error_bound_diam`), Lemma 2
(`totalPerturbSq_le`), and Theorem 1 (`thm1_resilient_pddra_limsup`) for `0 ≤ α < 1 / 4`. -/
theorem closedLoop_cov_limsup_bound {N d T : ℕ} [NeZero N] (A : Finset (Fin N))
    {U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hU_cv : ∀ i ∈ honestSet A, ConvexOn ℝ univ (U i))
    (hU_grad : ∀ i ∈ honestSet A, ∀ x, HasFDerivAt (U i) (innerSL ℝ (gradU i x)) x)
    (hg_cv : ∀ t, ConvexOn ℝ univ (gBar t))
    (hg_grad : ∀ t x, HasFDerivAt (gBar t) (innerSL ℝ (gradG t x)) x)
    {C : Fin N → Set (EuclideanSpace ℝ (Fin d))} {R B L : ℝ}
    (hC : ∀ i ∈ honestSet A, IsCompactZeroMemDiamLe (C i) R)
    (hB0 : 0 ≤ B) (hL0 : 0 ≤ L)
    (hB : ∀ t x, ‖gradG t x‖ ≤ B)
    (hL : ∀ t x y, ‖gradG t x - gradG t y‖ ≤ L * ‖x - y‖)
    {α υ L_Φ γ lamBar : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1 / 4) (hA : (A.card : ℝ) ≤ α * (N : ℝ))
    (hυ : 0 < υ) (hL_Φ : 0 ≤ L_Φ) (hγ : 0 < γ)
    (hγ_step : 2 * γ * L_Φ ^ 2 < υ / ((honestSet A).card : ℝ)) (hlamBar : 0 ≤ lamBar)
    (hlip : ∀ z₁ ∈ MonotoneOperator.saddleSet (honestPrimalSet (honestSet A) C) (dualNonnegSet T),
      ∀ z₂ ∈ MonotoneOperator.saddleSet (honestPrimalSet (honestSet A) C) (dualNonnegSet T),
      ‖modPddraOp (honestSet A) gradU gBar gradG υ z₁ -
          modPddraOp (honestSet A) gradU gBar gradG υ z₂‖ ≤ L_Φ * ‖z₁ - z₂‖)
    {zStar : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ honestSet A} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hzStar_mem : zStar ∈ MonotoneOperator.saddleSet
      (honestPrimalSet (honestSet A) C) (dualNonnegSet T))
    (hzStar_sp : IsSaddlePointOn (honestPrimalSet (honestSet A) C) (dualNonnegSet T)
      (modRegLagrangian (honestSet A) U gBar υ) zStar.fst zStar.snd)
    {z₀ : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ honestSet A} ↦ EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin T))}
    (hz₀ : z₀ ∈ MonotoneOperator.saddleSet (honestPrimalSet (honestSet A) C) (dualNonnegSet T))
    (b : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (hlam_bd : ∀ k t,
      (closedLoopResilientIter A C gradU gBar gradG υ γ
        (fun r ↦ covTrimmedEstimator r α) b z₀ k).snd t ≤ lamBar) :
    let H := honestSet A
    let μ := υ / (H.card : ℝ)
    let z := closedLoopResilientIter A C gradU gBar gradG υ γ
      (fun r ↦ covTrimmedEstimator r α) b z₀
    let Ebar := ((lamBar * L * (T : ℝ)) ^ 2 + (B * (T : ℝ)) ^ 2) * (64 * α * R ^ 2)
    Filter.limsup (fun k ↦ ‖z k - zStar‖ ^ 2) Filter.atTop ≤
      ((4 / μ + 2 * γ) / (μ - 2 * γ * L_Φ ^ 2)) * Ebar := by
  intro H μ z Ebar
  have hHcard : (1 - α) * (N : ℝ) ≤ (H.card : ℝ) := card_honestSet_ge_of_attack_le A hA
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := lt_of_lt_of_le (mul_pos (by linarith) hN_pos) hHcard
  have hHne : H.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hH_pos)
  have ⟨i₀, hi₀⟩ := hHne
  have hR0 : 0 ≤ R := nonneg_of_isCompactZeroMemDiamLe (hC i₀ hi₀)
  have hne : ∀ i ∈ H, (C i).Nonempty := fun i hi ↦ ⟨0, (hC i hi).2.2.1⟩
  have hcl : ∀ i ∈ H, IsClosed (C i) := fun i hi ↦ (hC i hi).1.isClosed
  have hcv : ∀ i ∈ H, Convex ℝ (C i) := fun i hi ↦ (hC i hi).2.1
  let θHat : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦
    covTrimmedEstimator (byzantineSignal A (extendHonestProfile A (z n).fst) (b n)) α
  have hz_eq : ∀ n, z n = resilientIter H C gradU gBar gradG υ γ z₀ θHat n := fun n ↦
    closedLoopResilientIter_eq_resilientIter A C gradU gBar gradG υ γ
      (fun r ↦ covTrimmedEstimator r α) b z₀ n
  have hz_mem : ∀ n, z n ∈ MonotoneOperator.saddleSet (honestPrimalSet H C) (dualNonnegSet T) :=
    fun n ↦ mem_closedLoopResilientIter A hne hcl hcv gradU gBar gradG υ γ
      (fun r ↦ covTrimmedEstimator r α) b hz₀ n
  have hEbar0 : 0 ≤ Ebar := by dsimp only [Ebar]; positivity
  have hE : ∀ k,
      let z' := resilientIter H C gradU gBar gradG υ γ z₀ θHat
      ‖primalPerturb H gradG (z' k).fst (z' k).snd (θHat k)‖ ^ 2 +
        ‖dualPerturb H gBar (z' k).fst (θHat k)‖ ^ 2 ≤ Ebar := by
    intro k z'
    have hzk : z' k = z k := (hz_eq k).symm
    rw [hzk]
    have hpert := totalPerturbSq_le hHne hB0 hL0 hlamBar hg_grad hB hL
      (z := z k) (hz_mem k).2 (hlam_bd k) (θHat k)
    rw [norm_combinedPerturb_sq] at hpert
    have hH_norm : ∀ i ∈ H, ‖byzantineSignal A (extendHonestProfile A (z k).fst) (b k) i‖ ≤ R := by
      intro i hi
      rw [byzantineSignal_of_mem_honestSet _ _ hi]
      have hi' : i ∈ honestSet A := hi
      have hext : extendHonestProfile A (z k).fst i = (z k).fst ⟨i, hi⟩ := by
        simp [extendHonestProfile, hi']
      rw [hext]
      exact norm_le_of_isCompactZeroMemDiamLe (hC i hi) ((hz_mem k).1 ⟨i, hi⟩)
    have hest_bd : ‖θHat k - honestProfileMean H (z k).fst‖ ≤ 8 * R * Real.sqrt α := by
      rw [← honestSampleMean_byzantineSignal_eq A (z k).fst (b k)]
      exact prop2_cov_error_bound_diam hα₀ hα₁ hR0 hHcard hH_norm
    have hsq : ‖θHat k - honestProfileMean H (z k).fst‖ ^ 2 ≤ 64 * α * R ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hest_bd 2
      have h2 : (8 * R * Real.sqrt α) ^ 2 = 64 * α * R ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hα₀]
        ring
      exact h1.trans_eq h2
    exact hpert.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hlim := thm1_resilient_pddra_limsup hHne hU_cv hU_grad hg_cv hg_grad hne hcl hcv
    hυ hL_Φ hγ hγ_step hEbar0 hlip hzStar_mem hzStar_sp hz₀ θHat hE
  have hfun : (fun k ↦ ‖z k - zStar‖ ^ 2) =
      fun k ↦ ‖resilientIter H C gradU gBar gradG υ γ z₀ θHat k - zStar‖ ^ 2 := by
    ext k; rw [hz_eq k]
  rw [hfun]
  exact hlim

end ClosedLoopResilientPDDRA

section StepSizeTradeoff

/-- **Step-size speed optimization (`cdc_final_arxiv.tex` lines 754–756):** for `0 < L_Φ`,
the contraction factor `γ ↦ 1 - γ * μ + 2 * γ ^ 2 * L_Φ ^ 2` attains its global minimum
`1 - μ ^ 2 / (8 * L_Φ ^ 2)` uniquely at `γ = μ / (4 * L_Φ ^ 2)`. -/
theorem contractionFactor_minimized_at_quarter {μ L_Φ : ℝ} (hL : 0 < L_Φ) (γ : ℝ) :
    1 - μ ^ 2 / (8 * L_Φ ^ 2) ≤ 1 - γ * μ + 2 * γ ^ 2 * L_Φ ^ 2 ∧
      (1 - γ * μ + 2 * γ ^ 2 * L_Φ ^ 2 = 1 - μ ^ 2 / (8 * L_Φ ^ 2) ↔
        γ = μ / (4 * L_Φ ^ 2)) := by
  have hL2 : L_Φ ^ 2 ≠ 0 := pow_ne_zero 2 hL.ne'
  have hcomplete :
      (1 - γ * μ + 2 * γ ^ 2 * L_Φ ^ 2) - (1 - μ ^ 2 / (8 * L_Φ ^ 2)) =
        2 * L_Φ ^ 2 * (γ - μ / (4 * L_Φ ^ 2)) ^ 2 := by
    field_simp [hL2]
    ring
  refine ⟨by nlinarith [sq_nonneg (γ - μ / (4 * L_Φ ^ 2)), sq_pos_of_pos hL], ?_⟩
  constructor
  · intro heq
    have h0 : 2 * L_Φ ^ 2 * (γ - μ / (4 * L_Φ ^ 2)) ^ 2 = 0 := by linarith
    have hsq0 : (γ - μ / (4 * L_Φ ^ 2)) ^ 2 = 0 :=
      (mul_eq_zero.mp h0).resolve_left (by positivity)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · intro hγ
    subst hγ
    linarith [show 2 * L_Φ ^ 2 * (μ / (4 * L_Φ ^ 2) - μ / (4 * L_Φ ^ 2)) ^ 2 = 0 by ring]

/-- **Step-size accuracy monotonicity (`cdc_final_arxiv.tex` lines 757–758):** for `0 < μ`,
the asymptotic neighborhood coefficient `γ ↦ (4 / μ + 2 * γ) / (μ - 2 * γ * L_Φ ^ 2)`
is strictly increasing on `{γ | 0 ≤ γ ∧ 2 * γ * L_Φ ^ 2 < μ}`. -/
theorem asymptoticRadiusCoeff_strictMonoOn {μ L_Φ : ℝ} (hμ : 0 < μ) :
    StrictMonoOn (fun γ ↦ (4 / μ + 2 * γ) / (μ - 2 * γ * L_Φ ^ 2))
      {γ : ℝ | 0 ≤ γ ∧ 2 * γ * L_Φ ^ 2 < μ} := by
  intro γ₁ h₁ γ₂ h₂ hlt
  have hd₁ : 0 < μ - 2 * γ₁ * L_Φ ^ 2 := sub_pos.mpr h₁.2
  have hd₂ : 0 < μ - 2 * γ₂ * L_Φ ^ 2 := sub_pos.mpr h₂.2
  rw [div_lt_div_iff₀ hd₁ hd₂]
  have hnum : (4 / μ + 2 * γ₁) * (μ - 2 * γ₂ * L_Φ ^ 2) <
      (4 / μ + 2 * γ₂) * (μ - 2 * γ₁ * L_Φ ^ 2) := by
    have hdiff :
        (4 / μ + 2 * γ₂) * (μ - 2 * γ₁ * L_Φ ^ 2) -
          (4 / μ + 2 * γ₁) * (μ - 2 * γ₂ * L_Φ ^ 2) =
          (γ₂ - γ₁) * (2 * μ + 8 * L_Φ ^ 2 / μ) := by
      field_simp [hμ.ne']
      ring
    have hpos : 0 < (γ₂ - γ₁) * (2 * μ + 8 * L_Φ ^ 2 / μ) :=
      mul_pos (sub_pos.mpr hlt) (by positivity)
    linarith
  exact hnum

/-- As `γ → 0`, the asymptotic neighborhood coefficient `(4 / μ + 2 * γ) / (μ - 2 * γ * L_Φ ^ 2)`
converges to its infimal value `4 / μ ^ 2`. -/
theorem asymptoticRadiusCoeff_tendsto_zero {μ L_Φ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun γ ↦ (4 / μ + 2 * γ) / (μ - 2 * γ * L_Φ ^ 2)) (𝓝 0) (𝓝 (4 / μ ^ 2)) := by
  have hnum : Tendsto (fun γ ↦ 4 / μ + 2 * γ) (𝓝 0) (𝓝 (4 / μ + 2 * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
  have hden : Tendsto (fun γ ↦ μ - 2 * γ * L_Φ ^ 2) (𝓝 0) (𝓝 (μ - 2 * 0 * L_Φ ^ 2)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.mul tendsto_id).mul tendsto_const_nhds)
  have hlim := hnum.div hden (by simp [hμ.ne'])
  have hval : (4 / μ + 2 * 0) / (μ - 2 * 0 * L_Φ ^ 2) = 4 / μ ^ 2 := by
    simp only [mul_zero, zero_mul, add_zero, sub_zero, div_div, sq]
  rwa [hval] at hlim

end StepSizeTradeoff

section IntendedDomainWitness

/-- **Concrete multi-agent intended-domain non-vacuity witness (`N = 5`, `|A| = 1`, `|H| = 4`,
`d = 2`, `T = 1`):**
- Constraint sets: `C i = Metric.closedBall 0 1` (`0 ∈ C i`, `diam ≤ 2`, `R = 2`).
- Utilities: `U i x = (1 / 2) * ‖x‖ ^ 2` (`∇U_i(x) = x`).
- Resource constraint: `g 0 x = ⟪e_0, x⟫ - 1` (`∇g_0(x) = e_0`, `B = 1`, `L = 0`).
- Attack set: `A = {4}` (`|A| = 1`, `α = 1 / 5 < 1 / 4`, `H = {0, 1, 2, 3}`, `|H| = 4`).
- Regularization `υ = 1`, operator Lipschitz constant `L_Φ = 2`, step size `γ = 1 / 64`,
  and persistent Byzantine attack `b k i = (1000, -1000)`.
Verifies jointly: compact-origin-diameter hypotheses, Lemma 1 conservative-to-robust feasibility
for `θH = 0`, Lipschitz continuity of `modPddraOp`, unique saddle-point existence, uniform dual
boundedness (`lamBar = 4`), and closed-loop neighborhood convergence under both
`medianTrimmedEstimator` and `covTrimmedEstimator`. -/
theorem multiAgent_resilient_witness :
    let N := 5
    let d := 2
    let T := 1
    let A : Finset (Fin N) := {⟨4, by decide⟩}
    let C : Fin N → Set (EuclideanSpace ℝ (Fin d)) := fun _ ↦ Metric.closedBall 0 1
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    let U : Fin N → EuclideanSpace ℝ (Fin d) → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let gradU : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ x ↦ x
    let g : Fin T → EuclideanSpace ℝ (Fin d) → ℝ := fun _ x ↦ ⟪e₀, x⟫_ℝ - 1
    let gradG : Fin T → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ ↦ e₀
    let gBar : Fin T → EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ conservativeConstraint A (g t) 2 1 0
    let υ : ℝ := 1
    let γ : ℝ := 1 / 64
    let α : ℝ := 1 / 5
    let b : ℕ → Fin N → EuclideanSpace ℝ (Fin d) :=
      fun _ _ ↦ WithLp.toLp 2 (![(1000 : ℝ), -1000])
    let z₀ : WithLp 2 (PiLp 2 (fun _ : {i : Fin N // i ∈ honestSet A} ↦ EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin T)) := 0
    IsRobustFeasibleAlloc A C g 0 ∧
      ∃ zStar ∈ MonotoneOperator.saddleSet (honestPrimalSet (honestSet A) C) (dualNonnegSet T),
        IsSaddlePointOn (honestPrimalSet (honestSet A) C) (dualNonnegSet T)
          (modRegLagrangian (honestSet A) U gBar υ) zStar.fst zStar.snd ∧
        Filter.limsup
          (fun k ↦ ‖closedLoopResilientIter A C gradU gBar gradG υ γ
            (fun r ↦ medianTrimmedEstimator r α) b z₀ k - zStar‖ ^ 2) Filter.atTop ≤
          ((4 / (1 / 4 : ℝ) + 2 * γ) / ((1 / 4 : ℝ) - 2 * γ * 2 ^ 2)) *
            (((4 * 0 * 1) ^ 2 + (1 * 1) ^ 2) * ((8 * α / (1 - α)) * 2 * Real.sqrt 2) ^ 2) ∧
        Filter.limsup
          (fun k ↦ ‖closedLoopResilientIter A C gradU gBar gradG υ γ
            (fun r ↦ covTrimmedEstimator r α) b z₀ k - zStar‖ ^ 2) Filter.atTop ≤
          ((4 / (1 / 4 : ℝ) + 2 * γ) / ((1 / 4 : ℝ) - 2 * γ * 2 ^ 2)) *
            (((4 * 0 * 1) ^ 2 + (1 * 1) ^ 2) * (64 * α * 2 ^ 2)) := by
  intro N d T A C e₀ U gradU g gradG gBar υ γ α b z₀
  have hC_diam : ∀ i : Fin N, IsCompactZeroMemDiamLe (C i) 2 := fun i ↦ by
    refine ⟨isCompact_closedBall 0 1, convex_closedBall 0 1,
      Metric.mem_closedBall_self zero_le_one, fun x hx y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 1 + 1 := add_le_add hx hy
      _ = 2 := by norm_num
  have hC_unit : ∀ i : Fin N, ∀ x ∈ C i, ‖x‖ ≤ 1 := fun _ x hx ↦ by
    simpa only [C, Metric.mem_closedBall, dist_zero_right] using hx
  have hU_cv : ∀ i ∈ honestSet A, ConvexOn ℝ univ (U i) := fun _ _ ↦ by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcross : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have hid : (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 := by
        calc (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2
            = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
              rw [hab, one_mul]
          _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖)]
    dsimp only [U, smul_eq_mul]
    linarith
  have hU_grad : ∀ i ∈ honestSet A, ∀ x, HasFDerivAt (U i) (innerSL ℝ (gradU i x)) x :=
    fun _ _ x ↦ hasFDerivAt_half_norm_sq x
  have hg_grad : ∀ t x, HasFDerivAt (g t) (innerSL ℝ (gradG t x)) x := fun _ x ↦
    (innerSL ℝ e₀).hasFDerivAt.sub_const 1
  have hgBar_cv : ∀ t, ConvexOn ℝ univ (gBar t) := fun t ↦ by
    have hg_cv : ConvexOn ℝ univ (g t) :=
      ((innerSL ℝ e₀).toLinearMap.convexOn convex_univ).sub (concaveOn_const 1 convex_univ)
    exact convexOn_conservativeConstraint A hg_cv 2 1 0
  have hgBar_grad : ∀ t x, HasFDerivAt (gBar t) (innerSL ℝ (gradG t x)) x := fun t x ↦
    hasFDerivAt_conservativeConstraint A (hg_grad t x) 2 1 0
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀]
  have hB : ∀ t x, ‖gradG t x‖ ≤ 1 := fun _ _ ↦ by simp [gradG, he₀_norm]
  have hL : ∀ t x y, ‖gradG t x - gradG t y‖ ≤ 0 * ‖x - y‖ := fun _ _ _ ↦ by simp [gradG]
  have hAcard : A.card = 1 := by decide
  have hHcard_nat : (honestSet A).card = 4 := by decide
  have hHne : (honestSet A).Nonempty := Finset.card_pos.mp (by omega)
  have hcons0 : IsConservativeFeasibleAlloc A C g 2 1 0 0 := by
    refine ⟨fun i ↦ (hC_diam i.val).2.2.1, fun t ↦ ?_⟩
    rw [conservativeConstraint_def, conservativeMargin_def, honestScaledAvg_def]
    simp only [g, PiLp.zero_apply, Finset.sum_const_zero, smul_zero, inner_zero_right, hAcard]
    norm_num [N]
  have hrob0 : IsRobustFeasibleAlloc A C g 0 :=
    conservativeFeasible_subset_robustFeasible A le_rfl (fun j _ ↦ hC_diam j) hg_grad hB hL hcons0
  have hlip : ∀ z₁ ∈ MonotoneOperator.saddleSet (honestPrimalSet (honestSet A) C) (dualNonnegSet T),
      ∀ z₂ ∈ MonotoneOperator.saddleSet (honestPrimalSet (honestSet A) C) (dualNonnegSet T),
      ‖modPddraOp (honestSet A) gradU gBar gradG υ z₁ -
          modPddraOp (honestSet A) gradU gBar gradG υ z₂‖ ≤ 2 * ‖z₁ - z₂‖ := by
    intro z₁ _ z₂ _
    have hsq : ‖modPddraOp (honestSet A) gradU gBar gradG υ z₁ -
        modPddraOp (honestSet A) gradU gBar gradG υ z₂‖ ^ 2 ≤ (2 * ‖z₁ - z₂‖) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
      have hprimal :
          ‖(modPddraOp (honestSet A) gradU gBar gradG υ z₁ -
              modPddraOp (honestSet A) gradU gBar gradG υ z₂).fst‖ ^ 2 ≤
            (1 / 2 : ℝ) * ‖(z₁ - z₂).fst‖ ^ 2 + (2 / 5 : ℝ) * ‖(z₁ - z₂).snd‖ ^ 2 := by
        rw [WithLp.sub_fst, modPddraOp_fst, modPddraOp_fst, PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        have hterm : ∀ i : {i : Fin N // i ∈ honestSet A},
            ‖(modRegGradTheta (honestSet A) gradU gradG υ z₁.fst z₁.snd -
                modRegGradTheta (honestSet A) gradU gradG υ z₂.fst z₂.snd) i‖ ^ 2 ≤
              (1 / 2 : ℝ) * ‖(z₁.fst - z₂.fst) i‖ ^ 2 +
                (1 / 10 : ℝ) * ‖(z₁.snd - z₂.snd) 0‖ ^ 2 := by
          intro i
          simp only [PiLp.sub_apply, modRegGradTheta_apply, gradU, gradG, υ, hHcard_nat, N,
            Nat.cast_ofNat]
          have hvec :
              ((1 / (4 : ℝ)) • (z₁.fst i + (1 : ℝ) • z₁.fst i) +
                  (1 / (5 : ℝ)) • ∑ t : Fin T, z₁.snd t • e₀) -
                ((1 / (4 : ℝ)) • (z₂.fst i + (1 : ℝ) • z₂.fst i) +
                  (1 / (5 : ℝ)) • ∑ t : Fin T, z₂.snd t • e₀) =
                (1 / 2 : ℝ) • (z₁.fst i - z₂.fst i) +
                  ((1 / 5 : ℝ) * (z₁.snd 0 - z₂.snd 0)) • e₀ := by
            simp only [T, Fin.sum_univ_one]
            module
          rw [hvec]
          have htri : ‖(1 / 2 : ℝ) • (z₁.fst i - z₂.fst i) +
                ((1 / 5 : ℝ) * (z₁.snd 0 - z₂.snd 0)) • e₀‖ ≤
              (1 / 2 : ℝ) * ‖z₁.fst i - z₂.fst i‖ +
                (1 / 5 : ℝ) * ‖z₁.snd 0 - z₂.snd 0‖ := by
            calc
              ‖(1 / 2 : ℝ) • (z₁.fst i - z₂.fst i) +
                  ((1 / 5 : ℝ) * (z₁.snd 0 - z₂.snd 0)) • e₀‖
                ≤ ‖(1 / 2 : ℝ) • (z₁.fst i - z₂.fst i)‖ +
                    ‖((1 / 5 : ℝ) * (z₁.snd 0 - z₂.snd 0)) • e₀‖ := norm_add_le _ _
              _ = (1 / 2 : ℝ) * ‖z₁.fst i - z₂.fst i‖ +
                    (1 / 5 : ℝ) * ‖z₁.snd 0 - z₂.snd 0‖ := by
                rw [norm_smul, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by norm_num),
                  norm_mul, Real.norm_of_nonneg (by norm_num)]
          have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (2 * ‖z₁.fst i - z₂.fst i‖ - ‖z₁.snd 0 - z₂.snd 0‖),
            sq_nonneg ‖z₁.fst i - z₂.fst i‖, sq_nonneg ‖z₁.snd 0 - z₂.snd 0‖]
        have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_coe, hHcard_nat] at hsum_le
        simp only [T, Fin.sum_univ_one, nsmul_eq_mul, Nat.cast_ofNat, WithLp.sub_fst,
          WithLp.sub_snd] at hsum_le ⊢
        linarith
      have hdual :
          ‖(modPddraOp (honestSet A) gradU gBar gradG υ z₁ -
              modPddraOp (honestSet A) gradU gBar gradG υ z₂).snd‖ ^ 2 ≤
            (8 / 25 : ℝ) * ‖(z₁ - z₂).fst‖ ^ 2 + 2 * ‖(z₁ - z₂).snd‖ ^ 2 := by
        rw [WithLp.sub_snd, modPddraOp_snd, modPddraOp_snd, PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        simp only [T, Fin.sum_univ_one, PiLp.sub_apply, PiLp.neg_apply, modRegGradLambda_apply,
          gBar, conservativeConstraint_def, g, υ, one_mul, WithLp.sub_fst, WithLp.sub_snd]
        have hdiff :
            -(⟪e₀, honestScaledAvg (honestSet A) z₁.fst⟫_ℝ - 1 + conservativeMargin A 2 1 0 -
                z₁.snd 0) -
              -(⟪e₀, honestScaledAvg (honestSet A) z₂.fst⟫_ℝ - 1 + conservativeMargin A 2 1 0 -
                z₂.snd 0) =
              (z₁.snd 0 - z₂.snd 0) - ⟪e₀, honestScaledAvg (honestSet A) (z₁.fst - z₂.fst)⟫_ℝ := by
          have hlin : honestScaledAvg (honestSet A) (z₁.fst - z₂.fst) =
              honestScaledAvg (honestSet A) z₁.fst - honestScaledAvg (honestSet A) z₂.fst := by
            simp [honestScaledAvg_def, Finset.sum_sub_distrib, smul_sub]
          rw [hlin, inner_sub_right]
          ring
        rw [hdiff]
        have havg_norm : ‖honestScaledAvg (honestSet A) (z₁.fst - z₂.fst)‖ ^ 2 ≤
            (4 / 25 : ℝ) * ∑ i : {i : Fin N // i ∈ honestSet A}, ‖z₁.fst i - z₂.fst i‖ ^ 2 := by
          rw [honestScaledAvg_def, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
          have hcs : ‖∑ i : {i : Fin N // i ∈ honestSet A}, (z₁.fst - z₂.fst) i‖ ^ 2 ≤
              4 * ∑ i : {i : Fin N // i ∈ honestSet A}, ‖z₁.fst i - z₂.fst i‖ ^ 2 := by
            have h1 := norm_sum_le (Finset.univ : Finset {i : Fin N // i ∈ honestSet A})
              (fun i ↦ (z₁.fst - z₂.fst) i)
            have h2 := Finset.sum_mul_sq_le_sq_mul_sq
              (Finset.univ : Finset {i : Fin N // i ∈ honestSet A})
              (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖(z₁.fst - z₂.fst) i‖)
            simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
              hHcard_nat, nsmul_eq_mul, Nat.cast_ofNat, mul_one, PiLp.sub_apply] at h2
            exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
          have hN5 : (1 / (N : ℝ)) ^ 2 = 1 / 25 := by norm_num [N]
          rw [hN5]
          linarith
        have hcs_e : |⟪e₀, honestScaledAvg (honestSet A) (z₁.fst - z₂.fst)⟫_ℝ| ≤
            ‖honestScaledAvg (honestSet A) (z₁.fst - z₂.fst)‖ := by
          have := abs_real_inner_le_norm e₀ (honestScaledAvg (honestSet A) (z₁.fst - z₂.fst))
          rwa [he₀_norm, one_mul] at this
        have habs_tri :
            ‖(z₁.snd 0 - z₂.snd 0) - ⟪e₀, honestScaledAvg (honestSet A) (z₁.fst - z₂.fst)⟫_ℝ‖ ≤
              ‖z₁.snd 0 - z₂.snd 0‖ + ‖honestScaledAvg (honestSet A) (z₁.fst - z₂.fst)‖ := by
          calc
            ‖(z₁.snd 0 - z₂.snd 0) - ⟪e₀, honestScaledAvg (honestSet A) (z₁.fst - z₂.fst)⟫_ℝ‖
              ≤ ‖z₁.snd 0 - z₂.snd 0‖ +
                  ‖⟪e₀, honestScaledAvg (honestSet A) (z₁.fst - z₂.fst)⟫_ℝ‖ := norm_sub_le _ _
            _ ≤ ‖z₁.snd 0 - z₂.snd 0‖ + ‖honestScaledAvg (honestSet A) (z₁.fst - z₂.fst)‖ := by
              rw [Real.norm_eq_abs ⟪e₀, honestScaledAvg (honestSet A) (z₁.fst - z₂.fst)⟫_ℝ]
              linarith
        have hsq2 := pow_le_pow_left₀ (norm_nonneg _) habs_tri 2
        nlinarith [sq_nonneg (‖z₁.snd 0 - z₂.snd 0‖ -
          ‖honestScaledAvg (honestSet A) (z₁.fst - z₂.fst)‖),
          sq_nonneg ‖z₁.snd 0 - z₂.snd 0‖,
          sq_nonneg ‖honestScaledAvg (honestSet A) (z₁.fst - z₂.fst)‖]
      linarith [sq_nonneg ‖(z₁ - z₂).fst‖, sq_nonneg ‖(z₁ - z₂).snd‖]
    nlinarith [norm_nonneg (modPddraOp (honestSet A) gradU gBar gradG υ z₁ -
      modPddraOp (honestSet A) gradU gBar gradG υ z₂), norm_nonneg (z₁ - z₂)]
  have hne : ∀ i ∈ honestSet A, (C i).Nonempty := fun i _ ↦ ⟨0, (hC_diam i).2.2.1⟩
  have hcl : ∀ i ∈ honestSet A, IsClosed (C i) := fun i _ ↦ (hC_diam i).1.isClosed
  have hcv : ∀ i ∈ honestSet A, Convex ℝ (C i) := fun i _ ↦ (hC_diam i).2.1
  obtain ⟨zStar, ⟨hzStar_mem, hzStar_sp⟩, _⟩ :=
    existsUnique_saddlePoint_modRegLagrangian hHne hU_cv hU_grad hgBar_cv hgBar_grad
      (by norm_num [υ]) (by norm_num) hne hcl hcv hlip
  have hz₀_mem :
      z₀ ∈ MonotoneOperator.saddleSet (honestPrimalSet (honestSet A) C) (dualNonnegSet T) :=
    ⟨fun i ↦ (hC_diam i.val).2.2.1, fun _ ↦ le_rfl⟩
  have hdual_of_est : ∀ est : (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d),
      (∀ r : Fin N → EuclideanSpace ℝ (Fin d), (∀ i ∈ honestSet A, ‖r i‖ ≤ 1) →
        ‖est r - honestSampleMean r (honestSet A)‖ ≤ 4) →
      ∀ k t, (closedLoopResilientIter A C gradU gBar gradG υ γ est b z₀ k).snd t ≤ 4 := by
    intro est hest_bd k t
    let z := closedLoopResilientIter A C gradU gBar gradG υ γ est b z₀
    let θHat : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦
      est (byzantineSignal A (extendHonestProfile A (z n).fst) (b n))
    have hz_eq : z k = resilientIter (honestSet A) C gradU gBar gradG υ γ z₀ θHat k :=
      closedLoopResilientIter_eq_resilientIter A C gradU gBar gradG υ γ est b z₀ k
    have hz_mem : ∀ n, z n ∈ MonotoneOperator.saddleSet
        (honestPrimalSet (honestSet A) C) (dualNonnegSet T) :=
      fun n ↦ mem_closedLoopResilientIter A hne hcl hcv gradU gBar gradG υ γ est b hz₀_mem n
    have hg_le : ∀ n s, gBar s ((((honestSet A).card : ℝ) / (N : ℝ)) • θHat n) ≤ 4 := by
      intro n s
      fin_cases s
      let rn := byzantineSignal A (extendHonestProfile A (z n).fst) (b n)
      have hrn_norm : ∀ i ∈ honestSet A, ‖rn i‖ ≤ 1 := fun i hi ↦ by
        dsimp only [rn]
        rw [byzantineSignal_of_mem_honestSet _ _ hi]
        have hext : extendHonestProfile A (z n).fst i = (z n).fst ⟨i, hi⟩ := by
          simp [extendHonestProfile, hi]
        rw [hext]
        exact hC_unit i _ ((hz_mem n).1 ⟨i, hi⟩)
      have hmean_norm : ‖honestSampleMean rn (honestSet A)‖ ≤ 1 := by
        rw [honestSampleMean_def]
        simpa only [sub_zero] using ProbabilityTheory.norm_subsetVecMean_sub_le_of_mem_le
          (c := 0) hHne fun i hi ↦ by simpa only [sub_zero] using hrn_norm i hi
      have hθ_norm : ‖θHat n‖ ≤ 5 := by
        calc ‖θHat n‖ = ‖(θHat n - honestSampleMean rn (honestSet A)) +
              honestSampleMean rn (honestSet A)‖ := by rw [sub_add_cancel]
          _ ≤ ‖θHat n - honestSampleMean rn (honestSet A)‖ +
              ‖honestSampleMean rn (honestSet A)‖ := norm_add_le _ _
          _ ≤ 4 + 1 := add_le_add (hest_bd rn hrn_norm) hmean_norm
          _ = 5 := by norm_num
      have hsc_norm : ‖(((honestSet A).card : ℝ) / (N : ℝ)) • θHat n‖ ≤ 4 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hHcard_nat]
        norm_num [N]
        linarith
      simp only [gBar, conservativeConstraint_def, conservativeMargin_def, g, hAcard, N]
      have hcs := abs_real_inner_le_norm e₀ ((((honestSet A).card : ℝ) / (5 : ℝ)) • θHat n)
      rw [he₀_norm, one_mul] at hcs
      have hle_abs := le_abs_self (⟪e₀, (((honestSet A).card : ℝ) / (5 : ℝ)) • θHat n⟫_ℝ)
      norm_num at hsc_norm ⊢
      linarith
    change (z k).snd t ≤ 4
    rw [hz_eq]
    exact (dual_iter_le_of_constraint_le (honestSet A) C gradU gBar gradG
      (by norm_num [υ]) (by norm_num [γ]) (by norm_num [γ, υ]) (by norm_num) (by norm_num [υ])
      (fun _ ↦ by simp [z₀]) (fun _ ↦ by simp [z₀]) θHat hg_le k t).2
  have hHcard_ge : (1 - α) * (N : ℝ) ≤ ((honestSet A).card : ℝ) := by
    rw [hHcard_nat]
    norm_num [α, N]
  have hmed_est : ∀ r : Fin N → EuclideanSpace ℝ (Fin d), (∀ i ∈ honestSet A, ‖r i‖ ≤ 1) →
      ‖medianTrimmedEstimator r α - honestSampleMean r (honestSet A)‖ ≤ 4 := fun r hr ↦ by
    have h1 := prop1_median_error_bound_diam (α := α) (R := 1)
      (by norm_num [α]) zero_le_one hHcard_ge hr
    have hsqrt2 : Real.sqrt (d : ℝ) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      norm_num [d]
    have hcoef : 8 * α / (1 - α) = 2 := by norm_num [α]
    rw [hcoef] at h1
    linarith
  have hcov_est : ∀ r : Fin N → EuclideanSpace ℝ (Fin d), (∀ i ∈ honestSet A, ‖r i‖ ≤ 1) →
      ‖covTrimmedEstimator r α - honestSampleMean r (honestSet A)‖ ≤ 4 := fun r hr ↦ by
    have h1 := prop2_cov_error_bound_diam (α := α) (R := 1)
      (by norm_num [α]) (by norm_num [α]) zero_le_one hHcard_ge hr
    have hsqrtα : Real.sqrt α ≤ 1 / 2 := by
      rw [Real.sqrt_le_iff]
      norm_num [α]
    linarith
  have hmed_lim := closedLoop_median_limsup_bound A hU_cv hU_grad hgBar_cv hgBar_grad
    (fun i _ ↦ hC_diam i) zero_le_one le_rfl hB hL (by norm_num [α])
    (by rw [hAcard]; norm_num [α, N]) (by norm_num [υ]) (by norm_num) (by norm_num [γ])
    (by rw [hHcard_nat]; norm_num [γ, υ]) (by norm_num) hlip hzStar_mem hzStar_sp hz₀_mem b
    (hdual_of_est (fun r ↦ medianTrimmedEstimator r α) hmed_est)
  have hcov_lim := closedLoop_cov_limsup_bound A hU_cv hU_grad hgBar_cv hgBar_grad
    (fun i _ ↦ hC_diam i) zero_le_one le_rfl hB hL (by norm_num [α]) (by norm_num [α])
    (by rw [hAcard]; norm_num [α, N]) (by norm_num [υ]) (by norm_num) (by norm_num [γ])
    (by rw [hHcard_nat]; norm_num [γ, υ]) (by norm_num) hlip hzStar_mem hzStar_sp hz₀_mem b
    (hdual_of_est (fun r ↦ covTrimmedEstimator r α) hcov_est)
  refine ⟨hrob0, zStar, hzStar_mem, hzStar_sp, ?_⟩
  dsimp only at hmed_lim hcov_lim
  rw [hHcard_nat] at hmed_lim hcov_lim
  norm_num [υ, γ, α, d, T] at hmed_lim hcov_lim ⊢
  exact ⟨hmed_lim, hcov_lim⟩

end IntendedDomainWitness

end Papers.arxiv_1904_02638
