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

public import Papers.arxiv_1909_04351.MainInequality

/-!
# Asymptotic Consensus and Iterate Convergence for Subgradient Averaging

This module formalizes the asymptotic error-summability, consensus, and iterate-convergence
results for the distributed subgradient averaging algorithm under diminishing non-summable,
square-summable step sizes:

1. Square-summability of projection perturbation errors (`prop2_i`), asymptotic vanishing of
   projection perturbations (`prop2_ii`), asymptotic agent consensus (`prop2_iii`), and their
   conjunction (`prop2`).
2. Asymptotic iterate convergence of all local estimates `x k i` to a common global minimizer
   `xStar` of `totalObj f` over `feasibleSet X` (`theo1_convergence`), together with the
   specializations to infinitely-often strongly connected networks (`theo1_convergence_of_infOften`)
   and harmonic step sizes `k ↦ ηStep / (k + 1)` (`theo1_convergence_eta_div`).

## Main declarations

* `prop2_i`, `prop2_ii`, `prop2_iii`, `prop2`: summability and asymptotic consensus results.
* `theo1_convergence`, `theo1_convergence_of_infOften`, `theo1_convergence_eta_div`: asymptotic
  iterate convergence to a global minimizer.

## Source correspondence

Formalizes Proposition 2 in Appendix 7.4 and Theorem 1 in Section 3.2.1 and Appendix 7.5 of Romao,
Margellos, Notarstefano, and Papachristodoulou (`arXiv:1909.04351v2`).

## Formalization notes

In Appendix 7.5, the proof of Theorem 1 infers convergence of `\sum_i \|x_i(k) - x^\star\|_2` from
convergence of `\sum_i \|x_i(k) - x^\star\|_2^2` via finite-dimensional norm equivalence; however,
convergence of one norm to a nonzero limit does not imply convergence of an equivalent norm. The
proof in `theo1_convergence` bypasses this step by identifying the zero-convergent subsequence
directly on `∑ i, ‖x k i - xStar‖ ^ 2`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_1909_04351

/-! ### 1. Projection Error Summability and Asymptotic Consensus -/

section Prop2

private lemma sum_range_pow_le_inv_one_sub {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (M : ℕ) :
    ∑ t ∈ Finset.range M, q ^ t ≤ (1 - q)⁻¹ := by
  have hid : (1 - q) * ∑ t ∈ Finset.range M, q ^ t = 1 - q ^ M := by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring
  rw [inv_eq_one_div, le_div_iff₀ (sub_pos.mpr hq₁), mul_comm, hid]
  exact sub_le_self 1 (pow_nonneg hq₀ M)

private lemma discrete_conv_tendsto_zero {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    {E : ℕ → ℝ} (hE_nn : ∀ r, 0 ≤ E r)
    (hE_lim : Filter.Tendsto E Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ ∑ r ∈ Finset.range k, q ^ (k - r - 1) * E r)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hδ : 0 < ε * (1 - q) / 2 := by positivity
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hE_lim (ε * (1 - q) / 2) hδ
  set S₀ : ℝ := ∑ r ∈ Finset.range K₀, E r
  have hS₀_nn : 0 ≤ S₀ := Finset.sum_nonneg fun r _ ↦ hE_nn r
  have hpow_lim : Filter.Tendsto (fun t : ℕ ↦ q ^ t * S₀) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).mul_const S₀
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hpow_lim (ε / 2) (half_pos hε)
  refine ⟨K₀ + M, fun k hk ↦ ?_⟩
  have hK₀k : K₀ ≤ k := by omega
  have hsplit : ∑ r ∈ Finset.range k, q ^ (k - r - 1) * E r =
      (∑ r ∈ Finset.range K₀, q ^ (k - r - 1) * E r) +
        ∑ r ∈ Finset.Ico K₀ k, q ^ (k - r - 1) * E r := by
    rw [← Finset.sum_range_add_sum_Ico _ hK₀k]
  have hhead : ∑ r ∈ Finset.range K₀, q ^ (k - r - 1) * E r < ε / 2 := by
    have hle1 : ∑ r ∈ Finset.range K₀, q ^ (k - r - 1) * E r ≤
        ∑ r ∈ Finset.range K₀, q ^ (k - K₀) * E r := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hrK : r < K₀ := Finset.mem_range.mp hr
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hq₀ hq₁.le (by omega)) (hE_nn r)
    have hle2 : ∑ r ∈ Finset.range K₀, q ^ (k - K₀) * E r = q ^ (k - K₀) * S₀ :=
      (Finset.mul_sum _ _ _).symm
    have hlt3 : q ^ (k - K₀) * S₀ < ε / 2 := by
      have hm := hM (k - K₀) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hq₀ _) hS₀_nn)] at hm
      exact hm
    linarith
  have htail : ∑ r ∈ Finset.Ico K₀ k, q ^ (k - r - 1) * E r ≤ ε / 2 := by
    have hE_tail : ∀ r ∈ Finset.Ico K₀ k, E r ≤ ε * (1 - q) / 2 := fun r hr ↦ by
      have hr0 := hK₀ r (Finset.mem_Ico.mp hr).1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hE_nn r)] at hr0
      exact hr0.le
    have hpow_tail : ∑ r ∈ Finset.Ico K₀ k, q ^ (k - r - 1) =
        ∑ t ∈ Finset.range (k - K₀), q ^ t := by
      rw [Finset.sum_Ico_eq_sum_range]
      calc ∑ j ∈ Finset.range (k - K₀), q ^ (k - (K₀ + j) - 1)
          = ∑ j ∈ Finset.range (k - K₀), q ^ ((k - K₀) - 1 - j) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [show k - (K₀ + j) - 1 = k - K₀ - 1 - j by omega]
        _ = ∑ t ∈ Finset.range (k - K₀), q ^ t := by
            simpa only [Nat.sub_sub, add_comm 1] using
              Finset.sum_range_reflect (fun t ↦ q ^ t) (k - K₀)
    calc ∑ r ∈ Finset.Ico K₀ k, q ^ (k - r - 1) * E r
        ≤ ∑ r ∈ Finset.Ico K₀ k, q ^ (k - r - 1) * (ε * (1 - q) / 2) :=
          Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hE_tail r hr) (pow_nonneg hq₀ _)
      _ = (ε * (1 - q) / 2) * ∑ r ∈ Finset.Ico K₀ k, q ^ (k - r - 1) := by
          rw [← Finset.sum_mul, mul_comm]
      _ = (ε * (1 - q) / 2) * ∑ t ∈ Finset.range (k - K₀), q ^ t := by rw [hpow_tail]
      _ ≤ (ε * (1 - q) / 2) * (1 - q)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub hq₀ hq₁ _) hδ.le
      _ = ε / 2 := by field_simp [h1q.ne']
  have hsum_nn : 0 ≤ ∑ r ∈ Finset.range k, q ^ (k - r - 1) * E r :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (pow_nonneg hq₀ _) (hE_nn r)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn]
  linarith

private lemma tendsto_norm_zero_of_tendsto_sum_sq_zero {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] {u : ℕ → Fin m → E}
    (hsum : Filter.Tendsto (fun k ↦ ∑ i, ‖u k i‖ ^ 2) Filter.atTop (nhds 0)) (i : Fin m) :
    Filter.Tendsto (fun k ↦ ‖u k i‖) Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun k ↦ ‖u k i‖ ^ 2) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ sq_nonneg _)
      (fun k ↦ Finset.single_le_sum (f := fun j ↦ ‖u k j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- Under convex compact feasibility, periodic strong connectivity, and a diminishing
square-summable step size, the squared projection perturbation errors are summable across time. -/
theorem prop2_i {m n T : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hprob : ConvexCompactProblem f X) (hA : NetworkWeightAssump A T η)
    (hc : IsIterateStepSize c) (htraj : IsAlg1Trajectory f X A c x z g d) :
    Summable (fun k ↦ ∑ i, ‖alg1Error x z k i‖ ^ 2) := by
  obtain ⟨xbar, ρ, hρ, hball⟩ := exists_closedBall_subset_feasibleSet hprob
  obtain ⟨xStar, hxStar⟩ := exists_minimizer_of_convexCompactProblem hprob
  obtain ⟨L_ind, hL0, β₂, hβ₂, β₃, hβ₃, hineq⟩ := alg1_sum_ineq_auto hprob hA htraj
    hc.nonneg hc.antitone hxStar.mem hρ hball (by norm_num : (0 : ℝ) < 1 / 2)
  let C : ℝ := (m : ℝ) * L_ind ^ 2 * 16 + β₂
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have htsum_sq_nn : 0 ≤ ∑' k, c k ^ 2 := tsum_nonneg fun k ↦ sq_nonneg (c k)
  let B : ℝ := 4 * (∑ i, ‖x 0 i - xStar‖ ^ 2 + C * (∑' k, c k ^ 2) + β₃)
  have hB_nn : 0 ≤ B := by
    have h0 : 0 ≤ ∑ i, ‖x 0 i - xStar‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp only [B]; positivity
  have hbound : ∀ N : ℕ, ∑ k ∈ Finset.range N, ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 ≤ B := by
    intro N
    cases N with
    | zero => simpa using hB_nn
    | succ M =>
      have hM := hineq (fun _ ↦ 1 / 8) (fun _ ↦ 1 / 8)
        (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) M
      have hobj_nn : 0 ≤ 2 * ∑ k ∈ Finset.range (M + 1),
          c k * ∑ i, (f i (feasibleAvg X xbar ρ x (k + 1)) - f i xStar) := by
        refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ ?_)
        have hv_mem := feasibleAvg_mem_feasibleSet
          (fun i ↦ ⟨hprob.isClosed i, hprob.convex i⟩) hρ hball x (k + 1)
        have hgap : 0 ≤ ∑ i, (f i (feasibleAvg X xbar ρ x (k + 1)) - f i xStar) := by
          rw [Finset.sum_sub_distrib, ← totalObj_apply, ← totalObj_apply]
          exact sub_nonneg.mpr (hxStar.le hv_mem)
        exact mul_nonneg (hc.nonneg k) hgap
      have htel :
          (∑ k ∈ Finset.range (M + 1), ∑ i, ‖x (k + 1) i - xStar‖ ^ 2) -
            ∑ k ∈ Finset.range (M + 1), ∑ i, ‖x k i - xStar‖ ^ 2 =
          (∑ i, ‖x (M + 1) i - xStar‖ ^ 2) - ∑ i, ‖x 0 i - xStar‖ ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_range_sub (fun k ↦ ∑ i, ‖x k i - xStar‖ ^ 2) (M + 1)
      have hxM_nn : 0 ≤ ∑ i, ‖x (M + 1) i - xStar‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsum_c_le : ∑ k ∈ Finset.range (M + 1), c k ^ 2 ≤ ∑' k, c k ^ 2 :=
        hc.summable_sq.sum_le_tsum (Finset.range (M + 1)) fun k _ ↦ sq_nonneg (c k)
      have hcoeff_c :
          ∑ k ∈ Finset.range (M + 1),
              ((m : ℝ) * L_ind ^ 2 * ((1 / 8 + 1 / 8) / (1 / 8 * (1 / 8))) + β₂) * c k ^ 2 =
            C * ∑ k ∈ Finset.range (M + 1), c k ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [C]; ring
      have herr_eq :
          ∑ k ∈ Finset.range (M + 1),
              (1 - (1 / 8 : ℝ) - 1 / 8 - 1 / 2) * ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 =
            (1 / 4 : ℝ) * ∑ k ∈ Finset.range (M + 1), ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hcoeff_c, herr_eq] at hM
      have hC_mul : C * ∑ k ∈ Finset.range (M + 1), c k ^ 2 ≤ C * ∑' k, c k ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_c_le hC_nn
      dsimp only [B]
      linarith
  have hsum_succ : Summable (fun k ↦ ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hbound
  exact (summable_nat_add_iff (f := fun k ↦ ∑ i, ‖alg1Error x z k i‖ ^ 2) 1).mp hsum_succ

/-- Each agent's projection perturbation norm `‖alg1Error x z k i‖` converges to `0`. -/
theorem prop2_ii {m n T : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hprob : ConvexCompactProblem f X) (hA : NetworkWeightAssump A T η)
    (hc : IsIterateStepSize c) (htraj : IsAlg1Trajectory f X A c x z g d) :
    ∀ i : Fin m, Filter.Tendsto (fun k ↦ ‖alg1Error x z k i‖) Filter.atTop (nhds 0) :=
  tendsto_norm_zero_of_tendsto_sum_sq_zero (prop2_i hprob hA hc htraj).tendsto_atTop_zero

/-- All agents achieve asymptotic consensus: `‖x k i - consensusAvg x k‖ → 0` for each `i`. -/
theorem prop2_iii {m n T : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hprob : ConvexCompactProblem f X) (hA : NetworkWeightAssump A T η)
    (hc : IsIterateStepSize c) (htraj : IsAlg1Trajectory f X A c x z g d) :
    ∀ i : Fin m, Filter.Tendsto (fun k ↦ ‖x k i - consensusAvg x k‖) Filter.atTop (nhds 0) := by
  intro i
  by_cases hm : 2 ≤ m
  · have hii := prop2_ii hprob hA hc htraj
    have hT : 1 ≤ T := hA.periodic.one_le
    set lam : ℝ := lemma3Lambda m T η
    set q : ℝ := lemma3Q m T η
    have hq_pos : 0 < q := lemma3Q_pos hm hT hA.eta_pos hA.eta_lt_one
    have hq_lt : q < 1 := lemma3Q_lt_one hm hT hA.eta_pos hA.eta_lt_one
    let E : ℕ → ℝ := fun r ↦ ∑ j, ‖alg1Error x z (r + 1) j‖
    have hE_lim : Filter.Tendsto E Filter.atTop (nhds 0) := by
      have hsum : Filter.Tendsto (fun r ↦ ∑ j : Fin m, ‖alg1Error x z (r + 1) j‖)
          Filter.atTop (nhds (∑ _j : Fin m, (0 : ℝ))) :=
        tendsto_finsetSum Finset.univ fun j _ ↦ (Filter.tendsto_add_atTop_iff_nat 1).mpr (hii j)
      simpa only [Finset.sum_const_zero] using hsum
    have hterm1 : Filter.Tendsto (fun k ↦ lam * q ^ k * ∑ j, ‖x 0 j‖)
        Filter.atTop (nhds 0) := by
      have hq := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt).const_mul lam).mul_const
        (∑ j, ‖x 0 j‖)
      simpa only [mul_zero, zero_mul] using hq
    have hterm2 : Filter.Tendsto (fun k ↦ ‖alg1Error x z (k + 1) i‖) Filter.atTop (nhds 0) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr (hii i)
    have hterm3 : Filter.Tendsto
        (fun k ↦ ∑ r ∈ Finset.range k, lam * q ^ (k - r - 1) * E r) Filter.atTop (nhds 0) := by
      have hconv := discrete_conv_tendsto_zero hq_pos.le hq_lt
        (fun r ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hE_lim
      have hmul := hconv.const_mul lam
      rw [mul_zero] at hmul
      refine hmul.congr fun k ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hterm4 : Filter.Tendsto (fun k ↦ (m : ℝ)⁻¹ * E k) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using hE_lim.const_mul (m : ℝ)⁻¹
    have hrhs : Filter.Tendsto
        (fun k ↦ lam * q ^ k * ∑ j, ‖x 0 j‖ + ‖alg1Error x z (k + 1) i‖ +
          (∑ r ∈ Finset.range k, lam * q ^ (k - r - 1) * E r) + (m : ℝ)⁻¹ * E k)
        Filter.atTop (nhds 0) := by
      simpa only [add_zero] using ((hterm1.add hterm2).add hterm3).add hterm4
    have hsucc : Filter.Tendsto (fun k ↦ ‖x (k + 1) i - consensusAvg x (k + 1)‖)
        Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
        (fun _ ↦ norm_nonneg _)
        (fun k ↦ norm_sub_consensusAvg_le_geom hm hA htraj.z_eq i k)
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp hsucc
  · have hm1 : m = 1 := by have := NeZero.ne m; omega
    have hsub : Subsingleton (Fin m) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    have huniv : (Finset.univ : Finset (Fin m)) = {i} := by
      ext a; simp [Subsingleton.elim a i]
    have hzero : ∀ k, ‖x k i - consensusAvg x k‖ = 0 := fun k ↦ by
      have hm1_r : (m : ℝ) = 1 := by exact_mod_cast hm1
      rw [consensusAvg_apply, huniv, Finset.sum_singleton, hm1_r, inv_one, one_smul, sub_self,
        norm_zero]
    simp only [hzero]
    exact tendsto_const_nhds

/-- Combined projection-error summability and asymptotic consensus theorem. -/
theorem prop2 {m n T : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hprob : ConvexCompactProblem f X) (hA : NetworkWeightAssump A T η)
    (hc : IsIterateStepSize c) (htraj : IsAlg1Trajectory f X A c x z g d) :
    Summable (fun k ↦ ∑ i, ‖alg1Error x z k i‖ ^ 2) ∧
      (∀ i : Fin m, Filter.Tendsto (fun k ↦ ‖alg1Error x z k i‖) Filter.atTop (nhds 0)) ∧
      (∀ i : Fin m, Filter.Tendsto (fun k ↦ ‖x k i - consensusAvg x k‖) Filter.atTop (nhds 0)) :=
  ⟨prop2_i hprob hA hc htraj, prop2_ii hprob hA hc htraj, prop2_iii hprob hA hc htraj⟩

end Prop2

/-! ### 2. Asymptotic Iterate Convergence to a Global Minimizer -/

section Theorem1

private lemma summable_zeta_step {m n T : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    {xbar : EuclideanSpace ℝ (Fin n)} {ρ L_ind : ℝ}
    (hprob : ConvexCompactProblem f X) (hA : NetworkWeightAssump A T η)
    (hc : IsIterateStepSize c) (htraj : IsAlg1Trajectory f X A c x z g d)
    (hρ : 0 < ρ) (hball : Metric.closedBall xbar ρ ⊆ feasibleSet X) (hL0 : 0 ≤ L_ind) :
    Summable (fun k ↦ 8 * (m : ℝ) * L_ind ^ 2 * c k ^ 2 +
      6 * c k * L_ind * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖) := by
  have hsum1 : Summable (fun k ↦ 8 * (m : ℝ) * L_ind ^ 2 * c k ^ 2) :=
    hc.summable_sq.mul_left (8 * (m : ℝ) * L_ind ^ 2)
  obtain ⟨D, -, hD⟩ := exists_union_diam_bound hprob.isCompact
  have hX' : ∀ i, (X i).Nonempty ∧ IsClosed (X i) ∧ Convex ℝ (X i) :=
    fun i ↦ ⟨hprob.nonempty_set i, hprob.isClosed i, hprob.convex i⟩
  set Lbar : ℝ := 3 * max L_ind 1
  have hLbar : 0 < Lbar := by positivity
  obtain ⟨β₂, hβ₂, β₃, hβ₃, hweighted⟩ := weighted_sum_norm_sub_feasibleAvg_lt hρ hball hD hA
    (fun k i ↦ htraj.mem hX' k i) htraj.z_eq hc.nonneg hc.antitone hLbar zero_lt_one
  have herr_sum : Summable (fun k ↦ ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2) :=
    (summable_nat_add_iff (f := fun k ↦ ∑ i, ‖alg1Error x z k i‖ ^ 2) 1).mpr
      (prop2_i hprob hA hc htraj)
  set S₁ : ℝ := ∑' k, ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2
  set S₂ : ℝ := ∑' k, c k ^ 2
  have hS₁_nn : 0 ≤ S₁ := tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun k ↦ sq_nonneg (c k)
  set B : ℝ := S₁ + β₂ * S₂ + β₃
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hterm_nn : ∀ k,
      0 ≤ 6 * c k * L_ind * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖ := fun k ↦
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hc.nonneg k)) hL0)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hbound : ∀ N : ℕ, ∑ k ∈ Finset.range N,
      6 * c k * L_ind * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖ ≤ B := by
    intro N
    cases N with
    | zero => simpa using hB_nn
    | succ M =>
      have h6L : 6 * L_ind ≤ 2 * Lbar := by dsimp only [Lbar]; linarith [le_max_left L_ind 1]
      have hle1 :
          ∑ k ∈ Finset.range (M + 1),
              6 * c k * L_ind * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖ ≤
            2 * Lbar * ∑ k ∈ Finset.range (M + 1),
              c k * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hprod_nn : 0 ≤ c k * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖ :=
          mul_nonneg (hc.nonneg k) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        calc 6 * c k * L_ind * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖
            = (6 * L_ind) * (c k * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖) := by
              ring
          _ ≤ (2 * Lbar) * (c k * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖) :=
              mul_le_mul_of_nonneg_right h6L hprod_nn
          _ = 2 * Lbar * (c k * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖) := by
              ring
      have hwt := (hweighted M).le
      have hS₁ : ∑ k ∈ Finset.range (M + 1), ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 ≤ S₁ :=
        herr_sum.sum_le_tsum (Finset.range (M + 1)) fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hS₂ : ∑ k ∈ Finset.range (M + 1), c k ^ 2 ≤ S₂ :=
        hc.summable_sq.sum_le_tsum (Finset.range (M + 1)) fun k _ ↦ sq_nonneg (c k)
      have hS₂_mul : β₂ * ∑ k ∈ Finset.range (M + 1), c k ^ 2 ≤ β₂ * S₂ :=
        mul_le_mul_of_nonneg_left hS₂ hβ₂.le
      dsimp only [B]
      linarith
  exact hsum1.add (summable_of_sum_range_le hterm_nn hbound)

private lemma supermartingale_at_minimizer {m n T : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    {xbar xStar : EuclideanSpace ℝ (Fin n)} {ρ L_ind : ℝ}
    (hprob : ConvexCompactProblem f X) (hA : NetworkWeightAssump A T η)
    (hc : IsIterateStepSize c) (htraj : IsAlg1Trajectory f X A c x z g d)
    (hρ : 0 < ρ) (hball : Metric.closedBall xbar ρ ⊆ feasibleSet X)
    (hLind : ∀ i, SubgradBoundOn (f i) (convexHull ℝ (⋃ j, X j)) L_ind)
    (hzeta_sum : Summable (fun k ↦ 8 * (m : ℝ) * L_ind ^ 2 * c k ^ 2 +
      6 * c k * L_ind * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖))
    (hxStar : IsMinimizer f X xStar) :
    Summable (fun k ↦ 2 * c k * (totalObj f (feasibleAvg X xbar ρ x (k + 1)) - totalObj f xStar)) ∧
      ∃ l ≥ 0, Filter.Tendsto (fun k ↦ ∑ i, ‖x k i - xStar‖ ^ 2) Filter.atTop (nhds l) := by
  let lseq : ℕ → ℝ := fun k ↦ ∑ i, ‖x k i - xStar‖ ^ 2
  let useq : ℕ → ℝ :=
    fun k ↦ 2 * c k * (totalObj f (feasibleAvg X xbar ρ x (k + 1)) - totalObj f xStar)
  let zseq : ℕ → ℝ := fun k ↦ 8 * (m : ℝ) * L_ind ^ 2 * c k ^ 2 +
    6 * c k * L_ind * ∑ i, ‖x (k + 1) i - feasibleAvg X xbar ρ x (k + 1)‖
  have hl_nn : ∀ k, 0 ≤ lseq k := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hu_nn : ∀ k, 0 ≤ useq k := fun k ↦ by
    have hv_mem := feasibleAvg_mem_feasibleSet
      (fun i ↦ ⟨hprob.isClosed i, hprob.convex i⟩) hρ hball x (k + 1)
    exact mul_nonneg (mul_nonneg (by norm_num) (hc.nonneg k)) (sub_nonneg.mpr (hxStar.le hv_mem))
  have hz_nn : ∀ k, 0 ≤ zseq k := fun k ↦ by
    have hL0 := (hLind 0).nonneg
    have hc0 := hc.nonneg k
    have hs := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      norm_nonneg (x (k + 1) i - feasibleAvg X xbar ρ x (k + 1))
    dsimp only [zseq]
    positivity
  have hrec : ∀ k, lseq (k + 1) ≤ lseq k - useq k + zseq k := fun k ↦ by
    have hineq := alg1_step_ineq_individual hprob.convexOn
      (fun i ↦ ⟨hprob.isClosed i, hprob.convex i⟩) hA.mem_doublyStochastic htraj hxStar.mem
      hρ hball hLind (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 4)
      k (hc.nonneg k)
    have herr_nn : 0 ≤ (1 - (1 / 4 : ℝ) - 1 / 4) * ∑ i, ‖alg1Error x z (k + 1) i‖ ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hgap_eq : ∑ i, (f i (feasibleAvg X xbar ρ x (k + 1)) - f i xStar) =
        totalObj f (feasibleAvg X xbar ρ x (k + 1)) - totalObj f xStar := by
      rw [Finset.sum_sub_distrib, ← totalObj_apply, ← totalObj_apply]
    have hcoef_eq : (m : ℝ) * L_ind ^ 2 * ((1 / 4 + 1 / 4) / (1 / 4 * (1 / 4))) * c k ^ 2 =
        8 * (m : ℝ) * L_ind ^ 2 * c k ^ 2 := by ring
    dsimp only [lseq, useq, zseq]
    rw [hgap_eq, hcoef_eq] at hineq
    linarith
  obtain ⟨hsum_u, _, a, ha0, ha_lim⟩ :=
    supermartingale_convergence hl_nn hu_nn hz_nn hrec hzeta_sum
  exact ⟨hsum_u, a, ha0, ha_lim⟩

/-- Under convex compact feasibility, periodic strong connectivity, and a diminishing
square-summable step size, all agent iterates converge to a common global minimizer `xStar`. -/
theorem theo1_convergence {m n T : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hprob : ConvexCompactProblem f X) (hA : NetworkWeightAssump A T η)
    (hc : IsIterateStepSize c) (htraj : IsAlg1Trajectory f X A c x z g d) :
    ∃ xStar, IsMinimizer f X xStar ∧
      ∀ i : Fin m, Filter.Tendsto (fun k ↦ ‖x k i - xStar‖) Filter.atTop (nhds 0) := by
  obtain ⟨xbar, ρ, hρ, hball⟩ := exists_closedBall_subset_feasibleSet hprob
  obtain ⟨L_ind, hL0, hLind⟩ := exists_individual_subgradBoundOn_convexHull hprob
  have hzeta_sum := summable_zeta_step hprob hA hc htraj hρ hball hL0
  obtain ⟨x0Star, hx0Star⟩ := exists_minimizer_of_convexCompactProblem hprob
  obtain ⟨hsum_u, -⟩ :=
    supermartingale_at_minimizer hprob hA hc htraj hρ hball hLind hzeta_sum hx0Star
  let gap : ℕ → ℝ := fun k ↦ totalObj f (feasibleAvg X xbar ρ x (k + 1)) - totalObj f x0Star
  have hgap_nn : ∀ k, 0 ≤ gap k := fun k ↦ sub_nonneg.mpr (hx0Star.le
    (feasibleAvg_mem_feasibleSet (fun i ↦ ⟨hprob.isClosed i, hprob.convex i⟩) hρ hball x (k + 1)))
  have hgap_inf : ∀ ε > 0, ∀ K : ℕ, ∃ k ≥ K, gap k < ε := by
    intro ε hε K
    by_contra hno
    push Not at hno
    have hshift : Summable (fun t ↦ 2 * c (t + K) * gap (t + K)) :=
      (summable_nat_add_iff (f := fun k ↦ 2 * c k * gap k) K).mpr hsum_u
    have hcomp : Summable (fun t ↦ (2 * ε) * c (t + K)) := by
      refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (by positivity) (hc.nonneg (t + K)))
        (fun t ↦ ?_) hshift
      have hge := hno (t + K) (Nat.le_add_left K t)
      calc (2 * ε) * c (t + K) = 2 * c (t + K) * ε := by ring
        _ ≤ 2 * c (t + K) * gap (t + K) :=
            mul_le_mul_of_nonneg_left hge (mul_nonneg (by norm_num) (hc.nonneg (t + K)))
    have hsum_cK : Summable (fun t ↦ c (t + K)) := by
      have hmul := hcomp.mul_left (2 * ε)⁻¹
      refine hmul.congr fun t ↦ ?_
      field_simp [hε.ne']
    exact hc.not_summable ((summable_nat_add_iff K).mp hsum_cK)
  let φ : ℕ → ℕ := Nat.rec
    (Classical.choose (hgap_inf 1 zero_lt_one 0))
    (fun t prev ↦ Classical.choose (hgap_inf (1 / ((t : ℝ) + 2)) (by positivity) (prev + 1)))
  have hφ_succ : ∀ t, φ t < φ (t + 1) := fun t ↦
    (Classical.choose_spec (hgap_inf (1 / ((t : ℝ) + 2)) (by positivity) (φ t + 1))).1
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_succ
  have hφ_gap : ∀ t, gap (φ t) < 1 / ((t : ℝ) + 1) := fun t ↦ by
    cases t with
    | zero =>
      simpa [φ] using (Classical.choose_spec (hgap_inf 1 zero_lt_one 0)).2
    | succ s =>
      have hs :=
        (Classical.choose_spec (hgap_inf (1 / ((s : ℝ) + 2)) (by positivity) (φ s + 1))).2
      simpa only [φ, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hs
  have hgap_lim : Filter.Tendsto (fun t ↦ gap (φ t)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun t ↦ hgap_nn (φ t)) (fun t ↦ (hφ_gap t).le)
  have hobj_lim : Filter.Tendsto
      (fun t ↦ totalObj f (feasibleAvg X xbar ρ x (φ t + 1)))
      Filter.atTop (nhds (totalObj f x0Star)) := by
    have h := hgap_lim.add_const (totalObj f x0Star)
    simpa only [zero_add, gap, sub_add_cancel] using h
  obtain ⟨xStar, hxStar_mem, ψ, hψ_mono, hψ_lim⟩ := hprob.isCompact_feasibleSet.tendsto_subseq
    (x := fun t ↦ feasibleAvg X xbar ρ x (φ t + 1))
    (fun t ↦ feasibleAvg_mem_feasibleSet
      (fun i ↦ ⟨hprob.isClosed i, hprob.convex i⟩) hρ hball x (φ t + 1))
  have hobj_lim1 : Filter.Tendsto
      (fun t ↦ totalObj f (feasibleAvg X xbar ρ x (φ (ψ t) + 1)))
      Filter.atTop (nhds (totalObj f xStar)) :=
    (hprob.continuous_totalObj.tendsto xStar).comp hψ_lim
  have hobj_lim2 : Filter.Tendsto
      (fun t ↦ totalObj f (feasibleAvg X xbar ρ x (φ (ψ t) + 1)))
      Filter.atTop (nhds (totalObj f x0Star)) :=
    hobj_lim.comp hψ_mono.tendsto_atTop
  have hobj_eq : totalObj f xStar = totalObj f x0Star := tendsto_nhds_unique hobj_lim1 hobj_lim2
  have hxStar : IsMinimizer f X xStar :=
    ⟨hxStar_mem, fun y hy ↦ hobj_eq.symm ▸ hx0Star.le hy⟩
  obtain ⟨-, l, -, hl_lim⟩ :=
    supermartingale_at_minimizer hprob hA hc htraj hρ hball hLind hzeta_sum hxStar
  let r : ℕ → ℕ := fun t ↦ φ (ψ t) + 1
  have hr_mono : StrictMono r := fun _ _ hab ↦ Nat.add_lt_add_right (hφ_mono (hψ_mono hab)) 1
  obtain ⟨D, -, hD⟩ := exists_union_diam_bound hprob.isCompact
  have hX' : ∀ i, (X i).Nonempty ∧ IsClosed (X i) ∧ Convex ℝ (X i) :=
    fun i ↦ ⟨hprob.nonempty_set i, hprob.isClosed i, hprob.convex i⟩
  have hcons_sum_lim : Filter.Tendsto (fun k ↦ ∑ i, ‖x k i - consensusAvg x k‖)
      Filter.atTop (nhds 0) := by
    have hsum := tendsto_finsetSum Finset.univ
      fun i (_ : i ∈ Finset.univ) ↦ prop2_iii hprob hA hc htraj i
    simpa only [Finset.sum_const_zero] using hsum
  have hfeas_sum_lim : Filter.Tendsto
      (fun k ↦ ∑ i, ‖x k i - feasibleAvg X xbar ρ x k‖) Filter.atTop (nhds 0) := by
    have hmul := hcons_sum_lim.const_mul ((2 / ρ) * (m : ℝ) * D + 1)
    rw [mul_zero] at hmul
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (fun k ↦ sum_norm_sub_feasibleAvg_le hρ hball (fun i ↦ htraj.mem hX' k i) hD)
  have hfeas_pt_lim : ∀ i : Fin m, Filter.Tendsto
      (fun k ↦ ‖x k i - feasibleAvg X xbar ρ x k‖) Filter.atTop (nhds 0) := fun i ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfeas_sum_lim
      (fun _ ↦ norm_nonneg _)
      (fun k ↦ Finset.single_le_sum (f := fun j ↦ ‖x k j - feasibleAvg X xbar ρ x k‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
  have hv_norm_lim : Filter.Tendsto
      (fun t ↦ ‖feasibleAvg X xbar ρ x (r t) - xStar‖) Filter.atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hψ_lim
  have hx_sub_lim : ∀ i : Fin m, Filter.Tendsto (fun t ↦ ‖x (r t) i - xStar‖)
      Filter.atTop (nhds 0) := fun i ↦ by
    have h1 := (hfeas_pt_lim i).comp hr_mono.tendsto_atTop
    have hsum_lim : Filter.Tendsto
        (fun t ↦ ‖x (r t) i - feasibleAvg X xbar ρ x (r t)‖ +
          ‖feasibleAvg X xbar ρ x (r t) - xStar‖)
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, add_zero] using h1.add hv_norm_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun _ ↦ norm_nonneg _)
      (fun t ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _)
  have hsq_sub_lim : Filter.Tendsto (fun t ↦ ∑ i, ‖x (r t) i - xStar‖ ^ 2)
      Filter.atTop (nhds 0) := by
    have hsum := tendsto_finsetSum Finset.univ
      fun i (_ : i ∈ Finset.univ) ↦ by
        simpa only [zero_pow (by decide : 2 ≠ 0)] using (hx_sub_lim i).pow 2
    simpa only [Finset.sum_const_zero] using hsum
  have hl_zero : l = 0 :=
    tendsto_nhds_unique (hl_lim.comp hr_mono.tendsto_atTop) hsq_sub_lim
  rw [hl_zero] at hl_lim
  exact ⟨xStar, hxStar, tendsto_norm_zero_of_tendsto_sum_sq_zero hl_lim⟩

/-- Specialization of `theo1_convergence` replacing periodic strong connectivity with
infinitely-often strong connectivity with uniform inter-communication bound `T`. -/
theorem theo1_convergence_of_infOften {m n T : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η : ℝ}
    {c : ℕ → ℝ} {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hprob : ConvexCompactProblem f X)
    (hη₀ : 0 < η) (hη₁ : η < 1) (hds : ∀ k, A k ∈ doublyStochastic ℝ (Fin m))
    (hdiag : ∀ k i, η ≤ A k i i) (hpos : ∀ k i j, 0 < A k i j → η ≤ A k i j)
    (hinf : InfOftenStronglyConnected A T)
    (hc : IsIterateStepSize c) (htraj : IsAlg1Trajectory f X A c x z g d) :
    ∃ xStar, IsMinimizer f X xStar ∧
      ∀ i : Fin m, Filter.Tendsto (fun k ↦ ‖x k i - xStar‖) Filter.atTop (nhds 0) :=
  theo1_convergence hprob (NetworkWeightAssump.of_infOften hη₀ hη₁ hds hdiag hpos hinf) hc htraj

/-- Specialization of `theo1_convergence` to the harmonic step size `k ↦ ηStep / (k + 1)` for
`ηStep > 0`. -/
theorem theo1_convergence_eta_div {m n T : ℕ} [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {A : ℕ → Matrix (Fin m) (Fin m) ℝ} {η ηStep : ℝ}
    {x z g d : ℕ → Fin m → EuclideanSpace ℝ (Fin n)}
    (hprob : ConvexCompactProblem f X) (hA : NetworkWeightAssump A T η)
    (hηStep : 0 < ηStep)
    (htraj : IsAlg1Trajectory f X A (fun k ↦ ηStep / ((k : ℝ) + 1)) x z g d) :
    ∃ xStar, IsMinimizer f X xStar ∧
      ∀ i : Fin m, Filter.Tendsto (fun k ↦ ‖x k i - xStar‖) Filter.atTop (nhds 0) :=
  theo1_convergence hprob hA (isIterateStepSize_eta_div hηStep) htraj

end Theorem1

end Papers.arxiv_1909_04351
