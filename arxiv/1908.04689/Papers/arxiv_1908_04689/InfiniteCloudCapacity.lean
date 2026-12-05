module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Cunhua Pan, Jiancao Hou,
   Mohammad Shikh-Bahaei, "Efficient Resource Allocation for Mobile-Edge Computing Networks with
   NOMA: Completion Time and Energy Minimization", arXiv:1908.04689 (v1),
   https://arxiv.org/abs/1908.04689. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_04689.EquivalenceAndConvexity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Infinite Edge Cloud Capacity Convex Reformulation and Maximal Transmission Time

This module formalizes the resource allocation problem with infinite edge cloud capacity from
`arXiv:1908.04689v1` under standard Lean axioms, establishing problem equivalence under the energy
substitution `q_{ij} = τ_i p_{ij}`, joint perspective concavity of `perspectiveThroughput`,
convexity of the reformulated problem, maximal-time transmission at optimality, counterexamples when
implicit hypotheses are dropped, and a multi-group multi-user joint non-vacuity benchmark.

## Main declarations

- `Papers.arxiv_1908_04689.infiniteCloudFeasibleSet`,
  `Papers.arxiv_1908_04689.isInfiniteCloudTransformedFeasible_of_transformedFeasible`,
  `Papers.arxiv_1908_04689.exists_transformedFeasible_of_large_cloudCap`,
  `Papers.arxiv_1908_04689.toInfiniteCloudPoint`,
  `Papers.arxiv_1908_04689.recoverInfiniteCloudX`,
  `Papers.arxiv_1908_04689.recoverInfiniteCloudP`,
  `Papers.arxiv_1908_04689.theorem2_infiniteCloud_optimal_equivalence`: finite-to-infinite cloud
  capacity bridge and equivalence under `q_{ij} = τ_i p_{ij}`.
- `Papers.arxiv_1908_04689.concaveOn_perspectiveThroughput`,
  `Papers.arxiv_1908_04689.infiniteCloudTupleSet`,
  `Papers.arxiv_1908_04689.theorem2_convex_infiniteCloudFeasibleSet`,
  `Papers.arxiv_1908_04689.theorem2_convexOn_infiniteCloudObjective`: joint perspective concavity of
  throughput and joint convexity of the infinite-cloud formulation.
- `Papers.arxiv_1908_04689.auxRateFun`, `Papers.arxiv_1908_04689.auxRateDeriv`,
  `Papers.arxiv_1908_04689.strictMonoOn_auxRateFun`,
  `Papers.arxiv_1908_04689.strictMonoOn_perspectiveThroughput_tau`,
  `Papers.arxiv_1908_04689.lemma7_exists_optimal_sum_tau_eq_T`,
  `Papers.arxiv_1908_04689.lemma7_sum_tau_eq_T_at_optimum`: derivative calculus of
  `x ↦ x * ln(1 + 1 / x)` and maximal-time optimality `∑_i τ_i^* = T^*`.
- `Papers.arxiv_1908_04689.lemma7_counterexample_zero_offload`,
  `Papers.arxiv_1908_04689.lemma7_counterexample_omega_eq_one`: genuine multi-group multi-user
  counterexamples when positive offloaded data or `ω < 1` is omitted.
- `Papers.arxiv_1908_04689.intendedBenchmarkNet`,
  `Papers.arxiv_1908_04689.intendedBenchmarkNet_joint_satisfiability`: two-group four-user
  partial-offloading witness jointly satisfying all standing and theorem-level hypotheses.

## Source correspondence

- `NOMA_MEC_long_arxiv.tex` (`arXiv:1908.04689v1`), Section III-C (Theorem 2, Problem (25),
  Lemma 7), Appendix G (Eq. (G.1)), and Appendix H (Eqs. (H.1)–(H.2)).
- See `README.md` (`## Formalization Notes`) for the clarified Lemma 7 hypotheses and sharpness
  counterexamples.
-/

public section

namespace Papers.arxiv_1908_04689

open Finset

variable {N : ℕ} {M : Fin N → ℕ}

/-! ### Feasible Set API and Equivalence under Infinite Cloud Capacity -/

/-- Feasible set of the infinite edge cloud capacity convex formulation. -/
def infiniteCloudFeasibleSet (net : MECNetwork N M) : Set (InfiniteCloudPoint N M) :=
  {pt | IsInfiniteCloudFeasible net pt}

theorem infiniteCloudFeasibleSet_def (net : MECNetwork N M) :
    infiniteCloudFeasibleSet net = {pt | IsInfiniteCloudFeasible net pt} := by rfl

@[simp, grind =]
theorem mem_infiniteCloudFeasibleSet_iff (net : MECNetwork N M) (pt : InfiniteCloudPoint N M) :
    pt ∈ infiniteCloudFeasibleSet net ↔ IsInfiniteCloudFeasible net pt := by rfl

private lemma minOffloadData_le_iff {net : MECNetwork N M} (hv : net.IsValid)
    {d : ∀ i, Fin (M i) → ℝ} {T : ℝ} {i : Fin N} {j : Fin (M i)} :
    minOffloadData net T i j ≤ d i j ↔ localTime net d i j ≤ T ∧ 0 ≤ d i j := by
  rw [minOffloadData_apply, localTime_apply, max_le_iff]
  have hC := hv.cyclesPerBit_pos i j
  have hF := hv.localCap_pos i j
  rw [div_le_iff₀ hC, div_le_iff₀ hF]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩

/-- Neglecting the nonnegative edge computation term `C_{ij} d_{ij} / f_{ij}` maps any feasible
point of the finite-cloud transformed problem to `IsInfiniteCloudTransformedFeasible` whenever
every group is nonempty (`0 < M i`). -/
theorem isInfiniteCloudTransformedFeasible_of_transformedFeasible {net : MECNetwork N M}
    (hv : net.IsValid) (hM : ∀ i, 0 < M i) {pt : TransformedPoint N M}
    (hf : IsTransformedFeasible net pt) :
    IsInfiniteCloudTransformedFeasible net pt.d pt.x pt.tau pt.p pt.T := by
  refine ⟨hf.local_latency, fun i ↦ ?_, hf.tail_rate_ge, hf.sum_x, hf.p_nonneg, hf.p_le_max,
    hf.d_nonneg, hf.d_le_input, hf.x_nonneg, hf.tau_nonneg⟩
  let j₀ : Fin (M i) := ⟨0, hM i⟩
  rcases eq_or_lt_of_le (hf.x_nonneg i) with hx0 | hx_pos
  · rw [← hx0, hf.time_zero_guard i hx0.symm, mul_zero]
  · have hoff := hf.offload_latency i j₀
    have hcomp_nn : 0 ≤ net.cyclesPerBit i j₀ * pt.d i j₀ / pt.f i j₀ :=
      div_nonneg (mul_nonneg (hv.cyclesPerBit_pos i j₀).le (hf.d_nonneg i j₀)) (hf.f_nonneg i j₀)
    have hdiv : pt.tau i / pt.x i ≤ pt.T := by linarith
    have := (div_le_iff₀ hx_pos).mp hdiv
    linarith

/-- Conversely, any infinite-cloud transformed point with strict transmission slack `τ_i < T * x_i`
on offloaded users becomes feasible for the finite-cloud transformed problem once the cloud CPU
capacity `F` exceeds a finite threshold `F₀`. -/
theorem exists_transformedFeasible_of_large_cloudCap {net : MECNetwork N M} (hv : net.IsValid)
    {d : ∀ i, Fin (M i) → ℝ} {x tau : Fin N → ℝ} {p : ∀ i, Fin (M i) → ℝ} {T : ℝ}
    (hf : IsInfiniteCloudTransformedFeasible net d x tau p T)
    (hslack : ∀ i j, 0 < d i j → tau i < T * x i) :
    ∃ F₀ : ℝ, 0 < F₀ ∧ ∀ F : ℝ, F₀ ≤ F →
      ∃ f : ∀ i, Fin (M i) → ℝ,
        IsTransformedFeasible { net with cloudCap := F } ⟨d, x, tau, f, p, T⟩ := by
  let f : ∀ i, Fin (M i) → ℝ := fun i j ↦
    if d i j = 0 then 0 else net.cyclesPerBit i j * d i j / (T - tau i / x i)
  let F₀ : ℝ := max 1 (∑ i, ∑ j, f i j)
  refine ⟨F₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun F hF ↦ ⟨f, ?_⟩⟩
  have hguard_x : ∀ i, x i = 0 → tau i = 0 := fun i hx0 ↦ by
    have hle := hf.tau_le_T_mul_x i; rw [hx0, mul_zero] at hle
    exact le_antisymm hle (hf.tau_nonneg i)
  have hf_props : ∀ i j, 0 ≤ f i j ∧ (f i j = 0 → d i j = 0) ∧
      tau i / x i + net.cyclesPerBit i j * d i j / f i j ≤ T := fun i j ↦ by
    rcases eq_or_lt_of_le (hf.d_nonneg i j) with hd0 | hd_pos
    · dsimp only [f]; rw [← hd0, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      refine ⟨le_rfl, fun _ ↦ rfl, ?_⟩
      rw [mul_zero, zero_div, add_zero]
      rcases eq_or_lt_of_le (hf.x_nonneg i) with hx0 | hx_pos
      · rw [← hx0, hguard_x i hx0.symm, zero_div]
        have hloc := hf.local_latency i j; rw [localTime_apply, ← hd0, sub_zero] at hloc
        exact le_trans (div_nonneg (mul_nonneg (hv.cyclesPerBit_pos i j).le
          (hv.inputBits_nonneg i j)) (hv.localCap_pos i j).le) hloc
      · exact (div_le_iff₀ hx_pos).mpr (hf.tau_le_T_mul_x i)
    · have hlt := hslack i j hd_pos
      have hx_pos : 0 < x i := lt_of_le_of_ne (hf.x_nonneg i) fun hx0 ↦ by
        rw [← hx0, mul_zero] at hlt; linarith [hf.tau_nonneg i]
      have hrem_pos : 0 < T - tau i / x i := sub_pos.mpr ((div_lt_iff₀ hx_pos).mpr hlt)
      have hCd_pos := mul_pos (hv.cyclesPerBit_pos i j) hd_pos
      have hf_eq : f i j = net.cyclesPerBit i j * d i j / (T - tau i / x i) := by
        dsimp only [f]; exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hd_pos.ne'
      have hf_pos : 0 < f i j := hf_eq ▸ div_pos hCd_pos hrem_pos
      refine ⟨hf_pos.le, fun h0 ↦ absurd h0 hf_pos.ne', ?_⟩
      rw [hf_eq, div_div_cancel₀ hCd_pos.ne']; linarith
  exact ⟨fun i j ↦ by simpa only [localTime_apply] using hf.local_latency i j,
    fun i j ↦ (hf_props i j).2.2, hguard_x, fun i j ↦ (hf_props i j).2.1,
    fun i j ↦ by
      simpa only [tailSumRate_apply, tailSignalPower_apply, MECNetwork.noisePower_eq] using
        hf.tail_rate_ge i j,
    hf.sum_x, (le_max_right 1 _).trans hF, hf.p_nonneg, hf.p_le_max,
    hf.d_nonneg, hf.d_le_input, hf.x_nonneg, hf.tau_nonneg, fun i j ↦ (hf_props i j).1⟩

/-- Forward variable substitution `(d, τ, p, T) ↦ (d, τ, τ * p, T)` setting
`q_{ij} = τ_i p_{ij}`. -/
def toInfiniteCloudPoint (d : ∀ i : Fin N, Fin (M i) → ℝ) (tau : Fin N → ℝ)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) (T : ℝ) : InfiniteCloudPoint N M :=
  ⟨d, tau, fun i j ↦ tau i * p i j, T⟩

theorem toInfiniteCloudPoint_def (d : ∀ i : Fin N, Fin (M i) → ℝ) (tau : Fin N → ℝ)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) (T : ℝ) :
    toInfiniteCloudPoint d tau p T = ⟨d, tau, fun i j ↦ tau i * p i j, T⟩ := by rfl
@[simp, grind =] theorem toInfiniteCloudPoint_d (d : ∀ i : Fin N, Fin (M i) → ℝ) (tau : Fin N → ℝ)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) (T : ℝ) : (toInfiniteCloudPoint d tau p T).d = d := by rfl
@[simp, grind =] theorem toInfiniteCloudPoint_tau (d : ∀ i : Fin N, Fin (M i) → ℝ)
    (tau : Fin N → ℝ) (p : ∀ i : Fin N, Fin (M i) → ℝ) (T : ℝ) :
    (toInfiniteCloudPoint d tau p T).tau = tau := by rfl
@[simp, grind =] theorem toInfiniteCloudPoint_q (d : ∀ i : Fin N, Fin (M i) → ℝ) (tau : Fin N → ℝ)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) (T : ℝ) (i : Fin N) (j : Fin (M i)) :
    (toInfiniteCloudPoint d tau p T).q i j = tau i * p i j := by rfl
@[simp, grind =] theorem toInfiniteCloudPoint_T (d : ∀ i : Fin N, Fin (M i) → ℝ) (tau : Fin N → ℝ)
    (p : ∀ i : Fin N, Fin (M i) → ℝ) (T : ℝ) : (toInfiniteCloudPoint d tau p T).T = T := by rfl

/-- `toInfiniteCloudPoint` preserves the resource allocation objective value identically. -/
theorem infiniteCloudObjective_toInfiniteCloudPoint (net : MECNetwork N M)
    (d : ∀ i : Fin N, Fin (M i) → ℝ) (tau : Fin N → ℝ) (p : ∀ i : Fin N, Fin (M i) → ℝ) (T : ℝ) :
    infiniteCloudObjective net (toInfiniteCloudPoint d tau p T) =
      net.omega * T + (1 - net.omega) *
        ∑ i : Fin N, ∑ j : Fin (M i), (p i j * tau i + localEnergy net d i j) := by
  simp only [infiniteCloudObjective_def, toInfiniteCloudPoint_T, toInfiniteCloudPoint_q,
    toInfiniteCloudPoint_d]
  congr 2; exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- Every feasible point of `IsInfiniteCloudTransformedFeasible` maps via `q_{ij} = τ_i p_{ij}` to a
feasible point of `IsInfiniteCloudFeasible`. -/
theorem isInfiniteCloudFeasible_toInfiniteCloudPoint {net : MECNetwork N M} (hv : net.IsValid)
    {d : ∀ i, Fin (M i) → ℝ} {x tau : Fin N → ℝ} {p : ∀ i, Fin (M i) → ℝ} {T : ℝ}
    (hf : IsInfiniteCloudTransformedFeasible net d x tau p T) :
    IsInfiniteCloudFeasible net (toInfiniteCloudPoint d tau p T) := by
  refine ⟨fun i j ↦ ?_, ?_, fun i j ↦ ?_,
    fun i j ↦ minOffloadData_le_iff hv |>.mpr ⟨hf.local_latency i j, hf.d_nonneg i j⟩,
    hf.d_le_input, hf.tau_nonneg, fun i j ↦ mul_nonneg (hf.tau_nonneg i) (hf.p_nonneg i j)⟩
  · simp only [toInfiniteCloudPoint_d, toInfiniteCloudPoint_tau]
    rcases eq_or_lt_of_le (hf.tau_nonneg i) with htau0 | htau_pos
    · rw [perspectiveThroughput_of_nonpos _ _ htau0.symm.le]
      have h := hf.tail_rate_ge i j; rw [← htau0, zero_mul] at h; exact h
    · rw [perspectiveThroughput_of_pos _ _ htau_pos]
      have hsig : tailSignalPower net (toInfiniteCloudPoint d tau p T).q i j /
          (net.noisePower * tau i) = tailSignalPower net p i j / net.noisePower := by
        rw [tailSignalPower_apply, tailSignalPower_apply]
        have hsum : ∑ l ∈ univ.filter (j ≤ ·), (tau i * p i l) * net.channelGain i l =
            tau i * ∑ l ∈ univ.filter (j ≤ ·), p i l * net.channelGain i l := by
          rw [mul_sum]; exact sum_congr rfl fun l _ ↦ by ring
        simp only [toInfiniteCloudPoint_q]; rw [hsum]
        field_simp [htau_pos.ne', hv.noisePower_pos.ne']
      rw [hsig, show net.bandwidth * tau i *
          Real.logb 2 (1 + tailSignalPower net p i j / net.noisePower) =
          tau i * tailSumRate net p i j by rw [tailSumRate_apply]; ring]
      exact hf.tail_rate_ge i j
  · simp only [toInfiniteCloudPoint_tau, toInfiniteCloudPoint_T]
    calc ∑ i, tau i ≤ ∑ i, T * x i := sum_le_sum fun i _ ↦ hf.tau_le_T_mul_x i
      _ = T * ∑ i, x i := (mul_sum univ x T).symm
      _ = T := by rw [hf.sum_x, mul_one]
  · simp only [toInfiniteCloudPoint_q, toInfiniteCloudPoint_tau]
    nlinarith [hf.p_le_max i j, hf.tau_nonneg i]

/-- Recovery of TDMA time-sharing fractions `x_i` from an `InfiniteCloudPoint` when `0 < N`. -/
noncomputable def recoverInfiniteCloudX (_hN : 0 < N) (pt : InfiniteCloudPoint N M)
    (i : Fin N) : ℝ :=
  if 0 < pt.T then (pt.tau i + (pt.T - ∑ k : Fin N, pt.tau k) / (N : ℝ)) / pt.T else 1 / (N : ℝ)

theorem recoverInfiniteCloudX_def (hN : 0 < N) (pt : InfiniteCloudPoint N M) :
    recoverInfiniteCloudX hN pt = fun i ↦
      if 0 < pt.T then (pt.tau i + (pt.T - ∑ k : Fin N, pt.tau k) / (N : ℝ)) / pt.T
      else 1 / (N : ℝ) := by rfl
@[simp, grind =] theorem recoverInfiniteCloudX_apply (hN : 0 < N) (pt : InfiniteCloudPoint N M)
    (i : Fin N) : recoverInfiniteCloudX hN pt i =
      if 0 < pt.T then (pt.tau i + (pt.T - ∑ k : Fin N, pt.tau k) / (N : ℝ)) / pt.T
      else 1 / (N : ℝ) := by rfl

/-- Recovery of user transmission powers `p_{ij} = q_{ij} / τ_i` for `0 < τ_i`, else `0`. -/
noncomputable def recoverInfiniteCloudP (pt : InfiniteCloudPoint N M)
    (i : Fin N) (j : Fin (M i)) : ℝ :=
  if 0 < pt.tau i then pt.q i j / pt.tau i else 0

theorem recoverInfiniteCloudP_def (pt : InfiniteCloudPoint N M) :
    recoverInfiniteCloudP pt = fun i j ↦ if 0 < pt.tau i then pt.q i j / pt.tau i else 0 := by rfl
@[simp, grind =] theorem recoverInfiniteCloudP_apply (pt : InfiniteCloudPoint N M) (i : Fin N)
    (j : Fin (M i)) :
    recoverInfiniteCloudP pt i j = if 0 < pt.tau i then pt.q i j / pt.tau i else 0 := by rfl

/-- Every feasible point `pt` of `IsInfiniteCloudFeasible` lifts via `recoverInfiniteCloudX` and
`recoverInfiniteCloudP` to a feasible point of `IsInfiniteCloudTransformedFeasible` with identical
objective value. -/
theorem isInfiniteCloudTransformedFeasible_recover {net : MECNetwork N M} (hv : net.IsValid)
    (hN : 0 < N) {pt : InfiniteCloudPoint N M} (hf : IsInfiniteCloudFeasible net pt) :
    IsInfiniteCloudTransformedFeasible net pt.d (recoverInfiniteCloudX hN pt) pt.tau
        (recoverInfiniteCloudP pt) pt.T ∧
      net.omega * pt.T + (1 - net.omega) *
          ∑ i : Fin N, ∑ j : Fin (M i),
            (recoverInfiniteCloudP pt i j * pt.tau i + localEnergy net pt.d i j) =
        infiniteCloudObjective net pt := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hT_nn : 0 ≤ pt.T := le_trans (sum_nonneg fun i _ ↦ hf.tau_nonneg i) hf.sum_tau_le
  have hq_zero : ∀ i j, pt.tau i = 0 → pt.q i j = 0 := fun i j htau0 ↦ by
    have hle := hf.q_le_max i j; rw [htau0, mul_zero] at hle
    exact le_antisymm hle (hf.q_nonneg i j)
  have hp_tau : ∀ i j, recoverInfiniteCloudP pt i j * pt.tau i = pt.q i j := fun i j ↦ by
    rw [recoverInfiniteCloudP_apply]
    rcases eq_or_lt_of_le (hf.tau_nonneg i) with htau0 | htau_pos
    · rw [← htau0, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0), zero_mul,
        hq_zero i j htau0.symm]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd htau_pos h, div_mul_cancel₀ _ htau_pos.ne']
  refine ⟨⟨fun i j ↦ ((minOffloadData_le_iff hv).mp (hf.d_ge_min i j)).1, fun i ↦ ?_, fun i j ↦ ?_,
    ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ((minOffloadData_le_iff hv).mp (hf.d_ge_min i j)).2,
    hf.d_le_input, fun i ↦ ?_, hf.tau_nonneg⟩, ?_⟩
  · rw [recoverInfiniteCloudX_apply]
    rcases eq_or_lt_of_le hT_nn with hT0 | hT_pos
    · have hsum_le := hf.sum_tau_le; rw [← hT0] at hsum_le
      have htau0 : pt.tau i = 0 := le_antisymm
        ((single_le_sum (fun k _ ↦ hf.tau_nonneg k) (mem_univ i)).trans hsum_le) (hf.tau_nonneg i)
      rw [← hT0, htau0, zero_mul]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hT_pos h, mul_div_cancel₀ _ hT_pos.ne']
      linarith [div_nonneg (sub_nonneg.mpr hf.sum_tau_le) hN_pos.le]
  · rcases eq_or_lt_of_le (hf.tau_nonneg i) with htau0 | htau_pos
    · have h := hf.throughput_ge i j
      rw [perspectiveThroughput_of_nonpos _ _ htau0.symm.le] at h; rw [← htau0, zero_mul]; exact h
    · have h := hf.throughput_ge i j; rw [perspectiveThroughput_of_pos _ _ htau_pos] at h
      have hsig : tailSignalPower net (recoverInfiniteCloudP pt) i j / net.noisePower =
          tailSignalPower net pt.q i j / (net.noisePower * pt.tau i) := by
        rw [tailSignalPower_apply, tailSignalPower_apply]
        have hsum : ∑ l ∈ univ.filter (j ≤ ·), recoverInfiniteCloudP pt i l * net.channelGain i l =
            (∑ l ∈ univ.filter (j ≤ ·), pt.q i l * net.channelGain i l) / pt.tau i := by
          rw [sum_div]; refine sum_congr rfl fun l _ ↦ ?_
          rw [recoverInfiniteCloudP_apply, ite_eq_left_iff.mpr fun h' ↦ absurd htau_pos h']; ring
        rw [hsum]; field_simp [htau_pos.ne', hv.noisePower_pos.ne']
      rw [tailSumRate_apply, hsig]; linarith
  · simp only [recoverInfiniteCloudX_apply]; rcases eq_or_lt_of_le hT_nn with hT0 | hT_pos
    · simp only [← hT0, lt_irrefl, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel hN_pos.ne'
    · simp only [hT_pos, ↓reduceIte, ← sum_div, sum_add_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_pos.ne', hT_pos.ne']; ring
  · rw [recoverInfiniteCloudP_apply]; split_ifs with htau_pos
    · exact div_nonneg (hf.q_nonneg i j) htau_pos.le
    · exact le_rfl
  · rw [recoverInfiniteCloudP_apply]; split_ifs with htau_pos
    · exact (div_le_iff₀ htau_pos).mpr (hf.q_le_max i j)
    · exact hv.maxPower_nonneg i j
  · rw [recoverInfiniteCloudX_apply]; split_ifs with hT_pos
    · exact div_nonneg (add_nonneg (hf.tau_nonneg i)
        (div_nonneg (sub_nonneg.mpr hf.sum_tau_le) hN_pos.le)) hT_pos.le
    · exact div_nonneg zero_le_one hN_pos.le
  · rw [infiniteCloudObjective_def]
    congr 2; exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hp_tau i j]

/-- Equivalence of global minimum values and minimizers between the infinite-cloud transformed
problem and the convex energy-substituted problem `infiniteCloudFeasibleSet net`. -/
theorem theorem2_infiniteCloud_optimal_equivalence {net : MECNetwork N M} (hv : net.IsValid)
    (hN : 0 < N) (v : ℝ) :
    (∃ (d : ∀ i, Fin (M i) → ℝ) (x tau : Fin N → ℝ) (p : ∀ i, Fin (M i) → ℝ) (T : ℝ),
        IsInfiniteCloudTransformedFeasible net d x tau p T ∧
        net.omega * T + (1 - net.omega) *
            ∑ i, ∑ j, (p i j * tau i + localEnergy net d i j) = v ∧
        ∀ (d' : ∀ i, Fin (M i) → ℝ) (x' tau' : Fin N → ℝ) (p' : ∀ i, Fin (M i) → ℝ) (T' : ℝ),
          IsInfiniteCloudTransformedFeasible net d' x' tau' p' T' →
          v ≤ net.omega * T' + (1 - net.omega) *
            ∑ i, ∑ j, (p' i j * tau' i + localEnergy net d' i j)) ↔
      (∃ pt ∈ infiniteCloudFeasibleSet net,
        infiniteCloudObjective net pt = v ∧
        IsMinOn (infiniteCloudObjective net) (infiniteCloudFeasibleSet net) pt) := by
  constructor
  · rintro ⟨d, x, tau, p, T, hf, hval, hmin⟩
    let pt := toInfiniteCloudPoint d tau p T
    refine ⟨pt, (mem_infiniteCloudFeasibleSet_iff net pt).mpr
      (isInfiniteCloudFeasible_toInfiniteCloudPoint hv hf),
      (infiniteCloudObjective_toInfiniteCloudPoint net d tau p T).trans hval, fun q hq_mem ↦ ?_⟩
    rcases isInfiniteCloudTransformedFeasible_recover hv hN
      ((mem_infiniteCloudFeasibleSet_iff net q).mp hq_mem) with ⟨hq_tr, hq_obj⟩
    change infiniteCloudObjective net pt ≤ infiniteCloudObjective net q
    rw [infiniteCloudObjective_toInfiniteCloudPoint net d tau p T, hval, ← hq_obj]
    exact hmin _ _ _ _ _ hq_tr
  · rintro ⟨pt, hpt_mem, hval, hmin⟩
    rcases isInfiniteCloudTransformedFeasible_recover hv hN
      ((mem_infiniteCloudFeasibleSet_iff net pt).mp hpt_mem) with ⟨hpt_tr, hpt_obj⟩
    refine ⟨pt.d, recoverInfiniteCloudX hN pt, pt.tau, recoverInfiniteCloudP pt, pt.T, hpt_tr,
      hpt_obj.trans hval, fun d' x' tau' p' T' hf' ↦ ?_⟩
    have hle := hmin ((mem_infiniteCloudFeasibleSet_iff net _).mpr
      (isInfiniteCloudFeasible_toInfiniteCloudPoint hv hf'))
    change infiniteCloudObjective net pt ≤
      infiniteCloudObjective net (toInfiniteCloudPoint d' tau' p' T') at hle
    rwa [hval, infiniteCloudObjective_toInfiniteCloudPoint] at hle

/-! ### Joint Perspective Concavity and Convexity of the Infinite-Cloud Formulation -/

private lemma perspectiveThroughput_eq_mul_tailSumRate_of_pos (net : MECNetwork N M)
    {tau : Fin N → ℝ} (q : ∀ i : Fin N, Fin (M i) → ℝ) {i : Fin N} (htau : 0 < tau i)
    (j : Fin (M i)) :
    perspectiveThroughput net tau q i j =
      tau i * tailSumRate net ((tau i)⁻¹ • q) i j := by
  rw [perspectiveThroughput_of_pos net q htau j, tailSumRate_apply]
  have hsig : tailSignalPower net ((tau i)⁻¹ • q) i j / net.noisePower =
      tailSignalPower net q i j / (net.noisePower * tau i) := by
    rw [tailSignalPower_apply, tailSignalPower_apply]
    have hsum : ∑ l ∈ univ.filter (j ≤ ·), ((tau i)⁻¹ • q) i l * net.channelGain i l =
        (tau i)⁻¹ * ∑ l ∈ univ.filter (j ≤ ·), q i l * net.channelGain i l := by
      rw [mul_sum]; exact sum_congr rfl fun l _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hsum, inv_mul_eq_div, div_div, mul_comm (tau i) net.noisePower]
  rw [hsig]; ring

private lemma concaveOn_tailSumRate_group {net : MECNetwork N M} (hv : net.IsValid)
    (i : Fin N) (j : Fin (M i)) :
    ConcaveOn ℝ {q : ∀ i', Fin (M i') → ℝ | ∀ l, 0 ≤ q i l} (fun q ↦ tailSumRate net q i j) := by
  classical
  let hconc := concaveOn_tailSumRate hv i j
  refine ⟨fun q₁ hq₁ q₂ hq₂ a b ha hb _ l ↦
      add_nonneg (mul_nonneg ha (hq₁ l)) (mul_nonneg hb (hq₂ l)),
    fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩
  let g : (∀ i', Fin (M i') → ℝ) → (∀ i', Fin (M i') → ℝ) := fun q ↦ Function.update 0 i (q i)
  have hg_mem : ∀ {q : ∀ i', Fin (M i') → ℝ}, (∀ l, 0 ≤ q i l) → ∀ i' j', 0 ≤ g q i' j' :=
    fun {q} hq i' j' ↦ by
      dsimp only [g]; obtain rfl | hne := eq_or_ne i' i
      · rw [Function.update_self]; exact hq j'
      · rw [Function.update_of_ne hne]; exact le_rfl
  have hg_lin : g (a • q₁ + b • q₂) = a • g q₁ + b • g q₂ := by
    ext i' j'; dsimp only [g]; obtain rfl | hne := eq_or_ne i' i <;> simp [*]
  have hg_rate : ∀ q, tailSumRate net (g q) i j = tailSumRate net q i j := fun q ↦ by
    simp only [tailSumRate_apply, tailSignalPower_apply, g, Function.update_self]
  have hineq := hconc.2 (hg_mem hq₁) (hg_mem hq₂) ha hb hab
  simp only [← hg_lin, hg_rate] at hineq; exact hineq

private lemma perspectiveThroughput_ray_mono_boundary {net : MECNetwork N M} (hv : net.IsValid)
    {tau₁ tau₂ : Fin N → ℝ} {q₁ q₂ : ∀ i', Fin (M i') → ℝ} {i : Fin N} (j : Fin (M i))
    (htau₁ : tau₁ i = 0) (htau₂ : 0 < tau₂ i)
    (hq₁ : ∀ l, 0 ≤ q₁ i l) (hq₂ : ∀ l, 0 ≤ q₂ i l) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * perspectiveThroughput net tau₁ q₁ i j + b * perspectiveThroughput net tau₂ q₂ i j ≤
      perspectiveThroughput net (a • tau₁ + b • tau₂) (a • q₁ + b • q₂) i j := by
  rw [perspectiveThroughput_of_nonpos net q₁ htau₁.le j, mul_zero, zero_add]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [zero_mul, perspectiveThroughput_of_nonpos net _ (by simp [htau₁]) j]
  · have hbtau_pos : 0 < (a • tau₁ + b • tau₂) i := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, htau₁, mul_zero, zero_add]
      exact mul_pos hb_pos htau₂
    rw [perspectiveThroughput_of_pos net q₂ htau₂ j, perspectiveThroughput_of_pos net _ hbtau_pos j]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, htau₁, mul_zero, zero_add]
    have hN0 := hv.noisePower_pos
    have hsig₂_nn : 0 ≤ tailSignalPower net q₂ i j := by
      rw [tailSignalPower_apply]
      exact sum_nonneg fun l _ ↦ mul_nonneg (hq₂ l) (hv.channelGain_pos i l).le
    have hsig_ge : b * tailSignalPower net q₂ i j ≤ tailSignalPower net (a • q₁ + b • q₂) i j := by
      rw [tailSignalPower_apply, tailSignalPower_apply, mul_sum]; refine sum_le_sum fun l _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [mul_nonneg (mul_nonneg ha (hq₁ l)) (hv.channelGain_pos i l).le]
    have hdiv_ge : tailSignalPower net q₂ i j / (net.noisePower * tau₂ i) ≤
        tailSignalPower net (a • q₁ + b • q₂) i j / (net.noisePower * (b * tau₂ i)) := by
      rw [show tailSignalPower net q₂ i j / (net.noisePower * tau₂ i) =
          (b * tailSignalPower net q₂ i j) / (net.noisePower * (b * tau₂ i)) by
            field_simp [hb_pos.ne', htau₂.ne', hN0.ne']]
      exact div_le_div_of_nonneg_right hsig_ge (mul_pos hN0 (mul_pos hb_pos htau₂)).le
    have hlog := Real.logb_le_logb_of_le one_lt_two
      (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hsig₂_nn (mul_pos hN0 htau₂).le))
      (add_le_add le_rfl hdiv_ge)
    linarith [mul_le_mul_of_nonneg_left hlog (mul_pos hv.bandwidth_pos (mul_pos hb_pos htau₂)).le]

/-- Joint concavity of `perspectiveThroughput net τ q i j` in `(τ, q)` on the nonnegative domain
`{(τ, q) | 0 ≤ τ_i ∧ ∀ l, 0 ≤ q_{il}}`, proved via perspective scaling of `concaveOn_tailSumRate`
on the open cone `0 < τ_i` and ray monotonicity along `τ_i = 0`. -/
theorem concaveOn_perspectiveThroughput {net : MECNetwork N M} (hv : net.IsValid)
    (i : Fin N) (j : Fin (M i)) :
    ConcaveOn ℝ {tq : (Fin N → ℝ) × (∀ i', Fin (M i') → ℝ) | 0 ≤ tq.1 i ∧ ∀ l, 0 ≤ tq.2 i l}
      (fun tq ↦ perspectiveThroughput net tq.1 tq.2 i j) := by
  refine ⟨fun tq₁ h₁ tq₂ h₂ a b ha hb _ ↦
      ⟨add_nonneg (mul_nonneg ha h₁.1) (mul_nonneg hb h₂.1),
       fun l ↦ add_nonneg (mul_nonneg ha (h₁.2 l)) (mul_nonneg hb (h₂.2 l))⟩,
    fun tq₁ h₁ tq₂ h₂ a b ha hb hab ↦ ?_⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  rcases eq_or_lt_of_le h₁.1 with htau₁0 | htau₁_pos
  · rcases eq_or_lt_of_le h₂.1 with htau₂0 | htau₂_pos
    · rw [perspectiveThroughput_of_nonpos net _ htau₁0.symm.le j,
        perspectiveThroughput_of_nonpos net _ htau₂0.symm.le j,
        perspectiveThroughput_of_nonpos net _ (by simp [← htau₁0, ← htau₂0]) j]; linarith
    · exact perspectiveThroughput_ray_mono_boundary hv j htau₁0.symm htau₂_pos h₁.2 h₂.2 ha hb
  · rcases eq_or_lt_of_le h₂.1 with htau₂0 | htau₂_pos
    · have hsym := perspectiveThroughput_ray_mono_boundary hv j htau₂0.symm htau₁_pos
        h₂.2 h₁.2 hb ha
      rw [add_comm (b • tq₂.1) (a • tq₁.1), add_comm (b • tq₂.2) (a • tq₁.2),
        add_comm (b * _) (a * _)] at hsym; exact hsym
    · set t : ℝ := (a • tq₁.1 + b • tq₂.1) i
      have ht_eq : t = a * tq₁.1 i + b * tq₂.1 i := by
        simp only [t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ht_pos : 0 < t := by
        rw [ht_eq]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          rw [hb1, zero_mul, one_mul, zero_add]; exact htau₂_pos
        · linarith [mul_pos ha_pos htau₁_pos, mul_nonneg hb htau₂_pos.le]
      set w₁ : ℝ := a * tq₁.1 i / t
      set w₂ : ℝ := b * tq₂.1 i / t
      have hw₁_nn : 0 ≤ w₁ := div_nonneg (mul_nonneg ha htau₁_pos.le) ht_pos.le
      have hw₂_nn : 0 ≤ w₂ := div_nonneg (mul_nonneg hb htau₂_pos.le) ht_pos.le
      have hw_sum : w₁ + w₂ = 1 := by
        simp only [w₁, w₂, ← add_div, ← ht_eq, div_self ht_pos.ne']
      have hq_comb : t⁻¹ • (a • tq₁.2 + b • tq₂.2) =
          w₁ • ((tq₁.1 i)⁻¹ • tq₁.2) + w₂ • ((tq₂.1 i)⁻¹ • tq₂.2) := by
        ext i' l
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w₁, w₂]
        field_simp [htau₁_pos.ne', htau₂_pos.ne', ht_pos.ne']
      have hineq := (concaveOn_tailSumRate_group hv i j).2
        (x := (tq₁.1 i)⁻¹ • tq₁.2) (fun l ↦ mul_nonneg (inv_nonneg.mpr htau₁_pos.le) (h₁.2 l))
        (y := (tq₂.1 i)⁻¹ • tq₂.2) (fun l ↦ mul_nonneg (inv_nonneg.mpr htau₂_pos.le) (h₂.2 l))
        hw₁_nn hw₂_nn hw_sum
      simp only [smul_eq_mul, ← hq_comb] at hineq
      have hmul := mul_le_mul_of_nonneg_left hineq ht_pos.le
      rw [perspectiveThroughput_eq_mul_tailSumRate_of_pos net tq₁.2 htau₁_pos j,
        perspectiveThroughput_eq_mul_tailSumRate_of_pos net tq₂.2 htau₂_pos j,
        perspectiveThroughput_eq_mul_tailSumRate_of_pos net (a • tq₁.2 + b • tq₂.2) ht_pos j]
      have hmul_lhs : t * (w₁ * tailSumRate net ((tq₁.1 i)⁻¹ • tq₁.2) i j +
          w₂ * tailSumRate net ((tq₂.1 i)⁻¹ • tq₂.2) i j) =
          a * (tq₁.1 i * tailSumRate net ((tq₁.1 i)⁻¹ • tq₁.2) i j) +
          b * (tq₂.1 i * tailSumRate net ((tq₂.1 i)⁻¹ • tq₂.2) i j) := by
        simp only [w₁, w₂]; field_simp [ht_pos.ne']
      linarith

/-- Feasible set of the infinite edge cloud capacity formulation embedded as real vector-space
tuples `(d, τ, q, T)`. -/
def infiniteCloudTupleSet (net : MECNetwork N M) :
    Set ((∀ i : Fin N, Fin (M i) → ℝ) × (Fin N → ℝ) × (∀ i : Fin N, Fin (M i) → ℝ) × ℝ) :=
  {y | IsInfiniteCloudFeasible net ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩}

theorem infiniteCloudTupleSet_def (net : MECNetwork N M) :
    infiniteCloudTupleSet net =
      {y | IsInfiniteCloudFeasible net ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩} := by rfl
@[simp, grind =] theorem mem_infiniteCloudTupleSet_iff (net : MECNetwork N M)
    (y : (∀ i : Fin N, Fin (M i) → ℝ) × (Fin N → ℝ) × (∀ i : Fin N, Fin (M i) → ℝ) × ℝ) :
    y ∈ infiniteCloudTupleSet net ↔
      IsInfiniteCloudFeasible net ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩ := by rfl

/-- Joint convexity of the feasible set `infiniteCloudTupleSet net` in `(d, τ, q, T)`. -/
theorem theorem2_convex_infiniteCloudFeasibleSet {net : MECNetwork N M} (hv : net.IsValid) :
    Convex ℝ (infiniteCloudTupleSet net) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab; rw [mem_infiniteCloudTupleSet_iff] at hy₁ hy₂ ⊢
  refine ⟨fun i j ↦ ?_, ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_,
    fun i ↦ add_nonneg (mul_nonneg ha (hy₁.tau_nonneg i)) (mul_nonneg hb (hy₂.tau_nonneg i)),
    fun i j ↦ add_nonneg (mul_nonneg ha (hy₁.q_nonneg i j)) (mul_nonneg hb (hy₂.q_nonneg i j))⟩
  · have htd : tailData (a • y₁.1 + b • y₂.1) i j =
        a * tailData y₁.1 i j + b * tailData y₂.1 i j := by
      rw [tailData_apply, tailData_apply, tailData_apply, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun l _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hconc := @(concaveOn_perspectiveThroughput hv i j).2
      (y₁.2.1, y₁.2.2.1) ⟨hy₁.tau_nonneg i, hy₁.q_nonneg i⟩
      (y₂.2.1, y₂.2.2.1) ⟨hy₂.tau_nonneg i, hy₂.q_nonneg i⟩ a b ha hb hab
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hconc
    have h1 := hy₁.throughput_ge i j; have h2 := hy₂.throughput_ge i j
    change tailData (a • y₁.1 + b • y₂.1) i j ≤
      perspectiveThroughput net (a • y₁.2.1 + b • y₂.2.1) (a • y₁.2.2.1 + b • y₂.2.2.1) i j
    rw [htd]; linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  · change ∑ i, (a * y₁.2.1 i + b * y₂.2.1 i) ≤ a * y₁.2.2.2 + b * y₂.2.2.2
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    linarith [mul_le_mul_of_nonneg_left hy₁.sum_tau_le ha,
      mul_le_mul_of_nonneg_left hy₂.sum_tau_le hb]
  · change a * y₁.2.2.1 i j + b * y₂.2.2.1 i j ≤ net.maxPower i j * (a * y₁.2.1 i + b * y₂.2.1 i)
    linarith [mul_le_mul_of_nonneg_left (hy₁.q_le_max i j) ha,
      mul_le_mul_of_nonneg_left (hy₂.q_le_max i j) hb]
  · rw [minOffloadData_le_iff hv]
    rcases (minOffloadData_le_iff hv).mp (hy₁.d_ge_min i j) with ⟨hloc₁, hd₁⟩
    rcases (minOffloadData_le_iff hv).mp (hy₂.d_ge_min i j) with ⟨hloc₂, hd₂⟩
    refine ⟨?_, add_nonneg (mul_nonneg ha hd₁) (mul_nonneg hb hd₂)⟩
    change localTime net (a • y₁.1 + b • y₂.1) i j ≤ a * y₁.2.2.2 + b * y₂.2.2.2
    simp only [localTime_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hloc₁ hloc₂ ⊢
    rw [show net.cyclesPerBit i j * (net.inputBits i j - (a * y₁.1 i j + b * y₂.1 i j)) /
        net.localCap i j =
      a * (net.cyclesPerBit i j * (net.inputBits i j - y₁.1 i j) / net.localCap i j) +
      b * (net.cyclesPerBit i j * (net.inputBits i j - y₂.1 i j) / net.localCap i j) by
        conv_lhs => enter [1, 2, 1]; rw [← one_mul (net.inputBits i j), ← hab]
        ring]
    linarith [mul_le_mul_of_nonneg_left hloc₁ ha, mul_le_mul_of_nonneg_left hloc₂ hb]
  · change a * y₁.1 i j + b * y₂.1 i j ≤ net.inputBits i j
    have h1 : a * net.inputBits i j + b * net.inputBits i j = net.inputBits i j := by
      rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left (hy₁.d_le_input i j) ha,
      mul_le_mul_of_nonneg_left (hy₂.d_le_input i j) hb]

/-- Joint convexity of the objective `infiniteCloudObjective` on `infiniteCloudTupleSet net`. -/
theorem theorem2_convexOn_infiniteCloudObjective {net : MECNetwork N M} (hv : net.IsValid) :
    ConvexOn ℝ (infiniteCloudTupleSet net)
      (fun y ↦ infiniteCloudObjective net ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩) := by
  refine ⟨theorem2_convex_infiniteCloudFeasibleSet hv, fun y₁ _ y₂ _ a b _ _ hab ↦ le_of_eq ?_⟩
  simp only [infiniteCloudObjective_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i, ∑ j, (a * y₁.2.2.1 i j + b * y₂.2.2.1 i j +
        net.cyclesPerBit i j * net.energyPerCycle i j *
          (net.inputBits i j - (a * y₁.1 i j + b * y₂.1 i j))) =
      a * ∑ i, ∑ j, (y₁.2.2.1 i j +
        net.cyclesPerBit i j * net.energyPerCycle i j * (net.inputBits i j - y₁.1 i j)) +
      b * ∑ i, ∑ j, (y₂.2.2.1 i j +
        net.cyclesPerBit i j * net.energyPerCycle i j * (net.inputBits i j - y₂.1 i j)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun j _ ↦ ?_
    conv_lhs => enter [2, 2, 1]; rw [← one_mul (net.inputBits i j), ← hab]
    ring
  rw [hsum]; ring

/-! ### Auxiliary Logarithmic Rate Calculus and Maximal Transmission Time -/

/-- Auxiliary function `y(x) = x \ln(1 + 1 / x)` governing rate-time monotonicity on `(0, ∞)`. -/
noncomputable def auxRateFun (x : ℝ) : ℝ := x * Real.log (1 + 1 / x)
theorem auxRateFun_def : auxRateFun = fun x ↦ x * Real.log (1 + 1 / x) := by rfl
@[simp, grind =] theorem auxRateFun_apply (x : ℝ) : auxRateFun x = x * Real.log (1 + 1 / x) := by
  rfl

/-- First derivative `y'(x) = \ln(1 + 1 / x) - 1 / (x + 1)` of `auxRateFun` on `(0, ∞)`. -/
noncomputable def auxRateDeriv (x : ℝ) : ℝ := Real.log (1 + 1 / x) - 1 / (x + 1)
theorem auxRateDeriv_def : auxRateDeriv = fun x ↦ Real.log (1 + 1 / x) - 1 / (x + 1) := by rfl
@[simp, grind =] theorem auxRateDeriv_apply (x : ℝ) :
    auxRateDeriv x = Real.log (1 + 1 / x) - 1 / (x + 1) := by rfl

private lemma hasDerivAt_log_one_add_inv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + 1 / t)) (-1 / (x * (x + 1))) x := by
  have hx1 : 0 < x + 1 := by linarith
  have harg_ne : 1 + 1 / x ≠ 0 := (add_pos zero_lt_one (one_div_pos.mpr hx)).ne'
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 + 1 / t) (-(x ^ 2)⁻¹) x := by
    simpa only [one_div] using (hasDerivAt_inv hx.ne').const_add (1 : ℝ)
  exact (hinv.log harg_ne).congr_deriv (by field_simp [hx.ne', hx1.ne'])

/-- On `(0, ∞)`, `auxRateFun` has derivative `auxRateDeriv x = \ln(1 + 1 / x) - 1 / (x + 1)`. -/
theorem hasDerivAt_auxRateFun {x : ℝ} (hx : 0 < x) :
    HasDerivAt auxRateFun (auxRateDeriv x) x := by
  have hx1 : 0 < x + 1 := by linarith
  refine ((hasDerivAt_id' x).mul (hasDerivAt_log_one_add_inv hx)).congr_deriv ?_
  rw [auxRateDeriv_apply]; field_simp [hx.ne', hx1.ne']; ring

/-- On `(0, ∞)`, `auxRateDeriv` has strictly negative derivative `-1 / (x * (x + 1) ^ 2)`. -/
theorem hasDerivAt_auxRateDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt auxRateDeriv (-1 / (x * (x + 1) ^ 2)) x := by
  have hx1 : 0 < x + 1 := by linarith
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 / (t + 1)) (-1 / (x + 1) ^ 2) x :=
    (((hasDerivAt_id' x).add_const (1 : ℝ)).inv hx1.ne').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ one_div (t + 1))
  refine ((hasDerivAt_log_one_add_inv hx).sub hsub).congr_deriv ?_
  field_simp [hx.ne', hx1.ne']; ring

/-- `auxRateDeriv` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_auxRateDeriv : StrictAntiOn auxRateDeriv (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun _ hx ↦ (hasDerivAt_auxRateDeriv hx).differentiableAt.continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx; have hx_pos : 0 < x := hx
  rw [(hasDerivAt_auxRateDeriv hx_pos).deriv]
  exact div_neg_of_neg_of_pos (by norm_num) (mul_pos hx_pos (sq_pos_of_pos (by linarith)))

/-- `auxRateDeriv x` tends to `0` as `x → +∞`. -/
theorem tendsto_auxRateDeriv_atTop_zero :
    Filter.Tendsto auxRateDeriv Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ ↦ 1 + 1 / x) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop Filter.tendsto_id)
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp h1; rw [Real.log_one] at hlog
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (Filter.tendsto_atTop_add_const_right _ 1 Filter.tendsto_id)
  have hsub := hlog.sub h2; rw [sub_zero] at hsub
  exact hsub.congr fun x ↦ by simp [Function.comp_apply, auxRateDeriv_apply]

/-- `auxRateDeriv x` is strictly positive for every `x > 0`. -/
theorem auxRateDeriv_pos {x : ℝ} (hx : 0 < x) : 0 < auxRateDeriv x := by
  by_contra hle; push Not at hle
  have hy_lt : auxRateDeriv (x + 1) < 0 :=
    (strictAntiOn_auxRateDeriv hx (by linarith : 0 < x + 1) (by linarith)).trans_le hle
  rcases Metric.tendsto_atTop.mp tendsto_auxRateDeriv_atTop_zero
      (-auxRateDeriv (x + 1)) (by linarith) with ⟨B, hB⟩
  let z := max B (x + 1)
  have hz_dist := hB z (le_max_left B (x + 1)); rw [Real.dist_eq, sub_zero] at hz_dist
  have hz_le : auxRateDeriv z ≤ auxRateDeriv (x + 1) := by
    rcases eq_or_lt_of_le (le_max_right B (x + 1)) with heq | hlt
    · exact (congrArg auxRateDeriv heq).ge
    · exact (strictAntiOn_auxRateDeriv (by linarith : 0 < x + 1) (by linarith : 0 < z) hlt).le
  linarith [(abs_lt.mp hz_dist).1]

/-- `auxRateFun` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_auxRateFun : StrictMonoOn auxRateFun (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ hx ↦ (hasDerivAt_auxRateFun hx).differentiableAt.continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx; rw [(hasDerivAt_auxRateFun hx).deriv]; exact auxRateDeriv_pos hx

/-- Strict monotonicity of positive-rate perspective throughput `t ↦ B t \log_2(1 + S / (N₀ t))` on
`(0, ∞)` whenever the tail signal power `S` is strictly positive. -/
theorem strictMonoOn_perspectiveThroughput_tau {net : MECNetwork N M} (hv : net.IsValid)
    {q : ∀ i, Fin (M i) → ℝ} {i : Fin N} {j : Fin (M i)} (hS : 0 < tailSignalPower net q i j) :
    StrictMonoOn (fun t : ℝ ↦
      net.bandwidth * t * Real.logb 2 (1 + tailSignalPower net q i j / (net.noisePower * t)))
      (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have ht₁_pos : 0 < t₁ := ht₁; have ht₂_pos : 0 < t₂ := ht₂; have hN0 := hv.noisePower_pos
  let c := tailSignalPower net q i j / net.noisePower; have hc_pos : 0 < c := div_pos hS hN0
  have hrew : ∀ {t : ℝ}, 0 < t →
      net.bandwidth * t * Real.logb 2 (1 + tailSignalPower net q i j / (net.noisePower * t)) =
        (net.bandwidth * c / Real.log 2) * auxRateFun (t / c) := fun {t} ht ↦ by
    have hdiv : tailSignalPower net q i j / (net.noisePower * t) = 1 / (t / c) := by
      dsimp only [c]; field_simp [hN0.ne', ht.ne', hS.ne']
    rw [hdiv, Real.logb, auxRateFun_apply]; field_simp [hc_pos.ne', (Real.log_pos one_lt_two).ne']
  dsimp only; rw [hrew ht₁_pos, hrew ht₂_pos]
  exact mul_lt_mul_of_pos_left
    (strictMonoOn_auxRateFun (div_pos ht₁_pos hc_pos) (div_pos ht₂_pos hc_pos)
      (div_lt_div_of_pos_right hlt hc_pos))
    (div_pos (mul_pos hv.bandwidth_pos hc_pos) (Real.log_pos one_lt_two))

private lemma perspectiveThroughput_mono_tau {net : MECNetwork N M} (hv : net.IsValid)
    {tau₁ tau₂ : Fin N → ℝ} {q : ∀ i, Fin (M i) → ℝ} {i : Fin N} (j : Fin (M i))
    (hq : ∀ l, 0 ≤ q i l) (ht₁ : 0 ≤ tau₁ i) (hle : tau₁ i ≤ tau₂ i) :
    perspectiveThroughput net tau₁ q i j ≤ perspectiveThroughput net tau₂ q i j := by
  have hS_nn : 0 ≤ tailSignalPower net q i j := by
    rw [tailSignalPower_apply]
    exact sum_nonneg fun l _ ↦ mul_nonneg (hq l) (hv.channelGain_pos i l).le
  rcases eq_or_lt_of_le ht₁ with ht₁0 | ht₁_pos
  · rw [perspectiveThroughput_of_nonpos net q ht₁0.symm.le j]
    rcases eq_or_lt_of_le (ht₁.trans hle) with ht₂0 | ht₂_pos
    · rw [perspectiveThroughput_of_nonpos net q ht₂0.symm.le j]
    · rw [perspectiveThroughput_of_pos net q ht₂_pos j]
      exact mul_nonneg (mul_nonneg hv.bandwidth_pos.le ht₂_pos.le) (Real.logb_nonneg one_lt_two
        (by linarith [div_nonneg hS_nn (mul_pos hv.noisePower_pos ht₂_pos).le]))
  · have ht₂_pos := ht₁_pos.trans_le hle
    rw [perspectiveThroughput_of_pos net q ht₁_pos j, perspectiveThroughput_of_pos net q ht₂_pos j]
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · rw [← hS0]; simp
    · rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]
      · exact (strictMonoOn_perspectiveThroughput_tau hv hS_pos ht₁_pos ht₂_pos hlt).le

/-- For `0 < N` and any global minimizer `pt` of `infiniteCloudObjective`, absorbing any unused
time slack `T - ∑_i τ_i` into group `0` yields a global minimizer `pt'` with identical objective
value satisfying `∑_i pt'.tau i = pt'.T`. -/
theorem lemma7_exists_optimal_sum_tau_eq_T {net : MECNetwork N M} (hv : net.IsValid) (hN : 0 < N)
    {pt : InfiniteCloudPoint N M} (hpt_mem : pt ∈ infiniteCloudFeasibleSet net)
    (hmin : IsMinOn (infiniteCloudObjective net) (infiniteCloudFeasibleSet net) pt) :
    ∃ pt' ∈ infiniteCloudFeasibleSet net,
      infiniteCloudObjective net pt' = infiniteCloudObjective net pt ∧
      IsMinOn (infiniteCloudObjective net) (infiniteCloudFeasibleSet net) pt' ∧
      ∑ i : Fin N, pt'.tau i = pt'.T := by
  classical
  have hf := (mem_infiniteCloudFeasibleSet_iff net pt).mp hpt_mem
  let i₀ : Fin N := ⟨0, hN⟩
  let tau' : Fin N → ℝ := Function.update pt.tau i₀ (pt.tau i₀ + (pt.T - ∑ k, pt.tau k))
  let pt' : InfiniteCloudPoint N M := { pt with tau := tau' }
  have htau_le : ∀ i, pt.tau i ≤ tau' i := fun i ↦ by
    dsimp only [tau']; by_cases hne : i = i₀
    · subst i; rw [Function.update_self]; linarith [hf.sum_tau_le]
    · rw [Function.update_of_ne hne]
  have hsum_eq : ∑ i, tau' i = pt.T := by
    have hsplit := add_sum_erase univ tau' (mem_univ i₀)
    have hsplit0 := add_sum_erase univ pt.tau (mem_univ i₀)
    have herase : ∑ i ∈ univ.erase i₀, tau' i = ∑ i ∈ univ.erase i₀, pt.tau i :=
      sum_congr rfl fun i hi ↦ Function.update_of_ne (mem_erase.mp hi).1 _ _
    dsimp only [tau'] at hsplit; rw [Function.update_self] at hsplit; linarith
  have hpt'_mem : pt' ∈ infiniteCloudFeasibleSet net := by
    rw [mem_infiniteCloudFeasibleSet_iff]
    refine ⟨fun i j ↦ (hf.throughput_ge i j).trans
      (perspectiveThroughput_mono_tau hv j (hf.q_nonneg i) (hf.tau_nonneg i) (htau_le i)),
      hsum_eq.le, fun i j ↦ (hf.q_le_max i j).trans
        (mul_le_mul_of_nonneg_left (htau_le i) (hv.maxPower_nonneg i j)),
      hf.d_ge_min, hf.d_le_input, fun i ↦ (hf.tau_nonneg i).trans (htau_le i), hf.q_nonneg⟩
  have hobj_eq : infiniteCloudObjective net pt' = infiniteCloudObjective net pt := by simp [pt']
  exact ⟨pt', hpt'_mem, hobj_eq, fun q hq ↦ hobj_eq ▸ hmin hq, hsum_eq⟩

/-- When `ω < 1` and at least one user offloads strictly positive data `0 < d_{ij}`, every global
minimizer of `infiniteCloudObjective` on `infiniteCloudFeasibleSet net` satisfies maximal-time
transmission `∑_i τ_i = T`. -/
theorem lemma7_sum_tau_eq_T_at_optimum {net : MECNetwork N M} (hv : net.IsValid)
    (hω : net.omega < 1) {pt : InfiniteCloudPoint N M}
    (hpt_mem : pt ∈ infiniteCloudFeasibleSet net)
    (hmin : IsMinOn (infiniteCloudObjective net) (infiniteCloudFeasibleSet net) pt)
    (hd_pos : ∃ (i : Fin N) (j : Fin (M i)), 0 < pt.d i j) :
    ∑ i : Fin N, pt.tau i = pt.T := by
  classical
  have hf := (mem_infiniteCloudFeasibleSet_iff net pt).mp hpt_mem
  have hd_nn : ∀ i j, 0 ≤ pt.d i j := fun i j ↦ ((minOffloadData_le_iff hv).mp (hf.d_ge_min i j)).2
  by_contra hne; have hsum_lt : ∑ i, pt.tau i < pt.T := lt_of_le_of_ne hf.sum_tau_le hne
  rcases hd_pos with ⟨i₀, j_d, hjd_pos⟩
  have hthr_pos : 0 < perspectiveThroughput net pt.tau pt.q i₀ j_d := by
    refine (lt_of_lt_of_le hjd_pos ?_).trans_le (hf.throughput_ge i₀ j_d)
    rw [tailData_apply]
    exact single_le_sum (fun l _ ↦ hd_nn i₀ l) (mem_filter.mpr ⟨mem_univ j_d, le_rfl⟩)
  have htau_pos : 0 < pt.tau i₀ := by
    by_contra hle; rw [perspectiveThroughput_of_nonpos net pt.q (not_lt.mp hle) j_d] at hthr_pos
    exact lt_irrefl 0 hthr_pos
  have hq_ex : ∃ l : Fin (M i₀), 0 < pt.q i₀ l := by
    by_contra hall; push Not at hall
    have hsig0 : tailSignalPower net pt.q i₀ j_d = 0 := by
      rw [tailSignalPower_apply]
      exact sum_eq_zero fun l _ ↦ by simp [le_antisymm (hall l) (hf.q_nonneg i₀ l)]
    rw [perspectiveThroughput_of_pos net pt.q htau_pos j_d, hsig0, zero_div, add_zero,
      Real.logb_one, mul_zero] at hthr_pos
    exact lt_irrefl 0 hthr_pos
  let A := univ.filter (fun l : Fin (M i₀) ↦ 0 < pt.q i₀ l)
  have hA_ne : A.Nonempty := let ⟨l, hl⟩ := hq_ex; ⟨l, mem_filter.mpr ⟨mem_univ l, hl⟩⟩
  let j₀ : Fin (M i₀) := A.min' hA_ne
  have hj₀_pos : 0 < pt.q i₀ j₀ := (mem_filter.mp (min'_mem A hA_ne)).2
  have hj₀_min : ∀ l < j₀, pt.q i₀ l = 0 := fun l hl ↦ by
    by_contra hne0
    exact not_le_of_gt hl (min'_le A l (mem_filter.mpr ⟨mem_univ l,
      lt_of_le_of_ne (hf.q_nonneg i₀ l) (Ne.symm hne0)⟩))
  have hsig_eq_j₀ : ∀ m ≤ j₀,
      tailSignalPower net pt.q i₀ m = tailSignalPower net pt.q i₀ j₀ := fun m hm ↦ by
    rw [tailSignalPower_apply, tailSignalPower_apply]
    refine (sum_subset (fun l hl ↦ mem_filter.mpr ⟨mem_univ l, hm.trans (mem_filter.mp hl).2⟩)
      fun l _ hnot ↦ ?_).symm
    rw [hj₀_min l (lt_of_not_ge fun hge ↦ hnot (mem_filter.mpr ⟨mem_univ l, hge⟩)), zero_mul]
  let S := tailSignalPower net pt.q i₀ j₀
  have hS_pos : 0 < S := by
    dsimp only [S]; rw [tailSignalPower_apply]
    exact lt_of_lt_of_le (mul_pos hj₀_pos (hv.channelGain_pos i₀ j₀))
      (single_le_sum (fun l _ ↦ mul_nonneg (hf.q_nonneg i₀ l) (hv.channelGain_pos i₀ l).le)
        (mem_filter.mpr ⟨mem_univ j₀, le_rfl⟩))
  let t₁ := pt.tau i₀; let t₂ := t₁ + (pt.T - ∑ k, pt.tau k)
  have ht₁_lt_t₂ : t₁ < t₂ := by dsimp only [t₂]; linarith
  have ht₂_pos : 0 < t₂ := htau_pos.trans ht₁_lt_t₂
  have hN0 := hv.noisePower_pos; have hB := hv.bandwidth_pos; have hBt₂ := mul_pos hB ht₂_pos
  let r₁ := net.bandwidth * t₁ * Real.logb 2 (1 + S / (net.noisePower * t₁))
  have hr₁_lt : r₁ < net.bandwidth * t₂ * Real.logb 2 (1 + S / (net.noisePower * t₂)) :=
    strictMonoOn_perspectiveThroughput_tau hv hS_pos htau_pos ht₂_pos ht₁_lt_t₂
  let S_req := net.noisePower * t₂ * ((2 : ℝ) ^ (r₁ / (net.bandwidth * t₂)) - 1)
  have hS_req_lt : S_req < S := by
    have hexp : r₁ / (net.bandwidth * t₂) < Real.logb 2 (1 + S / (net.noisePower * t₂)) :=
      (div_lt_iff₀ hBt₂).mpr (by linarith)
    have hrpow := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp
    rw [Real.rpow_logb zero_lt_two (by norm_num)
      (add_pos zero_lt_one (div_pos hS_pos (mul_pos hN0 ht₂_pos)))] at hrpow
    exact (mul_lt_mul_of_pos_left (sub_lt_sub_right hrpow 1) (mul_pos hN0 ht₂_pos)).trans_eq
      (by rw [add_sub_cancel_left, mul_div_cancel₀ _ (mul_pos hN0 ht₂_pos).ne'])
  have hhj₀ := hv.channelGain_pos i₀ j₀
  let κ₂ := min (pt.q i₀ j₀) ((S - S_req) / net.channelGain i₀ j₀)
  have hκ₂_pos : 0 < κ₂ := lt_min hj₀_pos (div_pos (sub_pos.mpr hS_req_lt) hhj₀)
  have hκ₂_le_q : κ₂ ≤ pt.q i₀ j₀ := min_le_left _ _
  have hκ₂_le_S : S_req ≤ S - κ₂ * net.channelGain i₀ j₀ := by
    have h := (le_div_iff₀ hhj₀).mp
      (min_le_right (pt.q i₀ j₀) ((S - S_req) / net.channelGain i₀ j₀))
    linarith
  let tau' := Function.update pt.tau i₀ t₂
  let qi₀' := Function.update (pt.q i₀) j₀ (pt.q i₀ j₀ - κ₂)
  let q' := Function.update pt.q i₀ qi₀'
  let pt' : InfiniteCloudPoint N M := ⟨pt.d, tau', q', pt.T⟩
  have htau_le : ∀ i, pt.tau i ≤ tau' i := fun i ↦ by
    dsimp only [tau']; by_cases hi : i = i₀
    · subst i; rw [Function.update_self]; exact ht₁_lt_t₂.le
    · rw [Function.update_of_ne hi]
  have hq'_le : ∀ i j, q' i j ≤ pt.q i j := fun i j ↦ by
    dsimp only [q', qi₀']; by_cases hi : i = i₀
    · subst i; rw [Function.update_self]; by_cases hj : j = j₀
      · subst j; rw [Function.update_self]; linarith
      · rw [Function.update_of_ne hj]
    · rw [Function.update_of_ne hi]
  have hq'_nn : ∀ i j, 0 ≤ q' i j := fun i j ↦ by
    dsimp only [q', qi₀']; by_cases hi : i = i₀
    · subst i; rw [Function.update_self]; by_cases hj : j = j₀
      · subst j; rw [Function.update_self]; linarith
      · rw [Function.update_of_ne hj]; exact hf.q_nonneg i₀ j
    · rw [Function.update_of_ne hi]; exact hf.q_nonneg i j
  have hpt'_feas : pt' ∈ infiniteCloudFeasibleSet net := by
    rw [mem_infiniteCloudFeasibleSet_iff]
    refine ⟨fun i m ↦ ?_, ?_, fun i j ↦ (hq'_le i j).trans ((hf.q_le_max i j).trans
      (mul_le_mul_of_nonneg_left (htau_le i) (hv.maxPower_nonneg i j))),
      hf.d_ge_min, hf.d_le_input, fun i ↦ (hf.tau_nonneg i).trans (htau_le i), hq'_nn⟩
    · by_cases hi : i = i₀
      · subst i
        have htau'_i₀ : tau' i₀ = t₂ := Function.update_self i₀ t₂ pt.tau
        have hpt'_thr : perspectiveThroughput net tau' q' i₀ m =
            net.bandwidth * t₂ *
              Real.logb 2 (1 + tailSignalPower net q' i₀ m / (net.noisePower * t₂)) := by
          rw [perspectiveThroughput_of_pos net q' (htau'_i₀ ▸ ht₂_pos) m, htau'_i₀]
        by_cases hmj : m ≤ j₀
        · have hj₀_mem : j₀ ∈ univ.filter (m ≤ ·) := mem_filter.mpr ⟨mem_univ j₀, hmj⟩
          have hsig_m : tailSignalPower net q' i₀ m = S - κ₂ * net.channelGain i₀ j₀ := by
            rw [tailSignalPower_apply, ← add_sum_erase _ _ hj₀_mem]
            have h0 := hsig_eq_j₀ m hmj
            rw [tailSignalPower_apply, ← add_sum_erase _ _ hj₀_mem] at h0
            have herase : ∑ l ∈ (univ.filter (m ≤ ·)).erase j₀, q' i₀ l * net.channelGain i₀ l =
                ∑ l ∈ (univ.filter (m ≤ ·)).erase j₀, pt.q i₀ l * net.channelGain i₀ l :=
              sum_congr rfl fun l hl ↦ by
                dsimp only [q', qi₀']
                rw [Function.update_self, Function.update_of_ne (mem_erase.mp hl).1]
            rw [herase]; dsimp only [q', qi₀', S]
            rw [Function.update_self, Function.update_self]; linarith
          have hlog_ge : r₁ ≤ perspectiveThroughput net tau' q' i₀ m := by
            rw [hpt'_thr, hsig_m]
            have hdiv : 1 + S_req / (net.noisePower * t₂) =
                (2 : ℝ) ^ (r₁ / (net.bandwidth * t₂)) := by
              dsimp only [S_req]; rw [mul_div_cancel_left₀ _ (mul_pos hN0 ht₂_pos).ne']; ring
            have hle_arg : (2 : ℝ) ^ (r₁ / (net.bandwidth * t₂)) ≤
                1 + (S - κ₂ * net.channelGain i₀ j₀) / (net.noisePower * t₂) := by
              rw [← hdiv]; exact add_le_add le_rfl
                (div_le_div_of_nonneg_right hκ₂_le_S (mul_pos hN0 ht₂_pos).le)
            have hlog := Real.logb_le_logb_of_le one_lt_two
              (Real.rpow_pos_of_pos zero_lt_two _) hle_arg
            rw [Real.logb_rpow zero_lt_two (by norm_num)] at hlog
            have hmul := mul_le_mul_of_nonneg_left hlog hBt₂.le
            field_simp [hB.ne', ht₂_pos.ne'] at hmul ⊢; linarith
          have hold_eq : perspectiveThroughput net pt.tau pt.q i₀ m = r₁ := by
            rw [perspectiveThroughput_of_pos net pt.q htau_pos m, hsig_eq_j₀ m hmj]
          exact (hf.throughput_ge i₀ m).trans (hold_eq ▸ hlog_ge)
        · have hjm : j₀ < m := lt_of_not_ge hmj
          have hsig_m : tailSignalPower net q' i₀ m = tailSignalPower net pt.q i₀ m := by
            rw [tailSignalPower_apply, tailSignalPower_apply]; refine sum_congr rfl fun l hl ↦ ?_
            dsimp only [q', qi₀']; rw [Function.update_self,
              Function.update_of_ne (ne_of_gt (hjm.trans_le (mem_filter.mp hl).2))]
          have hmono := perspectiveThroughput_mono_tau hv m (hf.q_nonneg i₀)
            (hf.tau_nonneg i₀) (htau_le i₀)
          rw [perspectiveThroughput_of_pos net (tau := tau') pt.q (htau'_i₀ ▸ ht₂_pos) m, htau'_i₀,
            ← hsig_m, ← hpt'_thr] at hmono
          exact (hf.throughput_ge i₀ m).trans hmono
      · have hsig_i : tailSignalPower net q' i m = tailSignalPower net pt.q i m := by
          rw [tailSignalPower_apply, tailSignalPower_apply]
          exact sum_congr rfl fun l _ ↦ by dsimp only [q']; rw [Function.update_of_ne hi]
        have htau'_i : tau' i = pt.tau i := Function.update_of_ne hi t₂ pt.tau
        have hthr_eq : perspectiveThroughput net tau' q' i m =
            perspectiveThroughput net pt.tau pt.q i m := by
          by_cases hti : 0 < pt.tau i
          · rw [perspectiveThroughput_of_pos net q' (htau'_i ▸ hti) m,
              perspectiveThroughput_of_pos net pt.q hti m, htau'_i, hsig_i]
          · rw [perspectiveThroughput_of_nonpos net q' (htau'_i ▸ not_lt.mp hti) m,
              perspectiveThroughput_of_nonpos net pt.q (not_lt.mp hti) m]
        exact hthr_eq ▸ hf.throughput_ge i m
    · change ∑ i, tau' i ≤ pt.T
      have hsplit := add_sum_erase univ tau' (mem_univ i₀)
      have hsplit0 := add_sum_erase univ pt.tau (mem_univ i₀)
      have herase : ∑ i ∈ univ.erase i₀, tau' i = ∑ i ∈ univ.erase i₀, pt.tau i :=
        sum_congr rfl fun i hi ↦ Function.update_of_ne (mem_erase.mp hi).1 _ _
      dsimp only [tau', t₂, t₁] at hsplit; rw [Function.update_self] at hsplit; linarith
  have hobj_lt : infiniteCloudObjective net pt' < infiniteCloudObjective net pt := by
    rw [infiniteCloudObjective_def, infiniteCloudObjective_def]
    refine add_lt_add_right (mul_lt_mul_of_pos_left ?_ (sub_pos.mpr hω)) _
    have hstrict_i₀ : ∑ j, (q' i₀ j + localEnergy net pt.d i₀ j) <
        ∑ j, (pt.q i₀ j + localEnergy net pt.d i₀ j) := by
      have hq'_i₀ : ∀ j, q' i₀ j = qi₀' j := fun j ↦ Function.update_self i₀ qi₀' pt.q ▸ rfl
      simp_rw [hq'_i₀]
      have h1 := add_sum_erase univ (fun j ↦ qi₀' j + localEnergy net pt.d i₀ j) (mem_univ j₀)
      have h2 := add_sum_erase univ (fun j ↦ pt.q i₀ j + localEnergy net pt.d i₀ j) (mem_univ j₀)
      have herase : ∑ j ∈ univ.erase j₀, (qi₀' j + localEnergy net pt.d i₀ j) =
          ∑ j ∈ univ.erase j₀, (pt.q i₀ j + localEnergy net pt.d i₀ j) :=
        sum_congr rfl fun j hj ↦ by
          dsimp only [qi₀']; rw [Function.update_of_ne (mem_erase.mp hj).1]
      have hj₀_val : qi₀' j₀ = pt.q i₀ j₀ - κ₂ := Function.update_self j₀ _ (pt.q i₀)
      rw [hj₀_val, herase] at h1; linarith
    refine sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, mem_univ i₀, hstrict_i₀⟩
    by_cases hi : i = i₀
    · subst i; exact hstrict_i₀.le
    · exact le_of_eq (sum_congr rfl fun j _ ↦ by
        change q' i j + _ = _; dsimp only [q']; rw [Function.update_of_ne hi])
  exact not_lt_of_ge (hmin hpt'_feas) hobj_lt

/-! ### Counterexamples for Omitted Hypotheses -/

private lemma filter_fin2_zero :
    (univ : Finset (Fin 2)).filter ((0 : Fin 2) ≤ ·) = univ := by ext l; simp

private lemma filter_fin2_one :
    (univ : Finset (Fin 2)).filter ((1 : Fin 2) ≤ ·) = {1} := by
  ext ⟨k, hk⟩; rcases k with _ | _ | k <;> simp; omega

private lemma strictAnti_fin2 {a b : ℝ} (hab : b < a) :
    StrictAnti (fun j : Fin 2 ↦ if j = 0 then a else b) := by
  intro ⟨x, hx⟩ ⟨y, hy⟩ hlt; change x < y at hlt
  rcases x with _ | _ | x <;> rcases y with _ | _ | y <;> simp [hab] <;> omega

/-- Two-group, two-user network with strictly positive physical parameters and `0 < ω < 1` where
high noise makes pure local computation `(d* = 0, τ* = 0, q* = 0, T* = 1)` globally optimal on
`infiniteCloudFeasibleSet net` with `∑_i τ_i^* = 0 < 1 = T^*`. -/
theorem lemma7_counterexample_zero_offload :
    ∃ (net : MECNetwork 2 (fun _ ↦ 2)) (pt0 : InfiniteCloudPoint 2 (fun _ ↦ 2)),
      net.IsValid ∧ 0 < net.omega ∧ net.omega < 1 ∧ (∀ i, StrictAnti (net.channelGain i)) ∧
      (∀ i j, 0 < net.inputBits i j ∧ 0 < net.energyPerCycle i j ∧ 0 < net.maxPower i j) ∧
      pt0 ∈ infiniteCloudFeasibleSet net ∧
      IsMinOn (infiniteCloudObjective net) (infiniteCloudFeasibleSet net) pt0 ∧
      ∑ i : Fin 2, pt0.tau i < pt0.T := by
  let net : MECNetwork 2 (fun _ ↦ 2) :=
    ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1 / 20, fun _ _ ↦ 1, 1, 20,
      fun _ j ↦ if j = 0 then 2 else 1, 10, fun _ _ ↦ 10, 1 / 2⟩
  let pt0 : InfiniteCloudPoint 2 (fun _ ↦ 2) := ⟨fun _ _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ 0, 1⟩
  have hv : net.IsValid := ⟨by norm_num [net], by norm_num [net], fun _ _ ↦ by norm_num [net],
    fun _ _ ↦ by norm_num [net], by norm_num [net],
    fun _ _ ↦ by simp only [net]; split_ifs <;> norm_num,
    fun _ ↦ (strictAnti_fin2 (by norm_num)).antitone,
    fun _ _ ↦ by norm_num [net], fun _ _ ↦ by norm_num [net], fun _ _ ↦ by norm_num [net],
    by norm_num [net], by norm_num [net]⟩
  have hpt0 : pt0 ∈ infiniteCloudFeasibleSet net := by
    rw [mem_infiniteCloudFeasibleSet_iff]
    exact ⟨fun _ _ ↦ by simp [tailData_apply, perspectiveThroughput_of_nonpos, pt0],
      by simp [pt0], fun _ _ ↦ by norm_num [net, pt0],
      fun _ _ ↦ by norm_num [minOffloadData_apply, net, pt0],
      fun _ _ ↦ by norm_num [net, pt0], fun _ ↦ by norm_num [pt0], fun _ _ ↦ by norm_num [pt0]⟩
  have hmin : IsMinOn (infiniteCloudObjective net) (infiniteCloudFeasibleSet net) pt0 := by
    intro pt hpt_mem; change infiniteCloudObjective net pt0 ≤ infiniteCloudObjective net pt
    have hf := (mem_infiniteCloudFeasibleSet_iff net pt).mp hpt_mem
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [one_div, Real.log_inv] at h; linarith
    have hd_nn : ∀ i j, 0 ≤ pt.d i j := fun i j ↦
      ((minOffloadData_le_iff hv).mp (hf.d_ge_min i j)).2
    have hgrp : ∀ i : Fin 2, pt.d i 0 + pt.d i 1 ≤ (1 / 5) * (pt.q i 0 + pt.q i 1) := fun i ↦ by
      have hthr := hf.throughput_ge i 0
      rw [tailData_apply, filter_fin2_zero, Fin.sum_univ_two] at hthr
      rcases eq_or_lt_of_le (hf.tau_nonneg i) with htau0 | htau_pos
      · rw [perspectiveThroughput_of_nonpos net pt.q htau0.symm.le 0] at hthr
        linarith [hf.q_nonneg i 0, hf.q_nonneg i 1]
      · rw [perspectiveThroughput_of_pos net pt.q htau_pos 0, tailSignalPower_apply,
          filter_fin2_zero, Fin.sum_univ_two] at hthr
        let u := (pt.q i 0 * 2 + pt.q i 1 * 1) / (20 * pt.tau i)
        have hu_nn : 0 ≤ u := div_nonneg (by linarith [hf.q_nonneg i 0, hf.q_nonneg i 1])
          (by linarith)
        have hlogb : Real.logb 2 (1 + u) ≤ 2 * u := by
          rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
          nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]
        have hmul := mul_le_mul_of_nonneg_left hlogb htau_pos.le
        have heq_u : (pt.q i 0 * net.channelGain i 0 + pt.q i 1 * net.channelGain i 1) /
            (net.noisePower * pt.tau i) = u := by norm_num [net, MECNetwork.noisePower_eq, u]
        have htu : pt.tau i * (2 * u) = (1 / 5) * pt.q i 0 + (1 / 10) * pt.q i 1 := by
          dsimp only [u]; field_simp [htau_pos.ne']; ring
        rw [show net.bandwidth = 1 from rfl, one_mul, heq_u] at hthr
        linarith [hf.q_nonneg i 1]
    have hT_ge : 1 - pt.T ≤ pt.d 0 0 := by
      have h := hf.d_ge_min 0 0; rw [minOffloadData_apply] at h; norm_num [net] at h; linarith
    rw [show infiniteCloudObjective net pt0 = 3 / 5 by
      rw [infiniteCloudObjective_apply, Fin.sum_univ_two]; norm_num [Fin.sum_univ_two, net, pt0]]
    rw [infiniteCloudObjective_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [net]
    linarith [hgrp 0, hgrp 1, hd_nn 0 1, hf.q_nonneg 0 0, hf.q_nonneg 0 1, hf.q_nonneg 1 0,
      hf.q_nonneg 1 1]
  exact ⟨net, pt0, hv, by norm_num [net], by norm_num [net],
    fun _ ↦ strictAnti_fin2 (by norm_num), fun _ _ ↦ by norm_num [net], hpt0, hmin,
    by rw [Fin.sum_univ_two]; norm_num [pt0]⟩

/-- Two-group, two-user valid network with `ω = 1` where group `0` actively offloads positive data
with positive transmission energy (`0 < d_{0j}, 0 < q_{0j}`) while a global minimizer satisfies
`∑_i τ_i^* = 1 / 2 < 1 = T^*`. -/
theorem lemma7_counterexample_omega_eq_one :
    ∃ (net : MECNetwork 2 (fun _ ↦ 2)) (pt1 : InfiniteCloudPoint 2 (fun _ ↦ 2)),
      net.IsValid ∧ net.omega = 1 ∧ (∀ i, StrictAnti (net.channelGain i)) ∧
      (∀ j : Fin 2, 0 < pt1.d 0 j ∧ 0 < pt1.q 0 j) ∧
      pt1 ∈ infiniteCloudFeasibleSet net ∧
      IsMinOn (infiniteCloudObjective net) (infiniteCloudFeasibleSet net) pt1 ∧
      ∑ i : Fin 2, pt1.tau i < pt1.T := by
  let net : MECNetwork 2 (fun _ ↦ 2) :=
    ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, 1, 1,
      fun _ j ↦ if j = 0 then 2 else 1, 10, fun i _ ↦ if i = 0 then 10 else 0, 1⟩
  let pt1 : InfiniteCloudPoint 2 (fun _ ↦ 2) :=
    ⟨fun i _ ↦ if i = 0 then 1 / 2 else 0, fun i ↦ if i = 0 then 1 / 2 else 0,
      fun i j ↦ if i = 0 then (if j = 0 then 2 else 3 / 2) else 0, 1⟩
  have hv : net.IsValid := ⟨by norm_num [net], by norm_num [net], fun _ _ ↦ by norm_num [net],
    fun _ _ ↦ by norm_num [net], by norm_num [net],
    fun _ _ ↦ by simp only [net]; split_ifs <;> norm_num,
    fun _ ↦ (strictAnti_fin2 (by norm_num)).antitone,
    fun _ _ ↦ by norm_num [net], fun _ _ ↦ by norm_num [net],
    fun _ _ ↦ by simp only [net]; split_ifs <;> norm_num, by norm_num [net], by norm_num [net]⟩
  have hpt1 : pt1 ∈ infiniteCloudFeasibleSet net := by
    rw [mem_infiniteCloudFeasibleSet_iff]
    refine ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_, by rw [Fin.sum_univ_two]; norm_num [pt1],
      fun _ _ ↦ by simp only [net, pt1]; split_ifs <;> norm_num,
      fun _ _ ↦ by simp only [minOffloadData_apply, net, pt1]; split_ifs <;> norm_num,
      fun _ _ ↦ by simp only [net, pt1]; split_ifs <;> norm_num,
      fun _ ↦ by simp only [pt1]; split_ifs <;> norm_num,
      fun _ _ ↦ by simp only [pt1]; split_ifs <;> norm_num⟩
    rcases i with _ | _ | i
    · have htau0 : (0 : ℝ) < pt1.tau 0 := by norm_num [pt1]
      rcases j with _ | _ | j
      · change tailData pt1.d 0 0 ≤ perspectiveThroughput net pt1.tau pt1.q 0 0
        rw [tailData_apply, filter_fin2_zero, Fin.sum_univ_two,
          perspectiveThroughput_of_pos net pt1.q htau0 0, tailSignalPower_apply, filter_fin2_zero,
          Fin.sum_univ_two, show 1 + (pt1.q 0 0 * net.channelGain 0 0 +
            pt1.q 0 1 * net.channelGain 0 1) / (net.noisePower * pt1.tau 0) = 12 by
            norm_num [net, pt1, MECNetwork.noisePower_eq]]
        have h8 : Real.logb 2 8 = 3 := by
          rw [(by norm_num : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ)), Real.logb_rpow zero_lt_two (by norm_num)]
        have hle := Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num : (8 : ℝ) ≤ 12)
        rw [h8] at hle; norm_num [net, pt1]; linarith
      · change tailData pt1.d 0 1 ≤ perspectiveThroughput net pt1.tau pt1.q 0 1
        rw [tailData_apply, filter_fin2_one, sum_singleton,
          perspectiveThroughput_of_pos net pt1.q htau0 1, tailSignalPower_apply, filter_fin2_one,
          sum_singleton, show 1 + pt1.q 0 1 * net.channelGain 0 1 /
            (net.noisePower * pt1.tau 0) = (2 : ℝ) ^ (2 : ℝ) by
            norm_num [net, pt1, MECNetwork.noisePower_eq],
          Real.logb_rpow zero_lt_two (by norm_num)]
        norm_num [net, pt1]
      · omega
    · change tailData pt1.d 1 ⟨j, hj⟩ ≤ perspectiveThroughput net pt1.tau pt1.q 1 ⟨j, hj⟩
      rw [perspectiveThroughput_of_nonpos net pt1.q (by norm_num [pt1] : pt1.tau 1 ≤ 0)]
      simp [tailData_apply, pt1]
    · omega
  have hmin : IsMinOn (infiniteCloudObjective net) (infiniteCloudFeasibleSet net) pt1 := by
    intro pt hpt_mem; change infiniteCloudObjective net pt1 ≤ infiniteCloudObjective net pt
    have hf := (mem_infiniteCloudFeasibleSet_iff net pt).mp hpt_mem
    have hq11 : pt.q 1 1 = 0 := le_antisymm
      ((hf.q_le_max 1 1).trans_eq (by simp [net])) (hf.q_nonneg 1 1)
    have hthr11 : perspectiveThroughput net pt.tau pt.q 1 1 = 0 := by
      by_cases ht1 : 0 < pt.tau 1
      · rw [perspectiveThroughput_of_pos net pt.q ht1 1, tailSignalPower_apply, filter_fin2_one,
          sum_singleton, hq11, zero_mul, zero_div, add_zero, Real.logb_one, mul_zero]
      · exact perspectiveThroughput_of_nonpos net pt.q (not_lt.mp ht1) 1
    have hd11_le : pt.d 1 1 ≤ 0 := by
      have h := hf.throughput_ge 1 1
      rwa [tailData_apply, filter_fin2_one, sum_singleton, hthr11] at h
    have hT_ge : 1 ≤ pt.T := by
      have h := hf.d_ge_min 1 1; rw [minOffloadData_apply] at h; norm_num [net] at h; linarith
    simp only [infiniteCloudObjective_def, net, pt1]; linarith
  exact ⟨net, pt1, hv, rfl, fun _ ↦ strictAnti_fin2 (by norm_num),
    fun j ↦ by fin_cases j <;> norm_num [pt1], hpt1, hmin,
    by rw [Fin.sum_univ_two]; norm_num [pt1]⟩

/-! ### Intended-Domain Multi-Group Multi-User Joint Non-Vacuity Benchmark -/

/-- Realistic two-group, four-user NOMA-MEC benchmark network with strictly decreasing within-group
channel gains, `0 < ω < 1`, and strictly positive physical parameters. -/
noncomputable def intendedBenchmarkNet : MECNetwork 2 (fun _ ↦ 2) where
  inputBits := fun _ _ ↦ 2
  cyclesPerBit := fun _ _ ↦ 1
  energyPerCycle := fun _ _ ↦ 1
  localCap := fun _ _ ↦ 2
  bandwidth := 1
  noisePSD := 1
  channelGain := fun i j ↦ if i = 0 then (if j = 0 then 4 else 2) else (if j = 0 then 2 else 1)
  cloudCap := 100
  maxPower := fun _ _ ↦ 10
  omega := 1 / 2

/-- Explicit partial-offloading feasible decision tuple for `intendedBenchmarkNet` in the original
resource allocation formulation (`0 < d_{ij} = 1 / 4 < 2 = R_{ij}`). -/
noncomputable def intendedBenchmarkOrigPt : OriginalPoint 2 (fun _ ↦ 2) where
  d := fun _ _ ↦ 1 / 4
  x := fun _ ↦ 1 / 2
  t := fun _ ↦ 1 / 2
  f := fun _ _ ↦ 4
  p := fun i _ ↦ if i = 0 then 1 / 2 else 1
  T := 1

/-- Corresponding transformed decision tuple `τ_i = x_i * t_i` for `intendedBenchmarkNet`. -/
noncomputable def intendedBenchmarkTransPt : TransformedPoint 2 (fun _ ↦ 2) :=
  toTransformedPoint intendedBenchmarkOrigPt

/-- Corresponding infinite-cloud energy-substituted decision tuple `q_{ij} = τ_i p_{ij}` for
`intendedBenchmarkNet`. -/
noncomputable def intendedBenchmarkInfPt : InfiniteCloudPoint 2 (fun _ ↦ 2) :=
  toInfiniteCloudPoint intendedBenchmarkTransPt.d intendedBenchmarkTransPt.tau
    intendedBenchmarkTransPt.p intendedBenchmarkTransPt.T

/-- Joint satisfiability of standing validity, strict NOMA channel ordering, interior tradeoff
weight `0 < ω < 1`, genuine partial offloading `0 < d_{ij} < R_{ij}` across all four users, power
budget slack for `exactNomaPower`, and simultaneous feasibility across the original, transformed
equality, and infinite-cloud formulations on `intendedBenchmarkNet`. -/
theorem intendedBenchmarkNet_joint_satisfiability :
    intendedBenchmarkNet.IsValid ∧
    0 < intendedBenchmarkNet.omega ∧ intendedBenchmarkNet.omega < 1 ∧
    (∀ i : Fin 2, StrictAnti (intendedBenchmarkNet.channelGain i)) ∧
    (∀ (i : Fin 2) (j : Fin 2),
      0 < intendedBenchmarkOrigPt.d i j ∧
      intendedBenchmarkOrigPt.d i j < intendedBenchmarkNet.inputBits i j) ∧
    (∀ (i : Fin 2) (j : Fin 2),
      exactNomaPower intendedBenchmarkNet intendedBenchmarkTransPt.d
        intendedBenchmarkTransPt.tau i j ≤ intendedBenchmarkNet.maxPower i j) ∧
    IsOriginalFeasible intendedBenchmarkNet intendedBenchmarkOrigPt ∧
    IsTransformedEqFeasible intendedBenchmarkNet intendedBenchmarkTransPt ∧
    IsInfiniteCloudFeasible intendedBenchmarkNet intendedBenchmarkInfPt := by
  have hanti : ∀ i : Fin 2, StrictAnti (intendedBenchmarkNet.channelGain i) := fun i ↦ by
    fin_cases i <;> simpa [intendedBenchmarkNet] using strictAnti_fin2 (by norm_num)
  have hv : intendedBenchmarkNet.IsValid :=
    ⟨by norm_num [intendedBenchmarkNet], by norm_num [intendedBenchmarkNet],
      fun _ _ ↦ by norm_num [intendedBenchmarkNet], fun _ _ ↦ by norm_num [intendedBenchmarkNet],
      by norm_num [intendedBenchmarkNet],
      fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [intendedBenchmarkNet],
      fun i ↦ (hanti i).antitone,
      fun _ _ ↦ by norm_num [intendedBenchmarkNet], fun _ _ ↦ by norm_num [intendedBenchmarkNet],
      fun _ _ ↦ by norm_num [intendedBenchmarkNet],
      by norm_num [intendedBenchmarkNet], by norm_num [intendedBenchmarkNet]⟩
  have horig : IsOriginalFeasible intendedBenchmarkNet intendedBenchmarkOrigPt := by
    refine ⟨fun _ _ ↦ by norm_num [localTime_apply, intendedBenchmarkNet, intendedBenchmarkOrigPt],
      fun _ _ ↦ by norm_num [offloadTime_apply, intendedBenchmarkNet, intendedBenchmarkOrigPt],
      fun _ _ hf0 ↦ by norm_num [intendedBenchmarkOrigPt] at hf0,
      fun i j ↦ ?_,
      by rw [Fin.sum_univ_two]; norm_num [intendedBenchmarkOrigPt],
      by rw [Fin.sum_univ_two]; norm_num [Fin.sum_univ_two, intendedBenchmarkNet,
        intendedBenchmarkOrigPt],
      fun i _ ↦ by fin_cases i <;> norm_num [intendedBenchmarkOrigPt],
      fun i _ ↦ by fin_cases i <;> norm_num [intendedBenchmarkNet, intendedBenchmarkOrigPt],
      fun _ _ ↦ by norm_num [intendedBenchmarkOrigPt],
      fun _ _ ↦ by norm_num [intendedBenchmarkNet, intendedBenchmarkOrigPt],
      fun _ ↦ by norm_num [intendedBenchmarkOrigPt],
      fun _ ↦ by norm_num [intendedBenchmarkOrigPt],
      fun _ _ ↦ by norm_num [intendedBenchmarkOrigPt]⟩
    fin_cases i <;> fin_cases j <;>
    · rw [dataRate_apply, shannonRate_apply, tailInterference_apply, sum_filter, Fin.sum_univ_two,
        MECNetwork.noisePower_eq]
      norm_num [intendedBenchmarkNet, intendedBenchmarkOrigPt, Real.logb_self_eq_one one_lt_two]
  have htr_eq : IsTransformedEqFeasible intendedBenchmarkNet intendedBenchmarkTransPt :=
    isTransformedEqFeasible_toTransformedPoint hv horig
  have hinf : IsInfiniteCloudFeasible intendedBenchmarkNet intendedBenchmarkInfPt :=
    isInfiniteCloudFeasible_toInfiniteCloudPoint hv
      (isInfiniteCloudTransformedFeasible_of_transformedFeasible hv (fun _ ↦ by decide)
        ((isTransformedEqFeasible_iff _ _).mp htr_eq).1)
  have hexact : ∀ (i : Fin 2) (j : Fin 2),
      exactNomaPower intendedBenchmarkNet intendedBenchmarkTransPt.d
        intendedBenchmarkTransPt.tau i j ≤ intendedBenchmarkNet.maxPower i j := by
    intro i j
    rw [exactNomaPower_apply]
    fin_cases i <;> fin_cases j <;>
    · simp only [intendedBenchmarkTransPt, toTransformedPoint_d, toTransformedPoint_tau,
        tailData_apply, sum_filter, Fin.sum_univ_two, MECNetwork.noisePower_eq,
        intendedBenchmarkNet, intendedBenchmarkOrigPt]
      norm_num
  exact ⟨hv, by norm_num [intendedBenchmarkNet], by norm_num [intendedBenchmarkNet], hanti,
    fun _ _ ↦ by norm_num [intendedBenchmarkOrigPt, intendedBenchmarkNet], hexact, horig, htr_eq,
    hinf⟩

end Papers.arxiv_1908_04689
