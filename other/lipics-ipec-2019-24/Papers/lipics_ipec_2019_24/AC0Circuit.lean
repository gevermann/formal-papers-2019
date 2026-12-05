module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Rosenthal, "Beating Treewidth for
   Average-Case Subgraph Isomorphism", lipics-ipec-2019-24, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.24. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ipec_2019_24.EdgeTree
public import Papers.lipics_ipec_2019_24.Lemma615
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2 (Part 11): Theorems 6.1 and 1.3 (`theorem_6_1`, `theorem_1_3`)

This module completes Section 6 of Rosenthal (IPEC 2019), proving the average-case AC⁰ circuit
upper bounds:

- `exists_unionSeq_treeRand`: strong induction along any union sequence `S` for `G`, combining
  `edgeTreeRand`, `lemma_6_14`, and `lemma_6_15` to build a constant-depth randomized AC⁰ circuit
  computing `T(H, π)` for every `H ∈ S` with wire count `Õ(n^{seqCost Δ S + 2})` and failure
  probability `Õ(n^{seqCost Δ S + 2}) · (1/2)^{rLog n}` on every good host graph `X`.
- `yao_principle`: finite Yao's minimax/averaging step fixing the randomness of a randomized AC⁰
  circuit against `thresholdRandomGraph G Δ n hn`.
- `theorem_6_1`: for any finite graph `G` admitting a union sequence, any threshold weighting
  `Δ : ThresholdWeighting G`, any `ε > 0`, and any `s : ℕ`, there exist a depth bound `d`
  (independent of `n`) and `N₀ ≥ 2` such that for all `n ≥ N₀`, there is a deterministic AC⁰
  circuit `C` of depth `≤ d` and wire count `≤ n^{κ_Δ(G) + 2 + ε}` solving
  `G-SUB(X_{Δ, n})` with error probability at most `n^{-s}`.
- `theorem_1_3` and `theorem_1_3_of_no_isolated`: Theorem 1.3 with absolute constant `c = 3`
  (independent of `G` and `Δ`), achieving wire count `≤ n^{κ(G) + 3}` and error probability
  `≤ n^{-s}` for every `s : ℕ` and all sufficiently large `n`.
-/

open SimpleGraph
open Cslib.Circuits
open Cslib.Circuits.Boolean
open scoped BigOperators

namespace Papers.lipics_ipec_2019_24

public section

/-! ### Part 1: Elementary Polylogarithmic Asymptotic Bounds -/

section PolylogBounds

/-- For any `C ≥ 0`, `k : ℕ`, and `ε > 0`, `C · (log n)^k ≤ n^ε` for all sufficiently large `n`. -/
lemma log_pow_eventually_le_rpow (C : ℝ) (hC : 0 ≤ C) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      C * (Real.log (n : ℝ)) ^ k ≤ (n : ℝ) ^ ε := by
  let α : ℝ := ε / (2 * ((k : ℝ) + 1))
  have hα_pos : 0 < α := by positivity
  let K : ℝ := C * (1 / α) ^ k + 1
  have hK_pos : 0 < K := by positivity
  let N₀ : ℕ := max 2 (Nat.ceil (K ^ (2 / ε)))
  refine ⟨N₀, le_max_left _ _, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlog_le : Real.log (n : ℝ) ≤ (1 / α) * (n : ℝ) ^ α := by
    have h1 : Real.log ((n : ℝ) ^ α) ≤ (n : ℝ) ^ α - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos α)
    have h2 : Real.log ((n : ℝ) ^ α) = α * Real.log (n : ℝ) := Real.log_rpow hn_pos α
    have h3 : α * Real.log (n : ℝ) ≤ (n : ℝ) ^ α := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 / α by positivity)
    have h5 : (1 / α) * (α * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
      field_simp [hα_pos.ne']
    linarith
  have hpow_le : (Real.log (n : ℝ)) ^ k ≤ (1 / α) ^ k * (n : ℝ) ^ (ε / 2) := by
    have h1 : (Real.log (n : ℝ)) ^ k ≤ ((1 / α) * (n : ℝ) ^ α) ^ k :=
      pow_le_pow_left₀ hlog_nn hlog_le k
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ α) k, ← Real.rpow_mul hn_pos.le] at h1
    have hexp : α * (k : ℝ) ≤ ε / 2 := by
      dsimp only [α]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
      calc ε / (2 * ((k : ℝ) + 1)) * (k : ℝ)
          = (ε / 2) * ((k : ℝ) / ((k : ℝ) + 1)) := by field_simp [hk1.ne']
        _ ≤ (ε / 2) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hk1).mpr hk_le) (by positivity)
        _ = ε / 2 := by ring
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 hexp) (by positivity))
  have hK_le : K ≤ (n : ℝ) ^ (ε / 2) := by
    have hceil : K ^ (2 / ε) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hK_pos.le _) hceil (show 0 ≤ ε / 2 by positivity)
    rw [← Real.rpow_mul hK_pos.le] at h1
    have h2 : (2 / ε) * (ε / 2) = 1 := by field_simp [hε.ne']
    rw [h2, Real.rpow_one] at h1
    exact h1
  calc C * (Real.log (n : ℝ)) ^ k
      ≤ C * ((1 / α) ^ k * (n : ℝ) ^ (ε / 2)) := mul_le_mul_of_nonneg_left hpow_le hC
    _ = (C * (1 / α) ^ k) * (n : ℝ) ^ (ε / 2) := by ring
    _ ≤ K * (n : ℝ) ^ (ε / 2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn_pos.le _)
        dsimp only [K]; linarith
    _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) :=
        mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ ε := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring

/-- For `n ≥ max 2 ⌈exp 1⌉₊`, `1 ≤ log n`. -/
lemma one_le_log_of_ge_exp {n : ℕ} (hn : max 2 (Nat.ceil (Real.exp 1)) ≤ n) :
    (1 : ℝ) ≤ Real.log (n : ℝ) := by
  have hexp : Real.exp 1 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) hexp

/-- For `n ≥ max 2 ⌈exp 1⌉₊`, `rLog n ≤ 3 · (log n)^2`. -/
lemma rLog_le_three_log_sq {n : ℕ} (hn : max 2 (Nat.ceil (Real.exp 1)) ≤ n) :
    (rLog n : ℝ) ≤ 3 * (Real.log (n : ℝ)) ^ 2 := by
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_ge_exp hn
  have hsq1 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := one_le_pow₀ hlog1
  rw [rLog_def]
  have hceil : (Nat.ceil ((Real.log (n : ℝ)) ^ 2) : ℝ) < (Real.log (n : ℝ)) ^ 2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  push_cast
  linarith

/-- For `n ≥ max 2 ⌈exp 1⌉₊`, `vertWordBits n + 1 ≤ (1 / log 2 + 2) · log n`. -/
lemma vertWordBits_add_one_le_log {n : ℕ} (hn : max 2 (Nat.ceil (Real.exp 1)) ≤ n) :
    ((vertWordBits n + 1 : ℕ) : ℝ) ≤ (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_ge_exp hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hk : vertWordBits n = 0
  · rw [hk]; push_cast
    have hpos : (0 : ℝ) ≤ 1 / Real.log 2 := by positivity
    nlinarith
  · have hk1 : 1 ≤ vertWordBits n := Nat.pos_of_ne_zero hk
    have hpow_le : 2 ^ (vertWordBits n - 1) ≤ n := by
      have hnot : ¬ (n + 1 ≤ 2 ^ (vertWordBits n - 1)) := by
        intro hle
        have hclog := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hle
        change vertWordBits n ≤ vertWordBits n - 1 at hclog
        omega
      omega
    have hpowR : (2 : ℝ) ^ (vertWordBits n - 1) ≤ (n : ℝ) := by exact_mod_cast hpow_le
    have hlog_pow : ((vertWordBits n - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hpowR
      rwa [Real.log_pow] at h1
    have hdiv : ((vertWordBits n - 1 : ℕ) : ℝ) ≤ (1 / Real.log 2) * Real.log (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hlog_pow (show 0 ≤ 1 / Real.log 2 by positivity)
      have hring : (1 / Real.log 2) * (((vertWordBits n - 1 : ℕ) : ℝ) * Real.log 2) =
          ((vertWordBits n - 1 : ℕ) : ℝ) := by field_simp [hlog2.ne']
      linarith
    have hcast : ((vertWordBits n + 1 : ℕ) : ℝ) = ((vertWordBits n - 1 : ℕ) : ℝ) + 2 := by
      have : vertWordBits n + 1 = (vertWordBits n - 1) + 2 := by omega
      exact_mod_cast this
    rw [hcast]
    linarith

/-- For any `C ≥ 0`, `k : ℕ`, `M : ℝ`, and `s : ℕ`,
`C · (log n)^k · n^M · (1/2)^{rLog n} ≤ n^{-s}` for all sufficiently large `n`. -/
lemma polylog_rpow_half_rLog_eventually_le (C : ℝ) (hC : 0 ≤ C) (k : ℕ)
    (M : ℝ) (s : ℕ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      C * (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ M * (1 / 2 : ℝ) ^ (rLog n) ≤
        (n : ℝ) ^ (-(s : ℝ)) := by
  obtain ⟨N₁, hN₁2, hN₁⟩ := log_pow_eventually_le_rpow C hC k 1 zero_lt_one
  let m : ℕ := Nat.ceil (M + 1)
  obtain ⟨N₂, hN₂2, hN₂⟩ := half_pow_rLog_eventually_le 1 zero_le_one (s + m)
  refine ⟨max N₁ N₂, le_trans hN₁2 (le_max_left _ _), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans hN₁2 (le_trans (le_max_left _ _) hn)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h1 : C * (Real.log (n : ℝ)) ^ k ≤ (n : ℝ) ^ (1 : ℝ) :=
    hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 : (1 / 2 : ℝ) ^ (rLog n) ≤ (n : ℝ) ^ (-((s + m : ℕ) : ℝ)) := by
    simpa using hN₂ n (le_trans (le_max_right _ _) hn)
  have hMm : M + 1 ≤ (m : ℝ) := Nat.le_ceil (M + 1)
  calc C * (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ M * (1 / 2 : ℝ) ^ (rLog n)
      ≤ ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ M) * (n : ℝ) ^ (-((s + m : ℕ) : ℝ)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (by positivity)
          (by positivity)
    _ = (n : ℝ) ^ (1 + M) * (n : ℝ) ^ (-((s + m : ℕ) : ℝ)) := by rw [← Real.rpow_add hn_pos]
    _ ≤ (n : ℝ) ^ (m : ℝ) * (n : ℝ) ^ (-((s + m : ℕ) : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    _ = (n : ℝ) ^ (-(s : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; push_cast; ring

end PolylogBounds

/-! ### Part 2: Finite Yao Averaging Principle -/

section YaoPrinciple

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma pmf_toReal_sum_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have hsum : (∑ a : α, p a) = 1 := by
    have hts := p.tsum_coe
    rwa [tsum_fintype] at hts
  have hne : ∀ a ∈ (Finset.univ : Finset α), p a ≠ ⊤ := fun a _ => p.apply_ne_top a
  rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

/-- **Yao's averaging principle** on the finite product distribution `thresholdRandomGraph G Δ n`:
if `X` is `good` except with probability `≤ ε₁`, and a randomized AC⁰ circuit `R` computes
`target X` with failure probability `≤ ε₂` on every `good` host graph `X`, then there exists a
fixed deterministic realization `ω : R.Ω` whose error probability over `X ~ X_{Δ, n}` is at most
`ε₁ + ε₂`. -/
theorem yao_principle {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n)
    (R : RandAC0 (Fintype.card (EdgeSlot G Δ n)) 1)
    (good : HostGraph G Δ n → Prop) (target : HostGraph G Δ n → Bool)
    {ε₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (hbad : ∑ X ∈ @Finset.filter (HostGraph G Δ n) (fun X => ¬ good X)
        (Classical.decPred _) Finset.univ,
        (thresholdRandomGraph G Δ n hn X).toReal ≤ ε₁)
    (hR : ∀ X, good X →
        R.failProb (encodeHostGraph Δ n X) (fun out => out 0 = target X) ≤ ε₂) :
    ∃ ω : R.Ω,
      ∑ X ∈ @Finset.filter (HostGraph G Δ n)
          (fun X => ac0Eval (R.circ ω) (encodeHostGraph Δ n X) 0 ≠ target X)
          (Classical.decPred _) Finset.univ,
        (thresholdRandomGraph G Δ n hn X).toReal ≤ ε₁ + ε₂ := by
  classical
  let μX := thresholdRandomGraph G Δ n hn
  let err (ω : R.Ω) : ℝ :=
    ∑ X : HostGraph G Δ n,
      if ac0Eval (R.circ ω) (encodeHostGraph Δ n X) 0 = target X then (0 : ℝ) else (μX X).toReal
  have herr_eq : ∀ ω,
      err ω = ∑ X ∈ @Finset.filter (HostGraph G Δ n)
          (fun X => ac0Eval (R.circ ω) (encodeHostGraph Δ n X) 0 ≠ target X)
          (Classical.decPred _) Finset.univ,
        (μX X).toReal := fun ω => by
    dsimp only [err]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun X _ => ?_
    split_ifs <;> simp_all
  have havg_eq : ∑ ω : R.Ω, (R.μ ω).toReal * err ω =
      ∑ X : HostGraph G Δ n,
        (μX X).toReal * R.failProb (encodeHostGraph Δ n X) (fun out => out 0 = target X) := by
    calc ∑ ω : R.Ω, (R.μ ω).toReal * err ω
        = ∑ ω : R.Ω, ∑ X : HostGraph G Δ n,
            (R.μ ω).toReal *
              (if ac0Eval (R.circ ω) (encodeHostGraph Δ n X) 0 = target X then (0 : ℝ)
               else (μX X).toReal) := by
          refine Finset.sum_congr rfl fun ω _ => Finset.mul_sum _ _ _
      _ = ∑ X : HostGraph G Δ n, ∑ ω : R.Ω,
            (R.μ ω).toReal *
              (if ac0Eval (R.circ ω) (encodeHostGraph Δ n X) 0 = target X then (0 : ℝ)
               else (μX X).toReal) := Finset.sum_comm
      _ = ∑ X : HostGraph G Δ n,
            (μX X).toReal * R.failProb (encodeHostGraph Δ n X) (fun out => out 0 = target X) := by
          refine Finset.sum_congr rfl fun X _ => ?_
          rw [RandAC0.failProb_eq]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          split_ifs <;> ring
  have hfp_le_one : ∀ X,
      R.failProb (encodeHostGraph Δ n X) (fun out => out 0 = target X) ≤ 1 := fun X => by
    rw [RandAC0.failProb_eq]
    refine (Finset.sum_le_sum fun ω _ => ?_).trans (le_of_eq (pmf_toReal_sum_eq_one R.μ))
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have hbad' : ∑ X ∈ Finset.univ.filter (fun X => ¬ good X), (μX X).toReal ≤ ε₁ := by
    refine le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) hbad
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have havg_le : ∑ ω : R.Ω, (R.μ ω).toReal * err ω ≤ ε₁ + ε₂ := by
    rw [havg_eq]
    calc ∑ X : HostGraph G Δ n,
          (μX X).toReal * R.failProb (encodeHostGraph Δ n X) (fun out => out 0 = target X)
        = (∑ X ∈ Finset.univ.filter (fun X => good X),
            (μX X).toReal * R.failProb (encodeHostGraph Δ n X) (fun out => out 0 = target X)) +
          (∑ X ∈ Finset.univ.filter (fun X => ¬ good X),
            (μX X).toReal * R.failProb (encodeHostGraph Δ n X) (fun out => out 0 = target X)) := by
          exact (Finset.sum_filter_add_sum_filter_not Finset.univ good _).symm
      _ ≤ (∑ X ∈ Finset.univ.filter (fun X => good X), (μX X).toReal * ε₂) +
          (∑ X ∈ Finset.univ.filter (fun X => ¬ good X), (μX X).toReal) := by
          refine add_le_add (Finset.sum_le_sum fun X hX => ?_) (Finset.sum_le_sum fun X _ => ?_)
          · exact mul_le_mul_of_nonneg_left (hR X (Finset.mem_filter.mp hX).2)
              ENNReal.toReal_nonneg
          · have := mul_le_mul_of_nonneg_left (hfp_le_one X)
              (ENNReal.toReal_nonneg (a := μX X))
            linarith
      _ ≤ (∑ X : HostGraph G Δ n, (μX X).toReal) * ε₂ + ε₁ := by
          rw [← Finset.sum_mul]
          refine add_le_add (mul_le_mul_of_nonneg_right ?_ hε₂) hbad'
          exact Finset.sum_le_univ_sum_of_nonneg fun X => ENNReal.toReal_nonneg
      _ = ε₁ + ε₂ := by rw [pmf_toReal_sum_eq_one μX]; ring
  by_contra hall
  push Not at hall
  have hlt : ∀ ω : R.Ω, ε₁ + ε₂ < err ω := fun ω => by
    have h := hall ω
    rwa [← herr_eq ω] at h
  have hsum_R : ∑ ω : R.Ω, (R.μ ω).toReal = 1 := pmf_toReal_sum_eq_one R.μ
  have hex_pos : ∃ ω₀ : R.Ω, 0 < (R.μ ω₀).toReal := by
    by_contra h0
    push Not at h0
    have hzero : ∑ ω : R.Ω, (R.μ ω).toReal = 0 :=
      Finset.sum_eq_zero fun ω _ => le_antisymm (h0 ω) ENNReal.toReal_nonneg
    linarith
  obtain ⟨ω₀, hω₀⟩ := hex_pos
  have hstrict : ∑ ω : R.Ω, (R.μ ω).toReal * (ε₁ + ε₂) < ∑ ω : R.Ω, (R.μ ω).toReal * err ω := by
    refine Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (hlt ω).le ENNReal.toReal_nonneg)
      ⟨ω₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hlt ω₀) hω₀⟩
  rw [← Finset.sum_mul, hsum_R, one_mul] at hstrict
  linarith

end YaoPrinciple

/-! ### Part 3: Recursive Union-Sequence Tree Circuit Construction -/

section UnionSeqCircuit

private lemma exists_isVertOrdering {V : Type*} [Finite V] {G : SimpleGraph V} (H : G.Subgraph) :
    ∃ π : List V, IsVertOrdering H π := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact ⟨(subgraphVertsFinset H).toList, Finset.nodup_toList _, fun v => by
    simp [mem_subgraphVertsFinset]⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma comp_wireCount_real_le' {n m k : ℕ} (R₂ : RandAC0 m k) (R₁ : RandAC0 n m)
    {W₁ W₂ : ℝ} (h1 : ∀ ω, (wireCount (R₁.circ ω) : ℝ) ≤ W₁)
    (h2 : ∀ ω, (wireCount (R₂.circ ω) : ℝ) ≤ W₂) (ω : (R₂.comp R₁).Ω) :
    (wireCount ((R₂.comp R₁).circ ω) : ℝ) ≤ W₁ + W₂ := by
  have hcw : wireCount ((R₂.comp R₁).circ ω) =
      wireCount (R₁.circ ω.1) + wireCount (R₂.circ ω.2) := wireCount_comp _ _
  rw [hcw, Nat.cast_add]; linarith [h1 ω.1, h2 ω.2]

private lemma pair_wireCount_real_le {n m₁ m₂ : ℕ} (R₁ : RandAC0 n m₁) (R₂ : RandAC0 n m₂)
    {W₁ W₂ : ℝ} (h1 : ∀ ω, (wireCount (R₁.circ ω) : ℝ) ≤ W₁)
    (h2 : ∀ ω, (wireCount (R₂.circ ω) : ℝ) ≤ W₂) (ω : (R₁.pair R₂).Ω) :
    (wireCount ((R₁.pair R₂).circ ω) : ℝ) ≤ W₁ + W₂ := by
  have hpw : wireCount ((R₁.pair R₂).circ ω) =
      wireCount (R₁.circ ω.1) + wireCount (R₂.circ ω.2) := wireCount_append _ _
  rw [hpw, Nat.cast_add]; linarith [h1 ω.1, h2 ω.2]

private lemma failProb_cast_subgraph
    {G : SimpleGraph V} [DecidableRel G.Adj] (Δ : ThresholdWeighting G) (n : ℕ)
    {H₁ H₂ : G.Subgraph} (hH : H₁ = H₂) (π : List V)
    {mIn : ℕ} (R₁ : RandAC0 mIn (treeBits (vertWordBits n) (treeShape Δ n H₁ π)))
    (x : Fin mIn → Bool) (X : HostGraph G Δ n) :
    (R₁.cast rfl (by rw [hH])).failProb x (ValidTree X H₂ π) =
      R₁.failProb x (ValidTree X H₁ π) := by
  subst hH
  rw [RandAC0.cast_failProb]
  simp only [RandAC0.failProb_eq]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hev : ac0Eval (castCircuit rfl rfl (R₁.circ ω)) x = ac0Eval (R₁.circ ω) x := by
    funext idx; rw [eval_castCircuit]; rfl
  rw [hev]

private def TreeRandSpec {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (S : List G.Subgraph) (i : ℕ) (hi : i < S.length)
    (π : List V) : Prop :=
  let w := vertWordBits n
  let P := 16 * goodBound G n * ((rLog n : ℝ) ^ 2)
  let cV := Fintype.card V
  let K := seqCost Δ S
  ∃ R : RandAC0 (Fintype.card (EdgeSlot G Δ n)) (treeBits w (treeShape Δ n S[i] π)),
    (∀ ω, (R.circ ω).depth ≤ (i + 1) * (32 * cV ^ 2 + 20 * cV + 20)) ∧
    (∀ ω, (wireCount (R.circ ω) : ℝ) ≤
      (3 : ℝ) ^ i * ((100000 * (cV + 1) ^ 3 : ℕ) : ℝ) * ((w + 1 : ℕ) : ℝ) *
        P ^ (cV + 3) * ((rLog n : ℝ) ^ 5) * (n : ℝ) ^ (K + 2)) ∧
    (∀ (X : HostGraph G Δ n), IsGoodGraph Δ n (goodBound G n) X →
      R.failProb (encodeHostGraph Δ n X) (ValidTree X S[i] π) ≤
        (3 : ℝ) ^ i * ((500 * (cV + 1) ^ 2 : ℕ) : ℝ) *
          P ^ (cV + 2) * (n : ℝ) ^ (K + 2) * (1 / 2 : ℝ) ^ (rLog n))

private lemma unionSeq_treeRand_base
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n)
    {S : List G.Subgraph} (i : ℕ) (hi : i < S.length) (π : List V)
    (hπ : IsVertOrdering S[i] π) {u v : V} (huv : G.Adj u v)
    (hEq : S[i] = singleEdgeSubgraph G huv) :
    TreeRandSpec Δ n S i hi π := by
  classical
  unfold TreeRandSpec
  intro w P cV K
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr1 : (1 : ℝ) ≤ (rLog n : ℝ) := by exact_mod_cast one_le_rLog n
  have hgb1 : (1 : ℝ) ≤ goodBound G n := goodBound_ge_one G n
  have hP1 : (1 : ℝ) ≤ P := by dsimp only [P]; nlinarith [one_le_pow₀ hr1 (n := 2)]
  have hK_nn : 0 ≤ K := seqCost_nonneg Δ S
  have h3i_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ i := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
  have hcard2 : 2 ≤ cV := by
    have hsub : ({u, v} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have h1 : ({u, v} : Finset V).card = 2 := Finset.card_pair huv.ne
    have h2 := Finset.card_le_card hsub
    simpa [cV, h1] using h2
  let He := singleEdgeSubgraph G huv
  have hπ0 : IsVertOrdering He [u, v] := ⟨by simp [huv.ne], fun z => by simp [He]⟩
  have hπe : IsVertOrdering He π := by dsimp only [He]; rw [← hEq]; exact hπ
  have hΔe_le : Δ.delta He ≤ K := by
    dsimp only [He]; rw [← hEq]; exact delta_le_seqCost Δ (List.getElem_mem hi)
  obtain ⟨Rre, hDre, hWre, hEre⟩ := lemma_6_14 Δ n hn hπ0 hπe
  let R0 := edgeTreeRand Δ n huv
  let R1 := Rre.comp R0
  have hbits : treeBits w (treeShape Δ n He π) = treeBits w (treeShape Δ n S[i] π) := by
    rw [hEq]
  let R := R1.cast rfl hbits
  have hgb_le_P : goodBound G n ≤ P := by
    dsimp only [P]; nlinarith [one_le_pow₀ hr1 (n := 2)]
  have hgb2_le_P2 : (goodBound G n) ^ 2 ≤ P ^ 2 :=
    pow_le_pow_left₀ (by linarith) hgb_le_P 2
  have hP5_le : P ^ 5 ≤ P ^ (cV + 3) := pow_le_pow_right₀ hP1 (by omega)
  have hP2_le_cV3 : P ^ 2 ≤ P ^ (cV + 3) := pow_le_pow_right₀ hP1 (by omega)
  have hP4_le : P ^ 4 ≤ P ^ (cV + 2) := pow_le_pow_right₀ hP1 (by omega)
  have hP2_le_cV2 : P ^ 2 ≤ P ^ (cV + 2) := pow_le_pow_right₀ hP1 (by omega)
  have hr3_le_5 : (rLog n : ℝ) ^ 3 ≤ (rLog n : ℝ) ^ 5 := pow_le_pow_right₀ hr1 (by omega)
  have hcV3 : (220000 : ℝ) ≤ ((100000 * (cV + 1) ^ 3 : ℕ) : ℝ) := by
    have h1 : 27 ≤ (cV + 1) ^ 3 := Nat.pow_le_pow_left (by omega : 3 ≤ cV + 1) 3
    exact_mod_cast (by omega : 220000 ≤ 100000 * (cV + 1) ^ 3)
  have hcV2 : (520 : ℝ) ≤ ((500 * (cV + 1) ^ 2 : ℕ) : ℝ) := by
    have h1 : 9 ≤ (cV + 1) ^ 2 := Nat.pow_le_pow_left (by omega : 3 ≤ cV + 1) 2
    exact_mod_cast (by omega : 520 ≤ 500 * (cV + 1) ^ 2)
  refine ⟨R, fun ω => ?_, fun ω => ?_, fun X hGood => ?_⟩
  · dsimp only [R]; rw [RandAC0.cast_circ, depth_castCircuit]
    have hc := RandAC0.comp_depth_le Rre R0 (edgeTreeRand_depth_le Δ n huv) hDre ω
    have h2 : 14 + 16 * ([u, v] : List V).length ^ 2 ≤ 32 * cV ^ 2 + 20 * cV + 20 := by
      simp only [List.length_cons, List.length_nil]
      nlinarith
    exact hc.trans (h2.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos i)))
  · dsimp only [R]; rw [RandAC0.cast_circ, wireCount_castCircuit]
    have hW0 : ∀ ω₀, (wireCount (R0.circ ω₀) : ℝ) ≤
        100000 * ((w + 1 : ℕ) : ℝ) * P ^ (cV + 3) * ((rLog n : ℝ) ^ 5) * (n : ℝ) ^ (K + 2) :=
      fun ω₀ => by
        calc (wireCount (R0.circ ω₀) : ℝ)
            ≤ 100000 * (goodBound G n) ^ 2 * ((rLog n : ℝ) ^ 5) * ((w + 1 : ℕ) : ℝ) *
                (n : ℝ) ^ (Δ.delta He + 2) := edgeTreeRand_wireCount_le Δ n hn huv ω₀
          _ = 100000 * ((w + 1 : ℕ) : ℝ) * (goodBound G n) ^ 2 * ((rLog n : ℝ) ^ 5) *
                (n : ℝ) ^ (Δ.delta He + 2) := by ring
          _ ≤ 100000 * ((w + 1 : ℕ) : ℝ) * P ^ 2 * ((rLog n : ℝ) ^ 5) *
                (n : ℝ) ^ (K + 2) := by gcongr
          _ ≤ 100000 * ((w + 1 : ℕ) : ℝ) * P ^ (cV + 3) * ((rLog n : ℝ) ^ 5) *
                (n : ℝ) ^ (K + 2) := by gcongr
    have hW1 : ∀ ω₁, (wireCount (Rre.circ ω₁) : ℝ) ≤
        120000 * ((w + 1 : ℕ) : ℝ) * P ^ (cV + 3) * ((rLog n : ℝ) ^ 5) * (n : ℝ) ^ (K + 2) :=
      fun ω₁ => by
        have h := hWre ω₁
        simp only [List.length_cons, List.length_nil] at h
        calc (wireCount (Rre.circ ω₁) : ℝ)
            ≤ ((2 ^ 2 : ℕ) : ℝ) * (10000 * ((w + 1 : ℕ) : ℝ) * ((2 + 1 : ℕ) : ℝ) *
                P ^ (2 + 3) * ((rLog n : ℝ) ^ 3) * (n : ℝ) ^ (Δ.delta He + 2)) := h
          _ = 120000 * ((w + 1 : ℕ) : ℝ) * P ^ 5 * ((rLog n : ℝ) ^ 3) *
                (n : ℝ) ^ (Δ.delta He + 2) := by push_cast; ring
          _ ≤ 120000 * ((w + 1 : ℕ) : ℝ) * P ^ (cV + 3) * ((rLog n : ℝ) ^ 5) *
                (n : ℝ) ^ (K + 2) := by gcongr
    have hc := comp_wireCount_real_le' Rre R0 hW0 hW1 ω
    have hbase_nn : (0 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) * P ^ (cV + 3) * ((rLog n : ℝ) ^ 5) *
        (n : ℝ) ^ (K + 2) := by positivity
    have hcoeff : (220000 : ℝ) ≤ (3 : ℝ) ^ i * ((100000 * (cV + 1) ^ 3 : ℕ) : ℝ) := by
      nlinarith [h3i_ge1, hcV3]
    calc (wireCount (R1.circ ω) : ℝ)
        ≤ 220000 * (((w + 1 : ℕ) : ℝ) * P ^ (cV + 3) * ((rLog n : ℝ) ^ 5) *
            (n : ℝ) ^ (K + 2)) := by linarith
      _ ≤ ((3 : ℝ) ^ i * ((100000 * (cV + 1) ^ 3 : ℕ) : ℝ)) *
            (((w + 1 : ℕ) : ℝ) * P ^ (cV + 3) * ((rLog n : ℝ) ^ 5) * (n : ℝ) ^ (K + 2)) :=
          mul_le_mul_of_nonneg_right hcoeff hbase_nn
      _ = _ := by ring
  · have hcast : R.failProb (encodeHostGraph Δ n X) (ValidTree X S[i] π) =
        R1.failProb (encodeHostGraph Δ n X) (ValidTree X He π) :=
      failProb_cast_subgraph Δ n hEq.symm π R1 (encodeHostGraph Δ n X) X
    rw [hcast]
    have hE0 : R0.failProb (encodeHostGraph Δ n X) (ValidTree X He [u, v]) ≤
        120 * P ^ (cV + 2) * (n : ℝ) ^ (K + 2) * (1 / 2 : ℝ) ^ (rLog n) := by
      have hgb_r : (goodBound G n) ^ 2 * ((rLog n : ℝ) ^ 2) ≤ P ^ 2 := by
        have hr2 : (1 : ℝ) ≤ (rLog n : ℝ) ^ 2 := one_le_pow₀ hr1
        have h1 : (goodBound G n) ^ 2 * ((rLog n : ℝ) ^ 2) ≤
            (goodBound G n) ^ 2 * ((rLog n : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        have hP2 : P ^ 2 = 256 * (goodBound G n) ^ 2 * ((rLog n : ℝ) ^ 4) := by
          dsimp only [P]; ring
        linarith [show (0 : ℝ) ≤ (goodBound G n) ^ 2 * ((rLog n : ℝ) ^ 4) by positivity]
      have hn2_le : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (K + 2) := by
        rw [← Real.rpow_natCast (n : ℝ) 2]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
      calc R0.failProb (encodeHostGraph Δ n X) (ValidTree X He [u, v])
          ≤ 120 * (goodBound G n) ^ 2 * ((rLog n : ℝ) ^ 2) * (n : ℝ) ^ 2 *
              (1 / 2 : ℝ) ^ (rLog n) := edgeTreeRand_failProb_le Δ n hn huv X hGood
        _ = 120 * ((goodBound G n) ^ 2 * ((rLog n : ℝ) ^ 2)) * (n : ℝ) ^ 2 *
              (1 / 2 : ℝ) ^ (rLog n) := by ring
        _ ≤ 120 * P ^ 2 * (n : ℝ) ^ (K + 2) * (1 / 2 : ℝ) ^ (rLog n) := by gcongr
        _ ≤ 120 * P ^ (cV + 2) * (n : ℝ) ^ (K + 2) * (1 / 2 : ℝ) ^ (rLog n) := by gcongr
    have hE1 : ∀ t, ValidTree X He [u, v] t →
        Rre.failProb t (ValidTree X He π) ≤
          400 * P ^ (cV + 2) * (n : ℝ) ^ (K + 2) * (1 / 2 : ℝ) ^ (rLog n) := fun t ht => by
      have h := hEre X hGood t ht
      simp only [List.length_cons, List.length_nil] at h
      calc Rre.failProb t (ValidTree X He π)
          ≤ ((2 ^ 2 : ℕ) : ℝ) * (100 * P ^ (2 + 2) * (n : ℝ) ^ (Δ.delta He + 2) *
              (1 / 2 : ℝ) ^ (rLog n)) := h
        _ = 400 * P ^ 4 * (n : ℝ) ^ (Δ.delta He + 2) * (1 / 2 : ℝ) ^ (rLog n) := by
            push_cast; ring
        _ ≤ 400 * P ^ (cV + 2) * (n : ℝ) ^ (K + 2) * (1 / 2 : ℝ) ^ (rLog n) := by gcongr
    have hc := RandAC0.comp_failProb_le Rre R0 (encodeHostGraph Δ n X)
      (ValidTree X He [u, v]) (ValidTree X He π) (by positivity) hE0 hE1
    have hbase_nn : (0 : ℝ) ≤ P ^ (cV + 2) * (n : ℝ) ^ (K + 2) * (1 / 2 : ℝ) ^ (rLog n) := by
      positivity
    have hcoeff : (520 : ℝ) ≤ (3 : ℝ) ^ i * ((500 * (cV + 1) ^ 2 : ℕ) : ℝ) := by
      nlinarith [h3i_ge1, hcV2]
    calc R1.failProb (encodeHostGraph Δ n X) (ValidTree X He π)
        ≤ 520 * (P ^ (cV + 2) * (n : ℝ) ^ (K + 2) * (1 / 2 : ℝ) ^ (rLog n)) := by linarith
      _ ≤ ((3 : ℝ) ^ i * ((500 * (cV + 1) ^ 2 : ℕ) : ℝ)) *
            (P ^ (cV + 2) * (n : ℝ) ^ (K + 2) * (1 / 2 : ℝ) ^ (rLog n)) :=
          mul_le_mul_of_nonneg_right hcoeff hbase_nn
      _ = _ := by ring

private lemma unionSeq_treeRand_step_failProb
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n)
    {S : List G.Subgraph} (i : ℕ) (hi : i < S.length) (π : List V)
    {j₁ j₂ : Fin S.length} (hj₁ : j₁.val < i) (hj₂ : j₂.val < i)
    (hEq : S[i] = S[j₁.val] ⊔ S[j₂.val]) {π₁ π₂ : List V}
    (R₁ : RandAC0 (Fintype.card (EdgeSlot G Δ n))
      (treeBits (vertWordBits n) (treeShape Δ n S[j₁.val] π₁)))
    (R₂ : RandAC0 (Fintype.card (EdgeSlot G Δ n))
      (treeBits (vertWordBits n) (treeShape Δ n S[j₂.val] π₂)))
    (Ru : RandAC0
      (treeBits (vertWordBits n) (treeShape Δ n S[j₁.val] π₁) +
        treeBits (vertWordBits n) (treeShape Δ n S[j₂.val] π₂))
      (treeBits (vertWordBits n) (treeShape Δ n (S[j₁.val] ⊔ S[j₂.val]) π)))
    (hE₁ : ∀ (X : HostGraph G Δ n), IsGoodGraph Δ n (goodBound G n) X →
      R₁.failProb (encodeHostGraph Δ n X) (ValidTree X S[j₁.val] π₁) ≤
        (3 : ℝ) ^ j₁.val * ((500 * (Fintype.card V + 1) ^ 2 : ℕ) : ℝ) *
          (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ (Fintype.card V + 2) *
          (n : ℝ) ^ (seqCost Δ S + 2) * (1 / 2 : ℝ) ^ (rLog n))
    (hE₂ : ∀ (X : HostGraph G Δ n), IsGoodGraph Δ n (goodBound G n) X →
      R₂.failProb (encodeHostGraph Δ n X) (ValidTree X S[j₂.val] π₂) ≤
        (3 : ℝ) ^ j₂.val * ((500 * (Fintype.card V + 1) ^ 2 : ℕ) : ℝ) *
          (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ (Fintype.card V + 2) *
          (n : ℝ) ^ (seqCost Δ S + 2) * (1 / 2 : ℝ) ^ (rLog n))
    (hEu : ∀ (X : HostGraph G Δ n), IsGoodGraph Δ n (goodBound G n) X →
      ∀ u, ValidTree X S[j₁.val] π₁ (pairFst u) → ValidTree X S[j₂.val] π₂ (pairSnd u) →
        Ru.failProb u (ValidTree X (S[j₁.val] ⊔ S[j₂.val]) π) ≤
          ((400 * (Fintype.card V + 1) ^ 2 : ℕ) : ℝ) *
            (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ (Fintype.card V + 2) *
            (n : ℝ) ^ (max (max (Δ.delta S[j₁.val]) (Δ.delta S[j₂.val]))
              (Δ.delta (S[j₁.val] ⊔ S[j₂.val])) + 2) * (1 / 2 : ℝ) ^ (rLog n))
    (X : HostGraph G Δ n) (hGood : IsGoodGraph Δ n (goodBound G n) X) :
    ((Ru.comp (R₁.pair R₂)).cast rfl (by rw [hEq])).failProb (encodeHostGraph Δ n X)
        (ValidTree X S[i] π) ≤
      (3 : ℝ) ^ i * ((500 * (Fintype.card V + 1) ^ 2 : ℕ) : ℝ) *
        (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ (Fintype.card V + 2) *
        (n : ℝ) ^ (seqCost Δ S + 2) * (1 / 2 : ℝ) ^ (rLog n) := by
  let P := 16 * goodBound G n * ((rLog n : ℝ) ^ 2)
  let cV := Fintype.card V
  let K := seqCost Δ S
  let E : ℝ := ((500 * (cV + 1) ^ 2 : ℕ) : ℝ) * P ^ (cV + 2) *
    (n : ℝ) ^ (K + 2) * (1 / 2 : ℝ) ^ (rLog n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr1 : (1 : ℝ) ≤ (rLog n : ℝ) := by exact_mod_cast one_le_rLog n
  have hgb1 : (1 : ℝ) ≤ goodBound G n := goodBound_ge_one G n
  have hP1 : (1 : ℝ) ≤ P := by dsimp only [P]; nlinarith [one_le_pow₀ hr1 (n := 2)]
  have hE_nn : 0 ≤ E := by positivity
  have h3j₁ : (3 : ℝ) ^ j₁.val ≤ (3 : ℝ) ^ (i - 1) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega)
  have h3j₂ : (3 : ℝ) ^ j₂.val ≤ (3 : ℝ) ^ (i - 1) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega)
  have h3prev : (1 : ℝ) ≤ (3 : ℝ) ^ (i - 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
  have h3eq : (3 : ℝ) * (3 : ℝ) ^ (i - 1) = (3 : ℝ) ^ i := by
    conv_rhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
    ring
  have hM_le : max (max (Δ.delta S[j₁.val]) (Δ.delta S[j₂.val]))
      (Δ.delta (S[j₁.val] ⊔ S[j₂.val])) ≤ K := by
    refine max_le (max_le ?_ ?_) ?_
    · exact delta_le_seqCost Δ (List.getElem_mem j₁.isLt)
    · exact delta_le_seqCost Δ (List.getElem_mem j₂.isLt)
    · exact delta_le_seqCost Δ (hEq ▸ List.getElem_mem hi)
  have hcast : ((Ru.comp (R₁.pair R₂)).cast rfl (by rw [hEq])).failProb (encodeHostGraph Δ n X)
        (ValidTree X S[i] π) =
      (Ru.comp (R₁.pair R₂)).failProb (encodeHostGraph Δ n X)
        (ValidTree X (S[j₁.val] ⊔ S[j₂.val]) π) :=
    failProb_cast_subgraph Δ n hEq.symm π (Ru.comp (R₁.pair R₂)) (encodeHostGraph Δ n X) X
  rw [hcast]
  have hE₁' : R₁.failProb (encodeHostGraph Δ n X) (ValidTree X S[j₁.val] π₁) ≤
      (3 : ℝ) ^ (i - 1) * E := by
    have h1 := hE₁ X hGood
    have hassoc : (3 : ℝ) ^ j₁.val * ((500 * (cV + 1) ^ 2 : ℕ) : ℝ) * P ^ (cV + 2) *
        (n : ℝ) ^ (K + 2) * (1 / 2 : ℝ) ^ (rLog n) = (3 : ℝ) ^ j₁.val * E := by
      dsimp only [E]; ring
    have h1' : R₁.failProb (encodeHostGraph Δ n X) (ValidTree X S[j₁.val] π₁) ≤
        (3 : ℝ) ^ j₁.val * E := hassoc ▸ h1
    exact h1'.trans (mul_le_mul_of_nonneg_right h3j₁ hE_nn)
  have hE₂' : R₂.failProb (encodeHostGraph Δ n X) (ValidTree X S[j₂.val] π₂) ≤
      (3 : ℝ) ^ (i - 1) * E := by
    have h1 := hE₂ X hGood
    have hassoc : (3 : ℝ) ^ j₂.val * ((500 * (cV + 1) ^ 2 : ℕ) : ℝ) * P ^ (cV + 2) *
        (n : ℝ) ^ (K + 2) * (1 / 2 : ℝ) ^ (rLog n) = (3 : ℝ) ^ j₂.val * E := by
      dsimp only [E]; ring
    have h1' : R₂.failProb (encodeHostGraph Δ n X) (ValidTree X S[j₂.val] π₂) ≤
        (3 : ℝ) ^ j₂.val * E := hassoc ▸ h1
    exact h1'.trans (mul_le_mul_of_nonneg_right h3j₂ hE_nn)
  let ε₁ : ℝ := (3 : ℝ) ^ (i - 1) * E
  have hEp : (R₁.pair R₂).failProb (encodeHostGraph Δ n X)
      (fun u => ValidTree X S[j₁.val] π₁ (pairFst u) ∧
        ValidTree X S[j₂.val] π₂ (pairSnd u)) ≤ 2 * ε₁ := by
    have hp := RandAC0.pair_failProb_le R₁ R₂ (encodeHostGraph Δ n X)
      (ValidTree X S[j₁.val] π₁) (ValidTree X S[j₂.val] π₂) hE₁' hE₂'
    change (R₁.pair R₂).failProb (encodeHostGraph Δ n X)
      (fun u => ValidTree X S[j₁.val] π₁ (pairFst u) ∧
        ValidTree X S[j₂.val] π₂ (pairSnd u)) ≤ ε₁ + ε₁ at hp
    linarith
  have hEu' : ∀ u, (ValidTree X S[j₁.val] π₁ (pairFst u) ∧
        ValidTree X S[j₂.val] π₂ (pairSnd u)) →
      Ru.failProb u (ValidTree X (S[j₁.val] ⊔ S[j₂.val]) π) ≤ ε₁ := by
    rintro u ⟨hu1, hu2⟩
    have hc400 : (((400 * (cV + 1) ^ 2 : ℕ) : ℝ)) ≤ (((500 * (cV + 1) ^ 2 : ℕ) : ℝ)) := by
      exact_mod_cast Nat.mul_le_mul_right ((cV + 1) ^ 2) (by omega : 400 ≤ 500)
    have hbase := hEu X hGood u hu1 hu2
    have hrpow : (n : ℝ) ^ (max (max (Δ.delta S[j₁.val]) (Δ.delta S[j₂.val]))
        (Δ.delta (S[j₁.val] ⊔ S[j₂.val])) + 2) ≤ (n : ℝ) ^ (K + 2) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h1 : Ru.failProb u (ValidTree X (S[j₁.val] ⊔ S[j₂.val]) π) ≤ E := by
      refine hbase.trans ?_
      dsimp only [E, cV, P, K]
      gcongr
    exact h1.trans (le_mul_of_one_le_left hE_nn h3prev)
  have hε₁_nn : 0 ≤ ε₁ := mul_nonneg (by positivity) hE_nn
  have hc := RandAC0.comp_failProb_le Ru (R₁.pair R₂) (encodeHostGraph Δ n X)
    (fun u => ValidTree X S[j₁.val] π₁ (pairFst u) ∧ ValidTree X S[j₂.val] π₂ (pairSnd u))
    (ValidTree X (S[j₁.val] ⊔ S[j₂.val]) π) hε₁_nn hEp hEu'
  have htot : 2 * ε₁ + ε₁ = (3 : ℝ) ^ i * ((500 * (cV + 1) ^ 2 : ℕ) : ℝ) *
      P ^ (cV + 2) * (n : ℝ) ^ (K + 2) * (1 / 2 : ℝ) ^ (rLog n) := by
    dsimp only [ε₁, E]
    have : 2 * ((3 : ℝ) ^ (i - 1) * (((500 * (cV + 1) ^ 2 : ℕ) : ℝ) * P ^ (cV + 2) *
        (n : ℝ) ^ (K + 2) * (1 / 2 : ℝ) ^ (rLog n))) +
        (3 : ℝ) ^ (i - 1) * (((500 * (cV + 1) ^ 2 : ℕ) : ℝ) * P ^ (cV + 2) *
        (n : ℝ) ^ (K + 2) * (1 / 2 : ℝ) ^ (rLog n)) =
        (3 * (3 : ℝ) ^ (i - 1)) * (((500 * (cV + 1) ^ 2 : ℕ) : ℝ) * P ^ (cV + 2) *
        (n : ℝ) ^ (K + 2) * (1 / 2 : ℝ) ^ (rLog n)) := by ring
    rw [this, h3eq]; ring
  exact hc.trans (le_of_eq htot)

private lemma unionSeq_treeRand_step
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n)
    {S : List G.Subgraph} (i : ℕ) (hi : i < S.length) (π : List V)
    (hπ : IsVertOrdering S[i] π) {j₁ j₂ : Fin S.length}
    (hj₁ : j₁.val < i) (hj₂ : j₂.val < i) (hEq : S[i] = S[j₁.val] ⊔ S[j₂.val])
    {π₁ π₂ : List V} (hπ₁ : IsVertOrdering S[j₁.val] π₁) (hπ₂ : IsVertOrdering S[j₂.val] π₂)
    (R₁ : RandAC0 (Fintype.card (EdgeSlot G Δ n))
      (treeBits (vertWordBits n) (treeShape Δ n S[j₁.val] π₁)))
    (R₂ : RandAC0 (Fintype.card (EdgeSlot G Δ n))
      (treeBits (vertWordBits n) (treeShape Δ n S[j₂.val] π₂)))
    (hD₁ : ∀ ω, (R₁.circ ω).depth ≤
      (j₁.val + 1) * (32 * Fintype.card V ^ 2 + 20 * Fintype.card V + 20))
    (hW₁ : ∀ ω, (wireCount (R₁.circ ω) : ℝ) ≤
      (3 : ℝ) ^ j₁.val * ((100000 * (Fintype.card V + 1) ^ 3 : ℕ) : ℝ) *
        ((vertWordBits n + 1 : ℕ) : ℝ) *
        (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ (Fintype.card V + 3) *
        ((rLog n : ℝ) ^ 5) * (n : ℝ) ^ (seqCost Δ S + 2))
    (hE₁ : ∀ (X : HostGraph G Δ n), IsGoodGraph Δ n (goodBound G n) X →
      R₁.failProb (encodeHostGraph Δ n X) (ValidTree X S[j₁.val] π₁) ≤
        (3 : ℝ) ^ j₁.val * ((500 * (Fintype.card V + 1) ^ 2 : ℕ) : ℝ) *
          (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ (Fintype.card V + 2) *
          (n : ℝ) ^ (seqCost Δ S + 2) * (1 / 2 : ℝ) ^ (rLog n))
    (hD₂ : ∀ ω, (R₂.circ ω).depth ≤
      (j₂.val + 1) * (32 * Fintype.card V ^ 2 + 20 * Fintype.card V + 20))
    (hW₂ : ∀ ω, (wireCount (R₂.circ ω) : ℝ) ≤
      (3 : ℝ) ^ j₂.val * ((100000 * (Fintype.card V + 1) ^ 3 : ℕ) : ℝ) *
        ((vertWordBits n + 1 : ℕ) : ℝ) *
        (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ (Fintype.card V + 3) *
        ((rLog n : ℝ) ^ 5) * (n : ℝ) ^ (seqCost Δ S + 2))
    (hE₂ : ∀ (X : HostGraph G Δ n), IsGoodGraph Δ n (goodBound G n) X →
      R₂.failProb (encodeHostGraph Δ n X) (ValidTree X S[j₂.val] π₂) ≤
        (3 : ℝ) ^ j₂.val * ((500 * (Fintype.card V + 1) ^ 2 : ℕ) : ℝ) *
          (16 * goodBound G n * ((rLog n : ℝ) ^ 2)) ^ (Fintype.card V + 2) *
          (n : ℝ) ^ (seqCost Δ S + 2) * (1 / 2 : ℝ) ^ (rLog n)) :
    TreeRandSpec Δ n S i hi π := by
  classical
  unfold TreeRandSpec
  intro w P cV K
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr1 : (1 : ℝ) ≤ (rLog n : ℝ) := by exact_mod_cast one_le_rLog n
  have hgb1 : (1 : ℝ) ≤ goodBound G n := goodBound_ge_one G n
  have hP1 : (1 : ℝ) ≤ P := by dsimp only [P]; nlinarith [one_le_pow₀ hr1 (n := 2)]
  have hπU : IsVertOrdering (S[j₁.val] ⊔ S[j₂.val]) π := hEq ▸ hπ
  obtain ⟨Ru, hDu, hWu, hEu⟩ := lemma_6_15 Δ n hn hπ₁ hπ₂ hπU
  let R1 := Ru.comp (R₁.pair R₂)
  have hbits : treeBits w (treeShape Δ n (S[j₁.val] ⊔ S[j₂.val]) π) =
      treeBits w (treeShape Δ n S[i] π) := by rw [hEq]
  let R := R1.cast rfl hbits
  have hM_le : max (max (Δ.delta S[j₁.val]) (Δ.delta S[j₂.val]))
      (Δ.delta (S[j₁.val] ⊔ S[j₂.val])) ≤ K := by
    refine max_le (max_le ?_ ?_) ?_
    · exact delta_le_seqCost Δ (List.getElem_mem j₁.isLt)
    · exact delta_le_seqCost Δ (List.getElem_mem j₂.isLt)
    · exact delta_le_seqCost Δ (hEq ▸ List.getElem_mem hi)
  have h3j₁ : (3 : ℝ) ^ j₁.val ≤ (3 : ℝ) ^ (i - 1) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega)
  have h3j₂ : (3 : ℝ) ^ j₂.val ≤ (3 : ℝ) ^ (i - 1) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega)
  have h3prev : (1 : ℝ) ≤ (3 : ℝ) ^ (i - 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
  have h3eq : (3 : ℝ) * (3 : ℝ) ^ (i - 1) = (3 : ℝ) ^ i := by
    conv_rhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
    ring
  have hr3_le_5 : (rLog n : ℝ) ^ 3 ≤ (rLog n : ℝ) ^ 5 := pow_le_pow_right₀ hr1 (by omega)
  refine ⟨R, fun ω => ?_, fun ω => ?_, fun X hGood =>
    unionSeq_treeRand_step_failProb Δ n hn i hi π hj₁ hj₂ hEq R₁ R₂ Ru hE₁ hE₂ hEu X hGood⟩
  · dsimp only [R]; rw [RandAC0.cast_circ, depth_castCircuit]
    have hDp : ∀ ωp, ((R₁.pair R₂).circ ωp).depth ≤
        i * (32 * cV ^ 2 + 20 * cV + 20) := fun ωp => by
      have hp := RandAC0.pair_depth_le R₁ R₂ hD₁ hD₂ ωp
      have h1 : (j₁.val + 1) * (32 * cV ^ 2 + 20 * cV + 20) ≤
          i * (32 * cV ^ 2 + 20 * cV + 20) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (j₂.val + 1) * (32 * cV ^ 2 + 20 * cV + 20) ≤
          i * (32 * cV ^ 2 + 20 * cV + 20) := Nat.mul_le_mul_right _ (by omega)
      exact hp.trans (max_le h1 h2)
    have hc := RandAC0.comp_depth_le Ru (R₁.pair R₂) hDp hDu ω
    have hsum : i * (32 * cV ^ 2 + 20 * cV + 20) + (32 * cV ^ 2 + 20 * cV + 5) ≤
        (i + 1) * (32 * cV ^ 2 + 20 * cV + 20) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact hc.trans hsum
  · dsimp only [R]; rw [RandAC0.cast_circ, wireCount_castCircuit]
    let B : ℝ := ((100000 * (cV + 1) ^ 3 : ℕ) : ℝ) * ((w + 1 : ℕ) : ℝ) *
      P ^ (cV + 3) * ((rLog n : ℝ) ^ 5) * (n : ℝ) ^ (K + 2)
    have hB_nn : 0 ≤ B := by positivity
    have hWp : ∀ ωp, (wireCount ((R₁.pair R₂).circ ωp) : ℝ) ≤
        2 * (3 : ℝ) ^ (i - 1) * B := fun ωp => by
      have hp := pair_wireCount_real_le R₁ R₂ hW₁ hW₂ ωp
      have h1 : (3 : ℝ) ^ j₁.val * B ≤ (3 : ℝ) ^ (i - 1) * B :=
        mul_le_mul_of_nonneg_right h3j₁ hB_nn
      have h2 : (3 : ℝ) ^ j₂.val * B ≤ (3 : ℝ) ^ (i - 1) * B :=
        mul_le_mul_of_nonneg_right h3j₂ hB_nn
      dsimp only [B] at h1 h2 ⊢
      linarith
    have hWu' : ∀ ωu, (wireCount (Ru.circ ωu) : ℝ) ≤ (3 : ℝ) ^ (i - 1) * B := fun ωu => by
      have hc40 : (((40000 * (cV + 1) ^ 3 : ℕ) : ℝ)) ≤ (((100000 * (cV + 1) ^ 3 : ℕ) : ℝ)) := by
        exact_mod_cast Nat.mul_le_mul_right ((cV + 1) ^ 3) (by omega : 40000 ≤ 100000)
      have h1 : (wireCount (Ru.circ ωu) : ℝ) ≤ B := by
        calc (wireCount (Ru.circ ωu) : ℝ)
            ≤ ((40000 * (cV + 1) ^ 3 : ℕ) : ℝ) * ((w + 1 : ℕ) : ℝ) * P ^ (cV + 3) *
                ((rLog n : ℝ) ^ 3) *
                (n : ℝ) ^ (max (max (Δ.delta S[j₁.val]) (Δ.delta S[j₂.val]))
                  (Δ.delta (S[j₁.val] ⊔ S[j₂.val])) + 2) := hWu ωu
          _ ≤ ((100000 * (cV + 1) ^ 3 : ℕ) : ℝ) * ((w + 1 : ℕ) : ℝ) * P ^ (cV + 3) *
                ((rLog n : ℝ) ^ 5) * (n : ℝ) ^ (K + 2) := by gcongr
      exact h1.trans (le_mul_of_one_le_left hB_nn h3prev)
    have hc := comp_wireCount_real_le' Ru (R₁.pair R₂) hWp hWu' ω
    have htot : (3 : ℝ) ^ i * B = 2 * (3 : ℝ) ^ (i - 1) * B + (3 : ℝ) ^ (i - 1) * B := by
      rw [← h3eq]; ring
    dsimp only [B] at htot ⊢
    linarith

/-- Strong induction along any union sequence `S` of `G`: for every index `i < S.length` and every
vertex ordering `π` of `S[i]`, there exists a randomized AC⁰ circuit computing `T(S[i], π)` from
`encodeHostGraph Δ n X` with constant depth (depending only on `G` and `i`), wire count
`≤ 3^i · O_G(polylog n · n^{seqCost Δ S + 2})`, and failure probability
`≤ 3^i · O_G(polylog n · n^{seqCost Δ S + 2}) · (1/2)^{rLog n}` on every good host graph `X`. -/
theorem exists_unionSeq_treeRand {G : SimpleGraph V} [DecidableRel G.Adj]
    (Δ : ThresholdWeighting G) (n : ℕ) (hn : 1 ≤ n)
    {S : List G.Subgraph} (hS : IsUnionSeq G S) :
    let w := vertWordBits n
    let P := 16 * goodBound G n * ((rLog n : ℝ) ^ 2)
    let cV := Fintype.card V
    let K := seqCost Δ S
    ∀ (i : ℕ) (hi : i < S.length) (π : List V), IsVertOrdering S[i] π →
      ∃ R : RandAC0 (Fintype.card (EdgeSlot G Δ n)) (treeBits w (treeShape Δ n S[i] π)),
        (∀ ω, (R.circ ω).depth ≤ (i + 1) * (32 * cV ^ 2 + 20 * cV + 20)) ∧
        (∀ ω, (wireCount (R.circ ω) : ℝ) ≤
          (3 : ℝ) ^ i * ((100000 * (cV + 1) ^ 3 : ℕ) : ℝ) * ((w + 1 : ℕ) : ℝ) *
            P ^ (cV + 3) * ((rLog n : ℝ) ^ 5) * (n : ℝ) ^ (K + 2)) ∧
        (∀ (X : HostGraph G Δ n), IsGoodGraph Δ n (goodBound G n) X →
          R.failProb (encodeHostGraph Δ n X) (ValidTree X S[i] π) ≤
            (3 : ℝ) ^ i * ((500 * (cV + 1) ^ 2 : ℕ) : ℝ) *
              P ^ (cV + 2) * (n : ℝ) ^ (K + 2) * (1 / 2 : ℝ) ^ (rLog n)) := by
  intro w P cV K i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi π hπ
    have hstep := (isWeakUnionSeq_iff.mp (isUnionSeq_iff.mp hS).2).2 ⟨i, hi⟩
    rcases hstep with ⟨u, v, huv, hEq⟩ | ⟨j₁, j₂, hj₁, hj₂, hEq⟩
    · exact unionSeq_treeRand_base Δ n hn i hi π hπ huv hEq
    · obtain ⟨π₁, hπ₁⟩ := exists_isVertOrdering S[j₁.val]
      obtain ⟨π₂, hπ₂⟩ := exists_isVertOrdering S[j₂.val]
      obtain ⟨R₁, hD₁, hW₁, hE₁⟩ := ih j₁.val hj₁ j₁.isLt π₁ hπ₁
      obtain ⟨R₂, hD₂, hW₂, hE₂⟩ := ih j₂.val hj₂ j₂.isLt π₂ hπ₂
      exact unionSeq_treeRand_step Δ n hn i hi π hπ hj₁ hj₂ hEq hπ₁ hπ₂
        R₁ R₂ hD₁ hW₁ hE₁ hD₂ hW₂ hE₂

end UnionSeqCircuit

/-! ### Part 4: Theorems 6.1 and 1.3 -/

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 6.1 (Rosenthal IPEC 2019)**: for any finite graph `G` admitting a union sequence,
any threshold weighting `Δ : ThresholdWeighting G`, any `ε > 0`, and any `s : ℕ`, there exist a
depth bound `d` (depending only on `G`) and a threshold `N₀ ≥ 2` such that for all `n ≥ N₀`,
there is a deterministic AC⁰ circuit `C` of depth `≤ d` and wire count `≤ n^{κ_Δ(G) + 2 + ε}`
that solves `G-SUB(X_{Δ, n})` with error probability at most `n^{-s}` (i.e. `1 - n^{-ω(1)}`
success probability). -/
theorem theorem_6_1 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hne : ({S : List G.Subgraph | IsUnionSeq G S}).Nonempty)
    (Δ : ThresholdWeighting G) (ε : ℝ) (hε : 0 < ε) (s : ℕ) :
    ∃ d N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (n : ℕ), N₀ ≤ n → ∀ (hn : 1 ≤ n),
      ∃ C : AC0Circuit (Fintype.card (EdgeSlot G Δ n)) 1,
        C.depth ≤ d ∧
        (wireCount C : ℝ) ≤ (n : ℝ) ^ (kappaDelta G Δ + 2 + ε) ∧
        ∑ X ∈ @Finset.filter (HostGraph G Δ n)
            (fun X : HostGraph G Δ n =>
              ac0Eval C (encodeHostGraph Δ n X) 0 ≠ decide (subCopies X ⊤).Nonempty)
            (Classical.decPred _) Finset.univ,
          (thresholdRandomGraph G Δ n hn X).toReal ≤ (n : ℝ) ^ (-(s : ℝ)) := by
  classical
  obtain ⟨S, hS, hScost⟩ := exists_optimal_unionSeq G Δ hne
  have hSweak := isWeakUnionSeq_iff.mp (isUnionSeq_iff.mp hS).2
  have hS_ne : S ≠ [] := by
    intro h; have := hSweak.1; simp [h] at this
  have hS_pos : 0 < S.length := List.length_pos_of_ne_nil hS_ne
  let lastIdx : ℕ := S.length - 1
  have hlast_lt : lastIdx < S.length := Nat.sub_lt hS_pos Nat.one_pos
  have hlast_top : S[lastIdx]'hlast_lt = (⊤ : G.Subgraph) := by
    have h := hSweak.1
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast_lt] at h
    exact Option.some.inj h
  obtain ⟨π, hπ⟩ := exists_isVertOrdering (⊤ : G.Subgraph)
  let cV := Fintype.card V
  let d : ℕ := (lastIdx + 1) * (32 * cV ^ 2 + 20 * cV + 20)
  -- Polylogarithmic upper-bound constants depending only on `G` and `S` (independent of `n`).
  let A_gb : ℝ := 4 * (((allSubgraphs G).card : ℝ) ^ 2) * (3 : ℝ) ^ (2 * cV)
  let A_P : ℝ := 16 * A_gb * 9
  let kP : ℕ := 4 * cV + 4
  let C_W : ℝ := (3 : ℝ) ^ lastIdx * ((100000 * (cV + 1) ^ 3 : ℕ) : ℝ) *
    (1 / Real.log 2 + 2) * A_P ^ (cV + 3) * (3 : ℝ) ^ 5
  let kW : ℕ := 1 + kP * (cV + 3) + 10
  let C_E1 : ℝ := (((allSubgraphs G).card : ℝ) ^ 2)
  let C_E2 : ℝ := (3 : ℝ) ^ lastIdx * ((500 * (cV + 1) ^ 2 : ℕ) : ℝ) * A_P ^ (cV + 2)
  let kE2 : ℕ := kP * (cV + 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAgb_nn : 0 ≤ A_gb := by positivity
  have hAP_nn : 0 ≤ A_P := by positivity
  have hCW_nn : 0 ≤ C_W := by positivity
  have hCE1_nn : 0 ≤ C_E1 := by positivity
  have hCE2_nn : 0 ≤ C_E2 := by positivity
  have hK_nn : 0 ≤ kappaDelta G Δ := kappaDelta_nonneg G Δ
  obtain ⟨N_W, hNW2, hNW⟩ := log_pow_eventually_le_rpow C_W hCW_nn kW ε hε
  obtain ⟨N_E1, hNE12, hNE1⟩ :=
    polylog_rpow_half_rLog_eventually_le (2 * C_E1) (by positivity) 0 (cV : ℝ) s
  obtain ⟨N_E2, hNE22, hNE2⟩ :=
    polylog_rpow_half_rLog_eventually_le (2 * C_E2) (by positivity) kE2
      (kappaDelta G Δ + 2) s
  let N_exp : ℕ := max 2 (Nat.ceil (Real.exp 1))
  let N₀ : ℕ := max (max N_exp N_W) (max N_E1 N_E2)
  refine ⟨d, N₀, le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun n hnN hn => ?_⟩
  have hn_exp : N_exp ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hnN)
  have hn_W : N_W ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hnN)
  have hn_E1 : N_E1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hnN)
  have hn_E2 : N_E2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnN)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := one_le_log_of_ge_exp hn_exp
  have hr_le : (rLog n : ℝ) ≤ 3 * (Real.log (n : ℝ)) ^ 2 := rLog_le_three_log_sq hn_exp
  have hw_le : ((vertWordBits n + 1 : ℕ) : ℝ) ≤ (1 / Real.log 2 + 2) * Real.log (n : ℝ) :=
    vertWordBits_add_one_le_log hn_exp
  have hgb_pos : (0 : ℝ) < goodBound G n := by linarith [goodBound_ge_one G n]
  have hgb_le : goodBound G n ≤ A_gb * (Real.log (n : ℝ)) ^ (4 * cV) := by
    rw [goodBound_eq]
    have hpow : (rLog n : ℝ) ^ (2 * cV) ≤ (3 * (Real.log (n : ℝ)) ^ 2) ^ (2 * cV) :=
      pow_le_pow_left₀ (by positivity) hr_le (2 * cV)
    rw [mul_pow, ← pow_mul] at hpow
    have hmul : 2 * (2 * cV) = 4 * cV := by ring
    rw [hmul] at hpow
    calc 4 * (((allSubgraphs G).card : ℝ) ^ 2) * (rLog n : ℝ) ^ (2 * cV)
        ≤ 4 * (((allSubgraphs G).card : ℝ) ^ 2) *
            ((3 : ℝ) ^ (2 * cV) * (Real.log (n : ℝ)) ^ (4 * cV)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = A_gb * (Real.log (n : ℝ)) ^ (4 * cV) := by dsimp only [A_gb]; ring
  let P : ℝ := 16 * goodBound G n * ((rLog n : ℝ) ^ 2)
  have hP_nn : 0 ≤ P := by dsimp only [P]; positivity
  have hP_le : P ≤ A_P * (Real.log (n : ℝ)) ^ kP := by
    have hr2 : (rLog n : ℝ) ^ 2 ≤ 9 * (Real.log (n : ℝ)) ^ 4 := by
      have h := pow_le_pow_left₀ (by positivity) hr_le 2
      linarith [show (3 * (Real.log (n : ℝ)) ^ 2) ^ 2 = 9 * (Real.log (n : ℝ)) ^ 4 by ring]
    calc P = 16 * goodBound G n * ((rLog n : ℝ) ^ 2) := rfl
      _ ≤ 16 * (A_gb * (Real.log (n : ℝ)) ^ (4 * cV)) * (9 * (Real.log (n : ℝ)) ^ 4) := by
          gcongr
      _ = A_P * (Real.log (n : ℝ)) ^ kP := by
          dsimp only [A_P, kP]; rw [pow_add]; ring
  have hπ_last : IsVertOrdering S[lastIdx] π := hlast_top.symm ▸ hπ
  obtain ⟨Rtree, hDt, hWt, hEt⟩ := exists_unionSeq_treeRand Δ n hn hS lastIdx hlast_lt π hπ_last
  let rootW : AC0Circuit (treeBits (vertWordBits n) (treeShape Δ n S[lastIdx] π)) 1 :=
    Circuit.wiring Unbounded.signature (fun _ : Fin 1 => ⟨0, treeBits_pos _ _⟩)
  let R := (RandAC0.det rootW).comp Rtree
  have hD_R : ∀ ω, (R.circ ω).depth ≤ d := fun ω => by
    have hc := RandAC0.comp_depth_le (RandAC0.det rootW) Rtree hDt
      (fun _ => by change (Circuit.wiring Unbounded.signature _).depth ≤ 0
                   rw [depth_wiring_eq_zero]) ω
    simpa [d] using hc
  have hW_R : ∀ ω, (wireCount (R.circ ω) : ℝ) ≤ (n : ℝ) ^ (kappaDelta G Δ + 2 + ε) := fun ω => by
    have hwc : wireCount (R.circ ω) = wireCount (Rtree.circ ω.1) := by
      dsimp only [R]
      rw [RandAC0.comp_circ, RandAC0.det_circ, wireCount_comp, wireCount_wiring, Nat.add_zero]
    rw [hwc]
    have hP_pow : P ^ (cV + 3) ≤ A_P ^ (cV + 3) * (Real.log (n : ℝ)) ^ (kP * (cV + 3)) := by
      calc P ^ (cV + 3)
          ≤ (A_P * (Real.log (n : ℝ)) ^ kP) ^ (cV + 3) := pow_le_pow_left₀ hP_nn hP_le (cV + 3)
        _ = A_P ^ (cV + 3) * (Real.log (n : ℝ)) ^ (kP * (cV + 3)) := by rw [mul_pow, ← pow_mul]
    have hr5 : (rLog n : ℝ) ^ 5 ≤ (3 : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 10 := by
      calc (rLog n : ℝ) ^ 5
          ≤ (3 * (Real.log (n : ℝ)) ^ 2) ^ 5 := pow_le_pow_left₀ (by positivity) hr_le 5
        _ = (3 : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 10 := by rw [mul_pow, ← pow_mul]
    have hlog_bd : C_W * (Real.log (n : ℝ)) ^ kW ≤ (n : ℝ) ^ ε := hNW n hn_W
    have hlog_pow : (Real.log (n : ℝ)) ^ kW =
        Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (kP * (cV + 3)) * (Real.log (n : ℝ)) ^ 10 := by
      dsimp only [kW]; rw [pow_add, pow_add, pow_one]
    have hP_pow_nn : 0 ≤ P ^ (cV + 3) := pow_nonneg hP_nn _
    calc (wireCount (Rtree.circ ω.1) : ℝ)
        ≤ (3 : ℝ) ^ lastIdx * ((100000 * (cV + 1) ^ 3 : ℕ) : ℝ) *
            ((vertWordBits n + 1 : ℕ) : ℝ) * P ^ (cV + 3) * ((rLog n : ℝ) ^ 5) *
            (n : ℝ) ^ (seqCost Δ S + 2) := hWt ω.1
      _ ≤ (3 : ℝ) ^ lastIdx * ((100000 * (cV + 1) ^ 3 : ℕ) : ℝ) *
            ((1 / Real.log 2 + 2) * Real.log (n : ℝ)) *
            (A_P ^ (cV + 3) * (Real.log (n : ℝ)) ^ (kP * (cV + 3))) *
            ((3 : ℝ) ^ 5 * (Real.log (n : ℝ)) ^ 10) * (n : ℝ) ^ (kappaDelta G Δ + 2) := by
          rw [hScost]; gcongr
      _ = (C_W * (Real.log (n : ℝ)) ^ kW) * (n : ℝ) ^ (kappaDelta G Δ + 2) := by
          rw [hlog_pow]; dsimp only [C_W]; ring
      _ ≤ (n : ℝ) ^ ε * (n : ℝ) ^ (kappaDelta G Δ + 2) :=
          mul_le_mul_of_nonneg_right hlog_bd (by positivity)
      _ = (n : ℝ) ^ (kappaDelta G Δ + 2 + ε) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hE_bad : ∑ X ∈ @Finset.filter (HostGraph G Δ n) (fun X : HostGraph G Δ n =>
        ¬ IsGoodGraph Δ n (goodBound G n) X) (Classical.decPred _) Finset.univ,
      (thresholdRandomGraph G Δ n hn X).toReal ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(s : ℝ)) := by
    have h1 := prob_not_isGoodGraph_le Δ n hn
    have h2 := hNE1 n hn_E1
    simp only [pow_zero, mul_one, Real.rpow_natCast] at h2
    dsimp only [C_E1] at h2
    linarith
  have hE_good : ∀ X : HostGraph G Δ n, IsGoodGraph Δ n (goodBound G n) X →
      R.failProb (encodeHostGraph Δ n X)
        (fun out => out 0 = decide (subCopies X ⊤).Nonempty) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (-(s : ℝ)) := fun X hGood => by
    have hdet : ∀ t, ValidTree X S[lastIdx] π t →
        (RandAC0.det rootW).failProb t
          (fun out => out 0 = decide (subCopies X ⊤).Nonempty) ≤ 0 := fun t ht => by
      have hroot : t ⟨0, treeBits_pos _ _⟩ = true ↔ (subCopies X ⊤).Nonempty :=
        (validTree_root_iff ht).trans (by rw [hlast_top])
      have heval : ac0Eval rootW t 0 = decide (subCopies X ⊤).Nonempty := by
        have h0 : ac0Eval rootW t 0 = t ⟨0, treeBits_pos _ _⟩ := by
          change (Circuit.wiring Unbounded.signature _).eval _ t 0 = _
          rw [Circuit.eval_wiring]; rfl
        rw [h0]
        cases hb : t ⟨0, treeBits_pos _ _⟩
        · have hne' : ¬ (subCopies X ⊤).Nonempty := fun hc => by
            have := hroot.mpr hc; rw [hb] at this; exact Bool.noConfusion this
          simp [hne']
        · have hne' : (subCopies X ⊤).Nonempty := hroot.mp hb
          simp [hne']
      have h0 : (RandAC0.det rootW).failProb t
          (fun out => out 0 = decide (subCopies X ⊤).Nonempty) = 0 := by
        rw [RandAC0.det_failProb_eq]
        simp [heval]
      exact h0.le
    have hP_pow : P ^ (cV + 2) ≤ A_P ^ (cV + 2) * (Real.log (n : ℝ)) ^ kE2 := by
      calc P ^ (cV + 2)
          ≤ (A_P * (Real.log (n : ℝ)) ^ kP) ^ (cV + 2) := pow_le_pow_left₀ hP_nn hP_le (cV + 2)
        _ = A_P ^ (cV + 2) * (Real.log (n : ℝ)) ^ kE2 := by
            dsimp only [kE2]; rw [mul_pow, ← pow_mul]
    have h2 := hNE2 n hn_E2
    have htree_le : Rtree.failProb (encodeHostGraph Δ n X) (ValidTree X S[lastIdx] π) ≤
        C_E2 * (Real.log (n : ℝ)) ^ kE2 * (n : ℝ) ^ (kappaDelta G Δ + 2) *
          (1 / 2 : ℝ) ^ (rLog n) := by
      calc Rtree.failProb (encodeHostGraph Δ n X) (ValidTree X S[lastIdx] π)
          ≤ (3 : ℝ) ^ lastIdx * ((500 * (cV + 1) ^ 2 : ℕ) : ℝ) *
              P ^ (cV + 2) * (n : ℝ) ^ (seqCost Δ S + 2) * (1 / 2 : ℝ) ^ (rLog n) := hEt X hGood
        _ ≤ (3 : ℝ) ^ lastIdx * ((500 * (cV + 1) ^ 2 : ℕ) : ℝ) *
              (A_P ^ (cV + 2) * (Real.log (n : ℝ)) ^ kE2) *
              (n : ℝ) ^ (kappaDelta G Δ + 2) * (1 / 2 : ℝ) ^ (rLog n) := by
            rw [hScost]; gcongr
        _ = C_E2 * (Real.log (n : ℝ)) ^ kE2 * (n : ℝ) ^ (kappaDelta G Δ + 2) *
              (1 / 2 : ℝ) ^ (rLog n) := by dsimp only [C_E2]; ring
    have hcomp := RandAC0.comp_failProb_le (RandAC0.det rootW) Rtree (encodeHostGraph Δ n X)
      (ValidTree X S[lastIdx] π) (fun out => out 0 = decide (subCopies X ⊤).Nonempty)
      le_rfl htree_le hdet
    change ((RandAC0.det rootW).comp Rtree).failProb _ _ ≤ _
    linarith
  obtain ⟨ω, hω⟩ := yao_principle Δ n hn R (IsGoodGraph Δ n (goodBound G n))
    (fun X => decide (subCopies X ⊤).Nonempty) (by positivity) hE_bad hE_good
  refine ⟨R.circ ω, hD_R ω, hW_R ω, ?_⟩
  linarith

/-- **Theorem 1.3 (Rosenthal IPEC 2019)**: with absolute constant `c = 3` (independent of `G` and
`Δ`), for any finite graph `G` admitting a union sequence, any threshold weighting
`Δ : ThresholdWeighting G`, and any `s : ℕ`, there exist a depth bound `d` and `N₀ ≥ 2` such that
for all `n ≥ N₀`, there is a deterministic AC⁰ circuit `C` of depth `≤ d` and wire count
`≤ n^{κ(G) + 3}` solving `G-SUB(X_{Δ, n})` with error probability at most `n^{-s}`. -/
theorem theorem_1_3 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hne : ({S : List G.Subgraph | IsUnionSeq G S}).Nonempty)
    (Δ : ThresholdWeighting G) (s : ℕ) :
    ∃ d N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (n : ℕ), N₀ ≤ n → ∀ (hn : 1 ≤ n),
      ∃ C : AC0Circuit (Fintype.card (EdgeSlot G Δ n)) 1,
        C.depth ≤ d ∧
        (wireCount C : ℝ) ≤ (n : ℝ) ^ (kappa G + 3) ∧
        ∑ X ∈ @Finset.filter (HostGraph G Δ n)
            (fun X : HostGraph G Δ n =>
              ac0Eval C (encodeHostGraph Δ n X) 0 ≠ decide (subCopies X ⊤).Nonempty)
            (Classical.decPred _) Finset.univ,
          (thresholdRandomGraph G Δ n hn X).toReal ≤ (n : ℝ) ^ (-(s : ℝ)) := by
  obtain ⟨d, N₀, hN₀2, h⟩ := theorem_6_1 hne Δ 1 zero_lt_one s
  refine ⟨d, N₀, hN₀2, fun n hnN hn => ?_⟩
  obtain ⟨C, hD, hW, hE⟩ := h n hnN hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hκ : kappaDelta G Δ + 2 + 1 ≤ kappa G + 3 := by
    linarith [kappaDelta_le_kappa G Δ hne]
  exact ⟨C, hD, hW.trans (Real.rpow_le_rpow_of_exponent_le hn1 hκ), hE⟩

/-- **Theorem 1.3 (nonempty graph with no isolated vertices)**: directly discharges the union
sequence hypothesis via `exists_isUnionSeq`. -/
theorem theorem_1_3_of_no_isolated {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V]
    (hnoiso : ∀ v : V, 0 < G.degree v) (Δ : ThresholdWeighting G) (s : ℕ) :
    ∃ d N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (n : ℕ), N₀ ≤ n → ∀ (hn : 1 ≤ n),
      ∃ C : AC0Circuit (Fintype.card (EdgeSlot G Δ n)) 1,
        C.depth ≤ d ∧
        (wireCount C : ℝ) ≤ (n : ℝ) ^ (kappa G + 3) ∧
        ∑ X ∈ @Finset.filter (HostGraph G Δ n)
            (fun X : HostGraph G Δ n =>
              ac0Eval C (encodeHostGraph Δ n X) 0 ≠ decide (subCopies X ⊤).Nonempty)
            (Classical.decPred _) Finset.univ,
          (thresholdRandomGraph G Δ n hn X).toReal ≤ (n : ℝ) ^ (-(s : ℝ)) :=
  theorem_1_3 (exists_isUnionSeq G hnoiso) Δ s

end MainTheorems

end

end Papers.lipics_ipec_2019_24
