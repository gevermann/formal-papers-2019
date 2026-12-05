/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, Rémy Sanchis,
   "Agglomeration in a preferential attachment random graph with edge-steps",
   arXiv:1901.02486 (v1), https://arxiv.org/abs/1901.02486. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1901_02486.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Probability.Martingale.Concentration
import Papers.arxiv_1901_02486.LowerDegree
import Papers.arxiv_1901_02486.UpperDegree

/-!
# Concentration for the Number of Cherries (`\label{teo:cerejas}`)

This module formalizes Section 3 of Alves–Ribeiro–Sanchis (`arXiv:1901.02486v1`,
`clus_arxiv.tex`, lines 359–388), proving polynomial-tail concentration for the number of paths of
length two ("cherries") `𝒞(G_t) = numCherries (paGraph p t ω)`: for every `0 < p ≤ 1` and `ε > 0`,
there exist constants `C₁, C₂, C₃, δ > 0` such that for all `t ≥ 2`,
`ℙ(C₁ t^{(2 - p)(1 - ε)} ≤ 𝒞(G_t) ≤ C₂ t^{2 - p} (log t)^2) ≥ 1 - C₃ t^{-δ}`.

## Main declarations

* `thm_cherries_concentration`: polynomial-tail lower and upper concentration bounds for
  `numCherries (paGraph p t ω)` (`\label{teo:cerejas}`, `clus_arxiv.tex:361–388`).

## Source correspondence

Compiled source `clus_arxiv.tex`:
* Section 3 (`\label{teo:cerejas}`, `\label{eq:upct}`, `\label{def:Cp}`, lines 359–388):
  `thm_cherries_concentration`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph

namespace Papers.arxiv_1901_02486

/-! ### Finite `p`-Series and Combinatorial Binomial Bounds -/

/-- Dyadic-block bound `∑_{i = 2^k}^{2^{k+1} - 1} i^{-(2 - p)} ≤ (2^{-(1 - p)})^k` for `p < 1`. -/
private lemma dyadic_block_rpow_le {p : ℝ} (hp1 : p < 1) (k : ℕ) :
    ∑ i ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), (i : ℝ) ^ (-(2 - p)) ≤
      ((2 : ℝ) ^ (-(1 - p))) ^ k := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsum_le :
      ∑ i ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), (i : ℝ) ^ (-(2 - p)) ≤
        ∑ _i ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), ((2 : ℝ) ^ k) ^ (-(2 - p)) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    have hcast : (2 : ℝ) ^ k ≤ (i : ℝ) := by exact_mod_cast hi.1
    exact Real.rpow_le_rpow_of_nonpos h2k_pos hcast (by linarith)
  have hcard : (Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1))).card = 2 ^ k := by
    rw [Nat.card_Ico, Nat.pow_succ]
    omega
  rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum_le
  refine hsum_le.trans_eq ?_
  rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two,
    ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 - p))) k, ← Real.rpow_mul zero_le_two]
  congr 1
  ring

/-- Uniform upper bound `∑_{i=1}^t i^{-(2 - p)} ≤ (1 - 2^{-(1 - p)})⁻¹` for `p < 1` and
all `t : ℕ`. -/
private lemma sum_Icc_rpow_neg_two_sub_le {p : ℝ} (hp1 : p < 1) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 t, (i : ℝ) ^ (-(2 - p)) ≤ (1 - (2 : ℝ) ^ (-(1 - p)))⁻¹ := by
  let r : ℝ := (2 : ℝ) ^ (-(1 - p))
  have hr0 : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let blocks := (Finset.range t).biUnion (fun k ↦ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)))
  have hsub : Finset.Icc 1 t ⊆ blocks := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_biUnion]
    refine ⟨Nat.log 2 i, Finset.mem_range.mpr ?_, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
    · have hpow_le : 2 ^ Nat.log 2 i ≤ i := Nat.pow_log_le_self 2 (by omega)
      have hlt_pow : i < 2 ^ t := hi.2.trans_lt Nat.lt_two_pow_self
      exact (Nat.pow_lt_pow_iff_right one_lt_two).mp (hpow_le.trans_lt hlt_pow)
    · exact Nat.pow_log_le_self 2 (by omega)
    · exact Nat.lt_pow_succ_log_self one_lt_two i
  have hdisj : Set.PairwiseDisjoint (Finset.range t : Set ℕ)
      (fun k ↦ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1))) := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxa hxb
    rw [Finset.mem_Ico] at hxa hxb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hpow : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have hpow : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  calc ∑ i ∈ Finset.Icc 1 t, (i : ℝ) ^ (-(2 - p))
      ≤ ∑ i ∈ blocks, (i : ℝ) ^ (-(2 - p)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ = ∑ k ∈ Finset.range t,
          ∑ i ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1)), (i : ℝ) ^ (-(2 - p)) :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ k ∈ Finset.range t, r ^ k :=
        Finset.sum_le_sum fun k _ ↦ dyadic_block_rpow_le hp1 k
    _ = (r ^ t - 1) / (r - 1) := geom_sum_eq hr1.ne t
    _ = (1 - r ^ t) / (1 - r) := by
        rw [show r ^ t - 1 = -(1 - r ^ t) by ring, show r - 1 = -(1 - r) by ring, neg_div_neg_eq]
    _ ≤ 1 / (1 - r) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0.le t]) (by linarith)
    _ = (1 - r)⁻¹ := one_div _

/-- Upper bound `(d.choose 2 : ℝ) ≤ (d : ℝ) ^ 2 / 2` for every `d : ℕ`. -/
private lemma nat_choose_two_cast_le_sq_div_two (d : ℕ) :
    (d.choose 2 : ℝ) ≤ (d : ℝ) ^ 2 / 2 := by
  have hnat : 2 * d.choose 2 ≤ d * d := by
    rw [Nat.choose_two_right]
    exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left d (Nat.sub_le d 1))
  have hcast : ((2 * d.choose 2 : ℕ) : ℝ) ≤ ((d * d : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  push_cast at hcast
  linarith [sq (d : ℝ)]

/-- Lower bound `(k : ℝ) ^ 2 / 4 ≤ (k.choose 2 : ℝ)` for every `k ≥ 2`. -/
private lemma sq_div_four_le_nat_choose_two_cast {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ 2 / 4 ≤ (k.choose 2 : ℝ) := by
  have hnat : k * k ≤ 4 * k.choose 2 := by
    rw [Nat.choose_two_right]
    have hmod : (k * (k - 1)) % 2 = 0 := by
      rw [Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
      · simp [h0]
      · have hsub : (k - 1) % 2 = 0 := by omega
        simp [hsub]
    have hmul : 2 * (k * (k - 1) / 2) = k * (k - 1) := by omega
    have hle1 : k * k ≤ 2 * (k * (k - 1)) := by
      calc k * k ≤ k * (2 * (k - 1)) := Nat.mul_le_mul_left k (by omega)
        _ = 2 * (k * (k - 1)) := by ring
    omega
  have hcast : ((k * k : ℕ) : ℝ) ≤ ((4 * k.choose 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  push_cast at hcast
  linarith [sq (k : ℝ)]

/-! ### Deterministic Cherry Upper and Lower Bounds -/

/-- Upper bound on `numCherries (paGraph p t ω)` when every vertex `i ∈ Finset.Icc 1 t` satisfies
`d_t(i) ≤ C_p t^{c_p} log t / i^{c_p}` (`clus_arxiv.tex:382–386`). -/
private lemma numCherries_paGraph_le_of_degree_bound {p : ℝ} (hp1 : p < 1)
    {t : ℕ} (ht : 2 ≤ t) {ω : PAOmega}
    (hdeg : ∀ i ∈ Finset.Icc 1 t,
      ((paGraph p t ω).degree i : ℝ) ≤
        constCp p * (t : ℝ) ^ (cp p) * Real.log (t : ℝ) / (i : ℝ) ^ (cp p)) :
    (numCherries (paGraph p t ω) : ℝ) ≤
      ((constCp p) ^ 2 * (1 - (2 : ℝ) ^ (-(1 - p)))⁻¹ / 2) *
        (t : ℝ) ^ (2 - p) * (Real.log (t : ℝ)) ^ 2 := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hcp_two : cp p * 2 = 2 - p := by rw [cp_def]; ring
  have htsq : ((t : ℝ) ^ (cp p)) ^ 2 = (t : ℝ) ^ (2 - p) := by
    rw [← Real.rpow_two, ← Real.rpow_mul ht_pos.le, hcp_two]
  have hcherries_cast :
      (numCherries (paGraph p t ω) : ℝ) ≤
        ∑ i ∈ Finset.Icc 1 t, (((paGraph p t ω).degree i).choose 2 : ℝ) := by
    exact_mod_cast numCherries_paGraph_le p (by omega : 1 ≤ t) ω
  have hterm_le : ∀ i ∈ Finset.Icc 1 t,
      (((paGraph p t ω).degree i).choose 2 : ℝ) ≤
        ((constCp p) ^ 2 / 2 * (t : ℝ) ^ (2 - p) * (Real.log (t : ℝ)) ^ 2) *
          (i : ℝ) ^ (-(2 - p)) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
    let M : ℝ := constCp p * (t : ℝ) ^ (cp p) * Real.log (t : ℝ) / (i : ℝ) ^ (cp p)
    have hdeg_i : ((paGraph p t ω).degree i : ℝ) ≤ M := hdeg i hi
    have hsq_le : ((paGraph p t ω).degree i : ℝ) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hdeg_i 2
    have hisq : ((i : ℝ) ^ (cp p)) ^ 2 = (i : ℝ) ^ (2 - p) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hi_pos.le, hcp_two]
    have hM_eq :
        M ^ 2 / 2 =
          ((constCp p) ^ 2 / 2 * (t : ℝ) ^ (2 - p) * (Real.log (t : ℝ)) ^ 2) *
            (i : ℝ) ^ (-(2 - p)) := by
      dsimp [M]
      rw [div_pow, mul_pow, mul_pow, htsq, hisq, Real.rpow_neg hi_pos.le, div_eq_mul_inv]
      ring
    exact (nat_choose_two_cast_le_sq_div_two _).trans ((div_le_div_of_nonneg_right hsq_le
      zero_le_two).trans_eq hM_eq)
  have hpref_nonneg :
      0 ≤ (constCp p) ^ 2 / 2 * (t : ℝ) ^ (2 - p) * (Real.log (t : ℝ)) ^ 2 := by
    have hlog_nonneg : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
    positivity
  calc (numCherries (paGraph p t ω) : ℝ)
      ≤ ∑ i ∈ Finset.Icc 1 t, (((paGraph p t ω).degree i).choose 2 : ℝ) := hcherries_cast
    _ ≤ ∑ i ∈ Finset.Icc 1 t,
          ((constCp p) ^ 2 / 2 * (t : ℝ) ^ (2 - p) * (Real.log (t : ℝ)) ^ 2) *
            (i : ℝ) ^ (-(2 - p)) := Finset.sum_le_sum hterm_le
    _ = ((constCp p) ^ 2 / 2 * (t : ℝ) ^ (2 - p) * (Real.log (t : ℝ)) ^ 2) *
          ∑ i ∈ Finset.Icc 1 t, (i : ℝ) ^ (-(2 - p)) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((constCp p) ^ 2 / 2 * (t : ℝ) ^ (2 - p) * (Real.log (t : ℝ)) ^ 2) *
          (1 - (2 : ℝ) ^ (-(1 - p)))⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_two_sub_le hp1 t) hpref_nonneg
    _ = ((constCp p) ^ 2 * (1 - (2 : ℝ) ^ (-(1 - p)))⁻¹ / 2) *
          (t : ℝ) ^ (2 - p) * (Real.log (t : ℝ)) ^ 2 := by ring

/-- Lower bound on `numCherries (paGraph p t ω)` when a vertex `j ∈ V(G_t)` has at least
`C'₁ t^{c_p (1 - ε₀ / 2)} ≥ 2` distinct neighbors (`clus_arxiv.tex:367`). -/
private lemma numCherries_paGraph_ge_of_large_neighborhood {p ε ε₀ C'₁ : ℝ}
    (hp1 : p ≤ 1) (hε₀_pos : 0 < ε₀) (hε₀ : ε₀ ≤ ε) (hC'₁ : 0 < C'₁) {t : ℕ} (ht : 2 ≤ t)
    {ω : PAOmega} (hlarge : 2 ≤ C'₁ * (t : ℝ) ^ (cp p * (1 - ε₀ / 2)))
    (hex : ∃ j ∈ V(paGraph p t ω),
      C'₁ * (t : ℝ) ^ (cp p * (1 - ε₀ / 2)) ≤ (numNeighbors (paGraph p t ω) j : ℝ)) :
    (C'₁ ^ 2 / 4) * (t : ℝ) ^ ((2 - p) * (1 - ε)) ≤ (numCherries (paGraph p t ω) : ℝ) := by
  obtain ⟨j, _, hj⟩ := hex
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have ht_ge1 : 1 ≤ (t : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hk_ge2 : 2 ≤ numNeighbors (paGraph p t ω) j := by
    exact_mod_cast hlarge.trans hj
  have hsq_le :
      (C'₁ * (t : ℝ) ^ (cp p * (1 - ε₀ / 2))) ^ 2 ≤ (numNeighbors (paGraph p t ω) j : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hj 2
  have hexp_le : (2 - p) * (1 - ε) ≤ (2 - p) * (1 - ε₀ / 2) := by
    have h2p : 0 < 2 - p := by linarith
    nlinarith
  have hrpow_le : (t : ℝ) ^ ((2 - p) * (1 - ε)) ≤ (t : ℝ) ^ ((2 - p) * (1 - ε₀ / 2)) :=
    Real.rpow_le_rpow_of_exponent_le ht_ge1 hexp_le
  have hsq_id :
      (C'₁ * (t : ℝ) ^ (cp p * (1 - ε₀ / 2))) ^ 2 / 4 =
        (C'₁ ^ 2 / 4) * (t : ℝ) ^ ((2 - p) * (1 - ε₀ / 2)) := by
    have hexp_eq : cp p * (1 - ε₀ / 2) * 2 = (2 - p) * (1 - ε₀ / 2) := by
      rw [cp_def]; ring
    rw [mul_pow, ← Real.rpow_two ((t : ℝ) ^ _), ← Real.rpow_mul ht_pos.le, hexp_eq]
    ring
  have hchoose_le :
      ((numNeighbors (paGraph p t ω) j).choose 2 : ℝ) ≤ (numCherries (paGraph p t ω) : ℝ) := by
    exact_mod_cast choose_two_numNeighbors_le_numCherries
      (paGraph_vertexSet_finite p (by omega : 1 ≤ t) ω) j
  calc (C'₁ ^ 2 / 4) * (t : ℝ) ^ ((2 - p) * (1 - ε))
      ≤ (C'₁ ^ 2 / 4) * (t : ℝ) ^ ((2 - p) * (1 - ε₀ / 2)) :=
        mul_le_mul_of_nonneg_left hrpow_le (by positivity)
    _ = (C'₁ * (t : ℝ) ^ (cp p * (1 - ε₀ / 2))) ^ 2 / 4 := hsq_id.symm
    _ ≤ (numNeighbors (paGraph p t ω) j : ℝ) ^ 2 / 4 :=
        div_le_div_of_nonneg_right hsq_le (by norm_num)
    _ ≤ ((numNeighbors (paGraph p t ω) j).choose 2 : ℝ) :=
        sq_div_four_le_nat_choose_two_cast hk_ge2
    _ ≤ (numCherries (paGraph p t ω) : ℝ) := hchoose_le

/-! ### Martingale Upper Bound on Cherries at `p = 1` -/

/-- Sum of squared vertex degrees `∑_{v=1}^s d_s(v)^2` in `paGraph 1 s ω`. -/
private noncomputable def sqDegSum (s : ℕ) (ω : PAOmega) : ℝ :=
  ∑ v ∈ Finset.Icc 1 s, ((paGraph 1 s ω).degree v : ℝ) ^ 2

/-- Degree in `paGraph 1 s ω` of the vertex picked at step `s` by `ω (s, 1)`. -/
private noncomputable def pickDeg1 (s : ℕ) (ω : PAOmega) : ℝ :=
  ((paGraph 1 s ω).degree
    (pickByDegree (paGraph 1 s ω) (paNumVertices 1 s ω) s (ω (s, 1))) : ℝ)

private lemma sqDegSum_one (ω : PAOmega) : sqDegSum 1 ω = 4 := by
  rw [sqDegSum, Finset.Icc_self, Finset.sum_singleton, paGraph_one,
    Graph.degree_bouquet 1 (Set.finite_singleton 1), Set.ncard_singleton]
  norm_num

private lemma sqDegSum_eq_sum_numVertices {s : ℕ} (hs : 1 ≤ s) (ω : PAOmega) :
    sqDegSum s ω =
      ∑ v ∈ Finset.Icc 1 (paNumVertices 1 s ω), ((paGraph 1 s ω).degree v : ℝ) ^ 2 := by
  rw [sqDegSum]
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (paNumVertices_le 1 hs ω))
    fun v _ hv ↦ ?_).symm
  rw [paGraph_degree_eq_zero_of_notMem 1 hs ω (by simpa using hv)]
  norm_num

private lemma numCherries_paGraph_one_le_sqDegSum {t : ℕ} (ht : 1 ≤ t) (ω : PAOmega) :
    (numCherries (paGraph 1 t ω) : ℝ) ≤ sqDegSum t ω / 2 := by
  have h1 : (numCherries (paGraph 1 t ω) : ℝ) ≤
      ∑ v ∈ Finset.Icc 1 t, (((paGraph 1 t ω).degree v).choose 2 : ℝ) := by
    exact_mod_cast numCherries_paGraph_le 1 ht ω
  have h2 : ∑ v ∈ Finset.Icc 1 t, (((paGraph 1 t ω).degree v).choose 2 : ℝ) ≤
      ∑ v ∈ Finset.Icc 1 t, ((paGraph 1 t ω).degree v : ℝ) ^ 2 / 2 :=
    Finset.sum_le_sum fun _ _ ↦ nat_choose_two_cast_le_sq_div_two _
  have h3 : (∑ v ∈ Finset.Icc 1 t, ((paGraph 1 t ω).degree v : ℝ) ^ 2 / 2) =
      sqDegSum t ω / 2 := by
    rw [sqDegSum, Finset.sum_div]
  exact h1.trans (h2.trans_eq h3)

private lemma sqDegSum_step_of_coin_le_one {s : ℕ} (hs : 1 ≤ s) {ω : PAOmega}
    (hc : ω (s, 0) ≤ 1) :
    sqDegSum (s + 1) ω - sqDegSum s ω = 2 * pickDeg1 s ω + 2 := by
  let n := paNumVertices 1 s ω
  let u := pickByDegree (paGraph 1 s ω) n s (ω (s, 1))
  have hn_pos : 1 ≤ n := paNumVertices_pos 1 hs ω
  have hn_le : n ≤ s := paNumVertices_le 1 hs ω
  have hu_mem : u ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr (pickByDegree_mem hn_pos s _)
  have hu_le : u ≤ n := (Finset.mem_Icc.mp hu_mem).2
  have hu_in : u ∈ Finset.Icc 1 (s + 1) :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu_mem).1, by omega⟩
  have hn1_in : n + 1 ∈ Finset.Icc 1 (s + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hdeg_n1 : (paGraph 1 s ω).degree (n + 1) = 0 :=
    paGraph_degree_eq_zero_of_notMem 1 hs ω (by simp [n])
  have hdeg_s1 : (paGraph 1 s ω).degree (s + 1) = 0 :=
    paGraph_degree_eq_zero_of_notMem 1 hs ω (by simp only [Set.mem_Icc]; omega)
  have hsum_s : sqDegSum s ω =
      ∑ v ∈ Finset.Icc 1 (s + 1), ((paGraph 1 s ω).degree v : ℝ) ^ 2 := by
    rw [sqDegSum, show Finset.Icc 1 (s + 1) = Finset.Ico 1 (s + 2) from rfl,
      Finset.sum_Ico_succ_top (by omega : 1 ≤ s + 1), hdeg_s1]
    simp; rfl
  have hterm : ∀ v ∈ Finset.Icc 1 (s + 1),
      ((paGraph 1 (s + 1) ω).degree v : ℝ) ^ 2 - ((paGraph 1 s ω).degree v : ℝ) ^ 2 =
        (if v = n + 1 then (1 : ℝ) else 0) +
          (if v = u then 2 * ((paGraph 1 s ω).degree u : ℝ) + 1 else 0) := by
    intro v _
    have hdeg : (paGraph 1 (s + 1) ω).degree v = (paGraph 1 s ω).degree v +
        ((if v = n + 1 then 1 else 0) + (if v = u then 1 else 0)) := by
      simpa [n, u, hc] using paGraph_degree_succ 1 hs v ω
    by_cases hvn : v = n + 1
    · subst hvn
      have hne : n + 1 ≠ u := by omega
      simp [hdeg, hne, hdeg_n1]
    · by_cases hvu : v = u
      · subst hvu
        simp [hdeg, hvn]
        ring
      · simp [hdeg, hvn, hvu]
  rw [hsum_s, sqDegSum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm,
    Finset.sum_add_distrib, Finset.sum_ite_eq' _ (n + 1) (fun _ ↦ (1 : ℝ)), ite_eq_left hn1_in,
    Finset.sum_ite_eq' _ u (fun _ ↦ 2 * ((paGraph 1 s ω).degree u : ℝ) + 1), ite_eq_left hu_in]
  dsimp [pickDeg1, n, u]
  ring

private lemma ae_coin_le_one (s : ℕ) : ∀ᵐ ω ∂paMeasure, ω (s, 0) ≤ 1 := by
  rw [ae_iff]
  have hm : MeasurableSet {x : ℝ | ¬ x ≤ 1} := measurableSet_Iic.compl
  have hpre : {ω : PAOmega | ¬ ω (s, 0) ≤ 1} =
      (fun ω : PAOmega ↦ ω (s, 0)) ⁻¹' {x | ¬ x ≤ 1} := rfl
  have hmap : paMeasure {ω : PAOmega | ¬ ω (s, 0) ≤ 1} = unitUniform {x | ¬ x ≤ 1} := by
    rw [hpre, paMeasure_def, ← Measure.map_apply (measurable_pi_apply (s, 0)) hm,
      Measure.infinitePi_map_eval]
  have hreal : unitUniform.real {x | ¬ x ≤ 1} = 0 := by
    rw [unitUniform_gt_p zero_le_one le_rfl, sub_self]
  rw [hmap]
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
  exact hreal.resolve_right (measure_ne_top _ _)

private lemma measurableSet_paFiltration_paState_pred (p : ℝ) (s : ℕ)
    (P : Graph ℕ ℕ × ℕ → Prop) :
    MeasurableSet[paFiltration s] {ω | P (paState p s ω)} := by
  classical
  let f : PAOmega → ℝ := fun ω ↦ if P (paState p s ω) then (1 : ℝ) else 0
  have hf : FinAdapted (paFiltration s) f :=
    (paState_finAdapted p s).comp fun st ↦ if P st then (1 : ℝ) else 0
  have hmeas := hf.stronglyMeasurable.measurable (measurableSet_singleton (1 : ℝ))
  have heq : f ⁻¹' {1} = {ω | P (paState p s ω)} := by ext ω; simp [f]
  rwa [← heq]

private lemma ae_coord_Ioo (s : ℕ) (j : Fin 4) :
    ∀ᵐ ω ∂paMeasure, ω (s, j) ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  have hpre : {ω : PAOmega | ω (s, j) ∉ Set.Ioo (0 : ℝ) 1} =
      (fun ω : PAOmega ↦ ω (s, j)) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ := rfl
  have hmap : paMeasure {ω : PAOmega | ω (s, j) ∉ Set.Ioo (0 : ℝ) 1} =
      unitUniform (Set.Ioo (0 : ℝ) 1)ᶜ := by
    rw [hpre, paMeasure_def,
      ← Measure.map_apply (measurable_pi_apply (s, j)) measurableSet_Ioo.compl,
      Measure.infinitePi_map_eval]
  rw [hmap, unitUniform_def, Measure.restrict_apply measurableSet_Ioo.compl]
  have hdiff : (Set.Ioo (0 : ℝ) 1)ᶜ ∩ Set.Icc (0 : ℝ) 1 = {0, 1} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioo, Set.mem_Icc,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hnot, h1, h2⟩
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · by_cases hx1 : x = 1
        · exact Or.inr hx1
        · exact absurd ⟨lt_of_le_of_ne h1 (Ne.symm hx0), lt_of_le_of_ne h2 hx1⟩ hnot
    · rintro (rfl | rfl) <;> simp
  rw [hdiff]
  exact (Set.toFinite _).measure_zero volume

private lemma cumDeg_succ_eq {G : Graph ℕ ℕ} {u : ℕ} (hu : 1 ≤ u) :
    cumDeg G u = cumDeg G (u - 1) + G.degree u := by
  rw [cumDeg_def, cumDeg_def]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  simp only [Nat.succ_sub_one]
  exact Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1) _

private lemma cumDeg_paGraph_le (p : ℝ) {s : ℕ} (hs : 1 ≤ s) (v : ℕ) (ω : PAOmega) :
    cumDeg (paGraph p s ω) v ≤ 2 * s := by
  rw [cumDeg_def]
  have h1 : ∑ w ∈ Finset.Icc 1 v, (paGraph p s ω).degree w ≤
      ∑ w ∈ Finset.Icc 1 (max v (paNumVertices p s ω)), (paGraph p s ω).degree w :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (le_max_left _ _))
      fun _ _ _ ↦ Nat.zero_le _
  have h2 : ∑ w ∈ Finset.Icc 1 (max v (paNumVertices p s ω)), (paGraph p s ω).degree w =
      ∑ w ∈ Finset.Icc 1 (paNumVertices p s ω), (paGraph p s ω).degree w := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _))
      fun w _ hw ↦ ?_).symm
    exact paGraph_degree_eq_zero_of_notMem p hs ω (by simpa using hw)
  have hsum := paGraph_sum_degree p hs ω
  rw [cumDeg_def] at hsum
  exact (h1.trans_eq h2).trans_eq hsum

private noncomputable def pickInd (s u : ℕ) (ω : PAOmega) : ℝ :=
  if (cumDeg (paGraph 1 s ω) (u - 1) : ℝ) / (2 * (s : ℝ)) ≤ ω (s, 1) ∧
      ω (s, 1) < (cumDeg (paGraph 1 s ω) u : ℝ) / (2 * (s : ℝ))
  then 1 else 0

private lemma stronglyMeasurable_pickInd (s u : ℕ) :
    StronglyMeasurable[paFiltration (s + 1)] (pickInd s u) := by
  let f_lo : PAOmega → ℝ := fun ω ↦ (cumDeg (paGraph 1 s ω) (u - 1) : ℝ) / (2 * (s : ℝ))
  let f_hi : PAOmega → ℝ := fun ω ↦ (cumDeg (paGraph 1 s ω) u : ℝ) / (2 * (s : ℝ))
  let f_x : PAOmega → ℝ := fun ω ↦ ω (s, 1)
  have hm_lo : Measurable[paFiltration (s + 1)] f_lo := by
    have hfa : FinAdapted (paFiltration (s + 1)) f_lo := by
      have heq : f_lo = fun ω ↦
          (fun st : Graph ℕ ℕ × ℕ ↦ (cumDeg st.1 (u - 1) : ℝ) / (2 * (s : ℝ)))
            (paState 1 s ω) := by
        ext ω; dsimp [f_lo]; rw [paGraph_def]
      rw [heq]
      exact ((paState_finAdapted 1 s).mono (paFiltration.mono (Nat.le_succ s))).comp
        fun st ↦ (cumDeg st.1 (u - 1) : ℝ) / (2 * (s : ℝ))
    exact hfa.stronglyMeasurable.measurable
  have hm_hi : Measurable[paFiltration (s + 1)] f_hi := by
    have hfa : FinAdapted (paFiltration (s + 1)) f_hi := by
      have heq : f_hi = fun ω ↦
          (fun st : Graph ℕ ℕ × ℕ ↦ (cumDeg st.1 u : ℝ) / (2 * (s : ℝ)))
            (paState 1 s ω) := by
        ext ω; dsimp [f_hi]; rw [paGraph_def]
      rw [heq]
      exact ((paState_finAdapted 1 s).mono (paFiltration.mono (Nat.le_succ s))).comp
        fun st ↦ (cumDeg st.1 u : ℝ) / (2 * (s : ℝ))
    exact hfa.stronglyMeasurable.measurable
  have hm_x : Measurable[paFiltration (s + 1)] f_x :=
    measurable_coord_paFiltration (Nat.lt_succ_self s) 1
  have hm_set : MeasurableSet[paFiltration (s + 1)]
      {ω | f_lo ω ≤ f_x ω ∧ f_x ω < f_hi ω} :=
    (measurableSet_le hm_lo hm_x).inter (measurableSet_lt hm_x hm_hi)
  exact stronglyMeasurable_const.ite hm_set stronglyMeasurable_const

private lemma integrable_pickInd (s u : ℕ) : Integrable (pickInd s u) paMeasure := by
  refine Integrable.of_bound
    ((stronglyMeasurable_pickInd s u).mono (paFiltration.le (s + 1))).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp [pickInd]; split_ifs <;> norm_num

private lemma pickDeg1_pow_ae {s : ℕ} (hs : 1 ≤ s) (k : ℕ) (hk : 1 ≤ k) :
    (fun ω ↦ (pickDeg1 s ω) ^ k) =ᵐ[paMeasure] fun ω ↦
      ∑ u ∈ Finset.Icc 1 s, pickInd s u ω * ((paGraph 1 s ω).degree u : ℝ) ^ k := by
  filter_upwards [ae_coord_Ioo s 1] with ω hω
  let n := paNumVertices 1 s ω
  let u₀ := pickByDegree (paGraph 1 s ω) n s (ω (s, 1))
  have hu₀_mem : u₀ ∈ Finset.Icc 1 n :=
    Finset.mem_Icc.mpr (pickByDegree_mem (paNumVertices_pos 1 hs ω) s _)
  have hu₀_s : u₀ ∈ Finset.Icc 1 s :=
    Finset.Icc_subset_Icc_right (paNumVertices_le 1 hs ω) hu₀_mem
  have hsum : ∑ v ∈ Finset.Icc 1 n, (paGraph 1 s ω).degree v = 2 * s := by
    simpa only [← cumDeg_def] using paGraph_sum_degree 1 hs ω
  have hu₀_Ico : ω (s, 1) ∈ Set.Ico ((cumDeg (paGraph 1 s ω) (u₀ - 1) : ℝ) / (2 * (s : ℝ)))
      ((cumDeg (paGraph 1 s ω) u₀ : ℝ) / (2 * (s : ℝ))) :=
    (pickByDegree_eq_iff_mem_Ico hs hsum hu₀_mem hω.1 hω.2).mp rfl
  have hind_u₀ : pickInd s u₀ ω = 1 := by
    dsimp [pickInd]; exact ite_eq_left (Set.mem_Ico.mp hu₀_Ico)
  symm
  rw [Finset.sum_eq_single u₀]
  · rw [hind_u₀, one_mul]; rfl
  · intro u hu hne
    by_cases hun : u ≤ n
    · have hu_mem : u ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1, hun⟩
      have hnot : ¬ ((cumDeg (paGraph 1 s ω) (u - 1) : ℝ) / (2 * (s : ℝ)) ≤ ω (s, 1) ∧
          ω (s, 1) < (cumDeg (paGraph 1 s ω) u : ℝ) / (2 * (s : ℝ))) := by
        intro hIco
        have heq := (pickByDegree_eq_iff_mem_Ico hs hsum hu_mem hω.1 hω.2).mpr hIco
        exact hne heq.symm
      dsimp [pickInd]; rw [ite_eq_right hnot, zero_mul]
    · have h0 : (paGraph 1 s ω).degree u = 0 :=
        paGraph_degree_eq_zero_of_notMem 1 hs ω (by simp only [Set.mem_Icc]; omega)
      rw [h0, Nat.cast_zero, zero_pow (by omega : k ≠ 0), mul_zero]
  · intro hnot; exact absurd hu₀_s hnot

private lemma condExp_pickInd {s : ℕ} (hs : 1 ≤ s) {u : ℕ} (hu : u ∈ Finset.Icc 1 s) :
    paMeasure[pickInd s u | paFiltration s] =ᵐ[paMeasure]
      fun ω ↦ ((paGraph 1 s ω).degree u : ℝ) / (2 * (s : ℝ)) := by
  have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
  have hle_s := paFiltration.le s
  let rhs : PAOmega → ℝ := fun ω ↦ ((paGraph 1 s ω).degree u : ℝ) / (2 * (s : ℝ))
  have hrhs_fin : FinAdapted (paFiltration s) rhs := by
    have heq : rhs = fun ω ↦
        (fun st : Graph ℕ ℕ × ℕ ↦ (st.1.degree u : ℝ) / (2 * (s : ℝ))) (paState 1 s ω) := by
      ext ω; dsimp [rhs]; rw [paGraph_def]
    rw [heq]
    exact (paState_finAdapted 1 s).comp fun st ↦ (st.1.degree u : ℝ) / (2 * (s : ℝ))
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hle_s (integrable_pickInd s u)
    (fun _ _ _ ↦ (hrhs_fin.integrable_paMeasure hle_s).integrableOn) (fun A hA _ ↦ ?_)
    hrhs_fin.stronglyMeasurable.aestronglyMeasurable
  let S : Finset (ℕ × ℕ) := Finset.Icc 0 (2 * s) ×ˢ Finset.Icc 0 (2 * s)
  let Phi : PAOmega → ℕ × ℕ := fun ω ↦ (cumDeg (paGraph 1 s ω) (u - 1), cumDeg (paGraph 1 s ω) u)
  have hPhi_mem : ∀ ω, Phi ω ∈ S := fun ω ↦ Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, cumDeg_paGraph_le 1 hs (u - 1) ω⟩,
     Finset.mem_Icc.mpr ⟨Nat.zero_le _, cumDeg_paGraph_le 1 hs u ω⟩⟩
  have hmPhi : ∀ ab : ℕ × ℕ, MeasurableSet[paFiltration s] {ω | Phi ω = ab} := fun ab ↦ by
    simpa only [Phi, paGraph_def] using measurableSet_paFiltration_paState_pred 1 s
      fun st ↦ (cumDeg st.1 (u - 1), cumDeg st.1 u) = ab
  have hpart : ∀ (g : PAOmega → ℝ), Integrable g paMeasure →
      ∫ ω in A, g ω ∂paMeasure =
        ∑ ab ∈ S, ∫ ω in A ∩ {ω' | Phi ω' = ab}, g ω ∂paMeasure := by
    intro g hg
    have hdisj : (S : Set (ℕ × ℕ)).PairwiseDisjoint (fun ab ↦ A ∩ {ω' | Phi ω' = ab}) := by
      intro _ _ _ _ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]
      rintro ω ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2)
    have hunion : A = ⋃ ab ∈ S, A ∩ {ω' | Phi ω' = ab} := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun h ↦ ⟨Phi ω, hPhi_mem ω, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
    conv_lhs => rw [hunion]
    exact integral_biUnion_finset S (fun ab _ ↦ (hle_s _ hA).inter (hle_s _ (hmPhi ab)))
      hdisj (fun _ _ ↦ hg.integrableOn)
  rw [hpart _ (hrhs_fin.integrable_paMeasure hle_s), hpart _ (integrable_pickInd s u)]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
  let Aab := A ∩ {ω' | Phi ω' = (a, b)}
  have hAab_meas : MeasurableSet[paFiltration s] Aab := hA.inter (hmPhi (a, b))
  rcases Set.eq_empty_or_nonempty Aab with hne | ⟨ω₀, hω₀⟩
  · simp [Aab, hne]
  have hPhi₀ := Prod.ext_iff.mp hω₀.2
  have hstep₀ : cumDeg (paGraph 1 s ω₀) u =
      cumDeg (paGraph 1 s ω₀) (u - 1) + (paGraph 1 s ω₀).degree u := cumDeg_succ_eq hu1
  have hab : a ≤ b := by dsimp [Phi] at hPhi₀; omega
  have hb_le : b ≤ 2 * s := by
    have := cumDeg_paGraph_le 1 hs u ω₀
    dsimp [Phi] at hPhi₀; omega
  have hrhs_eq : Set.EqOn rhs (fun _ ↦ ((b : ℝ) - (a : ℝ)) / (2 * (s : ℝ))) Aab := by
    intro ω hω
    have hPhi := Prod.ext_iff.mp hω.2
    have hstep := cumDeg_succ_eq (G := paGraph 1 s ω) hu1
    have hdeg_nat : (paGraph 1 s ω).degree u = b - a := by dsimp [Phi] at hPhi; omega
    have hdeg_real : ((paGraph 1 s ω).degree u : ℝ) = (b : ℝ) - (a : ℝ) := by
      rw [hdeg_nat, Nat.cast_sub hab]
    dsimp only [rhs]; rw [hdeg_real]
  let Ico_ab : Set ℝ := Set.Ico ((a : ℝ) / (2 * (s : ℝ))) ((b : ℝ) / (2 * (s : ℝ)))
  have hlhs_eq : Set.EqOn (pickInd s u)
      (((fun ω' : PAOmega ↦ ω' (s, 1)) ⁻¹' Ico_ab).indicator (fun _ ↦ (1 : ℝ))) Aab := by
    intro ω hω
    have hPhi := Prod.ext_iff.mp hω.2
    dsimp only [Phi] at hPhi
    dsimp only [pickInd, Ico_ab]
    rw [hPhi.1, hPhi.2]
    by_cases hc : (a : ℝ) / (2 * (s : ℝ)) ≤ ω (s, 1) ∧ ω (s, 1) < (b : ℝ) / (2 * (s : ℝ))
    · rw [ite_eq_left hc]
      exact (Set.indicator_of_mem (s := (fun ω' : PAOmega ↦ ω' (s, 1)) ⁻¹' Ico_ab)
        (f := fun _ ↦ (1 : ℝ)) (Set.mem_preimage.mpr (Set.mem_Ico.mpr hc))).symm
    · rw [ite_eq_right hc]
      exact (Set.indicator_of_notMem (s := (fun ω' : PAOmega ↦ ω' (s, 1)) ⁻¹' Ico_ab)
        (f := fun _ ↦ (1 : ℝ))
        (fun h ↦ hc (Set.mem_Ico.mp (Set.mem_preimage.mp h)))).symm
  have hinter_eq : Aab ∩ (fun ω' : PAOmega ↦ ω' (s, 1)) ⁻¹' Ico_ab =
      Aab ∩ {ω' | ω' (s, 0) ∈ Set.univ} ∩ {ω' | ω' (s, 1) ∈ Ico_ab} ∩
        {ω' | ω' (s, 2) ∈ Set.univ} := by
    ext ω; simp
  have ha0 : (0 : ℝ) ≤ (a : ℝ) / (2 * (s : ℝ)) := by positivity
  have hs_pos : (0 : ℝ) < 2 * (s : ℝ) := by positivity
  have hab_div : (a : ℝ) / (2 * (s : ℝ)) ≤ (b : ℝ) / (2 * (s : ℝ)) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hs_pos.le
  have hb1 : (b : ℝ) / (2 * (s : ℝ)) ≤ 1 := (div_le_one hs_pos).mpr (by exact_mod_cast hb_le)
  have hm_ico : MeasurableSet Ico_ab := measurableSet_Ico
  rw [setIntegral_congr_fun (hle_s _ hAab_meas) hrhs_eq,
    setIntegral_congr_fun (hle_s _ hAab_meas) hlhs_eq,
    setIntegral_const, smul_eq_mul,
    setIntegral_indicator ((measurable_pi_apply (s, 1)) hm_ico),
    setIntegral_const, smul_eq_mul, mul_one, hinter_eq,
    paMeasure_inter_step_events s hAab_meas MeasurableSet.univ hm_ico MeasurableSet.univ,
    probReal_univ, mul_one, mul_one, unitUniform_Ico ha0 hab_div hb1]
  ring

private lemma condExp_sum_finset {ι : Type*} (I : Finset ι) (f : ι → PAOmega → ℝ)
    (ℱ : MeasurableSpace PAOmega) (hf : ∀ u ∈ I, Integrable (f u) paMeasure) :
    Integrable (fun ω ↦ ∑ u ∈ I, f u ω) paMeasure ∧
      paMeasure[fun ω ↦ ∑ u ∈ I, f u ω | ℱ] =ᵐ[paMeasure]
        fun ω ↦ ∑ u ∈ I, paMeasure[f u | ℱ] ω := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I' ha ih =>
    have ha_int : Integrable (f a) paMeasure := hf a (Finset.mem_insert_self a I')
    have hI'_int : ∀ u ∈ I', Integrable (f u) paMeasure :=
      fun u hu ↦ hf u (Finset.mem_insert_of_mem hu)
    obtain ⟨hsum_int, hsum_ce⟩ := ih hI'_int
    have hfn : (fun ω ↦ ∑ u ∈ insert a I', f u ω) = f a + fun ω ↦ ∑ u ∈ I', f u ω := by
      ext ω; exact Finset.sum_insert ha
    refine ⟨hfn ▸ ha_int.add hsum_int, ?_⟩
    rw [hfn]
    filter_upwards [condExp_add ha_int hsum_int ℱ, hsum_ce] with ω hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]

private lemma integrable_pickDeg1_pow {s : ℕ} (hs : 1 ≤ s) (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun ω ↦ (pickDeg1 s ω) ^ k) paMeasure := by
  have hterm : ∀ u ∈ Finset.Icc 1 s,
      Integrable (fun ω ↦ pickInd s u ω * ((paGraph 1 s ω).degree u : ℝ) ^ k) paMeasure := by
    intro u _
    have hg_fin : FinAdapted (paFiltration s) (fun ω ↦ ((paGraph 1 s ω).degree u : ℝ) ^ k) := by
      have heq : (fun ω ↦ ((paGraph 1 s ω).degree u : ℝ) ^ k) =
          fun ω ↦ ((paState 1 s ω).1.degree u : ℝ) ^ k := by ext ω; rw [paGraph_def]
      rw [heq]
      exact (paState_finAdapted 1 s).comp fun st ↦ (st.1.degree u : ℝ) ^ k
    exact (hg_fin.integrable_paMeasure (paFiltration.le s)).bdd_mul (c := 1)
      ((stronglyMeasurable_pickInd s u).mono (paFiltration.le (s + 1))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; dsimp [pickInd]; split_ifs <;> norm_num)
  exact (condExp_sum_finset (Finset.Icc 1 s) _ (paFiltration s) hterm).1.congr
    (pickDeg1_pow_ae hs k hk).symm

private lemma condExp_pickDeg1_pow {s : ℕ} (hs : 1 ≤ s) (k : ℕ) (hk : 1 ≤ k) :
    paMeasure[fun ω ↦ (pickDeg1 s ω) ^ k | paFiltration s] =ᵐ[paMeasure]
      fun ω ↦ (∑ u ∈ Finset.Icc 1 s, ((paGraph 1 s ω).degree u : ℝ) ^ (k + 1)) / (2 * (s : ℝ)) := by
  let g : ℕ → PAOmega → ℝ := fun u ω ↦ ((paGraph 1 s ω).degree u : ℝ) ^ k
  have hg_fin : ∀ u, FinAdapted (paFiltration s) (g u) := fun u ↦ by
    have heq : g u = fun ω ↦ ((paState 1 s ω).1.degree u : ℝ) ^ k := by
      ext ω; dsimp [g]; rw [paGraph_def]
    rw [heq]
    exact (paState_finAdapted 1 s).comp fun st ↦ (st.1.degree u : ℝ) ^ k
  have hterm_int : ∀ u ∈ Finset.Icc 1 s,
      Integrable (fun ω ↦ pickInd s u ω * g u ω) paMeasure := fun u _ ↦
    ((hg_fin u).integrable_paMeasure (paFiltration.le s)).bdd_mul (c := 1)
      ((stronglyMeasurable_pickInd s u).mono (paFiltration.le (s + 1))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; dsimp [pickInd]; split_ifs <;> norm_num)
  have hsum_ce := (condExp_sum_finset (Finset.Icc 1 s)
    (fun u ω ↦ pickInd s u ω * g u ω) (paFiltration s) hterm_int).2
  have hterm_ce : ∀ u ∈ Finset.Icc 1 s,
      paMeasure[fun ω ↦ pickInd s u ω * g u ω | paFiltration s] =ᵐ[paMeasure]
        fun ω ↦ ((paGraph 1 s ω).degree u : ℝ) ^ (k + 1) / (2 * (s : ℝ)) := by
    intro u hu
    have hmul_ce := condExp_mul_of_stronglyMeasurable_right ((hg_fin u).stronglyMeasurable)
      (hterm_int u hu) (integrable_pickInd s u)
    filter_upwards [hmul_ce, condExp_pickInd hs hu] with ω hm hind
    change paMeasure[pickInd s u * g u | paFiltration s] ω = _
    rw [hm, Pi.mul_apply, hind]
    dsimp [g]; rw [pow_succ]; ring
  have hall_ce : ∀ᵐ ω ∂paMeasure, ∀ u ∈ Finset.Icc 1 s,
      paMeasure[fun ω' ↦ pickInd s u ω' * g u ω' | paFiltration s] ω =
        ((paGraph 1 s ω).degree u : ℝ) ^ (k + 1) / (2 * (s : ℝ)) :=
    (ae_ball_iff (Finset.Icc 1 s).countable_toSet).mpr fun u hu ↦ hterm_ce u hu
  filter_upwards [condExp_congr_ae (pickDeg1_pow_ae hs k hk), hsum_ce, hall_ce] with ω hc hs_ce ha
  rw [hc, hs_ce, Finset.sum_div]
  exact Finset.sum_congr rfl fun u hu ↦ ha u hu

private lemma condExp_pickDeg1_succ {s : ℕ} (hs : 1 ≤ s) :
    paMeasure[pickDeg1 s | paFiltration s] =ᵐ[paMeasure]
      fun ω ↦ sqDegSum s ω / (2 * (s : ℝ)) := by
  filter_upwards [condExp_pickDeg1_pow hs 1 le_rfl] with ω hω
  simpa [sqDegSum] using hω

private lemma condExp_pickDeg1_sq_succ {s : ℕ} (hs : 1 ≤ s) :
    paMeasure[fun ω ↦ (pickDeg1 s ω) ^ 2 | paFiltration s] =ᵐ[paMeasure]
      fun ω ↦ (∑ v ∈ Finset.Icc 1 s, ((paGraph 1 s ω).degree v : ℝ) ^ 3) / (2 * (s : ℝ)) := by
  filter_upwards [condExp_pickDeg1_pow hs 2 (by omega)] with ω hω
  simpa using hω

private noncomputable def sqDegMart (k : ℕ) (ω : PAOmega) : ℝ :=
  sqDegSum (k + 1) ω / ((k + 1 : ℕ) : ℝ) -
    2 * ∑ r ∈ Finset.range k, (1 : ℝ) / ((r + 2 : ℕ) : ℝ)

private def shiftedOneFiltration : Filtration ℕ (inferInstance : MeasurableSpace PAOmega) where
  seq k := paFiltration (k + 1)
  mono' _ _ h := paFiltration.mono (Nat.add_le_add_right h 1)
  le' k := paFiltration.le (k + 1)

private lemma finAdapted_sqDegSum (s : ℕ) :
    FinAdapted (paFiltration s) (sqDegSum s) := by
  have heq : sqDegSum s = fun ω ↦ (fun st : Graph ℕ ℕ × ℕ ↦
      ∑ v ∈ Finset.Icc 1 s, (st.1.degree v : ℝ) ^ 2) (paState 1 s ω) := by
    ext ω; simp [sqDegSum, paGraph_def]
  rw [heq]
  exact (paState_finAdapted 1 s).comp
    fun st : Graph ℕ ℕ × ℕ ↦ ∑ v ∈ Finset.Icc 1 s, (st.1.degree v : ℝ) ^ 2

private lemma finAdapted_sqDegMart (k : ℕ) :
    FinAdapted (shiftedOneFiltration k) (sqDegMart k) := by
  change FinAdapted (paFiltration (k + 1)) (sqDegMart k)
  have heq : sqDegMart k = fun ω ↦ (fun x : ℝ ↦
      x / ((k + 1 : ℕ) : ℝ) - 2 * ∑ r ∈ Finset.range k, (1 : ℝ) / ((r + 2 : ℕ) : ℝ))
      (sqDegSum (k + 1) ω) := rfl
  rw [heq]
  exact (finAdapted_sqDegSum (k + 1)).comp fun x : ℝ ↦
    x / ((k + 1 : ℕ) : ℝ) - 2 * ∑ r ∈ Finset.range k, (1 : ℝ) / ((r + 2 : ℕ) : ℝ)

private lemma sqDegMart_step_of_coin_le_one (k : ℕ) {ω : PAOmega} (hc : ω (k + 1, 0) ≤ 1) :
    sqDegMart (k + 1) ω - sqDegMart k ω =
      (2 * pickDeg1 (k + 1) ω - sqDegSum (k + 1) ω / ((k + 1 : ℕ) : ℝ)) /
        ((k + 2 : ℕ) : ℝ) := by
  have hs_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs1_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep := sqDegSum_step_of_coin_le_one (by omega : 1 ≤ k + 1) hc
  have hstep' : sqDegSum (k + 2) ω = sqDegSum (k + 1) ω + 2 * pickDeg1 (k + 1) ω + 2 := by
    linarith [hstep]
  dsimp only [sqDegMart]
  rw [Finset.sum_range_succ, show k + 1 + 1 = k + 2 from rfl, hstep']
  field_simp [hs_pos.ne', hs1_pos.ne']
  push_cast
  ring

private lemma martingale_sqDegMart :
    Martingale sqDegMart shiftedOneFiltration paMeasure := by
  have hadp : StronglyAdapted shiftedOneFiltration sqDegMart :=
    fun k ↦ (finAdapted_sqDegMart k).stronglyMeasurable
  have hint : ∀ k, Integrable (sqDegMart k) paMeasure :=
    fun k ↦ (finAdapted_sqDegMart k).integrable_paMeasure (shiftedOneFiltration.le k)
  refine martingale_nat hadp hint fun k ↦ ?_
  let s := k + 1
  have hs1 : 1 ≤ s := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let Δ₁ : PAOmega → ℝ := fun ω ↦
    (2 * pickDeg1 s ω - sqDegSum s ω / (s : ℝ)) / ((s + 1 : ℕ) : ℝ)
  have hdiff_ae : (fun ω ↦ sqDegMart (k + 1) ω - sqDegMart k ω) =ᵐ[paMeasure] Δ₁ := by
    filter_upwards [ae_coin_le_one s] with ω hc
    exact sqDegMart_step_of_coin_le_one k hc
  have hpick_int : Integrable (pickDeg1 s) paMeasure := by
    simpa using integrable_pickDeg1_pow hs1 1 le_rfl
  have hsq_sm : StronglyMeasurable[paFiltration s] (sqDegSum s) :=
    (finAdapted_sqDegSum s).stronglyMeasurable
  have hsq_int : Integrable (sqDegSum s) paMeasure :=
    (finAdapted_sqDegSum s).integrable_paMeasure (paFiltration.le s)
  have hΔ₁_eq : Δ₁ = (2 / ((s + 1 : ℕ) : ℝ)) • pickDeg1 s -
      (1 / ((s : ℝ) * ((s + 1 : ℕ) : ℝ))) • sqDegSum s := by
    ext ω; dsimp only [Δ₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hΔ₁_ce : paMeasure[Δ₁ | shiftedOneFiltration k] =ᵐ[paMeasure] 0 := by
    change paMeasure[Δ₁ | paFiltration s] =ᵐ[paMeasure] 0
    rw [hΔ₁_eq]
    filter_upwards [condExp_sub (hpick_int.smul (2 / ((s + 1 : ℕ) : ℝ)))
        (hsq_int.smul (1 / ((s : ℝ) * ((s + 1 : ℕ) : ℝ)))) (paFiltration s),
      condExp_smul (2 / ((s + 1 : ℕ) : ℝ)) (pickDeg1 s) (paFiltration s),
      condExp_smul (1 / ((s : ℝ) * ((s + 1 : ℕ) : ℝ))) (sqDegSum s) (paFiltration s),
      condExp_pickDeg1_succ hs1] with ω hsub hsm1 hsm2 hpick
    rw [hsub, Pi.sub_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hpick, condExp_of_stronglyMeasurable (paFiltration.le s) hsq_sm hsq_int]
    simp only [Pi.zero_apply]
    field_simp [hs_pos.ne', hs1_pos.ne']
    ring
  filter_upwards [condExp_sub (hint (k + 1)) (hint k) (shiftedOneFiltration k),
    condExp_congr_ae hdiff_ae, hΔ₁_ce] with ω hsub hcong hzero
  have hfix : paMeasure[sqDegMart k | shiftedOneFiltration k] ω = sqDegMart k ω :=
    congr_fun (condExp_of_stronglyMeasurable (shiftedOneFiltration.le k) (hadp k) (hint k)) ω
  have hcong' : paMeasure[sqDegMart (k + 1) - sqDegMart k | shiftedOneFiltration k] ω =
      paMeasure[Δ₁ | shiftedOneFiltration k] ω := hcong
  have h1 : paMeasure[sqDegMart (k + 1) | shiftedOneFiltration k] ω - sqDegMart k ω = 0 := by
    rw [← hfix, ← Pi.sub_apply, ← hsub, hcong', hzero, Pi.zero_apply]
  linarith

private lemma harmonic_ico_le_log_add_one {m : ℕ} (hm : 1 ≤ m) :
    ∑ s ∈ Finset.Ico 1 m, (1 : ℝ) / (s : ℝ) ≤ Real.log (m : ℝ) + 1 := by
  have hstrong : ∀ r : ℕ, 1 ≤ r →
      ∑ s ∈ Finset.Ico 1 (r + 1), (1 : ℝ) / (s : ℝ) ≤ Real.log (r : ℝ) + 1 := by
    intro r hr
    induction hr with
    | refl => simp
    | @step q hq ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ q + 1)]
      have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by linarith
      have hd := Real.log_le_sub_one_of_pos (div_pos hq0 hq1)
      rw [Real.log_div hq0.ne' hq1.ne'] at hd
      have hdiv : (q : ℝ) / ((q : ℝ) + 1) - 1 = -(1 / ((q : ℝ) + 1)) := by
        field_simp [hq1.ne']; ring
      push_cast at ih ⊢
      linarith
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.le_succ m))
    fun _ _ _ ↦ by positivity).trans (hstrong m hm)

/-- Freedman martingale tail bound at `p = 1`: for `t ≥ 3`,
`paMeasure.real {ω | (40 * constCp 1 + 4) * t * (Real.log t)^2 < numCherries (paGraph 1 t ω)} ≤`
`3 * t^(-9)`. -/
private lemma cherries_p_one_upper_tail {t : ℕ} (ht : 3 ≤ t) :
    paMeasure.real {ω |
      (40 * constCp 1 + 4) * (t : ℝ) * (Real.log (t : ℝ)) ^ 2 <
        (numCherries (paGraph 1 t ω) : ℝ)} ≤
      3 * (t : ℝ) ^ (-9 : ℝ) := by
  have ht1 : 1 ≤ t := by omega
  have ht2 : 2 ≤ t := by omega
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
  let K₀ : ℝ := constCp 1
  let L : ℝ := Real.log (t : ℝ)
  have hK₀_pos : 0 < K₀ := constCp_pos zero_le_one le_rfl
  have hlog3 : 1 < Real.log (3 : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
  have hL_gt1 : 1 < L := hlog3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast ht))
  let GoodStep : ℕ → PAOmega → Prop := fun k ω ↦
    k + 1 < t ∧ ∀ r ∈ Finset.Icc 1 (k + 1), ∀ v ∈ Finset.Icc 1 r,
      ((paGraph 1 r ω).degree v : ℝ) ≤ K₀ * (r : ℝ) ^ (cp 1) * L / (v : ℝ) ^ (cp 1)
  let H : ℕ → PAOmega → ℝ := fun n ω ↦ match n with
    | 0 => 0
    | k + 1 => if GoodStep k ω then 1 else 0
  let M : ℕ → PAOmega → ℝ := martingaleTransform H sqDegMart
  let ℱ₀ := shiftedOneFiltration
  have hH_sm : ∀ k : ℕ, StronglyMeasurable[ℱ₀ k] (H (k + 1)) := fun k ↦ by
    classical
    by_cases hk : k + 1 < t
    · have hmeas_r : ∀ r ∈ Finset.Icc 1 (k + 1), MeasurableSet[ℱ₀ k] {ω : PAOmega |
          ∀ v ∈ Finset.Icc 1 r, ((paGraph 1 r ω).degree v : ℝ) ≤
            K₀ * (r : ℝ) ^ (cp 1) * L / (v : ℝ) ^ (cp 1)} := fun r hr ↦ by
        have hm : MeasurableSet[paFiltration r] {ω : PAOmega |
            ∀ v ∈ Finset.Icc 1 r, ((paGraph 1 r ω).degree v : ℝ) ≤
              K₀ * (r : ℝ) ^ (cp 1) * L / (v : ℝ) ^ (cp 1)} := by
          simpa only [paGraph_def] using measurableSet_paFiltration_paState_pred 1 r
            fun st ↦ ∀ v ∈ Finset.Icc 1 r, (st.1.degree v : ℝ) ≤
              K₀ * (r : ℝ) ^ (cp 1) * L / (v : ℝ) ^ (cp 1)
        exact paFiltration.mono (Finset.mem_Icc.mp hr).2 _ hm
      have hG_meas : MeasurableSet[ℱ₀ k] {ω : PAOmega | GoodStep k ω} := by
        rw [show {ω : PAOmega | GoodStep k ω} = ⋂ r ∈ Finset.Icc 1 (k + 1),
            {ω : PAOmega | ∀ v ∈ Finset.Icc 1 r, ((paGraph 1 r ω).degree v : ℝ) ≤
              K₀ * (r : ℝ) ^ (cp 1) * L / (v : ℝ) ^ (cp 1)} by
          ext ω; simp [GoodStep, hk]]
        exact Finset.measurableSet_biInter _ hmeas_r
      exact stronglyMeasurable_const.ite hG_meas stronglyMeasurable_const
    · have heq : H (k + 1) = fun _ ↦ (0 : ℝ) := by ext ω; simp [H, GoodStep, hk]
      rw [heq]; exact stronglyMeasurable_const
  have hM_mart : Martingale M ℱ₀ paMeasure :=
    martingale_sqDegMart.martingaleTransform_of_bdd (R := fun _ ↦ 1) hH_sm
      fun k ↦ ae_of_all _ fun ω ↦ by dsimp [H]; split_ifs <;> norm_num
  have hB_s_deg : ∀ {s : ℕ} {ω : PAOmega}, 1 ≤ s →
      (∀ v ∈ Finset.Icc 1 s, ((paGraph 1 s ω).degree v : ℝ) ≤
        K₀ * (s : ℝ) ^ (cp 1) * L / (v : ℝ) ^ (cp 1)) →
      ∀ v ∈ Finset.Icc 1 s,
        ((paGraph 1 s ω).degree v : ℝ) ≤ K₀ * (s : ℝ) ^ (cp 1) * L := by
    intro s ω hs hdeg v hv
    have hv1 : (1 : ℝ) ≤ v := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hv).1
    have hvcp : 1 ≤ (v : ℝ) ^ (cp 1) :=
      Real.one_le_rpow hv1 (cp_pos (by norm_num : (1 : ℝ) < 2)).le
    have h1 := hdeg v hv
    exact h1.trans (div_le_self (by positivity) hvcp)
  have hsqDegSum_le : ∀ {s : ℕ} {ω : PAOmega}, 1 ≤ s →
      (∀ v ∈ Finset.Icc 1 s, ((paGraph 1 s ω).degree v : ℝ) ≤
        K₀ * (s : ℝ) ^ (cp 1) * L) →
      sqDegSum s ω ≤ (K₀ * (s : ℝ) ^ (cp 1) * L) * (2 * (s : ℝ)) := by
    intro s ω hs hdeg
    have hsum_deg : ∑ v ∈ Finset.Icc 1 s, ((paGraph 1 s ω).degree v : ℝ) = 2 * (s : ℝ) := by
      have hsub : ∑ v ∈ Finset.Icc 1 (paNumVertices 1 s ω), ((paGraph 1 s ω).degree v : ℝ) =
          ∑ v ∈ Finset.Icc 1 s, ((paGraph 1 s ω).degree v : ℝ) :=
        Finset.sum_subset (Finset.Icc_subset_Icc_right (paNumVertices_le 1 hs ω))
          fun v _ hv ↦ by simp [paGraph_degree_eq_zero_of_notMem 1 hs ω (by simpa using hv)]
      rw [← hsub, ← Nat.cast_sum, ← cumDeg_def, paGraph_sum_degree 1 hs ω]
      push_cast; ring
    calc sqDegSum s ω
        ≤ ∑ v ∈ Finset.Icc 1 s, (K₀ * (s : ℝ) ^ (cp 1) * L) * ((paGraph 1 s ω).degree v : ℝ) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hdeg v hv) (Nat.cast_nonneg _)
      _ = (K₀ * (s : ℝ) ^ (cp 1) * L) *
            ∑ v ∈ Finset.Icc 1 s, ((paGraph 1 s ω).degree v : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = (K₀ * (s : ℝ) ^ (cp 1) * L) * (2 * (s : ℝ)) := by rw [hsum_deg]
  let b : ℝ := 2 * K₀ * L
  have hb_inc : ∀ k : ℕ, ∀ᵐ ω ∂paMeasure, |M (k + 1) ω - M k ω| ≤ b := by
    intro k
    filter_upwards [ae_coin_le_one (k + 1)] with ω hc
    let s := k + 1
    have hs1 : 1 ≤ s := by omega
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
    have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [martingaleTransform_sub_prev, smul_eq_mul]
    dsimp [H]
    split_ifs with hgood
    · have hXdiff := sqDegMart_step_of_coin_le_one k hc
      have hdeg_B := hB_s_deg hs1 (hgood.2 s (Finset.mem_Icc.mpr ⟨hs1, le_rfl⟩))
      let B := K₀ * (s : ℝ) ^ (cp 1) * L
      have hpick_le : pickDeg1 s ω ≤ B := by
        have hmem := pickByDegree_mem (G := paGraph 1 s ω) (paNumVertices_pos 1 hs1 ω) s (ω (s, 1))
        exact hdeg_B _ (Finset.mem_Icc.mpr ⟨hmem.1, hmem.2.trans (paNumVertices_le 1 hs1 ω)⟩)
      have hsq_le : sqDegSum s ω / (s : ℝ) ≤ 2 * B := by
        rw [div_le_iff₀ hs_pos]
        exact (hsqDegSum_le hs1 hdeg_B).trans_eq (by ring)
      have hp_nonneg : 0 ≤ 2 * pickDeg1 s ω := by dsimp [pickDeg1]; positivity
      have hsq_nonneg : 0 ≤ sqDegSum s ω / (s : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hs_pos.le
      have habs : |2 * pickDeg1 s ω - sqDegSum s ω / (s : ℝ)| ≤ 2 * B := by
        rw [abs_le]; constructor <;> linarith
      have hscp_le : (s : ℝ) ^ (cp 1) ≤ ((s + 1 : ℕ) : ℝ) := by
        have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs1
        have hcp1 : cp 1 ≤ (1 : ℝ) := cp_le_one zero_le_one
        exact (Real.rpow_le_rpow_of_exponent_le hs_ge1 hcp1).trans
          (by rw [Real.rpow_one]; push_cast; linarith)
      have hB_div : 2 * B / ((s + 1 : ℕ) : ℝ) ≤ b := by
        rw [div_le_iff₀ hs1_pos]
        calc 2 * B = (2 * K₀ * L) * (s : ℝ) ^ (cp 1) := by dsimp [B]; ring
          _ ≤ b * ((s + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hscp_le (by positivity)
      rw [one_mul, hXdiff, abs_div, abs_of_pos hs1_pos]
      exact (div_le_div_of_nonneg_right habs hs1_pos.le).trans hB_div
    · rw [zero_mul, abs_zero]; positivity
  let v_pqv : ℝ := 32 * K₀ ^ 2 * L ^ 3
  have hv_pqv_pos : 0 < v_pqv := by positivity
  have hpqv_step : ∀ k : ℕ, ∀ᵐ ω ∂paMeasure,
      paMeasure[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ₀ k] ω ≤
        if k + 1 < t then 16 * K₀ ^ 2 * L ^ 2 / ((k + 1 : ℕ) : ℝ) else 0 := by
    intro k
    by_cases hk : k + 1 < t
    · rw [ite_eq_left hk]
      let s := k + 1
      have hs1 : 1 ≤ s := by omega
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
      have hs1_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      let c₁ : ℝ := 8 / ((s + 1 : ℕ) : ℝ) ^ 2
      let c₂ : ℝ := 2 / ((s : ℝ) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 2)
      let g : PAOmega → ℝ := fun ω' ↦ c₁ * (pickDeg1 s ω') ^ 2 + c₂ * (sqDegSum s ω') ^ 2
      have hpt_sq : (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) ≤ᵐ[paMeasure] H (k + 1) * g := by
        filter_upwards [ae_coin_le_one s] with ω' hc
        dsimp only [Pi.mul_apply]
        rw [martingaleTransform_sub_prev, smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow]
        have hH_sq : H (k + 1) ω' ^ 2 = H (k + 1) ω' := by dsimp [H]; split_ifs <;> norm_num
        rw [hH_sq]
        refine mul_le_mul_of_nonneg_left ?_ (by dsimp [H]; split_ifs <;> norm_num)
        have hXdiff := sqDegMart_step_of_coin_le_one k hc
        rw [hXdiff]
        let a := 2 * pickDeg1 s ω' / ((s + 1 : ℕ) : ℝ)
        let d := sqDegSum s ω' / ((s : ℝ) * ((s + 1 : ℕ) : ℝ))
        have hsplit :
            (2 * pickDeg1 s ω' - sqDegSum s ω' / (s : ℝ)) / ((s + 1 : ℕ) : ℝ) = a - d := by
          dsimp [a, d]
          field_simp [hs_pos.ne', hs1_pos.ne']
        have hsq2 : (a - d) ^ 2 ≤ 2 * a ^ 2 + 2 * d ^ 2 := by
          linarith [sq_nonneg (a + d),
            show (a - d) ^ 2 + (a + d) ^ 2 = 2 * a ^ 2 + 2 * d ^ 2 by ring]
        rw [hsplit]
        refine hsq2.trans_eq ?_
        dsimp [g, a, d, c₁, c₂]; ring
      have hleft_int : Integrable (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) paMeasure :=
        (MemLp.of_bound
          ((((hM_mart.stronglyAdapted (k + 1)).mono (ℱ₀.le (k + 1))).sub
            ((hM_mart.stronglyAdapted k).mono (ℱ₀.le k))).aestronglyMeasurable) b
          ((hb_inc k).mono fun ω' hω' ↦ by
            rw [Pi.sub_apply, Real.norm_eq_abs]; exact hω')).integrable_norm_pow (by norm_num)
      have hpick_sq_int : Integrable (fun ω' ↦ (pickDeg1 s ω') ^ 2) paMeasure :=
        integrable_pickDeg1_pow hs1 2 (by omega)
      have hsq_sq_sm : StronglyMeasurable[ℱ₀ k] (fun ω' ↦ (sqDegSum s ω') ^ 2) :=
        ((finAdapted_sqDegSum s).comp fun x : ℝ ↦ x ^ 2).stronglyMeasurable
      have hsq_sq_int : Integrable (fun ω' ↦ (sqDegSum s ω') ^ 2) paMeasure :=
        ((finAdapted_sqDegSum s).comp (fun x : ℝ ↦ x ^ 2)).integrable_paMeasure
          (paFiltration.le s)
      have hg_int : Integrable g paMeasure :=
        (hpick_sq_int.const_mul c₁).add (hsq_sq_int.const_mul c₂)
      have hHg_int : Integrable (H (k + 1) * g) paMeasure :=
        hg_int.bdd_mul (c := 1) ((hH_sm k).mono (ℱ₀.le k)).aestronglyMeasurable
          (ae_of_all _ fun ω' ↦ by rw [Real.norm_eq_abs]; dsimp [H]; split_ifs <;> norm_num)
      have hg_ce : paMeasure[g | ℱ₀ k] =ᵐ[paMeasure] fun ω ↦
          c₁ * ((∑ v ∈ Finset.Icc 1 s, ((paGraph 1 s ω).degree v : ℝ) ^ 3) / (2 * (s : ℝ))) +
            c₂ * (sqDegSum s ω) ^ 2 := by
        change paMeasure[g | paFiltration s] =ᵐ[paMeasure] _
        filter_upwards [condExp_add (hpick_sq_int.smul c₁) (hsq_sq_int.smul c₂) (paFiltration s),
          condExp_smul c₁ (fun ω' ↦ (pickDeg1 s ω') ^ 2) (paFiltration s),
          condExp_smul c₂ (fun ω' ↦ (sqDegSum s ω') ^ 2) (paFiltration s),
          condExp_pickDeg1_sq_succ hs1] with ω hadd hsm1 hsm2 hpk
        have hg_eq : g = c₁ • (fun ω' ↦ (pickDeg1 s ω') ^ 2) +
            c₂ • (fun ω' ↦ (sqDegSum s ω') ^ 2) := rfl
        rw [hg_eq, hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, hpk,
          condExp_of_stronglyMeasurable (paFiltration.le s) hsq_sq_sm hsq_sq_int]
      filter_upwards [condExp_mono hleft_int hHg_int hpt_sq,
        condExp_mul_of_stronglyMeasurable_left (hH_sm k) hHg_int hg_int, hg_ce] with ω hle hp hgc
      rw [hp, Pi.mul_apply] at hle
      refine hle.trans ?_
      dsimp [H]
      split_ifs with hgood
      · rw [one_mul, hgc]
        have hdeg_B := hB_s_deg hs1 (hgood.2 s (Finset.mem_Icc.mpr ⟨hs1, le_rfl⟩))
        let B := K₀ * (s : ℝ) ^ (cp 1) * L
        have hB_sq : B ^ 2 = K₀ ^ 2 * (s : ℝ) * L ^ 2 := by
          dsimp [B]
          have hcp2 : cp 1 * 2 = 1 := by rw [cp_def]; norm_num
          have hs_sq : ((s : ℝ) ^ (cp 1)) ^ 2 = (s : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le, Nat.cast_ofNat, hcp2,
              Real.rpow_one]
          rw [mul_pow, mul_pow, hs_sq]
        have hsum_deg : ∑ v ∈ Finset.Icc 1 s, ((paGraph 1 s ω).degree v : ℝ) = 2 * (s : ℝ) := by
          have hsub : ∑ v ∈ Finset.Icc 1 (paNumVertices 1 s ω), ((paGraph 1 s ω).degree v : ℝ) =
              ∑ v ∈ Finset.Icc 1 s, ((paGraph 1 s ω).degree v : ℝ) :=
            Finset.sum_subset (Finset.Icc_subset_Icc_right (paNumVertices_le 1 hs1 ω))
              fun v _ hv ↦ by simp [paGraph_degree_eq_zero_of_notMem 1 hs1 ω (by simpa using hv)]
          rw [← hsub, ← Nat.cast_sum, ← cumDeg_def, paGraph_sum_degree 1 hs1 ω]
          push_cast; ring
        have hcube_le :
            ∑ v ∈ Finset.Icc 1 s, ((paGraph 1 s ω).degree v : ℝ) ^ 3 ≤ B ^ 2 * (2 * (s : ℝ)) := by
          calc ∑ v ∈ Finset.Icc 1 s, ((paGraph 1 s ω).degree v : ℝ) ^ 3
              ≤ ∑ v ∈ Finset.Icc 1 s, B ^ 2 * ((paGraph 1 s ω).degree v : ℝ) := by
                refine Finset.sum_le_sum fun v hv ↦ ?_
                have hd := hdeg_B v hv
                have hd_sq : ((paGraph 1 s ω).degree v : ℝ) ^ 2 ≤ B ^ 2 :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2
                rw [show ((paGraph 1 s ω).degree v : ℝ) ^ 3 =
                    ((paGraph 1 s ω).degree v : ℝ) ^ 2 * ((paGraph 1 s ω).degree v : ℝ) by ring]
                exact mul_le_mul_of_nonneg_right hd_sq (Nat.cast_nonneg _)
            _ = B ^ 2 * ∑ v ∈ Finset.Icc 1 s, ((paGraph 1 s ω).degree v : ℝ) :=
                (Finset.mul_sum _ _ _).symm
            _ = B ^ 2 * (2 * (s : ℝ)) := by rw [hsum_deg]
        have hs_div_le : (s : ℝ) / ((s + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (s : ℝ) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hs1_pos) hs_pos]
          have hle1 : (s : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by push_cast; linarith
          nlinarith
        have ht1 : c₁ * ((∑ v ∈ Finset.Icc 1 s, ((paGraph 1 s ω).degree v : ℝ) ^ 3) /
              (2 * (s : ℝ))) ≤ 8 * K₀ ^ 2 * L ^ 2 / (s : ℝ) := by
          have hdiv : (∑ v ∈ Finset.Icc 1 s, ((paGraph 1 s ω).degree v : ℝ) ^ 3) / (2 * (s : ℝ)) ≤
              B ^ 2 := (div_le_iff₀ (by positivity)).mpr hcube_le
          calc c₁ * ((∑ v ∈ Finset.Icc 1 s, ((paGraph 1 s ω).degree v : ℝ) ^ 3) / (2 * (s : ℝ)))
              ≤ c₁ * B ^ 2 := mul_le_mul_of_nonneg_left hdiv (by positivity)
            _ = 8 * K₀ ^ 2 * L ^ 2 * ((s : ℝ) / ((s + 1 : ℕ) : ℝ) ^ 2) := by
                dsimp [c₁]; rw [hB_sq]; ring
            _ ≤ 8 * K₀ ^ 2 * L ^ 2 * (1 / (s : ℝ)) :=
                mul_le_mul_of_nonneg_left hs_div_le (by positivity)
            _ = 8 * K₀ ^ 2 * L ^ 2 / (s : ℝ) := by ring
        have ht2 : c₂ * (sqDegSum s ω) ^ 2 ≤ 8 * K₀ ^ 2 * L ^ 2 / (s : ℝ) := by
          have hsq2 : (sqDegSum s ω) ^ 2 ≤ (B * (2 * (s : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (hsqDegSum_le hs1 hdeg_B) 2
          calc c₂ * (sqDegSum s ω) ^ 2
              ≤ c₂ * (B * (2 * (s : ℝ))) ^ 2 := mul_le_mul_of_nonneg_left hsq2 (by positivity)
            _ = 8 * K₀ ^ 2 * L ^ 2 * ((s : ℝ) / ((s + 1 : ℕ) : ℝ) ^ 2) := by
                dsimp [c₂]; rw [mul_pow, hB_sq]; field_simp [hs_pos.ne']
                ring
            _ ≤ 8 * K₀ ^ 2 * L ^ 2 * (1 / (s : ℝ)) :=
                mul_le_mul_of_nonneg_left hs_div_le (by positivity)
            _ = 8 * K₀ ^ 2 * L ^ 2 / (s : ℝ) := by ring
        change _ ≤ 16 * K₀ ^ 2 * L ^ 2 / (s : ℝ)
        exact (add_le_add ht1 ht2).trans_eq (by ring)
      · rw [zero_mul]; positivity
    · rw [ite_eq_right hk]
      have hzero : (fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2) = 0 := by
        ext ω'; dsimp [M, H]; rw [martingaleTransform_sub_prev]; simp [GoodStep, hk]
      rw [hzero, condExp_zero]
      exact ae_of_all _ fun _ ↦ le_rfl
  have hpqv_ae : ∀ᵐ ω ∂paMeasure, ∀ n : ℕ,
      predictableQuadVariation M ℱ₀ paMeasure n ω ≤ v_pqv := by
    filter_upwards [ae_all_iff.mpr hpqv_step] with ω hω n
    rw [predictableQuadVariation_def]
    calc ∑ k ∈ Finset.range n, paMeasure[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ₀ k] ω
        ≤ ∑ k ∈ Finset.range n,
            (if k + 1 < t then 16 * K₀ ^ 2 * L ^ 2 / ((k + 1 : ℕ) : ℝ) else 0) :=
          Finset.sum_le_sum fun k _ ↦ hω k
      _ ≤ ∑ k ∈ Finset.range (t - 1), 16 * K₀ ^ 2 * L ^ 2 / ((k + 1 : ℕ) : ℝ) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun _ _ _ ↦ by positivity
          rw [Finset.mem_filter] at hk
          exact Finset.mem_range.mpr (by omega)
      _ = 16 * K₀ ^ 2 * L ^ 2 * ∑ s ∈ Finset.Ico 1 t, (1 : ℝ) / (s : ℝ) := by
          rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [add_comm 1 k]; ring
      _ ≤ 16 * K₀ ^ 2 * L ^ 2 * (L + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_ico_le_log_add_one ht1) (by positivity)
      _ ≤ 16 * K₀ ^ 2 * L ^ 2 * (2 * L) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = v_pqv := by dsimp [v_pqv]; ring
  let A : ℝ := 80 * K₀ * L ^ 2
  have hfreed := hM_mart.measureReal_exists_abs_ge_and_predictableQuadVariation_le
    (ae_of_all _ fun _ ↦ martingaleTransform_zero H sqDegMart _) (b := b) (by positivity) hb_inc
    (ε := A) (v := v_pqv) (by positivity) hv_pqv_pos
  have hfreed_le : paMeasure.real
      {ω | ∃ n : ℕ, A ≤ |M n ω| ∧ predictableQuadVariation M ℱ₀ paMeasure n ω ≤ v_pqv} ≤
      2 * (t : ℝ) ^ (-9 : ℝ) := by
    have hexp_le : -A ^ 2 / (2 * (v_pqv + b * A / 3)) ≤ -9 * L := by
      have hnum : 9 * L * (2 * (v_pqv + b * A / 3)) ≤ A ^ 2 := by
        dsimp [A, v_pqv, b]
        nlinarith [sq_nonneg (K₀ * L ^ 2), show 0 ≤ K₀ ^ 2 * L ^ 4 by positivity]
      rw [neg_div, neg_le]
      have hden_pos : 0 < 2 * (v_pqv + b * A / 3) := by positivity
      rw [le_div_iff₀ hden_pos]
      linarith
    refine hfreed.trans
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two).trans_eq ?_)
    rw [show -9 * L = Real.log (t : ℝ) * (-9 : ℝ) by dsimp [L]; ring,
      ← Real.rpow_def_of_pos ht_pos]
  let E_deg : Set PAOmega := {ω | ∀ r ∈ Finset.Icc 1 t, ∀ v ∈ Finset.Icc 1 r,
    ((paGraph 1 r ω).degree v : ℝ) ≤ K₀ * (r : ℝ) ^ (cp 1) * L / (v : ℝ) ^ (cp 1)}
  have hE_deg_compl : paMeasure.real E_degᶜ ≤ (t : ℝ) ^ (-9 : ℝ) := by
    let BadV : ℕ → Set PAOmega := fun v ↦ {ω | ∃ r ∈ Finset.Icc 1 t,
      K₀ * (r : ℝ) ^ (cp 1) * L / (v : ℝ) ^ (cp 1) ≤ ((paGraph 1 r ω).degree v : ℝ)}
    have hsub : E_degᶜ ⊆ ⋃ v ∈ Finset.Icc 1 t, BadV v := by
      intro ω hω
      simp only [E_deg, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨r, hr, v, hv, hlt⟩ := hω
      have hr_mem := Finset.mem_Icc.mp hr
      have hv_mem := Finset.mem_Icc.mp hv
      exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hv_mem.1, hv_mem.2.trans hr_mem.2⟩)
        ⟨r, hr, hlt.le⟩
    calc paMeasure.real E_degᶜ
        ≤ paMeasure.real (⋃ v ∈ Finset.Icc 1 t, BadV v) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ v ∈ Finset.Icc 1 t, paMeasure.real (BadV v) :=
          measureReal_biUnion_finset_le (Finset.Icc 1 t) BadV
      _ ≤ ∑ _v ∈ Finset.Icc 1 t, (t : ℝ) ^ (-10 : ℝ) :=
          Finset.sum_le_sum fun v hv ↦
            constCp_prefix_tail_bound zero_le_one le_rfl ht2 (Finset.mem_Icc.mp hv).1
      _ = (t : ℝ) * (t : ℝ) ^ (-10 : ℝ) := by simp
      _ = (t : ℝ) ^ (-9 : ℝ) := by
          conv_lhs => lhs; rw [← Real.rpow_one (t : ℝ)]
          rw [← Real.rpow_add ht_pos]; norm_num
  have hpqv_null : paMeasure.real {ω | ¬ ∀ n : ℕ,
      predictableQuadVariation M ℱ₀ paMeasure n ω ≤ v_pqv} = 0 := by
    rw [Measure.real, ENNReal.toReal_eq_zero_iff]
    left
    rwa [ae_iff] at hpqv_ae
  have htarget_sub : {ω | (40 * K₀ + 4) * (t : ℝ) * L ^ 2 < (numCherries (paGraph 1 t ω) : ℝ)} ⊆
      E_degᶜ ∪ {ω | ¬ ∀ n : ℕ, predictableQuadVariation M ℱ₀ paMeasure n ω ≤ v_pqv} ∪
        {ω | ∃ n : ℕ, A ≤ |M n ω| ∧ predictableQuadVariation M ℱ₀ paMeasure n ω ≤ v_pqv} := by
    intro ω hω
    by_cases hdeg : ω ∈ E_deg
    · by_cases hpqv : ∀ n : ℕ, predictableQuadVariation M ℱ₀ paMeasure n ω ≤ v_pqv
      · right
        refine ⟨t - 1, ?_, hpqv (t - 1)⟩
        have hM_val : M (t - 1) ω = sqDegMart (t - 1) ω - sqDegMart 0 ω := by
          dsimp [M]
          rw [martingaleTransform_def]
          have hsum_eq : ∑ k ∈ Finset.range (t - 1),
              H (k + 1) ω • (sqDegMart (k + 1) ω - sqDegMart k ω) =
              ∑ k ∈ Finset.range (t - 1), (sqDegMart (k + 1) ω - sqDegMart k ω) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_lt : k + 1 < t := by rw [Finset.mem_range] at hk; omega
            have hgood : GoodStep k ω := ⟨hk_lt, fun r hr v hv ↦
              hdeg r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
                (Finset.mem_Icc.mp hr).2.trans hk_lt.le⟩) v hv⟩
            dsimp [H]; rw [ite_eq_left hgood, one_mul]
          rw [hsum_eq, Finset.sum_range_sub (fun k ↦ sqDegMart k ω)]
        have hharm_range : ∑ r ∈ Finset.range (t - 1), (1 : ℝ) / ((r + 2 : ℕ) : ℝ) ≤ L + 1 := by
          have h1 : ∑ r ∈ Finset.range (t - 1), (1 : ℝ) / ((r + 2 : ℕ) : ℝ) ≤
              ∑ s ∈ Finset.Ico 1 t, (1 : ℝ) / (s : ℝ) := by
            rw [Finset.sum_Ico_eq_sum_range]
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [one_div, one_div]
            exact inv_anti₀ (Nat.cast_pos.mpr (by omega)) (by push_cast; linarith)
          exact h1.trans (harmonic_ico_le_log_add_one ht1)
        have hX0 : sqDegMart 0 ω = 4 := by
          simp [sqDegMart, sqDegSum_one]
        have hXt : sqDegMart (t - 1) ω = sqDegSum t ω / (t : ℝ) -
            2 * ∑ r ∈ Finset.range (t - 1), (1 : ℝ) / ((r + 2 : ℕ) : ℝ) := by
          dsimp [sqDegMart]
          rw [show t - 1 + 1 = t by omega]
        have hch_lt :=
          (Set.mem_ofPred_eq.mp hω).trans_le (numCherries_paGraph_one_le_sqDegSum ht1 ω)
        have hsq_gt : 2 * (40 * K₀ + 4) * L ^ 2 < sqDegSum t ω / (t : ℝ) := by
          rw [lt_div_iff₀ ht_pos]
          linarith
        have hL_le_sq : L ≤ L ^ 2 := by nlinarith
        have h1_le_sq : 1 ≤ L ^ 2 := by nlinarith
        have hM_ge : A ≤ M (t - 1) ω := by
          rw [hM_val, hXt, hX0]
          dsimp [A]
          linarith
        exact hM_ge.trans (le_abs_self _)
      · left; right; exact hpqv
    · left; left; exact hdeg
  have hM0 := measureReal_mono htarget_sub (measure_ne_top paMeasure _)
  dsimp only [K₀, L] at hM0
  have hU1 := measureReal_union_le (μ := paMeasure)
    (E_degᶜ ∪ {ω | ¬ ∀ n : ℕ, predictableQuadVariation M ℱ₀ paMeasure n ω ≤ v_pqv})
    {ω | ∃ n : ℕ, A ≤ |M n ω| ∧ predictableQuadVariation M ℱ₀ paMeasure n ω ≤ v_pqv}
  have hU2 := measureReal_union_le (μ := paMeasure) E_degᶜ
    {ω | ¬ ∀ n : ℕ, predictableQuadVariation M ℱ₀ paMeasure n ω ≤ v_pqv}
  linarith

/-! ### Filtration Measurability and Main Concentration Theorem (`\label{teo:cerejas}`) -/

/-- Any event determined by `paState p t ω` is measurable in `PAOmega`. -/
private lemma measurableSet_paState_pred (p : ℝ) (t : ℕ) (P : Graph ℕ ℕ × ℕ → Prop) :
    MeasurableSet {ω | P (paState p t ω)} := by
  classical
  let f : PAOmega → ℝ := fun ω ↦ if P (paState p t ω) then (1 : ℝ) else 0
  have hf : FinAdapted (paFiltration t) f :=
    FinAdapted.comp (paState_finAdapted p t) (fun st ↦ if P st then (1 : ℝ) else 0)
  have hmeas := (FinAdapted.stronglyMeasurable hf).measurable (measurableSet_singleton (1 : ℝ))
  have heq : f ⁻¹' {1} = {ω | P (paState p t ω)} := by
    ext ω; simp [f]
  rw [← heq]
  exact paFiltration.le t _ hmeas

/-- High-probability polynomial-tail concentration for the cherry count (`\label{teo:cerejas}`,
`clus_arxiv.tex:361–388`): for `0 < p ≤ 1` and `ε > 0`, there exist constants
`C₁, C₂, C₃, δ > 0` such that for all `t ≥ 2`,
`ℙ(C₁ t^{(2 - p)(1 - ε)} ≤ 𝒞(G_t) ≤ C₂ t^{2 - p} (log t)^2) ≥ 1 - C₃ t^{-δ}`. -/
theorem thm_cherries_concentration {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ C₂ C₃ δ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < δ ∧
      ∀ t : ℕ, 2 ≤ t →
        1 - C₃ * (t : ℝ) ^ (-δ) ≤
          paMeasure.real {ω |
            C₁ * (t : ℝ) ^ ((2 - p) * (1 - ε)) ≤ (numCherries (paGraph p t ω) : ℝ) ∧
            (numCherries (paGraph p t ω) : ℝ) ≤
              C₂ * (t : ℝ) ^ (2 - p) * (Real.log (t : ℝ)) ^ 2} := by
  let ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le : ε₀ ≤ ε := min_le_left ε 1
  obtain ⟨C'₁, C'₂, δ', hC'₁, hC'₂, hδ', hneigh⟩ := lemma_neigh hp0 hp1 (half_pos hε₀_pos)
  let C₁ : ℝ := C'₁ ^ 2 / 4
  let η : ℝ := cp p * (1 - ε₀ / 2)
  have hη_pos : 0 < η := mul_pos (cp_pos (by linarith)) (by linarith [min_le_right ε 1])
  let B₀ : ℝ := (2 / C'₁) ^ η⁻¹
  let δ : ℝ := min δ' 9
  have hδ_pos : 0 < δ := lt_min hδ' (by norm_num)
  rcases hp1.eq_or_lt with rfl | hp1_lt
  · let C₂ : ℝ := 40 * constCp 1 + 4
    have hC₂_pos : 0 < C₂ := by
      have := constCp_pos zero_le_one le_rfl
      dsimp [C₂]; positivity
    let T₀ : ℕ := max 3 (Nat.ceil B₀)
    let C₃ : ℝ := max (C'₂ + 3) ((T₀ : ℝ) ^ δ)
    have hC₃_pos : 0 < C₃ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    refine ⟨C₁, C₂, C₃, δ, by positivity, hC₂_pos, hC₃_pos, hδ_pos, fun t ht ↦ ?_⟩
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have ht_ge1 : 1 ≤ (t : ℝ) := Nat.one_le_cast.mpr (by omega)
    let E_target : Set PAOmega := {ω |
      C₁ * (t : ℝ) ^ ((2 - 1 : ℝ) * (1 - ε)) ≤ (numCherries (paGraph 1 t ω) : ℝ) ∧
      (numCherries (paGraph 1 t ω) : ℝ) ≤
        C₂ * (t : ℝ) ^ (2 - 1 : ℝ) * (Real.log (t : ℝ)) ^ 2}
    by_cases hT₀ : T₀ ≤ t
    · have ht3 : 3 ≤ t := (le_max_left 3 (Nat.ceil B₀)).trans hT₀
      have hB₀_le : B₀ ≤ (t : ℝ) :=
        (Nat.le_ceil B₀).trans (Nat.cast_le.mpr ((le_max_right 3 (Nat.ceil B₀)).trans hT₀))
      have hlarge : 2 ≤ C'₁ * (t : ℝ) ^ η := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hB₀_le hη_pos.le
        have hB₀_pow : B₀ ^ η = 2 / C'₁ := by
          dsimp [B₀]
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hη_pos.ne', Real.rpow_one]
        rw [hB₀_pow] at hpow
        calc (2 : ℝ) = C'₁ * (2 / C'₁) := by field_simp [hC'₁.ne']
          _ ≤ C'₁ * (t : ℝ) ^ η := mul_le_mul_of_nonneg_left hpow hC'₁.le
      let E_low : Set PAOmega := {ω | ∃ j ∈ V(paGraph 1 t ω),
        C'₁ * (t : ℝ) ^ η ≤ (numNeighbors (paGraph 1 t ω) j : ℝ)}
      let E_hi : Set PAOmega := {ω |
        C₂ * (t : ℝ) * (Real.log (t : ℝ)) ^ 2 < (numCherries (paGraph 1 t ω) : ℝ)}
      have hlow_meas : MeasurableSet E_low := by
        simpa only [E_low, paGraph_def] using measurableSet_paState_pred 1 t fun st ↦
          ∃ j ∈ V(st.1), C'₁ * (t : ℝ) ^ η ≤ (numNeighbors st.1 j : ℝ)
      have htarget_meas : MeasurableSet E_target := by
        simpa only [E_target, paGraph_def] using measurableSet_paState_pred 1 t fun st ↦
          C₁ * (t : ℝ) ^ ((2 - 1 : ℝ) * (1 - ε)) ≤ (numCherries st.1 : ℝ) ∧
          (numCherries st.1 : ℝ) ≤ C₂ * (t : ℝ) ^ (2 - 1 : ℝ) * (Real.log (t : ℝ)) ^ 2
      have hcompl_sub : E_targetᶜ ⊆ E_lowᶜ ∪ E_hi := by
        intro ω hω
        by_cases hlow : ω ∈ E_low
        · right
          by_contra hnot_hi
          apply hω
          have hlo := numCherries_paGraph_ge_of_large_neighborhood (p := 1) le_rfl hε₀_pos
            hε₀_le hC'₁ ht hlarge hlow
          have hhi : (numCherries (paGraph 1 t ω) : ℝ) ≤
              C₂ * (t : ℝ) ^ (2 - 1 : ℝ) * (Real.log (t : ℝ)) ^ 2 := by
            dsimp only [E_hi, Set.mem_ofPred_eq] at hnot_hi
            have := not_lt.mp hnot_hi
            simpa only [show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one] using this
          exact ⟨hlo, hhi⟩
        · exact Or.inl hlow
      have hlow_compl_le : paMeasure.real E_lowᶜ ≤ C'₂ * (t : ℝ) ^ (-δ') := by
        have hsum := measureReal_add_measureReal_compl (μ := paMeasure) hlow_meas
        rw [probReal_univ] at hsum
        have hlow_ge := hneigh t (by omega : 1 ≤ t)
        linarith
      have hhi_le : paMeasure.real E_hi ≤ 3 * (t : ℝ) ^ (-9 : ℝ) :=
        cherries_p_one_upper_tail ht3
      have hpow1 : (t : ℝ) ^ (-δ') ≤ (t : ℝ) ^ (-δ) :=
        Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith [min_le_left δ' 9])
      have hpow2 : (t : ℝ) ^ (-9 : ℝ) ≤ (t : ℝ) ^ (-δ) :=
        Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith [min_le_right δ' 9])
      have hcompl_le : paMeasure.real E_targetᶜ ≤ C₃ * (t : ℝ) ^ (-δ) := by
        calc paMeasure.real E_targetᶜ
            ≤ paMeasure.real (E_lowᶜ ∪ E_hi) := measureReal_mono hcompl_sub
          _ ≤ paMeasure.real E_lowᶜ + paMeasure.real E_hi := measureReal_union_le E_lowᶜ E_hi
          _ ≤ C'₂ * (t : ℝ) ^ (-δ') + 3 * (t : ℝ) ^ (-9 : ℝ) := add_le_add hlow_compl_le hhi_le
          _ ≤ C'₂ * (t : ℝ) ^ (-δ) + 3 * (t : ℝ) ^ (-δ) :=
              add_le_add (mul_le_mul_of_nonneg_left hpow1 hC'₂.le)
                (mul_le_mul_of_nonneg_left hpow2 (by norm_num))
          _ = (C'₂ + 3) * (t : ℝ) ^ (-δ) := by ring
          _ ≤ C₃ * (t : ℝ) ^ (-δ) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_pos.le _)
      have hsum_target := measureReal_add_measureReal_compl (μ := paMeasure) htarget_meas
      rw [probReal_univ] at hsum_target
      linarith
    · have ht_le_T₀ : (t : ℝ) ≤ (T₀ : ℝ) := Nat.cast_le.mpr (by omega)
      have hpow_le : (t : ℝ) ^ δ ≤ C₃ :=
        (Real.rpow_le_rpow ht_pos.le ht_le_T₀ hδ_pos.le).trans (le_max_right _ _)
      have h1_le : (1 : ℝ) ≤ C₃ * (t : ℝ) ^ (-δ) := by
        calc (1 : ℝ) = (t : ℝ) ^ δ * (t : ℝ) ^ (-δ) := by
              rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]
          _ ≤ C₃ * (t : ℝ) ^ (-δ) :=
              mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg ht_pos.le _)
      exact (sub_nonpos.mpr h1_le).trans measureReal_nonneg
  let r : ℝ := (2 : ℝ) ^ (-(1 - p))
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let C_pser : ℝ := (1 - r)⁻¹
  have hCpser_pos : 0 < C_pser := inv_pos.mpr (by linarith)
  have hCp_pos : 0 < constCp p := constCp_pos hp0.le hp1
  let C₂ : ℝ := (constCp p) ^ 2 * C_pser / 2
  let T₀ : ℕ := max 2 (Nat.ceil B₀)
  let C₃ : ℝ := max (C'₂ + 1) ((T₀ : ℝ) ^ δ)
  have hC₃_pos : 0 < C₃ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨C₁, C₂, C₃, δ, by positivity, by positivity, hC₃_pos, hδ_pos, fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have ht_ge1 : 1 ≤ (t : ℝ) := Nat.one_le_cast.mpr (by omega)
  let E_target : Set PAOmega := {ω |
    C₁ * (t : ℝ) ^ ((2 - p) * (1 - ε)) ≤ (numCherries (paGraph p t ω) : ℝ) ∧
    (numCherries (paGraph p t ω) : ℝ) ≤
      C₂ * (t : ℝ) ^ (2 - p) * (Real.log (t : ℝ)) ^ 2}
  by_cases hT₀ : T₀ ≤ t
  · have hB₀_le : B₀ ≤ (t : ℝ) :=
      (Nat.le_ceil B₀).trans (Nat.cast_le.mpr ((le_max_right 2 (Nat.ceil B₀)).trans hT₀))
    have hlarge : 2 ≤ C'₁ * (t : ℝ) ^ η := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hB₀_le hη_pos.le
      have hB₀_pow : B₀ ^ η = 2 / C'₁ := by
        dsimp [B₀]
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hη_pos.ne', Real.rpow_one]
      rw [hB₀_pow] at hpow
      calc (2 : ℝ) = C'₁ * (2 / C'₁) := by field_simp [hC'₁.ne']
        _ ≤ C'₁ * (t : ℝ) ^ η := mul_le_mul_of_nonneg_left hpow hC'₁.le
    let E_low : Set PAOmega := {ω | ∃ j ∈ V(paGraph p t ω),
      C'₁ * (t : ℝ) ^ η ≤ (numNeighbors (paGraph p t ω) j : ℝ)}
    let E_bad : Set PAOmega := {ω | ∃ i ∈ Finset.Icc 1 t,
      constCp p * (t : ℝ) ^ (cp p) * Real.log (t : ℝ) / (i : ℝ) ^ (cp p) ≤
        ((paGraph p t ω).degree i : ℝ)}
    have hlow_meas : MeasurableSet E_low := by
      simpa only [E_low, paGraph_def] using measurableSet_paState_pred p t fun st ↦
        ∃ j ∈ V(st.1), C'₁ * (t : ℝ) ^ η ≤ (numNeighbors st.1 j : ℝ)
    have htarget_meas : MeasurableSet E_target := by
      simpa only [E_target, paGraph_def] using measurableSet_paState_pred p t fun st ↦
        C₁ * (t : ℝ) ^ ((2 - p) * (1 - ε)) ≤ (numCherries st.1 : ℝ) ∧
        (numCherries st.1 : ℝ) ≤ C₂ * (t : ℝ) ^ (2 - p) * (Real.log (t : ℝ)) ^ 2
    have hcompl_sub : E_targetᶜ ⊆ E_lowᶜ ∪ E_bad := by
      intro ω hω
      by_cases hlow : ω ∈ E_low
      · right
        by_contra hnot_bad
        apply hω
        refine ⟨numCherries_paGraph_ge_of_large_neighborhood hp1 hε₀_pos hε₀_le hC'₁ ht hlarge hlow,
          numCherries_paGraph_le_of_degree_bound hp1_lt ht fun i hi ↦ ?_⟩
        by_contra hgt
        exact hnot_bad ⟨i, hi, (not_le.mp hgt).le⟩
      · exact Or.inl hlow
    have hlow_compl_le : paMeasure.real E_lowᶜ ≤ C'₂ * (t : ℝ) ^ (-δ') := by
      have hsum := measureReal_add_measureReal_compl (μ := paMeasure) hlow_meas
      rw [probReal_univ] at hsum
      have hlow_ge := hneigh t (by omega : 1 ≤ t)
      linarith
    have hbad_le : paMeasure.real E_bad ≤ (t : ℝ) ^ (-9 : ℝ) :=
      uppbounddeg_union_bound hp0.le hp1 ht
    have hpow1 : (t : ℝ) ^ (-δ') ≤ (t : ℝ) ^ (-δ) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith [min_le_left δ' 9])
    have hpow2 : (t : ℝ) ^ (-9 : ℝ) ≤ (t : ℝ) ^ (-δ) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith [min_le_right δ' 9])
    have hcompl_le : paMeasure.real E_targetᶜ ≤ C₃ * (t : ℝ) ^ (-δ) := by
      calc paMeasure.real E_targetᶜ
          ≤ paMeasure.real (E_lowᶜ ∪ E_bad) := measureReal_mono hcompl_sub
        _ ≤ paMeasure.real E_lowᶜ + paMeasure.real E_bad := measureReal_union_le E_lowᶜ E_bad
        _ ≤ C'₂ * (t : ℝ) ^ (-δ') + (t : ℝ) ^ (-9 : ℝ) := add_le_add hlow_compl_le hbad_le
        _ ≤ C'₂ * (t : ℝ) ^ (-δ) + (t : ℝ) ^ (-δ) :=
            add_le_add (mul_le_mul_of_nonneg_left hpow1 hC'₂.le) hpow2
        _ = (C'₂ + 1) * (t : ℝ) ^ (-δ) := by ring
        _ ≤ C₃ * (t : ℝ) ^ (-δ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_pos.le _)
    have hsum_target := measureReal_add_measureReal_compl (μ := paMeasure) htarget_meas
    rw [probReal_univ] at hsum_target
    linarith
  · have ht_le_T₀ : (t : ℝ) ≤ (T₀ : ℝ) := Nat.cast_le.mpr (by omega)
    have hpow_le : (t : ℝ) ^ δ ≤ C₃ :=
      (Real.rpow_le_rpow ht_pos.le ht_le_T₀ hδ_pos.le).trans (le_max_right _ _)
    have h1_le : (1 : ℝ) ≤ C₃ * (t : ℝ) ^ (-δ) := by
      calc (1 : ℝ) = (t : ℝ) ^ δ * (t : ℝ) ^ (-δ) := by
            rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]
        _ ≤ C₃ * (t : ℝ) ^ (-δ) :=
            mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg ht_pos.le _)
    exact (sub_nonpos.mpr h1_le).trans measureReal_nonneg

end Papers.arxiv_1901_02486
