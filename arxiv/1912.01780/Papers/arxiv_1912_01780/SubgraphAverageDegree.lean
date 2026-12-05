module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingding Dong, "On Induced Subgraphs of the
   Hamming Graph", arXiv:1912.01780 (v3), https://arxiv.org/abs/1912.01780. Original paper
   copyright (c) 2019-2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Average Degree Bound for Subgraphs of Hamming Graphs

This module formalizes the subgraph average-degree bound (edge-isoperimetric / Harper-type
inequality) for $q$-ary Hamming graphs $H(n, k)$ and binary hypercubes $Q_n$:

1. **Base-2 logarithm superadditivity**: for $0 < p \le q$,
   $p \log_2 p + q \log_2 q + 2p \le (p + q) \log_2 (p + q)$
   (`Papers.arxiv_1912_01780.le_add_mul_logb_two`), and its iterated sorted-sum generalization
   (`Papers.arxiv_1912_01780.sum_mul_logb_two_add_two_mul_le`).
2. **Hamming graph induced degree-sum inequality**: coordinate-slicing induction on $n$ proving
   $\sum_{v \in W} \deg_{H(n, k)[W]}(v) \le (k - 1) |W| \log_2 |W|$
   (`Papers.arxiv_1912_01780.sum_degrees_induce_uniformHammingGraph_le`) and the corresponding
   bounds on `SimpleGraph.inducedAverageDegree`.
3. **Subgraph average-degree bounds across Hamming carriers**: for every nonempty finite subgraph
   $S$ of $H(n, k)$ ($k \ge 2$), $\overline{d}(S) / (k - 1) \le \log_2 |V(S)|$, established on
   `SimpleGraph.uniformHammingGraph`, `SimpleGraph.hammingGraph` over arbitrary finite index and
   alphabet types, `SimpleGraph.hammingGraph (Fin n) (ZMod k)`, and `SimpleGraph.hypercubeGraph`.
4. **Sharpness and intended-domain witnesses**: exact equality on the full $n$-dimensional
   hypercube (`Papers.arxiv_1912_01780.averageDegree_top_hypercubeGraph_eq_logb`), plus non-binary
   ($k = 3$) witnesses on `SimpleGraph.uniformHammingGraph 3 3` both for `⊤` and for a proper
   non-empty, non-spanning subgraph.

## Main declarations

* `Papers.arxiv_1912_01780.le_add_mul_logb_two`,
  `Papers.arxiv_1912_01780.sum_mul_logb_two_add_two_mul_le`.
* `Papers.arxiv_1912_01780.sum_degrees_induce_uniformHammingGraph_le`,
  `Papers.arxiv_1912_01780.inducedAverageDegree_uniformHammingGraph_le`,
  `Papers.arxiv_1912_01780.inducedAverageDegree_div_le_logb_uniformHammingGraph`.
* `Papers.arxiv_1912_01780.subgraph_averageDegree_div_le_logb_uniformHammingGraph`,
  `Papers.arxiv_1912_01780.subgraph_averageDegree_div_le_logb_hammingGraph`,
  `Papers.arxiv_1912_01780.subgraph_averageDegree_div_le_logb_hammingGraph_zmod`,
  `Papers.arxiv_1912_01780.subgraph_averageDegree_le_logb_hypercubeGraph`.
* `Papers.arxiv_1912_01780.averageDegree_top_hypercubeGraph_eq_logb`,
  `Papers.arxiv_1912_01780.averageDegree_div_le_logb_uniformHammingGraph_three_three`,
  `Papers.arxiv_1912_01780.averageDegree_induce_edge_uniformHammingGraph_three_three`.

## Source correspondence

* Dingding Dong, *On Induced Subgraphs of the Hamming Graph* (`arXiv:1912.01780v3`, `main.tex`):
  * Section 5, Equation (8) ($(p + q)\log_2(p + q) \ge p\log_2 p + q\log_2 q + 2p$ and sorted-sum
    iteration): `Papers.arxiv_1912_01780.le_add_mul_logb_two`,
    `Papers.arxiv_1912_01780.sum_mul_logb_two_add_two_mul_le`.
  * Section 5, Lemma 5.1 and Equation (7):
    `Papers.arxiv_1912_01780.sum_degrees_induce_uniformHammingGraph_le`,
    `Papers.arxiv_1912_01780.inducedAverageDegree_uniformHammingGraph_le`,
    `Papers.arxiv_1912_01780.inducedAverageDegree_div_le_logb_uniformHammingGraph`,
    `Papers.arxiv_1912_01780.subgraph_averageDegree_div_le_logb_uniformHammingGraph`,
    `Papers.arxiv_1912_01780.subgraph_averageDegree_div_le_logb_hammingGraph`,
    `Papers.arxiv_1912_01780.subgraph_averageDegree_div_le_logb_hammingGraph_zmod`,
    `Papers.arxiv_1912_01780.subgraph_averageDegree_le_logb_hypercubeGraph`,
    `Papers.arxiv_1912_01780.averageDegree_top_hypercubeGraph_eq_logb`,
    `Papers.arxiv_1912_01780.averageDegree_div_le_logb_uniformHammingGraph_three_three`,
    `Papers.arxiv_1912_01780.averageDegree_induce_edge_uniformHammingGraph_three_three`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_1912_01780

/-! ### 1. Base-2 Logarithm Superadditivity -/

private lemma hasDerivAt_one_add_mul_log_sub {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ (1 + y) * Real.log (1 + y) - y * Real.log y)
      (Real.log (1 + x) - Real.log x) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hx1_pos : 0 < 1 + x := by linarith
  have hx1 : 1 + x ≠ 0 := hx1_pos.ne'
  have hd_add : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add 1
  have hd_left : HasDerivAt (fun y : ℝ ↦ (1 + y) * Real.log (1 + y)) (Real.log (1 + x) + 1) x := by
    have h := hd_add.mul (hd_add.log hx1)
    have hsimp : 1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) = Real.log (1 + x) + 1 := by
      field_simp [hx1]
    exact hsimp ▸ h
  have hd_right : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (Real.log x + 1) x := by
    have h := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
    have hsimp : 1 * Real.log x + x * x⁻¹ = Real.log x + 1 := by
      rw [one_mul, mul_inv_cancel₀ hx0]
    exact hsimp ▸ h
  have hsub := hd_left.sub hd_right
  have hdiff : Real.log (1 + x) + 1 - (Real.log x + 1) = Real.log (1 + x) - Real.log x := by ring
  exact hdiff ▸ hsub

private lemma two_mul_log_two_le_one_add_mul_log_sub {t : ℝ} (ht : 1 ≤ t) :
    2 * Real.log 2 ≤ (1 + t) * Real.log (1 + t) - t * Real.log t := by
  let g : ℝ → ℝ := fun x ↦ (1 + x) * Real.log (1 + x) - x * Real.log x
  have hmono : MonotoneOn g (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_one_add_mul_log_sub
        (lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp hx))).continuousAt.continuousWithinAt
    · intro x hx
      have hx1 : 1 ≤ x := Set.mem_Ici.mp (interior_subset hx)
      exact (hasDerivAt_one_add_mul_log_sub
        (lt_of_lt_of_le zero_lt_one hx1)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx1 : 1 ≤ x := Set.mem_Ici.mp (interior_subset hx)
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      rw [(hasDerivAt_one_add_mul_log_sub hx_pos).deriv, sub_nonneg]
      exact Real.log_le_log hx_pos (by linarith)
  have hg1 : g 1 = 2 * Real.log 2 := by
    dsimp only [g]
    rw [Real.log_one]
    norm_num
  exact hg1 ▸ hmono (Set.mem_Ici.mpr le_rfl) ht ht

/-- For real numbers `0 < p ≤ q`, the function `x ↦ x * log₂ x` satisfies the superadditivity
bound `p * log₂ p + q * log₂ q + 2 * p ≤ (p + q) * log₂ (p + q)`. -/
theorem le_add_mul_logb_two {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    p * Real.logb 2 p + q * Real.logb 2 q + 2 * p ≤ (p + q) * Real.logb 2 (p + q) := by
  let t : ℝ := q / p
  have ht : 1 ≤ t := (one_le_div hp).mpr hpq
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have h1t_pos : 0 < 1 + t := by linarith
  have hq_eq : q = p * t := (mul_div_cancel₀ q hp.ne').symm
  have hpq_eq : p + q = p * (1 + t) := by linear_combination hq_eq
  have hlog_q : Real.log q = Real.log p + Real.log t := by
    rw [hq_eq, Real.log_mul hp.ne' ht_pos.ne']
  have hlog_pq : Real.log (p + q) = Real.log p + Real.log (1 + t) := by
    rw [hpq_eq, Real.log_mul hp.ne' h1t_pos.ne']
  have hkey := mul_le_mul_of_nonneg_left (two_mul_log_two_le_one_add_mul_log_sub ht) hp.le
  have halg : p * ((1 + t) * Real.log (1 + t) - t * Real.log t) =
      (p + q) * Real.log (p + q) - (p * Real.log p + q * Real.log q) := by
    rw [hlog_pq, hlog_q, hq_eq]
    ring
  have hlog_ineq : p * Real.log p + q * Real.log q + p * (2 * Real.log 2) ≤
      (p + q) * Real.log (p + q) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  have hdiv := div_le_div_of_nonneg_right hlog_ineq hlog2_pos.le
  have hlhs : (p * Real.log p + q * Real.log q + p * (2 * Real.log 2)) / Real.log 2 =
      p * Real.logb 2 p + q * Real.logb 2 q + 2 * p := by
    rw [Real.logb, Real.logb]
    field_simp [hlog2_ne]
  have hrhs : ((p + q) * Real.log (p + q)) / Real.log 2 =
      (p + q) * Real.logb 2 (p + q) := by
    rw [Real.logb, mul_div_assoc]
  rwa [hlhs, hrhs] at hdiv

/-- Iterated superadditivity of `x ↦ x * log₂ x` for a positive nondecreasing tuple `a : Fin K → ℝ`:
`∑ i, a i * log₂ (a i) + 2 * ∑_{i + 1 < K} a i ≤ (∑ i, a i) * log₂ (∑ i, a i)`. -/
theorem sum_mul_logb_two_add_two_mul_le {K : ℕ} {a : Fin K → ℝ}
    (ha_pos : ∀ i, 0 < a i) (ha_mono : Monotone a) :
    ∑ i : Fin K, a i * Real.logb 2 (a i) +
        2 * ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.val + 1 < K), a i ≤
      (∑ i : Fin K, a i) * Real.logb 2 (∑ i : Fin K, a i) := by
  induction K with
  | zero => simp
  | succ m ih =>
    rcases m with _ | r
    · have hfilt : Finset.univ.filter (fun i : Fin 1 ↦ i.val + 1 < 1) = ∅ := by
        ext i; simp
      rw [hfilt, Finset.sum_empty, mul_zero, add_zero]
      simp
    · let a' : Fin (r + 1) → ℝ := fun j ↦ a j.succ
      have ha'_pos : ∀ j, 0 < a' j := fun j ↦ ha_pos j.succ
      have ha'_mono : Monotone a' := fun j₁ j₂ hj ↦ ha_mono (Fin.succ_le_succ_iff.mpr hj)
      have hih := ih ha'_pos ha'_mono
      have hsum_a : ∑ i : Fin (r + 2), a i = a 0 + ∑ j : Fin (r + 1), a' j :=
        Fin.sum_univ_succ a
      have hsum_log : ∑ i : Fin (r + 2), a i * Real.logb 2 (a i) =
          a 0 * Real.logb 2 (a 0) + ∑ j : Fin (r + 1), a' j * Real.logb 2 (a' j) :=
        Fin.sum_univ_succ fun i ↦ a i * Real.logb 2 (a i)
      have hsum_filt :
          ∑ i ∈ Finset.univ.filter (fun i : Fin (r + 2) ↦ i.val + 1 < r + 2), a i =
            a 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) ↦ j.val + 1 < r + 1), a' j := by
        rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
        have h0 : (0 : Fin (r + 2)).val + 1 < r + 2 := by simp
        rw [ite_eq_left h0]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsucc : (j.succ).val + 1 < r + 2 ↔ j.val + 1 < r + 1 := by
          rw [Fin.val_succ]; omega
        simp only [hsucc, a']
      have ha0_le : a 0 ≤ ∑ j : Fin (r + 1), a' j := by
        have h01 : a 0 ≤ a' 0 := ha_mono (Fin.zero_le _)
        have h1sum : a' 0 ≤ ∑ j : Fin (r + 1), a' j :=
          Finset.single_le_sum (fun j _ ↦ (ha'_pos j).le) (Finset.mem_univ 0)
        exact h01.trans h1sum
      have hstep := le_add_mul_logb_two (ha_pos 0) ha0_le
      rw [hsum_log, hsum_filt, hsum_a]
      linarith

/-! ### 2. Hamming Graph Induced Degree-Sum Inequality -/

private lemma uniformHammingGraph_succ_adj_cons {n k : ℕ} {c₁ c₂ : Fin k}
    {u₁ u₂ : Fin n → Fin k} :
    (uniformHammingGraph (n + 1) k).Adj (Fin.cons c₁ u₁) (Fin.cons c₂ u₂) ↔
      (c₁ = c₂ ∧ (uniformHammingGraph n k).Adj u₁ u₂) ∨ (c₁ ≠ c₂ ∧ u₁ = u₂) := by
  rw [uniformHammingGraph_adj, uniformHammingGraph_adj]
  constructor
  · rintro ⟨i, hne, heq⟩
    refine Fin.cases ?_ ?_ i hne heq
    · intro hne0 heq0
      refine Or.inr ⟨by simpa using hne0, funext fun l ↦ ?_⟩
      simpa using heq0 l.succ (Fin.succ_ne_zero l)
    · intro m hnem heqm
      have hc : c₁ = c₂ := by simpa using heqm 0 (Fin.succ_ne_zero m).symm
      refine Or.inl ⟨hc, m, by simpa using hnem, fun l hlm ↦ ?_⟩
      simpa using heqm l.succ (fun h ↦ hlm (Fin.succ_inj.mp h))
  · rintro (⟨rfl, m, hne, heq⟩ | ⟨hne, rfl⟩)
    · refine ⟨m.succ, by simpa using hne, fun j hj ↦ ?_⟩
      refine Fin.cases ?_ ?_ j hj
      · intro _; simp
      · intro l hl
        simpa using heq l (fun h ↦ hl (congrArg Fin.succ h))
    · refine ⟨0, by simpa using hne, fun j hj ↦ ?_⟩
      refine Fin.cases ?_ ?_ j hj
      · intro h0; exact (h0 rfl).elim
      · intro _ _; simp

private lemma sum_finset_cons_fiber {n k : ℕ} {M : Type*} [AddCommMonoid M]
    (W : Finset (Fin (n + 1) → Fin k)) (f : (Fin (n + 1) → Fin k) → M) :
    ∑ v ∈ W, f v =
      ∑ c : Fin k, ∑ u ∈ Finset.univ.filter (fun u : Fin n → Fin k ↦ Fin.cons c u ∈ W),
        f (Fin.cons c u) := by
  let F : Fin k → Finset (Fin n → Fin k) :=
    fun c ↦ Finset.univ.filter (fun u ↦ Fin.cons c u ∈ W)
  let emb : Fin k → (Fin n → Fin k) ↪ (Fin (n + 1) → Fin k) :=
    fun c ↦ ⟨fun u ↦ Fin.cons c u, fun u₁ u₂ h ↦ by simpa using congrArg Fin.tail h⟩
  have hpart : W = Finset.univ.biUnion (fun c : Fin k ↦ (F c).map (emb c)) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, F,
      Finset.mem_filter, emb]
    refine ⟨fun hv ↦ ⟨v 0, Fin.tail v, ?_, Fin.cons_self_tail v⟩, ?_⟩
    · simpa [Fin.cons_self_tail] using hv
    · rintro ⟨c, u, hu, rfl⟩
      exact hu
  have hdisj : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun c ↦ (F c).map (emb c)) := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨u₁, -, rfl⟩ := Finset.mem_map.mp hv₁
    obtain ⟨u₂, -, h₂⟩ := Finset.mem_map.mp hv₂
    have h0 := congrFun h₂ 0
    change c₂ = c₁ at h0
    exact hne h0.symm
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_map]
  rfl

private lemma card_finset_cons_fiber {n k : ℕ} (W : Finset (Fin (n + 1) → Fin k)) :
    #W = ∑ c : Fin k, #(Finset.univ.filter (fun u : Fin n → Fin k ↦ Fin.cons c u ∈ W)) := by
  have h := sum_finset_cons_fiber W (fun _ ↦ (1 : ℕ))
  simpa using h

private lemma sum_offDiag_symm_eq_two_mul {K : ℕ} (M : Fin K → Fin K → ℕ)
    (hM : ∀ i j, M i j = M j i) :
    (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, M i j) =
      2 * ∑ i : Fin K, ∑ j ∈ Finset.univ.filter (i < ·), M i j := by
  have hsplit : ∀ i : Fin K, ∑ j ∈ Finset.univ.erase i, M i j =
      (∑ j ∈ Finset.univ.filter (i < ·), M i j) +
        (∑ j ∈ Finset.univ.filter (· < i), M i j) := by
    intro i
    have hunion : Finset.univ.erase i =
        Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ne_iff_lt_or_gt.trans or_comm
    have hdisj : Disjoint (Finset.univ.filter (i < ·)) (Finset.univ.filter (· < i)) := by
      rw [Finset.disjoint_filter]
      intro j _ hij hji
      exact lt_asymm hij hji
    rw [hunion, Finset.sum_union hdisj]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin K, ∑ j ∈ Finset.univ.filter (· < i), M i j) =
      ∑ j : Fin K, ∑ i ∈ Finset.univ.filter (j < ·), M j i := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hM i j]
  rw [hswap, Nat.two_mul]

private lemma degree_sum_cons_fiber_decomp {n k : ℕ} (W : Finset (Fin (n + 1) → Fin k)) :
    let F : Fin k → Finset (Fin n → Fin k) :=
      fun c ↦ Finset.univ.filter (fun u ↦ Fin.cons c u ∈ W)
    (∑ v ∈ W, #(W.filter ((uniformHammingGraph (n + 1) k).Adj v))) =
      (∑ c : Fin k, ∑ u ∈ F c, #((F c).filter ((uniformHammingGraph n k).Adj u))) +
        (∑ c₁ : Fin k, ∑ c₂ ∈ Finset.univ.erase c₁, #(F c₁ ∩ F c₂)) := by
  intro F
  have h1 : ∀ v : Fin (n + 1) → Fin k,
      #(W.filter ((uniformHammingGraph (n + 1) k).Adj v)) =
        ∑ w ∈ W, if (uniformHammingGraph (n + 1) k).Adj v w then 1 else 0 := by
    intro v
    rw [Finset.card_filter]
  simp_rw [h1]
  rw [sum_finset_cons_fiber W]
  have hinner : ∀ (c₁ : Fin k) (u₁ : Fin n → Fin k),
      (∑ w ∈ W, if (uniformHammingGraph (n + 1) k).Adj (Fin.cons c₁ u₁) w then 1 else 0) =
        #((F c₁).filter ((uniformHammingGraph n k).Adj u₁)) +
          ∑ c₂ ∈ Finset.univ.erase c₁, if u₁ ∈ F c₂ then 1 else 0 := by
    intro c₁ u₁
    rw [sum_finset_cons_fiber W]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₁)]
    congr 1
    · rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
      simp only [uniformHammingGraph_succ_adj_cons, true_and, ne_self_iff_false, false_and,
        or_false]
    · refine Finset.sum_congr rfl fun c₂ hc₂ ↦ ?_
      have hc_ne : c₁ ≠ c₂ := (Finset.ne_of_mem_erase hc₂).symm
      have hrew : ∀ u₂ ∈ F c₂,
          (if (uniformHammingGraph (n + 1) k).Adj (Fin.cons c₁ u₁) (Fin.cons c₂ u₂) then 1 else 0) =
            if u₁ = u₂ then 1 else 0 := by
        intro u₂ _
        simp only [uniformHammingGraph_succ_adj_cons, hc_ne, false_and, ne_eq, not_false_eq_true,
          true_and, false_or]
      rw [Finset.sum_congr rfl hrew]
      simp only [Finset.sum_ite_eq]
  simp_rw [hinner, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter]

/-- For `1 ≤ k` and any nonempty finite vertex subset `W` of `SimpleGraph.uniformHammingGraph n k`,
the sum of induced degrees in `W` is at most `(k - 1) * #W * log₂ #W`. -/
theorem sum_degrees_induce_uniformHammingGraph_le {n k : ℕ} (hk : 1 ≤ k)
    {W : Finset (Fin n → Fin k)} (hW : W.Nonempty) :
    (∑ v ∈ W, (#(W.filter ((uniformHammingGraph n k).Adj v)) : ℝ)) ≤
      ((k : ℝ) - 1) * (#W : ℝ) * Real.logb 2 (#W : ℝ) := by
  induction n with
  | zero =>
    have hfilt : ∀ v, W.filter ((uniformHammingGraph 0 k).Adj v) = ∅ := fun v ↦
      Finset.filter_eq_empty_iff.mpr fun _ _ ⟨i, _⟩ ↦ Fin.elim0 i
    have hlhs : (∑ v ∈ W, (#(W.filter ((uniformHammingGraph 0 k).Adj v)) : ℝ)) = 0 := by
      simp_rw [hfilt]
      simp
    rw [hlhs]
    have hle1 : #W ≤ 1 := (Finset.card_le_univ W).trans (by simp)
    have hpos : 0 < #W := hW.card_pos
    have hc1 : #W = 1 := by omega
    rw [hc1, Nat.cast_one, Real.logb_one, mul_zero]
  | succ n ih =>
    let F : Fin k → Finset (Fin n → Fin k) :=
      fun c ↦ Finset.univ.filter (fun u ↦ Fin.cons c u ∈ W)
    let C : Finset (Fin k) := Finset.univ.filter (fun c ↦ (F c).Nonempty)
    have hF_empty : ∀ c : Fin k, c ∉ C → F c = ∅ := by
      intro c hc
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.not_nonempty_iff_eq_empty] at hc
      exact hc
    let K : ℕ := #C
    have hK_le : K ≤ k := (Finset.card_le_univ C).trans (by simp)
    let e₀ : Fin K ≃ C := (Finset.equivFin C).symm
    let σ : Equiv.Perm (Fin K) := Tuple.sort (fun i : Fin K ↦ #(F (e₀ i).1))
    let e : Fin K ≃ C := σ.trans e₀
    let V : Fin K → Finset (Fin n → Fin k) := fun i ↦ F (e i).1
    have hV_ne : ∀ i : Fin K, (V i).Nonempty := fun i ↦
      (Finset.mem_filter.mp (e i).2).2
    have hV_mono : Monotone (fun i : Fin K ↦ #(V i)) :=
      Tuple.monotone_sort (fun i : Fin K ↦ #(F (e₀ i).1))
    have hcard_W : #W = ∑ i : Fin K, #(V i) := by
      rw [card_finset_cons_fiber W]
      have hsub : (∑ c : Fin k, #(F c)) = ∑ c ∈ C, #(F c) :=
        (Finset.sum_subset (Finset.subset_univ C) fun c _ hc ↦ by simp [hF_empty c hc]).symm
      rw [hsub, ← Finset.sum_coe_sort C, ← Equiv.sum_comp e]
    have hint_eq : (∑ c : Fin k, ∑ u ∈ F c, #((F c).filter ((uniformHammingGraph n k).Adj u))) =
        ∑ i : Fin K, ∑ u ∈ V i, #((V i).filter ((uniformHammingGraph n k).Adj u)) := by
      have hsub : (∑ c : Fin k, ∑ u ∈ F c, #((F c).filter ((uniformHammingGraph n k).Adj u))) =
          ∑ c ∈ C, ∑ u ∈ F c, #((F c).filter ((uniformHammingGraph n k).Adj u)) :=
        (Finset.sum_subset (Finset.subset_univ C) fun c _ hc ↦ by simp [hF_empty c hc]).symm
      rw [hsub, ← Finset.sum_coe_sort C, ← Equiv.sum_comp e]
    have hcross_eq : (∑ c₁ : Fin k, ∑ c₂ ∈ Finset.univ.erase c₁, #(F c₁ ∩ F c₂)) =
        2 * ∑ i : Fin K, ∑ j ∈ Finset.univ.filter (i < ·), #(V i ∩ V j) := by
      have hsub1 : (∑ c₁ : Fin k, ∑ c₂ ∈ Finset.univ.erase c₁, #(F c₁ ∩ F c₂)) =
          ∑ c₁ ∈ C, ∑ c₂ ∈ C.erase c₁, #(F c₁ ∩ F c₂) := by
        rw [← Finset.sum_subset (Finset.subset_univ C)]
        · refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
          refine (Finset.sum_subset (Finset.erase_subset_erase c₁ (Finset.subset_univ C)) ?_).symm
          intro c₂ hc₂ hc₂C
          have hc₂_not : c₂ ∉ C := fun h ↦
            hc₂C (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hc₂, h⟩)
          simp [hF_empty c₂ hc₂_not]
        · intro c₁ _ hc₁
          simp [hF_empty c₁ hc₁]
      have hcoe : (∑ c₁ ∈ C, ∑ c₂ ∈ C.erase c₁, #(F c₁ ∩ F c₂)) =
          ∑ x : C, ∑ y ∈ Finset.univ.erase x, #(F x.1 ∩ F y.1) := by
        rw [← Finset.sum_coe_sort C]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        refine Finset.sum_bij (fun c hc ↦ ⟨c, (Finset.mem_erase.mp hc).2⟩) ?_ ?_ ?_ ?_
        · intro c hc
          exact Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.ne_of_mem_erase hc) (congrArg Subtype.val h), Finset.mem_univ _⟩
        · intro _ _ _ _ h
          exact congrArg Subtype.val h
        · intro y hy
          exact ⟨y.1, Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.ne_of_mem_erase hy) (Subtype.ext h), y.2⟩, Subtype.ext rfl⟩
        · intro _ _; rfl
      have hperm : (∑ x : C, ∑ y ∈ Finset.univ.erase x, #(F x.1 ∩ F y.1)) =
          ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, #(V i ∩ V j) := by
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_bij (fun x _ ↦ e.symm x) ?_ ?_ ?_ ?_
        · intro x hx
          exact Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.ne_of_mem_erase hx) (by simpa using congrArg e h),
              Finset.mem_univ _⟩
        · intro _ _ _ _ h
          exact e.symm.injective h
        · intro j hj
          exact ⟨e j, Finset.mem_erase.mpr
            ⟨e.injective.ne (Finset.ne_of_mem_erase hj), Finset.mem_univ _⟩,
            e.symm_apply_apply j⟩
        · intro x _
          show #(F (e i).1 ∩ F x.1) = #(V i ∩ V (e.symm x))
          dsimp only [V]
          rw [e.apply_symm_apply]
      rw [hsub1, hcoe, hperm]
      exact sum_offDiag_symm_eq_two_mul (fun i j ↦ #(V i ∩ V j))
        fun i j ↦ by rw [Finset.inter_comm]
    have hcross_le : (∑ i : Fin K, ∑ j ∈ Finset.univ.filter (i < ·), #(V i ∩ V j)) ≤
        (k - 1) * ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.val + 1 < K), #(V i) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hi
      · have hcard_lt : #(Finset.univ.filter (i < ·)) ≤ k - 1 := by
          have hsub : Finset.univ.filter (i < ·) ⊆ Finset.univ.erase i := fun j hj ↦
            Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.ne', Finset.mem_univ j⟩
          calc #(Finset.univ.filter (i < ·))
              ≤ #(Finset.univ.erase i) := Finset.card_le_card hsub
            _ = K - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                Fintype.card_fin]
            _ ≤ k - 1 := Nat.sub_le_sub_right hK_le 1
        calc ∑ j ∈ Finset.univ.filter (i < ·), #(V i ∩ V j)
            ≤ ∑ _j ∈ Finset.univ.filter (i < ·), #(V i) :=
              Finset.sum_le_sum fun j _ ↦ Finset.card_le_card Finset.inter_subset_left
          _ = #(Finset.univ.filter (i < ·)) * #(V i) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (k - 1) * #(V i) := Nat.mul_le_mul_right _ hcard_lt
      · have hempty : Finset.univ.filter (i < ·) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, Fin.lt_def]
          omega
        simp [hempty]
    have hdecomp_nat := degree_sum_cons_fiber_decomp W
    dsimp only at hdecomp_nat
    rw [hint_eq, hcross_eq] at hdecomp_nat
    have hdecomp_real :
        (∑ v ∈ W, (#(W.filter ((uniformHammingGraph (n + 1) k).Adj v)) : ℝ)) =
          (∑ i : Fin K, ∑ u ∈ V i, (#((V i).filter ((uniformHammingGraph n k).Adj u)) : ℝ)) +
            2 * (∑ i : Fin K, ∑ j ∈ Finset.univ.filter (i < ·), (#(V i ∩ V j) : ℝ)) := by
      exact_mod_cast hdecomp_nat
    let a : Fin K → ℝ := fun i ↦ (#(V i) : ℝ)
    have ha_pos : ∀ i : Fin K, 0 < a i := fun i ↦ Nat.cast_pos.mpr (hV_ne i).card_pos
    have ha_mono : Monotone a := fun i j hij ↦ Nat.cast_le.mpr (hV_mono hij)
    have ha_sum : ∑ i : Fin K, a i = (#W : ℝ) := by
      dsimp only [a]
      exact_mod_cast hcard_W.symm
    have hint_bound :
        (∑ i : Fin K, ∑ u ∈ V i, (#((V i).filter ((uniformHammingGraph n k).Adj u)) : ℝ)) ≤
          ((k : ℝ) - 1) * ∑ i : Fin K, a i * Real.logb 2 (a i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa [a, mul_assoc] using ih (hV_ne i)
    have hcross_bound :
        (∑ i : Fin K, ∑ j ∈ Finset.univ.filter (i < ·), (#(V i ∩ V j) : ℝ)) ≤
          ((k : ℝ) - 1) * ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.val + 1 < K), a i := by
      have hcast :
          (∑ i : Fin K, ∑ j ∈ Finset.univ.filter (i < ·), (#(V i ∩ V j) : ℝ)) ≤
            ((k - 1 : ℕ) : ℝ) *
              ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ i.val + 1 < K), a i := by
        dsimp only [a]
        exact_mod_cast hcross_le
      rwa [Nat.cast_sub hk, Nat.cast_one] at hcast
    have hk_nonneg : 0 ≤ (k : ℝ) - 1 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      linarith
    have hlog_step := mul_le_mul_of_nonneg_left
      (sum_mul_logb_two_add_two_mul_le ha_pos ha_mono) hk_nonneg
    rw [ha_sum] at hlog_step
    rw [hdecomp_real]
    linarith

/-! ### 3. Subgraph Average-Degree Bounds Across Hamming Graph Carriers -/

/-- For `1 ≤ k` and any nonempty finite vertex subset `W` of `SimpleGraph.uniformHammingGraph n k`,
the induced average degree on `W` is at most `(k - 1) * log₂ #W`. -/
theorem inducedAverageDegree_uniformHammingGraph_le {n k : ℕ} (hk : 1 ≤ k)
    {W : Finset (Fin n → Fin k)} (hW : W.Nonempty) :
    (uniformHammingGraph n k).inducedAverageDegree W ≤
      ((k : ℝ) - 1) * Real.logb 2 (#W : ℝ) := by
  rw [inducedAverageDegree_def, div_le_iff₀ (Nat.cast_pos.mpr hW.card_pos)]
  have h := sum_degrees_induce_uniformHammingGraph_le hk hW
  linarith

/-- For `2 ≤ k` and any nonempty finite vertex subset `W` of `SimpleGraph.uniformHammingGraph n k`,
the induced average degree divided by `k - 1` is at most `log₂ #W`. -/
theorem inducedAverageDegree_div_le_logb_uniformHammingGraph {n k : ℕ} (hk : 2 ≤ k)
    {W : Finset (Fin n → Fin k)} (hW : W.Nonempty) :
    (uniformHammingGraph n k).inducedAverageDegree W / ((k : ℝ) - 1) ≤ Real.logb 2 (#W : ℝ) := by
  have hk_pos : 0 < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [div_le_iff₀ hk_pos, mul_comm]
  exact inducedAverageDegree_uniformHammingGraph_le (by omega) hW

private lemma subgraph_averageDegree_le_inducedAverageDegree {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : G.Subgraph) [Fintype S.verts] [DecidableRel S.coe.Adj] :
    S.coe.averageDegree ≤ G.inducedAverageDegree S.verts.toFinset := by
  have hsub : S.coe ≤ G.induce S.verts := fun _ _ hadj ↦ S.adj_sub hadj
  have hmono : S.coe.averageDegree ≤ (G.induce S.verts).averageDegree :=
    averageDegree_mono hsub
  let e : G.induce S.verts ≃g G.induce (S.verts.toFinset : Set V) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨x.1, Set.mem_toFinset.mpr x.2⟩
          invFun := fun x ↦ ⟨x.1, Set.mem_toFinset.mp x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  rw [G.inducedAverageDegree_eq_averageDegree_induce S.verts.toFinset, ← e.averageDegree_eq]
  exact hmono

/-- For `2 ≤ k` and any nonempty finite subgraph `S` of `SimpleGraph.uniformHammingGraph n k`, the
average degree of `S` satisfies `S.coe.averageDegree / (k - 1) ≤ log₂ |V(S)|`. -/
theorem subgraph_averageDegree_div_le_logb_uniformHammingGraph {n k : ℕ} (hk : 2 ≤ k)
    (S : (uniformHammingGraph n k).Subgraph) [Fintype S.verts] [DecidableRel S.coe.Adj]
    (hS : S.verts.Nonempty) :
    S.coe.averageDegree / ((k : ℝ) - 1) ≤ Real.logb 2 (Fintype.card S.verts : ℝ) := by
  have hk_pos : 0 < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hle := subgraph_averageDegree_le_inducedAverageDegree (uniformHammingGraph n k) S
  have hdiv : S.coe.averageDegree / ((k : ℝ) - 1) ≤
      (uniformHammingGraph n k).inducedAverageDegree S.verts.toFinset / ((k : ℝ) - 1) :=
    div_le_div_of_nonneg_right hle hk_pos.le
  have hind := inducedAverageDegree_div_le_logb_uniformHammingGraph (n := n) hk
    (Set.toFinset_nonempty.mpr hS)
  rw [Set.toFinset_card] at hind
  exact hdiv.trans hind

/-- Over any finite coordinate type `ι` and finite alphabet `α` with `2 ≤ |α|`, every nonempty
finite subgraph `S` of `SimpleGraph.hammingGraph ι α` satisfies
`S.coe.averageDegree / (|α| - 1) ≤ log₂ |V(S)|`. -/
theorem subgraph_averageDegree_div_le_logb_hammingGraph {ι α : Type*} [Finite ι] [Fintype α]
    (hα : 2 ≤ Fintype.card α) (S : (hammingGraph ι α).Subgraph) [Fintype S.verts]
    [DecidableRel S.coe.Adj] (hS : S.verts.Nonempty) :
    S.coe.averageDegree / ((Fintype.card α : ℝ) - 1) ≤
      Real.logb 2 (Fintype.card S.verts : ℝ) := by
  classical
  cases nonempty_fintype ι
  let n : ℕ := Fintype.card ι
  let k : ℕ := Fintype.card α
  have hk_pos : 0 < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hα
    linarith
  let iso : hammingGraph ι α ≃g uniformHammingGraph n k := by
    rw [uniformHammingGraph_eq_hammingGraph]
    exact hammingGraphCongr (Fintype.equivFin ι) (Fintype.equivFin α)
  let W' : Finset (Fin n → Fin k) := S.verts.toFinset.map iso.toEmbedding.toEmbedding
  have hW'_ne : W'.Nonempty := (Set.toFinset_nonempty.mpr hS).map
  have hW'_card : #W' = Fintype.card S.verts := by
    rw [Finset.card_map, Set.toFinset_card]
  have hmap : (uniformHammingGraph n k).inducedAverageDegree W' =
      (hammingGraph ι α).inducedAverageDegree S.verts.toFinset :=
    inducedAverageDegree_map_embedding iso.toEmbedding S.verts.toFinset
  have hle : S.coe.averageDegree ≤ (uniformHammingGraph n k).inducedAverageDegree W' := by
    rw [hmap]
    exact subgraph_averageDegree_le_inducedAverageDegree (hammingGraph ι α) S
  have hdiv : S.coe.averageDegree / ((k : ℝ) - 1) ≤
      (uniformHammingGraph n k).inducedAverageDegree W' / ((k : ℝ) - 1) :=
    div_le_div_of_nonneg_right hle hk_pos.le
  have hind := inducedAverageDegree_div_le_logb_uniformHammingGraph hα hW'_ne
  rw [hW'_card] at hind
  exact hdiv.trans hind

/-- For `2 ≤ k` and any nonempty finite subgraph `S` of `SimpleGraph.hammingGraph (Fin n) (ZMod k)`,
the average degree of `S` satisfies `S.coe.averageDegree / (k - 1) ≤ log₂ |V(S)|`. -/
theorem subgraph_averageDegree_div_le_logb_hammingGraph_zmod {n k : ℕ} [NeZero k] (hk : 2 ≤ k)
    (S : (hammingGraph (Fin n) (ZMod k)).Subgraph) [Fintype S.verts] [DecidableRel S.coe.Adj]
    (hS : S.verts.Nonempty) :
    S.coe.averageDegree / ((k : ℝ) - 1) ≤ Real.logb 2 (Fintype.card S.verts : ℝ) := by
  have hcard : Fintype.card (ZMod k) = k := ZMod.card k
  simpa [hcard] using
    subgraph_averageDegree_div_le_logb_hammingGraph (hcard.symm ▸ hk) S hS

/-- Every nonempty finite subgraph `S` of the $n$-dimensional hypercube `SimpleGraph.hypercubeGraph`
satisfies `S.coe.averageDegree ≤ log₂ |V(S)|`. -/
theorem subgraph_averageDegree_le_logb_hypercubeGraph {n : ℕ}
    (S : (hypercubeGraph n).Subgraph) [Fintype S.verts] [DecidableRel S.coe.Adj]
    (hS : S.verts.Nonempty) :
    S.coe.averageDegree ≤ Real.logb 2 (Fintype.card S.verts : ℝ) := by
  have h := @subgraph_averageDegree_div_le_logb_hammingGraph (Fin n) Bool _ _ (by decide) S _ ‹_› hS
  have hcard : (Fintype.card Bool : ℝ) - 1 = 1 := by norm_num
  rwa [hcard, div_one] at h

/-! ### 4. Sharpness and Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- Local finiteness instance for the vertex set of `⊤ : G.Subgraph` on a finite vertex type. -/
local instance instFintypeVertsTop {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype (⊤ : G.Subgraph).verts :=
  Fintype.ofEquiv V
    { toFun := fun v ↦ ⟨v, trivial⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Local decidable adjacency instance on `⊤ : G.Subgraph` induced by `G`. -/
local instance instDecidableRelTopAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (⊤ : G.Subgraph).Adj :=
  ‹DecidableRel G.Adj›

/-- Local finiteness instance for the vertex set of an induced subgraph on a finite subset. -/
local instance instFintypeVertsInduce {V : Type*} {G : SimpleGraph V} (G' : G.Subgraph) (s : Set V)
    [Fintype s] : Fintype (G'.induce s).verts :=
  ‹Fintype s›

/-- Exact sharpness on the full hypercube subgraph `⊤ : (hypercubeGraph n).Subgraph`: the average
degree equals `(n : ℝ) = log₂ |V(⊤)|`. -/
theorem averageDegree_top_hypercubeGraph_eq_logb (n : ℕ)
    [Fintype (⊤ : (hypercubeGraph n).Subgraph).verts]
    [DecidableRel (⊤ : (hypercubeGraph n).Subgraph).coe.Adj] :
    (⊤ : (hypercubeGraph n).Subgraph).coe.averageDegree =
      Real.logb 2 (Fintype.card (⊤ : (hypercubeGraph n).Subgraph).verts : ℝ) := by
  have hiso : (⊤ : (hypercubeGraph n).Subgraph).coe ≃g hypercubeGraph n := Subgraph.topIso
  rw [hiso.averageDegree_eq, (isRegularOfDegree_hypercubeGraph n).averageDegree_eq]
  have hcard : Fintype.card (⊤ : (hypercubeGraph n).Subgraph).verts = 2 ^ n := by
    rw [Fintype.card_congr hiso.toEquiv, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
    mul_one]

/-- Intended-domain witness in the non-binary regime (`k = 3`, ternary $3$-cube
`SimpleGraph.uniformHammingGraph 3 3`): the full subgraph `⊤` has nonempty vertex set, strictly
positive average degree, and satisfies `averageDegree / (3 - 1) ≤ log₂ |V(⊤)|`. -/
theorem averageDegree_div_le_logb_uniformHammingGraph_three_three :
    (⊤ : (uniformHammingGraph 3 3).Subgraph).verts.Nonempty ∧
      0 < (⊤ : (uniformHammingGraph 3 3).Subgraph).coe.averageDegree ∧
      (⊤ : (uniformHammingGraph 3 3).Subgraph).coe.averageDegree / ((3 : ℝ) - 1) ≤
        Real.logb 2 (Fintype.card (⊤ : (uniformHammingGraph 3 3).Subgraph).verts : ℝ) := by
  have hne : (⊤ : (uniformHammingGraph 3 3).Subgraph).verts.Nonempty := ⟨fun _ ↦ 0, trivial⟩
  have hiso : (⊤ : (uniformHammingGraph 3 3).Subgraph).coe ≃g uniformHammingGraph 3 3 :=
    Subgraph.topIso
  have havg : (⊤ : (uniformHammingGraph 3 3).Subgraph).coe.averageDegree = 6 := by
    rw [hiso.averageDegree_eq, (isRegularOfDegree_uniformHammingGraph 3 3).averageDegree_eq]
    norm_num
  refine ⟨hne, by linarith, ?_⟩
  exact subgraph_averageDegree_div_le_logb_uniformHammingGraph (by decide) _ hne

/-- Proper non-empty, non-spanning subgraph witness on `SimpleGraph.uniformHammingGraph 3 3`
(`k = 3`): the induced subgraph on `{0, update 0 0 1}` satisfies `S ≠ ⊥`, `S ≠ ⊤`,
`S.verts.Nonempty`, `0 < S.coe.averageDegree`, and
`S.coe.averageDegree / (3 - 1) ≤ log₂ |V(S)|`. -/
theorem averageDegree_induce_edge_uniformHammingGraph_three_three :
    let u : Fin 3 → Fin 3 := fun _ ↦ 0
    let v : Fin 3 → Fin 3 := Function.update u 0 1
    let W : Finset (Fin 3 → Fin 3) := {u, v}
    let S : (uniformHammingGraph 3 3).Subgraph :=
      (⊤ : (uniformHammingGraph 3 3).Subgraph).induce (W : Set (Fin 3 → Fin 3))
    S ≠ ⊥ ∧ S ≠ ⊤ ∧ S.verts.Nonempty ∧ 0 < S.coe.averageDegree ∧
      S.coe.averageDegree / ((3 : ℝ) - 1) ≤ Real.logb 2 (Fintype.card S.verts : ℝ) := by
  intro u v W S
  have huv_adj : (uniformHammingGraph 3 3).Adj u v :=
    adj_uniformHammingGraph_update u 0 (by decide)
  have hu_mem : u ∈ S.verts := by simp [S, W]
  have hv_mem : v ∈ S.verts := by simp [S, W]
  have hS_ne : S.verts.Nonempty := ⟨u, hu_mem⟩
  have hS_ne_bot : S ≠ ⊥ := by
    intro hbot
    have : u ∈ (⊥ : (uniformHammingGraph 3 3).Subgraph).verts := hbot ▸ hu_mem
    exact this
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    let w : Fin 3 → Fin 3 := fun _ ↦ 2
    have hw_S : w ∈ S.verts := by rw [htop]; trivial
    simp only [S, W, Subgraph.induce_verts, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton] at hw_S
    rcases hw_S with hwu | hwv
    · exact absurd (congrFun hwu 0) (by decide)
    · exact absurd (congrFun hwv 0) (by decide)
  have hS_pos : 0 < S.coe.averageDegree := by
    rw [averageDegree_def]
    have hedge_pos : 0 < #S.coe.edgeFinset := by
      refine Finset.card_pos.mpr ⟨s(⟨u, hu_mem⟩, ⟨v, hv_mem⟩), ?_⟩
      rw [mem_edgeFinset]
      simpa [S, W] using huv_adj
    have hcard_pos : 0 < Fintype.card S.verts := Fintype.card_pos_iff.mpr hS_ne.to_subtype
    positivity
  refine ⟨hS_ne_bot, hS_ne_top, hS_ne, hS_pos, ?_⟩
  exact subgraph_averageDegree_div_le_logb_uniformHammingGraph (by decide) S hS_ne

end Witnesses

end Papers.arxiv_1912_01780

end
