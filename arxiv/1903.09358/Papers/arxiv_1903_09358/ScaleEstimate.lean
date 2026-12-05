module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pankaj K. Agarwal, Hsien-Chih Chang, Allen
   Xiao, "Efficient Algorithms for Geometric Partial Matching", arXiv:1903.09358,
   https://arxiv.org/abs/1903.09358. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_09358.CostScalingBasic
public import Papers.arxiv_1903_09358.ScaleScan
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# Starting Scale Bounds, Counterexample & Corollary 3.5 (Section 3.2)

Formalizes the tree-matching bottleneck theorem, the Case-1 counterexample to the literal upper
bound of Lemma 3.4(ii), the sharp repaired bounds of Lemma 3.4(ii), the literal `θ̄`-optimality of
Lemma 3.4(iii), and Corollary 3.5 (`main.tex:798-825`).

## Main results
* `exists_intraCluster_matching_dist_le`: graph distance `≤ k` bottleneck theorem for
  lexicographically minimal intra-cluster size-`k` matchings.
* `lemma_starting_scale_bounds`: **Lemma 3.4(ii)** sharp bounds
  `c(e_{i*}) ≤ cost(f*) ≤ k · k^q · c(e_{i*})`.
* `lemma_starting_scale_theta_optimal`: **Lemma 3.4(iii)** literal `n^q · c(e_{i*})`-optimality
  with respect to `π = 0`.
* `corollary_goldberg_approx`: **Corollary 3.5** `(1 + ε)`-approximation from `θ_lo`-optimality.
* `lemma_starting_scale_literal_upper_false`: compiling counterexample on standard Lean axioms
  refuting the literal `cost(f*) ≤ n^q · c(e_{i*})` upper bound in Lemma 3.4(ii).
-/

namespace Papers.arxiv_1903_09358

open Cslib.Algorithms.Lean.MaxFlow

public section

variable {r n : ℕ}

/-! #### Tree-Matching Bottleneck Theorem (`L ≤ k`), Lemma 3.4(ii)–(iii) & Counterexample -/

private theorem walk_getVert_reachable_start {V : Type*} {H : SimpleGraph V} {u v : V}
    (p : H.Walk u v) : ∀ {t : ℕ}, t ≤ p.length → H.Reachable u (p.getVert t) := by
  induction p with
  | nil => intro t ht; simp [Nat.le_zero.mp ht]
  | @cons x y z hxy q ih =>
    intro t ht
    cases t with
    | zero => exact .refl _
    | succ t' =>
      simp only [SimpleGraph.Walk.getVert_cons_succ]
      exact (SimpleGraph.Adj.reachable hxy).trans (ih (by simpa using ht))

private theorem walk_getVert_reachable {V : Type*} {H : SimpleGraph V} {u v : V}
    (p : H.Walk u v) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    H.Reachable (p.getVert i) (p.getVert j) :=
  (walk_getVert_reachable_start p hi).symm.trans (walk_getVert_reachable_start p hj)

private theorem walk_getVert_dist_le {V : Type*} {H : SimpleGraph V} {u v : V}
    (p : H.Walk u v) : ∀ {i j : ℕ}, i ≤ j → j ≤ p.length →
      H.dist (p.getVert i) (p.getVert j) ≤ j - i := by
  induction p with
  | nil =>
    intro i j hij hj
    have hi : i = 0 := by simp at hj; omega
    have hj0 : j = 0 := by simp at hj; omega
    subst hi; subst hj0; simp
  | @cons x y z hxy q ih =>
    intro i j hij hj
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j' =>
        simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ, Nat.sub_zero]
        have hstep : H.dist x (q.getVert j') ≤ H.dist x y + H.dist y (q.getVert j') :=
          (SimpleGraph.Adj.reachable hxy).dist_triangle_left _
        have h1 : H.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
        have h2 : H.dist y (q.getVert j') ≤ j' := by
          simpa using ih (i := 0) (j := j') (Nat.zero_le _) (by simpa using hj)
        omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [SimpleGraph.Walk.getVert_cons_succ, Nat.succ_sub_succ_eq_sub]
        exact ih (Nat.le_of_succ_le_succ hij) (by simpa using hj)

private theorem shortest_walk_getVert_dist {V : Type*} {H : SimpleGraph V} {u v : V}
    {p : H.Walk u v} (hp : p.length = H.dist u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    H.dist (p.getVert i) (p.getVert j) = j - i := by
  have h1 : H.dist u (p.getVert i) ≤ i := by
    simpa using walk_getVert_dist_le p (Nat.zero_le i) (le_trans hij hj)
  have h2 : H.dist (p.getVert i) (p.getVert j) ≤ j - i := walk_getVert_dist_le p hij hj
  have h3 : H.dist (p.getVert j) v ≤ p.length - j := by
    simpa [SimpleGraph.Walk.getVert_length] using walk_getVert_dist_le p hj le_rfl
  have hr1 : H.Reachable u (p.getVert i) := by
    simpa using walk_getVert_reachable p (Nat.zero_le _) (le_trans hij hj)
  have hr2 : H.Reachable (p.getVert i) (p.getVert j) :=
    walk_getVert_reachable p (le_trans hij hj) hj
  have htri1 : H.dist u v ≤ H.dist u (p.getVert i) + H.dist (p.getVert i) v :=
    hr1.dist_triangle_left v
  have htri2 :
      H.dist (p.getVert i) v ≤ H.dist (p.getVert i) (p.getVert j) + H.dist (p.getVert j) v :=
    hr2.dist_triangle_left v
  omega

private theorem walk_getVert_inj_of_isPath {V : Type*} {H : SimpleGraph V} {u v : V}
    {p : H.Walk u v} (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  have hnodup : p.support.Nodup := hp.support_nodup
  have hlen : p.support.length = p.length + 1 := p.length_support
  have hgi : p.support[i]'(by omega) = p.getVert i := p.getVert_eq_support_getElem hi |>.symm
  have hgj : p.support[j]'(by omega) = p.getVert j := p.getVert_eq_support_getElem hj |>.symm
  exact (List.Nodup.getElem_inj_iff hnodup).mp (hgi.trans (heq.trans hgj.symm))

private theorem walk_adj_getVert_succ {V : Type*} {H : SimpleGraph V} {u v : V}
    (w : H.Walk u v) : ∀ {i : ℕ}, i < w.length → H.Adj (w.getVert i) (w.getVert (i + 1)) := by
  induction w with
  | nil => intro i hi; simp at hi
  | @cons x y z hxy q ih =>
    intro i hi
    cases i with
    | zero => simpa using hxy
    | succ i' => exact ih (by simpa using hi)

private theorem lpDistPow_le_of_walk (p q : ℕ+)
    {ptsA : Fin r → EuclideanSpace ℝ (Fin 2)} {ptsB : Fin n → EuclideanSpace ℝ (Fin 2)}
    {H : SimpleGraph (Fin r ⊕ Fin n)} {B : ℝ}
    (hEdge : ∀ u v, H.Adj u v → mstEdgeWeight p q ptsA ptsB s(u, v) ≤ B)
    {u v : Fin r ⊕ Fin n} (w : H.Walk u v) :
    lpDistPow p q (Sum.elim ptsA ptsB u) (Sum.elim ptsA ptsB v) ≤ (w.length : ℝ) ^ (q : ℕ) * B := by
  let pts : Fin (w.length + 1) → EuclideanSpace ℝ (Fin 2) :=
    fun i => Sum.elim ptsA ptsB (w.getVert i.1)
  have hstep : ∀ i : Fin w.length, lpDistPow p q (pts i.castSucc) (pts i.succ) ≤ B := by
    intro i
    have hadj : H.Adj (w.getVert i.1) (w.getVert (i.1 + 1)) := walk_adj_getVert_succ w i.2
    simpa [pts, mstEdgeWeight_mk] using hEdge _ _ hadj
  have h := lpDistPow_le_of_chain p q pts hstep
  simpa [pts, SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] using h

/-- **Tree-Matching Bottleneck Theorem**: whenever a graph `H` on `Fin r ⊕ Fin n` admits an
intra-cluster matching of size `k`, there exists an intra-cluster matching `M` of size `k` in `H`
every edge `(a, b) ∈ M` of which has graph distance `H.dist (.inl a) (.inr b) ≤ k`.

This sharp structural bound simultaneously yields the repaired upper bound `k · k^q · c(e_{i*})`
for Lemma 3.4(ii) and the literal `n^q · c(e_{i*})`-optimality of Lemma 3.4(iii). -/
theorem exists_intraCluster_matching_dist_le (H : SimpleGraph (Fin r ⊕ Fin n)) (k : ℕ)
    (hex : ∃ M : Finset (Fin r × Fin n), IsPartialMatching k M ∧ IsIntraCluster H M) :
    ∃ M : Finset (Fin r × Fin n),
      IsPartialMatching k M ∧ IsIntraCluster H M ∧
        ∀ e ∈ M, H.dist (.inl e.1) (.inr e.2) ≤ k := by
  classical
  let valid : Finset (Finset (Fin r × Fin n)) :=
    Finset.univ.filter fun M => IsPartialMatching k M ∧ IsIntraCluster H M
  have hne : valid.Nonempty := by
    obtain ⟨M, h1, h2⟩ := hex
    exact ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
  let sumD : Finset (Fin r × Fin n) → ℕ := fun M =>
    ∑ e ∈ M, H.dist (.inl e.1) (.inr e.2)
  let sumD2 : Finset (Fin r × Fin n) → ℕ := fun M =>
    ∑ e ∈ M, (H.dist (.inl e.1) (.inr e.2)) ^ 2
  -- Minimize `sumD` first, then `sumD2` among `sumD`-minimizers
  obtain ⟨M₀, hM₀_mem, hM₀_min⟩ := valid.exists_min_image sumD hne
  let bestD := valid.filter fun M => sumD M = sumD M₀
  have hbest_ne : bestD.Nonempty :=
    ⟨M₀, Finset.mem_filter.mpr ⟨hM₀_mem, rfl⟩⟩
  obtain ⟨M, hM_best, hM_min2⟩ := bestD.exists_min_image sumD2 hbest_ne
  obtain ⟨hM_valid, hM_sumD⟩ := Finset.mem_filter.mp hM_best
  obtain ⟨hM_pm, hM_intra⟩ := (Finset.mem_filter.mp hM_valid).2
  have hM_minD : ∀ M' ∈ valid, sumD M ≤ sumD M' := fun M' hM' => hM_sumD ▸ hM₀_min M' hM'
  have hM_min2' : ∀ M' ∈ valid, sumD M' = sumD M → sumD2 M ≤ sumD2 M' := fun M' hM' hEq =>
    hM_min2 M' (Finset.mem_filter.mpr ⟨hM', hEq.trans hM_sumD⟩)
  refine ⟨M, hM_pm, hM_intra, fun e he => ?_⟩
  rcases e with ⟨a, b⟩
  obtain ⟨p, hp_path, hp_len⟩ := (hM_intra (a, b) he).exists_path_of_dist
  set L := p.length
  rw [← hp_len]
  by_cases hL : L ≤ 1
  · have hk1 : 1 ≤ k := by
      rw [← hM_pm.2]; exact Finset.card_pos.mpr ⟨(a, b), he⟩
    omega
  push Not at hL
  -- Every internal vertex `p.getVert i` (`1 ≤ i < L`) is matched in `M` and not to another internal
  -- vertex, nor to `inl a` or `inr b`.
  have hdist_sub : ∀ {i j : ℕ}, i ≤ j → j ≤ L → H.dist (p.getVert i) (p.getVert j) = j - i :=
    fun hij hj => shortest_walk_getVert_dist hp_len hij hj
  have hdist_0 : ∀ {i : ℕ}, i ≤ L → H.dist (.inl a) (p.getVert i) = i := by
    intro i hi
    simpa [SimpleGraph.Walk.getVert_zero] using hdist_sub (Nat.zero_le i) hi
  have hdist_L : ∀ {i : ℕ}, i ≤ L → H.dist (p.getVert i) (.inr b) = L - i := by
    intro i hi
    have h := hdist_sub hi le_rfl
    rwa [show p.getVert L = .inr b from p.getVert_length] at h
  have hreach_0 : ∀ {i : ℕ}, i ≤ L → H.Reachable (.inl a) (p.getVert i) := by
    intro i hi
    simpa [SimpleGraph.Walk.getVert_zero] using walk_getVert_reachable p (Nat.zero_le _) hi
  have hreach_L : ∀ {i : ℕ}, i ≤ L → H.Reachable (p.getVert i) (.inr b) := by
    intro i hi
    have h := walk_getVert_reachable p hi le_rfl
    rwa [show p.getVert L = .inr b from p.getVert_length] at h
  have hne_0 : ∀ {i : ℕ}, 0 < i → i ≤ L → p.getVert i ≠ .inl a := fun hi hiL hEq => by
    have h0 : p.getVert 0 = .inl a := p.getVert_zero
    have := walk_getVert_inj_of_isPath hp_path hiL (Nat.zero_le _) (hEq.trans h0.symm)
    omega
  have hne_L : ∀ {i : ℕ}, i < L → p.getVert i ≠ .inr b := fun hiL hEq => by
    have hL0 : p.getVert L = .inr b := p.getVert_length
    have := walk_getVert_inj_of_isPath hp_path (le_of_lt hiL) le_rfl (hEq.trans hL0.symm)
    omega
  -- Claim 1: every internal vertex is matched in `M`
  have hmatched : ∀ i : ℕ, 0 < i → i < L →
      match p.getVert i with
      | .inl a' => ∃ b', (a', b') ∈ M
      | .inr b' => ∃ a', (a', b') ∈ M := by
    intro i hi0 hiL
    cases hvi : p.getVert i with
    | inl a' =>
      by_contra hnone
      push Not at hnone
      let M' := insert (a', b) (M.erase (a, b))
      have ha'ne : a' ≠ a := fun h => hne_0 hi0 (le_of_lt hiL) (hvi.trans (congrArg Sum.inl h))
      have hnotMem : (a', b) ∉ M.erase (a, b) := fun hm =>
        hnone b (Finset.mem_of_mem_erase hm)
      have hM'_pm : IsPartialMatching k M' := by
        refine ⟨⟨fun _ _ => rfl, ?_, ?_⟩, ?_⟩
        · intro x y₁ y₂ h1 h2
          rcases Finset.mem_insert.mp h1 with h1 | h1 <;>
            rcases Finset.mem_insert.mp h2 with h2 | h2
          · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
          · exact (hnone y₂ ((Prod.mk.inj h1).1 ▸ Finset.mem_of_mem_erase h2)).elim
          · exact (hnone y₁ ((Prod.mk.inj h2).1 ▸ Finset.mem_of_mem_erase h1)).elim
          · exact hM_pm.1.2.1 x y₁ y₂ (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2)
        · intro x₁ x₂ y h1 h2
          rcases Finset.mem_insert.mp h1 with h1 | h1 <;>
            rcases Finset.mem_insert.mp h2 with h2 | h2
          · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
          · have hy : y = b := (Prod.mk.inj h1).2
            have hx₂ : x₂ = a := hM_pm.1.2.2 x₂ a b (hy ▸ Finset.mem_of_mem_erase h2) he
            exact ((Finset.mem_erase.mp h2).1 (Prod.ext hx₂ hy)).elim
          · have hy : y = b := (Prod.mk.inj h2).2
            have hx₁ : x₁ = a := hM_pm.1.2.2 x₁ a b (hy ▸ Finset.mem_of_mem_erase h1) he
            exact ((Finset.mem_erase.mp h1).1 (Prod.ext hx₁ hy)).elim
          · exact hM_pm.1.2.2 x₁ x₂ y (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2)
        · rw [Finset.card_insert_of_notMem hnotMem, Finset.card_erase_of_mem he, hM_pm.2]
          have hk1 : 1 ≤ k := by rw [← hM_pm.2]; exact Finset.card_pos.mpr ⟨(a, b), he⟩
          omega
      have hM'_intra : IsIntraCluster H M' := by
        intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | he'
        · exact hvi ▸ hreach_L (le_of_lt hiL)
        · exact hM_intra e' (Finset.mem_of_mem_erase he')
      have hmin := hM_minD M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'_pm, hM'_intra⟩)
      have hsumM : sumD M = H.dist (.inl a) (.inr b) + sumD (M.erase (a, b)) :=
        (Finset.add_sum_erase M (fun e => H.dist (.inl e.1) (.inr e.2)) he).symm
      have hsumM' : sumD M' = H.dist (.inl a') (.inr b) + sumD (M.erase (a, b)) :=
        Finset.sum_insert hnotMem
      have hd1 : H.dist (.inl a') (.inr b) = L - i := hvi ▸ hdist_L (le_of_lt hiL)
      dsimp only [sumD] at *
      omega
    | inr b' =>
      by_contra hnone
      push Not at hnone
      let M' := insert (a, b') (M.erase (a, b))
      have hnotMem : (a, b') ∉ M.erase (a, b) := fun hm =>
        hnone a (Finset.mem_of_mem_erase hm)
      have hM'_pm : IsPartialMatching k M' := by
        refine ⟨⟨fun _ _ => rfl, ?_, ?_⟩, ?_⟩
        · intro x y₁ y₂ h1 h2
          rcases Finset.mem_insert.mp h1 with h1 | h1 <;>
            rcases Finset.mem_insert.mp h2 with h2 | h2
          · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
          · have hx : x = a := (Prod.mk.inj h1).1
            have hy₂ : y₂ = b := hM_pm.1.2.1 a y₂ b (hx ▸ Finset.mem_of_mem_erase h2) he
            exact ((Finset.mem_erase.mp h2).1 (Prod.ext hx hy₂)).elim
          · have hx : x = a := (Prod.mk.inj h2).1
            have hy₁ : y₁ = b := hM_pm.1.2.1 a y₁ b (hx ▸ Finset.mem_of_mem_erase h1) he
            exact ((Finset.mem_erase.mp h1).1 (Prod.ext hx hy₁)).elim
          · exact hM_pm.1.2.1 x y₁ y₂ (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2)
        · intro x₁ x₂ y h1 h2
          rcases Finset.mem_insert.mp h1 with h1 | h1 <;>
            rcases Finset.mem_insert.mp h2 with h2 | h2
          · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
          · exact (hnone x₂ ((Prod.mk.inj h1).2 ▸ Finset.mem_of_mem_erase h2)).elim
          · exact (hnone x₁ ((Prod.mk.inj h2).2 ▸ Finset.mem_of_mem_erase h1)).elim
          · exact hM_pm.1.2.2 x₁ x₂ y (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2)
        · rw [Finset.card_insert_of_notMem hnotMem, Finset.card_erase_of_mem he, hM_pm.2]
          have hk1 : 1 ≤ k := by rw [← hM_pm.2]; exact Finset.card_pos.mpr ⟨(a, b), he⟩
          omega
      have hM'_intra : IsIntraCluster H M' := by
        intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | he'
        · exact hvi ▸ hreach_0 (le_of_lt hiL)
        · exact hM_intra e' (Finset.mem_of_mem_erase he')
      have hmin := hM_minD M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'_pm, hM'_intra⟩)
      have hsumM : sumD M = H.dist (.inl a) (.inr b) + sumD (M.erase (a, b)) :=
        (Finset.add_sum_erase M (fun e => H.dist (.inl e.1) (.inr e.2)) he).symm
      have hsumM' : sumD M' = H.dist (.inl a) (.inr b') + sumD (M.erase (a, b)) :=
        Finset.sum_insert hnotMem
      have hd1 : H.dist (.inl a) (.inr b') = i := hvi ▸ hdist_0 (le_of_lt hiL)
      dsimp only [sumD] at *
      omega
  -- Claim 2: no two distinct internal vertices are matched to each other in `M`
  have hno_internal : ∀ {i j : ℕ}, 0 < i → i < j → j < L →
      ∀ (a' : Fin r) (b' : Fin n), (a', b') ∈ M →
        ¬((p.getVert i = .inl a' ∧ p.getVert j = .inr b') ∨
          (p.getVert i = .inr b' ∧ p.getVert j = .inl a')) := by
    intro i j hi0 hij hjL a' b' ha'b' hcase
    have hne_ab : (a', b') ≠ (a, b) := by
      intro hEq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hne_0 hi0 (by omega) h1
      · exact hne_L (by omega) h1
    have ha'_ne : a' ≠ a := fun h => hne_ab (Prod.ext h (hM_pm.1.2.1 a b' b (h ▸ ha'b') he))
    have hb'_ne : b' ≠ b := fun h => hne_ab (Prod.ext (hM_pm.1.2.2 a' a b (h ▸ ha'b') he) h)
    let M₀' := (M.erase (a, b)).erase (a', b')
    let M' := insert (a, b') (insert (a', b) M₀')
    have hha'b'_mem : (a', b') ∈ M.erase (a, b) := Finset.mem_erase.mpr ⟨hne_ab, ha'b'⟩
    have ha'b_not : (a', b) ∉ M₀' := fun hm =>
      ha'_ne (hM_pm.1.2.2 a' a b (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)) he)
    have hab'_not : (a, b') ∉ insert (a', b) M₀' := by
      rw [Finset.mem_insert]; push Not
      exact ⟨fun h => ha'_ne (Prod.mk.inj h).1.symm, fun hm =>
        hb'_ne (hM_pm.1.2.1 a b' b (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)) he)⟩
    have hM'_pm : IsPartialMatching k M' := by
      refine ⟨⟨fun _ _ => rfl, ?_, ?_⟩, ?_⟩
      · intro x y₁ y₂ h1 h2
        have hmem : ∀ u v, (u, v) ∈ M₀' → u ≠ a ∧ u ≠ a' ∧ v ≠ b ∧ v ≠ b' := by
          intro u v huv
          have huvM : (u, v) ∈ M := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huv)
          have h1' := (Finset.mem_erase.mp (Finset.mem_erase.mp huv).2).1
          have h2' := (Finset.mem_erase.mp huv).1
          refine ⟨fun hu => h1' (Prod.ext hu (hM_pm.1.2.1 a v b (hu ▸ huvM) he)),
            fun hu => h2' (Prod.ext hu (hM_pm.1.2.1 a' v b' (hu ▸ huvM) ha'b')),
            fun hv => h1' (Prod.ext (hM_pm.1.2.2 u a b (hv ▸ huvM) he) hv),
            fun hv => h2' (Prod.ext (hM_pm.1.2.2 u a' b' (hv ▸ huvM) ha'b') hv)⟩
        simp only [M', Finset.mem_insert, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h1 <;>
          rcases h2 with ⟨hxa, rfl⟩ | ⟨hxa', rfl⟩ | h2
        · rfl
        · exact (ha'_ne hxa'.symm).elim
        · exact ((hmem _ _ h2).1 rfl).elim
        · exact (ha'_ne hxa).elim
        · rfl
        · exact ((hmem _ _ h2).2.1 rfl).elim
        · exact ((hmem _ _ h1).1 hxa).elim
        · exact ((hmem _ _ h1).2.1 hxa').elim
        · exact hM_pm.1.2.1 x y₁ y₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1))
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2))
      · intro x₁ x₂ y h1 h2
        have hmem : ∀ u v, (u, v) ∈ M₀' → u ≠ a ∧ u ≠ a' ∧ v ≠ b ∧ v ≠ b' := by
          intro u v huv
          have huvM : (u, v) ∈ M := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huv)
          have h1' := (Finset.mem_erase.mp (Finset.mem_erase.mp huv).2).1
          have h2' := (Finset.mem_erase.mp huv).1
          refine ⟨fun hu => h1' (Prod.ext hu (hM_pm.1.2.1 a v b (hu ▸ huvM) he)),
            fun hu => h2' (Prod.ext hu (hM_pm.1.2.1 a' v b' (hu ▸ huvM) ha'b')),
            fun hv => h1' (Prod.ext (hM_pm.1.2.2 u a b (hv ▸ huvM) he) hv),
            fun hv => h2' (Prod.ext (hM_pm.1.2.2 u a' b' (hv ▸ huvM) ha'b') hv)⟩
        simp only [M', Finset.mem_insert, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h1 <;>
          rcases h2 with ⟨rfl, hyb'⟩ | ⟨rfl, hyb⟩ | h2
        · rfl
        · exact (hb'_ne hyb).elim
        · exact ((hmem _ _ h2).2.2.2 rfl).elim
        · exact (hb'_ne hyb'.symm).elim
        · rfl
        · exact ((hmem _ _ h2).2.2.1 rfl).elim
        · exact ((hmem _ _ h1).2.2.2 hyb').elim
        · exact ((hmem _ _ h1).2.2.1 hyb).elim
        · exact hM_pm.1.2.2 x₁ x₂ y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1))
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2))
      · rw [Finset.card_insert_of_notMem hab'_not, Finset.card_insert_of_notMem ha'b_not,
          Finset.card_erase_of_mem hha'b'_mem, Finset.card_erase_of_mem he, hM_pm.2]
        have hk2 : 2 ≤ k := by
          rw [← hM_pm.2]
          have hsub : {(a, b), (a', b')} ⊆ M := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have h2 : ({(a, b), (a', b')} : Finset _).card = 2 :=
            Finset.card_pair (Ne.symm hne_ab)
          exact h2 ▸ Finset.card_le_card hsub
        omega
    have hM'_intra : IsIntraCluster H M' := by
      intro e' he'
      simp only [M', Finset.mem_insert] at he'
      rcases he' with rfl | rfl | he'
      · rcases hcase with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2 ▸ hreach_0 (le_of_lt hjL)
        · exact h1 ▸ hreach_0 (by omega)
      · rcases hcase with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1 ▸ hreach_L (by omega)
        · exact h2 ▸ hreach_L (le_of_lt hjL)
      · exact hM_intra e' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he'))
    have hM'_valid : M' ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'_pm, hM'_intra⟩
    have hsumD_M : sumD M = H.dist (.inl a) (.inr b) + H.dist (.inl a') (.inr b') + sumD M₀' := by
      have h1 := (Finset.add_sum_erase M (fun e => H.dist (.inl e.1) (.inr e.2)) he).symm
      have h2 := (Finset.add_sum_erase (M.erase (a, b))
        (fun e => H.dist (.inl e.1) (.inr e.2)) hha'b'_mem).symm
      dsimp only [sumD, M₀'] at *
      omega
    have hsumD_M' :
        sumD M' = H.dist (.inl a) (.inr b') + H.dist (.inl a') (.inr b) + sumD M₀' := by
      dsimp only [sumD, M']
      rw [Finset.sum_insert hab'_not, Finset.sum_insert ha'b_not]
      dsimp only
      omega
    have hsumD2_M : sumD2 M =
        (H.dist (.inl a) (.inr b)) ^ 2 + (H.dist (.inl a') (.inr b')) ^ 2 + sumD2 M₀' := by
      have h1 := (Finset.add_sum_erase M (fun e => (H.dist (.inl e.1) (.inr e.2)) ^ 2) he).symm
      have h2 := (Finset.add_sum_erase (M.erase (a, b))
        (fun e => (H.dist (.inl e.1) (.inr e.2)) ^ 2) hha'b'_mem).symm
      dsimp only [sumD2, M₀'] at *
      omega
    have hsumD2_M' : sumD2 M' =
        (H.dist (.inl a) (.inr b')) ^ 2 + (H.dist (.inl a') (.inr b)) ^ 2 + sumD2 M₀' := by
      dsimp only [sumD2, M']
      rw [Finset.sum_insert hab'_not, Finset.sum_insert ha'b_not]
      dsimp only
      omega
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hd_ab' : H.dist (.inl a) (.inr b') = j := h2 ▸ hdist_0 (le_of_lt hjL)
      have hd_a'b : H.dist (.inl a') (.inr b) = L - i := h1 ▸ hdist_L (by omega)
      have hd_a'b' : H.dist (.inl a') (.inr b') = j - i := by
        rw [← h1, ← h2]; exact hdist_sub (le_of_lt hij) (le_of_lt hjL)
      have hsumD_eq : sumD M' = sumD M := by
        rw [hsumD_M', hsumD_M, ← hp_len, hd_ab', hd_a'b, hd_a'b']
        omega
      have hmin2 := hM_min2' M' hM'_valid hsumD_eq
      rw [hsumD2_M, hsumD2_M', ← hp_len, hd_ab', hd_a'b, hd_a'b'] at hmin2
      have hstrict : j ^ 2 + (L - i) ^ 2 < L ^ 2 + (j - i) ^ 2 := by
        zify [show i ≤ L by omega, show i ≤ j by omega]
        nlinarith
      omega
    · have hd_ab' : H.dist (.inl a) (.inr b') = i := h1 ▸ hdist_0 (by omega)
      have hd_a'b : H.dist (.inl a') (.inr b) = L - j := h2 ▸ hdist_L (le_of_lt hjL)
      have hd_a'b' : H.dist (.inl a') (.inr b') = j - i := by
        rw [SimpleGraph.dist_comm, ← h1, ← h2]; exact hdist_sub (le_of_lt hij) (le_of_lt hjL)
      have hminD := hM_minD M' hM'_valid
      rw [hsumD_M, hsumD_M', ← hp_len, hd_ab', hd_a'b, hd_a'b'] at hminD
      omega
  -- Claim 3: injective map from `Fin (L - 1)` into `M.erase (a, b)` gives `L - 1 ≤ k - 1`
  let edgeOfInternal : Fin (L - 1) → Fin r × Fin n := fun t =>
    have ht0 : 0 < t.1 + 1 := Nat.succ_pos _
    have htL : t.1 + 1 < L := by omega
    match hvi : p.getVert (t.1 + 1) with
    | .inl a' =>
      have hex' : ∃ b', (a', b') ∈ M := by
        have := hmatched (t.1 + 1) ht0 htL; rwa [hvi] at this
      (a', Classical.choose hex')
    | .inr b' =>
      have hex' : ∃ a', (a', b') ∈ M := by
        have := hmatched (t.1 + 1) ht0 htL; rwa [hvi] at this
      (Classical.choose hex', b')
  have hedge_mem : ∀ t : Fin (L - 1), edgeOfInternal t ∈ M.erase (a, b) := by
    intro t
    have ht0 : 0 < t.1 + 1 := Nat.succ_pos _
    have htL : t.1 + 1 < L := by omega
    dsimp only [edgeOfInternal]
    split
    · next a' hvi =>
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro hEq
        exact hne_0 ht0 (le_of_lt htL) (hvi.trans (congrArg Sum.inl (Prod.mk.inj hEq).1))
      · exact Classical.choose_spec (p := fun b' => (a', b') ∈ M) _
    · next b' hvi =>
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro hEq
        exact hne_L htL (hvi.trans (congrArg Sum.inr (Prod.mk.inj hEq).2))
      · exact Classical.choose_spec (p := fun a' => (a', b') ∈ M) _
  have hedge_inj : Function.Injective edgeOfInternal := by
    intro t₁ t₂ hEq
    by_contra hne
    have hlt_or : t₁.1 < t₂.1 ∨ t₂.1 < t₁.1 := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have haux : ∀ u v : Fin (L - 1), u.1 < v.1 → edgeOfInternal u = edgeOfInternal v → False := by
      intro u v huv heq
      have hu0 : 0 < u.1 + 1 := Nat.succ_pos _
      have huv' : u.1 + 1 < v.1 + 1 := by omega
      have hvL : v.1 + 1 < L := by omega
      have huM : edgeOfInternal u ∈ M := Finset.mem_of_mem_erase (hedge_mem u)
      have hvM : edgeOfInternal v ∈ M := Finset.mem_of_mem_erase (hedge_mem v)
      have hpu : (p.getVert (u.1 + 1) = .inl (edgeOfInternal u).1) ∨
          (p.getVert (u.1 + 1) = .inr (edgeOfInternal u).2) := by
        dsimp only [edgeOfInternal]; split <;> [exact Or.inl ‹_›; exact Or.inr ‹_›]
      have hpv : (p.getVert (v.1 + 1) = .inl (edgeOfInternal v).1) ∨
          (p.getVert (v.1 + 1) = .inr (edgeOfInternal v).2) := by
        dsimp only [edgeOfInternal]; split <;> [exact Or.inl ‹_›; exact Or.inr ‹_›]
      rw [← heq] at hpv
      rcases hpu with huL | huR <;> rcases hpv with hvL' | hvR'
      · have := walk_getVert_inj_of_isPath hp_path (by omega) (by omega) (huL.trans hvL'.symm)
        omega
      · exact hno_internal hu0 huv' hvL _ _ huM (Or.inl ⟨huL, hvR'⟩)
      · exact hno_internal hu0 huv' hvL _ _ huM (Or.inr ⟨huR, hvL'⟩)
      · have := walk_getVert_inj_of_isPath hp_path (by omega) (by omega) (huR.trans hvR'.symm)
        omega
    rcases hlt_or with h | h
    · exact haux t₁ t₂ h hEq
    · exact haux t₂ t₁ h hEq.symm
  have hcard_le : L - 1 ≤ (M.erase (a, b)).card := by
    have h1 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (L - 1))))
      edgeOfInternal (fun t _ => hedge_mem t) (fun t₁ _ t₂ _ h => hedge_inj h)
    simpa using h1
  rw [Finset.card_erase_of_mem he, hM_pm.2] at hcard_le
  omega

/-- **Lemma 3.4(ii) (sharp repair)** (`lemma:starting_scale`, `main.tex:798-815`):
if `T` is an MST of `(A ∪ B, w)` with edges `es` sorted in nondecreasing order of weight and `i*`
is the smallest prefix index admitting an intra-cluster size-`k` matching (`1 ≤ i* ≤ es.length`),
then letting `e* = es[i* - 1]`:
1. `w e* ≤ matchingCost c M` for every partial matching `M` of size `k`;
2. there exists a partial matching `M` of size `k` with
   `matchingCost c M ≤ k * k^q * w e*` (hence `≤ k * (max r n)^q * w e*`). -/
theorem lemma_starting_scale_bounds (p q : ℕ+)
    (ptsA : Fin r → EuclideanSpace ℝ (Fin 2)) (ptsB : Fin n → EuclideanSpace ℝ (Fin 2))
    {T : SimpleGraph (Fin r ⊕ Fin n)}
    (hMST : SimpleGraph.IsMST ⊤ (mstEdgeWeight p q ptsA ptsB) T)
    {es : List (Sym2 (Fin r ⊕ Fin n))}
    (hes_mem : ∀ e, e ∈ es ↔ e ∈ T.edgeSet)
    (hes_sorted : es.Pairwise fun e₁ e₂ =>
      mstEdgeWeight p q ptsA ptsB e₁ ≤ mstEdgeWeight p q ptsA ptsB e₂)
    {k iStar : ℕ} (hi_pos : 1 ≤ iStar) (hi_le : iStar ≤ es.length)
    (hmin : ¬∃ M : Finset (Fin r × Fin n),
      IsPartialMatching k M ∧ IsIntraCluster (prefixForest es (iStar - 1)) M)
    (hhas : ∃ M : Finset (Fin r × Fin n),
      IsPartialMatching k M ∧ IsIntraCluster (prefixForest es iStar) M) :
    let c : Fin r × Fin n → ℝ := fun e => lpDistPow p q (ptsA e.1) (ptsB e.2)
    let w := mstEdgeWeight p q ptsA ptsB
    let eStar := es[iStar - 1]'(by omega)
    (∀ M : Finset (Fin r × Fin n), IsPartialMatching k M → w eStar ≤ matchingCost c M) ∧
    (∃ M : Finset (Fin r × Fin n), IsPartialMatching k M ∧
      (∀ e ∈ M, c e ≤ (k : ℝ) ^ (q : ℕ) * w eStar) ∧
      matchingCost c M ≤ (k : ℝ) * (k : ℝ) ^ (q : ℕ) * w eStar) := by
  classical
  set c : Fin r × Fin n → ℝ := fun e => lpDistPow p q (ptsA e.1) (ptsB e.2)
  set w := mstEdgeWeight p q ptsA ptsB
  set eStar := es[iStar - 1]'(by omega)
  have hsorted_idx : ∀ {i j : ℕ} (hi : i < es.length) (hj : j < es.length),
      i ≤ j → w es[i] ≤ w es[j] := by
    intro i j hi hj hij
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hes_sorted i j hi hj hlt
  have hT_ge : ∀ e ∈ T.edgeSet, e ∉ (prefixForest es (iStar - 1)).edgeSet → w eStar ≤ w e := by
    intro e heT heNotH
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hes_mem e).mpr heT)
    have hge : iStar - 1 ≤ j := by
      by_contra hlt
      push Not at hlt
      apply heNotH
      have hne_diag : ¬es[j].IsDiag := T.not_isDiag_of_mem_edgeSet heT
      rw [prefixForest_eq_fromEdgeSet, SimpleGraph.edgeSet_fromEdgeSet]
      refine ⟨?_, hne_diag⟩
      simp only [Set.mem_ofPred_eq, List.mem_iff_getElem]
      exact ⟨j, by rw [List.length_take]; omega, by simp⟩
    exact hsorted_idx (by omega) hj hge
  refine ⟨?_, ?_⟩
  · intro M hM
    have hnot_intra : ¬IsIntraCluster (prefixForest es (iStar - 1)) M := fun hi => hmin ⟨M, hM, hi⟩
    rw [isIntraCluster_iff] at hnot_intra
    push Not at hnot_intra
    obtain ⟨⟨a, b⟩, habM, hnot_reach⟩ := hnot_intra
    let H := prefixForest es (iStar - 1)
    let S : Finset (Fin r ⊕ Fin n) := Finset.univ.filter fun v => H.Reachable (.inl a) v
    have haS : .inl a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl _⟩
    have hbS : .inr b ∉ S := fun hm => hnot_reach (Finset.mem_filter.mp hm).2
    have hH_no_cut : ∀ e' ∈ H.edgeSet, ¬SimpleGraph.IsOutgoingEdge T S e' := by
      rintro e' he'H ⟨_, x, hx, y, hy, rfl⟩
      have hadj : H.Adj x y := H.mem_edgeSet.mp he'H
      exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hx).2.trans hadj.reachable⟩)
    have hc_ge : w eStar ≤ c (a, b) := by
      have hcw : c (a, b) = w s(.inl a, .inr b) :=
        (mstEdgeWeight_mk p q ptsA ptsB (.inl a) (.inr b)).symm
      rw [hcw]
      by_cases hmemT : s(.inl a, .inr b) ∈ T.edgeSet
      · refine hT_ge _ hmemT fun hH => ?_
        exact hnot_reach (H.mem_edgeSet.mp hH).reachable
      · have hadj_top : (⊤ : SimpleGraph (Fin r ⊕ Fin n)).Adj (.inl a) (.inr b) := by simp
        obtain ⟨e', houtT, _, hST', hsum⟩ := hMST.1.swap_edge haS hbS hadj_top hmemT w
        have hle_sum := hMST.2 _ hST'
        have hwe'_le : w e' ≤ w s(.inl a, .inr b) := by linarith
        have he'_notH : e' ∉ H.edgeSet := fun hm => hH_no_cut e' hm houtT
        exact (hT_ge e' houtT.mem_edgeSet he'_notH).trans hwe'_le
    have hnn : ∀ e ∈ M, 0 ≤ c e := fun e _ => lpDistPow_nonneg p q _ _
    have hsingle : c (a, b) ≤ matchingCost c M :=
      Finset.single_le_sum hnn habM
    exact hc_ge.trans hsingle
  · obtain ⟨M, hM, hMintra, hMdist⟩ :=
      exists_intraCluster_matching_dist_le (prefixForest es iStar) k hhas
    have hw_nn : 0 ≤ w eStar := mstEdgeWeight_nonneg p q ptsA ptsB eStar
    have hEdge : ∀ u v, (prefixForest es iStar).Adj u v → w s(u, v) ≤ w eStar := by
      intro u v huv
      have hmem : s(u, v) ∈ es.take iStar := by
        simpa [prefixForest_eq_fromEdgeSet, SimpleGraph.fromEdgeSet_adj] using huv.1
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
      have hj_lt : j < iStar := by rw [List.length_take] at hj; omega
      have hj_es : j < es.length := by omega
      have hget' : es[j]'hj_es = s(u, v) := by simpa [List.getElem_take] using hget
      rw [← hget']
      exact hsorted_idx hj_es (by omega) (by omega)
    have hce_le : ∀ e ∈ M, c e ≤ (k : ℝ) ^ (q : ℕ) * w eStar := by
      intro ⟨a, b⟩ habM
      obtain ⟨wpath, hwlen⟩ := (hMintra (a, b) habM).exists_walk_length_eq_dist
      have h1 := lpDistPow_le_of_walk p q hEdge wpath
      have h2 : (wpath.length : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (hwlen ▸ hMdist (a, b) habM)
      have h3 : (wpath.length : ℝ) ^ (q : ℕ) ≤ (k : ℝ) ^ (q : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h2 (q : ℕ)
      exact h1.trans (mul_le_mul_of_nonneg_right h3 hw_nn)
    refine ⟨M, hM, hce_le, ?_⟩
    calc matchingCost c M
      _ = ∑ e ∈ M, c e := rfl
      _ ≤ ∑ _e ∈ M, ((k : ℝ) ^ (q : ℕ) * w eStar) := Finset.sum_le_sum fun e he => hce_le e he
      _ = (M.card : ℝ) * ((k : ℝ) ^ (q : ℕ) * w eStar) := by simp
      _ = (k : ℝ) * (k : ℝ) ^ (q : ℕ) * w eStar := by rw [hM.2]; ring

/-- **Lemma 3.4(iii) (literal)** (`lemma:starting_scale`, `main.tex:810-814`): there exists an
integral circulation `f` of size `k` in `N` that is `θ̄`-optimal with respect to the all-zero
potential `π = 0`, where `θ̄ = (max r n)^q * c(e_{i*})` (in fact even `k^q * c(e_{i*})`-optimal).
-/
theorem lemma_starting_scale_theta_optimal (p q : ℕ+)
    (ptsA : Fin r → EuclideanSpace ℝ (Fin 2)) (ptsB : Fin n → EuclideanSpace ℝ (Fin 2))
    {T : SimpleGraph (Fin r ⊕ Fin n)}
    (hMST : SimpleGraph.IsMST ⊤ (mstEdgeWeight p q ptsA ptsB) T)
    {es : List (Sym2 (Fin r ⊕ Fin n))}
    (hes_mem : ∀ e, e ∈ es ↔ e ∈ T.edgeSet)
    (hes_sorted : es.Pairwise fun e₁ e₂ =>
      mstEdgeWeight p q ptsA ptsB e₁ ≤ mstEdgeWeight p q ptsA ptsB e₂)
    {k iStar : ℕ} (hkr : k ≤ r) (hi_pos : 1 ≤ iStar) (hi_le : iStar ≤ es.length)
    (hmin : ¬∃ M : Finset (Fin r × Fin n),
      IsPartialMatching k M ∧ IsIntraCluster (prefixForest es (iStar - 1)) M)
    (hhas : ∃ M : Finset (Fin r × Fin n),
      IsPartialMatching k M ∧ IsIntraCluster (prefixForest es iStar) M) :
    let c : Fin r × Fin n → ℝ := fun e => lpDistPow p q (ptsA e.1) (ptsB e.2)
    let w := mstEdgeWeight p q ptsA ptsB
    let eStar := es[iStar - 1]'(by omega)
    let θBar := ((max r n : ℕ) : ℝ) ^ (q : ℕ) * w eStar
    ∃ f : IntPseudoflow r n,
      IsCirculation k f ∧ IsThetaOptimal c θBar f (fun _ => 0) := by
  obtain ⟨_, ⟨M, hM, hce_le, _⟩⟩ :=
    lemma_starting_scale_bounds p q ptsA ptsB hMST hes_mem hes_sorted hi_pos hi_le hmin hhas
  set eStar := es[iStar - 1]'(by omega)
  have hw_nn : 0 ≤ mstEdgeWeight p q ptsA ptsB eStar :=
    mstEdgeWeight_nonneg p q ptsA ptsB eStar
  have hθ_ge : (k : ℝ) ^ (q : ℕ) * mstEdgeWeight p q ptsA ptsB eStar ≤
      ((max r n : ℕ) : ℝ) ^ (q : ℕ) * mstEdgeWeight p q ptsA ptsB eStar := by
    refine mul_le_mul_of_nonneg_right ?_ hw_nn
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ (q : ℕ)
    exact_mod_cast le_trans hkr (le_max_left r n)
  have hθ_nn : 0 ≤ ((max r n : ℕ) : ℝ) ^ (q : ℕ) * mstEdgeWeight p q ptsA ptsB eStar := by
    positivity
  refine ⟨flowOfMatching M, isCirculation_flowOfMatching hM, ?_⟩
  intro ⟨arc, fwd⟩ hres
  cases fwd
  · rw [ResArc.inResidual_mk_false] at hres
    rw [ResArc.reducedCost_mk_false]
    cases arc with
    | srcToLeft a => simp only [NetArc.reducedCost_srcToLeft]; linarith
    | rightToSink b => simp only [NetArc.reducedCost_rightToSink]; linarith
    | bip a b =>
      have hab : (a, b) ∈ M := by
        rw [← matchingOfFlow_flowOfMatching M, mem_matchingOfFlow]
        exact hres
      simp only [NetArc.reducedCost_bip]
      linarith [hce_le (a, b) hab, hθ_ge]
  · rw [ResArc.reducedCost_mk_true]
    cases arc with
    | srcToLeft a => simp only [NetArc.reducedCost_srcToLeft]; linarith
    | rightToSink b => simp only [NetArc.reducedCost_rightToSink]; linarith
    | bip a b =>
      simp only [NetArc.reducedCost_bip]
      have hnn : 0 ≤ lpDistPow p q (ptsA a) (ptsB b) := lpDistPow_nonneg p q _ _
      linarith

/-- **Corollary 3.5** (`corollary:goldberg_approx`, `main.tex:820-825`): for any `ε > 0` and
`k ≥ 1`, any `θ_lo`-optimal integral circulation `f` (where `θ_lo = (ε / (6k)) * c(e_{i*})`)
satisfies `cost(f) ≤ (1 + ε) * cost(f*)` for every integral circulation `f*` of size `k`. -/
theorem corollary_goldberg_approx (p q : ℕ+)
    (ptsA : Fin r → EuclideanSpace ℝ (Fin 2)) (ptsB : Fin n → EuclideanSpace ℝ (Fin 2))
    {T : SimpleGraph (Fin r ⊕ Fin n)}
    (hMST : SimpleGraph.IsMST ⊤ (mstEdgeWeight p q ptsA ptsB) T)
    {es : List (Sym2 (Fin r ⊕ Fin n))}
    (hes_mem : ∀ e, e ∈ es ↔ e ∈ T.edgeSet)
    (hes_sorted : es.Pairwise fun e₁ e₂ =>
      mstEdgeWeight p q ptsA ptsB e₁ ≤ mstEdgeWeight p q ptsA ptsB e₂)
    {k iStar : ℕ} (hk : 1 ≤ k) (hi_pos : 1 ≤ iStar) (hi_le : iStar ≤ es.length)
    (hmin : ¬∃ M : Finset (Fin r × Fin n),
      IsPartialMatching k M ∧ IsIntraCluster (prefixForest es (iStar - 1)) M)
    (hhas : ∃ M : Finset (Fin r × Fin n),
      IsPartialMatching k M ∧ IsIntraCluster (prefixForest es iStar) M)
    {ε : ℝ} (hε : 0 < ε)
    {f fStar : IntPseudoflow r n} {π : NetVertex r n → ℝ}
    (hf : IsCirculation k f) (hfStar : IsCirculation k fStar)
    (hopt : IsThetaOptimal (fun e : Fin r × Fin n => lpDistPow p q (ptsA e.1) (ptsB e.2))
      ((ε / (6 * (k : ℝ))) * mstEdgeWeight p q ptsA ptsB (es[iStar - 1]'(by omega))) f π) :
    flowCost (fun e : Fin r × Fin n => lpDistPow p q (ptsA e.1) (ptsB e.2)) f ≤
      (1 + ε) * flowCost (fun e : Fin r × Fin n => lpDistPow p q (ptsA e.1) (ptsB e.2)) fStar := by
  set c : Fin r × Fin n → ℝ := fun e => lpDistPow p q (ptsA e.1) (ptsB e.2)
  set eStar := es[iStar - 1]'(by omega)
  set we := mstEdgeWeight p q ptsA ptsB eStar
  have hwe_nn : 0 ≤ we := mstEdgeWeight_nonneg p q ptsA ptsB eStar
  have hθ_nn : 0 ≤ (ε / (6 * (k : ℝ))) * we := by positivity
  have hadd := lemma_goldberg_cost_add hθ_nn hf hopt hfStar
  have hlb := (lemma_starting_scale_bounds p q ptsA ptsB hMST hes_mem hes_sorted
    hi_pos hi_le hmin hhas).1 (matchingOfFlow fStar) (isPartialMatching_matchingOfFlow hfStar)
  rw [← flowCost_eq_matchingCost] at hlb
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hcancel : 6 * (k : ℝ) * ((ε / (6 * (k : ℝ))) * we) = ε * we := by
    field_simp
  have hmul : ε * we ≤ ε * flowCost c fStar := mul_le_mul_of_nonneg_left hlb (le_of_lt hε)
  linarith

/-! #### Case-1 Counterexample to Literal Lemma 3.4(ii) (`main.tex:808-809`) -/

/-- Collinear planar point `(x, 0)` used in the counterexample to literal Lemma 3.4(ii). -/
noncomputable def cePt (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, 0]

/-- Point set `A = {(0, 0), (1, 0), (2, 0)}` for the Lemma 3.4(ii) counterexample. -/
noncomputable def cePtsA : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i => cePt (i.1 : ℝ)

/-- Point set `B = {(3, 0), (4, 0), (5, 0)}` for the Lemma 3.4(ii) counterexample. -/
noncomputable def cePtsB : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  fun j => cePt ((j.1 + 3 : ℕ) : ℝ)

private def cePos : Fin 3 ⊕ Fin 3 → ℕ
  | .inl i => i.1
  | .inr j => j.1 + 3

/-- Path graph `0 - 1 - 2 - 3 - 4 - 5` forming an MST for the Lemma 3.4(ii) counterexample. -/
def cePath : SimpleGraph (Fin 3 ⊕ Fin 3) :=
  SimpleGraph.fromEdgeSet
    {s(.inl 0, .inl 1), s(.inl 1, .inl 2), s(.inl 2, .inr 0),
     s(.inr 0, .inr 1), s(.inr 1, .inr 2)}

private theorem ce_dist (p : ℕ+) (u v : Fin 3 ⊕ Fin 3) :
    mstEdgeWeight p 1 cePtsA cePtsB s(u, v) = |((cePos u : ℝ) - (cePos v : ℝ))| := by
  have hpt : ∀ w : Fin 3 ⊕ Fin 3, Sum.elim cePtsA cePtsB w = cePt (cePos w : ℝ) := by
    intro w; cases w <;> simp [cePtsA, cePtsB, cePos]
  rw [mstEdgeWeight_mk, hpt u, hpt v, lpDistPow_one]
  have hsnd : (cePt (cePos u : ℝ)) 1 = (cePt (cePos v : ℝ)) 1 := by
    simp [cePt]
  rw [lpDist_eq_abs_of_snd_eq p hsnd]
  simp [cePt]

private theorem cePath_isTree : cePath.IsTree := by
  classical
  have hadj : ∀ u v : Fin 3 ⊕ Fin 3, cePath.Adj u v ↔
      (cePos u + 1 = cePos v ∨ cePos v + 1 = cePos u) := by
    intro u v
    rcases u with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases v with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
      interval_cases i <;> interval_cases j <;>
      simp [cePath, cePos, SimpleGraph.fromEdgeSet_adj, Sym2.eq, Sym2.rel_iff']
  have hconn : cePath.Connected := by
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hreach0 : ∀ w : Fin 3 ⊕ Fin 3, cePath.Reachable (.inl 0) w := by
      intro w
      have h01 : cePath.Adj (.inl 0) (.inl 1) := (hadj _ _).mpr (Or.inl rfl)
      have h12 : cePath.Adj (.inl 1) (.inl 2) := (hadj _ _).mpr (Or.inl rfl)
      have h23 : cePath.Adj (.inl 2) (.inr 0) := (hadj _ _).mpr (Or.inl rfl)
      have h34 : cePath.Adj (.inr 0) (.inr 1) := (hadj _ _).mpr (Or.inl rfl)
      have h45 : cePath.Adj (.inr 1) (.inr 2) := (hadj _ _).mpr (Or.inl rfl)
      rcases w with ⟨i, hi⟩ | ⟨j, hj⟩
      · interval_cases i
        · exact .refl _
        · exact h01.reachable
        · exact h01.reachable.trans h12.reachable
      · interval_cases j
        · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
        · exact h01.reachable.trans (h12.reachable.trans (h23.reachable.trans h34.reachable))
        · exact h01.reachable.trans (h12.reachable.trans (h23.reachable.trans
            (h34.reachable.trans h45.reachable)))
    exact (hreach0 u).symm.trans (hreach0 v)
  have hedge_card : cePath.edgeFinset.card = 5 := by
    have hset : cePath.edgeFinset =
        {s(.inl 0, .inl 1), s(.inl 1, .inl 2), s(.inl 2, .inr 0),
         s(.inr 0, .inr 1), s(.inr 1, .inr 2)} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hadj, Finset.mem_insert,
          Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq]
        rcases u with u | u <;> rcases v with v | v <;> fin_cases u <;> fin_cases v <;> decide
    rw [hset]
    decide
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h1 : Fintype.card ↑cePath.edgeSet = cePath.edgeFinset.card :=
    (Set.toFinset_card cePath.edgeSet).symm
  rw [h1, hedge_card]
  decide

/-- **Case-1 Counterexample to literal Lemma 3.4(ii)** (`main.tex:798-815`, `arXiv:1903.09358`):
for `A = {(0,0), (1,0), (2,0)}`, `B = {(3,0), (4,0), (5,0)}`, `k = 3`, `q = 1`, and any `p ≥ 1`:
* The path `0-1-2-3-4-5` is an MST `T` of `(A ∪ B, w)` whose 5 edges all have weight `1`, so
  `i* = 5` and `c(e_{i*}) = 1`.
* Every partial matching `M` of size `3` has cost `matchingCost c M = 9` (hence `cost(f*) = 9`).
* Yet `3^1 * c(e_{i*}) = 3 < 9` (for `n = max |A| |B| = 3`) and `(3 + 3)^1 * c(e_{i*}) = 6 < 9`
  (for `n = |A ∪ B| = 6`), refuting the literal claim `cost(f*) ≤ n^q * c(e_{i*})` while
  confirming the sharp repaired bound `cost(f*) ≤ k * k^q * c(e_{i*}) = 9`. -/
theorem lemma_starting_scale_literal_upper_false (p : ℕ+) :
    let w := mstEdgeWeight p 1 cePtsA cePtsB
    let c : Fin 3 × Fin 3 → ℝ := fun e => lpDistPow p 1 (cePtsA e.1) (cePtsB e.2)
    let es : List (Sym2 (Fin 3 ⊕ Fin 3)) :=
      [s(.inl 0, .inl 1), s(.inl 1, .inl 2), s(.inl 2, .inr 0),
       s(.inr 0, .inr 1), s(.inr 1, .inr 2)]
    SimpleGraph.IsMST ⊤ w cePath ∧
    (∀ e, e ∈ es ↔ e ∈ cePath.edgeSet) ∧
    (es.Pairwise fun e₁ e₂ => w e₁ ≤ w e₂) ∧
    (¬∃ M : Finset (Fin 3 × Fin 3), IsPartialMatching 3 M ∧ IsIntraCluster (prefixForest es 4) M) ∧
    (∃ M : Finset (Fin 3 × Fin 3), IsPartialMatching 3 M ∧ IsIntraCluster (prefixForest es 5) M) ∧
    w (es[4]'(by decide)) = 1 ∧
    (∀ M : Finset (Fin 3 × Fin 3), IsPartialMatching 3 M → matchingCost c M = 9) ∧
    ((3 : ℝ) ^ 1 * w (es[4]'(by decide)) < 9) ∧
    ((6 : ℝ) ^ 1 * w (es[4]'(by decide)) < 9) := by
  classical
  set w := mstEdgeWeight p 1 cePtsA cePtsB
  set c : Fin 3 × Fin 3 → ℝ := fun e => lpDistPow p 1 (cePtsA e.1) (cePtsB e.2)
  set es : List (Sym2 (Fin 3 ⊕ Fin 3)) :=
    [s(.inl 0, .inl 1), s(.inl 1, .inl 2), s(.inl 2, .inr 0),
     s(.inr 0, .inr 1), s(.inr 1, .inr 2)]
  have hw_ge_one : ∀ e : Sym2 (Fin 3 ⊕ Fin 3), ¬e.IsDiag → (1 : ℝ) ≤ w e := by
    intro e hnd
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
      have hpos_ne : cePos u ≠ cePos v := by
        intro h
        apply huv
        rcases u with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases v with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
          simp only [cePos] at h
        · exact congrArg Sum.inl (Fin.ext h)
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
      rw [show w s(u, v) = |((cePos u : ℝ) - (cePos v : ℝ))| from ce_dist p u v]
      rcases lt_or_gt_of_ne hpos_ne with hlt | hgt
      · have hle : (cePos u : ℝ) + 1 ≤ (cePos v : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have hle : (cePos v : ℝ) + 1 ≤ (cePos u : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]
        linarith
  have hes_mem : ∀ e, e ∈ es ↔ e ∈ cePath.edgeSet := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [es, cePath, SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj,
        Set.mem_insert_iff, Set.mem_singleton_iff, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro h
        refine ⟨h, ?_⟩
        rcases u with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases v with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
          interval_cases i <;> interval_cases j <;> simp_all [Sym2.eq, Sym2.rel_iff']
      · exact And.left
  have hw_es : ∀ e ∈ es, w e = 1 := by
    intro e he
    simp only [es, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      · simp only [w, ce_dist p, cePos]; norm_num
  have hMST : SimpleGraph.IsMST ⊤ w cePath := by
    refine ⟨⟨le_top, cePath_isTree⟩, fun T' hT' => ?_⟩
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    have hce_sum : ∑ e ∈ cePath.edgeFinset, w e = 5 := by
      have h1 : ∑ e ∈ cePath.edgeFinset, w e = ∑ _e ∈ cePath.edgeFinset, (1 : ℝ) :=
        Finset.sum_congr rfl fun e he =>
          hw_es e ((hes_mem e).mpr (SimpleGraph.mem_edgeFinset.mp he))
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : cePath.edgeFinset.card = 5 := by
        have h := (SimpleGraph.isTree_iff_connected_and_card.mp cePath_isTree).2
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
        have h1' : Fintype.card ↑cePath.edgeSet = cePath.edgeFinset.card :=
          (Set.toFinset_card cePath.edgeSet).symm
        have hV : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by decide
        omega
      exact_mod_cast hcard
    have hT'_card : T'.edgeFinset.card = 5 := by
      have h := (SimpleGraph.isTree_iff_connected_and_card.mp hT'.2).2
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
      have h1' : Fintype.card ↑T'.edgeSet = T'.edgeFinset.card :=
        (Set.toFinset_card T'.edgeSet).symm
      have hV : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by decide
      omega
    have hT'_sum : (5 : ℝ) ≤ ∑ e ∈ T'.edgeFinset, w e := by
      calc (5 : ℝ)
        _ = ∑ _e ∈ T'.edgeFinset, (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hT'_card.symm
        _ ≤ ∑ e ∈ T'.edgeFinset, w e := Finset.sum_le_sum fun e he =>
          hw_ge_one e (T'.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he))
    linarith
  have hes_sorted : es.Pairwise fun e₁ e₂ => w e₁ ≤ w e₂ := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj _ => ?_
    rw [hw_es _ (List.getElem_mem hi), hw_es _ (List.getElem_mem hj)]
  have hno4 : ¬∃ M : Finset (Fin 3 × Fin 3),
      IsPartialMatching 3 M ∧ IsIntraCluster (prefixForest es 4) M := by
    rintro ⟨M, hM, hintra⟩
    -- `inr 2` is isolated in `prefixForest es 4`
    have hiso : ∀ v : Fin 3 ⊕ Fin 3, ¬(prefixForest es 4).Adj (.inr 2) v := by
      intro v hadj
      have hmem : s(.inr 2, v) ∈ es.take 4 := by
        simpa [prefixForest_eq_fromEdgeSet, SimpleGraph.fromEdgeSet_adj] using hadj.1
      simp only [es, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
        or_false, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq] at hmem
      rcases v with ⟨j, hj⟩ | ⟨j, hj⟩ <;> interval_cases j <;> simp at hmem
    have hmr : matchedRight M = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [card_matchedRight hM.1, hM.2]
      decide
    have h2mem : (2 : Fin 3) ∈ matchedRight M := by rw [hmr]; exact Finset.mem_univ _
    obtain ⟨a, ha2⟩ := mem_matchedRight.mp h2mem
    have hreach := hintra (a, 2) ha2
    obtain ⟨walk⟩ := hreach.symm
    cases walk with
    | @cons _ w _ hadj _ => exact hiso w hadj
  have hhas5 : ∃ M : Finset (Fin 3 × Fin 3),
      IsPartialMatching 3 M ∧ IsIntraCluster (prefixForest es 5) M := by
    refine ⟨{(0, 0), (1, 1), (2, 2)}, ?_, ?_⟩
    · refine ⟨⟨fun _ _ => rfl, ?_, ?_⟩, by decide⟩ <;> decide
    · have h5 : prefixForest es 5 = cePath := by
        ext u v
        simp [prefixForest_eq_fromEdgeSet, cePath, es, SimpleGraph.fromEdgeSet_adj]
      rw [h5]
      intro e _
      exact cePath_isTree.connected (.inl e.1) (.inr e.2)
  have hw4 : w (es[4]'(by decide)) = 1 := hw_es _ (List.getElem_mem (by decide))
  have hcost9 : ∀ M : Finset (Fin 3 × Fin 3), IsPartialMatching 3 M → matchingCost c M = 9 := by
    intro M hM
    have hml : matchedLeft M = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [card_matchedLeft hM.1, hM.2]; decide
    have hmr : matchedRight M = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [card_matchedRight hM.1, hM.2]; decide
    have hterm : ∀ e ∈ M, c e = ((e.2.1 + 3 : ℕ) : ℝ) - (e.1.1 : ℝ) := by
      intro ⟨a, b⟩ _
      have h1 : c (a, b) = w s(.inl a, .inr b) :=
        (mstEdgeWeight_mk p 1 cePtsA cePtsB (.inl a) (.inr b)).symm
      rw [h1, show w s(.inl a, .inr b) = |((cePos (.inl a) : ℝ) - (cePos (.inr b) : ℝ))| from
        ce_dist p (.inl a) (.inr b)]
      simp only [cePos, Nat.cast_add, Nat.cast_ofNat]
      have hlt : (a.1 : ℝ) ≤ (b.1 : ℝ) + 3 := by
        have : a.1 < 3 := a.2
        exact_mod_cast (by omega : a.1 ≤ b.1 + 3)
      rw [abs_of_nonpos (by linarith)]
      ring
    calc matchingCost c M
      _ = ∑ e ∈ M, (((e.2.1 + 3 : ℕ) : ℝ) - (e.1.1 : ℝ)) := Finset.sum_congr rfl hterm
      _ = (∑ e ∈ M, ((e.2.1 + 3 : ℕ) : ℝ)) - (∑ e ∈ M, (e.1.1 : ℝ)) := Finset.sum_sub_distrib _ _
      _ = (∑ b ∈ matchedRight M, ((b.1 + 3 : ℕ) : ℝ)) - (∑ a ∈ matchedLeft M, (a.1 : ℝ)) := by
        congr 1
        · rw [matchedRight, Finset.sum_image]
          intro e₁ h1 e₂ h2 heq
          exact Prod.ext (hM.1.2.2 e₁.1 e₂.1 e₁.2 h1 (heq.symm ▸ h2)) heq
        · rw [matchedLeft, Finset.sum_image]
          intro e₁ h1 e₂ h2 heq
          exact Prod.ext heq (hM.1.2.1 e₁.1 e₁.2 e₂.2 h1 (heq.symm ▸ h2))
      _ = (∑ b : Fin 3, ((b.1 + 3 : ℕ) : ℝ)) - (∑ a : Fin 3, (a.1 : ℝ)) := by rw [hml, hmr]
      _ = 9 := by simp [Fin.sum_univ_three]; norm_num
  refine ⟨hMST, hes_mem, hes_sorted, hno4, hhas5, hw4, hcost9, ?_, ?_⟩
  · rw [hw4]; norm_num
  · rw [hw4]; norm_num

end

end Papers.arxiv_1903_09358

