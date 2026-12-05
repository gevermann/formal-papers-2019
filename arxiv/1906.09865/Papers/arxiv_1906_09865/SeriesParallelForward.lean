module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Nickerl, "The Minimum Tollbooth
   Problem in Atomic Network Congestion Games with Unsplittable Flows", arXiv:1906.09865,
   https://arxiv.org/abs/1906.09865. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1906_09865.SeriesParallelCongestion
import Mathlib.Tactic.Linarith

/-!
# Section 4: Forward Direction of `satToSPStateMINTB`

This module proves the forward implication `sat_of_satSP`: if the series-parallel
network game `satSPGame ψ.distinctVars ψ` admits a toll vector with at most `n`
tolled edges implementing `satSPState ψ.distinctVars ψ`, then `ψ` is satisfiable.

## Main results

* `Papers.arxiv_1906_09865.sat_of_satSP`
-/

public section

namespace Papers.arxiv_1906_09865

open Cslib.Complexity Cslib.GameTheory Cslib.Logic.PL

/-! ### Forward Direction: `≤ n` Tolls Implementing `satSPState` Implies `ψ.Satisfiable` -/

/-- Deviation walk for witness `p_k`: replaces `u_k - γ_k - u_{k+1}` by `u_k - w_k - u_{k+1}`. -/
private def spWitnessDevBlockWalk (vars : List ℕ) (ψ : CNF ℕ) (k i : ℕ) (hi : i < vars.length) :
    (satSPGame vars ψ).toSimpleGraph.Walk
      ⟨spVU ψ.length i, by grind⟩
      ⟨spVU ψ.length (i + 1), by grind⟩ :=
  if i = k then
    SimpleGraph.Walk.cons (satSPGame_adj_u_w vars ψ hi)
      (SimpleGraph.Walk.cons (satSPGame_adj_w_u1 vars ψ hi) .nil)
  else
    spWitnessBlockWalk vars ψ k i hi

private theorem spWitnessDevBlockWalk_nd (vars : List ℕ) (ψ : CNF ℕ) (k i : ℕ)
    (hi : i < vars.length) :
    (spWitnessDevBlockWalk vars ψ k i hi).support.Nodup ∧
    ∀ v ∈ (spWitnessDevBlockWalk vars ψ k i hi).support.tail,
      spVU ψ.length i < v.1 ∧ v.1 ≤ spVU ψ.length (i + 1) := by
  unfold spWitnessDevBlockWalk; split_ifs with hik
  · refine ⟨?_, ?_⟩
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, Fin.mk.injEq,
        List.nodup_nil, and_true]
      grind
    · intro v hv
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> grind
  · exact spWitnessBlockWalk_nd vars ψ k i hi

theorem card_filter_list_eq_fin_card {α : Type*} (L : List α) (p : α → Bool) :
    (L.filter p).length =
      (Finset.univ.filter fun j : Fin L.length => p (L.getD j.1 L[j.1]) = true).card := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    simp only [List.filter_cons]
    have hsplit : (Finset.univ.filter fun j : Fin (a :: xs).length =>
        p ((a :: xs).getD j.1 (a :: xs)[j.1]) = true).card =
        (Finset.univ.filter fun j : Fin xs.length => p (xs.getD j.1 xs[j.1]) = true).card +
        (if p a = true then 1 else 0) := by
      change (Finset.univ.filter fun j : Fin (xs.length + 1) =>
        p ((a :: xs).getD j.1 (a :: xs)[j.1]) = true).card = _
      rw [Fin.card_filter_univ_succ]
      change (if p a = true then _ + 1 else _) = _
      split_ifs <;> rfl
    rw [hsplit, ← ih]
    cases p a <;> simp

private theorem sp_gamma_not_mem_dev (vars : List ℕ) (ψ : CNF ℕ) {k : ℕ} (hk : k < vars.length)
    {e : Sym2 (Fin (satSPGame vars ψ).numVertices)}
    (he : e = eGamma1 vars ψ k hk ∨ e = eGamma2 vars ψ k hk)
    (hdev : e = eSD vars ψ 0 (Nat.zero_le _) ∨ e = eDU vars ψ 0 (Nat.zero_le _) ∨
      ∃ (i : ℕ) (hi : i < vars.length),
        if i = k then e = eA vars ψ i hi ∨ e = eB vars ψ i hi
        else e = eAlpha1 vars ψ i hi ∨ e = eAlpha2 vars ψ i hi ∨
          e = eBeta1 vars ψ i hi ∨ e = eBeta2 vars ψ i hi) : False := by
  rcases he with rfl | rfl <;>
  · rcases hdev with h | h | ⟨i, hi, h⟩
    · exact sp_edge_vals_ne (by grind) h
    · exact sp_edge_vals_ne (by grind) h
    · split_ifs at h
      · rcases h with h | h
        · exact sp_edge_vals_ne (by grind) h
        · exact sp_edge_vals_ne (by grind) h
      · rcases h with h | h | h | h
        · exact sp_edge_vals_ne (by grind) h
        · exact sp_edge_vals_ne (by grind) h
        · exact sp_edge_vals_ne (by grind) h
        · exact sp_edge_vals_ne (by grind) h

private theorem sp_ab_not_mem_pW (vars : List ℕ) (ψ : CNF ℕ) {k : ℕ} (hk : k < vars.length)
    {e : Sym2 (Fin (satSPGame vars ψ).numVertices)}
    (he : e = eA vars ψ k hk ∨ e = eB vars ψ k hk)
    (hcur : e = eSD vars ψ 0 (Nat.zero_le _) ∨ e = eDU vars ψ 0 (Nat.zero_le _) ∨
      ∃ (i : ℕ) (hi : i < vars.length),
        if i = k then e = eGamma1 vars ψ i hi ∨ e = eGamma2 vars ψ i hi
        else e = eAlpha1 vars ψ i hi ∨ e = eAlpha2 vars ψ i hi ∨
          e = eBeta1 vars ψ i hi ∨ e = eBeta2 vars ψ i hi) : False := by
  rcases he with rfl | rfl <;>
  · rcases hcur with h | h | ⟨i, hi, h⟩
    · exact sp_edge_vals_ne (by grind) h
    · exact sp_edge_vals_ne (by grind) h
    · split_ifs at h
      · rcases h with h | h
        · exact sp_edge_vals_ne (by grind) h
        · exact sp_edge_vals_ne (by grind) h
      · rcases h with h | h | h | h
        · exact sp_edge_vals_ne (by grind) h
        · exact sp_edge_vals_ne (by grind) h
        · exact sp_edge_vals_ne (by grind) h
        · exact sp_edge_vals_ne (by grind) h

private theorem sp_ab_choice_inj (vars : List ℕ) (ψ : CNF ℕ)
    (f : Fin vars.length → Sym2 (Fin (satSPGame vars ψ).numVertices))
    (hf : ∀ k, f k = eA vars ψ k.1 k.2 ∨ f k = eB vars ψ k.1 k.2) :
    Function.Injective f := by
  intro k₁ k₂ heq
  have h1 := hf k₁
  have h2 := hf k₂
  rw [heq] at h1
  rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2'
  · rw [h1', Sym2.eq_iff] at h2'
    rcases h2' with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      (have := congrArg Fin.val ha; exact Fin.ext (by grind))
  · rw [h1'] at h2'; exact absurd h2' (sp_edge_vals_ne (by grind))
  · rw [h1'] at h2'; exact absurd h2' (sp_edge_vals_ne (by grind))
  · rw [h1', Sym2.eq_iff] at h2'
    rcases h2' with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      (have := congrArg Fin.val ha; exact Fin.ext (by grind))

private theorem sp_eA_ne_eB (vars : List ℕ) (ψ : CNF ℕ) {k i : ℕ}
    (hk : k < vars.length) (hi : i < vars.length) :
    eA vars ψ k hk ≠ eB vars ψ i hi :=
  sp_edge_vals_ne (by grind)

private theorem sp_eB_inj (vars : List ℕ) (ψ : CNF ℕ) {k i : ℕ}
    (hk : k < vars.length) (hi : i < vars.length) (h : eB vars ψ k hk = eB vars ψ i hi) :
    k = i := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> (have := congrArg Fin.val ha; grind)

private theorem spVS_lt_nv (m n : ℕ) : spVS < spNumVertices m n := by grind
private theorem spVT_lt_nv (m n : ℕ) : spVT m n < spNumVertices m n := by grind
private theorem spVZ_lt_nv (m n : ℕ) : spVZ m n < spNumVertices m n := by grind

private theorem sp_eSZ_ne_eA (vars : List ℕ) (ψ : CNF ℕ) {k : ℕ} (hk : k < vars.length) :
    s((⟨spVS, spVS_lt_nv _ _⟩ : Fin (satSPGame vars ψ).numVertices),
      ⟨spVZ ψ.length vars.length, spVZ_lt_nv _ _⟩) ≠ eA vars ψ k hk :=
  sp_edge_vals_ne (by grind)

private theorem sp_eSZ_ne_eB (vars : List ℕ) (ψ : CNF ℕ) {k : ℕ} (hk : k < vars.length) :
    s((⟨spVS, spVS_lt_nv _ _⟩ : Fin (satSPGame vars ψ).numVertices),
      ⟨spVZ ψ.length vars.length, spVZ_lt_nv _ _⟩) ≠ eB vars ψ k hk :=
  sp_edge_vals_ne (by grind)

private theorem sp_eZT_ne_eA (vars : List ℕ) (ψ : CNF ℕ) {k : ℕ} (hk : k < vars.length) :
    s((⟨spVZ ψ.length vars.length, spVZ_lt_nv _ _⟩ : Fin (satSPGame vars ψ).numVertices),
      ⟨spVT ψ.length vars.length, spVT_lt_nv _ _⟩) ≠ eA vars ψ k hk :=
  sp_edge_vals_ne (by grind)

private theorem sp_eZT_ne_eB (vars : List ℕ) (ψ : CNF ℕ) {k : ℕ} (hk : k < vars.length) :
    s((⟨spVZ ψ.length vars.length, spVZ_lt_nv _ _⟩ : Fin (satSPGame vars ψ).numVertices),
      ⟨spVT ψ.length vars.length, spVT_lt_nv _ _⟩) ≠ eB vars ψ k hk :=
  sp_edge_vals_ne (by grind)

private theorem sp_eSD_ne_eA (vars : List ℕ) (ψ : CNF ℕ) {j k : ℕ}
    (hj : j < ψ.length) (hk : k < vars.length) :
    eSD vars ψ (j + 1) (by omega) ≠ eA vars ψ k hk :=
  sp_edge_vals_ne (by grind)

private theorem sp_eSD_ne_eB (vars : List ℕ) (ψ : CNF ℕ) {j k : ℕ}
    (hj : j < ψ.length) (hk : k < vars.length) :
    eSD vars ψ (j + 1) (by omega) ≠ eB vars ψ k hk :=
  sp_edge_vals_ne (by grind)

private theorem sp_eSZ_ne_eZT (vars : List ℕ) (ψ : CNF ℕ) :
    s((⟨spVS, spVS_lt_nv _ _⟩ : Fin (satSPGame vars ψ).numVertices),
      ⟨spVZ ψ.length vars.length, spVZ_lt_nv _ _⟩) ≠
    s(⟨spVZ ψ.length vars.length, spVZ_lt_nv _ _⟩,
      ⟨spVT ψ.length vars.length, spVT_lt_nv _ _⟩) :=
  sp_edge_vals_ne (by grind)

private theorem sp_vS_ne_vT (vars : List ℕ) (ψ : CNF ℕ) :
    (⟨spVS, spVS_lt_nv _ _⟩ : Fin (satSPGame vars ψ).numVertices) ≠
    ⟨spVT ψ.length vars.length, spVT_lt_nv _ _⟩ := by
  intro h; have := congrArg Fin.val h; grind

private theorem satSP_witness_pair_ge1 (ψ : CNF ℕ)
    (θ : TollVector (Fin (satSPGame ψ.distinctVars ψ).numVertices))
    (himp : ((satSPGame ψ.distinctVars ψ).toGame
      (satSPGame_wellFormed ψ.distinctVars ψ)).ImplementsState θ (satSPState ψ.distinctVars ψ))
    (k : ℕ) (hk : k < ψ.distinctVars.length) :
    1 ≤ θ.toll (eA ψ.distinctVars ψ k hk) + θ.toll (eB ψ.distinctVars ψ k hk) := by
  let vars := ψ.distinctVars
  let n := vars.length
  let Γ := (satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)
  let S := satSPState vars ψ
  let pdev : Γ.Path (spPW vars ψ k hk) :=
    pathCast (G := (satSPGame vars ψ).toSimpleGraph)
      (Fin.ext (by
        change spVS = ((satSPGame vars ψ).players[spPW vars ψ k hk]).1
        rw [satSPGame_players_symm]))
      (Fin.ext (by
        change spVT ψ.length vars.length = ((satSPGame vars ψ).players[spPW vars ψ k hk]).2
        rw [satSPGame_players_symm]))
      (spFullPath vars ψ 0 (Nat.zero_le _) (spWitnessDevBlockWalk vars ψ k)
        (fun r hr => (spWitnessDevBlockWalk_nd vars ψ k r hr).1)
        (fun r hr => (spWitnessDevBlockWalk_nd vars ψ k r hr).2))
  let S' : Γ.State := Function.update S (spPW vars ψ k hk) pdev
  have hnash := (implementsState_iff Γ θ S).1 himp (spPW vars ψ k hk) pdev
  have hdev_iff : ∀ e, e ∈ Γ.pathEdges pdev ↔
      e = eSD vars ψ 0 (Nat.zero_le _) ∨
      e = eDU vars ψ 0 (Nat.zero_le _) ∨
      ∃ (i : ℕ) (hi : i < n),
        if i = k then e = eA vars ψ i hi ∨ e = eB vars ψ i hi
        else e = eAlpha1 vars ψ i hi ∨ e = eAlpha2 vars ψ i hi ∨
          e = eBeta1 vars ψ i hi ∨ e = eBeta2 vars ψ i hi := by
    intro e
    dsimp only [pdev]
    rw [toGame_pathEdges_pathCast, List.mem_toFinset, spFullPath_edges,
      List.mem_cons, List.mem_cons, spChainWalk_edges]
    refine or_congr_right (or_congr_right (exists_congr fun i => exists_congr fun hi => ?_))
    unfold spWitnessDevBlockWalk; split_ifs with hik
    · simp
    · rw [spWitnessBlockWalk_edges]; simp only [hik, ite_false, List.mem_cons, List.not_mem_nil,
        or_false]
  have hcur_iff : ∀ e, e ∈ Γ.pathEdges (S (spPW vars ψ k hk)) ↔
      e = eSD vars ψ 0 (Nat.zero_le _) ∨
      e = eDU vars ψ 0 (Nat.zero_le _) ∨
      ∃ (i : ℕ) (hi : i < n),
        if i = k then e = eGamma1 vars ψ i hi ∨ e = eGamma2 vars ψ i hi
        else e = eAlpha1 vars ψ i hi ∨ e = eAlpha2 vars ψ i hi ∨
          e = eBeta1 vars ψ i hi ∨ e = eBeta2 vars ψ i hi :=
    satSPState_mem_pW_iff vars ψ hk
  let Eshared := Γ.pathEdges (S (spPW vars ψ k hk)) ∩ Γ.pathEdges pdev
  have hE1 : Γ.pathEdges (S (spPW vars ψ k hk)) =
      Eshared ∪ {eGamma1 vars ψ k hk, eGamma2 vars ψ k hk} := by
    ext e
    simp only [Eshared, Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
      Finset.mem_singleton, hcur_iff, hdev_iff]
    constructor
    · rintro (rfl | rfl | ⟨i, hi, h⟩)
      · exact Or.inl ⟨Or.inl rfl, Or.inl rfl⟩
      · exact Or.inl ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
      · by_cases hik : i = k
        · subst hik; rw [ite_eq_left_iff.2 (fun h => absurd rfl h)] at h
          exact Or.inr h
        · rw [ite_eq_right_iff.2 (fun h => absurd h hik)] at h
          refine Or.inl ⟨Or.inr (Or.inr ⟨i, hi, ?_⟩), Or.inr (Or.inr ⟨i, hi, ?_⟩)⟩ <;>
            rwa [ite_eq_right_iff.2 (fun h => absurd h hik)]
    · rintro (⟨h, _⟩ | rfl | rfl)
      · exact h
      · right; right; exact ⟨k, hk, by simp⟩
      · right; right; exact ⟨k, hk, by simp⟩
  have hE2 : Γ.pathEdges pdev = Eshared ∪ {eA vars ψ k hk, eB vars ψ k hk} := by
    ext e
    simp only [Eshared, Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
      Finset.mem_singleton, hcur_iff, hdev_iff]
    constructor
    · rintro (rfl | rfl | ⟨i, hi, h⟩)
      · exact Or.inl ⟨Or.inl rfl, Or.inl rfl⟩
      · exact Or.inl ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
      · by_cases hik : i = k
        · subst hik; rw [ite_eq_left_iff.2 (fun h => absurd rfl h)] at h
          exact Or.inr h
        · rw [ite_eq_right_iff.2 (fun h => absurd h hik)] at h
          refine Or.inl ⟨Or.inr (Or.inr ⟨i, hi, ?_⟩), Or.inr (Or.inr ⟨i, hi, ?_⟩)⟩ <;>
            rwa [ite_eq_right_iff.2 (fun h => absurd h hik)]
    · rintro (⟨_, h⟩ | rfl | rfl)
      · exact h
      · right; right; exact ⟨k, hk, by simp⟩
      · right; right; exact ⟨k, hk, by simp⟩
  have hdisj1 : Disjoint Eshared {eGamma1 vars ψ k hk, eGamma2 vars ψ k hk} := by
    rw [Finset.disjoint_right]
    intro e he hsh
    have hdev_e := (hdev_iff e).1 (Finset.mem_inter.1 hsh).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    exact sp_gamma_not_mem_dev vars ψ hk he hdev_e
  have hdisj2 : Disjoint Eshared {eA vars ψ k hk, eB vars ψ k hk} := by
    rw [Finset.disjoint_right]
    intro e he hsh
    have hcur_e := (satSPState_mem_pW_iff vars ψ hk e).1 (Finset.mem_inter.1 hsh).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    exact sp_ab_not_mem_pW vars ψ hk he hcur_e
  have hshared_eq : ∀ e ∈ Eshared,
      Γ.latency e (Γ.congestion S e) + θ.toll e =
      Γ.latency e (Γ.congestion S' e) + θ.toll e := by
    intro e he
    have hcong : Γ.congestion S e = Γ.congestion S' e := by
      change (Finset.univ.filter fun r => e ∈ Γ.pathEdges (S r)).card =
        (Finset.univ.filter fun r => e ∈ Γ.pathEdges (S' r)).card
      congr 1; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S']
      by_cases hr : r = spPW vars ψ k hk
      · subst hr; rw [Function.update_self]
        exact ⟨fun _ => (Finset.mem_inter.1 he).2, fun _ => (Finset.mem_inter.1 he).1⟩
      · rw [Function.update_of_ne hr]
    rw [hcong]
  have hcur_eq : (Γ.withTolls θ).playerCost (spPW vars ψ k hk) S =
      (∑ e ∈ Eshared, (Γ.latency e (Γ.congestion S e) + θ.toll e)) +
      (1 + θ.toll (eGamma1 vars ψ k hk) + θ.toll (eGamma2 vars ψ k hk)) := by
    rw [AtomicNetworkCongestionGame.withTolls_playerCost, hE1, Finset.sum_union hdisj1,
      Finset.sum_pair (by intro h; exact sp_edge_vals_ne (by grind) h)]
    rw [satSPGame_lat_u_gamma vars ψ hk, satSPGame_lat_gamma_u1 vars ψ hk]; ring
  have hdev_eq : (Γ.withTolls θ).playerCost (spPW vars ψ k hk) S' =
      (∑ e ∈ Eshared, (Γ.latency e (Γ.congestion S e) + θ.toll e)) +
      (θ.toll (eA vars ψ k hk) + θ.toll (eB vars ψ k hk)) := by
    rw [AtomicNetworkCongestionGame.withTolls_playerCost]
    have hs' : S' (spPW vars ψ k hk) = pdev := Function.update_self _ _ _
    rw [hs', hE2, Finset.sum_union hdisj2,
      Finset.sum_pair (by intro h; exact sp_edge_vals_ne (by grind) h),
      Finset.sum_congr rfl fun e he => (hshared_eq e he).symm]
    rw [satSPGame_lat_u_w vars ψ hk, satSPGame_lat_w_u1 vars ψ hk]; ring
  change (Γ.withTolls θ).playerCost (spPW vars ψ k hk) S ≤
    (Γ.withTolls θ).playerCost (spPW vars ψ k hk) S' at hnash
  rw [hcur_eq, hdev_eq] at hnash
  linarith [θ.nonneg (eGamma1 vars ψ k hk), θ.nonneg (eGamma2 vars ψ k hk)]

theorem sat_of_satSP {ψ : CNF ℕ}
    (hθ : ∃ θ : TollVector (Fin (satSPGame ψ.distinctVars ψ).numVertices),
      ((satSPGame ψ.distinctVars ψ).toGame (satSPGame_wellFormed ψ.distinctVars ψ)).ImplementsState
        θ (satSPState ψ.distinctVars ψ) ∧
      ((satSPGame ψ.distinctVars ψ).toGame (satSPGame_wellFormed ψ.distinctVars ψ)).tolledCount θ ≤
        ψ.distinctVars.length) :
    ψ.Satisfiable := by
  set vars := ψ.distinctVars
  set n := vars.length
  set m := ψ.length
  let Γ := (satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)
  let S := satSPState vars ψ
  obtain ⟨θ, himp, hbudget⟩ := hθ
  -- Step 1: Witness deviation `p_k` forces `1 ≤ θ(a_k) + θ(b_k)` for every `k < n`
  have hpair_ge1 : ∀ (k : ℕ) (hk : k < n),
      1 ≤ θ.toll (eA vars ψ k hk) + θ.toll (eB vars ψ k hk) :=
    satSP_witness_pair_ge1 ψ θ himp
  -- Step 2: Pigeonhole across the `n` disjoint pairs `{a_k, b_k}` with `tolledCount θ ≤ n`
  let pickEdge : Fin n → Sym2 (Fin (satSPGame vars ψ).numVertices) := fun k =>
    if 0 < θ.toll (eA vars ψ k.1 k.2) then eA vars ψ k.1 k.2 else eB vars ψ k.1 k.2
  have hpick_mem : ∀ k : Fin n, pickEdge k ∈ Γ.tolledEdges θ := fun k => by
    dsimp only [pickEdge]
    split_ifs with hpos
    · exact (Γ.mem_tolledEdges_iff).2 ⟨satSPGame_adj_u_w vars ψ k.2, hpos⟩
    · have h1 := hpair_ge1 k.1 k.2
      exact (Γ.mem_tolledEdges_iff).2
        ⟨satSPGame_adj_w_u1 vars ψ k.2, by linarith [θ.nonneg (eA vars ψ k.1 k.2)]⟩
  have hpick_inj : Function.Injective pickEdge :=
    sp_ab_choice_inj vars ψ pickEdge fun k => by
      dsimp only [pickEdge]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have htolled_eq : Γ.tolledEdges θ = Finset.univ.image pickEdge := by
    have hsub : Finset.univ.image pickEdge ⊆ Γ.tolledEdges θ := by
      intro e he; obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 he; exact hpick_mem k
    have hcard_im : (Finset.univ.image pickEdge).card = n := by
      rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_fin]
    rw [Γ.tolledCount_eq_card] at hbudget
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  -- Consequently: `s-z` and `z-t` have toll `0`, and each chosen edge has toll `≥ 1`
  have ht_sz : θ.toll s(⟨spVS, spVS_lt_nv _ _⟩,
      ⟨spVZ m n, spVZ_lt_nv _ _⟩) = 0 := by
    by_contra hne
    have hpos : 0 < θ.toll _ := lt_of_le_of_ne (θ.nonneg _) (Ne.symm hne)
    have hmem : _ ∈ Finset.univ.image pickEdge :=
      htolled_eq ▸ (Γ.mem_tolledEdges_iff).2 ⟨satSPGame_adj_s_z vars ψ, hpos⟩
    obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.1 hmem
    dsimp only [pickEdge] at hk_eq
    split_ifs at hk_eq
    · exact sp_eSZ_ne_eA vars ψ k.2 hk_eq.symm
    · exact sp_eSZ_ne_eB vars ψ k.2 hk_eq.symm
  have ht_zt : θ.toll s(⟨spVZ m n, spVZ_lt_nv _ _⟩,
      ⟨spVT m n, spVT_lt_nv _ _⟩) = 0 := by
    by_contra hne
    have hpos : 0 < θ.toll _ := lt_of_le_of_ne (θ.nonneg _) (Ne.symm hne)
    have hmem : _ ∈ Finset.univ.image pickEdge :=
      htolled_eq ▸ (Γ.mem_tolledEdges_iff).2 ⟨satSPGame_adj_z_t vars ψ, hpos⟩
    obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.1 hmem
    dsimp only [pickEdge] at hk_eq
    split_ifs at hk_eq
    · exact sp_eZT_ne_eA vars ψ k.2 hk_eq.symm
    · exact sp_eZT_ne_eB vars ψ k.2 hk_eq.symm
  have hge1_a : ∀ (i : ℕ) (hi : i < n), 0 < θ.toll (eA vars ψ i hi) →
      1 ≤ θ.toll (eA vars ψ i hi) := by
    intro i hi hpos
    have hb0 : θ.toll (eB vars ψ i hi) = 0 := by
      by_contra hne
      have hbpos : 0 < θ.toll (eB vars ψ i hi) := lt_of_le_of_ne (θ.nonneg _) (Ne.symm hne)
      have hmem : eB vars ψ i hi ∈ Finset.univ.image pickEdge :=
        htolled_eq ▸ (Γ.mem_tolledEdges_iff).2 ⟨satSPGame_adj_w_u1 vars ψ hi, hbpos⟩
      obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.1 hmem
      dsimp only [pickEdge] at hk_eq
      split_ifs at hk_eq with hkpos
      · exact sp_eA_ne_eB vars ψ k.2 hi hk_eq
      · have heq : k.1 = i := sp_eB_inj vars ψ k.2 hi hk_eq
        subst heq; exact hkpos hpos
    linarith [hpair_ge1 i hi]
  have hge1_b : ∀ (i : ℕ) (hi : i < n), ¬ (0 < θ.toll (eA vars ψ i hi)) →
      1 ≤ θ.toll (eB vars ψ i hi) := fun i hi hnot => by
    have ha0 : θ.toll (eA vars ψ i hi) = 0 := le_antisymm (not_lt.1 hnot) (θ.nonneg _)
    linarith [hpair_ge1 i hi]
  -- Step 3: Extract satisfying assignment `σ`
  classical
  let σ : ℕ → Bool := fun v =>
    decide (∃ (i : ℕ) (hi : i < n), vars[i] = v ∧ 0 < θ.toll (eA vars ψ i hi))
  refine ⟨σ, ?_⟩
  rw [CNF.eval_eq_true_iff]
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  have hc_getD : ψ.getD j [] = ψ[j] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  by_contra hfalse
  have hfeval : ψ[j].eval σ = false := Bool.eq_false_iff.2 hfalse
  -- Clause `ψ[j]` is falsified by `σ`, so every variable occurring in `ψ[j]` pays toll `≥ 1`
  have hnodup : vars.Nodup := CNF.nodup_distinctVars ψ
  have hσ_val : ∀ (i : ℕ) (hi : i < n),
      σ vars[i] = true ↔ 0 < θ.toll (eA vars ψ i hi) := by
    intro i hi
    simp only [σ, decide_eq_true_eq]
    constructor
    · rintro ⟨i', hi', hveq, hpos⟩
      have heq : i' = i := (List.Nodup.getElem_inj_iff hnodup).1 hveq
      subst heq; exact hpos
    · intro hpos; exact ⟨i, hi, rfl, hpos⟩
  have hneg_toll : ∀ (i : ℕ) (hi : i < n), clauseHasNeg ψ[j] vars[i] = true →
      1 ≤ θ.toll (eA vars ψ i hi) := by
    intro i hi hneg
    have hmem_lit : (vars[i], false) ∈ ψ[j] := (clauseHasNeg_eq_true_iff _ _).1 hneg
    have hσ_ne_false : σ vars[i] ≠ false := by
      intro hf
      have htrue : ψ[j].eval σ = true :=
        (Clause.eval_eq_true_iff σ ψ[j]).2 ⟨(vars[i], false), hmem_lit, hf⟩
      rw [htrue] at hfeval; exact Bool.noConfusion hfeval
    exact hge1_a i hi ((hσ_val i hi).1 (Bool.eq_true_of_not_eq_false hσ_ne_false))
  have hpos_toll : ∀ (i : ℕ) (hi : i < n), clauseHasPos ψ[j] vars[i] = true →
      1 ≤ θ.toll (eB vars ψ i hi) := by
    intro i hi hpos
    have hmem_lit : (vars[i], true) ∈ ψ[j] := (clauseHasPos_eq_true_iff _ _).1 hpos
    have hσ_ne_true : σ vars[i] ≠ true := by
      intro ht
      have htrue : ψ[j].eval σ = true :=
        (Clause.eval_eq_true_iff σ ψ[j]).2 ⟨(vars[i], true), hmem_lit, ht⟩
      rw [htrue] at hfeval; exact Bool.noConfusion hfeval
    exact hge1_b i hi (fun hp => hσ_ne_true ((hσ_val i hi).2 hp))
  -- Build subset of `Γ.pathEdges (S (spPC vars ψ j hj))` consisting of `s-d_{j+1}` plus one tolled
  -- edge for each `i < n` whose `vars[i]` occurs in `ψ[j]`
  let occFin : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
    clauseHasPos ψ[j] vars[i.1] = true ∨ clauseHasNeg ψ[j] vars[i.1] = true
  have hocc_card : occFin.card = clauseEffLen vars ψ[j] := by
    rw [clauseEffLen_eq_length_filter, card_filter_list_eq_fin_card]
    congr 1; ext i
    simp [occFin, List.getD_eq_getElem?_getD]
  let occEdge : Fin n → Sym2 (Fin (satSPGame vars ψ).numVertices) := fun i =>
    if clauseHasNeg ψ[j] vars[i.1] then eA vars ψ i.1 i.2 else eB vars ψ i.1 i.2
  have hocc_inj : Function.Injective occEdge :=
    sp_ab_choice_inj vars ψ occEdge fun k => by
      dsimp only [occEdge]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hocc_sub : occFin.image occEdge ⊆ Γ.pathEdges (S (spPC vars ψ j hj)) := by
    intro e he
    obtain ⟨i, hi_occ, rfl⟩ := Finset.mem_image.1 he
    have hi_prop := (Finset.mem_filter.1 hi_occ).2
    rw [satSPState_mem_pC_iff]
    right; right; refine ⟨i.1, i.2, ?_⟩
    have hv_getD : vars.getD i.1 0 = vars[i.1] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
    rw [hc_getD, hv_getD]
    dsimp only [occEdge]
    by_cases hneg : clauseHasNeg ψ[j] vars[i.1] = true
    · exact Or.inl (by simp only [hneg, ite_true])
    · have hpos : clauseHasPos ψ[j] vars[i.1] = true := hi_prop.resolve_right hneg
      have hneg_f : clauseHasNeg ψ[j] vars[i.1] = false := Bool.eq_false_iff.2 hneg
      exact Or.inr (by simp only [hneg_f, hpos, Bool.false_eq_true, ite_true, ite_false])
  have hsd_not_in : eSD vars ψ (j + 1) (by omega) ∉ occFin.image occEdge := by
    intro hmem
    obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.1 hmem
    dsimp only [occEdge] at hi_eq
    split_ifs at hi_eq
    · exact sp_eSD_ne_eA vars ψ hj i.2 hi_eq.symm
    · exact sp_eSD_ne_eB vars ψ hj i.2 hi_eq.symm
  have hsub_all : insert (eSD vars ψ (j + 1) (by omega)) (occFin.image occEdge) ⊆
      Γ.pathEdges (S (spPC vars ψ j hj)) :=
    Finset.insert_subset_iff.2 ⟨(satSPState_mem_pC_iff vars ψ hj _).2 (Or.inl rfl), hocc_sub⟩
  have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub_all
    (f := fun e => Γ.latency e (Γ.congestion S e) + θ.toll e) fun e _ _ =>
      add_nonneg (Γ.latency_nonneg e _) (θ.nonneg e)
  rw [Finset.sum_insert hsd_not_in, Finset.sum_image (fun a _ b _ h => hocc_inj h)] at hsum_le
  have hsd_ge : ((n + 1 - clauseEffLen vars ψ[j] : ℕ) : ℝ) ≤
      Γ.latency (eSD vars ψ (j + 1) (by omega))
        (Γ.congestion S (eSD vars ψ (j + 1) (by omega))) +
      θ.toll (eSD vars ψ (j + 1) (by omega)) := by
    rw [satSPState_congestion_s_dj vars ψ hj, satSPGame_lat_s_dj vars ψ hj, hc_getD,
      EncodedLatency.eval_threshold_le le_rfl]
    linarith [θ.nonneg (eSD vars ψ (j + 1) (by omega))]
  have hocc_ge : (occFin.card : ℝ) ≤
      ∑ i ∈ occFin, (Γ.latency (occEdge i) (Γ.congestion S (occEdge i)) +
        θ.toll (occEdge i)) := by
    calc (occFin.card : ℝ) = ∑ _i ∈ occFin, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ occFin, (Γ.latency (occEdge i) (Γ.congestion S (occEdge i)) +
            θ.toll (occEdge i)) := by
        refine Finset.sum_le_sum fun i hi_occ => ?_
        have hi_prop := (Finset.mem_filter.1 hi_occ).2
        dsimp only [occEdge]
        split_ifs with hneg
        · linarith [hneg_toll i.1 i.2 hneg,
            Γ.latency_nonneg (eA vars ψ i.1 i.2) (Γ.congestion S (eA vars ψ i.1 i.2))]
        · have hpos : clauseHasPos ψ[j] vars[i.1] = true := hi_prop.resolve_right hneg
          linarith [hpos_toll i.1 i.2 hpos,
            Γ.latency_nonneg (eB vars ψ i.1 i.2) (Γ.congestion S (eB vars ψ i.1 i.2))]
  have heff_le : clauseEffLen vars ψ[j] ≤ n := List.length_filter_le _ _
  have hcur_ge : (n + 1 : ℝ) ≤ (Γ.withTolls θ).playerCost (spPC vars ψ j hj) S := by
    rw [AtomicNetworkCongestionGame.withTolls_playerCost]
    have hnat : ((n + 1 - clauseEffLen vars ψ[j] : ℕ) : ℝ) + (clauseEffLen vars ψ[j] : ℝ) =
        (n + 1 : ℝ) := by
      have : (n + 1 - clauseEffLen vars ψ[j]) + clauseEffLen vars ψ[j] = n + 1 := by omega
      exact_mod_cast this
    rw [hocc_card] at hocc_ge
    linarith
  -- Deviate `q_j` to global bypass `Z = s - z - t` (cost `n`)
  let pZ : Γ.Path (spPC vars ψ j hj) :=
    pathCast (G := (satSPGame vars ψ).toSimpleGraph)
      (Fin.ext (by
        change spVS = ((satSPGame vars ψ).players[spPC vars ψ j hj]).1
        rw [satSPGame_players_symm]))
      (Fin.ext (by
        change spVT ψ.length vars.length = ((satSPGame vars ψ).players[spPC vars ψ j hj]).2
        rw [satSPGame_players_symm]))
      (twoEdgePath (satSPGame_adj_s_z vars ψ) (satSPGame_adj_z_t vars ψ)
        (sp_vS_ne_vT vars ψ))
  have hnash := (implementsState_iff Γ θ S).1 himp (spPC vars ψ j hj) pZ
  have hZ_edges : Γ.pathEdges pZ =
      {s(⟨spVS, spVS_lt_nv _ _⟩,
         ⟨spVZ m n, spVZ_lt_nv _ _⟩),
       s(⟨spVZ m n, spVZ_lt_nv _ _⟩,
         ⟨spVT m n, spVT_lt_nv _ _⟩)} := by
    dsimp only [pZ]; rw [toGame_pathEdges_pathCast]
    ext e
    simp only [twoEdgePath_edges, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton]
    rfl
  have hZ_cost : (Γ.withTolls θ).playerCost (spPC vars ψ j hj)
      (Function.update S (spPC vars ψ j hj) pZ) = (n : ℝ) := by
    rw [withTolls_playerCost_update, hZ_edges,
      Finset.sum_pair (sp_eSZ_ne_eZT vars ψ)]
    change (Γ.latency _ _ + θ.toll _) + (Γ.latency _ _ + θ.toll _) = (n : ℝ)
    rw [satSPGame_lat_s_z, satSPGame_lat_z_t, ht_sz, ht_zt]; ring
  linarith


end Papers.arxiv_1906_09865
