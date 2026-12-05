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

public import Papers.arxiv_1906_09865.MintbUpperBound
import Mathlib.Tactic.Linarith

/-!
# Correctness of the Hitting Set Reduction to Atomic MINTB and Social Optimum

This module proves the lower-bound analysis on arbitrary strategy profiles of `hsGame n sets` and
combines it with the upper bound in `MintbUpperBound` to establish exact membership equivalences
for both `AtomicMINTB` and `SocialOptimumDecision`.

## Main results

* `Papers.arxiv_1906_09865.hittingSetToMINTB_mem_iff`
* `Papers.arxiv_1906_09865.hittingSetToSocialOpt_mem_iff`
-/

public section

namespace Papers.arxiv_1906_09865

open Cslib.GameTheory

/-! ### Lower Bound Analysis on Any Low-Cost State and Any Social Optimum -/

/-- If `socialCost S < hsBigM n m`, then no `cap1 c M` edge (with `c ≤ M`) has load `≥ 2`. -/
private theorem hsGame_cap1_load_le_one {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed) (S : ((hsGame n sets).toGame hwf).State)
    (hlow : ((hsGame n sets).toGame hwf).socialCost S < (hsBigM n sets.length : ℝ))
    {e : Sym2 (Fin (hsNumVertices n sets.length))} {c : ℕ}
    (hcM : c ≤ hsBigM n sets.length)
    (hlat : (hsGame n sets).lookupLatency e = EncodedLatency.cap1 c (hsBigM n sets.length)) :
    ((hsGame n sets).toGame hwf).congestion S e ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ ((hsGame n sets).toGame hwf).congestion S e := by omega
  have hcontrib := edge_contrib_le_socialCost ((hsGame n sets).toGame hwf) S e
  have hle : ((hsGame n sets).toGame hwf).latency e
      (((hsGame n sets).toGame hwf).congestion S e) = (hsBigM n sets.length : ℝ) := by
    change (((hsGame n sets).lookupLatency e).eval _ : ℝ) = _
    rw [hlat, EncodedLatency.eval_cap1_ge_two hcM h2]
  have h2real : (2 : ℝ) ≤ (((hsGame n sets).toGame hwf).congestion S e : ℝ) := by
    exact_mod_cast h2
  have hMpos : (0 : ℝ) < (hsBigM n sets.length : ℝ) := by positivity
  rw [hle] at hcontrib
  nlinarith

/-- Active variable set of a state `S`: variables `u < n` for which player `p_u` omits at least
one blocker edge `{l_{u, j}, r_{u, j}}`. -/
private noncomputable def activeVars {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed) (S : ((hsGame n sets).toGame hwf).State) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun u =>
    ∃ (hu : u < n) (j : ℕ) (hj : j < sets.length),
      s(fL u j hu hj, fR u j hu hj) ∉ ((hsGame n sets).toGame hwf).pathEdges (S (pP u hu))

/-- Combined lower bound on `(v_u, p_u)` for any low-cost state `S`:
always `≥ 8`; if `u ∈ activeVars S`, then `≥ 9`; and if equality holds (`8` when `u ∉ activeVars S`
or `9` when `u ∈ activeVars S`), then `v_u` pays `2` via `eVar` with congestion `1`, and `p_u`
pays `6` via `eAW` (if `u ∉ activeVars S`) or `7` via `eA1` (if `u ∈ activeVars S`). -/
private theorem hsGame_varPair_bound {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed) (S : ((hsGame n sets).toGame hwf).State)
    (hlow : ((hsGame n sets).toGame hwf).socialCost S < (hsBigM n sets.length : ℝ))
    (u : ℕ) (hu : u < n) :
    let Γ := (hsGame n sets).toGame hwf
    let target : ℝ := if u ∈ activeVars hwf S then 9 else 8
    target ≤ Γ.playerCost (pV u hu) S + Γ.playerCost (pP u hu) S ∧
      (Γ.playerCost (pV u hu) S + Γ.playerCost (pP u hu) S = target →
        (Γ.playerCost (pV u hu) S = 2 ∧
          s(fD u hu, fB u hu) ∈ Γ.pathEdges (S (pV u hu)) ∧
          Γ.congestion S s(fD u hu, fB u hu) = 1) ∧
        (if u ∈ activeVars hwf S then
          Γ.playerCost (pP u hu) S = 7 ∧ s(fA u hu, fB u hu) ∈ Γ.pathEdges (S (pP u hu))
        else
          Γ.playerCost (pP u hu) S = 6 ∧ s(fA u hu, fW u hu) ∈ Γ.pathEdges (S (pP u hu)))) := by
  classical
  let Γ := (hsGame n sets).toGame hwf
  have hMge10 : 10 ≤ hsBigM n sets.length := by grind
  let pVc := pathCast (hsGame_source_pV hwf u hu) (hsGame_sink_pV hwf u hu) (S (pV u hu))
  have hVc_edges : pVc.1.edges = (S (pV u hu)).1.edges := pathCast_edges _ _ _
  have hneDB : fD (n := n) (m := sets.length) u hu ≠ fB u hu := by
    intro h; have := congrArg Fin.val h; grind
  have hneAB : fA (n := n) (m := sets.length) u hu ≠ fB u hu := by
    intro h; have := congrArg Fin.val h; grind
  have hv_cases :
      (s(fD u hu, fB u hu) ∈ Γ.pathEdges (S (pV u hu)) ∧
        (∀ k : ℕ, 2 * (k : ℝ) = Γ.latency s(fD u hu, fB u hu) k) ∧
        2 ≤ Γ.playerCost (pV u hu) S) ∨
      (s(fA u hu, fD u hu) ∈ Γ.pathEdges (S (pV u hu)) ∧ 8 ≤ Γ.playerCost (pV u hu) S) := by
    obtain ⟨bv, hadj_v, wv1, hwv_eq, hwv⟩ := path_ne_cases hneDB pVc
    have hVc_edges' : (SimpleGraph.Walk.cons hadj_v wv1).edges = (S (pV u hu)).1.edges := by
      rw [← hwv_eq]; exact hVc_edges
    have hv_first : s(fD u hu, bv) ∈ Γ.pathEdges (S (pV u hu)) := by
      rw [AtomicNetworkCongestionGame.mem_pathEdges_iff, ← hVc_edges']; exact List.mem_cons_self
    rcases hsGame_adj_vD hu hadj_v with rfl | rfl
    · right
      have hstep_mem : s(fA u hu, fD u hu) ∈ Γ.pathEdges (S (pV u hu)) := by
        rwa [Sym2.eq_swap] at hv_first
      refine ⟨hstep_mem, ?_⟩
      obtain ⟨cv, hbc, wv2, rfl⟩ := walk_ne_cases hneAB wv1
      have hv_sec : s(fA u hu, cv) ∈ Γ.pathEdges (S (pV u hu)) := by
        rw [AtomicNetworkCongestionGame.mem_pathEdges_iff, ← hVc_edges']
        exact List.mem_cons_of_mem _ List.mem_cons_self
      rcases hsGame_adj_vA hu hbc with rfl | rfl | rfl
      · have hne12 : s(fA (m := sets.length) u hu, fD u hu) ≠ s(fA u hu, fB u hu) := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · have := congrArg Fin.val h2; grind
          · have := congrArg Fin.val h1; grind
        have hc1 := one_le_congestion_of_mem Γ S hstep_mem
        have hc2 := one_le_congestion_of_mem Γ S hv_sec
        have hle := add_latency_le_playerCost Γ S (pV u hu) hne12 hstep_mem hv_sec
        have hm1 := Γ.latency_mono s(fA u hu, fD u hu) hc1
        have hm2 := Γ.latency_mono s(fA u hu, fB u hu) hc2
        have hl1 : Γ.latency s(fA u hu, fD u hu) 1 = 2 := by
          change (((hsGame n sets).lookupLatency s(fA u hu, fD u hu)).eval 1 : ℝ) = 2
          rw [hsGame_lat_eStep hu, EncodedLatency.eval_cap1_one]; norm_num
        have hl2 : Γ.latency s(fA u hu, fB u hu) 1 = 7 := by
          change (((hsGame n sets).lookupLatency s(fA u hu, fB u hu)).eval 1 : ℝ) = 7
          rw [hsGame_lat_eA1 hu, EncodedLatency.eval_cap1_one]; norm_num
        linarith
      · exfalso
        have hnd := hwv.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
        exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support wv2))
      · have hne12 : s(fA (m := sets.length) u hu, fD u hu) ≠ s(fA u hu, fW u hu) := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · have := congrArg Fin.val h2; grind
          · have := congrArg Fin.val h1; grind
        have hc1 := one_le_congestion_of_mem Γ S hstep_mem
        have hc2 := one_le_congestion_of_mem Γ S hv_sec
        have hle := add_latency_le_playerCost Γ S (pV u hu) hne12 hstep_mem hv_sec
        have hm1 := Γ.latency_mono s(fA u hu, fD u hu) hc1
        have hm2 := Γ.latency_mono s(fA u hu, fW u hu) hc2
        have hl1 : Γ.latency s(fA u hu, fD u hu) 1 = 2 := by
          change (((hsGame n sets).lookupLatency s(fA u hu, fD u hu)).eval 1 : ℝ) = 2
          rw [hsGame_lat_eStep hu, EncodedLatency.eval_cap1_one]; norm_num
        have hl2 : Γ.latency s(fA u hu, fW u hu) 1 = 6 := by
          change (((hsGame n sets).lookupLatency s(fA u hu, fW u hu)).eval 1 : ℝ) = 6
          rw [hsGame_lat_eAW hu, EncodedLatency.eval_cap1_one]; norm_num
        linarith
    · left
      have hlat : ∀ k : ℕ, 2 * (k : ℝ) = Γ.latency s(fD u hu, fB u hu) k := fun k => by
        change _ = (((hsGame n sets).lookupLatency s(fD u hu, fB u hu)).eval k : ℝ)
        rw [hsGame_lat_eVar hu, EncodedLatency.eval_linear]
        push_cast; rfl
      have hc := one_le_congestion_of_mem Γ S hv_first
      have hle := latency_le_playerCost_of_mem Γ S (pV u hu) hv_first
      have hm := Γ.latency_mono s(fD u hu, fB u hu) hc
      have hl1 : Γ.latency s(fD u hu, fB u hu) 1 = 2 := by
        have := hlat 1; norm_num at this; exact this.symm
      exact ⟨hv_first, hlat, by linarith⟩
  have hv_ge2 : 2 ≤ Γ.playerCost (pV u hu) S := by
    rcases hv_cases with ⟨_, _, h2⟩ | ⟨_, h8⟩ <;> linarith
  let pPc := pathCast (hsGame_source_pP hwf u hu) (hsGame_sink_pP hwf u hu) (S (pP u hu))
  have hPc_edges : pPc.1.edges = (S (pP u hu)).1.edges := pathCast_edges _ _ _
  obtain ⟨bp, hadj_p, wp1, hwp_eq, hwp⟩ := path_ne_cases hneAB pPc
  have hPc_edges' : (SimpleGraph.Walk.cons hadj_p wp1).edges = (S (pP u hu)).1.edges := by
    rw [← hwp_eq]; exact hPc_edges
  have hp_first : s(fA u hu, bp) ∈ Γ.pathEdges (S (pP u hu)) := by
    rw [AtomicNetworkCongestionGame.mem_pathEdges_iff, ← hPc_edges']; exact List.mem_cons_self
  rcases hsGame_adj_vA hu hadj_p with rfl | rfl | rfl
  · have hc := one_le_congestion_of_mem Γ S hp_first
    have hle := latency_le_playerCost_of_mem Γ S (pP u hu) hp_first
    have hm := Γ.latency_mono s(fA u hu, fB u hu) hc
    have hl : Γ.latency s(fA u hu, fB u hu) 1 = 7 := by
      change (((hsGame n sets).lookupLatency s(fA u hu, fB u hu)).eval 1 : ℝ) = 7
      rw [hsGame_lat_eA1 hu, EncodedLatency.eval_cap1_one]; norm_num
    have hp_ge7 : 7 ≤ Γ.playerCost (pP u hu) S := by linarith
    have hsum_ge9 : 9 ≤ Γ.playerCost (pV u hu) S + Γ.playerCost (pP u hu) S := by linarith
    dsimp only
    split_ifs with hact
    · refine ⟨hsum_ge9, fun heq => ?_⟩
      have hv_eq2 : Γ.playerCost (pV u hu) S = 2 := by linarith
      have hp_eq7 : Γ.playerCost (pP u hu) S = 7 := by linarith
      rcases hv_cases with ⟨hv_var, hv_lat, _⟩ | ⟨_, hv8⟩
      · have hc_var : Γ.congestion S s(fD u hu, fB u hu) = 1 := by
          have hc1 := one_le_congestion_of_mem Γ S hv_var
          have hle_v := latency_le_playerCost_of_mem Γ S (pV u hu) hv_var
          rw [← hv_lat] at hle_v
          have hcle1 : Γ.congestion S s(fD u hu, fB u hu) ≤ 1 := by
            by_contra hgt
            have : (2 : ℝ) ≤ (Γ.congestion S s(fD u hu, fB u hu) : ℝ) := by
              exact_mod_cast (by omega : 2 ≤ Γ.congestion S s(fD u hu, fB u hu))
            linarith
          omega
        exact ⟨⟨hv_eq2, hv_var, hc_var⟩, hp_eq7, hp_first⟩
      · linarith
    · exact ⟨by linarith, fun heq => by linarith⟩
  · have hc_step_le := hsGame_cap1_load_le_one hwf S hlow (c := 2) (by omega)
      (hsGame_lat_eStep hu)
    have hv_var : s(fD u hu, fB u hu) ∈ Γ.pathEdges (S (pV u hu)) := by
      rcases hv_cases with ⟨hv_var, _, _⟩ | ⟨hv_step, _⟩
      · exact hv_var
      · exfalso
        have h2 := two_le_congestion_of_mem Γ S (i := pV u hu) (j := pP u hu)
          (by intro h; have := congrArg Fin.val h; grind) hv_step hp_first
        change Γ.congestion S s(fA u hu, fD u hu) ≤ 1 at hc_step_le
        omega
    obtain ⟨cp, hbc, wp2, rfl⟩ := walk_ne_cases hneDB wp1
    have hp_sec : s(fD u hu, cp) ∈ Γ.pathEdges (S (pP u hu)) := by
      rw [AtomicNetworkCongestionGame.mem_pathEdges_iff, ← hPc_edges']
      exact List.mem_cons_of_mem _ List.mem_cons_self
    rcases hsGame_adj_vD hu hbc with rfl | rfl
    · exfalso
      have hnd := hwp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
      exact hnd.1 (Or.inr (SimpleGraph.Walk.start_mem_support wp2))
    · have hne12 : s(fA (m := sets.length) u hu, fD u hu) ≠ s(fD u hu, fB u hu) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
        · have := congrArg Fin.val ha; grind
        · have := congrArg Fin.val ha; grind
      have hc1 := one_le_congestion_of_mem Γ S hp_first
      have hc2 := two_le_congestion_of_mem Γ S (i := pV u hu) (j := pP u hu)
        (by intro h; have := congrArg Fin.val h; grind) hv_var hp_sec
      have hle_p := add_latency_le_playerCost Γ S (pP u hu) hne12 hp_first hp_sec
      have hle_v := latency_le_playerCost_of_mem Γ S (pV u hu) hv_var
      have hm1 := Γ.latency_mono s(fA u hu, fD u hu) hc1
      have hm2 := Γ.latency_mono s(fD u hu, fB u hu) hc2
      have hl1 : Γ.latency s(fA u hu, fD u hu) 1 = 2 := by
        change (((hsGame n sets).lookupLatency s(fA u hu, fD u hu)).eval 1 : ℝ) = 2
        rw [hsGame_lat_eStep hu, EncodedLatency.eval_cap1_one]; norm_num
      have hl2 : Γ.latency s(fD u hu, fB u hu) 2 = 4 := by
        change (((hsGame n sets).lookupLatency s(fD u hu, fB u hu)).eval 2 : ℝ) = 4
        rw [hsGame_lat_eVar hu]; norm_num
      have hsum10 : 10 ≤ Γ.playerCost (pV u hu) S + Γ.playerCost (pP u hu) S := by linarith
      dsimp only; split_ifs <;> exact ⟨by linarith, fun heq => by linarith⟩
  · have hc1 := one_le_congestion_of_mem Γ S hp_first
    have hle_p := latency_le_playerCost_of_mem Γ S (pP u hu) hp_first
    have hm1 := Γ.latency_mono s(fA u hu, fW u hu) hc1
    have hl1 : Γ.latency s(fA u hu, fW u hu) 1 = 6 := by
      change (((hsGame n sets).lookupLatency s(fA u hu, fW u hu)).eval 1 : ℝ) = 6
      rw [hsGame_lat_eAW hu, EncodedLatency.eval_cap1_one]; norm_num
    have hp_ge6 : 6 ≤ Γ.playerCost (pP u hu) S := by linarith
    dsimp only
    split_ifs with hact
    · have hact' := (Finset.mem_filter.1 hact).2
      obtain ⟨_, j, hj, hnot_lr⟩ := hact'
      have hwIn : inLeftCut sets.length u j (fW (m := sets.length) u hu).1 := by
        grind
      have hbOut : ¬ inLeftCut sets.length u j (fB (m := sets.length) u hu).1 := by
        grind
      obtain ⟨a, b, haIn, hbNot, he_cut⟩ :=
        exists_cut_edge_of_walk (fun v => inLeftCut sets.length u j v.1) wp1 hwIn hbOut
      have hadj_ab := SimpleGraph.Walk.adj_of_mem_edges _ he_cut
      have he_mem : s(a, b) ∈ Γ.pathEdges (S (pP u hu)) := by
        rw [AtomicNetworkCongestionGame.mem_pathEdges_iff, ← hPc_edges']
        exact List.mem_cons_of_mem _ he_cut
      have hne_aw : s(a, b) ≠ s(fA u hu, fW u hu) := by
        intro hEq
        have hA_in : fA u hu ∈ wp1.support :=
          SimpleGraph.Walk.fst_mem_support_of_mem_edges _ (hEq ▸ he_cut)
        have hnd := hwp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 hA_in
      have hne_lr : s(a, b) ≠ s(fL u j hu hj, fR u j hu hj) :=
        fun hEq => hnot_lr (hEq ▸ he_mem)
      have hcut10 : 10 ≤ Γ.latency s(a, b) (Γ.congestion S s(a, b)) := by
        rcases hsGame_cut_inLeft hu hj haIn hbNot hadj_ab with
          hEq | hEq | ⟨_, _, _, _, hlat⟩ | ⟨_, _, _, _, hlat⟩
        · exact absurd hEq hne_aw
        · exact absurd hEq hne_lr
        · have hc2 := one_le_congestion_of_mem Γ S he_mem
          have hm2 := Γ.latency_mono s(a, b) hc2
          have hl2 : Γ.latency s(a, b) 1 = 10 := by
            change (((hsGame n sets).lookupLatency s(a, b)).eval 1 : ℝ) = 10
            rw [hlat, EncodedLatency.eval_cap1_one]; norm_num
          linarith
        · have hc2 := one_le_congestion_of_mem Γ S he_mem
          have hm2 := Γ.latency_mono s(a, b) hc2
          have hl2 : Γ.latency s(a, b) 1 = 10 := by
            change (((hsGame n sets).lookupLatency s(a, b)).eval 1 : ℝ) = 10
            rw [hlat, EncodedLatency.eval_cap1_one]; norm_num
          linarith
      have hle2 := add_latency_le_playerCost Γ S (pP u hu) hne_aw.symm hp_first he_mem
      exact ⟨by linarith, fun heq => by linarith⟩
    · refine ⟨by linarith, fun heq => ?_⟩
      have hv_eq2 : Γ.playerCost (pV u hu) S = 2 := by linarith
      have hp_eq6 : Γ.playerCost (pP u hu) S = 6 := by linarith
      rcases hv_cases with ⟨hv_var, hv_lat, _⟩ | ⟨_, hv8⟩
      · have hc_var : Γ.congestion S s(fD u hu, fB u hu) = 1 := by
          have hc1 := one_le_congestion_of_mem Γ S hv_var
          have hle_v := latency_le_playerCost_of_mem Γ S (pV u hu) hv_var
          rw [← hv_lat] at hle_v
          have hcle1 : Γ.congestion S s(fD u hu, fB u hu) ≤ 1 := by
            by_contra hgt
            have : (2 : ℝ) ≤ (Γ.congestion S s(fD u hu, fB u hu) : ℝ) := by
              exact_mod_cast (by omega : 2 ≤ Γ.congestion S s(fD u hu, fB u hu))
            linarith
          omega
        exact ⟨⟨hv_eq2, hv_var, hc_var⟩, hp_eq6, hp_first⟩
      · linarith

/-- Clause player lower bound: every `q_j` pays `≥ 20`; if clause `j` is NOT hit by
`activeVars hwf S`, then `q_j` pays `≥ 26`; and if `q_j` pays `= 20`, its entire cost is accounted
for by its entry edge from `s_j` and exit edge into `t_j`. -/
private theorem hsGame_clause_bound {n : ℕ} {sets : List (List ℕ)}
    (hwf : (hsGame n sets).WellFormed) (S : ((hsGame n sets).toGame hwf).State)
    (hlow : ((hsGame n sets).toGame hwf).socialCost S < (hsBigM n sets.length : ℝ))
    (j : ℕ) (hj : j < sets.length) :
    let Γ := (hsGame n sets).toGame hwf
    let missed : Prop := ¬ ∃ u ∈ activeVars hwf S, u ∈ sets.getD j []
    (if missed then (26 : ℝ) else 20) ≤ Γ.playerCost (pQ j hj) S ∧
      (Γ.playerCost (pQ j hj) S = 20 →
        ∃ (u₁ : ℕ) (hu₁ : u₁ < n) (u₂ : ℕ) (hu₂ : u₂ < n),
          s(fS j hj, fL u₁ j hu₁ hj) ∈ Γ.pathEdges (S (pQ j hj)) ∧
          s(fR u₂ j hu₂ hj, fT j hj) ∈ Γ.pathEdges (S (pQ j hj)) ∧
          Γ.latency s(fS j hj, fL u₁ j hu₁ hj) (Γ.congestion S s(fS j hj, fL u₁ j hu₁ hj)) +
            Γ.latency s(fR u₂ j hu₂ hj, fT j hj) (Γ.congestion S s(fR u₂ j hu₂ hj, fT j hj)) =
            20) := by
  classical
  let Γ := (hsGame n sets).toGame hwf
  have hMge10 : 10 ≤ hsBigM n sets.length := by grind
  let pQc := pathCast (hsGame_source_pQ hwf j hj) (hsGame_sink_pQ hwf j hj) (S (pQ j hj))
  have hQc_edges : pQc.1.edges = (S (pQ j hj)).1.edges := pathCast_edges _ _ _
  have hneST : fS (n := n) j hj ≠ fT j hj := by
    intro h; have := congrArg Fin.val h; grind
  obtain ⟨b₁, hadj1, wq1, hwq_eq, hwq⟩ := path_ne_cases hneST pQc
  have hQc_edges' : (SimpleGraph.Walk.cons hadj1 wq1).edges = (S (pQ j hj)).1.edges := by
    rw [← hwq_eq]; exact hQc_edges
  obtain ⟨u₁, hu₁, hu₁D, rfl⟩ := hsGame_adj_vS hj hadj1
  obtain ⟨u₂, hu₂, hu₂D, hmem2⟩ :
      ∃ (u₂ : ℕ) (hu₂ : u₂ < n), u₂ ∈ sets.getD j [] ∧
        s(fR u₂ j hu₂ hj, fT j hj) ∈ Γ.pathEdges (S (pQ j hj)) := by
    have hrev := SimpleGraph.Walk.edges_reverse (SimpleGraph.Walk.cons hadj1 wq1)
    obtain ⟨b₂, hadj2, _, hwr⟩ :=
      walk_ne_cases hneST.symm (SimpleGraph.Walk.cons hadj1 wq1).reverse
    obtain ⟨u₂, hu₂, hu₂D, rfl⟩ := hsGame_adj_vT hj hadj2
    refine ⟨u₂, hu₂, hu₂D, ?_⟩
    have hm : s(fT j hj, fR u₂ j hu₂ hj) ∈ (SimpleGraph.Walk.cons hadj1 wq1).reverse.edges := by
      rw [hwr]; exact List.mem_cons_self
    rw [hrev, List.mem_reverse, Sym2.eq_swap] at hm
    rw [AtomicNetworkCongestionGame.mem_pathEdges_iff, ← hQc_edges']; exact hm
  have hmem1 : s(fS j hj, fL u₁ j hu₁ hj) ∈ Γ.pathEdges (S (pQ j hj)) := by
    rw [AtomicNetworkCongestionGame.mem_pathEdges_iff, ← hQc_edges']; exact List.mem_cons_self
  have hR2lt : vR sets.length u₂ j < n * hsBlock sets.length := by
    have h := vBlock_lt_clauseBase sets.length (r := 5 + 2 * j) hu₂ (by grind)
    grind
  have hne12 : s(fS (n := n) j hj, fL u₁ j hu₁ hj) ≠ s(fR u₂ j hu₂ hj, fT j hj) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
    · have := congrArg Fin.val ha; grind
    · have := congrArg Fin.val ha; grind
  have hc1 := one_le_congestion_of_mem Γ S hmem1
  have hc2 := one_le_congestion_of_mem Γ S hmem2
  have hle12 := add_latency_le_playerCost Γ S (pQ j hj) hne12 hmem1 hmem2
  have hm1 := Γ.latency_mono s(fS j hj, fL u₁ j hu₁ hj) hc1
  have hm2 := Γ.latency_mono s(fR u₂ j hu₂ hj, fT j hj) hc2
  have hl1 : Γ.latency s(fS j hj, fL u₁ j hu₁ hj) 1 = 10 := by
    change (((hsGame n sets).lookupLatency s(fS j hj, fL u₁ j hu₁ hj)).eval 1 : ℝ) = 10
    rw [hsGame_lat_eSL hu₁ hj hu₁D, EncodedLatency.eval_cap1_one]; norm_num
  have hl2 : Γ.latency s(fR u₂ j hu₂ hj, fT j hj) 1 = 10 := by
    change (((hsGame n sets).lookupLatency s(fR u₂ j hu₂ hj, fT j hj)).eval 1 : ℝ) = 10
    rw [hsGame_lat_eRT hu₂ hj hu₂D, EncodedLatency.eval_cap1_one]; norm_num
  have hge20 : 20 ≤ Γ.playerCost (pQ j hj) S := by linarith
  dsimp only
  by_cases hmissed : ¬ ∃ u ∈ activeVars hwf S, u ∈ sets.getD j []
  · rw [ite_eq_left_iff.2 (fun h => absurd hmissed h)]
    have hu₁_not_act : u₁ ∉ activeVars hwf S := fun hmem => hmissed ⟨u₁, hmem, hu₁D⟩
    have hp_uses_lr : s(fL u₁ j hu₁ hj, fR u₁ j hu₁ hj) ∈ Γ.pathEdges (S (pP u₁ hu₁)) := by
      by_contra hno
      exact hu₁_not_act (Finset.mem_filter.2 ⟨Finset.mem_range.2 hu₁, hu₁, j, hj, hno⟩)
    have hc_lr_le := hsGame_cap1_load_le_one hwf S hlow (c := 0) (Nat.zero_le _)
      (hsGame_lat_eLR hu₁ hj)
    have hq_not_lr : s(fL u₁ j hu₁ hj, fR u₁ j hu₁ hj) ∉ Γ.pathEdges (S (pQ j hj)) := by
      intro hq_lr
      have h2 := two_le_congestion_of_mem Γ S (i := pP u₁ hu₁) (j := pQ j hj)
        (by intro h; have := congrArg Fin.val h; grind) hp_uses_lr hq_lr
      change Γ.congestion S s(fL u₁ j hu₁ hj, fR u₁ j hu₁ hj) ≤ 1 at hc_lr_le
      omega
    have hlIn : inLeftCut sets.length u₁ j (fL (n := n) u₁ j hu₁ hj).1 := by
      grind
    have htOut : ¬ inLeftCut sets.length u₁ j (fT (n := n) j hj).1 := by
      intro hIn
      have hle : (u₁ + 1) * hsBlock sets.length ≤ n * hsBlock sets.length :=
        Nat.mul_le_mul_right _ hu₁
      have hB : hsBlock sets.length = 2 * sets.length + 4 := rfl
      rw [Nat.add_mul, Nat.one_mul] at hle
      grind
    obtain ⟨a, b, haIn, hbNot, he_cut⟩ :=
      exists_cut_edge_of_walk (fun v => inLeftCut sets.length u₁ j v.1) wq1 hlIn htOut
    have hadj_ab := SimpleGraph.Walk.adj_of_mem_edges _ he_cut
    have he_mem : s(a, b) ∈ Γ.pathEdges (S (pQ j hj)) := by
      rw [AtomicNetworkCongestionGame.mem_pathEdges_iff, ← hQc_edges']
      exact List.mem_cons_of_mem _ he_cut
    have hne_cut1 : s(a, b) ≠ s(fS (n := n) j hj, fL u₁ j hu₁ hj) := by
      intro hEq
      have hS_in : fS j hj ∈ wq1.support :=
        SimpleGraph.Walk.fst_mem_support_of_mem_edges _ (hEq ▸ he_cut)
      have hnd := hwq.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 hS_in
    have hne_cut2 : s(a, b) ≠ s(fR (n := n) u₂ j hu₂ hj, fT j hj) := by
      intro hEq
      have hR2Out : ¬ inLeftCut sets.length u₁ j (fR u₂ j hu₂ hj).1 := by
        intro hIn
        have hB : hsBlock sets.length = 2 * sets.length + 4 := rfl
        by_cases hu_eq : u₂ = u₁
        · subst hu_eq; grind
        · have hr : (fR (n := n) u₂ j hu₂ hj).1 - u₁ * hsBlock sets.length <
              hsBlock sets.length := by
            omega
          have h1' : u₂ * hsBlock sets.length + (5 + 2 * j) =
              u₁ * hsBlock sets.length +
                ((fR (n := n) u₂ j hu₂ hj).1 - u₁ * hsBlock sets.length) := by
            grind
          exact hu_eq (block_inj (B := hsBlock sets.length) (r₁ := 5 + 2 * j)
            (r₂ := (fR (n := n) u₂ j hu₂ hj).1 - u₁ * hsBlock sets.length)
            (by omega) hr h1').1
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hR2Out haIn
      · exact htOut haIn
    have hne_lr : s(a, b) ≠ s(fL u₁ j hu₁ hj, fR u₁ j hu₁ hj) :=
      fun hEq => hq_not_lr (hEq ▸ he_mem)
    have hcut6 : 6 ≤ Γ.latency s(a, b) (Γ.congestion S s(a, b)) := by
      rcases hsGame_cut_inLeft hu₁ hj haIn hbNot hadj_ab with
        hEq | hEq | ⟨_, _, _, _, hlat⟩ | ⟨_, _, _, _, hlat⟩
      · have hc3 := one_le_congestion_of_mem Γ S he_mem
        have hm3 := Γ.latency_mono s(a, b) hc3
        have hl3 : Γ.latency s(a, b) 1 = 6 := by
          rw [hEq]
          change (((hsGame n sets).lookupLatency s(fA u₁ hu₁, fW u₁ hu₁)).eval 1 : ℝ) = 6
          rw [hsGame_lat_eAW hu₁, EncodedLatency.eval_cap1_one]; norm_num
        linarith
      · exact absurd hEq hne_lr
      · have hc3 := one_le_congestion_of_mem Γ S he_mem
        have hm3 := Γ.latency_mono s(a, b) hc3
        have hl3 : Γ.latency s(a, b) 1 = 10 := by
          change (((hsGame n sets).lookupLatency s(a, b)).eval 1 : ℝ) = 10
          rw [hlat, EncodedLatency.eval_cap1_one]; norm_num
        linarith
      · have hc3 := one_le_congestion_of_mem Γ S he_mem
        have hm3 := Γ.latency_mono s(a, b) hc3
        have hl3 : Γ.latency s(a, b) 1 = 10 := by
          change (((hsGame n sets).lookupLatency s(a, b)).eval 1 : ℝ) = 10
          rw [hlat, EncodedLatency.eval_cap1_one]; norm_num
        linarith
    have hle3 := add3_latency_le_playerCost Γ S (pQ j hj) hne12 hne_cut1.symm hne_cut2.symm
      hmem1 hmem2 he_mem
    exact ⟨by linarith, fun heq => by linarith⟩
  · rw [ite_eq_right_iff.2 (fun h => absurd h hmissed)]
    refine ⟨hge20, fun heq => ⟨u₁, hu₁, u₂, hu₂, hmem1, hmem2, by linarith⟩⟩

/-- Every state `S` of `hsGame n sets` (for a valid instance) satisfies
`socialCost S ≥ 20 * m + 8 * n + minHS`, where `minHS` is the minimum size of a hitting set in
`{0, ..., n - 1}`. -/
private theorem hsGame_socialCost_ge_of_minHS {n : ℕ} {sets : List (List ℕ)}
    (hval : ∀ C ∈ sets, ∃ u ∈ C, u < n) (hwf : (hsGame n sets).WellFormed)
    (minHS : ℕ)
    (hmin : ∀ X' : Finset ℕ, (∀ u ∈ X', u < n) → (∀ C ∈ sets, ∃ u ∈ X', u ∈ C) →
      minHS ≤ X'.card)
    (S : ((hsGame n sets).toGame hwf).State) :
    (20 * sets.length + 8 * n + minHS : ℝ) ≤ ((hsGame n sets).toGame hwf).socialCost S := by
  classical
  let Γ := (hsGame n sets).toGame hwf
  change _ ≤ Γ.socialCost S
  by_cases hlow : Γ.socialCost S < (hsBigM n sets.length : ℝ)
  · let A := activeVars hwf S
    let missed : Finset (Fin sets.length) :=
      Finset.univ.filter fun j => ¬ ∃ u ∈ A, u ∈ sets.getD j.1 []
    let pick : Fin sets.length → ℕ := fun j =>
      Classical.choose (hval sets[j.1] (List.getElem_mem j.2))
    let X' : Finset ℕ := A ∪ missed.image pick
    have hX'_lt : ∀ u ∈ X', u < n := by
      intro u hu
      rcases Finset.mem_union.1 hu with huA | huM
      · exact Finset.mem_range.1 (Finset.mem_filter.1 huA).1
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 huM
        exact (Classical.choose_spec (hval sets[j.1] (List.getElem_mem j.2))).2
    have hX'_hit : ∀ C ∈ sets, ∃ u ∈ X', u ∈ C := by
      intro C hC
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
      by_cases hhitA : ∃ u ∈ A, u ∈ sets.getD j []
      · obtain ⟨u, huA, huD⟩ := hhitA
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at huD
        exact ⟨u, Finset.mem_union_left _ huA, huD⟩
      · refine ⟨pick ⟨j, hj⟩,
          Finset.mem_union_right _ (Finset.mem_image.2
            ⟨⟨j, hj⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hhitA⟩, rfl⟩),
          (Classical.choose_spec (hval sets[j] (List.getElem_mem hj))).1⟩
    have hmin_le : minHS ≤ A.card + missed.card := by
      calc minHS ≤ X'.card := hmin X' hX'_lt hX'_hit
        _ ≤ A.card + (missed.image pick).card := Finset.card_union_le _ _
        _ ≤ A.card + missed.card := Nat.add_le_add_left Finset.card_image_le _
    rw [AtomicNetworkCongestionGame.socialCost_eq_sum_playerCost, sum_hsPlayers]
    have hvar_sum : 8 * (n : ℝ) + (A.card : ℝ) ≤
        ∑ u : Fin n, (Γ.playerCost (pV u.1 u.2) S + Γ.playerCost (pP u.1 u.2) S) := by
      have hle : ∑ u : Fin n, ((8 : ℝ) + if u.1 ∈ A then 1 else 0) ≤
          ∑ u : Fin n, (Γ.playerCost (pV u.1 u.2) S + Γ.playerCost (pP u.1 u.2) S) := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hb := (hsGame_varPair_bound hwf S hlow u.1 u.2).1
        dsimp only at hb
        split_ifs at hb ⊢ <;> linarith
      have hcardA : (Finset.univ.filter fun u : Fin n => u.1 ∈ A).card = A.card := by
        refine Finset.card_bij (fun (u : Fin n) _ => u.1)
          (fun u hu => (Finset.mem_filter.1 hu).2)
          (fun _ _ _ _ h => Fin.ext h) fun v hv =>
          ⟨⟨v, Finset.mem_range.1 (Finset.mem_filter.1 hv).1⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_boole, hcardA] at hle
      rw [Finset.sum_add_distrib]
      linarith
    have hcl_sum : 20 * (sets.length : ℝ) + 6 * (missed.card : ℝ) ≤
        ∑ j : Fin sets.length, Γ.playerCost (pQ j.1 j.2) S := by
      have hle : ∑ j : Fin sets.length,
          ((20 : ℝ) + if ¬ ∃ u ∈ A, u ∈ sets.getD j.1 [] then 6 else 0) ≤
          ∑ j : Fin sets.length, Γ.playerCost (pQ j.1 j.2) S := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hb := (hsGame_clause_bound hwf S hlow j.1 j.2).1
        dsimp only at hb
        split_ifs at hb ⊢ <;> linarith
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hle
      have hmiss : (∑ j : Fin sets.length,
          if ¬ ∃ u ∈ A, u ∈ sets.getD j.1 [] then (6 : ℝ) else 0) = 6 * (missed.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hmiss] at hle; linarith
    have hmin_real : (minHS : ℝ) ≤ (A.card : ℝ) + (missed.card : ℝ) := by exact_mod_cast hmin_le
    linarith
  · have hmin_le_n : minHS ≤ n := by
      have hhit_all : ∀ C ∈ sets, ∃ u ∈ Finset.range n, u ∈ C := fun C hC => by
        obtain ⟨u, huC, hun⟩ := hval C hC
        exact ⟨u, Finset.mem_range.2 hun, huC⟩
      simpa using hmin (Finset.range n) (fun u hu => Finset.mem_range.1 hu) hhit_all
    have hMgt : (20 * sets.length + 8 * n + minHS : ℝ) ≤ (hsBigM n sets.length : ℝ) := by
      have : 20 * sets.length + 8 * n + minHS ≤ hsBigM n sets.length := by grind
      exact_mod_cast this
    linarith

/-- Any toll vector `θ` implementing any social optimum `S` of `hsGame n sets` must toll at least
`minHS` edges. -/
private theorem hsGame_socialOptimum_tolledCount_ge {n : ℕ} {sets : List (List ℕ)}
    (hval : ∀ C ∈ sets, ∃ u ∈ C, u < n) (hwf : (hsGame n sets).WellFormed)
    (Xmin : Finset ℕ) (hXmin : ∀ u ∈ Xmin, u < n) (hhitmin : ∀ C ∈ sets, ∃ u ∈ Xmin, u ∈ C)
    (hmin : ∀ X' : Finset ℕ, (∀ u ∈ X', u < n) → (∀ C ∈ sets, ∃ u ∈ X', u ∈ C) →
      Xmin.card ≤ X'.card)
    (S : ((hsGame n sets).toGame hwf).State) (θ : TollVector (Fin (hsNumVertices n sets.length)))
    (hopt : ((hsGame n sets).toGame hwf).IsSocialOptimum S)
    (himp : ((hsGame n sets).toGame hwf).ImplementsState θ S) :
    Xmin.card ≤ ((hsGame n sets).toGame hwf).tolledCount θ := by
  classical
  let Γ := (hsGame n sets).toGame hwf
  have hB : 4 ≤ hsBlock sets.length := by grind
  have hsc_le : Γ.socialCost S ≤ (20 * sets.length + 8 * n + Xmin.card : ℝ) := by
    calc Γ.socialCost S ≤ Γ.socialCost (hsState hwf Xmin hXmin hhitmin) := hopt _
      _ = (20 * sets.length + 8 * n + Xmin.card : ℝ) := hsState_socialCost hwf Xmin hXmin hhitmin
  have hsc_ge := hsGame_socialCost_ge_of_minHS hval hwf Xmin.card hmin S
  have hsc_eq : Γ.socialCost S = (20 * sets.length + 8 * n + Xmin.card : ℝ) :=
    le_antisymm hsc_le hsc_ge
  have hXmin_le_n : Xmin.card ≤ n := by
    have hsub : Xmin ⊆ Finset.range n := fun u hu => Finset.mem_range.2 (hXmin u hu)
    simpa using Finset.card_le_card hsub
  have hlow : Γ.socialCost S < (hsBigM n sets.length : ℝ) := by
    rw [hsc_eq]
    have : 20 * sets.length + 8 * n + Xmin.card < hsBigM n sets.length := by grind
    exact_mod_cast this
  let A := activeVars hwf S
  let missed : Finset (Fin sets.length) :=
    Finset.univ.filter fun j => ¬ ∃ u ∈ A, u ∈ sets.getD j.1 []
  let pick : Fin sets.length → ℕ := fun j =>
    Classical.choose (hval sets[j.1] (List.getElem_mem j.2))
  let X' : Finset ℕ := A ∪ missed.image pick
  have hmin_le : Xmin.card ≤ A.card + missed.card := by
    have hX'_lt : ∀ u ∈ X', u < n := by
      intro u hu
      rcases Finset.mem_union.1 hu with huA | huM
      · exact Finset.mem_range.1 (Finset.mem_filter.1 huA).1
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 huM
        exact (Classical.choose_spec (hval sets[j.1] (List.getElem_mem j.2))).2
    have hX'_hit : ∀ C ∈ sets, ∃ u ∈ X', u ∈ C := by
      intro C hC
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
      by_cases hhitA : ∃ u ∈ A, u ∈ sets.getD j []
      · obtain ⟨u, huA, huD⟩ := hhitA
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at huD
        exact ⟨u, Finset.mem_union_left _ huA, huD⟩
      · refine ⟨pick ⟨j, hj⟩,
          Finset.mem_union_right _ (Finset.mem_image.2
            ⟨⟨j, hj⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hhitA⟩, rfl⟩),
          (Classical.choose_spec (hval sets[j] (List.getElem_mem hj))).1⟩
    calc Xmin.card ≤ X'.card := hmin X' hX'_lt hX'_hit
      _ ≤ A.card + (missed.image pick).card := Finset.card_union_le _ _
      _ ≤ A.card + missed.card := Nat.add_le_add_left Finset.card_image_le _
  have hvar_each : ∀ u : Fin n,
      (if u.1 ∈ A then (9 : ℝ) else 8) ≤
        Γ.playerCost (pV u.1 u.2) S + Γ.playerCost (pP u.1 u.2) S :=
    fun u => (hsGame_varPair_bound hwf S hlow u.1 u.2).1
  have hcl_each : ∀ j : Fin sets.length,
      (if ¬ ∃ u ∈ A, u ∈ sets.getD j.1 [] then (26 : ℝ) else 20) ≤
        Γ.playerCost (pQ j.1 j.2) S :=
    fun j => (hsGame_clause_bound hwf S hlow j.1 j.2).1
  have hcardA : (Finset.univ.filter fun u : Fin n => u.1 ∈ A).card = A.card := by
    refine Finset.card_bij (fun (u : Fin n) _ => u.1) (fun u hu => (Finset.mem_filter.1 hu).2)
      (fun _ _ _ _ h => Fin.ext h) fun v hv =>
      ⟨⟨v, Finset.mem_range.1 (Finset.mem_filter.1 hv).1⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hsum_var_lb :
      ∑ u : Fin n, (if u.1 ∈ A then (9 : ℝ) else 8) = 8 * (n : ℝ) + (A.card : ℝ) := by
    have hsplit : ∀ u : Fin n, (if u.1 ∈ A then (9 : ℝ) else 8) = 8 + if u.1 ∈ A then 1 else 0 :=
      fun u => by split_ifs <;> norm_num
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_boole, hcardA]
    ring
  have hsum_cl_lb : ∑ j : Fin sets.length,
      (if ¬ ∃ u ∈ A, u ∈ sets.getD j.1 [] then (26 : ℝ) else 20) =
      20 * (sets.length : ℝ) + 6 * (missed.card : ℝ) := by
    have hsplit : ∀ j : Fin sets.length,
        (if ¬ ∃ u ∈ A, u ∈ sets.getD j.1 [] then (26 : ℝ) else 20) =
          20 + if ¬ ∃ u ∈ A, u ∈ sets.getD j.1 [] then 6 else 0 :=
      fun j => by split_ifs <;> norm_num
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hmiss : (∑ j : Fin sets.length,
        if ¬ ∃ u ∈ A, u ∈ sets.getD j.1 [] then (6 : ℝ) else 0) = 6 * (missed.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hmiss]; ring
  have hsc_expand : Γ.socialCost S =
      (∑ u : Fin n, (Γ.playerCost (pV u.1 u.2) S + Γ.playerCost (pP u.1 u.2) S)) +
      (∑ j : Fin sets.length, Γ.playerCost (pQ j.1 j.2) S) := by
    rw [AtomicNetworkCongestionGame.socialCost_eq_sum_playerCost, sum_hsPlayers]
  have hvar_sum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun u _ => hvar_each u
  have hcl_sum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin sets.length))) fun j _ =>
    hcl_each j
  rw [hsum_var_lb] at hvar_sum_le
  rw [hsum_cl_lb] at hcl_sum_le
  have hmin_real : (Xmin.card : ℝ) ≤ (A.card : ℝ) + (missed.card : ℝ) := by exact_mod_cast hmin_le
  have hmissed_zero : missed.card = 0 := by
    have h0 : (missed.card : ℝ) = 0 := by linarith
    exact_mod_cast h0
  have hA_card : A.card = Xmin.card := by
    have h0 : (A.card : ℝ) = (Xmin.card : ℝ) := by
      have hm0 : (missed.card : ℝ) = 0 := by exact_mod_cast hmissed_zero
      linarith
    exact_mod_cast h0
  have hvar_sum_eq : ∑ u : Fin n, (Γ.playerCost (pV u.1 u.2) S + Γ.playerCost (pP u.1 u.2) S) =
      ∑ u : Fin n, (if u.1 ∈ A then (9 : ℝ) else 8) := by
    rw [hsum_var_lb]
    have hm0 : (missed.card : ℝ) = 0 := by exact_mod_cast hmissed_zero
    have hAc : (A.card : ℝ) = (Xmin.card : ℝ) := by exact_mod_cast hA_card
    linarith
  have hcl_sum_eq : ∑ j : Fin sets.length, Γ.playerCost (pQ j.1 j.2) S =
      ∑ j : Fin sets.length, (if ¬ ∃ u ∈ A, u ∈ sets.getD j.1 [] then (26 : ℝ) else 20) := by
    rw [hsum_cl_lb]
    have hm0 : (missed.card : ℝ) = 0 := by exact_mod_cast hmissed_zero
    have hAc : (A.card : ℝ) = (Xmin.card : ℝ) := by exact_mod_cast hA_card
    linarith
  have hvar_eq : ∀ u : Fin n,
      Γ.playerCost (pV u.1 u.2) S + Γ.playerCost (pP u.1 u.2) S =
        if u.1 ∈ A then 9 else 8 := by
    have h := (Finset.sum_eq_sum_iff_of_le (fun u _ => hvar_each u)).1 hvar_sum_eq.symm
    exact fun u => (h u (Finset.mem_univ u)).symm
  have hcl_eq : ∀ j : Fin sets.length, Γ.playerCost (pQ j.1 j.2) S = 20 := by
    have h := (Finset.sum_eq_sum_iff_of_le (fun j _ => hcl_each j)).1 hcl_sum_eq.symm
    intro j
    have hj_not : j ∉ missed := by
      rw [Finset.card_eq_zero] at hmissed_zero; simp [hmissed_zero]
    have hhit_j : ∃ u ∈ A, u ∈ sets.getD j.1 [] := by
      by_contra hno; exact hj_not (Finset.mem_filter.2 ⟨Finset.mem_univ _, hno⟩)
    have hj_eq := (h j (Finset.mem_univ j)).symm
    rw [ite_eq_right_iff.2 (fun hno => absurd hhit_j hno)] at hj_eq
    exact hj_eq
  have htolled_u : ∀ u ∈ A, ∃ (hu : u < n),
      s(fA u hu, fD u hu) ∈ Γ.tolledEdges θ ∨ s(fD u hu, fB u hu) ∈ Γ.tolledEdges θ := by
    intro u huA
    have hu : u < n := Finset.mem_range.1 (Finset.mem_filter.1 huA).1
    refine ⟨hu, ?_⟩
    obtain ⟨⟨hv_eq2, hv_var, hc_var⟩, hp_prop⟩ :=
      (hsGame_varPair_bound hwf S hlow u hu).2 (hvar_eq ⟨u, hu⟩)
    rw [ite_eq_left_iff.2 (fun h => absurd huA h)] at hp_prop
    obtain ⟨hp_eq7, _⟩ := hp_prop
    have hstep_zero : ∀ i : Fin (hsGame n sets).players.length,
        s(fA u hu, fD u hu) ∉ Γ.pathEdges (S i) := by
      intro i hmem_step
      have hc_step_ge1 := one_le_congestion_of_mem Γ S hmem_step
      have hstep_pos :
          0 < Γ.latency s(fA u hu, fD u hu) (Γ.congestion S s(fA u hu, fD u hu)) := by
        have hm := Γ.latency_mono s(fA u hu, fD u hu) hc_step_ge1
        have hl : Γ.latency s(fA u hu, fD u hu) 1 = 2 := by
          change (((hsGame n sets).lookupLatency s(fA u hu, fD u hu)).eval 1 : ℝ) = 2
          rw [hsGame_lat_eStep hu, EncodedLatency.eval_cap1_one]; norm_num
        linarith
      have hi : i.1 < n + n + sets.length := by
        have h1 : i.1 < (hsPlayers n sets.length).length := i.2
        have h2 := hsPlayers_length n sets.length; omega
      by_cases h1 : i.1 < n
      · have hidx : i = pV i.1 h1 := Fin.ext rfl
        rw [hidx] at hmem_step
        obtain ⟨⟨hv', hv'_var, hv'_c⟩, _⟩ :=
          (hsGame_varPair_bound hwf S hlow i.1 h1).2 (hvar_eq ⟨i.1, h1⟩)
        have hne : s(fA (m := sets.length) u hu, fD u hu) ≠ s(fD i.1 h1, fB i.1 h1) := by
          intro h; rw [Sym2.eq_iff] at h
          rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
          · have := (block_inj (B := hsBlock sets.length) (r₁ := 0) (r₂ := 2) (by omega) (by omega)
              (by simpa using congrArg Fin.val ha)).2; omega
          · have := (block_inj (B := hsBlock sets.length) (r₁ := 0) (r₂ := 1) (by omega) (by omega)
              (by simpa using congrArg Fin.val ha)).2; omega
        have hl_eq : ∑ e ∈ ({s(fD i.1 h1, fB i.1 h1)} : Finset _),
            Γ.latency e (Γ.congestion S e) = Γ.playerCost (pV i.1 h1) S := by
          rw [Finset.sum_singleton, hv'_c, hv']
          change (((hsGame n sets).lookupLatency s(fD i.1 h1, fB i.1 h1)).eval 1 : ℝ) = 2
          rw [hsGame_lat_eVar h1]; norm_num
        exact not_mem_pathEdges_of_sum_eq_playerCost Γ S (pV i.1 h1) {s(fD i.1 h1, fB i.1 h1)}
          (Finset.singleton_subset_iff.2 hv'_var) hl_eq (by simp [hne]) hstep_pos hmem_step
      · by_cases h2 : i.1 < n + n
        · set u' := i.1 - n
          have hu' : u' < n := by omega
          have hidx : i = pP u' hu' := Fin.ext (by grind)
          rw [hidx] at hmem_step
          obtain ⟨_, hp'⟩ := (hsGame_varPair_bound hwf S hlow u' hu').2 (hvar_eq ⟨u', hu'⟩)
          split_ifs at hp' with hu'A
          · obtain ⟨hp'7, hp'a1⟩ := hp'
            have hne : s(fA (m := sets.length) u hu, fD u hu) ≠ s(fA u' hu', fB u' hu') := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨_, hb⟩ | ⟨_, hb⟩
              · have := (block_inj (B := hsBlock sets.length) (r₁ := 2) (r₂ := 1)
                  (by omega) (by omega) (congrArg Fin.val hb)).2; omega
              · have := (block_inj (B := hsBlock sets.length) (r₁ := 2) (r₂ := 0)
                  (by omega) (by omega) (by simpa using congrArg Fin.val hb)).2; omega
            have hc_a1 : Γ.congestion S s(fA u' hu', fB u' hu') = 1 :=
              le_antisymm (hsGame_cap1_load_le_one hwf S hlow (c := 7) (by grind)
                (hsGame_lat_eA1 hu'))
                (one_le_congestion_of_mem Γ S hp'a1)
            have hl_eq : ∑ e ∈ ({s(fA u' hu', fB u' hu')} : Finset _),
                Γ.latency e (Γ.congestion S e) = Γ.playerCost (pP u' hu') S := by
              rw [Finset.sum_singleton, hc_a1, hp'7]
              change (((hsGame n sets).lookupLatency s(fA u' hu', fB u' hu')).eval 1 : ℝ) = 7
              rw [hsGame_lat_eA1 hu', EncodedLatency.eval_cap1_one]; norm_num
            exact not_mem_pathEdges_of_sum_eq_playerCost Γ S (pP u' hu') {s(fA u' hu', fB u' hu')}
              (Finset.singleton_subset_iff.2 hp'a1) hl_eq (by simp [hne]) hstep_pos hmem_step
          · obtain ⟨hp'6, hp'aw⟩ := hp'
            have hne : s(fA (m := sets.length) u hu, fD u hu) ≠ s(fA u' hu', fW u' hu') := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨_, hb⟩ | ⟨_, hb⟩
              · have := (block_inj (B := hsBlock sets.length) (r₁ := 2) (r₂ := 3)
                  (by omega) (by omega) (congrArg Fin.val hb)).2; omega
              · have := (block_inj (B := hsBlock sets.length) (r₁ := 2) (r₂ := 0)
                  (by omega) (by omega) (by simpa using congrArg Fin.val hb)).2; omega
            have hc_aw : Γ.congestion S s(fA u' hu', fW u' hu') = 1 :=
              le_antisymm (hsGame_cap1_load_le_one hwf S hlow (c := 6) (by grind)
                (hsGame_lat_eAW hu'))
                (one_le_congestion_of_mem Γ S hp'aw)
            have hl_eq : ∑ e ∈ ({s(fA u' hu', fW u' hu')} : Finset _),
                Γ.latency e (Γ.congestion S e) = Γ.playerCost (pP u' hu') S := by
              rw [Finset.sum_singleton, hc_aw, hp'6]
              change (((hsGame n sets).lookupLatency s(fA u' hu', fW u' hu')).eval 1 : ℝ) = 6
              rw [hsGame_lat_eAW hu', EncodedLatency.eval_cap1_one]; norm_num
            exact not_mem_pathEdges_of_sum_eq_playerCost Γ S (pP u' hu') {s(fA u' hu', fW u' hu')}
              (Finset.singleton_subset_iff.2 hp'aw) hl_eq (by simp [hne]) hstep_pos hmem_step
        · set j := i.1 - (n + n)
          have hj : j < sets.length := by omega
          have hidx : i = pQ j hj := Fin.ext (by grind)
          rw [hidx] at hmem_step
          obtain ⟨u₁, hu₁, u₂, hu₂, hm1, hm2, hsum20⟩ :=
            (hsGame_clause_bound hwf S hlow j hj).2 (hcl_eq ⟨j, hj⟩)
          have hAlt : vA sets.length u < n * hsBlock sets.length := by
            simpa using vBlock_lt_clauseBase sets.length (r := 0) hu (by omega)
          have hDlt : vD sets.length u < n * hsBlock sets.length :=
            vBlock_lt_clauseBase sets.length (r := 2) hu (by omega)
          have hne1 : s(fA u hu, fD u hu) ≠ s(fS j hj, fL u₁ j hu₁ hj) := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨ha, _⟩ | ⟨_, hb⟩
            · have := congrArg Fin.val ha; grind
            · have := congrArg Fin.val hb; grind
          have hne2 : s(fA u hu, fD u hu) ≠ s(fR u₂ j hu₂ hj, fT j hj) := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨_, hb⟩ | ⟨ha, _⟩
            · have := congrArg Fin.val hb; grind
            · have := congrArg Fin.val ha; grind
          have hne12 : s(fS (n := n) j hj, fL u₁ j hu₁ hj) ≠ s(fR u₂ j hu₂ hj, fT j hj) := by
            intro h; rw [Sym2.eq_iff] at h
            have hRlt : vR sets.length u₂ j < n * hsBlock sets.length := by
              have hb := vBlock_lt_clauseBase sets.length (r := 5 + 2 * j) hu₂
                (by grind)
              grind
            rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
            · have := congrArg Fin.val ha; grind
            · have := congrArg Fin.val ha; grind
          have hl_eq : ∑ e ∈ ({s(fS j hj, fL u₁ j hu₁ hj), s(fR u₂ j hu₂ hj, fT j hj)} : Finset _),
              Γ.latency e (Γ.congestion S e) = Γ.playerCost (pQ j hj) S := by
            rw [Finset.sum_pair hne12, hsum20, hcl_eq ⟨j, hj⟩]
          have hsub : ({s(fS j hj, fL u₁ j hu₁ hj), s(fR u₂ j hu₂ hj, fT j hj)} : Finset _) ⊆
              Γ.pathEdges (S (pQ j hj)) := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl <;> assumption
          exact not_mem_pathEdges_of_sum_eq_playerCost Γ S (pQ j hj) _ hsub hl_eq
            (by simp [hne1, hne2]) hstep_pos hmem_step
    let pdev : Γ.Path (pP u hu) :=
      pathCast (G := (hsGame n sets).toSimpleGraph)
        (hsGame_source_pP hwf u hu).symm (hsGame_sink_pP hwf u hu).symm
        (twoEdgePath (hsGame_adj_eStep hu) (hsGame_adj_eVar hu)
          (by intro h; have := congrArg Fin.val h; grind))
    have hnash := (implementsState_iff Γ θ S).1 himp (pP u hu) pdev
    have hcur_ge7 : 7 ≤ (Γ.withTolls θ).playerCost (pP u hu) S := by
      rw [AtomicNetworkCongestionGame.withTolls_playerCost, Finset.sum_add_distrib]
      have h1 : Γ.playerCost (pP u hu) S =
          ∑ e ∈ Γ.pathEdges (S (pP u hu)), Γ.latency e (Γ.congestion S e) := rfl
      have h2 : 0 ≤ ∑ e ∈ Γ.pathEdges (S (pP u hu)), θ.toll e :=
        Finset.sum_nonneg fun e _ => θ.nonneg e
      linarith
    have hdev_edges : Γ.pathEdges pdev = {s(fA u hu, fD u hu), s(fD u hu, fB u hu)} := by
      dsimp only [pdev]
      rw [toGame_pathEdges_pathCast]
      ext e
      simp only [twoEdgePath_edges, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false, Finset.mem_singleton]
    have hne12 : s(fA (m := sets.length) u hu, fD u hu) ≠ s(fD u hu, fB u hu) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨ha, _⟩ | ⟨ha, _⟩
      · have := congrArg Fin.val ha; grind
      · have := congrArg Fin.val ha; grind
    have hc_dev_step : Γ.congestion (Function.update S (pP u hu) pdev) s(fA u hu, fD u hu) = 1 := by
      change (Finset.univ.filter fun r =>
        s(fA u hu, fD u hu) ∈ Γ.pathEdges (Function.update S (pP u hu) pdev r)).card = 1
      have hfilt : (Finset.univ.filter fun r =>
          s(fA u hu, fD u hu) ∈ Γ.pathEdges (Function.update S (pP u hu) pdev r)) = {pP u hu} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hr
          by_contra hne
          rw [Function.update_of_ne hne] at hr
          exact hstep_zero r hr
        · rintro rfl; rw [Function.update_self, hdev_edges]; simp
      rw [hfilt, Finset.card_singleton]
    have hc_dev_var : Γ.congestion (Function.update S (pP u hu) pdev) s(fD u hu, fB u hu) = 2 := by
      change (Finset.univ.filter fun r =>
        s(fD u hu, fB u hu) ∈ Γ.pathEdges (Function.update S (pP u hu) pdev r)).card = 2
      have hfilt_old : (Finset.univ.filter fun r => s(fD u hu, fB u hu) ∈ Γ.pathEdges (S r)) =
          {pV u hu} := by
        have hsub : ({pV u hu} : Finset _) ⊆
            Finset.univ.filter fun r => s(fD u hu, fB u hu) ∈ Γ.pathEdges (S r) :=
          Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv_var⟩)
        exact (Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_singleton]; exact hc_var.le)).symm
      have hfilt_new : (Finset.univ.filter fun r =>
          s(fD u hu, fB u hu) ∈ Γ.pathEdges (Function.update S (pP u hu) pdev r)) =
          {pV u hu, pP u hu} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases hr : r = pP u hu
        · subst hr; rw [Function.update_self, hdev_edges]; simp
        · rw [Function.update_of_ne hr]
          have hmem_old : (s(fD u hu, fB u hu) ∈ Γ.pathEdges (S r)) ↔ r = pV u hu := by
            have := Finset.ext_iff.1 hfilt_old r
            simpa using this
          simp [hmem_old, hr]
      rw [hfilt_new,
        Finset.card_pair (by intro h; have := congrArg Fin.val h; grind)]
    have hdev_cost : (Γ.withTolls θ).playerCost (pP u hu) (Function.update S (pP u hu) pdev) =
        6 + θ.toll s(fA u hu, fD u hu) + θ.toll s(fD u hu, fB u hu) := by
      rw [withTolls_playerCost_update, hdev_edges, Finset.sum_pair hne12, hc_dev_step, hc_dev_var]
      change (((hsGame n sets).lookupLatency s(fA u hu, fD u hu)).eval 1 : ℝ) +
        θ.toll s(fA u hu, fD u hu) +
        ((((hsGame n sets).lookupLatency s(fD u hu, fB u hu)).eval 2 : ℝ) +
          θ.toll s(fD u hu, fB u hu)) = _
      rw [hsGame_lat_eStep hu, hsGame_lat_eVar hu, EncodedLatency.eval_cap1_one]
      norm_num; ring
    have hsum_pos : 1 ≤ θ.toll s(fA u hu, fD u hu) + θ.toll s(fD u hu, fB u hu) := by linarith
    by_cases ht1 : 0 < θ.toll s(fA u hu, fD u hu)
    · left; exact (Γ.mem_tolledEdges_iff).2 ⟨hsGame_adj_eStep hu, ht1⟩
    · right
      have ht2 : 0 < θ.toll s(fD u hu, fB u hu) := by linarith [θ.nonneg s(fA u hu, fD u hu)]
      exact (Γ.mem_tolledEdges_iff).2 ⟨hsGame_adj_eVar hu, ht2⟩
  let f : {u : ℕ // u ∈ A} → Sym2 (Fin (hsNumVertices n sets.length)) := fun u =>
    let hu := (htolled_u u.1 u.2).choose
    if s(fA u.1 hu, fD u.1 hu) ∈ Γ.tolledEdges θ then s(fA u.1 hu, fD u.1 hu)
    else s(fD u.1 hu, fB u.1 hu)
  have hf_mem : ∀ u : {u : ℕ // u ∈ A}, f u ∈ Γ.tolledEdges θ := fun u => by
    dsimp only [f]
    split_ifs with h
    · exact h
    · exact (htolled_u u.1 u.2).choose_spec.resolve_left h
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ heq
    have h1 : f u₁ = s(fA u₁.1 (htolled_u u₁.1 u₁.2).choose, fD u₁.1 (htolled_u u₁.1 u₁.2).choose) ∨
        f u₁ = s(fD u₁.1 (htolled_u u₁.1 u₁.2).choose, fB u₁.1 (htolled_u u₁.1 u₁.2).choose) := by
      dsimp only [f]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have h2 : f u₂ = s(fA u₂.1 (htolled_u u₂.1 u₂.2).choose, fD u₂.1 (htolled_u u₂.1 u₂.2).choose) ∨
        f u₂ = s(fD u₂.1 (htolled_u u₂.1 u₂.2).choose, fB u₂.1 (htolled_u u₂.1 u₂.2).choose) := by
      dsimp only [f]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    rw [heq] at h1
    rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2' <;>
      (rw [h1'] at h2'; rw [Sym2.eq_iff] at h2'; rcases h2' with ⟨ha, hb⟩ | ⟨ha, hb⟩)
    all_goals apply Subtype.ext
    · exact (block_inj (B := hsBlock sets.length) (r₁ := 2) (r₂ := 2) (by omega) (by omega)
        (congrArg Fin.val hb)).1
    · exfalso; exact absurd ((block_inj (B := hsBlock sets.length) (r₁ := 0) (r₂ := 2)
        (by omega) (by omega) (by simpa using congrArg Fin.val ha)).2) (by omega)
    · exfalso; exact absurd ((block_inj (B := hsBlock sets.length) (r₁ := 0) (r₂ := 2)
        (by omega) (by omega) (by simpa using congrArg Fin.val ha)).2) (by omega)
    · exfalso; exact absurd ((block_inj (B := hsBlock sets.length) (r₁ := 0) (r₂ := 1)
        (by omega) (by omega) (by simpa using congrArg Fin.val ha)).2) (by omega)
    · exfalso; exact absurd ((block_inj (B := hsBlock sets.length) (r₁ := 2) (r₂ := 0)
        (by omega) (by omega) (by simpa using congrArg Fin.val ha)).2) (by omega)
    · exfalso; exact absurd ((block_inj (B := hsBlock sets.length) (r₁ := 1) (r₂ := 0)
        (by omega) (by omega) (by simpa using congrArg Fin.val hb)).2) (by omega)
    · exact (block_inj (B := hsBlock sets.length) (r₁ := 2) (r₂ := 2) (by omega) (by omega)
        (congrArg Fin.val ha)).1
    · exfalso; exact absurd ((block_inj (B := hsBlock sets.length) (r₁ := 2) (r₂ := 1)
        (by omega) (by omega) (congrArg Fin.val ha)).2) (by omega)
  have hcard : A.attach.card ≤ (Γ.tolledEdges θ).card := by
    calc A.attach.card = (A.attach.image f).card :=
          (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (Γ.tolledEdges θ).card := Finset.card_le_card fun e he => by
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 he; exact hf_mem u
  rw [Finset.card_attach, hA_card] at hcard
  rwa [Γ.tolledCount_eq_card]

/-! ### Exact Decision Equivalences for `hittingSetToMINTB` and `hittingSetToSocialOpt` -/

private theorem exists_min_hittingSet {n : ℕ} {sets : List (List ℕ)}
    (hval : ∀ C ∈ sets, ∃ u ∈ C, u < n) :
    ∃ X : Finset ℕ, (∀ u ∈ X, u < n) ∧ (∀ C ∈ sets, ∃ u ∈ X, u ∈ C) ∧
      ∀ X' : Finset ℕ, (∀ u ∈ X', u < n) → (∀ C ∈ sets, ∃ u ∈ X', u ∈ C) →
        X.card ≤ X'.card := by
  classical
  let valid : Finset (Finset ℕ) :=
    (Finset.range n).powerset.filter fun X => ∀ C ∈ sets, ∃ u ∈ X, u ∈ C
  have hne : valid.Nonempty := ⟨Finset.range n, Finset.mem_filter.2
    ⟨Finset.mem_powerset_self _, fun C hC => by
      obtain ⟨u, huC, hun⟩ := hval C hC; exact ⟨u, Finset.mem_range.2 hun, huC⟩⟩⟩
  obtain ⟨X, hXmem, hXmin⟩ := Finset.exists_min_image valid Finset.card hne
  obtain ⟨hXsub, hXhit⟩ := Finset.mem_filter.1 hXmem
  refine ⟨X, fun u hu => Finset.mem_range.1 (Finset.mem_powerset.1 hXsub hu), hXhit,
    fun X' hX'lt hX'hit => hXmin X' (Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 fun u hu => Finset.mem_range.2 (hX'lt u hu), hX'hit⟩)⟩

/-- Exact reduction correctness for **Atomic MINTB**:
`hittingSetToMINTB x ∈ AtomicMINTB ↔ x ∈ HittingSet`. -/
theorem hittingSetToMINTB_mem_iff (x : HittingSetInstance) :
    hittingSetToMINTB x ∈ AtomicMINTB ↔ x ∈ HittingSet := by
  rw [hittingSetToMINTB_eq_ite]
  split_ifs with hval
  · have hval' := (hsValid_eq_true_iff x).1 hval
    have hwf := hsGame_wellFormed x hval
    obtain ⟨Xmin, hXmin_lt, hXmin_hit, hXmin_min⟩ := exists_min_hittingSet hval'
    constructor
    · rintro ⟨hwf', S, θ, hopt, himp, hcnt⟩
      have hge := hsGame_socialOptimum_tolledCount_ge hval' hwf' Xmin hXmin_lt hXmin_hit hXmin_min
        S θ hopt himp
      exact ⟨Xmin, hXmin_lt, le_trans hge hcnt, hXmin_hit⟩
    · rintro ⟨X, hXlt, hXcard, hXhit⟩
      refine ⟨hwf, hsState hwf Xmin hXmin_lt hXmin_hit, hsToll Xmin, ?_, ?_, ?_⟩
      · intro S'
        rw [hsState_socialCost]
        exact hsGame_socialCost_ge_of_minHS hval' hwf Xmin.card hXmin_min S'
      · exact hsToll_implements_of_minHS hwf Xmin hXmin_lt hXmin_hit hXmin_min
      · exact le_trans (hsToll_tolledCount_le hwf Xmin hXmin_lt)
          (le_trans (hXmin_min X hXlt hXhit) hXcard)
  · constructor
    · intro h; exact absurd h forcedTriangleGame_not_mem_atomicMINTB
    · rintro ⟨X, hXlt, _, hXhit⟩
      exfalso
      apply hval
      rw [hsValid_eq_true_iff]
      intro C hC
      obtain ⟨u, huX, huC⟩ := hXhit C hC
      exact ⟨u, huC, hXlt u huX⟩

/-- Exact reduction correctness for **Social Optimum**:
`hittingSetToSocialOpt x ∈ SocialOptimumDecision ↔ x ∈ HittingSet`. -/
theorem hittingSetToSocialOpt_mem_iff (x : HittingSetInstance) :
    hittingSetToSocialOpt x ∈ SocialOptimumDecision ↔ x ∈ HittingSet := by
  rw [hittingSetToSocialOpt_eq_ite]
  split_ifs with hval
  · have hval' := (hsValid_eq_true_iff x).1 hval
    have hwf := hsGame_wellFormed x hval
    obtain ⟨Xmin, hXmin_lt, hXmin_hit, hXmin_min⟩ := exists_min_hittingSet hval'
    constructor
    · rintro ⟨hwf', S, hS⟩
      have hge := hsGame_socialCost_ge_of_minHS hval' hwf' Xmin.card hXmin_min S
      have hle_nat : Xmin.card ≤ x.bound := by
        have hcast : (20 * x.sets.length + 8 * x.numElements + Xmin.card : ℝ) ≤
            (20 * x.sets.length + 8 * x.numElements + x.bound : ℝ) := by
          have : ((20 * x.sets.length + 8 * x.numElements + x.bound : ℕ) : ℝ) =
              (20 * x.sets.length + 8 * x.numElements + x.bound : ℝ) := by push_cast; ring
          linarith
        have hle_r : (Xmin.card : ℝ) ≤ (x.bound : ℝ) := by linarith
        exact_mod_cast hle_r
      exact ⟨Xmin, hXmin_lt, hle_nat, hXmin_hit⟩
    · rintro ⟨X, hXlt, hXcard, hXhit⟩
      refine ⟨hwf, hsState hwf X hXlt hXhit, ?_⟩
      rw [hsState_socialCost]
      have hle : 20 * x.sets.length + 8 * x.numElements + X.card ≤
          20 * x.sets.length + 8 * x.numElements + x.bound := Nat.add_le_add_left hXcard _
      exact_mod_cast hle
  · constructor
    · intro h; exact absurd h forcedTriangleGame_not_mem_socialOptimum
    · rintro ⟨X, hXlt, _, hXhit⟩
      exfalso
      apply hval
      rw [hsValid_eq_true_iff]
      intro C hC
      obtain ⟨u, huX, huC⟩ := hXhit C hC
      exact ⟨u, huC, hXlt u huX⟩

end Papers.arxiv_1906_09865
