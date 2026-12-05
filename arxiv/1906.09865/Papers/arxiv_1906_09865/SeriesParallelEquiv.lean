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


public import Papers.arxiv_1906_09865.SeriesParallelForward
import Mathlib.Tactic.Linarith

/-!
# Section 4: Exact Decision Equivalence for `satToSPStateMINTB`

This module proves the backward implication and the exact decision equivalence
`satToSPStateMINTB φ ∈ SeriesParallelStateMINTB ↔ φ ∈ SAT`
for the series-parallel state-implementation reduction constructed in
`SeriesParallelReduction.lean` and analyzed in `SeriesParallelGraph.lean`,
`SeriesParallelCongestion.lean`, and `SeriesParallelForward.lean`.

## Main results

* `Papers.arxiv_1906_09865.satToSPStateMINTB_mem_iff`
-/

public section

namespace Papers.arxiv_1906_09865

open Cslib.Complexity Cslib.GameTheory Cslib.Logic.PL

/-! ### Backward Direction: `ψ.Satisfiable` Implies `≤ n` Tolls Implement `satSPState` -/

/-- Canonical `n`-toll vector induced by a truth assignment `σ`: tolls `a_i` by `1` if
`σ vars[i] = true`, else tolls `b_i` by `1`. -/
private noncomputable def satSPToll (vars : List ℕ) (ψ : CNF ℕ) (σ : ℕ → Bool) :
    TollVector (Fin (satSPGame vars ψ).numVertices) where
  toll e := by
    classical
    exact
      if ∃ (i : ℕ) (hi : i < vars.length),
          (σ (vars.getD i 0) = true ∧ e = eA vars ψ i hi) ∨
          (σ (vars.getD i 0) = false ∧ e = eB vars ψ i hi)
      then 1 else 0
  nonneg e := by classical dsimp only; split_ifs <;> norm_num

private theorem satSPToll_eA (vars : List ℕ) (ψ : CNF ℕ) (σ : ℕ → Bool)
    {i : ℕ} (hi : i < vars.length) :
    (satSPToll vars ψ σ).toll (eA vars ψ i hi) = if σ (vars.getD i 0) then 1 else 0 := by
  classical
  dsimp only [satSPToll]
  by_cases hσ : σ (vars.getD i 0) = true
  · rw [ite_eq_left_iff.2 (fun h => absurd hσ h)]
    rw [ite_eq_left_iff.2]
    intro h; exact absurd ⟨i, hi, Or.inl ⟨hσ, rfl⟩⟩ h
  · have hf : σ (vars.getD i 0) = false := Bool.eq_false_iff.2 hσ
    rw [ite_eq_right_iff.2 (fun h => absurd h hσ)]
    rw [ite_eq_right_iff.2]
    rintro ⟨i', hi', ⟨hσ', hEq⟩ | ⟨_, hEq⟩⟩
    · rw [Sym2.eq_iff] at hEq
      have heq : i = i' := by
        rcases hEq with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
          (have := congrArg Fin.val ha; dsimp only at this; grind)
      subst heq; exact absurd hσ' hσ
    · exact absurd hEq (sp_edge_vals_ne (by grind))

private theorem satSPToll_eB (vars : List ℕ) (ψ : CNF ℕ) (σ : ℕ → Bool)
    {i : ℕ} (hi : i < vars.length) :
    (satSPToll vars ψ σ).toll (eB vars ψ i hi) = if σ (vars.getD i 0) then 0 else 1 := by
  classical
  dsimp only [satSPToll]
  by_cases hσ : σ (vars.getD i 0) = true
  · rw [ite_eq_left_iff.2 (fun h => absurd hσ h)]
    rw [ite_eq_right_iff.2]
    rintro ⟨i', hi', ⟨_, hEq⟩ | ⟨hσ', hEq⟩⟩
    · exact absurd hEq (sp_edge_vals_ne (by grind))
    · rw [Sym2.eq_iff] at hEq
      have heq : i = i' := by
        rcases hEq with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
          (have := congrArg Fin.val ha; dsimp only at this; grind)
      subst heq; rw [hσ] at hσ'; exact Bool.noConfusion hσ'
  · have hf : σ (vars.getD i 0) = false := Bool.eq_false_iff.2 hσ
    rw [ite_eq_right_iff.2 (fun h => absurd h hσ)]
    rw [ite_eq_left_iff.2]
    intro h; exact absurd ⟨i, hi, Or.inr ⟨hf, rfl⟩⟩ h

private theorem satSPToll_zero_of_ne (vars : List ℕ) (ψ : CNF ℕ) (σ : ℕ → Bool)
    {e : Sym2 (Fin (satSPGame vars ψ).numVertices)}
    (hneA : ∀ (i : ℕ) (hi : i < vars.length), e ≠ eA vars ψ i hi)
    (hneB : ∀ (i : ℕ) (hi : i < vars.length), e ≠ eB vars ψ i hi) :
    (satSPToll vars ψ σ).toll e = 0 := by
  classical
  dsimp only [satSPToll]
  rw [ite_eq_right_iff.2]
  rintro ⟨i, hi, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
  · exact absurd rfl (hneA i hi)
  · exact absurd rfl (hneB i hi)

private theorem satSPToll_tolledCount_le (vars : List ℕ) (ψ : CNF ℕ) (σ : ℕ → Bool) :
    ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).tolledCount (satSPToll vars ψ σ) ≤
      vars.length := by
  let Γ := (satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)
  rw [Γ.tolledCount_eq_card]
  let f : Fin vars.length → Sym2 (Fin (satSPGame vars ψ).numVertices) := fun i =>
    if σ (vars.getD i.1 0) then eA vars ψ i.1 i.2 else eB vars ψ i.1 i.2
  have hsub : Γ.tolledEdges (satSPToll vars ψ σ) ⊆ Finset.univ.image f := by
    intro e he
    have hpos := (Γ.mem_tolledEdges_iff.1 he).2
    classical
    dsimp only [satSPToll] at hpos
    split_ifs at hpos with hex
    · obtain ⟨i, hi, ⟨hσ, rfl⟩ | ⟨hσ, rfl⟩⟩ := hex
      · exact Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, by dsimp only [f]; rw [hσ]; simp⟩
      · exact Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, by dsimp only [f]; rw [hσ]; simp⟩
    · linarith
  calc (Γ.tolledEdges (satSPToll vars ψ σ)).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin vars.length)).card := Finset.card_image_le
    _ = vars.length := Fintype.card_fin _

private theorem spVS_lt (vars : List ℕ) (ψ : CNF ℕ) :
    spVS < (satSPGame vars ψ).numVertices := by
  grind

private theorem spVD_lt (vars : List ℕ) (ψ : CNF ℕ) {k : ℕ} (hk : k ≤ ψ.length) :
    spVD k < (satSPGame vars ψ).numVertices := by
  grind

private theorem spVU_lt (vars : List ℕ) (ψ : CNF ℕ) {i : ℕ} (hi : i ≤ vars.length) :
    spVU ψ.length i < (satSPGame vars ψ).numVertices := by
  grind

private theorem spVZ_lt (vars : List ℕ) (ψ : CNF ℕ) :
    spVZ ψ.length vars.length < (satSPGame vars ψ).numVertices := by
  grind

private theorem spVT_lt (vars : List ℕ) (ψ : CNF ℕ) :
    spVT ψ.length vars.length < (satSPGame vars ψ).numVertices := by
  grind

private theorem sp_game_edge_ne {vars : List ℕ} {ψ : CNF ℕ} {a b c d : ℕ}
    {ha : a < (satSPGame vars ψ).numVertices} {hb : b < (satSPGame vars ψ).numVertices}
    {hc : c < (satSPGame vars ψ).numVertices} {hd : d < (satSPGame vars ψ).numVertices}
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    (s(⟨a, ha⟩, ⟨b, hb⟩) : Sym2 (Fin (satSPGame vars ψ).numVertices)) ≠ s(⟨c, hc⟩, ⟨d, hd⟩) :=
  sp_edge_vals_ne hne

private theorem walk_append_support_tail {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).support = p.support ++ q.support.tail := by
  induction p with
  | nil => cases q <;> rfl
  | cons _ _ ih => simp [SimpleGraph.Walk.support_cons, ih]

/-! #### Cut Lemmas for Arbitrary Simple `s → t` Paths in `satSPGame` -/

private theorem satSPGame_adj_vS (vars : List ℕ) (ψ : CNF ℕ)
    {b : Fin (satSPGame vars ψ).numVertices}
    (hadj : (satSPGame vars ψ).toSimpleGraph.Adj
      ⟨spVS, by grind⟩ b) :
    b.1 = spVZ ψ.length vars.length ∨ ∃ k ≤ ψ.length, b.1 = spVD k := by
  rw [satSPGame_adj_iff] at hadj
  rcases hadj with (h | h) | (⟨_, h2⟩ | ⟨_, h2⟩) | (⟨h1, _⟩ | ⟨_, h2⟩)
  · rcases h with ⟨_, h1, h2⟩ | ⟨h1, _, _⟩ | ⟨i, _, hb⟩
    · exact Or.inr ⟨b.1 - 1, by grind, by grind⟩
    · grind
    · rcases hb with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
        ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (dsimp only at h1; grind)
  · rcases h with ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨i, _, hb⟩
    · grind
    · grind
    · rcases hb with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
        ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        (dsimp only at h2; grind)
  · exact Or.inl h2
  · grind
  · grind
  · grind

private theorem satSPGame_adj_vD (vars : List ℕ) (ψ : CNF ℕ) {k : ℕ} (hk : k ≤ ψ.length)
    {b : Fin (satSPGame vars ψ).numVertices}
    (hadj : (satSPGame vars ψ).toSimpleGraph.Adj
      ⟨spVD k, by grind⟩ b) :
    b.1 = spVS ∨ b.1 = spVU ψ.length 0 := by
  rw [satSPGame_adj_iff] at hadj
  rcases hadj with (h | h) | (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨h1, _⟩ | ⟨_, h2⟩)
  · rcases h with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨i, _, hb⟩
    · grind
    · grind
    · rcases hb with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
        ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (dsimp only at h1; grind)
  · rcases h with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨i, _, hb⟩
    · exact Or.inl h1
    · exact Or.inr h1
    · rcases hb with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
        ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        (dsimp only at h2; grind)
  · grind
  · grind
  · grind
  · grind

private theorem satSPGame_adj_vZ (vars : List ℕ) (ψ : CNF ℕ)
    {b : Fin (satSPGame vars ψ).numVertices}
    (hadj : (satSPGame vars ψ).toSimpleGraph.Adj
      ⟨spVZ ψ.length vars.length, by grind⟩ b) :
    b.1 = spVS ∨ b.1 = spVT ψ.length vars.length := by
  rw [satSPGame_adj_iff] at hadj
  rcases hadj with (h | h) | (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨_, h2⟩ | ⟨_, h2⟩)
  · rcases h with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨i, hi, hb⟩
    · grind
    · grind
    · rcases hb with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
        ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (dsimp only at h1; grind)
  · rcases h with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨i, hi, hb⟩
    · grind
    · grind
    · rcases hb with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
        ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        (dsimp only at h2; grind)
  · grind
  · exact Or.inl h1
  · exact Or.inr h2
  · grind

private theorem satSPGame_not_mem_vZ_of_u0_path (vars : List ℕ) (ψ : CNF ℕ)
    {w : (satSPGame vars ψ).toSimpleGraph.Walk
      ⟨spVU ψ.length 0, by grind⟩
      ⟨spVT ψ.length vars.length, by grind⟩}
    (hw : w.IsPath)
    (hnoS : ⟨spVS, by grind⟩ ∉ w.support) :
    ⟨spVZ ψ.length vars.length, spVZ_lt vars ψ⟩ ∉ w.support := by
  intro hvZ
  let vZ : Fin (satSPGame vars ψ).numVertices := ⟨spVZ ψ.length vars.length, spVZ_lt vars ψ⟩
  let vT : Fin (satSPGame vars ψ).numVertices :=
    ⟨spVT ψ.length vars.length, by grind⟩
  let u0 : Fin (satSPGame vars ψ).numVertices :=
    ⟨spVU ψ.length 0, by grind⟩
  let w1 := w.takeUntil vZ hvZ
  let w2 := w.dropUntil vZ hvZ
  have hneZu : vZ ≠ u0 := by
    intro h; have := congrArg Fin.val h; dsimp only [vZ, u0] at this
    grind
  obtain ⟨x, hadj_x, wr, hrev⟩ := walk_ne_cases hneZu w1.reverse
  rcases satSPGame_adj_vZ vars ψ hadj_x with hxS | hxT
  · have hx_mem : x ∈ w1.support := by
      have : x ∈ w1.reverse.support := by
        rw [hrev, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support wr)
      simpa using this
    have hsub := SimpleGraph.Walk.support_takeUntil_subset_support w hvZ
    have hx_eq : x = ⟨spVS, by grind⟩ := Fin.ext hxS
    exact hnoS (hsub (hx_eq ▸ hx_mem))
  · have hx_eq : x = vT := Fin.ext hxT
    have hvT_in_w1 : vT ∈ w1.support := by
      have : x ∈ w1.reverse.support := by
        rw [hrev, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support wr)
      rw [hx_eq] at this
      simpa using this
    have hspec := SimpleGraph.Walk.take_spec w hvZ
    have hsup : w.support = w1.support ++ w2.support.tail := by
      rw [← hspec, walk_append_support_tail]
    have hvT_in_tail : vT ∈ w2.support.tail := by
      have hneZt : vZ ≠ vT := by
        intro h; have := congrArg Fin.val h; dsimp only [vZ, vT] at this
        grind
      obtain ⟨y, _, w2', hw2⟩ := walk_ne_cases hneZt w2
      rw [hw2, SimpleGraph.Walk.support_cons, List.tail_cons]
      exact SimpleGraph.Walk.end_mem_support w2'
    have hnd := hw.support_nodup
    rw [hsup, List.nodup_append] at hnd
    exact hnd.2.2 vT hvT_in_w1 vT hvT_in_tail rfl

private theorem satSPGame_cutA (vars : List ℕ) (ψ : CNF ℕ) {i : ℕ} (hi : i < vars.length)
    {a b : Fin (satSPGame vars ψ).numVertices}
    (ha : a.1 ≤ spVU ψ.length i) (hb : ¬ b.1 ≤ spVU ψ.length i)
    (haS : a.1 ≠ spVS) (hbZ : b.1 ≠ spVZ ψ.length vars.length)
    (hadj : (satSPGame vars ψ).toSimpleGraph.Adj a b) :
    s(a, b) = eA vars ψ i hi ∨ s(a, b) = eAlpha1 vars ψ i hi ∨ s(a, b) = eGamma1 vars ψ i hi := by
  rw [satSPGame_adj_iff] at hadj
  rcases hadj with (h | h) | (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)
  · rcases h with ⟨h1, _, _⟩ | ⟨_, _, h2⟩ | ⟨r, hr, hblk⟩
    · exact absurd h1 haS
    · grind
    · rcases hblk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hri : r = i := by grind
        subst hri; exact Or.inl (by congr 1 <;> exact Fin.ext ‹_›)
      · have hri : r = i := by grind
        subst hri; exact Or.inr (Or.inl (by congr 1 <;> exact Fin.ext ‹_›))
      · grind
      · grind
      · grind
      · grind
      · have hri : r = i := by grind
        subst hri; exact Or.inr (Or.inr (by congr 1 <;> exact Fin.ext ‹_›))
      · grind
  · rcases h with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨r, hr, hblk⟩
    · grind
    · grind
    · rcases hblk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (grind)
  · exact absurd h1 haS
  · grind
  · grind
  · exact absurd h1 hbZ

private theorem satSPGame_cutB (vars : List ℕ) (ψ : CNF ℕ) {i : ℕ} (hi : i < vars.length)
    {a b : Fin (satSPGame vars ψ).numVertices}
    (ha : a.1 ≤ spVAlpha ψ.length i) (hb : ¬ b.1 ≤ spVAlpha ψ.length i)
    (haS : a.1 ≠ spVS) (hbZ : b.1 ≠ spVZ ψ.length vars.length)
    (hadj : (satSPGame vars ψ).toSimpleGraph.Adj a b) :
    s(a, b) = eB vars ψ i hi ∨ s(a, b) = eBeta1 vars ψ i hi ∨ s(a, b) = eGamma1 vars ψ i hi := by
  rw [satSPGame_adj_iff] at hadj
  rcases hadj with (h | h) | (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)
  · rcases h with ⟨h1, _, _⟩ | ⟨_, _, h2⟩ | ⟨r, hr, hblk⟩
    · exact absurd h1 haS
    · grind
    · rcases hblk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · grind
      · grind
      · grind
      · have hri : r = i := by grind
        subst hri; exact Or.inl (by congr 1 <;> exact Fin.ext ‹_›)
      · have hri : r = i := by grind
        subst hri; exact Or.inr (Or.inl (by congr 1 <;> exact Fin.ext ‹_›))
      · grind
      · have hri : r = i := by grind
        subst hri; exact Or.inr (Or.inr (by congr 1 <;> exact Fin.ext ‹_›))
      · grind
  · rcases h with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨r, hr, hblk⟩
    · grind
    · grind
    · rcases hblk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (grind)
  · exact absurd h1 haS
  · grind
  · grind
  · exact absurd h1 hbZ

private theorem satSPToll_eGamma1 (vars : List ℕ) (ψ : CNF ℕ) (σ : ℕ → Bool)
    {i : ℕ} (hi : i < vars.length) : (satSPToll vars ψ σ).toll (eGamma1 vars ψ i hi) = 0 :=
  satSPToll_zero_of_ne vars ψ σ
    (fun _ _ => sp_game_edge_ne (by grind)) (fun _ _ => sp_game_edge_ne (by grind))

private theorem satSPToll_eGamma2 (vars : List ℕ) (ψ : CNF ℕ) (σ : ℕ → Bool)
    {i : ℕ} (hi : i < vars.length) : (satSPToll vars ψ σ).toll (eGamma2 vars ψ i hi) = 0 :=
  satSPToll_zero_of_ne vars ψ σ
    (fun _ _ => sp_game_edge_ne (by grind)) (fun _ _ => sp_game_edge_ne (by grind))

private theorem satSPToll_eDU (vars : List ℕ) (ψ : CNF ℕ) (σ : ℕ → Bool)
    {r : ℕ} (hr : r ≤ ψ.length) : (satSPToll vars ψ σ).toll (eDU vars ψ r hr) = 0 :=
  satSPToll_zero_of_ne vars ψ σ
    (fun _ _ => sp_game_edge_ne (by grind)) (fun _ _ => sp_game_edge_ne (by grind))

private theorem satSPToll_eSD (vars : List ℕ) (ψ : CNF ℕ) (σ : ℕ → Bool)
    {r : ℕ} (hr : r ≤ ψ.length) : (satSPToll vars ψ σ).toll (eSD vars ψ r hr) = 0 :=
  satSPToll_zero_of_ne vars ψ σ
    (fun _ _ => sp_game_edge_ne (by grind)) (fun _ _ => sp_game_edge_ne (by grind))

private theorem satSPToll_eAlpha1 (vars : List ℕ) (ψ : CNF ℕ) (σ : ℕ → Bool)
    {i : ℕ} (hi : i < vars.length) : (satSPToll vars ψ σ).toll (eAlpha1 vars ψ i hi) = 0 :=
  satSPToll_zero_of_ne vars ψ σ
    (fun _ _ => sp_game_edge_ne (by grind)) (fun _ _ => sp_game_edge_ne (by grind))

private theorem satSPToll_eAlpha2 (vars : List ℕ) (ψ : CNF ℕ) (σ : ℕ → Bool)
    {i : ℕ} (hi : i < vars.length) : (satSPToll vars ψ σ).toll (eAlpha2 vars ψ i hi) = 0 :=
  satSPToll_zero_of_ne vars ψ σ
    (fun _ _ => sp_game_edge_ne (by grind)) (fun _ _ => sp_game_edge_ne (by grind))

private theorem satSPToll_eBeta1 (vars : List ℕ) (ψ : CNF ℕ) (σ : ℕ → Bool)
    {i : ℕ} (hi : i < vars.length) : (satSPToll vars ψ σ).toll (eBeta1 vars ψ i hi) = 0 :=
  satSPToll_zero_of_ne vars ψ σ
    (fun _ _ => sp_game_edge_ne (by grind)) (fun _ _ => sp_game_edge_ne (by grind))

private theorem satSPToll_eBeta2 (vars : List ℕ) (ψ : CNF ℕ) (σ : ℕ → Bool)
    {i : ℕ} (hi : i < vars.length) : (satSPToll vars ψ σ).toll (eBeta2 vars ψ i hi) = 0 :=
  satSPToll_zero_of_ne vars ψ σ
    (fun _ _ => sp_game_edge_ne (by grind)) (fun _ _ => sp_game_edge_ne (by grind))

private theorem sp_eSD0_not_mem_pC (vars : List ℕ) (ψ : CNF ℕ) {j : ℕ} (hj : j < ψ.length) :
    eSD vars ψ 0 (Nat.zero_le _) ∉
      ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).pathEdges
        (satSPState vars ψ (spPC vars ψ j hj)) := by
  intro hm
  rw [satSPState_mem_pC_iff] at hm
  rcases hm with h | h | ⟨i, hi, h | h⟩
  · exact sp_edge_vals_ne (by grind) h
  · exact sp_edge_vals_ne (by grind) h
  · split_ifs at h
    · exact sp_edge_vals_ne (by grind) h
    · rcases h with h | h
      · exact sp_edge_vals_ne (by grind) h
      · exact sp_edge_vals_ne (by grind) h
  · split_ifs at h
    · exact sp_edge_vals_ne (by grind) h
    · rcases h with h | h
      · exact sp_edge_vals_ne (by grind) h
      · exact sp_edge_vals_ne (by grind) h

private theorem sp_gab_choice_inj (vars : List ℕ) (ψ : CNF ℕ)
    (f : Fin vars.length → Sym2 (Fin (satSPGame vars ψ).numVertices))
    (hf : ∀ i, f i = eGamma1 vars ψ i.1 i.2 ∨ f i = eA vars ψ i.1 i.2 ∨
      f i = eB vars ψ i.1 i.2) :
    Function.Injective f := by
  intro i₁ i₂ heq
  have h1 := hf i₁
  have h2 := hf i₂
  rw [heq] at h1
  rcases h1 with h1' | h1' | h1' <;> rcases h2 with h2' | h2' | h2'
  · rw [h1', Sym2.eq_iff] at h2'
    rcases h2' with ⟨ha, _⟩ | ⟨ha, _⟩ <;> (have := congrArg Fin.val ha; exact Fin.ext (by grind))
  · rw [h1'] at h2'; exact absurd h2' (sp_edge_vals_ne (by grind))
  · rw [h1'] at h2'; exact absurd h2' (sp_edge_vals_ne (by grind))
  · rw [h1'] at h2'; exact absurd h2' (sp_edge_vals_ne (by grind))
  · rw [h1', Sym2.eq_iff] at h2'
    rcases h2' with ⟨ha, _⟩ | ⟨ha, _⟩ <;> (have := congrArg Fin.val ha; exact Fin.ext (by grind))
  · rw [h1'] at h2'; exact absurd h2' (sp_edge_vals_ne (by grind))
  · rw [h1'] at h2'; exact absurd h2' (sp_edge_vals_ne (by grind))
  · rw [h1'] at h2'; exact absurd h2' (sp_edge_vals_ne (by grind))
  · rw [h1', Sym2.eq_iff] at h2'
    rcases h2' with ⟨ha, _⟩ | ⟨ha, _⟩ <;> (have := congrArg Fin.val ha; exact Fin.ext (by grind))

private theorem sp_eSD_ne_gab (vars : List ℕ) (ψ : CNF ℕ) {j i : ℕ}
    (hj : j < ψ.length) (hi : i < vars.length)
    {e : Sym2 (Fin (satSPGame vars ψ).numVertices)}
    (he : e = eGamma1 vars ψ i hi ∨ e = eA vars ψ i hi ∨ e = eB vars ψ i hi) :
    eSD vars ψ (j + 1) (by omega) ≠ e := by
  rcases he with rfl | rfl | rfl <;> exact sp_edge_vals_ne (by grind)

private theorem satSP_of_sat {ψ : CNF ℕ}
    (hne : ψ ≠ []) (hnoEmpty : ∀ c ∈ ψ, c ≠ [])
    (hnt : ∀ c ∈ ψ, isTautClause c = false)
    (hsat : ψ.Satisfiable) :
    ∃ θ : TollVector (Fin (satSPGame ψ.distinctVars ψ).numVertices),
      ((satSPGame ψ.distinctVars ψ).toGame (satSPGame_wellFormed ψ.distinctVars ψ)).ImplementsState
        θ (satSPState ψ.distinctVars ψ) ∧
      ((satSPGame ψ.distinctVars ψ).toGame (satSPGame_wellFormed ψ.distinctVars ψ)).tolledCount θ ≤
        ψ.distinctVars.length := by
  set vars := ψ.distinctVars
  set n := vars.length
  set m := ψ.length
  obtain ⟨σ, hσ⟩ := hsat
  let Γ := (satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)
  let S := satSPState vars ψ
  let θ := satSPToll vars ψ σ
  have hn_pos : 1 ≤ n := by
    cases hψ : ψ with
    | nil => exact absurd hψ hne
    | cons c cs =>
      have hc_ne : c ≠ [] := hnoEmpty c (hψ ▸ List.mem_cons_self)
      cases hc : c with
      | nil => exact absurd hc hc_ne
      | cons lit ls =>
        have hv : lit.1 ∈ vars := (CNF.mem_distinctVars).2
          (CNF.mem_vars.2 ⟨c, hψ ▸ List.mem_cons_self, lit.2, hc ▸ List.mem_cons_self⟩)
        have hlen := List.length_pos_of_mem hv
        omega
  have hM_gt : (n : ℝ) < (spBigM n : ℝ) := by
    have : n < spBigM n := by grind
    exact_mod_cast this
  refine ⟨θ, ?_, satSPToll_tolledCount_le vars ψ σ⟩
  rw [implementsState_iff]
  intro r p'
  let S' : Γ.State := Function.update S r p'
  -- Step 1: Upper bound on player `r`'s current cost under `(Γ.withTolls θ, S)`
  have hcur_pW : ∀ (k : ℕ) (hk : k < n),
      (Γ.withTolls θ).playerCost (spPW vars ψ k hk) S = 1 := by
    intro k hk
    rw [AtomicNetworkCongestionGame.withTolls_playerCost]
    have hmem_g1 : eGamma1 vars ψ k hk ∈ Γ.pathEdges (S (spPW vars ψ k hk)) :=
      (satSPState_mem_pW_iff vars ψ hk _).2 (Or.inr (Or.inr ⟨k, hk, by simp⟩))
    rw [← Finset.add_sum_erase _ _ hmem_g1]
    have hg1 : Γ.latency (eGamma1 vars ψ k hk) (Γ.congestion S (eGamma1 vars ψ k hk)) +
        θ.toll (eGamma1 vars ψ k hk) = 1 := by
      dsimp only [θ]
      rw [satSPGame_lat_u_gamma vars ψ hk, satSPToll_eGamma1 vars ψ σ hk]
      norm_num
    have hrest : ∑ e ∈ (Γ.pathEdges (S (spPW vars ψ k hk))).erase (eGamma1 vars ψ k hk),
        (Γ.latency e (Γ.congestion S e) + θ.toll e) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      obtain ⟨hne_g1, hmem_e⟩ := Finset.mem_erase.1 he
      rw [satSPState_mem_pW_iff] at hmem_e
      dsimp only [θ]
      rcases hmem_e with rfl | rfl | ⟨i, hi, h⟩
      · rw [satSPState_congestion_s_d0, satSPGame_lat_s_d0,
          EncodedLatency.eval_threshold_le le_rfl, satSPToll_eSD vars ψ σ (Nat.zero_le _)]
        norm_num
      · rw [satSPGame_lat_d_u0 vars ψ (Nat.zero_le _), satSPToll_eDU vars ψ σ (Nat.zero_le _)]
        norm_num
      · split_ifs at h with hik
        · subst hik
          rcases h with rfl | rfl
          · exact absurd rfl hne_g1
          · rw [satSPGame_lat_gamma_u1 vars ψ hi, satSPToll_eGamma2 vars ψ σ hi]
            norm_num
        · rcases h with rfl | rfl | rfl | rfl
          · rw [satSPState_congestion_alpha vars ψ hi, satSPGame_lat_u_alpha vars ψ hi,
              EncodedLatency.eval_threshold_le le_rfl, satSPToll_eAlpha1 vars ψ σ hi]
            norm_num
          · rw [satSPGame_lat_alpha_w vars ψ hi, satSPToll_eAlpha2 vars ψ σ hi]
            norm_num
          · rw [satSPState_congestion_beta vars ψ hi, satSPGame_lat_w_beta vars ψ hi,
              EncodedLatency.eval_threshold_le le_rfl, satSPToll_eBeta1 vars ψ σ hi]
            norm_num
          · rw [satSPGame_lat_beta_u1 vars ψ hi, satSPToll_eBeta2 vars ψ σ hi]
            norm_num
    rw [hg1, hrest, add_zero]
  -- Helper: cost of clause player `q_j` in `S`
  have hcur_pC_eq : ∀ (j : ℕ) (hj : j < m),
      let falsFin : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
        (clauseHasNeg ψ[j] vars[i.1] = true ∧ σ vars[i.1] = true) ∨
        (clauseHasPos ψ[j] vars[i.1] = true ∧ σ vars[i.1] = false)
      (Γ.withTolls θ).playerCost (spPC vars ψ j hj) S =
        ((n + 1 - clauseEffLen vars ψ[j] : ℕ) : ℝ) + (falsFin.card : ℝ) ∧
      (Γ.withTolls θ).playerCost (spPC vars ψ j hj) S ≤ (n : ℝ) := by
    intro j hj
    have hc_getD : ψ.getD j [] = ψ[j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    let falsFin : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
      (clauseHasNeg ψ[j] vars[i.1] = true ∧ σ vars[i.1] = true) ∨
      (clauseHasPos ψ[j] vars[i.1] = true ∧ σ vars[i.1] = false)
    let fEdge : Fin n → Sym2 (Fin (satSPGame vars ψ).numVertices) := fun i =>
      if σ vars[i.1] then eA vars ψ i.1 i.2 else eB vars ψ i.1 i.2
    have hf_inj : Function.Injective fEdge :=
      sp_gab_choice_inj vars ψ fEdge fun i => by
        dsimp only [fEdge]; split_ifs <;> simp
    let Tset := insert (eSD vars ψ (j + 1) (by omega)) (falsFin.image fEdge)
    have hTsub : Tset ⊆ Γ.pathEdges (S (spPC vars ψ j hj)) := by
      refine Finset.insert_subset_iff.2 ⟨(satSPState_mem_pC_iff vars ψ hj _).2 (Or.inl rfl), ?_⟩
      intro e he
      obtain ⟨i, hi_f, rfl⟩ := Finset.mem_image.1 he
      have hf := (Finset.mem_filter.1 hi_f).2
      have hv_getD : vars.getD i.1 0 = vars[i.1] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
      rw [satSPState_mem_pC_iff]
      right; right; refine ⟨i.1, i.2, ?_⟩
      rw [hc_getD, hv_getD]
      rcases hf with ⟨hneg, hσt⟩ | ⟨hpos, hσf⟩
      · exact Or.inl (by simp [fEdge, hneg, hσt])
      · exact Or.inr (by simp [fEdge, hpos, hσf])
    have hsd_not : eSD vars ψ (j + 1) (by omega) ∉ falsFin.image fEdge := by
      intro hmem; obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.1 hmem
      exact sp_eSD_ne_gab vars ψ hj i.2
        (by dsimp only [fEdge]; split_ifs <;> simp) hi_eq.symm
    have hzero_out : ∀ e ∈ Γ.pathEdges (S (spPC vars ψ j hj)), e ∉ Tset →
        Γ.latency e (Γ.congestion S e) + θ.toll e = 0 := by
      intro e he hnot
      rw [satSPState_mem_pC_iff] at he
      dsimp only [θ]
      rcases he with rfl | rfl | ⟨i, hi, h | h⟩
      · exact absurd (Finset.mem_insert_self _ _) hnot
      · rw [satSPGame_lat_d_u0 vars ψ (by omega), satSPToll_eDU vars ψ σ (by omega)]
        norm_num
      · have hv_getD : vars.getD i 0 = vars[i] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        split_ifs at h with hneg
        · subst h
          rw [satSPGame_lat_u_w vars ψ hi, satSPToll_eA vars ψ σ hi, hv_getD]
          rw [hc_getD, hv_getD] at hneg
          have hσf : σ vars[i] ≠ true := fun hσt =>
            hnot (Finset.mem_insert_of_mem (Finset.mem_image.2
              ⟨⟨i, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ⟨hneg, hσt⟩⟩,
                by simp [fEdge, hσt]⟩))
          rw [ite_eq_right_iff.2 (fun h => absurd h hσf)]; norm_num
        · rcases h with rfl | rfl
          · rw [satSPState_congestion_alpha vars ψ hi, satSPGame_lat_u_alpha vars ψ hi,
              EncodedLatency.eval_threshold_le le_rfl, satSPToll_eAlpha1 vars ψ σ hi]
            norm_num
          · rw [satSPGame_lat_alpha_w vars ψ hi, satSPToll_eAlpha2 vars ψ σ hi]
            norm_num
      · have hv_getD : vars.getD i 0 = vars[i] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        split_ifs at h with hpos
        · subst h
          rw [satSPGame_lat_w_u1 vars ψ hi, satSPToll_eB vars ψ σ hi, hv_getD]
          rw [hc_getD, hv_getD] at hpos
          have hσt : σ vars[i] = true := by
            by_contra hnt'
            have hσf : σ vars[i] = false := Bool.eq_false_iff.2 hnt'
            exact hnot (Finset.mem_insert_of_mem (Finset.mem_image.2
              ⟨⟨i, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr ⟨hpos, hσf⟩⟩,
                by simp [fEdge, hσf]⟩))
          rw [ite_eq_left_iff.2 (fun h => absurd hσt h)]; norm_num
        · rcases h with rfl | rfl
          · rw [satSPState_congestion_beta vars ψ hi, satSPGame_lat_w_beta vars ψ hi,
              EncodedLatency.eval_threshold_le le_rfl, satSPToll_eBeta1 vars ψ σ hi]
            norm_num
          · rw [satSPGame_lat_beta_u1 vars ψ hi, satSPToll_eBeta2 vars ψ σ hi]
            norm_num
    have hcost_eq : (Γ.withTolls θ).playerCost (spPC vars ψ j hj) S =
        ((n + 1 - clauseEffLen vars ψ[j] : ℕ) : ℝ) + (falsFin.card : ℝ) := by
      rw [AtomicNetworkCongestionGame.withTolls_playerCost]
      rw [← Finset.sum_subset hTsub hzero_out]
      dsimp only [Tset]
      rw [Finset.sum_insert hsd_not, Finset.sum_image (fun a _ b _ h => hf_inj h)]
      have hsd_val : Γ.latency (eSD vars ψ (j + 1) (by omega))
            (Γ.congestion S (eSD vars ψ (j + 1) (by omega))) +
          θ.toll (eSD vars ψ (j + 1) (by omega)) =
          ((n + 1 - clauseEffLen vars ψ[j] : ℕ) : ℝ) := by
        dsimp only [θ]
        rw [satSPState_congestion_s_dj vars ψ hj, satSPGame_lat_s_dj vars ψ hj, hc_getD,
          EncodedLatency.eval_threshold_le le_rfl, satSPToll_eSD vars ψ σ (by omega)]
        norm_num; rfl
      have hsum_ones : ∑ i ∈ falsFin, (Γ.latency (fEdge i) (Γ.congestion S (fEdge i)) +
          θ.toll (fEdge i)) = (falsFin.card : ℝ) := by
        calc ∑ i ∈ falsFin, (Γ.latency (fEdge i) (Γ.congestion S (fEdge i)) + θ.toll (fEdge i))
            = ∑ _i ∈ falsFin, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun i hi_f => ?_
              have hf := (Finset.mem_filter.1 hi_f).2
              have hv_getD : vars.getD i.1 0 = vars[i.1] := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
              dsimp only [θ]
              rcases hf with ⟨_, hσt⟩ | ⟨_, hσf⟩
              · dsimp only [fEdge]
                rw [ite_eq_left_iff.2 (fun h => absurd hσt h), satSPGame_lat_u_w vars ψ i.2,
                  satSPToll_eA vars ψ σ i.2, hv_getD,
                  ite_eq_left_iff.2 (fun h => absurd hσt h)]; norm_num
              · dsimp only [fEdge]
                rw [ite_eq_right_iff.2 (fun h => by rw [hσf] at h; exact Bool.noConfusion h),
                  satSPGame_lat_w_u1 vars ψ i.2, satSPToll_eB vars ψ σ i.2, hv_getD,
                  ite_eq_right_iff.2 (fun h => by rw [hσf] at h; exact Bool.noConfusion h)]
                norm_num
          _ = (falsFin.card : ℝ) := by simp
      rw [hsd_val, hsum_ones]
    refine ⟨hcost_eq, ?_⟩
    -- Prove `falsFin.card + 1 ≤ clauseEffLen vars ψ[j]` using the satisfied literal in `ψ[j]`
    rw [CNF.eval_eq_true_iff] at hσ
    obtain ⟨⟨v, b⟩, hlit_mem, hσv⟩ := (Clause.eval_eq_true_iff σ ψ[j]).1
      (hσ ψ[j] (List.getElem_mem hj))
    have hv_in : v ∈ vars := (CNF.mem_distinctVars).2
      (CNF.mem_vars.2 ⟨ψ[j], List.getElem_mem hj, b, hlit_mem⟩)
    obtain ⟨i0, hi0, hv_eq⟩ := List.getElem_of_mem hv_in
    let occFin : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
      clauseHasPos ψ[j] vars[i.1] = true ∨ clauseHasNeg ψ[j] vars[i.1] = true
    have hocc_card : occFin.card = clauseEffLen vars ψ[j] := by
      rw [clauseEffLen_eq_length_filter, card_filter_list_eq_fin_card]
      congr 1; ext i
      simp [occFin, List.getD_eq_getElem?_getD]
    have hsub_occ : falsFin ⊆ occFin.erase ⟨i0, hi0⟩ := by
      intro i hi_f
      have hf := (Finset.mem_filter.1 hi_f).2
      have hin_occ : i ∈ occFin := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rcases hf with ⟨hneg, _⟩ | ⟨hpos, _⟩
        · exact Or.inr hneg
        · exact Or.inl hpos
      refine Finset.mem_erase.2 ⟨?_, hin_occ⟩
      intro heq
      have hveq : vars[i.1] = v := by subst heq; exact hv_eq
      have hnot_both := not_both_pos_neg_of_not_taut (hnt ψ[j] (List.getElem_mem hj)) v
      rcases hf with ⟨hneg, hσt⟩ | ⟨hpos, hσf⟩
      · rw [hveq] at hneg hσt
        cases b
        · rw [hσv] at hσt; exact Bool.noConfusion hσt
        · exact hnot_both ⟨(clauseHasPos_eq_true_iff _ _).2 hlit_mem, hneg⟩
      · rw [hveq] at hpos hσf
        cases b
        · exact hnot_both ⟨hpos, (clauseHasNeg_eq_true_iff _ _).2 hlit_mem⟩
        · rw [hσv] at hσf; exact Bool.noConfusion hσf
    have hi0_in : (⟨i0, hi0⟩ : Fin n) ∈ occFin := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [hv_eq]
      cases b
      · exact Or.inr ((clauseHasNeg_eq_true_iff _ _).2 hlit_mem)
      · exact Or.inl ((clauseHasPos_eq_true_iff _ _).2 hlit_mem)
    have hlt_card : falsFin.card + 1 ≤ clauseEffLen vars ψ[j] := by
      have h1 := Finset.card_le_card hsub_occ
      rw [Finset.card_erase_of_mem hi0_in, hocc_card] at h1
      have hpos_occ : 1 ≤ clauseEffLen vars ψ[j] := by
        rw [← hocc_card]; exact Finset.card_pos.2 ⟨⟨i0, hi0⟩, hi0_in⟩
      omega
    have heff_le : clauseEffLen vars ψ[j] ≤ n := List.length_filter_le _ _
    rw [hcost_eq]
    have hnat : (n + 1 - clauseEffLen vars ψ[j]) + falsFin.card ≤ n := by omega
    exact_mod_cast hnat
  -- Step 2: Inspect the first edge of `p'` leaving `spVS`
  have hcur_le_n : (Γ.withTolls θ).playerCost r S ≤ (n : ℝ) := by
    by_cases hr : r.1 < n
    · have hidx : r = spPW vars ψ r.1 hr := Fin.ext rfl
      rw [hidx, hcur_pW r.1 hr]; exact_mod_cast hn_pos
    · have hlt : r.1 < n + m := by have := r.2; simpa using this
      have hidx : r = spPC vars ψ (r.1 - n) (by omega) := Fin.ext (by dsimp only; omega)
      rw [hidx]; exact (hcur_pC_eq (r.1 - n) (by omega)).2
  let pc := pathCast
    (show Γ.source r = ⟨spVS, spVS_lt vars ψ⟩ from Fin.ext (by
      change ((satSPGame vars ψ).players[r]).1 = spVS; rw [satSPGame_players_symm]))
    (show Γ.sink r = ⟨spVT m n, spVT_lt vars ψ⟩ from Fin.ext (by
      change ((satSPGame vars ψ).players[r]).2 = spVT m n; rw [satSPGame_players_symm])) p'
  have hpc_edges : pc.1.edges = p'.1.edges := pathCast_edges _ _ _
  have hneST : (⟨spVS, spVS_lt vars ψ⟩ : Fin (satSPGame vars ψ).numVertices) ≠
      ⟨spVT m n, spVT_lt vars ψ⟩ := by
    intro h; have := congrArg Fin.val h; change 0 = m + 2 + 5 * n at this; omega
  obtain ⟨b1, hadj1, w1, hw1_eq, hw1_path⟩ := path_ne_cases hneST pc
  have hw1_edges : (SimpleGraph.Walk.cons hadj1 w1).edges = p'.1.edges := by
    rw [← hw1_eq]; exact hpc_edges
  have hfirst_mem : s(⟨spVS, spVS_lt vars ψ⟩, b1) ∈ Γ.pathEdges (S' r) := by
    dsimp only [S']; rw [Function.update_self, AtomicNetworkCongestionGame.mem_pathEdges_iff,
      ← hw1_edges]
    exact List.mem_cons_self
  rcases satSPGame_adj_vS vars ψ hadj1 with hbZ | ⟨kD, hkD, hbD⟩
  · -- Case 1: `p'` starts on bypass `s - z` (constant latency `n ≥ cost(r)`)
    have hb_eq : b1 = ⟨spVZ m n, spVZ_lt vars ψ⟩ := Fin.ext hbZ
    subst hb_eq
    have hle := latency_le_playerCost_of_mem (Γ.withTolls θ) S' r hfirst_mem
    change Γ.latency _ (Γ.congestion S' _) + θ.toll _ ≤ _ at hle
    rw [satSPGame_lat_s_z] at hle
    change (Γ.withTolls θ).playerCost r S ≤ (Γ.withTolls θ).playerCost r S'
    linarith [θ.nonneg s(⟨spVS, spVS_lt vars ψ⟩, ⟨spVZ m n, spVZ_lt vars ψ⟩)]
  · -- Case 2: `p'` starts on `s - vD kD`
    have hb_eq : b1 = ⟨spVD kD, spVD_lt vars ψ hkD⟩ := Fin.ext hbD
    subst hb_eq
    -- Step 2a: Extract second edge `vD kD → u_0` and tail `w2 : Walk u_0 vT`
    have hneDT : (⟨spVD kD, spVD_lt vars ψ hkD⟩ : Fin (satSPGame vars ψ).numVertices) ≠
        ⟨spVT m n, spVT_lt vars ψ⟩ := by
      intro h; have := congrArg Fin.val h; change 1 + kD = m + 2 + 5 * n at this; omega
    obtain ⟨b2, hadj2, w2, rfl⟩ := walk_ne_cases hneDT w1
    rcases satSPGame_adj_vD vars ψ hkD hadj2 with hb2S | hb2U0
    · exfalso
      have hnd := hw1_path.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
      have hb2_eq : b2 = ⟨spVS, spVS_lt vars ψ⟩ := Fin.ext hb2S
      exact hnd.1 (Or.inr (hb2_eq ▸ SimpleGraph.Walk.start_mem_support w2))
    · have hb2_eq : b2 = ⟨spVU m 0, spVU_lt vars ψ (Nat.zero_le _)⟩ := Fin.ext hb2U0
      subst hb2_eq
      have hw2_path : w2.IsPath := hw1_path.of_cons.of_cons
      have hnoS : ⟨spVS, spVS_lt vars ψ⟩ ∉ w2.support := by
        have hnd := hw1_path.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
        exact hnd.1.2
      have hnoZ := satSPGame_not_mem_vZ_of_u0_path vars ψ hw2_path hnoS
      have hw2_mem : ∀ e ∈ w2.edges, e ∈ Γ.pathEdges (S' r) := fun e he => by
        dsimp only [S']; rw [Function.update_self, AtomicNetworkCongestionGame.mem_pathEdges_iff,
          ← hw1_edges]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
      -- Helper: any non-self `s - vD kD` overflows to `M > n`
      have hover_d0 : ¬ r.1 < n → kD = 0 →
          (Γ.withTolls θ).playerCost r S ≤ (Γ.withTolls θ).playerCost r S' := by
        intro hnot hk0; subst hk0
        have hcong : n + 1 ≤ Γ.congestion S' (eSD vars ψ 0 (Nat.zero_le _)) := by
          have hsub : insert r (Finset.univ.filter fun q : Fin (satSPGame vars ψ).players.length =>
              eSD vars ψ 0 (Nat.zero_le _) ∈ Γ.pathEdges (S q)) ⊆
              Finset.univ.filter fun q => eSD vars ψ 0 (Nat.zero_le _) ∈ Γ.pathEdges (S' q) := by
            intro q hq
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            rcases hq with rfl | hq
            · exact hfirst_mem
            · by_cases hqr : q = r
              · subst hqr; exact hfirst_mem
              · dsimp only [S']; rwa [Function.update_of_ne hqr]
          have hr_not : r ∉ Finset.univ.filter fun q : Fin (satSPGame vars ψ).players.length =>
              eSD vars ψ 0 (Nat.zero_le _) ∈ Γ.pathEdges (S q) := by
            intro hmem
            have hm := (Finset.mem_filter.1 hmem).2
            have hlt : r.1 < n + m := by have := r.2; simpa using this
            have hidx : r = spPC vars ψ (r.1 - n) (by omega) := Fin.ext (by dsimp only; omega)
            rw [hidx] at hm
            exact sp_eSD0_not_mem_pC vars ψ (by omega) hm
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hr_not] at hcard
          have hold := satSPState_congestion_s_d0 vars ψ
          change (Finset.univ.filter fun q =>
            eSD vars ψ 0 (Nat.zero_le _) ∈ Γ.pathEdges (S q)).card = n at hold
          change _ ≤ (Finset.univ.filter fun q =>
            eSD vars ψ 0 (Nat.zero_le _) ∈ Γ.pathEdges (S' q)).card
          omega
        have hle := latency_le_playerCost_of_mem (Γ.withTolls θ) S' r
          (show eSD vars ψ 0 (Nat.zero_le _) ∈ Γ.pathEdges (S' r) from hfirst_mem)
        change Γ.latency _ (Γ.congestion S' _) + θ.toll _ ≤ _ at hle
        rw [satSPGame_lat_s_d0,
          EncodedLatency.eval_threshold_gt (Nat.zero_le _) (Nat.lt_of_succ_le hcong)] at hle
        linarith [θ.nonneg (eSD vars ψ 0 (Nat.zero_le _))]
      have hover_dj : ∀ (j : ℕ) (hj : j < m), r ≠ spPC vars ψ j hj → kD = j + 1 →
          (Γ.withTolls θ).playerCost r S ≤ (Γ.withTolls θ).playerCost r S' := by
        intro j hj hne_r hkd; subst hkd
        have hfirst_dj : eSD vars ψ (j + 1) (by omega) ∈ Γ.pathEdges (S' r) := hfirst_mem
        have hq_mem : eSD vars ψ (j + 1) (by omega) ∈ Γ.pathEdges (S' (spPC vars ψ j hj)) := by
          dsimp only [S']; rw [Function.update_of_ne hne_r.symm, satSPState_mem_pC_iff]
          exact Or.inl rfl
        have h2 := two_le_congestion_of_mem Γ S' hne_r.symm hq_mem hfirst_dj
        have hle := latency_le_playerCost_of_mem (Γ.withTolls θ) S' r hfirst_dj
        change Γ.latency _ (Γ.congestion S' _) + θ.toll _ ≤ _ at hle
        rw [satSPGame_lat_s_dj vars ψ hj,
          EncodedLatency.eval_threshold_gt
            (by change vars.length + 1 - clauseEffLen vars (ψ.getD j []) ≤ vars.length + 10; omega)
            (Nat.lt_of_succ_le h2)] at hle
        linarith [θ.nonneg (eSD vars ψ (j + 1) (by omega))]
      -- Helper: for any block `i < n`, `w2` has a cut-A edge and a cut-B edge
      have hcutA : ∀ (i : ℕ) (hi : i < n),
          eA vars ψ i hi ∈ Γ.pathEdges (S' r) ∨
          eAlpha1 vars ψ i hi ∈ Γ.pathEdges (S' r) ∨
          eGamma1 vars ψ i hi ∈ Γ.pathEdges (S' r) := by
        intro i hi
        obtain ⟨a, b, ha, hb, he⟩ := exists_cut_edge_of_walk
          (fun v : Fin (satSPGame vars ψ).numVertices => v.1 ≤ spVU m i) w2
          (by change m + 2 + 5 * 0 ≤ m + 2 + 5 * i; omega)
          (by change ¬ (m + 2 + 5 * n ≤ m + 2 + 5 * i); omega)
        have haS : a.1 ≠ spVS := fun h => by
          have ha_eq : a = ⟨spVS, spVS_lt vars ψ⟩ := Fin.ext h
          exact hnoS (ha_eq ▸ SimpleGraph.Walk.fst_mem_support_of_mem_edges w2 he)
        have hbZ : b.1 ≠ spVZ m n := fun h => by
          have hb_eq : b = ⟨spVZ m n, spVZ_lt vars ψ⟩ := Fin.ext h
          exact hnoZ (hb_eq ▸ SimpleGraph.Walk.snd_mem_support_of_mem_edges w2 he)
        have hadj := SimpleGraph.Walk.adj_of_mem_edges w2 he
        rcases satSPGame_cutA vars ψ hi ha hb haS hbZ hadj with hEq | hEq | hEq
        · exact Or.inl (hEq ▸ hw2_mem _ he)
        · exact Or.inr (Or.inl (hEq ▸ hw2_mem _ he))
        · exact Or.inr (Or.inr (hEq ▸ hw2_mem _ he))
      have hcutB : ∀ (i : ℕ) (hi : i < n),
          eB vars ψ i hi ∈ Γ.pathEdges (S' r) ∨
          eBeta1 vars ψ i hi ∈ Γ.pathEdges (S' r) ∨
          eGamma1 vars ψ i hi ∈ Γ.pathEdges (S' r) := by
        intro i hi
        obtain ⟨a, b, ha, hb, he⟩ := exists_cut_edge_of_walk
          (fun v : Fin (satSPGame vars ψ).numVertices => v.1 ≤ spVAlpha m i) w2
          (by change m + 2 + 5 * 0 ≤ m + 2 + 5 * i + 2; omega)
          (by change ¬ (m + 2 + 5 * n ≤ m + 2 + 5 * i + 2); omega)
        have haS : a.1 ≠ spVS := fun h => by
          have ha_eq : a = ⟨spVS, spVS_lt vars ψ⟩ := Fin.ext h
          exact hnoS (ha_eq ▸ SimpleGraph.Walk.fst_mem_support_of_mem_edges w2 he)
        have hbZ : b.1 ≠ spVZ m n := fun h => by
          have hb_eq : b = ⟨spVZ m n, spVZ_lt vars ψ⟩ := Fin.ext h
          exact hnoZ (hb_eq ▸ SimpleGraph.Walk.snd_mem_support_of_mem_edges w2 he)
        have hadj := SimpleGraph.Walk.adj_of_mem_edges w2 he
        rcases satSPGame_cutB vars ψ hi ha hb haS hbZ hadj with hEq | hEq | hEq
        · exact Or.inl (hEq ▸ hw2_mem _ he)
        · exact Or.inr (Or.inl (hEq ▸ hw2_mem _ he))
        · exact Or.inr (Or.inr (hEq ▸ hw2_mem _ he))
      -- Helper: if player `r` did NOT use `eAlpha1 i` in `S` and `p'` uses it, cost `≥ M > n`
      have hover_alpha : ∀ (i : ℕ) (hi : i < n),
          eAlpha1 vars ψ i hi ∉ Γ.pathEdges (S r) →
          eAlpha1 vars ψ i hi ∈ Γ.pathEdges (S' r) →
          (Γ.withTolls θ).playerCost r S ≤ (Γ.withTolls θ).playerCost r S' := by
        intro i hi hnot hmem
        have hcong : spCapAlpha vars.length ψ (vars.getD i 0) + 1 ≤
            Γ.congestion S' (eAlpha1 vars ψ i hi) := by
          have hsub : insert r (Finset.univ.filter fun q : Fin (satSPGame vars ψ).players.length =>
              eAlpha1 vars ψ i hi ∈ Γ.pathEdges (S q)) ⊆
              Finset.univ.filter fun q => eAlpha1 vars ψ i hi ∈ Γ.pathEdges (S' q) := by
            intro q hq
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            rcases hq with rfl | hq
            · exact hmem
            · by_cases hqr : q = r
              · subst hqr; exact hmem
              · dsimp only [S']; rwa [Function.update_of_ne hqr]
          have hr_not : r ∉ Finset.univ.filter fun q : Fin (satSPGame vars ψ).players.length =>
              eAlpha1 vars ψ i hi ∈ Γ.pathEdges (S q) := fun hm => hnot (Finset.mem_filter.1 hm).2
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hr_not] at hcard
          have hold := satSPState_congestion_alpha vars ψ hi
          change (Finset.univ.filter fun q =>
            eAlpha1 vars ψ i hi ∈ Γ.pathEdges (S q)).card = _ at hold
          change _ ≤ (Finset.univ.filter fun q =>
            eAlpha1 vars ψ i hi ∈ Γ.pathEdges (S' q)).card
          omega
        have hle := latency_le_playerCost_of_mem (Γ.withTolls θ) S' r hmem
        change Γ.latency _ (Γ.congestion S' _) + θ.toll _ ≤ _ at hle
        rw [satSPGame_lat_u_alpha vars ψ hi,
          EncodedLatency.eval_threshold_gt (Nat.zero_le _) (Nat.lt_of_succ_le hcong)] at hle
        linarith [θ.nonneg (eAlpha1 vars ψ i hi)]
      have hover_beta : ∀ (i : ℕ) (hi : i < n),
          eBeta1 vars ψ i hi ∉ Γ.pathEdges (S r) →
          eBeta1 vars ψ i hi ∈ Γ.pathEdges (S' r) →
          (Γ.withTolls θ).playerCost r S ≤ (Γ.withTolls θ).playerCost r S' := by
        intro i hi hnot hmem
        have hcong : spCapBeta vars.length ψ (vars.getD i 0) + 1 ≤
            Γ.congestion S' (eBeta1 vars ψ i hi) := by
          have hsub : insert r (Finset.univ.filter fun q : Fin (satSPGame vars ψ).players.length =>
              eBeta1 vars ψ i hi ∈ Γ.pathEdges (S q)) ⊆
              Finset.univ.filter fun q => eBeta1 vars ψ i hi ∈ Γ.pathEdges (S' q) := by
            intro q hq
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            rcases hq with rfl | hq
            · exact hmem
            · by_cases hqr : q = r
              · subst hqr; exact hmem
              · dsimp only [S']; rwa [Function.update_of_ne hqr]
          have hr_not : r ∉ Finset.univ.filter fun q : Fin (satSPGame vars ψ).players.length =>
              eBeta1 vars ψ i hi ∈ Γ.pathEdges (S q) := fun hm => hnot (Finset.mem_filter.1 hm).2
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hr_not] at hcard
          have hold := satSPState_congestion_beta vars ψ hi
          change (Finset.univ.filter fun q =>
            eBeta1 vars ψ i hi ∈ Γ.pathEdges (S q)).card = _ at hold
          change _ ≤ (Finset.univ.filter fun q =>
            eBeta1 vars ψ i hi ∈ Γ.pathEdges (S' q)).card
          omega
        have hle := latency_le_playerCost_of_mem (Γ.withTolls θ) S' r hmem
        change Γ.latency _ (Γ.congestion S' _) + θ.toll _ ≤ _ at hle
        rw [satSPGame_lat_w_beta vars ψ hi,
          EncodedLatency.eval_threshold_gt (Nat.zero_le _) (Nat.lt_of_succ_le hcong)] at hle
        linarith [θ.nonneg (eBeta1 vars ψ i hi)]
      -- Step 3: Split by witness player `p_k` vs clause player `q_j`
      by_cases hr : r.1 < n
      · -- Witness player `p_k`: `cost(p_k) = 1`; inspect cuts `C_A k` and `C_B k`
        set k := r.1
        have hidx : r = spPW vars ψ k hr := Fin.ext rfl
        have hcur_eq1 : (Γ.withTolls θ).playerCost r S = 1 := hidx ▸ hcur_pW k hr
        have hnotA : eAlpha1 vars ψ k hr ∉ Γ.pathEdges (S r) := by
          rw [hidx, satSPState_pW_uses_alpha_iff]; exact not_not.2 rfl
        have hnotB : eBeta1 vars ψ k hr ∉ Γ.pathEdges (S r) := by
          rw [hidx, satSPState_pW_uses_beta_iff]; exact not_not.2 rfl
        rcases hcutA k hr with hA | hAl | hG
        · rcases hcutB k hr with hB | hBe | hG
          · -- Uses BOTH `a_k` and `b_k`: one of them has toll `1`!
            have hle := add_latency_le_playerCost (Γ.withTolls θ) S' r
              (sp_edge_vals_ne (by
                change ¬ ((m + 2 + 5 * k = m + 2 + 5 * k + 1 ∧ _) ∨
                  (m + 2 + 5 * k = m + 2 + 5 * (k + 1) ∧ _)); omega)) hA hB
            change (Γ.latency _ _ + θ.toll _) + (Γ.latency _ _ + θ.toll _) ≤ _ at hle
            dsimp only [θ] at hle
            rw [satSPGame_lat_u_w vars ψ hr, satSPGame_lat_w_u1 vars ψ hr,
              satSPToll_eA vars ψ σ hr, satSPToll_eB vars ψ σ hr] at hle
            change (Γ.withTolls (satSPToll vars ψ σ)).playerCost r S ≤
              (Γ.withTolls (satSPToll vars ψ σ)).playerCost r S'
            dsimp only [θ] at hcur_eq1
            cases hσk : σ (vars.getD k 0) <;> (rw [hσk] at hle; norm_num at hle; linarith)
          · exact hover_beta k hr hnotB hBe
          · have hle := latency_le_playerCost_of_mem (Γ.withTolls θ) S' r hG
            change Γ.latency _ _ + θ.toll _ ≤ _ at hle
            rw [satSPGame_lat_u_gamma vars ψ hr] at hle
            change (Γ.withTolls θ).playerCost r S ≤ (Γ.withTolls θ).playerCost r S'
            linarith [θ.nonneg (eGamma1 vars ψ k hr)]
        · exact hover_alpha k hr hnotA hAl
        · have hle := latency_le_playerCost_of_mem (Γ.withTolls θ) S' r hG
          change Γ.latency _ _ + θ.toll _ ≤ _ at hle
          rw [satSPGame_lat_u_gamma vars ψ hr] at hle
          change (Γ.withTolls θ).playerCost r S ≤ (Γ.withTolls θ).playerCost r S'
          linarith [θ.nonneg (eGamma1 vars ψ k hr)]
      · -- Clause player `q_j`
        have hlt : r.1 < n + m := by have := r.2; simpa using this
        set j := r.1 - n
        have hj : j < m := by omega
        have hidx : r = spPC vars ψ j hj := Fin.ext (by dsimp only; omega)
        have hc_getD : ψ.getD j [] = ψ[j] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        cases hkD_cases : kD with
        | zero => exact hover_d0 hr hkD_cases
        | succ j' =>
          by_cases hjj : j' = j
          · -- Uses own `s - vD (j + 1)`; sum over `s - vD (j + 1)` and disjoint block witnesses
            subst hjj
            -- Check if any falsified literal's `α_i` or `β_i` overflows
            by_cases hovA : ∃ (i : ℕ) (hi : i < n),
                clauseHasNeg ψ[j] vars[i] = true ∧ eAlpha1 vars ψ i hi ∈ Γ.pathEdges (S' r)
            · obtain ⟨i, hi, hneg, hmem⟩ := hovA
              have hnotA : eAlpha1 vars ψ i hi ∉ Γ.pathEdges (S r) := by
                rw [hidx, satSPState_pC_uses_alpha_iff, hc_getD]
                have hv_getD : vars.getD i 0 = vars[i] := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
                rw [hv_getD, hneg]; decide
              exact hover_alpha i hi hnotA hmem
            · by_cases hovB : ∃ (i : ℕ) (hi : i < n),
                  clauseHasPos ψ[j] vars[i] = true ∧ eBeta1 vars ψ i hi ∈ Γ.pathEdges (S' r)
              · obtain ⟨i, hi, hpos, hmem⟩ := hovB
                have hnotB : eBeta1 vars ψ i hi ∉ Γ.pathEdges (S r) := by
                  rw [hidx, satSPState_pC_uses_beta_iff, hc_getD]
                  have hv_getD : vars.getD i 0 = vars[i] := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
                  rw [hv_getD, hpos]; decide
                exact hover_beta i hi hnotB hmem
              · push Not at hovA hovB
                let falsFin : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
                  (clauseHasNeg ψ[j] vars[i.1] = true ∧ σ vars[i.1] = true) ∨
                  (clauseHasPos ψ[j] vars[i.1] = true ∧ σ vars[i.1] = false)
                -- For each `i ∈ falsFin`, pick a used edge in block `i` of cost `≥ 1`
                let blkEdge : Fin n → Sym2 (Fin (satSPGame vars ψ).numVertices) := fun i =>
                  if eGamma1 vars ψ i.1 i.2 ∈ Γ.pathEdges (S' r) then eGamma1 vars ψ i.1 i.2
                  else if clauseHasNeg ψ[j] vars[i.1] then eA vars ψ i.1 i.2
                  else eB vars ψ i.1 i.2
                have hblk_inj : Function.Injective blkEdge :=
                  sp_gab_choice_inj vars ψ blkEdge fun i => by
                    dsimp only [blkEdge]; split_ifs <;> simp
                have hblk_mem : ∀ i ∈ falsFin, blkEdge i ∈ Γ.pathEdges (S' r) ∧
                    (1 : ℝ) ≤ Γ.latency (blkEdge i) (Γ.congestion S' (blkEdge i)) +
                      θ.toll (blkEdge i) := by
                  intro i hi_f
                  have hf := (Finset.mem_filter.1 hi_f).2
                  have hv_getD : vars.getD i.1 0 = vars[i.1] := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
                  dsimp only [blkEdge, θ]
                  split_ifs with hG hneg
                  · refine ⟨hG, ?_⟩
                    rw [satSPGame_lat_u_gamma vars ψ i.2]
                    linarith [(satSPToll vars ψ σ).nonneg (eGamma1 vars ψ i.1 i.2)]
                  · have hσt : σ vars[i.1] = true := by
                      rcases hf with ⟨_, h⟩ | ⟨hpos, _⟩
                      · exact h
                      · exact absurd ⟨hpos, hneg⟩ (not_both_pos_neg_of_not_taut
                          (hnt ψ[j] (List.getElem_mem hj)) vars[i.1])
                    have hA_mem : eA vars ψ i.1 i.2 ∈ Γ.pathEdges (S' r) := by
                      rcases hcutA i.1 i.2 with hA | hAl | hG'
                      · exact hA
                      · exact absurd hAl (hovA i.1 i.2 hneg)
                      · exact absurd hG' hG
                    refine ⟨hA_mem, ?_⟩
                    rw [satSPGame_lat_u_w vars ψ i.2, satSPToll_eA vars ψ σ i.2, hv_getD,
                      ite_eq_left_iff.2 (fun h => absurd hσt h)]; norm_num
                  · have ⟨hpos, hσf⟩ : clauseHasPos ψ[j] vars[i.1] = true ∧ σ vars[i.1] = false :=
                      hf.resolve_left (fun ⟨h, _⟩ => hneg h)
                    have hB_mem : eB vars ψ i.1 i.2 ∈ Γ.pathEdges (S' r) := by
                      rcases hcutB i.1 i.2 with hB | hBe | hG'
                      · exact hB
                      · exact absurd hBe (hovB i.1 i.2 hpos)
                      · exact absurd hG' hG
                    refine ⟨hB_mem, ?_⟩
                    rw [satSPGame_lat_w_u1 vars ψ i.2, satSPToll_eB vars ψ σ i.2, hv_getD,
                      ite_eq_right_iff.2 (fun h => by rw [hσf] at h; exact Bool.noConfusion h)]
                    norm_num
                have hsd_not : eSD vars ψ (j + 1) (by omega) ∉ falsFin.image blkEdge := by
                  intro hmem; obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.1 hmem
                  exact sp_eSD_ne_gab vars ψ hj i.2
                    (by dsimp only [blkEdge]; split_ifs <;> simp) hi_eq.symm
                have hfirst_j : eSD vars ψ (j + 1) (by omega) ∈ Γ.pathEdges (S' r) := by
                  convert hfirst_mem using 2
                  exact hkD_cases.symm
                have hsub : insert (eSD vars ψ (j + 1) (by omega)) (falsFin.image blkEdge) ⊆
                    Γ.pathEdges (S' r) := by
                  refine Finset.insert_subset_iff.2 ⟨hfirst_j, ?_⟩
                  intro e he; obtain ⟨i, hi_f, rfl⟩ := Finset.mem_image.1 he
                  exact (hblk_mem i hi_f).1
                have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (f := fun e => Γ.latency e (Γ.congestion S' e) + θ.toll e) fun e _ _ =>
                    add_nonneg (Γ.latency_nonneg e _) (θ.nonneg e)
                rw [Finset.sum_insert hsd_not,
                  Finset.sum_image (fun a _ b _ h => hblk_inj h)] at hsum_le
                have hsd_ge : ((n + 1 - clauseEffLen vars ψ[j] : ℕ) : ℝ) ≤
                    Γ.latency (eSD vars ψ (j + 1) (by omega))
                      (Γ.congestion S' (eSD vars ψ (j + 1) (by omega))) +
                    θ.toll (eSD vars ψ (j + 1) (by omega)) := by
                  have hc1 := one_le_congestion_of_mem Γ S' hfirst_j
                  have hm1 := Γ.latency_mono (eSD vars ψ (j + 1) (by omega)) hc1
                  have hl1 : Γ.latency (eSD vars ψ (j + 1) (by omega)) 1 =
                      ((n + 1 - clauseEffLen vars ψ[j] : ℕ) : ℝ) := by
                    rw [satSPGame_lat_s_dj vars ψ hj, hc_getD,
                      EncodedLatency.eval_threshold_le le_rfl]
                  linarith [θ.nonneg (eSD vars ψ (j + 1) (by omega))]
                have hblk_sum : (falsFin.card : ℝ) ≤
                    ∑ i ∈ falsFin, (Γ.latency (blkEdge i) (Γ.congestion S' (blkEdge i)) +
                      θ.toll (blkEdge i)) := by
                  calc (falsFin.card : ℝ) = ∑ _i ∈ falsFin, (1 : ℝ) := by simp
                    _ ≤ _ := Finset.sum_le_sum fun i hi_f => (hblk_mem i hi_f).2
                have hcur_eq : (Γ.withTolls θ).playerCost r S =
                    ((n + 1 - clauseEffLen vars ψ[j] : ℕ) : ℝ) + (falsFin.card : ℝ) :=
                  hidx ▸ (hcur_pC_eq j hj).1
                change (Γ.withTolls θ).playerCost r S ≤ (Γ.withTolls θ).playerCost r S'
                rw [hcur_eq, AtomicNetworkCongestionGame.withTolls_playerCost]
                linarith
          · have hne_r : r ≠ spPC vars ψ j' (by omega) := by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega
            exact hover_dj j' (by omega) hne_r hkD_cases

/-! ### Exact Decision Equivalence Theorem -/

/-- Exact decision equivalence for the reduction `satToSPStateMINTB`:
a CNF formula `φ` is satisfiable if and only if `satToSPStateMINTB φ` is a YES-instance of
`SeriesParallelStateMINTB`. -/
theorem satToSPStateMINTB_mem_iff (φ : CNF ℕ) :
    satToSPStateMINTB φ ∈ SeriesParallelStateMINTB ↔ φ ∈ SAT := by
  rw [mem_SAT, ← stripTautologies_satisfiable_iff]
  set ψ := stripTautologies φ
  rw [satToSPStateMINTB_eq_ite]
  dsimp only
  split_ifs with hemp hnil
  · -- `ψ` contains an empty clause `[]` → UNSAT and `spNoInstance ∉ SeriesParallelStateMINTB`
    rw [List.any_eq_true] at hemp
    obtain ⟨c, hc, hc_emp⟩ := hemp
    have hce : c = [] := List.isEmpty_iff.1 hc_emp
    subst hce
    constructor
    · intro h; exact absurd h spNoInstance_not_mem
    · rintro ⟨σ, hσ⟩
      rw [CNF.eval_eq_true_iff] at hσ
      have h := hσ [] hc
      simp at h
  · -- `ψ` is empty → trivially SAT and `spYesInstance ∈ SeriesParallelStateMINTB`
    have hψ : ψ = [] := List.isEmpty_iff.1 hnil
    constructor
    · intro _; refine ⟨fun _ => false, ?_⟩; rw [hψ]; rfl
    · intro _; exact spYesInstance_mem
  · -- General case: `ψ ≠ []`, every clause in `ψ` is non-empty and non-tautological
    have hne : ψ ≠ [] := fun h => hnil (List.isEmpty_iff.2 h)
    have hnoEmpty : ∀ c ∈ ψ, c ≠ [] := fun c hc hce =>
      hemp (List.any_eq_true.2 ⟨c, hc, by simp [hce]⟩)
    have hnt : ∀ c ∈ ψ, isTautClause c = false := fun c hc => by
      have h := (List.mem_filter.1 hc).2
      simpa using h
    set vars := ψ.distinctVars
    constructor
    · rintro ⟨hwf, _, _, _, _, S', _, hpaths, θ, himp, hbudget⟩
      have heq_edges : ∀ i,
          ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).pathEdges (S' i) =
          ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).pathEdges
            (satSPState vars ψ i) := by
        intro i
        have hs1 : (S' i).1.support.map Fin.val = (satSPStatePaths vars ψ).getD i.1 [] := hpaths i
        have hs2 : (satSPState vars ψ i).1.support.map Fin.val =
            (satSPStatePaths vars ψ).getD i.1 [] := satSPState_matches_paths vars ψ i
        have hsup : (S' i).1.support = (satSPState vars ψ i).1.support :=
          List.map_injective_iff.2 Fin.val_injective (hs1.trans hs2.symm)
        have hed := walk_edges_eq_of_support_eq (S' i).1 (satSPState vars ψ i).1 hsup
        ext e
        simp only [AtomicNetworkCongestionGame.mem_pathEdges_iff, hed]
      have himp' : ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).ImplementsState θ
          (satSPState vars ψ) :=
        (implementsState_congr_of_pathEdges _ θ heq_edges).1 himp
      exact sat_of_satSP ⟨θ, himp', hbudget⟩
    · intro hsat
      obtain ⟨θ, himp, hbudget⟩ := satSP_of_sat hne hnoEmpty hnt hsat
      exact ⟨satSPGame_wellFormed vars ψ,
        by grind,
        by grind,
        satSPGame_isTwoTerminalSP vars ψ,
        satSPGame_players_symm vars ψ,
        satSPState vars ψ,
        satSPStatePaths_length vars ψ,
        satSPState_matches_paths vars ψ,
        θ, himp, hbudget⟩

end Papers.arxiv_1906_09865
