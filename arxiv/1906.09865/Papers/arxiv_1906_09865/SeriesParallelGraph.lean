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

public import Papers.arxiv_1906_09865.SeriesParallelReduction
import Mathlib.Tactic.IntervalCases

/-!
# Section 4: Series-Parallel Structure and Canonical State for `satSPGame`

This module proves that `(satSPGame vars ψ).toSimpleGraph` is two-terminal series-parallel between
`spVS` and `spVT` (`satSPGame_isTwoTerminalSP`), establishes well-formedness and edge adjacency,
and constructs the canonical strategy profile `satSPState` matching `satSPStatePaths`.

## Main definitions

* `Papers.arxiv_1906_09865.spSpinePair`
* `Papers.arxiv_1906_09865.satSPState`

## Main results

* `Papers.arxiv_1906_09865.satSPGame_adj_iff`
* `Papers.arxiv_1906_09865.satSPGame_isTwoTerminalSP`
* `Papers.arxiv_1906_09865.satSPGame_wellFormed`
* `Papers.arxiv_1906_09865.satSPState_matches_paths`
-/

public section

namespace Papers.arxiv_1906_09865

open Cslib.Complexity Cslib.GameTheory Cslib.Logic.PL

/-! ### Two-Terminal Series-Parallel Proof for `satSPGame` -/

/-- Directed underlying edge pairs of the spine graph `D series X_0 series ... series X_{k-1}`. -/
@[expose] def spSpinePair (m k x y : ℕ) : Prop :=
  (x = spVS ∧ 1 ≤ y ∧ y ≤ m + 1) ∨
  (x = spVU m 0 ∧ 1 ≤ y ∧ y ≤ m + 1) ∨
  ∃ i < k,
    (x = spVU m i ∧ y = spVW m i) ∨
    (x = spVU m i ∧ y = spVAlpha m i) ∨
    (x = spVAlpha m i ∧ y = spVW m i) ∨
    (x = spVW m i ∧ y = spVU m (i + 1)) ∨
    (x = spVW m i ∧ y = spVBeta m i) ∨
    (x = spVBeta m i ∧ y = spVU m (i + 1)) ∨
    (x = spVU m i ∧ y = spVGamma m i) ∨
    (x = spVGamma m i ∧ y = spVU m (i + 1))

private theorem spSpinePair_ne {m k x y : ℕ} (h : spSpinePair m k x y) : x ≠ y := by
  rcases h with ⟨rfl, h1, _⟩ | ⟨rfl, _, h2⟩ | ⟨i, _, h⟩
  · grind
  · grind
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      grind

/-- Spine simple graph `D series X_0 series ... series X_{k-1}` on `Fin (m + 3 + 5 * k)`. -/
private def spSpineGraph (m k : ℕ) : SimpleGraph (Fin (m + 3 + 5 * k)) where
  Adj a b := spSpinePair m k a.1 b.1 ∨ spSpinePair m k b.1 a.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by rcases h with h | h <;> exact spSpinePair_ne h rfl⟩

/-- Single 6-vertex variable block `X = ((K_2 ∥ P_3) series (K_2 ∥ P_3)) ∥ P_3` on `Fin 6`
(`0 = u, 1 = w, 2 = α, 3 = β, 4 = γ, 5 = u'`). -/
private def spBlockXGraph : SimpleGraph (Fin 6) where
  Adj a b :=
    let p (x y : Fin 6) : Prop :=
      (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
      (x = 1 ∧ y = 5) ∨ (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 5) ∨
      (x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 5)
    p a b ∨ p b a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by fin_cases a <;> simp at h⟩

private theorem spBlockXGraph_isTwoTerminalSP :
    IsTwoTerminalSeriesParallel spBlockXGraph ⟨0, by decide⟩ ⟨5, by decide⟩ := by
  have hK3 := isTwoTerminalSeriesParallel_completeGraph_fin_three
  have hP3 := isTwoTerminalSeriesParallel_pathGraph_three
  let S := seriesCompose (SimpleGraph.completeGraph (Fin 3)) ⟨1, by decide⟩
    (SimpleGraph.completeGraph (Fin 3)) ⟨0, by decide⟩
  have hS : IsTwoTerminalSeriesParallel S (Sum.inl ⟨0, by decide⟩)
      (Sum.inr ⟨⟨1, by decide⟩, by decide⟩) := hK3.series' hK3
  let P := parallelCompose S (Sum.inl ⟨0, by decide⟩) (Sum.inr ⟨⟨1, by decide⟩, by decide⟩)
    (SimpleGraph.pathGraph 3) ⟨0, by decide⟩ ⟨2, by decide⟩
  have hP : IsTwoTerminalSeriesParallel P (Sum.inl (Sum.inl ⟨0, by decide⟩))
      (Sum.inl (Sum.inr ⟨⟨1, by decide⟩, by decide⟩)) :=
    IsTwoTerminalSeriesParallel.parallel hS hP3
  let toF : ((Fin 3 ⊕ {y : Fin 3 // y ≠ ⟨0, by decide⟩}) ⊕
      {y : Fin 3 // y ≠ ⟨0, by decide⟩ ∧ y ≠ ⟨2, by decide⟩}) → Fin 6 := fun
    | Sum.inl (Sum.inl a) =>
        if a.1 = 0 then ⟨0, by decide⟩
        else if a.1 = 1 then ⟨1, by decide⟩
        else ⟨2, by decide⟩
    | Sum.inl (Sum.inr a) =>
        if a.1.1 = 1 then ⟨5, by decide⟩ else ⟨3, by decide⟩
    | Sum.inr _ => ⟨4, by decide⟩
  let e : P ≃g spBlockXGraph :=
    { toFun := toF
      invFun := fun a =>
        if a.1 = 0 then Sum.inl (Sum.inl ⟨0, by decide⟩)
        else if a.1 = 1 then Sum.inl (Sum.inl ⟨1, by decide⟩)
        else if a.1 = 2 then Sum.inl (Sum.inl ⟨2, by decide⟩)
        else if a.1 = 3 then Sum.inl (Sum.inr ⟨⟨2, by decide⟩, by decide⟩)
        else if a.1 = 4 then Sum.inr ⟨⟨1, by decide⟩, by decide, by decide⟩
        else Sum.inl (Sum.inr ⟨⟨1, by decide⟩, by decide⟩)
      left_inv := fun x => by
        rcases x with (x1 | ⟨x2, hx2⟩) | ⟨x3, hx30, hx32⟩
        · fin_cases x1 <;> rfl
        · fin_cases x2
          · exact absurd rfl hx2
          · rfl
          · rfl
        · fin_cases x3
          · exact absurd rfl hx30
          · rfl
          · exact absurd rfl hx32
      right_inv := fun x => by fin_cases x <;> rfl
      map_rel_iff' := by
        intro x y
        change spBlockXGraph.Adj (toF x) (toF y) ↔ P.Adj x y
        rcases x with (x1 | ⟨x2, hx2⟩) | ⟨x3, hx30, hx32⟩ <;>
        rcases y with (y1 | ⟨y2, hy2⟩) | ⟨y3, hy30, hy32⟩
        · fin_cases x1 <;> fin_cases y1 <;> dsimp only at * <;>
            simp [P, S, toF, spBlockXGraph, parallelCompose_adj_inl_inl, seriesCompose_adj_inl_inl,
              SimpleGraph.pathGraph_adj, SimpleGraph.top_adj]
        · fin_cases x1 <;> fin_cases y2 <;> dsimp only at * <;>
            first | exact absurd rfl hy2 |
              simp [P, S, toF, spBlockXGraph, parallelCompose_adj_inl_inl,
                seriesCompose_adj_inl_inr, SimpleGraph.pathGraph_adj, SimpleGraph.top_adj]
        · fin_cases x1 <;> fin_cases y3 <;> dsimp only at * <;>
            first | exact absurd rfl hy30 | exact absurd rfl hy32 |
              simp [P, S, toF, spBlockXGraph, parallelCompose_adj_inl_inr,
                SimpleGraph.pathGraph_adj]
        · fin_cases x2 <;> fin_cases y1 <;> dsimp only at * <;>
            first | exact absurd rfl hx2 |
              simp [P, S, toF, spBlockXGraph, parallelCompose_adj_inl_inl,
                seriesCompose_adj_inr_inl, SimpleGraph.pathGraph_adj, SimpleGraph.top_adj]
        · fin_cases x2 <;> fin_cases y2 <;> dsimp only at * <;>
            first | exact absurd rfl hx2 | exact absurd rfl hy2 |
              simp [P, S, toF, spBlockXGraph, parallelCompose_adj_inl_inl,
                seriesCompose_adj_inr_inr, SimpleGraph.pathGraph_adj, SimpleGraph.top_adj]
        · fin_cases x2 <;> fin_cases y3 <;> dsimp only at * <;>
            first | exact absurd rfl hx2 | exact absurd rfl hy30 | exact absurd rfl hy32 |
              simp [P, S, toF, spBlockXGraph, parallelCompose_adj_inl_inr,
                SimpleGraph.pathGraph_adj]
        · fin_cases x3 <;> fin_cases y1 <;> dsimp only at * <;>
            first | exact absurd rfl hx30 | exact absurd rfl hx32 |
              simp [P, S, toF, spBlockXGraph, parallelCompose_adj_inr_inl,
                SimpleGraph.pathGraph_adj]
        · fin_cases x3 <;> fin_cases y2 <;> dsimp only at * <;>
            first | exact absurd rfl hx30 | exact absurd rfl hx32 | exact absurd rfl hy2 |
              simp [P, S, toF, spBlockXGraph, parallelCompose_adj_inr_inl,
                SimpleGraph.pathGraph_adj]
        · fin_cases x3 <;> fin_cases y3 <;> dsimp only at * <;>
            first | exact absurd rfl hx30 | exact absurd rfl hx32 |
              exact absurd rfl hy30 | exact absurd rfl hy32 |
              simp [P, S, toF, spBlockXGraph] }
  exact IsTwoTerminalSeriesParallel.iso e rfl rfl hP

private theorem spSpineGraph_zero_isTwoTerminalSP (m : ℕ) :
    IsTwoTerminalSeriesParallel (spSpineGraph m 0) ⟨0, by omega⟩ ⟨m + 2, by omega⟩ := by
  induction m with
  | zero =>
    let e : SimpleGraph.pathGraph 3 ≃g spSpineGraph 0 0 :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by
          intro a b
          fin_cases a <;> fin_cases b <;>
            simp [spSpineGraph, spSpinePair, SimpleGraph.pathGraph_adj] }
    exact IsTwoTerminalSeriesParallel.iso e rfl rfl isTwoTerminalSeriesParallel_pathGraph_three
  | succ m ih =>
    let P := parallelCompose (spSpineGraph m 0) ⟨0, by omega⟩ ⟨m + 2, by omega⟩
      (SimpleGraph.pathGraph 3) ⟨0, by decide⟩ ⟨2, by decide⟩
    have hP : IsTwoTerminalSeriesParallel P (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨m + 2, by omega⟩) :=
      IsTwoTerminalSeriesParallel.parallel ih isTwoTerminalSeriesParallel_pathGraph_three
    let toF : (Fin (m + 3 + 5 * 0) ⊕
        {y : Fin 3 // y ≠ ⟨0, by decide⟩ ∧ y ≠ ⟨2, by decide⟩}) → Fin (m + 1 + 3 + 5 * 0) := fun
      | Sum.inl x => if x.1 = m + 2 then ⟨m + 3, by omega⟩ else ⟨x.1, by omega⟩
      | Sum.inr _ => ⟨m + 2, by omega⟩
    let e : P ≃g spSpineGraph (m + 1) 0 :=
      { toFun := toF
        invFun := fun y =>
          if h1 : y.1 = m + 3 then Sum.inl ⟨m + 2, by omega⟩
          else if h2 : y.1 = m + 2 then Sum.inr ⟨⟨1, by decide⟩, by decide, by decide⟩
          else Sum.inl ⟨y.1, by omega⟩
        left_inv := fun x => by
          rcases x with ⟨a, ha⟩ | ⟨⟨b, hb⟩, hb0, hb2⟩
          · dsimp only [toF]
            by_cases h1 : a = m + 2
            · subst h1; simp only [ite_true]; rfl
            · simp only [h1, ite_false, dite_false, show ¬ (a = m + 3) by omega]
          · have hb0' : b ≠ 0 := fun h => hb0 (Fin.ext h)
            have hb2' : b ≠ 2 := fun h => hb2 (Fin.ext h)
            have hb1 : b = 1 := by omega
            subst hb1
            dsimp only [toF]
            rw [dite_eq_right (by omega), dite_eq_left rfl]
        right_inv := fun ⟨y, hy⟩ => by
          dsimp only [toF]
          by_cases h1 : y = m + 3
          · rw [dite_eq_left h1]; dsimp only [toF]; simp only [ite_true]; exact Fin.ext h1.symm
          · rw [dite_eq_right h1]
            by_cases h2 : y = m + 2
            · rw [dite_eq_left h2]; exact Fin.ext h2.symm
            · rw [dite_eq_right h2]; dsimp only [toF]; simp only [h2, ite_false]
        map_rel_iff' := by
          intro x y
          change (spSpineGraph (m + 1) 0).Adj (toF x) (toF y) ↔ P.Adj x y
          rcases x with ⟨a, ha⟩ | ⟨⟨a, ha⟩, ha0, ha2⟩ <;>
          rcases y with ⟨b, hb⟩ | ⟨⟨b, hb⟩, hb0, hb2⟩
          · dsimp only [P, toF]
            rw [parallelCompose_adj_inl_inl]
            have hp3 : ¬ (SimpleGraph.pathGraph 3).Adj ⟨0, by decide⟩ ⟨2, by decide⟩ := by
              simp [SimpleGraph.pathGraph_adj]
            simp only [hp3, and_false, or_false]
            change (spSpinePair (m + 1) 0 _ _ ∨ spSpinePair (m + 1) 0 _ _) ↔
              (spSpinePair m 0 a b ∨ spSpinePair m 0 b a)
            by_cases h1 : a = m + 2 <;> by_cases h2 : b = m + 2
            · subst h1; subst h2
              simp only [ite_true, spSpinePair, Nat.not_lt_zero, false_and, exists_false, or_false]
              constructor <;> rintro ((h | h) | (h | h)) <;> omega
            · subst h1
              simp only [h2, ite_true, ite_false, spSpinePair, Nat.not_lt_zero, false_and,
                true_and, exists_false, or_false]
              constructor
              · rintro ((⟨h0, _, _⟩ | ⟨h1', h2'⟩) | (⟨h0, _, _⟩ | ⟨h0, _, _⟩))
                · omega
                · exact Or.inl (Or.inr ⟨h1', by omega⟩)
                · omega
                · omega
              · rintro ((⟨h0, _, _⟩ | ⟨h1', h2'⟩) | ⟨h0, _, _⟩)
                · omega
                · exact Or.inl (Or.inr ⟨h1', by omega⟩)
                · omega
            · subst h2
              simp only [h1, ite_true, ite_false, spSpinePair, Nat.not_lt_zero, false_and,
                true_and, exists_false, or_false]
              constructor
              · rintro ((⟨h0, _, _⟩ | ⟨h0, _, _⟩) | (⟨h0, _, _⟩ | ⟨h1', h2'⟩))
                · omega
                · omega
                · omega
                · exact Or.inr (Or.inr ⟨h1', by omega⟩)
              · rintro (⟨h0, _, _⟩ | (⟨h0, _, _⟩ | ⟨h1', h2'⟩))
                · omega
                · omega
                · exact Or.inr (Or.inr ⟨h1', by omega⟩)
            · simp only [h1, h2, ite_false, spSpinePair, Nat.not_lt_zero, false_and,
                exists_false, or_false]
              constructor
              · rintro ((⟨h0, h1', h2'⟩ | ⟨h0, _, _⟩) | (⟨h0, h1', h2'⟩ | ⟨h0, _, _⟩))
                · exact Or.inl ⟨h0, h1', by omega⟩
                · grind
                · exact Or.inr ⟨h0, h1', by omega⟩
                · grind
              · rintro (⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩)
                · exact Or.inl (Or.inl ⟨h0, h1', by omega⟩)
                · exact Or.inr (Or.inl ⟨h0, h1', by omega⟩)
          · have hb0' : b ≠ 0 := fun h => hb0 (Fin.ext h)
            have hb2' : b ≠ 2 := fun h => hb2 (Fin.ext h)
            have hb1 : b = 1 := by omega
            subst hb1
            dsimp only [P, toF]
            rw [parallelCompose_adj_inl_inr]
            have h01 : (SimpleGraph.pathGraph 3).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
              simp [SimpleGraph.pathGraph_adj]
            have h21 : (SimpleGraph.pathGraph 3).Adj ⟨2, by decide⟩ ⟨1, by decide⟩ := by
              simp [SimpleGraph.pathGraph_adj]
            simp only [h01, h21, and_true, Fin.mk.injEq]
            change (spSpinePair (m + 1) 0 _ (m + 2) ∨ spSpinePair (m + 1) 0 (m + 2) _) ↔ _
            by_cases h1 : a = m + 2
            · subst h1
              simp only [ite_true, spSpinePair, Nat.not_lt_zero, false_and, true_and,
                exists_false, or_false, or_true, iff_true]
              exact Or.inl (Or.inr ⟨by omega, by omega⟩)
            · simp only [h1, ite_false, spSpinePair, Nat.not_lt_zero, false_and,
                exists_false, or_false]
              constructor
              · rintro ((⟨h0, _, _⟩ | ⟨h0, _, _⟩) | (⟨h0, _, _⟩ | ⟨h0, _, _⟩))
                · exact h0
                · grind
                · grind
                · grind
              · rintro rfl
                exact Or.inl (Or.inl ⟨rfl, by omega, by omega⟩)
          · have ha0' : a ≠ 0 := fun h => ha0 (Fin.ext h)
            have ha2' : a ≠ 2 := fun h => ha2 (Fin.ext h)
            have ha1 : a = 1 := by omega
            subst ha1
            dsimp only [P, toF]
            rw [parallelCompose_adj_inr_inl]
            have h10 : (SimpleGraph.pathGraph 3).Adj ⟨1, by decide⟩ ⟨0, by decide⟩ := by
              simp [SimpleGraph.pathGraph_adj]
            have h12 : (SimpleGraph.pathGraph 3).Adj ⟨1, by decide⟩ ⟨2, by decide⟩ := by
              simp [SimpleGraph.pathGraph_adj]
            simp only [h10, h12, and_true, Fin.mk.injEq]
            change (spSpinePair (m + 1) 0 (m + 2) _ ∨ spSpinePair (m + 1) 0 _ (m + 2)) ↔ _
            by_cases h1 : b = m + 2
            · subst h1
              simp only [ite_true, spSpinePair, Nat.not_lt_zero, false_and, true_and,
                exists_false, or_false, or_true, iff_true]
              exact Or.inr (Or.inr ⟨by omega, by omega⟩)
            · simp only [h1, ite_false, spSpinePair, Nat.not_lt_zero, false_and,
                exists_false, or_false]
              constructor
              · rintro ((⟨h0, _, _⟩ | ⟨h0, _, _⟩) | (⟨h0, _, _⟩ | ⟨h0, _, _⟩))
                · grind
                · grind
                · exact h0
                · grind
              · rintro rfl
                exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
          · have ha0' : a ≠ 0 := fun h => ha0 (Fin.ext h)
            have ha2' : a ≠ 2 := fun h => ha2 (Fin.ext h)
            have hb0' : b ≠ 0 := fun h => hb0 (Fin.ext h)
            have hb2' : b ≠ 2 := fun h => hb2 (Fin.ext h)
            have ha1 : a = 1 := by omega
            have hb1 : b = 1 := by omega
            subst ha1; subst hb1
            dsimp only [P, toF]
            rw [parallelCompose_adj_inr_inr]
            change (spSpinePair (m + 1) 0 (m + 2) (m + 2) ∨
              spSpinePair (m + 1) 0 (m + 2) (m + 2)) ↔ _
            simp only [spSpinePair, Nat.not_lt_zero, false_and, exists_false, or_false,
              SimpleGraph.irrefl, iff_false]
            rintro ((h | h) | (h | h)) <;> grind }
    have hs : e (Sum.inl ⟨0, by omega⟩) = ⟨0, by omega⟩ := by
      change toF (Sum.inl ⟨0, by omega⟩) = _
      dsimp only [toF]; simp only [show ¬ (0 = m + 2) by omega, ite_false]
    have ht : e (Sum.inl ⟨m + 2, by omega⟩) = ⟨m + 3, by omega⟩ := by
      change toF (Sum.inl ⟨m + 2, by omega⟩) = _
      dsimp only [toF]; simp only [ite_true]
    exact IsTwoTerminalSeriesParallel.iso e hs ht hP

private theorem spSpinePair_eq_blockX {m k x y : ℕ}
    (hx : m + 2 + 5 * k ≤ x) (hx' : x < m + 2 + 5 * k + 6)
    (hy : m + 2 + 5 * k ≤ y) (hy' : y < m + 2 + 5 * k + 6)
    (hgt : m + 2 + 5 * k < x ∨ m + 2 + 5 * k < y) :
    (spSpinePair m (k + 1) x y ∨ spSpinePair m (k + 1) y x) ↔
      spBlockXGraph.Adj ⟨x - (m + 2 + 5 * k), by omega⟩
        ⟨y - (m + 2 + 5 * k), by omega⟩ := by
  have h1 : ∀ u v : ℕ, m + 2 + 5 * k ≤ u → u < m + 2 + 5 * k + 6 →
      m + 2 + 5 * k ≤ v → v < m + 2 + 5 * k + 6 →
      (m + 2 + 5 * k < u ∨ m + 2 + 5 * k < v) →
      (spSpinePair m (k + 1) u v ↔
        let a := u - (m + 2 + 5 * k)
        let b := v - (m + 2 + 5 * k)
        (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
        (a = 1 ∧ b = 5) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 5) ∨
        (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 5)) := by
    intro u v hu hu' hv hv' huv
    constructor
    · rintro (⟨h0, _, hle⟩ | ⟨h0, _, hle⟩ | ⟨i, hi, h⟩)
      · omega
      · omega
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          grind
    · intro h
      right; right; refine ⟨k, by omega, ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by grind, by grind⟩
      · exact Or.inr (Or.inl ⟨by grind, by grind⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by grind, by grind⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by grind, by grind⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by grind, by grind⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by grind, by grind⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨by grind, by grind⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨by grind, by grind⟩))))))
  have hxy := h1 x y hx hx' hy hy' hgt
  have hyx := h1 y x hy hy' hx hx' hgt.symm
  rw [hxy, hyx]
  simp only [spBlockXGraph, Fin.ext_iff, Fin.val_zero, Fin.val_one]
  rfl

private theorem spSpineGraph_isTwoTerminalSP (m k : ℕ) :
    IsTwoTerminalSeriesParallel (spSpineGraph m k) ⟨0, by omega⟩ ⟨m + 2 + 5 * k, by omega⟩ := by
  induction k with
  | zero => exact spSpineGraph_zero_isTwoTerminalSP m
  | succ k ih =>
    let S := seriesCompose (spSpineGraph m k) ⟨m + 2 + 5 * k, by omega⟩
      spBlockXGraph ⟨0, by decide⟩
    have hS : IsTwoTerminalSeriesParallel S (Sum.inl ⟨0, by omega⟩)
        (Sum.inr ⟨⟨5, by decide⟩, by decide⟩) :=
      ih.series' spBlockXGraph_isTwoTerminalSP
    let toF : (Fin (m + 3 + 5 * k) ⊕ {y : Fin 6 // y ≠ ⟨0, by decide⟩}) →
        Fin (m + 3 + 5 * (k + 1)) := fun
      | Sum.inl x => ⟨x.1, by omega⟩
      | Sum.inr y => ⟨m + 2 + 5 * k + y.1.1, by have := y.1.2; omega⟩
    let e : S ≃g spSpineGraph m (k + 1) :=
      { toFun := toF
        invFun := fun z =>
          if h : z.1 < m + 3 + 5 * k then Sum.inl ⟨z.1, h⟩
          else Sum.inr ⟨⟨z.1 - (m + 2 + 5 * k), by omega⟩,
            by intro heq; have := congrArg Fin.val heq; grind⟩
        left_inv := fun x => by
          rcases x with ⟨a, ha⟩ | ⟨⟨b, hb⟩, hb0⟩
          · dsimp only [toF]; rw [dite_eq_left ha]
          · have hb_pos : 1 ≤ b := by
              by_contra h0; exact hb0 (Fin.ext (by grind))
            dsimp only [toF]
            rw [dite_eq_right (by omega)]
            congr 1; apply Subtype.ext; apply Fin.ext; grind
        right_inv := fun ⟨z, hz⟩ => by
          dsimp only [toF]
          split_ifs with h
          · rfl
          · apply Fin.ext; dsimp only [toF]; omega
        map_rel_iff' := by
          intro x y
          change (spSpineGraph m (k + 1)).Adj (toF x) (toF y) ↔ S.Adj x y
          rcases x with ⟨a, ha⟩ | ⟨⟨a, ha⟩, ha0⟩ <;>
          rcases y with ⟨b, hb⟩ | ⟨⟨b, hb⟩, hb0⟩
          · dsimp only [S, toF]
            rw [seriesCompose_adj_inl_inl]
            have hiff : ∀ u v : ℕ, u < m + 3 + 5 * k → v < m + 3 + 5 * k →
                (spSpinePair m (k + 1) u v ↔ spSpinePair m k u v) := by
              intro u v hu hv
              constructor
              · rintro (h | h | ⟨i, hi, h⟩)
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · refine Or.inr (Or.inr ⟨i, ?_, h⟩)
                  by_contra hge
                  have hik : i = k := by omega
                  subst hik
                  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    grind
              · rintro (h | h | ⟨i, hi, h⟩)
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr ⟨i, by omega, h⟩)
            change (spSpinePair m (k + 1) a b ∨ spSpinePair m (k + 1) b a) ↔
              (spSpinePair m k a b ∨ spSpinePair m k b a)
            rw [hiff a b ha hb, hiff b a hb ha]
          · dsimp only [S, toF]
            rw [seriesCompose_adj_inl_inr]
            have hb_pos : 1 ≤ b := by
              by_contra h0; exact hb0 (Fin.ext (by grind))
            change (spSpinePair m (k + 1) a (m + 2 + 5 * k + b) ∨
                spSpinePair m (k + 1) (m + 2 + 5 * k + b) a) ↔ _
            by_cases ha_eq : a = m + 2 + 5 * k
            · have ha_fin : (⟨a, ha⟩ : Fin (m + 3 + 5 * k)) = ⟨m + 2 + 5 * k, by omega⟩ :=
                Fin.ext ha_eq
              simp only [ha_fin, true_and]
              rw [spSpinePair_eq_blockX (by omega) (by omega) (by omega) (by omega)
                (Or.inr (by omega))]
              have h0 : (⟨a - (m + 2 + 5 * k), by omega⟩ : Fin 6) = ⟨0, by decide⟩ :=
                Fin.ext (by grind)
              have hb' : (⟨m + 2 + 5 * k + b - (m + 2 + 5 * k), by omega⟩ : Fin 6) = ⟨b, hb⟩ :=
                Fin.ext (by grind)
              rw [h0, hb']
            · have ha_ne : (⟨a, ha⟩ : Fin (m + 3 + 5 * k)) ≠ ⟨m + 2 + 5 * k, by omega⟩ :=
                fun h => ha_eq (congrArg Fin.val h)
              simp only [ha_ne, false_and, iff_false, not_or]
              constructor
              · rintro (⟨_, _, hle⟩ | ⟨_, _, hle⟩ | ⟨i, hi, h⟩)
                · omega
                · omega
                · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                    grind
              · rintro (⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨i, hi, h⟩)
                · grind
                · grind
                · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                    grind
          · dsimp only [S, toF]
            rw [seriesCompose_adj_inr_inl]
            have ha_pos : 1 ≤ a := by
              by_contra h0; exact ha0 (Fin.ext (by grind))
            change (spSpinePair m (k + 1) (m + 2 + 5 * k + a) b ∨
                spSpinePair m (k + 1) b (m + 2 + 5 * k + a)) ↔ _
            by_cases hb_eq : b = m + 2 + 5 * k
            · have hb_fin : (⟨b, hb⟩ : Fin (m + 3 + 5 * k)) = ⟨m + 2 + 5 * k, by omega⟩ :=
                Fin.ext hb_eq
              simp only [hb_fin, true_and]
              rw [spSpinePair_eq_blockX (by omega) (by omega) (by omega) (by omega)
                (Or.inl (by omega)), SimpleGraph.adj_comm]
              have h0 : (⟨b - (m + 2 + 5 * k), by omega⟩ : Fin 6) = ⟨0, by decide⟩ :=
                Fin.ext (by grind)
              have ha' : (⟨m + 2 + 5 * k + a - (m + 2 + 5 * k), by omega⟩ : Fin 6) = ⟨a, ha⟩ :=
                Fin.ext (by grind)
              rw [h0, ha']
            · have hb_ne : (⟨b, hb⟩ : Fin (m + 3 + 5 * k)) ≠ ⟨m + 2 + 5 * k, by omega⟩ :=
                fun h => hb_eq (congrArg Fin.val h)
              simp only [hb_ne, false_and, iff_false, not_or]
              constructor
              · rintro (⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨i, hi, h⟩)
                · grind
                · grind
                · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                    grind
              · rintro (⟨_, _, hle⟩ | ⟨_, _, hle⟩ | ⟨i, hi, h⟩)
                · omega
                · omega
                · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                    grind
          · dsimp only [S, toF]
            rw [seriesCompose_adj_inr_inr]
            have ha_pos : 1 ≤ a := by
              by_contra h0; exact ha0 (Fin.ext (by grind))
            have hb_pos : 1 ≤ b := by
              by_contra h0; exact hb0 (Fin.ext (by grind))
            change (spSpinePair m (k + 1) (m + 2 + 5 * k + a) (m + 2 + 5 * k + b) ∨
                spSpinePair m (k + 1) (m + 2 + 5 * k + b) (m + 2 + 5 * k + a)) ↔ _
            rw [spSpinePair_eq_blockX (by omega) (by omega) (by omega) (by omega)
              (Or.inl (by omega))]
            have ha' : (⟨m + 2 + 5 * k + a - (m + 2 + 5 * k), by omega⟩ : Fin 6) = ⟨a, ha⟩ :=
              Fin.ext (by grind)
            have hb' : (⟨m + 2 + 5 * k + b - (m + 2 + 5 * k), by omega⟩ : Fin 6) = ⟨b, hb⟩ :=
              Fin.ext (by grind)
            rw [ha', hb'] }
    exact IsTwoTerminalSeriesParallel.iso e rfl
      (Fin.ext (by change m + 2 + 5 * k + 5 = m + 2 + 5 * (k + 1); omega)) hS

/-- Exact adjacency characterization of `(satSPGame vars ψ).toSimpleGraph`. -/
theorem satSPGame_adj_iff (vars : List ℕ) (ψ : CNF ℕ)
    (a b : Fin (satSPGame vars ψ).numVertices) :
    (satSPGame vars ψ).toSimpleGraph.Adj a b ↔
      let m := ψ.length
      let n := vars.length
      (spSpinePair m n a.1 b.1 ∨ spSpinePair m n b.1 a.1) ∨
      ((a.1 = spVS ∧ b.1 = spVZ m n) ∨ (b.1 = spVS ∧ a.1 = spVZ m n)) ∨
      ((a.1 = spVZ m n ∧ b.1 = spVT m n) ∨ (b.1 = spVZ m n ∧ a.1 = spVT m n)) := by
  rw [EncodedNetworkGame.toSimpleGraph_adj]
  have hmem_iff : ∀ u v : ℕ,
      (∃ e ∈ (satSPGame vars ψ).edges, (e.u = u ∧ e.v = v) ∨ (e.u = v ∧ e.v = u)) ↔
      (spSpinePair ψ.length vars.length u v ∨ spSpinePair ψ.length vars.length v u) ∨
      ((u = spVS ∧ v = spVZ ψ.length vars.length) ∨
        (v = spVS ∧ u = spVZ ψ.length vars.length)) ∨
      ((u = spVZ ψ.length vars.length ∧ v = spVT ψ.length vars.length) ∨
        (v = spVZ ψ.length vars.length ∧ u = spVT ψ.length vars.length)) := by
    intro u v
    simp only [spDEdges_eq_append, spBlockEdges_eq_list, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨e, he, huv⟩
      rcases he with ((rfl | rfl) | ((rfl | rfl) | ⟨j, hj, rfl | rfl⟩)) |
        ⟨i, hi, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
      · dsimp only at huv
        exact Or.inr (Or.inl (huv.imp (fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩)
          (fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩)))
      · dsimp only at huv
        exact Or.inr (Or.inr (huv.imp (fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩)
          (fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩)))
      · dsimp only at huv; rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inl (Or.inl ⟨rfl, by grind⟩))
        · exact Or.inl (Or.inr (Or.inl ⟨rfl, by grind⟩))
      · dsimp only at huv; rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, by grind⟩)))
        · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨rfl, by grind⟩)))
      · dsimp only at huv; rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inl (Or.inl ⟨rfl, by grind⟩))
        · exact Or.inl (Or.inr (Or.inl ⟨rfl, by grind⟩))
      · dsimp only at huv; rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, by grind⟩)))
        · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨rfl, by grind⟩)))
      all_goals
        dsimp only at huv; rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨i, hi, by simp⟩)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨i, hi, by simp⟩)))
    · intro h
      rcases h with (h | h) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨i, hi, h⟩
        · by_cases hv1 : v = 1
          · exact ⟨_, Or.inl (Or.inr (Or.inl (Or.inl rfl))),
              Or.inl ⟨rfl, by grind⟩⟩
          · exact ⟨_, Or.inl (Or.inr (Or.inr ⟨v - 2, by omega, Or.inl rfl⟩)),
              Or.inl ⟨rfl, by grind⟩⟩
        · by_cases hv1 : v = 1
          · exact ⟨_, Or.inl (Or.inr (Or.inl (Or.inr rfl))),
              Or.inr ⟨by grind, rfl⟩⟩
          · exact ⟨_, Or.inl (Or.inr (Or.inr ⟨v - 2, by omega, Or.inr rfl⟩)),
              Or.inr ⟨by grind, rfl⟩⟩
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨_, Or.inr ⟨i, hi, Or.inl rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨_, Or.inr ⟨i, hi, Or.inr (Or.inl rfl)⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨_, Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inl rfl))⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨_, Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨_, Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩,
              Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨_, Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩,
              Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨_, Or.inr ⟨i, hi,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨_, Or.inr ⟨i, hi,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))⟩, Or.inl ⟨rfl, rfl⟩⟩
      · rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨i, hi, h⟩
        · by_cases hu1 : u = 1
          · exact ⟨_, Or.inl (Or.inr (Or.inl (Or.inl rfl))),
              Or.inr ⟨rfl, by grind⟩⟩
          · exact ⟨_, Or.inl (Or.inr (Or.inr ⟨u - 2, by omega, Or.inl rfl⟩)),
              Or.inr ⟨rfl, by grind⟩⟩
        · by_cases hu1 : u = 1
          · exact ⟨_, Or.inl (Or.inr (Or.inl (Or.inr rfl))),
              Or.inl ⟨by grind, rfl⟩⟩
          · exact ⟨_, Or.inl (Or.inr (Or.inr ⟨u - 2, by omega, Or.inr rfl⟩)),
              Or.inl ⟨by grind, rfl⟩⟩
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨_, Or.inr ⟨i, hi, Or.inl rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨_, Or.inr ⟨i, hi, Or.inr (Or.inl rfl)⟩, Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨_, Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inl rfl))⟩, Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨_, Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨_, Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩,
              Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨_, Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩,
              Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨_, Or.inr ⟨i, hi,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩, Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨_, Or.inr ⟨i, hi,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))⟩, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨_, Or.inl (Or.inl (Or.inl rfl)), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, Or.inl (Or.inl (Or.inl rfl)), Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨_, Or.inl (Or.inl (Or.inr rfl)), Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, Or.inl (Or.inl (Or.inr rfl)), Or.inr ⟨rfl, rfl⟩⟩
  rw [hmem_iff]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    intro heq
    have hv : a.1 = b.1 := congrArg Fin.val heq
    rcases h with (h | h) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact spSpinePair_ne h hv
    · exact spSpinePair_ne h hv.symm
    · grind
    · grind
    · grind
    · grind

/-- `(satSPGame vars ψ).toSimpleGraph` is two-terminal series-parallel between `spVS` and `spVT`. -/
theorem satSPGame_isTwoTerminalSP (vars : List ℕ) (ψ : CNF ℕ) :
    IsTwoTerminalSeriesParallel (satSPGame vars ψ).toSimpleGraph
      ⟨spVS, by grind⟩
      ⟨spVT ψ.length vars.length, by grind⟩ := by
  set m := ψ.length
  set n := vars.length
  let P := parallelCompose (spSpineGraph m n) ⟨0, by omega⟩ ⟨m + 2 + 5 * n, by omega⟩
    (SimpleGraph.pathGraph 3) ⟨0, by decide⟩ ⟨2, by decide⟩
  have hP : IsTwoTerminalSeriesParallel P (Sum.inl ⟨0, by omega⟩)
      (Sum.inl ⟨m + 2 + 5 * n, by omega⟩) :=
    IsTwoTerminalSeriesParallel.parallel (spSpineGraph_isTwoTerminalSP m n)
      isTwoTerminalSeriesParallel_pathGraph_three
  have hnum : (satSPGame vars ψ).numVertices = m + 4 + 5 * n := rfl
  let toF : (Fin (m + 3 + 5 * n) ⊕ {y : Fin 3 // y ≠ ⟨0, by decide⟩ ∧ y ≠ ⟨2, by decide⟩}) →
      Fin (satSPGame vars ψ).numVertices := fun
    | Sum.inl x => ⟨x.1, by rw [hnum]; omega⟩
    | Sum.inr _ => ⟨spVZ m n, by rw [hnum]; grind⟩
  let e : P ≃g (satSPGame vars ψ).toSimpleGraph :=
    { toFun := toF
      invFun := fun z =>
        if h : z.1 < m + 3 + 5 * n then Sum.inl ⟨z.1, h⟩
        else Sum.inr ⟨⟨1, by decide⟩, by decide, by decide⟩
      left_inv := fun x => by
        rcases x with ⟨a, ha⟩ | ⟨⟨b, hb⟩, hb0, hb2⟩
        · dsimp only [toF]; rw [dite_eq_left ha]
        · have hb0' : b ≠ 0 := fun h => hb0 (Fin.ext h)
          have hb2' : b ≠ 2 := fun h => hb2 (Fin.ext h)
          have hb1 : b = 1 := by omega
          subst hb1
          dsimp only [toF]; rw [dite_eq_right (by grind)]
      right_inv := fun ⟨z, hz⟩ => by
        dsimp only [toF]
        split_ifs with h
        · rfl
        · apply Fin.ext; dsimp only [toF]; rw [hnum] at hz; grind
      map_rel_iff' := by
        intro x y
        change (satSPGame vars ψ).toSimpleGraph.Adj (toF x) (toF y) ↔ P.Adj x y
        rcases x with ⟨a, ha⟩ | ⟨⟨a, ha⟩, ha0, ha2⟩ <;>
        rcases y with ⟨b, hb⟩ | ⟨⟨b, hb⟩, hb0, hb2⟩
        · dsimp only [P, toF]
          rw [parallelCompose_adj_inl_inl, satSPGame_adj_iff]
          have hp3 : ¬ (SimpleGraph.pathGraph 3).Adj ⟨0, by decide⟩ ⟨2, by decide⟩ := by
            simp [SimpleGraph.pathGraph_adj]
          simp only [hp3, and_false, or_false]
          change (spSpinePair m n a b ∨ spSpinePair m n b a) ∨
            ((a = spVS ∧ b = spVZ m n) ∨ (b = spVS ∧ a = spVZ m n)) ∨
            ((a = spVZ m n ∧ b = spVT m n) ∨ (b = spVZ m n ∧ a = spVT m n)) ↔
            (spSpinePair m n a b ∨ spSpinePair m n b a)
          have hne_a : a ≠ spVZ m n := by grind
          have hne_b : b ≠ spVZ m n := by grind
          simp [hne_a, hne_b]
        · have hb0' : b ≠ 0 := fun h => hb0 (Fin.ext h)
          have hb2' : b ≠ 2 := fun h => hb2 (Fin.ext h)
          have hb1 : b = 1 := by omega
          subst hb1
          dsimp only [P, toF]
          rw [parallelCompose_adj_inl_inr, satSPGame_adj_iff]
          have h01 : (SimpleGraph.pathGraph 3).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
            simp [SimpleGraph.pathGraph_adj]
          have h21 : (SimpleGraph.pathGraph 3).Adj ⟨2, by decide⟩ ⟨1, by decide⟩ := by
            simp [SimpleGraph.pathGraph_adj]
          simp only [h01, h21, and_true, Fin.mk.injEq]
          have hno1 : ¬ spSpinePair m n a (spVZ m n) := by
            rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨i, hi, h⟩)
            · grind
            · grind
            · rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
                ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
                grind
          have hno2 : ¬ spSpinePair m n (spVZ m n) a := by
            rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨i, hi, h⟩)
            · grind
            · grind
            · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
                ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
                grind
          have hne_a : a ≠ spVZ m n := by grind
          change (spSpinePair m n a (spVZ m n) ∨ spSpinePair m n (spVZ m n) a) ∨
            ((a = spVS ∧ spVZ m n = spVZ m n) ∨ (spVZ m n = spVS ∧ a = spVZ m n)) ∨
            ((a = spVZ m n ∧ spVZ m n = spVT m n) ∨ (spVZ m n = spVZ m n ∧ a = spVT m n)) ↔ _
          simp only [hno1, hno2, or_self, false_or, hne_a, false_and, and_false, and_true,
            true_and, or_false]
        · have ha0' : a ≠ 0 := fun h => ha0 (Fin.ext h)
          have ha2' : a ≠ 2 := fun h => ha2 (Fin.ext h)
          have ha1 : a = 1 := by omega
          subst ha1
          dsimp only [P, toF]
          rw [parallelCompose_adj_inr_inl, satSPGame_adj_iff]
          have h10 : (SimpleGraph.pathGraph 3).Adj ⟨1, by decide⟩ ⟨0, by decide⟩ := by
            simp [SimpleGraph.pathGraph_adj]
          have h12 : (SimpleGraph.pathGraph 3).Adj ⟨1, by decide⟩ ⟨2, by decide⟩ := by
            simp [SimpleGraph.pathGraph_adj]
          simp only [h10, h12, and_true, Fin.mk.injEq]
          have hno1 : ¬ spSpinePair m n (spVZ m n) b := by
            rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨i, hi, h⟩)
            · grind
            · grind
            · rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
                ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
                grind
          have hno2 : ¬ spSpinePair m n b (spVZ m n) := by
            rintro (⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨i, hi, h⟩)
            · grind
            · grind
            · rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
                ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
                grind
          have hne_b : b ≠ spVZ m n := by grind
          change (spSpinePair m n (spVZ m n) b ∨ spSpinePair m n b (spVZ m n)) ∨
            ((spVZ m n = spVS ∧ b = spVZ m n) ∨ (b = spVS ∧ spVZ m n = spVZ m n)) ∨
            ((spVZ m n = spVZ m n ∧ b = spVT m n) ∨ (b = spVZ m n ∧ spVZ m n = spVT m n)) ↔ _
          simp only [hno1, hno2, or_self, false_or, hne_b, false_and, and_false, true_and,
            and_true, or_false]
        · have ha0' : a ≠ 0 := fun h => ha0 (Fin.ext h)
          have ha2' : a ≠ 2 := fun h => ha2 (Fin.ext h)
          have hb0' : b ≠ 0 := fun h => hb0 (Fin.ext h)
          have hb2' : b ≠ 2 := fun h => hb2 (Fin.ext h)
          have ha1 : a = 1 := by omega
          have hb1 : b = 1 := by omega
          subst ha1; subst hb1
          dsimp only [P, toF]
          rw [parallelCompose_adj_inr_inr, satSPGame_adj_iff]
          simp only [SimpleGraph.irrefl, iff_false, not_or]
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · intro h; exact spSpinePair_ne h rfl
          · intro h; exact spSpinePair_ne h rfl
          · rintro ⟨h, _⟩; grind
          · rintro ⟨h, _⟩; grind
          · rintro ⟨_, h⟩; grind
          · rintro ⟨_, h⟩; grind }
  exact IsTwoTerminalSeriesParallel.iso e rfl rfl hP

/-! ### Adjacency, Well-Formedness, and Target State `satSPState` -/

/-- Vertex index in `Fin (satSPGame vars ψ).numVertices` from a bound on `spNumVertices`. -/
abbrev spF (vars : List ℕ) (ψ : CNF ℕ) (v : ℕ) (hv : v < spNumVertices ψ.length vars.length) :
    Fin (satSPGame vars ψ).numVertices := ⟨v, hv⟩

theorem satSPGame_wellFormed (vars : List ℕ) (ψ : CNF ℕ) : (satSPGame vars ψ).WellFormed := by
  intro i
  have hpi : (satSPGame vars ψ).players[i] = (spVS, spVT ψ.length vars.length) := by
    dsimp only; exact List.getElem_replicate _
  rw [hpi]
  have hs : spVS < (satSPGame vars ψ).numVertices := by
    grind
  have ht : spVT ψ.length vars.length < (satSPGame vars ψ).numVertices := by
    grind
  have hz : spVZ ψ.length vars.length < (satSPGame vars ψ).numVertices := by
    grind
  refine ⟨hs, ht, ?_⟩
  have h1 : (satSPGame vars ψ).toSimpleGraph.Adj ⟨spVS, hs⟩ ⟨spVZ ψ.length vars.length, hz⟩ := by
    rw [satSPGame_adj_iff]; exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
  have h2 : (satSPGame vars ψ).toSimpleGraph.Adj ⟨spVZ ψ.length vars.length, hz⟩
      ⟨spVT ψ.length vars.length, ht⟩ := by
    rw [satSPGame_adj_iff]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  exact (SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2)

theorem satSPGame_players_symm (vars : List ℕ) (ψ : CNF ℕ)
    (i : Fin (satSPGame vars ψ).players.length) :
    (satSPGame vars ψ).players[i] = (spVS, spVT ψ.length vars.length) := by
  dsimp only; exact List.getElem_replicate _

/-- Adjacency helper: every vertex in `satSPGame` along a valid block segment is adjacent. -/
theorem satSPGame_adj_s_z (vars : List ℕ) (ψ : CNF ℕ) :
    (satSPGame vars ψ).toSimpleGraph.Adj
      ⟨spVS, by grind⟩
      ⟨spVZ ψ.length vars.length, by grind⟩ := by
  rw [satSPGame_adj_iff]; exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))

theorem satSPGame_adj_z_t (vars : List ℕ) (ψ : CNF ℕ) :
    (satSPGame vars ψ).toSimpleGraph.Adj
      ⟨spVZ ψ.length vars.length, by grind⟩
      ⟨spVT ψ.length vars.length, by grind⟩ := by
  rw [satSPGame_adj_iff]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem satSPGame_adj_s_d (vars : List ℕ) (ψ : CNF ℕ) {k : ℕ} (hk : k ≤ ψ.length) :
    (satSPGame vars ψ).toSimpleGraph.Adj
      ⟨spVS, by grind⟩
      ⟨spVD k, by grind⟩ := by
  rw [satSPGame_adj_iff]
  exact Or.inl (Or.inl (Or.inl ⟨rfl, by grind,
    by grind⟩))

theorem satSPGame_adj_d_u0 (vars : List ℕ) (ψ : CNF ℕ) {k : ℕ} (hk : k ≤ ψ.length) :
    (satSPGame vars ψ).toSimpleGraph.Adj
      ⟨spVD k, by grind⟩
      ⟨spVU ψ.length 0, by grind⟩ := by
  rw [satSPGame_adj_iff]
  exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, by grind,
    by grind⟩)))

theorem satSPGame_adj_u_w (vars : List ℕ) (ψ : CNF ℕ) {i : ℕ} (hi : i < vars.length) :
    (satSPGame vars ψ).toSimpleGraph.Adj
      ⟨spVU ψ.length i, by grind⟩
      ⟨spVW ψ.length i, by grind⟩ := by
  rw [satSPGame_adj_iff]
  exact Or.inl (Or.inl (Or.inr (Or.inr ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩)))

theorem satSPGame_adj_u_alpha (vars : List ℕ) (ψ : CNF ℕ) {i : ℕ} (hi : i < vars.length) :
    (satSPGame vars ψ).toSimpleGraph.Adj
      ⟨spVU ψ.length i, by grind⟩
      ⟨spVAlpha ψ.length i, by grind⟩ := by
  rw [satSPGame_adj_iff]
  exact Or.inl (Or.inl (Or.inr (Or.inr ⟨i, hi, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)))

theorem satSPGame_adj_alpha_w (vars : List ℕ) (ψ : CNF ℕ) {i : ℕ} (hi : i < vars.length) :
    (satSPGame vars ψ).toSimpleGraph.Adj
      ⟨spVAlpha ψ.length i, by grind⟩
      ⟨spVW ψ.length i, by grind⟩ := by
  rw [satSPGame_adj_iff]
  exact Or.inl (Or.inl (Or.inr (Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)))

theorem satSPGame_adj_w_u1 (vars : List ℕ) (ψ : CNF ℕ) {i : ℕ} (hi : i < vars.length) :
    (satSPGame vars ψ).toSimpleGraph.Adj
      ⟨spVW ψ.length i, by grind⟩
      ⟨spVU ψ.length (i + 1), by grind⟩ := by
  rw [satSPGame_adj_iff]
  exact Or.inl (Or.inl (Or.inr (Or.inr ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩)))

theorem satSPGame_adj_w_beta (vars : List ℕ) (ψ : CNF ℕ) {i : ℕ} (hi : i < vars.length) :
    (satSPGame vars ψ).toSimpleGraph.Adj
      ⟨spVW ψ.length i, by grind⟩
      ⟨spVBeta ψ.length i, by grind⟩ := by
  rw [satSPGame_adj_iff]
  exact Or.inl (Or.inl (Or.inr (Or.inr ⟨i, hi,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩)))

theorem satSPGame_adj_beta_u1 (vars : List ℕ) (ψ : CNF ℕ) {i : ℕ} (hi : i < vars.length) :
    (satSPGame vars ψ).toSimpleGraph.Adj
      ⟨spVBeta ψ.length i, by grind⟩
      ⟨spVU ψ.length (i + 1), by grind⟩ := by
  rw [satSPGame_adj_iff]
  exact Or.inl (Or.inl (Or.inr (Or.inr ⟨i, hi,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩)))

theorem satSPGame_adj_u_gamma (vars : List ℕ) (ψ : CNF ℕ) {i : ℕ} (hi : i < vars.length) :
    (satSPGame vars ψ).toSimpleGraph.Adj
      ⟨spVU ψ.length i, by grind⟩
      ⟨spVGamma ψ.length i, by grind⟩ := by
  rw [satSPGame_adj_iff]
  exact Or.inl (Or.inl (Or.inr (Or.inr ⟨i, hi,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩)))

theorem satSPGame_adj_gamma_u1 (vars : List ℕ) (ψ : CNF ℕ) {i : ℕ} (hi : i < vars.length) :
    (satSPGame vars ψ).toSimpleGraph.Adj
      ⟨spVGamma ψ.length i, by grind⟩
      ⟨spVU ψ.length (i + 1), by grind⟩ := by
  rw [satSPGame_adj_iff]
  exact Or.inl (Or.inl (Or.inr (Or.inr ⟨i, hi,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))⟩)))

/-! ### Construction of Simple Walks Along Spine Blocks -/

private theorem walk_append_support_tail {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).support = p.support ++ q.support.tail := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih]

/-- Walk inside block `X_i` (`u_i → u_{i+1}`) for witness player `p_k`. -/
def spWitnessBlockWalk (vars : List ℕ) (ψ : CNF ℕ) (k i : ℕ) (hi : i < vars.length) :
    (satSPGame vars ψ).toSimpleGraph.Walk
      ⟨spVU ψ.length i, by grind⟩
      ⟨spVU ψ.length (i + 1), by grind⟩ :=
  if i = k then
    SimpleGraph.Walk.cons (satSPGame_adj_u_gamma vars ψ hi)
      (SimpleGraph.Walk.cons (satSPGame_adj_gamma_u1 vars ψ hi) .nil)
  else
    SimpleGraph.Walk.cons (satSPGame_adj_u_alpha vars ψ hi)
      (SimpleGraph.Walk.cons (satSPGame_adj_alpha_w vars ψ hi)
        (SimpleGraph.Walk.cons (satSPGame_adj_w_beta vars ψ hi)
          (SimpleGraph.Walk.cons (satSPGame_adj_beta_u1 vars ψ hi) .nil)))

/-- Walk inside block `X_i` (`u_i → u_{i+1}`) for clause `c`. -/
def spClauseBlockWalk (vars : List ℕ) (ψ : CNF ℕ) (c : Clause ℕ) (i : ℕ) (hi : i < vars.length) :
    (satSPGame vars ψ).toSimpleGraph.Walk
      ⟨spVU ψ.length i, by grind⟩
      ⟨spVU ψ.length (i + 1), by grind⟩ :=
  let v := vars.getD i 0
  let wA : (satSPGame vars ψ).toSimpleGraph.Walk
      ⟨spVU ψ.length i, by grind⟩
      ⟨spVW ψ.length i, by grind⟩ :=
    if clauseHasNeg c v then
      SimpleGraph.Walk.cons (satSPGame_adj_u_w vars ψ hi) .nil
    else
      SimpleGraph.Walk.cons (satSPGame_adj_u_alpha vars ψ hi)
        (SimpleGraph.Walk.cons (satSPGame_adj_alpha_w vars ψ hi) .nil)
  let wB : (satSPGame vars ψ).toSimpleGraph.Walk
      ⟨spVW ψ.length i, by grind⟩
      ⟨spVU ψ.length (i + 1), by grind⟩ :=
    if clauseHasPos c v then
      SimpleGraph.Walk.cons (satSPGame_adj_w_u1 vars ψ hi) .nil
    else
      SimpleGraph.Walk.cons (satSPGame_adj_w_beta vars ψ hi)
        (SimpleGraph.Walk.cons (satSPGame_adj_beta_u1 vars ψ hi) .nil)
  wA.append wB

theorem spWitnessBlockWalk_support_tail (vars : List ℕ) (ψ : CNF ℕ) (k i : ℕ)
    (hi : i < vars.length) :
    (spWitnessBlockWalk vars ψ k i hi).support.tail.map Fin.val =
      spWitnessBlockPath ψ.length k i := by
  rw [spWitnessBlockPath_eq_ite]
  unfold spWitnessBlockWalk
  split_ifs <;> rfl

theorem spClauseBlockWalk_support_tail (vars : List ℕ) (ψ : CNF ℕ) (c : Clause ℕ) (i : ℕ)
    (hi : i < vars.length) :
    (spClauseBlockWalk vars ψ c i hi).support.tail.map Fin.val =
      spClauseBlockPath vars ψ.length c i := by
  rw [spClauseBlockPath_eq_append]
  dsimp only [spClauseBlockWalk]
  cases clauseHasNeg c (vars.getD i 0) <;> cases clauseHasPos c (vars.getD i 0) <;> rfl

/-- Chain block walks from `u_0` to `u_r` (`r ≤ n`). -/
def spChainWalk (vars : List ℕ) (ψ : CNF ℕ)
    (blk : (i : ℕ) → (hi : i < vars.length) →
      (satSPGame vars ψ).toSimpleGraph.Walk
        ⟨spVU ψ.length i, by grind⟩
        ⟨spVU ψ.length (i + 1), by grind⟩) :
    (r : ℕ) → (hr : r ≤ vars.length) →
      (satSPGame vars ψ).toSimpleGraph.Walk
        ⟨spVU ψ.length 0, by grind⟩
        ⟨spVU ψ.length r, by grind⟩
  | 0, _ => .nil
  | r + 1, hr => (spChainWalk vars ψ blk r (by omega)).append (blk r (by omega))

theorem spChainWalk_support_tail (vars : List ℕ) (ψ : CNF ℕ)
    (blk : (i : ℕ) → (hi : i < vars.length) →
      (satSPGame vars ψ).toSimpleGraph.Walk
        ⟨spVU ψ.length i, by grind⟩
        ⟨spVU ψ.length (i + 1), by grind⟩)
    (blkPath : ℕ → List ℕ)
    (hblk : ∀ i (hi : i < vars.length), (blk i hi).support.tail.map Fin.val = blkPath i) :
    ∀ (r : ℕ) (hr : r ≤ vars.length),
      (spChainWalk vars ψ blk r hr).support.tail.map Fin.val =
        (List.range r).flatMap blkPath := by
  intro r hr
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [spChainWalk, walk_append_support_tail, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]
    have hne : (spChainWalk vars ψ blk r (by omega)).support ≠ [] :=
      SimpleGraph.Walk.support_ne_nil _
    rw [List.tail_append_of_ne_nil hne, List.map_append, ih (by omega), hblk r (by omega)]

theorem spChainWalk_edges (vars : List ℕ) (ψ : CNF ℕ)
    (blk : (i : ℕ) → (hi : i < vars.length) →
      (satSPGame vars ψ).toSimpleGraph.Walk
        ⟨spVU ψ.length i, by grind⟩
        ⟨spVU ψ.length (i + 1), by grind⟩)
    (r : ℕ) (hr : r ≤ vars.length) :
    ∀ e, e ∈ (spChainWalk vars ψ blk r hr).edges ↔
      ∃ (i : ℕ) (hi : i < r), e ∈ (blk i (by omega)).edges := by
  induction r with
  | zero => intro e; simp [spChainWalk]
  | succ r ih =>
    intro e
    simp only [spChainWalk, SimpleGraph.Walk.edges_append, List.mem_append, ih (by omega)]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨r, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases hir : i < r
      · exact Or.inl ⟨i, hir, h⟩
      · have heq : i = r := by omega
        subst heq; exact Or.inr h

private theorem spChainWalk_support_nodup (vars : List ℕ) (ψ : CNF ℕ)
    (blk : (i : ℕ) → (hi : i < vars.length) →
      (satSPGame vars ψ).toSimpleGraph.Walk
        ⟨spVU ψ.length i, by grind⟩
        ⟨spVU ψ.length (i + 1), by grind⟩)
    (hblk_nd : ∀ i (hi : i < vars.length), (blk i hi).support.Nodup)
    (hblk_range : ∀ i (hi : i < vars.length), ∀ v ∈ (blk i hi).support.tail,
      spVU ψ.length i < v.1 ∧ v.1 ≤ spVU ψ.length (i + 1)) :
    ∀ (r : ℕ) (hr : r ≤ vars.length),
      (spChainWalk vars ψ blk r hr).support.Nodup ∧
      ∀ v ∈ (spChainWalk vars ψ blk r hr).support,
        spVU ψ.length 0 ≤ v.1 ∧ v.1 ≤ spVU ψ.length r := by
  intro r hr
  induction r with
  | zero =>
    refine ⟨by simp [spChainWalk], fun v hv => ?_⟩
    simp only [spChainWalk, SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    subst hv; exact ⟨le_rfl, le_rfl⟩
  | succ r ih =>
    obtain ⟨hnd, hrg⟩ := ih (by omega)
    have hsup : (spChainWalk vars ψ blk (r + 1) hr).support =
        (spChainWalk vars ψ blk r (by omega)).support ++ (blk r (by omega)).support.tail :=
      walk_append_support_tail _ _
    have htail_nd : (blk r (by omega)).support.tail.Nodup :=
      (hblk_nd r (by omega)).tail
    refine ⟨?_, ?_⟩
    · rw [hsup, List.nodup_append]
      refine ⟨hnd, htail_nd, fun a ha b hb hab => ?_⟩
      subst hab
      have h1 := (hrg a ha).2
      have h2 := (hblk_range r (by omega) a hb).1
      omega
    · intro v hv
      rw [hsup, List.mem_append] at hv
      rcases hv with h1 | h2
      · have h := hrg v h1
        exact ⟨h.1, le_trans h.2 (by grind)⟩
      · have h := hblk_range r (by omega) v h2
        exact ⟨le_trans (by grind) (le_of_lt h.1), h.2⟩

theorem spWitnessBlockWalk_nd (vars : List ℕ) (ψ : CNF ℕ) (k i : ℕ)
    (hi : i < vars.length) :
    (spWitnessBlockWalk vars ψ k i hi).support.Nodup ∧
    ∀ v ∈ (spWitnessBlockWalk vars ψ k i hi).support.tail,
      spVU ψ.length i < v.1 ∧ v.1 ≤ spVU ψ.length (i + 1) := by
  unfold spWitnessBlockWalk; split_ifs
  · refine ⟨?_, ?_⟩
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, Fin.ext_iff,
        List.nodup_nil, and_true]
      exact ⟨⟨by grind, by grind⟩, by grind⟩
    · intro v hv
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> grind
  · refine ⟨?_, ?_⟩
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, Fin.ext_iff,
        List.nodup_nil, and_true]
      exact ⟨⟨by grind, by grind, by grind, by grind⟩,
        ⟨by grind, by grind, by grind⟩, ⟨by grind, by grind⟩, by grind⟩
    · intro v hv
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> grind

theorem spClauseBlockWalk_nd (vars : List ℕ) (ψ : CNF ℕ) (c : Clause ℕ) (i : ℕ)
    (hi : i < vars.length) :
    (spClauseBlockWalk vars ψ c i hi).support.Nodup ∧
    ∀ v ∈ (spClauseBlockWalk vars ψ c i hi).support.tail,
      spVU ψ.length i < v.1 ∧ v.1 ≤ spVU ψ.length (i + 1) := by
  dsimp only [spClauseBlockWalk]
  cases clauseHasNeg c (vars.getD i 0) <;> cases clauseHasPos c (vars.getD i 0) <;>
    simp only [Bool.false_eq_true, ite_true, ite_false]
  · refine ⟨?_, ?_⟩
    · simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append,
        SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, Fin.ext_iff,
        List.nodup_nil, and_true]
      exact ⟨⟨by grind, by grind, by grind, by grind⟩,
        ⟨by grind, by grind, by grind⟩, ⟨by grind, by grind⟩, by grind⟩
    · intro v hv
      simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append,
        SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> grind
  · refine ⟨?_, ?_⟩
    · simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append,
        SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, Fin.ext_iff,
        List.nodup_nil, and_true]
      exact ⟨⟨by grind, by grind, by grind⟩, ⟨by grind, by grind⟩, by grind⟩
    · intro v hv
      simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append,
        SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> grind
  · refine ⟨?_, ?_⟩
    · simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append,
        SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, Fin.ext_iff,
        List.nodup_nil, and_true]
      exact ⟨⟨by grind, by grind, by grind⟩, ⟨by grind, by grind⟩, by grind⟩
    · intro v hv
      simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append,
        SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> grind
  · refine ⟨?_, ?_⟩
    · simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append,
        SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, Fin.ext_iff,
        List.nodup_nil, and_true]
      exact ⟨⟨by grind, by grind⟩, by grind⟩
    · intro v hv
      simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append,
        SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> grind

/-- Build a full simple `s → t` path through entry path `k` and block walks `blk`. -/
def spFullPath (vars : List ℕ) (ψ : CNF ℕ) (k : ℕ) (hk : k ≤ ψ.length)
    (blk : (i : ℕ) → (hi : i < vars.length) →
      (satSPGame vars ψ).toSimpleGraph.Walk
        ⟨spVU ψ.length i, by grind⟩
        ⟨spVU ψ.length (i + 1), by grind⟩)
    (hblk_nd : ∀ i (hi : i < vars.length), (blk i hi).support.Nodup)
    (hblk_range : ∀ i (hi : i < vars.length), ∀ v ∈ (blk i hi).support.tail,
      spVU ψ.length i < v.1 ∧ v.1 ≤ spVU ψ.length (i + 1)) :
    (satSPGame vars ψ).toSimpleGraph.Path
      ⟨spVS, by grind⟩
      ⟨spVT ψ.length vars.length, by grind⟩ :=
  let wChain : (satSPGame vars ψ).toSimpleGraph.Walk
      ⟨spVU ψ.length 0, by grind⟩
      ⟨spVT ψ.length vars.length, by grind⟩ :=
    walkCast rfl (Fin.ext (by dsimp only)) (spChainWalk vars ψ blk vars.length le_rfl)
  let w : (satSPGame vars ψ).toSimpleGraph.Walk
      ⟨spVS, by grind⟩
      ⟨spVT ψ.length vars.length, by grind⟩ :=
    SimpleGraph.Walk.cons (satSPGame_adj_s_d vars ψ hk)
      (SimpleGraph.Walk.cons (satSPGame_adj_d_u0 vars ψ hk) wChain)
  ⟨w, SimpleGraph.Walk.IsPath.mk' (by
    obtain ⟨hnd, hrg⟩ := spChainWalk_support_nodup vars ψ blk hblk_nd hblk_range vars.length le_rfl
    have hwsup : w.support =
        ⟨spVS, by grind⟩ ::
        ⟨spVD k, by grind⟩ :: wChain.support := rfl
    have hcsup : wChain.support = (spChainWalk vars ψ blk vars.length le_rfl).support :=
      walkCast_support _ _ _
    rw [hwsup, hcsup, List.nodup_cons, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨?_, ?_⟩, ?_, hnd⟩
    · intro h; have := congrArg Fin.val h; grind
    · intro hmem
      have hge := (hrg _ hmem).1
      grind
    · intro hmem
      have hge := (hrg _ hmem).1
      grind)⟩

theorem spFullPath_support (vars : List ℕ) (ψ : CNF ℕ) (k : ℕ) (hk : k ≤ ψ.length)
    (blk : (i : ℕ) → (hi : i < vars.length) →
      (satSPGame vars ψ).toSimpleGraph.Walk
        ⟨spVU ψ.length i, by grind⟩
        ⟨spVU ψ.length (i + 1), by grind⟩)
    (hblk_nd : ∀ i (hi : i < vars.length), (blk i hi).support.Nodup)
    (hblk_range : ∀ i (hi : i < vars.length), ∀ v ∈ (blk i hi).support.tail,
      spVU ψ.length i < v.1 ∧ v.1 ≤ spVU ψ.length (i + 1)) :
    (spFullPath vars ψ k hk blk hblk_nd hblk_range).1.support =
      ⟨spVS, by grind⟩ ::
      ⟨spVD k, by grind⟩ ::
      (spChainWalk vars ψ blk vars.length le_rfl).support := by
  dsimp only [spFullPath, SimpleGraph.Walk.support_cons]
  rw [walkCast_support]

theorem spFullPath_edges (vars : List ℕ) (ψ : CNF ℕ) (k : ℕ) (hk : k ≤ ψ.length)
    (blk : (i : ℕ) → (hi : i < vars.length) →
      (satSPGame vars ψ).toSimpleGraph.Walk
        ⟨spVU ψ.length i, by grind⟩
        ⟨spVU ψ.length (i + 1), by grind⟩)
    (hblk_nd : ∀ i (hi : i < vars.length), (blk i hi).support.Nodup)
    (hblk_range : ∀ i (hi : i < vars.length), ∀ v ∈ (blk i hi).support.tail,
      spVU ψ.length i < v.1 ∧ v.1 ≤ spVU ψ.length (i + 1)) :
    (spFullPath vars ψ k hk blk hblk_nd hblk_range).1.edges =
      s(⟨spVS, by grind⟩,
        ⟨spVD k, by grind⟩) ::
      s(⟨spVD k, by grind⟩,
        ⟨spVU ψ.length 0, by grind⟩) ::
      (spChainWalk vars ψ blk vars.length le_rfl).edges := by
  dsimp only [spFullPath]
  simp only [SimpleGraph.Walk.edges_cons, walkCast_edges]

/-- The canonical strategy profile `satSPState` matching `satSPStatePaths`. -/
noncomputable def satSPState (vars : List ℕ) (ψ : CNF ℕ) :
    ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).State := fun i =>
  (if h : i.1 < vars.length then
    pathCast (G := (satSPGame vars ψ).toSimpleGraph)
      (Fin.ext (by
        change spVS = ((satSPGame vars ψ).players[i]).1
        rw [satSPGame_players_symm]))
      (Fin.ext (by
        change spVT ψ.length vars.length = ((satSPGame vars ψ).players[i]).2
        rw [satSPGame_players_symm]))
      (spFullPath vars ψ 0 (Nat.zero_le _) (spWitnessBlockWalk vars ψ i.1)
        (fun r hr => (spWitnessBlockWalk_nd vars ψ i.1 r hr).1)
        (fun r hr => (spWitnessBlockWalk_nd vars ψ i.1 r hr).2))
  else
    have hi : i.1 < vars.length + ψ.length := by
      have := i.2; simpa using this
    let j := i.1 - vars.length
    pathCast (G := (satSPGame vars ψ).toSimpleGraph)
      (Fin.ext (by
        change spVS = ((satSPGame vars ψ).players[i]).1
        rw [satSPGame_players_symm]))
      (Fin.ext (by
        change spVT ψ.length vars.length = ((satSPGame vars ψ).players[i]).2
        rw [satSPGame_players_symm]))
      (spFullPath vars ψ (j + 1) (by omega) (spClauseBlockWalk vars ψ (ψ.getD j []))
        (fun r hr => (spClauseBlockWalk_nd vars ψ (ψ.getD j []) r hr).1)
        (fun r hr => (spClauseBlockWalk_nd vars ψ (ψ.getD j []) r hr).2)) :
    (satSPGame vars ψ).toSimpleGraph.Path
      (((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).source i)
      (((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).sink i))

theorem satSPStatePaths_length (vars : List ℕ) (ψ : CNF ℕ) :
    (satSPStatePaths vars ψ).length = (satSPGame vars ψ).players.length := by
  simp [satSPStatePaths_eq_append]

theorem satSPState_matches_paths (vars : List ℕ) (ψ : CNF ℕ)
    (i : Fin (satSPGame vars ψ).players.length) :
    (satSPState vars ψ i).1.support.map Fin.val = (satSPStatePaths vars ψ).getD i.1 [] := by
  have hi : i.1 < vars.length + ψ.length := by
    have := i.2; simpa using this
  dsimp only [satSPState]
  by_cases h : i.1 < vars.length
  · rw [dite_eq_left h]
    refine (congrArg (List.map Fin.val) ((pathCast_support _ _ _).trans
      (spFullPath_support _ _ _ _ _ _ _))).trans ?_
    have hhead : (spChainWalk vars ψ (spWitnessBlockWalk vars ψ i.1) vars.length le_rfl).support =
        ⟨spVU ψ.length 0, by grind⟩ ::
        (spChainWalk vars ψ (spWitnessBlockWalk vars ψ i.1) vars.length le_rfl).support.tail := by
      cases hs :
        (spChainWalk vars ψ (spWitnessBlockWalk vars ψ i.1) vars.length le_rfl).support with
      | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil _)
      | cons x xs =>
        have hhd := SimpleGraph.Walk.head_support
          (spChainWalk vars ψ (spWitnessBlockWalk vars ψ i.1) vars.length le_rfl)
        simp only [hs, List.head_cons] at hhd
        simp [hhd]
    rw [hhead, List.map_cons, List.map_cons, List.map_cons,
      spChainWalk_support_tail vars ψ _ (spWitnessBlockPath ψ.length i.1)
        (fun r hr => spWitnessBlockWalk_support_tail vars ψ i.1 r hr) vars.length le_rfl]
    simp only [satSPStatePaths_eq_append, List.getD_eq_getElem?_getD, List.cons_append,
      List.nil_append]
    rw [List.getElem?_append_left (by simp [h]), List.getElem?_map, List.getElem?_range h]
    rfl
  · rw [dite_eq_right h]
    set j := i.1 - vars.length
    refine (congrArg (List.map Fin.val) ((pathCast_support _ _ _).trans
      (spFullPath_support _ _ _ _ _ _ _))).trans ?_
    have hhead : (spChainWalk vars ψ (spClauseBlockWalk vars ψ (ψ.getD j []))
          vars.length le_rfl).support =
        ⟨spVU ψ.length 0, by grind⟩ ::
        (spChainWalk vars ψ (spClauseBlockWalk vars ψ (ψ.getD j []))
          vars.length le_rfl).support.tail := by
      cases hs : (spChainWalk vars ψ (spClauseBlockWalk vars ψ (ψ.getD j []))
          vars.length le_rfl).support with
      | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil _)
      | cons x xs =>
        have hhd := SimpleGraph.Walk.head_support
          (spChainWalk vars ψ (spClauseBlockWalk vars ψ (ψ.getD j [])) vars.length le_rfl)
        simp only [hs, List.head_cons] at hhd
        simp [hhd]
    rw [hhead, List.map_cons, List.map_cons, List.map_cons,
      spChainWalk_support_tail vars ψ _ (spClauseBlockPath vars ψ.length (ψ.getD j []))
        (fun r hr => spClauseBlockWalk_support_tail vars ψ (ψ.getD j []) r hr) vars.length le_rfl]
    have hj : j < ψ.length := by omega
    simp only [satSPStatePaths_eq_append, List.getD_eq_getElem?_getD, List.cons_append,
      List.nil_append]
    rw [List.getElem?_append_right (by simp; omega), List.length_map, List.length_range,
      List.getElem?_map, List.getElem?_range hj]
    rfl

theorem spWitnessBlockWalk_edges (vars : List ℕ) (ψ : CNF ℕ) (k i : ℕ) (hi : i < vars.length) :
    (spWitnessBlockWalk vars ψ k i hi).edges =
      if i = k then
        [ s(⟨spVU ψ.length i, by grind⟩,
            ⟨spVGamma ψ.length i, by grind⟩),
          s(⟨spVGamma ψ.length i, by grind⟩,
            ⟨spVU ψ.length (i + 1), by grind⟩) ]
      else
        [ s(⟨spVU ψ.length i, by grind⟩,
            ⟨spVAlpha ψ.length i, by grind⟩),
          s(⟨spVAlpha ψ.length i, by grind⟩,
            ⟨spVW ψ.length i, by grind⟩),
          s(⟨spVW ψ.length i, by grind⟩,
            ⟨spVBeta ψ.length i, by grind⟩),
          s(⟨spVBeta ψ.length i, by grind⟩,
            ⟨spVU ψ.length (i + 1), by grind⟩) ] := by
  unfold spWitnessBlockWalk
  split_ifs <;> rfl

theorem spClauseBlockWalk_edges (vars : List ℕ) (ψ : CNF ℕ) (c : Clause ℕ) (i : ℕ)
    (hi : i < vars.length) :
    (spClauseBlockWalk vars ψ c i hi).edges =
      (if clauseHasNeg c (vars.getD i 0) then
        [ s(⟨spVU ψ.length i, by grind⟩,
            ⟨spVW ψ.length i, by grind⟩) ]
      else
        [ s(⟨spVU ψ.length i, by grind⟩,
            ⟨spVAlpha ψ.length i, by grind⟩),
          s(⟨spVAlpha ψ.length i, by grind⟩,
            ⟨spVW ψ.length i, by grind⟩) ]) ++
      (if clauseHasPos c (vars.getD i 0) then
        [ s(⟨spVW ψ.length i, by grind⟩,
            ⟨spVU ψ.length (i + 1), by grind⟩) ]
      else
        [ s(⟨spVW ψ.length i, by grind⟩,
            ⟨spVBeta ψ.length i, by grind⟩),
          s(⟨spVBeta ψ.length i, by grind⟩,
            ⟨spVU ψ.length (i + 1), by grind⟩) ]) := by
  dsimp only [spClauseBlockWalk]
  cases clauseHasNeg c (vars.getD i 0) <;> cases clauseHasPos c (vars.getD i 0) <;> rfl

theorem satSPState_pathEdges_lt (vars : List ℕ) (ψ : CNF ℕ) {k : ℕ} (hk : k < vars.length) :
    ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).pathEdges
        (satSPState vars ψ ⟨k, by simp; omega⟩) =
      (spFullPath vars ψ 0 (Nat.zero_le _) (spWitnessBlockWalk vars ψ k)
        (fun r hr => (spWitnessBlockWalk_nd vars ψ k r hr).1)
        (fun r hr => (spWitnessBlockWalk_nd vars ψ k r hr).2)).1.edges.toFinset := by
  dsimp only [satSPState]
  rw [dite_eq_left hk, toGame_pathEdges_pathCast]

theorem satSPState_pathEdges_ge (vars : List ℕ) (ψ : CNF ℕ) {j : ℕ} (hj : j < ψ.length) :
    ((satSPGame vars ψ).toGame (satSPGame_wellFormed vars ψ)).pathEdges
        (satSPState vars ψ ⟨vars.length + j, by simp; omega⟩) =
      (spFullPath vars ψ (j + 1) (by omega) (spClauseBlockWalk vars ψ (ψ.getD j []))
        (fun r hr => (spClauseBlockWalk_nd vars ψ (ψ.getD j []) r hr).1)
        (fun r hr => (spClauseBlockWalk_nd vars ψ (ψ.getD j []) r hr).2)).1.edges.toFinset := by
  dsimp only [satSPState]
  have hnot : ¬ (vars.length + j < vars.length) := by omega
  rw [dite_eq_right hnot, toGame_pathEdges_pathCast]
  have hsub : vars.length + j - vars.length = j := by omega
  simp only [hsub]

end Papers.arxiv_1906_09865
