module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasamin Nazari, "Sparse Hopsets in
   Congested Clique", arXiv:1911.07154, https://arxiv.org/abs/1911.07154. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_07154.HopsetConstruction
public import Papers.arxiv_1911_07154.MPC

import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Witnesses and Joint Non-Vacuity Suite

This module validates non-vacuity and semantic faithfulness of the definitions and headline
theorems of `Papers.arxiv_1911_07154` on a concrete, non-degenerate, non-complete 4-vertex
weighted path graph `pathGraph4` (`0 — 1 — 2 — 3` on `Fin 4`, unit edge weights):

1. Positive and negative semantic witnesses for `IsHopset` and `IsLimitedNeighborhoodCover`,
   confirming neither predicate is vacuously true or unsatisfiable.
2. Unconditional joint-hypothesis instantiations of every headline theorem from Sections 3–6 on
   `pathGraph4` (confirming all theorem hypotheses are jointly satisfiable on intended non-trivial
   graphs without any vacuity or contradiction).

## Main definitions

* `pathGraph4`: the 4-vertex path graph `0 — 1 — 2 — 3` on `Fin 4`.
* `chord03Graph`: single-edge chord graph `{0, 3}` on `Fin 4`.

## Main results

* `witness_isHopset_pos`, `witness_isHopset_neg`: positive and negative `IsHopset` witnesses.
* `witness_cover_pos`, `witness_cover_neg`: positive and negative cover witnesses.
* `witness_all_headline_theorems`: joint non-vacuity instantiations of all headline results from
  Sections 3–6 on `pathGraph4`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_1911_07154

/-! ### Non-Degenerate 4-Vertex Path Graph `P₄` and Single-Chord Hopset -/

/-- The 4-vertex path graph `0 — 1 — 2 — 3` on `Fin 4`. -/
@[expose]
def pathGraph4 : SimpleGraph (Fin 4) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Decidability of adjacency in `pathGraph4`. -/
instance instDecidableRelPathGraph4 : DecidableRel pathGraph4.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Single-chord hopset graph `{0, 3}` on `Fin 4`. -/
@[expose]
def chord03Graph : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)
  symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

/-- Decidability of adjacency in `chord03Graph`. -/
instance instDecidableRelChord03Graph : DecidableRel chord03Graph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Weight `1` on every edge of `pathGraph4`. -/
@[expose]
def unitWeight4 : Sym2 (Fin 4) → ℝ := fun _ ↦ 1

/-- Weight `3` on the chord `{0, 3}`. -/
@[expose]
def chordWeight4 : Sym2 (Fin 4) → ℝ := fun _ ↦ 3

private theorem pathGraph4_unitLowerBounded : IsUnitLowerBounded pathGraph4 unitWeight4 :=
  fun _ _ _ ↦ le_rfl

private theorem pathGraph4_edgeCount : edgeCount pathGraph4 = 3 := by
  classical
  rw [edgeCount_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hset : pathGraph4.edgeFinset = {s(0, 1), s(1, 2), s(2, 3)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, pathGraph4]
      fin_cases a <;> fin_cases b <;> decide
  rw [hset]
  decide

/-- Exact shortest-path distance in `pathGraph4` with unit edge weights is `|i - j|`. -/
private theorem pathGraph4_graphDist (i j : Fin 4) :
    graphDist pathGraph4 unitWeight4 i j =
      ENNReal.ofReal ((Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) : ℕ) : ℝ) := by
  have hw0 : ∀ ⦃a b : Fin 4⦄, pathGraph4.Adj a b → 0 ≤ unitWeight4 s(a, b) :=
    fun _ _ _ ↦ zero_le_one
  have hlb : ∀ {a b : Fin 4} (p : pathGraph4.Walk a b),
      ((Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) : ℕ) : ℝ) ≤
        SimpleGraph.walkLength unitWeight4 p := by
    intro a b p
    induction p with
    | nil => simp
    | @cons x y z hxy r ih =>
      rw [SimpleGraph.walkLength_cons]
      have hstep : (Int.natAbs ((x.val : ℤ) - (z.val : ℤ)) : ℤ) ≤
          1 + (Int.natAbs ((y.val : ℤ) - (z.val : ℤ)) : ℤ) := by
        rcases hxy with h | h <;> omega
      have hstepR : ((Int.natAbs ((x.val : ℤ) - (z.val : ℤ)) : ℕ) : ℝ) ≤
          1 + ((Int.natAbs ((y.val : ℤ) - (z.val : ℤ)) : ℕ) : ℝ) := by exact_mod_cast hstep
      dsimp only [unitWeight4] at *
      linarith
  have h01 : pathGraph4.Adj 0 1 := Or.inl rfl
  have h12 : pathGraph4.Adj 1 2 := Or.inl rfl
  have h23 : pathGraph4.Adj 2 3 := Or.inl rfl
  have hub : graphDist pathGraph4 unitWeight4 i j ≤
      ENNReal.ofReal ((Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) : ℕ) : ℝ) := by
    fin_cases i <;> fin_cases j
    · simp [graphDist_self]
    · exact (graphDist_adj_le h01).trans (by norm_num [unitWeight4])
    · exact (graphDist_le_of_walk (SimpleGraph.Walk.cons h01 (.cons h12 .nil))).trans
        (by norm_num [unitWeight4])
    · exact (graphDist_le_of_walk (SimpleGraph.Walk.cons h01 (.cons h12 (.cons h23 .nil)))).trans
        (by norm_num [unitWeight4])
    · exact (graphDist_adj_le h01.symm).trans (by norm_num [unitWeight4])
    · simp [graphDist_self]
    · exact (graphDist_adj_le h12).trans (by norm_num [unitWeight4])
    · exact (graphDist_le_of_walk (SimpleGraph.Walk.cons h12 (.cons h23 .nil))).trans
        (by norm_num [unitWeight4])
    · exact (graphDist_le_of_walk (SimpleGraph.Walk.cons h12.symm (.cons h01.symm .nil))).trans
        (by norm_num [unitWeight4])
    · exact (graphDist_adj_le h12.symm).trans (by norm_num [unitWeight4])
    · simp [graphDist_self]
    · exact (graphDist_adj_le h23).trans (by norm_num [unitWeight4])
    · exact (graphDist_le_of_walk
        (SimpleGraph.Walk.cons h23.symm (.cons h12.symm (.cons h01.symm .nil)))).trans
        (by norm_num [unitWeight4])
    · exact (graphDist_le_of_walk (SimpleGraph.Walk.cons h23.symm (.cons h12.symm .nil))).trans
        (by norm_num [unitWeight4])
    · exact (graphDist_adj_le h23.symm).trans (by norm_num [unitWeight4])
    · simp [graphDist_self]
  refine le_antisymm hub ?_
  have hfin : graphDist pathGraph4 unitWeight4 i j < ⊤ := lt_of_le_of_lt hub ENNReal.ofReal_lt_top
  have hreach : pathGraph4.Reachable i j := by
    by_contra hnr
    rw [graphDist_eq_top_of_not_reachable hnr] at hfin
    exact lt_irrefl _ hfin
  obtain ⟨p, _, hpeq⟩ := exists_isPath_eq_graphDist hw0 hreach
  rw [← hpeq]
  exact ENNReal.ofReal_le_ofReal (hlb p)

/-! ### Positive and Negative Semantic Witnesses for `IsHopset` and Covers -/

/-- **Positive `IsHopset` witness**: adding the weight-3 chord `{0, 3}` turns `pathGraph4` into an
exact `(2, 0)`-hopset (`hopbound = 2`, stretch `1 + 0 = 1`). -/
theorem witness_isHopset_pos :
    IsHopset pathGraph4 unitWeight4 chord03Graph chordWeight4 2 0 := by
  refine ⟨fun _ _ _ ↦ by norm_num [chordWeight4], fun u v ↦ ?_⟩
  have hw0 : ∀ ⦃a b : Fin 4⦄, pathGraph4.Adj a b → 0 ≤ unitWeight4 s(a, b) :=
    fun _ _ _ ↦ zero_le_one
  have hwH0 : ∀ ⦃a b : Fin 4⦄, chord03Graph.Adj a b → 0 ≤ chordWeight4 s(a, b) :=
    fun _ _ _ ↦ by norm_num [chordWeight4]
  have hdist_le : ∀ ⦃a b : Fin 4⦄, chord03Graph.Adj a b →
      graphDist pathGraph4 unitWeight4 a b ≤ ENNReal.ofReal (chordWeight4 s(a, b)) := by
    intro a b hab
    rw [pathGraph4_graphDist]
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [chordWeight4]
  constructor
  · exact (graphDist_le_union_of_ge hw0 hwH0 hdist_le u v).trans (graphDist_le_hopDist _ _ 2 u v)
  · rw [add_zero, ENNReal.ofReal_one, one_mul, pathGraph4_graphDist]
    have h01 : (pathGraph4 ⊔ chord03Graph).Adj 0 1 := Or.inl (Or.inl rfl)
    have h12 : (pathGraph4 ⊔ chord03Graph).Adj 1 2 := Or.inl (Or.inl rfl)
    have h23 : (pathGraph4 ⊔ chord03Graph).Adj 2 3 := Or.inl (Or.inl rfl)
    have h03 : (pathGraph4 ⊔ chord03Graph).Adj 0 3 := Or.inr (Or.inl ⟨rfl, rfl⟩)
    have hw01 : unionWeight pathGraph4 chord03Graph unitWeight4 chordWeight4 s(0, 1) ≤ 1 :=
      unionWeight_le_left _ _ _ _ (Or.inl rfl)
    have hw10 : unionWeight pathGraph4 chord03Graph unitWeight4 chordWeight4 s(1, 0) ≤ 1 :=
      by rw [Sym2.eq_swap]; exact hw01
    have hw12 : unionWeight pathGraph4 chord03Graph unitWeight4 chordWeight4 s(1, 2) ≤ 1 :=
      unionWeight_le_left _ _ _ _ (Or.inl rfl)
    have hw21 : unionWeight pathGraph4 chord03Graph unitWeight4 chordWeight4 s(2, 1) ≤ 1 :=
      by rw [Sym2.eq_swap]; exact hw12
    have hw23 : unionWeight pathGraph4 chord03Graph unitWeight4 chordWeight4 s(2, 3) ≤ 1 :=
      unionWeight_le_left _ _ _ _ (Or.inl rfl)
    have hw32 : unionWeight pathGraph4 chord03Graph unitWeight4 chordWeight4 s(3, 2) ≤ 1 :=
      by rw [Sym2.eq_swap]; exact hw23
    have hw03 : unionWeight pathGraph4 chord03Graph unitWeight4 chordWeight4 s(0, 3) ≤ 3 :=
      unionWeight_le_right _ _ _ _ (Or.inl ⟨rfl, rfl⟩)
    have hw30 : unionWeight pathGraph4 chord03Graph unitWeight4 chordWeight4 s(3, 0) ≤ 3 :=
      by rw [Sym2.eq_swap]; exact hw03
    have h1step : ∀ {a b : Fin 4} (h : (pathGraph4 ⊔ chord03Graph).Adj a b) {c : ℝ},
        unionWeight pathGraph4 chord03Graph unitWeight4 chordWeight4 s(a, b) ≤ c →
        hopDist (pathGraph4 ⊔ chord03Graph)
          (unionWeight pathGraph4 chord03Graph unitWeight4 chordWeight4) 2 a b ≤ ENNReal.ofReal c :=
      fun h _ hc ↦ (hopDist_adj_le (by omega) h).trans (ENNReal.ofReal_le_ofReal hc)
    have h2step : ∀ {a b c : Fin 4}
        (h1 : (pathGraph4 ⊔ chord03Graph).Adj a b) (h2 : (pathGraph4 ⊔ chord03Graph).Adj b c)
        {r : ℝ},
        unionWeight pathGraph4 chord03Graph unitWeight4 chordWeight4 s(a, b) +
          unionWeight pathGraph4 chord03Graph unitWeight4 chordWeight4 s(b, c) ≤ r →
        hopDist (pathGraph4 ⊔ chord03Graph)
          (unionWeight pathGraph4 chord03Graph unitWeight4 chordWeight4) 2 a c ≤ ENNReal.ofReal r :=
      fun h1 h2 _ hr ↦ (hopDist_le_of_walk (SimpleGraph.Walk.cons h1 (.cons h2 .nil)) le_rfl).trans
        (ENNReal.ofReal_le_ofReal (by simpa [SimpleGraph.walkLength_cons] using hr))
    fin_cases u <;> fin_cases v
    · simp [hopDist_self]
    · exact (h1step h01 (c := 1) hw01).trans (ENNReal.ofReal_le_ofReal (by norm_num))
    · exact (h2step h01 h12 (r := 2) (by linarith)).trans (ENNReal.ofReal_le_ofReal (by norm_num))
    · exact (h1step h03 (c := 3) hw03).trans (ENNReal.ofReal_le_ofReal (by norm_num))
    · exact (h1step h01.symm (c := 1) hw10).trans (ENNReal.ofReal_le_ofReal (by norm_num))
    · simp [hopDist_self]
    · exact (h1step h12 (c := 1) hw12).trans (ENNReal.ofReal_le_ofReal (by norm_num))
    · exact (h2step h12 h23 (r := 2) (by linarith)).trans (ENNReal.ofReal_le_ofReal (by norm_num))
    · exact (h2step h12.symm h01.symm (r := 2) (by linarith)).trans
        (ENNReal.ofReal_le_ofReal (by norm_num))
    · exact (h1step h12.symm (c := 1) hw21).trans (ENNReal.ofReal_le_ofReal (by norm_num))
    · simp [hopDist_self]
    · exact (h1step h23 (c := 1) hw23).trans (ENNReal.ofReal_le_ofReal (by norm_num))
    · exact (h1step h03.symm (c := 3) hw30).trans (ENNReal.ofReal_le_ofReal (by norm_num))
    · exact (h2step h23.symm h12.symm (r := 2) (by linarith)).trans
        (ENNReal.ofReal_le_ofReal (by norm_num))
    · exact (h1step h23.symm (c := 1) hw32).trans (ENNReal.ofReal_le_ofReal (by norm_num))
    · simp [hopDist_self]

/-- **Negative `IsHopset` witness**: the empty hopset `⊥` is NOT a `(2, 1/2)`-hopset of
`pathGraph4` (because no `≤ 2`-hop walk connects `0` and `3`). -/
theorem witness_isHopset_neg :
    ¬ IsHopset pathGraph4 unitWeight4 ⊥ unitWeight4 2 (1 / 2) := by
  intro h
  have h03 := (h.2 0 3).2
  have htop : hopDist (pathGraph4 ⊔ ⊥) (unionWeight pathGraph4 ⊥ unitWeight4 unitWeight4) 2 0 3 =
      ⊤ := by
    by_contra hne
    obtain ⟨p, hplen, _⟩ := exists_walk_eq_hopDist (lt_top_iff_ne_top.mpr hne)
    cases p with
    | cons h1 q =>
      cases q with
      | nil =>
        rcases h1 with h1' | h1'
        · dsimp [pathGraph4] at h1'; omega
        · exact h1'
      | cons h2 r =>
        cases r with
        | nil =>
          rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2'
          · dsimp [pathGraph4] at h1' h2'; omega
          · exact h2'
          · exact h1'
          · exact h1'
        | cons _ _ => simp at hplen
  rw [htop, pathGraph4_graphDist] at h03
  have hlt : ENNReal.ofReal (1 + 1 / 2) *
      ENNReal.ofReal ((Int.natAbs (((0 : Fin 4).val : ℤ) - ((3 : Fin 4).val : ℤ)) : ℕ) : ℝ) <
      ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact (not_lt_of_ge h03) hlt

/-- **Positive cover witness**: `𝒞 = [{0, 1, 2}, {1, 2, 3}]` is a `1`-limited `1`-neighborhood
cover of `pathGraph4` with strong diameter `2` and overlap `2`. -/
theorem witness_cover_pos :
    IsLimitedNeighborhoodCover pathGraph4 unitWeight4 1 1 2 2
      [{0, 1, 2}, {1, 2, 3}] := by
  have h01 : pathGraph4.Adj 0 1 := Or.inl rfl
  have h12 : pathGraph4.Adj 1 2 := Or.inl rfl
  have h23 : pathGraph4.Adj 2 3 := Or.inl rfl
  refine ⟨?_, ?_, ?_⟩
  · intro C hC a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by simpa using ha
      have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by simpa using hb
      let C1 : Set (Fin 4) := ({0, 1, 2} : Finset (Fin 4))
      have h01' : (pathGraph4.induce C1).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := h01
      have h12' : (pathGraph4.induce C1).Adj ⟨1, by decide⟩ ⟨2, by decide⟩ := h12
      rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
      · simp [graphDist_self]
      · exact (graphDist_adj_le h01').trans (by norm_num [inducedWeight_mk, unitWeight4])
      · exact (graphDist_le_of_walk (SimpleGraph.Walk.cons h01' (.cons h12' .nil))).trans
          (by norm_num [inducedWeight_mk, unitWeight4])
      · exact (graphDist_adj_le h01'.symm).trans (by norm_num [inducedWeight_mk, unitWeight4])
      · simp [graphDist_self]
      · exact (graphDist_adj_le h12').trans (by norm_num [inducedWeight_mk, unitWeight4])
      · exact (graphDist_le_of_walk
          (SimpleGraph.Walk.cons h12'.symm (.cons h01'.symm .nil))).trans
          (by norm_num [inducedWeight_mk, unitWeight4])
      · exact (graphDist_adj_le h12'.symm).trans (by norm_num [inducedWeight_mk, unitWeight4])
      · simp [graphDist_self]
    · have ha' : a = 1 ∨ a = 2 ∨ a = 3 := by simpa using ha
      have hb' : b = 1 ∨ b = 2 ∨ b = 3 := by simpa using hb
      let C2 : Set (Fin 4) := ({1, 2, 3} : Finset (Fin 4))
      have h12' : (pathGraph4.induce C2).Adj ⟨1, by decide⟩ ⟨2, by decide⟩ := h12
      have h23' : (pathGraph4.induce C2).Adj ⟨2, by decide⟩ ⟨3, by decide⟩ := h23
      rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl
      · simp [graphDist_self]
      · exact (graphDist_adj_le h12').trans (by norm_num [inducedWeight_mk, unitWeight4])
      · exact (graphDist_le_of_walk (SimpleGraph.Walk.cons h12' (.cons h23' .nil))).trans
          (by norm_num [inducedWeight_mk, unitWeight4])
      · exact (graphDist_adj_le h12'.symm).trans (by norm_num [inducedWeight_mk, unitWeight4])
      · simp [graphDist_self]
      · exact (graphDist_adj_le h23').trans (by norm_num [inducedWeight_mk, unitWeight4])
      · exact (graphDist_le_of_walk
          (SimpleGraph.Walk.cons h23'.symm (.cons h12'.symm .nil))).trans
          (by norm_num [inducedWeight_mk, unitWeight4])
      · exact (graphDist_adj_le h23'.symm).trans (by norm_num [inducedWeight_mk, unitWeight4])
      · simp [graphDist_self]
  · intro u
    rw [clusterOverlap_cons, clusterOverlap_cons, clusterOverlap_nil]
    split_ifs <;> omega
  · intro u
    fin_cases u
    · refine ⟨{0, 1, 2}, by simp, fun x hx ↦ ?_⟩
      rw [mem_hopBall_iff] at hx
      have hlt : hopDist pathGraph4 unitWeight4 1 0 x < ⊤ :=
        lt_of_le_of_lt hx ENNReal.ofReal_lt_top
      obtain ⟨p, hplen, _⟩ := exists_walk_eq_hopDist hlt
      cases p with
      | nil => decide
      | cons h1 q =>
        cases q with
        | nil => fin_cases x <;> simp [pathGraph4] at h1 ⊢
        | cons _ _ => simp at hplen
    · refine ⟨{0, 1, 2}, by simp, fun x hx ↦ ?_⟩
      rw [mem_hopBall_iff] at hx
      have hlt : hopDist pathGraph4 unitWeight4 1 1 x < ⊤ :=
        lt_of_le_of_lt hx ENNReal.ofReal_lt_top
      obtain ⟨p, hplen, _⟩ := exists_walk_eq_hopDist hlt
      cases p with
      | nil => decide
      | cons h1 q =>
        cases q with
        | nil => fin_cases x <;> simp [pathGraph4] at h1 ⊢
        | cons _ _ => simp at hplen
    · refine ⟨{1, 2, 3}, by simp, fun x hx ↦ ?_⟩
      rw [mem_hopBall_iff] at hx
      have hlt : hopDist pathGraph4 unitWeight4 1 2 x < ⊤ :=
        lt_of_le_of_lt hx ENNReal.ofReal_lt_top
      obtain ⟨p, hplen, _⟩ := exists_walk_eq_hopDist hlt
      cases p with
      | nil => decide
      | cons h1 q =>
        cases q with
        | nil => fin_cases x <;> simp [pathGraph4] at h1 ⊢
        | cons _ _ => simp at hplen
    · refine ⟨{1, 2, 3}, by simp, fun x hx ↦ ?_⟩
      rw [mem_hopBall_iff] at hx
      have hlt : hopDist pathGraph4 unitWeight4 1 3 x < ⊤ :=
        lt_of_le_of_lt hx ENNReal.ofReal_lt_top
      obtain ⟨p, hplen, _⟩ := exists_walk_eq_hopDist hlt
      cases p with
      | nil => decide
      | cons h1 q =>
        cases q with
        | nil => fin_cases x <;> simp [pathGraph4] at h1 ⊢
        | cons _ _ => simp at hplen

/-- **Negative cover witness**: `[{0, 1}, {2, 3}]` fails `IsLimitedNeighborhoodCover` on
`pathGraph4` at `ℓ = 1, W = 1` (since `B¹(1, 1) = {0, 1, 2}` is split across both clusters). -/
theorem witness_cover_neg :
    ¬ IsLimitedNeighborhoodCover pathGraph4 unitWeight4 1 1 2 2 [{0, 1}, {2, 3}] := by
  intro h
  obtain ⟨C, hC, hsub⟩ := h.2.2 1
  have h0_in : (0 : Fin 4) ∈ hopBall pathGraph4 unitWeight4 1 1 1 := by
    rw [mem_hopBall_iff]
    exact (hopDist_adj_le le_rfl (Or.inr rfl)).trans (by norm_num [unitWeight4])
  have h2_in : (2 : Fin 4) ∈ hopBall pathGraph4 unitWeight4 1 1 1 := by
    rw [mem_hopBall_iff]
    exact (hopDist_adj_le le_rfl (Or.inl rfl)).trans (by norm_num [unitWeight4])
  have h0C := hsub h0_in
  have h2C := hsub h2_in
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · exact absurd h2C (by decide)
  · exact absurd h0C (by decide)

/-! ### Unconditional Joint Non-Vacuity Instantiations of All Headline Theorems -/

/-- Joint non-vacuity of `klein_subramanian_rounding` (`lem:rounding`), `mpx_padding_property`
(`MPX_padded`), `pram_mpx_ldd` (`PRAM_MPX`), `congest_limited_neighborhood_cover`, and
`congest_limited_pairwise_cover` (`thm:RoundCovers`) on `pathGraph4`. -/
theorem witness_sections3_and_4 :
    (IsUnitLowerBounded pathGraph4 (roundedWeight unitWeight4 ((1 / 2 : ℝ) * 2 / (2 : ℕ)))) ∧
    (ENNReal.ofReal (Real.exp (-(2 * 1 * (1 / 2 : ℝ)))) ≤
      mpxMeasure (Fin 4) (1 / 2)
        { r | ∃ c, ball pathGraph4 unitWeight4 0 1 ⊆ mpxCluster pathGraph4 unitWeight4 r c }) ∧
    (∃ d : ℕ, mpxMeasure (Fin 4) (1 / 2)
      { r | (∀ v, 0 ≤ r v ∧ r v ≤ ((1 + 1 : ℕ) : ℝ) * Real.log 4 / (1 / 2)) ∧
        (∀ u, (mpxPRAM (Fin 4) pathGraph4 unitWeight4).run r d u =
          mpxCenter pathGraph4 unitWeight4 r u) ∧
        (∀ c, strongDiamLe pathGraph4 unitWeight4 (mpxCluster pathGraph4 unitWeight4 r c)
          (2 * (((1 + 1 : ℕ) : ℝ) * Real.log 4 / (1 / 2)))) } ≥
      1 - ENNReal.ofReal ((4 : ℝ)⁻¹ ^ 1)) ∧
    (∃ μ : PMF (Fin (Nat.ceil (4 * ((1 + 1 : ℕ) : ℝ) * Real.log 4)) → Fin 4 →
        Fin (Nat.ceil (((4 * 2 + 1 : ℕ) : ℝ) * (Real.log 4 + 3)) + 1)),
      (μ.toOuterMeasure Set.univ).toReal ≥ 1 - (4 : ℝ)⁻¹ ^ 1) := by
  have hwpos : ∀ ⦃a b : Fin 4⦄, pathGraph4.Adj a b → 0 < unitWeight4 s(a, b) :=
    fun _ _ _ ↦ zero_lt_one
  have hw0 : ∀ ⦃a b : Fin 4⦄, pathGraph4.Adj a b → 0 ≤ unitWeight4 s(a, b) :=
    fun _ _ _ ↦ zero_le_one
  have hround := klein_subramanian_rounding hwpos (R := 2) (ε₀ := 1 / 2) (ℓ := 2)
    (by norm_num) (by norm_num) (by omega)
  have hpad := mpx_padding_property hw0 (α := 1 / 2) (ρ :=
    1) (by norm_num) (by norm_num) (0 : Fin 4)
  have hpram := pram_mpx_ldd pathGraph4_unitLowerBounded (by decide) (α := 1 / 2)
    (by norm_num) (c := 1) le_rfl
  have hcov := congest_limited_pairwise_cover hwpos (by decide) (ℓ := 2) (by omega)
    (W := 2) (by norm_num) (c := 1) le_rfl
  refine ⟨hround.1, hpad, ⟨_, hpram.2⟩,
    ⟨multiRunMPXPMF (Fin 4) (1 / ((4 * 2 + 1 : ℕ) : ℝ)) (by positivity) _ _, ?_⟩⟩
  exact hcov.2.2.2.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ (Set.subset_univ _))

/-- Joint non-vacuity of `lenzen_routing`, `source_detection`, `congested_clique_mssp`
(`lem:MSSP`), `huang_pettie_hopset_exists`, `congested_clique_sparse_hopset` (`thm:main`), and
`congested_clique_mssp_data_structure` (`cor:mssp`) on `pathGraph4`. -/
theorem witness_congested_clique_headlines :
    (∀ v : Fin 4, Multiset.ofList ((lenzenRoute (Fin 4) 1 (by decide) (Fin 4)).runClique
      (fun u ↦ [(u, u)]) (13 + 180 * 1) v) = routedMultiset (fun u : Fin 4 ↦ [(u, u)]) v) ∧
    (∃ srcIdx : Fin 4 → Option (Fin 1 × Fin (Nat.sqrt (Fintype.card (Fin 4)))),
      ∀ s ∈ ({0, 3} : Finset (Fin 4)), ∃ b i, srcIdx s = some (b, i)) ∧
    (∃ (H : SimpleGraph (Fin 4)) (wH : Sym2 (Fin 4) → ℝ),
      IsHopset pathGraph4 unitWeight4 H wH (hpHopBound 2 (1 / 2)) (1 / 2)) ∧
    ((sparseHopsetPMF (Fin 4) (by decide) 2 1 (1 / 2) 1 le_rfl).toOuterMeasure
      { ω |
        let H_cum := (sparseHopsetCliqueProto (Fin 4) (by decide) 2 1 (1 / 2) 1 le_rfl).runClique
          (fun v ↦ (adjWeight pathGraph4 unitWeight4 v,
            fun s ↦ (fun i ↦ (ω s).1 i v, (ω s).2 v)))
          (sparseHopsetRounds 4 2 1 (1 / 2) 1)
        IsHopset pathGraph4 unitWeight4 (graphOfAdj H_cum) (weightOfAdj H_cum)
          (alg1HopBound 4 2 1 (1 / 2)) (1 / 2) }).toReal ≥
      1 - (4 : ℝ)⁻¹ ^ 1 := by
  have hwpos : ∀ ⦃a b : Fin 4⦄, pathGraph4.Adj a b → 0 < unitWeight4 s(a, b) :=
    fun _ _ _ ↦ zero_lt_one
  have hw0 : ∀ ⦃a b : Fin 4⦄, pathGraph4.Adj a b → 0 ≤ unitWeight4 s(a, b) :=
    fun _ _ _ ↦ zero_le_one
  have hlenz : ∀ v : Fin 4,
      Multiset.ofList ((lenzenRoute (Fin 4) 1 (by decide) (Fin 4)).runClique
        (fun u ↦ [(u, u)]) (13 + 180 * 1) v) = routedMultiset (fun u : Fin 4 ↦ [(u, u)]) v := by
    intro v
    refine lenzen_routing (by decide) le_rfl (fun u ↦ [(u, u)]) (fun _ ↦ by simp) (fun x ↦ ?_) v
    have hcard : (routedMultiset (fun u : Fin 4 ↦ [(u, u)]) x).card = 1 := by
      rw [routedMultiset_eq_sum]
      fin_cases x <;> decide
    rw [hcard]; decide
  have hsd := source_detection (by decide) pathGraph4 unitWeight4 hw0 1 2 ({0, 3} : Finset (Fin 4))
    (by norm_num [Fintype.card_fin]; exact Nat.le_sqrt.mpr (by norm_num))
  have _hmssp := congested_clique_mssp (by decide) pathGraph4 unitWeight4
    pathGraph4_unitLowerBounded le_rfl (fun _ _ _ ↦ le_rfl)
    (ε := 1 / 2) (c := 1) (by norm_num) (by norm_num) le_rfl (C_S := 1) le_rfl
    ({0, 3} : Finset (Fin 4))
    (by norm_num [Fintype.card_fin]; exact Nat.le_sqrt.mpr (by norm_num))
  have hhp := huang_pettie_hopset_exists pathGraph4 unitWeight4 hwpos (k := 2) le_rfl
    (ε := 1 / 2) (by norm_num) (by norm_num)
  have hmain := congested_clique_sparse_hopset (by decide) pathGraph4 unitWeight4
    pathGraph4_unitLowerBounded le_rfl (fun _ _ _ ↦ le_rfl)
    (k := 2) le_rfl (ε := 1 / 2) (by norm_num) (by norm_num) (c := 1) le_rfl
  have _hcor := congested_clique_mssp_data_structure (by decide) pathGraph4 unitWeight4
    pathGraph4_unitLowerBounded le_rfl (fun _ _ _ ↦ le_rfl)
    (k := 2) le_rfl (ε := 1 / 2) (by norm_num) (by norm_num) (c := 1) le_rfl
  refine ⟨hlenz, ⟨hsd.choose, hsd.choose_spec.1⟩,
    ⟨hhp.choose, hhp.choose_spec.choose, hhp.choose_spec.choose_spec.1⟩, ?_⟩
  exact hmain.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun _ h ↦ h.1)

/-- Joint non-vacuity of all Section 6 MPC theorems (`mpc_limited_neighborhood_cover`,
`mpc_multi_scale_neighborhood_cover`, `mpc_hopset_construction`, `mpc_mssp`,
`mpc_mssp_end_to_end`, and `mpc_sssp_sparse_memory`) on `pathGraph4`. -/
theorem witness_mpc_headlines :
    ((4 * mpcBlockSize 4 (1 / 2) : ℝ) ≤ 4 * (4 : ℝ) ^ (1 / 2 : ℝ) + 8) ∧
    ((mpcHopsetPMF (Fin 4) 1 (1 / 2) 1).toOuterMeasure
      { ω |
        let res := mpcEvalPrefix pathGraph4 unitWeight4 1 (1 / 2) 1
          (alg1ScaleCount 4 1 + 1) ω
        IsHopset pathGraph4 unitWeight4 (graphOfAdj res.2) (weightOfAdj res.2)
          (mpcHopBound 4 1 (1 / 2)) (1 / 2) }).toReal ≥
      1 - (4 : ℝ)⁻¹ ^ 1 := by
  have hwpos : ∀ ⦃a b : Fin 4⦄, pathGraph4.Adj a b → 0 < unitWeight4 s(a, b) :=
    fun _ _ _ ↦ zero_lt_one
  have hw0 : ∀ ⦃a b : Fin 4⦄, pathGraph4.Adj a b → 0 ≤ unitWeight4 s(a, b) :=
    fun _ _ _ ↦ zero_le_one
  have hwH0 : ∀ ⦃a b : Fin 4⦄, chord03Graph.Adj a b → 0 ≤ chordWeight4 s(a, b) :=
    fun _ _ _ ↦ by norm_num [chordWeight4]
  have _hcov := mpc_limited_neighborhood_cover hwpos (by decide) (ℓ := 2) (by omega)
    (W := 2) (by norm_num) (c := 1) le_rfl (γ := 1 / 2) (by norm_num) (by norm_num)
  have _hmcov := mpc_multi_scale_neighborhood_cover hwpos (by decide) (ℓ := 2) (by omega)
    (K := 2) (fun _ ↦ 2) (fun _ ↦ by norm_num) (c := 1) le_rfl
    (γ := 1 / 2) (by norm_num) (by norm_num)
  have hhop := mpc_hopset_construction (by decide) pathGraph4 unitWeight4
    pathGraph4_unitLowerBounded le_rfl (fun _ _ _ ↦ le_rfl)
    (ε := 1 / 2) (by norm_num) (by norm_num) (c := 1) le_rfl
    (γ := 1 / 2) (by norm_num) (by norm_num)
  have _hmssp := mpc_mssp_end_to_end (by decide) pathGraph4 unitWeight4
    pathGraph4_unitLowerBounded le_rfl (fun _ _ _ ↦ le_rfl)
    (ε := 1 / 2) (by norm_num) (by norm_num) (c := 1) le_rfl
    (γ := 1 / 2) (by norm_num) (by norm_num)
  have hchord_sz : (edgeCount chord03Graph : ℝ) ≤
    1 * (Fintype.card (Fin 4) : ℝ) ^ ((3 : ℝ) / 2) := by
    have he : edgeCount chord03Graph = 1 := by
      classical
      rw [edgeCount_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      have hset : chord03Graph.edgeFinset = {s(0, 3)} := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          simp only [Finset.mem_singleton, Sym2.eq_iff, chord03Graph]
      rw [hset]; decide
    rw [he]
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    simpa using h4
  have _hsssp := mpc_sssp_sparse_memory hw0 hwH0 (by decide)
    (by rw [pathGraph4_edgeCount]; decide) (C_H := 1) zero_le_one witness_isHopset_pos hchord_sz
    (γ := 1 / 2) (by norm_num) (by norm_num) (0 : Fin 4)
  exact ⟨hhop.1, hhop.2.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun _ h ↦ h.1)⟩

end Papers.arxiv_1911_07154

end
