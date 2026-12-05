module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Aritra Banik, Sujoy
   Bhore, Martin Nöllenburg, "Geometric Planar Networks on Bichromatic Points",
   arXiv:1911.08924, https://arxiv.org/abs/1911.08924, DOI:
   https://doi.org/10.1016/j.tcs.2021.09.035. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_1911_08924.HierarchicalMatching
public import Papers.arxiv_1911_08924.SpanningTreeDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Section 4: Minimum Non-Crossing Matching for Collinear Points

This module formalizes Section 4 of Bandyapadhyay–Banik–Bhore–Nöllenburg (`main.tex:450-540`):

- **Problem Definition (`main.tex:462-464`)**: `IsNonCrossingMatching` and
  `IsMinNonCrossingMatching`, bridged both to Mathlib's `SimpleGraph.Subgraph.IsPerfectMatching`
  on `P.bipartiteGraph` (`matchingSubgraph_isPerfectMatching`,
  `isMinNonCrossingMatching_iff_subgraph`) and to `TauCeti`'s `Equiv.Perm.IsNoncrossingMatching` /
  `TauCeti.IsPerfectMatching`.
- **Color-Balanced Prefix Counter (`main.tex:475-486`)**: `prefixBalance`, `IsColorBalancedPrefix`,
  `IsFirstColorBalancedPrefix`, and the exact gap-crossing lower bound
  `matchingWeight_ge_balanceLowerBound` showing that every bichromatic perfect matching (even
  crossing ones) has total Euclidean weight at least
  `∑ k, |prefixBalance P (k + 1)| * (coord (k + 1) - coord k)`.
- **Lemma `matching-lemma` (`main.tex:494-497`)**:
  `firstBalanced_opposite_color_and_mem_min_matching` — if `[0, 2m - 1]` is the first
  color-balanced prefix of `P`, then `P.color 0 ≠ P.color (2m - 1)` and every minimum-weight
  1-page non-crossing bichromatic perfect matching contains the edge `(0, 2m - 1)`.
- **Theorem `th-matching` (`main.tex:537-539`)**: `linearMatchingM` (the linear-time stack
  algorithm of `main.tex:535`, footnote 3, instrumented in `TimeM ℕ`) runs in exactly `N` ticks
  and produces a minimum-weight 1-page non-crossing bichromatic perfect matching
  (`linearMatching_optimum_linearTime`).
-/

namespace Papers.arxiv_1911_08924

open Cslib.Algorithms.Lean

public section

/-! ### Non-Crossing Matching Definitions & Mathlib Subgraph Bridges -/

/-- Simple graph on `Fin N` whose edges are the non-fixed orbits `{u, σ u}` of `σ`. -/
def matchingGraph {N : ℕ} (σ : Equiv.Perm (Fin N)) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ (σ u = v ∨ σ v = u)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem matchingGraph_adj_iff {N : ℕ} {P : CollinearBichromatic N} {σ : Equiv.Perm (Fin N)}
    (hM : IsBichromaticMatching P σ) {u v : Fin N} :
    (matchingGraph σ).Adj u v ↔ σ u = v := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rw [← h, hM.involutive]
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro heq
    subst heq
    exact hM.ne_self u h

/-- Canonical `P.bipartiteGraph.Subgraph` associated with a bichromatic perfect matching `σ`. -/
def matchingSubgraph {N : ℕ} {P : CollinearBichromatic N} {σ : Equiv.Perm (Fin N)}
    (hM : IsBichromaticMatching P σ) : P.bipartiteGraph.Subgraph where
  verts := Set.univ
  Adj u v := σ u = v
  adj_sub h := by
    subst h
    exact (P.bipartiteGraph_adj _ _).mpr (hM.color_ne _).symm
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => by rw [← h, hM.involutive]⟩

/-- Every `IsBichromaticMatching P σ` yields a `SimpleGraph.Subgraph.IsPerfectMatching` of
`P.bipartiteGraph`. -/
theorem matchingSubgraph_isPerfectMatching {N : ℕ} {P : CollinearBichromatic N}
    {σ : Equiv.Perm (Fin N)} (hM : IsBichromaticMatching P σ) :
    (matchingSubgraph hM).IsPerfectMatching := by
  refine ⟨fun v _ => ⟨σ v, rfl, fun w hw => Eq.symm hw⟩, fun _ => Set.mem_univ _⟩

theorem matchingSubgraph_spanningCoe {N : ℕ} {P : CollinearBichromatic N}
    {σ : Equiv.Perm (Fin N)} (hM : IsBichromaticMatching P σ) :
    (matchingSubgraph hM).spanningCoe = matchingGraph σ := by
  ext u v
  exact (matchingGraph_adj_iff hM).symm

/-- Conversely, every `SimpleGraph.Subgraph.IsPerfectMatching` of `P.bipartiteGraph` defines a
unique bichromatic matching involution `σ` with `M.spanningCoe = matchingGraph σ`. -/
theorem exists_bichromaticMatching_of_isPerfectMatching {N : ℕ} {P : CollinearBichromatic N}
    {M : P.bipartiteGraph.Subgraph} (hPM : M.IsPerfectMatching) :
    ∃ σ : Equiv.Perm (Fin N), IsBichromaticMatching P σ ∧ M.spanningCoe = matchingGraph σ := by
  classical
  let f : Fin N → Fin N := fun v => Classical.choose (hPM.1 (hPM.2 v))
  have hf_adj : ∀ v, M.Adj v (f v) := fun v => (Classical.choose_spec (hPM.1 (hPM.2 v))).1
  have hf_uniq : ∀ v w, M.Adj v w → w = f v :=
    fun v w hw => (Classical.choose_spec (hPM.1 (hPM.2 v))).2 w hw
  have hinv : Function.Involutive f := fun v =>
    (hf_uniq (f v) v (hf_adj v).symm).symm
  let σ : Equiv.Perm (Fin N) := hinv.toPerm
  have hσ_app : ∀ v, σ v = f v := fun _ => rfl
  have hM : IsBichromaticMatching P σ := by
    rw [isBichromaticMatching_iff]
    refine ⟨hinv, fun v => ?_⟩
    have hadj : P.bipartiteGraph.Adj v (f v) := M.adj_sub (hf_adj v)
    exact ((P.bipartiteGraph_adj v (f v)).mp hadj).symm
  refine ⟨σ, hM, ?_⟩
  ext u v
  rw [SimpleGraph.Subgraph.spanningCoe_adj, matchingGraph_adj_iff hM, hσ_app]
  constructor
  · intro huv; exact (hf_uniq u v huv).symm
  · intro h; subst h; exact hf_adj u

/-- Total Euclidean graph weight of `matchingGraph σ` equals `matchingWeight P σ`. -/
theorem totalWeight_matchingGraph {N : ℕ} {P : CollinearBichromatic N}
    {σ : Equiv.Perm (Fin N)} (hM : IsBichromaticMatching P σ) :
    P.totalWeight (matchingGraph σ) = matchingWeight P σ := by
  classical
  rw [P.totalWeight_eq_sum, matchingWeight_eq_sum]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun u _ => s(u, σ u)) ?_ ?_ ?_ ?_
  · intro u _
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, matchingGraph_adj_iff hM]
  · intro u₁ hu₁ u₂ hu₂ heq
    have hlt₁ : u₁ < σ u₁ := (Finset.mem_filter.mp hu₁).2
    have hlt₂ : u₂ < σ u₂ := (Finset.mem_filter.mp hu₂).2
    have hm := congrArg sym2Min heq
    simp only [sym2Min_mk, min_eq_left hlt₁.le, min_eq_left hlt₂.le] at hm
    exact hm
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : σ u = v := (matchingGraph_adj_iff hM).mp (SimpleGraph.mem_edgeFinset.mp he)
      have hne : u ≠ v := fun h => hM.ne_self u (hadj.trans h.symm)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj.symm ▸ hlt⟩, ?_⟩
        rw [hadj]
      · have hσv : σ v = u := by rw [← hadj, hM.involutive]
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hσv.symm ▸ hgt⟩, ?_⟩
        rw [hσv, Sym2.eq_swap]
  · intro u hu
    have hlt : u < σ u := (Finset.mem_filter.mp hu).2
    rw [CollinearBichromatic.edgeWeight_mk, P.dist_point_of_le hlt.le]

/-- 1-page geometric non-crossing of `matchingGraph σ` coincides with `IsHierarchicalMatching σ`
(and hence with `TauCeti`'s `Equiv.Perm.IsNoncrossingMatching`). -/
theorem isOnePageNonCrossing_matchingGraph_iff {N : ℕ} {P : CollinearBichromatic N}
    {σ : Equiv.Perm (Fin N)} (hM : IsBichromaticMatching P σ) :
    IsOnePageNonCrossing P (matchingGraph σ) ↔ IsHierarchicalMatching σ := by
  rw [isOnePageNonCrossing_iff_ordered, isHierarchicalMatching_iff_isNoncrossingMatching hM,
    Equiv.Perm.isNoncrossingMatching_iff]
  constructor
  · intro h a b hab hb hgt
    have ha : (matchingGraph σ).Adj a (σ a) := (matchingGraph_adj_iff hM).mpr rfl
    have hb' : (matchingGraph σ).Adj b (σ b) := (matchingGraph_adj_iff hM).mpr rfl
    exact h ha hb' hab hb hgt
  · intro h u v w x huv hwx huw hwv hvx
    have hv : σ u = v := (matchingGraph_adj_iff hM).mp huv
    have hx : σ w = x := (matchingGraph_adj_iff hM).mp hwx
    exact h huw (hv.symm ▸ hwv) (hv.symm ▸ hx.symm ▸ hvx)

/-- **Section 4 Definition (`main.tex:462-464`)**: A 1-page non-crossing bichromatic perfect
matching on `P`, drawn as non-crossing semicircular arcs above `y = 0`. -/
def IsNonCrossingMatching {N : ℕ} (P : CollinearBichromatic N) (σ : Equiv.Perm (Fin N)) : Prop :=
  IsBichromaticMatching P σ ∧ IsOnePageNonCrossing P (matchingGraph σ)

theorem isNonCrossingMatching_iff {N : ℕ} (P : CollinearBichromatic N) (σ : Equiv.Perm (Fin N)) :
    IsNonCrossingMatching P σ ↔
      IsBichromaticMatching P σ ∧ IsHierarchicalMatching σ := by
  constructor
  · rintro ⟨hM, hnc⟩
    exact ⟨hM, (isOnePageNonCrossing_matchingGraph_iff hM).mp hnc⟩
  · rintro ⟨hM, hh⟩
    exact ⟨hM, (isOnePageNonCrossing_matchingGraph_iff hM).mpr hh⟩

/-- **Section 4 Definition (`main.tex:462-464`)**: Minimum-weight 1-page non-crossing bichromatic
perfect matching on `P`. -/
def IsMinNonCrossingMatching {N : ℕ} (P : CollinearBichromatic N)
    (σ : Equiv.Perm (Fin N)) : Prop :=
  IsNonCrossingMatching P σ ∧
    ∀ τ : Equiv.Perm (Fin N), IsNonCrossingMatching P τ → matchingWeight P σ ≤ matchingWeight P τ

theorem isMinNonCrossingMatching_iff {N : ℕ} (P : CollinearBichromatic N)
    (σ : Equiv.Perm (Fin N)) :
    IsMinNonCrossingMatching P σ ↔
      IsNonCrossingMatching P σ ∧
        ∀ τ : Equiv.Perm (Fin N), IsNonCrossingMatching P τ →
          matchingWeight P σ ≤ matchingWeight P τ :=
  Iff.rfl

/-- Equivalence between `IsMinNonCrossingMatching` and minimizing `P.totalWeight M.spanningCoe`
over all 1-page non-crossing `SimpleGraph.Subgraph.IsPerfectMatching` subgraphs of
`P.bipartiteGraph`. -/
theorem isMinNonCrossingMatching_iff_subgraph {N : ℕ} (P : CollinearBichromatic N)
    (σ : Equiv.Perm (Fin N)) :
    IsMinNonCrossingMatching P σ ↔
      IsNonCrossingMatching P σ ∧
        ∀ M : P.bipartiteGraph.Subgraph,
          M.IsPerfectMatching → IsOnePageNonCrossing P M.spanningCoe →
          P.totalWeight (matchingGraph σ) ≤ P.totalWeight M.spanningCoe := by
  constructor
  · rintro ⟨hnc, hmin⟩
    refine ⟨hnc, fun M hPM hMnc => ?_⟩
    obtain ⟨τ, hMτ, hEq⟩ := exists_bichromaticMatching_of_isPerfectMatching hPM
    rw [hEq, totalWeight_matchingGraph hnc.1, totalWeight_matchingGraph hMτ]
    exact hmin τ ⟨hMτ, hEq ▸ hMnc⟩
  · rintro ⟨hnc, hmin⟩
    refine ⟨hnc, fun τ hτ => ?_⟩
    have hsub := hmin (matchingSubgraph hτ.1) (matchingSubgraph_isPerfectMatching hτ.1)
      (by rw [matchingSubgraph_spanningCoe hτ.1]; exact hτ.2)
    rw [matchingSubgraph_spanningCoe hτ.1, totalWeight_matchingGraph hnc.1,
      totalWeight_matchingGraph hτ.1] at hsub
    exact hsub

/-! ### Color-Balanced Prefix Counter & Exact Gap-Crossing Lower Bound -/

/-- Signed color weight (`+1` for red, `-1` for blue, `main.tex:480-482`). -/
def colorSign {N : ℕ} (P : CollinearBichromatic N) (i : Fin N) : ℤ :=
  if P.color i = .red then 1 else -1

theorem colorSign_neg_of_ne {N : ℕ} {P : CollinearBichromatic N} {i j : Fin N}
    (h : P.color i ≠ P.color j) : colorSign P i = -colorSign P j := by
  simp only [colorSign]
  cases hi : P.color i <;> cases hj : P.color j <;> simp_all

theorem colorSign_abs {N : ℕ} (P : CollinearBichromatic N) (i : Fin N) :
    (colorSign P i).natAbs = 1 := by
  simp only [colorSign]
  cases P.color i <;> simp

/-- Prefix color-balance counter `C` after scanning the leftmost `k` points
(`main.tex:480-483`). -/
def prefixBalance {N : ℕ} (P : CollinearBichromatic N) (k : ℕ) : ℤ :=
  ∑ i : Fin N, if i.val < k then colorSign P i else 0

theorem prefixBalance_zero {N : ℕ} (P : CollinearBichromatic N) :
    prefixBalance P 0 = 0 := by
  simp [prefixBalance]

theorem prefixBalance_succ {N : ℕ} (P : CollinearBichromatic N) {k : ℕ} (hk : k < N) :
    prefixBalance P (k + 1) = prefixBalance P k + colorSign P ⟨k, hk⟩ := by
  simp only [prefixBalance]
  have hsplit : ∀ i : Fin N,
      (if i.val < k + 1 then colorSign P i else 0) =
      (if i.val < k then colorSign P i else 0) +
      (if i = ⟨k, hk⟩ then colorSign P i else 0) := by
    intro i
    by_cases h1 : i.val < k
    · have h2 : i.val < k + 1 := by omega
      have hne : i ≠ ⟨k, hk⟩ := fun h => by rw [h] at h1; exact lt_irrefl _ h1
      simp [h1, h2, hne]
    · by_cases heq : i = ⟨k, hk⟩
      · subst heq; simp
      · have hnot : ¬ i.val < k + 1 := by
          intro hlt
          exact heq (Fin.ext (by dsimp only; omega))
        simp [h1, heq, hnot]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem prefixBalance_full_eq_sub {N : ℕ} (P : CollinearBichromatic N) :
    prefixBalance P N = (P.redFinset.card : ℤ) - (P.blueFinset.card : ℤ) := by
  simp only [prefixBalance]
  have hall : ∀ i : Fin N, (if i.val < N then colorSign P i else 0) = colorSign P i :=
    fun i => by simp [i.isLt]
  simp_rw [hall]
  have hunion : P.redFinset ∪ P.blueFinset = Finset.univ := by
    ext i
    simp only [Finset.mem_union, P.mem_redFinset, P.mem_blueFinset, Finset.mem_univ, iff_true]
    cases P.color i <;> simp
  rw [← hunion, Finset.sum_union P.disjoint_redFinset_blueFinset]
  have hR : ∑ i ∈ P.redFinset, colorSign P i = (P.redFinset.card : ℤ) := by
    trans ∑ _i ∈ P.redFinset, (1 : ℤ)
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp [colorSign, P.mem_redFinset.mp hi]
    · simp
  have hB : ∑ i ∈ P.blueFinset, colorSign P i = -(P.blueFinset.card : ℤ) := by
    trans ∑ _i ∈ P.blueFinset, (-1 : ℤ)
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hb := P.mem_blueFinset.mp hi
      simp [colorSign, hb]
    · simp
  rw [hR, hB]; ring

theorem prefixBalance_full_eq_zero_iff {N : ℕ} (P : CollinearBichromatic N) :
    prefixBalance P N = 0 ↔ P.IsBalanced := by
  rw [prefixBalance_full_eq_sub, P.isBalanced_iff]
  omega

/-- A nonempty prefix `{0, ..., k - 1}` of `P` is color-balanced (`main.tex:476, 483`). -/
def IsColorBalancedPrefix {N : ℕ} (P : CollinearBichromatic N) (k : ℕ) : Prop :=
  0 < k ∧ k ≤ N ∧ prefixBalance P k = 0

/-- The first (shortest) nonempty color-balanced prefix `P_1 = {0, ..., k - 1}` of `P`
(`main.tex:478-485`). -/
def IsFirstColorBalancedPrefix {N : ℕ} (P : CollinearBichromatic N) (k : ℕ) : Prop :=
  IsColorBalancedPrefix P k ∧ ∀ j : ℕ, IsColorBalancedPrefix P j → k ≤ j

theorem prefixBalance_parity {N : ℕ} (P : CollinearBichromatic N) :
    ∀ k ≤ N, (prefixBalance P k) % 2 = (k : ℤ) % 2 := by
  intro k hk
  induction k with
  | zero => simp [prefixBalance_zero]
  | succ k ih =>
    rw [prefixBalance_succ P hk]
    have hprev := ih (Nat.le_of_lt hk)
    simp only [colorSign]
    cases P.color ⟨k, hk⟩ <;> omega

theorem IsColorBalancedPrefix.even {N : ℕ} {P : CollinearBichromatic N} {k : ℕ}
    (hk : IsColorBalancedPrefix P k) : Even k := by
  have hp := prefixBalance_parity P k hk.2.1
  rw [hk.2.2] at hp
  exact Nat.even_iff.mpr (by omega)

/-- Euclidean distance between consecutive sorted points `k` and `k + 1`. -/
def gapLength {N : ℕ} (P : CollinearBichromatic N) (k : Fin (N - 1)) : ℝ :=
  P.coord ⟨k.val + 1, by omega⟩ - P.coord ⟨k.val, by omega⟩

theorem gapLength_pos {N : ℕ} (P : CollinearBichromatic N) (k : Fin (N - 1)) :
    0 < gapLength P k := by
  have hlt : (⟨k.val, by omega⟩ : Fin N) < ⟨k.val + 1, by omega⟩ := by
    change k.val < k.val + 1; omega
  unfold gapLength
  linarith [P.coord_strictMono hlt]

private theorem coord_sub_eq_sum_gapLength {N : ℕ} (P : CollinearBichromatic N) :
    ∀ {u v : Fin N}, u ≤ v →
      P.coord v - P.coord u =
        ∑ k : Fin (N - 1), if u.val ≤ k.val ∧ k.val < v.val then gapLength P k else 0 := by
  intro u v huv
  have haux : ∀ d (u v : Fin N), v.val = u.val + d →
      P.coord v - P.coord u =
        ∑ k : Fin (N - 1), if u.val ≤ k.val ∧ k.val < v.val then gapLength P k else 0 := by
    intro d
    induction d with
    | zero =>
      intro u v hvu
      have heq : v = u := Fin.ext hvu
      subst heq
      simp only [sub_self]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      simp
    | succ d ih =>
      intro u v hvu
      let w : Fin N := ⟨u.val + d, by omega⟩
      have hrec := ih u w rfl
      let kg : Fin (N - 1) := ⟨u.val + d, by omega⟩
      have hsplit : ∀ k : Fin (N - 1),
          (if u.val ≤ k.val ∧ k.val < v.val then gapLength P k else 0) =
          (if u.val ≤ k.val ∧ k.val < w.val then gapLength P k else 0) +
          (if k = kg then gapLength P k else 0) := by
        intro k
        by_cases hkeq : k = kg
        · subst hkeq
          have h1 : u.val ≤ kg.val ∧ kg.val < v.val := by dsimp [kg]; omega
          have h2 : ¬ kg.val < w.val := by dsimp [kg, w]; omega
          simp [h1, h2]
        · have hkval : k.val ≠ u.val + d := fun h => hkeq (Fin.ext h)
          have hiff : (u.val ≤ k.val ∧ k.val < v.val) ↔ (u.val ≤ k.val ∧ k.val < w.val) := by
            dsimp [w]; omega
          simp [hkeq, hiff]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [← hrec]
      have hgap : gapLength P kg = P.coord v - P.coord w := by
        simp only [gapLength, kg]
        have h1 : (⟨u.val + d + 1, by omega⟩ : Fin N) = v := Fin.ext (by dsimp only; omega)
        have h2 : (⟨u.val + d, by omega⟩ : Fin N) = w := rfl
        rw [h1, h2]
      rw [hgap]; ring
  exact haux (v.val - u.val) u v (by have : u.val ≤ v.val := huv; omega)

/-- Number of matched edges of `σ` crossing the gap between `k` and `k + 1`. -/
def gapCount {N : ℕ} (σ : Equiv.Perm (Fin N)) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun u : Fin N => u.val ≤ k ∧ k < (σ u).val).card

/-- Exact gap-decomposition identity for the Euclidean weight of any matching `σ`. -/
theorem matchingWeight_eq_sum_gapCount {N : ℕ} (P : CollinearBichromatic N)
    (σ : Equiv.Perm (Fin N)) :
    matchingWeight P σ =
      ∑ k : Fin (N - 1), (gapCount σ k.val : ℝ) * gapLength P k := by
  rw [matchingWeight_eq_sum]
  have hinner : ∀ u : Fin N,
      (if u < σ u then P.coord (σ u) - P.coord u else 0) =
      ∑ k : Fin (N - 1), if u.val ≤ k.val ∧ k.val < (σ u).val then gapLength P k else 0 := by
    intro u
    split_ifs with hlt
    · exact coord_sub_eq_sum_gapLength P hlt.le
    · symm
      refine Finset.sum_eq_zero fun k _ => ?_
      have hnot : ¬ (u.val ≤ k.val ∧ k.val < (σ u).val) := by
        have : (σ u).val ≤ u.val := not_lt.mp hlt
        omega
      simp [hnot]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, gapCount]

/-- At every gap `k`, the number of crossing edges of ANY bichromatic matching `σ` is at least
`|prefixBalance P (k + 1)|`. -/
theorem natAbs_prefixBalance_le_gapCount {N : ℕ} {P : CollinearBichromatic N}
    {σ : Equiv.Perm (Fin N)} (hM : IsBichromaticMatching P σ) (k : ℕ) :
    (prefixBalance P (k + 1)).natAbs ≤ gapCount σ k := by
  let S : Finset (Fin N) := Finset.univ.filter fun i => i.val ≤ k
  let Sin : Finset (Fin N) := S.filter fun i => (σ i).val ≤ k
  let Sout : Finset (Fin N) := S.filter fun i => k < (σ i).val
  have hpb : prefixBalance P (k + 1) = ∑ i ∈ S, colorSign P i := by
    simp only [prefixBalance, S, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : i.val < k + 1 ↔ i.val ≤ k := Nat.lt_succ_iff
    simp [this]
  have hpart : ∑ i ∈ S, colorSign P i =
      (∑ i ∈ Sin, colorSign P i) + ∑ i ∈ Sout, colorSign P i := by
    have hdisj : Disjoint Sin Sout := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      omega
    have hunion : Sin ∪ Sout = S := by
      ext i
      simp only [Finset.mem_union, Sin, Sout, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hle : (σ i).val ≤ k
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, by omega⟩
    rw [← Finset.sum_union hdisj, hunion]
  have hSin_zero : ∑ i ∈ Sin, colorSign P i = 0 := by
    have hbij : ∑ i ∈ Sin, colorSign P i = ∑ i ∈ Sin, colorSign P (σ i) := by
      refine Finset.sum_bij (fun i _ => σ i) ?_ ?_ ?_ (fun i _ => by rw [hM.involutive])
      · intro i hi
        simp only [Sin, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨hi.2, by rw [hM.involutive]; exact hi.1⟩
      · intro a _ b _ hab; exact σ.injective hab
      · intro j hj
        refine ⟨σ j, ?_, hM.involutive j⟩
        simp only [Sin, S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨hj.2, by rw [hM.involutive]; exact hj.1⟩
    have hneg : ∑ i ∈ Sin, colorSign P (σ i) = -(∑ i ∈ Sin, colorSign P i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => colorSign_neg_of_ne (hM.color_ne i)
    omega
  have hSout_eq : prefixBalance P (k + 1) = ∑ i ∈ Sout, colorSign P i := by
    rw [hpb, hpart, hSin_zero, zero_add]
  have hSout_card : Sout.card = gapCount σ k := by
    simp only [Sout, S, gapCount, Finset.filter_filter]
  rw [hSout_eq, ← hSout_card]
  have hbound : |(∑ i ∈ Sout, colorSign P i : ℤ)| ≤ (Sout.card : ℤ) := by
    calc |(∑ i ∈ Sout, colorSign P i : ℤ)|
        ≤ ∑ i ∈ Sout, |colorSign P i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _i ∈ Sout, (1 : ℤ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [colorSign]; cases P.color i <;> decide
      _ = (Sout.card : ℤ) := by simp
  zify
  exact hbound

/-- Universal lower bound: EVERY bichromatic perfect matching `σ` (crossing or non-crossing)
has Euclidean weight at least `∑ k, |prefixBalance P (k + 1)| * gapLength P k`. -/
theorem matchingWeight_ge_balanceLowerBound {N : ℕ} {P : CollinearBichromatic N}
    {σ : Equiv.Perm (Fin N)} (hM : IsBichromaticMatching P σ) :
    ∑ k : Fin (N - 1), ((prefixBalance P (k.val + 1)).natAbs : ℝ) * gapLength P k ≤
      matchingWeight P σ := by
  rw [matchingWeight_eq_sum_gapCount P σ]
  refine Finset.sum_le_sum fun k _ => ?_
  have hle : ((prefixBalance P (k.val + 1)).natAbs : ℝ) ≤ (gapCount σ k.val : ℝ) := by
    exact_mod_cast natAbs_prefixBalance_le_gapCount hM k.val
  exact mul_le_mul_of_nonneg_right hle (gapLength_pos P k).le

/-! ### Linear-Time Stack Matching Algorithm (`main.tex:535`, footnote 3) -/

/-- Left-to-right stack scan (`main.tex:535` footnote 3) instrumented in `TimeM ℕ`: pushes a point
when the stack is empty or its top has the same color, and pops + matches otherwise (`1` tick per
point). -/
def linearMatchingAuxM {N : ℕ} (P : CollinearBichromatic N) :
    (k : ℕ) → k ≤ N → List (Fin N) → List (Fin N × Fin N) →
    TimeM ℕ (List (Fin N) × List (Fin N × Fin N))
  | k, _hk, stack, edges =>
    if hlt : k < N then
      let i : Fin N := ⟨k, hlt⟩
      match stack with
      | top :: rest =>
        if P.color top ≠ P.color i then
          TimeM.tick 1 *> linearMatchingAuxM P (k + 1) hlt rest ((top, i) :: edges)
        else
          TimeM.tick 1 *> linearMatchingAuxM P (k + 1) hlt (i :: top :: rest) edges
      | [] =>
        TimeM.tick 1 *> linearMatchingAuxM P (k + 1) hlt [i] edges
    else
      pure (stack, edges)
termination_by k => N - k

/-- **Section 4 Linear-Time Non-Crossing Matching Algorithm** (`main.tex:535` footnote 3)
instrumented in `TimeM ℕ`, running in exactly `N` ticks. -/
def linearMatchingM {N : ℕ} (P : CollinearBichromatic N) :
    TimeM ℕ (List (Fin N × Fin N)) := do
  let res ← linearMatchingAuxM P 0 (Nat.zero_le N) [] []
  pure res.2

/-- Loop invariant for `linearMatchingAuxM` after scanning `[0, k)`. -/
private structure StackInv {N : ℕ} (P : CollinearBichromatic N) (k : ℕ)
    (stack : List (Fin N)) (edges : List (Fin N × Fin N)) : Prop where
  stack_lt : ∀ s ∈ stack, s.val < k
  stack_sorted : stack.Pairwise (· > ·)
  stack_color : ∀ s ∈ stack, prefixBalance P k = (stack.length : ℤ) * colorSign P s
  stack_len : stack.length = (prefixBalance P k).natAbs
  edges_valid : ∀ e ∈ edges, e.1 < e.2 ∧ e.2.val < k ∧ P.color e.1 ≠ P.color e.2
  edges_disj : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁ ≠ e₂ →
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2
  stack_edges_disj : ∀ s ∈ stack, ∀ e ∈ edges, s ≠ e.1 ∧ s ≠ e.2
  cover : ∀ v : Fin N, v.val < k →
    v ∈ stack ∨ ∃ e ∈ edges, v = e.1 ∨ v = e.2
  edges_nodup : edges.Nodup
  edges_nc : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, ¬ Interleaves e₁.1 e₁.2 e₂.1 e₂.2
  stack_not_inside : ∀ s ∈ stack, ∀ e ∈ edges, ¬ (e.1 < s ∧ s < e.2)
  gap_exact : ∀ t < k,
    (edges.countP fun e => decide (e.1.val ≤ t ∧ t < e.2.val)) +
      (stack.countP fun s => decide (s.val ≤ t)) = (prefixBalance P (t + 1)).natAbs

private theorem stackInv_zero {N : ℕ} (P : CollinearBichromatic N) :
    StackInv P 0 [] [] where
  stack_lt _ h := by cases h
  stack_sorted := List.Pairwise.nil
  stack_color _ h := by cases h
  stack_len := by simp [prefixBalance_zero]
  edges_valid _ h := by cases h
  edges_disj _ h := by cases h
  stack_edges_disj _ h := by cases h
  cover v hv := by omega
  edges_nodup := List.nodup_nil
  edges_nc _ h := by cases h
  stack_not_inside _ h := by cases h
  gap_exact t ht := by omega

private theorem stackInv_push {N : ℕ} {P : CollinearBichromatic N} {k : ℕ} (hk : k < N)
    {stack : List (Fin N)} {edges : List (Fin N × Fin N)} (inv : StackInv P k stack edges)
    (hsame : ∀ s ∈ stack, P.color s = P.color ⟨k, hk⟩) :
    StackInv P (k + 1) (⟨k, hk⟩ :: stack) edges := by
  let i : Fin N := ⟨k, hk⟩
  have hpb : prefixBalance P (k + 1) = (stack.length + 1 : ℤ) * colorSign P i := by
    rw [prefixBalance_succ P hk]
    cases stack with
    | nil =>
      have h0 : (prefixBalance P k).natAbs = 0 := inv.stack_len.symm
      have hpb0 : prefixBalance P k = 0 := Int.natAbs_eq_zero.mp h0
      simp [hpb0, i]
    | cons top rest =>
      have htop := inv.stack_color top (List.mem_cons_self ..)
      have hcol : P.color top = P.color i := hsame top (List.mem_cons_self ..)
      have hcs : colorSign P top = colorSign P i := by simp [colorSign, hcol]
      rw [htop, hcs]
      simp only [List.length_cons]
      push_cast
      ring
  have hlen : (i :: stack).length = (prefixBalance P (k + 1)).natAbs := by
    rw [hpb, Int.natAbs_mul, colorSign_abs, mul_one]
    simp only [List.length_cons]
    omega
  refine
    { stack_lt := fun s hs => by
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact Nat.lt_succ_self k
        · exact Nat.lt_succ_of_lt (inv.stack_lt s hs')
      stack_sorted := List.pairwise_cons.mpr
        ⟨fun s hs => show s.val < k from inv.stack_lt s hs, inv.stack_sorted⟩
      stack_color := fun s hs => by
        rw [hpb]
        rcases List.mem_cons.mp hs with rfl | hs'
        · simp [i]
        · have hcol : P.color s = P.color i := hsame s hs'
          have hcs : colorSign P s = colorSign P i := by simp [colorSign, hcol]
          rw [hcs]; simp
      stack_len := hlen
      edges_valid := fun e he => by
        obtain ⟨a, b, c⟩ := inv.edges_valid e he
        exact ⟨a, Nat.lt_succ_of_lt b, c⟩
      edges_disj := inv.edges_disj
      stack_edges_disj := fun s hs e he => by
        rcases List.mem_cons.mp hs with rfl | hs'
        · obtain ⟨h1, h2, _⟩ := inv.edges_valid e he
          have h1' : e.1.val < e.2.val := h1
          exact ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
            fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
        · exact inv.stack_edges_disj s hs' e he
      cover := fun v hv => by
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hv) with heq | hlt
        · left; exact List.mem_cons.mpr (Or.inl (Fin.ext heq))
        · rcases inv.cover v hlt with hs | he
          · exact Or.inl (List.mem_cons_of_mem i hs)
          · exact Or.inr he
      edges_nodup := inv.edges_nodup
      edges_nc := inv.edges_nc
      stack_not_inside := fun s hs e he => by
        rcases List.mem_cons.mp hs with rfl | hs'
        · intro ⟨_, h2⟩
          have hlt := (inv.edges_valid e he).2.1
          have : k < e.2.val := h2
          omega
        · exact inv.stack_not_inside s hs' e he
      gap_exact := fun t ht => by
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with rfl | hlt
        · have hcnt_e : (edges.countP fun e => decide (e.1.val ≤ t ∧ t < e.2.val)) = 0 := by
            rw [List.countP_eq_zero]
            intro e he
            have hlt := (inv.edges_valid e he).2.1
            simp only [decide_eq_true_eq]; omega
          have hcnt_s : ((i :: stack).countP fun s => decide (s.val ≤ t)) =
              (i :: stack).length := by
            rw [List.countP_eq_length]
            intro s hs
            simp only [decide_eq_true_eq]
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact le_rfl
            · exact Nat.le_of_lt (inv.stack_lt s hs')
          rw [hcnt_e, zero_add, hcnt_s, hlen]
        · have hne : ¬ (k ≤ t) := by omega
          simp only [List.countP_cons, hne, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
          exact inv.gap_exact t hlt }

private theorem stackInv_pop {N : ℕ} {P : CollinearBichromatic N} {k : ℕ} (hk : k < N)
    {top : Fin N} {rest : List (Fin N)} {edges : List (Fin N × Fin N)}
    (inv : StackInv P k (top :: rest) edges)
    (hne : P.color top ≠ P.color ⟨k, hk⟩) :
    StackInv P (k + 1) rest ((top, ⟨k, hk⟩) :: edges) := by
  let i : Fin N := ⟨k, hk⟩
  have htop_lt : top < i := inv.stack_lt top (List.mem_cons_self ..)
  have hrest_lt_top : ∀ s ∈ rest, s < top := (List.pairwise_cons.mp inv.stack_sorted).1
  have htop_bal := inv.stack_color top (List.mem_cons_self ..)
  have hpb : prefixBalance P (k + 1) = (rest.length : ℤ) * colorSign P top := by
    rw [prefixBalance_succ P hk, htop_bal, colorSign_neg_of_ne hne.symm]
    simp only [List.length_cons]
    push_cast
    ring
  have hlen : rest.length = (prefixBalance P (k + 1)).natAbs := by
    rw [hpb, Int.natAbs_mul, colorSign_abs, mul_one]
    exact (Int.natAbs_natCast rest.length).symm
  have hnew_not_mem : (top, i) ∉ edges := fun hmem =>
    (inv.stack_edges_disj top (List.mem_cons_self ..) (top, i) hmem).1 rfl
  have hnew_disj : ∀ e ∈ edges,
      top ≠ e.1 ∧ top ≠ e.2 ∧ i ≠ e.1 ∧ i ≠ e.2 := by
    intro e he
    have hd := inv.stack_edges_disj top (List.mem_cons_self ..) e he
    obtain ⟨h1, h2, _⟩ := inv.edges_valid e he
    have h1' : e.1.val < e.2.val := h1
    exact ⟨hd.1, hd.2,
      fun h => by have := congrArg Fin.val h; dsimp only [i] at this; omega,
      fun h => by have := congrArg Fin.val h; dsimp only [i] at this; omega⟩
  have hnew_nc : ∀ e ∈ edges, ¬ Interleaves top i e.1 e.2 := by
    intro e he hinter
    obtain ⟨he1, he2, _⟩ := inv.edges_valid e he
    have he2_lt : e.2 < i := he2
    rcases hinter with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simp only [max_eq_right htop_lt.le, max_eq_right he1.le] at h3
      exact not_lt.mpr he2_lt.le h3
    · simp only [min_eq_left htop_lt.le, min_eq_left he1.le, max_eq_right he1.le] at h1 h2
      exact inv.stack_not_inside top (List.mem_cons_self ..) e he ⟨h1, h2⟩
  refine
    { stack_lt := fun s hs =>
        Nat.lt_succ_of_lt (inv.stack_lt s (List.mem_cons_of_mem top hs))
      stack_sorted := (List.pairwise_cons.mp inv.stack_sorted).2
      stack_color := fun s hs => by
        rw [hpb]
        have hs_bal := inv.stack_color s (List.mem_cons_of_mem top hs)
        have hcs : colorSign P s = colorSign P top := by
          have hpos : (rest.length + 1 : ℤ) ≠ 0 := by omega
          have heq : ((top :: rest).length : ℤ) * colorSign P s =
              ((top :: rest).length : ℤ) * colorSign P top := hs_bal.symm.trans htop_bal
          exact mul_left_cancel₀ (by simp; omega) heq
        rw [hcs]
      stack_len := hlen
      edges_valid := fun e he => by
        rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨htop_lt, Nat.lt_succ_self k, hne⟩
        · obtain ⟨a, b, c⟩ := inv.edges_valid e he'
          exact ⟨a, Nat.lt_succ_of_lt b, c⟩
      edges_disj := fun e₁ h₁ e₂ h₂ hne_e => by
        rcases List.mem_cons.mp h₁ with rfl | h₁' <;>
          rcases List.mem_cons.mp h₂ with rfl | h₂'
        · exact absurd rfl hne_e
        · exact hnew_disj e₂ h₂'
        · obtain ⟨a, b, c, d⟩ := hnew_disj e₁ h₁'
          exact ⟨a.symm, c.symm, b.symm, d.symm⟩
        · exact inv.edges_disj e₁ h₁' e₂ h₂' hne_e
      stack_edges_disj := fun s hs e he => by
        rcases List.mem_cons.mp he with rfl | he'
        · have hlt := hrest_lt_top s hs
          exact ⟨hlt.ne, (lt_trans hlt htop_lt).ne⟩
        · exact inv.stack_edges_disj s (List.mem_cons_of_mem top hs) e he'
      cover := fun v hv => by
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hv) with heq | hlt
        · exact Or.inr ⟨(top, i), List.mem_cons_self .., Or.inr (Fin.ext heq)⟩
        · rcases inv.cover v hlt with hs | ⟨e, he, hve⟩
          · rcases List.mem_cons.mp hs with hvt | hs'
            · exact Or.inr ⟨(top, i), List.mem_cons_self .., Or.inl hvt⟩
            · exact Or.inl hs'
          · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, hve⟩
      edges_nodup := List.nodup_cons.mpr ⟨hnew_not_mem, inv.edges_nodup⟩
      edges_nc := fun e₁ h₁ e₂ h₂ => by
        rcases List.mem_cons.mp h₁ with rfl | h₁' <;>
          rcases List.mem_cons.mp h₂ with rfl | h₂'
        · exact not_interleaves_self _ _
        · exact hnew_nc e₂ h₂'
        · exact fun hi => hnew_nc e₁ h₁' (interleaves_symm.mp hi)
        · exact inv.edges_nc e₁ h₁' e₂ h₂'
      stack_not_inside := fun s hs e he => by
        rcases List.mem_cons.mp he with rfl | he'
        · intro ⟨h1, _⟩
          exact not_lt.mpr (hrest_lt_top s hs).le h1
        · exact inv.stack_not_inside s (List.mem_cons_of_mem top hs) e he'
      gap_exact := fun t ht => by
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with rfl | hlt
        · have hcnt_e : (((top, i) :: edges).countP fun e =>
              decide (e.1.val ≤ t ∧ t < e.2.val)) = 0 := by
            rw [List.countP_eq_zero]
            intro e he
            simp only [decide_eq_true_eq]
            rcases List.mem_cons.mp he with rfl | he'
            · dsimp [i]; omega
            · have hlt := (inv.edges_valid e he').2.1; omega
          have hcnt_s : (rest.countP fun s => decide (s.val ≤ t)) = rest.length := by
            rw [List.countP_eq_length]
            intro s hs
            simp only [decide_eq_true_eq]
            exact Nat.le_of_lt (inv.stack_lt s (List.mem_cons_of_mem top hs))
          rw [hcnt_e, zero_add, hcnt_s, hlen]
        · have hprev := inv.gap_exact t hlt
          by_cases htop_le : top.val ≤ t
          · simp only [List.countP_cons, htop_le, hlt, and_self, decide_true,
              ↓reduceIte] at hprev ⊢
            omega
          · simp only [List.countP_cons, htop_le, false_and, decide_false, Bool.false_eq_true,
              ↓reduceIte, add_zero] at hprev ⊢
            exact hprev }

private theorem linearMatchingAuxM_spec {N : ℕ} (P : CollinearBichromatic N) :
    ∀ (m k : ℕ) (hk : k ≤ N) (stack : List (Fin N)) (edges : List (Fin N × Fin N)),
      N - k = m →
      StackInv P k stack edges →
      let res := linearMatchingAuxM P k hk stack edges
      StackInv P N res.ret.1 res.ret.2 ∧ res.time = N - k := by
  intro m
  induction m with
  | zero =>
    intro k hk stack edges hm inv
    have hnot : ¬ k < N := by omega
    have hkN : k = N := by omega
    subst hkN
    rw [linearMatchingAuxM.eq_def]
    simp only [hnot, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨inv, by omega⟩
  | succ m ih =>
    intro k hk stack edges hm inv
    have hlt : k < N := by omega
    rw [linearMatchingAuxM.eq_def]
    simp only [hlt, ↓reduceDIte]
    cases stack with
    | nil =>
      simp only [TimeM.ret_seqRight, TimeM.time_seqRight, TimeM.time_tick]
      have inv' := stackInv_push hlt inv (fun _ h => by cases h)
      have hrec := ih (k + 1) hlt [⟨k, hlt⟩] edges (by omega) inv'
      exact ⟨hrec.1, by have := hrec.2; omega⟩
    | cons top rest =>
      dsimp only
      split_ifs with hne
      · simp only [TimeM.ret_seqRight, TimeM.time_seqRight, TimeM.time_tick]
        have inv' := stackInv_pop hlt inv hne
        have hrec := ih (k + 1) hlt rest ((top, ⟨k, hlt⟩) :: edges) (by omega) inv'
        exact ⟨hrec.1, by have := hrec.2; omega⟩
      · simp only [TimeM.ret_seqRight, TimeM.time_seqRight, TimeM.time_tick]
        have hcol_top : P.color top = P.color ⟨k, hlt⟩ := by
          push Not at hne; exact hne
        have hsame : ∀ s ∈ top :: rest, P.color s = P.color ⟨k, hlt⟩ := by
          intro s hs
          have h1 := inv.stack_color top (List.mem_cons_self ..)
          have h2 := inv.stack_color s hs
          have hcs : colorSign P s = colorSign P top :=
            mul_left_cancel₀ (by simp; omega) (h2.symm.trans h1)
          have hcs_eq : P.color s = P.color top := by
            simp only [colorSign] at hcs
            cases hs' : P.color s <;> cases ht' : P.color top <;> simp_all
          exact hcs_eq.trans hcol_top
        have inv' := stackInv_push hlt inv hsame
        have hrec := ih (k + 1) hlt (⟨k, hlt⟩ :: top :: rest) edges (by omega) inv'
        exact ⟨hrec.1, by have := hrec.2; omega⟩

/-- Extract the matching permutation `Equiv.Perm (Fin N)` from `StackInv P N [] edges`. -/
private theorem stackInv_complete_to_perm {N : ℕ} {P : CollinearBichromatic N}
    {edges : List (Fin N × Fin N)} (inv : StackInv P N [] edges) :
    ∃ σ : Equiv.Perm (Fin N),
      IsNonCrossingMatching P σ ∧
      matchingGraph σ = graphOfEdgePairs edges ∧
      ∀ k : ℕ, k < N → gapCount σ k = (prefixBalance P (k + 1)).natAbs := by
  classical
  have huniq : ∀ v : Fin N,
      ∃! w : Fin N, ∃ e ∈ edges, (v = e.1 ∧ w = e.2) ∨ (v = e.2 ∧ w = e.1) := by
    intro v
    rcases inv.cover v v.isLt with hs | ⟨e, he, hve⟩
    · cases hs
    · rcases hve with rfl | rfl
      · refine ⟨e.2, ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
        rintro w ⟨e', he', ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · by_cases heq : e' = e
          · subst heq; rfl
          · exact absurd h1 (inv.edges_disj e he e' he' (Ne.symm heq)).1
        · by_cases heq : e' = e
          · subst heq; exact absurd h1 (inv.edges_valid e' he').1.ne
          · exact absurd h1 (inv.edges_disj e he e' he' (Ne.symm heq)).2.1
      · refine ⟨e.1, ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
        rintro w ⟨e', he', ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · by_cases heq : e' = e
          · subst heq; exact absurd h1.symm (inv.edges_valid e' he').1.ne
          · exact absurd h1 (inv.edges_disj e he e' he' (Ne.symm heq)).2.2.1
        · by_cases heq : e' = e
          · subst heq; rfl
          · exact absurd h1 (inv.edges_disj e he e' he' (Ne.symm heq)).2.2.2
  let f : Fin N → Fin N := fun v => Classical.choose (huniq v)
  have hf_spec : ∀ v, ∃ e ∈ edges, (v = e.1 ∧ f v = e.2) ∨ (v = e.2 ∧ f v = e.1) :=
    fun v => (Classical.choose_spec (huniq v)).1
  have hf_eq : ∀ v w, (∃ e ∈ edges, (v = e.1 ∧ w = e.2) ∨ (v = e.2 ∧ w = e.1)) → w = f v :=
    fun v w h => (Classical.choose_spec (huniq v)).2 w h
  have hinv : Function.Involutive f := by
    intro v
    obtain ⟨e, he, h⟩ := hf_spec v
    exact (hf_eq (f v) v
      ⟨e, he, h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩).symm
  let σ : Equiv.Perm (Fin N) := hinv.toPerm
  have hσ_app : ∀ v, σ v = f v := fun _ => rfl
  have hM : IsBichromaticMatching P σ := by
    rw [isBichromaticMatching_iff]
    refine ⟨hinv, fun v => ?_⟩
    obtain ⟨e, he, ⟨rfl, hb⟩ | ⟨rfl, hb⟩⟩ := hf_spec v
    · rw [hσ_app, hb]; exact (inv.edges_valid e he).2.2.symm
    · rw [hσ_app, hb]; exact (inv.edges_valid e he).2.2
  have hgraph : matchingGraph σ = graphOfEdgePairs edges := by
    ext u v
    rw [matchingGraph_adj_iff hM, graphOfEdgePairs_adj, hσ_app]
    constructor
    · intro huv
      obtain ⟨e, he, h⟩ := hf_spec u
      rw [huv] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(inv.edges_valid e he).1.ne, e, he, rfl⟩
      · exact ⟨(inv.edges_valid e he).1.ne.symm, e, he, Sym2.eq_swap⟩
    · rintro ⟨_, e, he, hsym⟩
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hf_eq e.1 e.2 ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩).symm
      · exact (hf_eq e.2 e.1 ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩).symm
  have hnc : IsOnePageNonCrossing P (matchingGraph σ) := by
    rw [isOnePageNonCrossing_iff_not_interleaves, hgraph]
    intro u v w x huv hwx hinter
    obtain ⟨_, e₁, he₁, hs₁⟩ := (graphOfEdgePairs_adj edges u v).mp huv
    obtain ⟨_, e₂, he₂, hs₂⟩ := (graphOfEdgePairs_adj edges w x).mp hwx
    have hinter' : Interleaves e₁.1 e₁.2 e₂.1 e₂.2 := by
      rcases Sym2.eq_iff.mp hs₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.mp hs₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hinter
      · exact interleaves_comm_right.mp hinter
      · exact interleaves_comm_left.mp hinter
      · exact interleaves_comm_left.mp (interleaves_comm_right.mp hinter)
    exact inv.edges_nc e₁ he₁ e₂ he₂ hinter'
  have hgap : ∀ k < N, gapCount σ k = (prefixBalance P (k + 1)).natAbs := by
    intro k hk
    have hge := inv.gap_exact k hk
    simp only [List.countP_nil, add_zero] at hge
    rw [← hge]
    -- Show `gapCount σ k = edges.countP (fun e => decide (e.1.val ≤ k ∧ k < e.2.val))`
    have hnodup_filt : (edges.filter fun e => decide (e.1.val ≤ k ∧ k < e.2.val)).Nodup :=
      inv.edges_nodup.filter _
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnodup_filt, gapCount]
    refine Finset.card_bij (fun u _ => (u, σ u)) ?_ ?_ ?_
    · intro u hu
      obtain ⟨hu1, hu2⟩ := (Finset.mem_filter.mp hu).2
      rw [List.mem_toFinset, List.mem_filter]
      refine ⟨?_, by simp [hu1, hu2]⟩
      obtain ⟨e, he, ⟨he1, he2⟩ | ⟨he1, he2⟩⟩ := hf_spec u
      · have : (u, σ u) = e := Prod.ext he1 (by rw [hσ_app, he2])
        rw [this]; exact he
      · exfalso
        have hlt_e := (inv.edges_valid e he).1
        have h1 : (σ u).val = e.1.val := by rw [hσ_app, he2]
        have h2 : u.val = e.2.val := congrArg Fin.val he1
        have : e.1.val < e.2.val := hlt_e
        omega
    · intro u₁ _ u₂ _ h; exact congrArg Prod.fst h
    · intro e he
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
      obtain ⟨he_mem, he1, he2⟩ := he
      have hσe : σ e.1 = e.2 := by
        rw [hσ_app]
        exact (hf_eq e.1 e.2 ⟨e, he_mem, Or.inl ⟨rfl, rfl⟩⟩).symm
      refine ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1, hσe ▸ he2⟩, Prod.ext rfl hσe⟩
  exact ⟨σ, ⟨hM, hnc⟩, hgraph, hgap⟩

/-- **Theorem `th-matching` (`main.tex:537-539`)**: For any balanced collinear bichromatic point
set `P` (`|R| = |B|`), the linear-time stack algorithm `linearMatchingM P` runs in exactly `N`
ticks (`TimeM ℕ`) and computes a minimum-weight 1-page non-crossing bichromatic perfect matching
(in fact achieving the global lower bound over all bichromatic perfect matchings). -/
theorem linearMatching_optimum_linearTime {N : ℕ} (P : CollinearBichromatic N)
    (hbal : P.IsBalanced) :
    (∃ σ : Equiv.Perm (Fin N),
      IsMinNonCrossingMatching P σ ∧
      matchingGraph σ = graphOfEdgePairs (linearMatchingM P).ret) ∧
    (linearMatchingM P).time = N := by
  have hspec := linearMatchingAuxM_spec P N 0 (Nat.zero_le N) [] [] (Nat.sub_zero N)
    (stackInv_zero P)
  have hpbN : prefixBalance P N = 0 := (prefixBalance_full_eq_zero_iff P).mpr hbal
  let r := (linearMatchingAuxM P 0 (Nat.zero_le N) [] []).ret
  have hst_empty : r.1 = [] := by
    have hlen := hspec.1.stack_len
    rw [hpbN, Int.natAbs_zero] at hlen
    exact List.eq_nil_of_length_eq_zero hlen
  have hinv_fin : StackInv P N [] r.2 := by
    have h1 : StackInv P N r.1 r.2 := hspec.1
    rw [hst_empty] at h1
    exact h1
  obtain ⟨σ, hnc, hgr, hgap⟩ := stackInv_complete_to_perm hinv_fin
  have hw_eq : matchingWeight P σ =
      ∑ k : Fin (N - 1), ((prefixBalance P (k.val + 1)).natAbs : ℝ) * gapLength P k := by
    rw [matchingWeight_eq_sum_gapCount P σ]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hgap k.val (by omega)]
  have hmin : IsMinNonCrossingMatching P σ := by
    refine ⟨hnc, fun τ hτ => ?_⟩
    rw [hw_eq]
    exact matchingWeight_ge_balanceLowerBound hτ.1
  refine ⟨⟨σ, hmin, ?_⟩, ?_⟩
  · simpa [linearMatchingM, r] using hgr
  · simp [linearMatchingM, hspec.2]

/-! ### Lemma `matching-lemma` (`main.tex:494-497`) -/

/-- Interval-balance property of any 1-page non-crossing bichromatic matching: for every matched
pair `u < σ u`, the closed interval `[u, σ u]` is color-balanced. -/
private theorem prefixBalance_closed_arc_eq_zero {N : ℕ} {P : CollinearBichromatic N}
    {σ : Equiv.Perm (Fin N)} (hnc : IsNonCrossingMatching P σ) {u : Fin N} (hu : u < σ u) :
    prefixBalance P ((σ u).val + 1) - prefixBalance P u.val = 0 := by
  have hh := isHierarchicalMatching_iff.mp ((isNonCrossingMatching_iff P σ).mp hnc).2
  have hM := hnc.1
  let S : Finset (Fin N) := Finset.univ.filter fun x => u.val ≤ x.val ∧ x.val ≤ (σ u).val
  have hdiff : prefixBalance P ((σ u).val + 1) - prefixBalance P u.val =
      ∑ x ∈ S, colorSign P x := by
    simp only [prefixBalance, S, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : x.val < u.val
    · have h2 : x.val < (σ u).val + 1 := by have : u.val < (σ u).val := hu; omega
      have h3 : ¬ (u.val ≤ x.val ∧ x.val ≤ (σ u).val) := by omega
      simp only [h1, h2, h3, ↓reduceIte, sub_self]
    · by_cases h2 : x.val ≤ (σ u).val
      · have h3 : x.val < (σ u).val + 1 := by omega
        have h4 : u.val ≤ x.val ∧ x.val ≤ (σ u).val := ⟨by omega, h2⟩
        simp only [h1, h3, h4, and_self, ↓reduceIte, sub_zero]
      · have h3 : ¬ x.val < (σ u).val + 1 := by omega
        have h4 : ¬ (u.val ≤ x.val ∧ x.val ≤ (σ u).val) := by omega
        simp only [h1, h3, h4, ↓reduceIte, sub_self]
  have hclosed : ∀ x ∈ S, σ x ∈ S := by
    intro x hx
    obtain ⟨hux, hxv⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Nat.eq_or_lt_of_le hux with heq1 | hlt1
    · have : x = u := Fin.ext heq1.symm; subst this; exact ⟨hu.le, le_rfl⟩
    · rcases Nat.eq_or_lt_of_le hxv with heq2 | hlt2
      · have : x = σ u := Fin.ext heq2; subst this
        rw [hM.involutive]; exact ⟨le_rfl, hu.le⟩
      · have hx_gt : u < x := hlt1
        have hx_lt : x < σ u := hlt2
        rcases lt_or_gt_of_ne (hM.ne_self x) with hσx | hσx
        · -- `σ x < x`: cannot have `σ x < u` by hierarchical property
          have hge : u.val ≤ (σ x).val := by
            by_contra hlt_u
            have h1 : σ x < u := by change (σ x).val < u.val; omega
            have h2 : σ x < σ (σ x) := by rw [hM.involutive]; exact hσx
            rcases hh h2 hu h1 with hdisj | hnest
            · rw [hM.involutive] at hdisj; exact not_lt.mpr hx_gt.le hdisj
            · rw [hM.involutive] at hnest; exact not_lt.mpr hx_lt.le hnest
          exact ⟨hge, le_trans hσx.le hxv⟩
        · -- `x < σ x`: cannot have `σ u < σ x` by hierarchical property
          have hle : (σ x).val ≤ (σ u).val := by
            by_contra hgt_v
            rcases hh hu hσx hx_gt with hdisj | hnest
            · exact not_lt.mpr hx_lt.le hdisj
            · exact hgt_v hnest.le
          exact ⟨le_trans hux hσx.le, hle⟩
  rw [hdiff]
  have hbij : ∑ x ∈ S, colorSign P x = ∑ x ∈ S, colorSign P (σ x) := by
    refine Finset.sum_bij (fun x _ => σ x) hclosed (fun _ _ _ _ h => σ.injective h)
      (fun y hy => ⟨σ y, hclosed y hy, hM.involutive y⟩) (fun x _ => by rw [hM.involutive])
  have hneg : ∑ x ∈ S, colorSign P (σ x) = -(∑ x ∈ S, colorSign P x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => colorSign_neg_of_ne (hM.color_ne x)
  omega

/-- Discrete intermediate value lemma: before the first balanced prefix `k`, `prefixBalance P j`
keeps the same sign as `colorSign P 0` for all `1 ≤ j < k`. -/
private theorem prefixBalance_sign_before_first {N : ℕ} {P : CollinearBichromatic N}
    {k : ℕ} (hfirst : IsFirstColorBalancedPrefix P k) (hN : 0 < N) :
    ∀ j, 1 ≤ j → j < k → colorSign P ⟨0, hN⟩ * prefixBalance P j ≥ 1 := by
  intro j hj1 hjk
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      rw [prefixBalance_succ P hN, prefixBalance_zero, zero_add]
      simp only [colorSign]; cases P.color ⟨0, hN⟩ <;> decide
    | succ j' =>
      have hj_pos : 1 ≤ j' + 1 := by omega
      have hj_lt : j' + 1 < k := by omega
      have hprev := ih hj_pos hj_lt
      have hltN : j' + 1 < N := lt_of_lt_of_le hj_lt hfirst.1.2.1
      rw [prefixBalance_succ P hltN]
      have hne0 : prefixBalance P (j' + 2) ≠ 0 := by
        intro h0
        have hbal : IsColorBalancedPrefix P (j' + 2) :=
          ⟨by omega, by omega, h0⟩
        have := hfirst.2 (j' + 2) hbal
        omega
      rw [prefixBalance_succ P hltN] at hne0
      cases hc0 : P.color ⟨0, hN⟩ <;> cases hcj : P.color ⟨j' + 1, hltN⟩ <;>
        simp [colorSign, hc0, hcj] at hprev hne0 ⊢ <;> omega

/-- Existence of the first color-balanced prefix on any nonempty balanced point set. -/
theorem exists_firstColorBalancedPrefix {N : ℕ} (P : CollinearBichromatic N)
    (hbal : P.IsBalanced) (hN : 0 < N) :
    ∃ k : ℕ, IsFirstColorBalancedPrefix P k ∧ ∃ m : ℕ, 1 ≤ m ∧ k = 2 * m := by
  classical
  have hex : ∃ k : ℕ, IsColorBalancedPrefix P k :=
    ⟨N, hN, le_rfl, (prefixBalance_full_eq_zero_iff P).mpr hbal⟩
  let k := Nat.find hex
  have hk : IsColorBalancedPrefix P k := Nat.find_spec hex
  have hfirst : IsFirstColorBalancedPrefix P k :=
    ⟨hk, fun j hj => Nat.find_min' hex hj⟩
  obtain ⟨m, hm⟩ := hk.even
  exact ⟨k, hfirst, m, by have := hk.1; omega, by omega⟩

/-- **Lemma `matching-lemma` (`main.tex:494-497`)**: Let `P_1 = {p_0, ..., p_{k-1}}` be the first
color-balanced prefix of a balanced collinear point set `P` (`|P_1| = k = 2m`). Then:
1. `P.color p_0 ≠ P.color p_{k-1}`, and
2. every minimum-weight 1-page non-crossing perfect matching `σ` of `P` matches `p_0` with
   `p_{k-1}` (i.e. `σ ⟨0, hN⟩ = ⟨k - 1, _⟩`). -/
theorem firstBalanced_opposite_color_and_mem_min_matching {N : ℕ} (P : CollinearBichromatic N)
    (hbal : P.IsBalanced) {k : ℕ} (hfirst : IsFirstColorBalancedPrefix P k) :
    ∃ (hN : 0 < N) (hk : k - 1 < N),
      P.color ⟨0, hN⟩ ≠ P.color ⟨k - 1, hk⟩ ∧
      ∀ σ : Equiv.Perm (Fin N), IsMinNonCrossingMatching P σ →
        σ ⟨0, hN⟩ = ⟨k - 1, hk⟩ := by
  have hN : 0 < N := lt_of_lt_of_le hfirst.1.1 hfirst.1.2.1
  have hk_even : Even k := hfirst.1.even
  have hk2 : 2 ≤ k := by obtain ⟨m, hm⟩ := hk_even; have := hfirst.1.1; omega
  have hk_lt : k - 1 < N := by have := hfirst.1.2.1; omega
  refine ⟨hN, hk_lt, ?_, ?_⟩
  · -- Part 1: `P.color 0 ≠ P.color (k - 1)`
    have hsign := prefixBalance_sign_before_first hfirst hN (k - 1) (by omega) (by omega)
    have hstep := prefixBalance_succ P hk_lt
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq, hfirst.1.2.2] at hstep
    intro hcol
    have hcs : colorSign P ⟨k - 1, hk_lt⟩ = colorSign P ⟨0, hN⟩ := by simp [colorSign, hcol]
    rw [hcs] at hstep
    cases hc0 : P.color ⟨0, hN⟩ <;>
      simp [colorSign, hc0] at hsign hstep <;> omega
  · -- Part 2: Every minimum 1-page non-crossing matching `σ` satisfies `σ 0 = k - 1`.
    intro σ hmin
    have hnc := hmin.1
    have hM := hnc.1
    have h0_lt : (⟨0, hN⟩ : Fin N) < σ ⟨0, hN⟩ := by
      have hne := (hM.ne_self ⟨0, hN⟩).symm
      change 0 < (σ ⟨0, hN⟩).val
      by_contra h0
      exact hne (Fin.ext (by dsimp only; omega))
    -- Lower bound `(σ 0).val ≥ k - 1` by interval balance of `[0, σ 0]`.
    have hge : k - 1 ≤ (σ ⟨0, hN⟩).val := by
      have hbal_arc := prefixBalance_closed_arc_eq_zero hnc h0_lt
      rw [prefixBalance_zero, sub_zero] at hbal_arc
      have hpref : IsColorBalancedPrefix P ((σ ⟨0, hN⟩).val + 1) :=
        ⟨Nat.succ_pos _, (σ ⟨0, hN⟩).isLt, hbal_arc⟩
      have := hfirst.2 _ hpref
      omega
    -- Upper bound `(σ 0).val ≤ k - 1`: `σ` achieves exact gap counts `|prefixBalance P (j + 1)|`.
    have hle : (σ ⟨0, hN⟩).val ≤ k - 1 := by
      by_cases hkN : k = N
      · have := (σ ⟨0, hN⟩).isLt; omega
      · have hltN : k < N := lt_of_le_of_ne hfirst.1.2.1 hkN
        have hlb_eq : matchingWeight P σ =
            ∑ j : Fin (N - 1), ((prefixBalance P (j.val + 1)).natAbs : ℝ) * gapLength P j := by
          have hspec := linearMatchingAuxM_spec P N 0 (Nat.zero_le N) [] [] (Nat.sub_zero N)
            (stackInv_zero P)
          have hpbN : prefixBalance P N = 0 := (prefixBalance_full_eq_zero_iff P).mpr hbal
          let r := (linearMatchingAuxM P 0 (Nat.zero_le N) [] []).ret
          have hst_empty : r.1 = [] := by
            have hlen := hspec.1.stack_len
            rw [hpbN, Int.natAbs_zero] at hlen
            exact List.eq_nil_of_length_eq_zero hlen
          have hinv_s : StackInv P N [] r.2 := by
            have h1 : StackInv P N r.1 r.2 := hspec.1
            rw [hst_empty] at h1
            exact h1
          obtain ⟨σs, hnc_s, _, hgap_s⟩ := stackInv_complete_to_perm hinv_s
          have hws : matchingWeight P σs =
              ∑ j : Fin (N - 1), ((prefixBalance P (j.val + 1)).natAbs : ℝ) * gapLength P j := by
            rw [matchingWeight_eq_sum_gapCount P σs]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hgap_s j.val (by omega)]
          have h1 := hmin.2 σs hnc_s
          have h2 := matchingWeight_ge_balanceLowerBound hM
          linarith
        rw [matchingWeight_eq_sum_gapCount P σ] at hlb_eq
        have hdiff_zero :
            ∑ j : Fin (N - 1),
              ((gapCount σ j.val : ℝ) - ((prefixBalance P (j.val + 1)).natAbs : ℝ)) *
                gapLength P j = 0 := by
          have : ∑ j : Fin (N - 1),
              ((gapCount σ j.val : ℝ) - ((prefixBalance P (j.val + 1)).natAbs : ℝ)) *
                gapLength P j =
              (∑ j : Fin (N - 1), (gapCount σ j.val : ℝ) * gapLength P j) -
              (∑ j : Fin (N - 1), ((prefixBalance P (j.val + 1)).natAbs : ℝ) * gapLength P j) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [this, hlb_eq, sub_self]
        have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin (N - 1))),
            (0 : ℝ) ≤ ((gapCount σ j.val : ℝ) - ((prefixBalance P (j.val + 1)).natAbs : ℝ)) *
              gapLength P j := by
          intro j _
          have hge_j : ((prefixBalance P (j.val + 1)).natAbs : ℝ) ≤ (gapCount σ j.val : ℝ) := by
            exact_mod_cast natAbs_prefixBalance_le_gapCount hM j.val
          exact mul_nonneg (sub_nonneg.mpr hge_j) (gapLength_pos P j).le
        let jk : Fin (N - 1) := ⟨k - 1, by omega⟩
        have hterm0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff_zero jk (Finset.mem_univ _)
        have hgap_eq : (gapCount σ (k - 1) : ℝ) = ((prefixBalance P k).natAbs : ℝ) := by
          have hpos := gapLength_pos P jk
          have hmul0 :
              ((gapCount σ jk.val : ℝ) - ((prefixBalance P (jk.val + 1)).natAbs : ℝ)) = 0 :=
            (mul_eq_zero.mp hterm0).resolve_right hpos.ne'
          have hk1 : jk.val + 1 = k := by dsimp [jk]; omega
          rw [hk1] at hmul0
          linarith
        have hgap0 : gapCount σ (k - 1) = 0 := by
          rw [hfirst.1.2.2, Int.natAbs_zero, Nat.cast_zero] at hgap_eq
          exact_mod_cast hgap_eq
        by_contra hgt
        have hmem : (⟨0, hN⟩ : Fin N) ∈
            Finset.univ.filter (fun u : Fin N => u.val ≤ k - 1 ∧ k - 1 < (σ u).val) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, by omega⟩
        have hpos : 0 < gapCount σ (k - 1) := Finset.card_pos.mpr ⟨⟨0, hN⟩, hmem⟩
        omega
    exact Fin.ext (by dsimp only; omega)

/-- Non-vacuity witness for Section 4 (`matching-lemma` and `th-matching`): on the 6-point
balanced configuration `R(0), R(2), B(3), R(5), B(6), B(10)`, `linearMatchingM` computes the
minimum-weight 1-page non-crossing matching in `6` ticks, with first balanced prefix `k = 6`
and `(0, 5)` matched in every optimum non-crossing matching. -/
theorem matching_nonvacuity_witness :
    ∃ (P : CollinearBichromatic 6) (σ : Equiv.Perm (Fin 6)),
      P.IsBalanced ∧
      IsFirstColorBalancedPrefix P 6 ∧
      IsMinNonCrossingMatching P σ ∧
      matchingGraph σ = graphOfEdgePairs (linearMatchingM P).ret ∧
      σ ⟨0, by decide⟩ = ⟨5, by decide⟩ ∧
      (linearMatchingM P).time = 6 := by
  let P : CollinearBichromatic 6 :=
    { coord := fun i => ![0, 2, 3, 5, 6, 10] i
      coord_strictMono := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all <;> linarith
      color := fun i => ![.red, .red, .blue, .red, .blue, .blue] i }
  have hbal : P.IsBalanced := by
    rw [P.isBalanced_iff, P.redFinset_eq_filter, P.blueFinset_eq_filter]
    decide
  have hfirst : IsFirstColorBalancedPrefix P 6 := by
    refine ⟨⟨by decide, le_rfl, ?_⟩, ?_⟩
    · exact (prefixBalance_full_eq_zero_iff P).mpr hbal
    · intro j ⟨hj1, hj2, hjb⟩
      interval_cases j
      · simp only [prefixBalance, colorSign, Fin.sum_univ_six, P] at hjb; norm_num at hjb
      · simp only [prefixBalance, colorSign, Fin.sum_univ_six, P] at hjb; norm_num at hjb
      · simp only [prefixBalance, colorSign, Fin.sum_univ_six, P] at hjb; norm_num at hjb
      · simp only [prefixBalance, colorSign, Fin.sum_univ_six, P] at hjb; norm_num at hjb
      · simp only [prefixBalance, colorSign, Fin.sum_univ_six, P] at hjb; norm_num at hjb
      · exact le_rfl
  obtain ⟨⟨σ, hmin, hgr⟩, htime⟩ := linearMatching_optimum_linearTime P hbal
  obtain ⟨hN, hk, _, h05⟩ := firstBalanced_opposite_color_and_mem_min_matching P hbal hfirst
  exact ⟨P, σ, hbal, hfirst, hmin, hgr, h05 σ hmin, htime⟩

end

end Papers.arxiv_1911_08924
