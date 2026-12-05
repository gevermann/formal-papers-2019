module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Anh Pham, "On restricted colorings of
   $(d,s)$-edge colorable graphs", arXiv:1904.07728v2 (2019-05-25),
   https://arxiv.org/abs/1904.07728. Original paper copyright (c) 2019 Lan Anh Pham, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_1904_07728.CycleSwaps
import Mathlib.Data.Set.Card

/-!
# Distance-Three Matchings (Theorem 1.6) and Distance-Two Sharpness

Formalization of Theorem 1.6 from Lan Anh Pham, *"On restricted colorings of $(d,s)$-edge
colorable graphs"*, `arXiv:1904.07728v2` (2019-05-25; Section 1, lines 219–229), together with a
$30$-vertex Hall counterexample establishing sharpness of the distance-$3$ hypothesis, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1904_07728.IsStandardColoring.isAvoidable_of_isDistanceMatching_three` and
  `Papers.arxiv_1904_07728.isAvoidable_of_isDistanceMatching_three`: Theorem 1.6, showing that any
  list assignment $L'$ with $|L'(e)| \le s - 1$ whose nonempty lists are supported on a
  distance-$3$ matching $M$ in a $(d, s)$-edge colorable graph is avoidable.
* `Papers.arxiv_1904_07728.not_isAvoidable_of_hall_obstruction`: Hall-type pigeonhole obstruction
  showing that if $G \setminus M$ maps a left subset $S$ into a strictly smaller right subset $T$
  while $L'(e)$ forbids a shared color $c_0$ on $M$, then $L'$ is not avoidable.
* `Papers.arxiv_1904_07728.hallCounterexampleGraph`,
  `Papers.arxiv_1904_07728.hallCounterexampleColoring`,
  `Papers.arxiv_1904_07728.hallCounterexampleMatching`, and
  `Papers.arxiv_1904_07728.hallCounterexampleList`: explicit $30$-vertex $(4, 2)$-edge colorable
  bipartite graph on `Fin 15 ⊕ Fin 15`, induced (distance-$2$) matching $M$ of size $8$, and list
  assignment $L'$ of size $\le 1$.
* `Papers.arxiv_1904_07728.exists_counterexample_isDistanceMatching_two` and
  `Papers.arxiv_1904_07728.not_isAvoidable_of_isDistanceMatching_two`: sharpness results proving
  that Theorem 1.6 does not hold if the distance-$3$ matching hypothesis is weakened to a
  distance-$2$ (induced) matching.

## Source correspondence

* Section 1 (`main.tex`, lines 219–229): Theorem 1.6.

## Formalization notes

In `arXiv:1904.07728v2` (`main.tex`, lines 219–229), Theorem 1.6 assumes a distance-$3$ matching
(with `$L'(e) \le s - 1$` in line 226 read as $|L'(e)| \le s - 1$), which is proved directly by
`isAvoidable_of_isDistanceMatching_three`. The $30$-vertex $4$-regular bipartite $(4, 2)$-edge
colorable graph `hallCounterexampleGraph` with the $8$-edge induced matching
`hallCounterexampleMatching` and $L'(e) = \{0\}$ on $M$, $L'(e) = \emptyset$ outside $M$ shows
that the distance-$3$ condition is sharp: relaxing to `IsDistanceMatching G 2 M` fails because
$G \setminus M$ maps an $8$-vertex left subset into a $7$-vertex right neighborhood.
-/

public section

namespace Papers.arxiv_1904_07728

open SimpleGraph

/-! ### 1. Theorem 1.6 (`IsDistanceMatching G 3 M`) -/

section SecondTheorem

variable {V K : Type*}

private lemma edist_le_one_of_mem_twoColoredFourCycle {G : SimpleGraph V}
    {φ : G.EdgeLabeling K} {e : G.edgeSet} {C : Set (Sym2 V)}
    (hC : C ∈ twoColoredFourCyclesContaining G φ e) {e' : Sym2 V} (he' : e' ∈ C)
    {w : V} (hw : w ∈ e') :
    ∃ x ∈ (e : Sym2 V), G.edist x w ≤ 1 := by
  obtain ⟨hC_cyc, hC_mem⟩ := mem_twoColoredFourCyclesContaining_iff.mp hC
  obtain ⟨e_val, he⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := by simpa using he
    rcases hC_cyc.exists_rooted_of_mem huv hC_mem with
      ⟨z, t, -, -, -, -, -, -, hvz, hzt, htu, rfl, -, -, -⟩
    rcases he' with rfl | rfl | rfl | rfl
    · rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact ⟨w, Sym2.mem_mk_left _ _, by simp⟩
      · exact ⟨w, Sym2.mem_mk_right _ _, by simp⟩
    · rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact ⟨w, Sym2.mem_mk_right _ _, by simp⟩
      · exact ⟨v, Sym2.mem_mk_right _ _, (SimpleGraph.edist_eq_one_iff_adj.mpr hvz).le⟩
    · rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact ⟨v, Sym2.mem_mk_right _ _, (SimpleGraph.edist_eq_one_iff_adj.mpr hvz).le⟩
      · exact ⟨u, Sym2.mem_mk_left _ _, (SimpleGraph.edist_eq_one_iff_adj.mpr htu.symm).le⟩
    · rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact ⟨u, Sym2.mem_mk_left _ _, (SimpleGraph.edist_eq_one_iff_adj.mpr htu.symm).le⟩
      · exact ⟨w, Sym2.mem_mk_left _ _, by simp⟩

private lemma edgeEdist_le_one_of_mem_twoColoredFourCycle {G : SimpleGraph V}
    {φ : G.EdgeLabeling K} {e : G.edgeSet} {C : Set (Sym2 V)}
    (hC : C ∈ twoColoredFourCyclesContaining G φ e) {e' : Sym2 V} (he' : e' ∈ C) :
    edgeEdist G (e : Sym2 V) e' ≤ 1 := by
  induction e' using Sym2.ind with
  | _ a b =>
    obtain ⟨x, hx, hxa⟩ :=
      edist_le_one_of_mem_twoColoredFourCycle hC he' (Sym2.mem_mk_left a b)
    exact (edgeEdist_le_of_mem G hx (Sym2.mem_mk_left a b)).trans hxa

private lemma notMem_of_edgeEdist_le_one {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : IsDistanceMatching G 3 M) {e : Sym2 V} (he : e ∈ M)
    {e' : Sym2 V} (hne : e' ≠ e) (hd : edgeEdist G e e' ≤ 1) :
    e' ∉ M := by
  intro he'
  have hge : (3 : ℕ∞) ≤ edgeEdist G e e' := (isDistanceMatching_iff G).mp hM |>.2 he he' hne.symm
  exact absurd (hge.trans hd) (by decide)

private lemma list_eq_empty_of_mem_cycle_ne {G : SimpleGraph V} {d : ℕ}
    {φ : G.EdgeLabeling (Fin d)} {M : Set (Sym2 V)} (hM : IsDistanceMatching G 3 M)
    {L' : G.edgeSet → Finset (Fin d)}
    (hsupp : ∀ e : G.edgeSet, (L' e).Nonempty → (e : Sym2 V) ∈ M)
    {e : G.edgeSet} (heM : (e : Sym2 V) ∈ M) {C : Set (Sym2 V)}
    (hC : C ∈ twoColoredFourCyclesContaining G φ e) {e' : G.edgeSet}
    (he'C : (e' : Sym2 V) ∈ C) (hne : (e' : Sym2 V) ≠ (e : Sym2 V)) :
    L' e' = ∅ := by
  by_contra hne_empty
  have hnonempty : (L' e').Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_empty
  have hd : edgeEdist G (e : Sym2 V) (e' : Sym2 V) ≤ 1 :=
    edgeEdist_le_one_of_mem_twoColoredFourCycle hC he'C
  exact notMem_of_edgeEdist_le_one hM heM hne hd (hsupp e' hnonempty)

private lemma exists_second_color_mem_erase {G : SimpleGraph V} {d : ℕ}
    {h : G.EdgeLabeling (Fin d)} (hprop : G.IsProperEdgeColoring h)
    {M : Set (Sym2 V)} (hM : IsDistanceMatching G 3 M)
    {L' : G.edgeSet → Finset (Fin d)}
    (hsupp : ∀ e : G.edgeSet, (L' e).Nonempty → (e : Sym2 V) ∈ M)
    {u v : V} (huv : G.Adj u v) (heM : s(u, v) ∈ M)
    {C : Set (Sym2 V)} (hC : C ∈ twoColoredFourCyclesContaining G h ⟨s(u, v), huv⟩)
    (hnot : ¬ IsAllowedCycle G L' h C) :
    ∃ k : Fin d, k ∈ cycleColors h C ∧ k ∈ (L' ⟨s(u, v), huv⟩).erase (h ⟨s(u, v), huv⟩) := by
  obtain ⟨hC_cyc, hC_mem⟩ := mem_twoColoredFourCyclesContaining_iff.mp hC
  rcases hC_cyc.exists_rooted_of_mem huv hC_mem with
    ⟨z, t, h1, h2, h3, h4, h5, h6, hvz, hzt, htu, hC_eq, hc1, hc2, hne⟩
  have hne_vz : s(v, z) ≠ s(u, v) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨huv', -⟩ | ⟨-, hzu⟩)
    · exact h1 huv'.symm
    · exact h2 hzu.symm
  have hne_zt : s(z, t) ≠ s(u, v) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨hzu, -⟩ | ⟨hzv, -⟩)
    · exact h2 hzu.symm
    · exact h4 hzv.symm
  have hne_tu : s(t, u) ≠ s(u, v) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨-, huv'⟩ | ⟨htv, -⟩)
    · exact h1 huv'
    · exact h5 htv.symm
  have hempty_vz : L' ⟨s(v, z), hvz⟩ = ∅ :=
    list_eq_empty_of_mem_cycle_ne hM hsupp heM hC (by rw [hC_eq]; simp) hne_vz
  have hempty_zt : L' ⟨s(z, t), hzt⟩ = ∅ :=
    list_eq_empty_of_mem_cycle_ne hM hsupp heM hC (by rw [hC_eq]; simp) hne_zt
  have hempty_tu : L' ⟨s(t, u), htu⟩ = ∅ :=
    list_eq_empty_of_mem_cycle_ne hM hsupp heM hC (by rw [hC_eq]; simp) hne_tu
  have hall_iff :
      IsAllowedCycle G L' h {s(u, v), s(v, z), s(z, t), s(t, u)} ↔
        h.get v z hvz ∉ L' ⟨s(u, v), huv⟩ := by
    rw [isAllowedCycle_rooted_iff hprop h1 h2 h3 h4 h5 h6 huv hvz hzt htu hc1 hc2 hne,
      hempty_zt, hempty_vz, hempty_tu]
    simp
  have hmemL : h.get v z hvz ∈ L' ⟨s(u, v), huv⟩ := by
    by_contra hnotmem
    exact hnot (hC_eq ▸ hall_iff.mpr hnotmem)
  have hne_col : h.get v z hvz ≠ h ⟨s(u, v), huv⟩ := by
    intro heq
    exact hne (by simpa [EdgeLabeling.get_eq] using heq.symm)
  refine ⟨h.get v z hvz, ?_, Finset.mem_erase.mpr ⟨hne_col, hmemL⟩⟩
  rw [hC_eq, IsTwoColoredFourCycle.cycleColors_eq_pair hc1 hc2]
  simp

private lemma exists_allowedCycle_of_isConflictEdge {G : SimpleGraph V} [G.LocallyFinite]
    {d s : ℕ} {h : G.EdgeLabeling (Fin d)} (hs : IsStandardColoring G d s h)
    (hs2 : 2 ≤ s) {M : Set (Sym2 V)} (hM : IsDistanceMatching G 3 M)
    {L' : G.edgeSet → Finset (Fin d)}
    (hcard : ∀ e : G.edgeSet, (L' e).card ≤ s - 1)
    (hsupp : ∀ e : G.edgeSet, (L' e).Nonempty → (e : Sym2 V) ∈ M)
    {e : G.edgeSet} (hconf : IsConflictEdge L' h e) :
    ∃ C ∈ twoColoredFourCyclesContaining G h e, IsAllowedCycle G L' h C := by
  classical
  rcases isStandardColoring_iff.mp hs with ⟨_, _, hprop, hcyc⟩
  have hmemL : h e ∈ L' e := isConflictEdge_iff.mp hconf
  have heM : (e : Sym2 V) ∈ M := hsupp e ⟨h e, hmemL⟩
  by_contra hnone
  push Not at hnone
  obtain ⟨e_val, he_mem⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := by simpa using he_mem
    let e₀ : G.edgeSet := ⟨s(u, v), huv⟩
    change (e₀ : Sym2 V) ∈ M at heM
    change h e₀ ∈ L' e₀ at hmemL
    change ∀ C ∈ twoColoredFourCyclesContaining G h e₀, ¬ IsAllowedCycle G L' h C at hnone
    let secondCol : twoColoredFourCyclesContaining G h e₀ →
        {k : Fin d // k ∈ (L' e₀).erase (h e₀)} :=
      fun ⟨C, hC⟩ ↦
        let hex := exists_second_color_mem_erase hprop hM hsupp huv heM hC (hnone C hC)
        ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩
    have hinj : Function.Injective secondCol := by
      rintro ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ heq
      have hval : (secondCol ⟨C₁, hC₁⟩ : Fin d) = (secondCol ⟨C₂, hC₂⟩ : Fin d) :=
        congrArg Subtype.val heq
      have hspec₁ := Classical.choose_spec
        (exists_second_color_mem_erase hprop hM hsupp huv heM hC₁ (hnone C₁ hC₁))
      have hspec₂ := Classical.choose_spec
        (exists_second_color_mem_erase hprop hM hsupp huv heM hC₂ (hnone C₂ hC₂))
      obtain ⟨hC₁_cyc, hC₁_mem⟩ := mem_twoColoredFourCyclesContaining_iff.mp hC₁
      obtain ⟨hC₂_cyc, hC₂_mem⟩ := mem_twoColoredFourCyclesContaining_iff.mp hC₂
      rcases hC₁_cyc.exists_rooted_of_mem huv hC₁_mem with
        ⟨z₁, t₁, -, -, -, -, -, -, hvz₁, hzt₁, htu₁, hC₁_eq, hc1₁, hc2₁, -⟩
      rcases hC₂_cyc.exists_rooted_of_mem huv hC₂_mem with
        ⟨z₂, t₂, -, -, -, -, -, -, hvz₂, hzt₂, htu₂, hC₂_eq, hc1₂, hc2₂, -⟩
      have hk₁ : (secondCol ⟨C₁, hC₁⟩ : Fin d) = h.get v z₁ hvz₁ := by
        have hm : (secondCol ⟨C₁, hC₁⟩ : Fin d) ∈
            cycleColors h {s(u, v), s(v, z₁), s(z₁, t₁), s(t₁, u)} := by
          rw [← hC₁_eq]; exact hspec₁.1
        rw [IsTwoColoredFourCycle.cycleColors_eq_pair hc1₁ hc2₁] at hm
        rcases hm with hm | hm
        · have hne_e₀ : (secondCol ⟨C₁, hC₁⟩ : Fin d) ≠ h e₀ := (Finset.mem_erase.mp hspec₁.2).1
          exact False.elim (hne_e₀ (by simpa [secondCol, e₀, EdgeLabeling.get_eq] using hm))
        · exact hm
      have hk₂ : (secondCol ⟨C₂, hC₂⟩ : Fin d) = h.get v z₂ hvz₂ := by
        have hm : (secondCol ⟨C₂, hC₂⟩ : Fin d) ∈
            cycleColors h {s(u, v), s(v, z₂), s(z₂, t₂), s(t₂, u)} := by
          rw [← hC₂_eq]; exact hspec₂.1
        rw [IsTwoColoredFourCycle.cycleColors_eq_pair hc1₂ hc2₂] at hm
        rcases hm with hm | hm
        · have hne_e₀ : (secondCol ⟨C₂, hC₂⟩ : Fin d) ≠ h e₀ := (Finset.mem_erase.mp hspec₂.2).1
          exact False.elim (hne_e₀ (by simpa [secondCol, e₀, EdgeLabeling.get_eq] using hm))
        · exact hm
      have hEqSet := eq_of_isTwoColoredFourCycle_of_second_color_eq hprop hc2₁ hc2₂
        (hk₁.symm.trans (hval.trans hk₂))
      exact Subtype.ext (hC₁_eq.trans (hEqSet.trans hC₂_eq.symm))
    have hcard_le : Nat.card (twoColoredFourCyclesContaining G h e₀) ≤
        Nat.card {k : Fin d // k ∈ (L' e₀).erase (h e₀)} :=
      Nat.card_le_card_of_injective secondCol hinj
    have hsub_card : Nat.card {k : Fin d // k ∈ (L' e₀).erase (h e₀)} =
        ((L' e₀).erase (h e₀)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have herase_card : ((L' e₀).erase (h e₀)).card = (L' e₀).card - 1 :=
      Finset.card_erase_of_mem hmemL
    have hncard_le : (twoColoredFourCyclesContaining G h e₀).ncard ≤ s - 2 := by
      rw [← Nat.card_coe_set_eq]
      have hL := hcard e₀
      omega
    have hcyc_e₀ := hcyc e₀
    omega

/-- **Repaired Theorem 1.6** (standard-coloring form): if $h$ is a standard $(d, s)$-edge coloring
of $G$, $M$ is a distance-$3$ matching, every list $L'(e)$ has size at most $s - 1$, and every
edge with a nonempty list lies in $M$, then $L'$ is avoidable. -/
theorem IsStandardColoring.isAvoidable_of_isDistanceMatching_three {G : SimpleGraph V}
    [G.LocallyFinite] {d s : ℕ} {h : G.EdgeLabeling (Fin d)} (hs : IsStandardColoring G d s h)
    {M : Set (Sym2 V)} (hM : IsDistanceMatching G 3 M) {L' : G.edgeSet → Finset (Fin d)}
    (hcard : ∀ e : G.edgeSet, (L' e).card ≤ s - 1)
    (hsupp : ∀ e : G.edgeSet, (L' e).Nonempty → (e : Sym2 V) ∈ M) :
    IsAvoidable G L' := by
  classical
  rcases isStandardColoring_iff.mp hs with ⟨_, _, hprop, _⟩
  rw [isAvoidable_iff]
  rcases Nat.lt_or_ge s 2 with hs_lt | hs_ge
  · refine ⟨h, avoidsList_iff.mpr ⟨hprop, fun e he ↦ ?_⟩⟩
    have hzero : (L' e).card = 0 := by have := hcard e; omega
    rw [Finset.card_eq_zero.mp hzero] at he
    exact Finset.notMem_empty _ he
  · have hex_allowed : ∀ (e : G.edgeSet), IsConflictEdge L' h e →
        ∃ C ∈ twoColoredFourCyclesContaining G h e, IsAllowedCycle G L' h C :=
      fun e he ↦ exists_allowedCycle_of_isConflictEdge hs hs_ge hM hcard hsupp he
    let chooseCycle (e : G.edgeSet) (he : IsConflictEdge L' h e) : Set (Sym2 V) :=
      Classical.choose (hex_allowed e he)
    let P : Set (Set (Sym2 V)) :=
      {C | ∃ (e : G.edgeSet) (he : IsConflictEdge L' h e), C = chooseCycle e he}
    have hdisj : P.PairwiseDisjoint id := by
      rintro C₁ ⟨e₁, he₁, rfl⟩ C₂ ⟨e₂, he₂, rfl⟩ hCne
      have he_ne : e₁ ≠ e₂ := by
        intro heq; subst heq; exact hCne rfl
      have hval_ne : (e₁ : Sym2 V) ≠ (e₂ : Sym2 V) := Subtype.coe_ne_coe.mpr he_ne
      have he₁M : (e₁ : Sym2 V) ∈ M := hsupp e₁ ⟨h e₁, isConflictEdge_iff.mp he₁⟩
      have he₂M : (e₂ : Sym2 V) ∈ M := hsupp e₂ ⟨h e₂, isConflictEdge_iff.mp he₂⟩
      have hdist : (3 : ℕ∞) ≤ edgeEdist G (e₁ : Sym2 V) (e₂ : Sym2 V) :=
        (isDistanceMatching_iff G).mp hM |>.2 he₁M he₂M hval_ne
      change Disjoint (chooseCycle e₁ he₁) (chooseCycle e₂ he₂)
      rw [Set.disjoint_left]
      intro e' he'₁ he'₂
      induction e' using Sym2.ind with
      | _ a b =>
        have hC₁ : chooseCycle e₁ he₁ ∈ twoColoredFourCyclesContaining G h e₁ :=
          (Classical.choose_spec (hex_allowed e₁ he₁)).1
        have hC₂ : chooseCycle e₂ he₂ ∈ twoColoredFourCyclesContaining G h e₂ :=
          (Classical.choose_spec (hex_allowed e₂ he₂)).1
        obtain ⟨x₁, hx₁, hx₁a⟩ :=
          edist_le_one_of_mem_twoColoredFourCycle hC₁ he'₁ (Sym2.mem_mk_left a b)
        obtain ⟨x₂, hx₂, hx₂a⟩ :=
          edist_le_one_of_mem_twoColoredFourCycle hC₂ he'₂ (Sym2.mem_mk_left a b)
        have hax₂ : G.edist a x₂ ≤ 1 := by rwa [SimpleGraph.edist_comm]
        have htri : G.edist x₁ x₂ ≤ 2 := calc
          G.edist x₁ x₂ ≤ G.edist x₁ a + G.edist a x₂ := SimpleGraph.edist_triangle
          _ ≤ 1 + 1 := add_le_add hx₁a hax₂
          _ = 2 := by decide
        have hle : edgeEdist G (e₁ : Sym2 V) (e₂ : Sym2 V) ≤ 2 :=
          (edgeEdist_le_of_mem G hx₁ hx₂).trans htri
        exact absurd (hdist.trans hle) (by decide)
    have hallowed : ∀ C ∈ P, IsAllowedCycle G L' h C := by
      rintro C ⟨e, he, rfl⟩
      exact (Classical.choose_spec (hex_allowed e he)).2
    have hcover : ∀ e : G.edgeSet, IsConflictEdge L' h e → ∃ C ∈ P, (e : Sym2 V) ∈ C := by
      intro e he
      exact ⟨chooseCycle e he, ⟨e, he, rfl⟩,
        (mem_twoColoredFourCyclesContaining_iff.mp
          (Classical.choose_spec (hex_allowed e he)).1).2⟩
    exact ⟨swapDisjointCycles h P,
      avoidsList_swapDisjointCycles hprop hdisj hallowed hcover⟩

/-- **Theorem 1.6**: if $G$ is $(d, s)$-edge colorable, $M$ is a distance-$3$ matching in $G$,
$|L'(e)| \le s - 1$ for every edge $e$, and every edge $e$ with $L'(e) \neq \emptyset$ lies in $M$,
then $L'$ is avoidable. -/
theorem isAvoidable_of_isDistanceMatching_three {G : SimpleGraph V} [G.LocallyFinite]
    {d s : ℕ} (hG : IsDSEdgeColorable G d s) {M : Set (Sym2 V)} (hM : IsDistanceMatching G 3 M)
    {L' : G.edgeSet → Finset (Fin d)} (hcard : ∀ e : G.edgeSet, (L' e).card ≤ s - 1)
    (hsupp : ∀ e : G.edgeSet, (L' e).Nonempty → (e : Sym2 V) ∈ M) :
    IsAvoidable G L' := by
  obtain ⟨_, hs⟩ := isDSEdgeColorable_iff.mp hG
  exact hs.isAvoidable_of_isDistanceMatching_three hM hcard hsupp

end SecondTheorem

/-! ### 2. Hall-Type Obstruction on Bipartite Graphs -/

section HallObstruction

/-- If $G$ is a $d$-regular bipartite graph on $A \oplus B$, $M$ is an edge set on which color
$c_0$ is forbidden by $L'$, and $S \subseteq A$ has all its $(G \setminus M)$-neighbors inside a
strictly smaller subset $T \subseteq B$ ($|T| < |S|$), then $L'$ is not avoidable. -/
theorem not_isAvoidable_of_hall_obstruction {A B : Type*}
    {G : SimpleGraph (A ⊕ B)} [G.LocallyFinite]
    {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hbip : ∀ a₁ a₂ : A, ¬ G.Adj (.inl a₁) (.inl a₂))
    {M : Set (Sym2 (A ⊕ B))} {L' : G.edgeSet → Finset (Fin d)} (c₀ : Fin d)
    (hforbid : ∀ e : G.edgeSet, (e : Sym2 (A ⊕ B)) ∈ M → c₀ ∈ L' e)
    {S : Finset A} {T : Finset B} (hcard : T.card < S.card)
    (hclosed : ∀ s ∈ S, ∀ b : B,
      G.Adj (.inl s) (.inr b) → s(.inl s, .inr b) ∉ M → b ∈ T) :
    ¬ IsAvoidable G L' := by
  classical
  intro hav
  rcases isAvoidable_iff.mp hav with ⟨φ, hφ⟩
  rcases avoidsList_iff.mp hφ with ⟨hprop, havoid⟩
  have hcol0 : ∀ s : S, ∃ b : B, ∃ hsb : G.Adj (.inl s.1) (.inr b),
      φ ⟨s(.inl s.1, .inr b), hsb⟩ = c₀ ∧ b ∈ T := by
    intro s
    let inc : G.neighborSet (.inl s.1) → Fin d := fun ⟨w, hw⟩ ↦ φ ⟨s(.inl s.1, w), hw⟩
    have hinj : Function.Injective inc := by
      rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
      rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj] at hprop
      exact Subtype.ext (hprop (.inl s.1) w₁ w₂ hw₁ hw₂ heq)
    have hcard_eq : Fintype.card (G.neighborSet (.inl s.1)) = Fintype.card (Fin d) :=
      (G.card_neighborSet_eq_degree (.inl s.1)).trans
        ((hreg (.inl s.1)).trans (Fintype.card_fin d).symm)
    have hsurj : Function.Surjective inc :=
      ((Fintype.bijective_iff_injective_and_card inc).mpr ⟨hinj, hcard_eq⟩).surjective
    obtain ⟨⟨w, hw⟩, hw_eq⟩ := hsurj c₀
    cases w with
    | inl a => exact False.elim (hbip s.1 a hw)
    | inr b =>
      have hnM : s(.inl s.1, .inr b) ∉ M := by
        intro hm
        have hc := hforbid ⟨s(.inl s.1, .inr b), hw⟩ hm
        rw [← hw_eq] at hc
        exact havoid ⟨s(.inl s.1, .inr b), hw⟩ hc
      exact ⟨b, hw, hw_eq, hclosed s.1 s.2 b hw hnM⟩
  let g : S → T := fun s ↦ ⟨Classical.choose (hcol0 s),
    (Classical.choose_spec (hcol0 s)).2.2⟩
  have hginj : Function.Injective g := by
    intro s₁ s₂ hge
    have hbeq : Classical.choose (hcol0 s₁) = Classical.choose (hcol0 s₂) :=
      congrArg Subtype.val hge
    set b := Classical.choose (hcol0 s₁)
    have hspec₁ := Classical.choose_spec (hcol0 s₁)
    have hspec₂ := Classical.choose_spec (hcol0 s₂)
    have h1 : G.Adj (.inr b) (.inl s₁.1) := hspec₁.1.symm
    have h2 : G.Adj (.inr b) (.inl s₂.1) := (hbeq ▸ hspec₂.1).symm
    have heq_col : φ ⟨s(.inr b, .inl s₁.1), h1⟩ = φ ⟨s(.inr b, .inl s₂.1), h2⟩ := by
      have hc1 : φ ⟨s(.inr b, .inl s₁.1), h1⟩ = c₀ := by
        simpa [b, Sym2.eq_swap] using hspec₁.2.1
      have hc2 : φ ⟨s(.inr b, .inl s₂.1), h2⟩ = c₀ := by
        simpa [b, Sym2.eq_swap, hbeq] using hspec₂.2.1
      exact hc1.trans hc2.symm
    rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj] at hprop
    have hinl : Sum.inl s₁.1 = (Sum.inl s₂.1 : A ⊕ B) :=
      hprop (.inr b) (.inl s₁.1) (.inl s₂.1) h1 h2 heq_col
    exact Subtype.ext (Sum.inl.inj hinl)
  have hle := Fintype.card_le_of_injective g hginj
  rw [Fintype.card_coe, Fintype.card_coe] at hle
  omega

end HallObstruction

/-! ### 3. Explicit 30-Vertex Distance-2 Sharpness Counterexample -/

section Counterexample

private def cePerm0 : Fin 15 → Fin 15
  | 0 => 7 | 1 => 8 | 2 => 0 | 3 => 3 | 4 => 6
  | 5 => 2 | 6 => 5 | 7 => 4 | 8 => 14 | 9 => 10
  | 10 => 1 | 11 => 11 | 12 => 12 | 13 => 9 | _ => 13

private def cePerm1 : Fin 15 → Fin 15
  | 0 => 3 | 1 => 1 | 2 => 9 | 3 => 10 | 4 => 4
  | 5 => 5 | 6 => 2 | 7 => 6 | 8 => 11 | 9 => 7
  | 10 => 8 | 11 => 14 | 12 => 13 | 13 => 0 | _ => 12

private def cePerm2 : Fin 15 → Fin 15
  | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 5 | 4 => 11
  | 5 => 12 | 6 => 3 | 7 => 2 | 8 => 9 | 9 => 13
  | 10 => 7 | 11 => 6 | 12 => 14 | 13 => 8 | _ => 10

private def cePerm3 : Fin 15 → Fin 15
  | 0 => 4 | 1 => 5 | 2 => 1 | 3 => 0 | 4 => 3
  | 5 => 6 | 6 => 13 | 7 => 14 | 8 => 7 | 9 => 11
  | 10 => 9 | 11 => 12 | 12 => 2 | 13 => 10 | _ => 8

private def cePerm : Fin 4 → Fin 15 → Fin 15
  | 0 => cePerm0
  | 1 => cePerm1
  | 2 => cePerm2
  | 3 => cePerm3

private def ceInv0 : Fin 15 → Fin 15
  | 0 => 2 | 1 => 10 | 2 => 5 | 3 => 3 | 4 => 7
  | 5 => 6 | 6 => 4 | 7 => 0 | 8 => 1 | 9 => 13
  | 10 => 9 | 11 => 11 | 12 => 12 | 13 => 14 | _ => 8

private def ceInv1 : Fin 15 → Fin 15
  | 0 => 13 | 1 => 1 | 2 => 6 | 3 => 0 | 4 => 4
  | 5 => 5 | 6 => 7 | 7 => 9 | 8 => 10 | 9 => 2
  | 10 => 3 | 11 => 8 | 12 => 14 | 13 => 12 | _ => 11

private def ceInv2 : Fin 15 → Fin 15
  | 0 => 1 | 1 => 0 | 2 => 7 | 3 => 6 | 4 => 2
  | 5 => 3 | 6 => 11 | 7 => 10 | 8 => 13 | 9 => 8
  | 10 => 14 | 11 => 4 | 12 => 5 | 13 => 9 | _ => 12

private def ceInv3 : Fin 15 → Fin 15
  | 0 => 3 | 1 => 2 | 2 => 12 | 3 => 4 | 4 => 0
  | 5 => 1 | 6 => 5 | 7 => 8 | 8 => 14 | 9 => 10
  | 10 => 13 | 11 => 9 | 12 => 11 | 13 => 6 | _ => 7

private def ceInv : Fin 4 → Fin 15 → Fin 15
  | 0 => ceInv0
  | 1 => ceInv1
  | 2 => ceInv2
  | 3 => ceInv3

private lemma cePerm_ceInv : ∀ (c : Fin 4) (b : Fin 15), cePerm c (ceInv c b) = b := by
  decide

private lemma ceInv_cePerm : ∀ (c : Fin 4) (a : Fin 15), ceInv c (cePerm c a) = a := by
  decide

private lemma cePerm_inj_color :
    ∀ (a : Fin 15) (c₁ c₂ : Fin 4), cePerm c₁ a = cePerm c₂ a → c₁ = c₂ := by
  decide

private def ceAdj (u v : Fin 15 ⊕ Fin 15) : Bool :=
  match u, v with
  | .inl a, .inr b =>
      cePerm 0 a == b || cePerm 1 a == b || cePerm 2 a == b || cePerm 3 a == b
  | .inr b, .inl a =>
      cePerm 0 a == b || cePerm 1 a == b || cePerm 2 a == b || cePerm 3 a == b
  | _, _ => false

private lemma ceAdj_symm {u v : Fin 15 ⊕ Fin 15} (h : ceAdj u v = true) :
    ceAdj v u = true := by
  cases u <;> cases v <;> simp_all [ceAdj]

private lemma ceAdj_irrefl (u : Fin 15 ⊕ Fin 15) : ¬ (ceAdj u u = true) := by
  cases u <;> simp [ceAdj]

/-- Explicit $30$-vertex $4$-regular bipartite counterexample graph on `Fin 15 ⊕ Fin 15`, defined
as the edge-disjoint union of four perfect matchings. -/
def hallCounterexampleGraph : SimpleGraph (Fin 15 ⊕ Fin 15) where
  Adj u v := ceAdj u v = true
  symm := ⟨fun _ _ h ↦ ceAdj_symm h⟩
  loopless := ⟨ceAdj_irrefl⟩

noncomputable instance instDecidableRelHallCounterexampleGraphAdj :
    DecidableRel hallCounterexampleGraph.Adj :=
  Classical.decRel _

@[simp]
theorem hallCounterexampleGraph_not_adj_inl (a₁ a₂ : Fin 15) :
    ¬ hallCounterexampleGraph.Adj (.inl a₁) (.inl a₂) := by
  change ¬ (ceAdj (.inl a₁) (.inl a₂) = true)
  simp [ceAdj]

@[simp]
theorem hallCounterexampleGraph_not_adj_inr (b₁ b₂ : Fin 15) :
    ¬ hallCounterexampleGraph.Adj (.inr b₁) (.inr b₂) := by
  change ¬ (ceAdj (.inr b₁) (.inr b₂) = true)
  simp [ceAdj]

private def ceColor (u v : Fin 15 ⊕ Fin 15) : Fin 4 :=
  match u, v with
  | .inl a, .inr b | .inr b, .inl a =>
      if cePerm 0 a = b then 0
      else if cePerm 1 a = b then 1
      else if cePerm 2 a = b then 2
      else 3
  | _, _ => 0

private lemma ceColor_symm (u v : Fin 15 ⊕ Fin 15) : ceColor u v = ceColor v u := by
  cases u <;> cases v <;> rfl

private lemma ceAdj_inl_inr_iff (a b : Fin 15) :
    hallCounterexampleGraph.Adj (.inl a) (.inr b) ↔ ∃ c : Fin 4, cePerm c a = b := by
  change ceAdj (.inl a) (.inr b) = true ↔ ∃ c : Fin 4, cePerm c a = b
  simp only [ceAdj, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  · rintro ⟨c, rfl⟩
    fin_cases c <;> simp

private lemma ceAdj_of_cePerm (c : Fin 4) (a : Fin 15) :
    hallCounterexampleGraph.Adj (.inl a) (.inr (cePerm c a)) :=
  (ceAdj_inl_inr_iff a (cePerm c a)).mpr ⟨c, rfl⟩

private lemma ceColor_of_cePerm :
    ∀ (c : Fin 4) (a : Fin 15), ceColor (.inl a) (.inr (cePerm c a)) = c := by
  decide

private lemma cePerm_ceColor {a b : Fin 15}
    (h : hallCounterexampleGraph.Adj (.inl a) (.inr b)) :
    cePerm (ceColor (.inl a) (.inr b)) a = b := by
  obtain ⟨c, rfl⟩ := (ceAdj_inl_inr_iff a b).mp h
  rw [ceColor_of_cePerm]

/-- The canonical proper $4$-edge coloring of `hallCounterexampleGraph` assigning each of the
four matchings a distinct color in `Fin 4`. -/
noncomputable def hallCounterexampleColoring : hallCounterexampleGraph.EdgeLabeling (Fin 4) :=
  EdgeLabeling.mk (fun u v _ ↦ ceColor u v) (fun u v _ ↦ ceColor_symm v u)

private lemma hallCounterexampleColoring_get {u v : Fin 15 ⊕ Fin 15}
    (h : hallCounterexampleGraph.Adj u v) :
    hallCounterexampleColoring.get u v h = ceColor u v :=
  EdgeLabeling.get_mk _ _ u v h

theorem hallCounterexample_isProperEdgeColoring :
    hallCounterexampleGraph.IsProperEdgeColoring hallCounterexampleColoring := by
  rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
  intro x w₁ w₂ hw₁ hw₂ heq
  have hcol : ceColor x w₁ = ceColor x w₂ := by
    rw [← hallCounterexampleColoring_get hw₁, ← hallCounterexampleColoring_get hw₂]
    simpa [EdgeLabeling.get_eq] using heq
  cases x with
  | inl a =>
    cases w₁ with
    | inl a₁ => exact False.elim (hallCounterexampleGraph_not_adj_inl a a₁ hw₁)
    | inr b₁ =>
      cases w₂ with
      | inl a₂ => exact False.elim (hallCounterexampleGraph_not_adj_inl a a₂ hw₂)
      | inr b₂ =>
        have h1 := cePerm_ceColor hw₁
        have h2 := cePerm_ceColor hw₂
        rw [hcol] at h1
        exact congrArg Sum.inr (h1.symm.trans h2)
  | inr b =>
    cases w₁ with
    | inr b₁ => exact False.elim (hallCounterexampleGraph_not_adj_inr b b₁ hw₁)
    | inl a₁ =>
      cases w₂ with
      | inr b₂ => exact False.elim (hallCounterexampleGraph_not_adj_inr b b₂ hw₂)
      | inl a₂ =>
        have h1 := cePerm_ceColor hw₁.symm
        have h2 := cePerm_ceColor hw₂.symm
        rw [ceColor_symm] at h1 h2
        rw [hcol] at h1
        have hp : cePerm (ceColor (.inr b) (.inl a₂)) a₁ =
            cePerm (ceColor (.inr b) (.inl a₂)) a₂ := h1.trans h2.symm
        have ha := congrArg (ceInv (ceColor (.inr b) (.inl a₂))) hp
        rw [ceInv_cePerm, ceInv_cePerm] at ha
        exact congrArg Sum.inl ha

theorem hallCounterexample_isRegularOfDegree :
    hallCounterexampleGraph.IsRegularOfDegree 4 := by
  intro v
  rw [← hallCounterexampleGraph.card_neighborSet_eq_degree v]
  cases v with
  | inl a =>
    let e : Fin 4 ≃ hallCounterexampleGraph.neighborSet (.inl a) :=
      { toFun := fun c ↦ ⟨.inr (cePerm c a), ceAdj_of_cePerm c a⟩
        invFun := fun ⟨w, hw⟩ ↦ ceColor (.inl a) w
        left_inv := fun c ↦ ceColor_of_cePerm c a
        right_inv := by
          rintro ⟨w, hw⟩
          cases w with
          | inl a' => exact False.elim (hallCounterexampleGraph_not_adj_inl a a' hw)
          | inr b => exact Subtype.ext (congrArg Sum.inr (cePerm_ceColor hw)) }
    exact (Fintype.card_congr e.symm).trans (Fintype.card_fin 4)
  | inr b =>
    let e : Fin 4 ≃ hallCounterexampleGraph.neighborSet (.inr b) :=
      { toFun := fun c ↦ ⟨.inl (ceInv c b), by
          change hallCounterexampleGraph.Adj (.inr b) (.inl (ceInv c b))
          rw [SimpleGraph.adj_comm]
          have h := ceAdj_of_cePerm c (ceInv c b)
          rwa [cePerm_ceInv] at h⟩
        invFun := fun ⟨w, hw⟩ ↦ ceColor (.inr b) w
        left_inv := fun c ↦ by
          change ceColor (.inr b) (.inl (ceInv c b)) = c
          rw [ceColor_symm]
          have h := ceColor_of_cePerm c (ceInv c b)
          rwa [cePerm_ceInv] at h
        right_inv := by
          rintro ⟨w, hw⟩
          cases w with
          | inr b' => exact False.elim (hallCounterexampleGraph_not_adj_inr b b' hw)
          | inl a =>
            apply Subtype.ext
            apply congrArg Sum.inl
            have hp : cePerm (ceColor (.inr b) (.inl a)) a = b := by
              rw [ceColor_symm]
              exact cePerm_ceColor hw.symm
            dsimp only
            conv_lhs => arg 2; rw [← hp]
            rw [ceInv_cePerm] }
    exact (Fintype.card_congr e.symm).trans (Fintype.card_fin 4)

private lemma cePerm_exists_fourCycle :
    ∀ (c : Fin 4) (a : Fin 15),
      ∃ c' : Fin 4, c' ≠ c ∧ cePerm c (ceInv c' (cePerm c a)) = cePerm c' a := by
  decide

theorem hallCounterexample_isStandardColoring :
    IsStandardColoring hallCounterexampleGraph 4 2 hallCounterexampleColoring := by
  rw [isStandardColoring_iff]
  refine ⟨hallCounterexample_isRegularOfDegree, by decide,
    hallCounterexample_isProperEdgeColoring, fun e ↦ ?_⟩
  obtain ⟨e_val, he⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : hallCounterexampleGraph.Adj u v := by simpa using he
    suffices hne : (twoColoredFourCyclesContaining hallCounterexampleGraph
        hallCounterexampleColoring ⟨s(u, v), huv⟩).Nonempty by
      have hfin := finite_twoColoredFourCyclesContaining hallCounterexample_isProperEdgeColoring
        ⟨s(u, v), huv⟩
      have hpos := (Set.ncard_pos hfin).mpr hne
      omega
    have exists_cycle_from :
        ∀ (a b : Fin 15), hallCounterexampleGraph.Adj (.inl a) (.inr b) →
          ∃ C : Set (Sym2 (Fin 15 ⊕ Fin 15)),
            IsTwoColoredFourCycle hallCounterexampleGraph hallCounterexampleColoring C ∧
              s(Sum.inl a, Sum.inr b) ∈ C := by
      intro a b hab
      set c := ceColor (.inl a) (.inr b)
      have hbc : cePerm c a = b := cePerm_ceColor hab
      obtain ⟨c', hc'_ne, hcyc_eq⟩ := cePerm_exists_fourCycle c a
      set a' := ceInv c' b
      set b' := cePerm c' a
      have ha'_eq : cePerm c' a' = b := cePerm_ceInv c' b
      have hb'_eq : cePerm c a' = b' := by simpa [a', b', hbc] using hcyc_eq
      have ha_ne : a ≠ a' := by
        intro heq
        have h1 : cePerm c a = cePerm c' a := by rw [hbc, ← ha'_eq, ← heq]
        exact hc'_ne (cePerm_inj_color a c c' h1).symm
      have hb_ne : b ≠ b' := by
        intro heq
        have h1 : cePerm c a = cePerm c' a := by rw [hbc, heq]
        exact hc'_ne (cePerm_inj_color a c c' h1).symm
      have hvz : hallCounterexampleGraph.Adj (.inr b) (.inl a') := by
        rw [SimpleGraph.adj_comm, ← ha'_eq]; exact ceAdj_of_cePerm c' a'
      have hzt : hallCounterexampleGraph.Adj (.inl a') (.inr b') := by
        rw [← hb'_eq]; exact ceAdj_of_cePerm c a'
      have htu : hallCounterexampleGraph.Adj (.inr b') (.inl a) := by
        rw [SimpleGraph.adj_comm]; exact ceAdj_of_cePerm c' a
      have hc1 : hallCounterexampleColoring.get (.inl a) (.inr b) hab =
          hallCounterexampleColoring.get (.inl a') (.inr b') hzt := by
        simp only [hallCounterexampleColoring_get]
        rw [← hbc, ceColor_of_cePerm]
        conv_rhs => rw [← hb'_eq, ceColor_of_cePerm]
      have hc2 : hallCounterexampleColoring.get (.inr b) (.inl a') hvz =
          hallCounterexampleColoring.get (.inr b') (.inl a) htu := by
        simp only [hallCounterexampleColoring_get]
        rw [ceColor_symm (.inr b) (.inl a'), ceColor_symm (.inr b') (.inl a)]
        rw [← ha'_eq, ceColor_of_cePerm]
        dsimp only [b']
        rw [ceColor_of_cePerm]
      have hcol_ne : hallCounterexampleColoring.get (.inl a) (.inr b) hab ≠
          hallCounterexampleColoring.get (.inr b) (.inl a') hvz := by
        simp only [hallCounterexampleColoring_get]
        conv_lhs => rw [← hbc, ceColor_of_cePerm]
        conv_rhs => rw [ceColor_symm, ← ha'_eq, ceColor_of_cePerm]
        exact hc'_ne.symm
      refine ⟨{s(Sum.inl a, Sum.inr b), s(Sum.inr b, Sum.inl a'),
          s(Sum.inl a', Sum.inr b'), s(Sum.inr b', Sum.inl a)}, ?_, by simp⟩
      exact isTwoColoredFourCycle_iff.mpr ⟨.inl a, .inr b, .inl a', .inr b',
        by simp, by simp [ha_ne], by simp, by simp, by simp [hb_ne], by simp,
        hab, hvz, hzt, htu, rfl, hc1, hc2, hcol_ne⟩
    cases u with
    | inl a =>
      cases v with
      | inl a' => exact False.elim (hallCounterexampleGraph_not_adj_inl a a' huv)
      | inr b =>
        obtain ⟨C, hC, hm⟩ := exists_cycle_from a b huv
        exact ⟨C, mem_twoColoredFourCyclesContaining_iff.mpr ⟨hC, hm⟩⟩
    | inr b =>
      cases v with
      | inr b' => exact False.elim (hallCounterexampleGraph_not_adj_inr b b' huv)
      | inl a =>
        obtain ⟨C, hC, hm⟩ := exists_cycle_from a b huv.symm
        exact ⟨C, mem_twoColoredFourCyclesContaining_iff.mpr
          ⟨hC, by simpa [Sym2.eq_swap] using hm⟩⟩

theorem hallCounterexample_isDSEdgeColorable :
    IsDSEdgeColorable hallCounterexampleGraph 4 2 :=
  hallCounterexample_isStandardColoring.isDSEdgeColorable

/-- The $8$-edge induced matching $M = \{ \{\mathrm{inl}(s), \mathrm{inr}(s + 7)\} \mid s < 8 \}$
in `hallCounterexampleGraph`. -/
def hallCounterexampleMatching : Set (Sym2 (Fin 15 ⊕ Fin 15)) :=
  {e | ∃ s : Fin 8, e = s(Sum.inl (Fin.castAdd 7 s), Sum.inr (Fin.natAdd 7 s))}

lemma hallCounterexampleMatching_def :
    hallCounterexampleMatching =
      {e | ∃ s : Fin 8, e = s(Sum.inl (Fin.castAdd 7 s), Sum.inr (Fin.natAdd 7 s))} := by
  exact Set.ext fun _ ↦ Iff.rfl

@[simp, grind =]
theorem mem_hallCounterexampleMatching_iff {e : Sym2 (Fin 15 ⊕ Fin 15)} :
    e ∈ hallCounterexampleMatching ↔
      ∃ s : Fin 8, e = s(Sum.inl (Fin.castAdd 7 s), Sum.inr (Fin.natAdd 7 s)) :=
  Iff.rfl

private lemma ceMatching_edge :
    ∀ s : Fin 8, ∃ c : Fin 4, cePerm c (Fin.castAdd 7 s) = Fin.natAdd 7 s := by
  decide

private lemma ceMatching_no_cross :
    ∀ (s₁ s₂ : Fin 8) (c : Fin 4), s₁ ≠ s₂ →
      cePerm c (Fin.castAdd 7 s₁) ≠ Fin.natAdd 7 s₂ := by
  decide

theorem hallCounterexample_isDistanceMatching :
    IsDistanceMatching hallCounterexampleGraph 2 hallCounterexampleMatching := by
  rw [isDistanceMatching_two_iff_isInducedMatching, SimpleGraph.isInducedMatching_iff]
  constructor
  · rintro e he
    obtain ⟨s, rfl⟩ := mem_hallCounterexampleMatching_iff.mp he
    obtain ⟨c, hc⟩ := ceMatching_edge s
    rw [SimpleGraph.mem_edgeSet, ← hc]
    exact ceAdj_of_cePerm c (Fin.castAdd 7 s)
  · rintro e₁ he₁ e₂ he₂ hne u hu v hv
    obtain ⟨s₁, rfl⟩ := mem_hallCounterexampleMatching_iff.mp he₁
    obtain ⟨s₂, rfl⟩ := mem_hallCounterexampleMatching_iff.mp he₂
    have hs_ne : s₁ ≠ s₂ := fun h ↦ hne (by subst h; rfl)
    simp only [Sym2.mem_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · refine ⟨fun h ↦ hs_ne ?_, hallCounterexampleGraph_not_adj_inl _ _⟩
      exact Fin.ext (by simpa [Fin.ext_iff] using Sum.inl.inj h)
    · refine ⟨by simp, fun h ↦ ?_⟩
      obtain ⟨c, hc⟩ := (ceAdj_inl_inr_iff _ _).mp h
      exact ceMatching_no_cross s₁ s₂ c hs_ne hc
    · refine ⟨by simp, fun h ↦ ?_⟩
      obtain ⟨c, hc⟩ := (ceAdj_inl_inr_iff _ _).mp h.symm
      exact ceMatching_no_cross s₂ s₁ c hs_ne.symm hc
    · refine ⟨fun h ↦ hs_ne ?_, hallCounterexampleGraph_not_adj_inr _ _⟩
      have h' := Fin.ext_iff.mp (Sum.inr.inj h)
      exact Fin.ext (by simpa using h')

/-- The forbidden list assignment on `hallCounterexampleGraph`: $L'(e) = \{0\}$ for edges in
`hallCounterexampleMatching` and $L'(e) = \emptyset$ elsewhere. -/
noncomputable def hallCounterexampleList
    (e : hallCounterexampleGraph.edgeSet) : Finset (Fin 4) := by
  classical
  exact if (e : Sym2 (Fin 15 ⊕ Fin 15)) ∈ hallCounterexampleMatching then {0} else ∅

@[simp, grind =]
theorem mem_hallCounterexampleList_iff {e : hallCounterexampleGraph.edgeSet} {c : Fin 4} :
    c ∈ hallCounterexampleList e ↔
      c = 0 ∧ (e : Sym2 (Fin 15 ⊕ Fin 15)) ∈ hallCounterexampleMatching := by
  classical
  change c ∈ (if (e : Sym2 (Fin 15 ⊕ Fin 15)) ∈ hallCounterexampleMatching then {0} else ∅) ↔ _
  by_cases he : (e : Sym2 (Fin 15 ⊕ Fin 15)) ∈ hallCounterexampleMatching
  · simp [he]
  · simp [he]

@[simp, grind =]
theorem hallCounterexampleList_apply_of_mem {e : hallCounterexampleGraph.edgeSet}
    (he : (e : Sym2 (Fin 15 ⊕ Fin 15)) ∈ hallCounterexampleMatching) :
    hallCounterexampleList e = {0} := by
  ext c
  simp [he]

@[simp, grind =]
theorem hallCounterexampleList_apply_of_notMem {e : hallCounterexampleGraph.edgeSet}
    (he : (e : Sym2 (Fin 15 ⊕ Fin 15)) ∉ hallCounterexampleMatching) :
    hallCounterexampleList e = ∅ := by
  ext c
  simp [he]

theorem hallCounterexampleList_card_le (e : hallCounterexampleGraph.edgeSet) :
    (hallCounterexampleList e).card ≤ 2 - 1 := by
  by_cases he : (e : Sym2 (Fin 15 ⊕ Fin 15)) ∈ hallCounterexampleMatching
  · simp [he]
  · simp [he]

theorem hallCounterexampleList_mem_of_nonempty (e : hallCounterexampleGraph.edgeSet)
    (hne : (hallCounterexampleList e).Nonempty) :
    (e : Sym2 (Fin 15 ⊕ Fin 15)) ∈ hallCounterexampleMatching := by
  by_contra hnm
  simp [hnm] at hne

private lemma ceHall_closed_aux :
    ∀ (s : Fin 15) (c : Fin 4), s.1 < 8 →
      ¬ (cePerm c s).1 < 7 → (cePerm c s).1 = s.1 + 7 := by
  decide

theorem hallCounterexample_hall_failure :
    ∃ S T : Finset (Fin 15), T.card < S.card ∧
      ∀ s ∈ S, ∀ b : Fin 15,
        hallCounterexampleGraph.Adj (.inl s) (.inr b) →
          s(.inl s, .inr b) ∉ hallCounterexampleMatching → b ∈ T := by
  let S : Finset (Fin 15) := Finset.univ.filter (fun s : Fin 15 ↦ s.1 < 8)
  let T : Finset (Fin 15) := Finset.univ.filter (fun b : Fin 15 ↦ b.1 < 7)
  refine ⟨S, T, by decide, fun s hs b hadj hnM ↦ ?_⟩
  have hs8 : s.1 < 8 := (Finset.mem_filter.mp hs).2
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ b, ?_⟩
  by_contra hb7
  obtain ⟨c, hc⟩ := (ceAdj_inl_inr_iff s b).mp hadj
  have hsum := ceHall_closed_aux s c hs8 (by rw [hc]; exact hb7)
  apply hnM
  refine ⟨⟨s.1, hs8⟩, ?_⟩
  have hs_eq : Fin.castAdd 7 ⟨s.1, hs8⟩ = s := Fin.ext rfl
  have hb_eq : Fin.natAdd 7 ⟨s.1, hs8⟩ = b :=
    Fin.ext (by simpa [hc, Nat.add_comm] using hsum.symm)
  rw [hs_eq, hb_eq]

theorem hallCounterexample_not_isAvoidable :
    ¬ IsAvoidable hallCounterexampleGraph hallCounterexampleList := by
  obtain ⟨S, T, hcard, hclosed⟩ := hallCounterexample_hall_failure
  exact not_isAvoidable_of_hall_obstruction
    hallCounterexample_isRegularOfDegree
    hallCounterexampleGraph_not_adj_inl
    0
    (fun e he ↦ by rw [hallCounterexampleList_apply_of_mem he]; simp)
    hcard
    hclosed

/-- Explicit witness showing sharpness of the distance-$3$ matching hypothesis in Theorem 1.6:
avoidability fails when `IsDistanceMatching G 3 M` is weakened to a distance-$2$ (induced)
matching. -/
theorem exists_counterexample_isDistanceMatching_two :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : G.LocallyFinite) (d s : ℕ) (M : Set (Sym2 V))
      (L' : G.edgeSet → Finset (Fin d)),
      IsDSEdgeColorable G d s ∧
      IsDistanceMatching G 2 M ∧
      (∀ e : G.edgeSet, (L' e).card ≤ s - 1) ∧
      (∀ e : G.edgeSet, (L' e).Nonempty → (e : Sym2 V) ∈ M) ∧
      ¬ IsAvoidable G L' :=
  ⟨Fin 15 ⊕ Fin 15, inferInstance, inferInstance, hallCounterexampleGraph, inferInstance,
    4, 2, hallCounterexampleMatching, hallCounterexampleList,
    hallCounterexample_isDSEdgeColorable, hallCounterexample_isDistanceMatching,
    hallCounterexampleList_card_le, hallCounterexampleList_mem_of_nonempty,
    hallCounterexample_not_isAvoidable⟩

/-- Sharpness of Theorem 1.6: replacing the distance-$3$ matching hypothesis by a distance-$2$
(induced) matching makes the avoidability statement false, even on finite $4$-regular bipartite
$(4, 2)$-edge colorable graphs. -/
theorem not_isAvoidable_of_isDistanceMatching_two :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
      (d s : ℕ) (M : Set (Sym2 V)) (L' : G.edgeSet → Finset (Fin d)),
      IsDSEdgeColorable G d s →
      IsDistanceMatching G 2 M →
      (∀ e : G.edgeSet, (L' e).card ≤ s - 1) →
      (∀ e : G.edgeSet, (L' e).Nonempty → (e : Sym2 V) ∈ M) →
      IsAvoidable G L' := by
  intro hlit
  exact hallCounterexample_not_isAvoidable
    (hlit (Fin 15 ⊕ Fin 15) hallCounterexampleGraph 4 2
      hallCounterexampleMatching hallCounterexampleList
      hallCounterexample_isDSEdgeColorable
      hallCounterexample_isDistanceMatching
      hallCounterexampleList_card_le
      hallCounterexampleList_mem_of_nonempty)

end Counterexample

end Papers.arxiv_1904_07728
