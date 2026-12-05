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
import PaperLib.Probability.Combinatorics.LovaszLocalLemma
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Literal Lemma 2.2 via the Asymmetric Lovász Local Lemma

Formalization of the unmodified literal inequality version of Lemma 2.2 from Lan Anh Pham,
*"On restricted colorings of $(d,s)$-edge colorable graphs"*, `arXiv:1904.07728v2` (2019-05-25;
Section 2, lines 409–419), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1904_07728.lemma2_of_permuted_literal_ineq`: proves list avoidance from
  `SatisfiesPermutedConditions G s h γ τ L (h.compRight ρ)` and the exact unmodified inequality
  `(2)`, `s - τ * s - 9 * γ * s - 3 * ε * s - (20 * γ / ε) * d - 3 > 0`, by selecting a
  pairwise edge-disjoint family of conflict-free allowed $2$-colored $4$-cycles via the Asymmetric
  Lovász Local Lemma.
* `Papers.arxiv_1904_07728.lemma2_literal`: exact unmodified statement of Lemma 2.2 under
  `SatisfiesPermutedConditionsLiteral` and inequality `(2)`, delegating via
  `SatisfiesPermutedConditionsLiteral.toSatisfiesPermutedConditions`.

## Source correspondence

* Section 2 (`main.tex`, lines 409–419): Lemma 2.2 and inequality `(2)`.

## Formalization notes

Both `lemma2_literal` and `lemma2_of_permuted_literal_ineq` preserve the exact unmodified
inequality `(2)` from Lemma 2.2. Because the literal `(1 - \tau) s` bound in Lemma 2.1 fails by
$1$ on $Q_{11}$ (see `PermutationLemma.lean`), `lemma2_of_permuted_literal_ineq` requires only
the repaired `SatisfiesPermutedConditions` bound `> (1 - \tau) s - 1`, replacing the greedy
step-by-step argument by an Asymmetric Lovász Local Lemma argument on conflict-free allowed
$2$-colored $4$-cycles.
-/

public section

namespace Papers.arxiv_1904_07728

open SimpleGraph

section LiteralLemma2

/-! ### 1. Parameter Bounds and Elementary Inequalities -/

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (S : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ S, x i ≤ ∏ i ∈ S, (1 - x i) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a T ha ih =>
    have hx_a := hx a (Finset.mem_cons_self a T)
    have hx_T : ∀ i ∈ T, 0 ≤ x i ∧ x i ≤ 1 := fun i hi ↦ hx i (Finset.mem_cons_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ T, x i := Finset.sum_nonneg fun i hi ↦ (hx_T i hi).1
    rw [Finset.sum_cons, Finset.prod_cons]
    have hmul : (1 - x a) * (1 - ∑ i ∈ T, x i) ≤ (1 - x a) * ∏ i ∈ T, (1 - x i) :=
      mul_le_mul_of_nonneg_left (ih hx_T) (sub_nonneg.mpr hx_a.2)
    nlinarith [hx_a.1, hsum_nonneg]

private lemma literal_ineq_param_bounds {d s : ℕ} (hs_le : s ≤ d) {γ τ ε : ℝ}
    (hγ_pos : 0 < γ) (hτ_pos : 0 < τ) (hτ_lt : τ < 1) (hε_pos : 0 < ε) (hgs : 1 ≤ γ * s)
    (hineq : (s : ℝ) - τ * s - 9 * γ * s - 3 * ε * s - (20 * γ / ε) * d - 3 > 0) :
    0 < s ∧ 0 < 1 - τ - 4 * γ ∧ 236 < (1 - τ - 4 * γ) * s ∧
      16 * γ / (1 - τ - 4 * γ) < 1 / 14 := by
  have hs_pos_nat : 0 < s := by
    by_contra! hs0
    have hs_eq : s = 0 := Nat.eq_zero_of_le_zero hs0
    subst hs_eq
    rw [Nat.cast_zero, mul_zero] at hgs
    linarith
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs_pos_nat
  have hsd : (s : ℝ) ≤ d := by exact_mod_cast hs_le
  have hε0 : ε ≠ 0 := hε_pos.ne'
  have h20_nonneg : 0 ≤ 20 * γ / ε := by positivity
  have h20_le : (20 * γ / ε) * s ≤ (20 * γ / ε) * d := mul_le_mul_of_nonneg_left hsd h20_nonneg
  set u : ℝ := 1 - τ
  have hu_pos : 0 < u := sub_pos.mpr hτ_lt
  have hu_lt : u < 1 := by linarith
  have h_mul_s : (u - 9 * γ - (3 * ε + 20 * γ / ε)) * s > 0 := by
    have h1 : (u - 9 * γ - 3 * ε - 20 * γ / ε) * s - 3 > 0 := by
      have hid : (u - 9 * γ - 3 * ε - 20 * γ / ε) * s =
          (s : ℝ) - τ * s - 9 * γ * s - 3 * ε * s - (20 * γ / ε) * s := by
        dsimp [u]; ring
      linarith
    have hid2 : (u - 9 * γ - (3 * ε + 20 * γ / ε)) * s =
        (u - 9 * γ - 3 * ε - 20 * γ / ε) * s := by ring
    linarith
  have hu9_gt : 3 * ε + 20 * γ / ε < u - 9 * γ := by nlinarith
  have hsum_pos : 0 < 3 * ε + 20 * γ / ε := by positivity
  have hu9_pos : 0 < u - 9 * γ := hsum_pos.trans hu9_gt
  have h_amgm : 240 * γ ≤ (3 * ε + 20 * γ / ε) ^ 2 := by
    have hid : (3 * ε + 20 * γ / ε) ^ 2 - 240 * γ = (3 * ε - 20 * γ / ε) ^ 2 := by
      field_simp; ring
    linarith [sq_nonneg (3 * ε - 20 * γ / ε)]
  have h_sq_lt : (3 * ε + 20 * γ / ε) ^ 2 < (u - 9 * γ) ^ 2 := by nlinarith
  have hu_sq : 240 * γ < u ^ 2 := by
    have hdiff : u ^ 2 - (u - 9 * γ) ^ 2 = 9 * γ * (u + (u - 9 * γ)) := by ring
    have hpos_diff : 0 < 9 * γ * (u + (u - 9 * γ)) := by positivity
    linarith
  have hu_lt_self : u ^ 2 < u := by nlinarith
  have h240_lt_u : 240 * γ < u := hu_sq.trans hu_lt_self
  have hu4_pos : 0 < u - 4 * γ := by linarith
  have h236_s : 236 < (u - 4 * γ) * s := by
    have hmul1 : 236 * γ < (u - 4 * γ) * 1 := by linarith
    have hmul2 : (u - 4 * γ) * 1 ≤ (u - 4 * γ) * (γ * s) :=
      mul_le_mul_of_nonneg_left hgs hu4_pos.le
    have hmul3 : 236 * γ < ((u - 4 * γ) * s) * γ := by linarith
    exact lt_of_mul_lt_mul_right hmul3 hγ_pos.le
  have h16_div : 16 * γ / (u - 4 * γ) < 1 / 14 := by
    rw [div_lt_div_iff₀ hu4_pos (by norm_num)]
    linarith
  exact ⟨hs_pos_nat, hu4_pos, h236_s, h16_div⟩

/-! ### 2. Cycle Geometry and Conflict-Free Cycle Counting -/

private lemma ncard_sdiff_singleton_le {α : Type*} [Finite α] {S : Set α} {e : α} {B : ℝ}
    (hS : (S.ncard : ℝ) ≤ B) (he : e ∈ S) : ((S \ {e}).ncard : ℝ) ≤ B - 1 := by
  have hcard : (S \ {e}).ncard + 1 = S.ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem he, Nat.sub_add_cancel]
    exact (Set.ncard_pos (Set.toFinite S)).mpr ⟨e, he⟩
  have hcast : ((S \ {e}).ncard : ℝ) + 1 = (S.ncard : ℝ) := by exact_mod_cast hcard
  linarith

private lemma edist_le_one_of_mem_twoColoredFourCycle {V K : Type*} {G : SimpleGraph V}
    {φ : G.EdgeLabeling K} {e : G.edgeSet} {C : Set (Sym2 V)}
    (hC : C ∈ twoColoredFourCyclesContaining G φ e) {e' : Sym2 V} (he' : e' ∈ C)
    {w : V} (hw : w ∈ e') : ∃ x ∈ (e : Sym2 V), G.edist x w ≤ 1 := by
  obtain ⟨hC_cyc, hC_mem⟩ := mem_twoColoredFourCyclesContaining_iff.mp hC
  obtain ⟨e_val, he⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := by simpa using he
    rcases hC_cyc.exists_rooted_of_mem huv hC_mem with
      ⟨z, t, -, -, -, -, -, -, hvz, -, htu, rfl, -, -, -⟩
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

private lemma edgeEdist_le_one_of_mem_twoColoredFourCycle {V K : Type*} {G : SimpleGraph V}
    {φ : G.EdgeLabeling K} {e : G.edgeSet} {C : Set (Sym2 V)}
    (hC : C ∈ twoColoredFourCyclesContaining G φ e) {f : Sym2 V} (hf : f ∈ C) :
    edgeEdist G (e : Sym2 V) f ≤ 1 := by
  induction f using Sym2.ind with
  | _ a b =>
    obtain ⟨x, hx, hxa⟩ := edist_le_one_of_mem_twoColoredFourCycle hC hf (Sym2.mem_mk_left a b)
    exact (edgeEdist_le_iff G).mpr ⟨x, hx, a, Sym2.mem_mk_left a b, hxa⟩

private lemma ncard_allowedCyclesContaining_opposite_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} {d : ℕ} {h : G.EdgeLabeling (Fin d)} {ρ : Equiv.Perm (Fin d)}
    {L : G.edgeSet → Finset (Fin d)} (hprop : G.IsProperEdgeColoring (h.compRight ρ))
    {e f : G.edgeSet} (hf_ne : (f : Sym2 V) ≠ (e : Sym2 V)) (hf_col : h f = h e) :
    ({C ∈ allowedCyclesContaining G L (h.compRight ρ) e | (f : Sym2 V) ∈ C}).ncard ≤ 2 := by
  classical
  let h' := h.compRight ρ
  obtain ⟨e_val, he⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := by simpa using he
    let e₀ : G.edgeSet := ⟨s(u, v), huv⟩
    change ({C ∈ allowedCyclesContaining G L h' e₀ | (f : Sym2 V) ∈ C}).ncard ≤ 2
    have hcol' : h' f = h' e₀ := congrArg ρ hf_col
    have hprop_z : ∀ C ∈ allowedCyclesContaining G L h' e₀, (f : Sym2 V) ∈ C →
        ∃ z : V, z ∈ (f : Sym2 V) ∧ z ≠ u ∧ s(v, z) ∈ C := by
      intro C hC hfC
      have hC_two := mem_twoColoredFourCyclesContaining_iff.mp
        (allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e₀ hC)
      rcases hC_two.1.exists_rooted_of_mem huv hC_two.2 with
        ⟨z, t, -, huz, -, -, -, -, hvz, _, htu, rfl, -, hc2, hne⟩
      rcases hfC with hEq | hEq | hEq | hEq
      · exact False.elim (hf_ne hEq)
      · exfalso; apply hne
        have hEqf : f = ⟨s(v, z), hvz⟩ := Subtype.ext hEq
        rw [EdgeLabeling.get_eq h' u v huv, EdgeLabeling.get_eq h' v z hvz, ← hEqf]
        exact hcol'.symm
      · exact ⟨z, hEq ▸ Sym2.mem_mk_left _ _, huz.symm, Or.inr (Or.inl rfl)⟩
      · exfalso; apply hne
        have hEqf : f = ⟨s(t, u), htu⟩ := Subtype.ext hEq
        rw [EdgeLabeling.get_eq h' u v huv, hc2, EdgeLabeling.get_eq h' t u htu, ← hEqf]
        exact hcol'.symm
    let pickZ : Set (Sym2 V) → V := fun C ↦
      if hCS : C ∈ allowedCyclesContaining G L h' e₀ ∧ (f : Sym2 V) ∈ C then
        Classical.choose (hprop_z C hCS.1 hCS.2)
      else u
    have hmaps : ∀ C ∈ ({C ∈ allowedCyclesContaining G L h' e₀ | (f : Sym2 V) ∈ C}),
        pickZ C ∈ {w : V | w ∈ (f : Sym2 V)} := by
      intro C hCS
      simp only [Set.mem_ofPred_eq] at hCS
      dsimp [pickZ]; split_ifs
      exact (Classical.choose_spec (hprop_z C hCS.1 hCS.2)).1
    have hinj : Set.InjOn pickZ
        {C ∈ allowedCyclesContaining G L h' e₀ | (f : Sym2 V) ∈ C} := by
      intro C₁ hC₁ C₂ hC₂ hEqZ
      simp only [Set.mem_ofPred_eq] at hC₁ hC₂
      dsimp [pickZ] at hEqZ
      split_ifs at hEqZ
      set z₁ := Classical.choose (hprop_z C₁ hC₁.1 hC₁.2)
      have hz₁ := Classical.choose_spec (hprop_z C₁ hC₁.1 hC₁.2)
      have hz₂ := Classical.choose_spec (hprop_z C₂ hC₂.1 hC₂.2)
      have hC₁_two :=
        allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e₀ hC₁.1
      have hC₂_two :=
        allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e₀ hC₂.1
      have hne_edge : s(v, z₁) ≠ (e₀ : Sym2 V) := by
        intro heq
        have hmem : u ∈ s(v, z₁) := heq ▸ Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp hmem with hvu | hzu
        · exact huv.ne hvu
        · exact hz₁.2.1 hzu.symm
      exact eq_of_mem_twoColoredFourCyclesContaining_of_incident hprop hne_edge
        (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) hC₁_two hC₂_two hz₁.2.2
        (hEqZ ▸ hz₂.2.2)
    refine (Set.ncard_le_ncard_of_injOn pickZ hmaps hinj (Set.toFinite _)).trans ?_
    obtain ⟨f_val, _⟩ := f
    induction f_val using Sym2.ind with
    | _ a b =>
      rw [show {w : V | w ∈ s(a, b)} = ({a, b} : Set V) by ext w; simp [Sym2.mem_iff]]
      exact (Set.ncard_insert_le a {b}).trans (by simp)

private lemma ncard_allowedCyclesContaining_ne_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} {d : ℕ} {h : G.EdgeLabeling (Fin d)} {ρ : Equiv.Perm (Fin d)}
    {L : G.edgeSet → Finset (Fin d)} (hprop : G.IsProperEdgeColoring (h.compRight ρ))
    {e f : G.edgeSet} (hf_ne : (f : Sym2 V) ≠ (e : Sym2 V)) :
    ({C ∈ allowedCyclesContaining G L (h.compRight ρ) e | (f : Sym2 V) ∈ C}).ncard ≤ 2 := by
  classical
  let h' := h.compRight ρ
  let S := {C ∈ allowedCyclesContaining G L h' e | (f : Sym2 V) ∈ C}
  by_cases hadj : ∃ w : V, w ∈ (e : Sym2 V) ∧ w ∈ (f : Sym2 V)
  · obtain ⟨w, hwe, hwf⟩ := hadj
    have hsub : S.Subsingleton := by
      intro C₁ hC₁ C₂ hC₂
      exact eq_of_mem_twoColoredFourCyclesContaining_of_incident hprop hf_ne hwe hwf
        (allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e hC₁.1)
        (allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e hC₂.1)
        hC₁.2 hC₂.2
    rcases hsub.eq_empty_or_singleton with hEq | ⟨C₀, hEq⟩
    · change S.ncard ≤ 2; rw [hEq, Set.ncard_empty]; exact Nat.zero_le 2
    · change S.ncard ≤ 2; rw [hEq, Set.ncard_singleton]; norm_num
  · by_cases hne_empty : S.Nonempty
    · obtain ⟨C₀, hC₀_allow, hfC₀⟩ := hne_empty
      have hcol : h f = h e := by
        obtain ⟨e_val, he⟩ := e
        induction e_val using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := by simpa using he
          have hC₀_two := mem_twoColoredFourCyclesContaining_iff.mp
            (allowedCyclesContaining_subset_twoColoredFourCyclesContaining
              G L h' ⟨s(u, v), huv⟩ hC₀_allow)
          rcases hC₀_two.1.exists_rooted_of_mem huv hC₀_two.2 with
            ⟨z, t, -, -, -, -, -, -, _, hzt, _, rfl, hc1, _, -⟩
          rcases hfC₀ with hEq | hEq | hEq | hEq
          · exact False.elim (hf_ne hEq)
          · exact False.elim (hadj ⟨v, Sym2.mem_mk_right _ _, hEq ▸ Sym2.mem_mk_left _ _⟩)
          · apply ρ.injective
            change h' f = h' ⟨s(u, v), huv⟩
            have hfeq : f = ⟨s(z, t), hzt⟩ := Subtype.ext hEq
            rw [hfeq, ← EdgeLabeling.get_eq h' z t hzt, ← EdgeLabeling.get_eq h' u v huv, hc1]
          · exact False.elim (hadj ⟨u, Sym2.mem_mk_left _ _, hEq ▸ Sym2.mem_mk_right _ _⟩)
      exact ncard_allowedCyclesContaining_opposite_le_two hprop hf_ne hcol
    · change S.ncard ≤ 2
      rw [Set.not_nonempty_iff_eq_empty.mp hne_empty, Set.ncard_empty]
      exact Nat.zero_le 2

private noncomputable def allowedFree {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (L : G.edgeSet → Finset (Fin d)) (h' : G.EdgeLabeling (Fin d))
    (hprop : G.IsProperEdgeColoring h') (e : G.edgeSet) : Finset (Set (Sym2 V)) := by
  classical
  exact ((finite_twoColoredFourCyclesContaining hprop e).subset
    (allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e)).toFinset.filter
    fun C ↦ ∀ f : G.edgeSet, (f : Sym2 V) ∈ C → (f : Sym2 V) ≠ (e : Sym2 V) →
      ¬ IsConflictEdge L h' f

private lemma mem_allowedFree_iff {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {L : G.edgeSet → Finset (Fin d)} {h' : G.EdgeLabeling (Fin d)}
    {hprop : G.IsProperEdgeColoring h'} {e : G.edgeSet} {C : Set (Sym2 V)} :
    C ∈ allowedFree L h' hprop e ↔
      C ∈ allowedCyclesContaining G L h' e ∧
        ∀ f : G.edgeSet, (f : Sym2 V) ∈ C → (f : Sym2 V) ≠ (e : Sym2 V) →
          ¬ IsConflictEdge L h' f := by
  simp only [allowedFree, Finset.mem_filter, Set.Finite.mem_toFinset]

private lemma card_allowedFree_gt {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {d s : ℕ} {h : G.EdgeLabeling (Fin d)} (hG : IsStandardColoring G d s h)
    {ρ : Equiv.Perm (Fin d)} {γ τ : ℝ} {L : G.edgeSet → Finset (Fin d)}
    (hprop : G.IsProperEdgeColoring (h.compRight ρ))
    (hcond : SatisfiesPermutedConditions G s h γ τ L (h.compRight ρ))
    (h236 : 236 < (1 - τ - 4 * γ) * s)
    {e : G.edgeSet} (he_conf : IsConflictEdge L (h.compRight ρ) e) :
    (1 - τ - 4 * γ) * s < ((allowedFree L (h.compRight ρ) hprop e).card : ℝ) ∧
      240 ≤ (allowedFree L (h.compRight ρ) hprop e).card := by
  classical
  cases nonempty_fintype V
  let h' := h.compRight ρ
  rcases isStandardColoring_iff.mp hG with ⟨hreg, _, hprop_h, _⟩
  have hcond' := satisfiesPermutedConditions_iff.mp hcond
  let total := allowedCyclesContaining G L h' e
  have htotal_fin : total.Finite :=
    (finite_twoColoredFourCyclesContaining hprop e).subset
      (allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e)
  let bad := {C ∈ total | ∃ f : G.edgeSet, (f : Sym2 V) ∈ C ∧ (f : Sym2 V) ≠ (e : Sym2 V) ∧
    IsConflictEdge L h' f}
  have hinc_bound : ∀ w : V, w ∈ (e : Sym2 V) →
      (({C ∈ total | ∃ f : G.edgeSet, (f : Sym2 V) ∈ C ∧ (f : Sym2 V) ≠ (e : Sym2 V) ∧
        w ∈ (f : Sym2 V) ∧ IsConflictEdge L h' f}).ncard : ℝ) ≤ γ * s - 1 := by
    intro w hwe
    let B_w := {C ∈ total | ∃ f : G.edgeSet, (f : Sym2 V) ∈ C ∧ (f : Sym2 V) ≠ (e : Sym2 V) ∧
      w ∈ (f : Sym2 V) ∧ IsConflictEdge L h' f}
    let S_w := {f : G.edgeSet | w ∈ (f : Sym2 V) ∧ IsConflictEdge L h' f} \ {e}
    have hex_w : ∀ C ∈ B_w, ∃ f : G.edgeSet, f ∈ S_w ∧ (f : Sym2 V) ∈ C := by
      rintro C ⟨_, f, hfC, hne, hwf, hfconf⟩
      exact ⟨f, ⟨⟨hwf, hfconf⟩, fun hEq ↦ hne (congrArg Subtype.val hEq)⟩, hfC⟩
    have hcard_le : B_w.ncard ≤ S_w.ncard := by
      rcases isEmpty_or_nonempty G.edgeSet with hemp | _
      · have hB0 : B_w = ∅ := Set.eq_empty_of_forall_notMem fun C hC ↦
          let ⟨f, _⟩ := hex_w C hC; hemp.false f
        simp [hB0]
      · let fOf : Set (Sym2 V) → G.edgeSet := fun C ↦
          if hC : C ∈ B_w then Classical.choose (hex_w C hC) else Classical.arbitrary G.edgeSet
        refine Set.ncard_le_ncard_of_injOn fOf (fun C hC ↦ ?_) (fun C₁ hC₁ C₂ hC₂ hEq ↦ ?_)
          (Set.toFinite _)
        · dsimp [fOf]; split_ifs
          exact (Classical.choose_spec (hex_w C hC)).1
        · dsimp [fOf] at hEq; split_ifs at hEq
          set f₁ := Classical.choose (hex_w C₁ hC₁)
          have hf₁ := Classical.choose_spec (hex_w C₁ hC₁)
          have hf₂ := Classical.choose_spec (hex_w C₂ hC₂)
          have hf₁_ne : (f₁ : Sym2 V) ≠ (e : Sym2 V) := fun hE ↦ hf₁.1.2 (Subtype.ext hE)
          exact eq_of_mem_twoColoredFourCyclesContaining_of_incident hprop hf₁_ne hwe
            hf₁.1.1.1
            (allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e hC₁.1)
            (allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e hC₂.1)
            hf₁.2 (hEq ▸ hf₂.2)
    have hSw_le : (S_w.ncard : ℝ) ≤ γ * s - 1 :=
      ncard_sdiff_singleton_le (hcond'.2.2.1 w) ⟨hwe, he_conf⟩
    exact (Nat.cast_le.mpr hcard_le).trans hSw_le
  let B_opp := {C ∈ total | ∃ f : G.edgeSet, (f : Sym2 V) ∈ C ∧ (f : Sym2 V) ≠ (e : Sym2 V) ∧
    h f = h e ∧ (f : Sym2 V) ∈ (edgeNeighborhood G 6 e).edgeSet ∧ IsConflictEdge L h' f}
  have hBopp_le : (B_opp.ncard : ℝ) ≤ 2 * (γ * s - 1) := by
    let S := {f : G.edgeSet |
      (f : Sym2 V) ∈ standardMatching h (h e) ∩ (edgeNeighborhood G 6 e).edgeSet ∧
        IsConflictEdge L h' f}
    let F : Finset G.edgeSet := Finset.univ.filter fun f ↦ f ∈ S \ {e}
    have hF_coe : (F : Set G.edgeSet) = S \ {e} := by ext f; simp [F]
    let totalFin := htotal_fin.toFinset
    let fiber : G.edgeSet → Finset (Set (Sym2 V)) := fun f ↦
      totalFin.filter fun C ↦ (f : Sym2 V) ∈ C
    have hBsub : B_opp ⊆ (F.biUnion fiber : Set (Set (Sym2 V))) := by
      rintro C ⟨hC, f, hfC, hne, hcol, hfW6, hfconf⟩
      have hfF : f ∈ F := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ⟨⟨(mem_standardMatching_iff).mpr ⟨f.2, hcol⟩, hfW6⟩,
          hfconf⟩, fun hEq ↦ hne (congrArg Subtype.val hEq)⟩
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨f, hfF, Finset.mem_filter.mpr ⟨htotal_fin.mem_toFinset.mpr hC, hfC⟩⟩)
    have hcard_B : B_opp.ncard ≤ 2 * F.card := by
      have h1 : B_opp.ncard ≤ (F.biUnion fiber).card :=
        (Set.ncard_le_ncard hBsub (Set.toFinite _)).trans_eq (Set.ncard_coe_finset _)
      have h2 : (F.biUnion fiber).card ≤ ∑ f ∈ F, (fiber f).card := Finset.card_biUnion_le
      have h3 : ∑ f ∈ F, (fiber f).card ≤ ∑ _f ∈ F, 2 := by
        refine Finset.sum_le_sum fun f hf ↦ ?_
        have hfm := (Finset.mem_filter.mp hf).2
        have hne : (f : Sym2 V) ≠ (e : Sym2 V) := fun hEq ↦ hfm.2 (Subtype.ext hEq)
        have hcol : h f = h e := (mem_standardMatching_iff.mp hfm.1.1.1).2
        have hcoe : (fiber f : Set (Set (Sym2 V))) = {C ∈ total | (f : Sym2 V) ∈ C} := by
          ext C; simp only [fiber, totalFin, Finset.mem_coe, Finset.mem_filter,
            htotal_fin.mem_toFinset, Set.mem_ofPred_eq]
        rw [← Set.ncard_coe_finset (fiber f), hcoe]
        exact ncard_allowedCyclesContaining_opposite_le_two hprop hne hcol
      exact h1.trans (h2.trans (h3.trans_eq (by simp [mul_comm])))
    have he_in : e ∈ S :=
      ⟨⟨(mem_standardMatching_iff).mpr ⟨e.2, rfl⟩,
        self_mem_edgeSet_edgeNeighborhood G 6 e⟩, he_conf⟩
    have hM : IsStandardMatching h (standardMatching h (h e)) :=
      (isStandardMatching_iff_exists_eq hreg hprop_h).mpr ⟨h e, rfl⟩
    have hF_bound : (F.card : ℝ) ≤ γ * s - 1 := by
      rw [← Set.ncard_coe_finset F, hF_coe]
      exact ncard_sdiff_singleton_le (hcond'.2.1 e (standardMatching h (h e)) hM) he_in
    have hcast : (B_opp.ncard : ℝ) ≤ 2 * (F.card : ℝ) := by exact_mod_cast hcard_B
    linarith
  have hbad_le : (bad.ncard : ℝ) ≤ 4 * γ * s - 4 := by
    obtain ⟨e_val, he⟩ := e
    induction e_val using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := by simpa using he
      let B_v := {C ∈ total | ∃ f : G.edgeSet, (f : Sym2 V) ∈ C ∧ (f : Sym2 V) ≠ s(u, v) ∧
        v ∈ (f : Sym2 V) ∧ IsConflictEdge L h' f}
      let B_u := {C ∈ total | ∃ f : G.edgeSet, (f : Sym2 V) ∈ C ∧ (f : Sym2 V) ≠ s(u, v) ∧
        u ∈ (f : Sym2 V) ∧ IsConflictEdge L h' f}
      have hsub_bad : bad ⊆ B_v ∪ (B_u ∪ B_opp) := by
        rintro C ⟨hC, f, hfC, hf_ne, hf_conf⟩
        have hC_two := mem_twoColoredFourCyclesContaining_iff.mp
          (allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' ⟨s(u, v), huv⟩ hC)
        rcases hC_two.1.exists_rooted_of_mem huv hC_two.2 with
          ⟨z, t, -, -, -, -, -, -, hvz, hzt, htu, rfl, hc1, -, -⟩
        rcases hfC with hEq | hEq | hEq | hEq
        · exact False.elim (hf_ne hEq)
        · exact Or.inl ⟨hC, f, Or.inr (Or.inl hEq), hf_ne,
            hEq ▸ Sym2.mem_mk_left _ _, hf_conf⟩
        · have hcol_f : h f = h ⟨s(u, v), huv⟩ := by
            apply ρ.injective
            change h' f = h' ⟨s(u, v), huv⟩
            have hfeq : f = ⟨s(z, t), hzt⟩ := Subtype.ext hEq
            rw [hfeq, ← EdgeLabeling.get_eq h' z t hzt, ← EdgeLabeling.get_eq h' u v huv, hc1]
          have hW6_f : (f : Sym2 V) ∈ (edgeNeighborhood G 6 ⟨s(u, v), huv⟩).edgeSet := by
            refine (mem_edgeSet_edgeNeighborhood_iff G).mpr ⟨f.2, ?_⟩
            have hed1 : G.edist u t ≤ 1 := (SimpleGraph.edist_eq_one_iff_adj.mpr htu.symm).le
            have hed : edgeEdist G s(u, v) (f : Sym2 V) ≤ 1 :=
              (edgeEdist_le_iff G).mpr ⟨u, Sym2.mem_mk_left _ _, t,
                hEq ▸ Sym2.mem_mk_right _ _, hed1⟩
            exact hed.trans (by decide)
          exact Or.inr (Or.inr ⟨hC, f, Or.inr (Or.inr (Or.inl hEq)), hf_ne,
            hcol_f, hW6_f, hf_conf⟩)
        · exact Or.inr (Or.inl ⟨hC, f, Or.inr (Or.inr (Or.inr hEq)), hf_ne,
            hEq ▸ Sym2.mem_mk_right _ _, hf_conf⟩)
      have hcard_un : bad.ncard ≤ B_v.ncard + (B_u.ncard + B_opp.ncard) :=
        (Set.ncard_le_ncard hsub_bad (Set.toFinite _)).trans
          ((Set.ncard_union_le B_v (B_u ∪ B_opp)).trans
            (Nat.add_le_add_left (Set.ncard_union_le B_u B_opp) _))
      have hcast : (bad.ncard : ℝ) ≤
          (B_v.ncard : ℝ) + ((B_u.ncard : ℝ) + (B_opp.ncard : ℝ)) := by
        exact_mod_cast hcard_un
      have hBv_le := hinc_bound v (Sym2.mem_mk_right u v)
      have hBu_le := hinc_bound u (Sym2.mem_mk_left u v)
      linarith
  have hsub_total : total ⊆ (allowedFree L h' hprop e : Set (Set (Sym2 V))) ∪ bad := by
    intro C hC
    by_cases hf : ∀ f : G.edgeSet, (f : Sym2 V) ∈ C → (f : Sym2 V) ≠ (e : Sym2 V) →
        ¬ IsConflictEdge L h' f
    · exact Or.inl (Finset.mem_coe.mpr (mem_allowedFree_iff.mpr ⟨hC, hf⟩))
    · push Not at hf
      exact Or.inr ⟨hC, hf⟩
  have htot_le : total.ncard ≤ (allowedFree L h' hprop e).card + bad.ncard := by
    have h1 := Set.ncard_le_ncard hsub_total (Set.toFinite _)
    have h2 := Set.ncard_union_le (allowedFree L h' hprop e : Set (Set (Sym2 V))) bad
    rw [Set.ncard_coe_finset] at h2
    exact h1.trans h2
  have htot_real :
      (total.ncard : ℝ) ≤ ((allowedFree L h' hprop e).card : ℝ) + (bad.ncard : ℝ) := by
    exact_mod_cast htot_le
  have hgt3 : (1 - τ - 4 * γ) * s + 3 < ((allowedFree L h' hprop e).card : ℝ) := by
    have hc := hcond'.2.2.2 e
    change (1 - τ) * (s : ℝ) - 1 < (total.ncard : ℝ) at hc
    linarith
  refine ⟨by linarith, ?_⟩
  by_contra! hlt
  have hle_239 : ((allowedFree L h' hprop e).card : ℝ) ≤ 239 := by
    exact_mod_cast (Nat.lt_succ_iff.mp (by omega : (allowedFree L h' hprop e).card < 240))
  linarith

private lemma card_filter_not_disjoint_le_eight {V : Type*} [Finite V] {G : SimpleGraph V}
    {d : ℕ} {h : G.EdgeLabeling (Fin d)} {ρ : Equiv.Perm (Fin d)}
    {L : G.edgeSet → Finset (Fin d)} (hprop : G.IsProperEdgeColoring (h.compRight ρ))
    {e₁ e₂ : G.edgeSet} (hne : (e₂ : Sym2 V) ≠ (e₁ : Sym2 V))
    (he₂_conf : IsConflictEdge L (h.compRight ρ) e₂)
    {C₁ : Set (Sym2 V)} (hC₁ : C₁ ∈ allowedFree L (h.compRight ρ) hprop e₁) :
    ({C₂ : Set (Sym2 V) |
      C₂ ∈ allowedFree L (h.compRight ρ) hprop e₂ ∧ ¬ Disjoint C₁ C₂}).ncard ≤ 8 := by
  classical
  let h' := h.compRight ρ
  have hcoe : (({C₂ ∈ allowedFree L h' hprop e₂ | ¬ Disjoint C₁ C₂} : Finset (Set (Sym2 V))) :
      Set (Set (Sym2 V))) =
      {C₂ : Set (Sym2 V) | C₂ ∈ allowedFree L h' hprop e₂ ∧ ¬ Disjoint C₁ C₂} := by
    ext C₂; simp
  rw [← hcoe, Set.ncard_coe_finset]
  have hC₁_mem := (mem_allowedFree_iff.mp hC₁).1
  have hC₁_free := (mem_allowedFree_iff.mp hC₁).2
  have hC₁_cyc : IsTwoColoredFourCycle G h' C₁ :=
    (isAllowedCycle_iff.mp (mem_allowedCyclesContaining_iff.mp hC₁_mem).1).1
  let E₁ : Finset (Sym2 V) := hC₁_cyc.finite.toFinset
  have hE₁_card : E₁.card = 4 := by
    rw [← Set.ncard_coe_finset E₁]
    simp [E₁, hC₁_cyc.ncard_eq_four]
  let fib : Sym2 V → Finset (Set (Sym2 V)) := fun f_val ↦
    if hf : f_val ∈ G.edgeSet ∧ f_val ≠ (e₂ : Sym2 V) then
      (allowedFree L h' hprop e₂).filter fun C₂ ↦ f_val ∈ C₂
    else ∅
  have hsub : (allowedFree L h' hprop e₂).filter (fun C₂ ↦ ¬ Disjoint C₁ C₂) ⊆
      E₁.biUnion fib := by
    intro C₂ hC₂
    rw [Finset.mem_filter] at hC₂
    obtain ⟨f_val, hfC₁, hfC₂⟩ := Set.not_disjoint_iff.mp hC₂.2
    have hf_edge : f_val ∈ G.edgeSet := hC₁_cyc.subset_edgeSet hfC₁
    have hf_ne : f_val ≠ (e₂ : Sym2 V) := by
      intro hEq
      have he₂C₁ : (e₂ : Sym2 V) ∈ C₁ := hEq ▸ hfC₁
      exact hC₁_free e₂ he₂C₁ hne he₂_conf
    rw [Finset.mem_biUnion]
    refine ⟨f_val, hC₁_cyc.finite.mem_toFinset.mpr hfC₁, ?_⟩
    dsimp [fib]
    split_ifs with hif
    · exact Finset.mem_filter.mpr ⟨hC₂.1, hfC₂⟩
    · exact False.elim (hif ⟨hf_edge, hf_ne⟩)
  have hfib_le : ∀ f_val ∈ E₁, (fib f_val).card ≤ 2 := by
    intro f_val _
    dsimp [fib]
    split_ifs with hf
    · have hsub_set : (((allowedFree L h' hprop e₂).filter fun C₂ ↦ f_val ∈ C₂ :
          Finset (Set (Sym2 V))) : Set (Set (Sym2 V))) ⊆
          {C ∈ allowedCyclesContaining G L h' e₂ | f_val ∈ C} := by
        intro C hC
        rw [Finset.mem_coe, Finset.mem_filter] at hC
        exact ⟨(mem_allowedFree_iff.mp hC.1).1, hC.2⟩
      have hnc : ((allowedFree L h' hprop e₂).filter fun C₂ ↦ f_val ∈ C₂).card ≤
          ({C ∈ allowedCyclesContaining G L h' e₂ | f_val ∈ C}).ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub_set (Set.toFinite _)
      exact hnc.trans (ncard_allowedCyclesContaining_ne_le_two hprop (f := ⟨f_val, hf.1⟩) hf.2)
    · exact Nat.zero_le 2
  calc
    ((allowedFree L h' hprop e₂).filter fun C₂ ↦ ¬ Disjoint C₁ C₂).card
      ≤ (E₁.biUnion fib).card := Finset.card_le_card hsub
    _ ≤ ∑ f_val ∈ E₁, (fib f_val).card := Finset.card_biUnion_le
    _ ≤ ∑ _f_val ∈ E₁, 2 := Finset.sum_le_sum hfib_le
    _ = 8 := by simp [hE₁_card]

private lemma sum_filter_not_disjoint_le {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {d s : ℕ} {h : G.EdgeLabeling (Fin d)} {ρ : Equiv.Perm (Fin d)}
    {γ τ : ℝ} {L : G.edgeSet → Finset (Fin d)}
    (hG_reg : G.IsRegularOfDegree d) (hprop_h : G.IsProperEdgeColoring h)
    (hprop : G.IsProperEdgeColoring (h.compRight ρ))
    (hcond : SatisfiesPermutedConditions G s h γ τ L (h.compRight ρ))
    {N : ℕ} (eEquiv : Fin N ≃ {e : G.edgeSet // IsConflictEdge L (h.compRight ρ) e})
    {i : Fin N} {C₁ : Set (Sym2 V)}
    (hC₁ : C₁ ∈ allowedFree L (h.compRight ρ) hprop (eEquiv i).1) :
    ((∑ j ∈ Finset.univ.erase i,
      ({C₂ : Set (Sym2 V) |
        C₂ ∈ allowedFree L (h.compRight ρ) hprop (eEquiv j).1 ∧
          ¬ Disjoint C₁ C₂}).ncard : ℕ) : ℝ) ≤ 16 * γ * s := by
  classical
  cases nonempty_fintype V
  let h' := h.compRight ρ
  have hcond' := satisfiesPermutedConditions_iff.mp hcond
  let e₁ := (eEquiv i).1
  have hC₁_mem := (mem_allowedFree_iff.mp hC₁).1
  have hC₁_free := (mem_allowedFree_iff.mp hC₁).2
  have hC₁_two := mem_twoColoredFourCyclesContaining_iff.mp
    (allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e₁ hC₁_mem)
  have hC₁_cyc : IsTwoColoredFourCycle G h' C₁ := hC₁_two.1
  let B : Finset (Fin N × Set (Sym2 V)) := (Finset.univ.erase i).biUnion fun j ↦
    ((allowedFree L h' hprop (eEquiv j).1).filter fun C₂ ↦ ¬ Disjoint C₁ C₂).map
      ⟨fun C₂ ↦ (j, C₂), fun _ _ hEq ↦ (Prod.mk.inj hEq).2⟩
  have hB_card : B.card = ∑ j ∈ Finset.univ.erase i,
      ((allowedFree L h' hprop (eEquiv j).1).filter fun C₂ ↦ ¬ Disjoint C₁ C₂).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.card_map _
    · intro j₁ _ j₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨k, C₂⟩ hk₁ hk₂
      simp only [Finset.mem_map] at hk₁ hk₂
      rcases hk₁ with ⟨_, _, hEq₁⟩
      rcases hk₂ with ⟨_, _, hEq₂⟩
      exact hne ((Prod.mk.inj hEq₁).1.trans (Prod.mk.inj hEq₂).1.symm)
  rcases isTwoColoredFourCycle_iff.mp hC₁_cyc with
    ⟨u, v, z, t, -, -, -, -, -, -, -, -, -, -, hC₁_eq, -, -, -⟩
  let V₁ : Finset V := {u, v, z, t}
  have hV₁_card : V₁.card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
  let E₁ : Finset G.edgeSet := Finset.univ.filter fun f ↦ (f : Sym2 V) ∈ C₁
  have hE₁_card : E₁.card ≤ 4 := by
    have hle : (E₁ : Set G.edgeSet).ncard ≤ C₁.ncard := by
      refine Set.ncard_le_ncard_of_injOn Subtype.val (fun f hf ↦ ?_)
        (fun _ _ _ _ hEq ↦ Subtype.ext hEq) hC₁_cyc.finite
      rw [Finset.mem_coe, Finset.mem_filter] at hf
      exact hf.2
    rw [← Set.ncard_coe_finset E₁]
    exact hle.trans_eq hC₁_cyc.ncard_eq_four
  let J_w : V → Finset (Fin N) := fun w ↦
    Finset.univ.filter fun j ↦ w ∈ ((eEquiv j).1 : Sym2 V)
  let F_adj : V → Fin N → Finset (Set (Sym2 V)) := fun w j ↦
    (allowedFree L h' hprop (eEquiv j).1).filter fun C₂ ↦
      ∃ f_val ∈ C₁, f_val ∈ C₂ ∧ f_val ≠ ((eEquiv j).1 : Sym2 V) ∧ w ∈ f_val
  let B_adj : Finset (Fin N × Set (Sym2 V)) :=
    V₁.biUnion fun w ↦ (J_w w).biUnion fun j ↦
      (F_adj w j).map ⟨fun C₂ ↦ (j, C₂), fun _ _ hEq ↦ (Prod.mk.inj hEq).2⟩
  let J_opp : G.edgeSet → Finset (Fin N) := fun f ↦
    Finset.univ.filter fun j ↦ h (eEquiv j).1 = h f ∧
      ((eEquiv j).1 : Sym2 V) ∈ (edgeNeighborhood G 6 e₁).edgeSet
  let F_opp : G.edgeSet → Fin N → Finset (Set (Sym2 V)) := fun f j ↦
    (allowedFree L h' hprop (eEquiv j).1).filter fun C₂ ↦
      (f : Sym2 V) ∈ C₂ ∧ (f : Sym2 V) ≠ ((eEquiv j).1 : Sym2 V)
  let B_opp : Finset (Fin N × Set (Sym2 V)) :=
    E₁.biUnion fun f ↦ (J_opp f).biUnion fun j ↦
      (F_opp f j).map ⟨fun C₂ ↦ (j, C₂), fun _ _ hEq ↦ (Prod.mk.inj hEq).2⟩
  have hB_sub : B ⊆ B_adj ∪ B_opp := by
    intro p hp
    simp only [B, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_map, Finset.mem_filter] at hp
    rcases hp with ⟨j, hj_ne, C₂, ⟨hC₂_free, hnd⟩, rfl⟩
    obtain ⟨f_val, hfC₁, hfC₂⟩ := Set.not_disjoint_iff.mp hnd
    have hf_edge : f_val ∈ G.edgeSet := hC₁_cyc.subset_edgeSet hfC₁
    let f : G.edgeSet := ⟨f_val, hf_edge⟩
    have hf_ne_e₁ : ((eEquiv j).1 : Sym2 V) ≠ (e₁ : Sym2 V) := fun hEq ↦
      hj_ne (eEquiv.injective (Subtype.ext (Subtype.ext hEq)))
    have hf_ne_ej : f_val ≠ ((eEquiv j).1 : Sym2 V) := fun hEq ↦
      hC₁_free (eEquiv j).1 (hEq ▸ hfC₁) hf_ne_e₁ (eEquiv j).2
    by_cases hadj : ∃ w : V, w ∈ f_val ∧ w ∈ ((eEquiv j).1 : Sym2 V)
    · obtain ⟨w, hwf, hwej⟩ := hadj
      have hwV₁ : w ∈ V₁ := by
        rw [hC₁_eq] at hfC₁
        rcases hfC₁ with rfl | rfl | rfl | rfl <;>
          simp only [Sym2.mem_iff] at hwf <;> rcases hwf with rfl | rfl <;> simp [V₁]
      refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨w, hwV₁, ?_⟩)
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwej⟩, ?_⟩
      refine Finset.mem_map.mpr ⟨C₂, Finset.mem_filter.mpr
        ⟨hC₂_free, f_val, hfC₁, hfC₂, hf_ne_ej, hwf⟩, rfl⟩
    · have hC₂_mem_two :=
        allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' (eEquiv j).1
          (mem_allowedFree_iff.mp hC₂_free).1
      have hC₂_two := mem_twoColoredFourCyclesContaining_iff.mp hC₂_mem_two
      have hcol_eq : h (eEquiv j).1 = h f := by
        have hcol_aux : ∀ e₂ : G.edgeSet, (e₂ : Sym2 V) ∈ C₂ → f_val ≠ (e₂ : Sym2 V) →
            (¬ ∃ w : V, w ∈ f_val ∧ w ∈ (e₂ : Sym2 V)) →
            C₂ ∈ twoColoredFourCyclesContaining G h' e₂ → h e₂ = h f := by
          intro e₂ he₂C₂ hf_ne_e₂ hadj₂ hC₂_mem'
          have hC₂_two' := mem_twoColoredFourCyclesContaining_iff.mp hC₂_mem'
          obtain ⟨e₂_val, he₂⟩ := e₂
          induction e₂_val using Sym2.ind with
          | _ a b =>
            have hab : G.Adj a b := by simpa using he₂
            rcases hC₂_two'.1.exists_rooted_of_mem hab hC₂_two'.2 with
              ⟨z₂, t₂, -, -, -, -, -, -, _, hzt₂, _, rfl, hc1₂, _, -⟩
            rcases hfC₂ with hEq | hEq | hEq | hEq
            · exact False.elim (hf_ne_e₂ hEq)
            · exact False.elim
                (hadj₂ ⟨b, hEq ▸ Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩)
            · apply ρ.injective
              change h' ⟨s(a, b), hab⟩ = h' f
              have hfeq : f = ⟨s(z₂, t₂), hzt₂⟩ := Subtype.ext hEq
              rw [hfeq, ← EdgeLabeling.get_eq h' a b hab,
                ← EdgeLabeling.get_eq h' z₂ t₂ hzt₂, hc1₂]
            · exact False.elim
                (hadj₂ ⟨a, hEq ▸ Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩)
        exact hcol_aux (eEquiv j).1 hC₂_two.2 hf_ne_ej hadj hC₂_mem_two
      have hW6 : ((eEquiv j).1 : Sym2 V) ∈ (edgeNeighborhood G 6 e₁).edgeSet := by
        refine (mem_edgeSet_edgeNeighborhood_iff G).mpr ⟨(eEquiv j).1.2, ?_⟩
        have hed1 : edgeEdist G (e₁ : Sym2 V) f_val ≤ 1 :=
          edgeEdist_le_one_of_mem_twoColoredFourCycle
            (mem_twoColoredFourCyclesContaining_iff.mpr hC₁_two) hfC₁
        have hed2 : edgeEdist G f_val ((eEquiv j).1 : Sym2 V) ≤ 1 := by
          rw [edgeEdist_comm]
          exact edgeEdist_le_one_of_mem_twoColoredFourCycle hC₂_mem_two hfC₂
        have htri := edgeEdist_le_add_one_add G hf_edge (e₁ := (e₁ : Sym2 V))
          (e₃ := ((eEquiv j).1 : Sym2 V))
        calc
          edgeEdist G (e₁ : Sym2 V) ((eEquiv j).1 : Sym2 V)
            ≤ edgeEdist G (e₁ : Sym2 V) f_val + 1 + edgeEdist G f_val ((eEquiv j).1 : Sym2 V) :=
              htri
          _ ≤ 1 + 1 + 1 := add_le_add (add_le_add hed1 le_rfl) hed2
          _ ≤ 6 := by decide
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfC₁⟩, ?_⟩)
      refine Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol_eq, hW6⟩, ?_⟩
      exact Finset.mem_map.mpr ⟨C₂, Finset.mem_filter.mpr ⟨hC₂_free, hfC₂, hf_ne_ej⟩, rfl⟩
  have hF_adj_le : ∀ w ∈ V₁, ∀ j ∈ J_w w, (F_adj w j).card ≤ 2 := by
    intro w _ j hj
    have hwej : w ∈ ((eEquiv j).1 : Sym2 V) := (Finset.mem_filter.mp hj).2
    have hex_f : ∀ C₂ ∈ (F_adj w j : Set (Set (Sym2 V))),
        ∃ f : G.edgeSet, f ∈ {g : G.edgeSet | w ∈ (g : Sym2 V) ∧ (g : Sym2 V) ∈ C₁} ∧
          (f : Sym2 V) ∈ C₂ ∧ (f : Sym2 V) ≠ ((eEquiv j).1 : Sym2 V) := by
      intro C₂ hC₂
      rw [Finset.mem_coe, Finset.mem_filter] at hC₂
      rcases hC₂.2 with ⟨f_val, hfC₁, hfC₂, hfne, hwf⟩
      exact ⟨⟨f_val, hC₁_cyc.subset_edgeSet hfC₁⟩, ⟨hwf, hfC₁⟩, hfC₂, hfne⟩
    let fOf : Set (Sym2 V) → G.edgeSet := fun C₂ ↦
      if hC : C₂ ∈ (F_adj w j : Set (Set (Sym2 V))) then Classical.choose (hex_f C₂ hC)
      else (eEquiv j).1
    have hinj : Set.InjOn fOf (F_adj w j : Set (Set (Sym2 V))) := by
      intro C₂ hC₂ C₂' hC₂' hEq
      dsimp [fOf] at hEq; split_ifs at hEq
      set f₁ := Classical.choose (hex_f C₂ hC₂)
      have hf₁ := Classical.choose_spec (hex_f C₂ hC₂)
      have hf₂ := Classical.choose_spec (hex_f C₂' hC₂')
      have hC₂_mem := (mem_allowedFree_iff.mp (Finset.mem_filter.mp hC₂).1).1
      have hC₂'_mem := (mem_allowedFree_iff.mp (Finset.mem_filter.mp hC₂').1).1
      exact eq_of_mem_twoColoredFourCyclesContaining_of_incident hprop hf₁.2.2 hwej hf₁.1.1
        (allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' (eEquiv j).1
          hC₂_mem)
        (allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' (eEquiv j).1
          hC₂'_mem)
        hf₁.2.1 (by change (f₁ : Sym2 V) ∈ C₂'; rw [hEq]; exact hf₂.2.1)
    have hmaps : ∀ C₂ ∈ (F_adj w j : Set (Set (Sym2 V))),
        fOf C₂ ∈ {g : G.edgeSet | w ∈ (g : Sym2 V) ∧ (g : Sym2 V) ∈ C₁} := by
      intro C₂ hC₂
      dsimp [fOf]; split_ifs
      exact (Classical.choose_spec (hex_f C₂ hC₂)).1
    have hnc : (F_adj w j).card ≤
        ({g : G.edgeSet | w ∈ (g : Sym2 V) ∧ (g : Sym2 V) ∈ C₁}).ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard_of_injOn fOf hmaps hinj (Set.toFinite _)
    have hinc_two : ({g : G.edgeSet | w ∈ (g : Sym2 V) ∧ (g : Sym2 V) ∈ C₁}).ncard ≤ 2 := by
      let S_w := {g : G.edgeSet | w ∈ (g : Sym2 V) ∧ (g : Sym2 V) ∈ C₁}
      have hnot : ∀ {a b : V}, w ≠ a → w ≠ b → w ∉ s(a, b) := fun ha hb hm ↦
        (Sym2.mem_iff.mp hm).elim ha hb
      have hpair : ∀ p q : Sym2 V,
          (∀ g ∈ S_w, (g : Sym2 V) = p ∨ (g : Sym2 V) = q) → S_w.ncard ≤ 2 := by
        intro p q hg
        have hle := Set.ncard_le_ncard_of_injOn Subtype.val
          (fun g hgm ↦ by simpa using hg g hgm) (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
          (Set.toFinite ({p, q} : Set (Sym2 V)))
        exact hle.trans ((Set.ncard_insert_le p {q}).trans (by simp))
      rcases isTwoColoredFourCycle_iff.mp hC₁_cyc with
        ⟨a, b, c, d', hab, hac, had, hbc, hbd, hcd, -, -, -, -, hEqC₁, -, -, -⟩
      by_cases hwa : w = a
      · refine hpair s(a, b) s(d', a) fun g ⟨hwg, hgC⟩ ↦ ?_
        rw [hEqC₁] at hgC
        rcases hgC with h1 | h1 | h1 | h1
        · exact Or.inl h1
        · exact absurd (h1 ▸ hwg) (hnot (hwa.symm ▸ hab) (hwa.symm ▸ hac))
        · exact absurd (h1 ▸ hwg) (hnot (hwa.symm ▸ hac) (hwa.symm ▸ had))
        · exact Or.inr h1
      · by_cases hwb : w = b
        · refine hpair s(a, b) s(b, c) fun g ⟨hwg, hgC⟩ ↦ ?_
          rw [hEqC₁] at hgC
          rcases hgC with h1 | h1 | h1 | h1
          · exact Or.inl h1
          · exact Or.inr h1
          · exact absurd (h1 ▸ hwg) (hnot (hwb.symm ▸ hbc) (hwb.symm ▸ hbd))
          · exact absurd (h1 ▸ hwg) (hnot (hwb.symm ▸ hbd) (hwb.symm ▸ hab.symm))
        · by_cases hwc : w = c
          · refine hpair s(b, c) s(c, d') fun g ⟨hwg, hgC⟩ ↦ ?_
            rw [hEqC₁] at hgC
            rcases hgC with h1 | h1 | h1 | h1
            · exact absurd (h1 ▸ hwg) (hnot (hwc.symm ▸ hac.symm) (hwc.symm ▸ hbc.symm))
            · exact Or.inl h1
            · exact Or.inr h1
            · exact absurd (h1 ▸ hwg) (hnot (hwc.symm ▸ hcd) (hwc.symm ▸ hac.symm))
          · by_cases hwd : w = d'
            · refine hpair s(c, d') s(d', a) fun g ⟨hwg, hgC⟩ ↦ ?_
              rw [hEqC₁] at hgC
              rcases hgC with h1 | h1 | h1 | h1
              · exact absurd (h1 ▸ hwg) (hnot (hwd.symm ▸ had.symm) (hwd.symm ▸ hbd.symm))
              · exact absurd (h1 ▸ hwg) (hnot (hwd.symm ▸ hbd.symm) (hwd.symm ▸ hcd.symm))
              · exact Or.inl h1
              · exact Or.inr h1
            · have hemp : S_w = ∅ := Set.eq_empty_of_forall_notMem fun g ⟨hwg, hgC⟩ ↦ by
                rw [hEqC₁] at hgC
                rcases hgC with h1 | h1 | h1 | h1
                · exact hnot hwa hwb (h1 ▸ hwg)
                · exact hnot hwb hwc (h1 ▸ hwg)
                · exact hnot hwc hwd (h1 ▸ hwg)
                · exact hnot hwd hwa (h1 ▸ hwg)
              change S_w.ncard ≤ 2
              rw [hemp, Set.ncard_empty]; exact Nat.zero_le 2
    exact hnc.trans hinc_two
  have hJw_le : ∀ w : V, ((J_w w).card : ℝ) ≤ γ * s := by
    intro w
    have hcard : (J_w w).card ≤
        ({e : G.edgeSet | w ∈ (e : Sym2 V) ∧ IsConflictEdge L h' e}).ncard := by
      rw [← Set.ncard_coe_finset (J_w w)]
      refine Set.ncard_le_ncard_of_injOn (fun j ↦ (eEquiv j).1) (fun j hj ↦ ?_)
        (fun j₁ _ j₂ _ hEq ↦ eEquiv.injective (Subtype.ext hEq)) (Set.toFinite _)
      rw [Finset.mem_coe, Finset.mem_filter] at hj
      exact ⟨hj.2, (eEquiv j).2⟩
    exact (Nat.cast_le.mpr hcard).trans (hcond'.2.2.1 w)
  have hBadj_le : (B_adj.card : ℝ) ≤ 8 * γ * s := by
    have hnat : B_adj.card ≤ ∑ w ∈ V₁, 2 * (J_w w).card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w hw ↦ ?_)
      refine Finset.card_biUnion_le.trans ?_
      calc
        ∑ j ∈ J_w w, ((F_adj w j).map _).card
          = ∑ j ∈ J_w w, (F_adj w j).card := by simp
        _ ≤ ∑ _j ∈ J_w w, 2 := Finset.sum_le_sum fun j hj ↦ hF_adj_le w hw j hj
        _ = 2 * (J_w w).card := by simp [mul_comm]
    have hcast : (B_adj.card : ℝ) ≤ ∑ w ∈ V₁, 2 * ((J_w w).card : ℝ) := by
      exact_mod_cast hnat
    have hsum_le : ∑ w ∈ V₁, 2 * ((J_w w).card : ℝ) ≤ ∑ _w ∈ V₁, 2 * (γ * s) :=
      Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hJw_le w) (by norm_num)
    have hV₁_real : (V₁.card : ℝ) ≤ 4 := by exact_mod_cast hV₁_card
    have hgs_nn : 0 ≤ γ * s := by
      have h0 : (0 : ℝ) ≤
          ({e : G.edgeSet | u ∈ (e : Sym2 V) ∧ IsConflictEdge L h' e}.ncard : ℝ) :=
        Nat.cast_nonneg _
      exact h0.trans (hcond'.2.2.1 u)
    calc
      (B_adj.card : ℝ) ≤ ∑ _w ∈ V₁, 2 * (γ * s) := hcast.trans hsum_le
      _ = (V₁.card : ℝ) * (2 * (γ * s)) := by simp
      _ ≤ 4 * (2 * (γ * s)) := mul_le_mul_of_nonneg_right hV₁_real (by positivity)
      _ = 8 * γ * s := by ring
  have hF_opp_le : ∀ f ∈ E₁, ∀ j ∈ J_opp f, (F_opp f j).card ≤ 2 := by
    intro f _ j hj
    have hcol : h f = h (eEquiv j).1 := (Finset.mem_filter.mp hj).2.1.symm
    by_cases hne_empty : (F_opp f j).Nonempty
    · obtain ⟨C₂, hC₂⟩ := hne_empty
      have hfne : (f : Sym2 V) ≠ ((eEquiv j).1 : Sym2 V) := (Finset.mem_filter.mp hC₂).2.2
      have hsub_set : (F_opp f j : Set (Set (Sym2 V))) ⊆
          {C ∈ allowedCyclesContaining G L h' (eEquiv j).1 | (f : Sym2 V) ∈ C} := by
        intro C hC
        rw [Finset.mem_coe, Finset.mem_filter] at hC
        exact ⟨(mem_allowedFree_iff.mp hC.1).1, hC.2.1⟩
      have hnc : (F_opp f j).card ≤
          ({C ∈ allowedCyclesContaining G L h' (eEquiv j).1 | (f : Sym2 V) ∈ C}).ncard := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub_set (Set.toFinite _)
      exact hnc.trans (ncard_allowedCyclesContaining_opposite_le_two hprop hfne hcol)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne_empty, Finset.card_empty]
      exact Nat.zero_le 2
  have hJopp_le : ∀ f : G.edgeSet, ((J_opp f).card : ℝ) ≤ γ * s := by
    intro f
    have hcard : (J_opp f).card ≤ ({e : G.edgeSet |
        (e : Sym2 V) ∈ standardMatching h (h f) ∩ (edgeNeighborhood G 6 e₁).edgeSet ∧
          IsConflictEdge L h' e}).ncard := by
      rw [← Set.ncard_coe_finset (J_opp f)]
      refine Set.ncard_le_ncard_of_injOn (fun j ↦ (eEquiv j).1) (fun j hj ↦ ?_)
        (fun j₁ _ j₂ _ hEq ↦ eEquiv.injective (Subtype.ext hEq)) (Set.toFinite _)
      rw [Finset.mem_coe, Finset.mem_filter] at hj
      exact ⟨⟨(mem_standardMatching_iff).mpr ⟨(eEquiv j).1.2, hj.2.1⟩, hj.2.2⟩, (eEquiv j).2⟩
    have hM : IsStandardMatching h (standardMatching h (h f)) :=
      (isStandardMatching_iff_exists_eq hG_reg hprop_h).mpr ⟨h f, rfl⟩
    exact (Nat.cast_le.mpr hcard).trans (hcond'.2.1 e₁ (standardMatching h (h f)) hM)
  have hBopp_le : (B_opp.card : ℝ) ≤ 8 * γ * s := by
    have hnat : B_opp.card ≤ ∑ f ∈ E₁, 2 * (J_opp f).card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun f hf ↦ ?_)
      refine Finset.card_biUnion_le.trans ?_
      calc
        ∑ j ∈ J_opp f, ((F_opp f j).map _).card
          = ∑ j ∈ J_opp f, (F_opp f j).card := by simp
        _ ≤ ∑ _j ∈ J_opp f, 2 := Finset.sum_le_sum fun j hj ↦ hF_opp_le f hf j hj
        _ = 2 * (J_opp f).card := by simp [mul_comm]
    have hcast : (B_opp.card : ℝ) ≤ ∑ f ∈ E₁, 2 * ((J_opp f).card : ℝ) := by
      exact_mod_cast hnat
    have hsum_le : ∑ f ∈ E₁, 2 * ((J_opp f).card : ℝ) ≤ ∑ _f ∈ E₁, 2 * (γ * s) :=
      Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_left (hJopp_le f) (by norm_num)
    have hE₁_real : (E₁.card : ℝ) ≤ 4 := by exact_mod_cast hE₁_card
    have hgs_nn : 0 ≤ γ * s := by
      have h0 : (0 : ℝ) ≤
          ({e : G.edgeSet | u ∈ (e : Sym2 V) ∧ IsConflictEdge L h' e}.ncard : ℝ) :=
        Nat.cast_nonneg _
      exact h0.trans (hcond'.2.2.1 u)
    calc
      (B_opp.card : ℝ) ≤ ∑ _f ∈ E₁, 2 * (γ * s) := hcast.trans hsum_le
      _ = (E₁.card : ℝ) * (2 * (γ * s)) := by simp
      _ ≤ 4 * (2 * (γ * s)) := mul_le_mul_of_nonneg_right hE₁_real (by positivity)
      _ = 8 * γ * s := by ring
  have hB_le_nat : B.card ≤ B_adj.card + B_opp.card :=
    (Finset.card_le_card hB_sub).trans (Finset.card_union_le B_adj B_opp)
  have hB_le_real : (B.card : ℝ) ≤ (B_adj.card : ℝ) + (B_opp.card : ℝ) := by
    exact_mod_cast hB_le_nat
  have hconv : ∀ j : Fin N,
      ({C₂ : Set (Sym2 V) |
        C₂ ∈ allowedFree L h' hprop (eEquiv j).1 ∧ ¬ Disjoint C₁ C₂}).ncard =
        ((allowedFree L h' hprop (eEquiv j).1).filter fun C₂ ↦ ¬ Disjoint C₁ C₂).card := by
    intro j
    have hcoe : (({C₂ ∈ allowedFree L h' hprop (eEquiv j).1 |
        ¬ Disjoint C₁ C₂} : Finset (Set (Sym2 V))) : Set (Set (Sym2 V))) =
        {C₂ : Set (Sym2 V) |
          C₂ ∈ allowedFree L h' hprop (eEquiv j).1 ∧ ¬ Disjoint C₁ C₂} := by
      ext C₂; simp
    rw [← hcoe, Set.ncard_coe_finset]
  change ((∑ j ∈ Finset.univ.erase i,
    ({C₂ : Set (Sym2 V) |
      C₂ ∈ allowedFree L h' hprop (eEquiv j).1 ∧ ¬ Disjoint C₁ C₂}).ncard : ℕ) : ℝ) ≤
    16 * γ * s
  simp_rw [hconv]
  rw [← hB_card]
  linarith

/-! ### 3. Asymmetric LLL and Literal Lemma 2.2 -/

section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal

/-- **Lemma 2.2** under `SatisfiesPermutedConditions` and the exact unmodified
literal inequality `(2)`: $s - \tau s - 9\gamma s - 3\varepsilon s - (20\gamma / \varepsilon)d - 3
> 0$, proved via the Asymmetric Lovász Local Lemma on conflict-free allowed $4$-cycles. -/
theorem lemma2_of_permuted_literal_ineq {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {d s : ℕ} {h : G.EdgeLabeling (Fin d)} (hG : IsStandardColoring G d s h)
    {ρ : Equiv.Perm (Fin d)} {γ τ ε : ℝ}
    (hγ_pos : 0 < γ) (_hγ_lt : γ < 1) (hτ_pos : 0 < τ) (hτ_lt : τ < 1)
    (hε_pos : 0 < ε) (_hε_lt : ε < 1)
    {L : G.edgeSet → Finset (Fin d)}
    (hcond : SatisfiesPermutedConditions G s h γ τ L (h.compRight ρ))
    (hineq : (s : ℝ) - τ * s - 9 * γ * s - 3 * ε * s - (20 * γ / ε) * d - 3 > 0) :
    ∃ P : Set (Set (Sym2 V)), P.PairwiseDisjoint id ∧
      (∀ C ∈ P, IsAllowedCycle G L (h.compRight ρ) C) ∧
      AvoidsList G L (swapDisjointCycles (h.compRight ρ) P) := by
  classical
  cases nonempty_fintype V
  let h' := h.compRight ρ
  rcases isStandardColoring_iff.mp hG with ⟨hreg, hs_le, hprop_h, _⟩
  have hcond' := satisfiesPermutedConditions_iff.mp hcond
  have hprop : G.IsProperEdgeColoring h' := hcond'.1
  by_cases hConf : ∃ e : G.edgeSet, IsConflictEdge L h' e
  · obtain ⟨e₀, he₀_conf⟩ := hConf
    have hgs : 1 ≤ γ * s := by
      obtain ⟨e₀_val, he₀⟩ := e₀
      induction e₀_val using Sym2.ind with
      | _ u v =>
        have hpos : 1 ≤ ({g : G.edgeSet | u ∈ (g : Sym2 V) ∧ IsConflictEdge L h' g}).ncard :=
          (Set.ncard_pos (Set.toFinite _)).mpr ⟨⟨s(u, v), he₀⟩, Sym2.mem_mk_left _ _, he₀_conf⟩
        have hpos_real : (1 : ℝ) ≤ ({g : G.edgeSet | u ∈ (g : Sym2 V) ∧
            IsConflictEdge L h' g}).ncard := by exact_mod_cast hpos
        exact hpos_real.trans (hcond'.2.2.1 u)
    obtain ⟨hs_pos_nat, hu4_pos, h236_s, h16_div⟩ :=
      literal_ineq_param_bounds hs_le hγ_pos hτ_pos hτ_lt hε_pos hgs hineq
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs_pos_nat
    let ConfFin := {e : G.edgeSet // IsConflictEdge L h' e}
    let N : ℕ := Fintype.card ConfFin
    let eEquiv : Fin N ≃ ConfFin := (Fintype.equivFin ConfFin).symm
    have hcard_free : ∀ i : Fin N,
        (1 - τ - 4 * γ) * s < ((allowedFree L h' hprop (eEquiv i).1).card : ℝ) ∧
          240 ≤ (allowedFree L h' hprop (eEquiv i).1).card :=
      fun i ↦ card_allowedFree_gt hG hprop hcond h236_s (eEquiv i).2
    let α : Fin N → Type _ := fun i ↦ ↥(allowedFree L h' hprop (eEquiv i).1)
    let instMeas : ∀ i : Fin N, MeasurableSpace (α i) := fun _ ↦ ⊤
    let instSing : ∀ i : Fin N, MeasurableSingletonClass (α i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
    let μ : ∀ i : Fin N, Measure (α i) :=
      fun i ↦ Measure.uniformOfFinset (Finset.univ : Finset (α i))
    let instProb : ∀ i : Fin N, IsProbabilityMeasure (μ i) := fun i ↦ by
      refine ⟨?_⟩
      rw [Measure.uniformOfFinset_apply]
      have hcard_ne : Fintype.card (α i) ≠ 0 := by
        rw [Fintype.card_coe]
        have := (hcard_free i).2
        omega
      simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
      exact ENNReal.div_self (Nat.cast_ne_zero.mpr hcard_ne) (ENNReal.natCast_ne_top _)
    let Ω := ∀ i : Fin N, α i
    let P_meas : Measure Ω := Measure.pi μ
    let J : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 < p.2
    let A : Fin N × Fin N → Set Ω := fun p ↦ {ω : Ω | ¬ Disjoint (ω p.1).1 (ω p.2).1}
    let S : Fin N × Fin N → Set (Fin N) := fun p ↦ {p.1, p.2}
    let D : Digraph (Fin N × Fin N) := ⟨fun p q ↦ ¬ Disjoint (S p) (S q)⟩
    have hΞ_meas : ∀ i : Fin N, Measurable (fun ω : Ω ↦ ω i) := fun i ↦ measurable_pi_apply i
    have hΞ_indep : iIndepFun (fun i (ω : Ω) ↦ ω i) P_meas :=
      iIndepFun_pi (fun i ↦ measurable_id.aemeasurable)
    have hA_supp : ∀ p : Fin N × Fin N,
        MeasurableSet[TauCeti.Probability.blockSigma (fun i (ω : Ω) ↦ ω i) (S p)] (A p) := by
      intro p
      have hset : MeasurableSet {q : α p.1 × α p.2 | ¬ Disjoint q.1.1 q.2.1} :=
        (Set.toFinite _).measurableSet
      have hpre : A p = (fun ω : Ω ↦ (ω p.1, ω p.2)) ⁻¹'
          {q : α p.1 × α p.2 | ¬ Disjoint q.1.1 q.2.1} := rfl
      rw [hpre]
      exact hset.preimage (Measurable.prodMk
        (TauCeti.Probability.measurable_blockSigma_of_mem (by simp [S]))
        (TauCeti.Probability.measurable_blockSigma_of_mem (by simp [S])))
    have hD : IsEventDependencyDigraph D A P_meas :=
      isEventDependencyDigraph_of_blockSigma hΞ_meas hΞ_indep S hA_supp (fun _ _ _ h ↦ h)
    let BadPairs : ∀ i j : Fin N, Finset (α i × α j) := fun i j ↦
      Finset.univ.filter fun q ↦ ¬ Disjoint q.1.1 q.2.1
    have hP_real_eq : ∀ {i j : Fin N}, i ≠ j →
        P_meas.real (A (i, j)) =
          ((BadPairs i j).card : ℝ) / ((Fintype.card (α i) : ℝ) * (Fintype.card (α j) : ℝ)) := by
      intro i j hij
      have hmp := TauCeti.measurePreserving_eval_pair μ hij
      have hpre : A (i, j) = (fun ω : Ω ↦ (ω i, ω j)) ⁻¹' (BadPairs i j : Set (α i × α j)) := by
        ext ω; simp [A, BadPairs]
      have hmeas : NullMeasurableSet (BadPairs i j : Set (α i × α j)) ((μ i).prod (μ j)) :=
        (Set.toFinite _).measurableSet.nullMeasurableSet
      have hPA : P_meas (A (i, j)) = ((μ i).prod (μ j)) (BadPairs i j : Set (α i × α j)) := by
        rw [hpre]; exact hmp.measure_preimage hmeas
      have hcoe_union : (BadPairs i j : Set (α i × α j)) = ⋃ q ∈ BadPairs i j, ({q} : Set _) := by
        ext q; simp
      have hsum : ((μ i).prod (μ j)) (BadPairs i j : Set (α i × α j)) =
          ∑ _q ∈ BadPairs i j, (((Fintype.card (α i) : ℝ≥0∞)⁻¹) *
            ((Fintype.card (α j) : ℝ≥0∞)⁻¹)) := by
        rw [hcoe_union, measure_biUnion_finset
          (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
          (fun q _ ↦ (Set.toFinite {q}).measurableSet)]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hsing : ({q} : Set (α i × α j)) = {q.1} ×ˢ {q.2} := by
          ext r; simp [Prod.ext_iff]
        rw [hsing, Measure.prod_prod,
          Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
          Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _)]
        simp [Finset.card_univ]
      rw [measureReal_def, hPA, hsum, Finset.sum_const, nsmul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        div_eq_mul_inv, mul_inv]
    have hBadPairs_card : ∀ i j : Fin N,
        (BadPairs i j).card = ∑ C₁ : α i,
          ((allowedFree L h' hprop (eEquiv j).1).filter fun C₂ ↦ ¬ Disjoint C₁.1 C₂).card := by
      intro i j
      have hbij : (BadPairs i j).card = ∑ C₁ : α i,
          ((Finset.univ : Finset (α j)).filter fun C₂ ↦ ¬ Disjoint C₁.1 C₂.1).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun C₁ _ ↦ ?_
        rw [Finset.card_filter]
      rw [hbij]
      refine Finset.sum_congr rfl fun C₁ _ ↦ ?_
      refine Finset.card_bij (fun C₂ _ ↦ C₂.1) (fun C₂ hC₂ ↦ ?_)
        (fun _ _ _ _ hEq ↦ Subtype.ext hEq) (fun C₂ hC₂ ↦ ?_)
      · rw [Finset.mem_filter] at hC₂ ⊢
        exact ⟨C₂.2, hC₂.2⟩
      · rw [Finset.mem_filter] at hC₂
        exact ⟨⟨C₂, hC₂.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC₂.2⟩, rfl⟩
    have hA_symm : ∀ i j : Fin N, P_meas.real (A (j, i)) = P_meas.real (A (i, j)) := by
      intro i j
      have hEq : A (j, i) = A (i, j) := by
        ext ω; simp [A, disjoint_comm]
      rw [hEq]
    have hP_le_one_thirty : ∀ p ∈ J, P_meas.real (A p) ≤ 1 / 30 := by
      intro ⟨i, j⟩ hp
      have hij : i ≠ j := (Finset.mem_filter.mp hp).2.ne
      have hne_e : ((eEquiv j).1 : Sym2 V) ≠ ((eEquiv i).1 : Sym2 V) := fun hEq ↦
        hij (eEquiv.injective (Subtype.ext (Subtype.ext hEq))).symm
      have hsum_le : (BadPairs i j).card ≤ Fintype.card (α i) * 8 := by
        rw [hBadPairs_card]
        calc
          ∑ C₁ : α i, ((allowedFree L h' hprop (eEquiv j).1).filter fun C₂ ↦
              ¬ Disjoint C₁.1 C₂).card
            ≤ ∑ _C₁ : α i, 8 := by
              refine Finset.sum_le_sum fun C₁ _ ↦ ?_
              have hcoe : (({C₂ ∈ allowedFree L h' hprop (eEquiv j).1 |
                  ¬ Disjoint C₁.1 C₂} : Finset (Set (Sym2 V))) : Set (Set (Sym2 V))) =
                  {C₂ : Set (Sym2 V) |
                    C₂ ∈ allowedFree L h' hprop (eEquiv j).1 ∧ ¬ Disjoint C₁.1 C₂} := by
                ext C₂; simp
              rw [← Set.ncard_coe_finset, hcoe]
              exact card_filter_not_disjoint_le_eight hprop hne_e (eEquiv j).2 C₁.2
          _ = Fintype.card (α i) * 8 := by simp
      have hi_pos : (0 : ℝ) < Fintype.card (α i) := by
        have := (hcard_free i).2
        rw [Fintype.card_coe]
        positivity
      have hj_ge : (240 : ℝ) ≤ Fintype.card (α j) := by
        rw [Fintype.card_coe]
        exact_mod_cast (hcard_free j).2
      rw [hP_real_eq hij]
      have hcast : ((BadPairs i j).card : ℝ) ≤ (Fintype.card (α i) : ℝ) * 8 := by
        exact_mod_cast hsum_le
      calc
        ((BadPairs i j).card : ℝ) / ((Fintype.card (α i) : ℝ) * (Fintype.card (α j) : ℝ))
          ≤ ((Fintype.card (α i) : ℝ) * 8) /
              ((Fintype.card (α i) : ℝ) * (Fintype.card (α j) : ℝ)) :=
            div_le_div_of_nonneg_right hcast (by positivity)
        _ = 8 / (Fintype.card (α j) : ℝ) := by field_simp
        _ ≤ 8 / 240 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hj_ge
        _ = 1 / 30 := by norm_num
    let M : ℝ := (1 - τ - 4 * γ) * s
    have hM_pos : 0 < M := by linarith
    have hsum_row_lt :
        ∀ r : Fin N, ∑ k ∈ Finset.univ.erase r, P_meas.real (A (r, k)) < 1 / 14 := by
      intro r
      have hr_pos : (0 : ℝ) < Fintype.card (α r) := by
        have := (hcard_free r).2; rw [Fintype.card_coe]; positivity
      have hk_gt : ∀ k : Fin N, M < Fintype.card (α k) := fun k ↦ by
        rw [Fintype.card_coe]; exact (hcard_free k).1
      have hterm_le : ∀ k ∈ Finset.univ.erase r,
          P_meas.real (A (r, k)) ≤
            ((BadPairs r k).card : ℝ) / ((Fintype.card (α r) : ℝ) * M) := by
        intro k hk
        have hrk : r ≠ k := (Finset.mem_erase.mp hk).1.symm
        rw [hP_real_eq hrk]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hr_pos hM_pos)
          (mul_le_mul_of_nonneg_left (hk_gt k).le hr_pos.le)
      have hsum1 : ∑ k ∈ Finset.univ.erase r, P_meas.real (A (r, k)) ≤
          (∑ k ∈ Finset.univ.erase r, ((BadPairs r k).card : ℝ)) /
            ((Fintype.card (α r) : ℝ) * M) := by
        rw [Finset.sum_div]
        exact Finset.sum_le_sum hterm_le
      have hswap : (∑ k ∈ Finset.univ.erase r, (BadPairs r k).card) =
          ∑ C₁ : α r, ∑ k ∈ Finset.univ.erase r,
            ((allowedFree L h' hprop (eEquiv k).1).filter fun C₂ ↦ ¬ Disjoint C₁.1 C₂).card := by
        simp_rw [hBadPairs_card]
        exact Finset.sum_comm
      have hnum_le : (∑ k ∈ Finset.univ.erase r, ((BadPairs r k).card : ℝ)) ≤
          (Fintype.card (α r) : ℝ) * (16 * γ * s) := by
        have hcast : (∑ k ∈ Finset.univ.erase r, ((BadPairs r k).card : ℝ)) =
            ∑ C₁ : α r, ((∑ k ∈ Finset.univ.erase r,
              ({C₂ : Set (Sym2 V) |
                C₂ ∈ allowedFree L h' hprop (eEquiv k).1 ∧
                  ¬ Disjoint C₁.1 C₂}).ncard : ℕ) : ℝ) := by
          have hconv : ∀ (C₁ : α r) (k : Fin N),
              ((allowedFree L h' hprop (eEquiv k).1).filter fun C₂ ↦ ¬ Disjoint C₁.1 C₂).card =
                ({C₂ : Set (Sym2 V) |
                  C₂ ∈ allowedFree L h' hprop (eEquiv k).1 ∧
                    ¬ Disjoint C₁.1 C₂}).ncard := by
            intro C₁ k
            have hcoe : (({C₂ ∈ allowedFree L h' hprop (eEquiv k).1 |
                ¬ Disjoint C₁.1 C₂} : Finset (Set (Sym2 V))) : Set (Set (Sym2 V))) =
                {C₂ : Set (Sym2 V) |
                  C₂ ∈ allowedFree L h' hprop (eEquiv k).1 ∧ ¬ Disjoint C₁.1 C₂} := by
              ext C₂; simp
            rw [← Set.ncard_coe_finset, hcoe]
          have hswap_ncard : (∑ k ∈ Finset.univ.erase r, (BadPairs r k).card) =
              ∑ C₁ : α r, ∑ k ∈ Finset.univ.erase r,
                ({C₂ : Set (Sym2 V) |
                  C₂ ∈ allowedFree L h' hprop (eEquiv k).1 ∧ ¬ Disjoint C₁.1 C₂}).ncard := by
            rw [hswap]
            refine Finset.sum_congr rfl fun C₁ _ ↦ Finset.sum_congr rfl fun k _ ↦ hconv C₁ k
          exact_mod_cast hswap_ncard
        rw [hcast]
        calc
          ∑ C₁ : α r, ((∑ k ∈ Finset.univ.erase r,
              ({C₂ : Set (Sym2 V) |
                C₂ ∈ allowedFree L h' hprop (eEquiv k).1 ∧
                  ¬ Disjoint C₁.1 C₂}).ncard : ℕ) : ℝ)
            ≤ ∑ _C₁ : α r, (16 * γ * s) := Finset.sum_le_sum fun C₁ _ ↦
              sum_filter_not_disjoint_le hreg hprop_h hprop hcond eEquiv C₁.2
          _ = (Fintype.card (α r) : ℝ) * (16 * γ * s) := by simp
      have hdiv_le : (∑ k ∈ Finset.univ.erase r, ((BadPairs r k).card : ℝ)) /
            ((Fintype.card (α r) : ℝ) * M) ≤
          ((Fintype.card (α r) : ℝ) * (16 * γ * s)) / ((Fintype.card (α r) : ℝ) * M) :=
        div_le_div_of_nonneg_right hnum_le (mul_pos hr_pos hM_pos).le
      have hsimp : ((Fintype.card (α r) : ℝ) * (16 * γ * s)) / ((Fintype.card (α r) : ℝ) * M) =
          16 * γ / (1 - τ - 4 * γ) := by
        dsimp [M]
        have : (Fintype.card (α r) : ℝ) ≠ 0 := hr_pos.ne'
        have : (s : ℝ) ≠ 0 := hs_pos.ne'
        field_simp
      exact (hsum1.trans hdiv_le).trans_lt (hsimp.symm ▸ h16_div)
    have hsum_inc_lt : ∀ r : Fin N,
        ∑ q ∈ J.filter (fun q ↦ q.1 = r ∨ q.2 = r), P_meas.real (A q) < 1 / 14 := by
      intro r
      let pairOf : Fin N → Fin N × Fin N := fun k ↦ if r < k then (r, k) else (k, r)
      have hsub : J.filter (fun q ↦ q.1 = r ∨ q.2 = r) ⊆ (Finset.univ.erase r).image pairOf := by
        rintro ⟨a, b⟩ hq
        rw [Finset.mem_filter] at hq
        have hab : a < b := (Finset.mem_filter.mp hq.1).2
        rw [Finset.mem_image]
        rcases hq.2 with rfl | rfl
        · exact ⟨b, Finset.mem_erase.mpr ⟨hab.ne', Finset.mem_univ _⟩, by simp [pairOf, hab]⟩
        · exact ⟨a, Finset.mem_erase.mpr ⟨hab.ne, Finset.mem_univ _⟩,
            by simp [pairOf, not_lt.mpr hab.le]⟩
      have hinj : Set.InjOn pairOf (Finset.univ.erase r : Set (Fin N)) := by
        intro k₁ hk₁ k₂ hk₂ hEq
        have h1 : k₁ ≠ r := (Finset.mem_erase.mp hk₁).1
        have h2 : k₂ ≠ r := (Finset.mem_erase.mp hk₂).1
        dsimp [pairOf] at hEq
        split_ifs at hEq with hk₁_gt hk₂_gt hk₂_gt
        · exact (Prod.mk.inj hEq).2
        · exfalso; exact h2 ((Prod.mk.inj hEq).1.symm)
        · exfalso; exact h1 (Prod.mk.inj hEq).1
        · exact (Prod.mk.inj hEq).1
      have hsum_le1 : ∑ q ∈ J.filter (fun q ↦ q.1 = r ∨ q.2 = r), P_meas.real (A q) ≤
          ∑ q ∈ (Finset.univ.erase r).image pairOf, P_meas.real (A q) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ measureReal_nonneg
      have hsum_eq : ∑ q ∈ (Finset.univ.erase r).image pairOf, P_meas.real (A q) =
          ∑ k ∈ Finset.univ.erase r, P_meas.real (A (r, k)) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [pairOf]
        split_ifs
        · rfl
        · exact hA_symm r k
      exact (hsum_le1.trans_eq hsum_eq).trans_lt (hsum_row_lt r)
    let x : Fin N × Fin N → ℝ := fun p ↦ 2 * P_meas.real (A p)
    have hx : ∀ p ∈ J, 0 ≤ x p ∧ x p < 1 := fun p hp ↦ by
      refine ⟨mul_nonneg (by norm_num) measureReal_nonneg, ?_⟩
      have := hP_le_one_thirty p hp
      linarith
    have hA_lll : ∀ p ∈ J,
        P_meas.real (A p) ≤ x p * ∏ q ∈ D.outNeighborFinsetIn J p, (1 - x q) := by
      intro p hp
      let N_i := J.filter (fun q ↦ q.1 = p.1 ∨ q.2 = p.1)
      let N_j := J.filter (fun q ↦ q.1 = p.2 ∨ q.2 = p.2)
      have hN_sub : D.outNeighborFinsetIn J p ⊆ N_i ∪ N_j := by
        intro q hq
        rw [Digraph.mem_outNeighborFinsetIn] at hq
        obtain ⟨hqJ, _, hadj⟩ := hq
        obtain ⟨r, hrp, hrq⟩ := Set.not_disjoint_iff.mp hadj
        simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hrp hrq
        rcases hrp with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqJ, hrq.imp Eq.symm Eq.symm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqJ, hrq.imp Eq.symm Eq.symm⟩)
      have hsum_le_un : ∑ q ∈ D.outNeighborFinsetIn J p, P_meas.real (A q) ≤
          ∑ q ∈ N_i ∪ N_j, P_meas.real (A q) :=
        Finset.sum_le_sum_of_subset_of_nonneg hN_sub fun _ _ _ ↦ measureReal_nonneg
      have hsum_un : ∑ q ∈ N_i ∪ N_j, P_meas.real (A q) ≤
          ∑ q ∈ N_i, P_meas.real (A q) + ∑ q ∈ N_j, P_meas.real (A q) := by
        have h := Finset.sum_union_inter (f := fun q ↦ P_meas.real (A q)) (s₁ := N_i) (s₂ := N_j)
        have hnn : 0 ≤ ∑ q ∈ N_i ∩ N_j, P_meas.real (A q) :=
          Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
        linarith
      have hsum_x_lt : ∑ q ∈ D.outNeighborFinsetIn J p, x q < 2 / 7 := by
        have h2 : ∑ q ∈ D.outNeighborFinsetIn J p, x q =
            2 * ∑ q ∈ D.outNeighborFinsetIn J p, P_meas.real (A q) := by
          simp [x, Finset.mul_sum]
        have hi_lt := hsum_inc_lt p.1
        have hj_lt := hsum_inc_lt p.2
        linarith
      have hprod_ge : 1 / 2 ≤ ∏ q ∈ D.outNeighborFinsetIn J p, (1 - x q) := by
        have hweier := one_sub_sum_le_prod_one_sub (D.outNeighborFinsetIn J p) fun q hq ↦
          let hq' := hx q (D.outNeighborFinsetIn_subset J p hq)
          ⟨hq'.1, hq'.2.le⟩
        linarith
      have hxp_nn : 0 ≤ x p := (hx p hp).1
      calc
        P_meas.real (A p) = x p * (1 / 2) := by dsimp [x]; ring
        _ ≤ x p * ∏ q ∈ D.outNeighborFinsetIn J p, (1 - x q) :=
          mul_le_mul_of_nonneg_left hprod_ge hxp_nn
    obtain ⟨ω, hω⟩ := exists_forall_notMem_of_asymmetric_lovasz_local_lemma hD hx hA_lll
    let P : Set (Set (Sym2 V)) := {C | ∃ i : Fin N, (ω i).1 = C}
    have hdisj : P.PairwiseDisjoint id := by
      rintro C₁ ⟨i, rfl⟩ C₂ ⟨j, rfl⟩ hne
      have hij : i ≠ j := fun hEq ↦ hne (congrArg (fun k ↦ (ω k).1) hEq)
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hnot : ω ∉ A (i, j) := hω (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        simp only [A, Set.mem_ofPred_eq, not_not] at hnot
        exact hnot
      · exact False.elim (hij rfl)
      · have hnot : ω ∉ A (j, i) := hω (j, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
        simp only [A, Set.mem_ofPred_eq, not_not] at hnot
        exact hnot.symm
    have hallowed : ∀ C ∈ P, IsAllowedCycle G L h' C := by
      rintro C ⟨i, rfl⟩
      exact (mem_allowedCyclesContaining_iff.mp (mem_allowedFree_iff.mp (ω i).2).1).1
    have hcover : ∀ e : G.edgeSet, IsConflictEdge L h' e → ∃ C ∈ P, (e : Sym2 V) ∈ C := by
      intro e he_conf
      let i := eEquiv.symm ⟨e, he_conf⟩
      have hi_eq : (eEquiv i).1 = e := by simp [i]
      have he_mem : (e : Sym2 V) ∈ (ω i).1 := by
        rw [← congrArg Subtype.val hi_eq]
        exact (mem_allowedCyclesContaining_iff.mp (mem_allowedFree_iff.mp (ω i).2).1).2
      exact ⟨(ω i).1, ⟨i, rfl⟩, he_mem⟩
    exact ⟨P, hdisj, hallowed, avoidsList_swapDisjointCycles hprop hdisj hallowed hcover⟩
  · refine ⟨∅, Set.pairwiseDisjoint_empty, fun _ hC ↦ False.elim hC, ?_⟩
    exact avoidsList_swapDisjointCycles hprop Set.pairwiseDisjoint_empty
      (fun _ hC ↦ False.elim hC) fun e he_conf ↦ False.elim (hConf ⟨e, he_conf⟩)

/-- **Lemma 2.2**, exact unmodified statement under
`SatisfiesPermutedConditionsLiteral` and inequality `(2)`. -/
theorem lemma2_literal {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {d s : ℕ} {h : G.EdgeLabeling (Fin d)} (hG : IsStandardColoring G d s h)
    {ρ : Equiv.Perm (Fin d)} {γ τ ε : ℝ}
    (hγ_pos : 0 < γ) (hγ_lt : γ < 1) (hτ_pos : 0 < τ) (hτ_lt : τ < 1)
    (hε_pos : 0 < ε) (hε_lt : ε < 1)
    {L : G.edgeSet → Finset (Fin d)}
    (hcond : SatisfiesPermutedConditionsLiteral G s h γ τ L (h.compRight ρ))
    (hineq : (s : ℝ) - τ * s - 9 * γ * s - 3 * ε * s - (20 * γ / ε) * d - 3 > 0) :
    ∃ P : Set (Set (Sym2 V)), P.PairwiseDisjoint id ∧
      (∀ C ∈ P, IsAllowedCycle G L (h.compRight ρ) C) ∧
      AvoidsList G L (swapDisjointCycles (h.compRight ρ) P) :=
  lemma2_of_permuted_literal_ineq hG hγ_pos hγ_lt hτ_pos hτ_lt hε_pos hε_lt
    hcond.toSatisfiesPermutedConditions hineq

end

end LiteralLemma2

end Papers.arxiv_1904_07728
