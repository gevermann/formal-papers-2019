module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Bonini, Conor Carroll, Uyen Dinh,
   Sydney Dye, Joshua Frederick, Erin Pearse, "Condensed Ricci Curvature of Complete and Strongly
   Regular Graphs", arXiv:1907.06733 (arXiv:1907.06733v1; Involve 13 (2020) 559-576, DOI
   https://doi.org/10.2140/involve.2020.13.559), https://arxiv.org/abs/1907.06733v1. Original paper
   copyright (c) 2019 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1907_06733.RookGraph

import PaperLib.Combinatorics.SimpleGraph.MooreBound
import PaperLib.Combinatorics.SpectralGraph.StronglyRegular

/-!
# The Shrikhande Graph, Girth-Three Non-Determination by SRG Parameters, and $K_{3,3}$

Formalization of the Shrikhande graph (`(16, 6, 2, 2)`, extended girth `3`, maximum
exclusive-neighborhood matching `m = 1`, edge condensed Ricci curvature `1 / 3`), its
non-isomorphism with the $4 \times 4$ Rook's graph, the impossibility of expressing edge condensed
Ricci curvature of girth-`3` strongly regular graphs as a function of `(n, d, α, β)` alone, and
the girth-`4` strongly regular witness $K_{3,3}$ (`(6, 3, 0, 3)`, edge condensed Ricci curvature
`2 / 3`) from Section 1 and Section 4 of Bonini, Carroll, Dinh, Dye, Frederick, and Pearse,
*Condensed Ricci Curvature of Complete and Strongly Regular Graphs* (`arXiv:1907.06733v1`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1907_06733.shrikhandeConnSet`, `shrikhandeConnSet_def`,
  `mem_shrikhandeConnSet_iff`, `shrikhandeGraph`, `instDecidableRelShrikhandeGraphAdj`,
  `shrikhandeGraph_adj`, `isSRGWith_shrikhandeGraph`, `egirth_shrikhandeGraph`,
  `exists_iso_shrikhandeGraph_of_adj`, `exists_isMaxEdgeMatching_shrikhandeGraph`,
  `not_isPerfectEdgeMatchingBetween_shrikhandeGraph`, `condensedRicci_shrikhandeGraph`.
- `Papers.arxiv_1907_06733.not_iso_rookGraph_shrikhandeGraph`,
  `no_parameter_formula_for_girth_three_srg`.
- `Papers.arxiv_1907_06733.k33Graph`, `k33Graph_def`, `instDecidableRelK33GraphAdj`,
  `isSRGWith_k33Graph`, `condensedRicci_k33Graph`, `condensedRicci_k33Graph_of_adj`.

## Source correspondence

- `CompleteSRGraphRicci.tex`: Section 1 (,
  line 130, ) and Section 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1907_06733

open SimpleGraph
open scoped BigOperators

/-! ### 1. The Shrikhande Graph (`ZMod 4 × ZMod 4`) -/

/-- The `6`-element Cayley connection finset in `ZMod 4 × ZMod 4` for `shrikhandeGraph`. -/
def shrikhandeConnSet : Finset (ZMod 4 × ZMod 4) :=
  {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}

/-- Definitional equation for `shrikhandeConnSet`. -/
theorem shrikhandeConnSet_def :
    shrikhandeConnSet = {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)} := by rfl

/-- Membership characterization for `shrikhandeConnSet`. -/
@[simp, grind =]
theorem mem_shrikhandeConnSet_iff {d : ZMod 4 × ZMod 4} :
    d ∈ shrikhandeConnSet ↔ d = (1, 0) ∨ d = (3, 0) ∨ d = (0, 1) ∨
      d = (0, 3) ∨ d = (1, 1) ∨ d = (3, 3) := by
  simp [shrikhandeConnSet_def]

/-- The **Shrikhande graph** on `ZMod 4 × ZMod 4`, with Cayley connection set
`{(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}`. -/
def shrikhandeGraph : SimpleGraph (ZMod 4 × ZMod 4) where
  Adj u v := u - v ∈ shrikhandeConnSet
  symm.symm u v h := by
    have hneg : ∀ d : ZMod 4 × ZMod 4, d ∈ shrikhandeConnSet → -d ∈ shrikhandeConnSet := by decide
    simpa [neg_sub] using hneg (u - v) h
  loopless.irrefl u h := by
    rw [sub_self] at h; exact (by decide : (0 : ZMod 4 × ZMod 4) ∉ shrikhandeConnSet) h

/-- Adjacency characterization for `shrikhandeGraph`. -/
@[simp, grind =]
theorem shrikhandeGraph_adj {u v : ZMod 4 × ZMod 4} :
    shrikhandeGraph.Adj u v ↔ u - v = (1, 0) ∨ u - v = (3, 0) ∨ u - v = (0, 1) ∨
      u - v = (0, 3) ∨ u - v = (1, 1) ∨ u - v = (3, 3) := by
  change u - v ∈ shrikhandeConnSet ↔ _; exact mem_shrikhandeConnSet_iff

/-- Canonical decidable adjacency instance for `shrikhandeGraph`. -/
instance instDecidableRelShrikhandeGraphAdj : DecidableRel shrikhandeGraph.Adj :=
  fun u v ↦ decidable_of_iff
    (u - v = (1, 0) ∨ u - v = (3, 0) ∨ u - v = (0, 1) ∨
      u - v = (0, 3) ∨ u - v = (1, 1) ∨ u - v = (3, 3))
    shrikhandeGraph_adj.symm

private def shrikhandeSubIso (t : ZMod 4 × ZMod 4) : shrikhandeGraph ≃g shrikhandeGraph :=
  ⟨Equiv.subRight t, fun {u v} ↦ by
    change (u - t) - (v - t) ∈ shrikhandeConnSet ↔ u - v ∈ shrikhandeConnSet
    rw [sub_sub_sub_cancel_right]⟩

/-- The Shrikhande graph is strongly regular with parameters `(16, 6, 2, 2)`. -/
theorem isSRGWith_shrikhandeGraph : shrikhandeGraph.IsSRGWith 16 6 2 2 where
  card := by decide
  regular u := by
    rw [← (shrikhandeSubIso u).degree_eq u, show shrikhandeSubIso u u = (0, 0) from sub_self u]
    decide
  of_adj u v huv := by
    have hu0 : shrikhandeSubIso u u = (0, 0) := sub_self u
    have hall : ∀ d : ZMod 4 × ZMod 4, shrikhandeGraph.Adj (0, 0) d →
        (shrikhandeGraph.neighborFinset (0, 0) ∩ shrikhandeGraph.neighborFinset d).card = 2 := by
      decide
    rw [← (shrikhandeSubIso u).card_commonNeighbors_eq u v, hu0,
      ← shrikhandeGraph.card_neighborFinset_inter_eq_card_commonNeighbors]
    exact hall _ (hu0 ▸ (shrikhandeSubIso u).map_adj_iff.mpr huv)
  of_not_adj u v hne hna := by
    have hu0 : shrikhandeSubIso u u = (0, 0) := sub_self u
    have hall : ∀ d : ZMod 4 × ZMod 4, d ≠ (0, 0) → ¬ shrikhandeGraph.Adj (0, 0) d →
        (shrikhandeGraph.neighborFinset (0, 0) ∩ shrikhandeGraph.neighborFinset d).card = 2 := by
      decide
    rw [← (shrikhandeSubIso u).card_commonNeighbors_eq u v, hu0,
      ← shrikhandeGraph.card_neighborFinset_inter_eq_card_commonNeighbors]
    exact hall _ (hu0 ▸ fun h ↦ hne ((shrikhandeSubIso u).injective h.symm))
      (hu0 ▸ mt (shrikhandeSubIso u).map_adj_iff.mp hna)

/-- The Shrikhande graph has extended girth `3`. -/
theorem egirth_shrikhandeGraph : shrikhandeGraph.egirth = 3 := by
  refine le_antisymm ?_ (by rw [le_egirth]; intro _ c hc; exact_mod_cast hc.three_le_length)
  let w : shrikhandeGraph.Walk (0, 0) (0, 0) :=
    .cons (by decide : shrikhandeGraph.Adj (0, 0) (1, 0))
      (.cons (by decide : shrikhandeGraph.Adj (1, 0) (1, 1))
        (.cons (by decide : shrikhandeGraph.Adj (1, 1) (0, 0)) .nil))
  have hp : (Walk.cons (by decide : shrikhandeGraph.Adj (1, 0) (1, 1))
      (Walk.cons (by decide : shrikhandeGraph.Adj (1, 1) (0, 0)) .nil)).IsPath := by
    simp only [Walk.cons_isPath_iff, Walk.isPath_iff_nil, Walk.nil_nil, Walk.support_nil,
      List.mem_cons, Prod.mk.injEq, and_self, List.not_mem_nil, or_false, true_and,
      Walk.support_cons, and_true, not_or]; decide
  exact ((Walk.cons_isCycle_iff _ _).mpr ⟨hp, by decide⟩ : w.IsCycle).egirth_le_length

private def shrikhandeInvolIso (f : ZMod 4 × ZMod 4 → ZMod 4 × ZMod 4)
    (hf_inv : Function.Involutive f) (hf_sub : ∀ u v, f u - f v = f (u - v))
    (hf_mem : ∀ d : ZMod 4 × ZMod 4, f d ∈ shrikhandeConnSet ↔ d ∈ shrikhandeConnSet) :
    shrikhandeGraph ≃g shrikhandeGraph :=
  ⟨hf_inv.toPerm, fun {u v} ↦ by
    change f u - f v ∈ shrikhandeConnSet ↔ _; rw [hf_sub]; exact hf_mem (u - v)⟩

/-- Edge transitivity of `shrikhandeGraph`: every oriented edge maps to `((0, 0), (1, 0))`. -/
theorem exists_iso_shrikhandeGraph_of_adj {u v : ZMod 4 × ZMod 4}
    (huv : shrikhandeGraph.Adj u v) :
    ∃ e : shrikhandeGraph ≃g shrikhandeGraph, e u = (0, 0) ∧ e v = (1, 0) := by
  have hw : shrikhandeGraph.Adj (v - u) 0 := by
    have hv' := (shrikhandeSubIso u).map_adj_iff.mpr huv
    rw [show shrikhandeSubIso u u = 0 from sub_self u] at hv'; exact hv'.symm
  rw [shrikhandeGraph_adj, sub_zero] at hw
  let iNeg := shrikhandeInvolIso (- ·) neg_involutive (fun _ _ ↦ by abel) (by decide)
  let iSwap := shrikhandeInvolIso Prod.swap (fun p ↦ Prod.swap_swap p) (fun _ _ ↦ rfl) (by decide)
  let iShear := shrikhandeInvolIso (fun p ↦ (p.1 - p.2, -p.2)) (fun p ↦ by ext <;> simp)
    (fun _ _ ↦ by ext <;> simp <;> ring) (by decide)
  have hfix (g : shrikhandeGraph ≃g shrikhandeGraph) (hg0 : g 0 = (0, 0))
      (hgw : g (v - u) = (1, 0)) :
      ∃ e : shrikhandeGraph ≃g shrikhandeGraph, e u = (0, 0) ∧ e v = (1, 0) :=
    ⟨(shrikhandeSubIso u).trans g,
      by simpa [shrikhandeSubIso] using hg0, by simpa [shrikhandeSubIso] using hgw⟩
  rcases hw with hw | hw | hw | hw | hw | hw
  · exact hfix Iso.refl rfl hw
  · exact hfix iNeg (by decide) (by rw [hw]; decide)
  · exact hfix iSwap (by decide) (by rw [hw]; decide)
  · exact hfix (iNeg.trans iSwap) (by decide) (by rw [hw]; decide)
  · exact hfix ((iShear.trans iNeg).trans iSwap) (by decide) (by rw [hw]; decide)
  · exact hfix (iShear.trans iSwap) (by decide) (by rw [hw]; decide)

private lemma exclNeighborLeft_shrikhandeGraph_base :
    exclNeighborLeft shrikhandeGraph (0, 0) (1, 0) = {(3, 0), (0, 1), (3, 3)} := by
  ext z; simp only [mem_exclNeighborLeft_iff]; revert z; decide

private lemma exclNeighborRight_shrikhandeGraph_base :
    exclNeighborRight shrikhandeGraph (0, 0) (1, 0) = {(2, 0), (1, 3), (2, 1)} := by
  ext z; simp only [mem_exclNeighborRight_iff]; revert z; decide

private lemma isMaxEdgeMatching_shrikhandeGraph_base :
    let M : Finset (Sym2 (ZMod 4 × ZMod 4)) := {s((3, 0), (2, 0))}
    IsMaxEdgeMatching (shrikhandeGraph.between
      (exclNeighborLeft shrikhandeGraph (0, 0) (1, 0) : Set _)
      (exclNeighborRight shrikhandeGraph (0, 0) (1, 0) : Set _)) M ∧ M.card = 1 := by
  intro M; rw [isMaxEdgeMatching_def, isMatchingSet_coe_iff]
  have hmem0 : s(((3, 0) : ZMod 4 × ZMod 4), (2, 0)) ∈
      (shrikhandeGraph.between (exclNeighborLeft shrikhandeGraph (0, 0) (1, 0) : Set _)
        (exclNeighborRight shrikhandeGraph (0, 0) (1, 0) : Set _)).edgeSet := by
    rw [mem_edgeSet, between_adj, exclNeighborLeft_shrikhandeGraph_base,
      exclNeighborRight_shrikhandeGraph_base]
    simp only [SetLike.mem_coe]
    exact ⟨by decide, Or.inl ⟨by simp, by simp⟩⟩
  have honly : ∀ a ∈ ({(3, 0), (0, 1), (3, 3)} : Finset (ZMod 4 × ZMod 4)),
      ∀ b ∈ ({(2, 0), (1, 3), (2, 1)} : Finset (ZMod 4 × ZMod 4)),
        shrikhandeGraph.Adj a b → a = (3, 0) ∧ b = (2, 0) := by decide
  refine ⟨⟨⟨fun e he ↦ Finset.mem_singleton.mp he ▸ hmem0,
    fun _ _ he₁ _ he₂ _ _ ↦ (Finset.mem_singleton.mp he₁).trans
      (Finset.mem_singleton.mp he₂).symm⟩, fun _ hM' ↦ Finset.card_le_card fun e he ↦ ?_⟩, rfl⟩
  rcases e with ⟨a, b⟩; have hadj := ((isMatchingSet_coe_iff _ _).mp hM').1 s(a, b) he
  rw [mem_edgeSet, between_adj, exclNeighborLeft_shrikhandeGraph_base,
    exclNeighborRight_shrikhandeGraph_base] at hadj
  simp only [SetLike.mem_coe] at hadj
  rw [Finset.mem_singleton]
  rcases hadj.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨rfl, rfl⟩ := honly a ha b hb hadj.1; rfl
  · obtain ⟨rfl, rfl⟩ := honly b hb a ha hadj.1.symm; exact Sym2.eq_swap

/-- On every edge `u ~ v` of `shrikhandeGraph`, the maximum matching between `N_u` and `N_v` has
size `1`. -/
theorem exists_isMaxEdgeMatching_shrikhandeGraph {u v : ZMod 4 × ZMod 4}
    (huv : shrikhandeGraph.Adj u v) :
    ∃ M : Finset (Sym2 (ZMod 4 × ZMod 4)),
      IsMaxEdgeMatching (shrikhandeGraph.between (exclNeighborLeft shrikhandeGraph u v : Set _)
        (exclNeighborRight shrikhandeGraph u v : Set _)) M ∧ M.card = 1 := by
  obtain ⟨e, heu, hev⟩ := exists_iso_shrikhandeGraph_of_adj huv
  obtain ⟨hmax, hcard⟩ := isMaxEdgeMatching_shrikhandeGraph_base
  have himg := isMaxEdgeMatching_between_map_iso e.symm hmax
  rw [exclNeighborLeft_map_iso, exclNeighborRight_map_iso,
    show e.symm (0, 0) = u by rw [← heu]; simp,
    show e.symm (1, 0) = v by rw [← hev]; simp] at himg
  exact ⟨_, himg, (Finset.card_map _).trans hcard⟩

/-- No edge `u ~ v` of `shrikhandeGraph` admits a perfect matching between `N_u` and `N_v`. -/
theorem not_isPerfectEdgeMatchingBetween_shrikhandeGraph {u v : ZMod 4 × ZMod 4}
    (huv : shrikhandeGraph.Adj u v) (M : Finset (Sym2 (ZMod 4 × ZMod 4))) :
    ¬ IsPerfectEdgeMatchingBetween shrikhandeGraph (exclNeighborLeft shrikhandeGraph u v)
        (exclNeighborRight shrikhandeGraph u v) M := by
  intro hperf
  obtain ⟨M₀, hmax₀, hcard₀⟩ := exists_isMaxEdgeMatching_shrikhandeGraph huv
  have hle : M.card ≤ 1 := hcard₀ ▸ hmax₀.card_le hperf.isMatchingSet_between
  obtain ⟨e, heu, hev⟩ := exists_iso_shrikhandeGraph_of_adj huv
  have hmap := exclNeighborLeft_map_iso e u v
  rw [heu, hev, exclNeighborLeft_shrikhandeGraph_base] at hmap
  have hc : (exclNeighborLeft shrikhandeGraph u v).card =
      ({(3, 0), (0, 1), (3, 3)} : Finset (ZMod 4 × ZMod 4)).card := by
    simpa using congrArg Finset.card hmap
  have hM3 : M.card = 3 := hperf.card_eq_left.trans (hc.trans (by decide)); omega

/-- Every edge of the Shrikhande graph has condensed Ricci curvature `1 / 3`. -/
theorem condensedRicci_shrikhandeGraph {u v : ZMod 4 × ZMod 4}
    (huv : shrikhandeGraph.Adj u v) : condensedRicci shrikhandeGraph u v = 1 / 3 := by
  have hbase : condensedRicci shrikhandeGraph (0, 0) (1, 0) = 1 / 3 := by
    have hconn := isSRGWith_shrikhandeGraph.connected (by decide) (by decide)
    have hreg := isSRGWith_shrikhandeGraph.regular
    have hadj0 : shrikhandeGraph.Adj (0, 0) (1, 0) := by decide
    let σ : Equiv.Perm (ZMod 4 × ZMod 4) :=
      (Equiv.swap ((3, 0) : ZMod 4 × ZMod 4) (2, 0)).trans
        ((Equiv.swap (0, 1) (2, 1)).trans (Equiv.swap (3, 3) (1, 3)))
    have hσL : ∀ z ∈ exclNeighborLeft shrikhandeGraph (0, 0) (1, 0),
        σ z ∈ exclNeighborRight shrikhandeGraph (0, 0) (1, 0) := by
      rw [exclNeighborLeft_shrikhandeGraph_base, exclNeighborRight_shrikhandeGraph_base]; decide
    have hσR : ∀ z ∈ exclNeighborRight shrikhandeGraph (0, 0) (1, 0),
        σ.symm z ∈ exclNeighborLeft shrikhandeGraph (0, 0) (1, 0) := by
      rw [exclNeighborLeft_shrikhandeGraph_base, exclNeighborRight_shrikhandeGraph_base]; decide
    have hlb0 := le_condensedRicci_of_exclPerm hconn hreg (by decide) hadj0 σ hσL hσR
    have hsum_le : ∑ p ∈ exclNeighborLeft shrikhandeGraph (0, 0) (1, 0),
        (shrikhandeGraph.dist p (σ p) : ℝ) ≤ 5 := by
      rw [exclNeighborLeft_shrikhandeGraph_base, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, show σ (3, 0) = (2, 0) by decide,
        show σ (0, 1) = (2, 1) by decide, show σ (3, 3) = (1, 3) by decide]
      have d1 := (Nat.cast_le (α := ℝ)).mpr <| shrikhandeGraph.dist_le
        (by decide : shrikhandeGraph.Adj (3, 0) (2, 0)).toWalk
      have d2 := (Nat.cast_le (α := ℝ)).mpr <| shrikhandeGraph.dist_le <| Walk.cons
        (by decide : shrikhandeGraph.Adj (0, 1) (1, 1))
        (Walk.cons (by decide : shrikhandeGraph.Adj (1, 1) (2, 1)) .nil)
      have d3 := (Nat.cast_le (α := ℝ)).mpr <| shrikhandeGraph.dist_le <| Walk.cons
        (by decide : shrikhandeGraph.Adj (3, 3) (0, 3))
        (Walk.cons (by decide : shrikhandeGraph.Adj (0, 3) (1, 3)) .nil)
      exact (add_le_add d1 (add_le_add d2 d3)).trans_eq (by norm_num)
    have hlb : 1 / 3 ≤ condensedRicci shrikhandeGraph (0, 0) (1, 0) :=
      (show (1 / 3 : ℝ) ≤ ((6 : ℝ) + 1 - ∑ p ∈ exclNeighborLeft shrikhandeGraph (0, 0) (1, 0),
        (shrikhandeGraph.dist p (σ p) : ℝ)) / 6 by linarith).trans (by simpa using hlb0)
    let fInt : ZMod 4 × ZMod 4 → ℤ := fun z ↦
      if z ∈ ({(0, 0), (3, 0), (0, 1), (3, 3)} : Finset (ZMod 4 × ZMod 4)) then 1
      else if z ∈ ({(1, 3), (2, 1)} : Finset (ZMod 4 × ZMod 4)) then -1 else 0
    have hlipInt : ∀ p : ZMod 4 × ZMod 4, ∀ q ∈ shrikhandeGraph.neighborFinset p,
        |fInt p - fInt q| ≤ 1 := by decide
    have hlipReal : ∀ p q : ZMod 4 × ZMod 4, shrikhandeGraph.Adj p q →
        |(fInt p : ℝ) - (fInt q : ℝ)| ≤ 1 := fun p q hpq ↦ by
      rw [← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast hlipInt p q ((mem_neighborFinset _ _ _).mpr hpq)
    have hub0 := condensedRicci_le_of_exclPotential hconn hreg (by decide) hadj0
      (f := fun z ↦ (fInt z : ℝ)) hlipReal
      (by simpa using congrArg (Int.cast (R := ℝ)) (by decide : fInt (0, 0) - fInt (1, 0) = 1))
    have hsumL : ∑ p ∈ exclNeighborLeft shrikhandeGraph (0, 0) (1, 0), (fInt p : ℝ) = 3 := by
      rw [exclNeighborLeft_shrikhandeGraph_base]
      simpa using congrArg (Int.cast (R := ℝ))
        (by decide : ∑ p ∈ ({(3, 0), (0, 1), (3, 3)} : Finset (ZMod 4 × ZMod 4)), fInt p = 3)
    have hsumR : ∑ q ∈ exclNeighborRight shrikhandeGraph (0, 0) (1, 0), (fInt q : ℝ) = -2 := by
      rw [exclNeighborRight_shrikhandeGraph_base]
      simpa using congrArg (Int.cast (R := ℝ))
        (by decide : ∑ q ∈ ({(2, 0), (1, 3), (2, 1)} : Finset (ZMod 4 × ZMod 4)), fInt q = -2)
    rw [hsumL, hsumR, show ((6 : ℕ) : ℝ) = 6 by norm_num] at hub0
    exact le_antisymm (by linarith) hlb
  obtain ⟨e, heu, hev⟩ := exists_iso_shrikhandeGraph_of_adj huv
  rw [← condensedRicci_map_iso e u v, heu, hev, hbase]

/-! ### 2. Non-Isomorphism and Non-Existence of a Parameter-Only Girth-3 Formula -/

/-- The $4 \times 4$ Rook's graph and the Shrikhande graph are non-isomorphic, despite sharing
strongly regular parameters `(16, 6, 2, 2)` and extended girth `3`. -/
theorem not_iso_rookGraph_shrikhandeGraph : IsEmpty (rookGraph ≃g shrikhandeGraph) := by
  refine ⟨fun e ↦ ?_⟩
  have hadj0 : rookGraph.Adj (0, 0) (1, 0) := by decide
  have heq := condensedRicci_map_iso e (0, 0) (1, 0)
  rw [condensedRicci_shrikhandeGraph (e.map_adj_iff.mpr hadj0), condensedRicci_rookGraph hadj0]
    at heq
  norm_num at heq

private def uliftGraph.{u, w} {W : Type w} (H : SimpleGraph W) : SimpleGraph (ULift.{u} W) where
  Adj a b := H.Adj a.down b.down
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := H.loopless.irrefl _ h

private local instance instDecidableRelUliftGraphAdj.{u, w} {W : Type w} (H : SimpleGraph W)
    [DecidableRel H.Adj] : DecidableRel (uliftGraph.{u, w} H).Adj :=
  fun a b ↦ ‹DecidableRel H.Adj› a.down b.down

private def uliftGraphIso.{u, w} {W : Type w} (H : SimpleGraph W) : uliftGraph.{u, w} H ≃g H :=
  ⟨Equiv.ulift, Iff.rfl⟩

private lemma uliftGraphIso_up.{u, w} {W : Type w} (H : SimpleGraph W) (x : W) :
    uliftGraphIso.{u, w} H (.up x) = x := rfl

/-- **No parameter-only formula for girth-`3` strongly regular graphs**: there is no function
`F : ℕ → ℕ → ℕ → ℕ → ℝ` of `(n, d, α, β)` alone computing edge condensed Ricci curvature for all
finite strongly regular graphs of extended girth `3` with `1 ≤ β`. -/
theorem no_parameter_formula_for_girth_three_srg.{u} :
    ¬ ∃ F : ℕ → ℕ → ℕ → ℕ → ℝ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (n d α β : ℕ),
        G.IsSRGWith n d α β → 1 ≤ β → G.egirth = 3 →
          ∀ x y : V, G.Adj x y → condensedRicci G x y = F n d α β := by
  rintro ⟨F, hF⟩
  have hadjR : rookGraph.Adj (0, 0) (1, 0) := by decide
  have hadjS : shrikhandeGraph.Adj (0, 0) (1, 0) := by decide
  let eR := uliftGraphIso.{u, 0} rookGraph
  let eS := uliftGraphIso.{u, 0} shrikhandeGraph
  have hR := hF (ULift.{u} (Fin 4 × Fin 4)) (uliftGraph.{u, 0} rookGraph) 16 6 2 2
    (eR.symm.isSRGWith_iff.mp isSRGWith_rookGraph) (by decide)
    (eR.egirth_eq.trans egirth_rookGraph) (.up (0, 0)) (.up (1, 0)) hadjR
  have hS := hF (ULift.{u} (ZMod 4 × ZMod 4)) (uliftGraph.{u, 0} shrikhandeGraph) 16 6 2 2
    (eS.symm.isSRGWith_iff.mp isSRGWith_shrikhandeGraph) (by decide)
    (eS.egirth_eq.trans egirth_shrikhandeGraph) (.up (0, 0)) (.up (1, 0)) hadjS
  rw [← condensedRicci_map_iso eR (.up (0, 0)) (.up (1, 0)), uliftGraphIso_up, uliftGraphIso_up,
    condensedRicci_rookGraph hadjR] at hR
  rw [← condensedRicci_map_iso eS (.up (0, 0)) (.up (1, 0)), uliftGraphIso_up, uliftGraphIso_up,
    condensedRicci_shrikhandeGraph hadjS] at hS
  linarith

/-! ### 3. Concrete Intended-Domain Girth-4 Strongly Regular Witness ($K_{3,3}$) -/

section CompleteBipartiteThreeThree

/-- The complete bipartite graph $K_{3,3}$ (`completeBipartiteGraph (Fin 3) (Fin 3)`). -/
def k33Graph : SimpleGraph (Fin 3 ⊕ Fin 3) :=
  completeBipartiteGraph (Fin 3) (Fin 3)

/-- Definitional equation for `k33Graph`. -/
theorem k33Graph_def : k33Graph = completeBipartiteGraph (Fin 3) (Fin 3) := by rfl

/-- Adjacency characterization for `k33Graph`. -/
@[simp, grind =]
theorem k33Graph_adj (u v : Fin 3 ⊕ Fin 3) :
    k33Graph.Adj u v ↔ (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft) := by
  rw [k33Graph_def]
  exact (completeBipartiteGraph_adj (Fin 3) (Fin 3) u v).to_iff

/-- Decidable adjacency instance for `k33Graph`. -/
instance instDecidableRelK33GraphAdj : DecidableRel k33Graph.Adj := fun u v ↦
  decidable_of_iff (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft) (k33Graph_adj u v).symm

/-- Extended girth of `k33Graph` (`K_{3,3}`) equals `4`. -/
theorem egirth_k33Graph : k33Graph.egirth = 4 := by
  rw [k33Graph_def]
  exact egirth_completeBipartiteGraph_fin_three_three

/-- The complete bipartite graph $K_{3,3}$ (`k33Graph`) is strongly regular with parameters
`(6, 3, 0, 3)` (of extended girth `4`; see `egirth_k33Graph`). -/
theorem isSRGWith_k33Graph : k33Graph.IsSRGWith 6 3 0 3 where
  card := by decide
  regular v := by
    cases v with
    | inl i =>
      have h : k33Graph.neighborFinset (.inl i) =
          Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x; cases x <;> simp [mem_neighborFinset]
      rw [← card_neighborFinset_eq_degree, h, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    | inr j =>
      have h : k33Graph.neighborFinset (.inr j) =
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext x; cases x <;> simp [mem_neighborFinset]
      rw [← card_neighborFinset_eq_degree, h, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  of_adj u v _ := by
    rw [← k33Graph.card_neighborFinset_inter_eq_card_commonNeighbors,
      show k33Graph.neighborFinset u ∩ k33Graph.neighborFinset v = ∅ by
        ext w; cases u <;> cases v <;> cases w <;> simp_all, Finset.card_empty]
  of_not_adj u v _ hna := by
    rw [← k33Graph.card_neighborFinset_inter_eq_card_commonNeighbors]
    cases u with
    | inl i => cases v with
      | inl i' =>
        rw [show k33Graph.neighborFinset (.inl i) ∩ k33Graph.neighborFinset (.inl i') =
          Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ by ext w; cases w <;> simp]
        simp
      | inr j => exact absurd (by simp : k33Graph.Adj (.inl i) (.inr j)) hna
    | inr j => cases v with
      | inl i => exact absurd (by simp : k33Graph.Adj (.inr j) (.inl i)) hna
      | inr j' =>
        rw [show k33Graph.neighborFinset (.inr j) ∩ k33Graph.neighborFinset (.inr j') =
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ by ext w; cases w <;> simp]
        simp

private def k33SumCongrIso (σ₁ σ₂ : Equiv.Perm (Fin 3)) : k33Graph ≃g k33Graph :=
  ⟨Equiv.sumCongr σ₁ σ₂, fun {u v} ↦ by cases u <;> cases v <;> simp⟩

private def k33SwapSidesIso : k33Graph ≃g k33Graph :=
  ⟨Equiv.sumComm (Fin 3) (Fin 3), fun {u v} ↦ by cases u <;> cases v <;> simp⟩

/-- The condensed Ricci curvature of $K_{3,3}$ (`k33Graph`) on the canonical edge
`(.inl 0, .inr 0)` equals `2 / 3`. -/
theorem condensedRicci_k33Graph :
    condensedRicci k33Graph (.inl 0) (.inr 0) = 2 / 3 := by
  have hconn : k33Graph.Connected :=
    isSRGWith_k33Graph.connected (by decide) (by decide)
  have htri : (triangleSet k33Graph (.inl 0) (.inr 0)).card = 0 := by
    have hemp : triangleSet k33Graph (.inl 0) (.inr 0) = ∅ := by
      ext w; cases w <;> simp [mem_triangleSet_iff]
    rw [hemp]; rfl
  let σ : Equiv.Perm (Fin 3 ⊕ Fin 3) := Equiv.sumComm (Fin 3) (Fin 3)
  have hσL : ∀ u ∈ exclNeighborLeft k33Graph (.inl 0) (.inr 0),
      σ u ∈ exclNeighborRight k33Graph (.inl 0) (.inr 0) ∧ k33Graph.Adj u (σ u) := by
    rintro (i | j) hu <;> [simp [mem_exclNeighborLeft_iff] at hu;
      (fin_cases j <;> simp [σ, mem_exclNeighborLeft_iff, mem_exclNeighborRight_iff] at hu ⊢)]
  have hσR : ∀ v ∈ exclNeighborRight k33Graph (.inl 0) (.inr 0),
      σ.symm v ∈ exclNeighborLeft k33Graph (.inl 0) (.inr 0) := by
    rintro (i | j) hv <;> [(fin_cases i <;>
      simp [σ, mem_exclNeighborLeft_iff, mem_exclNeighborRight_iff] at hv ⊢);
      simp [mem_exclNeighborRight_iff] at hv]
  have heq := condensedRicci_of_exclPerm_adj hconn
    isSRGWith_k33Graph.regular (by decide) (by simp) htri σ hσL hσR
  norm_num at heq ⊢; exact heq

/-- Every edge of $K_{3,3}$ (`k33Graph`) has condensed Ricci curvature `2 / 3`, providing a
concrete intended-domain strongly regular witness of extended girth `4` (`egirth_k33Graph`). -/
theorem condensedRicci_k33Graph_of_adj {u v : Fin 3 ⊕ Fin 3} (huv : k33Graph.Adj u v) :
    condensedRicci k33Graph u v = 2 / 3 := by
  have hiso : ∃ e : k33Graph ≃g k33Graph, e u = .inl 0 ∧ e v = .inr 0 := by
    rcases u with i | j <;> rcases v with i' | j'
    · simp at huv
    · exact ⟨k33SumCongrIso (Equiv.swap i 0) (Equiv.swap j' 0),
        by simp [k33SumCongrIso], by simp [k33SumCongrIso]⟩
    · exact ⟨k33SwapSidesIso.trans (k33SumCongrIso (Equiv.swap j 0) (Equiv.swap i' 0)),
        by simp [k33SwapSidesIso, k33SumCongrIso], by simp [k33SwapSidesIso, k33SumCongrIso]⟩
    · simp at huv
  obtain ⟨e, heu, hev⟩ := hiso
  rw [← condensedRicci_map_iso e u v, heu, hev, condensedRicci_k33Graph]

end CompleteBipartiteThreeThree

end Papers.arxiv_1907_06733
