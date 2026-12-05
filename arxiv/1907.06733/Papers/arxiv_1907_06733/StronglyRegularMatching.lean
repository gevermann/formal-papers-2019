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

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Papers.arxiv_1907_06733.AlternatingHall
public import Papers.arxiv_1907_06733.CoreNeighborhood

import PaperLib.Combinatorics.DistanceRegular.EdgeRegular

/-!
# Maximum-Matching Curvature Formula for Strongly Regular Graphs

Formalization of the core-neighborhood cardinality identities, diameter-`≤ 2` properties, explicit
optimal transport coupling and Kantorovich potential, and the maximum-matching and perfect-matching
condensed Ricci curvature formulas from Section 1 and Section 4 of Bonini, Carroll, Dinh, Dye,
Frederick, and Pearse, *Condensed Ricci
Curvature of Complete and Strongly Regular Graphs* (`arXiv:1907.06733v1`), proved under standard
Lean axioms.

## Main declarations

- **Core neighborhood cardinalities and diameter-`≤ 2` properties**:
  `Papers.arxiv_1907_06733.card_exclNeighborLeft_eq`, `card_exclNeighborRight_eq`,
  `card_exclNeighborLeft_eq_right`, `ediam_le_two_of_isSRGWith`, `connected_of_isSRGWith_of_adj`,
  `ediam_le_two_of_isSRGWith_of_adj`, `card_triangleSet`, `card_exclNeighborLeft`,
  `card_exclNeighborRight`, `coreNeighborhood_eq_univ`, `card_pentagonSet_add_two_mul`,
  `card_pentagonSet`, `card_pentagonSet_int`.
- **Explicit transport coupling, Kantorovich potential, and curvature formulas**:
  `Papers.arxiv_1907_06733.matchingTransportPlan`, `isDiscreteCoupling_matchingTransportPlan`,
  `le_condensedRicci_of_isRegularOfDegree_of_ediam_le_two`,
  `le_condensedRicci_of_isMaxEdgeMatching`, `matchingKantorovichPotential`,
  `abs_sub_matchingKantorovichPotential_le_one`,
  `condensedRicci_le_of_isRegularOfDegree_of_ediam_le_two`,
  `condensedRicci_le_of_isMaxEdgeMatching`,
  `condensedRicci_eq_of_isRegularOfDegree_of_ediam_le_two`,
  `condensedRicci_eq_of_isMaxEdgeMatching`,
  `altReachable_left_eq_empty_of_isPerfectEdgeMatchingBetween`,
  `altReachable_right_eq_empty_of_isPerfectEdgeMatchingBetween`,
  `condensedRicci_eq_of_isPerfectEdgeMatchingBetween`.

## Source correspondence & errata

- `CompleteSRGraphRicci.tex`: Section 1
  (, , lines 95–105) and Section 4
  (, , ,
  , , , lines 344–466).
- In Section 4 (`CompleteSRGraphRicci.tex`, line 349), $|P_{xy}| = n - 2d - \alpha$ has a sign typo
  before $\alpha$: the exact identity is $|P_{xy}| = n - 2d + \alpha$ (`card_pentagonSet`).
-/

public section

namespace Papers.arxiv_1907_06733

open Finset SimpleGraph
open scoped BigOperators

/-! ### 1. Core Neighborhood Cardinalities for Regular and Strongly Regular Graphs -/

private lemma card_union_six_of_pairwise {V : Type*} [DecidableEq V] {s₁ s₂ s₃ s₄ s₅ s₆ : Finset V}
    (hp : List.Pairwise Disjoint [s₁, s₂, s₃, s₄, s₅, s₆]) :
    (s₁ ∪ s₂ ∪ s₃ ∪ s₄ ∪ s₅ ∪ s₆).card =
      s₁.card + s₂.card + s₃.card + s₄.card + s₅.card + s₆.card := by
  have h1 := List.pairwise_cons.1 hp; have h2 := List.pairwise_cons.1 h1.2
  have h3 := List.pairwise_cons.1 h2.2; have h4 := List.pairwise_cons.1 h3.2
  have h5 := List.pairwise_cons.1 h4.2; have d2 : Disjoint s₁ s₂ := h1.1 _ (by simp)
  have d3 : Disjoint (s₁ ∪ s₂) s₃ := by
    simp only [Finset.disjoint_union_left]; exact ⟨h1.1 _ (by simp), h2.1 _ (by simp)⟩
  have d4 : Disjoint (s₁ ∪ s₂ ∪ s₃) s₄ := by
    simp only [Finset.disjoint_union_left]; exact ⟨⟨h1.1 _ (by simp), h2.1 _ (by simp)⟩,
      h3.1 _ (by simp)⟩
  have d5 : Disjoint (s₁ ∪ s₂ ∪ s₃ ∪ s₄) s₅ := by
    simp only [Finset.disjoint_union_left]; exact ⟨⟨⟨h1.1 _ (by simp), h2.1 _ (by simp)⟩,
      h3.1 _ (by simp)⟩, h4.1 _ (by simp)⟩
  have d6 : Disjoint (s₁ ∪ s₂ ∪ s₃ ∪ s₄ ∪ s₅) s₆ := by
    simp only [Finset.disjoint_union_left]; exact ⟨⟨⟨⟨h1.1 _ (by simp), h2.1 _ (by simp)⟩,
      h3.1 _ (by simp)⟩, h4.1 _ (by simp)⟩, h5.1 _ (by simp)⟩
  rw [Finset.card_union_of_disjoint d6, Finset.card_union_of_disjoint d5,
    Finset.card_union_of_disjoint d4, Finset.card_union_of_disjoint d3,
    Finset.card_union_of_disjoint d2]

section CoreCardinalities

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In a `d`-regular finite graph, `(exclNeighborLeft G x y).card = d - |∇_{xy}| - 1` across any
edge `G.Adj x y`. -/
theorem card_exclNeighborLeft_eq {d : ℕ} (hd : G.IsRegularOfDegree d) {x y : V} (hxy : G.Adj x y) :
    (exclNeighborLeft G x y).card = d - (triangleSet G x y).card - 1 := by
  have h := degree_eq_card_exclNeighborLeft_add G hxy; rw [hd.degree_eq x] at h; omega

/-- In a `d`-regular finite graph, `(exclNeighborRight G x y).card = d - |∇_{xy}| - 1` across any
edge `G.Adj x y`. -/
theorem card_exclNeighborRight_eq {d : ℕ} (hd : G.IsRegularOfDegree d) {x y : V} (hxy : G.Adj x y) :
    (exclNeighborRight G x y).card = d - (triangleSet G x y).card - 1 := by
  have h := degree_eq_card_exclNeighborRight_add G hxy; rw [hd.degree_eq y] at h; omega

/-- In a `d`-regular finite graph, the exclusive left and right neighborhoods across an edge
`G.Adj x y` have equal cardinality. -/
theorem card_exclNeighborLeft_eq_right {d : ℕ} (hd : G.IsRegularOfDegree d) {x y : V}
    (hxy : G.Adj x y) :
    (exclNeighborLeft G x y).card = (exclNeighborRight G x y).card := by
  rw [card_exclNeighborLeft_eq hd hxy, card_exclNeighborRight_eq hd hxy]

end CoreCardinalities

section SRGCoreNeighborhood

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n d α β : ℕ}

/-- Every strongly regular graph with `1 ≤ β` has extended diameter at most `2`. -/
theorem ediam_le_two_of_isSRGWith (hG : G.IsSRGWith n d α β) (hβ : 1 ≤ β) : G.ediam ≤ 2 := by
  refine ediam_le_of_edist_le fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : G.Adj u v
    · rw [SimpleGraph.edist_eq_one_iff_adj.2 hadj]; norm_num
    · obtain ⟨⟨w, hwu, hwv⟩⟩ := Fintype.card_pos_iff.mp (by rw [hG.of_not_adj huv hadj]; omega)
      have hwu' : G.Adj u w := hwu; have hwv' : G.Adj w v := hwv.symm
      exact (Walk.cons hwu' (Walk.cons hwv' Walk.nil)).edist_le.trans_eq (by simp)

/-- Every strongly regular graph with `1 ≤ β` containing at least one edge is connected. -/
theorem connected_of_isSRGWith_of_adj (hG : G.IsSRGWith n d α β) (hβ : 1 ≤ β) {x y : V}
    (hxy : G.Adj x y) : G.Connected := by
  have : Nonempty V := ⟨x⟩
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = y
  · subst huv
    exact hxy.symm.reachable.trans (SimpleGraph.reachable_of_edist_ne_top
      (ne_top_of_le_ne_top (by simp) (edist_le_ediam.trans (ediam_le_two_of_isSRGWith hG hβ))))
  · exact SimpleGraph.reachable_of_edist_ne_top
      (ne_top_of_le_ne_top (by simp) (edist_le_ediam.trans (ediam_le_two_of_isSRGWith hG hβ)))

/-- Every strongly regular graph with `1 ≤ β` containing an edge `G.Adj x y` satisfies
`G.ediam ≤ 2`. -/
theorem ediam_le_two_of_isSRGWith_of_adj (hG : G.IsSRGWith n d α β) (hβ : 1 ≤ β) {x y : V}
    (hxy : G.Adj x y) : G.ediam ≤ 2 := by
  refine ediam_le_of_edist_le fun u v ↦ ?_
  by_cases huv : u = x ∧ v = y
  · rw [huv.1, huv.2, SimpleGraph.edist_eq_one_iff_adj.2 hxy]; norm_num
  · exact edist_le_ediam.trans (ediam_le_two_of_isSRGWith hG hβ)

section DecidableEqV

variable [DecidableEq V]

/-- Across any edge `G.Adj x y` of `G.IsSRGWith n d α β`, `(triangleSet G x y).card = α`. -/
theorem card_triangleSet (hG : G.IsSRGWith n d α β) {x y : V} (hxy : G.Adj x y) :
    (triangleSet G x y).card = α := by
  rw [triangleSet_def, G.card_neighborFinset_inter_eq_card_commonNeighbors, hG.of_adj x y hxy]

/-- Across any edge `G.Adj x y` of `G.IsSRGWith n d α β`,
`(exclNeighborLeft G x y).card = d - α - 1`. -/
theorem card_exclNeighborLeft (hG : G.IsSRGWith n d α β) {x y : V} (hxy : G.Adj x y) :
    (exclNeighborLeft G x y).card = d - α - 1 := by
  rw [card_exclNeighborLeft_eq hG.regular hxy, card_triangleSet hG hxy]

/-- Across any edge `G.Adj x y` of `G.IsSRGWith n d α β`,
`(exclNeighborRight G x y).card = d - α - 1`. -/
theorem card_exclNeighborRight (hG : G.IsSRGWith n d α β) {x y : V} (hxy : G.Adj x y) :
    (exclNeighborRight G x y).card = d - α - 1 := by
  rw [card_exclNeighborRight_eq hG.regular hxy, card_triangleSet hG hxy]

/-- Across any edge `G.Adj x y` of a strongly regular graph with `1 ≤ β`,
`coreNeighborhood G x y = Finset.univ`. -/
theorem coreNeighborhood_eq_univ (hG : G.IsSRGWith n d α β) (hβ : 1 ≤ β) {x y : V}
    (hxy : G.Adj x y) : coreNeighborhood G x y = Finset.univ := by
  have hdiam := ediam_le_two_of_isSRGWith hG hβ
  ext z; simp only [mem_coreNeighborhood_iff G hxy, Finset.mem_univ, iff_true]
  exact ⟨edist_le_ediam.trans hdiam, edist_le_ediam.trans hdiam⟩

end DecidableEqV

/-- Additive cardinality identity `(pentagonSet G x y).card + 2 * d = n + α` across any edge
`G.Adj x y` of `G.IsSRGWith n d α β` with `1 ≤ β`. -/
theorem card_pentagonSet_add_two_mul (hG : G.IsSRGWith n d α β) (hβ : 1 ≤ β) {x y : V}
    (hxy : G.Adj x y) : (pentagonSet G x y).card + 2 * d = n + α := by
  classical
  have huniv := congrArg Finset.card (coreNeighborhood_eq_univ hG hβ hxy)
  rw [coreNeighborhood_def, Finset.card_univ, hG.card,
    card_union_six_of_pairwise (pairwise_disjoint_coreNeighborhoodParts G hxy),
    Finset.card_singleton, Finset.card_singleton, card_triangleSet hG hxy] at huniv
  have hL := degree_eq_card_exclNeighborLeft_add G hxy
  rw [hG.regular x, card_triangleSet hG hxy] at hL
  have hR := degree_eq_card_exclNeighborRight_add G hxy
  rw [hG.regular y, card_triangleSet hG hxy] at hR
  omega

/-- Repaired cardinality formula `(pentagonSet G x y).card = n + α - 2 * d` across any edge
`G.Adj x y` of `G.IsSRGWith n d α β` with `1 ≤ β`. -/
theorem card_pentagonSet (hG : G.IsSRGWith n d α β) (hβ : 1 ≤ β) {x y : V} (hxy : G.Adj x y) :
    (pentagonSet G x y).card = n + α - 2 * d := by
  have h := card_pentagonSet_add_two_mul hG hβ hxy; omega

/-- Integer-valued repaired cardinality formula
`((pentagonSet G x y).card : ℤ) = (n : ℤ) - 2 * (d : ℤ) + (α : ℤ)` across `G.Adj x y`. -/
theorem card_pentagonSet_int (hG : G.IsSRGWith n d α β) (hβ : 1 ≤ β) {x y : V} (hxy : G.Adj x y) :
    ((pentagonSet G x y).card : ℤ) = (n : ℤ) - 2 * (d : ℤ) + (α : ℤ) := by
  have h : (((pentagonSet G x y).card + 2 * d : ℕ) : ℤ) = ((n + α : ℕ) : ℤ) := by
    exact_mod_cast card_pentagonSet_add_two_mul hG hβ hxy
  push_cast at h; linarith

end SRGCoreNeighborhood

/-! ### 2. Explicit Transport Coupling and Kantorovich Potential for Maximum Matchings -/

section MatchingCurvatureFormula

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_dite_equiv_eq {S R : Finset V} (e : S ≃ R) (c0 : ℝ) (w : V) :
    ∑ v, (if hv : v ∈ S then (if w = (e ⟨v, hv⟩).1 then c0 else 0) else 0) =
      if w ∈ R then c0 else 0 := by
  by_cases hwR : w ∈ R
  · let v₀ : S := e.symm ⟨w, hwR⟩
    have hterm : ∀ v : V, (if hv : v ∈ S then (if w = (e ⟨v, hv⟩).1 then c0 else 0) else 0) =
        if v = v₀.1 then c0 else 0 := fun v ↦ by
      by_cases hvS : v ∈ S
      · simp only [hvS, ↓reduceDIte]
        have heq_iff : (w = (e ⟨v, hvS⟩).1) ↔ (v = v₀.1) := ⟨fun hw_eq ↦ congrArg Subtype.val
          ((e.injective (by rw [e.apply_symm_apply]; exact Subtype.ext hw_eq.symm)) :
            (⟨v, hvS⟩ : S) = v₀),
          fun hv_eq ↦ by subst hv_eq; change w = (e (e.symm ⟨w, hwR⟩)).1; rw [e.apply_symm_apply]⟩
        simp [heq_iff]
      · simp [hvS, show v ≠ v₀.1 from fun h ↦ hvS (h ▸ v₀.2)]
    simp_rw [hterm]; simp [hwR]
  · have hterm : ∀ v : V, (if hv : v ∈ S then (if w = (e ⟨v, hv⟩).1 then c0 else 0) else 0) =
        0 := fun v ↦ by
      by_cases hvS : v ∈ S
      · simp [hvS, show w ≠ (e ⟨v, hvS⟩).1 from fun h ↦ hwR (h ▸ (e ⟨v, hvS⟩).2)]
      · simp [hvS]
    simp_rw [hterm]; simp [hwR]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **explicit transport plan** associated to an edge `x ~ y` of a `d`-regular graph, a
matched-vertex pairing `eM : Mx ≃ My`, and a `2`-step unmatched-vertex pairing `eU : Ux ≃ Uy`. -/
noncomputable def matchingTransportPlan (x y : V) (d : ℕ) {Mx My Ux Uy : Finset V} (eM : Mx ≃ My)
    (eU : Ux ≃ Uy) (v w : V) : ℝ :=
  (if v = x ∧ w = y then 1 / 2 - 1 / (2 * (d : ℝ)) else 0) +
    (if v = w ∧ v ∈ insert x (insert y (triangleSet G x y)) then 1 / (2 * (d : ℝ)) else 0) +
    (if hv : v ∈ Mx then if w = (eM ⟨v, hv⟩).1 then 1 / (2 * (d : ℝ)) else 0 else 0) +
    (if hv : v ∈ Ux then if w = (eU ⟨v, hv⟩).1 then 1 / (2 * (d : ℝ)) else 0 else 0)

/-- Unapplied definitional equation for `matchingTransportPlan`. -/
theorem matchingTransportPlan_def (x y : V) (d : ℕ) {Mx My Ux Uy : Finset V} (eM : Mx ≃ My)
    (eU : Ux ≃ Uy) :
    matchingTransportPlan G x y d eM eU = fun v w ↦
      (if v = x ∧ w = y then 1 / 2 - 1 / (2 * (d : ℝ)) else 0) +
        (if v = w ∧ v ∈ insert x (insert y (triangleSet G x y)) then 1 / (2 * (d : ℝ)) else 0) +
        (if hv : v ∈ Mx then if w = (eM ⟨v, hv⟩).1 then 1 / (2 * (d : ℝ)) else 0 else 0) +
        (if hv : v ∈ Ux then if w = (eU ⟨v, hv⟩).1 then 1 / (2 * (d : ℝ)) else 0 else 0) := by rfl

/-- Pointwise evaluation of `matchingTransportPlan`. -/
@[simp, grind =]
theorem matchingTransportPlan_apply (x y : V) (d : ℕ) {Mx My Ux Uy : Finset V} (eM : Mx ≃ My)
    (eU : Ux ≃ Uy) (v w : V) :
    matchingTransportPlan G x y d eM eU v w =
      (if v = x ∧ w = y then 1 / 2 - 1 / (2 * (d : ℝ)) else 0) +
        (if v = w ∧ v ∈ insert x (insert y (triangleSet G x y)) then 1 / (2 * (d : ℝ)) else 0) +
        (if hv : v ∈ Mx then if w = (eM ⟨v, hv⟩).1 then 1 / (2 * (d : ℝ)) else 0 else 0) +
        (if hv : v ∈ Ux then if w = (eU ⟨v, hv⟩).1 then 1 / (2 * (d : ℝ)) else 0 else 0) := by rfl

/-- The **explicit Kantorovich potential** associated to an edge `x ~ y` and an edge matching `M`
between `N_x` and `N_y`: assigns `1` to `x` and `N_x \ A_{N_y}(N_x)`, `-1` to `A_{N_y}(N_y)`, and
`0` elsewhere. -/
noncomputable def matchingKantorovichPotential (x y : V) (M : Finset (Sym2 V)) (z : V) : ℝ :=
  if z = x ∨ z ∈ exclNeighborLeft G x y \
      altReachable (G.between (exclNeighborLeft G x y : Set V)
        (exclNeighborRight G x y : Set V)) M
        (exclNeighborRight G x y) (exclNeighborLeft G x y) then 1
  else if z ∈ altReachable
      (G.between (exclNeighborLeft G x y : Set V) (exclNeighborRight G x y : Set V))
      M (exclNeighborRight G x y) (exclNeighborRight G x y) then -1 else 0

/-- Unapplied definitional equation for `matchingKantorovichPotential`. -/
theorem matchingKantorovichPotential_def (x y : V) (M : Finset (Sym2 V)) :
    matchingKantorovichPotential G x y M = fun z ↦
      if z = x ∨ z ∈ exclNeighborLeft G x y \
          altReachable (G.between (exclNeighborLeft G x y : Set V)
            (exclNeighborRight G x y : Set V)) M
            (exclNeighborRight G x y) (exclNeighborLeft G x y) then 1
      else if z ∈ altReachable
          (G.between (exclNeighborLeft G x y : Set V) (exclNeighborRight G x y : Set V)) M
          (exclNeighborRight G x y) (exclNeighborRight G x y) then -1 else 0 := by rfl

/-- Pointwise evaluation of `matchingKantorovichPotential`. -/
@[simp, grind =]
theorem matchingKantorovichPotential_apply (x y : V) (M : Finset (Sym2 V)) (z : V) :
    matchingKantorovichPotential G x y M z =
      if z = x ∨ z ∈ exclNeighborLeft G x y \
          altReachable (G.between (exclNeighborLeft G x y : Set V)
            (exclNeighborRight G x y : Set V)) M
            (exclNeighborRight G x y) (exclNeighborLeft G x y) then 1
      else if z ∈ altReachable
          (G.between (exclNeighborLeft G x y : Set V) (exclNeighborRight G x y : Set V)) M
          (exclNeighborRight G x y) (exclNeighborRight G x y) then -1 else 0 := by rfl

end MatchingCurvatureFormula

section MatchingCurvatureProofs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma lazyWalkMass_half_eq_ite {d : ℕ} (hd : G.IsRegularOfDegree d) {u w : V}
    (huw : G.Adj u w) {Mx : Finset V} (hMx : Mx ⊆ exclNeighborLeft G u w) (z : V) :
    (if z = u then 1 / 2 - 1 / (2 * (d : ℝ)) else 0) +
      (if z ∈ insert u (insert w (triangleSet G u w)) then 1 / (2 * (d : ℝ)) else 0) +
      (if z ∈ Mx then 1 / (2 * (d : ℝ)) else 0) +
      (if z ∈ exclNeighborLeft G u w \ Mx then 1 / (2 * (d : ℝ)) else 0) =
    lazyWalkMass G (1 / 2) u z := by
  let C : Finset V := insert u (insert w (triangleSet G u w)); let Nx := exclNeighborLeft G u w
  by_cases hzu : z = u
  · subst hzu
    have hzC : z ∈ C := by simp [C]
    have hzNotNx : z ∉ Nx := by simp [Nx]
    have hzMx : z ∉ Mx := fun h ↦ hzNotNx (hMx h)
    have hzUx : z ∉ Nx \ Mx := fun h ↦ hzNotNx (Finset.sdiff_subset h)
    simp only [↓reduceIte, C, Nx, hzC, hzMx, hzUx, lazyWalkMass_self]; ring
  · by_cases hzC : z ∈ C
    · have hz_core : z = w ∨ z ∈ triangleSet G u w := by simpa [C, hzu] using hzC
      have hzNotNx : z ∉ Nx := hz_core.elim (fun h ↦ by subst h; simp [Nx])
        (fun hzT ↦ Finset.disjoint_right.mp (disjoint_exclNeighborLeft_triangleSet G u w) hzT)
      have hzMx : z ∉ Mx := fun h ↦ hzNotNx (hMx h)
      have hzUx : z ∉ Nx \ Mx := fun h ↦ hzNotNx (Finset.sdiff_subset h)
      have huz : G.Adj u z := hz_core.elim (fun h ↦ h ▸ huw)
        (fun hzT ↦ ((mem_triangleSet_iff G).1 hzT).1)
      simp only [hzu, ↓reduceIte, C, Nx, hzC, hzMx, hzUx,
        lazyWalkMass_of_adj G (1 / 2) huz, hd.degree_eq u]; ring
    · by_cases hzNx : z ∈ Nx
      · have huz : G.Adj u z := ((mem_exclNeighborLeft_iff G).1 hzNx).1
        by_cases hzMx : z ∈ Mx
        · have hzUx : z ∉ Nx \ Mx := fun h ↦ (Finset.mem_sdiff.mp h).2 hzMx
          simp only [hzu, ↓reduceIte, C, Nx, hzC, hzMx, hzUx,
            lazyWalkMass_of_adj G (1 / 2) huz, hd.degree_eq u]; ring
        · have hzUx : z ∈ Nx \ Mx := Finset.mem_sdiff.mpr ⟨hzNx, hzMx⟩
          simp only [hzu, ↓reduceIte, C, Nx, hzC, hzMx, hzUx,
            lazyWalkMass_of_adj G (1 / 2) huz, hd.degree_eq u]; ring
      · have hzMx : z ∉ Mx := fun h ↦ hzNx (hMx h)
        have hzUx : z ∉ Nx \ Mx := fun h ↦ hzNx (Finset.sdiff_subset h)
        have hnadj : ¬ G.Adj u z := fun hadj ↦ by
          have hmem := (G.mem_neighborFinset u z).mpr hadj
          rw [neighborFinset_eq_exclNeighborLeft_union G huw] at hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact (Finset.mem_union.mp h1).elim hzNx (fun hT ↦ hzC (by simp [C, hT]))
          · exact hzC (by simp [C, Finset.mem_singleton.mp h2])
        simp only [hzu, ↓reduceIte, C, Nx, hzC, hzMx, hzUx,
          lazyWalkMass_of_ne_of_not_adj G (1 / 2) hzu hnadj]; ring

/-- On a `d`-regular graph across an edge `G.Adj x y`, `matchingTransportPlan G x y d eM eU` is a
valid discrete coupling between `lazyWalkMass G (1 / 2) x` and `lazyWalkMass G (1 / 2) y` whenever
`Mx ⊆ exclNeighborLeft G x y` and `My ⊆ exclNeighborRight G x y`. -/
theorem isDiscreteCoupling_matchingTransportPlan {d : ℕ} (hd : G.IsRegularOfDegree d)
    {x y : V} (hxy : G.Adj x y) {Mx My : Finset V} (hMx : Mx ⊆ exclNeighborLeft G x y)
    (hMy : My ⊆ exclNeighborRight G x y) (eM : Mx ≃ My)
    (eU : ↥(exclNeighborLeft G x y \ Mx) ≃ ↥(exclNeighborRight G x y \ My)) :
    MeasureTheory.IsDiscreteCoupling (lazyWalkMass G (1 / 2) x) (lazyWalkMass G (1 / 2) y)
      (matchingTransportPlan G x y d eM eU) := by
  have hd_pos : 0 < d := by rw [← hd.degree_eq x]; exact G.degree_pos_of_adj hxy
  have h1_le_d : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
  have hc0 : 0 ≤ (1 / (2 * (d : ℝ))) := by positivity
  have hex : 0 ≤ 1 / 2 - 1 / (2 * (d : ℝ)) := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨fun v w ↦ ?_, fun v ↦ ?_, fun w ↦ ?_⟩
  · rw [matchingTransportPlan_apply]
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · split_ifs <;> [exact hex; exact le_rfl]
    · split_ifs <;> [exact hc0; exact le_rfl]
    · split_ifs <;> [exact hc0; exact le_rfl; exact le_rfl]
    · split_ifs <;> [exact hc0; exact le_rfl; exact le_rfl]
  · simp_rw [matchingTransportPlan_apply, Finset.sum_add_distrib]
    have h1 : ∑ w, (if v = x ∧ w = y then 1 / 2 - 1 / (2 * (d : ℝ)) else 0) =
        if v = x then 1 / 2 - 1 / (2 * (d : ℝ)) else 0 := by by_cases hv : v = x <;> simp [hv]
    have h2 : ∑ w, (if v = w ∧ v ∈ insert x (insert y (triangleSet G x y)) then
        1 / (2 * (d : ℝ)) else 0) =
        if v ∈ insert x (insert y (triangleSet G x y)) then 1 / (2 * (d : ℝ)) else 0 := by
      by_cases hv : v ∈ insert x (insert y (triangleSet G x y)) <;> simp [hv]
    have h3 : ∑ w, (if hv : v ∈ Mx then if w = (eM ⟨v, hv⟩).1 then 1 / (2 * (d : ℝ)) else 0
        else 0) = if v ∈ Mx then 1 / (2 * (d : ℝ)) else 0 := by by_cases hv : v ∈ Mx <;> simp [hv]
    have h4 : ∑ w, (if hv : v ∈ exclNeighborLeft G x y \ Mx then
        if w = (eU ⟨v, hv⟩).1 then 1 / (2 * (d : ℝ)) else 0 else 0) =
        if v ∈ exclNeighborLeft G x y \ Mx then 1 / (2 * (d : ℝ)) else 0 := by
      by_cases hv : v ∈ exclNeighborLeft G x y \ Mx <;> simp [hv]
    rw [h1, h2, h3, h4]; exact lazyWalkMass_half_eq_ite hd hxy hMx v
  · simp_rw [matchingTransportPlan_apply, Finset.sum_add_distrib]
    have h1 : ∑ v, (if v = x ∧ w = y then 1 / 2 - 1 / (2 * (d : ℝ)) else 0) =
        if w = y then 1 / 2 - 1 / (2 * (d : ℝ)) else 0 := by by_cases hw : w = y <;> simp [hw]
    have h2 : ∑ v, (if v = w ∧ v ∈ insert x (insert y (triangleSet G x y)) then
        1 / (2 * (d : ℝ)) else 0) =
        if w ∈ insert x (insert y (triangleSet G x y)) then 1 / (2 * (d : ℝ)) else 0 := by
      have hterm : ∀ v : V, (if v = w ∧ v ∈ insert x (insert y (triangleSet G x y)) then
          1 / (2 * (d : ℝ)) else 0) = if v = w then (if w ∈ insert x (insert y
            (triangleSet G x y)) then 1 / (2 * (d : ℝ)) else 0) else 0 := fun v ↦ by
        by_cases hvw : v = w
        · subst hvw; by_cases hw : v ∈ insert x (insert y (triangleSet G x y)) <;> simp [hw]
        · simp [hvw]
      simp_rw [hterm]; simp
    rw [h1, h2, sum_dite_equiv_eq eM, sum_dite_equiv_eq eU]
    have hC_eq : insert x (insert y (triangleSet G x y)) =
        insert y (insert x (triangleSet G y x)) := by
      ext z; simp only [Finset.mem_insert, triangleSet_comm G x y]; tauto
    have hNy_eq := exclNeighborRight_eq_exclNeighborLeft_swap G x y
    rw [hC_eq, show exclNeighborRight G x y \ My = exclNeighborLeft G y x \ My by rw [hNy_eq]]
    exact lazyWalkMass_half_eq_ite hd hxy.symm (hNy_eq ▸ hMy) w

omit [DecidableRel G.Adj] in
private lemma sum_dist_dite_equiv {S R : Finset V} (e : S ≃ R) {k : ℕ}
    (hdist : ∀ u : S, G.dist u.1 (e u).1 = k) (c0 : ℝ) (v : V) :
    ∑ w, (G.dist v w : ℝ) * (if hv : v ∈ S then if w = (e ⟨v, hv⟩).1 then c0 else 0 else 0) =
      if v ∈ S then (k : ℝ) * c0 else 0 := by
  by_cases hvS : v ∈ S
  · simp only [hvS, ↓reduceDIte]
    have hterm : ∀ w : V, (G.dist v w : ℝ) * (if w = (e ⟨v, hvS⟩).1 then c0 else 0) =
        if w = (e ⟨v, hvS⟩).1 then (k : ℝ) * c0 else 0 := fun w ↦ by
      by_cases hw : w = (e ⟨v, hvS⟩).1 <;> [subst hw; skip] <;> simp [*, hdist ⟨v, hvS⟩]
    rw [Finset.sum_congr rfl fun w _ ↦ hterm w]; simp
  · simp [hvS]

/-- **Transport-plan lower bound on `condensedRicci`** for `d`-regular graphs of diameter at most
`2`. -/
theorem le_condensedRicci_of_isRegularOfDegree_of_ediam_le_two {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hdiam : G.ediam ≤ 2) {x y : V} (hxy : G.Adj x y)
    {M : Finset (Sym2 V)}
    (hM : IsMaxEdgeMatching (G.between (exclNeighborLeft G x y : Set V)
      (exclNeighborRight G x y : Set V)) M) :
    (((triangleSet G x y).card : ℝ) + 2) / (d : ℝ) -
        (((exclNeighborLeft G x y).card : ℝ) - (M.card : ℝ)) / (d : ℝ) ≤
      condensedRicci G x y := by
  have : Nonempty V := ⟨x⟩
  have hconn : G.Connected := G.connected_of_ediam_ne_top (ne_top_of_le_ne_top (by simp) hdiam)
  have hd_pos : 0 < d := by rw [← hd.degree_eq x]; exact G.degree_pos_of_adj hxy
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
  let Nx := exclNeighborLeft G x y; let Ny := exclNeighborRight G x y
  let H := G.between (Nx : Set V) (Ny : Set V)
  have hdisj : Disjoint Nx Ny := disjoint_exclNeighborLeft_exclNeighborRight G x y
  have hbip : ∀ u v, H.Adj u v → (u ∈ Nx ∧ v ∈ Ny) ∨ (u ∈ Ny ∧ v ∈ Nx) :=
    fun _ _ h ↦ by simpa only [SetLike.mem_coe] using (between_adj.mp h).2
  let Mx := Nx.filter fun v ↦ ∃ e ∈ M, v ∈ e
  let My := Ny.filter fun v ↦ ∃ e ∈ M, v ∈ e
  let Ux := Nx \ Mx; let Uy := Ny \ My
  have hMx_sub : Mx ⊆ Nx := Finset.filter_subset _ _
  have hMy_sub : My ⊆ Ny := Finset.filter_subset _ _
  have hMx_card : Mx.card = M.card := by
    convert card_filter_matched_left_eq hdisj hbip hM.isMatchingSet
  have hMy_card : My.card = M.card := by
    convert card_filter_matched_right_eq hdisj hbip hM.isMatchingSet
  have hNxNy_card : Nx.card = Ny.card := card_exclNeighborLeft_eq_right hd hxy
  have hUxUy_card : Ux.card = Uy.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hMx_sub
    have h2 := Finset.card_sdiff_add_card_eq_card hMy_sub
    change Ux.card + Mx.card = Nx.card at h1; change Uy.card + My.card = Ny.card at h2; omega
  obtain ⟨eM₀, heM₀⟩ := exists_equiv_matched_of_isMatchingSet hdisj hbip hM.isMatchingSet
  let eM : Mx ≃ My :=
    (Equiv.subtypeEquivRight fun v ↦ by simp [Mx]).trans
      (eM₀.trans (Equiv.subtypeEquivRight fun v ↦ by simp [My]))
  have heM : ∀ u : Mx, s(u.1, (eM u).1) ∈ M := fun u ↦
    heM₀ ⟨u.1, by simp only [Finset.mem_filter]; exact Finset.mem_filter.mp u.2⟩
  let eU : Ux ≃ Uy := Fintype.equivOfCardEq (by simp [hUxUy_card])
  have hmat_dist : ∀ u : Mx, G.dist u.1 (eM u).1 = 1 := fun u ↦
    SimpleGraph.dist_eq_one_iff_adj.2
      (between_adj.mp (adj_of_mem_of_isMatchingSet hM.isMatchingSet (heM u))).1
  have hunm_dist : ∀ u : Ux, G.dist u.1 (eU u).1 = 2 := fun u ↦ by
    have huNx : u.1 ∈ Nx := (Finset.mem_sdiff.mp u.2).1
    have hvNy : (eU u).1 ∈ Ny := (Finset.mem_sdiff.mp (eU u).2).1
    have hne : u.1 ≠ (eU u).1 := fun h ↦ Finset.disjoint_left.mp hdisj huNx (h ▸ hvNy)
    have hnadj : ¬ G.Adj u.1 (eU u).1 := fun hadj ↦ by
      have huNot : ¬ (∃ e ∈ M, u.1 ∈ e) := fun hm ↦
        (Finset.mem_sdiff.mp u.2).2 (Finset.mem_filter.mpr ⟨huNx, hm⟩)
      have hvNot : ¬ (∃ e ∈ M, (eU u).1 ∈ e) := fun hm ↦
        (Finset.mem_sdiff.mp (eU u).2).2 (Finset.mem_filter.mpr ⟨hvNy, hm⟩)
      have hadjH : H.Adj u.1 (eU u).1 :=
        between_adj.mpr ⟨hadj, Or.inl ⟨SetLike.mem_coe.mpr huNx, SetLike.mem_coe.mpr hvNy⟩⟩
      exact (isMaxEdgeMatching_iff_no_nontrivial_augmentingPath hM.isMatchingSet).mp hM
        ⟨u.1, (eU u).1, hadjH.toWalk, IsAugmentingPath.of_adj hadjH huNot hvNot, by simp⟩
    have hgt1 : 1 < G.dist u.1 (eU u).1 := hconn.one_lt_dist_of_ne_of_not_adj hne hnadj
    have hed : G.edist u.1 (eU u).1 ≤ 2 := edist_le_ediam.trans hdiam
    rw [← (hconn u.1 (eU u).1).coe_dist_eq_edist] at hed
    have hle2 : G.dist u.1 (eU u).1 ≤ 2 := by exact_mod_cast hed
    omega
  let c0 : ℝ := 1 / (2 * (d : ℝ)); let ξ := matchingTransportPlan G x y d eM eU
  have hP := isDiscreteCoupling_matchingTransportPlan hd hxy hMx_sub hMy_sub eM eU
  have hcost_row : ∀ v : V, ∑ w, (G.dist v w : ℝ) * ξ v w =
      (if v = x then 1 / 2 - c0 else 0) + (if v ∈ Mx then c0 else 0) +
      (if v ∈ Ux then 2 * c0 else 0) := fun v ↦ by
    simp_rw [ξ, matchingTransportPlan_apply]; simp only [mul_add, Finset.sum_add_distrib]
    have h1 : ∑ w, (G.dist v w : ℝ) * (if v = x ∧ w = y then 1 / 2 - c0 else 0) =
        if v = x then 1 / 2 - c0 else 0 := by
      by_cases hvx : v = x
      · subst hvx
        have hterm : ∀ w : V, (G.dist v w : ℝ) * (if v = v ∧ w = y then 1 / 2 - c0 else 0) =
            if w = y then 1 / 2 - c0 else 0 := fun w ↦ by
          by_cases hwy : w = y <;> simp [hwy, SimpleGraph.dist_eq_one_iff_adj.2 hxy]
        rw [Finset.sum_congr rfl fun w _ ↦ hterm w]; simp
      · simp [hvx]
    have h2 : ∑ w, (G.dist v w : ℝ) *
        (if v = w ∧ v ∈ insert x (insert y (triangleSet G x y)) then c0 else 0) = 0 :=
      Finset.sum_eq_zero fun w _ ↦ by by_cases hvw : v = w <;> simp [hvw]
    change _ + _ + _ + _ = _
    rw [h1, h2, sum_dist_dite_equiv eM hmat_dist c0 v, sum_dist_dite_equiv eU hunm_dist c0 v]
    by_cases hv : v ∈ Ux <;> simp [Mx, hv]
  have hcost : ∑ v, ∑ w, (G.dist v w : ℝ) * ξ v w =
      (1 / 2 - c0) + (M.card : ℝ) * c0 + ((Nx.card : ℝ) - (M.card : ℝ)) * (2 * c0) := by
    simp_rw [hcost_row, Finset.sum_add_distrib]
    have hsum1 : ∑ v : V, (if v = x then 1 / 2 - c0 else 0) = 1 / 2 - c0 := by simp
    have hsum2 : ∑ v : V, (if v ∈ Mx then c0 else 0) = (Mx.card : ℝ) * c0 := by simp
    have hsum3 : ∑ v : V, (if v ∈ Ux then 2 * c0 else 0) = (Ux.card : ℝ) * (2 * c0) := by simp
    have hUx_real : (Ux.card : ℝ) = (Nx.card : ℝ) - (M.card : ℝ) := by
      have h1 := Finset.card_sdiff_add_card_eq_card hMx_sub
      change Ux.card + Mx.card = Nx.card at h1; rw [hMx_card] at h1
      have h1r : ((Ux.card + M.card : ℕ) : ℝ) = (Nx.card : ℝ) := by exact_mod_cast h1
      push_cast at h1r; linarith
    rw [hsum1, hsum2, hsum3, hMx_card, hUx_real]
  have hdeg_real : (d : ℝ) = (Nx.card : ℝ) + ((triangleSet G x y).card : ℝ) + 1 := by
    have hdeg := degree_eq_card_exclNeighborLeft_add G hxy; rw [hd.degree_eq x] at hdeg
    exact_mod_cast hdeg
  have hlb := le_condensedRicci_of_isDiscreteCoupling G hconn hxy hP; rw [hcost] at hlb
  have halg : 2 * (1 - ((1 / 2 - c0) + (M.card : ℝ) * c0 +
      ((Nx.card : ℝ) - (M.card : ℝ)) * (2 * c0))) =
      (((triangleSet G x y).card : ℝ) + 2) / (d : ℝ) -
        ((Nx.card : ℝ) - (M.card : ℝ)) / (d : ℝ) := by
    dsimp [c0]; field_simp [hd_real.ne']; linarith
  linarith

/-- **Transport-plan lower bound on `condensedRicci`** for strongly regular graphs with `1 ≤ β`. -/
theorem le_condensedRicci_of_isMaxEdgeMatching {n d α β : ℕ} (hG : G.IsSRGWith n d α β)
    (hβ : 1 ≤ β) {x y : V} (hxy : G.Adj x y) {M : Finset (Sym2 V)}
    (hM : IsMaxEdgeMatching (G.between (exclNeighborLeft G x y : Set V)
      (exclNeighborRight G x y : Set V)) M) :
    ((α : ℝ) + 2) / (d : ℝ) -
        (((exclNeighborLeft G x y).card : ℝ) - (M.card : ℝ)) / (d : ℝ) ≤
      condensedRicci G x y := by
  rw [← card_triangleSet hG hxy]
  exact le_condensedRicci_of_isRegularOfDegree_of_ediam_le_two hG.regular
    (ediam_le_two_of_isSRGWith hG hβ) hxy hM

/-- When `M` is a maximum edge matching between `exclNeighborLeft G x y` and
`exclNeighborRight G x y`, `matchingKantorovichPotential G x y M` is `1`-Lipschitz. -/
theorem abs_sub_matchingKantorovichPotential_le_one {x y : V} {M : Finset (Sym2 V)}
    (hM : IsMaxEdgeMatching (G.between (exclNeighborLeft G x y : Set V)
      (exclNeighborRight G x y : Set V)) M) {u v : V} (huv : G.Adj u v) :
    |matchingKantorovichPotential G x y M u - matchingKantorovichPotential G x y M v| ≤ 1 := by
  let Nx := exclNeighborLeft G x y; let Ny := exclNeighborRight G x y
  let H := G.between (Nx : Set V) (Ny : Set V)
  have hdisj : Disjoint Ny Nx := (disjoint_exclNeighborLeft_exclNeighborRight G x y).symm
  have hbip : ∀ a b, H.Adj a b → (a ∈ Ny ∧ b ∈ Nx) ∨ (a ∈ Nx ∧ b ∈ Ny) :=
    fun _ _ h ↦ by simpa only [SetLike.mem_coe] using (between_adj.mp h).2.symm
  let f := matchingKantorovichPotential G x y M
  have hf_not : ∀ a b : V, G.Adj a b → ¬ (f a = 1 ∧ f b = -1) := by
    intro a b hab ⟨ha1, hb1⟩
    have hbAy : b ∈ altReachable H M Ny Ny := by
      simp only [f, matchingKantorovichPotential_apply] at hb1
      split_ifs at hb1 with h1 h2 <;> norm_num at hb1; exact h2
    have hbNy : b ∈ Ny := altReachable_subset hbAy
    have ha_cases : a = x ∨ a ∈ Nx \ altReachable H M Ny Nx := by
      simp only [f, matchingKantorovichPotential_apply] at ha1
      split_ifs at ha1 with h1 <;> norm_num at ha1; exact h1
    rcases ha_cases with rfl | haBx
    · exact ((mem_exclNeighborRight_iff G).1 hbNy).2.1 hab
    · have haNx : a ∈ Nx := (Finset.mem_sdiff.mp haBx).1
      have hadjH : H.Adj b a :=
        between_adj.mpr ⟨hab.symm, Or.inr ⟨SetLike.mem_coe.mpr hbNy, SetLike.mem_coe.mpr haNx⟩⟩
      exact (Finset.mem_sdiff.mp haBx).2
        (mem_altReachable_of_adj_of_mem_altReachable hdisj hbip hM hbAy haNx hadjH)
  have hvals : ∀ z : V, f z = 1 ∨ f z = -1 ∨ f z = 0 := fun z ↦ by
    simp only [f, matchingKantorovichPotential_apply]; split_ifs <;> simp
  change |f u - f v| ≤ 1
  rcases hvals u with hu | hu | hu <;> rcases hvals v with hv | hv | hv
  · rw [hu, hv]; norm_num
  · exact absurd ⟨hu, hv⟩ (hf_not u v huv)
  · rw [hu, hv]; norm_num
  · exact absurd ⟨hv, hu⟩ (hf_not v u huv.symm)
  all_goals rw [hu, hv]; norm_num

/-- **Kantorovich-potential upper bound on `condensedRicci`** for `d`-regular graphs of diameter at
most `2`. -/
theorem condensedRicci_le_of_isRegularOfDegree_of_ediam_le_two {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hdiam : G.ediam ≤ 2) {x y : V} (hxy : G.Adj x y)
    {M : Finset (Sym2 V)}
    (hM : IsMaxEdgeMatching (G.between (exclNeighborLeft G x y : Set V)
      (exclNeighborRight G x y : Set V)) M) :
    condensedRicci G x y ≤
      (((triangleSet G x y).card : ℝ) + 2) / (d : ℝ) -
        (((exclNeighborLeft G x y).card : ℝ) - (M.card : ℝ)) / (d : ℝ) := by
  have : Nonempty V := ⟨x⟩
  have hconn : G.Connected := G.connected_of_ediam_ne_top (ne_top_of_le_ne_top (by simp) hdiam)
  have hd_pos : 0 < d := by rw [← hd.degree_eq x]; exact G.degree_pos_of_adj hxy
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
  let Nx := exclNeighborLeft G x y; let Ny := exclNeighborRight G x y
  let H := G.between (Nx : Set V) (Ny : Set V)
  have hdisj : Disjoint Ny Nx := (disjoint_exclNeighborLeft_exclNeighborRight G x y).symm
  have hbip : ∀ u v, H.Adj u v → (u ∈ Ny ∧ v ∈ Nx) ∨ (u ∈ Nx ∧ v ∈ Ny) :=
    fun _ _ h ↦ by simpa only [SetLike.mem_coe] using (between_adj.mp h).2.symm
  let Ax := altReachable H M Ny Nx; let Ay := altReachable H M Ny Ny; let Bx := Nx \ Ax
  let f := matchingKantorovichPotential G x y M
  have hub := condensedRicci_le_of_lipschitz G hconn hxy
    (fun _ _ huv ↦ abs_sub_matchingKantorovichPotential_le_one hM huv)
  have hsum_x : ∑ u ∈ Nx, f u = (Bx.card : ℝ) := by
    have hterm : ∀ u ∈ Nx, f u = if u ∈ Bx then 1 else 0 := fun u hu ↦ by
      by_cases huBx : u ∈ Bx
      · simp [f, Bx, Ax, H, Nx, Ny, huBx]
      · have huNotAy : u ∉ Ay := fun hAy ↦
          Finset.disjoint_left.mp hdisj.symm hu (altReachable_subset hAy)
        simp [f, Bx, Ax, Ay, H, Nx, Ny, show u ≠ x from fun h ↦ by subst h; simp [Nx] at hu,
          huBx, huNotAy]
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.sdiff_subset : Bx ⊆ Nx)]
  have hsum_y : ∑ v ∈ Ny, f v = -(Ay.card : ℝ) := by
    have hterm : ∀ v ∈ Ny, f v = if v ∈ Ay then (-1 : ℝ) else 0 := fun v hv ↦ by
      have hvx : v ≠ x := ((mem_exclNeighborRight_iff G).1 hv).2.2
      have hvNotBx : v ∉ Bx := fun hBx ↦ Finset.disjoint_left.mp hdisj hv (Finset.sdiff_subset hBx)
      by_cases hvAy : v ∈ Ay <;> simp [f, Bx, Ax, Ay, H, Nx, Ny, hvx, hvNotBx, hvAy]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (altReachable_subset : Ay ⊆ Ny), nsmul_eq_mul]; ring
  have hfx : f x = 1 := by simp [f]
  have hfy : f y = 0 := by
    have hyNotBx : y ∉ Bx := fun h ↦ by have hy := Finset.sdiff_subset h; simp [Nx] at hy
    have hyNotAy : y ∉ Ay := fun h ↦ by have hy := altReachable_subset h; simp [Ny] at hy
    simp [f, Bx, Ax, Ay, H, Nx, Ny, hxy.ne.symm, hyNotBx, hyNotAy]
  have hexp := sum_mul_lazyWalkMass_sub_of_regular G hd hd_pos (1 / 2) hxy f
  have h1_sub : (1 : ℝ) - 1 / 2 - (1 / 2) / (d : ℝ) = 1 / 2 - 1 / (2 * (d : ℝ)) := by ring
  have h2_div : ((1 / 2 : ℝ) / (d : ℝ)) = 1 / (2 * (d : ℝ)) := by ring
  rw [h1_sub, h2_div] at hexp
  have hcount := card_altReachable_self_add_card_eq hdisj hbip hM
  have hBx_card : Bx.card + Ax.card = Nx.card :=
    Finset.card_sdiff_add_card_eq_card altReachable_subset
  have hNxNy : Nx.card = Ny.card := card_exclNeighborLeft_eq_right hd hxy
  have hAy_Bx : (Bx.card : ℝ) + (Ay.card : ℝ) = 2 * (Nx.card : ℝ) - (M.card : ℝ) := by
    have h1 : ((Ay.card + M.card : ℕ) : ℝ) = ((Ax.card + Ny.card : ℕ) : ℝ) := by
      exact_mod_cast hcount
    have h2 : ((Bx.card + Ax.card : ℕ) : ℝ) = (Nx.card : ℝ) := by exact_mod_cast hBx_card
    have h3 : (Nx.card : ℝ) = (Ny.card : ℝ) := by exact_mod_cast hNxNy
    push_cast at h1 h2; linarith
  have hdeg_real : (d : ℝ) = (Nx.card : ℝ) + ((triangleSet G x y).card : ℝ) + 1 := by
    have hdeg := degree_eq_card_exclNeighborLeft_add G hxy; rw [hd.degree_eq x] at hdeg
    exact_mod_cast hdeg
  change condensedRicci G x y ≤ 2 * (1 - ∑ z, f z * _) at hub
  rw [hexp, hfx, hfy, hsum_x, hsum_y] at hub
  have halg : 2 * (1 - ((1 / 2 - 1 / (2 * (d : ℝ))) * (1 - 0) +
      1 / (2 * (d : ℝ)) * ((Bx.card : ℝ) - -(Ay.card : ℝ)))) =
      (((triangleSet G x y).card : ℝ) + 2) / (d : ℝ) -
        ((Nx.card : ℝ) - (M.card : ℝ)) / (d : ℝ) := by
    rw [show (Bx.card : ℝ) - -(Ay.card : ℝ) = 2 * (Nx.card : ℝ) - (M.card : ℝ) by linarith]
    field_simp [hd_real.ne']; linarith
  linarith

/-- **Kantorovich-potential upper bound on `condensedRicci`** for strongly regular graphs with
`1 ≤ β`. -/
theorem condensedRicci_le_of_isMaxEdgeMatching {n d α β : ℕ} (hG : G.IsSRGWith n d α β)
    (hβ : 1 ≤ β) {x y : V} (hxy : G.Adj x y) {M : Finset (Sym2 V)}
    (hM : IsMaxEdgeMatching (G.between (exclNeighborLeft G x y : Set V)
      (exclNeighborRight G x y : Set V)) M) :
    condensedRicci G x y ≤ ((α : ℝ) + 2) / (d : ℝ) -
      (((exclNeighborLeft G x y).card : ℝ) - (M.card : ℝ)) / (d : ℝ) := by
  rw [← card_triangleSet hG hxy]
  exact condensedRicci_le_of_isRegularOfDegree_of_ediam_le_two hG.regular
    (ediam_le_two_of_isSRGWith hG hβ) hxy hM

/-- **Condensed Ricci curvature formula for `d`-regular graphs of diameter at most `2`**. -/
theorem condensedRicci_eq_of_isRegularOfDegree_of_ediam_le_two {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hdiam : G.ediam ≤ 2) {x y : V} (hxy : G.Adj x y)
    {M : Finset (Sym2 V)}
    (hM : IsMaxEdgeMatching (G.between (exclNeighborLeft G x y : Set V)
      (exclNeighborRight G x y : Set V)) M) :
    condensedRicci G x y = (((triangleSet G x y).card : ℝ) + 2) / (d : ℝ) -
      (((exclNeighborLeft G x y).card : ℝ) - (M.card : ℝ)) / (d : ℝ) :=
  le_antisymm (condensedRicci_le_of_isRegularOfDegree_of_ediam_le_two hd hdiam hxy hM)
    (le_condensedRicci_of_isRegularOfDegree_of_ediam_le_two hd hdiam hxy hM)

/-- **Condensed Ricci curvature formula for strongly regular graphs**: if `G.IsSRGWith n d α β`,
`1 ≤ β`, `G.Adj x y`, and `M` is a maximum edge matching between `exclNeighborLeft G x y` and
`exclNeighborRight G x y`, then `condensedRicci G x y = (α + 2) / d - (|N_x| - |M|) / d`. -/
theorem condensedRicci_eq_of_isMaxEdgeMatching {n d α β : ℕ}
    (hG : G.IsSRGWith n d α β) (hβ : 1 ≤ β) {x y : V} (hxy : G.Adj x y) {M : Finset (Sym2 V)}
    (hM : IsMaxEdgeMatching (G.between (exclNeighborLeft G x y : Set V)
      (exclNeighborRight G x y : Set V)) M) :
    condensedRicci G x y = ((α : ℝ) + 2) / (d : ℝ) -
      (((exclNeighborLeft G x y).card : ℝ) - (M.card : ℝ)) / (d : ℝ) :=
  le_antisymm (condensedRicci_le_of_isMaxEdgeMatching hG hβ hxy hM)
    (le_condensedRicci_of_isMaxEdgeMatching hG hβ hxy hM)

/-- **Perfect-matching curvature formula for strongly regular graphs**: if `G.IsSRGWith n d α β`,
`1 ≤ β`, `G.Adj x y`, and `M` is a perfect edge matching between `exclNeighborLeft G x y` and
`exclNeighborRight G x y`, then `condensedRicci G x y = (α + 2) / d`. -/
theorem condensedRicci_eq_of_isPerfectEdgeMatchingBetween {n d α β : ℕ}
    (hG : G.IsSRGWith n d α β) (hβ : 1 ≤ β) {x y : V} (hxy : G.Adj x y) {M : Finset (Sym2 V)}
    (hM : IsPerfectEdgeMatchingBetween G (exclNeighborLeft G x y) (exclNeighborRight G x y) M) :
    condensedRicci G x y = ((α : ℝ) + 2) / (d : ℝ) := by
  rw [condensedRicci_eq_of_isMaxEdgeMatching hG hβ hxy hM.isMaxEdgeMatching_between,
    hM.card_eq_left, sub_self, zero_div, sub_zero]

end MatchingCurvatureProofs

section PerfectMatchingReachability

variable {V : Type*} {G : SimpleGraph V}

/-- Under a perfect edge matching `M` between `S` and `T`,
`altReachable (G.between (S : Set V) (T : Set V)) M S U = ∅`. -/
theorem altReachable_left_eq_empty_of_isPerfectEdgeMatchingBetween {S T : Finset V}
    {M : Finset (Sym2 V)} (hM : IsPerfectEdgeMatchingBetween G S T M) (U : Finset V) :
    altReachable (G.between (S : Set V) (T : Set V)) M S U = ∅ := by
  ext z; simp only [mem_altReachable, Finset.notMem_empty, iff_false, not_and]
  exact fun _ ⟨s, hs, _, hp⟩ ↦ hp.not_matched_start (hM.matched_left hs)

/-- Under a perfect edge matching `M` between `S` and `T`,
`altReachable (G.between (S : Set V) (T : Set V)) M T U = ∅`. -/
theorem altReachable_right_eq_empty_of_isPerfectEdgeMatchingBetween {S T : Finset V}
    {M : Finset (Sym2 V)} (hM : IsPerfectEdgeMatchingBetween G S T M) (U : Finset V) :
    altReachable (G.between (S : Set V) (T : Set V)) M T U = ∅ := by
  ext z; simp only [mem_altReachable, Finset.notMem_empty, iff_false, not_and]
  exact fun _ ⟨t, ht, _, hp⟩ ↦ hp.not_matched_start (hM.matched_right ht)

end PerfectMatchingReachability

end Papers.arxiv_1907_06733
