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

public import Papers.arxiv_1907_06733.Transport

/-!
# Core Neighborhood Partition and Regular-Graph Curvature Scaling

Formalization of the core-neighborhood decomposition and regular-graph $\varepsilon$-scaling
identity from Section 2 ("Transport Distance and Condensed Ricci Curvature on Graphs") of Bonini,
Carroll, Dinh, Dye, Frederick, and Pearse, *Condensed Ricci Curvature of Complete and Strongly
Regular Graphs* (`arXiv:1907.06733v1`), proved under standard Lean axioms:

1. **Core neighborhood decomposition**: `triangleSet` ($\nabla_{xy}$), `exclNeighborLeft` ($N_x$),
   `exclNeighborRight` ($N_y$), `pentagonSet` ($P_{xy}$), and `coreNeighborhood`
   ($\mathcal{N}_{xy}$), together with pairwise disjointness, neighbor-set decompositions, degree
   identities, and the distance-$\le 2$ characterization `mem_coreNeighborhood_iff`.
2. **Regular-graph scaling (`epsOllivierRicci_eq_mul_condensedRicci_of_isRegular`)**: on a
   connected finite $d$-regular graph ($d \ge 1$), $\kappa_\varepsilon(x, y) = \varepsilon \,
   \mathbb{k}(x, y)$ for every edge $G.\mathrm{Adj}\;x\;y$ and $0 \le \varepsilon \le
   \frac{d}{d + 1}$ (while `regular_scaling_non_adj_counterexample` shows that this identity fails
   for non-adjacent distinct vertices on `regularScalingCounterexampleGraph`).

## Main declarations

- `Papers.arxiv_1907_06733.triangleSet`, `triangleSet_def`, `mem_triangleSet_iff`,
  `triangleSet_comm`, `exclNeighborLeft`, `exclNeighborLeft_def`, `mem_exclNeighborLeft_iff`,
  `exclNeighborRight`, `exclNeighborRight_def`, `mem_exclNeighborRight_iff`,
  `exclNeighborRight_eq_exclNeighborLeft_swap`, `pentagonSet`, `pentagonSet_def`,
  `mem_pentagonSet_iff`, `pentagonSet_comm`, `coreNeighborhood`, `coreNeighborhood_def`,
  `coreNeighborhood_comm`.
- `Papers.arxiv_1907_06733.pairwise_disjoint_coreNeighborhoodParts`,
  `disjoint_exclNeighborLeft_triangleSet`, `disjoint_exclNeighborLeft_singleton_right`,
  `disjoint_triangleSet_singleton_right`, `disjoint_exclNeighborLeft_exclNeighborRight`,
  `neighborFinset_eq_exclNeighborLeft_union`, `neighborFinset_eq_exclNeighborRight_union`,
  `degree_eq_card_exclNeighborLeft_add`, `degree_eq_card_exclNeighborRight_add`,
  `mem_coreNeighborhood_iff`.
- `Papers.arxiv_1907_06733.sum_mul_lazyWalkMass_sub_of_regular`,
  `epsOllivierRicci_eq_mul_condensedRicci_of_isRegular`.
- `Papers.arxiv_1907_06733.regularScalingCounterexampleEdges`,
  `regularScalingCounterexampleGraph`, `regularScalingCounterexampleGraph_adj`,
  `instDecidableRelRegularScalingCounterexampleGraphAdj`,
  `connected_regularScalingCounterexampleGraph`,
  `isRegularOfDegree_regularScalingCounterexampleGraph`,
  `regular_scaling_non_adj_counterexample`.

## Source correspondence

- `CompleteSRGraphRicci.tex` (Section 2,
  ):  (`triangleSet`, `exclNeighborLeft`,
  `exclNeighborRight`, `pentagonSet`, `coreNeighborhood`,
  `pairwise_disjoint_coreNeighborhoodParts`, `mem_coreNeighborhood_iff`), and the regular-graph
  scaling identity (`epsOllivierRicci_eq_mul_condensedRicci_of_isRegular`, together with the
  non-adjacent counterexample `regular_scaling_non_adj_counterexample`).

## Formalization Notes

In Section 2 (`CompleteSRGraphRicci.tex`, lines 224–227 of `arXiv:1907.06733v1`), the scaling
identity $\kappa_\varepsilon(x, y) = \varepsilon\,\mathbb{k}(x, y)$ for
$0 \le \varepsilon \le \frac{d}{d + 1}$ on a $d$-regular graph is stated for arbitrary
$x, y \in V$ (before attention is restricted to edges on line 233). Beyond the diagonal case
$x = y$, the identity fails for non-adjacent distinct vertices `x ≠ y`, as verified by
`regular_scaling_non_adj_counterexample` on the connected $4$-regular graph
`regularScalingCounterexampleGraph` (`Fin 16`, vertices `0` and `1` at distance `2`, where
$\mathbb{k}(0, 1) = 1/2$ while $\kappa_{4/5}(0, 1) \le 3/10 < 2/5 = \frac{4}{5}\mathbb{k}(0, 1)$).
`epsOllivierRicci_eq_mul_condensedRicci_of_isRegular` formalizes the identity under the valid
adjacency assumption `G.Adj x y` (with `G.Connected` and `1 ≤ d`); see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1907_06733

open SimpleGraph
open scoped BigOperators

/-! ### 1. Core Neighborhood Decomposition -/

section CoreNeighborhood

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **triangle set** (common neighbors) `∇_{xy} = Γ(x) ∩ Γ(y)` of `x` and `y`. -/
def triangleSet (x y : V) : Finset V := G.neighborFinset x ∩ G.neighborFinset y

/-- Definitional equation for `triangleSet`. -/
theorem triangleSet_def (x y : V) :
    triangleSet G x y = G.neighborFinset x ∩ G.neighborFinset y := by rfl

/-- Membership characterization for `triangleSet`. -/
@[simp, grind =]
theorem mem_triangleSet_iff {x y z : V} : z ∈ triangleSet G x y ↔ G.Adj x z ∧ G.Adj y z := by
  simp [triangleSet_def]

/-- Symmetry of `triangleSet`. -/
theorem triangleSet_comm (x y : V) : triangleSet G x y = triangleSet G y x := by
  rw [triangleSet_def, triangleSet_def, Finset.inter_comm]

/-- The **exclusive left neighborhood** `N_x = Γ(x) \ (∇_{xy} ∪ {y})` of `x` relative to `y`. -/
def exclNeighborLeft (x y : V) : Finset V := G.neighborFinset x \ (triangleSet G x y ∪ {y})

/-- Definitional equation for `exclNeighborLeft`. -/
theorem exclNeighborLeft_def (x y : V) :
    exclNeighborLeft G x y = G.neighborFinset x \ (triangleSet G x y ∪ {y}) := by rfl

/-- Membership characterization for `exclNeighborLeft`. -/
@[simp, grind =]
theorem mem_exclNeighborLeft_iff {x y z : V} :
    z ∈ exclNeighborLeft G x y ↔ G.Adj x z ∧ ¬ G.Adj y z ∧ z ≠ y := by
  simp only [exclNeighborLeft_def, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_union,
    mem_triangleSet_iff, Finset.mem_singleton, not_or, not_and]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2 h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun _ ↦ h2, h3⟩⟩

/-- The **exclusive right neighborhood** `N_y = Γ(y) \ (∇_{xy} ∪ {x})` of `y` relative to `x`. -/
def exclNeighborRight (x y : V) : Finset V := G.neighborFinset y \ (triangleSet G x y ∪ {x})

/-- Definitional equation for `exclNeighborRight`. -/
theorem exclNeighborRight_def (x y : V) :
    exclNeighborRight G x y = G.neighborFinset y \ (triangleSet G x y ∪ {x}) := by rfl

/-- Membership characterization for `exclNeighborRight`. -/
@[simp, grind =]
theorem mem_exclNeighborRight_iff {x y z : V} :
    z ∈ exclNeighborRight G x y ↔ G.Adj y z ∧ ¬ G.Adj x z ∧ z ≠ x := by
  simp only [exclNeighborRight_def, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_union,
    mem_triangleSet_iff, Finset.mem_singleton, not_or, not_and]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun h ↦ h2 h h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun h _ ↦ h2 h, h3⟩⟩

/-- Swapping `x` and `y` exchanges `exclNeighborRight` and `exclNeighborLeft`. -/
theorem exclNeighborRight_eq_exclNeighborLeft_swap (x y : V) :
    exclNeighborRight G x y = exclNeighborLeft G y x := by
  rw [exclNeighborRight_def, exclNeighborLeft_def, triangleSet_comm G]

end CoreNeighborhood

section PentagonSet

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The **pentagon set** `P_{xy} = {z | G.edist x z = 2 ∧ G.edist y z = 2}`. -/
noncomputable def pentagonSet (x y : V) : Finset V :=
  @Finset.filter V (fun z ↦ G.edist x z = 2 ∧ G.edist y z = 2) (Classical.decPred _) Finset.univ

/-- Definitional equation for `pentagonSet`. -/
theorem pentagonSet_def (x y : V) :
    pentagonSet G x y = @Finset.filter V (fun z ↦ G.edist x z = 2 ∧ G.edist y z = 2)
      (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `pentagonSet`. -/
@[simp, grind =]
theorem mem_pentagonSet_iff {x y z : V} :
    z ∈ pentagonSet G x y ↔ G.edist x z = 2 ∧ G.edist y z = 2 := by simp [pentagonSet_def]

/-- Symmetry of `pentagonSet`. -/
theorem pentagonSet_comm (x y : V) : pentagonSet G x y = pentagonSet G y x := by
  ext z; simp [and_comm]

end PentagonSet

section CoreNeighborhoodPart

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **core neighborhood** `𝓝_{xy} = {x} ∪ {y} ∪ ∇_{xy} ∪ N_x ∪ N_y ∪ P_{xy}` of `x` and `y`. -/
noncomputable def coreNeighborhood (x y : V) : Finset V :=
  {x} ∪ {y} ∪ triangleSet G x y ∪ exclNeighborLeft G x y ∪ exclNeighborRight G x y ∪
    pentagonSet G x y

/-- Definitional equation for `coreNeighborhood`. -/
theorem coreNeighborhood_def (x y : V) : coreNeighborhood G x y =
    {x} ∪ {y} ∪ triangleSet G x y ∪ exclNeighborLeft G x y ∪ exclNeighborRight G x y ∪
      pentagonSet G x y := by rfl

/-- Symmetry of `coreNeighborhood`. -/
theorem coreNeighborhood_comm (x y : V) :
    coreNeighborhood G x y = coreNeighborhood G y x := by
  ext z; simp only [coreNeighborhood_def, Finset.mem_union, Finset.mem_singleton,
    mem_triangleSet_iff, mem_exclNeighborLeft_iff, mem_exclNeighborRight_iff,
    mem_pentagonSet_iff]; tauto

/-- Pairwise disjointness of the six constituent sets of the core neighborhood for an edge
`G.Adj x y`. -/
theorem pairwise_disjoint_coreNeighborhoodParts {x y : V} (hxy : G.Adj x y) :
    List.Pairwise Disjoint
      [({x} : Finset V), {y}, triangleSet G x y, exclNeighborLeft G x y,
        exclNeighborRight G x y, pentagonSet G x y] := by
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil)))))
  · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rw [Finset.disjoint_singleton_left]; rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      simp [hxy.ne]
  · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rw [Finset.disjoint_singleton_left]; rcases hs with rfl | rfl | rfl | rfl <;> simp
  · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rw [Finset.disjoint_left]; rcases hs with rfl | rfl | rfl
    · intro z h1 h2; exact ((mem_exclNeighborLeft_iff G).1 h2).2.1 ((mem_triangleSet_iff G).1 h1).2
    · intro z h1 h2; exact ((mem_exclNeighborRight_iff G).1 h2).2.1 ((mem_triangleSet_iff G).1 h1).1
    · intro z h1 h2
      have h1' := SimpleGraph.edist_eq_one_iff_adj.2 ((mem_triangleSet_iff G).1 h1).1
      rw [((mem_pentagonSet_iff G).1 h2).1] at h1'; exact absurd h1' (by decide)
  · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rw [Finset.disjoint_left]; rcases hs with rfl | rfl
    · intro z h1 h2
      exact ((mem_exclNeighborLeft_iff G).1 h1).2.1 ((mem_exclNeighborRight_iff G).1 h2).1
    · intro z h1 h2
      have h1' := SimpleGraph.edist_eq_one_iff_adj.2 ((mem_exclNeighborLeft_iff G).1 h1).1
      rw [((mem_pentagonSet_iff G).1 h2).1] at h1'; exact absurd h1' (by decide)
  · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl; rw [Finset.disjoint_left]; intro z h1 h2
    have h1' := SimpleGraph.edist_eq_one_iff_adj.2 ((mem_exclNeighborRight_iff G).1 h1).1
    rw [((mem_pentagonSet_iff G).1 h2).2] at h1'; exact absurd h1' (by decide)
  · intro s hs; simp at hs

/-- Disjointness of `exclNeighborLeft G x y` and `triangleSet G x y`. -/
theorem disjoint_exclNeighborLeft_triangleSet (x y : V) :
    Disjoint (exclNeighborLeft G x y) (triangleSet G x y) := by
  exact Finset.disjoint_left.2 fun _ hz1 hz2 ↦
    ((mem_exclNeighborLeft_iff G).1 hz1).2.1 ((mem_triangleSet_iff G).1 hz2).2

/-- Disjointness of `exclNeighborLeft G x y` and `{y}`. -/
theorem disjoint_exclNeighborLeft_singleton_right (x y : V) :
    Disjoint (exclNeighborLeft G x y) {y} := by simp [Finset.disjoint_singleton_right]

/-- Disjointness of `triangleSet G x y` and `{y}`. -/
theorem disjoint_triangleSet_singleton_right (x y : V) :
    Disjoint (triangleSet G x y) {y} := by simp [Finset.disjoint_singleton_right]

/-- Disjointness of `exclNeighborLeft G x y` and `exclNeighborRight G x y`. -/
theorem disjoint_exclNeighborLeft_exclNeighborRight (x y : V) :
    Disjoint (exclNeighborLeft G x y) (exclNeighborRight G x y) := by
  exact Finset.disjoint_left.2 fun _ hz1 hz2 ↦
    ((mem_exclNeighborLeft_iff G).1 hz1).2.1 ((mem_exclNeighborRight_iff G).1 hz2).1

/-- Decomposition of `G.neighborFinset x` across an edge `G.Adj x y` into
`N_x ∪ ∇_{xy} ∪ {y}`. -/
theorem neighborFinset_eq_exclNeighborLeft_union {x y : V} (hxy : G.Adj x y) :
    G.neighborFinset x = exclNeighborLeft G x y ∪ triangleSet G x y ∪ {y} := by
  ext z; simp only [mem_neighborFinset, Finset.mem_union, mem_exclNeighborLeft_iff,
    mem_triangleSet_iff, Finset.mem_singleton]
  refine ⟨fun hxz ↦ ?_, by rintro ((⟨h, _⟩ | ⟨h, _⟩) | rfl) <;> assumption⟩
  by_cases hzy : z = y
  · exact Or.inr hzy
  · exact Or.inl (if hyz : G.Adj y z then Or.inr ⟨hxz, hyz⟩ else Or.inl ⟨hxz, hyz, hzy⟩)

/-- Decomposition of `G.neighborFinset y` across an edge `G.Adj x y` into
`N_y ∪ ∇_{xy} ∪ {x}`. -/
theorem neighborFinset_eq_exclNeighborRight_union {x y : V} (hxy : G.Adj x y) :
    G.neighborFinset y = exclNeighborRight G x y ∪ triangleSet G x y ∪ {x} := by
  rw [exclNeighborRight_eq_exclNeighborLeft_swap G, triangleSet_comm G]
  exact neighborFinset_eq_exclNeighborLeft_union G hxy.symm

/-- Degree decomposition `G.degree x = |N_x| + |∇_{xy}| + 1` for an edge `G.Adj x y`. -/
theorem degree_eq_card_exclNeighborLeft_add {x y : V} (hxy : G.Adj x y) :
    G.degree x = (exclNeighborLeft G x y).card + (triangleSet G x y).card + 1 := by
  rw [← G.card_neighborFinset_eq_degree, neighborFinset_eq_exclNeighborLeft_union G hxy,
    Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_singleton]
  · exact disjoint_exclNeighborLeft_triangleSet G x y
  · exact Finset.disjoint_union_left.2
      ⟨disjoint_exclNeighborLeft_singleton_right G x y,
        disjoint_triangleSet_singleton_right G x y⟩

/-- Degree decomposition `G.degree y = |N_y| + |∇_{xy}| + 1` for an edge `G.Adj x y`. -/
theorem degree_eq_card_exclNeighborRight_add {x y : V} (hxy : G.Adj x y) :
    G.degree y = (exclNeighborRight G x y).card + (triangleSet G x y).card + 1 := by
  rw [exclNeighborRight_eq_exclNeighborLeft_swap G, triangleSet_comm G]
  exact degree_eq_card_exclNeighborLeft_add G hxy.symm

/-- Characterization of the core neighborhood of an edge `G.Adj x y`:
`z ∈ coreNeighborhood G x y ↔ G.edist x z ≤ 2 ∧ G.edist y z ≤ 2`. -/
theorem mem_coreNeighborhood_iff {x y z : V} (hxy : G.Adj x y) :
    z ∈ coreNeighborhood G x y ↔ G.edist x z ≤ 2 ∧ G.edist y z ≤ 2 := by
  have hed_xy : G.edist x y = 1 := SimpleGraph.edist_eq_one_iff_adj.2 hxy
  have hed_yx : G.edist y x = 1 := SimpleGraph.edist_eq_one_iff_adj.2 hxy.symm
  constructor
  · intro hz; simp only [coreNeighborhood_def, Finset.mem_union, Finset.mem_singleton,
      mem_triangleSet_iff, mem_exclNeighborLeft_iff, mem_exclNeighborRight_iff,
      mem_pentagonSet_iff] at hz
    rcases hz with ((((rfl | rfl) | ⟨hxz, hyz⟩) | ⟨hxz, _, _⟩) | ⟨hyz, _, _⟩) | ⟨hx2, hy2⟩
    · simp [hed_yx]
    · simp [hed_xy]
    · simp [SimpleGraph.edist_eq_one_iff_adj.2 hxz, SimpleGraph.edist_eq_one_iff_adj.2 hyz]
    · have hx1 := SimpleGraph.edist_eq_one_iff_adj.2 hxz
      exact ⟨by rw [hx1]; norm_num,
        (SimpleGraph.edist_triangle.trans_eq (by rw [hed_yx, hx1]; norm_num)).trans le_rfl⟩
    · have hy1 := SimpleGraph.edist_eq_one_iff_adj.2 hyz
      exact ⟨(SimpleGraph.edist_triangle.trans_eq (by rw [hed_xy, hy1]; norm_num)).trans le_rfl,
        by rw [hy1]; norm_num⟩
    · exact ⟨hx2.le, hy2.le⟩
  · rintro ⟨hx2, hy2⟩
    have hrx := SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hx2)
    have hry := SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hy2)
    have hdx_le : G.dist x z ≤ 2 := by
      rw [← ENat.natCast_le_natCast, hrx.coe_dist_eq_edist]; simpa using hx2
    have hdy_le : G.dist y z ≤ 2 := by
      rw [← ENat.natCast_le_natCast, hry.coe_dist_eq_edist]; simpa using hy2
    simp only [coreNeighborhood_def, Finset.mem_union, Finset.mem_singleton, mem_triangleSet_iff,
      mem_exclNeighborLeft_iff, mem_exclNeighborRight_iff, mem_pentagonSet_iff]
    rcases (show G.dist x z = 0 ∨ G.dist x z = 1 ∨ G.dist x z = 2 by omega) with hdx | hdx | hdx
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hrx.dist_eq_zero_iff.1 hdx).symm))))
    · rcases (show G.dist y z = 0 ∨ G.dist y z = 1 ∨ G.dist y z = 2 by omega) with hdy | hdy | hdy
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hry.dist_eq_zero_iff.1 hdy).symm))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr
          ⟨SimpleGraph.dist_eq_one_iff_adj.1 hdx, SimpleGraph.dist_eq_one_iff_adj.1 hdy⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨SimpleGraph.dist_eq_one_iff_adj.1 hdx, fun h ↦ by
          rw [SimpleGraph.dist_eq_one_iff_adj.2 h] at hdy; omega, fun h ↦ by subst h; simp at hdy⟩))
    · rcases (show G.dist y z = 0 ∨ G.dist y z = 1 ∨ G.dist y z = 2 by omega) with hdy | hdy | hdy
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hry.dist_eq_zero_iff.1 hdy).symm))))
      · exact Or.inl (Or.inr ⟨SimpleGraph.dist_eq_one_iff_adj.1 hdy, fun h ↦ by
          rw [SimpleGraph.dist_eq_one_iff_adj.2 h] at hdx; omega, fun h ↦ by subst h; simp at hdx⟩)
      · exact Or.inr ⟨by rw [← hrx.coe_dist_eq_edist, hdx]; norm_cast,
          by rw [← hry.coe_dist_eq_edist, hdy]; norm_cast⟩

end CoreNeighborhoodPart

/-! ### 2. Regular-Graph Scaling Identity (`BCLMP`) -/

section RegularScaling

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- On a `d`-regular graph (`1 ≤ d`), the expectation difference of `f` against `lazyWalkMass`
across an edge `G.Adj x y` cancels common-triangle contributions and reduces to `(f x - f y)` plus
the difference over `exclNeighborLeft G x y` and `exclNeighborRight G x y`. -/
theorem sum_mul_lazyWalkMass_sub_of_regular {d : ℕ} (hd : G.IsRegularOfDegree d)
    (hd1 : 1 ≤ d) (ε : ℝ) {x y : V} (hxy : G.Adj x y) (f : V → ℝ) :
    ∑ z, f z * (lazyWalkMass G ε x z - lazyWalkMass G ε y z) = (1 - ε - ε / (d : ℝ)) *
      (f x - f y) + (ε / (d : ℝ)) *
        (∑ u ∈ exclNeighborLeft G x y, f u - ∑ v ∈ exclNeighborRight G x y, f v) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd1
  rw [sum_mul_lazyWalkMass_sub G, hd.degree_eq x, hd.degree_eq y,
    neighborFinset_eq_exclNeighborLeft_union G hxy, neighborFinset_eq_exclNeighborRight_union G hxy,
    Finset.sum_union (Finset.disjoint_union_left.2 ⟨disjoint_exclNeighborLeft_singleton_right G x y,
      disjoint_triangleSet_singleton_right G x y⟩),
    Finset.sum_union (disjoint_exclNeighborLeft_triangleSet G x y),
    Finset.sum_union (Finset.disjoint_union_left.2 ⟨exclNeighborRight_eq_exclNeighborLeft_swap G
      x y ▸ disjoint_exclNeighborLeft_singleton_right G y x,
      triangleSet_comm G x y ▸ disjoint_triangleSet_singleton_right G y x⟩),
    Finset.sum_union (exclNeighborRight_eq_exclNeighborLeft_swap G x y ▸ triangleSet_comm G x y ▸
      disjoint_exclNeighborLeft_triangleSet G y x)]
  simp only [Finset.sum_singleton]; field_simp [hd_pos.ne']; ring

private lemma exists_optimal_excl_potential_with_edge_one (hconn : G.Connected) {d : ℕ}
    (hd : G.IsRegularOfDegree d) {x y : V} (hxy : G.Adj x y) :
    ∃ g : V → ℝ, (∀ a b, G.Adj a b → |g a - g b| ≤ 1) ∧ g x - g y = 1 ∧
      ∀ f : V → ℝ, (∀ a b, G.Adj a b → |f a - f b| ≤ 1) →
        ∑ u ∈ exclNeighborLeft G x y, f u - ∑ v ∈ exclNeighborRight G x y, f v ≤
          ∑ u ∈ exclNeighborLeft G x y, g u - ∑ v ∈ exclNeighborRight G x y, g v := by
  have hk_eq : (exclNeighborLeft G x y).card = (exclNeighborRight G x y).card := by
    have h1 := hd.degree_eq x ▸ degree_eq_card_exclNeighborLeft_add G hxy
    have h2 := hd.degree_eq y ▸ degree_eq_card_exclNeighborRight_add G hxy; omega
  by_cases hne : (exclNeighborLeft G x y).Nonempty
  · let k : ℕ := (exclNeighborLeft G x y).card
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Finset.card_pos.2 hne)
    let ux : V → ℝ := fun z ↦ if z ∈ exclNeighborLeft G x y then (k : ℝ)⁻¹ else 0
    let uy : V → ℝ := fun z ↦ if z ∈ exclNeighborRight G x y then (k : ℝ)⁻¹ else 0
    have hux : MeasureTheory.IsWeightVec ux := ⟨fun _ ↦ by dsimp only [ux]; split_ifs <;>
      positivity, by simp only [ux, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]; exact mul_inv_cancel₀ hk_pos.ne'⟩
    have huy : MeasureTheory.IsWeightVec uy := ⟨fun _ ↦ by dsimp only [uy]; split_ifs <;>
      positivity, by simp only [uy, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, ← hk_eq]; exact mul_inv_cancel₀ hk_pos.ne'⟩
    obtain ⟨Q, hQ, hQeq⟩ := G.exists_isDiscreteCoupling_graphTransportDist_eq hux huy
    obtain ⟨f₀, hf₀_lip, hf₀_eq⟩ :=
      G.exists_lipschitz_sum_mul_sub_eq_graphTransportDist hconn hux huy
    have hdist0 := (G.abs_sub_le_dist_iff_adj_le_one hconn).2 hf₀_lip
    have hf₀_ba : ∀ b ∈ exclNeighborRight G x y, ∀ a ∈ exclNeighborLeft G x y,
        f₀ b - f₀ a ≤ 1 := fun b hb a ha ↦ by
      have hrow : ∑ v, Q a v = (k : ℝ)⁻¹ := by rw [hQ.sum_snd a]; dsimp only [ux]; split_ifs; rfl
      have hsub : ∑ v, Q a v = ∑ v ∈ exclNeighborRight G x y, Q a v := by
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        intro v _ hv; exact le_antisymm ((hQ.le_right a v).trans_eq
          (by dsimp only [uy]; split_ifs; rfl)) (hQ.nonneg a v)
      obtain ⟨b₁, hb₁, hQab₁⟩ : ∃ b₁ ∈ exclNeighborRight G x y, 0 < Q a b₁ := by
        by_contra hall; push Not at hall
        have := Finset.sum_nonpos fun v hv ↦ hall v hv; linarith [inv_pos.2 hk_pos]
      have hne_ab : a ≠ b₁ := fun h ↦
        Finset.disjoint_left.1 (disjoint_exclNeighborLeft_exclNeighborRight G x y) ha (h ▸ hb₁)
      have htight : 1 ≤ f₀ a - f₀ b₁ := by
        rw [complementary_slackness_of_coupling G hconn hQ hQeq hf₀_lip hf₀_eq hQab₁]
        exact_mod_cast hconn.pos_dist_of_ne hne_ab
      have hbb₁_dist : (G.dist b b₁ : ℝ) ≤ 2 := by exact_mod_cast (G.dist_le (Walk.cons
        ((mem_exclNeighborRight_iff G).1 hb).1.symm
        (Walk.cons ((mem_exclNeighborRight_iff G).1 hb₁).1 Walk.nil))).trans_eq (by simp)
      have := (le_abs_self _).trans (hdist0 b b₁); linarith
    let S0 : Finset V := exclNeighborLeft G x y ∪ exclNeighborRight G x y
    have hS0_ne : S0.Nonempty := ⟨hne.choose, Finset.mem_union_left _ hne.choose_spec⟩
    let φ : V → ℝ := fun z ↦ max (f₀ z - (G.dist y z : ℝ)) (f₀ z - (G.dist x z : ℝ) - 1)
    let ty : ℝ := S0.sup' hS0_ne φ; let tx : ℝ := ty + 1
    have hty_lower : ∀ z ∈ S0, f₀ z - (G.dist y z : ℝ) ≤ ty := fun _ hz ↦
      (le_max_left _ _).trans (Finset.le_sup' φ hz)
    have htx_lower : ∀ z ∈ S0, f₀ z - (G.dist x z : ℝ) ≤ tx := fun z hz ↦ by
      have := (le_max_right (f₀ z - (G.dist y z : ℝ)) (f₀ z - (G.dist x z : ℝ) - 1)).trans
        (Finset.le_sup' φ hz); dsimp only [tx]; linarith
    have hty_upper : ∀ z ∈ S0, ty ≤ f₀ z + (G.dist y z : ℝ) := fun z _ ↦ by
      obtain ⟨w, _, hw_eq⟩ := Finset.exists_mem_eq_sup' hS0_ne φ; dsimp only [ty]; rw [hw_eq]
      refine max_le ?_ ?_
      · have ht := hconn.dist_triangle (u := w) (v := y) (w := z)
        rw [SimpleGraph.dist_comm (u := w) (v := y)] at ht
        have : (G.dist w z : ℝ) ≤ G.dist y w + G.dist y z := by exact_mod_cast ht
        linarith [(le_abs_self _).trans (hdist0 w z)]
      · have ht1 := (hconn.dist_triangle (u := w) (v := x) (w := z)).trans
          (Nat.add_le_add_left (hconn.dist_triangle (u := x) (v := y) (w := z)) _)
        rw [SimpleGraph.dist_comm (u := w) (v := x), SimpleGraph.dist_eq_one_iff_adj.2 hxy] at ht1
        have : (G.dist w z : ℝ) ≤ (G.dist x w : ℝ) + (1 + (G.dist y z : ℝ)) := by exact_mod_cast ht1
        linarith [(le_abs_self _).trans (hdist0 w z)]
    have htx_upper : ∀ z ∈ S0, tx ≤ f₀ z + (G.dist x z : ℝ) := fun z hz ↦ by
      obtain ⟨w, hw, hw_eq⟩ := Finset.exists_mem_eq_sup' hS0_ne φ; dsimp only [tx, ty]; rw [hw_eq]
      suffices hle : φ w ≤ f₀ z + (G.dist x z : ℝ) - 1 by linarith
      refine max_le ?_ ?_
      · have hfwz := (le_abs_self _).trans (hdist0 w z)
        rcases Finset.mem_union.1 hw with hwL | hwR
        · have hm := (mem_exclNeighborLeft_iff G).1 hwL
          have h2 : (2 : ℝ) ≤ G.dist y w := by
            exact_mod_cast hconn.one_lt_dist_of_ne_of_not_adj hm.2.2.symm hm.2.1
          have ht0 := hconn.dist_triangle (u := w) (v := x) (w := z)
          rw [SimpleGraph.dist_comm (u := w) (v := x),
            SimpleGraph.dist_eq_one_iff_adj.2 hm.1] at ht0
          have : (G.dist w z : ℝ) ≤ 1 + G.dist x z := by exact_mod_cast ht0
          linarith
        · have h1 : (G.dist y w : ℝ) = 1 := by
            exact_mod_cast SimpleGraph.dist_eq_one_iff_adj.2 ((mem_exclNeighborRight_iff G).1 hwR).1
          rcases Finset.mem_union.1 hz with hzL | hzR
          · have hxz : (G.dist x z : ℝ) = 1 := by
              exact_mod_cast SimpleGraph.dist_eq_one_iff_adj.2
                ((mem_exclNeighborLeft_iff G).1 hzL).1
            linarith [hf₀_ba w hwR z hzL]
          · have hm := (mem_exclNeighborRight_iff G).1 hzR
            have h2 : (2 : ℝ) ≤ G.dist x z := by
              exact_mod_cast hconn.one_lt_dist_of_ne_of_not_adj hm.2.2.symm hm.2.1
            have ht0 := hconn.dist_triangle (u := w) (v := y) (w := z)
            rw [SimpleGraph.dist_comm (u := w) (v := y),
              SimpleGraph.dist_eq_one_iff_adj.2 hm.1] at ht0
            have : (G.dist w z : ℝ) ≤ G.dist y w + 1 := by exact_mod_cast ht0
            linarith
      · have ht1 := hconn.dist_triangle (u := w) (v := x) (w := z)
        rw [SimpleGraph.dist_comm (u := w) (v := x)] at ht1
        have : (G.dist w z : ℝ) ≤ G.dist x w + G.dist x z := by exact_mod_cast ht1
        linarith [(le_abs_self _).trans (hdist0 w z)]
    let S : Finset V := insert x (insert y S0); have hS_ne : S.Nonempty := ⟨x, by simp [S]⟩
    let h : V → ℝ := fun z ↦ if z = x then tx else if z = y then ty else f₀ z
    have hx_not_S0 : x ∉ S0 := by simp [S0]
    have hy_not_S0 : y ∉ S0 := by simp [S0]
    have hx_eq : h x = tx := by simp [h]
    have hy_eq : h y = ty := by simp [h, hxy.ne.symm]
    have hS0_eq : ∀ z ∈ S0, h z = f₀ z := fun z hz ↦ by
      simp [h, show z ≠ x from fun e ↦ hx_not_S0 (e ▸ hz),
        show z ≠ y from fun e ↦ hy_not_S0 (e ▸ hz)]
    have hh_lip : ∀ a ∈ S, ∀ b ∈ S, h a - h b ≤ (G.dist a b : ℝ) := by
      intro a ha b hb
      rcases Finset.mem_insert.1 ha with rfl | ha1 <;> rcases Finset.mem_insert.1 hb with rfl | hb1
      · simp
      · rcases Finset.mem_insert.1 hb1 with rfl | hb0
        · rw [hx_eq, hy_eq, SimpleGraph.dist_eq_one_iff_adj.2 hxy, Nat.cast_one]
          dsimp only [tx]; linarith
        · rw [hx_eq, hS0_eq b hb0]; linarith [htx_upper b hb0]
      · rcases Finset.mem_insert.1 ha1 with rfl | ha0
        · rw [hy_eq, hx_eq, SimpleGraph.dist_eq_one_iff_adj.2 hxy.symm, Nat.cast_one]
          dsimp only [tx]; linarith
        · rw [hS0_eq a ha0, hx_eq, SimpleGraph.dist_comm]; linarith [htx_lower a ha0]
      · rcases Finset.mem_insert.1 ha1 with rfl | ha0 <;>
          rcases Finset.mem_insert.1 hb1 with rfl | hb0
        · simp
        · rw [hy_eq, hS0_eq b hb0]; linarith [hty_upper b hb0]
        · rw [hS0_eq a ha0, hy_eq, SimpleGraph.dist_comm]; linarith [hty_lower a ha0]
        · rw [hS0_eq a ha0, hS0_eq b hb0]; exact (le_abs_self _).trans (hdist0 a b)
    let g : V → ℝ := fun z ↦ S.inf' hS_ne fun w ↦ h w + (G.dist z w : ℝ)
    have hsub : ∀ p q : V, G.Adj p q → g p - g q ≤ 1 := fun p q hpq ↦ by
      rw [sub_le_iff_le_add]
      obtain ⟨w₀, hw₀, hgw₀⟩ := Finset.exists_mem_eq_inf' hS_ne (fun w ↦ h w + (G.dist q w : ℝ))
      dsimp only [g]; rw [hgw₀]; refine (Finset.inf'_le _ hw₀).trans ?_
      have htri := hconn.dist_triangle (u := p) (v := q) (w := w₀)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 hpq] at htri
      have : (G.dist p w₀ : ℝ) ≤ 1 + (G.dist q w₀ : ℝ) := by exact_mod_cast htri
      linarith
    have hg_lip : ∀ a b, G.Adj a b → |g a - g b| ≤ 1 := fun a b hab ↦
      abs_le.2 ⟨by linarith [hsub b a hab.symm], hsub a b hab⟩
    have hg_on_S : ∀ z ∈ S, g z = h z := fun z hz ↦ le_antisymm
      (by simpa using Finset.inf'_le (fun w ↦ h w + (G.dist z w : ℝ)) hz)
      (Finset.le_inf' hS_ne _ fun w hw ↦ by linarith [hh_lip z hz w hw])
    refine ⟨g, hg_lip, ?_, fun f hf_lip ↦ ?_⟩
    · rw [hg_on_S x (by simp [S]), hg_on_S y (by simp [S]), hx_eq, hy_eq]; dsimp only [tx]; ring
    · have hsum_eval : ∀ w : V → ℝ, ∑ z, w z * (ux z - uy z) =
          (k : ℝ)⁻¹ *
            (∑ u ∈ exclNeighborLeft G x y, w u - ∑ v ∈ exclNeighborRight G x y, w v) :=
        fun w ↦ by simp only [ux, uy, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
          Finset.sum_ite_mem, Finset.univ_inter, mul_comm _ ((k : ℝ)⁻¹), ← Finset.mul_sum]
      have hle_W := G.sum_mul_sub_le_graphTransportDist hconn hux huy hf_lip
      rw [← hf₀_eq, hsum_eval f, hsum_eval f₀] at hle_W
      have hg_S0 : ∀ z ∈ S0, g z = f₀ z := fun z hz ↦
        (hg_on_S z (by simp [S, hz])).trans (hS0_eq z hz)
      rw [Finset.sum_congr rfl fun u hu ↦ hg_S0 u (Finset.mem_union_left _ hu),
        Finset.sum_congr rfl fun v hv ↦ hg_S0 v (Finset.mem_union_right _ hv)]
      nlinarith [inv_pos.2 hk_pos]
  · have hempL : exclNeighborLeft G x y = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    have hempR : exclNeighborRight G x y = ∅ :=
      Finset.card_eq_zero.1 (by rw [← hk_eq, hempL, Finset.card_empty])
    refine ⟨fun z ↦ if z = x then 1 else 0, fun _ _ _ ↦ by dsimp only; split_ifs <;> norm_num,
      by simp [hxy.ne.symm], fun _ _ ↦ by simp [hempL, hempR]⟩

/-- **BCLMP scaling identity** on regular graphs: if `G` is a connected finite `d`-regular graph
with `1 ≤ d`, then for every edge `G.Adj x y` and every `0 ≤ ε ≤ d / (d + 1)`,
`epsOllivierRicci G ε x y = ε * condensedRicci G x y` (Section 2 of the source paper states
this identity for arbitrary `x, y`; see `regular_scaling_non_adj_counterexample` for non-adjacent
distinct vertices). -/
theorem epsOllivierRicci_eq_mul_condensedRicci_of_isRegular (hconn : G.Connected) {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hd1 : 1 ≤ d) {x y : V} (hxy : G.Adj x y) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hεd : ε ≤ (d : ℝ) / ((d : ℝ) + 1)) :
    epsOllivierRicci G ε x y = ε * condensedRicci G x y := by
  rw [condensedRicci_eq_linLuYauRicci G hconn hxy, epsOllivierRicci_of_adj G ε hxy]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd1; have hd1_pos : (0 : ℝ) < d + 1 := by positivity
  have hε1 : ε ≤ 1 := hεd.trans ((div_le_one hd1_pos).2 (by linarith))
  have hx := G.degree_pos_of_adj hxy; have hy := G.degree_pos_of_adj hxy.symm
  have hx_wt := isWeightVec_lazyWalkMass G hε0 hε1 hx
  have hy_wt := isWeightVec_lazyWalkMass G hε0 hε1 hy
  have hcoeff : 0 ≤ 1 - ε - ε / (d : ℝ) := by
    have hdiv := (div_le_one hd_pos).2 ((le_div_iff₀ hd1_pos).1 hεd)
    have : ε * ((d : ℝ) + 1) / (d : ℝ) = ε + ε / (d : ℝ) := by field_simp [hd_pos.ne']
    linarith
  obtain ⟨f, hf_lip, hf_eq⟩ :=
    G.exists_lipschitz_sum_mul_sub_eq_graphTransportDist hconn hx_wt hy_wt
  obtain ⟨g, hg_lip, hg1, hg_max⟩ := exists_optimal_excl_potential_with_edge_one G hconn hd hxy
  have hW_le : G.graphTransportDist (lazyWalkMass G ε x) (lazyWalkMass G ε y) ≤
      1 - ε * G.linLuYauRicci x y := calc
    G.graphTransportDist (lazyWalkMass G ε x) (lazyWalkMass G ε y)
        = (1 - ε - ε / (d : ℝ)) * (f x - f y) + (ε / (d : ℝ)) *
            (∑ u ∈ exclNeighborLeft G x y, f u - ∑ v ∈ exclNeighborRight G x y, f v) := by
          rw [← hf_eq, sum_mul_lazyWalkMass_sub_of_regular G hd hd1 ε hxy f]
    _ ≤ (1 - ε - ε / (d : ℝ)) * 1 + (ε / (d : ℝ)) *
          (∑ u ∈ exclNeighborLeft G x y, g u - ∑ v ∈ exclNeighborRight G x y, g v) :=
        add_le_add (mul_le_mul_of_nonneg_left (abs_le.1 (hf_lip x y hxy)).2 hcoeff)
          (mul_le_mul_of_nonneg_left (hg_max f hf_lip) (div_nonneg hε0 hd_pos.le))
    _ = 1 - ε * (G.rwDriftLaplacian g y - G.rwDriftLaplacian g x) := by
        have hreg := sum_mul_lazyWalkMass_sub_of_regular G hd hd1 ε hxy g
        have hlap := sum_mul_lazyWalkMass_sub_eq_rwDriftLaplacian G ε hx hy g
        rw [hg1] at hreg hlap; linarith
    _ ≤ 1 - ε * G.linLuYauRicci x y := by
        have hLLY_le : G.linLuYauRicci x y ≤ G.rwDriftLaplacian g y - G.rwDriftLaplacian g x := by
          rw [linLuYauRicci_def]; refine csInf_le ⟨2 * (1 - G.graphTransportDist
            (lazyWalkMass G (1 / 2) x) (lazyWalkMass G (1 / 2) y)), ?_⟩ ⟨g, hg_lip, hg1, rfl⟩
          rintro _ ⟨h, hhlip, hh1, rfl⟩
          have hle := G.sum_mul_sub_le_graphTransportDist hconn
            (isWeightVec_lazyWalkMass G (ε := 1 / 2) (by norm_num) (by norm_num) hx)
            (isWeightVec_lazyWalkMass G (ε := 1 / 2) (by norm_num) (by norm_num) hy) hhlip
          rw [sum_mul_lazyWalkMass_sub_eq_rwDriftLaplacian G (1 / 2) hx hy h, hh1] at hle; linarith
        nlinarith
  have hW_ge : 1 - ε * G.linLuYauRicci x y ≤
      G.graphTransportDist (lazyWalkMass G ε x) (lazyWalkMass G ε y) := by
    rcases eq_or_lt_of_le hε0 with rfl | hε_pos
    · rw [graphTransportDist_lazyWalkMass_eq_of_le_half G hconn hxy le_rfl (by norm_num)]
    · have hle_inf : (1 - G.graphTransportDist (lazyWalkMass G ε x) (lazyWalkMass G ε y)) / ε ≤
          G.linLuYauRicci x y := by
        rw [linLuYauRicci_def]; refine le_csInf ⟨_, g, hg_lip, hg1, rfl⟩ ?_
        rintro _ ⟨h, hhlip, hh1, rfl⟩
        have hle := G.sum_mul_sub_le_graphTransportDist hconn hx_wt hy_wt hhlip
        rw [sum_mul_lazyWalkMass_sub_eq_rwDriftLaplacian G ε hx hy h, hh1] at hle
        rw [div_le_iff₀ hε_pos]; linarith
      rw [div_le_iff₀ hε_pos] at hle_inf; linarith
  linarith

end RegularScaling

/-! ### 3. Counterexample to Regular-Graph Scaling for Non-Adjacent Pairs -/

section RegularScalingCounterexample

/-- Explicit `32`-edge finset on `Fin 16` defining a connected `4`-regular graph in which the
non-adjacent distance-`2` pair `(0, 1)` violates `κ_ε(0, 1) = ε * 𝕜(0, 1)` at
`ε = d / (d + 1) = 4 / 5`. -/
def regularScalingCounterexampleEdges : Finset (Sym2 (Fin 16)) :=
  { s(0, 2), s(0, 3), s(0, 4), s(0, 5),
    s(1, 2), s(1, 3), s(1, 10), s(1, 11),
    s(2, 4), s(2, 5), s(3, 10), s(3, 11),
    s(4, 6), s(4, 7), s(5, 8), s(5, 9),
    s(6, 7), s(6, 8), s(6, 9), s(7, 8), s(7, 9), s(8, 9),
    s(10, 12), s(10, 13), s(11, 14), s(11, 15),
    s(12, 13), s(12, 14), s(12, 15), s(13, 14), s(13, 15), s(14, 15) }

/-- Connected `4`-regular simple graph on `Fin 16` witnessing that `κ_ε(x, y) = ε * 𝕜(x, y)` on
`[0, d / (d + 1)]` can fail for non-adjacent distinct vertices `x ≠ y`. -/
def regularScalingCounterexampleGraph : SimpleGraph (Fin 16) where
  Adj a b := a ≠ b ∧ s(a, b) ∈ regularScalingCounterexampleEdges
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `regularScalingCounterexampleGraph`. -/
@[simp, grind =]
theorem regularScalingCounterexampleGraph_adj {a b : Fin 16} :
    regularScalingCounterexampleGraph.Adj a b ↔
      a ≠ b ∧ s(a, b) ∈ regularScalingCounterexampleEdges := by rfl

/-- Canonical decidable adjacency instance for `regularScalingCounterexampleGraph`. -/
instance instDecidableRelRegularScalingCounterexampleGraphAdj :
    DecidableRel regularScalingCounterexampleGraph.Adj :=
  fun a b ↦ decidable_of_iff (a ≠ b ∧ s(a, b) ∈ regularScalingCounterexampleEdges)
    regularScalingCounterexampleGraph_adj.symm

/-- `regularScalingCounterexampleGraph` is connected. -/
theorem connected_regularScalingCounterexampleGraph :
    regularScalingCounterexampleGraph.Connected := by
  let G := regularScalingCounterexampleGraph
  have h0 : ∀ v : Fin 16, G.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact (SimpleGraph.Adj.reachable (by decide : G.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by decide : G.Adj 2 1))
    · exact SimpleGraph.Adj.reachable (by decide : G.Adj 0 2)
    · exact SimpleGraph.Adj.reachable (by decide : G.Adj 0 3)
    · exact SimpleGraph.Adj.reachable (by decide : G.Adj 0 4)
    · exact SimpleGraph.Adj.reachable (by decide : G.Adj 0 5)
    · exact (SimpleGraph.Adj.reachable (by decide : G.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by decide : G.Adj 4 6))
    · exact (SimpleGraph.Adj.reachable (by decide : G.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by decide : G.Adj 4 7))
    · exact (SimpleGraph.Adj.reachable (by decide : G.Adj 0 5)).trans
        (SimpleGraph.Adj.reachable (by decide : G.Adj 5 8))
    · exact (SimpleGraph.Adj.reachable (by decide : G.Adj 0 5)).trans
        (SimpleGraph.Adj.reachable (by decide : G.Adj 5 9))
    · exact (SimpleGraph.Adj.reachable (by decide : G.Adj 0 3)).trans
        (SimpleGraph.Adj.reachable (by decide : G.Adj 3 10))
    · exact (SimpleGraph.Adj.reachable (by decide : G.Adj 0 3)).trans
        (SimpleGraph.Adj.reachable (by decide : G.Adj 3 11))
    · exact ((SimpleGraph.Adj.reachable (by decide : G.Adj 0 3)).trans
        (SimpleGraph.Adj.reachable (by decide : G.Adj 3 10))).trans
        (SimpleGraph.Adj.reachable (by decide : G.Adj 10 12))
    · exact ((SimpleGraph.Adj.reachable (by decide : G.Adj 0 3)).trans
        (SimpleGraph.Adj.reachable (by decide : G.Adj 3 10))).trans
        (SimpleGraph.Adj.reachable (by decide : G.Adj 10 13))
    · exact ((SimpleGraph.Adj.reachable (by decide : G.Adj 0 3)).trans
        (SimpleGraph.Adj.reachable (by decide : G.Adj 3 11))).trans
        (SimpleGraph.Adj.reachable (by decide : G.Adj 11 14))
    · exact ((SimpleGraph.Adj.reachable (by decide : G.Adj 0 3)).trans
        (SimpleGraph.Adj.reachable (by decide : G.Adj 3 11))).trans
        (SimpleGraph.Adj.reachable (by decide : G.Adj 11 15))
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

/-- `regularScalingCounterexampleGraph` is `4`-regular. -/
theorem isRegularOfDegree_regularScalingCounterexampleGraph :
    regularScalingCounterexampleGraph.IsRegularOfDegree 4 := by
  have hdeg : ∀ v : Fin 16, regularScalingCounterexampleGraph.degree v = 4 := by decide
  exact hdeg

private lemma sum_ite_pair_snd {α : Type*} [Fintype α] [DecidableEq α] (u a b : α) (w : ℝ) :
    ∑ v : α, (if u = a ∧ v = b then w else 0) = if u = a then w else 0 := by
  by_cases hu : u = a <;> simp [hu]

private lemma sum_ite_pair_fst {α : Type*} [Fintype α] [DecidableEq α] (v a b : α) (w : ℝ) :
    ∑ u : α, (if u = a ∧ v = b then w else 0) = if v = b then w else 0 := by
  by_cases hv : v = b <;> simp [hv]

private lemma sum_sum_mul_ite_pair {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → α → ℝ) (a b : α) (w : ℝ) :
    ∑ u : α, ∑ v : α, d u v * (if u = a ∧ v = b then w else 0) = d a b * w := by
  simp [ite_and, mul_ite]

/-- On `regularScalingCounterexampleGraph`, the distance-`2` non-adjacent pair `(0, 1)` satisfies
`𝕜(0, 1) = 1 / 2` while `κ_{4/5}(0, 1) ≤ 3 / 10 < 2 / 5 = (4 / 5) * 𝕜(0, 1)`, disproving the
unrestricted statement `κ_ε(x, y) = ε * 𝕜(x, y)` for arbitrary `x, y ∈ V` on `0 ≤ ε ≤ d / (d + 1)`
(`CompleteSRGraphRicci.tex`, lines 224–227). -/
theorem regular_scaling_non_adj_counterexample :
    regularScalingCounterexampleGraph.Connected ∧
      regularScalingCounterexampleGraph.IsRegularOfDegree 4 ∧
      (0 : Fin 16) ≠ 1 ∧
      ¬ regularScalingCounterexampleGraph.Adj 0 1 ∧
      regularScalingCounterexampleGraph.dist 0 1 = 2 ∧
      condensedRicci regularScalingCounterexampleGraph 0 1 = 1 / 2 ∧
      epsOllivierRicci regularScalingCounterexampleGraph ((4 : ℝ) / ((4 : ℝ) + 1)) 0 1 ≤
        3 / 10 ∧
      epsOllivierRicci regularScalingCounterexampleGraph ((4 : ℝ) / ((4 : ℝ) + 1)) 0 1 ≠
        ((4 : ℝ) / ((4 : ℝ) + 1)) * condensedRicci regularScalingCounterexampleGraph 0 1 := by
  let G := regularScalingCounterexampleGraph
  have hconn := connected_regularScalingCounterexampleGraph
  have hreg := isRegularOfDegree_regularScalingCounterexampleGraph
  have hne : (0 : Fin 16) ≠ 1 := by decide
  have hnadj : ¬ G.Adj 0 1 := by decide
  have hdist01 : G.dist 0 1 = 2 := by
    have hgt : 1 < G.dist 0 1 := hconn.one_lt_dist_of_ne_of_not_adj hne hnadj
    have hle : G.dist 0 1 ≤ 2 :=
      (G.dist_le (Walk.cons (by decide : G.Adj 0 2)
        (Walk.cons (by decide : G.Adj 2 1) Walk.nil))).trans_eq (by simp)
    omega
  have hdeg0 : G.degree 0 = 4 := hreg 0
  have hdeg1 : G.degree 1 = 4 := hreg 1
  have hN0 : G.neighborFinset 0 = {2, 3, 4, 5} := by decide
  have hN1 : G.neighborFinset 1 = {2, 3, 10, 11} := by decide
  have hadj0 : ∀ v : Fin 16, G.Adj 0 v ↔ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by decide
  have hadj1 : ∀ v : Fin 16, G.Adj 1 v ↔ v = 2 ∨ v = 3 ∨ v = 10 ∨ v = 11 := by decide
  have heps : ∀ ε : ℝ, 0 ≤ ε → ε ≤ 2 / 3 → epsOllivierRicci G ε 0 1 = ε / 2 := by
    intro ε hε0 hε23
    let P : Fin 16 → Fin 16 → ℝ := fun u v ↦
      (if u = 2 ∧ v = 2 then ε / 4 else 0) +
      (if u = 3 ∧ v = 3 then ε / 4 else 0) +
      (if u = 4 ∧ v = 1 then ε / 4 else 0) +
      (if u = 5 ∧ v = 1 then ε / 4 else 0) +
      (if u = 0 ∧ v = 10 then ε / 4 else 0) +
      (if u = 0 ∧ v = 11 then ε / 4 else 0) +
      (if u = 0 ∧ v = 1 then 1 - 3 * ε / 2 else 0)
    have hP_nonneg : ∀ u v : Fin 16, 0 ≤ P u v := fun u v ↦ by
      dsimp only [P]
      have h1 : 0 ≤ 1 - 3 * ε / 2 := by linarith
      have h2 : 0 ≤ ε / 4 := by positivity
      repeat' first | apply add_nonneg | split_ifs <;> linarith
    have hP_snd : ∀ u : Fin 16, ∑ v : Fin 16, P u v = lazyWalkMass G ε 0 u := fun u ↦ by
      dsimp only [P]
      simp only [Finset.sum_add_distrib, sum_ite_pair_snd]
      fin_cases u <;> simp [hadj0, hdeg0]; ring
    have hP_fst : ∀ v : Fin 16, ∑ u : Fin 16, P u v = lazyWalkMass G ε 1 v := fun v ↦ by
      dsimp only [P]
      simp only [Finset.sum_add_distrib, sum_ite_pair_fst]
      fin_cases v <;> simp [hadj1, hdeg1]; ring
    have hP : MeasureTheory.IsDiscreteCoupling (lazyWalkMass G ε 0) (lazyWalkMass G ε 1) P :=
      ⟨hP_nonneg, hP_snd, hP_fst⟩
    have hd41 : G.dist 4 1 ≤ 2 :=
      (G.dist_le (Walk.cons (by decide : G.Adj 4 2)
        (Walk.cons (by decide : G.Adj 2 1) Walk.nil))).trans_eq (by simp)
    have hd51 : G.dist 5 1 ≤ 2 :=
      (G.dist_le (Walk.cons (by decide : G.Adj 5 2)
        (Walk.cons (by decide : G.Adj 2 1) Walk.nil))).trans_eq (by simp)
    have hd010 : G.dist 0 10 ≤ 2 :=
      (G.dist_le (Walk.cons (by decide : G.Adj 0 3)
        (Walk.cons (by decide : G.Adj 3 10) Walk.nil))).trans_eq (by simp)
    have hd011 : G.dist 0 11 ≤ 2 :=
      (G.dist_le (Walk.cons (by decide : G.Adj 0 3)
        (Walk.cons (by decide : G.Adj 3 11) Walk.nil))).trans_eq (by simp)
    have hW_ub : G.graphTransportDist (lazyWalkMass G ε 0) (lazyWalkMass G ε 1) ≤ 2 - ε := by
      refine (G.graphTransportDist_le_of_isDiscreteCoupling hP).trans ?_
      have hcost : ∑ u : Fin 16, ∑ v : Fin 16, (G.dist u v : ℝ) * P u v =
          (G.dist 2 2 : ℝ) * (ε / 4) + (G.dist 3 3 : ℝ) * (ε / 4) +
          (G.dist 4 1 : ℝ) * (ε / 4) + (G.dist 5 1 : ℝ) * (ε / 4) +
          (G.dist 0 10 : ℝ) * (ε / 4) + (G.dist 0 11 : ℝ) * (ε / 4) +
          (G.dist 0 1 : ℝ) * (1 - 3 * ε / 2) := by
        simp only [P, mul_add, Finset.sum_add_distrib, sum_sum_mul_ite_pair]
      rw [hcost, SimpleGraph.dist_self, SimpleGraph.dist_self, hdist01]
      have hd41R : (G.dist 4 1 : ℝ) ≤ 2 := by exact_mod_cast hd41
      have hd51R : (G.dist 5 1 : ℝ) ≤ 2 := by exact_mod_cast hd51
      have hd010R : (G.dist 0 10 : ℝ) ≤ 2 := by exact_mod_cast hd010
      have hd011R : (G.dist 0 11 : ℝ) ≤ 2 := by exact_mod_cast hd011
      have hε4 : 0 ≤ ε / 4 := by positivity
      have h13 : 0 ≤ 1 - 3 * ε / 2 := by linarith
      simp only [Nat.cast_zero, Nat.cast_ofNat, zero_mul, zero_add]
      nlinarith
    let gInt : Fin 16 → ℤ := fun z ↦
      if z = 0 ∨ (4 ≤ z.val ∧ z.val ≤ 9) then 1 else if z = 2 ∨ z = 3 then 0 else -1
    have hgInt_lip : ∀ a b : Fin 16, G.Adj a b → |gInt a - gInt b| ≤ 1 := by decide
    let g : Fin 16 → ℝ := fun z ↦ (gInt z : ℝ)
    have hg_lip : ∀ a b : Fin 16, G.Adj a b → |g a - g b| ≤ 1 := fun a b hab ↦ by
      dsimp only [g]
      rw [← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast hgInt_lip a b hab
    have hW_lb : 2 - ε ≤ G.graphTransportDist (lazyWalkMass G ε 0) (lazyWalkMass G ε 1) := by
      have hle := G.sum_mul_sub_le_graphTransportDist hconn
        (isWeightVec_lazyWalkMass G hε0 (by linarith) (by rw [hdeg0]; decide))
        (isWeightVec_lazyWalkMass G hε0 (by linarith) (by rw [hdeg1]; decide)) hg_lip
      have hval : ∑ z : Fin 16, g z * (lazyWalkMass G ε 0 z - lazyWalkMass G ε 1 z) = 2 - ε := by
        rw [sum_mul_lazyWalkMass_sub G ε 0 1 g, hdeg0, hdeg1, hN0, hN1]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        norm_num [g, gInt]
        ring
      linarith
    have hW_eq : G.graphTransportDist (lazyWalkMass G ε 0) (lazyWalkMass G ε 1) = 2 - ε :=
      le_antisymm hW_ub hW_lb
    rw [epsOllivierRicci_def, hW_eq, hdist01]
    norm_num
    ring
  have hlim : condensedRicci G 0 1 = 1 / 2 := by
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        epsOllivierRicci G ε 0 1 / ε = 1 / 2 := by
      filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0)
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 2 / 3))] with ε hε
      rw [heps ε hε.1.le hε.2.le]
      field_simp [hε.1.ne']
    rw [condensedRicci_def]
    exact (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).limUnder_eq
  let fInt : Fin 16 → ℤ := fun z ↦
    if 4 ≤ z.val ∧ z.val ≤ 9 then 3
    else if z = 0 ∨ z = 2 then 2
    else if z = 1 ∨ z = 3 then 1 else 0
  have hfInt_lip : ∀ a b : Fin 16, G.Adj a b → |fInt a - fInt b| ≤ 1 := by decide
  let f : Fin 16 → ℝ := fun z ↦ (fInt z : ℝ)
  have hf_lip : ∀ a b : Fin 16, G.Adj a b → |f a - f b| ≤ 1 := fun a b hab ↦ by
    dsimp only [f]
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast hfInt_lip a b hab
  have hW_45 : 7 / 5 ≤ G.graphTransportDist (lazyWalkMass G ((4 : ℝ) / ((4 : ℝ) + 1)) 0)
      (lazyWalkMass G ((4 : ℝ) / ((4 : ℝ) + 1)) 1) := by
    have hle := G.sum_mul_sub_le_graphTransportDist hconn
      (isWeightVec_lazyWalkMass G (ε := ((4 : ℝ) / ((4 : ℝ) + 1))) (by norm_num) (by norm_num)
        (by rw [hdeg0]; decide))
      (isWeightVec_lazyWalkMass G (ε := ((4 : ℝ) / ((4 : ℝ) + 1))) (by norm_num) (by norm_num)
        (by rw [hdeg1]; decide)) hf_lip
    have hval : ∑ z : Fin 16, f z * (lazyWalkMass G ((4 : ℝ) / ((4 : ℝ) + 1)) 0 z -
        lazyWalkMass G ((4 : ℝ) / ((4 : ℝ) + 1)) 1 z) = 7 / 5 := by
      rw [sum_mul_lazyWalkMass_sub G _ 0 1 f, hdeg0, hdeg1, hN0, hN1]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num [f, fInt]
    linarith
  have hkap_ub : epsOllivierRicci G ((4 : ℝ) / ((4 : ℝ) + 1)) 0 1 ≤ 3 / 10 := by
    rw [epsOllivierRicci_def, hdist01]
    norm_num at hW_45 ⊢
    linarith
  refine ⟨hconn, hreg, hne, hnadj, hdist01, hlim, hkap_ub, ?_⟩
  rw [hlim]
  linarith

end RegularScalingCounterexample

end Papers.arxiv_1907_06733
