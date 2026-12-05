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

public import PaperLib.Combinatorics.DistanceRegular.SquareGrid
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_1907_06733.CoreNeighborhood
public import Papers.arxiv_1907_06733.EdgeMatching

import PaperLib.Combinatorics.SpectralGraph.StronglyRegular

/-!
# Isomorphism Invariance, Regular Pinching, and the $4 \times 4$ Rook's Graph

Formalization of graph-isomorphism invariance for transport distance, matchings, and condensed
Ricci curvature, regular-graph coupling and Kantorovich-potential pinching helpers, and the
$4 \times 4$ Rook's graph (`(16, 6, 2, 2)`, extended girth `3`, perfect exclusive-neighborhood
matching `m = 3`, edge condensed Ricci curvature `2 / 3`, and pentagon-set evaluation
`|P_{(0,0),(1,0)}| = 6`) from Section 1 and Section 4 of Bonini, Carroll, Dinh, Dye, Frederick,
and Pearse, *Condensed Ricci Curvature of Complete and Strongly Regular Graphs*
(`arXiv:1907.06733v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1907_06733.graphTransportDist_map_iso`, `sym2EquivEmbedding`, `betweenIso`,
  `betweenIso_toEquiv`, `isMatchingSet_map_iso`, `isMaxEdgeMatching_map_iso`,
  `isMaxEdgeMatching_between_map_iso`, `isPerfectEdgeMatchingBetween_map_iso`,
  `lazyWalkMass_map_iso`, `epsOllivierRicci_map_iso`, `condensedRicci_map_iso`,
  `exclNeighborLeft_map_iso`, `exclNeighborRight_map_iso`.
- `Papers.arxiv_1907_06733.condensedRicci_le_of_exclPotential`,
  `le_condensedRicci_of_exclPerm`, `condensedRicci_of_exclPerm_adj`.
- `Papers.arxiv_1907_06733.rookGraph`, `rookGraph_def`, `isSRGWith_rookGraph`,
  `egirth_rookGraph`, `exists_iso_rookGraph_of_adj`,
  `exists_isPerfectEdgeMatchingBetween_rookGraph`, `exists_isMaxEdgeMatching_rookGraph`,
  `condensedRicci_rookGraph`, `pentagonSet_rookGraph_base`, `card_pentagonSet_rookGraph_base`,
  `card_pentagonSet_rookGraph_counterexample`.

## Source correspondence

- `CompleteSRGraphRicci.tex`: Section 1 (,
  line 130) and Section 4 (, line 349).

## Formalization Notes

- In Section 4 (, line 349 of `CompleteSRGraphRicci.tex`,
  `arXiv:1907.06733v1`), the displayed core-neighborhood count writes $|P_{xy}| = n - 2d - \alpha$;
  the sign before $\alpha$ should be $+$ (`|P_{xy}| = n - 2d + \alpha`), since
  $1 + 1 + \alpha + 2(d - \alpha - 1) = 2d - \alpha$. On `squareGridGraph (Fin 4)` with parameters
  `(16, 6, 2, 2)`, `card_pentagonSet_rookGraph_counterexample` verifies
  `|P_{(0,0),(1,0)}| = 6 = 16 - 2 * 6 + 2`, whereas `16 - 2 * 6 - 2 = 2 ≠ 6`.
-/

public section

namespace Papers.arxiv_1907_06733

open SimpleGraph
open scoped BigOperators

/-! ### 1. Graph Isomorphism Invariance of Transport, Curvature, and Matchings -/

section IsoTransport

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphisms preserve shortest-path transport distance along pullback of weights. -/
theorem graphTransportDist_map_iso [Fintype V] [Fintype W] (e : G ≃g H) (a b : W → ℝ) :
    H.graphTransportDist a b = G.graphTransportDist (a ∘ e) (b ∘ e) := by
  rw [graphTransportDist_def, graphTransportDist_def]
  congr 1; ext r; constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨fun u v ↦ Q (e u) (e v), (MeasureTheory.isDiscreteCoupling_iff _ _ _).mpr
      ⟨fun u v ↦ hQ.nonneg _ _,
        fun u ↦ (e.toEquiv.sum_comp (fun w ↦ Q (e u) w)).trans (hQ.sum_snd (e u)),
        fun v ↦ (e.toEquiv.sum_comp (fun w ↦ Q w (e v))).trans (hQ.sum_fst (e v))⟩, ?_⟩
    rw [← e.toEquiv.sum_comp]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← e.toEquiv.sum_comp]; exact Finset.sum_congr rfl fun v _ ↦
      congrArg (· * Q (e u) (e v)) (congrArg Nat.cast (e.dist_eq u v))
  · rintro ⟨P, hP, rfl⟩
    refine ⟨fun w₁ w₂ ↦ P (e.symm w₁) (e.symm w₂), (MeasureTheory.isDiscreteCoupling_iff _ _ _).mpr
      ⟨fun _ _ ↦ hP.nonneg _ _,
        fun w₁ ↦ (e.symm.toEquiv.sum_comp (fun v ↦ P (e.symm w₁) v)).trans
          (by simpa [Function.comp_apply] using hP.sum_snd (e.symm w₁)),
        fun w₂ ↦ (e.symm.toEquiv.sum_comp (fun u ↦ P u (e.symm w₂))).trans
          (by simpa [Function.comp_apply] using hP.sum_fst (e.symm w₂))⟩, ?_⟩
    rw [← e.toEquiv.sum_comp]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← e.toEquiv.sum_comp]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    change (G.dist u v : ℝ) * P u v = (H.dist (e u) (e v) : ℝ) * P (e.symm (e u)) (e.symm (e v))
    simp [e.dist_eq]

/-- The embedding `Sym2 V ↪ Sym2 W` induced by an equivalence `V ≃ W`. -/
def sym2EquivEmbedding (e : V ≃ W) : Sym2 V ↪ Sym2 W :=
  ⟨Sym2.map e, Function.LeftInverse.injective (g := Sym2.map e.symm) fun z ↦ by
    rcases z with ⟨_, _⟩; simp⟩

/-- Evaluation of `sym2EquivEmbedding`. -/
@[simp, grind =]
theorem sym2EquivEmbedding_apply (e : V ≃ W) (z : Sym2 V) :
    sym2EquivEmbedding e z = Sym2.map e z := by rfl

private lemma mem_map_iso_iff (e : G ≃g H) {S : Finset V} {z : V} :
    e z ∈ S.map e.toEquiv.toEmbedding ↔ z ∈ S := by
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨a, ha, heq⟩ ↦ e.injective heq ▸ ha, fun hz ↦ ⟨z, hz, rfl⟩⟩

/-- A graph isomorphism `e : G ≃g H` restricts to an isomorphism between the bipartite spanning
subgraphs `G.between S T` and `H.between (e '' S) (e '' T)`. -/
def betweenIso (e : G ≃g H) (S T : Set V) :
    G.between S T ≃g H.between (e '' S) (e '' T) :=
  ⟨e.toEquiv, fun {_ _} ↦ by
    change (H.between (e '' S) (e '' T)).Adj (e _) (e _) ↔ (G.between S T).Adj _ _
    simp only [between_adj, e.map_adj_iff, e.injective.mem_set_image]⟩

/-- Underlying equivalence of `betweenIso`. -/
@[simp]
theorem betweenIso_toEquiv (e : G ≃g H) (S T : Set V) :
    (betweenIso e S T).toEquiv = e.toEquiv := by rfl

/-- Graph isomorphisms preserve finite edge matchings. -/
theorem isMatchingSet_map_iso (e : G ≃g H) {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    H.IsMatchingSet
      ((M.map (sym2EquivEmbedding e.toEquiv) : Finset (Sym2 W)) : Set (Sym2 W)) := by
  simpa [Finset.coe_map] using (e.isMatchingSet_image_iff (M : Set (Sym2 V))).mpr hM

/-- Graph isomorphisms preserve maximum finite edge matchings. -/
theorem isMaxEdgeMatching_map_iso (e : G ≃g H) {M : Finset (Sym2 V)}
    (hM : IsMaxEdgeMatching G M) : IsMaxEdgeMatching H (M.map (sym2EquivEmbedding e.toEquiv)) :=
  (isMaxEdgeMatching_def _ _).mpr ⟨isMatchingSet_map_iso e hM.isMatchingSet, fun _ hM' ↦ by
    simpa using hM.card_le (isMatchingSet_map_iso e.symm hM')⟩

/-- Graph isomorphisms preserve maximum edge matchings on `SimpleGraph.between`. -/
theorem isMaxEdgeMatching_between_map_iso (e : G ≃g H) {S T : Finset V}
    {M : Finset (Sym2 V)} (hM : IsMaxEdgeMatching (G.between (S : Set V) (T : Set V)) M) :
    IsMaxEdgeMatching
      (H.between ((S.map e.toEquiv.toEmbedding : Finset W) : Set W)
        ((T.map e.toEquiv.toEmbedding : Finset W) : Set W))
      (M.map (sym2EquivEmbedding e.toEquiv)) := by
  simpa [Finset.coe_map] using
    isMaxEdgeMatching_map_iso (betweenIso e (S : Set V) (T : Set V)) hM

/-- Graph isomorphisms preserve perfect edge matchings between disjoint vertex subsets. -/
theorem isPerfectEdgeMatchingBetween_map_iso (e : G ≃g H) {S T : Finset V} {M : Finset (Sym2 V)}
    (hM : IsPerfectEdgeMatchingBetween G S T M) :
    IsPerfectEdgeMatchingBetween H (S.map e.toEquiv.toEmbedding) (T.map e.toEquiv.toEmbedding)
      (M.map (sym2EquivEmbedding e.toEquiv)) := by
  rw [isPerfectEdgeMatchingBetween_def] at hM ⊢
  have hcov {U : Finset V} (hU : ∀ u ∈ U, ∃ c ∈ M, u ∈ c) (w)
      (hw : w ∈ U.map e.toEquiv.toEmbedding) :
      ∃ c ∈ M.map (sym2EquivEmbedding e.toEquiv), w ∈ c := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨⟨a, b⟩, hc, huc⟩ := hU u hu
    exact ⟨_, Finset.mem_map_of_mem _ hc, by simpa using huc⟩
  refine ⟨Finset.disjoint_left.mpr fun w hwS hwT ↦ ?_, ?_, hcov hM.2.2.1, hcov hM.2.2.2⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hwS
    exact Finset.disjoint_left.mp hM.1 hs ((mem_map_iso_iff e).mp hwT)
  · simpa [Finset.coe_map] using
      isMatchingSet_map_iso (betweenIso e (S : Set V) (T : Set V)) hM.2.1

end IsoTransport

section IsoCurvature

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]

/-- Graph isomorphisms preserve the `ε`-active lazy random walk probability mass function. -/
theorem lazyWalkMass_map_iso (e : G ≃g H) (ε : ℝ) (x y : V) :
    lazyWalkMass H ε (e x) (e y) = lazyWalkMass G ε x y := by
  simp [lazyWalkMass_def, e.injective.eq_iff, e.map_adj_iff, e.degree_eq x]

/-- Graph isomorphisms preserve the `ε`-Ollivier–Ricci curvature on all pairs of vertices. -/
theorem epsOllivierRicci_map_iso (e : G ≃g H) (ε : ℝ) (x y : V) :
    epsOllivierRicci H ε (e x) (e y) = epsOllivierRicci G ε x y := by
  rw [epsOllivierRicci_def, epsOllivierRicci_def, graphTransportDist_map_iso e, e.dist_eq,
    show lazyWalkMass H ε (e x) ∘ e = lazyWalkMass G ε x from funext (lazyWalkMass_map_iso e ε x),
    show lazyWalkMass H ε (e y) ∘ e = lazyWalkMass G ε y from funext (lazyWalkMass_map_iso e ε y)]

/-- Graph isomorphisms preserve the condensed (Lin–Lu–Yau) Ricci curvature on all vertex pairs. -/
theorem condensedRicci_map_iso (e : G ≃g H) (x y : V) :
    condensedRicci H (e x) (e y) = condensedRicci G x y := by
  simp only [condensedRicci_def, epsOllivierRicci_map_iso e]

/-- Graph isomorphisms map `exclNeighborLeft` of `(x, y)` to `exclNeighborLeft` of `(e x, e y)`. -/
theorem exclNeighborLeft_map_iso (e : G ≃g H) (x y : V) :
    (exclNeighborLeft G x y).map e.toEquiv.toEmbedding = exclNeighborLeft H (e x) (e y) := by
  ext w; obtain ⟨z, rfl⟩ := e.surjective w
  rw [mem_map_iso_iff, mem_exclNeighborLeft_iff, mem_exclNeighborLeft_iff, e.map_adj_iff,
    e.map_adj_iff, e.injective.ne_iff]

/-- Graph isomorphisms map `exclNeighborRight` of `(x, y)` to `exclNeighborRight` of
`(e x, e y)`. -/
theorem exclNeighborRight_map_iso (e : G ≃g H) (x y : V) :
    (exclNeighborRight G x y).map e.toEquiv.toEmbedding = exclNeighborRight H (e x) (e y) := by
  rw [exclNeighborRight_eq_exclNeighborLeft_swap G, exclNeighborRight_eq_exclNeighborLeft_swap H]
  exact exclNeighborLeft_map_iso e y x

end IsoCurvature

/-! ### 2. Regular-Graph Coupling and Potential Pinching Helpers -/

section RegularPinching

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Upper bound on edge condensed Ricci curvature of a connected `d`-regular graph (`1 ≤ d`) from
an edge-`1`-Lipschitz potential `f` with `f x - f y = 1`, expressed via exclusive neighbor sums. -/
theorem condensedRicci_le_of_exclPotential (hconn : G.Connected) {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hd1 : 1 ≤ d) {x y : V} (hxy : G.Adj x y) {f : V → ℝ}
    (hf_lip : ∀ u v, G.Adj u v → |f u - f v| ≤ 1) (hf_xy : f x - f y = 1) :
    condensedRicci G x y ≤
      ((d : ℝ) + 1 - (∑ u ∈ exclNeighborLeft G x y, f u -
        ∑ v ∈ exclNeighborRight G x y, f v)) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd1
  have hle := condensedRicci_le_of_lipschitz G hconn hxy hf_lip
  rw [sum_mul_lazyWalkMass_sub_of_regular G hd hd1 (1 / 2) hxy f, hf_xy] at hle
  exact hle.trans_eq (by field_simp [hd_pos.ne']; ring)

private lemma lazyWalkMass_half_split {d : ℕ} (hd : G.IsRegularOfDegree d) {x y : V}
    (hxy : G.Adj x y) (u : V) :
    (if u = x then 1 / 2 - 1 / (2 * (d : ℝ)) else 0) +
      (if u ∈ ({x} ∪ {y} ∪ triangleSet G x y : Finset V) then 1 / (2 * (d : ℝ)) else 0) +
      (if u ∈ exclNeighborLeft G x y then 1 / (2 * (d : ℝ)) else 0) =
      lazyWalkMass G (1 / 2) x u := by
  rw [lazyWalkMass_def, hd.degree_eq x]
  simp only [Finset.mem_union, Finset.mem_singleton, mem_triangleSet_iff, mem_exclNeighborLeft_iff]
  by_cases hux : u = x
  · subst hux; simp; ring
  · by_cases hadj : G.Adj x u
    · by_cases huy : u = y
      · subst huy; simp [hux, hadj]; ring
      · by_cases hyu : G.Adj y u <;> simp [hux, hadj, huy, hyu] <;> ring
    · simp [hux, hadj, show u ≠ y from fun h ↦ hadj (h ▸ hxy)]

/-- Lower bound on edge condensed Ricci curvature of a connected `d`-regular graph (`1 ≤ d`) from
a permutation `σ` mapping `exclNeighborLeft G x y` bijectively onto `exclNeighborRight G x y`. -/
theorem le_condensedRicci_of_exclPerm (hconn : G.Connected) {d : ℕ}
    (hd : G.IsRegularOfDegree d) (hd1 : 1 ≤ d) {x y : V} (hxy : G.Adj x y) (σ : Equiv.Perm V)
    (hσL : ∀ u ∈ exclNeighborLeft G x y, σ u ∈ exclNeighborRight G x y)
    (hσR : ∀ v ∈ exclNeighborRight G x y, σ.symm v ∈ exclNeighborLeft G x y) :
    ((d : ℝ) + 1 - ∑ u ∈ exclNeighborLeft G x y, (G.dist u (σ u) : ℝ)) / (d : ℝ) ≤
      condensedRicci G x y := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd1
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  let c : ℝ := 1 / (2 * (d : ℝ))
  have hc_le : c ≤ 1 / 2 := by
    dsimp only [c]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let D : Finset V := {x} ∪ {y} ∪ triangleSet G x y
  let P₁ : V → V → ℝ := fun u v ↦ if u = x then (if v = y then 1 / 2 - c else 0) else 0
  let P₂ : V → V → ℝ := fun u v ↦ if u = v then (if v ∈ D then c else 0) else 0
  let P₃ : V → V → ℝ := fun u v ↦
    if u ∈ exclNeighborLeft G x y then (if v = σ u then c else 0) else 0
  let P : V → V → ℝ := fun u v ↦ P₁ u v + P₂ u v + P₃ u v
  have hP : MeasureTheory.IsDiscreteCoupling (lazyWalkMass G (1 / 2) x)
      (lazyWalkMass G (1 / 2) y) P := by
    rw [MeasureTheory.isDiscreteCoupling_iff]
    refine ⟨fun u v ↦ add_nonneg (add_nonneg ?_ ?_) ?_, fun u ↦ ?_, fun v ↦ ?_⟩
    · dsimp only [P₁]; split_ifs <;> linarith
    · dsimp only [P₂]; split_ifs <;> positivity [c]
    · dsimp only [P₃]; split_ifs <;> positivity [c]
    · simp only [P, Finset.sum_add_distrib]
      have hs1 : ∑ v, P₁ u v = if u = x then 1 / 2 - c else 0 := by
        by_cases hux : u = x <;> simp [P₁, hux]
      have hs3 : ∑ v, P₃ u v = if u ∈ exclNeighborLeft G x y then c else 0 := by
        dsimp only [P₃]; split_ifs <;> simp
      rw [hs1, show ∑ v, P₂ u v = if u ∈ D then c else 0 by simp [P₂], hs3]
      exact lazyWalkMass_half_split hd hxy u
    · simp only [P, Finset.sum_add_distrib]
      have hc3 : ∑ u, P₃ u v = if v ∈ exclNeighborRight G x y then c else 0 := by
        split_ifs with hvR
        · have hterm : ∀ u, P₃ u v = if u = σ.symm v then c else 0 := fun u ↦ by
            by_cases hu : u = σ.symm v
            · simp only [P₃, eq_true (hu ▸ hσR v hvR),
                eq_true (show v = σ u by rw [hu, σ.apply_symm_apply]), eq_true hu, ↓reduceIte]
            · simp only [P₃, eq_false (show v ≠ σ u from fun h ↦ hu (by rw [h,
                σ.symm_apply_apply])), eq_false hu, ↓reduceIte, ite_self]
          simp_rw [hterm]; simp
        · refine Finset.sum_eq_zero fun u _ ↦ ?_
          by_cases huL : u ∈ exclNeighborLeft G x y
          · simp only [P₃, eq_true huL, eq_false (show v ≠ σ u from fun h ↦ hvR (h ▸ hσL u huL)),
              ↓reduceIte]
          · simp only [P₃, eq_false huL, ↓reduceIte]
      have hD_symm : D = {y} ∪ {x} ∪ triangleSet G y x := by
        ext z; simp only [D, Finset.mem_union, Finset.mem_singleton, triangleSet_comm G x y]; tauto
      rw [show ∑ u, P₁ u v = if v = y then 1 / 2 - c else 0 by simp [P₁],
        show ∑ u, P₂ u v = if v ∈ D then c else 0 by simp [P₂], hc3, hD_symm,
        exclNeighborRight_eq_exclNeighborLeft_swap G]
      exact lazyWalkMass_half_split hd hxy.symm v
  have hcost : ∑ u, ∑ v, (G.dist u v : ℝ) * P u v =
      (1 / 2 - c) + c * ∑ u ∈ exclNeighborLeft G x y, (G.dist u (σ u) : ℝ) := by
    simp only [P, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ u, ∑ v, (G.dist u v : ℝ) * P₁ u v = 1 / 2 - c := by
      simp [P₁, SimpleGraph.dist_eq_one_iff_adj.2 hxy]
    have h3 : ∑ u, ∑ v, (G.dist u v : ℝ) * P₃ u v =
        c * ∑ u ∈ exclNeighborLeft G x y, (G.dist u (σ u) : ℝ) := by
      have hinner : ∀ u, ∑ v, (G.dist u v : ℝ) * P₃ u v =
          if u ∈ exclNeighborLeft G x y then c * (G.dist u (σ u) : ℝ) else 0 := fun u ↦ by
        dsimp only [P₃]; split_ifs <;> simp [mul_comm]
      simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    rw [h1, show ∑ u, ∑ v, (G.dist u v : ℝ) * P₂ u v = 0 by simp [P₂], h3]; ring
  have hlb := le_condensedRicci_of_isDiscreteCoupling G hconn hxy hP
  rw [hcost] at hlb
  exact (le_of_eq (by dsimp only [c]; field_simp [hd_pos.ne']; ring)).trans hlb

/-- Exact formula `(α + 2) / d` for edge condensed Ricci curvature of a connected `d`-regular
graph (`1 ≤ d`) when a permutation `σ` matches every `u ∈ exclNeighborLeft G x y` to an adjacent
partner `σ u ∈ exclNeighborRight G x y`. -/
theorem condensedRicci_of_exclPerm_adj (hconn : G.Connected) {d α : ℕ}
    (hd : G.IsRegularOfDegree d) (hd1 : 1 ≤ d) {x y : V} (hxy : G.Adj x y)
    (hα : (triangleSet G x y).card = α) (σ : Equiv.Perm V)
    (hσL : ∀ u ∈ exclNeighborLeft G x y, σ u ∈ exclNeighborRight G x y ∧ G.Adj u (σ u))
    (hσR : ∀ v ∈ exclNeighborRight G x y, σ.symm v ∈ exclNeighborLeft G x y) :
    condensedRicci G x y = ((α : ℝ) + 2) / (d : ℝ) := by
  have hdeg_split : d = (exclNeighborLeft G x y).card + α + 1 := by
    rw [← hd.degree_eq x, ← hα]; exact degree_eq_card_exclNeighborLeft_add G hxy
  have hlb := le_condensedRicci_of_exclPerm hconn hd hd1 hxy σ (fun u hu ↦ (hσL u hu).1) hσR
  rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun u hu ↦ by
    simp [SimpleGraph.dist_eq_one_iff_adj.2 (hσL u hu).2]] at hlb
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hlb
  let f : V → ℝ := fun z ↦ if z = x ∨ z ∈ exclNeighborLeft G x y then 1 else 0
  have hy : ¬ (y = x ∨ y ∈ exclNeighborLeft G x y) := by
    intro h
    cases h with
    | inl h => exact G.loopless.irrefl _ (h ▸ hxy)
    | inr hyL => exact ((mem_exclNeighborLeft_iff G).1 hyL).2.2 rfl
  have hfx : f x = 1 := ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h
  have hfy : f y = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hy
  have hsumL : ∑ u ∈ exclNeighborLeft G x y, f u = ∑ _u ∈ exclNeighborLeft G x y, (1 : ℝ) :=
    Finset.sum_congr rfl fun u hu ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hu) h
  have hsumR : ∑ v ∈ exclNeighborRight G x y, f v = 0 :=
    Finset.sum_eq_zero fun v hv ↦ ite_eq_right_iff.mpr fun h ↦ False.elim <| by
      cases h with
      | inl h => exact ((mem_exclNeighborRight_iff G).1 hv).2.2 h
      | inr hvL =>
        exact ((mem_exclNeighborLeft_iff G).1 hvL).2.1 ((mem_exclNeighborRight_iff G).1 hv).1
  have hub := condensedRicci_le_of_exclPotential hconn hd hd1 hxy
    (f := f) (fun _ _ _ ↦ by dsimp only [f]; split_ifs <;> norm_num)
    (by rw [hfx, hfy]; ring)
  rw [hsumL, hsumR, sub_zero] at hub
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hub
  have hcast : ((d : ℝ) + 1 - ((exclNeighborLeft G x y).card : ℝ)) / (d : ℝ) =
      ((α : ℝ) + 2) / (d : ℝ) := by
    rw [show (d : ℝ) = ((exclNeighborLeft G x y).card : ℝ) + (α : ℝ) + 1 by
      exact_mod_cast hdeg_split]; ring
  rw [hcast] at hlb hub; exact le_antisymm hub hlb

end RegularPinching

/-! ### 3. The $4 \times 4$ Rook's Graph and Pentagon-Count Evaluation -/

/-- The $4 \times 4$ Rook's graph (`squareGridGraph (Fin 4)`), a strongly regular graph with
parameters `(16, 6, 2, 2)` and extended girth `3`. -/
abbrev rookGraph : SimpleGraph (Fin 4 × Fin 4) := squareGridGraph (Fin 4)

/-- Definitional equation for `rookGraph`. -/
theorem rookGraph_def : rookGraph = squareGridGraph (Fin 4) := by rfl

/-- The $4 \times 4$ Rook's graph is strongly regular with parameters `(16, 6, 2, 2)`. -/
theorem isSRGWith_rookGraph : rookGraph.IsSRGWith 16 6 2 2 := by
  simpa using isSRGWith_squareGridGraph (α := Fin 4) (by decide)

/-- The $4 \times 4$ Rook's graph has extended girth `3`. -/
theorem egirth_rookGraph : rookGraph.egirth = 3 := by
  refine le_antisymm ?_ (by rw [le_egirth]; intro _ c hc; exact_mod_cast hc.three_le_length)
  let w : rookGraph.Walk (0, 0) (0, 0) :=
    .cons (by decide : rookGraph.Adj (0, 0) (1, 0))
      (.cons (by decide : rookGraph.Adj (1, 0) (2, 0))
        (.cons (by decide : rookGraph.Adj (2, 0) (0, 0)) .nil))
  exact ((Walk.cons_isCycle_iff _ _).mpr ⟨by simp [Walk.isPath_def], by decide⟩
    : w.IsCycle).egirth_le_length

private def squareGridProdCongrIso {α : Type*} (σ₁ σ₂ : Equiv.Perm α) :
    squareGridGraph α ≃g squareGridGraph α :=
  ⟨Equiv.prodCongr σ₁ σ₂, fun {p q} ↦ by
    rcases p with ⟨_, _⟩; rcases q with ⟨_, _⟩
    simp [squareGridGraph_adj, σ₁.injective.eq_iff, σ₂.injective.eq_iff]⟩

private def squareGridSwapCoordsIso (α : Type*) : squareGridGraph α ≃g squareGridGraph α :=
  ⟨Equiv.prodComm α α, fun {p q} ↦ by
    rcases p with ⟨_, _⟩; rcases q with ⟨_, _⟩
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, squareGridGraph_adj]; tauto⟩

private lemma exists_perm_fin_four_two {a₁ a₂ : Fin 4} (hne : a₁ ≠ a₂) :
    ∃ σ : Equiv.Perm (Fin 4), σ a₁ = 0 ∧ σ a₂ = 1 := by
  let τ₁ : Equiv.Perm (Fin 4) := Equiv.swap a₁ 0
  have hne0 : τ₁ a₂ ≠ 0 := fun h ↦ hne (τ₁.injective ((Equiv.swap_apply_left a₁ 0).trans h.symm))
  refine ⟨τ₁.trans (Equiv.swap (τ₁ a₂) 1), ?_, by simp [τ₁]⟩
  simp only [Equiv.trans_apply, τ₁, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne hne0.symm (by decide)

/-- Edge transitivity of `rookGraph`: every oriented edge `(u, v)` maps to `((0, 0), (1, 0))`. -/
theorem exists_iso_rookGraph_of_adj {u v : Fin 4 × Fin 4} (huv : rookGraph.Adj u v) :
    ∃ e : rookGraph ≃g rookGraph, e u = (0, 0) ∧ e v = (1, 0) := by
  rcases u with ⟨u₁, u₂⟩; rcases v with ⟨v₁, v₂⟩
  rcases squareGridGraph_adj.mp huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · dsimp only at h1 h2; subst h1; obtain ⟨σ₁, hσ₁u, hσ₁v⟩ := exists_perm_fin_four_two h2
    refine ⟨(squareGridSwapCoordsIso (Fin 4)).trans
      (squareGridProdCongrIso σ₁ (Equiv.swap u₁ 0)), ?_, ?_⟩ <;>
      ext <;> simp [squareGridSwapCoordsIso, squareGridProdCongrIso, hσ₁u, hσ₁v]
  · dsimp only at h1 h2; subst h2; obtain ⟨σ₁, hσ₁u, hσ₁v⟩ := exists_perm_fin_four_two h1
    refine ⟨squareGridProdCongrIso σ₁ (Equiv.swap u₂ 0), ?_, ?_⟩ <;>
      ext <;> simp [squareGridProdCongrIso, hσ₁u, hσ₁v]

private lemma triangleSet_rookGraph_base :
    triangleSet rookGraph (0, 0) (1, 0) = {(2, 0), (3, 0)} := by
  ext z; simp only [mem_triangleSet_iff]; revert z; decide

private lemma exclNeighborLeft_rookGraph_base :
    exclNeighborLeft rookGraph (0, 0) (1, 0) = {(0, 1), (0, 2), (0, 3)} := by
  ext z; simp only [mem_exclNeighborLeft_iff]; revert z; decide

private lemma exclNeighborRight_rookGraph_base :
    exclNeighborRight rookGraph (0, 0) (1, 0) = {(1, 1), (1, 2), (1, 3)} := by
  ext z; simp only [mem_exclNeighborRight_iff]; revert z; decide

private lemma isPerfectEdgeMatchingBetween_rookGraph_base :
    let M : Finset (Sym2 (Fin 4 × Fin 4)) :=
      {s((0, 1), (1, 1)), s((0, 2), (1, 2)), s((0, 3), (1, 3))}
    IsPerfectEdgeMatchingBetween rookGraph (exclNeighborLeft rookGraph (0, 0) (1, 0))
      (exclNeighborRight rookGraph (0, 0) (1, 0)) M ∧ M.card = 3 := by
  intro M
  rw [exclNeighborLeft_rookGraph_base, exclNeighborRight_rookGraph_base,
    isPerfectEdgeMatchingBetween_def, isMatchingSet_coe_iff]
  refine ⟨⟨by decide, ⟨fun e he ↦ ?_, fun v e₁ he₁ e₂ he₂ hv₁ hv₂ ↦ ?_⟩, ?_, ?_⟩, by decide⟩
  · simp only [M, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp [mem_edgeSet, between_adj]
  · simp only [M, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
    rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl
    all_goals simp only [Sym2.mem_iff] at hv₁ hv₂
    all_goals rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;>
      first | rfl | exact absurd h (by decide)
  · decide
  · decide

/-- Every edge `u ~ v` of `rookGraph` admits a perfect edge matching of size `3` between `N_u` and
`N_v`. -/
theorem exists_isPerfectEdgeMatchingBetween_rookGraph {u v : Fin 4 × Fin 4}
    (huv : rookGraph.Adj u v) :
    ∃ M : Finset (Sym2 (Fin 4 × Fin 4)),
      IsPerfectEdgeMatchingBetween rookGraph (exclNeighborLeft rookGraph u v)
        (exclNeighborRight rookGraph u v) M ∧ M.card = 3 := by
  obtain ⟨e, heu, hev⟩ := exists_iso_rookGraph_of_adj huv
  obtain ⟨hperf, hcard⟩ := isPerfectEdgeMatchingBetween_rookGraph_base
  have himg := isPerfectEdgeMatchingBetween_map_iso e.symm hperf
  rw [exclNeighborLeft_map_iso, exclNeighborRight_map_iso,
    show e.symm (0, 0) = u by rw [← heu]; simp,
    show e.symm (1, 0) = v by rw [← hev]; simp] at himg
  exact ⟨_, himg, (Finset.card_map _).trans hcard⟩

/-- On every edge `u ~ v` of `rookGraph`, the maximum matching between `N_u` and `N_v` has size
`3`. -/
theorem exists_isMaxEdgeMatching_rookGraph {u v : Fin 4 × Fin 4} (huv : rookGraph.Adj u v) :
    ∃ M : Finset (Sym2 (Fin 4 × Fin 4)),
      IsMaxEdgeMatching (rookGraph.between (exclNeighborLeft rookGraph u v : Set _)
        (exclNeighborRight rookGraph u v : Set _)) M ∧ M.card = 3 := by
  obtain ⟨M, hperf, hcard⟩ := exists_isPerfectEdgeMatchingBetween_rookGraph huv
  exact ⟨M, hperf.isMaxEdgeMatching_between, hcard⟩

/-- Every edge of the $4 \times 4$ Rook's graph has condensed Ricci curvature `2 / 3`. -/
theorem condensedRicci_rookGraph {u v : Fin 4 × Fin 4} (huv : rookGraph.Adj u v) :
    condensedRicci rookGraph u v = 2 / 3 := by
  have hbase : condensedRicci rookGraph (0, 0) (1, 0) = 2 / 3 := by
    have hconn : rookGraph.Connected := isSRGWith_rookGraph.connected (by decide) (by decide)
    have htri : (triangleSet rookGraph (0, 0) (1, 0)).card = 2 := by
      rw [triangleSet_rookGraph_base]; decide
    let σ : Equiv.Perm (Fin 4 × Fin 4) := Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl _)
    have hσL : ∀ p ∈ exclNeighborLeft rookGraph (0, 0) (1, 0),
        σ p ∈ exclNeighborRight rookGraph (0, 0) (1, 0) ∧ rookGraph.Adj p (σ p) := by
      rw [exclNeighborLeft_rookGraph_base, exclNeighborRight_rookGraph_base]; decide
    have hσR : ∀ q ∈ exclNeighborRight rookGraph (0, 0) (1, 0),
        σ.symm q ∈ exclNeighborLeft rookGraph (0, 0) (1, 0) := by
      rw [exclNeighborLeft_rookGraph_base, exclNeighborRight_rookGraph_base]; decide
    have heq := condensedRicci_of_exclPerm_adj hconn isSRGWith_rookGraph.regular (by decide)
      (by decide) htri σ hσL hσR
    norm_num at heq ⊢; exact heq
  obtain ⟨e, heu, hev⟩ := exists_iso_rookGraph_of_adj huv
  rw [← condensedRicci_map_iso e u v, heu, hev, hbase]

/-- Explicit evaluation of the pentagon set of the edge `((0, 0), (1, 0))` in `rookGraph`. -/
theorem pentagonSet_rookGraph_base :
    pentagonSet rookGraph (0, 0) (1, 0) =
      {(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)} := by
  have hadj0 : rookGraph.Adj (0, 0) (1, 0) := by decide
  have hdiam : rookGraph.ediam = 2 :=
    isSRGWith_rookGraph.ediam_eq_two squareGridGraph_ne_top (by decide)
  let R : Finset (Fin 4 × Fin 4) := {(0, 0)} ∪ {(1, 0)} ∪ triangleSet rookGraph (0, 0) (1, 0) ∪
    exclNeighborLeft rookGraph (0, 0) (1, 0) ∪ exclNeighborRight rookGraph (0, 0) (1, 0)
  have heqR : pentagonSet rookGraph (0, 0) (1, 0) = Finset.univ \ R := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    refine ⟨fun hz hR ↦ ?_, fun hnR ↦ ?_⟩
    · obtain ⟨hx2, hy2⟩ := (mem_pentagonSet_iff rookGraph).mp hz
      simp only [R, Finset.mem_union, Finset.mem_singleton, mem_triangleSet_iff,
        mem_exclNeighborLeft_iff, mem_exclNeighborRight_iff] at hR
      rcases hR with (((rfl | rfl) | ⟨h, _⟩) | ⟨h, _, _⟩) | ⟨h, _, _⟩
      · simp at hx2
      · simp at hy2
      · rw [SimpleGraph.edist_eq_one_iff_adj.2 h] at hx2; exact absurd hx2 (by decide)
      · rw [SimpleGraph.edist_eq_one_iff_adj.2 h] at hx2; exact absurd hx2 (by decide)
      · rw [SimpleGraph.edist_eq_one_iff_adj.2 h] at hy2; exact absurd hy2 (by decide)
    · have hc : z ∈ coreNeighborhood rookGraph (0, 0) (1, 0) :=
        (mem_coreNeighborhood_iff rookGraph hadj0).mpr
          ⟨rookGraph.edist_le_ediam.trans_eq hdiam, rookGraph.edist_le_ediam.trans_eq hdiam⟩
      rw [coreNeighborhood_def] at hc; exact (Finset.mem_union.mp hc).resolve_left hnR
  rw [heqR]; dsimp only [R]
  rw [triangleSet_rookGraph_base, exclNeighborLeft_rookGraph_base, exclNeighborRight_rookGraph_base]
  decide

/-- The pentagon set of `((0, 0), (1, 0))` in `squareGridGraph (Fin 4)` has cardinality `6`. -/
theorem card_pentagonSet_rookGraph_base :
    (pentagonSet (squareGridGraph (Fin 4)) (0, 0) (1, 0)).card = 6 := by
  rw [← rookGraph_def, pentagonSet_rookGraph_base]; decide

/-- Pentagon-set cardinality witness on `squareGridGraph (Fin 4)` with parameters
`(n, d, α, β) = (16, 6, 2, 2)`: `|P_{(0,0),(1,0)}| = 6 = 16 - 2 * 6 + 2 ≠ 16 - 2 * 6 - 2`
(in both `ℕ` and `ℤ`). -/
theorem card_pentagonSet_rookGraph_counterexample :
    (squareGridGraph (Fin 4)).IsSRGWith 16 6 2 2 ∧
      (squareGridGraph (Fin 4)).Adj (0, 0) (1, 0) ∧
      (pentagonSet (squareGridGraph (Fin 4)) (0, 0) (1, 0)).card = 6 ∧
      (pentagonSet (squareGridGraph (Fin 4)) (0, 0) (1, 0)).card = 16 - 2 * 6 + 2 ∧
      (pentagonSet (squareGridGraph (Fin 4)) (0, 0) (1, 0)).card ≠ 16 - 2 * 6 - 2 ∧
      ((pentagonSet (squareGridGraph (Fin 4)) (0, 0) (1, 0)).card : ℤ) ≠
        (16 : ℤ) - 2 * 6 - 2 := by
  refine ⟨isSRGWith_rookGraph, by decide, card_pentagonSet_rookGraph_base, ?_, ?_, ?_⟩ <;>
    rw [card_pentagonSet_rookGraph_base] <;> decide

end Papers.arxiv_1907_06733
