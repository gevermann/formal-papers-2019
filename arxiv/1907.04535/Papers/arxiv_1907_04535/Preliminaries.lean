module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandi Klavžar, Balázs Patkós, Gregor Rus,
   Ismael G. Yero, "On general position sets in Cartesian products", arXiv:1907.04535,
   https://arxiv.org/abs/1907.04535. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GeneralPosition.Grid
public import PaperLib.Combinatorics.GeneralPosition.IsometricCoverExt
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Preliminaries, Forbidden Areas, and Product Automorphisms

This module provides the Section 1 preliminary theorems (`thm:grids`, `thm:isometric-cover`,
`thm:gpsets`, `cor:bipartite`) from `arXiv:1907.04535`, together with the Section 3 forbidden-area
operator `F(X)` / `F(x, y)` and shared distance/automorphism utilities for cylinders `P_r □ C_s`
and torus graphs `C_r □ C_s`, under standard Lean axioms.

## Main declarations

- **Section 1 preliminaries**: `Papers.arxiv_1907_04535.thm_grids`,
  `Papers.arxiv_1907_04535.thm_isometric_cover`,
  `Papers.arxiv_1907_04535.thm_gpsets`, `Papers.arxiv_1907_04535.cor_bipartite`.
- **Forbidden areas**: `Papers.arxiv_1907_04535.forbiddenArea`,
  `Papers.arxiv_1907_04535.forbiddenArea_def`,
  `Papers.arxiv_1907_04535.mem_forbiddenArea_iff`,
  `Papers.arxiv_1907_04535.forbiddenPair`,
  `Papers.arxiv_1907_04535.forbiddenPair_def`,
  `Papers.arxiv_1907_04535.mem_forbiddenPair_iff`,
  `Papers.arxiv_1907_04535.notMem_forbiddenArea_of_subset`,
  `Papers.arxiv_1907_04535.forbiddenArea_mono`,
  `Papers.arxiv_1907_04535.Connected.mem_forbiddenPair_iff_or`.
- **Cylinder/torus metric & symmetry helpers**:
  `Papers.arxiv_1907_04535.boxProdCongr`,
  `Papers.arxiv_1907_04535.cycleGraphAddIso`,
  `Papers.arxiv_1907_04535.cycleGraphNegIso`,
  `Papers.arxiv_1907_04535.connected_pathGraph_boxProd_cycleGraph`,
  `Papers.arxiv_1907_04535.dist_pathGraph_boxProd_cycleGraph`,
  `Papers.arxiv_1907_04535.connected_cycleGraph_boxProd`,
  `Papers.arxiv_1907_04535.dist_cycleGraph_boxProd`.

## Source correspondence

-  (Section 1, `main.tex:111-114`): `thm_grids`.
-  (Section 1, `main.tex:118-122`): `thm_isometric_cover`.
-  (Section 1, `main.tex:126-129`): `thm_gpsets`.
-  (Section 1, `main.tex:133-136`): `cor_bipartite`.
- Forbidden area `F(X)`, `F(x, y)` (Section 3, `main.tex:203-206`): `forbiddenArea`,
  `forbiddenPair`.

## Formalization Notes

None for Section 1; see `README.md#formalization-notes` for Section 2–5 discrepancies.
-/

public section

namespace Papers.arxiv_1907_04535

open SimpleGraph

/-! ### 1. Section 1 Preliminaries -/

section SectionOne

/-- For `r ≥ 3` and `s ≥ 3`, the grid graph `P_r □ P_s` has general position number `4`. -/
theorem thm_grids {r s : ℕ} (hr : 3 ≤ r) (hs : 3 ≤ s) :
    (pathGraph r □ pathGraph s).generalPositionNumber = 4 :=
  SimpleGraph.generalPositionNumber_pathGraph_boxProd hr hs

/-- Isometric cover upper bound : if `{H i}` is a finite family of
isometric subgraphs covering `V`, then
`G.generalPositionNumber ≤ ∑ i, (H i).coe.generalPositionNumber`. -/
theorem thm_isometric_cover {V : Type*} [Finite V] (G : SimpleGraph V)
    {ι : Type*} [Fintype ι] (H : ι → G.Subgraph)
    (hiso : ∀ i, ∀ u v : (H i).verts, (H i).coe.edist u v = G.edist u.1 v.1)
    (hcov : (⋃ i : ι, (H i).verts) = Set.univ) :
    G.generalPositionNumber ≤ ∑ i : ι, (H i).coe.generalPositionNumber :=
  G.generalPositionNumber_le_sum_of_isometricCover H hiso hcov

/-- Component-partition characterization of general position sets in connected graphs. -/
theorem thm_gpsets {V : Type*} {G : SimpleGraph V} (hG : G.Connected) {S : Set V} :
    G.IsGeneralPositionSet S ↔
      (∀ A ∈ G.inducedComponentPartition S, G.IsClique A) ∧
        G.IsIntransitiveDistancePartition S (G.inducedComponentPartition S) :=
  hG.isGeneralPositionSet_iff_isClique_and_isIntransitiveDistancePartition

/-- In a connected bipartite graph `G` with `3 ≤ G.generalPositionNumber`, every `gp`-set is an
independent set (, using the section's standing connectedness assumption). -/
theorem cor_bipartite {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (hB : G.IsBipartite)
    (hgp : 3 ≤ G.generalPositionNumber) {S : Set V} (hS : G.IsGeneralPositionSet S)
    (hcard : S.ncard = G.generalPositionNumber) : G.IsIndepSet S :=
  hG.isIndepSet_of_isBipartite_of_three_le_generalPositionNumber hB hgp hS hcard

end SectionOne

/-! ### 2. Forbidden Areas `F(X)` and `F(x, y)` -/

section ForbiddenArea

/-- The forbidden area `F(X) = {u ∈ V(G) \ X : X ∪ {u} is not a general position set}` of a
vertex set `X` in `G` (`main.tex:204`). -/
@[expose] def forbiddenArea {V : Type*} (G : SimpleGraph V) (X : Set V) : Set V :=
  {u : V | u ∉ X ∧ ¬ G.IsGeneralPositionSet (insert u X)}

/-- Definitional expansion of `forbiddenArea`. -/
lemma forbiddenArea_def {V : Type*} (G : SimpleGraph V) (X : Set V) :
    forbiddenArea G X = {u : V | u ∉ X ∧ ¬ G.IsGeneralPositionSet (insert u X)} :=
  rfl

/-- Membership characterization for `forbiddenArea`. -/
@[simp, grind =]
theorem mem_forbiddenArea_iff {V : Type*} {G : SimpleGraph V} {X : Set V} {u : V} :
    u ∈ forbiddenArea G X ↔ u ∉ X ∧ ¬ G.IsGeneralPositionSet (insert u X) :=
  Iff.rfl

/-- Two-vertex shorthand `F(x, y) := F({x, y})` (`main.tex:205`). -/
@[expose] def forbiddenPair {V : Type*} (G : SimpleGraph V) (x y : V) : Set V :=
  forbiddenArea G ({x, y} : Set V)

/-- Definitional expansion of `forbiddenPair`. -/
lemma forbiddenPair_def {V : Type*} (G : SimpleGraph V) (x y : V) :
    forbiddenPair G x y = forbiddenArea G ({x, y} : Set V) :=
  rfl

/-- Membership characterization for `forbiddenPair`. -/
@[simp, grind =]
theorem mem_forbiddenPair_iff {V : Type*} {G : SimpleGraph V} {x y u : V} :
    u ∈ forbiddenPair G x y ↔
      u ≠ x ∧ u ≠ y ∧ ¬ G.IsGeneralPositionSet ({u, x, y} : Set V) := by
  rw [forbiddenPair_def, mem_forbiddenArea_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or,
    and_assoc]

/-- No vertex of a general position set `S` lies in `F(X)` for any subset `X ⊆ S`. -/
theorem notMem_forbiddenArea_of_subset {V : Type*} {G : SimpleGraph V} {X S : Set V}
    (hS : G.IsGeneralPositionSet S) (hsub : X ⊆ S) {u : V} (hu : u ∈ S) :
    u ∉ forbiddenArea G X := by
  intro hmem
  rw [mem_forbiddenArea_iff] at hmem
  exact hmem.2 (hS.subset (Set.insert_subset_iff.mpr ⟨hu, hsub⟩))

/-- Monotonicity of forbidden areas modulo newly included vertices: `F(X) \ Y ⊆ F(Y)` when
`X ⊆ Y`. -/
theorem forbiddenArea_mono {V : Type*} {G : SimpleGraph V} {X Y : Set V} (hsub : X ⊆ Y)
    {u : V} (hu : u ∈ forbiddenArea G X) (huY : u ∉ Y) : u ∈ forbiddenArea G Y := by
  rw [mem_forbiddenArea_iff] at hu ⊢
  refine ⟨huY, fun hgp ↦ hu.2 (hgp.subset (Set.insert_subset_insert hsub))⟩

/-- In a connected graph `G`, for distinct `x ≠ y` and `u ∉ {x, y}`, `u ∈ F(x, y)` iff `u`, `x`,
and `y` lie on a common shortest path in one of the three possible orders. -/
theorem Connected.mem_forbiddenPair_iff_or {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {x y u : V} (hxy : x ≠ y) (hux : u ≠ x) (huy : u ≠ y) :
    u ∈ forbiddenPair G x y ↔
      G.dist u y = G.dist u x + G.dist x y ∨
        G.dist u x = G.dist u y + G.dist y x ∨
          G.dist x y = G.dist x u + G.dist u y := by
  rw [mem_forbiddenPair_iff]
  refine ⟨fun ⟨_, _, hnot⟩ ↦ ?_, fun hor ↦ ⟨hux, huy, fun hgp ↦ ?_⟩⟩
  · by_contra hno
    push Not at hno
    apply hnot
    rw [hG.preconnected.isGeneralPositionSet_iff_forall_ne_dist_lt]
    intro a b c ha hb hc hab hac hbc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hab
      | exact absurd rfl hac
      | exact absurd rfl hbc
      | exact lt_of_le_of_ne ((hG _ _).dist_triangle_left _) (by
          intro heq
          have := G.dist_comm (u := a) (v := b)
          have := G.dist_comm (u := a) (v := c)
          have := G.dist_comm (u := b) (v := c)
          omega)
  · have hdist := hG.preconnected.isGeneralPositionSet_iff_dist_ne.mp hgp
    rcases hor with heq | heq | heq
    · exact hdist (by simp) (by simp) (by simp) hux.symm hxy heq
    · exact hdist (by simp) (by simp) (by simp) huy.symm hxy.symm heq
    · exact hdist (by simp) (by simp) (by simp) hux huy heq

end ForbiddenArea

/-! ### 3. Cylinder and Torus Distance and Symmetry Helpers -/

section ProductHelpers

/-- Graph isomorphism product congruence `(e₁ □ e₂) : G₁ □ G₂ ≃g H₁ □ H₂`. -/
@[expose] def boxProdCongr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) :
    G₁ □ G₂ ≃g H₁ □ H₂ where
  toEquiv := Equiv.prodCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' {x y} := by
    simp [boxProd_adj, e₁.map_rel_iff, e₂.map_rel_iff, e₁.injective.eq_iff, e₂.injective.eq_iff]

@[simp, grind =]
theorem boxProdCongr_apply {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂)
    (x : V₁ × V₂) : boxProdCongr e₁ e₂ x = (e₁ x.1, e₂ x.2) :=
  rfl

@[simp, grind =]
theorem boxProdCongr_symm_apply {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂)
    (y : W₁ × W₂) : (boxProdCongr e₁ e₂).symm y = (e₁.symm y.1, e₂.symm y.2) :=
  rfl

/-- Cyclic rotation automorphism `i ↦ k + i` of `cycleGraph s`. -/
@[expose] def cycleGraphAddIso (s : ℕ) (k : Fin s) : cycleGraph s ≃g cycleGraph s where
  toFun i := k + i
  invFun i := i - k
  left_inv i := by
    have : NeZero s := ⟨k.pos.ne'⟩
    simp
  right_inv i := by
    have : NeZero s := ⟨k.pos.ne'⟩
    simp
  map_rel_iff' {u v} := by
    have : NeZero s := ⟨k.pos.ne'⟩
    simp [cycleGraph_adj', add_sub_add_left_eq_sub u v k, add_sub_add_left_eq_sub v u k]

@[simp, grind =]
theorem cycleGraphAddIso_apply (s : ℕ) (k i : Fin s) :
    cycleGraphAddIso s k i = k + i :=
  rfl

/-- Reflection automorphism `i ↦ -i` of `cycleGraph s`. -/
@[expose] def cycleGraphNegIso (s : ℕ) : cycleGraph s ≃g cycleGraph s where
  toFun i := -i
  invFun i := -i
  left_inv i := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact Fin.elim0 i
    · have : NeZero s := ⟨hs.ne'⟩
      exact neg_neg i
  right_inv i := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact Fin.elim0 i
    · have : NeZero s := ⟨hs.ne'⟩
      exact neg_neg i
  map_rel_iff' {u v} := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exact Fin.elim0 u
    · have : NeZero s := ⟨hs.ne'⟩
      simp only [Equiv.coe_fn_mk, cycleGraph_adj', neg_sub_neg, or_comm]

@[simp, grind =]
theorem cycleGraphNegIso_apply (s : ℕ) (i : Fin s) :
    cycleGraphNegIso s i = -i :=
  rfl

/-- Every cylinder `pathGraph r □ cycleGraph s` (`0 < r`, `0 < s`) is connected. -/
theorem connected_pathGraph_boxProd_cycleGraph {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (pathGraph r □ cycleGraph s).Connected := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  exact (connected_pathGraph_add_one r').boxProd connected_cycleGraph_add_one

/-- Exact shortest-path distance in a cylinder `pathGraph r □ cycleGraph s` (`0 < r`, `0 < s`). -/
theorem dist_pathGraph_boxProd_cycleGraph {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (x y : Fin r × Fin s) :
    (pathGraph r □ cycleGraph s).dist x y =
      Int.natAbs ((x.1.val : ℤ) - y.1.val) + min (x.2 - y.2).val (y.2 - x.2).val := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [(connected_pathGraph_add_one r').dist_boxProd_eq connected_cycleGraph_add_one x y,
    dist_pathGraph, dist_cycleGraph]

/-- Every torus graph `cycleGraph r □ cycleGraph s` (`0 < r`, `0 < s`) is connected. -/
theorem connected_cycleGraph_boxProd {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (cycleGraph r □ cycleGraph s).Connected := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  exact connected_cycleGraph_add_one.boxProd connected_cycleGraph_add_one

/-- Exact shortest-path distance in a torus graph `cycleGraph r □ cycleGraph s`
(`0 < r`, `0 < s`). -/
theorem dist_cycleGraph_boxProd {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (x y : Fin r × Fin s) :
    (cycleGraph r □ cycleGraph s).dist x y =
      min (x.1 - y.1).val (y.1 - x.1).val + min (x.2 - y.2).val (y.2 - x.2).val := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [(connected_cycleGraph_add_one (n := r')).dist_boxProd_eq
      (connected_cycleGraph_add_one (n := s')) x y,
    dist_cycleGraph, dist_cycleGraph]

end ProductHelpers

end Papers.arxiv_1907_04535
