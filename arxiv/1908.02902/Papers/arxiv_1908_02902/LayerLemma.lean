module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Hompe, "Proof of the
   Caccetta–Häggkvist conjecture for digraphs with small independence number", arXiv:1908.02902v4
   (submitted 2019-08-07, revised 2022-02-22), https://arxiv.org/abs/1908.02902, DOI:
   https://doi.org/10.1016/j.disc.2020.112125 (Discrete Mathematics 343(12):112125, 2020).
   Original paper copyright (c) 2019 Patrick Hompe, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_02902.Basic

/-!
# The Layer Decomposition Lemma (Lemma 2.2)

Direct verbatim formalization of Section 2, Lemma 2.2 of Patrick Hompe's *Proof of the
Caccetta–Häggkvist conjecture for digraphs with small independence number* (`arXiv:1908.02902v4`,
`main.tex`, lines 95–111), where `S_i` is induced by
`V(G) \ (N_1^+(v) ∪ {v} ∪ ⋃_{j=1}^i N_j^-(v)) = layerCompl D v i`:

1. **Distance-layer and cycle-contradiction helpers**:
   - `isLoopless_of_two_le_egirth`, `isOriented_of_three_le_egirth`
   - `distLayer_one_eq_outNeighborSet`, `distLayer_reverse_one_eq_inNeighborSet`
   - `egirth_le_of_edist_adj_edist`, `outNeighborSet_distLayer_one_subset`,
     `exists_mem_layerCompl_of_mem_distLayer_one`, `layerCompl_nonempty_of_outDegree_eq`
2. **Independent-set and stability API for chosen layer nodes `u k ∈ layerCompl D v (2 * k + 1)`**:
   - `edist_to_root_of_mem_layerCompl`: `D.edist u v = ((i + 1 : ℕ) : ℕ∞)` whenever
     `u ∈ layerCompl D v i` and `D.outNeighborSet u ⊆ D.reverse.distLayer v i`.
   - `isSimpleIndepSet_insert_layerNodes` and `isStableBetween_insert_layerNodes_layerCompl`:
     `insert v (u '' (Finset.range m : Set ℕ))` is independent of cardinality `m + 1` and stable
     with `layerCompl D v (2 * m + 1)`.
   - `isStableBetween_layerNodes_distLayer_one`: `u '' (Finset.range m : Set ℕ)` is stable with
     `D.distLayer v 1` whenever `((2 * m + 2 : ℕ) : ℕ∞) < D.egirth`.
3. **Layer Lemma (`layerLemma`)**:
   under `D.IsLoopless`, `D.minOutDegree = d ≥ 1`, `3 ≤ D.indepNum`, `2 * D.indepNum ≤ D.egirth`,
   and `D.outDegree v = d`, sets `p := 2 * D.indepNum - 3` and proves:
   - for each odd `1 ≤ i ≤ p`, `∃! u ∈ layerCompl D v i, D.distLayer u 1 ⊆ D.reverse.distLayer v i`,
   - `(layerCompl D v p)ᶜ.ncard ≥ (2 * D.indepNum - 2) * d + 1`.

## Main declarations

- `Papers.arxiv_1908_02902.isLoopless_of_two_le_egirth`,
  `Papers.arxiv_1908_02902.isOriented_of_three_le_egirth`
- `Papers.arxiv_1908_02902.distLayer_one_eq_outNeighborSet`,
  `Papers.arxiv_1908_02902.mem_distLayer_one_iff`,
  `Papers.arxiv_1908_02902.distLayer_reverse_one_eq_inNeighborSet`,
  `Papers.arxiv_1908_02902.egirth_le_of_edist_adj_edist`
- `Papers.arxiv_1908_02902.outNeighborSet_distLayer_one_subset`,
  `Papers.arxiv_1908_02902.exists_mem_layerCompl_of_mem_distLayer_one`,
  `Papers.arxiv_1908_02902.layerCompl_nonempty_of_outDegree_eq`
- `Papers.arxiv_1908_02902.edist_to_root_of_mem_layerCompl`,
  `Papers.arxiv_1908_02902.isSimpleIndepSet_insert_layerNodes`,
  `Papers.arxiv_1908_02902.isStableBetween_insert_layerNodes_layerCompl`,
  `Papers.arxiv_1908_02902.isStableBetween_layerNodes_distLayer_one`
- `Papers.arxiv_1908_02902.layerLemma`

## Source correspondence

- `arXiv:1908.02902v4` (`main.tex`, Lemma 2.2, lines 95–111):
  `Papers.arxiv_1908_02902.layerLemma`.
-/

public section

namespace Papers.arxiv_1908_02902

open Digraph Finset Function Relation

section CycleAndLayerHelpers
variable {V : Type*}

/-- Every digraph with extended digirth at least `2` is loopless. -/
theorem isLoopless_of_two_le_egirth {D : Digraph V} (hg : 2 ≤ D.egirth) : D.IsLoopless := by
  intro v hvv
  have hle : D.egirth ≤ 1 := by
    simpa using (egirth_le_one_add_edist_of_adj hvv).trans_eq (by simp)
  exact absurd (hg.trans hle) (by decide)

/-- Every digraph with extended digirth at least `3` is oriented (asymmetric). -/
theorem isOriented_of_three_le_egirth {D : Digraph V} (hg : 3 ≤ D.egirth) : D.IsOriented := by
  rw [isOriented_iff]
  intro u v huv hvu
  have hle : D.egirth ≤ 2 := by
    calc
      D.egirth ≤ 1 + D.edist v u := egirth_le_one_add_edist_of_adj huv
      _ ≤ 1 + 1 := add_le_add le_rfl (edist_le_of_adj hvu)
      _ = 2 := by decide
  exact absurd (hg.trans hle) (by decide)

/-- In a loopless digraph, the `1`-st out-distance layer `D.distLayer x 1` equals
`D.outNeighborSet x`. -/
theorem distLayer_one_eq_outNeighborSet {D : Digraph V} (hloop : D.IsLoopless) (x : V) :
    D.distLayer x 1 = D.outNeighborSet x := by
  ext w
  rw [mem_distLayer_iff, Nat.cast_one, hloop.edist_eq_one_iff_adj, mem_outNeighborSet_iff]

/-- In a loopless digraph, `w ∈ D.distLayer v 1` holds if and only if `D.Adj v w`. -/
theorem mem_distLayer_one_iff {D : Digraph V} (hloop : D.IsLoopless) {v w : V} :
    w ∈ D.distLayer v 1 ↔ D.Adj v w := by
  rw [distLayer_one_eq_outNeighborSet hloop v, mem_outNeighborSet_iff]

/-- In a loopless digraph, the `1`-st reverse distance layer `D.reverse.distLayer x 1` equals
`D.inNeighborSet x`. -/
theorem distLayer_reverse_one_eq_inNeighborSet {D : Digraph V} (hloop : D.IsLoopless) (x : V) :
    D.reverse.distLayer x 1 = D.inNeighborSet x := by
  ext u
  rw [mem_distLayer_iff, edist_reverse, Nat.cast_one, hloop.edist_eq_one_iff_adj,
    mem_inNeighborSet_iff]

/-- If `D.edist v w ≤ a`, `D.Adj w z`, and `D.edist z v ≤ b`, then `D.egirth ≤ a + b + 1`. -/
theorem egirth_le_of_edist_adj_edist {D : Digraph V} {a b : ℕ} {v w z : V}
    (hvw : D.edist v w ≤ a) (hwz : D.Adj w z) (hzv : D.edist z v ≤ b) :
    D.egirth ≤ ((a + b + 1 : ℕ) : ℕ∞) := by
  calc
    D.egirth ≤ 1 + D.edist z w := egirth_le_one_add_edist_of_adj hwz
    _ ≤ 1 + (D.edist z v + D.edist v w) := add_le_add le_rfl (D.edist_triangle z v w)
    _ ≤ 1 + ((b : ℕ∞) + (a : ℕ∞)) := add_le_add le_rfl (add_le_add hzv hvw)
    _ = ((a + b + 1 : ℕ) : ℕ∞) := by push_cast; ring

/-- Every out-neighbor of a vertex `w ∈ D.distLayer v 1` lies either in `D.distLayer v 1` or in
`layerCompl D v (2 * D.indepNum - 3)` when `D.IsLoopless`, `3 ≤ D.indepNum`, and
`2 * D.indepNum ≤ D.egirth`. -/
theorem outNeighborSet_distLayer_one_subset {D : Digraph V} (hloop : D.IsLoopless)
    (hα : 3 ≤ D.indepNum) (hg : 2 * D.indepNum ≤ D.egirth) {v w : V}
    (hw : w ∈ D.distLayer v 1) :
    D.outNeighborSet w ⊆ D.distLayer v 1 ∪ layerCompl D v (2 * D.indepNum - 3) := by
  intro z hz
  have hvw : D.Adj v w := (mem_distLayer_one_iff hloop).mp hw
  have hwz : D.Adj w z := mem_outNeighborSet_iff.mp hz
  by_cases hz1 : z ∈ D.distLayer v 1
  · exact .inl hz1
  · refine .inr ?_
    rw [mem_layerCompl_iff_edist_gt hloop]
    refine ⟨?_, fun hvz ↦ hz1 ((mem_distLayer_one_iff hloop).mpr hvz), ?_⟩
    · rintro rfl
      have h2 := egirth_le_of_edist_adj_edist (edist_le_of_adj hvw) hwz
        (by simp : D.edist z z ≤ (0 : ℕ))
      have hlt : ((1 + 0 + 1 : ℕ) : ℕ∞) < ((2 * D.indepNum : ℕ) : ℕ∞) :=
        Nat.cast_lt.mpr (by omega)
      exact not_le_of_gt (hlt.trans_le hg) h2
    · by_contra hle
      have hle' : D.edist z v ≤ ((2 * D.indepNum - 3 : ℕ) : ℕ∞) := le_of_not_gt hle
      have hcyc := egirth_le_of_edist_adj_edist (edist_le_of_adj hvw) hwz hle'
      have hlt : ((1 + (2 * D.indepNum - 3) + 1 : ℕ) : ℕ∞) < ((2 * D.indepNum : ℕ) : ℕ∞) :=
        Nat.cast_lt.mpr (by omega)
      exact not_le_of_gt (hlt.trans_le hg) hcyc

/-- Every `w ∈ D.distLayer v 1` has at least one out-neighbor inside
`layerCompl D v (2 * D.indepNum - 3)` when `D.outDegree v = d ≤ D.minOutDegree`. -/
theorem exists_mem_layerCompl_of_mem_distLayer_one [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {d : ℕ} (hd_min : d ≤ D.minOutDegree)
    (hα : 3 ≤ D.indepNum) (hg : 2 * D.indepNum ≤ D.egirth) {v w : V}
    (hv : D.outDegree v = d) (hw : w ∈ D.distLayer v 1) :
    ∃ w₂ ∈ D.outNeighborSet w, w₂ ∈ layerCompl D v (2 * D.indepNum - 3) := by
  classical
  have hsub := outNeighborSet_distLayer_one_subset hloop hα hg hw
  by_contra hno
  push Not at hno
  have hsub1 : D.outNeighborSet w ⊆ D.distLayer v 1 \ {w} := by
    intro z hz
    refine ⟨(hsub hz).resolve_right (hno z hz), ?_⟩
    rintro rfl
    exact hloop _ (mem_outNeighborSet_iff.mp hz)
  have hcard1 : (D.distLayer v 1).ncard = d := by
    rw [distLayer_one_eq_outNeighborSet hloop, ← D.outDegree_eq_ncard v, hv]
  have hsub_card : (D.distLayer v 1 \ {w}).ncard + 1 = d :=
    (Set.ncard_sdiff_singleton_add_one hw (Set.toFinite _)).trans hcard1
  have hle : d ≤ (D.distLayer v 1 \ {w}).ncard := by
    calc
      d ≤ D.minOutDegree := hd_min
      _ ≤ D.outDegree w := D.minOutDegree_le w
      _ = (D.outNeighborSet w).ncard := D.outDegree_eq_ncard w
      _ ≤ (D.distLayer v 1 \ {w}).ncard := Set.ncard_le_ncard hsub1 (Set.toFinite _)
  omega

/-- For every `i ≤ 2 * D.indepNum - 3`, the layer complement `layerCompl D v i` is nonempty. -/
theorem layerCompl_nonempty_of_outDegree_eq [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {d : ℕ} (hd : 1 ≤ d) (hd_min : d ≤ D.minOutDegree) (hα : 3 ≤ D.indepNum)
    (hg : 2 * D.indepNum ≤ D.egirth) {v : V} (hv : D.outDegree v = d) {i : ℕ}
    (hi : i ≤ 2 * D.indepNum - 3) : (layerCompl D v i).Nonempty := by
  have hpos : 0 < (D.distLayer v 1).ncard := by
    rw [distLayer_one_eq_outNeighborSet hloop, ← D.outDegree_eq_ncard v, hv]
    omega
  obtain ⟨w, hw⟩ := (Set.ncard_pos (Set.toFinite (D.distLayer v 1))).mp hpos
  obtain ⟨w₂, -, hw₂⟩ := exists_mem_layerCompl_of_mem_distLayer_one hloop hd_min hα hg hv hw
  exact ⟨w₂, layerCompl_anti D v hi hw₂⟩

end CycleAndLayerHelpers

section LayerNodesAPI
variable {V : Type*}

/-- Any vertex `u ∈ layerCompl D v i` with `D.outNeighborSet u ⊆ D.reverse.distLayer v i`
satisfies `D.edist u v = i + 1`. -/
theorem edist_to_root_of_mem_layerCompl [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    (hd_min : 1 ≤ D.minOutDegree) {v u : V} {i : ℕ} (hu : u ∈ layerCompl D v i)
    (hout : D.outNeighborSet u ⊆ D.reverse.distLayer v i) :
    D.edist u v = ((i + 1 : ℕ) : ℕ∞) := by
  have hgt : (i : ℕ∞) < D.edist u v := (mem_layerCompl_iff_edist_gt hloop).mp hu |>.2.2
  have hpos : 0 < D.outDegree u := lt_of_lt_of_le hd_min (D.minOutDegree_le u)
  obtain ⟨y, hy⟩ := D.outDegree_pos_iff.mp hpos
  have hy_dist : D.edist y v = (i : ℕ∞) := by
    have hm := hout (mem_outNeighborSet_iff.mpr hy)
    rwa [mem_distLayer_iff, edist_reverse] at hm
  have hle : D.edist u v ≤ ((i + 1 : ℕ) : ℕ∞) := by
    calc
      D.edist u v ≤ D.edist u y + D.edist y v := D.edist_triangle u y v
      _ ≤ 1 + (i : ℕ∞) := add_le_add (edist_le_of_adj hy) hy_dist.le
      _ = ((i + 1 : ℕ) : ℕ∞) := by push_cast; ring
  have hge : ((i + 1 : ℕ) : ℕ∞) ≤ D.edist u v := by
    have : (i : ℕ∞) + 1 ≤ D.edist u v := Order.add_one_le_of_lt hgt
    simpa [Nat.cast_add, Nat.cast_one] using this
  exact le_antisymm hle hge

private lemma layerNodes_edist_eq [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    (hd_min : 1 ≤ D.minOutDegree) {v : V} {m : ℕ} {u : ℕ → V}
    (hu : ∀ k < m, u k ∈ layerCompl D v (2 * k + 1) ∧
      D.outNeighborSet (u k) ⊆ D.reverse.distLayer v (2 * k + 1))
    {k : ℕ} (hk : k < m) : D.edist (u k) v = ((2 * k + 2 : ℕ) : ℕ∞) := by
  have h := edist_to_root_of_mem_layerCompl hloop hd_min (hu k hk).1 (hu k hk).2
  rwa [show (2 * k + 1) + 1 = 2 * k + 2 by omega] at h

private lemma layerNodes_injOn [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    (hd_min : 1 ≤ D.minOutDegree) {v : V} {m : ℕ} {u : ℕ → V}
    (hu : ∀ k < m, u k ∈ layerCompl D v (2 * k + 1) ∧
      D.outNeighborSet (u k) ⊆ D.reverse.distLayer v (2 * k + 1)) :
    Set.InjOn u (Finset.range m : Set ℕ) := by
  intro k₁ hk₁ k₂ hk₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
  have h1 := layerNodes_edist_eq hloop hd_min hu hk₁
  have h2 := layerNodes_edist_eq hloop hd_min hu hk₂
  rw [heq] at h1
  have hnat : 2 * k₁ + 2 = 2 * k₂ + 2 := Nat.cast_injective (h1.symm.trans h2)
  omega

private lemma layerNodes_not_adj [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    (hd_min : 1 ≤ D.minOutDegree) {v : V} {m : ℕ} {u : ℕ → V}
    (hu : ∀ k < m, u k ∈ layerCompl D v (2 * k + 1) ∧
      D.outNeighborSet (u k) ⊆ D.reverse.distLayer v (2 * k + 1))
    {k₁ k₂ : ℕ} (hk₁ : k₁ < m) (hk₂ : k₂ < m) :
    ¬ D.Adj (u k₁) (u k₂) := by
  intro hadj
  have hm := (hu k₁ hk₁).2 (mem_outNeighborSet_iff.mpr hadj)
  rw [mem_distLayer_iff, edist_reverse] at hm
  rw [layerNodes_edist_eq hloop hd_min hu hk₂] at hm
  have hnat : 2 * k₂ + 2 = 2 * k₁ + 1 := Nat.cast_injective hm
  omega

/-- If `u k ∈ layerCompl D v (2 * k + 1)` with `D.outNeighborSet (u k) ⊆ D.reverse.distLayer v
(2 * k + 1)` for all `k < m`, then `insert v (u '' (Finset.range m : Set ℕ))` is a simple
independent set of cardinality `m + 1`. -/
theorem isSimpleIndepSet_insert_layerNodes [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    (hd_min : 1 ≤ D.minOutDegree) {v : V} {m : ℕ} (u : ℕ → V)
    (hu : ∀ k < m, u k ∈ layerCompl D v (2 * k + 1) ∧
      D.outNeighborSet (u k) ⊆ D.reverse.distLayer v (2 * k + 1)) :
    D.IsSimpleIndepSet (insert v (u '' (Finset.range m : Set ℕ))) ∧
      (insert v (u '' (Finset.range m : Set ℕ))).ncard = m + 1 := by
  have hinj := layerNodes_injOn hloop hd_min hu
  have hv_nmem : v ∉ u '' (Finset.range m : Set ℕ) := by
    rintro ⟨k, hk, heq⟩
    exact ((mem_layerCompl_iff_edist_gt hloop).mp (hu k (Finset.mem_range.mp hk)).1).1 heq
  have hind : D.IsSimpleIndepSet (insert v (u '' (Finset.range m : Set ℕ))) := by
    rw [isSimpleIndepSet_iff]
    intro x hx y hy hne hadj
    rw [Set.mem_insert_iff, Set.mem_image] at hx hy
    rcases hx with hx_eq | ⟨k₁, hk₁, hx_eq⟩ <;> rcases hy with hy_eq | ⟨k₂, hk₂, hy_eq⟩
    · exact hne (hx_eq.trans hy_eq.symm)
    · rw [hx_eq, ← hy_eq] at hadj
      exact ((mem_layerCompl_iff_edist_gt hloop).mp
        (hu k₂ (Finset.mem_range.mp hk₂)).1).2.1 hadj
    · rw [← hx_eq, hy_eq] at hadj
      have hed := layerNodes_edist_eq hloop hd_min hu (Finset.mem_range.mp hk₁)
      have hle : D.edist (u k₁) v ≤ ((1 : ℕ) : ℕ∞) := by
        simpa [Nat.cast_one] using edist_le_of_adj hadj
      rw [hed] at hle
      have hnat : 2 * k₁ + 2 ≤ 1 := Nat.cast_le.mp hle
      omega
    · rw [← hx_eq, ← hy_eq] at hadj
      have hk₁' := Finset.mem_range.mp hk₁
      have hk₂' := Finset.mem_range.mp hk₂
      exact layerNodes_not_adj hloop hd_min hu hk₁' hk₂' hadj
  have hcard : (insert v (u '' (Finset.range m : Set ℕ))).ncard = m + 1 := by
    rw [Set.ncard_insert_of_notMem hv_nmem (Set.toFinite _), hinj.ncard_image,
      Set.ncard_coe_finset, Finset.card_range]
  exact ⟨hind, hcard⟩

/-- Under the hypotheses of `isSimpleIndepSet_insert_layerNodes`,
`insert v (u '' (Finset.range m : Set ℕ))` is stable with `layerCompl D v (2 * m + 1)`. -/
theorem isStableBetween_insert_layerNodes_layerCompl [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hd_min : 1 ≤ D.minOutDegree) {v : V} {m : ℕ} (u : ℕ → V)
    (hu : ∀ k < m, u k ∈ layerCompl D v (2 * k + 1) ∧
      D.outNeighborSet (u k) ⊆ D.reverse.distLayer v (2 * k + 1)) :
    D.IsStableBetween (insert v (u '' (Finset.range m : Set ℕ)))
      (layerCompl D v (2 * m + 1)) := by
  refine ⟨Set.disjoint_left.mpr fun x hx hxS ↦ ?_, fun x hx y hyS ↦ ?_⟩
  · have hgt : ((2 * m + 1 : ℕ) : ℕ∞) < D.edist x v :=
      (mem_layerCompl_iff_edist_gt hloop).mp hxS |>.2.2
    rw [Set.mem_insert_iff, Set.mem_image] at hx
    rcases hx with rfl | ⟨k, hk, rfl⟩
    · simp at hgt
    · have hk' := Finset.mem_range.mp hk
      rw [layerNodes_edist_eq hloop hd_min hu hk'] at hgt
      have hnat : 2 * m + 1 < 2 * k + 2 := Nat.cast_lt.mp hgt
      omega
  · have hy_info := (mem_layerCompl_iff_edist_gt hloop).mp hyS
    rw [Set.mem_insert_iff, Set.mem_image] at hx
    rcases hx with hx_eq | ⟨k, hk, hx_eq⟩
    · rw [hx_eq]
      refine ⟨hy_info.2.1, fun hyv ↦ ?_⟩
      have hle : D.edist y v ≤ ((1 : ℕ) : ℕ∞) := by
        simpa [Nat.cast_one] using edist_le_of_adj hyv
      have hnat : 2 * m + 1 < 1 := Nat.cast_lt.mp (hy_info.2.2.trans_le hle)
      omega
    · rw [← hx_eq]
      have hk' := Finset.mem_range.mp hk
      refine ⟨fun hxy ↦ ?_, fun hyx ↦ ?_⟩
      · have hm := (hu k hk').2 (mem_outNeighborSet_iff.mpr hxy)
        rw [mem_distLayer_iff, edist_reverse] at hm
        have hnat : 2 * m + 1 < 2 * k + 1 := Nat.cast_lt.mp (hm ▸ hy_info.2.2)
        omega
      · have hed := layerNodes_edist_eq hloop hd_min hu hk'
        have hle : D.edist y v ≤ ((2 * k + 3 : ℕ) : ℕ∞) := by
          calc
            D.edist y v ≤ D.edist y (u k) + D.edist (u k) v := D.edist_triangle y (u k) v
            _ ≤ 1 + ((2 * k + 2 : ℕ) : ℕ∞) := add_le_add (edist_le_of_adj hyx) hed.le
            _ = ((2 * k + 3 : ℕ) : ℕ∞) := by push_cast; ring
        have hnat : 2 * m + 1 < 2 * k + 3 := Nat.cast_lt.mp (hy_info.2.2.trans_le hle)
        omega

/-- If additionally `((2 * m + 2 : ℕ) : ℕ∞) < D.egirth`, then `u '' (Finset.range m : Set ℕ)`
is stable with `D.distLayer v 1`. -/
theorem isStableBetween_layerNodes_distLayer_one [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hd_min : 1 ≤ D.minOutDegree) {v : V} {m : ℕ} (u : ℕ → V)
    (hu : ∀ k < m, u k ∈ layerCompl D v (2 * k + 1) ∧
      D.outNeighborSet (u k) ⊆ D.reverse.distLayer v (2 * k + 1))
    (hg : ((2 * m + 2 : ℕ) : ℕ∞) < D.egirth) :
    D.IsStableBetween (u '' (Finset.range m : Set ℕ)) (D.distLayer v 1) := by
  refine ⟨Set.disjoint_left.mpr fun x hx hx1 ↦ ?_, fun x hx w hw ↦ ?_⟩
  · rw [Set.mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    exact ((mem_layerCompl_iff_edist_gt hloop).mp (hu k (Finset.mem_range.mp hk)).1).2.1
      ((mem_distLayer_one_iff hloop).mp hx1)
  · rw [Set.mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    have hk' := Finset.mem_range.mp hk
    have hvw : D.Adj v w := (mem_distLayer_one_iff hloop).mp hw
    refine ⟨fun hxw ↦ ?_, fun hwx ↦ ?_⟩
    · have hm := (hu k hk').2 (mem_outNeighborSet_iff.mpr hxw)
      rw [mem_distLayer_iff, edist_reverse] at hm
      have hcyc := egirth_le_of_edist_adj_edist (by simp : D.edist v v ≤ (0 : ℕ)) hvw hm.le
      have hle : ((0 + (2 * k + 1) + 1 : ℕ) : ℕ∞) ≤ ((2 * m + 2 : ℕ) : ℕ∞) :=
        Nat.cast_le.mpr (by omega)
      exact not_le_of_gt (hle.trans_lt hg) hcyc
    · have hed := layerNodes_edist_eq hloop hd_min hu hk'
      have hcyc := egirth_le_of_edist_adj_edist (edist_le_of_adj hvw) hwx hed.le
      have hle : ((1 + (2 * k + 2) + 1 : ℕ) : ℕ∞) ≤ ((2 * m + 2 : ℕ) : ℕ∞) :=
        Nat.cast_le.mpr (by omega)
      exact not_le_of_gt (hle.trans_lt hg) hcyc

end LayerNodesAPI

section LayerLemmaProof
variable {V : Type*}

private lemma isSink_diff_inNeighborSet_false [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {d k : ℕ} (hd : 1 ≤ d) (hd_le : d ≤ D.minOutDegree) (hg : 2 * D.indepNum ≤ D.egirth)
    (hk3 : k + 3 ≤ D.indepNum) {v s w₁ wj : V} (hsw₁ : D.Adj s w₁)
    (hw₁_dist1 : w₁ ∈ D.distLayer v 1)
    {hwj_H : wj ∈ layerCompl D v (2 * k + 1) \ insert s (D.inNeighborSet s)}
    (hwj_sink : (D.induce (layerCompl D v (2 * k + 1) \ insert s (D.inNeighborSet s))).IsSink
      ⟨wj, hwj_H⟩)
    (hw₁_wj_le : D.edist w₁ wj ≤ ((2 * D.indepNum - 2 * k - 4 : ℕ) : ℕ∞))
    (hdiff1 : (D.distLayer v 1 \ {w₁}).ncard = d - 1) : False := by
  let S_i := layerCompl D v (2 * k + 1)
  let H : Set V := S_i \ insert s (D.inNeighborSet s)
  have hex_next : ∃ w_next ∈ D.outNeighborSet wj, w_next ∉ D.distLayer v 1 \ {w₁} := by
    by_contra hno
    push Not at hno
    have hle : d ≤ (D.distLayer v 1 \ {w₁}).ncard := by
      calc
        d ≤ D.minOutDegree := hd_le
        _ ≤ D.outDegree wj := D.minOutDegree_le wj
        _ = (D.outNeighborSet wj).ncard := D.outDegree_eq_ncard wj
        _ ≤ (D.distLayer v 1 \ {w₁}).ncard := Set.ncard_le_ncard hno (Set.toFinite _)
    omega
  obtain ⟨w_next, hwn_out, hwn_ndiff⟩ := hex_next
  have hwj_wn : D.Adj wj w_next := mem_outNeighborSet_iff.mp hwn_out
  by_cases hwn_w₁ : w_next = w₁
  · subst hwn_w₁
    have hcyc : D.egirth ≤ 1 + ((2 * D.indepNum - 2 * k - 4 : ℕ) : ℕ∞) :=
      (egirth_le_one_add_edist_of_adj hwj_wn).trans (add_le_add le_rfl hw₁_wj_le)
    have hlt : 1 + ((2 * D.indepNum - 2 * k - 4 : ℕ) : ℕ∞) < ((2 * D.indepNum : ℕ) : ℕ∞) := by
      exact_mod_cast show 1 + (2 * D.indepNum - 2 * k - 4) < 2 * D.indepNum by omega
    exact not_le_of_gt (hlt.trans_le hg) hcyc
  · have hwn_n1 : w_next ∉ D.distLayer v 1 := fun hmem ↦ hwn_ndiff ⟨hmem, hwn_w₁⟩
    by_cases hwn_Si : w_next ∈ S_i
    · have hwn_nH : w_next ∉ H := fun hmem ↦ hwj_sink ⟨w_next, hmem⟩ (induce_adj.mpr hwj_wn)
      have hwn_ins : w_next ∈ insert s (D.inNeighborSet s) := by
        by_contra hc; exact hwn_nH ⟨hwn_Si, hc⟩
      have hwn_s_le : D.edist w_next s ≤ 1 := by
        rcases Set.mem_insert_iff.mp hwn_ins with rfl | h_in
        · simp
        · exact edist_le_of_adj (mem_inNeighborSet_iff.mp h_in)
      have hs_wj_le : D.edist s wj ≤ ((2 * D.indepNum - 2 * k - 3 : ℕ) : ℕ∞) := by
        calc
          D.edist s wj ≤ D.edist s w₁ + D.edist w₁ wj := D.edist_triangle s w₁ wj
          _ ≤ 1 + ((2 * D.indepNum - 2 * k - 4 : ℕ) : ℕ∞) :=
            add_le_add (edist_le_of_adj hsw₁) hw₁_wj_le
          _ = ((2 * D.indepNum - 2 * k - 3 : ℕ) : ℕ∞) := by
            exact_mod_cast
              show 1 + (2 * D.indepNum - 2 * k - 4) = 2 * D.indepNum - 2 * k - 3 by omega
      have hcyc := egirth_le_of_edist_adj_edist hs_wj_le hwj_wn hwn_s_le
      have hlt : (((2 * D.indepNum - 2 * k - 3) + 1 + 1 : ℕ) : ℕ∞) <
          ((2 * D.indepNum : ℕ) : ℕ∞) := Nat.cast_lt.mpr (by omega)
      exact not_le_of_gt (hlt.trans_le hg) hcyc
    · rw [mem_layerCompl_iff_edist_gt hloop] at hwn_Si
      push Not at hwn_Si
      have hnot_vwn : ¬ D.Adj v w_next := fun hadj ↦ hwn_n1 ((mem_distLayer_one_iff hloop).mpr hadj)
      have hwn_v_le : D.edist w_next v ≤ ((2 * k + 1 : ℕ) : ℕ∞) := by
        by_cases hveq : w_next = v
        · rw [hveq, edist_self]; exact bot_le
        · exact hwn_Si hveq hnot_vwn
      have hvw₁ : D.Adj v w₁ := (mem_distLayer_one_iff hloop).mp hw₁_dist1
      have hv_wj_le : D.edist v wj ≤ ((2 * D.indepNum - 2 * k - 3 : ℕ) : ℕ∞) := by
        calc
          D.edist v wj ≤ D.edist v w₁ + D.edist w₁ wj := D.edist_triangle v w₁ wj
          _ ≤ 1 + ((2 * D.indepNum - 2 * k - 4 : ℕ) : ℕ∞) :=
            add_le_add (edist_le_of_adj hvw₁) hw₁_wj_le
          _ = ((2 * D.indepNum - 2 * k - 3 : ℕ) : ℕ∞) := by
            exact_mod_cast
              show 1 + (2 * D.indepNum - 2 * k - 4) = 2 * D.indepNum - 2 * k - 3 by omega
      have hcyc := egirth_le_of_edist_adj_edist hv_wj_le hwj_wn hwn_v_le
      have hlt : (((2 * D.indepNum - 2 * k - 3) + (2 * k + 1) + 1 : ℕ) : ℕ∞) <
          ((2 * D.indepNum : ℕ) : ℕ∞) := Nat.cast_lt.mpr (by omega)
      exact not_le_of_gt (hlt.trans_le hg) hcyc

private lemma outNeighborSet_subset_of_isSink_layerCompl [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {d : ℕ} (hd : 1 ≤ d) (hd_min : D.minOutDegree = d)
    (hα : 3 ≤ D.indepNum) (hg : 2 * D.indepNum ≤ D.egirth) {v : V} (hv : D.outDegree v = d)
    {k : ℕ} (hk_le : 2 * k + 1 ≤ 2 * D.indepNum - 3)
    (u : ℕ → V) (hu : ∀ m < k, u m ∈ layerCompl D v (2 * m + 1) ∧
      D.outNeighborSet (u m) ⊆ D.reverse.distLayer v (2 * m + 1))
    {s : V} (hs : s ∈ layerCompl D v (2 * k + 1))
    (hsink : (D.induce (layerCompl D v (2 * k + 1))).IsSink ⟨s, hs⟩) :
    D.outNeighborSet s ⊆ D.reverse.distLayer v (2 * k + 1) := by
  classical
  have hd_le : d ≤ D.minOutDegree := hd_min.ge
  have hd1 : 1 ≤ D.minOutDegree := hd.trans hd_le
  let S_i := layerCompl D v (2 * k + 1)
  have hs_gt : ((2 * k + 1 : ℕ) : ℕ∞) < D.edist s v :=
    (mem_layerCompl_iff_edist_gt hloop).mp hs |>.2.2
  by_contra hnot
  rw [Set.not_subset] at hnot
  obtain ⟨w₁, hsw₁, hw₁_nmem⟩ := hnot
  change D.Adj s w₁ at hsw₁
  have hw₁_dist1 : w₁ ∈ D.distLayer v 1 := by
    have hw₁_nS : w₁ ∉ S_i := fun hw₁S ↦ hsink ⟨w₁, hw₁S⟩ (induce_adj.mpr hsw₁)
    rw [mem_layerCompl_iff_edist_gt hloop] at hw₁_nS
    push Not at hw₁_nS
    by_contra hw₁_n1
    have hnot_vw₁ : ¬ D.Adj v w₁ := fun hadj ↦
      hw₁_n1 ((mem_distLayer_one_iff hloop).mpr hadj)
    have hne_v : w₁ ≠ v := by
      rintro rfl
      have h1 : D.edist s w₁ ≤ 1 := edist_le_of_adj hsw₁
      have hnat : 2 * k + 1 < 1 := by exact_mod_cast hs_gt.trans_le h1
      omega
    have hle_i : D.edist w₁ v ≤ ((2 * k + 1 : ℕ) : ℕ∞) := hw₁_nS hne_v hnot_vw₁
    have hlt_i : D.edist w₁ v < ((2 * k + 1 : ℕ) : ℕ∞) :=
      lt_of_le_of_ne hle_i fun heq ↦ hw₁_nmem (by rwa [mem_distLayer_iff, edist_reverse])
    have hle_2k : D.edist w₁ v ≤ ((2 * k : ℕ) : ℕ∞) := by
      have hlt' : D.edist w₁ v < ((2 * k : ℕ) : ℕ∞) + 1 := by
        simpa [Nat.cast_add, Nat.cast_one] using hlt_i
      exact Order.le_of_lt_add_one hlt'
    have hs_le : D.edist s v ≤ ((2 * k + 1 : ℕ) : ℕ∞) := by
      calc
        D.edist s v ≤ D.edist s w₁ + D.edist w₁ v := D.edist_triangle s w₁ v
        _ ≤ 1 + ((2 * k : ℕ) : ℕ∞) := add_le_add (edist_le_of_adj hsw₁) hle_2k
        _ = ((2 * k + 1 : ℕ) : ℕ∞) := by push_cast; ring
    exact not_le_of_gt hs_gt hs_le
  obtain ⟨w₂, hw₂_out, hw₂_Sp⟩ :=
    exists_mem_layerCompl_of_mem_distLayer_one hloop hd_le hα hg hv hw₁_dist1
  have hw₁₂ : D.Adj w₁ w₂ := mem_outNeighborSet_iff.mp hw₂_out
  have hw₂_Si : w₂ ∈ S_i := layerCompl_anti D v hk_le hw₂_Sp
  let H : Set V := S_i \ insert s (D.inNeighborSet s)
  have hw₂_H : w₂ ∈ H := by
    refine ⟨hw₂_Si, ?_⟩
    rintro (rfl | hw₂s)
    · have h2 := egirth_le_of_edist_adj_edist (edist_le_of_adj hsw₁) hw₁₂
        (by simp : D.edist w₂ w₂ ≤ (0 : ℕ))
      have hlt : ((1 + 0 + 1 : ℕ) : ℕ∞) < ((2 * D.indepNum : ℕ) : ℕ∞) :=
        Nat.cast_lt.mpr (by omega)
      exact not_le_of_gt (hlt.trans_le hg) h2
    · change D.Adj w₂ s at hw₂s
      have hed : D.edist s w₂ ≤ (2 : ℕ) :=
        (D.edist_triangle s w₁ w₂).trans
          ((add_le_add (edist_le_of_adj hsw₁) (edist_le_of_adj hw₁₂)).trans_eq (by decide))
      have h3 : D.egirth ≤ 3 :=
        (egirth_le_one_add_edist_of_adj hw₂s).trans (le_trans (add_le_add le_rfl hed) (by decide))
      have hlt : ((3 : ℕ) : ℕ∞) < ((2 * D.indepNum : ℕ) : ℕ∞) := Nat.cast_lt.mpr (by omega)
      exact not_le_of_gt (hlt.trans_le hg) h3
  obtain ⟨hTk_ind, hTk_card⟩ := isSimpleIndepSet_insert_layerNodes hloop hd1 u hu
  have hTk_stab : D.IsStableBetween _ S_i :=
    isStableBetween_insert_layerNodes_layerCompl hloop hd1 u hu
  let T' : Set V := insert s (insert v (u '' (Finset.range k : Set ℕ)))
  have hs_nmem : s ∉ insert v (u '' (Finset.range k : Set ℕ)) :=
    Set.disjoint_right.mp hTk_stab.1 hs
  have hT'_ind : D.IsSimpleIndepSet T' := by
    rw [isSimpleIndepSet_iff]
    intro x hx y hy hne hadj
    rcases hx with rfl | hxT <;> rcases hy with rfl | hyT
    · exact hne rfl
    · exact (hTk_stab.2 y hyT x hs).2 hadj
    · exact (hTk_stab.2 x hxT y hs).1 hadj
    · exact isSimpleIndepSet_iff.mp hTk_ind hxT hyT hne hadj
  have hT'_card : T'.ncard = k + 2 := by
    rw [Set.ncard_insert_of_notMem hs_nmem (Set.toFinite _), hTk_card]
  have hT'_stab : D.IsStableBetween T' H := by
    refine ⟨Set.disjoint_left.mpr fun x hx hxH ↦ ?_, fun x hx y hyH ↦ ?_⟩
    · rcases hx with rfl | hxT
      · exact hxH.2 (Set.mem_insert _ _)
      · exact Set.disjoint_left.mp hTk_stab.1 hxT hxH.1
    · rcases hx with rfl | hxT
      · refine ⟨fun hsy ↦ hsink ⟨y, hyH.1⟩ (induce_adj.mpr hsy),
          fun hys ↦ hyH.2 (Set.mem_insert_of_mem _ (mem_inNeighborSet_iff.mpr hys))⟩
      · exact hTk_stab.2 x hxT y hyH.1
  have hH_ind_le : (D.induce H).indepNum ≤ D.indepNum - (k + 2) := by
    have h := hT'_stab.indepNum_induce_le_sub hT'_ind
    rwa [hT'_card] at h
  have hH_ne : Nonempty H := ⟨⟨w₂, hw₂_H⟩⟩
  have hH_pos : 1 ≤ (D.induce H).indepNum := (D.induce H).one_le_indepNum
  have hH_acyc : (D.induce H).IsAcyclic :=
    isAcyclic_induce_of_two_mul_indepNum_le hg (by omega)
  obtain ⟨⟨wj, hwj_H⟩, hwj_sink, hwj_ed⟩ :=
    exists_isSink_edist_le_two_mul_indepNum_sub_one hH_acyc ⟨w₂, hw₂_H⟩
  have hw₂_wj_le : D.edist w₂ wj ≤ ((2 * D.indepNum - 2 * k - 5 : ℕ) : ℕ∞) := by
    let φ : (D.induce H).Hom D := ⟨Subtype.val, fun h ↦ induce_adj.mp h⟩
    have hbound : (D.induce H).indepNum * 2 - 1 ≤ 2 * D.indepNum - 2 * k - 5 := by omega
    calc
      D.edist w₂ wj ≤ (D.induce H).edist ⟨w₂, hw₂_H⟩ ⟨wj, hwj_H⟩ :=
        φ.edist_le ⟨w₂, hw₂_H⟩ ⟨wj, hwj_H⟩
      _ ≤ ((2 * (D.induce H).indepNum - 1 : ℕ) : ℕ∞) := hwj_ed
      _ ≤ ((2 * D.indepNum - 2 * k - 5 : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
  have hw₁_wj_le : D.edist w₁ wj ≤ ((2 * D.indepNum - 2 * k - 4 : ℕ) : ℕ∞) := by
    calc
      D.edist w₁ wj ≤ D.edist w₁ w₂ + D.edist w₂ wj := D.edist_triangle w₁ w₂ wj
      _ ≤ 1 + ((2 * D.indepNum - 2 * k - 5 : ℕ) : ℕ∞) := add_le_add (edist_le_of_adj hw₁₂) hw₂_wj_le
      _ = ((2 * D.indepNum - 2 * k - 4 : ℕ) : ℕ∞) := by
        have hk3 : k + 3 ≤ D.indepNum := by omega
        exact_mod_cast show 1 + (2 * D.indepNum - 2 * k - 5) = 2 * D.indepNum - 2 * k - 4 by omega
  have hcard1 : (D.distLayer v 1).ncard = d := by
    rw [distLayer_one_eq_outNeighborSet hloop, ← D.outDegree_eq_ncard v, hv]
  have hw₁_dist1' := hw₁_dist1
  have hdiff1 : (D.distLayer v 1 \ {w₁}).ncard = d - 1 := by
    have h := Set.ncard_sdiff_singleton_add_one hw₁_dist1' (Set.toFinite _)
    omega
  exact isSink_diff_inNeighborSet_false hloop hd hd_le hg (by omega) hsw₁ hw₁_dist1 hwj_sink
    hw₁_wj_le hdiff1

private lemma exists_layer_nodes_sequence [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {d : ℕ} (hd : 1 ≤ d) (hd_min : D.minOutDegree = d) (hα : 3 ≤ D.indepNum)
    (hg : 2 * D.indepNum ≤ D.egirth) {v : V} (hv : D.outDegree v = d) :
    ∃ u : ℕ → V, ∀ k < D.indepNum - 1,
      u k ∈ layerCompl D v (2 * k + 1) ∧
        D.outNeighborSet (u k) ⊆ D.reverse.distLayer v (2 * k + 1) := by
  classical
  let hd_le : d ≤ D.minOutDegree := hd_min.ge
  let hd1 : 1 ≤ D.minOutDegree := hd.trans hd_le
  have hrec : ∀ n : ℕ, n ≤ D.indepNum - 1 →
      ∃ f : ℕ → V, ∀ k < n, f k ∈ layerCompl D v (2 * k + 1) ∧
        D.outNeighborSet (f k) ⊆ D.reverse.distLayer v (2 * k + 1) := by
    intro n
    induction n with
    | zero => exact fun _ ↦ ⟨fun _ ↦ v, fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
    | succ m ih =>
      intro hm_le
      obtain ⟨f, hf⟩ := ih (Nat.le_of_succ_le hm_le)
      have hm_odd : 2 * m + 1 ≤ 2 * D.indepNum - 3 := by omega
      have hSm_ne : (layerCompl D v (2 * m + 1)).Nonempty :=
        layerCompl_nonempty_of_outDegree_eq hloop hd hd_le hα hg hv hm_odd
      obtain ⟨hTm_ind, hTm_card⟩ := isSimpleIndepSet_insert_layerNodes hloop hd1 f hf
      have hTm_stab := isStableBetween_insert_layerNodes_layerCompl hloop hd1 f hf
      have hα_Sm : (D.induce (layerCompl D v (2 * m + 1))).indepNum ≤ D.indepNum - (m + 1) := by
        have h := hTm_stab.indepNum_induce_le_sub hTm_ind
        rwa [hTm_card] at h
      have hacyc_Sm : (D.induce (layerCompl D v (2 * m + 1))).IsAcyclic :=
        isAcyclic_induce_of_two_mul_indepNum_le hg (by omega)
      have : Nonempty (layerCompl D v (2 * m + 1)) := hSm_ne.to_subtype
      obtain ⟨⟨s, hs⟩, hsink⟩ := hacyc_Sm.exists_isSink
      have hout := outNeighborSet_subset_of_isSink_layerCompl hloop hd hd_min hα hg hv
        hm_odd f hf hs hsink
      refine ⟨fun k ↦ if k = m then s else f k, fun k hk ↦ ?_⟩
      by_cases hkm : k = m
      · subst hkm
        simp [hs, hout]
      · simp only [hkm, ↓reduceIte]
        exact hf k (by omega)
  exact hrec (D.indepNum - 1) le_rfl

private lemma layer_nodes_unique [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {d : ℕ} (hd : 1 ≤ d) (hd_min : D.minOutDegree = d)
    {v : V} (u : ℕ → V) (hu : ∀ k < D.indepNum - 1,
      u k ∈ layerCompl D v (2 * k + 1) ∧
        D.outNeighborSet (u k) ⊆ D.reverse.distLayer v (2 * k + 1))
    {k₀ : ℕ} {y : V}
    (hyS : y ∈ layerCompl D v (2 * k₀ + 1))
    (hy_out : D.outNeighborSet y ⊆ D.reverse.distLayer v (2 * k₀ + 1)) :
    y = u k₀ := by
  classical
  have hd1 : 1 ≤ D.minOutDegree := hd.trans hd_min.ge
  by_contra hne
  let m := D.indepNum - 1
  have h1_le : 1 ≤ D.indepNum := by
    have : Nonempty V := ⟨v⟩
    exact D.one_le_indepNum
  have hm_add : m + 1 = D.indepNum := by omega
  obtain ⟨hT_ind, hT_card⟩ := isSimpleIndepSet_insert_layerNodes hloop hd1 u hu
  let T : Set V := insert v (u '' (Finset.range m : Set ℕ))
  have hy_nmem : y ∉ T := by
    rw [Set.mem_insert_iff, Set.mem_image]
    rintro (rfl | ⟨k, hk, heq⟩)
    · exact ((mem_layerCompl_iff_edist_gt hloop).mp hyS).1 rfl
    · have hk' := Finset.mem_range.mp hk
      have hed_u := layerNodes_edist_eq hloop hd1 hu hk'
      have hed_y := edist_to_root_of_mem_layerCompl hloop hd1 hyS hy_out
      rw [heq] at hed_u
      have hnat : 2 * k₀ + 1 + 1 = 2 * k + 2 := Nat.cast_injective (hed_y.symm.trans hed_u)
      exact hne (heq.symm.trans (congrArg u (show k = k₀ by omega)))
  have hT'_ind : D.IsSimpleIndepSet (insert y T) := by
    rw [isSimpleIndepSet_iff]
    intro a ha b hb hab hadj
    rcases ha with ha_eq | haT <;> rcases hb with hb_eq | hbT
    · exact hab (ha_eq.trans hb_eq.symm)
    · rw [ha_eq] at hadj
      rw [Set.mem_insert_iff, Set.mem_image] at hbT
      rcases hbT with hb_eq | ⟨k, hk, hb_eq⟩
      · rw [hb_eq] at hadj
        have hed_y := edist_to_root_of_mem_layerCompl hloop hd1 hyS hy_out
        have hle : D.edist y v ≤ ((1 : ℕ) : ℕ∞) := by
          simpa [Nat.cast_one] using edist_le_of_adj hadj
        rw [hed_y] at hle
        have hnat : 2 * k₀ + 1 + 1 ≤ 1 := Nat.cast_le.mp hle
        omega
      · rw [← hb_eq] at hadj
        have hk' := Finset.mem_range.mp hk
        have hm := hy_out (mem_outNeighborSet_iff.mpr hadj)
        rw [mem_distLayer_iff, edist_reverse, layerNodes_edist_eq hloop hd1 hu hk'] at hm
        have hnat : 2 * k + 2 = 2 * k₀ + 1 := Nat.cast_injective hm
        omega
    · rw [hb_eq] at hadj
      rw [Set.mem_insert_iff, Set.mem_image] at haT
      rcases haT with ha_eq | ⟨k, hk, ha_eq⟩
      · rw [ha_eq] at hadj
        exact ((mem_layerCompl_iff_edist_gt hloop).mp hyS).2.1 hadj
      · rw [← ha_eq] at hadj
        have hk' := Finset.mem_range.mp hk
        have hm := (hu k hk').2 (mem_outNeighborSet_iff.mpr hadj)
        rw [mem_distLayer_iff, edist_reverse,
          edist_to_root_of_mem_layerCompl hloop hd1 hyS hy_out] at hm
        have hnat : 2 * k₀ + 1 + 1 = 2 * k + 1 := Nat.cast_injective hm
        omega
    · exact isSimpleIndepSet_iff.mp hT_ind haT hbT hab hadj
  have hle : D.indepNum + 1 ≤ D.indepNum := by
    calc
      D.indepNum + 1 = m + 1 + 1 := by rw [hm_add]
      _ = (insert y T).ncard := by
        rw [Set.ncard_insert_of_notMem hy_nmem (Set.toFinite _), hT_card]
      _ ≤ D.indepNum := hT'_ind.ncard_le_indepNum
  omega

private lemma layer_pair_card_ge [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {d : ℕ} (hd : 1 ≤ d) (hd_min : D.minOutDegree = d)
    (hα : 3 ≤ D.indepNum) (hg : 2 * D.indepNum ≤ D.egirth) {v : V} (hv : D.outDegree v = d)
    (u : ℕ → V) (hu : ∀ k < D.indepNum - 1,
      u k ∈ layerCompl D v (2 * k + 1) ∧
        D.outNeighborSet (u k) ⊆ D.reverse.distLayer v (2 * k + 1))
    {m : ℕ} (hm1 : 1 ≤ m) (hm_lt : m < D.indepNum - 1) :
    2 * d ≤ (D.reverse.distLayer v (2 * m) ∪ D.reverse.distLayer v (2 * m + 1)).ncard := by
  classical
  have hd_le : d ≤ D.minOutDegree := hd_min.ge
  have hd1 : 1 ≤ D.minOutDegree := hd.trans hd_le
  let Xm : Set V := D.outNeighborSet (u m)
  let Tm : Set V := (D.reverse.distLayer v (2 * m) ∪ D.reverse.distLayer v (2 * m + 1)) \ Xm
  have hXm_sub : Xm ⊆ D.reverse.distLayer v (2 * m + 1) := (hu m hm_lt).2
  have hXm_card : d ≤ Xm.ncard := by
    rw [← D.outDegree_eq_ncard (u m)]
    exact hd_le.trans (D.minOutDegree_le (u m))
  have hXm_ne : Xm.Nonempty := (Set.ncard_pos (Set.toFinite Xm)).mp (by omega)
  have hstab_vXm : D.IsStableBetween {v} Xm := by
    refine ⟨Set.disjoint_left.mpr fun x hxv hxX ↦ ?_, fun x hxv y hyX ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp hxv] at hxX
      have hm := hXm_sub hxX
      rw [mem_distLayer_iff, edist_reverse, edist_self] at hm
      have hnat : 0 = 2 * m + 1 := Nat.cast_injective hm
      omega
    · have hxv_eq : x = v := Set.mem_singleton_iff.mp hxv
      subst x
      have hm := hXm_sub hyX
      rw [mem_distLayer_iff, edist_reverse] at hm
      refine ⟨fun hvy ↦ ?_, fun hyv ↦ ?_⟩
      · have hcyc := egirth_le_of_edist_adj_edist (by simp : D.edist v v ≤ (0 : ℕ)) hvy hm.le
        have hlt : ((0 + (2 * m + 1) + 1 : ℕ) : ℕ∞) < ((2 * D.indepNum : ℕ) : ℕ∞) :=
          Nat.cast_lt.mpr (by omega)
        exact not_le_of_gt (hlt.trans_le hg) hcyc
      · have h1 := edist_le_of_adj hyv
        rw [hm] at h1
        have hnat : 2 * m + 1 ≤ 1 := by exact_mod_cast h1
        omega
  have hXm_ind_le : (D.induce Xm).indepNum ≤ D.indepNum - 1 := by
    have h := hstab_vXm.indepNum_induce_le_sub (D.isSimpleIndepSet_singleton v)
    simpa using h
  have hXm_acyc : (D.induce Xm).IsAcyclic :=
    isAcyclic_induce_of_two_mul_indepNum_le hg hXm_ind_le
  have : Nonempty Xm := hXm_ne.to_subtype
  obtain ⟨⟨um, hum_X⟩, hum_sink⟩ := hXm_acyc.exists_isSink
  have hum_out : D.outNeighborSet um ⊆ Tm := by
    intro z hz
    change D.Adj um z at hz
    have hz_nX : z ∉ Xm := fun hzX ↦ hum_sink ⟨z, hzX⟩ (induce_adj.mpr hz)
    by_contra hz_nT
    have hz_nup : z ∉ D.reverse.distLayer v (2 * m) ∪ D.reverse.distLayer v (2 * m + 1) :=
      fun hmem ↦ hz_nT ⟨hmem, hz_nX⟩
    have hum_dist : D.edist um v = ((2 * m + 1 : ℕ) : ℕ∞) := by
      have hm := hXm_sub hum_X
      rwa [mem_distLayer_iff, edist_reverse] at hm
    let Si := layerCompl D v (2 * m + 1)
    have hex_w₂ : ∃ w₂ ∈ Si, D.edist um w₂ ≤ 2 := by
      by_cases hzS : z ∈ Si
      · exact ⟨z, hzS, (edist_le_of_adj hz).trans (by decide)⟩
      · have hz_dist1 : z ∈ D.distLayer v 1 := by
          rw [mem_layerCompl_iff_edist_gt hloop] at hzS
          push Not at hzS
          by_contra hz_n1
          have hnot_vz : ¬ D.Adj v z := fun hadj ↦
            hz_n1 ((mem_distLayer_one_iff hloop).mpr hadj)
          have hzv_le : D.edist z v ≤ ((2 * m + 1 : ℕ) : ℕ∞) := by
            by_cases hzv_eq : z = v
            · rw [hzv_eq, edist_self]; exact bot_le
            · exact hzS hzv_eq hnot_vz
          have hnz_2m : D.edist z v ≠ ((2 * m : ℕ) : ℕ∞) := fun heq ↦
            hz_nup (.inl (by rwa [mem_distLayer_iff, edist_reverse]))
          have hnz_2m1 : D.edist z v ≠ ((2 * m + 1 : ℕ) : ℕ∞) := fun heq ↦
            hz_nup (.inr (by rwa [mem_distLayer_iff, edist_reverse]))
          have hle_lt : D.edist z v ≤ ((2 * m - 1 : ℕ) : ℕ∞) := by
            have hlt1 : D.edist z v < ((2 * m + 1 : ℕ) : ℕ∞) := lt_of_le_of_ne hzv_le hnz_2m1
            have hle1 : D.edist z v ≤ ((2 * m : ℕ) : ℕ∞) := by
              have hlt1' : D.edist z v < ((2 * m : ℕ) : ℕ∞) + 1 := by
                simpa [Nat.cast_add, Nat.cast_one] using hlt1
              exact Order.le_of_lt_add_one hlt1'
            have hlt2 : D.edist z v < ((2 * m : ℕ) : ℕ∞) := lt_of_le_of_ne hle1 hnz_2m
            have heq : ((2 * m : ℕ) : ℕ∞) = ((2 * m - 1 : ℕ) : ℕ∞) + 1 := by
              exact_mod_cast show 2 * m = (2 * m - 1) + 1 by omega
            exact Order.le_of_lt_add_one (hlt2.trans_eq heq)
          have hum_le : D.edist um v ≤ ((2 * m : ℕ) : ℕ∞) := by
            calc
              D.edist um v ≤ D.edist um z + D.edist z v := D.edist_triangle um z v
              _ ≤ 1 + ((2 * m - 1 : ℕ) : ℕ∞) := add_le_add (edist_le_of_adj hz) hle_lt
              _ = ((2 * m : ℕ) : ℕ∞) := by exact_mod_cast show 1 + (2 * m - 1) = 2 * m by omega
          rw [hum_dist] at hum_le
          have hnat : 2 * m + 1 ≤ 2 * m := by exact_mod_cast hum_le
          omega
        obtain ⟨w₂, hw₂_out, hw₂_Sp⟩ :=
          exists_mem_layerCompl_of_mem_distLayer_one hloop hd_le hα hg hv hz_dist1
        have hm_odd : 2 * m + 1 ≤ 2 * D.indepNum - 3 := by omega
        refine ⟨w₂, layerCompl_anti D v hm_odd hw₂_Sp, ?_⟩
        calc
          D.edist um w₂ ≤ D.edist um z + D.edist z w₂ := D.edist_triangle um z w₂
          _ ≤ 1 + 1 := add_le_add (edist_le_of_adj hz)
            (edist_le_of_adj (mem_outNeighborSet_iff.mp hw₂_out))
          _ = 2 := by decide
    obtain ⟨w₂, hw₂_Si, hum_w₂⟩ := hex_w₂
    obtain ⟨hTm_ind, hTm_card⟩ := isSimpleIndepSet_insert_layerNodes hloop hd1 u
      (fun k hk ↦ hu k (hk.trans hm_lt))
    have hTm_stab := isStableBetween_insert_layerNodes_layerCompl hloop hd1 u
      (fun k hk ↦ hu k (hk.trans hm_lt))
    have hSi_ind_le : (D.induce Si).indepNum ≤ D.indepNum - (m + 1) := by
      have h := hTm_stab.indepNum_induce_le_sub hTm_ind
      rwa [hTm_card] at h
    have hSi_acyc : (D.induce Si).IsAcyclic :=
      isAcyclic_induce_of_two_mul_indepNum_le hg (by omega)
    obtain ⟨⟨si, hsi_Si⟩, hsi_sink, hsi_ed⟩ :=
      exists_isSink_edist_le_two_mul_indepNum_sub_one hSi_acyc ⟨w₂, hw₂_Si⟩
    have hm_odd : 2 * m + 1 ≤ 2 * D.indepNum - 3 := by omega
    have hsi_out := outNeighborSet_subset_of_isSink_layerCompl hloop hd hd_min hα hg hv
      hm_odd u (fun k hk ↦ hu k (hk.trans hm_lt)) hsi_Si hsi_sink
    have hsi_eq : si = u m := layer_nodes_unique hloop hd hd_min u hu hsi_Si hsi_out
    subst hsi_eq
    have hw₂_um : D.edist w₂ (u m) ≤ ((2 * D.indepNum - 5 : ℕ) : ℕ∞) := by
      let φ : (D.induce Si).Hom D := ⟨Subtype.val, fun h ↦ induce_adj.mp h⟩
      calc
        D.edist w₂ (u m) ≤ (D.induce Si).edist ⟨w₂, hw₂_Si⟩ ⟨u m, hsi_Si⟩ :=
          φ.edist_le ⟨w₂, hw₂_Si⟩ ⟨u m, hsi_Si⟩
        _ ≤ ((2 * (D.induce Si).indepNum - 1 : ℕ) : ℕ∞) := hsi_ed
        _ ≤ ((2 * D.indepNum - 5 : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
    have hum_um : D.edist um (u m) ≤ ((2 * D.indepNum - 3 : ℕ) : ℕ∞) := by
      calc
        D.edist um (u m) ≤ D.edist um w₂ + D.edist w₂ (u m) := D.edist_triangle um w₂ (u m)
        _ ≤ 2 + ((2 * D.indepNum - 5 : ℕ) : ℕ∞) := add_le_add hum_w₂ hw₂_um
        _ = ((2 * D.indepNum - 3 : ℕ) : ℕ∞) := by
          exact_mod_cast show 2 + (2 * D.indepNum - 5) = 2 * D.indepNum - 3 by omega
    have hum_adj : D.Adj (u m) um := mem_outNeighborSet_iff.mp hum_X
    have hcyc : D.egirth ≤ 1 + ((2 * D.indepNum - 3 : ℕ) : ℕ∞) :=
      (egirth_le_one_add_edist_of_adj hum_adj).trans (add_le_add le_rfl hum_um)
    have hlt : 1 + ((2 * D.indepNum - 3 : ℕ) : ℕ∞) < ((2 * D.indepNum : ℕ) : ℕ∞) := by
      exact_mod_cast show 1 + (2 * D.indepNum - 3) < 2 * D.indepNum by omega
    exact not_le_of_gt (hlt.trans_le hg) hcyc
  have hTm_card : d ≤ Tm.ncard := by
    calc
      d ≤ D.minOutDegree := hd_le
      _ ≤ D.outDegree um := D.minOutDegree_le um
      _ = (D.outNeighborSet um).ncard := D.outDegree_eq_ncard um
      _ ≤ Tm.ncard := Set.ncard_le_ncard hum_out (Set.toFinite _)
  have hunion : Xm ∪ Tm = D.reverse.distLayer v (2 * m) ∪ D.reverse.distLayer v (2 * m + 1) :=
    Set.union_sdiff_cancel (hXm_sub.trans Set.subset_union_right)
  have hdisj : Disjoint Xm Tm := Set.disjoint_left.mpr fun x hx h ↦ h.2 hx
  have hsum := Set.ncard_union_eq hdisj (Set.toFinite Xm) (Set.toFinite Tm)
  rw [hunion] at hsum
  omega

private lemma layerCompl_compl_ncard_ge [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {d : ℕ} (hd : 1 ≤ d) (hd_min : D.minOutDegree = d) (hα : 3 ≤ D.indepNum)
    (hg : 2 * D.indepNum ≤ D.egirth) {v : V} (hv : D.outDegree v = d)
    (u : ℕ → V) (hu : ∀ k < D.indepNum - 1,
      u k ∈ layerCompl D v (2 * k + 1) ∧
        D.outNeighborSet (u k) ⊆ D.reverse.distLayer v (2 * k + 1)) :
    (2 * D.indepNum - 2) * d + 1 ≤ (layerCompl D v (2 * D.indepNum - 3))ᶜ.ncard := by
  classical
  have hd_le : d ≤ D.minOutDegree := hd_min.ge
  let p : ℕ := 2 * D.indepNum - 3
  let A : Finset V := {v}
  let B : Finset V := (D.distLayer v 1).toFinset
  let C₀ : Finset V := (D.reverse.distLayer v 1).toFinset
  let I : Finset ℕ := Finset.Icc 1 (D.indepNum - 2)
  let f : ℕ → Finset V := fun m ↦
    (D.reverse.distLayer v (2 * m)).toFinset ∪ (D.reverse.distLayer v (2 * m + 1)).toFinset
  let P : Finset V := I.biUnion f
  let Scompl : Finset V := ((layerCompl D v p)ᶜ).toFinset
  have hdisj_B_rev : ∀ {j : ℕ} (_ : 1 ≤ j) (_ : j ≤ p),
      Disjoint B (D.reverse.distLayer v j).toFinset := by
    intro j _ hjp
    rw [Finset.disjoint_left]
    intro w hwB hwR
    rw [Set.mem_toFinset, distLayer_one_eq_outNeighborSet hloop, mem_outNeighborSet_iff] at hwB
    rw [Set.mem_toFinset, mem_distLayer_iff, edist_reverse] at hwR
    have hcyc := egirth_le_of_edist_adj_edist (by simp : D.edist v v ≤ (0 : ℕ)) hwB hwR.le
    have hlt : ((0 + j + 1 : ℕ) : ℕ∞) < ((2 * D.indepNum : ℕ) : ℕ∞) := Nat.cast_lt.mpr (by omega)
    exact not_le_of_gt (hlt.trans_le hg) hcyc
  have hdisj_v_rev : ∀ {j : ℕ}, 1 ≤ j → v ∉ (D.reverse.distLayer v j).toFinset := by
    intro j hj1 hvR
    rw [Set.mem_toFinset, mem_distLayer_iff, edist_reverse, edist_self] at hvR
    have hnat : 0 = j := Nat.cast_injective hvR
    omega
  have hv_nmem_B : v ∉ B := fun hvB ↦ by
    rw [Set.mem_toFinset, distLayer_one_eq_outNeighborSet hloop, mem_outNeighborSet_iff] at hvB
    exact hloop v hvB
  have hdisj_AB : Disjoint A B := Finset.disjoint_singleton_left.mpr hv_nmem_B
  have hdisj_C₀_A : Disjoint A C₀ := Finset.disjoint_singleton_left.mpr (hdisj_v_rev le_rfl)
  have hdisj_PA : Disjoint A P := by
    rw [Finset.disjoint_singleton_left, Finset.mem_biUnion]
    rintro ⟨m, hm, hm_mem⟩
    rw [Finset.mem_Icc] at hm
    rcases Finset.mem_union.mp hm_mem with h2m | h2m1
    · exact hdisj_v_rev (by omega) h2m
    · exact hdisj_v_rev (by omega) h2m1
  have hdisj_BC₀ : Disjoint B C₀ := hdisj_B_rev le_rfl (by omega)
  have hdisj_BP : Disjoint B P := by
    rw [Finset.disjoint_left]
    intro w hwB hwP
    rw [Finset.mem_biUnion] at hwP
    obtain ⟨m, hm, hm_mem⟩ := hwP
    rw [Finset.mem_Icc] at hm
    rcases Finset.mem_union.mp hm_mem with h2m | h2m1
    · exact Finset.disjoint_left.mp (hdisj_B_rev (by omega) (by omega)) hwB h2m
    · exact Finset.disjoint_left.mp (hdisj_B_rev (by omega) (by omega)) hwB h2m1
  have hdisj_C₀P : Disjoint C₀ P := by
    rw [Finset.disjoint_left]
    intro w hwC₀ hwP
    rw [Finset.mem_biUnion] at hwP
    obtain ⟨m, hm, hm_mem⟩ := hwP
    rw [Finset.mem_Icc] at hm
    rw [Set.mem_toFinset] at hwC₀
    rcases Finset.mem_union.mp hm_mem with h2m | h2m1
    · rw [Set.mem_toFinset] at h2m
      exact Set.disjoint_left.mp (D.reverse.pairwise_disjoint_distLayer v (by omega)) hwC₀ h2m
    · rw [Set.mem_toFinset] at h2m1
      exact Set.disjoint_left.mp (D.reverse.pairwise_disjoint_distLayer v (by omega)) hwC₀ h2m1
  have hdisj_I : (I : Set ℕ).PairwiseDisjoint f := fun m₁ _ m₂ _ hne ↦ by
    change Disjoint (f m₁) (f m₂)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rcases Finset.mem_union.mp hw₁ with h₁ | h₁ <;> rcases Finset.mem_union.mp hw₂ with h₂ | h₂ <;>
      · rw [Set.mem_toFinset] at h₁ h₂
        exact Set.disjoint_left.mp (D.reverse.pairwise_disjoint_distLayer v (by omega)) h₁ h₂
  have hsub : A ∪ B ∪ C₀ ∪ P ⊆ Scompl := by
    intro w hw
    dsimp only [Scompl]
    rw [Set.mem_toFinset, Set.mem_compl_iff, mem_layerCompl_iff]
    rintro ⟨hne, h1, hno⟩
    rcases Finset.mem_union.mp hw with hwABC | hwP
    · rcases Finset.mem_union.mp hwABC with hwAB | hwC₀
      · rcases Finset.mem_union.mp hwAB with hwA | hwB
        · exact hne (Finset.mem_singleton.mp hwA)
        · rw [Set.mem_toFinset, mem_distLayer_iff] at hwB; exact h1 hwB
      · rw [Set.mem_toFinset, mem_distLayer_iff, edist_reverse] at hwC₀
        exact hno 1 le_rfl (by omega) hwC₀
    · rw [Finset.mem_biUnion] at hwP
      obtain ⟨m, hm, hm_mem⟩ := hwP
      rw [Finset.mem_Icc] at hm
      rcases Finset.mem_union.mp hm_mem with h2m | h2m1
      · rw [Set.mem_toFinset, mem_distLayer_iff, edist_reverse] at h2m
        exact hno (2 * m) (by omega) (by omega) h2m
      · rw [Set.mem_toFinset, mem_distLayer_iff, edist_reverse] at h2m1
        exact hno (2 * m + 1) (by omega) (by omega) h2m1
  have hA_card : #A = 1 := Finset.card_singleton v
  have hB_card : #B = d := by
    rw [← Set.ncard_eq_toFinset_card', distLayer_one_eq_outNeighborSet hloop,
      ← D.outDegree_eq_ncard v, hv]
  have hC₀_card : d ≤ #C₀ := by
    rw [← Set.ncard_eq_toFinset_card']
    calc
      d ≤ D.minOutDegree := hd_le
      _ ≤ D.outDegree (u 0) := D.minOutDegree_le (u 0)
      _ = (D.outNeighborSet (u 0)).ncard := D.outDegree_eq_ncard (u 0)
      _ ≤ (D.reverse.distLayer v 1).ncard := Set.ncard_le_ncard (hu 0 (by omega)).2 (Set.toFinite _)
  have hP_card : (D.indepNum - 2) * (2 * d) ≤ #P := by
    rw [Finset.card_biUnion hdisj_I]
    calc
      (D.indepNum - 2) * (2 * d) = ∑ _m ∈ I, (2 * d) := by simp [I, Nat.card_Icc]
      _ ≤ ∑ m ∈ I, #(f m) := Finset.sum_le_sum fun m hm ↦ by
        rw [Finset.mem_Icc] at hm
        have hge := layer_pair_card_ge hloop hd hd_min hα hg hv u hu hm.1 (by omega)
        rwa [← Set.ncard_coe_finset, Finset.coe_union, Set.coe_toFinset, Set.coe_toFinset]
  have hdisj_ABC_P : Disjoint (A ∪ B ∪ C₀) P :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj_PA, hdisj_BP⟩, hdisj_C₀P⟩
  have hdisj_AB_C₀ : Disjoint (A ∪ B) C₀ := Finset.disjoint_union_left.mpr ⟨hdisj_C₀_A, hdisj_BC₀⟩
  have hsub_le := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj_ABC_P, Finset.card_union_of_disjoint hdisj_AB_C₀,
    Finset.card_union_of_disjoint hdisj_AB] at hsub_le
  have hScompl_eq : #Scompl = (layerCompl D v (2 * D.indepNum - 3))ᶜ.ncard :=
    (Set.ncard_eq_toFinset_card' _).symm
  have hmul : (2 * D.indepNum - 2) * d = 2 * d + (D.indepNum - 2) * (2 * d) := by
    have : 2 * D.indepNum - 2 = 2 + 2 * (D.indepNum - 2) := by omega
    rw [this, add_mul]; ring
  omega

/-- **Hompe's layer lemma (Lemma 2.2)**: let `D` be a finite loopless digraph
with `D.minOutDegree = d ≥ 1`, `3 ≤ D.indepNum`, `2 * D.indepNum ≤ D.egirth`, and let `v : V`
attain `D.outDegree v = d`. Set `p := 2 * D.indepNum - 3`. Then:
1. For each odd `1 ≤ i ≤ p`, there exists a unique `u ∈ layerCompl D v i` satisfying
   `D.distLayer u 1 ⊆ D.reverse.distLayer v i`.
2. `(layerCompl D v p)ᶜ.ncard ≥ (2 * D.indepNum - 2) * d + 1`. -/
theorem layerLemma [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {d : ℕ} (hd : 1 ≤ d) (hd_min : D.minOutDegree = d) (hα : 3 ≤ D.indepNum)
    (hg : 2 * D.indepNum ≤ D.egirth) {v : V} (hv : D.outDegree v = d) :
    let p := 2 * D.indepNum - 3
    (∀ i : ℕ, Odd i → 1 ≤ i → i ≤ p →
      ∃! u ∈ layerCompl D v i, D.distLayer u 1 ⊆ D.reverse.distLayer v i) ∧
      (2 * D.indepNum - 2) * d + 1 ≤ (layerCompl D v p)ᶜ.ncard := by
  classical
  dsimp only
  obtain ⟨u, hu⟩ := exists_layer_nodes_sequence hloop hd hd_min hα hg hv
  refine ⟨fun i hi_odd _ hi_le ↦ ?_,
    layerCompl_compl_ncard_ge hloop hd hd_min hα hg hv u hu⟩
  obtain ⟨k, rfl⟩ := hi_odd
  have hk : k < D.indepNum - 1 := by omega
  refine ⟨u k, ⟨(hu k hk).1, ?_⟩, fun y ⟨hyS, hy_out⟩ ↦ ?_⟩
  · rw [distLayer_one_eq_outNeighborSet hloop]
    exact (hu k hk).2
  · rw [distLayer_one_eq_outNeighborSet hloop] at hy_out
    exact layer_nodes_unique hloop hd hd_min u hu hyS hy_out

end LayerLemmaProof

end Papers.arxiv_1908_02902
