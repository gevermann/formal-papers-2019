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

public import PaperLib.Combinatorics.Digraph.Lichiardopol
public import PaperLib.Combinatorics.Digraph.Metric

/-!
# Foundations, Acyclicity Criterion, and Bounded-Length Paths to Sinks

Formalization of Section 1 (Lemma 1.1, Lemma 1.2, Conjecture 1.1) and the acyclic path-to-sink
lemma (Lemma 2.1) of Patrick Hompe's *Proof of the Caccetta–Häggkvist conjecture for digraphs with
small independence number* (`arXiv:1908.02902v4`, `main.tex`), built on `Digraph.indepNum`,
`Digraph.egirth`, `Digraph.distLayer`, `Digraph.IsAcyclic`, and
`Digraph.CaccettaHaggkvistConjectureAt`:

1. **Complement of shortest-path layers (`layerCompl`)**:
   for `v : V` and `i : ℕ`, `layerCompl D v i` is the complement of
   `{v} ∪ D.distLayer v 1 ∪ ⋃ j ∈ Finset.Icc 1 i, D.reverse.distLayer v j`, matching Hompe's
   neighborhood complement `V(G) \ (N_1^+(v) ∪ {v} ∪ ⋃_{j=1}^i N_j^-(v))` in Lemma 2.2, together
   with its `edist` characterization and antitonicity in `i`.
2. **Cycle and acyclicity lemmas**:
   - `girth_le_two_mul_indepNum_add_one`: Lemma 1.1, delegating to
     `Digraph.egirth_le_two_mul_indepNum_add_one`.
   - `isAcyclic_of_hom_injective_of_two_mul_indepNum_le`,
     `isAcyclic_of_le_of_two_mul_indepNum_le`, and `isAcyclic_induce_of_two_mul_indepNum_le`:
     Lemma 1.2, establishing acyclicity of every subdigraph `H` with `α(H) ≤ α(G) - 1` when
     `2 * α(G) ≤ egirth(G)`.
3. **Bounded-length paths to sinks**:
   - `exists_isPath_isSink_length_le_two_mul_indepNum_sub_one` and
     `exists_isSink_edist_le_two_mul_indepNum_sub_one`: Lemma 2.1, showing that every vertex in a
     finite acyclic digraph reaches a vertex of outdegree `0` (`Digraph.IsSink`) along a simple
     directed path of length at most `2 * D.indepNum - 1`.

## Main declarations

- `Papers.arxiv_1908_02902.layerCompl`, `Papers.arxiv_1908_02902.mem_layerCompl_iff`,
  `Papers.arxiv_1908_02902.mem_layerCompl_iff_edist_gt`,
  `Papers.arxiv_1908_02902.layerCompl_anti`
- `Papers.arxiv_1908_02902.girth_le_two_mul_indepNum_add_one`
- `Papers.arxiv_1908_02902.isAcyclic_of_hom_injective_of_two_mul_indepNum_le`,
  `Papers.arxiv_1908_02902.isAcyclic_of_le_of_two_mul_indepNum_le`,
  `Papers.arxiv_1908_02902.isAcyclic_induce_of_two_mul_indepNum_le`
- `Papers.arxiv_1908_02902.exists_isPath_isSink_length_le_two_mul_indepNum_sub_one`,
  `Papers.arxiv_1908_02902.exists_isSink_edist_le_two_mul_indepNum_sub_one`

## Source correspondence

- `arXiv:1908.02902v4` (`main.tex`):
  - Section 1 (`N_1^+(v)`, `N_i^-(v)` via `Digraph.distLayer` and `Digraph.reverse.distLayer`) and
    Lemma 2.2 (`S_i`, line 96): `layerCompl`.
  - Lemma 1.1 (lines 65–67): `girth_le_two_mul_indepNum_add_one`.
  - Lemma 1.2 (lines 73–75): `isAcyclic_of_hom_injective_of_two_mul_indepNum_le`,
    `isAcyclic_of_le_of_two_mul_indepNum_le`, `isAcyclic_induce_of_two_mul_indepNum_le`.
  - Conjecture 1.1 (lines 80–82): canonical `Digraph.CaccettaHaggkvistConjectureAt`.
  - Lemma 2.1 (lines 90–92): `exists_isPath_isSink_length_le_two_mul_indepNum_sub_one`,
    `exists_isSink_edist_le_two_mul_indepNum_sub_one`.
-/

public section

namespace Papers.arxiv_1908_02902

open Digraph Finset Function Relation

section LayerCompl
variable {V : Type*}

/-- Complement of `{v} ∪ N_1^+(v) ∪ ⋃ j ∈ [1, i], N_j^-(v)` in `D`, formalizing the vertex set
of `S_i` in Lemma 2.2 (`arXiv:1908.02902v4`, `main.tex`, line 96). -/
def layerCompl (D : Digraph V) (v : V) (i : ℕ) : Set V :=
  (insert v (D.distLayer v 1 ∪ ⋃ j ∈ Finset.Icc 1 i, D.reverse.distLayer v j))ᶜ

/-- Definitional unfolding of `layerCompl`. -/
lemma layerCompl_def (D : Digraph V) (v : V) (i : ℕ) :
    layerCompl D v i =
      (insert v (D.distLayer v 1 ∪ ⋃ j ∈ Finset.Icc 1 i, D.reverse.distLayer v j))ᶜ := by rfl

/-- Membership characterization for `layerCompl`. -/
@[simp, grind =] theorem mem_layerCompl_iff {D : Digraph V} {v u : V} {i : ℕ} :
    u ∈ layerCompl D v i ↔
      u ≠ v ∧ D.edist v u ≠ 1 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ i → D.edist u v ≠ j := by
  simp only [layerCompl_def, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_union,
    Set.mem_iUnion, Finset.mem_Icc, mem_distLayer_iff, edist_reverse]
  push Not
  constructor
  · rintro ⟨hne, h1, hj⟩
    exact ⟨hne, h1, fun j hj1 hji ↦ hj j ⟨hj1, hji⟩⟩
  · rintro ⟨hne, h1, hj⟩
    exact ⟨hne, h1, fun j ⟨hj1, hji⟩ ↦ hj j hj1 hji⟩

/-- In a loopless digraph, `u ∈ layerCompl D v i` if and only if `u ≠ v`, `¬ D.Adj v u`, and
`(i : ℕ∞) < D.edist u v`. -/
theorem mem_layerCompl_iff_edist_gt {D : Digraph V} (hloop : D.IsLoopless) {v u : V} {i : ℕ} :
    u ∈ layerCompl D v i ↔ u ≠ v ∧ ¬ D.Adj v u ∧ (i : ℕ∞) < D.edist u v := by
  rw [mem_layerCompl_iff]
  refine and_congr_right fun hne ↦ and_congr (not_congr hloop.edist_eq_one_iff_adj)
    ⟨fun h ↦ ?_, fun hlt j _ hji heq ↦ ?_⟩
  · by_contra hle
    have hle' : D.edist u v ≤ i := le_of_not_gt hle
    have hntop : D.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top i) hle'
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hntop
    have hm1 : 1 ≤ m := by
      have hpos : (0 : ℕ∞) < (m : ℕ∞) := hm ▸ edist_pos_of_ne hne
      exact Nat.cast_pos.mp hpos
    have hmi : m ≤ i := Nat.cast_le.mp (hm ▸ hle')
    exact h m hm1 hmi hm.symm
  · have hle : D.edist u v ≤ (i : ℕ∞) := heq ▸ Nat.cast_le.mpr hji
    exact not_le_of_gt hlt hle

/-- `layerCompl D v i` is antitone in the layer index `i`. -/
@[gcongr] theorem layerCompl_anti (D : Digraph V) (v : V) {i j : ℕ} (hij : i ≤ j) :
    layerCompl D v j ⊆ layerCompl D v i := by
  intro u hu
  rw [mem_layerCompl_iff] at hu ⊢
  exact ⟨hu.1, hu.2.1, fun k hk1 hki ↦ hu.2.2 k hk1 (hki.trans hij)⟩

end LayerCompl

section AcyclicAndTrivial
variable {V : Type*}

/-- **Hompe's cycle-length bound (Lemma 1.1)**: every non-acyclic finite digraph `D`
satisfies `D.egirth ≤ 2 * D.indepNum + 1`. -/
theorem girth_le_two_mul_indepNum_add_one [Finite V] {D : Digraph V} (h : ¬ D.IsAcyclic) :
    D.egirth ≤ 2 * D.indepNum + 1 :=
  Digraph.egirth_le_two_mul_indepNum_add_one h

/-- **Hompe's acyclicity criterion (Lemma 1.2, injective homomorphism form)**: if
`2 * D.indepNum ≤ D.egirth` on a digraph `D` and `φ : H.Hom D` is an injective homomorphism
from a finite digraph `H` satisfying `H.indepNum ≤ D.indepNum - 1`, then `H` is acyclic. -/
theorem isAcyclic_of_hom_injective_of_two_mul_indepNum_le {W : Type*} [Finite W]
    {D : Digraph V} {H : Digraph W} (φ : H.Hom D) (hinj : Injective φ)
    (hg : 2 * D.indepNum ≤ D.egirth) (hα : H.indepNum ≤ D.indepNum - 1) : H.IsAcyclic := by
  by_contra hnot
  rcases Nat.eq_zero_or_pos D.indepNum with h0 | hpos
  · rw [h0] at hα
    have hH0 : H.indepNum = 0 := Nat.eq_zero_of_le_zero hα
    have : IsEmpty W := indepNum_eq_zero_iff.mp hH0
    exact hnot (isAcyclic_of_isEmpty H)
  · have hH_eg : H.egirth ≤ 2 * H.indepNum + 1 := girth_le_two_mul_indepNum_add_one hnot
    have hD_le_H : D.egirth ≤ H.egirth := φ.egirth_le_of_injective hinj
    have hlt : 2 * H.indepNum + 1 < 2 * D.indepNum := by omega
    have hlt_cast : ((2 * H.indepNum + 1 : ℕ) : ℕ∞) < ((2 * D.indepNum : ℕ) : ℕ∞) :=
      Nat.cast_lt.mpr hlt
    exact not_le_of_gt hlt_cast (hg.trans (hD_le_H.trans hH_eg))

/-- **Hompe's acyclicity criterion (Lemma 1.2, spanning subdigraph form)**: if
`2 * D.indepNum ≤ D.egirth` on a finite digraph `D` and `H ≤ D` satisfies
`H.indepNum ≤ D.indepNum - 1`, then `H` is acyclic. -/
theorem isAcyclic_of_le_of_two_mul_indepNum_le [Finite V] {D H : Digraph V} (hle : H ≤ D)
    (hg : 2 * D.indepNum ≤ D.egirth) (hα : H.indepNum ≤ D.indepNum - 1) : H.IsAcyclic :=
  isAcyclic_of_hom_injective_of_two_mul_indepNum_le
    (⟨id, fun hadj ↦ hle hadj⟩ : H.Hom D) injective_id hg hα

/-- **Hompe's acyclicity criterion (Lemma 1.2, induced subdigraph form)**: if
`2 * D.indepNum ≤ D.egirth` on a finite digraph `D` and `(D.induce S).indepNum ≤ D.indepNum - 1`,
then `D.induce S` is acyclic. -/
theorem isAcyclic_induce_of_two_mul_indepNum_le [Finite V] {D : Digraph V}
    (hg : 2 * D.indepNum ≤ D.egirth) {S : Set V}
    (hα : (D.induce S).indepNum ≤ D.indepNum - 1) : (D.induce S).IsAcyclic :=
  isAcyclic_of_hom_injective_of_two_mul_indepNum_le
    (⟨Subtype.val, fun hadj ↦ induce_adj.mp hadj⟩ : (D.induce S).Hom D)
    Subtype.val_injective hg hα

end AcyclicAndTrivial

section PathToSink
variable {V : Type*}

/-- **Bounded-length path to a sink (Lemma 2.1)**: in every finite acyclic digraph `D`,
every vertex `v` admits a simple directed path `p` of length at most `2 * D.indepNum - 1` to some
sink `u` (`D.IsSink u`, equivalently `D.outDegree u = 0`). -/
theorem exists_isPath_isSink_length_le_two_mul_indepNum_sub_one [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) (v : V) :
    ∃ (u : V) (p : TauCeti.ArrowWalk D.AdjHom v u),
      D.IsSink u ∧ p.IsPath ∧ p.length ≤ 2 * D.indepNum - 1 := by
  classical
  have hex_sink : ∃ u : V, ReflTransGen D.Adj v u ∧ D.IsSink u := by
    let R : Set V := {w : V | ReflTransGen D.Adj v w}
    have : Nonempty R := ⟨⟨v, ReflTransGen.refl⟩⟩
    obtain ⟨⟨u, hu⟩, hsink⟩ := (hacyc.induce R).exists_isSink
    refine ⟨u, hu, fun w huw ↦ ?_⟩
    have hwR : w ∈ R := hu.tail huw
    exact hsink ⟨w, hwR⟩ (induce_adj.mpr huw)
  have hex_len : ∃ k : ℕ, ∃ (u : V) (p : TauCeti.ArrowWalk D.AdjHom v u),
      D.IsSink u ∧ p.length = k := by
    obtain ⟨u, hvu, hsink⟩ := hex_sink
    obtain ⟨p⟩ := D.nonempty_arrowWalk_iff_reflTransGen.mpr hvu
    exact ⟨p.length, u, p, hsink, rfl⟩
  let k := Nat.find hex_len
  obtain ⟨u, p, hsink, hlen⟩ := Nat.find_spec hex_len
  have hpath : p.IsPath := hacyc.isPath_arrowWalk p
  have hle : k ≤ 2 * D.indepNum - 1 := by
    by_contra hgt
    have : Nonempty V := ⟨v⟩
    have hα_pos : 1 ≤ D.indepNum := D.one_le_indepNum
    have h2α_le : 2 * D.indepNum ≤ k := by omega
    have hk_eq : k = p.length := hlen.symm
    let vs := p.vertices
    have hvs_len : vs.length = k + 1 := by
      rw [hk_eq]
      exact @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v u p
    have hvs_nodup : vs.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hpath
    have hno_short : ∀ {i j : ℕ} (hi : i < vs.length) (hj : j < vs.length),
        i + 2 ≤ j → ¬ D.Adj vs[i] vs[j] := by
      intro i j hi hj hij hadj
      have hle_i : D.edist v vs[i] ≤ i := by
        have h0 := @Quiver.Path.getElem_vertices_zero V ⟨D.AdjHom⟩ v u p
        have hed := D.edist_vertices_le p (Nat.zero_le i) (by omega)
        simpa [vs, h0] using hed
      have hle_j : D.edist vs[j] u ≤ ((k - j : ℕ) : ℕ∞) := by
        have hne : p.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ v u p
        have hgl := @Quiver.Path.vertices_getLast V ⟨D.AdjHom⟩ v u p hne
        have hpv : p.vertices.length = p.length + 1 :=
          @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v u p
        have hlast_eq : p.vertices[p.length]'(by omega) = u := by
          rw [List.getLast_eq_getElem] at hgl
          simpa [hpv] using hgl
        have hed := D.edist_vertices_le p (show j ≤ p.length by omega) le_rfl
        have hle_coe : D.edist (p.vertices[j]'(by omega)) (p.vertices[p.length]'(by omega)) ≤
            ((k - j : ℕ) : ℕ∞) := by
          simpa only [← hk_eq] using hed
        rw [hlast_eq] at hle_coe
        exact hle_coe
      obtain ⟨q₁, hq₁⟩ := edist_le_iff_exists_arrowWalk.mp hle_i
      obtain ⟨q₂, hq₂⟩ := edist_le_iff_exists_arrowWalk.mp hle_j
      let q : TauCeti.ArrowWalk D.AdjHom v u := (q₁.cons ⟨hadj⟩).comp q₂
      have hq_len : q.length = q₁.length + 1 + q₂.length := by
        have hc := @Quiver.Path.length_comp V ⟨D.AdjHom⟩ v vs[j] (q₁.cons ⟨hadj⟩) u q₂
        exact hc
      have hq_lt : q.length < k := by omega
      exact Nat.find_min hex_len hq_lt ⟨u, q, hsink, rfl⟩
    have hreach : ∀ {i j : ℕ} (hi : i < vs.length) (hj : j < vs.length),
        i < j → TransGen D.Adj vs[i] vs[j] := by
      intro i j hi hj hij
      have hed : D.edist vs[i] vs[j] ≤ (j - i : ℕ) :=
        D.edist_vertices_le p (le_of_lt hij) (by omega)
      have hntop : D.edist vs[i] vs[j] ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed
      have hrt := edist_ne_top_iff_reflTransGen.mp hntop
      have hne : vs[i] ≠ vs[j] := fun heq ↦
        Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hvs_nodup).mp heq)
      exact (reflTransGen_iff_eq_or_transGen.mp hrt).resolve_left hne.symm
    let idx : Fin (D.indepNum + 1) → V := fun a ↦ vs[2 * a.val]'(by omega)
    have hidx_inj : Injective idx := fun a b hab ↦ by
      have heq := (List.Nodup.getElem_inj_iff hvs_nodup).mp hab
      exact Fin.ext (by omega)
    let s : Finset V := Finset.univ.map ⟨idx, hidx_inj⟩
    have hs_ind : D.IsSimpleIndepSet (s : Set V) := by
      rw [isSimpleIndepSet_iff]
      rintro x hx y hy hne hxy
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨a, -, rfl⟩ := hx
      obtain ⟨b, -, rfl⟩ := hy
      have hab : a.val ≠ b.val := fun heq ↦ hne (congrArg idx (Fin.ext heq))
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact hno_short (by omega) (by omega) (by omega) hxy
      · exact hacyc (idx b) ((hreach (by omega) (by omega) (by omega)).tail hxy)
    have hcard : D.indepNum + 1 ≤ D.indepNum := by
      simpa [s] using hs_ind.card_le_indepNum
    omega
  exact ⟨u, p, hsink, hpath, hlen ▸ hle⟩

/-- Distance corollary of `exists_isPath_isSink_length_le_two_mul_indepNum_sub_one`: in a finite
acyclic digraph `D`, every vertex `v` has extended directed distance at most `2 * D.indepNum - 1`
to some sink `u`. -/
theorem exists_isSink_edist_le_two_mul_indepNum_sub_one [Finite V] {D : Digraph V}
    (hacyc : D.IsAcyclic) (v : V) :
    ∃ u : V, D.IsSink u ∧ D.edist v u ≤ (2 * D.indepNum - 1 : ℕ) := by
  obtain ⟨u, p, hsink, -, hlen⟩ := exists_isPath_isSink_length_le_two_mul_indepNum_sub_one hacyc v
  exact ⟨u, hsink, (D.edist_le_length p).trans (Nat.cast_le.mpr hlen)⟩

end PathToSink

end Papers.arxiv_1908_02902
