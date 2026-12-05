module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold Filtser, Lee-Ad Gottlieb, Robert
   Krauthgamer, "Labelings vs. Embeddings: On Distributed Representations of Distances",
   arXiv:1907.06857, https://arxiv.org/abs/1907.06857. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_06857.Defs
public import Papers.arxiv_1907_06857.GeneralLabeling
public import Papers.arxiv_1907_06857.GeneralNoPriority
public import Papers.arxiv_1907_06857.GeneralTradeoff
public import Papers.arxiv_1907_06857.PlanarCycle
public import Papers.arxiv_1907_06857.PlanarGraphs
public import Papers.arxiv_1907_06857.Trees
import Papers.arxiv_1907_06857.TreeFold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Non-Vacuity and Sharpness Witnesses

Provides unconditional, non-degenerate intended-domain joint-hypothesis witnesses confirming that
the core structures, predicates, and theorem hypotheses of `Papers.arxiv_1907_06857` are jointly
inhabited on nontrivial mathematical objects (never degenerate `Fin 0`, `Fin 1`, `∅`, or zero-metric
toys):

* `witness_general_labeling_and_tradeoff`: nontrivial 6-point cycle metric space `C_6` satisfying
  the hypotheses of Theorems 2.1 and 2.4 / Corollary 2.5.
* `witness_good_bip_three`: non-complete `3 × 3` bipartite matrix satisfying `IsGoodBip` with
  both distance-1 and distance-3 cross-pairs in `bipAugNoEdge`.
* `witness_weighted_tree_three`: 3-vertex path tree with distinct positive edge weights `2` and `3`,
  satisfying `SimpleGraph.IsTree` and witnessing Lemma 4.1 and Theorem 4.2.
* `witness_planar_cycle_six_sharp_isometry`: connected topologically planar cycle `C_6` together
  with an explicit isometric embedding into `LinfSpace 3`, witnessing tightness of Theorem 5.1.
* `witness_planar_grid_two`: `2 × 2` subdivided planar grid family `planarGridGraphOfMatrix`
  witnessing connectivity, topological planarity, and distinct outer-face distances across matrices.
-/

public section

namespace Papers.arxiv_1907_06857

open SimpleGraph

/-- Non-degenerate 6-point cycle metric space witness for `WordLabeling.IsExact`,
`WordLabeling.HasPrioritizedSize`, `HasPrioritizedDim`, and `HasPrioritizedContractiveDistortion`.
-/
theorem witness_general_labeling_and_tradeoff :
    let _ := simpleGraphMetricSpace (SimpleGraph.cycleGraph 6) (cycleGraph_connected (by omega))
    (dist (0 : Fin 6) 3 = 3) ∧
    (∃ L : WordLabeling (Fin 6),
      L.decode = generalExactDecode ∧ L.IsExact ∧
      L.HasPrioritizedSize (Equiv.refl (Fin 6)) id) ∧
    (∃ f : Fin 6 → LinfSpace 6,
      HasPrioritizedDim f (Equiv.refl (Fin 6)) (fun j ↦ 2 * j) ∧
      HasPrioritizedContractiveDistortion f (Equiv.refl (Fin 6))
        (fun j ↦ 2 * (max 1 ⌈Real.logb 2 (j : ℝ)⌉₊ : ℝ))) := by
  let _ := simpleGraphMetricSpace (SimpleGraph.cycleGraph 6) (cycleGraph_connected (by omega))
  refine ⟨?_, thm_general_graph_priority_labeling_ub (Equiv.refl (Fin 6)), ?_⟩
  · rw [simpleGraphMetricSpace_dist, cycleGraph_dist_eq (by omega)]
    have hc : cycDist (0 : Fin 6) 3 = 3 := by decide
    rw [hc]
    norm_num
  · obtain ⟨f, hdim, hdist⟩ :=
      cor_general_graph_priority_distortion_embedding_log (Equiv.refl (Fin 6)) (t := 1) (by omega)
    refine ⟨f, ?_, ?_⟩
    · refine hdim.mono fun j _ ↦ ?_
      simp
    · rw [hasPrioritizedContractiveDistortion_iff] at hdist ⊢
      refine ⟨hdist.1, fun k m hkm ↦ ?_⟩
      simpa using hdist.2 k m hkm

/-- Non-complete `3 × 3` bipartite matrix `E u v := decide (u ≠ v)` witnessing `IsGoodBip`,
connectivity of `bipAugNoEdge E`, and both edge (distance 1) and non-edge (distance 3) pairs. -/
theorem witness_good_bip_three :
    let E : BipMatrix 3 := fun u v ↦ decide (u ≠ v)
    IsGoodBip E ∧
    (bipAugNoEdge E).Connected ∧
    (bipAugNoEdge E).dist (Sum.inl 0) (Sum.inr (Sum.inl 1)) = 1 ∧
    (bipAugNoEdge E).dist (Sum.inl 0) (Sum.inr (Sum.inl 0)) = 3 := by
  let E : BipMatrix 3 := fun u v ↦ decide (u ≠ v)
  have hgood : IsGoodBip E := by
    rw [isGoodBip_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  have hconn : (bipAugNoEdge E).Connected := bipAugNoEdge_connected (by omega) hgood
  have h1 : (bipAugNoEdge E).dist (Sum.inl 0) (Sum.inr (Sum.inl 1)) = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by rw [bipAugNoEdge_adj_iff]; simp [E])
  have h3 : (bipAugNoEdge E).dist (Sum.inl 0) (Sum.inr (Sum.inl 0)) = 3 := by
    rw [bipAugNoEdge_dist (by omega) hgood]
    have hnot : ¬ (bipAugNoEdge E).Adj (Sum.inl 0) (Sum.inr (Sum.inl 0)) := by
      rw [bipAugNoEdge_adj_iff]
      simp [E]
    simp [hnot]
  exact ⟨hgood, hconn, h1, h3⟩

/-- Path graph `0 — 1 — 2` on `Fin 3` with distinct positive edge weights `w(0, 1) = 2`,
`w(1, 2) = 3`, witnessing `WeightedGraph`, `SimpleGraph.IsTree`, Lemma 4.1, and Theorem 4.2. -/
theorem witness_weighted_tree_three :
    ∃ (W : WeightedGraph (Fin 3)),
      W.graph.IsTree ∧
      vertexDist W.graph W.weight 0 2 = 5 ∧
      (∃ (D : ℕ) (f : Fin 3 → LinfSpace D) (m : ℕ) (W' : WeightedGraph (Fin m))
        (g : Fin 3 → Fin m),
        W'.graph.IsTree ∧
        D ≤ ⌊(2 / Real.logb 2 (3 / 2)) *
          Real.logb 2 (({(0 : Fin 3), 2} : Finset (Fin 3)).card : ℝ)⌋₊ ∧
        (∀ x y : Fin 3, dist (f x) (f y) ≤ vertexDist W.graph W.weight x y) ∧
        (({(0 : Fin 3), 2} : Finset (Fin 3)).image g).card = 1) ∧
      (∃ (D : ℕ) (f : Fin 3 → LinfSpace D),
        (∀ x y : Fin 3, dist (f x) (f y) = vertexDist W.graph W.weight x y) ∧
        HasPrioritizedDim f (Equiv.refl (Fin 3))
          (fun j ↦ 16 * (⌈Real.logb 2 (j : ℝ)⌉₊ + 1))) := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
      symm := ⟨fun a b h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
      loopless := ⟨fun a h ↦ by fin_cases a <;> simp at h⟩ }
  have h01 : G.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : G.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hconn : G.Connected := by
    have : Nonempty (Fin 3) := ⟨0⟩
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have hto1 : ∀ x : Fin 3, G.Reachable x 1 := by
      intro x; fin_cases x
      · exact h01.reachable
      · exact SimpleGraph.Reachable.refl 1
      · exact h12.symm.reachable
    exact (hto1 u).trans (hto1 v).symm
  have hT : G.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hset : G.edgeSet = {s((0 : Fin 3), 1), s(1, 2)} := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
      fin_cases a <;> fin_cases b <;> simp [G]
    rw [hset, Nat.card_fin]
    have hne : (s((0 : Fin 3), 1) : Sym2 (Fin 3)) ≠ s(1, 2) := by decide
    have hcard : Nat.card ({s((0 : Fin 3), 1), s(1, 2)} : Set (Sym2 (Fin 3))) = 2 := by
      rw [← Finset.coe_pair, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hne]
    omega
  let w : Sym2 (Fin 3) → ℝ := Sym2.lift ⟨fun a b ↦
    if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 2 else 3, fun a b ↦ by
      fin_cases a <;> fin_cases b <;> rfl⟩
  have hw_pos : ∀ ⦃a b : Fin 3⦄, G.Adj a b → 0 < w s(a, b) := by
    intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [w]
  let W : WeightedGraph (Fin 3) := ⟨G, w, hw_pos, hconn⟩
  have hdist02 : vertexDist W.graph W.weight 0 2 = 5 := by
    let p : G.Walk 0 2 := SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 .nil)
    have hp : p.IsPath := by
      simp [p, SimpleGraph.Walk.isPath_def]
    rw [vertexDist_eq_walkLength_treePath W hT 0 2, ← treePath_unique hT hp]
    simp [p, walkLength_cons, walkLength_nil, W, w]
    norm_num
  obtain ⟨D₁, f₁, m₁, W', hT', g₁, hD₁, hcontr₁, _, _, hcard₁⟩ :=
    lem_terminal_tree W hT ({0, 2} : Finset (Fin 3)) (Finset.insert_nonempty _ _)
  obtain ⟨D₂, f₂, hiso₂, hdim₂⟩ := thm_tree_priority_linfty W hT (Equiv.refl (Fin 3))
  exact ⟨W, hT, hdist02, ⟨D₁, f₁, m₁, W', g₁, hT', hD₁, hcontr₁, hcard₁⟩, ⟨D₂, f₂, hiso₂, hdim₂⟩⟩

/-- Non-degenerate planar cycle `C_6` (`n = 3`) witnessing topological planarity, connectivity,
and an explicit sharp isometric embedding into `LinfSpace 3` (matching Theorem 5.1's `n ≤ D`
bound with equality `D = 3`). -/
theorem witness_planar_cycle_six_sharp_isometry :
    (SimpleGraph.cycleGraph 6).IsTopologicallyPlanar ∧
    (SimpleGraph.cycleGraph 6).Connected ∧
    (SimpleGraph.cycleGraph 6).dist 0 3 = 3 ∧
    ∃ f : Fin 6 → LinfSpace 3,
      @IsMetricIsometry (Fin 6) (LinfSpace 3)
        (simpleGraphMetricSpace (SimpleGraph.cycleGraph 6)
          (cycleGraph_connected (by omega))).toPseudoMetricSpace _ f := by
  have hconn := cycleGraph_connected (m := 6) (by omega)
  have hd03 : (SimpleGraph.cycleGraph 6).dist 0 3 = 3 := by
    rw [cycleGraph_dist_eq (by omega)]; decide
  let f : Fin 6 → LinfSpace 3 := fun u ↦
    WithLp.toLp ⊤ fun c : Fin 3 ↦ ((SimpleGraph.cycleGraph 6).dist u ⟨c.val, by omega⟩ : ℝ)
  refine ⟨isTopologicallyPlanar_cycleGraph 6, hconn, hd03, f, ?_⟩
  rw [@isMetricIsometry_iff (Fin 6) (LinfSpace 3)
    (simpleGraphMetricSpace (SimpleGraph.cycleGraph 6) hconn).toPseudoMetricSpace _ f]
  intro u v
  rw [simpleGraphMetricSpace_dist]
  apply le_antisymm
  · refine dist_linfSpace_le_of_forall (f u) (f v) (Nat.cast_nonneg _) fun c ↦ ?_
    change |((SimpleGraph.cycleGraph 6).dist u ⟨c.val, by omega⟩ : ℝ) -
      ((SimpleGraph.cycleGraph 6).dist v ⟨c.val, by omega⟩ : ℝ)| ≤
      ((SimpleGraph.cycleGraph 6).dist u v : ℝ)
    have htri1 : (SimpleGraph.cycleGraph 6).dist u ⟨c.val, by omega⟩ ≤
        (SimpleGraph.cycleGraph 6).dist u v + (SimpleGraph.cycleGraph 6).dist v ⟨c.val, by omega⟩ :=
      hconn.dist_triangle
    have htri2 : (SimpleGraph.cycleGraph 6).dist v ⟨c.val, by omega⟩ ≤
        (SimpleGraph.cycleGraph 6).dist u v +
          (SimpleGraph.cycleGraph 6).dist u ⟨c.val, by omega⟩ := by
      rw [SimpleGraph.dist_comm (u := u) (v := v)]; exact hconn.dist_triangle
    have h1 : ((SimpleGraph.cycleGraph 6).dist u ⟨c.val, by omega⟩ : ℝ) ≤
        ((SimpleGraph.cycleGraph 6).dist u v : ℝ) +
        ((SimpleGraph.cycleGraph 6).dist v ⟨c.val, by omega⟩ : ℝ) := by exact_mod_cast htri1
    have h2 : ((SimpleGraph.cycleGraph 6).dist v ⟨c.val, by omega⟩ : ℝ) ≤
        ((SimpleGraph.cycleGraph 6).dist u v : ℝ) +
        ((SimpleGraph.cycleGraph 6).dist u ⟨c.val, by omega⟩ : ℝ) := by exact_mod_cast htri2
    rw [abs_le]; constructor <;> linarith
  · have hex : ∃ c : Fin 3,
        ((SimpleGraph.cycleGraph 6).dist u v : ℝ) ≤
          |((SimpleGraph.cycleGraph 6).dist u ⟨c.val, by omega⟩ : ℝ) -
            ((SimpleGraph.cycleGraph 6).dist v ⟨c.val, by omega⟩ : ℝ)| := by
      simp only [cycleGraph_dist_eq (m := 6) (by omega)]
      have hfin : ∃ c : Fin 3,
          cycDist u v ≤ Int.natAbs ((cycDist u ⟨c.val, by omega⟩ : ℤ) -
            (cycDist v ⟨c.val, by omega⟩ : ℤ)) := by
        fin_cases u <;> fin_cases v <;> decide
      obtain ⟨c, hc⟩ := hfin
      refine ⟨c, ?_⟩
      have hcast : ((Int.natAbs ((cycDist u ⟨c.val, by omega⟩ : ℤ) -
          (cycDist v ⟨c.val, by omega⟩ : ℤ)) : ℕ) : ℝ) =
          |(cycDist u ⟨c.val, by omega⟩ : ℝ) - (cycDist v ⟨c.val, by omega⟩ : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub,
          Int.cast_natCast, Int.cast_natCast]
      rw [← hcast]
      exact_mod_cast hc
    obtain ⟨c, hc⟩ := hex
    exact hc.trans (abs_sub_le_dist_linfSpace (f u) (f v) c)

/-- Non-degenerate `2 × 2` subdivided planar grid family witnessing connectivity, topological
planarity, and distinct outer-face distances for distinct matrices `A₁ ≠ A₂`. -/
theorem witness_planar_grid_two :
    let A₁ : Fin 2 → Fin 2 → Bool := fun r c ↦ decide (r = c)
    let A₂ : Fin 2 → Fin 2 → Bool := fun _ _ ↦ false
    (planarGridGraphOfMatrix A₁).Connected ∧
    (planarGridGraphOfMatrix A₁).IsTopologicallyPlanar ∧
    ∃ (r : Fin 2) (c : Fin 3),
      (planarGridGraphOfMatrix A₁).dist (.grid ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩)
        (.grid ⟨0, by omega⟩ c) ≠
      (planarGridGraphOfMatrix A₂).dist (.grid ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩)
        (.grid ⟨0, by omega⟩ c) := by
  let A₁ : Fin 2 → Fin 2 → Bool := fun r c ↦ decide (r = c)
  let A₂ : Fin 2 → Fin 2 → Bool := fun _ _ ↦ false
  refine ⟨planarGridGraph_connected (matrixToShort A₁),
    planarGridGraph_isTopologicallyPlanar (matrixToShort A₁), ?_⟩
  by_contra h
  have hEq : A₁ = A₂ := planarGridGraphOfMatrix_outer_dist_injective fun r c ↦ by
    by_contra hne
    exact h ⟨r, c, hne⟩
  have h00 : A₁ 0 0 = A₂ 0 0 := congrFun (congrFun hEq 0) 0
  simp [A₁, A₂] at h00

end Papers.arxiv_1907_06857
