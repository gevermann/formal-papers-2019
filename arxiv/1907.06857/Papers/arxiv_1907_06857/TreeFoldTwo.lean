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

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1907_06857.TreeFold

/-!
# Section 4 (Helper): Two-Terminal Tree Folding (`k = 2` Base Case of Lemma 4.1)

This module proves the `k = 2` base case (`lem_terminal_tree_two`) of **Lemma 4.1**
(`lem:terminalTree`) in Filtser, Gottlieb, and Krauthgamer (`arXiv:1907.06857`): given any finite
weighted tree `W` on `Fin n` and two distinct terminals `t₁ ≠ t₂`, there exist a 1-Lipschitz
function `f : Fin n → ℝ`, a finite weighted tree `W'` (with strictly positive edge weights), and a
1-Lipschitz map `g : Fin n → Fin m` collapsing `g t₁ = g t₂` such that every pair `x, y` satisfies
`|f x - f y| = d_W(x, y)` or `d_{W'}(g x, g y) = d_W(x, y)`.

The folded tree `W'` is constructed directly on a strictly increasing finite spine
`0 = r_0 < r_1 < ... < r_{m-1} = d_W(t₁, t₂) / 2` (formed by `0` and the distances `|σ(u)|` of
vertices on the `t₁`–`t₂` path from their virtual midpoint) together with the off-path vertices
`V \ P`, avoiding zero-weight dummy edges or explicit edge subdivision.
-/

namespace Papers.arxiv_1907_06857

public section

open SimpleGraph

/-! ### First hitting vertex of a walk in a finite set -/

private def firstInSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (S : Finset V) {u v : V} : G.Walk u v → V
  | .nil => u
  | .cons (u := a) _ rest => if a ∈ S then a else firstInSet S rest

private lemma firstInSet_mem_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (S : Finset V) {u v : V} (p : G.Walk u v) :
    firstInSet S p ∈ p.support := by
  induction p with
  | nil => exact SimpleGraph.Walk.start_mem_support _
  | cons hadj rest ih =>
      dsimp only [firstInSet]
      split_ifs
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ ih

private lemma firstInSet_mem_set {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (S : Finset V) {u v : V} (p : G.Walk u v) (hv : v ∈ S) :
    firstInSet S p ∈ S := by
  induction p with
  | nil => exact hv
  | cons hadj rest ih =>
      dsimp only [firstInSet]
      split_ifs with ha
      · exact ha
      · exact ih hv

private lemma firstInSet_eq_self {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (S : Finset V) {u v : V} (p : G.Walk u v) (hu : u ∈ S) :
    firstInSet S p = u := by
  cases p with
  | nil => rfl
  | cons hadj rest => simp [firstInSet, hu]

private lemma walk_support_eq_cons {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support = u :: p.support.tail := by
  cases p <;> rfl

private lemma walkLength_copy {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ}
    {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    walkLength w (p.copy hu hv) = walkLength w p := by
  subst hu; subst hv; rfl

private lemma firstInSet_takeUntil_notMem_aux {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (S : Finset V) {u v : V} (p : G.Walk u v) (hv : v ∈ S) :
    ∀ (y : V) (_ : y = firstInSet S p) (hy_mem : y ∈ p.support),
      ∀ z ∈ (p.takeUntil y hy_mem).support, z ≠ y → z ∉ S := by
  induction p with
  | nil =>
      intro y hy hy_mem z hz hne
      subst hy
      rw [SimpleGraph.Walk.takeUntil_nil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact absurd hz hne
  | @cons a b c hadj rest ih =>
      intro y hy hy_mem z hz hne
      by_cases ha : a ∈ S
      · have hya : y = a := hy.trans (by simp [firstInSet, ha])
        subst hya
        rw [SimpleGraph.Walk.takeUntil_first, SimpleGraph.Walk.support_nil,
          List.mem_singleton] at hz
        exact absurd hz hne
      · have hyr : y = firstInSet S rest := hy.trans (by simp [firstInSet, ha])
        have hay : a ≠ y := fun h ↦ ha (h ▸ hyr ▸ firstInSet_mem_set S rest hv)
        have hy_rest : y ∈ rest.support := hyr ▸ firstInSet_mem_support S rest
        have htake : (SimpleGraph.Walk.cons hadj rest).takeUntil y hy_mem =
            .cons hadj (rest.takeUntil y hy_rest) :=
          SimpleGraph.Walk.takeUntil_cons hy_rest hay hadj
        rw [htake, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz_rest
        · exact ha
        · exact ih hv y hyr hy_rest z hz_rest hne

private lemma firstInSet_takeUntil_notMem {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (S : Finset V) {u v : V} (p : G.Walk u v) (hv : v ∈ S)
    {z : V} (hz : z ∈ (p.takeUntil (firstInSet S p) (firstInSet_mem_support S p)).support)
    (hne : z ≠ firstInSet S p) :
    z ∉ S :=
  firstInSet_takeUntil_notMem_aux S p hv (firstInSet S p) rfl (firstInSet_mem_support S p) z hz hne

/-! ### Two-terminal tree folding (`lem_terminal_tree_two`) -/

/-- **Two-terminal base case (`k = 2`) of Lemma 4.1 (`lem:terminalTree`)**:
fold the unique path between `t₁ ≠ t₂` around its midpoint into a strictly positive-weight tree
`W'`, accompanied by a 1-Lipschitz coordinate `f : Fin n → ℝ` capturing all cross-midpoint
distances. -/
theorem lem_terminal_tree_two {n : ℕ} (W : WeightedGraph (Fin n)) (hT : W.graph.IsTree)
    {t₁ t₂ : Fin n} (hne : t₁ ≠ t₂) :
    ∃ (f : Fin n → ℝ) (m : ℕ) (W' : WeightedGraph (Fin m)) (_ : W'.graph.IsTree)
      (g : Fin n → Fin m),
      (∀ x y : Fin n, |f x - f y| ≤ vertexDist W.graph W.weight x y) ∧
      (∀ x y : Fin n, vertexDist W'.graph W'.weight (g x) (g y) ≤
        vertexDist W.graph W.weight x y) ∧
      (∀ x y : Fin n, |f x - f y| = vertexDist W.graph W.weight x y ∨
        vertexDist W'.graph W'.weight (g x) (g y) = vertexDist W.graph W.weight x y) ∧
      g t₁ = g t₂ := by
  classical
  let d : Fin n → Fin n → ℝ := vertexDist W.graph W.weight
  let P : W.graph.Walk t₁ t₂ := treePath hT t₁ t₂
  let P_set : Finset (Fin n) := P.support.toFinset
  have ht₁P : t₁ ∈ P_set := List.mem_toFinset.mpr P.start_mem_support
  have ht₂P : t₂ ∈ P_set := List.mem_toFinset.mpr P.end_mem_support
  have hL_pos : 0 < d t₁ t₂ :=
    vertexDist_pos_of_ne (fun _ _ h ↦ W.weight_pos h) (W.connected t₁ t₂) hne
  -- Subpaths between vertices of `P_set` stay inside `P_set`.
  have hP_convex : ∀ u ∈ P_set, ∀ w ∈ P_set,
      ∀ z ∈ (treePath hT u w).support, z ∈ P_set := by
    intro u hu w hw z hz
    have hu' : u ∈ P.support := List.mem_toFinset.mp hu
    have hw' : w ∈ P.support := List.mem_toFinset.mp hw
    let q : W.graph.Walk u w := (P.takeUntil u hu').reverse.append (P.takeUntil w hw')
    have hpath_eq : treePath hT u w = q.bypass := (treePath_unique hT q.bypass_isPath).symm
    have hz_q : z ∈ q.support := by
      rw [hpath_eq] at hz
      exact SimpleGraph.Walk.support_bypass_subset_support q hz
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hz_q
    rw [List.mem_toFinset]
    rcases hz_q with h1 | h2
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
      exact P.support_takeUntil_subset_support hu' h1
    · exact P.support_takeUntil_subset_support hw' (List.mem_of_mem_tail h2)
  -- Distances along `P_set` satisfy `d u w = |d t₁ u - d t₁ w|`.
  have hP_dist : ∀ u ∈ P_set, ∀ w ∈ P_set, d u w = |d t₁ u - d t₁ w| := by
    intro u hu w hw
    have hu' : u ∈ P.support := List.mem_toFinset.mp hu
    have hw' : w ∈ P.support := List.mem_toFinset.mp hw
    have hP_split : P = (P.takeUntil w hw').append (P.dropUntil w hw') :=
      (SimpleGraph.Walk.take_spec P hw').symm
    have hu_or : u ∈ (P.takeUntil w hw').support ∨ u ∈ (P.dropUntil w hw').support := by
      have h1 : u ∈ ((P.takeUntil w hw').append (P.dropUntil w hw')).support := hP_split ▸ hu'
      rw [SimpleGraph.Walk.support_append, List.mem_append] at h1
      exact h1.imp id List.mem_of_mem_tail
    have hnn : 0 ≤ d u w := vertexDist_nonneg (fun _ _ h ↦ W.weight_nonneg h) u w
    rcases hu_or with h1 | h2
    · have htake : P.takeUntil w hw' = treePath hT t₁ w :=
        treePath_unique hT ((treePath_isPath hT t₁ t₂).takeUntil hw')
      have hadd := vertexDist_eq_add_of_mem_support W hT (htake ▸ h1)
      have hdiff : d t₁ u - d t₁ w = -d u w := by dsimp only [d]; linarith
      rw [hdiff, abs_neg, abs_of_nonneg hnn]
    · have hdrop : P.dropUntil w hw' = treePath hT w t₂ :=
        treePath_unique hT ((treePath_isPath hT t₁ t₂).dropUntil hw')
      have hadd1 := vertexDist_eq_add_of_mem_support W hT (hdrop ▸ h2)
      have hadd_u := vertexDist_eq_add_of_mem_support W hT hu'
      have hadd_w := vertexDist_eq_add_of_mem_support W hT hw'
      have hcomm : d w u = d u w := vertexDist_comm w u
      have hdiff : d t₁ u - d t₁ w = d u w := by dsimp only [d] at *; linarith
      rw [hdiff, abs_of_nonneg hnn]
  -- Projection `proj v ∈ P_set`: first vertex of `treePath hT v t₁` lying in `P_set`.
  let proj (v : Fin n) : Fin n := firstInSet P_set (treePath hT v t₁)
  have hproj_mem : ∀ v, proj v ∈ P_set := fun v ↦
    firstInSet_mem_set P_set (treePath hT v t₁) ht₁P
  have hproj_self : ∀ u ∈ P_set, proj u = u := fun u hu ↦
    firstInSet_eq_self P_set (treePath hT u t₁) hu
  have hproj_off : ∀ v z, z ∈ (treePath hT v (proj v)).support → z ≠ proj v → z ∉ P_set := by
    intro v z hz hne_z
    have htake : (treePath hT v t₁).takeUntil (proj v) (firstInSet_mem_support P_set _) =
        treePath hT v (proj v) :=
      treePath_unique hT ((treePath_isPath hT v t₁).takeUntil _)
    exact firstInSet_takeUntil_notMem P_set (treePath hT v t₁) ht₁P (htake ▸ hz) hne_z
  -- Distance from any `v` to any `w ∈ P_set` splits through `proj v`.
  have hdist_to_P : ∀ v, ∀ w ∈ P_set, d v w = d v (proj v) + d (proj v) w := by
    intro v w hw
    let p₁ := treePath hT v (proj v)
    let p₂ := treePath hT (proj v) w
    have hpath : (p₁.append p₂).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      refine List.nodup_append.mpr ⟨(treePath_isPath hT v (proj v)).support_nodup,
        (treePath_isPath hT (proj v) w).support_nodup.tail, fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_⟩
      subst hEq
      have hz_p2 : z₁ ∈ p₂.support := List.mem_of_mem_tail hz₂
      have hne_z : z₁ ≠ proj v := by
        intro hEq
        have hnod := (treePath_isPath hT (proj v) w).support_nodup
        rw [walk_support_eq_cons p₂, List.nodup_cons] at hnod
        exact hnod.1 (hEq ▸ hz₂)
      exact hproj_off v z₁ hz₁ hne_z (hP_convex (proj v) (hproj_mem v) w hw z₁ hz_p2)
    have hmem : proj v ∈ (treePath hT v w).support := by
      rw [← treePath_unique hT hpath, SimpleGraph.Walk.support_append]
      exact List.mem_append_left _ p₁.end_mem_support
    exact vertexDist_eq_add_of_mem_support W hT hmem
  -- Every vertex `z` along `treePath hT v (proj v)` has `proj z = proj v`.
  have hproj_along : ∀ v z, z ∈ (treePath hT v (proj v)).support → proj z = proj v := by
    intro v z hz
    rcases eq_or_ne z (proj v) with rfl | hne_z
    · exact hproj_self _ (hproj_mem v)
    · have hz_path : treePath hT z (proj v) = (treePath hT v (proj v)).dropUntil z hz :=
        (treePath_unique hT ((treePath_isPath hT v (proj v)).dropUntil hz)).symm
      have hz_off : ∀ a ∈ (treePath hT z (proj v)).support, a ≠ proj v → a ∉ P_set := by
        intro a ha hna
        rw [hz_path] at ha
        exact hproj_off v a ((treePath hT v (proj v)).support_dropUntil_subset_support hz ha) hna
      let p₁ := treePath hT z (proj v)
      let p₂ := treePath hT (proj v) t₁
      have hpath : (p₁.append p₂).IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
        refine List.nodup_append.mpr ⟨(treePath_isPath hT z (proj v)).support_nodup,
          (treePath_isPath hT (proj v) t₁).support_nodup.tail, fun a₁ ha₁ a₂ ha₂ hEq ↦ ?_⟩
        subst hEq
        have ha_p2 : a₁ ∈ p₂.support := List.mem_of_mem_tail ha₂
        have hna : a₁ ≠ proj v := by
          intro hEq
          have hnod := (treePath_isPath hT (proj v) t₁).support_nodup
          rw [walk_support_eq_cons p₂, List.nodup_cons] at hnod
          exact hnod.1 (hEq ▸ ha₂)
        exact hz_off a₁ ha₁ hna (hP_convex (proj v) (hproj_mem v) t₁ ht₁P a₁ ha_p2)
      have heq_zt1 : treePath hT z t₁ = p₁.append p₂ := (treePath_unique hT hpath).symm
      have hfirst_append : ∀ {u p0 : Fin n} (q : W.graph.Walk u p0) (r : W.graph.Walk p0 t₁),
          p0 ∈ P_set → (∀ a ∈ q.support, a ≠ p0 → a ∉ P_set) →
          firstInSet P_set (q.append r) = p0 := by
        intro u p0 q r hp0 hq
        induction q with
        | nil => exact firstInSet_eq_self P_set r hp0
        | @cons a b d hadj rest ih =>
            by_cases hap : a = d
            · subst hap; exact firstInSet_eq_self P_set _ hp0
            · have ha_n : a ∉ P_set := hq a (List.mem_cons_self ..) hap
              simp only [SimpleGraph.Walk.cons_append, firstInSet, ha_n, ↓reduceIte]
              exact ih r hp0 fun c hc hnc ↦ hq c (List.mem_cons_of_mem _ hc) hnc
      dsimp only [proj]
      rw [heq_zt1]
      exact hfirst_append p₁ p₂ (hproj_mem v) hz_off
  -- Distance decomposition when `proj x ≠ proj y`.
  have hdist_diff_proj : ∀ x y : Fin n, proj x ≠ proj y →
      d x y = d x (proj x) + d (proj x) (proj y) + d (proj y) y := by
    intro x y hne_p
    let p₁ := treePath hT x (proj x)
    let p₂ := treePath hT (proj x) (proj y)
    let p₃ := treePath hT (proj y) y
    have hp₁₂ : (p₁.append p₂).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      refine List.nodup_append.mpr ⟨(treePath_isPath hT x (proj x)).support_nodup,
        (treePath_isPath hT (proj x) (proj y)).support_nodup.tail, fun a₁ ha₁ a₂ ha₂ hEq ↦ ?_⟩
      subst hEq
      have ha_p2 : a₁ ∈ p₂.support := List.mem_of_mem_tail ha₂
      have hna : a₁ ≠ proj x := by
        intro hEq
        have hnod := (treePath_isPath hT (proj x) (proj y)).support_nodup
        rw [walk_support_eq_cons p₂, List.nodup_cons] at hnod
        exact hnod.1 (hEq ▸ ha₂)
      exact hproj_off x a₁ ha₁ hna
        (hP_convex (proj x) (hproj_mem x) (proj y) (hproj_mem y) a₁ ha_p2)
    have hp₁₂₃ : ((p₁.append p₂).append p₃).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      refine List.nodup_append.mpr ⟨hp₁₂.support_nodup,
        (treePath_isPath hT (proj y) y).support_nodup.tail, fun a₁ ha₁ a₂ ha₂ hEq ↦ ?_⟩
      subst hEq
      have ha_p3 : a₁ ∈ p₃.support := List.mem_of_mem_tail ha₂
      have ha_yp : a₁ ∈ (treePath hT y (proj y)).support := by
        rwa [← treePath_reverse hT (proj y) y, SimpleGraph.Walk.support_reverse, List.mem_reverse]
      have hna_y : a₁ ≠ proj y := by
        intro hEq
        have hnod := (treePath_isPath hT (proj y) y).support_nodup
        rw [walk_support_eq_cons p₃, List.nodup_cons] at hnod
        exact hnod.1 (hEq ▸ ha₂)
      have ha_notP : a₁ ∉ P_set := hproj_off y a₁ ha_yp hna_y
      rw [SimpleGraph.Walk.support_append, List.mem_append] at ha₁
      rcases ha₁ with h1 | h2
      · have hp1 := hproj_along x a₁ h1
        have hp2 := hproj_along y a₁ ha_yp
        exact hne_p (hp1.symm.trans hp2)
      · exact ha_notP (hP_convex (proj x) (hproj_mem x) (proj y) (hproj_mem y) a₁
          (List.mem_of_mem_tail h2))
    dsimp only [d]
    rw [vertexDist_eq_walkLength_treePath W hT x y, ← treePath_unique hT hp₁₂₃,
      walkLength_append, walkLength_append,
      ← vertexDist_eq_walkLength_treePath W hT x (proj x),
      ← vertexDist_eq_walkLength_treePath W hT (proj x) (proj y),
      ← vertexDist_eq_walkLength_treePath W hT (proj y) y]
  -- Signed coordinate `σ v = (d t₂ v - d t₁ v) / 2` and 1-Lipschitz function `f : Fin n → ℝ`.
  let σ (v : Fin n) : ℝ := (d t₂ v - d t₁ v) / 2
  have hσ_proj : ∀ v, σ v = σ (proj v) := fun v ↦ by
    dsimp only [σ]
    have h1 := hdist_to_P v t₁ ht₁P
    have h2 := hdist_to_P v t₂ ht₂P
    have hc1 : d t₁ v = d v t₁ := vertexDist_comm t₁ v
    have hc2 : d t₂ v = d v t₂ := vertexDist_comm t₂ v
    have hc3 : d t₁ (proj v) = d (proj v) t₁ := vertexDist_comm t₁ (proj v)
    have hc4 : d t₂ (proj v) = d (proj v) t₂ := vertexDist_comm t₂ (proj v)
    linarith
  have hσ_P_eq : ∀ u ∈ P_set, σ u = d t₁ t₂ / 2 - d t₁ u := fun u hu ↦ by
    have hadd := vertexDist_eq_add_of_mem_support W hT (List.mem_toFinset.mp hu)
    have hc : d t₂ u = d u t₂ := vertexDist_comm t₂ u
    dsimp only [σ, d] at *
    linarith
  have hσ_P_dist : ∀ u ∈ P_set, ∀ w ∈ P_set, |σ u - σ w| = d u w := fun u hu w hw ↦ by
    rw [hσ_P_eq u hu, hσ_P_eq w hw, show d t₁ t₂ / 2 - d t₁ u - (d t₁ t₂ / 2 - d t₁ w) =
      -(d t₁ u - d t₁ w) by ring, abs_neg, ← hP_dist u hu w hw]
  have hσ_lip : ∀ x y : Fin n, |σ x - σ y| ≤ d x y := fun x y ↦ by
    have h1 : |d t₂ x - d t₂ y| ≤ d x y := by
      rw [abs_le]
      have ht1 := vertexDist_triangle (fun _ _ h ↦ W.weight_nonneg h)
        (W.connected t₂ y) (W.connected y x)
      have ht2 := vertexDist_triangle (fun _ _ h ↦ W.weight_nonneg h)
        (W.connected t₂ x) (W.connected x y)
      have hc : d y x = d x y := vertexDist_comm y x
      dsimp only [d] at *; constructor <;> linarith
    have h2 : |d t₁ x - d t₁ y| ≤ d x y := by
      rw [abs_le]
      have ht1 := vertexDist_triangle (fun _ _ h ↦ W.weight_nonneg h)
        (W.connected t₁ y) (W.connected y x)
      have ht2 := vertexDist_triangle (fun _ _ h ↦ W.weight_nonneg h)
        (W.connected t₁ x) (W.connected x y)
      have hc : d y x = d x y := vertexDist_comm y x
      dsimp only [d] at *; constructor <;> linarith
    have hrew : σ x - σ y = ((d t₂ x - d t₂ y) - (d t₁ x - d t₁ y)) / 2 := by dsimp only [σ]; ring
    rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_sub (d t₂ x - d t₂ y) (d t₁ x - d t₁ y)
    linarith
  let f (v : Fin n) : ℝ :=
    if 0 ≤ σ v then d t₂ v - d t₁ t₂ / 2 else d t₁ t₂ / 2 - d t₁ v
  have hf_cross : ∀ x y : Fin n, 0 ≤ σ x → σ y < 0 → f x - f y = d x y := by
    intro x y hx hy
    have hnot : ¬ (0 ≤ σ y) := not_le.mpr hy
    simp only [f, hx, hnot, ↓reduceIte]
    have hne_p : proj x ≠ proj y := fun h ↦ by
      have : σ x = σ y := by rw [hσ_proj x, hσ_proj y, h]
      linarith
    have hsplit := hdist_diff_proj x y hne_p
    have hx_p : 0 ≤ σ (proj x) := by rwa [← hσ_proj x]
    have hy_p : σ (proj y) < 0 := by rwa [← hσ_proj y]
    have hdp : d (proj x) (proj y) = σ (proj x) - σ (proj y) := by
      rw [← hσ_P_dist (proj x) (hproj_mem x) (proj y) (hproj_mem y), abs_of_pos (by linarith)]
    have hdx2 := hdist_to_P x t₂ ht₂P
    have hdy1 := hdist_to_P y t₁ ht₁P
    have hc_x2 : d t₂ x = d x t₂ := vertexDist_comm t₂ x
    have hc_y1 : d t₁ y = d y t₁ := vertexDist_comm t₁ y
    have hc_p1 : d t₁ (proj y) = d (proj y) t₁ := vertexDist_comm t₁ (proj y)
    have hc_p2 : d t₂ (proj x) = d (proj x) t₂ := vertexDist_comm t₂ (proj x)
    have hc_yp : d (proj y) y = d y (proj y) := vertexDist_comm (proj y) y
    have hpx_add := vertexDist_eq_add_of_mem_support W hT (List.mem_toFinset.mp (hproj_mem x))
    have hpy_add := vertexDist_eq_add_of_mem_support W hT (List.mem_toFinset.mp (hproj_mem y))
    have hσx := hσ_P_eq (proj x) (hproj_mem x)
    have hσy := hσ_P_eq (proj y) (hproj_mem y)
    dsimp only [d] at *
    linarith
  have hf_lip : ∀ x y : Fin n, |f x - f y| ≤ d x y := by
    intro x y
    have hnn : 0 ≤ d x y := vertexDist_nonneg (fun _ _ h ↦ W.weight_nonneg h) x y
    by_cases hx : 0 ≤ σ x <;> by_cases hy : 0 ≤ σ y
    · simp only [f, hx, hy, ↓reduceIte]
      have hrew : d t₂ x - d t₁ t₂ / 2 - (d t₂ y - d t₁ t₂ / 2) = d t₂ x - d t₂ y := by ring
      rw [hrew, abs_le]
      have ht1 := vertexDist_triangle (fun _ _ h ↦ W.weight_nonneg h)
        (W.connected t₂ y) (W.connected y x)
      have ht2 := vertexDist_triangle (fun _ _ h ↦ W.weight_nonneg h)
        (W.connected t₂ x) (W.connected x y)
      have hc : d y x = d x y := vertexDist_comm y x
      dsimp only [d] at *; constructor <;> linarith
    · rw [hf_cross x y hx (lt_of_not_ge hy), abs_of_nonneg hnn]
    · rw [abs_sub_comm, hf_cross y x hy (lt_of_not_ge hx)]
      dsimp only [d] at hnn ⊢
      rw [vertexDist_comm y x, abs_of_nonneg hnn]
    · simp only [f, hx, hy, ↓reduceIte]
      have hrew : d t₁ t₂ / 2 - d t₁ x - (d t₁ t₂ / 2 - d t₁ y) = d t₁ y - d t₁ x := by ring
      rw [hrew, abs_le]
      have ht1 := vertexDist_triangle (fun _ _ h ↦ W.weight_nonneg h)
        (W.connected t₁ y) (W.connected y x)
      have ht2 := vertexDist_triangle (fun _ _ h ↦ W.weight_nonneg h)
        (W.connected t₁ x) (W.connected x y)
      have hc : d y x = d x y := vertexDist_comm y x
      dsimp only [d] at *; constructor <;> linarith
  -- Construct the strictly increasing spine `r : Fin m_sp → ℝ` from `insert 0 (P_set.image |σ ·|)`.
  let R_vals : Finset ℝ := insert 0 (P_set.image fun u ↦ |σ u|)
  let r_list : List ℝ := R_vals.sort (· ≤ ·)
  let m_sp : ℕ := r_list.length
  have hm_sp_eq : m_sp = R_vals.card := R_vals.length_sort (· ≤ ·)
  have h0_mem : (0 : ℝ) ∈ R_vals := Finset.mem_insert_self 0 _
  have hhalf_mem : d t₁ t₂ / 2 ∈ R_vals := by
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t₁, ht₁P, ?_⟩)
    rw [hσ_P_eq t₁ ht₁P]
    dsimp only [d]
    rw [vertexDist_self (fun _ _ h ↦ W.weight_nonneg h), sub_zero, abs_of_pos (by linarith)]
  have hm_sp_ge2 : 2 ≤ m_sp := by
    rw [hm_sp_eq]
    have hsub : ({0, d t₁ t₂ / 2} : Finset ℝ) ⊆ R_vals := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact h0_mem
      · rw [Finset.mem_singleton.mp hx2]; exact hhalf_mem
    have hcard2 : ({0, d t₁ t₂ / 2} : Finset ℝ).card = 2 := by
      rw [Finset.card_pair (by linarith : (0 : ℝ) ≠ d t₁ t₂ / 2)]
    exact hcard2 ▸ Finset.card_le_card hsub
  let r : Fin m_sp → ℝ := fun i ↦ r_list.get i
  have hr_strict : StrictMono r := by
    intro i j hij
    have hsort := R_vals.pairwise_sort (· ≤ ·)
    have hnod := R_vals.sort_nodup (· ≤ ·)
    have hle : r i ≤ r j := List.pairwise_iff_get.mp hsort i j hij
    have hne_r : r i ≠ r j := fun h ↦
      hij.ne ((List.nodup_iff_injective_get.mp hnod) h)
    exact lt_of_le_of_ne hle hne_r
  have hr_mem : ∀ i : Fin m_sp, r i ∈ R_vals := fun i ↦
    (R_vals.mem_sort (· ≤ ·)).mp (List.get_mem r_list i)
  have hex_idx : ∀ val ∈ R_vals, ∃ i : Fin m_sp, r i = val := fun val hval ↦ by
    have hmem : val ∈ r_list := (R_vals.mem_sort (· ≤ ·)).mpr hval
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    exact ⟨i, hi⟩
  let idx (val : ℝ) : Fin m_sp :=
    if h : val ∈ R_vals then (hex_idx val h).choose else ⟨0, by omega⟩
  have hr_idx : ∀ val (hval : val ∈ R_vals), r (idx val) = val := fun val hval ↦ by
    simp only [idx, hval, ↓reduceDIte]
    exact (hex_idx val hval).choose_spec
  have hidx_inj_on : ∀ u ∈ P_set, ∀ w ∈ P_set, idx |σ u| = idx |σ w| → |σ u| = |σ w| := by
    intro u hu w hw heq
    have huR : |σ u| ∈ R_vals := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)
    have hwR : |σ w| ∈ R_vals := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw)
    rw [← hr_idx |σ u| huR, ← hr_idx |σ w| hwR, heq]
  -- Off-path vertex `a ∉ P_set` has at most one neighbor in `P_set`.
  have hunique_P_adj : ∀ a : Fin n, a ∉ P_set → ∀ u₁ ∈ P_set, ∀ u₂ ∈ P_set,
      W.graph.Adj a u₁ → W.graph.Adj a u₂ → u₁ = u₂ := by
    intro a ha u₁ hu₁ u₂ hu₂ h₁ h₂
    by_contra hne_u
    let q : W.graph.Walk u₁ u₂ := .cons h₁.symm (.cons h₂ .nil)
    have hq_path : q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      simp [q, h₁.ne.symm, h₂.ne, hne_u]
    have ha_supp : a ∈ (treePath hT u₁ u₂).support := by
      rw [← treePath_unique hT hq_path]
      simp [q]
    exact ha (hP_convex u₁ hu₁ u₂ hu₂ a ha_supp)
  -- Define the folded tree `W_fold` on `V_new := Fin m_sp ⊕ {v : Fin n // v ∉ P_set}`.
  let V_new := Fin m_sp ⊕ {v : Fin n // v ∉ P_set}
  let g0 (v : Fin n) : V_new :=
    if hv : v ∈ P_set then .inl (idx |σ v|) else .inr ⟨v, hv⟩
  let adjF : V_new → V_new → Prop := fun a b ↦
    match a, b with
    | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | .inr x, .inr y => W.graph.Adj x.1 y.1
    | .inl i, .inr y => ∃ u ∈ P_set, W.graph.Adj u y.1 ∧ idx |σ u| = i
    | .inr x, .inl j => ∃ u ∈ P_set, W.graph.Adj x.1 u ∧ idx |σ u| = j
  let G_fold : SimpleGraph V_new :=
    { Adj := adjF
      symm := ⟨by
        intro a b h
        cases a <;> cases b <;> dsimp only [adjF] at h ⊢
        · exact h.symm
        · rcases h with ⟨u, hu, hadj, hi⟩; exact ⟨u, hu, hadj.symm, hi⟩
        · rcases h with ⟨u, hu, hadj, hi⟩; exact ⟨u, hu, hadj.symm, hi⟩
        · exact h.symm⟩
      loopless := ⟨by
        intro a h
        cases a <;> dsimp only [adjF] at h
        · omega
        · exact W.graph.loopless.irrefl _ h⟩ }
  let wF_raw (a b : V_new) : ℝ :=
    match a, b with
    | .inl i, .inl j => |r i - r j|
    | .inr x, .inr y => W.weight s(x.1, y.1)
    | .inl i, .inr y =>
        if h : ∃ u ∈ P_set, W.graph.Adj u y.1 ∧ idx |σ u| = i then W.weight s(h.choose, y.1) else 1
    | .inr x, .inl j =>
        if h : ∃ u ∈ P_set, W.graph.Adj x.1 u ∧ idx |σ u| = j then W.weight s(x.1, h.choose) else 1
  have hwF_symm : ∀ a b, wF_raw a b = wF_raw b a := by
    intro a b
    cases a <;> cases b <;> dsimp only [wF_raw]
    · exact abs_sub_comm _ _
    · rename_i i y
      by_cases h1 : ∃ u ∈ P_set, W.graph.Adj u y.1 ∧ idx |σ u| = i
      · have h2 : ∃ u ∈ P_set, W.graph.Adj y.1 u ∧ idx |σ u| = i := by
          rcases h1 with ⟨u, hu, hadj, hi⟩; exact ⟨u, hu, hadj.symm, hi⟩
        simp only [h1, h2, ↓reduceDIte]
        have heq : h1.choose = h2.choose :=
          hunique_P_adj y.1 y.2 h1.choose h1.choose_spec.1 h2.choose h2.choose_spec.1
            h1.choose_spec.2.1.symm h2.choose_spec.2.1
        rw [heq, Sym2.eq_swap]
      · have h2 : ¬ ∃ u ∈ P_set, W.graph.Adj y.1 u ∧ idx |σ u| = i := fun ⟨u, hu, hadj, hi⟩ ↦
          h1 ⟨u, hu, hadj.symm, hi⟩
        simp only [h1, h2, ↓reduceDIte]
    · rename_i x j
      by_cases h1 : ∃ u ∈ P_set, W.graph.Adj x.1 u ∧ idx |σ u| = j
      · have h2 : ∃ u ∈ P_set, W.graph.Adj u x.1 ∧ idx |σ u| = j := by
          rcases h1 with ⟨u, hu, hadj, hi⟩; exact ⟨u, hu, hadj.symm, hi⟩
        simp only [h1, h2, ↓reduceDIte]
        have heq : h1.choose = h2.choose :=
          hunique_P_adj x.1 x.2 h1.choose h1.choose_spec.1 h2.choose h2.choose_spec.1
            h1.choose_spec.2.1 h2.choose_spec.2.1.symm
        rw [heq, Sym2.eq_swap]
      · have h2 : ¬ ∃ u ∈ P_set, W.graph.Adj u x.1 ∧ idx |σ u| = j := fun ⟨u, hu, hadj, hi⟩ ↦
          h1 ⟨u, hu, hadj.symm, hi⟩
        simp only [h1, h2, ↓reduceDIte]
    · rw [Sym2.eq_swap]
  let wF : Sym2 V_new → ℝ := Sym2.lift ⟨wF_raw, hwF_symm⟩
  have hwF_pos : ∀ ⦃a b : V_new⦄, G_fold.Adj a b → 0 < wF s(a, b) := by
    intro a b h
    change 0 < wF_raw a b
    cases a <;> cases b <;> dsimp only [G_fold, adjF, wF_raw] at h ⊢
    · rename_i i j
      rcases h with h1 | h2
      · have hlt : r i < r j := hr_strict (show i < j by omega)
        rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
      · have hlt : r j < r i := hr_strict (show j < i by omega)
        rw [abs_of_pos (by linarith)]; linarith
    · simp only [h, ↓reduceDIte]; exact W.weight_pos h.choose_spec.2.1
    · simp only [h, ↓reduceDIte]; exact W.weight_pos h.choose_spec.2.1
    · exact W.weight_pos h
  -- Helper: weight of cross edge `g0 x ~ g0 u` equals `W.weight s(x, u)`.
  have hwF_cross : ∀ {x u : Fin n} (hx : x ∉ P_set) (hu : u ∈ P_set) (hadj : W.graph.Adj x u),
      wF s(Sum.inr ⟨x, hx⟩, Sum.inl (idx |σ u|)) = W.weight s(x, u) := by
    intro x u hx hu hadj
    change wF_raw (.inr ⟨x, hx⟩) (.inl (idx |σ u|)) = W.weight s(x, u)
    have hex : ∃ u' ∈ P_set, W.graph.Adj x u' ∧ idx |σ u'| = idx |σ u| := ⟨u, hu, hadj, rfl⟩
    simp only [wF_raw, hex, ↓reduceDIte]
    have heq : hex.choose = u :=
      hunique_P_adj x hx hex.choose hex.choose_spec.1 u hu hex.choose_spec.2.1 hadj
    rw [heq]
  -- Helper: monotone spine path between `.inl i` and `.inl j` with exact length `|r i - r j|`.
  have hspine_walk : ∀ (i j : Fin m_sp), ∃ q : G_fold.Walk (.inl i) (.inl j),
      q.IsPath ∧ (∀ z ∈ q.support, ∃ k : Fin m_sp, z = .inl k) ∧
      walkLength wF q = |r i - r j| := by
    have hup : ∀ (d_idx : ℕ) (i j : Fin m_sp), j.val = i.val + d_idx →
        ∃ q : G_fold.Walk (.inl i) (.inl j),
          q.IsPath ∧ (∀ z ∈ q.support, ∃ k : Fin m_sp, z = .inl k ∧ i.val ≤ k.val) ∧
          walkLength wF q = r j - r i := by
      intro d_idx
      induction d_idx with
      | zero =>
          intro i j hij
          have heq : i = j := Fin.ext (by omega)
          subst heq
          refine ⟨.nil, SimpleGraph.Walk.IsPath.nil, fun z hz ↦ ?_, by simp [walkLength_nil]⟩
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          exact ⟨i, hz, le_rfl⟩
      | succ d_idx ih =>
          intro i j hij
          let i1 : Fin m_sp := ⟨i.val + 1, by omega⟩
          have hadj : G_fold.Adj (.inl i) (.inl i1) := Or.inl rfl
          obtain ⟨q, hqp, hq_supp, hq_len⟩ := ih i1 j (by dsimp only [i1]; omega)
          refine ⟨.cons hadj q, hqp.cons (fun hmem ↦ ?_), ?_, ?_⟩
          · obtain ⟨k, hk, hge⟩ := hq_supp _ hmem
            have hk_eq : k = i := Sum.inl.inj hk.symm
            dsimp only [i1] at hge
            omega
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact ⟨i, rfl, le_rfl⟩
            · obtain ⟨k, hk, hge⟩ := hq_supp z hz'
              exact ⟨k, hk, by dsimp only [i1] at hge; omega⟩
          · rw [walkLength_cons, hq_len]
            have hlt : r i < r i1 := hr_strict (show i < i1 from Nat.lt_succ_self i.val)
            have hw1 : wF s(.inl i, .inl i1) = r i1 - r i := by
              change |r i - r i1| = r i1 - r i
              rw [abs_sub_comm, abs_of_pos (by linarith)]
            linarith
    intro i j
    rcases le_or_gt i.val j.val with hle | hgt
    · obtain ⟨q, hqp, hqs, hql⟩ := hup (j.val - i.val) i j (by omega)
      refine ⟨q, hqp, fun z hz ↦ let ⟨k, hk, _⟩ := hqs z hz; ⟨k, hk⟩, ?_⟩
      have hle_r : r i ≤ r j := hr_strict.monotone (show i ≤ j from hle)
      rw [hql, abs_sub_comm, abs_of_nonneg (by linarith)]
    · obtain ⟨q, hqp, hqs, hql⟩ := hup (i.val - j.val) j i (by omega)
      refine ⟨q.reverse, hqp.reverse, fun z hz ↦ ?_, ?_⟩
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
        obtain ⟨k, hk, _⟩ := hqs z hz
        exact ⟨k, hk⟩
      · have hle_r : r j ≤ r i := hr_strict.monotone (show j ≤ i from hgt.le)
        rw [walkLength_reverse, hql, abs_of_nonneg (by linarith)]
  -- Lift any walk `q : W.graph.Walk x y` whose vertices outside `{y}` are `∉ P_set` (with
  -- `y ∈ P_set` or `y ∉ P_set`) into a path in `G_fold` with identical `walkLength`.
  have hlift_off : ∀ {x y : Fin n} (q : W.graph.Walk x y), q.IsPath →
      (∀ z ∈ q.support, z ∈ P_set → z = y) →
      ∃ q' : G_fold.Walk (g0 x) (g0 y), q'.IsPath ∧
        walkLength wF q' = walkLength W.weight q ∧
        (∀ z ∈ q'.support, z ≠ g0 y → ∃ a : {v : Fin n // v ∉ P_set}, z = .inr a ∧
          a.1 ∈ q.support) := by
    intro x y q
    induction q with
    | nil =>
        intro _ _
        refine ⟨.nil, SimpleGraph.Walk.IsPath.nil, by simp [walkLength_nil], fun z hz hne_z ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        exact absurd hz hne_z
    | @cons a b c hadj rest ih =>
        intro hqp hsupp
        have ha_ne_c : a ≠ c := by
          rintro rfl
          have hnod := hqp.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod
          exact hnod.1 rest.end_mem_support
        have ha_notP : a ∉ P_set := fun haP ↦ ha_ne_c (hsupp a (List.mem_cons_self ..) haP)
        have hga : g0 a = .inr ⟨a, ha_notP⟩ := by simp [g0, ha_notP]
        have hrest_supp : ∀ z ∈ rest.support, z ∈ P_set → z = c := fun z hz hzP ↦
          hsupp z (List.mem_cons_of_mem _ hz) hzP
        obtain ⟨q', hq'p, hq'len, hq'supp⟩ := ih hqp.of_cons hrest_supp
        have ha_not_rest : a ∉ rest.support := by
          have hnod := hqp.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod
          exact hnod.1
        have hadjF : G_fold.Adj (g0 a) (g0 b) ∧ wF s(g0 a, g0 b) = W.weight s(a, b) := by
          rw [hga]
          by_cases hbP : b ∈ P_set
          · have hgb : g0 b = .inl (idx |σ b|) := by simp [g0, hbP]
            rw [hgb]
            exact ⟨⟨b, hbP, hadj, rfl⟩, hwF_cross ha_notP hbP hadj⟩
          · have hgb : g0 b = .inr ⟨b, hbP⟩ := by simp [g0, hbP]
            rw [hgb]
            exact ⟨hadj, rfl⟩
        have hga_not_q' : g0 a ∉ q'.support := by
          intro hmem
          by_cases hgy : g0 a = g0 c
          · rw [hga] at hgy
            by_cases hcP : c ∈ P_set
            · simp [g0, hcP] at hgy
            · simp only [g0, hcP, ↓reduceDIte] at hgy
              exact ha_ne_c (congrArg Subtype.val (Sum.inr.inj hgy))
          · obtain ⟨u, hu, hu_supp⟩ := hq'supp (g0 a) hmem hgy
            rw [hga] at hu
            have : u.1 = a := congrArg Subtype.val (Sum.inr.inj hu.symm)
            exact ha_not_rest (this ▸ hu_supp)
        refine ⟨.cons hadjF.1 q', hq'p.cons hga_not_q', ?_, ?_⟩
        · rw [walkLength_cons, walkLength_cons, hadjF.2, hq'len]
        · intro z hz hne_z
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact ⟨⟨a, ha_notP⟩, hga, List.mem_cons_self ..⟩
          · obtain ⟨u, hu, hu_supp⟩ := hq'supp z hz' hne_z
            exact ⟨u, hu, List.mem_cons_of_mem _ hu_supp⟩
  -- Prove `G_fold.Connected`.
  have hconnF : G_fold.Connected := by
    have : Nonempty V_new := ⟨.inl ⟨0, by omega⟩⟩
    have hto0 : ∀ v : V_new, G_fold.Reachable v (.inl ⟨0, by omega⟩) := by
      intro v
      cases v with
      | inl i =>
          obtain ⟨q, _, _, _⟩ := hspine_walk i ⟨0, by omega⟩
          exact ⟨q⟩
      | inr x =>
          obtain ⟨q₁, _, _, _⟩ := hlift_off (treePath hT x.1 (proj x.1))
            (treePath_isPath hT x.1 (proj x.1))
            (fun z hz hzP ↦ by
              by_contra hne_z; exact hproj_off x.1 z hz hne_z hzP)
          have hgx : g0 x.1 = .inr x := by simp [g0, x.2]
          have hgp : g0 (proj x.1) = .inl (idx |σ (proj x.1)|) := by simp [g0, hproj_mem x.1]
          rw [hgx, hgp] at q₁
          obtain ⟨q₂, _, _, _⟩ := hspine_walk (idx |σ (proj x.1)|) ⟨0, by omega⟩
          exact ⟨q₁.append q₂⟩
    exact SimpleGraph.Connected.mk fun u v ↦ (hto0 u).trans (hto0 v).symm
  -- Prove `G_fold.IsTree` via `isTree_iff_connected_and_card`.
  have hTF : G_fold.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconnF, ?_⟩
    let offEdges := {e : W.graph.edgeSet // ¬ (∀ v ∈ e.1, v ∈ P_set)}
    let fEdge : Fin (m_sp - 1) ⊕ offEdges → G_fold.edgeSet := fun s ↦
      match s with
      | .inl k => ⟨s(.inl ⟨k.val, by omega⟩, .inl ⟨k.val + 1, by omega⟩), Or.inl rfl⟩
      | .inr ⟨⟨e, he⟩, hoff⟩ => ⟨e.map g0, by
          induction e using Sym2.ind with | _ a b =>
          change G_fold.Adj (g0 a) (g0 b)
          by_cases haP : a ∈ P_set <;> by_cases hbP : b ∈ P_set
          · exfalso; apply hoff; intro v hv
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
          · simp only [g0, haP, hbP, ↓reduceDIte]; exact ⟨a, haP, he, rfl⟩
          · simp only [g0, haP, hbP, ↓reduceDIte]; exact ⟨b, hbP, he, rfl⟩
          · simp only [g0, haP, hbP, ↓reduceDIte]; exact he⟩
    have hf_bij : Function.Bijective fEdge := by
      constructor
      · intro s₁ s₂ hs
        have hval := congrArg Subtype.val hs
        cases s₁ with
        | inl k₁ =>
          cases s₂ with
          | inl k₂ =>
            dsimp only [fEdge] at hval
            rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, h2⟩
            · have h1' : k₁.val = k₂.val :=
                congrArg (Fin.val : Fin m_sp → ℕ) (Sum.inl.inj h1)
              exact congrArg Sum.inl (Fin.ext h1')
            · have e1 : k₁.val = k₂.val + 1 :=
                congrArg (Fin.val : Fin m_sp → ℕ) (Sum.inl.inj h1)
              have e2 : k₁.val + 1 = k₂.val :=
                congrArg (Fin.val : Fin m_sp → ℕ) (Sum.inl.inj h2)
              omega
          | inr e₂ =>
            rcases e₂ with ⟨⟨e₂, he₂⟩, hoff₂⟩
            induction e₂ using Sym2.ind with | _ a b =>
            change s(.inl _, .inl _) = s(g0 a, g0 b) at hval
            have hex : a ∉ P_set ∨ b ∉ P_set := by
              by_contra hnot; push Not at hnot
              apply hoff₂; intro v hv
              exact (Sym2.mem_iff.mp hv).elim (fun h ↦ h ▸ hnot.1) (fun h ↦ h ▸ hnot.2)
            have hall_inl : ∀ z ∈ s(.inl (⟨k₁.val, by omega⟩ : Fin m_sp),
                .inl (⟨k₁.val + 1, by omega⟩ : Fin m_sp)), ∃ i, z = (Sum.inl i : V_new) := by
              intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact ⟨_, rfl⟩
            rcases hex with ha | hb
            · have hm : g0 a ∈ s(.inl _, .inl _) := hval.symm ▸ Sym2.mem_mk_left _ _
              rcases hall_inl _ hm with ⟨i, hi⟩
              simp [g0, ha] at hi
            · have hm : g0 b ∈ s(.inl _, .inl _) := hval.symm ▸ Sym2.mem_mk_right _ _
              rcases hall_inl _ hm with ⟨i, hi⟩
              simp [g0, hb] at hi
        | inr e₁ =>
          cases s₂ with
          | inl k₂ =>
            rcases e₁ with ⟨⟨e₁, he₁⟩, hoff₁⟩
            induction e₁ using Sym2.ind with | _ a b =>
            change s(g0 a, g0 b) = s(.inl _, .inl _) at hval
            have hex : a ∉ P_set ∨ b ∉ P_set := by
              by_contra hnot; push Not at hnot
              apply hoff₁; intro v hv
              exact (Sym2.mem_iff.mp hv).elim (fun h ↦ h ▸ hnot.1) (fun h ↦ h ▸ hnot.2)
            have hall_inl : ∀ z ∈ s(.inl (⟨k₂.val, by omega⟩ : Fin m_sp),
                .inl (⟨k₂.val + 1, by omega⟩ : Fin m_sp)), ∃ i, z = (Sum.inl i : V_new) := by
              intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact ⟨_, rfl⟩
            rcases hex with ha | hb
            · have hm : g0 a ∈ s(.inl _, .inl _) := hval ▸ Sym2.mem_mk_left _ _
              rcases hall_inl _ hm with ⟨i, hi⟩
              simp [g0, ha] at hi
            · have hm : g0 b ∈ s(.inl _, .inl _) := hval ▸ Sym2.mem_mk_right _ _
              rcases hall_inl _ hm with ⟨i, hi⟩
              simp [g0, hb] at hi
          | inr e₂ =>
            rcases e₁ with ⟨⟨e₁, he₁⟩, hoff₁⟩
            rcases e₂ with ⟨⟨e₂, he₂⟩, hoff₂⟩
            induction e₁ using Sym2.ind with | _ a₁ b₁ =>
            induction e₂ using Sym2.ind with | _ a₂ b₂ =>
            change s(g0 a₁, g0 b₁) = s(g0 a₂, g0 b₂) at hval
            suffices hpair : s(a₁, b₁) = s(a₂, b₂) by
              congr 1; exact Subtype.ext (Subtype.ext hpair)
            have h1_not : a₁ ∉ P_set ∨ b₁ ∉ P_set := by
              by_contra hnot; push Not at hnot; apply hoff₁
              intro v hv
              exact (Sym2.mem_iff.mp hv).elim (fun h ↦ h ▸ hnot.1) (fun h ↦ h ▸ hnot.2)
            have h2_not : a₂ ∉ P_set ∨ b₂ ∉ P_set := by
              by_contra hnot; push Not at hnot; apply hoff₂
              intro v hv
              exact (Sym2.mem_iff.mp hv).elim (fun h ↦ h ▸ hnot.1) (fun h ↦ h ▸ hnot.2)
            have hg0_off : ∀ {x y : Fin n}, x ∉ P_set → g0 x = g0 y → y ∉ P_set ∧ x = y := by
              intro x y hx hxy
              by_cases hy : y ∈ P_set
              · simp [g0, hx, hy] at hxy
              · simp only [g0, hx, hy, ↓reduceDIte] at hxy
                exact ⟨hy, congrArg Subtype.val (Sum.inr.inj hxy)⟩
            have hg0_on : ∀ {x y : Fin n}, x ∈ P_set → g0 x = g0 y → y ∈ P_set := by
              intro x y hx hxy
              by_contra hy
              simp [g0, hx, hy] at hxy
            rcases Sym2.eq_iff.mp hval with ⟨hl, hr⟩ | ⟨hl, hr⟩
            · by_cases ha₁ : a₁ ∈ P_set <;> by_cases hb₁ : b₁ ∈ P_set
              · exact absurd (Or.elim h1_not (fun h ↦ h ha₁) (fun h ↦ h hb₁)) id
              · have hb₂ := hg0_off hb₁ hr
                have ha₂ := hg0_on ha₁ hl
                have heqa : a₁ = a₂ := hunique_P_adj b₁ hb₁ a₁ ha₁ a₂ ha₂ he₁.symm
                  (hb₂.2 ▸ he₂.symm)
                rw [heqa, hb₂.2]
              · have ha₂ := hg0_off ha₁ hl
                have hb₂ := hg0_on hb₁ hr
                have heqb : b₁ = b₂ := hunique_P_adj a₁ ha₁ b₁ hb₁ b₂ hb₂ he₁ (ha₂.2 ▸ he₂)
                rw [ha₂.2, heqb]
              · rw [(hg0_off ha₁ hl).2, (hg0_off hb₁ hr).2]
            · by_cases ha₁ : a₁ ∈ P_set <;> by_cases hb₁ : b₁ ∈ P_set
              · exact absurd (Or.elim h1_not (fun h ↦ h ha₁) (fun h ↦ h hb₁)) id
              · have ha₂ := hg0_off hb₁ hr
                have hb₂ := hg0_on ha₁ hl
                have heqa : a₁ = b₂ := hunique_P_adj b₁ hb₁ a₁ ha₁ b₂ hb₂ he₁.symm
                  (ha₂.2 ▸ he₂)
                rw [heqa, ha₂.2, Sym2.eq_swap]
              · have hb₂ := hg0_off ha₁ hl
                have ha₂ := hg0_on hb₁ hr
                have heqb : b₁ = a₂ := hunique_P_adj a₁ ha₁ b₁ hb₁ a₂ ha₂ he₁
                  (hb₂.2 ▸ he₂.symm)
                rw [hb₂.2, heqb, Sym2.eq_swap]
              · rw [(hg0_off ha₁ hl).2, (hg0_off hb₁ hr).2, Sym2.eq_swap]
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with | _ u v =>
        cases u with
        | inl i =>
          cases v with
          | inl j =>
            rcases he with h1 | h2
            · refine ⟨.inl ⟨i.val, by omega⟩, Subtype.ext ?_⟩
              dsimp only [fEdge]; congr 2; exact Fin.ext h1
            · refine ⟨.inl ⟨j.val, by omega⟩, Subtype.ext ?_⟩
              dsimp only [fEdge]; rw [Sym2.eq_swap]; congr 2; exact Fin.ext h2
          | inr y =>
            rcases he with ⟨u, huP, hadj, hi⟩
            refine ⟨.inr ⟨⟨s(u, y.1), hadj⟩, fun hall ↦ y.2 (hall y.1 (Sym2.mem_mk_right _ _))⟩,
              Subtype.ext ?_⟩
            change s(g0 u, g0 y.1) = s(.inl i, .inr y)
            simp [g0, huP, y.2, hi]
        | inr x =>
          cases v with
          | inl j =>
            rcases he with ⟨u, huP, hadj, hj⟩
            refine ⟨.inr ⟨⟨s(x.1, u), hadj⟩, fun hall ↦ x.2 (hall x.1 (Sym2.mem_mk_left _ _))⟩,
              Subtype.ext ?_⟩
            change s(g0 x.1, g0 u) = s(.inr x, .inl j)
            simp [g0, huP, x.2, hj]
          | inr y =>
            refine ⟨.inr ⟨⟨s(x.1, y.1), he⟩, fun hall ↦ x.2 (hall x.1 (Sym2.mem_mk_left _ _))⟩,
              Subtype.ext ?_⟩
            change s(g0 x.1, g0 y.1) = s(.inr x, .inr y)
            simp [g0, x.2, y.2]
    have hcard_G : Nat.card G_fold.edgeSet = (m_sp - 1) + Nat.card offEdges := by
      rw [← Nat.card_congr (Equiv.ofBijective fEdge hf_bij), Nat.card_sum, Nat.card_fin]
    -- Count `offEdges` via the induced tree `W.graph.induce P_set`.
    let P_ind := W.graph.induce (P_set : Set (Fin n))
    have hP_tree : P_ind.IsTree := by
      refine ⟨?_, hT.isAcyclic.induce _⟩
      have : Nonempty ↥(P_set : Set (Fin n)) := ⟨⟨t₁, ht₁P⟩⟩
      refine SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨w, hw⟩ ↦ ?_
      have hlift : ∀ {a b : Fin n} (q : W.graph.Walk a b)
          (hq : ∀ z ∈ q.support, z ∈ (P_set : Set (Fin n))),
          P_ind.Reachable ⟨a, hq a q.start_mem_support⟩ ⟨b, hq b q.end_mem_support⟩ := by
        intro a b q
        induction q with
        | nil => intro _; exact SimpleGraph.Reachable.refl _
        | cons hadj rest ih =>
          intro hq
          have hstep : P_ind.Adj ⟨_, hq _ (List.mem_cons_self)⟩
              ⟨_, hq _ (List.mem_cons_of_mem _ rest.start_mem_support)⟩ := hadj
          exact hstep.reachable.trans (ih fun z hz ↦ hq z (List.mem_cons_of_mem _ hz))
      exact hlift (treePath hT u w) (hP_convex u hu w hw)
    have hP_card := (SimpleGraph.isTree_iff_connected_and_card.mp hP_tree).2
    have hW_card := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
    let inEdges := {e : W.graph.edgeSet // ∀ v ∈ e.1, v ∈ P_set}
    have hin_eq : Nat.card inEdges = Nat.card P_ind.edgeSet := by
      let fIn : P_ind.edgeSet → inEdges := fun ⟨e, he⟩ ↦
        ⟨⟨e.map Subtype.val, by
            induction e using Sym2.ind with | _ a b => exact he⟩, by
          induction e using Sym2.ind with | _ a b =>
          intro v hv
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact a.2
          · exact b.2⟩
      have hbij_in : Function.Bijective fIn := by
        constructor
        · rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hs
          have hval := congrArg (fun x : inEdges ↦ x.1.1) hs
          exact Subtype.ext (Sym2.map.injective Subtype.val_injective hval)
        · rintro ⟨⟨e, he⟩, hin⟩
          induction e using Sym2.ind with | _ a b =>
          have ha : a ∈ P_set := hin a (Sym2.mem_mk_left _ _)
          have hb : b ∈ P_set := hin b (Sym2.mem_mk_right _ _)
          exact ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), he⟩, rfl⟩
      exact (Nat.card_congr (Equiv.ofBijective fIn hbij_in)).symm
    have hsplit_e : Nat.card inEdges + Nat.card offEdges = Nat.card W.graph.edgeSet := by
      let eSplit : inEdges ⊕ offEdges ≃ W.graph.edgeSet :=
        { toFun := fun s ↦ match s with | .inl x => x.1 | .inr x => x.1
          invFun := fun e ↦ if h : ∀ v ∈ e.1, v ∈ P_set then .inl ⟨e, h⟩ else .inr ⟨e, h⟩
          left_inv := fun s ↦ by
            cases s with
            | inl x =>
              dsimp only
              split_ifs with h
              · rfl
              · exact absurd x.2 h
            | inr x =>
              dsimp only
              split_ifs with h
              · exact absurd h x.2
              · rfl
          right_inv := fun e ↦ by
            dsimp only
            split_ifs <;> rfl }
      rw [← Nat.card_sum, Nat.card_congr eSplit]
    have hP_vert : Nat.card ↥(P_set : Set (Fin n)) = P_set.card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_ofFinset P_set fun _ ↦ Iff.rfl
    have hoff_vert : Nat.card {v : Fin n // v ∉ P_set} = n - P_set.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_coe]
    have hV_card : Nat.card V_new = m_sp + (n - P_set.card) := by
      rw [Nat.card_sum, Nat.card_fin, hoff_vert]
    have hP_le_n : P_set.card ≤ n := by
      simpa using Finset.card_le_univ P_set
    have hP_pos : 1 ≤ P_set.card := Finset.card_pos.mpr ⟨t₁, ht₁P⟩
    rw [Nat.card_fin] at hW_card
    rw [hP_vert] at hP_card
    omega
  let W_fold : WeightedGraph V_new := ⟨G_fold, wF, hwF_pos, hconnF⟩
  -- Prove `g0` is 1-Lipschitz by checking single edges of `W`.
  have hg0_lip : ∀ x y : Fin n, vertexDist G_fold wF (g0 x) (g0 y) ≤ d x y := by
    have hedge : ∀ ⦃a b : Fin n⦄, W.graph.Adj a b →
        vertexDist G_fold wF (g0 a) (g0 b) ≤ W.weight s(a, b) := by
      intro a b hab
      by_cases haP : a ∈ P_set <;> by_cases hbP : b ∈ P_set
      · simp only [g0, haP, hbP, ↓reduceDIte]
        obtain ⟨q, _, _, hql⟩ := hspine_walk (idx |σ a|) (idx |σ b|)
        have hle1 : vertexDist G_fold wF (.inl (idx |σ a|)) (.inl (idx |σ b|)) ≤
            walkLength wF q :=
          vertexDist_le (fun _ _ h ↦ W_fold.weight_nonneg h) q
        rw [hql, hr_idx |σ a| (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ haP)),
          hr_idx |σ b| (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hbP))] at hle1
        have habs : abs (|σ a| - |σ b|) ≤ |σ a - σ b| := abs_abs_sub_abs_le_abs_sub (σ a) (σ b)
        have hlip := hσ_lip a b
        have hda : d a b ≤ W.weight s(a, b) :=
          vertexDist_adj_le (fun _ _ h ↦ W.weight_nonneg h) hab
        linarith
      · simp only [g0, haP, hbP, ↓reduceDIte]
        have hadjF : G_fold.Adj (.inl (idx |σ a|)) (.inr ⟨b, hbP⟩) := ⟨a, haP, hab, rfl⟩
        have hle := vertexDist_adj_le (fun _ _ h ↦ W_fold.weight_nonneg h) hadjF
        dsimp only [W_fold] at hle
        rw [Sym2.eq_swap, hwF_cross hbP haP hab.symm, Sym2.eq_swap] at hle
        exact hle
      · simp only [g0, haP, hbP, ↓reduceDIte]
        have hadjF : G_fold.Adj (.inr ⟨a, haP⟩) (.inl (idx |σ b|)) := ⟨b, hbP, hab, rfl⟩
        have hle := vertexDist_adj_le (fun _ _ h ↦ W_fold.weight_nonneg h) hadjF
        dsimp only [W_fold] at hle
        rwa [hwF_cross haP hbP hab] at hle
      · simp only [g0, haP, hbP, ↓reduceDIte]
        exact vertexDist_adj_le (fun _ _ h ↦ W_fold.weight_nonneg h) hab
    intro x y
    rw [show d x y = walkLength W.weight (treePath hT x y) from
      vertexDist_eq_walkLength_treePath W hT x y]
    generalize treePath hT x y = q
    induction q with
    | nil =>
        rw [walkLength_nil, vertexDist_self (fun _ _ h ↦ W_fold.weight_nonneg h)]
    | @cons a b c hadj rest ih =>
        rw [walkLength_cons]
        have htri := vertexDist_triangle (fun _ _ h ↦ W_fold.weight_nonneg h)
          (hconnF (g0 a) (g0 b)) (hconnF (g0 b) (g0 c))
        have h1 := hedge hadj
        linarith
  -- Prove `d_{W_fold}(g0 x, g0 y) = d x y` whenever `σ x` and `σ y` have the same sign.
  have hg0_same_sign : ∀ x y : Fin n, (0 ≤ σ x ∧ 0 ≤ σ y) ∨ (σ x < 0 ∧ σ y < 0) →
      vertexDist G_fold wF (g0 x) (g0 y) = d x y := by
    intro x y hsign
    by_cases hpeq : proj x = proj y
    · -- All vertices of `treePath hT x y` other than `proj x` are outside `P_set`.
      have hsupp_off : ∀ z ∈ (treePath hT x y).support, z ∈ P_set → z = proj x := by
        intro z hz hzP
        let q := (treePath hT x (proj x)).append (treePath hT (proj x) y)
        have hpath_eq : treePath hT x y = q.bypass := (treePath_unique hT q.bypass_isPath).symm
        have hz_q : z ∈ q.support :=
          SimpleGraph.Walk.support_bypass_subset_support q (hpath_eq ▸ hz)
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hz_q
        rcases hz_q with h1 | h2
        · by_contra hne_z; exact hproj_off x z h1 hne_z hzP
        · have hz_yp : z ∈ (treePath hT y (proj y)).support := by
            rw [← hpeq, ← treePath_reverse hT (proj x) y, SimpleGraph.Walk.support_reverse,
              List.mem_reverse]
            exact List.mem_of_mem_tail h2
          by_contra hne_z; exact hproj_off y z hz_yp (hpeq ▸ hne_z) hzP
      -- Split `treePath hT x y` at `proj x` if `proj x ∈ (treePath hT x y).support`.
      by_cases hp_in : proj x ∈ (treePath hT x y).support
      · let q₁ := (treePath hT x y).takeUntil (proj x) hp_in
        let q₂ := (treePath hT x y).dropUntil (proj x) hp_in
        have hq₁_eq : q₁ = treePath hT x (proj x) :=
          treePath_unique hT ((treePath_isPath hT x y).takeUntil hp_in)
        have hq₂_eq : q₂ = treePath hT (proj x) y :=
          treePath_unique hT ((treePath_isPath hT x y).dropUntil hp_in)
        obtain ⟨q₁', hq₁'p, hq₁'len, hq₁'supp⟩ := hlift_off q₁
          (hq₁_eq ▸ treePath_isPath hT x (proj x))
          (fun z hz hzP ↦ hsupp_off z
            ((treePath hT x y).support_takeUntil_subset_support hp_in hz) hzP)
        obtain ⟨q₂r', hq₂r'p, hq₂r'len, hq₂r'supp⟩ := hlift_off q₂.reverse
          (hq₂_eq ▸ (treePath_isPath hT (proj x) y).reverse)
          (fun z hz hzP ↦ by
            rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
            exact hsupp_off z ((treePath hT x y).support_dropUntil_subset_support hp_in hz) hzP)
        have hcomb : (q₁'.append q₂r'.reverse).IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
          refine List.nodup_append.mpr ⟨hq₁'p.support_nodup,
            hq₂r'p.reverse.support_nodup.tail, fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_⟩
          subst hEq
          have hz_ne_gp : z₁ ≠ g0 (proj x) := by
            intro hEq
            have hnod := hq₂r'p.reverse.support_nodup
            rw [walk_support_eq_cons q₂r'.reverse, List.nodup_cons] at hnod
            exact hnod.1 (hEq ▸ hz₂)
          have hz_q2r : z₁ ∈ q₂r'.support := by
            have := List.mem_of_mem_tail hz₂
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          obtain ⟨a₁, ha₁_eq, ha₁_supp⟩ := hq₁'supp z₁ hz₁ hz_ne_gp
          obtain ⟨a₂, ha₂_eq, ha₂_supp⟩ := hq₂r'supp z₁ hz_q2r hz_ne_gp
          have ha_eq : a₁.1 = a₂.1 := congrArg Subtype.val (Sum.inr.inj (ha₁_eq.symm.trans ha₂_eq))
          have ha_ne_p : a₁.1 ≠ proj x := fun h ↦ a₁.2 (h ▸ hproj_mem x)
          have ha_q2 : a₁.1 ∈ q₂.support := by
            rw [ha_eq]
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at ha₂_supp
          -- Contradicts `Nodup` of `(q₁.append q₂).support = (treePath hT x y).support`!
          have hnod_xy := (treePath_isPath hT x y).support_nodup
          rw [← SimpleGraph.Walk.take_spec (treePath hT x y) hp_in,
            SimpleGraph.Walk.support_append] at hnod_xy
          have ha_tail : a₁.1 ∈ q₂.support.tail := by
            rw [walk_support_eq_cons q₂, List.mem_cons] at ha_q2
            exact ha_q2.resolve_left ha_ne_p
          exact (List.nodup_append.mp hnod_xy).2.2 a₁.1 ha₁_supp a₁.1 ha_tail rfl
        dsimp only [d]
        rw [vertexDist_eq_walkLength_treePath W_fold hTF (g0 x) (g0 y),
          ← treePath_unique hTF hcomb, walkLength_append, walkLength_reverse,
          hq₁'len, hq₂r'len, walkLength_reverse, ← walkLength_append,
          SimpleGraph.Walk.take_spec, ← vertexDist_eq_walkLength_treePath W hT x y]
      · -- `proj x ∉ (treePath hT x y).support`, so NO vertex of `treePath hT x y` is in `P_set`.
        obtain ⟨q', hq'p, hq'len, _⟩ := hlift_off (treePath hT x y) (treePath_isPath hT x y)
          (fun z hz hzP ↦ absurd (hsupp_off z hz hzP ▸ hz) hp_in)
        dsimp only [d]
        rw [vertexDist_eq_walkLength_treePath W_fold hTF (g0 x) (g0 y),
          ← treePath_unique hTF hq'p, hq'len, ← vertexDist_eq_walkLength_treePath W hT x y]
    · -- `proj x ≠ proj y`: lift `x → proj x`, follow spine `idx |σ (proj x)| → idx |σ (proj y)|`,
      -- lift `(y → proj y).reverse`.
      have hσ_ne : σ (proj x) ≠ σ (proj y) := by
        intro heq
        have h0 : d (proj x) (proj y) = 0 := by
          rw [← hσ_P_dist (proj x) (hproj_mem x) (proj y) (hproj_mem y), heq, sub_self, abs_zero]
        exact hpeq ((vertexDist_eq_zero_iff (fun _ _ h ↦ W.weight_pos h)
          (W.connected _ _)).mp h0)
      have habs_eq : abs (|σ (proj x)| - |σ (proj y)|) = d (proj x) (proj y) := by
        rw [← hσ_P_dist (proj x) (hproj_mem x) (proj y) (hproj_mem y)]
        rcases hsign with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hσ_proj x] at hx; rw [hσ_proj y] at hy
          rw [abs_of_nonneg hx, abs_of_nonneg hy]
        · rw [hσ_proj x] at hx; rw [hσ_proj y] at hy
          rw [abs_of_neg hx, abs_of_neg hy, show -σ (proj x) - -σ (proj y) =
            -(σ (proj x) - σ (proj y)) by ring, abs_neg]
      let ix : Fin m_sp := idx |σ (proj x)|
      let iy : Fin m_sp := idx |σ (proj y)|
      have hix_ne_iy : ix ≠ iy := by
        intro heq
        have h0 := hidx_inj_on (proj x) (hproj_mem x) (proj y) (hproj_mem y) heq
        have hd0 : d (proj x) (proj y) = 0 := by rw [← habs_eq, h0, sub_self, abs_zero]
        exact hpeq ((vertexDist_eq_zero_iff (fun _ _ h ↦ W.weight_pos h)
          (W.connected _ _)).mp hd0)
      obtain ⟨q₁, hq₁p, hq₁len, hq₁supp⟩ := hlift_off (treePath hT x (proj x))
        (treePath_isPath hT x (proj x))
        (fun z hz hzP ↦ by by_contra h; exact hproj_off x z hz h hzP)
      obtain ⟨q₃r, hq₃rp, hq₃rlen, hq₃rsupp⟩ := hlift_off (treePath hT y (proj y))
        (treePath_isPath hT y (proj y))
        (fun z hz hzP ↦ by by_contra h; exact hproj_off y z hz h hzP)
      obtain ⟨q₂, hq₂p, hq₂supp, hq₂len⟩ := hspine_walk ix iy
      have hgp_x : g0 (proj x) = .inl ix := by simp [g0, hproj_mem x, ix]
      have hgp_y : g0 (proj y) = .inl iy := by simp [g0, hproj_mem y, iy]
      let q₁' : G_fold.Walk (g0 x) (.inl ix) := q₁.copy rfl hgp_x
      let q₃' : G_fold.Walk (.inl iy) (g0 y) := (q₃r.copy rfl hgp_y).reverse
      have hq₁₂ : (q₁'.append q₂).IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
        refine List.nodup_append.mpr ⟨by simpa [q₁'] using hq₁p.support_nodup,
          hq₂p.support_nodup.tail, fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_⟩
        subst hEq
        have hz_ne_ix : z₁ ≠ .inl ix := by
          intro hEq
          have hnod := hq₂p.support_nodup
          rw [walk_support_eq_cons q₂, List.nodup_cons] at hnod
          exact hnod.1 (hEq ▸ hz₂)
        have hz₁' : z₁ ∈ q₁.support := by simpa [q₁'] using hz₁
        obtain ⟨a, ha_eq, _⟩ := hq₁supp z₁ hz₁' (by rwa [hgp_x])
        obtain ⟨k, hk_eq⟩ := hq₂supp z₁ (List.mem_of_mem_tail hz₂)
        rw [ha_eq] at hk_eq; cases hk_eq
      have hq₁₂₃ : ((q₁'.append q₂).append q₃').IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
        refine List.nodup_append.mpr ⟨hq₁₂.support_nodup,
          by simpa [q₃'] using hq₃rp.reverse.support_nodup.tail, fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_⟩
        subst hEq
        have hz_ne_iy : z₁ ≠ .inl iy := by
          intro hEq
          have hnod : q₃'.support.Nodup := by simpa [q₃'] using hq₃rp.reverse.support_nodup
          rw [walk_support_eq_cons q₃', List.nodup_cons] at hnod
          exact hnod.1 (hEq ▸ hz₂)
        have hz_q3r : z₁ ∈ q₃r.support := by
          have := List.mem_of_mem_tail hz₂
          simpa [q₃', SimpleGraph.Walk.support_reverse] using this
        obtain ⟨a₃, ha₃_eq, ha₃_supp⟩ := hq₃rsupp z₁ hz_q3r (by rwa [hgp_y])
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hz₁
        rcases hz₁ with h1 | h2
        · have hz_ne_ix : z₁ ≠ .inl ix := by rw [ha₃_eq]; intro h; cases h
          have h1' : z₁ ∈ q₁.support := by simpa [q₁'] using h1
          obtain ⟨a₁, ha₁_eq, ha₁_supp⟩ := hq₁supp z₁ h1' (by rwa [hgp_x])
          have ha_eq : a₁.1 = a₃.1 := congrArg Subtype.val (Sum.inr.inj (ha₁_eq.symm.trans ha₃_eq))
          have hp1 := hproj_along x a₁.1 ha₁_supp
          have hp3 := hproj_along y a₃.1 ha₃_supp
          exact hpeq (hp1.symm.trans (ha_eq ▸ hp3))
        · obtain ⟨k, hk_eq⟩ := hq₂supp z₁ (List.mem_of_mem_tail h2)
          rw [ha₃_eq] at hk_eq; cases hk_eq
      have hlen_q₁' : walkLength wF q₁' = d x (proj x) := by
        dsimp only [d]
        rw [walkLength_copy, hq₁len, ← vertexDist_eq_walkLength_treePath W hT x (proj x)]
      have hlen_q₃' : walkLength wF q₃' = d (proj y) y := by
        dsimp only [d]
        rw [walkLength_reverse, walkLength_copy, hq₃rlen,
          ← vertexDist_eq_walkLength_treePath W hT y (proj y), vertexDist_comm]
      have hlen_q₂ : walkLength wF q₂ = d (proj x) (proj y) := by
        rw [hq₂len, hr_idx |σ (proj x)| (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (hproj_mem x))),
          hr_idx |σ (proj y)| (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (hproj_mem y))),
          habs_eq]
      rw [vertexDist_eq_walkLength_treePath W_fold hTF (g0 x) (g0 y),
        ← treePath_unique hTF hq₁₂₃, walkLength_append, walkLength_append,
        hlen_q₁', hlen_q₂, hlen_q₃', ← hdist_diff_proj x y hpeq]
  -- Collapse `g0 t₁ = g0 t₂`.
  have hg0_eq : g0 t₁ = g0 t₂ := by
    simp only [g0, ht₁P, ht₂P, ↓reduceDIte]
    have h1 : |σ t₁| = d t₁ t₂ / 2 := by
      rw [hσ_P_eq t₁ ht₁P]
      dsimp only [d]
      rw [vertexDist_self (fun _ _ h ↦ W.weight_nonneg h), sub_zero, abs_of_pos (by linarith)]
    have h2 : |σ t₂| = d t₁ t₂ / 2 := by
      rw [hσ_P_eq t₂ ht₂P, show d t₁ t₂ / 2 - d t₁ t₂ = -(d t₁ t₂ / 2) by ring, abs_neg,
        abs_of_pos (by linarith)]
    rw [h1, h2]
  -- Transfer `W_fold` to `Fin (Fintype.card V_new)`.
  let eFin : V_new ≃ Fin (Fintype.card V_new) := Fintype.equivFin V_new
  refine ⟨f, Fintype.card V_new, weightedGraphEquiv W_fold eFin,
    weightedGraphEquiv_isTree W_fold hTF eFin, eFin ∘ g0, hf_lip, ?_, ?_, ?_⟩
  · intro x y
    simp only [Function.comp_apply, weightedGraphEquiv_vertexDist W_fold hTF eFin]
    exact hg0_lip x y
  · intro x y
    simp only [Function.comp_apply, weightedGraphEquiv_vertexDist W_fold hTF eFin]
    have hnn : 0 ≤ d x y := vertexDist_nonneg (fun _ _ h ↦ W.weight_nonneg h) x y
    by_cases hx : 0 ≤ σ x <;> by_cases hy : 0 ≤ σ y
    · exact Or.inr (hg0_same_sign x y (Or.inl ⟨hx, hy⟩))
    · exact Or.inl (by rw [hf_cross x y hx (lt_of_not_ge hy), abs_of_nonneg hnn])
    · exact Or.inl (by
        rw [abs_sub_comm, hf_cross y x hy (lt_of_not_ge hx)]
        dsimp only [d] at hnn ⊢
        rw [vertexDist_comm y x, abs_of_nonneg hnn])
    · exact Or.inr (hg0_same_sign x y (Or.inr ⟨lt_of_not_ge hx, lt_of_not_ge hy⟩))
  · simp [hg0_eq]

end

end Papers.arxiv_1907_06857
