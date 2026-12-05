module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Capelli and Stefan Mengel, "Tractable
   QBF by Knowledge Compilation", lipics-stacs-2019-18, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.18. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.lipics_stacs_2019_18.QuantifierElimination
public import Papers.lipics_stacs_2019_18.Preliminaries

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Primal Treewidth Compilation into Structured d-DNNFs (Theorem 7)

This module formalizes **Theorem 7** of `lipics-stacs-2019-18`: given a CNF formula `φ` whose
primal graph has treewidth at most `k`, `compileTreewidthDNNF` constructs an equivalent
deterministic `CompleteStructuredDNNF` of width at most `2 ^ (k + 1)` (with non-extended vtree
whenever `2 ≤ (cnfVars φ).card`).
-/

public section

namespace Papers.lipics_stacs_2019_18

open Cslib.Logic.PL

/-! ### Section 0: Rooted-Tree Below-Bag Helpers -/

section TreeHelpers

private theorem fin2_eq_of_decide_eq {a b : Fin 2}
    (h : decide (a.val = 1) = decide (b.val = 1)) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all

private theorem mem_uniquePath_of_mem_sector_notMem_sector {I : Type*}
    {T : SimpleGraph I} (hT : T.IsTree) {r t s₁ s₂ : I}
    (h₁ : s₁ ∈ hT.sector r t) (h₂ : s₂ ∉ hT.sector r t) :
    t ∈ (hT.uniquePath s₁ s₂).support := by
  classical
  let w := (hT.uniquePath s₁ s₂).append (hT.uniquePath s₂ r)
  let q := w.toPath
  have hqr : q.1 = hT.uniquePath s₁ r := hT.uniquePath_eq_of_isPath q.2
  have htr : t ∈ (hT.uniquePath r s₁).support := h₁
  rw [← hT.uniquePath_reverse s₁ r, SimpleGraph.Walk.support_reverse, List.mem_reverse] at htr
  rw [← hqr] at htr
  have hsub := SimpleGraph.Walk.support_toPath_subset_support w htr
  rw [SimpleGraph.Walk.support_append] at hsub
  rcases List.mem_append.mp hsub with hmem | hmem
  · exact hmem
  · have hmem' : t ∈ (hT.uniquePath s₂ r).support := List.mem_of_mem_tail hmem
    rw [← hT.uniquePath_reverse r s₂, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem'
    exact absurd hmem' h₂

private noncomputable def twBelowBagSet {V I : Type*} {T : SimpleGraph I}
    (hT : T.IsTree) (r : I) (X : I → Set V) (t : I) : Set V :=
  (⋃ s ∈ hT.sector r t \ {t}, X s) \ X t

private theorem mem_twBelowBagSet_iff {V I : Type*} {T : SimpleGraph I}
    (hT : T.IsTree) {r t : I} {X : I → Set V} {v : V} :
    v ∈ twBelowBagSet hT r X t ↔ (∃ s ∈ hT.sector r t, s ≠ t ∧ v ∈ X s) ∧ v ∉ X t := by
  simp only [twBelowBagSet, Set.mem_sdiff, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
  tauto

private theorem mem_sector_of_mem_sector_child {V I : Type*} {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X)
    {r t c sb : I} (hc : hTD.isTree.IsChild r t c) {v : V}
    (hvs_ex : ∃ s ∈ hTD.isTree.sector r c, v ∈ X s) (hvt : v ∉ X t) (hvsb : v ∈ X sb) :
    sb ∈ hTD.isTree.sector r c := by
  classical
  obtain ⟨s, hs, hvs⟩ := hvs_ex
  by_contra hnot
  have hs_t : s ∈ hTD.isTree.sector r t := hTD.isTree.isAncestor_trans hc.isAncestor hs
  by_cases hsbt : sb ∈ hTD.isTree.sector r t
  · have ht_eq : t ∈ (hTD.isTree.uniquePath s sb).support := by
      by_contra hnt
      have hnoedge : s(t, c) ∉ (hTD.isTree.uniquePath s sb).edges := fun he =>
        hnt (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he)
      have hreach_s : (T.deleteEdges {s(t, c)}).Reachable s sb :=
        SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr
          ⟨hTD.isTree.uniquePath s sb, fun he => hnoedge he⟩
      have hc_not_rsb : c ∉ (hTD.isTree.uniquePath r sb).support := hnot
      have hreach_sb_r : (T.deleteEdges {s(t, c)}).Reachable sb r := by
        refine SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr
          ⟨(hTD.isTree.uniquePath r sb).reverse, fun he => ?_⟩
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
        exact hc_not_rsb (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ he)
      obtain ⟨wrs⟩ := (hreach_s.trans hreach_sb_r).symm
      let f : T.deleteEdges {s(t, c)} →g T :=
        { toFun := id, map_rel' := fun hadj => (T.deleteEdges_adj.mp hadj).1 }
      let p_rs : T.Walk r s := wrs.map f
      have hp_eq : p_rs.toPath.1 = hTD.isTree.uniquePath r s :=
        hTD.isTree.uniquePath_eq_of_isPath p_rs.toPath.2
      have hmem_e : s(t, c) ∈ (hTD.isTree.uniquePath r s).edges := by
        have hc_anc_s : c ∈ (hTD.isTree.uniquePath r s).support := hs
        rw [← hTD.isTree.uniquePath_append_of_mem_support hc_anc_s,
          SimpleGraph.Walk.edges_append, List.mem_append]
        left
        have hrc : hTD.isTree.uniquePath r c =
            (hTD.isTree.uniquePath r t).concat hc.adj := by
          have : ((hTD.isTree.uniquePath r t).concat hc.adj).IsPath := by
            refine SimpleGraph.Walk.IsPath.concat (hTD.isTree.uniquePath_isPath r t)
              (fun h => ?_) hc.adj
            exact hc.ne (hTD.isTree.isAncestor_antisymm hc.isAncestor h)
          exact (hTD.isTree.uniquePath_eq_of_isPath this).symm
        rw [hrc, SimpleGraph.Walk.edges_concat]
        simp
      rw [← hp_eq] at hmem_e
      have hmem_w := SimpleGraph.Walk.edges_toPath_subset_edges p_rs hmem_e
      have hmem_map : s(t, c) ∈ (wrs.map f).edges := hmem_w
      rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem_map
      obtain ⟨e, he, heq⟩ := hmem_map
      have he_eq : e = s(t, c) := by simpa [f] using heq
      subst he_eq
      have hmem_es : s(t, c) ∈ (T.deleteEdges {s(t, c)}).edgeSet :=
        SimpleGraph.Walk.edges_subset_edgeSet wrs he
      exact (T.edgeSet_deleteEdges {s(t, c)} ▸ hmem_es).2 (Set.mem_singleton _)
    exact hvt ((hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp
      (hTD.preconnected_fiber v)) hvs hvsb (hTD.isTree.uniquePath_isPath s sb) ht_eq)
  · have ht_eq : t ∈ (hTD.isTree.uniquePath s sb).support :=
      mem_uniquePath_of_mem_sector_notMem_sector hTD.isTree hs_t hsbt
    exact hvt ((hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp
      (hTD.preconnected_fiber v)) hvs hvsb (hTD.isTree.uniquePath_isPath s sb) ht_eq)

private theorem hasTreewidthLe_induce {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : G.HasTreewidthLe k) (s : Set V) : (G.induce s).HasTreewidthLe k := by
  obtain ⟨n, T, X, hTD, hbags⟩ := h
  refine ⟨n, T, fun t => {x : s | x.1 ∈ X t},
    ⟨hTD.isTree, by ext x; simpa using hTD.exists_mem_of_vertex x.1,
      fun _ _ hadj => hTD.exists_bag_of_adj hadj, fun x => hTD.preconnected_fiber x.1⟩,
    fun t => ⟨((hbags t).1.subset (Set.image_subset_iff.mpr fun _ hx => hx)).of_finite_image
      Subtype.val_injective.injOn,
      (Set.ncard_le_ncard_of_injOn Subtype.val (fun _ hx => hx) Subtype.val_injective.injOn
        (hbags t).1).trans (hbags t).2⟩⟩

end TreeHelpers

/-! ### Section 1: Compiling Primal Treewidth CNFs (Theorem 7) -/

section PrimalTreewidth

private noncomputable def evalBagClause {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (X_t : Finset s) (α : X_t → Bool) (σ : ι → Bool) (c : Clause ι) : Bool :=
  c.eval fun v => if hv : v ∈ s then
    if hX : (⟨v, hv⟩ : s) ∈ X_t then α ⟨⟨v, hv⟩, hX⟩ else σ v
  else σ v

private theorem evalBagClause_eq_clause_eval_of_empty {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (α : (∅ : Finset s) → Bool) (σ : ι → Bool) (c : Clause ι) :
    evalBagClause s (∅ : Finset s) α σ c = c.eval σ := by
  simp only [evalBagClause, Finset.notMem_empty, ↓reduceDIte, dite_eq_ite, ite_self]

private theorem evalBagClause_eq_of_subset_notMem {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {X_sub X_t : Finset s} (hsub : X_sub ⊆ X_t)
    (α : X_t → Bool) (σ : ι → Bool) {c : Clause ι}
    (hnot : ∀ u ∈ X_t, u ∉ X_sub → u.1 ∉ clauseVars c) :
    evalBagClause s X_t α σ c =
      evalBagClause s X_sub (fun x => α ⟨x.1, hsub x.2⟩) σ c := by
  simp only [evalBagClause, Clause.eval]
  induction c with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.any_cons]
    have hnot_rest : ∀ u ∈ X_t, u ∉ X_sub → u.1 ∉ clauseVars rest := fun u hu hnu hmem => by
      apply hnot u hu hnu
      obtain ⟨b, hb⟩ := mem_clauseVars.mp hmem
      exact mem_clauseVars.mpr ⟨b, List.mem_cons_of_mem _ hb⟩
    rw [ih hnot_rest]
    congr 1
    simp only [Literal.eval]
    by_cases hvs : l.1 ∈ s
    · by_cases hxs : (⟨l.1, hvs⟩ : s) ∈ X_sub
      · have hxt : (⟨l.1, hvs⟩ : s) ∈ X_t := hsub hxs
        simp [hvs, hxt, hxs]
      · have hxt : (⟨l.1, hvs⟩ : s) ∉ X_t := fun h =>
          hnot ⟨l.1, hvs⟩ h hxs (mem_clauseVars.mpr ⟨l.2, List.mem_cons_self ..⟩)
        simp [hvs, hxt, hxs]
    · simp [hvs]

private theorem evalBagClause_forget {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {X_c X_t : Finset s} {u : s} (hXc : X_c = insert u X_t) (hu : u ∉ X_t)
    (α : X_t → Bool) (σ : ι → Bool) (c : Clause ι) :
    evalBagClause s X_c
        (fun x => if hx : x.1 = u then σ u.1 else
          α ⟨x.1, (Finset.mem_insert.mp ((Finset.ext_iff.mp hXc x.1).mp x.2)).resolve_left hx⟩)
        σ c =
      evalBagClause s X_t α σ c := by
  simp only [evalBagClause]
  congr 1
  funext v
  by_cases hvs : v ∈ s
  · by_cases heq : (⟨v, hvs⟩ : s) = u
    · have hxc : (⟨v, hvs⟩ : s) ∈ X_c :=
        (Finset.ext_iff.mp hXc _).mpr (heq ▸ Finset.mem_insert_self ..)
      have hxt : (⟨v, hvs⟩ : s) ∉ X_t := heq ▸ hu
      rw [dite_eq_left hvs, dite_eq_left hxc, dite_eq_left heq, dite_eq_left hvs, dite_eq_right hxt]
      exact congrArg σ (congrArg Subtype.val heq).symm
    · have hmem : (⟨v, hvs⟩ : s) ∈ X_c ↔ (⟨v, hvs⟩ : s) ∈ X_t := by
        rw [Finset.ext_iff.mp hXc, Finset.mem_insert, or_iff_right heq]
      by_cases hxt : (⟨v, hvs⟩ : s) ∈ X_t
      · have hxc : (⟨v, hvs⟩ : s) ∈ X_c := hmem.mpr hxt
        simp [hvs, hxc, hxt, heq]
      · have hxc : (⟨v, hvs⟩ : s) ∉ X_c := fun h => hxt (hmem.mp h)
        simp [hvs, hxc, hxt]
  · simp [hvs]

private noncomputable def evalFixedBagClause {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (X_c : Finset s) (α : X_c → Bool) (c : Clause ι) : Bool :=
  c.eval fun v => if hv : v ∈ s then
    if hX : (⟨v, hv⟩ : s) ∈ X_c then α ⟨⟨v, hv⟩, hX⟩ else false
  else false

private theorem evalBagClause_eq_evalFixedBagClause {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {X_c : Finset s} (α : X_c → Bool) (σ : ι → Bool) {c : Clause ι}
    (hc : ∀ v ∈ clauseVars c, ∃ hv : v ∈ s, (⟨v, hv⟩ : s) ∈ X_c) :
    evalBagClause s X_c α σ c = evalFixedBagClause s X_c α c := by
  simp only [evalBagClause, evalFixedBagClause, Clause.eval]
  induction c with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.any_cons]
    have hrest : ∀ v ∈ clauseVars rest, ∃ hv : v ∈ s, (⟨v, hv⟩ : s) ∈ X_c := fun v hv => by
      apply hc
      obtain ⟨b, hb⟩ := mem_clauseVars.mp hv
      exact mem_clauseVars.mpr ⟨b, List.mem_cons_of_mem _ hb⟩
    rw [ih hrest]
    congr 1
    simp only [Literal.eval]
    obtain ⟨hvs, hxc⟩ := hc l.1 (mem_clauseVars.mpr ⟨l.2, List.mem_cons_self ..⟩)
    simp [hvs, hxc]

private noncomputable def activeClauses {ι : Type*} [DecidableEq ι] (φ : CNF ι) (s : Finset ι)
    (X_t H_t : Finset s) : Finset (Clause ι) :=
  let : DecidablePred (fun c : Clause ι =>
      (∀ v ∈ clauseVars c, ∃ hv : v ∈ s, (⟨v, hv⟩ : s) ∈ X_t ∪ H_t) ∧
      ∃ v ∈ clauseVars c, ∃ hv : v ∈ s, (⟨v, hv⟩ : s) ∈ H_t) := Classical.decPred _
  φ.toFinset.filter fun c =>
    (∀ v ∈ clauseVars c, ∃ hv : v ∈ s, (⟨v, hv⟩ : s) ∈ X_t ∪ H_t) ∧
    ∃ v ∈ clauseVars c, ∃ hv : v ∈ s, (⟨v, hv⟩ : s) ∈ H_t

private theorem mem_activeClauses {ι : Type*} [DecidableEq ι] {φ : CNF ι} {s : Finset ι}
    {X_t H_t : Finset s} {c : Clause ι} :
    c ∈ activeClauses φ s X_t H_t ↔
      c ∈ φ ∧ (∀ v ∈ clauseVars c, ∃ hv : v ∈ s, (⟨v, hv⟩ : s) ∈ X_t ∪ H_t) ∧
        ∃ v ∈ clauseVars c, ∃ hv : v ∈ s, (⟨v, hv⟩ : s) ∈ H_t := by
  classical
  simp [activeClauses]

private structure TDCompileResult (ι : Type*) (s : Finset ι) (X_t : Finset s) : Type _ where
  vtree : ExtVtree ι
  numOut : ℕ
  layers : StructuredLayers ι vtree numOut
  port : (X_t → Bool) → Fin numOut

private def TDCompileResult.Valid {ι : Type*} [DecidableEq ι] (φ : CNF ι) (s : Finset ι)
    (X_t H_t : Finset s) (k : ℕ) (R : TDCompileResult ι s X_t) : Prop :=
  R.vtree.IsValid ∧
  R.vtree.vars = H_t.map ⟨Subtype.val, Subtype.val_injective⟩ ∧
  R.layers.width ≤ 2 ^ (k + 1) ∧
  R.layers.IsDeterministic ∧
  ∀ (α : X_t → Bool) (σ : ι → Bool),
    R.layers.eval σ (R.port α) = true ↔
      ∀ c ∈ activeClauses φ s X_t H_t, evalBagClause s X_t α σ c = true

private def tdCompileBase {ι : Type*} (s : Finset ι) (X_t : Finset s) :
    TDCompileResult ι s X_t where
  vtree := .constLeaf
  numOut := 1
  layers := .constLeaf 1 (fun _ => true)
  port := fun _ => 0

private theorem tdCompileBase_valid {ι : Type*} [DecidableEq ι] (φ : CNF ι) (s : Finset ι)
    (X_t : Finset s) (k : ℕ) :
    (tdCompileBase s X_t).Valid φ s X_t ∅ k := by
  refine ⟨trivial, by simp [tdCompileBase], Nat.zero_le _, trivial, ?_⟩
  intro α σ
  simp only [tdCompileBase, StructuredLayers.eval_constLeaf, true_iff]
  intro c hc
  obtain ⟨_, _, _, _, hmem⟩ := mem_activeClauses.mp hc
  simp at hmem

private def tdCompileIntroduceSub {ι : Type*} {s : Finset ι} {X_sub X_t : Finset s}
    (R : TDCompileResult ι s X_sub) (res : (X_t → Bool) → (X_sub → Bool)) :
    TDCompileResult ι s X_t where
  vtree := R.vtree
  numOut := R.numOut
  layers := R.layers
  port := fun α => R.port (res α)

private theorem tdCompileIntroduceSub_valid {ι : Type*} [DecidableEq ι] {φ : CNF ι}
    {s : Finset ι} {X_sub X_t H : Finset s} (hsub : X_sub ⊆ X_t)
    (hnoEdge : ∀ c ∈ φ, (∃ u ∈ X_t, u ∉ X_sub ∧ u.1 ∈ clauseVars c) →
      ∀ v ∈ clauseVars c, ∀ hvs : v ∈ s, (⟨v, hvs⟩ : s) ∉ H)
    {k : ℕ} {R : TDCompileResult ι s X_sub} (hR : R.Valid φ s X_sub H k) :
    (tdCompileIntroduceSub R (fun α x => α ⟨x.1, hsub x.2⟩)).Valid φ s X_t H k := by
  rcases hR with ⟨hval, hvars, hwid, hdet, hev⟩
  refine ⟨hval, hvars, hwid, hdet, ?_⟩
  intro α σ
  dsimp only [tdCompileIntroduceSub]
  rw [hev]
  have hnot_u : ∀ c ∈ φ, (∃ v ∈ clauseVars c, ∃ hv : v ∈ s, (⟨v, hv⟩ : s) ∈ H) →
      ∀ u ∈ X_t, u ∉ X_sub → u.1 ∉ clauseVars c := by
    intro c hcφ ⟨v, hvcl, hvs, hvH⟩ u huXt huXsub hucl
    exact hnoEdge c hcφ ⟨u, huXt, huXsub, hucl⟩ v hvcl hvs hvH
  constructor
  · intro h c hc
    obtain ⟨hcφ, hcsub, hex⟩ := mem_activeClauses.mp hc
    have hnot := hnot_u c hcφ hex
    have hc_in : c ∈ activeClauses φ s X_sub H := by
      refine mem_activeClauses.mpr ⟨hcφ, fun v hv => ?_, hex⟩
      obtain ⟨hvs, hvU⟩ := hcsub v hv
      refine ⟨hvs, Finset.mem_union.mpr ?_⟩
      rcases Finset.mem_union.mp hvU with hXt | hH
      · by_cases hxs : (⟨v, hvs⟩ : s) ∈ X_sub
        · exact .inl hxs
        · exact absurd hv (hnot ⟨v, hvs⟩ hXt hxs)
      · exact .inr hH
    rw [evalBagClause_eq_of_subset_notMem hsub α σ hnot]
    exact h c hc_in
  · intro h c hc
    obtain ⟨hcφ, hcsub, hex⟩ := mem_activeClauses.mp hc
    have hnot := hnot_u c hcφ hex
    have hc_in : c ∈ activeClauses φ s X_t H := by
      refine mem_activeClauses.mpr ⟨hcφ, fun v hv => ?_, hex⟩
      obtain ⟨hvs, hvU⟩ := hcsub v hv
      exact ⟨hvs, Finset.mem_union.mpr ((Finset.mem_union.mp hvU).imp (fun h => hsub h) id)⟩
    have hc_eval := h c hc_in
    rwa [evalBagClause_eq_of_subset_notMem hsub α σ hnot] at hc_eval

private noncomputable def tdCompileForget {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {X_c X_t : Finset s} (u : s) (newly : Finset (Clause ι))
    (ext : (X_t → Bool) → Bool → (X_c → Bool))
    (R : TDCompileResult ι s X_c) : TDCompileResult ι s X_t :=
  let : DecidableEq (X_t → Bool) := Classical.decEq _
  let e := Fintype.equivFin (X_t → Bool)
  let numOr := Fintype.card (X_t → Bool)
  let numAnd := 2 * R.numOut
  let leftL : StructuredLayers ι (.leaf u.1) 2 := .leaf u.1 2 (fun i => decide (i.val = 1))
  let andIn : Fin numAnd → Fin 2 × Fin R.numOut := finProdFinEquiv.symm
  let orIn : Fin numOr → Finset (Fin numAnd) := fun q =>
    let α := e.symm q
    @Finset.univ (Fin numAnd) _ |>.filter fun a =>
      let b := decide ((andIn a).1.val = 1)
      (andIn a).2 = R.port (ext α b) ∧
        ∀ c ∈ newly, evalFixedBagClause s X_c (ext α b) c = true
  { vtree := .node (.leaf u.1) R.vtree
    numOut := numOr
    layers := .node leftL R.layers numOr numAnd andIn orIn
    port := e }

private theorem tdCompileForget_valid {ι : Type*} [DecidableEq ι] {φ : CNF ι} {s : Finset ι}
    {X_c X_t H_c H_t : Finset s} {u : s} {k : ℕ}
    (hXc : X_c = insert u X_t) (huXt : u ∉ X_t)
    (hHt : H_t = insert u H_c) (huHc : u ∉ H_c) (hXt_card : X_t.card ≤ k + 1)
    {R : TDCompileResult ι s X_c} (hR : R.Valid φ s X_c H_c k) :
    let : DecidablePred (fun c : Clause ι =>
      u.1 ∈ clauseVars c ∧ ∀ v ∈ clauseVars c, ∃ hv : v ∈ s, (⟨v, hv⟩ : s) ∈ X_c) :=
      Classical.decPred _
    let newly := φ.toFinset.filter fun c =>
      u.1 ∈ clauseVars c ∧ ∀ v ∈ clauseVars c, ∃ hv : v ∈ s, (⟨v, hv⟩ : s) ∈ X_c
    let ext : (X_t → Bool) → Bool → (X_c → Bool) := fun α b x =>
      if hx : x.1 = u then b else
        α ⟨x.1, (Finset.mem_insert.mp ((Finset.ext_iff.mp hXc x.1).mp x.2)).resolve_left hx⟩
    (tdCompileForget s u newly ext R).Valid φ s X_t H_t k := by
  classical
  intro _ newly ext
  rcases hR with ⟨hval, hvars, hwid, hdet, hev⟩
  have hnot_u_vars : u.1 ∉ R.vtree.vars := by
    rw [hvars]
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro x hx heq
    apply huHc
    convert hx
    exact Subtype.ext heq.symm
  have hdisj : Disjoint (ExtVtree.leaf u.1).vars R.vtree.vars :=
    Finset.disjoint_singleton_left.mpr hnot_u_vars
  have hval' : (ExtVtree.node (.leaf u.1) R.vtree).IsValid := ⟨trivial, hval, hdisj⟩
  have hvars' : (ExtVtree.node (.leaf u.1) R.vtree).vars =
      H_t.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp only [ExtVtree.vars_node, ExtVtree.vars_leaf, hvars, hHt, Finset.map_insert,
      Function.Embedding.coeFn_mk]
    exact Finset.insert_eq _ _
  have hnumOr : Fintype.card (X_t → Bool) ≤ 2 ^ (k + 1) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) hXt_card
  have hwid' : (tdCompileForget s u newly ext R).layers.width ≤ 2 ^ (k + 1) := by
    dsimp only [tdCompileForget]; rw [StructuredLayers.width_node, StructuredLayers.width_leaf]
    exact max_le hnumOr (max_le (Nat.zero_le _) hwid)
  have hdet' : (tdCompileForget s u newly ext R).layers.IsDeterministic := by
    dsimp only [tdCompileForget]
    refine ⟨trivial, hdet, ?_⟩
    intro g a₁ a₂ ha₁ ha₂ hne σ ⟨hl1, _, hl2, _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    simp only [StructuredLayers.eval_leaf, beq_iff_eq] at hl1 hl2
    have hfst : (finProdFinEquiv.symm a₁).1 = (finProdFinEquiv.symm a₂).1 :=
      fin2_eq_of_decide_eq (hl1.symm.trans hl2)
    have hsnd : (finProdFinEquiv.symm a₁).2 = (finProdFinEquiv.symm a₂).2 := by
      rw [ha₁.1, ha₂.1, hfst]
    exact hne (finProdFinEquiv.symm.injective (Prod.ext hfst hsnd))
  refine ⟨hval', hvars', hwid', hdet', ?_⟩
  intro α σ
  dsimp only [tdCompileForget]
  rw [StructuredLayers.eval_node_iff]
  have hunion : X_t ∪ H_t = X_c ∪ H_c := by
    ext v
    simp only [Finset.mem_union, hXc, hHt, Finset.mem_insert]
    tauto
  have hext_sig : ∀ c, evalBagClause s X_c (ext α (σ u.1)) σ c = evalBagClause s X_t α σ c :=
    fun c => evalBagClause_forget hXc huXt α σ c
  constructor
  · rintro ⟨a, ha, hl, hr⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at ha
    simp only [StructuredLayers.eval_leaf, beq_iff_eq] at hl
    have hb : decide ((finProdFinEquiv.symm a).1.val = 1) = σ u.1 := hl.symm
    rw [ha.1, hb, hev] at hr
    intro c hc
    obtain ⟨hcφ, hsub, hex⟩ := mem_activeClauses.mp hc
    rw [hunion] at hsub
    by_cases hexC : ∃ v ∈ clauseVars c, ∃ hv : v ∈ s, (⟨v, hv⟩ : s) ∈ H_c
    · have hcC : c ∈ activeClauses φ s X_c H_c := mem_activeClauses.mpr ⟨hcφ, hsub, hexC⟩
      rw [← hext_sig c]
      exact hr c hcC
    · obtain ⟨v, hvcl, hvs, hvHt⟩ := hex
      rw [hHt, Finset.mem_insert] at hvHt
      rcases hvHt with rfl | hvHc
      · have hXc_sub : ∀ w ∈ clauseVars c, ∃ hw : w ∈ s, (⟨w, hw⟩ : s) ∈ X_c := by
          intro w hwcl
          obtain ⟨hws, hwU⟩ := hsub w hwcl
          rcases Finset.mem_union.mp hwU with hwXc | hwHc
          · exact ⟨hws, hwXc⟩
          · exact absurd ⟨w, hwcl, hws, hwHc⟩ hexC
        have hc_new : c ∈ newly := by
          simp only [newly, Finset.mem_filter, List.mem_toFinset]
          exact ⟨hcφ, hvcl, hXc_sub⟩
        have hfix := ha.2 c hc_new
        rw [hb, ← evalBagClause_eq_evalFixedBagClause _ σ hXc_sub, hext_sig c] at hfix
        exact hfix
      · exact absurd ⟨v, hvcl, hvs, hvHc⟩ hexC
  · intro h
    let b : Bool := σ u.1
    let g1 : Fin 2 := if b then 1 else 0
    have hg1 : decide (g1.val = 1) = b := by cases hb : b <;> simp [g1, hb]
    let a := finProdFinEquiv (g1, R.port (ext α b))
    refine ⟨a, ?_, ?_, ?_⟩
    · simp only [a, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply, hg1]
      intro c hc_new
      simp only [newly, Finset.mem_filter, List.mem_toFinset] at hc_new
      obtain ⟨hcφ, hucl, hXc_sub⟩ := hc_new
      have hc_act : c ∈ activeClauses φ s X_t H_t := by
        refine mem_activeClauses.mpr ⟨hcφ, fun w hw => ?_, u.1, hucl, u.2,
          hHt ▸ Finset.mem_insert_self ..⟩
        obtain ⟨hws, hwXc⟩ := hXc_sub w hw
        exact ⟨hws, hunion ▸ Finset.mem_union_left _ hwXc⟩
      rw [← evalBagClause_eq_evalFixedBagClause _ σ hXc_sub, hext_sig c]
      exact h c hc_act
    · simp only [StructuredLayers.eval_leaf, beq_iff_eq, a, Equiv.symm_apply_apply, hg1, b]
    · simp only [a, Equiv.symm_apply_apply, hev]
      intro c hcC
      obtain ⟨hcφ, hsub, v, hvcl, hvs, hvHc⟩ := mem_activeClauses.mp hcC
      have hc_act : c ∈ activeClauses φ s X_t H_t :=
        mem_activeClauses.mpr ⟨hcφ, fun w hw => by
          obtain ⟨hws, hwU⟩ := hsub w hw; exact ⟨hws, hunion.symm ▸ hwU⟩,
          v, hvcl, hvs, hHt ▸ Finset.mem_insert_of_mem hvHc⟩
      rw [hext_sig c]
      exact h c hc_act

private def castTDResult {ι : Type*} {s : Finset ι} {X₁ X₂ : Finset s} (hX : X₁ = X₂)
    (R : TDCompileResult ι s X₁) : TDCompileResult ι s X₂ where
  vtree := R.vtree
  numOut := R.numOut
  layers := R.layers
  port := fun α => R.port (fun x => α ⟨x.1, hX ▸ x.2⟩)

private theorem castTDResult_valid {ι : Type*} [DecidableEq ι] {φ : CNF ι} {s : Finset ι}
    {X₁ X₂ H₁ H₂ : Finset s} {k : ℕ} (hX : X₁ = X₂) (hH : H₁ = H₂)
    {R : TDCompileResult ι s X₁} (hR : R.Valid φ s X₁ H₁ k) :
    (castTDResult hX R).Valid φ s X₂ H₂ k := by
  subst hX hH
  exact hR

private noncomputable def tdCompileForgetList {ι : Type*} [DecidableEq ι] (φ : CNF ι)
    (s : Finset ι) (k : ℕ) :
    (L : List s) → L.Nodup → (X_t H_t : Finset s) →
    L.toFinset ⊆ X_t → Disjoint L.toFinset H_t →
    (X_t.card ≤ k + 1) →
    (R : TDCompileResult ι s X_t) → R.Valid φ s X_t H_t k →
    { R' : TDCompileResult ι s (X_t \ L.toFinset) //
      R'.Valid φ s (X_t \ L.toFinset) (H_t ∪ L.toFinset) k }
  | [], _, X_t, H_t, _, _, _, R, hR =>
    ⟨castTDResult (by simp) R, castTDResult_valid (by simp) (by simp) hR⟩
  | u :: rest, hnd, X_t, H_t, hLsub, hdisj, hcard, R, hR => by
    obtain ⟨hu_not, hnd'⟩ := List.nodup_cons.mp hnd
    have huXt : u ∈ X_t := hLsub (by simp)
    have huHc : u ∉ H_t := Finset.disjoint_left.mp hdisj (by simp)
    let X₁ := X_t.erase u
    let H₁ := insert u H_t
    have hXc_ins : X_t = insert u X₁ := (Finset.insert_erase huXt).symm
    have huX1 : u ∉ X₁ := Finset.notMem_erase u X_t
    have hX1_card : X₁.card ≤ k + 1 := le_trans Finset.card_erase_le hcard
    let : DecidablePred (fun c : Clause ι =>
      u.1 ∈ clauseVars c ∧ ∀ v ∈ clauseVars c, ∃ hv : v ∈ s, (⟨v, hv⟩ : s) ∈ X_t) :=
      Classical.decPred _
    let newly := φ.toFinset.filter fun c =>
      u.1 ∈ clauseVars c ∧ ∀ v ∈ clauseVars c, ∃ hv : v ∈ s, (⟨v, hv⟩ : s) ∈ X_t
    let ext : (X₁ → Bool) → Bool → (X_t → Bool) := fun α b x =>
      if hx : x.1 = u then b else
        α ⟨x.1, (Finset.mem_insert.mp ((Finset.ext_iff.mp hXc_ins x.1).mp x.2)).resolve_left hx⟩
    have hR1 : (tdCompileForget s u newly ext R).Valid φ s X₁ H₁ k :=
      tdCompileForget_valid hXc_ins huX1 rfl huHc hX1_card hR
    have hsub1 : rest.toFinset ⊆ X₁ := fun w hw =>
      Finset.mem_erase.mpr ⟨fun heq => hu_not (heq ▸ (List.mem_toFinset.mp hw)),
        hLsub (by simpa using List.mem_cons_of_mem u (List.mem_toFinset.mp hw))⟩
    have hdisj1 : Disjoint rest.toFinset H₁ := Finset.disjoint_insert_right.mpr
      ⟨fun h => hu_not (List.mem_toFinset.mp h),
        hdisj.mono_left (fun w hw => by
          simpa using List.mem_cons_of_mem u (List.mem_toFinset.mp hw))⟩
    let res := tdCompileForgetList φ s k rest hnd' X₁ H₁ hsub1 hdisj1 hX1_card
      (tdCompileForget s u newly ext R) hR1
    have hXeq : X₁ \ rest.toFinset = X_t \ (u :: rest).toFinset := by
      ext w
      simp only [X₁, Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert]
      tauto
    have hHeq : H₁ ∪ rest.toFinset = H_t ∪ (u :: rest).toFinset := by
      ext w
      simp only [H₁, Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
      tauto
    exact ⟨castTDResult hXeq res.1, castTDResult_valid hXeq hHeq res.2⟩

private noncomputable def tdCompileJoin {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {X_c1 X_c2 X_t : Finset s}
    (R₁ : TDCompileResult ι s X_c1) (R₂ : TDCompileResult ι s X_c2)
    (r1 : (X_t → Bool) → (X_c1 → Bool)) (r2 : (X_t → Bool) → (X_c2 → Bool)) :
    TDCompileResult ι s X_t :=
  let : DecidableEq (X_t → Bool) := Classical.decEq _
  let e := Fintype.equivFin (X_t → Bool)
  let numOr := Fintype.card (X_t → Bool)
  let andIn : Fin numOr → Fin R₁.numOut × Fin R₂.numOut := fun q =>
    let α := e.symm q
    (R₁.port (r1 α), R₂.port (r2 α))
  let orIn : Fin numOr → Finset (Fin numOr) := fun q => {q}
  { vtree := .node R₁.vtree R₂.vtree
    numOut := numOr
    layers := .node R₁.layers R₂.layers numOr numOr andIn orIn
    port := e }

private theorem tdCompileJoin_valid {ι : Type*} [DecidableEq ι] {φ : CNF ι} {s : Finset ι}
    {X_t H_c1 H_c2 H_t : Finset s} {k : ℕ}
    (hHt : H_t = H_c1 ∪ H_c2) (hdisjH : Disjoint H_c1 H_c2)
    (hnoCross : ∀ c ∈ φ,
      ¬ ((∃ v ∈ clauseVars c, ∃ hv : v ∈ s, (⟨v, hv⟩ : s) ∈ H_c1) ∧
         (∃ v ∈ clauseVars c, ∃ hv : v ∈ s, (⟨v, hv⟩ : s) ∈ H_c2)))
    (hXt_card : X_t.card ≤ k + 1)
    {R₁ : TDCompileResult ι s X_t} (hR₁ : R₁.Valid φ s X_t H_c1 k)
    {R₂ : TDCompileResult ι s X_t} (hR₂ : R₂.Valid φ s X_t H_c2 k) :
    (tdCompileJoin R₁ R₂ id id).Valid φ s X_t H_t k := by
  classical
  rcases hR₁ with ⟨hv1, hvs1, hw1, hd1, he1⟩
  rcases hR₂ with ⟨hv2, hvs2, hw2, hd2, he2⟩
  have hdisj_v : Disjoint R₁.vtree.vars R₂.vtree.vars := by
    rw [hvs1, hvs2, Finset.disjoint_left]
    intro v hv1m hv2m
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hv1m hv2m
    obtain ⟨x₁, hx₁, rfl⟩ := hv1m
    obtain ⟨x₂, hx₂, heq⟩ := hv2m
    have hxeq : x₂ = x₁ := Subtype.ext heq
    exact Finset.disjoint_left.mp hdisjH hx₁ (hxeq ▸ hx₂)
  have hvars' : (ExtVtree.node R₁.vtree R₂.vtree).vars =
      H_t.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp only [ExtVtree.vars_node, hvs1, hvs2, hHt, Finset.map_union]
  have hnumOr : Fintype.card (X_t → Bool) ≤ 2 ^ (k + 1) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) hXt_card
  have hw' : (tdCompileJoin R₁ R₂ id id).layers.width ≤ 2 ^ (k + 1) :=
    max_le hnumOr (max_le hw1 hw2)
  have hd' : (tdCompileJoin R₁ R₂ id id).layers.IsDeterministic := by
    dsimp only [tdCompileJoin]
    refine ⟨hd1, hd2, fun g a₁ a₂ ha₁ ha₂ hne _ _ => ?_⟩
    simp only [Finset.mem_singleton] at ha₁ ha₂
    exact hne (ha₁.trans ha₂.symm)
  refine ⟨⟨hv1, hv2, hdisj_v⟩, hvars', hw', hd', ?_⟩
  intro α σ
  dsimp only [tdCompileJoin]
  rw [StructuredLayers.eval_node_iff]
  simp only [Finset.mem_singleton, exists_eq_left, Equiv.symm_apply_apply, id_eq, he1, he2]
  have hsub1 : ∀ c ∈ activeClauses φ s X_t H_c1, c ∈ activeClauses φ s X_t H_t := by
    intro c hc
    obtain ⟨hcφ, hsub, v, hvcl, hvs, hvH⟩ := mem_activeClauses.mp hc
    refine mem_activeClauses.mpr ⟨hcφ, fun w hw => ?_, v, hvcl, hvs,
      hHt ▸ Finset.mem_union_left _ hvH⟩
    obtain ⟨hws, hwU⟩ := hsub w hw
    exact ⟨hws, by
      rw [hHt]
      rcases Finset.mem_union.mp hwU with h | h
      exacts [Finset.mem_union_left _ h, Finset.mem_union_right _ (Finset.mem_union_left _ h)]⟩
  have hsub2 : ∀ c ∈ activeClauses φ s X_t H_c2, c ∈ activeClauses φ s X_t H_t := by
    intro c hc
    obtain ⟨hcφ, hsub, v, hvcl, hvs, hvH⟩ := mem_activeClauses.mp hc
    refine mem_activeClauses.mpr ⟨hcφ, fun w hw => ?_, v, hvcl, hvs,
      hHt ▸ Finset.mem_union_right _ hvH⟩
    obtain ⟨hws, hwU⟩ := hsub w hw
    exact ⟨hws, by
      rw [hHt]
      rcases Finset.mem_union.mp hwU with h | h
      exacts [Finset.mem_union_left _ h, Finset.mem_union_right _ (Finset.mem_union_right _ h)]⟩
  constructor
  · rintro ⟨h1, h2⟩ c hc
    obtain ⟨hcφ, hsub, v, hvcl, hvs, hvHt⟩ := mem_activeClauses.mp hc
    rw [hHt, Finset.mem_union] at hvHt
    rcases hvHt with hv1 | hv2
    · have hc1 : c ∈ activeClauses φ s X_t H_c1 := by
        refine mem_activeClauses.mpr ⟨hcφ, fun w hw => ?_, v, hvcl, hvs, hv1⟩
        obtain ⟨hws, hwU⟩ := hsub w hw
        rw [hHt, Finset.mem_union, Finset.mem_union] at hwU
        rcases hwU with hwX | hw1 | hw2
        · exact ⟨hws, Finset.mem_union_left _ hwX⟩
        · exact ⟨hws, Finset.mem_union_right _ hw1⟩
        · exact absurd ⟨⟨v, hvcl, hvs, hv1⟩, ⟨w, hw, hws, hw2⟩⟩ (hnoCross c hcφ)
      exact h1 c hc1
    · have hc2 : c ∈ activeClauses φ s X_t H_c2 := by
        refine mem_activeClauses.mpr ⟨hcφ, fun w hw => ?_, v, hvcl, hvs, hv2⟩
        obtain ⟨hws, hwU⟩ := hsub w hw
        rw [hHt, Finset.mem_union, Finset.mem_union] at hwU
        rcases hwU with hwX | hw1 | hw2
        · exact ⟨hws, Finset.mem_union_left _ hwX⟩
        · exact absurd ⟨⟨w, hw, hws, hw1⟩, ⟨v, hvcl, hvs, hv2⟩⟩ (hnoCross c hcφ)
        · exact ⟨hws, Finset.mem_union_right _ hw2⟩
      exact h2 c hc2
  · intro h
    exact ⟨fun c hc => h c (hsub1 c hc), fun c hc => h c (hsub2 c hc)⟩

private noncomputable def twSectorFinset {N : ℕ} {T : SimpleGraph (Fin N)}
    (hT : T.IsTree) (r t : Fin N) : Finset (Fin N) :=
  @Finset.filter (Fin N) (fun x => x ∈ hT.sector r t) (Classical.decPred _) Finset.univ

private theorem twSectorFinset_card_lt {N : ℕ} {T : SimpleGraph (Fin N)}
    (hT : T.IsTree) {r t c : Fin N} (hc : hT.IsChild r t c) :
    (twSectorFinset hT r c).card < (twSectorFinset hT r t).card := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨t, ?_, ?_⟩
    · simp only [twSectorFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hT.self_mem_sector r t
    · simp only [twSectorFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hT.notMem_sector_of_isChild hc
  · intro x hx
    simp only [twSectorFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hT.isAncestor_trans hc.isAncestor hx

private theorem mem_foldl_union {α β : Type*} [DecidableEq β]
    (f : α → Finset β) (init : Finset β) (l : List α) (x : β) :
    x ∈ l.foldl (fun acc a => acc ∪ f a) init ↔ x ∈ init ∨ ∃ a ∈ l, x ∈ f a := by
  induction l generalizing init with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨a, ha, hx⟩)
      · exact .inl h
      · exact .inr ⟨d, .inl rfl, h⟩
      · exact .inr ⟨a, .inr ha, hx⟩
    · rintro (h | ⟨a, rfl | ha, hx⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr hx)
      · exact .inr ⟨a, ha, hx⟩

private noncomputable def compileTDChildren {ι : Type*} [DecidableEq ι] (φ : CNF ι)
    (N : ℕ) (T : SimpleGraph (Fin N)) (X : Fin N → Set (cnfVars φ : Set ι))
    (r : Fin N) (k : ℕ)
    (hTD : ((primalGraph φ).induce (cnfVars φ : Set ι)).IsTreeDecompositionOfWidthLe T X k)
    (t : Fin N)
    (compileChild : ∀ c : Fin N, hTD.1.isTree.IsChild r t c →
      { R : TDCompileResult ι (cnfVars φ) (@Set.toFinset _ (X c) (Fintype.ofFinite _)) //
        R.Valid φ (cnfVars φ) (@Set.toFinset _ (X c) (Fintype.ofFinite _))
          (@Set.toFinset _ (twBelowBagSet hTD.1.isTree r X c) (Fintype.ofFinite _)) k }) :
    (cs : List (Fin N)) → (∀ c ∈ cs, hTD.1.isTree.IsChild r t c) → cs.Nodup →
    let X_t := @Set.toFinset _ (X t) (Fintype.ofFinite _)
    let H_cs := cs.foldl (fun acc c =>
      acc ∪ ((@Set.toFinset _ (twBelowBagSet hTD.1.isTree r X c) (Fintype.ofFinite _)) ∪
        ((@Set.toFinset _ (X c) (Fintype.ofFinite _)) \ X_t))) ∅
    { R : TDCompileResult ι (cnfVars φ) X_t // R.Valid φ (cnfVars φ) X_t H_cs k }
  | [], _, _ => ⟨tdCompileBase (cnfVars φ) _, tdCompileBase_valid φ (cnfVars φ) _ k⟩
  | c :: rest, hcs, hnd => by
    classical
    let s := (cnfVars φ : Set ι)
    let G := (primalGraph φ).induce s
    have hT := hTD.1.isTree
    let X_t := @Set.toFinset _ (X t) (Fintype.ofFinite _)
    let X_c := @Set.toFinset _ (X c) (Fintype.ofFinite _)
    let H_c := @Set.toFinset _ (twBelowBagSet hT r X c) (Fintype.ofFinite _)
    obtain ⟨hc_not, hnd'⟩ := List.nodup_cons.mp hnd
    have hc_child : hT.IsChild r t c := hcs c (List.mem_cons_self ..)
    have hXt_card : X_t.card ≤ k + 1 := by
      have hnc := (hTD.2 t).2
      rwa [← Set.ncard_coe_finset, Set.coe_toFinset]
    have hXc_card : X_c.card ≤ k + 1 := by
      have hnc := (hTD.2 c).2
      rwa [← Set.ncard_coe_finset, Set.coe_toFinset]
    let resC := compileChild c hc_child
    let fg := X_c \ X_t
    have hfg_toFinset : fg.toList.toFinset = fg := by ext x; simp
    have hfg_sub : fg.toList.toFinset ⊆ X_c := by
      rw [hfg_toFinset]; exact Finset.sdiff_subset
    have hfg_disj : Disjoint fg.toList.toFinset H_c := by
      rw [hfg_toFinset, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [H_c, Set.mem_toFinset, mem_twBelowBagSet_iff] at hx2
      have hxXc : x ∈ X_c := (Finset.mem_sdiff.mp hx1).1
      exact hx2.2 (by simpa [X_c] using hxXc)
    let resF := tdCompileForgetList φ (cnfVars φ) k fg.toList (Finset.nodup_toList _) X_c H_c
      hfg_sub hfg_disj hXc_card resC.1 resC.2
    have hsub_Xt : X_c \ fg.toList.toFinset ⊆ X_t := by
      rw [hfg_toFinset]
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_sdiff] at hx
      by_contra hxt
      exact hx.2 ⟨hx.1, hxt⟩
    have hnoEdge_c : ∀ cl ∈ φ,
        (∃ u ∈ X_t, u ∉ X_c \ fg.toList.toFinset ∧ u.1 ∈ clauseVars cl) →
        ∀ v ∈ clauseVars cl, ∀ hvs : v ∈ cnfVars φ,
          (⟨v, hvs⟩ : s) ∉ H_c ∪ fg.toList.toFinset := by
      intro cl hcl ⟨u, huXt, hunot, hucl⟩ v hvcl hvs hvHC
      rw [hfg_toFinset] at hunot hvHC
      have hu_nXc : u ∉ X_c := fun h => hunot (Finset.mem_sdiff.mpr ⟨h, by
        rw [Finset.mem_sdiff]; exact fun h2 => h2.2 huXt⟩)
      have hv_sec : ∃ sb ∈ hT.sector r c, (⟨v, hvs⟩ : s) ∈ X sb := by
        rw [Finset.mem_union, Finset.mem_sdiff] at hvHC
        rcases hvHC with hvHc | ⟨hvXc, _⟩
        · simp only [H_c, Set.mem_toFinset, mem_twBelowBagSet_iff] at hvHc
          exact ⟨hvHc.1.choose, hvHc.1.choose_spec.1, hvHc.1.choose_spec.2.2⟩
        · exact ⟨c, hT.self_mem_sector r c, by simpa [X_c] using hvXc⟩
      have hv_nXt : (⟨v, hvs⟩ : s) ∉ X t := by
        rw [Finset.mem_union, Finset.mem_sdiff] at hvHC
        rcases hvHC with hvHc | ⟨_, hv_nXt⟩
        · simp only [H_c, Set.mem_toFinset, mem_twBelowBagSet_iff] at hvHc
          obtain ⟨sb, hsbc, -, hvsb⟩ := hvHc.1
          intro hvt
          have hc_path : c ∈ (hT.uniquePath sb t).support :=
            mem_uniquePath_of_mem_sector_notMem_sector hT hsbc
              (hT.notMem_sector_of_isChild hc_child)
          exact hvHc.2 ((hT.preconnected_induce_iff_forall_isPath_subset.mp
            (hTD.1.preconnected_fiber ⟨v, hvs⟩)) hvsb hvt (hT.uniquePath_isPath sb t) hc_path)
        · simpa [X_t] using hv_nXt
      have hcl_clique : G.IsClique {x : s | x.1 ∈ clauseVars cl} := fun a ha b hb hab =>
        clauseVars_isClique_primalGraph hcl ha hb (fun h => hab (Subtype.ext h))
      obtain ⟨sb, hsb⟩ := hTD.1.exists_subset_bag_of_isClique (Set.toFinite _) hcl_clique
      have hsb_sec : sb ∈ hT.sector r c :=
        mem_sector_of_mem_sector_child hTD.1 hc_child hv_sec hv_nXt (hsb hvcl)
      have hc_path : c ∈ (hT.uniquePath sb t).support :=
        mem_uniquePath_of_mem_sector_notMem_sector hT hsb_sec (hT.notMem_sector_of_isChild hc_child)
      have hu_t : u ∈ X t := by simpa [X_t] using huXt
      have hu_c : u ∈ X c := (hT.preconnected_induce_iff_forall_isPath_subset.mp
        (hTD.1.preconnected_fiber u)) (hsb hucl) hu_t (hT.uniquePath_isPath sb t) hc_path
      exact hu_nXc (by simpa [X_c] using hu_c)
    let resI := tdCompileIntroduceSub resF.1 (fun α x => α ⟨x.1, hsub_Xt x.2⟩)
    have hresI : resI.Valid φ (cnfVars φ) X_t (H_c ∪ fg.toList.toFinset) k :=
      tdCompileIntroduceSub_valid hsub_Xt hnoEdge_c resF.2
    let restRes := compileTDChildren φ N T X r k hTD t compileChild rest
      (fun d hd => hcs d (List.mem_cons_of_mem c hd)) hnd'
    let H₁ := H_c ∪ fg
    rw [hfg_toFinset] at hresI
    let fStep : Fin N → Finset s := fun d =>
      (@Set.toFinset _ (twBelowBagSet hT r X d) (Fintype.ofFinite _)) ∪
        ((@Set.toFinset _ (X d) (Fintype.ofFinite _)) \ X_t)
    let H_rest := rest.foldl (fun acc d => acc ∪ fStep d) ∅
    have hH_foldl_eq : (c :: rest).foldl (fun acc d => acc ∪ fStep d) ∅ = H₁ ∪ H_rest := by
      ext x
      simp only [H_rest, H₁, fStep, H_c, fg, X_c, Finset.mem_union, mem_foldl_union,
        Finset.notMem_empty, false_or, List.mem_cons]
      constructor
      · rintro ⟨d, rfl | hd, hxd⟩
        · exact .inl hxd
        · exact .inr ⟨d, hd, hxd⟩
      · rintro (h | ⟨d, hd, hxd⟩)
        · exact ⟨c, .inl rfl, h⟩
        · exact ⟨d, .inr hd, hxd⟩
    have hdisj_H : Disjoint H₁ H_rest := by
      rw [Finset.disjoint_left]
      intro x hx1 hxR
      rw [mem_foldl_union] at hxR
      rcases hxR with hx_empty | ⟨d, hd, hxd⟩
      · exact (Finset.notMem_empty _ hx_empty).elim
      · have hd_child : hT.IsChild r t d := hcs d (List.mem_cons_of_mem c hd)
        have hcd_ne : c ≠ d := fun heq => hc_not (heq ▸ hd)
        have hx_sec_c : ∃ sb ∈ hT.sector r c, x ∈ X sb := by
          rcases Finset.mem_union.mp hx1 with h1 | h1
          · simp only [H_c, Set.mem_toFinset, mem_twBelowBagSet_iff] at h1
            exact ⟨h1.1.choose, h1.1.choose_spec.1, h1.1.choose_spec.2.2⟩
          · exact ⟨c, hT.self_mem_sector r c, by simpa [X_c, fg] using (Finset.mem_sdiff.mp h1).1⟩
        have hx_sec_d : ∃ sb ∈ hT.sector r d, x ∈ X sb := by
          rcases Finset.mem_union.mp hxd with h1 | h1
          · simp only [Set.mem_toFinset, mem_twBelowBagSet_iff] at h1
            exact ⟨h1.1.choose, h1.1.choose_spec.1, h1.1.choose_spec.2.2⟩
          · exact ⟨d, hT.self_mem_sector r d, by simpa using (Finset.mem_sdiff.mp h1).1⟩
        have hx_nXt : x ∉ X t := by
          rcases Finset.mem_union.mp hx1 with h1 | h1
          · simp only [H_c, Set.mem_toFinset, mem_twBelowBagSet_iff] at h1
            obtain ⟨sb, hsbc, -, hvsb⟩ := h1.1
            intro hxt
            have hc_path := mem_uniquePath_of_mem_sector_notMem_sector hT hsbc
              (hT.notMem_sector_of_isChild hc_child)
            exact h1.2 ((hT.preconnected_induce_iff_forall_isPath_subset.mp
              (hTD.1.preconnected_fiber x)) hvsb hxt (hT.uniquePath_isPath sb t) hc_path)
          · simpa [X_t, fg] using (Finset.mem_sdiff.mp h1).2
        obtain ⟨sb_d, hsb_d, hxsb_d⟩ := hx_sec_d
        have hsb_d_in_c : sb_d ∈ hT.sector r c :=
          mem_sector_of_mem_sector_child hTD.1 hc_child hx_sec_c hx_nXt hxsb_d
        exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc_child hd_child hcd_ne)
          hsb_d_in_c hsb_d
    have hnoCross : ∀ cl ∈ φ,
        ¬ ((∃ v ∈ clauseVars cl, ∃ hv : v ∈ cnfVars φ, (⟨v, hv⟩ : s) ∈ H₁) ∧
           (∃ v ∈ clauseVars cl, ∃ hv : v ∈ cnfVars φ, (⟨v, hv⟩ : s) ∈ H_rest)) := by
      intro cl hcl ⟨⟨v₁, hv1, hv1s, hmem1⟩, ⟨v₂, hv2, hv2s, hmem2⟩⟩
      rw [mem_foldl_union] at hmem2
      rcases hmem2 with hemp | ⟨d, hd, hxd⟩
      · exact (Finset.notMem_empty _ hemp).elim
      · have hd_child : hT.IsChild r t d := hcs d (List.mem_cons_of_mem c hd)
        have hcd_ne : c ≠ d := fun heq => hc_not (heq ▸ hd)
        have hv1_sec : ∃ sb ∈ hT.sector r c, (⟨v₁, hv1s⟩ : s) ∈ X sb := by
          rcases Finset.mem_union.mp hmem1 with h1 | h1
          · simp only [H_c, Set.mem_toFinset, mem_twBelowBagSet_iff] at h1
            exact ⟨h1.1.choose, h1.1.choose_spec.1, h1.1.choose_spec.2.2⟩
          · exact ⟨c, hT.self_mem_sector r c, by simpa [X_c, fg] using (Finset.mem_sdiff.mp h1).1⟩
        have hv2_sec : ∃ sb ∈ hT.sector r d, (⟨v₂, hv2s⟩ : s) ∈ X sb := by
          rcases Finset.mem_union.mp hxd with h1 | h1
          · simp only [Set.mem_toFinset, mem_twBelowBagSet_iff] at h1
            exact ⟨h1.1.choose, h1.1.choose_spec.1, h1.1.choose_spec.2.2⟩
          · exact ⟨d, hT.self_mem_sector r d, by simpa using (Finset.mem_sdiff.mp h1).1⟩
        have hv1_nXt : (⟨v₁, hv1s⟩ : s) ∉ X t := by
          rcases Finset.mem_union.mp hmem1 with h1 | h1
          · simp only [H_c, Set.mem_toFinset, mem_twBelowBagSet_iff] at h1
            obtain ⟨sb, hsbc, -, hvsb⟩ := h1.1
            intro hxt
            have hc_path := mem_uniquePath_of_mem_sector_notMem_sector hT hsbc
              (hT.notMem_sector_of_isChild hc_child)
            exact h1.2 ((hT.preconnected_induce_iff_forall_isPath_subset.mp
              (hTD.1.preconnected_fiber ⟨v₁, hv1s⟩)) hvsb hxt (hT.uniquePath_isPath sb t) hc_path)
          · simpa [X_t, fg] using (Finset.mem_sdiff.mp h1).2
        have hv2_nXt : (⟨v₂, hv2s⟩ : s) ∉ X t := by
          rcases Finset.mem_union.mp hxd with h1 | h1
          · simp only [Set.mem_toFinset, mem_twBelowBagSet_iff] at h1
            obtain ⟨sb, hsbd, -, hvsb⟩ := h1.1
            intro hxt
            have hd_path := mem_uniquePath_of_mem_sector_notMem_sector hT hsbd
              (hT.notMem_sector_of_isChild hd_child)
            exact h1.2 ((hT.preconnected_induce_iff_forall_isPath_subset.mp
              (hTD.1.preconnected_fiber ⟨v₂, hv2s⟩)) hvsb hxt (hT.uniquePath_isPath sb t) hd_path)
          · simpa [X_t] using (Finset.mem_sdiff.mp h1).2
        have hcl_clique : G.IsClique {x : s | x.1 ∈ clauseVars cl} := fun a ha b hb hab =>
          clauseVars_isClique_primalGraph hcl ha hb (fun h => hab (Subtype.ext h))
        obtain ⟨sb, hsb⟩ := hTD.1.exists_subset_bag_of_isClique (Set.toFinite _) hcl_clique
        have hsb_c := mem_sector_of_mem_sector_child hTD.1 hc_child hv1_sec hv1_nXt (hsb hv1)
        have hsb_d := mem_sector_of_mem_sector_child hTD.1 hd_child hv2_sec hv2_nXt (hsb hv2)
        exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc_child hd_child hcd_ne)
          hsb_c hsb_d
    exact ⟨tdCompileJoin resI restRes.1 id id,
      tdCompileJoin_valid hH_foldl_eq hdisj_H hnoCross hXt_card hresI restRes.2⟩

private noncomputable def compileArbitraryTDNode {ι : Type*} [DecidableEq ι] (φ : CNF ι)
    (N : ℕ) (T : SimpleGraph (Fin N)) (X : Fin N → Set (cnfVars φ : Set ι))
    (r : Fin N) (k : ℕ)
    (hTD : ((primalGraph φ).induce (cnfVars φ : Set ι)).IsTreeDecompositionOfWidthLe T X k) :
    (m : ℕ) → (t : Fin N) → (hm : (twSectorFinset hTD.1.isTree r t).card ≤ m) →
      { R : TDCompileResult ι (cnfVars φ) (@Set.toFinset _ (X t) (Fintype.ofFinite _)) //
        R.Valid φ (cnfVars φ) (@Set.toFinset _ (X t) (Fintype.ofFinite _))
          (@Set.toFinset _ (twBelowBagSet hTD.1.isTree r X t) (Fintype.ofFinite _)) k }
  | 0, t, hm => by
    exfalso
    have hpos : 0 < (twSectorFinset hTD.1.isTree r t).card := by
      classical
      exact Finset.card_pos.mpr ⟨t, by simp [twSectorFinset]⟩
    omega
  | m + 1, t, hm => by
    classical
    have hT := hTD.1.isTree
    let cs := (hT.childrenFinset r t).toList
    have hcs : ∀ c ∈ cs, hT.IsChild r t c := fun c hc =>
      hT.mem_childrenFinset_iff.mp (Finset.mem_toList.mp hc)
    let compileChild : ∀ c : Fin N, hT.IsChild r t c →
        { R : TDCompileResult ι (cnfVars φ) (@Set.toFinset _ (X c) (Fintype.ofFinite _)) //
          R.Valid φ (cnfVars φ) (@Set.toFinset _ (X c) (Fintype.ofFinite _))
            (@Set.toFinset _ (twBelowBagSet hT r X c) (Fintype.ofFinite _)) k } :=
      fun c hc =>
        compileArbitraryTDNode φ N T X r k hTD m c
          (Nat.lt_succ_iff.mp (lt_of_lt_of_le (twSectorFinset_card_lt hT hc) hm))
    let res := compileTDChildren φ N T X r k hTD t compileChild cs hcs (Finset.nodup_toList _)
    have hHeq : cs.foldl (fun acc c =>
        acc ∪ ((@Set.toFinset _ (twBelowBagSet hT r X c) (Fintype.ofFinite _)) ∪
          ((@Set.toFinset _ (X c) (Fintype.ofFinite _)) \
            @Set.toFinset _ (X t) (Fintype.ofFinite _)))) ∅ =
        @Set.toFinset _ (twBelowBagSet hT r X t) (Fintype.ofFinite _) := by
      ext x
      rw [mem_foldl_union]
      simp only [Finset.notMem_empty, false_or, Finset.mem_union, Finset.mem_sdiff,
        Set.mem_toFinset, mem_twBelowBagSet_iff, cs, Finset.mem_toList,
        hT.mem_childrenFinset_iff]
      constructor
      · rintro ⟨c, hc_ch, hbelow | ⟨hxc, hnxt⟩⟩
        · obtain ⟨⟨s, hsc, -, hxs⟩, hxnc⟩ := hbelow
          refine ⟨⟨s, hT.isAncestor_trans hc_ch.isAncestor hsc, ?_, hxs⟩, ?_⟩
          · intro heq; subst heq; exact hT.notMem_sector_of_isChild hc_ch hsc
          · intro hxt
            have hc_path := mem_uniquePath_of_mem_sector_notMem_sector hT hsc
              (hT.notMem_sector_of_isChild hc_ch)
            exact hxnc ((hT.preconnected_induce_iff_forall_isPath_subset.mp
              (hTD.1.preconnected_fiber x)) hxs hxt (hT.uniquePath_isPath s t) hc_path)
        · exact ⟨⟨c, hc_ch.isAncestor, hc_ch.ne.symm, hxc⟩, hnxt⟩
      · rintro ⟨⟨s, hst, hsne, hxs⟩, hnxt⟩
        obtain ⟨c, ⟨hc_ch, hsc⟩, -⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := r)).mp ⟨hst, hsne⟩
        refine ⟨c, hc_ch, ?_⟩
        by_cases hxc : x ∈ X c
        · exact .inr ⟨hxc, hnxt⟩
        · exact .inl ⟨⟨s, hsc, fun heq => hxc (heq ▸ hxs), hxs⟩, hxc⟩
    exact ⟨res.1, hHeq ▸ res.2⟩

private def falseVtreeOfList {ι : Type*} : (xs : List ι) → 2 ≤ xs.length → ExtVtree ι
  | [], h => absurd h (by simp)
  | [_], h => absurd h (by simp)
  | [x, y], _ => .node (.leaf x) (.leaf y)
  | x :: y :: z :: rest, _ => .node (.leaf x) (falseVtreeOfList (y :: z :: rest) (by simp))

private theorem vars_falseVtreeOfList {ι : Type*} [DecidableEq ι] :
    (xs : List ι) → (h : 2 ≤ xs.length) → (falseVtreeOfList xs h).vars = xs.toFinset
  | [], h => absurd h (by simp)
  | [_], h => absurd h (by simp)
  | [x, y], _ => by simp [falseVtreeOfList, ExtVtree.vars]
  | x :: y :: z :: rest, _ => by
    simp only [falseVtreeOfList, ExtVtree.vars]
    rw [vars_falseVtreeOfList (y :: z :: rest) (by simp)]
    ext w
    simp
    tauto

private theorem isValid_falseVtreeOfList {ι : Type*} [DecidableEq ι] :
    (xs : List ι) → xs.Nodup → (h : 2 ≤ xs.length) → (falseVtreeOfList xs h).IsValid
  | [], _, h => absurd h (by simp)
  | [_], _, h => absurd h (by simp)
  | [x, y], hnd, _ => by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
    exact ⟨trivial, trivial, Finset.disjoint_singleton.mpr hnd.1⟩
  | x :: y :: z :: rest, hnd, _ => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    refine ⟨trivial, isValid_falseVtreeOfList (y :: z :: rest) hnd' (by simp), ?_⟩
    rw [vars_falseVtreeOfList (y :: z :: rest) (by simp)]
    exact Finset.disjoint_singleton_left.mpr (by simpa using hx)

private theorem isNonExtended_falseVtreeOfList {ι : Type*} :
    (xs : List ι) → (h : 2 ≤ xs.length) → (falseVtreeOfList xs h).IsNonExtended
  | [], h => absurd h (by simp)
  | [_], h => absurd h (by simp)
  | [_, _], _ => ⟨trivial, trivial⟩
  | _ :: y :: z :: rest, _ => ⟨trivial, isNonExtended_falseVtreeOfList (y :: z :: rest) (by simp)⟩

private def falseLayersOfList {ι : Type*} :
    (xs : List ι) → (h : 2 ≤ xs.length) → StructuredLayers ι (falseVtreeOfList xs h) 1
  | [], h => absurd h (by simp)
  | [_], h => absurd h (by simp)
  | [x, y], _ =>
    .node (.leaf x 1 (fun _ => true)) (.leaf y 1 (fun _ => true)) 1 0 Fin.elim0 (fun _ => ∅)
  | x :: y :: z :: rest, _ =>
    .node (.leaf x 1 (fun _ => true)) (falseLayersOfList (y :: z :: rest) (by simp))
      1 0 Fin.elim0 (fun _ => ∅)

private theorem width_falseLayersOfList {ι : Type*} :
    (xs : List ι) → (h : 2 ≤ xs.length) → (falseLayersOfList xs h).width = 1
  | [], h => absurd h (by simp)
  | [_], h => absurd h (by simp)
  | [_, _], _ => rfl
  | _ :: y :: z :: rest, _ => by
    simp only [falseLayersOfList, StructuredLayers.width]
    rw [width_falseLayersOfList (y :: z :: rest) (by simp)]
    rfl

private theorem isDeterministic_falseLayersOfList {ι : Type*} :
    (xs : List ι) → (h : 2 ≤ xs.length) → (falseLayersOfList xs h).IsDeterministic
  | [], h => absurd h (by simp)
  | [_], h => absurd h (by simp)
  | [_, _], _ => ⟨trivial, trivial, fun _ _ _ ha => by simp at ha⟩
  | _ :: y :: z :: rest, _ =>
    ⟨trivial, isDeterministic_falseLayersOfList (y :: z :: rest) (by simp),
      fun _ _ _ ha => by simp at ha⟩

private theorem eval_falseLayersOfList {ι : Type*} :
    (xs : List ι) → (h : 2 ≤ xs.length) → (σ : ι → Bool) →
      (falseLayersOfList xs h).eval σ 0 = false
  | [], h, _ => absurd h (by simp)
  | [_], h, _ => absurd h (by simp)
  | [_, _], _, _ => by simp [falseLayersOfList, StructuredLayers.eval]
  | _ :: y :: z :: rest, _, _ => by simp [falseLayersOfList, StructuredLayers.eval]

private noncomputable def compileNonEmptyTD {ι : Type*} [DecidableEq ι] (φ : CNF ι)
    (hnil : [] ∉ φ) (k : ℕ) (htw : (primalGraph φ).HasTreewidthLe k) :
    { D : CompleteStructuredDNNF ι //
      D.IsDeterministic ∧ D.width ≤ 2 ^ (k + 1) ∧ D.vtree.vars = cnfVars φ ∧
        (2 ≤ (cnfVars φ).card → D.vtree.IsNonExtended) ∧
        ∀ σ, D.eval σ = true ↔ ∀ c ∈ φ, c.eval σ = true } := by
  classical
  let s : Set ι := (cnfVars φ : Set ι)
  let htw_ind := hasTreewidthLe_induce htw s
  let N := Classical.choose htw_ind
  let h1 := Classical.choose_spec htw_ind
  let T := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let X := Classical.choose h2
  let hTD := Classical.choose_spec h2
  let r : Fin N := Classical.choice hTD.1.isTree.connected.nonempty
  let hT := hTD.1.isTree
  let resR := compileArbitraryTDNode φ N T X r k hTD
    (twSectorFinset hT r r).card r le_rfl
  let X_r := @Set.toFinset _ (X r) (Fintype.ofFinite _)
  let H_r := @Set.toFinset _ (twBelowBagSet hT r X r) (Fintype.ofFinite _)
  have hXr_card : X_r.card ≤ k + 1 := by
    have hnc := (hTD.2 r).2
    rwa [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hdisj_r : Disjoint X_r.toList.toFinset H_r := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [List.mem_toFinset] at hx1
    simp only [H_r, Set.mem_toFinset, mem_twBelowBagSet_iff] at hx2
    exact hx2.2 (by simpa [X_r] using hx1)
  let resAll := tdCompileForgetList φ (cnfVars φ) k X_r.toList (Finset.nodup_toList _)
    X_r H_r (fun x hx => by simpa using hx) hdisj_r hXr_card resR.1 resR.2
  have hXemp : X_r \ X_r.toList.toFinset = ∅ := by ext x; simp
  have hHun : H_r ∪ X_r.toList.toFinset = Finset.univ := by
    ext x
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_univ, iff_true, H_r, X_r,
      Set.mem_toFinset, mem_twBelowBagSet_iff]
    by_cases hxr : x ∈ X r
    · exact .inr (by simpa [X_r] using hxr)
    · refine .inl ⟨?_, hxr⟩
      obtain ⟨s₀, hs₀⟩ := hTD.1.exists_mem_of_vertex x
      exact ⟨s₀, hT.isAncestor_root r s₀, fun heq => hxr (heq ▸ hs₀), hs₀⟩
  let raw : CompleteStructuredDNNF ι :=
    { vtree := resAll.1.vtree
      validVtree := resAll.2.1
      rootCount := resAll.1.numOut
      layers := resAll.1.layers
      root := resAll.1.port (fun x => by
        exfalso; rw [hXemp] at x; exact Finset.notMem_empty _ x.2) }
  have hraw_vars : raw.vtree.vars = cnfVars φ := by
    change resAll.1.vtree.vars = cnfVars φ
    rw [resAll.2.2.1, hHun]
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Subtype.exists]
    exact ⟨fun ⟨w, hw, h⟩ => h ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
  refine ⟨raw.elimConstants, raw.isDeterministic_elimConstants resAll.2.2.2.2.1,
    le_trans raw.width_elimConstants_le resAll.2.2.2.1,
    by rw [CompleteStructuredDNNF.vars_elimConstants, hraw_vars],
    fun h2 => raw.isNonExtended_elimConstants (hraw_vars ▸ h2), ?_⟩
  intro σ
  rw [CompleteStructuredDNNF.eval_elimConstants]
  change resAll.1.layers.eval σ _ = true ↔ _
  rw [resAll.2.2.2.2.2]
  have heval_emp : ∀ (α : (X_r \ X_r.toList.toFinset : Finset s) → Bool) (c : Clause ι),
      evalBagClause (cnfVars φ) (X_r \ X_r.toList.toFinset) α σ c = c.eval σ := fun α c => by
    simp only [evalBagClause]
    congr 1
    funext v
    by_cases hv : v ∈ cnfVars φ
    · have hnot : (⟨v, hv⟩ : cnfVars φ) ∉ X_r \ X_r.toList.toFinset := by
        rw [hXemp]; exact Finset.notMem_empty _
      rw [dite_eq_left hv, dite_eq_right hnot]
    · simp [hv]
  constructor
  · intro h c hc
    have hne_c : c ≠ [] := fun h0 => hnil (h0 ▸ hc)
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil c hne_c
    have hl_mem : l.1 ∈ cnfVars φ := mem_cnfVars.mpr ⟨c, hc, l.2, hl⟩
    have hc_act : c ∈ activeClauses φ (cnfVars φ)
        (X_r \ X_r.toList.toFinset) (H_r ∪ X_r.toList.toFinset) := by
      refine mem_activeClauses.mpr ⟨hc, fun v hv => ?_, l.1, mem_clauseVars.mpr ⟨l.2, hl⟩,
        hl_mem, by rw [hHun]; exact Finset.mem_univ _⟩
      exact ⟨clauseVars_subset_cnfVars hc hv,
        Finset.mem_union_right _ (by rw [hHun]; exact Finset.mem_univ _)⟩
    have hev_c := h c hc_act
    rwa [heval_emp] at hev_c
  · intro h c hc
    obtain ⟨hcφ, _⟩ := mem_activeClauses.mp hc
    rw [heval_emp]
    exact h c hcφ

private noncomputable def compileTreewidthDNNFSpec {ι : Type*} [DecidableEq ι] (φ : CNF ι)
    (k : ℕ) (htw : (primalGraph φ).HasTreewidthLe k) :
    { D : CompleteStructuredDNNF ι //
      D.IsDeterministic ∧ D.width ≤ 2 ^ (k + 1) ∧ D.vtree.vars ⊆ cnfVars φ ∧
        (2 ≤ (cnfVars φ).card → D.vtree.IsNonExtended) ∧
        ∀ σ, D.eval σ = φ.eval σ } := by
  have h1le : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  by_cases hnil : [] ∈ φ
  · have hfalse : ∀ σ, φ.eval σ = false := fun σ => by
      rw [Bool.eq_false_iff]
      intro hev
      have hcl := (CNF.eval_eq_true_iff σ φ).mp hev [] hnil
      simp [Clause.eval] at hcl
    by_cases h2 : 2 ≤ (cnfVars φ).toList.length
    · refine ⟨{ vtree := falseVtreeOfList (cnfVars φ).toList h2
                validVtree := isValid_falseVtreeOfList _ (Finset.nodup_toList _) h2
                rootCount := 1
                layers := falseLayersOfList (cnfVars φ).toList h2
                root := 0 },
        isDeterministic_falseLayersOfList _ h2,
        by change (falseLayersOfList _ h2).width ≤ _; rw [width_falseLayersOfList]; exact h1le,
        by
          change (falseVtreeOfList _ h2).vars ⊆ _
          rw [vars_falseVtreeOfList]
          intro v hv
          simpa using hv,
        fun _ => isNonExtended_falseVtreeOfList _ h2,
        fun σ => by rw [hfalse]; exact eval_falseLayersOfList _ h2 σ⟩
    · refine ⟨{ vtree := .constLeaf
                validVtree := trivial
                rootCount := 1
                layers := .constLeaf 1 (fun _ => false)
                root := 0 },
        trivial, Nat.zero_le _, Finset.empty_subset _,
        fun hc2 => absurd (by simpa using hc2) h2,
        fun σ => by rw [hfalse]; rfl⟩
  · let res := compileNonEmptyTD φ hnil k htw
    exact ⟨res.1, res.2.1, res.2.2.1, res.2.2.2.1.subset, res.2.2.2.2.1,
      fun σ => Bool.eq_iff_iff.mpr ((res.2.2.2.2.2 σ).trans (CNF.eval_eq_true_iff σ φ).symm)⟩

/-- **Theorem 7 (Primal Treewidth Compilation)**: given a CNF formula `φ` whose primal graph
has treewidth at most `k`, constructs an equivalent deterministic `CompleteStructuredDNNF` of
width at most `2 ^ (k + 1)` (with non-extended vtree whenever `2 ≤ (cnfVars φ).card`). -/
noncomputable def compileTreewidthDNNF {ι : Type*} [DecidableEq ι] (φ : CNF ι) (k : ℕ)
    (htw : (primalGraph φ).HasTreewidthLe k) : CompleteStructuredDNNF ι :=
  (compileTreewidthDNNFSpec φ k htw).1

/-- `compileTreewidthDNNF φ k htw` computes the exact same Boolean function as `φ`. -/
theorem eval_compileTreewidthDNNF {ι : Type*} [DecidableEq ι] (φ : CNF ι) (k : ℕ)
    (htw : (primalGraph φ).HasTreewidthLe k) (σ : ι → Bool) :
    (compileTreewidthDNNF φ k htw).eval σ = φ.eval σ :=
  (compileTreewidthDNNFSpec φ k htw).2.2.2.2.2 σ

/-- `compileTreewidthDNNF φ k htw` is deterministic. -/
theorem isDeterministic_compileTreewidthDNNF {ι : Type*} [DecidableEq ι] (φ : CNF ι) (k : ℕ)
    (htw : (primalGraph φ).HasTreewidthLe k) :
    (compileTreewidthDNNF φ k htw).IsDeterministic :=
  (compileTreewidthDNNFSpec φ k htw).2.1

/-- `compileTreewidthDNNF φ k htw` has width at most `2 ^ (k + 1)`. -/
theorem width_compileTreewidthDNNF_le {ι : Type*} [DecidableEq ι] (φ : CNF ι) (k : ℕ)
    (htw : (primalGraph φ).HasTreewidthLe k) :
    (compileTreewidthDNNF φ k htw).width ≤ 2 ^ (k + 1) :=
  (compileTreewidthDNNFSpec φ k htw).2.2.1

/-- The vtree variables of `compileTreewidthDNNF φ k htw` lie in `cnfVars φ`. -/
theorem vars_compileTreewidthDNNF_subset {ι : Type*} [DecidableEq ι] (φ : CNF ι) (k : ℕ)
    (htw : (primalGraph φ).HasTreewidthLe k) :
    (compileTreewidthDNNF φ k htw).vtree.vars ⊆ cnfVars φ :=
  (compileTreewidthDNNFSpec φ k htw).2.2.2.1

/-- When `2 ≤ (cnfVars φ).card`, the vtree of `compileTreewidthDNNF φ k htw` is non-extended. -/
theorem isNonExtended_compileTreewidthDNNF {ι : Type*} [DecidableEq ι] (φ : CNF ι) (k : ℕ)
    (htw : (primalGraph φ).HasTreewidthLe k) (h2 : 2 ≤ (cnfVars φ).card) :
    (compileTreewidthDNNF φ k htw).vtree.IsNonExtended :=
  (compileTreewidthDNNFSpec φ k htw).2.2.2.2.1 h2

end PrimalTreewidth

end Papers.lipics_stacs_2019_18
