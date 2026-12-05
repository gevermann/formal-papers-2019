module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Rosenthal, "Beating Treewidth for
   Average-Case Subgraph Isomorphism", lipics-ipec-2019-24, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.24. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.lipics_ipec_2019_24.Embedding

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $\kappa(K_k)$ and the Upper Bound $\kappa(K_q^d) \le 4 q^d / d$

This module formalizes Sections 5.1–5.3 and Theorem 1.4 of Rosenthal (IPEC 2019) unconditionally
under standard Lean axioms:

* **Section 5.1 (`kappa_completeGraph_ge`, `kappa_completeGraph_le`)**:
  `k / 4 ≤ κ(K_k) ≤ k / 4 + 3 / 2` for `k ≥ 3` (upper bound holds for all `k ≥ 2`).
* **Section 5.2 (`kappa_uniformHammingGraph_le`)**:
  `κ(K_q^d) ≤ 4 · q^d / d` for all `d ≥ 1, q ≥ 2`.
  See `HammingLower.lean` for the blow-up embedding `K_{2p}^d ≤ Q_d^{(p^d)}`, the hypercube
  lexicographic prefix cut bound, and Section 5.3 / Theorem 1.4 (`κ(K_q^d) = Θ(q^d / d)`).
-/

public section

namespace Papers.lipics_ipec_2019_24

open Finset SimpleGraph
open scoped BigOperators

/-! ### Reusable Union-Sequence Prefix Builders -/

section SeqPrefixHelpers

variable {V : Type*}

/-- A list `L` of subgraphs of `G` satisfies `IsValidSeqPrefix G L` if every entry is either a
single edge of `G` or the union of two strictly earlier entries. -/
def IsValidSeqPrefix (G : SimpleGraph V) (L : List G.Subgraph) : Prop :=
  ∀ i : Fin L.length,
    (∃ (u v : V) (h : G.Adj u v), L[i] = singleEdgeSubgraph G h) ∨
    (∃ j₁ j₂ : Fin L.length, j₁ < i ∧ j₂ < i ∧ L[i] = L[j₁] ⊔ L[j₂])

theorem isValidSeqPrefix_nil (G : SimpleGraph V) : IsValidSeqPrefix G [] :=
  fun i => i.elim0

theorem isValidSeqPrefix_append {G : SimpleGraph V} {L₁ L₂ : List G.Subgraph}
    (h₁ : IsValidSeqPrefix G L₁) (h₂ : IsValidSeqPrefix G L₂) :
    IsValidSeqPrefix G (L₁ ++ L₂) := by
  intro i
  by_cases hi : i.val < L₁.length
  · rcases h₁ ⟨i.val, hi⟩ with ⟨u, v, huv, h⟩ | ⟨a₁, a₂, ha₁, ha₂, h⟩
    · exact Or.inl ⟨u, v, huv, by simpa [List.getElem_append_left hi] using h⟩
    · refine Or.inr ⟨⟨a₁.val, by simp; omega⟩, ⟨a₂.val, by simp; omega⟩, ha₁, ha₂, ?_⟩
      simpa [List.getElem_append_left hi, List.getElem_append_left a₁.isLt,
        List.getElem_append_left a₂.isLt] using h
  · have hi2 : i.val - L₁.length < L₂.length := by
      have := i.isLt; simp at this; omega
    rcases h₂ ⟨i.val - L₁.length, hi2⟩ with ⟨u, v, huv, h⟩ | ⟨a₁, a₂, ha₁, ha₂, h⟩
    · exact Or.inl ⟨u, v, huv, by
        simpa [List.getElem_append_right (Nat.le_of_not_lt hi)] using h⟩
    · refine Or.inr ⟨⟨L₁.length + a₁.val, by simp⟩,
        ⟨L₁.length + a₂.val, by simp⟩,
        by change L₁.length + a₁.val < i.val; change a₁.val < i.val - L₁.length at ha₁; omega,
        by change L₁.length + a₂.val < i.val; change a₂.val < i.val - L₁.length at ha₂; omega,
        ?_⟩
      have hge1 : L₁.length ≤ L₁.length + a₁.val := Nat.le_add_right _ _
      have hge2 : L₁.length ≤ L₁.length + a₂.val := Nat.le_add_right _ _
      simpa [List.getElem_append_right (Nat.le_of_not_lt hi),
        List.getElem_append_right hge1, List.getElem_append_right hge2] using h

theorem isValidSeqPrefix_snoc_edge {G : SimpleGraph V} {L : List G.Subgraph}
    (hL : IsValidSeqPrefix G L) {u v : V} (h : G.Adj u v) :
    IsValidSeqPrefix G (L ++ [singleEdgeSubgraph G h]) := by
  refine isValidSeqPrefix_append hL fun i => ?_
  left; exact ⟨u, v, h, by simp⟩

theorem isValidSeqPrefix_snoc_sup {G : SimpleGraph V} {L : List G.Subgraph}
    (hL : IsValidSeqPrefix G L) {A B : G.Subgraph} (hA : A ∈ L) (hB : B ∈ L) :
    IsValidSeqPrefix G (L ++ [A ⊔ B]) := by
  obtain ⟨a, ha, haEq⟩ := List.mem_iff_getElem.mp hA
  obtain ⟨b, hb, hbEq⟩ := List.mem_iff_getElem.mp hB
  intro i
  by_cases hi : i.val < L.length
  · rcases hL ⟨i.val, hi⟩ with ⟨u, v, huv, h⟩ | ⟨j₁, j₂, hj₁, hj₂, h⟩
    · exact Or.inl ⟨u, v, huv, by simpa [List.getElem_append_left hi] using h⟩
    · refine Or.inr ⟨⟨j₁.val, by simp⟩, ⟨j₂.val, by simp⟩, hj₁, hj₂, ?_⟩
      simpa [List.getElem_append_left hi, List.getElem_append_left j₁.isLt,
        List.getElem_append_left j₂.isLt] using h
  · have hi_eq : i.val = L.length := by have := i.isLt; simp at this; omega
    refine Or.inr ⟨⟨a, by simp; omega⟩, ⟨b, by simp; omega⟩,
      by change a < i.val; omega, by change b < i.val; omega, ?_⟩
    simp only [Fin.getElem_fin]
    rw [List.getElem_append_right (Nat.le_of_not_lt hi),
      List.getElem_append_left ha, List.getElem_append_left hb, haEq, hbEq]
    simp [hi_eq]

/-- Subgraph of `G` formed by a finite set of edges `E ⊆ G.edgeSet`. -/
def edgeFinsetSubgraph (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, e ∈ G.edgeSet) : G.Subgraph where
  verts := {v : V | ∃ e ∈ E, v ∈ e}
  Adj u v := s(u, v) ∈ E
  adj_sub := fun {u v} h => hE s(u, v) h
  edge_vert := fun {u v} h => ⟨s(u, v), h, Sym2.mem_mk_left u v⟩
  symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩

theorem edgeFinsetSubgraph_empty (G : SimpleGraph V) :
    edgeFinsetSubgraph G ∅ (fun _ h => (Finset.notMem_empty _ h).elim) = ⊥ := by
  refine Subgraph.ext (Set.ext fun v => ?_) (funext fun u => funext fun v => propext ?_)
  · simp [edgeFinsetSubgraph]
  · simp [edgeFinsetSubgraph]

theorem edgeFinsetSubgraph_insert [DecidableEq V] (G : SimpleGraph V) {e : Sym2 V}
    {E : Finset (Sym2 V)} (he : e ∈ G.edgeSet) (hE : ∀ f ∈ E, f ∈ G.edgeSet) :
    ∃ (u v : V) (huv : G.Adj u v), s(u, v) = e ∧
      edgeFinsetSubgraph G (insert e E)
        (fun f hf => (Finset.mem_insert.mp hf).elim (fun h => h ▸ he) (hE f)) =
      singleEdgeSubgraph G huv ⊔ edgeFinsetSubgraph G E hE := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := he
    refine ⟨u, v, huv, rfl, ?_⟩
    refine Subgraph.ext (Set.ext fun x => ?_) (funext fun a => funext fun b => propext ?_)
    · simp only [edgeFinsetSubgraph, Subgraph.verts_sup, singleEdgeSubgraph_verts,
        Set.mem_ofPred_eq, Finset.mem_insert, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨f, rfl | hf, hxf⟩
        · exact Or.inl (Sym2.mem_iff.mp hxf)
        · exact Or.inr ⟨f, hf, hxf⟩
      · rintro ((hx | hx) | ⟨f, hf, hxf⟩)
        · exact ⟨s(u, v), Or.inl rfl, hx ▸ Sym2.mem_mk_left u v⟩
        · exact ⟨s(u, v), Or.inl rfl, hx ▸ Sym2.mem_mk_right u v⟩
        · exact ⟨f, Or.inr hf, hxf⟩
    · simp only [edgeFinsetSubgraph, Subgraph.sup_adj, singleEdgeSubgraph_adj, Finset.mem_insert,
        Sym2.eq_iff]

/-- Append a finite set of edges `E` one by one to an existing subgraph `P ∈ L`, producing a
valid prefix ending at `P ⊔ edgeFinsetSubgraph G E hE` where every newly added subgraph is either
a single edge in `E` or `P ⊔ edgeFinsetSubgraph G E' _` for some `E' ⊆ E`. -/
theorem isValidSeqPrefix_addEdges {G : SimpleGraph V} {L : List G.Subgraph}
    (hL : IsValidSeqPrefix G L) {P : G.Subgraph} (hP : P ∈ L)
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, e ∈ G.edgeSet) :
    ∃ L' : List G.Subgraph,
      IsValidSeqPrefix G L' ∧
      P ⊔ edgeFinsetSubgraph G E hE ∈ L' ∧
      (∀ H ∈ L, H ∈ L') ∧
      (∀ J ∈ L', J ∈ L ∨
        (∃ (u v : V) (h : G.Adj u v), s(u, v) ∈ E ∧ J = singleEdgeSubgraph G h) ∨
        (∃ (E' : Finset (Sym2 V)) (hE' : E' ⊆ E),
          J = P ⊔ edgeFinsetSubgraph G E' (fun e he => hE e (hE' he)))) := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    refine ⟨L, hL, ?_, fun _ h => h, fun _ h => Or.inl h⟩
    rw [edgeFinsetSubgraph_empty, sup_bot_eq]
    exact hP
  | @insert e E henot ih =>
    have hE' : ∀ f ∈ E, f ∈ G.edgeSet := fun f hf => hE f (Finset.mem_insert_of_mem hf)
    obtain ⟨L₁, hL₁, hlast₁, hsub₁, hmem₁⟩ := ih hE'
    obtain ⟨u, v, huv, huv_eq, hins_eq⟩ :=
      edgeFinsetSubgraph_insert G (hE e (Finset.mem_insert_self e E)) hE'
    let eSub := singleEdgeSubgraph G huv
    let Q := P ⊔ edgeFinsetSubgraph G E hE'
    let L₂ := (L₁ ++ [eSub]) ++ [Q ⊔ eSub]
    have hL₂_1 : IsValidSeqPrefix G (L₁ ++ [eSub]) := isValidSeqPrefix_snoc_edge hL₁ huv
    have hL₂ : IsValidSeqPrefix G L₂ :=
      isValidSeqPrefix_snoc_sup hL₂_1 (List.mem_append_left _ hlast₁)
        (List.mem_append_right _ List.mem_cons_self)
    have hQeq : Q ⊔ eSub = P ⊔ edgeFinsetSubgraph G (insert e E) hE := by
      rw [hins_eq]; simp only [Q]; rw [sup_comm eSub, sup_assoc]
    refine ⟨L₂, hL₂, ?_, fun H hH => ?_, fun J hJ => ?_⟩
    · rw [← hQeq]
      exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_left _ (List.mem_append_left _ (hsub₁ H hH))
    · rcases List.mem_append.mp hJ with h1 | h2
      · rcases List.mem_append.mp h1 with h11 | h12
        · rcases hmem₁ J h11 with hJL | ⟨a, b, hab, hmemE, hEq⟩ | ⟨E'', hE''sub, hEq⟩
          · exact Or.inl hJL
          · exact Or.inr (Or.inl ⟨a, b, hab, Finset.mem_insert_of_mem hmemE, hEq⟩)
          · exact Or.inr (Or.inr ⟨E'', hE''sub.trans (Finset.subset_insert e E), hEq⟩)
        · simp only [List.mem_singleton] at h12
          exact Or.inr (Or.inl ⟨u, v, huv, huv_eq ▸ Finset.mem_insert_self e E, h12⟩)
      · simp only [List.mem_singleton] at h2
        refine Or.inr (Or.inr ⟨insert e E, Finset.Subset.refl _, h2.trans hQeq⟩)

/-- Build any nonempty edge-set subgraph `edgeFinsetSubgraph G E hE` from its single edges,
with every intermediate subgraph `J` being a subgraph of `edgeFinsetSubgraph G E hE`. -/
theorem isValidSeqPrefix_of_edges {G : SimpleGraph V}
    (E : Finset (Sym2 V)) (hEne : E.Nonempty) (hE : ∀ e ∈ E, e ∈ G.edgeSet) :
    ∃ L : List G.Subgraph,
      IsValidSeqPrefix G L ∧
      edgeFinsetSubgraph G E hE ∈ L ∧
      ∀ J ∈ L, J ≤ edgeFinsetSubgraph G E hE := by
  classical
  obtain ⟨e₀, he₀⟩ := hEne
  let E' := E.erase e₀
  have hEins : insert e₀ E' = E := Finset.insert_erase he₀
  have hE'sub : ∀ f ∈ E', f ∈ G.edgeSet := fun f hf => hE f (Finset.mem_of_mem_erase hf)
  obtain ⟨u₀, v₀, huv₀, huv₀_eq, hins_eq⟩ := edgeFinsetSubgraph_insert G (hE e₀ he₀) hE'sub
  let L₀ : List G.Subgraph := [singleEdgeSubgraph G huv₀]
  have hL₀ : IsValidSeqPrefix G L₀ := isValidSeqPrefix_snoc_edge (isValidSeqPrefix_nil G) huv₀
  obtain ⟨L, hL, hmemL, _, hclass⟩ :=
    isValidSeqPrefix_addEdges hL₀ List.mem_cons_self E' hE'sub
  have hEq : singleEdgeSubgraph G huv₀ ⊔ edgeFinsetSubgraph G E' hE'sub =
      edgeFinsetSubgraph G E hE := by
    rw [← hins_eq]
    refine Subgraph.ext (Set.ext fun x => ?_) (funext fun a => funext fun b => propext ?_)
    · simp [edgeFinsetSubgraph, hEins]
    · simp [edgeFinsetSubgraph, hEins]
  rw [hEq] at hmemL
  refine ⟨L, hL, hmemL, fun J hJ => ?_⟩
  rcases hclass J hJ with hJL₀ | ⟨u, v, huv, hmemE', rfl⟩ | ⟨E'', hE''sub, rfl⟩
  · simp only [L₀, List.mem_singleton] at hJL₀
    subst hJL₀
    rw [← hEq]; exact le_sup_left
  · refine ⟨fun x hx => ?_, fun a b hab => ?_⟩
    · simp only [singleEdgeSubgraph_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx
      · exact ⟨s(u, v), Finset.mem_of_mem_erase hmemE', hx ▸ Sym2.mem_mk_left u v⟩
      · exact ⟨s(u, v), Finset.mem_of_mem_erase hmemE', hx ▸ Sym2.mem_mk_right u v⟩
    · rw [singleEdgeSubgraph_adj] at hab
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; exact Finset.mem_of_mem_erase hmemE'
      · rw [ha, hb]; change s(v, u) ∈ E; rw [Sym2.eq_swap]; exact Finset.mem_of_mem_erase hmemE'
  · rw [← hEq]
    refine sup_le le_sup_left (le_trans ?_ le_sup_right)
    exact ⟨fun x ⟨f, hf, hxf⟩ => ⟨f, hE''sub hf, hxf⟩, fun a b hab => hE''sub hab⟩

end SeqPrefixHelpers

/-! ### Section 5.1: Tight Bounds for Complete Graphs $\kappa(K_k) = k/4 + O(1)$ -/

section CompleteGraphKappa

/-- **Section 5.1 (lower bound)**: for every `k ≥ 3`, `k / 4 ≤ κ(K_k)`. -/
theorem kappa_completeGraph_ge (k : ℕ) (hk : 3 ≤ k) :
    (k : ℝ) / 4 ≤ kappa (⊤ : SimpleGraph (Fin k)) := by
  classical
  let G : SimpleGraph (Fin k) := ⊤
  have hnoiso : ∀ v : Fin k, 0 < G.degree v := fun v => by
    have : G.degree v = k - 1 := by simp [G]
    omega
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hne : ({S : List G.Subgraph | IsUnionSeq G S}).Nonempty :=
    let ⟨S, hS⟩ := exists_isUnionSeq G hnoiso; ⟨S, hS⟩
  let Δ₀ := uniformWalkWeighting G hnoiso
  refine le_trans ?_ (kappaDelta_le_kappa G Δ₀ hne)
  apply le_kappaDelta_of_forall hne
  intro S hS
  have hweak := isWeakUnionSeq_iff.mp (isUnionSeq_iff.mp hS).2
  have htop_mem : (⊤ : G.Subgraph) ∈ S := List.mem_of_getLast? hweak.1
  have hex : ∃ n : ℕ, ∃ h : n < S.length, k < 2 * (subgraphVertsFinset S[n]).card := by
    obtain ⟨n, hn, hntop⟩ := List.mem_iff_getElem.mp htop_mem
    refine ⟨n, hn, ?_⟩
    rw [hntop]
    have htv : (subgraphVertsFinset (⊤ : G.Subgraph)).card = k := by
      have : subgraphVertsFinset (⊤ : G.Subgraph) = Finset.univ := by ext v; simp
      rw [this, Finset.card_univ, Fintype.card_fin]
    rw [htv]; omega
  let i0 := Nat.find hex
  have hi0 := Nat.find_spec hex
  let i : Fin S.length := ⟨i0, hi0.1⟩
  have hgt : k < 2 * (subgraphVertsFinset S[i]).card := hi0.2
  have hmin : ∀ j : Fin S.length, j < i → 2 * (subgraphVertsFinset S[j]).card ≤ k := by
    intro j hj
    by_contra hnot
    push Not at hnot
    exact Nat.lt_irrefl i0 (lt_of_le_of_lt (Nat.find_min' hex ⟨j.isLt, hnot⟩) hj)
  refine le_trans ?_ (delta_le_seqCost Δ₀ (List.getElem_mem i.isLt))
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkm1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    have : (1 : ℕ) ≤ k := by omega
    rw [Nat.cast_sub this, Nat.cast_one]
  rcases hweak.2 i with ⟨u, v, huv, hedge⟩ | ⟨j₁, j₂, hj₁, hj₂, hunion⟩
  · -- Single edge: `|V| = 2`, so `k < 4`, hence `k = 3` and `Δ₀ = 2 - 2/(3-1) = 1 ≥ 3/4`.
    change (k : ℝ) / 4 ≤ Δ₀.delta S[i]
    rw [hedge]
    have hverts : subgraphVertsFinset (singleEdgeSubgraph G huv) = {u, v} := by ext x; simp
    have hedges : subgraphEdgesFinset (singleEdgeSubgraph G huv) = {s(u, v)} := by
      ext e; simp [singleEdgeSubgraph_edgeSet]
    rw [hedge, hverts, Finset.card_pair huv.ne] at hgt
    have hk3 : k = 3 := by omega
    rw [ThresholdWeighting.delta_def, alphaSum_def, betaSum_def, hverts, hedges,
      Finset.sum_pair huv.ne, Finset.sum_singleton, uniformWalkWeighting_α,
      uniformWalkWeighting_α, uniformWalkWeighting_β_of_adj G hnoiso huv]
    have hdu : G.degree u = 2 := by simp [G, hk3]
    have hdv : G.degree v = 2 := by simp [G, hk3]
    rw [hdu, hdv, hk3]
    norm_num
  · -- Union `H = A ⊔ B` with `2 |V(A)| ≤ k`, `2 |V(B)| ≤ k`, and `2 |V(H)| > k`.
    let A := S[j₁]
    let B := S[j₂]
    let H := S[i]
    have hH : H = A ⊔ B := hunion
    have hA_le : 2 * (subgraphVertsFinset A).card ≤ k := hmin j₁ hj₁
    have hB_le : 2 * (subgraphVertsFinset B).card ≤ k := hmin j₂ hj₂
    -- Express `Δ₀(H)` via `uniformWalkWeighting_delta_eq`.
    have hΔeq : Δ₀.delta H =
        (∑ v ∈ subgraphVertsFinset H,
          ((Finset.univ.filter fun u => G.Adj u v ∧
            ¬ H.Adj u v).card : ℝ)) / ((k - 1 : ℕ) : ℝ) := by
      rw [uniformWalkWeighting_delta_eq G hnoiso H, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hdeg : G.degree v = k - 1 := by simp [G]
      simp_rw [hdeg, one_div]
      rw [Finset.sum_const, nsmul_eq_mul]
      convert rfl
    -- Count non-edges incident to `v ∈ V(H)`: those with `u ∉ V(H)` PLUS cross pairs `(A\B, B\A)`.
    let VH := subgraphVertsFinset H
    let VA := subgraphVertsFinset A
    let VB := subgraphVertsFinset B
    have hVH_eq : VH = VA ∪ VB := by simp only [VH, VA, VB, hH, subgraphVertsFinset_sup]
    let a := (VA \ VB).card
    let b := (VB \ VA).card
    let d := (VHᶜ).card
    have hd_eq : VH.card + d = k := by
      have h := Finset.card_add_card_compl VH
      rw [Fintype.card_fin] at h
      exact h
    have hsum_ge : VH.card * d + 2 * (a * b) ≤
        ∑ v ∈ VH, (Finset.univ.filter fun u => G.Adj u v ∧ ¬ H.Adj u v).card := by
      have hper_v : ∀ v ∈ VH,
          d + (if v ∈ VA \ VB then b else if v ∈ VB \ VA then a else 0) ≤
            (Finset.univ.filter fun u => G.Adj u v ∧ ¬ H.Adj u v).card := by
        intro v hv
        let miss := Finset.univ.filter fun u => G.Adj u v ∧ ¬ H.Adj u v
        have hcompl_sub : VHᶜ ⊆ miss := by
          intro u hu
          rw [Finset.mem_compl] at hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_, ?_⟩
          · change u ≠ v; rintro rfl; exact hu hv
          · intro hadj; exact hu (mem_subgraphVertsFinset.mpr (H.edge_vert hadj))
        by_cases h1 : v ∈ VA \ VB
        · simp only [h1, ↓reduceIte]
          have hcross_sub : VB \ VA ⊆ miss := by
            intro u hu
            have hne : u ≠ v := by
              rintro rfl; exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp h1).1
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne, ?_⟩
            rw [hH, Subgraph.sup_adj]
            rintro (hadjA | hadjB)
            · exact (Finset.mem_sdiff.mp hu).2 (mem_subgraphVertsFinset.mpr (A.edge_vert hadjA))
            · exact (Finset.mem_sdiff.mp h1).2
                (mem_subgraphVertsFinset.mpr (B.edge_vert hadjB.symm))
          have hdisj : Disjoint VHᶜ (VB \ VA) := by
            rw [Finset.disjoint_left]
            intro u hu1 hu2
            rw [Finset.mem_compl, hVH_eq, Finset.mem_union] at hu1
            exact hu1 (Or.inr (Finset.mem_sdiff.mp hu2).1)
          have := Finset.card_le_card (Finset.union_subset hcompl_sub hcross_sub)
          rw [Finset.card_union_of_disjoint hdisj] at this
          exact this
        · by_cases h2 : v ∈ VB \ VA
          · simp only [h1, h2, ↓reduceIte]
            have hcross_sub : VA \ VB ⊆ miss := by
              intro u hu
              have hne : u ≠ v := by
                rintro rfl; exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp h2).1
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne, ?_⟩
              rw [hH, Subgraph.sup_adj]
              rintro (hadjA | hadjB)
              · exact (Finset.mem_sdiff.mp h2).2
                  (mem_subgraphVertsFinset.mpr (A.edge_vert hadjA.symm))
              · exact (Finset.mem_sdiff.mp hu).2 (mem_subgraphVertsFinset.mpr (B.edge_vert hadjB))
            have hdisj : Disjoint VHᶜ (VA \ VB) := by
              rw [Finset.disjoint_left]
              intro u hu1 hu2
              rw [Finset.mem_compl, hVH_eq, Finset.mem_union] at hu1
              exact hu1 (Or.inl (Finset.mem_sdiff.mp hu2).1)
            have := Finset.card_le_card (Finset.union_subset hcompl_sub hcross_sub)
            rw [Finset.card_union_of_disjoint hdisj] at this
            exact this
          · simp only [h1, h2, ↓reduceIte, add_zero]
            exact Finset.card_le_card hcompl_sub
      calc VH.card * d + 2 * (a * b)
          = ∑ v ∈ VH, (d + if v ∈ VA \ VB then b else if v ∈ VB \ VA then a else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
            congr 1
            have hsubA : VA \ VB ⊆ VH := by rw [hVH_eq]; exact sdiff_subset.trans subset_union_left
            have hsubB : VB \ VA ⊆ VH := by rw [hVH_eq]; exact sdiff_subset.trans subset_union_right
            have hdisjAB : Disjoint (VA \ VB) (VB \ VA) := disjoint_sdiff_sdiff
            have hsplit : ∑ v ∈ VH, (if v ∈ VA \ VB then b else if v ∈ VB \ VA then a else 0) =
                (∑ v ∈ VA \ VB, b) + ∑ v ∈ VB \ VA, a := by
              rw [← Finset.sum_subset (Finset.union_subset hsubA hsubB)]
              · rw [Finset.sum_union hdisjAB]
                congr 1
                · refine Finset.sum_congr rfl fun v hv => by simp [hv]
                · refine Finset.sum_congr rfl fun v hv => ?_
                  have hnot : v ∉ VA \ VB := Finset.disjoint_right.mp hdisjAB hv
                  simp [hnot, hv]
              · intro v _ hv
                rw [Finset.mem_union] at hv; push Not at hv
                simp [hv.1, hv.2]
            rw [hsplit, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
            ring
        _ ≤ ∑ v ∈ VH, (Finset.univ.filter fun u => G.Adj u v ∧ ¬ H.Adj u v).card :=
            Finset.sum_le_sum hper_v
    -- Key algebraic inequalities: `a + |VB| = |VH|` and `b + |VA| = |VH|`, so
    -- `a ≥ k/2 - d`, `b ≥ k/2 - d`, hence `(k - d) d + 2 a b ≥ k^2 / 4`.
    have ha_eq : a + VB.card = VH.card := by
      have h1 := Finset.card_sdiff_add_card_inter VA VB
      have h2 := Finset.card_union_add_card_inter VA VB
      rw [← hVH_eq] at h2
      dsimp only [a]; omega
    have hb_eq : b + VA.card = VH.card := by
      have h1 := Finset.card_sdiff_add_card_inter VB VA
      have h2 := Finset.card_union_add_card_inter VB VA
      rw [Finset.union_comm, ← hVH_eq] at h2
      dsimp only [b]; omega
    have hsumR : ((VH.card : ℝ) * (d : ℝ) + 2 * ((a : ℝ) * (b : ℝ))) ≤
        ∑ v ∈ VH, ((Finset.univ.filter fun u => G.Adj u v ∧ ¬ H.Adj u v).card : ℝ) := by
      exact_mod_cast hsum_ge
    have hVH_R : (VH.card : ℝ) = (k : ℝ) - (d : ℝ) := by
      have : (VH.card : ℝ) + (d : ℝ) = (k : ℝ) := by exact_mod_cast hd_eq
      linarith
    have ha_ge : (k : ℝ) / 2 - (d : ℝ) ≤ (a : ℝ) := by
      have h1 : (a : ℝ) + (VB.card : ℝ) = (VH.card : ℝ) := by exact_mod_cast ha_eq
      have h2 : 2 * (VB.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hB_le
      linarith
    have hb_ge : (k : ℝ) / 2 - (d : ℝ) ≤ (b : ℝ) := by
      have h1 : (b : ℝ) + (VA.card : ℝ) = (VH.card : ℝ) := by exact_mod_cast hb_eq
      have h2 : 2 * (VA.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hA_le
      linarith
    have hpos_diff : 0 ≤ (k : ℝ) / 2 - (d : ℝ) := by
      have h1 : (k : ℝ) < 2 * (VH.card : ℝ) := by exact_mod_cast hgt
      linarith
    have hab_ge : ((k : ℝ) / 2 - (d : ℝ)) ^ 2 ≤ (a : ℝ) * (b : ℝ) := by
      nlinarith
    have hquad : (k : ℝ) ^ 2 / 4 ≤ (VH.card : ℝ) * (d : ℝ) + 2 * ((a : ℝ) * (b : ℝ)) := by
      rw [hVH_R]
      nlinarith [sq_nonneg ((d : ℝ) - (k : ℝ) / 2)]
    change (k : ℝ) / 4 ≤ Δ₀.delta H
    rw [hΔeq]
    rw [le_div_iff₀ hkm1_pos]
    have hle_k : (k : ℝ) / 4 * ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 / 4 := by
      rw [hkm1_eq]; nlinarith
    linarith

/-- **Section 5.1 (upper bound)**: for every `k ≥ 2`, `κ(K_k) ≤ k / 4 + 3 / 2`. -/
theorem kappa_completeGraph_le (k : ℕ) (hk : 2 ≤ k) :
    kappa (⊤ : SimpleGraph (Fin k)) ≤ (k : ℝ) / 4 + 3 / 2 := by
  classical
  let G : SimpleGraph (Fin k) := ⊤
  have hnoiso : ∀ v : Fin k, 0 < G.degree v := fun v => by
    have : G.degree v = k - 1 := by simp [G]
    omega
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hne : ({S : List G.Subgraph | IsUnionSeq G S}).Nonempty :=
    let ⟨S, hS⟩ := exists_isUnionSeq G hnoiso; ⟨S, hS⟩
  obtain ⟨Δ, hα1, hΔeq⟩ := exists_unit_alpha_kappaDelta_eq_kappa G hnoiso
  rw [← hΔeq]
  -- Induced complete subgraph on a vertex finset `U`.
  let indSub (U : Finset (Fin k)) : G.Subgraph :=
    { verts := (U : Set (Fin k))
      Adj := fun u v => u ∈ U ∧ v ∈ U ∧ u ≠ v
      adj_sub := fun h => h.2.2
      edge_vert := fun h => h.1
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩⟩ }
  -- Averaging lemma: for any `U` with `|U| = i ≥ 2`, there is `v ∈ U` such that
  -- `i * betaSum Δ.β (indSub (U.erase v)) ≥ (i - 2) * betaSum Δ.β (indSub U)`.
  have havg : ∀ (U : Finset (Fin k)), 2 ≤ U.card →
      ∃ v ∈ U, ((U.card : ℝ) - 2) * betaSum Δ.β (indSub U) ≤
        (U.card : ℝ) * betaSum Δ.β (indSub (U.erase v)) := by
    intro U hU
    -- Double-count `∑ v ∈ U, betaSum Δ.β (indSub (U.erase v)) = (|U| - 2) * betaSum Δ.β (indSub
    -- U)`.
    have hsum : ∑ v ∈ U, betaSum Δ.β (indSub (U.erase v)) =
        ((U.card : ℝ) - 2) * betaSum Δ.β (indSub U) := by
      simp_rw [betaSum_def]
      have hsub_e : ∀ v ∈ U, subgraphEdgesFinset (indSub (U.erase v)) =
          (subgraphEdgesFinset (indSub U)).filter (fun e => v ∉ e) := by
        intro v _
        ext e
        simp only [mem_subgraphEdgesFinset, Finset.mem_filter]
        induction e using Sym2.ind with
        | _ a b =>
          simp only [indSub, Subgraph.mem_edgeSet, Finset.mem_erase, Sym2.mem_iff, not_or]
          tauto
      calc ∑ v ∈ U, ∑ e ∈ subgraphEdgesFinset (indSub (U.erase v)), Δ.β e
          = ∑ v ∈ U, ∑ e ∈ subgraphEdgesFinset (indSub U), if v ∉ e then Δ.β e else 0 := by
            refine Finset.sum_congr rfl fun v hv => ?_
            rw [hsub_e v hv, Finset.sum_filter]
        _ = ∑ e ∈ subgraphEdgesFinset (indSub U), ∑ v ∈ U, if v ∉ e then Δ.β e else 0 :=
            Finset.sum_comm
        _ = ∑ e ∈ subgraphEdgesFinset (indSub U), ((U.card : ℝ) - 2) * Δ.β e := by
            refine Finset.sum_congr rfl fun e he => ?_
            rw [mem_subgraphEdgesFinset] at he
            induction e using Sym2.ind with
            | _ a b =>
              obtain ⟨ha, hb, hab⟩ := he
              have hfilt : U.filter (fun v => v ∉ s(a, b)) = (U.erase a).erase b := by
                ext v; simp only [Finset.mem_filter, Finset.mem_erase, Sym2.mem_iff, not_or]; tauto
              rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
              have hcard : (((U.erase a).erase b).card : ℝ) = (U.card : ℝ) - 2 := by
                have hb' : b ∈ U.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
                have h1 : ((U.erase a).erase b).card + 1 = (U.erase a).card :=
                  Finset.card_erase_add_one hb'
                have h2 : (U.erase a).card + 1 = U.card := Finset.card_erase_add_one ha
                have : ((U.erase a).erase b).card + 2 = U.card := by omega
                have hR : (((U.erase a).erase b).card : ℝ) + 2 = (U.card : ℝ) := by
                  exact_mod_cast this
                linarith
              rw [hcard]
        _ = ((U.card : ℝ) - 2) * ∑ e ∈ subgraphEdgesFinset (indSub U), Δ.β e := by
            rw [Finset.mul_sum]
    by_contra hall
    push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
      (fun v hv => hall v hv)
    simp only [Finset.sum_const, nsmul_eq_mul] at hlt
    rw [← Finset.mul_sum, hsum] at hlt
    have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  -- Directly induct downwards on `m` to build a nested sequence `U : ℕ → Finset (Fin k)`
  -- and simultaneously build a valid sequence from `U_2` up to `U_k = univ`!
  have hbuild_down : ∀ m : ℕ, m ≤ k - 2 →
      ∃ (U : Finset (Fin k)),
        U.card = k - m ∧
        ((k - m : ℕ) : ℝ) * (((k - m : ℕ) : ℝ) - 1) / ((k : ℝ) - 1) ≤
          betaSum Δ.β (indSub U) ∧
        ∀ (L₀ : List G.Subgraph),
          IsValidSeqPrefix G L₀ →
          indSub U ∈ L₀ →
          (∀ J ∈ L₀, Δ.delta J ≤ (k : ℝ) / 4 + 3 / 2) →
          ∃ L : List G.Subgraph,
            IsValidSeqPrefix G L ∧
            (⊤ : G.Subgraph) ∈ L ∧
            ∀ J ∈ L, Δ.delta J ≤ (k : ℝ) / 4 + 3 / 2 := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Finset.univ, by simp, ?_, fun L₀ hL₀ hmem hcost => ⟨L₀, hL₀, ?_, hcost⟩⟩
      · have htop_eq : indSub Finset.univ = (⊤ : G.Subgraph) := by
          refine Subgraph.ext (Set.ext fun v => by simp [indSub])
            (funext fun u => funext fun v => propext (by simp [indSub, G]))
        rw [htop_eq]
        have hdt := Δ.delta_top
        have hαtop : alphaSum Δ.α (⊤ : G.Subgraph) = (k : ℝ) := by
          rw [alphaSum_def]
          have htv : subgraphVertsFinset (⊤ : G.Subgraph) = Finset.univ := by ext v; simp
          rw [htv]
          simp [hα1]
        have hβtop : betaSum Δ.β (⊤ : G.Subgraph) = (k : ℝ) := by linarith
        rw [hβtop, Nat.sub_zero]
        have hkm1 : (k : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        field_simp [hkm1]
        exact le_rfl
      · have htop_eq : indSub Finset.univ = (⊤ : G.Subgraph) := by
          refine Subgraph.ext (Set.ext fun v => by simp [indSub])
            (funext fun u => funext fun v => propext (by simp [indSub, G]))
        rwa [← htop_eq]
    | succ m ih =>
      intro hm
      obtain ⟨U, hUcard, hUβ, hUext⟩ := ih (by omega)
      have hUge2 : 2 ≤ U.card := by omega
      obtain ⟨v, hvU, hvavg⟩ := havg U hUge2
      let U' := U.erase v
      have hU'card : U'.card = k - (m + 1) := by
        have h1 : (U.erase v).card + 1 = U.card := Finset.card_erase_add_one hvU
        dsimp only [U']; omega
      have hU'β : ((k - (m + 1) : ℕ) : ℝ) * (((k - (m + 1) : ℕ) : ℝ) - 1) / ((k : ℝ) - 1) ≤
          betaSum Δ.β (indSub U') := by
        have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (by omega)
        have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have hUcast : (U.card : ℝ) = ((k - m : ℕ) : ℝ) := by exact_mod_cast hUcard
        have hstep_cast : ((k - (m + 1) : ℕ) : ℝ) = ((k - m : ℕ) : ℝ) - 1 := by
          have h1 : 1 ≤ k - m := by omega
          have h2 : k - (m + 1) = (k - m) - 1 := by omega
          rw [h2, Nat.cast_sub h1, Nat.cast_one]
        have hmul : ((U.card : ℝ) - 2) *
            (((k - m : ℕ) : ℝ) * (((k - m : ℕ) : ℝ) - 1) / ((k : ℝ) - 1)) ≤
            (U.card : ℝ) * betaSum Δ.β (indSub U') := by
          have hge0 : 0 ≤ (U.card : ℝ) - 2 := by
            have : (2 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hUge2
            linarith
          exact (mul_le_mul_of_nonneg_left hUβ hge0).trans hvavg
        rw [hUcast] at hmul
        have hkm_pos : (0 : ℝ) < ((k - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [hstep_cast]
        have hident : (((k - m : ℕ) : ℝ) - 1) * ((((k - m : ℕ) : ℝ) - 1) - 1) / ((k : ℝ) - 1) *
            ((k - m : ℕ) : ℝ) =
            (((k - m : ℕ) : ℝ) - 2) *
              (((k - m : ℕ) : ℝ) * (((k - m : ℕ) : ℝ) - 1) / ((k : ℝ) - 1)) := by ring
        nlinarith
      refine ⟨U', hU'card, hU'β, fun L₀ hL₀ hmem₀ hcost₀ => ?_⟩
      -- Extend `L₀` from `indSub U'` to `indSub U` by adding the edges from `v` to `U'`.
      let E_v : Finset (Sym2 (Fin k)) := U'.image (fun u => s(v, u))
      have hEv_sub : ∀ e ∈ E_v, e ∈ G.edgeSet := by
        intro e he
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
        exact (Finset.mem_erase.mp hu).1.symm
      obtain ⟨L₁, hL₁, hmem₁, hsub₁, hclass₁⟩ :=
        isValidSeqPrefix_addEdges hL₀ hmem₀ E_v hEv_sub
      have hUeq : indSub U' ⊔ edgeFinsetSubgraph G E_v hEv_sub = indSub U := by
        refine Subgraph.ext (Set.ext fun x => ?_) (funext fun a => funext fun b => propext ?_)
        · simp only [Subgraph.verts_sup, indSub, edgeFinsetSubgraph, Set.mem_union,
            Finset.mem_coe, Set.mem_ofPred_eq, E_v, Finset.mem_image]
          constructor
          · rintro (hx | ⟨_, ⟨u, hu, rfl⟩, hxe⟩)
            · exact Finset.mem_of_mem_erase hx
            · rcases Sym2.mem_iff.mp hxe with rfl | rfl
              · exact hvU
              · exact Finset.mem_of_mem_erase hu
          · intro hx
            by_cases hxv : x = v
            · have hU'ne : U'.Nonempty := Finset.card_pos.mp (by omega)
              obtain ⟨u, hu⟩ := hU'ne
              exact Or.inr ⟨s(v, u), ⟨u, hu, rfl⟩, hxv ▸ Sym2.mem_mk_left v u⟩
            · exact Or.inl (Finset.mem_erase.mpr ⟨hxv, hx⟩)
        · simp only [Subgraph.sup_adj, indSub, edgeFinsetSubgraph, E_v, Finset.mem_image,
            Sym2.eq_iff]
          constructor
          · rintro (⟨ha, hb, hab⟩ | ⟨u, hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
            · exact ⟨Finset.mem_of_mem_erase ha, Finset.mem_of_mem_erase hb, hab⟩
            · exact ⟨hvU, Finset.mem_of_mem_erase hu, (Finset.mem_erase.mp hu).1.symm⟩
            · exact ⟨Finset.mem_of_mem_erase hu, hvU, (Finset.mem_erase.mp hu).1⟩
          · rintro ⟨ha, hb, hab⟩
            by_cases hav : a = v
            · exact Or.inr ⟨b, Finset.mem_erase.mpr ⟨hav ▸ hab.symm, hb⟩, Or.inl ⟨hav.symm, rfl⟩⟩
            · by_cases hbv : b = v
              · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨hbv ▸ hab, ha⟩, Or.inr ⟨hbv.symm, rfl⟩⟩
              · exact Or.inl ⟨Finset.mem_erase.mpr ⟨hav, ha⟩, Finset.mem_erase.mpr ⟨hbv, hb⟩, hab⟩
      rw [hUeq] at hmem₁
      -- Bound `Δ.delta J ≤ k / 4 + 3 / 2` for every `J ∈ L₁`!
      have hΔU'_le : Δ.delta (indSub U') ≤ (k : ℝ) / 4 + 1 / 2 := by
        rw [ThresholdWeighting.delta_def, alphaSum_def]
        have hverts : subgraphVertsFinset (indSub U') = U' := by ext x; simp [indSub]
        rw [hverts]
        have hαU' : ∑ x ∈ U', Δ.α x = (U'.card : ℝ) := by simp [hα1]
        rw [hαU', hU'card]
        let iR : ℝ := ((k - (m + 1) : ℕ) : ℝ)
        have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have h1 : iR - betaSum Δ.β (indSub U') ≤ iR * ((k : ℝ) - iR) / ((k : ℝ) - 1) := by
          have hident : iR - iR * (iR - 1) / ((k : ℝ) - 1) =
            iR * ((k : ℝ) - iR) / ((k : ℝ) - 1) := by
            field_simp [hkm1_pos.ne']; ring
          linarith
        have h2 : iR * ((k : ℝ) - iR) ≤ (k : ℝ) ^ 2 / 4 := by
          nlinarith [sq_nonneg (iR - (k : ℝ) / 2)]
        have h3 : (k : ℝ) ^ 2 / 4 / ((k : ℝ) - 1) ≤ (k : ℝ) / 4 + 1 / 2 := by
          rw [div_le_iff₀ hkm1_pos]
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          nlinarith
        exact h1.trans ((div_le_div_of_nonneg_right h2 hkm1_pos.le).trans h3)
      refine hUext L₁ hL₁ hmem₁ fun J hJ => ?_
      rcases hclass₁ J hJ with hJL₀ | ⟨a, b, hab, _, rfl⟩ | ⟨E'', hE''sub, rfl⟩
      · exact hcost₀ J hJL₀
      · have hvc : (subgraphVertsFinset (singleEdgeSubgraph G hab)).card = 2 := by
          have : subgraphVertsFinset (singleEdgeSubgraph G hab) = {a, b} := by ext x; simp
          rw [this, Finset.card_pair hab.ne]
        have hle2 : Δ.delta (singleEdgeSubgraph G hab) ≤ 2 := by
          have := Δ.delta_le_card_verts (singleEdgeSubgraph G hab)
          rw [hvc] at this; norm_cast at this
        have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      · -- `J = indSub U' ⊔ edgeFinsetSubgraph G E'' _` has `V(J) ⊆ U' ∪ {v}` and
        -- `E(indSub U') ⊆ E(J)`.
        rw [ThresholdWeighting.delta_def, alphaSum_def, betaSum_def]
        have hvsub : subgraphVertsFinset (indSub U' ⊔
            edgeFinsetSubgraph G E'' (fun e he => hEv_sub e (hE''sub he))) ⊆ insert v U' := by
          intro x hx
          rw [mem_subgraphVertsFinset, Subgraph.verts_sup, Set.mem_union] at hx
          rcases hx with hxU' | ⟨e, he, hxe⟩
          · exact Finset.mem_insert_of_mem hxU'
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hE''sub he)
            rcases Sym2.mem_iff.mp hxe with rfl | rfl
            · exact Finset.mem_insert_self _ U'
            · exact Finset.mem_insert_of_mem hu
        have hesub : subgraphEdgesFinset (indSub U') ⊆
            subgraphEdgesFinset (indSub U' ⊔
              edgeFinsetSubgraph G E'' (fun e he => hEv_sub e (hE''sub he))) := by
          intro e he
          rw [mem_subgraphEdgesFinset] at he ⊢
          exact Subgraph.edgeSet_mono le_sup_left he
        have hα_le : ∑ x ∈ subgraphVertsFinset (indSub U' ⊔
            edgeFinsetSubgraph G E'' (fun e he => hEv_sub e (hE''sub he))), Δ.α x ≤
            alphaSum Δ.α (indSub U') + 1 := by
          calc ∑ x ∈ subgraphVertsFinset (indSub U' ⊔
                  edgeFinsetSubgraph G E'' (fun e he => hEv_sub e (hE''sub he))), Δ.α x
              ≤ ∑ x ∈ insert v U', Δ.α x :=
                Finset.sum_le_sum_of_subset_of_nonneg hvsub fun x _ _ => Δ.α_nonneg x
            _ = Δ.α v + ∑ x ∈ U', Δ.α x := Finset.sum_insert (Finset.notMem_erase v U)
            _ = alphaSum Δ.α (indSub U') + 1 := by
                rw [alphaSum_def, hα1 v]
                have : subgraphVertsFinset (indSub U') = U' := by ext x; simp [indSub]
                rw [this]; ring
        have hβ_ge : betaSum Δ.β (indSub U') ≤
            ∑ e ∈ subgraphEdgesFinset (indSub U' ⊔
              edgeFinsetSubgraph G E'' (fun e he => hEv_sub e (hE''sub he))), Δ.β e := by
          rw [betaSum_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg hesub fun e _ _ => Δ.β_nonneg e
        rw [ThresholdWeighting.delta_def] at hΔU'_le
        linarith
  -- Apply `hbuild_down` at `m = k - 2`, where `|U| = 2` so `indSub U` is a single edge!
  obtain ⟨U₂, hU₂card, _, hU₂ext⟩ := hbuild_down (k - 2) le_rfl
  have hcard2 : U₂.card = 2 := by omega
  obtain ⟨u, v, huv_ne, rfl⟩ := Finset.card_eq_two.mp hcard2
  have huv : G.Adj u v := huv_ne
  have hsingle : indSub {u, v} = singleEdgeSubgraph G huv := by
    refine Subgraph.ext (Set.ext fun x => by simp [indSub])
      (funext fun a => funext fun b => propext ?_)
    simp only [indSub, Finset.mem_insert, Finset.mem_singleton, singleEdgeSubgraph_adj]
    constructor
    · rintro ⟨rfl | rfl, rfl | rfl, hab⟩
      · exact (hab rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hab rfl).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Or.inl rfl, Or.inr rfl, huv_ne⟩
      · exact ⟨Or.inr rfl, Or.inl rfl, huv_ne.symm⟩
  let L₀ : List G.Subgraph := [singleEdgeSubgraph G huv]
  have hL₀ : IsValidSeqPrefix G L₀ := isValidSeqPrefix_snoc_edge (isValidSeqPrefix_nil G) huv
  have hL₀cost : ∀ J ∈ L₀, Δ.delta J ≤ (k : ℝ) / 4 + 3 / 2 := by
    intro J hJ
    simp only [L₀, List.mem_singleton] at hJ; subst hJ
    have hvc : (subgraphVertsFinset (singleEdgeSubgraph G huv)).card = 2 := by
      have : subgraphVertsFinset (singleEdgeSubgraph G huv) = {u, v} := by ext x; simp
      rw [this, Finset.card_pair huv_ne]
    have hle2 : Δ.delta (singleEdgeSubgraph G huv) ≤ 2 := by
      have := Δ.delta_le_card_verts (singleEdgeSubgraph G huv)
      rw [hvc] at this; norm_cast at this
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  obtain ⟨L, hL, htopL, hLcost⟩ := hU₂ext L₀ hL₀ (by rw [hsingle]; exact List.mem_cons_self) hL₀cost
  -- Append `⊤` as `⊤ ⊔ ⊤` so `getLast? = some ⊤`.
  let L_fin := L ++ [(⊤ : G.Subgraph) ⊔ ⊤]
  have hL_fin_weak : IsWeakUnionSeq G L_fin := by
    rw [isWeakUnionSeq_iff]
    refine ⟨by simp [L_fin], isValidSeqPrefix_snoc_sup hL htopL htopL⟩
  refine (kappaDelta_le_of_weak Δ hL_fin_weak).trans ?_
  rw [seqCost_le_iff Δ L_fin (by positivity)]
  intro J hJ
  rcases List.mem_append.mp hJ with h1 | h2
  · exact hLcost J h1
  · simp only [List.mem_singleton, sup_idem] at h2; subst h2
    rw [Δ.delta_top_eq]; positivity

end CompleteGraphKappa

/-! ### Section 5.2: Upper Bound $\kappa(K_q^d) \le 4 q^d / d$, Even-$q$ Blow-up, and Prefix Cuts -/

section HammingUpperBound

/-- Elementary sum bound: for all `q ≥ 2` and `d ≥ 1`,
`∑_{m=1}^d q^m / m ≤ 4 · q^d / d`. -/
theorem sum_pow_div_le {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    ∑ m ∈ Finset.Icc 1 d, ((q : ℝ) ^ m / (m : ℝ)) ≤ 4 * (q : ℝ) ^ d / (d : ℝ) := by
  induction d with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.cast_one, div_one]
      have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      linarith
    | succ m =>
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      cases m with
      | zero =>
        simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.cast_one,
          div_one, Nat.cast_ofNat]
        have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        nlinarith
      | succ r =>
        have hih := ih (by omega)
        have hm2 : (2 : ℕ) ≤ r + 2 := by omega
        have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hd1 : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
        have hd2 : (0 : ℝ) < ((r + 3 : ℕ) : ℝ) := by positivity
        have hpow_nn : (0 : ℝ) ≤ (q : ℝ) ^ (r + 2) := by positivity
        have hstep : 4 * (q : ℝ) ^ (r + 2) / ((r + 2 : ℕ) : ℝ) +
            (q : ℝ) ^ (r + 3) / ((r + 3 : ℕ) : ℝ) ≤
            4 * (q : ℝ) ^ (r + 3) / ((r + 3 : ℕ) : ℝ) := by
          have hpow_succ : (q : ℝ) ^ (r + 3) = (q : ℝ) ^ (r + 2) * (q : ℝ) := pow_succ _ _
          rw [hpow_succ]
          have hfrac : 4 / ((r + 2 : ℕ) : ℝ) ≤ 3 * (q : ℝ) / ((r + 3 : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ hd1 hd2]
            have hrR : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
            push_cast
            nlinarith
          have hmul := mul_le_mul_of_nonneg_left hfrac hpow_nn
          have hL : (q : ℝ) ^ (r + 2) * (4 / ((r + 2 : ℕ) : ℝ)) =
              4 * (q : ℝ) ^ (r + 2) / ((r + 2 : ℕ) : ℝ) := by ring
          have hR : (q : ℝ) ^ (r + 2) * (3 * (q : ℝ) / ((r + 3 : ℕ) : ℝ)) =
              4 * ((q : ℝ) ^ (r + 2) * (q : ℝ)) / ((r + 3 : ℕ) : ℝ) -
              ((q : ℝ) ^ (r + 2) * (q : ℝ)) / ((r + 3 : ℕ) : ℝ) := by ring
          linarith
        linarith

/-- **Section 5.2 (general upper bound for ALL `d ≥ 1, q ≥ 2`)**:
`κ(K_q^d) ≤ 4 · q^d / d`. -/
theorem kappa_uniformHammingGraph_le (d q : ℕ) (hd : 1 ≤ d) (hq : 2 ≤ q) :
    kappa (uniformHammingGraph d q) ≤ 4 * (q : ℝ) ^ d / (d : ℝ) := by
  classical
  let G := uniformHammingGraph d q
  have hnoiso : ∀ v : Fin d → Fin q, 0 < G.degree v := fun v => by
    rw [SimpleGraph.degree_uniformHammingGraph]
    have : 1 ≤ q - 1 := by omega
    exact Nat.mul_pos this hd
  have : Nonempty (Fin d → Fin q) := ⟨fun _ => ⟨0, by omega⟩⟩
  have hne : ({S : List G.Subgraph | IsUnionSeq G S}).Nonempty :=
    let ⟨S, hS⟩ := exists_isUnionSeq G hnoiso; ⟨S, hS⟩
  obtain ⟨Δ, hα1, hΔeq⟩ := exists_unit_alpha_kappaDelta_eq_kappa G hnoiso
  rw [← hΔeq]
  -- Induced subcube `subcube F c` on `{x | ∀ j ∉ F, x j = c j}`.
  let subcube (F : Finset (Fin d)) (c : Fin d → Fin q) : G.Subgraph :=
    { verts := {x | ∀ j, j ∉ F → x j = c j}
      Adj := fun x y => (∀ j, j ∉ F → x j = c j) ∧ (∀ j, j ∉ F → y j = c j) ∧ G.Adj x y
      adj_sub := fun h => h.2.2
      edge_vert := fun h => h.1
      symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, h3.symm⟩⟩ }
  have hsubcube_card : ∀ (F : Finset (Fin d)) (c : Fin d → Fin q),
      (subgraphVertsFinset (subcube F c)).card = q ^ F.card := by
    intro F c
    have hbij : (subgraphVertsFinset (subcube F c)).card = Fintype.card (F → Fin q) := by
      refine Finset.card_bij (fun x _ j => x j.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x hx y hy hEq
        rw [mem_subgraphVertsFinset] at hx hy
        funext j
        by_cases hj : j ∈ F
        · exact congrFun hEq ⟨j, hj⟩
        · exact (hx j hj).trans (hy j hj).symm
      · intro f _
        let x : Fin d → Fin q := fun j => if h : j ∈ F then f ⟨j, h⟩ else c j
        refine ⟨x, mem_subgraphVertsFinset.mpr fun j hj => by simp [x, hj], ?_⟩
        funext ⟨j, hj⟩; simp [x, hj]
    rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  -- Define `g k = ∑_{m=1}^k q^m / m`.
  let g (k : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 k, ((q : ℝ) ^ m / (m : ℝ))
  -- Prove by induction on `k` (`1 ≤ k ≤ d`) that every `k`-subcube `B = subcube F c` admits a
  -- valid prefix `L` containing `B` with every `J ∈ L` satisfying `Δ(J) ≤ Δ(B) + g k`.
  have hind : ∀ (k : ℕ), 1 ≤ k →
      ∀ (F : Finset (Fin d)) (c : Fin d → Fin q), F.card = k →
      ∃ L : List G.Subgraph,
        IsValidSeqPrefix G L ∧
        subcube F c ∈ L ∧
        ∀ J ∈ L, Δ.delta J ≤ Δ.delta (subcube F c) + g k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      intro F c hFcard
      cases m with
      | zero =>
        -- Base case `k = 1`: `subcube F c` is a `q`-clique; build from its edges!
        have hEne : (subgraphEdgesFinset (subcube F c)).Nonempty := by
          obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp hFcard
          let x₀ := Function.update c j₀ ⟨0, by omega⟩
          let y₀ := Function.update c j₀ ⟨1, by omega⟩
          have hadj : G.Adj x₀ y₀ := by
            refine ⟨j₀, ?_, fun j hj => by simp [x₀, y₀, hj]⟩
            simp [x₀, y₀]
          refine ⟨s(x₀, y₀), mem_subgraphEdgesFinset.mpr ⟨?_, ?_, hadj⟩⟩
          · intro j hj
            simp only [Finset.mem_singleton] at hj
            simp [x₀, hj]
          · intro j hj
            simp only [Finset.mem_singleton] at hj
            simp [y₀, hj]
        have hEsub : ∀ e ∈ subgraphEdgesFinset (subcube F c), e ∈ G.edgeSet := fun e he =>
          Subgraph.edgeSet_mono le_top (mem_subgraphEdgesFinset.mp he)
        obtain ⟨L, hL, hmemL, hleL⟩ :=
          isValidSeqPrefix_of_edges (subgraphEdgesFinset (subcube F c)) hEne hEsub
        have hEq : edgeFinsetSubgraph G (subgraphEdgesFinset (subcube F c)) hEsub =
          subcube F c := by
          obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp hFcard
          refine Subgraph.ext (Set.ext fun x => ?_) (funext fun a => funext fun b => propext ?_)
          · simp only [edgeFinsetSubgraph, Set.mem_ofPred_eq, mem_subgraphEdgesFinset]
            constructor
            · rintro ⟨e, he, hxe⟩
              induction e using Sym2.ind with
              | _ a b =>
                rcases Sym2.mem_iff.mp hxe with rfl | rfl
                · exact he.1
                · exact he.2.1
            · intro hx
              have hne_val : ∃ a : Fin q, a ≠ x j₀ := by
                by_cases h0 : (⟨0, by omega⟩ : Fin q) = x j₀
                · exact ⟨⟨1, by omega⟩,
                  by intro h; rw [← h0] at h; exact absurd (Fin.mk.inj h) (by omega)⟩
                · exact ⟨⟨0, by omega⟩, h0⟩
              obtain ⟨a, ha⟩ := hne_val
              let y := Function.update x j₀ a
              have hy : ∀ j, j ∉ ({j₀} : Finset (Fin d)) → y j = c j := by
                intro j hj
                simp only [Finset.mem_singleton] at hj
                simpa [y, hj] using hx j (by simpa using hj)
              have hadj : G.Adj x y := SimpleGraph.adj_hammingGraph_update x j₀ ha
              exact ⟨s(x, y), ⟨hx, hy, hadj⟩, Sym2.mem_mk_left x y⟩
          · simp only [edgeFinsetSubgraph, mem_subgraphEdgesFinset, Subgraph.mem_edgeSet]
        rw [hEq] at hmemL hleL
        refine ⟨L, hL, hmemL, fun J hJ => ?_⟩
        have hJle := hleL J hJ
        have hvc : (subgraphVertsFinset J).card ≤ q := by
          calc (subgraphVertsFinset J).card
              ≤ (subgraphVertsFinset (subcube F c)).card :=
                Finset.card_le_card fun v hv =>
                  mem_subgraphVertsFinset.mpr (hJle.1 (mem_subgraphVertsFinset.mp hv))
            _ = q ^ F.card := hsubcube_card F c
            _ = q := by rw [hFcard, pow_one]
        have hg1 : g 1 = (q : ℝ) := by simp [g]
        rw [hg1]
        have hΔnn := Δ.delta_nonneg' (subcube F c)
        have hJleR : Δ.delta J ≤ (q : ℝ) :=
          (Δ.delta_le_card_verts J).trans (by exact_mod_cast hvc)
        linarith
      | succ r =>
        -- Inductive step `k = r + 2 ≥ 2`: split along the lightest coordinate `j* ∈ F`!
        let k := r + 2
        let B := subcube F c
        -- For each `j ∈ F`, let `dirEdges j` be the edges of `B` differing at coordinate `j`.
        let dirEdges (j : Fin d) : Finset (Sym2 (Fin d → Fin q)) :=
          (subgraphEdgesFinset B).filter (fun e =>
            Quot.liftOn e (fun p => p.1 j ≠ p.2 j)
              (fun _ _ h => propext (by rcases h with _ | _ <;> [exact Iff.rfl; exact ne_comm])))
        have hmem_dir : ∀ {j : Fin d} {x y : Fin d → Fin q},
            s(x, y) ∈ dirEdges j ↔ B.Adj x y ∧ x j ≠ y j := by
          intro j x y
          simp only [dirEdges, Finset.mem_filter, mem_subgraphEdgesFinset, Subgraph.mem_edgeSet]
        -- Partition `subgraphEdgesFinset B` into `⨆_{j ∈ F} dirEdges j`.
        have hpart : subgraphEdgesFinset B = F.biUnion dirEdges := by
          ext e
          simp only [Finset.mem_biUnion]
          induction e using Sym2.ind with
          | _ x y =>
            rw [mem_subgraphEdgesFinset, Subgraph.mem_edgeSet]
            constructor
            · intro hBxy
              obtain ⟨j, hxyj, hrest⟩ := hBxy.2.2
              have hjF : j ∈ F := by
                by_contra hnot
                exact hxyj ((hBxy.1 j hnot).trans (hBxy.2.1 j hnot).symm)
              exact ⟨j, hjF, hmem_dir.mpr ⟨hBxy, hxyj⟩⟩
            · rintro ⟨j, _, hj⟩
              exact (hmem_dir.mp hj).1
        have hpw : (F : Set (Fin d)).PairwiseDisjoint dirEdges := by
          intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e h1 h2
          induction e using Sym2.ind with
          | _ x y =>
            obtain ⟨hBxy, hxy1⟩ := hmem_dir.mp h1
            obtain ⟨_, hxy2⟩ := hmem_dir.mp h2
            obtain ⟨j, _, huniq⟩ := hBxy.2.2
            have hj1 : j₁ = j := by by_contra h; exact hxy1 (huniq j₁ h)
            have hj2 : j₂ = j := by by_contra h; exact hxy2 (huniq j₂ h)
            exact hne (hj1.trans hj2.symm)
        have hβsum : ∑ j ∈ F, ∑ e ∈ dirEdges j, Δ.β e = betaSum Δ.β B := by
          rw [betaSum_def, hpart, Finset.sum_biUnion hpw]
        have hβle : betaSum Δ.β B ≤ (q : ℝ) ^ k := by
          have hnn := Δ.delta_nonneg' B
          rw [ThresholdWeighting.delta_def, alphaSum_def] at hnn
          have hαB : ∑ v ∈ subgraphVertsFinset B, Δ.α v = (q : ℝ) ^ k := by
            simp only [hα1, Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [hsubcube_card F c, hFcard]; norm_cast
          linarith
        -- By averaging over `j ∈ F`, pick `j* ∈ F` with `∑_{e ∈ dirEdges j*} Δ.β e ≤ q^k / k`.
        have hex_j : ∃ j ∈ F, ∑ e ∈ dirEdges j, Δ.β e ≤ (q : ℝ) ^ k / (k : ℝ) := by
          by_contra hall
          push Not at hall
          have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
          have hlt := Finset.sum_lt_sum_of_nonempty hFne hall
          simp only [Finset.sum_const, nsmul_eq_mul, hFcard, hβsum] at hlt
          have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [mul_div_cancel₀ _ hkpos.ne'] at hlt
          linarith
        obtain ⟨jstar, hjstar, hlight⟩ := hex_j
        -- Split `B` along `jstar` into `q` disjoint `(k - 1)`-subcubes `B_a` (`a : Fin q`).
        let F' := F.erase jstar
        have hF'card : F'.card = r + 1 := by
          have := Finset.card_erase_add_one hjstar; dsimp only [F']; omega
        let slice (a : Fin q) : G.Subgraph := subcube F' (Function.update c jstar a)
        have hslice_ih : ∀ a : Fin q, ∃ L : List G.Subgraph,
            IsValidSeqPrefix G L ∧ slice a ∈ L ∧
            ∀ J ∈ L, Δ.delta J ≤ Δ.delta (slice a) + g (r + 1) :=
          fun a => ih (by omega) F' (Function.update c jstar a) hF'card
        -- `slice a` are pairwise vertex-disjoint and their union is `B` minus `dirEdges jstar`!
        have hslice_disj :
            Pairwise fun a₁ a₂ : Fin q => Disjoint (slice a₁).verts (slice a₂).verts := by
          intro a₁ a₂ hne
          rw [Set.disjoint_left]
          intro x hx1 hx2
          have h1 : x jstar = a₁ := by simpa using hx1 jstar (Finset.notMem_erase jstar F)
          have h2 : x jstar = a₂ := by simpa using hx2 jstar (Finset.notMem_erase jstar F)
          exact hne (h1.symm.trans h2)
        -- Sum of `Δ(slice a)` equals `Δ(B) + ∑_{e ∈ dirEdges jstar} Δ.β e`.
        have hsum_slice : ∑ a : Fin q, Δ.delta (slice a) =
            Δ.delta B + ∑ e ∈ dirEdges jstar, Δ.β e := by
          simp_rw [ThresholdWeighting.delta_def]
          rw [Finset.sum_sub_distrib]
          have hα_split : ∑ a : Fin q, alphaSum Δ.α (slice a) = alphaSum Δ.α B := by
            simp_rw [alphaSum_def]
            have hpwV : ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
                (fun a => subgraphVertsFinset (slice a)) := by
              intro a₁ _ a₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              exact Set.disjoint_left.mp (hslice_disj hne)
                (mem_subgraphVertsFinset.mp hx1) (mem_subgraphVertsFinset.mp hx2)
            rw [← Finset.sum_biUnion hpwV]
            congr 1
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_subgraphVertsFinset,
              slice, B, subcube, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨a, ha⟩ j hj
              have hne : j ≠ jstar := fun h => hj (h ▸ hjstar)
              have hjF' : j ∉ F' := fun h => hj (Finset.mem_of_mem_erase h)
              simpa [hne] using ha j hjF'
            · intro hx
              refine ⟨x jstar, fun j hj => ?_⟩
              by_cases hjj : j = jstar
              · subst hjj; simp
              · have hjF : j ∉ F := fun h => hj (Finset.mem_erase.mpr ⟨hjj, h⟩)
                simpa [hjj] using hx j hjF
          have hβ_split : (∑ a : Fin q, betaSum Δ.β (slice a)) +
              ∑ e ∈ dirEdges jstar, Δ.β e = betaSum Δ.β B := by
            simp_rw [betaSum_def]
            have hpwE : ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
                (fun a => subgraphEdgesFinset (slice a)) := by
              intro a₁ _ a₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro e h1 h2
              rw [mem_subgraphEdgesFinset] at h1 h2
              induction e using Sym2.ind with
              | _ x y =>
                exact Set.disjoint_left.mp (hslice_disj hne)
                  ((slice a₁).edge_vert h1) ((slice a₂).edge_vert h2)
            rw [← Finset.sum_biUnion hpwE]
            have hdisjE : Disjoint
                (Finset.univ.biUnion fun a : Fin q => subgraphEdgesFinset (slice a))
                (dirEdges jstar) := by
              rw [Finset.disjoint_left]
              intro e h1 h2
              obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp h1
              rw [mem_subgraphEdgesFinset] at ha
              induction e using Sym2.ind with
              | _ x y =>
                have hxj : x jstar = a := by simpa using ha.1 jstar (Finset.notMem_erase jstar F)
                have hyj : y jstar = a := by simpa using ha.2.1 jstar (Finset.notMem_erase jstar F)
                exact (hmem_dir.mp h2).2 (hxj.trans hyj.symm)
            rw [← Finset.sum_union hdisjE]
            congr 1
            ext e
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
            induction e using Sym2.ind with
            | _ x y =>
              rw [mem_subgraphEdgesFinset, Subgraph.mem_edgeSet, hmem_dir]
              constructor
              · rintro (⟨a, ha⟩ | ⟨hBxy, _⟩)
                · rw [mem_subgraphEdgesFinset] at ha
                  refine ⟨fun j hj => ?_, fun j hj => ?_, ha.2.2⟩
                  · have hne : j ≠ jstar := fun h => hj (h ▸ hjstar)
                    have hjF' : j ∉ F' := by simp [F', hj]
                    simpa [hne] using ha.1 j hjF'
                  · have hne : j ≠ jstar := fun h => hj (h ▸ hjstar)
                    have hjF' : j ∉ F' := by simp [F', hj]
                    simpa [hne] using ha.2.1 j hjF'
                · exact hBxy
              · intro hBxy
                by_cases hxyj : x jstar = y jstar
                · left
                  refine ⟨x jstar, mem_subgraphEdgesFinset.mpr ⟨?_, ?_, hBxy.2.2⟩⟩
                  · intro j hj
                    by_cases hjj : j = jstar
                    · subst hjj; simp
                    · have hjF : j ∉ F := fun h => hj (Finset.mem_erase.mpr ⟨hjj, h⟩)
                      simpa [hjj] using hBxy.1 j hjF
                  · intro j hj
                    by_cases hjj : j = jstar
                    · subst hjj; simp [hxyj]
                    · have hjF : j ∉ F := fun h => hj (Finset.mem_erase.mpr ⟨hjj, h⟩)
                      simpa [hjj] using hBxy.2.1 j hjF
                · exact Or.inr ⟨hBxy, hxyj⟩
          linarith
        have hsum_le : ∑ a : Fin q, Δ.delta (slice a) ≤ Δ.delta B + (q : ℝ) ^ k / (k : ℝ) := by
          linarith
        have hgk : g k = g (r + 1) + (q : ℝ) ^ k / (k : ℝ) := by
          dsimp only [g, k]
          have hsplit : Finset.Icc 1 (r + 2) = insert (r + 2) (Finset.Icc 1 (r + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), add_comm]
        -- Build prefix unions `P_t = slice 0 ⊔ ... ⊔ slice t` for `t < q`.
        have hprefix : ∀ (t : ℕ), t ≤ q → 1 ≤ t →
            ∃ (L : List G.Subgraph) (P : G.Subgraph),
              IsValidSeqPrefix G L ∧
              P ∈ L ∧
              (∀ J ∈ L, Δ.delta J ≤ Δ.delta B + g k) ∧
              P.verts = ⋃ (a : Fin q) (_ : a.val < t), (slice a).verts ∧
              P.edgeSet = ⋃ (a : Fin q) (_ : a.val < t), (slice a).edgeSet ∧
              Δ.delta P = ∑ a ∈ Finset.univ.filter (fun a : Fin q => a.val < t),
                Δ.delta (slice a) := by
          intro t ht ht1
          induction t with
          | zero => omega
          | succ s ihs =>
            let a_s : Fin q := ⟨s, by omega⟩
            obtain ⟨L_a, hLa, hmem_a, hcost_a⟩ := hslice_ih a_s
            have hcost_a' : ∀ J ∈ L_a, Δ.delta J ≤ Δ.delta B + g k := by
              intro J hJ
              have h1 := hcost_a J hJ
              have h2 : Δ.delta (slice a_s) ≤ ∑ a : Fin q, Δ.delta (slice a) :=
                Finset.single_le_sum (f := fun a => Δ.delta (slice a))
                  (fun a _ => Δ.delta_nonneg' _) (Finset.mem_univ a_s)
              linarith
            cases s with
            | zero =>
              refine ⟨L_a, slice a_s, hLa, hmem_a, hcost_a', ?_, ?_, ?_⟩
              · ext x
                simp only [Set.mem_iUnion]
                exact ⟨fun h => ⟨a_s, Nat.zero_lt_one, h⟩, fun ⟨i, hi, h⟩ => by
                  have hEq : i = a_s := Fin.ext (by dsimp only [a_s]; omega)
                  rwa [← hEq]⟩
              · ext e
                simp only [Set.mem_iUnion]
                exact ⟨fun h => ⟨a_s, Nat.zero_lt_one, h⟩, fun ⟨i, hi, h⟩ => by
                  have hEq : i = a_s := Fin.ext (by dsimp only [a_s]; omega)
                  rwa [← hEq]⟩
              · have hfilt : Finset.univ.filter (fun a : Fin q => a.val < 1) = {a_s} := by
                  ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_singleton, Fin.ext_iff, a_s]; omega
                rw [hfilt, Finset.sum_singleton]
            | succ p =>
              obtain ⟨L_prev, P_prev, hLprev, hPprev, hcost_prev, hPv, hPe, hPΔ⟩ :=
                ihs (by omega) (by omega)
              have hdisj_Pa : Disjoint P_prev.verts (slice a_s).verts := by
                rw [hPv, Set.disjoint_iUnion_left]
                intro a
                rw [Set.disjoint_iUnion_left]
                intro ha
                exact hslice_disj (by intro hEq; rw [hEq] at ha; exact Nat.lt_irrefl _ ha)
              let L_new := (L_prev ++ L_a) ++ [P_prev ⊔ slice a_s]
              have hL_new : IsValidSeqPrefix G L_new :=
                isValidSeqPrefix_snoc_sup (isValidSeqPrefix_append hLprev hLa)
                  (List.mem_append_left _ hPprev) (List.mem_append_right _ hmem_a)
              have hΔsup : Δ.delta (P_prev ⊔ slice a_s) =
                  ∑ a ∈ Finset.univ.filter (fun a : Fin q => a.val < p + 2), Δ.delta (slice a) := by
                rw [Δ.delta_sup_of_disjoint hdisj_Pa, hPΔ]
                have hfilt : Finset.univ.filter (fun a : Fin q => a.val < p + 2) =
                    insert a_s (Finset.univ.filter (fun a : Fin q => a.val < p + 1)) := by
                  ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_insert, Fin.ext_iff, a_s]; omega
                have hnot : a_s ∉ Finset.univ.filter (fun a : Fin q => a.val < p + 1) := by
                  simp [a_s]
                rw [hfilt, Finset.sum_insert hnot, add_comm]
              refine ⟨L_new, P_prev ⊔ slice a_s, hL_new,
                List.mem_append_right _ List.mem_cons_self, fun J hJ => ?_, ?_, ?_, hΔsup⟩
              · rcases List.mem_append.mp hJ with h1 | h2
                · rcases List.mem_append.mp h1 with h11 | h12
                  · exact hcost_prev J h11
                  · exact hcost_a' J h12
                · simp only [List.mem_singleton] at h2; subst h2
                  rw [hΔsup]
                  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.filter_subset (fun a : Fin q => a.val < p + 2) Finset.univ)
                    (fun a _ _ => Δ.delta_nonneg' (slice a))
                  have hg_nn : 0 ≤ g (r + 1) :=
                    Finset.sum_nonneg fun m _ => by positivity
                  linarith
              · ext x
                simp only [Subgraph.verts_sup, Set.mem_union, hPv, Set.mem_iUnion]
                constructor
                · rintro (⟨a, ha, hx⟩ | hx)
                  · exact ⟨a, by omega, hx⟩
                  · exact ⟨a_s, by simp [a_s], hx⟩
                · rintro ⟨a, ha, hx⟩
                  by_cases hlt : a.val < p + 1
                  · exact Or.inl ⟨a, hlt, hx⟩
                  · have haeq : a = a_s := Fin.ext (by dsimp [a_s]; omega)
                    exact Or.inr (haeq ▸ hx)
              · ext e
                simp only [Subgraph.edgeSet_sup, Set.mem_union, hPe, Set.mem_iUnion]
                constructor
                · rintro (⟨a, ha, he⟩ | he)
                  · exact ⟨a, by omega, he⟩
                  · exact ⟨a_s, by simp [a_s], he⟩
                · rintro ⟨a, ha, he⟩
                  by_cases hlt : a.val < p + 1
                  · exact Or.inl ⟨a, hlt, he⟩
                  · have haeq : a = a_s := Fin.ext (by dsimp [a_s]; omega)
                    exact Or.inr (haeq ▸ he)
        obtain ⟨L_p, P, hLp, hPmem, hLpcost, hPv, hPe, hPΔ⟩ := hprefix q le_rfl (by omega)
        -- Now add all `dirEdges jstar` edges one by one to `P` to recover `B`!
        have hdir_sub : ∀ e ∈ dirEdges jstar, e ∈ G.edgeSet := fun e he =>
          Subgraph.edgeSet_mono le_top (mem_subgraphEdgesFinset.mp (Finset.mem_filter.mp he).1)
        obtain ⟨L_fin, hLfin, hBmem, _, hclass⟩ :=
          isValidSeqPrefix_addEdges hLp hPmem (dirEdges jstar) hdir_sub
        have hPv_eq : P.verts = B.verts := by
          rw [hPv]
          ext x
          simp only [Set.mem_iUnion, slice, B, subcube, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨a, _, ha⟩ j hj
            have hne : j ≠ jstar := fun h => hj (h ▸ hjstar)
            have hjF' : j ∉ F' := by simp [F', hj]
            simpa [hne] using ha j hjF'
          · intro hx
            refine ⟨x jstar, (x jstar).isLt, fun j hj => ?_⟩
            by_cases hjj : j = jstar
            · subst hjj; simp
            · have hjF : j ∉ F := fun h => hj (Finset.mem_erase.mpr ⟨hjj, h⟩)
              simpa [hjj] using hx j hjF
        have hBeq : P ⊔ edgeFinsetSubgraph G (dirEdges jstar) hdir_sub = B := by
          refine Subgraph.ext ?_ (funext fun x => funext fun y => propext ?_)
          · rw [Subgraph.verts_sup, hPv_eq]
            refine Set.union_eq_left.mpr fun x ⟨e, he, hxe⟩ => ?_
            have heB : e ∈ B.edgeSet := mem_subgraphEdgesFinset.mp (Finset.mem_filter.mp he).1
            induction e using Sym2.ind with
            | _ a b =>
              rcases Sym2.mem_iff.mp hxe with rfl | rfl
              · exact B.edge_vert heB
              · exact B.edge_vert heB.symm
          · simp only [Subgraph.sup_adj, edgeFinsetSubgraph]
            have hPe_xy : P.Adj x y ↔ ∃ a : Fin q, (slice a).Adj x y := by
              have h := Set.ext_iff.mp hPe s(x, y)
              simpa [Subgraph.mem_edgeSet] using h
            rw [hPe_xy, hmem_dir]
            constructor
            · rintro (⟨a, ha⟩ | ⟨hBxy, _⟩)
              · refine ⟨fun j hj => ?_, fun j hj => ?_, ha.2.2⟩
                · have hne : j ≠ jstar := fun h => hj (h ▸ hjstar)
                  simpa [hne] using ha.1 j (by simp [F', hj])
                · have hne : j ≠ jstar := fun h => hj (h ▸ hjstar)
                  simpa [hne] using ha.2.1 j (by simp [F', hj])
              · exact hBxy
            · intro hBxy
              by_cases hxyj : x jstar = y jstar
              · left
                refine ⟨x jstar, ?_, ?_, hBxy.2.2⟩
                · intro j hj
                  by_cases hjj : j = jstar
                  · subst hjj; simp
                  · simpa [hjj] using hBxy.1 j (fun h => hj (Finset.mem_erase.mpr ⟨hjj, h⟩))
                · intro j hj
                  by_cases hjj : j = jstar
                  · subst hjj; simp [hxyj]
                  · simpa [hjj] using hBxy.2.1 j (fun h => hj (Finset.mem_erase.mpr ⟨hjj, h⟩))
              · exact Or.inr ⟨hBxy, hxyj⟩
        rw [hBeq] at hBmem
        have hPΔ_le : Δ.delta P ≤ Δ.delta B + (q : ℝ) ^ k / (k : ℝ) := by
          rw [hPΔ]
          have hfilt : Finset.univ.filter (fun a : Fin q => a.val < q) = Finset.univ := by
            ext a; simp
          rw [hfilt]; exact hsum_le
        refine ⟨L_fin, hLfin, hBmem, fun J hJ => ?_⟩
        rcases hclass J hJ with hJLp | ⟨u, v, huv, _, rfl⟩ | ⟨E'', hE''sub, rfl⟩
        · exact hLpcost J hJLp
        · -- Single edge: `Δ ≤ 2 ≤ q ≤ g k`.
          have hvc : (subgraphVertsFinset (singleEdgeSubgraph G huv)).card = 2 := by
            have : subgraphVertsFinset (singleEdgeSubgraph G huv) = {u, v} := by ext x; simp
            rw [this, Finset.card_pair huv.ne]
          have hle2 : Δ.delta (singleEdgeSubgraph G huv) ≤ 2 := by
            have := Δ.delta_le_card_verts (singleEdgeSubgraph G huv)
            rw [hvc] at this; norm_cast at this
          have hq_le_g : (q : ℝ) ≤ g k := by
            have h1mem : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
            have hle := Finset.single_le_sum (f := fun m : ℕ => (q : ℝ) ^ m / (m : ℝ))
              (fun m _ => by positivity) h1mem
            simpa using hle
          have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          linarith [Δ.delta_nonneg' B]
        · -- Adding edges inside `V(P) = V(B)` only decreases `Δ`!
          have hverts_eq : (P ⊔ edgeFinsetSubgraph G E''
              (fun e he => hdir_sub e (hE''sub he))).verts = P.verts := by
            rw [Subgraph.verts_sup]
            refine Set.union_eq_left.mpr fun x ⟨e, he, hxe⟩ => ?_
            rw [hPv_eq]
            have heB : e ∈ B.edgeSet :=
              mem_subgraphEdgesFinset.mp (Finset.mem_filter.mp (hE''sub he)).1
            induction e using Sym2.ind with
            | _ a b =>
              rcases Sym2.mem_iff.mp hxe with rfl | rfl
              · exact B.edge_vert heB
              · exact B.edge_vert heB.symm
          have hleP : Δ.delta (P ⊔ edgeFinsetSubgraph G E''
              (fun e he => hdir_sub e (hE''sub he))) ≤ Δ.delta P :=
            Δ.delta_le_of_verts_eq_of_le hverts_eq.symm le_sup_left
          have hg_nn : 0 ≤ g (r + 1) := Finset.sum_nonneg fun m _ => by positivity
          linarith
  -- Apply `hind` to `F = Finset.univ` (`subcube Finset.univ c = ⊤`).
  let c0 : Fin d → Fin q := fun _ => ⟨0, by omega⟩
  obtain ⟨L, hL, htop_mem, hLcost⟩ := hind d hd Finset.univ c0 (by simp)
  have hsub_top : subcube Finset.univ c0 = (⊤ : G.Subgraph) := by
    refine Subgraph.ext (Set.ext fun x => by simp [subcube])
      (funext fun x => funext fun y => propext (by simp [subcube]))
  rw [hsub_top] at htop_mem hLcost
  rw [Δ.delta_top_eq, zero_add] at hLcost
  let L_fin := L ++ [(⊤ : G.Subgraph) ⊔ ⊤]
  have hL_weak : IsWeakUnionSeq G L_fin := by
    rw [isWeakUnionSeq_iff]
    exact ⟨by simp [L_fin], isValidSeqPrefix_snoc_sup hL htop_mem htop_mem⟩
  refine (kappaDelta_le_of_weak Δ hL_weak).trans ?_
  have hg_le : g d ≤ 4 * (q : ℝ) ^ d / (d : ℝ) := sum_pow_div_le hq hd
  rw [seqCost_le_iff Δ L_fin (by positivity)]
  intro J hJ
  rcases List.mem_append.mp hJ with h1 | h2
  · exact (hLcost J h1).trans hg_le
  · simp only [List.mem_singleton, sup_idem] at h2; subst h2
    rw [Δ.delta_top_eq]; positivity


end HammingUpperBound

end Papers.lipics_ipec_2019_24
