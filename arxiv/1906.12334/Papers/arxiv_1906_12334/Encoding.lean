module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxin Zhou, Fan Zhang, Xuemin Lin,
   Wenjie Zhang, Chen Chen, "K-Core Maximization through Edge Additions", arXiv:1906.12334,
   https://arxiv.org/abs/1906.12334. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.ApproximationSchemes
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Papers.arxiv_1906_12334.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Finset.Card

/-!
# Computational Encoding, Executable $k$-Core Peeling, and NP Membership for Edge $k$-Core

This module equips the Edge $k$-Core problem (Definition 3 and Problem Statement of
`arXiv:1906.12334`) with standard binary graph encodings on `Cslib.Complexity.Graph`, implements
executable polynomial-time $k$-core peeling (`kCoreVertsList`) and follower counting
(`followerCountList`), proves `EdgeKCoreDecision k ∈ NP encEdgeKCore`, and packages Edge $k$-Core
as an `NPOptimizationProblem` (`edgeKCoreNPO k`).

## Main definitions

* `Papers.arxiv_1906_12334.encEdgeKCore`: binary encoding of Edge $k$-Core decision instances
  `((G, b), t)`.
* `Papers.arxiv_1906_12334.optFollowersGraph`: optimal follower count `optFollowers G.induced k b`
  on an encoded graph `G : Cslib.Complexity.Graph`.
* `Papers.arxiv_1906_12334.EdgeKCoreDecision`: decision language of Edge $k$-Core at fixed core
  threshold `k`.
* `Papers.arxiv_1906_12334.GapEdgeKCore`: gap promise problem for Edge $k$-Core at fixed `k` and
  soundness ratio `α`.
* `Papers.arxiv_1906_12334.kCoreVertsList`, `Papers.arxiv_1906_12334.followerCountList`:
  executable polynomial-time $k$-core peeling and follower evaluation.
* `Papers.arxiv_1906_12334.isFeasibleEdgeList`, `Papers.arxiv_1906_12334.edgeKCoreNPO`:
  NP optimization formulation of Edge $k$-Core.

## Main results

* `Papers.arxiv_1906_12334.length_kCoreVertsList`:
  `(kCoreVertsList G k).length = #(kCoreVerts G.induced k)`.
* `Papers.arxiv_1906_12334.computableInPolyTime_followerCountList`: `followerCountList` is
  computable in polynomial time.
* `Papers.arxiv_1906_12334.followerCountList_le_optFollowersGraph`: any added edge list of size
  at most `b` yields at most `optFollowersGraph G k b` followers.
* `Papers.arxiv_1906_12334.exists_feasible_followerCountList_eq_opt`: some feasible edge list
  attains `optFollowersGraph G k b`.
* `Papers.arxiv_1906_12334.edgeKCoreDecision_mem_NP`: `EdgeKCoreDecision k ∈ NP encEdgeKCore`.
-/

public section

namespace Papers.arxiv_1906_12334

open Cslib.Complexity Finset Turing.MultiTapeTM

section CoreEncodingDefs

/-- Binary encoding of Edge $k$-Core decision instances `((G, b), t)`. -/
abbrev encEdgeKCore : (Cslib.Complexity.Graph × ℕ) × ℕ ↪ List Bool :=
  encPair (encPair encGraph encNat) encNat

/-- Optimal number of followers attainable on `G.induced` by adding at most `b` candidate edges at
core threshold `k`. -/
def optFollowersGraph (G : Cslib.Complexity.Graph) (k b : ℕ) : ℕ :=
  optFollowers G.induced k b

theorem optFollowersGraph_eq_optFollowers (G : Cslib.Complexity.Graph) (k b : ℕ) :
    optFollowersGraph G k b = optFollowers G.induced k b := by
  unfold optFollowersGraph; rfl

/-- Decision version of the Edge $k$-Core problem at fixed threshold `k`: given `(G, b)` and target
`t`, decide whether adding at most `b` candidate edges to `G` yields at least `t` followers. -/
def EdgeKCoreDecision (k : ℕ) : Set ((Cslib.Complexity.Graph × ℕ) × ℕ) :=
  {p | p.2 ≤ optFollowersGraph p.1.1 k p.1.2}

theorem mem_EdgeKCoreDecision_iff {k : ℕ} {G : Cslib.Complexity.Graph} {b t : ℕ} :
    ((G, b), t) ∈ EdgeKCoreDecision k ↔ t ≤ optFollowersGraph G k b :=
  Iff.rfl

/-- Gap promise problem for Edge $k$-Core at fixed core threshold `k` and ratio `α`: yes-instances
satisfy `OPT ≥ T`, while no-instances satisfy `OPT ≤ α * T` with `α * T < T`. -/
noncomputable def GapEdgeKCore (k : ℕ) (α : ℝ) :
    PromiseProblem ((Cslib.Complexity.Graph × ℕ) × ℕ) :=
  PromiseProblem.gapMax
    (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ ↦ (optFollowersGraph p.1.1 k p.1.2 : ℝ))
    (fun p ↦ (p.2 : ℝ))
    (fun p ↦ α * (p.2 : ℝ))

theorem mem_yes_GapEdgeKCore {k : ℕ} {α : ℝ} {p : (Cslib.Complexity.Graph × ℕ) × ℕ} :
    p ∈ (GapEdgeKCore k α).yes ↔ (p.2 : ℝ) ≤ optFollowersGraph p.1.1 k p.1.2 :=
  Iff.rfl

theorem mem_no_GapEdgeKCore {k : ℕ} {α : ℝ} {p : (Cslib.Complexity.Graph × ℕ) × ℕ} :
    p ∈ (GapEdgeKCore k α).no ↔
      (optFollowersGraph p.1.1 k p.1.2 : ℝ) ≤ α * p.2 ∧ α * p.2 < p.2 :=
  Iff.rfl

end CoreEncodingDefs

section ExecutableKCore

/-- Single executable peeling step on a vertex list `S` of `G`: retain vertices having at least `k`
neighbors in `S`. -/
def kCoreStepList (G : Cslib.Complexity.Graph) (k : ℕ) (S : List ℕ) : List ℕ :=
  S.filter fun v ↦ decide (k ≤ S.countP fun w ↦ G.adjBool v w)

/-- Executable `k`-core vertex list computed by iterating `kCoreStepList`
`G.distinctVertices.length` times from `G.distinctVertices`. -/
def kCoreVertsList (G : Cslib.Complexity.Graph) (k : ℕ) : List ℕ :=
  (kCoreStepList G k)^[G.distinctVertices.length] G.distinctVertices

/-- Executable follower count of adding an edge list `A` to `G` at core threshold `k`. -/
def followerCountList (G : Cslib.Complexity.Graph) (k : ℕ) (A : List (ℕ × ℕ)) : ℕ :=
  (kCoreVertsList ⟨G.vertices, G.edges ++ A⟩ k).length - (kCoreVertsList G k).length

private lemma nodup_kCoreStepList (G : Cslib.Complexity.Graph) (k : ℕ) {S : List ℕ}
    (hS : S.Nodup) : (kCoreStepList G k S).Nodup :=
  hS.filter _

private lemma mem_kCoreStepList_subset (G : Cslib.Complexity.Graph) (k : ℕ) (S : List ℕ)
    {v : ℕ} (hv : v ∈ kCoreStepList G k S) : v ∈ S :=
  (List.mem_filter.mp hv).1

private lemma nodup_kCoreStepList_iter (G : Cslib.Complexity.Graph) (k t : ℕ) :
    ((kCoreStepList G k)^[t] G.distinctVertices).Nodup ∧
      ∀ v ∈ (kCoreStepList G k)^[t] G.distinctVertices, v ∈ G.vertices := by
  induction t with
  | zero =>
    exact ⟨G.nodup_distinctVertices, fun _ hv ↦ G.mem_distinctVertices.mp hv⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨nodup_kCoreStepList G k ih.1,
      fun v hv ↦ ih.2 v (mem_kCoreStepList_subset G k _ hv)⟩

private lemma countP_adjBool_eq_card_filter (G : Cslib.Complexity.Graph) {S : List ℕ}
    (hnd : S.Nodup) (hsub : ∀ v ∈ S, v ∈ G.vertices) (u : {v // v ∈ G.vertices}) :
    S.countP (fun w ↦ G.adjBool u.1 w) =
      #((Finset.univ.filter fun w : {v // v ∈ G.vertices} ↦ w.1 ∈ S).filter (G.induced.Adj u)) := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
  refine Finset.card_bij (fun w hw ↦ ⟨w, hsub w (List.mem_filter.mp (List.mem_toFinset.mp hw)).1⟩)
    (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun w hw ↦ ?_)
  · obtain ⟨hwS, hadj⟩ := List.mem_filter.mp (List.mem_toFinset.mp hw)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS⟩, ?_⟩
    exact (G.adjBool_eq_true_iff u.1 w).mp hadj
  · obtain ⟨hwS, hadj⟩ := Finset.mem_filter.mp hw
    have hwS' : w.1 ∈ S := (Finset.mem_filter.mp hwS).2
    refine ⟨w.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hwS', ?_⟩), Subtype.ext rfl⟩
    exact (G.adjBool_eq_true_iff u.1 w.1).mpr hadj

private lemma kCoreStepList_iter_toFinset (G : Cslib.Complexity.Graph) (k t : ℕ) :
    ((kCoreStepList G k)^[t] G.distinctVertices).toFinset =
      ((kCoreStep G.induced k)^[t] Finset.univ).map (.subtype _) := by
  induction t with
  | zero =>
    ext v
    simp only [Function.iterate_zero_apply, List.mem_toFinset, G.mem_distinctVertices,
      Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coe_subtype]
    exact ⟨fun hv ↦ ⟨⟨v, hv⟩, rfl⟩, fun ⟨u, hu⟩ ↦ hu ▸ u.2⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨hnd, hsub⟩ := nodup_kCoreStepList_iter G k t
    let S := (kCoreStepList G k)^[t] G.distinctVertices
    have hS_eq : Finset.univ.filter (fun w : {v // v ∈ G.vertices} ↦ w.1 ∈ S) =
        (kCoreStep G.induced k)^[t] Finset.univ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmem : w.1 ∈ S.toFinset ↔
          w.1 ∈ ((kCoreStep G.induced k)^[t] Finset.univ).map (.subtype _) := by rw [ih]
      simp only [List.mem_toFinset, Finset.mem_map, Function.Embedding.coe_subtype] at hmem
      rw [hmem]
      exact ⟨fun ⟨u, hu, heq⟩ ↦ (Subtype.ext heq) ▸ hu, fun hw ↦ ⟨w, hw, rfl⟩⟩
    ext v
    simp only [List.mem_toFinset, kCoreStepList, List.mem_filter, decide_eq_true_eq,
      Finset.mem_map, Function.Embedding.coe_subtype, mem_kCoreStep_iff]
    constructor
    · rintro ⟨hvS, hdeg⟩
      have hvG : v ∈ G.vertices := hsub v hvS
      refine ⟨⟨v, hvG⟩, ⟨?_, ?_⟩, rfl⟩
      · rw [← hS_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS⟩
      · rw [← hS_eq, ← countP_adjBool_eq_card_filter G hnd hsub ⟨v, hvG⟩]
        exact hdeg
    · rintro ⟨u, ⟨huS, hdeg⟩, rfl⟩
      have huS' : u.1 ∈ S := by
        rw [← hS_eq] at huS; exact (Finset.mem_filter.mp huS).2
      refine ⟨huS', ?_⟩
      rw [countP_adjBool_eq_card_filter G hnd hsub u, hS_eq]
      exact hdeg

/-- Exact vertex-set correspondence between `kCoreVertsList G k` and `kCoreVerts G.induced k`. -/
theorem kCoreVertsList_toFinset (G : Cslib.Complexity.Graph) (k : ℕ) :
    (kCoreVertsList G k).toFinset = (kCoreVerts G.induced k).map (.subtype _) := by
  unfold kCoreVertsList
  rw [kCoreStepList_iter_toFinset]
  have hlen : G.distinctVertices.length = Fintype.card {v // v ∈ G.vertices} := by
    rw [G.length_distinctVertices, G.card_vertexSubtype]
  rw [hlen]
  rfl

/-- Exact cardinality correspondence between `kCoreVertsList G k` and `kCoreVerts G.induced k`. -/
theorem length_kCoreVertsList (G : Cslib.Complexity.Graph) (k : ℕ) :
    (kCoreVertsList G k).length = #(kCoreVerts G.induced k) := by
  have hnd : (kCoreVertsList G k).Nodup := (nodup_kCoreStepList_iter G k _).1
  rw [← List.toFinset_card_of_nodup hnd, kCoreVertsList_toFinset, Finset.card_map]

/-- Exact characterization of `followerCountList G k A` in terms of `kCoreVerts`. -/
theorem followerCountList_eq_sub_kCoreVerts (G : Cslib.Complexity.Graph) (k : ℕ)
    (A : List (ℕ × ℕ)) :
    followerCountList G k A =
      #(kCoreVerts (⟨G.vertices, G.edges ++ A⟩ : Cslib.Complexity.Graph).induced k) -
        #(kCoreVerts G.induced k) := by
  rw [followerCountList, length_kCoreVertsList, length_kCoreVertsList]

/-! ### Polynomial-time certificates for `kCoreVertsList` and `followerCountList` -/

private lemma length_encList_filter_le {α : Type*} (enc : α ↪ List Bool) (p : α → Bool)
    (l : List α) : (encList enc (l.filter p)).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, length_encList, List.map_cons, List.sum_cons]
    have ih' : (List.map (fun a ↦ 2 * (enc a).length + 1) (List.filter p rest)).sum ≤
        (List.map (fun a ↦ 2 * (enc a).length + 1) rest).sum := by
      simpa only [length_encList] using ih
    split_ifs
    · simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add_left ih' _
    · exact ih'.trans (Nat.le_add_left _ _)

private lemma computableInPolyTime_kCoreStepList (k : ℕ) :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ ↦ kCoreStepList p.1 k p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  unfold kCoreStepList
  refine ComputableInPolyTime.filterWithInput (.snd _ _) ?_
  have hcnt : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ ↦
        q.1.2.countP fun w ↦ q.1.1.adjBool q.2 w)
      (encPair (encPair encGraph (encList encNat)) encNat) encUnary := by
    refine ComputableInPolyTime.countPWithInput
      ((ComputableInPolyTime.snd _ _).comp (.fst _ _)) ?_
    exact Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.fst _ _)))
      ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
      (.snd _ _)
  exact ComputableInPolyTime.unary_le' (.const k) hcnt

/-- Computing `kCoreVertsList G k` takes polynomial time for any fixed `k`. -/
theorem computableInPolyTime_kCoreVertsList (k : ℕ) :
    ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ kCoreVertsList G k)
      encGraph (encList encNat) := by
  unfold kCoreVertsList
  refine ComputableInPolyTime.iterateWithInput_of_bounded_growth
    (count := fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length)
    (init := Cslib.Complexity.Graph.distinctVertices)
    (step := fun G S ↦ kCoreStepList G k S)
    ((ComputableInPolyTime.length_list encNat).comp
      Cslib.Complexity.Graph.computableInPolyTime_distinctVertices)
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
    (computableInPolyTime_kCoreStepList k)
    (growth := fun _ ↦ 0)
    ⟨.const 0, fun G S ↦ by simpa only [kCoreStepList, add_zero] using
      length_encList_filter_le encNat _ S⟩

/-- Compositional polynomial-time certificate for `followerCountList`. -/
theorem computableInPolyTime_followerCountList_comp {α : Type} {enc : α ↪ List Bool}
    {G : α → Cslib.Complexity.Graph} {A : α → List (ℕ × ℕ)} (k : ℕ)
    (hG : ComputableInPolyTime G enc encGraph)
    (hA : ComputableInPolyTime A enc (encList (encPair encNat encNat))) :
    ComputableInPolyTime (fun x ↦ followerCountList (G x) k (A x)) enc encNat := by
  unfold followerCountList
  have hG' : ComputableInPolyTime
      (fun x ↦ (⟨(G x).vertices, (G x).edges ++ A x⟩ : Cslib.Complexity.Graph)) enc encGraph :=
    encGraph_mk_polyTime (encGraph_vertices_polyTime hG)
      (ComputableInPolyTime.listAppend' (encGraph_edges_polyTime hG) hA)
  have hlen1 : ComputableInPolyTime
      (fun x ↦ (kCoreVertsList ⟨(G x).vertices, (G x).edges ++ A x⟩ k).length) enc encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      ((computableInPolyTime_kCoreVertsList k).comp hG')
  have hlen2 : ComputableInPolyTime
      (fun x ↦ (kCoreVertsList (G x) k).length) enc encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      ((computableInPolyTime_kCoreVertsList k).comp hG)
  exact ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_sub' hlen1 hlen2)

/-- Evaluating `followerCountList G k A` takes polynomial time for any fixed `k`. -/
theorem computableInPolyTime_followerCountList (k : ℕ) :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List (ℕ × ℕ) ↦ followerCountList p.1 k p.2)
      (encPair encGraph (encList (encPair encNat encNat))) encNat :=
  computableInPolyTime_followerCountList_comp k (.fst _ _) (.snd _ _)

end ExecutableKCore

section EdgeListSemantics

/-- Feasibility predicate for an added-edge list `A` on instance `(G, b)`: `A` is duplicate-free,
has length at most `b`, and every pair `(u, v) ∈ A` joins two declared vertices of `G` with `u < v`
that are not already adjacent in `G`. -/
def isFeasibleEdgeList (G : Cslib.Complexity.Graph) (b : ℕ) (A : List (ℕ × ℕ)) : Prop :=
  A.Nodup ∧ A.length ≤ b ∧
    ∀ e ∈ A, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 < e.2 ∧ G.adjBool e.1 e.2 = false

theorem isFeasibleEdgeList_length_le {G : Cslib.Complexity.Graph} {b : ℕ} {A : List (ℕ × ℕ)}
    (h : isFeasibleEdgeList G b A) : A.length ≤ b :=
  h.2.1

private def sym2ToOrderedPair {G : Cslib.Complexity.Graph} :
    Sym2 {v // v ∈ G.vertices} → ℕ × ℕ :=
  Sym2.lift ⟨fun x y ↦ (min x.1 y.1, max x.1 y.1),
    fun x y ↦ Prod.ext (min_comm x.1 y.1) (max_comm x.1 y.1)⟩

private lemma sym2ToOrderedPair_mk {G : Cslib.Complexity.Graph} (x y : {v // v ∈ G.vertices}) :
    sym2ToOrderedPair s(x, y) = (min x.1 y.1, max x.1 y.1) :=
  rfl

private def listToCandSet (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ)) :
    Finset (Sym2 {v // v ∈ G.vertices}) :=
  (A.attach.filterMap fun ⟨e, _⟩ ↦
    if h : e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 ∧ G.adjBool e.1 e.2 = false then
      some s(⟨e.1, h.1⟩, ⟨e.2, h.2.1⟩)
    else none).toFinset

private lemma mem_listToCandSet_iff (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ))
    (p : Sym2 {v // v ∈ G.vertices}) :
    p ∈ listToCandSet G A ↔
      IsCandidateEdge G.induced p ∧
        ∃ e ∈ A, ∃ (h1 : e.1 ∈ G.vertices) (h2 : e.2 ∈ G.vertices),
          s(⟨e.1, h1⟩, ⟨e.2, h2⟩) = p := by
  simp only [listToCandSet, List.mem_toFinset, List.mem_filterMap, List.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨e, he, hsome⟩
    split_ifs at hsome with h
    simp only [Option.some.injEq] at hsome
    subst hsome
    have hnadj : ¬G.toSimpleGraph.Adj e.1 e.2 := (G.adjBool_eq_false_iff e.1 e.2).mp h.2.2.2
    refine ⟨isCandidateEdge_mk_iff.mpr ⟨fun heq ↦ h.2.2.1 (congrArg Subtype.val heq), hnadj⟩,
      e, he, h.1, h.2.1, rfl⟩
  · rintro ⟨hcand, e, he, h1, h2, rfl⟩
    rw [isCandidateEdge_mk_iff] at hcand
    have hne : e.1 ≠ e.2 := fun heq ↦ hcand.1 (Subtype.ext heq)
    have hfalse : G.adjBool e.1 e.2 = false := (G.adjBool_eq_false_iff e.1 e.2).mpr hcand.2
    have hcond : e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 ≠ e.2 ∧ G.adjBool e.1 e.2 = false :=
      ⟨h1, h2, hne, hfalse⟩
    refine ⟨e, he, ?_⟩
    split_ifs
    rfl

private lemma isCandidateEdgeSet_listToCandSet (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ)) :
    IsCandidateEdgeSet G.induced (listToCandSet G A) :=
  isCandidateEdgeSet_iff.mpr fun p hp ↦ ((mem_listToCandSet_iff G A p).mp hp).1

private lemma card_listToCandSet_le (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ)) :
    #(listToCandSet G A) ≤ A.length := by
  unfold listToCandSet
  calc _ ≤ (A.attach.filterMap _).length := List.toFinset_card_le _
    _ ≤ A.attach.length := List.length_filterMap_le _ _
    _ = A.length := List.length_attach

private lemma induced_append_eq_addEdges (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ)) :
    (⟨G.vertices, G.edges ++ A⟩ : Cslib.Complexity.Graph).induced =
      addEdges G.induced (listToCandSet G A) := by
  ext x y
  simp only [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj,
    List.mem_append, addEdges_adj_iff, mem_listToCandSet_iff, isCandidateEdge_mk_iff]
  constructor
  · rintro ⟨hne, (hG | hA) | (hG | hA)⟩
    · exact Or.inl ⟨hne, Or.inl hG⟩
    · by_cases hadj : G.toSimpleGraph.Adj x.1 y.1
      · exact Or.inl hadj
      · refine Or.inr ⟨⟨⟨fun h ↦ hne (congrArg Subtype.val h), hadj⟩,
          (x.1, y.1), hA, x.2, y.2, rfl⟩, fun h ↦ hne (congrArg Subtype.val h)⟩
    · exact Or.inl ⟨hne, Or.inr hG⟩
    · by_cases hadj : G.toSimpleGraph.Adj x.1 y.1
      · exact Or.inl hadj
      · refine Or.inr ⟨⟨⟨fun h ↦ hne (congrArg Subtype.val h), hadj⟩,
          (y.1, x.1), hA, y.2, x.2, Sym2.eq_swap⟩, fun h ↦ hne (congrArg Subtype.val h)⟩
  · rintro (⟨hne, hG | hG⟩ | ⟨⟨_, ⟨u, v⟩, huv, hu, hv, hp⟩, hne⟩)
    · exact ⟨hne, Or.inl (Or.inl hG)⟩
    · exact ⟨hne, Or.inr (Or.inl hG)⟩
    · have hne' : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
      rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hu' : u = x.1 := congrArg Subtype.val h1
        have hv' : v = y.1 := congrArg Subtype.val h2
        subst hu'; subst hv'
        exact ⟨hne', Or.inl (Or.inr huv)⟩
      · have hu' : u = y.1 := congrArg Subtype.val h1
        have hv' : v = x.1 := congrArg Subtype.val h2
        subst hu'; subst hv'
        exact ⟨hne', Or.inr (Or.inr huv)⟩

private lemma kCoreVerts_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) (k : ℕ) :
    kCoreVerts G₁ k = kCoreVerts G₂ k := by
  have hstep : ∀ (t : ℕ) (S : Finset V), (kCoreStep G₁ k)^[t] S = (kCoreStep G₂ k)^[t] S := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro S
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      ext v
      simp only [mem_kCoreStep_iff, h]
  exact hstep (Fintype.card V) Finset.univ

/-- Exact equality between executable `followerCountList G k A` and the mathematical follower
cardinality `#(followers G.induced k (listToCandSet G A))`. -/
private lemma followerCountList_eq_card_followers (G : Cslib.Complexity.Graph) (k : ℕ)
    (A : List (ℕ × ℕ)) :
    followerCountList G k A = #(followers G.induced k (listToCandSet G A)) := by
  unfold followerCountList
  rw [length_kCoreVertsList, length_kCoreVertsList,
    kCoreVerts_eq_of_eq (induced_append_eq_addEdges G A) k, card_followers_eq_sub]

/-- Any added edge list `A` of length at most `b` produces at most `optFollowersGraph G k b`
followers. -/
theorem followerCountList_le_optFollowersGraph (G : Cslib.Complexity.Graph) (k b : ℕ)
    {A : List (ℕ × ℕ)} (hA : A.length ≤ b) :
    followerCountList G k A ≤ optFollowersGraph G k b := by
  rw [followerCountList_eq_card_followers]
  exact card_followers_le_optFollowers (isCandidateEdgeSet_listToCandSet G A)
    ((card_listToCandSet_le G A).trans hA)

/-- Every candidate edge set `A_cand` on `G.induced` can be realized as a feasible ordered edge
list `A` with identical follower count. -/
theorem exists_feasible_of_candSet (G : Cslib.Complexity.Graph) (k b : ℕ)
    {A_cand : Finset (Sym2 {v // v ∈ G.vertices})}
    (hA : IsCandidateEdgeSet G.induced A_cand) (hcard : #A_cand ≤ b) :
    ∃ A : List (ℕ × ℕ), isFeasibleEdgeList G b A ∧
      followerCountList G k A = #(followers G.induced k A_cand) := by
  let A : List (ℕ × ℕ) := (A_cand.image sym2ToOrderedPair).toList
  have hnd : A.Nodup := Finset.nodup_toList _
  have hlen : A.length ≤ b := by
    calc A.length = #(A_cand.image sym2ToOrderedPair) := Finset.length_toList _
      _ ≤ #A_cand := Finset.card_image_le
      _ ≤ b := hcard
  have hmemA : ∀ e ∈ A, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 < e.2 ∧
      G.adjBool e.1 e.2 = false := fun e he ↦ by
    rcases Finset.mem_image.mp (Finset.mem_toList.mp he) with ⟨p, hp, rfl⟩
    induction p with
    | h x y =>
      have hcand := isCandidateEdge_mk_iff.mp (isCandidateEdgeSet_iff.mp hA _ hp)
      have hne : x.1 ≠ y.1 := fun h ↦ hcand.1 (Subtype.ext h)
      simp only [sym2ToOrderedPair_mk]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨by simp [hlt.le, x.2], by simp [hlt.le, y.2], by simp [hlt.le, hlt], ?_⟩
        simp only [min_eq_left hlt.le, max_eq_right hlt.le, G.adjBool_eq_false_iff]
        exact hcand.2
      · refine ⟨by simp [hgt.le, y.2], by simp [hgt.le, x.2], by simp [hgt.le, hgt], ?_⟩
        simp only [min_eq_right hgt.le, max_eq_left hgt.le, G.adjBool_eq_false_iff]
        exact fun hadj ↦ hcand.2 hadj.symm
  have hset_eq : listToCandSet G A = A_cand := by
    ext p
    rw [mem_listToCandSet_iff]
    constructor
    · rintro ⟨_, e, he, h1, h2, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_toList.mp he) with ⟨q, hq, hqe⟩
      induction q with
      | h x y =>
        simp only [sym2ToOrderedPair_mk] at hqe
        have hmin : e.1 = min x.1 y.1 := (congrArg Prod.fst hqe).symm
        have hmax : e.2 = max x.1 y.1 := (congrArg Prod.snd hqe).symm
        rcases le_total x.1 y.1 with hle | hle
        · rw [min_eq_left hle] at hmin; rw [max_eq_right hle] at hmax
          have hx : (⟨e.1, h1⟩ : {v // v ∈ G.vertices}) = x := Subtype.ext hmin
          have hy : (⟨e.2, h2⟩ : {v // v ∈ G.vertices}) = y := Subtype.ext hmax
          rw [hx, hy]; exact hq
        · rw [min_eq_right hle] at hmin; rw [max_eq_left hle] at hmax
          have hx : (⟨e.1, h1⟩ : {v // v ∈ G.vertices}) = y := Subtype.ext hmin
          have hy : (⟨e.2, h2⟩ : {v // v ∈ G.vertices}) = x := Subtype.ext hmax
          rw [hx, hy, Sym2.eq_swap]; exact hq
    · intro hp
      refine ⟨isCandidateEdgeSet_iff.mp hA p hp, sym2ToOrderedPair p,
        Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hp), ?_⟩
      induction p with
      | h x y =>
        simp only [sym2ToOrderedPair_mk]
        rcases le_total x.1 y.1 with hle | hle
        · refine ⟨by simpa [min_eq_left hle] using x.2, by simpa [max_eq_right hle] using y.2, ?_⟩
          congr 1 <;> apply Subtype.ext
          · exact min_eq_left hle
          · exact max_eq_right hle
        · refine ⟨by simpa [min_eq_right hle] using y.2, by simpa [max_eq_left hle] using x.2, ?_⟩
          rw [Sym2.eq_swap]
          congr 1 <;> apply Subtype.ext
          · exact max_eq_left hle
          · exact min_eq_right hle
  refine ⟨A, ⟨hnd, hlen, hmemA⟩, ?_⟩
  rw [followerCountList_eq_card_followers, hset_eq]

/-- Every instance `(G, b)` admits a feasible edge list attaining `optFollowersGraph G k b`. -/
theorem exists_feasible_followerCountList_eq_opt (G : Cslib.Complexity.Graph) (k b : ℕ) :
    ∃ A : List (ℕ × ℕ), isFeasibleEdgeList G b A ∧
      followerCountList G k A = optFollowersGraph G k b := by
  obtain ⟨A_cand, hA, hcard, heq⟩ := exists_card_followers_eq_optFollowers G.induced k b
  obtain ⟨A, hfeas, hfol⟩ := exists_feasible_of_candSet G k b hA hcard
  exact ⟨A, hfeas, hfol.trans heq⟩

end EdgeListSemantics

section NPMembershipAndNPO

private def candEdgePairs (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  G.distinctVertices.flatMap fun u ↦
    (G.distinctVertices.filter fun v ↦ decide (u < v) && !G.adjBool u v).map (u, ·)

private lemma mem_candEdgePairs_iff (G : Cslib.Complexity.Graph) (e : ℕ × ℕ) :
    e ∈ candEdgePairs G ↔
      e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ e.1 < e.2 ∧ G.adjBool e.1 e.2 = false := by
  simp only [candEdgePairs, List.mem_flatMap, List.mem_map, List.mem_filter,
    G.mem_distinctVertices, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨u, hu, v, ⟨hv, hlt, hadj⟩, rfl⟩
    exact ⟨hu, hv, hlt, hadj⟩
  · rintro ⟨h1, h2, hlt, hadj⟩
    exact ⟨e.1, h1, e.2, ⟨h2, hlt, hadj⟩, rfl⟩

private lemma computableInPolyTime_candEdgePairs :
    ComputableInPolyTime candEdgePairs encGraph (encList (encPair encNat encNat)) := by
  unfold candEdgePairs
  refine ComputableInPolyTime.flatMapWithInput
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices ?_
  have hfilt : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ ↦
        p.1.distinctVertices.filter fun v ↦ decide (p.2 < v) && !p.1.adjBool p.2 v)
      (encPair encGraph encNat) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput
      (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp (.fst _ _)) ?_
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.binary_lt' ((ComputableInPolyTime.snd _ _).comp (.fst _ _)) (.snd _ _))
      (ComputableInPolyTime.bool_not.comp
        (Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp
          ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
          ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
          (.snd _ _)))
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  exact ((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _)

/-- **Edge $k$-Core belongs to `NP`** for every fixed core threshold `k : ℕ`. -/
theorem edgeKCoreDecision_mem_NP (k : ℕ) : EdgeKCoreDecision k ∈ NP encEdgeKCore := by
  let vs : (Cslib.Complexity.Graph × ℕ) × ℕ → List (ℕ × ℕ) := fun p ↦ candEdgePairs p.1.1
  let check : ((Cslib.Complexity.Graph × ℕ) × ℕ) × List (ℕ × ℕ) → Bool := fun q ↦
    decide (q.2.length ≤ q.1.1.2) && decide (q.1.2 ≤ followerCountList q.1.1.1 k q.2)
  have hvs : ComputableInPolyTime vs encEdgeKCore (encList (encPair encNat encNat)) :=
    computableInPolyTime_candEdgePairs.comp
      ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
  have hcheck : ComputableInPolyTime check
      (encPair encEdgeKCore (encList (encPair encNat encNat))) encBool := by
    have hlen : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × List (ℕ × ℕ) ↦ q.2.length)
        (encPair encEdgeKCore (encList (encPair encNat encNat))) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list (encPair encNat encNat)).comp (.snd _ _))
    have hb : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × List (ℕ × ℕ) ↦ q.1.1.2)
        (encPair encEdgeKCore (encList (encPair encNat encNat))) encNat :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
    have ht : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × List (ℕ × ℕ) ↦ q.1.2)
        (encPair encEdgeKCore (encList (encPair encNat encNat))) encNat :=
      (ComputableInPolyTime.snd _ _).comp (.fst _ _)
    have hG : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × List (ℕ × ℕ) ↦ q.1.1.1)
        (encPair encEdgeKCore (encList (encPair encNat encNat))) encGraph := by fun_prop
    have hfol : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × List (ℕ × ℕ) ↦
          followerCountList q.1.1.1 k q.2)
        (encPair encEdgeKCore (encList (encPair encNat encNat))) encNat :=
      computableInPolyTime_followerCountList_comp k hG (by fun_prop)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.binary_le' hlen hb)
      (ComputableInPolyTime.binary_le' ht hfol)
  let P : ((Cslib.Complexity.Graph × ℕ) × ℕ) → Finset (ℕ × ℕ) → Prop := fun p S ↦
    #S ≤ p.1.2 ∧ p.2 ≤ followerCountList p.1.1 k S.toList
  have hfol_toList : ∀ (G : Cslib.Complexity.Graph) (l : List (ℕ × ℕ)),
      followerCountList G k l = followerCountList G k l.toFinset.toList := fun G l ↦ by
    rw [followerCountList_eq_card_followers, followerCountList_eq_card_followers]
    congr 2
    ext p
    simp [mem_listToCandSet_iff]
  have hP : ∀ (p : (Cslib.Complexity.Graph × ℕ) × ℕ) (l : List (ℕ × ℕ)),
      l.Nodup → (∀ v ∈ l, v ∈ vs p) → (check (p, l) = true ↔ P p l.toFinset) := by
    intro p l hnd _
    simp only [check, P, Bool.and_eq_true, decide_eq_true_eq, List.toFinset_card_of_nodup hnd,
      hfol_toList p.1.1 l]
  have hmem := mem_NP_of_subsetWitness (encγ := encPair encNat encNat) (P := P) hvs hcheck hP
  have hEq : EdgeKCoreDecision k =
      {p | ∃ S : Finset (ℕ × ℕ), (∀ v ∈ S, v ∈ vs p) ∧ P p S} := by
    ext ⟨⟨G, b⟩, t⟩
    rw [mem_EdgeKCoreDecision_iff]
    constructor
    · intro ht
      obtain ⟨A, hfeas, hfol⟩ := exists_feasible_followerCountList_eq_opt G k b
      refine ⟨A.toFinset, fun e he ↦ (mem_candEdgePairs_iff G e).mpr
        (hfeas.2.2 e (List.mem_toFinset.mp he)), ?_, ?_⟩
      · rw [List.toFinset_card_of_nodup hfeas.1]; exact hfeas.2.1
      · rw [← hfol_toList G A, hfol]; exact ht
    · rintro ⟨S, _, hcard, hfol⟩
      have hlen : S.toList.length ≤ b := by rw [Finset.length_toList]; exact hcard
      exact hfol.trans (followerCountList_le_optFollowersGraph G k b hlen)
  rwa [hEq]

private def isFeasibleEdgeListBool (G : Cslib.Complexity.Graph) (b : ℕ)
    (A : List (ℕ × ℕ)) : Bool :=
  decide ((selectDistinct A (List.replicate A.length true)).length = A.length) &&
    decide (A.length ≤ b) &&
    A.all fun e ↦
      decide (e.1 ∈ G.vertices) && decide (e.2 ∈ G.vertices) &&
        decide (e.1 < e.2) && !G.adjBool e.1 e.2

private lemma isFeasibleEdgeListBool_eq_true_iff (G : Cslib.Complexity.Graph) (b : ℕ)
    (A : List (ℕ × ℕ)) :
    isFeasibleEdgeListBool G b A = true ↔ isFeasibleEdgeList G b A := by
  simp only [isFeasibleEdgeListBool, isFeasibleEdgeList, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.not_eq_true', length_selectDistinct_replicate, and_assoc]
  have hnodup : A.toFinset.card = A.length ↔ A.Nodup := by
    constructor
    · intro h
      rw [List.card_toFinset] at h
      exact (List.dedup_sublist A).eq_of_length h ▸ List.nodup_dedup A
    · exact List.toFinset_card_of_nodup
  rw [hnodup]

private lemma computableInPolyTime_isFeasibleEdgeListBool :
    ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × List (ℕ × ℕ) ↦
        isFeasibleEdgeListBool q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph encNat) (encList (encPair encNat encNat))) encBool := by
  unfold isFeasibleEdgeListBool
  let encA := encPair encNat encNat
  have hlenA : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × List (ℕ × ℕ) ↦ q.2.length)
      (encPair (encPair encGraph encNat) (encList encA)) encUnary :=
    (ComputableInPolyTime.length_list encA).comp (.snd _ _)
  have hrep : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × List (ℕ × ℕ) ↦ List.replicate q.2.length true)
      (encPair (encPair encGraph encNat) (encList encA)) encBits :=
    (ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits) fun _ ↦ rfl).comp hlenA
  have hsel : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × List (ℕ × ℕ) ↦
        (selectDistinct q.2 (List.replicate q.2.length true)).length)
      (encPair (encPair encGraph encNat) (encList encA)) encUnary :=
    (ComputableInPolyTime.length_list encA).comp
      ((computableInPolyTime_selectDistinct encA).comp ((ComputableInPolyTime.snd _ _).prod hrep))
  have hnd : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × List (ℕ × ℕ) ↦
        decide ((selectDistinct q.2 (List.replicate q.2.length true)).length = q.2.length))
      (encPair (encPair encGraph encNat) (encList encA)) encBool := by
    have hbeq := ComputableInPolyTime.unary_beq hsel hlenA
    convert hbeq using 1
  have hle : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × List (ℕ × ℕ) ↦ decide (q.2.length ≤ q.1.2))
      (encPair (encPair encGraph encNat) (encList encA)) encBool :=
    ComputableInPolyTime.binary_le'
      (ComputableInPolyTime.unary_to_binary.comp hlenA)
      ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
  have hall : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × List (ℕ × ℕ) ↦
        q.2.all fun e ↦
          decide (e.1 ∈ q.1.1.vertices) && decide (e.2 ∈ q.1.1.vertices) &&
            decide (e.1 < e.2) && !q.1.1.adjBool e.1 e.2)
      (encPair (encPair encGraph encNat) (encList encA)) encBool := by
    refine ComputableInPolyTime.allWithInput (.snd _ _) ?_
    have hG : ComputableInPolyTime
        (fun r : ((Cslib.Complexity.Graph × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ r.1.1.1)
        (encPair (encPair (encPair encGraph encNat) (encList encA)) encA) encGraph := by fun_prop
    have hV := encGraph_vertices_polyTime hG
    have he1 : ComputableInPolyTime
        (fun r : ((Cslib.Complexity.Graph × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ r.2.1)
        (encPair (encPair (encPair encGraph encNat) (encList encA)) encA) encNat :=
      (ComputableInPolyTime.fst _ _).comp (.snd _ _)
    have he2 : ComputableInPolyTime
        (fun r : ((Cslib.Complexity.Graph × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ r.2.2)
        (encPair (encPair (encPair encGraph encNat) (encList encA)) encA) encNat :=
      (ComputableInPolyTime.snd _ _).comp (.snd _ _)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.decide_mem hV he1)
          (ComputableInPolyTime.decide_mem hV he2))
        (ComputableInPolyTime.binary_lt' he1 he2))
      (ComputableInPolyTime.bool_not.comp
        (Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hG he1 he2))
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hnd hle) hall

private lemma length_encList_feasible_le (G : Cslib.Complexity.Graph) (b : ℕ)
    {A : List (ℕ × ℕ)} (hA : isFeasibleEdgeList G b A) :
    (encList (encPair encNat encNat) A).length ≤
      (Polynomial.C 6 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 2).eval
        (encPair encGraph encNat (G, b)).length := by
  let N := (encPair encGraph encNat (G, b)).length
  have hG_le_N : (encGraph G).length ≤ N := by
    dsimp only [N]
    rw [length_encPair]
    dsimp only
    omega
  have hV_le_G : (encList encNat G.vertices).length ≤ (encGraph G).length := by
    rw [encGraph_apply, length_encPair]
    dsimp only
    omega
  have hVlen_le_G : G.vertices.length ≤ (encGraph G).length := G.length_vertices_le_encGraph
  have hAlen : A.length ≤ N ^ 2 := by
    have hsub : A.toFinset ⊆ G.vertices.toFinset ×ˢ G.vertices.toFinset := fun e he ↦ by
      have hmem := hA.2.2 e (List.mem_toFinset.mp he)
      exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hmem.1, List.mem_toFinset.mpr hmem.2.1⟩
    calc A.length = #A.toFinset := (List.toFinset_card_of_nodup hA.1).symm
      _ ≤ #(G.vertices.toFinset ×ˢ G.vertices.toFinset) := Finset.card_le_card hsub
      _ = #G.vertices.toFinset * #G.vertices.toFinset := Finset.card_product _ _
      _ ≤ G.vertices.length * G.vertices.length :=
          Nat.mul_le_mul (List.toFinset_card_le _) (List.toFinset_card_le _)
      _ ≤ (encGraph G).length * (encGraph G).length := Nat.mul_le_mul hVlen_le_G hVlen_le_G
      _ ≤ N * N := Nat.mul_le_mul hG_le_N hG_le_N
      _ = N ^ 2 := (sq N).symm
  have he_le : ∀ e ∈ A, 2 * (encPair encNat encNat e).length + 1 ≤ 6 * N + 3 := fun e he ↦ by
    have hmem := hA.2.2 e he
    have h1 : (encNat e.1).length ≤ N :=
      (length_le_encList_of_mem encNat hmem.1).trans (hV_le_G.trans hG_le_N)
    have h2 : (encNat e.2).length ≤ N :=
      (length_le_encList_of_mem encNat hmem.2.1).trans (hV_le_G.trans hG_le_N)
    rw [length_encPair]
    omega
  have hsum_le : (encList (encPair encNat encNat) A).length ≤ A.length * (6 * N + 3) := by
    rw [length_encList]
    have h := List.sum_le_length_nsmul (A.map fun e ↦ 2 * (encPair encNat encNat e).length + 1)
      (6 * N + 3) fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
        exact he_le e he
    simpa only [List.length_map, smul_eq_mul] using h
  have hfin : (encList (encPair encNat encNat) A).length ≤
      (Polynomial.C 6 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 2).eval N :=
    calc (encList (encPair encNat encNat) A).length
        ≤ A.length * (6 * N + 3) := hsum_le
      _ ≤ N ^ 2 * (6 * N + 3) := Nat.mul_le_mul_right _ hAlen
      _ = (Polynomial.C 6 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 2).eval N := by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          ring
  exact hfin

/-- **Edge $k$-Core as an `NPOptimizationProblem`** at fixed core threshold `k`: given `(G, b)`,
find a feasible list `A` of at most `b` candidate edges maximizing `followerCountList G k A`. -/
def edgeKCoreNPO (k : ℕ) :
    NPOptimizationProblem (encPair encGraph encNat) (encList (encPair encNat encNat)) where
  Feasible := fun p A ↦ isFeasibleEdgeList p.1 p.2 A
  exists_feasible := fun _ ↦ ⟨[], List.nodup_nil, Nat.zero_le _, fun _ h ↦ by simp at h⟩
  feasible_mem_P :=
    ⟨fun q ↦ isFeasibleEdgeListBool q.1.1 q.1.2 q.2,
      computableInPolyTime_isFeasibleEdgeListBool,
      fun ⟨⟨G, b⟩, A⟩ ↦ (isFeasibleEdgeListBool_eq_true_iff G b A).symm⟩
  solution_length_bound :=
    ⟨Polynomial.C 6 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 2,
      fun ⟨G, b⟩ _ hA ↦ length_encList_feasible_le G b hA⟩
  value := fun q ↦ followerCountList q.1.1 k q.2
  computableInPolyTime_value :=
    computableInPolyTime_followerCountList_comp k (by fun_prop) (by fun_prop)
  goal := .maximize

theorem edgeKCoreNPO_feasible_iff (k : ℕ) (G : Cslib.Complexity.Graph) (b : ℕ)
    (A : List (ℕ × ℕ)) :
    (edgeKCoreNPO k).Feasible (G, b) A ↔ isFeasibleEdgeList G b A :=
  Iff.rfl

theorem edgeKCoreNPO_value_eq (k : ℕ) (G : Cslib.Complexity.Graph) (b : ℕ) (A : List (ℕ × ℕ)) :
    (edgeKCoreNPO k).value ((G, b), A) = followerCountList G k A := by
  unfold edgeKCoreNPO; rfl

theorem edgeKCoreNPO_goal_eq (k : ℕ) : (edgeKCoreNPO k).goal = .maximize := by
  unfold edgeKCoreNPO; rfl

end NPMembershipAndNPO

end Papers.arxiv_1906_12334
