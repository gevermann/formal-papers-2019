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

public import CslibFrontier.Computability.PCP.Approximation.LabelCover

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.TowerTable.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.PCP.Approximation.LabelCover.Incidence
import CslibFrontier.Computability.PCP.Approximation.LabelCover.Repetition
import CslibFrontier.Computability.PCP.Approximation.LabelCover.SmallSoundness
import CslibFrontier.Computability.PCP.Approximation.MaxCSP
import CslibFrontier.Computability.PCP.DegreeReduction
import CslibFrontier.Computability.PCP.Encoded.Count
import CslibFrontier.Computability.PCP.Encoded.DegreeReduction
import CslibFrontier.Foundations.Data.BitString.Enumeration
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-!
# Bi-Regular Label Cover with Arbitrarily Small Soundness

This module strengthens the parallel-repetition Label Cover hardness of `CslibFrontier`
(`GapTwoCSP_npHard`, Dinur's executable degree reduction, incidence projections, and Raz–Holenstein
parallel repetition) to produce **bi-regular** Label Cover instances: every active left vertex has
uniform left-degree `dL > 0` and every active right vertex has uniform right-degree `dR > 0`.

Bi-regularity is the exact structural input needed by Feige's hypergrid reduction from Label Cover
to Maximum Coverage (used in `FeigeMaxCoverage.lean` to prove Theorem 2 of `arXiv:1906.12334`).

## Main definitions

* `Papers.arxiv_1906_12334.IsBiRegularLabelCover`: structural predicate requiring a well-formed,
  nonempty Label Cover graph with uniform positive left and right degrees on active vertices.
* `Papers.arxiv_1906_12334.GapBiRegularLabelCover`: restriction of `GapLabelCover` to
  bi-regular Label Cover instances.
* `Papers.arxiv_1906_12334.doubleDeloop`: degree-preserving loop removal doubling vertices and
  edges while preserving exact `unsatVal` and both in-degree and out-degree regularity.

## Main results

* `Papers.arxiv_1906_12334.exists_biRegular_GapLabelCover_npHard`: for every `δ ∈ (0, 1)`,
  there exists `r ≥ 1` such that `GapBiRegularLabelCover` over `r`-tuples of the 128-symbol PCP
  alphabet has perfect completeness, soundness `δ`, and is `PromiseProblem.NPHard`.
-/

public section

namespace Papers.arxiv_1906_12334

open Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded Finset Turing.MultiTapeTM

/-- A Label Cover instance `g` is bi-regular and non-degenerate if it is well-formed, has at least
one edge, and admits positive left and right degrees `dL, dR` such that every active left vertex
has exact left-degree `dL` and every active right vertex has exact right-degree `dR`. -/
structure IsBiRegularLabelCover {β γ : Type} (g : Cslib.PCP.Encoded.Graph (β → γ)) : Prop where
  /-- All edge endpoints lie below `g.vertices`. -/
  wellFormed : g.WellFormed
  /-- The instance has at least one edge. -/
  edges_nonempty : g.edges ≠ []
  /-- Positive uniform left and right degrees `dL, dR` on active vertices. -/
  exists_degrees : ∃ dL dR : ℕ, 0 < dL ∧ 0 < dR ∧
    (∀ u, (∃ e ∈ g.edges, e.src = u) → g.edges.countP (fun e ↦ e.src == u) = dL) ∧
    (∀ v, (∃ e ∈ g.edges, e.dst = v) → g.edges.countP (fun e ↦ e.dst == v) = dR)

/-- The gap problem of bi-regular Label Cover, obtained by restricting `GapLabelCover` to
bi-regular instances. -/
noncomputable def GapBiRegularLabelCover (β γ : Type) [DecidableEq γ] (c s : ℝ) :
    PromiseProblem (Cslib.PCP.Encoded.Graph (β → γ)) :=
  (GapLabelCover β γ c s).restrict {g | IsBiRegularLabelCover g}

theorem mem_yes_GapBiRegularLabelCover {β γ : Type} [DecidableEq γ] {c s : ℝ}
    {g : Cslib.PCP.Encoded.Graph (β → γ)} :
    g ∈ (GapBiRegularLabelCover β γ c s).yes ↔
      c ≤ 1 - (g.toGraph projectionEval).unsatVal ∧ IsBiRegularLabelCover g := by
  simp [GapBiRegularLabelCover, GapLabelCover]

theorem mem_no_GapBiRegularLabelCover {β γ : Type} [DecidableEq γ] {c s : ℝ}
    {g : Cslib.PCP.Encoded.Graph (β → γ)} :
    g ∈ (GapBiRegularLabelCover β γ c s).no ↔
      (1 - (g.toGraph projectionEval).unsatVal ≤ s ∧ s < c) ∧ IsBiRegularLabelCover g := by
  simp [GapBiRegularLabelCover, GapLabelCover]

section Helpers

private lemma countP_eq_card_filter_get {α : Type*} (p : α → Bool) (l : List α) :
    l.countP p = #{i : Fin l.length | p (l.get i) = true} := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons, ih]
    change #{i : Fin l.length | p (l.get i) = true} + (if p a then 1 else 0) =
      #{i : Fin (l.length + 1) | p ((a :: l).get i) = true}
    rw [Fin.card_filter_univ_succ', add_comm]
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    congr

private lemma countP_eq_card_filter_equiv {α ι : Type*} [Fintype ι] (l : List α) (f : ι → α)
    (enum : List.Enumeration l f) (p : α → Bool) :
    l.countP p = #{x : ι | p (f x) = true} := by
  rw [countP_eq_card_filter_get]
  refine Finset.card_bij (fun i _ ↦ enum.equiv i) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ enum.equiv.injective h) (fun x hx ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rwa [← enum.get_eq i]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨enum.equiv.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      enum.equiv.apply_symm_apply x⟩
    rw [enum.get_eq, enum.equiv.apply_symm_apply]
    exact hx

end Helpers

section Pipeline

private abbrev PCPAlpha : Type := Bool × (Fin 6 → Bool)
private abbrev ExpLabel : Type := Cslib.RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257

private def pcpA0 : PCPAlpha := (false, fun _ ↦ false)
private def pcpA1 : PCPAlpha := (true, fun _ ↦ false)

private lemma pcpA0_ne_pcpA1 : pcpA0 ≠ pcpA1 := by decide

private def pcpAlphabetList : List PCPAlpha :=
  (Cslib.BitString.enum 6).flatMap fun w ↦ [(false, w), (true, w)]

private lemma mem_pcpAlphabetList (p : PCPAlpha) : p ∈ pcpAlphabetList := by
  rcases p with ⟨b, w⟩
  cases b <;> simp [pcpAlphabetList]

private def pcpPairsList : List (PCPAlpha × PCPAlpha) :=
  pcpAlphabetList.flatMap fun a ↦ pcpAlphabetList.map fun b ↦ (a, b)

private lemma mem_pcpPairsList (p : PCPAlpha × PCPAlpha) : p ∈ pcpPairsList :=
  List.mem_flatMap.mpr ⟨p.1, mem_pcpAlphabetList _, List.mem_map.mpr
    ⟨p.2, mem_pcpAlphabetList _, rfl⟩⟩

private noncomputable def univList (D : Type) [Fintype D] : List D :=
  (Finset.univ : Finset D).toList

private lemma nodup_univList (D : Type) [Fintype D] : (univList D).Nodup :=
  Finset.nodup_toList _

private lemma mem_univList {D : Type} [Fintype D] (d : D) : d ∈ univList D :=
  Finset.mem_toList.mpr (Finset.mem_univ d)

private lemma length_univList (D : Type) [Fintype D] : (univList D).length = Fintype.card D :=
  Finset.length_toList _

private lemma one_add_pos (n : ℕ) : 0 < 1 + n := by omega

/-! ### Stage 1: Ensuring a non-empty edge list -/

private def trivialSatCSP : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool) :=
  ⟨1, [⟨0, 0, fun _ _ ↦ true⟩]⟩

private def ensureNonempty (g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)) :
    Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool) :=
  if g.edges.isEmpty then trivialSatCSP else g

private lemma edges_nonempty_ensureNonempty
    (g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)) :
    (ensureNonempty g).edges ≠ [] := by
  unfold ensureNonempty
  split_ifs with h
  · simp [trivialSatCSP]
  · intro hempty
    exact h (by simp [hempty])

private lemma satisfiable_ensureNonempty_iff
    (g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)) :
    ((ensureNonempty g).toGraph id).Satisfiable ↔ (g.toGraph id).Satisfiable := by
  by_cases h : g.edges.isEmpty = true
  · have hEq : ensureNonempty g = trivialSatCSP := by simp [ensureNonempty, h]
    rw [hEq]
    have hempty : g.edges = [] := List.isEmpty_iff.mp h
    constructor
    · intro _
      refine ⟨fun _ ↦ pcpA0, fun i ↦ ?_⟩
      exfalso
      have hi := i.isLt
      simp [hempty] at hi
    · intro _
      exact ⟨fun _ ↦ pcpA0, fun i ↦ by
        simp [trivialSatCSP, ConstraintGraph.Satisfies, Graph.toGraph]⟩
  · have hEq : ensureNonempty g = g := by simp [ensureNonempty, h]
    rw [hEq]

private lemma unsatVal_ensureNonempty
    (g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)) :
    ((ensureNonempty g).toGraph id).unsatVal = (g.toGraph id).unsatVal := by
  by_cases h : g.edges.isEmpty = true
  · have hEq : ensureNonempty g = trivialSatCSP := by simp [ensureNonempty, h]
    rw [hEq]
    have hempty : g.edges = [] := List.isEmpty_iff.mp h
    have hsat1 : (trivialSatCSP.toGraph id).Satisfiable :=
      ⟨fun _ ↦ pcpA0, fun i ↦ by simp [trivialSatCSP, ConstraintGraph.Satisfies, Graph.toGraph]⟩
    have hsat2 : (g.toGraph id).Satisfiable := by
      refine ⟨fun _ ↦ pcpA0, fun i ↦ ?_⟩
      have hi := i.isLt
      simp [hempty] at hi
    have : Nonempty PCPAlpha := ⟨pcpA0⟩
    rw [(ConstraintGraph.unsatVal_eq_zero_iff _).mpr hsat1,
      (ConstraintGraph.unsatVal_eq_zero_iff _).mpr hsat2]
  · have hEq : ensureNonempty g = g := by simp [ensureNonempty, h]
    rw [hEq]

private lemma isPolyTime_ensureNonempty :
    ComputableInPolyTime ensureNonempty
      (Graph.encoding encConstraintTable) (Graph.encoding encConstraintTable) := by
  have hg : ComputableInPolyTime (fun g : Graph (PCPAlpha → PCPAlpha → Bool) ↦ g)
      (Graph.encoding encConstraintTable) (Graph.encoding encConstraintTable) := .id'
  have hcond : ComputableInPolyTime (fun g : Graph (PCPAlpha → PCPAlpha → Bool) ↦ g.edges.isEmpty)
      (Graph.encoding encConstraintTable) encBool :=
    (ComputableInPolyTime.listIsEmpty' (Edge.encoding encConstraintTable)).comp
      (Graph.isPolyTime_edges hg)
  unfold ensureNonempty
  exact ComputableInPolyTime.ite' hcond (.const trivialSatCSP) hg

/-! ### Stage 2: Regularization via Dinur's executable degree reduction -/

private def evalTable (c : Option (Bool × (PCPAlpha → PCPAlpha → Bool))) :
    PCPAlpha → PCPAlpha → Bool :=
  Graph.degreeReduceEval id c

private noncomputable def regularizeCSPWith {D : Type} [Fintype D]
    (rotate : ℕ × (ℕ × D) → ℕ × D) (g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)) :
    Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool) :=
  let dr := g.degreeReduce (fun _ _ ↦ true) rotate (univList D)
  ⟨dr.vertices, dr.edges.map fun e ↦ ⟨e.src, e.dst, evalTable e.constraint⟩⟩

private lemma unsatFrac_regularizeCSPWith {D : Type} [Fintype D] (rotate : ℕ × (ℕ × D) → ℕ × D)
    (g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)) (σ : ℕ → PCPAlpha) :
    ((regularizeCSPWith rotate g).toGraph id).unsatFrac σ =
      ((g.degreeReduce (fun _ _ ↦ true) rotate (univList D)).toGraph
        (Graph.degreeReduceEval id)).unsatFrac σ := by
  rw [Graph.unsatFrac_toGraph, Graph.unsatFrac_toGraph]
  simp only [regularizeCSPWith, List.countP_map, List.length_map, Function.comp_def, id_eq,
    evalTable]

private lemma unsatVal_regularizeCSPWith {D : Type} [Fintype D] (rotate : ℕ × (ℕ × D) → ℕ × D)
    (g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)) :
    ((regularizeCSPWith rotate g).toGraph id).unsatVal =
      ((g.degreeReduce (fun _ _ ↦ true) rotate (univList D)).toGraph
        (Graph.degreeReduceEval id)).unsatVal := by
  have : Nonempty PCPAlpha := ⟨pcpA0⟩
  refine le_antisymm ?_ ((ConstraintGraph.le_unsatVal_iff _).2 fun σ ↦ ?_)
  · refine (ConstraintGraph.le_unsatVal_iff _).2 fun σ ↦ ?_
    rw [← unsatFrac_regularizeCSPWith]
    exact ConstraintGraph.unsatVal_le _ σ
  · rw [unsatFrac_regularizeCSPWith]
    exact ConstraintGraph.unsatVal_le _ σ

private lemma length_edges_regularizeCSPWith {D : Type} [Fintype D] (rotate : ℕ × (ℕ × D) → ℕ × D)
    (g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)) :
    (regularizeCSPWith rotate g).edges.length = 2 * g.edges.length * (1 + Fintype.card D) := by
  simp only [regularizeCSPWith, List.length_map, Graph.length_edges_degreeReduce, length_univList]

private lemma wellFormed_regularizeCSPWith {D : Type} [Fintype D]
    (family : (n : ℕ) → Cslib.RotationMap (Fin n) D) (rotate : ℕ × (ℕ × D) → ℕ × D)
    (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
      (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
    (g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)) :
    (regularizeCSPWith rotate g).WellFormed := by
  have hwf := g.wellFormed_degreeReduce (fun _ _ ↦ true) family rotate hrotate (univList D)
  intro e he
  rcases List.mem_map.mp he with ⟨d, hd, rfl⟩
  exact hwf d hd

private lemma halfEdgeNumber_surj {m v : ℕ} (hv : v < 2 * m) :
    ∃ p : Fin m × Bool, Graph.halfEdgeNumber (p.1.val, p.2) = v := by
  refine ⟨(⟨v / 2, by omega⟩, v % 2 == 1), ?_⟩
  simp only [Graph.halfEdgeNumber]
  by_cases hodd : v % 2 = 1
  · simp only [hodd, beq_self_eq_true, ↓reduceIte]; omega
  · have heven : v % 2 = 0 := by omega
    simp only [heven, beq_iff_eq, zero_ne_one, ↓reduceIte]; omega

private lemma regularizeCSPWith_src_regular {D : Type} [Fintype D]
    (rotate : ℕ × (ℕ × D) → ℕ × D) (g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool))
    {v : ℕ} (hv : v < (regularizeCSPWith rotate g).vertices) :
    (regularizeCSPWith rotate g).edges.countP (fun e ↦ e.src == v) = 1 + Fintype.card D := by
  classical
  let dr := g.degreeReduce (fun _ _ ↦ true) rotate (univList D)
  have hmap : (regularizeCSPWith rotate g).edges.countP (fun e ↦ e.src == v) =
      dr.edges.countP (fun e ↦ e.src == v) := by
    simp [regularizeCSPWith, dr, List.countP_map, Function.comp_def]
  rw [hmap]
  let enum := g.degreeReduceEnumeration (fun _ _ ↦ true) rotate (univList D)
    (nodup_univList D) mem_univList
  rw [countP_eq_card_filter_equiv dr.edges _ enum]
  obtain ⟨w, hw⟩ := halfEdgeNumber_surj (m := g.edges.length) (v := v) hv
  have hset : (Finset.univ.filter fun p : (Fin g.edges.length × Bool) × (Unit ⊕ D) ↦
      ((g.degreeReduceEdge (fun _ _ ↦ true) rotate (Graph.numberDart p)).src == v) = true) =
      Finset.univ.image (fun d : Unit ⊕ D ↦ (w, d)) := by
    ext ⟨u, d⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Graph.src_degreeReduceEdge,
      Graph.numberDart, beq_iff_eq, Finset.mem_image, Prod.mk.injEq, exists_eq_right]
    constructor
    · intro h
      have hinj := Graph.halfEdgeNumber_fin_injective g.edges.length (h.trans hw.symm)
      exact hinj.symm
    · rintro rfl
      exact hw
  rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_univ,
    Fintype.card_sum, Fintype.card_unit]

private lemma card_neighbor_eq {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (R : Cslib.RotationMap V D) (w : V) :
    #{p : V × D | R.neighbor p.1 p.2 = w} = Fintype.card D := by
  rw [← Finset.card_univ]
  symm
  refine Finset.card_bij (fun d _ ↦ R.rot (w, d)) (fun d _ ↦ ?_)
    (fun d₁ _ d₂ _ h ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Cslib.RotationMap.neighbor_def,
      Prod.mk.eta, Cslib.RotationMap.rot_rot]
  · have hinv := congrArg R.rot h
    simp only [Cslib.RotationMap.rot_rot, Prod.mk.injEq] at hinv
    exact hinv.2
  · have hne : (R.rot p).1 = w := (Finset.mem_filter.mp hp).2
    refine ⟨(R.rot p).2, Finset.mem_univ _, ?_⟩
    have hpair : (w, (R.rot p).2) = R.rot p := Prod.ext hne.symm rfl
    rw [hpair, Cslib.RotationMap.rot_rot]

private lemma regularizeCSPWith_dst_regular {D : Type} [Fintype D]
    (family : (n : ℕ) → Cslib.RotationMap (Fin n) D) (rotate : ℕ × (ℕ × D) → ℕ × D)
    (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
      (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
    (g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool))
    {v : ℕ} (hv : v < (regularizeCSPWith rotate g).vertices) :
    (regularizeCSPWith rotate g).edges.countP (fun e ↦ e.dst == v) = 1 + Fintype.card D := by
  classical
  let dr := g.degreeReduce (fun _ _ ↦ true) rotate (univList D)
  have hmap : (regularizeCSPWith rotate g).edges.countP (fun e ↦ e.dst == v) =
      dr.edges.countP (fun e ↦ e.dst == v) := by
    simp [regularizeCSPWith, dr, List.countP_map, Function.comp_def]
  rw [hmap]
  let enum := g.degreeReduceEnumeration (fun _ _ ↦ true) rotate (univList D)
    (nodup_univList D) mem_univList
  let R := ((g.toGraph id).degreeReduce (g.cloudFamily id (fun _ _ ↦ true) family)).graph
  have htog := g.toGraph_degreeReduce id (fun _ _ ↦ true) family rotate hrotate
    (univList D) (nodup_univList D) mem_univList
  have hdst : ∀ i : Fin dr.edges.length,
      (dr.edges.get i).dst =
        Graph.halfEdgeNumber ((R.neighbor (enum.equiv i).1 (enum.equiv i).2).1.val,
          (R.neighbor (enum.equiv i).1 (enum.equiv i).2).2) := fun i ↦
    congrFun (congrArg ConstraintGraph.dst htog) i
  rw [countP_eq_card_filter_get]
  obtain ⟨w, hw⟩ := halfEdgeNumber_surj (m := g.edges.length) (v := v) hv
  have hcard1 : #{i : Fin dr.edges.length | ((dr.edges.get i).dst == v) = true} =
      #{p : (Fin g.edges.length × Bool) × (Unit ⊕ D) | R.neighbor p.1 p.2 = w} := by
    refine Finset.card_bij (fun i _ ↦ enum.equiv i) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ enum.equiv.injective h) (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hi ⊢
      rw [hdst i] at hi
      exact Graph.halfEdgeNumber_fin_injective g.edges.length (hi.trans hw.symm)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨enum.equiv.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        enum.equiv.apply_symm_apply p⟩
      simp only [beq_iff_eq, hdst, enum.equiv.apply_symm_apply, hp, hw]
  rw [hcard1, card_neighbor_eq R w, Fintype.card_sum, Fintype.card_unit]

private lemma satisfiable_regularizeCSPWith {D : Type} [Fintype D]
    (family : (n : ℕ) → Cslib.RotationMap (Fin n) D) (rotate : ℕ × (ℕ × D) → ℕ × D)
    (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
      (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
    {g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)}
    (hg : (g.toGraph id).Satisfiable) : ((regularizeCSPWith rotate g).toGraph id).Satisfiable := by
  classical
  have : Nonempty PCPAlpha := ⟨pcpA0⟩
  rw [← ConstraintGraph.unsatVal_eq_zero_iff, unsatVal_regularizeCSPWith,
    ConstraintGraph.unsatVal_eq_zero_iff,
    g.satisfiable_degreeReduce_iff id (fun _ _ ↦ true) family rotate hrotate
      (univList D) (nodup_univList D) mem_univList]
  exact (g.toGraph id).satisfiable_degreeReduce _ hg

private lemma le_unsatVal_regularizeCSPWith {D : Type} [Fintype D]
    (family : (n : ℕ) → Cslib.RotationMap (Fin n) D) (rotate : ℕ × (ℕ × D) → ℕ × D)
    (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
      (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
    (μ : ℝ) (hgap : ∀ n, (family n).spectralExpansion ≤ μ)
    (g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)) :
    min 1 ((1 - μ) * Fintype.card D) / (2 * (1 + Fintype.card D)) * (g.toGraph id).unsatVal ≤
      ((regularizeCSPWith rotate g).toGraph id).unsatVal := by
  classical
  have : Nonempty PCPAlpha := ⟨pcpA0⟩
  rw [unsatVal_regularizeCSPWith]
  exact g.le_unsatVal_degreeReduce id (fun _ _ ↦ true) family rotate hrotate
    (univList D) (nodup_univList D) mem_univList μ hgap

private noncomputable def regularizeCSP (g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)) :
    Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool) :=
  regularizeCSPWith Cslib.RotationMap.arithmeticExpanderRotate g

private noncomputable def regFactor : ℝ :=
  min 1 ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) * Fintype.card ExpLabel) /
    (2 * (1 + Fintype.card ExpLabel))

private lemma regFactor_pos : 0 < regFactor := by
  unfold regFactor
  have hcard : 0 < (Fintype.card ExpLabel : ℝ) := by
    have : Nonempty ExpLabel := ⟨Sum.inl (⟨0, by positivity⟩, (⟨0, 0⟩, ⟨0, 0⟩))⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have h1 : (0 : ℝ) < 1 - (1 - 9 / (400 * (257 : ℝ) ^ 16)) := by norm_num
  have hmin : 0 < min (1 : ℝ) ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) * Fintype.card ExpLabel) :=
    lt_min zero_lt_one (mul_pos h1 hcard)
  have hden : (0 : ℝ) < 2 * (1 + Fintype.card ExpLabel) := by positivity
  exact div_pos hmin hden

private lemma regFactor_le_one : regFactor ≤ 1 := by
  unfold regFactor
  have hmin : min (1 : ℝ) ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) * Fintype.card ExpLabel) ≤ 1 :=
    min_le_left _ _
  have hden : (1 : ℝ) ≤ 2 * (1 + Fintype.card ExpLabel) := by
    have : (0 : ℝ) ≤ Fintype.card ExpLabel := Nat.cast_nonneg _
    linarith
  exact (div_le_one (by linarith)).mpr (hmin.trans hden)

private lemma regFactor_mul_unsatVal_le (g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)) :
    regFactor * (g.toGraph id).unsatVal ≤ ((regularizeCSP g).toGraph id).unsatVal :=
  le_unsatVal_regularizeCSPWith Cslib.RotationMap.arithmeticExpander
    Cslib.RotationMap.arithmeticExpanderRotate Cslib.RotationMap.arithmeticExpanderRotate_eq
    (1 - 9 / (400 * (257 : ℝ) ^ 16)) Cslib.RotationMap.spectralExpansion_arithmeticExpander_le g

private lemma isPolyTime_regularizeCSP :
    ComputableInPolyTime regularizeCSP
      (Graph.encoding encConstraintTable) (Graph.encoding encConstraintTable) := by
  let _ : FinEnum (ZMod 257) := FinEnum.ofEquiv (Fin 257) (ZMod.finEquiv 257).toEquiv.symm
  have hrot := Cslib.RotationMap.polytime_arithmeticExpanderRotate (encFinEnum ExpLabel)
  have hdr := Graph.isPolyTime_degreeReduce (C := PCPAlpha → PCPAlpha → Bool)
    (enc := encConstraintTable) (labelEncoding := encFinEnum ExpLabel)
    (fun _ _ ↦ true) (univList ExpLabel) Cslib.RotationMap.arithmeticExpanderRotate hrot
  have heval : ComputableInPolyTime evalTable
      (Graph.encDegreeReduceConstraint (encConstraintTable (α := PCPAlpha)))
      (encConstraintTable (α := PCPAlpha)) := .of_finite _
  let mapEdge : Edge (Option (Bool × (PCPAlpha → PCPAlpha → Bool))) →
      Edge (PCPAlpha → PCPAlpha → Bool) := fun e ↦ ⟨e.src, e.dst, evalTable e.constraint⟩
  have hmapEdge : ComputableInPolyTime mapEdge
      (Edge.encoding (Graph.encDegreeReduceConstraint encConstraintTable))
      (Edge.encoding encConstraintTable) :=
    Edge.isPolyTime_mk (Edge.isPolyTime_src .id') (Edge.isPolyTime_dst .id')
      (heval.comp (Edge.isPolyTime_constraint .id'))
  have hedges : ComputableInPolyTime (fun g ↦ (regularizeCSP g).edges)
      (Graph.encoding encConstraintTable) (encList (Edge.encoding encConstraintTable)) :=
    (ComputableInPolyTime.map hmapEdge).comp (Graph.isPolyTime_edges hdr)
  exact Graph.isPolyTime_mk (Graph.isPolyTime_vertices hdr) hedges

/-! ### Stage 3: Degree-preserving loop removal (`doubleDeloop`) -/

/-- Replace each self-loop at `u` by a 2-cycle between `2u` and `2u + 1` checking the diagonal
constraint on the source endpoint, and each non-loop `(u, v)` by two disjoint copies `(2u, 2v)` and
`(2u + 1, 2v + 1)`. Preserves exact `unsatVal`, eliminates all loops, and preserves both in-degree
and out-degree regularity. -/
def doubleDeloopEdge {α : Type} (d : Edge (α → α → Bool)) : List (Edge (α → α → Bool)) :=
  if d.src == d.dst then
    [⟨2 * d.src, 2 * d.src + 1, fun a _ ↦ d.constraint a a⟩,
     ⟨2 * d.src + 1, 2 * d.src, fun a _ ↦ d.constraint a a⟩]
  else
    [⟨2 * d.src, 2 * d.dst, d.constraint⟩,
     ⟨2 * d.src + 1, 2 * d.dst + 1, d.constraint⟩]

/-- Degree-preserving loop removal on binary constraint graphs. -/
def doubleDeloop {α : Type} (g : Cslib.PCP.Encoded.Graph (α → α → Bool)) :
    Cslib.PCP.Encoded.Graph (α → α → Bool) :=
  ⟨2 * g.vertices, g.edges.flatMap doubleDeloopEdge⟩

/-- `doubleDeloop` doubles the number of edges. -/
theorem length_edges_doubleDeloop {α : Type} (g : Cslib.PCP.Encoded.Graph (α → α → Bool)) :
    (doubleDeloop g).edges.length = 2 * g.edges.length := by
  have h2 : ∀ d : Edge (α → α → Bool), (doubleDeloopEdge d).length = 2 := fun d ↦ by
    unfold doubleDeloopEdge; split_ifs <;> rfl
  simp [doubleDeloop, List.length_flatMap, h2, List.map_const', List.sum_replicate, Nat.mul_comm]

/-- `doubleDeloop` produces a loopless graph. -/
private theorem isLoopless_doubleDeloop {α : Type} (g : Cslib.PCP.Encoded.Graph (α → α → Bool)) :
    (doubleDeloop g).IsLoopless := by
  intro e he
  rcases List.mem_flatMap.mp he with ⟨d, _, hed⟩
  unfold doubleDeloopEdge at hed
  split_ifs at hed with h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hed
    rcases hed with rfl | rfl <;> dsimp <;> omega
  · have hne : d.src ≠ d.dst := by simpa using h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hed
    rcases hed with rfl | rfl <;> dsimp <;> omega

/-- `doubleDeloop` preserves well-formedness. -/
theorem wellFormed_doubleDeloop {α : Type} {g : Cslib.PCP.Encoded.Graph (α → α → Bool)}
    (hg : g.WellFormed) : (doubleDeloop g).WellFormed := by
  intro e he
  rcases List.mem_flatMap.mp he with ⟨d, hd, hed⟩
  obtain ⟨hsrc, hdst⟩ := hg d hd
  unfold doubleDeloopEdge at hed
  split_ifs at hed with h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hed
    rcases hed with rfl | rfl <;>
      exact ⟨by dsimp [doubleDeloop]; omega, by dsimp [doubleDeloop]; omega⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hed
    rcases hed with rfl | rfl <;>
      exact ⟨by dsimp [doubleDeloop]; omega, by dsimp [doubleDeloop]; omega⟩

private lemma countP_pair_eq (a w : ℕ) :
    (if (2 * a == w) = true then 1 else 0) + (if (2 * a + 1 == w) = true then 1 else 0) =
      if (a == w / 2) = true then 1 else 0 := by
  simp only [beq_iff_eq]
  split_ifs <;> omega

/-- `doubleDeloop` preserves exact out-degrees: vertex `w` inherits the out-degree of `w / 2`. -/
theorem countP_src_doubleDeloop {α : Type} (g : Cslib.PCP.Encoded.Graph (α → α → Bool)) (w : ℕ) :
    (doubleDeloop g).edges.countP (fun e ↦ e.src == w) =
      g.edges.countP (fun e ↦ e.src == w / 2) := by
  rw [doubleDeloop, List.countP_flatMap]
  induction g.edges with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.countP_cons, ih]
    have hedge : (doubleDeloopEdge d).countP (fun e ↦ e.src == w) =
        if (d.src == w / 2) = true then 1 else 0 := by
      unfold doubleDeloopEdge
      cases h : (d.src == d.dst)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.countP_cons, List.countP_nil, Nat.zero_add]
        rw [Nat.add_comm]
        exact countP_pair_eq d.src w
      · simp only [↓reduceIte, List.countP_cons, List.countP_nil, Nat.zero_add]
        rw [Nat.add_comm]
        exact countP_pair_eq d.src w
    rw [hedge]
    split_ifs <;> omega

/-- `doubleDeloop` preserves exact in-degrees: vertex `w` inherits the in-degree of `w / 2`. -/
theorem countP_dst_doubleDeloop {α : Type} (g : Cslib.PCP.Encoded.Graph (α → α → Bool)) (w : ℕ) :
    (doubleDeloop g).edges.countP (fun e ↦ e.dst == w) =
      g.edges.countP (fun e ↦ e.dst == w / 2) := by
  rw [doubleDeloop, List.countP_flatMap]
  induction g.edges with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.countP_cons, ih]
    have hedge : (doubleDeloopEdge d).countP (fun e ↦ e.dst == w) =
        if (d.dst == w / 2) = true then 1 else 0 := by
      unfold doubleDeloopEdge
      cases h : (d.src == d.dst)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.countP_cons, List.countP_nil, Nat.zero_add]
        rw [Nat.add_comm]
        exact countP_pair_eq d.dst w
      · have heq : d.src = d.dst := by simpa using h
        simp only [↓reduceIte, List.countP_cons, List.countP_nil, Nat.zero_add, heq]
        exact countP_pair_eq d.dst w
    rw [hedge]
    split_ifs <;> omega

private lemma countP_unsat_doubleDeloop {α : Type} (g : Cslib.PCP.Encoded.Graph (α → α → Bool))
    (τ : ℕ → α) :
    (doubleDeloop g).edges.countP (fun d ↦ !d.constraint (τ d.src) (τ d.dst)) =
      g.edges.countP (fun d ↦ !d.constraint (τ (2 * d.src)) (τ (2 * d.dst))) +
      g.edges.countP (fun d ↦ !d.constraint (τ (2 * d.src + 1)) (τ (2 * d.dst + 1))) := by
  rw [doubleDeloop, List.countP_flatMap]
  induction g.edges with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.countP_cons, ih]
    have hedge : (doubleDeloopEdge d).countP (fun e ↦ !e.constraint (τ e.src) (τ e.dst)) =
        (if (!d.constraint (τ (2 * d.src)) (τ (2 * d.dst))) = true then 1 else 0) +
        (if (!d.constraint (τ (2 * d.src + 1)) (τ (2 * d.dst + 1))) = true then 1 else 0) := by
      unfold doubleDeloopEdge
      cases h : (d.src == d.dst)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.countP_cons, List.countP_nil, Nat.zero_add]
        omega
      · have heq : d.src = d.dst := by simpa using h
        simp only [↓reduceIte, List.countP_cons, List.countP_nil, Nat.zero_add, heq]
        omega
    rw [hedge]
    split_ifs <;> omega

/-- `doubleDeloop` preserves `unsatVal` exactly. -/
theorem unsatVal_doubleDeloop {α : Type} [Nonempty α]
    (g : Cslib.PCP.Encoded.Graph (α → α → Bool)) :
    ((doubleDeloop g).toGraph id).unsatVal = (g.toGraph id).unsatVal := by
  refine le_antisymm ?_ ((ConstraintGraph.le_unsatVal_iff _).2 fun τ ↦ ?_)
  · obtain ⟨σ, hσ⟩ := (g.toGraph id).exists_unsatFrac_eq_unsatVal
    refine ((doubleDeloop g).toGraph id |>.unsatVal_le fun v ↦ σ (v / 2)).trans (le_of_eq ?_)
    rw [← hσ, Graph.unsatFrac_toGraph, Graph.unsatFrac_toGraph]
    simp only [id_eq]
    have hcnt := countP_unsat_doubleDeloop g (fun v ↦ σ (v / 2))
    have hdiv0 : ∀ n : ℕ, (2 * n) / 2 = n := fun n ↦ Nat.mul_div_cancel_left n two_pos
    have hdiv1 : ∀ n : ℕ, (2 * n + 1) / 2 = n := fun n ↦ by omega
    simp only [hdiv0, hdiv1] at hcnt
    rw [hcnt, length_edges_doubleDeloop]
    push_cast
    by_cases hm : g.edges.length = 0
    · simp [hm]
    · have hm' : (g.edges.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      field_simp
      ring
  · have h0 := (g.toGraph id).unsatVal_le fun v ↦ τ (2 * v)
    have h1 := (g.toGraph id).unsatVal_le fun v ↦ τ (2 * v + 1)
    rw [Graph.unsatFrac_toGraph] at h0 h1 ⊢
    simp only [id_eq] at h0 h1 ⊢
    rw [countP_unsat_doubleDeloop, length_edges_doubleDeloop]
    push_cast
    by_cases hm : g.edges.length = 0
    · simp [hm] at h0 ⊢; linarith
    · have hm' : (0 : ℝ) < g.edges.length := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hsum : 2 * (g.toGraph id).unsatVal ≤
          ((g.edges.countP (fun d ↦ !d.constraint (τ (2 * d.src)) (τ (2 * d.dst))) : ℝ) +
           (g.edges.countP (fun d ↦ !d.constraint (τ (2 * d.src + 1)) (τ (2 * d.dst + 1))) : ℝ)) /
            g.edges.length := by
        rw [add_div]; linarith
      have hdiv : ((g.edges.countP (fun d ↦ !d.constraint (τ (2 * d.src)) (τ (2 * d.dst))) : ℝ) +
          (g.edges.countP (fun d ↦ !d.constraint (τ (2 * d.src + 1)) (τ (2 * d.dst + 1))) : ℝ)) /
          (2 * (g.edges.length : ℝ)) =
          ((g.edges.countP (fun d ↦ !d.constraint (τ (2 * d.src)) (τ (2 * d.dst))) : ℝ) +
          (g.edges.countP (fun d ↦ !d.constraint (τ (2 * d.src + 1)) (τ (2 * d.dst + 1))) : ℝ)) /
          (g.edges.length : ℝ) / 2 := by ring
      rw [hdiv]
      linarith

/-- `doubleDeloop` preserves satisfiability. -/
theorem satisfiable_doubleDeloop_iff {α : Type} [Nonempty α]
    (g : Cslib.PCP.Encoded.Graph (α → α → Bool)) :
    ((doubleDeloop g).toGraph id).Satisfiable ↔ (g.toGraph id).Satisfiable := by
  rw [← ConstraintGraph.unsatVal_eq_zero_iff, ← ConstraintGraph.unsatVal_eq_zero_iff,
    unsatVal_doubleDeloop]

private lemma isPolyTime_doubleDeloop {α : Type} [Fintype α] :
    ComputableInPolyTime (doubleDeloop (α := α))
      (Graph.encoding encConstraintTable) (Graph.encoding encConstraintTable) := by
  let encE := Edge.encoding (encPi (encPi encBool) : (α → α → Bool) ↪ List Bool)
  have hd : ComputableInPolyTime (fun d : Edge (α → α → Bool) ↦ d) encE encE := .id'
  have hdiag : ComputableInPolyTime (fun R : α → α → Bool ↦ fun a (_ : α) ↦ R a a)
      (encPi (encPi encBool)) (encPi (encPi encBool)) := .of_finite _
  have htwo : ComputableInPolyTime (fun _ : Edge (α → α → Bool) ↦ 2) encE encUnary := .const _
  have hsrc2 := ComputableInPolyTime.unary_mul' htwo (Edge.isPolyTime_src hd)
  have hdst2 := ComputableInPolyTime.unary_mul' htwo (Edge.isPolyTime_dst hd)
  have hsrc2p1 := ComputableInPolyTime.unary_add' hsrc2 (.const 1)
  have hdst2p1 := ComputableInPolyTime.unary_add' hdst2 (.const 1)
  have hloop1 := Edge.isPolyTime_mk hsrc2 hsrc2p1 (hdiag.comp (Edge.isPolyTime_constraint hd))
  have hloop2 := Edge.isPolyTime_mk hsrc2p1 hsrc2 (hdiag.comp (Edge.isPolyTime_constraint hd))
  have hnon1 := Edge.isPolyTime_mk hsrc2 hdst2 (Edge.isPolyTime_constraint hd)
  have hnon2 := Edge.isPolyTime_mk hsrc2p1 hdst2p1 (Edge.isPolyTime_constraint hd)
  have hedge : ComputableInPolyTime (doubleDeloopEdge (α := α)) encE (encList encE) := by
    unfold doubleDeloopEdge
    exact ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_beq' (Edge.isPolyTime_src hd) (Edge.isPolyTime_dst hd))
      (hloop1.cons' (hloop2.cons' (.const [])))
      (hnon1.cons' (hnon2.cons' (.const [])))
  have hg : ComputableInPolyTime (fun g : Graph (α → α → Bool) ↦ g)
      (Graph.encoding encConstraintTable) (Graph.encoding encConstraintTable) := .id'
  have hedges := ComputableInPolyTime.flatMapWithInput (f := fun _ ↦ doubleDeloopEdge (α := α))
    (Graph.isPolyTime_edges hg) (hedge.comp (.snd _ _))
  exact Graph.isPolyTime_mk
    (ComputableInPolyTime.unary_mul' (.const 2) (Graph.isPolyTime_vertices hg)) hedges

/-! ### Stage 4: Bi-regularity of `LabelCoverIncidence.reduce` -/

private lemma isBiRegular_incidence_reduce {α : Type} (pairs : List (α × α)) (a b : α)
    {g : Cslib.PCP.Encoded.Graph (α → α → Bool)} (hwf : g.WellFormed) (hne : g.edges ≠ [])
    {D : ℕ} (hD : 0 < D)
    (hsrc : ∀ v < g.vertices, g.edges.countP (fun e ↦ e.src == v) = D)
    (hdst : ∀ v < g.vertices, g.edges.countP (fun e ↦ e.dst == v) = D) :
    IsBiRegularLabelCover (LabelCoverIncidence.reduce pairs a b g) := by
  unfold LabelCoverIncidence.reduce
  split_ifs with hnone
  · -- Contradiction branch: 2 edges `(0, 0)` and `(1, 0)` -> `dL = 1, dR = 2`.
    refine ⟨?_, by simp [LabelCoverIncidence.contradiction], ⟨1, 2, by omega, by omega, ?_, ?_⟩⟩
    · intro e he
      simp only [LabelCoverIncidence.contradiction, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | rfl <;> exact ⟨by dsimp [LabelCoverIncidence.contradiction]; omega,
        by dsimp [LabelCoverIncidence.contradiction]; omega⟩
    · intro u ⟨e, he, hsu⟩
      simp only [LabelCoverIncidence.contradiction, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | rfl <;> (subst hsu; simp [LabelCoverIncidence.contradiction])
    · intro v ⟨e, he, hdv⟩
      simp only [LabelCoverIncidence.contradiction, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | rfl <;> (subst hdv; simp [LabelCoverIncidence.contradiction])
  · -- Incidence branch: `dL = 2, dR = 2 * D`.
    have hwf_inc : (LabelCoverIncidence.incidence pairs (a, a) g).WellFormed := by
      intro e he
      rcases List.mem_flatMap.mp he with ⟨⟨d, i⟩, hdi, heb⟩
      have hdmem : d ∈ g.edges := List.fst_mem_of_mem_zipIdx hdi
      have hilt : i < g.edges.length := by
        have hget := List.mk_mem_zipIdx_iff_getElem?.mp hdi
        by_contra hge
        have : g.edges[i]? = none := List.getElem?_eq_none (by omega)
        simp [this] at hget
      obtain ⟨hs, hd⟩ := hwf d hdmem
      simp only [LabelCoverIncidence.block, List.mem_cons, List.not_mem_nil, or_false] at heb
      rcases heb with rfl | rfl <;>
        exact ⟨by dsimp [LabelCoverIncidence.incidence]; omega,
          by dsimp [LabelCoverIncidence.incidence]; omega⟩
    have hne_inc : (LabelCoverIncidence.incidence pairs (a, a) g).edges ≠ [] := by
      intro h
      have hlen := LabelCoverIncidence.length_edges_incidence pairs (a, a) g
      have h0 : (LabelCoverIncidence.incidence pairs (a, a) g).edges.length = 0 := by rw [h]; rfl
      have hpos : 0 < g.edges.length := List.length_pos_iff.mpr hne
      omega
    refine ⟨hwf_inc, hne_inc, ⟨2, 2 * D, by omega, by omega, ?_, ?_⟩⟩
    · intro u ⟨e, he, hsu⟩
      rcases List.mem_flatMap.mp he with ⟨⟨d, i⟩, hdi, heb⟩
      have hui : u = i := by
        simp only [LabelCoverIncidence.block, List.mem_cons, List.not_mem_nil, or_false] at heb
        rcases heb with rfl | rfl <;> exact hsu.symm
      subst hui
      have hilt : u < g.edges.length := by
        have hget := List.mk_mem_zipIdx_iff_getElem?.mp hdi
        by_contra hge
        have : g.edges[u]? = none := List.getElem?_eq_none (by omega)
        simp [this] at hget
      dsimp only [LabelCoverIncidence.incidence]
      rw [List.countP_flatMap]
      have hblock : ∀ p : Edge (α → α → Bool) × ℕ,
          (LabelCoverIncidence.block pairs (a, a) p.1 p.2).countP (fun e ↦ e.src == u) =
            if p.2 = u then 2 else 0 := fun p ↦ by
        simp only [LabelCoverIncidence.block, List.countP_cons, List.countP_nil, Nat.zero_add]
        by_cases hp : p.2 = u <;> simp [hp]
      simp only [Function.comp_def, hblock]
      have hmap : (g.edges.zipIdx.map fun p ↦ if p.2 = u then 2 else 0) =
          (List.range g.edges.length).map fun j ↦ if j = u then 2 else 0 := by
        have hzip : g.edges.zipIdx.map Prod.snd = List.range g.edges.length := by
          simp [List.range_eq_range']
        rw [← hzip, List.map_map]
        rfl
      rw [hmap]
      have hsum_range : ∀ n : ℕ, u < n →
          ((List.range n).map fun j ↦ if j = u then 2 else 0).sum = 2 := by
        intro n
        induction n with
        | zero => intro h; omega
        | succ n ih =>
          intro hlt
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton]
          by_cases hu : n = u
          · subst hu
            have hzero : ((List.range n).map fun j ↦ if j = n then 2 else 0).sum = 0 := by
              refine List.sum_eq_zero fun x hx ↦ ?_
              rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
              have hjlt : j < n := List.mem_range.mp hj
              simp [Nat.ne_of_lt hjlt]
            simp [hzero]
          · have hlt' : u < n := by omega
            simp [ih hlt', hu]
      exact hsum_range g.edges.length hilt
    · intro v ⟨e, he, hdv⟩
      rcases List.mem_flatMap.mp he with ⟨⟨d, i⟩, hdi, heb⟩
      have hdmem : d ∈ g.edges := List.fst_mem_of_mem_zipIdx hdi
      obtain ⟨hsd, hdd⟩ := hwf d hdmem
      have hvlt : v < g.vertices := by
        simp only [LabelCoverIncidence.block, List.mem_cons, List.not_mem_nil, or_false] at heb
        rcases heb with rfl | rfl <;> (subst hdv; assumption)
      dsimp only [LabelCoverIncidence.incidence]
      rw [List.countP_flatMap]
      have hblock : ∀ p : Edge (α → α → Bool) × ℕ,
          (LabelCoverIncidence.block pairs (a, a) p.1 p.2).countP (fun e ↦ e.dst == v) =
            (if (p.1.src == v) = true then 1 else 0) + (if (p.1.dst == v) = true then 1 else 0) :=
        fun p ↦ by
          simp only [LabelCoverIncidence.block, List.countP_cons, List.countP_nil, Nat.zero_add]
          omega
      simp only [Function.comp_def, hblock]
      have hfst : (g.edges.zipIdx.map fun p ↦
            (if (p.1.src == v) = true then 1 else 0) + (if (p.1.dst == v) = true then 1 else 0)) =
          g.edges.map fun d ↦
            (if (d.src == v) = true then 1 else 0) + (if (d.dst == v) = true then 1 else 0) := by
        have hzip : g.edges.zipIdx.map Prod.fst = g.edges := List.zipIdx_map_fst 0 g.edges
        conv_rhs => rw [← hzip]
        rw [List.map_map]
        rfl
      rw [hfst]
      have hsplit : ∀ l : List (Edge (α → α → Bool)),
          (l.map fun d ↦ (if (d.src == v) = true then 1 else 0) +
            (if (d.dst == v) = true then 1 else 0)).sum =
            l.countP (fun e ↦ e.src == v) + l.countP (fun e ↦ e.dst == v) := fun l ↦ by
        induction l with
        | nil => simp
        | cons d l ih =>
          simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
          omega
      rw [hsplit, hsrc v hvlt, hdst v hvlt]
      omega

/-! ### Stage 5: Bi-regularity preservation under parallel repetition -/

private lemma isBiRegular_pow {β γ : Type} {g : Cslib.PCP.Encoded.Graph (β → γ)}
    (hbi : IsBiRegularLabelCover g) (k : ℕ) :
    IsBiRegularLabelCover (LabelCoverRepetition.pow k g) := by
  obtain ⟨dL, dR, hdL, hdR, hleft, hright⟩ := hbi.exists_degrees
  have hwf := LabelCoverRepetition.wellFormed_pow k hbi.wellFormed
  have hne : (LabelCoverRepetition.pow k g).edges ≠ [] := by
    intro h
    have hlen := LabelCoverRepetition.length_edges_pow k g
    rw [h] at hlen
    have hpos : 0 < g.edges.length := List.length_pos_iff.mpr hbi.edges_nonempty
    have hpow : 0 < g.edges.length ^ k := Nat.pow_pos hpos
    simp at hlen
    omega
  refine ⟨hwf, hne, ⟨dL ^ k, dR ^ k, Nat.pow_pos hdL, Nat.pow_pos hdR, ?_, ?_⟩⟩
  · intro u ⟨e, he, hsu⟩
    rw [LabelCoverRepetition.edges_pow] at he ⊢
    rcases List.mem_map.mp he with ⟨t, ht, rfl⟩
    have htmem := LabelCoverRepetition.mem_tuples.mp ht
    have hu_eq : u = LabelCoverRepetition.tupleCode k fun i ↦ (t i).src := hsu.symm
    let s : Fin k → ℕ := fun i ↦ (t i).src
    rw [List.countP_map, LabelCoverRepetition.countP_tuples]
    simp only [Function.comp_apply]
    have hfilt : (Finset.univ.filter fun f : Fin k → Fin g.edges.length ↦
        (((LabelCoverRepetition.repEdge (fun i ↦ g.edges.get (f i))).src == u) = true)) =
        Fintype.piFinset fun i : Fin k ↦
          Finset.univ.filter fun j : Fin g.edges.length ↦ ((g.edges.get j).src == s i) = true := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        LabelCoverRepetition.repEdge, beq_iff_eq, hu_eq]
      constructor
      · intro h i
        exact congrFun (LabelCoverRepetition.tupleCode_injective k h) i
      · intro h
        exact congrArg (LabelCoverRepetition.tupleCode k) (funext h)
    rw [hfilt, Fintype.card_piFinset]
    have hdeg : ∀ i : Fin k,
        #(Finset.univ.filter fun j : Fin g.edges.length ↦ ((g.edges.get j).src == s i) = true) =
          dL := fun i ↦ by
      rw [← countP_eq_card_filter_get (fun e ↦ e.src == s i) g.edges]
      exact hleft (s i) ⟨t i, htmem i, rfl⟩
    rw [Finset.prod_congr rfl fun i _ ↦ hdeg i]
    simp
  · intro v ⟨e, he, hdv⟩
    rw [LabelCoverRepetition.edges_pow] at he ⊢
    rcases List.mem_map.mp he with ⟨t, ht, rfl⟩
    have htmem := LabelCoverRepetition.mem_tuples.mp ht
    have hv_eq : v = LabelCoverRepetition.tupleCode k fun i ↦ (t i).dst := hdv.symm
    let s : Fin k → ℕ := fun i ↦ (t i).dst
    rw [List.countP_map, LabelCoverRepetition.countP_tuples]
    simp only [Function.comp_apply]
    have hfilt : (Finset.univ.filter fun f : Fin k → Fin g.edges.length ↦
        (((LabelCoverRepetition.repEdge (fun i ↦ g.edges.get (f i))).dst == v) = true)) =
        Fintype.piFinset fun i : Fin k ↦
          Finset.univ.filter fun j : Fin g.edges.length ↦ ((g.edges.get j).dst == s i) = true := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        LabelCoverRepetition.repEdge, beq_iff_eq, hv_eq]
      constructor
      · intro h i
        exact congrFun (LabelCoverRepetition.tupleCode_injective k h) i
      · intro h
        exact congrArg (LabelCoverRepetition.tupleCode k) (funext h)
    rw [hfilt, Fintype.card_piFinset]
    have hdeg : ∀ i : Fin k,
        #(Finset.univ.filter fun j : Fin g.edges.length ↦ ((g.edges.get j).dst == s i) = true) =
          dR := fun i ↦ by
      rw [← countP_eq_card_filter_get (fun e ↦ e.dst == s i) g.edges]
      exact hright (s i) ⟨t i, htmem i, rfl⟩
    rw [Finset.prod_congr rfl fun i _ ↦ hdeg i]
    simp

/-- Full polynomial-time pipeline from `GapTwoCSP` to `k`-fold repeated bi-regular Label Cover. -/
private noncomputable def biRegularPipeline (k : ℕ)
    (g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)) :
    Cslib.PCP.Encoded.Graph ((Fin k → PCPAlpha × PCPAlpha) → Fin k → PCPAlpha) :=
  LabelCoverRepetition.pow k
    (LabelCoverIncidence.reduce pcpPairsList pcpA0 pcpA1
      (doubleDeloop (regularizeCSP (ensureNonempty g))))

private lemma isPolyTime_biRegularPipeline (k : ℕ) :
    ComputableInPolyTime (biRegularPipeline k)
      (Graph.encoding encConstraintTable)
      (Graph.encoding (encPi (encPi (encPair encBool (encPi encBool))))) := by
  unfold biRegularPipeline
  exact (LabelCoverRepetition.isPolyTime_pow (encPair encBool (encPi encBool)) k).comp
    ((LabelCoverIncidence.isPolyTime_reduce pcpPairsList pcpA0 pcpA1
      (encPair encBool (encPi encBool))).comp
      (isPolyTime_doubleDeloop.comp (isPolyTime_regularizeCSP.comp isPolyTime_ensureNonempty)))

private lemma isBiRegular_pipelineWith {D : Type} [Fintype D]
    (family : (n : ℕ) → Cslib.RotationMap (Fin n) D) (rotate : ℕ × (ℕ × D) → ℕ × D)
    (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
      (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
    (k : ℕ) (g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)) :
    IsBiRegularLabelCover (LabelCoverRepetition.pow k
      (LabelCoverIncidence.reduce pcpPairsList pcpA0 pcpA1
        (doubleDeloop (regularizeCSPWith rotate (ensureNonempty g))))) := by
  let g₀ := ensureNonempty g
  let g₁ := regularizeCSPWith rotate g₀
  let g₂ := doubleDeloop g₁
  have hDpos : 0 < 1 + Fintype.card D := one_add_pos _
  have hg₀_ne : g₀.edges ≠ [] := edges_nonempty_ensureNonempty g
  have hg₁_ne : g₁.edges ≠ [] := by
    intro h
    have hlen : g₁.edges.length = 2 * g₀.edges.length * (1 + Fintype.card D) :=
      length_edges_regularizeCSPWith rotate g₀
    have h0 : g₁.edges.length = 0 := by rw [h]; rfl
    have hpos : 0 < g₀.edges.length := List.length_pos_iff.mpr hg₀_ne
    have hprod : 0 < 2 * g₀.edges.length * (1 + Fintype.card D) := by positivity
    exact hprod.ne' (hlen.symm.trans h0)
  have hg₂_ne : g₂.edges ≠ [] := by
    intro h
    have hlen : g₂.edges.length = 2 * g₁.edges.length := length_edges_doubleDeloop g₁
    have h0 : g₂.edges.length = 0 := by rw [h]; rfl
    have hpos : 0 < g₁.edges.length := List.length_pos_iff.mpr hg₁_ne
    exact (by omega : 0 < 2 * g₁.edges.length).ne' (hlen.symm.trans h0)
  have hg₂_wf : g₂.WellFormed := wellFormed_doubleDeloop
    (wellFormed_regularizeCSPWith family rotate hrotate g₀)
  have hg₂_src : ∀ w < g₂.vertices, g₂.edges.countP (fun e ↦ e.src == w) =
      1 + Fintype.card D := fun w hw ↦ by
    rw [countP_src_doubleDeloop]
    exact regularizeCSPWith_src_regular rotate g₀
      (by dsimp [g₂, g₁, doubleDeloop] at hw; omega)
  have hg₂_dst : ∀ w < g₂.vertices, g₂.edges.countP (fun e ↦ e.dst == w) =
      1 + Fintype.card D := fun w hw ↦ by
    rw [countP_dst_doubleDeloop]
    exact regularizeCSPWith_dst_regular family rotate hrotate g₀
      (by dsimp [g₂, g₁, doubleDeloop] at hw; omega)
  exact isBiRegular_pow
    (isBiRegular_incidence_reduce pcpPairsList pcpA0 pcpA1 hg₂_wf hg₂_ne hDpos hg₂_src hg₂_dst) k

private lemma isBiRegular_biRegularPipeline (k : ℕ)
    (g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)) :
    IsBiRegularLabelCover (biRegularPipeline k g) :=
  isBiRegular_pipelineWith Cslib.RotationMap.arithmeticExpander
    Cslib.RotationMap.arithmeticExpanderRotate Cslib.RotationMap.arithmeticExpanderRotate_eq k g

/-- **Bi-regular Label Cover with arbitrarily small soundness is NP-hard**: for every `δ ∈ (0, 1)`,
there exists a positive repetition parameter `r` such that distinguishing satisfiable bi-regular
Label Cover instances over `r`-tuples of `Bool × (Fin 6 → Bool)` from bi-regular instances of value
at most `δ` is `PromiseProblem.NPHard`. -/
theorem exists_biRegular_GapLabelCover_npHard {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ r : ℕ, 0 < r ∧ PromiseProblem.NPHard
      (Graph.encoding (encPi (encPi (encPair encBool (encPi encBool)))))
      (GapBiRegularLabelCover (Fin r → (Bool × (Fin 6 → Bool)) × (Bool × (Fin 6 → Bool)))
        (Fin r → Bool × (Fin 6 → Bool)) 1 δ) := by
  let ε₀ : ℝ := regFactor / 2 ^ 62
  have hε₀_pos : 0 < ε₀ := div_pos regFactor_pos (by positivity)
  have hε₀_le : ε₀ ≤ 1 := by
    have h1 := regFactor_le_one
    unfold ε₀
    linarith
  set base : ℝ := 1 - ε₀ ^ 3 / 6000 with hbase_def
  have hbase0 : 0 ≤ base := by
    have : ε₀ ^ 3 ≤ 1 := pow_le_one₀ hε₀_pos.le hε₀_le
    rw [hbase_def]; linarith
  have hbase1 : base < 1 := by
    have : 0 < ε₀ ^ 3 := pow_pos hε₀_pos 3
    rw [hbase_def]; linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hbase1
  let r : ℕ := 21 * (n + 1)
  have hr : 0 < r := by positivity
  refine ⟨r, hr, GapTwoCSP_npHard.trans ⟨biRegularPipeline r, isPolyTime_biRegularPipeline r,
    fun g hg ↦ ?_, fun g hg ↦ ?_⟩⟩
  · -- Completeness: satisfiable input maps to satisfiable bi-regular output.
    have : Nonempty PCPAlpha := ⟨pcpA0⟩
    have hsat₀ : ((ensureNonempty g).toGraph id).Satisfiable :=
      (satisfiable_ensureNonempty_iff g).mpr (mem_yes_GapTwoCSP.mp hg)
    have hsat₁ : ((regularizeCSP (ensureNonempty g)).toGraph id).Satisfiable :=
      satisfiable_regularizeCSPWith Cslib.RotationMap.arithmeticExpander
        Cslib.RotationMap.arithmeticExpanderRotate Cslib.RotationMap.arithmeticExpanderRotate_eq
        hsat₀
    have hsat₂ : ((doubleDeloop (regularizeCSP (ensureNonempty g))).toGraph id).Satisfiable :=
      (satisfiable_doubleDeloop_iff _).mpr hsat₁
    have hsat₃ := LabelCoverIncidence.satisfiable_reduce pcpPairsList mem_pcpPairsList pcpA0 pcpA1
      hsat₂
    have hsat₄ := LabelCoverRepetition.satisfiable_pow r hsat₃
    refine ⟨?_, isBiRegular_biRegularPipeline r g⟩
    unfold biRegularPipeline
    rw [GapLabelCover, PromiseProblem.mem_yes_gapMax,
      (ConstraintGraph.unsatVal_eq_zero_iff _).mpr hsat₄]
    norm_num
  · -- Soundness: value ≤ 1 - 2^{-61} maps to bi-regular output with value ≤ δ.
    have : Nonempty PCPAlpha := ⟨pcpA0⟩
    have hno : 1 - (1 - (1 : ℝ) / 2 ^ 61) ≤ (g.toGraph id).unsatVal :=
      (mem_no_GapTwoCSP (by norm_num)).mp hg
    have h0 : (1 : ℝ) / 2 ^ 61 ≤ ((ensureNonempty g).toGraph id).unsatVal := by
      rw [unsatVal_ensureNonempty]; linarith
    have h1 : regFactor * ((1 : ℝ) / 2 ^ 61) ≤
        ((regularizeCSP (ensureNonempty g)).toGraph id).unsatVal :=
      (mul_le_mul_of_nonneg_left h0 regFactor_pos.le).trans (regFactor_mul_unsatVal_le _)
    have h2 : regFactor * ((1 : ℝ) / 2 ^ 61) ≤
        ((doubleDeloop (regularizeCSP (ensureNonempty g))).toGraph id).unsatVal := by
      rwa [unsatVal_doubleDeloop]
    have h3 : ε₀ ≤ ((LabelCoverIncidence.reduce pcpPairsList pcpA0 pcpA1
        (doubleDeloop (regularizeCSP (ensureNonempty g)))).toGraph projectionEval).unsatVal := by
      have hhalf := LabelCoverIncidence.half_unsatVal_le_reduce pcpPairsList pcpA0 pcpA1
        pcpA0_ne_pcpA1 (doubleDeloop (regularizeCSP (ensureNonempty g)))
      have heq : regFactor * ((1 : ℝ) / 2 ^ 61) / 2 = ε₀ := by unfold ε₀; ring
      linarith
    have hcard : 2 ≤ Fintype.card (PCPAlpha × PCPAlpha) * Fintype.card PCPAlpha := by
      simp only [PCPAlpha, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
      norm_num
    have hlog : Real.logb 2 (Fintype.card (PCPAlpha × PCPAlpha) * Fintype.card PCPAlpha) = 21 := by
      rw [show (Fintype.card (PCPAlpha × PCPAlpha) * Fintype.card PCPAlpha : ℝ) =
          2 ^ (21 : ℝ) by
            simp only [PCPAlpha, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
              Fintype.card_fin]
            norm_num]
      exact Real.logb_rpow (by norm_num) (by norm_num)
    have hnopar := LabelCoverIncidence.noParallelEdges_reduce pcpPairsList pcpA0 pcpA1
      (isLoopless_doubleDeloop (regularizeCSP (ensureNonempty g)))
    have hpow := LabelCoverRepetition.one_sub_unsatVal_pow_le hnopar hcard h3 r
    rw [hlog] at hpow
    have hpow_eq : base ^ ((r : ℝ) / 21) = base ^ (n + 1) := by
      rw [← Real.rpow_natCast]
      congr 1
      dsimp only [r]
      push_cast
      ring
    rw [← hbase_def, hpow_eq] at hpow
    have hle_δ : 1 - ((biRegularPipeline r g).toGraph projectionEval).unsatVal ≤ δ :=
      hpow.trans ((pow_le_pow_of_le_one hbase0 hbase1.le (Nat.le_succ n)).trans hn.le)
    refine ⟨?_, isBiRegular_biRegularPipeline r g⟩
    rw [GapLabelCover, PromiseProblem.mem_no_gapMax]
    exact ⟨hle_δ, hδ1⟩

end Pipeline

end Papers.arxiv_1906_12334
