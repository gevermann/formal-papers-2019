module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Nickerl, "The Minimum Tollbooth
   Problem in Atomic Network Congestion Games with Unsplittable Flows", arXiv:1906.09865,
   https://arxiv.org/abs/1906.09865. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1906_09865.Defs
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.Complexity.Reduction
import Papers.arxiv_1906_09865.W2Certs
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Certificate
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
import CslibFrontier.Computability.Complexity.Problems.DominatingSet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListsUpTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# `W[2]`-Hardness and `NP`-Hardness of Hitting Set and Weighted CNF SAT

This module completes the `NP`-hardness and `W[2]`-hardness proofs for `HittingSet` and
`WeightedCNFSAT` (`arXiv:1906.09865`, Section 3) unconditionally under standard Lean axioms,
combining the correctness proof in `W2Certs` with polynomial-time computability certificates and
polynomial-time reductions from `DominatingSet` and to `WeightedCNFSAT`.

## Main results

* `Papers.arxiv_1906_09865.hittingSet_npHard`: `HittingSet` is `NP`-hard.
* `Papers.arxiv_1906_09865.wcs2_fptReducible_hittingSet`: `WCS 2 d` fpt-reduces to `HittingSet`.
* `Papers.arxiv_1906_09865.hittingSet_w2Hard`: `HittingSet` is `W[2]`-hard.
* `Papers.arxiv_1906_09865.weightedCNFSAT_npHard`: `WeightedCNFSAT` is `NP`-hard.
* `Papers.arxiv_1906_09865.weightedCNFSAT_w2Hard`: `WeightedCNFSAT` is `W[2]`-hard.
-/

public section

namespace Papers.arxiv_1906_09865

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Unbounded Cslib.Complexity.WCS Cslib.Complexity.WCS.ToClique
open Cslib.Logic.PL Turing.MultiTapeTM

/-! ### `NP`-Hardness of `HittingSet` from `DominatingSet` -/

private def domSetToHittingSet (x : DominatingSetInstance) : HittingSetInstance :=
  let V := x.graph.distinctVertices
  let n := V.length
  if x.bound ≤ n then
    let sets := (List.range n).map fun i =>
      (List.range n).filter fun j =>
        (i == j) || x.graph.adjBool (V.getD i 0) (V.getD j 0)
    ⟨n, sets, x.bound⟩
  else
    ⟨0, [[]], 0⟩

private theorem domSetToHittingSet_mem_iff (x : DominatingSetInstance) :
    x ∈ DominatingSet ↔ domSetToHittingSet x ∈ HittingSet := by
  classical
  obtain ⟨G, k⟩ := x
  rw [mem_DominatingSet_iff_exists_card_le]
  set V := G.distinctVertices with hV_def
  set n := V.length with hn_def
  have hcard : G.vertices.toFinset.card = n := by
    rw [hn_def, hV_def, ← List.toFinset_card_of_nodup G.nodup_distinctVertices]
    congr 1
    ext v
    simp [Graph.mem_distinctVertices]
  rw [hcard]
  unfold domSetToHittingSet
  dsimp only
  rw [← hV_def, ← hn_def]
  split_ifs with hkn
  · rw [mem_HittingSet]
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨-, S, hSV, hdom, hScard⟩
      let X : Finset ℕ := (Finset.range n).filter fun i => V.getD i 0 ∈ S
      have hXlt : ∀ u ∈ X, u < n := fun u hu => Finset.mem_range.1 (Finset.mem_filter.1 hu).1
      have hinj : Set.InjOn (fun i => V.getD i 0) ↑X := by
        intro i hi j hj hij
        dsimp only at hij
        have hi' : i < V.length := hXlt i hi
        have hj' : j < V.length := hXlt j hj
        rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at hij
        exact (List.Nodup.getElem_inj_iff G.nodup_distinctVertices).1 hij
      have himg : X.image (fun i => V.getD i 0) ⊆ S := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
        exact (Finset.mem_filter.1 hi).2
      refine ⟨X, hXlt, ?_, ?_⟩
      · calc X.card = (X.image (fun i => V.getD i 0)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ S.card := Finset.card_le_card himg
          _ ≤ k := hScard
      · rintro C ⟨i, hi, rfl⟩
        have hVi : V.getD i 0 ∈ G.vertices := by
          rw [List.getD_eq_getElem _ _ hi]
          exact Graph.mem_distinctVertices.1 (List.getElem_mem hi)
        rcases hdom (V.getD i 0) hVi with hmem | ⟨s, hsS, hadj⟩
        · refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hmem⟩,
            List.mem_filter.2 ⟨List.mem_range.2 hi, by simp⟩⟩
        · have hsV : s ∈ V := Graph.mem_distinctVertices.2 (hSV s hsS)
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsV
          have hjget : V.getD j 0 = V[j] := List.getD_eq_getElem _ _ hj
          refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hjget.symm ▸ hsS⟩,
            List.mem_filter.2 ⟨List.mem_range.2 hj, ?_⟩⟩
          rw [Bool.or_eq_true, Graph.adjBool_eq_true_iff, hjget]
          exact Or.inr hadj
    · rintro ⟨X, hXlt, hXcard, hhit⟩
      refine ⟨hkn, X.image (fun i => V.getD i 0), ?_, ?_,
        Finset.card_image_le.trans hXcard⟩
      · intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
        have hi' : i < V.length := hXlt i hi
        rw [List.getD_eq_getElem _ _ hi']
        exact Graph.mem_distinctVertices.1 (List.getElem_mem hi')
      · intro v hv
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Graph.mem_distinctVertices.2 hv)
        obtain ⟨j, hjX, hjmem⟩ := hhit _ ⟨i, hi, rfl⟩
        rw [List.mem_filter, List.mem_range, Bool.or_eq_true, beq_iff_eq,
          Graph.adjBool_eq_true_iff] at hjmem
        rw [List.getD_eq_getElem _ _ hi] at hjmem
        rcases hjmem.2 with rfl | hadj
        · left
          exact Finset.mem_image.2 ⟨i, hjX, List.getD_eq_getElem _ _ hi⟩
        · right
          exact ⟨V.getD j 0, Finset.mem_image.2 ⟨j, hjX, rfl⟩, hadj⟩
  · constructor
    · intro h; exact absurd h.1 hkn
    · rintro ⟨X, -, -, hhit⟩
      obtain ⟨u, -, hu⟩ := hhit [] (List.mem_singleton_self _)
      simp at hu

private theorem list_unary_to_binary {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List ℕ}
    (hf : ComputableInPolyTime f encIn (encList encUnary)) :
    ComputableInPolyTime f encIn (encList encNat) := by
  have h := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hf
  have heq : (List.map id ∘ f) = f := by funext a; simp
  simpa only [Function.comp_def, List.map_id'] using h

private theorem computableInPolyTime_domSetToHittingSet :
    ComputableInPolyTime domSetToHittingSet encDominatingSet encHittingSet := by
  have hg : ComputableInPolyTime (fun x : DominatingSetInstance => x.graph)
      encDominatingSet encGraph := by fun_prop
  have hb : ComputableInPolyTime (fun x : DominatingSetInstance => x.bound)
      encDominatingSet encNat := by fun_prop
  have hV : ComputableInPolyTime (fun x : DominatingSetInstance => x.graph.distinctVertices)
      encDominatingSet (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hg
  have hn : ComputableInPolyTime (fun x : DominatingSetInstance => x.graph.distinctVertices.length)
      encDominatingSet encUnary := by fun_prop
  have hcond : ComputableInPolyTime
      (fun x : DominatingSetInstance => decide (x.bound ≤ x.graph.distinctVertices.length))
      encDominatingSet encBool := by
    have hnb : ComputableInPolyTime
        (fun x : DominatingSetInstance => x.graph.distinctVertices.length)
        encDominatingSet encNat :=
      ComputableInPolyTime.unary_to_binary.comp hn
    polytime
  have hsets : ComputableInPolyTime
      (fun x : DominatingSetInstance =>
        (List.range x.graph.distinctVertices.length).map fun i =>
          (List.range x.graph.distinctVertices.length).filter fun j =>
            (i == j) || x.graph.adjBool (x.graph.distinctVertices.getD i 0)
              (x.graph.distinctVertices.getD j 0))
      encDominatingSet (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encList encNat)
      (by fun_prop) ?_
    have hrange2 : ComputableInPolyTime
        (fun p : DominatingSetInstance × ℕ => List.range p.1.graph.distinctVertices.length)
        (encPair encDominatingSet encUnary) (encList encUnary) := by fun_prop
    have hfilt : ComputableInPolyTime
        (fun p : DominatingSetInstance × ℕ =>
          (List.range p.1.graph.distinctVertices.length).filter fun j =>
            (p.2 == j) || p.1.graph.adjBool (p.1.graph.distinctVertices.getD p.2 0)
              (p.1.graph.distinctVertices.getD j 0))
        (encPair encDominatingSet encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput hrange2 ?_
      have hV' : ComputableInPolyTime
          (fun q : (DominatingSetInstance × ℕ) × ℕ => q.1.1.graph.distinctVertices)
          (encPair (encPair encDominatingSet encUnary) encUnary) (encList encNat) :=
        hV.comp (by fun_prop)
      have hi_bin : ComputableInPolyTime
          (fun q : (DominatingSetInstance × ℕ) × ℕ => q.1.2)
          (encPair (encPair encDominatingSet encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      have hj_bin : ComputableInPolyTime
          (fun q : (DominatingSetInstance × ℕ) × ℕ => q.2)
          (encPair (encPair encDominatingSet encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      have hvi : ComputableInPolyTime
          (fun q : (DominatingSetInstance × ℕ) × ℕ => q.1.1.graph.distinctVertices.getD q.1.2 0)
          (encPair (encPair encDominatingSet encUnary) encUnary) encNat :=
        ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0 hV' hi_bin
      have hvj : ComputableInPolyTime
          (fun q : (DominatingSetInstance × ℕ) × ℕ => q.1.1.graph.distinctVertices.getD q.2 0)
          (encPair (encPair encDominatingSet encUnary) encUnary) encNat :=
        ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0 hV' hj_bin
      have hadj : ComputableInPolyTime
          (fun q : (DominatingSetInstance × ℕ) × ℕ =>
            q.1.1.graph.adjBool (q.1.1.graph.distinctVertices.getD q.1.2 0)
              (q.1.1.graph.distinctVertices.getD q.2 0))
          (encPair (encPair encDominatingSet encUnary) encUnary) encBool :=
        Graph.computableInPolyTime_adjBool_comp (hg.comp (by fun_prop)) hvi hvj
      have heq : ComputableInPolyTime
          (fun q : (DominatingSetInstance × ℕ) × ℕ => q.1.2 == q.2)
          (encPair (encPair encDominatingSet encUnary) encUnary) encBool := by
        have hdec : (fun q : (DominatingSetInstance × ℕ) × ℕ => q.1.2 == q.2) =
            fun q => decide (q.1.2 = q.2) := by
          funext q; exact Bool.beq_eq_decide_eq _ _
        rw [hdec]
        polytime
      exact ComputableInPolyTime.bool_or' heq hadj
    exact list_unary_to_binary hfilt
  have hthen : ComputableInPolyTime
      (fun x : DominatingSetInstance =>
        (⟨x.graph.distinctVertices.length,
          (List.range x.graph.distinctVertices.length).map fun i =>
            (List.range x.graph.distinctVertices.length).filter fun j =>
              (i == j) || x.graph.adjBool (x.graph.distinctVertices.getD i 0)
                (x.graph.distinctVertices.getD j 0),
          x.bound⟩ : HittingSetInstance))
      encDominatingSet encHittingSet :=
    computableInPolyTime_hittingSet_mk hn hsets hb
  have hfn : domSetToHittingSet = fun x : DominatingSetInstance =>
      if decide (x.bound ≤ x.graph.distinctVertices.length) = true then
        ⟨x.graph.distinctVertices.length,
          (List.range x.graph.distinctVertices.length).map fun i =>
            (List.range x.graph.distinctVertices.length).filter fun j =>
              (i == j) || x.graph.adjBool (x.graph.distinctVertices.getD i 0)
                (x.graph.distinctVertices.getD j 0),
          x.bound⟩
      else ⟨0, [[]], 0⟩ := by
    funext x
    simp [domSetToHittingSet]
  rw [hfn]
  exact ComputableInPolyTime.ite' hcond hthen (.const _)

/-- **`HittingSet` is `NP`-hard**, by polynomial-time reduction from `DominatingSet`. -/
theorem hittingSet_npHard : NPHard encHittingSet HittingSet :=
  DominatingSet_npHard.trans ⟨domSetToHittingSet, computableInPolyTime_domSetToHittingSet,
    domSetToHittingSet_mem_iff⟩

/-! ### Polynomial-Time Computability of `wcs2ToHittingSet` -/

section PolyTimeW2

variable {γ : Type} {encIn : γ ↪ List Bool}

attribute [local fun_prop] computableInPolyTime_know computableInPolyTime_consistent

private theorem computableInPolyTime_maxListCap (B : ℕ) {l : γ → List ℕ}
    (hl : ComputableInPolyTime l encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => maxListCap B (l a)) encIn encUnary := by
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => min B (max p.1 p.2))
      (encPair encUnary encUnary) encUnary := by
    have : (fun p : ℕ × ℕ => min B (max p.1 p.2)) =
        fun p => let m := if decide (p.1 ≤ p.2) then p.2 else p.1
          if decide (B ≤ m) then B else m := by
      funext p
      dsimp only
      simp only [min_def, max_def, decide_eq_true_eq]
    rw [this]
    polytime
  simp_rw [maxListCap_eq_foldl]
  exact ComputableInPolyTime.foldl_of_bounded_growth hl (.const 0) hstep (growth := B)
    fun acc x => by
      simp only [encUnary_apply, List.length_replicate]
      omega

private theorem computableInPolyTime_wireWefts {nf : γ → ℕ}
    {gf : γ → List (Unbounded.Op × List ℕ)}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate Unbounded.encOp))) :
    ComputableInPolyTime (fun a => wireWefts (nf a) (gf a)) encIn (encList encUnary) := by
  have hstep : ComputableInPolyTime (fun p : List ℕ × (Unbounded.Op × List ℕ) =>
      wireWeftStep p.1 p.2)
      (encPair (encList encUnary) (Circuit.encGate Unbounded.encOp)) (encList encUnary) := by
    have hmap : ComputableInPolyTime
        (fun p : List ℕ × (Unbounded.Op × List ℕ) => p.2.2.map (p.1.getD · 2))
        (encPair (encList encUnary) (Circuit.encGate Unbounded.encOp)) (encList encUnary) := by
      refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
      exact ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary) 2
        (by fun_prop) (by fun_prop)
    have hcap := computableInPolyTime_maxListCap 2 hmap
    have hlen : ComputableInPolyTime
        (fun p : List ℕ × (Unbounded.Op × List ℕ) => p.2.2.length)
        (encPair (encList encUnary) (Circuit.encGate Unbounded.encOp)) encUnary := by fun_prop
    have hcond : ComputableInPolyTime
        (fun p : List ℕ × (Unbounded.Op × List ℕ) =>
          if 2 < p.2.2.length then 1 else 0)
        (encPair (encList encUnary) (Circuit.encGate Unbounded.encOp)) encUnary := by
      have heq : (fun p : List ℕ × (Unbounded.Op × List ℕ) => if 2 < p.2.2.length then 1 else 0) =
          fun p => if decide (3 ≤ p.2.2.length) = true then 1 else 0 := by
        funext p; by_cases h : 2 < p.2.2.length <;> simp [h] <;> omega
      rw [heq]
      exact ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' (.const 3) hlen)
        (.const 1) (.const 0)
    have hsum := ComputableInPolyTime.unary_add' hcap hcond
    have hmin : ComputableInPolyTime
        (fun p : List ℕ × (Unbounded.Op × List ℕ) =>
          min 2 (maxListCap 2 (p.2.2.map (p.1.getD · 2)) +
            if 2 < p.2.2.length then 1 else 0))
        (encPair (encList encUnary) (Circuit.encGate Unbounded.encOp)) encUnary := by
      have hmin_eq : ∀ y : ℕ, min 2 y = if decide (2 ≤ y) = true then 2 else y := fun y => by
        by_cases h : 2 ≤ y <;> simp [min_def, h]
      simp_rw [hmin_eq]
      exact ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' (.const 2) hsum)
        (.const 2) hsum
    exact ComputableInPolyTime.listAppend' (by fun_prop)
      (ComputableInPolyTime.cons' hmin (.const []))
  simp_rw [wireWefts_eq_foldl]
  exact ComputableInPolyTime.foldl_of_bounded_growth hg
    (ComputableInPolyTime.replicate hn (.const 0)) hstep (growth := 9) fun ws g => by
      simp only [wireWeftStep_eq_append, encList_append, List.length_append, encList_cons,
        encList_nil, List.append_nil, length_frame, encUnary_apply, List.length_replicate]
      omega

private theorem computableInPolyTime_wireDepths (d : ℕ) {nf : γ → ℕ}
    {gf : γ → List (Unbounded.Op × List ℕ)}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate Unbounded.encOp))) :
    ComputableInPolyTime (fun a => wireDepths d (nf a) (gf a)) encIn (encList encUnary) := by
  have hstep : ComputableInPolyTime (fun p : List ℕ × (Unbounded.Op × List ℕ) =>
      wireDepthStep d p.1 p.2)
      (encPair (encList encUnary) (Circuit.encGate Unbounded.encOp)) (encList encUnary) := by
    have hmap : ComputableInPolyTime
        (fun p : List ℕ × (Unbounded.Op × List ℕ) => p.2.2.map (p.1.getD · (d + 1)))
        (encPair (encList encUnary) (Circuit.encGate Unbounded.encOp)) (encList encUnary) := by
      refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
      exact ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary)
        (d + 1) (by fun_prop) (by fun_prop)
    have hcap := computableInPolyTime_maxListCap (d + 1) hmap
    have hsum := ComputableInPolyTime.unary_add' hcap (.const 1)
    have hmin : ComputableInPolyTime
        (fun p : List ℕ × (Unbounded.Op × List ℕ) =>
          min (d + 1) (maxListCap (d + 1) (p.2.2.map (p.1.getD · (d + 1))) + 1))
        (encPair (encList encUnary) (Circuit.encGate Unbounded.encOp)) encUnary := by
      have hmin_eq : ∀ y : ℕ, min (d + 1) y = if decide (d + 1 ≤ y) = true then d + 1 else y :=
        fun y => by by_cases h : d + 1 ≤ y <;> simp [min_def, h]
      simp_rw [hmin_eq]
      exact ComputableInPolyTime.ite' (ComputableInPolyTime.unary_le' (.const (d + 1)) hsum)
        (.const (d + 1)) hsum
    exact ComputableInPolyTime.listAppend' (by fun_prop)
      (ComputableInPolyTime.cons' hmin (.const []))
  simp_rw [wireDepths_eq_foldl]
  exact ComputableInPolyTime.foldl_of_bounded_growth hg
    (ComputableInPolyTime.replicate hn (.const 0)) hstep (growth := 2 * (d + 1) + 5) fun ds g => by
      simp only [wireDepthStep_eq_append, encList_append, List.length_append, encList_cons,
        encList_nil, List.append_nil, length_frame, encUnary_apply, List.length_replicate]
      omega

private theorem computableInPolyTime_claimInputs_local {nf : γ → ℕ} {cf : γ → List (ℕ × Bool)}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hc : ComputableInPolyTime cf encIn (encList (encPair encUnary encBool))) :
    ComputableInPolyTime (fun a => WeftOne.claimInputs (nf a) (cf a)) encIn
      (encList (encOption encBool)) := by
  unfold WeftOne.claimInputs WeftOne.claimInput
  polytime

private def opClaimFlag (op : Unbounded.Op) (b : Bool) : Bool :=
  !(op.toNat == 0) && ((op.toNat % 2 == 1) == b)

private theorem opClaimFlag_eq (op : Unbounded.Op) (b : Bool) (g : List ℕ) :
    opClaimFlag op b = decide (WeftOne.claimable (op, g) = some b) := by
  cases op <;> cases b <;> simp [opClaimFlag, WeftOne.claimable, Unbounded.Op.toNat, Nat.add_mod]

private theorem computableInPolyTime_opNat_local :
    ComputableInPolyTime (fun g : Unbounded.Op × List ℕ => g.1.toNat)
      (Circuit.encGate Unbounded.encOp) encUnary :=
  (ComputableInPolyTime.fst _ _).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computableInPolyTime_opClaimFlag {f : γ → Unbounded.Op × List ℕ} {b : γ → Bool}
    (hf : ComputableInPolyTime f encIn (Circuit.encGate Unbounded.encOp))
    (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun a => opClaimFlag (f a).1 (b a)) encIn encBool := by
  have hop := computableInPolyTime_opNat_local.comp hf
  unfold opClaimFlag
  polytime

private theorem overrideGate_eq_local (n : ℕ) (claims : List (ℕ × Bool))
    (g : Unbounded.Op × List ℕ) (j : ℕ) :
    WeftOne.overrideGate n claims g j =
      if opClaimFlag g.1 true && decide ((n + j, true) ∈ claims) then (.and 0, [])
      else if opClaimFlag g.1 false && decide ((n + j, false) ∈ claims) then (.or 0, [])
      else g := by
  simp only [WeftOne.overrideGate, opClaimFlag_eq g.1 _ g.2, Bool.and_eq_true, decide_eq_true_eq]

private theorem computableInPolyTime_overrideGates_local {nf : γ → ℕ}
    {gf : γ → List (Unbounded.Op × List ℕ)} {cf : γ → List (ℕ × Bool)}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate Unbounded.encOp)))
    (hc : ComputableInPolyTime cf encIn (encList (encPair encUnary encBool))) :
    ComputableInPolyTime (fun a => WeftOne.overrideGates (nf a) (cf a) (gf a)) encIn
      (encList (Circuit.encGate Unbounded.encOp)) := by
  simp only [WeftOne.overrideGates, overrideGate_eq_local]
  polytime

private theorem computableInPolyTime_smallDepths_local (d : ℕ) {nf : γ → ℕ}
    {gf : γ → List (Unbounded.Op × List ℕ)}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate Unbounded.encOp))) :
    ComputableInPolyTime (fun a => WeftOne.smallDepths d (nf a) (gf a)) encIn
      (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun p : List ℕ × (Unbounded.Op × List ℕ) =>
        p.1 ++ [WeftOne.smallDepthOp d p.2.1 (p.2.2.map (p.1.getD · (d + 1)))])
      (encPair (encList encUnary) (Circuit.encGate Unbounded.encOp)) (encList encUnary) := by
    have hop : ComputableInPolyTime (fun l : List ℕ => WeftOne.smallDepthOp d .not l)
        (encList encUnary) encUnary := by fun_prop [WeftOne.smallDepthOp, WeftOne.maxTwo]
    have hmap : ComputableInPolyTime
        (fun p : List ℕ × (Unbounded.Op × List ℕ) => p.2.2.map (p.1.getD · (d + 1)))
        (encPair (encList encUnary) (Circuit.encGate Unbounded.encOp)) (encList encUnary) := by
      refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
      exact ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary)
        (d + 1) (by fun_prop) (by fun_prop)
    have hval : ComputableInPolyTime
        (fun p : List ℕ × (Unbounded.Op × List ℕ) =>
          WeftOne.smallDepthOp d p.2.1 (p.2.2.map (p.1.getD · (d + 1))))
        (encPair (encList encUnary) (Circuit.encGate Unbounded.encOp)) encUnary :=
      hop.comp hmap
    exact ComputableInPolyTime.listAppend' (by fun_prop)
      (ComputableInPolyTime.cons' hval (.const []))
  unfold WeftOne.smallDepths
  exact ComputableInPolyTime.foldl_of_bounded_growth hg
    (ComputableInPolyTime.replicate hn (.const 0)) hstep (growth := 2 * (d + 1) + 5) fun sd g => by
      have hle : WeftOne.smallDepthOp d g.1 (g.2.map (sd.getD · (d + 1))) ≤ d + 1 := by
        by_cases h : (g.2.map (sd.getD · (d + 1))).length ≤ 2
        · simp only [WeftOne.smallDepthOp, h, ↓reduceIte]; exact min_le_left _ _
        · simp only [WeftOne.smallDepthOp, h, ↓reduceIte]; exact le_rfl
      simp only [encList_append, List.length_append, encList_cons, encList_nil, List.append_nil,
        length_frame, encUnary_apply, List.length_replicate]
      omega

private theorem computableInPolyTime_claimsValid1Val (d : ℕ) {nf wf : γ → ℕ}
    {gf : γ → List (Unbounded.Op × List ℕ)} {bf : γ → Bool} {cf : γ → List (ℕ × Bool)}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate Unbounded.encOp)))
    (hw : ComputableInPolyTime wf encIn encNat)
    (hb : ComputableInPolyTime bf encIn encBool)
    (hc : ComputableInPolyTime cf encIn (encList (encPair encUnary encBool))) :
    ComputableInPolyTime (fun a => claimsValid1Val d (nf a) (gf a) (wf a) (bf a) (cf a))
      encIn encBool := by
  have hval := ComputableInPolyTime.listGetD_binary (encA := encOption encBool)
    (encL := encList (encOption encBool)) none
    (computableInPolyTime_kleeneEval (computableInPolyTime_claimInputs_local hn hc)
      (computableInPolyTime_overrideGates_local hn hg hc)) hw
  simp_rw [claimsValid1Val_eq_and]
  refine ComputableInPolyTime.bool_and' (by polytime)
    (ComputableInPolyTime.allWithInput (WeftOne.computableInPolyTime_checks hn hg hc) ?_)
  exact ComputableInPolyTime.unary_le'
    (ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary) (d + 1)
      ((computableInPolyTime_smallDepths_local d hn hg).comp (by fun_prop)) (by fun_prop))
    (.const d)

private theorem computableInPolyTime_claimsValid2 (d : ℕ) {nf of : γ → ℕ}
    {gf : γ → List (Unbounded.Op × List ℕ)} {cf : γ → List (ℕ × Bool)}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate Unbounded.encOp)))
    (ho : ComputableInPolyTime of encIn encNat)
    (hc : ComputableInPolyTime cf encIn (encList (encPair encUnary encBool))) :
    ComputableInPolyTime (fun a => claimsValid2 d (nf a) (gf a) (of a) (cf a)) encIn encBool := by
  have hval := ComputableInPolyTime.listGetD_binary (encA := encOption encBool)
    (encL := encList (encOption encBool)) none
    (computableInPolyTime_kleeneEval (computableInPolyTime_claimInputs_local hn hc)
      (computableInPolyTime_overrideGates_local hn hg hc)) ho
  simp_rw [claimsValid2_eq_and]
  refine ComputableInPolyTime.bool_and' (by polytime)
    (ComputableInPolyTime.allWithInput (WeftOne.computableInPolyTime_checks hn hg hc) ?_)
  have htot : ComputableInPolyTime (fun p : γ × (ℕ × Bool) => nf p.1 + (gf p.1).length)
      (encPair encIn (encPair encNat encBool)) encNat := by
    have h1 : ComputableInPolyTime (fun p : γ × (ℕ × Bool) => nf p.1)
        (encPair encIn (encPair encNat encBool)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hn.comp (by fun_prop))
    have h2 : ComputableInPolyTime (fun p : γ × (ℕ × Bool) => (gf p.1).length)
        (encPair encIn (encPair encNat encBool)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    polytime
  have hlt : ComputableInPolyTime (fun p : γ × (ℕ × Bool) =>
      decide (p.2.1 < nf p.1 + (gf p.1).length))
      (encPair encIn (encPair encNat encBool)) encBool := by
    have : (fun p : γ × (ℕ × Bool) => decide (p.2.1 < nf p.1 + (gf p.1).length)) =
        fun p => decide (p.2.1 + 1 ≤ nf p.1 + (gf p.1).length) := by
      funext p; simp
    rw [this]; polytime
  have hwf : ComputableInPolyTime
      (fun p : γ × (ℕ × Bool) => decide ((wireWefts (nf p.1) (gf p.1)).getD p.2.1 2 ≤ 1))
      (encPair encIn (encPair encNat encBool)) encBool :=
    ComputableInPolyTime.unary_le'
      (ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary) 2
        ((computableInPolyTime_wireWefts hn hg).comp (by fun_prop)) (by fun_prop))
      (.const 1)
  have hdp : ComputableInPolyTime
      (fun p : γ × (ℕ × Bool) => decide ((wireDepths d (nf p.1) (gf p.1)).getD p.2.1 (d + 1) ≤ d))
      (encPair encIn (encPair encNat encBool)) encBool :=
    ComputableInPolyTime.unary_le'
      (ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary) (d + 1)
        ((computableInPolyTime_wireDepths d hn hg).comp (by fun_prop)) (by fun_prop))
      (.const d)
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hlt hwf) hdp

private theorem computableInPolyTime_claimUniverse_local {nf Lf : γ → ℕ}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hL : ComputableInPolyTime Lf encIn encUnary) :
    ComputableInPolyTime (fun a => claimUniverse (nf a) (Lf a)) encIn
      (encList (encPair encUnary encBool)) := by
  unfold claimUniverse; fun_prop

private theorem computableInPolyTime_certs1Val (d : ℕ) {nf wf : γ → ℕ}
    {gf : γ → List (Unbounded.Op × List ℕ)} {bf : γ → Bool}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate Unbounded.encOp)))
    (hw : ComputableInPolyTime wf encIn encNat)
    (hb : ComputableInPolyTime bf encIn encBool) :
    ComputableInPolyTime (fun a => certs1Val d (nf a) (gf a) (wf a) (bf a)) encIn
      (encList (encList (encPair encUnary encBool))) := by
  have hL : ComputableInPolyTime (fun a => (gf a).length) encIn encUnary := by fun_prop
  have hU := ComputableInPolyTime.listsUpTo
    (computableInPolyTime_claimUniverse_local hn hL) (2 ^ d)
  simp_rw [certs1Val_eq_filter]
  refine ComputableInPolyTime.filterWithInput hU ?_
  exact computableInPolyTime_claimsValid1Val d (hn.comp (by fun_prop)) (hg.comp (by fun_prop))
    (hw.comp (by fun_prop)) (hb.comp (by fun_prop)) (by fun_prop)

private theorem computableInPolyTime_certs2 (d : ℕ) {nf of : γ → ℕ}
    {gf : γ → List (Unbounded.Op × List ℕ)}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate Unbounded.encOp)))
    (ho : ComputableInPolyTime of encIn encNat) :
    ComputableInPolyTime (fun a => certs2 d (nf a) (gf a) (of a)) encIn
      (encList (encList (encPair encUnary encBool))) := by
  have hL : ComputableInPolyTime (fun a => (gf a).length) encIn encUnary := by fun_prop
  have hU := ComputableInPolyTime.listsUpTo
    (computableInPolyTime_claimUniverse_local hn hL) (2 ^ d)
  simp_rw [certs2_eq_filter]
  refine ComputableInPolyTime.filterWithInput hU ?_
  exact computableInPolyTime_claimsValid2 d (hn.comp (by fun_prop)) (hg.comp (by fun_prop))
    (ho.comp (by fun_prop)) (by fun_prop)

private theorem computableInPolyTime_brackets_local (d : ℕ) {nf kkf : γ → ℕ}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hkk : ComputableInPolyTime kkf encIn encUnary) :
    ComputableInPolyTime (fun a => brackets d (nf a) (kkf a)) encIn
      (encList (encList (encPair encUnary encUnary))) := by
  have hp : ComputableInPolyTime (fun a => pairs (nf a) (kkf a)) encIn
      (encList (encPair encUnary encUnary)) := by unfold pairs; fun_prop
  exact ComputableInPolyTime.listsUpTo hp (2 ^ (d + 1))

private theorem computableInPolyTime_indexLists_local (d : ℕ) {kkf : γ → ℕ}
    (hkk : ComputableInPolyTime kkf encIn encUnary) :
    ComputableInPolyTime (fun a => indexLists d (kkf a)) encIn
      (encList (encList encUnary)) :=
  ComputableInPolyTime.listsUpTo (by fun_prop) (2 ^ (d + 1))

private theorem computableInPolyTime_refutes_local {nf kkf : γ → ℕ}
    {gf : γ → List (Unbounded.Op × List ℕ)} {clf : γ → List (ℕ × Bool)}
    {Pf : γ → List (ℕ × ℕ)}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hkk : ComputableInPolyTime kkf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate Unbounded.encOp)))
    (hcl : ComputableInPolyTime clf encIn (encList (encPair encUnary encBool)))
    (hP : ComputableInPolyTime Pf encIn (encList (encPair encUnary encUnary))) :
    ComputableInPolyTime (fun a => refutes (nf a) (kkf a) (gf a) (clf a) (Pf a)) encIn encBool := by
  have hknow : ComputableInPolyTime (fun a => knowList (nf a) (kkf a) (Pf a)) encIn
      (encList (encOption encBool)) := by
    polytime [knowList]
  have hbeq : ∀ (v : Option Bool) (b : Bool),
      (v == some (!b)) = decide (v = if b then some false else some true) := by
    intro v b; cases b <;> exact Bool.beq_eq_decide_eq _ _
  unfold refutes
  simp only [hbeq]
  refine ComputableInPolyTime.anyWithInput (WeftOne.computableInPolyTime_checks hn hg hcl) ?_
  have hi : ComputableInPolyTime (fun p : γ × (ℕ × Bool) => p.2.1)
      (encPair encIn (encPair encNat encBool)) encNat :=
    (ComputableInPolyTime.fst encNat encBool).comp
      (ComputableInPolyTime.snd encIn (encPair encNat encBool))
  have hval : ComputableInPolyTime
      (fun p : γ × (ℕ × Bool) =>
        (kleeneEval (knowList (nf p.1) (kkf p.1) (Pf p.1)) (gf p.1)).getD p.2.1 none)
      (encPair encIn (encPair encNat encBool)) (encOption encBool) :=
    ComputableInPolyTime.listGetD_binary (encA := encOption encBool)
      (encL := encList (encOption encBool)) none
      ((computableInPolyTime_kleeneEval hknow hg).comp (ComputableInPolyTime.fst _ _)) hi
  have hrhs : ComputableInPolyTime
      (fun p : γ × (ℕ × Bool) => if p.2.2 = true then some false else some true)
      (encPair encIn (encPair encNat encBool)) (encOption encBool) :=
    ComputableInPolyTime.ite'
      ((ComputableInPolyTime.snd encNat encBool).comp
        (ComputableInPolyTime.snd encIn (encPair encNat encBool)))
      (.const (some false)) (.const (some true))
  fun_prop

private theorem computableInPolyTime_bracketGroup {M2f : γ → ℕ}
    {Bf : γ → List (List (ℕ × ℕ))} {Cf : γ → List ℕ}
    (hM2 : ComputableInPolyTime M2f encIn encNat)
    (hB : ComputableInPolyTime Bf encIn (encList (encList (encPair encUnary encUnary))))
    (hC : ComputableInPolyTime Cf encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => bracketGroup (M2f a) (Bf a) (Cf a)) encIn (encList encNat) := by
  simp_rw [bracketGroup_eq_map_filter]
  have hBlen : ComputableInPolyTime (fun a => (Bf a).length) encIn encUnary := by fun_prop
  have hfilt : ComputableInPolyTime
      (fun a => (List.range (Bf a).length).filter fun b =>
        decide (((Bf a).getD b []).map Prod.fst = Cf a))
      encIn (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hBlen) ?_
    have hb_bin : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair encIn encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hget : ComputableInPolyTime (fun p : γ × ℕ => (Bf p.1).getD p.2 [])
        (encPair encIn encUnary) (encList (encPair encUnary encUnary)) :=
      ComputableInPolyTime.listGetD_binary (encA := encList (encPair encUnary encUnary))
        (encL := encList (encList (encPair encUnary encUnary))) [] (hB.comp (by fun_prop)) hb_bin
    have hfst : ComputableInPolyTime (fun p : γ × ℕ => ((Bf p.1).getD p.2 []).map Prod.fst)
        (encPair encIn encUnary) (encList encUnary) := by fun_prop
    polytime
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  have hb_bin : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair encIn encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hM2' := hM2.comp (ComputableInPolyTime.fst encIn encUnary)
  polytime

private theorem computableInPolyTime_wcs2ToHittingSet (d : ℕ) :
    ComputableInPolyTime (wcs2ToHittingSet (d := d)) (encWCS 2 d) encHittingSet := by
  have hwc := encWCS_circuit_polyTime (t := 2) (d := d) .id'
  have hn := WeftCircuit.computableInPolyTime_numInputs hwc
  have hg := WeftCircuit.computableInPolyTime_gates hwc
  have houts := WeftCircuit.computableInPolyTime_outputs hwc
  have hk := encWCS_weight_polyTime (t := 2) (d := d) .id'
  have ho : ComputableInPolyTime (fun x : WCSInstance 2 d =>
      x.circuit.toCircuit.2.code.2.getD 0 0) (encWCS 2 d) encNat := by fun_prop
  have heq : (wcs2ToHittingSet (d := d)) = fun x : WCSInstance 2 d =>
      wcs2ToHittingSetCore d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
        (x.circuit.toCircuit.2.code.2.getD 0 0) x.weight := by
    funext x; exact wcs2ToHittingSet_eq_core x
  rw [heq]
  have hkk : ComputableInPolyTime (fun x : WCSInstance 2 d =>
      min (x.circuit.toCircuit.1 + 1) x.weight) (encWCS 2 d) encUnary := by fun_prop
  have hC2 := computableInPolyTime_certs2 d hn hg ho
  have hM2u : ComputableInPolyTime (fun x : WCSInstance 2 d =>
      (certs2 d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
        (x.circuit.toCircuit.2.code.2.getD 0 0)).length) (encWCS 2 d) encUnary := by fun_prop
  have hM2b : ComputableInPolyTime (fun x : WCSInstance 2 d =>
      (certs2 d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
        (x.circuit.toCircuit.2.code.2.getD 0 0)).length) (encWCS 2 d) encNat :=
    ComputableInPolyTime.unary_to_binary.comp hM2u
  have hIList := computableInPolyTime_indexLists_local d hkk
  have hBList := computableInPolyTime_brackets_local d hn hkk
  have hMBu : ComputableInPolyTime (fun x : WCSInstance 2 d =>
      (brackets d x.circuit.toCircuit.1 (min (x.circuit.toCircuit.1 + 1) x.weight)).length)
      (encWCS 2 d) encUnary := by fun_prop
  have hnumEl : ComputableInPolyTime (fun x : WCSInstance 2 d =>
      (certs2 d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
        (x.circuit.toCircuit.2.code.2.getD 0 0)).length +
      (brackets d x.circuit.toCircuit.1 (min (x.circuit.toCircuit.1 + 1) x.weight)).length)
      (encWCS 2 d) encUnary :=
    ComputableInPolyTime.unary_add' hM2u hMBu
  have hbound : ComputableInPolyTime (fun x : WCSInstance 2 d =>
      1 + (indexLists d (min (x.circuit.toCircuit.1 + 1) x.weight)).length)
      (encWCS 2 d) encNat := by
    have hIu : ComputableInPolyTime (fun x : WCSInstance 2 d =>
        (indexLists d (min (x.circuit.toCircuit.1 + 1) x.weight)).length)
        (encWCS 2 d) encUnary := by fun_prop
    have hIb := ComputableInPolyTime.unary_to_binary.comp hIu
    polytime
  have hcertGroup : ComputableInPolyTime (fun x : WCSInstance 2 d =>
      [List.range (certs2 d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
        (x.circuit.toCircuit.2.code.2.getD 0 0)).length])
      (encWCS 2 d) (encList (encList encNat)) := by
    have hr := list_unary_to_binary (ComputableInPolyTime.range.comp hM2u)
    exact ComputableInPolyTime.cons' hr (.const [])
  have hbracketGroups : ComputableInPolyTime (fun x : WCSInstance 2 d =>
      (indexLists d (min (x.circuit.toCircuit.1 + 1) x.weight)).map
        (bracketGroup (certs2 d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
            (x.circuit.toCircuit.2.code.2.getD 0 0)).length
          (brackets d x.circuit.toCircuit.1 (min (x.circuit.toCircuit.1 + 1) x.weight))))
      (encWCS 2 d) (encList (encList encNat)) :=
    ComputableInPolyTime.mapWithInput hIList
      (computableInPolyTime_bracketGroup (hM2b.comp (by fun_prop)) (hBList.comp (by fun_prop))
        (by fun_prop))
  have hcompat : ComputableInPolyTime (fun x : WCSInstance 2 d =>
      let M2 := (certs2 d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
        (x.circuit.toCircuit.2.code.2.getD 0 0)).length
      let BList := brackets d x.circuit.toCircuit.1 (min (x.circuit.toCircuit.1 + 1) x.weight)
      (List.range BList.length).flatMap fun b1 =>
        (List.range BList.length).flatMap fun b2 =>
          if consistent (BList.getD b1 []) (BList.getD b2 []) then []
          else
            [(bracketGroup M2 BList ((BList.getD b1 []).map Prod.fst)).filter
                (fun z => decide (z ≠ M2 + b1)) ++
              (bracketGroup M2 BList ((BList.getD b2 []).map Prod.fst)).filter
                (fun z => decide (z ≠ M2 + b2))])
      (encWCS 2 d) (encList (encList encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hMBu) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp (hMBu.comp (ComputableInPolyTime.fst _ _))) ?_
    have hfst2 : ComputableInPolyTime (fun q : (WCSInstance 2 d × ℕ) × ℕ => q.1.1)
        (encPair (encPair (encWCS 2 d) encUnary) encUnary) (encWCS 2 d) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hB' := hBList.comp hfst2
    have hM2' := hM2b.comp hfst2
    have hb1 : ComputableInPolyTime (fun q : (WCSInstance 2 d × ℕ) × ℕ => q.1.2)
        (encPair (encPair (encWCS 2 d) encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hb2 : ComputableInPolyTime (fun q : (WCSInstance 2 d × ℕ) × ℕ => q.2)
        (encPair (encPair (encWCS 2 d) encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hP1 : ComputableInPolyTime
        (fun q : (WCSInstance 2 d × ℕ) × ℕ =>
          (brackets d q.1.1.circuit.toCircuit.1
            (min (q.1.1.circuit.toCircuit.1 + 1) q.1.1.weight)).getD q.1.2 [])
        (encPair (encPair (encWCS 2 d) encUnary) encUnary)
        (encList (encPair encUnary encUnary)) :=
      ComputableInPolyTime.listGetD_binary (encA := encList (encPair encUnary encUnary))
        (encL := encList (encList (encPair encUnary encUnary))) [] hB' hb1
    have hP2 : ComputableInPolyTime
        (fun q : (WCSInstance 2 d × ℕ) × ℕ =>
          (brackets d q.1.1.circuit.toCircuit.1
            (min (q.1.1.circuit.toCircuit.1 + 1) q.1.1.weight)).getD q.2 [])
        (encPair (encPair (encWCS 2 d) encUnary) encUnary)
        (encList (encPair encUnary encUnary)) :=
      ComputableInPolyTime.listGetD_binary (encA := encList (encPair encUnary encUnary))
        (encL := encList (encList (encPair encUnary encUnary))) [] hB' hb2
    have hcons : ComputableInPolyTime
        (fun q : (WCSInstance 2 d × ℕ) × ℕ =>
          consistent
            ((brackets d q.1.1.circuit.toCircuit.1
              (min (q.1.1.circuit.toCircuit.1 + 1) q.1.1.weight)).getD q.1.2 [])
            ((brackets d q.1.1.circuit.toCircuit.1
              (min (q.1.1.circuit.toCircuit.1 + 1) q.1.1.weight)).getD q.2 []))
        (encPair (encPair (encWCS 2 d) encUnary) encUnary) encBool :=
      computableInPolyTime_consistent hP1 hP2
    have hg1 : ComputableInPolyTime
        (fun q : (WCSInstance 2 d × ℕ) × ℕ =>
          (bracketGroup
            (certs2 d q.1.1.circuit.toCircuit.1 q.1.1.circuit.toCircuit.2.code.1
              (q.1.1.circuit.toCircuit.2.code.2.getD 0 0)).length
            (brackets d q.1.1.circuit.toCircuit.1
              (min (q.1.1.circuit.toCircuit.1 + 1) q.1.1.weight))
            (((brackets d q.1.1.circuit.toCircuit.1
              (min (q.1.1.circuit.toCircuit.1 + 1) q.1.1.weight)).getD q.1.2 []).map
              Prod.fst)).filter
            fun z => decide (z ≠
              (certs2 d q.1.1.circuit.toCircuit.1 q.1.1.circuit.toCircuit.2.code.1
                (q.1.1.circuit.toCircuit.2.code.2.getD 0 0)).length + q.1.2))
        (encPair (encPair (encWCS 2 d) encUnary) encUnary) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput
        (computableInPolyTime_bracketGroup hM2' hB' (by fun_prop)) ?_
      have hM2'' : ComputableInPolyTime
          (fun p : ((WCSInstance 2 d × ℕ) × ℕ) × ℕ =>
            (certs2 d p.1.1.1.circuit.toCircuit.1 p.1.1.1.circuit.toCircuit.2.code.1
              (p.1.1.1.circuit.toCircuit.2.code.2.getD 0 0)).length)
          (encPair (encPair (encPair (encWCS 2 d) encUnary) encUnary) encNat) encNat :=
        hM2'.comp (ComputableInPolyTime.fst _ _)
      have hb1'' : ComputableInPolyTime (fun p : ((WCSInstance 2 d × ℕ) × ℕ) × ℕ => p.1.1.2)
          (encPair (encPair (encPair (encWCS 2 d) encUnary) encUnary) encNat) encNat :=
        hb1.comp (ComputableInPolyTime.fst _ _)
      polytime
    have hg2 : ComputableInPolyTime
        (fun q : (WCSInstance 2 d × ℕ) × ℕ =>
          (bracketGroup
            (certs2 d q.1.1.circuit.toCircuit.1 q.1.1.circuit.toCircuit.2.code.1
              (q.1.1.circuit.toCircuit.2.code.2.getD 0 0)).length
            (brackets d q.1.1.circuit.toCircuit.1
              (min (q.1.1.circuit.toCircuit.1 + 1) q.1.1.weight))
            (((brackets d q.1.1.circuit.toCircuit.1
              (min (q.1.1.circuit.toCircuit.1 + 1) q.1.1.weight)).getD q.2 []).map
              Prod.fst)).filter
            fun z => decide (z ≠
              (certs2 d q.1.1.circuit.toCircuit.1 q.1.1.circuit.toCircuit.2.code.1
                (q.1.1.circuit.toCircuit.2.code.2.getD 0 0)).length + q.2))
        (encPair (encPair (encWCS 2 d) encUnary) encUnary) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput
        (computableInPolyTime_bracketGroup hM2' hB' (by fun_prop)) ?_
      have hM2'' : ComputableInPolyTime
          (fun p : ((WCSInstance 2 d × ℕ) × ℕ) × ℕ =>
            (certs2 d p.1.1.1.circuit.toCircuit.1 p.1.1.1.circuit.toCircuit.2.code.1
              (p.1.1.1.circuit.toCircuit.2.code.2.getD 0 0)).length)
          (encPair (encPair (encPair (encWCS 2 d) encUnary) encUnary) encNat) encNat :=
        hM2'.comp (ComputableInPolyTime.fst _ _)
      have hb2'' : ComputableInPolyTime (fun p : ((WCSInstance 2 d × ℕ) × ℕ) × ℕ => p.1.2)
          (encPair (encPair (encPair (encWCS 2 d) encUnary) encUnary) encNat) encNat :=
        hb2.comp (ComputableInPolyTime.fst _ _)
      polytime
    exact ComputableInPolyTime.ite' hcons (.const [])
      (ComputableInPolyTime.cons' (ComputableInPolyTime.listAppend' hg1 hg2) (.const []))
  have hverify : ComputableInPolyTime (fun x : WCSInstance 2 d =>
      let n := x.circuit.toCircuit.1
      let gates := x.circuit.toCircuit.2.code.1
      let o := x.circuit.toCircuit.2.code.2.getD 0 0
      let kk := min (n + 1) x.weight
      let C2 := certs2 d n gates o
      let M2 := C2.length
      let BList := brackets d n kk
      (List.range M2).flatMap fun a =>
        ((C2.getD a []).flatMap (WeftOne.claimChecks n gates)).flatMap fun e =>
          (certs1Val d n gates e.1 (!e.2)).map fun cl' =>
            ((List.range M2).filter fun a' => decide (a' ≠ a)) ++
              ((List.range BList.length).filter fun b =>
                refutes n kk gates cl' (BList.getD b [])).map (M2 + ·))
      (encWCS 2 d) (encList (encList encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hM2u) ?_
    have ha_bin : ComputableInPolyTime (fun p : WCSInstance 2 d × ℕ => p.2)
        (encPair (encWCS 2 d) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hK : ComputableInPolyTime
        (fun p : WCSInstance 2 d × ℕ =>
          (certs2 d p.1.circuit.toCircuit.1 p.1.circuit.toCircuit.2.code.1
            (p.1.circuit.toCircuit.2.code.2.getD 0 0)).getD p.2 [])
        (encPair (encWCS 2 d) encUnary) (encList (encPair encUnary encBool)) :=
      ComputableInPolyTime.listGetD_binary (encA := encList (encPair encUnary encBool))
        (encL := encList (encList (encPair encUnary encBool))) []
        (hC2.comp (ComputableInPolyTime.fst _ _)) ha_bin
    have hchks := WeftOne.computableInPolyTime_checks (hn.comp (ComputableInPolyTime.fst _ _))
      (hg.comp (ComputableInPolyTime.fst _ _)) hK
    refine ComputableInPolyTime.flatMapWithInput hchks ?_
    have hfst2 : ComputableInPolyTime
        (fun p : (WCSInstance 2 d × ℕ) × (ℕ × Bool) => p.1.1)
        (encPair (encPair (encWCS 2 d) encUnary) (encPair encNat encBool)) (encWCS 2 d) :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have he1 : ComputableInPolyTime
        (fun p : (WCSInstance 2 d × ℕ) × (ℕ × Bool) => p.2.1)
        (encPair (encPair (encWCS 2 d) encUnary) (encPair encNat encBool)) encNat :=
      (ComputableInPolyTime.fst encNat encBool).comp
        (ComputableInPolyTime.snd (encPair (encWCS 2 d) encUnary) (encPair encNat encBool))
    have he2 : ComputableInPolyTime
        (fun p : (WCSInstance 2 d × ℕ) × (ℕ × Bool) => !p.2.2)
        (encPair (encPair (encWCS 2 d) encUnary) (encPair encNat encBool)) encBool := by
      have : (fun p : (WCSInstance 2 d × ℕ) × (ℕ × Bool) => !p.2.2) =
          fun p => if p.2.2 = true then false else true :=
        funext fun p => by cases p.2.2 <;> rfl
      rw [this]
      exact ComputableInPolyTime.ite'
        ((ComputableInPolyTime.snd encNat encBool).comp
          (ComputableInPolyTime.snd (encPair (encWCS 2 d) encUnary) (encPair encNat encBool)))
        (.const false) (.const true)
    have hcs1 := computableInPolyTime_certs1Val d (hn.comp hfst2) (hg.comp hfst2) he1 he2
    refine ComputableInPolyTime.mapWithInput hcs1 ?_
    have hfst3 : ComputableInPolyTime
        (fun q : ((WCSInstance 2 d × ℕ) × (ℕ × Bool)) × List (ℕ × Bool) => q.1.1.1)
        (encPair (encPair (encPair (encWCS 2 d) encUnary) (encPair encNat encBool))
          (encList (encPair encUnary encBool))) (encWCS 2 d) :=
      hfst2.comp (ComputableInPolyTime.fst _ _)
    have hM2u3 := hM2u.comp hfst3
    have hM2b3 := hM2b.comp hfst3
    have hB3 := hBList.comp hfst3
    have hMBu3 := hMBu.comp hfst3
    have hother : ComputableInPolyTime
        (fun q : ((WCSInstance 2 d × ℕ) × (ℕ × Bool)) × List (ℕ × Bool) =>
          (List.range (certs2 d q.1.1.1.circuit.toCircuit.1 q.1.1.1.circuit.toCircuit.2.code.1
            (q.1.1.1.circuit.toCircuit.2.code.2.getD 0 0)).length).filter fun a' =>
              decide (a' ≠ q.1.1.2))
        (encPair (encPair (encPair (encWCS 2 d) encUnary) (encPair encNat encBool))
          (encList (encPair encUnary encBool))) (encList encNat) := by
      have hf : ComputableInPolyTime
          (fun q : ((WCSInstance 2 d × ℕ) × (ℕ × Bool)) × List (ℕ × Bool) =>
            (List.range (certs2 d q.1.1.1.circuit.toCircuit.1 q.1.1.1.circuit.toCircuit.2.code.1
              (q.1.1.1.circuit.toCircuit.2.code.2.getD 0 0)).length).filter fun a' =>
                decide (a' ≠ q.1.1.2))
          (encPair (encPair (encPair (encWCS 2 d) encUnary) (encPair encNat encBool))
            (encList (encPair encUnary encBool))) (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hM2u3) ?_
        polytime
      exact list_unary_to_binary hf
    have hrefs : ComputableInPolyTime
        (fun q : ((WCSInstance 2 d × ℕ) × (ℕ × Bool)) × List (ℕ × Bool) =>
          ((List.range (brackets d q.1.1.1.circuit.toCircuit.1
              (min (q.1.1.1.circuit.toCircuit.1 + 1) q.1.1.1.weight)).length).filter fun b =>
            refutes q.1.1.1.circuit.toCircuit.1
              (min (q.1.1.1.circuit.toCircuit.1 + 1) q.1.1.1.weight)
              q.1.1.1.circuit.toCircuit.2.code.1 q.2
              ((brackets d q.1.1.1.circuit.toCircuit.1
                (min (q.1.1.1.circuit.toCircuit.1 + 1) q.1.1.1.weight)).getD b [])).map
            ((certs2 d q.1.1.1.circuit.toCircuit.1 q.1.1.1.circuit.toCircuit.2.code.1
              (q.1.1.1.circuit.toCircuit.2.code.2.getD 0 0)).length + ·))
        (encPair (encPair (encPair (encWCS 2 d) encUnary) (encPair encNat encBool))
          (encList (encPair encUnary encBool))) (encList encNat) := by
      have hf : ComputableInPolyTime
          (fun q : ((WCSInstance 2 d × ℕ) × (ℕ × Bool)) × List (ℕ × Bool) =>
            (List.range (brackets d q.1.1.1.circuit.toCircuit.1
                (min (q.1.1.1.circuit.toCircuit.1 + 1) q.1.1.1.weight)).length).filter fun b =>
              refutes q.1.1.1.circuit.toCircuit.1
                (min (q.1.1.1.circuit.toCircuit.1 + 1) q.1.1.1.weight)
                q.1.1.1.circuit.toCircuit.2.code.1 q.2
                ((brackets d q.1.1.1.circuit.toCircuit.1
                  (min (q.1.1.1.circuit.toCircuit.1 + 1) q.1.1.1.weight)).getD b []))
          (encPair (encPair (encPair (encWCS 2 d) encUnary) (encPair encNat encBool))
            (encList (encPair encUnary encBool))) (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hMBu3) ?_
        have hfst4 : ComputableInPolyTime
            (fun r : (((WCSInstance 2 d × ℕ) × (ℕ × Bool)) × List (ℕ × Bool)) × ℕ => r.1.1.1.1)
            (encPair (encPair (encPair (encPair (encWCS 2 d) encUnary) (encPair encNat encBool))
              (encList (encPair encUnary encBool))) encUnary) (encWCS 2 d) :=
          hfst3.comp (ComputableInPolyTime.fst _ encUnary)
        have hb4 : ComputableInPolyTime
            (fun r : (((WCSInstance 2 d × ℕ) × (ℕ × Bool)) × List (ℕ × Bool)) × ℕ => r.2)
            (encPair (encPair (encPair (encPair (encWCS 2 d) encUnary) (encPair encNat encBool))
              (encList (encPair encUnary encBool))) encUnary) encNat :=
          ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
        have hP4 := ComputableInPolyTime.listGetD_binary
          (encA := encList (encPair encUnary encUnary))
          (encL := encList (encList (encPair encUnary encUnary))) []
          (hB3.comp (ComputableInPolyTime.fst _ encUnary)) hb4
        exact computableInPolyTime_refutes_local (hn.comp hfst4) (hkk.comp hfst4) (hg.comp hfst4)
          (by fun_prop) hP4
      refine ComputableInPolyTime.mapWithInput hf ?_
      have hb4 : ComputableInPolyTime
          (fun r : (((WCSInstance 2 d × ℕ) × (ℕ × Bool)) × List (ℕ × Bool)) × ℕ => r.2)
          (encPair (encPair (encPair (encPair (encWCS 2 d) encUnary) (encPair encNat encBool))
            (encList (encPair encUnary encBool))) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      have hM : ComputableInPolyTime
          (fun r : (((WCSInstance 2 d × ℕ) × (ℕ × Bool)) × List (ℕ × Bool)) × ℕ =>
            (certs2 d r.1.1.1.1.circuit.toCircuit.1 r.1.1.1.1.circuit.toCircuit.2.code.1
              (r.1.1.1.1.circuit.toCircuit.2.code.2.getD 0 0)).length)
          (encPair (encPair (encPair (encPair (encWCS 2 d) encUnary) (encPair encNat encBool))
            (encList (encPair encUnary encBool))) encUnary) encNat :=
        hM2b3.comp (ComputableInPolyTime.fst _ encUnary)
      polytime
    exact ComputableInPolyTime.listAppend' hother hrefs
  have hsets := ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hcertGroup hbracketGroups) hcompat) hverify
  exact computableInPolyTime_hittingSet_mk hnumEl hsets hbound

end PolyTimeW2

/-- `WCS 2 d` fpt-reduces to `HittingSet` for every fixed depth `d`. -/
theorem wcs2_fptReducible_hittingSet (d : ℕ) :
    FPTReducible (encWCS 2 d) encHittingSet WCSInstance.weight HittingSetInstance.bound
      (WCS 2 d) HittingSet :=
  FPTReducible.of_computableInPolyTime (computableInPolyTime_wcs2ToHittingSet d)
    (h := fun k => (k + 1) ^ 2 ^ (d + 1) + 1) (wcs2ToHittingSet_bound_le d)
    wcs2ToHittingSet_mem_iff

/-- **`HittingSet` is `W[2]`-hard** with the hitting-set size bound as the parameter. -/
theorem hittingSet_w2Hard :
    WHard 2 encHittingSet HittingSetInstance.bound HittingSet :=
  wHard_iff.2 wcs2_fptReducible_hittingSet

/-! ### `NP`-Hardness and `W[2]`-Hardness of `WeightedCNFSAT` -/

private def hittingSetToWeightedCNF (x : HittingSetInstance) : WeightedCNFSATInstance :=
  let kk := min x.numElements x.bound
  let tauts : CNF ℕ := (List.range (x.numElements + kk)).map fun u => [(u, true), (u, false)]
  let clauses : CNF ℕ := x.sets.map fun C =>
    (C.filter fun u => decide (u < x.numElements)).map fun u => (u, true)
  ⟨tauts ++ clauses, kk⟩

private theorem hittingSetToWeightedCNF_mem_iff (x : HittingSetInstance) :
    x ∈ HittingSet ↔ hittingSetToWeightedCNF x ∈ WeightedCNFSAT := by
  classical
  obtain ⟨n, sets, k⟩ := x
  set kk := min n k
  set tauts : CNF ℕ := (List.range (n + kk)).map fun u => [(u, true), (u, false)]
  set clauses : CNF ℕ := sets.map fun C =>
    (C.filter fun u => decide (u < n)).map fun u => (u, true)
  have hvars_mem : ∀ v, v ∈ (tauts ++ clauses).distinctVars ↔ v < n + kk := by
    intro v
    rw [CNF.mem_distinctVars, CNF.mem_vars]
    constructor
    · rintro ⟨c, hc, b, hmem⟩
      rcases List.mem_append.1 hc with h1 | h2
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h1
        rw [List.mem_range] at hu
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hu
      · obtain ⟨C, -, rfl⟩ := List.mem_map.1 h2
        obtain ⟨u, hu, hpair⟩ := List.mem_map.1 hmem
        simp only [List.mem_filter, decide_eq_true_eq] at hu
        have hv : v = u := (Prod.mk.inj hpair).1.symm
        omega
    · intro hv
      refine ⟨[(v, true), (v, false)], List.mem_append_left _ (List.mem_map.2
        ⟨v, List.mem_range.2 hv, rfl⟩), true, List.mem_cons_self ..⟩
  have hwt_eq : ∀ σ : ℕ → Bool,
      hammingWeight (tauts ++ clauses) σ =
        ((Finset.range (n + kk)).filter fun u => σ u = true).card := by
    intro σ
    rw [hammingWeight_eq_length_filter]
    rw [← List.toFinset_card_of_nodup ((CNF.nodup_distinctVars _).filter _)]
    congr 1
    ext u
    simp [hvars_mem]
  rw [mem_HittingSet, mem_WeightedCNFSAT]
  simp only [hittingSetToWeightedCNF]
  change (∃ X : Finset ℕ, (∀ u ∈ X, u < n) ∧ X.card ≤ k ∧ ∀ C ∈ sets, ∃ u ∈ X, u ∈ C) ↔
    ∃ σ : ℕ → Bool, (tauts ++ clauses).eval σ = true ∧ hammingWeight (tauts ++ clauses) σ = kk
  constructor
  · rintro ⟨X, hXlt, hXcard, hhit⟩
    have hXkk : X.card ≤ kk := le_min (by
      calc X.card ≤ (Finset.range n).card := Finset.card_le_card fun u hu =>
            Finset.mem_range.2 (hXlt u hu)
        _ = n := Finset.card_range n) hXcard
    let pad := kk - X.card
    let σ : ℕ → Bool := fun u => decide (u ∈ X ∨ (n ≤ u ∧ u < n + pad))
    refine ⟨σ, ?_, ?_⟩
    · rw [CNF.eval_eq_true_iff]
      intro c hc
      rcases List.mem_append.1 hc with h1 | h2
      · obtain ⟨u, -, rfl⟩ := List.mem_map.1 h1
        rw [Clause.eval_eq_true_iff]
        cases hσ : σ u
        · exact ⟨(u, false), by simp, hσ⟩
        · exact ⟨(u, true), by simp, hσ⟩
      · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 h2
        obtain ⟨u, huX, huC⟩ := hhit C hC
        rw [Clause.eval_eq_true_iff]
        refine ⟨(u, true), List.mem_map.2 ⟨u, List.mem_filter.2 ⟨huC, decide_eq_true (hXlt u huX)⟩,
          rfl⟩, ?_⟩
        simp [σ, huX]
    · rw [hwt_eq]
      have hset : (Finset.range (n + kk)).filter (fun u => σ u = true) =
          X ∪ Finset.Ico n (n + pad) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_range, σ, decide_eq_true_eq, Finset.mem_union,
          Finset.mem_Ico]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (huX | ⟨h1, h2⟩)
          · exact ⟨by have := hXlt u huX; omega, Or.inl huX⟩
          · exact ⟨by omega, Or.inr ⟨h1, h2⟩⟩
      rw [hset, Finset.card_union_of_disjoint, Nat.card_Ico]
      · omega
      · rw [Finset.disjoint_left]
        intro u huX huIco
        rw [Finset.mem_Ico] at huIco
        have := hXlt u huX
        omega
  · rintro ⟨σ, heval, hwt⟩
    rw [hwt_eq] at hwt
    let X : Finset ℕ := (Finset.range n).filter fun u => σ u = true
    have hXsub : X ⊆ (Finset.range (n + kk)).filter fun u => σ u = true := by
      intro u hu
      simp only [X, Finset.mem_filter, Finset.mem_range] at hu ⊢
      exact ⟨by omega, hu.2⟩
    refine ⟨X, fun u hu => Finset.mem_range.1 (Finset.mem_filter.1 hu).1,
      ((Finset.card_le_card hXsub).trans_eq hwt).trans (Nat.min_le_right n k), fun C hC => ?_⟩
    have hc := (CNF.eval_eq_true_iff σ _).1 heval _
      (List.mem_append_right _ (List.mem_map.2 ⟨C, hC, rfl⟩))
    obtain ⟨l, hl, hσl⟩ := (Clause.eval_eq_true_iff σ _).1 hc
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hl
    simp only [List.mem_filter, decide_eq_true_eq] at hu
    exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_range.2 hu.2, hσl⟩, hu.1⟩

private theorem computableInPolyTime_hittingSetToWeightedCNF :
    ComputableInPolyTime hittingSetToWeightedCNF encHittingSet encWeightedCNFSAT := by
  have hn := computableInPolyTime_hittingSet_numElements .id'
  have hsets := computableInPolyTime_hittingSet_sets .id'
  have hb := computableInPolyTime_hittingSet_bound .id'
  have hkk_u : ComputableInPolyTime (fun x : HittingSetInstance => min x.numElements x.bound)
      encHittingSet encUnary := by fun_prop
  have hkk_b : ComputableInPolyTime (fun x : HittingSetInstance => min x.numElements x.bound)
      encHittingSet encNat :=
    ComputableInPolyTime.unary_to_binary.comp hkk_u
  have htot_u : ComputableInPolyTime (fun x : HittingSetInstance =>
      x.numElements + min x.numElements x.bound) encHittingSet encUnary :=
    ComputableInPolyTime.unary_add' hn hkk_u
  have htauts : ComputableInPolyTime (fun x : HittingSetInstance =>
      (List.range (x.numElements + min x.numElements x.bound)).map fun u =>
        [(u, true), (u, false)]) encHittingSet encCNF := by
    refine ComputableInPolyTime.mapWithInput (encA := encUnary)
      (encB := encList (encPair encNat encBool)) (ComputableInPolyTime.range.comp htot_u) ?_
    have hu : ComputableInPolyTime (fun p : HittingSetInstance × ℕ => p.2)
        (encPair encHittingSet encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    polytime
  have hclauses : ComputableInPolyTime (fun x : HittingSetInstance =>
      x.sets.map fun C => (C.filter fun u => decide (u < x.numElements)).map fun u => (u, true))
      encHittingSet encCNF := by
    refine ComputableInPolyTime.mapWithInput hsets ?_
    have hfilt : ComputableInPolyTime (fun p : HittingSetInstance × List ℕ =>
        p.2.filter fun u => decide (u < p.1.numElements))
        (encPair encHittingSet (encList encNat)) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
      have hn' : ComputableInPolyTime (fun q : (HittingSetInstance × List ℕ) × ℕ =>
          q.1.1.numElements) (encPair (encPair encHittingSet (encList encNat)) encNat) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (hn.comp (by fun_prop))
      have : (fun q : (HittingSetInstance × List ℕ) × ℕ => decide (q.2 < q.1.1.numElements)) =
          fun q => decide (q.2 + 1 ≤ q.1.1.numElements) := by
        funext q; simp
      rw [this]; polytime
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    polytime
  have hφ : ComputableInPolyTime (fun x : HittingSetInstance =>
      (hittingSetToWeightedCNF x).formula) encHittingSet encCNF :=
    ComputableInPolyTime.listAppend' htauts hclauses
  exact (hφ.prod hkk_b).of_enc_eq fun _ => rfl

/-- **`WeightedCNFSAT` is `NP`-hard** (`main.tex:182-194`). -/
theorem weightedCNFSAT_npHard : NPHard encWeightedCNFSAT WeightedCNFSAT :=
  hittingSet_npHard.trans ⟨hittingSetToWeightedCNF, computableInPolyTime_hittingSetToWeightedCNF,
    hittingSetToWeightedCNF_mem_iff⟩

/-- **`WeightedCNFSAT` is `W[2]`-hard** with the target Hamming weight as the parameter
(`main.tex:182-194`). -/
theorem weightedCNFSAT_w2Hard :
    WHard 2 encWeightedCNFSAT WeightedCNFSATInstance.weight WeightedCNFSAT :=
  hittingSet_w2Hard.trans (FPTReducible.of_computableInPolyTime
    computableInPolyTime_hittingSetToWeightedCNF (h := id)
    (fun x => Nat.min_le_right x.numElements x.bound)
    hittingSetToWeightedCNF_mem_iff)

end Papers.arxiv_1906_09865
