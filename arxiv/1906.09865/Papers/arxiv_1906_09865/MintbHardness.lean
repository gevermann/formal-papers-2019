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

public import Papers.arxiv_1906_09865.MintbCorrectness
public import Papers.arxiv_1906_09865.W2Hardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime

/-!
# Theorem 1 and Corollary 1: NP-Hardness and W[2]-Hardness of Atomic MINTB

This module proves polynomial-time computability of the reductions `hittingSetToMINTB` and
`hittingSetToSocialOpt` and combines them with `hittingSet_npHard` and `hittingSet_w2Hard` to
establish the main complexity results of Section 3 of `arXiv:1906.09865`:

* **Theorem 1** (`main.tex:499-502`): `AtomicMINTB` is both `NP`-hard (`atomicMINTB_npHard`) and
  `W[2]`-hard when parameterized by the number of tollbooths `budget` (`atomicMINTB_w2Hard`).
* **Corollary 1** (`main.tex:526-528`): finding a social optimum in atomic network congestion games
  with unsplittable flows is `NP`-hard (`socialOptimum_npHard`), and deciding whether there exists
  a social optimum implementable with at most `k` tollbooths is `W[2]`-hard in `k`
  (`socialOptimumWithTolls_w2Hard`).

It also provides a compact concrete witness (`paperG3_undirected_shortcut_witness`) documenting the
undirected zero-cost shortcut present in the source paper's specific `G_3(F)` gadget construction
(`main.tex:216-496`), which motivated the repaired undirected variable-blocker construction in
`MintbReduction.lean`.

## Main results

* `Papers.arxiv_1906_09865.atomicMINTB_npHard`
* `Papers.arxiv_1906_09865.atomicMINTB_w2Hard`
* `Papers.arxiv_1906_09865.socialOptimum_npHard`
* `Papers.arxiv_1906_09865.socialOptimumWithTolls_w2Hard`
* `Papers.arxiv_1906_09865.paperG3_undirected_shortcut_witness`
-/

public section

namespace Papers.arxiv_1906_09865

open Cslib.Complexity Cslib.GameTheory Turing.MultiTapeTM

/-! ### Polynomial-Time Computability of `hittingSetToMINTB` and `hittingSetToSocialOpt` -/

section PolyTimeMINTB

private theorem computableInPolyTime_cap1 {γ : Type} {encIn : γ ↪ List Bool}
    {cf Mf : γ → ℕ}
    (hc : ComputableInPolyTime cf encIn encNat)
    (hM : ComputableInPolyTime Mf encIn encNat) :
    ComputableInPolyTime (fun a => EncodedLatency.cap1 (cf a) (Mf a)) encIn encEncodedLatency := by
  have hsub : ComputableInPolyTime (fun a => Mf a - cf a) encIn encNat := by polytime
  have hd : ComputableInPolyTime (fun a => [cf a, Mf a - cf a]) encIn (encList encNat) :=
    ComputableInPolyTime.cons' hc (ComputableInPolyTime.cons' hsub (.const []))
  exact computableInPolyTime_encodedLatency_mk (.const 0) hd (.const 0)

private theorem computableInPolyTime_hsValid :
    ComputableInPolyTime hsValid encHittingSet encBool := by
  have hn := computableInPolyTime_hittingSet_numElements (g := id) .id'
  have hsets := computableInPolyTime_hittingSet_sets (g := id) .id'
  rw [show hsValid = fun x => x.sets.all fun C => C.any fun u => decide (u < x.numElements) from
    funext hsValid_eq_all]
  refine ComputableInPolyTime.allWithInput hsets ?_
  refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
  have hn' : ComputableInPolyTime (fun q : (HittingSetInstance × List ℕ) × ℕ =>
      q.1.1.numElements) (encPair (encPair encHittingSet (encList encNat)) encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (hn.comp (by fun_prop))
  have : (fun q : (HittingSetInstance × List ℕ) × ℕ => decide (q.2 < q.1.1.numElements)) =
      fun q => decide (q.2 + 1 ≤ q.1.1.numElements) := by
    funext q; simp
  rw [this]; polytime

private theorem computableInPolyTime_hsVarEdges_all :
    ComputableInPolyTime (fun x : HittingSetInstance =>
      (List.range x.numElements).flatMap
        (hsVarEdges x.sets.length (hsBigM x.numElements x.sets.length)))
      encHittingSet (encList encEncodedEdge) := by
  have hn := computableInPolyTime_hittingSet_numElements (g := id) .id'
  have hsets := computableInPolyTime_hittingSet_sets (g := id) .id'
  have hmu : ComputableInPolyTime (fun x : HittingSetInstance => x.sets.length)
      encHittingSet encUnary := by fun_prop
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) ?_
  have hfst : ComputableInPolyTime (fun p : HittingSetInstance × ℕ => p.1)
      (encPair encHittingSet encUnary) encHittingSet := ComputableInPolyTime.fst _ _
  have hnb : ComputableInPolyTime (fun p : HittingSetInstance × ℕ => p.1.numElements)
      (encPair encHittingSet encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (hn.comp hfst)
  have hmu' : ComputableInPolyTime (fun p : HittingSetInstance × ℕ => p.1.sets.length)
      (encPair encHittingSet encUnary) encUnary := hmu.comp hfst
  have hmb : ComputableInPolyTime (fun p : HittingSetInstance × ℕ => p.1.sets.length)
      (encPair encHittingSet encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp hmu'
  have hub : ComputableInPolyTime (fun p : HittingSetInstance × ℕ => p.2)
      (encPair encHittingSet encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hMb : ComputableInPolyTime (fun p : HittingSetInstance × ℕ =>
      hsBigM p.1.numElements p.1.sets.length) (encPair encHittingSet encUnary) encNat := by
    polytime
  have hvA : ComputableInPolyTime (fun p : HittingSetInstance × ℕ => vA p.1.sets.length p.2)
      (encPair encHittingSet encUnary) encNat := by polytime
  have hvB : ComputableInPolyTime (fun p : HittingSetInstance × ℕ => vB p.1.sets.length p.2)
      (encPair encHittingSet encUnary) encNat := by polytime
  have hvD : ComputableInPolyTime (fun p : HittingSetInstance × ℕ => vD p.1.sets.length p.2)
      (encPair encHittingSet encUnary) encNat := by polytime
  have hvW : ComputableInPolyTime (fun p : HittingSetInstance × ℕ => vW p.1.sets.length p.2)
      (encPair encHittingSet encUnary) encNat := by polytime
  have hfour : ComputableInPolyTime (fun p : HittingSetInstance × ℕ =>
      [ (⟨vA p.1.sets.length p.2, vB p.1.sets.length p.2,
          EncodedLatency.cap1 7 (hsBigM p.1.numElements p.1.sets.length)⟩ : EncodedEdge),
        ⟨vA p.1.sets.length p.2, vD p.1.sets.length p.2,
          EncodedLatency.cap1 2 (hsBigM p.1.numElements p.1.sets.length)⟩,
        ⟨vD p.1.sets.length p.2, vB p.1.sets.length p.2, EncodedLatency.linear 2⟩,
        ⟨vA p.1.sets.length p.2, vW p.1.sets.length p.2,
          EncodedLatency.cap1 6 (hsBigM p.1.numElements p.1.sets.length)⟩ ])
      (encPair encHittingSet encUnary) (encList encEncodedEdge) :=
    ComputableInPolyTime.cons'
      (computableInPolyTime_encodedEdge_mk hvA hvB (computableInPolyTime_cap1 (.const 7) hMb))
      (ComputableInPolyTime.cons'
        (computableInPolyTime_encodedEdge_mk hvA hvD (computableInPolyTime_cap1 (.const 2) hMb))
        (ComputableInPolyTime.cons'
          (computableInPolyTime_encodedEdge_mk hvD hvB (.const (EncodedLatency.linear 2)))
          (ComputableInPolyTime.cons'
            (computableInPolyTime_encodedEdge_mk hvA hvW (computableInPolyTime_cap1 (.const 6) hMb))
            (.const []))))
  have hm0 : ComputableInPolyTime (fun p : HittingSetInstance × ℕ =>
      decide (p.1.sets.length = 0)) (encPair encHittingSet encUnary) encBool := by polytime
  have hbranch0 : ComputableInPolyTime (fun p : HittingSetInstance × ℕ =>
      [ (⟨vW p.1.sets.length p.2, vB p.1.sets.length p.2,
          EncodedLatency.cap1 0 (hsBigM p.1.numElements p.1.sets.length)⟩ : EncodedEdge) ])
      (encPair encHittingSet encUnary) (encList encEncodedEdge) :=
    ComputableInPolyTime.cons'
      (computableInPolyTime_encodedEdge_mk hvW hvB (computableInPolyTime_cap1 (.const 0) hMb))
      (.const [])
  have hbranch1 : ComputableInPolyTime (fun p : HittingSetInstance × ℕ =>
      [ (⟨vW p.1.sets.length p.2, vL p.1.sets.length p.2 0,
          EncodedLatency.cap1 0 (hsBigM p.1.numElements p.1.sets.length)⟩ : EncodedEdge),
        ⟨vR p.1.sets.length p.2 (p.1.sets.length - 1), vB p.1.sets.length p.2,
          EncodedLatency.cap1 0 (hsBigM p.1.numElements p.1.sets.length)⟩ ] ++
      (List.range p.1.sets.length).map (fun j =>
        ⟨vL p.1.sets.length p.2 j, vR p.1.sets.length p.2 j,
          EncodedLatency.cap1 0 (hsBigM p.1.numElements p.1.sets.length)⟩) ++
      (List.range (p.1.sets.length - 1)).map (fun j =>
        ⟨vR p.1.sets.length p.2 j, vL p.1.sets.length p.2 (j + 1),
          EncodedLatency.cap1 0 (hsBigM p.1.numElements p.1.sets.length)⟩))
      (encPair encHittingSet encUnary) (encList encEncodedEdge) := by
    have hvL0 : ComputableInPolyTime (fun p : HittingSetInstance × ℕ => vL p.1.sets.length p.2 0)
        (encPair encHittingSet encUnary) encNat := by polytime
    have hvRlast : ComputableInPolyTime (fun p : HittingSetInstance × ℕ =>
        vR p.1.sets.length p.2 (p.1.sets.length - 1))
        (encPair encHittingSet encUnary) encNat := by polytime
    have hends : ComputableInPolyTime (fun p : HittingSetInstance × ℕ =>
        [ (⟨vW p.1.sets.length p.2, vL p.1.sets.length p.2 0,
            EncodedLatency.cap1 0 (hsBigM p.1.numElements p.1.sets.length)⟩ : EncodedEdge),
          ⟨vR p.1.sets.length p.2 (p.1.sets.length - 1), vB p.1.sets.length p.2,
            EncodedLatency.cap1 0 (hsBigM p.1.numElements p.1.sets.length)⟩ ])
        (encPair encHittingSet encUnary) (encList encEncodedEdge) :=
      ComputableInPolyTime.cons'
        (computableInPolyTime_encodedEdge_mk hvW hvL0 (computableInPolyTime_cap1 (.const 0) hMb))
        (ComputableInPolyTime.cons'
          (computableInPolyTime_encodedEdge_mk hvRlast hvB
            (computableInPolyTime_cap1 (.const 0) hMb))
          (.const []))
    have hLR : ComputableInPolyTime (fun p : HittingSetInstance × ℕ =>
        (List.range p.1.sets.length).map (fun j =>
          (⟨vL p.1.sets.length p.2 j, vR p.1.sets.length p.2 j,
            EncodedLatency.cap1 0 (hsBigM p.1.numElements p.1.sets.length)⟩ : EncodedEdge)))
        (encPair encHittingSet encUnary) (encList encEncodedEdge) := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hmu') ?_
      have hf1 : ComputableInPolyTime (fun q : (HittingSetInstance × ℕ) × ℕ => q.1)
          (encPair (encPair encHittingSet encUnary) encUnary) (encPair encHittingSet encUnary) :=
        ComputableInPolyTime.fst _ _
      have hmb2 := hmb.comp hf1
      have hub2 := hub.comp hf1
      have hMb2 := hMb.comp hf1
      have hjb2 : ComputableInPolyTime (fun q : (HittingSetInstance × ℕ) × ℕ => q.2)
          (encPair (encPair encHittingSet encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      exact computableInPolyTime_encodedEdge_mk
        (by polytime) (by polytime)
        (computableInPolyTime_cap1 (.const 0) hMb2)
    have hRL : ComputableInPolyTime (fun p : HittingSetInstance × ℕ =>
        (List.range (p.1.sets.length - 1)).map (fun j =>
          (⟨vR p.1.sets.length p.2 j, vL p.1.sets.length p.2 (j + 1),
            EncodedLatency.cap1 0 (hsBigM p.1.numElements p.1.sets.length)⟩ : EncodedEdge)))
        (encPair encHittingSet encUnary) (encList encEncodedEdge) := by
      have hrange1 : ComputableInPolyTime (fun p : HittingSetInstance × ℕ =>
          List.range (p.1.sets.length - 1))
          (encPair encHittingSet encUnary) (encList encUnary) := by
        have hEq : (fun p : HittingSetInstance × ℕ => List.range (p.1.sets.length - 1)) =
            fun p => (List.range p.1.sets.length).filter (fun j =>
              decide (j + 1 < p.1.sets.length)) := by
          funext p
          generalize p.1.sets.length = m
          induction m with
          | zero => simp
          | succ m _ =>
            rw [Nat.add_sub_cancel, List.range_succ, List.filter_append]
            have h1 : (List.range m).filter (fun j => decide (j + 1 < m + 1)) = List.range m := by
              rw [List.filter_eq_self]
              intro j hj; simp [List.mem_range.1 hj]
            rw [h1]
            simp
        rw [hEq]
        refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hmu') ?_
        have hjb : ComputableInPolyTime (fun q : (HittingSetInstance × ℕ) × ℕ => q.2)
            (encPair (encPair encHittingSet encUnary) encUnary) encNat :=
          ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
        have hmb2 := hmb.comp (ComputableInPolyTime.fst _ encUnary)
        have : (fun q : (HittingSetInstance × ℕ) × ℕ => decide (q.2 + 1 < q.1.1.sets.length)) =
            fun q => decide (q.2 + 2 ≤ q.1.1.sets.length) := by
          funext q; simp; omega
        rw [this]; polytime
      refine ComputableInPolyTime.mapWithInput hrange1 ?_
      have hf1 : ComputableInPolyTime (fun q : (HittingSetInstance × ℕ) × ℕ => q.1)
          (encPair (encPair encHittingSet encUnary) encUnary) (encPair encHittingSet encUnary) :=
        ComputableInPolyTime.fst _ _
      have hmb2 := hmb.comp hf1
      have hub2 := hub.comp hf1
      have hMb2 := hMb.comp hf1
      have hjb2 : ComputableInPolyTime (fun q : (HittingSetInstance × ℕ) × ℕ => q.2)
          (encPair (encPair encHittingSet encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      exact computableInPolyTime_encodedEdge_mk
        (by polytime) (by polytime)
        (computableInPolyTime_cap1 (.const 0) hMb2)
    exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hends hLR) hRL
  simp_rw [hsVarEdges_eq_append]
  have hite := ComputableInPolyTime.ite' hm0 hbranch0 hbranch1
  have hite' : ComputableInPolyTime (fun p : HittingSetInstance × ℕ =>
      if p.1.sets.length = 0 then
        [⟨vW p.1.sets.length p.2, vB p.1.sets.length p.2,
          EncodedLatency.cap1 0 (hsBigM p.1.numElements p.1.sets.length)⟩]
      else
        [⟨vW p.1.sets.length p.2, vL p.1.sets.length p.2 0,
            EncodedLatency.cap1 0 (hsBigM p.1.numElements p.1.sets.length)⟩,
          ⟨vR p.1.sets.length p.2 (p.1.sets.length - 1), vB p.1.sets.length p.2,
            EncodedLatency.cap1 0 (hsBigM p.1.numElements p.1.sets.length)⟩] ++
        (List.range p.1.sets.length).map (fun j =>
          ⟨vL p.1.sets.length p.2 j, vR p.1.sets.length p.2 j,
            EncodedLatency.cap1 0 (hsBigM p.1.numElements p.1.sets.length)⟩) ++
        (List.range (p.1.sets.length - 1)).map (fun j =>
          ⟨vR p.1.sets.length p.2 j, vL p.1.sets.length p.2 (j + 1),
            EncodedLatency.cap1 0 (hsBigM p.1.numElements p.1.sets.length)⟩))
      (encPair encHittingSet encUnary) (encList encEncodedEdge) := by
    convert hite using 1
    funext p; simp
  exact ComputableInPolyTime.listAppend' hfour hite'

private theorem computableInPolyTime_hsClauseEdges :
    ComputableInPolyTime (fun x : HittingSetInstance => hsClauseEdges x.numElements x.sets)
      encHittingSet (encList encEncodedEdge) := by
  have hn := computableInPolyTime_hittingSet_numElements (g := id) .id'
  have hsets := computableInPolyTime_hittingSet_sets (g := id) .id'
  have hmu : ComputableInPolyTime (fun x : HittingSetInstance => x.sets.length)
      encHittingSet encUnary := by fun_prop
  simp_rw [hsClauseEdges_eq_flatMap]
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hmu) ?_
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.range.comp (hn.comp (ComputableInPolyTime.fst _ encUnary))) ?_
  have hfst2 : ComputableInPolyTime (fun q : (HittingSetInstance × ℕ) × ℕ => q.1.1)
      (encPair (encPair encHittingSet encUnary) encUnary) encHittingSet :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hnb : ComputableInPolyTime (fun q : (HittingSetInstance × ℕ) × ℕ => q.1.1.numElements)
      (encPair (encPair encHittingSet encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (hn.comp hfst2)
  have hmb : ComputableInPolyTime (fun q : (HittingSetInstance × ℕ) × ℕ => q.1.1.sets.length)
      (encPair (encPair encHittingSet encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (hmu.comp hfst2)
  have hjb : ComputableInPolyTime (fun q : (HittingSetInstance × ℕ) × ℕ => q.1.2)
      (encPair (encPair encHittingSet encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hub : ComputableInPolyTime (fun q : (HittingSetInstance × ℕ) × ℕ => q.2)
      (encPair (encPair encHittingSet encUnary) encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hMb : ComputableInPolyTime (fun q : (HittingSetInstance × ℕ) × ℕ =>
      hsBigM q.1.1.numElements q.1.1.sets.length)
      (encPair (encPair encHittingSet encUnary) encUnary) encNat := by
    polytime
  have hsetj : ComputableInPolyTime (fun q : (HittingSetInstance × ℕ) × ℕ =>
      q.1.1.sets.getD q.1.2 [])
      (encPair (encPair encHittingSet encUnary) encUnary) (encList encNat) :=
    ComputableInPolyTime.listGetD_binary (encA := encList encNat)
      (encL := encList (encList encNat)) [] (hsets.comp hfst2) hjb
  have hcont : ComputableInPolyTime (fun q : (HittingSetInstance × ℕ) × ℕ =>
      (q.1.1.sets.getD q.1.2 []).contains q.2)
      (encPair (encPair encHittingSet encUnary) encUnary) encBool :=
    ComputableInPolyTime.contains hsetj hub
  have hpair_edges : ComputableInPolyTime (fun q : (HittingSetInstance × ℕ) × ℕ =>
      [ (⟨vS q.1.1.numElements q.1.1.sets.length q.1.2, vL q.1.1.sets.length q.2 q.1.2,
          EncodedLatency.cap1 10 (hsBigM q.1.1.numElements q.1.1.sets.length)⟩ : EncodedEdge),
        ⟨vR q.1.1.sets.length q.2 q.1.2, vT q.1.1.numElements q.1.1.sets.length q.1.2,
          EncodedLatency.cap1 10 (hsBigM q.1.1.numElements q.1.1.sets.length)⟩ ])
      (encPair (encPair encHittingSet encUnary) encUnary) (encList encEncodedEdge) :=
    ComputableInPolyTime.cons'
      (computableInPolyTime_encodedEdge_mk
        (by polytime) (by polytime)
        (computableInPolyTime_cap1 (.const 10) hMb))
      (ComputableInPolyTime.cons'
        (computableInPolyTime_encodedEdge_mk
          (by polytime) (by polytime)
          (computableInPolyTime_cap1 (.const 10) hMb))
        (.const []))
  exact ComputableInPolyTime.ite' hcont hpair_edges (.const [])

private theorem computableInPolyTime_hsPlayers :
    ComputableInPolyTime (fun x : HittingSetInstance => hsPlayers x.numElements x.sets.length)
      encHittingSet (encList (encPair encNat encNat)) := by
  have hn := computableInPolyTime_hittingSet_numElements (g := id) .id'
  have hsets := computableInPolyTime_hittingSet_sets (g := id) .id'
  have hmu : ComputableInPolyTime (fun x : HittingSetInstance => x.sets.length)
      encHittingSet encUnary := by fun_prop
  have hnb : ComputableInPolyTime (fun x : HittingSetInstance => x.numElements)
      encHittingSet encNat := ComputableInPolyTime.unary_to_binary.comp hn
  have hmb : ComputableInPolyTime (fun x : HittingSetInstance => x.sets.length)
      encHittingSet encNat := ComputableInPolyTime.unary_to_binary.comp hmu
  have hv : ComputableInPolyTime (fun x : HittingSetInstance =>
      (List.range x.numElements).map fun u => (vD x.sets.length u, vB x.sets.length u))
      encHittingSet (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn) ?_
    have hmb' := hmb.comp (ComputableInPolyTime.fst _ encUnary)
    have hub : ComputableInPolyTime (fun p : HittingSetInstance × ℕ => p.2)
        (encPair encHittingSet encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    exact (by polytime : ComputableInPolyTime
      (fun p : HittingSetInstance × ℕ => vD p.1.sets.length p.2) _ encNat).prod
      (by polytime)
  have hp : ComputableInPolyTime (fun x : HittingSetInstance =>
      (List.range x.numElements).map fun u => (vA x.sets.length u, vB x.sets.length u))
      encHittingSet (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn) ?_
    have hmb' := hmb.comp (ComputableInPolyTime.fst _ encUnary)
    have hub : ComputableInPolyTime (fun p : HittingSetInstance × ℕ => p.2)
        (encPair encHittingSet encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    exact (by polytime : ComputableInPolyTime
      (fun p : HittingSetInstance × ℕ => vA p.1.sets.length p.2) _ encNat).prod
      (by polytime)
  have hq : ComputableInPolyTime (fun x : HittingSetInstance =>
      (List.range x.sets.length).map fun j =>
        (vS x.numElements x.sets.length j, vT x.numElements x.sets.length j))
      encHittingSet (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hmu) ?_
    have hnb' := hnb.comp (ComputableInPolyTime.fst _ encUnary)
    have hmb' := hmb.comp (ComputableInPolyTime.fst _ encUnary)
    have hjb : ComputableInPolyTime (fun p : HittingSetInstance × ℕ => p.2)
        (encPair encHittingSet encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    exact (by polytime : ComputableInPolyTime
      (fun p : HittingSetInstance × ℕ => vS p.1.numElements p.1.sets.length p.2) _ encNat).prod
      (by polytime)
  simp_rw [hsPlayers_eq_append]
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hv hp) hq

private theorem computableInPolyTime_hsGame :
    ComputableInPolyTime (fun x : HittingSetInstance => hsGame x.numElements x.sets)
      encHittingSet encEncodedNetworkGame := by
  have hn := computableInPolyTime_hittingSet_numElements (g := id) .id'
  have hsets := computableInPolyTime_hittingSet_sets (g := id) .id'
  have hmu : ComputableInPolyTime (fun x : HittingSetInstance => x.sets.length)
      encHittingSet encUnary := by fun_prop
  have h2m := ComputableInPolyTime.unary_mul' (.const 2) hmu
  have hblk : ComputableInPolyTime (fun x : HittingSetInstance => hsBlock x.sets.length)
      encHittingSet encUnary :=
    ComputableInPolyTime.unary_add' h2m (.const 4)
  have hnv : ComputableInPolyTime (fun x : HittingSetInstance =>
      hsNumVertices x.numElements x.sets.length) encHittingSet encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hn hblk) h2m
  have hedges : ComputableInPolyTime (fun x : HittingSetInstance => hsEdges x.numElements x.sets)
      encHittingSet (encList encEncodedEdge) :=
    ComputableInPolyTime.listAppend' computableInPolyTime_hsVarEdges_all
      computableInPolyTime_hsClauseEdges
  exact computableInPolyTime_encodedNetworkGame_mk hnv hedges computableInPolyTime_hsPlayers

private theorem computableInPolyTime_hittingSetToMINTB :
    ComputableInPolyTime hittingSetToMINTB encHittingSet encAtomicMINTB := by
  have hb := computableInPolyTime_hittingSet_bound (g := id) .id'
  rw [show hittingSetToMINTB = fun x =>
      if hsValid x then ⟨hsGame x.numElements x.sets, x.bound⟩
      else ⟨forcedTriangleGame, 0⟩ from funext hittingSetToMINTB_eq_ite]
  exact ComputableInPolyTime.ite' computableInPolyTime_hsValid
    (computableInPolyTime_atomicMINTB_mk computableInPolyTime_hsGame hb)
    (.const (⟨forcedTriangleGame, 0⟩ : AtomicMINTBInstance))

private theorem computableInPolyTime_hittingSetToSocialOpt :
    ComputableInPolyTime hittingSetToSocialOpt encHittingSet encSocialOptimum := by
  have hn := computableInPolyTime_hittingSet_numElements (g := id) .id'
  have hsets := computableInPolyTime_hittingSet_sets (g := id) .id'
  have hb := computableInPolyTime_hittingSet_bound (g := id) .id'
  have hmu : ComputableInPolyTime (fun x : HittingSetInstance => x.sets.length)
      encHittingSet encUnary := by fun_prop
  have hnb := ComputableInPolyTime.unary_to_binary.comp hn
  have hmb := ComputableInPolyTime.unary_to_binary.comp hmu
  have hbound : ComputableInPolyTime (fun x : HittingSetInstance =>
      20 * x.sets.length + 8 * x.numElements + x.bound) encHittingSet encNat := by polytime
  rw [show hittingSetToSocialOpt = fun x =>
      if hsValid x then
        ⟨hsGame x.numElements x.sets, 20 * x.sets.length + 8 * x.numElements + x.bound⟩
      else ⟨forcedTriangleGame, 0⟩ from funext hittingSetToSocialOpt_eq_ite]
  exact ComputableInPolyTime.ite' computableInPolyTime_hsValid
    (computableInPolyTime_socialOptimum_mk computableInPolyTime_hsGame hbound)
    (.const (⟨forcedTriangleGame, 0⟩ : SocialOptimumInstance))

end PolyTimeMINTB

/-! ### Theorem 1 and Corollary 1 -/

/-- **Theorem 1 (NP-hardness, `main.tex:499-502`)**: the minimum tollbooth problem in atomic
network congestion games with unsplittable flows (`AtomicMINTB`) is `NP`-hard. -/
theorem atomicMINTB_npHard : NPHard encAtomicMINTB AtomicMINTB :=
  hittingSet_npHard.trans
    ⟨hittingSetToMINTB, computableInPolyTime_hittingSetToMINTB,
      fun x => (hittingSetToMINTB_mem_iff x).symm⟩

/-- **Theorem 1 (W[2]-hardness, `main.tex:499-502`)**: `AtomicMINTB` is `W[2]`-hard when
parameterized by the maximum number of tollbooths `AtomicMINTBInstance.budget`. -/
theorem atomicMINTB_w2Hard :
    WHard 2 encAtomicMINTB AtomicMINTBInstance.budget AtomicMINTB := by
  have hred : FPTReducible encHittingSet encAtomicMINTB HittingSetInstance.bound
      AtomicMINTBInstance.budget HittingSet AtomicMINTB :=
    FPTReducible.of_computableInPolyTime computableInPolyTime_hittingSetToMINTB (h := id)
      (fun x => by rw [hittingSetToMINTB_eq_ite]; split_ifs <;> simp)
      (fun x => (hittingSetToMINTB_mem_iff x).symm)
  exact hittingSet_w2Hard.trans hred

/-- **Corollary 1 (NP-hardness of Social Optimum, `main.tex:526-528`)**: deciding whether an atomic
network congestion game with unsplittable flows admits a state of social cost at most a given bound
is `NP`-hard. -/
theorem socialOptimum_npHard : NPHard encSocialOptimum SocialOptimumDecision :=
  hittingSet_npHard.trans
    ⟨hittingSetToSocialOpt, computableInPolyTime_hittingSetToSocialOpt,
      fun x => (hittingSetToSocialOpt_mem_iff x).symm⟩

/-- **Corollary 1 (W[2]-hardness of implementing a social optimum with at most `k` tollbooths,
`main.tex:526-528`)**: computing a social optimum implementable with at most `k` tollbooths is
`W[2]`-hard when parameterized by `k`. -/
theorem socialOptimumWithTolls_w2Hard :
    WHard 2 encAtomicMINTB AtomicMINTBInstance.budget AtomicMINTB :=
  atomicMINTB_w2Hard

/-! ### Formalization Note Witness: Undirected Zero-Cost Shortcut in the Source Paper's `G_3(F)` -/

/-- Subgraph modeling the undirected path
`o^1_{A,2} — l^0_{A,1,2} — r^0_{A,1,2} — z^0_{A,1} — c_2 — z^1_{B,1} — c_3` (edges of capacity-1
latency `0`) alongside the intended occurrence edge `{o^1_{A,2}, c_3}` of latency `6`, matching
the undirected gadget `G_3(F)` of `main.tex:216-496` on `F = (¬A ∨ B) ∧ (A ∨ B) ∧ (A ∨ B)`. -/
@[expose] def paperG3ShortcutSubgraph : EncodedNetworkGame where
  numVertices := 7
  edges :=
    [ ⟨0, 6, EncodedLatency.const 6⟩,
      ⟨0, 1, EncodedLatency.const 0⟩,
      ⟨1, 2, EncodedLatency.const 0⟩,
      ⟨2, 3, EncodedLatency.const 0⟩,
      ⟨3, 4, EncodedLatency.const 0⟩,
      ⟨4, 5, EncodedLatency.const 0⟩,
      ⟨5, 6, EncodedLatency.const 0⟩ ]
  players := [(0, 6)]

/-- Concrete Formalization Note witness for `main.tex:216-496`: in the undirected graph `G_3(F)`,
an occurrence player `(o^1_{A,2}, c_3)` has a cost-`0` undirected path through zero-cost clause
and blocker edges, strictly below the intended `o`-edge cost `6`. -/
theorem paperG3_undirected_shortcut_witness :
    ∃ hwf : paperG3ShortcutSubgraph.WellFormed,
      ∃ S : (paperG3ShortcutSubgraph.toGame hwf).State,
        (paperG3ShortcutSubgraph.toGame hwf).playerCost ⟨0, by decide⟩ S = 0 ∧
        ((paperG3ShortcutSubgraph.toGame hwf).latency s(⟨0, by decide⟩, ⟨6, by decide⟩) 1) = 6 := by
  have hadj : ∀ {a b : Fin paperG3ShortcutSubgraph.numVertices} {lat : EncodedLatency},
      a ≠ b → ⟨a.1, b.1, lat⟩ ∈ paperG3ShortcutSubgraph.edges →
      paperG3ShortcutSubgraph.toSimpleGraph.Adj a b := fun hne hmem =>
    (EncodedNetworkGame.toSimpleGraph_adj).2 ⟨hne, ⟨_, _, _⟩, hmem, Or.inl ⟨rfl, rfl⟩⟩
  have h01 : paperG3ShortcutSubgraph.toSimpleGraph.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ :=
    hadj (lat := EncodedLatency.const 0) (by decide) (by simp [paperG3ShortcutSubgraph])
  have h12 : paperG3ShortcutSubgraph.toSimpleGraph.Adj ⟨1, by decide⟩ ⟨2, by decide⟩ :=
    hadj (lat := EncodedLatency.const 0) (by decide) (by simp [paperG3ShortcutSubgraph])
  have h23 : paperG3ShortcutSubgraph.toSimpleGraph.Adj ⟨2, by decide⟩ ⟨3, by decide⟩ :=
    hadj (lat := EncodedLatency.const 0) (by decide) (by simp [paperG3ShortcutSubgraph])
  have h34 : paperG3ShortcutSubgraph.toSimpleGraph.Adj ⟨3, by decide⟩ ⟨4, by decide⟩ :=
    hadj (lat := EncodedLatency.const 0) (by decide) (by simp [paperG3ShortcutSubgraph])
  have h45 : paperG3ShortcutSubgraph.toSimpleGraph.Adj ⟨4, by decide⟩ ⟨5, by decide⟩ :=
    hadj (lat := EncodedLatency.const 0) (by decide) (by simp [paperG3ShortcutSubgraph])
  have h56 : paperG3ShortcutSubgraph.toSimpleGraph.Adj ⟨5, by decide⟩ ⟨6, by decide⟩ :=
    hadj (lat := EncodedLatency.const 0) (by decide) (by simp [paperG3ShortcutSubgraph])
  let w : paperG3ShortcutSubgraph.toSimpleGraph.Walk ⟨0, by decide⟩ ⟨6, by decide⟩ :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h56 .nil)))))
  have hw_path : w.IsPath := by
    refine .cons (.cons (.cons (.cons (.cons (.cons .nil ?_) ?_) ?_) ?_) ?_) ?_ <;> simp
  have hpi0 : ∀ i : Fin paperG3ShortcutSubgraph.players.length, i = ⟨0, by decide⟩ :=
    fun i => Fin.ext (by have := i.2; change i.1 < 1 at this; change i.1 = 0; omega)
  have hwf : paperG3ShortcutSubgraph.WellFormed := fun i => by
    rw [hpi0 i]
    exact ⟨by decide, by decide, w.reachable⟩
  refine ⟨hwf, fun i => pathCast (by rw [hpi0 i]; rfl) (by rw [hpi0 i]; rfl) ⟨w, hw_path⟩, ?_, ?_⟩
  · rw [AtomicNetworkCongestionGame.playerCost_eq]
    refine Finset.sum_eq_zero fun e he => ?_
    rw [AtomicNetworkCongestionGame.mem_pathEdges_iff, pathCast_edges] at he
    change (((paperG3ShortcutSubgraph.lookupLatency e).eval _) : ℝ) = 0
    have hl0 : ∀ a b : Fin paperG3ShortcutSubgraph.numVertices,
        ⟨a.1, b.1, EncodedLatency.const 0⟩ ∈ paperG3ShortcutSubgraph.edges →
        s(a.1, b.1) ≠ s(0, 6) →
        paperG3ShortcutSubgraph.lookupLatency s(a, b) = EncodedLatency.const 0 := by
      intro a b hmem hne06
      refine lookupLatency_eq_of_mem_of_unique paperG3ShortcutSubgraph
        ⟨a.1, b.1, EncodedLatency.const 0⟩ hmem a.2 b.2 fun ed' hmem' hsym => ?_
      simp only [paperG3ShortcutSubgraph, List.mem_cons, List.not_mem_nil, or_false] at hmem'
      rcases hmem' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hsym.symm hne06
      all_goals rfl
    change e ∈ [s(⟨0, by decide⟩, ⟨1, by decide⟩), s(⟨1, by decide⟩, ⟨2, by decide⟩),
      s(⟨2, by decide⟩, ⟨3, by decide⟩), s(⟨3, by decide⟩, ⟨4, by decide⟩),
      s(⟨4, by decide⟩, ⟨5, by decide⟩), s(⟨5, by decide⟩, ⟨6, by decide⟩)] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hl0 ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [paperG3ShortcutSubgraph]) (by decide)]; simp
    · rw [hl0 ⟨1, by decide⟩ ⟨2, by decide⟩ (by simp [paperG3ShortcutSubgraph]) (by decide)]; simp
    · rw [hl0 ⟨2, by decide⟩ ⟨3, by decide⟩ (by simp [paperG3ShortcutSubgraph]) (by decide)]; simp
    · rw [hl0 ⟨3, by decide⟩ ⟨4, by decide⟩ (by simp [paperG3ShortcutSubgraph]) (by decide)]; simp
    · rw [hl0 ⟨4, by decide⟩ ⟨5, by decide⟩ (by simp [paperG3ShortcutSubgraph]) (by decide)]; simp
    · rw [hl0 ⟨5, by decide⟩ ⟨6, by decide⟩ (by simp [paperG3ShortcutSubgraph]) (by decide)]; simp
  · change (((paperG3ShortcutSubgraph.lookupLatency
      s(⟨0, by decide⟩, ⟨6, by decide⟩)).eval 1) : ℝ) = 6
    have hl6 : paperG3ShortcutSubgraph.lookupLatency s(⟨0, by decide⟩, ⟨6, by decide⟩) =
        EncodedLatency.const 6 := by
      refine lookupLatency_eq_of_mem_of_unique paperG3ShortcutSubgraph
        ⟨0, 6, EncodedLatency.const 6⟩ (by simp [paperG3ShortcutSubgraph]) (by decide) (by decide)
        fun ed' hmem' hsym => ?_
      simp only [paperG3ShortcutSubgraph, List.mem_cons, List.not_mem_nil, or_false] at hmem'
      rcases hmem' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      all_goals simp at hsym
    rw [hl6, EncodedLatency.eval_const]; norm_num

end Papers.arxiv_1906_09865
