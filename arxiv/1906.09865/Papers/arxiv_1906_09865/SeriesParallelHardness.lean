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

public import Papers.arxiv_1906_09865.SeriesParallelEquiv
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime

/-!
# Section 4: NP-Hardness Refutation of Theorem 2 on Series-Parallel Networks

This module proves that the reduction `satToSPStateMINTB` from `SAT` to `SeriesParallelStateMINTB`
runs in polynomial time, establishing:

* `seriesParallelStateMINTB_npHard`: `SeriesParallelStateMINTB` is `NP`-hard on symmetric atomic
  network congestion games over simple two-terminal series-parallel graphs.
* `seriesParallelStateMINTB_in_P_implies_P_eq_NP`: any polynomial-time algorithm solving the
  decision problem of Theorem 2 (`main.tex:630-632`) implies `P = NP`.
* `spStateMINTB_nonvacuity`: unconditional concrete YES and NO witnesses from non-trivial formulas.

## Main results

* `Papers.arxiv_1906_09865.seriesParallelStateMINTB_npHard`
* `Papers.arxiv_1906_09865.seriesParallelStateMINTB_in_P_implies_P_eq_NP`
* `Papers.arxiv_1906_09865.spStateMINTB_nonvacuity`
-/

public section

namespace Papers.arxiv_1906_09865

open Cslib.Complexity Cslib.GameTheory Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Polynomial-Time Computability of `satToSPStateMINTB` -/

section PolyTimeSP

private theorem computableInPolyTime_constLatency {γ : Type} {encIn : γ ↪ List Bool}
    {cf : γ → ℕ} (hc : ComputableInPolyTime cf encIn encNat) :
    ComputableInPolyTime (fun a => EncodedLatency.const (cf a)) encIn encEncodedLatency :=
  computableInPolyTime_encodedLatency_mk hc (.const []) (.const 0)

private theorem computableInPolyTime_threshold {γ : Type} {encIn : γ ↪ List Bool}
    {cf capf Mf : γ → ℕ}
    (hc : ComputableInPolyTime cf encIn encNat)
    (hcap : ComputableInPolyTime capf encIn encUnary)
    (hM : ComputableInPolyTime Mf encIn encNat) :
    ComputableInPolyTime (fun a => EncodedLatency.threshold (cf a) (capf a) (Mf a))
      encIn encEncodedLatency := by
  have hsub : ComputableInPolyTime (fun a => Mf a - cf a) encIn encNat := by polytime
  have hrep : ComputableInPolyTime (fun a => List.replicate (capf a) 0)
      encIn (encList encNat) :=
    ComputableInPolyTime.replicate hcap (.const 0)
  have hdeltas : ComputableInPolyTime (fun a => List.replicate (capf a) 0 ++ [Mf a - cf a])
      encIn (encList encNat) :=
    ComputableInPolyTime.listAppend' hrep (ComputableInPolyTime.cons' hsub (.const []))
  exact computableInPolyTime_encodedLatency_mk hc hdeltas (.const 0)

private theorem computableInPolyTime_isTautClause :
    ComputableInPolyTime isTautClause (encList (encPair encNat encBool)) encBool := by
  have heq_fn : isTautClause =
      fun c => c.any fun l => c.any fun l' => l.1 == l'.1 && l.2 != l'.2 :=
    funext isTautClause_eq_any
  rw [heq_fn]
  refine ComputableInPolyTime.anyWithInput .id' ?_
  refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.fst _ _) ?_
  have hp12 : ComputableInPolyTime (fun q : (Clause ℕ × Literal ℕ) × Literal ℕ => q.1.2)
      (encPair (encPair (encList (encPair encNat encBool)) (encPair encNat encBool))
        (encPair encNat encBool)) (encPair encNat encBool) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hp2 : ComputableInPolyTime (fun q : (Clause ℕ × Literal ℕ) × Literal ℕ => q.2)
      (encPair (encPair (encList (encPair encNat encBool)) (encPair encNat encBool))
        (encPair encNat encBool)) (encPair encNat encBool) :=
    ComputableInPolyTime.snd _ _
  have hv1 := (ComputableInPolyTime.fst encNat encBool).comp hp12
  have hv2 := (ComputableInPolyTime.fst encNat encBool).comp hp2
  have hb1 := (ComputableInPolyTime.snd encNat encBool).comp hp12
  have hb2 := (ComputableInPolyTime.snd encNat encBool).comp hp2
  have heq := ComputableInPolyTime.beq hv1 hv2
  have hne := ComputableInPolyTime.bne hb1 hb2
  have hand : (fun q : (Clause ℕ × Literal ℕ) × Literal ℕ =>
      q.1.2.1 == q.2.1 && q.1.2.2 != q.2.2) =
      fun q => if q.1.2.1 == q.2.1 then q.1.2.2 != q.2.2 else false := by
    funext q; cases (q.1.2.1 == q.2.1) <;> rfl
  rw [hand]
  exact ComputableInPolyTime.ite' heq hne (.const false)

private theorem computableInPolyTime_stripTautologies :
    ComputableInPolyTime stripTautologies encCNF encCNF := by
  have heq_fn : stripTautologies = fun φ => φ.filter fun c => !isTautClause c :=
    funext stripTautologies_eq_filter
  rw [heq_fn]
  refine ComputableInPolyTime.filterWithInput .id' ?_
  have h2 : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => isTautClause p.2)
      (encPair encCNF (encList (encPair encNat encBool))) encBool :=
    computableInPolyTime_isTautClause.comp (ComputableInPolyTime.snd _ _)
  polytime

private theorem computableInPolyTime_clauseHasPos {γ : Type} {encIn : γ ↪ List Bool}
    {cf : γ → Clause ℕ} {vf : γ → ℕ}
    (hc : ComputableInPolyTime cf encIn (encList (encPair encNat encBool)))
    (hv : ComputableInPolyTime vf encIn encNat) :
    ComputableInPolyTime (fun a => clauseHasPos (cf a) (vf a)) encIn encBool := by
  simp_rw [clauseHasPos_eq_any]
  refine ComputableInPolyTime.anyWithInput hc ?_
  have hv' := hv.comp (ComputableInPolyTime.fst encIn (encPair encNat encBool))
  polytime

private theorem computableInPolyTime_clauseHasNeg {γ : Type} {encIn : γ ↪ List Bool}
    {cf : γ → Clause ℕ} {vf : γ → ℕ}
    (hc : ComputableInPolyTime cf encIn (encList (encPair encNat encBool)))
    (hv : ComputableInPolyTime vf encIn encNat) :
    ComputableInPolyTime (fun a => clauseHasNeg (cf a) (vf a)) encIn encBool := by
  simp_rw [clauseHasNeg_eq_any]
  refine ComputableInPolyTime.anyWithInput hc ?_
  have hv' := hv.comp (ComputableInPolyTime.fst encIn (encPair encNat encBool))
  polytime

private theorem computableInPolyTime_clauseEffLen {γ : Type} {encIn : γ ↪ List Bool}
    {varsf : γ → List ℕ} {cf : γ → Clause ℕ}
    (hvars : ComputableInPolyTime varsf encIn (encList encNat))
    (hc : ComputableInPolyTime cf encIn (encList (encPair encNat encBool))) :
    ComputableInPolyTime (fun a => clauseEffLen (varsf a) (cf a)) encIn encNat := by
  have hfilt : ComputableInPolyTime (fun a =>
      (varsf a).filter fun v => clauseHasPos (cf a) v || clauseHasNeg (cf a) v)
      encIn (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hvars ?_
    have hc' := hc.comp (ComputableInPolyTime.fst encIn encNat)
    have hv' : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair encIn encNat) encNat :=
      ComputableInPolyTime.snd _ _
    have hp := computableInPolyTime_clauseHasPos hc' hv'
    have hn := computableInPolyTime_clauseHasNeg hc' hv'
    polytime
  have hlenU : ComputableInPolyTime (fun a => clauseEffLen (varsf a) (cf a)) encIn encUnary := by
    simp_rw [clauseEffLen_eq_length_filter]; fun_prop
  exact ComputableInPolyTime.unary_to_binary.comp hlenU

private theorem computableInPolyTime_pred_unary {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ℕ} (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun a => f a - 1) encIn encUnary := by
  have heq : (fun a => f a - 1) = fun a => ((List.range (f a)).tail).length := by
    funext a; simp
  rw [heq]
  have hrange := ComputableInPolyTime.range.comp hf
  have htail : ComputableInPolyTime (fun a => (List.range (f a)).tail) encIn
      (encList encUnary) := by
    fun_prop
  fun_prop

private theorem computableInPolyTime_spNUnary :
    ComputableInPolyTime (fun ψ : CNF ℕ => ψ.distinctVars.length) encCNF encUnary := by
  have hvars : ComputableInPolyTime (fun ψ : CNF ℕ => ψ.distinctVars) encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars
  fun_prop

private theorem computableInPolyTime_spMUnary :
    ComputableInPolyTime (fun ψ : CNF ℕ => ψ.length) encCNF encUnary := by
  fun_prop

private theorem computableInPolyTime_spBigM_cnf :
    ComputableInPolyTime (fun ψ : CNF ℕ => spBigM ψ.distinctVars.length) encCNF encNat := by
  have hnb := ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_spNUnary
  polytime

private theorem computableInPolyTime_spDEdges :
    ComputableInPolyTime (fun ψ : CNF ℕ => spDEdges ψ.distinctVars ψ)
      encCNF (encList encEncodedEdge) := by
  have hnu := computableInPolyTime_spNUnary
  have hmu := computableInPolyTime_spMUnary
  have hnb := ComputableInPolyTime.unary_to_binary.comp hnu
  have hmb := ComputableInPolyTime.unary_to_binary.comp hmu
  have hM := computableInPolyTime_spBigM_cnf
  have hfirst : ComputableInPolyTime (fun ψ : CNF ℕ =>
      [ (⟨spVS, spVD 0, EncodedLatency.threshold 0 ψ.distinctVars.length
            (spBigM ψ.distinctVars.length)⟩ : EncodedEdge),
        ⟨spVD 0, spVU ψ.length 0, EncodedLatency.const 0⟩ ])
      encCNF (encList encEncodedEdge) :=
    ComputableInPolyTime.cons'
      (computableInPolyTime_encodedEdge_mk (.const spVS) (.const (spVD 0))
        (computableInPolyTime_threshold (.const 0) hnu hM))
      (ComputableInPolyTime.cons'
        (computableInPolyTime_encodedEdge_mk (.const (spVD 0)) (by polytime)
          (computableInPolyTime_constLatency (.const 0)))
        (.const []))
  have hrest : ComputableInPolyTime (fun ψ : CNF ℕ =>
      (List.range ψ.length).flatMap fun j =>
        let c := ψ.getD j []
        let baseCost := ψ.distinctVars.length + 1 - clauseEffLen ψ.distinctVars c
        [ (⟨spVS, spVD (j + 1),
              EncodedLatency.threshold baseCost 1 (spBigM ψ.distinctVars.length)⟩ : EncodedEdge),
          ⟨spVD (j + 1), spVU ψ.length 0, EncodedLatency.const 0⟩ ])
      encCNF (encList encEncodedEdge) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hmu) ?_
    have hfst : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1)
        (encPair encCNF encUnary) encCNF := ComputableInPolyTime.fst _ _
    have hvars' := SAT.computableInPolyTime_distinctVars.comp hfst
    have hnb' := hnb.comp hfst
    have hmb' := hmb.comp hfst
    have hM' := hM.comp hfst
    have hjb : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2)
        (encPair encCNF encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have hcj : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.getD p.2 [])
        (encPair encCNF encUnary) (encList (encPair encNat encBool)) :=
      ComputableInPolyTime.listGetDWithInput hfst (ComputableInPolyTime.snd _ _) []
    have heff := computableInPolyTime_clauseEffLen hvars' hcj
    have hbase : ComputableInPolyTime (fun p : CNF ℕ × ℕ =>
        p.1.distinctVars.length + 1 - clauseEffLen p.1.distinctVars (p.1.getD p.2 []))
        (encPair encCNF encUnary) encNat := by polytime
    exact ComputableInPolyTime.cons'
      (computableInPolyTime_encodedEdge_mk (.const spVS) (by polytime)
        (computableInPolyTime_threshold hbase (.const 1) hM'))
      (ComputableInPolyTime.cons'
        (computableInPolyTime_encodedEdge_mk (by polytime) (by polytime)
          (computableInPolyTime_constLatency (.const 0)))
        (.const []))
  simp_rw [spDEdges_eq_append]
  exact ComputableInPolyTime.listAppend' hfirst hrest

private theorem computableInPolyTime_spBlockEdges_all :
    ComputableInPolyTime (fun ψ : CNF ℕ =>
      (List.range ψ.distinctVars.length).flatMap (spBlockEdges ψ.distinctVars ψ))
      encCNF (encList encEncodedEdge) := by
  have hnu := computableInPolyTime_spNUnary
  have hmb := ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_spMUnary
  have hM := computableInPolyTime_spBigM_cnf
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hnu) ?_
  have hfst : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1)
      (encPair encCNF encUnary) encCNF := ComputableInPolyTime.fst _ _
  have hvars' := SAT.computableInPolyTime_distinctVars.comp hfst
  have hnu' := hnu.comp hfst
  have hmb' := hmb.comp hfst
  have hM' := hM.comp hfst
  have hib : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2)
      (encPair encCNF encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
  have hvi : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.distinctVars.getD p.2 0)
      (encPair encCNF encUnary) encNat :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0 hvars' hib
  have hpred := computableInPolyTime_pred_unary hnu'
  have hfiltA : ComputableInPolyTime (fun p : CNF ℕ × ℕ =>
      p.1.filter fun c => !clauseHasNeg c (p.1.distinctVars.getD p.2 0))
      (encPair encCNF encUnary) encCNF := by
    refine ComputableInPolyTime.filterWithInput hfst ?_
    have hvi2 := hvi.comp (ComputableInPolyTime.fst _ (encList (encPair encNat encBool)))
    have hneg := computableInPolyTime_clauseHasNeg (ComputableInPolyTime.snd _ _) hvi2
    polytime
  have hfiltB : ComputableInPolyTime (fun p : CNF ℕ × ℕ =>
      p.1.filter fun c => !clauseHasPos c (p.1.distinctVars.getD p.2 0))
      (encPair encCNF encUnary) encCNF := by
    refine ComputableInPolyTime.filterWithInput hfst ?_
    have hvi2 := hvi.comp (ComputableInPolyTime.fst _ (encList (encPair encNat encBool)))
    have hpos := computableInPolyTime_clauseHasPos (ComputableInPolyTime.snd _ _) hvi2
    polytime
  have hcapA : ComputableInPolyTime (fun p : CNF ℕ × ℕ =>
      spCapAlpha p.1.distinctVars.length p.1 (p.1.distinctVars.getD p.2 0))
      (encPair encCNF encUnary) encUnary := by
    simp_rw [spCapAlpha_eq_add_length]
    have hlenA : ComputableInPolyTime (fun p : CNF ℕ × ℕ =>
        (p.1.filter fun c => !clauseHasNeg c (p.1.distinctVars.getD p.2 0)).length)
        (encPair encCNF encUnary) encUnary := by fun_prop
    exact ComputableInPolyTime.unary_add' hpred hlenA
  have hcapB : ComputableInPolyTime (fun p : CNF ℕ × ℕ =>
      spCapBeta p.1.distinctVars.length p.1 (p.1.distinctVars.getD p.2 0))
      (encPair encCNF encUnary) encUnary := by
    simp_rw [spCapBeta_eq_add_length]
    have hlenB : ComputableInPolyTime (fun p : CNF ℕ × ℕ =>
        (p.1.filter fun c => !clauseHasPos c (p.1.distinctVars.getD p.2 0)).length)
        (encPair encCNF encUnary) encUnary := by fun_prop
    exact ComputableInPolyTime.unary_add' hpred hlenB
  have hu : ComputableInPolyTime (fun p : CNF ℕ × ℕ => spVU p.1.length p.2)
      (encPair encCNF encUnary) encNat := by polytime
  have hu1 : ComputableInPolyTime (fun p : CNF ℕ × ℕ => spVU p.1.length (p.2 + 1))
      (encPair encCNF encUnary) encNat := by polytime
  have hw : ComputableInPolyTime (fun p : CNF ℕ × ℕ => spVW p.1.length p.2)
      (encPair encCNF encUnary) encNat := by polytime
  have hal : ComputableInPolyTime (fun p : CNF ℕ × ℕ => spVAlpha p.1.length p.2)
      (encPair encCNF encUnary) encNat := by polytime
  have hbe : ComputableInPolyTime (fun p : CNF ℕ × ℕ => spVBeta p.1.length p.2)
      (encPair encCNF encUnary) encNat := by polytime
  have hga : ComputableInPolyTime (fun p : CNF ℕ × ℕ => spVGamma p.1.length p.2)
      (encPair encCNF encUnary) encNat := by polytime
  simp_rw [spBlockEdges_eq_list]
  exact
    ComputableInPolyTime.cons'
      (computableInPolyTime_encodedEdge_mk hu hw (computableInPolyTime_constLatency (.const 0)))
    (ComputableInPolyTime.cons'
      (computableInPolyTime_encodedEdge_mk hu hal
        (computableInPolyTime_threshold (.const 0) hcapA hM'))
    (ComputableInPolyTime.cons'
      (computableInPolyTime_encodedEdge_mk hal hw (computableInPolyTime_constLatency (.const 0)))
    (ComputableInPolyTime.cons'
      (computableInPolyTime_encodedEdge_mk hw hu1 (computableInPolyTime_constLatency (.const 0)))
    (ComputableInPolyTime.cons'
      (computableInPolyTime_encodedEdge_mk hw hbe
        (computableInPolyTime_threshold (.const 0) hcapB hM'))
    (ComputableInPolyTime.cons'
      (computableInPolyTime_encodedEdge_mk hbe hu1 (computableInPolyTime_constLatency (.const 0)))
    (ComputableInPolyTime.cons'
      (computableInPolyTime_encodedEdge_mk hu hga (computableInPolyTime_constLatency (.const 1)))
    (ComputableInPolyTime.cons'
      (computableInPolyTime_encodedEdge_mk hga hu1 (computableInPolyTime_constLatency (.const 0)))
      (.const []))))))))

private theorem computableInPolyTime_satSPGame :
    ComputableInPolyTime (fun ψ : CNF ℕ => satSPGame ψ.distinctVars ψ)
      encCNF encEncodedNetworkGame := by
  have hnu := computableInPolyTime_spNUnary
  have hmu := computableInPolyTime_spMUnary
  have hnb := ComputableInPolyTime.unary_to_binary.comp hnu
  have hmb := ComputableInPolyTime.unary_to_binary.comp hmu
  have hnv : ComputableInPolyTime (fun ψ : CNF ℕ => spNumVertices ψ.length ψ.distinctVars.length)
      encCNF encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hmu (.const 4))
      (ComputableInPolyTime.unary_mul' (.const 5) hnu)
  have hZ : ComputableInPolyTime (fun ψ : CNF ℕ =>
      [ (⟨spVS, spVZ ψ.length ψ.distinctVars.length,
            EncodedLatency.const ψ.distinctVars.length⟩ : EncodedEdge),
        ⟨spVZ ψ.length ψ.distinctVars.length, spVT ψ.length ψ.distinctVars.length,
          EncodedLatency.const 0⟩ ])
      encCNF (encList encEncodedEdge) :=
    ComputableInPolyTime.cons'
      (computableInPolyTime_encodedEdge_mk (.const spVS) (by polytime)
        (computableInPolyTime_constLatency hnb))
      (ComputableInPolyTime.cons'
        (computableInPolyTime_encodedEdge_mk (by polytime) (by polytime)
          (computableInPolyTime_constLatency (.const 0)))
        (.const []))
  have hedges : ComputableInPolyTime (fun ψ : CNF ℕ => (satSPGame ψ.distinctVars ψ).edges)
      encCNF (encList encEncodedEdge) :=
    ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hZ computableInPolyTime_spDEdges)
      computableInPolyTime_spBlockEdges_all
  have hplayers : ComputableInPolyTime (fun ψ : CNF ℕ => (satSPGame ψ.distinctVars ψ).players)
      encCNF (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.replicate (ComputableInPolyTime.unary_add' hnu hmu)
      ((ComputableInPolyTime.const (encIn := encCNF) spVS).prod (by polytime))
  exact computableInPolyTime_encodedNetworkGame_mk hnv hedges hplayers

private theorem computableInPolyTime_satSPStatePaths :
    ComputableInPolyTime (fun ψ : CNF ℕ => satSPStatePaths ψ.distinctVars ψ)
      encCNF (encList (encList encNat)) := by
  have hnu := computableInPolyTime_spNUnary
  have hmu := computableInPolyTime_spMUnary
  have hmb := ComputableInPolyTime.unary_to_binary.comp hmu
  have hW : ComputableInPolyTime (fun ψ : CNF ℕ =>
      (List.range ψ.distinctVars.length).map fun k =>
        [spVS, spVD 0, spVU ψ.length 0] ++
          (List.range ψ.distinctVars.length).flatMap (spWitnessBlockPath ψ.length k))
      encCNF (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hnu) ?_
    have hfst : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1)
        (encPair encCNF encUnary) encCNF := ComputableInPolyTime.fst _ _
    have hmb' := hmb.comp hfst
    have hpref : ComputableInPolyTime (fun p : CNF ℕ × ℕ => [spVS, spVD 0, spVU p.1.length 0])
        (encPair encCNF encUnary) (encList encNat) :=
      ComputableInPolyTime.cons' (.const spVS)
        (ComputableInPolyTime.cons' (.const (spVD 0))
          (ComputableInPolyTime.cons' (by polytime) (.const [])))
    have htail : ComputableInPolyTime (fun p : CNF ℕ × ℕ =>
        (List.range p.1.distinctVars.length).flatMap (spWitnessBlockPath p.1.length p.2))
        (encPair encCNF encUnary) (encList encNat) := by
      refine ComputableInPolyTime.flatMapWithInput
        (ComputableInPolyTime.range.comp (hnu.comp hfst)) ?_
      have hfst2 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => q.1.1)
          (encPair (encPair encCNF encUnary) encUnary) encCNF :=
        hfst.comp (ComputableInPolyTime.fst _ _)
      have hmb2 := hmb.comp hfst2
      have hkb : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => q.1.2)
          (encPair (encPair encCNF encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hib : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => q.2)
          (encPair (encPair encCNF encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
      have heqB : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => decide (q.2 = q.1.2))
          (encPair (encPair encCNF encUnary) encUnary) encBool := by polytime
      have hbr1 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ =>
          [spVGamma q.1.1.length q.2, spVU q.1.1.length (q.2 + 1)])
          (encPair (encPair encCNF encUnary) encUnary) (encList encNat) :=
        ComputableInPolyTime.cons' (by polytime)
          (ComputableInPolyTime.cons' (by polytime) (.const []))
      have hbr2 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ =>
          [spVAlpha q.1.1.length q.2, spVW q.1.1.length q.2,
           spVBeta q.1.1.length q.2, spVU q.1.1.length (q.2 + 1)])
          (encPair (encPair encCNF encUnary) encUnary) (encList encNat) :=
        ComputableInPolyTime.cons' (by polytime)
          (ComputableInPolyTime.cons' (by polytime)
            (ComputableInPolyTime.cons' (by polytime)
              (ComputableInPolyTime.cons' (by polytime) (.const []))))
      have hite := ComputableInPolyTime.ite' heqB hbr1 hbr2
      convert hite using 1
      funext q; rw [spWitnessBlockPath_eq_ite]; simp
    exact ComputableInPolyTime.listAppend' hpref htail
  have hC : ComputableInPolyTime (fun ψ : CNF ℕ =>
      (List.range ψ.length).map fun j =>
        [spVS, spVD (j + 1), spVU ψ.length 0] ++
          (List.range ψ.distinctVars.length).flatMap
            (spClauseBlockPath ψ.distinctVars ψ.length (ψ.getD j [])))
      encCNF (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hmu) ?_
    have hfst : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1)
        (encPair encCNF encUnary) encCNF := ComputableInPolyTime.fst _ _
    have hmb' := hmb.comp hfst
    have hjb : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.2)
        (encPair encCNF encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have hpref : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ => [spVS, spVD (p.2 + 1), spVU p.1.length 0])
        (encPair encCNF encUnary) (encList encNat) :=
      ComputableInPolyTime.cons' (.const spVS)
        (ComputableInPolyTime.cons' (by polytime)
          (ComputableInPolyTime.cons' (by polytime) (.const [])))
    have htail : ComputableInPolyTime (fun p : CNF ℕ × ℕ =>
        (List.range p.1.distinctVars.length).flatMap
          (spClauseBlockPath p.1.distinctVars p.1.length (p.1.getD p.2 [])))
        (encPair encCNF encUnary) (encList encNat) := by
      refine ComputableInPolyTime.flatMapWithInput
        (ComputableInPolyTime.range.comp (hnu.comp hfst)) ?_
      have hfst2 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => q.1.1)
          (encPair (encPair encCNF encUnary) encUnary) encCNF :=
        hfst.comp (ComputableInPolyTime.fst _ _)
      have hmb2 := hmb.comp hfst2
      have hvars2 := SAT.computableInPolyTime_distinctVars.comp hfst2
      have hib2 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => q.2)
          (encPair (encPair encCNF encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
      have hcj : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => q.1.1.getD q.1.2 [])
          (encPair (encPair encCNF encUnary) encUnary) (encList (encPair encNat encBool)) :=
        ComputableInPolyTime.listGetDWithInput hfst2
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) []
      have hvi : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ =>
          q.1.1.distinctVars.getD q.2 0)
          (encPair (encPair encCNF encUnary) encUnary) encNat :=
        ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat)
          0 hvars2 hib2
      have hneg := computableInPolyTime_clauseHasNeg hcj hvi
      have hpos := computableInPolyTime_clauseHasPos hcj hvi
      have hsegA : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ =>
          if clauseHasNeg (q.1.1.getD q.1.2 []) (q.1.1.distinctVars.getD q.2 0) then
            [spVW q.1.1.length q.2]
          else [spVAlpha q.1.1.length q.2, spVW q.1.1.length q.2])
          (encPair (encPair encCNF encUnary) encUnary) (encList encNat) :=
        ComputableInPolyTime.ite' hneg
          (ComputableInPolyTime.cons' (by polytime) (.const []))
          (ComputableInPolyTime.cons' (by polytime)
            (ComputableInPolyTime.cons' (by polytime) (.const [])))
      have hsegB : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ =>
          if clauseHasPos (q.1.1.getD q.1.2 []) (q.1.1.distinctVars.getD q.2 0) then
            [spVU q.1.1.length (q.2 + 1)]
          else [spVBeta q.1.1.length q.2, spVU q.1.1.length (q.2 + 1)])
          (encPair (encPair encCNF encUnary) encUnary) (encList encNat) :=
        ComputableInPolyTime.ite' hpos
          (ComputableInPolyTime.cons' (by polytime) (.const []))
          (ComputableInPolyTime.cons' (by polytime)
            (ComputableInPolyTime.cons' (by polytime) (.const [])))
      simp_rw [spClauseBlockPath_eq_append]
      exact ComputableInPolyTime.listAppend' hsegA hsegB
    exact ComputableInPolyTime.listAppend' hpref htail
  simp_rw [satSPStatePaths_eq_append]
  exact ComputableInPolyTime.listAppend' hW hC

private theorem computableInPolyTime_satToSPStateMINTB :
    ComputableInPolyTime satToSPStateMINTB encCNF encSPStateMINTB := by
  have hmain : ComputableInPolyTime (fun ψ : CNF ℕ =>
      if ψ.any List.isEmpty then spNoInstance
      else if ψ.isEmpty then spYesInstance
      else
        { game := satSPGame ψ.distinctVars ψ
          source := spVS
          sink := spVT ψ.length ψ.distinctVars.length
          statePaths := satSPStatePaths ψ.distinctVars ψ
          budget := ψ.distinctVars.length : SeriesParallelStateMINTBInstance })
      encCNF encSPStateMINTB := by
    have hemp : ComputableInPolyTime (fun ψ : CNF ℕ => ψ.any List.isEmpty) encCNF encBool := by
      refine ComputableInPolyTime.anyWithInput .id' ?_
      have hlen : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2.length)
          (encPair encCNF (encList (encPair encNat encBool))) encUnary := by fun_prop
      have hlenb := ComputableInPolyTime.unary_to_binary.comp hlen
      have heq : (fun p : CNF ℕ × Clause ℕ => p.2.isEmpty) = fun p => decide (p.2.length = 0) := by
        funext p; cases p.2 <;> rfl
      rw [heq]; polytime
    have hnil : ComputableInPolyTime (fun ψ : CNF ℕ => ψ.isEmpty) encCNF encBool := by
      have hlen : ComputableInPolyTime (fun ψ : CNF ℕ => ψ.length) encCNF encUnary := by fun_prop
      have hlenb := ComputableInPolyTime.unary_to_binary.comp hlen
      have heq : (fun ψ : CNF ℕ => ψ.isEmpty) = fun ψ => decide (ψ.length = 0) := by
        funext ψ; cases ψ <;> rfl
      rw [heq]; polytime
    have hvars := SAT.computableInPolyTime_distinctVars
    have hnu : ComputableInPolyTime (fun ψ : CNF ℕ => ψ.distinctVars.length) encCNF encUnary := by
      fun_prop
    have hmu : ComputableInPolyTime (fun ψ : CNF ℕ => ψ.length) encCNF encUnary := by fun_prop
    have hnb := ComputableInPolyTime.unary_to_binary.comp hnu
    have hmb := ComputableInPolyTime.unary_to_binary.comp hmu
    have hgen : ComputableInPolyTime (fun ψ : CNF ℕ =>
        ({ game := satSPGame ψ.distinctVars ψ
           source := spVS
           sink := spVT ψ.length ψ.distinctVars.length
           statePaths := satSPStatePaths ψ.distinctVars ψ
           budget := ψ.distinctVars.length } : SeriesParallelStateMINTBInstance))
        encCNF encSPStateMINTB :=
      computableInPolyTime_spStateMINTB_mk computableInPolyTime_satSPGame (.const spVS)
        (by polytime) computableInPolyTime_satSPStatePaths hnb
    exact ComputableInPolyTime.ite' hemp (.const spNoInstance)
      (ComputableInPolyTime.ite' hnil (.const spYesInstance) hgen)
  exact hmain.comp computableInPolyTime_stripTautologies

end PolyTimeSP

/-! ### Main Disproof Theorems for Section 4 / Theorem 2 (`main.tex:630-632`) -/

/-- **Irreparable Case-2 Disproof of Theorem 2 (`main.tex:630-632`)**:
Deciding whether a given state `S` in a symmetric atomic network congestion game on a simple
two-terminal series-parallel graph can be implemented as a pure Nash equilibrium with at most
`k` tollbooths (`SeriesParallelStateMINTB`) is `NP`-hard. -/
theorem seriesParallelStateMINTB_npHard :
    NPHard encSPStateMINTB SeriesParallelStateMINTB :=
  CookLevin.SAT_npHard.trans
    ⟨satToSPStateMINTB, computableInPolyTime_satToSPStateMINTB,
      fun φ => (satToSPStateMINTB_mem_iff φ).symm⟩

/-- **Complexity-Theoretic Consequence (Refutation of Theorem 2, `main.tex:630-632`)**:
If `SeriesParallelStateMINTB` admits a polynomial-time decision algorithm (as claimed by Theorem 2
of `arXiv:1906.09865`), then `P = NP` across every instance encoding. -/
theorem seriesParallelStateMINTB_in_P_implies_P_eq_NP :
    SeriesParallelStateMINTB ∈ P encSPStateMINTB →
      ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc :=
  fun hP _ enc =>
    P_subset_NP.antisymm fun A hA => (seriesParallelStateMINTB_npHard enc A hA).mem_P hP

/-- Joint non-vacuity witnesses for `SeriesParallelStateMINTB` on non-trivial general SAT and
UNSAT instances produced by `satToSPStateMINTB`. -/
theorem spStateMINTB_nonvacuity :
    satToSPStateMINTB [[(0, true), (1, false)], [(0, false), (1, true)]] ∈
      SeriesParallelStateMINTB ∧
    satToSPStateMINTB [[(0, true)], [(0, false)]] ∉ SeriesParallelStateMINTB := by
  constructor
  · rw [satToSPStateMINTB_mem_iff, mem_SAT]
    exact ⟨fun _ => true, by decide⟩
  · rw [satToSPStateMINTB_mem_iff, mem_SAT]
    rintro ⟨σ, hσ⟩
    have h := hσ
    simp [CNF.eval, Clause.eval, Literal.eval] at h

end Papers.arxiv_1906_09865
