module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Gauwin, Anca Muscholl, Michael
   Raskin, "Minimization of visibly pushdown automata is NP-complete", arXiv:1907.09563,
   https://arxiv.org/abs/1907.09563, DOI: https://doi.org/10.23638/LMCS-16(1:14)2020. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import Papers.arxiv_1907_09563.VPAEquivalence
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Complexity of DVPA Equivalence and `MinVPA ∈ NP`

Certifies polynomial-time computability of `dvpaEquivBool` (Alur–Madhusudan 2004) and proves
`MinVPA ∈ Cslib.Complexity.NP encMinVPA` unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1907_09563

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 4: Polynomial-time computability of `dvpaEquivBool` and `MinVPA ∈ NP` -/

private theorem computableInPolyTime_compAcc :
    ComputableInPolyTime (fun p : FinDVPA × ℕ => compAcc p.1 p.2)
      (encPair FinDVPA.encFinDVPA encUnary) encBool := by
  have hC := fst FinDVPA.encFinDVPA encUnary
  have hs := snd FinDVPA.encFinDVPA encUnary
  have hns := FinDVPA.computableInPolyTime_numStates hC
  have hacc := FinDVPA.computableInPolyTime_accept hC
  have hsB : ComputableInPolyTime (fun p : FinDVPA × ℕ => p.2)
      (encPair FinDVPA.encFinDVPA encUnary) encNat := unary_to_binary.comp hs
  have hnsB : ComputableInPolyTime (fun p : FinDVPA × ℕ => p.1.numStates)
      (encPair FinDVPA.encFinDVPA encUnary) encNat := unary_to_binary.comp hns
  have hany : ComputableInPolyTime
      (fun p : FinDVPA × ℕ => p.1.accept.any fun q => decide (q = p.2))
      (encPair FinDVPA.encFinDVPA encUnary) encBool :=
    anyWithInput hacc (decide_eq' (snd (encPair FinDVPA.encFinDVPA encUnary) encNat)
      (hsB.comp (fst (encPair FinDVPA.encFinDVPA encUnary) encNat)))
  have hres := bool_and' (binary_lt' hsB hnsB) hany
  exact hres

private theorem computableInPolyTime_compIntEq :
    ComputableInPolyTime (fun p : ((FinDVPA × ℕ) × ℕ) × ℕ => compIntEq p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair FinDVPA.encFinDVPA encUnary) encUnary) encUnary) encBool := by
  let E := encPair (encPair (encPair FinDVPA.encFinDVPA encUnary) encUnary) encUnary
  have hC : ComputableInPolyTime (fun p : ((FinDVPA × ℕ) × ℕ) × ℕ => p.1.1.1)
      E FinDVPA.encFinDVPA := (fst _ _).fst'.fst'
  have hs : ComputableInPolyTime (fun p : ((FinDVPA × ℕ) × ℕ) × ℕ => p.1.1.2) E encUnary :=
    (fst _ _).fst'.snd'
  have ha : ComputableInPolyTime (fun p : ((FinDVPA × ℕ) × ℕ) × ℕ => p.1.2) E encUnary :=
    (fst _ _).snd'
  have hs' : ComputableInPolyTime (fun p : ((FinDVPA × ℕ) × ℕ) × ℕ => p.2) E encUnary := snd _ _
  have hns := FinDVPA.computableInPolyTime_numStates hC
  have hit := FinDVPA.computableInPolyTime_intTrans hC
  have hsB := unary_to_binary.comp hs
  have haB := unary_to_binary.comp ha
  have hs'B := unary_to_binary.comp hs'
  have hnsB := unary_to_binary.comp hns
  have hany3 : ComputableInPolyTime (fun p : ((FinDVPA × ℕ) × ℕ) × ℕ =>
      p.1.1.1.intTrans.any fun t =>
        decide (t.1 = p.1.1.2) && decide (t.2.1 = p.1.2) && decide (t.2.2 = p.2)) E encBool := by
    refine anyWithInput hit ?_
    have hp := fst E FinDVPA.encNat3'
    have ht := snd E FinDVPA.encNat3'
    exact bool_and' (bool_and' (decide_eq' ht.fst' (hsB.comp hp))
      (decide_eq' ht.snd'.fst' (haB.comp hp))) (decide_eq' ht.snd'.snd' (hs'B.comp hp))
  have hany2 : ComputableInPolyTime (fun p : ((FinDVPA × ℕ) × ℕ) × ℕ =>
      p.1.1.1.intTrans.any fun t => decide (t.1 = p.1.1.2) && decide (t.2.1 = p.1.2))
      E encBool := by
    refine anyWithInput hit ?_
    have hp := fst E FinDVPA.encNat3'
    have ht := snd E FinDVPA.encNat3'
    exact bool_and' (decide_eq' ht.fst' (hsB.comp hp)) (decide_eq' ht.snd'.fst' (haB.comp hp))
  have hres := ite_decide (binary_lt' hsB hnsB)
    (ite_decide (binary_lt' hs'B hnsB) hany3
      (bool_and' (decide_eq' hs'B hnsB) (bool_not.comp hany2)))
    (bool_and' (decide_eq' hsB hnsB) (decide_eq' hs'B hnsB))
  exact hres

private theorem computableInPolyTime_compCallEq :
    ComputableInPolyTime (fun p : ((FinDVPA × ℕ) × ℕ) × ℕ => compCallEq p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair FinDVPA.encFinDVPA encUnary) encUnary) encUnary) encBool := by
  let E := encPair (encPair (encPair FinDVPA.encFinDVPA encUnary) encUnary) encUnary
  have hC : ComputableInPolyTime (fun p : ((FinDVPA × ℕ) × ℕ) × ℕ => p.1.1.1)
      E FinDVPA.encFinDVPA := (fst _ _).fst'.fst'
  have hp : ComputableInPolyTime (fun p : ((FinDVPA × ℕ) × ℕ) × ℕ => p.1.1.2) E encUnary :=
    (fst _ _).fst'.snd'
  have hc : ComputableInPolyTime (fun p : ((FinDVPA × ℕ) × ℕ) × ℕ => p.1.2) E encUnary :=
    (fst _ _).snd'
  have hp' : ComputableInPolyTime (fun p : ((FinDVPA × ℕ) × ℕ) × ℕ => p.2) E encUnary := snd _ _
  have hns := FinDVPA.computableInPolyTime_numStates hC
  have hct := FinDVPA.computableInPolyTime_callTrans hC
  have hpB := unary_to_binary.comp hp
  have hcB := unary_to_binary.comp hc
  have hp'B := unary_to_binary.comp hp'
  have hnsB := unary_to_binary.comp hns
  have hany3 : ComputableInPolyTime (fun p : ((FinDVPA × ℕ) × ℕ) × ℕ =>
      p.1.1.1.callTrans.any fun t =>
        decide (t.1 = p.1.1.2) && decide (t.2.1 = p.1.2) && decide (t.2.2.1 = p.2)) E encBool := by
    refine anyWithInput hct ?_
    have hpar := fst E FinDVPA.encNat4
    have ht := snd E FinDVPA.encNat4
    exact bool_and' (bool_and' (decide_eq' ht.fst' (hpB.comp hpar))
      (decide_eq' ht.snd'.fst' (hcB.comp hpar))) (decide_eq' ht.snd'.snd'.fst' (hp'B.comp hpar))
  have hany2 : ComputableInPolyTime (fun p : ((FinDVPA × ℕ) × ℕ) × ℕ =>
      p.1.1.1.callTrans.any fun t => decide (t.1 = p.1.1.2) && decide (t.2.1 = p.1.2))
      E encBool := by
    refine anyWithInput hct ?_
    have hpar := fst E FinDVPA.encNat4
    have ht := snd E FinDVPA.encNat4
    exact bool_and' (decide_eq' ht.fst' (hpB.comp hpar)) (decide_eq' ht.snd'.fst' (hcB.comp hpar))
  have hres := ite_decide (binary_lt' hpB hnsB)
    (ite_decide (binary_lt' hp'B hnsB) hany3
      (bool_and' (decide_eq' hp'B hnsB) (bool_not.comp hany2)))
    (bool_and' (decide_eq' hpB hnsB) (decide_eq' hp'B hnsB))
  exact hres

private theorem computableInPolyTime_compCallRetEq :
    ComputableInPolyTime
      (fun x : FinDVPA × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
        compCallRetEq x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
      (encPair FinDVPA.encFinDVPA (encPair encUnary (encPair encUnary (encPair encUnary
        (encPair encUnary (encPair encUnary encUnary)))))) encBool := by
  let E := encPair FinDVPA.encFinDVPA (encPair encUnary (encPair encUnary (encPair encUnary
    (encPair encUnary (encPair encUnary encUnary)))))
  have hC : ComputableInPolyTime (fun x : FinDVPA × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.1)
      E FinDVPA.encFinDVPA := fst _ _
  have hp : ComputableInPolyTime (fun x : FinDVPA × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1) E encUnary :=
    (snd _ _).fst'
  have hc : ComputableInPolyTime (fun x : FinDVPA × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1) E encUnary :=
    (snd _ _).snd'.fst'
  have hp' : ComputableInPolyTime (fun x : FinDVPA × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1)
      E encUnary := (snd _ _).snd'.snd'.fst'
  have hq' : ComputableInPolyTime (fun x : FinDVPA × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2.1)
      E encUnary := (snd _ _).snd'.snd'.snd'.fst'
  have hr : ComputableInPolyTime (fun x : FinDVPA × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2.2.1)
      E encUnary := (snd _ _).snd'.snd'.snd'.snd'.fst'
  have hq : ComputableInPolyTime (fun x : FinDVPA × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2.2.2)
      E encUnary := (snd _ _).snd'.snd'.snd'.snd'.snd'
  have hns := FinDVPA.computableInPolyTime_numStates hC
  have hct := FinDVPA.computableInPolyTime_callTrans hC
  have hrt := FinDVPA.computableInPolyTime_retTrans hC
  have hpB := unary_to_binary.comp hp
  have hcB := unary_to_binary.comp hc
  have hp'B := unary_to_binary.comp hp'
  have hq'B := unary_to_binary.comp hq'
  have hrB := unary_to_binary.comp hr
  have hqB := unary_to_binary.comp hq
  have hnsB := unary_to_binary.comp hns
  have hleft : ComputableInPolyTime (fun x : FinDVPA × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      x.1.callTrans.any fun t =>
        decide (t.1 = x.2.1) && decide (t.2.1 = x.2.2.1) && decide (t.2.2.1 = x.2.2.2.1) &&
        if x.2.2.2.2.1 < x.1.numStates then
          if x.2.2.2.2.2.2 < x.1.numStates then
            x.1.retTrans.any fun u =>
              decide (u.1 = x.2.2.2.2.1) && decide (u.2.1 = x.2.2.2.2.2.1) &&
              decide (u.2.2.1 = t.2.2.2) && decide (u.2.2.2 = x.2.2.2.2.2.2)
          else
            decide (x.2.2.2.2.2.2 = x.1.numStates) &&
              !(x.1.retTrans.any fun u =>
                decide (u.1 = x.2.2.2.2.1) && decide (u.2.1 = x.2.2.2.2.2.1) &&
                decide (u.2.2.1 = t.2.2.2))
        else
          decide (x.2.2.2.2.1 = x.1.numStates) && decide (x.2.2.2.2.2.2 = x.1.numStates))
      E encBool := by
    refine anyWithInput hct ?_
    let E₁ := encPair E FinDVPA.encNat4
    have hx := fst E FinDVPA.encNat4
    have ht := snd E FinDVPA.encNat4
    have hrt₁ := hrt.comp hx
    have hret1 : ComputableInPolyTime
        (fun y : (FinDVPA × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
          y.1.1.retTrans.any fun u =>
            decide (u.1 = y.1.2.2.2.2.1) && decide (u.2.1 = y.1.2.2.2.2.2.1) &&
            decide (u.2.2.1 = y.2.2.2.2) && decide (u.2.2.2 = y.1.2.2.2.2.2.2)) E₁ encBool := by
      refine anyWithInput hrt₁ ?_
      have hy := fst E₁ FinDVPA.encNat4
      have hu := snd E₁ FinDVPA.encNat4
      exact bool_and' (bool_and' (bool_and'
        (decide_eq' hu.fst' ((hq'B.comp hx).comp hy))
        (decide_eq' hu.snd'.fst' ((hrB.comp hx).comp hy)))
        (decide_eq' hu.snd'.snd'.fst' (ht.snd'.snd'.snd'.comp hy)))
        (decide_eq' hu.snd'.snd'.snd' ((hqB.comp hx).comp hy))
    have hret2 : ComputableInPolyTime
        (fun y : (FinDVPA × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
          y.1.1.retTrans.any fun u =>
            decide (u.1 = y.1.2.2.2.2.1) && decide (u.2.1 = y.1.2.2.2.2.2.1) &&
            decide (u.2.2.1 = y.2.2.2.2)) E₁ encBool := by
      refine anyWithInput hrt₁ ?_
      have hy := fst E₁ FinDVPA.encNat4
      have hu := snd E₁ FinDVPA.encNat4
      exact bool_and' (bool_and'
        (decide_eq' hu.fst' ((hq'B.comp hx).comp hy))
        (decide_eq' hu.snd'.fst' ((hrB.comp hx).comp hy)))
        (decide_eq' hu.snd'.snd'.fst' (ht.snd'.snd'.snd'.comp hy))
    exact bool_and' (bool_and' (bool_and'
      (decide_eq' ht.fst' (hpB.comp hx))
      (decide_eq' ht.snd'.fst' (hcB.comp hx)))
      (decide_eq' ht.snd'.snd'.fst' (hp'B.comp hx)))
      (ite_decide (binary_lt' (hq'B.comp hx) (hnsB.comp hx))
        (ite_decide (binary_lt' (hqB.comp hx) (hnsB.comp hx))
          hret1
          (bool_and' (decide_eq' (hqB.comp hx) (hnsB.comp hx)) (bool_not.comp hret2)))
        (bool_and' (decide_eq' (hq'B.comp hx) (hnsB.comp hx))
          (decide_eq' (hqB.comp hx) (hnsB.comp hx))))
  have hnoCall : ComputableInPolyTime (fun x : FinDVPA × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      x.1.callTrans.any fun t => decide (t.1 = x.2.1) && decide (t.2.1 = x.2.2.1)) E encBool := by
    refine anyWithInput hct ?_
    have hx := fst E FinDVPA.encNat4
    have ht := snd E FinDVPA.encNat4
    exact bool_and' (decide_eq' ht.fst' (hpB.comp hx)) (decide_eq' ht.snd'.fst' (hcB.comp hx))
  have hright := bool_and' (bool_and' (decide_eq' hp'B hnsB) (decide_eq' hqB hnsB))
    (bool_or' (decide_eq' hpB hnsB) (bool_and' (binary_lt' hpB hnsB) (bool_not.comp hnoCall)))
  have hres := bool_or' hleft hright
  exact hres

private theorem computableInPolyTime_summaryStep :
    ComputableInPolyTime (fun q : (FinDVPA × FinDVPA) × List Bool => summaryStep q.1 q.2)
      (encPair (encPair FinDVPA.encFinDVPA FinDVPA.encFinDVPA) encBits) encBits := by
  let E₀ := encPair (encPair FinDVPA.encFinDVPA FinDVPA.encFinDVPA) encBits
  have hC₁ : ComputableInPolyTime (fun q : (FinDVPA × FinDVPA) × List Bool => q.1.1)
      E₀ FinDVPA.encFinDVPA := (fst _ _).fst'
  have hC₂ : ComputableInPolyTime (fun q : (FinDVPA × FinDVPA) × List Bool => q.1.2)
      E₀ FinDVPA.encFinDVPA := (fst _ _).snd'
  have htbl : ComputableInPolyTime (fun q : (FinDVPA × FinDVPA) × List Bool => q.2)
      E₀ encBits := snd _ _
  have hS₁ := unary_add' (FinDVPA.computableInPolyTime_numStates hC₁) (const 1)
  have hS₂ := unary_add' (FinDVPA.computableInPolyTime_numStates hC₂) (const 1)
  have hS := unary_mul' hS₁ hS₂
  have hN := unary_mul' hS hS
  have hnc := FinDVPA.computableInPolyTime_numCall hC₁
  have hnr := FinDVPA.computableInPolyTime_numRet hC₁
  have hnl := FinDVPA.computableInPolyTime_numInt hC₁
  have hbody : ComputableInPolyTime
      (fun z : ((FinDVPA × FinDVPA) × List Bool) × ℕ =>
        let S₂ := z.1.1.2.numStates + 1
        let S := (z.1.1.1.numStates + 1) * S₂
        let u := z.2 / S
        let v := z.2 % S
        z.1.2.getD z.2 false ||
        decide (u = v) ||
        ((List.range z.1.1.1.numInt).any fun a =>
          compIntEq z.1.1.1 (u / S₂) a (v / S₂) && compIntEq z.1.1.2 (u % S₂) a (v % S₂)) ||
        ((List.range S).any fun r =>
          z.1.2.getD (u * S + r) false && z.1.2.getD (r * S + v) false) ||
        ((List.range z.1.1.1.numCall).any fun c =>
          (List.range z.1.1.1.numRet).any fun r =>
            (List.range S).any fun u' =>
              (List.range S).any fun v' =>
                z.1.2.getD (u' * S + v') false &&
                compCallRetEq z.1.1.1 (u / S₂) c (u' / S₂) (v' / S₂) r (v / S₂) &&
                compCallRetEq z.1.1.2 (u % S₂) c (u' % S₂) (v' % S₂) r (v % S₂)))
      (encPair E₀ encUnary) encBool := by
    let E₁ := encPair E₀ encUnary
    have hq := fst E₀ encUnary
    have hidx := snd E₀ encUnary
    have hS' := hS.comp hq
    have hS₂' := hS₂.comp hq
    have hC₁' := hC₁.comp hq
    have hC₂' := hC₂.comp hq
    have htbl' := htbl.comp hq
    have hu := unary_div' hidx hS'
    have hv := unary_mod' hidx hS'
    have hu1 := unary_div' hu hS₂'
    have hu2 := unary_mod' hu hS₂'
    have hv1 := unary_div' hv hS₂'
    have hv2 := unary_mod' hv hS₂'
    have hp1 : ComputableInPolyTime (fun z : ((FinDVPA × FinDVPA) × List Bool) × ℕ =>
        z.1.2.getD z.2 false) E₁ encBool := bitsGetDWithInput htbl' hidx false
    have hp2 : ComputableInPolyTime (fun z : ((FinDVPA × FinDVPA) × List Bool) × ℕ =>
        decide (z.2 / ((z.1.1.1.numStates + 1) * (z.1.1.2.numStates + 1)) =
          z.2 % ((z.1.1.1.numStates + 1) * (z.1.1.2.numStates + 1)))) E₁ encBool :=
      decide_eq' (unary_to_binary.comp hu) (unary_to_binary.comp hv)
    have hp3 : ComputableInPolyTime (fun z : ((FinDVPA × FinDVPA) × List Bool) × ℕ =>
        (List.range z.1.1.1.numInt).any fun a =>
          compIntEq z.1.1.1 (z.2 / ((z.1.1.1.numStates + 1) * (z.1.1.2.numStates + 1)) /
            (z.1.1.2.numStates + 1)) a
            (z.2 % ((z.1.1.1.numStates + 1) * (z.1.1.2.numStates + 1)) /
              (z.1.1.2.numStates + 1)) &&
          compIntEq z.1.1.2 (z.2 / ((z.1.1.1.numStates + 1) * (z.1.1.2.numStates + 1)) %
            (z.1.1.2.numStates + 1)) a
            (z.2 % ((z.1.1.1.numStates + 1) * (z.1.1.2.numStates + 1)) %
              (z.1.1.2.numStates + 1))) E₁ encBool := by
      refine anyWithInput (range.comp (hnl.comp hq)) ?_
      have hz := fst E₁ encUnary
      have ha := snd E₁ encUnary
      exact bool_and'
        (computableInPolyTime_compIntEq.comp
          ((((hC₁'.comp hz).prod (hu1.comp hz)).prod ha).prod (hv1.comp hz)))
        (computableInPolyTime_compIntEq.comp
          ((((hC₂'.comp hz).prod (hu2.comp hz)).prod ha).prod (hv2.comp hz)))
    have hp4 : ComputableInPolyTime (fun z : ((FinDVPA × FinDVPA) × List Bool) × ℕ =>
        (List.range ((z.1.1.1.numStates + 1) * (z.1.1.2.numStates + 1))).any fun r =>
          z.1.2.getD (z.2 / ((z.1.1.1.numStates + 1) * (z.1.1.2.numStates + 1)) *
            ((z.1.1.1.numStates + 1) * (z.1.1.2.numStates + 1)) + r) false &&
          z.1.2.getD (r * ((z.1.1.1.numStates + 1) * (z.1.1.2.numStates + 1)) +
            z.2 % ((z.1.1.1.numStates + 1) * (z.1.1.2.numStates + 1))) false) E₁ encBool := by
      refine anyWithInput (range.comp hS') ?_
      have hz := fst E₁ encUnary
      have hr := snd E₁ encUnary
      exact bool_and'
        (bitsGetDWithInput (htbl'.comp hz)
          (unary_add' (unary_mul' (hu.comp hz) (hS'.comp hz)) hr) false)
        (bitsGetDWithInput (htbl'.comp hz)
          (unary_add' (unary_mul' hr (hS'.comp hz)) (hv.comp hz)) false)
    have hp5 : ComputableInPolyTime (fun z : ((FinDVPA × FinDVPA) × List Bool) × ℕ =>
        (List.range z.1.1.1.numCall).any fun c =>
          (List.range z.1.1.1.numRet).any fun r =>
            (List.range ((z.1.1.1.numStates + 1) * (z.1.1.2.numStates + 1))).any fun u' =>
              (List.range ((z.1.1.1.numStates + 1) * (z.1.1.2.numStates + 1))).any fun v' =>
                z.1.2.getD (u' * ((z.1.1.1.numStates + 1) * (z.1.1.2.numStates + 1)) + v') false &&
                compCallRetEq z.1.1.1
                  (z.2 / ((z.1.1.1.numStates + 1) * (z.1.1.2.numStates + 1)) /
                    (z.1.1.2.numStates + 1)) c (u' / (z.1.1.2.numStates + 1))
                  (v' / (z.1.1.2.numStates + 1)) r
                  (z.2 % ((z.1.1.1.numStates + 1) * (z.1.1.2.numStates + 1)) /
                    (z.1.1.2.numStates + 1)) &&
                compCallRetEq z.1.1.2
                  (z.2 / ((z.1.1.1.numStates + 1) * (z.1.1.2.numStates + 1)) %
                    (z.1.1.2.numStates + 1)) c (u' % (z.1.1.2.numStates + 1))
                  (v' % (z.1.1.2.numStates + 1)) r
                  (z.2 % ((z.1.1.1.numStates + 1) * (z.1.1.2.numStates + 1)) %
                    (z.1.1.2.numStates + 1))) E₁ encBool := by
      refine anyWithInput (range.comp (hnc.comp hq)) ?_
      let E₂ := encPair E₁ encUnary
      refine anyWithInput (range.comp ((hnr.comp hq).comp (fst E₁ encUnary))) ?_
      let E₃ := encPair E₂ encUnary
      refine anyWithInput (range.comp ((hS'.comp (fst E₁ encUnary)).comp (fst E₂ encUnary))) ?_
      let E₄ := encPair E₃ encUnary
      refine anyWithInput
        (range.comp
          (((hS'.comp (fst E₁ encUnary)).comp (fst E₂ encUnary)).comp (fst E₃ encUnary))) ?_
      have hv' := snd E₄ encUnary
      have hp4 := fst E₄ encUnary
      have hu' := (snd E₃ encUnary).comp hp4
      have hp3 := (fst E₃ encUnary).comp hp4
      have hr := (snd E₂ encUnary).comp hp3
      have hp2 := (fst E₂ encUnary).comp hp3
      have hc := (snd E₁ encUnary).comp hp2
      have hz := (fst E₁ encUnary).comp hp2
      have hS'' := hS'.comp hz
      have hS₂'' := hS₂'.comp hz
      exact bool_and' (bool_and'
        (bitsGetDWithInput (htbl'.comp hz) (unary_add' (unary_mul' hu' hS'') hv') false)
        (computableInPolyTime_compCallRetEq.comp ((hC₁'.comp hz).prod
          ((hu1.comp hz).prod (hc.prod ((unary_div' hu' hS₂'').prod
            ((unary_div' hv' hS₂'').prod (hr.prod (hv1.comp hz)))))))))
        (computableInPolyTime_compCallRetEq.comp ((hC₂'.comp hz).prod
          ((hu2.comp hz).prod (hc.prod ((unary_mod' hu' hS₂'').prod
            ((unary_mod' hv' hS₂'').prod (hr.prod (hv2.comp hz))))))))
    exact bool_or' (bool_or' (bool_or' (bool_or' hp1 hp2) hp3) hp4) hp5
  change ComputableInPolyTime (fun q : (FinDVPA × FinDVPA) × List Bool =>
      let S₂ := q.1.2.numStates + 1
      let S := (q.1.1.numStates + 1) * S₂
      (List.range (S * S)).map fun idx =>
        let u := idx / S
        let v := idx % S
        q.2.getD idx false ||
        decide (u = v) ||
        ((List.range q.1.1.numInt).any fun a =>
          compIntEq q.1.1 (u / S₂) a (v / S₂) && compIntEq q.1.2 (u % S₂) a (v % S₂)) ||
        ((List.range S).any fun r =>
          q.2.getD (u * S + r) false && q.2.getD (r * S + v) false) ||
        ((List.range q.1.1.numCall).any fun c =>
          (List.range q.1.1.numRet).any fun r =>
            (List.range S).any fun u' =>
              (List.range S).any fun v' =>
                q.2.getD (u' * S + v') false &&
                compCallRetEq q.1.1 (u / S₂) c (u' / S₂) (v' / S₂) r (v / S₂) &&
                compCallRetEq q.1.2 (u % S₂) c (u' % S₂) (v' % S₂) r (v % S₂)))
    E₀ encBits
  exact mapToBitsWithInput (range.comp hN) hbody

private lemma length_iterate_eq {α : Type*} (f : α → α) (g : α → ℕ) (m : ℕ)
    (hf : ∀ x, g (f x) = m) (x : α) (hx : g x = m) :
    ∀ k, g (f^[k] x) = m
  | 0 => hx
  | k + 1 => by rw [Function.iterate_succ_apply']; exact hf _

private theorem computableInPolyTime_replicate_false {α : Type} {enc : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x => List.replicate (f x) false) enc encBits := by
  have hmap : ComputableInPolyTime (fun x => (List.range (f x)).map fun _ => false) enc encBits :=
    mapToBitsWithInput (range.comp hf) (const false)
  refine hmap.of_enc_eq fun x => ?_
  simp [List.map_const']

private theorem computableInPolyTime_summaryClosure :
    ComputableInPolyTime summaryClosure
      (encPair FinDVPA.encFinDVPA FinDVPA.encFinDVPA) encBits := by
  let E := encPair FinDVPA.encFinDVPA FinDVPA.encFinDVPA
  have hS₁ := unary_add'
    (FinDVPA.computableInPolyTime_numStates (fst FinDVPA.encFinDVPA FinDVPA.encFinDVPA)) (const 1)
  have hS₂ := unary_add'
    (FinDVPA.computableInPolyTime_numStates (snd FinDVPA.encFinDVPA FinDVPA.encFinDVPA)) (const 1)
  have hS := unary_mul' hS₁ hS₂
  have hN := unary_mul' hS hS
  have hinit := computableInPolyTime_replicate_false hN
  have hres := iterateWith (encIn := E) (encState := encBits) (encPar := E)
    (par := id) (count := fun p =>
      ((p.1.numStates + 1) * (p.2.numStates + 1)) * ((p.1.numStates + 1) * (p.2.numStates + 1)))
    (init := fun p => List.replicate (((p.1.numStates + 1) * (p.2.numStates + 1)) *
      ((p.1.numStates + 1) * (p.2.numStates + 1))) false)
    (step := summaryStep)
    (id' (encIn := E)) hN hinit computableInPolyTime_summaryStep
    (bound := fun p =>
      ((p.1.numStates + 1) * (p.2.numStates + 1)) * ((p.1.numStates + 1) * (p.2.numStates + 1)))
    (hN.polyBounded) fun p i _ => by
      have hlen := length_iterate_eq (summaryStep p) List.length
        (((p.1.numStates + 1) * (p.2.numStates + 1)) *
          ((p.1.numStates + 1) * (p.2.numStates + 1)))
        (length_summaryStep p)
        (List.replicate
          (((p.1.numStates + 1) * (p.2.numStates + 1)) *
            ((p.1.numStates + 1) * (p.2.numStates + 1)))
          false)
        List.length_replicate i
      simp [hlen]
  exact hres

private theorem computableInPolyTime_reachStep :
    ComputableInPolyTime
      (fun q : ((FinDVPA × FinDVPA) × List Bool) × List Bool => reachStep q.1 q.2)
      (encPair (encPair (encPair FinDVPA.encFinDVPA FinDVPA.encFinDVPA) encBits) encBits)
      encBits := by
  let E₀ := encPair (encPair (encPair FinDVPA.encFinDVPA FinDVPA.encFinDVPA) encBits) encBits
  have hC₁ : ComputableInPolyTime
      (fun q : ((FinDVPA × FinDVPA) × List Bool) × List Bool => q.1.1.1)
      E₀ FinDVPA.encFinDVPA := (fst _ _).fst'.fst'
  have hC₂ : ComputableInPolyTime
      (fun q : ((FinDVPA × FinDVPA) × List Bool) × List Bool => q.1.1.2)
      E₀ FinDVPA.encFinDVPA := (fst _ _).fst'.snd'
  have hsum : ComputableInPolyTime
      (fun q : ((FinDVPA × FinDVPA) × List Bool) × List Bool => q.1.2)
      E₀ encBits := (fst _ _).snd'
  have hreach : ComputableInPolyTime
      (fun q : ((FinDVPA × FinDVPA) × List Bool) × List Bool => q.2)
      E₀ encBits := snd _ _
  have hS₁ := unary_add' (FinDVPA.computableInPolyTime_numStates hC₁) (const 1)
  have hS₂ := unary_add' (FinDVPA.computableInPolyTime_numStates hC₂) (const 1)
  have hS := unary_mul' hS₁ hS₂
  have hinit₁ := FinDVPA.computableInPolyTime_init hC₁
  have hinit₂ := FinDVPA.computableInPolyTime_init hC₂
  have hnc := FinDVPA.computableInPolyTime_numCall hC₁
  have hbody : ComputableInPolyTime
      (fun z : (((FinDVPA × FinDVPA) × List Bool) × List Bool) × ℕ =>
        let S₂ := z.1.1.1.2.numStates + 1
        let S := (z.1.1.1.1.numStates + 1) * S₂
        z.1.2.getD z.2 false ||
        (decide (z.2 / S₂ = z.1.1.1.1.init) && decide (z.2 % S₂ = z.1.1.1.2.init)) ||
        ((List.range S).any fun u =>
          z.1.2.getD u false &&
          (z.1.1.2.getD (u * S + z.2) false ||
            (List.range z.1.1.1.1.numCall).any fun c =>
              compCallEq z.1.1.1.1 (u / S₂) c (z.2 / S₂) &&
              compCallEq z.1.1.1.2 (u % S₂) c (z.2 % S₂))))
      (encPair E₀ encUnary) encBool := by
    let E₁ := encPair E₀ encUnary
    have hq := fst E₀ encUnary
    have hv := snd E₀ encUnary
    have hS' := hS.comp hq
    have hS₂' := hS₂.comp hq
    have hC₁' := hC₁.comp hq
    have hC₂' := hC₂.comp hq
    have hsum' := hsum.comp hq
    have hreach' := hreach.comp hq
    have hv1 := unary_div' hv hS₂'
    have hv2 := unary_mod' hv hS₂'
    have hp1 := bitsGetDWithInput hreach' hv false
    have hp2 := bool_and'
      (decide_eq' (unary_to_binary.comp hv1) (hinit₁.comp hq))
      (decide_eq' (unary_to_binary.comp hv2) (hinit₂.comp hq))
    have hp3 : ComputableInPolyTime
        (fun z : (((FinDVPA × FinDVPA) × List Bool) × List Bool) × ℕ =>
          (List.range ((z.1.1.1.1.numStates + 1) * (z.1.1.1.2.numStates + 1))).any fun u =>
            z.1.2.getD u false &&
            (z.1.1.2.getD (u * ((z.1.1.1.1.numStates + 1) * (z.1.1.1.2.numStates + 1)) + z.2)
              false ||
              (List.range z.1.1.1.1.numCall).any fun c =>
                compCallEq z.1.1.1.1 (u / (z.1.1.1.2.numStates + 1)) c
                  (z.2 / (z.1.1.1.2.numStates + 1)) &&
                compCallEq z.1.1.1.2 (u % (z.1.1.1.2.numStates + 1)) c
                  (z.2 % (z.1.1.1.2.numStates + 1)))) E₁ encBool := by
      refine anyWithInput (range.comp hS') ?_
      let E₂ := encPair E₁ encUnary
      have hz := fst E₁ encUnary
      have hu := snd E₁ encUnary
      have hcall : ComputableInPolyTime
          (fun w : ((((FinDVPA × FinDVPA) × List Bool) × List Bool) × ℕ) × ℕ =>
            (List.range w.1.1.1.1.1.numCall).any fun c =>
              compCallEq w.1.1.1.1.1 (w.2 / (w.1.1.1.1.2.numStates + 1)) c
                (w.1.2 / (w.1.1.1.1.2.numStates + 1)) &&
              compCallEq w.1.1.1.1.2 (w.2 % (w.1.1.1.1.2.numStates + 1)) c
                (w.1.2 % (w.1.1.1.1.2.numStates + 1))) E₂ encBool := by
        refine anyWithInput (range.comp ((hnc.comp hq).comp hz)) ?_
        have hw := fst E₂ encUnary
        have hc := snd E₂ encUnary
        have hS₂'' := (hS₂'.comp hz).comp hw
        exact bool_and'
          (computableInPolyTime_compCallEq.comp
            ((((((hC₁'.comp hz).comp hw).prod (unary_div' (hu.comp hw) hS₂'')).prod hc).prod
              ((hv1.comp hz).comp hw))))
          (computableInPolyTime_compCallEq.comp
            ((((((hC₂'.comp hz).comp hw).prod (unary_mod' (hu.comp hw) hS₂'')).prod hc).prod
              ((hv2.comp hz).comp hw))))
      exact bool_and'
        (bitsGetDWithInput (hreach'.comp hz) hu false)
        (bool_or'
          (bitsGetDWithInput (hsum'.comp hz)
            (unary_add' (unary_mul' hu (hS'.comp hz)) (hv.comp hz)) false)
          hcall)
    exact bool_or' (bool_or' hp1 hp2) hp3
  change ComputableInPolyTime (fun q : ((FinDVPA × FinDVPA) × List Bool) × List Bool =>
      let S₂ := q.1.1.2.numStates + 1
      let S := (q.1.1.1.numStates + 1) * S₂
      (List.range S).map fun v =>
        q.2.getD v false ||
        (decide (v / S₂ = q.1.1.1.init) && decide (v % S₂ = q.1.1.2.init)) ||
        ((List.range S).any fun u =>
          q.2.getD u false &&
          (q.1.2.getD (u * S + v) false ||
            (List.range q.1.1.1.numCall).any fun c =>
              compCallEq q.1.1.1 (u / S₂) c (v / S₂) &&
              compCallEq q.1.1.2 (u % S₂) c (v % S₂))))
    E₀ encBits
  exact mapToBitsWithInput (range.comp hS) hbody

private theorem computableInPolyTime_reachClosure :
    ComputableInPolyTime reachClosure (encPair FinDVPA.encFinDVPA FinDVPA.encFinDVPA) encBits := by
  let E := encPair FinDVPA.encFinDVPA FinDVPA.encFinDVPA
  have hS₁ := unary_add'
    (FinDVPA.computableInPolyTime_numStates (fst FinDVPA.encFinDVPA FinDVPA.encFinDVPA)) (const 1)
  have hS₂ := unary_add'
    (FinDVPA.computableInPolyTime_numStates (snd FinDVPA.encFinDVPA FinDVPA.encFinDVPA)) (const 1)
  have hS := unary_mul' hS₁ hS₂
  have hpar := (id' (encIn := E)).prod computableInPolyTime_summaryClosure
  have hinit := computableInPolyTime_replicate_false hS
  have hres := iterateWith (encIn := E) (encState := encBits)
    (encPar := encPair E encBits)
    (par := fun p => (p, summaryClosure p))
    (count := fun p => (p.1.numStates + 1) * (p.2.numStates + 1))
    (init := fun p => List.replicate ((p.1.numStates + 1) * (p.2.numStates + 1)) false)
    (step := reachStep)
    hpar hS hinit computableInPolyTime_reachStep
    (bound := fun p => (p.1.numStates + 1) * (p.2.numStates + 1))
    (hS.polyBounded) fun p i _ => by
      have hlen := length_iterate_eq (reachStep (p, summaryClosure p)) List.length
        ((p.1.numStates + 1) * (p.2.numStates + 1))
        (length_reachStep (p, summaryClosure p))
        (List.replicate ((p.1.numStates + 1) * (p.2.numStates + 1)) false)
        List.length_replicate i
      simp [hlen]
  exact hres

/-- **Polynomial-time equivalence of deterministic visibly pushdown automata** (Alur–Madhusudan
2004, cited in Section 2.1, Theorem `th:min`). -/
public theorem computableInPolyTime_dvpaEquivBool :
    ComputableInPolyTime (fun p : FinDVPA × FinDVPA => dvpaEquivBool p.1 p.2)
      (encPair FinDVPA.encFinDVPA FinDVPA.encFinDVPA) encBool := by
  let E := encPair FinDVPA.encFinDVPA FinDVPA.encFinDVPA
  have hC₁ := fst FinDVPA.encFinDVPA FinDVPA.encFinDVPA
  have hC₂ := snd FinDVPA.encFinDVPA FinDVPA.encFinDVPA
  have hS₁ := unary_add' (FinDVPA.computableInPolyTime_numStates hC₁) (const 1)
  have hS₂ := unary_add' (FinDVPA.computableInPolyTime_numStates hC₂) (const 1)
  have hS := unary_mul' hS₁ hS₂
  have hne_bool : ComputableInPolyTime (fun b : Bool × Bool => b.1 != b.2)
      (encPair encBool encBool) encBool :=
    ComputableInPolyTime.of_finite _
  have hbody : ComputableInPolyTime
      (fun z : (FinDVPA × FinDVPA) × ℕ =>
        (reachClosure z.1).getD z.2 false &&
          (compAcc z.1.1 (z.2 / (z.1.2.numStates + 1)) !=
            compAcc z.1.2 (z.2 % (z.1.2.numStates + 1))))
      (encPair E encUnary) encBool := by
    have hp := fst E encUnary
    have hv := snd E encUnary
    have hS₂' := hS₂.comp hp
    exact bool_and'
      (bitsGetDWithInput (computableInPolyTime_reachClosure.comp hp) hv false)
      (hne_bool.comp
        ((computableInPolyTime_compAcc.comp ((hC₁.comp hp).prod (unary_div' hv hS₂'))).prod
          (computableInPolyTime_compAcc.comp ((hC₂.comp hp).prod (unary_mod' hv hS₂')))))
  change ComputableInPolyTime (fun p : FinDVPA × FinDVPA =>
      let S₂ := p.2.numStates + 1
      let S := (p.1.numStates + 1) * S₂
      !((List.range S).any fun v =>
        (reachClosure p).getD v false && (compAcc p.1 (v / S₂) != compAcc p.2 (v % S₂))))
    E encBool
  exact bool_not.comp (anyWithInput (range.comp hS) hbody)

/-- Executable NP witness check for `MinVPA`: accepts `((C, N), W)` when `C` is well-formed and
either `C.numStates ≤ N` (trivial padding) or `W` is a well-formed `FinDVPA` of size `N` over the
same alphabet accepting the same language as `C`. -/
@[expose]
public def minVPACheck (x : (FinDVPA × ℕ) × FinDVPA) : Bool :=
  let C := x.1.1
  let N := x.1.2
  let W := x.2
  C.wellFormedBool &&
  (decide (C.numStates ≤ N) ||
    (W.wellFormedBool &&
     decide (W.numCall = C.numCall) &&
     decide (W.numRet = C.numRet) &&
     decide (W.numInt = C.numInt) &&
     decide (W.numStates = N) &&
     dvpaEquivBool C W))

private theorem computableInPolyTime_minVPACheck :
    ComputableInPolyTime minVPACheck (encPair encMinVPA FinDVPA.encFinDVPA) encBool := by
  unfold minVPACheck
  let E := encPair encMinVPA FinDVPA.encFinDVPA
  have hC : ComputableInPolyTime (fun x : (FinDVPA × ℕ) × FinDVPA => x.1.1)
      E FinDVPA.encFinDVPA := (fst _ _).fst'
  have hN : ComputableInPolyTime (fun x : (FinDVPA × ℕ) × FinDVPA => x.1.2) E encNat :=
    (fst _ _).snd'
  have hW : ComputableInPolyTime (fun x : (FinDVPA × ℕ) × FinDVPA => x.2)
      E FinDVPA.encFinDVPA := snd _ _
  have hCwf := FinDVPA.computableInPolyTime_wellFormedBool.comp hC
  have hWwf := FinDVPA.computableInPolyTime_wellFormedBool.comp hW
  have hCnsB := unary_to_binary.comp (FinDVPA.computableInPolyTime_numStates hC)
  have hWnsB := unary_to_binary.comp (FinDVPA.computableInPolyTime_numStates hW)
  have hCncB := unary_to_binary.comp (FinDVPA.computableInPolyTime_numCall hC)
  have hWncB := unary_to_binary.comp (FinDVPA.computableInPolyTime_numCall hW)
  have hCnrB := unary_to_binary.comp (FinDVPA.computableInPolyTime_numRet hC)
  have hWnrB := unary_to_binary.comp (FinDVPA.computableInPolyTime_numRet hW)
  have hCnlB := unary_to_binary.comp (FinDVPA.computableInPolyTime_numInt hC)
  have hWnlB := unary_to_binary.comp (FinDVPA.computableInPolyTime_numInt hW)
  have heq := computableInPolyTime_dvpaEquivBool.comp (hC.prod hW)
  exact bool_and' hCwf (bool_or' (binary_le' hCnsB hN)
    (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' hWwf
      (decide_eq' hWncB hCncB)) (decide_eq' hWnrB hCnrB)) (decide_eq' hWnlB hCnlB))
      (decide_eq' hWnsB hN)) heq))

/-- **`MinVPA ∈ NP`** (Section 2.1, first part of Theorem `th:min`), proved unconditionally under
standard Lean axioms. -/
public theorem MinVPA_mem_NP : MinVPA ∈ Cslib.Complexity.NP encMinVPA := by
  let p : Polynomial ℕ :=
    Polynomial.C 400 * (Polynomial.X + 1) ^ 6 +
      Polynomial.C (FinDVPA.encFinDVPA default).length
  refine Cslib.Complexity.mem_NP_of_check FinDVPA.decoderFinDVPA (p := p)
    computableInPolyTime_minVPACheck ?_ ?_
  · rintro ⟨C, N⟩ W hcheck
    unfold minVPACheck at hcheck
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨hCwf, hle | ⟨⟨⟨⟨⟨hWwf, hnc⟩, hnr⟩, hnl⟩, hns⟩, heq⟩⟩
    · exact mem_MinVPA_of_numStates_le hCwf hle
    · have hlang := (dvpaEquivBool_eq_true_iff hCwf hWwf hnc hnr hnl).1 heq
      cases hns
      exact ⟨hCwf, Fin W.numStack, inferInstance, W.toDVPAOf hWwf hnc hnr hnl, hlang.symm⟩
  · rintro ⟨C, N⟩ hmem
    by_cases hle : C.numStates ≤ N
    · rcases hmem with ⟨hCwf, -⟩
      have hCwfB : C.wellFormedBool = true := hCwf
      refine ⟨default, ?_, ?_⟩
      · simp [minVPACheck, hCwfB, hle]
      · simp [p]
    · push Not at hle
      rcases hmem with ⟨hCwf, Γ', _, C', hlang⟩
      have hCwfB : C.wellFormedBool = true := hCwf
      have hNpos : 0 < N := Fin.pos C'.init
      let Ccan := C'.canonicalStack.reindexStack finProdFinEquiv
      let W := FinDVPA.ofDVPA hNpos Ccan
      have hWwf : W.WellFormed := FinDVPA.ofDVPA_wellFormed hNpos Ccan
      have hWwfB : W.wellFormedBool = true := hWwf
      have hWlang : (W.toDVPA hWwf).language = (C.toDVPA hCwf).language := by
        have h1 : (W.toDVPA hWwf).language = Ccan.language :=
          congrArg DVPA.language (FinDVPA.ofDVPA_toDVPA hNpos Ccan)
        have h2 : Ccan.language = C'.language := by
          dsimp only [Ccan]
          rw [DVPA.reindexStack_language, DVPA.canonicalStack_language]
        exact h1.trans (h2.trans hlang)
      have heqv : dvpaEquivBool C W = true :=
        (dvpaEquivBool_eq_true_iff hCwf hWwf rfl rfl rfl).2 hWlang.symm
      have hWnc : W.numCall = C.numCall := rfl
      have hWnr : W.numRet = C.numRet := rfl
      have hWnl : W.numInt = C.numInt := rfl
      have hWns : W.numStates = N := rfl
      refine ⟨W, ?_, ?_⟩
      · simp [minVPACheck, hCwfB, hWwfB, hWnc, hWnr, hWnl, hWns, heqv]
      · set L := (encMinVPA (C, N)).length
        have hCL : (FinDVPA.encFinDVPA C).length ≤ L := by
          change (FinDVPA.encFinDVPA C).length ≤ (encPair FinDVPA.encFinDVPA encNat (C, N)).length
          rw [length_encPair]
          dsimp only
          omega
        have hnc : C.numCall ≤ L := (FinDVPA.numCall_le_length_encFinDVPA C).trans hCL
        have hnr : C.numRet ≤ L := (FinDVPA.numRet_le_length_encFinDVPA C).trans hCL
        have hnl : C.numInt ≤ L := (FinDVPA.numInt_le_length_encFinDVPA C).trans hCL
        have hns : N ≤ L := hle.le.trans ((FinDVPA.numStates_le_length_encFinDVPA C).trans hCL)
        have hng : N * C.numCall ≤ L * L := Nat.mul_le_mul hns hnc
        have hbound := FinDVPA.length_encFinDVPA_ofDVPA_le hNpos Ccan
        dsimp only at hbound
        set M := L + 1
        have hLM : L ≤ M := Nat.le_succ L
        have hM1 : 1 ≤ M := Nat.succ_pos L
        have hM_le2 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right M hM1
        have hM2_le4 : M ^ 2 ≤ M ^ 4 := by
          have : M ^ 4 = M ^ 2 * M ^ 2 := by ring
          rw [this]; exact Nat.le_mul_of_pos_right _ (by positivity)
        have hM4_le6 : M ^ 4 ≤ M ^ 6 := by
          have : M ^ 6 = M ^ 4 * M ^ 2 := by ring
          rw [this]; exact Nat.le_mul_of_pos_right _ (by positivity)
        have hLL : L * L ≤ M ^ 2 := by rw [sq]; exact Nat.mul_le_mul hLM hLM
        have hL2 : L ≤ M ^ 2 := hLM.trans hM_le2
        set B := max (max C.numCall C.numRet) (max C.numInt (max N (N * C.numCall)))
        have hB : B ≤ M ^ 2 := by
          have h1 : C.numCall ≤ M ^ 2 := hnc.trans hL2
          have h2 : C.numRet ≤ M ^ 2 := hnr.trans hL2
          have h3 : C.numInt ≤ M ^ 2 := hnl.trans hL2
          have h4 : N ≤ M ^ 2 := hns.trans hL2
          have h5 : N * C.numCall ≤ M ^ 2 := hng.trans hLL
          omega
        have hsum_tr : N + N * C.numCall + N * C.numRet * (N * C.numCall) + N * C.numInt ≤
            4 * M ^ 4 := by
          have h1 : N ≤ M ^ 4 := (hns.trans hL2).trans hM2_le4
          have h2 : N * C.numCall ≤ M ^ 4 := (hng.trans hLL).trans hM2_le4
          have h3 : N * C.numRet ≤ M ^ 2 := (Nat.mul_le_mul hns hnr).trans hLL
          have h4 : N * C.numRet * (N * C.numCall) ≤ M ^ 4 := by
            calc N * C.numRet * (N * C.numCall) ≤ M ^ 2 * M ^ 2 :=
                  Nat.mul_le_mul h3 (hng.trans hLL)
              _ = M ^ 4 := by ring
          have h5 : N * C.numInt ≤ M ^ 4 := ((Nat.mul_le_mul hns hnl).trans hLL).trans hM2_le4
          omega
        have hprod : (N + N * C.numCall + N * C.numRet * (N * C.numCall) + N * C.numInt) *
            (16 * (2 * B + 1) + 8) ≤ 4 * M ^ 4 * (56 * M ^ 2) := by
          have hright : 16 * (2 * B + 1) + 8 ≤ 56 * M ^ 2 := by
            have : 1 ≤ M ^ 2 := hM1.trans hM_le2
            omega
          exact Nat.mul_le_mul hsum_tr hright
        have h1 : 2 * (C.numCall + C.numRet + C.numInt + N + N * C.numCall) +
            (2 * B + 1) + 20 ≤ 36 * M ^ 6 := by
          have hM2_6 : M ^ 2 ≤ M ^ 6 := hM2_le4.trans hM4_le6
          have h1_6 : 1 ≤ M ^ 6 := (hM1.trans hM_le2).trans hM2_6
          have hc1 : C.numCall ≤ M ^ 6 := (hnc.trans hL2).trans hM2_6
          have hc2 : C.numRet ≤ M ^ 6 := (hnr.trans hL2).trans hM2_6
          have hc3 : C.numInt ≤ M ^ 6 := (hnl.trans hL2).trans hM2_6
          have hc4 : N ≤ M ^ 6 := (hns.trans hL2).trans hM2_6
          have hc5 : N * C.numCall ≤ M ^ 6 := (hng.trans hLL).trans hM2_6
          have hB6 : B ≤ M ^ 6 := hB.trans hM2_6
          omega
        have hp_eval : p.eval L =
            400 * M ^ 6 + (FinDVPA.encFinDVPA default).length := by
          simp [p, M]
        rw [hp_eval]
        have hstep : 4 * M ^ 4 * (56 * M ^ 2) = 224 * M ^ 6 := by ring
        change (FinDVPA.encFinDVPA (FinDVPA.ofDVPA hNpos Ccan)).length ≤ _
        omega

end Papers.arxiv_1907_09563

