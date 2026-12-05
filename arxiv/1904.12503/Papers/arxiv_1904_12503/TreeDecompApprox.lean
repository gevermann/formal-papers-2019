module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Philipp Fischbeck, Tobias
   Friedrich, Maximilian Katzmann, "Solving Vertex Cover in Polynomial Time on Hyperbolic Random
   Graphs", arXiv:1904.12503, https://arxiv.org/abs/1904.12503. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_12503.GraphComponents

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
# Fixed-Parameter Tractable Tree-Decomposition Approximation

This module implements and verifies the Robertson–Seymour single-exponential constant-factor
tree-decomposition approximation algorithm (Cygan et al., *Parameterized Algorithms*,
Section 7.6, Theorem 7.18) as an explicit polynomial-time multi-tape Turing-machine transition
system (`initApproxTD`, `approxTDStep`, `computableInPolyTime_initApproxTD`,
`computableInPolyTime_approxTDStep`, `approxTD_terminates`).
-/

public section

namespace Papers.arxiv_1904_12503

open SimpleGraph Cslib.Complexity Cslib.Algorithms.Lean.TreeDecomposition
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 4: Polynomial-Time Worklist Transition `approxTDStep` -/

/-- Worklist item `((parentIdx, comp), iface)` for recursive balanced-separator decomposition. -/
abbrev TDTask : Type := (ℕ × List ℕ) × List ℕ

/-- Encoding of a worklist task. -/
@[expose] def encTDTask : TDTask ↪ List Bool :=
  encPair (encPair encUnary (encList encNat)) (encList encNat)

/-- Full configuration `((((G, k), d), work), mask)` of the tree-decomposition approximation
machine. -/
abbrev ApproxTDState : Type := (((Graph × ℕ) × RawRTD) × List TDTask) × List ℕ

/-- Encoding of `ApproxTDState` (with `k`, parent indices, and ternary mask digits in unary). -/
@[expose] def encApproxTDState : ApproxTDState ↪ List Bool :=
  encPair (encPair (encPair (encPair encGraph encUnary) encRawRTD) (encList encTDTask))
    (encList encUnary)
lemma encApproxTDState_apply (st : ApproxTDState) : encApproxTDState st =
  encPair (encPair (encPair (encPair encGraph encUnary) encRawRTD) (encList encTDTask))
    (encList encUnary) st := rfl

/-- Initial worklist decomposing each component of `G` under dummy empty root bag `0`. -/
@[expose] def initWork (G : Graph) : List TDTask :=
  (graphComponents G G.distinctVertices).map fun C => ((0, C), [])
/-- Initial state at candidate treewidth `k`. -/
@[expose] def initApproxTDAt (G : Graph) (k : ℕ) : ApproxTDState :=
  ((((G, k), ([0], [[]])), initWork G), List.replicate (3 * k + 4) 0)
/-- Initial state starting at candidate treewidth `k = 0`. -/
@[expose] def initApproxTD (G : Graph) : ApproxTDState :=
  initApproxTDAt G 0

/-- Append a newly formed bag `B` with parent `pIdx` and push all connected components of
`comp \ B` with their boundaries in `B`. -/
@[expose] def emitBag (G : Graph) (d : RawRTD) (pIdx : ℕ) (comp B : List ℕ)
    (rest : List TDTask) : RawRTD × List TDTask :=
  let newIdx := d.2.length
  let d' : RawRTD := (d.1 ++ [pIdx], d.2 ++ [B])
  let children := (graphComponents G (sdiffList comp B)).map fun C =>
    ((newIdx, C), neighborsIn G C B)
  (d', children ++ rest)

/-- One polynomial-time step of the Robertson–Seymour FPT tree-decomposition approximation. -/
@[expose] def approxTDStep (st : ApproxTDState) : Option ApproxTDState :=
  let G := st.1.1.1.1
  let k := st.1.1.1.2
  let d := st.1.1.2
  let work := st.1.2
  let mask := st.2
  match work with
  | [] => none
  | task :: rest =>
    let pIdx := task.1.1
    let comp := task.1.2
    let iface := task.2
    let W := iface ++ comp
    let resetMask := List.replicate (3 * k + 4) 0
    if decide (W.length ≤ 4 * k + 5) then
      let out := emitBag G d pIdx comp W rest
      some ((((G, k), out.1), out.2), resetMask)
    else
      let X := iface ++ comp.take (3 * k + 4 - iface.length)
      let trySep : Option (List ℕ) :=
        if validSplit k X mask then
          let X₀ := ternaryPart X mask 0
          let X₁ := ternaryPart X mask 1
          let X₂ := ternaryPart X mask 2
          findSmallSeparator G (sdiffList W X₀) X₁ X₂ (k + 1 - X₀.length)
        else none
      match trySep with
      | some S' =>
        let out := emitBag G d pIdx comp (X ++ S') rest
        some ((((G, k), out.1), out.2), resetMask)
      | none =>
        let nxt := incTernary mask
        if nxt.2 then some (initApproxTDAt G (k + 1))
        else some ((((G, k), d), work), nxt.1)

private def encInitAtIn : Graph × ℕ ↪ List Bool :=
  encPair encGraph encUnary

private lemma computableInPolyTime_initApproxTDAt_aux :
    ComputableInPolyTime (fun p : Graph × ℕ => initApproxTDAt p.1 p.2)
      encInitAtIn encApproxTDState := by
  unfold initApproxTDAt initWork
  have hp := id' (encIn := encInitAtIn)
  have hdv : ComputableInPolyTime (fun p : Graph × ℕ => p.1.distinctVertices)
      encInitAtIn (encList encNat) := by unfold encInitAtIn; fun_prop
  have hcs := computableInPolyTime_graphComponents.comp (hp.fst'.prod hdv)
  have hwork : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        (graphComponents p.1 p.1.distinctVertices).map fun C => (((0 : ℕ), C), ([] : List ℕ)))
      encInitAtIn (encList encTDTask) := by
    apply mapWithInput (encIn := encInitAtIn) (encA := encList encNat) (encB := encTDTask) hcs
    have hr := id' (encIn := encPair encInitAtIn (encList encNat))
    exact ((const (encOut := encUnary) 0).prod hr.snd').prod (const (encOut := encList encNat) [])
  have hcnt : ComputableInPolyTime (fun p : Graph × ℕ => 3 * p.2 + 4) encInitAtIn encUnary := by
    unfold encInitAtIn; fun_prop
  have hmask : ComputableInPolyTime (fun p : Graph × ℕ => List.replicate (3 * p.2 + 4) 0)
      encInitAtIn (encList encUnary) :=
    ComputableInPolyTime.replicate (encA := encUnary) hcnt (const (encOut := encUnary) 0)
  exact ((hp.prod (const (encOut := encRawRTD) ([0], [[]]))).prod hwork).prod hmask

/-- `initApproxTD` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_initApproxTD :
    ComputableInPolyTime initApproxTD encGraph encApproxTDState := by
  change ComputableInPolyTime ((fun p : Graph × ℕ => initApproxTDAt p.1 p.2) ∘
    (fun G : Graph => (G, (0 : ℕ)))) encGraph encApproxTDState
  refine computableInPolyTime_initApproxTDAt_aux.comp ?_
  unfold encInitAtIn
  exact (id' (encIn := encGraph)).prod (const (encOut := encUnary) 0)

private def encEmitP1 : ((Graph × RawRTD) × ℕ) × List ℕ ↪ List Bool :=
  encPair (encPair (encPair encGraph encRawRTD) encUnary) (encList encNat)

private def encEmitIn : ((((Graph × RawRTD) × ℕ) × List ℕ) × List ℕ) × List TDTask ↪ List Bool :=
  encPair (encPair encEmitP1 (encList encNat)) (encList encTDTask)

private lemma computableInPolyTime_emitBag :
    ComputableInPolyTime
      (fun x : ((((Graph × RawRTD) × ℕ) × List ℕ) × List ℕ) × List TDTask =>
        emitBag x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 x.1.2 x.2)
      encEmitIn (encPair encRawRTD (encList encTDTask)) := by
  unfold emitBag
  have hx := id' (encIn := encEmitIn)
  have hp1 : ComputableInPolyTime (fun x => x.1.1) encEmitIn
      (encPair (encPair (encPair encGraph encRawRTD) encUnary) (encList encNat)) := hx.fst'.fst'
  have hG : ComputableInPolyTime (fun x => x.1.1.1.1.1) encEmitIn encGraph := hp1.fst'.fst'.fst'
  have hd : ComputableInPolyTime (fun x => x.1.1.1.1.2) encEmitIn encRawRTD := hp1.fst'.fst'.snd'
  have hpIdx : ComputableInPolyTime (fun x => x.1.1.1.2) encEmitIn encUnary := hp1.fst'.snd'
  have hcomp : ComputableInPolyTime (fun x => x.1.1.2) encEmitIn (encList encNat) := hp1.snd'
  have hB : ComputableInPolyTime (fun x => x.1.2) encEmitIn (encList encNat) := hx.fst'.snd'
  have hrest : ComputableInPolyTime (fun x => x.2) encEmitIn (encList encTDTask) := hx.snd'
  have hnewIdx := (length_list (encList encNat)).comp hd.snd'
  have hd' : ComputableInPolyTime _ encEmitIn encRawRTD :=
    (hd.fst'.listAppend' (hpIdx.cons' (const (encOut := encList encUnary) []))).prod
      (hd.snd'.listAppend' (hB.cons' (const (encOut := encList (encList encNat)) [])))
  have hsdiff := computableInPolyTime_sdiffList.comp (hcomp.prod hB)
  have hcomps := computableInPolyTime_graphComponents.comp (hG.prod hsdiff)
  have hchildren : ComputableInPolyTime
      (fun x : ((((Graph × RawRTD) × ℕ) × List ℕ) × List ℕ) × List TDTask =>
        (graphComponents x.1.1.1.1.1 (sdiffList x.1.1.2 x.1.2)).map fun C =>
          ((x.1.1.1.1.2.2.length, C), neighborsIn x.1.1.1.1.1 C x.1.2))
      encEmitIn (encList encTDTask) := by
    apply mapWithInput (encIn := encEmitIn) (encA := encList encNat) (encB := encTDTask) hcomps
    have hr := id' (encIn := encPair encEmitIn (encList encNat))
    have hnb := computableInPolyTime_neighborsIn.comp
      (((hG.comp hr.fst').prod hr.snd').prod (hB.comp hr.fst'))
    exact ((hnewIdx.comp hr.fst').prod hr.snd').prod hnb
  exact hd'.prod (hchildren.listAppend' hrest)

private def encApproxBody : ApproxTDState × TDTask ↪ List Bool :=
  encPair encApproxTDState encTDTask

private def encApproxSome : (ApproxTDState × TDTask) × List ℕ ↪ List Bool :=
  encPair encApproxBody (encList encNat)

/-- **`approxTDStep` is computable in polynomial time** on a deterministic multi-tape
Turing machine. -/
@[fun_prop]
theorem computableInPolyTime_approxTDStep :
    ComputableInPolyTime approxTDStep encApproxTDState (encOption encApproxTDState) := by
  have hbody : ComputableInPolyTime
      (fun q : ApproxTDState × TDTask =>
        let st := q.1
        let task := q.2
        let G := st.1.1.1.1
        let k := st.1.1.1.2
        let d := st.1.1.2
        let rest := st.1.2.tail
        let mask := st.2
        let pIdx := task.1.1
        let comp := task.1.2
        let iface := task.2
        let W := iface ++ comp
        let resetMask := List.replicate (3 * k + 4) 0
        if decide (W.length ≤ 4 * k + 5) then
          let out := emitBag G d pIdx comp W rest
          some ((((G, k), out.1), out.2), resetMask)
        else
          let X := iface ++ comp.take (3 * k + 4 - iface.length)
          let trySep : Option (List ℕ) :=
            if validSplit k X mask then
              let X₀ := ternaryPart X mask 0
              let X₁ := ternaryPart X mask 1
              let X₂ := ternaryPart X mask 2
              findSmallSeparator G (sdiffList W X₀) X₁ X₂ (k + 1 - X₀.length)
            else none
          trySep.elim
            (let nxt := incTernary mask
              if nxt.2 then some (initApproxTDAt G (k + 1))
              else some ((((G, k), d), st.1.2), nxt.1))
            (fun S' =>
              let out := emitBag G d pIdx comp (X ++ S') rest
              some ((((G, k), out.1), out.2), resetMask)))
      encApproxBody (encOption encApproxTDState) := by
    have hq := id' (encIn := encApproxBody)
    have hst : ComputableInPolyTime Prod.fst encApproxBody
        (encPair (encPair (encPair (encPair encGraph encUnary) encRawRTD) (encList encTDTask))
          (encList encUnary)) := hq.fst'
    have htask : ComputableInPolyTime Prod.snd encApproxBody
        (encPair (encPair encUnary (encList encNat)) (encList encNat)) := hq.snd'
    have hGk : ComputableInPolyTime (fun q => q.1.1.1.1) encApproxBody encInitAtIn :=
      hst.fst'.fst'.fst'
    have hG : ComputableInPolyTime (fun q => q.1.1.1.1.1) encApproxBody encGraph :=
      hst.fst'.fst'.fst'.fst'
    have hk : ComputableInPolyTime (fun q => q.1.1.1.1.2) encApproxBody encUnary :=
      hst.fst'.fst'.fst'.snd'
    have hd : ComputableInPolyTime (fun q => q.1.1.1.2) encApproxBody encRawRTD :=
      hst.fst'.fst'.snd'
    have hwork : ComputableInPolyTime (fun q => q.1.1.2) encApproxBody (encList encTDTask) :=
      hst.fst'.snd'
    have hrest := (listTail encTDTask).comp hwork
    have hmask : ComputableInPolyTime (fun q => q.1.2) encApproxBody (encList encUnary) := hst.snd'
    have hpIdx : ComputableInPolyTime (fun q => q.2.1.1) encApproxBody encUnary := htask.fst'.fst'
    have hcomp : ComputableInPolyTime (fun q => q.2.1.2) encApproxBody (encList encNat) :=
      htask.fst'.snd'
    have hiface : ComputableInPolyTime (fun q => q.2.2) encApproxBody (encList encNat) :=
      htask.snd'
    have hW := hiface.listAppend' hcomp
    have h3k4 : ComputableInPolyTime (fun q : ApproxTDState × TDTask => 3 * q.1.1.1.1.2 + 4)
        encApproxBody encUnary := (by fun_prop : ComputableInPolyTime (fun k => 3 * k + 4)
          encUnary encUnary).comp hk
    have h4k5 : ComputableInPolyTime (fun q : ApproxTDState × TDTask => 4 * q.1.1.1.1.2 + 5)
        encApproxBody encUnary := (by fun_prop : ComputableInPolyTime (fun k => 4 * k + 5)
          encUnary encUnary).comp hk
    have hk1 : ComputableInPolyTime (fun q : ApproxTDState × TDTask => q.1.1.1.1.2 + 1)
        encApproxBody encUnary := (by fun_prop : ComputableInPolyTime (fun k => k + 1)
          encUnary encUnary).comp hk
    have hreset :=
      ComputableInPolyTime.replicate (encA := encUnary) h3k4 (const (encOut := encUnary) 0)
    have hleafCond := unary_le' ((length_list encNat).comp hW) h4k5
    have hleafP1 : ComputableInPolyTime _ encApproxBody encEmitP1 :=
      (((hG.prod hd).prod hpIdx).prod hcomp)
    have hleafOut := computableInPolyTime_emitBag.comp ((hleafP1.prod hW).prod hrest)
    have hleafSt : ComputableInPolyTime _ encApproxBody encApproxTDState :=
      (((hGk.prod hleafOut.fst').prod hleafOut.snd').prod hreset)
    have hleaf := (optionSome encApproxTDState).comp hleafSt
    have htakeN := unary_sub' h3k4 ((length_list encNat).comp hiface)
    have hX := hiface.listAppend' (listTakeWithInput hcomp htakeN)
    have hvsplit := computableInPolyTime_validSplit.comp ((hk.prod hX).prod hmask)
    have hX0 :=
      computableInPolyTime_ternaryPart.comp ((hX.prod hmask).prod (const (encOut := encUnary) 0))
    have hX1 :=
      computableInPolyTime_ternaryPart.comp ((hX.prod hmask).prod (const (encOut := encUnary) 1))
    have hX2 :=
      computableInPolyTime_ternaryPart.comp ((hX.prod hmask).prod (const (encOut := encUnary) 2))
    have hU := computableInPolyTime_sdiffList.comp (hW.prod hX0)
    have hbud := unary_sub' hk1 ((length_list encNat).comp hX0)
    have hsep := computableInPolyTime_findSmallSeparator.comp
      (((hG.prod hU).prod (hX1.prod hX2)).prod hbud)
    have htrySep := hvsplit.ite hsep (const (encOut := encOption (encList encNat)) none)
    have hnxt := computableInPolyTime_incTernary.comp hmask
    have hnextK := (optionSome encApproxTDState).comp
      (computableInPolyTime_initApproxTDAt_aux.comp (hG.prod hk1))
    have hnextMSt : ComputableInPolyTime _ encApproxBody encApproxTDState :=
      hst.fst'.prod hnxt.fst'
    have hnextM := (optionSome encApproxTDState).comp hnextMSt
    have hnoneBr := hnxt.snd'.ite hnextK hnextM
    have hr := id' (encIn := encApproxSome)
    have hXS := (hX.comp hr.fst').listAppend' hr.snd'
    have hsepOut := computableInPolyTime_emitBag.comp
      ((((hleafP1.comp hr.fst').prod hXS).prod (hrest.comp hr.fst')))
    have hsomeSt : ComputableInPolyTime _ encApproxSome encApproxTDState :=
      ((((hGk.comp hr.fst').prod hsepOut.fst').prod hsepOut.snd').prod (hreset.comp hr.fst'))
    have hsomeBr := (optionSome encApproxTDState).comp hsomeSt
    exact hleafCond.ite hleaf (optionElimWithInput htrySep hnoneBr hsomeBr)
  have heq : approxTDStep = fun st : ApproxTDState =>
      st.1.2.head?.elim none fun task =>
        let G := st.1.1.1.1
        let k := st.1.1.1.2
        let d := st.1.1.2
        let rest := st.1.2.tail
        let mask := st.2
        let pIdx := task.1.1
        let comp := task.1.2
        let iface := task.2
        let W := iface ++ comp
        let resetMask := List.replicate (3 * k + 4) 0
        if decide (W.length ≤ 4 * k + 5) then
          let out := emitBag G d pIdx comp W rest
          some ((((G, k), out.1), out.2), resetMask)
        else
          let X := iface ++ comp.take (3 * k + 4 - iface.length)
          let trySep : Option (List ℕ) :=
            if validSplit k X mask then
              let X₀ := ternaryPart X mask 0
              let X₁ := ternaryPart X mask 1
              let X₂ := ternaryPart X mask 2
              findSmallSeparator G (sdiffList W X₀) X₁ X₂ (k + 1 - X₀.length)
            else none
          trySep.elim
            (let nxt := incTernary mask
              if nxt.2 then some (initApproxTDAt G (k + 1))
              else some ((((G, k), d), st.1.2), nxt.1))
            (fun S' =>
              let out := emitBag G d pIdx comp (X ++ S') rest
              some ((((G, k), out.1), out.2), resetMask)) := by
    funext st
    rcases st with ⟨⟨⟨⟨G, k⟩, d⟩, _ | ⟨task, rest⟩⟩, mask⟩
    · rfl
    · unfold approxTDStep
      dsimp only [List.head?_cons, Option.elim_some, List.tail_cons]
      by_cases hle : (task.2 ++ task.1.2).length ≤ 4 * k + 5
      · simp only [decide_eq_true hle, ↓reduceIte]
      · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
        set X := task.2 ++ task.1.2.take (3 * k + 4 - task.2.length)
        set ts : Option (List ℕ) :=
          if validSplit k X mask then
            findSmallSeparator G (sdiffList (task.2 ++ task.1.2) (ternaryPart X mask 0))
              (ternaryPart X mask 1) (ternaryPart X mask 2) (k + 1 - (ternaryPart X mask 0).length)
          else none
        change (match ts with | some S' => _ | none => _) = ts.elim _ _
        cases ts <;> rfl
  rw [heq]
  have hwork : ComputableInPolyTime (fun st : ApproxTDState => st.1.2)
      encApproxTDState (encList encTDTask) :=
    (show ComputableInPolyTime id encApproxTDState
      (encPair (encPair (encPair (encPair encGraph encUnary) encRawRTD) (encList encTDTask))
        (encList encUnary)) from id' (encIn := encApproxTDState)).fst'.snd'
  exact optionElimWithInput ((head? encTDTask).comp hwork)
    (const (encOut := encOption encApproxTDState) none) hbody

/-! ### Part 5: Soundness, Completeness, Step Bound, and Space Bound -/

/-- Structural worklist invariant maintained at every reachable state of `approxTDStep`. -/
private def ApproxWF (G : Graph) (st : ApproxTDState) : Prop :=
  let k := st.1.1.1.2
  let d := st.1.1.2
  let work := st.1.2
  let mask := st.2
  let placed := d.2.flatten
  st.1.1.1.1 = G ∧
  IsTernary mask (3 * k + 4) ∧
  1 ≤ d.2.length ∧
  d.1.length = d.2.length ∧
  d.1.getD 0 0 = 0 ∧
  (∀ i, 0 < i → i < d.2.length → d.1.getD i 0 < i) ∧
  (∀ B ∈ d.2, B.Nodup ∧ B.length ≤ 4 * k + 5 ∧ ∀ v ∈ B, v ∈ G.vertices) ∧
  (∀ t ∈ work, t.1.1 < d.2.length ∧ t.1.2.Nodup ∧ t.1.2 ≠ [] ∧
    (∀ v ∈ t.1.2, v ∈ G.vertices ∧ v ∉ placed) ∧
    t.2.Nodup ∧ t.2.length ≤ 3 * k + 3 ∧ (∀ v ∈ t.2, v ∈ d.2.getD t.1.1 []) ∧
    (∀ u ∈ t.1.2, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → v ∈ t.1.2 ∨ v ∈ t.2)) ∧
  work.Pairwise (fun t₁ t₂ => List.Disjoint t₁.1.2 t₂.1.2) ∧
  (∀ v ∈ G.vertices, v ∈ placed ∨ ∃ t ∈ work, v ∈ t.1.2) ∧
  (∀ u ∈ placed, ∀ v ∈ placed, G.toSimpleGraph.Adj u v →
    ∃ i < d.2.length, u ∈ d.2.getD i [] ∧ v ∈ d.2.getD i []) ∧
  (∀ v ∈ placed, ∀ i < d.2.length, ∀ j < d.2.length,
    v ∈ d.2.getD i [] → (i = 0 ∨ v ∉ d.2.getD (d.1.getD i 0) []) →
    v ∈ d.2.getD j [] → (j = 0 ∨ v ∉ d.2.getD (d.1.getD j 0) []) → i = j) ∧
  d.2.length + (work.map fun t => t.1.2.length).sum ≤ G.distinctVertices.length + 1

private lemma approxWF_initAt (G : Graph) (k : ℕ) : ApproxWF G (initApproxTDAt G k) := by
  obtain ⟨hbasic, hcov, hpw, _, hcl⟩ := graphComponents_spec G G.distinctVertices
  have hmemV : ∀ v, v ∈ G.distinctVertices ↔ v ∈ G.vertices := fun _ => Graph.mem_distinctVertices
  unfold ApproxWF initApproxTDAt initWork
  dsimp only
  refine ⟨rfl, isTernary_replicate_zero _, by simp, by simp, by simp,
    fun i h0 hi => by simp at hi; omega,
    fun B hB => by rw [List.mem_singleton.mp hB]; exact ⟨List.nodup_nil, by simp, by simp⟩,
    fun t ht => ?_, ?_, fun v hv => ?_,
    fun _ h => by simp at h, fun _ h => by simp at h, ?_⟩
  · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hCnd, hCne, hCU⟩ := hbasic C hC
    dsimp only
    refine ⟨by simp, hCnd, hCne,
      fun v hv => ⟨(hmemV v).mp (hCU v hv), by simp⟩,
      List.nodup_nil, by simp, fun _ h => False.elim (List.not_mem_nil h),
      fun u hu v hv hadj => Or.inl (hcl C hC u hu v ((hmemV v).mpr hv) hadj)⟩
  · rw [List.pairwise_map]; exact hpw
  · obtain ⟨C, hC, hvC⟩ := hcov v ((hmemV v).mpr hv)
    exact Or.inr ⟨((0, C), []), List.mem_map_of_mem hC, hvC⟩
  · have hmap : (((graphComponents G G.distinctVertices).map fun C =>
        (((0 : ℕ), C), ([] : List ℕ))).map fun t => t.1.2.length) =
        (graphComponents G G.distinctVertices).map List.length := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, List.length_singleton]
    suffices h : ((graphComponents G G.distinctVertices).map List.length).sum ≤
        G.distinctVertices.length by omega
    have hndV : G.distinctVertices.Nodup := G.nodup_distinctVertices
    have hsum : ∀ cs : List (List ℕ),
        (∀ C ∈ cs, C.Nodup ∧ ∀ x ∈ C, x ∈ G.distinctVertices) →
        cs.Pairwise List.Disjoint →
        (cs.map List.length).sum = cs.flatten.toFinset.card ∧
          cs.flatten.toFinset ⊆ G.distinctVertices.toFinset := by
      intro cs; induction cs with
      | nil => intro _ _; simp
      | cons C cs ih =>
        intro hb hp
        obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
        obtain ⟨ih1, ih2⟩ := ih (fun D hD => hb D (List.mem_cons_of_mem _ hD)) h2
        obtain ⟨hCnd, hCU⟩ := hb C List.mem_cons_self
        have hdisj : Disjoint C.toFinset cs.flatten.toFinset :=
          Finset.disjoint_left.mpr fun z hz1 hz2 => by
            obtain ⟨D, hD, hzD⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hz2)
            exact h1 D hD (List.mem_toFinset.mp hz1) hzD
        simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.toFinset_append]
        rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hCnd, ih1]
        exact ⟨rfl, Finset.union_subset
          (fun z hz => List.mem_toFinset.mpr (hCU z (List.mem_toFinset.mp hz))) ih2⟩
    obtain ⟨heq, hsub⟩ := hsum _ (fun C hC => ⟨(hbasic C hC).1, (hbasic C hC).2.2⟩) hpw
    rw [heq, ← List.toFinset_card_of_nodup hndV]
    exact Finset.card_le_card hsub

private lemma getD_append_old {α : Type*} (l : List α) (x d : α) {i : ℕ} (hi : i < l.length) :
    (l ++ [x]).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, hi]

private lemma getD_append_last {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  simp [List.getD_eq_getElem?_getD]

private lemma getD_mem_flatten {l : List (List ℕ)} {i : ℕ} (hi : i < l.length) {v : ℕ}
    (hv : v ∈ l.getD i []) : v ∈ l.flatten := by
  have hm : l.getD i [] ∈ l := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  exact List.mem_flatten.mpr ⟨_, hm, hv⟩

private lemma approxWF_emitBag {G : Graph} {k : ℕ} {d : RawRTD} {task : TDTask}
    {rest : List TDTask} {mask B : List ℕ}
    (hwf : ApproxWF G ((((G, k), d), task :: rest), mask))
    (hB_nd : B.Nodup) (hB_len : B.length ≤ 4 * k + 5)
    (hiface_sub : ∀ v ∈ task.2, v ∈ B)
    (hB_sub : ∀ v ∈ B, v ∈ task.2 ∨ v ∈ task.1.2)
    (hB_eat : ∃ v ∈ task.1.2, v ∈ B)
    (hchild_bd : ∀ C ∈ graphComponents G (sdiffList task.1.2 B),
      (neighborsIn G C B).length ≤ 3 * k + 3) :
    let out := emitBag G d task.1.1 task.1.2 B rest
    ApproxWF G ((((G, k), out.1), out.2), List.replicate (3 * k + 4) 0) ∧
      out.1.2.length = d.2.length + 1 := by
  obtain ⟨_, _, hd1, hdlen, hp0, hplt, hbags, htasks, hpw, hcov, hedge, htop, hbudget⟩ := hwf
  dsimp only at hd1 hdlen hp0 hplt hbags htasks hpw hcov hedge htop hbudget
  set pIdx := task.1.1
  set comp := task.1.2
  set iface := task.2
  set placed := d.2.flatten
  have ht0 := htasks task List.mem_cons_self
  obtain ⟨hpIdx_lt, hcomp_nd, _, hcomp_sub, _, _, hiface_bag, hiso⟩ := ht0
  obtain ⟨hdisj_rest, hpw_rest⟩ := List.pairwise_cons.mp hpw
  have hiface_placed : ∀ v ∈ iface, v ∈ placed :=
    fun v hv => getD_mem_flatten hpIdx_lt (hiface_bag v hv)
  have hpbag_mem : d.2.getD pIdx [] ∈ d.2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpIdx_lt, Option.getD_some]
    exact List.getElem_mem hpIdx_lt
  have hB_V : ∀ v ∈ B, v ∈ G.vertices := fun v hv =>
    (hB_sub v hv).elim (fun hi => (hbags _ hpbag_mem).2.2 v (hiface_bag v hi))
      (fun hc => (hcomp_sub v hc).1)
  obtain ⟨hcb, hccov, hcpw, _, hccl⟩ := graphComponents_spec G (sdiffList comp B)
  let newIdx := d.2.length
  have hplaced' : ∀ v, v ∈ (d.2 ++ [B]).flatten ↔ v ∈ placed ∨ v ∈ B := by
    intro v; simp [placed]
  unfold ApproxWF emitBag
  dsimp only
  refine ⟨⟨rfl, isTernary_replicate_zero _, by simp, by simp [hdlen],
    by rw [getD_append_old d.1 pIdx 0 (by omega), hp0],
    fun i h0 hi => ?_, fun B' hB' => ?_, fun t ht => ?_, ?_, fun v hv => ?_,
    fun u hu v hv hadj => ?_, fun v hv i hi j hj hvi hti hvj htj => ?_, ?_⟩, by simp⟩
  · simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · rw [getD_append_old d.1 pIdx 0 (by omega)]; exact hplt i h0 hlt
    · have hi_eq : i = d.1.length := by omega
      rw [hi_eq, getD_append_last]; omega
  · rcases List.mem_append.mp hB' with hold | hnew
    · exact hbags B' hold
    · rw [List.mem_singleton.mp hnew]; exact ⟨hB_nd, hB_len, hB_V⟩
  · rcases List.mem_append.mp ht with hch | hrst
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hch
      obtain ⟨hCnd, hCne, hCU⟩ := hcb C hC
      dsimp only
      refine ⟨by simp, hCnd, hCne, fun v hv => ?_,
        nodup_neighborsIn G C hB_nd, hchild_bd C hC, fun v hv => ?_, fun u hu v hv hadj => ?_⟩
      · obtain ⟨hvc, hvB⟩ := mem_sdiffList.mp (hCU v hv)
        exact ⟨(hcomp_sub v hvc).1, fun hp =>
          ((hplaced' v).mp hp).elim (hcomp_sub v hvc).2 hvB⟩
      · rw [getD_append_last]; exact (mem_neighborsIn.mp hv).1
      · have huc : u ∈ comp := (mem_sdiffList.mp (hCU u hu)).1
        by_cases hvB : v ∈ B
        · exact Or.inr (mem_neighborsIn.mpr ⟨hvB, u, hu, hadj⟩)
        · rcases hiso u huc v hv hadj with hvc | hvi
          · exact Or.inl (hccl C hC u hu v (mem_sdiffList.mpr ⟨hvc, hvB⟩) hadj)
          · exact absurd (hiface_sub v hvi) hvB
    · obtain ⟨hp_lt, hc_nd, hc_ne, hc_sub, hi_nd, hi_len, hi_bag, hi_iso⟩ :=
        htasks t (List.mem_cons_of_mem _ hrst)
      refine ⟨by simp; omega, hc_nd, hc_ne, fun v hv => ?_,
        hi_nd, hi_len, fun v hv => by rw [getD_append_old d.2 B [] hp_lt]; exact hi_bag v hv,
        hi_iso⟩
      refine ⟨(hc_sub v hv).1, fun hp => ((hplaced' v).mp hp).elim (hc_sub v hv).2 fun hvB => ?_⟩
      rcases hB_sub v hvB with hvi | hvc
      · exact (hc_sub v hv).2 (hiface_placed v hvi)
      · exact hdisj_rest t hrst hvc hv
  · rw [List.pairwise_append]
    refine ⟨?_, hpw_rest, fun t₁ ht₁ t₂ ht₂ => ?_⟩
    · rw [List.pairwise_map]; exact hcpw
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp ht₁
      intro v hvC hv2
      exact hdisj_rest t₂ ht₂ (mem_sdiffList.mp ((hcb C hC).2.2 v hvC)).1 hv2
  · rcases hcov v hv with hp | ⟨t, ht, hvt⟩
    · exact Or.inl ((hplaced' v).mpr (Or.inl hp))
    · rcases List.mem_cons.mp ht with rfl | hrst
      · by_cases hvB : v ∈ B
        · exact Or.inl ((hplaced' v).mpr (Or.inr hvB))
        · obtain ⟨C, hC, hvC⟩ := hccov v (mem_sdiffList.mpr ⟨hvt, hvB⟩)
          exact Or.inr ⟨((newIdx, C), neighborsIn G C B),
            List.mem_append_left _ (List.mem_map_of_mem hC), hvC⟩
      · exact Or.inr ⟨t, List.mem_append_right _ hrst, hvt⟩
  · by_cases huP : u ∈ placed <;> by_cases hvP : v ∈ placed
    · obtain ⟨i, hi, hui, hvi⟩ := hedge u huP v hvP hadj
      refine ⟨i, by simp; omega, ?_, ?_⟩ <;> rwa [getD_append_old d.2 B [] hi]
    · have hvB : v ∈ B := ((hplaced' v).mp hv).resolve_left hvP
      have hvc : v ∈ comp := (hB_sub v hvB).resolve_left fun h => hvP (hiface_placed v h)
      have huV : u ∈ G.vertices := by
        obtain ⟨B', hB', huB'⟩ := List.mem_flatten.mp huP
        exact (hbags B' hB').2.2 u huB'
      have huB : u ∈ B := (hiso v hvc u huV hadj.symm).elim
        (fun huc => absurd huP (hcomp_sub u huc).2) (hiface_sub u)
      exact ⟨newIdx, by simp [newIdx],
        by rw [getD_append_last]; exact huB, by rw [getD_append_last]; exact hvB⟩
    · have huB : u ∈ B := ((hplaced' u).mp hu).resolve_left huP
      have huc : u ∈ comp := (hB_sub u huB).resolve_left fun h => huP (hiface_placed u h)
      have hvV : v ∈ G.vertices := by
        obtain ⟨B', hB', hvB'⟩ := List.mem_flatten.mp hvP
        exact (hbags B' hB').2.2 v hvB'
      have hvB : v ∈ B := (hiso u huc v hvV hadj).elim
        (fun hvc => absurd hvP (hcomp_sub v hvc).2) (hiface_sub v)
      exact ⟨newIdx, by simp [newIdx],
        by rw [getD_append_last]; exact huB, by rw [getD_append_last]; exact hvB⟩
    · have huB : u ∈ B := ((hplaced' u).mp hu).resolve_left huP
      have hvB : v ∈ B := ((hplaced' v).mp hv).resolve_left hvP
      exact ⟨newIdx, by simp [newIdx],
        by rw [getD_append_last]; exact huB, by rw [getD_append_last]; exact hvB⟩
  · have hlen' : (d.2 ++ [B]).length = d.2.length + 1 := by simp
    have hnot_new_of_placed : v ∈ placed →
        ∀ a < (d.2 ++ [B]).length, v ∈ (d.2 ++ [B]).getD a [] →
          (a = 0 ∨ v ∉ (d.2 ++ [B]).getD ((d.1 ++ [pIdx]).getD a 0) []) → a < d.2.length := by
      intro hvP a ha hva hta
      by_contra hge
      have ha_eq : a = d.2.length := by omega
      subst ha_eq
      rw [getD_append_last] at hva
      have hvi : v ∈ iface := (hB_sub v hva).resolve_right fun hvc => (hcomp_sub v hvc).2 hvP
      rcases hta with h0 | hnotp
      · omega
      · apply hnotp
        have hd1eq : d.2.length = d.1.length := hdlen.symm
        rw [show (d.1 ++ [pIdx]).getD d.2.length 0 = pIdx by
            rw [hd1eq]; exact getD_append_last d.1 pIdx 0,
          getD_append_old d.2 B [] hpIdx_lt]
        exact hiface_bag v hvi
    by_cases hvP : v ∈ placed
    · have hi_old := hnot_new_of_placed hvP i hi hvi hti
      have hj_old := hnot_new_of_placed hvP j hj hvj htj
      rw [getD_append_old d.2 B [] hi_old] at hvi
      rw [getD_append_old d.2 B [] hj_old] at hvj
      have hpi_lt : d.1.getD i 0 < d.2.length := by
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · rw [hp0]; exact hd1
        · exact (hplt i hpos hi_old).trans hi_old
      have hpj_lt : d.1.getD j 0 < d.2.length := by
        rcases Nat.eq_zero_or_pos j with rfl | hpos
        · rw [hp0]; exact hd1
        · exact (hplt j hpos hj_old).trans hj_old
      rw [getD_append_old d.1 pIdx 0 (by omega), getD_append_old d.2 B [] hpi_lt] at hti
      rw [getD_append_old d.1 pIdx 0 (by omega), getD_append_old d.2 B [] hpj_lt] at htj
      exact htop v hvP i hi_old j hj_old hvi hti hvj htj
    · have hi_eq : i = d.2.length := by
        by_contra hne
        have hlt : i < d.2.length := by omega
        rw [getD_append_old d.2 B [] hlt] at hvi
        exact hvP (getD_mem_flatten hlt hvi)
      have hj_eq : j = d.2.length := by
        by_contra hne
        have hlt : j < d.2.length := by omega
        rw [getD_append_old d.2 B [] hlt] at hvj
        exact hvP (getD_mem_flatten hlt hvj)
      omega
  · obtain ⟨v₀, hv₀c, hv₀B⟩ := hB_eat
    have hch_sum : ((graphComponents G (sdiffList comp B)).map List.length).sum + 1 ≤
        comp.length := by
      classical
      have hsum : ∀ cs : List (List ℕ),
          (∀ C ∈ cs, C.Nodup ∧ ∀ x ∈ C, x ∈ sdiffList comp B) →
          cs.Pairwise List.Disjoint →
          (cs.map List.length).sum = cs.flatten.toFinset.card ∧
            cs.flatten.toFinset ⊆ (sdiffList comp B).toFinset := by
        intro cs; induction cs with
        | nil => intro _ _; simp
        | cons C cs ih =>
          intro hb hp
          obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hp
          obtain ⟨ih1, ih2⟩ := ih (fun D hD => hb D (List.mem_cons_of_mem _ hD)) h2
          obtain ⟨hCnd, hCU⟩ := hb C List.mem_cons_self
          have hdisj : Disjoint C.toFinset cs.flatten.toFinset :=
            Finset.disjoint_left.mpr fun z hz1 hz2 => by
              obtain ⟨D, hD, hzD⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hz2)
              exact h1 D hD (List.mem_toFinset.mp hz1) hzD
          simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.toFinset_append]
          rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hCnd, ih1]
          exact ⟨rfl, Finset.union_subset
            (fun z hz => List.mem_toFinset.mpr (hCU z (List.mem_toFinset.mp hz))) ih2⟩
      obtain ⟨heq, hsub⟩ := hsum _ (fun C hC => ⟨(hcb C hC).1, (hcb C hC).2.2⟩) hcpw
      have hssub : (sdiffList comp B).toFinset ⊂ comp.toFinset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz => List.mem_toFinset.mpr (mem_sdiffList.mp (List.mem_toFinset.mp hz)).1,
          fun he => ?_⟩
        have hm : v₀ ∈ (sdiffList comp B).toFinset :=
          he ▸ List.mem_toFinset.mpr hv₀c
        exact (mem_sdiffList.mp (List.mem_toFinset.mp hm)).2 hv₀B
      have hlt := (Finset.card_le_card hsub).trans_lt (Finset.card_lt_card hssub)
      have hcc : comp.toFinset.card = comp.length := List.toFinset_card_of_nodup hcomp_nd
      omega
    have hmap : ((graphComponents G (sdiffList comp B)).map fun C =>
        ((d.2.length, C), neighborsIn G C B)).map (fun t => t.1.2.length) =
        (graphComponents G (sdiffList comp B)).map List.length := by
      simp [List.map_map, Function.comp_def]
    rw [List.length_append, List.length_singleton, List.map_append, List.sum_append, hmap]
    rw [List.map_cons, List.sum_cons] at hbudget
    have hcl : task.1.2.length = comp.length := rfl
    omega

private lemma approxWF_validFor_of_nil {G : Graph} {st : ApproxTDState}
    (hwf : ApproxWF G st) (hnil : st.1.2 = []) :
    RawRTD.ValidFor G (4 * st.1.1.1.2 + 4) st.1.1.2 := by
  obtain ⟨_, _, hd1, hdlen, hp0, hplt, hbags, _, _, hcov, hedge, htop, _⟩ := hwf
  have hall_placed : ∀ v ∈ G.vertices, v ∈ st.1.1.2.2.flatten := fun v hv =>
    (hcov v hv).resolve_right fun ⟨_, ht, _⟩ => by rw [hnil] at ht; cases ht
  refine ⟨hd1, hdlen, hp0, hplt, hbags, fun v hv => ?_,
    fun u hu v hv hadj => hedge u (hall_placed u hu) v (hall_placed v hv) hadj,
    fun v hv => htop v (hall_placed v hv)⟩
  obtain ⟨B, hB, hvB⟩ := List.mem_flatten.mp (hall_placed v hv)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hB
  refine ⟨i, hi, ?_⟩
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma separator_step_wf {G : Graph} {k : ℕ} {d : RawRTD} {task : TDTask}
    {rest : List TDTask} {mask S' : List ℕ}
    (hwf : ApproxWF G ((((G, k), d), task :: rest), mask))
    (hbig : ¬ (task.2 ++ task.1.2).length ≤ 4 * k + 5)
    (hvsp : validSplit k (task.2 ++ task.1.2.take (3 * k + 4 - task.2.length)) mask = true)
    (hsep : findSmallSeparator G
      (sdiffList (task.2 ++ task.1.2)
        (ternaryPart (task.2 ++ task.1.2.take (3 * k + 4 - task.2.length)) mask 0))
      (ternaryPart (task.2 ++ task.1.2.take (3 * k + 4 - task.2.length)) mask 1)
      (ternaryPart (task.2 ++ task.1.2.take (3 * k + 4 - task.2.length)) mask 2)
      (k + 1 - (ternaryPart (task.2 ++ task.1.2.take (3 * k + 4 - task.2.length)) mask 0).length) =
      some S') :
    let X := task.2 ++ task.1.2.take (3 * k + 4 - task.2.length)
    let out := emitBag G d task.1.1 task.1.2 (X ++ S') rest
    ApproxWF G ((((G, k), out.1), out.2), List.replicate (3 * k + 4) 0) ∧
      out.1.2.length = d.2.length + 1 := by
  set comp := task.1.2
  set iface := task.2
  set W := iface ++ comp
  set X := iface ++ comp.take (3 * k + 4 - iface.length)
  set X₀ := ternaryPart X mask 0
  set X₁ := ternaryPart X mask 1
  set X₂ := ternaryPart X mask 2
  have hmask : IsTernary mask (3 * k + 4) := hwf.2.1
  have ht0 := hwf.2.2.2.2.2.2.2.1 task List.mem_cons_self
  obtain ⟨hpIdx_lt, hcomp_nd, _, hcomp_sub, hiface_nd, hiface_len, hiface_bag, _⟩ := ht0
  have hdisj_ic : List.Disjoint iface comp := fun v hvi hvc =>
    (hcomp_sub v hvc).2 (getD_mem_flatten hpIdx_lt (hiface_bag v hvi))
  have hW_len : 4 * k + 5 < iface.length + comp.length := by
    have : 4 * k + 5 < (iface ++ comp).length := Nat.lt_of_not_ge hbig
    rwa [List.length_append] at this
  have hX_len : X.length = 3 * k + 4 := by
    have hil : iface.length ≤ 3 * k + 3 := hiface_len
    change (iface ++ comp.take (3 * k + 4 - iface.length)).length = 3 * k + 4
    rw [List.length_append, List.length_take]; omega
  have hX_nd : X.Nodup := by
    rw [List.nodup_append]
    exact ⟨hiface_nd, (List.take_sublist _ _).nodup hcomp_nd, fun a ha b hb he =>
      hdisj_ic ha (he ▸ List.mem_of_mem_take hb)⟩
  have hmask' : IsTernary mask X.length := hX_len.symm ▸ hmask
  have hsumX : X₀.length + X₁.length + X₂.length = X.length := sum_length_ternaryPart hmask'
  obtain ⟨hc0, hc1l, hc1h, hc2l, hc2h⟩ :
      X₀.length ≤ k + 1 ∧ 1 ≤ X₁.length ∧ X₁.length ≤ 2 * k + 2 ∧
        1 ≤ X₂.length ∧ X₂.length ≤ 2 * k + 2 := by
    simpa only [validSplit_eq_true_iff] using hvsp
  obtain ⟨hS_nd, hS_len, hS_sub, hS_sep⟩ := findSmallSeparator_sound G
    (ternaryPart_nodup hX_nd mask 1)
    (fun x hx1 hx2 => ternaryPart_disjoint hX_nd mask (by decide : 1 ≠ 2) hx1 hx2) hsep
  have hS_notX : ∀ v ∈ S', v ∈ W ∧ v ∉ X := by
    intro v hv
    obtain ⟨hvU, hv1, hv2⟩ := hS_sub v hv
    obtain ⟨hvW, hv0⟩ := mem_sdiffList.mp hvU
    exact ⟨hvW, fun hvX => ((mem_ternaryPart_partition hmask').mp hvX).elim hv0
      fun h => h.elim hv1 hv2⟩
  have hB_nd : (X ++ S').Nodup := by
    rw [List.nodup_append]
    exact ⟨hX_nd, hS_nd, fun a ha b hb he => (hS_notX b hb).2 (he ▸ ha)⟩
  have hB_len : (X ++ S').length ≤ 4 * k + 5 := by
    rw [List.length_append, hX_len]; omega
  have hiface_sub : ∀ v ∈ iface, v ∈ X ++ S' :=
    fun v hv => List.mem_append_left _ (List.mem_append_left _ hv)
  have hB_sub : ∀ v ∈ X ++ S', v ∈ iface ∨ v ∈ comp := by
    intro v hv
    rcases List.mem_append.mp hv with hvX | hvS
    · exact (List.mem_append.mp hvX).imp_right List.mem_of_mem_take
    · exact List.mem_append.mp (hS_notX v hvS).1
  have hB_eat : ∃ v ∈ comp, v ∈ X ++ S' := by
    have hpos : 0 < (comp.take (3 * k + 4 - iface.length)).length := by
      rw [List.length_take]
      have : iface.length ≤ 3 * k + 3 := hiface_len
      omega
    obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_length_pos hpos
    exact ⟨v₀, List.mem_of_mem_take hv₀, List.mem_append_left _ (List.mem_append_right _ hv₀)⟩
  refine approxWF_emitBag hwf hB_nd hB_len hiface_sub hB_sub hB_eat fun C hC => ?_
  classical
  obtain ⟨hcb, _, _, hcreach, _⟩ := graphComponents_spec G (sdiffList comp (X ++ S'))
  have hCU := (hcb C hC).2.2
  -- `C` lies inside `(W \ X₀) \ S'`, so `neighborsIn G C (X ++ S')` misses `X₁` or misses `X₂`.
  have hmiss : (∀ u ∈ X₁, u ∉ neighborsIn G C (X ++ S')) ∨
      (∀ u ∈ X₂, u ∉ neighborsIn G C (X ++ S')) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨u₁, hu₁X, hu₁N⟩, ⟨u₂, hu₂X, hu₂N⟩⟩ := hboth
    obtain ⟨_, x₁, hx₁C, hadj₁⟩ := mem_neighborsIn.mp hu₁N
    obtain ⟨_, x₂, hx₂C, hadj₂⟩ := mem_neighborsIn.mp hu₂N
    obtain ⟨hx₁s, hx₂s, hrx⟩ := hcreach C hC x₁ hx₁C x₂ hx₂C
    let Uset : Set ℕ := {v | v ∈ sdiffList W X₀} \ {v | v ∈ S'}
    have hsubU : ∀ z ∈ sdiffList comp (X ++ S'), z ∈ Uset := by
      intro z hz
      obtain ⟨hzc, hzB⟩ := mem_sdiffList.mp hz
      refine ⟨mem_sdiffList.mpr ⟨List.mem_append_right _ hzc,
        fun hz0 => hzB (List.mem_append_left _ (mem_ternaryPart_sub hz0))⟩,
        fun hzS => hzB (List.mem_append_right _ hzS)⟩
    have hX_in_W : ∀ z ∈ X, z ∈ W := fun z hz =>
      (List.mem_append.mp hz).elim (List.mem_append_left _)
        (fun h => List.mem_append_right _ (List.mem_of_mem_take h))
    have hu₁U : u₁ ∈ Uset :=
      ⟨mem_sdiffList.mpr ⟨hX_in_W u₁ (mem_ternaryPart_sub hu₁X),
        fun h0 => ternaryPart_disjoint hX_nd mask (by decide : 0 ≠ 1) h0 hu₁X⟩,
        fun hS => (hS_notX u₁ hS).2 (mem_ternaryPart_sub hu₁X)⟩
    have hu₂U : u₂ ∈ Uset :=
      ⟨mem_sdiffList.mpr ⟨hX_in_W u₂ (mem_ternaryPart_sub hu₂X),
        fun h0 => ternaryPart_disjoint hX_nd mask (by decide : 0 ≠ 2) h0 hu₂X⟩,
        fun hS => (hS_notX u₂ hS).2 (mem_ternaryPart_sub hu₂X)⟩
    let hom : G.toSimpleGraph.induce {z | z ∈ sdiffList comp (X ++ S')} →g
        G.toSimpleGraph.induce Uset :=
      { toFun := fun z => ⟨z.1, hsubU z.1 z.2⟩, map_rel' := fun h => h }
    have hr12 : (G.toSimpleGraph.induce Uset).Reachable ⟨u₁, hu₁U⟩ ⟨u₂, hu₂U⟩ := by
      have ha1 : (G.toSimpleGraph.induce Uset).Adj ⟨u₁, hu₁U⟩ (hom ⟨x₁, hx₁s⟩) := hadj₁.symm
      have ha2 : (G.toSimpleGraph.induce Uset).Adj (hom ⟨x₂, hx₂s⟩) ⟨u₂, hu₂U⟩ := hadj₂
      exact ha1.reachable.trans ((hrx.map hom).trans ha2.reachable)
    exact hS_sep u₁ hu₁U hu₁X u₂ hu₂U hu₂X hr12
  rcases hmiss with hm1 | hm2
  · have hsub : (neighborsIn G C (X ++ S')).toFinset ⊆ (X ++ S').toFinset \ X₁.toFinset := by
      intro z hz
      have hz' := List.mem_toFinset.mp hz
      exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (mem_neighborsIn.mp hz').1,
        fun h1 => hm1 z (List.mem_toFinset.mp h1) hz'⟩
    have hX1_sub : X₁.toFinset ⊆ (X ++ S').toFinset := fun z hz =>
      List.mem_toFinset.mpr (List.mem_append_left _ (mem_ternaryPart_sub (List.mem_toFinset.mp hz)))
    have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_sdiff_of_subset hX1_sub)
    rw [List.toFinset_card_of_nodup (nodup_neighborsIn G C hB_nd),
      List.toFinset_card_of_nodup hB_nd,
      List.toFinset_card_of_nodup (ternaryPart_nodup hX_nd mask 1),
      List.length_append] at hc
    change (neighborsIn G C (X ++ S')).length ≤ X.length + S'.length - X₁.length at hc
    have hSl : S'.length ≤ k + 1 - X₀.length := hS_len
    omega
  · have hsub : (neighborsIn G C (X ++ S')).toFinset ⊆ (X ++ S').toFinset \ X₂.toFinset := by
      intro z hz
      have hz' := List.mem_toFinset.mp hz
      exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (mem_neighborsIn.mp hz').1,
        fun h2 => hm2 z (List.mem_toFinset.mp h2) hz'⟩
    have hX2_sub : X₂.toFinset ⊆ (X ++ S').toFinset := fun z hz =>
      List.mem_toFinset.mpr (List.mem_append_left _ (mem_ternaryPart_sub (List.mem_toFinset.mp hz)))
    have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_sdiff_of_subset hX2_sub)
    rw [List.toFinset_card_of_nodup (nodup_neighborsIn G C hB_nd),
      List.toFinset_card_of_nodup hB_nd,
      List.toFinset_card_of_nodup (ternaryPart_nodup hX_nd mask 2),
      List.length_append] at hc
    change (neighborsIn G C (X ++ S')).length ≤ X.length + S'.length - X₂.length at hc
    have hSl : S'.length ≤ k + 1 - X₀.length := hS_len
    omega

/-- Completeness of a single split search: when `G.induced.treewidth ≤ k` and a valid worklist
task has `|iface ++ comp| > 4 k + 5`, some ternary mask of length `3 k + 4` passes `validSplit`
and makes `findSmallSeparator` return `some S'`. -/
private lemma exists_good_mask {G : Graph} {k : ℕ} {d : RawRTD} {task : TDTask}
    {rest : List TDTask} {mask0 : List ℕ}
    (hwf : ApproxWF G ((((G, k), d), task :: rest), mask0))
    (htw : G.induced.treewidth ≤ k)
    (hbig : ¬ (task.2 ++ task.1.2).length ≤ 4 * k + 5) :
    let W := task.2 ++ task.1.2
    let X := task.2 ++ task.1.2.take (3 * k + 4 - task.2.length)
    ∃ m : List ℕ, IsTernary m (3 * k + 4) ∧ validSplit k X m = true ∧
      (findSmallSeparator G (sdiffList W (ternaryPart X m 0))
        (ternaryPart X m 1) (ternaryPart X m 2)
        (k + 1 - (ternaryPart X m 0).length)).isSome = true := by
  classical
  set comp := task.1.2
  set iface := task.2
  set W := iface ++ comp
  set X := iface ++ comp.take (3 * k + 4 - iface.length)
  have ht0 := hwf.2.2.2.2.2.2.2.1 task List.mem_cons_self
  obtain ⟨hpIdx_lt, hcomp_nd, _, hcomp_sub, hiface_nd, hiface_len, hiface_bag, _⟩ := ht0
  have hdisj_ic : List.Disjoint iface comp := fun v hvi hvc =>
    (hcomp_sub v hvc).2 (getD_mem_flatten hpIdx_lt (hiface_bag v hvi))
  have hW_nd : W.Nodup := List.nodup_append.mpr
    ⟨hiface_nd, hcomp_nd, fun a ha b hb he => hdisj_ic ha (he ▸ hb)⟩
  have hX_len : X.length = 3 * k + 4 := by
    have hW_gt : 4 * k + 5 < iface.length + comp.length := by
      have : 4 * k + 5 < (iface ++ comp).length := Nat.lt_of_not_ge hbig
      rwa [List.length_append] at this
    have hil : iface.length ≤ 3 * k + 3 := hiface_len
    change (iface ++ comp.take (3 * k + 4 - iface.length)).length = 3 * k + 4
    rw [List.length_append, List.length_take]; omega
  have hX_nd : X.Nodup := List.nodup_append.mpr
    ⟨hiface_nd, (List.take_sublist _ _).nodup hcomp_nd,
      fun a ha b hb he => hdisj_ic ha (he ▸ List.mem_of_mem_take hb)⟩
  have hpbag_mem : d.2.getD task.1.1 [] ∈ d.2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpIdx_lt, Option.getD_some]
    exact List.getElem_mem hpIdx_lt
  have hW_V : ∀ v ∈ W, v ∈ G.vertices := fun v hv =>
    (List.mem_append.mp hv).elim
      (fun hi => (hwf.2.2.2.2.2.2.1 _ hpbag_mem).2.2 v (hiface_bag v hi))
      (fun hc => (hcomp_sub v hc).1)
  have hX_W : ∀ v ∈ X, v ∈ W := fun v hv =>
    List.mem_append.mpr ((List.mem_append.mp hv).imp_right List.mem_of_mem_take)
  let Wf : Finset {v // v ∈ G.vertices} := (liftVertList G W hW_V).toFinset
  let Xf : Finset {v // v ∈ G.vertices} :=
    (liftVertList G X fun v hv => hW_V v (hX_W v hv)).toFinset
  have hXf_sub : Xf ⊆ Wf := fun u hu => List.mem_toFinset.mpr
    ((mem_liftVertList hW_V).mpr (hX_W u.1 ((mem_liftVertList _).mp (List.mem_toFinset.mp hu))))
  have hXf_card : Xf.card = 3 * k + 4 := by
    rw [List.toFinset_card_of_nodup (nodup_liftVertList hX_nd _),
      ← List.length_map (f := Subtype.val), map_val_liftVertList, hX_len]
  obtain ⟨X₀f, X₁f, X₂f, Sf, hd01, hd02, hd12, hunion, hc0, hc1l, hc1h, hc2l, hc2h,
    hSf_sub, hSf_card, hsep⟩ :=
    exists_balanced_three_way_separator htw hXf_sub hXf_card
  let X₀s : Finset ℕ := X₀f.map ⟨Subtype.val, Subtype.val_injective⟩
  let X₁s : Finset ℕ := X₁f.map ⟨Subtype.val, Subtype.val_injective⟩
  let X₂s : Finset ℕ := X₂f.map ⟨Subtype.val, Subtype.val_injective⟩
  let Ts : Finset ℕ := Sf.map ⟨Subtype.val, Subtype.val_injective⟩
  let tagOf (x : ℕ) : ℕ := if x ∈ X₀s then 0 else if x ∈ X₁s then 1 else 2
  let m := X.map tagOf
  have hm : IsTernary m (3 * k + 4) :=
    ⟨by rw [List.length_map, hX_len], fun d hd => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd
      dsimp only [tagOf]; split_ifs <;> omega⟩
  have hmem_map_val : ∀ (F : Finset {v // v ∈ G.vertices}) (x : ℕ) (hxV : x ∈ G.vertices),
      x ∈ F.map ⟨Subtype.val, Subtype.val_injective⟩ ↔ (⟨x, hxV⟩ : {v // v ∈ G.vertices}) ∈ F :=
    fun F x hxV => ⟨fun h => by obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h; exact hu,
      fun h => Finset.mem_map.mpr ⟨⟨x, hxV⟩, h, rfl⟩⟩
  have hX_part : ∀ x ∈ X, (x ∈ X₀s ∧ x ∉ X₁s ∧ x ∉ X₂s) ∨
      (x ∉ X₀s ∧ x ∈ X₁s ∧ x ∉ X₂s) ∨ (x ∉ X₀s ∧ x ∉ X₁s ∧ x ∈ X₂s) := by
    intro x hx
    have hxV : x ∈ G.vertices := hW_V x (hX_W x hx)
    have hxf : (⟨x, hxV⟩ : {v // v ∈ G.vertices}) ∈ Xf :=
      List.mem_toFinset.mpr ((mem_liftVertList _).mpr hx)
    rw [← hunion, Finset.mem_union, Finset.mem_union] at hxf
    rw [hmem_map_val X₀f x hxV, hmem_map_val X₁f x hxV, hmem_map_val X₂f x hxV]
    rcases hxf with (h0 | h1) | h2
    · exact Or.inl ⟨h0, Finset.disjoint_left.mp hd01 h0, Finset.disjoint_left.mp hd02 h0⟩
    · exact Or.inr (Or.inl ⟨Finset.disjoint_right.mp hd01 h1, h1, Finset.disjoint_left.mp hd12 h1⟩)
    · exact Or.inr (Or.inr
        ⟨Finset.disjoint_right.mp hd02 h2, Finset.disjoint_right.mp hd12 h2, h2⟩)
  have hsubX : ∀ {F : Finset {v // v ∈ G.vertices}}, F ⊆ Xf →
      ∀ x ∈ F.map ⟨Subtype.val, Subtype.val_injective⟩, x ∈ X := by
    intro F hF x hx
    obtain ⟨u, huF, rfl⟩ := Finset.mem_map.mp hx
    exact (mem_liftVertList _).mp (List.mem_toFinset.mp (hF huF))
  have hp0_tf : (ternaryPart X m 0).toFinset = X₀s := by
    rw [ternaryPart_map_filter]; ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, tagOf]
    constructor
    · rintro ⟨_, h⟩
      by_cases h0 : x ∈ X₀s
      · exact h0
      · by_cases h1 : x ∈ X₁s <;> simp [h0, h1] at h
    · intro h0
      exact ⟨hsubX (fun _ h => hunion ▸ Finset.mem_union_left _ (Finset.mem_union_left _ h)) x h0,
        by simp [h0]⟩
  have hp1_tf : (ternaryPart X m 1).toFinset = X₁s := by
    rw [ternaryPart_map_filter]; ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, tagOf]
    constructor
    · rintro ⟨_, h⟩
      by_cases h0 : x ∈ X₀s
      · simp [h0] at h
      · by_cases h1 : x ∈ X₁s
        · exact h1
        · simp [h0, h1] at h
    · intro h1
      have hx : x ∈ X :=
        hsubX (fun _ h => hunion ▸ Finset.mem_union_left _ (Finset.mem_union_right _ h)) x h1
      have hn0 : x ∉ X₀s := by rcases hX_part x hx with h | h | h <;> tauto
      exact ⟨hx, by simp [hn0, h1]⟩
  have hp2_tf : (ternaryPart X m 2).toFinset = X₂s := by
    rw [ternaryPart_map_filter]; ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, tagOf]
    constructor
    · rintro ⟨hx, h⟩
      by_cases h0 : x ∈ X₀s
      · simp [h0] at h
      · by_cases h1 : x ∈ X₁s
        · simp [h0, h1] at h
        · rcases hX_part x hx with hp | hp | hp <;> tauto
    · intro h2
      have hx : x ∈ X := hsubX (fun _ h => hunion ▸ Finset.mem_union_right _ h) x h2
      have hn : x ∉ X₀s ∧ x ∉ X₁s := by rcases hX_part x hx with h | h | h <;> tauto
      exact ⟨hx, by simp [hn.1, hn.2]⟩
  have hlen0 : (ternaryPart X m 0).length = X₀f.card := by
    rw [← List.toFinset_card_of_nodup (ternaryPart_nodup hX_nd m 0), hp0_tf, Finset.card_map]
  have hlen1 : (ternaryPart X m 1).length = X₁f.card := by
    rw [← List.toFinset_card_of_nodup (ternaryPart_nodup hX_nd m 1), hp1_tf, Finset.card_map]
  have hlen2 : (ternaryPart X m 2).length = X₂f.card := by
    rw [← List.toFinset_card_of_nodup (ternaryPart_nodup hX_nd m 2), hp2_tf, Finset.card_map]
  have hvsp : validSplit k X m = true := by
    rw [validSplit_eq_true_iff, hlen0, hlen1, hlen2]
    exact ⟨hc0, hc1l, hc1h, hc2l, hc2h⟩
  refine ⟨m, hm, hvsp, ?_⟩
  set P₀ := ternaryPart X m 0
  set P₁ := ternaryPart X m 1
  set P₂ := ternaryPart X m 2
  obtain ⟨S, hS⟩ := findSmallSeparator_complete G
    (ternaryPart_nodup hX_nd m 1)
    (fun x hx => mem_sdiffList.mpr ⟨hX_W x (mem_ternaryPart_sub hx),
      fun h0 => ternaryPart_disjoint hX_nd m (by decide : 0 ≠ 1) h0 hx⟩)
    (fun x hx => mem_sdiffList.mpr ⟨hX_W x (mem_ternaryPart_sub hx),
      fun h0 => ternaryPart_disjoint hX_nd m (by decide : 0 ≠ 2) h0 hx⟩)
    (T := Ts)
    (fun v hv => by
      obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨huW, huX⟩ := Finset.mem_sdiff.mp (hSf_sub huS)
      have hvW : u.1 ∈ W := (mem_liftVertList _).mp (List.mem_toFinset.mp huW)
      have hvnotX : u.1 ∉ X := fun h => huX (List.mem_toFinset.mpr ((mem_liftVertList _).mpr h))
      exact ⟨mem_sdiffList.mpr ⟨hvW, fun h0 => hvnotX (mem_ternaryPart_sub h0)⟩,
        fun h1 => hvnotX (mem_ternaryPart_sub h1), fun h2 => hvnotX (mem_ternaryPart_sub h2)⟩)
    (b := k + 1 - P₀.length)
    (by rw [Finset.card_map]; change Sf.card ≤ k + 1 - (ternaryPart X m 0).length
        rw [hlen0]; exact hSf_card)
    (fun u₁ hu₁ h1 u₂ hu₂ h2 hreach => by
      let Wsub : Set {v // v ∈ G.vertices} := (Wf : Set _) \ ((X₀f ∪ Sf : Finset _) : Set _)
      have hlift : ∀ z ∈ ({w : ℕ | w ∈ sdiffList W P₀} : Set ℕ) \ (Ts : Set ℕ),
          ∃ hzV : z ∈ G.vertices, (⟨z, hzV⟩ : {v // v ∈ G.vertices}) ∈ Wsub := by
        intro z ⟨hzs, hzT⟩
        obtain ⟨hzW, hz0⟩ := mem_sdiffList.mp hzs
        have hzV := hW_V z hzW
        refine ⟨hzV, List.mem_toFinset.mpr ((mem_liftVertList _).mpr hzW), fun hmem => ?_⟩
        rcases Finset.mem_union.mp hmem with h0 | hS'
        · exact hz0 (List.mem_toFinset.mp (hp0_tf ▸ Finset.mem_map_of_mem _ h0))
        · exact hzT (Finset.mem_map_of_mem _ hS')
      let hom : G.toSimpleGraph.induce ({w : ℕ | w ∈ sdiffList W P₀} \ (Ts : Set ℕ)) →g
          G.induced.induce Wsub :=
        { toFun := fun z => ⟨⟨z.1, (hlift z.1 z.2).1⟩, (hlift z.1 z.2).2⟩
          map_rel' := fun h => h }
      have hu₁' : (⟨u₁, (hlift u₁ hu₁).1⟩ : {v // v ∈ G.vertices}) ∈ X₁f :=
        (hmem_map_val X₁f u₁ _).mp (show u₁ ∈ X₁s from hp1_tf ▸ List.mem_toFinset.mpr h1)
      have hu₂' : (⟨u₂, (hlift u₂ hu₂).1⟩ : {v // v ∈ G.vertices}) ∈ X₂f :=
        (hmem_map_val X₂f u₂ _).mp (show u₂ ∈ X₂s from hp2_tf ▸ List.mem_toFinset.mpr h2)
      exact hsep _ (hlift u₁ hu₁).2 hu₁' _ (hlift u₂ hu₂).2 hu₂' (hreach.map hom))
  rw [hS]; rfl

/-- `NoGoodBefore G st`: when `st` is searching ternary masks for a large head task, no mask of
strictly smaller `ternaryVal` could have yielded a valid balanced separator. -/
private def NoGoodBefore (G : Graph) (st : ApproxTDState) : Prop :=
  let k := st.1.1.1.2
  match st.1.2 with
  | [] => True
  | task :: _ =>
    let W := task.2 ++ task.1.2
    let X := task.2 ++ task.1.2.take (3 * k + 4 - task.2.length)
    W.length ≤ 4 * k + 5 ∨
      ∀ m : List ℕ, IsTernary m (3 * k + 4) → ternaryVal m < ternaryVal st.2 →
        ¬ (validSplit k X m = true ∧
          (findSmallSeparator G (sdiffList W (ternaryPart X m 0))
            (ternaryPart X m 1) (ternaryPart X m 2)
            (k + 1 - (ternaryPart X m 0).length)).isSome = true)

private lemma noGoodBefore_of_val_zero {G : Graph} {st : ApproxTDState}
    (h0 : ternaryVal st.2 = 0) : NoGoodBefore G st := by
  unfold NoGoodBefore
  cases st.1.2 with
  | nil => trivial
  | cons task _ => exact Or.inr fun _ _ hlt => by omega

/-- Option-lifted step function for `iterateWhile`. -/
@[expose] def approxTDStepOpt (o : Option ApproxTDState) : Option ApproxTDState :=
  o.bind approxTDStep

@[fun_prop]
lemma computableInPolyTime_approxTDStepOpt :
    ComputableInPolyTime approxTDStepOpt
      (encOption encApproxTDState) (encOption encApproxTDState) := by
  have heq : approxTDStepOpt = fun o => o.elim none approxTDStep := by
    funext o; cases o <;> rfl
  rw [heq]
  have hr := id' (encIn := encPair (encOption encApproxTDState) encApproxTDState)
  exact optionElimWithInput id' (const none) (computableInPolyTime_approxTDStep.comp hr.snd')

/-- Single-phase execution at candidate width `k`: starting from `initApproxTDAt G k`, within at
most `(n + 1) * 3 ^ (3 k + 4)` steps `approxTDStepOpt` either completes a valid decomposition at
`k` or restarts at `initApproxTDAt G (k + 1)`; moreover, when `G.induced.treewidth ≤ k`, it
necessarily completes at `k`. -/
private lemma approxTD_run_phase (G : Graph) (k : ℕ) :
    ∃ r ≤ (G.distinctVertices.length + 1) * 3 ^ (3 * k + 4),
      (∀ i ≤ r, ∃ s, approxTDStepOpt^[i] (some (initApproxTDAt G k)) = some s ∧
        ApproxWF G s ∧ s.1.1.1.2 ≤ k + 1) ∧
      ((∃ fin, approxTDStepOpt^[r] (some (initApproxTDAt G k)) = some fin ∧
          ApproxWF G fin ∧ fin.1.1.1.2 = k ∧ approxTDStep fin = none) ∨
        (k < G.induced.treewidth ∧ 1 ≤ r ∧
          approxTDStepOpt^[r] (some (initApproxTDAt G k)) = some (initApproxTDAt G (k + 1)))) := by
  let pot (st : ApproxTDState) : ℕ :=
    (G.distinctVertices.length - (st.1.1.2.2.length - 1)) * 3 ^ (3 * k + 4) +
      (3 ^ (3 * k + 4) - ternaryVal st.2)
  have hgo : ∀ (fuel : ℕ) (st : ApproxTDState),
      ApproxWF G st → NoGoodBefore G st → st.1.1.1.2 = k → pot st ≤ fuel →
      ∃ r ≤ fuel,
        (∀ i ≤ r, ∃ s, approxTDStepOpt^[i] (some st) = some s ∧
          ApproxWF G s ∧ s.1.1.1.2 ≤ k + 1) ∧
        ((∃ fin, approxTDStepOpt^[r] (some st) = some fin ∧
            ApproxWF G fin ∧ fin.1.1.1.2 = k ∧ approxTDStep fin = none) ∨
          (k < G.induced.treewidth ∧ 1 ≤ r ∧
            approxTDStepOpt^[r] (some st) = some (initApproxTDAt G (k + 1)))) := by
    intro fuel
    induction fuel using Nat.strong_induction_on with
    | ind fuel ih =>
      intro st hwf hng hk hfuel
      have hk_le : k ≤ k + 1 := Nat.le_succ k
      rcases hwork : st.1.2 with _ | ⟨task, rest⟩
      · refine ⟨0, Nat.zero_le _, fun i hi => ?_,
          Or.inl ⟨st, rfl, hwf, hk, by simp [approxTDStep, hwork]⟩⟩
        obtain rfl : i = 0 := by omega
        exact ⟨st, rfl, hwf, hk ▸ hk_le⟩
      · have hst_eq : st = ((((G, k), st.1.1.2), task :: rest), st.2) := by
          rcases st with ⟨⟨⟨⟨G', k'⟩, d⟩, w⟩, m⟩
          have hG : G' = G := hwf.1
          dsimp only at hk hwork; subst hG hk hwork; rfl
        have hwf' : ApproxWF G ((((G, k), st.1.1.2), task :: rest), st.2) := hst_eq ▸ hwf
        have hd_ge1 : 1 ≤ st.1.1.2.2.length := hwf'.2.2.1
        have hd_lt : st.1.1.2.2.length ≤ G.distinctVertices.length := by
          have hb := hwf'.2.2.2.2.2.2.2.2.2.2.2.2
          have hpos : 0 < task.1.2.length :=
            List.length_pos_iff.mpr (hwf'.2.2.2.2.2.2.2.1 task List.mem_cons_self).2.2.1
          simp only [List.map_cons, List.sum_cons] at hb; omega
        have hm_lt : ternaryVal st.2 < 3 ^ (3 * k + 4) := ternaryVal_lt hwf'.2.1
        have hcont : ∀ st', approxTDStep st = some st' →
            ApproxWF G st' → NoGoodBefore G st' → st'.1.1.1.2 = k → pot st' < pot st →
            ∃ r ≤ fuel,
              (∀ i ≤ r, ∃ s, approxTDStepOpt^[i] (some st) = some s ∧
                ApproxWF G s ∧ s.1.1.1.2 ≤ k + 1) ∧
              ((∃ fin, approxTDStepOpt^[r] (some st) = some fin ∧
                  ApproxWF G fin ∧ fin.1.1.1.2 = k ∧ approxTDStep fin = none) ∨
                (k < G.induced.treewidth ∧ 1 ≤ r ∧
                  approxTDStepOpt^[r] (some st) = some (initApproxTDAt G (k + 1)))) := by
          intro st' hstep hwf1 hng1 hk1 hlt
          obtain ⟨r', hr', hall, hout⟩ :=
            ih (fuel - 1) (by omega) st' hwf1 hng1 hk1 (by omega)
          have hit : ∀ j, approxTDStepOpt^[j + 1] (some st) = approxTDStepOpt^[j] (some st') := by
            intro j; rw [Function.iterate_succ_apply]; simp [approxTDStepOpt, hstep]
          refine ⟨r' + 1, by omega, fun i hi => ?_, ?_⟩
          · rcases i with _ | j
            · exact ⟨st, rfl, hwf, hk ▸ hk_le⟩
            · rw [hit]; exact hall j (by omega)
          · rcases hout with ⟨fin, hf1, hf2, hf3, hf4⟩ | ⟨hktw, _, hinit⟩
            · exact Or.inl ⟨fin, by rw [hit, hf1], hf2, hf3, hf4⟩
            · exact Or.inr ⟨hktw, by omega, by rw [hit, hinit]⟩
        have hpot_emit : ∀ st' : ApproxTDState,
            st'.1.1.2.2.length = st.1.1.2.2.length + 1 →
            st'.2 = List.replicate (3 * k + 4) 0 → pot st' < pot st := by
          intro st' hlen1 hm1
          dsimp only [pot]
          rw [hlen1, hm1, ternaryVal_replicate_zero, Nat.sub_zero]
          have hsub : G.distinctVertices.length - (st.1.1.2.2.length + 1 - 1) + 1 =
              G.distinctVertices.length - (st.1.1.2.2.length - 1) := by omega
          have hmul : (G.distinctVertices.length - (st.1.1.2.2.length + 1 - 1)) * 3 ^ (3 * k + 4) +
              3 ^ (3 * k + 4) =
              (G.distinctVertices.length - (st.1.1.2.2.length - 1)) * 3 ^ (3 * k + 4) := by
            rw [← Nat.add_one_mul, hsub]
          omega
        by_cases hleaf : (task.2 ++ task.1.2).length ≤ 4 * k + 5
        · have hstep : approxTDStep st =
              some ((((G, k), (emitBag G st.1.1.2 task.1.1 task.1.2 (task.2 ++ task.1.2) rest).1),
                (emitBag G st.1.1.2 task.1.1 task.1.2 (task.2 ++ task.1.2) rest).2),
                List.replicate (3 * k + 4) 0) := by
            rw [hst_eq]; simp only [approxTDStep, decide_eq_true hleaf, ↓reduceIte]
          have ht0 := hwf'.2.2.2.2.2.2.2.1 task List.mem_cons_self
          have hdisj : List.Disjoint task.2 task.1.2 := fun v hvi hvc =>
            (ht0.2.2.2.1 v hvc).2 (getD_mem_flatten ht0.1 (ht0.2.2.2.2.2.2.1 v hvi))
          have hW_nd : (task.2 ++ task.1.2).Nodup := List.nodup_append.mpr
            ⟨ht0.2.2.2.2.1, ht0.2.1, fun a ha b hb he => hdisj ha (he ▸ hb)⟩
          obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil task.1.2 ht0.2.2.1
          have hnil_sd : sdiffList task.1.2 (task.2 ++ task.1.2) = [] :=
            List.filter_eq_nil_iff.mpr fun v hv => by simp [hv]
          obtain ⟨hwf1, hlen1⟩ := approxWF_emitBag hwf' hW_nd hleaf
            (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append.mp h)
            ⟨v₀, hv₀, List.mem_append_right _ hv₀⟩
            (fun C hC => by rw [hnil_sd] at hC; simp [graphComponents_nil] at hC)
          exact hcont _ hstep hwf1 (noGoodBefore_of_val_zero (ternaryVal_replicate_zero _))
            rfl (hpot_emit _ hlen1 rfl)
        · set X := task.2 ++ task.1.2.take (3 * k + 4 - task.2.length)
          set trySep : Option (List ℕ) :=
            if validSplit k X st.2 then
              findSmallSeparator G (sdiffList (task.2 ++ task.1.2) (ternaryPart X st.2 0))
                (ternaryPart X st.2 1) (ternaryPart X st.2 2)
                (k + 1 - (ternaryPart X st.2 0).length)
            else none
          have hng_prev : ∀ m : List ℕ, IsTernary m (3 * k + 4) → ternaryVal m < ternaryVal st.2 →
              ¬ (validSplit k X m = true ∧
                (findSmallSeparator G (sdiffList (task.2 ++ task.1.2) (ternaryPart X m 0))
                  (ternaryPart X m 1) (ternaryPart X m 2)
                  (k + 1 - (ternaryPart X m 0).length)).isSome = true) := by
            rw [hst_eq] at hng; exact hng.resolve_left hleaf
          cases hts : trySep with
          | some S' =>
            have hvsp : validSplit k X st.2 = true := by
              by_contra hn; simp [trySep, hn] at hts
            have hsep : findSmallSeparator G
                (sdiffList (task.2 ++ task.1.2) (ternaryPart X st.2 0))
                (ternaryPart X st.2 1) (ternaryPart X st.2 2)
                (k + 1 - (ternaryPart X st.2 0).length) = some S' := by
              simpa [trySep, hvsp] using hts
            obtain ⟨hwf1, hlen1⟩ := separator_step_wf hwf' hleaf hvsp hsep
            have hstep : approxTDStep st =
                some ((((G, k), (emitBag G st.1.1.2 task.1.1 task.1.2 (X ++ S') rest).1),
                  (emitBag G st.1.1.2 task.1.1 task.1.2 (X ++ S') rest).2),
                  List.replicate (3 * k + 4) 0) := by
              rw [hst_eq]
              simp only [approxTDStep, decide_eq_false hleaf, Bool.false_eq_true, ↓reduceIte]
              change (match trySep with | some S'' => _ | none => _) = _
              rw [hts]
            exact hcont _ hstep hwf1 (noGoodBefore_of_val_zero (ternaryVal_replicate_zero _))
              rfl (hpot_emit _ hlen1 rfl)
          | none =>
            have hcur_bad : ¬ (validSplit k X st.2 = true ∧
                (findSmallSeparator G (sdiffList (task.2 ++ task.1.2) (ternaryPart X st.2 0))
                  (ternaryPart X st.2 1) (ternaryPart X st.2 2)
                  (k + 1 - (ternaryPart X st.2 0).length)).isSome = true) := by
              rintro ⟨hv, hs⟩; simp [trySep, hv] at hts; simp [hts] at hs
            cases hcarry : (incTernary st.2).2 with
            | false =>
              obtain ⟨ht', hval⟩ := incTernary_spec hwf'.2.1
              simp only [hcarry, Bool.false_eq_true, ↓reduceIte, add_zero] at hval
              have hstep : approxTDStep st =
                  some ((((G, k), st.1.1.2), task :: rest), (incTernary st.2).1) := by
                rw [hst_eq]
                simp only [approxTDStep, decide_eq_false hleaf, Bool.false_eq_true, ↓reduceIte]
                change (match trySep with | some S'' => _ | none => _) = _
                rw [hts]; simp [hcarry]
              have hng1 : NoGoodBefore G
                  ((((G, k), st.1.1.2), task :: rest), (incTernary st.2).1) := by
                refine Or.inr fun m hm hlt => ?_
                rw [hval] at hlt
                rcases lt_or_eq_of_le (Nat.le_pred_of_lt hlt) with hlt' | heq
                · exact hng_prev m hm hlt'
                · rw [ternaryVal_inj hm hwf'.2.1 heq]; exact hcur_bad
              exact hcont _ hstep ⟨rfl, ht', hwf'.2.2⟩ hng1 rfl (by dsimp only [pot]; omega)
            | true =>
              have hlast : ternaryVal st.2 + 1 = 3 ^ (3 * k + 4) :=
                (incTernary_carry_iff hwf'.2.1).mp hcarry
              have hktw : k < G.induced.treewidth := by
                by_contra hge
                obtain ⟨m, hm, hv, hs⟩ := exists_good_mask hwf' (by omega) hleaf
                have hmlt := ternaryVal_lt hm
                rcases lt_or_eq_of_le (show ternaryVal m ≤ ternaryVal st.2 by omega) with hl | he
                · exact hng_prev m hm hl ⟨hv, hs⟩
                · rw [ternaryVal_inj hm hwf'.2.1 he] at hv hs; exact hcur_bad ⟨hv, hs⟩
              have hstep : approxTDStep st = some (initApproxTDAt G (k + 1)) := by
                rw [hst_eq]
                simp only [approxTDStep, decide_eq_false hleaf, Bool.false_eq_true, ↓reduceIte]
                change (match trySep with | some S'' => _ | none => _) = _
                rw [hts]; simp [hcarry]
              have hpos_fuel : 1 ≤ fuel := by
                have hp : pot st ≤ fuel := hfuel
                dsimp only [pot] at hp; omega
              refine ⟨1, hpos_fuel, fun i hi => ?_,
                Or.inr ⟨hktw, le_rfl, by simp [approxTDStepOpt, hstep]⟩⟩
              rcases i with _ | _ | i
              · exact ⟨st, rfl, hwf, hk ▸ hk_le⟩
              · exact ⟨initApproxTDAt G (k + 1), by simp [approxTDStepOpt, hstep],
                  approxWF_initAt G (k + 1), le_rfl⟩
              · omega
  refine hgo ((G.distinctVertices.length + 1) * 3 ^ (3 * k + 4)) (initApproxTDAt G k)
    (approxWF_initAt G k) (noGoodBefore_of_val_zero (ternaryVal_replicate_zero _)) rfl ?_
  simp only [pot, initApproxTDAt, List.length_singleton, Nat.sub_self, ternaryVal_replicate_zero,
    Nat.sub_zero, Nat.add_one_mul]
  exact le_rfl

/-- The treewidth of `G.induced` is at most the number of distinct vertices of `G`. -/
lemma treewidth_induced_le_length_distinctVertices (G : Graph) :
    G.induced.treewidth ≤ G.distinctVertices.length := by
  classical
  have hcard : Fintype.card {v // v ∈ G.vertices} = G.distinctVertices.length := by
    rw [G.length_distinctVertices, ← Fintype.card_coe G.vertices.toFinset]
    exact Fintype.card_congr
      { toFun := fun u => ⟨u.1, List.mem_toFinset.mpr u.2⟩
        invFun := fun u => ⟨u.1, List.mem_toFinset.mp u.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let R : G.induced.RootedTreeDecomposition 0 :=
    { parent := fun _ => 0
      parent_zero := rfl
      parent_lt := fun i hi => absurd (Fin.eq_zero i) hi
      bag := fun _ => Finset.univ
      exists_mem_bag := fun v => ⟨0, Finset.mem_univ v⟩
      exists_adj_mem_bag := fun _ _ _ => ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩
      top_unique := fun _ i j _ _ _ _ => (Fin.eq_zero i).trans (Fin.eq_zero j).symm }
  refine (SimpleGraph.treewidth_le_width R.toTreeDecomposition).trans ?_
  rw [SimpleGraph.TreeDecomposition.width_le_iff,
    SimpleGraph.RootedTreeDecomposition.toTreeDecomposition_bag]
  intro _; simp [R, hcard]

/-- Polynomial encoded-size bound on every valid worklist state with `k ≤ |V(G)|`. -/
private lemma length_encApproxTDState_le {G : Graph} {st : ApproxTDState}
    (hwf : ApproxWF G st) (hk : st.1.1.1.2 ≤ G.distinctVertices.length) :
    (encOption encApproxTDState (some st)).length ≤ 128 * ((encGraph G).length + 1) ^ 3 := by
  rcases st with ⟨⟨⟨⟨G', k⟩, ⟨parents, bags⟩⟩, work⟩, mask⟩
  obtain ⟨heqG, hmask, hd1, hdlen, hp0, hplt, hbags, htasks, _, _, _, _, hbudget⟩ := hwf
  dsimp only at heqG hk hmask hd1 hdlen hp0 hplt hbags htasks hbudget
  subst G'
  set L := (encGraph G).length
  have hVL : (encList encNat G.vertices).length ≤ L := by
    have := encGraph_vertices_length_le G; omega
  have hV_len : G.distinctVertices.length ≤ L := by
    have hsub : G.distinctVertices.length ≤ G.vertices.length := by
      rw [Graph.length_distinctVertices]; exact List.toFinset_card_le G.vertices
    exact hsub.trans ((length_le_length_encList encNat G.vertices).trans hVL)
  have hsub_len : ∀ l : List ℕ, l.Nodup → (∀ v ∈ l, v ∈ G.vertices) →
      (encList encNat l).length ≤ L * (2 * L + 1) := by
    intro l hnd hsub
    have hl : l.length ≤ L := by
      classical
      calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ G.vertices.toFinset.card := Finset.card_le_card fun v hv =>
            List.mem_toFinset.mpr (hsub v (List.mem_toFinset.mp hv))
        _ = G.distinctVertices.length := G.length_distinctVertices.symm
        _ ≤ L := hV_len
    exact (length_encList_le encNat l fun v hv =>
      (length_le_encList_of_mem encNat (hsub v hv)).trans hVL).trans (Nat.mul_le_mul_right _ hl)
  have hbags_len : bags.length ≤ L + 1 := by omega
  have hp_enc : (encList encUnary parents).length ≤ (L + 1) * (2 * L + 1) := by
    refine (length_encList_le encUnary parents fun p hp => ?_).trans
      (Nat.mul_le_mul_right _ (hdlen ▸ hbags_len))
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hgd : parents.getD i 0 = parents[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    simp only [encUnary_apply, List.length_replicate]
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [← hgd, hp0]; omega
    · have := hplt i hpos (hdlen ▸ hi); rw [← hgd]; omega
  have hb_enc : (encList (encList encNat) bags).length ≤
      (L + 1) * (2 * (L * (2 * L + 1)) + 1) :=
    (length_encList_le (encList encNat) bags fun B hB =>
      hsub_len B (hbags B hB).1 (hbags B hB).2.2).trans (Nat.mul_le_mul_right _ hbags_len)
  have hwork_len : work.length ≤ L := by
    have h1 : ∀ ws : List TDTask, (∀ t ∈ ws, 1 ≤ t.1.2.length) →
        ws.length ≤ (ws.map fun t => t.1.2.length).sum := by
      intro ws; induction ws with
      | nil => intro _; simp
      | cons t ws ih =>
        intro hall
        have ht1 := hall t List.mem_cons_self
        have hws := ih fun s hs => hall s (List.mem_cons_of_mem _ hs)
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    have hw1 := h1 work fun t ht => List.length_pos_iff.mpr (htasks t ht).2.2.1
    omega
  have hw_enc : (encList encTDTask work).length ≤
      L * (2 * (6 * (L * (2 * L + 1)) + 4 * L + 6) + 1) := by
    refine (length_encList_le encTDTask work fun t ht => ?_).trans
      (Nat.mul_le_mul_right _ hwork_len)
    obtain ⟨hp_lt, hc_nd, _, hc_sub, hi_nd, _, hi_bag, _⟩ := htasks t ht
    have hc_b := hsub_len t.1.2 hc_nd fun v hv => (hc_sub v hv).1
    have hpbag_m : bags.getD t.1.1 [] ∈ bags := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt, Option.getD_some]
      exact List.getElem_mem hp_lt
    have hi_b := hsub_len t.2 hi_nd fun v hv => (hbags _ hpbag_m).2.2 v (hi_bag v hv)
    simp only [encTDTask, length_encPair, encUnary_apply, List.length_replicate]; omega
  have hm_enc : (encList encUnary mask).length ≤ (3 * L + 4) * 5 := by
    have hml : mask.length ≤ 3 * L + 4 := by rw [hmask.1]; have := hk.trans hV_len; omega
    refine (length_encList_le (b := 2) encUnary mask fun d hd => ?_).trans
      (Nat.mul_le_mul_right 5 hml)
    have := hmask.2 d hd; simp only [encUnary_apply, List.length_replicate]; omega
  have hk_L : k ≤ L := hk.trans hV_len
  simp only [encOption_some, List.length_cons, encApproxTDState, length_encPair, encUnary_apply,
    List.length_replicate]
  nlinarith

/-- **Main Termination, Approximation, Time, and Space Guarantee of `approxTDStep`**:
iterating `approxTDStepOpt` from `some (initApproxTD G)` terminates in
`r ≤ 128 * (n + 1) * 2 ^ (6 * tw)` steps with a valid width-`(4 * tw + 4)` `RawRTD` of
`G.induced` and polynomial intermediate encoded size `≤ 128 * (|encGraph G| + 1) ^ 3`. -/
theorem approxTD_terminates (G : Graph) :
    let tw := G.induced.treewidth
    let n := G.distinctVertices.length
    ∃ (r : ℕ) (fin : ApproxTDState),
      IsLeast {i : ℕ | encOption encApproxTDState
        (approxTDStepOpt^[i + 1] (some (initApproxTD G))) = []} r ∧
      approxTDStepOpt^[r] (some (initApproxTD G)) = some fin ∧
      fin.1.1.1.1 = G ∧
      fin.1.1.1.2 ≤ tw ∧
      fin.1.1.2.2.length ≤ n + 1 ∧
      RawRTD.ValidFor G (4 * tw + 4) fin.1.1.2 ∧
      r ≤ 128 * (n + 1) * 2 ^ (6 * tw) ∧
      (∀ i ≤ r, (encOption encApproxTDState
        (approxTDStepOpt^[i] (some (initApproxTD G)))).length ≤
        128 * ((encGraph G).length + 1) ^ 3) := by
  set tw := G.induced.treewidth
  set n := G.distinctVertices.length
  have htw_le_n : tw ≤ n := treewidth_induced_le_length_distinctVertices G
  -- Induct downward on `rem = tw - k` from `k = tw` to `k = 0`.
  have hfrom : ∀ rem k : ℕ, k + rem = tw →
      ∃ (r : ℕ) (fin : ApproxTDState),
        approxTDStepOpt^[r] (some (initApproxTDAt G k)) = some fin ∧
        ApproxWF G fin ∧ fin.1.1.1.2 ≤ tw ∧ approxTDStep fin = none ∧
        r ≤ (rem + 1) * ((n + 1) * 3 ^ (3 * tw + 4)) ∧
        (∀ i ≤ r, ∃ s, approxTDStepOpt^[i] (some (initApproxTDAt G k)) = some s ∧
          ApproxWF G s ∧ s.1.1.1.2 ≤ tw) := by
    intro rem
    induction rem with
    | zero =>
      intro k hk
      have hktw : k = tw := by omega
      obtain ⟨r, hr, hall, hout⟩ := approxTD_run_phase G k
      rcases hout with ⟨fin, hf1, hf2, hf3, hf4⟩ | ⟨hlt, _, _⟩
      · refine ⟨r, fin, hf1, hf2, by omega, hf4, by simpa [hktw] using hr, fun i hi => ?_⟩
        obtain ⟨s, hs1, hs2, _⟩ := hall i hi
        have hsk : s.1.1.1.2 ≤ tw := by
          have hmono : ∀ a b, a ≤ b → ∀ sa sb,
              approxTDStepOpt^[a] (some (initApproxTDAt G k)) = some sa →
              approxTDStepOpt^[b] (some (initApproxTDAt G k)) = some sb →
              sa.1.1.1.2 ≤ sb.1.1.1.2 := by
            intro a b hab
            obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
            induction c with
            | zero =>
              intro sa sb h1 h2; rw [Nat.add_zero, h1] at h2; injection h2 with h; rw [h]
            | succ c ihc =>
              intro sa sb h1 h2
              rw [← Nat.add_assoc, Function.iterate_succ_apply'] at h2
              cases hm : approxTDStepOpt^[a + c] (some (initApproxTDAt G k)) with
              | none => rw [hm] at h2; cases h2
              | some sm =>
                refine (ihc (Nat.le_add_right a c) sa sm h1 hm).trans ?_
                rw [hm] at h2
                change approxTDStep sm = some sb at h2
                rcases sm with ⟨⟨⟨⟨Gs, ks⟩, ds⟩, _ | ⟨t, rs⟩⟩, ms⟩
                · cases h2
                · unfold approxTDStep at h2
                  dsimp only at h2
                  by_cases hl : (t.2 ++ t.1.2).length ≤ 4 * ks + 5
                  · simp only [decide_eq_true hl, ↓reduceIte] at h2
                    injection h2 with h; rw [← h]
                  · simp only [decide_eq_false hl, Bool.false_eq_true, ↓reduceIte] at h2
                    let X := t.2 ++ t.1.2.take (3 * ks + 4 - t.2.length)
                    rcases hts : (if validSplit ks X ms then
                        findSmallSeparator Gs (sdiffList (t.2 ++ t.1.2) (ternaryPart X ms 0))
                          (ternaryPart X ms 1) (ternaryPart X ms 2)
                          (ks + 1 - (ternaryPart X ms 0).length)
                      else none) with _ | S'
                    · have h2' : (if (incTernary ms).2 then some (initApproxTDAt Gs (ks + 1))
                          else some ((((Gs, ks), ds), t :: rs), (incTernary ms).1)) = some sb := by
                        simpa [X, hts] using h2
                      split_ifs at h2'
                      · injection h2' with h; rw [← h]; exact Nat.le_succ ks
                      · injection h2' with h; rw [← h]
                    · have h2' : some ((((Gs, ks),
                          (emitBag Gs ds t.1.1 t.1.2 (X ++ S') rs).1),
                          (emitBag Gs ds t.1.1 t.1.2 (X ++ S') rs).2),
                          List.replicate (3 * ks + 4) 0) = some sb := by
                        simpa [X, hts] using h2
                      injection h2' with h; rw [← h]
          exact (hmono i r hi s fin hs1 hf1).trans (by omega)
        exact ⟨s, hs1, hs2, hsk⟩
      · omega
    | succ rem ih =>
      intro k hk
      obtain ⟨r₁, hr₁, hall₁, hout₁⟩ := approxTD_run_phase G k
      have hpow_mono : 3 ^ (3 * k + 4) ≤ 3 ^ (3 * tw + 4) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hr₁_tw : r₁ ≤ (n + 1) * 3 ^ (3 * tw + 4) :=
        hr₁.trans (Nat.mul_le_mul_left _ hpow_mono)
      rcases hout₁ with ⟨fin, hf1, hf2, hf3, hf4⟩ | ⟨_, _, hnext⟩
      · refine ⟨r₁, fin, hf1, hf2, by omega, hf4,
          hr₁_tw.trans (Nat.le_mul_of_pos_left _ (by omega)), fun i hi => ?_⟩
        obtain ⟨s, hs1, hs2, hsk⟩ := hall₁ i hi
        exact ⟨s, hs1, hs2, by omega⟩
      · obtain ⟨r₂, fin, hf1, hf2, hf3, hf4, hr₂, hall₂⟩ := ih (k + 1) (by omega)
        have hcomp : ∀ j, approxTDStepOpt^[r₁ + j] (some (initApproxTDAt G k)) =
            approxTDStepOpt^[j] (some (initApproxTDAt G (k + 1))) := by
          intro j; rw [Nat.add_comm, Function.iterate_add_apply, hnext]
        refine ⟨r₁ + r₂, fin, by rw [hcomp, hf1], hf2, hf3, hf4,
          by rw [Nat.succ_mul]; omega, fun i hi => ?_⟩
        rcases le_or_gt i r₁ with hle | hgt
        · obtain ⟨s, hs1, hs2, hsk⟩ := hall₁ i hle
          exact ⟨s, hs1, hs2, by omega⟩
        · rw [show i = r₁ + (i - r₁) by omega, hcomp]
          exact hall₂ (i - r₁) (by omega)
  obtain ⟨r, fin, hfin, hwf_fin, hk_fin, hnone, hr_bd, hall⟩ := hfrom tw 0 (Nat.zero_add tw)
  have hvalid_k : RawRTD.ValidFor G (4 * fin.1.1.1.2 + 4) fin.1.1.2 := by
    refine approxWF_validFor_of_nil hwf_fin ?_
    rcases fin with ⟨⟨⟨⟨Gf, kf⟩, df⟩, _ | ⟨t, rs⟩⟩, mf⟩
    · rfl
    · exfalso
      unfold approxTDStep at hnone
      dsimp only at hnone
      by_cases hl : (t.2 ++ t.1.2).length ≤ 4 * kf + 5
      · simp only [decide_eq_true hl, ↓reduceIte, reduceCtorEq] at hnone
      · simp only [decide_eq_false hl, Bool.false_eq_true, ↓reduceIte] at hnone
        let X := t.2 ++ t.1.2.take (3 * kf + 4 - t.2.length)
        rcases hts : (if validSplit kf X mf then
            findSmallSeparator Gf (sdiffList (t.2 ++ t.1.2) (ternaryPart X mf 0))
              (ternaryPart X mf 1) (ternaryPart X mf 2) (kf + 1 - (ternaryPart X mf 0).length)
          else none) with _ | S'
        · have hn' : (if (incTernary mf).2 then some (initApproxTDAt Gf (kf + 1))
              else some ((((Gf, kf), df), t :: rs), (incTernary mf).1)) = none := by
            simpa [X, hts] using hnone
          split_ifs at hn'
        · simp [X, hts] at hnone
  have hvalid_tw : RawRTD.ValidFor G (4 * tw + 4) fin.1.1.2 :=
    ⟨hvalid_k.1, hvalid_k.2.1, hvalid_k.2.2.1, hvalid_k.2.2.2.1,
      fun B hB => ⟨(hvalid_k.2.2.2.2.1 B hB).1,
        (hvalid_k.2.2.2.2.1 B hB).2.1.trans (by omega), (hvalid_k.2.2.2.2.1 B hB).2.2⟩,
      hvalid_k.2.2.2.2.2⟩
  have hleast : IsLeast {i : ℕ | encOption encApproxTDState
      (approxTDStepOpt^[i + 1] (some (initApproxTD G))) = []} r := by
    refine ⟨?_, fun j hj => ?_⟩
    · change encOption encApproxTDState (approxTDStepOpt^[r + 1] (some (initApproxTDAt G 0))) = []
      rw [Function.iterate_succ_apply', hfin]
      simp [approxTDStepOpt, hnone]
    · by_contra hlt
      obtain ⟨s, hs, _, _⟩ := hall (j + 1) (by omega)
      change encOption encApproxTDState (approxTDStepOpt^[j + 1] (some (initApproxTDAt G 0))) = []
        at hj
      rw [hs, encOption_some] at hj
      cases hj
  have hexp_bd : (tw + 1) * ((n + 1) * 3 ^ (3 * tw + 4)) ≤ 128 * (n + 1) * 2 ^ (6 * tw) := by
    have htw_pow : tw + 1 ≤ 2 ^ tw := by
      induction tw with
      | zero => simp
      | succ m ihm => rw [pow_succ]; omega
    have h3_pow : 3 ^ (3 * tw + 4) ≤ 128 * 2 ^ (5 * tw) := by
      rw [pow_add, pow_mul, show 3 ^ 3 = 27 by norm_num, show 3 ^ 4 = 81 by norm_num,
        pow_mul, show 2 ^ 5 = 32 by norm_num, mul_comm 128]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 27 ≤ 32) tw) (by decide : 81 ≤ 128)
    calc (tw + 1) * ((n + 1) * 3 ^ (3 * tw + 4))
        ≤ 2 ^ tw * ((n + 1) * (128 * 2 ^ (5 * tw))) :=
          Nat.mul_le_mul htw_pow (Nat.mul_le_mul_left _ h3_pow)
      _ = 128 * (n + 1) * (2 ^ tw * 2 ^ (5 * tw)) := by ring
      _ = 128 * (n + 1) * 2 ^ (6 * tw) := by
          rw [← pow_add, show tw + 5 * tw = 6 * tw by ring]
  have hd_len : fin.1.1.2.2.length ≤ n + 1 := by
    have hb := hwf_fin.2.2.2.2.2.2.2.2.2.2.2.2; omega
  exact ⟨r, fin, hleast, hfin, hwf_fin.1, hk_fin, hd_len, hvalid_tw, hr_bd.trans hexp_bd,
    fun i hi => by
      obtain ⟨s, hs, hwfs, hks⟩ := hall i hi
      change (encOption encApproxTDState
        (approxTDStepOpt^[i] (some (initApproxTDAt G 0)))).length ≤ _
      rw [hs]
      exact length_encApproxTDState_le hwfs (hks.trans htw_le_n)⟩

end Papers.arxiv_1904_12503
