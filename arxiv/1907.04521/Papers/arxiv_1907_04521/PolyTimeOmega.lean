module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan V. Latkin, "The complexity of the
   first-order theory of pure equality", arXiv:1907.04521, https://arxiv.org/abs/1907.04521,
   DOI: https://doi.org/10.32523/2077-9879-2022-13-1-44-68. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_1907_04521.PolyTimeBAEncoding
public import Papers.arxiv_1907_04521.SimulatingFormulas
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Constructibility of `Ω(X, P)` (`arXiv:1907.04521`, Corollary 5)

This module formalizes Corollary 5 (, `main.tex:1435-1459`) of `arXiv:1907.04521`:
under prefix-token bit encodings of Boolean algebra formulas (`encBAFormula`) and alphabet-uniform
machine/input encodings (`UniformSingleTMInput`, `encodeSingleTMInput`), constructing the closed
simulating sentence `Ω(X, P)` (`buildOmegaUniform`, agreeing identically with `omegaSentence P X`
via `buildOmegaUniform_eq_omegaSentence`) is computable in polynomial time on multi-tape Turing
machines (`corollary_5`).
-/

public section

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace Papers.arxiv_1907_04521

/-! ## Corollary 5 (, `main.tex:1435-1459`): Polytime construction of `Ω(X, P)` -/

private def codeActTag : CodeAct → ℕ × List Bool
  | .write code => (0, code)
  | .moveR => (1, [])
  | .moveL => (2, [])

private theorem codeActTag_injective : Function.Injective codeActTag :=
  fun k₁ k₂ h => by cases k₁ <;> cases k₂ <;> simp_all [codeActTag]

/-- Encoding of `CodeAct`. -/
def encCodeAct : CodeAct ↪ List Bool :=
  ⟨fun a => encPair encUnary encBits (codeActTag a),
    (encPair encUnary encBits).injective.comp codeActTag_injective⟩

/-- Structure encoding of `CodeInstr`. -/
enc_structure encCodeInstr : CodeInstr where
  srcState : encNat, readCode : encBits, dstState : encNat, act : encCodeAct

/-- Structure encoding of `UniformSingleTMInput`. -/
enc_structure encUniformSingleTMInput : UniformSingleTMInput where
  r : encUnary, startCode : encBits, blankCode : encBits,
  fullInstrs : (encList encCodeInstr), inputCodes : (encList encBits)

private theorem wrapSpringQuantifiers_eq_foldl_range (len n : ℕ) (body : BAFormula) :
    wrapSpringQuantifiers len n body =
      (List.range n).foldl (fun acc sIdx =>
        let s := sIdx + 1
        baExs (varTuple .v s len) (baAlls (varTuple .a s len) (baAlls (varTuple .b s len) acc)))
        body := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih,
      wrapSpringQuantifiers_succ]

private theorem poly_codeActTag :
    ComputableInPolyTime codeActTag encCodeAct (encPair encUnary encBits) := by
  unfold encCodeAct
  exact of_eq fun _ => rfl

private theorem poly_u_r :
    ComputableInPolyTime UniformSingleTMInput.r encUniformSingleTMInput encUnary := by
  fun_prop

private theorem poly_u_r1 :
    ComputableInPolyTime (fun u : UniformSingleTMInput => u.r + 1)
      encUniformSingleTMInput encUnary := by
  have := poly_u_r; fun_prop

private theorem poly_u_start :
    ComputableInPolyTime UniformSingleTMInput.startCode encUniformSingleTMInput encBits := by
  fun_prop

private theorem poly_u_blank :
    ComputableInPolyTime UniformSingleTMInput.blankCode encUniformSingleTMInput encBits := by
  fun_prop

private theorem poly_u_instrs :
    ComputableInPolyTime UniformSingleTMInput.fullInstrs
      encUniformSingleTMInput (encList encCodeInstr) := by
  fun_prop

private theorem poly_u_inputs :
    ComputableInPolyTime UniformSingleTMInput.inputCodes
      encUniformSingleTMInput (encList encBits) := by
  fun_prop

private theorem poly_u_n :
    ComputableInPolyTime (fun u : UniformSingleTMInput => u.inputCodes.length)
      encUniformSingleTMInput encUnary :=
  (length (enc := encBits)).comp poly_u_inputs

private theorem poly_u_n1 :
    ComputableInPolyTime (fun u : UniformSingleTMInput => u.inputCodes.length + 1)
      encUniformSingleTMInput encUnary := by
  have := poly_u_n; fun_prop

private theorem poly_u_len :
    ComputableInPolyTime
      (fun u : UniformSingleTMInput => 2 * u.inputCodes.length + 3 * u.r + 5)
      encUniformSingleTMInput encUnary := by
  have := poly_u_n; have := poly_u_r; fun_prop

private theorem poly_bitsToTerms {γ : Type} {eIn : γ ↪ List Bool} {bs : γ → List Bool}
    (hbs : ComputableInPolyTime bs eIn encBits) :
    ComputableInPolyTime (fun a => (bs a).map boolTerm) eIn (encList encBATerm) :=
  mapWithInput (bitsToList.comp hbs) (poly_boolTerm.comp (snd _ _))

private theorem poly_basicVarList_at {tFn : UniformSingleTMInput → ℕ}
    (ht : ComputableInPolyTime tFn encUniformSingleTMInput encNat) :
    ComputableInPolyTime
      (fun u : UniformSingleTMInput => basicVarList u.inputCodes.length u.r (tFn u))
      encUniformSingleTMInput (encList encBAVar) := by
  have hn1 := poly_u_n1
  have hr1 := poly_u_r1
  have h : ComputableInPolyTime
      (fun u : UniformSingleTMInput =>
        varTuple .x (tFn u) (u.inputCodes.length + 1) ++
          varTuple .q (tFn u) (u.r + 1) ++
          varTuple .z (tFn u) (u.inputCodes.length + 1) ++
          varTuple .d (tFn u) (u.r + 1) ++
          varTuple .f (tFn u) (u.r + 1))
      encUniformSingleTMInput (encList encBAVar) := by fun_prop
  exact h.of_enc_eq fun _ => rfl

private def chi0Uniform (u : UniformSingleTMInput) : BAFormula :=
  let n := u.inputCodes.length
  let y0 := basicColorVars n u.r 0
  let timer0 := piTimer y0 (u.startCode.map boolTerm) (natToTermTuple (u.r + 1) 0)
    (natToTermTuple (n + 1) 0)
  let initClauses := (List.range (n + 1)).map fun eta =>
    let code := if eta == 0 then u.startCode else u.inputCodes.getD (eta - 1) u.blankCode
    psiClause y0 (natToTermTuple (n + 1) eta) (code.map boolTerm)
  let u0Vars := varTuple .u 0 (n + 1)
  let u0Terms := u0Vars.map .var
  let tailBlank := baAlls u0Vars
    (.imp (baTupleLt (natToTermTuple (n + 1) n) u0Terms)
      (psiClause y0 u0Terms (u.blankCode.map boolTerm)))
  BAFormula.conj timer0 (.conj (baBigConj initClauses) tailBlank)

private theorem poly_chi0Uniform :
    ComputableInPolyTime chi0Uniform encUniformSingleTMInput encBAFormula := by
  let encIn := encUniformSingleTMInput
  have hc0 : ComputableInPolyTime (fun _ : UniformSingleTMInput => (0 : ℕ)) encIn encNat :=
    const 0
  have hnBin : ComputableInPolyTime (fun u : UniformSingleTMInput => u.inputCodes.length)
      encIn encNat := unary_to_binary.comp poly_u_n
  have hstartT := poly_bitsToTerms poly_u_start
  have hblankT := poly_bitsToTerms poly_u_blank
  have hu0Vars := poly_varTuple .u hc0 poly_u_n1
  have hu0T : ComputableInPolyTime
      (fun u : UniformSingleTMInput => (varTuple .u 0 (u.inputCodes.length + 1)).map .var)
      encIn (encList encBATerm) := poly_varTermTuple .u hc0 poly_u_n1
  have hlt0 := poly_baTupleLt_eqLen (poly_natToTermTuple poly_u_n1 hnBin) hu0T
    (fun _ => by simp)
  have hinitCl : ComputableInPolyTime
      (fun u : UniformSingleTMInput =>
        (List.range (u.inputCodes.length + 1)).map fun eta =>
          let code := if eta == 0 then u.startCode else u.inputCodes.getD (eta - 1) u.blankCode
          psiClause (basicColorVars u.inputCodes.length u.r 0)
            (natToTermTuple (u.inputCodes.length + 1) eta) (code.map boolTerm))
      encIn (encList encBAFormula) := by
    apply mapWithInput (range.comp poly_u_n1)
    let eP := encPair encIn encUnary
    have hpU : ComputableInPolyTime Prod.fst eP encIn := fst _ _
    have heta : ComputableInPolyTime Prod.snd eP encUnary := snd _ _
    have hetaBin : ComputableInPolyTime Prod.snd eP encNat := unary_to_binary.comp heta
    have hetaSub : ComputableInPolyTime (fun p : UniformSingleTMInput × ℕ => p.2 - 1)
        eP encUnary := by fun_prop
    have hget : ComputableInPolyTime
        (fun p : UniformSingleTMInput × ℕ => p.1.inputCodes.getD (p.2 - 1) p.1.blankCode)
        eP encBits := by
      have hopt := ComputableInPolyTime.getElem? (encA := encBits) (poly_u_inputs.comp hpU) hetaSub
      have hfb := poly_u_blank.comp hpU
      exact (optionGetDWithInput hopt hfb).of_enc_eq fun _ => by
        simp [List.getD_eq_getElem?_getD]
    have hcode : ComputableInPolyTime
        (fun p : UniformSingleTMInput × ℕ =>
          if p.2 == 0 then p.1.startCode else p.1.inputCodes.getD (p.2 - 1) p.1.blankCode)
        eP encBits := by
      have hc0U : ComputableInPolyTime (fun _ : UniformSingleTMInput × ℕ => (0 : ℕ))
          eP encUnary := const 0
      exact (unary_beq heta hc0U).ite' (poly_u_start.comp hpU) hget
    have hcodeT := poly_bitsToTerms hcode
    have hc0P : ComputableInPolyTime (fun _ : UniformSingleTMInput × ℕ => (0 : ℕ)) eP encNat :=
      const 0
    have hn1P := poly_u_n1.comp hpU
    have hr1P := poly_u_r1.comp hpU
    exact (poly_formImp
      (poly_baTupleEq (poly_varTermTuple .x hc0P hn1P) (poly_natToTermTuple hn1P hetaBin))
      (poly_baTupleEq (poly_varTermTuple .f hc0P hr1P) hcodeT)).of_enc_eq fun _ => rfl
  have htimer0 := poly_formConj
    (poly_baTupleEq (poly_varTermTuple .d hc0 poly_u_r1) hstartT)
    (poly_formConj
      (poly_baTupleEq (poly_varTermTuple .q hc0 poly_u_r1)
        (poly_natToTermTuple poly_u_r1 hc0))
      (poly_baTupleEq (poly_varTermTuple .z hc0 poly_u_n1)
        (poly_natToTermTuple poly_u_n1 hc0)))
  have htail := poly_baAlls hu0Vars
    (poly_formImp hlt0
      (poly_formImp
        (poly_baTupleEq (poly_varTermTuple .x hc0 poly_u_n1) hu0T)
        (poly_baTupleEq (poly_varTermTuple .f hc0 poly_u_r1) hblankT)))
  exact (poly_formConj htimer0
    (poly_formConj (poly_baBigConj.comp hinitCl) htail)).of_enc_eq fun _ => rfl

private def a1ColUniform (u : UniformSingleTMInput) : ColorVars :=
  let n := u.inputCodes.length
  let len := 2 * n + 3 * u.r + 5
  if n = 0 then basicColorVars n u.r 0
  else colorVarsOfFlat n u.r (varTermTuple .a 1 len)

private def b1ColUniform (u : UniformSingleTMInput) : ColorVars :=
  let n := u.inputCodes.length
  let len := 2 * n + 3 * u.r + 5
  if n = 0 then basicColorVars n u.r (expStep n)
  else colorVarsOfFlat n u.r (varTermTuple .b 1 len)

private theorem poly_ab1Col_components :
    ComputableInPolyTime (fun u => (a1ColUniform u).x) encUniformSingleTMInput (encList encBATerm) ∧
    ComputableInPolyTime (fun u => (a1ColUniform u).q) encUniformSingleTMInput (encList encBATerm) ∧
    ComputableInPolyTime (fun u => (a1ColUniform u).z) encUniformSingleTMInput (encList encBATerm) ∧
    ComputableInPolyTime (fun u => (a1ColUniform u).d) encUniformSingleTMInput (encList encBATerm) ∧
    ComputableInPolyTime (fun u => (a1ColUniform u).f) encUniformSingleTMInput (encList encBATerm) ∧
    ComputableInPolyTime (fun u => (b1ColUniform u).x) encUniformSingleTMInput (encList encBATerm) ∧
    ComputableInPolyTime (fun u => (b1ColUniform u).q) encUniformSingleTMInput (encList encBATerm) ∧
    ComputableInPolyTime (fun u => (b1ColUniform u).z) encUniformSingleTMInput (encList encBATerm) ∧
    ComputableInPolyTime (fun u => (b1ColUniform u).d) encUniformSingleTMInput (encList encBATerm) ∧
    ComputableInPolyTime (fun u => (b1ColUniform u).f)
      encUniformSingleTMInput (encList encBATerm) := by
  let encIn := encUniformSingleTMInput
  have hc1 : ComputableInPolyTime (fun _ : UniformSingleTMInput => (1 : ℕ)) encIn encNat := const 1
  have hc0 : ComputableInPolyTime (fun _ : UniformSingleTMInput => (0 : ℕ)) encIn encNat := const 0
  have hT : ComputableInPolyTime (fun u : UniformSingleTMInput => expStep u.inputCodes.length)
      encIn encNat := poly_expStep.comp poly_u_n
  have ha1T := poly_varTermTuple .a hc1 poly_u_len
  have hb1T := poly_varTermTuple .b hc1 poly_u_len
  have hnIs0 : ComputableInPolyTime
      (fun u : UniformSingleTMInput => decide (u.inputCodes.length = 0)) encIn encBool :=
    poly_u_n.decide_eq' (const 0)
  have hd1 : ComputableInPolyTime
      (fun u : UniformSingleTMInput => u.inputCodes.length + 1 + (u.r + 1)) encIn encUnary := by
    have := poly_u_n1; have := poly_u_r1; fun_prop
  have hd2 : ComputableInPolyTime
      (fun u : UniformSingleTMInput =>
        u.inputCodes.length + 1 + (u.r + 1) + (u.inputCodes.length + 1)) encIn encUnary := by
    have := poly_u_n1; fun_prop
  have hd3 : ComputableInPolyTime
      (fun u : UniformSingleTMInput =>
        u.inputCodes.length + 1 + (u.r + 1) + (u.inputCodes.length + 1) + (u.r + 1))
      encIn encUnary := by
    have := poly_u_r1; fun_prop
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hnIs0.ite' (poly_varTermTuple .x hc0 poly_u_n1)
      (listTakeWithInput ha1T poly_u_n1)).of_enc_eq fun u => by
        by_cases h : u.inputCodes = [] <;> simp [a1ColUniform, h]
  · exact (hnIs0.ite' (poly_varTermTuple .q hc0 poly_u_r1)
      (listTakeWithInput (listDropWithInput ha1T poly_u_n1) poly_u_r1)).of_enc_eq fun u => by
        by_cases h : u.inputCodes = [] <;> simp [a1ColUniform, h]
  · exact (hnIs0.ite' (poly_varTermTuple .z hc0 poly_u_n1)
      (listTakeWithInput (listDropWithInput ha1T hd1) poly_u_n1)).of_enc_eq fun u => by
        by_cases h : u.inputCodes = [] <;> simp [a1ColUniform, h]
  · exact (hnIs0.ite' (poly_varTermTuple .d hc0 poly_u_r1)
      (listTakeWithInput (listDropWithInput ha1T hd2) poly_u_r1)).of_enc_eq fun u => by
        by_cases h : u.inputCodes = [] <;> simp [a1ColUniform, h]
  · exact (hnIs0.ite' (poly_varTermTuple .f hc0 poly_u_r1)
      (listTakeWithInput (listDropWithInput ha1T hd3) poly_u_r1)).of_enc_eq fun u => by
        by_cases h : u.inputCodes = [] <;> simp [a1ColUniform, h]
  · exact (hnIs0.ite' (poly_varTermTuple .x hT poly_u_n1)
      (listTakeWithInput hb1T poly_u_n1)).of_enc_eq fun u => by
        by_cases h : u.inputCodes = [] <;> simp [b1ColUniform, h]
  · exact (hnIs0.ite' (poly_varTermTuple .q hT poly_u_r1)
      (listTakeWithInput (listDropWithInput hb1T poly_u_n1) poly_u_r1)).of_enc_eq fun u => by
        by_cases h : u.inputCodes = [] <;> simp [b1ColUniform, h]
  · exact (hnIs0.ite' (poly_varTermTuple .z hT poly_u_n1)
      (listTakeWithInput (listDropWithInput hb1T hd1) poly_u_n1)).of_enc_eq fun u => by
        by_cases h : u.inputCodes = [] <;> simp [b1ColUniform, h]
  · exact (hnIs0.ite' (poly_varTermTuple .d hT poly_u_r1)
      (listTakeWithInput (listDropWithInput hb1T hd2) poly_u_r1)).of_enc_eq fun u => by
        by_cases h : u.inputCodes = [] <;> simp [b1ColUniform, h]
  · exact (hnIs0.ite' (poly_varTermTuple .f hT poly_u_r1)
      (listTakeWithInput (listDropWithInput hb1T hd3) poly_u_r1)).of_enc_eq fun u => by
        by_cases h : u.inputCodes = [] <;> simp [b1ColUniform, h]

private def phi0Uniform (u : UniformSingleTMInput) : BAFormula :=
  let n := u.inputCodes.length
  let a1Col := a1ColUniform u
  let b1Col := b1ColUniform u
  baBigConj (u.fullInstrs.zipIdx.map fun ⟨ins, idx⟩ =>
    let k := idx + 1
    let uVars := varTuple .u k (n + 1)
    let hVars := varTuple .h k (u.r + 1)
    let uTerms := uVars.map .var
    let hTerms := hVars.map .var
    let uBeta := match ins.act with
      | .write _ => uTerms
      | .moveR => baIncTuple uTerms
      | .moveL => baDecTuple uTerms
    let gam := match ins.act with
      | .write bCode => baTupleEq hTerms (bCode.map boolTerm)
      | .moveR | .moveL => psiClause a1Col uBeta hTerms
    baAlls uVars
      (.imp (piTimer a1Col (ins.readCode.map boolTerm)
          (natToTermTuple (u.r + 1) ins.srcState) uTerms)
        (.conj (deltaCop n u.r k a1Col b1Col uBeta)
          (baAlls hVars
            (.imp gam
              (.conj (deltaWr b1Col uBeta hTerms)
                (piTimer b1Col hTerms (natToTermTuple (u.r + 1) ins.dstState) uBeta)))))))

private theorem poly_phi0Uniform :
    ComputableInPolyTime phi0Uniform encUniformSingleTMInput encBAFormula := by
  obtain ⟨haX, haQ, haZ, haD, haF, hbX, hbQ, hbZ, hbD, hbF⟩ := poly_ab1Col_components
  let encIn := encUniformSingleTMInput
  apply poly_baBigConj.comp
  apply mapWithInput ((zipIdx encCodeInstr).comp poly_u_instrs)
  let eP := encPair encIn (encPair encCodeInstr encUnary)
  have hpU : ComputableInPolyTime Prod.fst eP encIn := fst _ _
  have hins : ComputableInPolyTime (fun p : UniformSingleTMInput × (CodeInstr × ℕ) => p.2.1)
      eP encCodeInstr := (snd _ _).fst'
  have hidx : ComputableInPolyTime (fun p : UniformSingleTMInput × (CodeInstr × ℕ) => p.2.2)
      eP encUnary := (snd _ _).snd'
  have hkU : ComputableInPolyTime (fun p : UniformSingleTMInput × (CodeInstr × ℕ) => p.2.2 + 1)
      eP encUnary := by fun_prop
  have hkBin : ComputableInPolyTime (fun p : UniformSingleTMInput × (CodeInstr × ℕ) => p.2.2 + 1)
      eP encNat := unary_to_binary.comp hkU
  have hn1P := poly_u_n1.comp hpU
  have hr1P := poly_u_r1.comp hpU
  have hsrc : ComputableInPolyTime
      (fun p : UniformSingleTMInput × (CodeInstr × ℕ) => p.2.1.srcState) eP encNat := by fun_prop
  have hdst : ComputableInPolyTime
      (fun p : UniformSingleTMInput × (CodeInstr × ℕ) => p.2.1.dstState) eP encNat := by fun_prop
  have hread : ComputableInPolyTime
      (fun p : UniformSingleTMInput × (CodeInstr × ℕ) => p.2.1.readCode) eP encBits := by fun_prop
  have hreadT := poly_bitsToTerms hread
  have hactTag : ComputableInPolyTime
      (fun p : UniformSingleTMInput × (CodeInstr × ℕ) => codeActTag p.2.1.act)
      eP (encPair encUnary encBits) := poly_codeActTag.comp (by fun_prop)
  have htagN : ComputableInPolyTime
      (fun p : UniformSingleTMInput × (CodeInstr × ℕ) => (codeActTag p.2.1.act).1)
      eP encUnary := hactTag.fst'
  have htagT := poly_bitsToTerms hactTag.snd'
  have huVars := poly_varTuple .u hkBin hn1P
  have hhVars := poly_varTuple .h hkBin hr1P
  have hwVars := poly_varTuple .w hkBin hn1P
  have hgVars := poly_varTuple .g hkBin hr1P
  have huT : ComputableInPolyTime
      (fun p : UniformSingleTMInput × (CodeInstr × ℕ) =>
        (varTuple .u (p.2.2 + 1) (p.1.inputCodes.length + 1)).map .var)
      eP (encList encBATerm) := poly_varTermTuple .u hkBin hn1P
  have hhT : ComputableInPolyTime
      (fun p : UniformSingleTMInput × (CodeInstr × ℕ) =>
        (varTuple .h (p.2.2 + 1) (p.1.r + 1)).map .var)
      eP (encList encBATerm) := poly_varTermTuple .h hkBin hr1P
  have hwT : ComputableInPolyTime
      (fun p : UniformSingleTMInput × (CodeInstr × ℕ) =>
        (varTuple .w (p.2.2 + 1) (p.1.inputCodes.length + 1)).map .var)
      eP (encList encBATerm) := poly_varTermTuple .w hkBin hn1P
  have hgT : ComputableInPolyTime
      (fun p : UniformSingleTMInput × (CodeInstr × ℕ) =>
        (varTuple .g (p.2.2 + 1) (p.1.r + 1)).map .var)
      eP (encList encBATerm) := poly_varTermTuple .g hkBin hr1P
  have his0 := unary_beq htagN (const 0)
  have his1 := unary_beq htagN (const 1)
  have huBeta : ComputableInPolyTime
      (fun p : UniformSingleTMInput × (CodeInstr × ℕ) =>
        let uTerms := (varTuple .u (p.2.2 + 1) (p.1.inputCodes.length + 1)).map .var
        match p.2.1.act with
        | .write _ => uTerms
        | .moveR => baIncTuple uTerms
        | .moveL => baDecTuple uTerms) eP (encList encBATerm) := by
    refine (his0.ite' huT (his1.ite' (poly_baIncTuple.comp huT)
      (poly_baDecTuple.comp huT))).of_enc_eq fun p => ?_
    cases p.2.1.act <;> rfl
  have haXP := haX.comp hpU; have haQP := haQ.comp hpU; have haZP := haZ.comp hpU
  have haDP := haD.comp hpU; have haFP := haF.comp hpU
  have hbXP := hbX.comp hpU; have hbQP := hbQ.comp hpU; have hbZP := hbZ.comp hpU
  have hbDP := hbD.comp hpU; have hbFP := hbF.comp hpU
  have hgam : ComputableInPolyTime
      (fun p : UniformSingleTMInput × (CodeInstr × ℕ) =>
        let n := p.1.inputCodes.length
        let a1Col := a1ColUniform p.1
        let uTerms := (varTuple .u (p.2.2 + 1) (n + 1)).map .var
        let hTerms := (varTuple .h (p.2.2 + 1) (p.1.r + 1)).map .var
        let uBeta := match p.2.1.act with
          | .write _ => uTerms
          | .moveR => baIncTuple uTerms
          | .moveL => baDecTuple uTerms
        match p.2.1.act with
        | .write bCode => baTupleEq hTerms (bCode.map boolTerm)
        | .moveR | .moveL => psiClause a1Col uBeta hTerms)
      eP encBAFormula := by
    refine (his0.ite' (poly_baTupleEq hhT htagT)
      (poly_formImp (poly_baTupleEq haXP huBeta) (poly_baTupleEq haFP hhT))).of_enc_eq fun p => ?_
    cases p.2.1.act <;> rfl
  have hpiA := poly_formConj (poly_baTupleEq haDP hreadT)
    (poly_formConj (poly_baTupleEq haQP (poly_natToTermTuple hr1P hsrc))
      (poly_baTupleEq haZP huT))
  have hpsiAW := poly_formImp (poly_baTupleEq haXP hwT) (poly_baTupleEq haFP hgT)
  have hpsiBW := poly_formImp (poly_baTupleEq hbXP hwT) (poly_baTupleEq hbFP hgT)
  have hcop := poly_baAlls hwVars
    (poly_formImp (poly_formNeg (poly_baTupleEq hwT huBeta))
      (poly_baExs hgVars (poly_formConj hpsiAW hpsiBW)))
  have hwr := poly_formImp (poly_baTupleEq hbXP huBeta) (poly_baTupleEq hbFP hhT)
  have hpiB := poly_formConj (poly_baTupleEq hbDP hhT)
    (poly_formConj (poly_baTupleEq hbQP (poly_natToTermTuple hr1P hdst))
      (poly_baTupleEq hbZP huBeta))
  exact (poly_baAlls huVars
    (poly_formImp hpiA
      (poly_formConj hcop
        (poly_baAlls hhVars (poly_formImp hgam (poly_formConj hwr hpiB)))))).of_enc_eq fun _ => rfl

private def thetasUniform (u : UniformSingleTMInput) : List BAFormula :=
  let n := u.inputCodes.length
  let len := 2 * n + 3 * u.r + 5
  (List.range n).map fun i =>
    thetaSpring len n (basicColorVars n u.r 0) (basicColorVars n u.r (expStep n)) (i + 1)

private theorem poly_thetasUniform :
    ComputableInPolyTime thetasUniform encUniformSingleTMInput (encList encBAFormula) := by
  let encIn := encUniformSingleTMInput
  have hy0Vars := poly_basicVarList_at (const 0)
  have hyTVars := poly_basicVarList_at (poly_expStep.comp poly_u_n)
  apply mapWithInput (range.comp poly_u_n)
  let eP := encPair encIn encUnary
  have hpU : ComputableInPolyTime Prod.fst eP encIn := fst _ _
  have hiU : ComputableInPolyTime Prod.snd eP encUnary := snd _ _
  have hsU : ComputableInPolyTime (fun p : UniformSingleTMInput × ℕ => p.2 + 1) eP encUnary := by
    fun_prop
  have hs1U : ComputableInPolyTime (fun p : UniformSingleTMInput × ℕ => p.2 + 1 + 1)
      eP encUnary := by fun_prop
  have hsBin := unary_to_binary.comp hsU
  have hs1Bin := unary_to_binary.comp hs1U
  have hlenP := poly_u_len.comp hpU
  have hnP := poly_u_n.comp hpU
  have hisN := hsU.decide_eq' hnP
  have hy0List : ComputableInPolyTime
      (fun p : UniformSingleTMInput × ℕ =>
        (basicColorVars p.1.inputCodes.length p.1.r 0).toList) eP (encList encBATerm) := by
    have hmap : ComputableInPolyTime
        (fun p : UniformSingleTMInput × ℕ =>
          (basicVarList p.1.inputCodes.length p.1.r 0).map BATerm.var)
        eP (encList encBATerm) :=
      mapWithInput (hy0Vars.comp hpU) (poly_bavarTerm (snd eP encBAVar))
    exact hmap.of_enc_eq fun p => congrArg (encList encBATerm)
      (map_var_basicVarList p.1.inputCodes.length p.1.r 0).symm
  have hyTList : ComputableInPolyTime
      (fun p : UniformSingleTMInput × ℕ =>
        (basicColorVars p.1.inputCodes.length p.1.r
          (expStep p.1.inputCodes.length)).toList) eP (encList encBATerm) := by
    have hmap : ComputableInPolyTime
        (fun p : UniformSingleTMInput × ℕ =>
          (basicVarList p.1.inputCodes.length p.1.r
            (expStep p.1.inputCodes.length)).map BATerm.var)
        eP (encList encBATerm) :=
      mapWithInput (hyTVars.comp hpU) (poly_bavarTerm (snd eP encBAVar))
    exact hmap.of_enc_eq fun p => congrArg (encList encBATerm)
      (map_var_basicVarList p.1.inputCodes.length p.1.r (expStep p.1.inputCodes.length)).symm
  have hvT := poly_varTermTuple .v hsBin hlenP
  have haT := poly_varTermTuple .a hsBin hlenP
  have hbT := poly_varTermTuple .b hsBin hlenP
  have haNext : ComputableInPolyTime
      (fun p : UniformSingleTMInput × ℕ =>
        if p.2 + 1 = p.1.inputCodes.length then
          (basicColorVars p.1.inputCodes.length p.1.r 0).toList
        else varTermTuple .a (p.2 + 1 + 1) (2 * p.1.inputCodes.length + 3 * p.1.r + 5))
      eP (encList encBATerm) :=
    (hisN.ite' hy0List (poly_varTermTuple .a hs1Bin hlenP)).of_enc_eq fun p => by
      by_cases h : p.2 + 1 = p.1.inputCodes.length <;> simp [h]
  have hbNext : ComputableInPolyTime
      (fun p : UniformSingleTMInput × ℕ =>
        if p.2 + 1 = p.1.inputCodes.length then
          (basicColorVars p.1.inputCodes.length p.1.r (expStep p.1.inputCodes.length)).toList
        else varTermTuple .b (p.2 + 1 + 1) (2 * p.1.inputCodes.length + 3 * p.1.r + 5))
      eP (encList encBATerm) :=
    (hisN.ite' hyTList (poly_varTermTuple .b hs1Bin hlenP)).of_enc_eq fun p => by
      by_cases h : p.2 + 1 = p.1.inputCodes.length <;> simp [h]
  exact (poly_formDisj
    (poly_formConj (poly_baTupleEq haNext haT) (poly_baTupleEq hvT hbT))
    (poly_formConj (poly_baTupleEq hvT haT) (poly_baTupleEq hbT hbNext))).of_enc_eq fun _ => rfl

private def wrapSimUniform (u : UniformSingleTMInput) : BAFormula :=
  let n := u.inputCodes.length
  let len := 2 * n + 3 * u.r + 5
  wrapSpringQuantifiers len n (.imp (baBigConj (thetasUniform u)) (phi0Uniform u))

private theorem poly_wrapSimUniform :
    ComputableInPolyTime wrapSimUniform encUniformSingleTMInput encBAFormula := by
  let encIn := encUniformSingleTMInput
  have hinit : ComputableInPolyTime
      (fun u : UniformSingleTMInput => BAFormula.imp (baBigConj (thetasUniform u)) (phi0Uniform u))
      encIn encBAFormula :=
    poly_formImp (poly_baBigConj.comp poly_thetasUniform) poly_phi0Uniform
  have hfold := foldlWith_of_bounded_growth
    (encP := encUnary) (encA := encUnary) (encL := encList encUnary) (encB := encBAFormula)
    (par := fun u : UniformSingleTMInput => 2 * u.inputCodes.length + 3 * u.r + 5)
    (list := fun u : UniformSingleTMInput => List.range u.inputCodes.length)
    (init := _)
    (step := fun len acc sIdx =>
      let s := sIdx + 1
      baExs (varTuple .v s len) (baAlls (varTuple .a s len) (baAlls (varTuple .b s len) acc)))
    poly_u_len (range.comp poly_u_n) hinit
    (by
      let eQ := encPair (encPair encUnary encBAFormula) encUnary
      have hlenQ : ComputableInPolyTime (fun q : (ℕ × BAFormula) × ℕ => q.1.1) eQ encUnary :=
        (fst _ _).fst'
      have haccQ : ComputableInPolyTime (fun q : (ℕ × BAFormula) × ℕ => q.1.2) eQ encBAFormula :=
        (fst _ _).snd'
      have hsUQ : ComputableInPolyTime (fun q : (ℕ × BAFormula) × ℕ => q.2 + 1) eQ encUnary := by
        have h2 : ComputableInPolyTime Prod.snd eQ encUnary := snd _ _
        fun_prop
      have hsBinQ := unary_to_binary.comp hsUQ
      have hvQ := poly_varTuple .v hsBinQ hlenQ
      have haQ := poly_varTuple .a hsBinQ hlenQ
      have hbQ := poly_varTuple .b hsBinQ hlenQ
      exact poly_baExs hvQ (poly_baAlls haQ (poly_baAlls hbQ haccQ)))
    (growth := fun u => 600 * (2 * u.inputCodes.length + 3 * u.r + 5) *
      (u.inputCodes.length + u.r + 20))
    (by
      have hlenB := poly_u_len.polyBounded
      have hnB := poly_u_n.polyBounded
      have hrB := poly_u_r.polyBounded
      exact (((PolyBounded.const 600).mul hlenB).mul ((hnB.add hrB).add (.const 20))))
    (fun u acc sIdx hmem => by
      rw [List.mem_range] at hmem
      let n := u.inputCodes.length
      let len := 2 * n + 3 * u.r + 5
      let s := sIdx + 1
      have hbitsLe : ∀ m : ℕ, (encNat m).length ≤ m := by
        intro m
        rw [encNat_apply]
        induction m using Nat.binaryRec with
        | zero => simp
        | bit b m ihm =>
          cases b <;> by_cases hm0 : m = 0
          · subst hm0; simp
          · rw [Nat.bits_append_bit m false (fun _ => by omega), List.length_cons, Nat.bit_false]
            dsimp only; omega
          · subst hm0; simp
          · rw [Nat.bits_append_bit m true (fun _ => by omega), List.length_cons, Nat.bit_true]
            dsimp only; omega
      have haddQ : ∀ (vs : List BAVar) (q : BAVar → BAFormula → BAFormula) (φ : BAFormula),
          (∀ v ψ, (encBAFormula (q v ψ)).length ≤
            (encBAFormula ψ).length + 2 * (encBAVar v).length + 60) →
          (∀ v ∈ vs, (encBAVar v).length ≤ 4 * (n + len + 20)) →
          (encBAFormula (vs.foldr q φ)).length ≤
            (encBAFormula φ).length + vs.length * (8 * (n + len + 20) + 60) := by
        intro vs q φ hq hv
        induction vs with
        | nil => simp
        | cons v vs ihv =>
          have h1 := hq v (vs.foldr q φ)
          have h2 := hv v (List.mem_cons_self ..)
          have h3 := ihv fun w hw => hv w (List.mem_cons_of_mem _ hw)
          simp only [List.foldr_cons, List.length_cons]
          nlinarith
      have hvLen (kd : BAVarKind) : ∀ v ∈ varTuple kd s len,
          (encBAVar v).length ≤ 4 * (n + len + 20) := by
        intro v hv
        rw [mem_varTuple_iff] at hv
        obtain ⟨hkd, hi1, hj⟩ := hv
        cases v with
        | mk vkd vi1 vi2 =>
          dsimp only at hkd hi1 hj
          subst hkd hi1
          rw [encBAVar_apply, encBAVarFields, length_encPair, length_encPair]
          dsimp only
          have hk := length_encBAVarKind_le vkd
          have hsL : (encNat s).length ≤ n := (hbitsLe s).trans (by dsimp only [s, n]; omega)
          have hjL : (encNat vi2).length ≤ len := (hbitsLe vi2).trans (by omega)
          omega
      have hbStep := haddQ (varTuple .b s len) BAFormula.all acc
        length_encBAFormula_all (hvLen .b)
      have haStep := haddQ (varTuple .a s len) BAFormula.all
        (baAlls (varTuple .b s len) acc) length_encBAFormula_all (hvLen .a)
      have hvStep := haddQ (varTuple .v s len) BAFormula.ex
        (baAlls (varTuple .a s len) (baAlls (varTuple .b s len) acc))
        length_encBAFormula_ex (hvLen .v)
      have hfoldAll (vs : List BAVar) (φ : BAFormula) : vs.foldr BAFormula.all φ = baAlls vs φ :=
        rfl
      have hfoldEx (vs : List BAVar) (φ : BAFormula) : vs.foldr BAFormula.ex φ = baExs vs φ :=
        rfl
      rw [hfoldAll, length_varTuple] at hbStep haStep
      rw [hfoldEx, length_varTuple] at hvStep
      change (encBAFormula (baExs (varTuple .v s len)
        (baAlls (varTuple .a s len) (baAlls (varTuple .b s len) acc)))).length ≤ _
      have hlenDef : len = 2 * n + 3 * u.r + 5 := rfl
      nlinarith)
  exact hfold.of_enc_eq fun _ => by
    unfold wrapSimUniform; dsimp only; rw [wrapSpringQuantifiers_eq_foldl_range]

/-- **Corollary 5 (, `main.tex:1435-1437`)**: constructing the simulating sentence
`Ω(X, P)` (`buildOmegaUniform`, agreeing identically with `omegaSentence P X` via
`buildOmegaUniform_eq_omegaSentence`) is computable in polynomial time on multi-tape Turing
machines. -/
theorem corollary_5 :
    ComputableInPolyTime buildOmegaUniform encUniformSingleTMInput encBAFormula := by
  let encIn := encUniformSingleTMInput
  have hT := poly_expStep.comp poly_u_n
  have hy0Vars := poly_basicVarList_at (const 0)
  have hyTVars := poly_basicVarList_at hT
  have hnIs0 := poly_u_n.decide_eq' (const 0)
  have hcompSim : ComputableInPolyTime
      (fun u : UniformSingleTMInput =>
        if u.inputCodes.length = 0 then phi0Uniform u else wrapSimUniform u)
      encIn encBAFormula :=
    (hnIs0.ite' poly_phi0Uniform poly_wrapSimUniform).of_enc_eq fun u => by
      by_cases h0 : u.inputCodes.length = 0 <;> simp [h0]
  have hacc : ComputableInPolyTime
      (fun u : UniformSingleTMInput =>
        chiAccept u.r (basicColorVars u.inputCodes.length u.r (expStep u.inputCodes.length)))
      encIn encBAFormula :=
    (poly_baTupleEq (poly_varTermTuple .q hT poly_u_r1)
      (poly_natToTermTuple poly_u_r1 (const 1))).of_enc_eq fun _ => rfl
  exact (poly_baAlls hy0Vars (poly_baAlls hyTVars
    (poly_formImp (poly_formConj poly_chi0Uniform hcompSim) hacc))).of_enc_eq fun _ => rfl

end Papers.arxiv_1907_04521
