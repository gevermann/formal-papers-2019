module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser and Christian Engels,
   "Parameterized Valiant's Classes", lipics-ipec-2019-3, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.3. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ipec_2019_3.Defs
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Oracle-Circuit Linear-Combination Compiler

Provides `isFptCReduction_of_linearComb`, a reusable compiler that turns any uniform
fpt-bounded linear combination of oracle calls `g_{n', k'}(h_1, …, h_m)` (with each `h_j`
computed by an fpt-size arithmetic circuit) into an fpt-c-reduction (`IsFptCReduction f g`).
-/

public section

namespace Papers.lipics_ipec_2019_3

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

section OracleLinearComb

variable {K : Type u} [CommSemiring K]

private def liftArithOp {g : ParamPolynomialFamily K} {nB kB : ℕ} :
    (arithSignature K).Hom (paramOracleSignature g nB kB) where
  toFun
    | .add => .add
    | .mul => .mul
    | .const a => .const a
  arity_eq op := by cases op <;> rfl

private theorem op_lines_mapOp_aux {σ₁ σ₂ : Signature} (f : σ₁.Hom σ₂) {m g : ℕ}
    (p : Program σ₁ m g) (idx : Fin g) :
    ((p.mapOp f).lines idx).op = f.toFun (p.lines idx).op := by
  induction p with
  | empty => exact idx.elim0
  | @gate k q line ih =>
    induction idx using Fin.lastCases with
    | last => simp [Program.mapOp]
    | cast j =>
      simp only [Program.mapOp, Program.mapLines, Program.lines_gate_castSucc]
      exact ih j

private theorem liftArithOp_poly {g : ParamPolynomialFamily K} {nB kB m : ℕ}
    (c : Circuit (arithSignature K) m 1) :
    oracleCircuitPoly (c.mapOp (liftArithOp (g := g) (nB := nB) (kB := kB))) 0 =
      c.polynomial 0 := by
  have : (liftArithOp (g := g) (nB := nB) (kB := kB)).Preserves
      (arithInterpretationWith K C) (paramOracleInterp g nB kB m) :=
    ⟨fun op args => by cases op <;> rfl⟩
  exact congrFun (c.eval_mapOp (φ := liftArithOp (g := g) (nB := nB) (kB := kB)) X) 0

private theorem liftArithOp_size {g : ParamPolynomialFamily K} {nB kB m : ℕ}
    (c : Circuit (arithSignature K) m 1) :
    oracleCircuitSize (c.mapOp (liftArithOp (g := g) (nB := nB) (kB := kB))) = c.size := by
  rw [oracleCircuitSize_eq_sum]
  change ∑ idx : Fin c.size,
      ParamOracleOp.cost (((c.program.mapOp liftArithOp).lines idx).op) = c.size
  calc ∑ idx : Fin c.size, ParamOracleOp.cost (((c.program.mapOp liftArithOp).lines idx).op)
      = ∑ _idx : Fin c.size, 1 := by
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [op_lines_mapOp_aux]
        cases (c.program.lines idx).op <;> rfl
    _ = c.size := by simp

private def wireCastAddAux {m g₁ : ℕ} (g₂ : ℕ) : Wire m g₁ → Wire m (g₁ + g₂)
  | .input i => .input i
  | .gate j => .gate (Fin.castAdd g₂ j)

private def wireShiftAux {m r g₁ g₂ : ℕ} (feed : Fin r → Wire m g₁) :
    Wire r g₂ → Wire m (g₁ + g₂)
  | .input i => wireCastAddAux g₂ (feed i)
  | .gate j => .gate (Fin.natAdd g₁ j)

private def appendProg {σ : Signature} {m r g₁ : ℕ} (p₁ : Program σ m g₁)
    (feed : Fin r → Wire m g₁) : {g₂ : ℕ} → Program σ r g₂ → Program σ m (g₁ + g₂)
  | _, .empty => p₁
  | _, .gate p₂ line =>
    (appendProg p₁ feed p₂).gate (line.mapWires (wireShiftAux feed))

private theorem trace_gate_gate_castSucc_aux {σ : Signature} {U : Type*} (I : Interpretation σ U)
    {m k : ℕ} (p : Program σ m k) (line : Line σ m k) (x : Fin m → U) (j : Fin k) :
    (p.gate line).trace I x (.gate j.castSucc) = p.trace I x (.gate j) :=
  Program.trace_gate_castSucc p line I x (.gate j)

private theorem trace_appendProg_left {σ : Signature} {U : Type*} (I : Interpretation σ U)
    {m r g₁ g₂ : ℕ} (p₁ : Program σ m g₁) (feed : Fin r → Wire m g₁)
    (p₂ : Program σ r g₂) (x : Fin m → U) (w : Wire m g₁) :
    (appendProg p₁ feed p₂).trace I x (wireCastAddAux g₂ w) = p₁.trace I x w := by
  induction p₂ with
  | empty => cases w <;> rfl
  | @gate k q line ih =>
    have hcast : wireCastAddAux (k + 1) w = (wireCastAddAux k w).castSucc := by cases w <;> rfl
    rw [appendProg, hcast, Program.trace_gate_castSucc, ih]

private theorem trace_appendProg_right {σ : Signature} {U : Type*} (I : Interpretation σ U)
    {m r g₁ g₂ : ℕ} (p₁ : Program σ m g₁) (feed : Fin r → Wire m g₁)
    (p₂ : Program σ r g₂) (x : Fin m → U) (w : Wire r g₂) :
    (appendProg p₁ feed p₂).trace I x (wireShiftAux feed w) =
      p₂.trace I (fun i => p₁.trace I x (feed i)) w := by
  induction p₂ with
  | empty =>
    cases w with
    | input i => exact trace_appendProg_left I p₁ feed .empty x (feed i)
    | gate j => exact j.elim0
  | @gate k q line ih =>
    cases w with
    | input i =>
      exact trace_appendProg_left I p₁ feed (q.gate line) x (feed i)
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · change (appendProg p₁ feed (q.gate line)).trace I x (.gate (Fin.last (g₁ + k))) = _
        rw [appendProg, Program.trace_gate_last, Program.trace_gate_last]
        congr 1 with a : 1
        exact ih (line.wires a)
      · have hcs : wireShiftAux feed (.gate j'.castSucc) =
            (wireShiftAux feed (.gate j')).castSucc := rfl
        rw [hcs, appendProg, Program.trace_gate_castSucc, trace_gate_gate_castSucc_aux, ih]

private theorem sum_cost_gate_aux {σ : Signature} {m g : ℕ} (cost : σ.Op → ℕ)
    (p : Program σ m g) (line : Line σ m g) :
    (∑ idx : Fin (g + 1), cost ((p.gate line).lines idx).op) =
      (∑ idx : Fin g, cost (p.lines idx).op) + cost line.op := by
  rw [Fin.sum_univ_castSucc]
  simp only [Program.lines_gate_castSucc, Program.lines_gate_last, Line.mapWires_op]

private theorem sum_cost_appendProg {σ : Signature} {m r g₁ g₂ : ℕ} (cost : σ.Op → ℕ)
    (p₁ : Program σ m g₁) (feed : Fin r → Wire m g₁) (p₂ : Program σ r g₂) :
    (∑ idx : Fin (g₁ + g₂), cost ((appendProg p₁ feed p₂).lines idx).op) =
      (∑ idx : Fin g₁, cost (p₁.lines idx).op) + (∑ idx : Fin g₂, cost (p₂.lines idx).op) := by
  induction p₂ with
  | empty => simp [appendProg]
  | @gate k q line ih =>
    rw [appendProg]
    change (∑ idx : Fin ((g₁ + k) + 1),
        cost (((appendProg p₁ feed q).gate (line.mapWires (wireShiftAux feed))).lines idx).op) = _
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Program.lines_gate_castSucc, Program.lines_gate_last, Line.mapWires_op]
    rw [ih, Nat.add_assoc]

private theorem exists_oracleProgram_of_subcircuits {g : ParamPolynomialFamily K}
    {nB kB m len B : ℕ} (sub : Fin len → Circuit (arithSignature K) m 1)
    (hsub : ∀ i, (sub i).size ≤ B) :
    ∃ (G : ℕ) (p : Program (paramOracleSignature g nB kB) m G)
      (outs : Fin len → Wire m G),
      (∀ i, p.trace (paramOracleInterp g nB kB m) X (outs i) = (sub i).polynomial 0) ∧
      (∑ idx : Fin G, ParamOracleOp.cost (p.lines idx).op) ≤ len * B := by
  induction len with
  | zero => exact ⟨0, .empty, Fin.elim0, fun i => i.elim0, by simp⟩
  | succ len ih =>
    obtain ⟨G, p, outs, houts, hcost⟩ :=
      ih (fun i => sub i.castSucc) (fun i => hsub i.castSucc)
    let cLast := (sub (Fin.last len)).mapOp (liftArithOp (g := g) (nB := nB) (kB := kB))
    let p' := appendProg p (fun i => Wire.input i) cLast.program
    refine ⟨G + cLast.size, p',
      Fin.lastCases (wireShiftAux (fun i => Wire.input i) (cLast.outputs 0))
        (fun i => wireCastAddAux cLast.size (outs i)), ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last]
        rw [trace_appendProg_right]
        have hpol := liftArithOp_poly (g := g) (nB := nB) (kB := kB) (sub (Fin.last len))
        simpa only [oracleCircuitPoly_eq_eval, Circuit.eval, Function.comp_apply,
          Program.trace_input] using hpol
      | cast j =>
        simp only [Fin.lastCases_castSucc]
        rw [trace_appendProg_left, houts j]
    · rw [sum_cost_appendProg]
      have hsz : ∑ idx : Fin cLast.size, ParamOracleOp.cost (cLast.program.lines idx).op =
          (sub (Fin.last len)).size := liftArithOp_size (sub (Fin.last len))
      rw [hsz]
      have hle := hsub (Fin.last len)
      rw [Nat.succ_mul]
      omega

private theorem exists_oracleCircuit_linearComb {g : ParamPolynomialFamily K}
    {nB kB m T B V : ℕ}
    (coeff : Fin T → K)
    (n' : Fin T → Fin (nB + 1)) (k' : Fin T → Fin (kB + 1))
    (hV : ∀ idx, g.vars (n' idx).val ≤ V)
    (inp : ∀ idx : Fin T, Fin (g.vars (n' idx).val) → Circuit (arithSignature K) m 1)
    (hinp : ∀ idx j, (inp idx j).size ≤ B) :
    ∃ c : Circuit (paramOracleSignature g nB kB) m 1,
      oracleCircuitPoly c 0 =
        ∑ idx : Fin T, C (coeff idx) *
          aeval (fun j => (inp idx j).polynomial 0) (g.poly (n' idx).val (k' idx).val) ∧
      oracleCircuitSize c ≤ T * (V * B + V + 4) + 1 := by
  suffices hprog : ∀ (len : ℕ) (coeff : Fin len → K)
      (n' : Fin len → Fin (nB + 1)) (k' : Fin len → Fin (kB + 1))
      (_hV : ∀ idx, g.vars (n' idx).val ≤ V)
      (inp : ∀ idx : Fin len, Fin (g.vars (n' idx).val) → Circuit (arithSignature K) m 1)
      (_hinp : ∀ idx j, (inp idx j).size ≤ B),
      ∃ (G : ℕ) (p : Program (paramOracleSignature g nB kB) m G) (out : Wire m G),
        p.trace (paramOracleInterp g nB kB m) X out =
          ∑ idx : Fin len, C (coeff idx) *
            aeval (fun j => (inp idx j).polynomial 0) (g.poly (n' idx).val (k' idx).val) ∧
        (∑ idx : Fin G, ParamOracleOp.cost (p.lines idx).op) ≤ len * (V * B + V + 4) + 1 by
    obtain ⟨G, p, out, hout, hcost⟩ := hprog T coeff n' k' hV inp hinp
    exact ⟨⟨p, fun _ => out⟩, hout, hcost⟩
  intro len
  induction len with
  | zero =>
    intro _ _ _ _ _ _
    let p0 : Program (paramOracleSignature g nB kB) m 1 :=
      Program.empty.gate ⟨.const 0, Fin.elim0⟩
    refine ⟨1, p0, .gate (Fin.last 0), ?_, ?_⟩
    · simp only [Fin.sum_univ_zero, p0, Program.trace_gate_last, paramOracleInterp_const, map_zero]
    · simp only [Fin.sum_univ_one, zero_mul, zero_add]
      change ParamOracleOp.cost (p0.lines (Fin.last 0)).op ≤ 1
      rw [Program.lines_gate_last]
      rfl
  | succ len ih =>
    intro coeff n' k' hV inp hinp
    obtain ⟨G₁, p₁, out₁, hout₁, hcost₁⟩ := ih (fun i => coeff i.castSucc)
      (fun i => n' i.castSucc) (fun i => k' i.castSucc) (fun i => hV i.castSucc)
      (fun i => inp i.castSucc) (fun i => hinp i.castSucc)
    obtain ⟨G₂, p₂, outs₂, houts₂, hcost₂⟩ :=
      exists_oracleProgram_of_subcircuits (g := g) (nB := nB) (kB := kB)
        (inp (Fin.last len)) (hinp (Fin.last len))
    let pA := appendProg p₁ (fun i => Wire.input i) p₂
    let out₁A : Wire m (G₁ + G₂) := wireCastAddAux G₂ out₁
    let outs₂A : Fin (g.vars (n' (Fin.last len)).val) → Wire m (G₁ + G₂) :=
      fun j => wireShiftAux (fun i => Wire.input i) (outs₂ j)
    let oLine : Line (paramOracleSignature g nB kB) m (G₁ + G₂) :=
      ⟨.oracle (n' (Fin.last len)) (k' (Fin.last len)), outs₂A⟩
    let pB := pA.gate oLine
    let cLine : Line (paramOracleSignature g nB kB) m (G₁ + G₂ + 1) :=
      ⟨.const (coeff (Fin.last len)), Fin.elim0⟩
    let pC := pB.gate cLine
    let mLine : Line (paramOracleSignature g nB kB) m (G₁ + G₂ + 1 + 1) :=
      ⟨.mul, ![Wire.gate (Fin.last (G₁ + G₂ + 1)),
               (Wire.gate (Fin.last (G₁ + G₂))).castSucc]⟩
    let pD := pC.gate mLine
    let aLine : Line (paramOracleSignature g nB kB) m (G₁ + G₂ + 1 + 1 + 1) :=
      ⟨.add, ![out₁A.castSucc.castSucc.castSucc,
               Wire.gate (Fin.last (G₁ + G₂ + 1 + 1))]⟩
    let pE := pD.gate aLine
    refine ⟨G₁ + G₂ + 1 + 1 + 1 + 1, pE, .gate (Fin.last _), ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc]
      dsimp only [pE, aLine]
      rw [Program.trace_gate_last]
      change pD.trace (paramOracleInterp g nB kB m) X (out₁A.castSucc.castSucc.castSucc) +
          pD.trace (paramOracleInterp g nB kB m) X (.gate (Fin.last _)) = _
      have h1 : pD.trace (paramOracleInterp g nB kB m) X (out₁A.castSucc.castSucc.castSucc) =
          p₁.trace (paramOracleInterp g nB kB m) X out₁ := by
        dsimp only [pD, pC, pB, pA, out₁A]
        rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc,
          Program.trace_gate_castSucc, trace_appendProg_left]
      have h2 : pD.trace (paramOracleInterp g nB kB m) X (.gate (Fin.last _)) =
          C (coeff (Fin.last len)) *
            aeval (fun j => (inp (Fin.last len) j).polynomial 0)
              (g.poly (n' (Fin.last len)).val (k' (Fin.last len)).val) := by
        dsimp only [pD, mLine]
        rw [Program.trace_gate_last]
        change pC.trace (paramOracleInterp g nB kB m) X (.gate (Fin.last _)) *
            pC.trace (paramOracleInterp g nB kB m) X ((Wire.gate (Fin.last _)).castSucc) = _
        have hc : pC.trace (paramOracleInterp g nB kB m) X (.gate (Fin.last _)) =
            C (coeff (Fin.last len)) := by
          dsimp only [pC, cLine]
          rw [Program.trace_gate_last]; rfl
        have ho : pC.trace (paramOracleInterp g nB kB m) X ((Wire.gate (Fin.last _)).castSucc) =
            aeval (fun j => (inp (Fin.last len) j).polynomial 0)
              (g.poly (n' (Fin.last len)).val (k' (Fin.last len)).val) := by
          dsimp only [pC, pB, oLine]
          rw [Program.trace_gate_castSucc, Program.trace_gate_last]
          change aeval (fun j => pA.trace (paramOracleInterp g nB kB m) X (outs₂A j))
            (g.poly (n' (Fin.last len)).val (k' (Fin.last len)).val) = _
          have hfn : (fun j => pA.trace (paramOracleInterp g nB kB m) X (outs₂A j)) =
              (fun j => (inp (Fin.last len) j).polynomial 0) := funext fun j => by
            dsimp only [pA, outs₂A]
            rw [trace_appendProg_right]
            simpa only [Program.trace_input] using houts₂ j
          rw [hfn]
        rw [hc, ho]
      rw [h1, h2, hout₁]
    · dsimp only [pE, pD, pC, pB, pA]
      rw [sum_cost_gate_aux, sum_cost_gate_aux, sum_cost_gate_aux, sum_cost_gate_aux,
        sum_cost_appendProg]
      have hco : ParamOracleOp.cost oLine.op = g.vars (n' (Fin.last len)).val + 1 := rfl
      have hcc : ParamOracleOp.cost cLine.op = 1 := rfl
      have hcm : ParamOracleOp.cost mLine.op = 1 := rfl
      have hca : ParamOracleOp.cost aLine.op = 1 := rfl
      rw [hco, hcc, hcm, hca]
      have hVn := hV (Fin.last len)
      have hmul : g.vars (n' (Fin.last len)).val * B ≤ V * B := Nat.mul_le_mul_right B hVn
      rw [Nat.succ_mul]
      omega

/-- Helper reducing `IsFptCReduction f g` to expressing each `f.poly n k` as an fpt-bounded
linear combination of oracle calls `g.poly n' k'` with circuit-computed inputs. -/
theorem isFptCReduction_of_linearComb {f g : ParamPolynomialFamily K}
    (hgvars : PolynomiallyBounded g.vars)
    (q s t : ℕ → ℕ) (hq : PolynomiallyBounded q)
    (bTerms bSize : ℕ → ℕ → ℕ) (hbTerms : FptBounded bTerms) (hbSize : FptBounded bSize)
    (hrep : ∀ n k, ∃ (T : ℕ), T ≤ bTerms n k ∧
      ∃ (coeff : Fin T → K) (n' : Fin T → ℕ) (k' : Fin T → ℕ)
        (h : ∀ idx : Fin T, Fin (g.vars (n' idx)) → MvPolynomial (Fin (f.vars n)) K),
        (∀ idx, n' idx ≤ q n * s k) ∧
        (∀ idx, k' idx ≤ t k) ∧
        (∀ idx j, ∃ c : Circuit (arithSignature K) (f.vars n) 1,
          c.polynomial 0 = h idx j ∧ c.size ≤ bSize n k) ∧
        f.poly n k = ∑ idx : Fin T, C (coeff idx) * aeval (h idx) (g.poly (n' idx) (k' idx))) :
    IsFptCReduction f g := by
  obtain ⟨cV, dV, hVpoly⟩ := polynomiallyBounded_iff_le.1 hgvars
  let V : ℕ → ℕ → ℕ := fun n k => cV * (q n * s k + 1) ^ dV
  have hVFpt : FptBounded V :=
    (FptBounded.const cV).mul
      ((((FptBounded.of_poly hq).mul (FptBounded.of_param s)).add (FptBounded.const 1)).pow dV)
  have hspec : ∀ n k,
      ∃ c : Circuit (paramOracleSignature g (q n * s k) (t k)) (f.vars n) 1,
        oracleCircuitPoly c 0 = f.poly n k ∧
        oracleCircuitSize c ≤ bTerms n k * (V n k * bSize n k + V n k + 4) + 1 := by
    intro n k
    obtain ⟨T, hT, coeff, n', k', h, hn', hk', hCirc, hEq⟩ := hrep n k
    choose inp hinpPoly hinpSize using hCirc
    have hVbound : ∀ idx : Fin T, g.vars (n' idx) ≤ V n k := fun idx =>
      (hVpoly (n' idx)).trans
        (Nat.mul_le_mul_left cV (Nat.pow_le_pow_left (Nat.add_le_add_right (hn' idx) 1) dV))
    obtain ⟨c, hcPoly, hcSize⟩ := exists_oracleCircuit_linearComb
      (g := g) (nB := q n * s k) (kB := t k) (B := bSize n k) (V := V n k)
      coeff (fun idx => ⟨n' idx, Nat.lt_succ_of_le (hn' idx)⟩)
      (fun idx => ⟨k' idx, Nat.lt_succ_of_le (hk' idx)⟩)
      hVbound inp hinpSize
    refine ⟨c, ?_, hcSize.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hT) 1)⟩
    rw [hcPoly, hEq]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hfn : (fun j => (inp idx j).polynomial 0) = h idx := funext fun j => hinpPoly idx j
    rw [hfn]
  choose c hcPoly hcSize using hspec
  refine ⟨q, s, t, hq, c, ?_, hcPoly⟩
  exact ((hbTerms.mul (((hVFpt.mul hbSize).add hVFpt).add (FptBounded.const 4))).add
    (FptBounded.const 1)).mono_of_le hcSize

end OracleLinearComb

end Papers.lipics_ipec_2019_3
