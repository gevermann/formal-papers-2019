module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Bournez and Arnaud Durand, "Recursion
   Schemes, Discrete Differential Equations and Characterization of Polynomial Time Computations",
   lipics-mfcs-2019-23, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2019.23. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
public import Papers.lipics_mfcs_2019_23.TMSimulation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characterization `DL = FPTIME` and Example 37 (Section 6, Part 2)

Completes Section 6 of Bournez and Durand (MFCS 2019):
- ODE simulation of arbitrary polynomial-time register machines (`rmSimODE`, `rmSimSol_eq`,
  `natInDL_of_rmComputableInPolyTime`).
- Full equivalence `DL = FPTIME` for natural-valued (`natInDL_iff_computableInPolyTime`),
  integer-valued (`inDL1_iff_computableInPolyTime`), and vectorial (`inDL_iff_computableInPolyTime`)
  functions (Theorem 38).
- Remaining primitives of Example 37 (`inDL_natDiv`, `inDL_natSqrt`, `inDL_suffix`), together
  with the literal refutation `not_natInDL_twoPowSqrt` of `2^{⌊√x⌋} ∈ DL` and the repaired
  `inDL_twoPowSqrtBitLen` (`2^{⌊√(ℓ(x))⌋} ∈ DL`).
-/

public section

namespace Papers.lipics_mfcs_2019_23

open Turing.MultiTapeTM ComputableInPolyTime Cslib

private theorem lenZ_intSucc_cases (x : ℕ) :
    (lenZ ((x + 1 : ℕ) : ℤ) - lenZ (x : ℤ) = 0 ∧
      bitLen ((x + 1 : ℕ) : ℤ) = bitLen (x : ℤ)) ∨
    (lenZ ((x + 1 : ℕ) : ℤ) - lenZ (x : ℤ) = 1 ∧
      bitLen ((x + 1 : ℕ) : ℤ) = bitLen (x : ℤ) + 1) := by
  have hdiff : bitLen ((x + 1 : ℕ) : ℤ) = bitLen (x : ℤ) ∨
      bitLen ((x + 1 : ℕ) : ℤ) = bitLen (x : ℤ) + 1 := by
    by_cases hx0 : x = 0
    · subst hx0; decide
    · have hb1 : bitLen (x : ℤ) = x.size := bitLen_eq_size_of_ne_zero hx0
      have hb2 : bitLen ((x + 1 : ℕ) : ℤ) = (x + 1).size :=
        bitLen_eq_size_of_ne_zero (Nat.succ_ne_zero x)
      rw [hb1, hb2]
      have hle1 : x.size ≤ (x + 1).size := Nat.size_le_size (Nat.le_succ x)
      have hle2 : (x + 1).size ≤ x.size + 1 := by
        have h1 : (x + 1).size ≤ max x.size 1 + 1 := Nat.size_add_le_max x 1
        have hxpos : 1 ≤ x.size := Nat.lt_size.mpr (by omega)
        omega
      omega
  rcases hdiff with heq | hsucc
  · left
    refine ⟨?_, heq⟩
    rw [lenZ_eq, lenZ_eq, heq, sub_self]
  · right
    refine ⟨?_, hsucc⟩
    rw [lenZ_eq, lenZ_eq, hsucc, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]

/-! ### Simulating Register Machines by Linear Length-ODEs -/

/-- Encode a register-machine state `st : RMState k` as an integer vector of length `k + 2`,
putting register `R_j` at index `j.castSucc` and `pc` at index `Fin.last (k + 1)`. -/
@[expose] def rmToVec (k : ℕ) (st : RMState k) : Fin (k + 2) → ℤ :=
  fun i => if h : i.val ≤ k then (st.regs ⟨i.val, by omega⟩ : ℤ) else (st.pc : ℤ)

theorem rmToVec_eq (k : ℕ) (st : RMState k) :
    rmToVec k st =
      fun i => if h : i.val ≤ k then (st.regs ⟨i.val, by omega⟩ : ℤ) else (st.pc : ℤ) := rfl

@[simp]
theorem rmToVec_reg {k : ℕ} (st : RMState k) (j : Fin (k + 1)) :
    rmToVec k st j.castSucc = (st.regs j : ℤ) := by
  have hj : j.castSucc.val ≤ k := Nat.le_of_lt_succ j.isLt
  simp only [rmToVec_eq k st, eq_true hj, dite_true]
  rfl

@[simp]
theorem rmToVec_pc {k : ℕ} (st : RMState k) :
    rmToVec k st (Fin.last (k + 1)) = (st.pc : ℤ) := by
  have hnot : ¬ (Fin.last (k + 1)).val ≤ k := by simp
  simp only [rmToVec_eq k st, eq_false hnot, dite_false]

/-- Initial condition vector for ODE simulation of a register machine with `p` inputs. -/
@[expose] def rmSimInit (k p : ℕ) (y : Fin p → ℕ) : Fin (k + 2) → ℤ :=
  fun i => if _ : i.val = 0 then 0
    else if h : i.val ≤ p then (y ⟨i.val - 1, by omega⟩ : ℤ) else 0

theorem rmSimInit_eq (k p : ℕ) (y : Fin p → ℕ) :
    rmSimInit k p y =
      fun i => if _ : i.val = 0 then 0
        else if h : i.val ≤ p then (y ⟨i.val - 1, by omega⟩ : ℤ) else 0 := rfl

theorem rmSimInit_eq_rmToVec {k p : ℕ} (hp : p ≤ k) (y : Fin p → ℕ) :
    rmSimInit k p y = rmToVec k (rmInit y) := by
  funext i
  by_cases hi0 : i.val = 0
  · simp [rmSimInit, rmToVec, rmInit_regs_eq, hi0]
  · by_cases hip : i.val ≤ p
    · have hle : i.val ≤ k := by omega
      have h1 : 1 ≤ i.val := by omega
      simp [rmSimInit, rmToVec, rmInit_regs_eq, hi0, hip, eq_true hle, h1]
    · by_cases hik : i.val ≤ k
      · simp [rmSimInit, rmToVec, rmInit_regs_eq, hi0, hip, eq_true hik]
      · simp [rmSimInit, rmToVec, rmInit_pc, hi0, hip, eq_false hik]

theorem rmSimInit_inDL (k p : ℕ) : InDL (rmSimInit k p) := by
  refine InDL.vec fun i => ?_
  by_cases hi0 : i.val = 0
  · refine inDL_of_eq (InDL.zero (p := p) (k := 1)) fun y => ?_
    funext _; simp [rmSimInit, hi0]
  · by_cases hip : i.val ≤ p
    · refine inDL_of_eq (InDL.proj (p := p) ⟨i.val - 1, by omega⟩) fun y => ?_
      funext _; simp [rmSimInit, hi0, hip]
    · refine inDL_of_eq (InDL.zero (p := p) (k := 1)) fun y => ?_
      funext _; simp [rmSimInit, hi0, hip]

private def eqIntPoly {V : Type*} (a b : SgPoly V) : SgPoly V :=
  .sub (.const 1) (.add (.sg (.sub a b)) (.sg (.sub b a)))

private theorem eqIntPoly_degInFin {d : ℕ} {ι : Type*} (a b : SgPoly (Fin d ⊕ ι)) :
    (eqIntPoly a b).degInFin = 0 := rfl

private theorem eqIntPoly_eval {V : Type*} (env : V → ℤ) (a b : SgPoly V) :
    (eqIntPoly a b).eval env = if a.eval env = b.eval env then 1 else 0 := by
  simp only [eqIntPoly, SgPoly.eval_const, SgPoly.eval_add, SgPoly.eval_sub, SgPoly.eval_sg,
    sgInt_eq]
  by_cases heq : a.eval env = b.eval env
  · simp [heq]
  · rcases lt_or_gt_of_ne heq with h | h <;> simp [heq, h, not_lt.mpr h.le]

private def sgFinSum {V : Type*} : (n : ℕ) → (Fin n → SgPoly V) → SgPoly V
  | 0, _ => .const 0
  | n + 1, f => .add (sgFinSum n (fun i => f i.castSucc)) (f (Fin.last n))

private theorem sgFinSum_degInFin {d : ℕ} {ι : Type*} :
    ∀ (n : ℕ) (f : Fin n → SgPoly (Fin d ⊕ ι)),
      (∀ i, (f i).degInFin = 0) → (sgFinSum n f).degInFin = 0
  | 0, _, _ => rfl
  | n + 1, f, hf => by
    simp [sgFinSum, SgPoly.degInFin, sgFinSum_degInFin n _ (fun i => hf i.castSucc),
      hf (Fin.last n)]

private theorem sgFinSum_eval {V : Type*} (env : V → ℤ) :
    ∀ (n : ℕ) (f : Fin n → SgPoly V),
      (sgFinSum n f).eval env = ∑ i : Fin n, (f i).eval env
  | 0, _ => by simp [sgFinSum, SgPoly.eval]
  | n + 1, f => by
    simp [sgFinSum, SgPoly.eval, Fin.sum_univ_castSucc, sgFinSum_eval env n]

private def rmInstrA {k p : ℕ} (ins : RMInstr k) (i j : Fin (k + 2)) :
    SgPoly (LinearODEVar (k + 2) 0 p) :=
  match ins with
  | .addReg dst src =>
      if i = dst.castSucc ∧ j = src.castSucc then .const 1 else .const 0
  | .subReg dst src =>
      let cPos : SgPoly (LinearODEVar (k + 2) 0 p) :=
        .sg (.sub (.var (.inl dst.castSucc)) (.var (.inl src.castSucc)))
      .add
        (if i = dst.castSucc ∧ j = src.castSucc then .sub (.const 0) cPos else .const 0)
        (if i = dst.castSucc ∧ j = dst.castSucc then .sub cPos (.const 1) else .const 0)
  | .setZero dst =>
      if i = dst.castSucc ∧ j = dst.castSucc then .const (-1) else .const 0
  | .setOne dst =>
      if i = dst.castSucc ∧ j = dst.castSucc then .const (-1) else .const 0
  | .jz reg _ =>
      let cNZ : SgPoly (LinearODEVar (k + 2) 0 p) := .sg (.var (.inl reg.castSucc))
      if i = Fin.last (k + 1) ∧ j = Fin.last (k + 1) then .sub cNZ (.const 1) else .const 0
  | .halt => .const 0

private def rmInstrB {k p : ℕ} (ins : RMInstr k) (i : Fin (k + 2)) :
    SgPoly (LinearODEVar (k + 2) 0 p) :=
  match ins with
  | .addReg _ _ => if i = Fin.last (k + 1) then .const 1 else .const 0
  | .subReg _ _ => if i = Fin.last (k + 1) then .const 1 else .const 0
  | .setZero _ => if i = Fin.last (k + 1) then .const 1 else .const 0
  | .setOne dst =>
      if i = dst.castSucc ∨ i = Fin.last (k + 1) then .const 1 else .const 0
  | .jz reg target =>
      let cNZ : SgPoly (LinearODEVar (k + 2) 0 p) := .sg (.var (.inl reg.castSucc))
      if i = Fin.last (k + 1) then
        .add cNZ (.mul (.sub (.const 1) cNZ) (.const (target : ℤ)))
      else .const 0
  | .halt => .const 0

private theorem rmInstrA_deg {k p : ℕ} (ins : RMInstr k) (i j : Fin (k + 2)) :
    (rmInstrA (p := p) ins i j).degInFin = 0 := by
  cases ins with
  | addReg _ _ | setZero _ | setOne _ | jz _ _ =>
      dsimp only [rmInstrA]; split_ifs <;> rfl
  | halt => rfl
  | subReg _ _ =>
      dsimp only [rmInstrA]
      simp only [SgPoly.degInFin_add, Nat.max_eq_zero_iff]
      split_ifs <;> simp [SgPoly.degInFin_const, SgPoly.degInFin_sub, SgPoly.degInFin_sg]

private theorem rmInstrB_deg {k p : ℕ} (ins : RMInstr k) (i : Fin (k + 2)) :
    (rmInstrB (p := p) ins i).degInFin = 0 := by
  cases ins with
  | addReg _ _ | subReg _ _ | setZero _ | setOne _ | jz _ _ =>
      dsimp only [rmInstrB]; split_ifs <;> rfl
  | halt => rfl

/-- Essentially linear ODE data encoding one step of register machine program `prog`. -/
def rmSimODE (k p : ℕ) (prog : RMProgram k) :
    EssentiallyLinearODEData (k + 2) 0 p where
  A i j := sgFinSum prog.length fun l =>
    .mul (eqIntPoly (.var (.inl (Fin.last (k + 1)))) (.const (l.val : ℤ)))
      (rmInstrA (prog.get l) i j)
  B i := sgFinSum prog.length fun l =>
    .mul (eqIntPoly (.var (.inl (Fin.last (k + 1)))) (.const (l.val : ℤ)))
      (rmInstrB (prog.get l) i)
  hA_deg i j := sgFinSum_degInFin _ _ fun l => by
    simp [SgPoly.degInFin_mul, eqIntPoly_degInFin, rmInstrA_deg]
  hB_deg i := sgFinSum_degInFin _ _ fun l => by
    simp [SgPoly.degInFin_mul, eqIntPoly_degInFin, rmInstrB_deg]

private theorem sgPoly_eval_ite {V : Type*} (env : V → ℤ) (c : Prop) [Decidable c]
    (P Q : SgPoly V) :
    (if c then P else Q).eval env = if c then P.eval env else Q.eval env := by
  split_ifs <;> rfl

private theorem rmInstr_step_eq {k p : ℕ} (prog : RMProgram k) (st : RMState k)
    (l : Fin prog.length) (hl : st.pc = l.val) (hv0 : Fin 0 → ℤ) (x : ℕ) (y : Fin p → ℕ) :
    let v := rmToVec k st
    let env := Sum.elim v (mkLinearAuxEnv (m := 0) (p := p) hv0 x y)
    ∀ i : Fin (k + 2),
      v i + (∑ j : Fin (k + 2), (rmInstrA (p := p) (prog.get l) i j).eval env * v j +
        (rmInstrB (p := p) (prog.get l) i).eval env) =
      rmToVec k (rmStep prog st) i := by
  intro v env i
  have hget : prog.getD st.pc .halt = prog.get l := by
    simp [hl, List.getD_eq_getElem?_getD]
  have hpc_ne : ∀ r : Fin (k + 1), r.castSucc ≠ Fin.last (k + 1) :=
    fun r => Fin.ne_of_val_ne (by simp; omega)
  cases hins : prog.get l with
  | addReg dst src =>
    have hstep : rmStep prog st =
        ⟨st.pc + 1, Function.update st.regs dst (st.regs dst + st.regs src)⟩ := by
      rw [rmStep_eq, hget, hins]
    rw [hstep]
    cases i using Fin.lastCases with
    | cast r =>
      by_cases hr : r = dst
      · subst hr
        simp [rmInstrA, rmInstrB, sgPoly_eval_ite, SgPoly.eval_const, hpc_ne r, v,
          Function.update_self]
      · have hne : r.castSucc ≠ dst.castSucc := fun h => hr (Fin.castSucc_injective _ h)
        simp [rmInstrA, rmInstrB, SgPoly.eval_const, hpc_ne r, hne, v,
          Function.update_of_ne hr]
    | last => simp [rmInstrA, rmInstrB, SgPoly.eval_const, (hpc_ne _).symm, v]
  | subReg dst src =>
    have hstep : rmStep prog st =
        ⟨st.pc + 1, Function.update st.regs dst (st.regs dst - st.regs src)⟩ := by
      rw [rmStep_eq, hget, hins]
    rw [hstep]
    let cP := sgInt (v dst.castSucc - v src.castSucc)
    cases i using Fin.lastCases with
    | cast r =>
      have hsumA : ∑ j : Fin (k + 2), (rmInstrA (p := p) (.subReg dst src) r.castSucc j).eval env *
          v j =
          (if r.castSucc = dst.castSucc then -cP * v src.castSucc else 0) +
          (if r.castSucc = dst.castSucc then (cP - 1) * v dst.castSucc else 0) := by
        simp only [rmInstrA, sgPoly_eval_ite, SgPoly.eval_var, SgPoly.eval_const, SgPoly.eval_add,
          SgPoly.eval_sub, SgPoly.eval_sg, env, Sum.elim_inl]
        simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
        have hs1 : ∑ j : Fin (k + 2),
            (if r.castSucc = dst.castSucc ∧ j = src.castSucc then (0 - cP) * v j else 0) =
            if r.castSucc = dst.castSucc then -cP * v src.castSucc else 0 := by
          by_cases hr : r.castSucc = dst.castSucc
          · simp [hr, Finset.sum_ite_eq', cP]
          · simp [hr]
        have hs2 : ∑ j : Fin (k + 2),
            (if r.castSucc = dst.castSucc ∧ j = dst.castSucc then (cP - 1) * v j else 0) =
            if r.castSucc = dst.castSucc then (cP - 1) * v dst.castSucc else 0 := by
          by_cases hr : r.castSucc = dst.castSucc
          · simp [hr, Finset.sum_ite_eq', cP]
          · simp [hr]
        exact congrArg₂ (· + ·) hs1 hs2
      have hB0 : (rmInstrB (p := p) (.subReg dst src) r.castSucc).eval env = 0 := by
        simp [rmInstrB, hpc_ne r, SgPoly.eval_const]
      rw [hsumA, hB0, add_zero]
      by_cases hr : r = dst
      · subst hr
        simp only [ite_true, rmToVec_reg, Function.update_self, v, cP]
        by_cases hlt : st.regs src < st.regs r
        · have hpos : 0 < (st.regs r : ℤ) - (st.regs src : ℤ) := by omega
          simp only [sgInt_eq, hpos, ↓reduceIte]
          omega
        · have hnpos : ¬ 0 < (st.regs r : ℤ) - (st.regs src : ℤ) := by omega
          simp only [sgInt_eq, hnpos, ↓reduceIte]
          have hsub0 : st.regs r - st.regs src = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlt)
          simp only [hsub0, Nat.cast_zero]
          ring
      · have hne : r.castSucc ≠ dst.castSucc := fun h => hr (Fin.castSucc_injective _ h)
        simp [hne, v, Function.update_of_ne hr]
    | last => simp [rmInstrA, rmInstrB, SgPoly.eval_const, SgPoly.eval_add, (hpc_ne _).symm, v]
  | setZero dst =>
    have hstep : rmStep prog st = ⟨st.pc + 1, Function.update st.regs dst 0⟩ := by
      rw [rmStep_eq, hget, hins]
    rw [hstep]
    cases i using Fin.lastCases with
    | cast r =>
      by_cases hr : r = dst
      · subst hr
        simp [rmInstrA, rmInstrB, sgPoly_eval_ite, SgPoly.eval_const, hpc_ne r, v,
          Function.update_self]
      · have hne : r.castSucc ≠ dst.castSucc := fun h => hr (Fin.castSucc_injective _ h)
        simp [rmInstrA, rmInstrB, SgPoly.eval_const, hpc_ne r, hne, v,
          Function.update_of_ne hr]
    | last => simp [rmInstrA, rmInstrB, SgPoly.eval_const, (hpc_ne _).symm, v]
  | setOne dst =>
    have hstep : rmStep prog st = ⟨st.pc + 1, Function.update st.regs dst 1⟩ := by
      rw [rmStep_eq, hget, hins]
    rw [hstep]
    cases i using Fin.lastCases with
    | cast r =>
      by_cases hr : r = dst
      · subst hr
        simp [rmInstrA, rmInstrB, sgPoly_eval_ite, SgPoly.eval_const, hpc_ne r, v,
          Function.update_self]
      · have hne : r.castSucc ≠ dst.castSucc := fun h => hr (Fin.castSucc_injective _ h)
        simp [rmInstrA, rmInstrB, SgPoly.eval_const, hpc_ne r, hne, v,
          Function.update_of_ne hr]
    | last => simp [rmInstrA, rmInstrB, SgPoly.eval_const, (hpc_ne _).symm, v]
  | jz reg target =>
    have hstep : rmStep prog st =
        ⟨if st.regs reg = 0 then target else st.pc + 1, st.regs⟩ := by
      rw [rmStep_eq, hget, hins]
    rw [hstep]
    cases i using Fin.lastCases with
    | cast r => simp [rmInstrA, rmInstrB, SgPoly.eval_const, hpc_ne r, v]
    | last =>
      simp only [rmInstrA, rmInstrB, sgPoly_eval_ite, SgPoly.eval_var, SgPoly.eval_const,
        SgPoly.eval_add, SgPoly.eval_sub, SgPoly.eval_mul, SgPoly.eval_sg, env, Sum.elim_inl,
        ite_true, true_and, rmToVec_pc, v]
      have hsumA : ∑ j : Fin (k + 2),
          (if j = Fin.last (k + 1) then
            sgInt (rmToVec k st reg.castSucc) - 1 else 0) * rmToVec k st j =
          (sgInt (rmToVec k st reg.castSucc) - 1) * (st.pc : ℤ) := by
        simp [Finset.sum_ite_eq']
      rw [hsumA]
      by_cases hreg : st.regs reg = 0
      · simp [hreg, sgInt_eq]
      · have hpos : 0 < st.regs reg := Nat.pos_of_ne_zero hreg
        simp [hreg, sgInt_eq, hpos]
  | halt =>
    have hstep : rmStep prog st = st := by rw [rmStep_eq, hget, hins]
    rw [hstep]
    simp [rmInstrA, rmInstrB, SgPoly.eval_const, v]

theorem rmSimODE_step_eq {k p : ℕ} (prog : RMProgram k) (st : RMState k)
    (hv0 : Fin 0 → ℤ) (x : ℕ) (y : Fin p → ℕ) :
    (fun i => rmToVec k st i + (rmSimODE k p prog).evalRhs (rmToVec k st) hv0 x y i) =
      rmToVec k (rmStep prog st) := by
  funext i
  let env := Sum.elim (rmToVec k st) (mkLinearAuxEnv hv0 x y)
  have heq_l : ∀ l : Fin prog.length,
      (eqIntPoly (.var (.inl (Fin.last (k + 1))) :
        SgPoly (LinearODEVar (k + 2) 0 p)) (.const (l.val : ℤ))).eval
          (Sum.elim (rmToVec k st) (mkLinearAuxEnv hv0 x y)) =
      if (st.pc : ℤ) = (l.val : ℤ) then (1 : ℤ) else 0 := by
    intro l
    rw [eqIntPoly_eval]
    simp only [SgPoly.eval_var, SgPoly.eval_const, Sum.elim_inl, rmToVec_pc]
  have hrhs : (rmSimODE k p prog).evalRhs (rmToVec k st) hv0 x y i =
      ∑ l : Fin prog.length,
        (if (st.pc : ℤ) = (l.val : ℤ) then (1 : ℤ) else 0) *
          (∑ j : Fin (k + 2),
            (rmInstrA (p := p) (prog.get l) i j).eval env * rmToVec k st j +
            (rmInstrB (p := p) (prog.get l) i).eval env) := by
    simp only [EssentiallyLinearODEData.evalRhs_eq, EssentiallyLinearODEData.evalA_eq,
      EssentiallyLinearODEData.evalB_eq, rmSimODE, Pi.add_apply, Matrix.mulVec, dotProduct,
      sgFinSum_eval]
    simp only [SgPoly.eval_mul]
    simp_rw [heq_l, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, mul_add]
    rfl
  by_cases hpc : st.pc < prog.length
  · let l₀ : Fin prog.length := ⟨st.pc, hpc⟩
    have hrhs_l : (rmSimODE k p prog).evalRhs (rmToVec k st) hv0 x y i =
        ∑ j : Fin (k + 2),
          (rmInstrA (p := p) (prog.get l₀) i j).eval env * rmToVec k st j +
          (rmInstrB (p := p) (prog.get l₀) i).eval env := by
      rw [hrhs]
      have heq : ∀ l : Fin prog.length,
          (if (st.pc : ℤ) = (l.val : ℤ) then (1 : ℤ) else 0) *
            (∑ j : Fin (k + 2),
              (rmInstrA (p := p) (prog.get l) i j).eval env * rmToVec k st j +
              (rmInstrB (p := p) (prog.get l) i).eval env) =
          if l = l₀ then
            ∑ j : Fin (k + 2),
              (rmInstrA (p := p) (prog.get l) i j).eval env * rmToVec k st j +
              (rmInstrB (p := p) (prog.get l) i).eval env
          else 0 := by
        intro l
        by_cases hll : l = l₀
        · subst hll; simp [l₀]
        · have hne : (st.pc : ℤ) ≠ (l.val : ℤ) := by
            intro h
            apply hll
            ext
            dsimp only [l₀]
            omega
          simp [hll, hne]
      simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hrhs_l]
    exact rmInstr_step_eq (p := p) prog st l₀ rfl hv0 x y i
  · have hhalt : prog.getD st.pc .halt = .halt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hpc)]
    rw [rmStep_halt prog st hhalt]
    have hzero : (rmSimODE k p prog).evalRhs (rmToVec k st) hv0 x y i = 0 := by
      rw [hrhs]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hne : (st.pc : ℤ) ≠ (l.val : ℤ) := by omega
      simp [hne]
    rw [hzero, add_zero]

/-- Solution of `rmSimODE` at time `x` agrees with `rmRun prog (rmInit y) (bitLen x - 1)`. -/
theorem rmSimSol_eq {k p : ℕ} (hp : p ≤ k) (prog : RMProgram k)
    (h0 : (Fin (p + 1) → ℕ) → Fin 0 → ℤ) (x : ℕ) (y : Fin p → ℕ) :
    lodeSol (fun t _ => lenZ (t : ℤ)) (rmSimInit k p)
      (fun v t y' => (rmSimODE k p prog).evalRhs v (h0 (Fin.cons t y')) t y') x y =
      rmToVec k (rmRun prog (rmInit y) (bitLen (x : ℤ) - 1)) := by
  induction x with
  | zero =>
    simp [lodeSol_zero, rmSimInit_eq_rmToVec hp y]
  | succ x ih =>
    rw [lodeSol_succ]
    rcases lenZ_intSucc_cases x with ⟨hd, hb⟩ | ⟨hd, hb⟩
    · funext i
      simp only [lodeStep_eq, hd, zero_mul, add_zero, hb]
      exact congrFun ih i
    · have hpos : 1 ≤ bitLen (x : ℤ) := bitLen_pos (x : ℤ)
      have hsub : bitLen ((x + 1 : ℕ) : ℤ) - 1 = (bitLen (x : ℤ) - 1) + 1 := by omega
      rw [hsub, rmRun_succ]
      have hstep :
          lodeStep (fun t _ => lenZ (t : ℤ))
            (fun v t y' => (rmSimODE k p prog).evalRhs v (h0 (Fin.cons t y')) t y')
            (lodeSol (fun t _ => lenZ (t : ℤ)) (rmSimInit k p)
              (fun v t y' => (rmSimODE k p prog).evalRhs v (h0 (Fin.cons t y')) t y') x y)
            x y =
          fun i => rmToVec k (rmRun prog (rmInit y) (bitLen (x : ℤ) - 1)) i +
            (rmSimODE k p prog).evalRhs
              (rmToVec k (rmRun prog (rmInit y) (bitLen (x : ℤ) - 1)))
              (h0 (Fin.cons x y)) x y i := by
        funext i
        simp only [lodeStep_eq, hd, one_mul, ih]
      rw [hstep]
      exact rmSimODE_step_eq prog (rmRun prog (rmInit y) (bitLen (x : ℤ) - 1))
        (h0 (Fin.cons x y)) x y

/-- Auxiliary product `∏ j : Fin n, 2 ^ bitLen (y j)` for bounding polynomial times in `DL`. -/
@[expose] def prodTwoPow : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 1
  | n + 1, y => prodTwoPow n (fun j => y j.castSucc) * 2 ^ bitLen (y (Fin.last n) : ℤ)

theorem prodTwoPow_eq (n : ℕ) (y : Fin n → ℕ) :
    prodTwoPow n y = 2 ^ (∑ j : Fin n, bitLen (y j : ℤ)) := by
  induction n with
  | zero => simp [prodTwoPow]
  | succ n ih =>
    rw [prodTwoPow, ih (fun j => y j.castSucc), ← pow_add, Fin.sum_univ_castSucc]

theorem bitLen_two_mul_prodTwoPow (p : ℕ) (y : Fin p → ℕ) :
    bitLen ((2 * prodTwoPow p y : ℕ) : ℤ) = ∑ j : Fin p, bitLen (y j : ℤ) + 2 := by
  have heq : 2 * prodTwoPow p y = 2 ^ (1 + ∑ j : Fin p, bitLen (y j : ℤ)) := by
    rw [prodTwoPow_eq, pow_add, pow_one]
  rw [heq, bitLen_two_pow]
  omega

theorem inDL_prodTwoPow (n : ℕ) : NatInDL (prodTwoPow n) := by
  induction n with
  | zero => exact inDL_const 1
  | succ n ih =>
    have h1 : NatInDL (fun y : Fin (n + 1) → ℕ => prodTwoPow n (fun j => y j.castSucc)) := by
      have hc := InDL.comp ih (fun j : Fin n => InDL.proj (p := n + 1) j.castSucc)
        (fun _ _ => Int.natCast_nonneg _)
      exact inDL_of_eq hc fun y => by funext i; rfl
    have h2 : NatInDL (fun y : Fin (n + 1) → ℕ => 2 ^ bitLen (y (Fin.last n) : ℤ)) := by
      have hc := InDL.comp inDL_twoPowBitLen
        (fun _ : Fin 1 => InDL.proj (p := n + 1) (Fin.last n))
        (fun _ _ => Int.natCast_nonneg _)
      exact inDL_of_eq hc fun y => by funext i; rfl
    exact inDL_natMul h1 h2

/-- Iterated exponential time clock in `DL` reaching at least `(∑ bitLen (y j) + 2) ^ c` jumps. -/
@[expose] def rmTimeClock (p : ℕ) : ℕ → (Fin p → ℕ) → ℕ
  | 0, _ => 2
  | c + 1, y => 2 ^ (bitLen ((2 * prodTwoPow p y : ℕ) : ℤ) * bitLen (rmTimeClock p c y : ℤ))

theorem rmTimeClock_zero (p : ℕ) (y : Fin p → ℕ) : rmTimeClock p 0 y = 2 := rfl

theorem rmTimeClock_succ (p c : ℕ) (y : Fin p → ℕ) :
    rmTimeClock p (c + 1) y =
      2 ^ (bitLen ((2 * prodTwoPow p y : ℕ) : ℤ) * bitLen (rmTimeClock p c y : ℤ)) := rfl

theorem inDL_rmTimeClock (p c : ℕ) : NatInDL (rmTimeClock p c) := by
  have hQ : NatInDL (fun y : Fin p → ℕ => 2 * prodTwoPow p y) :=
    inDL_natMul (inDL_const 2) (inDL_prodTwoPow p)
  induction c with
  | zero => exact inDL_const 2
  | succ c ih =>
    have hc := inDL_comp2 inDL_twoPowBitLenMul hQ ih
      (fun _ => Int.natCast_nonneg _) (fun _ => Int.natCast_nonneg _)
    exact inDL_of_eq hc fun y => by
      funext i
      simp [rmTimeClock]

theorem rmTimeClock_spec (p c : ℕ) (y : Fin p → ℕ) :
    (∑ j : Fin p, bitLen (y j : ℤ) + 2) ^ c ≤ bitLen (rmTimeClock p c y : ℤ) - 1 := by
  suffices h : ∃ e : ℕ, (∑ j : Fin p, bitLen (y j : ℤ) + 2) ^ c ≤ e ∧ rmTimeClock p c y = 2 ^ e by
    rcases h with ⟨e, he, hval⟩
    rw [hval, bitLen_two_pow]
    omega
  induction c with
  | zero => exact ⟨1, by simp, rfl⟩
  | succ c ih =>
    rcases ih with ⟨e, he, hval⟩
    refine ⟨(∑ j : Fin p, bitLen (y j : ℤ) + 2) * (e + 1), ?_, ?_⟩
    · calc (∑ j : Fin p, bitLen (y j : ℤ) + 2) ^ (c + 1)
          = (∑ j : Fin p, bitLen (y j : ℤ) + 2) *
              (∑ j : Fin p, bitLen (y j : ℤ) + 2) ^ c := by rw [pow_succ']
        _ ≤ (∑ j : Fin p, bitLen (y j : ℤ) + 2) * (e + 1) :=
            Nat.mul_le_mul_left _ (by omega)
    · simp only [rmTimeClock, bitLen_two_mul_prodTwoPow, hval, bitLen_two_pow]

/-- Every register-machine polynomial-time computable function belongs to `NatInDL`. -/
theorem natInDL_of_rmComputableInPolyTime {p : ℕ} {f : (Fin p → ℕ) → ℕ}
    (hf : RMComputableInPolyTime f) :
    NatInDL f := by
  rcases hf with ⟨k, hp, prog, c, hcomp⟩
  let h0 : (Fin (p + 1) → ℕ) → Fin 0 → ℤ := fun _ => 0
  have hode := InDL.lengthODE (rmSimODE k p prog) (rmSimInit_inDL k p) (InDL.zero (p := p + 1) (k :=
    0))
  have hcoord : InDL (fun q : Fin (p + 1) → ℕ => fun _ : Fin 1 =>
      lodeSol (fun t _ => lenZ (t : ℤ)) (rmSimInit k p)
        (fun v t y' => (rmSimODE k p prog).evalRhs v (h0 (Fin.cons t y')) t y')
        (q 0) (q ∘ Fin.succ) 0) :=
    InDL.coord 0 hode
  let argVec : (Fin p → ℕ) → Fin (p + 1) → ℤ :=
    fun y => Fin.cons (rmTimeClock p c y : ℤ) (fun i : Fin p => (y i : ℤ))
  have hargs : ∀ j : Fin (p + 1), InDL (fun y (_ : Fin 1) => argVec y j) := by
    intro j
    exact Fin.cases (inDL_rmTimeClock p c) (fun i => InDL.proj i) j
  have hnn : ∀ j y, 0 ≤ argVec y j := by
    intro j y
    cases j using Fin.cases with
    | zero => simp [argVec]
    | succ i => simp [argVec]
  have hsub := InDL.comp hcoord hargs hnn
  refine inDL_of_eq hsub fun y => ?_
  funext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  have hargEq : (fun j : Fin (p + 1) => (argVec y j).toNat) = Fin.cons (rmTimeClock p c y) y := by
    funext j
    cases j using Fin.cases <;> rfl
  dsimp only
  rw [hargEq]
  have h0eq : (argVec y 0).toNat = rmTimeClock p c y := rfl
  have hsuceq : (Fin.cons (rmTimeClock p c y) y ∘ Fin.succ) = y := funext fun _ => rfl
  rw [h0eq, hsuceq, rmSimSol_eq hp prog h0 (rmTimeClock p c y) y]
  have h0_cast : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := by ext; rfl
  rw [h0_cast, rmToVec_reg]
  obtain ⟨hval, hhalt⟩ := hcomp y
  have hle := rmTimeClock_spec p c y
  rw [rmRun_eq_of_halt prog (rmInit y) hle hhalt, hval]

/-! ### Theorem 38 (`DL = FPTIME`) -/

/-- Theorem 38 (scalar natural version): `f : (Fin p → ℕ) → ℕ` lies in `NatInDL` iff it is
computable in polynomial time (`encPi encNat` to `encNat`). -/
theorem natInDL_iff_computableInPolyTime {p : ℕ} (f : (Fin p → ℕ) → ℕ) :
    NatInDL f ↔ ComputableInPolyTime f (encPi encNat) encNat :=
  ⟨natInDL_subset_computableInPolyTime,
    fun hf => natInDL_of_rmComputableInPolyTime (rmComputableInPolyTime_of_computableInPolyTime hf)⟩

/-- Theorem 38 (scalar integer version): `f : (Fin p → ℕ) → ℤ` lies in `InDL1` iff it is
computable in polynomial time (`encPi encNat` to `encIntBin`). -/
theorem inDL1_iff_computableInPolyTime {p : ℕ} (f : (Fin p → ℕ) → ℤ) :
    InDL1 f ↔ ComputableInPolyTime f (encPi encNat) encIntBin := by
  constructor
  · intro hf
    exact (pi_apply encIntBin 0).comp (inDL_subset_computableInPolyTime hf)
  · intro hf
    let fPos : (Fin p → ℕ) → ℕ := fun y => (f y).toNat
    let fNeg : (Fin p → ℕ) → ℕ := fun y => (-f y).toNat
    have hPos : NatInDL fPos :=
      (natInDL_iff_computableInPolyTime fPos).mpr (intBin_toNat.comp hf)
    have hNeg : NatInDL fNeg :=
      (natInDL_iff_computableInPolyTime fNeg).mpr (intBin_toNat.comp (intBin_neg.comp hf))
    have hSub := inDL_comp2 InDL.sub hPos hNeg
      (fun _ => Int.natCast_nonneg _) (fun _ => Int.natCast_nonneg _)
    refine inDL_of_eq hSub fun y => ?_
    funext i
    simp only [fPos, fNeg, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

/-- Theorem 38 (vectorial version): `f : (Fin p → ℕ) → (Fin k → ℤ)` lies in `InDL` iff it is
computable in polynomial time (`encPi encNat` to `encPi encIntBin`). -/
theorem inDL_iff_computableInPolyTime {p k : ℕ} (f : (Fin p → ℕ) → (Fin k → ℤ)) :
    InDL f ↔ ComputableInPolyTime f (encPi encNat) (encPi encIntBin) := by
  constructor
  · exact inDL_subset_computableInPolyTime
  · intro hf
    refine InDL.vec fun i => ?_
    exact (inDL1_iff_computableInPolyTime (fun y => f y i)).mpr ((pi_apply encIntBin i).comp hf)

/-! ### Remaining Functions of Example 37 (and Literal Refutation of `2^{⌊√x⌋} ∈ DL`) -/

/-- Example 37: Integer floor division `x / y` belongs to `NatInDL`. -/
theorem inDL_natDiv : NatInDL (fun v : Fin 2 → ℕ => v 0 / v 1) :=
  (natInDL_iff_computableInPolyTime _).mpr
    (binary_div' (pi_apply encNat 0) (pi_apply encNat 1))

/-- Example 37: Integer floor square root `⌊√x⌋` belongs to `NatInDL`. -/
theorem inDL_natSqrt : NatInDL (fun v : Fin 1 → ℕ => (v 0).sqrt) :=
  (natInDL_iff_computableInPolyTime _).mpr
    (binary_sqrt' (pi_apply encNat 0))

private theorem foldr_bit_take_bits (x k : ℕ) :
    (x.bits.take (min x.bits.length k)).foldr Nat.bit 0 = x % 2 ^ k := by
  induction k generalizing x with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    by_cases hx0 : x = 0
    · subst hx0; simp
    · let b := decide (x % 2 = 1)
      have hbit : Nat.bit b (x / 2) = x := by
        cases Nat.mod_two_eq_zero_or_one x with
        | inl h0 => simp [b, h0, Nat.bit_val]; omega
        | inr h1 => simp [b, h1, Nat.bit_val]; omega
      have hbits : x.bits = b :: (x / 2).bits := by
        conv_lhs => rw [← hbit]
        exact Nat.bits_append_bit (x / 2) b (fun hz => by
          simp only [b, decide_eq_true_eq]
          omega)
      have hmin : min (b :: (x / 2).bits).length (k + 1) =
          min (x / 2).bits.length k + 1 := by
        simp only [List.length_cons]
        omega
      rw [hbits, hmin, List.take_succ_cons, List.foldr_cons, ih (x / 2), Nat.bit_val,
        Nat.pow_succ']
      cases hmod : Nat.mod_two_eq_zero_or_one x with
      | inl h0 =>
        simp only [b, h0]
        have hx2 : x = 2 * (x / 2) := by omega
        calc 2 * (x / 2 % 2 ^ k) + false.toNat
            = 2 * (x / 2 % 2 ^ k) := rfl
          _ = (2 * (x / 2)) % (2 * 2 ^ k) := (Nat.mul_mod_mul_left 2 (x / 2) (2 ^ k)).symm
          _ = x % (2 * 2 ^ k) := by rw [← hx2]
      | inr h1 =>
        have hlt : 2 * (x / 2 % 2 ^ k) + 1 < 2 * 2 ^ k := by
          have := Nat.mod_lt (x / 2) (pow_pos (by decide : 0 < 2) k)
          omega
        simp only [b, h1, decide_true, Bool.toNat_true]
        have hdecomp : x = (2 * 2 ^ k) * (x / 2 / 2 ^ k) + (2 * (x / 2 % 2 ^ k) + 1) := by
          calc x = 2 * (x / 2) + 1 := by omega
            _ = 2 * (2 ^ k * (x / 2 / 2 ^ k) + x / 2 % 2 ^ k) + 1 := by rw [Nat.div_add_mod]
            _ = (2 * 2 ^ k) * (x / 2 / 2 ^ k) + (2 * (x / 2 % 2 ^ k) + 1) := by ring
        conv_rhs => rw [hdecomp]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Example 37: The `y`-bit binary suffix `suffix(x, y) = x % 2 ^ y` belongs to `NatInDL`. -/
theorem inDL_suffix : NatInDL (fun v : Fin 2 → ℕ => v 0 % 2 ^ v 1) := by
  refine (natInDL_iff_computableInPolyTime _).mpr ?_
  have hbits : ComputableInPolyTime (fun v : Fin 2 → ℕ => (v 0).bits)
      (encPi encNat) encBits :=
    natBits.comp (pi_apply encNat 0)
  have hlen : ComputableInPolyTime (fun v : Fin 2 → ℕ => (v 0).bits.length)
      (encPi encNat) encUnary :=
    (length encBool).comp hbits
  have hmin : ComputableInPolyTime (fun v : Fin 2 → ℕ => min (v 0).bits.length (v 1))
      (encPi encNat) encUnary :=
    binary_min_unary' hlen (pi_apply encNat 1)
  have htake := bitsTakeWithInput hbits hmin
  refine (bitsToNat.comp htake).of_enc_eq fun v => congrArg encNat ?_
  exact (foldr_bit_take_bits (v 0) (v 1)).symm

private theorem poly_lt_two_pow_exists (c d : ℕ) : ∃ k : ℕ, c * (4 * k + 4) ^ d < 2 ^ k := by
  let A : ℕ := (c + 1) * (4 * (d + 2)) ^ d
  let m : ℕ := A + 1
  refine ⟨(d + 1) * m, ?_⟩
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hm_pow : m + 1 ≤ 2 ^ m := by
    have hge : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ 2 ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0; decide
        · have := ih (by omega)
          rw [pow_succ']
          omega
    exact hge m hm1
  have hk1 : 4 * ((d + 1) * m) + 4 ≤ (4 * (d + 2)) * (m + 1) := by nlinarith
  have hpow1 : (4 * ((d + 1) * m) + 4) ^ d ≤ (4 * (d + 2)) ^ d * (m + 1) ^ d := by
    calc (4 * ((d + 1) * m) + 4) ^ d ≤ ((4 * (d + 2)) * (m + 1)) ^ d :=
        Nat.pow_le_pow_left hk1 d
      _ = (4 * (d + 2)) ^ d * (m + 1) ^ d := mul_pow _ _ d
  have hpow2 : (m + 1) ^ d ≤ (2 ^ m) ^ d := Nat.pow_le_pow_left hm_pow d
  have hA : A < 2 ^ m := Nat.lt_trans (Nat.lt_succ_self A) Nat.lt_two_pow_self
  have hpos_pow : 0 < (2 ^ m) ^ d := pow_pos (pow_pos (by decide : 0 < 2) m) d
  calc c * (4 * ((d + 1) * m) + 4) ^ d
      ≤ (c + 1) * ((4 * (d + 2)) ^ d * (m + 1) ^ d) :=
        Nat.mul_le_mul (Nat.le_succ c) hpow1
    _ = A * (m + 1) ^ d := by ring
    _ ≤ A * (2 ^ m) ^ d := Nat.mul_le_mul_left A hpow2
    _ < (2 ^ m) * (2 ^ m) ^ d := Nat.mul_lt_mul_of_pos_right hA hpos_pow
    _ = (2 ^ m) ^ (d + 1) := (pow_succ' (2 ^ m) d).symm
    _ = 2 ^ ((d + 1) * m) := by rw [← pow_mul, Nat.mul_comm]

/-- Literal refutation of Example 37 (`2^{⌊√x⌋} ∈ DL`): `y ↦ 2 ^ Nat.sqrt (y 0)` has exponential
output bit-length relative to input bit-length and hence cannot belong to `NatInDL`. -/
theorem not_natInDL_twoPowSqrt :
    ¬ NatInDL (fun y : Fin 1 → ℕ => 2 ^ Nat.sqrt (y 0)) := by
  intro hdl
  have hpoly := natInDL_subset_computableInPolyTime hdl
  obtain ⟨c, d, hbd⟩ := hpoly.polyBounded_length.exists_le
  obtain ⟨k, hk⟩ := poly_lt_two_pow_exists c d
  let y : Fin 1 → ℕ := fun _ => 2 ^ (2 * k)
  have hysqrt : Nat.sqrt (2 ^ (2 * k)) = 2 ^ k := by
    have hsq : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by
      rw [← pow_add, two_mul]
    rw [hsq, Nat.sqrt_eq]
  have hout_len : (encNat (2 ^ Nat.sqrt (y 0))).length = 2 ^ k + 1 := by
    dsimp only [y]
    rw [hysqrt, encNat_apply, Nat.size_eq_bits_len, Nat.size_pow]
  have hin_len : (encPi encNat y).length ≤ 4 * k + 3 := by
    have hle := length_encPi_le encNat y (bound := 2 * k + 1) fun j => by
      dsimp only [y]
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_pow]
    have hle1 : (encPi encNat y).length ≤ 1 * (2 * (2 * k + 1) + 1) := by
      simpa only [Fintype.card_fin] using hle
    omega
  have hbd_y := hbd y
  rw [hout_len] at hbd_y
  have hpow : ((encPi encNat y).length + 1) ^ d ≤ (4 * k + 4) ^ d :=
    Nat.pow_le_pow_left (by omega) d
  have hmul := Nat.mul_le_mul_left c hpow
  omega

/-- Repaired Example 37: `y ↦ 2 ^ Nat.sqrt (bitLen (y 0 : ℤ))` belongs to `NatInDL`. -/
theorem inDL_twoPowSqrtBitLen :
    NatInDL (fun y : Fin 1 → ℕ => 2 ^ Nat.sqrt (bitLen (y 0 : ℤ))) := by
  refine (natInDL_iff_computableInPolyTime _).mpr ?_
  have hbl : ComputableInPolyTime (fun y : Fin 1 → ℕ => bitLen (y 0 : ℤ))
      (encPi encNat) encUnary :=
    bitLen_computableInPolyTime.comp (intBin_natCast.comp (pi_apply encNat 0))
  have hsqrt_bin : ComputableInPolyTime (fun y : Fin 1 → ℕ => Nat.sqrt (bitLen (y 0 : ℤ)))
      (encPi encNat) encNat :=
    binary_sqrt' (unary_to_binary.comp hbl)
  have hsqrt_unary : ComputableInPolyTime (fun y : Fin 1 → ℕ => Nat.sqrt (bitLen (y 0 : ℤ)))
      (encPi encNat) encUnary :=
    (binary_min_unary' hbl hsqrt_bin).of_enc_eq fun y => congrArg encUnary
      (Nat.min_eq_right (Nat.sqrt_le_self _)).symm
  exact binary_two_pow.comp hsqrt_unary

end Papers.lipics_mfcs_2019_23
