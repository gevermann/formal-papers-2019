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

public import Papers.lipics_mfcs_2019_23.DL

import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Register Machines and Structured Relocatable Subroutines

This module formalizes the register machine model used in Section 6 (Proof of Theorem 38) of
Bournez and Durand (MFCS 2019):
- Register machines (`RMInstr`, `RMProgram`, `RMState`, `rmInit`, `rmStep`, `rmRun`) with
  `k + 1` registers `R_0, ..., R_k` and instructions `addReg`, `subReg`, `setZero`, `setOne`,
  `jz`, and `halt`.
- Polynomial-time computability on register machines (`RMComputesInTime`,
  `RMComputableInPolyTime`).
- Structured relocatable block combinators (`BlockWF`, `BlockRuns`, `blockSeq`, `blockIfZero`,
  `blockWhileNZ`) together with arithmetic, comparison, and base-4 stack primitives (`bCopy`,
  `bSetConst`, `bMul2`, `bMul4PushReg`, `bMul4PushConst`, `bIfEqConst`, `bDivMod2`, `bDivMod4`).
-/

public section

namespace Papers.lipics_mfcs_2019_23

open Turing Turing.MultiTapeTM

/-! ### Register Machine Model (Bournez–Durand Section 6) -/

/-- An instruction of a register machine acting on registers `R_0, ..., R_k`. -/
inductive RMInstr (k : ℕ) where
  | addReg (dst src : Fin (k + 1))
  | subReg (dst src : Fin (k + 1))
  | setZero (dst : Fin (k + 1))
  | setOne (dst : Fin (k + 1))
  | jz (reg : Fin (k + 1)) (target : ℕ)
  | halt
  deriving DecidableEq

/-- A register machine program is a finite list of labeled instructions. -/
abbrev RMProgram (k : ℕ) := List (RMInstr k)

/-- Configuration of a register machine: program counter `pc` and register file `regs`. -/
@[ext]
structure RMState (k : ℕ) where
  /-- Current instruction index (program counter). -/
  pc : ℕ
  /-- Register file mapping each register `R_i` (`i : Fin (k + 1)`) to its value. -/
  regs : Fin (k + 1) → ℕ

/-- Initial state with inputs `y : Fin p → ℕ` in registers `R_1, ..., R_p`
and `0` in `R_0` and all remaining registers. -/
@[expose] def rmInit {k p : ℕ} (y : Fin p → ℕ) : RMState k where
  pc := 0
  regs j := if _ : 1 ≤ j.val ∧ j.val ≤ p then y ⟨j.val - 1, by omega⟩ else 0

/-- Initial program counter of `rmInit` is `0`. -/
@[simp]
theorem rmInit_pc {k p : ℕ} (y : Fin p → ℕ) : (rmInit (k := k) y).pc = 0 := rfl

theorem rmInit_regs_eq {k p : ℕ} (y : Fin p → ℕ) (j : Fin (k + 1)) :
    (rmInit (k := k) y).regs j =
      if _ : 1 ≤ j.val ∧ j.val ≤ p then y ⟨j.val - 1, by omega⟩ else 0 := rfl

/-- Initial input register `1 + j` holds `y j`. -/
theorem rmInit_regs_in {k p : ℕ} (y : Fin p → ℕ) (j : Fin p) (h : 1 + j.val < k + 1) :
    (rmInit (k := k) y).regs ⟨1 + j.val, h⟩ = y j := by
  simp only [rmInit]
  split_ifs with hcond
  · congr 1; ext; simp
  · exfalso; exact hcond ⟨by omega, by omega⟩

/-- Initial register `R_j` with `j = 0` or `p + 1 ≤ j` is `0`. -/
theorem rmInit_regs_zero {k p : ℕ} (y : Fin p → ℕ) (j : Fin (k + 1))
    (h : j.val = 0 ∨ p + 1 ≤ j.val) :
    (rmInit (k := k) y).regs j = 0 := by
  simp only [rmInit]
  split_ifs with hcond
  · exfalso; omega
  · rfl

/-- Single execution step of register machine `prog` from state `st`. -/
@[expose] def rmStep {k : ℕ} (prog : RMProgram k) (st : RMState k) : RMState k :=
  match prog.getD st.pc .halt with
  | .addReg dst src =>
      ⟨st.pc + 1, Function.update st.regs dst (st.regs dst + st.regs src)⟩
  | .subReg dst src =>
      ⟨st.pc + 1, Function.update st.regs dst (st.regs dst - st.regs src)⟩
  | .setZero dst =>
      ⟨st.pc + 1, Function.update st.regs dst 0⟩
  | .setOne dst =>
      ⟨st.pc + 1, Function.update st.regs dst 1⟩
  | .jz reg target =>
      ⟨if st.regs reg = 0 then target else st.pc + 1, st.regs⟩
  | .halt => st

theorem rmStep_eq {k : ℕ} (prog : RMProgram k) (st : RMState k) :
    rmStep prog st =
      match prog.getD st.pc .halt with
      | .addReg dst src =>
          ⟨st.pc + 1, Function.update st.regs dst (st.regs dst + st.regs src)⟩
      | .subReg dst src =>
          ⟨st.pc + 1, Function.update st.regs dst (st.regs dst - st.regs src)⟩
      | .setZero dst =>
          ⟨st.pc + 1, Function.update st.regs dst 0⟩
      | .setOne dst =>
          ⟨st.pc + 1, Function.update st.regs dst 1⟩
      | .jz reg target =>
          ⟨if st.regs reg = 0 then target else st.pc + 1, st.regs⟩
      | .halt => st := rfl

/-- Iterate `rmStep` for `t` steps. -/
@[expose] def rmRun {k : ℕ} (prog : RMProgram k) (st : RMState k) (t : ℕ) : RMState k :=
  (rmStep prog)^[t] st

@[simp]
theorem rmRun_zero {k : ℕ} (prog : RMProgram k) (st : RMState k) :
    rmRun prog st 0 = st :=
  Function.iterate_zero_apply (rmStep prog) st

theorem rmRun_succ {k : ℕ} (prog : RMProgram k) (st : RMState k) (t : ℕ) :
    rmRun prog st (t + 1) = rmStep prog (rmRun prog st t) :=
  Function.iterate_succ_apply' (rmStep prog) t st

theorem rmRun_add {k : ℕ} (prog : RMProgram k) (st : RMState k) (a b : ℕ) :
    rmRun prog st (a + b) = rmRun prog (rmRun prog st a) b := by
  rw [rmRun, rmRun, rmRun, Nat.add_comm a b]
  exact Function.iterate_add_apply (rmStep prog) b a st

theorem rmStep_halt {k : ℕ} (prog : RMProgram k) (st : RMState k)
    (h : prog.getD st.pc .halt = .halt) :
    rmStep prog st = st := by
  rw [rmStep_eq prog st, h]

theorem rmRun_eq_of_halt {k : ℕ} (prog : RMProgram k) (st : RMState k) {a b : ℕ}
    (hle : a ≤ b) (hhalt : prog.getD (rmRun prog st a).pc .halt = .halt) :
    rmRun prog st b = rmRun prog st a := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [rmRun_add]
  induction c with
  | zero => simp
  | succ c ih => rw [rmRun_succ, ih (by omega), rmStep_halt _ _ hhalt]

/-- A register machine `prog` computes `f : (Fin p → ℕ) → ℕ` in time `T` if for every input `y`,
starting from `rmInit y`, after `T y` steps it has halted with `f y` in register `R_0`. -/
@[expose] def RMComputesInTime {k p : ℕ} (_ : p ≤ k) (prog : RMProgram k)
    (f : (Fin p → ℕ) → ℕ) (T : (Fin p → ℕ) → ℕ) : Prop :=
  ∀ y : Fin p → ℕ,
    (rmRun prog (rmInit y) (T y)).regs 0 = f y ∧
    prog.getD (rmRun prog (rmInit y) (T y)).pc .halt = .halt

/-- Register-machine polynomial time: some machine computes `f` in time bounded by a polynomial
in the total bit length `∑ j, bitLen (y j)`. -/
@[expose] def RMComputableInPolyTime {p : ℕ} (f : (Fin p → ℕ) → ℕ) : Prop :=
  ∃ (k : ℕ) (hp : p ≤ k) (prog : RMProgram k) (c : ℕ),
    RMComputesInTime hp prog f (fun y => (∑ j : Fin p, bitLen (y j : ℤ) + 2) ^ c)

/-! ### Structured Relocatable RM Blocks -/

/-- Relocate jump targets of an instruction by `off`. -/
@[expose] def RMInstr.shift {k : ℕ} (off : ℕ) : RMInstr k → RMInstr k
  | .jz reg target => .jz reg (target + off)
  | ins => ins

theorem RMInstr.shift_addReg {k : ℕ} (off : ℕ) (dst src : Fin (k + 1)) :
    (RMInstr.addReg dst src).shift off = .addReg dst src := rfl
theorem RMInstr.shift_subReg {k : ℕ} (off : ℕ) (dst src : Fin (k + 1)) :
    (RMInstr.subReg dst src).shift off = .subReg dst src := rfl
theorem RMInstr.shift_setZero {k : ℕ} (off : ℕ) (dst : Fin (k + 1)) :
    (RMInstr.setZero dst).shift off = .setZero dst := rfl
theorem RMInstr.shift_setOne {k : ℕ} (off : ℕ) (dst : Fin (k + 1)) :
    (RMInstr.setOne dst).shift off = .setOne dst := rfl
theorem RMInstr.shift_jz {k : ℕ} (off : ℕ) (reg : Fin (k + 1)) (target : ℕ) :
    (RMInstr.jz reg target).shift off = .jz reg (target + off) := rfl
theorem RMInstr.shift_halt {k : ℕ} (off : ℕ) :
    (RMInstr.halt (k := k)).shift off = .halt := rfl

/-- Every `jz` target in `B` lies in `0 .. B.length`, and there is no `.halt` inside `B`. -/
@[expose] def BlockWF {k : ℕ} (B : RMProgram k) : Prop :=
  ∀ ins ∈ B, (∀ r t, ins = .jz r t → t ≤ B.length) ∧ ins ≠ .halt

/-- The empty block is well-formed. -/
theorem blockWF_empty {k : ℕ} : BlockWF ([] : RMProgram k) :=
  fun _ hx => by simp at hx

private theorem blockWF_shift {k : ℕ} {B : RMProgram k} (hB : BlockWF B) (off L : ℕ)
    (hL : B.length + off ≤ L) {ins : RMInstr k} (hins : ins ∈ B.map (RMInstr.shift off)) :
    (∀ r t, ins = .jz r t → t ≤ L) ∧ ins ≠ .halt := by
  rcases List.mem_map.mp hins with ⟨ins₀, h0, rfl⟩
  cases ins₀ with
  | jz r' t' =>
    have := (hB (.jz r' t') h0).1 r' t' rfl
    refine ⟨fun r t h => ?_, by simp [RMInstr.shift]⟩
    injection h with _ ht
    omega
  | addReg _ _ | subReg _ _ | setZero _ | setOne _ =>
    exact ⟨fun r t h => by simp [RMInstr.shift] at h, by simp [RMInstr.shift]⟩
  | halt => exact ((hB .halt h0).2 rfl).elim

/-- Exact execution of relocatable block `B` from `(0, r₀)` to `(B.length, r₁)` in `steps` steps,
staying inside `[0, B.length)` at every intermediate step. -/
def BlockRuns {k : ℕ} (B : RMProgram k) (r₀ r₁ : Fin (k + 1) → ℕ) (steps : ℕ) : Prop :=
  BlockWF B ∧
  (rmRun B ⟨0, r₀⟩ steps).pc = B.length ∧
  (rmRun B ⟨0, r₀⟩ steps).regs = r₁ ∧
  ∀ s < steps, (rmRun B ⟨0, r₀⟩ s).pc < B.length

private theorem rmStep_relocate {k : ℕ} (host B : RMProgram k) (off : ℕ)
    (hslice : ∀ j < B.length, host.getD (off + j) .halt = (B.getD j .halt).shift off)
    (st : RMState k) (hst : st.pc < B.length) :
    let st' := rmStep B st
    rmStep host ⟨st.pc + off, st.regs⟩ = ⟨st'.pc + off, st'.regs⟩ := by
  have hget : host.getD (st.pc + off) .halt = (B.getD st.pc .halt).shift off := by
    rw [Nat.add_comm]
    exact hslice st.pc hst
  dsimp only
  rw [rmStep, hget, rmStep]
  cases B.getD st.pc .halt with
  | addReg dst src => simp [RMInstr.shift, Nat.add_right_comm]
  | subReg dst src => simp [RMInstr.shift, Nat.add_right_comm]
  | setZero dst => simp [RMInstr.shift, Nat.add_right_comm]
  | setOne dst => simp [RMInstr.shift, Nat.add_right_comm]
  | jz reg target =>
    simp only [RMInstr.shift]
    split_ifs <;> simp [Nat.add_right_comm]
  | halt => rfl

theorem rmRun_relocate {k : ℕ} (host B : RMProgram k) (off : ℕ)
    (hslice : ∀ j < B.length, host.getD (off + j) .halt = (B.getD j .halt).shift off)
    (r₀ r₁ : Fin (k + 1) → ℕ) (steps : ℕ) (hB : BlockRuns B r₀ r₁ steps) :
    rmRun host ⟨off, r₀⟩ steps = ⟨off + B.length, r₁⟩ ∧
    ∀ s < steps,
      off ≤ (rmRun host ⟨off, r₀⟩ s).pc ∧ (rmRun host ⟨off, r₀⟩ s).pc < off + B.length := by
  rcases hB with ⟨_, hpc, hregs, hlt⟩
  suffices h : ∀ t ≤ steps,
      rmRun host ⟨off, r₀⟩ t =
        ⟨(rmRun B ⟨0, r₀⟩ t).pc + off, (rmRun B ⟨0, r₀⟩ t).regs⟩ ∧
      ∀ s < t, off ≤ (rmRun host ⟨off, r₀⟩ s).pc ∧ (rmRun host ⟨off, r₀⟩ s).pc < off + B.length by
    obtain ⟨hEnd, hMid⟩ := h steps le_rfl
    rw [hpc, hregs, Nat.add_comm] at hEnd
    exact ⟨hEnd, hMid⟩
  intro t ht
  induction t with
  | zero => exact ⟨by simp, fun s hs => by omega⟩
  | succ t ih =>
    obtain ⟨ihRun, ihBd⟩ := ih (Nat.le_of_succ_le ht)
    have ht_lt : t < steps := Nat.lt_of_succ_le ht
    have hlt_t : (rmRun B ⟨0, r₀⟩ t).pc < B.length := hlt t ht_lt
    have hstep := rmStep_relocate host B off hslice (rmRun B ⟨0, r₀⟩ t) hlt_t
    constructor
    · rw [rmRun_succ, ihRun, rmRun_succ]
      exact hstep
    · intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
      · exact ihBd s hs
      · rw [ihRun]
        dsimp only
        omega

private theorem getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem shift_zero {k : ℕ} (ins : RMInstr k) : ins.shift 0 = ins := by
  cases ins <;> simp [RMInstr.shift]

/-- Single-instruction block (no `jz` or `halt`). -/
theorem blockRuns_single {k : ℕ} (ins : RMInstr k)
    (hjz : ∀ r t, ins ≠ .jz r t) (hh : ins ≠ .halt) (r₀ : Fin (k + 1) → ℕ) :
    BlockRuns [ins] r₀ (rmStep [ins] ⟨0, r₀⟩).regs 1 := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun s hs => ?_⟩
  · simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨fun r t ht => (hjz r t ht).elim, hh⟩
  · simp only [rmRun_succ, rmRun_zero, rmStep, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some, List.length_singleton]
    cases h : ins with
    | addReg _ _ | subReg _ _ | setZero _ | setOne _ => rfl
    | jz r t => exact (hjz r t h).elim
    | halt => exact (hh h).elim
  · rfl
  · obtain rfl : s = 0 := by omega
    simp

/-- Sequential composition of two relocatable blocks. -/
@[expose] def blockSeq {k : ℕ} (B₁ B₂ : RMProgram k) : RMProgram k :=
  B₁ ++ B₂.map (RMInstr.shift B₁.length)

theorem blockWF_seq {k : ℕ} {B₁ B₂ : RMProgram k} (h₁ : BlockWF B₁) (h₂ : BlockWF B₂) :
    BlockWF (blockSeq B₁ B₂) := by
  intro ins hins
  simp only [blockSeq, List.mem_append] at hins
  rcases hins with h | h
  · exact ⟨fun r t ht => Nat.le_trans ((h₁ ins h).1 r t ht) (by simp [blockSeq]), (h₁ ins h).2⟩
  · exact blockWF_shift h₂ B₁.length (blockSeq B₁ B₂).length
      (by simp [blockSeq, Nat.add_comm]) h

theorem blockRuns_seq {k : ℕ} {B₁ B₂ : RMProgram k} {r₀ r₁ r₂ : Fin (k + 1) → ℕ}
    {s₁ s₂ : ℕ} (h₁ : BlockRuns B₁ r₀ r₁ s₁) (h₂ : BlockRuns B₂ r₁ r₂ s₂) :
    BlockRuns (blockSeq B₁ B₂) r₀ r₂ (s₁ + s₂) := by
  have hslice₁ : ∀ j < B₁.length,
      (blockSeq B₁ B₂).getD (0 + j) .halt = (B₁.getD j .halt).shift 0 := by
    intro j hj
    rw [Nat.zero_add, blockSeq, getD_append_left _ _ _ hj, shift_zero]
  have hslice₂ : ∀ j < B₂.length,
      (blockSeq B₁ B₂).getD (B₁.length + j) .halt = (B₂.getD j .halt).shift B₁.length := by
    intro j hj
    rw [blockSeq, getD_append_right _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  obtain ⟨hEnd₁, hMid₁⟩ := rmRun_relocate (blockSeq B₁ B₂) B₁ 0 hslice₁ r₀ r₁ s₁ h₁
  obtain ⟨hEnd₂, hMid₂⟩ := rmRun_relocate (blockSeq B₁ B₂) B₂ B₁.length hslice₂ r₁ r₂ s₂ h₂
  rw [Nat.zero_add] at hEnd₁
  refine ⟨blockWF_seq h₁.1 h₂.1, ?_, ?_, ?_⟩
  · rw [rmRun_add, hEnd₁, hEnd₂, blockSeq, List.length_append, List.length_map]
  · rw [rmRun_add, hEnd₁, hEnd₂]
  · intro s hs
    have hlen : (blockSeq B₁ B₂).length = B₁.length + B₂.length := by
      simp [blockSeq]
    rw [hlen]
    rcases lt_or_ge s s₁ with hs₁ | hs₁
    · have h := (hMid₁ s hs₁).2
      rw [Nat.zero_add] at h
      exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs₁
      rw [rmRun_add, hEnd₁]
      exact (hMid₂ t (by omega)).2

/-- Conditional branch: if `R[reg] = 0` run `B_then` else run `B_else`, using always-zero `rZero`
for the unconditional jump at the end of `B_else`. -/
def blockIfZero {k : ℕ} (reg rZero : Fin (k + 1)) (B_then B_else : RMProgram k) : RMProgram k :=
  [.jz reg (2 + B_else.length)] ++
    B_else.map (RMInstr.shift 1) ++
    [.jz rZero (2 + B_else.length + B_then.length)] ++
    B_then.map (RMInstr.shift (2 + B_else.length))

theorem blockWF_ifZero {k : ℕ} (reg rZero : Fin (k + 1)) {B_then B_else : RMProgram k}
    (ht : BlockWF B_then) (he : BlockWF B_else) :
    BlockWF (blockIfZero reg rZero B_then B_else) := by
  have hlen : (blockIfZero reg rZero B_then B_else).length =
      2 + B_else.length + B_then.length := by
    simp [blockIfZero, List.length_append, List.length_map]; omega
  intro ins hins
  rw [hlen]
  simp only [blockIfZero, List.mem_append, List.mem_singleton] at hins
  rcases hins with ((rfl | h) | rfl) | h
  · refine ⟨fun r t h => ?_, by simp⟩
    injection h with _ h'; omega
  · exact blockWF_shift he 1 (2 + B_else.length + B_then.length) (by omega) h
  · refine ⟨fun r t h => ?_, by simp⟩
    injection h with _ h'; omega
  · exact blockWF_shift ht (2 + B_else.length) (2 + B_else.length + B_then.length) (by omega) h

private theorem getD_ifZero_zero {k : ℕ} (reg rZero : Fin (k + 1)) (B_then B_else : RMProgram k) :
    (blockIfZero reg rZero B_then B_else).getD 0 .halt = .jz reg (2 + B_else.length) := by
  simp [blockIfZero, List.getD_eq_getElem?_getD]

private theorem getD_cons_succ {α : Type*} (a : α) (l : List α) (d : α) (j : ℕ) :
    (a :: l).getD (1 + j) d = l.getD j d := by
  rw [Nat.add_comm]
  simp [List.getD_eq_getElem?_getD]

private theorem getD_ifZero_jumpEnd {k : ℕ} (reg rZero : Fin (k + 1))
    (B_then B_else : RMProgram k) :
    (blockIfZero reg rZero B_then B_else).getD (1 + B_else.length) .halt =
      .jz rZero (2 + B_else.length + B_then.length) := by
  simp only [blockIfZero]
  have hpre : ([RMInstr.jz reg (2 + B_else.length)] ++ B_else.map (RMInstr.shift 1)).length =
      1 + B_else.length := by simp; omega
  have hlt : 1 + B_else.length < ([RMInstr.jz reg (2 + B_else.length)] ++
      B_else.map (RMInstr.shift 1) ++
      [RMInstr.jz rZero (2 + B_else.length + B_then.length)]).length := by
    simp; omega
  rw [getD_append_left _ _ _ hlt, getD_append_right _ _ _ (by omega), hpre, Nat.sub_self]
  rfl

private theorem getD_ifZero_else {k : ℕ} (reg rZero : Fin (k + 1)) (B_then B_else : RMProgram k)
    (j : ℕ) (hj : j < B_else.length) :
    (blockIfZero reg rZero B_then B_else).getD (1 + j) .halt = (B_else.getD j .halt).shift 1 := by
  simp only [blockIfZero]
  have hlt1 : 1 + j <
      ([RMInstr.jz reg (2 + B_else.length)] ++ B_else.map (RMInstr.shift 1)).length := by
    simp; omega
  have hlt2 : 1 + j < ([RMInstr.jz reg (2 + B_else.length)] ++ B_else.map (RMInstr.shift 1) ++
      [RMInstr.jz rZero (2 + B_else.length + B_then.length)]).length := by
    simp; omega
  rw [getD_append_left _ _ _ hlt2, getD_append_left _ _ _ hlt1, List.singleton_append,
    getD_cons_succ]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]

private theorem getD_ifZero_then {k : ℕ} (reg rZero : Fin (k + 1)) (B_then B_else : RMProgram k)
    (j : ℕ) (hj : j < B_then.length) :
    (blockIfZero reg rZero B_then B_else).getD ((2 + B_else.length) + j) .halt =
      (B_then.getD j .halt).shift (2 + B_else.length) := by
  simp only [blockIfZero]
  have hpre : ([RMInstr.jz reg (2 + B_else.length)] ++ B_else.map (RMInstr.shift 1) ++
      [RMInstr.jz rZero (2 + B_else.length + B_then.length)]).length = 2 + B_else.length := by
    simp; omega
  rw [getD_append_right _ _ _ (by omega), hpre, Nat.add_sub_cancel_left]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]

theorem blockRuns_ifZero_true {k : ℕ} {reg rZero : Fin (k + 1)} {B_then B_else : RMProgram k}
    {r₀ r₁ : Fin (k + 1) → ℕ} {s₁ : ℕ}
    (hr : r₀ reg = 0) (he : BlockWF B_else) (ht : BlockRuns B_then r₀ r₁ s₁) :
    BlockRuns (blockIfZero reg rZero B_then B_else) r₀ r₁ (1 + s₁) := by
  have hlen : (blockIfZero reg rZero B_then B_else).length =
      2 + B_else.length + B_then.length := by
    simp [blockIfZero, List.length_append, List.length_map]; omega
  obtain ⟨hEnd, hMid⟩ := rmRun_relocate (blockIfZero reg rZero B_then B_else) B_then
    (2 + B_else.length) (getD_ifZero_then reg rZero B_then B_else) r₀ r₁ s₁ ht
  have hstep0 : rmRun (blockIfZero reg rZero B_then B_else) ⟨0, r₀⟩ 1 =
      ⟨2 + B_else.length, r₀⟩ := by
    rw [rmRun_succ, rmRun_zero, rmStep, getD_ifZero_zero]
    simp [hr]
  refine ⟨blockWF_ifZero reg rZero ht.1 he, ?_, ?_, ?_⟩
  · rw [rmRun_add, hstep0, hEnd, hlen]
  · rw [rmRun_add, hstep0, hEnd]
  · intro s hs
    rw [hlen]
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · simp
    · obtain ⟨t, hteq⟩ := Nat.exists_eq_add_of_le' hs_pos
      subst hteq
      rw [Nat.add_comm t 1, rmRun_add, hstep0]
      exact (hMid t (by omega)).2

theorem blockRuns_ifZero_false {k : ℕ} {reg rZero : Fin (k + 1)} {B_then B_else : RMProgram k}
    {r₀ r₁ : Fin (k + 1) → ℕ} {s₂ : ℕ}
    (hr : r₀ reg ≠ 0) (hz : r₁ rZero = 0) (ht : BlockWF B_then) (he : BlockRuns B_else r₀ r₁ s₂) :
    BlockRuns (blockIfZero reg rZero B_then B_else) r₀ r₁ (1 + s₂ + 1) := by
  have hlen : (blockIfZero reg rZero B_then B_else).length =
      2 + B_else.length + B_then.length := by
    simp [blockIfZero, List.length_append, List.length_map]; omega
  obtain ⟨hEnd, hMid⟩ := rmRun_relocate (blockIfZero reg rZero B_then B_else) B_else 1
    (getD_ifZero_else reg rZero B_then B_else) r₀ r₁ s₂ he
  have hstep0 : rmRun (blockIfZero reg rZero B_then B_else) ⟨0, r₀⟩ 1 = ⟨1, r₀⟩ := by
    rw [rmRun_succ, rmRun_zero, rmStep, getD_ifZero_zero]
    simp [hr]
  have hjump : rmStep (blockIfZero reg rZero B_then B_else) ⟨1 + B_else.length, r₁⟩ =
      ⟨2 + B_else.length + B_then.length, r₁⟩ := by
    rw [rmStep, getD_ifZero_jumpEnd]
    simp [hz]
  refine ⟨blockWF_ifZero reg rZero ht he.1, ?_, ?_, ?_⟩
  · rw [rmRun_add, rmRun_add, hstep0, hEnd, rmRun_succ, rmRun_zero, hjump, hlen]
  · rw [rmRun_add, rmRun_add, hstep0, hEnd, rmRun_succ, rmRun_zero, hjump]
  · intro s hs
    rw [hlen]
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · simp
    · rcases lt_or_ge s (1 + s₂) with hlt | hge
      · obtain ⟨t, hteq⟩ := Nat.exists_eq_add_of_le' hs_pos
        subst hteq
        rw [Nat.add_comm t 1, rmRun_add, hstep0]
        exact Nat.lt_of_lt_of_le (hMid t (by omega)).2 (by omega)
      · obtain rfl : s = 1 + s₂ := by omega
        rw [rmRun_add, hstep0, hEnd]
        simp; omega

/-- While loop: `while R[cond] ≠ 0 do B_body`, using always-zero register `rZero` to jump back. -/
def blockWhileNZ {k : ℕ} (cond rZero : Fin (k + 1)) (B_body : RMProgram k) : RMProgram k :=
  [.jz cond (2 + B_body.length)] ++
    B_body.map (RMInstr.shift 1) ++
    [.jz rZero 0]

theorem blockWF_whileNZ {k : ℕ} (cond rZero : Fin (k + 1)) {B_body : RMProgram k}
    (hb : BlockWF B_body) : BlockWF (blockWhileNZ cond rZero B_body) := by
  have hlen : (blockWhileNZ cond rZero B_body).length = 2 + B_body.length := by
    simp [blockWhileNZ, List.length_append, List.length_map]; omega
  intro ins hins
  rw [hlen]
  simp only [blockWhileNZ, List.mem_append, List.mem_singleton] at hins
  rcases hins with (rfl | h) | rfl
  · refine ⟨fun r t h => ?_, by simp⟩
    injection h with _ h'; omega
  · exact blockWF_shift hb 1 (2 + B_body.length) (by omega) h
  · refine ⟨fun r t h => ?_, by simp⟩
    injection h with _ h'; omega

private theorem getD_while_zero {k : ℕ} (cond rZero : Fin (k + 1)) (B_body : RMProgram k) :
    (blockWhileNZ cond rZero B_body).getD 0 .halt = .jz cond (2 + B_body.length) := by
  simp [blockWhileNZ, List.getD_eq_getElem?_getD]

private theorem getD_while_back {k : ℕ} (cond rZero : Fin (k + 1)) (B_body : RMProgram k) :
    (blockWhileNZ cond rZero B_body).getD (1 + B_body.length) .halt = .jz rZero 0 := by
  simp only [blockWhileNZ]
  have hpre : ([RMInstr.jz cond (2 + B_body.length)] ++ B_body.map (RMInstr.shift 1)).length =
      1 + B_body.length := by simp; omega
  rw [getD_append_right _ _ _ (by omega), hpre, Nat.sub_self]
  rfl

private theorem getD_while_body {k : ℕ} (cond rZero : Fin (k + 1)) (B_body : RMProgram k)
    (j : ℕ) (hj : j < B_body.length) :
    (blockWhileNZ cond rZero B_body).getD (1 + j) .halt = (B_body.getD j .halt).shift 1 := by
  simp only [blockWhileNZ]
  have hlt1 : 1 + j <
      ([RMInstr.jz cond (2 + B_body.length)] ++ B_body.map (RMInstr.shift 1)).length := by
    simp; omega
  rw [getD_append_left _ _ _ hlt1, List.singleton_append, getD_cons_succ]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]

theorem blockRuns_whileNZ {k : ℕ} {cond rZero : Fin (k + 1)} {B_body : RMProgram k}
    (Inv : (Fin (k + 1) → ℕ) → Prop) (rank : (Fin (k + 1) → ℕ) → ℕ) (stepBound : ℕ)
    (hwf : BlockWF B_body)
    (hstep : ∀ r, Inv r → r cond ≠ 0 → r rZero = 0 →
      ∃ r' s, s ≤ stepBound ∧ BlockRuns B_body r r' s ∧ Inv r' ∧ r' rZero = 0 ∧ rank r' < rank r)
    {r₀ : Fin (k + 1) → ℕ} (hinv : Inv r₀) (hz : r₀ rZero = 0) :
    ∃ r_end steps,
      steps ≤ rank r₀ * (stepBound + 2) + 1 ∧
      BlockRuns (blockWhileNZ cond rZero B_body) r₀ r_end steps ∧
      Inv r_end ∧ r_end cond = 0 ∧ r_end rZero = 0 := by
  have hlen : (blockWhileNZ cond rZero B_body).length = 2 + B_body.length := by
    simp [blockWhileNZ, List.length_append, List.length_map]; omega
  suffices h : ∀ n r, rank r ≤ n → Inv r → r rZero = 0 →
      ∃ r_end steps, steps ≤ n * (stepBound + 2) + 1 ∧
        BlockRuns (blockWhileNZ cond rZero B_body) r r_end steps ∧
        Inv r_end ∧ r_end cond = 0 ∧ r_end rZero = 0 from
    h (rank r₀) r₀ le_rfl hinv hz
  intro n
  induction n with
  | zero =>
    intro r hrnk hr_inv hrz
    by_cases hcond : r cond = 0
    · refine ⟨r, 1, by omega, ⟨blockWF_whileNZ cond rZero hwf, ?_, ?_, ?_⟩, hr_inv, hcond, hrz⟩
      · rw [rmRun_succ, rmRun_zero, rmStep, getD_while_zero]; simp [hcond, hlen]
      · rw [rmRun_succ, rmRun_zero, rmStep, getD_while_zero]
      · intro s hs; obtain rfl : s = 0 := by omega
        simp [rmRun_zero, hlen]
    · obtain ⟨r', s, _, _, _, _, hlt⟩ := hstep r hr_inv hcond hrz
      omega
  | succ n ih =>
    intro r hrnk hr_inv hrz
    by_cases hcond : r cond = 0
    · refine ⟨r, 1, by omega, ⟨blockWF_whileNZ cond rZero hwf, ?_, ?_, ?_⟩, hr_inv, hcond, hrz⟩
      · rw [rmRun_succ, rmRun_zero, rmStep, getD_while_zero]; simp [hcond, hlen]
      · rw [rmRun_succ, rmRun_zero, rmStep, getD_while_zero]
      · intro s hs; obtain rfl : s = 0 := by omega
        simp [rmRun_zero, hlen]
    · obtain ⟨r', s, hs_le, hrunB, hr'_inv, hr'z, hr'_lt⟩ := hstep r hr_inv hcond hrz
      obtain ⟨r_end, steps', hsteps'_le, hrunRest, hend_inv, hend_cond, hend_z⟩ :=
        ih r' (by omega) hr'_inv hr'z
      obtain ⟨hEndB, hMidB⟩ :=
        rmRun_relocate (blockWhileNZ cond rZero B_body) B_body 1
          (getD_while_body cond rZero B_body) r r' s hrunB
      have h0 : rmRun (blockWhileNZ cond rZero B_body) ⟨0, r⟩ 1 = ⟨1, r⟩ := by
        rw [rmRun_succ, rmRun_zero, rmStep, getD_while_zero]
        simp [hcond]
      have hback : rmStep (blockWhileNZ cond rZero B_body) ⟨1 + B_body.length, r'⟩ =
          ⟨0, r'⟩ := by
        rw [rmStep, getD_while_back]
        simp [hr'z]
      have hcycle : rmRun (blockWhileNZ cond rZero B_body) ⟨0, r⟩ (1 + s + 1) = ⟨0, r'⟩ := by
        rw [rmRun_add, rmRun_add, h0, hEndB, rmRun_succ, rmRun_zero, hback]
      refine ⟨r_end, (1 + s + 1) + steps', ?_, ?_, hend_inv, hend_cond, hend_z⟩
      · nlinarith
      · refine ⟨blockWF_whileNZ cond rZero hwf, ?_, ?_, ?_⟩
        · rw [rmRun_add, hcycle]; exact hrunRest.2.1
        · rw [rmRun_add, hcycle]; exact hrunRest.2.2.1
        · intro t ht
          rcases lt_or_ge t (1 + s + 1) with hlt | hge
          · rcases Nat.eq_zero_or_pos t with rfl | ht_pos
            · simp [hlen]
            · rcases lt_or_ge t (1 + s) with hlt2 | hge2
              · obtain ⟨u, hueq⟩ := Nat.exists_eq_add_of_le' ht_pos
                subst hueq
                rw [Nat.add_comm u 1, rmRun_add, h0, hlen]
                exact Nat.lt_of_lt_of_le (hMidB u (by omega)).2 (by omega)
              · obtain rfl : t = 1 + s := by omega
                rw [rmRun_add, h0, hEndB, hlen]
                simp
          · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hge
            rw [rmRun_add, hcycle]
            exact hrunRest.2.2.2 u (by omega)

/-! ### Arithmetic, Comparison, and Base-4 Stack Blocks -/

/-- Sequential composition rewriting the final register state via equality. -/
theorem blockRuns_seq_eq {k : ℕ} {B₁ B₂ : RMProgram k}
    {r₀ r₁ r₂ r₂' : Fin (k + 1) → ℕ} {s₁ s₂ : ℕ}
    (h₁ : BlockRuns B₁ r₀ r₁ s₁) (h₂ : BlockRuns B₂ r₁ r₂ s₂) (heq : r₂ = r₂') :
    BlockRuns (blockSeq B₁ B₂) r₀ r₂' (s₁ + s₂) :=
  heq ▸ blockRuns_seq h₁ h₂

/-- The empty register machine block is a no-op taking zero steps. -/
theorem blockRuns_empty {k : ℕ} (r : Fin (k + 1) → ℕ) :
    BlockRuns ([] : RMProgram k) r r 0 :=
  ⟨fun _ hx => by simp at hx, by simp, by simp, fun s hs => by omega⟩

private theorem blockRuns_replicate {k : ℕ} (ins : RMInstr k)
    (hjz : ∀ r t, ins ≠ .jz r t) (hh : ins ≠ .halt)
    (stepFn : (Fin (k + 1) → ℕ) → (Fin (k + 1) → ℕ))
    (hstep : ∀ r, rmStep [ins] ⟨0, r⟩ = ⟨1, stepFn r⟩)
    (c : ℕ) (r : Fin (k + 1) → ℕ) :
    BlockRuns (List.replicate c ins) r (stepFn^[c] r) c := by
  have hwf : BlockWF (List.replicate c ins) := by
    intro x hx
    rw [List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩
    exact ⟨fun r t h => (hjz r t h).elim, hh⟩
  have hget : ∀ (j : ℕ), j < c → (List.replicate c ins).getD j .halt = ins := by
    intro j hj
    simp [List.getD_eq_getElem?_getD, hj]
  have hrun : ∀ t ≤ c, rmRun (List.replicate c ins) ⟨0, r⟩ t = ⟨t, stepFn^[t] r⟩ := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [rmRun_succ, ih (Nat.le_of_succ_le ht)]
      have hst : (List.replicate c ins).getD t .halt = ins := hget t (by omega)
      have hsingle := hstep (stepFn^[t] r)
      rw [rmStep, hst]
      cases ins with
      | addReg dst src =>
        dsimp only [rmStep] at hsingle ⊢
        injection hsingle with _ hregs
        rw [Function.iterate_succ_apply', ← hregs]
      | subReg dst src =>
        dsimp only [rmStep] at hsingle ⊢
        injection hsingle with _ hregs
        rw [Function.iterate_succ_apply', ← hregs]
      | setZero dst =>
        dsimp only [rmStep] at hsingle ⊢
        injection hsingle with _ hregs
        rw [Function.iterate_succ_apply', ← hregs]
      | setOne dst =>
        dsimp only [rmStep] at hsingle ⊢
        injection hsingle with _ hregs
        rw [Function.iterate_succ_apply', ← hregs]
      | jz r' t' => exact (hjz r' t' rfl).elim
      | halt => exact (hh rfl).elim
  refine ⟨hwf, ?_, ?_, fun s hs => ?_⟩
  · rw [hrun c le_rfl]; simp
  · rw [hrun c le_rfl]
  · rw [hrun s hs.le]; simp only [List.length_replicate]; exact hs

private theorem iterate_addOne_update {k : ℕ} (d rOne : Fin (k + 1)) (hne : d ≠ rOne)
    (r : Fin (k + 1) → ℕ) (c : ℕ) :
    (fun s : Fin (k + 1) → ℕ => Function.update s d (s d + s rOne))^[c] r =
      Function.update r d (r d + c * r rOne) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Function.iterate_succ_apply', ih, Function.update_self, Function.update_of_ne hne.symm,
      Function.update_idem]
    congr 1; ring

/-- Register machine block resetting register `d` to `0`. -/
def bSetZero {k : ℕ} (d : Fin (k + 1)) : RMProgram k := [.setZero d]

/-- Register machine block setting register `d` to `1`. -/
def bSetOne {k : ℕ} (d : Fin (k + 1)) : RMProgram k := [.setOne d]

/-- Register machine block adding register `s` into register `d`. -/
def bAdd {k : ℕ} (d s : Fin (k + 1)) : RMProgram k := [.addReg d s]

/-- Register machine block subtracting register `s` from register `d` (truncated at `0`). -/
def bSub {k : ℕ} (d s : Fin (k + 1)) : RMProgram k := [.subReg d s]

/-- Register machine block copying register `s` into register `d`. -/
def bCopy {k : ℕ} (d s : Fin (k + 1)) : RMProgram k :=
  blockSeq [.setZero d] [.addReg d s]

/-- Correctness of `bSetZero`. -/
theorem blockRuns_setZero {k : ℕ} (d : Fin (k + 1)) (r : Fin (k + 1) → ℕ) :
    BlockRuns (bSetZero d) r (Function.update r d 0) 1 :=
  blockRuns_single (.setZero d) (fun _ _ h => by cases h) (by simp) r

/-- Correctness of `bSetOne`. -/
theorem blockRuns_setOne {k : ℕ} (d : Fin (k + 1)) (r : Fin (k + 1) → ℕ) :
    BlockRuns (bSetOne d) r (Function.update r d 1) 1 :=
  blockRuns_single (.setOne d) (fun _ _ h => by cases h) (by simp) r

/-- Correctness of `bAdd`. -/
theorem blockRuns_add {k : ℕ} (d s : Fin (k + 1)) (r : Fin (k + 1) → ℕ) :
    BlockRuns (bAdd d s) r (Function.update r d (r d + r s)) 1 :=
  blockRuns_single (.addReg d s) (fun _ _ h => by cases h) (by simp) r

/-- Correctness of `bSub`. -/
theorem blockRuns_sub {k : ℕ} (d s : Fin (k + 1)) (r : Fin (k + 1) → ℕ) :
    BlockRuns (bSub d s) r (Function.update r d (r d - r s)) 1 :=
  blockRuns_single (.subReg d s) (fun _ _ h => by cases h) (by simp) r

/-- Correctness of `bCopy`. -/
theorem blockRuns_copy {k : ℕ} (d s : Fin (k + 1)) (hne : d ≠ s)
    (r : Fin (k + 1) → ℕ) :
    BlockRuns (bCopy d s) r (Function.update r d (r s)) 2 := by
  refine blockRuns_seq_eq (blockRuns_setZero d r)
    (blockRuns_add d s (Function.update r d 0)) ?_
  ext j
  simp only [Function.update_apply]
  split_ifs <;> simp_all

/-- Register machine block loading constant `c` into `d` using unit register `rOne`. -/
def bSetConst {k : ℕ} (d rOne : Fin (k + 1)) (c : ℕ) : RMProgram k :=
  blockSeq (bSetZero d) (List.replicate c (.addReg d rOne))

/-- Well-formedness of `bSetZero`. -/
theorem blockWF_setZero {k : ℕ} (d : Fin (k + 1)) : BlockWF (bSetZero d) :=
  (blockRuns_setZero d (fun _ => 0)).1

/-- Well-formedness of `bSetOne`. -/
theorem blockWF_setOne {k : ℕ} (d : Fin (k + 1)) : BlockWF (bSetOne d) :=
  (blockRuns_setOne d (fun _ => 0)).1

/-- Well-formedness of `bAdd`. -/
theorem blockWF_add {k : ℕ} (d s : Fin (k + 1)) : BlockWF (bAdd d s) :=
  (blockRuns_add d s (fun _ => 0)).1

/-- Well-formedness of `bSub`. -/
theorem blockWF_sub {k : ℕ} (d s : Fin (k + 1)) : BlockWF (bSub d s) :=
  (blockRuns_sub d s (fun _ => 0)).1

/-- Well-formedness of `bCopy`. -/
theorem blockWF_copy {k : ℕ} (d s : Fin (k + 1)) : BlockWF (bCopy d s) :=
  blockWF_seq (blockWF_setZero d) (blockWF_add d s)

/-- Well-formedness of `bSetConst`. -/
theorem blockWF_setConst {k : ℕ} (d rOne : Fin (k + 1)) (c : ℕ) :
    BlockWF (bSetConst d rOne c) := by
  refine blockWF_seq (blockWF_setZero d) fun x hx => ?_
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
  exact ⟨(fun _ _ h => by cases h), (fun h => by cases h)⟩

/-- Correctness of `bSetConst`. -/
theorem blockRuns_setConst {k : ℕ} (d rOne : Fin (k + 1)) (hne : d ≠ rOne)
    (c : ℕ) (r : Fin (k + 1) → ℕ) (h1 : r rOne = 1) :
    BlockRuns (bSetConst d rOne c) r (Function.update r d c) (1 + c) := by
  have hb1 := blockRuns_setZero d r
  have hb2 := blockRuns_replicate (.addReg d rOne) (fun _ _ h => by cases h) (by simp)
    (fun s => Function.update s d (s d + s rOne)) (fun _ => rfl) c (Function.update r d 0)
  refine blockRuns_seq_eq hb1 hb2 ?_
  rw [iterate_addOne_update d rOne hne]
  ext j
  by_cases hj : j = d
  · subst hj; simp [hne.symm, h1]
  · simp [hj]

/-- Register machine block doubling register `d` using scratch register `tmp`. -/
def bMul2 {k : ℕ} (d tmp : Fin (k + 1)) : RMProgram k :=
  blockSeq (bCopy tmp d) (bAdd d tmp)

/-- Correctness of `bMul2`. -/
theorem blockRuns_mul2 {k : ℕ} (d tmp : Fin (k + 1)) (hne : d ≠ tmp)
    (r : Fin (k + 1) → ℕ) :
    BlockRuns (bMul2 d tmp) r
      (Function.update (Function.update r tmp (r d)) d (2 * r d)) 3 := by
  refine blockRuns_seq_eq (blockRuns_copy tmp d hne.symm r)
    (blockRuns_add d tmp (Function.update r tmp (r d))) ?_
  ext j
  by_cases hj_d : j = d
  · subst hj_d; simp [hne]; omega
  · by_cases hj_t : j = tmp
    · subst hj_t; simp [hj_d]
    · simp [hj_d, hj_t]

/-- Register machine block replacing `d` with `4 * d + sym`, clobbering `tmp`. -/
def bMul4PushReg {k : ℕ} (d tmp sym : Fin (k + 1)) : RMProgram k :=
  blockSeq (blockSeq (bMul2 d tmp) (bMul2 d tmp)) (bAdd d sym)

/-- Correctness of `bMul4PushReg`. -/
theorem blockRuns_mul4PushReg {k : ℕ} (d tmp sym : Fin (k + 1))
    (hdt : d ≠ tmp) (hds : d ≠ sym) (hts : tmp ≠ sym) (r : Fin (k + 1) → ℕ) :
    BlockRuns (bMul4PushReg d tmp sym) r
      (Function.update (Function.update r tmp (2 * r d)) d (4 * r d + r sym)) 7 := by
  have h1 := blockRuns_mul2 d tmp hdt r
  have h2 := blockRuns_mul2 d tmp hdt
    (Function.update (Function.update r tmp (r d)) d (2 * r d))
  have h12 := blockRuns_seq h1 h2
  have h3 := blockRuns_add d sym
    (Function.update (Function.update (Function.update (Function.update r tmp (r d))
      d (2 * r d)) tmp (Function.update (Function.update r tmp (r d)) d (2 * r d) d))
      d (2 * Function.update (Function.update r tmp (r d)) d (2 * r d) d))
  refine blockRuns_seq_eq h12 h3 ?_
  ext j
  by_cases hj_d : j = d
  · subst hj_d; simp [hds.symm, hts.symm]; omega
  · by_cases hj_t : j = tmp
    · subst hj_t; simp [hj_d]
    · simp [hj_d, hj_t]

/-- Register machine block replacing `d` with `4 * d + c`, clobbering `tmp`. -/
def bMul4PushConst {k : ℕ} (d tmp rOne : Fin (k + 1)) (c : ℕ) : RMProgram k :=
  blockSeq (blockSeq (bMul2 d tmp) (bMul2 d tmp)) (List.replicate c (.addReg d rOne))

/-- Correctness of `bMul4PushConst`. -/
theorem blockRuns_mul4PushConst {k : ℕ} (d tmp rOne : Fin (k + 1))
    (hdt : d ≠ tmp) (hd1 : d ≠ rOne) (ht1 : tmp ≠ rOne) (c : ℕ)
    (r : Fin (k + 1) → ℕ) (h1 : r rOne = 1) :
    BlockRuns (bMul4PushConst d tmp rOne c) r
      (Function.update (Function.update r tmp (2 * r d)) d (4 * r d + c)) (6 + c) := by
  have ha := blockRuns_mul2 d tmp hdt r
  have hb := blockRuns_mul2 d tmp hdt
    (Function.update (Function.update r tmp (r d)) d (2 * r d))
  have hm := blockRuns_seq ha hb
  have hc := blockRuns_replicate (.addReg d rOne) (fun _ _ h => by cases h) (by simp)
    (fun s => Function.update s d (s d + s rOne)) (fun _ => rfl) c
    (Function.update (Function.update (Function.update (Function.update r tmp (r d))
      d (2 * r d)) tmp (Function.update (Function.update r tmp (r d)) d (2 * r d) d))
      d (2 * Function.update (Function.update r tmp (r d)) d (2 * r d) d))
  refine blockRuns_seq_eq hm hc ?_
  rw [iterate_addOne_update d rOne hd1]
  ext j
  by_cases hj_d : j = d
  · subst hj_d; simp [hd1.symm, ht1.symm, h1]; omega
  · by_cases hj_t : j = tmp
    · subst hj_t; simp [hj_d]
    · simp [hj_d, hj_t]

private def bIfEqConstSetup {k : ℕ} (reg rOne t1 t2 : Fin (k + 1)) (c : ℕ) :
    RMProgram k :=
  blockSeq
    (blockSeq (bCopy t1 reg) (bSetConst t2 rOne c))
    (blockSeq (bSub t1 t2)
      (blockSeq (bSetConst t2 rOne c) (blockSeq (bSub t2 reg) (bAdd t1 t2))))

/-- Conditional branch executing `B_then` when `reg = c` and `B_else` otherwise,
clobbering scratch registers `t1, t2`. -/
def bIfEqConst {k : ℕ} (reg rZero rOne t1 t2 : Fin (k + 1)) (c : ℕ)
    (B_then B_else : RMProgram k) : RMProgram k :=
  blockSeq (bIfEqConstSetup reg rOne t1 t2 c) (blockIfZero t1 rZero B_then B_else)

/-- Well-formedness of `bIfEqConst`. -/
theorem blockWF_ifEqConst {k : ℕ} (reg rZero rOne t1 t2 : Fin (k + 1)) (c : ℕ)
    {B_then B_else : RMProgram k} (ht : BlockWF B_then) (he : BlockWF B_else) :
    BlockWF (bIfEqConst reg rZero rOne t1 t2 c B_then B_else) :=
  blockWF_seq
    (blockWF_seq
      (blockWF_seq (blockWF_copy t1 reg) (blockWF_setConst t2 rOne c))
      (blockWF_seq (blockWF_sub t1 t2)
        (blockWF_seq (blockWF_setConst t2 rOne c)
          (blockWF_seq (blockWF_sub t2 reg) (blockWF_add t1 t2)))))
    (blockWF_ifZero t1 rZero ht he)

private theorem blockRuns_ifEqConst_setup {k : ℕ} (reg rOne t1 t2 : Fin (k + 1)) (c : ℕ)
    (ht12 : t1 ≠ t2) (ht1r : t1 ≠ reg) (ht2r : t2 ≠ reg)
    (ht1o : t1 ≠ rOne) (ht2o : t2 ≠ rOne) (r : Fin (k + 1) → ℕ) (h1 : r rOne = 1) :
    BlockRuns (bIfEqConstSetup reg rOne t1 t2 c) r
      (Function.update (Function.update r t2 (c - r reg)) t1 ((r reg - c) + (c - r reg)))
      (2 + (1 + c) + (1 + ((1 + c) + (1 + 1)))) := by
  let s1 := Function.update r t1 (r reg)
  let s2 := Function.update s1 t2 c
  let s3 := Function.update s2 t1 (s2 t1 - s2 t2)
  let s4 := Function.update s3 t2 c
  let s5 := Function.update s4 t2 (s4 t2 - s4 reg)
  let s6 := Function.update s5 t1 (s5 t1 + s5 t2)
  have p1 := blockRuns_copy t1 reg ht1r r
  have p2 := blockRuns_setConst t2 rOne ht2o c s1
    (by simp only [s1, Function.update_of_ne ht1o.symm, h1])
  have p3 := blockRuns_sub t1 t2 s2
  have p4 := blockRuns_setConst t2 rOne ht2o c s3
    (by simp [s3, s2, s1, ht1o.symm, ht2o.symm, h1])
  have p5 := blockRuns_sub t2 reg s4
  have p6 := blockRuns_add t1 t2 s5
  refine blockRuns_seq_eq (blockRuns_seq p1 p2)
    (blockRuns_seq p3 (blockRuns_seq p4 (blockRuns_seq p5 p6))) ?_
  ext j
  simp only [s5, s4, s3, s2, s1, Function.update_apply]
  split_ifs <;> simp_all

/-- Execution of `bIfEqConst` when `r reg = c`. -/
theorem blockRuns_ifEqConst_true {k : ℕ} (reg rZero rOne t1 t2 : Fin (k + 1)) (c : ℕ)
    {B_then B_else : RMProgram k}
    (ht12 : t1 ≠ t2) (ht1r : t1 ≠ reg) (ht2r : t2 ≠ reg) (ht1o : t1 ≠ rOne) (ht2o : t2 ≠ rOne)
    {r r_end : Fin (k + 1) → ℕ} {s : ℕ}
    (h1 : r rOne = 1) (heq : r reg = c) (he : BlockWF B_else)
    (ht : BlockRuns B_then
      (Function.update (Function.update r t2 (c - r reg)) t1 ((r reg - c) + (c - r reg)))
      r_end s) :
    BlockRuns (bIfEqConst reg rZero rOne t1 t2 c B_then B_else) r r_end
      (2 + (1 + c) + (1 + ((1 + c) + (1 + 1))) + (1 + s)) := by
  have hs := blockRuns_ifEqConst_setup reg rOne t1 t2 c ht12 ht1r ht2r ht1o ht2o r h1
  have hz : (Function.update (Function.update r t2 (c - r reg)) t1
      ((r reg - c) + (c - r reg))) t1 = 0 := by
    rw [Function.update_self, heq]; omega
  exact blockRuns_seq hs (blockRuns_ifZero_true hz he ht)

/-- Execution of `bIfEqConst` when `r reg ≠ c`. -/
theorem blockRuns_ifEqConst_false {k : ℕ} (reg rZero rOne t1 t2 : Fin (k + 1)) (c : ℕ)
    {B_then B_else : RMProgram k}
    (ht12 : t1 ≠ t2) (ht1r : t1 ≠ reg) (ht2r : t2 ≠ reg) (ht1o : t1 ≠ rOne) (ht2o : t2 ≠ rOne)
    {r r_end : Fin (k + 1) → ℕ} {s : ℕ}
    (h1 : r rOne = 1) (hne : r reg ≠ c) (ht : BlockWF B_then)
    (he : BlockRuns B_else
      (Function.update (Function.update r t2 (c - r reg)) t1 ((r reg - c) + (c - r reg)))
      r_end s)
    (hzEnd : r_end rZero = 0) :
    BlockRuns (bIfEqConst reg rZero rOne t1 t2 c B_then B_else) r r_end
      (2 + (1 + c) + (1 + ((1 + c) + (1 + 1))) + (1 + s + 1)) := by
  have hs := blockRuns_ifEqConst_setup reg rOne t1 t2 c ht12 ht1r ht2r ht1o ht2o r h1
  have hnz : (Function.update (Function.update r t2 (c - r reg)) t1
      ((r reg - c) + (c - r reg))) t1 ≠ 0 := by
    rw [Function.update_self]; omega
  exact blockRuns_seq hs (blockRuns_ifZero_false hnz hzEnd ht he)

private def bDivMod2Init {k : ℕ} (src quo rem rOne tCmp : Fin (k + 1)) : RMProgram k :=
  blockSeq (bSetZero quo) (blockSeq (bCopy rem src) (blockSeq (bCopy tCmp rem) (bSub tCmp rOne)))

private def bDivMod2Inner {k : ℕ} (rem pow half rOne tCmp : Fin (k + 1)) : RMProgram k :=
  blockSeq (bAdd pow pow) (blockSeq (bAdd half half)
    (blockSeq (bCopy tCmp rem)
      (blockSeq (bAdd tCmp rOne) (blockSeq (bSub tCmp pow) (bSub tCmp pow)))))

private def bDivMod2Setup {k : ℕ} (rem pow half rOne tCmp : Fin (k + 1)) : RMProgram k :=
  blockSeq (bSetConst pow rOne 2) (blockSeq (bSetOne half)
    (blockSeq (bCopy tCmp rem)
      (blockSeq (bAdd tCmp rOne) (blockSeq (bSub tCmp pow) (bSub tCmp pow)))))

private def bDivMod2Teardown {k : ℕ} (quo rem pow half rOne tCmp : Fin (k + 1)) : RMProgram k :=
  blockSeq (bSub rem pow)
    (blockSeq (bAdd quo half) (blockSeq (bCopy tCmp rem) (bSub tCmp rOne)))

private def bDivMod2Outer {k : ℕ} (quo rem pow half rZero rOne tCmp : Fin (k + 1)) : RMProgram k :=
  blockSeq (bDivMod2Setup rem pow half rOne tCmp)
    (blockSeq (blockWhileNZ tCmp rZero (bDivMod2Inner rem pow half rOne tCmp))
      (bDivMod2Teardown quo rem pow half rOne tCmp))

/-- Division and remainder by `2`: sets `quo := src / 2`, `rem := src % 2`,
clobbering `pow, half, tCmp` and preserving all other registers. -/
def bDivMod2 {k : ℕ} (src quo rem pow half rZero rOne tCmp : Fin (k + 1)) :
    RMProgram k :=
  blockSeq (bDivMod2Init src quo rem rOne tCmp)
    (blockWhileNZ tCmp rZero (bDivMod2Outer quo rem pow half rZero rOne tCmp))

/-- Step bound for `bDivMod2` on input value `n`. -/
@[expose] def divMod2Bound (n : ℕ) : ℕ :=
  6 + (n.size * (n.size * 9 + 17) + 1)

theorem divMod2Bound_eq (n : ℕ) :
    divMod2Bound n = 6 + (n.size * (n.size * 9 + 17) + 1) := rfl

/-- Well-formedness of `bMul2`. -/
theorem blockWF_mul2 {k : ℕ} (d tmp : Fin (k + 1)) : BlockWF (bMul2 d tmp) :=
  blockWF_seq (blockWF_copy tmp d) (blockWF_add d tmp)

/-- Well-formedness of `bMul4PushReg`. -/
theorem blockWF_mul4PushReg {k : ℕ} (d tmp sym : Fin (k + 1)) :
    BlockWF (bMul4PushReg d tmp sym) :=
  blockWF_seq (blockWF_seq (blockWF_mul2 d tmp) (blockWF_mul2 d tmp)) (blockWF_add d sym)

/-- Well-formedness of `bMul4PushConst`. -/
theorem blockWF_mul4PushConst {k : ℕ} (d tmp rOne : Fin (k + 1)) (c : ℕ) :
    BlockWF (bMul4PushConst d tmp rOne c) := by
  refine blockWF_seq (blockWF_seq (blockWF_mul2 d tmp) (blockWF_mul2 d tmp)) ?_
  intro ins hins
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hins
  exact ⟨(fun _ _ h => by cases h), (fun h => by cases h)⟩

/-- Well-formedness of `bDivMod2`. -/
theorem blockWF_divMod2 {k : ℕ} (src quo rem pow half rZero rOne tCmp : Fin (k + 1)) :
    BlockWF (bDivMod2 src quo rem pow half rZero rOne tCmp) := by
  have hwf_in : BlockWF (bDivMod2Inner rem pow half rOne tCmp) :=
    blockWF_seq (blockWF_add _ _) (blockWF_seq (blockWF_add _ _) (blockWF_seq (blockWF_copy _ _)
      (blockWF_seq (blockWF_add _ _) (blockWF_seq (blockWF_sub _ _) (blockWF_sub _ _)))))
  have hwf_su : BlockWF (bDivMod2Setup rem pow half rOne tCmp) :=
    blockWF_seq (blockWF_setConst _ _ _) (blockWF_seq (blockWF_setOne _)
      (blockWF_seq (blockWF_copy _ _)
        (blockWF_seq (blockWF_add _ _) (blockWF_seq (blockWF_sub _ _) (blockWF_sub _ _)))))
  have hwf_td : BlockWF (bDivMod2Teardown quo rem pow half rOne tCmp) :=
    blockWF_seq (blockWF_sub _ _)
      (blockWF_seq (blockWF_add _ _) (blockWF_seq (blockWF_copy _ _) (blockWF_sub _ _)))
  exact blockWF_seq
    (blockWF_seq (blockWF_setZero _)
      (blockWF_seq (blockWF_copy _ _) (blockWF_seq (blockWF_copy _ _) (blockWF_sub _ _))))
    (blockWF_whileNZ _ _
      (blockWF_seq hwf_su (blockWF_seq (blockWF_whileNZ _ _ hwf_in) hwf_td)))

private theorem size_two_mul_ge {m : ℕ} (hm : 0 < m) : m.size + 1 ≤ (2 * m).size := by
  have hpos : 1 ≤ m.size := Nat.size_pos.mpr hm
  have hpow : 2 ^ (m.size - 1) ≤ m := Nat.lt_size.mp (by omega)
  have h2pow : 2 ^ m.size ≤ 2 * m := by
    calc 2 ^ m.size = 2 ^ (m.size - 1 + 1) := by congr 1; omega
      _ = 2 * 2 ^ (m.size - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ 2 * m := Nat.mul_le_mul_left 2 hpow
  exact Nat.lt_size.mpr h2pow

private theorem divMod2_size_sub_lt {rem pow : ℕ} (_hpow : 1 ≤ pow) (hle : pow ≤ rem)
    (hlt : rem < 2 * pow) : (rem - pow).size < rem.size := by
  by_cases hz : rem - pow = 0
  · rw [hz, Nat.size_zero]; exact Nat.size_pos.mpr (by omega)
  · have h2 : 2 * (rem - pow) < rem := by omega
    have hlt1 := size_two_mul_ge (Nat.pos_of_ne_zero hz)
    have hle2 := Nat.size_le_size h2.le
    omega

private theorem blockRuns_divMod2Init {k : ℕ} (src quo rem rOne tCmp : Fin (k + 1))
    (hd_sq : src ≠ quo) (hd_sr : src ≠ rem) (hd_qr : quo ≠ rem) (hd_qt : quo ≠ tCmp)
    (hd_rt : rem ≠ tCmp) (hd_qo : quo ≠ rOne) (hd_ro : rem ≠ rOne) (hd_ot : rOne ≠ tCmp)
    (r : Fin (k + 1) → ℕ) (h1 : r rOne = 1) :
    BlockRuns (bDivMod2Init src quo rem rOne tCmp) r
      (Function.update (Function.update (Function.update r quo 0) rem (r src))
        tCmp (r src - 1)) 6 := by
  let a1 := Function.update r quo 0
  let a2 := Function.update a1 rem (a1 src)
  let a3 := Function.update a2 tCmp (a2 rem)
  let a4 := Function.update a3 tCmp (a3 tCmp - a3 rOne)
  have h4 := blockRuns_seq (blockRuns_setZero quo r)
    (blockRuns_seq (blockRuns_copy rem src hd_sr.symm a1)
      (blockRuns_seq (blockRuns_copy tCmp rem hd_rt.symm a2) (blockRuns_sub tCmp rOne a3)))
  have heq : a4 = Function.update (Function.update (Function.update r quo 0) rem (r src))
      tCmp (r src - 1) := by
    ext j
    by_cases hj_t : j = tCmp
    · subst hj_t; simp [a4, a3, a2, a1, hd_sq, hd_qo.symm, hd_ro.symm, hd_ot, h1]
    · by_cases hj_r : j = rem
      · subst hj_r; simp [a4, a3, a2, a1, hj_t, hd_sq]
      · by_cases hj_q : j = quo
        · subst hj_q; simp [a4, a3, a2, a1, hj_t, hj_r]
        · simp [a4, a3, a2, a1, hj_t, hj_r, hj_q]
  rw [← heq]; exact h4

private theorem blockRuns_divMod2Setup {k : ℕ} (rem pow half rOne tCmp : Fin (k + 1))
    (hd_rp : rem ≠ pow) (hd_rh : rem ≠ half) (hd_rt : rem ≠ tCmp)
    (hd_ph : pow ≠ half) (hd_po : pow ≠ rOne) (hd_pt : pow ≠ tCmp)
    (hd_ho : half ≠ rOne) (hd_ht : half ≠ tCmp) (hd_ot : rOne ≠ tCmp)
    (s : Fin (k + 1) → ℕ) (hs1 : s rOne = 1) :
    BlockRuns (bDivMod2Setup rem pow half rOne tCmp) s
      (Function.update (Function.update (Function.update s pow 2) half 1) tCmp (s rem + 1 - 4))
      9 := by
  let b1 := Function.update s pow 2
  let b2 := Function.update b1 half 1
  let b3 := Function.update b2 tCmp (b2 rem)
  let b4 := Function.update b3 tCmp (b3 tCmp + b3 rOne)
  let b5 := Function.update b4 tCmp (b4 tCmp - b4 pow)
  let b6 := Function.update b5 tCmp (b5 tCmp - b5 pow)
  have hb := blockRuns_seq (blockRuns_setConst pow rOne hd_po 2 s hs1)
    (blockRuns_seq (blockRuns_setOne half b1)
      (blockRuns_seq (blockRuns_copy tCmp rem hd_rt.symm b2)
        (blockRuns_seq (blockRuns_add tCmp rOne b3)
          (blockRuns_seq (blockRuns_sub tCmp pow b4) (blockRuns_sub tCmp pow b5)))))
  have heq : b6 = Function.update (Function.update (Function.update s pow 2) half 1)
      tCmp (s rem + 1 - 4) := by
    ext j
    by_cases hj_t : j = tCmp
    · subst hj_t
      simp only [b6, b5, b4, b3, b2, b1, Function.update_self, Function.update_of_ne hd_pt,
        Function.update_of_ne hd_ph, Function.update_of_ne hd_rh, Function.update_of_ne hd_rp,
        Function.update_of_ne hd_ot, Function.update_of_ne hd_ho.symm,
        Function.update_of_ne hd_po.symm, hs1]
      omega
    · by_cases hj_h : j = half
      · subst hj_h; simp [b6, b5, b4, b3, b2, hj_t]
      · by_cases hj_p : j = pow
        · subst hj_p; simp [b6, b5, b4, b3, b2, b1, hj_t, hj_h]
        · simp [b6, b5, b4, b3, b2, b1, hj_t, hj_h, hj_p]
  rw [← heq]; exact hb

private theorem blockRuns_divMod2Inner {k : ℕ} (rem pow half rOne tCmp : Fin (k + 1))
    (hd_rp : rem ≠ pow) (hd_rh : rem ≠ half) (hd_rt : rem ≠ tCmp)
    (hd_ph : pow ≠ half) (hd_po : pow ≠ rOne) (hd_pt : pow ≠ tCmp)
    (hd_ho : half ≠ rOne) (hd_ht : half ≠ tCmp) (hd_ot : rOne ≠ tCmp)
    (u : Fin (k + 1) → ℕ) (hu1 : u rOne = 1) :
    BlockRuns (bDivMod2Inner rem pow half rOne tCmp) u
      (Function.update (Function.update (Function.update u pow (2 * u pow)) half (2 * u half))
        tCmp (u rem + 1 - 2 * (2 * u pow))) 7 := by
  let c1 := Function.update u pow (u pow + u pow)
  let c2 := Function.update c1 half (c1 half + c1 half)
  let c3 := Function.update c2 tCmp (c2 rem)
  let c4 := Function.update c3 tCmp (c3 tCmp + c3 rOne)
  let c5 := Function.update c4 tCmp (c4 tCmp - c4 pow)
  let c6 := Function.update c5 tCmp (c5 tCmp - c5 pow)
  have hc := blockRuns_seq (blockRuns_add pow pow u)
    (blockRuns_seq (blockRuns_add half half c1)
      (blockRuns_seq (blockRuns_copy tCmp rem hd_rt.symm c2)
        (blockRuns_seq (blockRuns_add tCmp rOne c3)
          (blockRuns_seq (blockRuns_sub tCmp pow c4) (blockRuns_sub tCmp pow c5)))))
  have heq : c6 = Function.update (Function.update (Function.update u pow (2 * u pow)) half
      (2 * u half)) tCmp (u rem + 1 - 2 * (2 * u pow)) := by
    ext j
    by_cases hj_t : j = tCmp
    · subst hj_t
      simp only [c6, c5, c4, c3, c2, c1, Function.update_self, Function.update_of_ne hd_pt,
        Function.update_of_ne hd_rh, Function.update_of_ne hd_rp, Function.update_of_ne hd_ph,
        Function.update_of_ne hd_ph.symm, Function.update_of_ne hd_ot,
        Function.update_of_ne hd_ho.symm, Function.update_of_ne hd_po.symm, hu1]
      omega
    · by_cases hj_h : j = half
      · subst hj_h; simp [c6, c5, c4, c3, c2, c1, hj_t, hd_ph.symm]; omega
      · by_cases hj_p : j = pow
        · subst hj_p; simp [c6, c5, c4, c3, c2, c1, hj_t, hj_h]; omega
        · simp [c6, c5, c4, c3, c2, c1, hj_t, hj_h, hj_p]
  rw [← heq]; exact hc

private theorem blockRuns_divMod2Teardown {k : ℕ} (quo rem pow half rOne tCmp : Fin (k + 1))
    (hd_qr : quo ≠ rem) (hd_qh : quo ≠ half) (hd_qt : quo ≠ tCmp) (hd_qo : quo ≠ rOne)
    (hd_rp : rem ≠ pow) (hd_rh : rem ≠ half) (hd_rt : rem ≠ tCmp) (hd_ro : rem ≠ rOne)
    (hd_ot : rOne ≠ tCmp) (sMid : Fin (k + 1) → ℕ) (hm1 : sMid rOne = 1) :
    BlockRuns (bDivMod2Teardown quo rem pow half rOne tCmp) sMid
      (Function.update (Function.update (Function.update sMid rem (sMid rem - sMid pow))
        quo (sMid quo + sMid half)) tCmp (sMid rem - sMid pow - 1)) 5 := by
  let d1 := Function.update sMid rem (sMid rem - sMid pow)
  let d2 := Function.update d1 quo (d1 quo + d1 half)
  let d3 := Function.update d2 tCmp (d2 rem)
  let d4 := Function.update d3 tCmp (d3 tCmp - d3 rOne)
  have hd := blockRuns_seq (blockRuns_sub rem pow sMid)
    (blockRuns_seq (blockRuns_add quo half d1)
      (blockRuns_seq (blockRuns_copy tCmp rem hd_rt.symm d2) (blockRuns_sub tCmp rOne d3)))
  have heq : d4 = Function.update (Function.update (Function.update sMid rem
      (sMid rem - sMid pow)) quo (sMid quo + sMid half)) tCmp (sMid rem - sMid pow - 1) := by
    ext j
    by_cases hj_t : j = tCmp
    · subst hj_t
      simp [d4, d3, d2, d1, hd_qr, hd_qr.symm, hd_qo.symm, hd_ro.symm, hd_ot, hm1]
    · by_cases hj_q : j = quo
      · subst hj_q; simp [d4, d3, d2, d1, hj_t, hd_qr, hd_rh.symm]
      · by_cases hj_r : j = rem
        · subst hj_r; simp [d4, d3, d2, d1, hj_t, hj_q]
        · simp [d4, d3, d2, d1, hj_t, hj_q, hj_r]
  rw [← heq]; exact hd

/-- Correctness and step bound for `bDivMod2`. -/
theorem blockRuns_divMod2 {k : ℕ} (src quo rem pow half rZero rOne tCmp : Fin (k + 1))
    (hd_sq : src ≠ quo) (hd_sr : src ≠ rem)
    (hd_qr : quo ≠ rem) (hd_qp : quo ≠ pow) (hd_qh : quo ≠ half)
    (hd_qz : quo ≠ rZero) (hd_qo : quo ≠ rOne) (hd_qt : quo ≠ tCmp)
    (hd_rp : rem ≠ pow) (hd_rh : rem ≠ half)
    (hd_rz : rem ≠ rZero) (hd_ro : rem ≠ rOne) (hd_rt : rem ≠ tCmp)
    (hd_ph : pow ≠ half) (hd_pz : pow ≠ rZero) (hd_po : pow ≠ rOne) (hd_pt : pow ≠ tCmp)
    (hd_hz : half ≠ rZero) (hd_ho : half ≠ rOne) (hd_ht : half ≠ tCmp)
    (hd_zt : rZero ≠ tCmp) (hd_ot : rOne ≠ tCmp)
    (r : Fin (k + 1) → ℕ) (hz : r rZero = 0) (h1 : r rOne = 1) :
    ∃ r_end steps,
      steps ≤ divMod2Bound (r src) ∧
      BlockRuns (bDivMod2 src quo rem pow half rZero rOne tCmp) r r_end steps ∧
      r_end quo = r src / 2 ∧
      r_end rem = r src % 2 ∧
      (∀ j, j ≠ quo → j ≠ rem → j ≠ pow → j ≠ half → j ≠ tCmp → r_end j = r j) := by
  let N := r src
  have hwf_in : BlockWF (bDivMod2Inner rem pow half rOne tCmp) :=
    blockWF_seq (blockWF_add _ _) (blockWF_seq (blockWF_add _ _) (blockWF_seq (blockWF_copy _ _)
      (blockWF_seq (blockWF_add _ _) (blockWF_seq (blockWF_sub _ _) (blockWF_sub _ _)))))
  have hwf_su : BlockWF (bDivMod2Setup rem pow half rOne tCmp) :=
    blockWF_seq (blockWF_setConst _ _ _) (blockWF_seq (blockWF_setOne _)
      (blockWF_seq (blockWF_copy _ _)
        (blockWF_seq (blockWF_add _ _) (blockWF_seq (blockWF_sub _ _) (blockWF_sub _ _)))))
  have hwf_td : BlockWF (bDivMod2Teardown quo rem pow half rOne tCmp) :=
    blockWF_seq (blockWF_sub _ _)
      (blockWF_seq (blockWF_add _ _) (blockWF_seq (blockWF_copy _ _) (blockWF_sub _ _)))
  have hwf_outer : BlockWF (bDivMod2Outer quo rem pow half rZero rOne tCmp) :=
    blockWF_seq hwf_su (blockWF_seq (blockWF_whileNZ _ _ hwf_in) hwf_td)
  let rInit := Function.update
    (Function.update (Function.update r quo 0) rem (r src)) tCmp (r src - 1)
  have hInitRun := blockRuns_divMod2Init src quo rem rOne tCmp
    hd_sq hd_sr hd_qr hd_qt hd_rt hd_qo hd_ro hd_ot r h1
  let InvOut : (Fin (k + 1) → ℕ) → Prop := fun s =>
    s quo * 2 + s rem = N ∧
    s tCmp = s rem - 1 ∧
    s rOne = 1 ∧
    (∀ j, j ≠ quo → j ≠ rem → j ≠ pow → j ≠ half → j ≠ tCmp → s j = r j)
  have hInvInit : InvOut rInit := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [rInit, Function.update_of_ne hd_qt, Function.update_of_ne hd_qr,
        Function.update_self, Function.update_of_ne hd_rt, zero_mul, zero_add, N]
    · simp only [rInit, Function.update_self, Function.update_of_ne hd_rt]
    · simp only [rInit, Function.update_of_ne hd_ot, Function.update_of_ne hd_ro.symm,
        Function.update_of_ne hd_qo.symm, h1]
    · intro j hq hr _ _ ht
      simp only [rInit, Function.update_of_ne ht, Function.update_of_ne hr,
        Function.update_of_ne hq]
  have hrInit_z : rInit rZero = 0 := by
    simp only [rInit, Function.update_of_ne hd_zt, Function.update_of_ne hd_rz.symm,
      Function.update_of_ne hd_qz.symm, hz]
  have hOuterStep : ∀ s, InvOut s → s tCmp ≠ 0 → s rZero = 0 →
      ∃ s' steps, steps ≤ N.size * 9 + 15 ∧
        BlockRuns (bDivMod2Outer quo rem pow half rZero rOne tCmp) s s' steps ∧
        InvOut s' ∧ s' rZero = 0 ∧ (s' rem).size < (s rem).size := by
    intro s ⟨hmul, hcmp, hs1, hother⟩ hnz hsz
    have hsrem_ge2 : 2 ≤ s rem := by omega
    have hsrem_leN : s rem ≤ N := by omega
    let s6 := Function.update
      (Function.update (Function.update s pow 2) half 1) tCmp (s rem + 1 - 4)
    have hsetup := blockRuns_divMod2Setup rem pow half rOne tCmp
      hd_rp hd_rh hd_rt hd_ph hd_po hd_pt hd_ho hd_ht hd_ot s hs1
    let InvIn : (Fin (k + 1) → ℕ) → Prop := fun u =>
      u rem = s rem ∧ u quo = s quo ∧ u pow = 2 * u half ∧ 2 ≤ u pow ∧ u pow ≤ u rem ∧
      u tCmp = u rem + 1 - 2 * u pow ∧ u rOne = 1 ∧
      (∀ j, j ≠ quo → j ≠ rem → j ≠ pow → j ≠ half → j ≠ tCmp → u j = s j)
    have hInvIn_s6 : InvIn s6 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [s6, Function.update_of_ne hd_rt, Function.update_of_ne hd_rh,
          Function.update_of_ne hd_rp]
      · simp only [s6, Function.update_of_ne hd_qt, Function.update_of_ne hd_qh,
          Function.update_of_ne hd_qp]
      · simp only [s6, Function.update_of_ne hd_pt, Function.update_of_ne hd_ph,
          Function.update_self, Function.update_of_ne hd_ht]
      · simp only [s6, Function.update_of_ne hd_pt, Function.update_of_ne hd_ph,
          Function.update_self, le_refl]
      · simp only [s6, Function.update_of_ne hd_pt, Function.update_of_ne hd_ph,
          Function.update_self, Function.update_of_ne hd_rt, Function.update_of_ne hd_rh,
          Function.update_of_ne hd_rp]; exact hsrem_ge2
      · simp only [s6, Function.update_self, Function.update_of_ne hd_rt,
          Function.update_of_ne hd_rh, Function.update_of_ne hd_rp,
          Function.update_of_ne hd_pt, Function.update_of_ne hd_ph]
      · simp only [s6, Function.update_of_ne hd_ot, Function.update_of_ne hd_ho.symm,
          Function.update_of_ne hd_po.symm, hs1]
      · intro j _ _ hp hh ht
        simp only [s6, Function.update_of_ne ht, Function.update_of_ne hh,
          Function.update_of_ne hp]
    have hs6_z : s6 rZero = 0 := by
      simp only [s6, Function.update_of_ne hd_zt, Function.update_of_ne hd_hz.symm,
        Function.update_of_ne hd_pz.symm, hsz]
    have hInnerStep : ∀ u, InvIn u → u tCmp ≠ 0 → u rZero = 0 →
        ∃ u' st, st ≤ 7 ∧ BlockRuns (bDivMod2Inner rem pow half rOne tCmp) u u' st ∧
          InvIn u' ∧ u' rZero = 0 ∧
          (u' rem).size - (u' pow).size < (u rem).size - (u pow).size := by
      intro u ⟨hur, huq, hup2, hu2, hule, huc, hu1, huoth⟩ hunz huz
      have h2le : 2 * u pow ≤ u rem := by omega
      let u' := Function.update
        (Function.update (Function.update u pow (2 * u pow)) half (2 * u half))
        tCmp (u rem + 1 - 2 * (2 * u pow))
      have hrunB := blockRuns_divMod2Inner rem pow half rOne tCmp
        hd_rp hd_rh hd_rt hd_ph hd_po hd_pt hd_ho hd_ht hd_ot u hu1
      have hu'r : u' rem = u rem := by
        simp only [u', Function.update_of_ne hd_rt, Function.update_of_ne hd_rh,
          Function.update_of_ne hd_rp]
      have hu'p : u' pow = 2 * u pow := by
        simp only [u', Function.update_of_ne hd_pt, Function.update_of_ne hd_ph,
          Function.update_self]
      have hu'h : u' half = 2 * u half := by
        simp only [u', Function.update_of_ne hd_ht, Function.update_self]
      have hu'q : u' quo = u quo := by
        simp only [u', Function.update_of_ne hd_qt, Function.update_of_ne hd_qh,
          Function.update_of_ne hd_qp]
      refine ⟨u', 7, le_rfl, hrunB, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · exact hu'r.trans hur
      · exact hu'q.trans huq
      · rw [hu'p, hu'h, hup2]
      · rw [hu'p]; omega
      · rw [hu'p, hu'r]; exact h2le
      · rw [hu'p, hu'r]; simp only [u', Function.update_self]
      · simp only [u', Function.update_of_ne hd_ot, Function.update_of_ne hd_ho.symm,
          Function.update_of_ne hd_po.symm, hu1]
      · intro j hq hr hp hh ht
        simp only [u', Function.update_of_ne ht, Function.update_of_ne hh,
          Function.update_of_ne hp]
        exact huoth j hq hr hp hh ht
      · simp only [u', Function.update_of_ne hd_zt, Function.update_of_ne hd_hz.symm,
          Function.update_of_ne hd_pz.symm, huz]
      · rw [hu'r, hu'p]
        have hsz1 := size_two_mul_ge (by omega : 0 < u pow)
        have hsz2 := Nat.size_le_size h2le
        omega
    obtain ⟨sMid, stepsIn, hstepsIn, hRunIn, hInvMid, hMidCmp, hMidZ⟩ :=
      blockRuns_whileNZ InvIn (fun u => (u rem).size - (u pow).size) 7 hwf_in
        hInnerStep hInvIn_s6 hs6_z
    rcases hInvMid with ⟨hm_r, hm_q, hm_p2, hm_2, hm_le, hm_c, hm_1, hm_oth⟩
    have hm_lt : sMid rem < 2 * sMid pow := by omega
    let s' := Function.update
      (Function.update (Function.update sMid rem (sMid rem - sMid pow))
        quo (sMid quo + sMid half))
      tCmp (sMid rem - sMid pow - 1)
    have hteardown := blockRuns_divMod2Teardown quo rem pow half rOne tCmp
      hd_qr hd_qh hd_qt hd_qo hd_rp hd_rh hd_rt hd_ro hd_ot sMid hm_1
    have hsteps_le : 9 + (stepsIn + 5) ≤ N.size * 9 + 15 := by
      have hs6_sz : (s6 rem).size ≤ N.size := by
        have : s6 rem = s rem := by
          simp only [s6, Function.update_of_ne hd_rt, Function.update_of_ne hd_rh,
            Function.update_of_ne hd_rp]
        rw [this]; exact Nat.size_le_size hsrem_leN
      have : (s6 rem).size - (s6 pow).size ≤ N.size := by omega
      nlinarith
    refine ⟨s', 9 + (stepsIn + 5), hsteps_le,
      blockRuns_seq hsetup (blockRuns_seq hRunIn hteardown), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · have hs'q : s' quo = sMid quo + sMid half := by
        simp only [s', Function.update_of_ne hd_qt, Function.update_self]
      have hs'r : s' rem = sMid rem - sMid pow := by
        simp only [s', Function.update_of_ne hd_rt, Function.update_of_ne hd_qr.symm,
          Function.update_self]
      rw [hs'q, hs'r, hm_q, hm_r]; omega
    · simp only [s', Function.update_self, Function.update_of_ne hd_rt,
        Function.update_of_ne hd_qr.symm]
    · simp only [s', Function.update_of_ne hd_ot, Function.update_of_ne hd_qo.symm,
        Function.update_of_ne hd_ro.symm, hm_1]
    · intro j hq hr hp hh ht
      simp only [s', Function.update_of_ne ht, Function.update_of_ne hq, Function.update_of_ne hr]
      exact (hm_oth j hq hr hp hh ht).trans (hother j hq hr hp hh ht)
    · simp only [s', Function.update_of_ne hd_zt, Function.update_of_ne hd_qz.symm,
        Function.update_of_ne hd_rz.symm, hMidZ]
    · have hs'r : s' rem = sMid rem - sMid pow := by
        simp only [s', Function.update_of_ne hd_rt, Function.update_of_ne hd_qr.symm,
          Function.update_self]
      rw [hs'r, ← hm_r]
      exact divMod2_size_sub_lt (by omega) hm_le hm_lt
  obtain ⟨r_end, stepsOut, hstepsOut, hRunOut, hInvEnd, hCmpEnd, _⟩ :=
    blockRuns_whileNZ InvOut (fun s => (s rem).size) (N.size * 9 + 15) hwf_outer
      hOuterStep hInvInit hrInit_z
  have hInvInit_sz : (rInit rem).size = N.size := by
    simp only [rInit, Function.update_of_ne hd_rt, Function.update_self, N]
  rw [hInvInit_sz, show (N.size * 9 + 15 + 2) = N.size * 9 + 17 from rfl] at hstepsOut
  refine ⟨r_end, 6 + stepsOut, ?_, blockRuns_seq hInitRun hRunOut, ?_, ?_, hInvEnd.2.2.2⟩
  · dsimp only [divMod2Bound, N] at hstepsOut ⊢; omega
  · rcases hInvEnd with ⟨hmul, hcmp, _, _⟩; omega
  · rcases hInvEnd with ⟨hmul, hcmp, _, _⟩; omega

/-- Division and remainder by `4`: sets `quo := src / 4` and `rem := src % 4`,
clobbering `q1, r1, pow, half, tCmp` and preserving all other registers. -/
def bDivMod4 {k : ℕ} (src quo rem q1 r1 pow half rZero rOne tCmp : Fin (k + 1)) :
    RMProgram k :=
  blockSeq (bDivMod2 src q1 r1 pow half rZero rOne tCmp)
    (blockSeq (bDivMod2 q1 quo rem pow half rZero rOne tCmp)
      (blockSeq (bAdd rem rem) (bAdd rem r1)))

/-- Well-formedness of `bDivMod4`. -/
theorem blockWF_divMod4 {k : ℕ}
    (src quo rem q1 r1 pow half rZero rOne tCmp : Fin (k + 1)) :
    BlockWF (bDivMod4 src quo rem q1 r1 pow half rZero rOne tCmp) :=
  blockWF_seq (blockWF_divMod2 _ _ _ _ _ _ _ _)
    (blockWF_seq (blockWF_divMod2 _ _ _ _ _ _ _ _)
      (blockWF_seq (blockWF_add _ _) (blockWF_add _ _)))

/-- Correctness and step bound for `bDivMod4`. -/
theorem blockRuns_divMod4 {k : ℕ}
    (src quo rem q1 r1 pow half rZero rOne tCmp : Fin (k + 1))
    (_h_sq : src ≠ quo) (_h_sr : src ≠ rem) (h_sq1 : src ≠ q1) (h_sr1 : src ≠ r1)
    (h_qr : quo ≠ rem) (h_qq1 : quo ≠ q1) (h_qr1 : quo ≠ r1) (h_qp : quo ≠ pow)
    (h_qh : quo ≠ half) (h_qz : quo ≠ rZero) (h_qo : quo ≠ rOne) (h_qt : quo ≠ tCmp)
    (h_rq1 : rem ≠ q1) (h_rr1 : rem ≠ r1) (h_rp : rem ≠ pow) (h_rh : rem ≠ half)
    (h_rz : rem ≠ rZero) (h_ro : rem ≠ rOne) (h_rt : rem ≠ tCmp)
    (h_q1r1 : q1 ≠ r1) (h_q1p : q1 ≠ pow) (h_q1h : q1 ≠ half) (h_q1z : q1 ≠ rZero)
    (h_q1o : q1 ≠ rOne) (h_q1t : q1 ≠ tCmp)
    (h_r1p : r1 ≠ pow) (h_r1h : r1 ≠ half) (h_r1z : r1 ≠ rZero) (h_r1o : r1 ≠ rOne)
    (h_r1t : r1 ≠ tCmp)
    (h_ph : pow ≠ half) (h_pz : pow ≠ rZero) (h_po : pow ≠ rOne) (h_pt : pow ≠ tCmp)
    (h_hz : half ≠ rZero) (h_ho : half ≠ rOne) (h_ht : half ≠ tCmp)
    (h_zt : rZero ≠ tCmp) (h_ot : rOne ≠ tCmp)
    (r : Fin (k + 1) → ℕ) (hz : r rZero = 0) (h1 : r rOne = 1) :
    ∃ r_end steps,
      steps ≤ 2 * divMod2Bound (r src) + 2 ∧
      BlockRuns (bDivMod4 src quo rem q1 r1 pow half rZero rOne tCmp) r r_end steps ∧
      r_end quo = r src / 4 ∧
      r_end rem = r src % 4 ∧
      (∀ j, j ≠ quo → j ≠ rem → j ≠ q1 → j ≠ r1 → j ≠ pow → j ≠ half → j ≠ tCmp →
        r_end j = r j) := by
  obtain ⟨r1s, st1, hst1, hrun1, hq1_eq, hr1_eq, hoth1⟩ :=
    blockRuns_divMod2 src q1 r1 pow half rZero rOne tCmp
      h_sq1 h_sr1 h_q1r1 h_q1p h_q1h h_q1z h_q1o h_q1t
      h_r1p h_r1h h_r1z h_r1o h_r1t h_ph h_pz h_po h_pt h_hz h_ho h_ht h_zt h_ot r hz h1
  have hr1z : r1s rZero = 0 :=
    (hoth1 rZero h_q1z.symm h_r1z.symm h_pz.symm h_hz.symm h_zt).trans hz
  have hr1o : r1s rOne = 1 :=
    (hoth1 rOne h_q1o.symm h_r1o.symm h_po.symm h_ho.symm h_ot).trans h1
  obtain ⟨r2s, st2, hst2, hrun2, hq2_eq, hr2_eq, hoth2⟩ :=
    blockRuns_divMod2 q1 quo rem pow half rZero rOne tCmp
      h_qq1.symm h_rq1.symm h_qr h_qp h_qh h_qz h_qo h_qt
      h_rp h_rh h_rz h_ro h_rt h_ph h_pz h_po h_pt h_hz h_ho h_ht h_zt h_ot r1s hr1z hr1o
  let r3s := Function.update r2s rem (r2s rem + r2s rem)
  let r4s := Function.update r3s rem (r3s rem + r3s r1)
  have hrun := blockRuns_seq hrun1
    (blockRuns_seq hrun2 (blockRuns_seq (blockRuns_add rem rem r2s) (blockRuns_add rem r1 r3s)))
  have hdiv_sz : (r src / 2).size ≤ (r src).size := Nat.size_le_size (Nat.div_le_self _ _)
  have hbnd : st1 + (st2 + (1 + 1)) ≤ 2 * divMod2Bound (r src) + 2 := by
    unfold divMod2Bound at hst1 hst2 ⊢
    rw [hq1_eq] at hst2
    have hmul := Nat.mul_le_mul hdiv_sz
      (by nlinarith : (r src / 2).size * 9 + 17 ≤ (r src).size * 9 + 17)
    omega
  refine ⟨r4s, st1 + (st2 + (1 + 1)), hbnd, hrun, ?_, ?_, ?_⟩
  · have : r4s quo = r2s quo := by simp [r4s, r3s, h_qr]
    rw [this, hq2_eq, hq1_eq, Nat.div_div_eq_div_mul]
  · have hr1_2 : r2s r1 = r1s r1 := hoth2 r1 h_qr1.symm h_rr1.symm h_r1p h_r1h h_r1t
    have hrem4 : r4s rem = 2 * r2s rem + r2s r1 := by
      simp [r4s, r3s, h_rr1.symm]; omega
    rw [hrem4, hr2_eq, hq1_eq, hr1_2, hr1_eq]
    omega
  · intro j hq hr hq1 hr1 hp hh ht
    simp only [r4s, r3s, Function.update_of_ne hr]
    exact (hoth2 j hq hr hp hh ht).trans (hoth1 j hq1 hr1 hp hh ht)

end Papers.lipics_mfcs_2019_23





