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

public import Papers.lipics_mfcs_2019_23.NormalODE
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Register-Machine Witness Reader and Parametric ODE Compiler (Section 7 Helper)

Provides internal infrastructure for the `FNP` completeness proof in `FNP.lean`:
- Prefix-1 bitstring codec (`natOfBits1`, `bitsOfNat1`) and polynomial-time bounds.
- Register-machine lifting and program relocation (`liftRMProgram`, `rmStep_append_shift`).
- 9-instruction witness-reader RM (`readProg`), parametric ODE simulation (`fnpSimODE`),
  coupled trace correspondence (`fnpSol_eq`), unified reader loop/exit execution lemmas
  (`rmTrace_witnessParam`, `rmTrace_halt_extract`), and trace bit extraction
  (`extractBitsFromTrace`).
-/

public section

namespace Papers.lipics_mfcs_2019_23

open Turing.MultiTapeTM ComputableInPolyTime Cslib

/-! ### Bitstring ↔ `ℕ` Prefix-1 Codec -/

/-- Injectively encode a bitstring `s : List Bool` as a positive natural number `≥ 1` by
prepending a leading `1` bit in most-significant position. -/
@[expose] def natOfBits1 (s : List Bool) : ℕ :=
  s.foldl (fun acc b => 2 * acc + b.toNat) 1

/-- Inverse of `natOfBits1`: drop the leading `true` bit from `n.bits.reverse`. -/
@[expose] def bitsOfNat1 (n : ℕ) : List Bool :=
  n.bits.reverse.tail

private theorem natOfBits1_foldl_pos (s : List Bool) (acc : ℕ) (hacc : 1 ≤ acc) :
    1 ≤ s.foldl (fun a b => 2 * a + b.toNat) acc := by
  induction s generalizing acc with
  | nil => exact hacc
  | cons b s ih => exact ih (2 * acc + b.toNat) (by omega)

theorem natOfBits1_pos (s : List Bool) : 1 ≤ natOfBits1 s :=
  natOfBits1_foldl_pos s 1 le_rfl

private theorem foldl_bits_eq (s : List Bool) (acc : ℕ) (hacc : 1 ≤ acc) :
    (s.foldl (fun a b => 2 * a + b.toNat) acc).bits = s.reverse ++ acc.bits := by
  induction s generalizing acc with
  | nil => simp
  | cons b s ih =>
    have hbit : Nat.bit b acc = 2 * acc + b.toNat := by
      cases b <;> simp [Nat.bit_val]
    have hnext : (2 * acc + b.toNat).bits = b :: acc.bits := by
      rw [← hbit]
      exact Nat.bits_append_bit acc b (fun hz => by omega)
    rw [List.foldl_cons, ih (2 * acc + b.toNat) (by omega), hnext, List.reverse_cons,
      List.append_assoc, List.singleton_append]

theorem natOfBits1_bits (s : List Bool) : (natOfBits1 s).bits = s.reverse ++ [true] := by
  simpa [natOfBits1] using foldl_bits_eq s 1 le_rfl

@[simp]
theorem bitsOfNat1_natOfBits1 (s : List Bool) : bitsOfNat1 (natOfBits1 s) = s := by
  simp [bitsOfNat1, natOfBits1_bits, List.reverse_append]

theorem natOfBits1_bitLen (s : List Bool) : bitLen (natOfBits1 s : ℤ) = s.length + 1 := by
  have hpos := natOfBits1_pos s
  rw [bitLen_eq_size_of_ne_zero (by omega), ← Nat.size_eq_bits_len, natOfBits1_bits]
  simp

private theorem natOfBits1_append_singleton (s : List Bool) (b : Bool) :
    natOfBits1 (s ++ [b]) = 2 * natOfBits1 s + b.toNat := by
  simp [natOfBits1]

theorem natOfBits1_computableInPolyTime :
    ComputableInPolyTime natOfBits1 encBits encNat := by
  have h : ComputableInPolyTime (fun s : List Bool => s.reverse ++ [true]) encBits encBits :=
    bitsAppend bitsReverse (const [true])
  exact h.of_enc_eq fun s => by simp [encNat_apply, natOfBits1_bits]

theorem bitsOfNat1_computableInPolyTime :
    ComputableInPolyTime bitsOfNat1 encNat encBits :=
  bitsTail.comp (bitsReverse.comp natBits)

/-! ### Register-Machine Lifting, Witness Reader, and ODE Compiler -/

/-- Embed a register-machine instruction from `k₁ + 1` registers into `k₂ + 1` registers. -/
@[expose] def liftRMInstr {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : RMInstr k₁ → RMInstr k₂
  | .addReg dst src => .addReg (dst.castLE (by omega)) (src.castLE (by omega))
  | .subReg dst src => .subReg (dst.castLE (by omega)) (src.castLE (by omega))
  | .setZero dst => .setZero (dst.castLE (by omega))
  | .setOne dst => .setOne (dst.castLE (by omega))
  | .jz reg target => .jz (reg.castLE (by omega)) target
  | .halt => .halt

theorem liftRMInstr_addReg {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (dst src : Fin (k₁ + 1)) :
    liftRMInstr hk (.addReg dst src) =
      .addReg (dst.castLE (by omega)) (src.castLE (by omega)) := rfl
theorem liftRMInstr_subReg {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (dst src : Fin (k₁ + 1)) :
    liftRMInstr hk (.subReg dst src) =
      .subReg (dst.castLE (by omega)) (src.castLE (by omega)) := rfl
theorem liftRMInstr_setZero {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (dst : Fin (k₁ + 1)) :
    liftRMInstr hk (.setZero dst) = .setZero (dst.castLE (by omega)) := rfl
theorem liftRMInstr_setOne {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (dst : Fin (k₁ + 1)) :
    liftRMInstr hk (.setOne dst) = .setOne (dst.castLE (by omega)) := rfl
theorem liftRMInstr_jz {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (reg : Fin (k₁ + 1)) (target : ℕ) :
    liftRMInstr hk (.jz reg target) = .jz (reg.castLE (by omega)) target := rfl
theorem liftRMInstr_halt {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    liftRMInstr hk .halt = .halt := rfl

/-- Embed a register-machine program from `k₁ + 1` registers into `k₂ + 1` registers. -/
@[expose] def liftRMProgram {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (prog : RMProgram k₁) : RMProgram k₂ :=
  prog.map (liftRMInstr hk)

theorem liftRMProgram_eq {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (prog : RMProgram k₁) :
    liftRMProgram hk prog = prog.map (liftRMInstr hk) := rfl

theorem liftRMProgram_getD {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (prog : RMProgram k₁) (i : ℕ) :
    (liftRMProgram hk prog).getD i .halt = liftRMInstr hk (prog.getD i .halt) := by
  by_cases hi : i < prog.length
  · simp [liftRMProgram, List.getD_eq_getElem?_getD, hi]
  · simp [liftRMProgram, List.getD_eq_getElem?_getD, hi, liftRMInstr]

/-- Pad a `(k₁ + 1)`-register file with zeros to `k₂ + 1` registers. -/
@[expose] def liftRMRegs {k₁ k₂ : ℕ} (_ : k₁ ≤ k₂) (r : Fin (k₁ + 1) → ℕ) :
    Fin (k₂ + 1) → ℕ :=
  fun i => if _ : i.val ≤ k₁ then r ⟨i.val, by omega⟩ else 0

theorem liftRMRegs_eq {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (r : Fin (k₁ + 1) → ℕ) (i : Fin (k₂ + 1)) :
    liftRMRegs hk r i = if _ : i.val ≤ k₁ then r ⟨i.val, by omega⟩ else 0 := rfl

theorem liftRMRegs_castLE {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (r : Fin (k₁ + 1) → ℕ)
    (j : Fin (k₁ + 1)) :
    liftRMRegs hk r (j.castLE (by omega)) = r j := by
  have hj : j.val ≤ k₁ := Nat.le_of_lt_succ j.isLt
  simp [liftRMRegs, hj]

theorem liftRMRegs_update {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (r : Fin (k₁ + 1) → ℕ)
    (j : Fin (k₁ + 1)) (val : ℕ) :
    Function.update (liftRMRegs hk r) (j.castLE (by omega)) val =
      liftRMRegs hk (Function.update r j val) := by
  funext i
  by_cases hij : i = j.castLE (by omega)
  · subst hij
    rw [Function.update_self, liftRMRegs_castLE, Function.update_self]
  · rw [Function.update_of_ne hij]
    by_cases hi : i.val ≤ k₁
    · have hj' : (⟨i.val, by omega⟩ : Fin (k₁ + 1)) ≠ j := by
        intro h
        apply hij
        ext
        simpa using congrArg Fin.val h
      simp [liftRMRegs, hi, Function.update_of_ne hj']
    · simp [liftRMRegs, hi]

theorem rmRun_liftRMProgram {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (prog : RMProgram k₁)
    (st : RMState k₁) (t : ℕ) :
    rmRun (liftRMProgram hk prog) ⟨st.pc, liftRMRegs hk st.regs⟩ t =
      ⟨(rmRun prog st t).pc, liftRMRegs hk (rmRun prog st t).regs⟩ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [rmRun_succ, ih, rmRun_succ]
    simp only [rmStep_eq, liftRMProgram_getD]
    cases prog.getD (rmRun prog st t).pc .halt with
    | addReg _ _ => simp [liftRMInstr, liftRMRegs_castLE, liftRMRegs_update]
    | subReg _ _ => simp [liftRMInstr, liftRMRegs_castLE, liftRMRegs_update]
    | setZero _ => simp [liftRMInstr, liftRMRegs_update]
    | setOne _ => simp [liftRMInstr, liftRMRegs_update]
    | jz _ _ => simp [liftRMInstr, liftRMRegs_castLE]
    | halt => rfl

theorem liftRMRegs_rmInit {k₁ k₂ p : ℕ} (hk : k₁ ≤ k₂) (hp : p ≤ k₁)
    (y : Fin p → ℕ) :
    liftRMRegs hk (rmInit y).regs = (rmInit (k := k₂) y).regs := by
  funext i
  by_cases hi : i.val ≤ k₁
  · simp [liftRMRegs, hi, rmInit_regs_eq]
  · have hnot : ¬ (1 ≤ i.val ∧ i.val ≤ p) := by omega
    simp [liftRMRegs, hi, rmInit_regs_eq, hnot]

theorem rmStep_append_shift {k : ℕ} (prefixProg prog : RMProgram k) (st : RMState k) :
    rmStep (prefixProg ++ prog.map (RMInstr.shift prefixProg.length))
        ⟨st.pc + prefixProg.length, st.regs⟩ =
      ⟨(rmStep prog st).pc + prefixProg.length, (rmStep prog st).regs⟩ := by
  let off := prefixProg.length
  let full := prefixProg ++ prog.map (RMInstr.shift off)
  by_cases hpc : st.pc < prog.length
  · have hget : full.getD (st.pc + off) .halt = (prog.getD st.pc .halt).shift off := by
      have happ := List.getElem?_append_right (l₁ := prefixProg)
        (l₂ := prog.map (RMInstr.shift off)) (by simp [off] : prefixProg.length ≤ st.pc + off)
      have hsub : st.pc + off - prefixProg.length = st.pc := by simp [off]
      simp [full, List.getD_eq_getElem?_getD, happ, hsub, hpc]
    rw [rmStep_eq, rmStep_eq]
    dsimp only [full, off] at hget
    rw [hget]
    cases prog.getD st.pc .halt with
    | addReg _ _ => simp [RMInstr.shift_addReg, Nat.add_right_comm]
    | subReg _ _ => simp [RMInstr.shift_subReg, Nat.add_right_comm]
    | setZero _ => simp [RMInstr.shift_setZero, Nat.add_right_comm]
    | setOne _ => simp [RMInstr.shift_setOne, Nat.add_right_comm]
    | jz _ _ =>
      simp only [RMInstr.shift_jz]
      split_ifs <;> simp [Nat.add_right_comm]
    | halt => rfl
  · have hge : prog.length ≤ st.pc := Nat.le_of_not_lt hpc
    have hlen_full : full.length ≤ st.pc + off := by simp [full, off]; omega
    have hget1 : full.getD (st.pc + off) .halt = .halt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen_full]
      rfl
    have hget2 : prog.getD st.pc .halt = .halt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      rfl
    rw [rmStep_eq, rmStep_eq]
    dsimp only [full, off] at hget1
    rw [hget1, hget2]

/-- Prefix register-machine subroutine (9 instructions) that reads a witness string bit-by-bit
into register `R_{p+1}` via parameter-injected bit register `R_{p+2}`. -/
@[expose] def readProg (k p : ℕ) (hp : p + 2 ≤ k) : RMProgram k :=
  let rS : Fin (k + 1) := ⟨p + 1, by omega⟩
  let rOne : Fin (k + 1) := ⟨p + 2, by omega⟩
  [ .setOne rS,
    .setZero rOne,
    .jz rOne 8,
    .addReg rS rS,
    .setZero rOne,
    .addReg rS rOne,
    .setZero rOne,
    .jz rOne 1,
    .setZero rOne ]

theorem readProg_eq (k p : ℕ) (hp : p + 2 ≤ k) :
    readProg k p hp =
      [ .setOne ⟨p + 1, by omega⟩,
        .setZero ⟨p + 2, by omega⟩,
        .jz ⟨p + 2, by omega⟩ 8,
        .addReg ⟨p + 1, by omega⟩ ⟨p + 1, by omega⟩,
        .setZero ⟨p + 2, by omega⟩,
        .addReg ⟨p + 1, by omega⟩ ⟨p + 2, by omega⟩,
        .setZero ⟨p + 2, by omega⟩,
        .jz ⟨p + 2, by omega⟩ 1,
        .setZero ⟨p + 2, by omega⟩ ] := rfl

/-- One register-machine step with parameter injection: when `st.pc` is `1` or `4`, writes
`if b then 1 else 0` into `R_{p+2}` after executing `rmStep prog st`. -/
@[expose] def readOneStep {k p : ℕ} (hp : p + 2 ≤ k) (prog : RMProgram k) (b : Bool)
    (st : RMState k) : RMState k :=
  let rOne : Fin (k + 1) := ⟨p + 2, by omega⟩
  let st' := rmStep prog st
  if st.pc = 1 ∨ st.pc = 4 then
    ⟨st'.pc, Function.update st'.regs rOne (if b then 1 else 0)⟩
  else st'

theorem readOneStep_ge9 {k p : ℕ} (hp : p + 2 ≤ k) (prog : RMProgram k) (b : Bool)
    (st : RMState k) (hst : 9 ≤ st.pc) :
    readOneStep hp prog b st = rmStep prog st := by
  have h1 : st.pc ≠ 1 := by omega
  have h4 : st.pc ≠ 4 := by omega
  simp [readOneStep, h1, h4]

private def eqIntPoly' {V : Type*} (a b : SgPoly V) : SgPoly V :=
  .sub (.const 1) (.add (.sg (.sub a b)) (.sg (.sub b a)))

private theorem eqIntPoly'_degInFin {d : ℕ} {ι : Type*} (a b : SgPoly (Fin d ⊕ ι)) :
    (eqIntPoly' a b).degInFin = 0 := rfl

private theorem eqIntPoly'_eval {V : Type*} (env : V → ℤ) (a b : SgPoly V) :
    (eqIntPoly' a b).eval env = if a.eval env = b.eval env then 1 else 0 := by
  simp only [eqIntPoly', SgPoly.eval_const, SgPoly.eval_add, SgPoly.eval_sub, SgPoly.eval_sg,
    sgInt_eq]
  by_cases heq : a.eval env = b.eval env
  · simp [heq]
  · rcases lt_or_gt_of_ne heq with h | h <;> simp [heq, h, not_lt.mpr h.le]

private def sgFinSum' {V : Type*} : (n : ℕ) → (Fin n → SgPoly V) → SgPoly V
  | 0, _ => .const 0
  | n + 1, f => .add (sgFinSum' n (fun i => f i.castSucc)) (f (Fin.last n))

private theorem sgFinSum'_degInFin {d : ℕ} {ι : Type*} :
    ∀ (n : ℕ) (f : Fin n → SgPoly (Fin d ⊕ ι)),
      (∀ i, (f i).degInFin = 0) → (sgFinSum' n f).degInFin = 0
  | 0, _, _ => rfl
  | n + 1, f, hf => by
    simp [sgFinSum', SgPoly.degInFin, sgFinSum'_degInFin n _ (fun i => hf i.castSucc),
      hf (Fin.last n)]

private theorem sgFinSum'_eval {V : Type*} (env : V → ℤ) :
    ∀ (n : ℕ) (f : Fin n → SgPoly V),
      (sgFinSum' n f).eval env = ∑ i : Fin n, (f i).eval env
  | 0, _ => by simp [sgFinSum', SgPoly.eval]
  | n + 1, f => by
    simp [sgFinSum', SgPoly.eval, Fin.sum_univ_castSucc, sgFinSum'_eval env n]

private def sgMapFinVar1 {d₁ d₂ p : ℕ} (emb : Fin d₁ → Fin d₂) :
    SgPoly (LinearODEVar d₁ 0 p) → SgPoly (LinearODEVar d₂ 1 p)
  | .var (.inl i) => .var (.inl (emb i))
  | .var (.inr (.inl j)) => Fin.elim0 j
  | .var (.inr (.inr k)) => .var (.inr (.inr k))
  | .const c => .const c
  | .add a b => .add (sgMapFinVar1 emb a) (sgMapFinVar1 emb b)
  | .sub a b => .sub (sgMapFinVar1 emb a) (sgMapFinVar1 emb b)
  | .mul a b => .mul (sgMapFinVar1 emb a) (sgMapFinVar1 emb b)
  | .sg a => .sg (sgMapFinVar1 emb a)

private theorem sgMapFinVar1_degInFin {d₁ d₂ p : ℕ} (emb : Fin d₁ → Fin d₂) :
    ∀ P : SgPoly (LinearODEVar d₁ 0 p),
      P.degInFin = 0 → (sgMapFinVar1 emb P).degInFin = 0
  | .var (.inl _), h => by simp [SgPoly.degInFin] at h
  | .var (.inr (.inl j)), _ => Fin.elim0 j
  | .var (.inr (.inr _)), _ => rfl
  | .const _, _ => rfl
  | .add a b, h => by
    simp only [SgPoly.degInFin, Nat.max_eq_zero_iff] at h
    simp [sgMapFinVar1, SgPoly.degInFin, sgMapFinVar1_degInFin emb a h.1,
      sgMapFinVar1_degInFin emb b h.2]
  | .sub a b, h => by
    simp only [SgPoly.degInFin, Nat.max_eq_zero_iff] at h
    simp [sgMapFinVar1, SgPoly.degInFin, sgMapFinVar1_degInFin emb a h.1,
      sgMapFinVar1_degInFin emb b h.2]
  | .mul a b, h => by
    simp only [SgPoly.degInFin, Nat.add_eq_zero_iff] at h
    simp [sgMapFinVar1, SgPoly.degInFin, sgMapFinVar1_degInFin emb a h.1,
      sgMapFinVar1_degInFin emb b h.2]
  | .sg a, _ => rfl

private theorem sgMapFinVar1_eval {d₁ d₂ p : ℕ} (emb : Fin d₁ → Fin d₂)
    (v : Fin d₂ → ℤ) (w : Fin 1 → ℤ) (x : ℕ) (y : Fin p → ℕ) :
    ∀ P : SgPoly (LinearODEVar d₁ 0 p),
      (sgMapFinVar1 emb P).eval (Sum.elim v (mkLinearAuxEnv w x y)) =
        P.eval (Sum.elim (v ∘ emb) (mkLinearAuxEnv Fin.elim0 x y))
  | .var (.inl _) => rfl
  | .var (.inr (.inl j)) => Fin.elim0 j
  | .var (.inr (.inr (.inl ()))) => rfl
  | .var (.inr (.inr (.inr _))) => rfl
  | .const _ => rfl
  | .add a b => by
    simp [sgMapFinVar1, SgPoly.eval, sgMapFinVar1_eval emb v w x y a,
      sgMapFinVar1_eval emb v w x y b]
  | .sub a b => by
    simp [sgMapFinVar1, SgPoly.eval, sgMapFinVar1_eval emb v w x y a,
      sgMapFinVar1_eval emb v w x y b]
  | .mul a b => by
    simp [sgMapFinVar1, SgPoly.eval, sgMapFinVar1_eval emb v w x y a,
      sgMapFinVar1_eval emb v w x y b]
  | .sg a => by
    simp [sgMapFinVar1, SgPoly.eval, sgMapFinVar1_eval emb v w x y a]

/-- Shift index embedding `Fin (k + 2) → Fin (1 + (k + 2))` reserving slot `0` for output. -/
@[expose] def embFNP (k : ℕ) (i : Fin (k + 2)) : Fin (1 + (k + 2)) :=
  ⟨1 + i.val, by omega⟩

/-- Initial condition vector for `fnpSimODE`, holding `0` in slot `0` and `rmSimInit` in slots
`1 .. k + 2`. -/
@[expose] def fnpInit (k p : ℕ) (y : Fin p → ℕ) : Fin (1 + (k + 2)) → ℤ :=
  fun i => if _ : i.val = 0 then 0 else rmSimInit k p y ⟨i.val - 1, by omega⟩

theorem fnpInit_isNormal (k p : ℕ) : IsNormalInit (fnpInit k p) := by
  intro i
  by_cases hi0 : i.val = 0
  · left; exact ⟨0, fun _ => by simp [fnpInit, hi0]⟩
  · rcases rmSimInit_isNormal k p ⟨i.val - 1, by omega⟩ with ⟨c, hc⟩ | ⟨j, hj⟩
    · left; exact ⟨c, fun y => by simp [fnpInit, hi0, hc y]⟩
    · right; exact ⟨j, fun y => by simp [fnpInit, hi0, hj y]⟩

private theorem fnpInit_emb (k p : ℕ) (y : Fin p → ℕ) (i : Fin (k + 2)) :
    fnpInit k p y (embFNP k i) = rmSimInit k p y i := by
  have hi0 : (embFNP k i).val ≠ 0 := by simp [embFNP]
  have hsub : (⟨(embFNP k i).val - 1, by omega⟩ : Fin (k + 2)) = i := by
    ext; simp [embFNP]
  simp [fnpInit, hi0, hsub]

private def isNotHaltPoly {k p : ℕ} (prog : RMProgram k) :
    SgPoly (LinearODEVar (1 + (k + 2)) 1 p) :=
  let pcVar : SgPoly (LinearODEVar (1 + (k + 2)) 1 p) :=
    .var (.inl (embFNP k (Fin.last (k + 1))))
  sgFinSum' prog.length fun l =>
    if prog.get l = .halt then .const 0 else eqIntPoly' pcVar (.const (l.val : ℤ))

private theorem isNotHaltPoly_degInFin {k p : ℕ} (prog : RMProgram k) :
    (isNotHaltPoly (p := p) prog).degInFin = 0 := by
  refine sgFinSum'_degInFin _ _ fun l => ?_
  split_ifs
  · rfl
  · exact eqIntPoly'_degInFin _ _

private theorem isHaltedPoly_eval {k p : ℕ} (prog : RMProgram k) (st : RMState k)
    (v : Fin (1 + (k + 2)) → ℤ) (hv : v ∘ embFNP k = rmToVec k st)
    (w : Fin 1 → ℤ) (x : ℕ) (y : Fin p → ℕ) :
    (SgPoly.sub (.const 1) (isNotHaltPoly (p := p) prog)).eval
        (Sum.elim v (mkLinearAuxEnv w x y)) =
      if prog.getD st.pc .halt = .halt then 1 else 0 := by
  let env := Sum.elim v (mkLinearAuxEnv w x y)
  have hpc : (SgPoly.var (.inl (embFNP k (Fin.last (k + 1)))) :
      SgPoly (LinearODEVar (1 + (k + 2)) 1 p)).eval env = (st.pc : ℤ) := by
    change v (embFNP k (Fin.last (k + 1))) = (st.pc : ℤ)
    have h := congrFun hv (Fin.last (k + 1))
    simpa [Function.comp_apply] using h
  have hsum : (isNotHaltPoly (p := p) prog).eval env =
      ∑ l : Fin prog.length,
        if prog.get l = .halt then 0
        else if (st.pc : ℤ) = (l.val : ℤ) then 1 else 0 := by
    simp only [isNotHaltPoly, sgFinSum'_eval]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : prog.get l = .halt
    · simp only [h, ↓reduceIte, SgPoly.eval_const]
    · simp only [h, ↓reduceIte]; rw [eqIntPoly'_eval, hpc]; simp only [SgPoly.eval_const]; rfl
  simp only [SgPoly.eval_const, SgPoly.eval_sub]
  rw [hsum]
  by_cases hlt : st.pc < prog.length
  · let l₀ : Fin prog.length := ⟨st.pc, hlt⟩
    have hget : prog.getD st.pc .halt = prog.get l₀ := by
      simp [l₀, List.getD_eq_getElem?_getD, hlt]
    have hterm : ∑ l : Fin prog.length,
        (if prog.get l = .halt then (0 : ℤ)
         else if (st.pc : ℤ) = (l.val : ℤ) then 1 else 0) =
        if prog.get l₀ = .halt then 0 else 1 := by
      have heq : ∀ l : Fin prog.length,
          (if prog.get l = .halt then (0 : ℤ)
           else if (st.pc : ℤ) = (l.val : ℤ) then 1 else 0) =
          if l = l₀ then (if prog.get l₀ = .halt then 0 else 1) else 0 := by
        intro l
        by_cases hll : l = l₀
        · subst hll; simp [l₀]
        · have hne : (st.pc : ℤ) ≠ (l.val : ℤ) := by
            intro h
            apply hll
            ext; dsimp only [l₀]; omega
          split_ifs <;> simp_all
      simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hterm, hget]
    cases hh : prog.get l₀ <;> simp
  · have hhalt : prog.getD st.pc .halt = .halt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hlt)]
    have h0 : ∑ l : Fin prog.length,
        (if prog.get l = .halt then (0 : ℤ)
         else if (st.pc : ℤ) = (l.val : ℤ) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      have hne : (st.pc : ℤ) ≠ (l.val : ℤ) := by omega
      split_ifs <;> simp_all
    rw [h0, hhalt]
    simp

/-- Normal linear length-ODE data with 1 scalar parameter simulating `prog` with bit injection at
`pc = 1, 4` and recording `R_0` at halt into coordinate `0`. -/
def fnpSimODE {k p : ℕ} (_ : p + 2 ≤ k) (prog : RMProgram k) :
    EssentiallyLinearODEData (1 + (k + 2)) 1 p where
  A i j :=
    if i.val = 0 then
      if j.val = 0 then .const (-1)
      else if j.val = 1 then .sub (.const 1) (isNotHaltPoly (p := p) prog)
      else .const 0
    else if hj : 1 ≤ j.val then
      sgMapFinVar1 (embFNP k)
        ((rmSimODE k p prog).A ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩)
    else .const 0
  B i :=
    if i.val = 0 then .const 0
    else
      let i' : Fin (k + 2) := ⟨i.val - 1, by omega⟩
      let pcVar : SgPoly (LinearODEVar (1 + (k + 2)) 1 p) :=
        .var (.inl (embFNP k (Fin.last (k + 1))))
      let wVar : SgPoly (LinearODEVar (1 + (k + 2)) 1 p) := .var (.inr (.inl 0))
      let base := sgMapFinVar1 (embFNP k) ((rmSimODE k p prog).B i')
      if i'.val = p + 2 then
        .add base
          (.mul (.add (eqIntPoly' pcVar (.const 1)) (eqIntPoly' pcVar (.const 4)))
            (eqIntPoly' wVar (.const 1)))
      else base
  hA_deg i j := by
    by_cases hi : i.val = 0
    · by_cases hj0 : j.val = 0
      · simp [hi, hj0, SgPoly.degInFin_const]
      · by_cases hj1 : j.val = 1
        · simp [hi, hj1, SgPoly.degInFin_const, SgPoly.degInFin_sub, isNotHaltPoly_degInFin]
        · simp [hi, hj0, hj1, SgPoly.degInFin_const]
    · by_cases hj : 1 ≤ j.val
      · simp [hi, hj, sgMapFinVar1_degInFin _ _ ((rmSimODE k p prog).hA_deg _ _)]
      · simp [hi, hj, SgPoly.degInFin_const]
  hB_deg i := by
    dsimp only
    split_ifs
    · rfl
    · simp [SgPoly.degInFin_add, SgPoly.degInFin_mul,
        sgMapFinVar1_degInFin _ _ ((rmSimODE k p prog).hB_deg _),
        eqIntPoly'_degInFin]
    · exact sgMapFinVar1_degInFin _ _ ((rmSimODE k p prog).hB_deg _)

private theorem fnpSimODE_evalRhs_step {k p : ℕ} (hp : p + 2 ≤ k) (prog : RMProgram k)
    (hset : ∀ st : RMState k, st.pc = 1 ∨ st.pc = 4 →
      (rmStep prog st).regs ⟨p + 2, by omega⟩ = 0)
    (st : RMState k) (v : Fin (1 + (k + 2)) → ℤ) (hv : v ∘ embFNP k = rmToVec k st)
    (wVal : ℤ) (x : ℕ) (y : Fin p → ℕ) :
    let v' := fun i => v i + (fnpSimODE hp prog).evalRhs v (fun _ => wVal) x y i
    (v' 0 = if prog.getD st.pc .halt = .halt then (st.regs 0 : ℤ) else 0) ∧
    (v' ∘ embFNP k = rmToVec k (readOneStep hp prog (decide (wVal = 1)) st)) := by
  intro v'
  let w : Fin 1 → ℤ := fun _ => wVal
  let env := Sum.elim v (mkLinearAuxEnv w x y)
  have hstep_base := rmSimODE_step_eq prog st Fin.elim0 x y
  constructor
  · have hB0 : ((fnpSimODE hp prog).B 0).eval env = 0 := by
      simp [fnpSimODE, SgPoly.eval_const]
    have hsumA : ∑ j : Fin (1 + (k + 2)),
        ((fnpSimODE hp prog).A 0 j).eval env * v j =
        -v 0 + (if prog.getD st.pc .halt = .halt then 1 else 0) * v ⟨1, by omega⟩ := by
      rw [Fin.sum_univ_add (a := 1) (b := k + 2)]
      simp only [Fin.sum_univ_one]
      have hf0 : ((fnpSimODE hp prog).A 0 (Fin.castAdd (k + 2) 0)).eval env *
          v (Fin.castAdd (k + 2) 0) = -v 0 := by
        have hA00 : (fnpSimODE hp prog).A 0 0 = .const (-1) := by
          simp [fnpSimODE]
        change ((fnpSimODE hp prog).A 0 0).eval env * v 0 = -v 0
        rw [hA00]; simp [SgPoly.eval_const]
      have hrest : ∑ j : Fin (k + 2),
          ((fnpSimODE hp prog).A 0 (Fin.natAdd 1 j)).eval env * v (Fin.natAdd 1 j) =
          (if prog.getD st.pc .halt = .halt then 1 else 0) * v ⟨1, by omega⟩ := by
        rw [Fin.sum_univ_succ]
        have hf1 : ((fnpSimODE hp prog).A 0 (Fin.natAdd 1 0)).eval env *
            v (Fin.natAdd 1 0) =
            (if prog.getD st.pc .halt = .halt then 1 else 0) * v ⟨1, by omega⟩ := by
          have hj_eq : Fin.natAdd 1 (0 : Fin (k + 2)) =
              (⟨1, by omega⟩ : Fin (1 + (k + 2))) :=
            Fin.ext rfl
          have hA01 : (fnpSimODE hp prog).A 0 ⟨1, by omega⟩ =
              .sub (.const 1) (isNotHaltPoly (p := p) prog) := by
            have h1m : 1 % (1 + (k + 2)) = 1 := Nat.mod_eq_of_lt (by omega)
            simp [fnpSimODE, h1m]
          rw [hj_eq, hA01, isHaltedPoly_eval prog st v hv w x y]
        have hzeros : ∑ j : Fin (k + 1),
            ((fnpSimODE hp prog).A 0 (Fin.natAdd 1 j.succ)).eval env *
              v (Fin.natAdd 1 j.succ) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne0' : Fin.natAdd 1 j.succ ≠ (0 : Fin (1 + (k + 2))) :=
            Fin.ne_of_val_ne (by simp [Fin.natAdd])
          have hne1 : (Fin.natAdd 1 j.succ : Fin (1 + (k + 2))).val ≠ 1 := by
            simp [Fin.natAdd]
          have hA0j : (fnpSimODE hp prog).A 0 (Fin.natAdd 1 j.succ) = .const 0 := by
            simp [fnpSimODE, hne0']
          rw [hA0j]; simp [SgPoly.eval_const]
        rw [hf1, hzeros, add_zero]
      rw [hf0, hrest]
    have hv1 : v ⟨1, by omega⟩ = (st.regs 0 : ℤ) := by
      have h0 := congrFun hv (0 : Fin (k + 1)).castSucc
      rw [Function.comp_apply, rmToVec_reg] at h0
      exact h0
    dsimp only [v']
    simp only [EssentiallyLinearODEData.evalRhs_eq, EssentiallyLinearODEData.evalA_eq,
      EssentiallyLinearODEData.evalB_eq, Pi.add_apply, Matrix.mulVec, dotProduct]
    change v 0 + (∑ j, ((fnpSimODE hp prog).A 0 j).eval env * v j +
      ((fnpSimODE hp prog).B 0).eval env) = _
    rw [hB0, hsumA, hv1]
    split_ifs <;> ring
  · funext i
    have hi0 : (embFNP k i).val ≠ 0 := by simp [embFNP]
    have hne0i : embFNP k i ≠ 0 := Fin.ne_of_val_ne hi0
    have hsub : (⟨(embFNP k i).val - 1, by omega⟩ : Fin (k + 2)) = i := by
      ext; simp [embFNP]
    have hA : ∑ j : Fin (1 + (k + 2)),
        ((fnpSimODE hp prog).A (embFNP k i) j).eval env * v j =
        ∑ j : Fin (k + 2),
          ((rmSimODE k p prog).A i j).eval
              (Sum.elim (v ∘ embFNP k) (mkLinearAuxEnv Fin.elim0 x y)) *
            (v ∘ embFNP k) j := by
      rw [Fin.sum_univ_add (a := 1) (b := k + 2)]
      simp only [Fin.sum_univ_one]
      have h0zero : ((fnpSimODE hp prog).A (embFNP k i) (Fin.castAdd (k + 2) 0)).eval env *
          v (Fin.castAdd (k + 2) 0) = 0 := by
        have hA0 : (fnpSimODE hp prog).A (embFNP k i) (Fin.castAdd (k + 2) 0) = .const 0 := by
          simp [fnpSimODE, hne0i]
        rw [hA0]; simp [SgPoly.eval_const]
      rw [h0zero, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj_eq : Fin.natAdd 1 j = embFNP k j := by ext; simp [embFNP]
      have hj1 : 1 ≤ (embFNP k j).val := by simp [embFNP]
      have hsub_j : (⟨(embFNP k j).val - 1, by omega⟩ : Fin (k + 2)) = j := by
        ext; simp [embFNP]
      have hA_ij : (fnpSimODE hp prog).A (embFNP k i) (embFNP k j) =
          sgMapFinVar1 (embFNP k) ((rmSimODE k p prog).A i j) := by
        simp [fnpSimODE, hne0i, hj1, hsub, hsub_j]
      rw [hj_eq, hA_ij, sgMapFinVar1_eval]
      rfl
    have hB_base :
        ((rmSimODE k p prog).B i).eval
          (Sum.elim (rmToVec k st) (mkLinearAuxEnv Fin.elim0 x y)) =
        (sgMapFinVar1 (embFNP k) ((rmSimODE k p prog).B i)).eval env := by
      rw [← hv]
      exact (sgMapFinVar1_eval (embFNP k) v w x y _).symm
    have hpc : env (.inl (embFNP k (Fin.last (k + 1)))) = (st.pc : ℤ) := by
      change v (embFNP k (Fin.last (k + 1))) = (st.pc : ℤ)
      have h := congrFun hv (Fin.last (k + 1))
      simpa [rmToVec_eq] using h
    have hwv : env (.inr (.inl 0)) = wVal := rfl
    have hrm := congrFun hstep_base i
    rw [hv] at hA
    have hB_eq : ((fnpSimODE hp prog).B (embFNP k i)).eval env =
        ((rmSimODE k p prog).B i).eval
            (Sum.elim (rmToVec k st) (mkLinearAuxEnv Fin.elim0 x y)) +
        if i.val = p + 2 then
          (if st.pc = 1 ∨ st.pc = 4 then if wVal = 1 then (1 : ℤ) else 0 else 0)
        else 0 := by
      have hsub_val : (embFNP k i).val - 1 = i.val := by simp [embFNP]
      dsimp only [fnpSimODE]
      simp only [hi0, ↓reduceIte, hsub_val]
      have h1z : ((st.pc : ℤ) = 1) ↔ st.pc = 1 := by omega
      have h4z : ((st.pc : ℤ) = 4) ↔ st.pc = 4 := by omega
      by_cases hip : i.val = p + 2
      · have hi_mk : (⟨p + 2, by omega⟩ : Fin (k + 2)) = i := Fin.ext hip.symm
        simp only [hip, ↓reduceIte, SgPoly.eval_var, SgPoly.eval_const, SgPoly.eval_add,
          SgPoly.eval_mul, hB_base, eqIntPoly'_eval, hpc, hwv, hi_mk, h1z, h4z]
        by_cases h1 : st.pc = 1 <;> by_cases h4 : st.pc = 4 <;> by_cases hw1 : wVal = 1 <;>
          simp [h1, h4, hw1]
      · simp only [hip, ↓reduceIte, add_zero, hB_base]
    have hv_i : v (embFNP k i) = rmToVec k st i := congrFun hv i
    have hv_sum : v' (embFNP k i) = rmToVec k (rmStep prog st) i +
        if i.val = p + 2 then
          (if st.pc = 1 ∨ st.pc = 4 then if wVal = 1 then (1 : ℤ) else 0 else 0)
        else 0 := by
      dsimp only [v', Function.comp_apply]
      simp only [EssentiallyLinearODEData.evalRhs_eq, EssentiallyLinearODEData.evalA_eq,
        EssentiallyLinearODEData.evalB_eq, Pi.add_apply, Matrix.mulVec, dotProduct]
      rw [hv_i, hA, hB_eq]
      simp only [EssentiallyLinearODEData.evalRhs_eq, EssentiallyLinearODEData.evalA_eq,
        EssentiallyLinearODEData.evalB_eq, Pi.add_apply, Matrix.mulVec, dotProduct] at hrm
      linarith
    dsimp only [Function.comp_apply]
    rw [hv_sum]
    by_cases hpc14 : st.pc = 1 ∨ st.pc = 4
    · simp only [readOneStep, hpc14, ↓reduceIte]
      by_cases hip : i.val = p + 2
      · have hzero := hset st hpc14
        have hi_cast : i = (⟨p + 2, by omega⟩ : Fin (k + 1)).castSucc := by ext; simp [hip]
        rw [hi_cast]
        simp only [rmToVec_reg, Function.update_self, hzero, Nat.cast_zero, zero_add]
        by_cases hw1 : wVal = 1 <;> simp [hw1]
      · have hi_ne : ∀ (val : ℕ), rmToVec k
            ⟨(rmStep prog st).pc, Function.update (rmStep prog st).regs ⟨p + 2, by omega⟩ val⟩ i =
            rmToVec k (rmStep prog st) i := by
          intro val
          by_cases hik : i.val ≤ k
          · have hne : (⟨i.val, by omega⟩ : Fin (k + 1)) ≠ ⟨p + 2, by omega⟩ := by
              intro h; apply hip; exact congrArg Fin.val h
            simp [rmToVec_eq, hik, Function.update_of_ne hne]
          · simp [rmToVec_eq, hik]
        rw [hi_ne]
        simp only [hip, ↓reduceIte, add_zero]
    · simp [readOneStep, hpc14]

/-- Parameter-driven execution trace of register machine `prog` under parameter `w`. -/
@[expose] def rmTrace {k p : ℕ} (hp : p + 2 ≤ k) (prog : RMProgram k)
    (w : ℕ → (Fin p → ℕ) → ℤ) (y : Fin p → ℕ) : ℕ → RMState k
  | 0 => rmInit y
  | t + 1 => readOneStep hp prog (decide (w (2 ^ (t + 1) - 1) y = 1)) (rmTrace hp prog w y t)

private theorem lenZ_succ_eq' (t : ℕ) :
    (lenZ ((t + 1 : ℕ) : ℤ) - lenZ (t : ℤ) = 0 ∧ bitLen ((t + 1 : ℕ) : ℤ) = bitLen (t : ℤ)) ∨
    (lenZ ((t + 1 : ℕ) : ℤ) - lenZ (t : ℤ) = 1 ∧
      bitLen ((t + 1 : ℕ) : ℤ) = bitLen (t : ℤ) + 1) := by
  have hdiff : bitLen ((t + 1 : ℕ) : ℤ) = bitLen (t : ℤ) ∨
      bitLen ((t + 1 : ℕ) : ℤ) = bitLen (t : ℤ) + 1 := by
    by_cases ht0 : t = 0
    · subst ht0; decide
    · have hb1 : bitLen (t : ℤ) = t.size := bitLen_eq_size_of_ne_zero ht0
      have hb2 : bitLen ((t + 1 : ℕ) : ℤ) = (t + 1).size :=
        bitLen_eq_size_of_ne_zero (Nat.succ_ne_zero t)
      rw [hb1, hb2]
      have hle1 : t.size ≤ (t + 1).size := Nat.size_le_size (Nat.le_succ t)
      have hle2 : (t + 1).size ≤ t.size + 1 := by
        have h1 : (t + 1).size ≤ max t.size 1 + 1 := Nat.size_add_le_max t 1
        have htpos : 1 ≤ t.size := Nat.lt_size.mpr (by omega)
        omega
      omega
  rcases hdiff with heq | hsucc
  · left; refine ⟨?_, heq⟩; rw [lenZ_eq, lenZ_eq, heq, sub_self]
  · right; refine ⟨?_, hsucc⟩; rw [lenZ_eq, lenZ_eq, hsucc, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_left]

private theorem lenZ_jump_exact (x : ℕ)
    (h1 : lenZ ((x + 1 : ℕ) : ℤ) - lenZ (x : ℤ) = 1) :
    x = 2 ^ ((bitLen (x : ℤ) - 1) + 1) - 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact absurd h1 (by decide)
  have hbx : bitLen (x : ℤ) = x.size := bitLen_eq_size_of_ne_zero hx0
  have hbx1 : bitLen ((x + 1 : ℕ) : ℤ) = (x + 1).size :=
    bitLen_eq_size_of_ne_zero (Nat.succ_ne_zero x)
  have hsz : (x + 1).size = x.size + 1 := by
    simp only [lenZ_eq] at h1
    omega
  have hpow_le : 2 ^ x.size ≤ x + 1 := Nat.lt_size.mp (by omega)
  have hlt_pow : x < 2 ^ x.size := Nat.lt_size_self x
  have hpos : 1 ≤ x.size := Nat.lt_size.mpr (by omega)
  rw [hbx, Nat.sub_add_cancel hpos]
  omega

theorem fnpSol_eq {k p : ℕ} (hp : p + 2 ≤ k) (prog : RMProgram k)
    (hset : ∀ st : RMState k, st.pc = 1 ∨ st.pc = 4 →
      (rmStep prog st).regs ⟨p + 2, by omega⟩ = 0)
    (w : ℕ → (Fin p → ℕ) → ℤ) (x : ℕ) (y : Fin p → ℕ) :
    let g := lodeSol (fun t _ => lenZ (t : ℤ)) (fnpInit k p)
      (fun s t y' => (fnpSimODE hp prog).evalRhs s (fun _ => w t y') t y')
    (g x y ∘ embFNP k = rmToVec k (rmTrace hp prog w y (bitLen (x : ℤ) - 1))) ∧
    (2 ≤ x → g x y 0 =
      if prog.getD (rmTrace hp prog w y (bitLen (x : ℤ) - 2)).pc .halt = .halt then
        ((rmTrace hp prog w y (bitLen (x : ℤ) - 2)).regs 0 : ℤ)
      else 0) := by
  intro g
  induction x with
  | zero =>
    refine ⟨?_, fun h => by omega⟩
    funext i
    have hz : bitLen ((0 : ℕ) : ℤ) - 1 = 0 := by decide
    dsimp only [Function.comp_apply, g]
    rw [lodeSol_zero, fnpInit_emb, hz, rmTrace]
    exact congrFun (rmSimInit_eq_rmToVec (by omega) y) i
  | succ x ih =>
    rcases ih with ⟨ih1, ih0⟩
    rcases lenZ_succ_eq' x with ⟨hd, hb⟩ | ⟨hd, hb⟩
    · refine ⟨?_, ?_⟩
      · funext i
        simp only [Function.comp_apply, g, lodeSol_succ, lodeStep_eq, hd, zero_mul, add_zero, hb]
        exact congrFun ih1 i
      · intro h2
        have hx1 : x ≠ 1 := by
          rintro rfl
          exact absurd hd (by decide)
        have hx2 : 2 ≤ x := by omega
        simp only [g, lodeSol_succ, lodeStep_eq, hd, zero_mul, add_zero, hb]
        exact ih0 hx2
    · have hx_jump : x = 2 ^ ((bitLen (x : ℤ) - 1) + 1) - 1 := lenZ_jump_exact x hd
      have hpos : 1 ≤ bitLen (x : ℤ) := bitLen_pos _
      have hsub : bitLen ((x + 1 : ℕ) : ℤ) - 1 = (bitLen (x : ℤ) - 1) + 1 := by omega
      have hsub2 : bitLen ((x + 1 : ℕ) : ℤ) - 2 = bitLen (x : ℤ) - 1 := by omega
      have hstep := fnpSimODE_evalRhs_step hp prog hset
        (rmTrace hp prog w y (bitLen (x : ℤ) - 1))
        (g x y) ih1 (w x y) x y
      have hge : ∀ i, lodeSol (fun t _ => lenZ (t : ℤ)) (fnpInit k p)
          (fun s t y' => (fnpSimODE hp prog).evalRhs s (fun _ => w t y') t y')
          (x + 1) y i =
          g x y i + (fnpSimODE hp prog).evalRhs (g x y) (fun _ => w x y) x y i := by
        intro i
        simp only [g, lodeSol_succ, lodeStep_eq, hd, one_mul]
      have hg_eq : (fun i =>
          g x y i + (fnpSimODE hp prog).evalRhs (g x y) (fun _ => w x y) x y i) =
          g (x + 1) y := by
        funext i; exact (hge i).symm
      rw [hg_eq] at hstep
      refine ⟨?_, fun _ => ?_⟩
      · rw [hsub, rmTrace, ← hx_jump]
        exact hstep.2
      · rw [hsub2]
        exact hstep.1

/-! ### Factored `readProg` Reader Loop & Exit Execution Lemmas -/

/-- Control bit read by `readProg` on round `r`:
`true` iff `w (2 ^ ((7 * r + 1) + 1) - 1) y = 1`. -/
@[expose] def readCtrlBit {p : ℕ} (w : ℕ → (Fin p → ℕ) → ℤ) (y : Fin p → ℕ) (r : ℕ) : Bool :=
  decide (w (2 ^ ((7 * r + 1) + 1) - 1) y = 1)

theorem readCtrlBit_eq {p : ℕ} (w : ℕ → (Fin p → ℕ) → ℤ) (y : Fin p → ℕ) (r : ℕ) :
    readCtrlBit w y r = decide (w (2 ^ ((7 * r + 1) + 1) - 1) y = 1) := rfl

/-- Data bit read by `readProg` on round `r`: `true` iff `w (2 ^ ((7 * r + 4) + 1) - 1) y = 1`. -/
@[expose] def readDataBit {p : ℕ} (w : ℕ → (Fin p → ℕ) → ℤ) (y : Fin p → ℕ) (r : ℕ) : Bool :=
  decide (w (2 ^ ((7 * r + 4) + 1) - 1) y = 1)

theorem readDataBit_eq {p : ℕ} (w : ℕ → (Fin p → ℕ) → ℤ) (y : Fin p → ℕ) (r : ℕ) :
    readDataBit w y r = decide (w (2 ^ ((7 * r + 4) + 1) - 1) y = 1) := rfl

/-- First `r` data bits extracted from parameter `w` during `readProg`. -/
@[expose] def readPrefixBits {p : ℕ} (w : ℕ → (Fin p → ℕ) → ℤ) (y : Fin p → ℕ) :
    ℕ → List Bool
  | 0 => []
  | r + 1 => readPrefixBits w y r ++ [readDataBit w y r]

@[simp]
theorem readPrefixBits_length {p : ℕ} (w : ℕ → (Fin p → ℕ) → ℤ) (y : Fin p → ℕ) (r : ℕ) :
    (readPrefixBits w y r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [readPrefixBits, ih]

theorem readPrefixBits_getElem {p : ℕ} (w : ℕ → (Fin p → ℕ) → ℤ) (y : Fin p → ℕ)
    {r i : ℕ} (hi : i < r) :
    (readPrefixBits w y r)[i]'(by simp [hi]) = readDataBit w y i := by
  induction r with
  | zero => omega
  | succ r ih =>
    simp only [readPrefixBits]
    by_cases hir : i < r
    · rw [List.getElem_append_left (by simp [hir])]
      exact ih hir
    · have hieq : i = r := by omega
      subst hieq
      simp

private theorem fullProg_getD_lt9 {k p : ℕ} (hp : p + 2 ≤ k) (progTail : RMProgram k)
    {pc : ℕ} (hpc : pc < 9) :
    (readProg k p hp ++ progTail.map (RMInstr.shift 9)).getD pc .halt =
      (readProg k p hp).getD pc .halt := by
  have hlt : pc < (readProg k p hp).length := by simp [readProg, hpc]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

private theorem readProg_step_pc0 {k p : ℕ} (hp : p + 2 ≤ k) (progTail : RMProgram k)
    (b : Bool) (regs : Fin (k + 1) → ℕ) :
    readOneStep hp (readProg k p hp ++ progTail.map (RMInstr.shift 9)) b ⟨0, regs⟩ =
      ⟨1, Function.update regs ⟨p + 1, by omega⟩ 1⟩ := by
  have hget := fullProg_getD_lt9 hp progTail (pc := 0) (by decide)
  have h0 : (readProg k p hp).getD 0 .halt = .setOne ⟨p + 1, by omega⟩ := rfl
  dsimp only [readOneStep]; rw [rmStep_eq]
  rw [hget, h0]
  simp

private theorem readProg_step_pc1 {k p : ℕ} (hp : p + 2 ≤ k) (progTail : RMProgram k)
    (b : Bool) (regs : Fin (k + 1) → ℕ) :
    readOneStep hp (readProg k p hp ++ progTail.map (RMInstr.shift 9)) b ⟨1, regs⟩ =
      ⟨2, Function.update regs ⟨p + 2, by omega⟩ (if b then 1 else 0)⟩ := by
  have hget := fullProg_getD_lt9 hp progTail (pc := 1) (by decide)
  have h1 : (readProg k p hp).getD 1 .halt = .setZero ⟨p + 2, by omega⟩ := rfl
  dsimp only [readOneStep]; rw [rmStep_eq]
  rw [hget, h1]
  simp [Function.update_idem]

private theorem readProg_step_pc2 {k p : ℕ} (hp : p + 2 ≤ k) (progTail : RMProgram k)
    (b : Bool) (regs : Fin (k + 1) → ℕ) :
    readOneStep hp (readProg k p hp ++ progTail.map (RMInstr.shift 9)) b ⟨2, regs⟩ =
      ⟨if regs ⟨p + 2, by omega⟩ = 0 then 8 else 3, regs⟩ := by
  have hget := fullProg_getD_lt9 hp progTail (pc := 2) (by decide)
  have h2 : (readProg k p hp).getD 2 .halt = .jz ⟨p + 2, by omega⟩ 8 := rfl
  dsimp only [readOneStep]; rw [rmStep_eq]
  rw [hget, h2]
  simp

private theorem readProg_step_pc3 {k p : ℕ} (hp : p + 2 ≤ k) (progTail : RMProgram k)
    (b : Bool) (regs : Fin (k + 1) → ℕ) :
    readOneStep hp (readProg k p hp ++ progTail.map (RMInstr.shift 9)) b ⟨3, regs⟩ =
      ⟨4, Function.update regs ⟨p + 1, by omega⟩ (2 * regs ⟨p + 1, by omega⟩)⟩ := by
  have hget := fullProg_getD_lt9 hp progTail (pc := 3) (by decide)
  have h3 : (readProg k p hp).getD 3 .halt =
      .addReg ⟨p + 1, by omega⟩ ⟨p + 1, by omega⟩ := rfl
  dsimp only [readOneStep]; rw [rmStep_eq]
  rw [hget, h3]
  simp [two_mul]

private theorem readProg_step_pc4 {k p : ℕ} (hp : p + 2 ≤ k) (progTail : RMProgram k)
    (b : Bool) (regs : Fin (k + 1) → ℕ) :
    readOneStep hp (readProg k p hp ++ progTail.map (RMInstr.shift 9)) b ⟨4, regs⟩ =
      ⟨5, Function.update regs ⟨p + 2, by omega⟩ (if b then 1 else 0)⟩ := by
  have hget := fullProg_getD_lt9 hp progTail (pc := 4) (by decide)
  have h4 : (readProg k p hp).getD 4 .halt = .setZero ⟨p + 2, by omega⟩ := rfl
  dsimp only [readOneStep]; rw [rmStep_eq]
  rw [hget, h4]
  simp [Function.update_idem]

private theorem readProg_step_pc5 {k p : ℕ} (hp : p + 2 ≤ k) (progTail : RMProgram k)
    (b : Bool) (regs : Fin (k + 1) → ℕ) :
    readOneStep hp (readProg k p hp ++ progTail.map (RMInstr.shift 9)) b ⟨5, regs⟩ =
      ⟨6, Function.update regs ⟨p + 1, by omega⟩
        (regs ⟨p + 1, by omega⟩ + regs ⟨p + 2, by omega⟩)⟩ := by
  have hget := fullProg_getD_lt9 hp progTail (pc := 5) (by decide)
  have h5 : (readProg k p hp).getD 5 .halt =
      .addReg ⟨p + 1, by omega⟩ ⟨p + 2, by omega⟩ := rfl
  dsimp only [readOneStep]; rw [rmStep_eq]
  rw [hget, h5]
  simp

private theorem readProg_step_pc6 {k p : ℕ} (hp : p + 2 ≤ k) (progTail : RMProgram k)
    (b : Bool) (regs : Fin (k + 1) → ℕ) :
    readOneStep hp (readProg k p hp ++ progTail.map (RMInstr.shift 9)) b ⟨6, regs⟩ =
      ⟨7, Function.update regs ⟨p + 2, by omega⟩ 0⟩ := by
  have hget := fullProg_getD_lt9 hp progTail (pc := 6) (by decide)
  have h6 : (readProg k p hp).getD 6 .halt = .setZero ⟨p + 2, by omega⟩ := rfl
  dsimp only [readOneStep]; rw [rmStep_eq]
  rw [hget, h6]
  simp

private theorem readProg_step_pc7 {k p : ℕ} (hp : p + 2 ≤ k) (progTail : RMProgram k)
    (b : Bool) (regs : Fin (k + 1) → ℕ) :
    readOneStep hp (readProg k p hp ++ progTail.map (RMInstr.shift 9)) b ⟨7, regs⟩ =
      ⟨if regs ⟨p + 2, by omega⟩ = 0 then 1 else 8, regs⟩ := by
  have hget := fullProg_getD_lt9 hp progTail (pc := 7) (by decide)
  have h7 : (readProg k p hp).getD 7 .halt = .jz ⟨p + 2, by omega⟩ 1 := rfl
  dsimp only [readOneStep]; rw [rmStep_eq]
  rw [hget, h7]
  simp

private theorem readProg_step_pc8 {k p : ℕ} (hp : p + 2 ≤ k) (progTail : RMProgram k)
    (b : Bool) (regs : Fin (k + 1) → ℕ) :
    readOneStep hp (readProg k p hp ++ progTail.map (RMInstr.shift 9)) b ⟨8, regs⟩ =
      ⟨9, Function.update regs ⟨p + 2, by omega⟩ 0⟩ := by
  have hget := fullProg_getD_lt9 hp progTail (pc := 8) (by decide)
  have h8 : (readProg k p hp).getD 8 .halt = .setZero ⟨p + 2, by omega⟩ := rfl
  dsimp only [readOneStep]; rw [rmStep_eq]
  rw [hget, h8]
  simp

private theorem readProg_loop_step {k p : ℕ} (hp : p + 2 ≤ k) (progTail : RMProgram k)
    (w : ℕ → (Fin p → ℕ) → ℤ) (y : Fin p → ℕ) (r acc : ℕ)
    (hstart : rmTrace hp (readProg k p hp ++ progTail.map (RMInstr.shift 9)) w y (7 * r + 1) =
      ⟨1, Function.update (rmInit (k := k) y).regs ⟨p + 1, by omega⟩ acc⟩)
    (hctrl : readCtrlBit w y r = true) :
    (∀ d < 7,
      (rmTrace hp (readProg k p hp ++ progTail.map (RMInstr.shift 9)) w y
        (7 * r + 1 + d)).pc < 9) ∧
    rmTrace hp (readProg k p hp ++ progTail.map (RMInstr.shift 9)) w y (7 * (r + 1) + 1) =
      ⟨1, Function.update (rmInit (k := k) y).regs ⟨p + 1, by omega⟩
        (2 * acc + (readDataBit w y r).toNat)⟩ := by
  let fullProg := readProg k p hp ++ progTail.map (RMInstr.shift 9)
  let rS : Fin (k + 1) := ⟨p + 1, by omega⟩
  let rOne : Fin (k + 1) := ⟨p + 2, by omega⟩
  have hSOne : rS ≠ rOne := Fin.ne_of_val_ne (by simp [rS, rOne])
  let regs₁ := Function.update (rmInit (k := k) y).regs rS acc
  have hrOne_0 : regs₁ rOne = 0 := by
    dsimp only [regs₁]
    rw [Function.update_of_ne hSOne.symm]
    exact rmInit_regs_zero y rOne (Or.inr (by simp [rOne]))
  let b := readDataBit w y r
  have hw1 : decide (w (2 ^ ((7 * r + 1) + 1) - 1) y = 1) = true := hctrl
  have h12 : rmTrace hp fullProg w y (7 * r + 2) = ⟨2, Function.update regs₁ rOne 1⟩ := by
    rw [show 7 * r + 2 = (7 * r + 1) + 1 by omega, rmTrace, hstart, hw1, readProg_step_pc1]
    rfl
  have h23 : rmTrace hp fullProg w y (7 * r + 3) = ⟨3, Function.update regs₁ rOne 1⟩ := by
    rw [show 7 * r + 3 = (7 * r + 2) + 1 by omega, rmTrace, h12, readProg_step_pc2]
    simp [rOne]
  have h34 : rmTrace hp fullProg w y (7 * r + 4) =
      ⟨4, Function.update (Function.update regs₁ rOne 1) rS (2 * acc)⟩ := by
    rw [show 7 * r + 4 = (7 * r + 3) + 1 by omega, rmTrace, h23, readProg_step_pc3]
    refine RMState.ext rfl (funext fun i => ?_)
    dsimp only
    by_cases his : i = rS
    · subst his
      rw [Function.update_self, Function.update_self, Function.update_of_ne hSOne]
      simp [regs₁]
    · simp [Function.update_of_ne his, rS]
  have h45 : rmTrace hp fullProg w y (7 * r + 5) =
      ⟨5, Function.update (Function.update regs₁ rS (2 * acc)) rOne b.toNat⟩ := by
    rw [show 7 * r + 5 = (7 * r + 4) + 1 by omega, rmTrace, h34]
    change readOneStep hp fullProg b
      ⟨4, Function.update (Function.update regs₁ rOne 1) rS (2 * acc)⟩ = _
    rw [readProg_step_pc4]
    refine RMState.ext rfl (funext fun i => ?_)
    dsimp only
    by_cases hiOne : i = rOne
    · subst hiOne
      simp only [Function.update_self, rOne]
      cases b <;> rfl
    · by_cases his : i = rS
      · subst his
        simp [rS, rOne, hSOne]
      · simp [rS, rOne, hiOne, his]
  have h56 : rmTrace hp fullProg w y (7 * r + 6) =
      ⟨6, Function.update (Function.update regs₁ rS (2 * acc + b.toNat)) rOne b.toNat⟩ := by
    rw [show 7 * r + 6 = (7 * r + 5) + 1 by omega, rmTrace, h45, readProg_step_pc5]
    refine RMState.ext rfl (funext fun i => ?_)
    dsimp only
    by_cases his : i = rS
    · subst his
      simp [rS, rOne, hSOne, regs₁]
    · by_cases hiOne : i = rOne
      · subst hiOne; simp [rS, rOne]
      · simp [rS, rOne, his, hiOne]
  have h67 : rmTrace hp fullProg w y (7 * r + 7) =
      ⟨7, Function.update regs₁ rS (2 * acc + b.toNat)⟩ := by
    rw [show 7 * r + 7 = (7 * r + 6) + 1 by omega, rmTrace, h56, readProg_step_pc6]
    refine RMState.ext rfl (funext fun i => ?_)
    dsimp only
    by_cases hiOne : i = rOne
    · subst hiOne
      simp [rS, rOne, hrOne_0]
    · simp [Function.update_apply, rS, rOne, hiOne]
  have h71 : rmTrace hp fullProg w y (7 * (r + 1) + 1) =
      ⟨1, Function.update (rmInit (k := k) y).regs rS (2 * acc + b.toNat)⟩ := by
    rw [show 7 * (r + 1) + 1 = (7 * r + 7) + 1 by omega, rmTrace, h67, readProg_step_pc7]
    have hzero_one : Function.update regs₁ rS (2 * acc + b.toNat) rOne = 0 := by
      rw [Function.update_of_ne hSOne.symm, hrOne_0]
    simp only [rOne, hzero_one, ↓reduceIte]
    refine RMState.ext rfl (funext fun i => ?_)
    dsimp only
    by_cases his : i = rS
    · subst his; simp [regs₁]
    · simp [his, regs₁]
  refine ⟨fun d hd => ?_, h71⟩
  interval_cases d
  · rw [add_zero, hstart]; simp
  · rw [show 7 * r + 1 + 1 = 7 * r + 2 by omega, h12]; simp
  · rw [show 7 * r + 1 + 2 = 7 * r + 3 by omega, h23]; simp
  · rw [show 7 * r + 1 + 3 = 7 * r + 4 by omega, h34]; simp
  · rw [show 7 * r + 1 + 4 = 7 * r + 5 by omega, h45]; simp
  · rw [show 7 * r + 1 + 5 = 7 * r + 6 by omega, h56]; simp
  · rw [show 7 * r + 1 + 6 = 7 * r + 7 by omega, h67]; simp

theorem rmTrace_readProg_loop {k p : ℕ} (hp : p + 2 ≤ k) (progTail : RMProgram k)
    (w : ℕ → (Fin p → ℕ) → ℤ) (y : Fin p → ℕ) (r : ℕ)
    (hctrl : ∀ i < r, readCtrlBit w y i = true) :
    (∀ t ≤ 7 * r + 1,
      (rmTrace hp (readProg k p hp ++ progTail.map (RMInstr.shift 9)) w y t).pc < 9) ∧
    rmTrace hp (readProg k p hp ++ progTail.map (RMInstr.shift 9)) w y (7 * r + 1) =
      ⟨1, Function.update (rmInit (k := k) y).regs ⟨p + 1, by omega⟩
        (natOfBits1 (readPrefixBits w y r))⟩ := by
  let fullProg := readProg k p hp ++ progTail.map (RMInstr.shift 9)
  let rS : Fin (k + 1) := ⟨p + 1, by omega⟩
  induction r with
  | zero =>
    have h0 : rmTrace hp fullProg w y 0 = rmInit (k := k) y := rfl
    have h1 : rmTrace hp fullProg w y 1 = ⟨1, Function.update (rmInit (k := k) y).regs rS 1⟩ := by
      rw [rmTrace, h0]
      exact readProg_step_pc0 hp progTail _ _
    refine ⟨fun t ht => ?_, by simpa [readPrefixBits, natOfBits1] using h1⟩
    interval_cases t
    · rw [h0]; simp [rmInit_pc]
    · rw [h1]; simp
  | succ r ih =>
    obtain ⟨ih_pc, ih_st⟩ := ih (fun i hi => hctrl i (by omega))
    obtain ⟨hstep_pc, hstep_st⟩ := readProg_loop_step hp progTail w y r
      (natOfBits1 (readPrefixBits w y r)) ih_st (hctrl r (by omega))
    refine ⟨fun t ht => ?_, ?_⟩
    · by_cases ht1 : t ≤ 7 * r + 1
      · exact ih_pc t ht1
      · have hd : t - (7 * r + 1) < 7 ∨ t = 7 * (r + 1) + 1 := by omega
        rcases hd with hd | rfl
        · simpa [show 7 * r + 1 + (t - (7 * r + 1)) = t by omega] using
            hstep_pc (t - (7 * r + 1)) hd
        · simp [hstep_st]
    · simpa [readPrefixBits, natOfBits1_append_singleton] using hstep_st

theorem rmTrace_readProg_exit {k p : ℕ} (hp : p + 2 ≤ k) (progTail : RMProgram k)
    (w : ℕ → (Fin p → ℕ) → ℤ) (y : Fin p → ℕ) (r : ℕ)
    (hctrl : ∀ i < r, readCtrlBit w y i = true)
    (hstop : readCtrlBit w y r = false) :
    let fullProg := readProg k p hp ++ progTail.map (RMInstr.shift 9)
    let s := readPrefixBits w y r
    (∀ t < 7 * r + 4, (rmTrace hp fullProg w y t).pc < 9) ∧
    (∀ m ≥ 7 * r + 4,
      rmTrace hp fullProg w y m =
        ⟨(rmRun progTail (rmInit (Fin.snoc y (natOfBits1 s))) (m - (7 * r + 4))).pc + 9,
          (rmRun progTail (rmInit (Fin.snoc y (natOfBits1 s))) (m - (7 * r + 4))).regs⟩) := by
  intro fullProg s
  obtain ⟨hpc_loop, hst_loop⟩ := rmTrace_readProg_loop hp progTail w y r hctrl
  let rS : Fin (k + 1) := ⟨p + 1, by omega⟩
  let rOne : Fin (k + 1) := ⟨p + 2, by omega⟩
  have h0S : (0 : Fin (k + 1)) ≠ rS := Fin.ne_of_val_ne (by simp [rS])
  have h0One : (0 : Fin (k + 1)) ≠ rOne := Fin.ne_of_val_ne (by simp [rOne])
  have hSOne : rS ≠ rOne := Fin.ne_of_val_ne (by simp [rS, rOne])
  let regs₁ := Function.update (rmInit (k := k) y).regs rS (natOfBits1 s)
  have h1_2 : rmTrace hp fullProg w y (7 * r + 2) = ⟨2, Function.update regs₁ rOne 0⟩ := by
    rw [show 7 * r + 2 = (7 * r + 1) + 1 by omega, rmTrace, hst_loop]
    change readOneStep hp fullProg (readCtrlBit w y r) ⟨1, regs₁⟩ = _
    rw [hstop, readProg_step_pc1]
    rfl
  have h2_8 : rmTrace hp fullProg w y (7 * r + 3) = ⟨8, Function.update regs₁ rOne 0⟩ := by
    rw [show 7 * r + 3 = (7 * r + 2) + 1 by omega, rmTrace, h1_2, readProg_step_pc2]
    simp [rOne]
  have h8_9 : rmTrace hp fullProg w y (7 * r + 4) =
      ⟨9, (rmInit (k := k) (Fin.snoc y (natOfBits1 s))).regs⟩ := by
    rw [show 7 * r + 4 = (7 * r + 3) + 1 by omega, rmTrace, h2_8, readProg_step_pc8,
      Function.update_idem]
    refine RMState.ext rfl (funext fun i => ?_)
    dsimp only [regs₁]
    by_cases hi0 : i.val = 0
    · have hi : i = 0 := Fin.ext hi0
      subst hi
      rw [Function.update_of_ne h0One, Function.update_of_ne h0S]
      simp [rmInit_regs_eq]
    · by_cases hip : i.val ≤ p
      · have hne1 : i ≠ rOne := Fin.ne_of_val_ne (by simp [rOne]; omega)
        have hneS : i ≠ rS := Fin.ne_of_val_ne (by simp [rS]; omega)
        rw [Function.update_of_ne hne1, Function.update_of_ne hneS]
        have h1p' : 1 ≤ i.val ∧ i.val ≤ p := ⟨by omega, hip⟩
        have h1p : 1 ≤ i.val ∧ i.val ≤ p + 1 := ⟨by omega, by omega⟩
        simp only [rmInit_regs_eq, h1p', h1p, and_self, ↓reduceDIte]
        have hj : i.val - 1 < p := by omega
        exact (Fin.snoc_castSucc (α := fun _ => ℕ) (natOfBits1 s) y ⟨i.val - 1, hj⟩).symm
      · by_cases his : i = rS
        · subst his
          rw [Function.update_of_ne hSOne, Function.update_self]
          have hcond : 1 ≤ rS.val ∧ rS.val ≤ p + 1 := by simp [rS]
          simp only [rmInit_regs_eq, hcond, and_self, ↓reduceDIte]
          have hl : (⟨rS.val - 1, by simp [rS]⟩ : Fin (p + 1)) = Fin.last p := by
            ext; simp [rS]
          rw [hl, Fin.snoc_last]
        · by_cases hiOne : i = rOne
          · subst hiOne
            rw [Function.update_self]
            have hnot : ¬ (1 ≤ rOne.val ∧ rOne.val ≤ p + 1) := by simp [rOne]
            simp [rmInit_regs_eq, hnot]
          · have hi_neS : i.val ≠ p + 1 := fun h => his (Fin.ext h)
            have hi_ne1 : i.val ≠ p + 2 := fun h => hiOne (Fin.ext h)
            rw [Function.update_of_ne hiOne, Function.update_of_ne his,
              rmInit_regs_zero y i (Or.inr (by omega))]
            have hnot : ¬ (1 ≤ i.val ∧ i.val ≤ p + 1) := by omega
            simp [rmInit_regs_eq, hnot]
  refine ⟨fun t ht => ?_, fun m hm => ?_⟩
  · by_cases ht1 : t ≤ 7 * r + 1
    · exact hpc_loop t ht1
    · have hcases : t = 7 * r + 2 ∨ t = 7 * r + 3 := by omega
      rcases hcases with rfl | rfl
      · simp [h1_2]
      · simp [h2_8]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simpa using h8_9
    | succ d ih =>
      have ih' := ih (by omega)
      rw [← add_assoc, rmTrace, ih']
      have hge9 : 9 ≤ (rmRun progTail (rmInit (Fin.snoc y (natOfBits1 s)))
          (7 * r + 4 + d - (7 * r + 4))).pc + 9 := by omega
      rw [readOneStep_ge9 hp fullProg _ _ hge9]
      have hsub : 7 * r + 4 + d + 1 - (7 * r + 4) =
          (7 * r + 4 + d - (7 * r + 4)) + 1 := by omega
      rw [hsub, rmRun_succ]
      have hlen : (readProg k p hp).length = 9 := rfl
      simpa only [hlen] using rmStep_append_shift (readProg k p hp) progTail
        (rmRun progTail (rmInit (Fin.snoc y (natOfBits1 s)))
          (7 * r + 4 + d - (7 * r + 4)))

/-- Bounded parameter encoding a witness bitstring `s` at jump times `2 ^ (j + 1) - 1`
for `readProg` (`j % 7 = 1` control bit, `j % 7 = 4` data bit). -/
@[expose] def witnessParam {p : ℕ} (s : List Bool) (t : ℕ) (_ : Fin p → ℕ) : ℤ :=
  let j := bitLen (t : ℤ) - 1
  if 1 ≤ j ∧ j ≤ 7 * s.length then
    if j % 7 = 1 then 1
    else if j % 7 = 4 then if s.getD (j / 7) false then 1 else 0
    else 0
  else 0

theorem witnessParam_eq {p : ℕ} (s : List Bool) (t : ℕ) (y : Fin p → ℕ) :
    witnessParam s t y =
      let j := bitLen (t : ℤ) - 1
      if 1 ≤ j ∧ j ≤ 7 * s.length then
        if j % 7 = 1 then 1
        else if j % 7 = 4 then if s.getD (j / 7) false then 1 else 0
        else 0
      else 0 := rfl

private theorem witnessParam_at_step {p : ℕ} (s : List Bool) (j : ℕ) (y : Fin p → ℕ) :
    witnessParam s (2 ^ (j + 1) - 1) y =
      if 1 ≤ j ∧ j ≤ 7 * s.length then
        if j % 7 = 1 then 1
        else if j % 7 = 4 then if s.getD (j / 7) false then 1 else 0
        else 0
      else 0 := by
  have hge2 : 2 ≤ 2 ^ (j + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : 1 ≤ 2 ^ (j + 1) - 1 := by omega
  have hb_le : bitLen ((2 ^ (j + 1) - 1 : ℕ) : ℤ) ≤ j + 1 := by
    rw [bitLen_eq_size_of_ne_zero (by omega)]
    exact Nat.size_le.mpr (by omega)
  have hb_ge : j + 1 ≤ bitLen ((2 ^ (j + 1) - 1 : ℕ) : ℤ) := by
    rw [bitLen_eq_size_of_ne_zero (by omega)]
    apply Nat.lt_size.mpr
    have hp : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ]; ring
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    omega
  have hb : bitLen ((2 ^ (j + 1) - 1 : ℕ) : ℤ) - 1 = j := by omega
  dsimp only [witnessParam]
  rw [hb]

theorem rmTrace_witnessParam_run {k p : ℕ} (hp : p + 2 ≤ k) (progTail : RMProgram k)
    (s : List Bool) (y : Fin p → ℕ) (m : ℕ) (hm : 7 * s.length + 4 ≤ m) :
    let fullProg := readProg k p hp ++ progTail.map (RMInstr.shift 9)
    rmTrace hp fullProg (witnessParam s) y m =
      ⟨(rmRun progTail (rmInit (Fin.snoc y (natOfBits1 s))) (m - (7 * s.length + 4))).pc + 9,
        (rmRun progTail (rmInit (Fin.snoc y (natOfBits1 s))) (m - (7 * s.length + 4))).regs⟩ := by
  have hctrl : ∀ i < s.length, readCtrlBit (witnessParam s) y i = true := by
    intro i hi
    simp only [readCtrlBit, witnessParam_at_step]
    have h1j : 1 ≤ 7 * i + 1 := by omega
    have hle : 7 * i + 1 ≤ 7 * s.length := by omega
    have hmod : (7 * i + 1) % 7 = 1 := by omega
    simp [h1j, hle, hmod]
  have hstop : readCtrlBit (witnessParam s) y s.length = false := by
    simp only [readCtrlBit, witnessParam_at_step]
    have hgt : ¬ (7 * s.length + 1 ≤ 7 * s.length) := by omega
    simp [hgt]
  have hpref : readPrefixBits (witnessParam s) y s.length = s := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    rw [readPrefixBits_getElem _ _ hi2]
    simp only [readDataBit, witnessParam_at_step]
    have hi : i < s.length := hi2
    have h1j : 1 ≤ 7 * i + 4 := by omega
    have hle : 7 * i + 4 ≤ 7 * s.length := by omega
    have hmod4 : (7 * i + 4) % 7 = 4 := by omega
    have hdiv : (7 * i + 4) / 7 = i := by omega
    simp [h1j, hle, hmod4, hdiv, List.getD_eq_getElem?_getD, hi]
  have hexit := (rmTrace_readProg_exit hp progTail (witnessParam s) y s.length hctrl hstop).2 m hm
  simpa [hpref] using hexit

/-- Extract the witness bitstring encoded by control/data entries `L[7r+1], L[7r+4]` up to the
first non-`1` control entry. -/
@[expose] def extractBitsFromTrace (L : List ℤ) : List Bool :=
  ((List.range L.length).foldl
    (fun (st : Bool × List Bool) r =>
      if st.1 then
        if L.getD (7 * r + 1) 0 = 1 then
          (true, st.2 ++ [decide (L.getD (7 * r + 4) 0 = 1)])
        else (false, st.2)
      else st)
    (true, [])).2

theorem extractBitsFromTrace_eq_of_prefix (L : List ℤ) (s : List Bool)
    (h1 : ∀ r < s.length, L.getD (7 * r + 1) 0 = 1)
    (h4 : ∀ (r : ℕ) (hr : r < s.length), decide (L.getD (7 * r + 4) 0 = 1) = s[r])
    (hstop : L.getD (7 * s.length + 1) 0 ≠ 1) (hlen : s.length ≤ L.length) :
    extractBitsFromTrace L = s := by
  let step : Bool × List Bool → ℕ → Bool × List Bool := fun st r =>
    if st.1 then
      if L.getD (7 * r + 1) 0 = 1 then
        (true, st.2 ++ [decide (L.getD (7 * r + 4) 0 = 1)])
      else (false, st.2)
    else st
  have hprefix : ∀ n ≤ s.length,
      (List.range n).foldl step (true, []) = (true, s.take n) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (Nat.le_of_succ_le hn)]
      have hlt : n < s.length := hn
      simp only [step, ite_true, h1 n hlt, h4 n hlt]
      congr 1
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
  have hAtS := hprefix s.length le_rfl
  rw [List.take_length] at hAtS
  rcases eq_or_lt_of_le hlen with heq | hlt
  · dsimp only [extractBitsFromTrace]
    rw [← heq]
    exact congrArg Prod.snd hAtS
  · have hfalse : ∀ m,
        ((List.range (s.length + 1 + m)).foldl step (true, [])).1 = false ∧
        ((List.range (s.length + 1 + m)).foldl step (true, [])).2 = s := by
      intro m
      induction m with
      | zero =>
        rw [add_zero, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hAtS]
        dsimp only [step]
        simp only [ite_true]
        rw [ite_eq_right_iff.mpr fun h => absurd h hstop]
        exact ⟨rfl, rfl⟩
      | succ m ih =>
        rw [← add_assoc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have heq_m : (List.range (s.length + 1 + m)).foldl step (true, []) = (false, s) :=
          Prod.ext ih.1 ih.2
        rw [heq_m]
        simp [step]
    have hsplit : L.length = s.length + 1 + (L.length - (s.length + 1)) := by omega
    dsimp only [extractBitsFromTrace]
    rw [hsplit]
    exact (hfalse (L.length - (s.length + 1))).2

theorem extractBitsFromTrace_computableInPolyTime :
    ComputableInPolyTime extractBitsFromTrace (encList encIntBin) encBits := by
  let step : List ℤ → Bool × List Bool → ℕ → Bool × List Bool := fun L st r =>
    if st.1 then
      if L.getD (7 * r + 1) 0 = 1 then
        (true, st.2 ++ [decide (L.getD (7 * r + 4) 0 = 1)])
      else (false, st.2)
    else st
  let encS := encPair (encList encIntBin) (encPair encBool encBits)
  let encA := encPair encS encUnary
  have hL : ComputableInPolyTime (fun q : (List ℤ × (Bool × List Bool)) × ℕ => q.1.1)
      encA (encList encIntBin) := (fst _ _).comp (fst _ _)
  have hr : ComputableInPolyTime (fun q : (List ℤ × (Bool × List Bool)) × ℕ => q.2)
      encA encUnary := snd _ _
  have hst1 : ComputableInPolyTime (fun q : (List ℤ × (Bool × List Bool)) × ℕ => q.1.2.1)
      encA encBool := (fst encBool encBits).comp ((snd _ _).comp (fst _ _))
  have hst2 : ComputableInPolyTime (fun q : (List ℤ × (Bool × List Bool)) × ℕ => q.1.2.2)
      encA encBits := (snd encBool encBits).comp ((snd _ _).comp (fst _ _))
  have hidx1 : ComputableInPolyTime (fun q : (List ℤ × (Bool × List Bool)) × ℕ => 7 * q.2 + 1)
      encA encUnary := unary_add' (unary_mul' (const 7) hr) (const 1)
  have hidx4 : ComputableInPolyTime (fun q : (List ℤ × (Bool × List Bool)) × ℕ => 7 * q.2 + 4)
      encA encUnary := unary_add' (unary_mul' (const 7) hr) (const 4)
  have hv1 : ComputableInPolyTime
      (fun q : (List ℤ × (Bool × List Bool)) × ℕ => decide (q.1.1.getD (7 * q.2 + 1) 0 = 1))
      encA encBool :=
    (listGetDWithInput hL hidx1 0).decide_eq' (const (1 : ℤ))
  have hv4 : ComputableInPolyTime
      (fun q : (List ℤ × (Bool × List Bool)) × ℕ => decide (q.1.1.getD (7 * q.2 + 4) 0 = 1))
      encA encBool :=
    (listGetDWithInput hL hidx4 0).decide_eq' (const (1 : ℤ))
  have hnext : ComputableInPolyTime
      (fun q : (List ℤ × (Bool × List Bool)) × ℕ => step q.1.1 q.1.2 q.2)
      encA (encPair encBool encBits) :=
    (hst1.ite'
      (hv1.ite'
        ((const true).prod (bitsAppend hst2 (bitsCons hv4 (const []))))
        ((const false).prod hst2))
      (hst1.prod hst2)).of_enc_eq fun q => by
        dsimp only [step]
        by_cases h1 : q.1.2.1 = true <;> simp [h1]
  have hrange : ComputableInPolyTime (fun L : List ℤ => List.range L.length)
      (encList encIntBin) (encList encUnary) :=
    range.comp (length_list encIntBin)
  have hfold := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encPair encBool encBits) (par := id) (list := fun L => List.range L.length)
    (step := step) id' hrange (const (true, [])) hnext
    (growth := fun _ => 2) (PolyBounded.const 2) (fun L st r _ => by
      dsimp only [step]
      have hlen : ∀ (b : Bool) (l : List Bool),
          (encPair encBool encBits (b, l)).length = l.length + 3 := by
        intro b l
        rw [length_encPair, encBool_apply, encBits_apply]
        simp
        omega
      rw [hlen st.1 st.2]
      split_ifs <;> rw [hlen] <;> simp)
  exact hfold.snd'

end Papers.lipics_mfcs_2019_23
