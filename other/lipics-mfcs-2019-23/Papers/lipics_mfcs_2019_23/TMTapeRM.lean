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

public import Papers.lipics_mfcs_2019_23.RegisterMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits

import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Simulation of Multi-Tape Turing Machines by Register Machines

This module compiles any deterministic binary multi-tape Turing machine running in polynomial
time on `encPi encNat` into a register machine computing the same function in polynomial time,
establishing `rmComputableInPolyTime_of_computableInPolyTime` for Theorem 38 of Bournez–Durand
(MFCS 2019).
-/

public section

namespace Papers.lipics_mfcs_2019_23

open Turing Turing.MultiTapeTM

section TMSimInternal

/-! ### Register Layout & Scratch Wrappers -/

/-- Total scratch-augmented register index bound (`regDim p k + 1` registers). -/
@[expose] def regDim (p k : ℕ) : ℕ := p + 18 + 3 * k

/-- Output register index `0`. -/
@[expose] def rOut {p k : ℕ} : Fin (regDim p k + 1) := ⟨0, by simp [regDim]⟩
/-- Input register index `1 + j`. -/
@[expose] def rIn {p k : ℕ} (j : Fin p) : Fin (regDim p k + 1) :=
  ⟨1 + j.val, by simp [regDim]; omega⟩
/-- Constant-zero scratch/reference register. -/
@[expose] def rZero {p k : ℕ} : Fin (regDim p k + 1) := ⟨p + 1, by simp [regDim]; omega⟩
/-- Constant-one reference register. -/
@[expose] def rOne {p k : ℕ} : Fin (regDim p k + 1) := ⟨p + 2, by simp [regDim]; omega⟩
/-- Register holding current TM control state (`0` = halted, `q + 1` = live state `q`). -/
@[expose] def rState {p k : ℕ} : Fin (regDim p k + 1) := ⟨p + 3, by simp [regDim]; omega⟩
/-- Register holding `2 ^ output.length`. -/
@[expose] def rOutPow {p k : ℕ} : Fin (regDim p k + 1) := ⟨p + 4, by simp [regDim]; omega⟩
/-- Base-4 input left half-tape stack register. -/
@[expose] def rInLeft {p k : ℕ} : Fin (regDim p k + 1) := ⟨p + 5, by simp [regDim]; omega⟩
/-- Input head symbol register. -/
@[expose] def rInHead {p k : ℕ} : Fin (regDim p k + 1) := ⟨p + 6, by simp [regDim]; omega⟩
/-- Base-4 input right half-tape stack register. -/
@[expose] def rInRight {p k : ℕ} : Fin (regDim p k + 1) := ⟨p + 7, by simp [regDim]; omega⟩
/-- Scratch quotient register for division. -/
@[expose] def rQuo {p k : ℕ} : Fin (regDim p k + 1) := ⟨p + 8, by simp [regDim]; omega⟩
/-- Scratch remainder register for division. -/
@[expose] def rRem {p k : ℕ} : Fin (regDim p k + 1) := ⟨p + 9, by simp [regDim]; omega⟩
/-- Scratch power-of-two register for division. -/
@[expose] def rPow {p k : ℕ} : Fin (regDim p k + 1) := ⟨p + 10, by simp [regDim]; omega⟩
/-- Scratch half-power register for division. -/
@[expose] def rHalf {p k : ℕ} : Fin (regDim p k + 1) := ⟨p + 11, by simp [regDim]; omega⟩
/-- Scratch comparison register. -/
@[expose] def rCmp {p k : ℕ} : Fin (regDim p k + 1) := ⟨p + 12, by simp [regDim]; omega⟩
/-- Scratch temporary register. -/
@[expose] def rTmp {p k : ℕ} : Fin (regDim p k + 1) := ⟨p + 13, by simp [regDim]; omega⟩
/-- Scratch intermediate quotient register for `bDivMod4`. -/
@[expose] def rQ1 {p k : ℕ} : Fin (regDim p k + 1) := ⟨p + 14, by simp [regDim]; omega⟩
/-- Scratch intermediate remainder register for `bDivMod4`. -/
@[expose] def rR1 {p k : ℕ} : Fin (regDim p k + 1) := ⟨p + 15, by simp [regDim]; omega⟩
/-- Scratch stack register for binary input loading. -/
@[expose] def rStk {p k : ℕ} : Fin (regDim p k + 1) := ⟨p + 16, by simp [regDim]; omega⟩
/-- Scratch load register for binary input loading. -/
@[expose] def rLoad {p k : ℕ} : Fin (regDim p k + 1) := ⟨p + 17, by simp [regDim]; omega⟩
/-- Scratch bit register for binary input loading. -/
@[expose] def rBit {p k : ℕ} : Fin (regDim p k + 1) := ⟨p + 18, by dsimp [regDim]; omega⟩

/-- Base-4 left half-tape stack register for work tape `i`. -/
@[expose] def wLeft {p k : ℕ} (i : Fin k) : Fin (regDim p k + 1) :=
  ⟨p + 19 + 3 * i.val, by simp [regDim]; omega⟩
/-- Head symbol register for work tape `i`. -/
@[expose] def wHead {p k : ℕ} (i : Fin k) : Fin (regDim p k + 1) :=
  ⟨p + 20 + 3 * i.val, by simp [regDim]; omega⟩
/-- Base-4 right half-tape stack register for work tape `i`. -/
@[expose] def wRight {p k : ℕ} (i : Fin k) : Fin (regDim p k + 1) :=
  ⟨p + 21 + 3 * i.val, by simp [regDim]; omega⟩

theorem regDim_eq (p k : ℕ) : regDim p k = p + 18 + 3 * k := rfl
theorem rOut_val {p k : ℕ} : (rOut (p := p) (k := k)).val = 0 := rfl
theorem rIn_val {p k : ℕ} (j : Fin p) : (rIn (p := p) (k := k) j).val = 1 + j.val := rfl
theorem rZero_val {p k : ℕ} : (rZero (p := p) (k := k)).val = p + 1 := rfl
theorem rOne_val {p k : ℕ} : (rOne (p := p) (k := k)).val = p + 2 := rfl
theorem rState_val {p k : ℕ} : (rState (p := p) (k := k)).val = p + 3 := rfl
theorem rOutPow_val {p k : ℕ} : (rOutPow (p := p) (k := k)).val = p + 4 := rfl
theorem rInLeft_val {p k : ℕ} : (rInLeft (p := p) (k := k)).val = p + 5 := rfl
theorem rInHead_val {p k : ℕ} : (rInHead (p := p) (k := k)).val = p + 6 := rfl
theorem rInRight_val {p k : ℕ} : (rInRight (p := p) (k := k)).val = p + 7 := rfl
theorem rQuo_val {p k : ℕ} : (rQuo (p := p) (k := k)).val = p + 8 := rfl
theorem rRem_val {p k : ℕ} : (rRem (p := p) (k := k)).val = p + 9 := rfl
theorem rPow_val {p k : ℕ} : (rPow (p := p) (k := k)).val = p + 10 := rfl
theorem rHalf_val {p k : ℕ} : (rHalf (p := p) (k := k)).val = p + 11 := rfl
theorem rCmp_val {p k : ℕ} : (rCmp (p := p) (k := k)).val = p + 12 := rfl
theorem rTmp_val {p k : ℕ} : (rTmp (p := p) (k := k)).val = p + 13 := rfl
theorem rQ1_val {p k : ℕ} : (rQ1 (p := p) (k := k)).val = p + 14 := rfl
theorem rR1_val {p k : ℕ} : (rR1 (p := p) (k := k)).val = p + 15 := rfl
theorem rStk_val {p k : ℕ} : (rStk (p := p) (k := k)).val = p + 16 := rfl
theorem rLoad_val {p k : ℕ} : (rLoad (p := p) (k := k)).val = p + 17 := rfl
theorem rBit_val {p k : ℕ} : (rBit (p := p) (k := k)).val = p + 18 := rfl
theorem wLeft_val {p k : ℕ} (i : Fin k) :
    (wLeft (p := p) i).val = p + 19 + 3 * i.val := rfl
theorem wHead_val {p k : ℕ} (i : Fin k) :
    (wHead (p := p) i).val = p + 20 + 3 * i.val := rfl
theorem wRight_val {p k : ℕ} (i : Fin k) :
    (wRight (p := p) i).val = p + 21 + 3 * i.val := rfl

/-- Predicate identifying registers outside the scratch bank `{rQuo, ..., rBit}`. -/
@[expose] def NonScratch {p k : ℕ} (j : Fin (regDim p k + 1)) : Prop :=
  j.val < p + 8 ∨ p + 19 ≤ j.val

/-- Agreement of two register states on all non-scratch registers. -/
@[expose] def AgreeCore {p k : ℕ} (r s : Fin (regDim p k + 1) → ℕ) : Prop :=
  ∀ j : Fin (regDim p k + 1), NonScratch (p := p) (k := k) j → s j = r j

/-- Reflexivity of `AgreeCore`. -/
theorem agreeCore_refl {p k : ℕ} (r : Fin (regDim p k + 1) → ℕ) :
    AgreeCore (p := p) (k := k) r r := fun _ _ => rfl

/-- Transitivity of `AgreeCore`. -/
theorem agreeCore_trans {p k : ℕ} {r₁ r₂ r₃ : Fin (regDim p k + 1) → ℕ}
    (h₁₂ : AgreeCore (p := p) (k := k) r₁ r₂)
    (h₂₃ : AgreeCore (p := p) (k := k) r₂ r₃) :
    AgreeCore (p := p) (k := k) r₁ r₃ := fun j hj => (h₂₃ j hj).trans (h₁₂ j hj)

/-- All fixed state/input/output registers are non-scratch. -/
theorem nonScratch_fixed {p k : ℕ} :
    NonScratch (rZero (p := p) (k := k)) ∧ NonScratch (rOne (p := p) (k := k)) ∧
    NonScratch (rState (p := p) (k := k)) ∧ NonScratch (rOut (p := p) (k := k)) ∧
    NonScratch (rOutPow (p := p) (k := k)) ∧ NonScratch (rInLeft (p := p) (k := k)) ∧
    NonScratch (rInHead (p := p) (k := k)) ∧ NonScratch (rInRight (p := p) (k := k)) := by
  simp [NonScratch, rZero, rOne, rState, rOut, rOutPow, rInLeft, rInHead, rInRight]

/-- All work-tape registers are non-scratch. -/
theorem nonScratch_work {p k : ℕ} (i : Fin k) :
    NonScratch (wLeft (p := p) i) ∧ NonScratch (wHead (p := p) i) ∧
    NonScratch (wRight (p := p) i) := by
  simp [NonScratch, wLeft, wHead, wRight]; omega

private theorem nonScratch_in {p k : ℕ} (i : Fin p) :
    NonScratch (rIn (p := p) (k := k) i) := by
  simp [NonScratch, rIn]; omega

/-- Any non-scratch register is distinct from every scratch register. -/
theorem nonScratch_ne_scratch {p k : ℕ} {j : Fin (regDim p k + 1)}
    (hj : NonScratch (p := p) (k := k) j) :
    j ≠ rQuo ∧ j ≠ rRem ∧ j ≠ rPow ∧ j ≠ rHalf ∧ j ≠ rCmp ∧
    j ≠ rTmp ∧ j ≠ rQ1 ∧ j ≠ rR1 ∧ j ≠ rStk ∧ j ≠ rLoad ∧ j ≠ rBit := by
  rcases hj with h | h <;>
    exact ⟨Fin.ne_of_val_ne (by simp [rQuo]; omega),
      Fin.ne_of_val_ne (by simp [rRem]; omega), Fin.ne_of_val_ne (by simp [rPow]; omega),
      Fin.ne_of_val_ne (by simp [rHalf]; omega), Fin.ne_of_val_ne (by simp [rCmp]; omega),
      Fin.ne_of_val_ne (by simp [rTmp]; omega), Fin.ne_of_val_ne (by simp [rQ1]; omega),
      Fin.ne_of_val_ne (by simp [rR1]; omega), Fin.ne_of_val_ne (by simp [rStk]; omega),
      Fin.ne_of_val_ne (by simp [rLoad]; omega), Fin.ne_of_val_ne (by simp [rBit]; omega)⟩

/-- Monotonicity of `divMod2Bound` in bit-size. -/
theorem divMod2Bound_mono_size {a b : ℕ} (h : a.size ≤ b.size) :
    divMod2Bound a ≤ divMod2Bound b := by
  rw [divMod2Bound_eq, divMod2Bound_eq]
  have hm : a.size * (a.size * 9 + 17) ≤ b.size * (b.size * 9 + 17) :=
    Nat.mul_le_mul h (by omega)
  omega

private theorem size_two_mul_lt {a b : ℕ} (ha : 0 < a) (h2 : 2 * a ≤ b) :
    a.size < b.size := by
  have hpos : 1 ≤ a.size := Nat.size_pos.mpr ha
  have hpow : 2 ^ (a.size - 1) ≤ a := Nat.lt_size.mp (by omega)
  have hsub : (a.size - 1) + 1 = a.size := by omega
  have h2pow : 2 ^ a.size ≤ b := by
    calc 2 ^ a.size = 2 ^ ((a.size - 1) + 1) := by rw [hsub]
      _ = 2 * 2 ^ (a.size - 1) := by rw [pow_succ']
      _ ≤ 2 * a := Nat.mul_le_mul_left 2 hpow
      _ ≤ b := h2
  exact Nat.lt_size.mpr h2pow

private theorem size_div_two_lt {n : ℕ} (hn : 0 < n) : (n / 2).size < n.size := by
  by_cases hz : n / 2 = 0
  · rw [hz, Nat.size_zero]; exact Nat.size_pos.mpr hn
  · exact size_two_mul_lt (Nat.pos_of_ne_zero hz) (by omega)

private theorem blockRuns_divMod2_load {p k : ℕ} (r : Fin (regDim p k + 1) → ℕ)
    (hz : r rZero = 0) (h1 : r rOne = 1) :
    ∃ r_end steps,
      steps ≤ divMod2Bound (r rLoad) ∧
      BlockRuns (bDivMod2 (k := regDim p k) rLoad rQuo rRem rPow rHalf rZero rOne rCmp)
        r r_end steps ∧
      r_end rQuo = r rLoad / 2 ∧
      r_end rRem = r rLoad % 2 ∧
      (∀ j, j ≠ rQuo → j ≠ rRem → j ≠ rPow → j ≠ rHalf → j ≠ rCmp → r_end j = r j) := by
  apply blockRuns_divMod2 rLoad rQuo rRem rPow rHalf rZero rOne rCmp
  all_goals first
    | exact Fin.ne_of_val_ne (by simp [rLoad, rQuo, rRem, rPow, rHalf, rZero, rOne, rCmp])
    | exact hz
    | exact h1

/-- Division and remainder by `4` using the standard scratch registers. -/
theorem blockRuns_divMod4_std {p k : ℕ} (src : Fin (regDim p k + 1))
    (hsq : src ≠ rQuo) (hsr : src ≠ rRem) (hsq1 : src ≠ rQ1) (hsr1 : src ≠ rR1)
    (_hp : src ≠ rPow) (_hh : src ≠ rHalf) (_hz_s : src ≠ rZero) (_h1_s : src ≠ rOne)
    (_hc : src ≠ rCmp) (r : Fin (regDim p k + 1) → ℕ) (hz : r rZero = 0) (h1 : r rOne = 1) :
    ∃ r_end steps,
      steps ≤ 2 * divMod2Bound (r src) + 2 ∧
      BlockRuns (bDivMod4 (k := regDim p k) src rQuo rRem rQ1 rR1 rPow rHalf rZero rOne rCmp)
        r r_end steps ∧
      r_end rQuo = r src / 4 ∧
      r_end rRem = r src % 4 ∧
      (∀ j, j ≠ rQuo → j ≠ rRem → j ≠ rQ1 → j ≠ rR1 → j ≠ rPow → j ≠ rHalf → j ≠ rCmp →
        r_end j = r j) := by
  apply blockRuns_divMod4 src rQuo rRem rQ1 rR1 rPow rHalf rZero rOne rCmp
  all_goals first
    | exact hsq | exact hsr | exact hsq1 | exact hsr1
    | exact Fin.ne_of_val_ne
        (by simp [rQuo, rRem, rQ1, rR1, rPow, rHalf, rZero, rOne, rCmp])
    | exact hz
    | exact h1

/-! ### Symbol Coding & Base-4 Tape Stacks -/

/-- Base-4 symbol code (`none ↦ 0`, `some false ↦ 1`, `some true ↦ 2`). -/
@[expose] def symCode : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

theorem symCode_none : symCode none = 0 := rfl
theorem symCode_false : symCode (some false) = 1 := rfl
theorem symCode_true : symCode (some true) = 2 := rfl

/-- Every coded tape symbol is strictly less than `3`. -/
@[simp]
theorem symCode_lt (s : Option Bool) : symCode s < 3 := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

/-- Injectivity of `symCode`. -/
theorem symCode_inj {s₁ s₂ : Option Bool} (h : symCode s₁ = symCode s₂) : s₁ = s₂ := by
  cases s₁ with
  | none => cases s₂ with | none => rfl | some b => cases b <;> simp [symCode] at h
  | some b₁ => cases b₁ <;> cases s₂ with
    | none => simp [symCode] at h
    | some b₂ => cases b₂ <;> simp [symCode] at h ⊢

/-- Evaluation of a base-4 stack terminated by bottom sentinel `3`. -/
@[expose] def evalSentStack4 : List ℕ → ℕ
  | [] => 3
  | d :: rest => 4 * evalSentStack4 rest + d

/-- Sentinel base value of an empty stack. -/
@[simp]
theorem evalSentStack4_nil : evalSentStack4 [] = 3 := rfl

/-- Cons step for `evalSentStack4`. -/
@[simp]
theorem evalSentStack4_cons (d : ℕ) (rest : List ℕ) :
    evalSentStack4 (d :: rest) = 4 * evalSentStack4 rest + d := rfl

private theorem evalSentStack4_lt_pow {L : List ℕ} (hL : ∀ d ∈ L, d < 4) :
    evalSentStack4 L < 4 ^ (L.length + 1) := by
  induction L with
  | nil => simp
  | cons d rest ih =>
    have hd : d < 4 := hL d (by simp)
    have hrest := ih fun x hx => hL x (by simp [hx])
    simp only [evalSentStack4_cons, List.length_cons, pow_succ']
    omega

private theorem evalSentStack4_ge_pow (L : List ℕ) :
    3 * 4 ^ L.length ≤ evalSentStack4 L := by
  induction L with
  | nil => simp
  | cons d rest ih =>
    simp only [evalSentStack4_cons, List.length_cons, pow_succ']
    omega

/-- Equal sentinel stack values of bounded digits force equal list lengths. -/
theorem evalSentStack4_length_eq {L₁ L₂ : List ℕ}
    (h₁ : ∀ d ∈ L₁, d < 4) (h₂ : ∀ d ∈ L₂, d < 4)
    (heq : evalSentStack4 L₁ = evalSentStack4 L₂) : L₁.length = L₂.length := by
  have h1 := evalSentStack4_lt_pow h₁
  have g1 := evalSentStack4_ge_pow L₁
  have h2 := evalSentStack4_lt_pow h₂
  have g2 := evalSentStack4_ge_pow L₂
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hpow : 4 ^ (L₁.length + 1) ≤ 4 ^ L₂.length := Nat.pow_le_pow_right (by omega) hlt
    omega
  · have hpow : 4 ^ (L₂.length + 1) ≤ 4 ^ L₁.length := Nat.pow_le_pow_right (by omega) hlt
    omega

private def evalBitStack4 : List Bool → ℕ
  | [] => 0
  | b :: rest => 4 * evalBitStack4 rest + (1 + b.toNat)

@[simp]
private theorem evalBitStack4_nil : evalBitStack4 [] = 0 := rfl

@[simp]
private theorem evalBitStack4_cons (b : Bool) (rest : List Bool) :
    evalBitStack4 (b :: rest) = 4 * evalBitStack4 rest + (1 + b.toNat) := rfl

private theorem evalBitStack4_eq_zero_iff (S : List Bool) : evalBitStack4 S = 0 ↔ S = [] := by
  cases S with
  | nil => simp
  | cons b rest =>
    simp only [evalBitStack4_cons, reduceCtorEq, iff_false]
    omega

private theorem evalBitStack4_lt_pow (S : List Bool) : evalBitStack4 S < 4 ^ S.length := by
  induction S with
  | nil => simp
  | cons b rest ih =>
    simp only [evalBitStack4_cons, List.length_cons, pow_succ']
    have hb : 1 + b.toNat ≤ 2 := by cases b <;> decide
    omega

private theorem evalBitStack4_div4_size_lt (b : Bool) (rest : List Bool) :
    (evalBitStack4 rest).size < (evalBitStack4 (b :: rest)).size := by
  rw [evalBitStack4_cons]
  cases rest with
  | nil =>
    simp only [evalBitStack4_nil, Nat.size_zero, mul_zero, zero_add]
    exact Nat.size_pos.mpr (by omega)
  | cons b' rest' =>
    have hpos : 0 < evalBitStack4 (b' :: rest') := by simp [evalBitStack4_cons]
    exact size_two_mul_lt hpos (by omega)

/-- Input tape symbol at position `j` (with blanks at boundaries `0` and `input.length + 1`). -/
@[expose] def inSymAt (input : List Bool) (j : ℕ) : Option Bool :=
  if h : 1 ≤ j ∧ j ≤ input.length then some input[j - 1] else none

/-- Left half-tape symbol stack for the input tape at head index `pos`. -/
@[expose] def inLeftList (input : List Bool) : ℕ → List ℕ
  | 0 => []
  | j + 1 => symCode (inSymAt input j) :: inLeftList input j

theorem inLeftList_zero (input : List Bool) : inLeftList input 0 = [] := rfl
theorem inLeftList_succ (input : List Bool) (j : ℕ) :
    inLeftList input (j + 1) = symCode (inSymAt input j) :: inLeftList input j := rfl

/-- Right half-tape symbol stack for the input tape at head index `pos`. -/
@[expose] def inRightList (input : List Bool) (pos : ℕ) : List ℕ :=
  (List.range (input.length + 1 - pos)).map (fun n => symCode (inSymAt input (pos + 1 + n)))

/-- Every symbol code in `inLeftList` is strictly less than `3`. -/
theorem inLeftList_lt (input : List Bool) (j : ℕ) :
    ∀ d ∈ inLeftList input j, d < 3 := by
  induction j with
  | zero => simp [inLeftList]
  | succ j ih =>
    intro d hd
    simp only [inLeftList, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact symCode_lt _
    · exact ih d hd

private theorem inRightList_lt (input : List Bool) (pos : ℕ) :
    ∀ d ∈ inRightList input pos, d < 3 := by
  intro d hd
  simp only [inRightList, List.mem_map] at hd
  rcases hd with ⟨n, _, rfl⟩
  exact symCode_lt _

/-- Length of `inLeftList input pos` equals `pos`. -/
theorem inLeftList_length (input : List Bool) (pos : ℕ) :
    (inLeftList input pos).length = pos := by
  induction pos with
  | zero => rfl
  | succ pos ih => simp [inLeftList, ih]

/-- Upper bound on the encoded left input stack. -/
theorem evalSentStack4_inLeft_lt (input : List Bool) {pos : Fin (input.length + 2)} :
    evalSentStack4 (inLeftList input pos.val) < 4 ^ (input.length + 2) := by
  have h1 := evalSentStack4_lt_pow fun d hd =>
    lt_trans (inLeftList_lt input pos.val d hd) (by omega)
  rw [inLeftList_length] at h1
  have hpow : 4 ^ (pos.val + 1) ≤ 4 ^ (input.length + 2) :=
    Nat.pow_le_pow_right (by omega) (by have := pos.isLt; omega)
  omega

/-- Upper bound on the encoded right input stack. -/
theorem evalSentStack4_inRight_lt (input : List Bool) {pos : Fin (input.length + 2)} :
    evalSentStack4 (inRightList input pos.val) < 4 ^ (input.length + 2) := by
  have h1 := evalSentStack4_lt_pow fun d hd =>
    lt_trans (inRightList_lt input pos.val d hd) (by omega)
  have hlen : (inRightList input pos.val).length = input.length + 1 - pos.val := by
    simp [inRightList]
  rw [hlen] at h1
  have hpow : 4 ^ (input.length + 1 - pos.val + 1) ≤ 4 ^ (input.length + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Pushing head symbol onto `inRightList` when moving the input head left. -/
theorem inRightList_moveLeft (input : List Bool) {pos : Fin (input.length + 2)}
    (h : pos.val ≠ 0) :
    inRightList input (pos.val - 1) =
      symCode (inSymAt input pos.val) :: inRightList input pos.val := by
  have hdiff : input.length + 1 - (pos.val - 1) = (input.length + 1 - pos.val) + 1 := by
    have := pos.isLt; omega
  simp only [inRightList, hdiff, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · have : pos.val - 1 + 1 + 0 = pos.val := by omega
    rw [this]
  · apply List.map_congr_left
    intro n _
    have : pos.val - 1 + 1 + (n + 1) = pos.val + 1 + n := by omega
    simp [Function.comp, this]

/-- Popping from `inRightList` when moving the input head right. -/
theorem inRightList_moveRight (input : List Bool) {pos : Fin (input.length + 2)}
    (h : pos.val ≠ input.length + 1) :
    inRightList input pos.val =
      symCode (inSymAt input (pos.val + 1)) :: inRightList input (pos.val + 1) := by
  have hdiff : input.length + 1 - pos.val = (input.length + 1 - (pos.val + 1)) + 1 := by
    have := pos.isLt; omega
  simp only [inRightList, hdiff, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro n _
    have : pos.val + 1 + (n + 1) = pos.val + 1 + 1 + n := by omega
    simp [Function.comp, this]

/-- Detecting the left input boundary by remainder `3` mod `4`. -/
theorem inLeftList_eq_nil_iff (input : List Bool) (pos : Fin (input.length + 2)) :
    evalSentStack4 (inLeftList input pos.val) % 4 = 3 ↔ pos.val = 0 := by
  cases hp : pos.val with
  | zero => simp [inLeftList]
  | succ j =>
    have hd : symCode (inSymAt input j) < 3 := symCode_lt _
    simp only [inLeftList, evalSentStack4_cons]
    constructor
    · intro hmod
      have : (4 * evalSentStack4 (inLeftList input j) + symCode (inSymAt input j)) % 4 =
          symCode (inSymAt input j) := by omega
      omega
    · intro h; omega

/-- Detecting the right input boundary by remainder `3` mod `4`. -/
theorem inRightList_eq_nil_iff (input : List Bool) (pos : Fin (input.length + 2)) :
    evalSentStack4 (inRightList input pos.val) % 4 = 3 ↔ pos.val = input.length + 1 := by
  by_cases hp : pos.val = input.length + 1
  · simp [inRightList, hp]
  · rw [inRightList_moveRight input hp, evalSentStack4_cons]
    have hd : symCode (inSymAt input (pos.val + 1)) < 3 := symCode_lt _
    constructor
    · intro hmod
      have : (4 * evalSentStack4 (inRightList input (pos.val + 1)) +
          symCode (inSymAt input (pos.val + 1))) % 4 =
          symCode (inSymAt input (pos.val + 1)) := by omega
      omega
    · intro h; exact (hp h).elim

/-- Agreement of `Cfg.inputSymbol` with `inSymAt`. -/
theorem inputSymbol_eq_inSymAt {k : ℕ} {State : Type*} {input : List Bool}
    (cfg : Cfg k Bool State input) :
    cfg.inputSymbol = inSymAt input cfg.inputPos.val := by
  have hlt := cfg.inputPos.isLt
  by_cases h0 : cfg.inputPos.val = 0
  · rw [inputSymbol_eq_none_of_boundary (Or.inl h0)]
    simp [inSymAt, h0]
  · by_cases h1 : cfg.inputPos.val = input.length + 1
    · rw [inputSymbol_eq_none_of_boundary (Or.inr h1)]
      simp [inSymAt, show ¬ (1 ≤ cfg.inputPos.val ∧ cfg.inputPos.val ≤ input.length) by omega]
    · have hget := inputSymbolInner (cfg := cfg) (cfg.inputPos.val - 1) (by omega) (by omega)
      rw [hget]
      simp [inSymAt, show 1 ≤ cfg.inputPos.val ∧ cfg.inputPos.val ≤ input.length by omega]

private theorem inRightList_zero_eq_map (input : List Bool) :
    inRightList input 0 = input.map (fun b => 1 + b.toNat) ++ [0] := by
  unfold inRightList
  have h1 : input.length + 1 - 0 = input.length + 1 := by omega
  rw [h1, List.range_succ]
  simp only [List.map_append, List.map_singleton]
  congr 1
  · refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    unfold inSymAt
    split_ifs with hc
    · simp [symCode]
      cases input[i] <;> simp
    · exfalso; exact hc ⟨by omega, by omega⟩
  · unfold inSymAt
    split_ifs with hc
    · exfalso; omega
    · rfl

/-- Base-4 half-tape invariant for a work tape in direction `dir ∈ {1, -1}` from `pos`. -/
@[expose] def WorkSideOK (g : ℤ → Option Bool) (pos dir : ℤ) (val : ℕ) : Prop :=
  ∃ N : ℕ, (∀ n : ℕ, N ≤ n → g (pos + dir * (n + 1 : ℕ)) = none) ∧
    val = ∑ n ∈ Finset.range N, symCode (g (pos + dir * (n + 1 : ℕ))) * 4 ^ n

private theorem workSideOK_zero (pos dir : ℤ) : WorkSideOK (fun _ => none) pos dir 0 :=
  ⟨0, fun _ _ => rfl, by simp⟩

/-- Updating the head cell preserves `WorkSideOK` on both left and right sides. -/
theorem workSideOK_update_head (g : ℤ → Option Bool) (pos dir : ℤ)
    (hdir : dir = 1 ∨ dir = -1) (s : Option Bool) (val : ℕ) (h : WorkSideOK g pos dir val) :
    WorkSideOK (Function.update g pos s) pos dir val := by
  rcases h with ⟨N, hnone, hval⟩
  have hne : ∀ n : ℕ, pos + dir * (n + 1 : ℕ) ≠ pos := by
    intro n; rcases hdir with rfl | rfl <;> omega
  refine ⟨N, fun n hn => ?_, ?_⟩
  · rw [Function.update_of_ne (hne n)]
    exact hnone n hn
  · rw [hval]; refine Finset.sum_congr rfl fun n _ => ?_
    rw [Function.update_of_ne (hne n)]

/-- Pushing `g pos` onto a `WorkSideOK` stack shifts the head position by `-dir`. -/
theorem workSideOK_push (g : ℤ → Option Bool) (pos dir : ℤ)
    (_hdir : dir = 1 ∨ dir = -1) (val : ℕ) (h : WorkSideOK g pos dir val) :
    WorkSideOK g (pos - dir) dir (4 * val + symCode (g pos)) := by
  rcases h with ⟨N, hnone, hval⟩
  have h0 : (pos - dir) + dir * ((0 : ℕ) + 1 : ℕ) = pos := by ring
  have hs : ∀ n : ℕ, (pos - dir) + dir * ((n + 1 : ℕ) + 1 : ℤ) = pos + dir * (n + 1 : ℕ) := by
    intro n; push_cast; ring
  refine ⟨N + 1, fun m hm => ?_, ?_⟩
  · cases m with
    | zero => omega
    | succ n => rw [Nat.cast_succ, hs n]; exact hnone n (by omega)
  · rw [Finset.sum_range_succ', h0, pow_zero, mul_one, hval]
    refine congrArg (· + symCode (g pos)) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hs' : pos - dir + dir * ↑(n + 1 + 1) = pos + dir * ↑(n + 1) := by push_cast; ring
    rw [hs', pow_succ']; ring

/-- Popping from a `WorkSideOK` stack reads `g (pos + dir)` and shifts the head by `dir`. -/
theorem workSideOK_pop (g : ℤ → Option Bool) (pos dir : ℤ)
    (_hdir : dir = 1 ∨ dir = -1) (val : ℕ) (h : WorkSideOK g pos dir val) :
    val % 4 = symCode (g (pos + dir)) ∧
    WorkSideOK g (pos + dir) dir (val / 4) := by
  rcases h with ⟨N, hnone, hval⟩
  have h0 : pos + dir * ((0 : ℕ) + 1 : ℕ) = pos + dir := by ring
  have hs : ∀ n : ℕ, (pos + dir) + dir * (n + 1 : ℕ) = pos + dir * ((n + 1 : ℕ) + 1 : ℤ) := by
    intro n; push_cast; ring
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty] at hval
    subst hval
    refine ⟨?_, 0, fun n _ => ?_, by simp⟩
    · have hn0 := hnone 0 le_rfl; rw [h0] at hn0; simp [hn0, symCode]
    · rw [hs n]; exact hnone (n + 1) (Nat.zero_le _)
  | succ M =>
    rw [Finset.sum_range_succ', h0, pow_zero, mul_one] at hval
    have hsum :
        ∑ x ∈ Finset.range M,
          symCode (g (pos + dir * (((x + 1 : ℕ) : ℤ) + 1))) * 4 ^ (x + 1) =
        4 * ∑ x ∈ Finset.range M,
          symCode (g ((pos + dir) + dir * (x + 1 : ℕ))) * 4 ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hs x, pow_succ']; ring
    have hval2 :
        val = 4 * (∑ x ∈ Finset.range M,
          symCode (g ((pos + dir) + dir * (x + 1 : ℕ))) * 4 ^ x) + symCode (g (pos + dir)) := by
      rw [hval, ← hsum]
      congr 1
    have hlt : symCode (g (pos + dir)) < 4 := lt_trans (symCode_lt _) (by decide)
    refine ⟨by omega, M, fun n hn => ?_, ?_⟩
    · rw [hs n]; exact hnone (n + 1) (by omega)
    · omega

/-- Equal `WorkSideOK` stack encodings determine identical half-tape contents
relative to the head. -/
theorem workSideOK_unique {g₁ g₂ : ℤ → Option Bool} {pos₁ pos₂ dir : ℤ}
    (hdir : dir = 1 ∨ dir = -1) {val : ℕ}
    (h₁ : WorkSideOK g₁ pos₁ dir val) (h₂ : WorkSideOK g₂ pos₂ dir val) :
    ∀ n : ℕ, g₁ (pos₁ + dir * (n + 1 : ℕ)) = g₂ (pos₂ + dir * (n + 1 : ℕ)) := by
  intro n
  induction n generalizing pos₁ pos₂ val with
  | zero =>
    have p1 := (workSideOK_pop g₁ pos₁ dir hdir val h₁).1
    have p2 := (workSideOK_pop g₂ pos₂ dir hdir val h₂).1
    have hs := symCode_inj (p1.symm.trans p2)
    simpa [Nat.cast_zero] using hs
  | succ n ih =>
    have q1 := (workSideOK_pop g₁ pos₁ dir hdir val h₁).2
    have q2 := (workSideOK_pop g₂ pos₂ dir hdir val h₂).2
    have hres := ih q1 q2
    have heq₁ : (pos₁ + dir) + dir * (n + 1 : ℕ) = pos₁ + dir * ((n + 1 : ℕ) + 1 : ℕ) := by
      push_cast; ring
    have heq₂ : (pos₂ + dir) + dir * (n + 1 : ℕ) = pos₂ + dir * ((n + 1 : ℕ) + 1 : ℕ) := by
      push_cast; ring
    rw [heq₁, heq₂] at hres
    exact hres

/-- Register-machine invariant representing a Turing machine configuration `cfg`. -/
structure CfgInv {p k : ℕ} {State : Type*} [Fintype State]
    (e : State ≃ Fin (Fintype.card State)) {input : List Bool} (tm : MultiTapeTM k Bool State)
    (cfg : Cfg k Bool State input) (r : Fin (regDim p k + 1) → ℕ) : Prop where
  /-- Zero register remains `0`. -/
  zero : r rZero = 0
  /-- Unit register equals `1`. -/
  one : r rOne = 1
  /-- Control state code (`0` = halted, `(e q).val + 1` = state `q`). -/
  state : r rState = match cfg.state with | none => 0 | some q => (e q).val + 1
  /-- Little-endian numeric value of emitted output bits. -/
  out : r rOut = cfg.output.foldr Nat.bit 0
  /-- Binary place power `2 ^ output.length`. -/
  outPow : r rOutPow = 2 ^ cfg.output.length
  /-- Input head symbol code. -/
  inHead : r rInHead = symCode cfg.inputSymbol
  /-- Base-4 sentinel stack to the left of the input head. -/
  inLeft : r rInLeft = evalSentStack4 (inLeftList input cfg.inputPos.val)
  /-- Base-4 sentinel stack to the right of the input head. -/
  inRight : r rInRight = evalSentStack4 (inRightList input cfg.inputPos.val)
  /-- Work-tape head symbol codes. -/
  wHead : ∀ i : Fin k, r (wHead i) = symCode (cfg.workTapeSymbols i)
  /-- Work-tape left half-tape encodings. -/
  wLeft : ∀ i : Fin k, WorkSideOK (cfg.workTapes i) (cfg.workTapePos i) (-1) (r (wLeft i))
  /-- Work-tape right half-tape encodings. -/
  wRight : ∀ i : Fin k, WorkSideOK (cfg.workTapes i) (cfg.workTapePos i) 1 (r (wRight i))

/-- `CfgInv` is preserved under `AgreeCore`. -/
theorem cfgInv_of_agreeCore {p k : ℕ} {State : Type*} [Fintype State]
    (e : State ≃ Fin (Fintype.card State)) {input : List Bool} {tm : MultiTapeTM k Bool State}
    {cfg : Cfg k Bool State input} {r r' : Fin (regDim p k + 1) → ℕ}
    (h : CfgInv (p := p) e tm cfg r) (heq : AgreeCore (p := p) (k := k) r r') :
    CfgInv (p := p) e tm cfg r' where
  zero := (heq _ nonScratch_fixed.1).trans h.zero
  one := (heq _ nonScratch_fixed.2.1).trans h.one
  state := (heq _ nonScratch_fixed.2.2.1).trans h.state
  out := (heq _ nonScratch_fixed.2.2.2.1).trans h.out
  outPow := (heq _ nonScratch_fixed.2.2.2.2.1).trans h.outPow
  inHead := (heq _ nonScratch_fixed.2.2.2.2.2.2.1).trans h.inHead
  inLeft := (heq _ nonScratch_fixed.2.2.2.2.2.1).trans h.inLeft
  inRight := (heq _ nonScratch_fixed.2.2.2.2.2.2.2).trans h.inRight
  wHead i := (heq _ (nonScratch_work i).2.1).trans (h.wHead i)
  wLeft i := (heq _ (nonScratch_work i).1) ▸ h.wLeft i
  wRight i := (heq _ (nonScratch_work i).2.2) ▸ h.wRight i

/-! ### Input Loading (`bLoadInput`) -/

private def bPushFrameReg {p k : ℕ} (rIdx : Fin (regDim p k + 1)) :
    RMProgram (regDim p k) :=
  blockSeq (bMul4PushConst rInRight rTmp rOne 1)
    (blockSeq (bCopy rLoad rIdx)
      (blockSeq (bSetZero rStk)
        (blockSeq
          (blockWhileNZ rLoad rZero
            (blockSeq (bDivMod2 rLoad rQuo rRem rPow rHalf rZero rOne rCmp)
              (blockSeq (bCopy rLoad rQuo)
                (blockSeq (bSetOne rBit)
                  (blockSeq (bAdd rBit rRem)
                    (bMul4PushReg rStk rTmp rBit))))))
          (blockWhileNZ rStk rZero
            (blockSeq (bDivMod4 rStk rQuo rRem rQ1 rR1 rPow rHalf rZero rOne rCmp)
              (blockSeq (bCopy rStk rQuo)
                (blockSeq (bMul4PushReg rInRight rTmp rRem)
                  (bMul4PushConst rInRight rTmp rOne 2))))))))

private theorem blockWF_pushFrameReg {p k : ℕ} (rIdx : Fin (regDim p k + 1)) :
    BlockWF (bPushFrameReg rIdx) :=
  blockWF_seq (blockWF_mul4PushConst _ _ _ _)
    (blockWF_seq (blockWF_copy _ _)
      (blockWF_seq (blockWF_setZero _)
        (blockWF_seq
          (blockWF_whileNZ _ _
            (blockWF_seq (blockWF_divMod2 _ _ _ _ _ _ _ _)
              (blockWF_seq (blockWF_copy _ _)
                (blockWF_seq (blockWF_setOne _)
                  (blockWF_seq (blockWF_add _ _) (blockWF_mul4PushReg _ _ _))))))
          (blockWF_whileNZ _ _
            (blockWF_seq (blockWF_divMod4 _ _ _ _ _ _ _ _ _ _)
              (blockWF_seq (blockWF_copy _ _)
                (blockWF_seq (blockWF_mul4PushReg _ _ _) (blockWF_mul4PushConst _ _ _ _))))))))

private theorem bits_cons_of_pos {n : ℕ} (hn : 0 < n) :
    n.bits = (decide (n % 2 = 1)) :: (n / 2).bits := by
  have h1 : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  rcases Nat.mod_two_eq_zero_or_one n with hm | hm
  · have hdiv : n / 2 ≠ 0 := by omega
    conv_lhs => rw [h1, hm, Nat.add_zero]
    rw [Nat.bit0_bits _ hdiv, hm]
    rfl
  · conv_lhs => rw [h1, hm]
    rw [Nat.bit1_bits, hm]
    rfl

private theorem frame_bits_map (x : ℕ) (tail : List ℕ) :
    (frame x.bits).map (fun b => 1 + b.toNat) ++ tail =
      (x.bits.flatMap fun b => [2, 1 + b.toNat]) ++ (1 :: tail) := by
  unfold frame
  rw [List.map_append, List.map_flatMap, List.append_assoc]
  rfl

private def AgreeExceptRight {p k : ℕ} (r s : Fin (regDim p k + 1) → ℕ) : Prop :=
  ∀ j : Fin (regDim p k + 1), j ≠ rInRight → NonScratch (p := p) (k := k) j → s j = r j

private theorem agreeExceptRight_trans {p k : ℕ} {r₁ r₂ r₃ : Fin (regDim p k + 1) → ℕ}
    (h₁₂ : AgreeExceptRight (p := p) (k := k) r₁ r₂)
    (h₂₃ : AgreeExceptRight (p := p) (k := k) r₂ r₃) :
    AgreeExceptRight (p := p) (k := k) r₁ r₃ :=
  fun j hnr hj => (h₂₃ j hnr hj).trans (h₁₂ j hnr hj)

private theorem blockRuns_pushFrameReg {p k : ℕ} (rIdx : Fin (regDim p k + 1))
    (hrIdx : rIdx.val < p + 1) (tail : List ℕ) (r : Fin (regDim p k + 1) → ℕ)
    (hz : r rZero = 0) (h1 : r rOne = 1) (hright : r rInRight = evalSentStack4 tail) :
    ∃ r_end steps,
      steps ≤ ((r rIdx).size + 1) ^ 3 * 500 ∧
      BlockRuns (bPushFrameReg rIdx) r r_end steps ∧
      r_end rInRight = evalSentStack4 ((frame (r rIdx).bits).map (fun b => 1 + b.toNat) ++ tail) ∧
      AgreeExceptRight r r_end := by
  let x := r rIdx
  have hrIdx_ns : NonScratch (p := p) (k := k) rIdx := Or.inl (by omega)
  have hne_idx_right : rIdx ≠ rInRight := Fin.ne_of_val_ne (by simp [rInRight]; omega)
  have hne_right_ns := nonScratch_ne_scratch (p := p) (k := k)
    (by simp [NonScratch, rInRight] : NonScratch (rInRight (p := p) (k := k)))
  have hrp1 := blockRuns_mul4PushConst (k := regDim p k) rInRight rTmp rOne
    hne_right_ns.2.2.2.2.2.1
    (Fin.ne_of_val_ne (by simp [rInRight, rOne]))
    (Fin.ne_of_val_ne (by simp [rTmp, rOne])) 1 r h1
  let s1 := Function.update (Function.update r rTmp (2 * r rInRight)) rInRight (4 * r rInRight + 1)
  have hrp2 := blockRuns_copy (k := regDim p k) rLoad rIdx
    (nonScratch_ne_scratch hrIdx_ns).2.2.2.2.2.2.2.2.2.1.symm s1
  let s2 := Function.update s1 rLoad (s1 rIdx)
  have hrp3 := blockRuns_setZero (k := regDim p k) rStk s2
  let s3 := Function.update s2 rStk 0
  have hne_stk_load : rStk (p := p) (k := k) ≠ rLoad := Fin.ne_of_val_ne (by simp [rStk, rLoad])
  have hne_stk_r : rStk (p := p) (k := k) ≠ rInRight :=
    Fin.ne_of_val_ne (by simp [rStk, rInRight])
  have hne_load_r : rLoad (p := p) (k := k) ≠ rInRight :=
    Fin.ne_of_val_ne (by simp [rLoad, rInRight])
  have hpre : AgreeExceptRight r s3 := by
    intro j hnr hj
    have hns := nonScratch_ne_scratch hj
    simp [s3, s2, s1, hns.2.2.2.2.2.2.2.2.1, hns.2.2.2.2.2.2.2.2.2.1, hnr, hns.2.2.2.2.2.1]
  have hs3_zero : s3 rZero = 0 :=
    (hpre _ (Fin.ne_of_val_ne (by simp [rZero, rInRight])) nonScratch_fixed.1).trans hz
  have hs3_one : s3 rOne = 1 :=
    (hpre _ (Fin.ne_of_val_ne (by simp [rOne, rInRight])) nonScratch_fixed.2.1).trans h1
  have hs3_load : s3 rLoad = x := by
    have hidx : s1 rIdx = x := by
      simp [s1, hne_idx_right, (nonScratch_ne_scratch hrIdx_ns).2.2.2.2.2.1]; rfl
    simp only [s3, Function.update_of_ne hne_stk_load.symm, s2, Function.update_self, hidx]
  have hs3_stk : s3 rStk = 0 := by simp [s3]
  have hs3_right : s3 rInRight = evalSentStack4 (1 :: tail) := by
    simp only [s3, Function.update_of_ne hne_stk_r.symm, s2, Function.update_of_ne hne_load_r.symm,
      s1, Function.update_self, hright, evalSentStack4_cons]
  -- Loop 1: bit decomposition of `x` onto `rStk`
  let body1 : RMProgram (regDim p k) :=
    blockSeq (bDivMod2 rLoad rQuo rRem rPow rHalf rZero rOne rCmp)
      (blockSeq (bCopy rLoad rQuo)
        (blockSeq (bSetOne rBit) (blockSeq (bAdd rBit rRem) (bMul4PushReg rStk rTmp rBit))))
  have hwf1 : BlockWF body1 :=
    blockWF_seq (blockWF_divMod2 _ _ _ _ _ _ _ _)
      (blockWF_seq (blockWF_copy _ _)
        (blockWF_seq (blockWF_setOne _)
          (blockWF_seq (blockWF_add _ _) (blockWF_mul4PushReg _ _ _))))
  let Inv1 (s : Fin (regDim p k + 1) → ℕ) : Prop :=
    AgreeExceptRight r s ∧ s rZero = 0 ∧ s rOne = 1 ∧
    s rInRight = evalSentStack4 (1 :: tail) ∧ (s rLoad).size ≤ x.size ∧
    ∃ S : List Bool, s rStk = evalBitStack4 S ∧ S.reverse ++ (s rLoad).bits = x.bits ∧
      S.length + (s rLoad).size = x.size
  have hInv1_s3 : Inv1 s3 :=
    ⟨hpre, hs3_zero, hs3_one, hs3_right, by simp [hs3_load],
      [], by simp [hs3_stk], by simp [hs3_load], by simp [hs3_load]⟩
  have hstep1 : ∀ s, Inv1 s → s rLoad ≠ 0 → s rZero = 0 →
      ∃ s' st, st ≤ divMod2Bound x + 11 ∧ BlockRuns body1 s s' st ∧ Inv1 s' ∧ s' rZero = 0 ∧
        (s' rLoad).size < (s rLoad).size := by
    intro s ⟨hsAgree, hsz, hs1, hsR, hsz_le, S, hsStk, hsBits, hsLen⟩ hnz _
    obtain ⟨u1, st1, hst1, hrun1, hq1, hr1, hoth1⟩ :=
      blockRuns_divMod2_load (p := p) (k := k) s hsz hs1
    have hrun2 := blockRuns_copy (k := regDim p k) rLoad rQuo
      (Fin.ne_of_val_ne (by simp [rLoad, rQuo])) u1
    let u2 := Function.update u1 rLoad (u1 rQuo)
    have hrun3 := blockRuns_setOne (k := regDim p k) rBit u2
    let u3 := Function.update u2 rBit 1
    have hrun4 := blockRuns_add (k := regDim p k) rBit rRem u3
    let u4 := Function.update u3 rBit (u3 rBit + u3 rRem)
    have hrun5 := blockRuns_mul4PushReg (k := regDim p k) rStk rTmp rBit
      (Fin.ne_of_val_ne (by simp [rStk, rTmp])) (Fin.ne_of_val_ne (by simp [rStk, rBit]))
      (Fin.ne_of_val_ne (by simp [rTmp, rBit])) u4
    let u5 := Function.update (Function.update u4 rTmp (2 * u4 rStk)) rStk (4 * u4 rStk + u4 rBit)
    have hrun := blockRuns_seq hrun1
      (blockRuns_seq hrun2 (blockRuns_seq hrun3 (blockRuns_seq hrun4 hrun5)))
    have hu1_stk : u1 rStk = s rStk :=
      hoth1 _ (Fin.ne_of_val_ne (by simp [rStk, rQuo])) (Fin.ne_of_val_ne (by simp [rStk, rRem]))
        (Fin.ne_of_val_ne (by simp [rStk, rPow])) (Fin.ne_of_val_ne (by simp [rStk, rHalf]))
        (Fin.ne_of_val_ne (by simp [rStk, rCmp]))
    have hu5_agree : AgreeExceptRight r u5 := by
      refine agreeExceptRight_trans hsAgree fun j _ hj => ?_
      have hns := nonScratch_ne_scratch hj
      have hu1_j : u1 j = s j := hoth1 j hns.1 hns.2.1 hns.2.2.1 hns.2.2.2.1 hns.2.2.2.2.1
      simp [u5, u4, u3, u2, hns.2.2.2.2.2.1, hns.2.2.2.2.2.2.2.2.1,
        hns.2.2.2.2.2.2.2.2.2.2, hns.2.2.2.2.2.2.2.2.2.1, hu1_j]
    have hu5_zero : u5 rZero = 0 :=
      (hu5_agree _ (Fin.ne_of_val_ne (by simp [rZero, rInRight])) nonScratch_fixed.1).trans hz
    have hu5_one : u5 rOne = 1 :=
      (hu5_agree _ (Fin.ne_of_val_ne (by simp [rOne, rInRight])) nonScratch_fixed.2.1).trans h1
    have hu5_right : u5 rInRight = evalSentStack4 (1 :: tail) := by
      have hu1_r : u1 rInRight = s rInRight :=
        hoth1 _ hne_right_ns.1 hne_right_ns.2.1 hne_right_ns.2.2.1
          hne_right_ns.2.2.2.1 hne_right_ns.2.2.2.2.1
      simp [u5, u4, u3, u2, hne_right_ns.2.2.2.2.2.1, hne_right_ns.2.2.2.2.2.2.2.2.1,
        hne_right_ns.2.2.2.2.2.2.2.2.2.2, hne_right_ns.2.2.2.2.2.2.2.2.2.1, hu1_r, hsR]
    have hne_load_tmp : rLoad (p := p) (k := k) ≠ rTmp :=
      Fin.ne_of_val_ne (by simp [rLoad, rTmp])
    have hne_load_bit : rLoad (p := p) (k := k) ≠ rBit :=
      Fin.ne_of_val_ne (by simp [rLoad, rBit])
    have hne_rem_bit : rRem (p := p) (k := k) ≠ rBit :=
      Fin.ne_of_val_ne (by simp [rRem, rBit])
    have hne_rem_load : rRem (p := p) (k := k) ≠ rLoad :=
      Fin.ne_of_val_ne (by simp [rRem, rLoad])
    have hne_stk_bit : rStk (p := p) (k := k) ≠ rBit :=
      Fin.ne_of_val_ne (by simp [rStk, rBit])
    have hu5_load : u5 rLoad = s rLoad / 2 := by
      simp only [u5, Function.update_of_ne hne_stk_load.symm, Function.update_of_ne hne_load_tmp,
        u4, Function.update_of_ne hne_load_bit, u3, u2, Function.update_self, hq1]
    have hu4_bit : u4 rBit = 1 + (s rLoad % 2) := by
      simp only [u4, Function.update_self, u3, Function.update_of_ne hne_rem_bit,
        u2, Function.update_of_ne hne_rem_load, hr1]
    have hu4_stk : u4 rStk = s rStk := by
      simp only [u4, Function.update_of_ne hne_stk_bit, u3, u2, Function.update_of_ne hne_stk_load,
        hu1_stk]
    have hu5_stk : u5 rStk = evalBitStack4 ((decide (s rLoad % 2 = 1)) :: S) := by
      simp only [u5, Function.update_self, hu4_stk, hu4_bit, hsStk, evalBitStack4_cons]
      rcases Nat.mod_two_eq_zero_or_one (s rLoad) with hm | hm <;> simp [hm]
    have hlt_sz : (u5 rLoad).size < (s rLoad).size := by
      rw [hu5_load]; exact size_div_two_lt (Nat.pos_of_ne_zero hnz)
    have hbits_next : ((decide (s rLoad % 2 = 1)) :: S).reverse ++ (u5 rLoad).bits = x.bits := by
      rw [hu5_load, List.reverse_cons, List.append_assoc, List.singleton_append,
        ← bits_cons_of_pos (Nat.pos_of_ne_zero hnz)]
      exact hsBits
    have hlen_next : ((decide (s rLoad % 2 = 1)) :: S).length + (u5 rLoad).size = x.size := by
      rw [List.length_cons, hu5_load]
      have hlt_div : (s rLoad / 2).size < (s rLoad).size :=
        size_div_two_lt (Nat.pos_of_ne_zero hnz)
      have hle2 : (s rLoad).size ≤ (s rLoad / 2).size + 1 := by
        refine Nat.size_le.mpr ?_
        have h1lt := Nat.lt_size_self (s rLoad / 2)
        rw [pow_succ']; omega
      omega
    have hbd1 : st1 + (2 + (1 + (1 + 7))) ≤ divMod2Bound x + 11 := by
      have := divMod2Bound_mono_size hsz_le
      omega
    refine ⟨u5, st1 + (2 + (1 + (1 + 7))), hbd1, hrun,
      ⟨hu5_agree, hu5_zero, hu5_one, hu5_right, by omega,
        decide (s rLoad % 2 = 1) :: S, hu5_stk, hbits_next, hlen_next⟩,
      hu5_zero, hlt_sz⟩
  obtain ⟨sMid, steps1, hsteps1, hRun1, hInvMid, hMidLoad, _⟩ :=
    blockRuns_whileNZ Inv1 (fun s => (s rLoad).size) (divMod2Bound x + 11) hwf1
      hstep1 hInv1_s3 hs3_zero
  rcases hInvMid with ⟨hmAgree, hmZero, hmOne, hmRight, _, S0, hmStk, hmBits, hmLen⟩
  rw [hMidLoad] at hmBits hmLen
  simp only [Nat.size_zero, Nat.add_zero] at hmLen
  have hmBits' : S0.reverse = x.bits := by
    simpa using hmBits
  -- Loop 2: pop `S0` from `rStk`, push framed bits onto `rInRight`
  let body2 : RMProgram (regDim p k) :=
    blockSeq (bDivMod4 rStk rQuo rRem rQ1 rR1 rPow rHalf rZero rOne rCmp)
      (blockSeq (bCopy rStk rQuo)
        (blockSeq (bMul4PushReg rInRight rTmp rRem) (bMul4PushConst rInRight rTmp rOne 2)))
  have hwf2 : BlockWF body2 :=
    blockWF_seq (blockWF_divMod4 _ _ _ _ _ _ _ _ _ _)
      (blockWF_seq (blockWF_copy _ _)
        (blockWF_seq (blockWF_mul4PushReg _ _ _) (blockWF_mul4PushConst _ _ _ _)))
  let B2 := 2 * divMod2Bound (4 ^ x.size) + 2 + 17
  let Inv2 (s : Fin (regDim p k + 1) → ℕ) : Prop :=
    AgreeExceptRight r s ∧ s rZero = 0 ∧ s rOne = 1 ∧
    ∃ S : List Bool, ∃ tail_cur : List ℕ,
      s rStk = evalBitStack4 S ∧ s rInRight = evalSentStack4 tail_cur ∧
      (S.reverse.flatMap fun b => [2, 1 + b.toNat]) ++ tail_cur =
        (frame x.bits).map (fun b => 1 + b.toNat) ++ tail ∧
      S.length ≤ x.size
  have hInv2_sMid : Inv2 sMid := by
    refine ⟨hmAgree, hmZero, hmOne, S0, 1 :: tail, hmStk, hmRight, ?_, hmLen.le⟩
    rw [hmBits', frame_bits_map]
  have hstep2 : ∀ s, Inv2 s → s rStk ≠ 0 → s rZero = 0 →
      ∃ s' st, st ≤ B2 ∧ BlockRuns body2 s s' st ∧ Inv2 s' ∧ s' rZero = 0 ∧
        (s' rStk).size < (s rStk).size := by
    intro s ⟨hsAgree, hsz, hs1, S, tail_cur, hsStk, hsR, hmap_eq, hSlen⟩ hnz _
    cases S with
    | nil => simp only [evalBitStack4_nil] at hsStk; exact (hnz hsStk).elim
    | cons b rest =>
      obtain ⟨v1, st1, hst1, hrun1, hq1, hr1, hoth1⟩ :=
        blockRuns_divMod4_std (p := p) (k := k) rStk
          (Fin.ne_of_val_ne (by simp [rStk, rQuo])) (Fin.ne_of_val_ne (by simp [rStk, rRem]))
          (Fin.ne_of_val_ne (by simp [rStk, rQ1])) (Fin.ne_of_val_ne (by simp [rStk, rR1]))
          (Fin.ne_of_val_ne (by simp [rStk, rPow])) (Fin.ne_of_val_ne (by simp [rStk, rHalf]))
          (Fin.ne_of_val_ne (by simp [rStk, rZero])) (Fin.ne_of_val_ne (by simp [rStk, rOne]))
          (Fin.ne_of_val_ne (by simp [rStk, rCmp])) s hsz hs1
      have hrun2 := blockRuns_copy (k := regDim p k) rStk rQuo
        (Fin.ne_of_val_ne (by simp [rStk, rQuo])) v1
      let v2 := Function.update v1 rStk (v1 rQuo)
      have hrun3 := blockRuns_mul4PushReg (k := regDim p k) rInRight rTmp rRem
        hne_right_ns.2.2.2.2.2.1 hne_right_ns.2.1
        (Fin.ne_of_val_ne (by simp [rTmp, rRem])) v2
      let v3 := Function.update (Function.update v2 rTmp (2 * v2 rInRight))
        rInRight (4 * v2 rInRight + v2 rRem)
      have hne_one_r : rOne (p := p) (k := k) ≠ rInRight :=
        Fin.ne_of_val_ne (by simp [rOne, rInRight])
      have hne_one_tmp : rOne (p := p) (k := k) ≠ rTmp :=
        Fin.ne_of_val_ne (by simp [rOne, rTmp])
      have hne_one_stk : rOne (p := p) (k := k) ≠ rStk :=
        Fin.ne_of_val_ne (by simp [rOne, rStk])
      have hne_stk_tmp : rStk (p := p) (k := k) ≠ rTmp :=
        Fin.ne_of_val_ne (by simp [rStk, rTmp])
      have hne_rem_stk : rRem (p := p) (k := k) ≠ rStk :=
        Fin.ne_of_val_ne (by simp [rRem, rStk])
      have hv3_one : v3 rOne = 1 := by
        have hv1_one : v1 rOne = 1 := by
          have := hoth1 rOne
            (Fin.ne_of_val_ne (by simp [rOne, rQuo])) (Fin.ne_of_val_ne (by simp [rOne, rRem]))
            (Fin.ne_of_val_ne (by simp [rOne, rQ1])) (Fin.ne_of_val_ne (by simp [rOne, rR1]))
            (Fin.ne_of_val_ne (by simp [rOne, rPow])) (Fin.ne_of_val_ne (by simp [rOne, rHalf]))
            (Fin.ne_of_val_ne (by simp [rOne, rCmp]))
          exact this.trans hs1
        simp [v3, v2, hne_one_r, hne_one_tmp, hne_one_stk, hv1_one]
      have hrun4 := blockRuns_mul4PushConst (k := regDim p k) rInRight rTmp rOne
        hne_right_ns.2.2.2.2.2.1 (Fin.ne_of_val_ne (by simp [rInRight, rOne]))
        (Fin.ne_of_val_ne (by simp [rTmp, rOne])) 2 v3 hv3_one
      let v4 := Function.update (Function.update v3 rTmp (2 * v3 rInRight))
        rInRight (4 * v3 rInRight + 2)
      have hrun := blockRuns_seq hrun1
        (blockRuns_seq hrun2 (blockRuns_seq hrun3 hrun4))
      have hv1_right : v1 rInRight = s rInRight :=
        hoth1 _ hne_right_ns.1 hne_right_ns.2.1 hne_right_ns.2.2.2.2.2.2.1
          hne_right_ns.2.2.2.2.2.2.2.1 hne_right_ns.2.2.1 hne_right_ns.2.2.2.1
          hne_right_ns.2.2.2.2.1
      have hv4_agree : AgreeExceptRight r v4 := by
        refine agreeExceptRight_trans hsAgree fun j hnr hj => ?_
        have hns := nonScratch_ne_scratch hj
        have hv1_j : v1 j = s j := hoth1 j hns.1 hns.2.1 hns.2.2.2.2.2.2.1
          hns.2.2.2.2.2.2.2.1 hns.2.2.1 hns.2.2.2.1 hns.2.2.2.2.1
        simp [v4, v3, v2, hnr, hns.2.2.2.2.2.1, hns.2.2.2.2.2.2.2.2.1, hv1_j]
      have hv4_zero : v4 rZero = 0 :=
        (hv4_agree _ (Fin.ne_of_val_ne (by simp [rZero, rInRight])) nonScratch_fixed.1).trans hz
      have hv4_one : v4 rOne = 1 :=
        (hv4_agree _ (Fin.ne_of_val_ne (by simp [rOne, rInRight])) nonScratch_fixed.2.1).trans h1
      have hdiv4 : s rStk / 4 = evalBitStack4 rest ∧ s rStk % 4 = 1 + b.toNat := by
        rw [hsStk, evalBitStack4_cons]
        have hb : 1 + b.toNat < 4 := by cases b <;> decide
        omega
      have hv4_stk : v4 rStk = evalBitStack4 rest := by
        simp [v4, v3, v2, hne_stk_r, hne_stk_tmp, hq1, hdiv4.1]
      have hv4_right : v4 rInRight = evalSentStack4 (2 :: (1 + b.toNat) :: tail_cur) := by
        have hv2_r : v2 rInRight = evalSentStack4 tail_cur := by
          simp [v2, hne_stk_r.symm, hv1_right, hsR]
        have hv2_rem : v2 rRem = 1 + b.toNat := by
          simp [v2, hne_rem_stk, hr1, hdiv4.2]
        have hv3_r : v3 rInRight = evalSentStack4 ((1 + b.toNat) :: tail_cur) := by
          simp [v3, hv2_r, hv2_rem, evalSentStack4_cons]
        simp [v4, hv3_r, evalSentStack4_cons]
      have hmap_next :
          (rest.reverse.flatMap fun d => [2, 1 + d.toNat]) ++ (2 :: (1 + b.toNat) :: tail_cur) =
          (frame x.bits).map (fun d => 1 + d.toNat) ++ tail := by
        rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
          at hmap_eq
        exact hmap_eq
      have hbd2 : st1 + (2 + (7 + (6 + 2))) ≤ B2 := by
        have hstk_le : s rStk ≤ 4 ^ x.size := by
          rw [hsStk]
          have h1 := (evalBitStack4_lt_pow (b :: rest)).le
          have h2 : 4 ^ (b :: rest).length ≤ 4 ^ x.size := Nat.pow_le_pow_right (by omega) hSlen
          exact h1.trans h2
        have hm := divMod2Bound_mono_size (Nat.size_le_size hstk_le)
        dsimp only [B2]; omega
      have hlt_stk : (v4 rStk).size < (s rStk).size := by
        rw [hv4_stk, hsStk]; exact evalBitStack4_div4_size_lt b rest
      refine ⟨v4, st1 + (2 + (7 + (6 + 2))), hbd2, hrun,
        ⟨hv4_agree, hv4_zero, hv4_one, rest, 2 :: (1 + b.toNat) :: tail_cur,
          hv4_stk, hv4_right, hmap_next, by simp only [List.length_cons] at hSlen; omega⟩,
        hv4_zero, hlt_stk⟩
  obtain ⟨r_end, steps2, hsteps2, hRun2, hInvEnd, hEndStk, _⟩ :=
    blockRuns_whileNZ Inv2 (fun s => (s rStk).size) B2 hwf2 hstep2 hInv2_sMid hmZero
  rcases hInvEnd with ⟨heAgree, _, _, Sf, tail_f, heStk, heRight, heMap, _⟩
  rw [hEndStk] at heStk
  obtain rfl := (evalBitStack4_eq_zero_iff Sf).mp heStk.symm
  simp only [List.reverse_nil, List.flatMap_nil, List.nil_append] at heMap
  rw [heMap] at heRight
  have hFinal := blockRuns_seq hrp1 (blockRuns_seq hrp2 (blockRuns_seq hrp3
    (blockRuns_seq hRun1 hRun2)))
  have hsteps_total : (6 + 1) + (2 + (1 + (steps1 + steps2))) ≤ (x.size + 1) ^ 3 * 500 := by
    have h4pow : (4 ^ x.size).size = 2 * x.size + 1 := by
      have : 4 ^ x.size = 2 ^ (2 * x.size) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      rw [this, Nat.size_pow]
    have hB2_bd : B2 ≤ 72 * x.size ^ 2 + 140 * x.size + 85 := by
      dsimp only [B2]
      rw [divMod2Bound_eq, h4pow]
      have hsq : (2 * x.size + 1) * ((2 * x.size + 1) * 9 + 17) =
          36 * x.size ^ 2 + 70 * x.size + 26 := by ring
      omega
    have hdiv_x : divMod2Bound x = 9 * x.size ^ 2 + 17 * x.size + 7 := by
      rw [divMod2Bound_eq]; ring
    have hs3_sz : (s3 rLoad).size = x.size := by rw [hs3_load]
    have hsm_sz : (sMid rStk).size ≤ 2 * x.size := by
      rw [hmStk]
      refine Nat.size_le.mpr ?_
      have h1 := evalBitStack4_lt_pow S0
      have h2 : 4 ^ S0.length = 2 ^ (2 * S0.length) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      rw [h2, hmLen] at h1
      exact h1
    have hst1 : steps1 ≤ x.size * (9 * x.size ^ 2 + 17 * x.size + 20) + 1 := by
      rw [hs3_sz, hdiv_x] at hsteps1
      omega
    have hst2 : steps2 ≤ (2 * x.size) * (72 * x.size ^ 2 + 140 * x.size + 87) + 1 := by
      have hmul : (sMid rStk).size * (B2 + 2) ≤
          (2 * x.size) * (72 * x.size ^ 2 + 140 * x.size + 87) :=
        Nat.mul_le_mul hsm_sz (by omega)
      omega
    have hpoly1 : x.size * (9 * x.size ^ 2 + 17 * x.size + 20) =
        9 * x.size ^ 3 + 17 * x.size ^ 2 + 20 * x.size := by ring
    have hpoly2 : (2 * x.size) * (72 * x.size ^ 2 + 140 * x.size + 87) =
        144 * x.size ^ 3 + 280 * x.size ^ 2 + 174 * x.size := by ring
    have hpoly3 : (x.size + 1) ^ 3 * 500 =
        500 * x.size ^ 3 + 1500 * x.size ^ 2 + 1500 * x.size + 500 := by ring
    omega
  exact ⟨r_end, _, hsteps_total, hFinal, heRight, heAgree⟩

private def bLoadList {p k : ℕ} : List (Fin p) → RMProgram (regDim p k)
  | [] => []
  | j :: rest => blockSeq (bLoadList rest) (bPushFrameReg (rIn j))

private theorem blockWF_loadList {p k : ℕ} (indices : List (Fin p)) :
    BlockWF (bLoadList (p := p) (k := k) indices) := by
  induction indices with
  | nil => exact blockWF_empty
  | cons j rest ih =>
    exact blockWF_seq ih (blockWF_pushFrameReg (rIn j))

private theorem blockRuns_loadList {p k : ℕ} (indices : List (Fin p))
    (r : Fin (regDim p k + 1) → ℕ) (hz : r rZero = 0) (h1 : r rOne = 1)
    (hright : r rInRight = evalSentStack4 [0]) :
    ∃ r_end steps,
      steps ≤ indices.foldr (fun j acc => acc + ((r (rIn j)).size + 1) ^ 3 * 500) 0 ∧
      BlockRuns (bLoadList (p := p) (k := k) indices) r r_end steps ∧
      r_end rInRight = evalSentStack4
        ((indices.flatMap fun j => frame (r (rIn j)).bits).map (fun b => 1 + b.toNat) ++ [0]) ∧
      AgreeExceptRight r r_end := by
  induction indices with
  | nil =>
    refine ⟨r, 0, le_rfl, blockRuns_empty r, ?_, fun _ _ _ => rfl⟩
    simpa using hright
  | cons j rest ih =>
    obtain ⟨r₁, st₁, hst₁, hrun₁, hr₁R, hagree₁⟩ := ih
    have hr₁z : r₁ rZero = 0 :=
      (hagree₁ _ (Fin.ne_of_val_ne (by simp [rZero, rInRight])) nonScratch_fixed.1).trans hz
    have hr₁1 : r₁ rOne = 1 :=
      (hagree₁ _ (Fin.ne_of_val_ne (by simp [rOne, rInRight])) nonScratch_fixed.2.1).trans h1
    have hr₁_in : r₁ (rIn j) = r (rIn j) :=
      hagree₁ _ (Fin.ne_of_val_ne (by simp [rIn, rInRight]; omega)) (nonScratch_in j)
    obtain ⟨r₂, st₂, hst₂, hrun₂, hr₂R, hagree₂⟩ :=
      blockRuns_pushFrameReg (p := p) (k := k) (rIn j) (by simp [rIn]; omega)
        ((rest.flatMap fun i => frame (r (rIn i)).bits).map (fun b => 1 + b.toNat) ++ [0])
        r₁ hr₁z hr₁1 hr₁R
    rw [hr₁_in] at hst₂ hr₂R
    refine ⟨r₂, st₁ +
      st₂, ?_, blockRuns_seq hrun₁ hrun₂, ?_, agreeExceptRight_trans hagree₁ hagree₂⟩
    · simp only [List.foldr_cons]; omega
    · rw [hr₂R, List.flatMap_cons, List.map_append, List.append_assoc]

private def bInitHeader {p k : ℕ} (q0Idx : ℕ) : RMProgram (regDim p k) :=
  blockSeq (bSetOne rOne)
    (blockSeq (bSetOne rOutPow)
      (blockSeq (bSetConst rState rOne (q0Idx + 1))
        (blockSeq (bSetConst rInLeft rOne 12) (bSetConst rInRight rOne 12))))

/-- Register machine block loading `encPi encNat y` onto the simulated input tape. -/
noncomputable def bLoadInput {p k : ℕ} {State : Type*} [Fintype State]
    (e : State ≃ Fin (Fintype.card State)) (q₀ : State) : RMProgram (regDim p k) :=
  let indices := (List.finRange (Fintype.card (Fin p))).map
    (fun i => (Fintype.equivFin (Fin p)).symm i)
  blockSeq (bInitHeader (e q₀).val)
    (blockSeq (bLoadList indices)
      (blockSeq (bDivMod4 rInRight rQuo rRem rQ1 rR1 rPow rHalf rZero rOne rCmp)
        (blockSeq (bCopy rInRight rQuo) (bCopy rInHead rRem))))

/-- Well-formedness of `bLoadInput`. -/
theorem blockWF_loadInput {p k : ℕ} {State : Type*} [Fintype State]
    (e : State ≃ Fin (Fintype.card State)) (q₀ : State) :
    BlockWF (bLoadInput (p := p) (k := k) e q₀) :=
  blockWF_seq
    (blockWF_seq (blockWF_setOne _)
      (blockWF_seq (blockWF_setOne _)
        (blockWF_seq (blockWF_setConst _ _ _)
          (blockWF_seq (blockWF_setConst _ _ _) (blockWF_setConst _ _ _)))))
    (blockWF_seq (blockWF_loadList _)
      (blockWF_seq (blockWF_divMod4 _ _ _ _ _ _ _ _ _ _)
        (blockWF_seq (blockWF_copy _ _) (blockWF_copy _ _))))

private theorem list_ofFn_eq_map_finRange {n : ℕ} {α : Type*} (f : Fin n → α) :
    List.ofFn f = (List.finRange n).map f := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp

/-- Correctness and cubic bit-length step bound for `bLoadInput`. -/
theorem blockRuns_loadInput {p k : ℕ} {State : Type*} [Fintype State]
    (e : State ≃ Fin (Fintype.card State)) (tm : MultiTapeTM k Bool State) (y : Fin p → ℕ) :
    ∃ r_end steps,
      steps ≤ (e tm.q₀).val + 50 +
        (∑ j : Fin p, ((y j).size + 1) ^ 3 * 500) +
        (2 * divMod2Bound (4 ^ ((encPi encNat y).length + 2)) + 10) ∧
      BlockRuns (bLoadInput (p := p) (k := k) e tm.q₀)
        (rmInit (k := regDim p k) y).regs r_end steps ∧
      CfgInv (p := p) e tm (Cfg.init tm.q₀ (encPi encNat y)) r_end := by
  let r₀ : Fin (regDim p k + 1) → ℕ := (rmInit (k := regDim p k) y).regs
  have hInitZero : ∀ j : Fin (regDim p k + 1), j.val = 0 ∨ p + 1 ≤ j.val → r₀ j = 0 :=
    fun j hj => rmInit_regs_zero y j hj
  have h1 := blockRuns_setOne (k := regDim p k) rOne r₀
  let s1 := Function.update r₀ rOne 1
  have h2 := blockRuns_setOne (k := regDim p k) rOutPow s1
  let s2 := Function.update s1 rOutPow 1
  have hne_1_op : rOne (p := p) (k := k) ≠ rOutPow :=
    Fin.ne_of_val_ne (by simp [rOne, rOutPow])
  have hne_1_st : rOne (p := p) (k := k) ≠ rState :=
    Fin.ne_of_val_ne (by simp [rOne, rState])
  have hne_1_il : rOne (p := p) (k := k) ≠ rInLeft :=
    Fin.ne_of_val_ne (by simp [rOne, rInLeft])
  have h3 := blockRuns_setConst (k := regDim p k) rState rOne hne_1_st.symm ((e tm.q₀).val + 1) s2
    (by simp only [s2, Function.update_of_ne hne_1_op, s1, Function.update_self])
  let s3 := Function.update s2 rState ((e tm.q₀).val + 1)
  have h4 := blockRuns_setConst (k := regDim p k) rInLeft rOne hne_1_il.symm 12 s3
    (by simp only [s3, Function.update_of_ne hne_1_st, s2, Function.update_of_ne hne_1_op,
      s1, Function.update_self])
  let s4 := Function.update s3 rInLeft 12
  have h5 := blockRuns_setConst (k := regDim p k) rInRight rOne
    (Fin.ne_of_val_ne (by simp [rInRight, rOne])) 12 s4
    (by simp only [s4, Function.update_of_ne hne_1_il, s3, Function.update_of_ne hne_1_st,
      s2, Function.update_of_ne hne_1_op, s1, Function.update_self])
  let s5 := Function.update s4 rInRight 12
  have hs5_run := blockRuns_seq h1 (blockRuns_seq h2 (blockRuns_seq h3 (blockRuns_seq h4 h5)))
  have hs5_zero : s5 rZero = 0 := by
    have hzr : rZero (p := p) (k := k) ≠ rInRight := Fin.ne_of_val_ne (by simp [rZero, rInRight])
    have hzl : rZero (p := p) (k := k) ≠ rInLeft := Fin.ne_of_val_ne (by simp [rZero, rInLeft])
    have hzs : rZero (p := p) (k := k) ≠ rState := Fin.ne_of_val_ne (by simp [rZero, rState])
    have hzp : rZero (p := p) (k := k) ≠ rOutPow := Fin.ne_of_val_ne (by simp [rZero, rOutPow])
    have hz1 : rZero (p := p) (k := k) ≠ rOne := Fin.ne_of_val_ne (by simp [rZero, rOne])
    simp only [s5, s4, s3, s2, s1, Function.update_of_ne hzr, Function.update_of_ne hzl,
      Function.update_of_ne hzs, Function.update_of_ne hzp, Function.update_of_ne hz1]
    have hz0 : p + 1 ≤ (rZero (p := p) (k := k)).val := by simp [rZero]
    exact hInitZero rZero (Or.inr hz0)
  have hs5_one : s5 rOne = 1 := by
    have h1r : rOne (p := p) (k := k) ≠ rInRight := Fin.ne_of_val_ne (by simp [rOne, rInRight])
    change Function.update s4 rInRight 12 rOne = 1
    rw [Function.update_of_ne h1r]
    change Function.update s3 rInLeft 12 rOne = 1
    rw [Function.update_of_ne hne_1_il]
    change Function.update s2 rState ((e tm.q₀).val + 1) rOne = 1
    rw [Function.update_of_ne hne_1_st]
    change Function.update s1 rOutPow 1 rOne = 1
    rw [Function.update_of_ne hne_1_op]
    exact Function.update_self rOne 1 r₀
  have hs5_right : s5 rInRight = evalSentStack4 [0] := by simp [s5, evalSentStack4_cons]
  have hs5_in : ∀ j : Fin p, s5 (rIn j) = y j := by
    intro j
    have hinit : r₀ (rIn j) = y j :=
      rmInit_regs_in (k := regDim p k) y j (by dsimp [regDim]; omega)
    have hjr : rIn (p := p) (k := k) j ≠ rInRight :=
      Fin.ne_of_val_ne (by simp [rIn, rInRight]; omega)
    have hjl : rIn (p := p) (k := k) j ≠ rInLeft :=
      Fin.ne_of_val_ne (by simp [rIn, rInLeft]; omega)
    have hjs : rIn (p := p) (k := k) j ≠ rState :=
      Fin.ne_of_val_ne (by simp [rIn, rState]; omega)
    have hjp : rIn (p := p) (k := k) j ≠ rOutPow :=
      Fin.ne_of_val_ne (by simp [rIn, rOutPow]; omega)
    have hj1 : rIn (p := p) (k := k) j ≠ rOne :=
      Fin.ne_of_val_ne (by simp [rIn, rOne]; omega)
    simp only [s5, s4, s3, s2, s1, Function.update_of_ne hjr, Function.update_of_ne hjl,
      Function.update_of_ne hjs, Function.update_of_ne hjp, Function.update_of_ne hj1]
    exact hinit
  let π := fun i : Fin (Fintype.card (Fin p)) => (Fintype.equivFin (Fin p)).symm i
  let indices := (List.finRange (Fintype.card (Fin p))).map π
  obtain ⟨rMid, stLoad, hstLoad, hRunLoad, hMidR, hMidAgree⟩ :=
    blockRuns_loadList (p := p) (k := k) indices s5 hs5_zero hs5_one hs5_right
  have hMidZ : rMid rZero = 0 :=
    (hMidAgree _ (Fin.ne_of_val_ne (by simp [rZero, rInRight])) nonScratch_fixed.1).trans hs5_zero
  have hMid1 : rMid rOne = 1 :=
    (hMidAgree _ (Fin.ne_of_val_ne (by simp [rOne, rInRight])) nonScratch_fixed.2.1).trans hs5_one
  have hMidR_eq : rMid rInRight = evalSentStack4 (inRightList (encPi encNat y) 0) := by
    have hfm : ∀ L : List (Fin p), (∀ j ∈ L, s5 (rIn j) = y j) →
        L.flatMap (fun j => frame (s5 (rIn j)).bits) = L.flatMap (fun j => frame (y j).bits) := by
      intro L hL; induction L with
      | nil => rfl
      | cons a t ih => simp [hL a (by simp), ih fun j hj => hL j (by simp [hj])]
    have henc : (encList encNat) ((List.finRange (Fintype.card (Fin p))).map fun i => y (π i)) =
        (List.finRange (Fintype.card (Fin p))).flatMap fun a => frame (y (π a)).bits := by
      change List.flatMap (frame ∘ ⇑encNat)
          ((List.finRange (Fintype.card (Fin p))).map fun i => y (π i)) = _
      rw [List.flatMap_map]
      simp only [Function.comp_apply, encNat_apply]
    rw [hMidR, inRightList_zero_eq_map, encPi_apply, list_ofFn_eq_map_finRange,
      hfm _ fun j _ => hs5_in j]
    change evalSentStack4 (List.map (fun b => 1 + b.toNat)
        (indices.flatMap fun j => frame (y j).bits) ++ [0]) = _
    rw [show indices.flatMap (fun j => frame (y j).bits) =
        (encList encNat) ((List.finRange (Fintype.card (Fin p))).map fun i => y (π i)) by
      rw [henc]; simp only [indices, List.flatMap_map]]
  obtain ⟨u1, stPop, hstPop, hrunPop, hqPop, hrPop, hothPop⟩ :=
    blockRuns_divMod4_std (p := p) (k := k) rInRight
      (Fin.ne_of_val_ne (by simp [rInRight, rQuo])) (Fin.ne_of_val_ne (by simp [rInRight, rRem]))
      (Fin.ne_of_val_ne (by simp [rInRight, rQ1])) (Fin.ne_of_val_ne (by simp [rInRight, rR1]))
      (Fin.ne_of_val_ne (by simp [rInRight, rPow])) (Fin.ne_of_val_ne (by simp [rInRight, rHalf]))
      (Fin.ne_of_val_ne (by simp [rInRight, rZero])) (Fin.ne_of_val_ne (by simp [rInRight, rOne]))
      (Fin.ne_of_val_ne (by simp [rInRight, rCmp])) rMid hMidZ hMid1
  have hrunCopyR := blockRuns_copy (k := regDim p k) rInRight rQuo
    (Fin.ne_of_val_ne (by simp [rInRight, rQuo])) u1
  let u2 := Function.update u1 rInRight (u1 rQuo)
  have hrunCopyH := blockRuns_copy (k := regDim p k) rInHead rRem
    (Fin.ne_of_val_ne (by simp [rInHead, rRem])) u2
  let r_end := Function.update u2 rInHead (u2 rRem)
  have hFullRun := blockRuns_seq hs5_run
    (blockRuns_seq hRunLoad (blockRuns_seq hrunPop (blockRuns_seq hrunCopyR hrunCopyH)))
  -- Prove `r_end` satisfies `CfgInv`:
  have hpop0 : (inRightList (encPi encNat y) 0) =
      symCode (Cfg.init (k := k) tm.q₀ (encPi encNat y)).inputSymbol ::
        inRightList (encPi encNat y) 1 := by
    have hp0 : (1 : Fin ((encPi encNat y).length + 2)).val ≠ 0 := by simp
    have hinv := inRightList_moveLeft (encPi encNat y) (pos := ⟨1, by omega⟩) hp0
    simp only [Nat.sub_self] at hinv
    rw [hinv, inputSymbol_eq_inSymAt]
    rfl
  have hdiv_end : rMid rInRight / 4 = evalSentStack4 (inRightList (encPi encNat y) 1) ∧
      rMid rInRight % 4 = symCode (Cfg.init (k := k) tm.q₀ (encPi encNat y)).inputSymbol := by
    rw [hMidR_eq, hpop0, evalSentStack4_cons]
    have hlt : symCode (Cfg.init (k := k) tm.q₀ (encPi encNat y)).inputSymbol < 4 :=
      lt_trans (symCode_lt _) (by decide)
    omega
  have hu_agree : ∀ j : Fin (regDim p k + 1),
      j ≠ rInRight → j ≠ rInHead → NonScratch (p := p) (k := k) j → r_end j = s5 j := by
    intro j hnr hnh hj
    have hns := nonScratch_ne_scratch hj
    have hu1_j : u1 j = rMid j :=
      hothPop j hns.1 hns.2.1 hns.2.2.2.2.2.2.1 hns.2.2.2.2.2.2.2.1
        hns.2.2.1 hns.2.2.2.1 hns.2.2.2.2.1
    have hrMid_j : rMid j = s5 j := hMidAgree j hnr hj
    simp [r_end, u2, hnh, hnr, hu1_j, hrMid_j]
  have hs5_work : ∀ j : Fin (regDim p k + 1), p + 19 ≤ j.val → s5 j = 0 := by
    intro j hj
    have h1' : j ≠ rOne := Fin.ne_of_val_ne (by simp [rOne]; omega)
    have h2' : j ≠ rOutPow := Fin.ne_of_val_ne (by simp [rOutPow]; omega)
    have h3' : j ≠ rState := Fin.ne_of_val_ne (by simp [rState]; omega)
    have h4' : j ≠ rInLeft := Fin.ne_of_val_ne (by simp [rInLeft]; omega)
    have h5' : j ≠ rInRight := Fin.ne_of_val_ne (by simp [rInRight]; omega)
    simp [s5, s4, s3, s2, s1, h5', h4', h3', h2', h1', hInitZero j (Or.inr (by omega))]
  have hCfgInv : CfgInv (p := p) e tm (Cfg.init tm.q₀ (encPi encNat y)) r_end := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · rw [hu_agree _ (Fin.ne_of_val_ne (by simp [rZero, rInRight]))
        (Fin.ne_of_val_ne (by simp [rZero, rInHead])) nonScratch_fixed.1, hs5_zero]
    · rw [hu_agree _ (Fin.ne_of_val_ne (by simp [rOne, rInRight]))
        (Fin.ne_of_val_ne (by simp [rOne, rInHead])) nonScratch_fixed.2.1, hs5_one]
    · rw [hu_agree _ (Fin.ne_of_val_ne (by simp [rState, rInRight]))
        (Fin.ne_of_val_ne (by simp [rState, rInHead])) nonScratch_fixed.2.2.1]
      simp [s5, s4, s3, Fin.ne_of_val_ne, rState, rInRight, rInLeft]
    · rw [hu_agree _ (Fin.ne_of_val_ne (by simp [rOut, rInRight]))
        (Fin.ne_of_val_ne (by simp [rOut, rInHead])) nonScratch_fixed.2.2.2.1]
      have ho_ir : rOut (p := p) (k := k) ≠ rInRight := Fin.ne_of_val_ne (by simp [rOut, rInRight])
      have ho_il : rOut (p := p) (k := k) ≠ rInLeft := Fin.ne_of_val_ne (by simp [rOut, rInLeft])
      have ho_st : rOut (p := p) (k := k) ≠ rState := Fin.ne_of_val_ne (by simp [rOut, rState])
      have ho_op : rOut (p := p) (k := k) ≠ rOutPow := Fin.ne_of_val_ne (by simp [rOut, rOutPow])
      have ho_1 : rOut (p := p) (k := k) ≠ rOne := Fin.ne_of_val_ne (by simp [rOut, rOne])
      simp only [s5, s4, s3, s2, s1, Function.update_of_ne ho_ir, Function.update_of_ne ho_il,
        Function.update_of_ne ho_st, Function.update_of_ne ho_op, Function.update_of_ne ho_1]
      have hrOut_0 : (rOut (p := p) (k := k)).val = 0 := rfl
      exact hInitZero rOut (Or.inl hrOut_0)
    · rw [hu_agree _ (Fin.ne_of_val_ne (by simp [rOutPow, rInRight]))
        (Fin.ne_of_val_ne (by simp [rOutPow, rInHead])) nonScratch_fixed.2.2.2.2.1]
      have hop_ir : rOutPow (p := p) (k := k) ≠ rInRight :=
        Fin.ne_of_val_ne (by simp [rOutPow, rInRight])
      have hop_il : rOutPow (p := p) (k := k) ≠ rInLeft :=
        Fin.ne_of_val_ne (by simp [rOutPow, rInLeft])
      have hop_st : rOutPow (p := p) (k := k) ≠ rState :=
        Fin.ne_of_val_ne (by simp [rOutPow, rState])
      simp [s5, s4, s3, s2, hop_ir, hop_il, hop_st]
    · have hrem_ir : rRem (p := p) (k := k) ≠ rInRight :=
        Fin.ne_of_val_ne (by simp [rRem, rInRight])
      simp only [r_end, Function.update_self, u2, Function.update_of_ne hrem_ir]
      rw [hrPop, hdiv_end.2]
    · have hil_ir : rInLeft (p := p) (k := k) ≠ rInRight :=
        Fin.ne_of_val_ne (by simp [rInLeft, rInRight])
      have hil_ih : rInLeft (p := p) (k := k) ≠ rInHead :=
        Fin.ne_of_val_ne (by simp [rInLeft, rInHead])
      rw [hu_agree rInLeft hil_ir hil_ih nonScratch_fixed.2.2.2.2.2.1]
      have hin1 : (Cfg.init (k := k) tm.q₀ (encPi encNat y)).inputPos.val = 1 := by
        simp [Cfg.init]
      rw [hin1]
      simp [s5, s4, hil_ir, inLeftList, inSymAt, evalSentStack4_cons, symCode]
    · have hin1 : (Cfg.init (k := k) tm.q₀ (encPi encNat y)).inputPos.val = 1 := by
        simp [Cfg.init]
      rw [hin1]
      have hir_ih : rInRight (p := p) (k := k) ≠ rInHead :=
        Fin.ne_of_val_ne (by simp [rInRight, rInHead])
      change Function.update u2 rInHead (u2 rRem) rInRight = _
      rw [Function.update_of_ne hir_ih]
      change Function.update u1 rInRight (u1 rQuo) rInRight = _
      rw [Function.update_self, hqPop, hdiv_end.1]
    · rw [hu_agree _ (Fin.ne_of_val_ne (by simp [wHead, rInRight]; omega))
        (Fin.ne_of_val_ne (by simp [wHead, rInHead]; omega)) (nonScratch_work i).2.1]
      have hw0 : s5 (wHead i) = 0 := hs5_work _ (by dsimp [wHead]; omega)
      simp [hw0, Cfg.workTapeSymbols, symCode]
    · rw [hu_agree _ (Fin.ne_of_val_ne (by simp [wLeft, rInRight]; omega))
        (Fin.ne_of_val_ne (by simp [wLeft, rInHead]; omega)) (nonScratch_work i).1]
      have hw0 : s5 (wLeft i) = 0 := hs5_work _ (by dsimp [wLeft]; omega)
      rw [hw0]; exact workSideOK_zero _ _
    · rw [hu_agree _ (Fin.ne_of_val_ne (by simp [wRight, rInRight]; omega))
        (Fin.ne_of_val_ne (by simp [wRight, rInHead]; omega)) (nonScratch_work i).2.2]
      have hw0 : s5 (wRight i) = 0 := hs5_work _ (by dsimp [wRight]; omega)
      rw [hw0]; exact workSideOK_zero _ _
  -- Bound the step count cleanly:
  have hfold_eq : indices.foldr (fun j acc => acc + ((s5 (rIn j)).size + 1) ^ 3 * 500) 0 =
      ∑ j : Fin p, ((y j).size + 1) ^ 3 * 500 := by
    have hmap : indices.map (fun j => ((s5 (rIn j)).size + 1) ^ 3 * 500) =
        (List.finRange (Fintype.card (Fin p))).map
          (fun i => ((y (π i)).size + 1) ^ 3 * 500) := by
      simp [indices, hs5_in]
    have hfold_sum : ∀ (L : List (Fin p)) (f : Fin p → ℕ),
        L.foldr (fun j acc => acc + f j) 0 = (L.map f).sum := by
      intro L f; induction L with | nil => rfl | cons a t ih => simp [ih, Nat.add_comm]
    rw [hfold_sum, hmap, ← list_ofFn_eq_map_finRange, List.sum_ofFn]
    exact Fintype.sum_equiv (Fintype.equivFin (Fin p)).symm _ _ fun _ => rfl
  have hMidR_lt : rMid rInRight < 4 ^ ((encPi encNat y).length + 2) := by
    rw [hMidR_eq]
    exact evalSentStack4_inRight_lt (encPi encNat y) (pos := 0)
  have hpop_bd := divMod2Bound_mono_size (Nat.size_le_size hMidR_lt.le)
  refine ⟨r_end, _, ?_, hFullRun, hCfgInv⟩
  omega

end TMSimInternal

end Papers.lipics_mfcs_2019_23
