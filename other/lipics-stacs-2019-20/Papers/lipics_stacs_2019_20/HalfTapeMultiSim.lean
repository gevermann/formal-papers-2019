module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Cook and Turlough Neary,
   "Average-Case Completeness in Tag Systems", lipics-stacs-2019-20, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.20. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_20.BlockTapeSimProof
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
public import Mathlib.Data.Nat.Bits
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Tape Verifier to `HalfTapeNTM` Compiler

Given any deterministic multi-tape Turing machine `tm : Turing.MultiTapeTM k Bool State` with
finite state type `State`, this module constructs a `HalfTapeNTM` `multiSimH tm` that, on raw
binary input `u : List Bool`:
1. Deterministically parses an LSB-first framed length prefix `m` and reads `m` bits
   `z = extractZ u` from `u`, placing `frame z` onto the simulated input track (on
   `u = frame z.length.bits ++ z`, `extractZ u = z`).
2. Nondeterministically guesses an arbitrary witness `v : List Bool` directly after `frame z`,
   forming the simulated input `frame z ++ v`.
3. Deterministically simulates `tm` on `frame z ++ v` in linear-per-step sweeps, halting iff `tm`
   halts with output `[true]` (and looping forever otherwise).

Combining this with `halfToBinaryNTM` yields an unconditional single-tape binary NTM compiler
preserving longevity guards.
-/

public section
namespace Papers.lipics_stacs_2019_20
open Turing Turing.MultiTapeTM

/-! ## 1. Deterministic Paths for `HalfTapeNTM` -/

/-- A deterministic `t`-step path of a `HalfTapeNTM` `H` on input `u`. -/
inductive HalfDetPath {Q Γ : Type} (H : HalfTapeNTM Q Γ) (u : List Bool) :
    ℕ → HalfCfg Q Γ → HalfCfg Q Γ → Prop
  | zero (c : HalfCfg Q Γ) : HalfDetPath H u 0 c c
  | step {t : ℕ} {c₁ c₂ c₃ : HalfCfg Q Γ}
      (hstep : H.Step u c₁ c₂)
      (huniq : ∀ c', H.Step u c₁ c' → c' = c₂)
      (hrest : HalfDetPath H u t c₂ c₃) :
      HalfDetPath H u (t + 1) c₁ c₃
theorem HalfDetPath.trans {Q Γ : Type} {H : HalfTapeNTM Q Γ} {u : List Bool} {t₁ t₂ : ℕ}
    {c₁ c₂ c₃ : HalfCfg Q Γ}
    (h₁ : HalfDetPath H u t₁ c₁ c₂) (h₂ : HalfDetPath H u t₂ c₂ c₃) :
    HalfDetPath H u (t₁ + t₂) c₁ c₃ := by
  induction h₁ with
  | zero _ => simpa using h₂
  | step hs hu _ ih => rw [Nat.add_right_comm]; exact .step hs hu (ih h₂)
theorem HalfDetPath.toReachesIn {Q Γ : Type} {H : HalfTapeNTM Q Γ} {u : List Bool} {t : ℕ}
    {c₁ c₂ : HalfCfg Q Γ} (h : HalfDetPath H u t c₁ c₂) : H.ReachesIn u t c₁ c₂ := by
  induction h with
  | zero c => exact .zero c
  | step hs _ _ ih => exact .step hs ih
theorem HalfDetPath.single {Q Γ : Type} {H : HalfTapeNTM Q Γ} {u : List Bool}
    {q : Q} {cells : List Γ} {head rawPos : ℕ} {act : HalfAction Q Γ}
    (hhead : head < cells.length)
    (htr : H.tr q (cells.getD head H.blank) = [act]) :
    HalfDetPath H u 1 ⟨some q, cells, head, rawPos⟩
      (act.apply H u ⟨some q, cells, head, rawPos⟩) := by
  refine .step (HalfTapeNTM.Step.mk hhead (htr ▸ List.mem_singleton_self _)) ?_ (.zero _)
  intro c' hst
  cases hst with
  | mk _ hmem =>
    rw [htr, List.mem_singleton] at hmem
    subst hmem
    rfl
theorem HalfDetPath.split_halting {Q Γ : Type} {H : HalfTapeNTM Q Γ} {u : List Bool}
    {t s : ℕ} {c₁ c₂ c_end : HalfCfg Q Γ}
    (hdet : HalfDetPath H u t c₁ c₂)
    (hR : H.ReachesIn u s c₁ c_end)
    (hst : c_end.state = none) :
    t ≤ s ∧ H.ReachesIn u (s - t) c₂ c_end := by
  induction hdet generalizing s with
  | zero _ => exact ⟨Nat.zero_le _, by simpa using hR⟩
  | step hs hu _ ih =>
    cases hR with
    | zero =>
      cases hs
      simp at hst
    | @step s' _ c_mid _ hstep hrest =>
      have hmid := hu c_mid hstep
      subst hmid
      obtain ⟨hle, hrem⟩ := ih hrest
      exact ⟨Nat.succ_le_succ hle, by simpa [Nat.succ_sub_succ] using hrem⟩
theorem HalfTapeNTM.step_iff {Q Γ : Type} {H : HalfTapeNTM Q Γ} {u : List Bool}
    {q : Q} {cells : List Γ} {head rawPos : ℕ} {c' : HalfCfg Q Γ}
    (hhead : head < cells.length) :
    H.Step u ⟨some q, cells, head, rawPos⟩ c' ↔
      ∃ act ∈ H.tr q (cells.getD head H.blank),
        c' = act.apply H u ⟨some q, cells, head, rawPos⟩ := by
  constructor
  · intro h
    cases h with
    | mk _ hmem => exact ⟨_, hmem, rfl⟩
  · rintro ⟨act, hmem, rfl⟩
    exact .mk hhead hmem
private theorem getD_set_eq {α : Type*} (l : List α) (i : ℕ) (a d : α) (hi : i < l.length) :
    (l.set i a).getD i d = a := by
  simp [List.getD_eq_getElem?_getD, hi]
theorem getD_set_ne {α : Type*} (l : List α) {i j : ℕ} (a d : α) (hne : j ≠ i) :
    (l.set i a).getD j d = l.getD j d := by
  by_cases hj : j < l.length
  · simp [List.getD_eq_getElem?_getD, hj, List.getElem_set_ne (Ne.symm hne)]
  · have hj' : ¬ j < (l.set i a).length := by simpa using hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
      List.getElem?_eq_none (Nat.le_of_not_lt hj')]
theorem getD_append_self {α : Type*} (l : List α) (d : α) (j : ℕ) :
    (l ++ [d]).getD j d = l.getD j d := by
  by_cases hj : j < l.length
  · simp [List.getD_eq_getElem?_getD, hj, Nat.lt_succ_of_lt hj, List.getElem_append_left hj]
  · by_cases heq : j = l.length
    · subst heq
      simp [List.getD_eq_getElem?_getD]
    · have hgt : (l ++ [d]).length ≤ j := by simp; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
        List.getElem?_eq_none hgt]
theorem getD_leftCells {α : Type*} (l : List α) (i : ℕ) (a d : α) (j : ℕ) :
    (let cs := l.set i a
     if i + 1 < cs.length then cs else cs ++ [d]).getD j d = (l.set i a).getD j d := by
  dsimp only
  split_ifs
  · rfl
  · exact getD_append_self _ d j
theorem length_leftCells_ge {α : Type*} (l : List α) (i : ℕ) (a d : α) :
    l.length ≤ (let cs := l.set i a; if i + 1 < cs.length then cs else cs ++ [d]).length := by
  dsimp only
  split_ifs <;> simp
theorem lt_length_leftCells {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length)
    (a d : α) :
    i + 1 < (let cs := l.set i a; if i + 1 < cs.length then cs else cs ++ [d]).length := by
  dsimp only
  split_ifs with h
  · exact h
  · simp; omega

/-! ## 2. Output Register, Cell Alphabet, States, and Machine Definition -/

/-- Three-valued register tracking whether `cfg.output` is `[]`, `[true]`, or anything else. -/
inductive OutReg : Type
  | empty
  | oneTrue
  | other
  deriving DecidableEq
instance : Fintype OutReg where
  elems := {.empty, .oneTrue, .other}
  complete x := by cases x <;> simp

/-- Update the output register upon emitting an optional symbol. -/
@[expose] def OutReg.update : OutReg → Option Bool → OutReg
  | r, none => r
  | .empty, some true => .oneTrue
  | _, some _ => .other

/-- Classify an output word into `OutReg`. -/
@[expose] def outRegOf : List Bool → OutReg
  | [] => .empty
  | [true] => .oneTrue
  | _ => .other
theorem outRegOf_append_option (out : List Bool) (o : Option Bool) :
    outRegOf (out ++ o.toList) = (outRegOf out).update o := by
  cases o with
  | none => simp [OutReg.update]
  | some b =>
    cases out with
    | nil => cases b <;> rfl
    | cons x xs => cases x <;> cases xs <;> cases b <;> rfl
theorem outRegOf_eq_oneTrue_iff (out : List Bool) :
    outRegOf out = .oneTrue ↔ out = [true] := by
  cases out with
  | nil => simp [outRegOf]
  | cons x xs => cases x <;> cases xs <;> simp [outRegOf]

/-- Tape cell of the half-tape simulator for a `k`-work-tape binary Turing machine. -/
structure SimCell (k : ℕ) : Type where
  /-- Whether this cell is the right-boundary sentinel. -/ sentinel : Bool
  /-- Whether this cell lies within the allocated workspace. -/ used : Bool
  /-- Stored length-prefix bit for unary/binary counting. -/ lenBit : Option Bool
  /-- Simulated input-tape symbol at this cell. -/ inpSym : Option Bool
  /-- Input-tape head marker. -/ inpHead : Bool
  /-- Nonnegative half of each simulated work tape. -/ workPos : Fin k → Option Bool
  /-- Head markers on the nonnegative work-tape halves. -/ workPosHead : Fin k → Bool
  /-- Negative half of each simulated work tape. -/ workNeg : Fin k → Option Bool
  /-- Head markers on the negative work-tape halves. -/ workNegHead : Fin k → Bool
  deriving DecidableEq

/-- Default blank cell. -/
@[expose] def blankSimCell (k : ℕ) : SimCell k :=
  ⟨false, false, none, none, false, fun _ => none, fun _ => false, fun _ => none, fun _ => false⟩
theorem blankSimCell_val (k : ℕ) : blankSimCell k =
    ⟨false, false, none, none, false, fun _ => none, fun _ => false, fun _ => none,
      fun _ => false⟩ := rfl

/-- Equivalence between `SimCell k` and its flat tuple representation (for `Fintype`). -/
@[expose] def simCellEquiv (k : ℕ) :
    SimCell k ≃
      Bool × Bool × Option Bool × Option Bool × Bool ×
      (Fin k → Option Bool) × (Fin k → Bool) × (Fin k → Option Bool) × (Fin k → Bool) where
  toFun c := (c.sentinel, c.used, c.lenBit, c.inpSym, c.inpHead,
    c.workPos, c.workPosHead, c.workNeg, c.workNegHead)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1,
    t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _, _, _, _, _⟩; rfl
instance (k : ℕ) : Fintype (SimCell k) := Fintype.ofEquiv _ (simCellEquiv k).symm

/-- Control states of the half-tape simulator `multiSimH tm`. -/
inductive SimQ (k : ℕ) (State : Type) : Type
  | init
  | pullLenTag
  | pullLenBit
  | storeLenBit (b : Bool)
  | retLen
  | decLoop
  | decRet
  | pullZBit
  | appendZ1 (b : Bool)
  | appendZ2 (b : Bool)
  | appendZRet
  | finishZRet
  | appendEnd
  | guess
  | guessRet
  | setInpHead
  | setInpRet
  | simRead (q : State) (out : OutReg) (inpS : Option Bool) (workS : Fin k → Option Bool)
  | simApplyRight (q : State) (inpS : Option Bool) (workS : Fin k → Option Bool) (out : OutReg)
      (cInp : Bool) (cPos cNeg : Fin k → Bool)
  | simApplyLeft (q : State) (inpS : Option Bool) (workS : Fin k → Option Bool) (out : OutReg)
      (cInp : Bool) (cPos cNeg : Fin k → Bool)
  | simReturn (next : Option State) (out : OutReg)
  | rejectLoop
  deriving DecidableEq

/-- Sum-of-products representation of `SimQ k State` used to derive `Fintype`. -/
abbrev SimQRepr (k : ℕ) (State : Type) :=
  Fin 15 ⊕ Bool ⊕ Bool ⊕ Bool ⊕
  (State × OutReg × Option Bool × (Fin k → Option Bool)) ⊕
  (State × Option Bool × (Fin k → Option Bool) × OutReg × Bool × (Fin k → Bool) × (Fin k → Bool)) ⊕
  (State × Option Bool × (Fin k → Option Bool) × OutReg × Bool × (Fin k → Bool) × (Fin k → Bool)) ⊕
  (Option State × OutReg)

/-- Equivalence between `SimQ k State` and `SimQRepr k State` (for `Fintype`). -/
@[expose] def simQEquiv (k : ℕ) (State : Type) : SimQ k State ≃ SimQRepr k State where
  toFun
    | .init => .inl 0 | .pullLenTag => .inl 1 | .pullLenBit => .inl 2
    | .retLen => .inl 3 | .decLoop => .inl 4 | .decRet => .inl 5
    | .pullZBit => .inl 6 | .appendZRet => .inl 7 | .finishZRet => .inl 8
    | .appendEnd => .inl 9 | .guess => .inl 10 | .guessRet => .inl 11
    | .setInpHead => .inl 12 | .setInpRet => .inl 13 | .rejectLoop => .inl 14
    | .storeLenBit b => .inr (.inl b)
    | .appendZ1 b => .inr (.inr (.inl b))
    | .appendZ2 b => .inr (.inr (.inr (.inl b)))
    | .simRead q out i w => .inr (.inr (.inr (.inr (.inl (q, out, i, w)))))
    | .simApplyRight q i w out ci cp cn =>
        .inr (.inr (.inr (.inr (.inr (.inl (q, i, w, out, ci, cp, cn))))))
    | .simApplyLeft q i w out ci cp cn =>
        .inr (.inr (.inr (.inr (.inr (.inr (.inl (q, i, w, out, ci, cp, cn)))))))
    | .simReturn n out => .inr (.inr (.inr (.inr (.inr (.inr (.inr (n, out)))))))
  invFun
    | .inl ⟨0, _⟩ => .init | .inl ⟨1, _⟩ => .pullLenTag | .inl ⟨2, _⟩ => .pullLenBit
    | .inl ⟨3, _⟩ => .retLen | .inl ⟨4, _⟩ => .decLoop | .inl ⟨5, _⟩ => .decRet
    | .inl ⟨6, _⟩ => .pullZBit | .inl ⟨7, _⟩ => .appendZRet | .inl ⟨8, _⟩ => .finishZRet
    | .inl ⟨9, _⟩ => .appendEnd | .inl ⟨10, _⟩ => .guess | .inl ⟨11, _⟩ => .guessRet
    | .inl ⟨12, _⟩ => .setInpHead | .inl ⟨13, _⟩ => .setInpRet | .inl ⟨14, _⟩ => .rejectLoop
    | .inr (.inl b) => .storeLenBit b
    | .inr (.inr (.inl b)) => .appendZ1 b
    | .inr (.inr (.inr (.inl b))) => .appendZ2 b
    | .inr (.inr (.inr (.inr (.inl (q, out, i, w))))) => .simRead q out i w
    | .inr (.inr (.inr (.inr (.inr (.inl (q, i, w, out, ci, cp, cn)))))) =>
        .simApplyRight q i w out ci cp cn
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (q, i, w, out, ci, cp, cn))))))) =>
        .simApplyLeft q i w out ci cp cn
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (n, out))))))) => .simReturn n out
  left_inv s := by cases s <;> rfl
  right_inv x := by
    rcases x with i | b | b | b | ⟨q, out, i, w⟩ |
      ⟨q, i, w, out, ci, cp, cn⟩ | ⟨q, i, w, out, ci, cp, cn⟩ | ⟨n, out⟩
    · fin_cases i <;> rfl
    all_goals rfl
instance (k : ℕ) (State : Type) [Fintype State] : Fintype (SimQ k State) :=
  Fintype.ofEquiv _ (simQEquiv k State).symm

/-- Apply the rightward sweep (`simApplyRight`) to a single cell `c` under action `act`. -/
@[expose] def applyRightCell {k : ℕ} {State : Type} (act : Action k Bool State)
    (c : SimCell k) (cInp : Bool) (cPos cNeg : Fin k → Bool) :
    SimCell k × Bool × (Fin k → Bool) × (Fin k → Bool) :=
  let nextCInp := c.inpHead && decide (act.inputTape = .neg) && !c.sentinel
  let newInpHead := cInp || (c.inpHead && (decide (act.inputTape ≠ .neg) || c.sentinel))
  let wPos' i := if c.workPosHead i then (act.workTapes i).1.getD (c.workPos i) else c.workPos i
  let wNeg' i := if c.workNegHead i then (act.workTapes i).1.getD (c.workNeg i) else c.workNeg i
  let nextCPos i := c.workPosHead i && decide ((act.workTapes i).2 = .neg) && !c.sentinel
  let nextCNeg i := c.workNegHead i && decide ((act.workTapes i).2 = .pos) && !c.sentinel
  let crossToNeg i := c.sentinel && c.workPosHead i && decide ((act.workTapes i).2 = .neg)
  let crossToPos i := c.sentinel && c.workNegHead i && decide ((act.workTapes i).2 = .pos)
  let outCPos i := if c.sentinel then crossToPos i else nextCPos i
  let outCNeg i := if c.sentinel then crossToNeg i else nextCNeg i
  let newPosHead i := cPos i || (c.workPosHead i && decide ((act.workTapes i).2 ≠ .neg))
  let newNegHead i := cNeg i || (c.workNegHead i && decide ((act.workTapes i).2 ≠ .pos))
  let c' : SimCell k := { c with
    inpHead := newInpHead
    workPos := wPos'
    workPosHead := newPosHead
    workNeg := wNeg'
    workNegHead := newNegHead }
  (c', nextCInp, outCPos, outCNeg)

/-- Apply the leftward sweep (`simApplyLeft`) to a single `used` cell `c` under action `act`. -/
@[expose] def applyLeftCell {k : ℕ} {State : Type} (act : Action k Bool State)
    (c : SimCell k) (cInp : Bool) (cPos cNeg : Fin k → Bool) :
    SimCell k × Bool × (Fin k → Bool) × (Fin k → Bool) :=
  let leaveInp := c.inpHead && decide (act.inputTape = .pos) && (c.sentinel || c.inpSym.isSome)
  let newInpHead := cInp || (c.inpHead && !leaveInp)
  let leavePos i := c.workPosHead i && decide ((act.workTapes i).2 = .pos)
  let leaveNeg i := c.workNegHead i && decide ((act.workTapes i).2 = .neg)
  let newPosHead i := cPos i || (c.workPosHead i && !leavePos i)
  let newNegHead i := cNeg i || (c.workNegHead i && !leaveNeg i)
  let c' : SimCell k := { c with
    inpHead := newInpHead
    workPosHead := newPosHead
    workNegHead := newNegHead }
  (c', leaveInp, leavePos, leaveNeg)

/-- Transition function of the half-tape simulator for `tm : Turing.MultiTapeTM k Bool State`. -/
@[simp, expose] noncomputable def multiSimTr {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) :
    SimQ k State → SimCell k → List (HalfAction (SimQ k State) (SimCell k))
  | .init, c =>
      [.localAct { c with sentinel := true, used := true } .stay (some .pullLenTag)]
  | .pullLenTag, _ =>
      [.pullRaw fun tag => if tag then .pullLenBit else .decLoop]
  | .pullLenBit, _ =>
      [.pullRaw fun b => .storeLenBit b]
  | .storeLenBit b, c =>
      if c.lenBit.isSome then [.localAct c .left (some (.storeLenBit b))]
      else [.localAct { c with lenBit := some b, used := true } .stay (some .retLen)]
  | .retLen, c =>
      if c.sentinel then [.localAct c .stay (some .pullLenTag)]
      else [.localAct c .right (some .retLen)]
  | .decLoop, c =>
      match c.lenBit with
      | some false => [.localAct { c with lenBit := some true } .left (some .decLoop)]
      | some true => [.localAct { c with lenBit := some false } .stay (some .decRet)]
      | none => [.localAct c .stay (some .finishZRet)]
  | .decRet, c =>
      if c.sentinel then [.localAct c .stay (some .pullZBit)]
      else [.localAct c .right (some .decRet)]
  | .pullZBit, _ =>
      [.pullRaw fun b => .appendZ1 b]
  | .appendZ1 b, c =>
      if c.sentinel || c.inpSym.isSome then [.localAct c .left (some (.appendZ1 b))]
      else [.localAct { c with inpSym := some true, used := true } .left (some (.appendZ2 b))]
  | .appendZ2 b, c =>
      [.localAct { c with inpSym := some b, used := true } .stay (some .appendZRet)]
  | .appendZRet, c =>
      if c.sentinel then [.localAct c .stay (some .decLoop)]
      else [.localAct c .right (some .appendZRet)]
  | .finishZRet, c =>
      if c.sentinel then [.localAct c .left (some .appendEnd)]
      else [.localAct c .right (some .finishZRet)]
  | .appendEnd, c =>
      if c.inpSym.isSome then [.localAct c .left (some .appendEnd)]
      else [.localAct { c with inpSym := some false, used := true } .left (some .guess)]
  | .guess, c =>
      [ .localAct { c with inpSym := some false, used := true } .left (some .guess),
        .localAct { c with inpSym := some true, used := true } .left (some .guess),
        .localAct c .right (some .guessRet) ]
  | .guessRet, c =>
      if c.sentinel then
        [.localAct { c with workPosHead := fun _ => true } .left (some .setInpHead)]
      else [.localAct c .right (some .guessRet)]
  | .setInpHead, c =>
      [.localAct { c with inpHead := true, used := true } .right (some .setInpRet)]
  | .setInpRet, c =>
      [.localAct c .stay (some (.simRead tm.q₀ .empty none (fun _ => none)))]
  | .simRead q out inpS workS, c =>
      if c.used then
        let inpS' := if c.inpHead then c.inpSym else inpS
        let workS' i :=
          if c.workPosHead i then c.workPos i
          else if c.workNegHead i then c.workNeg i
          else workS i
        [.localAct c .left (some (.simRead q out inpS' workS'))]
      else
        let act := tm.tr q inpS workS
        let out' := out.update act.output
        [.localAct c .right
          (some (.simApplyRight q inpS workS out' false (fun _ => false) (fun _ => false)))]
  | .simApplyRight q inpS workS out cInp cPos cNeg, c =>
      let act := tm.tr q inpS workS
      let (c', nInp, nPos, nNeg) := applyRightCell act c cInp cPos cNeg
      if c.sentinel then
        [.localAct c' .stay (some (.simApplyLeft q inpS workS out false nPos nNeg))]
      else
        [.localAct c' .right (some (.simApplyRight q inpS workS out nInp nPos nNeg))]
  | .simApplyLeft q inpS workS out cInp cPos cNeg, c =>
      let act := tm.tr q inpS workS
      if c.used then
        let (c', nInp, nPos, nNeg) := applyLeftCell act c cInp cPos cNeg
        [.localAct c' .left (some (.simApplyLeft q inpS workS out nInp nPos nNeg))]
      else
        let anyCarry := cInp || decide (∃ i : Fin k, cPos i = true ∨ cNeg i = true)
        let c' := if anyCarry then
          { c with used := true, inpHead := cInp, workPosHead := cPos, workNegHead := cNeg }
        else c
        [.localAct c' .right (some (.simReturn act.state out))]
  | .simReturn next out, c =>
      if c.sentinel then
        match next with
        | some q' => [.localAct c .stay (some (.simRead q' out none (fun _ => none)))]
        | none =>
          if out = .oneTrue then [.localAct c .stay none]
          else [.localAct c .stay (some .rejectLoop)]
      else
        [.localAct c .right (some (.simReturn next out))]
  | .rejectLoop, c =>
      [.localAct c .stay (some .rejectLoop)]

/-- The compiled `HalfTapeNTM` simulating `tm` on `frame (extractZ u) ++ v` for a guessed `v`. -/
@[expose] noncomputable def multiSimH {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) : HalfTapeNTM (SimQ k State) (SimCell k) where
  q0 := .init
  blank := blankSimCell k
  tr := multiSimTr tm
@[simp] theorem multiSimH_tr {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) :
    (multiSimH tm).tr = multiSimTr tm := rfl
@[simp] theorem multiSimH_blank {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) :
    (multiSimH tm).blank = blankSimCell k := rfl
@[simp] theorem multiSimH_q0 {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) :
    (multiSimH tm).q0 = .init := rfl
theorem multiSimTr_guess {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) (c : SimCell k) :
    multiSimTr tm .guess c = [.localAct { c with inpSym := some false, used := true } .left
      (some .guess), .localAct { c with inpSym := some true, used := true } .left (some .guess),
      .localAct c .right (some .guessRet)] := rfl
theorem multiSimTr_rejectLoop {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (c : SimCell k) : multiSimTr tm .rejectLoop c = [.localAct c .stay (some .rejectLoop)] := rfl
theorem multiSimTr_simReturn {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (next : Option State) (out : OutReg) (c : SimCell k) :
    multiSimTr tm (.simReturn next out) c = if c.sentinel then match next with
      | some q' => [.localAct c .stay (some (.simRead q' out none (fun _ => none)))]
      | none => if out = .oneTrue then [.localAct c .stay none]
        else [.localAct c .stay (some .rejectLoop)]
      else [.localAct c .right (some (.simReturn next out))] := rfl
theorem multiSimTr_guessRet {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) (c : SimCell k) :
    multiSimTr tm .guessRet c = if c.sentinel then
      [.localAct { c with workPosHead := fun _ => true } .left (some .setInpHead)]
      else [.localAct c .right (some .guessRet)] := rfl
theorem multiSimTr_simRead {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (q : State) (out : OutReg) (inpS : Option Bool) (workS : Fin k → Option Bool) (c : SimCell k) :
    multiSimTr tm (.simRead q out inpS workS) c = if c.used then
      [.localAct c .left (some (.simRead q out (if c.inpHead then c.inpSym else inpS)
        (fun i => if c.workPosHead i then c.workPos i else if c.workNegHead i then c.workNeg i
          else workS i)))]
      else [.localAct c .right (some (.simApplyRight q inpS workS
        (out.update (tm.tr q inpS workS).output) false (fun _ => false) (fun _ => false)))] := rfl
theorem multiSimTr_simApplyRight {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (q : State) (inpS : Option Bool) (workS : Fin k → Option Bool) (out : OutReg)
    (cInp : Bool) (cPos cNeg : Fin k → Bool) (c : SimCell k) :
    multiSimTr tm (.simApplyRight q inpS workS out cInp cPos cNeg) c =
      let r := applyRightCell (tm.tr q inpS workS) c cInp cPos cNeg
      if c.sentinel then
        [.localAct r.1 .stay (some (.simApplyLeft q inpS workS out false r.2.2.1 r.2.2.2))]
      else [.localAct r.1 .right (some (.simApplyRight q inpS workS out r.2.1 r.2.2.1 r.2.2.2))] :=
  rfl
theorem multiSimTr_simApplyLeft {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (q : State) (inpS : Option Bool) (workS : Fin k → Option Bool) (out : OutReg)
    (cInp : Bool) (cPos cNeg : Fin k → Bool) (c : SimCell k) :
    multiSimTr tm (.simApplyLeft q inpS workS out cInp cPos cNeg) c =
      let act := tm.tr q inpS workS
      if c.used then
        let r := applyLeftCell act c cInp cPos cNeg
        [.localAct r.1 .left (some (.simApplyLeft q inpS workS out r.2.1 r.2.2.1 r.2.2.2))]
      else
        let anyCarry := cInp || decide (∃ i : Fin k, cPos i = true ∨ cNeg i = true)
        let c' := if anyCarry then
          { c with used := true, inpHead := cInp, workPosHead := cPos, workNegHead := cNeg } else c
        [.localAct c' .right (some (.simReturn act.state out))] := rfl
theorem applyRightCell_val {k : ℕ} {State : Type} (act : Action k Bool State) (c : SimCell k)
    (cInp : Bool) (cPos cNeg : Fin k → Bool) :
    applyRightCell act c cInp cPos cNeg =
      ({ c with
          inpHead := cInp || (c.inpHead && (decide (act.inputTape ≠ .neg) || c.sentinel)),
          workPos := fun i => if c.workPosHead i then (act.workTapes i).1.getD (c.workPos i)
            else c.workPos i,
          workPosHead := fun i =>
            cPos i || (c.workPosHead i && decide ((act.workTapes i).2 ≠ .neg)),
          workNeg := fun i => if c.workNegHead i then (act.workTapes i).1.getD (c.workNeg i)
            else c.workNeg i,
          workNegHead := fun i =>
            cNeg i || (c.workNegHead i && decide ((act.workTapes i).2 ≠ .pos)) },
        c.inpHead && decide (act.inputTape = .neg) && !c.sentinel,
        fun i => if c.sentinel then
            c.sentinel && c.workNegHead i && decide ((act.workTapes i).2 = .pos)
          else c.workPosHead i && decide ((act.workTapes i).2 = .neg) && !c.sentinel,
        fun i => if c.sentinel then
            c.sentinel && c.workPosHead i && decide ((act.workTapes i).2 = .neg)
          else c.workNegHead i && decide ((act.workTapes i).2 = .pos) && !c.sentinel) := rfl
theorem applyLeftCell_val {k : ℕ} {State : Type} (act : Action k Bool State) (c : SimCell k)
    (cInp : Bool) (cPos cNeg : Fin k → Bool) :
    applyLeftCell act c cInp cPos cNeg =
      ({ c with
          inpHead := cInp || (c.inpHead && !(c.inpHead && decide (act.inputTape = .pos) &&
            (c.sentinel || c.inpSym.isSome))),
          workPosHead := fun i => cPos i || (c.workPosHead i &&
            !(c.workPosHead i && decide ((act.workTapes i).2 = .pos))),
          workNegHead := fun i => cNeg i || (c.workNegHead i &&
            !(c.workNegHead i && decide ((act.workTapes i).2 = .neg))) },
        c.inpHead && decide (act.inputTape = .pos) && (c.sentinel || c.inpSym.isSome),
        fun i => c.workPosHead i && decide ((act.workTapes i).2 = .pos),
        fun i => c.workNegHead i && decide ((act.workTapes i).2 = .neg)) := rfl

/-! ## 3. Pure Phase-1 Specification (`extractZ`) -/

/-- LSB-first natural value of a bit list. -/
@[expose] def lsbVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * lsbVal bs
theorem lsbVal_natBits (n : ℕ) : lsbVal n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [lsbVal]
  | bit b m ih =>
    by_cases hm : m = 0
    · subst hm
      cases b <;> simp [lsbVal]
    · rw [Nat.bits_append_bit m b (fun h => absurd h hm)]
      cases b
      · simp [lsbVal, ih, Nat.bit]
      · simp [lsbVal, ih, Nat.bit]; omega

/-- Pull framed bits from `u` starting at `pos` with explicit `fuel`. -/
@[expose] def pullFrameBits (u : List Bool) (pos : ℕ) : ℕ → List Bool × ℕ
  | 0 => ([], pos + 1)
  | fuel + 1 =>
      if u.getD pos false then
        let res := pullFrameBits u (pos + 2) fuel
        (u.getD (pos + 1) false :: res.1, res.2)
      else ([], pos + 1)

/-- The length-bit list and post-header raw position parsed from `u`. -/
@[expose] def extractLenInfo (u : List Bool) : List Bool × ℕ :=
  pullFrameBits u 0 (u.length + 1)

/-- The pure string `z` extracted by Phase 1 from raw input `u : List Bool`. -/
@[expose] def extractZ (u : List Bool) : List Bool :=
  let (bs, pos₁) := extractLenInfo u
  (List.range (lsbVal bs)).map (fun i => u.getD (pos₁ + i) false)
private theorem pullFrameBits_ge_len (u : List Bool) (pos fuel : ℕ) (h : u.length ≤ pos) :
    pullFrameBits u pos (fuel + 1) = ([], pos + 1) := by
  have hf : u.getD pos false = false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl
  simp only [pullFrameBits, hf, Bool.false_eq_true, ↓reduceIte]
private theorem pullFrameBits_eq_of_frame (u bs : List Bool) (pos fuel : ℕ)
    (hfuel : bs.length < fuel)
    (hmatch : ∀ i < (frame bs).length, u.getD (pos + i) false = (frame bs).getD i false) :
    pullFrameBits u pos fuel = (bs, pos + 2 * bs.length + 1) := by
  induction bs generalizing pos fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ f =>
      have h0 : u.getD pos false = false := by
        simpa [frame] using hmatch 0 (by simp [frame])
      simp only [pullFrameBits, h0, Bool.false_eq_true, ↓reduceIte, List.length_nil, mul_zero,
        add_zero]
  | cons b bs ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      have h0 : u.getD pos false = true := by
        simpa [frame] using hmatch 0 (by simp [frame])
      have h1 : u.getD (pos + 1) false = b := by
        simpa [frame] using hmatch 1 (by simp [frame])
      have hsub : ∀ i < (frame bs).length,
          u.getD (pos + 2 + i) false = (frame bs).getD i false := by
        intro i hi
        have hlen : (frame (b :: bs)).length = (frame bs).length + 2 := by
          simp [length_frame]
        have h2 := hmatch (i + 2) (by omega)
        have hpos : pos + (i + 2) = pos + 2 + i := by omega
        rw [hpos] at h2
        rw [h2]
        simp only [frame, List.flatMap_cons, List.cons_append, List.nil_append]
        rfl
      have hrec := ih (pos + 2) f (by simp at hfuel; omega) hsub
      simp only [pullFrameBits, h0, ↓reduceIte, h1, hrec, Prod.mk.injEq, true_and]
      simp; omega
theorem extractLenInfo_wenc (z : List Bool) :
    extractLenInfo (frame z.length.bits ++ z) =
      (z.length.bits, 2 * z.length.bits.length + 1) := by
  unfold extractLenInfo
  have hlt : z.length.bits.length < (frame z.length.bits ++ z).length + 1 := by
    simp [length_frame]; omega
  have h := pullFrameBits_eq_of_frame (frame z.length.bits ++ z) z.length.bits 0
    ((frame z.length.bits ++ z).length + 1) hlt (fun i hi => by
      rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem (by simp only [List.length_append]; omega),
        List.getElem_append_left hi])
  simpa using h
theorem extractZ_wenc (z : List Bool) :
    extractZ (frame z.length.bits ++ z) = z := by
  unfold extractZ
  rw [extractLenInfo_wenc]
  dsimp only
  rw [lsbVal_natBits]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    have hflen : (frame z.length.bits).length = 2 * z.length.bits.length + 1 := by
      simp [length_frame]
    have hlt : 2 * z.length.bits.length + 1 + i < (frame z.length.bits ++ z).length := by
      simp [hflen]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [List.getElem_append_right (by omega)]
    congr 1; omega

/-! ## 4. Generic Walk Lemmas & Phase-1 Deterministic Execution -/
section SimProof
variable {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
theorem detPath_walkRight_to_sentinel {u : List Bool} {q : SimQ k State}
    {cells : List (SimCell k)} {head rawPos : ℕ}
    (hhead : head < cells.length)
    (hsent : ∀ i, (cells.getD i (blankSimCell k)).sentinel = decide (i = 0))
    (hstep : ∀ c : SimCell k, c.sentinel = false →
      multiSimTr tm q c = [.localAct c .right (some q)]) :
    HalfDetPath (multiSimH tm) u head
      ⟨some q, cells, head, rawPos⟩
      ⟨some q, cells, 0, rawPos⟩ := by
  induction head with
  | zero => exact .zero _
  | succ h ih =>
    have hsf : (cells.getD (h + 1) (blankSimCell k)).sentinel = false := by
      rw [hsent (h + 1)]; rfl
    have h1 := HalfDetPath.single (H := multiSimH tm) (u := u) (q := q)
      (cells := cells) (head := h + 1) (rawPos := rawPos) hhead (hstep _ hsf)
    have hset : cells.set (h + 1) (cells.getD (h + 1) (blankSimCell k)) = cells := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhead, Option.getD_some]
      exact List.set_getElem_self hhead
    simp only [HalfAction.apply_localAct_right, multiSimH_blank, hset, Nat.add_sub_cancel] at h1
    have hrest := ih (by omega)
    simpa only [Nat.add_comm] using h1.trans hrest
private theorem detPath_walkLeft_while {u : List Bool} {q : SimQ k State}
    {P : SimCell k → Bool} {cells : List (SimCell k)} {head target rawPos : ℕ}
    (hhead : head < cells.length) (hle : head ≤ target)
    (hP : ∀ i, head ≤ i → i < target → P (cells.getD i (blankSimCell k)) = true)
    (hstep : ∀ c : SimCell k, P c = true →
      multiSimTr tm q c = [.localAct c .left (some q)]) :
    ∃ cells', target < cells'.length ∧ cells.length ≤ cells'.length ∧
      (∀ i, cells'.getD i (blankSimCell k) = cells.getD i (blankSimCell k)) ∧
      HalfDetPath (multiSimH tm) u (target - head)
        ⟨some q, cells, head, rawPos⟩
        ⟨some q, cells', target, rawPos⟩ := by
  generalize hd : target - head = d
  induction d generalizing head cells with
  | zero =>
    have heq : head = target := by omega
    subst heq
    exact ⟨cells, hhead, le_rfl, fun _ => rfl, .zero _⟩
  | succ d ih =>
    have hlt : head < target := by omega
    have hPt : P (cells.getD head (blankSimCell k)) = true := hP head le_rfl hlt
    have h1 := HalfDetPath.single (H := multiSimH tm) (u := u) (q := q)
      (cells := cells) (head := head) (rawPos := rawPos) hhead (hstep _ hPt)
    have hset : cells.set head (cells.getD head (blankSimCell k)) = cells := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hhead, Option.getD_some]
      exact List.set_getElem_self hhead
    let cells₁ := if head + 1 < cells.length then cells else cells ++ [blankSimCell k]
    have h1' : HalfDetPath (multiSimH tm) u 1
        ⟨some q, cells, head, rawPos⟩ ⟨some q, cells₁, head + 1, rawPos⟩ := by
      simpa only [HalfAction.apply_localAct_left, multiSimH_blank, hset, cells₁] using h1
    have hlen₁ : head + 1 < cells₁.length := by
      dsimp only [cells₁]; split_ifs with h <;> [exact h; (simp; omega)]
    have hge₁ : cells.length ≤ cells₁.length := by
      dsimp only [cells₁]; split_ifs <;> simp
    have hget₁ : ∀ i, cells₁.getD i (blankSimCell k) = cells.getD i (blankSimCell k) := by
      intro i; dsimp only [cells₁]; split_ifs
      · rfl
      · exact getD_append_self _ _ i
    obtain ⟨cells', ht', hge', hget', hrest⟩ :=
      ih (head := head + 1) (cells := cells₁) hlen₁ (by omega)
        (fun i hi1 hi2 => by rw [hget₁]; exact hP i (by omega) hi2) (by omega)
    refine ⟨cells', ht', le_trans hge₁ hge', fun i => (hget' i).trans (hget₁ i), ?_⟩
    simpa only [Nat.add_comm] using h1'.trans hrest

/-- Phase-1 invariant on `cells` during length reading and `frame z` construction. -/
structure Phase1Rel (k : ℕ) (bs : List Bool) (inp : List Bool) (L : ℕ)
    (cells : List (SimCell k)) : Prop where
  hL_pos : 1 ≤ L
  hL_le : L ≤ cells.length
  hbs_le : bs.length ≤ L
  hinp_le : inp.length + 1 ≤ L
  hsent : ∀ i, (cells.getD i (blankSimCell k)).sentinel = decide (i = 0)
  hused : ∀ i, (cells.getD i (blankSimCell k)).used = decide (i < L)
  hlenIn : ∀ i (hi : i < bs.length), (cells.getD i (blankSimCell k)).lenBit = some bs[i]
  hlenOut : ∀ i, bs.length ≤ i → (cells.getD i (blankSimCell k)).lenBit = none
  hinp0 : (cells.getD 0 (blankSimCell k)).inpSym = none
  hinpIn : ∀ i (hi : i < inp.length), (cells.getD (i + 1) (blankSimCell k)).inpSym = some inp[i]
  hinpOut : ∀ i, inp.length < i → (cells.getD i (blankSimCell k)).inpSym = none
  hclean : ∀ i,
    (cells.getD i (blankSimCell k)).inpHead = false ∧
    (cells.getD i (blankSimCell k)).workPos = (fun _ => none) ∧
    (cells.getD i (blankSimCell k)).workPosHead = (fun _ => false) ∧
    (cells.getD i (blankSimCell k)).workNeg = (fun _ => none) ∧
    (cells.getD i (blankSimCell k)).workNegHead = (fun _ => false)
  hblank : ∀ i, L ≤ i → cells.getD i (blankSimCell k) = blankSimCell k

/-- Decrement an LSB-first bit list (or flip all bits to `true` if `lsbVal bs = 0`). -/
private def decBits : List Bool → List Bool
  | [] => []
  | false :: bs => true :: decBits bs
  | true :: bs => false :: bs
private theorem decBits_length (bs : List Bool) : (decBits bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [decBits, ih]
private theorem lsbVal_decBits {bs : List Bool} (hpos : 0 < lsbVal bs) :
    lsbVal (decBits bs) + 1 = lsbVal bs := by
  induction bs with
  | nil => simp [lsbVal] at hpos
  | cons b bs ih =>
    cases b with
    | true => simp [decBits, lsbVal]; omega
    | false =>
      simp only [lsbVal, Bool.false_eq_true, ↓reduceIte, zero_add] at hpos ⊢
      have ih' := ih (by omega)
      simp only [decBits, lsbVal, ↓reduceIte]
      omega
private theorem detPath_storeLenBit (u : List Bool) {bs : List Bool} {L rawPos : ℕ}
    {cells : List (SimCell k)} (hrel : Phase1Rel k bs [] L cells) (b : Bool) :
    ∃ cells', Phase1Rel k (bs ++ [b]) [] (max L (bs.length + 1)) cells' ∧
      HalfDetPath (multiSimH tm) u (2 * bs.length + 2)
        ⟨some (.storeLenBit b), cells, 0, rawPos⟩
        ⟨some .pullLenTag, cells', 0, rawPos⟩ := by
  have h0len : 0 < cells.length :=
    Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero (by have := hrel.hL_pos; omega)) hrel.hL_le
  obtain ⟨c1, hlt1, hge1, hget1, hwalk1⟩ := detPath_walkLeft_while tm (u := u)
    (q := .storeLenBit b) (P := fun c => c.lenBit.isSome) (head := 0) (target := bs.length)
    (rawPos := rawPos) h0len (Nat.zero_le _)
    (fun i _ hi => by rw [hrel.hlenIn i hi]; rfl)
    (fun c hc => by dsimp only [multiSimTr]; rw [hc]; rfl)
  have hnone : (c1.getD bs.length (blankSimCell k)).lenBit = none := by
    rw [hget1]; exact hrel.hlenOut bs.length le_rfl
  have hwrite := HalfDetPath.single (H := multiSimH tm) (u := u) (q := .storeLenBit b)
    (cells := c1) (head := bs.length) (rawPos := rawPos) hlt1
    (by dsimp only [multiSimH, multiSimTr]; rw [hnone]; rfl)
  let c2 := c1.set bs.length
    { c1.getD bs.length (blankSimCell k) with lenBit := some b, used := true }
  have hrel2 : Phase1Rel k (bs ++ [b]) [] (max L (bs.length + 1)) c2 := by
    refine ⟨by omega, ?_, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [c2, List.length_set]
      have := hrel.hL_le; omega
    · intro i
      by_cases hi : i = bs.length
      · rw [hi, getD_set_eq _ _ _ _ hlt1]; dsimp only; rw [hget1]; exact hrel.hsent bs.length
      · rw [getD_set_ne _ _ _ hi, hget1]; exact hrel.hsent i
    · intro i
      by_cases hi : i = bs.length
      · rw [hi, getD_set_eq _ _ _ _ hlt1]; simp
      · rw [getD_set_ne _ _ _ hi, hget1, hrel.hused i]
        have hbl := hrel.hbs_le
        by_cases h1 : i < L <;> by_cases h2 : i < max L (bs.length + 1) <;> simp_all; omega
    · intro i hi
      by_cases heq : i = bs.length
      · subst heq; rw [getD_set_eq _ _ _ _ hlt1]; simp
      · have hlt : i < bs.length := by simp at hi; omega
        rw [getD_set_ne _ _ _ heq, hget1, hrel.hlenIn i hlt, List.getElem_append_left hlt]
    · intro i hi
      have hne : i ≠ bs.length := by simp at hi; omega
      rw [getD_set_ne _ _ _ hne, hget1]
      exact hrel.hlenOut i (by simp at hi; omega)
    · by_cases h0 : 0 = bs.length
      · rw [h0, getD_set_eq _ _ _ _ hlt1]; dsimp only; rw [hget1, ← h0]; exact hrel.hinp0
      · rw [getD_set_ne _ _ _ h0, hget1]; exact hrel.hinp0
    · intro i hi; simp at hi
    · intro i hi
      by_cases heq : i = bs.length
      · rw [heq, getD_set_eq _ _ _ _ hlt1]; dsimp only; rw [hget1, ← heq]; exact hrel.hinpOut i hi
      · rw [getD_set_ne _ _ _ heq, hget1]; exact hrel.hinpOut i hi
    · intro i
      by_cases heq : i = bs.length
      · rw [heq, getD_set_eq _ _ _ _ hlt1]; dsimp only; rw [hget1]; exact hrel.hclean bs.length
      · rw [getD_set_ne _ _ _ heq, hget1]; exact hrel.hclean i
    · intro i hi
      have hne : i ≠ bs.length := by omega
      rw [getD_set_ne _ _ _ hne, hget1]
      exact hrel.hblank i (by omega)
  have hret := detPath_walkRight_to_sentinel tm (u := u) (q := .retLen) (cells := c2)
    (head := bs.length) (rawPos := rawPos) (by simpa [c2] using hlt1) hrel2.hsent
    (fun c hc => by dsimp only [multiSimTr]; rw [hc]; rfl)
  have h0c2 : 0 < c2.length := by have h1 := hrel2.hL_pos; have h2 := hrel2.hL_le; omega
  have hdone := HalfDetPath.single (H := multiSimH tm) (u := u) (q := .retLen) (cells := c2)
    (head := 0) (rawPos := rawPos) h0c2
    (by dsimp only [multiSimH, multiSimTr]; rw [hrel2.hsent 0]; rfl)
  have hset0 : c2.set 0 (c2.getD 0 (blankSimCell k)) = c2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0c2, Option.getD_some]
    exact List.set_getElem_self h0c2
  simp only [HalfAction.apply_localAct_stay, hset0] at hdone
  simp only [HalfAction.apply_localAct_stay] at hwrite
  have hwrite' : HalfDetPath (multiSimH tm) u 1
      ⟨some (.storeLenBit b), c1, bs.length, rawPos⟩
      ⟨some .retLen, c2, bs.length, rawPos⟩ := hwrite
  have hpath := ((hwalk1.trans hwrite').trans hret).trans hdone
  refine ⟨c2, hrel2, ?_⟩
  have hstep_eq : bs.length - 0 + 1 + bs.length + 1 = 2 * bs.length + 2 := by omega
  rwa [hstep_eq] at hpath
private theorem detPath_pullLenLoop (u : List Bool) (fuel : ℕ) :
    ∀ {bs : List Bool} {L rawPos : ℕ} {cells : List (SimCell k)},
      Phase1Rel k bs [] L cells →
      u.length ≤ rawPos + 2 * fuel →
      let res := pullFrameBits u rawPos (fuel + 1)
      ∃ cells' L' s,
        L' ≤ L + res.1.length ∧
        s ≤ (res.1.length + 1) * (2 * (bs.length + res.1.length) + 5) ∧
        Phase1Rel k (bs ++ res.1) [] L' cells' ∧
        HalfDetPath (multiSimH tm) u s
          ⟨some .pullLenTag, cells, 0, rawPos⟩
          ⟨some .decLoop, cells', 0, res.2⟩ := by
  induction fuel with
  | zero =>
    intro bs L rawPos cells hrel hbound
    have hp : u.length ≤ rawPos := by omega
    have htag : u.getD rawPos false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hp]; rfl
    have h0c : 0 < cells.length := by have h1 := hrel.hL_pos; have h2 := hrel.hL_le; omega
    have h1 := HalfDetPath.single (H := multiSimH tm) (u := u) (q := .pullLenTag)
      (cells := cells) (head := 0) (rawPos := rawPos) h0c
      (by dsimp only [multiSimH, multiSimTr])
    simp only [HalfAction.apply_pullRaw, htag, Bool.false_eq_true, ↓reduceIte] at h1
    dsimp only
    rw [pullFrameBits_ge_len u rawPos 0 hp]
    exact ⟨cells, L, 1, by simp, by simp, by simpa using hrel, h1⟩
  | succ f ih =>
    intro bs L rawPos cells hrel hbound
    dsimp only
    rw [pullFrameBits]
    split_ifs with htag
    · have h0c : 0 < cells.length := by have h1 := hrel.hL_pos; have h2 := hrel.hL_le; omega
      have h1 := HalfDetPath.single (H := multiSimH tm) (u := u) (q := .pullLenTag)
        (cells := cells) (head := 0) (rawPos := rawPos) h0c
        (by dsimp only [multiSimH, multiSimTr])
      simp only [HalfAction.apply_pullRaw, htag, ↓reduceIte] at h1
      have h2 := HalfDetPath.single (H := multiSimH tm) (u := u) (q := .pullLenBit)
        (cells := cells) (head := 0) (rawPos := rawPos + 1) h0c
        (by dsimp only [multiSimH, multiSimTr])
      simp only [HalfAction.apply_pullRaw] at h2
      let b := u.getD (rawPos + 1) false
      obtain ⟨c1, hrel1, hst⟩ := detPath_storeLenBit tm u hrel b
      obtain ⟨c2, L', s', hL', hs', hrel2, hrest⟩ :=
        ih (rawPos := rawPos + 2) hrel1 (by omega)
      refine ⟨c2, L', 1 + 1 + (2 * bs.length + 2) + s', ?_, ?_, ?_,
        ((h1.trans h2).trans hst).trans hrest⟩
      · have := hrel.hbs_le
        simp only [List.length_cons]
        omega
      · simp only [List.length_cons]
        have hlen_eq : (bs ++ [b]).length = bs.length + 1 := by simp
        rw [hlen_eq] at hs'
        set r := (pullFrameBits u (rawPos + 2) (f + 1)).1.length
        have h1step : 1 + 1 + (2 * bs.length + 2) ≤ 2 * (bs.length + (r + 1)) + 5 := by omega
        have hmul : (r + 1) * (2 * (bs.length + 1 + r) + 5) =
            (r + 1) * (2 * (bs.length + (r + 1)) + 5) := by congr 1; omega
        have hsucc : (r + 1 + 1) * (2 * (bs.length + (r + 1)) + 5) =
            (r + 1) * (2 * (bs.length + (r + 1)) + 5) + (2 * (bs.length + (r + 1)) + 5) := by
          ring
        omega
      · simpa only [List.append_assoc, List.singleton_append, b] using hrel2
    · have h0c : 0 < cells.length := by have h1 := hrel.hL_pos; have h2 := hrel.hL_le; omega
      have h1 := HalfDetPath.single (H := multiSimH tm) (u := u) (q := .pullLenTag)
        (cells := cells) (head := 0) (rawPos := rawPos) h0c
        (by dsimp only [multiSimH, multiSimTr])
      simp only [HalfAction.apply_pullRaw, htag, Bool.false_eq_true, ↓reduceIte] at h1
      exact ⟨cells, L, 1, by simp, by simp, by simpa using hrel, h1⟩
private theorem detPath_decStep (u : List Bool) {bs inp : List Bool} {L rawPos : ℕ}
    {cells : List (SimCell k)} (hrel : Phase1Rel k bs inp L cells) (hpos : 0 < lsbVal bs) :
    ∃ cells' s, s ≤ 2 * bs.length + 2 ∧
      Phase1Rel k (decBits bs) inp L cells' ∧
      HalfDetPath (multiSimH tm) u s
        ⟨some .decLoop, cells, 0, rawPos⟩
        ⟨some .pullZBit, cells', 0, rawPos⟩ := by
  -- Find the first index `j < bs.length` with `bs[j] = true`
  have hex : ∃ j : ℕ, ∃ hj : j < bs.length,
      bs[j] = true ∧ ∀ (i : ℕ) (hi : i < j), bs[i]'(Nat.lt_trans hi hj) = false := by
    clear hrel cells L
    induction bs with
    | nil => simp [lsbVal] at hpos
    | cons b bs ih =>
      cases b with
      | true => exact ⟨0, by simp, rfl, fun _ h => by omega⟩
      | false =>
        simp [lsbVal] at hpos
        obtain ⟨j, hj, hjt, hjf⟩ := ih (by omega)
        refine ⟨j + 1, by simp; omega, hjt, fun i hi => ?_⟩
        cases i with
        | zero => rfl
        | succ i => exact hjf i (by omega)
  obtain ⟨j, hj, hjt, hjf⟩ := hex
  -- Walk from `0` to `j`, flipping `some false` to `some true`
  have hwalk : ∀ m ≤ j, ∃ cm,
      cm.length = cells.length ∧
      (∀ i < m, cm.getD i (blankSimCell k) =
        { cells.getD i (blankSimCell k) with lenBit := some true }) ∧
      (∀ i, m ≤ i → cm.getD i (blankSimCell k) = cells.getD i (blankSimCell k)) ∧
      HalfDetPath (multiSimH tm) u m
        ⟨some .decLoop, cells, 0, rawPos⟩
        ⟨some .decLoop, cm, m, rawPos⟩ := by
    intro m hm
    induction m with
    | zero => exact ⟨cells, rfl, fun _ h => by omega, fun _ _ => rfl, .zero _⟩
    | succ m ih =>
      obtain ⟨cm, hlen, hlt, hge, hpath⟩ := ih (by omega)
      have hmlt : m < cm.length := by
        have h1 := hrel.hbs_le; have h2 := hrel.hL_le; omega
      have hbit : (cm.getD m (blankSimCell k)).lenBit = some false := by
        rw [hge m le_rfl, hrel.hlenIn m (by omega), hjf m (by omega)]
      have h1 := HalfDetPath.single (H := multiSimH tm) (u := u) (q := .decLoop)
        (cells := cm) (head := m) (rawPos := rawPos) hmlt
        (by dsimp only [multiSimH, multiSimTr]; rw [hbit])
      have hmlt1 : m + 1 < cm.length := by
        have h1 := hrel.hbs_le; have h2 := hrel.hL_le; omega
      let cm' := cm.set m { cm.getD m (blankSimCell k) with lenBit := some true }
      have h1' : HalfDetPath (multiSimH tm) u 1
          ⟨some .decLoop, cm, m, rawPos⟩ ⟨some .decLoop, cm', m + 1, rawPos⟩ := by
        simpa only [HalfAction.apply_localAct_left, List.length_set, hmlt1, ↓reduceIte,
          cm'] using h1
      refine ⟨cm', by simp [cm', hlen], fun i hi => ?_, fun i hi => ?_, hpath.trans h1'⟩
      · by_cases him : i = m
        · rw [him, getD_set_eq _ _ _ _ hmlt, hge m le_rfl]
        · rw [getD_set_ne _ _ _ him]; exact hlt i (by omega)
      · rw [getD_set_ne _ _ _ (by omega)]; exact hge i (by omega)
  obtain ⟨cj, hlenj, hltj, hgej, hwalkj⟩ := hwalk j le_rfl
  have hjlen : j < cj.length := by
    have h1 := hrel.hbs_le; have h2 := hrel.hL_le; omega
  have hjbit : (cj.getD j (blankSimCell k)).lenBit = some true := by
    rw [hgej j le_rfl, hrel.hlenIn j hj, hjt]
  have hflip := HalfDetPath.single (H := multiSimH tm) (u := u) (q := .decLoop)
    (cells := cj) (head := j) (rawPos := rawPos) hjlen
    (by dsimp only [multiSimH, multiSimTr]; rw [hjbit])
  let cfin := cj.set j { cj.getD j (blankSimCell k) with lenBit := some false }
  simp only [HalfAction.apply_localAct_stay] at hflip
  have hflip' : HalfDetPath (multiSimH tm) u 1
      ⟨some .decLoop, cj, j, rawPos⟩ ⟨some .decRet, cfin, j, rawPos⟩ := hflip
  -- Characterize `decBits bs` entrywise
  have hdec_get : ∀ i (hi : i < (decBits bs).length),
      (decBits bs)[i] = if i < j then true else if i = j then false else bs[i]'(by
        rw [decBits_length] at hi; exact hi) := by
    clear hwalk hwalkj hflip hflip' cj cfin hlenj hltj hgej hjlen hjbit hrel cells L hpos
    induction bs generalizing j with
    | nil => simp at hj
    | cons b bs ih =>
      intro i hi
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hjt
        subst hjt
        cases i <;> simp [decBits]
      | succ j' =>
        have hb : b = false := hjf 0 (by omega)
        subst hb
        cases i with
        | zero => simp [decBits]
        | succ i' =>
          simp only [decBits, List.getElem_cons_succ]
          have hhi' : i' < (decBits bs).length := by
            simp only [decBits, List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi
          have hj' : j' < bs.length := by
            simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
          have hjt' : bs[j'] = true := by simpa only [List.getElem_cons_succ] using hjt
          have hjf' : ∀ (x : ℕ) (hx : x < j'), bs[x]'(Nat.lt_trans hx hj') = false :=
            fun x hx => by simpa only [List.getElem_cons_succ] using hjf (x + 1) (by omega)
          have h := ih (j := j') hj' hjt' hjf' i' hhi'
          rw [h]
          by_cases h1 : i' < j' <;> by_cases h2 : i' = j' <;> simp_all
  have hrel_fin : Phase1Rel k (decBits bs) inp L cfin := by
    have hget_fin : ∀ i, cfin.getD i (blankSimCell k) =
        if i < j then { cells.getD i (blankSimCell k) with lenBit := some true }
        else if i = j then { cells.getD i (blankSimCell k) with lenBit := some false }
        else cells.getD i (blankSimCell k) := by
      intro i
      by_cases hij : i = j
      · rw [hij, getD_set_eq _ _ _ _ hjlen, hgej j le_rfl]; simp
      · rw [getD_set_ne _ _ _ hij]
        by_cases hlt : i < j
        · simp only [hlt, ↓reduceIte]; exact hltj i hlt
        · simp only [hlt, hij, ↓reduceIte]; exact hgej i (by omega)
    refine ⟨hrel.hL_pos, by simp [cfin, hlenj, hrel.hL_le],
      by rw [decBits_length]; exact hrel.hbs_le, hrel.hinp_le,
      fun i => by rw [hget_fin i]; split_ifs <;> exact hrel.hsent i,
      fun i => by rw [hget_fin i]; split_ifs <;> exact hrel.hused i,
      fun i hi => by
        rw [hget_fin i, hdec_get i hi]
        split_ifs with h1 h2
        · rfl
        · rfl
        · exact hrel.hlenIn i (by rw [decBits_length] at hi; exact hi),
      fun i hi => by
        rw [decBits_length] at hi
        rw [hget_fin i]
        have h1 : ¬ i < j := by omega
        have h2 : i ≠ j := by omega
        simp only [h1, h2, ↓reduceIte]
        exact hrel.hlenOut i hi,
      by rw [hget_fin 0]; split_ifs <;> exact hrel.hinp0,
      fun i hi => by rw [hget_fin (i + 1)]; split_ifs <;> exact hrel.hinpIn i hi,
      fun i hi => by rw [hget_fin i]; split_ifs <;> exact hrel.hinpOut i hi,
      fun i => by rw [hget_fin i]; split_ifs <;> exact hrel.hclean i,
      fun i hi => by
        rw [hget_fin i]
        have h1 : ¬ i < j := by have hbl := hrel.hbs_le; omega
        have h2 : i ≠ j := by have hbl := hrel.hbs_le; omega
        simp only [h1, h2, ↓reduceIte]
        exact hrel.hblank i hi⟩
  have hret := detPath_walkRight_to_sentinel tm (u := u) (q := .decRet) (cells := cfin)
    (head := j) (rawPos := rawPos) (by simpa [cfin] using hjlen) hrel_fin.hsent
    (fun c hc => by dsimp only [multiSimTr]; rw [hc]; rfl)
  have hdone := HalfDetPath.single (H := multiSimH tm) (u := u) (q := .decRet) (cells := cfin)
    (head := 0) (rawPos := rawPos)
    (by have h1 := hrel_fin.hL_pos; have h2 := hrel_fin.hL_le; omega)
    (by dsimp only [multiSimH, multiSimTr]; rw [hrel_fin.hsent 0]; rfl)
  have hset0 : cfin.set 0 (cfin.getD 0 (blankSimCell k)) = cfin := by
    have h0 : 0 < cfin.length := by have h1 := hrel_fin.hL_pos; have h2 := hrel_fin.hL_le; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
    exact List.set_getElem_self h0
  simp only [HalfAction.apply_localAct_stay, hset0] at hdone
  exact ⟨cfin, j + 1 + j + 1, by omega, hrel_fin, ((hwalkj.trans hflip').trans hret).trans hdone⟩
private theorem detPath_appendZ (u : List Bool) {bs inp : List Bool} {L rawPos : ℕ}
    {cells : List (SimCell k)} (hrel : Phase1Rel k bs inp L cells) (b : Bool) :
    ∃ cells' s, s ≤ 2 * inp.length + 7 ∧
      Phase1Rel k bs (inp ++ [true, b]) (max L (inp.length + 3)) cells' ∧
      HalfDetPath (multiSimH tm) u s
        ⟨some (.appendZ1 b), cells, 0, rawPos⟩
        ⟨some .decLoop, cells', 0, rawPos⟩ := by
  obtain ⟨c1, hlt1, hge1, hget1, hwalk1⟩ := detPath_walkLeft_while tm (u := u)
    (q := .appendZ1 b) (P := fun c => c.sentinel || c.inpSym.isSome) (cells := cells)
    (head := 0) (target := inp.length + 1) (rawPos := rawPos)
    (by have h1 := hrel.hL_pos; have h2 := hrel.hL_le; omega) (Nat.zero_le _)
    (fun i _ hi => by
      cases i with
      | zero => rw [hrel.hsent 0]; rfl
      | succ i => rw [hrel.hinpIn i (by omega)]; simp)
    (fun c hc => by dsimp only [multiSimTr]; rw [hc]; rfl)
  have hp1 : ((c1.getD (inp.length + 1) (blankSimCell k)).sentinel ||
      (c1.getD (inp.length + 1) (blankSimCell k)).inpSym.isSome) = false := by
    rw [hget1, hrel.hsent (inp.length + 1), hrel.hinpOut (inp.length + 1) (by omega)]
    rfl
  have hw1 := HalfDetPath.single (H := multiSimH tm) (u := u) (q := .appendZ1 b)
    (cells := c1) (head := inp.length + 1) (rawPos := rawPos) hlt1
    (by dsimp only [multiSimH, multiSimTr]; rw [hp1]; rfl)
  let c1s := c1.set (inp.length + 1)
    { c1.getD (inp.length + 1) (blankSimCell k) with inpSym := some true, used := true }
  let c2 := if inp.length + 2 < c1s.length then c1s else c1s ++ [blankSimCell k]
  have hw1' : HalfDetPath (multiSimH tm) u 1
      ⟨some (.appendZ1 b), c1, inp.length + 1, rawPos⟩
      ⟨some (.appendZ2 b), c2, inp.length + 2, rawPos⟩ := by
    simpa only [HalfAction.apply_localAct_left, c2, c1s, multiSimH_blank] using hw1
  have hlt2 : inp.length + 2 < c2.length := lt_length_leftCells hlt1 _ _
  have hw2 := HalfDetPath.single (H := multiSimH tm) (u := u) (q := .appendZ2 b)
    (cells := c2) (head := inp.length + 2) (rawPos := rawPos) hlt2
    (by dsimp only [multiSimH, multiSimTr])
  let c3 := c2.set (inp.length + 2)
    { c2.getD (inp.length + 2) (blankSimCell k) with inpSym := some b, used := true }
  simp only [HalfAction.apply_localAct_stay] at hw2
  have hw2' : HalfDetPath (multiSimH tm) u 1
      ⟨some (.appendZ2 b), c2, inp.length + 2, rawPos⟩
      ⟨some .appendZRet, c3, inp.length + 2, rawPos⟩ := hw2
  have hget3 : ∀ i, c3.getD i (blankSimCell k) =
      if i = inp.length + 2 then
        { cells.getD i (blankSimCell k) with inpSym := some b, used := true }
      else if i = inp.length + 1 then
        { cells.getD i (blankSimCell k) with inpSym := some true, used := true }
      else cells.getD i (blankSimCell k) := by
    intro i
    have hc2_get : ∀ j, c2.getD j (blankSimCell k) =
        if j = inp.length + 1 then
          { cells.getD j (blankSimCell k) with inpSym := some true, used := true }
        else cells.getD j (blankSimCell k) := by
      intro j
      dsimp only [c2, c1s]
      rw [getD_leftCells]
      by_cases hj : j = inp.length + 1
      · rw [hj, getD_set_eq _ _ _ _ hlt1, hget1]; simp only [↓reduceIte]
      · rw [getD_set_ne _ _ _ hj, hget1]; simp only [hj, ↓reduceIte]
    by_cases hi2 : i = inp.length + 2
    · rw [hi2, getD_set_eq _ _ _ _ hlt2, hc2_get (inp.length + 2)]
      simp only [show inp.length + 2 ≠ inp.length + 1 by omega, ↓reduceIte]
    · rw [getD_set_ne _ _ _ hi2, hc2_get i]; simp only [hi2, ↓reduceIte]
  have hrel3 : Phase1Rel k bs (inp ++ [true, b]) (max L (inp.length + 3)) c3 := by
    have hge2 : c1.length ≤ c2.length := length_leftCells_ge _ _ _ _
    refine ⟨by omega, ?_, by have hbl := hrel.hbs_le; omega, by simp,
      fun i => by rw [hget3 i]; split_ifs <;> exact hrel.hsent i,
      fun i => by
        rw [hget3 i]
        split_ifs with h1 h2
        · simp; omega
        · simp; omega
        · rw [hrel.hused i]
          have hil := hrel.hinp_le
          by_cases ha : i < L <;> by_cases hb : i < max L (inp.length + 3) <;>
            simp_all; omega,
      fun i hi => by rw [hget3 i]; split_ifs <;> exact hrel.hlenIn i hi,
      fun i hi => by rw [hget3 i]; split_ifs <;> exact hrel.hlenOut i hi,
      by
        rw [hget3 0]
        have hne1 : (0 : ℕ) ≠ inp.length + 2 := by omega
        have hne2 : (0 : ℕ) ≠ inp.length + 1 := by omega
        simp only [hne1, hne2, ↓reduceIte]
        exact hrel.hinp0,
      fun i hi => by
        rw [hget3 (i + 1)]
        by_cases hi1 : i < inp.length
        · have hne1 : i + 1 ≠ inp.length + 2 := by omega
          have hne2 : i + 1 ≠ inp.length + 1 := by omega
          simp only [hne1, hne2, ↓reduceIte, List.getElem_append_left hi1]
          exact hrel.hinpIn i hi1
        · by_cases hi2 : i = inp.length
          · subst hi2; simp
          · have hi3 : i = inp.length + 1 := by simp at hi; omega
            subst hi3; simp,
      fun i hi => by
        simp only [List.length_append, List.length_cons, List.length_nil] at hi
        rw [hget3 i]
        have hne1 : i ≠ inp.length + 2 := by omega
        have hne2 : i ≠ inp.length + 1 := by omega
        simp only [hne1, hne2, ↓reduceIte]
        exact hrel.hinpOut i (by omega),
      fun i => by rw [hget3 i]; split_ifs <;> exact hrel.hclean i,
      fun i hi => by
        rw [hget3 i]
        have hne1 : i ≠ inp.length + 2 := by omega
        have hne2 : i ≠ inp.length + 1 := by omega
        simp only [hne1, hne2, ↓reduceIte]
        exact hrel.hblank i (by omega)⟩
    · simp only [c3, List.length_set]
      have hll := hrel.hL_le; omega
  have hret := detPath_walkRight_to_sentinel tm (u := u) (q := .appendZRet) (cells := c3)
    (head := inp.length + 2) (rawPos := rawPos) (by simpa [c3] using hlt2) hrel3.hsent
    (fun c hc => by dsimp only [multiSimTr]; rw [hc]; rfl)
  have hdone := HalfDetPath.single (H := multiSimH tm) (u := u) (q := .appendZRet) (cells := c3)
    (head := 0) (rawPos := rawPos)
    (by have h1 := hrel3.hL_pos; have h2 := hrel3.hL_le; omega)
    (by dsimp only [multiSimH, multiSimTr]; rw [hrel3.hsent 0]; rfl)
  have hset0 : c3.set 0 (c3.getD 0 (blankSimCell k)) = c3 := by
    have h0 : 0 < c3.length := by have h1 := hrel3.hL_pos; have h2 := hrel3.hL_le; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
    exact List.set_getElem_self h0
  simp only [HalfAction.apply_localAct_stay, hset0] at hdone
  refine ⟨c3, _, ?_, hrel3, (((hwalk1.trans hw1').trans hw2').trans hret).trans hdone⟩
  omega
private theorem detPath_pullZLoop (u : List Bool) (m : ℕ) :
    ∀ {bs inp : List Bool} {L rawPos : ℕ} {cells : List (SimCell k)},
      Phase1Rel k bs inp L cells →
      lsbVal bs = m →
      ∃ cells' bs' L' s,
        bs'.length = bs.length ∧
        lsbVal bs' = 0 ∧
        L' ≤ max L (inp.length + 2 * m + 1) ∧
        s ≤ m * (2 * bs.length + 2 * inp.length + 4 * m + 12) ∧
        Phase1Rel k bs' (inp ++ ((List.range m).map (fun i => u.getD (rawPos + i) false)).flatMap
          (fun b => [true, b])) L' cells' ∧
        HalfDetPath (multiSimH tm) u s
          ⟨some .decLoop, cells, 0, rawPos⟩
          ⟨some .decLoop, cells', 0, rawPos + m⟩ := by
  induction m with
  | zero =>
    intro bs inp L rawPos cells hrel hval
    exact ⟨cells, bs, L, 0, rfl, hval, le_max_left _ _, by simp, by simpa using hrel, .zero _⟩
  | succ m ih =>
    intro bs inp L rawPos cells hrel hval
    obtain ⟨c1, s1, hs1, hrel1, hd1⟩ := detPath_decStep tm u hrel (by omega)
    have hpull := HalfDetPath.single (H := multiSimH tm) (u := u) (q := .pullZBit)
      (cells := c1) (head := 0) (rawPos := rawPos)
      (by have h1 := hrel1.hL_pos; have h2 := hrel1.hL_le; omega)
      (by dsimp only [multiSimH, multiSimTr])
    simp only [HalfAction.apply_pullRaw] at hpull
    let b := u.getD rawPos false
    obtain ⟨c2, s2, hs2, hrel2, hd2⟩ := detPath_appendZ tm u hrel1 b
    have hval1 : lsbVal (decBits bs) = m := by
      have hdec := lsbVal_decBits (bs := bs) (by omega); omega
    obtain ⟨c3, bs', L', s3, hblen, hval', hL', hs3, hrel3, hd3⟩ := ih hrel2 hval1
    have hrange : ((List.range (m + 1)).map (fun i => u.getD (rawPos + i) false)).flatMap
        (fun x => [true, x]) =
        [true, b] ++ ((List.range m).map (fun i => u.getD (rawPos + 1 + i) false)).flatMap
          (fun x => [true, x]) := by
      rw [List.range_succ_eq_map, List.map_cons, List.flatMap_cons]
      simp only [b, Nat.add_zero, List.map_map]
      congr 1; congr 1; apply List.map_congr_left
      intro x _; dsimp only [Function.comp_def]; congr 1; omega
    refine ⟨c3, bs', L', s1 + 1 + s2 + s3, by rw [hblen, decBits_length], hval', ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil] at hL'
      omega
    · rw [decBits_length] at hs3
      simp only [List.length_append, List.length_cons, List.length_nil] at hs3
      have h1step : s1 + 1 + s2 ≤ 2 * bs.length + 2 * inp.length + 4 * (m + 1) + 12 := by omega
      have hsub : m * (2 * bs.length + 2 * (inp.length + 2) + 4 * m + 12) =
          m * (2 * bs.length + 2 * inp.length + 4 * (m + 1) + 12) := by
        congr 1; omega
      rw [hsub] at hs3
      have hsucc : (m + 1) * (2 * bs.length + 2 * inp.length + 4 * (m + 1) + 12) =
          m * (2 * bs.length + 2 * inp.length + 4 * (m + 1) + 12) +
          (2 * bs.length + 2 * inp.length + 4 * (m + 1) + 12) := by ring
      omega
    · rw [hrange, ← List.append_assoc]; exact hrel3
    · have hp := ((hd1.trans hpull).trans hd2).trans hd3
      have hr : rawPos + 1 + m = rawPos + (m + 1) := by omega
      rwa [hr] at hp

private theorem detPath_finishZ (u : List Bool) {bs inp : List Bool} {L rawPos : ℕ}
    {cells : List (SimCell k)} (hrel : Phase1Rel k bs inp L cells) (hzero : lsbVal bs = 0) :
    ∃ cells' s, s ≤ 2 * bs.length + inp.length + 5 ∧
      Phase1Rel k (bs.map fun _ => true) (inp ++ [false]) (max L (inp.length + 2)) cells' ∧
      inp.length + 2 < cells'.length ∧
      HalfDetPath (multiSimH tm) u s
        ⟨some .decLoop, cells, 0, rawPos⟩
        ⟨some .guess, cells', inp.length + 2, rawPos⟩ := by
  have hall_false : ∀ i (hi : i < bs.length), bs[i] = false := by
    clear hrel cells L
    induction bs with
    | nil => intro _ hi; simp at hi
    | cons b bs ih =>
      cases b with
      | true => simp [lsbVal] at hzero
      | false =>
        simp only [lsbVal, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hzero
        intro i hi
        cases i with
        | zero => rfl
        | succ i => exact ih (by omega) i (by simp at hi; omega)
  -- Walk `decLoop` from `0` to `bs.length`, flipping all `some false` to `some true`
  have hwalk : ∀ m ≤ bs.length, ∃ cm,
      m < cm.length ∧ cells.length ≤ cm.length ∧
      (∀ i < m, cm.getD i (blankSimCell k) =
        { cells.getD i (blankSimCell k) with lenBit := some true }) ∧
      (∀ i, m ≤ i → cm.getD i (blankSimCell k) = cells.getD i (blankSimCell k)) ∧
      HalfDetPath (multiSimH tm) u m
        ⟨some .decLoop, cells, 0, rawPos⟩
        ⟨some .decLoop, cm, m, rawPos⟩ := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨cells, by have h1 := hrel.hL_pos; have h2 := hrel.hL_le; omega, le_rfl,
        fun _ h => by omega, fun _ _ => rfl, .zero _⟩
    | succ m ih =>
      obtain ⟨cm, hmlt, hge, hlt, hge', hpath⟩ := ih (by omega)
      have hbit : (cm.getD m (blankSimCell k)).lenBit = some false := by
        rw [hge' m le_rfl, hrel.hlenIn m (by omega), hall_false m (by omega)]
      have h1 := HalfDetPath.single (H := multiSimH tm) (u := u) (q := .decLoop)
        (cells := cm) (head := m) (rawPos := rawPos) hmlt
        (by dsimp only [multiSimH, multiSimTr]; rw [hbit])
      let cms := cm.set m { cm.getD m (blankSimCell k) with lenBit := some true }
      let cm' := if m + 1 < cms.length then cms else cms ++ [blankSimCell k]
      have h1' : HalfDetPath (multiSimH tm) u 1
          ⟨some .decLoop, cm, m, rawPos⟩ ⟨some .decLoop, cm', m + 1, rawPos⟩ := by
        simpa only [HalfAction.apply_localAct_left, cm', cms, multiSimH_blank] using h1
      refine ⟨cm', lt_length_leftCells hmlt _ _, le_trans hge (length_leftCells_ge _ _ _ _),
        fun i hi => ?_, fun i hi => ?_, hpath.trans h1'⟩
      · dsimp only [cm', cms]; rw [getD_leftCells]
        by_cases him : i = m
        · rw [him, getD_set_eq _ _ _ _ hmlt, hge' m le_rfl]
        · rw [getD_set_ne _ _ _ him]; exact hlt i (by omega)
      · dsimp only [cm', cms]; rw [getD_leftCells, getD_set_ne _ _ _ (by omega)]
        exact hge' i (by omega)
  obtain ⟨c1, hlt1, hge1, hlt_c1, hge_c1, hwalk1⟩ := hwalk bs.length le_rfl
  have hnone : (c1.getD bs.length (blankSimCell k)).lenBit = none := by
    rw [hge_c1 bs.length le_rfl]; exact hrel.hlenOut bs.length le_rfl
  have hstop := HalfDetPath.single (H := multiSimH tm) (u := u) (q := .decLoop)
    (cells := c1) (head := bs.length) (rawPos := rawPos) hlt1
    (by dsimp only [multiSimH, multiSimTr]; rw [hnone])
  have hset1 : c1.set bs.length (c1.getD bs.length (blankSimCell k)) = c1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some]
    exact List.set_getElem_self hlt1
  simp only [HalfAction.apply_localAct_stay, hset1] at hstop
  have hsent1 : ∀ i, (c1.getD i (blankSimCell k)).sentinel = decide (i = 0) := by
    intro i
    by_cases hi : i < bs.length
    · rw [hlt_c1 i hi]; exact hrel.hsent i
    · rw [hge_c1 i (by omega)]; exact hrel.hsent i
  have hret := detPath_walkRight_to_sentinel tm (u := u) (q := .finishZRet) (cells := c1)
    (head := bs.length) (rawPos := rawPos) hlt1 hsent1
    (fun c hc => by dsimp only [multiSimTr]; rw [hc]; rfl)
  have h0len : 0 < c1.length := by omega
  have hstepEnd := HalfDetPath.single (H := multiSimH tm) (u := u) (q := .finishZRet)
    (cells := c1) (head := 0) (rawPos := rawPos) h0len
    (by dsimp only [multiSimH, multiSimTr]; rw [hsent1 0]; rfl)
  have hset0 : c1.set 0 (c1.getD 0 (blankSimCell k)) = c1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0len, Option.getD_some]
    exact List.set_getElem_self h0len
  let c2 := if 1 < c1.length then c1 else c1 ++ [blankSimCell k]
  have hstepEnd' : HalfDetPath (multiSimH tm) u 1
      ⟨some .finishZRet, c1, 0, rawPos⟩ ⟨some .appendEnd, c2, 1, rawPos⟩ := by
    simpa only [HalfAction.apply_localAct_left, hset0, c2, multiSimH_blank] using hstepEnd
  have hget2 : ∀ i, c2.getD i (blankSimCell k) = c1.getD i (blankSimCell k) := by
    intro i; dsimp only [c2]
    split_ifs
    · rfl
    · exact getD_append_self _ _ i
  have h1len : 1 < c2.length := by dsimp only [c2]; split_ifs with h <;> [exact h; (simp; omega)]
  have hge2 : c1.length ≤ c2.length := by dsimp only [c2]; split_ifs <;> simp
  obtain ⟨c3, hlt3, hge3, hget3, hwalk3⟩ := detPath_walkLeft_while tm (u := u)
    (q := .appendEnd) (P := fun c => c.inpSym.isSome) (head := 1) (target := inp.length + 1)
    (rawPos := rawPos) h1len (by omega)
    (fun i hi1 hi2 => by
      rw [hget2]
      have hinp : (c1.getD i (blankSimCell k)).inpSym = some (inp[i - 1]'(by omega)) := by
        by_cases hltb : i < bs.length
        · rw [hlt_c1 i hltb]
          simpa [show i - 1 + 1 = i by omega] using hrel.hinpIn (i - 1) (by omega)
        · rw [hge_c1 i (by omega)]
          simpa [show i - 1 + 1 = i by omega] using hrel.hinpIn (i - 1) (by omega)
      rw [hinp]; rfl)
    (fun c hc => by dsimp only [multiSimTr]; rw [hc]; rfl)
  have hnone3 : (c3.getD (inp.length + 1) (blankSimCell k)).inpSym = none := by
    rw [hget3, hget2]
    by_cases hltb : inp.length + 1 < bs.length
    · rw [hlt_c1 _ hltb]; exact hrel.hinpOut _ (by omega)
    · rw [hge_c1 _ (by omega)]; exact hrel.hinpOut _ (by omega)
  have hwr := HalfDetPath.single (H := multiSimH tm) (u := u) (q := .appendEnd)
    (cells := c3) (head := inp.length + 1) (rawPos := rawPos) hlt3
    (by dsimp only [multiSimH, multiSimTr]; rw [hnone3]; rfl)
  let c3s := c3.set (inp.length + 1)
    { c3.getD (inp.length + 1) (blankSimCell k) with inpSym := some false, used := true }
  let c4 := if inp.length + 2 < c3s.length then c3s else c3s ++ [blankSimCell k]
  have hwr' : HalfDetPath (multiSimH tm) u 1
      ⟨some .appendEnd, c3, inp.length + 1, rawPos⟩
      ⟨some .guess, c4, inp.length + 2, rawPos⟩ := by
    simpa only [HalfAction.apply_localAct_left, c4, c3s, multiSimH_blank] using hwr
  have hlt4 : inp.length + 2 < c4.length := lt_length_leftCells hlt3 _ _
  have hget_c3 : ∀ i, c3.getD i (blankSimCell k) =
      if i < bs.length then { cells.getD i (blankSimCell k) with lenBit := some true }
      else cells.getD i (blankSimCell k) := by
    intro i; rw [hget3, hget2]
    split_ifs with hi
    · exact hlt_c1 i hi
    · exact hge_c1 i (by omega)
  have hget4 : ∀ i, c4.getD i (blankSimCell k) =
      if i = inp.length + 1 then
        { c3.getD i (blankSimCell k) with inpSym := some false, used := true }
      else c3.getD i (blankSimCell k) := by
    intro i; dsimp only [c4, c3s]; rw [getD_leftCells]
    by_cases hi : i = inp.length + 1
    · rw [hi, getD_set_eq _ _ _ _ hlt3]; simp only [↓reduceIte]
    · rw [getD_set_ne _ _ _ hi]; simp only [hi, ↓reduceIte]
  have hrel4 : Phase1Rel k (bs.map fun _ => true) (inp ++ [false]) (max L (inp.length + 2)) c4 := by
    have hge4 : c3.length ≤ c4.length := length_leftCells_ge _ _ _ _
    refine ⟨by omega, by have hll := hrel.hL_le; omega, by simp [hrel.hbs_le], by simp,
      fun i => by rw [hget4 i, hget_c3 i]; split_ifs <;> exact hrel.hsent i,
      fun i => by
        rw [hget4 i, hget_c3 i]
        split_ifs with h1 h2
        · simp; omega
        · simp; omega
        · rw [hrel.hused i]
          have hil := hrel.hinp_le
          by_cases ha : i < L <;> by_cases hb : i < max L (inp.length + 2) <;>
            simp_all; omega
        · rw [hrel.hused i]
          have hil := hrel.hinp_le
          by_cases ha : i < L <;> by_cases hb : i < max L (inp.length + 2) <;>
            simp_all; omega,
      fun i hi => by
        simp only [List.length_map] at hi
        rw [hget4 i, hget_c3 i]
        simp only [hi, ↓reduceIte, List.getElem_map]
        split_ifs <;> rfl,
      fun i hi => by
        simp only [List.length_map] at hi
        have hltb : ¬ i < bs.length := by omega
        rw [hget4 i, hget_c3 i]
        simp only [hltb, ↓reduceIte]
        split_ifs <;> exact hrel.hlenOut i hi,
      by
        have hne : (0 : ℕ) ≠ inp.length + 1 := by omega
        rw [hget4 0, hget_c3 0]
        simp only [hne, ↓reduceIte]
        split_ifs <;> exact hrel.hinp0,
      fun i hi => by
        rw [hget4 (i + 1), hget_c3 (i + 1)]
        by_cases hi1 : i < inp.length
        · have hne : i + 1 ≠ inp.length + 1 := by omega
          simp only [hne, ↓reduceIte, List.getElem_append_left hi1]
          split_ifs <;> exact hrel.hinpIn i hi1
        · have heq : i = inp.length := by simp at hi; omega
          subst heq; simp,
      fun i hi => by
        simp only [List.length_append, List.length_singleton] at hi
        rw [hget4 i, hget_c3 i]
        have hne : i ≠ inp.length + 1 := by omega
        simp only [hne, ↓reduceIte]
        split_ifs <;> exact hrel.hinpOut i (by omega),
      fun i => by rw [hget4 i, hget_c3 i]; split_ifs <;> exact hrel.hclean i,
      fun i hi => by
        rw [hget4 i, hget_c3 i]
        have hne : i ≠ inp.length + 1 := by omega
        have hltb : ¬ i < bs.length := by have hbl := hrel.hbs_le; omega
        simp only [hne, hltb, ↓reduceIte]
        exact hrel.hblank i (by omega)⟩
  refine ⟨c4, _, ?_, hrel4, hlt4,
    ((((hwalk1.trans hstop).trans hret).trans hstepEnd').trans hwalk3).trans hwr'⟩
  omega

/-- Master Phase-1 deterministic trace: on EVERY raw input `u`, `multiSimH tm` deterministically
reaches state `.guess` at head `(frame (extractZ u)).length + 1` with `frame (extractZ u)` stored
on `inpSym`. -/
theorem phase1_detPath (u : List Bool) :
    let bs := (extractLenInfo u).1
    let z := extractZ u
    ∃ cells L s,
      L ≤ bs.length + 2 * z.length + 3 ∧
      s ≤ (bs.length + 1) * (2 * bs.length + 5) +
          z.length * (2 * bs.length + 4 * z.length + 12) +
          (2 * bs.length + 2 * z.length + 10) ∧
      Phase1Rel k (bs.map fun _ => true) (frame z) L cells ∧
      (frame z).length + 1 < cells.length ∧
      HalfDetPath (multiSimH tm) u s
        (multiSimH tm).initCfg
        ⟨some .guess, cells, (frame z).length + 1, (extractLenInfo u).2 + z.length⟩ := by
  intro bs z
  have hinit := HalfDetPath.single (H := multiSimH tm) (u := u) (q := .init)
    (cells := [blankSimCell k]) (head := 0) (rawPos := 0) (by simp)
    (by dsimp only [multiSimH, multiSimTr])
  let c0 : List (SimCell k) := [{ blankSimCell k with sentinel := true, used := true }]
  have hinit' : HalfDetPath (multiSimH tm) u 1
      (multiSimH tm).initCfg ⟨some .pullLenTag, c0, 0, 0⟩ := by
    exact hinit
  have hrel0 : Phase1Rel k [] [] 1 c0 := by
    refine ⟨le_rfl, by simp [c0], by simp, by simp,
      fun i => by cases i <;> simp [c0, blankSimCell],
      fun i => by cases i <;> simp [c0, blankSimCell],
      fun _ hi => by simp at hi,
      fun i _ => by cases i <;> simp [c0, blankSimCell],
      by simp [c0, blankSimCell],
      fun _ hi => by simp at hi,
      fun i hi => by cases i with | zero => omega | succ i => simp [c0, blankSimCell],
      fun i => by cases i <;> simp [c0, blankSimCell],
      fun i hi => by cases i with | zero => omega | succ i => simp [c0, blankSimCell]⟩
  obtain ⟨c1, L1, s1, hL1, hs1, hrel1, hd1⟩ :=
    detPath_pullLenLoop tm u u.length hrel0 (by omega)
  simp only [List.nil_append] at hrel1
  change Phase1Rel k bs [] L1 c1 at hrel1
  obtain ⟨c2, bs2, L2, s2, hblen2, hval2, hL2, hs2, hrel2, hd2⟩ :=
    detPath_pullZLoop tm u (lsbVal bs) hrel1 rfl
  simp only [List.nil_append] at hrel2
  obtain ⟨c3, s3, hs3, hrel3, hlt3, hd3⟩ :=
    detPath_finishZ tm u (rawPos := (extractLenInfo u).2 + lsbVal bs) hrel2 hval2
  have hzlen : z.length = lsbVal bs := by simp [z, extractZ, bs]
  have hframe_eq : ((List.range (lsbVal bs)).map
      (fun i => u.getD ((extractLenInfo u).2 + i) false)).flatMap (fun b => [true, b]) ++
      [false] = frame z := rfl
  have hflen : (frame z).length = 2 * z.length + 1 := by simp [length_frame]
  have hpre_len : (((List.range (lsbVal bs)).map
      (fun i => u.getD ((extractLenInfo u).2 + i) false)).flatMap (fun b => [true, b])).length =
      2 * z.length := by
    have : (frame z).length = (((List.range (lsbVal bs)).map
        (fun i => u.getD ((extractLenInfo u).2 + i) false)).flatMap (fun b => [true, b])).length +
        1 := by rw [← hframe_eq]; simp
    omega
  rw [hframe_eq, hpre_len] at hrel3
  rw [hpre_len] at hlt3 hs3 hd3
  have hmap_eq : bs2.map (fun _ => true) = bs.map (fun _ => true) := by
    apply List.ext_getElem (by simp [hblen2])
    intro i _ _; simp
  rw [hmap_eq] at hrel3
  have hpos_eq : (extractLenInfo u).2 + lsbVal bs = (extractLenInfo u).2 + z.length := by
    omega
  have hhead_eq : 2 * z.length + 2 = (frame z).length + 1 := by omega
  rw [hhead_eq] at hd3 hlt3
  have hp := ((hinit'.trans hd1).trans hd2).trans hd3
  rw [hpos_eq] at hp
  have hbs_eq : (pullFrameBits u 0 (u.length + 1)).1.length = bs.length := rfl
  rw [hbs_eq] at hL1 hs1
  refine ⟨c3, max L2 (2 * z.length + 2), 1 + s1 + s2 + s3, ?_, ?_, hrel3, hlt3, hp⟩
  · simp only [List.length_nil, Nat.zero_add] at hL2; omega
  · simp only [List.length_nil, Nat.zero_add, mul_zero, add_zero] at hs1 hs2
    rw [← hzlen] at hs2
    rw [hblen2] at hs3
    omega


end SimProof

end Papers.lipics_stacs_2019_20
