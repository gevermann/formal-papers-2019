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

public import Papers.lipics_stacs_2019_20.TuringSimulation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-Tape Simulation: `HalfTapeNTM` to `BinaryNTM`

This module defines a nondeterministic single-tape machine model `HalfTapeNTM Q Γ` over an
arbitrary finite tape alphabet `Γ` with a `pullRaw` input-absorption primitive, and compiles any
`HalfTapeNTM Q Γ` unconditionally into a single-tape binary Turing machine `BinaryNTM` (alphabet
`Bool` = `{false, true}`) while preserving halting equivalence, polynomial step overhead, and
longevity guards.

## Layout on the Binary Tape

For a nonempty tape list `cells : List Γ` (growing leftward from cell `0`), head position
`head < cells.length`, and next unread raw input index `rawPos : ℕ`, the binary tape holds `b`-bit
encoded blocks:
* `RightWall` (`some none`) at `[rawPos - b, rawPos - 1]`,
* `cells[k]` (`some (some cells[k])`) at `[rawPos - (k + 2) * b, rawPos - (k + 1) * b - 1]`,
* `LeftWall` (`none`) at `[rawPos - (cells.length + 2) * b, rawPos - (cells.length + 1) * b - 1]`,
* untouched raw input bits `u[i]` at all cells `i ≥ rawPos`.

A `pullRaw` action reads `tape[rawPos]` into the finite state and shifts every block right by 1
binary cell from right to left (stopping at `LeftWall`), preserving all raw bits `≥ rawPos + 1`.
-/

public section

namespace Papers.lipics_stacs_2019_20

/-! ## 1. Deterministic Paths and `Fintype`-Indexed `BinaryNTM` Construction -/

/-- A deterministic execution path of `M : BinaryNTM` in which every step has a unique successor. -/
inductive BinaryNTM.DetPath (M : BinaryNTM) :
    ℕ → TMCfg M.numStates → TMCfg M.numStates → Prop
  | zero (cfg : TMCfg M.numStates) : M.DetPath 0 cfg cfg
  | step {t : ℕ} {c₁ c₂ c₃ : TMCfg M.numStates}
      (hstep : M.Step c₁ c₂)
      (huniq : ∀ c', M.Step c₁ c' → c' = c₂)
      (hrest : M.DetPath t c₂ c₃) :
      M.DetPath (t + 1) c₁ c₃

theorem BinaryNTM.DetPath.trans {M : BinaryNTM} {t₁ t₂ : ℕ} {c₁ c₂ c₃ : TMCfg M.numStates}
    (h₁ : M.DetPath t₁ c₁ c₂) (h₂ : M.DetPath t₂ c₂ c₃) :
    M.DetPath (t₁ + t₂) c₁ c₃ := by
  induction h₁ with
  | zero _ => simpa using h₂
  | step hs hu _ ih =>
    rw [Nat.add_right_comm]
    exact .step hs hu (ih h₂)

theorem BinaryNTM.DetPath.toReachesIn {M : BinaryNTM} {t : ℕ} {c₁ c₂ : TMCfg M.numStates}
    (h : M.DetPath t c₁ c₂) : M.ReachesIn t c₁ c₂ := by
  induction h with
  | zero _ => exact .zero _
  | step hs _ _ ih => exact .step hs ih

theorem BinaryNTM.DetPath.split_halting {M : BinaryNTM} {k t : ℕ}
    {c₁ c₂ c_end : TMCfg M.numStates}
    (hd : M.DetPath k c₁ c₂) (hr : M.ReachesIn t c₁ c_end) (hh : c_end.state = none) :
    k ≤ t ∧ M.ReachesIn (t - k) c₂ c_end := by
  induction hd generalizing t with
  | zero _ => exact ⟨Nat.zero_le t, by simpa using hr⟩
  | step hstep huniq _ ih =>
    cases hr with
    | zero =>
      cases hstep
      simp at hh
    | step hstep' hrest =>
      have heq := huniq _ hstep'
      subst heq
      obtain ⟨hle, hrem⟩ := ih hrest
      exact ⟨Nat.succ_le_succ hle, by simpa [Nat.succ_sub_succ_eq_sub] using hrem⟩

/-- Equivalence `S ≃ Fin (Fintype.card S)` mapping a chosen initial state `s0` to `0`. -/
@[expose] noncomputable def equivFinWithZero {S : Type*} [Fintype S] (s0 : S) :
    S ≃ Fin (Fintype.card S) :=
  let hpos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨s0⟩
  let e0 := Fintype.equivFin S
  e0.trans (Equiv.swap (e0 s0) ⟨0, hpos⟩)

theorem equivFinWithZero_apply_zero {S : Type*} [Fintype S] (s0 : S) :
    equivFinWithZero s0 s0 = ⟨0, Fintype.card_pos_iff.mpr ⟨s0⟩⟩ := by
  simp [equivFinWithZero]

/-- Build a `BinaryNTM` from any finite state type `S`, initial state `s0`, and transition table. -/
@[expose] noncomputable def BinaryNTM.ofFintype {S : Type*} [Fintype S] (s0 : S)
    (tr : S → Bool → List (Bool × TMDir × Option S)) : BinaryNTM where
  numStates := Fintype.card S
  hpos := Fintype.card_pos_iff.mpr ⟨s0⟩
  tr q b :=
    let e := equivFinWithZero s0
    (tr (e.symm q) b).map fun x => (x.1, x.2.1, x.2.2.map e)

/-- Helper embedding an `Option S` configuration into `(BinaryNTM.ofFintype s0 tr).numStates`. -/
@[expose] noncomputable def ofFintypeCfg {S : Type*} [Fintype S] (s0 : S)
    (s : Option S) (tape : ℤ → Bool) (pos : ℤ) : TMCfg (Fintype.card S) :=
  ⟨s.map (equivFinWithZero s0), tape, pos⟩
theorem ofFintypeCfg_val {S : Type*} [Fintype S] (s0 : S) (s : Option S) (tape : ℤ → Bool)
    (pos : ℤ) : ofFintypeCfg s0 s tape pos = ⟨s.map (equivFinWithZero s0), tape, pos⟩ := rfl

theorem ofFintype_initCfg {S : Type*} [Fintype S] (s0 : S)
    (tr : S → Bool → List (Bool × TMDir × Option S)) (w : List Bool) :
    (BinaryNTM.ofFintype s0 tr).initCfg w =
      ofFintypeCfg s0 (some s0) (fun i => if 0 ≤ i then w.getD i.toNat false else false) 0 := by
  simp [BinaryNTM.initCfg_val, BinaryNTM.ofFintype, ofFintypeCfg, equivFinWithZero_apply_zero]

theorem ofFintype_step_iff {S : Type*} [Fintype S] {s0 : S}
    {tr : S → Bool → List (Bool × TMDir × Option S)} {s : S} {tape : ℤ → Bool} {pos : ℤ}
    {c' : TMCfg (Fintype.card S)} :
    (BinaryNTM.ofFintype s0 tr).Step (ofFintypeCfg s0 (some s) tape pos) c' ↔
      ∃ w d s', (w, d, s') ∈ tr s (tape pos) ∧
        c' = ofFintypeCfg s0 s' (Function.update tape pos w) (pos + d.toInt) := by
  let e := equivFinWithZero s0
  constructor
  · intro h
    have h' : (BinaryNTM.ofFintype s0 tr).Step ⟨some (e s), tape, pos⟩ c' := h
    cases h' with
    | @mk q tape' pos' w d q' hmem =>
      change (w, d, q') ∈
        (tr (e.symm (e s)) (tape pos)).map (fun x => (x.1, x.2.1, x.2.2.map e)) at hmem
      rw [Equiv.symm_apply_apply, List.mem_map] at hmem
      obtain ⟨⟨w', d', s'⟩, hmem', heq⟩ := hmem
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨w', d', s', hmem', rfl⟩
  · rintro ⟨w, d, s', hmem, rfl⟩
    have hmem' : (w, d, s'.map e) ∈ (BinaryNTM.ofFintype s0 tr).tr (e s) (tape pos) := by
      change (w, d, s'.map e) ∈
        (tr (e.symm (e s)) (tape pos)).map (fun x => (x.1, x.2.1, x.2.2.map e))
      rw [Equiv.symm_apply_apply, List.mem_map]
      exact ⟨(w, d, s'), hmem, rfl⟩
    exact BinaryNTM.Step.mk hmem'

theorem ofFintype_detPath_single {S : Type*} [Fintype S] {s0 : S}
    {tr : S → Bool → List (Bool × TMDir × Option S)} {s : S} {tape : ℤ → Bool} {pos : ℤ}
    {w : Bool} {d : TMDir} {s' : Option S}
    (htr : tr s (tape pos) = [(w, d, s')]) :
    (BinaryNTM.ofFintype s0 tr).DetPath 1
      (ofFintypeCfg s0 (some s) tape pos)
      (ofFintypeCfg s0 s' (Function.update tape pos w) (pos + d.toInt)) := by
  refine .step (ofFintype_step_iff.mpr ⟨w, d, s', by simp [htr], rfl⟩) ?_ (.zero _)
  intro c' hc'
  obtain ⟨w₁, d₁, s₁, hmem, rfl⟩ := ofFintype_step_iff.mp hc'
  rw [htr, List.mem_singleton] at hmem
  simp only [Prod.mk.injEq] at hmem
  obtain ⟨rfl, rfl, rfl⟩ := hmem
  rfl

theorem ofFintype_detPath_stay {S : Type*} [Fintype S] {s0 : S}
    {tr : S → Bool → List (Bool × TMDir × Option S)} {s : S} {tape : ℤ → Bool} {pos : ℤ}
    {s' : Option S}
    (htr : tr s (tape pos) = [(tape pos, .stay, s')]) :
    (BinaryNTM.ofFintype s0 tr).DetPath 1
      (ofFintypeCfg s0 (some s) tape pos)
      (ofFintypeCfg s0 s' tape pos) := by
  have h := ofFintype_detPath_single (s0 := s0) (tr := tr) htr
  simpa [Function.update_eq_self] using h

/-! ## 2. `HalfTapeNTM`: Finite-Alphabet Machine with Raw-Input Absorption -/

section HalfTape

variable {Q Γ : Type}

/-- Action of a `HalfTapeNTM`: either a local write/move/transition or absorbing the next raw
binary input bit. -/
inductive HalfAction (Q Γ : Type) : Type
  | localAct (write : Γ) (dir : TMDir) (next : Option Q)
  | pullRaw (next : Bool → Q)

/-- Nondeterministic single-tape machine over finite alphabet `Γ` with `pullRaw`. -/
structure HalfTapeNTM (Q Γ : Type) where
  /-- Initial control state. -/ q0 : Q
  /-- Blank tape symbol. -/ blank : Γ
  /-- Nondeterministic transition function. -/ tr : Q → Γ → List (HalfAction Q Γ)

/-- Configuration of `HalfTapeNTM Q Γ`. `cells[0]` is adjacent to the right boundary, and
`cells` grows at the end (`left` moves increase `head`, `right` moves decrease `head` clamped at
`0`). `rawPos` is the next unread bit index in the raw binary input `u`. -/
structure HalfCfg (Q Γ : Type) where
  /-- Current control state (`none` = halted). -/ state : Option Q
  /-- Active tape cells from right boundary leftward. -/ cells : List Γ
  /-- Head index into `cells`. -/ head : ℕ
  /-- Next unread raw input bit index. -/ rawPos : ℕ

/-- Initial configuration of `HalfTapeNTM` (independent of input `u` until `pullRaw` is invoked). -/
@[expose] def HalfTapeNTM.initCfg (H : HalfTapeNTM Q Γ) : HalfCfg Q Γ :=
  ⟨some H.q0, [H.blank], 0, 0⟩

/-- Apply one `HalfAction` to a configuration given the raw binary input `u`. -/
@[simp, expose] def HalfAction.apply (H : HalfTapeNTM Q Γ) (u : List Bool) (c : HalfCfg Q Γ) :
    HalfAction Q Γ → HalfCfg Q Γ
  | .localAct w .stay next => ⟨next, c.cells.set c.head w, c.head, c.rawPos⟩
  | .localAct w .right next => ⟨next, c.cells.set c.head w, c.head - 1, c.rawPos⟩
  | .localAct w .left next =>
      let cs := c.cells.set c.head w
      ⟨next, if c.head + 1 < cs.length then cs else cs ++ [H.blank], c.head + 1, c.rawPos⟩
  | .pullRaw next => ⟨some (next (u.getD c.rawPos false)), c.cells, 0, c.rawPos + 1⟩
theorem HalfAction.apply_localAct_stay (H : HalfTapeNTM Q Γ) (u : List Bool) (c : HalfCfg Q Γ)
    (w : Γ) (next : Option Q) :
    (HalfAction.localAct w .stay next).apply H u c =
      ⟨next, c.cells.set c.head w, c.head, c.rawPos⟩ := rfl
theorem HalfAction.apply_localAct_right (H : HalfTapeNTM Q Γ) (u : List Bool) (c : HalfCfg Q Γ)
    (w : Γ) (next : Option Q) :
    (HalfAction.localAct w .right next).apply H u c =
      ⟨next, c.cells.set c.head w, c.head - 1, c.rawPos⟩ := rfl
theorem HalfAction.apply_localAct_left (H : HalfTapeNTM Q Γ) (u : List Bool) (c : HalfCfg Q Γ)
    (w : Γ) (next : Option Q) :
    (HalfAction.localAct w .left next).apply H u c =
      ⟨next, if c.head + 1 < (c.cells.set c.head w).length then c.cells.set c.head w
        else c.cells.set c.head w ++ [H.blank], c.head + 1, c.rawPos⟩ := rfl
theorem HalfAction.apply_pullRaw (H : HalfTapeNTM Q Γ) (u : List Bool) (c : HalfCfg Q Γ)
    (next : Bool → Q) :
    (HalfAction.pullRaw next).apply H u c =
      ⟨some (next (u.getD c.rawPos false)), c.cells, 0, c.rawPos + 1⟩ := rfl

/-- Single-step relation of `HalfTapeNTM` on raw binary input `u`. -/
inductive HalfTapeNTM.Step (H : HalfTapeNTM Q Γ) (u : List Bool) :
    HalfCfg Q Γ → HalfCfg Q Γ → Prop
  | mk {q : Q} {cells : List Γ} {head rawPos : ℕ} {act : HalfAction Q Γ}
      (hhead : head < cells.length)
      (hmem : act ∈ H.tr q (cells.getD head H.blank)) :
      H.Step u ⟨some q, cells, head, rawPos⟩
        (act.apply H u ⟨some q, cells, head, rawPos⟩)

/-- Exact `t`-step reachability of `HalfTapeNTM`. -/
inductive HalfTapeNTM.ReachesIn (H : HalfTapeNTM Q Γ) (u : List Bool) :
    ℕ → HalfCfg Q Γ → HalfCfg Q Γ → Prop
  | zero (c : HalfCfg Q Γ) : H.ReachesIn u 0 c c
  | step {t : ℕ} {c₁ c₂ c₃ : HalfCfg Q Γ} :
      H.Step u c₁ c₂ → H.ReachesIn u t c₂ c₃ → H.ReachesIn u (t + 1) c₁ c₃

theorem HalfTapeNTM.ReachesIn.trans {H : HalfTapeNTM Q Γ} {u : List Bool} {t₁ t₂ : ℕ}
    {c₁ c₂ c₃ : HalfCfg Q Γ} (h₁ : H.ReachesIn u t₁ c₁ c₂) (h₂ : H.ReachesIn u t₂ c₂ c₃) :
    H.ReachesIn u (t₁ + t₂) c₁ c₃ := by
  induction h₁ with
  | zero _ => simpa using h₂
  | step hs _ ih => rw [Nat.add_right_comm]; exact .step hs (ih h₂)

/-- `H` halts from `c` on input `u` in `t` steps. -/
@[expose] def HalfTapeNTM.HaltsFromIn (H : HalfTapeNTM Q Γ) (u : List Bool) (c : HalfCfg Q Γ)
    (t : ℕ) : Prop :=
  ∃ c', H.ReachesIn u t c c' ∧ c'.state = none

/-- `H` halts on input `u` in `t` steps. -/
@[expose] def HalfTapeNTM.HaltsIn (H : HalfTapeNTM Q Γ) (u : List Bool) (t : ℕ) : Prop :=
  H.HaltsFromIn u H.initCfg t

/-- `H` halts on input `u` within `t` steps. -/
@[expose] def HalfTapeNTM.HaltsWithin (H : HalfTapeNTM Q Γ) (u : List Bool) (t : ℕ) : Prop :=
  ∃ t' ≤ t, H.HaltsIn u t'

/-- `H` halts on input `u` in some finite number of steps. -/
@[expose] def HalfTapeNTM.Halts (H : HalfTapeNTM Q Γ) (u : List Bool) : Prop :=
  ∃ t, H.HaltsIn u t

/-- Longevity guard for a `HalfTapeNTM`. -/
@[expose] def HalfTapeNTM.HasLongevityGuard (H : HalfTapeNTM Q Γ) (l : List Bool → ℕ) : Prop :=
  ∀ u, H.Halts u → H.HaltsWithin u (l u)

theorem HalfAction.apply_head_lt {H : HalfTapeNTM Q Γ} {u : List Bool} {c : HalfCfg Q Γ}
    (hhead : c.head < c.cells.length) (act : HalfAction Q Γ) :
    (act.apply H u c).head < (act.apply H u c).cells.length := by
  cases act with
  | localAct w dir next =>
    cases dir with
    | stay => simp [HalfAction.apply, hhead]
    | right => simp [HalfAction.apply]; omega
    | left =>
      simp only [HalfAction.apply, List.length_set]
      split_ifs with h
      · simpa using h
      · simp; omega
  | pullRaw next =>
    simp only [HalfAction.apply]; omega

theorem HalfAction.apply_length_le {H : HalfTapeNTM Q Γ} {u : List Bool} {c : HalfCfg Q Γ}
    (act : HalfAction Q Γ) :
    (act.apply H u c).cells.length ≤ c.cells.length + 1 := by
  cases act with
  | localAct w dir next =>
    cases dir with
    | stay => simp [HalfAction.apply]
    | right => simp [HalfAction.apply]
    | left =>
      simp only [HalfAction.apply, List.length_set]
      split_ifs <;> simp
  | pullRaw next => simp [HalfAction.apply]

end HalfTape

/-! ## 3. Fixed-Width Block Encoding of `BlockSym Γ` -/

/-- Block alphabet on the binary tape: `none` = `LeftWall`, `some none` = `RightWall`,
`some (some g)` = tape cell `g`. -/
abbrev BlockSym (Γ : Type) := Option (Option Γ)

/-- Block width `b ≥ 1` sufficient to encode all `BlockSym Γ` symbols injectively. -/
@[expose] def blockWidth (Γ : Type) [Fintype Γ] : ℕ :=
  max 1 (Nat.clog 2 (Fintype.card (BlockSym Γ)))

theorem blockWidth_pos (Γ : Type) [Fintype Γ] : 0 < blockWidth Γ :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem card_blockSym_le_two_pow (Γ : Type) [Fintype Γ] :
    Fintype.card (BlockSym Γ) ≤ 2 ^ blockWidth Γ :=
  (Nat.le_pow_clog (by omega) _).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

/-- Encode `s : BlockSym Γ` as a `blockWidth Γ`-bit vector (LSB first). -/
noncomputable def encodeBlock {Γ : Type} [Fintype Γ] (s : BlockSym Γ)
    (i : Fin (blockWidth Γ)) : Bool :=
  (Fintype.equivFin (BlockSym Γ) s).val.testBit i.val

/-- Convert a `b`-bit vector (LSB first) to its natural value `< 2 ^ b`. -/
def vecToNat {b : ℕ} (v : Fin b → Bool) : ℕ :=
  (List.finRange b).foldl (fun acc i => acc + if v i then 2 ^ i.val else 0) 0

private theorem vecToNat_testBit_aux (n : ℕ) :
    ∀ (k : ℕ), (List.finRange k).foldl
        (fun acc i => acc + if n.testBit i.val then 2 ^ i.val else 0) 0 = n % 2 ^ k := by
  intro k
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hmap : ((List.finRange k).map Fin.castSucc).foldl
        (fun acc (i : Fin (k + 1)) => acc + if n.testBit i.val then 2 ^ i.val else 0) 0 =
        (List.finRange k).foldl
          (fun acc (i : Fin k) => acc + if n.testBit i.val then 2 ^ i.val else 0) 0 := by
      rw [List.foldl_map]
      rfl
    rw [hmap, ih]
    simp only [Fin.val_last]
    have hdiv : n % 2 ^ (k + 1) = n % 2 ^ k + (n / 2 ^ k % 2) * 2 ^ k := by
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have h1 := Nat.div_add_mod n (2 ^ k)
      have h2 := Nat.div_add_mod (n / 2 ^ k) 2
      have h3 : n = 2 ^ (k + 1) * (n / 2 ^ k / 2) + (n % 2 ^ k + (n / 2 ^ k % 2) * 2 ^ k) := by
        rw [pow_succ]; nlinarith
      have hlt : n % 2 ^ k + (n / 2 ^ k % 2) * 2 ^ k < 2 ^ (k + 1) := by
        have ha := Nat.mod_lt n hpos; have hb := Nat.mod_lt (n / 2 ^ k) (by omega : 0 < 2)
        rw [pow_succ]; nlinarith
      conv_lhs => rw [h3]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hdiv, Nat.testBit_eq_decide_div_mod_eq]
    have hmod2 : n / 2 ^ k % 2 = 0 ∨ n / 2 ^ k % 2 = 1 := by omega
    rcases hmod2 with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Decode a `blockWidth Γ`-bit vector back to `BlockSym Γ`. -/
noncomputable def decodeBlock {Γ : Type} [Fintype Γ] (v : Fin (blockWidth Γ) → Bool) :
    BlockSym Γ :=
  let m := vecToNat v
  if h : m < Fintype.card (BlockSym Γ) then
    (Fintype.equivFin (BlockSym Γ)).symm ⟨m, h⟩
  else
    none

theorem decodeBlock_encodeBlock {Γ : Type} [Fintype Γ] (s : BlockSym Γ) :
    decodeBlock (encodeBlock s) = s := by
  unfold decodeBlock vecToNat encodeBlock
  have hval : (List.finRange (blockWidth Γ)).foldl
      (fun acc i => acc + if (Fintype.equivFin (BlockSym Γ) s).val.testBit i.val then
        2 ^ i.val else 0) 0 = (Fintype.equivFin (BlockSym Γ) s).val := by
    rw [vecToNat_testBit_aux]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Fintype.equivFin (BlockSym Γ) s).isLt
      (card_blockSym_le_two_pow Γ))
  simp only [hval, Fin.isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

/-- Binary head position corresponding to `(head, rawPos)`. -/
@[expose] def blockHeadPos (Γ : Type) [Fintype Γ] (rawPos head : ℕ) : ℤ :=
  (rawPos : ℤ) - ((head + 2 : ℕ) : ℤ) * blockWidth Γ
theorem blockHeadPos_val (Γ : Type) [Fintype Γ] (rawPos head : ℕ) :
    blockHeadPos Γ rawPos head = (rawPos : ℤ) - ((head + 2 : ℕ) : ℤ) * blockWidth Γ := rfl

/-! ## 4. Defunctionalized CPS `BinaryNTM` Compiler for `HalfTapeNTM` -/
section CleanCompiler
variable {Q Γ : Type} [Fintype Q] [Fintype Γ] [DecidableEq Γ]

/-- Finite bound on action list lengths of `H`. -/
@[expose] def halfMaxAct (H : HalfTapeNTM Q Γ) : ℕ :=
  Finset.univ.sup (fun p : Q × Γ => (H.tr p.1 p.2).length)

omit [DecidableEq Γ] in
theorem length_tr_le_halfMaxAct (H : HalfTapeNTM Q Γ) (q : Q) (g : Γ) :
    (H.tr q g).length ≤ halfMaxAct H :=
  Finset.le_sup (f := fun p : Q × Γ => (H.tr p.1 p.2).length) (Finset.mem_univ (q, g))

/-- Tag identifying a `pullRaw` action in `H.tr q g` by index `Fin (halfMaxAct H)`. -/
abbrev PullTag (H : HalfTapeNTM Q Γ) := Q × Γ × Fin (halfMaxAct H)

/-- Extract the `next : Bool → Q` function of a `PullTag`, defaulting to `H.q0`. -/
@[expose] def PullTag.nextState (H : HalfTapeNTM Q Γ) (tag : PullTag H) (bit : Bool) : Q :=
  match (H.tr tag.1 tag.2.1)[tag.2.2.val]? with
  | some (.pullRaw next) => next bit
  | _ => H.q0
omit [DecidableEq Γ] in
theorem PullTag.nextState_val (H : HalfTapeNTM Q Γ) (tag : PullTag H) (bit : Bool) :
    tag.nextState H bit =
      match (H.tr tag.1 tag.2.1)[tag.2.2.val]? with
      | some (.pullRaw next) => next bit
      | _ => H.q0 := rfl

/-- Defunctionalized read continuations. -/
inductive BReadCont (H : HalfTapeNTM Q Γ) : Type
  | afterRead (q : Q)
  | checkRight (q' : Q)
  | checkLeft (q' : Q)
  | pullSeek (tag : PullTag H)
  | pullShift (tag : PullTag H) (bit : Bool)
  | pullReturn (tag : PullTag H) (bit : Bool)
  deriving DecidableEq

/-- Defunctionalized control continuations. -/
inductive BCont (H : HalfTapeNTM Q Γ) : Type
  | startWriteRight
  | startMoveBlank
  | startWriteBlank
  | startMoveLeft
  | startWriteLeft
  | startDone
  | afterWrite (dir : TMDir) (next : Option Q)
  | enterReady (q : Q)
  | readNow (rc : BReadCont H)
  | extMoveLeft (q' : Q)
  | extWriteLeft (q' : Q)
  | extReturn (q' : Q)
  | pullReadBit (tag : PullTag H)
  | pullShiftWrite (tag : PullTag H) (bit : Bool) (s : BlockSym Γ)
  | pullShiftNext (tag : PullTag H) (bit : Bool) (isLeft : Bool)
  | pullReturnDone (tag : PullTag H) (bit : Bool)
  deriving DecidableEq

/-- State type of the compiled binary Turing machine for `H : HalfTapeNTM Q Γ`. -/
inductive BSimState (H : HalfTapeNTM Q Γ) : Type
  | start
  | ready (q : Q)
  | dispatch (q : Q) (g : Γ)
  | readFwd (i : Fin (blockWidth Γ)) (buf : Fin (blockWidth Γ) → Bool) (rc : BReadCont H)
  | readBack (i : Fin (blockWidth Γ)) (s : BlockSym Γ) (rc : BReadCont H)
  | writeFwd (i : Fin (blockWidth Γ)) (s : BlockSym Γ) (k : BCont H)
  | writeBack (i : Fin (blockWidth Γ)) (k : BCont H)
  | moveL (n : Fin (blockWidth Γ + 2)) (k : BCont H)
  | moveR (n : Fin (blockWidth Γ + 2)) (k : BCont H)
  | exec (k : BCont H)
  | execRead (s : BlockSym Γ) (rc : BReadCont H)
  | pullBit (tag : PullTag H)
  deriving DecidableEq

noncomputable instance instFintypeBReadCont (H : HalfTapeNTM Q Γ) : Fintype (BReadCont H) := by
  let e : BReadCont H ≃
      Q ⊕ Q ⊕ Q ⊕ PullTag H ⊕ (PullTag H × Bool) ⊕ (PullTag H × Bool) :=
    { toFun
        | .afterRead q => Sum.inl q
        | .checkRight q => Sum.inr (Sum.inl q)
        | .checkLeft q => Sum.inr (Sum.inr (Sum.inl q))
        | .pullSeek t => Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))
        | .pullShift t b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, b)))))
        | .pullReturn t b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (t, b)))))
      invFun
        | Sum.inl q => .afterRead q
        | Sum.inr (Sum.inl q) => .checkRight q
        | Sum.inr (Sum.inr (Sum.inl q)) => .checkLeft q
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) => .pullSeek t
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, b))))) => .pullShift t b
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (t, b))))) => .pullReturn t b
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with _ | _ | _ | _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

noncomputable instance instFintypeBCont (H : HalfTapeNTM Q Γ) : Fintype (BCont H) := by
  let dirToFin : TMDir → Fin 3
    | .left => ⟨0, by decide⟩
    | .stay => ⟨1, by decide⟩
    | .right => ⟨2, by decide⟩
  let finToDir : Fin 3 → TMDir := fun i =>
    match i.val with | 0 => .left | 1 => .stay | _ => .right
  let e : BCont H ≃
      Fin 6 ⊕ (Fin 3 × Option Q) ⊕ Q ⊕ BReadCont H ⊕ (Fin 3 × Q) ⊕
      PullTag H ⊕ (PullTag H × Bool × BlockSym Γ) ⊕ (PullTag H × Bool × Bool) ⊕
      (PullTag H × Bool) :=
    { toFun
        | .startWriteRight => Sum.inl ⟨0, by decide⟩
        | .startMoveBlank => Sum.inl ⟨1, by decide⟩
        | .startWriteBlank => Sum.inl ⟨2, by decide⟩
        | .startMoveLeft => Sum.inl ⟨3, by decide⟩
        | .startWriteLeft => Sum.inl ⟨4, by decide⟩
        | .startDone => Sum.inl ⟨5, by decide⟩
        | .afterWrite d n => Sum.inr (Sum.inl (dirToFin d, n))
        | .enterReady q => Sum.inr (Sum.inr (Sum.inl q))
        | .readNow rc => Sum.inr (Sum.inr (Sum.inr (Sum.inl rc)))
        | .extMoveLeft q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨0, by decide⟩, q)))))
        | .extWriteLeft q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨1, by decide⟩, q)))))
        | .extReturn q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨2, by decide⟩, q)))))
        | .pullReadBit t =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))))
        | .pullShiftWrite t b s =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, b, s)))))))
        | .pullShiftNext t b l =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
              (Sum.inl (t, b, l))))))))
        | .pullReturnDone t b =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
              (Sum.inr (t, b))))))))
      invFun
        | Sum.inl i => match i.val with
            | 0 => .startWriteRight | 1 => .startMoveBlank | 2 => .startWriteBlank
            | 3 => .startMoveLeft | 4 => .startWriteLeft | _ => .startDone
        | Sum.inr (Sum.inl (d, n)) => .afterWrite (finToDir d) n
        | Sum.inr (Sum.inr (Sum.inl q)) => .enterReady q
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl rc))) => .readNow rc
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, q))))) => match i.val with
            | 0 => .extMoveLeft q | 1 => .extWriteLeft q | _ => .extReturn q
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))) => .pullReadBit t
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (t, b, s))))))) =>
            .pullShiftWrite t b s
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            (Sum.inl (t, b, l)))))))) => .pullShiftNext t b l
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            (Sum.inr (t, b)))))))) => .pullReturnDone t b
      left_inv := fun x => by cases x with | afterWrite d _ => cases d <;> rfl | _ => rfl
      right_inv := fun x => by
        rcases x with i | ⟨d, n⟩ | _ | _ | ⟨i, q⟩ | _ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;>
          first | (fin_cases i <;> rfl) | (fin_cases d <;> rfl) | rfl }
  exact Fintype.ofEquiv _ e.symm

noncomputable instance instFintypeBSimState (H : HalfTapeNTM Q Γ) : Fintype (BSimState H) := by
  let b := blockWidth Γ
  let e : BSimState H ≃
      Unit ⊕ Q ⊕ (Q × Γ) ⊕ (Fin b × (Fin b → Bool) × BReadCont H) ⊕
      (Fin b × BlockSym Γ × BReadCont H) ⊕ (Fin b × BlockSym Γ × BCont H) ⊕
      (Fin b × BCont H) ⊕ (Fin (b + 2) × BCont H) ⊕ (Fin (b + 2) × BCont H) ⊕
      BCont H ⊕ (BlockSym Γ × BReadCont H) ⊕ PullTag H :=
    { toFun
        | .start => Sum.inl ()
        | .ready q => Sum.inr (Sum.inl q)
        | .dispatch q g => Sum.inr (Sum.inr (Sum.inl (q, g)))
        | .readFwd i v rc => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, v, rc))))
        | .readBack i s rc => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, s, rc)))))
        | .writeFwd i s k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, s, k))))))
        | .writeBack i k =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k)))))))
        | .moveL n k =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (n, k))))))))
        | .moveR n k =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
              (Sum.inl (n, k)))))))))
        | .exec k =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
              (Sum.inr (Sum.inl k)))))))))
        | .execRead s rc =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (Sum.inl (s, rc)))))))))))
        | .pullBit t =>
            Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
              (Sum.inr (Sum.inr (Sum.inr t))))))))))
      invFun
        | Sum.inl () => .start
        | Sum.inr (Sum.inl q) => .ready q
        | Sum.inr (Sum.inr (Sum.inl (q, g))) => .dispatch q g
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, v, rc)))) => .readFwd i v rc
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, s, rc))))) => .readBack i s rc
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, s, k)))))) => .writeFwd i s k
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k))))))) =>
            .writeBack i k
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (n, k)))))))) =>
            .moveL n k
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            (Sum.inl (n, k))))))))) => .moveR n k
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            (Sum.inr (Sum.inl k))))))))) => .exec k
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (Sum.inl (s, rc))))))))))) => .execRead s rc
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
            (Sum.inr (Sum.inr (Sum.inr t)))))))))) => .pullBit t
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with ⟨⟩ | _ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ |
          ⟨_, _⟩ | _ | ⟨_, _⟩ | _ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Transition table of the compiled binary Turing machine for `H : HalfTapeNTM Q Γ`. -/
@[simp, expose] noncomputable def bSimTr (H : HalfTapeNTM Q Γ) :
    BSimState H → Bool → List (Bool × TMDir × Option (BSimState H))
  | .start, c =>
      [(c, .stay, some (.moveL ⟨blockWidth Γ, by omega⟩ .startWriteRight))]
  | .ready q, c =>
      [(c, .stay, some (.readFwd ⟨0, blockWidth_pos Γ⟩ (fun _ => false) (.afterRead q)))]
  | .dispatch q g, c =>
      ((H.tr q g).zipIdx).filterMap fun p =>
        match p.1 with
        | .localAct w dir next =>
            some (c, .stay,
              some (.writeFwd ⟨0, blockWidth_pos Γ⟩ (some (some w)) (.afterWrite dir next)))
        | .pullRaw _ =>
            if h : p.2 < halfMaxAct H then
              some (c, .stay,
                some (.moveR ⟨blockWidth Γ, by omega⟩
                  (.readNow (.pullSeek (q, g, ⟨p.2, h⟩)))))
            else none
  | .readFwd i buf rc, c =>
      let buf' := Function.update buf i c
      if h : i.val + 1 < blockWidth Γ then
        [(c, .right, some (.readFwd ⟨i.val + 1, h⟩ buf' rc))]
      else
        [(c, .stay, some (.readBack i (decodeBlock buf') rc))]
  | .readBack i s rc, c =>
      if h : 0 < i.val then
        [(c, .left, some (.readBack ⟨i.val - 1, by omega⟩ s rc))]
      else
        [(c, .stay, some (.execRead s rc))]
  | .writeFwd i s k, _ =>
      let bit := encodeBlock s i
      if h : i.val + 1 < blockWidth Γ then
        [(bit, .right, some (.writeFwd ⟨i.val + 1, h⟩ s k))]
      else
        [(bit, .stay, some (.writeBack i k))]
  | .writeBack i k, c =>
      if h : 0 < i.val then
        [(c, .left, some (.writeBack ⟨i.val - 1, by omega⟩ k))]
      else
        [(c, .stay, some (.exec k))]
  | .moveL n k, c =>
      if h : 0 < n.val then
        [(c, .left, some (.moveL ⟨n.val - 1, by omega⟩ k))]
      else
        [(c, .stay, some (.exec k))]
  | .moveR n k, c =>
      if h : 0 < n.val then
        [(c, .right, some (.moveR ⟨n.val - 1, by omega⟩ k))]
      else
        [(c, .stay, some (.exec k))]
  | .exec k, c =>
      match k with
      | .startWriteRight =>
          [(c, .stay, some (.writeFwd ⟨0, blockWidth_pos Γ⟩ (some none) .startMoveBlank))]
      | .startMoveBlank =>
          [(c, .stay, some (.moveL ⟨blockWidth Γ, by omega⟩ .startWriteBlank))]
      | .startWriteBlank =>
          [(c, .stay, some (.writeFwd ⟨0, blockWidth_pos Γ⟩ (some (some H.blank)) .startMoveLeft))]
      | .startMoveLeft =>
          [(c, .stay, some (.moveL ⟨blockWidth Γ, by omega⟩ .startWriteLeft))]
      | .startWriteLeft =>
          [(c, .stay, some (.writeFwd ⟨0, blockWidth_pos Γ⟩ none .startDone))]
      | .startDone =>
          [(c, .stay, some (.moveR ⟨blockWidth Γ, by omega⟩ (.enterReady H.q0)))]
      | .afterWrite dir next =>
          match next with
          | none => [(c, .stay, none)]
          | some q' =>
              match dir with
              | .stay => [(c, .stay, some (.ready q'))]
              | .right =>
                  [(c, .stay, some (.moveR ⟨blockWidth Γ, by omega⟩
                    (.readNow (.checkRight q'))))]
              | .left =>
                  [(c, .stay, some (.moveL ⟨blockWidth Γ, by omega⟩
                    (.readNow (.checkLeft q'))))]
      | .enterReady q => [(c, .stay, some (.ready q))]
      | .readNow rc =>
          [(c, .stay, some (.readFwd ⟨0, blockWidth_pos Γ⟩ (fun _ => false) rc))]
      | .extMoveLeft q' =>
          [(c, .stay, some (.moveL ⟨blockWidth Γ, by omega⟩ (.extWriteLeft q')))]
      | .extWriteLeft q' =>
          [(c, .stay, some (.writeFwd ⟨0, blockWidth_pos Γ⟩ none (.extReturn q')))]
      | .extReturn q' =>
          [(c, .stay, some (.moveR ⟨blockWidth Γ, by omega⟩ (.enterReady q')))]
      | .pullReadBit tag => [(c, .stay, some (.pullBit tag))]
      | .pullShiftWrite tag bit s =>
          [(c, .stay, some (.writeFwd ⟨0, blockWidth_pos Γ⟩ s
            (.pullShiftNext tag bit (s == none))))]
      | .pullShiftNext tag bit isLeft =>
          if isLeft then
            [(c, .stay, some (.moveR ⟨blockWidth Γ, by omega⟩
              (.readNow (.pullReturn tag bit))))]
          else
            [(c, .stay, some (.moveL ⟨blockWidth Γ + 1, by omega⟩
              (.readNow (.pullShift tag bit))))]
      | .pullReturnDone tag bit =>
          [(c, .stay, some (.ready (tag.nextState H bit)))]
  | .execRead s rc, c =>
      match rc with
      | .afterRead q =>
          match s with
          | some (some g) => [(c, .stay, some (.dispatch q g))]
          | _ => []
      | .checkRight q' =>
          match s with
          | some none =>
              [(c, .stay, some (.moveL ⟨blockWidth Γ, by omega⟩ (.enterReady q')))]
          | _ => [(c, .stay, some (.ready q'))]
      | .checkLeft q' =>
          match s with
          | none =>
              [(c, .stay, some (.writeFwd ⟨0, blockWidth_pos Γ⟩ (some (some H.blank))
                (.extMoveLeft q')))]
          | _ => [(c, .stay, some (.ready q'))]
      | .pullSeek tag =>
          match s with
          | some none =>
              [(c, .stay, some (.moveR ⟨blockWidth Γ, by omega⟩ (.pullReadBit tag)))]
          | _ =>
              [(c, .stay, some (.moveR ⟨blockWidth Γ, by omega⟩ (.readNow (.pullSeek tag))))]
      | .pullShift tag bit =>
          [(c, .stay, some (.moveR ⟨1, by omega⟩ (.pullShiftWrite tag bit s)))]
      | .pullReturn tag bit =>
          match s with
          | some none =>
              [(c, .stay, some (.moveL ⟨blockWidth Γ, by omega⟩ (.pullReturnDone tag bit)))]
          | _ =>
              [(c, .stay, some (.moveR ⟨blockWidth Γ, by omega⟩
                (.readNow (.pullReturn tag bit))))]
  | .pullBit tag, c =>
      [(c, .stay, some (.moveL ⟨blockWidth Γ, by omega⟩ (.readNow (.pullShift tag c))))]

/-- Compiled single-tape binary Turing machine simulating `H : HalfTapeNTM Q Γ`. -/
@[expose] noncomputable def halfToBinaryNTM (H : HalfTapeNTM Q Γ) : BinaryNTM :=
  BinaryNTM.ofFintype (BSimState.start (H := H)) (bSimTr H)
/-- Embedded binary-TM configuration for `halfToBinaryNTM H`. -/
@[expose] noncomputable def bCfg (H : HalfTapeNTM Q Γ) (s : Option (BSimState H))
    (tape : ℤ → Bool) (pos : ℤ) : TMCfg (halfToBinaryNTM H).numStates :=
  ofFintypeCfg (BSimState.start (H := H)) s tape pos
theorem halfToBinaryNTM_val (H : HalfTapeNTM Q Γ) :
    halfToBinaryNTM H = BinaryNTM.ofFintype (BSimState.start (H := H)) (bSimTr H) := rfl
theorem bCfg_val (H : HalfTapeNTM Q Γ) (s : Option (BSimState H)) (tape : ℤ → Bool) (pos : ℤ) :
    bCfg H s tape pos = ofFintypeCfg (BSimState.start (H := H)) s tape pos := rfl
theorem bSimTr_dispatch (H : HalfTapeNTM Q Γ) (q : Q) (g : Γ) (c : Bool) :
    bSimTr H (.dispatch q g) c = ((H.tr q g).zipIdx).filterMap fun p =>
      match p.1 with
      | .localAct w dir next =>
          some (c, .stay,
            some (.writeFwd ⟨0, blockWidth_pos Γ⟩ (some (some w)) (.afterWrite dir next)))
      | .pullRaw _ =>
          if h : p.2 < halfMaxAct H then
            some (c, .stay,
              some (.moveR ⟨blockWidth Γ, by omega⟩ (.readNow (.pullSeek (q, g, ⟨p.2, h⟩)))))
          else none := rfl

/-! ## 5. Four Macro `DetPath` Lemmas (`moveL`, `moveR`, `readBlock`, `writeBlock`) -/

theorem detPath_moveL (H : HalfTapeNTM Q Γ) (n : Fin (blockWidth Γ + 2))
    (k : BCont H) (tape : ℤ → Bool) (pos : ℤ) :
    (halfToBinaryNTM H).DetPath (n.val + 1)
      (bCfg H (some (.moveL n k)) tape pos) (bCfg H (some (.exec k)) tape (pos - n.val)) := by
  rcases n with ⟨m, hm⟩
  induction m generalizing pos with
  | zero => simp only [Nat.cast_zero, sub_zero]; exact ofFintype_detPath_stay (by simp)
  | succ m ih =>
    have h1 : (halfToBinaryNTM H).DetPath 1 (bCfg H (some (.moveL ⟨m + 1, hm⟩ k)) tape pos)
        (bCfg H (some (.moveL ⟨m, by omega⟩ k)) tape (pos - 1)) := by
      have h := ofFintype_detPath_single (s0 := BSimState.start (H := H)) (tr := bSimTr H)
        (s := .moveL ⟨m + 1, hm⟩ k) (tape := tape) (pos := pos) (w := tape pos) (d := .left)
        (s' := some (.moveL ⟨m, by omega⟩ k)) (by simp)
      simpa [halfToBinaryNTM, bCfg, Function.update_eq_self, sub_eq_add_neg] using h
    have htr := h1.trans (ih (pos - 1) (by omega))
    rw [show pos - 1 - (m : ℤ) = pos - ((m + 1 : ℕ) : ℤ) by push_cast; ring] at htr
    simpa [Nat.add_comm] using htr

theorem detPath_moveR (H : HalfTapeNTM Q Γ) (n : Fin (blockWidth Γ + 2))
    (k : BCont H) (tape : ℤ → Bool) (pos : ℤ) :
    (halfToBinaryNTM H).DetPath (n.val + 1)
      (bCfg H (some (.moveR n k)) tape pos) (bCfg H (some (.exec k)) tape (pos + n.val)) := by
  rcases n with ⟨m, hm⟩
  induction m generalizing pos with
  | zero => simp only [Nat.cast_zero, add_zero]; exact ofFintype_detPath_stay (by simp)
  | succ m ih =>
    have h1 : (halfToBinaryNTM H).DetPath 1 (bCfg H (some (.moveR ⟨m + 1, hm⟩ k)) tape pos)
        (bCfg H (some (.moveR ⟨m, by omega⟩ k)) tape (pos + 1)) := by
      have h := ofFintype_detPath_single (s0 := BSimState.start (H := H)) (tr := bSimTr H)
        (s := .moveR ⟨m + 1, hm⟩ k) (tape := tape) (pos := pos) (w := tape pos) (d := .right)
        (s' := some (.moveR ⟨m, by omega⟩ k)) (by simp)
      simpa [halfToBinaryNTM, bCfg, Function.update_eq_self] using h
    have htr := h1.trans (ih (pos + 1) (by omega))
    rw [show pos + 1 + (m : ℤ) = pos + ((m + 1 : ℕ) : ℤ) by push_cast; ring] at htr
    simpa [Nat.add_comm] using htr

private theorem detPath_readBack (H : HalfTapeNTM Q Γ) (i : Fin (blockWidth Γ))
    (s : BlockSym Γ) (rc : BReadCont H) (tape : ℤ → Bool) (pos : ℤ) :
    (halfToBinaryNTM H).DetPath (i.val + 1)
      (bCfg H (some (.readBack i s rc)) tape (pos + i.val))
      (bCfg H (some (.execRead s rc)) tape pos) := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero => simp only [Nat.cast_zero, add_zero]; exact ofFintype_detPath_stay (by simp)
  | succ m ih =>
    have h1 : (halfToBinaryNTM H).DetPath 1
        (bCfg H (some (.readBack ⟨m + 1, hm⟩ s rc)) tape (pos + ((m + 1 : ℕ) : ℤ)))
        (bCfg H (some (.readBack ⟨m, by omega⟩ s rc)) tape (pos + (m : ℤ))) := by
      have h := ofFintype_detPath_single (s0 := BSimState.start (H := H)) (tr := bSimTr H)
        (s := .readBack ⟨m + 1, hm⟩ s rc) (tape := tape) (pos := pos + ((m + 1 : ℕ) : ℤ))
        (w := tape (pos + ((m + 1 : ℕ) : ℤ))) (d := .left)
        (s' := some (.readBack ⟨m, by omega⟩ s rc)) (by simp)
      rw [show pos + ((m + 1 : ℕ) : ℤ) + TMDir.left.toInt = pos + (m : ℤ) by simp; omega,
        Function.update_eq_self] at h
      exact h
    simpa [Nat.add_comm] using h1.trans (ih (by omega))

private theorem detPath_writeBack (H : HalfTapeNTM Q Γ) (i : Fin (blockWidth Γ))
    (k : BCont H) (tape : ℤ → Bool) (pos : ℤ) :
    (halfToBinaryNTM H).DetPath (i.val + 1)
      (bCfg H (some (.writeBack i k)) tape (pos + i.val)) (bCfg H (some (.exec k)) tape pos) := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero => simp only [Nat.cast_zero, add_zero]; exact ofFintype_detPath_stay (by simp)
  | succ m ih =>
    have h1 : (halfToBinaryNTM H).DetPath 1
        (bCfg H (some (.writeBack ⟨m + 1, hm⟩ k)) tape (pos + ((m + 1 : ℕ) : ℤ)))
        (bCfg H (some (.writeBack ⟨m, by omega⟩ k)) tape (pos + (m : ℤ))) := by
      have h := ofFintype_detPath_single (s0 := BSimState.start (H := H)) (tr := bSimTr H)
        (s := .writeBack ⟨m + 1, hm⟩ k) (tape := tape) (pos := pos + ((m + 1 : ℕ) : ℤ))
        (w := tape (pos + ((m + 1 : ℕ) : ℤ))) (d := .left)
        (s' := some (.writeBack ⟨m, by omega⟩ k)) (by simp)
      rw [show pos + ((m + 1 : ℕ) : ℤ) + TMDir.left.toInt = pos + (m : ℤ) by simp; omega,
        Function.update_eq_self] at h
      exact h
    simpa [Nat.add_comm] using h1.trans (ih (by omega))

theorem detPath_readBlock (H : HalfTapeNTM Q Γ) (rc : BReadCont H)
    (tape : ℤ → Bool) (pos : ℤ) (s : BlockSym Γ)
    (hblock : ∀ j : Fin (blockWidth Γ), tape (pos + j.val) = encodeBlock s j) :
    (halfToBinaryNTM H).DetPath (2 * blockWidth Γ)
      (bCfg H (some (.readFwd ⟨0, blockWidth_pos Γ⟩ (fun _ => false) rc)) tape pos)
      (bCfg H (some (.execRead s rc)) tape pos) := by
  let b := blockWidth Γ
  have haux : ∀ (rem : ℕ) (i : ℕ) (hi : i < b) (hrem : i + rem = b - 1)
      (buf : Fin b → Bool),
      (∀ j : Fin b, j.val < i → buf j = encodeBlock s j) →
      (halfToBinaryNTM H).DetPath (rem + 1 + b)
        (bCfg H (some (.readFwd ⟨i, hi⟩ buf rc)) tape (pos + i))
        (bCfg H (some (.execRead s rc)) tape pos) := by
    intro rem
    induction rem with
    | zero =>
      intro i hi hrem buf hbuf
      have hi_eq : i = b - 1 := by omega
      have hnot : ¬ (i + 1 < b) := by omega
      have hbuf' : Function.update buf ⟨i, hi⟩ (tape (pos + i)) = encodeBlock s := by
        funext j
        by_cases hj : j = ⟨i, hi⟩
        · subst hj
          simpa using hblock ⟨i, hi⟩
        · have hjlt : j.val < i := by
            have hne : j.val ≠ i := fun h => hj (Fin.ext h)
            omega
          simp [Function.update, hj, hbuf j hjlt]
      have h1 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.readFwd ⟨i, hi⟩ buf rc)) tape (pos + i))
          (bCfg H (some (.readBack ⟨i, hi⟩ s rc)) tape (pos + i)) := by
        have htr : bSimTr H (.readFwd ⟨i, hi⟩ buf rc) (tape (pos + i)) =
            [(tape (pos + i), .stay, some (.readBack ⟨i, hi⟩ s rc))] := by
          simp only [bSimTr, b, hnot, ↓reduceDIte, hbuf', decodeBlock_encodeBlock]
        exact ofFintype_detPath_stay htr
      have h2 := detPath_readBack H ⟨i, hi⟩ s rc tape pos
      have hlen : 1 + (i + 1) = 0 + 1 + b := by have := blockWidth_pos Γ; omega
      rw [← hlen]
      exact h1.trans h2
    | succ rem ih =>
      intro i hi hrem buf hbuf
      have hlt : i + 1 < b := by omega
      let buf' := Function.update buf ⟨i, hi⟩ (tape (pos + i))
      have h1 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.readFwd ⟨i, hi⟩ buf rc)) tape (pos + i))
          (bCfg H (some (.readFwd ⟨i + 1, hlt⟩ buf' rc)) tape (pos + ((i + 1 : ℕ) : ℤ))) := by
        have h := ofFintype_detPath_single (s0 := BSimState.start (H := H)) (tr := bSimTr H)
          (s := .readFwd ⟨i, hi⟩ buf rc) (tape := tape) (pos := pos + i)
          (w := tape (pos + i)) (d := .right)
          (s' := some (.readFwd ⟨i + 1, hlt⟩ buf' rc))
          (by simp only [bSimTr, b, hlt, ↓reduceDIte, buf'])
        have hpos : pos + (i : ℤ) + TMDir.right.toInt = pos + ((i + 1 : ℕ) : ℤ) := by simp; omega
        rw [hpos] at h; simpa [halfToBinaryNTM, bCfg, Function.update_eq_self] using h
      have hbuf' : ∀ j : Fin b, j.val < i + 1 → buf' j = encodeBlock s j := by
        intro j hj; by_cases hjeq : j = ⟨i, hi⟩
        · subst hjeq; simpa [buf'] using hblock ⟨i, hi⟩
        · have hjlt : j.val < i := by have hne : j.val ≠ i := fun h => hjeq (Fin.ext h); omega
          simp [buf', hjeq, hbuf j hjlt]
      have h2 := ih (i + 1) hlt (by omega) buf' hbuf'
      have hlen : 1 + (rem + 1 + b) = rem + 1 + 1 + b := by omega
      rw [← hlen]
      exact h1.trans h2
  have hb := blockWidth_pos Γ
  have h := haux (b - 1) 0 hb (by omega) (fun _ => false) (fun j hj => by omega)
  have hlen : b - 1 + 1 + b = 2 * b := by omega
  rw [hlen] at h
  simpa using h

/-- Overwrite `[pos, pos + b - 1]` with `encodeBlock s`. -/
@[expose] noncomputable def writeBlockTape (tape : ℤ → Bool) (pos : ℤ) (s : BlockSym Γ) :
    ℤ → Bool :=
  fun x =>
    if h : pos ≤ x ∧ x < pos + blockWidth Γ then
      encodeBlock s ⟨(x - pos).toNat, by omega⟩
    else
      tape x

omit [DecidableEq Γ] in
theorem writeBlockTape_in (tape : ℤ → Bool) (pos : ℤ) (s : BlockSym Γ)
    (j : Fin (blockWidth Γ)) :
    writeBlockTape tape pos s (pos + j.val) = encodeBlock s j := by
  unfold writeBlockTape
  have h1 : pos ≤ pos + (j.val : ℤ) ∧ pos + (j.val : ℤ) < pos + (blockWidth Γ : ℤ) := by
    have := j.isLt; omega
  simp only [h1, and_self, ↓reduceDIte]
  congr 1; exact Fin.ext (by simp)

omit [DecidableEq Γ] in
theorem writeBlockTape_out (tape : ℤ → Bool) (pos : ℤ) (s : BlockSym Γ) {x : ℤ}
    (hx : x < pos ∨ pos + blockWidth Γ ≤ x) :
    writeBlockTape tape pos s x = tape x := by
  unfold writeBlockTape
  have hnot : ¬ (pos ≤ x ∧ x < pos + (blockWidth Γ : ℤ)) := by omega
  simp [hnot]

theorem detPath_writeBlock (H : HalfTapeNTM Q Γ) (k : BCont H)
    (tape : ℤ → Bool) (pos : ℤ) (s : BlockSym Γ) :
    (halfToBinaryNTM H).DetPath (2 * blockWidth Γ)
      (bCfg H (some (.writeFwd ⟨0, blockWidth_pos Γ⟩ s k)) tape pos)
      (bCfg H (some (.exec k)) (writeBlockTape tape pos s) pos) := by
  let b := blockWidth Γ
  have haux : ∀ (rem : ℕ) (i : ℕ) (hi : i < b) (hrem : i + rem = b - 1)
      (curTape : ℤ → Bool),
      (∀ x : ℤ, x < pos ∨ pos + i ≤ x → curTape x = tape x) →
      (∀ j : Fin b, j.val < i → curTape (pos + j.val) = encodeBlock s j) →
      (halfToBinaryNTM H).DetPath (rem + 1 + b)
        (bCfg H (some (.writeFwd ⟨i, hi⟩ s k)) curTape (pos + i))
        (bCfg H (some (.exec k)) (writeBlockTape tape pos s) pos) := by
    intro rem
    induction rem with
    | zero =>
      intro i hi hrem curTape hout hin
      have hnot : ¬ (i + 1 < b) := by omega
      let tape' := Function.update curTape (pos + i) (encodeBlock s ⟨i, hi⟩)
      have htape' : tape' = writeBlockTape tape pos s := by
        funext x
        by_cases hxi : x = pos + (i : ℤ)
        · subst hxi; simp only [tape', Function.update_self]
          exact (writeBlockTape_in tape pos s ⟨i, hi⟩).symm
        · simp only [tape', Function.update_of_ne hxi]
          by_cases hrange : pos ≤ x ∧ x < pos + (b : ℤ)
          · let j : Fin b := ⟨(x - pos).toNat, by omega⟩
            have hjx : pos + (j.val : ℤ) = x := by simp [j]; omega
            have hjlt : j.val < i := by have : j.val ≠ i := fun heq => hxi (by omega); omega
            have h1 : curTape x = encodeBlock s j := by rw [← hjx]; exact hin j hjlt
            have h2 : writeBlockTape tape pos s x = encodeBlock s j := by
              rw [← hjx]; exact writeBlockTape_in tape pos s j
            rw [h1, h2]
          · rw [hout x (by omega), writeBlockTape_out tape pos s (by omega)]
      have h1 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.writeFwd ⟨i, hi⟩ s k)) curTape (pos + i))
          (bCfg H (some (.writeBack ⟨i, hi⟩ k)) (writeBlockTape tape pos s) (pos + i)) := by
        have h := ofFintype_detPath_single (s0 := BSimState.start (H := H)) (tr := bSimTr H)
          (s := .writeFwd ⟨i, hi⟩ s k) (tape := curTape) (pos := pos + i)
          (w := encodeBlock s ⟨i, hi⟩) (d := .stay) (s' := some (.writeBack ⟨i, hi⟩ k))
          (by simp only [bSimTr, b, hnot, ↓reduceDIte])
        simpa [halfToBinaryNTM, bCfg, ← htape', tape'] using h
      have h2 := detPath_writeBack H ⟨i, hi⟩ k (writeBlockTape tape pos s) pos
      have hlen : 1 + (i + 1) = 0 + 1 + b := by have := blockWidth_pos Γ; omega
      rw [← hlen]; exact h1.trans h2
    | succ rem ih =>
      intro i hi hrem curTape hout hin
      have hlt : i + 1 < b := by omega
      let tape' := Function.update curTape (pos + i) (encodeBlock s ⟨i, hi⟩)
      have h1 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.writeFwd ⟨i, hi⟩ s k)) curTape (pos + i))
          (bCfg H (some (.writeFwd ⟨i + 1, hlt⟩ s k)) tape' (pos + ((i + 1 : ℕ) : ℤ))) := by
        have h := ofFintype_detPath_single (s0 := BSimState.start (H := H)) (tr := bSimTr H)
          (s := .writeFwd ⟨i, hi⟩ s k) (tape := curTape) (pos := pos + i)
          (w := encodeBlock s ⟨i, hi⟩) (d := .right)
          (s' := some (.writeFwd ⟨i + 1, hlt⟩ s k))
          (by simp only [bSimTr, b, hlt, ↓reduceDIte])
        have hpos : pos + (i : ℤ) + TMDir.right.toInt = pos + ((i + 1 : ℕ) : ℤ) := by simp; omega
        rw [hpos] at h; simpa [halfToBinaryNTM, bCfg, tape'] using h
      have hout' : ∀ x : ℤ, x < pos ∨ pos + ((i + 1 : ℕ) : ℤ) ≤ x → tape' x = tape x := by
        intro x hx; have hne : x ≠ pos + (i : ℤ) := by omega
        simp only [tape', Function.update_of_ne hne]; exact hout x (by omega)
      have hin' : ∀ j : Fin b, j.val < i + 1 → tape' (pos + j.val) = encodeBlock s j := by
        intro j hj; by_cases hjeq : j.val = i
        · have hjfin : j = ⟨i, hi⟩ := Fin.ext hjeq; subst hjfin; simp [tape']
        · have hne : pos + (j.val : ℤ) ≠ pos + (i : ℤ) := by omega
          simp only [tape', Function.update_of_ne hne]; exact hin j (by omega)
      have h2 := ih (i + 1) hlt (by omega) tape' hout' hin'
      have hlen : 1 + (rem + 1 + b) = rem + 1 + 1 + b := by omega
      rw [← hlen]; exact h1.trans h2
  have hb := blockWidth_pos Γ
  have h := haux (b - 1) 0 hb (by omega) tape (fun _ _ => rfl) (fun j hj => by omega)
  have hlen : b - 1 + 1 + b = 2 * b := by omega
  rw [hlen] at h; simpa using h

/-! ## 6. Block-Tape Invariant, Startup, and Step Simulation -/
/-- Invariant relating a `HalfTapeNTM` tape `(cells, rawPos)` to its binary block-encoded `tape`. -/
structure BlockTapeRel (raw : ℤ → Bool) (cells : List Γ) (rawPos : ℕ) (tape : ℤ → Bool) :
    Prop where
  raw_ok : ∀ i : ℤ, (rawPos : ℤ) ≤ i → tape i = raw i
  rightWall_ok : ∀ j : Fin (blockWidth Γ),
    tape ((rawPos : ℤ) - blockWidth Γ + j.val) = encodeBlock (some none) j
  cells_ok : ∀ (k : ℕ) (hk : k < cells.length) (j : Fin (blockWidth Γ)),
    tape ((rawPos : ℤ) - ((k + 2 : ℕ) : ℤ) * blockWidth Γ + j.val) =
      encodeBlock (some (some cells[k])) j
  leftWall_ok : ∀ j : Fin (blockWidth Γ),
    tape ((rawPos : ℤ) - ((cells.length + 2 : ℕ) : ℤ) * blockWidth Γ + j.val) =
      encodeBlock none j

theorem detPath_startup (H : HalfTapeNTM Q Γ) (u : List Bool) :
    ∃ s ≤ 10 * blockWidth Γ + 12,
      ∃ tape',
        (halfToBinaryNTM H).DetPath s
          ((halfToBinaryNTM H).initCfg u)
          (bCfg H (some (.ready H.q0)) tape' (blockHeadPos Γ 0 0)) ∧
        BlockTapeRel (fun i => if 0 ≤ i then u.getD i.toNat false else false)
          [H.blank] 0 tape' := by
  let b := blockWidth Γ
  let raw : ℤ → Bool := fun i => if 0 ≤ i then u.getD i.toNat false else false
  have hinit : (halfToBinaryNTM H).initCfg u = bCfg H (some .start) raw 0 :=
    ofFintype_initCfg _ _ u
  rw [hinit]
  have h1 : (halfToBinaryNTM H).DetPath 1
      (bCfg H (some .start) raw 0)
      (bCfg H (some (.moveL ⟨b, by omega⟩ .startWriteRight)) raw 0) :=
    ofFintype_detPath_stay (by simp [bSimTr, b])
  have h2 := detPath_moveL H ⟨b, by omega⟩ .startWriteRight raw 0
  have h3 : (halfToBinaryNTM H).DetPath 1
      (bCfg H (some (.exec .startWriteRight)) raw (0 - b))
      (bCfg H (some (.writeFwd ⟨0, blockWidth_pos Γ⟩ (some none) .startMoveBlank)) raw (-b)) := by
    simpa [halfToBinaryNTM, bCfg] using ofFintype_detPath_stay (s0 := BSimState.start (H := H))
      (tr := bSimTr H) (s := .exec .startWriteRight) (tape := raw) (pos := -b) (by simp [bSimTr])
  let t1 := writeBlockTape raw (-b) (some none : BlockSym Γ)
  have h4 := detPath_writeBlock H .startMoveBlank raw (-b) (some none)
  have h5 : (halfToBinaryNTM H).DetPath 1
      (bCfg H (some (.exec .startMoveBlank)) t1 (-b))
      (bCfg H (some (.moveL ⟨b, by omega⟩ .startWriteBlank)) t1 (-b)) :=
    ofFintype_detPath_stay (by simp [bSimTr, b])
  have h6 := detPath_moveL H ⟨b, by omega⟩ .startWriteBlank t1 (-b)
  have h7 : (halfToBinaryNTM H).DetPath 1
      (bCfg H (some (.exec .startWriteBlank)) t1 (-(b : ℤ) - b))
      (bCfg H (some (.writeFwd ⟨0, blockWidth_pos Γ⟩ (some (some H.blank)) .startMoveLeft))
        t1 (-(2 * b : ℤ))) := by
    have hp : -(b : ℤ) - (b : ℤ) = -(2 * (b : ℤ)) := by ring
    rw [hp]
    exact ofFintype_detPath_stay (by simp [bSimTr, b])
  let t2 := writeBlockTape t1 (-(2 * b)) (some (some H.blank))
  have h8 := detPath_writeBlock H .startMoveLeft t1 (-(2 * b)) (some (some H.blank))
  have h9 : (halfToBinaryNTM H).DetPath 1
      (bCfg H (some (.exec .startMoveLeft)) t2 (-(2 * b)))
      (bCfg H (some (.moveL ⟨b, by omega⟩ .startWriteLeft)) t2 (-(2 * b))) :=
    ofFintype_detPath_stay (by simp [bSimTr, b])
  have h10 := detPath_moveL H ⟨b, by omega⟩ .startWriteLeft t2 (-(2 * b))
  have h11 : (halfToBinaryNTM H).DetPath 1
      (bCfg H (some (.exec .startWriteLeft)) t2 (-(2 * (b : ℤ)) - b))
      (bCfg H (some (.writeFwd ⟨0, blockWidth_pos Γ⟩ none .startDone)) t2 (-(3 * b : ℤ))) := by
    have hp : -(2 * (b : ℤ)) - (b : ℤ) = -(3 * (b : ℤ)) := by ring
    rw [hp]
    exact ofFintype_detPath_stay (by simp [bSimTr, b])
  let t3 := writeBlockTape t2 (-(3 * b)) (none : BlockSym Γ)
  have h12 := detPath_writeBlock H .startDone t2 (-(3 * b)) none
  have h13 : (halfToBinaryNTM H).DetPath 1
      (bCfg H (some (.exec .startDone)) t3 (-(3 * b)))
      (bCfg H (some (.moveR ⟨b, by omega⟩ (.enterReady H.q0))) t3 (-(3 * b))) :=
    ofFintype_detPath_stay (by simp [bSimTr, b])
  have h14 := detPath_moveR H ⟨b, by omega⟩ (.enterReady H.q0) t3 (-(3 * b))
  have h15 : (halfToBinaryNTM H).DetPath 1
      (bCfg H (some (.exec (.enterReady H.q0))) t3 (-(3 * (b : ℤ)) + b))
      (bCfg H (some (.ready H.q0)) t3 (blockHeadPos Γ 0 0)) := by
    have hp : -(3 * (b : ℤ)) + (b : ℤ) = blockHeadPos Γ 0 0 := by
      simp [blockHeadPos, b]; ring
    rw [hp]
    exact ofFintype_detPath_stay (by simp [bSimTr])
  have hpath := (((((((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans
    h7).trans h8).trans h9).trans h10).trans h11).trans h12).trans h13).trans h14).trans h15
  refine ⟨_, by dsimp only; omega, t3, hpath, ?_⟩
  have hbpos : 0 < b := blockWidth_pos Γ
  refine ⟨fun i hi => ?_, fun j => ?_, fun k hk j => ?_, fun j => ?_⟩
  · rw [show t3 i = t2 i from writeBlockTape_out t2 (-(3 * b)) none (by omega),
      show t2 i = t1 i from writeBlockTape_out t1 (-(2 * b)) (some (some H.blank)) (by omega),
      show t1 i = raw i from writeBlockTape_out raw (-b) (some none) (by omega)]
  · have hjl := j.isLt
    rw [show t3 ((0 : ℕ) - b + j.val) = t2 ((0 : ℕ) - b + j.val) from
        writeBlockTape_out t2 (-(3 * b)) none (by omega),
      show t2 ((0 : ℕ) - b + j.val) = t1 ((0 : ℕ) - b + j.val) from
        writeBlockTape_out t1 (-(2 * b)) (some (some H.blank)) (by omega)]
    simpa [t1] using writeBlockTape_in raw (-b) (some none) j
  · have hk0 : k = 0 := by simp at hk; omega
    subst hk0; have hjl := j.isLt
    rw [show t3 ((0 : ℕ) - ((0 + 2 : ℕ) : ℤ) * b + j.val) =
        t2 ((0 : ℕ) - ((0 + 2 : ℕ) : ℤ) * b + j.val) from
      writeBlockTape_out t2 (-(3 * b)) none (by omega)]
    have hp : (0 : ℤ) - ((0 + 2 : ℕ) : ℤ) * b + j.val = -(2 * (b : ℤ)) + j.val := by
      push_cast; ring
    rw [Nat.cast_zero, hp]
    simpa [t2] using writeBlockTape_in t1 (-(2 * b)) (some (some H.blank)) j
  · have hp : (0 : ℤ) - (([H.blank].length + 2 : ℕ) : ℤ) * b + j.val =
        -(3 * (b : ℤ)) + j.val := by simp
    rw [Nat.cast_zero, hp]
    simpa [t3] using writeBlockTape_in t2 (-(3 * b)) none j

/-- Deterministic simulation of a `pullRaw` action after stepping into
`moveR b (readNow (pullSeek tag))`. -/
theorem detPath_pullRaw (H : HalfTapeNTM Q Γ) (raw : ℤ → Bool)
    (cells : List Γ) (head rawPos : ℕ) (hhead : head < cells.length)
    (tape : ℤ → Bool) (hrel : BlockTapeRel raw cells rawPos tape) (tag : PullTag H) :
    ∃ s ≤ (12 * cells.length + 20) * blockWidth Γ + (18 * cells.length + 30),
      ∃ tape',
        (halfToBinaryNTM H).DetPath s
          (bCfg H (some (.moveR ⟨blockWidth Γ, by omega⟩ (.readNow (.pullSeek tag)))) tape
            (blockHeadPos Γ rawPos head))
          (bCfg H (some (.ready (tag.nextState H (raw rawPos)))) tape'
            (blockHeadPos Γ (rawPos + 1) 0)) ∧
        BlockTapeRel raw cells (rawPos + 1) tape' := by
  let b := blockWidth Γ
  have hbpos : 0 < b := blockWidth_pos Γ
  -- Step A: seek right from `head` to `RightWall` at `rawPos - b`, then read `bit` at `rawPos`
  have hseek : ∀ (h : ℕ), h < cells.length →
      ∃ s ≤ (3 * h + 5) * b + 3 * h + 7,
        (halfToBinaryNTM H).DetPath s
          (bCfg H (some (.moveR ⟨b, by omega⟩ (.readNow (.pullSeek tag)))) tape
            (blockHeadPos Γ rawPos h))
          (bCfg H (some (.exec (.readNow (.pullShift tag (raw rawPos))))) tape
            ((rawPos : ℤ) - b)) := by
    intro h
    induction h with
    | zero =>
      intro _
      have h1 := detPath_moveR H ⟨b, by omega⟩ (.readNow (.pullSeek tag)) tape
        (blockHeadPos Γ rawPos 0)
      have hp1 : blockHeadPos Γ rawPos 0 + b = (rawPos : ℤ) - b := by
        simp [blockHeadPos, b]; ring
      rw [hp1] at h1
      have h2 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.exec (.readNow (.pullSeek tag)))) tape ((rawPos : ℤ) - b))
          (bCfg H (some (.readFwd ⟨0, hbpos⟩ (fun _ => false) (.pullSeek tag))) tape
            ((rawPos : ℤ) - b)) :=
        ofFintype_detPath_stay (by simp [bSimTr, b])
      have h3 := detPath_readBlock H (.pullSeek tag) tape ((rawPos : ℤ) - b) (some none)
        hrel.rightWall_ok
      have h4 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.execRead (some none) (.pullSeek tag))) tape ((rawPos : ℤ) - b))
          (bCfg H (some (.moveR ⟨b, by omega⟩ (.pullReadBit tag))) tape ((rawPos : ℤ) - b)) :=
        ofFintype_detPath_stay (by simp [bSimTr, b])
      have h5 := detPath_moveR H ⟨b, by omega⟩ (.pullReadBit tag) tape ((rawPos : ℤ) - b)
      have hp2 : (rawPos : ℤ) - b + b = (rawPos : ℤ) := by ring
      rw [hp2] at h5
      have h6 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.exec (.pullReadBit tag))) tape rawPos)
          (bCfg H (some (.pullBit tag)) tape rawPos) :=
        ofFintype_detPath_stay (by simp [bSimTr])
      have hraw : tape rawPos = raw rawPos := hrel.raw_ok rawPos le_rfl
      have h7 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.pullBit tag)) tape rawPos)
          (bCfg H (some (.moveL ⟨b, by omega⟩ (.readNow (.pullShift tag (raw rawPos))))) tape
            rawPos) :=
        ofFintype_detPath_stay (by simp [bSimTr, b, hraw])
      have h8 := detPath_moveL H ⟨b, by omega⟩ (.readNow (.pullShift tag (raw rawPos))) tape rawPos
      exact ⟨_, by dsimp only; omega, ((((((h1.trans h2).trans h3).trans h4).trans h5).trans
        h6).trans h7).trans h8⟩
    | succ h ih =>
      intro hh
      have h1 := detPath_moveR H ⟨b, by omega⟩ (.readNow (.pullSeek tag)) tape
        (blockHeadPos Γ rawPos (h + 1))
      have hp1 : blockHeadPos Γ rawPos (h + 1) + b = blockHeadPos Γ rawPos h := by
        simp [blockHeadPos, b]; ring
      rw [hp1] at h1
      have h2 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.exec (.readNow (.pullSeek tag)))) tape (blockHeadPos Γ rawPos h))
          (bCfg H (some (.readFwd ⟨0, hbpos⟩ (fun _ => false) (.pullSeek tag))) tape
            (blockHeadPos Γ rawPos h)) :=
        ofFintype_detPath_stay (by simp [bSimTr])
      have h3 := detPath_readBlock H (.pullSeek tag) tape (blockHeadPos Γ rawPos h)
        (some (some (cells[h]'(by omega)))) (hrel.cells_ok h (by omega))
      have h4 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.execRead (some (some (cells[h]'(by omega)))) (.pullSeek tag))) tape
            (blockHeadPos Γ rawPos h))
          (bCfg H (some (.moveR ⟨b, by omega⟩ (.readNow (.pullSeek tag)))) tape
            (blockHeadPos Γ rawPos h)) :=
        ofFintype_detPath_stay (by simp [bSimTr, b])
      obtain ⟨s', hs', hrest⟩ := ih (by omega)
      refine ⟨_, ?_, (((h1.trans h2).trans h3).trans h4).trans hrest⟩
      have hm : (3 * (h + 1) + 5) * b = (3 * h + 5) * b + 3 * b := by ring
      dsimp only; omega
  obtain ⟨sA, hsA, hA⟩ := hseek head hhead
  -- Step B: shift blocks `0, 1, ..., cells.length + 1` right by 1 cell
  let blkSym (k : ℕ) : BlockSym Γ :=
    if k = 0 then some none
    else if hk : k - 1 < cells.length then some (some cells[k - 1])
    else none
  let blkPos (k : ℕ) : ℤ := (rawPos : ℤ) - ((k + 1 : ℕ) : ℤ) * b
  let ShiftInv (k : ℕ) (t : ℤ → Bool) : Prop :=
    (∀ i : ℤ, ((rawPos + 1 : ℕ) : ℤ) ≤ i → t i = raw i) ∧
    (∀ j < k, ∀ idx : Fin b, t (blkPos j + 1 + idx.val) = encodeBlock (blkSym j) idx) ∧
    (∀ j, k ≤ j → j ≤ cells.length + 1 → ∀ idx : Fin b,
      t (blkPos j + idx.val) = encodeBlock (blkSym j) idx)
  have hShift0 : ShiftInv 0 tape := by
    refine ⟨fun i hi => hrel.raw_ok i (by omega), fun j hj => by omega, ?_⟩
    intro j _ hjle idx
    by_cases hj0 : j = 0
    · subst hj0
      simpa [blkPos, blkSym] using hrel.rightWall_ok idx
    · by_cases hjl : j - 1 < cells.length
      · have hjeq : (j + 1 : ℕ) = (j - 1) + 2 := by omega
        simp only [blkPos, blkSym, hj0, ↓reduceIte, hjl, ↓reduceDIte, hjeq]
        exact hrel.cells_ok (j - 1) hjl idx
      · have hjeq : j = cells.length + 1 := by omega
        subst hjeq
        simp only [blkPos, blkSym, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, lt_self_iff_false, ↓reduceDIte]
        exact hrel.leftWall_ok idx
  let bit := raw rawPos
  have hshiftLoop : ∀ (rem k : ℕ) (hrem : k + rem = cells.length + 1) (t : ℤ → Bool),
      ShiftInv k t →
      ∃ s ≤ (rem + 1) * (5 * b + 8),
        ∃ t',
          (halfToBinaryNTM H).DetPath s
            (bCfg H (some (.exec (.readNow (.pullShift tag bit)))) t (blkPos k))
            (bCfg H (some (.moveR ⟨b, by omega⟩ (.readNow (.pullReturn tag bit)))) t'
              (blkPos (cells.length + 1) + 1)) ∧
          ShiftInv (cells.length + 2) t' := by
    intro rem
    induction rem with
    | zero =>
      intro k hrem t hinv
      have hk : k = cells.length + 1 := by omega
      subst hk
      have hsym : blkSym (cells.length + 1) = none := by simp [blkSym]
      have h1 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.exec (.readNow (.pullShift tag bit)))) t (blkPos (cells.length + 1)))
          (bCfg H (some (.readFwd ⟨0, hbpos⟩ (fun _ => false) (.pullShift tag bit))) t
            (blkPos (cells.length + 1))) :=
        ofFintype_detPath_stay (by simp [bSimTr])
      have h2 := detPath_readBlock H (.pullShift tag bit) t (blkPos (cells.length + 1)) none
        (by simpa [hsym] using hinv.2.2 (cells.length + 1) le_rfl le_rfl)
      have h3 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.execRead none (.pullShift tag bit))) t (blkPos (cells.length + 1)))
          (bCfg H (some (.moveR ⟨1, by omega⟩ (.pullShiftWrite tag bit none))) t
            (blkPos (cells.length + 1))) :=
        ofFintype_detPath_stay (by simp [bSimTr])
      have h4 := detPath_moveR H ⟨1, by omega⟩ (.pullShiftWrite tag bit none) t
        (blkPos (cells.length + 1))
      have h5 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.exec (.pullShiftWrite tag bit none))) t
            (blkPos (cells.length + 1) + 1))
          (bCfg H (some (.writeFwd ⟨0, hbpos⟩ none (.pullShiftNext tag bit true))) t
            (blkPos (cells.length + 1) + 1)) :=
        ofFintype_detPath_stay (by simp [bSimTr])
      let t' := writeBlockTape t (blkPos (cells.length + 1) + 1) (none : BlockSym Γ)
      have h6 := detPath_writeBlock H (.pullShiftNext tag bit true) t
        (blkPos (cells.length + 1) + 1) none
      have h7 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.exec (.pullShiftNext tag bit true))) t'
            (blkPos (cells.length + 1) + 1))
          (bCfg H (some (.moveR ⟨b, by omega⟩ (.readNow (.pullReturn tag bit)))) t'
            (blkPos (cells.length + 1) + 1)) :=
        ofFintype_detPath_stay (by simp [bSimTr, b])
      refine ⟨_, by dsimp only; omega, t', (((((h1.trans h2).trans h3).trans h4).trans h5).trans
        h6).trans h7, ?_⟩
      refine ⟨?_, ?_, fun j hj1 hj2 => by omega⟩
      · intro i hi
        push_cast at hi
        have hout : i < blkPos (cells.length + 1) + 1 ∨
            blkPos (cells.length + 1) + 1 + (b : ℤ) ≤ i := by
          right
          simp only [blkPos]
          have hmul : (1 : ℤ) * (b : ℤ) ≤ ((cells.length + 1 + 1 : ℕ) : ℤ) * (b : ℤ) :=
            mul_le_mul_of_nonneg_right (by omega) (by omega)
          linarith
        dsimp only [t']; rw [writeBlockTape_out t _ _ hout]
        exact hinv.1 i (by push_cast; exact hi)
      · intro j hj idx
        by_cases hjeq : j = cells.length + 1
        · subst hjeq
          simpa [t', hsym] using writeBlockTape_in t (blkPos (cells.length + 1) + 1) none idx
        · have hjlt : j < cells.length + 1 := by omega
          have hidx := idx.isLt
          have hout : blkPos j + 1 + (idx.val : ℤ) < blkPos (cells.length + 1) + 1 ∨
              blkPos (cells.length + 1) + 1 + (b : ℤ) ≤ blkPos j + 1 + (idx.val : ℤ) := by
            right
            simp only [blkPos]
            have hle : ((j + 1 : ℕ) : ℤ) + 1 ≤ ((cells.length + 1 + 1 : ℕ) : ℤ) := by omega
            have hmul : (((j + 1 : ℕ) : ℤ) + 1) * (b : ℤ) ≤
                ((cells.length + 1 + 1 : ℕ) : ℤ) * (b : ℤ) :=
              mul_le_mul_of_nonneg_right hle (by omega)
            linarith
          dsimp only [t']; rw [writeBlockTape_out t _ _ hout]
          exact hinv.2.1 j hjlt idx
    | succ rem ih =>
      intro k hrem t hinv
      have hklt : k ≤ cells.length := by omega
      have hsym_ne : blkSym k ≠ none := by
        unfold blkSym
        split_ifs with h1 h2 <;> simp
        omega
      have hbeq : (blkSym k == none) = false := beq_false_of_ne hsym_ne
      have h1 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.exec (.readNow (.pullShift tag bit)))) t (blkPos k))
          (bCfg H (some (.readFwd ⟨0, hbpos⟩ (fun _ => false) (.pullShift tag bit))) t
            (blkPos k)) :=
        ofFintype_detPath_stay (by simp [bSimTr])
      have h2 := detPath_readBlock H (.pullShift tag bit) t (blkPos k) (blkSym k)
        (hinv.2.2 k le_rfl (by omega))
      have h3 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.execRead (blkSym k) (.pullShift tag bit))) t (blkPos k))
          (bCfg H (some (.moveR ⟨1, by omega⟩ (.pullShiftWrite tag bit (blkSym k)))) t
            (blkPos k)) :=
        ofFintype_detPath_stay (by simp [bSimTr])
      have h4 := detPath_moveR H ⟨1, by omega⟩ (.pullShiftWrite tag bit (blkSym k)) t (blkPos k)
      have h5 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.exec (.pullShiftWrite tag bit (blkSym k)))) t (blkPos k + 1))
          (bCfg H (some (.writeFwd ⟨0, hbpos⟩ (blkSym k) (.pullShiftNext tag bit false))) t
            (blkPos k + 1)) :=
        ofFintype_detPath_stay (by simp [bSimTr, hbeq])
      let t' := writeBlockTape t (blkPos k + 1) (blkSym k)
      have h6 := detPath_writeBlock H (.pullShiftNext tag bit false) t (blkPos k + 1) (blkSym k)
      have h7 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.exec (.pullShiftNext tag bit false))) t' (blkPos k + 1))
          (bCfg H (some (.moveL ⟨b + 1, by omega⟩ (.readNow (.pullShift tag bit)))) t'
            (blkPos k + 1)) :=
        ofFintype_detPath_stay (by simp [bSimTr, b])
      have h8 := detPath_moveL H ⟨b + 1, by omega⟩ (.readNow (.pullShift tag bit)) t' (blkPos k + 1)
      have hp : blkPos k + 1 - ((b + 1 : ℕ) : ℤ) = blkPos (k + 1) := by
        simp only [blkPos]; push_cast; ring
      rw [hp] at h8
      have hinv' : ShiftInv (k + 1) t' := by
        refine ⟨?_, ?_, ?_⟩
        · intro i hi
          push_cast at hi
          have hout : i < blkPos k + 1 ∨ blkPos k + 1 + (b : ℤ) ≤ i := by
            right
            simp only [blkPos]
            have hmul : (1 : ℤ) * (b : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * (b : ℤ) :=
              mul_le_mul_of_nonneg_right (by omega) (by omega)
            linarith
          dsimp only [t']; rw [writeBlockTape_out t _ _ hout]
          exact hinv.1 i (by push_cast; exact hi)
        · intro j hj idx
          by_cases hjeq : j = k
          · subst hjeq
            exact writeBlockTape_in t (blkPos j + 1) (blkSym j) idx
          · have hjlt : j < k := by omega
            have hidx := idx.isLt
            have hout : blkPos j + 1 + (idx.val : ℤ) < blkPos k + 1 ∨
                blkPos k + 1 + (b : ℤ) ≤ blkPos j + 1 + (idx.val : ℤ) := by
              right
              simp only [blkPos]
              have hle : ((j + 1 : ℕ) : ℤ) + 1 ≤ ((k + 1 : ℕ) : ℤ) := by omega
              have hmul : (((j + 1 : ℕ) : ℤ) + 1) * (b : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * (b : ℤ) :=
                mul_le_mul_of_nonneg_right hle (by omega)
              linarith
            dsimp only [t']; rw [writeBlockTape_out t _ _ hout]
            exact hinv.2.1 j hjlt idx
        · intro j hj1 hj2 idx
          have hidx := idx.isLt
          have hout : blkPos j + (idx.val : ℤ) < blkPos k + 1 ∨
              blkPos k + 1 + (b : ℤ) ≤ blkPos j + (idx.val : ℤ) := by
            left
            simp only [blkPos]
            have hle : ((k + 1 : ℕ) : ℤ) + 1 ≤ ((j + 1 : ℕ) : ℤ) := by omega
            have hmul : (((k + 1 : ℕ) : ℤ) + 1) * (b : ℤ) ≤ ((j + 1 : ℕ) : ℤ) * (b : ℤ) :=
              mul_le_mul_of_nonneg_right hle (by omega)
            linarith
          dsimp only [t']; rw [writeBlockTape_out t _ _ hout]
          exact hinv.2.2 j (by omega) hj2 idx
      obtain ⟨s2, hs2, t_end, hrest, hinv_end⟩ := ih (k + 1) (by omega) t' hinv'
      have hstep := ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8
      refine ⟨_, ?_, t_end, hstep.trans hrest, hinv_end⟩
      have hmul : (rem + 1 + 1) * (5 * b + 8) = (rem + 1) * (5 * b + 8) + (5 * b + 8) := by ring
      dsimp only; omega
  obtain ⟨sB, hsB, t', hB, hShiftEnd⟩ := hshiftLoop (cells.length + 1) 0 (by omega) tape hShift0
  have hrel' : BlockTapeRel raw cells (rawPos + 1) t' := by
    refine ⟨hShiftEnd.1, ?_, ?_, ?_⟩
    · intro j
      have h := hShiftEnd.2.1 0 (by omega) j
      have hp : blkPos 0 + 1 + (j.val : ℤ) = ((rawPos + 1 : ℕ) : ℤ) - b + j.val := by
        simp only [blkPos]; push_cast; ring
      rw [← hp]; simpa [blkSym] using h
    · intro k hk j
      have h := hShiftEnd.2.1 (k + 1) (by omega) j
      have hp : blkPos (k + 1) + 1 + (j.val : ℤ) =
          ((rawPos + 1 : ℕ) : ℤ) - ((k + 2 : ℕ) : ℤ) * b + j.val := by
        simp only [blkPos]; push_cast; ring
      rw [← hp]
      simpa [blkSym, hk] using h
    · intro j
      have h := hShiftEnd.2.1 (cells.length + 1) (by omega) j
      have hp : blkPos (cells.length + 1) + 1 + (j.val : ℤ) =
          ((rawPos + 1 : ℕ) : ℤ) - ((cells.length + 2 : ℕ) : ℤ) * b + j.val := by
        simp only [blkPos]; push_cast; ring
      rw [← hp]
      simpa [blkSym] using h
  -- Step C: walk right from `LeftWall` back to `RightWall`, then step left `b` to `head = 0`
  have hret' : ∀ (m : ℕ), m ≤ cells.length →
      ∃ s ≤ (3 * m + 4) * b + 5 * m + 6,
        (halfToBinaryNTM H).DetPath s
          (bCfg H (some (.moveR ⟨b, by omega⟩ (.readNow (.pullReturn tag bit)))) t'
            (blkPos (m + 1) + 1))
          (bCfg H (some (.ready (tag.nextState H bit))) t'
            (blockHeadPos Γ (rawPos + 1) 0)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h1 := detPath_moveR H ⟨b, by omega⟩ (.readNow (.pullReturn tag bit)) t' (blkPos 1 + 1)
      have hp1 : blkPos 1 + 1 + (b : ℤ) = ((rawPos + 1 : ℕ) : ℤ) - b := by
        simp only [blkPos]; push_cast; ring
      rw [hp1] at h1
      have h2 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.exec (.readNow (.pullReturn tag bit)))) t' (((rawPos + 1 : ℕ) : ℤ) - b))
          (bCfg H (some (.readFwd ⟨0, hbpos⟩ (fun _ => false) (.pullReturn tag bit))) t'
            (((rawPos + 1 : ℕ) : ℤ) - b)) :=
        ofFintype_detPath_stay (by simp [bSimTr, b])
      have h3 := detPath_readBlock H (.pullReturn tag bit) t' (((rawPos + 1 : ℕ) : ℤ) - b)
        (some none) hrel'.rightWall_ok
      have h4 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.execRead (some none) (.pullReturn tag bit))) t'
            (((rawPos + 1 : ℕ) : ℤ) - b))
          (bCfg H (some (.moveL ⟨b, by omega⟩ (.pullReturnDone tag bit))) t'
            (((rawPos + 1 : ℕ) : ℤ) - b)) :=
        ofFintype_detPath_stay (by simp [bSimTr, b])
      have h5 := detPath_moveL H ⟨b, by omega⟩ (.pullReturnDone tag bit) t'
        (((rawPos + 1 : ℕ) : ℤ) - b)
      have hp2 : ((rawPos + 1 : ℕ) : ℤ) - b - b = blockHeadPos Γ (rawPos + 1) 0 := by
        simp only [blockHeadPos, b]; push_cast; ring
      rw [hp2] at h5
      have h6 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.exec (.pullReturnDone tag bit))) t' (blockHeadPos Γ (rawPos + 1) 0))
          (bCfg H (some (.ready (tag.nextState H bit))) t' (blockHeadPos Γ (rawPos + 1) 0)) :=
        ofFintype_detPath_stay (by simp [bSimTr])
      exact ⟨_, by dsimp only; omega, ((((h1.trans h2).trans h3).trans h4).trans h5).trans h6⟩
    | succ m ih =>
      intro hm
      have h1 := detPath_moveR H ⟨b, by omega⟩ (.readNow (.pullReturn tag bit)) t'
        (blkPos (m + 2) + 1)
      have hp1 : blkPos (m + 2) + 1 + (b : ℤ) = blkPos (m + 1) + 1 := by
        simp only [blkPos]; push_cast; ring
      rw [hp1] at h1
      have h2 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.exec (.readNow (.pullReturn tag bit)))) t' (blkPos (m + 1) + 1))
          (bCfg H (some (.readFwd ⟨0, hbpos⟩ (fun _ => false) (.pullReturn tag bit))) t'
            (blkPos (m + 1) + 1)) :=
        ofFintype_detPath_stay (by simp [bSimTr])
      have hcell : ∀ j : Fin b, t' (blkPos (m + 1) + 1 + j.val) =
          encodeBlock (some (some (cells[m]'(by omega)))) j := by
        intro j
        have hp : blkPos (m + 1) + 1 + (j.val : ℤ) =
            ((rawPos + 1 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ) * b + j.val := by
          simp only [blkPos]; push_cast; ring
        rw [hp]
        exact hrel'.cells_ok m (by omega) j
      have h3 := detPath_readBlock H (.pullReturn tag bit) t' (blkPos (m + 1) + 1)
        (some (some (cells[m]'(by omega)))) hcell
      have h4 : (halfToBinaryNTM H).DetPath 1
          (bCfg H (some (.execRead (some (some (cells[m]'(by omega)))) (.pullReturn tag bit))) t'
            (blkPos (m + 1) + 1))
          (bCfg H (some (.moveR ⟨b, by omega⟩ (.readNow (.pullReturn tag bit)))) t'
            (blkPos (m + 1) + 1)) := ofFintype_detPath_stay (by simp [bSimTr, b])
      obtain ⟨s', hs', hrest⟩ := ih (by omega)
      refine ⟨_, ?_, (((h1.trans h2).trans h3).trans h4).trans hrest⟩
      have hm : (3 * (m + 1) + 4) * b = (3 * m + 4) * b + 3 * b := by ring
      dsimp only; omega
  obtain ⟨sC, hsC, hC⟩ := hret' cells.length le_rfl
  rw [show blkPos 0 = (rawPos : ℤ) - b by simp [blkPos]] at hB
  refine ⟨sA + sB + sC, ?_, t', (hA.trans hB).trans hC, hrel'⟩
  have h1 : (3 * head + 5) * b ≤ (3 * cells.length + 5) * b := Nat.mul_le_mul_right b (by omega)
  have h2 : (cells.length + 1 + 1) * (5 * b + 8) =
      (5 * cells.length + 10) * b + (8 * cells.length + 16) := by ring
  have h3 : (3 * cells.length + 5) * b + (5 * cells.length + 10) * b +
      (3 * cells.length + 4) * b = (11 * cells.length + 19) * b := by ring
  have h4 : (11 * cells.length + 19) * b ≤ (12 * cells.length + 20) * b :=
    Nat.mul_le_mul_right b (by omega)
  change sA + sB + sC ≤ (12 * cells.length + 20) * b + (18 * cells.length + 30); omega
end CleanCompiler
end Papers.lipics_stacs_2019_20
