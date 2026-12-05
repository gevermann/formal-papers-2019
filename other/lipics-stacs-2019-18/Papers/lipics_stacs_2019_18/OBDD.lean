module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Capelli and Stefan Mengel, "Tractable
   QBF by Knowledge Compilation", lipics-stacs-2019-18, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.18. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import Papers.lipics_stacs_2019_18.Preliminaries

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Sort

/-!
# Complete OBDDs, Layered FBDDs, and Quantifier Elimination (Section 3)

This module formalizes Section 2 (BDD/FBDD/OBDD definitions) and Section 3 (quantification on
complete OBDDs) of `lipics-stacs-2019-18`:

- `CompleteOBDD`: complete ordered binary decision diagrams over `ord : Fin len ↪ ι`
  with per-layer node counts `layerSize`, width `max_t layerSize t`, and bridge to
  `Cslib.BranchingPrograms.ReadOnceProgram`.
- `LayeredFBDD`: layered free binary decision diagrams with explicit layer widths and read-once
  property, plus bridge to `Cslib.BranchingPrograms.BranchingProgram`.
- `WeakOBDD`: general (non-complete) OBDDs and their weak width `max_x #{nodes testing x}`.
- `CompleteOBDD.neg`: constant-time width-preserving negation.
- `CompleteOBDD.forget` (**Lemma 1**): existential projection `∃ Z G` via the powerset
  construction, blowing up the width from `w` to at most `2 ^ w` (see also `PathwidthOBDD.lean`
  for **Corollary 2** on bounded pathwidth QBF compilation).
-/

public section

namespace Papers.lipics_stacs_2019_18

open Cslib.Logic.PL Cslib.BranchingPrograms

/-! ### Complete OBDDs -/

/-- A complete ordered binary decision diagram (complete OBDD) over variables `ι`, testing
variables in the order `ord 0, ord 1, ..., ord (len - 1)` on every source-to-sink path. -/
structure CompleteOBDD (ι : Type*) where
  /-- Number of variable layers. -/
  len : ℕ
  /-- Injective variable ordering `Fin len ↪ ι`. -/
  ord : Fin len ↪ ι
  /-- Number of nodes in each layer (`0` through `len`, where layer `len` holds the sinks). -/
  layerSize : Fin (len + 1) → ℕ
  /-- Designated source node in layer `0`. -/
  start : Fin (layerSize 0)
  /-- Transition function from layer `t` to layer `t + 1` on bit `b : Bool`. -/
  step : (t : Fin len) → Fin (layerSize t.castSucc) → Bool → Fin (layerSize t.succ)
  /-- Sink labels (`false` or `true`) at layer `len`. -/
  accept : Fin (layerSize (Fin.last len)) → Bool

namespace CompleteOBDD

variable {ι : Type*}

/-- The width of a complete OBDD: the maximum size of its layers. -/
@[expose] def width (B : CompleteOBDD ι) : ℕ :=
  Finset.univ.sup B.layerSize

/-- Every layer size is bounded by `B.width`. -/
theorem layerSize_le_width (B : CompleteOBDD ι) (t : Fin (B.len + 1)) :
    B.layerSize t ≤ B.width :=
  Finset.le_sup (Finset.mem_univ t)

/-- Total number of nodes in a complete OBDD. -/
@[expose] def size (B : CompleteOBDD ι) : ℕ :=
  ∑ t : Fin (B.len + 1), B.layerSize t

/-- Width is at least `1` because `start : Fin (B.layerSize 0)` witnesses `0 < B.layerSize 0`. -/
theorem one_le_width (B : CompleteOBDD ι) : 1 ≤ B.width :=
  Nat.succ_le_of_lt (lt_of_lt_of_le (Nat.pos_of_ne_zero (Fin.pos B.start).ne')
    (B.layerSize_le_width 0))

/-- Node reached at layer `k` (`0 ≤ k ≤ B.len`) from `B.start` along bit-vector `vals`. -/
@[expose] def runBits (B : CompleteOBDD ι) (vals : Fin B.len → Bool) :
    (k : ℕ) → (hk : k ≤ B.len) → Fin (B.layerSize ⟨k, Nat.lt_succ_of_le hk⟩)
  | 0, _ => B.start
  | k + 1, hk =>
    let prev := B.runBits vals k (Nat.le_of_succ_le hk)
    let t : Fin B.len := ⟨k, hk⟩
    B.step t prev (vals t)

/-- Node reached at layer `k` from `B.start` under assignment `σ : ι → Bool`. -/
@[expose] def runTo (B : CompleteOBDD ι) (σ : ι → Bool) (k : ℕ) (hk : k ≤ B.len) :
    Fin (B.layerSize ⟨k, Nat.lt_succ_of_le hk⟩) :=
  B.runBits (fun t => σ (B.ord t)) k hk

/-- Node reached at layer `k` from node `q` at layer `j ≤ k` along bit-vector `vals`. -/
@[expose] def runBitsFromTo (B : CompleteOBDD ι) (vals : Fin B.len → Bool) (j : ℕ) (hj : j ≤ B.len)
    (q : Fin (B.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)) :
    (k : ℕ) → (hjk : j ≤ k) → (hk : k ≤ B.len) → Fin (B.layerSize ⟨k, Nat.lt_succ_of_le hk⟩)
  | 0, hjk, _ =>
    q.cast (congrArg B.layerSize (Fin.ext (Nat.le_zero.mp hjk)))
  | k + 1, hjk, hk =>
    if h : j = k + 1 then
      q.cast (congrArg B.layerSize (Fin.ext h))
    else
      let hjk' : j ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hjk h)
      let prev := B.runBitsFromTo vals j hj q k hjk' (Nat.le_of_succ_le hk)
      let t : Fin B.len := ⟨k, hk⟩
      B.step t prev (vals t)

/-- Running zero steps from `q` stays at `q`. -/
theorem runBitsFromTo_self (B : CompleteOBDD ι) (vals : Fin B.len → Bool) (j : ℕ)
    (hj : j ≤ B.len) (q : Fin (B.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)) :
    B.runBitsFromTo vals j hj q j le_rfl hj = q := by
  cases j with
  | zero => dsimp [runBitsFromTo]; ext; rfl
  | succ j => simp [runBitsFromTo]

/-- Advancing one step in `runBitsFromTo`. -/
theorem runBitsFromTo_step (B : CompleteOBDD ι) (vals : Fin B.len → Bool) (j k : ℕ)
    (hjk : j ≤ k) (hk : k < B.len)
    (q : Fin (B.layerSize ⟨j, Nat.lt_succ_of_le (le_trans hjk hk.le)⟩)) :
    B.runBitsFromTo vals j (le_trans hjk hk.le) q (k + 1) (Nat.le_succ_of_le hjk) hk =
      B.step ⟨k, hk⟩ (B.runBitsFromTo vals j (le_trans hjk hk.le) q k hjk hk.le)
        (vals ⟨k, hk⟩) := by
  have hne : j ≠ k + 1 := by omega
  simp [runBitsFromTo, hne]

/-- Starting `runBitsFromTo` at `B.runBits vals j` reproduces `B.runBits vals k`. -/
theorem runBitsFromTo_runBits (B : CompleteOBDD ι) (vals : Fin B.len → Bool)
    (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ B.len) :
    B.runBitsFromTo vals j (le_trans hjk hk) (B.runBits vals j (le_trans hjk hk)) k hjk hk =
      B.runBits vals k hk := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.mp hjk
    dsimp [runBitsFromTo]
    ext
    rfl
  | succ k ih =>
    by_cases h : j = k + 1
    · subst h
      rw [runBitsFromTo_self]
    · have hjk' : j ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hjk h)
      rw [runBitsFromTo_step B vals j k hjk' hk, ih hjk' (Nat.le_of_succ_le hk)]
      rfl

/-- Evaluate a complete OBDD `B` on an assignment `σ : ι → Bool`. -/
@[expose] def eval (B : CompleteOBDD ι) (σ : ι → Bool) : Bool :=
  B.accept (B.runTo σ B.len le_rfl)

/-- Characterization of `CompleteOBDD.width`. -/
theorem width_eq (B : CompleteOBDD ι) : B.width = Finset.univ.sup B.layerSize := rfl

/-- Characterization of `CompleteOBDD.eval`. -/
theorem eval_eq (B : CompleteOBDD ι) (σ : ι → Bool) :
    B.eval σ = B.accept (B.runTo σ B.len le_rfl) := rfl

/-- Characterization of `CompleteOBDD.runTo`. -/
theorem runTo_eq (B : CompleteOBDD ι) (σ : ι → Bool) (k : ℕ) (hk : k ≤ B.len) :
    B.runTo σ k hk = B.runBits (fun t => σ (B.ord t)) k hk := rfl

/-- Base case of `CompleteOBDD.runBits`. -/
@[simp] theorem runBits_zero (B : CompleteOBDD ι) (vals : Fin B.len → Bool) :
    B.runBits vals 0 (Nat.zero_le _) = B.start := rfl

/-- Recursive step of `CompleteOBDD.runBits`. -/
@[simp] theorem runBits_succ (B : CompleteOBDD ι) (vals : Fin B.len → Bool)
    (k : ℕ) (hk : k + 1 ≤ B.len) :
    B.runBits vals (k + 1) hk =
      B.step ⟨k, hk⟩ (B.runBits vals k (Nat.le_of_succ_le hk)) (vals ⟨k, hk⟩) := rfl

/-- Base case of `CompleteOBDD.runBitsFromTo`. -/
theorem runBitsFromTo_zero (B : CompleteOBDD ι) (vals : Fin B.len → Bool) (j : ℕ)
    (hj : j ≤ B.len) (q : Fin (B.layerSize ⟨j, Nat.lt_succ_of_le hj⟩)) (hjk : j ≤ 0) :
    B.runBitsFromTo vals j hj q 0 hjk (Nat.zero_le _) =
      q.cast (congrArg B.layerSize (Fin.ext (Nat.le_zero.mp hjk))) := rfl

/-- Recursive step of `CompleteOBDD.runBitsFromTo`. -/
theorem runBitsFromTo_succ (B : CompleteOBDD ι) (vals : Fin B.len → Bool) (j : ℕ)
    (hj : j ≤ B.len) (q : Fin (B.layerSize ⟨j, Nat.lt_succ_of_le hj⟩))
    (k : ℕ) (hjk : j ≤ k + 1) (hk : k + 1 ≤ B.len) :
    B.runBitsFromTo vals j hj q (k + 1) hjk hk =
      if h : j = k + 1 then q.cast (congrArg B.layerSize (Fin.ext h))
      else
        let hjk' : j ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hjk h)
        B.step ⟨k, hk⟩ (B.runBitsFromTo vals j hj q k hjk' (Nat.le_of_succ_le hk))
          (vals ⟨k, hk⟩) := rfl

/-- `runBits` depends only on coordinates `t < k`. -/
theorem runBits_congr (B : CompleteOBDD ι) {v₁ v₂ : Fin B.len → Bool} (k : ℕ) (hk : k ≤ B.len)
    (h : ∀ t : Fin B.len, t.val < k → v₁ t = v₂ t) :
    B.runBits v₁ k hk = B.runBits v₂ k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [runBits]
    rw [ih (Nat.le_of_succ_le hk) (fun t ht => h t (Nat.lt_succ_of_lt ht)),
      h ⟨k, hk⟩ (Nat.lt_succ_self k)]

/-- `runTo` depends only on variables `B.ord t` with `t.val < k`. -/
theorem runTo_congr (B : CompleteOBDD ι) {σ τ : ι → Bool} (k : ℕ) (hk : k ≤ B.len)
    (h : ∀ t : Fin B.len, t.val < k → σ (B.ord t) = τ (B.ord t)) :
    B.runTo σ k hk = B.runTo τ k hk :=
  B.runBits_congr k hk h

/-- Negation of a complete OBDD by complementing its sink labels, preserving layers and width. -/
@[expose] def neg (B : CompleteOBDD ι) : CompleteOBDD ι where
  len := B.len
  ord := B.ord
  layerSize := B.layerSize
  start := B.start
  step := B.step
  accept q := !B.accept q

/-- Negation preserves width. -/
@[simp] theorem width_neg (B : CompleteOBDD ι) : B.neg.width = B.width := rfl

/-- Negation preserves size. -/
@[simp] theorem size_neg (B : CompleteOBDD ι) : B.neg.size = B.size := rfl

/-- Negation preserves variable ordering. -/
@[simp] theorem ord_neg (B : CompleteOBDD ι) : B.neg.ord = B.ord := rfl

/-- Negation preserves length. -/
@[simp] theorem len_neg (B : CompleteOBDD ι) : B.neg.len = B.len := rfl

/-- `B.neg` evaluates to `!B.eval σ`. -/
@[simp] theorem eval_neg (B : CompleteOBDD ι) (σ : ι → Bool) :
    B.neg.eval σ = !B.eval σ := by
  have hrun : ∀ k (hk : k ≤ B.len), B.neg.runBits (fun t => σ (B.ord t)) k hk =
      B.runBits (fun t => σ (B.ord t)) k hk := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [runBits]
      rw [ih (Nat.le_of_succ_le hk)]
      rfl
  exact congrArg (fun x => !B.accept x) (hrun B.len le_rfl)

/-- Variables tested by `B`. -/
@[expose] def varSet [DecidableEq ι] (B : CompleteOBDD ι) : Finset ι :=
  Finset.univ.image B.ord

/-- Bridge from `CompleteOBDD` to `Cslib.BranchingPrograms.ReadOnceProgram` of uniform width
`B.width`. -/
@[expose] def toReadOnceProgram (B : CompleteOBDD ι) :
    ReadOnceProgram B.len (Fin B.width) Bool where
  start := B.start.castLE (B.layerSize_le_width 0)
  step t q b :=
    if hq : q.val < B.layerSize t.castSucc then
      (B.step t ⟨q.val, hq⟩ b).castLE (B.layerSize_le_width t.succ)
    else
      ⟨0, B.one_le_width⟩
  accept q :=
    if hq : q.val < B.layerSize (Fin.last B.len) then
      B.accept ⟨q.val, hq⟩
    else
      false

private theorem finalState_toReadOnceProgram_aux (B : CompleteOBDD ι) (σ : ι → Bool) :
    ∀ k (hk : k ≤ B.len),
      Fin.foldl k (fun q (i : Fin k) =>
        (B.toReadOnceProgram).step (i.castLE hk) q (σ (B.ord (i.castLE hk))))
        B.toReadOnceProgram.start =
        (B.runTo σ k hk).castLE (B.layerSize_le_width ⟨k, Nat.lt_succ_of_le hk⟩)
  | 0, _ => by simp [toReadOnceProgram, runTo, runBits]
  | k + 1, hk => by
    rw [Fin.foldl_succ_last]
    have hk' : k ≤ B.len := Nat.le_of_succ_le hk
    have ih := finalState_toReadOnceProgram_aux B σ k hk'
    have heq : (fun i : Fin k => (B.toReadOnceProgram).step (i.castSucc.castLE hk) ·
        (σ (B.ord (i.castSucc.castLE hk)))) =
        (fun i : Fin k => (B.toReadOnceProgram).step (i.castLE hk') ·
          (σ (B.ord (i.castLE hk')))) := rfl
    change (B.toReadOnceProgram).step ⟨k, hk⟩
      (Fin.foldl k (fun q (i : Fin k) =>
        (B.toReadOnceProgram).step (i.castSucc.castLE hk) q (σ (B.ord (i.castSucc.castLE hk))))
        B.toReadOnceProgram.start) (σ (B.ord ⟨k, hk⟩)) = _
    rw [heq, ih]
    dsimp only [toReadOnceProgram]
    have hlt : ((B.runTo σ k hk').castLE
        (B.layerSize_le_width ⟨k, Nat.lt_succ_of_le hk'⟩)).val <
        B.layerSize (⟨k, hk⟩ : Fin B.len).castSucc :=
      (B.runTo σ k hk').isLt
    simp only [hlt, ↓reduceDIte]
    ext
    simp [runTo, runBits]

/-- `B.toReadOnceProgram` computes the same Boolean function as `B` on `σ ∘ B.ord`. -/
theorem eval_toReadOnceProgram (B : CompleteOBDD ι) (σ : ι → Bool) :
    B.toReadOnceProgram.eval (σ ∘ B.ord) = B.eval σ := by
  simp only [ReadOnceProgram.eval, ReadOnceProgram.finalState, eval]
  have h := finalState_toReadOnceProgram_aux B σ B.len le_rfl
  change B.toReadOnceProgram.accept (Fin.foldl B.len (fun q (i : Fin B.len) =>
    B.toReadOnceProgram.step (i.castLE le_rfl) q (σ (B.ord (i.castLE le_rfl))))
    B.toReadOnceProgram.start) = _
  rw [h]
  dsimp only [toReadOnceProgram]
  have hlt : ((B.runTo σ B.len le_rfl).castLE
      (B.layerSize_le_width ⟨B.len, Nat.lt_succ_of_le le_rfl⟩)).val <
      B.layerSize (Fin.last B.len) :=
    (B.runTo σ B.len le_rfl).isLt
  simp only [hlt, ↓reduceDIte]
  rfl

/-! ### Lemma 1: Existential Quantification on Complete OBDD -/

section Forget

/-- Advance a subset of nodes across layers `[a, b)` allowing arbitrary choices on those layers. -/
@[expose] def advanceSet (B : CompleteOBDD ι) :
    (a b : ℕ) → (hab : a ≤ b) → (hb : b ≤ B.len) →
      Finset (Fin (B.layerSize ⟨a, Nat.lt_succ_of_le (le_trans hab hb)⟩)) →
      Finset (Fin (B.layerSize ⟨b, Nat.lt_succ_of_le hb⟩))
  | _, 0, hab, _, S =>
    cast (congrArg (fun x : Fin (B.len + 1) => Finset (Fin (B.layerSize x)))
      (Fin.ext (Nat.le_zero.mp hab))) S
  | a, b + 1, hab, hb, S =>
    if h : a = b + 1 then
      cast (congrArg (fun x : Fin (B.len + 1) => Finset (Fin (B.layerSize x)))
        (Fin.ext h)) S
    else
      let hab' : a ≤ b := Nat.le_of_lt_succ (lt_of_le_of_ne hab h)
      let prev := advanceSet B a b hab' (Nat.le_of_succ_le hb) S
      let t : Fin B.len := ⟨b, hb⟩
      (prev.image (fun q => B.step t q false)) ∪ (prev.image (fun q => B.step t q true))

private theorem advanceSet_self (B : CompleteOBDD ι) (a : ℕ) (ha : a ≤ B.len)
    (S : Finset (Fin (B.layerSize ⟨a, Nat.lt_succ_of_le ha⟩))) :
    advanceSet B a a le_rfl ha S = S := by
  cases a with
  | zero => rfl
  | succ a => simp [advanceSet]

private theorem advanceSet_step (B : CompleteOBDD ι) (a b : ℕ) (hab : a ≤ b) (hb : b < B.len)
    (S : Finset (Fin (B.layerSize ⟨a, Nat.lt_succ_of_le (le_trans hab hb.le)⟩))) :
    advanceSet B a (b + 1) (Nat.le_succ_of_le hab) hb S =
      let prev := advanceSet B a b hab hb.le S
      let t : Fin B.len := ⟨b, hb⟩
      (prev.image (fun q => B.step t q false)) ∪ (prev.image (fun q => B.step t q true)) := by
  have hne : a ≠ b + 1 := by omega
  simp [advanceSet, hne]

private theorem runBitsFromTo_congr (B : CompleteOBDD ι) {v₁ v₂ : Fin B.len → Bool}
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ B.len)
    (q : Fin (B.layerSize ⟨a, Nat.lt_succ_of_le (le_trans hab hb)⟩))
    (h : ∀ t : Fin B.len, a ≤ t.val → t.val < b → v₁ t = v₂ t) :
    B.runBitsFromTo v₁ a (le_trans hab hb) q b hab hb =
      B.runBitsFromTo v₂ a (le_trans hab hb) q b hab hb := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    dsimp [runBitsFromTo]
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq
      rw [runBitsFromTo_self, runBitsFromTo_self]
    · have hab' : a ≤ b := Nat.le_of_lt_succ (lt_of_le_of_ne hab hEq)
      have hb' : b ≤ B.len := Nat.le_of_succ_le hb
      rw [runBitsFromTo_step _ _ a b hab' hb q, runBitsFromTo_step _ _ a b hab' hb q]
      rw [ih hab' hb' q (fun t h1 h2 => h t h1 (Nat.lt_succ_of_lt h2)),
        h ⟨b, hb⟩ hab' (Nat.lt_succ_self b)]

private theorem mem_advanceSet_iff (B : CompleteOBDD ι) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ B.len)
    (S : Finset (Fin (B.layerSize ⟨a, Nat.lt_succ_of_le (le_trans hab hb)⟩)))
    (q' : Fin (B.layerSize ⟨b, Nat.lt_succ_of_le hb⟩)) :
    q' ∈ advanceSet B a b hab hb S ↔
      ∃ (q : Fin (B.layerSize ⟨a, Nat.lt_succ_of_le (le_trans hab hb)⟩))
        (vals : Fin B.len → Bool), q ∈ S ∧
        q' = B.runBitsFromTo vals a (le_trans hab hb) q b hab hb := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    simp only [advanceSet, cast_eq]
    constructor
    · intro hq
      exact ⟨q', fun _ => false, hq, by dsimp [runBitsFromTo]; ext; rfl⟩
    · rintro ⟨q, vals, hq, hEq⟩
      have hId : B.runBitsFromTo vals 0 (Nat.zero_le _) q 0 le_rfl hb = q := by
        dsimp [runBitsFromTo]
        ext
        rfl
      rw [hId] at hEq
      rwa [hEq]
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h
      rw [advanceSet_self]
      constructor
      · intro hq
        exact ⟨q', fun _ => false, hq, (B.runBitsFromTo_self _ _ _ q').symm⟩
      · rintro ⟨q, vals, hq, rfl⟩
        rwa [B.runBitsFromTo_self]
    · have hab' : a ≤ b := Nat.le_of_lt_succ (lt_of_le_of_ne hab h)
      have hb' : b ≤ B.len := Nat.le_of_succ_le hb
      rw [advanceSet_step B a b hab' hb]
      simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
        · obtain ⟨q, vals, hq, rfl⟩ := (ih hab' hb' S p).mp hp
          refine ⟨q, Function.update vals ⟨b, hb⟩ false, hq, ?_⟩
          rw [B.runBitsFromTo_step _ a b hab' hb q]
          rw [B.runBitsFromTo_congr (v₁ := Function.update vals ⟨b, hb⟩ false) (v₂ := vals)
            a b hab' hb' q (fun t _ hlt =>
              Function.update_of_ne (fun heq => by have : t.val = b := congrArg Fin.val heq; omega)
                _ _)]
          simp
        · obtain ⟨q, vals, hq, rfl⟩ := (ih hab' hb' S p).mp hp
          refine ⟨q, Function.update vals ⟨b, hb⟩ true, hq, ?_⟩
          rw [B.runBitsFromTo_step _ a b hab' hb q]
          rw [B.runBitsFromTo_congr (v₁ := Function.update vals ⟨b, hb⟩ true) (v₂ := vals)
            a b hab' hb' q (fun t _ hlt =>
              Function.update_of_ne (fun heq => by have : t.val = b := congrArg Fin.val heq; omega)
                _ _)]
          simp
      · rintro ⟨q, vals, hq, rfl⟩
        rw [B.runBitsFromTo_step vals a b hab' hb q]
        have hp : B.runBitsFromTo vals a (le_trans hab' hb') q b hab' hb' ∈
            advanceSet B a b hab' hb' S :=
          (ih hab' hb' S _).mpr ⟨q, vals, hq, rfl⟩
        cases hbval : vals ⟨b, hb⟩
        · exact Or.inl ⟨_, hp, rfl⟩
        · exact Or.inr ⟨_, hp, rfl⟩

private theorem runBitsFromTo_trans (B : CompleteOBDD ι) (vals : Fin B.len → Bool)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ B.len)
    (q : Fin (B.layerSize ⟨a, Nat.lt_succ_of_le (le_trans hab (le_trans hbc hc))⟩)) :
    B.runBitsFromTo vals b (le_trans hbc hc)
      (B.runBitsFromTo vals a (le_trans hab (le_trans hbc hc)) q b hab (le_trans hbc hc))
      c hbc hc =
      B.runBitsFromTo vals a (le_trans hab (le_trans hbc hc)) q c (le_trans hab hbc) hc := by
  induction c with
  | zero =>
    obtain rfl : b = 0 := Nat.le_zero.mp hbc
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    dsimp [runBitsFromTo]
  | succ c ih =>
    by_cases hbcEq : b = c + 1
    · subst hbcEq
      rw [runBitsFromTo_self]
    · have hbc' : b ≤ c := Nat.le_of_lt_succ (lt_of_le_of_ne hbc hbcEq)
      have hc' : c ≤ B.len := Nat.le_of_succ_le hc
      have hac' : a ≤ c := le_trans hab hbc'
      rw [runBitsFromTo_step _ _ b c hbc' hc, runBitsFromTo_step _ _ a c hac' hc,
        ih hbc' hc']

private theorem advanceSet_trans (B : CompleteOBDD ι) (a b c : ℕ)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ B.len)
    (S : Finset (Fin (B.layerSize ⟨a, Nat.lt_succ_of_le (le_trans hab (le_trans hbc hc))⟩))) :
    advanceSet B b c hbc hc (advanceSet B a b hab (le_trans hbc hc) S) =
      advanceSet B a c (le_trans hab hbc) hc S := by
  ext q''
  rw [mem_advanceSet_iff, mem_advanceSet_iff]
  constructor
  · rintro ⟨p, v₂, hp, rfl⟩
    obtain ⟨q, v₁, hq, rfl⟩ := (mem_advanceSet_iff B a b hab (le_trans hbc hc) S p).mp hp
    let v : Fin B.len → Bool := fun t => if t.val < b then v₁ t else v₂ t
    refine ⟨q, v, hq, ?_⟩
    have h₁ : B.runBitsFromTo v₁ a (le_trans hab (le_trans hbc hc)) q b hab (le_trans hbc hc) =
        B.runBitsFromTo v a (le_trans hab (le_trans hbc hc)) q b hab (le_trans hbc hc) :=
      B.runBitsFromTo_congr a b hab (le_trans hbc hc) q (fun t _ ht => by simp [v, ht])
    let qMid := B.runBitsFromTo v a (le_trans hab (le_trans hbc hc)) q b hab (le_trans hbc hc)
    have h₂ : B.runBitsFromTo v₂ b (le_trans hbc hc) qMid c hbc hc =
        B.runBitsFromTo v b (le_trans hbc hc) qMid c hbc hc := by
      apply B.runBitsFromTo_congr b c hbc hc qMid
      intro t ht _
      have hnot : ¬ t.val < b := Nat.not_lt.mpr ht
      simp [v, hnot]
    rw [h₁]
    change B.runBitsFromTo v₂ b (le_trans hbc hc) qMid c hbc hc = _
    rw [h₂, runBitsFromTo_trans]
  · rintro ⟨q, v, hq, rfl⟩
    refine ⟨B.runBitsFromTo v a (le_trans hab (le_trans hbc hc)) q b hab (le_trans hbc hc),
      v, ?_, ?_⟩
    · exact (mem_advanceSet_iff B a b hab (le_trans hbc hc) S _).mpr ⟨q, v, hq, rfl⟩
    · exact (B.runBitsFromTo_trans v hab hbc hc q).symm

/-- Kept layer indices of `B` not belonging to `Z`, in strictly increasing order. -/
@[expose] noncomputable def keptIndices (B : CompleteOBDD ι) (Z : Finset ι) : List (Fin B.len) :=
  (List.finRange B.len).filter (fun t => @decide (B.ord t ∉ Z) (Classical.propDecidable _))

theorem keptIndices_pairwise_lt (B : CompleteOBDD ι) (Z : Finset ι) :
    (keptIndices B Z).Pairwise (· < ·) := by
  unfold keptIndices
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

/-- Embedding of kept layer indices into variables `ι`. -/
@[expose] noncomputable def keptOrd (B : CompleteOBDD ι) (Z : Finset ι) :
    Fin (keptIndices B Z).length ↪ ι :=
  ⟨fun i => B.ord ((keptIndices B Z)[i]), by
    intro i j hij
    have hidx := B.ord.injective hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hidx (ne_of_lt ((List.pairwise_iff_getElem.mp (keptIndices_pairwise_lt B Z))
        i j i.isLt j.isLt hlt))
    · rfl
    · exact absurd hidx.symm (ne_of_lt ((List.pairwise_iff_getElem.mp (keptIndices_pairwise_lt B Z))
        j i j.isLt i.isLt hgt))⟩

/-- Original layer position in `B` corresponding to layer `j` of `B.forget Z`. -/
@[expose] noncomputable def keptPos (B : CompleteOBDD ι) (Z : Finset ι)
    (j : Fin ((keptIndices B Z).length + 1)) : ℕ :=
  if h : j.val < (keptIndices B Z).length then
    ((keptIndices B Z)[j.val]'h).val
  else
    B.len

theorem keptPos_le (B : CompleteOBDD ι) (Z : Finset ι)
    (j : Fin ((keptIndices B Z).length + 1)) : keptPos B Z j ≤ B.len := by
  unfold keptPos
  split_ifs with h
  · exact Nat.le_of_lt ((keptIndices B Z)[j.val]'h).isLt
  · exact le_rfl

theorem keptPos_lt_succ (B : CompleteOBDD ι) (Z : Finset ι)
    (t : Fin (keptIndices B Z).length) :
    keptPos B Z t.castSucc < keptPos B Z t.succ := by
  unfold keptPos
  simp only [Fin.val_castSucc, t.isLt, ↓reduceDIte, Fin.val_succ]
  split_ifs with hnext
  · exact (List.pairwise_iff_getElem.mp (keptIndices_pairwise_lt B Z)) t.val (t.val + 1)
      t.isLt hnext (Nat.lt_succ_self t.val)
  · exact ((keptIndices B Z)[t.val]'t.isLt).isLt

/-- Encode a `Finset (Fin m)` as an element of `Fin (2 ^ m)`. -/
@[expose] noncomputable def encodeFinset {m : ℕ} (S : Finset (Fin m)) : Fin (2 ^ m) :=
  (Fintype.equivFin (Finset (Fin m)) S).cast (by simp)

/-- Decode an element of `Fin (2 ^ m)` as a `Finset (Fin m)`. -/
@[expose] noncomputable def decodeFinset {m : ℕ} (x : Fin (2 ^ m)) : Finset (Fin m) :=
  (Fintype.equivFin (Finset (Fin m))).symm (x.cast (by simp))

theorem decode_encodeFinset {m : ℕ} (S : Finset (Fin m)) :
    decodeFinset (encodeFinset S) = S := by
  simp [decodeFinset, encodeFinset]

theorem encode_decodeFinset {m : ℕ} (x : Fin (2 ^ m)) :
    encodeFinset (decodeFinset x) = x := by
  ext
  simp [decodeFinset, encodeFinset]

/-- Layer index in `B` corresponding to layer `j` of `B.forget Z`. -/
@[expose] noncomputable def keptLayerIdx (B : CompleteOBDD ι) (Z : Finset ι)
    (j : Fin ((keptIndices B Z).length + 1)) : Fin (B.len + 1) :=
  ⟨keptPos B Z j, Nat.lt_succ_of_le (keptPos_le B Z j)⟩

/-- **Lemma 1** (`lipics-stacs-2019-18`): Existential quantification `∃ Z B` on a complete OBDD via
the powerset construction. -/
@[expose] noncomputable def forget (B : CompleteOBDD ι) (Z : Finset ι) : CompleteOBDD ι where
  len := (keptIndices B Z).length
  ord := keptOrd B Z
  layerSize j := 2 ^ B.layerSize (keptLayerIdx B Z j)
  start := encodeFinset (advanceSet B 0 (keptPos B Z 0) (Nat.zero_le _) (keptPos_le B Z 0)
    {B.start})
  step t s b :=
    let idx := (keptIndices B Z)[t]
    let S : Finset (Fin (B.layerSize (keptLayerIdx B Z t.castSucc))) := decodeFinset s
    let nextS := S.image (fun q =>
      B.step idx (q.cast (by congr 2; ext; simp [keptLayerIdx, keptPos, idx])) b)
    encodeFinset (advanceSet B (idx.val + 1) (keptPos B Z t.succ)
      (by
        have hlt := keptPos_lt_succ B Z t
        have hc : keptPos B Z t.castSucc = idx.val := by
          simp [keptPos, idx]
        omega)
      (keptPos_le B Z t.succ) nextS)
  accept s :=
    let S : Finset (Fin (B.layerSize (keptLayerIdx B Z (Fin.last _)))) := decodeFinset s
    decide (∃ q ∈ S, B.accept (q.cast (by congr 2; ext; simp [keptLayerIdx, keptPos])) = true)

/-- **Lemma 1 (width bound)**: Quantifying out `Z` increases width from `w` to at most `2 ^ w`. -/
theorem width_forget_le (B : CompleteOBDD ι) (Z : Finset ι) :
    (B.forget Z).width ≤ 2 ^ B.width := by
  refine Finset.sup_le fun j _ => ?_
  change 2 ^ B.layerSize (keptLayerIdx B Z j) ≤ 2 ^ B.width
  exact Nat.pow_le_pow_right (by norm_num) (B.layerSize_le_width (keptLayerIdx B Z j))

/-- Variables tested by `B.forget Z` are exactly `B.varSet \ Z`. -/
theorem varSet_forget [DecidableEq ι] (B : CompleteOBDD ι) (Z : Finset ι) :
    (B.forget Z).varSet = B.varSet \ Z := by
  ext v
  simp only [varSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff]
  change (∃ i : Fin (keptIndices B Z).length, keptOrd B Z i = v) ↔ _
  simp only [keptOrd]
  constructor
  · rintro ⟨i, rfl⟩
    have hmem : (keptIndices B Z)[i] ∈ keptIndices B Z := List.getElem_mem _
    simp only [keptIndices, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
    exact ⟨⟨(keptIndices B Z)[i], rfl⟩, hmem⟩
  · rintro ⟨⟨t, rfl⟩, htZ⟩
    have hmem : t ∈ keptIndices B Z := by
      simp [keptIndices, htZ]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    exact ⟨⟨i, hi⟩, rfl⟩

private theorem keptPos_gap_mem_Z (B : CompleteOBDD ι) (Z : Finset ι)
    (j : Fin ((keptIndices B Z).length + 1)) (t : Fin B.len)
    (hlo : ∀ h0 : 0 < j.val,
      ((keptIndices B Z)[j.val - 1]'(by omega)).val < t.val)
    (hhi : t.val < keptPos B Z j) :
    B.ord t ∈ Z := by
  classical
  by_contra htZ
  have hmem : t ∈ keptIndices B Z := by simp [keptIndices, htZ]
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
  have hij : j.val ≤ i := by
    by_cases h0 : 0 < j.val
    · have hlt := hlo h0
      rw [← hget] at hlt
      by_contra hle
      rw [Nat.not_le] at hle
      have hle1 : i ≤ j.val - 1 := Nat.le_sub_one_of_lt hle
      rcases eq_or_lt_of_le hle1 with rfl | hlt_i
      · exact (Nat.lt_irrefl _ hlt).elim
      · have hord := List.pairwise_iff_getElem.mp (keptIndices_pairwise_lt B Z)
          i (j.val - 1) hi (by omega) hlt_i
        exact (Nat.lt_asymm hlt hord).elim
    · omega
  by_cases hjlen : j.val < (keptIndices B Z).length
  · simp only [keptPos, hjlen, ↓reduceDIte] at hhi
    rw [← hget] at hhi
    rcases eq_or_lt_of_le hij with hEq | hLt
    · subst hEq
      exact (Nat.lt_irrefl _ hhi).elim
    · have hord := List.pairwise_iff_getElem.mp (keptIndices_pairwise_lt B Z)
        j.val i hjlen hi hLt
      exact (Nat.lt_asymm hhi hord).elim
  · omega

private theorem runBits_step_runBitsFromTo (B : CompleteOBDD ι) (vals : Fin B.len → Bool)
    (a b : ℕ) (ha : a < B.len) (hab : a + 1 ≤ b) (hb : b ≤ B.len) :
    B.runBitsFromTo vals (a + 1) (le_trans hab hb)
      (B.step ⟨a, ha⟩ (B.runBits vals a ha.le) (vals ⟨a, ha⟩)) b hab hb =
      B.runBits vals b hb := by
  have hstep : B.step ⟨a, ha⟩ (B.runBits vals a ha.le) (vals ⟨a, ha⟩) =
      B.runBits vals (a + 1) (le_trans hab hb) := rfl
  rw [hstep]
  exact B.runBitsFromTo_runBits vals (a + 1) b hab hb

private theorem decode_forget_zero (B : CompleteOBDD ι) (Z : Finset ι) (σ : ι → Bool)
    (hk : 0 ≤ (keptIndices B Z).length) :
    decodeFinset ((B.forget Z).runTo σ 0 hk) =
      advanceSet B 0 (keptPos B Z 0) (Nat.zero_le _) (keptPos_le B Z 0) {B.start} :=
  decode_encodeFinset _

private theorem decode_forget_succ (B : CompleteOBDD ι) (Z : Finset ι) (σ : ι → Bool)
    (k : ℕ) (hk : k + 1 ≤ (keptIndices B Z).length) :
    decodeFinset ((B.forget Z).runTo σ (k + 1) hk) =
      advanceSet B ((keptIndices B Z)[k].val + 1)
        (keptPos B Z ⟨k + 1, Nat.lt_succ_of_le hk⟩)
        (by
          have hlt := keptPos_lt_succ B Z ⟨k, hk⟩
          have hc : keptPos B Z (⟨k, hk⟩ : Fin (keptIndices B Z).length).castSucc =
              (keptIndices B Z)[k].val := by
            simp [keptPos, Nat.lt_of_succ_le hk]
          rw [hc] at hlt
          exact hlt)
        (keptPos_le B Z ⟨k + 1, Nat.lt_succ_of_le hk⟩)
        ((decodeFinset ((B.forget Z).runTo σ k (Nat.le_of_succ_le hk))).image fun q =>
          B.step (keptIndices B Z)[k]
            (q.cast (by congr 2; ext; simp [keptLayerIdx, keptPos, Nat.lt_of_succ_le hk]))
            (σ (keptOrd B Z ⟨k, hk⟩))) :=
  decode_encodeFinset _

private theorem runTo_cast_eq (B : CompleteOBDD ι) (τ : ι → Bool) {m₁ m₂ : ℕ}
    (hm₁ : m₁ ≤ B.len) (hm₂ : m₂ ≤ B.len) (h : m₁ = m₂) :
    (B.runTo τ m₁ hm₁).cast (by subst h; rfl) = B.runTo τ m₂ hm₂ := by
  subst h
  rfl

private theorem runTo_forget_spec (B : CompleteOBDD ι) (Z : Finset ι) (σ : ι → Bool)
    (k : ℕ) (hk : k ≤ (keptIndices B Z).length)
    (q : Fin (B.layerSize (keptLayerIdx B Z ⟨k, Nat.lt_succ_of_le hk⟩))) :
    q ∈ decodeFinset ((B.forget Z).runTo σ k hk) ↔
      ∃ τ : ι → Bool, (∀ v ∉ Z, τ v = σ v) ∧
        q = B.runTo τ (keptPos B Z ⟨k, Nat.lt_succ_of_le hk⟩)
          (keptPos_le B Z ⟨k, Nat.lt_succ_of_le hk⟩) := by
  classical
  induction k with
  | zero =>
    have hmem : q ∈ decodeFinset ((B.forget Z).runTo σ 0 hk) ↔
        ∃ q0, ∃ vals : Fin B.len → Bool, q0 ∈ ({B.start} : Finset _) ∧
          q = B.runBitsFromTo vals 0 (Nat.zero_le _) q0 (keptPos B Z 0)
            (Nat.zero_le _) (keptPos_le B Z 0) := by
      have h1 := decode_forget_zero B Z σ hk
      have h2 := mem_advanceSet_iff B 0 (keptPos B Z 0) (Nat.zero_le _)
        (keptPos_le B Z 0) {B.start} q
      rw [← h1] at h2
      exact h2
    refine hmem.trans ?_
    constructor
    · rintro ⟨q0, vals, hq0, rfl⟩
      rw [Finset.mem_singleton] at hq0
      subst hq0
      let τ : ι → Bool := fun v =>
        if h : ∃ t : Fin B.len, B.ord t = v then
          if h.choose.val < keptPos B Z 0 then vals h.choose else σ v
        else σ v
      refine ⟨τ, ?_, ?_⟩
      · intro v hvZ
        by_cases h : ∃ t : Fin B.len, B.ord t = v
        · simp only [τ, h, ↓reduceDIte]
          split_ifs with hlt
          · exfalso
            have hmemZ := keptPos_gap_mem_Z B Z 0 h.choose (fun h0 => absurd h0 (by simp)) hlt
            rw [h.choose_spec] at hmemZ
            exact hvZ hmemZ
          · rfl
        · simp [τ, h]
      · change B.runBitsFromTo vals 0 (Nat.zero_le _) (B.runBits vals 0 (Nat.zero_le _))
            (keptPos B Z 0) (Nat.zero_le _) (keptPos_le B Z 0) = _
        rw [B.runBitsFromTo_runBits vals 0 (keptPos B Z 0) (Nat.zero_le _) (keptPos_le B Z 0)]
        apply B.runBits_congr
        intro t ht
        have h : ∃ t' : Fin B.len, B.ord t' = B.ord t := ⟨t, rfl⟩
        have hch : h.choose = t := B.ord.injective h.choose_spec
        simp [τ, ht]
    · rintro ⟨τ, _, rfl⟩
      refine ⟨B.start, fun t => τ (B.ord t), Finset.mem_singleton_self _, ?_⟩
      exact (B.runBitsFromTo_runBits _ 0 (keptPos B Z 0) (Nat.zero_le _) (keptPos_le B Z 0)).symm
  | succ k ih =>
    have hk' : k ≤ (keptIndices B Z).length := Nat.le_of_succ_le hk
    let idx : Fin B.len := (keptIndices B Z)[k]'hk
    let posK := keptPos B Z ⟨k, Nat.lt_succ_of_le hk'⟩
    let posSucc := keptPos B Z ⟨k + 1, Nat.lt_succ_of_le hk⟩
    have hposK : posK = idx.val := by
      simp [posK, keptPos, idx, Nat.lt_of_succ_le hk]
    have hidxSucc : idx.val + 1 ≤ posSucc := by
      have hlt := keptPos_lt_succ B Z ⟨k, hk⟩
      change posK < posSucc at hlt
      omega
    have hmem : q ∈ decodeFinset ((B.forget Z).runTo σ (k + 1) hk) ↔
        ∃ p, ∃ vals : Fin B.len → Bool,
          p ∈ ((decodeFinset ((B.forget Z).runTo σ k hk')).image fun prev =>
            B.step idx (prev.cast (by
                congr 2; ext; simp [keptLayerIdx, keptPos, Nat.lt_of_succ_le hk, idx]))
              (σ (keptOrd B Z ⟨k, hk⟩))) ∧
          q = B.runBitsFromTo vals (idx.val + 1)
            (le_trans hidxSucc (keptPos_le B Z ⟨k + 1, Nat.lt_succ_of_le hk⟩)) p
            posSucc hidxSucc (keptPos_le B Z ⟨k + 1, Nat.lt_succ_of_le hk⟩) := by
      have h1 := decode_forget_succ B Z σ k hk
      have h2 := mem_advanceSet_iff B (idx.val + 1) posSucc hidxSucc
        (keptPos_le B Z ⟨k + 1, Nat.lt_succ_of_le hk⟩)
        ((decodeFinset ((B.forget Z).runTo σ k hk')).image fun prev =>
          B.step idx (prev.cast (by
              congr 2; ext; simp [keptLayerIdx, keptPos, Nat.lt_of_succ_le hk, idx]))
            (σ (keptOrd B Z ⟨k, hk⟩))) q
      rw [← h1] at h2
      exact h2
    refine hmem.trans ?_
    constructor
    · rintro ⟨p, vals, hp, rfl⟩
      rw [Finset.mem_image] at hp
      obtain ⟨qPrev, hqPrev, rfl⟩ := hp
      obtain ⟨τ₀, hτ₀, hqPrevEq⟩ := (ih hk' qPrev).mp hqPrev
      let τ : ι → Bool := fun v =>
        if h : ∃ t : Fin B.len, B.ord t = v then
          if h.choose.val < idx.val then τ₀ v
          else if h.choose = idx then σ (B.ord idx)
          else if h.choose.val < posSucc then vals h.choose
          else σ v
        else σ v
      refine ⟨τ, ?_, ?_⟩
      · intro v hvZ
        by_cases h : ∃ t : Fin B.len, B.ord t = v
        · simp only [τ, h, ↓reduceDIte]
          split_ifs with hlt heq hlt2
          · exact hτ₀ v hvZ
          · have hvEq : v = B.ord idx := by rw [← h.choose_spec, heq]
            rw [hvEq]
          · exfalso
            have hgt : idx.val < h.choose.val := by
              have hne : h.choose.val ≠ idx.val := fun hv => heq (Fin.ext hv)
              omega
            have hmemZ := keptPos_gap_mem_Z B Z ⟨k + 1, Nat.lt_succ_of_le hk⟩ h.choose
              (fun _ => by simpa [idx] using hgt) hlt2
            rw [h.choose_spec] at hmemZ
            exact hvZ hmemZ
          · rfl
        · simp [τ, h]
      · have hprevRun : qPrev.cast (by
            congr 2; ext; simp [keptLayerIdx, keptPos, Nat.lt_of_succ_le hk, idx]) =
            B.runBits (fun t => τ (B.ord t)) idx.val idx.isLt.le := by
          rw [hqPrevEq]
          have h1 : (B.runTo τ₀ posK (keptPos_le B Z ⟨k, Nat.lt_succ_of_le hk'⟩)).cast
              (congrArg B.layerSize (Fin.ext hposK)) =
              B.runTo τ₀ idx.val idx.isLt.le :=
            B.runTo_cast_eq τ₀ (keptPos_le B Z ⟨k, Nat.lt_succ_of_le hk'⟩) idx.isLt.le hposK
          calc
            (B.runTo τ₀ posK (keptPos_le B Z ⟨k, Nat.lt_succ_of_le hk'⟩)).cast
                (congrArg B.layerSize (Fin.ext hposK)) =
                B.runTo τ₀ idx.val idx.isLt.le := h1
            _ = B.runBits (fun t => τ (B.ord t)) idx.val idx.isLt.le := by
              apply B.runBits_congr
              intro t ht
              have hex : ∃ t' : Fin B.len, B.ord t' = B.ord t := ⟨t, rfl⟩
              have hch : hex.choose = t := B.ord.injective hex.choose_spec
              have hlt : hex.choose.val < idx.val := by rw [hch]; exact ht
              dsimp only [τ]
              simp only [hex, ↓reduceDIte, hlt, ↓reduceIte]
        have hτidx : τ (B.ord idx) = σ (keptOrd B Z ⟨k, hk⟩) := by
          have h : ∃ t' : Fin B.len, B.ord t' = B.ord idx := ⟨idx, rfl⟩
          have hch : h.choose = idx := B.ord.injective h.choose_spec
          have hnotlt : ¬ idx.val < idx.val := Nat.lt_irrefl _
          simp [τ, keptOrd, idx]
        have hstepEq : B.step idx (qPrev.cast (congrArg B.layerSize (Fin.ext hposK)))
              (σ (keptOrd B Z ⟨k, hk⟩)) =
            B.step idx (B.runBits (fun t => τ (B.ord t)) idx.val idx.isLt.le)
              (τ (B.ord idx)) := by
          rw [hprevRun, hτidx]
        have hcongr : B.runBitsFromTo vals (idx.val + 1) idx.isLt
            (B.step idx (qPrev.cast (congrArg B.layerSize (Fin.ext hposK)))
              (σ (keptOrd B Z ⟨k, hk⟩))) posSucc hidxSucc
            (keptPos_le B Z ⟨k + 1, Nat.lt_succ_of_le hk⟩) =
            B.runBitsFromTo (fun t => τ (B.ord t)) (idx.val + 1) idx.isLt
              (B.step idx (B.runBits (fun t => τ (B.ord t)) idx.val idx.isLt.le)
                (τ (B.ord idx)))
              posSucc hidxSucc (keptPos_le B Z ⟨k + 1, Nat.lt_succ_of_le hk⟩) := by
          rw [hstepEq]
          apply B.runBitsFromTo_congr (idx.val + 1) posSucc hidxSucc _ _
          intro t h1 h2
          have h : ∃ t' : Fin B.len, B.ord t' = B.ord t := ⟨t, rfl⟩
          have hch : h.choose = t := B.ord.injective h.choose_spec
          have hnotlt : ¬ t.val < idx.val := by omega
          have hne : t ≠ idx := fun heq => by subst heq; omega
          dsimp only [τ]
          simp only [h, ↓reduceDIte, hch]
          simp only [hnotlt, ↓reduceIte, hne, h2]
        rw [hcongr]
        exact B.runBits_step_runBitsFromTo (fun t => τ (B.ord t)) idx.val posSucc
          idx.isLt hidxSucc (keptPos_le B Z ⟨k + 1, Nat.lt_succ_of_le hk⟩)
    · rintro ⟨τ, hτ, rfl⟩
      have hidxOrd : B.ord idx ∉ Z := by
        have hmem : idx ∈ keptIndices B Z := List.getElem_mem _
        simpa [keptIndices] using hmem
      have hτidx : τ (B.ord idx) = σ (keptOrd B Z ⟨k, hk⟩) := by
        simpa [keptOrd, idx] using hτ (B.ord idx) hidxOrd
      let qPrev : Fin (B.layerSize (keptLayerIdx B Z ⟨k, Nat.lt_succ_of_le hk'⟩)) :=
        B.runTo τ posK (keptPos_le B Z ⟨k, Nat.lt_succ_of_le hk'⟩)
      have hqPrev : qPrev ∈ decodeFinset ((B.forget Z).runTo σ k hk') :=
        (ih hk' qPrev).mpr ⟨τ, hτ, rfl⟩
      refine ⟨B.step idx (qPrev.cast (by congr 2; ext; simp [keptLayerIdx, keptPos,
          Nat.lt_of_succ_le hk, idx]))
        (σ (keptOrd B Z ⟨k, hk⟩)), fun t => τ (B.ord t), ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨qPrev, hqPrev, rfl⟩
      · have hqPrev' : qPrev.cast (by congr 2; ext; simp [keptLayerIdx, keptPos,
            Nat.lt_of_succ_le hk, idx]) =
            B.runBits (fun t => τ (B.ord t)) idx.val idx.isLt.le := by
          dsimp only [qPrev, posK, runTo]
          exact B.runTo_cast_eq τ (keptPos_le B Z ⟨k, Nat.lt_succ_of_le hk'⟩) idx.isLt.le hposK
        rw [← hτidx, hqPrev']
        exact (B.runBits_step_runBitsFromTo (fun t => τ (B.ord t)) idx.val posSucc
          idx.isLt hidxSucc (keptPos_le B Z ⟨k + 1, Nat.lt_succ_of_le hk⟩)).symm

/-- **Lemma 1 (correctness)**: `(B.forget Z).eval σ = true` iff `∃ τ` agreeing with `σ` outside `Z`
such that `B.eval τ = true`. -/
theorem eval_forget (B : CompleteOBDD ι) (Z : Finset ι) (σ : ι → Bool) :
    (B.forget Z).eval σ = true ↔
      ∃ τ : ι → Bool, (∀ v ∉ Z, τ v = σ v) ∧ B.eval τ = true := by
  simp only [eval]
  have hpos : keptPos B Z ⟨(keptIndices B Z).length, Nat.lt_succ_self _⟩ = B.len := by
    simp [keptPos]
  dsimp only [forget]
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨q, hq, hacc⟩
    obtain ⟨τ, hτ, hqEq⟩ :=
      (runTo_forget_spec B Z σ (keptIndices B Z).length le_rfl q).mp hq
    refine ⟨τ, hτ, ?_⟩
    have hcast : q.cast (by congr 2; ext; simp [keptLayerIdx, keptPos]) =
        B.runTo τ B.len le_rfl := by
      rw [hqEq]
      exact B.runTo_cast_eq τ (keptPos_le B Z ⟨(keptIndices B Z).length, Nat.lt_succ_self _⟩)
        le_rfl hpos
    rwa [← hcast]
  · rintro ⟨τ, hτ, hB⟩
    let q : Fin (B.layerSize (keptLayerIdx B Z ⟨(keptIndices B Z).length, Nat.lt_succ_self _⟩)) :=
      B.runTo τ (keptPos B Z ⟨(keptIndices B Z).length, Nat.lt_succ_self _⟩)
        (keptPos_le B Z ⟨(keptIndices B Z).length, Nat.lt_succ_self _⟩)
    have hq : q ∈ decodeFinset ((B.forget Z).runTo σ (keptIndices B Z).length le_rfl) :=
      (runTo_forget_spec B Z σ (keptIndices B Z).length le_rfl q).mpr ⟨τ, hτ, rfl⟩
    refine ⟨q, hq, ?_⟩
    have hcast : q.cast (by congr 2; ext; simp [keptLayerIdx, keptPos]) =
        B.runTo τ B.len le_rfl :=
      B.runTo_cast_eq τ (keptPos_le B Z ⟨(keptIndices B Z).length, Nat.lt_succ_self _⟩)
        le_rfl hpos
    rwa [hcast]

/-- Universal quantification `∀ Z B` on a complete OBDD, via `¬ ∃ Z (¬ B)`. -/
noncomputable def forgetAll (B : CompleteOBDD ι) (Z : Finset ι) : CompleteOBDD ι :=
  (B.neg.forget Z).neg

/-- Universal quantification increases width from `w` to at most `2 ^ w`. -/
theorem width_forgetAll_le (B : CompleteOBDD ι) (Z : Finset ι) :
    (B.forgetAll Z).width ≤ 2 ^ B.width := by
  rw [forgetAll, width_neg, ← width_neg B]
  exact B.neg.width_forget_le Z

/-- `(B.forgetAll Z).eval σ = true` iff every extension `τ` agreeing with `σ` outside `Z`
satisfies `B.eval τ = true`. -/
theorem eval_forgetAll (B : CompleteOBDD ι) (Z : Finset ι) (σ : ι → Bool) :
    (B.forgetAll Z).eval σ = true ↔
      ∀ τ : ι → Bool, (∀ v ∉ Z, τ v = σ v) → B.eval τ = true := by
  rw [forgetAll, eval_neg, Bool.not_eq_true']
  rw [← not_iff_not, Bool.eq_false_iff, not_not, eval_forget]
  push Not
  constructor
  · intro h
    obtain ⟨τ, hτ, hfalse⟩ := h
    exact ⟨τ, hτ, by simpa using hfalse⟩
  · intro h
    obtain ⟨τ, hτ, hne⟩ := h
    exact ⟨τ, hτ, by simpa using hne⟩

end Forget

end CompleteOBDD

/-! ### Weak OBDD and Layered FBDD (Sections 2 & 6) -/

/-- A general (non-complete) ordered binary decision diagram along variable order `ord`.
Its *weak width* is the maximum number of nodes labeled with the same variable. -/
structure WeakOBDD (ι : Type*) where
  /-- Length of the global variable ordering. -/
  len : ℕ
  /-- Global injective variable ordering. -/
  ord : Fin len ↪ ι
  /-- Number of internal decision nodes. -/
  nodes : ℕ
  /-- Start target: either an internal node or an immediate Boolean sink. -/
  start : Sum (Fin nodes) Bool
  /-- Layer index (hence variable `ord (nodeVar u)`) tested at internal node `u`. -/
  nodeVar : Fin nodes → Fin len
  /-- `false` (`0`) and `true` (`1`) outgoing edges to another node or a sink. -/
  child : Fin nodes → Bool → Sum (Fin nodes) Bool
  /-- Edges strictly advance along the variable ordering. -/
  acyclic : ∀ u b v, child u b = .inl v → nodeVar u < nodeVar v

namespace WeakOBDD

variable {ι : Type*}

/-- Number of internal nodes labeled with layer index `i`. -/
@[expose] def layerCount (B : WeakOBDD ι) (i : Fin B.len) : ℕ :=
  (Finset.univ.filter fun u : Fin B.nodes => B.nodeVar u = i).card

/-- Weak width of a `WeakOBDD`: the maximum number of nodes labeled by the same variable. -/
@[expose] def weakWidth (B : WeakOBDD ι) : ℕ :=
  Finset.univ.sup B.layerCount

/-- Total number of nodes (internal nodes plus two Boolean sinks). -/
@[expose] def size (B : WeakOBDD ι) : ℕ :=
  B.nodes + 2

/-- Fuel-bounded evaluation of a `WeakOBDD` from node `u`. -/
@[expose] def evalFromFuel (B : WeakOBDD ι) (σ : ι → Bool) : ℕ → Fin B.nodes → Bool
  | 0, _ => false
  | fuel + 1, u =>
    match B.child u (σ (B.ord (B.nodeVar u))) with
    | .inr b => b
    | .inl v => B.evalFromFuel σ fuel v

private theorem evalFromFuel_eq_of_le (B : WeakOBDD ι) (σ : ι → Bool) (u : Fin B.nodes)
    {f₁ f₂ : ℕ} (h1 : B.len - (B.nodeVar u).val < f₁) (h2 : B.len - (B.nodeVar u).val < f₂) :
    B.evalFromFuel σ f₁ u = B.evalFromFuel σ f₂ u := by
  induction f₁ generalizing f₂ u with
  | zero => omega
  | succ f₁ ih =>
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      simp only [evalFromFuel]
      cases hch : B.child u (σ (B.ord (B.nodeVar u))) with
      | inr b => rfl
      | inl v =>
        have hlt : B.nodeVar u < B.nodeVar v := B.acyclic u _ v hch
        have hv : (B.nodeVar v).val < B.len := (B.nodeVar v).isLt
        exact ih v (by omega) (by omega)

/-- Evaluate starting from an internal node `u`. -/
@[expose] def evalFrom (B : WeakOBDD ι) (σ : ι → Bool) (u : Fin B.nodes) : Bool :=
  B.evalFromFuel σ (B.len - (B.nodeVar u).val + 1) u

/-- One-step unfolding of `WeakOBDD.evalFrom`. -/
theorem evalFrom_eq (B : WeakOBDD ι) (σ : ι → Bool) (u : Fin B.nodes) :
    B.evalFrom σ u =
      match B.child u (σ (B.ord (B.nodeVar u))) with
      | .inr b => b
      | .inl v => B.evalFrom σ v := by
  unfold evalFrom
  simp only [evalFromFuel]
  cases hch : B.child u (σ (B.ord (B.nodeVar u))) with
  | inr b => rfl
  | inl v =>
    have hlt : (B.nodeVar u).val < (B.nodeVar v).val := B.acyclic u _ v hch
    have hv : (B.nodeVar v).val < B.len := (B.nodeVar v).isLt
    have hu : (B.nodeVar u).val < B.len := (B.nodeVar u).isLt
    exact B.evalFromFuel_eq_of_le σ v (f₁ := B.len - (B.nodeVar u).val)
      (f₂ := B.len - (B.nodeVar v).val + 1) (by omega) (by omega)

/-- Evaluate a `WeakOBDD` on an assignment `σ : ι → Bool`. -/
@[expose] def eval (B : WeakOBDD ι) (σ : ι → Bool) : Bool :=
  match B.start with
  | .inr b => b
  | .inl u => B.evalFrom σ u

/-- Negate a `WeakOBDD` by flipping its sink values, preserving nodes and weak width. -/
@[expose] def neg (B : WeakOBDD ι) : WeakOBDD ι where
  len := B.len
  ord := B.ord
  nodes := B.nodes
  start := Sum.map id Bool.not B.start
  nodeVar := B.nodeVar
  child u b := Sum.map id Bool.not (B.child u b)
  acyclic u b v h := by
    cases hch : B.child u b with
    | inl w =>
      rw [hch] at h
      simp only [Sum.map_inl, id_eq, Sum.inl.injEq] at h
      subst h
      exact B.acyclic u b w hch
    | inr val =>
      rw [hch] at h
      simp at h

/-- `B.neg` preserves weak width. -/
@[simp] theorem weakWidth_neg (B : WeakOBDD ι) : B.neg.weakWidth = B.weakWidth := rfl

/-- `B.neg` preserves node count. -/
@[simp] theorem nodes_neg (B : WeakOBDD ι) : B.neg.nodes = B.nodes := rfl

private theorem evalFrom_neg (B : WeakOBDD ι) (σ : ι → Bool) (u : Fin B.nodes) :
    B.neg.evalFrom σ u = !B.evalFrom σ u := by
  induction hk : B.len - (B.nodeVar u).val using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    have hL := evalFrom_eq B.neg σ u
    have hR := evalFrom_eq B σ u
    rw [hL, hR]
    cases hch : B.child u (σ (B.ord (B.nodeVar u))) with
    | inr val =>
      have hneg : B.neg.child u (σ (B.neg.ord (B.neg.nodeVar u))) = .inr (!val) := by
        change Sum.map id not (B.child u (σ (B.ord (B.nodeVar u)))) = .inr (!val)
        rw [hch]
        rfl
      rw [hneg]
    | inl v =>
      have hneg : B.neg.child u (σ (B.neg.ord (B.neg.nodeVar u))) = .inl v := by
        change Sum.map id not (B.child u (σ (B.ord (B.nodeVar u)))) = .inl v
        rw [hch]
        rfl
      rw [hneg]
      have hlt : B.len - (B.nodeVar v).val < k := by
        rw [← hk]
        have hltv : (B.nodeVar u).val < (B.nodeVar v).val := B.acyclic u _ v hch
        have hv : (B.nodeVar v).val < B.len := (B.nodeVar v).isLt
        omega
      exact ih _ hlt v rfl

/-- `(B.neg).eval σ = !B.eval σ`. -/
@[simp] theorem eval_neg (B : WeakOBDD ι) (σ : ι → Bool) :
    B.neg.eval σ = !B.eval σ := by
  unfold eval
  cases hstart : B.start with
  | inr val => simp [neg, hstart]
  | inl u =>
    simp only [neg, Sum.map_inl, id_eq, hstart]
    exact evalFrom_neg B σ u

/-- Characterization of `WeakOBDD.layerCount`. -/
theorem layerCount_eq (B : WeakOBDD ι) (i : Fin B.len) :
    B.layerCount i = (Finset.univ.filter fun u : Fin B.nodes => B.nodeVar u = i).card := rfl

/-- Characterization of `WeakOBDD.weakWidth`. -/
theorem weakWidth_eq (B : WeakOBDD ι) :
    B.weakWidth = Finset.univ.sup B.layerCount := rfl

/-- Characterization of `WeakOBDD.eval`. -/
theorem eval_eq (B : WeakOBDD ι) (σ : ι → Bool) :
    B.eval σ = match B.start with | .inr b => b | .inl u => B.evalFrom σ u := rfl

end WeakOBDD

/-- A layered free binary decision diagram (layered FBDD) over variables `ι`, where each node
at layer `t` queries a node-specific variable `var t q : ι` and transitions to layer `t + 1`. -/
structure LayeredFBDD (ι : Type*) where
  /-- Number of internal decision layers. -/
  len : ℕ
  /-- Number of nodes in each layer `0..len` (layer `len` holds the sinks). -/
  layerSize : Fin (len + 1) → ℕ
  /-- Designated source node in layer `0`. -/
  start : Fin (layerSize 0)
  /-- Variable queried at node `q` in layer `t`. -/
  var : (t : Fin len) → Fin (layerSize t.castSucc) → ι
  /-- Outgoing edge from `(t, q)` on bit `b : Bool`. -/
  step : (t : Fin len) → Fin (layerSize t.castSucc) → Bool → Fin (layerSize t.succ)
  /-- Acceptance value at sink layer `len`. -/
  accept : Fin (layerSize (Fin.last len)) → Bool

namespace LayeredFBDD

variable {ι : Type*}

/-- Width of a layered FBDD: the maximum size of any layer. -/
@[expose] def width (B : LayeredFBDD ι) : ℕ :=
  Finset.univ.sup B.layerSize

/-- Total number of nodes across all layers. -/
@[expose] def size (B : LayeredFBDD ι) : ℕ :=
  ∑ t : Fin (B.len + 1), B.layerSize t

/-- Node reached at layer `k` along edge-label sequence `dirs : Fin B.len → Bool`. -/
@[expose] def pathNode (B : LayeredFBDD ι) (dirs : Fin B.len → Bool) :
    (k : ℕ) → (hk : k ≤ B.len) → Fin (B.layerSize ⟨k, Nat.lt_succ_of_le hk⟩)
  | 0, _ => B.start
  | k + 1, hk =>
    B.step ⟨k, hk⟩ (B.pathNode dirs k (Nat.le_of_succ_le hk)) (dirs ⟨k, hk⟩)

/-- A layered FBDD is read-once (free) if on every source-to-sink path, all tested variables are
distinct. -/
@[expose] def IsReadOnce (B : LayeredFBDD ι) : Prop :=
  ∀ dirs : Fin B.len → Bool,
    Function.Injective (fun t : Fin B.len => B.var t (B.pathNode dirs t.val t.isLt.le))

/-- Node reached at layer `k` under assignment `σ : ι → Bool`. -/
@[expose] def runTo (B : LayeredFBDD ι) (σ : ι → Bool) :
    (k : ℕ) → (hk : k ≤ B.len) → Fin (B.layerSize ⟨k, Nat.lt_succ_of_le hk⟩)
  | 0, _ => B.start
  | k + 1, hk =>
    let q := B.runTo σ k (Nat.le_of_succ_le hk)
    let t : Fin B.len := ⟨k, hk⟩
    B.step t q (σ (B.var t q))

/-- Evaluate a layered FBDD on assignment `σ : ι → Bool`. -/
@[expose] def eval (B : LayeredFBDD ι) (σ : ι → Bool) : Bool :=
  B.accept (B.runTo σ B.len le_rfl)

/-- Characterization of `LayeredFBDD.width`. -/
theorem width_eq (B : LayeredFBDD ι) : B.width = Finset.univ.sup B.layerSize := rfl

/-- Characterization of `LayeredFBDD.size`. -/
theorem size_eq (B : LayeredFBDD ι) : B.size = ∑ t : Fin (B.len + 1), B.layerSize t := rfl

/-- Base case of `LayeredFBDD.pathNode`. -/
@[simp] theorem pathNode_zero (B : LayeredFBDD ι) (dirs : Fin B.len → Bool) :
    B.pathNode dirs 0 (Nat.zero_le _) = B.start := rfl

/-- Recursive step of `LayeredFBDD.pathNode`. -/
@[simp] theorem pathNode_succ (B : LayeredFBDD ι) (dirs : Fin B.len → Bool)
    (k : ℕ) (hk : k + 1 ≤ B.len) :
    B.pathNode dirs (k + 1) hk =
      B.step ⟨k, hk⟩ (B.pathNode dirs k (Nat.le_of_succ_le hk)) (dirs ⟨k, hk⟩) := rfl

/-- Base case of `LayeredFBDD.runTo`. -/
@[simp] theorem runTo_zero (B : LayeredFBDD ι) (σ : ι → Bool) :
    B.runTo σ 0 (Nat.zero_le _) = B.start := rfl

/-- Recursive step of `LayeredFBDD.runTo`. -/
@[simp] theorem runTo_succ (B : LayeredFBDD ι) (σ : ι → Bool) (k : ℕ) (hk : k + 1 ≤ B.len) :
    B.runTo σ (k + 1) hk =
      B.step ⟨k, hk⟩ (B.runTo σ k (Nat.le_of_succ_le hk))
        (σ (B.var ⟨k, hk⟩ (B.runTo σ k (Nat.le_of_succ_le hk)))) := rfl

/-- Characterization of `LayeredFBDD.eval`. -/
theorem eval_eq (B : LayeredFBDD ι) (σ : ι → Bool) :
    B.eval σ = B.accept (B.runTo σ B.len le_rfl) := rfl

/-- Every layered FBDD induces a ranked branching-program graph whose `toBranchingProgram` has
`B.size` nodes. -/
@[expose] def toGraph (B : LayeredFBDD ι) :
    BranchingProgram.Graph ι Bool ((t : Fin (B.len + 1)) × Fin (B.layerSize t)) where
  start := ⟨0, B.start⟩
  node v :=
    if h : v.1.val < B.len then
      let t : Fin B.len := ⟨v.1.val, h⟩
      let q : Fin (B.layerSize t.castSucc) := v.2
      .branch (B.var t q) (fun b => ⟨t.succ, B.step t q b⟩)
    else
      .sink (B.accept (v.2.cast (by
        congr 1; ext; simp only [Fin.val_last]; have := v.1.isLt; omega)))
  rank v := B.len - v.1.val
  rank_lt v i next a h := by
    by_cases hv : v.1.val < B.len
    · simp only [hv, ↓reduceDIte] at h
      cases h
      change B.len - (v.1.val + 1) < B.len - v.1.val
      omega
    · simp [hv] at h

/-- Bridge from `LayeredFBDD` to `Cslib.BranchingPrograms.BranchingProgram`. -/
noncomputable def toBranchingProgram (B : LayeredFBDD ι) : BranchingProgram ι Bool :=
  B.toGraph.toBranchingProgram

/-- The branching program of a layered FBDD has size `B.size`. -/
theorem size_toBranchingProgram (B : LayeredFBDD ι) :
    B.toBranchingProgram.size = B.size := by
  simp [toBranchingProgram, BranchingProgram.Graph.size_toBranchingProgram, size,
    Fintype.card_sigma]

end LayeredFBDD

end Papers.lipics_stacs_2019_18


