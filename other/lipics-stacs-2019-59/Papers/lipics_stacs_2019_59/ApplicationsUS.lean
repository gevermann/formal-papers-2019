module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "A ZPP ${ }^{\text {NP
   }[1]}$ Lifting Theorem", lipics-stacs-2019-59, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.59. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_59.ApplicationsMA

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query-complexity foundations for Section 5.2 (`US ∩ coUS` and Lemma 14)

This module proves:

1. Definition of `usSepFn k` on `2 * k` bits and its `US^{dt}`, `coUS^{dt}`, `US^{cc}`, and
   `coUS^{cc}` upper bounds (`usDT_usSepFn_le`, `usDT_compl_usSepFn_le`,
   `usCC_composeInd_usSepFn_le`, `usCC_compl_composeInd_usSepFn_le`).
2. **Lemma 14** (`lemma14_bppNP1_lower_bound`): for every `k ≥ 2` and `ε > 0`,
   `BPP_{3/4 + ε}^{NP[1]dt}(usSepFn k) ≥ 2 * ε * (k - 1)`.
3. Complementary upper bound (`bppNP1DT_three_fourths_le_two`):
   `BPP_{3/4}^{NP[1]dt}(usSepFn k) ≤ 2`.
4. Query lower bound (`cautiousBPPNP1DT_usSepFn_ge`):
   `CautiousBPP^{NP[1]dt}(usSepFn k) ≥ (k - 1) / 64`.
-/

namespace Papers.lipics_stacs_2019_59

open Cslib Cslib.Communication Cslib.Communication.Lifting Finset

section USSeparation

/-- Left-half (`a`) coordinate index in `Fin (2 * k)`. -/
@[expose] public def usAIdx {k : ℕ} (i : Fin k) : Fin (2 * k) := ⟨i.1, by omega⟩

/-- Right-half (`b`) coordinate index in `Fin (2 * k)`. -/
@[expose] public def usBIdx {k : ℕ} (i : Fin k) : Fin (2 * k) := ⟨k + i.1, by omega⟩

private theorem usAIdx_ne_usBIdx {k : ℕ} (i j : Fin k) : usAIdx i ≠ usBIdx j := by
  intro h; have := congrArg Fin.val h; dsimp [usAIdx, usBIdx] at this; omega

private theorem usAIdx_injective {k : ℕ} : Function.Injective (@usAIdx k) := by
  intro i j h; have := congrArg Fin.val h; exact Fin.ext this

private theorem usBIdx_injective {k : ℕ} : Function.Injective (@usBIdx k) := by
  intro i j h; have := congrArg Fin.val h; dsimp [usBIdx] at this; exact Fin.ext (by omega)

/-- Hamming weight of the `a`-half of `z : Fin (2 * k) → Bool`. -/
@[expose] public def usWtA {k : ℕ} (z : Fin (2 * k) → Bool) : ℕ :=
  (univ.filter fun i : Fin k => z (usAIdx i) = true).card

/-- Hamming weight of the `b`-half of `z : Fin (2 * k) → Bool`. -/
@[expose] public def usWtB {k : ℕ} (z : Fin (2 * k) → Bool) : ℕ :=
  (univ.filter fun i : Fin k => z (usBIdx i) = true).card

/-- The Section 5.2 partial function `f : {0, 1}^{2k} → {0, 1}` separating `US ∩ coUS` from
`BPP_{3/4 + ε}^{NP[1]}` (and hence `CautiousBPP^{NP[1]}`): `f(a, b) = 1` iff
`weight(a) = 1 ∧ weight(b) ∈ {0, 2}`, and `f(a, b) = 0` iff
`weight(b) = 1 ∧ weight(a) ∈ {0, 2}`. -/
@[expose] public def usSepFn (k : ℕ) : PartialBoolFun (Fin (2 * k) → Bool) := fun z =>
  if usWtA z = 1 ∧ (usWtB z = 0 ∨ usWtB z = 2) then some true
  else if usWtB z = 1 ∧ (usWtA z = 0 ∨ usWtA z = 2) then some false
  else none

/-- Upper bound: for `k = 2 ^ d`, `US^{dt}(usSepFn k) ≤ 1`. -/
public theorem usDT_usSepFn_le (d : ℕ) :
    usDT (usSepFn (2 ^ d)) ≤ 1 := by
  let k := 2 ^ d
  let e := bitsFinEquiv d
  let T : USDT (2 * k) := ⟨d, fun w => [(usAIdx (e w), true)]⟩
  have hTsolves : T.Solves (usSepFn k) := by
    intro z b hfz
    have hcard : (univ.filter fun w : Fin d → Bool => Term.eval (T.terms w) z = true).card =
        usWtA z := by
      refine Finset.card_bij (fun w _ => e w)
        (fun w hw => mem_filter.mpr ⟨mem_univ _, by
          have := (mem_filter.mp hw).2; simpa [T, Term.eval_eq] using this⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun i hi => ⟨e.symm i, mem_filter.mpr ⟨mem_univ _, by
          have := (mem_filter.mp hi).2; simpa [T, Term.eval_eq] using this⟩, e.apply_symm_apply i⟩)
    rw [hcard]
    simp only [usSepFn] at hfz
    split_ifs at hfz with h1 h0
    · injection hfz with hb; subst hb; simp [h1.1]
    · injection hfz with hb; subst hb
      rcases h0.2 with h0a | h2a <;> [simp [h0a]; simp [h2a]]
  refine (usDT_le_cost hTsolves).trans ?_
  have hcost : T.cost ≤ 1 := Finset.sup_le fun _ _ => by simp [T]
  exact_mod_cast hcost

/-- Upper bound: for `k = 2 ^ d`, `coUS^{dt}(usSepFn k) ≤ 1`. -/
public theorem usDT_compl_usSepFn_le (d : ℕ) :
    usDT (complPartial (usSepFn (2 ^ d))) ≤ 1 := by
  let k := 2 ^ d
  let e := bitsFinEquiv d
  let T : USDT (2 * k) := ⟨d, fun w => [(usBIdx (e w), true)]⟩
  have hTsolves : T.Solves (complPartial (usSepFn k)) := by
    intro z b hfz
    have hcard : (univ.filter fun w : Fin d → Bool => Term.eval (T.terms w) z = true).card =
        usWtB z := by
      refine Finset.card_bij (fun w _ => e w)
        (fun w hw => mem_filter.mpr ⟨mem_univ _, by
          have := (mem_filter.mp hw).2; simpa [T, Term.eval_eq] using this⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun i hi => ⟨e.symm i, mem_filter.mpr ⟨mem_univ _, by
          have := (mem_filter.mp hi).2; simpa [T, Term.eval_eq] using this⟩, e.apply_symm_apply i⟩)
    rw [hcard]
    simp only [complPartial_apply, usSepFn] at hfz
    split_ifs at hfz with h1 h0
    · injection hfz with hb; subst hb
      rcases h1.2 with h0b | h2b <;> [simp [h0b]; simp [h2b]]
    · injection hfz with hb; subst hb; simp [h0.1]
    · cases hfz
  refine (usDT_le_cost hTsolves).trans ?_
  have hcost : T.cost ≤ 1 := Finset.sup_le fun _ _ => by simp [T]
  exact_mod_cast hcost

/-- Lift `usSepFn (2 ^ d) ∘ IND_m^{2k}` into `US^{cc}` with cost `d + Nat.clog 2 m`. -/
public theorem usCC_composeInd_usSepFn_le (d m : ℕ) :
    usCC (composeInd (m := m) (usSepFn (2 ^ d))) ≤ ((d + Nat.clog 2 m : ℕ) : ℕ∞) := by
  let k := 2 ^ d
  let c := Nat.clog 2 m
  let e := bitsFinEquiv d
  let P : USCC (Fin (2 * k) → Fin m) (Fin (2 * k) → Fin m → Bool) :=
    { k := d + c
      alice := fun w => {x |
        let i := e (fun j => w ⟨j.1, by omega⟩)
        let α := bitsToNat (fun j : Fin c => w ⟨d + j.1, by omega⟩)
        (x (usAIdx i)).1 = α}
      bob := fun w => {y |
        let i := e (fun j => w ⟨j.1, by omega⟩)
        let α := bitsToNat (fun j : Fin c => w ⟨d + j.1, by omega⟩)
        ∃ h : α < m, y (usAIdx i) ⟨α, h⟩ = true} }
  have hPsolves : P.Solves (composeInd (m := m) (usSepFn k)) := by
    classical
    intro x y b hxy
    have hcard :
        (univ.filter fun w : Fin (d + c) → Bool =>
          x ∈ P.alice w ∧ y ∈ P.bob w).card = usWtA (ind x y) := by
      refine Finset.card_bij (fun w _ => e (fun j => w ⟨j.1, by omega⟩))
        (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ h => ?_) (fun i hi => ?_)
      · obtain ⟨hx, ⟨hα, hy⟩⟩ := (mem_filter.mp hw).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simp only [ind]
        have hfin : (⟨bitsToNat (fun j : Fin c => w ⟨d + j.1, by omega⟩), hα⟩ : Fin m) =
            x (usAIdx (e (fun j => w ⟨j.1, by omega⟩))) := Fin.ext hx.symm
        simpa [hfin] using hy
      · have he1 : (fun j : Fin d => w₁ ⟨j.1, by omega⟩) =
            (fun j : Fin d => w₂ ⟨j.1, by omega⟩) := e.injective h
        have hx1 := (mem_filter.mp hw₁).2.1
        have hx2 := (mem_filter.mp hw₂).2.1
        have hαeq : bitsToNat (fun j : Fin c => w₁ ⟨d + j.1, by omega⟩) =
            bitsToNat (fun j : Fin c => w₂ ⟨d + j.1, by omega⟩) := by
          dsimp only [P, Set.mem_ofPred_eq] at hx1 hx2
          rw [← hx1, ← hx2, h]
        have he2 := bitsToNat_injective hαeq
        funext idx
        by_cases hlt : idx.1 < d
        · exact congrFun he1 ⟨idx.1, hlt⟩
        · have hge : idx.1 - d < c := by omega
          have hidx : (⟨d + (idx.1 - d), by omega⟩ : Fin (d + c)) = idx :=
            Fin.ext (by dsimp; omega)
          simpa [hidx] using congrFun he2 ⟨idx.1 - d, hge⟩
      · have hi' := (mem_filter.mp hi).2
        let wL : Fin d → Bool := e.symm i
        let wR : Fin c → Bool := natToBits c (x (usAIdx i)).1
        let w : Fin (d + c) → Bool := fun idx =>
          if hlt : idx.1 < d then wL ⟨idx.1, hlt⟩ else wR ⟨idx.1 - d, by omega⟩
        have hwL : (fun j : Fin d => w ⟨j.1, by omega⟩) = wL := funext fun j => by simp [w, j.2]
        have hwR : (fun j : Fin c => w ⟨d + j.1, by omega⟩) = wR := funext fun j => by
          have : ¬ (d + j.1 < d) := by omega
          simp [w, this]
        have hltm : (x (usAIdx i)).1 < 2 ^ c :=
          lt_of_lt_of_le (x (usAIdx i)).2 (Nat.le_pow_clog (by norm_num) m)
        have hbits : bitsToNat wR = (x (usAIdx i)).1 := bitsToNat_natToBits hltm
        refine ⟨w, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, by simp [hwL, wL]⟩
        · dsimp only [P, Set.mem_ofPred_eq]; rw [hwL, hwR, hbits]; simp [wL]
        · dsimp only [P, Set.mem_ofPred_eq]; rw [hwL, hwR, hbits]
          refine ⟨(x (usAIdx i)).2, ?_⟩
          simpa [wL, ind] using hi'
    suffices b = true ↔ usWtA (ind x y) = 1 by
      convert this using 2
      convert hcard
    simp only [composeInd_apply, usSepFn] at hxy
    split_ifs at hxy with h1 h0
    · injection hxy with hb; subst hb; simp [h1.1]
    · injection hxy with hb; subst hb
      rcases h0.2 with h0a | h2a <;> [simp [h0a]; simp [h2a]]
  exact usCC_le_cost hPsolves

/-- Lift `coUS` for `usSepFn (2 ^ d) ∘ IND_m^{2k}` into `US^{cc}` with cost `d + Nat.clog 2 m`. -/
public theorem usCC_compl_composeInd_usSepFn_le (d m : ℕ) :
    usCC (complTwoParty (composeInd (m := m) (usSepFn (2 ^ d)))) ≤
      ((d + Nat.clog 2 m : ℕ) : ℕ∞) := by
  let k := 2 ^ d
  let c := Nat.clog 2 m
  let e := bitsFinEquiv d
  let P : USCC (Fin (2 * k) → Fin m) (Fin (2 * k) → Fin m → Bool) :=
    { k := d + c
      alice := fun w => {x |
        let i := e (fun j => w ⟨j.1, by omega⟩)
        let α := bitsToNat (fun j : Fin c => w ⟨d + j.1, by omega⟩)
        (x (usBIdx i)).1 = α}
      bob := fun w => {y |
        let i := e (fun j => w ⟨j.1, by omega⟩)
        let α := bitsToNat (fun j : Fin c => w ⟨d + j.1, by omega⟩)
        ∃ h : α < m, y (usBIdx i) ⟨α, h⟩ = true} }
  have hPsolves : P.Solves (complTwoParty (composeInd (m := m) (usSepFn k))) := by
    classical
    intro x y b hxy
    have hcard :
        (univ.filter fun w : Fin (d + c) → Bool =>
          x ∈ P.alice w ∧ y ∈ P.bob w).card = usWtB (ind x y) := by
      refine Finset.card_bij (fun w _ => e (fun j => w ⟨j.1, by omega⟩))
        (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ h => ?_) (fun i hi => ?_)
      · obtain ⟨hx, ⟨hα, hy⟩⟩ := (mem_filter.mp hw).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simp only [ind]
        have hfin : (⟨bitsToNat (fun j : Fin c => w ⟨d + j.1, by omega⟩), hα⟩ : Fin m) =
            x (usBIdx (e (fun j => w ⟨j.1, by omega⟩))) := Fin.ext hx.symm
        simpa [hfin] using hy
      · have he1 : (fun j : Fin d => w₁ ⟨j.1, by omega⟩) =
            (fun j : Fin d => w₂ ⟨j.1, by omega⟩) := e.injective h
        have hx1 := (mem_filter.mp hw₁).2.1
        have hx2 := (mem_filter.mp hw₂).2.1
        have hαeq : bitsToNat (fun j : Fin c => w₁ ⟨d + j.1, by omega⟩) =
            bitsToNat (fun j : Fin c => w₂ ⟨d + j.1, by omega⟩) := by
          dsimp only [P, Set.mem_ofPred_eq] at hx1 hx2
          rw [← hx1, ← hx2, h]
        have he2 := bitsToNat_injective hαeq
        funext idx
        by_cases hlt : idx.1 < d
        · exact congrFun he1 ⟨idx.1, hlt⟩
        · have hge : idx.1 - d < c := by omega
          have hidx : (⟨d + (idx.1 - d), by omega⟩ : Fin (d + c)) = idx :=
            Fin.ext (by dsimp; omega)
          simpa [hidx] using congrFun he2 ⟨idx.1 - d, hge⟩
      · have hi' := (mem_filter.mp hi).2
        let wL : Fin d → Bool := e.symm i
        let wR : Fin c → Bool := natToBits c (x (usBIdx i)).1
        let w : Fin (d + c) → Bool := fun idx =>
          if hlt : idx.1 < d then wL ⟨idx.1, hlt⟩ else wR ⟨idx.1 - d, by omega⟩
        have hwL : (fun j : Fin d => w ⟨j.1, by omega⟩) = wL := funext fun j => by simp [w, j.2]
        have hwR : (fun j : Fin c => w ⟨d + j.1, by omega⟩) = wR := funext fun j => by
          have : ¬ (d + j.1 < d) := by omega
          simp [w, this]
        have hltm : (x (usBIdx i)).1 < 2 ^ c :=
          lt_of_lt_of_le (x (usBIdx i)).2 (Nat.le_pow_clog (by norm_num) m)
        have hbits : bitsToNat wR = (x (usBIdx i)).1 := bitsToNat_natToBits hltm
        refine ⟨w, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, by simp [hwL, wL]⟩
        · dsimp only [P, Set.mem_ofPred_eq]; rw [hwL, hwR, hbits]; simp [wL]
        · dsimp only [P, Set.mem_ofPred_eq]; rw [hwL, hwR, hbits]
          refine ⟨(x (usBIdx i)).2, ?_⟩
          simpa [wL, ind] using hi'
    suffices b = true ↔ usWtB (ind x y) = 1 by
      convert this using 2
      convert hcard
    simp only [complTwoParty_apply, composeInd_apply, usSepFn] at hxy
    split_ifs at hxy with h1 h0
    · simp only [Option.map_some, Bool.not_true, Option.some.injEq] at hxy
      subst hxy
      rcases h1.2 with h0b | h2b <;> [simp [h0b]; simp [h2b]]
    · simp only [Option.map_some, Bool.not_false, Option.some.injEq] at hxy
      subst hxy; simp [h0.1]
    · simp at hxy
  exact usCC_le_cost hPsolves

/-! #### Lemma 14: `BPP_{3/4 + ε}^{NP[1]dt}(usSepFn k) ≥ 2 * ε * (k - 1)` -/

/-- Input with `a = e_i`, `b = 0`. -/
private def z10 {k : ℕ} (i : Fin k) : Fin (2 * k) → Bool :=
  fun p => decide (p = usAIdx i)

/-- Input with `a = e_i + e_j` (`i ≠ j`), `b = e_l`. -/
private def z21 {k : ℕ} (i j l : Fin k) : Fin (2 * k) → Bool :=
  fun p => decide (p = usAIdx i ∨ p = usAIdx j ∨ p = usBIdx l)

/-- Input with `a = 0`, `b = e_l`. -/
private def z01 {k : ℕ} (l : Fin k) : Fin (2 * k) → Bool :=
  fun p => decide (p = usBIdx l)

/-- Input with `a = e_i`, `b = e_l + e_m` (`l ≠ m`). -/
private def z12 {k : ℕ} (l m i : Fin k) : Fin (2 * k) → Bool :=
  fun p => decide (p = usBIdx l ∨ p = usBIdx m ∨ p = usAIdx i)

private theorem usSepFn_z10 {k : ℕ} (i : Fin k) : usSepFn k (z10 i) = some true := by
  have ha : usWtA (z10 i) = 1 := by
    have : (univ.filter fun u : Fin k => z10 i (usAIdx u) = true) = {i} := by
      ext u; simp [z10, usAIdx_injective.eq_iff]
    rw [usWtA, this, card_singleton]
  have hb : usWtB (z10 i) = 0 := by
    rw [usWtB, card_eq_zero, filter_eq_empty_iff]
    intro u _; simp [z10, (usAIdx_ne_usBIdx i u).symm]
  simp [usSepFn, ha, hb]

private theorem usSepFn_z21 {k : ℕ} {i j : Fin k} (hij : i ≠ j) (l : Fin k) :
    usSepFn k (z21 i j l) = some false := by
  have ha : usWtA (z21 i j l) = 2 := by
    have : (univ.filter fun u : Fin k => z21 i j l (usAIdx u) = true) = {i, j} := by
      ext u; simp [z21, usAIdx_injective.eq_iff, usAIdx_ne_usBIdx]
    rw [usWtA, this, card_pair hij]
  have hb : usWtB (z21 i j l) = 1 := by
    have : (univ.filter fun u : Fin k => z21 i j l (usBIdx u) = true) = {l} := by
      ext u; simp [z21, usBIdx_injective.eq_iff, (usAIdx_ne_usBIdx _ u).symm]
    rw [usWtB, this, card_singleton]
  simp [usSepFn, ha, hb]

private theorem usSepFn_z01 {k : ℕ} (l : Fin k) : usSepFn k (z01 l) = some false := by
  have ha : usWtA (z01 l) = 0 := by
    rw [usWtA, card_eq_zero, filter_eq_empty_iff]
    intro u _; simp [z01, usAIdx_ne_usBIdx]
  have hb : usWtB (z01 l) = 1 := by
    have : (univ.filter fun u : Fin k => z01 l (usBIdx u) = true) = {l} := by
      ext u; simp [z01, usBIdx_injective.eq_iff]
    rw [usWtB, this, card_singleton]
  simp [usSepFn, ha, hb]

private theorem usSepFn_z12 {k : ℕ} {l m : Fin k} (hlm : l ≠ m) (i : Fin k) :
    usSepFn k (z12 l m i) = some true := by
  have ha : usWtA (z12 l m i) = 1 := by
    have : (univ.filter fun u : Fin k => z12 l m i (usAIdx u) = true) = {i} := by
      ext u; simp [z12, usAIdx_injective.eq_iff, usAIdx_ne_usBIdx]
    rw [usWtA, this, card_singleton]
  have hb : usWtB (z12 l m i) = 2 := by
    have : (univ.filter fun u : Fin k => z12 l m i (usBIdx u) = true) = {l, m} := by
      ext u; simp [z12, usBIdx_injective.eq_iff, (usAIdx_ne_usBIdx _ u).symm]
    rw [usWtB, this, card_pair hlm]
  simp [usSepFn, ha, hb]

/-- Set of ordered triples `(i, j, l) ∈ Fin k × Fin k × Fin k` with `i ≠ j`. -/
private def usTriples (k : ℕ) : Finset (Fin k × Fin k × Fin k) :=
  univ.filter fun p => p.1 ≠ p.2.1

private theorem usTriples_filter_fst_card {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    ((usTriples k).filter fun p => P p.1).card =
      (univ.filter P).card * ((k - 1) * k) := by
  have hbij : ((usTriples k).filter fun p => P p.1).card =
      ((univ.filter P).biUnion fun i =>
        ((univ.filter fun j : Fin k => i ≠ j) ×ˢ (univ : Finset (Fin k))).image
          (fun q => (i, q))).card := by
    congr 1; ext ⟨i, j, l⟩
    simp only [usTriples, mem_filter, mem_univ, true_and, mem_biUnion, mem_image, mem_product,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hij, hP⟩
      exact ⟨i, hP, (j, l), ⟨hij, trivial⟩, rfl, rfl⟩
    · rintro ⟨i', hP, ⟨j', l'⟩, ⟨hij, _⟩, h1, h2⟩
      cases h1; cases h2; exact ⟨hij, hP⟩
  rw [hbij, card_biUnion]
  · have hterm : ∀ i : Fin k,
        (((univ.filter fun j : Fin k => i ≠ j) ×ˢ (univ : Finset (Fin k))).image
          (fun q => (i, q))).card = (k - 1) * k := fun i => by
      rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), card_product, card_univ,
        Fintype.card_fin]
      have hne : (univ.filter fun j : Fin k => i ≠ j) = univ.erase i := by
        ext j; simp [ne_comm]
      rw [hne, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    simp_rw [hterm, sum_const, smul_eq_mul]
  · intro i₁ _ i₂ _ hne
    rw [Function.onFun, disjoint_left]; intro p h1 h2
    obtain ⟨_, _, rfl⟩ := mem_image.mp h1
    obtain ⟨_, _, h2'⟩ := mem_image.mp h2
    exact hne (Prod.mk.inj h2').1.symm

private theorem usTriples_card (k : ℕ) : (usTriples k).card = k * (k - 1) * k := by
  have h := usTriples_filter_fst_card (k := k) (fun _ => True)
  have h1 : (usTriples k).filter (fun _ => True) = usTriples k := by ext p; simp
  have h2 : (univ.filter fun _ : Fin k => True) = univ := by ext i; simp
  rw [h1, h2, card_univ, Fintype.card_fin] at h
  linarith [show k * ((k - 1) * k) = k * (k - 1) * k by ring]

/-- Counting pairs `(j, l)` with `j ≠ i` hitting a forbidden set `F`. -/
private theorem pair_hit_card_le {k : ℕ} (i : Fin k) (F : Finset (Fin (2 * k)))
    (toA toB : Fin k → Fin (2 * k))
    (hAinj : Function.Injective toA) (hBinj : Function.Injective toB)
    (hAB : ∀ u v, toA u ≠ toB v) :
    (((univ.filter fun j : Fin k => i ≠ j) ×ˢ (univ : Finset (Fin k))).filter
      fun p => toA p.1 ∈ F ∨ toB p.2 ∈ F).card ≤ F.card * k := by
  let FA := univ.filter fun j : Fin k => toA j ∈ F
  let FB := univ.filter fun l : Fin k => toB l ∈ F
  have hFAB_card : FA.card + FB.card ≤ F.card := by
    have hdisj : Disjoint (FA.image toA) (FB.image toB) := by
      rw [disjoint_left]; intro x h1 h2
      obtain ⟨u, _, rfl⟩ := mem_image.mp h1
      obtain ⟨v, _, h2'⟩ := mem_image.mp h2
      exact hAB u v h2'.symm
    have hsub : FA.image toA ∪ FB.image toB ⊆ F := by
      intro x hx
      rcases mem_union.mp hx with h1 | h2
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp h1; exact (mem_filter.mp hu).2
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp h2; exact (mem_filter.mp hv).2
    calc FA.card + FB.card
        = (FA.image toA).card + (FB.image toB).card := by
          rw [card_image_of_injective _ hAinj, card_image_of_injective _ hBinj]
      _ = (FA.image toA ∪ FB.image toB).card := (card_union_of_disjoint hdisj).symm
      _ ≤ F.card := card_le_card hsub
  have hsub : (((univ.filter fun j : Fin k => i ≠ j) ×ˢ (univ : Finset (Fin k))).filter
      fun p => toA p.1 ∈ F ∨ toB p.2 ∈ F) ⊆
      (FA ×ˢ (univ : Finset (Fin k))) ∪ ((univ : Finset (Fin k)) ×ˢ FB) := by
    intro ⟨j, l⟩ hp
    rcases (mem_filter.mp hp).2 with h1 | h2
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_univ _⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, h2⟩⟩)
  calc _ ≤ ((FA ×ˢ (univ : Finset (Fin k))) ∪ ((univ : Finset (Fin k)) ×ˢ FB)).card :=
        card_le_card hsub
    _ ≤ (FA ×ˢ (univ : Finset (Fin k))).card + ((univ : Finset (Fin k)) ×ˢ FB).card :=
        card_union_le _ _
    _ = (FA.card + FB.card) * k := by simp [card_product]; ring
    _ ≤ F.card * k := Nat.mul_le_mul_right k hFAB_card

/-- Core coupling bound for a single deterministic `P^{NP[1]}` decision tree on `usSepFn k`:
under the 4-class mixture distribution (weight `1/4` each on `C10`, `C21`, `C01`, `C12`),
the success probability is at most `3 / 4 + (d + w) / (2 * (k - 1))`. -/
private theorem usSepFn_det_tree_coupling {k : ℕ} (hk : 2 ≤ k)
    (tr : DecisionTree (Fin (2 * k)) (BPPNP1DTLeaf (2 * k))) :
    let eval : (Fin (2 * k) → Bool) → Bool := fun z =>
      let lf := tr.eval z
      lf.out (DNF.eval lf.dnf z)
    let d := tr.depth
    let w := treeLeafMax (fun lf => DNF.width lf.dnf) tr
    let p10 : ℝ := ((univ.filter fun i : Fin k => eval (z10 i) = true).card : ℝ) / (k : ℝ)
    let p21 : ℝ := ((usTriples k).filter fun p => eval (z21 p.1 p.2.1 p.2.2) = false).card /
        ((k * (k - 1) * k : ℕ) : ℝ)
    let p01 : ℝ := ((univ.filter fun l : Fin k => eval (z01 l) = false).card : ℝ) / (k : ℝ)
    let p12 : ℝ := ((usTriples k).filter fun p => eval (z12 p.1 p.2.1 p.2.2) = true).card /
        ((k * (k - 1) * k : ℕ) : ℝ)
    (p10 + p21 + p01 + p12) / 4 ≤ 3 / 4 + ((d : ℝ) + (w : ℝ)) / (2 * ((k - 1 : ℕ) : ℝ)) := by
  intro eval d w p10 p21 p01 p12
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkm1pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hden_nat : 0 < k * (k - 1) * k := by
    have h1 : 0 < k := by omega
    have h2 : 0 < k - 1 := by omega
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h1
  have hdenpos : (0 : ℝ) < ((k * (k - 1) * k : ℕ) : ℝ) := by exact_mod_cast hden_nat
  have hp10_le : p10 ≤ 1 := by
    dsimp only [p10]; rw [div_le_one hkpos]
    have : (univ.filter fun i : Fin k => eval (z10 i) = true).card ≤ k :=
      (card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have hp01_le : p01 ≤ 1 := by
    dsimp only [p01]; rw [div_le_one hkpos]
    have : (univ.filter fun l : Fin k => eval (z01 l) = false).card ≤ k :=
      (card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have hp21_le : p21 ≤ 1 := by
    dsimp only [p21]; rw [div_le_one hdenpos]
    have : ((usTriples k).filter fun p => eval (z21 p.1 p.2.1 p.2.2) = false).card ≤
        k * (k - 1) * k := (card_filter_le _ _).trans_eq (usTriples_card k)
    exact_mod_cast this
  have hp12_le : p12 ≤ 1 := by
    dsimp only [p12]; rw [div_le_one hdenpos]
    have : ((usTriples k).filter fun p => eval (z12 p.1 p.2.1 p.2.2) = true).card ≤
        k * (k - 1) * k := (card_filter_le _ _).trans_eq (usTriples_card k)
    exact_mod_cast this
  let z0 : Fin (2 * k) → Bool := fun _ => false
  let v := tr.eval z0
  let Spath := pathCoords tr z0
  have hSpath : Spath.card ≤ d := pathCoords_card_le tr z0
  have hDv_width : DNF.width v.dnf ≤ w := le_treeLeafMax_eval (fun lf => DNF.width lf.dnf) tr z0
  -- Unified coupling helper for both `b = true` (`(C10, C21)`) and `b = false` (`(C01, C12)`).
  have hcouple : ∀ (toA toB : Fin k → Fin (2 * k))
      (hAinj : Function.Injective toA) (hBinj : Function.Injective toB)
      (hAB : ∀ u v, toA u ≠ toB v) (b : Bool) (hb : v.out true = b),
      let zOne (i : Fin k) : Fin (2 * k) → Bool := fun p => decide (p = toA i)
      let zTwo (i j l : Fin k) : Fin (2 * k) → Bool :=
        fun p => decide (p = toA i ∨ p = toA j ∨ p = toB l)
      ((univ.filter fun i : Fin k => eval (zOne i) = b).card : ℝ) / (k : ℝ) +
        (((usTriples k).filter fun p => eval (zTwo p.1 p.2.1 p.2.2) = !b).card : ℝ) /
          ((k * (k - 1) * k : ℕ) : ℝ) ≤
        1 + 2 * ((d : ℝ) + (w : ℝ)) / ((k - 1 : ℕ) : ℝ) := by
    intro toA toB hAinj hBinj hAB b hb zOne zTwo
    have hOne_eq : ((univ.filter fun i : Fin k => eval (zOne i) = b).card : ℝ) / (k : ℝ) =
        (((usTriples k).filter fun p => eval (zOne p.1) = b).card : ℝ) /
          ((k * (k - 1) * k : ℕ) : ℝ) := by
      rw [usTriples_filter_fst_card (fun i => eval (zOne i) = b)]
      push_cast
      have hkm1ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := hkm1pos.ne'
      have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
      field_simp [hkne, hkm1ne]
    let bad := (usTriples k).filter fun p =>
      eval (zOne p.1) = b ∧ eval (zTwo p.1 p.2.1 p.2.2) = !b
    have hbad_le : bad.card ≤ (2 * d + w) * k * k := by
      let bad₁ := bad.filter fun p => toA p.1 ∈ Spath
      let bad₂ := bad.filter fun p => toA p.1 ∉ Spath
      have hsplit : bad.card = bad₁.card + bad₂.card :=
        (card_filter_add_card_filter_not (s := bad) (fun p => toA p.1 ∈ Spath)).symm
      have hbad₁ : bad₁.card ≤ d * k * k := by
        let hitA := univ.filter fun i : Fin k => toA i ∈ Spath
        have hhitA : hitA.card ≤ d := by
          have : hitA.image toA ⊆ Spath := fun x hx => by
            obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hi).2
          calc hitA.card = (hitA.image toA).card := (card_image_of_injective _ hAinj).symm
            _ ≤ Spath.card := card_le_card this
            _ ≤ d := hSpath
        have hsub : bad₁ ⊆ hitA ×ˢ ((univ : Finset (Fin k)) ×ˢ (univ : Finset (Fin k))) := by
          intro ⟨i, j, l⟩ hp
          exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩,
            mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩
        calc bad₁.card ≤ (hitA ×ˢ ((univ : Finset (Fin k)) ×ˢ (univ : Finset (Fin k)))).card :=
              card_le_card hsub
          _ = hitA.card * (k * k) := by simp [card_product]
          _ ≤ d * (k * k) := Nat.mul_le_mul_right _ hhitA
          _ = d * k * k := by ring
      have hbad₂ : bad₂.card ≤ k * ((d + w) * k) := by
        have hfiber : ∀ i : Fin k, (bad₂.filter fun p => p.1 = i).card ≤ (d + w) * k := by
          intro i
          by_cases hreach : toA i ∉ Spath ∧ eval (zOne i) = b
          · have htr_i : tr.eval (zOne i) = v := by
              refine eval_eq_of_agree_pathCoords tr z0 (zOne i) fun q hq => ?_
              have hqne : q ≠ toA i := fun h => hreach.1 (h ▸ hq)
              simp [zOne, z0, hqne]
            have hexF : ∃ F : Finset (Fin (2 * k)), F.card ≤ d + w ∧
                ∀ (j l : Fin k), i ≠ j → toA j ∉ F → toB l ∉ F → eval (zTwo i j l) = b := by
              by_cases hvf : v.out false = b
              · refine ⟨Spath, by omega, fun j l _ hj hl => ?_⟩
                have htr' : tr.eval (zTwo i j l) = v := by
                  refine eval_eq_of_agree_pathCoords tr z0 (zTwo i j l) fun q hq => ?_
                  have h1 : q ≠ toA i := fun h => hreach.1 (h ▸ hq)
                  have h2 : q ≠ toA j := fun h => hj (h ▸ hq)
                  have h3 : q ≠ toB l := fun h => hl (h ▸ hq)
                  simp [zTwo, z0, h1, h2, h3]
                dsimp only [eval]; rw [htr']
                cases DNF.eval v.dnf (zTwo i j l) <;> [exact hvf; exact hb]
              · have hDtrue : DNF.eval v.dnf (zOne i) = true := by
                  have hev := hreach.2
                  dsimp only [eval] at hev; rw [htr_i] at hev
                  cases hD : DNF.eval v.dnf (zOne i)
                  · rw [hD] at hev; exact absurd hev hvf
                  · rfl
                obtain ⟨term, htermD, htermz⟩ := (DNF.eval_eq_true_iff _ _).mp hDtrue
                let St : Finset (Fin (2 * k)) := (term.map Prod.fst).toFinset
                have hSt : St.card ≤ w :=
                  (List.toFinset_card_le _).trans
                    ((List.length_map _).le.trans ((DNF.length_le_width htermD).trans hDv_width))
                refine ⟨Spath ∪ St, (card_union_le _ _).trans (by omega), fun j l _ hj hl => ?_⟩
                have htr' : tr.eval (zTwo i j l) = v := by
                  refine eval_eq_of_agree_pathCoords tr z0 (zTwo i j l) fun q hq => ?_
                  have h1 : q ≠ toA i := fun h => hreach.1 (h ▸ hq)
                  have h2 : q ≠ toA j := fun h => hj (mem_union_left _ (h ▸ hq))
                  have h3 : q ≠ toB l := fun h => hl (mem_union_left _ (h ▸ hq))
                  simp [zTwo, z0, h1, h2, h3]
                have hterm' : Term.eval term (zTwo i j l) = true := by
                  rw [Term.eval_eq_true_iff]
                  intro p hp
                  have hpSt : p.1 ∈ St := List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
                  have h2 : p.1 ≠ toA j := fun h => hj (mem_union_right _ (h ▸ hpSt))
                  have h3 : p.1 ≠ toB l := fun h => hl (mem_union_right _ (h ▸ hpSt))
                  have hsame : zTwo i j l p.1 = zOne i p.1 := by simp [zTwo, zOne, h2, h3]
                  rw [hsame]
                  exact (Term.eval_eq_true_iff _ _).mp htermz p hp
                have hD' : DNF.eval v.dnf (zTwo i j l) = true :=
                  (DNF.eval_eq_true_iff _ _).mpr ⟨term, htermD, hterm'⟩
                dsimp only [eval]; rw [htr', hD', hb]
            obtain ⟨F, hFcard, hFgood⟩ := hexF
            have hsub : (bad₂.filter fun p => p.1 = i).image Prod.snd ⊆
                ((univ.filter fun j : Fin k => i ≠ j) ×ˢ (univ : Finset (Fin k))).filter
                  (fun p => toA p.1 ∈ F ∨ toB p.2 ∈ F) := by
              intro q hq
              obtain ⟨⟨i', j, l⟩, hp, rfl⟩ := mem_image.mp hq
              have hi' : i' = i := (mem_filter.mp hp).2
              subst i'
              have hbadmem := (mem_filter.mp (mem_filter.mp hp).1).1
              have hij : i ≠ j := (mem_filter.mp (mem_filter.mp hbadmem).1).2
              have herr : eval (zTwo i j l) = !b := (mem_filter.mp hbadmem).2.2
              refine mem_filter.mpr
                ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hij⟩, mem_univ _⟩, ?_⟩
              by_contra hnot
              push Not at hnot
              have hok := hFgood j l hij hnot.1 hnot.2
              rw [hok] at herr; cases b <;> cases herr
            have hinj : Set.InjOn Prod.snd
                ((bad₂.filter fun p => p.1 = i : Finset (Fin k × Fin k × Fin k)) :
                  Set (Fin k × Fin k × Fin k)) := by
              intro ⟨i₁, q₁⟩ h1 ⟨i₂, q₂⟩ h2 hq
              have e1 : i₁ = i := (mem_filter.mp h1).2
              have e2 : i₂ = i := (mem_filter.mp h2).2
              exact Prod.ext (e1.trans e2.symm) hq
            calc (bad₂.filter fun p => p.1 = i).card
                = ((bad₂.filter fun p => p.1 = i).image Prod.snd).card :=
                    (card_image_of_injOn hinj).symm
              _ ≤ (((univ.filter fun j : Fin k => i ≠ j) ×ˢ (univ : Finset (Fin k))).filter
                    fun p => toA p.1 ∈ F ∨ toB p.2 ∈ F).card := card_le_card hsub
              _ ≤ F.card * k := pair_hit_card_le i F toA toB hAinj hBinj hAB
              _ ≤ (d + w) * k := Nat.mul_le_mul_right k hFcard
          · have hempty : bad₂.filter (fun p => p.1 = i) = ∅ := by
              rw [filter_eq_empty_iff]; intro ⟨i', j, l⟩ hp hi'
              dsimp only at hi'; subst hi'
              exact hreach ⟨(mem_filter.mp hp).2, (mem_filter.mp (mem_filter.mp hp).1).2.1⟩
            rw [hempty, card_empty]; exact Nat.zero_le _
        have hsum : bad₂.card = ∑ i : Fin k, (bad₂.filter fun p => p.1 = i).card := by
          rw [← card_biUnion]
          · congr 1; ext p; simp [mem_biUnion, mem_filter]
          · intro i₁ _ i₂ _ hne
            rw [Function.onFun, disjoint_left]; intro p h1 h2
            exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        rw [hsum]
        calc ∑ i : Fin k, (bad₂.filter fun p => p.1 = i).card
            ≤ ∑ _i : Fin k, ((d + w) * k) := sum_le_sum fun i _ => hfiber i
          _ = k * ((d + w) * k) := by simp [sum_const]
      have htot : d * k * k + k * ((d + w) * k) = (2 * d + w) * k * k := by ring
      omega
    have hcard_sum : ((usTriples k).filter fun p => eval (zOne p.1) = b).card +
        ((usTriples k).filter fun p => eval (zTwo p.1 p.2.1 p.2.2) = !b).card ≤
        (usTriples k).card + bad.card := by
      have hcu := card_union_add_card_inter
        ((usTriples k).filter fun p => eval (zOne p.1) = b)
        ((usTriples k).filter fun p => eval (zTwo p.1 p.2.1 p.2.2) = !b)
      have hinter : (((usTriples k).filter fun p => eval (zOne p.1) = b) ∩
          ((usTriples k).filter fun p => eval (zTwo p.1 p.2.1 p.2.2) = !b)) = bad := by
        ext p; simp only [bad, mem_inter, mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, _, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h1, h3⟩⟩
      have hunion : (((usTriples k).filter fun p => eval (zOne p.1) = b) ∪
          ((usTriples k).filter fun p => eval (zTwo p.1 p.2.1 p.2.2) = !b)) ⊆ usTriples k :=
        union_subset (filter_subset _ _) (filter_subset _ _)
      have huc := card_le_card hunion
      rw [hinter] at hcu; omega
    have hnumR : (((usTriples k).filter fun p => eval (zOne p.1) = b).card : ℝ) +
        (((usTriples k).filter fun p => eval (zTwo p.1 p.2.1 p.2.2) = !b).card : ℝ) ≤
        ((k * (k - 1) * k : ℕ) : ℝ) + ((2 * d + w : ℕ) : ℝ) * (k : ℝ) * (k : ℝ) := by
      have hnat : ((usTriples k).filter fun p => eval (zOne p.1) = b).card +
          ((usTriples k).filter fun p => eval (zTwo p.1 p.2.1 p.2.2) = !b).card ≤
          k * (k - 1) * k + (2 * d + w) * k * k := by
        rw [← usTriples_card k]; omega
      exact_mod_cast hnat
    rw [hOne_eq, ← add_div, div_le_iff₀ hdenpos]
    have hmul : (1 + 2 * ((d : ℝ) + (w : ℝ)) / ((k - 1 : ℕ) : ℝ)) *
        ((k * (k - 1) * k : ℕ) : ℝ) =
        ((k * (k - 1) * k : ℕ) : ℝ) + (2 * (d : ℝ) + 2 * (w : ℝ)) * (k : ℝ) * (k : ℝ) := by
      push_cast
      have hkm1ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := hkm1pos.ne'
      field_simp [hkm1ne]
    rw [hmul]
    have hdw : ((2 * d + w : ℕ) : ℝ) ≤ 2 * (d : ℝ) + 2 * (w : ℝ) := by
      push_cast; linarith
    have hdwk : ((2 * d + w : ℕ) : ℝ) * (k : ℝ) * (k : ℝ) ≤
        (2 * (d : ℝ) + 2 * (w : ℝ)) * (k : ℝ) * (k : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hdw hkpos.le
      exact mul_le_mul_of_nonneg_right h1 hkpos.le
    linarith
  have hdiv4 : (2 * ((d : ℝ) + (w : ℝ)) / ((k - 1 : ℕ) : ℝ)) / 4 =
      ((d : ℝ) + (w : ℝ)) / (2 * ((k - 1 : ℕ) : ℝ)) := by ring
  cases hvout : v.out true with
  | true =>
    have h : p10 + p21 ≤ 1 + 2 * ((d : ℝ) + (w : ℝ)) / ((k - 1 : ℕ) : ℝ) :=
      hcouple usAIdx usBIdx usAIdx_injective usBIdx_injective usAIdx_ne_usBIdx true hvout
    linarith
  | false =>
    have h : p01 + p12 ≤ 1 + 2 * ((d : ℝ) + (w : ℝ)) / ((k - 1 : ℕ) : ℝ) :=
      hcouple usBIdx usAIdx usBIdx_injective usAIdx_injective
        (fun u v => (usAIdx_ne_usBIdx v u).symm) false hvout
    linarith

/-- **Lemma 14**: For every `k ≥ 2`, `ε > 0`, and every `BPP^{NP[1]}`-type decision tree `T`
solving `usSepFn k` with success probability `≥ 3 / 4 + ε`, `T.cost ≥ 2 * ε * (k - 1)`. -/
public theorem lemma14_bppNP1_lower_bound {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (_hε : 0 < ε)
    (T : BPPNP1DT (2 * k)) (hT : T.Solves (3 / 4 + ε) (usSepFn k)) :
    2 * ε * ((k - 1 : ℕ) : ℝ) ≤ (T.cost : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkm1pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hden_nat : 0 < k * (k - 1) * k := by
    have h1 : 0 < k := by omega
    have h2 : 0 < k - 1 := by omega
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h1
  have hdenpos : (0 : ℝ) < ((k * (k - 1) * k : ℕ) : ℝ) := by exact_mod_cast hden_nat
  have hpow : (0 : ℝ) < (2 : ℝ) ^ T.r := by positivity
  let avg10 : ℝ := (∑ i : Fin k, ((univ.filter fun s => T.evalBranch s (z10 i) = true).card : ℝ)) /
    ((k : ℝ) * (2 : ℝ) ^ T.r)
  let avg21 : ℝ := (∑ p ∈ usTriples k,
      ((univ.filter fun s => T.evalBranch s (z21 p.1 p.2.1 p.2.2) = false).card : ℝ)) /
    (((k * (k - 1) * k : ℕ) : ℝ) * (2 : ℝ) ^ T.r)
  let avg01 : ℝ := (∑ l : Fin k, ((univ.filter fun s => T.evalBranch s (z01 l) = false).card : ℝ)) /
    ((k : ℝ) * (2 : ℝ) ^ T.r)
  let avg12 : ℝ := (∑ p ∈ usTriples k,
      ((univ.filter fun s => T.evalBranch s (z12 p.1 p.2.1 p.2.2) = true).card : ℝ)) /
    (((k * (k - 1) * k : ℕ) : ℝ) * (2 : ℝ) ^ T.r)
  have h10 : 3 / 4 + ε ≤ avg10 := by
    dsimp only [avg10]; rw [le_div_iff₀ (by positivity)]
    calc (3 / 4 + ε) * ((k : ℝ) * (2 : ℝ) ^ T.r)
        = ∑ _i : Fin k, (3 / 4 + ε) * (2 : ℝ) ^ T.r := by simp [sum_const]; ring
      _ ≤ ∑ i : Fin k, ((univ.filter fun s => T.evalBranch s (z10 i) = true).card : ℝ) :=
          sum_le_sum fun i _ => hT (z10 i) true (usSepFn_z10 i)
  have h01 : 3 / 4 + ε ≤ avg01 := by
    dsimp only [avg01]; rw [le_div_iff₀ (by positivity)]
    calc (3 / 4 + ε) * ((k : ℝ) * (2 : ℝ) ^ T.r)
        = ∑ _l : Fin k, (3 / 4 + ε) * (2 : ℝ) ^ T.r := by simp [sum_const]; ring
      _ ≤ ∑ l : Fin k, ((univ.filter fun s => T.evalBranch s (z01 l) = false).card : ℝ) :=
          sum_le_sum fun l _ => hT (z01 l) false (usSepFn_z01 l)
  have h21 : 3 / 4 + ε ≤ avg21 := by
    dsimp only [avg21]; rw [le_div_iff₀ (by positivity)]
    calc (3 / 4 + ε) * (((k * (k - 1) * k : ℕ) : ℝ) * (2 : ℝ) ^ T.r)
        = ∑ _p ∈ usTriples k, (3 / 4 + ε) * (2 : ℝ) ^ T.r := by
          rw [sum_const, usTriples_card, nsmul_eq_mul]; ring
      _ ≤ ∑ p ∈ usTriples k,
            ((univ.filter fun s => T.evalBranch s (z21 p.1 p.2.1 p.2.2) = false).card : ℝ) :=
          sum_le_sum fun p hp => hT (z21 p.1 p.2.1 p.2.2) false
            (usSepFn_z21 (mem_filter.mp hp).2 p.2.2)
  have h12 : 3 / 4 + ε ≤ avg12 := by
    dsimp only [avg12]; rw [le_div_iff₀ (by positivity)]
    calc (3 / 4 + ε) * (((k * (k - 1) * k : ℕ) : ℝ) * (2 : ℝ) ^ T.r)
        = ∑ _p ∈ usTriples k, (3 / 4 + ε) * (2 : ℝ) ^ T.r := by
          rw [sum_const, usTriples_card, nsmul_eq_mul]; ring
      _ ≤ ∑ p ∈ usTriples k,
            ((univ.filter fun s => T.evalBranch s (z12 p.1 p.2.1 p.2.2) = true).card : ℝ) :=
          sum_le_sum fun p hp => hT (z12 p.1 p.2.1 p.2.2) true
            (usSepFn_z12 (mem_filter.mp hp).2 p.2.2)
  have hswap : ∀ {ι : Type} (S : Finset ι) (P : (Fin T.r → Bool) → ι → Bool),
      (∑ x ∈ S, ((univ.filter fun s => P s x = true).card : ℝ)) =
        ∑ s : Fin T.r → Bool, ((S.filter fun x => P s x = true).card : ℝ) := by
    intro ι S P
    have h1 : ∀ x ∈ S, ((univ.filter fun s => P s x = true).card : ℝ) =
        ∑ s : Fin T.r → Bool, if P s x = true then (1 : ℝ) else 0 := fun _ _ => by simp [sum_boole]
    have h2 : ∀ s : Fin T.r → Bool, ((S.filter fun x => P s x = true).card : ℝ) =
        ∑ x ∈ S, if P s x = true then (1 : ℝ) else 0 := fun _ => by simp [sum_boole]
    rw [sum_congr rfl h1, sum_comm]; exact sum_congr rfl fun s _ => (h2 s).symm
  have hupper : (avg10 + avg21 + avg01 + avg12) / 4 ≤
      3 / 4 + (T.cost : ℝ) / (2 * ((k - 1 : ℕ) : ℝ)) := by
    have heq : (avg10 + avg21 + avg01 + avg12) / 4 =
        (∑ s : Fin T.r → Bool,
          ((((univ.filter fun i : Fin k => T.evalBranch s (z10 i) = true).card : ℝ) / (k : ℝ)) +
           (((usTriples k).filter fun p => T.evalBranch s (z21 p.1 p.2.1 p.2.2) = false).card /
             ((k * (k - 1) * k : ℕ) : ℝ)) +
           (((univ.filter fun l : Fin k => T.evalBranch s (z01 l) = false).card : ℝ) / (k : ℝ)) +
           (((usTriples k).filter fun p => T.evalBranch s (z12 p.1 p.2.1 p.2.2) = true).card /
             ((k * (k - 1) * k : ℕ) : ℝ))) / 4) / (2 : ℝ) ^ T.r := by
      have s1 := hswap (univ : Finset (Fin k))
        (fun s (i : Fin k) => T.evalBranch s (z10 i) == true)
      have s2 := hswap (usTriples k)
        (fun s p => T.evalBranch s (z21 p.1 p.2.1 p.2.2) == false)
      have s3 := hswap (univ : Finset (Fin k))
        (fun s (l : Fin k) => T.evalBranch s (z01 l) == false)
      have s4 := hswap (usTriples k)
        (fun s p => T.evalBranch s (z12 p.1 p.2.1 p.2.2) == true)
      simp only [beq_iff_eq] at s1 s2 s3 s4
      dsimp only [avg10, avg21, avg01, avg12]
      rw [s1, s2, s3, s4]
      simp only [sum_div, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      have h2ne : (2 : ℝ) ^ T.r ≠ 0 := hpow.ne'
      have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
      have hdne : ((k * (k - 1) * k : ℕ) : ℝ) ≠ 0 := hdenpos.ne'
      field_simp [h2ne, hkne, hdne]
    rw [heq, div_le_iff₀ hpow]
    calc _ ≤ ∑ _s : Fin T.r → Bool, (3 / 4 + (T.cost : ℝ) / (2 * ((k - 1 : ℕ) : ℝ))) := by
            refine sum_le_sum fun s _ => ?_
            have hc := usSepFn_det_tree_coupling hk (T.trees s)
            have hdw : ((T.trees s).depth : ℝ) +
                (treeLeafMax (fun lf => DNF.width lf.dnf) (T.trees s) : ℝ) ≤ (T.cost : ℝ) := by
              have h1 : (T.trees s).depth ≤ univ.sup fun s' => (T.trees s').depth :=
                Finset.le_sup (f := fun s' => (T.trees s').depth) (mem_univ s)
              have h2 : treeLeafMax (fun lf => DNF.width lf.dnf) (T.trees s) ≤
                  univ.sup fun s' => treeLeafMax (fun lf => DNF.width lf.dnf) (T.trees s') :=
                Finset.le_sup (f := fun s' => treeLeafMax (fun lf => DNF.width lf.dnf) (T.trees s'))
                  (mem_univ s)
              have hnat : (T.trees s).depth +
                  treeLeafMax (fun lf => DNF.width lf.dnf) (T.trees s) ≤ T.cost := by
                rw [BPPNP1DT.cost_eq]; omega
              exact_mod_cast hnat
            have hdiv_le : (((T.trees s).depth : ℝ) +
                (treeLeafMax (fun lf => DNF.width lf.dnf) (T.trees s) : ℝ)) /
                  (2 * ((k - 1 : ℕ) : ℝ)) ≤
                (T.cost : ℝ) / (2 * ((k - 1 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right hdw (by positivity)
            exact hc.trans (by linarith)
      _ = (3 / 4 + (T.cost : ℝ) / (2 * ((k - 1 : ℕ) : ℝ))) * (2 : ℝ) ^ T.r := by
            rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              nsmul_eq_mul]; push_cast; ring
  have hε_le : ε ≤ (T.cost : ℝ) / (2 * ((k - 1 : ℕ) : ℝ)) := by linarith
  have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((k - 1 : ℕ) : ℝ))).mp hε_le
  linarith

/-- Complementary upper bound (Section 5.2): `BPP_{3/4}^{NP[1]dt}(usSepFn k) ≤ 2` for every `k`. -/
public theorem bppNP1DT_three_fourths_le_two (k : ℕ) :
    bppNP1DT (3 / 4) (usSepFn k) ≤ 2 := by
  let dnfGe1 (idx : Fin k → Fin (2 * k)) : DNF (2 * k) :=
    (List.finRange k).map fun i => [(idx i, true)]
  let dnfGe2 (idx : Fin k → Fin (2 * k)) : DNF (2 * k) :=
    (List.finRange k).flatMap fun i =>
      ((List.finRange k).filter fun j => decide (i < j)).map fun j =>
        [(idx i, true), (idx j, true)]
  have hge1_eval : ∀ (idx : Fin k → Fin (2 * k)) (z : Fin (2 * k) → Bool),
      DNF.eval (dnfGe1 idx) z = true ↔
        1 ≤ (univ.filter fun i : Fin k => z (idx i) = true).card := by
    intro idx z
    rw [DNF.eval_eq_true_iff]
    constructor
    · rintro ⟨t, ht, htz⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
      have hi : z (idx i) = true := by simpa [Term.eval_eq] using htz
      exact Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    · intro hcard
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
      refine ⟨[(idx i, true)], List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
      simpa [Term.eval_eq] using (mem_filter.mp hi).2
  have hge2_eval : ∀ (idx : Fin k → Fin (2 * k)) (z : Fin (2 * k) → Bool),
      DNF.eval (dnfGe2 idx) z = true ↔
        2 ≤ (univ.filter fun i : Fin k => z (idx i) = true).card := by
    intro idx z
    rw [DNF.eval_eq_true_iff]
    constructor
    · rintro ⟨t, ht, htz⟩
      obtain ⟨i, _, ht'⟩ := List.mem_flatMap.mp ht
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht'
      have hij : i < j := of_decide_eq_true (List.mem_filter.mp hj).2
      have hi : z (idx i) = true := (Term.eval_eq_true_iff _ _).mp htz (idx i, true) (by simp)
      have hj' : z (idx j) = true := (Term.eval_eq_true_iff _ _).mp htz (idx j, true) (by simp)
      have hsub : ({i, j} : Finset (Fin k)) ⊆ univ.filter fun u : Fin k => z (idx u) = true := by
        intro u hu
        rcases mem_insert.mp hu with rfl | hu'
        · exact mem_filter.mpr ⟨mem_univ _, hi⟩
        · rw [mem_singleton.mp hu']; exact mem_filter.mpr ⟨mem_univ _, hj'⟩
      calc 2 = ({i, j} : Finset (Fin k)).card := (card_pair hij.ne).symm
        _ ≤ _ := card_le_card hsub
    · intro hcard
      have hlt1 : 1 < (univ.filter fun i : Fin k => z (idx i) = true).card := by omega
      obtain ⟨i, hi, j, hj, hne⟩ := Finset.one_lt_card.mp hlt1
      have hi' : z (idx i) = true := (mem_filter.mp hi).2
      have hj' : z (idx j) = true := (mem_filter.mp hj).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨[(idx i, true), (idx j, true)], List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hlt⟩,
            rfl⟩⟩, ?_⟩
        simp [Term.eval_eq, hi', hj']
      · refine ⟨[(idx j, true), (idx i, true)], List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
          List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hgt⟩,
            rfl⟩⟩, ?_⟩
        simp [Term.eval_eq, hi', hj']
  have hge1_width : ∀ idx, DNF.width (dnfGe1 idx) ≤ 1 := fun idx =>
    DNF.width_le_iff.mpr fun t ht => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht; simp
  have hge2_width : ∀ idx, DNF.width (dnfGe2 idx) ≤ 2 := fun idx =>
    DNF.width_le_iff.mpr fun t ht => by
      obtain ⟨_, _, ht'⟩ := List.mem_flatMap.mp ht
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht'; simp
  let T : BPPNP1DT (2 * k) :=
    ⟨2, fun s => match s 0, s 1 with
      | false, false => .leaf ⟨dnfGe2 usAIdx, (!·)⟩
      | false, true  => .leaf ⟨dnfGe1 usAIdx, id⟩
      | true,  false => .leaf ⟨dnfGe2 usBIdx, id⟩
      | true,  true  => .leaf ⟨dnfGe1 usBIdx, (!·)⟩⟩
  have hTsolves : T.Solves (3 / 4) (usSepFn k) := by
    intro z b hfz
    have h4 : ∀ (s00 s01 s10 s11 : Bool),
        let f : (Fin 2 → Bool) → Bool := fun s =>
          match s 0, s 1 with
          | false, false => s00
          | false, true  => s01
          | true,  false => s10
          | true,  true  => s11
        (univ.filter fun s : Fin 2 → Bool => f s = true).card =
          (if s00 then 1 else 0) + (if s01 then 1 else 0) +
          (if s10 then 1 else 0) + (if s11 then 1 else 0) := by
      intro s00 s01 s10 s11
      cases s00 <;> cases s01 <;> cases s10 <;> cases s11 <;> decide
    have hev : ∀ s : Fin 2 → Bool, T.evalBranch s z =
        match s 0, s 1 with
        | false, false => !(DNF.eval (dnfGe2 usAIdx) z)
        | false, true  => DNF.eval (dnfGe1 usAIdx) z
        | true,  false => DNF.eval (dnfGe2 usBIdx) z
        | true,  true  => !(DNF.eval (dnfGe1 usBIdx) z) := fun s => by
      simp only [BPPNP1DT.evalBranch_eq, T]
      cases s 0 <;> cases s 1 <;> rfl
    have hge1A : DNF.eval (dnfGe1 usAIdx) z = decide (1 ≤ usWtA z) := by
      cases h : DNF.eval (dnfGe1 usAIdx) z
      · have hnot : ¬ (1 ≤ usWtA z) := fun h1 => by
          have := (hge1_eval usAIdx z).mpr h1; rw [h] at this; cases this
        simp [hnot]
      · exact (decide_eq_true ((hge1_eval usAIdx z).mp h)).symm
    have hge2A : DNF.eval (dnfGe2 usAIdx) z = decide (2 ≤ usWtA z) := by
      cases h : DNF.eval (dnfGe2 usAIdx) z
      · have hnot : ¬ (2 ≤ usWtA z) := fun h2 => by
          have := (hge2_eval usAIdx z).mpr h2; rw [h] at this; cases this
        simp [hnot]
      · exact (decide_eq_true ((hge2_eval usAIdx z).mp h)).symm
    have hge1B : DNF.eval (dnfGe1 usBIdx) z = decide (1 ≤ usWtB z) := by
      cases h : DNF.eval (dnfGe1 usBIdx) z
      · have hnot : ¬ (1 ≤ usWtB z) := fun h1 => by
          have := (hge1_eval usBIdx z).mpr h1; rw [h] at this; cases this
        simp [hnot]
      · exact (decide_eq_true ((hge1_eval usBIdx z).mp h)).symm
    have hge2B : DNF.eval (dnfGe2 usBIdx) z = decide (2 ≤ usWtB z) := by
      cases h : DNF.eval (dnfGe2 usBIdx) z
      · have hnot : ¬ (2 ≤ usWtB z) := fun h2 => by
          have := (hge2_eval usBIdx z).mpr h2; rw [h] at this; cases this
        simp [hnot]
      · exact (decide_eq_true ((hge2_eval usBIdx z).mp h)).symm
    have hcnt3 : 3 ≤ (univ.filter fun s : Fin 2 → Bool => T.evalBranch s z = b).card := by
      simp only [usSepFn] at hfz
      split_ifs at hfz with h1 h0
      · injection hfz with hb; subst hb
        obtain ⟨ha1, hb02⟩ := h1
        have hfilt : (univ.filter fun s : Fin 2 → Bool => T.evalBranch s z = true) =
            univ.filter fun s : Fin 2 → Bool =>
              (match s 0, s 1 with
               | false, false => !(decide (2 ≤ usWtA z))
               | false, true  => decide (1 ≤ usWtA z)
               | true,  false => decide (2 ≤ usWtB z)
               | true,  true  => !(decide (1 ≤ usWtB z))) = true := by
          ext s; simp only [mem_filter, mem_univ, true_and, hev, hge1A, hge2A, hge1B, hge2B]
        rw [hfilt, h4]
        rcases hb02 with hb0 | hb2 <;> [simp [ha1, hb0]; simp [ha1, hb2]]
      · injection hfz with hb; subst hb
        obtain ⟨hb1, ha02⟩ := h0
        have hfilt : (univ.filter fun s : Fin 2 → Bool => T.evalBranch s z = false) =
            univ.filter fun s : Fin 2 → Bool =>
              (match s 0, s 1 with
               | false, false => decide (2 ≤ usWtA z)
               | false, true  => !(decide (1 ≤ usWtA z))
               | true,  false => !(decide (2 ≤ usWtB z))
               | true,  true  => decide (1 ≤ usWtB z)) = true := by
          ext s; simp only [mem_filter, mem_univ, true_and, hev, hge1A, hge2A, hge1B, hge2B]
          cases s 0 <;> cases s 1 <;> simp
        rw [hfilt, h4]
        rcases ha02 with ha0 | ha2 <;> [simp [hb1, ha0]; simp [hb1, ha2]]
    have hR : (3 : ℝ) ≤ ((univ.filter fun s : Fin 2 → Bool => T.evalBranch s z = b).card : ℝ) := by
      exact_mod_cast hcnt3
    have h4pow : (3 / 4 : ℝ) * (2 : ℝ) ^ T.r = 3 := by dsimp [T]; norm_num
    linarith
  refine (bppNP1DT_le_cost hTsolves).trans ?_
  have hcost : T.cost ≤ 2 := by
    rw [BPPNP1DT.cost_eq]
    have hd : (univ.sup fun s : Fin T.r → Bool => (T.trees s).depth) ≤ 0 := by
      refine Finset.sup_le fun s _ => ?_
      dsimp only [T]; cases s 0 <;> cases s 1 <;> rfl
    have hw : (univ.sup fun s : Fin T.r → Bool =>
        treeLeafMax (fun lf => DNF.width lf.dnf) (T.trees s)) ≤ 2 := by
      refine Finset.sup_le fun s _ => ?_
      dsimp only [T]
      cases s 0 <;> cases s 1
      · exact hge2_width usAIdx
      · exact (hge1_width usAIdx).trans (by omega)
      · exact hge2_width usBIdx
      · exact (hge1_width usBIdx).trans (by omega)
    exact (Nat.add_le_add hd hw).trans (by norm_num)
  exact_mod_cast hcost

/-- Section 5.2 query lower bound: `CautiousBPP^{NP[1]dt}(usSepFn k) ≥ (k - 1) / 64` for `k ≥ 2`
(combining amplification for `CautiousBPP^{NP[1]dt}` with Lemma 14). -/
public theorem cautiousBPPNP1DT_usSepFn_ge {k : ℕ} (hk : 2 ≤ k) :
    (((k - 1) / 64 : ℕ) : ℕ∞) ≤ cautiousBPPNP1DT (usSepFn k) := by
  rw [cautiousBPPNP1DT_eq, cautiousBPPNP1DTWith_eq]
  refine le_iInf fun ⟨T, hT⟩ => ?_
  have h34 : (3 / 4 : ℝ) = 1 / 2 + 1 / 4 := by norm_num
  rw [h34] at hT
  obtain ⟨T', _, hd', hw', hT'⟩ :=
    cautiousBPPNP1DT_amplify (ε := 1 / 4) (by norm_num) (by norm_num) T hT 8 (by norm_num)
  let toBPPLeaf : CautiousLeafDT (2 * k) → BPPNP1DTLeaf (2 * k)
    | .direct b => ⟨[], fun _ => b⟩
    | .query D flip => ⟨D, fun a => xor a flip⟩
  let B : BPPNP1DT (2 * k) := ⟨T'.r, fun s => (T'.trees s).map toBPPLeaf⟩
  have hBsolves : B.Solves (3 / 4 + 1 / 8) (usSepFn k) := by
    intro z b hfz
    have hprob : (3 / 4 + 1 / 8 : ℝ) ≤ 1 - (1 - 4 * (1 / 4 : ℝ) ^ 2) ^ 8 := by norm_num
    have heval : ∀ s, B.evalBranch s z = T'.evalBranch s z := fun s => by
      simp only [B, BPPNP1DT.evalBranch_eq, CautiousBPPNP1DT.evalBranch_eq]
      rw [DecisionTree.eval_map]
      cases (T'.trees s).eval z <;> rfl
    have h1 := (hT' z b hfz).2
    have h2 : (3 / 4 + 1 / 8 : ℝ) * (2 : ℝ) ^ T'.r ≤
        (1 - (1 - 4 * (1 / 4 : ℝ) ^ 2) ^ 8) * (2 : ℝ) ^ T'.r :=
      mul_le_mul_of_nonneg_right hprob (by positivity)
    simpa [B, heval] using h2.trans h1
  have hlow := lemma14_bppNP1_lower_bound hk (ε := 1 / 8) (by norm_num) B hBsolves
  have hBcost : B.cost ≤ 16 * T.cost := by
    rw [BPPNP1DT.cost_eq, CautiousBPPNP1DT.cost_eq]
    have hBd : (univ.sup fun s => (B.trees s).depth) ≤ 16 * T.maxDepth := by
      refine (Finset.sup_le fun s _ => ?_).trans hd'
      have hdm : ((T'.trees s).map toBPPLeaf).depth = (T'.trees s).depth := by
        induction T'.trees s with
        | leaf _ => rfl
        | node _ _ _ ih₀ ih₁ => simp [DecisionTree.map, DecisionTree.depth, ih₀, ih₁]
      rw [show (B.trees s).depth = (T'.trees s).depth from hdm]
      exact Finset.le_sup (f := fun s' => (T'.trees s').depth) (mem_univ s)
    have hBw : (univ.sup fun s => treeLeafMax (fun lf => DNF.width lf.dnf) (B.trees s)) ≤
        T.maxWidth := by
      refine (Finset.sup_le fun s _ => ?_).trans hw'
      have hwm : treeLeafMax (fun lf => DNF.width lf.dnf) ((T'.trees s).map toBPPLeaf) =
          treeLeafMax CautiousLeafDT.width (T'.trees s) := by
        induction T'.trees s with
        | leaf lf => cases lf <;> rfl
        | node _ _ _ ih₀ ih₁ => simp [DecisionTree.map, treeLeafMax_node, ih₀,
          ih₁]
      rw [show treeLeafMax (fun lf => DNF.width lf.dnf) (B.trees s) =
        treeLeafMax CautiousLeafDT.width (T'.trees s) from hwm]
      exact Finset.le_sup (f := fun s' => treeLeafMax CautiousLeafDT.width (T'.trees s'))
        (mem_univ s)
    omega
  have hnat : (k - 1) / 64 ≤ T.cost := by
    have hBcostR : (B.cost : ℝ) ≤ 16 * (T.cost : ℝ) := by exact_mod_cast hBcost
    have hR : ((k - 1 : ℕ) : ℝ) ≤ 64 * (T.cost : ℝ) := by linarith
    have hN : k - 1 ≤ 64 * T.cost := by exact_mod_cast hR
    omega
  exact_mod_cast hnat

end USSeparation

end Papers.lipics_stacs_2019_59
