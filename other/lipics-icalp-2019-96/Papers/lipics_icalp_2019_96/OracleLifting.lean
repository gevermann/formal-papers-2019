module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "Amplification with One NP
   Oracle Query", lipics-icalp-2019-96, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.96.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2019_96.Defs
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.DecisionTree.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Encodable.Basic

/-!
# Oracle Lifting from DNF-Oracle Decision Trees

This module formalizes the standard lifting from bounded-query DNF-oracle decision-tree lower
bounds to relativized complexity-class separations (`BPP_{>ε}^{NP||[q], A}`,
`RP_{>ε}^{NP||[q], A}`, `ZPP_{>ε}^{NP||[q], A}`), used for Theorems 1(iii), 1(iv), 2(iii), and 3
of Watson (ICALP 2019).

## Main definitions

* `Papers.«lipics-icalp-2019-96».natToBits`, `Papers.«lipics-icalp-2019-96».lsbToNat`:
  LSB-first bijection between `Fin (2 ^ ℓ)` and length-`ℓ` bit strings.
* `Papers.«lipics-icalp-2019-96».sliceOfOracle`, `Papers.«lipics-icalp-2019-96».unarySliceLang`:
  restricting an oracle `A : Set (List Bool)` to length-`ℓ` slices and defining the unary language
  associated to a family `F : (N : ℕ) → PartialBoolFn (Fin N)`.

## Main results

* `Papers.«lipics-icalp-2019-96».exists_oracle_not_mem_BPPNPAbove`:
  diagonalization producing an oracle `A` whose slices all lie in `(F (2 ^ ℓ)).dom` and whose
  unary slice language is outside `BPPNPAboveWithOracle A q ε`.
* `Papers.«lipics-icalp-2019-96».exists_oracle_not_mem_RPNPAbove`:
  one-sided error analogue outside `RPNPAboveWithOracle A q ε`.
* `Papers.«lipics-icalp-2019-96».exists_oracle_not_mem_ZPPNPAbove`:
  zero-sided error analogue outside `ZPPNPAboveWithOracle A q ε`.
-/

namespace Papers.lipics_icalp_2019_96

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

public section

/-- LSB-first `ℓ`-bit binary representation of a natural number `n`. -/
@[expose]
def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | ℓ + 1, n => (n % 2 == 1) :: natToBits ℓ (n / 2)

/-- `natToBits 0 n = []`. -/
@[simp]
theorem natToBits_zero (n : ℕ) : natToBits 0 n = [] := rfl

/-- Step equation for `natToBits (ℓ + 1) n`. -/
theorem natToBits_succ (ℓ n : ℕ) :
    natToBits (ℓ + 1) n = (n % 2 == 1) :: natToBits ℓ (n / 2) := rfl

/-- LSB-first natural number decoded from a bit string. -/
@[expose]
def lsbToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * lsbToNat bs

/-- `lsbToNat [] = 0`. -/
@[simp]
theorem lsbToNat_nil : lsbToNat [] = 0 := rfl

/-- Step equation for `lsbToNat (b :: bs)`. -/
theorem lsbToNat_cons (b : Bool) (bs : List Bool) :
    lsbToNat (b :: bs) = (if b then 1 else 0) + 2 * lsbToNat bs := rfl

/-- `natToBits ℓ n` has length `ℓ`. -/
@[simp]
theorem length_natToBits (ℓ n : ℕ) : (natToBits ℓ n).length = ℓ := by
  induction ℓ generalizing n with
  | zero => rfl
  | succ ℓ ih => simp [natToBits, ih]

/-- `lsbToNat bs` is strictly less than `2 ^ bs.length`. -/
theorem lsbToNat_lt (bs : List Bool) : lsbToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [lsbToNat]
  | cons b bs ih =>
    simp only [lsbToNat, List.length_cons, pow_succ']
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- `lsbToNat` is a left inverse to `natToBits ℓ` on numbers `< 2 ^ ℓ`. -/
theorem lsbToNat_natToBits {ℓ n : ℕ} (hn : n < 2 ^ ℓ) : lsbToNat (natToBits ℓ n) = n := by
  induction ℓ generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hn
    subst hn
    rfl
  | succ ℓ ih =>
    simp only [natToBits, lsbToNat]
    have hdiv : n / 2 < 2 ^ ℓ := by rw [pow_succ'] at hn; omega
    rw [ih hdiv]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

/-- `natToBits bs.length` is a left inverse to `lsbToNat`. -/
theorem natToBits_lsbToNat (bs : List Bool) : natToBits bs.length (lsbToNat bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, lsbToNat, natToBits]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      have h1 : (2 * lsbToNat bs % 2 == 1) = false := by
        rw [Nat.mul_mod_right]; rfl
      have h2 : 2 * lsbToNat bs / 2 = lsbToNat bs := Nat.mul_div_right _ (by decide)
      rw [h1, h2, ih]
    · simp only [↓reduceIte]
      have h1 : ((1 + 2 * lsbToNat bs) % 2 == 1) = true := by
        have : (1 + 2 * lsbToNat bs) % 2 = 1 := by omega
        simp [this]
      have h2 : (1 + 2 * lsbToNat bs) / 2 = lsbToNat bs := by omega
      rw [h1, h2, ih]

/-- Restrict an oracle language `A : Set (List Bool)` to its length-`ℓ` slice on `Fin (2 ^ ℓ)`. -/
noncomputable def sliceOfOracle (A : Set (List Bool)) (ℓ : ℕ) : Fin (2 ^ ℓ) → Bool :=
  fun j => @decide (natToBits ℓ j.val ∈ A) (Classical.propDecidable _)

/-- Evaluate `sliceOfOracle A ℓ` at `j` equals `true` iff `natToBits ℓ j.val ∈ A`. -/
theorem sliceOfOracle_eq_true_iff (A : Set (List Bool)) (ℓ : ℕ) (j : Fin (2 ^ ℓ)) :
    sliceOfOracle A ℓ j = true ↔ natToBits ℓ j.val ∈ A := by
  classical
  simp [sliceOfOracle]

/-- Replace the length-`ℓ` slice of oracle `A` with `α : Fin (2 ^ ℓ) → Bool`. -/
def updateSlice (A : Set (List Bool)) (ℓ : ℕ) (α : Fin (2 ^ ℓ) → Bool) : Set (List Bool) :=
  {w | if h : w.length = ℓ then α ⟨lsbToNat w, h ▸ lsbToNat_lt w⟩ = true else w ∈ A}

/-- Membership in `updateSlice` at length `ℓ`. -/
theorem mem_updateSlice_of_length_eq {A : Set (List Bool)} {ℓ : ℕ} {α : Fin (2 ^ ℓ) → Bool}
    {w : List Bool} (hw : w.length = ℓ) :
    w ∈ updateSlice A ℓ α ↔ α ⟨lsbToNat w, hw ▸ lsbToNat_lt w⟩ = true := by
  simp [updateSlice, hw]

/-- Membership in `updateSlice` at lengths different from `ℓ`. -/
theorem mem_updateSlice_of_length_ne {A : Set (List Bool)} {ℓ : ℕ} {α : Fin (2 ^ ℓ) → Bool}
    {w : List Bool} (hw : w.length ≠ ℓ) :
    w ∈ updateSlice A ℓ α ↔ w ∈ A := by
  simp [updateSlice, hw]

/-- `sliceOfOracle` of `updateSlice A ℓ α` at `ℓ` is `α`. -/
theorem sliceOfOracle_updateSlice_self (A : Set (List Bool)) (ℓ : ℕ) (α : Fin (2 ^ ℓ) → Bool) :
    sliceOfOracle (updateSlice A ℓ α) ℓ = α := by
  funext j
  rw [Bool.eq_iff_iff, sliceOfOracle_eq_true_iff,
    mem_updateSlice_of_length_eq (length_natToBits ..)]
  have hidx : (⟨lsbToNat (natToBits ℓ j.val),
      by rw [lsbToNat_natToBits j.isLt]; exact j.isLt⟩ : Fin (2 ^ ℓ)) = j :=
    Fin.ext (lsbToNat_natToBits j.isLt)
  rw [hidx]

/-- `sliceOfOracle` of `updateSlice A ℓ α` at `ℓ' ≠ ℓ` equals `sliceOfOracle A ℓ'`. -/
theorem sliceOfOracle_updateSlice_ne (A : Set (List Bool)) {ℓ ℓ' : ℕ} (h : ℓ' ≠ ℓ)
    (α : Fin (2 ^ ℓ) → Bool) :
    sliceOfOracle (updateSlice A ℓ α) ℓ' = sliceOfOracle A ℓ' := by
  funext j
  rw [Bool.eq_iff_iff, sliceOfOracle_eq_true_iff, sliceOfOracle_eq_true_iff,
    mem_updateSlice_of_length_ne (by rw [length_natToBits]; exact h)]

/-- The unary language determined by applying `F (2 ^ ℓ)` to the length-`ℓ` slice of oracle `A`. -/
def unarySliceLang (A : Set (List Bool)) (F : (N : ℕ) → PartialBoolFn (Fin N)) : Set (List Bool) :=
  {x | x = List.replicate x.length true ∧
    (F (2 ^ x.length)).val (sliceOfOracle A x.length) = true}

/-- Membership characterization for `unarySliceLang` on general inputs. -/
theorem mem_unarySliceLang_iff (A : Set (List Bool))
    (F : (N : ℕ) → PartialBoolFn (Fin N)) (x : List Bool) :
    x ∈ unarySliceLang A F ↔
      x = List.replicate x.length true ∧
        (F (2 ^ x.length)).val (sliceOfOracle A x.length) = true := Iff.rfl

/-- Membership characterization for `unarySliceLang` on unary strings `1^ℓ`. -/
theorem replicate_mem_unarySliceLang_iff (A : Set (List Bool))
    (F : (N : ℕ) → PartialBoolFn (Fin N)) (ℓ : ℕ) :
    List.replicate ℓ true ∈ unarySliceLang A F ↔
      (F (2 ^ ℓ)).val (sliceOfOracle A ℓ) = true := by
  change (List.replicate ℓ true = List.replicate (List.replicate ℓ true).length true ∧
    (F (2 ^ (List.replicate ℓ true).length)).val
      (sliceOfOracle A (List.replicate ℓ true).length) = true) ↔ _
  generalize hlen : (List.replicate ℓ true).length = n
  rw [List.length_replicate] at hlen
  subst hlen
  simp

end

section Helpers

private theorem finite_signType : Finite SignType := by
  refine Finite.of_injective (fun s : SignType => match s with
    | .neg => (0 : Fin 3)
    | .zero => 1
    | .pos => 2) ?_
  intro a b h
  cases a <;> cases b <;> simp at h ⊢

private theorem finite_turingAction (k m : ℕ) : Finite (Turing.Action k Bool (Fin m)) := by
  have _ : Finite SignType := finite_signType
  refine Finite.of_injective
    (fun a : Turing.Action k Bool (Fin m) =>
      (a.inputTape, a.workTapes, a.output, a.state)) ?_
  intro a b h
  cases a; cases b
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rfl

private theorem finite_mtmAction (k m : ℕ) :
    Finite (Turing.MultiTapeMachine.Action k Bool (Fin m) Unit) := by
  have _ : Finite SignType := finite_signType
  have _ : Finite (Turing.Action k Bool (Fin m)) := finite_turingAction k m
  refine Finite.of_injective
    (fun a : Turing.MultiTapeMachine.Action k Bool (Fin m) Unit =>
      match a with
      | .step act sym mov => Sum.inl (act, sym, mov)
      | .query o st => Sum.inr (o, st)) ?_
  intro a b h
  cases a <;> cases b <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · rcases h with ⟨_, rfl⟩; rfl

private theorem finite_fun {α β : Type*} [Finite α] [Finite β] : Finite (α → β) := by
  classical
  exact @Finite.of_fintype _ (@Pi.instFintype _ _ (Classical.decEq _)
    (Fintype.ofFinite α) (fun _ => Fintype.ofFinite β))

private theorem finite_multiTapePTM (k m : ℕ) :
    Finite (Turing.MultiTapePTM k Bool (Fin m) Unit) := by
  have _ : Finite (Turing.MultiTapeMachine.Action k Bool (Fin m) Unit) := finite_mtmAction k m
  have _ : Finite (Bool → Turing.MultiTapeMachine.Action k Bool (Fin m) Unit) := finite_fun
  have _ : Finite ((Unit → Option Bool) → Bool →
      Turing.MultiTapeMachine.Action k Bool (Fin m) Unit) := finite_fun
  have _ : Finite ((Fin k → Option Bool) → (Unit → Option Bool) → Bool →
      Turing.MultiTapeMachine.Action k Bool (Fin m) Unit) := finite_fun
  have _ : Finite (Option Bool → (Fin k → Option Bool) → (Unit → Option Bool) → Bool →
      Turing.MultiTapeMachine.Action k Bool (Fin m) Unit) := finite_fun
  have _ : Finite (Fin m → Option Bool → (Fin k → Option Bool) → (Unit → Option Bool) → Bool →
      Turing.MultiTapeMachine.Action k Bool (Fin m) Unit) := finite_fun
  refine Finite.of_injective
    (fun M : Turing.MultiTapePTM k Bool (Fin m) Unit =>
      (M.initial, fun st i w a (b : Bool) => (M.tr st i w a b).run)) ?_
  intro a b h
  cases a; cases b
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, htr⟩
  congr 1

/-- Compile a bounded deterministic (`coin := pure false`) run of a `MultiTapePTM` into a
`DecisionTree (List Bool) (List Bool)` specialized to language oracles. -/
private def ptmRunFromToTree {k : ℕ} {State : Type} {input : List Bool}
    (machine : Turing.MultiTapePTM k Bool State Unit) :
    ℕ → Turing.MultiTapeMachine.Config k Bool State Unit input →
      DecisionTree (List Bool) (List Bool)
  | 0, cfg => .leaf cfg.tapes.output
  | fuel + 1, cfg =>
    match cfg.tapes.state with
    | none => .leaf cfg.tapes.output
    | some state =>
      match machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols false with
      | .step action symbol move =>
        ptmRunFromToTree machine fuel (cfg.step action symbol move)
      | .query oracle next =>
        .node (cfg.channels oracle).queryBuffer
          (ptmRunFromToTree machine fuel (cfg.receive oracle next [false]))
          (ptmRunFromToTree machine fuel (cfg.receive oracle next [true]))

/-- Compile a bounded run starting from `initialConfig input` into a decision tree. -/
private def ptmRunToTree {k : ℕ} {State : Type}
    (machine : Turing.MultiTapePTM k Bool State Unit) (fuel : ℕ) (input : List Bool) :
    DecisionTree (List Bool) (List Bool) :=
  ptmRunFromToTree machine fuel (machine.initialConfig input)

private theorem depth_ptmRunFromToTree_le {k : ℕ} {State : Type} {input : List Bool}
    (machine : Turing.MultiTapePTM k Bool State Unit) (fuel : ℕ)
    (cfg : Turing.MultiTapeMachine.Config k Bool State Unit input) :
    (ptmRunFromToTree machine fuel cfg).depth ≤ fuel := by
  induction fuel generalizing cfg with
  | zero => exact le_rfl
  | succ fuel ih =>
    simp only [ptmRunFromToTree]
    cases hs : cfg.tapes.state with
    | none => simp
    | some state =>
      simp only
      cases htr : machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols false with
      | step action symbol move =>
        simp only
        exact (ih _).trans (Nat.le_succ _)
      | query oracle next =>
        simp only [DecisionTree.depth_node]
        exact Nat.succ_le_succ (max_le (ih _) (ih _))

private theorem depth_ptmRunToTree_le {k : ℕ} {State : Type}
    (machine : Turing.MultiTapePTM k Bool State Unit) (fuel : ℕ) (input : List Bool) :
    (ptmRunToTree machine fuel input).depth ≤ fuel :=
  depth_ptmRunFromToTree_le machine fuel (machine.initialConfig input)

/-- Every leaf output word of `ptmRunFromToTree` has length at most
`cfg.tapes.output.length + fuel`. -/
private def treeAllLeaves {ι β : Type*} (P : β → Prop) : DecisionTree ι β → Prop
  | .leaf b => P b
  | .node _ t₀ t₁ => treeAllLeaves P t₀ ∧ treeAllLeaves P t₁

private theorem treeAllLeaves_eval {ι β : Type*} {P : β → Prop} {t : DecisionTree ι β}
    (ht : treeAllLeaves P t) (x : ι → Bool) : P (t.eval x) := by
  induction t with
  | leaf b => exact ht
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.eval_node]
    cases x i
    · exact ih₀ ht.1
    · exact ih₁ ht.2

private theorem ptmRunFromToTree_leaf_length_le {k : ℕ} {State : Type} {input : List Bool}
    (machine : Turing.MultiTapePTM k Bool State Unit) (fuel : ℕ)
    (cfg : Turing.MultiTapeMachine.Config k Bool State Unit input) :
    treeAllLeaves (fun out => out.length ≤ cfg.tapes.output.length + fuel)
      (ptmRunFromToTree machine fuel cfg) := by
  induction fuel generalizing cfg with
  | zero => simp [ptmRunFromToTree, treeAllLeaves]
  | succ fuel ih =>
    simp only [ptmRunFromToTree]
    cases hs : cfg.tapes.state with
    | none => simp [treeAllLeaves]
    | some state =>
      simp only
      cases htr : machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols false with
      | step action symbol move =>
        simp only
        have hstep := ih (cfg.step action symbol move)
        have hlen : (cfg.step action symbol move).tapes.output.length ≤
            cfg.tapes.output.length + 1 := by
          simp only [Turing.MultiTapeMachine.Config.step, Turing.Action.apply_output,
            List.length_append]
          cases action.output <;> simp
        have hmono : ∀ t : DecisionTree (List Bool) (List Bool),
            treeAllLeaves (fun out => out.length ≤
              (cfg.step action symbol move).tapes.output.length + fuel) t →
            treeAllLeaves (fun out => out.length ≤ cfg.tapes.output.length + (fuel + 1)) t := by
          intro t ht
          induction t with
          | leaf b => dsimp only [treeAllLeaves] at ht ⊢; omega
          | node _ t₀ t₁ i₀ i₁ => exact ⟨i₀ ht.1, i₁ ht.2⟩
        exact hmono _ hstep
      | query oracle next =>
        simp only [treeAllLeaves]
        constructor
        · have h0 := ih (cfg.receive oracle next [false])
          have hmono : ∀ t : DecisionTree (List Bool) (List Bool),
              treeAllLeaves (fun out => out.length ≤
                (cfg.receive oracle next [false]).tapes.output.length + fuel) t →
              treeAllLeaves (fun out => out.length ≤ cfg.tapes.output.length + (fuel + 1)) t := by
            intro t ht
            induction t with
            | leaf b =>
              simp only [treeAllLeaves, Turing.MultiTapeMachine.Config.receive] at ht ⊢; omega
            | node _ t₀ t₁ i₀ i₁ => exact ⟨i₀ ht.1, i₁ ht.2⟩
          exact hmono _ h0
        · have h1 := ih (cfg.receive oracle next [true])
          have hmono : ∀ t : DecisionTree (List Bool) (List Bool),
              treeAllLeaves (fun out => out.length ≤
                (cfg.receive oracle next [true]).tapes.output.length + fuel) t →
              treeAllLeaves (fun out => out.length ≤ cfg.tapes.output.length + (fuel + 1)) t := by
            intro t ht
            induction t with
            | leaf b =>
              simp only [treeAllLeaves, Turing.MultiTapeMachine.Config.receive] at ht ⊢; omega
            | node _ t₀ t₁ i₀ i₁ => exact ⟨i₀ ht.1, i₁ ht.2⟩
          exact hmono _ h1

private theorem ptmRunToTree_leaf_length_le {k : ℕ} {State : Type}
    (machine : Turing.MultiTapePTM k Bool State Unit) (fuel : ℕ) (input : List Bool) :
    treeAllLeaves (fun out => out.length ≤ fuel) (ptmRunToTree machine fuel input) := by
  simpa [ptmRunToTree, Turing.MultiTapeMachine.initialConfig] using
    ptmRunFromToTree_leaf_length_le machine fuel (machine.initialConfig input)

private theorem eval_ptmRunFromToTree {k : ℕ} {State : Type} {input : List Bool}
    (machine : Turing.MultiTapePTM k Bool State Unit) (fuel : ℕ)
    (cfg : Turing.MultiTapeMachine.Config k Bool State Unit input) (A : Set (List Bool)) :
    (ptmRunFromToTree machine fuel cfg).eval
        (fun w => @decide (w ∈ A) (Classical.propDecidable _)) =
      OracleComp.interpret (m := Id) (languageOracle A)
        (machine.runFrom (pure false) (fun op word => OracleComp.query (op, word)) fuel cfg) := by
  classical
  induction fuel generalizing cfg with
  | zero =>
    rw [Turing.MultiTapePTM.runFrom_zero, OracleComp.interpret_pure]; rfl
  | succ fuel ih =>
    rw [Turing.MultiTapePTM.runFrom_succ]
    simp only [ptmRunFromToTree]
    cases hs : cfg.tapes.state with
    | none =>
      simp only [OracleComp.interpret_pure]; rfl
    | some state =>
      simp only [pure_bind]
      cases htr : machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols false with
      | step action symbol move =>
        exact ih _
      | query oracle next =>
        simp only [DecisionTree.eval_node, OracleComp.interpret_bind, OracleComp.interpret_query,
          languageOracle_apply]
        by_cases hmem : (cfg.channels oracle).queryBuffer ∈ A
        · simp only [hmem, decide_true]
          exact ih (cfg.receive oracle next [true])
        · simp only [hmem, decide_false]
          exact ih (cfg.receive oracle next [false])

private theorem eval_ptmRunToTree {k : ℕ} {State : Type}
    (machine : Turing.MultiTapePTM k Bool State Unit) (fuel : ℕ) (input : List Bool)
    (A : Set (List Bool)) :
    (ptmRunToTree machine fuel input).eval (fun w => @decide (w ∈ A) (Classical.propDecidable _)) =
      OracleComp.interpret (m := Id) (languageOracle A)
        (machine.run (pure false) (fun op word => OracleComp.query (op, word)) fuel input) :=
  eval_ptmRunFromToTree machine fuel (machine.initialConfig input) A

/-- Maximum length of any oracle query appearing in a `DecisionTree (List Bool) β`. -/
private def treeMaxQueryLen {β : Type*} : DecisionTree (List Bool) β → ℕ
  | .leaf _ => 0
  | .node w t₀ t₁ => max w.length (max (treeMaxQueryLen t₀) (treeMaxQueryLen t₁))

private theorem eval_tree_congr_of_maxQueryLen {β : Type*} {A B : Set (List Bool)}
    (t : DecisionTree (List Bool) β)
    (h : ∀ w, w.length ≤ treeMaxQueryLen t → (w ∈ A ↔ w ∈ B)) :
    t.eval (fun w => @decide (w ∈ A) (Classical.propDecidable _)) =
      t.eval (fun w => @decide (w ∈ B) (Classical.propDecidable _)) := by
  induction t with
  | leaf b => rfl
  | node w t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.eval_node]
    have hw : w ∈ A ↔ w ∈ B := h w (le_max_left _ _)
    have hdec : @decide (w ∈ A) (Classical.propDecidable _) =
        @decide (w ∈ B) (Classical.propDecidable _) := decide_eq_decide.mpr hw
    rw [hdec]
    cases @decide (w ∈ B) (Classical.propDecidable _)
    · exact ih₀ fun u hu => h u (hu.trans ((le_max_left _ _).trans (le_max_right _ _)))
    · exact ih₁ fun u hu => h u (hu.trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- Restrict a `DecisionTree (List Bool) β` to slice `ℓ` against background oracle `A`. -/
private noncomputable def restrictTreeToSlice {β : Type*} (A : Set (List Bool)) (ℓ : ℕ) :
    DecisionTree (List Bool) β → DecisionTree (Fin (2 ^ ℓ)) β
  | .leaf b => .leaf b
  | .node w t₀ t₁ =>
    if h : w.length = ℓ then
      .node ⟨lsbToNat w, h ▸ lsbToNat_lt w⟩
        (restrictTreeToSlice A ℓ t₀) (restrictTreeToSlice A ℓ t₁)
    else
      if @decide (w ∈ A) (Classical.propDecidable _) then
        restrictTreeToSlice A ℓ t₁
      else
        restrictTreeToSlice A ℓ t₀

private theorem depth_restrictTreeToSlice_le {β : Type*} (A : Set (List Bool)) (ℓ : ℕ)
    (t : DecisionTree (List Bool) β) :
    (restrictTreeToSlice A ℓ t).depth ≤ t.depth := by
  induction t with
  | leaf b => exact le_rfl
  | node w t₀ t₁ ih₀ ih₁ =>
    simp only [restrictTreeToSlice, DecisionTree.depth_node]
    split_ifs
    · simp only [DecisionTree.depth_node]
      exact Nat.succ_le_succ (max_le_max ih₀ ih₁)
    · exact ih₁.trans ((le_max_right _ _).trans (Nat.le_succ _))
    · exact ih₀.trans ((le_max_left _ _).trans (Nat.le_succ _))

private theorem treeAllLeaves_restrictTreeToSlice {β : Type*} {P : β → Prop}
    (A : Set (List Bool)) (ℓ : ℕ) {t : DecisionTree (List Bool) β} (ht : treeAllLeaves P t) :
    treeAllLeaves P (restrictTreeToSlice A ℓ t) := by
  induction t with
  | leaf b => exact ht
  | node w t₀ t₁ ih₀ ih₁ =>
    simp only [restrictTreeToSlice]
    split_ifs
    · exact ⟨ih₀ ht.1, ih₁ ht.2⟩
    · exact ih₁ ht.2
    · exact ih₀ ht.1

private theorem eval_restrictTreeToSlice {β : Type*} (A : Set (List Bool)) (ℓ : ℕ)
    (t : DecisionTree (List Bool) β) (α : Fin (2 ^ ℓ) → Bool) :
    (restrictTreeToSlice A ℓ t).eval α =
      t.eval (fun w => @decide (w ∈ updateSlice A ℓ α) (Classical.propDecidable _)) := by
  induction t with
  | leaf b => rfl
  | node w t₀ t₁ ih₀ ih₁ =>
    simp only [restrictTreeToSlice, DecisionTree.eval_node]
    by_cases hw : w.length = ℓ
    · simp only [hw, ↓reduceDIte, DecisionTree.eval_node]
      have hdec : @decide (w ∈ updateSlice A ℓ α) (Classical.propDecidable _) =
          α ⟨lsbToNat w, hw ▸ lsbToNat_lt w⟩ := by
        rw [Bool.eq_iff_iff, @decide_eq_true_eq _ (Classical.propDecidable _),
          mem_updateSlice_of_length_eq hw]
      rw [hdec]
      cases α ⟨lsbToNat w, hw ▸ lsbToNat_lt w⟩
      · exact ih₀
      · exact ih₁
    · simp only [hw, ↓reduceDIte]
      have hdec : @decide (w ∈ updateSlice A ℓ α) (Classical.propDecidable _) =
          @decide (w ∈ A) (Classical.propDecidable _) :=
        decide_eq_decide.mpr (mem_updateSlice_of_length_ne hw)
      rw [hdec]
      cases @decide (w ∈ A) (Classical.propDecidable _)
      · exact ih₀
      · exact ih₁

/-- Maximum of a function `f : β → ℕ` over all leaves of a `DecisionTree`. -/
private def treeLeafMax {ι β : Type*} (f : β → ℕ) : DecisionTree ι β → ℕ
  | .leaf b => f b
  | .node _ t₀ t₁ => max (treeLeafMax f t₀) (treeLeafMax f t₁)

private theorem le_treeLeafMax_eval {ι β : Type*} (f : β → ℕ) (t : DecisionTree ι β)
    (x : ι → Bool) : f (t.eval x) ≤ treeLeafMax f t := by
  induction t with
  | leaf b => exact le_rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.eval_node, treeLeafMax]
    cases x i
    · exact ih₀.trans (le_max_left _ _)
    · exact ih₁.trans (le_max_right _ _)

/-- Classical left-inverse decoder for an embedding `enc : γ ↪ List Bool` with fallback `dflt`. -/
private noncomputable def decodeOrDefault {γ : Type*} (enc : γ ↪ List Bool) (dflt : γ)
    (bs : List Bool) : γ :=
  @dite _ (∃ y, enc y = bs) (Classical.propDecidable _) (fun h => Classical.choose h)
    (fun _ => dflt)

private theorem decodeOrDefault_enc {γ : Type*} (enc : γ ↪ List Bool) (dflt : γ) (y : γ) :
    decodeOrDefault enc dflt (enc y) = y := by
  have h : ∃ y', enc y' = enc y := ⟨y, rfl⟩
  simp only [decodeOrDefault, h, ↓reduceDIte]
  exact enc.injective (Classical.choose_spec h)

private theorem query_length_le_encQueryPlan {q : ℕ} {β : Type} (encOut : β ↪ List Bool)
    (plan : QueryPlan q β) (i : Fin q) :
    (plan.1 i).length ≤ (encQueryPlan q encOut plan).length := by
  have h1 : (plan.1 i).length ≤ (encPi encBits plan.1).length := by
    simpa [encBits] using length_le_encPi encBits plan.1 i
  have h2 : (encPi encBits plan.1).length ≤ (encQueryPlan q encOut plan).length := by
    rw [length_encQueryPlan]; omega
  exact h1.trans h2

private theorem decoded_query_length_le {q : ℕ} {β : Type} (encOut : β ↪ List Bool) (dfltOut : β)
    (bs : List Bool) (i : Fin q) :
    ((decodeOrDefault (encQueryPlan q encOut) (fun _ => [], fun _ => dfltOut) bs).1 i).length ≤
      bs.length := by
  by_cases h : ∃ plan, encQueryPlan q encOut plan = bs
  · simp only [decodeOrDefault, h, ↓reduceDIte]
    exact (query_length_le_encQueryPlan encOut (Classical.choose h) i).trans_eq
      (congrArg List.length (Classical.choose_spec h))
  · simp only [decodeOrDefault, h, ↓reduceDIte, List.length_nil]
    exact Nat.zero_le _

/-- Compile an `NP^A` verifier PTM on a fixed query string `z` into a DNF over slice `ℓ`. -/
private noncomputable def verifierToDNF (A : Set (List Bool)) (ℓ : ℕ) (pV : Polynomial ℕ)
    {kV mV : ℕ} (machV : Turing.MultiTapePTM kV Bool (Fin mV) Unit) (cV dV : ℕ)
    (z : List Bool) : DNF (Fin (2 ^ ℓ)) :=
  let wlen := pV.eval z.length
  ((List.range (2 ^ wlen)).map fun idx =>
    let inp := encPair encBits encBits (z, natToBits wlen idx)
    let fuel := cV * (inp.length + 1) ^ dV
    let t := (ptmRunToTree machV fuel inp).map (fun out => out == encBool true)
    (restrictTreeToSlice A ℓ t).toDNF).flatten

private theorem dnfWidth_verifierToDNF_le (A : Set (List Bool)) (ℓ : ℕ) (pV : Polynomial ℕ)
    {kV mV : ℕ} (machV : Turing.MultiTapePTM kV Bool (Fin mV) Unit) (cV dV : ℕ)
    (z : List Bool) :
    dnfWidth (verifierToDNF A ℓ pV machV cV dV z) ≤
      cV * (2 * z.length + pV.eval z.length + 2) ^ dV := by
  rw [dnfWidth_le_iff]
  intro term hterm
  simp only [verifierToDNF, List.mem_flatten, List.mem_map, List.mem_range] at hterm
  obtain ⟨dnf, ⟨idx, _, rfl⟩, hmem⟩ := hterm
  let inp := encPair encBits encBits (z, natToBits (pV.eval z.length) idx)
  let fuel := cV * (inp.length + 1) ^ dV
  let t := (ptmRunToTree machV fuel inp).map (fun out => out == encBool true)
  have hlen : term.length ≤ (restrictTreeToSlice A ℓ t).depth :=
    DecisionTree.length_le_depth_of_mem_toDNF hmem
  have hd1 : (restrictTreeToSlice A ℓ t).depth ≤ t.depth := depth_restrictTreeToSlice_le A ℓ t
  have hd2 : t.depth = (ptmRunToTree machV fuel inp).depth := DecisionTree.depth_map _ _
  have hd3 : (ptmRunToTree machV fuel inp).depth ≤ fuel := depth_ptmRunToTree_le machV fuel inp
  have hinp : inp.length + 1 = 2 * z.length + pV.eval z.length + 2 := by
    simp only [inp, length_encPair, encBits, Function.Embedding.refl_apply, length_natToBits]
    omega
  have hfuel : fuel = cV * (2 * z.length + pV.eval z.length + 2) ^ dV := by rw [← hinp]
  exact hlen.trans (hd1.trans ((hd2 ▸ hd3).trans_eq hfuel))

/-- Maximum query length across all witnesses of a verifier run on query `z`. -/
private def verifierMaxQueryLen (pV : Polynomial ℕ)
    {kV mV : ℕ} (machV : Turing.MultiTapePTM kV Bool (Fin mV) Unit) (cV dV : ℕ)
    (z : List Bool) : ℕ :=
  let wlen := pV.eval z.length
  ((List.range (2 ^ wlen)).map fun idx =>
    let inp := encPair encBits encBits (z, natToBits wlen idx)
    let fuel := cV * (inp.length + 1) ^ dV
    treeMaxQueryLen (ptmRunToTree machV fuel inp)).foldr max 0

private theorem le_verifierMaxQueryLen (pV : Polynomial ℕ)
    {kV mV : ℕ} (machV : Turing.MultiTapePTM kV Bool (Fin mV) Unit) (cV dV : ℕ)
    (z : List Bool) {idx : ℕ} (hidx : idx < 2 ^ pV.eval z.length) :
    let inp := encPair encBits encBits (z, natToBits (pV.eval z.length) idx)
    treeMaxQueryLen (ptmRunToTree machV (cV * (inp.length + 1) ^ dV) inp) ≤
      verifierMaxQueryLen pV machV cV dV z := by
  have hle : ∀ (l : List ℕ) (a : ℕ), a ∈ l → a ≤ l.foldr max 0 := by
    intro l a ha
    induction l with
    | nil => cases ha
    | cons hd tl ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp ha with rfl | htl
      · exact le_max_left _ _
      · exact (ih htl).trans (le_max_right _ _)
  exact hle _ _ (List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩)

private theorem eval_verifierToDNF_eq_true_iff (A B : Set (List Bool)) (ℓ : ℕ)
    (pV : Polynomial ℕ) {kV mV : ℕ} (machV : Turing.MultiTapePTM kV Bool (Fin mV) Unit)
    (cV dV : ℕ) (z : List Bool) (α : Fin (2 ^ ℓ) → Bool)
    (hagree : ∀ w, w.length ≤ verifierMaxQueryLen pV machV cV dV z →
      (w ∈ updateSlice A ℓ α ↔ w ∈ B)) :
    (verifierToDNF A ℓ pV machV cV dV z).eval α = true ↔
      ∃ w : List Bool, w.length = pV.eval z.length ∧
        OracleComp.interpret (m := Id) (languageOracle B)
          (machV.run (pure false) (fun op word => OracleComp.query (op, word))
            (cV * ((encPair encBits encBits (z, w)).length + 1) ^ dV)
            (encPair encBits encBits (z, w))) = encBool true := by
  simp only [verifierToDNF, DNF.eval_eq_true_iff, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨term, ⟨dnf, ⟨idx, hidx, rfl⟩, hmem⟩, hterm⟩
    have hdnf : ((restrictTreeToSlice A ℓ ((ptmRunToTree machV _ _).map
        (fun out => out == encBool true))).toDNF).eval α = true :=
      (DNF.eval_eq_true_iff _ _).mpr ⟨term, hmem, hterm⟩
    rw [DecisionTree.eval_toDNF, eval_restrictTreeToSlice, DecisionTree.eval_map] at hdnf
    have hcongr := eval_tree_congr_of_maxQueryLen
      (ptmRunToTree machV _ (encPair encBits encBits (z, natToBits (pV.eval z.length) idx)))
      (fun u hu => hagree u (hu.trans (le_verifierMaxQueryLen pV machV cV dV z hidx)))
    rw [hcongr, eval_ptmRunToTree, beq_iff_eq] at hdnf
    exact ⟨natToBits (pV.eval z.length) idx, length_natToBits _ _, hdnf⟩
  · rintro ⟨w, hwlen, hrun⟩
    have hidx : lsbToNat w < 2 ^ pV.eval z.length := hwlen ▸ lsbToNat_lt w
    have hnat : natToBits (pV.eval z.length) (lsbToNat w) = w := hwlen ▸ natToBits_lsbToNat w
    let inp := encPair encBits encBits (z, natToBits (pV.eval z.length) (lsbToNat w))
    let fuel := cV * (inp.length + 1) ^ dV
    have hcongr := eval_tree_congr_of_maxQueryLen (ptmRunToTree machV fuel inp)
      (fun u hu => hagree u (hu.trans (le_verifierMaxQueryLen pV machV cV dV z hidx)))
    have hdnf : ((restrictTreeToSlice A ℓ ((ptmRunToTree machV fuel inp).map
        (fun out => out == encBool true))).toDNF).eval α = true := by
      rw [DecisionTree.eval_toDNF, eval_restrictTreeToSlice, DecisionTree.eval_map, hcongr,
        eval_ptmRunToTree, beq_iff_eq]
      simpa [inp, fuel, hnat] using hrun
    obtain ⟨term, hmem, hterm⟩ := (DNF.eval_eq_true_iff _ _).mp hdnf
    exact ⟨term, ⟨_, ⟨lsbToNat w, hidx, rfl⟩, hmem⟩, hterm⟩

/-- A countable specification of a candidate `(r, M, L', cAdv, nAdv)` tuple for `q` queries. -/
private structure StageSpec where
  r : Polynomial ℕ
  kM : ℕ
  mM : ℕ
  machM : Turing.MultiTapePTM kM Bool (Fin mM) Unit
  cM : ℕ
  dM : ℕ
  pV : Polynomial ℕ
  kV : ℕ
  mV : ℕ
  machV : Turing.MultiTapePTM kV Bool (Fin mV) Unit
  cV : ℕ
  dV : ℕ
  cAdv : ℕ
  nAdv : ℕ

private theorem countable_stageSpec : Countable StageSpec := by
  have hM : Countable (Σ km : ℕ × ℕ, Turing.MultiTapePTM km.1 Bool (Fin km.2) Unit) := by
    have _ : ∀ km : ℕ × ℕ, Countable (Turing.MultiTapePTM km.1 Bool (Fin km.2) Unit) := fun km => by
      have _ := finite_multiTapePTM km.1 km.2
      infer_instance
    infer_instance
  have hpoly : Countable (Polynomial ℕ) := by
    refine Function.Injective.countable (f := fun p : Polynomial ℕ =>
      (List.range (p.natDegree + 1)).map p.coeff) ?_
    intro p q hpq
    ext i
    by_cases hi : i ≤ p.natDegree
    · have hlen := congrArg List.length hpq
      simp only [List.length_map, List.length_range] at hlen
      have hget := congrArg (fun l => l.getD i 0) hpq
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : i < p.natDegree + 1),
        List.getElem?_range (by omega : i < q.natDegree + 1), Option.map_some,
        Option.getD_some] at hget
      exact hget
    · have hlen := congrArg List.length hpq
      simp only [List.length_map, List.length_range] at hlen
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have _ := hM
  have _ := hpoly
  refine Function.Injective.countable
    (f := fun s : StageSpec =>
      (s.r, (⟨(s.kM, s.mM), s.machM⟩ : Σ km : ℕ × ℕ, Turing.MultiTapePTM km.1 Bool (Fin km.2) Unit),
       s.cM, s.dM, s.pV,
       (⟨(s.kV, s.mV), s.machV⟩ : Σ km : ℕ × ℕ, Turing.MultiTapePTM km.1 Bool (Fin km.2) Unit),
       s.cV, s.dV, s.cAdv, s.nAdv)) ?_
  intro a b h
  cases a; cases b
  simp only [Prod.mk.injEq, Sigma.mk.inj_iff] at h
  rcases h with ⟨rfl, ⟨⟨rfl, rfl⟩, h1⟩, rfl, rfl, rfl, ⟨⟨rfl, rfl⟩, h2⟩, rfl, rfl, rfl, rfl⟩
  have h1' : _ = _ := eq_of_heq h1
  have h2' : _ = _ := eq_of_heq h2
  subst h1'; subst h2'; rfl

private theorem nonempty_stageSpec : Nonempty StageSpec := by
  let act0 : Turing.MultiTapeMachine.Action 0 Bool (Fin 1) Unit :=
    .step ⟨0, fun i => i.elim0, none, none⟩ (fun _ => none) (fun _ => 0)
  let mach0 : Turing.MultiTapePTM 0 Bool (Fin 1) Unit :=
    ⟨0, fun _ _ _ _ _ => act0⟩
  exact ⟨⟨0, 0, 1, mach0, 0, 0, 0, 0, 1, mach0, 0, 0, 0, 0⟩⟩

/-- Polynomial upper bound on the cost of the `RandNPOracleDTree` extracted from a `StageSpec` at
input length `ℓ`. -/
private noncomputable def stageCostPoly (sp : StageSpec) : Polynomial ℕ :=
  let fuelMPoly : Polynomial ℕ :=
    Polynomial.C sp.cM * (Polynomial.C 2 * Polynomial.X + sp.r + Polynomial.C 2) ^ sp.dM
  let widthPoly : Polynomial ℕ :=
    Polynomial.C sp.cV *
      (Polynomial.C 2 * fuelMPoly + sp.pV.comp fuelMPoly + Polynomial.C 2) ^ sp.dV
  fuelMPoly + widthPoly

/-- Compile a `StageSpec` at slice length `ℓ` against background oracle `A` into a
`RandNPOracleDTree (Fin (2 ^ ℓ)) q β`. -/
private noncomputable def compileStageTree {q : ℕ} {β : Type} (encOut : β ↪ List Bool)
    (dfltOut : β) (sp : StageSpec) (A : Set (List Bool)) (ℓ : ℕ) :
    RandNPOracleDTree (Fin (2 ^ ℓ)) q β where
  size := 2 ^ (sp.r.eval ℓ)
  size_pos := Nat.two_pow_pos _
  tree idx :=
    let s := natToBits (sp.r.eval ℓ) idx.val
    let inp := encPair encBits encBits (List.replicate ℓ true, s)
    let fuelM := sp.cM * (inp.length + 1) ^ sp.dM
    let rawTree := ptmRunToTree sp.machM fuelM inp
    let sliceTree := restrictTreeToSlice A ℓ rawTree
    sliceTree.map fun bs =>
      let plan := decodeOrDefault (encQueryPlan q encOut) (fun _ => [], fun _ => dfltOut) bs
      ⟨fun i => verifierToDNF A ℓ sp.pV sp.machV sp.cV sp.dV (plan.1 i), plan.2⟩

private theorem compileStageTree_cost_le {q : ℕ} {β : Type} (encOut : β ↪ List Bool)
    (dfltOut : β) (sp : StageSpec) (A : Set (List Bool)) (ℓ : ℕ) :
    (compileStageTree (q := q) encOut dfltOut sp A ℓ).cost ≤ (stageCostPoly sp).eval ℓ := by
  let fuelM := sp.cM * (2 * ℓ + sp.r.eval ℓ + 2) ^ sp.dM
  have hfuel_eq : ∀ idx : Fin (2 ^ sp.r.eval ℓ),
      let inp := encPair encBits encBits (List.replicate ℓ true, natToBits (sp.r.eval ℓ) idx.val)
      sp.cM * (inp.length + 1) ^ sp.dM = fuelM := by
    intro idx
    have hinp : (encPair encBits encBits
        (List.replicate ℓ true, natToBits (sp.r.eval ℓ) idx.val)).length + 1 =
        2 * ℓ + sp.r.eval ℓ + 2 := by
      simp only [length_encPair, encBits, Function.Embedding.refl_apply, List.length_replicate,
        length_natToBits]
      omega
    dsimp only [fuelM]
    rw [hinp]
  have hheight : (compileStageTree (q := q) encOut dfltOut sp A ℓ).height ≤ fuelM := by
    rw [RandNPOracleDTree.height_le_iff]
    intro idx
    dsimp only [compileStageTree]
    rw [DecisionTree.depth_map]
    exact (depth_restrictTreeToSlice_le A ℓ _).trans
      ((depth_ptmRunToTree_le _ _ _).trans_eq (hfuel_eq idx))
  have hwidth : (compileStageTree (q := q) encOut dfltOut sp A ℓ).maxWidth ≤
      sp.cV * (2 * fuelM + sp.pV.eval fuelM + 2) ^ sp.dV := by
    rw [RandNPOracleDTree.maxWidth_le_iff]
    intro idx
    dsimp only [compileStageTree]
    let inp := encPair encBits encBits (List.replicate ℓ true, natToBits (sp.r.eval ℓ) idx.val)
    let fuel := sp.cM * (inp.length + 1) ^ sp.dM
    have hraw := ptmRunToTree_leaf_length_le sp.machM fuel inp
    have hlen_leaves : treeAllLeaves (fun bs => bs.length ≤ fuelM)
        (restrictTreeToSlice A ℓ (ptmRunToTree sp.machM fuel inp)) := by
      have hfe : fuel = fuelM := hfuel_eq idx
      have hraw' : treeAllLeaves (fun bs => bs.length ≤ fuelM)
          (ptmRunToTree sp.machM fuel inp) := by
        simpa only [← hfe] using hraw
      exact treeAllLeaves_restrictTreeToSlice A ℓ hraw'
    have hmaxW : ∀ (t : DecisionTree (Fin (2 ^ ℓ)) (List Bool)),
        treeAllLeaves (fun bs => bs.length ≤ fuelM) t →
        npOracleDTreeMaxWidth (t.map fun bs =>
          let plan := decodeOrDefault (encQueryPlan q encOut) (fun _ => [], fun _ => dfltOut) bs
          (⟨fun i => verifierToDNF A ℓ sp.pV sp.machV sp.cV sp.dV (plan.1 i), plan.2⟩ :
            NPOracleLeaf (Fin (2 ^ ℓ)) q β)) ≤
          sp.cV * (2 * fuelM + sp.pV.eval fuelM + 2) ^ sp.dV := by
      intro t ht
      induction t with
      | leaf bs =>
        simp only [DecisionTree.map, npOracleDTreeMaxWidth_leaf, NPOracleLeaf.maxWidth_le_iff]
        intro i
        have hqlen : ((decodeOrDefault (encQueryPlan q encOut)
            (fun _ => [], fun _ => dfltOut) bs).1 i).length ≤ fuelM :=
          (decoded_query_length_le encOut dfltOut bs i).trans ht
        have hpV : sp.pV.eval ((decodeOrDefault (encQueryPlan q encOut)
            (fun _ => [], fun _ => dfltOut) bs).1 i).length ≤ sp.pV.eval fuelM := by
          have hmono : ∀ (p : Polynomial ℕ) {a b : ℕ}, a ≤ b → p.eval a ≤ p.eval b := by
            intro p a b hab
            rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
            exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab k)
          exact hmono sp.pV hqlen
        exact (dnfWidth_verifierToDNF_le A ℓ sp.pV sp.machV sp.cV sp.dV _).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      | node _ t₀ t₁ ih₀ ih₁ =>
        simp only [DecisionTree.map, npOracleDTreeMaxWidth_node]
        exact max_le (ih₀ ht.1) (ih₁ ht.2)
    exact hmaxW _ hlen_leaves
  have hpoly_eq : (stageCostPoly sp).eval ℓ =
      fuelM + sp.cV * (2 * fuelM + sp.pV.eval fuelM + 2) ^ sp.dV := by
    simp [stageCostPoly, fuelM, Polynomial.eval_comp]
  rw [RandNPOracleDTree.cost_eq, hpoly_eq]
  exact Nat.add_le_add hheight hwidth

/-- Maximum oracle query length made anywhere during stage `sp` at length `ℓ`. -/
private noncomputable def stageMaxQueryLen {q : ℕ} {β : Type} (encOut : β ↪ List Bool)
    (dfltOut : β) (sp : StageSpec) (ℓ : ℕ) : ℕ :=
  Finset.univ.sup fun idx : Fin (2 ^ sp.r.eval ℓ) =>
    let s := natToBits (sp.r.eval ℓ) idx.val
    let inp := encPair encBits encBits (List.replicate ℓ true, s)
    let fuelM := sp.cM * (inp.length + 1) ^ sp.dM
    let rawTree := ptmRunToTree sp.machM fuelM inp
    max (treeMaxQueryLen rawTree)
      (treeLeafMax (fun bs =>
        let plan := decodeOrDefault (encQueryPlan q encOut) (fun _ => [], fun _ => dfltOut) bs
        Finset.univ.sup fun i : Fin q => verifierMaxQueryLen sp.pV sp.machV sp.cV sp.dV (plan.1 i))
        rawTree)

/-- Exact agreement between a compiled `RandNPOracleDTree` evaluated on `α` and the real machine
`(sp.r, M, L')` running on `1^ℓ` against any oracle `B` agreeing with `updateSlice A ℓ α` up to
`stageMaxQueryLen`. -/
private theorem compileStageTree_eval_eq {q : ℕ} {β : Type} (encOut : β ↪ List Bool)
    (dfltOut : β) (sp : StageSpec) (A B : Set (List Bool)) (ℓ : ℕ) (α : Fin (2 ^ ℓ) → Bool)
    (hagree : ∀ w, w.length ≤ stageMaxQueryLen (q := q) encOut dfltOut sp ℓ →
      (w ∈ updateSlice A ℓ α ↔ w ∈ B))
    (M : List Bool × List Bool → QueryPlan q β)
    (hM_run : ∀ a, OracleComp.interpret (m := Id) (languageOracle B)
      (sp.machM.run (pure false) (fun op word => OracleComp.query (op, word))
        (sp.cM * ((encPair encBits encBits a).length + 1) ^ sp.dM)
        (encPair encBits encBits a)) = encQueryPlan q encOut (M a))
    (L' : Set (List Bool))
    (hL'_run : ∀ z, z ∈ L' ↔ ∃ w : List Bool, w.length = sp.pV.eval z.length ∧
      OracleComp.interpret (m := Id) (languageOracle B)
        (sp.machV.run (pure false) (fun op word => OracleComp.query (op, word))
          (sp.cV * ((encPair encBits encBits (z, w)).length + 1) ^ sp.dV)
          (encPair encBits encBits (z, w))) = encBool true)
    (idx : Fin (2 ^ sp.r.eval ℓ)) :
    npOracleDTreeEval ((compileStageTree (q := q) encOut dfltOut sp A ℓ).tree idx) α =
      evalQueryPlan L' (M (List.replicate ℓ true, natToBits (sp.r.eval ℓ) idx.val)) := by
  classical
  let s := natToBits (sp.r.eval ℓ) idx.val
  let inp := encPair encBits encBits (List.replicate ℓ true, s)
  let fuelM := sp.cM * (inp.length + 1) ^ sp.dM
  let rawTree := ptmRunToTree sp.machM fuelM inp
  have hle_stage : max (treeMaxQueryLen rawTree)
      (treeLeafMax (fun bs =>
        let plan := decodeOrDefault (encQueryPlan q encOut) (fun _ => [], fun _ => dfltOut) bs
        Finset.univ.sup fun i : Fin q => verifierMaxQueryLen sp.pV sp.machV sp.cV sp.dV (plan.1 i))
        rawTree) ≤ stageMaxQueryLen (q := q) encOut dfltOut sp ℓ := by
    let F : Fin (2 ^ sp.r.eval ℓ) → ℕ := fun idx' =>
      let s' := natToBits (sp.r.eval ℓ) idx'.val
      let inp' := encPair encBits encBits (List.replicate ℓ true, s')
      let fuelM' := sp.cM * (inp'.length + 1) ^ sp.dM
      let rawTree' := ptmRunToTree sp.machM fuelM' inp'
      max (treeMaxQueryLen rawTree')
        (treeLeafMax (fun bs =>
          let plan := decodeOrDefault (encQueryPlan q encOut) (fun _ => [], fun _ => dfltOut) bs
          Finset.univ.sup fun i : Fin q =>
            verifierMaxQueryLen sp.pV sp.machV sp.cV sp.dV (plan.1 i))
          rawTree')
    exact Finset.le_sup (f := F) (Finset.mem_univ idx)
  have hraw_eq : rawTree.eval
      (fun w => @decide (w ∈ updateSlice A ℓ α) (Classical.propDecidable _)) =
      encQueryPlan q encOut (M (List.replicate ℓ true, s)) := by
    rw [eval_tree_congr_of_maxQueryLen rawTree (fun w hw =>
      hagree w (hw.trans ((le_max_left _ _).trans hle_stage)))]
    rw [eval_ptmRunToTree]
    exact hM_run (List.replicate ℓ true, s)
  have hdec_eq : decodeOrDefault (encQueryPlan q encOut) (fun _ => [], fun _ => dfltOut)
      (rawTree.eval (fun w => @decide (w ∈ updateSlice A ℓ α) (Classical.propDecidable _))) =
      M (List.replicate ℓ true, s) := by
    rw [hraw_eq, decodeOrDefault_enc]
  rw [npOracleDTreeEval_eq]
  dsimp only [compileStageTree]
  rw [DecisionTree.eval_map, eval_restrictTreeToSlice, NPOracleLeaf.eval_eq]
  rw [hdec_eq, evalQueryPlan_eq L']
  refine congrArg (M (List.replicate ℓ true, s)).2 (funext fun i => ?_)
  rw [Bool.eq_iff_iff, @decide_eq_true_eq _ (Classical.propDecidable _), hL'_run]
  refine eval_verifierToDNF_eq_true_iff A B ℓ sp.pV sp.machV sp.cV sp.dV _ α fun w hw => ?_
  have hleaf_le : verifierMaxQueryLen sp.pV sp.machV sp.cV sp.dV
      ((M (List.replicate ℓ true, s)).1 i) ≤
      treeLeafMax (fun bs =>
        let plan := decodeOrDefault (encQueryPlan q encOut) (fun _ => [], fun _ => dfltOut) bs
        Finset.univ.sup fun j : Fin q => verifierMaxQueryLen sp.pV sp.machV sp.cV sp.dV (plan.1 j))
        rawTree := by
    have h1 := le_treeLeafMax_eval (fun bs =>
      let plan := decodeOrDefault (encQueryPlan q encOut) (fun _ => [], fun _ => dfltOut) bs
      Finset.univ.sup fun j : Fin q => verifierMaxQueryLen sp.pV sp.machV sp.cV sp.dV (plan.1 j))
      rawTree (fun w => @decide (w ∈ updateSlice A ℓ α) (Classical.propDecidable _))
    rw [hdec_eq] at h1
    exact (Finset.le_sup (f := fun j : Fin q =>
      verifierMaxQueryLen sp.pV sp.machV sp.cV sp.dV ((M (List.replicate ℓ true, s)).1 j))
      (Finset.mem_univ i)).trans h1
  exact hagree w (hw.trans (hleaf_le.trans ((le_max_right _ _).trans hle_stage)))

/-- Reindex `Fin r → Bool` to `Fin (2 ^ r)` via `natToBits` / `lsbToNat`. -/
private def bitStringEquivFin (r : ℕ) : (Fin r → Bool) ≃ Fin (2 ^ r) where
  toFun s := ⟨lsbToNat (List.ofFn s), by simpa using lsbToNat_lt (List.ofFn s)⟩
  invFun idx i := (natToBits r idx.val)[i.val]'(by rw [length_natToBits]; exact i.isLt)
  left_inv s := by
    funext i
    have hnat : natToBits r (lsbToNat (List.ofFn s)) = List.ofFn s := by
      have h := natToBits_lsbToNat (List.ofFn s)
      simpa using h
    simp [hnat]
  right_inv idx := by
    apply Fin.ext
    have hof : List.ofFn (fun i : Fin r =>
        (natToBits r idx.val)[i.val]'(by rw [length_natToBits]; exact i.isLt)) =
        natToBits r idx.val :=
      List.ext_getElem (by simp) fun _ _ _ => by simp
    dsimp only
    rw [hof, lsbToNat_natToBits idx.isLt]

private theorem ofFn_bitStringEquivFin_symm (r : ℕ) (idx : Fin (2 ^ r)) :
    List.ofFn ((bitStringEquivFin r).symm idx) = natToBits r idx.val :=
  List.ext_getElem (by simp) fun _ _ _ => by simp [bitStringEquivFin]

private theorem acceptCount_eq_card_fin (f : List Bool × List Bool → Bool) (x : List Bool) (r : ℕ) :
    acceptCount f x r =
      (Finset.univ.filter fun idx : Fin (2 ^ r) => f (x, natToBits r idx.val) = true).card := by
  rw [acceptCount]
  refine Finset.card_bij (fun s _ => bitStringEquivFin r s) (fun s hs => ?_)
    (fun _ _ _ _ h => (bitStringEquivFin r).injective h) (fun idx hidx => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    have hnat : natToBits r (bitStringEquivFin r s).val = List.ofFn s := by
      simpa [bitStringEquivFin] using natToBits_lsbToNat (List.ofFn s)
    rwa [hnat]
  · refine ⟨(bitStringEquivFin r).symm idx, ?_, (bitStringEquivFin r).apply_symm_apply idx⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
    rwa [ofFn_bitStringEquivFin_symm]

/-- Generic stage-by-stage oracle diagonalization: given a family `F`, valid default slices, and
a failure witness oracle at every stage `(sp, A)` choosing a fresh length `ℓ > L` and a valid slice
`α ∈ (F (2 ^ ℓ)).dom` defeating `compileStageTree sp A ℓ`, construct a single oracle `A_final`
whose every slice lies in `(F (2 ^ ℓ)).dom` and that defeats every stage `s`. -/
private theorem diagonalize_stages {q : ℕ} {β : Type} (encOut : β ↪ List Bool) (dfltOut : β)
    (F : (N : ℕ) → PartialBoolFn (Fin N))
    (defaultValid : ∀ ℓ, Fin (2 ^ ℓ) → Bool)
    (hdefault : ∀ ℓ, defaultValid ℓ ∈ (F (2 ^ ℓ)).dom)
    (Pfail : StageSpec → (ℓ : ℕ) → RandNPOracleDTree (Fin (2 ^ ℓ)) q β →
      (Fin (2 ^ ℓ) → Bool) → Prop)
    (hstep : ∀ (sp : StageSpec) (A : Set (List Bool)) (L : ℕ),
      ∃ (ℓ : ℕ) (α : Fin (2 ^ ℓ) → Bool),
        L < ℓ ∧ α ∈ (F (2 ^ ℓ)).dom ∧
        Pfail sp ℓ (compileStageTree (q := q) encOut dfltOut sp A ℓ) α) :
    ∃ A : Set (List Bool),
      (∀ ℓ, sliceOfOracle A ℓ ∈ (F (2 ^ ℓ)).dom) ∧
      ∀ sp : StageSpec, ∃ (ℓ : ℕ) (A_bg : Set (List Bool)),
        (∀ w, w.length ≤ stageMaxQueryLen (q := q) encOut dfltOut sp ℓ →
          (w ∈ updateSlice A_bg ℓ (sliceOfOracle A ℓ) ↔ w ∈ A)) ∧
        Pfail sp ℓ (compileStageTree (q := q) encOut dfltOut sp A_bg ℓ)
          (sliceOfOracle A ℓ) := by
  have _ : Countable StageSpec := countable_stageSpec
  have _ : Nonempty StageSpec := nonempty_stageSpec
  obtain ⟨enum, henum⟩ := exists_surjective_nat StageSpec
  let bgOracle : Set (List Bool) :=
    {w | defaultValid w.length ⟨lsbToNat w, lsbToNat_lt w⟩ = true}
  have hbg_slice : ∀ ℓ, sliceOfOracle bgOracle ℓ = defaultValid ℓ := by
    intro ℓ; funext j
    rw [Bool.eq_iff_iff, sliceOfOracle_eq_true_iff]
    simp only [bgOracle, Set.mem_ofPred_eq]
    have haux : ∀ (w : List Bool) (hw : w.length = ℓ) (hval : lsbToNat w = j.val),
        defaultValid w.length ⟨lsbToNat w, lsbToNat_lt w⟩ = defaultValid ℓ j := by
      intro w hw hval; subst hw; congr 1; exact Fin.ext hval
    rw [haux (natToBits ℓ j.val) (length_natToBits ℓ j.val) (lsbToNat_natToBits j.isLt)]
  -- Stage state: `(L_s, A_s)` where `L_s` is the frozen prefix bound and `A_s` matches `bgOracle`
  -- on all lengths `> L_s`, with all slices valid.
  let State := {p : ℕ × Set (List Bool) // ∀ ℓ, sliceOfOracle p.2 ℓ ∈ (F (2 ^ ℓ)).dom}
  let init : State := ⟨(0, bgOracle), fun ℓ => by rw [hbg_slice]; exact hdefault ℓ⟩
  let nextStage (s : ℕ) (st : State) :
      {res : State × (Σ ℓ : ℕ, Fin (2 ^ ℓ) → Bool) //
        st.val.1 < res.2.1 ∧
        res.2.1 ≤ res.1.val.1 ∧
        stageMaxQueryLen (q := q) encOut dfltOut (enum s) res.2.1 ≤ res.1.val.1 ∧
        res.1.val.2 = updateSlice st.val.2 res.2.1 res.2.2 ∧
        Pfail (enum s) res.2.1
          (compileStageTree (q := q) encOut dfltOut (enum s) st.val.2 res.2.1) res.2.2} := by
    let h := hstep (enum s) st.val.2 st.val.1
    let ℓ := Classical.choose h
    let h1 := Classical.choose_spec h
    let α := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let L' := max ℓ (stageMaxQueryLen (q := q) encOut dfltOut (enum s) ℓ)
    let A' := updateSlice st.val.2 ℓ α
    have hvalid : ∀ m, sliceOfOracle A' m ∈ (F (2 ^ m)).dom := by
      intro m
      by_cases hm : m = ℓ
      · subst hm; rw [sliceOfOracle_updateSlice_self]; exact h2.2.1
      · rw [sliceOfOracle_updateSlice_ne _ hm]; exact st.property m
    exact ⟨(⟨(L', A'), hvalid⟩, ⟨ℓ, α⟩),
      h2.1, le_max_left _ _, le_max_right _ _, rfl, h2.2.2⟩
  let seq : ℕ → State := Nat.rec init fun s st => (nextStage s st).val.1
  let Lseq (s : ℕ) : ℕ := (seq s).val.1
  let Aseq (s : ℕ) : Set (List Bool) := (seq s).val.2
  have hL_lt : ∀ s, Lseq s < Lseq (s + 1) := fun s =>
    lt_of_lt_of_le (nextStage s (seq s)).property.1 (nextStage s (seq s)).property.2.1
  have hL_mono : ∀ {a b}, a ≤ b → Lseq a ≤ Lseq b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (le_of_lt (hL_lt _))
  have hL_ge : ∀ s, s ≤ Lseq s := by
    intro s
    induction s with
    | zero => exact Nat.zero_le _
    | succ s ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hL_lt s))
  have hA_step_agree : ∀ s (w : List Bool),
      w.length ≤ Lseq s → (w ∈ Aseq (s + 1) ↔ w ∈ Aseq s) := by
    intro s w hw
    have hprop := (nextStage s (seq s)).property
    dsimp only [Lseq] at hw
    have hne : w.length ≠ (nextStage s (seq s)).val.2.1 := by
      have := hprop.1; omega
    change w ∈ (nextStage s (seq s)).val.1.val.2 ↔ w ∈ (seq s).val.2
    rw [hprop.2.2.2.1, mem_updateSlice_of_length_ne hne]
  have hA_future : ∀ {a b} (hab : a ≤ b) (w : List Bool), w.length ≤ Lseq a →
      (w ∈ Aseq b ↔ w ∈ Aseq a) := by
    intro a b hab w hw
    induction hab with
    | refl => exact Iff.rfl
    | @step k hak ih =>
      exact (hA_step_agree k w (hw.trans (hL_mono hak))).trans ih
  let Afinal : Set (List Bool) := {w | w ∈ Aseq w.length}
  have hfinal_agree : ∀ s (w : List Bool), w.length ≤ Lseq s → (w ∈ Afinal ↔ w ∈ Aseq s) := by
    intro s w hw
    change w ∈ Aseq w.length ↔ w ∈ Aseq s
    by_cases hle : s ≤ w.length
    · exact hA_future hle w hw
    · exact (hA_future (Nat.le_of_lt (Nat.lt_of_not_ge hle)) w (hL_ge w.length)).symm
  refine ⟨Afinal, ?_, ?_⟩
  · intro ℓ
    have hslice : sliceOfOracle Afinal ℓ = sliceOfOracle (Aseq ℓ) ℓ := by
      funext j
      rw [Bool.eq_iff_iff, sliceOfOracle_eq_true_iff, sliceOfOracle_eq_true_iff]
      exact hfinal_agree ℓ _ (by rw [length_natToBits]; exact hL_ge ℓ)
    rw [hslice]
    exact (seq ℓ).property ℓ
  · intro sp
    obtain ⟨s, rfl⟩ := henum sp
    let ℓ := (nextStage s (seq s)).val.2.1
    let α := (nextStage s (seq s)).val.2.2
    have hprop := (nextStage s (seq s)).property
    have hA_eq : Aseq (s + 1) = updateSlice (Aseq s) ℓ α := hprop.2.2.2.1
    have hslice_eq : sliceOfOracle Afinal ℓ = α := by
      funext j
      rw [Bool.eq_iff_iff, sliceOfOracle_eq_true_iff]
      rw [hfinal_agree (s + 1) _ (by rw [length_natToBits]; exact hprop.2.1), hA_eq,
        mem_updateSlice_of_length_eq (length_natToBits _ _)]
      have hidx : (⟨lsbToNat (natToBits ℓ j.val),
          by rw [lsbToNat_natToBits j.isLt]; exact j.isLt⟩ : Fin (2 ^ ℓ)) = j :=
        Fin.ext (lsbToNat_natToBits j.isLt)
      rw [hidx]
    refine ⟨ℓ, Aseq s, ?_, ?_⟩
    · intro w hw
      rw [hslice_eq, ← hA_eq]
      exact (hfinal_agree (s + 1) w (hw.trans hprop.2.2.1)).symm
    · rw [hslice_eq]
      exact hprop.2.2.2.2

/-- Extract a `StageSpec` realizing a poly-time oracle query-plan generator `M` and an `NP^A`
oracle `L'`. -/
private theorem exists_stageSpec_of_machines {A : Set (List Bool)} {q : ℕ} {β : Type}
    {encOut : β ↪ List Bool} (r : Polynomial ℕ)
    (M : List Bool × List Bool → QueryPlan q β)
    (L' : Set (List Bool))
    (hM : ComputableInPolyTimeWithOracle A M (encPair encBits encBits) (encQueryPlan q encOut))
    (hL' : L' ∈ NPWithOracle A encBits) (cAdv nAdv : ℕ) :
    ∃ sp : StageSpec, sp.r = r ∧ sp.cAdv = cAdv ∧ sp.nAdv = nAdv ∧
      (∀ a, OracleComp.interpret (m := Id) (languageOracle A)
        (sp.machM.run (pure false) (fun op word => OracleComp.query (op, word))
          (sp.cM * ((encPair encBits encBits a).length + 1) ^ sp.dM)
          (encPair encBits encBits a)) = encQueryPlan q encOut (M a)) ∧
      (∀ z, z ∈ L' ↔ ∃ w : List Bool, w.length = sp.pV.eval z.length ∧
        OracleComp.interpret (m := Id) (languageOracle A)
          (sp.machV.run (pure false) (fun op word => OracleComp.query (op, word))
            (sp.cV * ((encPair encBits encBits (z, w)).length + 1) ^ sp.dV)
            (encPair encBits encBits (z, w))) = encBool true) := by
  obtain ⟨progM, hcertM, hprogM⟩ := hM
  obtain ⟨kM, mM, machM, cM, dM, hrunM⟩ := hcertM.exists_fin_run_pure_false
  obtain ⟨pV, V, ⟨progV, hcertV, hprogV⟩, hL'_spec⟩ := hL'
  obtain ⟨kV, mV, machV, cV, dV, hrunV⟩ := hcertV.exists_fin_run_pure_false
  refine ⟨⟨r, kM, mM, machM, cM, dM, pV, kV, mV, machV, cV, dV, cAdv, nAdv⟩, rfl, rfl, rfl, ?_, ?_⟩
  · intro a
    rw [hrunM a (languageOracle A), hprogM a]
  · intro z
    rw [hL'_spec]
    refine exists_congr fun w => and_congr Iff.rfl ?_
    rw [hrunV (z, w) (languageOracle A), hprogV (z, w)]
    exact ⟨fun h => by rw [h], fun h => encBool.injective h⟩

end Helpers

public section

/-- **BPP Oracle Lifting**: Given a family `F : (N : ℕ) → PartialBoolFn (Fin N)` with valid
default slices and a super-polylogarithmic `BPP_{ε + ℓ^{-c}}^{NP||[q]dt}` lower bound on
`F (2 ^ ℓ)`, there exists an oracle `A` whose slices all lie in `(F (2 ^ ℓ)).dom` and whose unary
slice language is NOT in `BPPNPAboveWithOracle A q ε`. -/
theorem exists_oracle_not_mem_BPPNPAbove {q : ℕ} {ε : ℝ}
    (F : (N : ℕ) → PartialBoolFn (Fin N))
    (defaultValid : ∀ ℓ, Fin (2 ^ ℓ) → Bool)
    (hdefault : ∀ ℓ, defaultValid ℓ ∈ (F (2 ^ ℓ)).dom)
    (hlb : ∀ (P : Polynomial ℕ) (cAdv N₀ : ℕ), ∃ ℓ ≥ N₀,
      ∀ T : RandNPOracleDTree (Fin (2 ^ ℓ)) q Bool,
        T.cost ≤ P.eval ℓ → ¬ T.ComputesBPP (ε + ((ℓ : ℝ) ^ cAdv)⁻¹) (F (2 ^ ℓ))) :
    ∃ A : Set (List Bool),
      (∀ ℓ, sliceOfOracle A ℓ ∈ (F (2 ^ ℓ)).dom) ∧
      unarySliceLang A F ∉ BPPNPAboveWithOracle A q ε := by
  let Pfail (sp : StageSpec) (ℓ : ℕ) (T : RandNPOracleDTree (Fin (2 ^ ℓ)) q Bool)
      (α : Fin (2 ^ ℓ) → Bool) : Prop :=
    sp.nAdv ≤ ℓ ∧
    ((Finset.univ.filter fun idx : Fin T.size =>
      npOracleDTreeEval (T.tree idx) α = (F (2 ^ ℓ)).val α).card : ℝ) <
      ((1 : ℝ) / 2 + (1 / 2) * (ε + ((ℓ : ℝ) ^ sp.cAdv)⁻¹)) * (T.size : ℝ)
  obtain ⟨A, hAvalid, hAdiag⟩ := diagonalize_stages (q := q) encBool false F defaultValid hdefault
    Pfail fun sp A_bg L => by
      obtain ⟨ℓ, hℓ, hnot⟩ := hlb (stageCostPoly sp) sp.cAdv (max (L + 1) sp.nAdv)
      have hnotT := hnot (compileStageTree (q := q) encBool false sp A_bg ℓ)
        (compileStageTree_cost_le encBool false sp A_bg ℓ)
      rw [RandNPOracleDTree.not_computesBPP_iff] at hnotT
      obtain ⟨α, hαdom, hαlt⟩ := hnotT
      exact ⟨ℓ, α, by omega, hαdom, le_trans (le_max_right _ _) hℓ, hαlt⟩
  refine ⟨A, hAvalid, fun hmem => ?_⟩
  classical
  rw [mem_BPPNPAboveWithOracle_iff] at hmem
  obtain ⟨cAdv, nAdv, hmem⟩ := hmem
  rw [mem_BPPNPWithOracle_iff] at hmem
  obtain ⟨r, M, L', hM, hL', hdec⟩ := hmem
  obtain ⟨sp, rfl, rfl, rfl, hM_run, hL'_run⟩ :=
    exists_stageSpec_of_machines r M L' hM hL' cAdv nAdv
  obtain ⟨ℓ, A_bg, hagree, hnAdv_le, hlt⟩ := hAdiag sp
  have hdecℓ := hdec (List.replicate ℓ true)
  have hnotlt : ¬ ℓ < sp.nAdv := by omega
  simp only [List.length_replicate, hnotlt, ↓reduceIte] at hdecℓ
  have hacc_eq : acceptCount (bppCorrect M L' (unarySliceLang A F))
      (List.replicate ℓ true) (sp.r.eval ℓ) =
      (Finset.univ.filter fun idx : Fin (compileStageTree (q := q) encBool false sp A_bg ℓ).size =>
        npOracleDTreeEval ((compileStageTree (q := q) encBool false sp A_bg ℓ).tree idx)
          (sliceOfOracle A ℓ) = (F (2 ^ ℓ)).val (sliceOfOracle A ℓ)).card := by
    rw [acceptCount_eq_card_fin]
    change (Finset.univ.filter fun idx : Fin (2 ^ sp.r.eval ℓ) => _).card =
      (Finset.univ.filter fun idx : Fin (2 ^ sp.r.eval ℓ) =>
        npOracleDTreeEval ((compileStageTree (q := q) encBool false sp A_bg ℓ).tree idx)
          (sliceOfOracle A ℓ) = (F (2 ^ ℓ)).val (sliceOfOracle A ℓ)).card
    congr 1
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hev := compileStageTree_eval_eq (q := q) encBool false sp A_bg A ℓ
      (sliceOfOracle A ℓ) hagree M hM_run L' hL'_run idx
    rw [hev, bppCorrect_eq_true_iff, replicate_mem_unarySliceLang_iff]
    simp only [Bool.decide_eq_true]
  have hszR : ((compileStageTree (q := q) encBool false sp A_bg ℓ).size : ℝ) =
      (2 : ℝ) ^ (sp.r.eval ℓ) := by
    simp [compileStageTree]
  rw [hacc_eq, ← hszR] at hdecℓ
  linarith

/-- **RP Oracle Lifting**: Given a family `F : (N : ℕ) → PartialBoolFn (Fin N)` with valid
default slices and a super-polylogarithmic `RP_{ε + ℓ^{-c}}^{NP||[q]dt}` lower bound on
`F (2 ^ ℓ)`, there exists an oracle `A` whose slices all lie in `(F (2 ^ ℓ)).dom` and whose unary
slice language is NOT in `RPNPAboveWithOracle A q ε`. -/
theorem exists_oracle_not_mem_RPNPAbove {q : ℕ} {ε : ℝ}
    (F : (N : ℕ) → PartialBoolFn (Fin N))
    (defaultValid : ∀ ℓ, Fin (2 ^ ℓ) → Bool)
    (hdefault : ∀ ℓ, defaultValid ℓ ∈ (F (2 ^ ℓ)).dom)
    (hlb : ∀ (P : Polynomial ℕ) (cAdv N₀ : ℕ), ∃ ℓ ≥ N₀,
      ∀ T : RandNPOracleDTree (Fin (2 ^ ℓ)) q Bool,
        T.cost ≤ P.eval ℓ → ¬ T.ComputesRP (ε + ((ℓ : ℝ) ^ cAdv)⁻¹) (F (2 ^ ℓ))) :
    ∃ A : Set (List Bool),
      (∀ ℓ, sliceOfOracle A ℓ ∈ (F (2 ^ ℓ)).dom) ∧
      unarySliceLang A F ∉ RPNPAboveWithOracle A q ε := by
  let Pfail (sp : StageSpec) (ℓ : ℕ) (T : RandNPOracleDTree (Fin (2 ^ ℓ)) q Bool)
      (α : Fin (2 ^ ℓ) → Bool) : Prop :=
    sp.nAdv ≤ ℓ ∧
    (((F (2 ^ ℓ)).val α = false ∧ ∃ idx : Fin T.size, npOracleDTreeEval (T.tree idx) α = true) ∨
     ((F (2 ^ ℓ)).val α = true ∧
      ((Finset.univ.filter fun idx : Fin T.size =>
        npOracleDTreeEval (T.tree idx) α = true).card : ℝ) <
        (ε + ((ℓ : ℝ) ^ sp.cAdv)⁻¹) * (T.size : ℝ)))
  obtain ⟨A, hAvalid, hAdiag⟩ := diagonalize_stages (q := q) encBool false F defaultValid hdefault
    Pfail fun sp A_bg L => by
      obtain ⟨ℓ, hℓ, hnot⟩ := hlb (stageCostPoly sp) sp.cAdv (max (L + 1) sp.nAdv)
      have hnotT := hnot (compileStageTree (q := q) encBool false sp A_bg ℓ)
        (compileStageTree_cost_le encBool false sp A_bg ℓ)
      rw [RandNPOracleDTree.not_computesRP_iff] at hnotT
      obtain ⟨α, hαdom, hbad⟩ := hnotT
      refine ⟨ℓ, α, by omega, hαdom, le_trans (le_max_right _ _) hℓ, ?_⟩
      rcases hbad with ⟨hval, idx, hne⟩ | ⟨hval, hlt⟩
      · left; exact ⟨hval, idx, Bool.eq_true_of_not_eq_false hne⟩
      · right; exact ⟨hval, hlt⟩
  refine ⟨A, hAvalid, fun hmem => ?_⟩
  rw [mem_RPNPAboveWithOracle_iff] at hmem
  obtain ⟨cAdv, nAdv, hmem⟩ := hmem
  rw [mem_RPNPWithOracle_iff] at hmem
  obtain ⟨r, M, L', hM, hL', hdec⟩ := hmem
  obtain ⟨sp, rfl, rfl, rfl, hM_run, hL'_run⟩ :=
    exists_stageSpec_of_machines r M L' hM hL' cAdv nAdv
  obtain ⟨ℓ, A_bg, hagree, hnAdv_le, hfail⟩ := hAdiag sp
  have hdecℓ := hdec (List.replicate ℓ true)
  have hnotlt : ¬ ℓ < sp.nAdv := by omega
  simp only [List.length_replicate, hnotlt, ↓reduceIte] at hdecℓ
  rcases hfail with ⟨hval0, idx, htrue⟩ | ⟨hval1, hlt⟩
  · have hnotmem : List.replicate ℓ true ∉ unarySliceLang A F := by
      rw [replicate_mem_unarySliceLang_iff, hval0]; decide
    let idx' : Fin (2 ^ sp.r.eval ℓ) := idx
    let s : Fin (sp.r.eval (List.replicate ℓ true).length) → Bool :=
      fun i => ((bitStringEquivFin (sp.r.eval ℓ)).symm idx') (Fin.cast (by simp) i)
    have hzero := hdecℓ.1 hnotmem s
    have hof : (List.ofFn fun i : Fin (sp.r.eval ℓ) =>
        s (Fin.cast (by simp) i)) = natToBits (sp.r.eval ℓ) idx'.val := by
      rw [← ofFn_bitStringEquivFin_symm (sp.r.eval ℓ) idx']
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp [s]
    rw [hof] at hzero
    have hev := compileStageTree_eval_eq (q := q) encBool false sp A_bg A ℓ
      (sliceOfOracle A ℓ) hagree M hM_run L' hL'_run idx'
    rw [hzero] at hev
    change npOracleDTreeEval ((compileStageTree (q := q) encBool false sp A_bg ℓ).tree idx')
      (sliceOfOracle A ℓ) = true at htrue
    rw [hev] at htrue; cases htrue
  · have hmemL : List.replicate ℓ true ∈ unarySliceLang A F := by
      rw [replicate_mem_unarySliceLang_iff]; exact hval1
    have hcomp := hdecℓ.2 hmemL
    have hacc_eq : acceptCount (fun p => evalQueryPlan L' (M p))
        (List.replicate ℓ true) (sp.r.eval ℓ) =
        (Finset.univ.filter fun idx :
          Fin (compileStageTree (q := q) encBool false sp A_bg ℓ).size =>
          npOracleDTreeEval ((compileStageTree (q := q) encBool false sp A_bg ℓ).tree idx)
            (sliceOfOracle A ℓ) = true).card := by
      rw [acceptCount_eq_card_fin]
      change (Finset.univ.filter fun idx : Fin (2 ^ sp.r.eval ℓ) => _).card =
        (Finset.univ.filter fun idx : Fin (2 ^ sp.r.eval ℓ) =>
          npOracleDTreeEval ((compileStageTree (q := q) encBool false sp A_bg ℓ).tree idx)
            (sliceOfOracle A ℓ) = true).card
      congr 1
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [compileStageTree_eval_eq (q := q) encBool false sp A_bg A ℓ
        (sliceOfOracle A ℓ) hagree M hM_run L' hL'_run idx]
    have hszR : ((compileStageTree (q := q) encBool false sp A_bg ℓ).size : ℝ) =
        (2 : ℝ) ^ (sp.r.eval ℓ) := by simp [compileStageTree]
    rw [hacc_eq, ← hszR] at hcomp
    linarith

/-- **ZPP Oracle Lifting**: Given a family `F : (N : ℕ) → PartialBoolFn (Fin N)` with valid
default slices and a super-polylogarithmic `ZPP_{ε + ℓ^{-c}}^{NP||[q]dt}` lower bound on
`F (2 ^ ℓ)`, there exists an oracle `A` whose slices all lie in `(F (2 ^ ℓ)).dom` and whose unary
slice language is NOT in `ZPPNPAboveWithOracle A q ε`. -/
theorem exists_oracle_not_mem_ZPPNPAbove {q : ℕ} {ε : ℝ}
    (F : (N : ℕ) → PartialBoolFn (Fin N))
    (defaultValid : ∀ ℓ, Fin (2 ^ ℓ) → Bool)
    (hdefault : ∀ ℓ, defaultValid ℓ ∈ (F (2 ^ ℓ)).dom)
    (hlb : ∀ (P : Polynomial ℕ) (cAdv N₀ : ℕ), ∃ ℓ ≥ N₀,
      ∀ T : RandNPOracleDTree (Fin (2 ^ ℓ)) q (Option Bool),
        T.cost ≤ P.eval ℓ → ¬ T.ComputesZPP (ε + ((ℓ : ℝ) ^ cAdv)⁻¹) (F (2 ^ ℓ))) :
    ∃ A : Set (List Bool),
      (∀ ℓ, sliceOfOracle A ℓ ∈ (F (2 ^ ℓ)).dom) ∧
      unarySliceLang A F ∉ ZPPNPAboveWithOracle A q ε := by
  let Pfail (sp : StageSpec) (ℓ : ℕ) (T : RandNPOracleDTree (Fin (2 ^ ℓ)) q (Option Bool))
      (α : Fin (2 ^ ℓ) → Bool) : Prop :=
    sp.nAdv ≤ ℓ ∧
    ((∃ (idx : Fin T.size) (b : Bool),
        npOracleDTreeEval (T.tree idx) α = some b ∧ b ≠ (F (2 ^ ℓ)).val α) ∨
     ((Finset.univ.filter fun idx : Fin T.size =>
        (npOracleDTreeEval (T.tree idx) α).isSome).card : ℝ) <
        (ε + ((ℓ : ℝ) ^ sp.cAdv)⁻¹) * (T.size : ℝ))
  obtain ⟨A, hAvalid, hAdiag⟩ := diagonalize_stages (q := q) (encOption encBool) none F
    defaultValid hdefault Pfail fun sp A_bg L => by
      obtain ⟨ℓ, hℓ, hnot⟩ := hlb (stageCostPoly sp) sp.cAdv (max (L + 1) sp.nAdv)
      have hnotT := hnot (compileStageTree (q := q) (encOption encBool) none sp A_bg ℓ)
        (compileStageTree_cost_le (encOption encBool) none sp A_bg ℓ)
      rw [RandNPOracleDTree.not_computesZPP_iff] at hnotT
      obtain ⟨α, hαdom, hbad⟩ := hnotT
      refine ⟨ℓ, α, by omega, hαdom, le_trans (le_max_right _ _) hℓ, hbad⟩
  refine ⟨A, hAvalid, fun hmem => ?_⟩
  rw [mem_ZPPNPAboveWithOracle_iff] at hmem
  obtain ⟨cAdv, nAdv, hmem⟩ := hmem
  rw [mem_ZPPNPWithOracle_iff] at hmem
  obtain ⟨r, M, L', hM, hL', hdec⟩ := hmem
  obtain ⟨sp, rfl, rfl, rfl, hM_run, hL'_run⟩ :=
    exists_stageSpec_of_machines r M L' hM hL' cAdv nAdv
  obtain ⟨ℓ, A_bg, hagree, hnAdv_le, hfail⟩ := hAdiag sp
  have hdecℓ := hdec (List.replicate ℓ true)
  have hnotlt : ¬ ℓ < sp.nAdv := by omega
  simp only [List.length_replicate, hnotlt, ↓reduceIte] at hdecℓ
  rcases hfail with ⟨idx, b, hsome, hne⟩ | hlt
  · let idx' : Fin (2 ^ sp.r.eval ℓ) := idx
    have hev := compileStageTree_eval_eq (q := q) (encOption encBool) none sp A_bg A ℓ
      (sliceOfOracle A ℓ) hagree M hM_run L' hL'_run idx'
    change npOracleDTreeEval ((compileStageTree (q := q) (encOption encBool) none sp A_bg ℓ).tree
      idx') (sliceOfOracle A ℓ) = some b at hsome
    rw [hev] at hsome
    let s : Fin (sp.r.eval (List.replicate ℓ true).length) → Bool :=
      fun i => ((bitStringEquivFin (sp.r.eval ℓ)).symm idx') (Fin.cast (by simp) i)
    have hof : (List.ofFn fun i : Fin (sp.r.eval ℓ) =>
        s (Fin.cast (by simp) i)) = natToBits (sp.r.eval ℓ) idx'.val := by
      rw [← ofFn_bitStringEquivFin_symm (sp.r.eval ℓ) idx']
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp [s]
    have hzero := hdecℓ.1 s b (by rwa [hof])
    rw [replicate_mem_unarySliceLang_iff] at hzero
    exact hne (Bool.eq_iff_iff.mpr hzero)
  · have hcomp := hdecℓ.2
    have hacc_eq : acceptCount (fun p => (evalQueryPlan L' (M p)).isSome)
        (List.replicate ℓ true) (sp.r.eval ℓ) =
        (Finset.univ.filter fun idx :
          Fin (compileStageTree (q := q) (encOption encBool) none sp A_bg ℓ).size =>
          (npOracleDTreeEval ((compileStageTree (q := q) (encOption encBool) none sp A_bg ℓ).tree
            idx) (sliceOfOracle A ℓ)).isSome).card := by
      rw [acceptCount_eq_card_fin]
      change (Finset.univ.filter fun idx : Fin (2 ^ sp.r.eval ℓ) => _).card =
        (Finset.univ.filter fun idx : Fin (2 ^ sp.r.eval ℓ) =>
          (npOracleDTreeEval ((compileStageTree (q := q) (encOption encBool) none sp A_bg ℓ).tree
            idx) (sliceOfOracle A ℓ)).isSome).card
      congr 1
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [compileStageTree_eval_eq (q := q) (encOption encBool) none sp A_bg A ℓ
        (sliceOfOracle A ℓ) hagree M hM_run L' hL'_run idx]
    have hszR : ((compileStageTree (q := q) (encOption encBool) none sp A_bg ℓ).size : ℝ) =
        (2 : ℝ) ^ (sp.r.eval ℓ) := by simp [compileStageTree]
    rw [hacc_eq, ← hszR] at hcomp
    linarith

end

end Papers.lipics_icalp_2019_96
