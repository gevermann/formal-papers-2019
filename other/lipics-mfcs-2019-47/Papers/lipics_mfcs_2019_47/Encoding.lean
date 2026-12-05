module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titus Dose, "P-Optimal Proof Systems for
   Each NP-Set but no Complete Disjoint NP-Pairs Relative to an Oracle", lipics-mfcs-2019-47,
   DOI: https://doi.org/10.4230/LIPIcs.MFCS.2019.47. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Data.Finset.Card
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries: Dyadic Encoding, Pairing Function, Capped Arithmetic, and Odd Primes

This module implements the word-number dyadic bijection, the exact-length tuple pairing function,
capped unary arithmetic, prime-power recognition, and the infinite odd prime classes `ℙ₁` and `ℙ₃`
from Section 2 of Titus Dose, *P-Optimal Proof Systems for Each NP-Set but no Complete Disjoint
NP-Pairs Relative to an Oracle* (LIPIcs MFCS 2019, Art. 47).

## Main definitions

* `dyad`, `dyadInv`, `dyadEquiv`: the length-lexicographic dyadic bijection `List Bool ≃ ℕ`.
* `tupleEncode`, `tupleDecode`: the injective polynomial-time computable and invertible pairing
  function satisfying `|⟨u₁, …, uₙ⟩| = 2(|u₁| + ⋯ + |uₙ| + n)`.
* `cappedPow`, `isPrimePow`: polynomial-time capped unary exponentiation and prime-power testing.
* `IsPrimeMod4One`, `IsPrimeMod4Three`: the disjoint infinite sets `ℙ₁` and `ℙ₃` of odd primes.
-/

public section

namespace Papers.lipics_mfcs_2019_47

open Turing.MultiTapeTM

/-! ### Dyadic bijection `List Bool ≃ ℕ` -/

/-- Dyadic bijection from binary words to natural numbers:
`w ↦ ∑_{i < |w|} (1 + w(i)) 2^{|w| - 1 - i}`. -/
def dyad (w : List Bool) : ℕ :=
  w.foldl (fun acc b => 2 * acc + if b then 2 else 1) 0

/-- Inverse of the dyadic bijection `dyad`. -/
def dyadInv : ℕ → List Bool
  | 0 => []
  | n + 1 => dyadInv (n / 2) ++ [decide (n % 2 = 1)]

@[simp]
theorem dyad_nil : dyad [] = 0 := by rfl

theorem dyad_append_singleton (w : List Bool) (b : Bool) :
    dyad (w ++ [b]) = 2 * dyad w + if b then 2 else 1 := by
  simp only [dyad, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem dyad_dyadInv (n : ℕ) : dyad (dyadInv n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [dyad, dyadInv]
    | succ m =>
      rw [dyadInv, dyad_append_singleton, ih (m / 2) (by omega)]
      by_cases h : m % 2 = 1 <;> simp [h] <;> omega

theorem dyadInv_dyad (w : List Bool) : dyadInv (dyad w) = w := by
  induction w using List.reverseRecOn with
  | nil => simp [dyad, dyadInv]
  | append_singleton w b ih =>
    rw [dyad_append_singleton]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, dyadInv]
      simp [ih]
    | true =>
      have h1 : 2 * dyad w + 2 = (2 * dyad w + 1) + 1 := by omega
      simp only [↓reduceIte, h1, dyadInv]
      have hdiv : (2 * dyad w + 1) / 2 = dyad w := by omega
      have hmod : (2 * dyad w + 1) % 2 = 1 := by omega
      simp [hdiv, hmod, ih]

/-- The dyadic bijection `List Bool ≃ ℕ`. -/
def dyadEquiv : List Bool ≃ ℕ where
  toFun := dyad
  invFun := dyadInv
  left_inv := dyadInv_dyad
  right_inv := dyad_dyadInv

theorem dyad_injective : Function.Injective dyad := dyadEquiv.injective

theorem dyadInv_injective : Function.Injective dyadInv := dyadEquiv.symm.injective

theorem dyad_bounds (w : List Bool) :
    2 ^ w.length - 1 ≤ dyad w ∧ dyad w < 2 ^ (w.length + 1) - 1 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    rw [dyad_append_singleton, List.length_append, List.length_singleton]
    have hpow : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
    have hpow' : 2 ^ (w.length + 1) = 2 * 2 ^ w.length := by ring
    have hpow'' : 2 ^ (w.length + 1 + 1) = 2 * 2 ^ (w.length + 1) := by ring
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem two_pow_sub_one_le_dyad (w : List Bool) : 2 ^ w.length - 1 ≤ dyad w :=
  (dyad_bounds w).1

theorem dyad_lt_two_pow_succ_sub_one (w : List Bool) : dyad w < 2 ^ (w.length + 1) - 1 :=
  (dyad_bounds w).2

theorem length_eq_iff_dyad_bounds (w : List Bool) (n : ℕ) :
    w.length = n ↔ 2 ^ n - 1 ≤ dyad w ∧ dyad w < 2 ^ (n + 1) - 1 := by
  constructor
  · rintro rfl; exact dyad_bounds w
  · rintro ⟨h1, h2⟩
    obtain ⟨hw1, hw2⟩ := dyad_bounds w
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (w.length + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hlt
      omega
    · have : 2 ^ (n + 1) ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega) hgt
      omega

theorem dyad_lt_of_length_lt {u v : List Bool} (h : u.length < v.length) :
    dyad u < dyad v := by
  have hu := dyad_lt_two_pow_succ_sub_one u
  have hv := two_pow_sub_one_le_dyad v
  have hpow : 2 ^ (u.length + 1) ≤ 2 ^ v.length := Nat.pow_le_pow_right (by omega) h
  omega

theorem length_le_of_dyad_le {u v : List Bool} (h : dyad u ≤ dyad v) :
    u.length ≤ v.length := by
  by_contra hlt
  exact absurd (dyad_lt_of_length_lt (Nat.lt_of_not_ge hlt)) (Nat.not_lt_of_ge h)

theorem length_le_dyad (w : List Bool) : w.length ≤ dyad w := by
  have h := two_pow_sub_one_le_dyad w
  have hpow : w.length + 1 ≤ 2 ^ w.length := by
    induction w.length with
    | zero => simp
    | succ k ih =>
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
  omega

theorem dyad_replicate_false (n : ℕ) : dyad (List.replicate n false) = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', dyad_append_singleton, ih]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

theorem dyad_replicate_true (n : ℕ) : dyad (List.replicate n true) = 2 ^ (n + 1) - 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', dyad_append_singleton, ih]
    have : 2 ≤ 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    simp only [↓reduceIte]
    omega

theorem dyad_eq_replicate_true_iff {w : List Bool} {n : ℕ} :
    w = List.replicate n true ↔ dyad w = 2 ^ (n + 1) - 2 := by
  constructor
  · rintro rfl; exact dyad_replicate_true n
  · intro h; exact dyad_injective (h.trans (dyad_replicate_true n).symm)

theorem dyad_mod_two_of_ne_nil {w : List Bool} (hw : w ≠ []) :
    (dyad w % 2 = 1 ↔ w.getLast hw = false) ∧ (dyad w % 2 = 0 ↔ w.getLast hw = true) := by
  have hsplit : w = w.dropLast ++ [w.getLast hw] := (List.dropLast_append_getLast hw).symm
  have hmod : dyad w = 2 * dyad w.dropLast + if w.getLast hw then 2 else 1 := by
    conv_lhs => rw [hsplit]
    exact dyad_append_singleton w.dropLast (w.getLast hw)
  rw [hmod]
  cases w.getLast hw <;> simp

theorem dyad_odd_iff_getLast {w : List Bool} (hw : w ≠ []) :
    Odd (dyad w) ↔ w.getLast hw = false := by
  rw [Nat.odd_iff]
  exact (dyad_mod_two_of_ne_nil hw).1

theorem dyad_even_iff_getLast {w : List Bool} (hw : w ≠ []) :
    Even (dyad w) ↔ w.getLast hw = true := by
  rw [Nat.even_iff]
  exact (dyad_mod_two_of_ne_nil hw).2

theorem dyad_getLast?_eq_some_false_iff {w : List Bool} :
    w.getLast? = some false ↔ w ≠ [] ∧ Odd (dyad w) := by
  cases w with
  | nil => simp
  | cons a t =>
    have hne : a :: t ≠ [] := List.cons_ne_nil a t
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, dyad_odd_iff_getLast hne]
    simp [hne]

theorem dyad_getLast?_eq_some_true_iff {w : List Bool} :
    w.getLast? = some true ↔ w ≠ [] ∧ Even (dyad w) := by
  cases w with
  | nil => simp
  | cons a t =>
    have hne : a :: t ≠ [] := List.cons_ne_nil a t
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, dyad_even_iff_getLast hne]
    simp [hne]

/-- The finite set of all binary words of length `n`. -/
def wordsOfLength (n : ℕ) : Finset (List Bool) :=
  (Finset.Ico (2 ^ n - 1) (2 ^ (n + 1) - 1)).image dyadInv

theorem mem_wordsOfLength {n : ℕ} {w : List Bool} :
    w ∈ wordsOfLength n ↔ w.length = n := by
  simp only [wordsOfLength, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
    rw [length_eq_iff_dyad_bounds, dyad_dyadInv]
    exact ⟨h1, h2⟩
  · intro h
    refine ⟨dyad w, (length_eq_iff_dyad_bounds w n).mp h, dyadInv_dyad w⟩

theorem card_wordsOfLength (n : ℕ) : (wordsOfLength n).card = 2 ^ n := by
  rw [wordsOfLength, Finset.card_image_of_injective _ dyadInv_injective, Nat.card_Ico]
  have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  omega

/-- The finite set of odd binary words of length `n` (under `dyad`). -/
def oddWordsOfLength (n : ℕ) : Finset (List Bool) :=
  (wordsOfLength n).filter fun w => dyad w % 2 = 1

/-- The finite set of even binary words of length `n` (under `dyad`). -/
def evenWordsOfLength (n : ℕ) : Finset (List Bool) :=
  (wordsOfLength n).filter fun w => dyad w % 2 = 0

theorem mem_oddWordsOfLength {n : ℕ} {w : List Bool} :
    w ∈ oddWordsOfLength n ↔ w.length = n ∧ dyad w % 2 = 1 := by
  simp [oddWordsOfLength, mem_wordsOfLength]

theorem mem_evenWordsOfLength {n : ℕ} {w : List Bool} :
    w ∈ evenWordsOfLength n ↔ w.length = n ∧ dyad w % 2 = 0 := by
  simp [evenWordsOfLength, mem_wordsOfLength]

theorem card_oddWordsOfLength {n : ℕ} (hn : 1 ≤ n) :
    (oddWordsOfLength n).card = 2 ^ (n - 1) := by
  have heq : oddWordsOfLength n = (wordsOfLength (n - 1)).image (· ++ [false]) := by
    ext w
    simp only [oddWordsOfLength, Finset.mem_filter, mem_wordsOfLength, Finset.mem_image]
    constructor
    · rintro ⟨hlen, hmod⟩
      have hne : w ≠ [] := by intro h; subst h; simp at hlen; omega
      have hlast : w.getLast hne = false := (dyad_mod_two_of_ne_nil hne).1.mp hmod
      refine ⟨w.dropLast, by simp [List.length_dropLast, hlen], ?_⟩
      rw [← hlast, List.dropLast_append_getLast hne]
    · rintro ⟨u, hlen, rfl⟩
      refine ⟨by simp; omega, ?_⟩
      rw [dyad_append_singleton]
      simp
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => List.append_inj_left' h rfl),
    card_wordsOfLength]

theorem card_evenWordsOfLength {n : ℕ} (hn : 1 ≤ n) :
    (evenWordsOfLength n).card = 2 ^ (n - 1) := by
  have heq : evenWordsOfLength n = (wordsOfLength (n - 1)).image (· ++ [true]) := by
    ext w
    simp only [evenWordsOfLength, Finset.mem_filter, mem_wordsOfLength, Finset.mem_image]
    constructor
    · rintro ⟨hlen, hmod⟩
      have hne : w ≠ [] := by intro h; subst h; simp at hlen; omega
      have hlast : w.getLast hne = true := (dyad_mod_two_of_ne_nil hne).2.mp hmod
      refine ⟨w.dropLast, by simp [List.length_dropLast, hlen], ?_⟩
      rw [← hlast, List.dropLast_append_getLast hne]
    · rintro ⟨u, hlen, rfl⟩
      refine ⟨by simp; omega, ?_⟩
      rw [dyad_append_singleton]
      simp
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => List.append_inj_left' h rfl),
    card_wordsOfLength]

/-! ### Exact-length injective tuple pairing function -/

/-- Encode a single binary word by doubling each bit and appending the delimiter `01`. -/
def encodeTupleWord (u : List Bool) : List Bool :=
  u.flatMap (fun b => [b, b]) ++ [false, true]

/-- Injective tuple pairing function across all arities satisfying
`|(tupleEncode xs)| = 2 * ((xs.map List.length).sum + xs.length)`. -/
def tupleEncode (xs : List (List Bool)) : List Bool :=
  xs.flatMap encodeTupleWord

theorem length_encodeTupleWord (u : List Bool) :
    (encodeTupleWord u).length = 2 * (u.length + 1) := by
  unfold encodeTupleWord
  induction u with
  | nil => simp
  | cons b u ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at ih ⊢
    omega

theorem length_tupleEncode (xs : List (List Bool)) :
    (tupleEncode xs).length = 2 * ((xs.map List.length).sum + xs.length) := by
  unfold tupleEncode
  induction xs with
  | nil => simp
  | cons u xs ih =>
    simp only [List.flatMap_cons, List.length_append, length_encodeTupleWord, ih,
      List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem even_length_tupleEncode (xs : List (List Bool)) : Even (tupleEncode xs).length := by
  rw [length_tupleEncode]
  exact even_two_mul _

/-- Internal state for decoding `tupleEncode`: `(completedRev, currentRev, pendingFirstBit)`. -/
abbrev TupleDecodeState := Option (List (List Bool) × List Bool × Option Bool)

/-- Single-bit transition for decoding `tupleEncode`. -/
def tupleDecodeStep (st : TupleDecodeState) (b : Bool) : TupleDecodeState :=
  match st with
  | none => none
  | some (doneRev, curRev, none) => some (doneRev, curRev, some b)
  | some (doneRev, curRev, some prev) =>
    match prev, b with
    | false, false => some (doneRev, false :: curRev, none)
    | true, true => some (doneRev, true :: curRev, none)
    | false, true => some (curRev.reverse :: doneRev, [], none)
    | true, false => none

/-- Decode a binary word into its tuple of words if it lies in the image of `tupleEncode`. -/
def tupleDecode (w : List Bool) : Option (List (List Bool)) :=
  match w.foldl tupleDecodeStep (some ([], [], none)) with
  | some (doneRev, [], none) => some doneRev.reverse
  | _ => none

private theorem foldl_tupleDecodeStep_bits (doneRev : List (List Bool)) (curRev u : List Bool) :
    (u.flatMap (fun b => [b, b])).foldl tupleDecodeStep (some (doneRev, curRev, none)) =
      some (doneRev, u.reverse ++ curRev, none) := by
  induction u generalizing curRev with
  | nil => simp
  | cons b u ih =>
    cases b <;>
      simp [List.flatMap_cons, tupleDecodeStep, ih, List.reverse_cons, List.append_assoc]

private theorem foldl_tupleDecodeStep_encodeTupleWord (doneRev : List (List Bool))
    (u : List Bool) :
    (encodeTupleWord u).foldl tupleDecodeStep (some (doneRev, [], none)) =
      some (u :: doneRev, [], none) := by
  simp only [encodeTupleWord, List.foldl_append, foldl_tupleDecodeStep_bits, List.append_nil,
    List.foldl_cons, List.foldl_nil, tupleDecodeStep, List.reverse_reverse]

private theorem foldl_tupleDecodeStep_tupleEncode (doneRev : List (List Bool))
    (xs : List (List Bool)) :
    (tupleEncode xs).foldl tupleDecodeStep (some (doneRev, [], none)) =
      some (xs.reverse ++ doneRev, [], none) := by
  induction xs generalizing doneRev with
  | nil => simp [tupleEncode]
  | cons u xs ih =>
    simp only [tupleEncode, List.flatMap_cons, List.foldl_append,
      foldl_tupleDecodeStep_encodeTupleWord, List.reverse_cons, List.append_assoc]
    exact ih (u :: doneRev)

theorem tupleDecode_tupleEncode (xs : List (List Bool)) :
    tupleDecode (tupleEncode xs) = some xs := by
  simp [tupleDecode, foldl_tupleDecodeStep_tupleEncode]

private theorem foldl_tupleDecodeStep_none (w : List Bool) :
    w.foldl tupleDecodeStep none = none := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [tupleDecodeStep] using ih

private theorem foldl_tupleDecodeStep_sound (w : List Bool)
    (doneRev : List (List Bool)) (curRev : List Bool) (pend : Option Bool)
    (finalRev : List (List Bool))
    (h : w.foldl tupleDecodeStep (some (doneRev, curRev, pend)) = some (finalRev, [], none)) :
    tupleEncode doneRev.reverse ++ curRev.reverse.flatMap (fun b => [b, b]) ++ pend.toList ++ w =
      tupleEncode finalRev.reverse := by
  induction w generalizing doneRev curRev pend with
  | nil =>
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp
  | cons b w ih =>
    rw [List.foldl_cons] at h
    cases pend with
    | none =>
      have h' := ih doneRev curRev (some b) h
      simpa [List.append_assoc] using h'
    | some prev =>
      cases prev <;> cases b
      · have h' := ih doneRev (false :: curRev) none h
        simpa [List.reverse_cons, List.flatMap_append, List.append_assoc] using h'
      · have h' := ih (curRev.reverse :: doneRev) [] none h
        have hte : tupleEncode (curRev.reverse :: doneRev).reverse =
            tupleEncode doneRev.reverse ++ curRev.reverse.flatMap (fun b => [b, b]) ++
              [false, true] := by
          simp [tupleEncode, encodeTupleWord, List.reverse_cons, List.flatMap_append,
            List.append_assoc]
        rw [hte] at h'
        simpa [List.append_assoc] using h'
      · simp only [tupleDecodeStep, foldl_tupleDecodeStep_none] at h
        cases h
      · have h' := ih doneRev (true :: curRev) none h
        simpa [List.reverse_cons, List.flatMap_append, List.append_assoc] using h'

theorem tupleDecode_eq_some_iff {w : List Bool} {xs : List (List Bool)} :
    tupleDecode w = some xs ↔ w = tupleEncode xs := by
  constructor
  · intro h
    unfold tupleDecode at h
    cases hf : w.foldl tupleDecodeStep (some ([], [], none)) with
    | none => simp [hf] at h
    | some st =>
      rcases st with ⟨doneRev, _ | _, _ | _⟩
      · simp only [hf, Option.some.injEq] at h
        subst h
        simpa [tupleEncode] using foldl_tupleDecodeStep_sound w [] [] none doneRev hf
      all_goals simp [hf] at h
  · rintro rfl
    exact tupleDecode_tupleEncode xs

theorem tupleEncode_injective : Function.Injective tupleEncode := by
  intro xs ys h
  have hd := congrArg tupleDecode h
  rw [tupleDecode_tupleEncode, tupleDecode_tupleEncode] at hd
  exact Option.some.inj hd

/-- Encode a 2-tuple of binary words. -/
def pair2 (u v : List Bool) : List Bool := tupleEncode [u, v]

/-- Encode a 3-tuple of binary words. -/
def pair3 (u v w : List Bool) : List Bool := tupleEncode [u, v, w]

/-- Encode a 4-tuple of binary words. -/
def pair4 (u v w z : List Bool) : List Bool := tupleEncode [u, v, w, z]

theorem pair2_eq (u v : List Bool) : pair2 u v = tupleEncode [u, v] := by rfl

theorem pair3_eq (u v w : List Bool) : pair3 u v w = tupleEncode [u, v, w] := by rfl

theorem pair4_eq (u v w z : List Bool) : pair4 u v w z = tupleEncode [u, v, w, z] := by rfl

theorem length_pair2 (u v : List Bool) : (pair2 u v).length = 2 * (u.length + v.length + 2) := by
  simp [pair2, length_tupleEncode]

theorem length_pair3 (u v w : List Bool) :
    (pair3 u v w).length = 2 * (u.length + v.length + w.length + 3) := by
  simp only [pair3, length_tupleEncode, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_cons, List.length_nil]
  omega

theorem length_pair4 (u v w z : List Bool) :
    (pair4 u v w z).length = 2 * (u.length + v.length + w.length + z.length + 4) := by
  simp only [pair4, length_tupleEncode, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_cons, List.length_nil]
  omega

/-! ### Polynomial-time certificates for `tupleEncode` and `tupleDecode` -/

/-- Encoding for `TupleDecodeState`. -/
abbrev encTupleDecodeState : TupleDecodeState ↪ List Bool :=
  encOption (encPair (encList encBits) (encPair encBits (encOption encBool)))

private theorem computableInPolyTime_encodeTupleWord :
    ComputableInPolyTime encodeTupleWord encBits encBits := by
  have hdbl : ComputableInPolyTime (fun u : List Bool => u.flatMap (fun b => [b, b]))
      encBits encBits := by
    have hfold := ComputableInPolyTime.foldl' (encIn := encBits) (encA := encBool)
      (encB := encBits) (encL := encBits) (list := id) (init := fun _ => ([] : List Bool))
      (step := fun acc b => acc ++ [b, b])
      ComputableInPolyTime.id' (ComputableInPolyTime.const [])
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.fst encBits encBool)
        (ComputableInPolyTime.bitsAppend
          ((ComputableInPolyTime.of_eq (encIn := encBool) (encOut := encBits)
            (f := fun b => [b]) fun _ => rfl).comp (ComputableInPolyTime.snd encBits encBool))
          ((ComputableInPolyTime.of_eq (encIn := encBool) (encOut := encBits)
            (f := fun b => [b]) fun _ => rfl).comp (ComputableInPolyTime.snd encBits encBool))))
      (B := fun u => 2 * u.length) (by growth_poly) (by
        intro u i _
        have hlen : ∀ (l acc : List Bool),
            (l.foldl (fun acc b => acc ++ [b, b]) acc).length = acc.length + 2 * l.length := by
          intro l
          induction l with
          | nil => intro acc; simp
          | cons b l ih =>
            intro acc
            rw [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_cons,
              List.length_nil, List.length_cons]
            omega
        simp only [id_eq, encBits_apply, hlen, List.length_nil, List.length_take, zero_add]
        omega)
    refine hfold.of_enc_eq fun u => ?_
    have heq : ∀ (l acc : List Bool),
        l.foldl (fun acc b => acc ++ [b, b]) acc = acc ++ l.flatMap (fun b => [b, b]) := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons b l ih => intro acc; simp [ih, List.append_assoc]
    simp [heq]
  exact ComputableInPolyTime.bitsAppend hdbl (ComputableInPolyTime.const [false, true])

/-- `tupleEncode` is computable in polynomial time. -/
theorem computableInPolyTime_tupleEncode :
    ComputableInPolyTime tupleEncode (encList encBits) encBits := by
  have hmap : ComputableInPolyTime (fun xs : List (List Bool) => xs.map encodeTupleWord)
      (encList encBits) (encList encBits) :=
    ComputableInPolyTime.map computableInPolyTime_encodeTupleWord
  have hfold := ComputableInPolyTime.foldl' (encIn := encList encBits) (encA := encBits)
    (encB := encBits) (encL := encList encBits) (list := fun xs => xs.map encodeTupleWord)
    (init := fun _ => ([] : List Bool)) (step := fun acc w => acc ++ w)
    hmap (ComputableInPolyTime.const [])
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.fst encBits encBits)
      (ComputableInPolyTime.snd encBits encBits))
    (B := fun xs => 2 * (encList encBits xs).length + 2) (by growth_poly) (by
      intro xs i _
      have hlen : ∀ (l : List (List Bool)) (acc : List Bool),
          (l.foldl (· ++ ·) acc).length = acc.length + (l.map List.length).sum := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons u l ih =>
          intro acc
          rw [List.foldl_cons, ih, List.length_append, List.map_cons, List.sum_cons]
          omega
      simp only [encBits_apply, hlen, List.length_nil, zero_add]
      have htake : (((xs.map encodeTupleWord).take i).map List.length).sum ≤
          ((xs.map encodeTupleWord).map List.length).sum := by
        have hsplit := List.take_append_drop i (xs.map encodeTupleWord)
        have := congrArg (fun l => (l.map List.length).sum) hsplit
        simp only [List.map_append, List.sum_append] at this
        omega
      have hsum : ∀ ys : List (List Bool),
          ((ys.map encodeTupleWord).map List.length).sum ≤
            2 * (encList encBits ys).length + 2 := by
        intro ys
        induction ys with
        | nil => simp
        | cons u ys ih =>
          simp only [List.map_cons, List.sum_cons, length_encodeTupleWord, encList_cons,
            List.length_append, length_frame, encBits_apply] at ih ⊢
          omega
      exact htake.trans (hsum xs))
  refine hfold.of_enc_eq fun xs => ?_
  have heq : ∀ (l : List (List Bool)) (acc : List Bool),
      l.foldl (· ++ ·) acc = acc ++ l.flatten := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons u l ih => intro acc; simp [ih, List.append_assoc]
  rw [heq, List.nil_append]
  simp [tupleEncode, List.flatMap_def]

private theorem computableInPolyTime_tupleDecodeStep :
    ComputableInPolyTime (fun p : TupleDecodeState × Bool => tupleDecodeStep p.1 p.2)
      (encPair encTupleDecodeState encBool) encTupleDecodeState := by
  have hinner : ComputableInPolyTime
      (fun p : (List (List Bool) × List Bool × Option Bool) × Bool =>
        match p.1.2.2 with
        | none => some (p.1.1, p.1.2.1, some p.2)
        | some prev =>
          match prev, p.2 with
          | false, false => some (p.1.1, false :: p.1.2.1, none)
          | true, true => some (p.1.1, true :: p.1.2.1, none)
          | false, true => some (p.1.2.1.reverse :: p.1.1, [], none)
          | true, false => none)
      (encPair (encPair (encList encBits) (encPair encBits (encOption encBool))) encBool)
      encTupleDecodeState := by
    refine (ComputableInPolyTime.finite_cases
      (tag := fun p : (List (List Bool) × List Bool × Option Bool) × Bool => (p.1.2.2, p.2))
      (tagEncoding := encPair (encOption encBool) encBool)
      (branch := fun tb p =>
        match tb with
        | (none, b) => some (p.1.1, p.1.2.1, some b)
        | (some false, false) => some (p.1.1, false :: p.1.2.1, none)
        | (some true, true) => some (p.1.1, true :: p.1.2.1, none)
        | (some false, true) => some (p.1.2.1.reverse :: p.1.1, [], none)
        | (some true, false) => none)
      ((((ComputableInPolyTime.snd encBits (encOption encBool)).comp
        ((ComputableInPolyTime.snd (encList encBits) (encPair encBits (encOption encBool))).comp
          (ComputableInPolyTime.fst _ encBool))).prod
            (ComputableInPolyTime.snd _ encBool))) ?_).of_enc_eq
      (fun p => by rcases p with ⟨⟨_, _, _ | _ | _⟩, _ | _⟩ <;> rfl)
    rintro ⟨_ | _ | _, _ | _⟩
    · refine (ComputableInPolyTime.optionSome _).comp ?_
      have h1 : ComputableInPolyTime
          (fun p : (List (List Bool) × List Bool × Option Bool) × Bool =>
            (p.1.1, p.1.2.1, (some false : Option Bool)))
          (encPair (encPair (encList encBits) (encPair encBits (encOption encBool))) encBool)
          (encPair (encList encBits) (encPair encBits (encOption encBool))) := by fun_prop
      exact h1
    · refine (ComputableInPolyTime.optionSome _).comp ?_
      have h1 : ComputableInPolyTime
          (fun p : (List (List Bool) × List Bool × Option Bool) × Bool =>
            (p.1.1, p.1.2.1, (some true : Option Bool)))
          (encPair (encPair (encList encBits) (encPair encBits (encOption encBool))) encBool)
          (encPair (encList encBits) (encPair encBits (encOption encBool))) := by fun_prop
      exact h1
    · refine (ComputableInPolyTime.optionSome _).comp ?_
      have hcons : ComputableInPolyTime
          (fun p : (List (List Bool) × List Bool × Option Bool) × Bool => false :: p.1.2.1)
          (encPair (encPair (encList encBits) (encPair encBits (encOption encBool))) encBool)
          encBits :=
        ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [false]) (by fun_prop)
      have hpair : ComputableInPolyTime
          (fun p : (List (List Bool) × List Bool × Option Bool) × Bool =>
            (p.1.1, false :: p.1.2.1, (none : Option Bool)))
          (encPair (encPair (encList encBits) (encPair encBits (encOption encBool))) encBool)
          (encPair (encList encBits) (encPair encBits (encOption encBool))) :=
        (ComputableInPolyTime.fst _ _ |>.comp (ComputableInPolyTime.fst _ _)).prod
          (hcons.prod (ComputableInPolyTime.const none))
      exact hpair
    · refine (ComputableInPolyTime.optionSome _).comp ?_
      have hrev : ComputableInPolyTime
          (fun p : (List (List Bool) × List Bool × Option Bool) × Bool => p.1.2.1.reverse)
          (encPair (encPair (encList encBits) (encPair encBits (encOption encBool))) encBool)
          encBits := by
        have hbits : ComputableInPolyTime
            (fun p : (List (List Bool) × List Bool × Option Bool) × Bool => p.1.2.1)
            (encPair (encPair (encList encBits) (encPair encBits (encOption encBool))) encBool)
            encBits := by fun_prop
        exact (ComputableInPolyTime.listToBits.comp
          ((ComputableInPolyTime.listReverse encBool).comp
            (ComputableInPolyTime.bitsToList.comp hbits))).of_enc_eq fun p => by
              simp [Function.comp_def]
      have hcons : ComputableInPolyTime
          (fun p : (List (List Bool) × List Bool × Option Bool) × Bool => p.1.2.1.reverse :: p.1.1)
          (encPair (encPair (encList encBits) (encPair encBits (encOption encBool))) encBool)
          (encList encBits) :=
        (ComputableInPolyTime.cons encBits).comp
          (hrev.prod ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      exact hcons.prod ((ComputableInPolyTime.const []).prod (ComputableInPolyTime.const none))
    · exact ComputableInPolyTime.const none
    · refine (ComputableInPolyTime.optionSome _).comp ?_
      have hcons : ComputableInPolyTime
          (fun p : (List (List Bool) × List Bool × Option Bool) × Bool => true :: p.1.2.1)
          (encPair (encPair (encList encBits) (encPair encBits (encOption encBool))) encBool)
          encBits :=
        ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) (by fun_prop)
      exact ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (hcons.prod (ComputableInPolyTime.const none))
  refine (ComputableInPolyTime.optionElimWithInput
    (value := fun p : TupleDecodeState × Bool => p.1)
    (fallback := fun _ => (none : TupleDecodeState))
    (body := fun p inner =>
      match inner.2.2 with
      | none => some (inner.1, inner.2.1, some p.2)
      | some prev =>
        match prev, p.2 with
        | false, false => some (inner.1, false :: inner.2.1, none)
        | true, true => some (inner.1, true :: inner.2.1, none)
        | false, true => some (inner.2.1.reverse :: inner.1, [], none)
        | true, false => none)
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.const none)
    (hinner.comp ((ComputableInPolyTime.snd _ _).prod
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))).of_enc_eq
    fun p => ?_
  rcases p with ⟨_ | ⟨doneRev, curRev, _ | _ | _⟩, _ | _⟩ <;> rfl

private def tupleStateWeight : TupleDecodeState → ℕ
  | none => 0
  | some (doneRev, curRev, pend) =>
    2 * ((doneRev.map List.length).sum + doneRev.length + curRev.length) +
      if pend.isSome then 1 else 0

private theorem tupleStateWeight_step (st : TupleDecodeState) (b : Bool) :
    tupleStateWeight (tupleDecodeStep st b) ≤ tupleStateWeight st + 1 := by
  rcases st with _ | ⟨doneRev, curRev, _ | _ | _⟩ <;> cases b <;>
    simp [tupleDecodeStep, tupleStateWeight] <;> omega

private theorem length_encTupleDecodeState_le (st : TupleDecodeState) :
    (encTupleDecodeState st).length ≤ 6 * tupleStateWeight st + 20 := by
  rcases st with _ | ⟨doneRev, curRev, pend⟩
  · simp [encTupleDecodeState, tupleStateWeight]
  · have hdone : (encList encBits doneRev).length ≤
        2 * (doneRev.map List.length).sum + doneRev.length := by
      induction doneRev with
      | nil => simp
      | cons u l ih =>
        simp only [encList_cons, List.length_append, length_frame, encBits_apply,
          List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
        omega
    have hpend : (encOption encBool pend).length ≤ 2 := by cases pend <;> simp
    simp only [encTupleDecodeState, encOption_some, List.length_cons, length_encPair,
      encBits_apply, tupleStateWeight]
    omega

/-- `tupleDecode` is computable in polynomial time. -/
theorem computableInPolyTime_tupleDecode :
    ComputableInPolyTime tupleDecode encBits (encOption (encList encBits)) := by
  have hfold : ComputableInPolyTime
      (fun w : List Bool => w.foldl tupleDecodeStep (some ([], [], none)))
      encBits encTupleDecodeState := by
    refine ComputableInPolyTime.foldl' (encIn := encBits) (encA := encBool)
      (encB := encTupleDecodeState) (encL := encBits) (list := id)
      (init := fun _ => some ([], [], none)) (step := tupleDecodeStep)
      ComputableInPolyTime.id' (ComputableInPolyTime.const _)
      computableInPolyTime_tupleDecodeStep
      (B := fun w => 6 * w.length + 20) (by growth_poly) (by
        intro w i _
        have hwt : ∀ (l : List Bool) (st : TupleDecodeState),
            tupleStateWeight (l.foldl tupleDecodeStep st) ≤ tupleStateWeight st + l.length := by
          intro l
          induction l with
          | nil => intro st; simp
          | cons b l ih =>
            intro st
            have h1 := ih (tupleDecodeStep st b)
            have h2 := tupleStateWeight_step st b
            simp only [List.foldl_cons, List.length_cons]
            omega
        have h1 := length_encTupleDecodeState_le
          ((w.take i).foldl tupleDecodeStep (some ([], [], none)))
        have h2 := hwt (w.take i) (some ([], [], none))
        have h0 : tupleStateWeight (some ([], [], none)) = 0 := rfl
        rw [h0, zero_add, List.length_take] at h2
        simp only [id_eq]
        omega)
  have hfin : ComputableInPolyTime
      (fun st : TupleDecodeState =>
        match st with
        | some (doneRev, [], none) => some doneRev.reverse
        | _ => none)
      encTupleDecodeState (encOption (encList encBits)) := by
    let getInner : TupleDecodeState → List (List Bool) × List Bool × Option Bool :=
      fun st => st.getD ([], [], none)
    have hget : ComputableInPolyTime getInner encTupleDecodeState
        (encPair (encList encBits) (encPair encBits (encOption encBool))) :=
      ComputableInPolyTime.optionGetDWithInput ComputableInPolyTime.id'
        (ComputableInPolyTime.const ([], [], none))
    have hcond : ComputableInPolyTime
        (fun st : TupleDecodeState =>
          st.isSome && (getInner st).2.1.isEmpty && (getInner st).2.2.isNone)
        encTupleDecodeState encBool := by
      have h1 : ComputableInPolyTime (fun st : TupleDecodeState => st.isSome)
          encTupleDecodeState encBool :=
        ComputableInPolyTime.optionIsSome ComputableInPolyTime.id'
      have h2 : ComputableInPolyTime (fun st : TupleDecodeState => (getInner st).2.1.isEmpty)
          encTupleDecodeState encBool :=
        ComputableInPolyTime.bitsIsEmpty.comp
          ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hget))
      have h3 : ComputableInPolyTime (fun st : TupleDecodeState => (getInner st).2.2.isNone)
          encTupleDecodeState encBool :=
        (ComputableInPolyTime.of_finite Option.isNone).comp
          ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hget))
      exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3
    have hrev : ComputableInPolyTime
        (fun st : TupleDecodeState => some (getInner st).1.reverse)
        encTupleDecodeState (encOption (encList encBits)) :=
      (ComputableInPolyTime.optionSome _).comp
        ((ComputableInPolyTime.listReverse encBits).comp
          ((ComputableInPolyTime.fst _ _).comp hget))
    refine (ComputableInPolyTime.ite hcond hrev (ComputableInPolyTime.const none)).of_enc_eq
      fun st => ?_
    rcases st with _ | ⟨doneRev, _ | ⟨b, t⟩, _ | _⟩ <;> simp [getInner]
  exact hfin.comp hfold

/-! ### Capped unary arithmetic and prime-power testing -/

/-- Capped unary exponentiation: computes `min cap (base ^ exp)` without exceeding `cap`. -/
def cappedPow (cap base exp : ℕ) : ℕ :=
  (fun acc => min cap (acc * base))^[exp] (min cap 1)

theorem cappedPow_eq (cap base exp : ℕ) : cappedPow cap base exp = min cap (base ^ exp) := by
  unfold cappedPow
  induction exp with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    rcases le_total cap (base ^ k) with h | h
    · rw [min_eq_left h]
      rcases eq_or_ne base 0 with rfl | hb
      · simp
      · have h1 : 1 ≤ base := Nat.pos_of_ne_zero hb
        have h2 : cap ≤ cap * base := Nat.le_mul_of_pos_right cap h1
        have h3 : cap ≤ base ^ k * base := h.trans (Nat.le_mul_of_pos_right _ h1)
        rw [min_eq_left h2, min_eq_left h3]
    · rw [min_eq_right h]

/-- `cappedPow` is computable in polynomial time when `cap`, `base`, and `exp` are unary. -/
theorem computableInPolyTime_cappedPow :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => cappedPow p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => min p.1.1.1 (p.2 * p.1.1.2))
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
    fun_prop
  have hit := ComputableInPolyTime.iterateWith
    (encIn := encPair (encPair encUnary encUnary) encUnary)
    (encState := encUnary) (encPar := encPair (encPair encUnary encUnary) encUnary)
    (par := id) (count := fun p => p.2) (init := fun p => min p.1.1 1)
    (step := fun p acc => min p.1.1 (acc * p.1.2))
    ComputableInPolyTime.id' (ComputableInPolyTime.snd _ _)
    (by fun_prop) hstep
    (bound := fun p => p.1.1) (by
      refine (ComputableInPolyTime.fst encUnary encUnary |>.comp
        (ComputableInPolyTime.fst _ _)).polyBounded)
    (by
      intro p i _
      have hle : ∀ k, ((fun acc => min p.1.1 (acc * p.1.2))^[k] (min p.1.1 1)) ≤ p.1.1 := by
        intro k
        cases k with
        | zero => exact Nat.min_le_left _ _
        | succ k => rw [Function.iterate_succ_apply']; exact Nat.min_le_left _ _
      simpa [encUnary_apply] using hle i)
  exact hit

/-- Check in unary polynomial time whether `n` is a positive power `p ^ k` (`k ≥ 1`) of a fixed
`p ≥ 2`. -/
def isPrimePow (p n : ℕ) : Bool :=
  ((fun st : ℕ × Bool => (min (n + 1) (st.1 * p), st.2 || decide (st.1 = n)))^[n]
    (min (n + 1) p, false)).2

private theorem isPrimePow_iter {p n : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    (fun st : ℕ × Bool => (min (n + 1) (st.1 * p), st.2 || decide (st.1 = n)))^[k]
      (min (n + 1) p, false) =
      (min (n + 1) (p ^ (k + 1)), decide (∃ j < k, p ^ (j + 1) = n)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    refine Prod.ext ?_ ?_
    · dsimp only
      rcases le_total (n + 1) (p ^ (k + 1)) with h | h
      · rw [min_eq_left h]
        have h1 : n + 1 ≤ (n + 1) * p := Nat.le_mul_of_pos_right _ (by omega)
        have h2 : n + 1 ≤ p ^ (k + 1 + 1) := by
          rw [pow_succ]; exact h.trans (Nat.le_mul_of_pos_right _ (by omega))
        rw [min_eq_left h1, min_eq_left h2]
      · rw [min_eq_right h, ← pow_succ]
    · dsimp only
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨j, hj, hjp⟩ | heq)
        · exact ⟨j, Nat.lt_succ_of_lt hj, hjp⟩
        · have hle : p ^ (k + 1) ≤ n := by omega
          have heq' : p ^ (k + 1) = n := by
            rw [min_eq_right (by omega)] at heq
            exact heq
          exact ⟨k, Nat.lt_succ_self k, heq'⟩
      · rintro ⟨j, hj, hjp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact Or.inl ⟨j, hlt, hjp⟩
        · right
          rw [min_eq_right (by omega)]
          exact hjp

theorem isPrimePow_eq_true_iff {p n : ℕ} (hp : 2 ≤ p) :
    isPrimePow p n = true ↔ ∃ k : ℕ, 1 ≤ k ∧ n = p ^ k := by
  unfold isPrimePow
  rw [isPrimePow_iter hp n, decide_eq_true_eq]
  constructor
  · rintro ⟨j, _, hjp⟩
    exact ⟨j + 1, by omega, hjp.symm⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k - 1, ?_, by rw [Nat.sub_add_cancel hk]⟩
    have hlt : k < 2 ^ k := Nat.lt_two_pow_self
    have hle : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp k
    omega

/-- For any fixed `p`, `isPrimePow p` is computable in polynomial time on unary input. -/
theorem computableInPolyTime_isPrimePow (p : ℕ) :
    ComputableInPolyTime (isPrimePow p) encUnary encBool := by
  have hstep : ComputableInPolyTime
      (fun q : ℕ × (ℕ × Bool) => (min (q.1 + 1) (q.2.1 * p), q.2.2 || decide (q.2.1 = q.1)))
      (encPair encUnary (encPair encUnary encBool)) (encPair encUnary encBool) := by
    have h1 : ComputableInPolyTime
        (fun q : ℕ × (ℕ × Bool) => min (q.1 + 1) (q.2.1 * p))
        (encPair encUnary (encPair encUnary encBool)) encUnary := by fun_prop
    have h2 : ComputableInPolyTime
        (fun q : ℕ × (ℕ × Bool) => q.2.2 || decide (q.2.1 = q.1))
        (encPair encUnary (encPair encUnary encBool)) encBool := by
      have hb : ComputableInPolyTime
          (fun q : ℕ × (ℕ × Bool) => q.2.2)
          (encPair encUnary (encPair encUnary encBool)) encBool :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
      have heq : ComputableInPolyTime
          (fun q : ℕ × (ℕ × Bool) => q.2.1 == q.1)
          (encPair encUnary (encPair encUnary encBool)) encBool := by fun_prop
      exact (ComputableInPolyTime.bool_or' hb heq).of_enc_eq fun q => by
        by_cases h : q.2.1 = q.1 <;> simp [h]
    exact h1.prod h2
  have hinit : ComputableInPolyTime (fun n : ℕ => (min (n + 1) p, false))
      encUnary (encPair encUnary encBool) := by
    have hmin : ComputableInPolyTime (fun n : ℕ => min (n + 1) p) encUnary encUnary := by fun_prop
    exact hmin.prod (ComputableInPolyTime.const false)
  have hit := ComputableInPolyTime.iterateWith
    (encIn := encUnary) (encState := encPair encUnary encBool) (encPar := encUnary)
    (par := id) (count := id) (init := fun n => (min (n + 1) p, false))
    (step := fun n st => (min (n + 1) (st.1 * p), st.2 || decide (st.1 = n)))
    ComputableInPolyTime.id' ComputableInPolyTime.id' hinit hstep
    (bound := fun n => 2 * (n + 1) + 4) (by growth_poly) (by
      intro n i _
      have hle : ∀ k, ((fun st : ℕ × Bool =>
          (min (n + 1) (st.1 * p), st.2 || decide (st.1 = n)))^[k]
          (min (n + 1) p, false)).1 ≤ n + 1 := by
        intro k
        cases k with
        | zero => exact Nat.min_le_left _ _
        | succ k =>
          rw [Function.iterate_succ_apply']
          exact Nat.min_le_left _ _
      simp only [id_eq, length_encPair, encUnary_apply, List.length_replicate, encBool_apply,
        List.length_singleton]
      have := hle i
      omega)
  exact (ComputableInPolyTime.snd encUnary encBool).comp hit

/-! ### Odd prime classes `ℙ₁` and `ℙ₃` and prime-power uniqueness -/

/-- The set `ℙ₁` of primes congruent to `1 (mod 4)`. -/
def IsPrimeMod4One (q : ℕ) : Prop := Nat.Prime q ∧ q % 4 = 1

/-- The set `ℙ₃` of primes congruent to `3 (mod 4)`. -/
def IsPrimeMod4Three (p : ℕ) : Prop := Nat.Prime p ∧ p % 4 = 3

theorem IsPrimeMod4One.prime {q : ℕ} (hq : IsPrimeMod4One q) : Nat.Prime q := hq.1

theorem IsPrimeMod4One.mod_four {q : ℕ} (hq : IsPrimeMod4One q) : q % 4 = 1 := hq.2

theorem IsPrimeMod4Three.prime {p : ℕ} (hp : IsPrimeMod4Three p) : Nat.Prime p := hp.1

theorem IsPrimeMod4Three.mod_four {p : ℕ} (hp : IsPrimeMod4Three p) : p % 4 = 3 := hp.2

theorem IsPrimeMod4One.odd {q : ℕ} (hq : IsPrimeMod4One q) : Odd q := by
  rw [Nat.odd_iff]; have := hq.2; omega

theorem IsPrimeMod4Three.odd {p : ℕ} (hp : IsPrimeMod4Three p) : Odd p := by
  rw [Nat.odd_iff]; have := hp.2; omega

theorem IsPrimeMod4One.ge_three {q : ℕ} (hq : IsPrimeMod4One q) : 3 ≤ q := by
  have h1 := hq.1.two_le; have h2 := hq.2; omega

theorem IsPrimeMod4Three.ge_three {p : ℕ} (hp : IsPrimeMod4Three p) : 3 ≤ p := by
  have h1 := hp.1.two_le; have h2 := hp.2; omega

theorem IsPrimeMod4One.ne_mod4Three {q p : ℕ} (hq : IsPrimeMod4One q) (hp : IsPrimeMod4Three p) :
    q ≠ p := by
  intro h; subst h; have := hq.2; have := hp.2; omega

/-- There are arbitrarily large primes `p ≡ 3 (mod 4)`. -/
theorem exists_prime_mod4_three_gt (N : ℕ) : ∃ p > N, IsPrimeMod4Three p := by
  set M := 4 * (N + 1).factorial - 1 with hM_def
  have hfac : 1 ≤ (N + 1).factorial := Nat.factorial_pos (N + 1)
  have hMmod : M % 4 = 3 := by omega
  have hMgt : 1 < M := by omega
  -- Some prime factor of `M` must be `≡ 3 (mod 4)` (otherwise all prime factors are `≡ 1 (mod 4)`).
  have haux : ∀ m : ℕ, m % 4 = 3 → ∃ p, Nat.Prime p ∧ p ∣ m ∧ p % 4 = 3 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      have hm1 : 1 < m := by omega
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hpodd : p % 2 = 1 := by
        by_contra h2
        have hpeven : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
        have : 2 ∣ m := hpeven.trans hpm
        omega
      have hpmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hpmod with hp1 | hp3
      · obtain ⟨k, rfl⟩ := hpm
        have hkpos : 0 < k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; simp at hm
        have hklt : k < p * k := by
          have := hp.one_lt
          nlinarith
        have hkmod : k % 4 = 3 := by
          have : (p * k) % 4 = ((p % 4) * (k % 4)) % 4 := Nat.mul_mod p k 4
          rw [hp1, one_mul] at this
          omega
        obtain ⟨q, hq, hqk, hq3⟩ := ih k hklt hkmod
        exact ⟨q, hq, dvd_mul_of_dvd_right hqk p, hq3⟩
      · exact ⟨p, hp, hpm, hp3⟩
  obtain ⟨p, hp, hpM, hp3⟩ := haux M hMmod
  refine ⟨p, ?_, hp, hp3⟩
  by_contra hle
  have hple : p ≤ N + 1 := by omega
  have hpfac : p ∣ (N + 1).factorial := Nat.Prime.dvd_factorial hp |>.mpr hple
  have hp4fac : p ∣ 4 * (N + 1).factorial := dvd_mul_of_dvd_right hpfac 4
  have hp1 : p ∣ 1 := by
    have hsub : 4 * (N + 1).factorial - M = 1 := by omega
    rw [← hsub]
    exact Nat.dvd_sub hp4fac hpM
  exact hp.not_dvd_one hp1

/-- There are arbitrarily large primes `q ≡ 1 (mod 4)`. -/
theorem exists_prime_mod4_one_gt (N : ℕ) : ∃ q > N, IsPrimeMod4One q := by
  set a := 2 * (N + 1).factorial with ha_def
  set M := a ^ 2 + 1 with hM_def
  have hfac : 1 ≤ (N + 1).factorial := Nat.factorial_pos (N + 1)
  have hMgt : 1 < M := by
    have : 2 ≤ a := by omega
    nlinarith
  obtain ⟨q, hq, hqM⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
  have hqgt : N < q := by
    by_contra hle
    have hqle : q ≤ N + 1 := by omega
    have hqfac : q ∣ (N + 1).factorial := Nat.Prime.dvd_factorial hq |>.mpr hqle
    have hqa : q ∣ a := dvd_mul_of_dvd_right hqfac 2
    have hqa2 : q ∣ a ^ 2 := dvd_pow hqa (by omega)
    have hq1 : q ∣ 1 := (Nat.dvd_add_right hqa2).mp hqM
    exact hq.not_dvd_one hq1
  have hqne2 : q ≠ 2 := by
    intro h2; subst h2
    have hae : 2 ∣ a := dvd_mul_right 2 _
    have ha2e : 2 ∣ a ^ 2 := dvd_pow hae (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_right ha2e).mp hqM
    omega
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have hsq : IsSquare (-1 : ZMod q) := by
    refine ⟨(a : ZMod q), ?_⟩
    have h0 : ((a ^ 2 + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqM
    push_cast at h0
    have h1 : (a : ZMod q) * (a : ZMod q) + 1 = 0 := by simpa only [sq] using h0
    exact (eq_neg_of_add_eq_zero_left h1).symm
  have hmod : q % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hsq
  have hqodd : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left hqne2
  exact ⟨q, hqgt, hq, by omega⟩

/-- Prime-power uniqueness: if `p ^ k = q ^ m` with `p, q` prime and `k ≥ 1`, then `p = q`
and `k = m`. -/
theorem prime_pow_eq_iff {p q k m : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hk : 1 ≤ k) (h : p ^ k = q ^ m) : p = q ∧ k = m := by
  have hdvd : p ∣ q ^ m := h ▸ dvd_pow_self p (by omega)
  have hpq : p ∣ q := hp.dvd_of_dvd_pow hdvd
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
  subst heq
  exact ⟨rfl, Nat.pow_right_injective hp.two_le h⟩

end Papers.lipics_mfcs_2019_47
