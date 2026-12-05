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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.List
public import Papers.lipics_icalp_2019_96.Defs

import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sampling, Oracle Combinators, and NP Threshold Queries

Shared algorithmic, probabilistic, and `NP^A` query-building infrastructure used across the
amplification theorems for two-sided, one-sided, and zero-sided error.

## Main definitions

* `Papers.«lipics-icalp-2019-96».padNP`: prefix-tagged copy of an oracle language with `[false]`
  guaranteed outside the language, used to eliminate constant truth tables.
* `Papers.«lipics-icalp-2019-96».elimConstPlanBool` and `elimConstPlanOpt`: normalize single-query
  plans so that no constant truth table appears.
* `Papers.«lipics-icalp-2019-96».thresholdNP`: the `NP^A` threshold-counting language of pairs
  `(zs, t)` where at least `t` strings in `zs` belong to `L'`.
* `Papers.«lipics-icalp-2019-96».taggedUnionNP`: tagged disjoint union of two `NP^A` languages.
* `Papers.«lipics-icalp-2019-96».sampleMod`: polynomial-time modulo sampling from a bit string.

## Main results

* `Papers.«lipics-icalp-2019-96».ComputableInPolyTimeWithOracle.cond` and `.mapListWithInput`:
  branching and list traversal for deterministic polynomial-time oracle computations.
* `Papers.«lipics-icalp-2019-96».thresholdNP_mem_NPWithOracle`: threshold counting over an `NP^A`
  oracle remains in `NP^A`.
* `Papers.«lipics-icalp-2019-96».card_filter_block_abs_sub_ge`: Hoeffding concentration for
  independent fixed-width blocks of a random tape.
* `Papers.«lipics-icalp-2019-96».card_filter_block_all_not_le`: exponential decay of the
  zero-hit probability over independent random blocks.
* `Papers.«lipics-icalp-2019-96».card_filter_sampleMod_good_ge`: near-uniform distribution of
  `sampleMod K` on `BitString t`, together with exact counts for `K = 3`.
-/

public section

namespace Papers.lipics_icalp_2019_96

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators

/-! ### Oracle Polynomial-Time Combinators -/

/-- Monotonicity of polynomial evaluation on `ℕ`. -/
theorem poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

/-- Branching on a polynomial-time Boolean condition preserves `ComputableInPolyTimeWithOracle`. -/
theorem ComputableInPolyTimeWithOracle.cond {α β : Type} {A : Set (List Bool)}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {c : α → Bool} {f g : α → β}
    (hc : ComputableInPolyTime c encIn encBool)
    (hf : ComputableInPolyTimeWithOracle A f encIn encOut)
    (hg : ComputableInPolyTimeWithOracle A g encIn encOut) :
    ComputableInPolyTimeWithOracle A (fun a => if c a then f a else g a) encIn encOut := by
  obtain ⟨pf, hpf, heqf⟩ := hf
  obtain ⟨pg, hpg, heqg⟩ := hg
  refine ⟨fun a => if c a then pf a else pg a, ?_, fun a => ?_⟩
  · have hcond := IsOraclePPTOn.cond hc hpf hpg
    convert hcond using 1
    funext a
    dsimp only
    cases c a <;> rfl
  · cases h : c a <;> simp [h, heqf, heqg]

private theorem runWith_interpret_query_pure {β : Type} (A : Set (List Bool))
    (p : WordQueryComp Unit β) :
    ProbOracleComp.runWith
      (fun q (_ : Unit) => PMF.pure (languageOracle A q, ()))
      (OracleComp.interpret ProbOracleComp.query p) () =
      PMF.pure (OracleComp.interpret (m := Id) (languageOracle A) p, ()) := by
  rw [ProbOracleComp.runWith_interpret]
  induction p using OracleComp.induction with
  | pure x =>
    simp only [OracleComp.runWith_pure, OracleComp.interpret_pure]
    rfl
  | query_bind q cont ih =>
    let step : WordQueryComp Unit β := OracleComp.query q >>= cont
    change OracleComp.runWith _ step () =
      PMF.pure (OracleComp.interpret (m := Id) (languageOracle A) step, ())
    dsimp only [step]
    rw [OracleComp.runWith_bind, OracleComp.runWith_query, ProbOracleComp.runWith_query,
      PMF.pure_bind, OracleComp.interpret_bind, OracleComp.interpret_query]
    exact ih (languageOracle A q)

/-- Every `ComputableInPolyTimeWithOracle` function has polynomially bounded encoded output length
over all possible oracle replies of its underlying strict oracle PPT program. -/
theorem ComputableInPolyTimeWithOracle.exists_output_length_bound {α β : Type}
    {A : Set (List Bool)} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
    (hf : ComputableInPolyTimeWithOracle A f encIn encOut) :
    ∃ c d : ℕ, ∀ a, (encOut (f a)).length ≤ c * ((encIn a).length + 1) ^ d := by
  obtain ⟨prog, hprog, heq⟩ := hf
  obtain ⟨c, d, hlen⟩ := hprog.length_le
  refine ⟨c, d, fun a => ?_⟩
  have hmem : (f a, ()) ∈ (ProbOracleComp.runWith
      (fun q (_ : Unit) => PMF.pure (languageOracle A q, ()))
      (OracleComp.interpret ProbOracleComp.query (prog a)) ()).support := by
    rw [runWith_interpret_query_pure A (prog a), heq a]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  exact hlen a Unit (fun q _ => PMF.pure (languageOracle A q, ())) () () (f a) hmem

private theorem interpret_mapM {Item Result : Type}
    (f : Item → WordQueryComp Unit Result) (xs : List Item) :
    OracleComp.interpret ProbOracleComp.query (xs.mapM f) =
      xs.mapM (fun x => OracleComp.interpret ProbOracleComp.query (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, OracleComp.interpret_bind, OracleComp.interpret_pure, ih]

private theorem interpret_languageOracle_mapM {Item Result : Type} (A : Set (List Bool))
    (f : Item → WordQueryComp Unit Result) (g : Item → Result) (xs : List Item)
    (hxs : ∀ x ∈ xs, OracleComp.interpret (m := Id) (languageOracle A) (f x) = g x) :
    OracleComp.interpret (m := Id) (languageOracle A) (xs.mapM f) = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, List.map_cons, OracleComp.interpret_bind, OracleComp.interpret_pure]
    change (OracleComp.interpret (m := Id) (languageOracle A) (f x)) ::
      OracleComp.interpret (m := Id) (languageOracle A) (xs.mapM f) = g x :: xs.map g
    rw [hxs x List.mem_cons_self, ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))]

/-- Traversing a polynomial-time list with an `A`-oracle polynomial-time computation that may also
read the original input remains `ComputableInPolyTimeWithOracle A`. -/
theorem ComputableInPolyTimeWithOracle.mapListWithInput {α Item Result : Type}
    {A : Set (List Bool)} {encIn : α ↪ List Bool} {encItem : Item ↪ List Bool}
    {encOut : Result ↪ List Bool} (fallbackItem : Item) (fallbackOut : Result)
    {list : α → List Item} {f : α → Item → Result}
    (hlist : ComputableInPolyTime list encIn (encList encItem))
    (hf : ComputableInPolyTimeWithOracle A (fun p : α × Item => f p.1 p.2)
      (encPair encIn encItem) encOut) :
    ComputableInPolyTimeWithOracle A (fun a => (list a).map (f a)) encIn (encList encOut) := by
  obtain ⟨prog, hprog, heq⟩ := hf
  obtain ⟨c, d, hlen⟩ := hprog.length_le
  let maxLen : α → ℕ := fun a => (encList encItem (list a)).length
  have hmaxLen : ComputableInPolyTime maxLen encIn encUnary :=
    (ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.of_eq (encIn := encList encItem) (encOut := encBits) fun _ => rfl)).comp
      hlist
  have hEncItemLen : ComputableInPolyTime (fun x : Item => (encItem x).length) encItem encUnary :=
    ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.of_eq (encIn := encItem) (encOut := encBits) fun _ => rfl)
  have hEncInLen : ComputableInPolyTime (fun a : α => (encIn a).length) encIn encUnary :=
    ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.of_eq (encIn := encIn) (encOut := encBits) fun _ => rfl)
  let guard : α × Item → Bool := fun p => decide ((encItem p.2).length ≤ maxLen p.1)
  have hguard : ComputableInPolyTime guard (encPair encIn encItem) encBool := by
    have h1 : ComputableInPolyTime (fun p : α × Item => (encItem p.2).length)
        (encPair encIn encItem) encUnary :=
      hEncItemLen.comp (ComputableInPolyTime.snd encIn encItem)
    have h2 : ComputableInPolyTime (fun p : α × Item => maxLen p.1)
        (encPair encIn encItem) encUnary :=
      hmaxLen.comp (ComputableInPolyTime.fst encIn encItem)
    exact ComputableInPolyTime.unary_le.comp (h1.prod h2)
  let gatedQuery : α → Item → WordQueryComp Unit Result := fun a x =>
    if guard (a, x) then prog (a, x) else pure fallbackOut
  let gatedProg : α → Item → WordOracleComp Unit Result := fun a x =>
    OracleComp.interpret ProbOracleComp.query (gatedQuery a x)
  have hgated : IsOraclePPTOn (encPair encIn encItem) encOut (Function.uncurry gatedProg) := by
    have hcond := IsOraclePPTOn.cond hguard hprog
      ((ComputableInPolyTime.const (encIn := encPair encIn encItem) (encOut := encOut)
        fallbackOut).isOraclePPTOn)
    convert hcond using 1
    funext ⟨a, x⟩
    simp only [Function.uncurry, gatedProg, gatedQuery]
    cases guard (a, x) <;> simp [OracleComp.interpret]
  let bound : α → ℕ := fun a =>
    max (encOut fallbackOut).length
      (c * (2 * (encIn a).length + maxLen a + 2) ^ d)
  have hbound : ComputableInPolyTime bound encIn encUnary := by
    have hinner : ComputableInPolyTime (fun a : α => 2 * (encIn a).length + maxLen a + 2)
        encIn encUnary := by
      have h2 : ComputableInPolyTime (fun a : α => 2 * (encIn a).length) encIn encUnary :=
        ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hEncInLen
      exact ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' h2 hmaxLen) (ComputableInPolyTime.const 2)
    have hpow : ComputableInPolyTime
        (fun a : α => c * (2 * (encIn a).length + maxLen a + 2) ^ d) encIn encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const c)
        ((ComputableInPolyTime.unary_pow d).comp hinner)
    exact ComputableInPolyTime.unary_max.comp
      ((ComputableInPolyTime.const (encOut fallbackOut).length).prod hpow)
  have houtput : ∀ a x r, r ∈ OracleComp.support (gatedProg a x) →
      (encOut r).length ≤ bound a := by
    intro a x r hr
    by_cases hgx : guard (a, x) = true
    · simp only [gatedProg, gatedQuery, hgx, ↓reduceIte] at hr
      obtain ⟨State, oracle, s, s', hsup⟩ := ProbOracleComp.mem_support_iff_exists.mp hr
      rw [← ProbOracleComp.runWith_eq_run_interpret] at hsup
      have hrle := hlen (a, x) State oracle s s' r hsup
      have hxle : (encItem x).length ≤ maxLen a := of_decide_eq_true hgx
      have hpair : (encPair encIn encItem (a, x)).length + 1 ≤
          2 * (encIn a).length + maxLen a + 2 := by
        simp only [length_encPair]
        omega
      have hstep : c * ((encPair encIn encItem (a, x)).length + 1) ^ d ≤
          c * (2 * (encIn a).length + maxLen a + 2) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hpair d)
      exact (hrle.trans hstep).trans (le_max_right _ _)
    · simp only [gatedProg, gatedQuery, hgx, Bool.false_eq_true, ↓reduceIte,
        OracleComp.interpret_pure] at hr
      have hr' : r = fallbackOut := OracleComp.eq_of_mem_supportWith_pure hr
      subst hr'
      exact le_max_left _ _
  have hmapM : IsOraclePPTOn encIn (encList encOut) (fun a => (list a).mapM (gatedProg a)) :=
    IsOraclePPTOn.mapM_with_of_bounded_output fallbackItem hlist hgated hbound houtput
  refine ⟨fun a => (list a).mapM (gatedQuery a), ?_, fun a => ?_⟩
  · convert hmapM using 1
    funext a
    exact interpret_mapM (gatedQuery a) (list a)
  · refine interpret_languageOracle_mapM A (gatedQuery a) (f a) (list a) fun x hx => ?_
    have hgx : guard (a, x) = true := decide_eq_true (length_le_encList_of_mem encItem hx)
    simp only [gatedQuery, hgx, ↓reduceIte]
    exact heq (a, x)

/-! ### Lifting Decodable Languages into `NP^A` -/

/-- Any language in `NPWithOracle A enc` whose encoding admits a polynomial-time total `Decoder`
pulls back to a raw bit-string language in `NPWithOracle A encBits`. -/
theorem mem_NPWithOracle_of_decoder {α : Type} {enc : α ↪ List Bool} (D : Decoder enc)
    {A : Set (List Bool)} {S : Set α} (hS : S ∈ NPWithOracle A enc) :
    {w : List Bool | D.decode w ∈ S} ∈ NPWithOracle A encBits :=
  PolyTimeReducible.mem_NPWithOracle
    (show PolyTimeReducible encBits enc {w | D.decode w ∈ S} S from
      ⟨D.decode, D.computableInPolyTime, fun _ => Iff.rfl⟩)
    hS

/-- Tagged disjoint union of two languages: `false :: w` queries `L₁`, `true :: w` queries `L₂`. -/
def taggedUnionNP (L₁ L₂ : Set (List Bool)) : Set (List Bool) :=
  {w | match w with
    | [] => False
    | false :: z => z ∈ L₁
    | true :: z => z ∈ L₂}

/-- `false :: z ∈ taggedUnionNP L₁ L₂ ↔ z ∈ L₁`. -/
@[simp]
theorem mem_taggedUnionNP_false (L₁ L₂ : Set (List Bool)) (z : List Bool) :
    (false :: z) ∈ taggedUnionNP L₁ L₂ ↔ z ∈ L₁ := Iff.rfl

/-- `true :: z ∈ taggedUnionNP L₁ L₂ ↔ z ∈ L₂`. -/
@[simp]
theorem mem_taggedUnionNP_true (L₁ L₂ : Set (List Bool)) (z : List Bool) :
    (true :: z) ∈ taggedUnionNP L₁ L₂ ↔ z ∈ L₂ := Iff.rfl

/-- The tagged disjoint union of two `NP^A` languages lies in `NP^A`. -/
theorem taggedUnionNP_mem_NPWithOracle {A L₁ L₂ : Set (List Bool)}
    (h₁ : L₁ ∈ NPWithOracle A encBits) (h₂ : L₂ ∈ NPWithOracle A encBits) :
    taggedUnionNP L₁ L₂ ∈ NPWithOracle A encBits := by
  obtain ⟨p₁, V₁, hV₁, hL₁⟩ := h₁
  obtain ⟨p₂, V₂, hV₂, hL₂⟩ := h₂
  let p : Polynomial ℕ := p₁ + p₂
  let V : List Bool × List Bool → Bool := fun pw =>
    match pw.1 with
    | [] => false
    | false :: z => V₁ (z, pw.2.take (p₁.eval z.length))
    | true :: z => V₂ (z, pw.2.take (p₂.eval z.length))
  have hV : ComputableInPolyTimeWithOracle A V (encPair encBits encBits) encBool := by
    have hne : ComputableInPolyTime (fun pw : List Bool × List Bool => !pw.1.isEmpty)
        (encPair encBits encBits) encBool := by
      fun_prop
    have htag : ComputableInPolyTime (fun pw : List Bool × List Bool => pw.1.headD false)
        (encPair encBits encBits) encBool := by
      fun_prop
    have h1 : ComputableInPolyTimeWithOracle A
        (fun pw : List Bool × List Bool => V₁ (pw.1.tail, pw.2.take (p₁.eval pw.1.tail.length)))
        (encPair encBits encBits) encBool := by
      refine hV₁.preprocess ?_
      have htail : ComputableInPolyTime (fun pw : List Bool × List Bool => pw.1.tail)
          (encPair encBits encBits) encBits := by fun_prop
      have hlen1 : ComputableInPolyTime
          (fun pw : List Bool × List Bool => p₁.eval pw.1.tail.length)
          (encPair encBits encBits) encUnary :=
        (ComputableInPolyTime.unary_eval p₁).comp (ComputableInPolyTime.length_bits.comp htail)
      exact htail.prod (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.snd encBits encBits) hlen1)
    have h2 : ComputableInPolyTimeWithOracle A
        (fun pw : List Bool × List Bool => V₂ (pw.1.tail, pw.2.take (p₂.eval pw.1.tail.length)))
        (encPair encBits encBits) encBool := by
      refine hV₂.preprocess ?_
      have htail : ComputableInPolyTime (fun pw : List Bool × List Bool => pw.1.tail)
          (encPair encBits encBits) encBits := by fun_prop
      have hlen2 : ComputableInPolyTime
          (fun pw : List Bool × List Bool => p₂.eval pw.1.tail.length)
          (encPair encBits encBits) encUnary :=
        (ComputableInPolyTime.unary_eval p₂).comp (ComputableInPolyTime.length_bits.comp htail)
      exact htail.prod (ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.snd encBits encBits) hlen2)
    have hcomb := ComputableInPolyTimeWithOracle.cond hne
      (ComputableInPolyTimeWithOracle.cond htag h2 h1)
      ((ComputableInPolyTime.const false).computableInPolyTimeWithOracle A)
    have hfun : (fun pw : List Bool × List Bool =>
        if !pw.1.isEmpty then
          if pw.1.headD false then V₂ (pw.1.tail, pw.2.take (p₂.eval pw.1.tail.length))
          else V₁ (pw.1.tail, pw.2.take (p₁.eval pw.1.tail.length))
        else false) = V := by
      funext ⟨w, cert⟩
      cases w with
      | nil => rfl
      | cons b z => cases b <;> rfl
    rwa [hfun] at hcomb
  refine ⟨p, V, hV, fun w => ?_⟩
  cases w with
  | nil => simp [taggedUnionNP, V]
  | cons b z =>
    cases b
    · rw [mem_taggedUnionNP_false, hL₁ z]
      simp only [V, encBits, Function.Embedding.refl_apply, List.length_cons]
      have hle : p₁.eval z.length ≤ p.eval (z.length + 1) := by
        have h1 : p₁.eval z.length ≤ p₁.eval (z.length + 1) := poly_eval_mono p₁ (Nat.le_succ _)
        simp only [p, Polynomial.eval_add]
        omega
      constructor
      · rintro ⟨u, hu, hVu⟩
        refine ⟨u ++ List.replicate (p.eval (z.length + 1) - p₁.eval z.length) false,
          by simp [hu, hle], ?_⟩
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        exact hVu
      · rintro ⟨cert, hcert, hVc⟩
        exact ⟨cert.take (p₁.eval z.length), by simp [hcert, hle], hVc⟩
    · rw [mem_taggedUnionNP_true, hL₂ z]
      simp only [V, encBits, Function.Embedding.refl_apply, List.length_cons]
      have hle : p₂.eval z.length ≤ p.eval (z.length + 1) := by
        have h2 : p₂.eval z.length ≤ p₂.eval (z.length + 1) := poly_eval_mono p₂ (Nat.le_succ _)
        simp only [p, Polynomial.eval_add]
        omega
      constructor
      · rintro ⟨u, hu, hVu⟩
        refine ⟨u ++ List.replicate (p.eval (z.length + 1) - p₂.eval z.length) false,
          by simp [hu, hle], ?_⟩
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        exact hVu
      · rintro ⟨cert, hcert, hVc⟩
        exact ⟨cert.take (p₂.eval z.length), by simp [hcert, hle], hVc⟩

/-! ### Constant-Truth-Table Elimination -/

/-- Prefix-tagged copy of `L'`: `true :: z` belongs to `padNP L'` iff `z ∈ L'`, while `[false]`
never belongs to `padNP L'`. -/
def padNP (L' : Set (List Bool)) : Set (List Bool) :=
  taggedUnionNP ∅ L'

/-- `true :: z ∈ padNP L' ↔ z ∈ L'`. -/
@[simp]
theorem cons_true_mem_padNP (L' : Set (List Bool)) (z : List Bool) :
    (true :: z) ∈ padNP L' ↔ z ∈ L' := Iff.rfl

/-- `[false] ∉ padNP L'`. -/
@[simp]
theorem singleton_false_not_mem_padNP (L' : Set (List Bool)) :
    [false] ∉ padNP L' := by
  simp [padNP, taggedUnionNP]

/-- `padNP L' ∈ NP^A` whenever `L' ∈ NP^A`. -/
theorem padNP_mem_NPWithOracle {A L' : Set (List Bool)} (hL' : L' ∈ NPWithOracle A encBits) :
    padNP L' ∈ NPWithOracle A encBits :=
  taggedUnionNP_mem_NPWithOracle
    (NP_subset_NPWithOracle A encBits (P_subset_NP empty_mem_P)) hL'

/-- Normalize a 1-query Boolean plan so its truth table is either `id` (`fun b => b 0`) or
`neg` (`fun b => !(b 0)`), preserving its answer against `padNP L'`. -/
def elimConstPlanBool (plan : QueryPlan 1 Bool) : QueryPlan 1 Bool :=
  if plan.2 (fun _ => false) == plan.2 (fun _ => true) then
    if plan.2 (fun _ => false) then
      (fun _ => [false], fun b => !(b 0))
    else
      (fun _ => [false], fun b => b 0)
  else
    (fun i => true :: plan.1 i, plan.2)

/-- `elimConstPlanBool` preserves evaluation when upgrading the oracle from `L'` to `padNP L'`. -/
theorem evalQueryPlan_elimConstPlanBool (L' : Set (List Bool)) (plan : QueryPlan 1 Bool) :
    evalQueryPlan (padNP L') (elimConstPlanBool plan) = evalQueryPlan L' plan := by
  classical
  have hfn : ∀ f : Fin 1 → Bool, f = (fun _ => f 0) := fun f =>
    funext fun i => congrArg f (Subsingleton.elim i 0)
  rw [evalQueryPlan_eq (padNP L'), evalQueryPlan_eq L']
  unfold elimConstPlanBool
  by_cases hconst : plan.2 (fun _ => false) = plan.2 (fun _ => true)
  · simp only [hconst, beq_self_eq_true, ↓reduceIte]
    cases h0 : plan.2 (fun _ => true) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      change decide ([false] ∈ padNP L') = _
      simp only [singleton_false_not_mem_padNP, decide_false]
      rw [hfn (fun i => decide (plan.1 i ∈ L'))]
      cases decide (plan.1 0 ∈ L')
      · rw [hconst]; exact h0.symm
      · exact h0.symm
    | true =>
      simp only [↓reduceIte]
      change (!decide ([false] ∈ padNP L')) = _
      simp only [singleton_false_not_mem_padNP, decide_false, Bool.not_false]
      rw [hfn (fun i => decide (plan.1 i ∈ L'))]
      cases decide (plan.1 0 ∈ L')
      · rw [hconst]; exact h0.symm
      · exact h0.symm
  · simp only [beq_iff_eq, hconst, ↓reduceIte]
    exact congrArg plan.2 (funext fun i => by simp [cons_true_mem_padNP])

/-- After `elimConstPlanBool`, the truth table is never constant: its values on `false` and `true`
are always opposites. -/
theorem elimConstPlanBool_nonconst (plan : QueryPlan 1 Bool) :
    (elimConstPlanBool plan).2 (fun _ => false) =
      !((elimConstPlanBool plan).2 (fun _ => true)) := by
  unfold elimConstPlanBool
  split_ifs with h1 h2
  · rfl
  · rfl
  · simp only [beq_iff_eq] at h1
    cases hf : plan.2 (fun _ => false) <;> cases ht : plan.2 (fun _ => true) <;> simp_all

/-- `elimConstPlanBool` is computable in polynomial time. -/
theorem computableInPolyTime_elimConstPlanBool :
    ComputableInPolyTime elimConstPlanBool
      (encQueryPlan 1 encBool) (encQueryPlan 1 encBool) := by
  have hf0 : ComputableInPolyTime (fun plan : QueryPlan 1 Bool => plan.2 (fun _ => false))
      (encQueryPlan 1 encBool) encBool :=
    (ComputableInPolyTime.pi_apply encBool (fun _ : Fin 1 => false)).comp
      (ComputableInPolyTime.snd (encPi encBits) (encPi encBool))
  have hf1 : ComputableInPolyTime (fun plan : QueryPlan 1 Bool => plan.2 (fun _ => true))
      (encQueryPlan 1 encBool) encBool :=
    (ComputableInPolyTime.pi_apply encBool (fun _ : Fin 1 => true)).comp
      (ComputableInPolyTime.snd (encPi encBits) (encPi encBool))
  have hcond : ComputableInPolyTime
      (fun plan : QueryPlan 1 Bool => plan.2 (fun _ => false) == plan.2 (fun _ => true))
      (encQueryPlan 1 encBool) encBool :=
    ComputableInPolyTime.beq hf0 hf1
  have hconstBranch : ComputableInPolyTime
      (fun plan : QueryPlan 1 Bool =>
        if plan.2 (fun _ => false) then
          ((fun _ : Fin 1 => [false]), fun b : Fin 1 → Bool => !(b 0))
        else
          ((fun _ : Fin 1 => [false]), fun b : Fin 1 → Bool => b 0))
      (encQueryPlan 1 encBool) (encQueryPlan 1 encBool) :=
    ComputableInPolyTime.ite' hf0
      (ComputableInPolyTime.const _) (ComputableInPolyTime.const _)
  have hnonconst : ComputableInPolyTime
      (fun plan : QueryPlan 1 Bool => ((fun i : Fin 1 => true :: plan.1 i), plan.2))
      (encQueryPlan 1 encBool) (encQueryPlan 1 encBool) := by
    have hq : ComputableInPolyTime
        (fun plan : QueryPlan 1 Bool => fun i : Fin 1 => true :: plan.1 i)
        (encQueryPlan 1 encBool) (encPi encBits) := by
      refine ComputableInPolyTime.pi fun i => ?_
      have hqi : ComputableInPolyTime (fun plan : QueryPlan 1 Bool => plan.1 i)
          (encQueryPlan 1 encBool) encBits :=
        (ComputableInPolyTime.pi_apply encBits i).comp
          (ComputableInPolyTime.fst (encPi encBits) (encPi encBool))
      exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) hqi
    exact hq.prod (ComputableInPolyTime.snd (encPi encBits) (encPi encBool))
  exact ComputableInPolyTime.ite' hcond hconstBranch hnonconst

/-- Normalize a 1-query zero-sided (`Option Bool`) plan so its truth table is never constant,
preserving its answer against `padNP L'`. -/
def elimConstPlanOpt (plan : QueryPlan 1 (Option Bool)) : QueryPlan 1 (Option Bool) :=
  if plan.2 (fun _ => false) == plan.2 (fun _ => true) then
    match plan.2 (fun _ => false) with
    | none => (fun _ => [false], fun b => if b 0 then some false else none)
    | some false => (fun _ => [false], fun b => if b 0 then none else some false)
    | some true => (fun _ => [false], fun b => if b 0 then none else some true)
  else
    (fun i => true :: plan.1 i, plan.2)

/-- `elimConstPlanOpt` preserves evaluation when upgrading the oracle from `L'` to `padNP L'`. -/
theorem evalQueryPlan_elimConstPlanOpt (L' : Set (List Bool)) (plan : QueryPlan 1 (Option Bool)) :
    evalQueryPlan (padNP L') (elimConstPlanOpt plan) = evalQueryPlan L' plan := by
  classical
  have hfn : ∀ f : Fin 1 → Bool, f = (fun _ => f 0) := fun f =>
    funext fun i => congrArg f (Subsingleton.elim i 0)
  rw [evalQueryPlan_eq (padNP L'), evalQueryPlan_eq L']
  unfold elimConstPlanOpt
  by_cases hconst : plan.2 (fun _ => false) = plan.2 (fun _ => true)
  · simp only [hconst, beq_self_eq_true, ↓reduceIte]
    cases h0 : plan.2 (fun _ => true) with
    | none =>
      change (if decide ([false] ∈ padNP L') then some false else none) = _
      simp only [singleton_false_not_mem_padNP, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hfn (fun i => decide (plan.1 i ∈ L'))]
      cases decide (plan.1 0 ∈ L')
      · rw [hconst]; exact h0.symm
      · exact h0.symm
    | some b =>
      cases b
      · change (if decide ([false] ∈ padNP L') then none else some false) = _
        simp only [singleton_false_not_mem_padNP, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hfn (fun i => decide (plan.1 i ∈ L'))]
        cases decide (plan.1 0 ∈ L')
        · rw [hconst]; exact h0.symm
        · exact h0.symm
      · change (if decide ([false] ∈ padNP L') then none else some true) = _
        simp only [singleton_false_not_mem_padNP, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hfn (fun i => decide (plan.1 i ∈ L'))]
        cases decide (plan.1 0 ∈ L')
        · rw [hconst]; exact h0.symm
        · exact h0.symm
  · simp only [beq_iff_eq, hconst, ↓reduceIte]
    exact congrArg plan.2 (funext fun i => by simp [cons_true_mem_padNP])

/-- After `elimConstPlanOpt`, the truth table is never constant. -/
theorem elimConstPlanOpt_nonconst (plan : QueryPlan 1 (Option Bool)) :
    (elimConstPlanOpt plan).2 (fun _ => false) ≠ (elimConstPlanOpt plan).2 (fun _ => true) := by
  unfold elimConstPlanOpt
  split_ifs with h1
  · cases plan.2 (fun _ => false) with
    | none => simp
    | some b => cases b <;> simp
  · simpa [beq_iff_eq] using h1

/-- `elimConstPlanOpt` is computable in polynomial time. -/
theorem computableInPolyTime_elimConstPlanOpt :
    ComputableInPolyTime elimConstPlanOpt
      (encQueryPlan 1 (encOption encBool)) (encQueryPlan 1 (encOption encBool)) := by
  have hf0 : ComputableInPolyTime
      (fun plan : QueryPlan 1 (Option Bool) => plan.2 (fun _ => false))
      (encQueryPlan 1 (encOption encBool)) (encOption encBool) :=
    (ComputableInPolyTime.pi_apply (encOption encBool) (fun _ : Fin 1 => false)).comp
      (ComputableInPolyTime.snd (encPi encBits) (encPi (encOption encBool)))
  have hf1 : ComputableInPolyTime
      (fun plan : QueryPlan 1 (Option Bool) => plan.2 (fun _ => true))
      (encQueryPlan 1 (encOption encBool)) (encOption encBool) :=
    (ComputableInPolyTime.pi_apply (encOption encBool) (fun _ : Fin 1 => true)).comp
      (ComputableInPolyTime.snd (encPi encBits) (encPi (encOption encBool)))
  have hcond : ComputableInPolyTime
      (fun plan : QueryPlan 1 (Option Bool) =>
        plan.2 (fun _ => false) == plan.2 (fun _ => true))
      (encQueryPlan 1 (encOption encBool)) encBool :=
    ComputableInPolyTime.beq hf0 hf1
  let constOut : Option Bool → QueryPlan 1 (Option Bool)
    | none => (fun _ => [false], fun b => if b 0 then some false else none)
    | some false => (fun _ => [false], fun b => if b 0 then none else some false)
    | some true => (fun _ => [false], fun b => if b 0 then none else some true)
  have hconstBranch : ComputableInPolyTime
      (fun plan : QueryPlan 1 (Option Bool) => constOut (plan.2 (fun _ => false)))
      (encQueryPlan 1 (encOption encBool)) (encQueryPlan 1 (encOption encBool)) :=
    (ComputableInPolyTime.of_finite constOut).comp hf0
  have hnonconst : ComputableInPolyTime
      (fun plan : QueryPlan 1 (Option Bool) => ((fun i : Fin 1 => true :: plan.1 i), plan.2))
      (encQueryPlan 1 (encOption encBool)) (encQueryPlan 1 (encOption encBool)) := by
    have hq : ComputableInPolyTime
        (fun plan : QueryPlan 1 (Option Bool) => fun i : Fin 1 => true :: plan.1 i)
        (encQueryPlan 1 (encOption encBool)) (encPi encBits) := by
      refine ComputableInPolyTime.pi fun i => ?_
      have hqi : ComputableInPolyTime (fun plan : QueryPlan 1 (Option Bool) => plan.1 i)
          (encQueryPlan 1 (encOption encBool)) encBits :=
        (ComputableInPolyTime.pi_apply encBits i).comp
          (ComputableInPolyTime.fst (encPi encBits) (encPi (encOption encBool)))
      exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) hqi
    exact hq.prod (ComputableInPolyTime.snd (encPi encBits) (encPi (encOption encBool)))
  exact ComputableInPolyTime.ite' hcond hconstBranch hnonconst

/-! ### Generic `NP^A` Threshold-Counting Query Language -/

/-- Threshold-counting language over an oracle `L'`: pairs `(zs, t)` such that at least `t`
positions of `zs` belong to `L'`. -/
def thresholdNP (L' : Set (List Bool)) : Set (List (List Bool) × ℕ) :=
  {p | ∃ S : Finset (Fin p.1.length), p.2 ≤ S.card ∧ ∀ i ∈ S, p.1[i] ∈ L'}

/-- Encoding of threshold-query pairs `(zs, t)` with `t` in unary. -/
abbrev encThresholdQuery : List (List Bool) × ℕ ↪ List Bool :=
  encPair (encList encBits) encUnary

/-- Total polynomial-time decoder for `encThresholdQuery`. -/
def decoderThresholdQuery : Decoder encThresholdQuery :=
  Decoder.pair (Decoder.list Decoder.bits) Decoder.unary

/-- Bit-string version of `thresholdNP L'`, decoded via `decoderThresholdQuery`. -/
def thresholdNPBits (L' : Set (List Bool)) : Set (List Bool) :=
  {w | decoderThresholdQuery.decode w ∈ thresholdNP L'}

/-- Querying `encThresholdQuery (zs, t)` in `thresholdNPBits L'` checks whether at least `t`
positions of `zs` lie in `L'`. -/
theorem encThresholdQuery_mem_thresholdNPBits (L' : Set (List Bool)) (zs : List (List Bool))
    (t : ℕ) [DecidablePred (· ∈ L')] :
    encThresholdQuery (zs, t) ∈ thresholdNPBits L' ↔
      t ≤ (Finset.univ.filter fun i : Fin zs.length => zs[i] ∈ L').card := by
  rw [thresholdNPBits, Set.mem_ofPred_eq, decoderThresholdQuery.decode_enc, thresholdNP,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, hS, hmem⟩
    exact hS.trans (Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmem i hi)
  · intro hcard
    exact ⟨Finset.univ.filter fun i : Fin zs.length => zs[i] ∈ L', hcard,
      fun i hi => (Finset.mem_filter.mp hi).2⟩

/-- For `t = 1`, `thresholdNPBits L'` decides existential membership in `zs`. -/
theorem encThresholdQuery_one_mem_iff (L' : Set (List Bool)) (zs : List (List Bool)) :
    encThresholdQuery (zs, 1) ∈ thresholdNPBits L' ↔ ∃ z ∈ zs, z ∈ L' := by
  rw [thresholdNPBits, Set.mem_ofPred_eq, decoderThresholdQuery.decode_enc, thresholdNP,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, hS, hmem⟩
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨zs[i], List.getElem_mem i.isLt, hmem i hi⟩
  · rintro ⟨z, hz, hzL⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    exact ⟨{⟨i, hi⟩}, by simp, fun j hj => by
      rw [Finset.mem_singleton.mp hj]; exact hzL⟩

/-- Threshold counting over an `NP^A` language remains in `NP^A`. -/
theorem thresholdNP_mem_NPWithOracle {A L' : Set (List Bool)}
    (hL' : L' ∈ NPWithOracle A encBits) :
    thresholdNP L' ∈ NPWithOracle A encThresholdQuery := by
  obtain ⟨p', V', hV', hL'⟩ := hL'
  let qPoly : Polynomial ℕ := Polynomial.X * p'
  let mkPairs : (List (List Bool) × ℕ) × List Bool → List (List Bool × List Bool) :=
    fun ⟨⟨zs, t⟩, w⟩ =>
      let L := (encThresholdQuery (zs, t)).length
      let width := p'.eval L
      (List.range zs.length).map fun i =>
        let z := zs.getD i []
        (z, (BitString.listRow width i w).take (p'.eval z.length))
  let V : (List (List Bool) × ℕ) × List Bool → Bool := fun input =>
    decide (input.1.2 ≤ ((mkPairs input).map V').count true)
  have hmkPairs : ComputableInPolyTime mkPairs
      (encPair encThresholdQuery encBits) (encList (encPair encBits encBits)) := by
    have hzs : ComputableInPolyTime (fun x : (List (List Bool) × ℕ) × List Bool => x.1.1)
        (encPair encThresholdQuery encBits) (encList encBits) :=
      (ComputableInPolyTime.fst (encList encBits) encUnary).comp
        (ComputableInPolyTime.fst encThresholdQuery encBits)
    have hLlen : ComputableInPolyTime
        (fun x : (List (List Bool) × ℕ) × List Bool => (encThresholdQuery x.1).length)
        (encPair encThresholdQuery encBits) encUnary :=
      (ComputableInPolyTime.length_bits.comp
        (ComputableInPolyTime.of_eq (encIn := encThresholdQuery) (encOut := encBits)
          fun _ => rfl)).comp (ComputableInPolyTime.fst encThresholdQuery encBits)
    have hwidth : ComputableInPolyTime
        (fun x : (List (List Bool) × ℕ) × List Bool =>
          p'.eval (encThresholdQuery x.1).length)
        (encPair encThresholdQuery encBits) encUnary :=
      (ComputableInPolyTime.unary_eval p').comp hLlen
    have hrange : ComputableInPolyTime
        (fun x : (List (List Bool) × ℕ) × List Bool => List.range x.1.1.length)
        (encPair encThresholdQuery encBits) (encList encUnary) :=
      ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encBits).comp hzs)
    refine ComputableInPolyTime.mapWithInput hrange ?_
    have hz : ComputableInPolyTime
        (fun pi : ((List (List Bool) × ℕ) × List Bool) × ℕ => pi.1.1.1.getD pi.2 [])
        (encPair (encPair encThresholdQuery encBits) encUnary) encBits :=
      (ComputableInPolyTime.listGetD (encA := encBits) []).comp
        ((hzs.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
    have hrow : ComputableInPolyTime
        (fun pi : ((List (List Bool) × ℕ) × List Bool) × ℕ =>
          BitString.listRow (p'.eval (encThresholdQuery pi.1.1).length) pi.2 pi.1.2)
        (encPair (encPair encThresholdQuery encBits) encUnary) encBits :=
      ComputableInPolyTime.bitsRowWithInput
        (hwidth.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd encThresholdQuery encBits).comp
          (ComputableInPolyTime.fst _ _))
    have htakeLen : ComputableInPolyTime
        (fun pi : ((List (List Bool) × ℕ) × List Bool) × ℕ =>
          p'.eval (pi.1.1.1.getD pi.2 []).length)
        (encPair (encPair encThresholdQuery encBits) encUnary) encUnary :=
      (ComputableInPolyTime.unary_eval p').comp (ComputableInPolyTime.length_bits.comp hz)
    exact hz.prod (ComputableInPolyTime.bitsTakeWithInput hrow htakeLen)
  have hV : ComputableInPolyTimeWithOracle A V (encPair encThresholdQuery encBits) encBool := by
    have hmap : ComputableInPolyTimeWithOracle A (fun input => (mkPairs input).map V')
        (encPair encThresholdQuery encBits) (encList encBool) :=
      ComputableInPolyTimeWithOracle.mapListWithInput ([], []) false hmkPairs
        (hV'.preprocess (ComputableInPolyTime.snd _ _))
    refine hmap.map_with (g := fun input res => decide (input.1.2 ≤ res.count true)) ?_
    have ht : ComputableInPolyTime
        (fun p : ((List (List Bool) × ℕ) × List Bool) × List Bool => p.1.1.2)
        (encPair (encPair encThresholdQuery encBits) (encList encBool)) encUnary :=
      (ComputableInPolyTime.snd (encList encBits) encUnary).comp
        ((ComputableInPolyTime.fst encThresholdQuery encBits).comp
          (ComputableInPolyTime.fst _ _))
    have hcnt : ComputableInPolyTime
        (fun p : ((List (List Bool) × ℕ) × List Bool) × List Bool => p.2.count true)
        (encPair (encPair encThresholdQuery encBits) (encList encBool)) encUnary :=
      ComputableInPolyTime.bitsCountWithInput
        (ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.const true)
    exact ComputableInPolyTime.unary_le.comp (ht.prod hcnt)
  refine ⟨qPoly, V, hV, fun ⟨zs, t⟩ => ?_⟩
  let L := (encThresholdQuery (zs, t)).length
  have hzs_len_le : zs.length ≤ L := by
    have h1 : zs.length ≤ (encList encBits zs).length := by
      induction zs with
      | nil => simp [encList]
      | cons z zs ih =>
        simp only [encList_cons, List.length_cons, List.length_append, length_frame]
        omega
    have h2 : (encList encBits zs).length ≤ L := by
      simp only [L, length_encPair]
      omega
    exact h1.trans h2
  have hmem_len_le : ∀ z ∈ zs, z.length ≤ L := by
    intro z hz
    have h1 := length_le_encList_of_mem encBits hz
    have h2 : (encList encBits zs).length ≤ L := by
      simp only [L, length_encPair]
      omega
    exact h1.trans h2
  have hcount_eq : ∀ w : List Bool,
      ((mkPairs ((zs, t), w)).map V').count true =
        (Finset.univ.filter fun i : Fin zs.length =>
          V' (zs[i], (BitString.listRow (p'.eval L) i.val w).take (p'.eval zs[i].length)) =
            true).card := by
    intro w
    have hmap_eq : (mkPairs ((zs, t), w)).map V' =
        List.ofFn (fun i : Fin zs.length =>
          V' (zs[i], (BitString.listRow (p'.eval L) i.val w).take (p'.eval zs[i].length))) := by
      apply List.ext_getElem (by simp [mkPairs])
      intro i hi₁ hi₂
      simp only [mkPairs, List.getElem_map, List.getElem_range, List.getElem_ofFn,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [mkPairs] using hi₁),
        Option.getD_some]
      rfl
    rw [hmap_eq, List.count_eq_countP, List.countP_ofFn]
    simp only [beq_iff_eq]
  simp only [thresholdNP, Set.mem_ofPred_eq, qPoly, Polynomial.eval_mul, Polynomial.eval_X, V,
    decide_eq_true_eq]
  constructor
  · rintro ⟨S, hScard, hSmem⟩
    classical
    let rowFor : Fin L → List Bool := fun i =>
      if hi : i.val < zs.length then
        if hmem : zs[i.val] ∈ L' then
          let u := Classical.choose ((hL' zs[i.val]).mp hmem)
          u ++ List.replicate (p'.eval L - p'.eval zs[i.val].length) false
        else List.replicate (p'.eval L) false
      else List.replicate (p'.eval L) false
    have hrowLen : ∀ i : Fin L, (rowFor i).length = p'.eval L := by
      intro i
      dsimp only [rowFor]
      split_ifs with hi hmem
      · have hu : (Classical.choose ((hL' zs[i.val]).mp hmem)).length =
            p'.eval zs[i.val].length :=
          (Classical.choose_spec ((hL' zs[i.val]).mp hmem)).1
        have hle : p'.eval zs[i.val].length ≤ p'.eval L :=
          poly_eval_mono p' (hmem_len_le zs[i.val] (List.getElem_mem hi))
        rw [List.length_append, List.length_replicate, hu]
        omega
      · simp
      · simp
    let w : List Bool := (List.ofFn rowFor).flatten
    have hwLen : w.length = L * p'.eval L := by
      simp [w, List.length_flatten, List.map_ofFn, Function.comp_def, hrowLen]
    refine ⟨w, hwLen, ?_⟩
    rw [hcount_eq w]
    refine hScard.trans (Finset.card_le_card fun i hi => ?_)
    have hmem_i : zs[i] ∈ L' := hSmem i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hiL : i.val < L := lt_of_lt_of_le i.isLt hzs_len_le
    have hrow_i : BitString.listRow (p'.eval L) i.val w = rowFor ⟨i.val, hiL⟩ :=
      BitString.listRow_flatten_ofFn rowFor hrowLen ⟨i.val, hiL⟩
    rw [hrow_i]
    have hmem_i' : zs[i.val] ∈ L' := hmem_i
    have hrow_eq : rowFor ⟨i.val, hiL⟩ =
        Classical.choose ((hL' zs[i.val]).mp hmem_i') ++
          List.replicate (p'.eval L - p'.eval zs[i.val].length) false := by
      simp only [rowFor, i.isLt, hmem_i', ↓reduceDIte]
    rw [hrow_eq]
    have hspec := Classical.choose_spec ((hL' zs[i.val]).mp hmem_i')
    have hu : (Classical.choose ((hL' zs[i.val]).mp hmem_i')).length =
        p'.eval zs[i.val].length := hspec.1
    have hzeq : zs[i] = zs[i.val] := rfl
    rw [hzeq, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    exact hspec.2
  · rintro ⟨w, _, hcnt⟩
    rw [hcount_eq w] at hcnt
    refine ⟨Finset.univ.filter fun i : Fin zs.length =>
      V' (zs[i], (BitString.listRow (p'.eval L) i.val w).take (p'.eval zs[i].length)) = true,
      hcnt, fun i hi => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hL' zs[i]]
    have hle : p'.eval zs[i.val].length ≤ p'.eval L :=
      poly_eval_mono p' (hmem_len_le zs[i.val] (List.getElem_mem i.isLt))
    refine ⟨(BitString.listRow (p'.eval L) i.val w).take (p'.eval zs[i].length), ?_, hi⟩
    rw [List.length_take, BitString.length_listRow]
    exact Nat.min_eq_left hle

/-- Bit-string threshold counting over an `NP^A` language lies in `NP^A`. -/
theorem thresholdNPBits_mem_NPWithOracle {A L' : Set (List Bool)}
    (hL' : L' ∈ NPWithOracle A encBits) :
    thresholdNPBits L' ∈ NPWithOracle A encBits :=
  mem_NPWithOracle_of_decoder decoderThresholdQuery (thresholdNP_mem_NPWithOracle hL')

/-! ### Concentration Inequalities on Independent Random Blocks -/

/-- For every `k : ℕ`, `Real.exp (-k) ≤ (2 : ℝ) ^ (-k)` (since `2 ≤ Real.exp 1`). -/
theorem exp_neg_le_two_pow_inv (k : ℕ) :
    Real.exp (-(k : ℝ)) ≤ ((2 : ℝ) ^ k)⁻¹ := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    calc (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) h2e k
      _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) hpow

/-- Splitting a concatenated coin string `BitString (a + b)` into its prefix and suffix parts
factors the filtered cardinality into an iterated sum. -/
theorem card_filter_bitString_add (a b : ℕ) (P : BitString a → BitString b → Prop)
    [∀ u, DecidablePred (P u)] :
    (Finset.univ.filter fun x : BitString (a + b) =>
      P (fun i => x (Fin.castAdd b i)) (fun j => x (Fin.natAdd a j))).card =
      ∑ u : BitString a, (Finset.univ.filter fun v : BitString b => P u v).card := by
  let e : BitString (a + b) ≃ BitString a × BitString b :=
    { toFun := fun x => (fun i => x (Fin.castAdd b i), fun j => x (Fin.natAdd a j))
      invFun := fun uv => Fin.append uv.1 uv.2
      left_inv := fun x => by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      right_inv := fun ⟨u, v⟩ => by
        ext i <;> simp [Fin.append_left, Fin.append_right] }
  have hcard : (Finset.univ.filter fun x : BitString (a + b) =>
      P (fun i => x (Fin.castAdd b i)) (fun j => x (Fin.natAdd a j))).card =
      (Finset.univ.filter fun uv : BitString a × BitString b => P uv.1 uv.2).card := by
    refine Finset.card_bij (fun x _ => e x) (fun x hx => ?_) (fun _ _ _ _ h => e.injective h)
      (fun uv huv => ⟨e.symm uv, ?_, e.apply_symm_apply uv⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
      simpa [e, Fin.append_left, Fin.append_right] using huv
  rw [hcard, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.card_filter]

/-- `List.take a` of `List.ofFn (Fin.append u v)` recovers `List.ofFn u`. -/
theorem take_ofFn_fin_append {a b : ℕ} (u : BitString a) (v : BitString b) :
    (List.ofFn (Fin.append u v)).take a = List.ofFn u := by
  rw [List.ofFn_fin_append, List.take_append_of_le_length (by simp),
    List.take_of_length_le (by simp)]

/-- `List.drop a` of `List.ofFn (Fin.append u v)` recovers `List.ofFn v`. -/
theorem drop_ofFn_fin_append {a b : ℕ} (u : BitString a) (v : BitString b) :
    (List.ofFn (Fin.append u v)).drop a = List.ofFn v := by
  rw [List.ofFn_fin_append, List.drop_append_of_le_length (by simp),
    List.drop_of_length_le (by simp), List.nil_append]

/-- Hoeffding / McDiarmid two-sided concentration for averages over `m` independent `r`-bit
blocks of a random tape. -/
theorem card_filter_block_abs_sub_ge (m r : ℕ) (hm : 0 < m)
    (score : BitString r → ℝ) {C δ : ℝ} (hC : 0 < C) (hδ : 0 ≤ δ)
    (hrange : ∀ s₁ s₂, |score s₁ - score s₂| ≤ C)
    [DecidablePred fun x : BitString (m * r) =>
      δ ≤ |(∑ i : Fin m, score (BitString.block x i)) / (m : ℝ) -
        (∑ s : BitString r, score s) / (2 : ℝ) ^ r|] :
    ((Finset.univ.filter fun x : BitString (m * r) =>
      δ ≤ |(∑ i : Fin m, score (BitString.block x i)) / (m : ℝ) -
        (∑ s : BitString r, score s) / (2 : ℝ) ^ r|).card : ℝ) ≤
      (2 : ℝ) ^ (m * r) * (2 * Real.exp (-2 * (m : ℝ) * δ ^ 2 / C ^ 2)) := by
  let f : (Fin m → BitString r) → ℝ := fun y => (∑ i : Fin m, score (y i)) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hbd : HasBoundedDifferences f (fun _ : Fin m => C / (m : ℝ)) := by
    have hsum : HasBoundedDifferences (fun y : Fin m → BitString r =>
        ∑ i : Fin m, score (y i) / (m : ℝ)) (fun _ : Fin m => C / (m : ℝ)) := by
      refine hasBoundedDifferences_sum (ι := Fin m) (α := fun _ => BitString r)
        (score := fun _ s => score s / (m : ℝ)) fun _ a b => ?_
      rw [← sub_div, abs_div, abs_of_pos hm_pos]
      exact div_le_div_of_nonneg_right (hrange a b) hm_pos.le
    convert hsum using 1
    funext y
    simp only [f, Finset.sum_div]
  let p : Fin m → PMF (BitString r) := fun _ => PMF.uniformOfFintype (BitString r)
  have hmean : ∑ y : Fin m → BitString r, (PMF.pi p y).toReal * f y =
      (∑ s : BitString r, score s) / (2 : ℝ) ^ r := by
    dsimp only [p]
    rw [PMF.sum_pi_uniformOfFintype_toReal_mul (ι := Fin m) (β := BitString r)]
    simp only [f, Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
    have hsum_swap : ∑ y : Fin m → BitString r, (∑ i : Fin m, score (y i)) / (m : ℝ) =
        (∑ i : Fin m, ∑ y : Fin m → BitString r, score (y i)) / (m : ℝ) := by
      rw [← Finset.sum_div, Finset.sum_comm]
    rw [hsum_swap]
    have hcoord : ∀ i : Fin m, ∑ y : Fin m → BitString r, score (y i) =
        ((2 : ℝ) ^ r) ^ (m - 1) * ∑ s : BitString r, score s := by
      intro i
      have hcard_fiber : ∀ s : BitString r,
          ((Finset.univ.filter fun y : Fin m → BitString r => y i = s).card : ℝ) =
            ((2 : ℝ) ^ r) ^ (m - 1) := by
        intro s
        let e : {y : Fin m → BitString r // y i = s} ≃ ({j : Fin m // j ≠ i} → BitString r) :=
          { toFun := fun y j => y.1 j.1
            invFun := fun g => ⟨fun j => if hj : j = i then s else g ⟨j, hj⟩, by simp⟩
            left_inv := fun ⟨y, hy⟩ => by
              ext j; by_cases hj : j = i <;> simp [hj, hy]
            right_inv := fun g => by
              funext ⟨j, hj⟩; simp [hj] }
        have hsub : Fintype.card {j : Fin m // j ≠ i} = m - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin]
          have h1 : Fintype.card {j : Fin m // j = i} = 1 :=
            Fintype.card_unique
          omega
        have hnat : (Finset.univ.filter fun y : Fin m → BitString r => y i = s).card =
            (2 ^ r) ^ (m - 1) := by
          rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, hsub,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [hnat]
        push_cast
        rfl
      calc ∑ y : Fin m → BitString r, score (y i)
          = ∑ s : BitString r, ∑ y ∈ Finset.univ.filter (fun y : Fin m → BitString r => y i = s),
              score (y i) := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := fun y => y i)
                (fun _ _ => Finset.mem_univ _)]
        _ = ∑ s : BitString r,
              ((Finset.univ.filter fun y : Fin m → BitString r => y i = s).card : ℝ) *
                score s := by
              refine Finset.sum_congr rfl fun s _ => ?_
              have hcongr : ∑ y ∈ Finset.univ.filter (fun y : Fin m → BitString r => y i = s),
                  score (y i) =
                  ∑ _ ∈ Finset.univ.filter (fun y : Fin m → BitString r => y i = s), score s :=
                Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
              rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ s : BitString r, ((2 : ℝ) ^ r) ^ (m - 1) * score s := by
              refine Finset.sum_congr rfl fun s _ => by rw [hcard_fiber s]
        _ = ((2 : ℝ) ^ r) ^ (m - 1) * ∑ s : BitString r, score s := by
              rw [← Finset.mul_sum]
    simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpow_split : ((2 : ℝ) ^ r) ^ m = (2 : ℝ) ^ r * ((2 : ℝ) ^ r) ^ (m - 1) := by
      have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
      conv_lhs => rw [hm1, pow_succ']
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hm1pos : (0 : ℝ) < ((2 : ℝ) ^ r) ^ (m - 1) := by positivity
    push_cast
    rw [hpow_split]
    field_simp
  have htail := hbd.pi_abs_sub_mean_ge p hδ
  rw [hmean] at htail
  have hdenom : ∑ _ : Fin m, (C / (m : ℝ)) ^ 2 = C ^ 2 / (m : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow]
    field_simp
  rw [hdenom] at htail
  have hexp_eq : -2 * δ ^ 2 / (C ^ 2 / (m : ℝ)) = -2 * (m : ℝ) * δ ^ 2 / C ^ 2 := by
    field_simp
  rw [hexp_eq] at htail
  classical
  have hcnt := PMF.card_filter_pi_le_of_toOuterMeasure_le
    (P := fun y : Fin m → BitString r =>
      δ ≤ |f y - (∑ s : BitString r, score s) / (2 : ℝ) ^ r|) htail
  have hcard_eq : (Finset.univ.filter fun x : BitString (m * r) =>
      δ ≤ |(∑ i : Fin m, score (BitString.block x i)) / (m : ℝ) -
        (∑ s : BitString r, score s) / (2 : ℝ) ^ r|).card =
      (Finset.univ.filter fun y : Fin m → BitString r =>
        δ ≤ |f y - (∑ s : BitString r, score s) / (2 : ℝ) ^ r|).card := by
    refine Finset.card_bij (fun x _ => BitString.blocksEquiv x) (fun x hx => ?_)
      (fun _ _ _ _ h => BitString.blocksEquiv.injective h)
      (fun y hy => ⟨BitString.blocksEquiv.symm y, ?_, BitString.blocksEquiv.apply_symm_apply y⟩)
    · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, BitString.blocksEquiv_apply, f]
        using hx
    · simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
        BitString.block_blocksEquiv_symm, f] using hy
  rw [hcard_eq]
  have hcard_base : (Fintype.card (BitString r) : ℝ) ^ Fintype.card (Fin m) =
      (2 : ℝ) ^ (m * r) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
      Nat.cast_ofNat, ← pow_mul, Nat.mul_comm]
  simpa only [hcard_base] using hcnt

/-- Exponential decay of the probability that none of `m` independent `r`-bit blocks satisfies `P`,
when a single block satisfies `P` with probability at least `p`. -/
theorem card_filter_block_all_not_le (m r : ℕ) (P : BitString r → Prop) [DecidablePred P]
    {p : ℝ} (hp : p * (2 : ℝ) ^ r ≤ ((Finset.univ.filter P).card : ℝ)) :
    ((Finset.univ.filter fun x : BitString (m * r) =>
      ∀ i : Fin m, ¬ P (BitString.block x i)).card : ℝ) ≤
      (2 : ℝ) ^ (m * r) * Real.exp (-p * (m : ℝ)) := by
  have hbij : (Finset.univ.filter fun x : BitString (m * r) =>
      ∀ i : Fin m, ¬ P (BitString.block x i)).card =
      (Finset.univ.filter fun s : BitString r => ¬ P s).card ^ m := by
    let e : {x : BitString (m * r) // ∀ i : Fin m, ¬ P (BitString.block x i)} ≃
        (Fin m → {s : BitString r // ¬ P s}) :=
      { toFun := fun x i => ⟨BitString.block x.1 i, x.2 i⟩
        invFun := fun f => ⟨BitString.blocksEquiv.symm (fun i => (f i).1), fun i => by
          simpa using (f i).2⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (BitString.blocksEquiv_symm_block x)
        right_inv := fun f => by
          funext i; ext j; simp }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype]
  rw [hbij]
  have hcompl : (Finset.univ.filter fun s : BitString r => ¬ P s).card +
      (Finset.univ.filter P).card = 2 ^ r := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString r))) P
    simpa [Fintype.card_bool, Fintype.card_fin, add_comm] using h
  have hnot_le : ((Finset.univ.filter fun s : BitString r => ¬ P s).card : ℝ) ≤
      (1 - p) * (2 : ℝ) ^ r := by
    have hcast : ((Finset.univ.filter fun s : BitString r => ¬ P s).card : ℝ) +
        ((Finset.univ.filter P).card : ℝ) = (2 : ℝ) ^ r := by
      exact_mod_cast hcompl
    linarith
  have hnot_nonneg : (0 : ℝ) ≤ ((Finset.univ.filter fun s : BitString r => ¬ P s).card : ℝ) :=
    Nat.cast_nonneg _
  have h1mp_le_exp : (1 - p) * (2 : ℝ) ^ r ≤ Real.exp (-p) * (2 : ℝ) ^ r := by
    have hexp : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    exact mul_le_mul_of_nonneg_right hexp (by positivity)
  have hpow : (((Finset.univ.filter fun s : BitString r => ¬ P s).card : ℝ) ^ m) ≤
      (Real.exp (-p) * (2 : ℝ) ^ r) ^ m :=
    pow_le_pow_left₀ hnot_nonneg (hnot_le.trans h1mp_le_exp) m
  push_cast
  calc ((Finset.univ.filter fun s : BitString r => ¬ P s).card : ℝ) ^ m
      ≤ (Real.exp (-p) * (2 : ℝ) ^ r) ^ m := hpow
    _ = (Real.exp (-p)) ^ m * ((2 : ℝ) ^ r) ^ m := mul_pow _ _ _
    _ = (2 : ℝ) ^ (m * r) * Real.exp (-p * (m : ℝ)) := by
        rw [← Real.exp_nat_mul, ← pow_mul, Nat.mul_comm r m, mul_comm]
        ring_nf

/-! ### Modulo Sampling from Fair Coins -/

/-- Compute `BitString.binaryValue bits % K` as a `Fin K` via a finite-state left fold. -/
def sampleMod (K : ℕ) (hK : 0 < K) (bits : List Bool) : Fin K :=
  bits.foldl (fun acc b => ⟨(2 * acc.val + b.toNat) % K, Nat.mod_lt _ hK⟩) ⟨0, hK⟩

/-- Value of `sampleMod K hK bits` equals `BitString.binaryValue bits % K`. -/
theorem sampleMod_val (K : ℕ) (hK : 0 < K) (bits : List Bool) :
    (sampleMod K hK bits).val = BitString.binaryValue bits % K := by
  have haux : ∀ (bs : List Bool) (acc : Fin K),
      (bs.foldl (fun a b => ⟨(2 * a.val + b.toNat) % K, Nat.mod_lt _ hK⟩) acc).val =
        (bs.foldl (fun n b => 2 * n + b.toNat) acc.val) % K := by
    intro bs
    induction bs with
    | nil =>
      intro acc
      simp [Nat.mod_eq_of_lt acc.isLt]
    | cons b bs ih =>
      intro acc
      simp only [List.foldl_cons, ih]
      have hcongr : ∀ (l : List Bool) (x y : ℕ), x % K = y % K →
          (l.foldl (fun n bit => 2 * n + bit.toNat) x) % K =
            (l.foldl (fun n bit => 2 * n + bit.toNat) y) % K := by
        intro l
        induction l with
        | nil => intro x y h; exact h
        | cons bit l ihl =>
          intro x y h
          simp only [List.foldl_cons]
          refine ihl _ _ ?_
          rw [Nat.add_mod, Nat.mul_mod, h, ← Nat.mul_mod, ← Nat.add_mod]
      exact hcongr bs _ _ (Nat.mod_mod _ K)
  exact haux bits ⟨0, hK⟩

/-- `sampleMod K hK` is computable in polynomial time. -/
theorem computableInPolyTime_sampleMod (K : ℕ) (hK : 0 < K) :
    ComputableInPolyTime (sampleMod K hK) encBits (encFinite (Fin K)) := by
  let step : Fin K × Bool → Fin K := fun p =>
    ⟨(2 * p.1.val + p.2.toNat) % K, Nat.mod_lt _ hK⟩
  have hstep : ComputableInPolyTime step (encPair (encFinite (Fin K)) encBool)
      (encFinite (Fin K)) :=
    ComputableInPolyTime.of_finite step
  let C : ℕ := (Finset.univ.image fun j : Fin K => (encFinite (Fin K) j).length).max'
    (Finset.image_nonempty.mpr ⟨⟨0, hK⟩, Finset.mem_univ _⟩)
  exact ComputableInPolyTime.foldl' (encA := encBool) (encB := encFinite (Fin K)) (encL := encBits)
    (list := id) (init := fun _ => ⟨0, hK⟩) (step := fun a b => step (a, b))
    ComputableInPolyTime.id' (ComputableInPolyTime.const _) hstep
    (B := fun _ => C) (PolyBounded.const C) fun x i _ => by
      dsimp only [C]
      let v : Fin K := (List.take i (id x)).foldl (fun a b => step (a, b)) ⟨0, hK⟩
      exact Finset.le_max' (Finset.univ.image fun j : Fin K => (encFinite (Fin K) j).length)
        ((encFinite (Fin K) v).length) (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)

/-- `BitString.binaryValue bits < 2 ^ bits.length`. -/
theorem binaryValue_lt_two_pow (bits : List Bool) :
    BitString.binaryValue bits < 2 ^ bits.length := by
  induction bits using List.reverseRecOn with
  | nil => simp [BitString.binaryValue]
  | append_singleton bs b ih =>
    simp only [BitString.binaryValue, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_append, List.length_singleton, pow_succ] at ih ⊢
    cases b <;> simp <;> omega

/-- Bijection between `BitString t` and `Fin (2 ^ t)` via `BitString.binaryValue`. -/
theorem card_filter_sampleMod_eq (K : ℕ) (hK : 0 < K) (t : ℕ) (j : Fin K) :
    (Finset.univ.filter fun u : BitString t => sampleMod K hK (List.ofFn u) = j).card =
      (Finset.univ.filter fun m : Fin (2 ^ t) => m.val % K = j.val).card := by
  let toFin : BitString t → Fin (2 ^ t) := fun u =>
    ⟨BitString.binaryValue (List.ofFn u), by
      simpa using binaryValue_lt_two_pow (List.ofFn u)⟩
  have htoFin_inj : Function.Injective toFin := by
    intro u v huv
    have hval : BitString.binaryValue (List.ofFn u) = BitString.binaryValue (List.ofFn v) :=
      congrArg Fin.val huv
    have hbits_eq : ∀ {n : ℕ} (a b : List Bool), a.length = n → b.length = n →
        BitString.binaryValue a = BitString.binaryValue b → a = b := by
      intro n
      induction n with
      | zero =>
        intro a b ha hb _
        rw [List.length_eq_zero_iff.mp ha, List.length_eq_zero_iff.mp hb]
      | succ n ih =>
        intro a b ha hb heq
        rcases List.eq_nil_or_concat a with rfl | ⟨a', ba, rfl⟩
        · simp at ha
        rcases List.eq_nil_or_concat b with rfl | ⟨b', bb, rfl⟩
        · simp at hb
        simp only [List.concat_eq_append, List.length_append, List.length_singleton,
          Nat.add_right_cancel_iff] at ha hb
        simp only [List.concat_eq_append, BitString.binaryValue, List.foldl_append,
          List.foldl_cons, List.foldl_nil] at heq
        have hba : ba = bb := by
          cases ba <;> cases bb <;> simp at heq ⊢ <;> omega
        subst hba
        have hab : BitString.binaryValue a' = BitString.binaryValue b' := by
          simp only [BitString.binaryValue]
          omega
        rw [ih a' b' ha hb hab]
    have hofFn : List.ofFn u = List.ofFn v :=
      hbits_eq (n := t) _ _ (by simp) (by simp) hval
    exact List.ofFn_inj.mp hofFn
  have htoFin_bij : Function.Bijective toFin :=
    (Fintype.bijective_iff_injective_and_card toFin).mpr
      ⟨htoFin_inj, by simp [Fintype.card_bool, Fintype.card_fin]⟩
  let e : BitString t ≃ Fin (2 ^ t) := Equiv.ofBijective toFin htoFin_bij
  refine Finset.card_bij (fun u _ => e u) (fun u hu => ?_)
    (fun _ _ _ _ h => e.injective h) (fun m hm => ⟨e.symm m, ?_, e.apply_symm_apply m⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have hval := congrArg Fin.val hu
    rwa [sampleMod_val] at hval
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    apply Fin.ext
    rw [sampleMod_val]
    have happly : toFin (e.symm m) = m := e.apply_symm_apply m
    have hval : BitString.binaryValue (List.ofFn (e.symm m)) = m.val := congrArg Fin.val happly
    rw [hval]
    exact hm

/-- Exact fiber cardinality of `m ↦ m % K` on `Fin N`: equals `N / K + 1` if `j < N % K`, and
`N / K` otherwise. -/
theorem card_filter_fin_mod_eq (N K : ℕ) (hK : 0 < K) (j : Fin K) :
    (Finset.univ.filter fun m : Fin N => m.val % K = j.val).card =
      N / K + if j.val < N % K then 1 else 0 := by
  let q := N / K
  let r := N % K
  have hN : N = q * K + r := by
    dsimp only [q, r]
    linarith [Nat.div_add_mod N K, Nat.mul_comm K (N / K)]
  let cap := q + if j.val < r then 1 else 0
  let f : Fin cap → Fin N := fun a =>
    ⟨a.val * K + j.val, by
      have ha : a.val < q + if j.val < r then 1 else 0 := a.isLt
      split_ifs at ha with hj
      · have : a.val ≤ q := Nat.lt_succ_iff.mp ha
        rcases eq_or_lt_of_le this with hEq | hLt
        · rw [hEq]; omega
        · have : (a.val + 1) * K ≤ q * K := Nat.mul_le_mul_right K hLt
          linarith [j.isLt, hN]
      · have : (a.val + 1) * K ≤ q * K := Nat.mul_le_mul_right K ha
        linarith [j.isLt, hN]⟩
  have hcard : (Finset.univ.filter fun m : Fin N => m.val % K = j.val).card = cap := by
    symm
    rw [← Fintype.card_fin cap]
    refine Finset.card_bij (fun a _ => f a) (fun a _ => ?_) (fun a₁ _ a₂ _ heq => ?_)
      (fun m hm => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
    · have hval : a₁.val * K + j.val = a₂.val * K + j.val := congrArg Fin.val heq
      have hmul : a₁.val * K = a₂.val * K := Nat.add_right_cancel hval
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hK hmul)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      have hdiv_lt : m.val / K < cap := by
        have hdm : m.val = (m.val / K) * K + j.val := by
          have := Nat.div_add_mod m.val K
          rw [hm, Nat.mul_comm] at this
          exact this.symm
        have hmN : m.val < q * K + r := hN ▸ m.isLt
        dsimp only [cap]
        split_ifs with hj
        · by_contra hge
          have : q + 1 ≤ m.val / K := Nat.le_of_not_lt hge
          have h1 : (q + 1) * K ≤ (m.val / K) * K := Nat.mul_le_mul_right K this
          have hrK : r < K := Nat.mod_lt N hK
          nlinarith
        · by_contra hge
          have : q ≤ m.val / K := Nat.le_of_not_lt hge
          have h1 : q * K ≤ (m.val / K) * K := Nat.mul_le_mul_right K this
          omega
      refine ⟨⟨m.val / K, hdiv_lt⟩, Finset.mem_univ _, Fin.ext ?_⟩
      simp only [f]
      have := Nat.div_add_mod m.val K
      rw [hm, Nat.mul_comm] at this
      exact this
  exact hcard

/-- Lower bound on the count of `t`-bit strings hitting a good set of residues mod `K`. -/
theorem card_filter_sampleMod_good_ge (K : ℕ) (hK : 0 < K) (t : ℕ) (good : Fin K → Prop)
    [DecidablePred good] :
    ((Finset.univ.filter good).card : ℝ) / (K : ℝ) * (2 : ℝ) ^ t - (K : ℝ) ≤
      ((Finset.univ.filter fun u : BitString t =>
        good (sampleMod K hK (List.ofFn u))).card : ℝ) := by
  have hfiber : (Finset.univ.filter fun u : BitString t =>
      good (sampleMod K hK (List.ofFn u))).card =
      ∑ j ∈ Finset.univ.filter good,
        (Finset.univ.filter fun u : BitString t => sampleMod K hK (List.ofFn u) = j).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun hu => ⟨sampleMod K hK (List.ofFn u), hu, rfl⟩, fun ⟨j, hj, hju⟩ => hju ▸ hj⟩
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      exact hne (hu₁.symm.trans hu₂)
  rw [hfiber]
  push_cast
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hterm : ∀ j : Fin K,
      (2 : ℝ) ^ t / (K : ℝ) - 1 ≤
        ((Finset.univ.filter fun u : BitString t =>
          sampleMod K hK (List.ofFn u) = j).card : ℝ) := by
    intro j
    rw [card_filter_sampleMod_eq, card_filter_fin_mod_eq (2 ^ t) K hK j]
    have hdiv : (2 ^ t : ℕ) < (2 ^ t / K + 1) * K := by
      have := Nat.div_add_mod (2 ^ t) K
      have hmod : 2 ^ t % K < K := Nat.mod_lt _ hK
      nlinarith
    have hdivR : (2 : ℝ) ^ t ≤ (((2 ^ t / K : ℕ) : ℝ) + 1) * (K : ℝ) := by
      exact_mod_cast hdiv.le
    have hge : (2 : ℝ) ^ t / (K : ℝ) - 1 ≤ ((2 ^ t / K : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hKpos]
      exact hdivR
    have hif : (0 : ℝ) ≤ (if j.val < 2 ^ t % K then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    push_cast
    linarith
  have hsum_ge : ∑ _ ∈ Finset.univ.filter good, ((2 : ℝ) ^ t / (K : ℝ) - 1) ≤
      ∑ j ∈ Finset.univ.filter good,
        ((Finset.univ.filter fun u : BitString t =>
          sampleMod K hK (List.ofFn u) = j).card : ℝ) :=
    Finset.sum_le_sum fun j _ => hterm j
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_ge
  have hcard_le : ((Finset.univ.filter good).card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (Finset.card_filter_le Finset.univ good).trans_eq
      (by simp [Fintype.card_fin])
  have hmul_eq : ((Finset.univ.filter good).card : ℝ) * ((2 : ℝ) ^ t / (K : ℝ) - 1) =
      ((Finset.univ.filter good).card : ℝ) / (K : ℝ) * (2 : ℝ) ^ t -
        ((Finset.univ.filter good).card : ℝ) := by
    ring
  linarith

/-- Remainder of `2 ^ t` modulo `3`: `1` for even `t`, `2` for odd `t`. -/
theorem two_pow_mod_three (t : ℕ) :
    2 ^ t % 3 = if Even t then 1 else 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases he : Even t
    · have ho : ¬ Even (t + 1) := by
        obtain ⟨k, rfl⟩ := he
        intro ⟨m, hm⟩
        omega
      simp [he, ho]
    · have he' : Even (t + 1) := by
        rcases Nat.even_or_odd t with h | ⟨k, rfl⟩
        · exact absurd h he
        · exact ⟨k + 1, by omega⟩
      simp [he, he']

/-- Exact cardinality of `sampleMod 3` fibers for even `t = 2 * s`: index `0` gets
`(2 ^ (2 * s) + 2) / 3` and indices `1, 2` get `(2 ^ (2 * s) - 1) / 3`. -/
theorem three_mul_card_sampleMod_three_even (s : ℕ) (j : Fin 3) :
    3 * ((Finset.univ.filter fun u : BitString (2 * s) =>
      sampleMod 3 (by decide) (List.ofFn u) = j).card : ℝ) =
      (2 : ℝ) ^ (2 * s) + if j.val = 0 then 2 else -1 := by
  rw [card_filter_sampleMod_eq, card_filter_fin_mod_eq (2 ^ (2 * s)) 3 (by decide) j]
  have hmod : 2 ^ (2 * s) % 3 = 1 := by
    rw [two_pow_mod_three]
    simp
  have hdm : 3 * (2 ^ (2 * s) / 3) + 1 = 2 ^ (2 * s) := by
    have := Nat.div_add_mod (2 ^ (2 * s)) 3
    omega
  have hdmR : 3 * ((2 ^ (2 * s) / 3 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ (2 * s) := by
    exact_mod_cast hdm
  rw [hmod]
  fin_cases j <;> simp <;> linarith

/-- Exact cardinality of `sampleMod 3` fibers for odd `t = 2 * s + 1`: indices `0, 1` get
`(2 ^ (2 * s + 1) + 1) / 3` and index `2` gets `(2 ^ (2 * s + 1) - 2) / 3`. -/
theorem three_mul_card_sampleMod_three_odd (s : ℕ) (j : Fin 3) :
    3 * ((Finset.univ.filter fun u : BitString (2 * s + 1) =>
      sampleMod 3 (by decide) (List.ofFn u) = j).card : ℝ) =
      (2 : ℝ) ^ (2 * s + 1) + if j.val < 2 then 1 else -2 := by
  rw [card_filter_sampleMod_eq, card_filter_fin_mod_eq (2 ^ (2 * s + 1)) 3 (by decide) j]
  have hmod : 2 ^ (2 * s + 1) % 3 = 2 := by
    rw [two_pow_mod_three]
    have ho : ¬ Even (2 * s + 1) := by intro ⟨k, hk⟩; omega
    simp [ho]
  have hdm : 3 * (2 ^ (2 * s + 1) / 3) + 2 = 2 ^ (2 * s + 1) := by
    have := Nat.div_add_mod (2 ^ (2 * s + 1)) 3
    omega
  have hdmR : 3 * ((2 ^ (2 * s + 1) / 3 : ℕ) : ℝ) + 2 = (2 : ℝ) ^ (2 * s + 1) := by
    exact_mod_cast hdm
  rw [hmod]
  fin_cases j <;> simp <;> linarith

end Papers.lipics_icalp_2019_96
