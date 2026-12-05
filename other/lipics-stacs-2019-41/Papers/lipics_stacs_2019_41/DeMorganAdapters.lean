module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stasys Jukna and Andrzej Lingas, "Lower Bounds
   for DeMorgan Circuits of Bounded Negation Width", lipics-stacs-2019-41, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.41. Original paper copyright (c) Stasys Jukna and
   Andrzej Lingas, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_41.Defs
public import CslibFrontier.Computability.Circuit.Monotone.DualRail
public import CslibFrontier.Computability.Circuit.Arithmetic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Circuit.Boolean.Karatsuba
import CslibFrontier.Computability.Circuit.Boolean.Word
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Synthesis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DeMorgan Circuit Adapters, Term-Support Invariants, and `ZMod q` Boolean Simulation

This module collects the reusable upper-bound circuit machinery used throughout Appendix A:

1. **`booleanToDeMorgan`**: translates any `Circuit Boolean.signature n m` (with internal NOT
   gates) into a `DeMorganCircuit n m` of size `2 * c.size + 1` via
   `Cslib.Circuits.Monotone.dualRail`.
2. **`embedDeMorgan`, `pointwiseOrDeMorgan`, `orListDeMorgan`, `concatDeMorgan`**: structural
   combinators on `DeMorganCircuit` together with `program_trace_term_inv` and
   `neg_subset_of_mem_producedTermsAt_embedDeMorgan` controlling the negated-variable support of
   every produced term.
3. **`exists_boolean_nonzero_of_arith_zmod`**: simulates any arithmetic circuit over `R`
   interpreted in `ZMod q` (`q ≥ 2`) by a Boolean circuit at cost `O((clog 2 q) ^ 2)` gates per
   arithmetic gate, outputting `decide (out_j ≠ 0)`.
-/

public section

namespace Papers.lipics_stacs_2019_41

open Cslib Cslib.Circuits Cslib.Circuits.Monotone Finset

/-! ### Part 1: `booleanToDeMorgan`, `embedDeMorgan`, and Term-Support Invariants -/

section DeMorganAdapters

/-- Invariant preservation for `termInterpretation` along any monotone circuit program. -/
theorem program_trace_term_inv {n m g : ℕ} (p : Program Monotone.signature n g)
    (P : Term m → Prop) (hOne : P Term.one)
    (hMul : ∀ t₁ t₂ : Term m, P t₁ → P t₂ → P (t₁.mul t₂))
    (inp : Fin n → Finset (Term m)) (hinp : ∀ i, ∀ t ∈ inp i, P t)
    (w : Wire n g) : ∀ t ∈ p.trace (termInterpretation m) inp w, P t := by
  induction p with
  | empty =>
    cases w with
    | input i => exact hinp i
    | gate j => exact j.elim0
  | @gate g p line ih =>
    cases w using Wire.lastCases with
    | castSucc w' =>
      rw [Program.trace_gate_castSucc]
      exact ih w'
    | last =>
      rw [Program.trace_gate_last]
      rcases line with ⟨op, wires⟩
      cases op with
      | const b =>
        cases b
        · simp [termInterpretation_const_false]
        · intro t ht
          simp only [termInterpretation_const_true, Finset.mem_singleton] at ht
          exact ht ▸ hOne
      | or =>
        intro t ht
        simp only [termInterpretation_or, Finset.mem_union] at ht
        rcases ht with h0 | h1
        · exact ih (wires 0) t h0
        · exact ih (wires 1) t h1
      | and =>
        intro t ht
        simp only [termInterpretation_and, mem_termMul] at ht
        obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := ht
        exact hMul t₁ t₂ (ih (wires 0) t₁ ht₁) (ih (wires 1) t₂ ht₂)

/-- Adapter wiring `(n + n)` dual-literal inputs plus one `const true` gate into the `2 * n + 1`
inputs expected by `Cslib.Circuits.Monotone.dualRail`. -/
@[expose] def railAdapter (n : ℕ) : Circuit Monotone.signature (n + n) (2 * n + 1) :=
  (Circuit.wiring Monotone.signature fun k : Fin (2 * n + 1) =>
    if h0 : k.1 = 0 then Fin.natAdd (n + n) 0
    else if k.1 % 2 = 1 then
      Fin.castAdd 1 (Fin.castAdd n ⟨(k.1 - 1) / 2, by omega⟩)
    else
      Fin.castAdd 1 (Fin.natAdd n ⟨(k.1 - 2) / 2, by omega⟩)).comp
    ((Circuit.id Monotone.signature (n + n)).append
      (Circuit.oneGate (Op.const true) Fin.elim0))

theorem size_railAdapter (n : ℕ) : (railAdapter n).size = 1 := by
  simp [railAdapter]

theorem eval_railAdapter (n : ℕ) (x : BitString n) :
    (railAdapter n).eval Monotone.interpretation (dualInput x) = Monotone.railBitString x := by
  funext k
  simp only [railAdapter, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
    Function.comp_apply, Function.comp_id]
  by_cases h0 : k.1 = 0
  · simp only [h0, ↓reduceDIte, Fin.append_right, Circuit.eval_oneGate, Monotone.interpretation]
    simp [Monotone.railBitString, h0]
  · have hlen : (List.ofFn x).length = n := List.length_ofFn
    by_cases hodd : k.1 % 2 = 1
    · simp only [h0, ↓reduceDIte, hodd, ↓reduceIte, Fin.append_left]
      have hrw : (Monotone.railBits (List.ofFn x)).getD k.1 false =
          (Monotone.railBits (List.ofFn x)).getD (Monotone.railWire true ((k.1 - 1) / 2)) false :=
        congrArg (fun m => (Monotone.railBits (List.ofFn x)).getD m false)
          (by simp [Monotone.railWire]; omega)
      rw [Monotone.railBitString, hrw, Monotone.getD_railBits_true _ (by omega)]
      have hi : (k.1 - 1) / 2 < n := by omega
      simp only [dualInput_castAdd, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
    · simp only [h0, ↓reduceDIte, hodd, ↓reduceIte, Fin.append_left]
      have hrw : (Monotone.railBits (List.ofFn x)).getD k.1 false =
          (Monotone.railBits (List.ofFn x)).getD (Monotone.railWire false ((k.1 - 2) / 2)) false :=
        congrArg (fun m => (Monotone.railBits (List.ofFn x)).getD m false)
          (by simp [Monotone.railWire]; omega)
      rw [Monotone.railBitString, hrw, Monotone.getD_railBits_false _ (by omega)]
      have hi : (k.1 - 2) / 2 < n := by omega
      simp only [dualInput_natAdd, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]

/-- Translate any Boolean circuit `c : Circuit Boolean.signature n m` (with internal NOT gates)
into an equivalent `DeMorganCircuit n m` of size `2 * c.size + 1`. -/
@[expose] def booleanToDeMorgan {n m : ℕ} (c : Circuit Boolean.signature n m) :
    DeMorganCircuit n m :=
  (Monotone.dualRail c).comp (railAdapter n)

theorem size_booleanToDeMorgan {n m : ℕ} (c : Circuit Boolean.signature n m) :
    (booleanToDeMorgan c).size = 2 * c.size + 1 := by
  simp only [booleanToDeMorgan, Circuit.size_comp, Monotone.size_dualRail, size_railAdapter]
  omega

theorem eval_booleanToDeMorgan {n m : ℕ} (c : Circuit Boolean.signature n m)
    (x : BitString n) (j : Fin m) :
    (booleanToDeMorgan c).eval Monotone.interpretation (dualInput x) j =
      c.eval Boolean.interpretation x j := by
  rw [booleanToDeMorgan, Circuit.eval_comp, eval_railAdapter, Monotone.eval_dualRail]

/-- Input-embedding adapter mapping `n₁` variables via `φ : Fin n₁ → Option (Fin n₂)` (`none`
maps the variable to constant `false`, so its positive literal is `false` and negative literal is
`true`). Uses 2 constant gates (`false` and `true`). -/
@[expose] def embedAdapter {n₁ n₂ : ℕ} (φ : Fin n₁ → Option (Fin n₂)) :
    Circuit Monotone.signature (n₂ + n₂) (n₁ + n₁) :=
  (Circuit.wiring Monotone.signature fun k : Fin (n₁ + n₁) =>
    Fin.addCases
      (fun i => match φ i with
        | none => Fin.castAdd 1 (Fin.natAdd (n₂ + n₂) 0)
        | some v => Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd n₂ v)))
      (fun i => match φ i with
        | none => Fin.natAdd (n₂ + n₂ + 1) 0
        | some v => Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd n₂ v)))
      k).comp
    (((Circuit.id Monotone.signature (n₂ + n₂)).append
        (Circuit.oneGate (Op.const false) Fin.elim0)).append
      (Circuit.oneGate (Op.const true) Fin.elim0))

/-- Embed a `DeMorganCircuit n₁ m` into `n₂` variables along `φ : Fin n₁ → Option (Fin n₂)`. -/
@[expose] def embedDeMorgan {n₁ n₂ m : ℕ} (φ : Fin n₁ → Option (Fin n₂))
    (C : DeMorganCircuit n₁ m) : DeMorganCircuit n₂ m :=
  C.comp (embedAdapter φ)

theorem size_embedDeMorgan {n₁ n₂ m : ℕ} (φ : Fin n₁ → Option (Fin n₂))
    (C : DeMorganCircuit n₁ m) : (embedDeMorgan φ C).size = C.size + 2 := by
  simp only [embedDeMorgan, embedAdapter, Circuit.size_comp, Circuit.size_wiring,
    Circuit.size_append, Circuit.size_oneGate]
  omega

theorem eval_embedDeMorgan {n₁ n₂ m : ℕ} (φ : Fin n₁ → Option (Fin n₂))
    (C : DeMorganCircuit n₁ m) (x : BitString n₂) (j : Fin m) :
    (embedDeMorgan φ C).eval Monotone.interpretation (dualInput x) j =
      C.eval Monotone.interpretation
        (dualInput fun i => (φ i).elim false x) j := by
  rw [embedDeMorgan, Circuit.eval_comp]
  congr 1
  funext k
  simp only [embedAdapter, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
    Function.comp_apply, Function.comp_id]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [Fin.addCases_left, dualInput_castAdd]
    cases hφ : φ i <;>
      simp only [Fin.append_left, Fin.append_right, Circuit.eval_oneGate, Monotone.interpretation,
        Option.elim_none, Option.elim_some, dualInput_castAdd]
  · simp only [Fin.addCases_right, dualInput_natAdd]
    cases hφ : φ i <;>
      simp only [Fin.append_left, Fin.append_right, Circuit.eval_oneGate, Monotone.interpretation,
        Option.elim_none, Option.elim_some, dualInput_natAdd, Bool.not_false]

/-- The set of target variables referenced by `φ : Fin n₁ → Option (Fin n₂)`. -/
@[expose] def embedSupport {n₁ n₂ : ℕ} (φ : Fin n₁ → Option (Fin n₂)) : Finset (Fin n₂) :=
  Finset.univ.biUnion fun i : Fin n₁ => (φ i).elim ∅ ({·})

theorem card_embedSupport_le {n₁ n₂ : ℕ} (φ : Fin n₁ → Option (Fin n₂)) :
    (embedSupport φ).card ≤ n₁ := by
  calc (embedSupport φ).card
      ≤ ∑ i : Fin n₁, ((φ i).elim (∅ : Finset (Fin n₂)) ({·})).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin n₁, 1 := Finset.sum_le_sum fun i _ => by cases φ i <;> simp
    _ = n₁ := by simp

/-- Every term produced by `embedDeMorgan φ C` has its negated variables contained in
`embedSupport φ`. -/
theorem neg_subset_of_mem_producedTermsAt_embedDeMorgan {n₁ n₂ m : ℕ}
    (φ : Fin n₁ → Option (Fin n₂)) (C : DeMorganCircuit n₁ m) (j : Fin m) :
    ∀ t ∈ (embedDeMorgan φ C).producedTermsAt j, t.neg ⊆ embedSupport φ := by
  rw [DeMorganCircuit.producedTermsAt_eq, embedDeMorgan, Circuit.eval_comp]
  have hsub : ∀ i : Fin (n₁ + n₁), ∀ t ∈ (embedAdapter φ).eval (termInterpretation n₂)
      (literalTerms n₂) i, t.neg ⊆ embedSupport φ := by
    intro k
    simp only [embedAdapter, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
      Function.comp_apply, Function.comp_id]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [Fin.addCases_left]
      cases hφ : φ i with
      | none =>
        simp [Fin.append_left, Fin.append_right, Circuit.eval_oneGate,
          termInterpretation_const_false]
      | some v =>
        intro t ht
        simp only [Fin.append_left, literalTerms_castAdd, Finset.mem_singleton] at ht
        subst ht; simp [Term.posLit_neg]
    · simp only [Fin.addCases_right]
      cases hφ : φ i with
      | none =>
        intro t ht
        simp only [Fin.append_right, Circuit.eval_oneGate, termInterpretation_const_true,
          Finset.mem_singleton] at ht
        subst ht; simp [Term.one_neg]
      | some v =>
        intro t ht
        simp only [Fin.append_left, literalTerms_natAdd, Finset.mem_singleton] at ht
        subst ht
        intro u hu
        simp only [Term.negLit_neg, Finset.mem_singleton] at hu
        subst hu
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hφ]⟩
  exact program_trace_term_inv C.program (fun t => t.neg ⊆ embedSupport φ)
    (by simp [Term.one_neg])
    (fun t₁ t₂ h₁ h₂ => Finset.union_subset h₁ h₂) _ hsub (C.outputs j)

/-- Consequently, every term produced by `embedDeMorgan φ C` has `negCount ≤ n₁`. -/
theorem negCount_le_of_mem_producedTermsAt_embedDeMorgan {n₁ n₂ m : ℕ}
    (φ : Fin n₁ → Option (Fin n₂)) (C : DeMorganCircuit n₁ m) (j : Fin m)
    {t : Term n₂} (ht : t ∈ (embedDeMorgan φ C).producedTermsAt j) :
    t.negCount ≤ n₁ :=
  (Finset.card_le_card (neg_subset_of_mem_producedTermsAt_embedDeMorgan φ C j t ht)).trans
    (card_embedSupport_le φ)

/-- Multi-output sufficient condition for `HasNegWidthMulti`: if every produced term at every output
has `negCount ≤ w`, then `C` has multi-output negation width at most `w`. -/
theorem hasNegWidthMulti_of_forall_negCount_le {n m w : ℕ} (C : DeMorganCircuit n m)
    (f : Fin m → BooleanFunction n)
    (hC : ∀ j x, C.eval Monotone.interpretation (dualInput x) j = f j x)
    (hw : ∀ j, ∀ t ∈ C.producedTermsAt j, t.negCount ≤ w) :
    C.HasNegWidthMulti f w := by
  intro j p hp
  have hsingle : ∀ x, evalTermSet (C.producedTermsAt j) x = f j x := fun x => by
    rw [C.evalTermSet_producedTermsAt, hC j x]
  obtain ⟨t, ht, hext⟩ := exists_extension_of_evalTermSet hsingle hp
  exact ⟨t, ht, hext, hw j t ht⟩

/-- Constant-false `m`-output `DeMorganCircuit` of size 1. -/
@[expose] def constFalseDeMorgan (n m : ℕ) : DeMorganCircuit n m :=
  (Circuit.wiring Monotone.signature fun _ : Fin m => (0 : Fin 1)).comp
    (Circuit.oneGate (Op.const false) Fin.elim0)

theorem size_constFalseDeMorgan (n m : ℕ) : (constFalseDeMorgan n m).size = 1 := by
  simp [constFalseDeMorgan]

theorem eval_constFalseDeMorgan (n m : ℕ) (x : BitString n) (j : Fin m) :
    (constFalseDeMorgan n m).eval Monotone.interpretation (dualInput x) j = false := by
  simp [constFalseDeMorgan, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_oneGate,
    Monotone.interpretation]

theorem producedTermsAt_constFalseDeMorgan (n m : ℕ) (j : Fin m) :
    (constFalseDeMorgan n m).producedTermsAt j = ∅ := by
  simp [DeMorganCircuit.producedTermsAt_eq, constFalseDeMorgan, Circuit.eval_comp,
    Circuit.eval_wiring, Circuit.eval_oneGate, termInterpretation_const_false]

/-- Pointwise OR layer on `(m + m)` inputs producing `m` outputs using `m` OR gates. -/
@[expose] def pointwiseOrLayer : (m : ℕ) → Circuit Monotone.signature (m + m) m
  | 0 => Circuit.wiring Monotone.signature Fin.elim0
  | m + 1 =>
    (Circuit.wiring Monotone.signature fun j : Fin (m + 1) =>
      Fin.cases (Fin.castAdd m 0) (Fin.natAdd 1) j).comp
      (((Circuit.oneGate Op.or (fun i : Fin 2 => i)).comp
          (Circuit.wiring Monotone.signature fun i : Fin 2 =>
            if i = 0 then Fin.castAdd (m + 1) 0 else Fin.natAdd (m + 1) 0)).append
        ((pointwiseOrLayer m).comp
          (Circuit.wiring Monotone.signature fun k : Fin (m + m) =>
            Fin.addCases (fun i => Fin.castAdd (m + 1) i.succ)
              (fun i => Fin.natAdd (m + 1) i.succ) k)))

theorem size_pointwiseOrLayer : ∀ m, (pointwiseOrLayer m).size = m
  | 0 => by simp [pointwiseOrLayer]
  | m + 1 => by
    simp only [pointwiseOrLayer, Circuit.size_comp, Circuit.size_wiring, Circuit.size_append,
      Circuit.size_oneGate, size_pointwiseOrLayer m]
    omega

theorem eval_pointwiseOrLayer {U : Type*} (I : Interpretation Monotone.signature U) :
    ∀ (m : ℕ) (a b : Fin m → U) (j : Fin m),
      (pointwiseOrLayer m).eval I (Fin.append a b) j =
        I Op.or (fun i : Fin 2 => if i = 0 then a j else b j)
  | 0, _, _, j => j.elim0
  | m + 1, a, b, j => by
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [pointwiseOrLayer, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
        Function.comp_apply, Fin.cases_zero, Fin.append_left, Circuit.eval_oneGate]
      congr 1; funext i
      fin_cases i
      · simp only [Fin.zero_eta, ↓reduceIte, Fin.append_left]
      · simp only [Fin.mk_one, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, Fin.append_right]
    · simp only [pointwiseOrLayer, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
        Function.comp_apply, Fin.cases_succ, Fin.append_right]
      have harg : (Fin.append a b ∘ fun k : Fin (m + m) =>
          Fin.addCases (fun i => Fin.castAdd (m + 1) i.succ)
            (fun i => Fin.natAdd (m + 1) i.succ) k) =
          Fin.append (fun i => a i.succ) (fun i => b i.succ) := by
        funext k
        refine Fin.addCases (fun i => ?_) (fun i => ?_) k
        · simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left]
        · simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right]
      rw [harg, eval_pointwiseOrLayer I m]

/-- Pointwise OR of two `m`-output `DeMorganCircuit`s on the same `n` variables. -/
@[expose] def pointwiseOrDeMorgan {n m : ℕ} (C₁ C₂ : DeMorganCircuit n m) :
    DeMorganCircuit n m :=
  (pointwiseOrLayer m).comp (C₁.append C₂)

theorem size_pointwiseOrDeMorgan {n m : ℕ} (C₁ C₂ : DeMorganCircuit n m) :
    (pointwiseOrDeMorgan C₁ C₂).size = C₁.size + C₂.size + m := by
  simp only [pointwiseOrDeMorgan, Circuit.size_comp, Circuit.size_append, size_pointwiseOrLayer]

theorem eval_pointwiseOrDeMorgan {n m : ℕ} (C₁ C₂ : DeMorganCircuit n m) (x : BitString n)
    (j : Fin m) :
    (pointwiseOrDeMorgan C₁ C₂).eval Monotone.interpretation (dualInput x) j =
      (C₁.eval Monotone.interpretation (dualInput x) j ||
        C₂.eval Monotone.interpretation (dualInput x) j) := by
  rw [pointwiseOrDeMorgan, Circuit.eval_comp, Circuit.eval_append, eval_pointwiseOrLayer]
  simp [Monotone.interpretation]

theorem producedTermsAt_pointwiseOrDeMorgan {n m : ℕ} (C₁ C₂ : DeMorganCircuit n m) (j : Fin m) :
    (pointwiseOrDeMorgan C₁ C₂).producedTermsAt j =
      C₁.producedTermsAt j ∪ C₂.producedTermsAt j := by
  rw [DeMorganCircuit.producedTermsAt_eq, pointwiseOrDeMorgan, Circuit.eval_comp,
    Circuit.eval_append, eval_pointwiseOrLayer]
  simp [termInterpretation_or, DeMorganCircuit.producedTermsAt_eq]

/-- Pointwise OR of a list of `m`-output `DeMorganCircuit`s on the same `n` variables. -/
@[expose] def orListDeMorgan {n m : ℕ} : List (DeMorganCircuit n m) → DeMorganCircuit n m
  | [] => constFalseDeMorgan n m
  | [C] => C
  | C :: Cs => pointwiseOrDeMorgan C (orListDeMorgan Cs)

theorem size_orListDeMorgan_le {n m : ℕ} : ∀ (L : List (DeMorganCircuit n m)),
    (orListDeMorgan L).size ≤ (L.map Circuit.size).sum + L.length * m + 1
  | [] => by simp [orListDeMorgan, size_constFalseDeMorgan]
  | [C] => by simp only [orListDeMorgan, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil]; omega
  | C₁ :: C₂ :: Cs => by
    have ih := size_orListDeMorgan_le (C₂ :: Cs)
    simp only [orListDeMorgan, size_pointwiseOrDeMorgan, List.map_cons, List.sum_cons,
      List.length_cons] at ih ⊢
    nlinarith

theorem eval_orListDeMorgan {n m : ℕ} : ∀ (L : List (DeMorganCircuit n m)) (x : BitString n)
    (j : Fin m),
    (orListDeMorgan L).eval Monotone.interpretation (dualInput x) j =
      L.any (fun C => C.eval Monotone.interpretation (dualInput x) j)
  | [], x, j => by simp [orListDeMorgan, eval_constFalseDeMorgan]
  | [C], x, j => by simp [orListDeMorgan]
  | C₁ :: C₂ :: Cs, x, j => by
    simp only [orListDeMorgan, eval_pointwiseOrDeMorgan]
    rw [eval_orListDeMorgan (C₂ :: Cs) x j]
    simp [List.any_cons]

theorem mem_producedTermsAt_orListDeMorgan {n m : ℕ} :
    ∀ (L : List (DeMorganCircuit n m)) (j : Fin m) {t : Term n},
      t ∈ (orListDeMorgan L).producedTermsAt j → ∃ C ∈ L, t ∈ C.producedTermsAt j
  | [], j, t, ht => by simp [orListDeMorgan, producedTermsAt_constFalseDeMorgan] at ht
  | [C], j, t, ht => ⟨C, by simp, ht⟩
  | C₁ :: C₂ :: Cs, j, t, ht => by
    simp only [orListDeMorgan, producedTermsAt_pointwiseOrDeMorgan, Finset.mem_union] at ht
    rcases ht with h1 | h2
    · exact ⟨C₁, by simp, h1⟩
    · obtain ⟨C, hCL, htC⟩ := mem_producedTermsAt_orListDeMorgan (C₂ :: Cs) j h2
      exact ⟨C, List.mem_cons_of_mem _ hCL, htC⟩

/-- Concatenate a family of `k` circuits `Cs : Fin k → DeMorganCircuit n m` into one
`DeMorganCircuit n (k * m)` with ZERO additional gates. -/
@[expose] def concatDeMorgan {n m : ℕ} :
    ∀ {k : ℕ}, (Fin k → DeMorganCircuit n m) → DeMorganCircuit n (k * m)
  | 0, _ => Circuit.wiring Monotone.signature fun i : Fin (0 * m) =>
      (i.cast (Nat.zero_mul m)).elim0
  | k + 1, Cs =>
    (Circuit.wiring Monotone.signature fun idx : Fin ((k + 1) * m) =>
      let p := finProdFinEquiv.symm idx
      Fin.cases (Fin.castAdd (k * m) p.2)
        (fun i => Fin.natAdd m (finProdFinEquiv (i, p.2))) p.1).comp
      ((Cs 0).append (concatDeMorgan (fun i : Fin k => Cs i.succ)))

theorem size_concatDeMorgan {n m : ℕ} :
    ∀ {k : ℕ} (Cs : Fin k → DeMorganCircuit n m),
      (concatDeMorgan Cs).size = ∑ i : Fin k, (Cs i).size
  | 0, _ => by simp [concatDeMorgan]
  | k + 1, Cs => by
    simp only [concatDeMorgan, Circuit.size_comp, Circuit.size_wiring, Circuit.size_append,
      size_concatDeMorgan, Fin.sum_univ_succ]
    omega

theorem eval_concatDeMorgan {n m : ℕ} {U : Type*} (I : Interpretation Monotone.signature U) :
    ∀ {k : ℕ} (Cs : Fin k → DeMorganCircuit n m) (inp : Fin (n + n) → U) (i : Fin k) (j : Fin m),
      (concatDeMorgan Cs).eval I inp (finProdFinEquiv (i, j)) = (Cs i).eval I inp j
  | 0, _, _, i, _ => i.elim0
  | k + 1, Cs, inp, i, j => by
    simp only [concatDeMorgan, Circuit.eval_comp, Circuit.eval_wiring, Circuit.eval_append,
      Function.comp_apply, Equiv.symm_apply_apply]
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [Fin.append_left]
    · simp only [Fin.cases_succ, Fin.append_right]
      exact eval_concatDeMorgan I (fun r => Cs r.succ) inp i' j

end DeMorganAdapters

/-! ### Part 2: `ZMod q` Arithmetic Simulation in `O((clog 2 q) ^ 2)` Boolean Gates -/

section ZModSimulation

open Cslib.Circuits.Boolean

/-- Canonical `w`-bit unsigned representation of `z : ZMod q`. -/
private def zmodBV (q w : ℕ) (z : ZMod q) : BitVec w :=
  BitVec.ofNat w z.val

private theorem zmodBV_toNat {q w : ℕ} [NeZero q] (hqw : q ≤ 2 ^ w) (z : ZMod q) :
    (zmodBV q w z).toNat = z.val := by
  simp only [zmodBV, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (z.val_lt.trans_le hqw)

/-- One shift-and-subtract modular reduction step at bit position `i` on width `w + w`. -/
private def modStep (q w i : ℕ) (r : BitVec (w + w)) : BitVec (w + w) :=
  let d := BitVec.ofNat (w + w) (q * 2 ^ i)
  if r.ult d then r else r - d

private theorem modStep_spec {q w i : ℕ} (hqw : q ≤ 2 ^ w) (hi : i < w) {r : BitVec (w + w)}
    (hr : r.toNat < q * 2 ^ (i + 1)) :
    (modStep q w i r).toNat < q * 2 ^ i ∧ (modStep q w i r).toNat % q = r.toNat % q := by
  have hd_lt : q * 2 ^ i < 2 ^ (w + w) := by
    have h2 : 2 ^ i < 2 ^ w := Nat.pow_lt_pow_right (by omega) hi
    calc q * 2 ^ i < 2 ^ w * 2 ^ w :=
          Nat.mul_lt_mul_of_le_of_lt hqw h2 (by positivity)
      _ = 2 ^ (w + w) := (pow_add 2 w w).symm
  have hd_val : (BitVec.ofNat (w + w) (q * 2 ^ i)).toNat = q * 2 ^ i := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd_lt]
  simp only [modStep]
  by_cases hlt : r.toNat < q * 2 ^ i
  · have hult : r.ult (BitVec.ofNat (w + w) (q * 2 ^ i)) = true := by
      simp [BitVec.ult, hd_val, hlt]
    simp only [hult, ↓reduceIte]
    exact ⟨hlt, trivial⟩
  · have hge : q * 2 ^ i ≤ r.toNat := Nat.le_of_not_lt hlt
    have hult : r.ult (BitVec.ofNat (w + w) (q * 2 ^ i)) = false := by
      simp [BitVec.ult, hd_val, hlt]
    simp only [hult, Bool.false_eq_true, ↓reduceIte]
    have hsub : (r - BitVec.ofNat (w + w) (q * 2 ^ i)).toNat = r.toNat - q * 2 ^ i := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hd_val]; exact hge), hd_val]
    rw [hsub]
    have h2 : q * 2 ^ (i + 1) = q * 2 ^ i + q * 2 ^ i := by rw [pow_succ]; ring
    refine ⟨by omega, ?_⟩
    have hadd : (r.toNat - q * 2 ^ i) + q * 2 ^ i = r.toNat := Nat.sub_add_cancel hge
    rw [← hadd, Nat.add_mul_mod_self_left, Nat.add_sub_cancel]

/-- Iterative shift-and-subtract reduction from bit `k - 1` down to `0`. -/
private def modRedDown (q w : ℕ) : ℕ → BitVec (w + w) → BitVec (w + w)
  | 0, r => r
  | k + 1, r => modRedDown q w k (modStep q w k r)

private theorem modRedDown_spec {q w : ℕ} (hqw : q ≤ 2 ^ w) :
    ∀ k ≤ w, ∀ r : BitVec (w + w), r.toNat < q * 2 ^ k →
      (modRedDown q w k r).toNat < q ∧ (modRedDown q w k r).toNat % q = r.toNat % q
  | 0, _, r, hr => by
    simp only [modRedDown, pow_zero, mul_one] at hr ⊢
    exact ⟨hr, trivial⟩
  | k + 1, hk, r, hr => by
    obtain ⟨h1, h2⟩ := modStep_spec hqw (by omega) hr
    obtain ⟨h3, h4⟩ := modRedDown_spec hqw k (by omega) (modStep q w k r) h1
    exact ⟨h3, h4.trans h2⟩

private theorem synthesis_modStep {n q w i : ℕ} {s : Set (BooleanFunction n)}
    (r : BitString n → BitVec (w + w))
    (hr : ∀ b : Fin (w + w), (fun x => (r x).getLsbD b.val) ∈ s) :
    Synthesis Boolean.interpretation s (wordWires fun x => modStep q w i (r x))
      (46 * w + 3) := by
  let d : BitVec (w + w) := BitVec.ofNat (w + w) (q * 2 ^ i)
  let b0 := Synthesis.Builder.start Boolean.interpretation s
  let b1 := b0.add (Synthesis.word_const (n := n) (w := w + w) d)
  let b2 := b1.add (Synthesis.word_ult r (fun _ => d)
    (fun j => Or.inl (hr j)) (fun j => Or.inr ⟨j, rfl⟩))
  let b3 := b2.add (Synthesis.word_sub r (fun _ => d)
    (fun j => Or.inl (Or.inl (hr j))) (fun j => Or.inl (Or.inr ⟨j, rfl⟩)))
  let b4 := b3.add (Synthesis.word_mux r (fun x => r x - d) (fun x => (r x).ult d)
    (Or.inl (Or.inr rfl))
    (fun j => Or.inl (Or.inl (Or.inl (hr j))))
    (fun j => Or.inr ⟨j, rfl⟩))
  refine b4.finish ?_ ?_
  · rintro _ ⟨j, rfl⟩
    exact Or.inr ⟨j, rfl⟩
  · change 0 + (w + w) + (5 * (w + w) + 2) + (13 * (w + w) + 1) + 4 * (w + w) ≤ 46 * w + 3
    omega

private theorem synthesis_modRedDown {n q w : ℕ} {s : Set (BooleanFunction n)} :
    ∀ (k : ℕ) (r : BitString n → BitVec (w + w)),
      (∀ b : Fin (w + w), (fun x => (r x).getLsbD b.val) ∈ s) →
      Synthesis Boolean.interpretation s (wordWires fun x => modRedDown q w k (r x))
        (k * (46 * w + 3))
  | 0, r, hr => by
    rw [zero_mul]
    exact Synthesis.of_subset fun _ ⟨j, hj⟩ => hj ▸ hr j
  | k + 1, r, hr => by
    have h1 := synthesis_modStep (q := q) (w := w) (i := k) r hr
    have h2 := synthesis_modRedDown (q := q) (w := w)
      (s := s ∪ wordWires fun x => modStep q w k (r x))
      k (fun x => modStep q w k (r x)) (fun j => Or.inr ⟨j, rfl⟩)
    exact (h1.comp h2).mono Set.Subset.rfl Set.subset_union_right (by ring_nf; omega)

/-- Per-gate Boolean cost for simulating `ZMod q` arithmetic at bit-width `w`. -/
@[expose] def zmodGateCost (w : ℕ) : ℕ := 300 * (w + 1) ^ 2

theorem zmodGateCost_eq (w : ℕ) : zmodGateCost w = 300 * (w + 1) ^ 2 := rfl

private theorem synthesis_zmod_add {n q w : ℕ} [NeZero q] (hqw : q ≤ 2 ^ w) (hw : 1 ≤ w)
    {s : Set (BooleanFunction n)} (hz : (fun _ => false) ∈ s)
    (a b : BitString n → ZMod q)
    (ha : ∀ j : Fin w, (fun x => (zmodBV q w (a x)).getLsbD j.val) ∈ s)
    (hb : ∀ j : Fin w, (fun x => (zmodBV q w (b x)).getLsbD j.val) ∈ s) :
    Synthesis Boolean.interpretation s
      (wordWires fun x => zmodBV q w (a x + b x)) (zmodGateCost w) := by
  have haW : wordWires (fun x => (zmodBV q w (a x)).setWidth (w + w)) ⊆ s :=
    wordWires_setWidth_subset (fun _ ⟨j, hj⟩ => hj ▸ ha j) hz
  have hbW : wordWires (fun x => (zmodBV q w (b x)).setWidth (w + w)) ⊆ s :=
    wordWires_setWidth_subset (fun _ ⟨j, hj⟩ => hj ▸ hb j) hz
  let b0 := Synthesis.Builder.start Boolean.interpretation s
  let b1 := b0.add (Synthesis.word_add
    (fun x => (zmodBV q w (a x)).setWidth (w + w))
    (fun x => (zmodBV q w (b x)).setWidth (w + w))
    (fun j => haW ⟨j, rfl⟩) (fun j => hbW ⟨j, rfl⟩))
  let b2 := b1.add (synthesis_modStep (q := q) (w := w) (i := 0)
    (fun x => (zmodBV q w (a x)).setWidth (w + w) + (zmodBV q w (b x)).setWidth (w + w))
    (fun j => Or.inr ⟨j, rfl⟩))
  have heq : ∀ x,
      (modStep q w 0 ((zmodBV q w (a x)).setWidth (w + w) +
        (zmodBV q w (b x)).setWidth (w + w))).setWidth w = zmodBV q w (a x + b x) := by
    intro x
    apply BitVec.eq_of_toNat_eq
    have h2w : 2 ≤ 2 ^ w := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
    have hsum_lt : (a x).val + (b x).val < 2 ^ (w + w) := by
      calc (a x).val + (b x).val < q + q := Nat.add_lt_add (a x).val_lt (b x).val_lt
        _ = q * 2 := by ring
        _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul hqw h2w
        _ = 2 ^ (w + w) := (pow_add 2 w w).symm
    have hq2w : q ≤ 2 ^ (w + w) := hqw.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hsum_toNat :
        ((zmodBV q w (a x)).setWidth (w + w) + (zmodBV q w (b x)).setWidth (w + w)).toNat =
          (a x).val + (b x).val := by
      rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        zmodBV_toNat hqw, zmodBV_toNat hqw,
        Nat.mod_eq_of_lt ((a x).val_lt.trans_le hq2w),
        Nat.mod_eq_of_lt ((b x).val_lt.trans_le hq2w),
        Nat.mod_eq_of_lt hsum_lt]
    have hspec := modStep_spec (q := q) (w := w) (i := 0) hqw hw
      (r := (zmodBV q w (a x)).setWidth (w + w) + (zmodBV q w (b x)).setWidth (w + w))
      (by rw [hsum_toNat]; have := (a x).val_lt; have := (b x).val_lt; omega)
    rw [BitVec.toNat_setWidth, zmodBV_toNat hqw, ZMod.val_add]
    have hlt_q : (modStep q w 0 ((zmodBV q w (a x)).setWidth (w + w) +
        (zmodBV q w (b x)).setWidth (w + w))).toNat < q := by simpa using hspec.1
    rw [Nat.mod_eq_of_lt (hlt_q.trans_le hqw), ← Nat.mod_eq_of_lt hlt_q, hspec.2, hsum_toNat]
  refine b2.finish ?_ ?_
  · rintro _ ⟨j, rfl⟩
    have hsub := wordWires_setWidth_subset (v := w) (s := b2.wires)
      (value := fun x => modStep q w 0
        ((zmodBV q w (a x)).setWidth (w + w) + (zmodBV q w (b x)).setWidth (w + w)))
      (fun _ ⟨k, hk⟩ => hk ▸ Or.inr ⟨k, rfl⟩) (Or.inl (Or.inl hz))
    have := hsub ⟨j, rfl⟩
    simpa only [heq] using this
  · change 0 + (12 * (w + w) + 1) + (46 * w + 3) ≤ 300 * (w + 1) ^ 2
    nlinarith

private theorem synthesis_zmod_mul {n q w : ℕ} [NeZero q] (hqw : q ≤ 2 ^ w)
    {s : Set (BooleanFunction n)} (hz : (fun _ => false) ∈ s)
    (a b : BitString n → ZMod q)
    (ha : ∀ j : Fin w, (fun x => (zmodBV q w (a x)).getLsbD j.val) ∈ s)
    (hb : ∀ j : Fin w, (fun x => (zmodBV q w (b x)).getLsbD j.val) ∈ s) :
    Synthesis Boolean.interpretation s
      (wordWires fun x => zmodBV q w (a x * b x)) (zmodGateCost w) := by
  let b0 := Synthesis.Builder.start Boolean.interpretation s
  let b1 := b0.add (Synthesis.word_mul_karatsuba
    (fun x => zmodBV q w (a x)) (fun x => zmodBV q w (b x)) ha hb hz)
  let b2 := b1.add (synthesis_modRedDown (q := q) (w := w) w
    (fun x => (zmodBV q w (a x)).setWidth (w + w) * (zmodBV q w (b x)).setWidth (w + w))
    (fun j => Or.inr ⟨j, rfl⟩))
  have heq : ∀ x,
      (modRedDown q w w ((zmodBV q w (a x)).setWidth (w + w) *
        (zmodBV q w (b x)).setWidth (w + w))).setWidth w = zmodBV q w (a x * b x) := by
    intro x
    apply BitVec.eq_of_toNat_eq
    have hprod_lt : (a x).val * (b x).val < q * 2 ^ w :=
      Nat.mul_lt_mul_of_lt_of_le (a x).val_lt ((b x).val_lt.le.trans hqw) (by positivity)
    have hprod_lt2 : (a x).val * (b x).val < 2 ^ (w + w) := by
      calc (a x).val * (b x).val < q * 2 ^ w := hprod_lt
        _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ hqw
        _ = 2 ^ (w + w) := (pow_add 2 w w).symm
    have hq2w : q ≤ 2 ^ (w + w) := hqw.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hprod_toNat :
        ((zmodBV q w (a x)).setWidth (w + w) * (zmodBV q w (b x)).setWidth (w + w)).toNat =
          (a x).val * (b x).val := by
      rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        zmodBV_toNat hqw, zmodBV_toNat hqw,
        Nat.mod_eq_of_lt ((a x).val_lt.trans_le hq2w),
        Nat.mod_eq_of_lt ((b x).val_lt.trans_le hq2w),
        Nat.mod_eq_of_lt hprod_lt2]
    have hspec := modRedDown_spec hqw w le_rfl
      ((zmodBV q w (a x)).setWidth (w + w) * (zmodBV q w (b x)).setWidth (w + w))
      (by rw [hprod_toNat]; exact hprod_lt)
    rw [BitVec.toNat_setWidth, zmodBV_toNat hqw, ZMod.val_mul]
    rw [Nat.mod_eq_of_lt (hspec.1.trans_le hqw), ← Nat.mod_eq_of_lt hspec.1, hspec.2, hprod_toNat]
  refine b2.finish ?_ ?_
  · rintro _ ⟨j, rfl⟩
    have hsub := wordWires_setWidth_subset (v := w) (s := b2.wires)
      (value := fun x => modRedDown q w w
        ((zmodBV q w (a x)).setWidth (w + w) * (zmodBV q w (b x)).setWidth (w + w)))
      (fun _ ⟨k, hk⟩ => hk ▸ Or.inr ⟨k, rfl⟩) (Or.inl (Or.inl hz))
    have := hsub ⟨j, rfl⟩
    simpa only [heq] using this
  · have hkar := Karatsuba.gates_add_one_lt w
    change 0 + Karatsuba.gates w + w * (46 * w + 3) ≤ 300 * (w + 1) ^ 2
    nlinarith

/-- Simulate an arbitrary arithmetic program over `R` interpreted in `ZMod q` via `φ : R → ZMod q`
at cost `zmodGateCost w` Boolean gates per arithmetic gate. -/
private theorem synthesis_arithProgram_zmod {R : Type*} {n q w N g : ℕ} [NeZero q]
    (hqw : q ≤ 2 ^ w) (hw : 1 ≤ w) (φ : R → ZMod q)
    {s : Set (BooleanFunction n)} (hz : (fun _ => false) ∈ s)
    (p : Program (arithSignature R) N g) (inp : Fin N → BitString n → ZMod q)
    (hinp : ∀ i (j : Fin w), (fun x => (zmodBV q w (inp i x)).getLsbD j.val) ∈ s) :
    Synthesis Boolean.interpretation s
      (Set.range fun wj : Wire N g × Fin w =>
        fun x => (zmodBV q w (p.trace (arithInterpretationWith R φ)
          (fun i => inp i x) wj.1)).getLsbD wj.2.val)
      (g * zmodGateCost w) := by
  induction p with
  | empty =>
    rw [zero_mul]
    refine Synthesis.of_subset ?_
    rintro _ ⟨⟨wire, j⟩, rfl⟩
    cases wire with
    | input i => exact hinp i j
    | gate k => exact k.elim0
  | @gate g p line ih =>
    let T : Set (BooleanFunction n) :=
      Set.range fun wj : Wire N g × Fin w =>
        fun x => (zmodBV q w (p.trace (arithInterpretationWith R φ)
          (fun i => inp i x) wj.1)).getLsbD wj.2.val
    let nextVal : BitString n → ZMod q := fun x =>
      arithInterpretationWith R φ line.op
        (fun a => p.trace (arithInterpretationWith R φ) (fun i => inp i x) (line.wires a))
    have hnew : Synthesis Boolean.interpretation (s ∪ T)
        (wordWires fun x => zmodBV q w (nextVal x)) (zmodGateCost w) := by
      rcases line with ⟨op, wires⟩
      cases op with
      | const c =>
        have hwc := Synthesis.word_const (n := n) (s := s ∪ T) (zmodBV q w (φ c))
        refine hwc.mono Set.Subset.rfl ?_ (by simp [zmodGateCost]; nlinarith)
        rintro _ ⟨j, rfl⟩
        exact ⟨j, by simp [nextVal, arithInterpretationWith]⟩
      | add =>
        have ha : ∀ j : Fin w, (fun x => (zmodBV q w (p.trace (arithInterpretationWith R φ)
            (fun i => inp i x) (wires 0))).getLsbD j.val) ∈ s ∪ T :=
          fun j => Or.inr ⟨(wires 0, j), rfl⟩
        have hb : ∀ j : Fin w, (fun x => (zmodBV q w (p.trace (arithInterpretationWith R φ)
            (fun i => inp i x) (wires 1))).getLsbD j.val) ∈ s ∪ T :=
          fun j => Or.inr ⟨(wires 1, j), rfl⟩
        simpa [nextVal, arithInterpretationWith] using
          synthesis_zmod_add hqw hw (Or.inl hz) _ _ ha hb
      | mul =>
        have ha : ∀ j : Fin w, (fun x => (zmodBV q w (p.trace (arithInterpretationWith R φ)
            (fun i => inp i x) (wires 0))).getLsbD j.val) ∈ s ∪ T :=
          fun j => Or.inr ⟨(wires 0, j), rfl⟩
        have hb : ∀ j : Fin w, (fun x => (zmodBV q w (p.trace (arithInterpretationWith R φ)
            (fun i => inp i x) (wires 1))).getLsbD j.val) ∈ s ∪ T :=
          fun j => Or.inr ⟨(wires 1, j), rfl⟩
        simpa [nextVal, arithInterpretationWith] using
          synthesis_zmod_mul hqw (Or.inl hz) _ _ ha hb
    refine (ih.comp hnew).mono Set.Subset.rfl ?_ (by ring_nf; omega)
    rintro _ ⟨⟨wire, j⟩, rfl⟩
    cases wire using Wire.lastCases with
    | castSucc w' =>
      refine Or.inl ⟨(w', j), funext fun x => ?_⟩
      dsimp only
      rw [Program.trace_gate_castSucc]
    | last =>
      refine Or.inr ⟨j, funext fun x => ?_⟩
      dsimp only
      rw [Program.trace_gate_last]

/-- Given an arithmetic circuit `C` over `R` interpreted in `ZMod q` (`q ≥ 2`), synthesize the
Boolean outputs `decide (C.eval ... (toZMod x) j ≠ 0)` in
`C.size * zmodGateCost w + M * (w + 1) + 1` Boolean gates. -/
theorem exists_boolean_nonzero_of_arith_zmod {R : Type*} {q N M : ℕ} (hq : 2 ≤ q)
    (φ : R → ZMod q) (C : Circuit (arithSignature R) N M) :
    ∃ B : Circuit Boolean.signature N M,
      B.size ≤ C.size * zmodGateCost (Nat.clog 2 q) + M * (Nat.clog 2 q + 1) + 1 ∧
      ∀ (x : BitString N) (j : Fin M),
        B.eval Boolean.interpretation x j =
          decide (C.eval (arithInterpretationWith R φ)
            (fun i => ((x i).toNat : ZMod q)) j ≠ 0) := by
  have : NeZero q := ⟨by omega⟩
  have : Fact (1 < q) := ⟨by omega⟩
  set w := Nat.clog 2 q
  have hw : 1 ≤ w := Nat.clog_pos (by omega) (by omega)
  have hqw : q ≤ 2 ^ w := Nat.le_pow_clog (by omega) q
  let inp : Fin N → BitString N → ZMod q := fun i x => ((x i).toNat : ZMod q)
  have hinp_wire : ∀ i (j : Fin w),
      (fun x : BitString N => (zmodBV q w (inp i x)).getLsbD j.val) ∈
        inputs N ∪ {fun _ => false} := by
    intro i j
    by_cases hj : j.val = 0
    · refine Or.inl ⟨i, funext fun x => ?_⟩
      cases hxi : x i
      · simp [inp, zmodBV, hj, hxi]
      · simp [inp, zmodBV, hj, hxi, ZMod.val_one]; omega
    · refine Or.inr (Set.mem_singleton_iff.mpr (funext fun x => ?_))
      cases hxi : x i
      · simp [inp, zmodBV, hxi]
      · simp only [inp, hxi, Bool.toNat_true, Nat.cast_one, zmodBV, ZMod.val_one,
          BitVec.getLsbD_ofNat, j.isLt, decide_true, Bool.true_and]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have h2j : 2 ≤ 2 ^ j.val :=
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ j.val := Nat.pow_le_pow_right (by omega) (by omega)
        have hdiv : 1 / 2 ^ j.val = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
  let b0 := Synthesis.Builder.start Boolean.interpretation (inputs N)
  let b1 := b0.add (Synthesis.const (n := N) false)
  let b2 := b1.add (synthesis_arithProgram_zmod (n := N) hqw hw φ (Or.inr rfl)
    C.program inp hinp_wire)
  let outFn : Fin M → BooleanFunction N := fun j x =>
    decide (C.eval (arithInterpretationWith R φ) (fun i => inp i x) j ≠ 0)
  have hout_syn : Synthesis Boolean.interpretation b2.wires (Set.range outFn) (M * (w + 1)) := by
    have hfam := Synthesis.family (I := Boolean.interpretation) (s := b2.wires) outFn
      (fun _ => w + 1) fun j => by
        have hor := Synthesis.exists_mem (n := N) (s := b2.wires) (Finset.univ : Finset (Fin w))
          (fun b x => (zmodBV q w (C.eval (arithInterpretationWith R φ)
            (fun i => inp i x) j)).getLsbD b.val)
          (fun _ => 0) fun b _ => Synthesis.of_mem (Or.inr ⟨(C.outputs j, b), rfl⟩)
        refine (Synthesis.congr_iff hor fun x => ?_).mono Set.Subset.rfl Set.Subset.rfl (by simp)
        simp only [outFn, decide_eq_true_eq, Finset.mem_univ, true_and]
        set z := C.eval (arithInterpretationWith R φ) (fun i => inp i x) j
        constructor
        · rintro ⟨b, hb⟩ hzero
          rw [hzero] at hb
          simp [zmodBV] at hb
        · intro hne
          have hvpos : 0 < z.val := Nat.pos_of_ne_zero (fun h => hne (by
            rw [← ZMod.natCast_zmod_val z, h, Nat.cast_zero]))
          have hbv_ne : zmodBV q w z ≠ 0#w := fun h0 => by
            have := congrArg BitVec.toNat h0
            rw [zmodBV_toNat hqw, BitVec.toNat_zero] at this
            omega
          by_contra hall
          push Not at hall
          apply hbv_ne
          apply BitVec.eq_of_getLsbD_eq
          intro b hb
          simpa using hall ⟨b, hb⟩
    simpa [Finset.sum_const, smul_eq_mul] using hfam
  let b3 := b2.add hout_syn
  have hsyn : Synthesis Boolean.interpretation (inputs N) (Set.range outFn)
      (C.size * zmodGateCost w + M * (w + 1) + 1) :=
    b3.finish Set.subset_union_right (by
      change 0 + 1 + C.size * zmodGateCost w + M * (w + 1) ≤ _; omega)
  obtain ⟨B, hBeval, hBsize⟩ := hsyn.exists_circuit_outputs
  refine ⟨B, hBsize, fun x j => ?_⟩
  exact congrFun (hBeval x) j

end ZModSimulation

end Papers.lipics_stacs_2019_41
