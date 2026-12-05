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

public import CslibFrontier.Computability.Communication.Lifting.Gadget
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi

import Mathlib.Tactic.NormNum

/-!
# Computational models for `ZPP^{NP[1]}` and `CautiousBPP^{NP[1]}`

This module defines the time-complexity, decision-tree (query), and two-party communication
models for `ZPP^{NP[1]}`, `CautiousBPP^{NP[1]}`, `BPP^{NP[1]}`, `BPP`, `MA`, and `US` from
Section 2 and Section 5 of Watson (STACS 2019).

All models build on the canonical `Cslib` / `CslibFrontier` carriers:
* `Cslib.Complexity.NP` and `Turing.MultiTapeTM.ComputableInPolyTime` for polynomial-time
  oracle classes,
* `Cslib.DecisionTree` for decision trees,
* `Cslib.Communication.Protocol` and `Cslib.Communication.Lifting.ind` for communication
  protocols and index-gadget composition.
-/

public section

namespace Papers.lipics_stacs_2019_59

open Cslib Cslib.Communication Cslib.Communication.Lifting Cslib.Complexity
open Turing.MultiTapeTM Finset

/-! ### Partial Boolean functions and index-gadget composition -/

/-- A partial Boolean function on `α`: `some true` is a 1-input, `some false` is a 0-input, and
`none` lies outside the promise domain. -/
public abbrev PartialBoolFun (α : Type*) : Type _ :=
  α → Option Bool

/-- The complement of a partial Boolean function (preserving the promise domain). -/
@[expose] public def complPartial {α : Type*} (f : PartialBoolFun α) : PartialBoolFun α :=
  fun x => (f x).map (!·)

/-- A partial two-party Boolean function on `X × Y`. -/
public abbrev PartialTwoPartyFun (X Y : Type*) : Type _ :=
  X → Y → Option Bool

/-- The complement of a partial two-party Boolean function. -/
@[expose] public def complTwoParty {X Y : Type*} (F : PartialTwoPartyFun X Y) :
    PartialTwoPartyFun X Y :=
  fun x y => (F x y).map (!·)

/-- Composition of a partial outer function `f` on `n` bits with `n` copies of the index gadget
`IND_m : [m] × {0, 1}^m → {0, 1}`. -/
@[expose] public def composeInd {n m : ℕ} (f : PartialBoolFun (Fin n → Bool)) :
    PartialTwoPartyFun (Fin n → Fin m) (Fin n → Fin m → Bool) :=
  fun x y => f (ind x y)

@[simp]
theorem composeInd_apply {n m : ℕ} (f : PartialBoolFun (Fin n → Bool))
    (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) :
    composeInd f x y = f (ind x y) := rfl

@[simp]
theorem complPartial_apply {α : Type*} (f : PartialBoolFun α) (x : α) :
    complPartial f x = (f x).map (!·) := rfl

@[simp]
theorem complTwoParty_composeInd {n m : ℕ} (f : PartialBoolFun (Fin n → Bool)) :
    complTwoParty (composeInd (m := m) f) = composeInd (complPartial f) := rfl

/-- A partial function is constant on its domain if all defined values agree. -/
@[expose] public def IsConstantPartial {α : Type*} (f : PartialBoolFun α) : Prop :=
  ∃ b : Bool, ∀ x b', f x = some b' → b' = b

/-! ### Time-complexity classes `ZPP^{NP[1]}` and `CautiousBPP^{NP[1]}` -/

section TimeClasses

variable {α : Type}

/-- Evaluation of a `ZPP^{NP[1]}` time-bounded algorithm with oracle `L'`, query function `q`,
and post-processing outputs `outFalse`, `outTrue` (for oracle answers `false` and `true`). -/
@[expose] public noncomputable def zppNP1Eval (L' : Set (List Bool))
    (q : α × List Bool → List Bool) (outFalse outTrue : α × List Bool → Option Bool)
    (a : α) (s : List Bool) : Option Bool :=
  @ite _ (q (a, s) ∈ L') (Classical.propDecidable _) (outTrue (a, s)) (outFalse (a, s))

/-- Zero-error correctness with success probability at least `3/4` for a `ZPP^{NP[1]}` machine. -/
@[expose] public def DecidesZPPNP1 (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (L' : Set (List Bool)) (q : α × List Bool → List Bool)
    (outFalse outTrue : α × List Bool → Option Bool) (L : Set α) : Prop :=
  ∀ a : α,
    let r := p.eval (enc a).length
    (∀ s : Fin r → Bool, ∀ b : Bool,
      zppNP1Eval L' q outFalse outTrue a (List.ofFn s) = some b → (b = true ↔ a ∈ L)) ∧
    3 * 2 ^ r ≤
      4 * (univ.filter fun s : Fin r → Bool =>
        (zppNP1Eval L' q outFalse outTrue a (List.ofFn s)).isSome).card

/-- The polynomial-time complexity class `ZPP^{NP[1]}` (Section 2.1): randomized polynomial-time
algorithms making one query to an `NP` oracle, outputting the right answer with probability
`≥ 3/4` and `⊥` (`none`) otherwise. -/
@[expose] public def ZPPNP1 (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (L' : Set (List Bool))
      (q : α × List Bool → List Bool)
      (outFalse outTrue : α × List Bool → Option Bool),
    L' ∈ NP encBits ∧
    ComputableInPolyTime q (encPair enc encBits) encBits ∧
    ComputableInPolyTime outFalse (encPair enc encBits) (encOption encBool) ∧
    ComputableInPolyTime outTrue (encPair enc encBits) (encOption encBool) ∧
    DecidesZPPNP1 enc p L' q outFalse outTrue L}

/-- Evaluation of a `CautiousBPP^{NP[1]}` time-bounded algorithm: if `makesQuery` is `false`, it
directly outputs `directOut`; otherwise it queries `L'` on `q` and outputs
`xor (decide (q ∈ L')) flipBit` (representing a nonconstant map `{0,1} → {0,1}`). -/
@[expose] public noncomputable def cautiousBPPNP1Eval (L' : Set (List Bool))
    (makesQuery directOut flipBit : α × List Bool → Bool)
    (q : α × List Bool → List Bool) (a : α) (s : List Bool) : Bool :=
  if makesQuery (a, s) then
    xor (@decide (q (a, s) ∈ L') (Classical.propDecidable _)) (flipBit (a, s))
  else directOut (a, s)

/-- Correctness of a `CautiousBPP^{NP[1]}` machine with success probability at least `3/4`:
whenever it invokes the oracle it must output the right answer, and overall it succeeds with
probability `≥ 3/4`. -/
@[expose] public def DecidesCautiousBPPNP1 (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (L' : Set (List Bool)) (makesQuery directOut flipBit : α × List Bool → Bool)
    (q : α × List Bool → List Bool) (L : Set α) : Prop :=
  ∀ a : α,
    let r := p.eval (enc a).length
    (∀ s : Fin r → Bool, makesQuery (a, List.ofFn s) = true →
      (cautiousBPPNP1Eval L' makesQuery directOut flipBit q a (List.ofFn s) = true ↔ a ∈ L)) ∧
    3 * 2 ^ r ≤
      4 * (univ.filter fun s : Fin r → Bool =>
        @decide (cautiousBPPNP1Eval L' makesQuery directOut flipBit q a (List.ofFn s) = true ↔
          a ∈ L) (Classical.propDecidable _)).card

/-- The polynomial-time complexity class `CautiousBPP^{NP[1]}` (Section 2.2). -/
@[expose] public def CautiousBPPNP1 (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (L' : Set (List Bool))
      (makesQuery directOut flipBit : α × List Bool → Bool)
      (q : α × List Bool → List Bool),
    L' ∈ NP encBits ∧
    ComputableInPolyTime makesQuery (encPair enc encBits) encBool ∧
    ComputableInPolyTime directOut (encPair enc encBits) encBool ∧
    ComputableInPolyTime flipBit (encPair enc encBits) encBool ∧
    ComputableInPolyTime q (encPair enc encBits) encBits ∧
    DecidesCautiousBPPNP1 enc p L' makesQuery directOut flipBit q L}

end TimeClasses

/-! ### DNF formulas -/

/-- A conjunction (term) of Boolean literals `(i, b)` meaning `z i = b`. -/
public abbrev Term (n : ℕ) : Type :=
  List (Fin n × Bool)

/-- A DNF formula on `n` Boolean variables: a disjunction of terms. -/
public abbrev DNF (n : ℕ) : Type :=
  List (Term n)

/-- Evaluate a conjunction on `z : Fin n → Bool`. -/
@[expose] public def Term.eval {n : ℕ} (t : Term n) (z : Fin n → Bool) : Bool :=
  t.all fun p => z p.1 == p.2

/-- Width (number of literals) of a conjunction. -/
@[expose] public def Term.width {n : ℕ} (t : Term n) : ℕ :=
  t.length

/-- Evaluate a DNF formula on `z : Fin n → Bool`. -/
@[expose] public def DNF.eval {n : ℕ} (D : DNF n) (z : Fin n → Bool) : Bool :=
  D.any fun t => Term.eval t z

/-- Width of a DNF formula: maximum width of its terms (`0` for the empty DNF). -/
@[expose] public def DNF.width {n : ℕ} (D : DNF n) : ℕ :=
  (D.map List.length).foldr max 0

theorem Term.eval_eq_true_iff {n : ℕ} (t : Term n) (z : Fin n → Bool) :
    Term.eval t z = true ↔ ∀ p ∈ t, z p.1 = p.2 := by
  simp [Term.eval]

theorem DNF.eval_eq_true_iff {n : ℕ} (D : DNF n) (z : Fin n → Bool) :
    DNF.eval D z = true ↔ ∃ t ∈ D, Term.eval t z = true := by
  simp [DNF.eval]

@[simp]
theorem DNF.width_nil (n : ℕ) : DNF.width ([] : DNF n) = 0 := rfl

@[simp]
theorem DNF.width_cons {n : ℕ} (t : Term n) (D : DNF n) :
    DNF.width (t :: D) = max t.length (DNF.width D) := rfl

theorem DNF.length_le_width {n : ℕ} {D : DNF n} {t : Term n} (ht : t ∈ D) :
    t.length ≤ DNF.width D := by
  induction D with
  | nil => cases ht
  | cons a rest ih =>
    simp only [DNF.width_cons, List.mem_cons] at ht ⊢
    rcases ht with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

theorem DNF.width_le_iff {n : ℕ} {D : DNF n} {w : ℕ} :
    DNF.width D ≤ w ↔ ∀ t ∈ D, t.length ≤ w := by
  induction D with
  | nil => simp
  | cons a rest ih =>
    simp only [DNF.width_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

theorem DNF.width_append {n : ℕ} (D₁ D₂ : DNF n) :
    DNF.width (D₁ ++ D₂) = max (DNF.width D₁) (DNF.width D₂) := by
  induction D₁ with
  | nil => simp
  | cons a rest ih => simp [DNF.width_cons, ih, max_assoc]

/-! ### Helper: maximum over leaves of a decision tree or protocol -/

/-- Maximum value of `g` over all leaves of a decision tree. -/
@[expose] public def treeLeafMax {ι β : Type*} (g : β → ℕ) : DecisionTree ι β → ℕ
  | .leaf b => g b
  | .node _ t₀ t₁ => max (treeLeafMax g t₀) (treeLeafMax g t₁)

theorem le_treeLeafMax_eval {ι β : Type*} (g : β → ℕ) (t : DecisionTree ι β) (z : ι → Bool) :
    g (t.eval z) ≤ treeLeafMax g t := by
  induction t with
  | leaf b => exact le_refl _
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.eval_node, treeLeafMax]
    cases z i
    · exact ih₀.trans (le_max_left _ _)
    · exact ih₁.trans (le_max_right _ _)

theorem treeLeafMax_mono {ι β : Type*} {g₁ g₂ : β → ℕ} (h : ∀ b, g₁ b ≤ g₂ b)
    (t : DecisionTree ι β) : treeLeafMax g₁ t ≤ treeLeafMax g₂ t := by
  induction t with
  | leaf b => exact h b
  | node _ _ _ ih₀ ih₁ => exact max_le_max ih₀ ih₁

/-- Maximum value of `g` over all leaves of a deterministic communication protocol. -/
@[expose] public def protoLeafMax {X Y Z : Type*} (g : Z → ℕ) : Protocol X Y Z → ℕ
  | .output z => g z
  | .alice _ p₀ p₁ => max (protoLeafMax g p₀) (protoLeafMax g p₁)
  | .bob _ p₀ p₁ => max (protoLeafMax g p₀) (protoLeafMax g p₁)

theorem le_protoLeafMax_run {X Y Z : Type*} (g : Z → ℕ) (p : Protocol X Y Z) (x : X) (y : Y) :
    g (p.run x y) ≤ protoLeafMax g p := by
  induction p with
  | output z => exact le_refl _
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.run_alice, protoLeafMax]
    cases send x
    · exact ih₀.trans (le_max_left _ _)
    · exact ih₁.trans (le_max_right _ _)
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [Protocol.run_bob, protoLeafMax]
    cases send y
    · exact ih₀.trans (le_max_left _ _)
    · exact ih₁.trans (le_max_right _ _)

/-! ### Query complexity models -/

/-- Leaf label of a `ZPP^{NP[1]}`-type decision tree: a DNF `dnf` and post-processing `out`. -/
public structure ZPPNP1DTLeaf (n : ℕ) where
  /-- The DNF oracle query at the leaf. -/
  dnf : DNF n
  /-- The output function applied to the DNF result. -/
  out : Bool → Option Bool

/-- A `ZPP^{NP[1]}`-type decision tree on `n` bits (Section 2.1): a uniform distribution over
`2^r` deterministic trees labeled with `(DNF, out)`. -/
public structure ZPPNP1DT (n : ℕ) where
  /-- Number of random coin flips. -/
  r : ℕ
  /-- Deterministic decision tree for each coin string `s ∈ {0, 1}^r`. -/
  trees : (Fin r → Bool) → DecisionTree (Fin n) (ZPPNP1DTLeaf n)

/-- Evaluate one branch `s` of a `ZPP^{NP[1]}`-type decision tree on input `z`. -/
@[expose] public def ZPPNP1DT.evalBranch {n : ℕ} (T : ZPPNP1DT n)
    (s : Fin T.r → Bool) (z : Fin n → Bool) : Option Bool :=
  let lf := (T.trees s).eval z
  lf.out (DNF.eval lf.dnf z)

/-- Maximum query height of any `T_s`. -/
@[expose] public def ZPPNP1DT.maxDepth {n : ℕ} (T : ZPPNP1DT n) : ℕ :=
  univ.sup fun s => (T.trees s).depth

/-- Maximum DNF width appearing at any leaf of any `T_s`. -/
@[expose] public def ZPPNP1DT.maxWidth {n : ℕ} (T : ZPPNP1DT n) : ℕ :=
  univ.sup fun s => treeLeafMax (fun lf => DNF.width lf.dnf) (T.trees s)

/-- Cost of a `ZPP^{NP[1]}`-type decision tree: max height plus max leaf DNF width. -/
@[expose] public def ZPPNP1DT.cost {n : ℕ} (T : ZPPNP1DT n) : ℕ :=
  T.maxDepth + T.maxWidth

/-- Correctness of a `ZPP^{NP[1]}`-type decision tree for a partial function `f` with success
probability threshold `p`. -/
@[expose] public def ZPPNP1DT.Solves {n : ℕ} (T : ZPPNP1DT n) (p : ℝ)
    (f : PartialBoolFun (Fin n → Bool)) : Prop :=
  ∀ z b, f z = some b →
    (∀ s, T.evalBranch s z = some b ∨ T.evalBranch s z = none) ∧
    p * (2 : ℝ) ^ T.r ≤ ((univ.filter fun s => T.evalBranch s z = some b).card : ℝ)

/-- The `ZPP^{NP[1]dt}(f)` complexity measure (with threshold `3/4`). -/
@[expose] public noncomputable def zppNP1DT {n : ℕ} (f : PartialBoolFun (Fin n → Bool)) : ℕ∞ :=
  ⨅ T : {T : ZPPNP1DT n // T.Solves (3 / 4) f}, (T.1.cost : ℕ∞)

/-- Leaf label of a `CautiousBPP^{NP[1]}`-type decision tree: either a direct output bit (no DNF
query) or a DNF query together with a nonconstant Boolean function `fun a => xor a flip`. -/
public inductive CautiousLeafDT (n : ℕ) where
  /-- Direct output bit without invoking the DNF oracle. -/
  | direct (b : Bool)
  /-- DNF oracle query with nonconstant output function `fun a => xor a flip`. -/
  | query (dnf : DNF n) (flip : Bool)

/-- Width of a `CautiousLeafDT` (`0` for direct outputs). -/
@[expose] public def CautiousLeafDT.width {n : ℕ} : CautiousLeafDT n → ℕ
  | .direct _ => 0
  | .query D _ => DNF.width D

/-- Whether a `CautiousLeafDT` makes a DNF oracle query. -/
@[expose] public def CautiousLeafDT.isQuery {n : ℕ} : CautiousLeafDT n → Bool
  | .direct _ => false
  | .query _ _ => true

/-- Evaluate a `CautiousLeafDT` on input `z`. -/
@[expose] public def CautiousLeafDT.eval {n : ℕ} : CautiousLeafDT n → (Fin n → Bool) → Bool
  | .direct b, _ => b
  | .query D flip, z => xor (DNF.eval D z) flip

/-- A `CautiousBPP^{NP[1]}`-type decision tree on `n` bits (Section 2.2). -/
public structure CautiousBPPNP1DT (n : ℕ) where
  /-- Number of random coin flips. -/
  r : ℕ
  /-- Deterministic decision tree for each coin string `s ∈ {0, 1}^r`. -/
  trees : (Fin r → Bool) → DecisionTree (Fin n) (CautiousLeafDT n)

/-- Evaluate one branch `s` of a `CautiousBPP^{NP[1]}`-type decision tree on `z`. -/
@[expose] public def CautiousBPPNP1DT.evalBranch {n : ℕ} (T : CautiousBPPNP1DT n)
    (s : Fin T.r → Bool) (z : Fin n → Bool) : Bool :=
  ((T.trees s).eval z).eval z

/-- Maximum query height of any `T_s`. -/
@[expose] public def CautiousBPPNP1DT.maxDepth {n : ℕ} (T : CautiousBPPNP1DT n) : ℕ :=
  univ.sup fun s => (T.trees s).depth

/-- Maximum DNF width appearing at any leaf of any `T_s`. -/
@[expose] public def CautiousBPPNP1DT.maxWidth {n : ℕ} (T : CautiousBPPNP1DT n) : ℕ :=
  univ.sup fun s => treeLeafMax CautiousLeafDT.width (T.trees s)

/-- Cost of a `CautiousBPP^{NP[1]}`-type decision tree. -/
@[expose] public def CautiousBPPNP1DT.cost {n : ℕ} (T : CautiousBPPNP1DT n) : ℕ :=
  T.maxDepth + T.maxWidth

/-- Correctness of a `CautiousBPP^{NP[1]}`-type decision tree for `f` with success probability
at least `p`. -/
@[expose] public def CautiousBPPNP1DT.Solves {n : ℕ} (T : CautiousBPPNP1DT n) (p : ℝ)
    (f : PartialBoolFun (Fin n → Bool)) : Prop :=
  ∀ z b, f z = some b →
    (∀ s, ((T.trees s).eval z).isQuery = true → T.evalBranch s z = b) ∧
    p * (2 : ℝ) ^ T.r ≤ ((univ.filter fun s => T.evalBranch s z = b).card : ℝ)

/-- `CautiousBPP^{NP[1]dt}` complexity with parameterized success threshold `p`. -/
@[expose] public noncomputable def cautiousBPPNP1DTWith {n : ℕ} (p : ℝ)
    (f : PartialBoolFun (Fin n → Bool)) : ℕ∞ :=
  ⨅ T : {T : CautiousBPPNP1DT n // T.Solves p f}, (T.1.cost : ℕ∞)

/-- The `CautiousBPP^{NP[1]dt}(f)` complexity measure (with threshold `3/4`). -/
@[expose] public noncomputable def cautiousBPPNP1DT {n : ℕ}
    (f : PartialBoolFun (Fin n → Bool)) : ℕ∞ :=
  cautiousBPPNP1DTWith (3 / 4) f

/-- Leaf label of a `BPP^{NP[1]}`-type decision tree (Section 5.2). -/
public structure BPPNP1DTLeaf (n : ℕ) where
  /-- The DNF oracle query at the leaf. -/
  dnf : DNF n
  /-- Arbitrary Boolean post-processing function. -/
  out : Bool → Bool

/-- A `BPP^{NP[1]}`-type decision tree on `n` bits (Section 5.2). -/
public structure BPPNP1DT (n : ℕ) where
  /-- Number of random coin flips. -/
  r : ℕ
  /-- Deterministic decision tree for each coin string `s`. -/
  trees : (Fin r → Bool) → DecisionTree (Fin n) (BPPNP1DTLeaf n)

/-- Evaluate one branch of a `BPP^{NP[1]}`-type decision tree. -/
@[expose] public def BPPNP1DT.evalBranch {n : ℕ} (T : BPPNP1DT n)
    (s : Fin T.r → Bool) (z : Fin n → Bool) : Bool :=
  let lf := (T.trees s).eval z
  lf.out (DNF.eval lf.dnf z)

/-- Cost of a `BPP^{NP[1]}`-type decision tree. -/
@[expose] public def BPPNP1DT.cost {n : ℕ} (T : BPPNP1DT n) : ℕ :=
  (univ.sup fun s => (T.trees s).depth) +
    (univ.sup fun s => treeLeafMax (fun lf => DNF.width lf.dnf) (T.trees s))

/-- Correctness of a `BPP^{NP[1]}`-type decision tree with success threshold `p`. -/
@[expose] public def BPPNP1DT.Solves {n : ℕ} (T : BPPNP1DT n) (p : ℝ)
    (f : PartialBoolFun (Fin n → Bool)) : Prop :=
  ∀ z b, f z = some b →
    p * (2 : ℝ) ^ T.r ≤ ((univ.filter fun s => T.evalBranch s z = b).card : ℝ)

/-- The `BPP_p^{NP[1]dt}(f)` complexity measure (Section 5.2). -/
@[expose] public noncomputable def bppNP1DT {n : ℕ} (p : ℝ)
    (f : PartialBoolFun (Fin n → Bool)) : ℕ∞ :=
  ⨅ T : {T : BPPNP1DT n // T.Solves p f}, (T.1.cost : ℕ∞)

/-- A `BPP`-type decision tree on `n` bits (randomized decision tree with threshold `3/4`). -/
public structure BPPDT (n : ℕ) where
  /-- Number of random coin flips. -/
  r : ℕ
  /-- Deterministic decision tree for each coin string `s`. -/
  trees : (Fin r → Bool) → DecisionTree (Fin n) Bool

/-- Cost (maximum depth) of a `BPP`-type decision tree. -/
@[expose] public def BPPDT.cost {n : ℕ} (T : BPPDT n) : ℕ :=
  univ.sup fun s => (T.trees s).depth

/-- Correctness of a `BPP`-type decision tree with success probability `≥ p`. -/
@[expose] public def BPPDT.Solves {n : ℕ} (T : BPPDT n) (p : ℝ)
    (f : PartialBoolFun (Fin n → Bool)) : Prop :=
  ∀ z b, f z = some b →
    p * (2 : ℝ) ^ T.r ≤ ((univ.filter fun s => (T.trees s).eval z = b).card : ℝ)

/-- The `BPP^{dt}(f)` complexity measure (with success threshold `3/4`). -/
@[expose] public noncomputable def bppDT {n : ℕ} (f : PartialBoolFun (Fin n → Bool)) : ℕ∞ :=
  ⨅ T : {T : BPPDT n // T.Solves (3 / 4) f}, (T.1.cost : ℕ∞)

/-- An `MA`-type decision tree (Section 5): Merlin sends `k` bits and Arthur runs a randomized
decision tree with `r` random bits; cost is `k + maxDepth`. -/
public structure MADT (n : ℕ) where
  /-- Length of Merlin's message. -/
  k : ℕ
  /-- Number of Arthur's random coins. -/
  r : ℕ
  /-- Arthur's decision tree given Merlin's message `w` and random string `s`. -/
  trees : (Fin k → Bool) → (Fin r → Bool) → DecisionTree (Fin n) Bool

/-- Cost of an `MA`-type decision tree. -/
@[expose] public def MADT.cost {n : ℕ} (T : MADT n) : ℕ :=
  T.k + univ.sup fun w => univ.sup fun s => (T.trees w s).depth

/-- Correctness of an `MA`-type decision tree: on 1-inputs some `w` makes Arthur accept with
probability `1`; on 0-inputs every `w` makes Arthur reject with probability `≥ 1/2`. -/
@[expose] public def MADT.Solves {n : ℕ} (T : MADT n)
    (f : PartialBoolFun (Fin n → Bool)) : Prop :=
  (∀ z, f z = some true → ∃ w, ∀ s, (T.trees w s).eval z = true) ∧
  (∀ z, f z = some false → ∀ w,
    (2 : ℝ) ^ T.r ≤ 2 * ((univ.filter fun s => (T.trees w s).eval z = false).card : ℝ))

/-- The `MA^{dt}(f)` complexity measure. -/
@[expose] public noncomputable def maDT {n : ℕ} (f : PartialBoolFun (Fin n → Bool)) : ℕ∞ :=
  ⨅ T : {T : MADT n // T.Solves f}, (T.1.cost : ℕ∞)

/-- A `US`-type decision tree (Section 5): a finite family of witness conjunctions accepting iff
there is a unique witness conjunction satisfied by `z`; cost is the maximum width. -/
public structure USDT (n : ℕ) where
  /-- Number of witness bits (`2^m` witnesses). -/
  m : ℕ
  /-- Witness conjunctions. -/
  terms : (Fin m → Bool) → Term n

/-- Cost of a `US`-type decision tree: maximum width of any witness conjunction. -/
@[expose] public def USDT.cost {n : ℕ} (T : USDT n) : ℕ :=
  univ.sup fun w => (T.terms w).length

/-- Correctness of a `US`-type decision tree: accepts a valid input `z` iff there is a unique
witness `w` with `(T.terms w).eval z = true`. -/
@[expose] public def USDT.Solves {n : ℕ} (T : USDT n)
    (f : PartialBoolFun (Fin n → Bool)) : Prop :=
  ∀ z b, f z = some b →
    (b = true ↔ (univ.filter fun w => Term.eval (T.terms w) z = true).card = 1)

/-- The `US^{dt}(f)` complexity measure. -/
@[expose] public noncomputable def usDT {n : ℕ} (f : PartialBoolFun (Fin n → Bool)) : ℕ∞ :=
  ⨅ T : {T : USDT n // T.Solves f}, (T.1.cost : ℕ∞)

/-! ### Two-party communication complexity models -/

/-- A multiset of `2^k` combinatorial rectangles `{R^w : w ∈ {0, 1}^k}` on `X × Y`. -/
public structure RectUnion (X Y : Type*) where
  /-- Log of the number of rectangles (`k`). -/
  k : ℕ
  /-- Alice's side of the `w`-th rectangle. -/
  alice : (Fin k → Bool) → Set X
  /-- Bob's side of the `w`-th rectangle. -/
  bob : (Fin k → Bool) → Set Y

/-- Indicator of membership in `⋃_w (alice w × bob w)`. -/
@[expose] public noncomputable def RectUnion.eval {X Y : Type*} (U : RectUnion X Y)
    (x : X) (y : Y) : Bool :=
  @decide (∃ w, x ∈ U.alice w ∧ y ∈ U.bob w) (Classical.propDecidable _)

/-- Leaf label of a `ZPP^{NP[1]}`-type communication protocol. -/
public structure ZPPNP1CCLeaf (X Y : Type*) where
  /-- The union-of-rectangles oracle query at the leaf. -/
  union : RectUnion X Y
  /-- Post-processing output function. -/
  out : Bool → Option Bool

/-- A `ZPP^{NP[1]}`-type communication protocol on `X × Y` (Section 2.1). -/
public structure ZPPNP1CC (X Y : Type*) where
  /-- Number of shared random coins. -/
  r : ℕ
  /-- Deterministic protocol for each coin string `s ∈ {0, 1}^r`. -/
  protos : (Fin r → Bool) → Protocol X Y (ZPPNP1CCLeaf X Y)

/-- Evaluate one branch `s` of a `ZPP^{NP[1]}`-type communication protocol. -/
@[expose] public noncomputable def ZPPNP1CC.evalBranch {X Y : Type*} (P : ZPPNP1CC X Y)
    (s : Fin P.r → Bool) (x : X) (y : Y) : Option Bool :=
  let lf := (P.protos s).run x y
  lf.out (lf.union.eval x y)

/-- Maximum communication depth of any `Π_s`. -/
@[expose] public def ZPPNP1CC.maxDepth {X Y : Type*} (P : ZPPNP1CC X Y) : ℕ :=
  univ.sup fun s => (P.protos s).depth

/-- Maximum oracle parameter `k` at any leaf of any `Π_s`. -/
@[expose] public def ZPPNP1CC.maxK {X Y : Type*} (P : ZPPNP1CC X Y) : ℕ :=
  univ.sup fun s => protoLeafMax (fun lf => lf.union.k) (P.protos s)

/-- Cost of a `ZPP^{NP[1]}`-type communication protocol: max communication cost plus max `k`. -/
@[expose] public def ZPPNP1CC.cost {X Y : Type*} (P : ZPPNP1CC X Y) : ℕ :=
  P.maxDepth + P.maxK

/-- Correctness of a `ZPP^{NP[1]}`-type communication protocol for `F` with threshold `p`. -/
@[expose] public def ZPPNP1CC.Solves {X Y : Type*} (P : ZPPNP1CC X Y) (p : ℝ)
    (F : PartialTwoPartyFun X Y) : Prop :=
  ∀ x y b, F x y = some b →
    (∀ s, P.evalBranch s x y = some b ∨ P.evalBranch s x y = none) ∧
    p * (2 : ℝ) ^ P.r ≤ ((univ.filter fun s => P.evalBranch s x y = some b).card : ℝ)

/-- The `ZPP^{NP[1]cc}(F)` complexity measure (with threshold `3/4`). -/
@[expose] public noncomputable def zppNP1CC {X Y : Type*} (F : PartialTwoPartyFun X Y) : ℕ∞ :=
  ⨅ P : {P : ZPPNP1CC X Y // P.Solves (3 / 4) F}, (P.1.cost : ℕ∞)

/-- Leaf label of a `CautiousBPP^{NP[1]}`-type communication protocol. -/
public inductive CautiousLeafCC (X Y : Type*) where
  /-- Direct output bit without invoking the rectangle-union oracle. -/
  | direct (b : Bool)
  /-- Rectangle-union query with nonconstant output function `fun a => xor a flip`. -/
  | query (union : RectUnion X Y) (flip : Bool)

/-- Oracle parameter `k` of a `CautiousLeafCC` (`0` for direct outputs). -/
@[expose] public def CautiousLeafCC.paramK {X Y : Type*} : CautiousLeafCC X Y → ℕ
  | .direct _ => 0
  | .query U _ => U.k

/-- Whether a `CautiousLeafCC` makes a union-of-rectangles oracle query. -/
@[expose] public def CautiousLeafCC.isQuery {X Y : Type*} : CautiousLeafCC X Y → Bool
  | .direct _ => false
  | .query _ _ => true

/-- Evaluate a `CautiousLeafCC` on `(x, y)`. -/
@[expose] public noncomputable def CautiousLeafCC.eval {X Y : Type*} :
    CautiousLeafCC X Y → X → Y → Bool
  | .direct b, _, _ => b
  | .query U flip, x, y => xor (U.eval x y) flip

/-- A `CautiousBPP^{NP[1]}`-type communication protocol on `X × Y` (Section 2.2). -/
public structure CautiousBPPNP1CC (X Y : Type*) where
  /-- Number of shared random coins. -/
  r : ℕ
  /-- Deterministic protocol for each coin string `s`. -/
  protos : (Fin r → Bool) → Protocol X Y (CautiousLeafCC X Y)

/-- Evaluate one branch `s` of a `CautiousBPP^{NP[1]}`-type communication protocol. -/
@[expose] public noncomputable def CautiousBPPNP1CC.evalBranch {X Y : Type*}
    (P : CautiousBPPNP1CC X Y) (s : Fin P.r → Bool) (x : X) (y : Y) : Bool :=
  ((P.protos s).run x y).eval x y

/-- Maximum communication depth of any `Π_s`. -/
@[expose] public def CautiousBPPNP1CC.maxDepth {X Y : Type*} (P : CautiousBPPNP1CC X Y) : ℕ :=
  univ.sup fun s => (P.protos s).depth

/-- Maximum oracle parameter `k` at any leaf of any `Π_s`. -/
@[expose] public def CautiousBPPNP1CC.maxK {X Y : Type*} (P : CautiousBPPNP1CC X Y) : ℕ :=
  univ.sup fun s => protoLeafMax CautiousLeafCC.paramK (P.protos s)

/-- Cost of a `CautiousBPP^{NP[1]}`-type communication protocol. -/
@[expose] public def CautiousBPPNP1CC.cost {X Y : Type*} (P : CautiousBPPNP1CC X Y) : ℕ :=
  P.maxDepth + P.maxK

/-- Correctness of a `CautiousBPP^{NP[1]}`-type communication protocol with threshold `p`. -/
@[expose] public def CautiousBPPNP1CC.Solves {X Y : Type*} (P : CautiousBPPNP1CC X Y) (p : ℝ)
    (F : PartialTwoPartyFun X Y) : Prop :=
  ∀ x y b, F x y = some b →
    (∀ s, ((P.protos s).run x y).isQuery = true → P.evalBranch s x y = b) ∧
    p * (2 : ℝ) ^ P.r ≤ ((univ.filter fun s => P.evalBranch s x y = b).card : ℝ)

/-- `CautiousBPP^{NP[1]cc}` complexity with parameterized success threshold `p`. -/
@[expose] public noncomputable def cautiousBPPNP1CCWith {X Y : Type*} (p : ℝ)
    (F : PartialTwoPartyFun X Y) : ℕ∞ :=
  ⨅ P : {P : CautiousBPPNP1CC X Y // P.Solves p F}, (P.1.cost : ℕ∞)

/-- The `CautiousBPP^{NP[1]cc}(F)` complexity measure (with threshold `3/4`). -/
@[expose] public noncomputable def cautiousBPPNP1CC {X Y : Type*}
    (F : PartialTwoPartyFun X Y) : ℕ∞ :=
  cautiousBPPNP1CCWith (3 / 4) F

/-- An `MA`-type communication protocol (Section 5): Merlin sends `k` bits and Alice and Bob
run a shared-coin randomized protocol. -/
public structure MACC (X Y : Type*) where
  /-- Length of Merlin's message. -/
  k : ℕ
  /-- Number of Arthur's shared random coins. -/
  r : ℕ
  /-- Deterministic protocol given Merlin's message `w` and random string `s`. -/
  protos : (Fin k → Bool) → (Fin r → Bool) → Protocol X Y Bool

/-- Cost of an `MA`-type communication protocol. -/
@[expose] public def MACC.cost {X Y : Type*} (P : MACC X Y) : ℕ :=
  P.k + univ.sup fun w => univ.sup fun s => (P.protos w s).depth

/-- Correctness of an `MA`-type communication protocol. -/
@[expose] public def MACC.Solves {X Y : Type*} (P : MACC X Y)
    (F : PartialTwoPartyFun X Y) : Prop :=
  (∀ x y, F x y = some true → ∃ w, ∀ s, (P.protos w s).run x y = true) ∧
  (∀ x y, F x y = some false → ∀ w,
    (2 : ℝ) ^ P.r ≤ 2 * ((univ.filter fun s => (P.protos w s).run x y = false).card : ℝ))

/-- The `MA^{cc}(F)` complexity measure. -/
@[expose] public noncomputable def maCC {X Y : Type*} (F : PartialTwoPartyFun X Y) : ℕ∞ :=
  ⨅ P : {P : MACC X Y // P.Solves F}, (P.1.cost : ℕ∞)

/-- A `US`-type communication protocol (Section 5): `2^k` witness rectangles accepting iff
`(x, y)` lies in a unique witness rectangle; cost is `k`. -/
public structure USCC (X Y : Type*) where
  /-- Log of the number of witness rectangles. -/
  k : ℕ
  /-- Alice's side of the `w`-th witness rectangle. -/
  alice : (Fin k → Bool) → Set X
  /-- Bob's side of the `w`-th witness rectangle. -/
  bob : (Fin k → Bool) → Set Y

/-- Correctness of a `US`-type communication protocol. -/
@[expose] public def USCC.Solves {X Y : Type*} (P : USCC X Y)
    (F : PartialTwoPartyFun X Y) : Prop :=
  ∀ x y b, F x y = some b →
    (b = true ↔ (@Finset.filter _ (fun w => x ∈ P.alice w ∧ y ∈ P.bob w)
      (Classical.decPred _) univ).card = 1)

/-- The `US^{cc}(F)` complexity measure. -/
@[expose] public noncomputable def usCC {X Y : Type*} (F : PartialTwoPartyFun X Y) : ℕ∞ :=
  ⨅ P : {P : USCC X Y // P.Solves F}, (P.1.k : ℕ∞)

/-! ### Polylog complexity classes for families of two-party partial functions -/

/-- A sequence of extended-natural costs `cost i` is polylogarithmically bounded in input size
`size i`. -/
@[expose] public def IsPolylogBounded (size : ℕ → ℕ) (cost : ℕ → ℕ∞) : Prop :=
  ∃ C d : ℕ, ∀ i, cost i ≤ (C * (Nat.log 2 (size i + 2) + 1) ^ d : ℕ)

/-- A family of two-party partial functions on finite domains of polynomially-related input
lengths (with Alice/Bob input bit-lengths bounded by `size i`). -/
public structure TwoPartyFamily where
  /-- Input length parameter (at least `log₂ |X i|` and `log₂ |Y i|`). -/
  size : ℕ → ℕ
  /-- Alice's input type for index `i`. -/
  X : ℕ → Type
  /-- Bob's input type for index `i`. -/
  Y : ℕ → Type
  /-- The partial two-party Boolean function at index `i`. -/
  fn : ∀ i, PartialTwoPartyFun (X i) (Y i)

/-- The polylog communication class `MA^{cc}`. -/
@[expose] public def InMACC (F : TwoPartyFamily) : Prop :=
  IsPolylogBounded F.size fun i => maCC (F.fn i)

/-- The polylog communication class `coMA^{cc}`. -/
@[expose] public def InCoMACC (F : TwoPartyFamily) : Prop :=
  IsPolylogBounded F.size fun i => maCC (complTwoParty (F.fn i))

/-- The polylog communication class `US^{cc}`. -/
@[expose] public def InUSCC (F : TwoPartyFamily) : Prop :=
  IsPolylogBounded F.size fun i => usCC (F.fn i)

/-- The polylog communication class `coUS^{cc}`. -/
@[expose] public def InCoUSCC (F : TwoPartyFamily) : Prop :=
  IsPolylogBounded F.size fun i => usCC (complTwoParty (F.fn i))

/-- The polylog communication class `ZPP^{NP[1]cc}`. -/
@[expose] public def InZPPNP1CC (F : TwoPartyFamily) : Prop :=
  IsPolylogBounded F.size fun i => zppNP1CC (F.fn i)

/-! ### Basic complexity-measure API -/

theorem zppNP1DT_le_cost {n : ℕ} {f : PartialBoolFun (Fin n → Bool)}
    {T : ZPPNP1DT n} (hT : T.Solves (3 / 4) f) :
    zppNP1DT f ≤ T.cost :=
  iInf_le (fun S : {S : ZPPNP1DT n // S.Solves (3 / 4) f} => (S.1.cost : ℕ∞)) ⟨T, hT⟩

theorem cautiousBPPNP1DTWith_le_cost {n : ℕ} {p : ℝ} {f : PartialBoolFun (Fin n → Bool)}
    {T : CautiousBPPNP1DT n} (hT : T.Solves p f) :
    cautiousBPPNP1DTWith p f ≤ T.cost :=
  iInf_le (fun S : {S : CautiousBPPNP1DT n // S.Solves p f} => (S.1.cost : ℕ∞)) ⟨T, hT⟩

theorem cautiousBPPNP1DT_le_cost {n : ℕ} {f : PartialBoolFun (Fin n → Bool)}
    {T : CautiousBPPNP1DT n} (hT : T.Solves (3 / 4) f) :
    cautiousBPPNP1DT f ≤ T.cost :=
  cautiousBPPNP1DTWith_le_cost hT

theorem zppNP1CC_le_cost {X Y : Type*} {F : PartialTwoPartyFun X Y}
    {P : ZPPNP1CC X Y} (hP : P.Solves (3 / 4) F) :
    zppNP1CC F ≤ P.cost :=
  iInf_le (fun S : {S : ZPPNP1CC X Y // S.Solves (3 / 4) F} => (S.1.cost : ℕ∞)) ⟨P, hP⟩

theorem cautiousBPPNP1CCWith_le_cost {X Y : Type*} {p : ℝ} {F : PartialTwoPartyFun X Y}
    {P : CautiousBPPNP1CC X Y} (hP : P.Solves p F) :
    cautiousBPPNP1CCWith p F ≤ P.cost :=
  iInf_le (fun S : {S : CautiousBPPNP1CC X Y // S.Solves p F} => (S.1.cost : ℕ∞)) ⟨P, hP⟩

theorem cautiousBPPNP1CC_le_cost {X Y : Type*} {F : PartialTwoPartyFun X Y}
    {P : CautiousBPPNP1CC X Y} (hP : P.Solves (3 / 4) F) :
    cautiousBPPNP1CC F ≤ P.cost :=
  cautiousBPPNP1CCWith_le_cost hP

theorem bppDT_le_cost {n : ℕ} {f : PartialBoolFun (Fin n → Bool)}
    {T : BPPDT n} (hT : T.Solves (3 / 4) f) :
    bppDT f ≤ T.cost :=
  iInf_le (fun S : {S : BPPDT n // S.Solves (3 / 4) f} => (S.1.cost : ℕ∞)) ⟨T, hT⟩

theorem bppNP1DT_le_cost {n : ℕ} {p : ℝ} {f : PartialBoolFun (Fin n → Bool)}
    {T : BPPNP1DT n} (hT : T.Solves p f) :
    bppNP1DT p f ≤ T.cost :=
  iInf_le (fun S : {S : BPPNP1DT n // S.Solves p f} => (S.1.cost : ℕ∞)) ⟨T, hT⟩

theorem maDT_le_cost {n : ℕ} {f : PartialBoolFun (Fin n → Bool)}
    {T : MADT n} (hT : T.Solves f) :
    maDT f ≤ T.cost :=
  iInf_le (fun S : {S : MADT n // S.Solves f} => (S.1.cost : ℕ∞)) ⟨T, hT⟩

theorem maCC_le_cost {X Y : Type*} {F : PartialTwoPartyFun X Y}
    {P : MACC X Y} (hP : P.Solves F) :
    maCC F ≤ P.cost :=
  iInf_le (fun S : {S : MACC X Y // S.Solves F} => (S.1.cost : ℕ∞)) ⟨P, hP⟩

theorem usDT_le_cost {n : ℕ} {f : PartialBoolFun (Fin n → Bool)}
    {T : USDT n} (hT : T.Solves f) :
    usDT f ≤ T.cost :=
  iInf_le (fun S : {S : USDT n // S.Solves f} => (S.1.cost : ℕ∞)) ⟨T, hT⟩

theorem usCC_le_cost {X Y : Type*} {F : PartialTwoPartyFun X Y}
    {P : USCC X Y} (hP : P.Solves F) :
    usCC F ≤ P.k :=
  iInf_le (fun S : {S : USCC X Y // S.Solves F} => (S.1.k : ℕ∞)) ⟨P, hP⟩

/-! ### Semantic characterization lemmas -/

theorem complTwoParty_apply {X Y : Type*} (F : PartialTwoPartyFun X Y) (x : X) (y : Y) :
    complTwoParty F x y = (F x y).map (!·) := rfl

theorem zppNP1Eval_eq {α : Type} (L' : Set (List Bool)) (q : α × List Bool → List Bool)
    (outFalse outTrue : α × List Bool → Option Bool) (a : α) (s : List Bool) :
    zppNP1Eval L' q outFalse outTrue a s =
      @ite _ (q (a, s) ∈ L') (Classical.propDecidable _) (outTrue (a, s)) (outFalse (a, s)) := rfl

theorem cautiousBPPNP1Eval_eq {α : Type} (L' : Set (List Bool))
    (makesQuery directOut flipBit : α × List Bool → Bool) (q : α × List Bool → List Bool)
    (a : α) (s : List Bool) :
    cautiousBPPNP1Eval L' makesQuery directOut flipBit q a s =
      if makesQuery (a, s) then
        xor (@decide (q (a, s) ∈ L') (Classical.propDecidable _)) (flipBit (a, s))
      else directOut (a, s) := rfl

theorem Term.eval_eq {n : ℕ} (t : Term n) (z : Fin n → Bool) :
    Term.eval t z = t.all (fun p => z p.1 == p.2) := rfl

theorem DNF.eval_eq {n : ℕ} (D : DNF n) (z : Fin n → Bool) :
    DNF.eval D z = D.any (fun t => Term.eval t z) := rfl

theorem treeLeafMax_leaf {ι β : Type*} (g : β → ℕ) (b : β) :
    treeLeafMax g (.leaf (ι := ι) b) = g b := rfl

theorem treeLeafMax_node {ι β : Type*} (g : β → ℕ) (i : ι) (t₀ t₁ : DecisionTree ι β) :
    treeLeafMax g (.node i t₀ t₁) = max (treeLeafMax g t₀) (treeLeafMax g t₁) := rfl

theorem protoLeafMax_output {X Y Z : Type*} (g : Z → ℕ) (z : Z) :
    protoLeafMax g (.output (X := X) (Y := Y) z) = g z := rfl

theorem protoLeafMax_alice {X Y Z : Type*} (g : Z → ℕ) (s : X → Bool) (p₀ p₁ : Protocol X Y Z) :
    protoLeafMax g (.alice s p₀ p₁) = max (protoLeafMax g p₀) (protoLeafMax g p₁) := rfl

theorem protoLeafMax_bob {X Y Z : Type*} (g : Z → ℕ) (s : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    protoLeafMax g (.bob s p₀ p₁) = max (protoLeafMax g p₀) (protoLeafMax g p₁) := rfl

theorem ZPPNP1DT.evalBranch_eq {n : ℕ} (T : ZPPNP1DT n)
    (s : Fin T.r → Bool) (z : Fin n → Bool) :
    T.evalBranch s z = ((T.trees s).eval z).out (DNF.eval ((T.trees s).eval z).dnf z) := rfl

theorem ZPPNP1DT.maxDepth_eq {n : ℕ} (T : ZPPNP1DT n) :
    T.maxDepth = univ.sup (fun s => (T.trees s).depth) := rfl

theorem ZPPNP1DT.cost_eq {n : ℕ} (T : ZPPNP1DT n) :
    T.cost = T.maxDepth + T.maxWidth := rfl

theorem CautiousLeafDT.width_direct {n : ℕ} (b : Bool) :
    (CautiousLeafDT.direct (n := n) b).width = 0 := rfl

theorem CautiousLeafDT.width_query {n : ℕ} (D : DNF n) (flip : Bool) :
    (CautiousLeafDT.query D flip).width = DNF.width D := rfl

theorem CautiousLeafDT.isQuery_direct {n : ℕ} (b : Bool) :
    (CautiousLeafDT.direct (n := n) b).isQuery = false := rfl

theorem CautiousLeafDT.isQuery_query {n : ℕ} (D : DNF n) (flip : Bool) :
    (CautiousLeafDT.query D flip).isQuery = true := rfl

theorem CautiousLeafDT.eval_direct {n : ℕ} (b : Bool) (z : Fin n → Bool) :
    (CautiousLeafDT.direct (n := n) b).eval z = b := rfl

theorem CautiousLeafDT.eval_query {n : ℕ} (D : DNF n) (flip : Bool) (z : Fin n → Bool) :
    (CautiousLeafDT.query D flip).eval z = xor (DNF.eval D z) flip := rfl

theorem CautiousBPPNP1DT.evalBranch_eq {n : ℕ} (T : CautiousBPPNP1DT n)
    (s : Fin T.r → Bool) (z : Fin n → Bool) :
    T.evalBranch s z = ((T.trees s).eval z).eval z := rfl

theorem CautiousBPPNP1DT.maxDepth_eq {n : ℕ} (T : CautiousBPPNP1DT n) :
    T.maxDepth = univ.sup (fun s => (T.trees s).depth) := rfl

theorem CautiousBPPNP1DT.cost_eq {n : ℕ} (T : CautiousBPPNP1DT n) :
    T.cost = T.maxDepth + T.maxWidth := rfl

theorem cautiousBPPNP1DTWith_eq {n : ℕ} (p : ℝ) (f : PartialBoolFun (Fin n → Bool)) :
    cautiousBPPNP1DTWith p f =
      ⨅ T : {T : CautiousBPPNP1DT n // T.Solves p f}, (T.1.cost : ℕ∞) := rfl

theorem cautiousBPPNP1DT_eq {n : ℕ} (f : PartialBoolFun (Fin n → Bool)) :
    cautiousBPPNP1DT f = cautiousBPPNP1DTWith (3 / 4) f := rfl

theorem BPPNP1DT.evalBranch_eq {n : ℕ} (T : BPPNP1DT n)
    (s : Fin T.r → Bool) (z : Fin n → Bool) :
    T.evalBranch s z = ((T.trees s).eval z).out (DNF.eval ((T.trees s).eval z).dnf z) := rfl

theorem BPPNP1DT.cost_eq {n : ℕ} (T : BPPNP1DT n) :
    T.cost = (univ.sup fun s => (T.trees s).depth) +
      (univ.sup fun s => treeLeafMax (fun lf => DNF.width lf.dnf) (T.trees s)) := rfl

theorem bppDT_eq {n : ℕ} (f : PartialBoolFun (Fin n → Bool)) :
    bppDT f = ⨅ T : {T : BPPDT n // T.Solves (3 / 4) f}, (T.1.cost : ℕ∞) := rfl

theorem MADT.cost_eq {n : ℕ} (T : MADT n) :
    T.cost = T.k + univ.sup (fun w => univ.sup fun s => (T.trees w s).depth) := rfl

theorem RectUnion.eval_eq {X Y : Type*} (U : RectUnion X Y) (x : X) (y : Y) :
    U.eval x y = @decide (∃ w, x ∈ U.alice w ∧ y ∈ U.bob w) (Classical.propDecidable _) := rfl

theorem RectUnion.eval_eq_true_iff {X Y : Type*} (U : RectUnion X Y) (x : X) (y : Y) :
    U.eval x y = true ↔ ∃ w, x ∈ U.alice w ∧ y ∈ U.bob w := by
  simp [RectUnion.eval]

theorem ZPPNP1CC.evalBranch_eq {X Y : Type*} (P : ZPPNP1CC X Y)
    (s : Fin P.r → Bool) (x : X) (y : Y) :
    P.evalBranch s x y = ((P.protos s).run x y).out (((P.protos s).run x y).union.eval x y) := rfl

theorem ZPPNP1CC.maxDepth_eq {X Y : Type*} (P : ZPPNP1CC X Y) :
    P.maxDepth = univ.sup (fun s => (P.protos s).depth) := rfl

theorem ZPPNP1CC.cost_eq {X Y : Type*} (P : ZPPNP1CC X Y) :
    P.cost = P.maxDepth + P.maxK := rfl

theorem CautiousLeafCC.paramK_direct {X Y : Type*} (b : Bool) :
    (CautiousLeafCC.direct (X := X) (Y := Y) b).paramK = 0 := rfl

theorem CautiousLeafCC.paramK_query {X Y : Type*} (U : RectUnion X Y) (flip : Bool) :
    (CautiousLeafCC.query U flip).paramK = U.k := rfl

theorem CautiousLeafCC.isQuery_direct {X Y : Type*} (b : Bool) :
    (CautiousLeafCC.direct (X := X) (Y := Y) b).isQuery = false := rfl

theorem CautiousLeafCC.isQuery_query {X Y : Type*} (U : RectUnion X Y) (flip : Bool) :
    (CautiousLeafCC.query U flip).isQuery = true := rfl

theorem CautiousLeafCC.eval_direct {X Y : Type*} (b : Bool) (x : X) (y : Y) :
    (CautiousLeafCC.direct (X := X) (Y := Y) b).eval x y = b := rfl

theorem CautiousLeafCC.eval_query {X Y : Type*} (U : RectUnion X Y) (flip : Bool) (x : X) (y : Y) :
    (CautiousLeafCC.query U flip).eval x y = xor (U.eval x y) flip := rfl

theorem CautiousBPPNP1CC.evalBranch_eq {X Y : Type*} (P : CautiousBPPNP1CC X Y)
    (s : Fin P.r → Bool) (x : X) (y : Y) :
    P.evalBranch s x y = ((P.protos s).run x y).eval x y := rfl

theorem CautiousBPPNP1CC.maxDepth_eq {X Y : Type*} (P : CautiousBPPNP1CC X Y) :
    P.maxDepth = univ.sup (fun s => (P.protos s).depth) := rfl

theorem CautiousBPPNP1CC.cost_eq {X Y : Type*} (P : CautiousBPPNP1CC X Y) :
    P.cost = P.maxDepth + P.maxK := rfl

theorem cautiousBPPNP1CCWith_eq {X Y : Type*} (p : ℝ) (F : PartialTwoPartyFun X Y) :
    cautiousBPPNP1CCWith p F =
      ⨅ P : {P : CautiousBPPNP1CC X Y // P.Solves p F}, (P.1.cost : ℕ∞) := rfl

theorem cautiousBPPNP1CC_eq {X Y : Type*} (F : PartialTwoPartyFun X Y) :
    cautiousBPPNP1CC F = cautiousBPPNP1CCWith (3 / 4) F := rfl

theorem MACC.cost_eq {X Y : Type*} (P : MACC X Y) :
    P.cost = P.k + univ.sup (fun w => univ.sup fun s => (P.protos w s).depth) := rfl

end Papers.lipics_stacs_2019_59
