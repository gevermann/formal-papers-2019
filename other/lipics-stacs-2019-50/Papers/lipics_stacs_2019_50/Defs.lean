module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Loff and Sagnik Mukhopadhyay, "Lifting
   Theorems for Equality", lipics-stacs-2019-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.DecisionTree.Leaves
public import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.Data.ENat.IInf

/-!
# Definitions for Lifting Theorems for Equality

Core definitions for `lipics-stacs-2019-50` ("Lifting Theorems for Equality" by Bruno Loff and
Sagnik Mukhopadhyay, STACS 2019): Boolean and two-party relations, composed problems, deterministic
query complexity `D^{dt}`, leaf complexity `L^{dt}`, 0-query complexity `D_0^{dt}` (Definition 9),
AND decision-trees and `D_{AND}^{dt}` (Definition 10), parity decision-trees and `D_{\oplus}^{dt}`,
and the Switch, Equality, Indexing, Disjointness, NOR, counterexample, and tea-break relations.
-/

public section

namespace Papers.lipics_stacs_2019_50

open Cslib Cslib.Communication Cslib.BitString

/-! ### Relations and composition -/

/-- A Boolean search relation over `p`-bit strings with answers in `C`. -/
abbrev BoolRel (p : ℕ) (C : Type*) : Type _ :=
  (Fin p → Bool) → C → Prop

/-- A two-party search relation over `A × B` with answers in `C`. -/
abbrev TwoPartyRel (A B C : Type*) : Type _ :=
  A → B → C → Prop

/-- Promise-guarded version of a relation `F`: whenever a valid answer exists for `(a, b)`, the
output `c` must satisfy `F a b c`. -/
def withPromise {A B C : Type*} (F : TwoPartyRel A B C) : TwoPartyRel A B C :=
  fun a b c => (∃ c', F a b c') → F a b c

/-- Composition `f ∘ g` of a `p`-bit Boolean relation `f` with a two-party gadget `g`. -/
def composeGadget {p : ℕ} {A B C : Type*} (f : BoolRel p C) (g : A → B → Bool) :
    TwoPartyRel (Fin p → A) (Fin p → B) C :=
  fun a b c => f (fun i => g (a i) (b i)) c

theorem composeGadget_iff {p : ℕ} {A B C : Type*} (f : BoolRel p C) (g : A → B → Bool)
    (a : Fin p → A) (b : Fin p → B) (c : C) :
    composeGadget f g a b c ↔ f (fun i => g (a i) (b i)) c := by
  rfl

/-- Composition `f ∘ h` of a `p`-bit Boolean relation `f` with a unary `n`-bit gadget `h`,
viewed as a relation on `(Fin p × Fin n) → Bool`. -/
def composeUnary {p n : ℕ} {C : Type*} (f : BoolRel p C) (h : BitString n → Bool) :
    ((Fin p × Fin n) → Bool) → C → Prop :=
  fun z c => f (fun i => h (fun j => z (i, j))) c

theorem composeUnary_iff {p n : ℕ} {C : Type*} (f : BoolRel p C) (h : BitString n → Bool)
    (z : (Fin p × Fin n) → Bool) (c : C) :
    composeUnary f h z c ↔ f (fun i => h (fun j => z (i, j))) c := by
  rfl

/-- Equality gadget on `n`-bit strings (`true` iff `x = y`). -/
def eqGadget (n : ℕ) : BitString n → BitString n → Bool :=
  Cslib.Communication.equality

/-- Indexing gadget on `n` bits: Alice holds `i : Fin n`, Bob holds `y : BitString n`. -/
def indGadget (n : ℕ) : Fin n → BitString n → Bool :=
  fun x y => y x

/-- Set-disjointness gadget on `n`-bit strings (`true` iff disjoint). -/
def disjGadget (n : ℕ) : BitString n → BitString n → Bool :=
  Cslib.Communication.disjointness

/-- `n`-bit NOR function (`true` iff all bits are `false`). -/
def norGadget (n : ℕ) : BitString n → Bool :=
  fun z => decide (∀ i, z i = false)

/-- Two-bit XOR gadget. -/
def xor2Gadget : Bool → Bool → Bool :=
  fun x y => x ^^ y

@[simp]
theorem eqGadget_eq_true_iff {n : ℕ} (x y : BitString n) :
    eqGadget n x y = true ↔ x = y := by
  simp [eqGadget, Cslib.Communication.equality]

@[simp]
theorem eqGadget_eq_false_iff {n : ℕ} (x y : BitString n) :
    eqGadget n x y = false ↔ x ≠ y := by
  simp [eqGadget, Cslib.Communication.equality]

@[simp]
theorem norGadget_eq_true_iff {n : ℕ} (z : BitString n) :
    norGadget n z = true ↔ ∀ i, z i = false := by
  simp [norGadget]

@[simp]
theorem disjGadget_eq_true_iff {n : ℕ} (x y : BitString n) :
    disjGadget n x y = true ↔ ∀ i, x i = true → y i = false := by
  simp [disjGadget, Cslib.Communication.disjointness]

@[simp]
theorem norGadget_add_eq_eqGadget {n : ℕ} (x y : BitString n) :
    norGadget n (x + y) = eqGadget n x y := by
  apply Bool.eq_iff_iff.mpr
  simp [norGadget, eqGadget, Cslib.Communication.equality, funext_iff, Pi.add_apply,
    Bool.add_eq_xor]

/-! ### Decision-tree complexity measures -/

/-- A decision tree `t` solves the search problem of `f` if whenever a valid answer exists for
`z`, `t.eval z` is a valid answer. -/
def SolvesTree {p : ℕ} {C : Type*} (t : DecisionTree (Fin p) C) (f : BoolRel p C) : Prop :=
  ∀ z, (∃ c, f z c) → f z (t.eval z)

theorem solvesTree_iff {p : ℕ} {C : Type*} (t : DecisionTree (Fin p) C) (f : BoolRel p C) :
    SolvesTree t f ↔ ∀ z, (∃ c, f z c) → f z (t.eval z) := by
  rfl

/-- The 0-depth of a deterministic decision tree (Definition 9): the maximum number of queries
answered `false` (`0`) along any root-to-leaf path. -/
def zeroDepth {ι β : Type*} : DecisionTree ι β → ℕ
  | .leaf _ => 0
  | .node _ ifFalse ifTrue => max (zeroDepth ifFalse + 1) (zeroDepth ifTrue)

@[simp]
theorem zeroDepth_leaf {ι β : Type*} (b : β) :
    zeroDepth (DecisionTree.leaf b : DecisionTree ι β) = 0 := by
  rfl

@[simp]
theorem zeroDepth_node {ι β : Type*} (i : ι) (t₀ t₁ : DecisionTree ι β) :
    zeroDepth (DecisionTree.node i t₀ t₁) = max (zeroDepth t₀ + 1) (zeroDepth t₁) := by
  rfl

/-- Deterministic query complexity `D^{dt}(f)` in `ℕ∞`. -/
noncomputable def eDdt {p : ℕ} {C : Type*} (f : BoolRel p C) : ℕ∞ :=
  ⨅ t : {t : DecisionTree (Fin p) C // SolvesTree t f}, (t.1.depth : ℕ∞)

/-- Leaf complexity `L^{dt}(f)` in `ℕ∞`. -/
noncomputable def eLdt {p : ℕ} {C : Type*} (f : BoolRel p C) : ℕ∞ :=
  ⨅ t : {t : DecisionTree (Fin p) C // SolvesTree t f}, (t.1.leafCount : ℕ∞)

/-- The 0-query complexity `D_0^{dt}(f)` (Definition 9) in `ℕ∞`. -/
noncomputable def eD0 {p : ℕ} {C : Type*} (f : BoolRel p C) : ℕ∞ :=
  ⨅ t : {t : DecisionTree (Fin p) C // SolvesTree t f}, (zeroDepth t.1 : ℕ∞)

/-- Deterministic communication complexity `D^{cc}(F)` of a two-party relation `F` in `ℕ∞`. -/
noncomputable def eDcc {A B C : Type*} (F : TwoPartyRel A B C) : ℕ∞ :=
  Protocol.ecomplexity (withPromise F) Set.univ Set.univ

theorem eDcc_le_depth {A B C : Type*} {F : TwoPartyRel A B C} {π : Protocol A B C}
    (hπ : ∀ a b, (∃ c, F a b c) → F a b (π.run a b)) :
    eDcc F ≤ π.depth :=
  Protocol.ecomplexity_le_depth fun a _ b _ => hπ a b

theorem le_eDcc_iff {A B C : Type*} {F : TwoPartyRel A B C} {k : ℕ∞} :
    k ≤ eDcc F ↔
      ∀ π : Protocol A B C, (∀ a b, (∃ c, F a b c) → F a b (π.run a b)) → k ≤ π.depth := by
  simp only [eDcc, Protocol.le_ecomplexity_iff]
  constructor
  · intro h π hπ
    exact h π fun a _ b _ => hπ a b
  · intro h π hπ
    exact h π fun a b => hπ a trivial b trivial

theorem eD0_le_zeroDepth {p : ℕ} {C : Type*} {f : BoolRel p C} {t : DecisionTree (Fin p) C}
    (ht : SolvesTree t f) : eD0 f ≤ zeroDepth t :=
  ENat.iInf_subtype_natCast_le ht

theorem le_eD0_iff {p : ℕ} {C : Type*} {f : BoolRel p C} {k : ℕ∞} :
    k ≤ eD0 f ↔ ∀ t : DecisionTree (Fin p) C, SolvesTree t f → k ≤ zeroDepth t :=
  ENat.le_iInf_subtype_natCast_iff

theorem eD0_le_nat_iff {p : ℕ} {C : Type*} {f : BoolRel p C} {d : ℕ} :
    eD0 f ≤ d ↔ ∃ t : DecisionTree (Fin p) C, SolvesTree t f ∧ zeroDepth t ≤ d := by
  constructor
  · intro h
    by_contra hall
    push Not at hall
    have hsucc : ((d + 1 : ℕ) : ℕ∞) ≤ eD0 f := by
      rw [le_eD0_iff]
      intro t ht
      exact_mod_cast Nat.succ_le_of_lt (hall t ht)
    have hle : ((d + 1 : ℕ) : ℕ∞) ≤ (d : ℕ∞) := hsucc.trans h
    have : d + 1 ≤ d := by exact_mod_cast hle
    omega
  · rintro ⟨t, ht, htz⟩
    exact (eD0_le_zeroDepth ht).trans (by exact_mod_cast htz)

theorem eDdt_le_depth {p : ℕ} {C : Type*} {f : BoolRel p C} {t : DecisionTree (Fin p) C}
    (ht : SolvesTree t f) : eDdt f ≤ t.depth :=
  ENat.iInf_subtype_natCast_le ht

theorem le_eDdt_iff {p : ℕ} {C : Type*} {f : BoolRel p C} {k : ℕ∞} :
    k ≤ eDdt f ↔ ∀ t : DecisionTree (Fin p) C, SolvesTree t f → k ≤ t.depth :=
  ENat.le_iInf_subtype_natCast_iff

theorem eLdt_le_leafCount {p : ℕ} {C : Type*} {f : BoolRel p C} {t : DecisionTree (Fin p) C}
    (ht : SolvesTree t f) : eLdt f ≤ t.leafCount :=
  ENat.iInf_subtype_natCast_le ht

theorem le_eLdt_iff {p : ℕ} {C : Type*} {f : BoolRel p C} {k : ℕ∞} :
    k ≤ eLdt f ↔ ∀ t : DecisionTree (Fin p) C, SolvesTree t f → k ≤ t.leafCount :=
  ENat.le_iInf_subtype_natCast_iff

/-! ### AND decision-trees and parity decision-trees -/

/-- An AND decision tree (Definition 10): each internal node queries the conjunction
`⋀_{i ∈ Q} z_i` of a subset `Q` of coordinates. -/
inductive AndDecisionTree (ι β : Type*) where
  /-- Leaf outputting `b`. -/
  | leaf (b : β)
  /-- Internal node querying `∀ i ∈ Q, z i = true`. -/
  | node (Q : Finset ι) (ifFalse ifTrue : AndDecisionTree ι β)

namespace AndDecisionTree

variable {ι β : Type*}

/-- Output of an AND decision tree on input `z`. -/
def eval : AndDecisionTree ι β → (ι → Bool) → β
  | leaf b, _ => b
  | node Q t₀ t₁, z => cond (decide (∀ i ∈ Q, z i = true)) (t₁.eval z) (t₀.eval z)

/-- Depth of an AND decision tree. -/
def depth : AndDecisionTree ι β → ℕ
  | leaf _ => 0
  | node _ t₀ t₁ => max t₀.depth t₁.depth + 1

@[simp]
theorem eval_leaf (b : β) (z : ι → Bool) : (leaf b : AndDecisionTree ι β).eval z = b := by
  rfl

@[simp]
theorem eval_node (Q : Finset ι) (t₀ t₁ : AndDecisionTree ι β) (z : ι → Bool) :
    (node Q t₀ t₁).eval z =
      cond (decide (∀ i ∈ Q, z i = true)) (t₁.eval z) (t₀.eval z) := by
  rfl

@[simp]
theorem depth_leaf (b : β) : (leaf b : AndDecisionTree ι β).depth = 0 := by
  rfl

@[simp]
theorem depth_node (Q : Finset ι) (t₀ t₁ : AndDecisionTree ι β) :
    (node Q t₀ t₁).depth = max t₀.depth t₁.depth + 1 := by
  rfl

/-- An AND decision tree solves `f` if it outputs a valid answer whenever one exists. -/
def Solves {p : ℕ} {C : Type*} (t : AndDecisionTree (Fin p) C) (f : BoolRel p C) : Prop :=
  ∀ z, (∃ c, f z c) → f z (t.eval z)

theorem solves_iff {p : ℕ} {C : Type*} (t : AndDecisionTree (Fin p) C) (f : BoolRel p C) :
    t.Solves f ↔ ∀ z, (∃ c, f z c) → f z (t.eval z) := by
  rfl

end AndDecisionTree

/-- AND-query complexity `D_{AND}^{dt}(f)` (Definition 10) in `ℕ∞`. -/
noncomputable def eDand {p : ℕ} {C : Type*} (f : BoolRel p C) : ℕ∞ :=
  ⨅ t : {t : AndDecisionTree (Fin p) C // t.Solves f}, (t.1.depth : ℕ∞)

theorem eDand_le_depth {p : ℕ} {C : Type*} {f : BoolRel p C} {t : AndDecisionTree (Fin p) C}
    (ht : t.Solves f) : eDand f ≤ t.depth :=
  ENat.iInf_subtype_natCast_le ht

theorem le_eDand_iff {p : ℕ} {C : Type*} {f : BoolRel p C} {k : ℕ∞} :
    k ≤ eDand f ↔ ∀ t : AndDecisionTree (Fin p) C, t.Solves f → k ≤ t.depth :=
  ENat.le_iInf_subtype_natCast_iff

/-- A parity decision tree: each internal node queries the XOR parity of a subset `Q` of
coordinates. -/
inductive ParityDecisionTree (ι β : Type*) where
  /-- Leaf outputting `b`. -/
  | leaf (b : β)
  /-- Internal node querying `parityOn Q z`. -/
  | node (Q : Finset ι) (ifFalse ifTrue : ParityDecisionTree ι β)

namespace ParityDecisionTree

variable {ι β : Type*}

/-- Output of a parity decision tree on input `z`. -/
def eval : ParityDecisionTree ι β → (ι → Bool) → β
  | leaf b, _ => b
  | node Q t₀ t₁, z => cond (parityOn Q z) (t₁.eval z) (t₀.eval z)

/-- Depth of a parity decision tree. -/
def depth : ParityDecisionTree ι β → ℕ
  | leaf _ => 0
  | node _ t₀ t₁ => max t₀.depth t₁.depth + 1

@[simp]
theorem eval_leaf (b : β) (z : ι → Bool) : (leaf b : ParityDecisionTree ι β).eval z = b := by
  rfl

@[simp]
theorem eval_node (Q : Finset ι) (t₀ t₁ : ParityDecisionTree ι β) (z : ι → Bool) :
    (node Q t₀ t₁).eval z = cond (parityOn Q z) (t₁.eval z) (t₀.eval z) := by
  rfl

@[simp]
theorem depth_leaf (b : β) : (leaf b : ParityDecisionTree ι β).depth = 0 := by
  rfl

@[simp]
theorem depth_node (Q : Finset ι) (t₀ t₁ : ParityDecisionTree ι β) :
    (node Q t₀ t₁).depth = max t₀.depth t₁.depth + 1 := by
  rfl

/-- A parity decision tree solves a relation `R` when it outputs a valid answer whenever one
exists. -/
def Solves {ι C : Type*} (t : ParityDecisionTree ι C) (R : (ι → Bool) → C → Prop) : Prop :=
  ∀ z, (∃ c, R z c) → R z (t.eval z)

theorem solves_iff {ι C : Type*} (t : ParityDecisionTree ι C) (R : (ι → Bool) → C → Prop) :
    t.Solves R ↔ ∀ z, (∃ c, R z c) → R z (t.eval z) := by
  rfl

end ParityDecisionTree

/-- Parity-query complexity `D_{\oplus}^{dt}(R)` in `ℕ∞`. -/
noncomputable def eDparity {ι C : Type*} (R : (ι → Bool) → C → Prop) : ℕ∞ :=
  ⨅ t : {t : ParityDecisionTree ι C // t.Solves R}, (t.1.depth : ℕ∞)

theorem eDparity_le_depth {ι C : Type*} {R : (ι → Bool) → C → Prop}
    {t : ParityDecisionTree ι C} (ht : t.Solves R) : eDparity R ≤ t.depth :=
  ENat.iInf_subtype_natCast_le ht

theorem le_eDparity_iff {ι C : Type*} {R : (ι → Bool) → C → Prop} {k : ℕ∞} :
    k ≤ eDparity R ↔ ∀ t : ParityDecisionTree ι C, t.Solves R → k ≤ t.depth :=
  ENat.le_iInf_subtype_natCast_iff

/-! ### Benchmark relations from Sections 1–2 -/

/-- The `Switch_p` relation: find `i ∈ {0, ..., p}` where `z_i = 1` and `z_{i+1} = 0` under the
boundary convention `z_0 = 1`, `z_{p+1} = 0`. -/
def switchRel (p : ℕ) : BoolRel p (Fin (p + 1)) :=
  fun z i =>
    (∀ h : 0 < i.1, z ⟨i.1 - 1, by omega⟩ = true) ∧
      (∀ h : i.1 < p, z ⟨i.1, h⟩ = false)

/-- Counterexample relation to Conjecture 4 (Section 1.2): distinguish Hamming weight `p`
(output `true`) from Hamming weight `p - 1` (output `false`), allowing either output when
`weight z < p - 1`. -/
def counterexampleRel (p : ℕ) : BoolRel p Bool :=
  fun z b =>
    (b = true ∧ (weight z = p ∨ weight z < p - 1)) ∨
      (b = false ∧ (weight z = p - 1 ∨ weight z < p - 1))

theorem counterexampleRel_iff (p : ℕ) (z : Fin p → Bool) (b : Bool) :
    counterexampleRel p z b ↔
      (b = true ∧ (weight z = p ∨ weight z < p - 1)) ∨
        (b = false ∧ (weight z = p - 1 ∨ weight z < p - 1)) := by
  rfl

/-- Bob's tea-break puzzle partial function `F` (Section 1.1 & Corollary 18): `1` (`true`) on the
all-zero string (`weight z = 0`) and `0` (`false`) on strings of Hamming weight `1`. -/
def teaBreakRel (p : ℕ) : BoolRel p Bool :=
  fun z b =>
    (weight z = 0 ∧ b = true) ∨ (weight z = 1 ∧ b = false)

theorem teaBreakRel_iff (p : ℕ) (z : Fin p → Bool) (b : Bool) :
    teaBreakRel p z b ↔ (weight z = 0 ∧ b = true) ∨ (weight z = 1 ∧ b = false) := by
  rfl

end Papers.lipics_stacs_2019_50
