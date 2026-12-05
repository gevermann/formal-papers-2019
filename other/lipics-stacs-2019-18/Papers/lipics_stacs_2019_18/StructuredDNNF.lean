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

public import CslibFrontier.Computability.Circuit.NNF.Basic
public import Papers.lipics_stacs_2019_18.OBDD

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Complete Structured DNNF, Width, Deduplication, and Constant Elimination (Sections 4.1-4.3)

This module formalizes Sections 4.1-4.3 of `lipics-stacs-2019-18`:
- `ExtVtree`: extended binary variable trees (allowing unlabeled constant leaves) and non-extended
  valid vtrees (`numNodes ≤ 2 * |vars|`).
- `StructuredLayers` & `CompleteStructuredDNNF`: layered structured DNNFs over an `ExtVtree`,
  with width (maximum number of `∨`-gates in any internal bag), determinism (`IsDeterministic`),
  and translation `toNNF` to `Cslib.Circuits.NNF` proving decomposability and preserving
  determinism and semantics.
- `ofCompleteOBDD` (Section 4.1): syntactic translation of a `CompleteOBDD` into an equivalent
  complete structured d-DNNF of the same width.
- `CompleteStructuredDNNF.dedup` (**Observation 3**): deduplicating `∧`-gates and leaf literals
  so every bag has size `≤ w ^ 2 + w` and total size is `≤ 2 * (w + w ^ 2) * |vars|` for `w ≥ 2`.
- `CompleteStructuredDNNF.elimConstants` (**Lemma 4**): eliminating all constant leaves whenever
  at least two variables remain, preserving equivalence, determinism, and width `≤ w`.
-/

public section

namespace Papers.lipics_stacs_2019_18

open Cslib.Circuits

/-! ### Extended Variable Trees (Vtrees) -/

/-- A binary extended variable tree (vtree) over variables `ι`, allowing unlabeled constant
leaves `.constLeaf` (Definition in Sections 4.1 & 4.3). -/
inductive ExtVtree (ι : Type*) where
  /-- Leaf labeled by a variable `x : ι`. -/
  | leaf (x : ι) : ExtVtree ι
  /-- Unlabeled leaf carrying constant inputs. -/
  | constLeaf : ExtVtree ι
  /-- Internal binary node with left and right children. -/
  | node (l r : ExtVtree ι) : ExtVtree ι
  deriving DecidableEq, Repr

namespace ExtVtree

variable {ι : Type*}

/-- Number of nodes (leaves and internal nodes) in an `ExtVtree`. -/
@[expose] def numNodes : ExtVtree ι → ℕ
  | .leaf _ => 1
  | .constLeaf => 1
  | .node l r => 1 + l.numNodes + r.numNodes

/-- Number of variable leaves in an `ExtVtree`. -/
@[expose] def varLeafCount : ExtVtree ι → ℕ
  | .leaf _ => 1
  | .constLeaf => 0
  | .node l r => l.varLeafCount + r.varLeafCount

/-- Whether an `ExtVtree` is non-extended (contains no `.constLeaf`). -/
@[expose] def IsNonExtended : ExtVtree ι → Prop
  | .leaf _ => True
  | .constLeaf => False
  | .node l r => l.IsNonExtended ∧ r.IsNonExtended

/-- Variable set appearing at the labeled leaves of an `ExtVtree`. -/
@[expose] def vars [DecidableEq ι] : ExtVtree ι → Finset ι
  | .leaf x => {x}
  | .constLeaf => ∅
  | .node l r => l.vars ∪ r.vars

/-- Variables of a variable leaf. -/
@[simp] theorem vars_leaf [DecidableEq ι] (x : ι) : (ExtVtree.leaf x).vars = {x} := rfl

/-- Variables of a constant leaf. -/
@[simp] theorem vars_constLeaf [DecidableEq ι] : (ExtVtree.constLeaf : ExtVtree ι).vars = ∅ := rfl

/-- Variables of an internal node. -/
@[simp] theorem vars_node [DecidableEq ι] (l r : ExtVtree ι) :
    (ExtVtree.node l r).vars = l.vars ∪ r.vars := rfl

/-- Validity: every variable appears at most once (left and right subtrees have disjoint variable
sets at every internal node). -/
@[expose] def IsValid [DecidableEq ι] : ExtVtree ι → Prop
  | .leaf _ => True
  | .constLeaf => True
  | .node l r => l.IsValid ∧ r.IsValid ∧ Disjoint l.vars r.vars

/-- In a non-extended valid vtree, the number of nodes is `2 * |vars| - 1` (`≤ 2 * |vars|`). -/
theorem numNodes_le_two_mul_vars [DecidableEq ι] {T : ExtVtree ι}
    (hne : T.IsNonExtended) (hval : T.IsValid) :
    T.numNodes + 1 ≤ 2 * T.vars.card := by
  induction T with
  | leaf x => simp [numNodes, vars]
  | constLeaf => exact False.elim hne
  | node l r ihl ihr =>
    obtain ⟨hnl, hnr⟩ := hne
    obtain ⟨hvl, hvr, hdisj⟩ := hval
    have hl := ihl hnl hvl
    have hr := ihr hnr hvr
    simp only [numNodes, vars, Finset.card_union_of_disjoint hdisj]
    omega

/-- In a non-extended vtree, `varLeafCount = vars.card` when valid. -/
theorem card_vars_eq_varLeafCount [DecidableEq ι] {T : ExtVtree ι} (hval : T.IsValid) :
    T.vars.card = T.varLeafCount := by
  induction T with
  | leaf x => simp [vars, varLeafCount]
  | constLeaf => simp [vars, varLeafCount]
  | node l r ihl ihr =>
    obtain ⟨hvl, hvr, hdisj⟩ := hval
    simp only [vars, varLeafCount, Finset.card_union_of_disjoint hdisj]
    rw [ihl hvl, ihr hvr]

/-- Remove variable labels belonging to `Z` by turning their leaves into `.constLeaf`. -/
@[expose] def forgetLeaves [DecidableEq ι] (Z : Finset ι) : ExtVtree ι → ExtVtree ι
  | .leaf x => if x ∈ Z then .constLeaf else .leaf x
  | .constLeaf => .constLeaf
  | .node l r => .node (l.forgetLeaves Z) (r.forgetLeaves Z)

/-- Variables of `T.forgetLeaves Z` equal `T.vars \ Z`. -/
theorem vars_forgetLeaves [DecidableEq ι] (Z : Finset ι) (T : ExtVtree ι) :
    (T.forgetLeaves Z).vars = T.vars \ Z := by
  induction T with
  | leaf x =>
    by_cases hx : x ∈ Z
    · simp only [forgetLeaves, vars, hx, ↓reduceIte]
      exact (Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr hx)).symm
    · simp only [forgetLeaves, vars, hx, ↓reduceIte]
      exact (Finset.sdiff_eq_self_iff_disjoint.mpr (Finset.disjoint_singleton_left.mpr hx)).symm
  | constLeaf => simp [forgetLeaves, vars]
  | node l r ihl ihr =>
    simp [forgetLeaves, vars, ihl, ihr, Finset.union_sdiff_distrib]

/-- `forgetLeaves` preserves validity. -/
theorem isValid_forgetLeaves [DecidableEq ι] (Z : Finset ι) {T : ExtVtree ι}
    (hval : T.IsValid) : (T.forgetLeaves Z).IsValid := by
  induction T with
  | leaf x => by_cases hx : x ∈ Z <;> simp [forgetLeaves, IsValid, hx]
  | constLeaf => simp [forgetLeaves, IsValid]
  | node l r ihl ihr =>
    obtain ⟨hvl, hvr, hdisj⟩ := hval
    refine ⟨ihl hvl, ihr hvr, ?_⟩
    rw [vars_forgetLeaves, vars_forgetLeaves]
    exact hdisj.mono Finset.sdiff_subset Finset.sdiff_subset

end ExtVtree

/-! ### Complete Structured DNNF Layers -/

/-- The gate layers of a complete structured DNNF structured over a vtree `T : ExtVtree ι` with
`n` output gates at the root. Every `.leaf x` holds literal inputs (`x` or `¬x`), every
`.constLeaf` holds constant inputs, and every `.node l r` holds `numOr` `∨`-gates taking inputs
from `numAnd` `∧`-gates, each combining one output gate of the left subcircuit and one of the
right subcircuit. -/
inductive StructuredLayers (ι : Type*) : ExtVtree ι → ℕ → Type _
  | leaf (x : ι) (n : ℕ) (lit : Fin n → Bool) : StructuredLayers ι (.leaf x) n
  | constLeaf (n : ℕ) (val : Fin n → Bool) : StructuredLayers ι .constLeaf n
  | node {l r : ExtVtree ι} {nl nr : ℕ}
      (left : StructuredLayers ι l nl) (right : StructuredLayers ι r nr)
      (numOr numAnd : ℕ)
      (andInputs : Fin numAnd → Fin nl × Fin nr)
      (orInputs : Fin numOr → Finset (Fin numAnd)) :
      StructuredLayers ι (.node l r) numOr

namespace StructuredLayers

variable {ι : Type*}

/-- Width of a `StructuredLayers`: maximum number of `∨`-gates in any internal bag. -/
@[expose] def width : {T : ExtVtree ι} → {n : ℕ} → StructuredLayers ι T n → ℕ
  | _, _, .leaf _ _ _ => 0
  | _, _, .constLeaf _ _ => 0
  | _, _, .node left right numOr _ _ _ => max numOr (max left.width right.width)

/-- Number of gates in the root bag `λ(t)`. -/
@[expose] def bagSize : {T : ExtVtree ι} → {n : ℕ} → StructuredLayers ι T n → ℕ
  | _, _, .leaf _ n _ => n
  | _, _, .constLeaf n _ => n
  | _, _, .node _ _ numOr numAnd _ _ => numOr + numAnd

/-- Total number of gates across all bags of `L`. -/
@[expose] def size : {T : ExtVtree ι} → {n : ℕ} → StructuredLayers ι T n → ℕ
  | _, _, .leaf _ n _ => n
  | _, _, .constLeaf n _ => n
  | _, _, .node left right numOr numAnd _ _ => numOr + numAnd + left.size + right.size

/-- Evaluate all output gates at the root of `L` under assignment `σ : ι → Bool`. -/
@[expose] def eval : {T : ExtVtree ι} → {n : ℕ} → (L : StructuredLayers ι T n) →
    (ι → Bool) → Fin n → Bool
  | _, _, .leaf x _ lit, σ, g => σ x == lit g
  | _, _, .constLeaf _ val, _, g => val g
  | _, _, .node left right _ _ andInputs orInputs, σ, g =>
    let lVal := left.eval σ
    let rVal := right.eval σ
    decide (∃ a ∈ orInputs g, (lVal (andInputs a).1 && rVal (andInputs a).2) = true)

/-- Value of an `∧`-gate at the root of a `.node` layer. -/
@[expose] def evalAnd {l r : ExtVtree ι} {nl nr : ℕ} (left : StructuredLayers ι l nl)
    (right : StructuredLayers ι r nr) {numAnd : ℕ}
    (andInputs : Fin numAnd → Fin nl × Fin nr)
    (σ : ι → Bool) (a : Fin numAnd) : Bool :=
  left.eval σ (andInputs a).1 && right.eval σ (andInputs a).2

/-- Unfolding `eval` at a `.node` layer. -/
theorem eval_node_iff {l r : ExtVtree ι} {nl nr : ℕ} (left : StructuredLayers ι l nl)
    (right : StructuredLayers ι r nr) (numOr numAnd : ℕ)
    (andInputs : Fin numAnd → Fin nl × Fin nr)
    (orInputs : Fin numOr → Finset (Fin numAnd))
    (σ : ι → Bool) (g : Fin numOr) :
    (StructuredLayers.node left right numOr numAnd andInputs orInputs).eval σ g = true ↔
      ∃ a ∈ orInputs g, left.eval σ (andInputs a).1 = true ∧
        right.eval σ (andInputs a).2 = true := by
  simp [eval, Bool.and_eq_true]

/-- Evaluation at every gate of `L` depends only on variables in `T.vars`. -/
theorem eval_congr [DecidableEq ι] : {T : ExtVtree ι} → {n : ℕ} → (L : StructuredLayers ι T n) →
    {σ₁ σ₂ : ι → Bool} → (∀ x ∈ T.vars, σ₁ x = σ₂ x) →
    ∀ g : Fin n, L.eval σ₁ g = L.eval σ₂ g
  | _, _, .leaf x _ lit, σ₁, σ₂, h, g => by
    simp only [eval]
    rw [h x (by simp [ExtVtree.vars])]
  | _, _, .constLeaf _ val, _, _, _, g => rfl
  | _, _, .node left right numOr numAnd andInputs orInputs, σ₁, σ₂, h, g => by
    rw [Bool.eq_iff_iff, eval_node_iff, eval_node_iff]
    have hl := eval_congr left (fun x hx => h x (by simp [ExtVtree.vars, hx]))
    have hr := eval_congr right (fun x hx => h x (by simp [ExtVtree.vars, hx]))
    simp only [hl, hr]

/-- Determinism: every `∨`-gate in every internal bag has mutually exclusive `∧`-gate children. -/
@[expose] def IsDeterministic : {T : ExtVtree ι} → {n : ℕ} → StructuredLayers ι T n → Prop
  | _, _, .leaf _ _ _ => True
  | _, _, .constLeaf _ _ => True
  | _, _, .node left right _ _ andInputs orInputs =>
    left.IsDeterministic ∧ right.IsDeterministic ∧
    ∀ (g : Fin _) (a₁ a₂ : Fin _),
      a₁ ∈ orInputs g → a₂ ∈ orInputs g → a₁ ≠ a₂ →
      ∀ σ : ι → Bool, ¬ (left.eval σ (andInputs a₁).1 = true ∧
        right.eval σ (andInputs a₁).2 = true ∧
        left.eval σ (andInputs a₂).1 = true ∧
        right.eval σ (andInputs a₂).2 = true)

/-- Maximum bag size across all nodes of `L` (leaves and internal bags). -/
@[expose] def maxBagSize : {T : ExtVtree ι} → {n : ℕ} → StructuredLayers ι T n → ℕ
  | _, _, .leaf _ n _ => n
  | _, _, .constLeaf n _ => n
  | _, _, .node left right numOr numAnd _ _ =>
    max (numOr + numAnd) (max left.maxBagSize right.maxBagSize)

/-- If every bag has size at most `B`, total size is at most `B * T.numNodes`. -/
theorem size_le_maxBagSize_mul_numNodes :
    {T : ExtVtree ι} → {n : ℕ} → (L : StructuredLayers ι T n) →
    L.size ≤ L.maxBagSize * T.numNodes
  | _, _, .leaf _ n _ => by simp [size, maxBagSize, ExtVtree.numNodes]
  | _, _, .constLeaf n _ => by simp [size, maxBagSize, ExtVtree.numNodes]
  | .node l r, _, .node left right numOr numAnd _ _ => by
    have hl := size_le_maxBagSize_mul_numNodes left
    have hr := size_le_maxBagSize_mul_numNodes right
    dsimp only [size, maxBagSize, ExtVtree.numNodes]
    have h1 : numOr + numAnd ≤ max (numOr + numAnd) (max left.maxBagSize right.maxBagSize) :=
      le_max_left _ _
    have h2 : left.maxBagSize ≤ max (numOr + numAnd) (max left.maxBagSize right.maxBagSize) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 : right.maxBagSize ≤ max (numOr + numAnd) (max left.maxBagSize right.maxBagSize) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hl' : left.size ≤ max (numOr + numAnd) (max left.maxBagSize right.maxBagSize) *
        l.numNodes := le_trans hl (Nat.mul_le_mul_right _ h2)
    have hr' : right.size ≤ max (numOr + numAnd) (max left.maxBagSize right.maxBagSize) *
        r.numNodes := le_trans hr (Nat.mul_le_mul_right _ h3)
    nlinarith

/-- Width of a variable leaf layer. -/
@[simp] theorem width_leaf (x : ι) (n : ℕ) (lit : Fin n → Bool) :
    (StructuredLayers.leaf x n lit).width = 0 := rfl

/-- Width of a constant leaf layer. -/
@[simp] theorem width_constLeaf (n : ℕ) (val : Fin n → Bool) :
    (StructuredLayers.constLeaf (ι := ι) n val).width = 0 := rfl

/-- Width of an internal node layer. -/
@[simp] theorem width_node {l r : ExtVtree ι} {nl nr : ℕ}
    (left : StructuredLayers ι l nl) (right : StructuredLayers ι r nr)
    (numOr numAnd : ℕ) (andInputs : Fin numAnd → Fin nl × Fin nr)
    (orInputs : Fin numOr → Finset (Fin numAnd)) :
    (StructuredLayers.node left right numOr numAnd andInputs orInputs).width =
      max numOr (max left.width right.width) := rfl

/-- Evaluation of a variable leaf layer. -/
@[simp] theorem eval_leaf (x : ι) (n : ℕ) (lit : Fin n → Bool) (σ : ι → Bool) (g : Fin n) :
    (StructuredLayers.leaf x n lit).eval σ g = (σ x == lit g) := rfl

/-- Evaluation of a constant leaf layer. -/
@[simp] theorem eval_constLeaf (n : ℕ) (val : Fin n → Bool) (σ : ι → Bool) (g : Fin n) :
    (StructuredLayers.constLeaf (ι := ι) n val).eval σ g = val g := rfl

/-- Evaluation of an internal node layer. -/
@[simp] theorem eval_node {l r : ExtVtree ι} {nl nr : ℕ}
    (left : StructuredLayers ι l nl) (right : StructuredLayers ι r nr)
    (numOr numAnd : ℕ) (andInputs : Fin numAnd → Fin nl × Fin nr)
    (orInputs : Fin numOr → Finset (Fin numAnd)) (σ : ι → Bool) (g : Fin numOr) :
    (StructuredLayers.node left right numOr numAnd andInputs orInputs).eval σ g =
      decide (∃ a ∈ orInputs g,
        (left.eval σ (andInputs a).1 && right.eval σ (andInputs a).2) = true) := rfl

end StructuredLayers

/-- A complete structured DNNF `(T, layers, root)` over variables `ι` with a valid vtree `T` and
designated output gate `root`. -/
structure CompleteStructuredDNNF (ι : Type*) [DecidableEq ι] where
  /-- Underlying (possibly extended) vtree. -/
  vtree : ExtVtree ι
  /-- Validity of `vtree` (every variable appears at most once). -/
  validVtree : vtree.IsValid
  /-- Number of output gates in the root bag. -/
  rootCount : ℕ
  /-- Gate layers structured over `vtree`. -/
  layers : StructuredLayers ι vtree rootCount
  /-- Designated output gate at the root of `vtree`. -/
  root : Fin rootCount

namespace CompleteStructuredDNNF

variable {ι : Type*} [DecidableEq ι]

/-- Evaluate a `CompleteStructuredDNNF` on an assignment `σ : ι → Bool`. -/
@[expose] def eval (D : CompleteStructuredDNNF ι) (σ : ι → Bool) : Bool :=
  D.layers.eval σ D.root

/-- Width of a `CompleteStructuredDNNF`. -/
@[expose] def width (D : CompleteStructuredDNNF ι) : ℕ :=
  D.layers.width

/-- Characterization of `CompleteStructuredDNNF.eval`. -/
theorem eval_eq (D : CompleteStructuredDNNF ι) (σ : ι → Bool) :
    D.eval σ = D.layers.eval σ D.root := rfl

/-- Characterization of `CompleteStructuredDNNF.width`. -/
theorem width_eq (D : CompleteStructuredDNNF ι) : D.width = D.layers.width := rfl

/-- Circuit size (total gate count) of a `CompleteStructuredDNNF`. -/
@[expose] def size (D : CompleteStructuredDNNF ι) : ℕ :=
  D.layers.size

/-- Determinism of a `CompleteStructuredDNNF`. -/
@[expose] def IsDeterministic (D : CompleteStructuredDNNF ι) : Prop :=
  D.layers.IsDeterministic

end CompleteStructuredDNNF

/-! ### Bridge to `Cslib.Circuits.NNF` -/

section NNFBridge

/-- Node type for converting a `StructuredLayers` into a `Cslib.Circuits.NNF`. -/
inductive LayerNNFNode {ι : Type*} :
    {T : ExtVtree ι} → {n : ℕ} → StructuredLayers ι T n → Type _
  | leafGate {x n lit} (g : Fin n) : LayerNNFNode (.leaf x n lit)
  | constGate {n val} (g : Fin n) : LayerNNFNode (.constLeaf n val)
  | nodeLeft {l r : ExtVtree ι} {nl nr : ℕ}
      {left : StructuredLayers ι l nl} {right : StructuredLayers ι r nr}
      {numOr numAnd andIn orIn} (v : LayerNNFNode left) :
      LayerNNFNode (.node left right numOr numAnd andIn orIn)
  | nodeRight {l r : ExtVtree ι} {nl nr : ℕ}
      {left : StructuredLayers ι l nl} {right : StructuredLayers ι r nr}
      {numOr numAnd andIn orIn} (v : LayerNNFNode right) :
      LayerNNFNode (.node left right numOr numAnd andIn orIn)
  | nodeAnd {l r : ExtVtree ι} {nl nr : ℕ}
      {left : StructuredLayers ι l nl} {right : StructuredLayers ι r nr}
      {numOr numAnd andIn orIn} (a : Fin numAnd) :
      LayerNNFNode (.node left right numOr numAnd andIn orIn)
  | nodeOrStep {l r : ExtVtree ι} {nl nr : ℕ}
      {left : StructuredLayers ι l nl} {right : StructuredLayers ι r nr}
      {numOr numAnd andIn orIn} (g : Fin numOr) (idx : Fin (numAnd + 1)) :
      LayerNNFNode (.node left right numOr numAnd andIn orIn)

private def layerHeight {ι : Type*} : {T : ExtVtree ι} → {n : ℕ} → StructuredLayers ι T n → ℕ
  | _, _, .leaf _ _ _ => 1
  | _, _, .constLeaf _ _ => 1
  | _, _, .node (nl := nl) (nr := nr) left right _ numAnd _ _ =>
    max nl 1 + max nr 1 + numAnd + layerHeight left + layerHeight right + 10

private def nodeOut {ι : Type*} :
    {T : ExtVtree ι} → {n : ℕ} → (L : StructuredLayers ι T n) → Fin n → LayerNNFNode L
  | _, _, .leaf _ _ _, g => .leafGate g
  | _, _, .constLeaf _ _, g => .constGate g
  | _, _, .node _ _ _ _ _ _, g => .nodeOrStep g 0

private noncomputable def orListAt {nl nr : ℕ} {numOr numAnd : ℕ}
    (_andIn : Fin numAnd → Fin nl × Fin nr)
    (orIn : Fin numOr → Finset (Fin numAnd))
    (g : Fin numOr) : List (Fin numAnd) :=
  (orIn g).toList.mergeSort (·.val ≤ ·.val)

private theorem mem_orListAt {nl nr numOr numAnd : ℕ}
    {andIn : Fin numAnd → Fin nl × Fin nr}
    {orIn : Fin numOr → Finset (Fin numAnd)} {g : Fin numOr} {a : Fin numAnd} :
    a ∈ orListAt andIn orIn g ↔ a ∈ orIn g := by
  simp [orListAt, (List.mergeSort_perm _ _).mem_iff]

private theorem length_orListAt_le {nl nr numOr numAnd : ℕ}
    (andIn : Fin numAnd → Fin nl × Fin nr)
    (orIn : Fin numOr → Finset (Fin numAnd)) (g : Fin numOr) :
    (orListAt andIn orIn g).length ≤ numAnd := by
  rw [orListAt, (List.mergeSort_perm _ _).length_eq, Finset.length_toList]
  exact le_trans (Finset.card_le_univ _) (by simp)

private def nnfGateMap {ι N N' : Type*} (f : N → N') : NNF.Gate ι N → NNF.Gate ι N'
  | .lit i b => .lit i b
  | .const b => .const b
  | .and l r => .and (f l) (f r)
  | .or l r => .or (f l) (f r)

private theorem nnf_eval_map {ι N N' : Type*} {C : NNF ι N} {C' : NNF ι N'}
    (f : N → N') (hf : ∀ v, C'.gate (f v) = nnfGateMap f (C.gate v)) (σ : ι → Bool) (v : N) :
    C'.eval σ (f v) = C.eval σ v := by
  induction v using C.induction_on with
  | h v ih =>
    cases hv : C.gate v with
    | lit i b =>
      have hv' : C'.gate (f v) = .lit i b := by rw [hf, hv]; rfl
      rw [C.eval_lit hv, C'.eval_lit hv']
    | const b =>
      have hv' : C'.gate (f v) = .const b := by rw [hf, hv]; rfl
      rw [C.eval_const hv, C'.eval_const hv']
    | and l r =>
      have hlt := C.and_lt v l r hv
      have hv' : C'.gate (f v) = .and (f l) (f r) := by rw [hf, hv]; rfl
      rw [C.eval_and hv, C'.eval_and hv', ih l hlt.1, ih r hlt.2]
    | or l r =>
      have hlt := C.or_lt v l r hv
      have hv' : C'.gate (f v) = .or (f l) (f r) := by rw [hf, hv]; rfl
      rw [C.eval_or hv, C'.eval_or hv', ih l hlt.1, ih r hlt.2]

private theorem nnf_vars_map {ι N N' : Type*} [DecidableEq ι] {C : NNF ι N} {C' : NNF ι N'}
    (f : N → N') (hf : ∀ v, C'.gate (f v) = nnfGateMap f (C.gate v)) (v : N) :
    C'.vars (f v) = C.vars v := by
  induction v using C.induction_on with
  | h v ih =>
    cases hv : C.gate v with
    | lit i b =>
      have hv' : C'.gate (f v) = .lit i b := by rw [hf, hv]; rfl
      rw [C.vars_lit hv, C'.vars_lit hv']
    | const b =>
      have hv' : C'.gate (f v) = .const b := by rw [hf, hv]; rfl
      rw [C.vars_const hv, C'.vars_const hv']
    | and l r =>
      have hlt := C.and_lt v l r hv
      have hv' : C'.gate (f v) = .and (f l) (f r) := by rw [hf, hv]; rfl
      rw [C.vars_and hv, C'.vars_and hv', ih l hlt.1, ih r hlt.2]
    | or l r =>
      have hlt := C.or_lt v l r hv
      have hv' : C'.gate (f v) = .or (f l) (f r) := by rw [hf, hv]; rfl
      rw [C.vars_or hv, C'.vars_or hv', ih l hlt.1, ih r hlt.2]

private noncomputable def layerNNFGate {ι : Type*} :
    {T : ExtVtree ι} → {n : ℕ} → (L : StructuredLayers ι T n) →
    LayerNNFNode L → NNF.Gate ι (LayerNNFNode L)
  | _, _, .leaf x _ lit, .leafGate g => .lit x (lit g)
  | _, _, .constLeaf _ val, .constGate g => .const (val g)
  | _, _, .node left _ _ _ _ _, .nodeLeft v => nnfGateMap .nodeLeft (layerNNFGate left v)
  | _, _, .node _ right _ _ _ _, .nodeRight v => nnfGateMap .nodeRight (layerNNFGate right v)
  | _, _, .node left right _ _ andIn _, .nodeAnd a =>
    .and (.nodeLeft (nodeOut left (andIn a).1)) (.nodeRight (nodeOut right (andIn a).2))
  | _, _, .node _ _ _ numAnd andIn orIn, .nodeOrStep g idx =>
    match (orListAt andIn orIn g).drop idx.val with
    | [] => .const false
    | a :: _rest =>
      if h : idx.val + 1 < numAnd + 1 then
        .or (.nodeAnd a) (.nodeOrStep g ⟨idx.val + 1, h⟩)
      else
        .const false

private def layerNNFRank {ι : Type*} :
    {T : ExtVtree ι} → {n : ℕ} → (L : StructuredLayers ι T n) → LayerNNFNode L → ℕ
  | _, _, .leaf _ _ _, _ => 0
  | _, _, .constLeaf _ _, _ => 0
  | _, _, .node left _ _ _ _ _, .nodeLeft v => layerNNFRank left v
  | _, _, .node _ right _ _ _ _, .nodeRight v => layerNNFRank right v
  | _, _, .node left right _ _ _ _, .nodeAnd _ =>
    max (layerHeight left) (layerHeight right) + 2
  | _, _, .node left right _ numAnd _ _, .nodeOrStep _ idx =>
    max (layerHeight left) (layerHeight right) + 3 + (numAnd - idx.val)

private theorem layerNNFRank_lt_layerHeight {ι : Type*} :
    {T : ExtVtree ι} → {n : ℕ} → (L : StructuredLayers ι T n) → (v : LayerNNFNode L) →
    layerNNFRank L v < layerHeight L
  | _, _, .leaf _ _ _, .leafGate _ => by simp [layerNNFRank, layerHeight]
  | _, _, .constLeaf _ _, .constGate _ => by simp [layerNNFRank, layerHeight]
  | _, _, .node left right _ _ _ _, .nodeLeft v => by
    have := layerNNFRank_lt_layerHeight left v
    simp only [layerNNFRank, layerHeight]; omega
  | _, _, .node left right _ _ _ _, .nodeRight v => by
    have := layerNNFRank_lt_layerHeight right v
    simp only [layerNNFRank, layerHeight]; omega
  | _, _, .node left right _ _ _ _, .nodeAnd _ => by
    simp only [layerNNFRank, layerHeight]; omega
  | _, _, .node left right _ numAnd _ _, .nodeOrStep _ idx => by
    have : numAnd - idx.val ≤ numAnd := Nat.sub_le _ _
    simp only [layerNNFRank, layerHeight]; omega

private theorem layerNNF_and_lt {ι : Type*} :
    {T : ExtVtree ι} → {n : ℕ} → (L : StructuredLayers ι T n) → (v l0 r0 : LayerNNFNode L) →
    layerNNFGate L v = .and l0 r0 →
    layerNNFRank L l0 < layerNNFRank L v ∧ layerNNFRank L r0 < layerNNFRank L v
  | _, _, .leaf _ _ _, .leafGate _, _, _, h => by simp [layerNNFGate] at h
  | _, _, .constLeaf _ _, .constGate _, _, _, h => by simp [layerNNFGate] at h
  | _, _, .node left _ _ _ _ _, .nodeLeft v, l0, r0, h => by
    cases hv : layerNNFGate left v <;> simp only [layerNNFGate, hv, nnfGateMap,
      reduceCtorEq, NNF.Gate.and.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact layerNNF_and_lt left v _ _ hv
  | _, _, .node _ right _ _ _ _, .nodeRight v, l0, r0, h => by
    cases hv : layerNNFGate right v <;> simp only [layerNNFGate, hv, nnfGateMap,
      reduceCtorEq, NNF.Gate.and.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact layerNNF_and_lt right v _ _ hv
  | _, _, .node left right _ _ andIn _, .nodeAnd a, l0, r0, h => by
    simp only [layerNNFGate, NNF.Gate.and.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h1 := layerNNFRank_lt_layerHeight left (nodeOut left (andIn a).1)
    have h2 := layerNNFRank_lt_layerHeight right (nodeOut right (andIn a).2)
    simp only [layerNNFRank]
    omega
  | _, _, .node _ _ _ numAnd andIn orIn, .nodeOrStep g idx, _, _, h => by
    simp only [layerNNFGate] at h
    split at h
    · cases h
    · split_ifs at h

private theorem layerNNF_or_lt {ι : Type*} :
    {T : ExtVtree ι} → {n : ℕ} → (L : StructuredLayers ι T n) → (v l0 r0 : LayerNNFNode L) →
    layerNNFGate L v = .or l0 r0 →
    layerNNFRank L l0 < layerNNFRank L v ∧ layerNNFRank L r0 < layerNNFRank L v
  | _, _, .leaf _ _ _, .leafGate _, _, _, h => by simp [layerNNFGate] at h
  | _, _, .constLeaf _ _, .constGate _, _, _, h => by simp [layerNNFGate] at h
  | _, _, .node left _ _ _ _ _, .nodeLeft v, l0, r0, h => by
    cases hv : layerNNFGate left v <;> simp only [layerNNFGate, hv, nnfGateMap,
      reduceCtorEq, NNF.Gate.or.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact layerNNF_or_lt left v _ _ hv
  | _, _, .node _ right _ _ _ _, .nodeRight v, l0, r0, h => by
    cases hv : layerNNFGate right v <;> simp only [layerNNFGate, hv, nnfGateMap,
      reduceCtorEq, NNF.Gate.or.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact layerNNF_or_lt right v _ _ hv
  | _, _, .node _ _ _ _ _ _, .nodeAnd _, _, _, h => by cases h
  | _, _, .node left right _ numAnd andIn orIn, .nodeOrStep g idx, l0, r0, h => by
    simp only [layerNNFGate] at h
    split at h
    · cases h
    · next a rest hs =>
      split_ifs at h with hlt
      simp only [NNF.Gate.or.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hlen := length_orListAt_le andIn orIn g
      have hdrop : (orListAt andIn orIn g).length - idx.val = rest.length + 1 := by
        have := congrArg List.length hs
        simpa using this
      have hidx : idx.val < numAnd := by omega
      simp only [layerNNFRank]
      omega

private noncomputable def layersToNNFAt {ι : Type*} {T : ExtVtree ι} {n : ℕ}
    (L : StructuredLayers ι T n) (r : LayerNNFNode L) : NNF ι (LayerNNFNode L) where
  gate := layerNNFGate L
  rank := layerNNFRank L
  and_lt := layerNNF_and_lt L
  or_lt := layerNNF_or_lt L
  root := r

private theorem eval_orStep {ι : Type*} {l r : ExtVtree ι} {nl nr : ℕ}
    (left : StructuredLayers ι l nl) (right : StructuredLayers ι r nr) {numOr numAnd : ℕ}
    (andIn : Fin numAnd → Fin nl × Fin nr)
    (orIn : Fin numOr → Finset (Fin numAnd))
    (rootNode : LayerNNFNode (.node left right numOr numAnd andIn orIn))
    (σ : ι → Bool) (g : Fin numOr) (idx : Fin (numAnd + 1)) :
    (layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode).eval σ (.nodeOrStep g idx) =
      true ↔
      ∃ a ∈ (orListAt andIn orIn g).drop idx.val,
        (layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode).eval σ (.nodeAnd a) =
          true := by
  let L := StructuredLayers.node left right numOr numAnd andIn orIn
  let C := layersToNNFAt L rootNode
  have hdrop : ∀ n (i : Fin (numAnd + 1)) (hn : numAnd - i.val ≤ n),
      C.eval σ (.nodeOrStep g i) = true ↔
        ∃ a ∈ (orListAt andIn orIn g).drop i.val, C.eval σ (.nodeAnd a) = true := by
    intro n
    induction n with
    | zero =>
      intro i hn
      have hlen := length_orListAt_le andIn orIn g
      have hge : (orListAt andIn orIn g).length ≤ i.val := by omega
      have hnil : (orListAt andIn orIn g).drop i.val = [] :=
        List.drop_eq_nil_of_le hge
      have hg : C.gate (.nodeOrStep g i) = .const false := by
        simp only [C, L, layersToNNFAt, layerNNFGate, hnil]
      rw [C.eval_const hg, hnil]
      simp
    | succ n ih =>
      intro i hn
      cases hs : (orListAt andIn orIn g).drop i.val with
      | nil =>
        have hg : C.gate (.nodeOrStep g i) = .const false := by
          simp only [C, L, layersToNNFAt, layerNNFGate, hs]
        rw [C.eval_const hg]
        simp
      | cons a rest =>
        have hlen := length_orListAt_le andIn orIn g
        have hdropLen : (orListAt andIn orIn g).length - i.val = rest.length + 1 := by
          have := congrArg List.length hs
          simpa using this
        have hilt : i.val + 1 < numAnd + 1 := by omega
        have hn' : numAnd - (⟨i.val + 1, hilt⟩ : Fin (numAnd + 1)).val ≤ n := by
          simp only; omega
        have hdropSucc : (orListAt andIn orIn g).drop (i.val + 1) = rest := by
          rw [← List.drop_drop, List.drop_one, hs, List.tail_cons]
        have ih' := ih ⟨i.val + 1, hilt⟩ hn'
        change C.eval σ (.nodeOrStep g ⟨i.val + 1, hilt⟩) = true ↔ _ at ih'
        rw [hdropSucc] at ih'
        have hg : C.gate (.nodeOrStep g i) =
            .or (.nodeAnd a) (.nodeOrStep g ⟨i.val + 1, hilt⟩) := by
          simp only [C, L, layersToNNFAt, layerNNFGate, hs, dite_eq_left hilt]
        rw [C.eval_or hg, Bool.or_eq_true, ih']
        simp only [List.mem_cons]
        constructor
        · rintro (ha | ⟨b, hb, hbe⟩)
          · exact ⟨a, Or.inl rfl, ha⟩
          · exact ⟨b, Or.inr hb, hbe⟩
        · rintro ⟨b, rfl | hb, hbe⟩
          · exact Or.inl hbe
          · exact Or.inr ⟨b, hb, hbe⟩
  exact hdrop numAnd idx (Nat.sub_le _ _)

private theorem eval_layersToNNFAt {ι : Type*} :
    {T : ExtVtree ι} → {n : ℕ} → (L : StructuredLayers ι T n) →
    (rootNode : LayerNNFNode L) → (σ : ι → Bool) → (g : Fin n) →
    (layersToNNFAt L rootNode).eval σ (nodeOut L g) = L.eval σ g
  | _, _, .leaf x n lit, rootNode, σ, g => by
    have hg : (layersToNNFAt (.leaf x n lit) rootNode).gate (nodeOut (.leaf x n lit) g) =
        .lit x (lit g) := by
      simp [layersToNNFAt, layerNNFGate, nodeOut]
    rw [NNF.eval_lit hg]
    rfl
  | _, _, .constLeaf n val, rootNode, σ, g => by
    have hg : (layersToNNFAt (.constLeaf n val) rootNode).gate (nodeOut (.constLeaf n val) g) =
        .const (val g) := by
      simp [layersToNNFAt, layerNNFGate, nodeOut]
    rw [NNF.eval_const hg]
    rfl
  | _, _, .node left right numOr numAnd andIn orIn, rootNode, σ, g => by
    rw [Bool.eq_iff_iff, StructuredLayers.eval_node_iff, nodeOut]
    rw [eval_orStep left right andIn orIn rootNode σ g 0]
    simp only [Fin.val_zero, List.drop_zero]
    refine exists_congr fun a => ?_
    rw [mem_orListAt]
    refine and_congr_right fun _ => ?_
    have hand : (layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode).gate
        (.nodeAnd a) = .and (.nodeLeft (nodeOut left (andIn a).1))
          (.nodeRight (nodeOut right (andIn a).2)) := by
      simp [layersToNNFAt, layerNNFGate]
    rw [NNF.eval_and hand, Bool.and_eq_true]
    have hlEq : (layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode).eval σ
        (.nodeLeft (nodeOut left (andIn a).1)) = left.eval σ (andIn a).1 := by
      rw [← eval_layersToNNFAt left (nodeOut left (andIn a).1) σ (andIn a).1]
      exact nnf_eval_map (C := layersToNNFAt left (nodeOut left (andIn a).1))
        (C' := layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode)
        .nodeLeft (fun _ => by simp [layersToNNFAt, layerNNFGate]) σ _
    have hrEq : (layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode).eval σ
        (.nodeRight (nodeOut right (andIn a).2)) = right.eval σ (andIn a).2 := by
      rw [← eval_layersToNNFAt right (nodeOut right (andIn a).2) σ (andIn a).2]
      exact nnf_eval_map (C := layersToNNFAt right (nodeOut right (andIn a).2))
        (C' := layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode)
        .nodeRight (fun _ => by simp [layersToNNFAt, layerNNFGate]) σ _
    rw [hlEq, hrEq]

private theorem vars_layersToNNFAt_subset {ι : Type*} [DecidableEq ι] :
    {T : ExtVtree ι} → {n : ℕ} → (L : StructuredLayers ι T n) →
    (rootNode : LayerNNFNode L) → (v : LayerNNFNode L) →
    (layersToNNFAt L rootNode).vars v ⊆ T.vars
  | .leaf x, _, .leaf _ n lit, rootNode, .leafGate g => by
    have hg : (layersToNNFAt (.leaf x n lit) rootNode).gate (.leafGate g) = .lit x (lit g) := by
      simp [layersToNNFAt, layerNNFGate]
    rw [NNF.vars_lit hg]
    simp [ExtVtree.vars]
  | .constLeaf, _, .constLeaf n val, rootNode, .constGate g => by
    have hg : (layersToNNFAt (.constLeaf n val) rootNode).gate (.constGate g) = .const (val g) := by
      simp [layersToNNFAt, layerNNFGate]
    rw [NNF.vars_const hg]
    exact Finset.empty_subset _
  | .node l r, _, .node left right numOr numAnd andIn orIn, rootNode, v => by
    let C := layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode
    change C.vars v ⊆ (l.node r).vars
    induction v using C.induction_on with
    | h v ih =>
      cases v with
      | nodeLeft u =>
        have hsub : C.vars (.nodeLeft u) = (layersToNNFAt left u).vars u :=
          nnf_vars_map (C := layersToNNFAt left u) (C' := C) .nodeLeft
            (fun _ => by simp [C, layersToNNFAt, layerNNFGate]) u
        rw [hsub]
        exact Finset.Subset.trans (vars_layersToNNFAt_subset left u u)
          (by simp [ExtVtree.vars])
      | nodeRight u =>
        have hsub : C.vars (.nodeRight u) = (layersToNNFAt right u).vars u :=
          nnf_vars_map (C := layersToNNFAt right u) (C' := C) .nodeRight
            (fun _ => by simp [C, layersToNNFAt, layerNNFGate]) u
        rw [hsub]
        exact Finset.Subset.trans (vars_layersToNNFAt_subset right u u)
          (by simp [ExtVtree.vars])
      | nodeAnd a =>
        have hand : C.gate (.nodeAnd a) =
            .and (.nodeLeft (nodeOut left (andIn a).1))
                 (.nodeRight (nodeOut right (andIn a).2)) := by
          simp [C, layersToNNFAt, layerNNFGate]
        rw [NNF.vars_and hand]
        have hl : C.vars (.nodeLeft (nodeOut left (andIn a).1)) ⊆ l.vars := by
          rw [nnf_vars_map (C := layersToNNFAt left (nodeOut left (andIn a).1))
            (C' := C) .nodeLeft (fun _ => by simp [C, layersToNNFAt, layerNNFGate])]
          exact vars_layersToNNFAt_subset left _ _
        have hr : C.vars (.nodeRight (nodeOut right (andIn a).2)) ⊆ r.vars := by
          rw [nnf_vars_map (C := layersToNNFAt right (nodeOut right (andIn a).2))
            (C' := C) .nodeRight (fun _ => by simp [C, layersToNNFAt, layerNNFGate])]
          exact vars_layersToNNFAt_subset right _ _
        exact Finset.union_subset (hl.trans (by simp [ExtVtree.vars]))
          (hr.trans (by simp [ExtVtree.vars]))
      | nodeOrStep g idx =>
        cases hlist : (orListAt andIn orIn g).drop idx.val with
        | nil =>
          have hg : C.gate (.nodeOrStep g idx) = .const false := by
            simp [C, layersToNNFAt, layerNNFGate, hlist]
          rw [NNF.vars_const hg]
          exact Finset.empty_subset _
        | cons a rest =>
          by_cases hlt : idx.val + 1 < numAnd + 1
          · have hg : C.gate (.nodeOrStep g idx) =
                .or (.nodeAnd a) (.nodeOrStep g ⟨idx.val + 1, hlt⟩) := by
              simp [C, layersToNNFAt, layerNNFGate, hlist, hlt]
            have hrank := C.or_lt _ _ _ hg
            rw [NNF.vars_or hg]
            exact Finset.union_subset (ih _ hrank.1) (ih _ hrank.2)
          · have hg : C.gate (.nodeOrStep g idx) = .const false := by
              simp [C, layersToNNFAt, layerNNFGate, hlist, hlt]
            rw [NNF.vars_const hg]
            exact Finset.empty_subset _

/-- Every `CompleteStructuredDNNF` yields a decomposable `Cslib.Circuits.NNF`. -/
noncomputable def CompleteStructuredDNNF.toNNF {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) : NNF ι (LayerNNFNode D.layers) :=
  layersToNNFAt D.layers (nodeOut D.layers D.root)

/-- `CompleteStructuredDNNF.toNNF` preserves evaluation semantics. -/
theorem CompleteStructuredDNNF.toFun_toNNF {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (σ : ι → Bool) :
    D.toNNF.toFun σ = D.eval σ :=
  eval_layersToNNFAt D.layers (nodeOut D.layers D.root) σ D.root

private theorem isDecomposable_layersToNNFAt {ι : Type*} [DecidableEq ι] :
    {T : ExtVtree ι} → {n : ℕ} → (hT : T.IsValid) → (L : StructuredLayers ι T n) →
    (rootNode : LayerNNFNode L) → (layersToNNFAt L rootNode).IsDecomposable
  | .leaf _, _, _, .leaf _ _ _, _, .leafGate _, _, _, hg => by
    simp [layersToNNFAt, layerNNFGate] at hg
  | .constLeaf, _, _, .constLeaf _ _, _, .constGate _, _, _, hg => by
    simp [layersToNNFAt, layerNNFGate] at hg
  | .node l r, _, ⟨hvl, hvr, hdisj⟩, .node left right numOr numAnd andIn orIn, rootNode,
      v, l0, r0, hg => by
    cases v with
    | nodeLeft u =>
      simp only [layersToNNFAt, layerNNFGate] at hg
      cases hu : layerNNFGate left u <;> simp only [hu, nnfGateMap, reduceCtorEq,
        NNF.Gate.and.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      rw [nnf_vars_map (C := layersToNNFAt left u)
            (C' := layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode)
            .nodeLeft (fun _ => by dsimp [layersToNNFAt, layerNNFGate]; rfl),
          nnf_vars_map (C := layersToNNFAt left u)
            (C' := layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode)
            .nodeLeft (fun _ => by dsimp [layersToNNFAt, layerNNFGate]; rfl)]
      exact isDecomposable_layersToNNFAt hvl left u u _ _ hu
    | nodeRight u =>
      simp only [layersToNNFAt, layerNNFGate] at hg
      cases hu : layerNNFGate right u <;> simp only [hu, nnfGateMap, reduceCtorEq,
        NNF.Gate.and.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      rw [nnf_vars_map (C := layersToNNFAt right u)
            (C' := layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode)
            .nodeRight (fun _ => by dsimp [layersToNNFAt, layerNNFGate]; rfl),
          nnf_vars_map (C := layersToNNFAt right u)
            (C' := layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode)
            .nodeRight (fun _ => by dsimp [layersToNNFAt, layerNNFGate]; rfl)]
      exact isDecomposable_layersToNNFAt hvr right u u _ _ hu
    | nodeAnd a =>
      simp only [layersToNNFAt, layerNNFGate, NNF.Gate.and.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      have hl : (layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode).vars
          (.nodeLeft (nodeOut left (andIn a).1)) ⊆ l.vars := by
        rw [nnf_vars_map (C := layersToNNFAt left (nodeOut left (andIn a).1))
          (C' := layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode)
          .nodeLeft (fun _ => by dsimp [layersToNNFAt, layerNNFGate]; rfl)]
        exact vars_layersToNNFAt_subset left _ _
      have hr : (layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode).vars
          (.nodeRight (nodeOut right (andIn a).2)) ⊆ r.vars := by
        rw [nnf_vars_map (C := layersToNNFAt right (nodeOut right (andIn a).2))
          (C' := layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode)
          .nodeRight (fun _ => by dsimp [layersToNNFAt, layerNNFGate]; rfl)]
        exact vars_layersToNNFAt_subset right _ _
      exact hdisj.mono hl hr
    | nodeOrStep g idx =>
      simp only [layersToNNFAt, layerNNFGate] at hg
      split at hg
      · cases hg
      · split_ifs at hg

/-- Every `CompleteStructuredDNNF` converts to a decomposable NNF (a DNNF). -/
theorem CompleteStructuredDNNF.isDecomposable_toNNF {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) : D.toNNF.IsDecomposable :=
  isDecomposable_layersToNNFAt D.validVtree D.layers (nodeOut D.layers D.root)

private theorem isDeterministic_layersToNNFAt {ι : Type*} :
    {T : ExtVtree ι} → {n : ℕ} → (L : StructuredLayers ι T n) → L.IsDeterministic →
    (rootNode : LayerNNFNode L) → (layersToNNFAt L rootNode).IsDeterministic
  | .leaf _, _, .leaf _ _ _, _, _, .leafGate _, _, _, hg, _ => by
    simp [layersToNNFAt, layerNNFGate] at hg
  | .constLeaf, _, .constLeaf _ _, _, _, .constGate _, _, _, hg, _ => by
    simp [layersToNNFAt, layerNNFGate] at hg
  | .node _ _, _, .node left right numOr numAnd andIn orIn, hdet, rootNode,
      v, l0, r0, hg, x => by
    obtain ⟨hdl, hdr, hdnode⟩ := hdet
    cases v with
    | nodeLeft u =>
      simp only [layersToNNFAt, layerNNFGate] at hg
      cases hu : layerNNFGate left u <;> simp only [hu, nnfGateMap, reduceCtorEq,
        NNF.Gate.or.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      rw [nnf_eval_map (C := layersToNNFAt left u)
            (C' := layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode)
            .nodeLeft (fun _ => by dsimp [layersToNNFAt, layerNNFGate]; rfl),
          nnf_eval_map (C := layersToNNFAt left u)
            (C' := layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode)
            .nodeLeft (fun _ => by dsimp [layersToNNFAt, layerNNFGate]; rfl)]
      exact isDeterministic_layersToNNFAt left hdl u u _ _ hu x
    | nodeRight u =>
      simp only [layersToNNFAt, layerNNFGate] at hg
      cases hu : layerNNFGate right u <;> simp only [hu, nnfGateMap, reduceCtorEq,
        NNF.Gate.or.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      rw [nnf_eval_map (C := layersToNNFAt right u)
            (C' := layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode)
            .nodeRight (fun _ => by dsimp [layersToNNFAt, layerNNFGate]; rfl),
          nnf_eval_map (C := layersToNNFAt right u)
            (C' := layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode)
            .nodeRight (fun _ => by dsimp [layersToNNFAt, layerNNFGate]; rfl)]
      exact isDeterministic_layersToNNFAt right hdr u u _ _ hu x
    | nodeAnd a =>
      simp [layersToNNFAt, layerNNFGate] at hg
    | nodeOrStep g idx =>
      simp only [layersToNNFAt, layerNNFGate] at hg
      split at hg
      · cases hg
      · next a rest hs =>
        split_ifs at hg with hlt
        simp only [NNF.Gate.or.injEq] at hg
        obtain ⟨rfl, rfl⟩ := hg
        rintro ⟨h1, h2⟩
        rw [eval_orStep left right andIn orIn rootNode x g ⟨idx.val + 1, hlt⟩] at h2
        obtain ⟨b, hbmem, hbtrue⟩ := h2
        have ha_in : a ∈ orIn g := mem_orListAt.mp (by
          have : a ∈ (orListAt andIn orIn g).drop idx.val := by rw [hs]; simp
          exact List.mem_of_mem_drop this)
        have hdropSucc : (orListAt andIn orIn g).drop (idx.val + 1) = rest := by
          rw [← List.drop_drop, List.drop_one, hs, List.tail_cons]
        have hb_in : b ∈ orIn g := mem_orListAt.mp (by
          rw [hdropSucc] at hbmem
          have : b ∈ (orListAt andIn orIn g).drop idx.val := by
            rw [hs]; exact List.mem_cons_of_mem _ hbmem
          exact List.mem_of_mem_drop this)
        have hne : a ≠ b := by
          intro heq
          subst heq
          have hnd : (orListAt andIn orIn g).Nodup :=
            ((List.mergeSort_perm _ _).nodup_iff).mpr (Finset.nodup_toList _)
          have hndDrop : ((orListAt andIn orIn g).drop idx.val).Nodup := hnd.drop
          rw [hs, List.nodup_cons] at hndDrop
          rw [hdropSucc] at hbmem
          exact hndDrop.1 hbmem
        have h1' : left.eval x (andIn a).1 = true ∧ right.eval x (andIn a).2 = true := by
          have hand : (layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode).gate
              (.nodeAnd a) = .and (.nodeLeft (nodeOut left (andIn a).1))
                (.nodeRight (nodeOut right (andIn a).2)) := by
            simp [layersToNNFAt, layerNNFGate]
          rw [NNF.eval_and hand, Bool.and_eq_true] at h1
          have hl1 : (layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode).eval x
              (.nodeLeft (nodeOut left (andIn a).1)) = left.eval x (andIn a).1 := by
            rw [← eval_layersToNNFAt left (nodeOut left (andIn a).1) x (andIn a).1]
            exact nnf_eval_map (C := layersToNNFAt left _)
              (C' := layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode)
              .nodeLeft (fun _ => by dsimp [layersToNNFAt, layerNNFGate]; rfl) x _
          have hr1 : (layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode).eval x
              (.nodeRight (nodeOut right (andIn a).2)) = right.eval x (andIn a).2 := by
            rw [← eval_layersToNNFAt right (nodeOut right (andIn a).2) x (andIn a).2]
            exact nnf_eval_map (C := layersToNNFAt right _)
              (C' := layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode)
              .nodeRight (fun _ => by dsimp [layersToNNFAt, layerNNFGate]; rfl) x _
          exact ⟨hl1 ▸ h1.1, hr1 ▸ h1.2⟩
        have h2' : left.eval x (andIn b).1 = true ∧ right.eval x (andIn b).2 = true := by
          have hand : (layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode).gate
              (.nodeAnd b) = .and (.nodeLeft (nodeOut left (andIn b).1))
                (.nodeRight (nodeOut right (andIn b).2)) := by
            simp [layersToNNFAt, layerNNFGate]
          rw [NNF.eval_and hand, Bool.and_eq_true] at hbtrue
          have hl2 : (layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode).eval x
              (.nodeLeft (nodeOut left (andIn b).1)) = left.eval x (andIn b).1 := by
            rw [← eval_layersToNNFAt left (nodeOut left (andIn b).1) x (andIn b).1]
            exact nnf_eval_map (C := layersToNNFAt left _)
              (C' := layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode)
              .nodeLeft (fun _ => by dsimp [layersToNNFAt, layerNNFGate]; rfl) x _
          have hr2 : (layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode).eval x
              (.nodeRight (nodeOut right (andIn b).2)) = right.eval x (andIn b).2 := by
            rw [← eval_layersToNNFAt right (nodeOut right (andIn b).2) x (andIn b).2]
            exact nnf_eval_map (C := layersToNNFAt right _)
              (C' := layersToNNFAt (.node left right numOr numAnd andIn orIn) rootNode)
              .nodeRight (fun _ => by dsimp [layersToNNFAt, layerNNFGate]; rfl) x _
          exact ⟨hl2 ▸ hbtrue.1, hr2 ▸ hbtrue.2⟩
        exact hdnode g a b ha_in hb_in hne x ⟨h1'.1, h1'.2, h2'.1, h2'.2⟩

/-- A deterministic `CompleteStructuredDNNF` converts to a deterministic NNF (a d-DNNF). -/
theorem CompleteStructuredDNNF.isDeterministic_toNNF {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (hdet : D.IsDeterministic) :
    D.toNNF.IsDeterministic :=
  isDeterministic_layersToNNFAt D.layers hdet (nodeOut D.layers D.root)

end NNFBridge

/-! ### Converting a Complete OBDD to a Complete Structured d-DNNF (Section 4.1) -/

section FromOBDD

private def obddSuffixPair {ι : Type*} (B : CompleteOBDD ι) :
    (k i : ℕ) → (hik : i + k = B.len) →
    Σ (T : ExtVtree ι), StructuredLayers ι T (B.layerSize ⟨i, Nat.lt_succ_of_le (by omega)⟩)
  | 0, i, hik =>
    have heq : i = B.len := by omega
    ⟨.constLeaf, .constLeaf _ (fun q => B.accept (q.cast (congrArg B.layerSize (Fin.ext heq))))⟩
  | k + 1, i, hik =>
    have hlt : i < B.len := by omega
    let numOr := B.layerSize ⟨i, Nat.lt_succ_of_le hlt.le⟩
    let left : StructuredLayers ι (.leaf (B.ord ⟨i, hlt⟩)) 2 :=
      .leaf (B.ord ⟨i, hlt⟩) 2 (fun b => decide (b.val = 1))
    let right := obddSuffixPair B k (i + 1) (by omega)
    let andIn : Fin (numOr * 2) → Fin 2 × Fin (B.layerSize ⟨i + 1, Nat.lt_succ_of_le (by omega)⟩) :=
      fun a => let p := finProdFinEquiv.symm a; (p.2, B.step ⟨i, hlt⟩ p.1 (decide (p.2.val = 1)))
    let orIn : Fin numOr → Finset (Fin (numOr * 2)) :=
      fun q => Finset.univ.image (fun b : Fin 2 => finProdFinEquiv (q, b))
    ⟨.node (.leaf (B.ord ⟨i, hlt⟩)) right.1, .node left right.2 numOr (numOr * 2) andIn orIn⟩

private theorem mem_vars_obddSuffixPair {ι : Type*} [DecidableEq ι]
    (B : CompleteOBDD ι) : ∀ (k i : ℕ) (hik : i + k = B.len) (t : Fin B.len),
    B.ord t ∈ (obddSuffixPair B k i hik).1.vars ↔ i ≤ t.val
  | 0, i, hik, t => by
    simp only [obddSuffixPair, ExtVtree.vars, Finset.notMem_empty, false_iff]
    have ht : t.val < B.len := t.isLt
    omega
  | k + 1, i, hik, t => by
    have ih := mem_vars_obddSuffixPair B k (i + 1) (by omega) t
    simp only [obddSuffixPair, ExtVtree.vars, Finset.mem_union, Finset.mem_singleton,
      B.ord.injective.eq_iff, Fin.ext_iff]
    rw [ih]
    omega

private theorem isValid_obddSuffixPair {ι : Type*} [DecidableEq ι]
    (B : CompleteOBDD ι) : ∀ (k i : ℕ) (hik : i + k = B.len),
    (obddSuffixPair B k i hik).1.IsValid
  | 0, i, hik => trivial
  | k + 1, i, hik => by
    refine ⟨trivial, isValid_obddSuffixPair B k (i + 1) (by omega), ?_⟩
    dsimp only [obddSuffixPair, ExtVtree.vars]
    rw [Finset.disjoint_singleton_left]
    intro hmem
    rw [mem_vars_obddSuffixPair] at hmem
    exact Nat.not_le_of_gt (Nat.lt_succ_self i) hmem

private theorem width_obddSuffixPair_le {ι : Type*}
    (B : CompleteOBDD ι) : ∀ (k i : ℕ) (hik : i + k = B.len),
    (obddSuffixPair B k i hik).2.width ≤ B.width
  | 0, _, _ => Nat.zero_le _
  | k + 1, i, hik =>
    max_le (B.layerSize_le_width _) (max_le (Nat.zero_le _)
      (width_obddSuffixPair_le B k (i + 1) (by omega)))

private theorem isDeterministic_obddSuffixPair {ι : Type*}
    (B : CompleteOBDD ι) : ∀ (k i : ℕ) (hik : i + k = B.len),
    (obddSuffixPair B k i hik).2.IsDeterministic
  | 0, _, _ => trivial
  | k + 1, i, hik => by
    refine ⟨trivial, isDeterministic_obddSuffixPair B k (i + 1) (by omega),
        fun q a₁ a₂ ha₁ ha₂ hne σ ⟨hl₁, _, hl₂, _⟩ => ?_⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha₁ ha₂
    obtain ⟨b₁, rfl⟩ := ha₁
    obtain ⟨b₂, rfl⟩ := ha₂
    simp only [StructuredLayers.eval, Equiv.symm_apply_apply] at hl₁ hl₂
    have hb1 : decide (b₁.val = 1) = σ (B.ord ⟨i, by omega⟩) :=
      (beq_iff_eq.mp hl₁).symm
    have hb2 : decide (b₂.val = 1) = σ (B.ord ⟨i, by omega⟩) :=
      (beq_iff_eq.mp hl₂).symm
    have hbEq : b₁ = b₂ := by
      fin_cases b₁ <;> fin_cases b₂ <;> simp_all
    exact hne (congrArg (fun b => finProdFinEquiv (q, b)) hbEq)

private theorem runBitsFromTo_cons {ι : Type*} (B : CompleteOBDD ι) (vals : Fin B.len → Bool)
    (i : ℕ) (hlt : i < B.len) (q : Fin (B.layerSize ⟨i, Nat.lt_succ_of_le hlt.le⟩)) :
    ∀ k (hik : i + 1 ≤ k) (hk : k ≤ B.len),
      B.runBitsFromTo vals (i + 1) hlt (B.step ⟨i, hlt⟩ q (vals ⟨i, hlt⟩)) k hik hk =
        B.runBitsFromTo vals i hlt.le q k (Nat.le_of_succ_le hik) hk
  | 0, hik, _ => absurd hik (Nat.not_succ_le_zero _)
  | k + 1, hik, hk => by
    by_cases heq : i + 1 = k + 1
    · obtain rfl : i = k := Nat.succ.inj heq
      rw [CompleteOBDD.runBitsFromTo_self, CompleteOBDD.runBitsFromTo_step B vals i i le_rfl hlt q,
        CompleteOBDD.runBitsFromTo_self]
    · have hik' : i + 1 ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hik heq)
      have hlt_k : k < B.len := hk
      have ih := runBitsFromTo_cons B vals i hlt q k hik' hlt_k.le
      rw [CompleteOBDD.runBitsFromTo_step B vals (i + 1) k hik' hlt_k,
        CompleteOBDD.runBitsFromTo_step B vals i k (Nat.le_of_succ_le hik') hlt_k, ih]

private theorem eval_obddSuffixPair {ι : Type*}
    (B : CompleteOBDD ι) (σ : ι → Bool) :
    ∀ (k i : ℕ) (hik : i + k = B.len)
      (q : Fin (B.layerSize ⟨i, Nat.lt_succ_of_le (by omega)⟩)),
    (obddSuffixPair B k i hik).2.eval σ q =
      B.accept (B.runBitsFromTo (fun t => σ (B.ord t)) i (by omega) q B.len (by omega) le_rfl)
  | 0, i, hik, q => by
    have heq : i = B.len := by omega
    subst heq
    rw [CompleteOBDD.runBitsFromTo_self]
    rfl
  | k + 1, i, hik, q => by
    have hlt : i < B.len := by omega
    have ih := eval_obddSuffixPair B σ k (i + 1) (by omega)
    have hstep := runBitsFromTo_cons B (fun t => σ (B.ord t)) i hlt q B.len hlt le_rfl
    dsimp only [obddSuffixPair]
    rw [Bool.eq_iff_iff, StructuredLayers.eval_node_iff]
    constructor
    · rintro ⟨a, ha, hl, hr⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha
      obtain ⟨b, rfl⟩ := ha
      simp only [StructuredLayers.eval, Equiv.symm_apply_apply] at hl hr
      have hb : decide (b.val = 1) = σ (B.ord ⟨i, hlt⟩) :=
        (beq_iff_eq.mp hl).symm
      rw [ih, hb, hstep] at hr
      exact hr
    · intro hacc
      let b0 : Fin 2 := if σ (B.ord ⟨i, hlt⟩) then 1 else 0
      have hb0 : decide (b0.val = 1) = σ (B.ord ⟨i, hlt⟩) := by
        cases hσ : σ (B.ord ⟨i, hlt⟩) <;> simp [b0, hσ]
      refine ⟨finProdFinEquiv (q, b0), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, ?_⟩
      · simp [StructuredLayers.eval, Equiv.symm_apply_apply, hb0]
      · simp only [Equiv.symm_apply_apply]
        rw [ih, hb0, hstep]
        exact hacc

/-- Syntactic conversion of a `CompleteOBDD` into an equivalent `CompleteStructuredDNNF`
of width at most `B.width` (Section 4.1). -/
def CompleteOBDD.toStructuredDNNF {ι : Type*} [DecidableEq ι] (B : CompleteOBDD ι) :
    CompleteStructuredDNNF ι where
  vtree := (obddSuffixPair B B.len 0 (Nat.zero_add B.len)).1
  validVtree := isValid_obddSuffixPair B B.len 0 (Nat.zero_add B.len)
  rootCount := B.layerSize 0
  layers := (obddSuffixPair B B.len 0 (Nat.zero_add B.len)).2
  root := B.start

/-- `CompleteOBDD.toStructuredDNNF` computes the same Boolean function as `B`. -/
theorem CompleteOBDD.eval_toStructuredDNNF {ι : Type*} [DecidableEq ι]
    (B : CompleteOBDD ι) (σ : ι → Bool) :
    B.toStructuredDNNF.eval σ = B.eval σ := by
  dsimp only [CompleteStructuredDNNF.eval, CompleteOBDD.toStructuredDNNF]
  have hev := eval_obddSuffixPair B σ B.len 0 (Nat.zero_add B.len) B.start
  have hz := B.runBitsFromTo_runBits (fun t => σ (B.ord t)) 0 B.len (Nat.zero_le _) le_rfl
  exact hev.trans (congrArg B.accept hz)

/-- `CompleteOBDD.toStructuredDNNF` has width at most `B.width`. -/
theorem CompleteOBDD.width_toStructuredDNNF_le {ι : Type*} [DecidableEq ι]
    (B : CompleteOBDD ι) :
    B.toStructuredDNNF.width ≤ B.width :=
  width_obddSuffixPair_le B B.len 0 (Nat.zero_add B.len)

/-- `CompleteOBDD.toStructuredDNNF` is deterministic (a complete structured d-DNNF). -/
theorem CompleteOBDD.isDeterministic_toStructuredDNNF {ι : Type*} [DecidableEq ι]
    (B : CompleteOBDD ι) :
    B.toStructuredDNNF.IsDeterministic :=
  isDeterministic_obddSuffixPair B B.len 0 (Nat.zero_add B.len)

end FromOBDD

/-! ### Deduplication and Size Bound (Section 4.2, Observation 3) -/

section Observation3

private def dedupLayers {ι : Type*} :
    {T : ExtVtree ι} → {n : ℕ} → (L : StructuredLayers ι T n) →
    Σ (n' : ℕ), StructuredLayers ι T n' × (Fin n → Fin n')
  | _, _, .leaf x _ lit =>
    ⟨2, .leaf x 2 (fun i => decide (i.val = 1)), fun g => if lit g then 1 else 0⟩
  | _, _, .constLeaf _ val =>
    ⟨2, .constLeaf 2 (fun i => decide (i.val = 1)), fun g => if val g then 1 else 0⟩
  | _, _, .node left right numOr _ andIn orIn =>
    let resL := dedupLayers left
    let resR := dedupLayers right
    let nl' := resL.1
    let nr' := resR.1
    let fL := resL.2.2
    let fR := resR.2.2
    let andIn' : Fin (nl' * nr') → Fin nl' × Fin nr' := finProdFinEquiv.symm
    let orIn' : Fin numOr → Finset (Fin (nl' * nr')) :=
      fun g => (orIn g).image (fun a => finProdFinEquiv (fL (andIn a).1, fR (andIn a).2))
    ⟨numOr, .node resL.2.1 resR.2.1 numOr (nl' * nr') andIn' orIn', id⟩

private theorem dedupLayers_eval {ι : Type*} :
    {T : ExtVtree ι} → {n : ℕ} → (L : StructuredLayers ι T n) →
    ∀ (σ : ι → Bool) (g : Fin n),
      (dedupLayers L).2.1.eval σ ((dedupLayers L).2.2 g) = L.eval σ g
  | _, _, .leaf x _ lit, σ, g => by
    cases hlit : lit g <;> simp [dedupLayers, StructuredLayers.eval, hlit]
  | _, _, .constLeaf _ val, σ, g => by
    cases hval : val g <;> simp [dedupLayers, StructuredLayers.eval, hval]
  | _, _, .node left right numOr numAnd andIn orIn, σ, g => by
    rw [Bool.eq_iff_iff]
    dsimp only [dedupLayers, id_eq]
    rw [StructuredLayers.eval_node_iff, StructuredLayers.eval_node_iff]
    constructor
    · rintro ⟨a', ha', hl, hr⟩
      simp only [Finset.mem_image] at ha'
      obtain ⟨a, ha, rfl⟩ := ha'
      simp only [Equiv.symm_apply_apply] at hl hr
      rw [dedupLayers_eval left] at hl
      rw [dedupLayers_eval right] at hr
      exact ⟨a, ha, hl, hr⟩
    · rintro ⟨a, ha, hl, hr⟩
      refine ⟨finProdFinEquiv ((dedupLayers left).2.2 (andIn a).1,
        (dedupLayers right).2.2 (andIn a).2), Finset.mem_image_of_mem _ ha, ?_⟩
      simp only [Equiv.symm_apply_apply]
      exact ⟨(dedupLayers_eval left σ (andIn a).1).symm ▸ hl,
        (dedupLayers_eval right σ (andIn a).2).symm ▸ hr⟩

private theorem dedupLayers_width {ι : Type*} :
    {T : ExtVtree ι} → {n : ℕ} → (L : StructuredLayers ι T n) →
    (dedupLayers L).2.1.width = L.width
  | _, _, .leaf _ _ _ => rfl
  | _, _, .constLeaf _ _ => rfl
  | _, _, .node left right numOr _ _ _ => by
    dsimp only [dedupLayers, StructuredLayers.width]
    rw [dedupLayers_width left, dedupLayers_width right]

private theorem dedupLayers_isDeterministic {ι : Type*} :
    {T : ExtVtree ι} → {n : ℕ} → (L : StructuredLayers ι T n) →
    L.IsDeterministic → (dedupLayers L).2.1.IsDeterministic
  | _, _, .leaf _ _ _, _ => trivial
  | _, _, .constLeaf _ _, _ => trivial
  | _, _, .node left right numOr numAnd andIn orIn, hdet => by
    obtain ⟨hdl, hdr, hdnode⟩ := hdet
    refine ⟨dedupLayers_isDeterministic left hdl, dedupLayers_isDeterministic right hdr, ?_⟩
    intro g a₁' a₂' ha₁' ha₂' hne σ ⟨hl₁, hr₁, hl₂, hr₂⟩
    simp only [Finset.mem_image] at ha₁' ha₂'
    obtain ⟨a₁, ha₁, rfl⟩ := ha₁'
    obtain ⟨a₂, ha₂, rfl⟩ := ha₂'
    have hneA : a₁ ≠ a₂ := fun heq => hne (by subst heq; rfl)
    simp only [Equiv.symm_apply_apply] at hl₁ hr₁ hl₂ hr₂
    rw [dedupLayers_eval left] at hl₁ hl₂
    rw [dedupLayers_eval right] at hr₁ hr₂
    exact hdnode g a₁ a₂ ha₁ ha₂ hneA σ ⟨hl₁, hr₁, hl₂, hr₂⟩

private theorem dedupLayers_rootCount_le {ι : Type*} :
    {T : ExtVtree ι} → {n : ℕ} → (L : StructuredLayers ι T n) →
    {w : ℕ} → (hw2 : 2 ≤ w) → (hw : L.width ≤ w) →
    (dedupLayers L).1 ≤ w
  | _, _, .leaf _ _ _, _, hw2, _ => hw2
  | _, _, .constLeaf _ _, _, hw2, _ => hw2
  | _, _, .node _ _ _ _ _ _, _, _, hw => le_trans (le_max_left _ _) hw

private theorem dedupLayers_maxBagSize_le {ι : Type*} :
    {T : ExtVtree ι} → {n : ℕ} → (L : StructuredLayers ι T n) →
    {w : ℕ} → (hw2 : 2 ≤ w) → (hw : L.width ≤ w) →
    (dedupLayers L).2.1.maxBagSize ≤ w ^ 2 + w
  | _, _, .leaf _ _ _, _, hw2, _ => by
    dsimp only [dedupLayers, StructuredLayers.maxBagSize]
    omega
  | _, _, .constLeaf _ _, _, hw2, _ => by
    dsimp only [dedupLayers, StructuredLayers.maxBagSize]
    omega
  | _, _, .node left right numOr _ _ _, w, hw2, hw => by
    have hnum : numOr ≤ w := le_trans (le_max_left _ _) hw
    have hwL : left.width ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw
    have hwR : right.width ≤ w := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw
    have ihL := dedupLayers_maxBagSize_le left hw2 hwL
    have ihR := dedupLayers_maxBagSize_le right hw2 hwR
    have hnl : (dedupLayers left).1 ≤ w := dedupLayers_rootCount_le left hw2 hwL
    have hnr : (dedupLayers right).1 ≤ w := dedupLayers_rootCount_le right hw2 hwR
    have hmul : (dedupLayers left).1 * (dedupLayers right).1 ≤ w ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hnl hnr
    dsimp only [dedupLayers, StructuredLayers.maxBagSize]
    exact max_le (by omega) (max_le ihL ihR)

/-- **Observation 3 (Deduplication)**: deduplicating identical `∧`-gates and normalizing leaf
bags keeps width and determinism unchanged while reducing every bag to size `≤ w ^ 2 + w` and total
size to `≤ 2 * (w + w ^ 2) * |vars|` whenever `2 ≤ w`. -/
def CompleteStructuredDNNF.dedup {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) : CompleteStructuredDNNF ι where
  vtree := D.vtree
  validVtree := D.validVtree
  rootCount := (dedupLayers D.layers).1
  layers := (dedupLayers D.layers).2.1
  root := (dedupLayers D.layers).2.2 D.root

/-- Deduplication preserves evaluation semantics. -/
theorem CompleteStructuredDNNF.eval_dedup {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (σ : ι → Bool) :
    D.dedup.eval σ = D.eval σ :=
  dedupLayers_eval D.layers σ D.root

/-- Deduplication preserves width. -/
theorem CompleteStructuredDNNF.width_dedup {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) :
    D.dedup.width = D.width :=
  dedupLayers_width D.layers

/-- Deduplication preserves determinism. -/
theorem CompleteStructuredDNNF.isDeterministic_dedup {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (hdet : D.IsDeterministic) :
    D.dedup.IsDeterministic :=
  dedupLayers_isDeterministic D.layers hdet

/-- For width `w ≥ 2`, every bag in `D.dedup` has size at most `w ^ 2 + w`. -/
theorem CompleteStructuredDNNF.maxBagSize_dedup_le {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (hw2 : 2 ≤ D.width) :
    D.dedup.layers.maxBagSize ≤ D.width ^ 2 + D.width :=
  dedupLayers_maxBagSize_le D.layers hw2 le_rfl

/-- **Observation 3 (Total Size Bound)**: for a non-extended `CompleteStructuredDNNF` of width
`w ≥ 2`, `D.dedup.size ≤ 2 * (w + w ^ 2) * D.vtree.vars.card`. -/
theorem CompleteStructuredDNNF.size_dedup_le {ι : Type*} [DecidableEq ι]
    (D : CompleteStructuredDNNF ι) (hne : D.vtree.IsNonExtended) (hw2 : 2 ≤ D.width) :
    D.dedup.size ≤ 2 * (D.width + D.width ^ 2) * D.vtree.vars.card := by
  have h1 := D.dedup.layers.size_le_maxBagSize_mul_numNodes
  have h2 := D.maxBagSize_dedup_le hw2
  have h3 := D.vtree.numNodes_le_two_mul_vars hne D.validVtree
  have hnum : D.vtree.numNodes ≤ 2 * D.vtree.vars.card := by omega
  have hbag : D.dedup.layers.maxBagSize ≤ D.width + D.width ^ 2 := by omega
  calc
    D.dedup.size ≤ D.dedup.layers.maxBagSize * D.vtree.numNodes := h1
    _ ≤ (D.width + D.width ^ 2) * (2 * D.vtree.vars.card) := Nat.mul_le_mul hbag hnum
    _ = 2 * (D.width + D.width ^ 2) * D.vtree.vars.card := by ac_rfl

end Observation3

end Papers.lipics_stacs_2019_18

