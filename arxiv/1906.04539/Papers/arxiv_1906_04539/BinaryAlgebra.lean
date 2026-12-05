module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Ellerman, "A Graph-theoretic Method to Define any Boolean Operation on Partitions",
arXiv:1906.04539v1, https://arxiv.org/abs/1906.04539 (DOI: 10.26493/2590-9770.1259.9d5). Original
paper copyright (c) 2019 David Ellerman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1906_04539.BooleanOperations
public import Papers.arxiv_1906_04539.PartitionImplication

/-!
# Relationships Between Binary Boolean Operations on Partitions

This module formalizes the Section 4/5 implication bridge and Section 7 of David Ellerman, *A
Graph-theoretic Method to Define any Boolean Operation on Partitions* (`arXiv:1906.04539v1`),
working over an arbitrary universe `U : Type*` without finiteness or decidability assumptions, and
providing explicit 3-element (`Fin 3` and general three-distinct-element) non-reduction witnesses.

## Main declarations

* `Papers.arxiv_1906_04539.boolOpGraph₂_imp_eq_impGraph`,
  `Papers.arxiv_1906_04539.graphBoolOp₂_imp_eq_blocksImp`: bridge identifying the graph-theoretic
  implication operation from Section 5 with the Section 4 `impGraph` and `blocksImp`.
* `Papers.arxiv_1906_04539.card_binaryBoolFun`, `Papers.arxiv_1906_04539.subsetBoolOp₂`,
  `Papers.arxiv_1906_04539.subsetBoolOp₂_def`, `Papers.arxiv_1906_04539.NotOrExpr`,
  `Papers.arxiv_1906_04539.BoolExpr`, `Papers.arxiv_1906_04539.evalNotOrBool`,
  `Papers.arxiv_1906_04539.evalNotOrSubset`, `Papers.arxiv_1906_04539.evalBoolExpr`,
  `Papers.arxiv_1906_04539.evalSubsetExpr`,
  `Papers.arxiv_1906_04539.exists_binaryBoolOp_eq_evalSubsetExpr`,
  `Papers.arxiv_1906_04539.exists_notOrExpr_eq_boolFun`,
  `Papers.arxiv_1906_04539.exists_notOrExpr_eq_subsetBoolOp₂`,
  `Papers.arxiv_1906_04539.peirceBoolExpr`, `Papers.arxiv_1906_04539.peirce_subsetBoolOp₂_eq_univ`:
  the 16 binary Boolean operations on subsets, reduction of compound two-variable subset formulas,
  functional completeness of `{!, ||}`, and reduction of Peirce's law on subsets to `Set.univ`.
* `Papers.arxiv_1906_04539.PartBinExpr`, `Papers.arxiv_1906_04539.evalPartBinExpr`,
  `Papers.arxiv_1906_04539.exists_partBinExpr_eq_graphBoolOp₂`: syntax and semantics for compound
  binary partition expressions in `{∨, ∧, ⇒, ⊕}` and functional completeness across all 16 binary
  Boolean operations on partitions over any universe `U : Type*`.
* `Papers.arxiv_1906_04539.peircePartBinExpr`,
  `Papers.arxiv_1906_04539.not_forall_evalPartBinExpr_peirce_eq_discrete_of_three_ne`,
  `Papers.arxiv_1906_04539.not_forall_evalPartBinExpr_peirce_eq_discrete`,
  `Papers.arxiv_1906_04539.not_exists_graphBoolOp₂_eq_peirce_of_three_ne`,
  `Papers.arxiv_1906_04539.not_exists_graphBoolOp₂_eq_peirce`: failure of Peirce's law for
  partitions to reduce to `discrete U` or to any of the 16 `graphBoolOp₂` operations on any
  universe with at least three distinct elements (and concretely on `Fin 3`).

## Source correspondence

* Sections 4–5 (`PortorozPaper.tex`, lines 354–362, `arXiv:1906.04539v1`): equivalence between
  `boolOpGraph₂ (fun p q ↦ !p || q)` and `impGraph` (`boolOpGraph₂_imp_eq_impGraph`), and
  between `graphBoolOp₂ (fun p q ↦ !p || q)` and `blocksImp` (`graphBoolOp₂_imp_eq_blocksImp`).
* Section 7 (`PortorozPaper.tex`, lines 612–620, `arXiv:1906.04539v1`): cardinality `16` of binary
  Boolean truth tables (`card_binaryBoolFun`), binary subset operations (`subsetBoolOp₂`),
  reduction of compound two-variable subset expressions (`exists_binaryBoolOp_eq_evalSubsetExpr`),
  completeness of `{!, ||}` (`exists_notOrExpr_eq_boolFun`, `exists_notOrExpr_eq_subsetBoolOp₂`),
  and Peirce's law on subsets (`peirce_subsetBoolOp₂_eq_univ`).
* Section 7 (`PortorozPaper.tex`, lines 622–626, `arXiv:1906.04539v1`): functional completeness of
  `{∨, ∧, ⇒, ⊕}` for all 16 binary partition operations (`PartBinExpr`, `evalPartBinExpr`,
  `exists_partBinExpr_eq_graphBoolOp₂`).
* Section 7 (`PortorozPaper.tex`, lines 627–635, `arXiv:1906.04539v1`): non-reduction of compound
  binary partition operations via Peirce's law (`peircePartBinExpr`,
  `not_forall_evalPartBinExpr_peirce_eq_discrete`, `not_exists_graphBoolOp₂_eq_peirce`).
-/

@[expose] public section

namespace Papers.arxiv_1906_04539

open Setoid (Partitions)

private theorem graphBoolOp₂_eq_toPartition {U : Type*} (f : Bool → Bool → Bool)
    (P Q : Partitions U) :
    graphBoolOp₂ f P Q = toPartition (boolOpGraph₂ f P Q) :=
  rfl

private theorem mem_indit_graphBoolOp₂_iff {U : Type*} (f : Bool → Bool → Bool)
    (P Q : Partitions U) {u v : U} :
    (u, v) ∈ indit (graphBoolOp₂ f P Q) ↔ (boolOpGraph₂ f P Q).Reachable u v := by
  rw [graphBoolOp₂_eq_toPartition, mem_indit_toPartition_iff]

section ImplicationBridge

variable {U : Type*}

/-- The binary graph construction `boolOpGraph₂` applied to implication `fun p q ↦ !p || q`
coincides with `impGraph`. -/
theorem boolOpGraph₂_imp_eq_impGraph (π σ : Partitions U) :
    boolOpGraph₂ (fun p q ↦ !p || q) π σ = impGraph π σ := by
  ext u v
  rw [boolOpGraph₂_adj_iff, impGraph_adj_iff, Bool.or_eq_false_iff, Bool.not_eq_false',
    truthValue_eq_true_iff, truthValue_eq_false_iff]

/-- The binary graph-theoretic Boolean operation applied to implication reproduces `blocksImp`. -/
theorem graphBoolOp₂_imp_eq_blocksImp (π σ : Partitions U) :
    graphBoolOp₂ (fun p q ↦ !p || q) π σ = blocksImp π σ := by
  rw [graphBoolOp₂_eq_toPartition, boolOpGraph₂_imp_eq_impGraph, graphImp_eq_blocksImp]

end ImplicationBridge

section SubsetBinaryAlgebra

/-- There are `2 ^ 4 = 16` binary Boolean functions `Bool → Bool → Bool`. -/
theorem card_binaryBoolFun : Fintype.card (Bool → Bool → Bool) = 16 := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool]
  rfl

/-- The binary Boolean operation on subsets of `U` induced by `f : Bool → Bool → Bool`: an element
`u : U` belongs to `subsetBoolOp₂ f S T` when `f (u ∈ S) (u ∈ T) = true`. -/
noncomputable def subsetBoolOp₂ {U : Type*} (f : Bool → Bool → Bool) (S T : Set U) : Set U := by
  classical exact {u | f (decide (u ∈ S)) (decide (u ∈ T)) = true}

/-- Definitional unfolding of `Papers.arxiv_1906_04539.subsetBoolOp₂`. -/
theorem subsetBoolOp₂_def {U : Type*} (f : Bool → Bool → Bool) (S T : Set U) :
    subsetBoolOp₂ f S T = by
      classical exact {u | f (decide (u ∈ S)) (decide (u ∈ T)) = true} :=
  rfl

/-- Membership characterization for `Papers.arxiv_1906_04539.subsetBoolOp₂` in terms of the four
truth-table entries of `f`. -/
@[simp]
theorem mem_subsetBoolOp₂_iff {U : Type*} (f : Bool → Bool → Bool) (S T : Set U) {u : U} :
    u ∈ subsetBoolOp₂ f S T ↔
      (u ∈ S ∧ u ∈ T ∧ f true true = true) ∨
      (u ∈ S ∧ u ∉ T ∧ f true false = true) ∨
      (u ∉ S ∧ u ∈ T ∧ f false true = true) ∨
      (u ∉ S ∧ u ∉ T ∧ f false false = true) := by
  classical
  rw [subsetBoolOp₂_def, Set.mem_ofPred_eq]
  by_cases huS : u ∈ S <;> by_cases huT : u ∈ T <;> simp [huS, huT]

/-- Expressions generated solely by negation and disjunction over a variable type `α`. -/
inductive NotOrExpr (α : Type*) : Type _
  | var : α → NotOrExpr α
  | not : NotOrExpr α → NotOrExpr α
  | or : NotOrExpr α → NotOrExpr α → NotOrExpr α
  deriving DecidableEq

/-- Boolean valuation of a `NotOrExpr` expression. -/
def evalNotOrBool {α : Type*} (v : α → Bool) : NotOrExpr α → Bool
  | .var x => v x
  | .not e => !(evalNotOrBool v e)
  | .or e₁ e₂ => evalNotOrBool v e₁ || evalNotOrBool v e₂

@[simp] theorem evalNotOrBool_var {α : Type*} (v : α → Bool) (x : α) :
    evalNotOrBool v (.var x) = v x := rfl

@[simp] theorem evalNotOrBool_not {α : Type*} (v : α → Bool) (e : NotOrExpr α) :
    evalNotOrBool v (.not e) = !(evalNotOrBool v e) := rfl

@[simp] theorem evalNotOrBool_or {α : Type*} (v : α → Bool) (e₁ e₂ : NotOrExpr α) :
    evalNotOrBool v (.or e₁ e₂) = (evalNotOrBool v e₁ || evalNotOrBool v e₂) := rfl

/-- Subset valuation of a `NotOrExpr` expression on `Set U`. -/
def evalNotOrSubset {α U : Type*} (v : α → Set U) : NotOrExpr α → Set U
  | .var x => v x
  | .not e => (evalNotOrSubset v e)ᶜ
  | .or e₁ e₂ => evalNotOrSubset v e₁ ∪ evalNotOrSubset v e₂

@[simp] theorem evalNotOrSubset_var {α U : Type*} (v : α → Set U) (x : α) :
    evalNotOrSubset v (.var x) = v x := rfl

@[simp] theorem evalNotOrSubset_not {α U : Type*} (v : α → Set U) (e : NotOrExpr α) :
    evalNotOrSubset v (.not e) = (evalNotOrSubset v e)ᶜ := rfl

@[simp] theorem evalNotOrSubset_or {α U : Type*} (v : α → Set U) (e₁ e₂ : NotOrExpr α) :
    evalNotOrSubset v (.or e₁ e₂) = evalNotOrSubset v e₁ ∪ evalNotOrSubset v e₂ := rfl

/-- General Boolean expressions with variables, negation, disjunction, conjunction, implication,
and symmetric difference. -/
inductive BoolExpr (α : Type*) : Type _
  | var : α → BoolExpr α
  | not : BoolExpr α → BoolExpr α
  | or : BoolExpr α → BoolExpr α → BoolExpr α
  | and : BoolExpr α → BoolExpr α → BoolExpr α
  | imp : BoolExpr α → BoolExpr α → BoolExpr α
  | xor : BoolExpr α → BoolExpr α → BoolExpr α
  deriving DecidableEq

/-- Boolean valuation of a `BoolExpr` expression. -/
def evalBoolExpr {α : Type*} (v : α → Bool) : BoolExpr α → Bool
  | .var x => v x
  | .not e => !(evalBoolExpr v e)
  | .or e₁ e₂ => evalBoolExpr v e₁ || evalBoolExpr v e₂
  | .and e₁ e₂ => evalBoolExpr v e₁ && evalBoolExpr v e₂
  | .imp e₁ e₂ => !(evalBoolExpr v e₁) || evalBoolExpr v e₂
  | .xor e₁ e₂ => xor (evalBoolExpr v e₁) (evalBoolExpr v e₂)

@[simp] theorem evalBoolExpr_var {α : Type*} (v : α → Bool) (x : α) :
    evalBoolExpr v (.var x) = v x := rfl

@[simp] theorem evalBoolExpr_not {α : Type*} (v : α → Bool) (e : BoolExpr α) :
    evalBoolExpr v (.not e) = !(evalBoolExpr v e) := rfl

@[simp] theorem evalBoolExpr_or {α : Type*} (v : α → Bool) (e₁ e₂ : BoolExpr α) :
    evalBoolExpr v (.or e₁ e₂) = (evalBoolExpr v e₁ || evalBoolExpr v e₂) := rfl

@[simp] theorem evalBoolExpr_and {α : Type*} (v : α → Bool) (e₁ e₂ : BoolExpr α) :
    evalBoolExpr v (.and e₁ e₂) = (evalBoolExpr v e₁ && evalBoolExpr v e₂) := rfl

@[simp] theorem evalBoolExpr_imp {α : Type*} (v : α → Bool) (e₁ e₂ : BoolExpr α) :
    evalBoolExpr v (.imp e₁ e₂) = (!(evalBoolExpr v e₁) || evalBoolExpr v e₂) := rfl

@[simp] theorem evalBoolExpr_xor {α : Type*} (v : α → Bool) (e₁ e₂ : BoolExpr α) :
    evalBoolExpr v (.xor e₁ e₂) = xor (evalBoolExpr v e₁) (evalBoolExpr v e₂) := rfl

/-- Subset valuation of a `BoolExpr` expression in `Set U`. -/
def evalSubsetExpr {α U : Type*} (v : α → Set U) : BoolExpr α → Set U
  | .var x => v x
  | .not e => (evalSubsetExpr v e)ᶜ
  | .or e₁ e₂ => evalSubsetExpr v e₁ ∪ evalSubsetExpr v e₂
  | .and e₁ e₂ => evalSubsetExpr v e₁ ∩ evalSubsetExpr v e₂
  | .imp e₁ e₂ => (evalSubsetExpr v e₁)ᶜ ∪ evalSubsetExpr v e₂
  | .xor e₁ e₂ => _root_.symmDiff (evalSubsetExpr v e₁) (evalSubsetExpr v e₂)

@[simp] theorem evalSubsetExpr_var {α U : Type*} (v : α → Set U) (x : α) :
    evalSubsetExpr v (.var x) = v x := rfl

@[simp] theorem evalSubsetExpr_not {α U : Type*} (v : α → Set U) (e : BoolExpr α) :
    evalSubsetExpr v (.not e) = (evalSubsetExpr v e)ᶜ := rfl

@[simp] theorem evalSubsetExpr_or {α U : Type*} (v : α → Set U) (e₁ e₂ : BoolExpr α) :
    evalSubsetExpr v (.or e₁ e₂) = evalSubsetExpr v e₁ ∪ evalSubsetExpr v e₂ := rfl

@[simp] theorem evalSubsetExpr_and {α U : Type*} (v : α → Set U) (e₁ e₂ : BoolExpr α) :
    evalSubsetExpr v (.and e₁ e₂) = evalSubsetExpr v e₁ ∩ evalSubsetExpr v e₂ := rfl

@[simp] theorem evalSubsetExpr_imp {α U : Type*} (v : α → Set U) (e₁ e₂ : BoolExpr α) :
    evalSubsetExpr v (.imp e₁ e₂) = (evalSubsetExpr v e₁)ᶜ ∪ evalSubsetExpr v e₂ := rfl

@[simp] theorem evalSubsetExpr_xor {α U : Type*} (v : α → Set U) (e₁ e₂ : BoolExpr α) :
    evalSubsetExpr v (.xor e₁ e₂) =
      _root_.symmDiff (evalSubsetExpr v e₁) (evalSubsetExpr v e₂) := rfl

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ x : Fin 2, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨n + 2, h⟩ => absurd h (by omega)

private theorem mem_evalSubsetExpr_iff {U : Type*} (S T : Set U) (u : U)
    [Decidable (u ∈ S)] [Decidable (u ∈ T)] :
    ∀ e : BoolExpr (Fin 2),
      u ∈ evalSubsetExpr ![S, T] e ↔
        evalBoolExpr ![decide (u ∈ S), decide (u ∈ T)] e = true
  | .var i => by revert i; refine fin2_cases ?_ ?_ <;> simp
  | .not e => by simp [mem_evalSubsetExpr_iff S T u e]
  | .or e₁ e₂ => by simp [mem_evalSubsetExpr_iff S T u e₁, mem_evalSubsetExpr_iff S T u e₂]
  | .and e₁ e₂ => by simp [mem_evalSubsetExpr_iff S T u e₁, mem_evalSubsetExpr_iff S T u e₂]
  | .imp e₁ e₂ => by
    simp [mem_evalSubsetExpr_iff S T u e₁, mem_evalSubsetExpr_iff S T u e₂,
      or_iff_not_imp_left, Bool.not_eq_true]
  | .xor e₁ e₂ => by
    rw [evalSubsetExpr_xor, Set.mem_symmDiff, evalBoolExpr_xor,
      mem_evalSubsetExpr_iff S T u e₁, mem_evalSubsetExpr_iff S T u e₂]
    cases evalBoolExpr ![decide (u ∈ S), decide (u ∈ T)] e₁ <;>
      cases evalBoolExpr ![decide (u ∈ S), decide (u ∈ T)] e₂ <;> decide

/-- Every two-variable compound Boolean expression evaluated on subsets `S, T : Set U` equals
`subsetBoolOp₂ f S T` for the binary truth-table function `f p q := evalBoolExpr ![p, q] e`. -/
theorem evalSubsetExpr_two_eq_subsetBoolOp₂ {U : Type*} (e : BoolExpr (Fin 2)) (S T : Set U) :
    evalSubsetExpr ![S, T] e = subsetBoolOp₂ (fun p q ↦ evalBoolExpr ![p, q] e) S T := by
  classical
  ext u
  rw [mem_evalSubsetExpr_iff S T u e, mem_subsetBoolOp₂_iff]
  by_cases huS : u ∈ S <;> by_cases huT : u ∈ T <;> simp [huS, huT]

/-- Every compound two-variable Boolean expression on subsets reduces to `subsetBoolOp₂ f S T` for
one of the 16 binary Boolean functions `f : Bool → Bool → Bool`. -/
theorem exists_binaryBoolOp_eq_evalSubsetExpr (e : BoolExpr (Fin 2)) :
    ∃ f : Bool → Bool → Bool, ∀ {U : Type*} (S T : Set U),
      evalSubsetExpr ![S, T] e = subsetBoolOp₂ f S T :=
  ⟨fun p q ↦ evalBoolExpr ![p, q] e, fun S T ↦ evalSubsetExpr_two_eq_subsetBoolOp₂ e S T⟩

private def notOrAnd {α : Type*} (a b : NotOrExpr α) : NotOrExpr α :=
  .not (.or (.not a) (.not b))

private def notOrFalse : NotOrExpr (Fin 2) :=
  .not (.or (.var 0) (.not (.var 0)))

private def notOrTerm (c : Bool) (m e : NotOrExpr (Fin 2)) : NotOrExpr (Fin 2) :=
  if c then .or m e else e

private def notOrDnf (f : Bool → Bool → Bool) : NotOrExpr (Fin 2) :=
  notOrTerm (f true true) (notOrAnd (.var 0) (.var 1))
    (notOrTerm (f true false) (notOrAnd (.var 0) (.not (.var 1)))
      (notOrTerm (f false true) (notOrAnd (.not (.var 0)) (.var 1))
        (notOrTerm (f false false) (notOrAnd (.not (.var 0)) (.not (.var 1))) notOrFalse)))

private theorem evalNotOrBool_notOrAnd (v : Fin 2 → Bool) (a b : NotOrExpr (Fin 2)) :
    evalNotOrBool v (notOrAnd a b) = (evalNotOrBool v a && evalNotOrBool v b) := by
  simp [notOrAnd, Bool.not_or]

private theorem evalNotOrBool_notOrTerm (v : Fin 2 → Bool) (c : Bool) (m e : NotOrExpr (Fin 2)) :
    evalNotOrBool v (notOrTerm c m e) = ((c && evalNotOrBool v m) || evalNotOrBool v e) := by
  cases c <;> simp [notOrTerm]

/-- Every binary Boolean function `f : Bool → Bool → Bool` is represented by an expression using
only `not` and `or`. -/
theorem exists_notOrExpr_eq_boolFun (f : Bool → Bool → Bool) :
    ∃ e : NotOrExpr (Fin 2), ∀ p q : Bool, evalNotOrBool ![p, q] e = f p q := by
  refine ⟨notOrDnf f, fun p q ↦ ?_⟩
  simp only [notOrDnf, evalNotOrBool_notOrTerm, evalNotOrBool_notOrAnd, evalNotOrBool_not,
    evalNotOrBool_var, notOrFalse, evalNotOrBool_or, Matrix.cons_val_zero, Matrix.cons_val_one]
  cases p <;> cases q <;> simp

private theorem mem_evalNotOrSubset_iff {U : Type*} (S T : Set U) (u : U)
    [Decidable (u ∈ S)] [Decidable (u ∈ T)] :
    ∀ e : NotOrExpr (Fin 2),
      u ∈ evalNotOrSubset ![S, T] e ↔
        evalNotOrBool ![decide (u ∈ S), decide (u ∈ T)] e = true
  | .var i => by revert i; refine fin2_cases ?_ ?_ <;> simp
  | .not e => by simp [mem_evalNotOrSubset_iff S T u e]
  | .or e₁ e₂ => by simp [mem_evalNotOrSubset_iff S T u e₁, mem_evalNotOrSubset_iff S T u e₂]

/-- Every binary Boolean operation `subsetBoolOp₂ f` on subsets is represented using only
complement (`not`) and union (`or`). -/
theorem exists_notOrExpr_eq_subsetBoolOp₂ (f : Bool → Bool → Bool) :
    ∃ e : NotOrExpr (Fin 2), ∀ {U : Type*} (S T : Set U),
      evalNotOrSubset ![S, T] e = subsetBoolOp₂ f S T := by
  obtain ⟨e, he⟩ := exists_notOrExpr_eq_boolFun f
  refine ⟨e, fun S T ↦ ?_⟩
  classical
  ext u
  rw [mem_evalNotOrSubset_iff S T u e, he, mem_subsetBoolOp₂_iff]
  by_cases huS : u ∈ S <;> by_cases huT : u ∈ T <;> simp [huS, huT]

/-- Peirce's law `((T ⇒ S) ⇒ T) ⇒ T` on two subset variables `S` (`var 0`) and `T` (`var 1`). -/
def peirceBoolExpr : BoolExpr (Fin 2) :=
  .imp (.imp (.imp (.var 1) (.var 0)) (.var 1)) (.var 1)

/-- The constant-`true` binary subset operation evaluates to `Set.univ`. -/
@[simp]
theorem subsetBoolOp₂_true_eq_univ {U : Type*} (S T : Set U) :
    subsetBoolOp₂ (fun _ _ ↦ true) S T = Set.univ := by
  ext u
  simp only [mem_subsetBoolOp₂_iff, Set.mem_univ, iff_true]
  tauto

/-- Peirce's law `((T ⇒ S) ⇒ T) ⇒ T` on subsets evaluates to `subsetBoolOp₂ (fun _ _ ↦ true) S T`
and hence to `Set.univ`. -/
theorem peirce_subsetBoolOp₂_eq_univ {U : Type*} (S T : Set U) :
    evalSubsetExpr ![S, T] peirceBoolExpr = subsetBoolOp₂ (fun _ _ ↦ true) S T ∧
      subsetBoolOp₂ (fun _ _ ↦ true) S T = Set.univ := by
  refine ⟨?_, subsetBoolOp₂_true_eq_univ S T⟩
  rw [evalSubsetExpr_two_eq_subsetBoolOp₂]
  have hfun : (fun p q ↦ evalBoolExpr ![p, q] peirceBoolExpr) = fun _ _ ↦ true := by
    funext p q; cases p <;> cases q <;> rfl
  rw [hfun]

end SubsetBinaryAlgebra

section PartitionBinaryAlgebra

/-- Compound binary partition expressions generated by `varP`, `varQ`, join (`sup`), meet (`inf`),
implication (`imp`), and symmetric difference (`xor`). -/
inductive PartBinExpr : Type
  | varP : PartBinExpr
  | varQ : PartBinExpr
  | sup : PartBinExpr → PartBinExpr → PartBinExpr
  | inf : PartBinExpr → PartBinExpr → PartBinExpr
  | imp : PartBinExpr → PartBinExpr → PartBinExpr
  | xor : PartBinExpr → PartBinExpr → PartBinExpr
  deriving DecidableEq

/-- Evaluation of a `PartBinExpr` on two partitions `P, Q : Partitions U`. -/
noncomputable def evalPartBinExpr {U : Type*} (P Q : Partitions U) : PartBinExpr → Partitions U
  | .varP => P
  | .varQ => Q
  | .sup e₁ e₂ => blocksJoin (evalPartBinExpr P Q e₁) (evalPartBinExpr P Q e₂)
  | .inf e₁ e₂ => blocksMeet (evalPartBinExpr P Q e₁) (evalPartBinExpr P Q e₂)
  | .imp e₁ e₂ => blocksImp (evalPartBinExpr P Q e₁) (evalPartBinExpr P Q e₂)
  | .xor e₁ e₂ => symmDiff (evalPartBinExpr P Q e₁) (evalPartBinExpr P Q e₂)

@[simp] theorem evalPartBinExpr_varP {U : Type*} (P Q : Partitions U) :
    evalPartBinExpr P Q .varP = P := rfl

@[simp] theorem evalPartBinExpr_varQ {U : Type*} (P Q : Partitions U) :
    evalPartBinExpr P Q .varQ = Q := rfl

@[simp] theorem evalPartBinExpr_sup {U : Type*} (P Q : Partitions U) (e₁ e₂ : PartBinExpr) :
    evalPartBinExpr P Q (.sup e₁ e₂) =
      blocksJoin (evalPartBinExpr P Q e₁) (evalPartBinExpr P Q e₂) := rfl

@[simp] theorem evalPartBinExpr_inf {U : Type*} (P Q : Partitions U) (e₁ e₂ : PartBinExpr) :
    evalPartBinExpr P Q (.inf e₁ e₂) =
      blocksMeet (evalPartBinExpr P Q e₁) (evalPartBinExpr P Q e₂) := rfl

@[simp] theorem evalPartBinExpr_imp {U : Type*} (P Q : Partitions U) (e₁ e₂ : PartBinExpr) :
    evalPartBinExpr P Q (.imp e₁ e₂) =
      blocksImp (evalPartBinExpr P Q e₁) (evalPartBinExpr P Q e₂) := rfl

@[simp] theorem evalPartBinExpr_xor {U : Type*} (P Q : Partitions U) (e₁ e₂ : PartBinExpr) :
    evalPartBinExpr P Q (.xor e₁ e₂) =
      symmDiff (evalPartBinExpr P Q e₁) (evalPartBinExpr P Q e₂) := rfl

private theorem truthValue_blocksJoin {U : Type*} (P Q : Partitions U) (u v : U) :
    truthValue (blocksJoin P Q) u v = (truthValue P u v || truthValue Q u v) := by
  apply Bool.eq_iff_iff.mpr
  rw [truthValue_eq_true_iff, mem_dit_blocksJoin_iff, Bool.or_eq_true,
    truthValue_eq_true_iff, truthValue_eq_true_iff]

private theorem blocksImp_indiscrete_of_ne {U : Type*} [Nonempty U] {τ : Partitions U}
    (hne : τ ≠ indiscrete U) : blocksImp τ (indiscrete U) = indiscrete U := by
  rw [← indit_inj]
  ext ⟨u, v⟩
  rw [mem_indit_blocksImp_iff]
  simp only [mem_indit_indiscrete, iff_true]
  obtain rfl | huv := eq_or_ne u v
  · exact Or.inl rfl
  · refine Or.inr ⟨Set.univ, (toSet_indiscrete (U := U)).symm ▸ rfl, trivial, trivial, ?_⟩
    rintro ⟨C, hC, hsub⟩
    apply hne
    rw [← refines_indiscrete_iff]
    intro A hA
    rw [toSet_indiscrete] at hA
    subst hA
    exact ⟨C, hC, hsub⟩

private theorem rstClosure_dit_eq_univ_of_ne_indiscrete {U : Type*} {π : Partitions U}
    (hne : π ≠ indiscrete U) : rstClosure (dit π) = Set.univ := by
  have hex : ∃ a b : U, (a, b) ∈ dit π := by
    by_contra hno
    push Not at hno
    apply hne
    rw [← indit_inj]
    ext ⟨u, v⟩
    simp only [mem_indit_indiscrete, iff_true]
    have hdit : (u, v) ∉ (dit π) := hno u v
    rwa [mem_dit_iff, not_not] at hdit
  obtain ⟨a, b, hab⟩ := hex
  ext ⟨u, v⟩
  rw [rstClosure_eq_eqvGen]
  simp only [Set.mem_univ, iff_true]
  have hto_a : ∀ x : U, Relation.EqvGen (fun y z ↦ (y, z) ∈ dit π) x a := by
    intro x
    by_cases hxa : (x, a) ∈ dit π
    · exact Relation.EqvGen.rel x a hxa
    · rw [mem_dit_iff, not_not] at hxa
      have hxb : (x, b) ∈ dit π := fun hxb ↦ hab (mem_indit_trans (mem_indit_symm hxa) hxb)
      exact Relation.EqvGen.trans x b a (Relation.EqvGen.rel x b hxb)
        (Relation.EqvGen.symm a b (Relation.EqvGen.rel a b hab))
  exact Relation.EqvGen.trans u a v (hto_a u) (Relation.EqvGen.symm v a (hto_a v))

private theorem eq_indiscrete_of_dit_subset_indit {U : Type*} {π τ : Partitions U}
    (hne : π ≠ indiscrete U) (hsub : dit π ⊆ indit τ) : τ = indiscrete U := by
  rw [← indit_inj]
  ext ⟨u, v⟩
  simp only [mem_indit_indiscrete, iff_true]
  have hmem : (u, v) ∈ rstClosure (dit π) :=
    rstClosure_dit_eq_univ_of_ne_indiscrete hne ▸ Set.mem_univ (u, v)
  have hcl : (u, v) ∈ rstClosure (indit τ) := by
    rw [← rstClosureOp_apply] at hmem ⊢
    exact (rstClosureOp U).monotone hsub hmem
  rwa [rstClosure_indit_eq] at hcl

private theorem truthValue_eq_of_mem_indit {U : Type*} (R : Partitions U) {x y z : U}
    (hxy : (x, y) ∈ indit R) : truthValue R x z = truthValue R y z := by
  apply Bool.eq_iff_iff.mpr
  simp only [truthValue_eq_true_iff, mem_dit_iff, not_iff_not]
  exact ⟨fun hxz ↦ mem_indit_trans (mem_indit_symm hxy) hxz,
    fun hyz ↦ mem_indit_trans hxy hyz⟩

private theorem boolOpGraph₂_adj_of_inter_indit {U : Type*} {f : Bool → Bool → Bool}
    (hff : f false false = true) {P Q : Partitions U} {x y z : U}
    (hxy : (x, y) ∈ indit P ∩ indit Q) (hyz : (boolOpGraph₂ f P Q).Adj y z) :
    (boolOpGraph₂ f P Q).Adj x z := by
  rw [boolOpGraph₂_adj_iff] at hyz ⊢
  have hP : truthValue P x z = truthValue P y z := truthValue_eq_of_mem_indit P hxy.1
  have hQ : truthValue Q x z = truthValue Q y z := truthValue_eq_of_mem_indit Q hxy.2
  refine ⟨?_, ?_⟩
  · rintro rfl
    rw [← hP, ← hQ, truthValue_self, truthValue_self, hff] at hyz
    exact Bool.false_ne_true hyz.2.symm
  · rw [hP, hQ]; exact hyz.2

private theorem inter_indit_or_reachable_boolOpGraph₂ {U : Type*} {f : Bool → Bool → Bool}
    (hff : f false false = true) {P Q : Partitions U} {H : SimpleGraph U}
    (hH : ∀ {x y : U}, H.Adj x y → (x, y) ∈ indit P ∩ indit Q ∨ (boolOpGraph₂ f P Q).Adj x y)
    {u v : U} (w : H.Walk u v) :
    (u, v) ∈ indit P ∩ indit Q ∨ (boolOpGraph₂ f P Q).Reachable u v := by
  induction w with
  | nil => exact Or.inl ⟨refl_mem_indit P _, refl_mem_indit Q _⟩
  | @cons x y v hadj _ ih =>
    rcases hH hadj with hxy | hadj_G
    · rcases ih with hyv | ⟨⟨wG⟩⟩
      · exact Or.inl ⟨mem_indit_trans hxy.1 hyv.1, mem_indit_trans hxy.2 hyv.2⟩
      · cases wG with
        | nil => exact Or.inl hxy
        | @cons _ z _ hadj₁ wG' =>
          exact Or.inr ((boolOpGraph₂_adj_of_inter_indit hff hxy hadj₁).reachable.trans
            wG'.reachable)
    · rcases ih with hyv | hreach
      · have hyv_symm : (v, y) ∈ indit P ∩ indit Q :=
          ⟨mem_indit_symm hyv.1, mem_indit_symm hyv.2⟩
        exact Or.inr (boolOpGraph₂_adj_of_inter_indit hff hyv_symm hadj_G.symm).symm.reachable
      · exact Or.inr (hadj_G.reachable.trans hreach)

private theorem graphBoolOp₂_false_eq {U : Type*} (P Q : Partitions U) :
    graphBoolOp₂ (fun _ _ ↦ false) P Q = symmDiff P P := by
  rw [symmDiff_self_eq_indiscrete, ← indit_inj]
  ext ⟨u, v⟩
  rw [mem_indit_graphBoolOp₂_iff]
  simp only [mem_indit_indiscrete, iff_true]
  obtain rfl | huv := eq_or_ne u v
  · exact SimpleGraph.Reachable.refl u
  · exact SimpleGraph.Adj.reachable ((boolOpGraph₂_adj_iff _ P Q).mpr ⟨huv, rfl⟩)

private theorem graphBoolOp₂_andNot_eq {U : Type*} (P Q : Partitions U) :
    graphBoolOp₂ (fun p q ↦ p && !q) P Q = blocksMeet P (symmDiff P Q) := by
  rw [← indit_inj]
  ext ⟨u, v⟩
  rw [mem_indit_graphBoolOp₂_iff, mem_indit_blocksMeet_iff]
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Relation.EqvGen.refl _
    | @cons x y z hadj _ ih =>
      refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel x y ?_) ih
      rw [boolOpGraph₂_adj_iff] at hadj
      cases hP : truthValue P x y <;> cases hQ : truthValue Q x y
      · exact Or.inl ((truthValue_eq_false_iff P).mp hP)
      · exact Or.inl ((truthValue_eq_false_iff P).mp hP)
      · simp [hP, hQ] at hadj
      · refine Or.inr ?_
        rw [symmDiff_def, mem_indit_graphBoolOp₂_iff]
        exact SimpleGraph.Adj.reachable
          ((boolOpGraph₂_adj_iff xor P Q).mpr ⟨hadj.1, by simp [hP, hQ]⟩)
  · intro h
    induction h with
    | rel a b hab =>
      rcases hab with hP | hSD
      · obtain rfl | hne := eq_or_ne a b
        · exact SimpleGraph.Reachable.refl a
        · refine SimpleGraph.Adj.reachable ((boolOpGraph₂_adj_iff _ P Q).mpr ⟨hne, ?_⟩)
          rw [(truthValue_eq_false_iff P).mpr hP]; rfl
      · rw [symmDiff_def, mem_indit_graphBoolOp₂_iff] at hSD
        refine hSD.mono fun {x y} hadj ↦ ?_
        rw [boolOpGraph₂_adj_iff] at hadj ⊢
        refine ⟨hadj.1, ?_⟩
        cases hPx : truthValue P x y <;> cases hQx : truthValue Q x y <;> simp_all
    | refl a => exact SimpleGraph.Reachable.refl a
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem graphBoolOp₂_fst_eq {U : Type*} (P Q : Partitions U) :
    graphBoolOp₂ (fun p _ ↦ p) P Q = P := by
  rw [← indit_inj]
  ext ⟨u, v⟩
  rw [mem_indit_graphBoolOp₂_iff]
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact refl_mem_indit P _
    | cons hadj _ ih =>
      rw [boolOpGraph₂_adj_iff, truthValue_eq_false_iff] at hadj
      exact mem_indit_trans hadj.2 ih
  · intro h
    obtain rfl | huv := eq_or_ne u v
    · exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable
        ((boolOpGraph₂_adj_iff _ P Q).mpr ⟨huv, (truthValue_eq_false_iff P).mpr h⟩)

private theorem graphBoolOp₂_snd_eq {U : Type*} (P Q : Partitions U) :
    graphBoolOp₂ (fun _ q ↦ q) P Q = Q :=
  graphBoolOp₂_fst_eq Q P

private theorem graphBoolOp₂_notAnd_eq {U : Type*} (P Q : Partitions U) :
    graphBoolOp₂ (fun p q ↦ !p && q) P Q = symmDiff P (blocksJoin P Q) := by
  rw [symmDiff_def, graphBoolOp₂_eq_toPartition, graphBoolOp₂_eq_toPartition]
  congr 1; ext u v
  rw [boolOpGraph₂_adj_iff, boolOpGraph₂_adj_iff, truthValue_blocksJoin]
  cases truthValue P u v <;> cases truthValue Q u v <;> simp

private theorem nor_dit_subset_indit {U : Type*} (P Q : Partitions U) :
    dit P ⊆ indit (graphBoolOp₂ (fun p q ↦ !(p || q)) P Q) := by
  rintro ⟨x, y⟩ hxy
  rw [mem_indit_graphBoolOp₂_iff]
  have hne : x ≠ y := fun h ↦ not_refl_mem_dit P x (h ▸ hxy)
  refine SimpleGraph.Adj.reachable ((boolOpGraph₂_adj_iff _ P Q).mpr ⟨hne, ?_⟩)
  rw [(truthValue_eq_true_iff P).mpr hxy, Bool.true_or, Bool.not_true]

private theorem graphBoolOp₂_nor_eq {U : Type*} (P Q : Partitions U) :
    graphBoolOp₂ (fun p q ↦ !(p || q)) P Q = symmDiff P (blocksImp Q P) := by
  by_cases hP : P = indiscrete U
  · subst hP
    by_cases hQ : Q = indiscrete U
    · subst hQ
      rw [blocksImp_self, symmDiff_comm, symmDiff_indiscrete, ← indit_inj]
      ext ⟨u, v⟩
      rw [mem_indit_graphBoolOp₂_iff, mem_indit_discrete_iff]
      constructor
      · rintro ⟨w⟩
        induction w with
        | nil => rfl
        | cons hadj _ _ =>
          rw [boolOpGraph₂_adj_iff,
            (truthValue_eq_false_iff _).mpr (mem_indit_indiscrete _ _)] at hadj
          exact absurd hadj.2 (by decide)
      · rintro rfl; exact SimpleGraph.Reachable.refl u
    · have hne : Nonempty U := by
        by_contra hEmp; rw [not_nonempty_iff] at hEmp
        apply hQ; rw [← indit_inj]; ext ⟨u, _⟩; exact IsEmpty.elim ‹IsEmpty U› u
      rw [blocksImp_indiscrete_of_ne hQ, symmDiff_self_eq_indiscrete]
      refine eq_indiscrete_of_dit_subset_indit hQ fun ⟨x, y⟩ hxy ↦ ?_
      rw [mem_indit_graphBoolOp₂_iff]
      have hne_xy : x ≠ y := fun h ↦ not_refl_mem_dit Q x (h ▸ hxy)
      refine SimpleGraph.Adj.reachable ((boolOpGraph₂_adj_iff _ (indiscrete U) Q).mpr ⟨hne_xy, ?_⟩)
      rw [(truthValue_eq_true_iff Q).mpr hxy, Bool.or_true, Bool.not_true]
  · have hL : graphBoolOp₂ (fun p q ↦ !(p || q)) P Q = indiscrete U :=
      eq_indiscrete_of_dit_subset_indit hP (nor_dit_subset_indit P Q)
    have hR : symmDiff P (blocksImp Q P) = indiscrete U := by
      refine eq_indiscrete_of_dit_subset_indit hP fun ⟨x, y⟩ hxy ↦ ?_
      rw [indit_symmDiff_eq_rstClosure, rstClosure_eq_eqvGen]
      exact Relation.EqvGen.rel x y
        (Or.inl ⟨hxy, refines_iff_dit_subset.mp (refines_blocksImp_right Q P) hxy⟩)
    rw [hL, hR]

private theorem graphBoolOp₂_xnor_eq {U : Type*} (P Q : Partitions U) :
    graphBoolOp₂ (fun p q ↦ !(xor p q)) P Q = blocksImp (blocksJoin P Q) (blocksMeet P Q) := by
  rw [← graphImp_eq_blocksImp, ← indit_inj]
  ext ⟨u, v⟩
  rw [mem_indit_graphBoolOp₂_iff, mem_indit_toPartition_iff]
  constructor
  · intro h
    refine h.mono fun {x y} hadj ↦ ?_
    rw [boolOpGraph₂_adj_iff] at hadj
    rw [impGraph_adj_iff, mem_dit_blocksJoin_iff, mem_indit_blocksMeet_iff]
    refine ⟨hadj.1, ?_, Relation.EqvGen.rel x y ?_⟩
    · cases hP : truthValue P x y <;> cases hQ : truthValue Q x y
      · simp [hP, hQ] at hadj
      · exact Or.inr ((truthValue_eq_true_iff Q).mp hQ)
      · exact Or.inl ((truthValue_eq_true_iff P).mp hP)
      · simp [hP, hQ] at hadj
    · cases hP : truthValue P x y <;> cases hQ : truthValue Q x y
      · simp [hP, hQ] at hadj
      · exact Or.inl ((truthValue_eq_false_iff P).mp hP)
      · exact Or.inr ((truthValue_eq_false_iff Q).mp hQ)
      · simp [hP, hQ] at hadj
  · rintro ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hadj _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      rw [impGraph_adj_iff, mem_dit_blocksJoin_iff, mem_indit_blocksMeet_iff] at hadj
      have hmeet : (meetGraph P Q).Reachable x y := by
        rw [← mem_indit_toPartition_iff, graphMeet_eq_blocksMeet, mem_indit_blocksMeet_iff]
        exact hadj.2.2
      obtain ⟨wm⟩ := hmeet
      have hres := inter_indit_or_reachable_boolOpGraph₂ (f := fun p q ↦ !(xor p q)) rfl
        (P := P) (Q := Q) (H := meetGraph P Q) (fun {a b} hab ↦ by
          rw [meetGraph_adj_iff] at hab; rw [boolOpGraph₂_adj_iff]
          by_cases hinter : (a, b) ∈ indit P ∩ indit Q
          · exact Or.inl hinter
          · refine Or.inr ⟨hab.1, ?_⟩
            rcases hab.2 with hPa | hQa
            · have hQb : (a, b) ∈ dit Q := fun hQab ↦ hinter ⟨hPa, hQab⟩
              rw [(truthValue_eq_false_iff P).mpr hPa, (truthValue_eq_true_iff Q).mpr hQb]; rfl
            · have hPb : (a, b) ∈ dit P := fun hPab ↦ hinter ⟨hPab, hQa⟩
              rw [(truthValue_eq_true_iff P).mpr hPb, (truthValue_eq_false_iff Q).mpr hQa]; rfl) wm
      rcases hres with hinter | hreach
      · exfalso
        rcases hadj.2.1 with hPdit | hQdit
        · exact hPdit hinter.1
        · exact hQdit hinter.2
      · exact hreach

private theorem graphBoolOp₂_notFst_eq {U : Type*} (P Q : Partitions U) :
    graphBoolOp₂ (fun p _ ↦ !p) P Q = symmDiff P (blocksImp P P) := by
  rw [blocksImp_self, symmDiff_def, graphBoolOp₂_eq_toPartition, graphBoolOp₂_eq_toPartition]
  congr 1; ext u v
  rw [symmDiff_discrete_adj_iff, boolOpGraph₂_adj_iff, ← truthValue_eq_true_iff]
  constructor
  · rintro ⟨_, hp⟩; simpa using hp
  · intro hp
    refine ⟨fun h ↦ ?_, by simp [hp]⟩
    subst h; rw [truthValue_self] at hp; exact Bool.false_ne_true hp

private theorem graphBoolOp₂_notSnd_eq {U : Type*} (P Q : Partitions U) :
    graphBoolOp₂ (fun _ q ↦ !q) P Q = symmDiff Q (blocksImp P P) := by
  rw [blocksImp_self, ← blocksImp_self Q]
  exact graphBoolOp₂_notFst_eq Q P

private theorem graphBoolOp₂_impRev_eq {U : Type*} (P Q : Partitions U) :
    graphBoolOp₂ (fun p q ↦ !q || p) P Q = blocksImp Q P :=
  graphBoolOp₂_imp_eq_blocksImp Q P

private theorem graphBoolOp₂_nand_eq {U : Type*} (P Q : Partitions U) :
    graphBoolOp₂ (fun p q ↦ !(p && q)) P Q = blocksImp P (symmDiff P Q) := by
  rw [← graphImp_eq_blocksImp, ← indit_inj]
  ext ⟨u, v⟩
  rw [mem_indit_graphBoolOp₂_iff, mem_indit_toPartition_iff]
  constructor
  · intro h
    refine h.mono fun {x y} hadj ↦ ?_
    rw [boolOpGraph₂_adj_iff, Bool.not_and, Bool.or_eq_false_iff, Bool.not_eq_false',
      Bool.not_eq_false', truthValue_eq_true_iff, truthValue_eq_true_iff] at hadj
    rw [impGraph_adj_iff, symmDiff_def, mem_indit_graphBoolOp₂_iff]
    refine ⟨hadj.1, hadj.2.1, SimpleGraph.Adj.reachable ((boolOpGraph₂_adj_iff xor P Q).mpr ?_)⟩
    refine ⟨hadj.1, ?_⟩
    rw [(truthValue_eq_true_iff P).mpr hadj.2.1, (truthValue_eq_true_iff Q).mpr hadj.2.2]; rfl
  · rintro ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hadj _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      rw [impGraph_adj_iff, symmDiff_def, mem_indit_graphBoolOp₂_iff] at hadj
      obtain ⟨wx⟩ := hadj.2.2
      have hres := inter_indit_or_reachable_boolOpGraph₂ (f := fun p q ↦ !(p && q)) rfl
        (P := P) (Q := Q) (H := boolOpGraph₂ xor P Q) (fun {a b} hab ↦ by
          rw [boolOpGraph₂_adj_iff] at hab ⊢
          cases hPa : truthValue P a b <;> cases hQa : truthValue Q a b
          · exact Or.inl ⟨(truthValue_eq_false_iff P).mp hPa, (truthValue_eq_false_iff Q).mp hQa⟩
          · simp [hPa, hQa] at hab
          · simp [hPa, hQa] at hab
          · exact Or.inr ⟨hab.1, rfl⟩) wx
      rcases hres with hinter | hreach
      · exact absurd hinter.1 hadj.2.1
      · exact hreach

private theorem graphBoolOp₂_true_eq {U : Type*} (P Q : Partitions U) :
    graphBoolOp₂ (fun _ _ ↦ true) P Q = blocksImp P P := by
  rw [blocksImp_self, ← indit_inj]
  ext ⟨u, v⟩
  rw [mem_indit_graphBoolOp₂_iff, mem_indit_discrete_iff]
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons hadj _ _ =>
      rw [boolOpGraph₂_adj_iff] at hadj
      exact absurd hadj.2 (by decide)
  · rintro rfl; exact SimpleGraph.Reachable.refl u

private lemma boolFun₂_eq_of_values {f g : Bool → Bool → Bool}
    (h00 : f false false = g false false) (h01 : f false true = g false true)
    (h10 : f true false = g true false) (h11 : f true true = g true true) : f = g := by
  funext p q; cases p <;> cases q <;> assumption

/-- Functional completeness of `{∨, ∧, ⇒, ⊕}` for binary partition operations: every binary
Boolean operation `graphBoolOp₂ f P Q` (`f : Bool → Bool → Bool`) is given uniformly over all
universes `U : Type*` by a fixed `PartBinExpr`. -/
theorem exists_partBinExpr_eq_graphBoolOp₂ (f : Bool → Bool → Bool) :
    ∃ e : PartBinExpr, ∀ {U : Type*} (P Q : Partitions U),
      graphBoolOp₂ f P Q = evalPartBinExpr P Q e := by
  cases h00 : f false false <;> cases h01 : f false true <;>
    cases h10 : f true false <;> cases h11 : f true true
  · refine ⟨.xor .varP .varP, fun P Q ↦ ?_⟩
    rw [boolFun₂_eq_of_values (g := fun _ _ ↦ false) h00 h01 h10 h11]
    exact graphBoolOp₂_false_eq P Q
  · refine ⟨.inf .varP .varQ, fun P Q ↦ ?_⟩
    rw [boolFun₂_eq_of_values (g := and) h00 h01 h10 h11]; exact graphBoolOp₂_and_eq_blocksMeet P Q
  · refine ⟨.inf .varP (.xor .varP .varQ), fun P Q ↦ ?_⟩
    rw [boolFun₂_eq_of_values (g := fun p q ↦ p && !q) h00 h01 h10 h11]
    exact graphBoolOp₂_andNot_eq P Q
  · refine ⟨.varP, fun P Q ↦ ?_⟩
    rw [boolFun₂_eq_of_values (g := fun p _ ↦ p) h00 h01 h10 h11]; exact graphBoolOp₂_fst_eq P Q
  · refine ⟨.xor .varP (.sup .varP .varQ), fun P Q ↦ ?_⟩
    rw [boolFun₂_eq_of_values (g := fun p q ↦ !p && q) h00 h01 h10 h11]
    exact graphBoolOp₂_notAnd_eq P Q
  · refine ⟨.varQ, fun P Q ↦ ?_⟩
    rw [boolFun₂_eq_of_values (g := fun _ q ↦ q) h00 h01 h10 h11]; exact graphBoolOp₂_snd_eq P Q
  · refine ⟨.xor .varP .varQ, fun P Q ↦ ?_⟩
    rw [boolFun₂_eq_of_values (g := xor) h00 h01 h10 h11]; rfl
  · refine ⟨.sup .varP .varQ, fun P Q ↦ ?_⟩
    rw [boolFun₂_eq_of_values (g := or) h00 h01 h10 h11]; exact graphBoolOp₂_or_eq_blocksJoin P Q
  · refine ⟨.xor .varP (.imp .varQ .varP), fun P Q ↦ ?_⟩
    rw [boolFun₂_eq_of_values (g := fun p q ↦ !(p || q)) h00 h01 h10 h11]
    exact graphBoolOp₂_nor_eq P Q
  · refine ⟨.imp (.sup .varP .varQ) (.inf .varP .varQ), fun P Q ↦ ?_⟩
    rw [boolFun₂_eq_of_values (g := fun p q ↦ !(xor p q)) h00 h01 h10 h11]
    exact graphBoolOp₂_xnor_eq P Q
  · refine ⟨.xor .varQ (.imp .varP .varP), fun P Q ↦ ?_⟩
    rw [boolFun₂_eq_of_values (g := fun _ q ↦ !q) h00 h01 h10 h11]; exact graphBoolOp₂_notSnd_eq P Q
  · refine ⟨.imp .varQ .varP, fun P Q ↦ ?_⟩
    rw [boolFun₂_eq_of_values (g := fun p q ↦ !q || p) h00 h01 h10 h11]
    exact graphBoolOp₂_impRev_eq P Q
  · refine ⟨.xor .varP (.imp .varP .varP), fun P Q ↦ ?_⟩
    rw [boolFun₂_eq_of_values (g := fun p _ ↦ !p) h00 h01 h10 h11]; exact graphBoolOp₂_notFst_eq P Q
  · refine ⟨.imp .varP .varQ, fun P Q ↦ ?_⟩
    rw [boolFun₂_eq_of_values (g := fun p q ↦ !p || q) h00 h01 h10 h11]
    exact graphBoolOp₂_imp_eq_blocksImp P Q
  · refine ⟨.imp .varP (.xor .varP .varQ), fun P Q ↦ ?_⟩
    rw [boolFun₂_eq_of_values (g := fun p q ↦ !(p && q)) h00 h01 h10 h11]
    exact graphBoolOp₂_nand_eq P Q
  · refine ⟨.imp .varP .varP, fun P Q ↦ ?_⟩
    rw [boolFun₂_eq_of_values (g := fun _ _ ↦ true) h00 h01 h10 h11]
    exact graphBoolOp₂_true_eq P Q

end PartitionBinaryAlgebra

section NonReduction

/-- Peirce's law `((σ ⇒ π) ⇒ σ) ⇒ σ` as a compound binary partition expression. -/
def peircePartBinExpr : PartBinExpr :=
  .imp (.imp (.imp .varP .varQ) .varP) .varP

/-- On any universe `U : Type*` having at least three distinct elements, Peirce's law
`((σ ⇒ π) ⇒ σ) ⇒ σ` does not universally evaluate to `discrete U`. -/
theorem not_forall_evalPartBinExpr_peirce_eq_discrete_of_three_ne {U : Type*}
    (hU : ∃ a b c : U, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ¬ ∀ P Q : Partitions U, evalPartBinExpr P Q peircePartBinExpr = discrete U := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc⟩ := hU
  have hneU : Nonempty U := ⟨a⟩
  let r : Setoid U := Setoid.ker (fun x : U ↦ decide (x = c))
  let P : Partitions U := Setoid.Partition.orderIso U r
  have hind_iff : ∀ x y : U, (x, y) ∈ indit P ↔ (decide (x = c) = decide (y = c)) := by
    intro x y
    change (∃ B ∈ r.classes, x ∈ B ∧ y ∈ B) ↔ _
    exact (Setoid.rel_iff_exists_classes r).symm
  have hP_ne_indiscrete : P ≠ indiscrete U := by
    intro heq
    have hac_ind : (a, c) ∈ indit P := heq ▸ mem_indit_indiscrete a c
    rw [hind_iff] at hac_ind
    simp [hac] at hac_ind
  have hP_ne_discrete : P ≠ discrete U := by
    intro heq
    have hab_ind : (a, b) ∈ indit P := (hind_iff a b).mpr (by simp [hac, hbc])
    rw [heq, mem_indit_discrete_iff] at hab_ind
    exact hab hab_ind
  intro h
  have heval := h P (indiscrete U)
  simp only [peircePartBinExpr, evalPartBinExpr_imp, evalPartBinExpr_varP, evalPartBinExpr_varQ,
    blocksImp_indiscrete_of_ne hP_ne_indiscrete,
    blocksImp_eq_discrete_iff.mpr (indiscrete_refines P), discrete_blocksImp] at heval
  exact hP_ne_discrete heval

/-- On `Fin 3`, Peirce's law `((σ ⇒ π) ⇒ σ) ⇒ σ` does not universally evaluate to
`discrete (Fin 3)`. -/
theorem not_forall_evalPartBinExpr_peirce_eq_discrete :
    ¬ ∀ P Q : Partitions (Fin 3),
      evalPartBinExpr P Q peircePartBinExpr = discrete (Fin 3) :=
  not_forall_evalPartBinExpr_peirce_eq_discrete_of_three_ne
    ⟨0, 1, 2, by decide, by decide, by decide⟩

private theorem graphBoolOp₂_cond_discrete_indiscrete {U : Type*} [Nontrivial U]
    (f : Bool → Bool → Bool) (b₁ b₂ : Bool) :
    graphBoolOp₂ f (cond b₁ (discrete U) (indiscrete U)) (cond b₂ (discrete U) (indiscrete U)) =
      discrete U → f b₁ b₂ = true := by
  intro heq
  obtain ⟨u, v, huv⟩ := exists_pair_ne U
  by_contra hfalse
  have hfb : f b₁ b₂ = false := Bool.eq_false_iff.mpr hfalse
  have ht (b : Bool) : truthValue (cond b (discrete U) (indiscrete U)) u v = b := by
    cases b
    · exact (truthValue_eq_false_iff _).mpr (mem_indit_indiscrete u v)
    · exact (truthValue_eq_true_iff _).mpr (mem_dit_discrete_iff.mpr huv)
  have hmem : (u, v) ∈
      indit (graphBoolOp₂ f (cond b₁ (discrete U) (indiscrete U))
        (cond b₂ (discrete U) (indiscrete U))) := by
    rw [mem_indit_graphBoolOp₂_iff]
    exact SimpleGraph.Adj.reachable
      ((boolOpGraph₂_adj_iff f _ _).mpr ⟨huv, by rwa [ht b₁, ht b₂]⟩)
  rw [heq, mem_indit_discrete_iff] at hmem
  exact huv hmem

private theorem evalPartBinExpr_peirce_cond_discrete_indiscrete {U : Type*} (b₁ b₂ : Bool) :
    evalPartBinExpr (cond b₁ (discrete U) (indiscrete U)) (cond b₂ (discrete U) (indiscrete U))
      peircePartBinExpr = discrete U := by
  simp only [peircePartBinExpr, evalPartBinExpr_imp, evalPartBinExpr_varP, evalPartBinExpr_varQ]
  cases b₁
  · cases b₂ <;>
      simp [blocksImp_eq_discrete_iff.mpr (indiscrete_refines _), discrete_blocksImp,
        blocksImp_self]
  · exact blocksImp_eq_discrete_iff.mpr (refines_discrete _)

/-- Strong non-reduction theorem: on any universe `U : Type*` having at least three distinct
elements, the compound binary partition operation defined by `peircePartBinExpr` does not coincide
with `graphBoolOp₂ f` for any of the 16 binary Boolean functions `f : Bool → Bool → Bool`. -/
theorem not_exists_graphBoolOp₂_eq_peirce_of_three_ne {U : Type*}
    (hU : ∃ a b c : U, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ¬ ∃ f : Bool → Bool → Bool, ∀ P Q : Partitions U,
      evalPartBinExpr P Q peircePartBinExpr = graphBoolOp₂ f P Q := by
  have ⟨a, b, _, hab, _, _⟩ := hU
  have hnt : Nontrivial U := ⟨a, b, hab⟩
  rintro ⟨f, hf⟩
  have hfun : f = fun _ _ ↦ true := by
    funext b₁ b₂
    refine graphBoolOp₂_cond_discrete_indiscrete (U := U) f b₁ b₂ ?_
    rw [← hf, evalPartBinExpr_peirce_cond_discrete_indiscrete]
  rw [hfun] at hf
  apply not_forall_evalPartBinExpr_peirce_eq_discrete_of_three_ne hU
  intro P Q
  rw [hf P Q, graphBoolOp₂_true_eq, blocksImp_self]

/-- On `Fin 3`, `peircePartBinExpr` does not coincide with `graphBoolOp₂ f` for any binary Boolean
function `f : Bool → Bool → Bool`. -/
theorem not_exists_graphBoolOp₂_eq_peirce :
    ¬ ∃ f : Bool → Bool → Bool, ∀ P Q : Partitions (Fin 3),
      evalPartBinExpr P Q peircePartBinExpr = graphBoolOp₂ f P Q :=
  not_exists_graphBoolOp₂_eq_peirce_of_three_ne ⟨0, 1, 2, by decide, by decide, by decide⟩

end NonReduction

end Papers.arxiv_1906_04539
