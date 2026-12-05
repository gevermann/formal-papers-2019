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

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.QBF
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Card

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Preliminaries for Tractable QBF by Knowledge Compilation

This module defines the basic objects used throughout the formalization of
`lipics-stacs-2019-18`:

- Iterated exponentiation `iterExp ℓ p` ($\exp^\ell(p)$).
- CNF formula size `cnfSize` and model counting on a declared variable set.
- Quantified Boolean formulas in prenex CNF (`QuantifiedCNF`), their evaluation
  semantics, free variables, model counts, and bridge to `Cslib.Logic.PL.QBF`.
- The primal graph `primalGraph` and incidence graph `incidenceGraph` of a CNF
  formula, along with the clique property of clauses in the primal graph.
-/

public section

namespace Papers.lipics_stacs_2019_18

open Cslib.Logic.PL

/-! ### Iterated Exponentiation -/

/-- Iterated base-2 exponentiation: `iterExp 0 p = p` and
`iterExp (ℓ + 1) p = 2 ^ iterExp ℓ p`. -/
@[expose] def iterExp : ℕ → ℕ → ℕ
  | 0, p => p
  | ℓ + 1, p => 2 ^ iterExp ℓ p

/-- Base case of `iterExp`. -/
@[simp] theorem iterExp_zero (p : ℕ) : iterExp 0 p = p := rfl

/-- Recursive step of `iterExp`. -/
@[simp] theorem iterExp_succ (ℓ p : ℕ) : iterExp (ℓ + 1) p = 2 ^ iterExp ℓ p := rfl

/-- `iterExp` is monotone in its base `p`. -/
@[gcongr] theorem iterExp_mono_right (ℓ : ℕ) {p q : ℕ} (hpq : p ≤ q) :
    iterExp ℓ p ≤ iterExp ℓ q := by
  induction ℓ with
  | zero => exact hpq
  | succ ℓ ih => exact Nat.pow_le_pow_right (by norm_num) ih

/-- `iterExp ℓ p` is at least `1` whenever `1 ≤ ℓ` or `1 ≤ p`. -/
theorem one_le_iterExp {ℓ p : ℕ} (h : 1 ≤ ℓ ∨ 1 ≤ p) : 1 ≤ iterExp ℓ p := by
  cases ℓ with
  | zero => exact h.resolve_left (by omega)
  | succ ℓ => exact Nat.one_le_pow _ _ (by norm_num)

/-- `iterExp ℓ p` is monotone in `ℓ` for `p ≥ 1`. -/
theorem iterExp_mono_left {ℓ₁ ℓ₂ p : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    iterExp ℓ₁ p ≤ iterExp ℓ₂ p := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    rw [iterExp_succ]
    exact Nat.lt_two_pow_self.le

/-! ### CNF Size and Clause Variables -/

/-- The size of a CNF formula `φ`: the sum of the lengths of its clauses. -/
@[expose] def cnfSize {V : Type*} (φ : CNF V) : ℕ :=
  (φ.map List.length).sum

/-- `cnfSize` equals the length of `φ.vars`. -/
theorem cnfSize_eq_length_vars {V : Type*} (φ : CNF V) : cnfSize φ = φ.vars.length :=
  (CNF.length_vars φ).symm

/-- Variables occurring in a clause `c`. -/
@[expose] def clauseVars {V : Type*} [DecidableEq V] (c : Clause V) : Finset V :=
  (c.map Prod.fst).toFinset

/-- Membership in `clauseVars c`. -/
@[simp] theorem mem_clauseVars {V : Type*} [DecidableEq V] {c : Clause V} {v : V} :
    v ∈ clauseVars c ↔ ∃ b : Bool, (v, b) ∈ c := by
  simp [clauseVars]

/-- Variables occurring in a CNF formula `φ`. -/
@[expose] def cnfVars {V : Type*} [DecidableEq V] (φ : CNF V) : Finset V :=
  φ.vars.toFinset

/-- Membership in `cnfVars φ`. -/
@[simp] theorem mem_cnfVars {V : Type*} [DecidableEq V] {φ : CNF V} {v : V} :
    v ∈ cnfVars φ ↔ ∃ c ∈ φ, ∃ b : Bool, (v, b) ∈ c := by
  rw [cnfVars, List.mem_toFinset, CNF.mem_vars]

/-- Every clause's variables are a subset of `cnfVars φ`. -/
theorem clauseVars_subset_cnfVars {V : Type*} [DecidableEq V] {φ : CNF V} {c : Clause V}
    (hc : c ∈ φ) : clauseVars c ⊆ cnfVars φ := by
  intro v hv
  rw [mem_cnfVars]
  exact ⟨c, hc, mem_clauseVars.mp hv⟩

/-- A CNF formula is a `k`-CNF if every clause has length at most `k`. -/
@[expose] def IsKCNF {V : Type*} (k : ℕ) (φ : CNF V) : Prop :=
  ∀ c ∈ φ, c.length ≤ k

/-! ### Quantified CNF (QBF) -/

/-- A quantifier kind in a QBF prefix (`ex` for existential, `all` for universal). -/
inductive QuantKind where
  | ex : QuantKind
  | all : QuantKind
  deriving DecidableEq, Repr

/-- Flipping a quantifier kind. -/
@[expose] def QuantKind.flip : QuantKind → QuantKind
  | .ex => .all
  | .all => .ex

/-- A prenex quantified Boolean formula `Q₁ X₁ Q₂ X₂ ... Qₗ Xₗ φ` with CNF matrix `φ`. -/
structure QuantifiedCNF (V : Type*) where
  /-- Quantifier prefix blocks from outermost to innermost. -/
  blocks : List (QuantKind × Finset V)
  /-- Underlying CNF matrix. -/
  matrix : CNF V

namespace QuantifiedCNF

variable {V : Type*} [DecidableEq V]

/-- Evaluate a quantifier prefix over a Boolean function `f : (V → Bool) → Bool`. -/
@[expose] def evalPrefix :
    List (QuantKind × Finset V) → ((V → Bool) → Bool) → (V → Bool) → Bool
  | [], f, σ => f σ
  | (q, X) :: rest, f, σ =>
    let restVal : (V → Bool) → Bool := evalPrefix rest f
    match q with
    | .ex =>
      decide (∃ α : X → Bool,
        restVal (fun v => if h : v ∈ X then α ⟨v, h⟩ else σ v) = true)
    | .all =>
      decide (∀ α : X → Bool,
        restVal (fun v => if h : v ∈ X then α ⟨v, h⟩ else σ v) = true)

/-- Evaluate a `QuantifiedCNF` under an assignment `σ : V → Bool`. -/
@[expose] def eval (F : QuantifiedCNF V) (σ : V → Bool) : Bool :=
  evalPrefix F.blocks (fun τ => F.matrix.eval τ) σ

/-- Evaluation of an empty prefix reduces to matrix evaluation. -/
@[simp] theorem evalPrefix_nil (f : (V → Bool) → Bool) (σ : V → Bool) :
    evalPrefix [] f σ = f σ := rfl

/-- Existential prefix block semantics. -/
theorem evalPrefix_ex_cons (X : Finset V) (rest : List (QuantKind × Finset V))
    (f : (V → Bool) → Bool) (σ : V → Bool) :
    evalPrefix ((.ex, X) :: rest) f σ = true ↔
      ∃ τ : V → Bool, (∀ v ∉ X, τ v = σ v) ∧ evalPrefix rest f τ = true := by
  simp only [evalPrefix, decide_eq_true_eq]
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨fun v => if h : v ∈ X then α ⟨v, h⟩ else σ v, fun v hv => dite_eq_right hv, hα⟩
  · rintro ⟨τ, hτ, hrest⟩
    refine ⟨fun v => τ v.1, ?_⟩
    convert hrest using 2
    funext v
    by_cases hv : v ∈ X
    · simp [hv]
    · simp [hv, hτ v hv]

/-- Universal prefix block semantics. -/
theorem evalPrefix_all_cons (X : Finset V) (rest : List (QuantKind × Finset V))
    (f : (V → Bool) → Bool) (σ : V → Bool) :
    evalPrefix ((.all, X) :: rest) f σ = true ↔
      ∀ τ : V → Bool, (∀ v ∉ X, τ v = σ v) → evalPrefix rest f τ = true := by
  simp only [evalPrefix, decide_eq_true_eq]
  constructor
  · intro h τ hτ
    have := h (fun v => τ v.1)
    convert this using 2
    funext v
    by_cases hv : v ∈ X
    · simp [hv]
    · simp [hv, (hτ v hv).symm]
  · intro h α
    exact h (fun v => if h : v ∈ X then α ⟨v, h⟩ else σ v) (fun v hv => dite_eq_right hv)

/-- `evalPrefix` respects pointwise-equivalent body functions. -/
theorem evalPrefix_congr (blocks : List (QuantKind × Finset V))
    {f g : (V → Bool) → Bool} (hfg : ∀ σ, f σ = g σ) (σ : V → Bool) :
    evalPrefix blocks f σ = evalPrefix blocks g σ := by
  induction blocks generalizing σ with
  | nil => exact hfg σ
  | cons b rest ih =>
    rcases b with ⟨q, X⟩
    cases q <;> simp only [evalPrefix]
    · exact decide_eq_decide.mpr (exists_congr fun α => by rw [ih])
    · exact decide_eq_decide.mpr (forall_congr' fun α => by rw [ih])

/-- Quantifier alternation count (number of blocks). -/
@[expose] def alternation (F : QuantifiedCNF V) : ℕ :=
  F.blocks.length

/-- All quantified variables appearing in the prefix of `F`. -/
@[expose] def boundVars (F : QuantifiedCNF V) : Finset V :=
  F.blocks.foldr (fun b acc => b.2 ∪ acc) ∅

/-- Free variables of `F`: matrix variables not bound in any prefix block. -/
@[expose] def freeVars (F : QuantifiedCNF V) : Finset V :=
  cnfVars F.matrix \ F.boundVars

/-- Well-formed QBF prefix: pairwise disjoint quantifier blocks whose union lies in the matrix
variables, with strictly alternating adjacent quantifiers and (when nonempty) innermost
quantifier `.ex`. -/
structure IsWellFormed (F : QuantifiedCNF V) : Prop where
  /-- Every quantified block consists of variables of the matrix. -/
  blocks_subset : ∀ b ∈ F.blocks, b.2 ⊆ cnfVars F.matrix
  /-- Quantifier blocks are pairwise disjoint. -/
  blocks_pairwiseDisjoint : F.blocks.Pairwise (fun a b => Disjoint a.2 b.2)
  /-- Adjacent quantifier blocks alternate between `.ex` and `.all`. -/
  alternating : F.blocks.IsChain (fun a b => a.1 ≠ b.1)
  /-- If the prefix is nonempty, the innermost quantifier is existential. -/
  innermost_ex : ∀ hne : F.blocks ≠ [], (F.blocks.getLast hne).1 = .ex

/-- Convert a `QuantifiedCNF` into a `Cslib.Logic.PL.QBF`. -/
noncomputable def toQBF (F : QuantifiedCNF V) : QBF V :=
  F.blocks.foldr (fun b φ =>
    let vs := b.2.toList
    match b.1 with
    | .ex => QBF.exs vs φ
    | .all => QBF.alls vs φ) (QBF.ofCNF F.matrix)

/-- `toQBF` preserves evaluation semantics. -/
theorem eval_toQBF (F : QuantifiedCNF V) (σ : V → Bool) :
    F.toQBF.eval σ = F.eval σ := by
  classical
  change (F.blocks.foldr _ (QBF.ofCNF F.matrix)).eval σ = evalPrefix F.blocks F.matrix.eval σ
  induction F.blocks generalizing σ with
  | nil => simp [QBF.eval_ofCNF]
  | cons b rest ih =>
    rcases b with ⟨q, X⟩
    rw [Bool.eq_iff_iff]
    cases q
    · simp only [List.foldr_cons]
      rw [QBF.eval_exs_eq_true_iff, evalPrefix_ex_cons]
      constructor
      · rintro ⟨τ, hτ, hrest⟩
        refine ⟨τ, fun v hv => hτ v (by simpa using hv), ?_⟩
        rwa [← ih τ]
      · rintro ⟨τ, hτ, hrest⟩
        refine ⟨τ, fun v hv => hτ v (by simpa using hv), ?_⟩
        rwa [ih τ]
    · simp only [List.foldr_cons]
      rw [QBF.eval_alls_eq_true_iff, evalPrefix_all_cons]
      constructor
      · intro h τ hτ
        rw [← ih τ]
        exact h τ (fun v hv => hτ v (by simpa using hv))
      · intro h τ hτ
        rw [ih τ]
        exact h τ (fun v hv => hτ v (by simpa using hv))

/-- Model count of a `QuantifiedCNF` over a declared set of free variables `S`
(extending assignments by `false` outside `S`). -/
@[expose] def modelCountOn (F : QuantifiedCNF V) (S : Finset V) : ℕ :=
  (Finset.univ.filter fun α : S → Bool =>
    F.eval (fun v => if h : v ∈ S then α ⟨v, h⟩ else false) = true).card

/-- Model count on `F.freeVars`. -/
@[expose] def modelCount (F : QuantifiedCNF V) : ℕ :=
  F.modelCountOn F.freeVars

/-- Characterization of `QuantifiedCNF.eval`. -/
theorem eval_eq (F : QuantifiedCNF V) (σ : V → Bool) :
    F.eval σ = evalPrefix F.blocks (fun τ => F.matrix.eval τ) σ := rfl

omit [DecidableEq V] in
/-- Characterization of `QuantifiedCNF.alternation`. -/
theorem alternation_eq (F : QuantifiedCNF V) :
    F.alternation = F.blocks.length := rfl

/-- Characterization of `QuantifiedCNF.modelCountOn`. -/
theorem modelCountOn_eq (F : QuantifiedCNF V) (S : Finset V) :
    F.modelCountOn S =
      (Finset.univ.filter fun α : S → Bool =>
        F.eval (fun v => if h : v ∈ S then α ⟨v, h⟩ else false) = true).card := rfl

/-- Characterization of `QuantifiedCNF.modelCount`. -/
theorem modelCount_eq (F : QuantifiedCNF V) :
    F.modelCount = F.modelCountOn F.freeVars := rfl

end QuantifiedCNF

/-! ### Primal and Incidence Graphs of CNF Formulas -/

/-- The primal graph of a CNF formula `φ`: vertices are variables `V`, with an edge between
distinct `u, v : V` iff some clause in `φ` contains both `u` and `v`. -/
@[expose] def primalGraph {V : Type*} (φ : CNF V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ c ∈ φ, (∃ b₁ : Bool, (u, b₁) ∈ c) ∧ (∃ b₂ : Bool, (v, b₂) ∈ c)
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨c, hc, hu, hv⟩ := h.2; ⟨c, hc, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency characterization in `primalGraph φ`. -/
theorem primalGraph_adj {V : Type*} {φ : CNF V} {u v : V} :
    (primalGraph φ).Adj u v ↔
      u ≠ v ∧ ∃ c ∈ φ, (∃ b₁ : Bool, (u, b₁) ∈ c) ∧ (∃ b₂ : Bool, (v, b₂) ∈ c) :=
  Iff.rfl

/-- Every clause `c ∈ φ` forms a clique in `primalGraph φ`. -/
theorem clauseVars_isClique_primalGraph {V : Type*} [DecidableEq V] {φ : CNF V}
    {c : Clause V} (hc : c ∈ φ) :
    (primalGraph φ).IsClique (clauseVars c : Set V) := by
  intro u hu v hv huv
  rw [Finset.mem_coe, mem_clauseVars] at hu hv
  exact ⟨huv, c, hc, hu, hv⟩

/-- The incidence graph of a CNF formula `φ`: bipartite simple graph on variables `V` and
clause indices `Fin φ.length`, with an edge between `inl v` and `inr i` iff variable `v`
occurs in clause `φ[i]`. -/
@[expose] def incidenceGraph {V : Type*} (φ : CNF V) : SimpleGraph (V ⊕ Fin φ.length) where
  Adj a b :=
    match a, b with
    | .inl v, .inr i => ∃ b₀ : Bool, (v, b₀) ∈ φ[i]
    | .inr i, .inl v => ∃ b₀ : Bool, (v, b₀) ∈ φ[i]
    | _, _ => False
  symm := ⟨fun a b h => by cases a <;> cases b <;> exact h⟩
  loopless := ⟨fun a h => by cases a <;> exact h⟩

/-- Adjacency characterization in `incidenceGraph φ`. -/
@[simp] theorem incidenceGraph_adj_inl_inr {V : Type*} (φ : CNF V) (v : V) (i : Fin φ.length) :
    (incidenceGraph φ).Adj (.inl v) (.inr i) ↔ ∃ b₀ : Bool, (v, b₀) ∈ φ[i] :=
  Iff.rfl

/-- Symmetric adjacency characterization in `incidenceGraph φ`. -/
@[simp] theorem incidenceGraph_adj_inr_inl {V : Type*} (φ : CNF V) (i : Fin φ.length) (v : V) :
    (incidenceGraph φ).Adj (.inr i) (.inl v) ↔ ∃ b₀ : Bool, (v, b₀) ∈ φ[i] :=
  Iff.rfl

/-- No edges between two variable vertices in `incidenceGraph φ`. -/
@[simp] theorem not_incidenceGraph_adj_inl_inl {V : Type*} (φ : CNF V) (u v : V) :
    ¬ (incidenceGraph φ).Adj (.inl u) (.inl v) :=
  id

/-- No edges between two clause vertices in `incidenceGraph φ`. -/
@[simp] theorem not_incidenceGraph_adj_inr_inr {V : Type*} (φ : CNF V) (i j : Fin φ.length) :
    ¬ (incidenceGraph φ).Adj (.inr i) (.inr j) :=
  id

end Papers.lipics_stacs_2019_18
