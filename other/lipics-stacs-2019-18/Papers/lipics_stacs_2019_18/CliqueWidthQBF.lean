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

public import Papers.lipics_stacs_2019_18.ConstantElimination
public import Papers.lipics_stacs_2019_18.Preliminaries
public import Papers.lipics_stacs_2019_18.QuantifierElimination

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Tractable QBF Compilation for Bounded Signed Incidence Cliquewidth (Theorem 12)

This module formalizes **Theorem 12** of `lipics-stacs-2019-18`:
- `SignedCwExpr ι k`: $k$-expressions constructing signed bipartite incidence graphs of CNF
  formulas (variables labeled in `Fin k`, clauses labeled in `Fin k`, disjoint union, relabeling,
  and signed join adding positive or negative literals from label-`a` variables to label-`b`
  clauses).
- `HasSignedIncidenceCliqueWidthLe φ k`: `φ` is represented by a valid signed $k$-expression over
  variables in `cnfVars φ`.
- `compileSignedCliqueWidthDNNF`: bottom-up dynamic programming over `3k`-bit label summary states
  compiling any valid signed $k$-expression into a deterministic `CompleteStructuredDNNF` of width
  at most `2 ^ (3 * k)`.
- `compileQBF_of_signedCliqueWidth` (**Theorem 12**): composing `compileSignedCliqueWidthDNNF`
  with iterated block elimination (`elimBlocks`) yields a deterministic `CompleteStructuredDNNF`
  for any well-formed QBF `F` of signed incidence cliquewidth at most `k` and `ℓ` quantifier blocks
  with width at most `iterExp (ℓ + 1) (3 * k)`.
-/

public section

namespace Papers.lipics_stacs_2019_18

open Cslib.Logic.PL

/-! ### Signed Incidence Cliquewidth Expressions -/

/-- A $k$-expression constructing a signed bipartite incidence graph of a CNF formula over
variable type `ι`, with vertex labels in `Fin k`. -/
inductive SignedCwExpr (ι : Type*) (k : ℕ) where
  /-- Introduce a variable vertex `v` carrying label `l`. -/
  | varNode (v : ι) (l : Fin k)
  /-- Introduce an empty clause vertex carrying label `l`. -/
  | clauseNode (l : Fin k)
  /-- Disjoint union of two labeled signed incidence graphs. -/
  | union (e₁ e₂ : SignedCwExpr ι k)
  /-- Relabel every vertex carrying label `a` to label `b`. -/
  | relabel (a b : Fin k) (e : SignedCwExpr ι k)
  /-- Add literal `(v, sign)` from every variable of label `a` to every clause of label `b`. -/
  | join (sign : Bool) (a b : Fin k) (e : SignedCwExpr ι k)

namespace SignedCwExpr

/-- The set of variable vertices introduced in a signed cliquewidth expression. -/
def vars {ι : Type*} [DecidableEq ι] {k : ℕ} : SignedCwExpr ι k → Finset ι
  | .varNode v _ => {v}
  | .clauseNode _ => ∅
  | .union e₁ e₂ => e₁.vars ∪ e₂.vars
  | .relabel _ _ e => e.vars
  | .join _ _ _ e => e.vars

/-- Validity of a signed $k$-expression: disjoint unions introduce disjoint sets of variable
vertices, so each variable appears at most once in the expression tree. -/
def IsValid {ι : Type*} [DecidableEq ι] {k : ℕ} : SignedCwExpr ι k → Prop
  | .varNode _ _ => True
  | .clauseNode _ => True
  | .union e₁ e₂ => e₁.IsValid ∧ e₂.IsValid ∧ Disjoint e₁.vars e₂.vars
  | .relabel _ _ e => e.IsValid
  | .join _ _ _ e => e.IsValid

/-- The list of variable vertices with their current labels in `Fin k`. -/
def labeledVars {ι : Type*} {k : ℕ} : SignedCwExpr ι k → List (ι × Fin k)
  | .varNode v l => [(v, l)]
  | .clauseNode _ => []
  | .union e₁ e₂ => e₁.labeledVars ++ e₂.labeledVars
  | .relabel a b e => e.labeledVars.map fun p => (p.1, if p.2 = a then b else p.2)
  | .join _ _ _ e => e.labeledVars

/-- The list of clause vertices (represented by their accumulated literal lists) with their
current labels in `Fin k`. -/
def labeledClauses {ι : Type*} {k : ℕ} : SignedCwExpr ι k → List (Clause ι × Fin k)
  | .varNode _ _ => []
  | .clauseNode l => [([], l)]
  | .union e₁ e₂ => e₁.labeledClauses ++ e₂.labeledClauses
  | .relabel a b e => e.labeledClauses.map fun p => (p.1, if p.2 = a then b else p.2)
  | .join sign a b e =>
      let newLits := (e.labeledVars.filter fun p => decide (p.2 = a)).map fun p => (p.1, sign)
      e.labeledClauses.map fun p => if p.2 = b then (p.1 ++ newLits, p.2) else p

/-- The CNF formula encoded by a signed $k$-expression. -/
def toCNF {ι : Type*} {k : ℕ} (e : SignedCwExpr ι k) : CNF ι :=
  e.labeledClauses.map Prod.fst

end SignedCwExpr

/-- A CNF formula `φ` has *signed incidence cliquewidth at most `k`* if there exists a valid
signed $k$-expression `e` over `cnfVars φ` whose encoded CNF has the exact same clause semantics
as `φ` (i.e., represents the signed incidence graph of `φ` up to clause/literal ordering). -/
def HasSignedIncidenceCliqueWidthLe {ι : Type*} [DecidableEq ι] (φ : CNF ι) (k : ℕ) : Prop :=
  ∃ e : SignedCwExpr ι k,
    e.IsValid ∧
    e.vars ⊆ cnfVars φ ∧
    (∀ c ∈ e.toCNF, ∃ c' ∈ φ, ∀ σ : ι → Bool, c.eval σ = c'.eval σ) ∧
    (∀ c' ∈ φ, ∃ c ∈ e.toCNF, ∀ σ : ι → Bool, c.eval σ = c'.eval σ)

theorem HasSignedIncidenceCliqueWidthLe.eval_eq {ι : Type*} {φ : CNF ι} {k : ℕ}
    {e : SignedCwExpr ι k}
    (h1 : ∀ c ∈ e.toCNF, ∃ c' ∈ φ, ∀ σ : ι → Bool, c.eval σ = c'.eval σ)
    (h2 : ∀ c' ∈ φ, ∃ c ∈ e.toCNF, ∀ σ : ι → Bool, c.eval σ = c'.eval σ)
    (σ : ι → Bool) :
    e.toCNF.eval σ = φ.eval σ := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  constructor
  · intro he c' hc'
    obtain ⟨c, hc, heq⟩ := h2 c' hc'
    exact heq σ ▸ he c hc
  · intro hφ c hc
    obtain ⟨c', hc', heq⟩ := h1 c hc
    exact (heq σ).symm ▸ hφ c' hc'

/-! ### Bottom-Up State Semantics and Deterministic Compilation -/

section CompileSignedCW

/-- `3k`-bit summary state of a signed $k$-expression under an assignment `σ`:
for each label `l : Fin k`, records whether there is a true variable of label `l`, a false
variable of label `l`, and a currently unsatisfied clause of label `l`. -/
private abbrev CWState (k : ℕ) := (Fin k → Bool) × (Fin k → Bool) × (Fin k → Bool)

private theorem card_cwState (k : ℕ) : Fintype.card (CWState k) = 2 ^ (3 * k) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← pow_add, ← pow_add]
  congr 1; omega

private noncomputable def cwStateEquiv (k : ℕ) : CWState k ≃ Fin (2 ^ (3 * k)) :=
  (Fintype.equivFin (CWState k)).trans (finCongr (card_cwState k))

private def cwStateOf {ι : Type*} {k : ℕ} (e : SignedCwExpr ι k) (σ : ι → Bool) : CWState k :=
  (fun l => decide (∃ p ∈ e.labeledVars, p.2 = l ∧ σ p.1 = true),
   fun l => decide (∃ p ∈ e.labeledVars, p.2 = l ∧ σ p.1 = false),
   fun l => decide (∃ p ∈ e.labeledClauses, p.2 = l ∧ p.1.eval σ = false))

private def cwUnion {k : ℕ} (s₁ s₂ : CWState k) : CWState k :=
  (fun l => s₁.1 l || s₂.1 l,
   fun l => s₁.2.1 l || s₂.2.1 l,
   fun l => s₁.2.2 l || s₂.2.2 l)

private def cwRelabelVec {k : ℕ} (a b : Fin k) (f : Fin k → Bool) : Fin k → Bool :=
  fun l => if l = b then (f a || f b) else if l = a then false else f l

private def cwRelabel {k : ℕ} (a b : Fin k) (s : CWState k) : CWState k :=
  (cwRelabelVec a b s.1, cwRelabelVec a b s.2.1, cwRelabelVec a b s.2.2)

private def cwJoin {k : ℕ} (sign : Bool) (a b : Fin k) (s : CWState k) : CWState k :=
  (s.1, s.2.1, fun l => if l = b then (s.2.2 b && !(if sign then s.1 a else s.2.1 a)) else s.2.2 l)

private def cwAccepts {k : ℕ} (s : CWState k) : Bool :=
  decide (∀ l : Fin k, s.2.2 l = false)

private theorem cwAccepts_cwStateOf {ι : Type*} {k : ℕ} (e : SignedCwExpr ι k) (σ : ι → Bool) :
    cwAccepts (cwStateOf e σ) = e.toCNF.eval σ := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff]
  simp only [cwAccepts, cwStateOf, SignedCwExpr.toCNF, decide_eq_true_eq, decide_eq_false_iff_not,
    not_exists, not_and]
  constructor
  · intro h c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    cases hev : p.1.eval σ
    · exact absurd hev (h p.2 p hp rfl)
    · rfl
  · intro h l p hp _ hev
    have := h p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
    rw [hev] at this; cases this

private theorem cwStateOf_union {ι : Type*} {k : ℕ} (e₁ e₂ : SignedCwExpr ι k) (σ : ι → Bool) :
    cwStateOf (.union e₁ e₂) σ = cwUnion (cwStateOf e₁ σ) (cwStateOf e₂ σ) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
  · funext l
    dsimp only [cwStateOf, cwUnion]
    rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    simp only [SignedCwExpr.labeledVars, SignedCwExpr.labeledClauses]
    constructor
    · rintro ⟨p, hp, h2⟩
      rcases List.mem_append.mp hp with h | h
      · exact .inl ⟨p, h, h2⟩
      · exact .inr ⟨p, h, h2⟩
    · rintro (⟨p, hp, h2⟩ | ⟨p, hp, h2⟩)
      · exact ⟨p, List.mem_append_left _ hp, h2⟩
      · exact ⟨p, List.mem_append_right _ hp, h2⟩

private theorem cwRelabelVec_spec {α : Type*} {k : ℕ} (a b : Fin k) (L : List (α × Fin k))
    (P : α → Prop) [DecidablePred P] (l : Fin k) :
    decide (∃ p ∈ L.map (fun q : α × Fin k => (q.1, if q.2 = a then b else q.2)),
        p.2 = l ∧ P p.1) =
      cwRelabelVec a b (fun j => decide (∃ p ∈ L, p.2 = j ∧ P p.1)) l := by
  rw [Bool.eq_iff_iff]
  unfold cwRelabelVec
  by_cases hlb : l = b
  · rw [ite_eq_left hlb]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨p, hpm, hpl, hPp⟩
      obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hpm
      dsimp only at hpl hPp
      by_cases hqa : q.2 = a
      · exact .inl ⟨q, hqm, hqa, hPp⟩
      · rw [ite_eq_right hqa] at hpl
        exact .inr ⟨q, hqm, hpl.trans hlb, hPp⟩
    · rintro (⟨q, hqm, hqa, hPq⟩ | ⟨q, hqm, hqb, hPq⟩)
      · exact ⟨(q.1, if q.2 = a then b else q.2), List.mem_map.mpr ⟨q, hqm, rfl⟩,
          by simp [hqa, hlb], hPq⟩
      · exact ⟨(q.1, if q.2 = a then b else q.2), List.mem_map.mpr ⟨q, hqm, rfl⟩,
          by split_ifs <;> [exact hlb.symm; exact hqb.trans hlb.symm], hPq⟩
  · rw [ite_eq_right hlb]
    by_cases hla : l = a
    · rw [ite_eq_left hla]
      simp only [decide_eq_true_eq, Bool.false_eq_true, iff_false]
      rintro ⟨p, hpm, hpl, -⟩
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hpm
      dsimp only at hpl
      by_cases hqa : q.2 = a
      · rw [ite_eq_left hqa] at hpl; exact hlb hpl.symm
      · rw [ite_eq_right hqa] at hpl; exact hqa (hpl.trans hla)
    · rw [ite_eq_right hla]
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨p, hpm, hpl, hPp⟩
        obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hpm
        dsimp only at hpl hPp
        by_cases hqa : q.2 = a
        · rw [ite_eq_left hqa] at hpl; exact absurd hpl.symm hlb
        · rw [ite_eq_right hqa] at hpl; exact ⟨q, hqm, hpl, hPp⟩
      · rintro ⟨q, hqm, hql, hPq⟩
        have hqa : q.2 ≠ a := fun h => hla (hql.symm.trans h)
        exact ⟨(q.1, if q.2 = a then b else q.2), List.mem_map.mpr ⟨q, hqm, rfl⟩,
          by dsimp only; rw [ite_eq_right hqa]; exact hql, hPq⟩

private theorem cwStateOf_relabel {ι : Type*} {k : ℕ} (a b : Fin k) (e : SignedCwExpr ι k)
    (σ : ι → Bool) :
    cwStateOf (.relabel a b e) σ = cwRelabel a b (cwStateOf e σ) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext l; exact cwRelabelVec_spec a b e.labeledVars (fun v => σ v = true) l
  · funext l; exact cwRelabelVec_spec a b e.labeledVars (fun v => σ v = false) l
  · funext l; exact cwRelabelVec_spec a b e.labeledClauses (fun c => c.eval σ = false) l

private theorem clause_eval_append_eq_false {ι : Type*} (σ : ι → Bool) (c₁ c₂ : Clause ι) :
    (c₁ ++ c₂).eval σ = false ↔ c₁.eval σ = false ∧ c₂.eval σ = false := by
  constructor
  · intro h
    constructor
    · by_contra h1
      have h1' : c₁.eval σ = true := by cases hc : c₁.eval σ <;> simp_all
      obtain ⟨lit, hmem, hsat⟩ := (Clause.eval_eq_true_iff σ c₁).mp h1'
      have := (Clause.eval_eq_true_iff σ (c₁ ++ c₂)).mpr ⟨lit, List.mem_append_left _ hmem, hsat⟩
      rw [h] at this; cases this
    · by_contra h2
      have h2' : c₂.eval σ = true := by cases hc : c₂.eval σ <;> simp_all
      obtain ⟨lit, hmem, hsat⟩ := (Clause.eval_eq_true_iff σ c₂).mp h2'
      have := (Clause.eval_eq_true_iff σ (c₁ ++ c₂)).mpr ⟨lit, List.mem_append_right _ hmem, hsat⟩
      rw [h] at this; cases this
  · rintro ⟨h1, h2⟩
    cases hev : (c₁ ++ c₂).eval σ
    · rfl
    · obtain ⟨lit, hmem, hsat⟩ := (Clause.eval_eq_true_iff σ (c₁ ++ c₂)).mp hev
      rcases List.mem_append.mp hmem with hm | hm
      · have := (Clause.eval_eq_true_iff σ c₁).mpr ⟨lit, hm, hsat⟩
        rw [h1] at this; cases this
      · have := (Clause.eval_eq_true_iff σ c₂).mpr ⟨lit, hm, hsat⟩
        rw [h2] at this; cases this

private theorem cwStateOf_join {ι : Type*} {k : ℕ} (sign : Bool) (a b : Fin k)
    (e : SignedCwExpr ι k) (σ : ι → Bool) :
    cwStateOf (.join sign a b e) σ = cwJoin sign a b (cwStateOf e σ) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext l
  dsimp only [cwStateOf, cwJoin]
  let newLits : Clause ι :=
    (e.labeledVars.filter fun p => decide (p.2 = a)).map fun p => (p.1, sign)
  by_cases hlb : l = b
  · rw [ite_eq_left hlb, Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_true_eq]
    simp only [SignedCwExpr.labeledClauses]
    have hnew_false :
        (newLits.eval σ = false) ↔
        (if sign = true then decide (∃ p ∈ e.labeledVars, p.2 = a ∧ σ p.1 = true)
         else decide (∃ p ∈ e.labeledVars, p.2 = a ∧ σ p.1 = false)) = false := by
      have hiff : newLits.eval σ = true ↔ ∃ p ∈ e.labeledVars, p.2 = a ∧ σ p.1 = sign := by
        rw [Clause.eval_eq_true_iff]
        simp only [newLits, List.mem_map, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨_, ⟨p, ⟨hpm, hpa⟩, rfl⟩, hsat⟩; exact ⟨p, hpm, hpa, hsat⟩
        · rintro ⟨p, hpm, hpa, hsat⟩; exact ⟨(p.1, sign), ⟨p, ⟨hpm, hpa⟩, rfl⟩, hsat⟩
      cases sign <;> simp only [↓reduceIte, Bool.false_eq_true, decide_eq_false_iff_not]
      · constructor
        · intro hf hex; have := hiff.mpr hex; rw [hf] at this; cases this
        · intro hne; cases hev : newLits.eval σ
          · rfl
          · exact absurd (hiff.mp hev) hne
      · constructor
        · intro hf hex; have := hiff.mpr hex; rw [hf] at this; cases this
        · intro hne; cases hev : newLits.eval σ
          · rfl
          · exact absurd (hiff.mp hev) hne
    constructor
    · rintro ⟨q, hqm, hql, hev⟩
      obtain ⟨p, hpm, rfl⟩ := List.mem_map.mp hqm
      by_cases h2 : p.2 = b
      · rw [ite_eq_left h2] at hev
        have hce := (clause_eval_append_eq_false σ p.1 newLits).mp hev
        exact ⟨⟨p, hpm, h2, hce.1⟩, hnew_false.mp hce.2⟩
      · rw [ite_eq_right h2] at hql; exact absurd (hql.trans hlb) h2
    · rintro ⟨⟨p, hpm, hpb, hev⟩, hnf⟩
      refine ⟨(p.1 ++ newLits, p.2), List.mem_map.mpr ⟨p, hpm, by simp [hpb, newLits]⟩,
        hpb.trans hlb.symm, ?_⟩
      exact (clause_eval_append_eq_false σ _ _).mpr ⟨hev, hnew_false.mpr hnf⟩
  · rw [ite_eq_right hlb, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    simp only [SignedCwExpr.labeledClauses]
    constructor
    · rintro ⟨q, hqm, hql, hev⟩
      obtain ⟨p, hpm, rfl⟩ := List.mem_map.mp hqm
      by_cases hpb : p.2 = b
      · rw [ite_eq_left hpb] at hql; exact absurd (hql.symm.trans hpb) hlb
      · rw [ite_eq_right hpb] at hql hev; exact ⟨p, hpm, hql, hev⟩
    · rintro ⟨p, hpm, hpl, hev⟩
      have hpb : p.2 ≠ b := fun h => hlb (hpl.symm.trans h)
      exact ⟨p, List.mem_map.mpr ⟨p, hpm, by simp [hpb]⟩, hpl, hev⟩

private structure CWCompileResult {ι : Type*} [DecidableEq ι] {k : ℕ} (e : SignedCwExpr ι k) where
  vtree : ExtVtree ι
  validVtree : vtree.IsValid
  vars_eq : vtree.vars = e.vars
  numOut : ℕ
  layers : StructuredLayers ι vtree numOut
  isDet : layers.IsDeterministic
  width_le : layers.width ≤ 2 ^ (3 * k)
  numOut_le : numOut ≤ 2 ^ (3 * k)
  stateOfGate : Fin numOut → CWState k
  exclusive : ∀ σ g₁ g₂, layers.eval σ g₁ = true → layers.eval σ g₂ = true → g₁ = g₂
  complete : ∀ σ, ∃ g, layers.eval σ g = true ∧ stateOfGate g = cwStateOf e σ

private noncomputable def compileSignedCwExpr {ι : Type*} [DecidableEq ι] {k : ℕ}
    (e : SignedCwExpr ι k) (hval : e.IsValid) : CWCompileResult e :=
  match e with
  | .varNode v l =>
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (Fin.pos l).ne'
    have h2le : 2 ≤ 2 ^ (3 * k) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    let st (b : Bool) : CWState k :=
      (fun j => decide (j = l ∧ b = true),
       fun j => decide (j = l ∧ b = false),
       fun _ => false)
    { vtree := .leaf v
      validVtree := trivial
      vars_eq := rfl
      numOut := 2
      layers := .leaf v 2 (fun g => decide (g.val = 1))
      isDet := trivial
      width_le := by
        simp only [StructuredLayers.width_leaf]; exact Nat.zero_le _
      numOut_le := h2le
      stateOfGate := fun g => st (decide (g.val = 1))
      exclusive := fun σ g₁ g₂ h1 h2 => by
        simp only [StructuredLayers.eval_leaf, beq_iff_eq] at h1 h2
        fin_cases g₁ <;> fin_cases g₂ <;> simp_all
      complete := fun σ => by
        cases hv : σ v with
        | false =>
          refine ⟨⟨0, by omega⟩, by simp [hv], ?_⟩
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          · funext j; by_cases hjl : j = l <;>
              simp [st, cwStateOf, SignedCwExpr.labeledVars, SignedCwExpr.labeledClauses, hv, hjl,
                Ne.symm]
        | true =>
          refine ⟨⟨1, by omega⟩, by simp [hv], ?_⟩
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          · funext j; by_cases hjl : j = l <;>
              simp [st, cwStateOf, SignedCwExpr.labeledVars, SignedCwExpr.labeledClauses, hv, hjl,
                Ne.symm] }
  | .clauseNode l =>
    have h1le : 1 ≤ 2 ^ (3 * k) := Nat.one_le_two_pow
    let st : CWState k := (fun _ => false, fun _ => false, fun j => decide (j = l))
    { vtree := .constLeaf
      validVtree := trivial
      vars_eq := rfl
      numOut := 1
      layers := .constLeaf 1 (fun _ => true)
      isDet := trivial
      width_le := by
        simp only [StructuredLayers.width_constLeaf]; exact Nat.zero_le _
      numOut_le := h1le
      stateOfGate := fun _ => st
      exclusive := fun _ g₁ g₂ _ _ => Subsingleton.elim g₁ g₂
      complete := fun σ => by
        refine ⟨⟨0, by omega⟩, rfl, ?_⟩
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        · funext j; by_cases hjl : j = l <;>
            simp [st, cwStateOf, SignedCwExpr.labeledVars, SignedCwExpr.labeledClauses,
              Clause.eval, hjl, Ne.symm] }
  | .relabel a b e₀ =>
    let r := compileSignedCwExpr e₀ hval
    { vtree := r.vtree
      validVtree := r.validVtree
      vars_eq := r.vars_eq
      numOut := r.numOut
      layers := r.layers
      isDet := r.isDet
      width_le := r.width_le
      numOut_le := r.numOut_le
      stateOfGate := fun g => cwRelabel a b (r.stateOfGate g)
      exclusive := r.exclusive
      complete := fun σ => by
        obtain ⟨g, hge, hgs⟩ := r.complete σ
        exact ⟨g, hge, by rw [hgs, cwStateOf_relabel]⟩ }
  | .join sign a b e₀ =>
    let r := compileSignedCwExpr e₀ hval
    { vtree := r.vtree
      validVtree := r.validVtree
      vars_eq := r.vars_eq
      numOut := r.numOut
      layers := r.layers
      isDet := r.isDet
      width_le := r.width_le
      numOut_le := r.numOut_le
      stateOfGate := fun g => cwJoin sign a b (r.stateOfGate g)
      exclusive := r.exclusive
      complete := fun σ => by
        obtain ⟨g, hge, hgs⟩ := r.complete σ
        exact ⟨g, hge, by rw [hgs, cwStateOf_join]⟩ }
  | .union e₁ e₂ =>
    let r₁ := compileSignedCwExpr e₁ hval.1
    let r₂ := compileSignedCwExpr e₂ hval.2.1
    let eqv := cwStateEquiv k
    let andIn : Fin (r₁.numOut * r₂.numOut) → Fin r₁.numOut × Fin r₂.numOut :=
      finProdFinEquiv.symm
    let orIn : Fin (2 ^ (3 * k)) → Finset (Fin (r₁.numOut * r₂.numOut)) := fun g =>
      Finset.univ.filter fun a =>
        cwUnion (r₁.stateOfGate (andIn a).1) (r₂.stateOfGate (andIn a).2) = eqv.symm g
    let L : StructuredLayers ι (.node r₁.vtree r₂.vtree) (2 ^ (3 * k)) :=
      .node r₁.layers r₂.layers (2 ^ (3 * k)) (r₁.numOut * r₂.numOut) andIn orIn
    have hL_det : L.IsDeterministic := by
      refine ⟨r₁.isDet, r₂.isDet, fun g a₁ a₂ _ _ hne σ ⟨hl1, hr1, hl2, hr2⟩ => ?_⟩
      have h1 : (andIn a₁).1 = (andIn a₂).1 := r₁.exclusive σ _ _ hl1 hl2
      have h2 : (andIn a₁).2 = (andIn a₂).2 := r₂.exclusive σ _ _ hr1 hr2
      exact hne (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
    { vtree := .node r₁.vtree r₂.vtree
      validVtree := ⟨r₁.validVtree, r₂.validVtree, by
        rw [r₁.vars_eq, r₂.vars_eq]; exact hval.2.2⟩
      vars_eq := by simp [SignedCwExpr.vars, r₁.vars_eq, r₂.vars_eq]
      numOut := 2 ^ (3 * k)
      layers := L
      isDet := hL_det
      width_le := by
        simp only [L, StructuredLayers.width_node, Nat.max_le]
        exact ⟨le_rfl, r₁.width_le, r₂.width_le⟩
      numOut_le := le_rfl
      stateOfGate := eqv.symm
      exclusive := fun σ g₁ g₂ h1 h2 => by
        simp only [L, StructuredLayers.eval_node, decide_eq_true_eq, Bool.and_eq_true] at h1 h2
        obtain ⟨a₁, ha₁, hl1, hr1⟩ := h1
        obtain ⟨a₂, ha₂, hl2, hr2⟩ := h2
        have hEq1 : (andIn a₁).1 = (andIn a₂).1 := r₁.exclusive σ _ _ hl1 hl2
        have hEq2 : (andIn a₁).2 = (andIn a₂).2 := r₂.exclusive σ _ _ hr1 hr2
        have ha : a₁ = a₂ := finProdFinEquiv.symm.injective (Prod.ext hEq1 hEq2)
        have hs1 := (Finset.mem_filter.mp ha₁).2
        have hs2 := (Finset.mem_filter.mp ha₂).2
        rw [ha] at hs1
        exact eqv.symm.injective (hs1.symm.trans hs2)
      complete := fun σ => by
        obtain ⟨g₁, hg₁, hs₁⟩ := r₁.complete σ
        obtain ⟨g₂, hg₂, hs₂⟩ := r₂.complete σ
        let g : Fin (2 ^ (3 * k)) := eqv (cwUnion (cwStateOf e₁ σ) (cwStateOf e₂ σ))
        let a : Fin (r₁.numOut * r₂.numOut) := finProdFinEquiv (g₁, g₂)
        refine ⟨g, ?_, ?_⟩
        · simp only [L, StructuredLayers.eval_node, decide_eq_true_eq, Bool.and_eq_true]
          refine ⟨a, ?_, by simpa [a, andIn] using hg₁, by simpa [a, andIn] using hg₂⟩
          simp only [orIn, Finset.mem_filter, Finset.mem_univ, true_and, andIn, a, g,
            Equiv.symm_apply_apply, hs₁, hs₂]
        · simp [g, cwStateOf_union] }

/-- Compiles any valid signed $k$-expression `e` into a deterministic `CompleteStructuredDNNF`
computing `e.toCNF` with width at most `2 ^ (3 * k)`, `vtree.vars = e.vars`, and a non-extended
vtree whenever `2 ≤ vtree.vars.card`. -/
noncomputable def compileSignedCwExprDNNF {ι : Type*} [DecidableEq ι] {k : ℕ}
    (e : SignedCwExpr ι k) (hval : e.IsValid) : CompleteStructuredDNNF ι :=
  let r := compileSignedCwExpr e hval
  let andIn : Fin r.numOut → Fin r.numOut × Fin 1 := fun g => (g, ⟨0, by omega⟩)
  let orIn : Fin 1 → Finset (Fin r.numOut) := fun _ =>
    Finset.univ.filter fun g => cwAccepts (r.stateOfGate g) = true
  let raw : CompleteStructuredDNNF ι :=
    { vtree := .node r.vtree .constLeaf
      validVtree := ⟨r.validVtree, trivial, by simp⟩
      rootCount := 1
      layers := .node r.layers (.constLeaf 1 (fun _ => true)) 1 r.numOut andIn orIn
      root := ⟨0, by omega⟩ }
  raw.elimConstants

private theorem eval_compileSignedCwExprDNNF {ι : Type*} [DecidableEq ι] {k : ℕ}
    (e : SignedCwExpr ι k) (hval : e.IsValid) (σ : ι → Bool) :
    (compileSignedCwExprDNNF e hval).eval σ = e.toCNF.eval σ := by
  unfold compileSignedCwExprDNNF
  rw [CompleteStructuredDNNF.eval_elimConstants, ← cwAccepts_cwStateOf e σ, Bool.eq_iff_iff]
  simp only [CompleteStructuredDNNF.eval_eq, StructuredLayers.eval_node,
    StructuredLayers.eval_constLeaf, Bool.and_true,
    decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  let r := compileSignedCwExpr e hval
  constructor
  · rintro ⟨g, hacc, hge⟩
    obtain ⟨g₀, hg₀, hgs₀⟩ := r.complete σ
    have hEq : g = g₀ := r.exclusive σ g g₀ hge hg₀
    rw [hEq, hgs₀] at hacc
    exact hacc
  · intro hacc
    obtain ⟨g₀, hg₀, hgs₀⟩ := r.complete σ
    exact ⟨g₀, hgs₀.symm ▸ hacc, hg₀⟩

private theorem isDeterministic_compileSignedCwExprDNNF {ι : Type*} [DecidableEq ι] {k : ℕ}
    (e : SignedCwExpr ι k) (hval : e.IsValid) :
    (compileSignedCwExprDNNF e hval).IsDeterministic := by
  unfold compileSignedCwExprDNNF
  apply CompleteStructuredDNNF.isDeterministic_elimConstants
  let r := compileSignedCwExpr e hval
  exact ⟨r.isDet, trivial, fun _ a₁ a₂ _ _ hne σ ⟨hl1, _, hl2, _⟩ =>
    hne (r.exclusive σ a₁ a₂ hl1 hl2)⟩

private theorem width_compileSignedCwExprDNNF_le {ι : Type*} [DecidableEq ι] {k : ℕ}
    (e : SignedCwExpr ι k) (hval : e.IsValid) :
    (compileSignedCwExprDNNF e hval).width ≤ 2 ^ (3 * k) := by
  unfold compileSignedCwExprDNNF
  refine (CompleteStructuredDNNF.width_elimConstants_le _).trans ?_
  simp only [CompleteStructuredDNNF.width_eq, StructuredLayers.width_node,
    StructuredLayers.width_constLeaf]
  exact max_le Nat.one_le_two_pow
    (max_le (compileSignedCwExpr e hval).width_le (Nat.zero_le _))

private theorem vars_compileSignedCwExprDNNF {ι : Type*} [DecidableEq ι] {k : ℕ}
    (e : SignedCwExpr ι k) (hval : e.IsValid) :
    (compileSignedCwExprDNNF e hval).vtree.vars = e.vars := by
  unfold compileSignedCwExprDNNF
  rw [CompleteStructuredDNNF.vars_elimConstants]
  simp [(compileSignedCwExpr e hval).vars_eq]

private theorem isNonExtended_compileSignedCwExprDNNF {ι : Type*} [DecidableEq ι] {k : ℕ}
    (e : SignedCwExpr ι k) (hval : e.IsValid)
    (h2 : 2 ≤ (compileSignedCwExprDNNF e hval).vtree.vars.card) :
    (compileSignedCwExprDNNF e hval).vtree.IsNonExtended := by
  unfold compileSignedCwExprDNNF at h2 ⊢
  rw [CompleteStructuredDNNF.vars_elimConstants] at h2
  exact CompleteStructuredDNNF.isNonExtended_elimConstants _ h2

end CompileSignedCW

/-! ### Theorem 12: Compilation of QBFs of Bounded Signed Incidence Cliquewidth -/

section Theorem12

private theorem iterExp_pow_eq_cw (n p : ℕ) : iterExp n (2 ^ p) = iterExp (n + 1) p := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterExp_succ, ih]

private theorem iterExp_mono_cw : ∀ (n : ℕ) {a b : ℕ}, a ≤ b → iterExp n a ≤ iterExp n b
  | 0, _, _, h => h
  | n + 1, _, _, h => Nat.pow_le_pow_right (by norm_num) (iterExp_mono_cw n h)

private theorem evalPrefix_congr_cw {ι : Type*} [DecidableEq ι]
    (blocks : List (QuantKind × Finset ι)) (f g : (ι → Bool) → Bool)
    (hfg : ∀ τ, f τ = g τ) (σ : ι → Bool) :
    QuantifiedCNF.evalPrefix blocks f σ = QuantifiedCNF.evalPrefix blocks g σ := by
  induction blocks generalizing σ with
  | nil => exact hfg σ
  | cons b rest ih =>
    rcases b with ⟨q, X⟩
    cases q
    · rw [Bool.eq_iff_iff, QuantifiedCNF.evalPrefix_ex_cons, QuantifiedCNF.evalPrefix_ex_cons]
      exact exists_congr fun τ => and_congr_right fun _ => by rw [ih τ]
    · rw [Bool.eq_iff_iff, QuantifiedCNF.evalPrefix_all_cons, QuantifiedCNF.evalPrefix_all_cons]
      exact forall_congr' fun τ => imp_congr_right fun _ => by rw [ih τ]

/-- **Theorem 12 (QBF Compilation for Bounded Signed Incidence Cliquewidth)**:
given a well-formed QBF `F` with free variables, `ℓ = F.alternation` quantifier blocks, and
signed incidence cliquewidth at most `k`, constructs a complete structured d-DNNF accepting
exactly the models of `F` with width at most `iterExp (F.alternation + 1) (3 * k)`. -/
noncomputable def compileQBF_of_signedCliqueWidth {ι : Type*} [DecidableEq ι]
    (F : QuantifiedCNF ι) (k : ℕ)
    (hcw : HasSignedIncidenceCliqueWidthLe F.matrix k) :
    CompleteStructuredDNNF ι :=
  elimBlocks false F.blocks (compileSignedCwExprDNNF hcw.choose hcw.choose_spec.1)

/-- Semantic correctness of **Theorem 12**: `compileQBF_of_signedCliqueWidth` computes `F`. -/
theorem eval_compileQBF_of_signedCliqueWidth {ι : Type*} [DecidableEq ι]
    (F : QuantifiedCNF ι) (k : ℕ)
    (hcw : HasSignedIncidenceCliqueWidthLe F.matrix k) (σ : ι → Bool) :
    (compileQBF_of_signedCliqueWidth F k hcw).eval σ = F.eval σ := by
  unfold compileQBF_of_signedCliqueWidth
  rw [eval_elimBlocks F.blocks _ σ]
  simp only [QuantifiedCNF.eval_eq]
  refine evalPrefix_congr_cw F.blocks _ _ (fun τ => ?_) σ
  rw [eval_compileSignedCwExprDNNF]
  exact HasSignedIncidenceCliqueWidthLe.eval_eq hcw.choose_spec.2.2.1 hcw.choose_spec.2.2.2 τ

/-- Determinism of **Theorem 12**: `compileQBF_of_signedCliqueWidth` is a d-DNNF. -/
theorem isDeterministic_compileQBF_of_signedCliqueWidth {ι : Type*} [DecidableEq ι]
    (F : QuantifiedCNF ι) (k : ℕ)
    (hcw : HasSignedIncidenceCliqueWidthLe F.matrix k) :
    (compileQBF_of_signedCliqueWidth F k hcw).IsDeterministic :=
  isDeterministic_elimBlocks false F.blocks _
    (isDeterministic_compileSignedCwExprDNNF hcw.choose hcw.choose_spec.1)

/-- Width bound of **Theorem 12**: `width ≤ iterExp (F.alternation + 1) (3 * k)`. -/
theorem width_compileQBF_of_signedCliqueWidth_le {ι : Type*} [DecidableEq ι]
    (F : QuantifiedCNF ι) (k : ℕ) (hwf : F.IsWellFormed)
    (hcw : HasSignedIncidenceCliqueWidthLe F.matrix k) :
    (compileQBF_of_signedCliqueWidth F k hcw).width ≤
      iterExp (F.alternation + 1) (3 * k) := by
  unfold compileQBF_of_signedCliqueWidth
  have h1 := width_elimBlocks_le false F.blocks
    (compileSignedCwExprDNNF hcw.choose hcw.choose_spec.1)
    hwf.innermost_ex (fun h => by cases h)
  have h2 : iterExp F.blocks.length
      (compileSignedCwExprDNNF hcw.choose hcw.choose_spec.1).width ≤
      iterExp F.blocks.length (2 ^ (3 * k)) :=
    iterExp_mono_cw F.blocks.length (width_compileSignedCwExprDNNF_le _ _)
  have h3 : iterExp F.blocks.length (2 ^ (3 * k)) = iterExp (F.alternation + 1) (3 * k) := by
    simpa [QuantifiedCNF.alternation_eq] using iterExp_pow_eq_cw F.blocks.length (3 * k)
  exact h1.trans (h2.trans h3.le)

/-- Variable set bound of **Theorem 12**: all vtree variables are free variables of `F`. -/
theorem vars_compileQBF_of_signedCliqueWidth_subset {ι : Type*} [DecidableEq ι]
    (F : QuantifiedCNF ι) (k : ℕ)
    (hcw : HasSignedIncidenceCliqueWidthLe F.matrix k) :
    (compileQBF_of_signedCliqueWidth F k hcw).vtree.vars ⊆ F.freeVars := by
  unfold compileQBF_of_signedCliqueWidth
  refine (vars_elimBlocks_subset false F.blocks _).trans ?_
  rw [vars_compileSignedCwExprDNNF]
  intro v hv
  rw [Finset.mem_sdiff] at hv
  exact Finset.mem_sdiff.mpr ⟨hcw.choose_spec.2.1 hv.1, hv.2⟩

/-- Non-extendedness of **Theorem 12** whenever the output has at least 2 variables. -/
theorem isNonExtended_compileQBF_of_signedCliqueWidth {ι : Type*} [DecidableEq ι]
    (F : QuantifiedCNF ι) (k : ℕ)
    (hcw : HasSignedIncidenceCliqueWidthLe F.matrix k)
    (h2 : 2 ≤ (compileQBF_of_signedCliqueWidth F k hcw).vtree.vars.card) :
    (compileQBF_of_signedCliqueWidth F k hcw).vtree.IsNonExtended :=
  isNonExtended_elimBlocks false F.blocks _
    (isNonExtended_compileSignedCwExprDNNF _ _) h2

/-- Model counting corollary of **Theorem 12** (analogous to Corollary 11 for signed incidence
cliquewidth): counts the models of `F` over `F.freeVars` via `modelCountOn`. -/
theorem modelCount_compileQBF_of_signedCliqueWidth {ι : Type*} [DecidableEq ι]
    (F : QuantifiedCNF ι) (k : ℕ)
    (hcw : HasSignedIncidenceCliqueWidthLe F.matrix k) :
    (compileQBF_of_signedCliqueWidth F k hcw).modelCountOn F.freeVars =
      (Finset.univ.filter fun α : F.freeVars → Bool =>
        F.eval (fun v => if hv : v ∈ F.freeVars then α ⟨v, hv⟩ else false) = true).card := by
  rw [(compileQBF_of_signedCliqueWidth F k hcw).modelCountOn_eq_card
    (isDeterministic_compileQBF_of_signedCliqueWidth F k hcw)
    (vars_compileQBF_of_signedCliqueWidth_subset F k hcw)]
  congr 1
  ext α
  simp [eval_compileQBF_of_signedCliqueWidth F k hcw]

end Theorem12

end Papers.lipics_stacs_2019_18
