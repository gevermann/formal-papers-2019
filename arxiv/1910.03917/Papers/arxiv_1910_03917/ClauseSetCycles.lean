module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Hetzl, Jannik Vierling, "Clause Set
   Cycles and Induction", arXiv:1910.03917, https://arxiv.org/abs/1910.03917, DOI:
   https://doi.org/10.23638/LMCS-16(4:11)2020 (LMCS 16(4:11), 2020). Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_03917.LogicBridge

/-!
# Clause Set Cycles and $\exists_1$ Induction

This module formalizes Section 2 of *Clause Set Cycles and Induction*
(`DOI: 10.23638/LMCS-16(4:11)2020`, `arXiv:1910.03917`):
many-sorted first-order languages containing a natural-number sort $\mathsf{nat}$ with $\mathsf{0}$
and $\mathsf{s}$, the distinguished parameter variable $\eta$, clauses and clause sets, clause set
cycles, refutation by a clause set cycle, the motivating example (`Example 2.4`), simulation of
clause set cycles with offset $i$ and step $j$ (`Definition 2.5`, `Proposition 2.6`), the induction
theories $I\exists_1(L)$ and $I\mathrm{Open}(L)$ (`Definition 2.7`), unsatisfiability of clause
set cycles in $I\exists_1(L)$ (`Proposition 2.8`), case distinction in $I\exists_1(L)$
(`Lemma 2.9`), and the upper bound theorem that every clause set refuted by a clause set cycle is
refutable in $I\exists_1(L)$ (`Theorem 2.10`).

## Main declarations

- `Papers.arxiv_1910_03917.NatSortLanguage`, `ParamVar`, `iterFunc`, `NatSortLanguage.numeral`:
  many-sorted languages with distinguished sort `nat`, `0`, `s`, parameter `η`, and numerals.
- `Papers.arxiv_1910_03917.Literal`, `Clause`, `ClauseSet`: literals, clauses, and clause sets.
- `Papers.arxiv_1910_03917.IsClauseSetCycle`, `RefutedByClauseSetCycle`: clause set cycles and
  refutation by a clause set cycle.
- `Papers.arxiv_1910_03917.example_refutation_by_clause_set_cycle`: Example 2.4.
- `Papers.arxiv_1910_03917.IsClauseSetCycleWithOffsetStep`,
  `RefutedByClauseSetCycleWithOffsetStep`, `refutedByClauseSetCycle_of_offset_step`: Definition 2.5
  and Proposition 2.6.
- `Papers.arxiv_1910_03917.indAxiom`, `IsSigma1InContext`, `theoryIE1`, `theoryIOpen`:
  structural induction axioms and theories $I\exists_1(L)$ and $I\mathrm{Open}(L)$.
- `Papers.arxiv_1910_03917.clause_set_cycle_unsat_in_IE1`, `ie1_proves_caseDistinction`,
  `refuted_by_clause_set_cycle_provable_in_IE1`: Proposition 2.8, Lemma 2.9, and Theorem 2.10.

## Source correspondence

- Paper: `paper.tex` (`DOI: 10.23638/LMCS-16(4:11)2020`, `arXiv:1910.03917`, updated `2020-11-27`)
- Section 2 (`\label{sec:org353db4f}`, lines 93–315): Definitions 2.1–2.3, Example 2.4,
  Definition 2.5, Proposition
  2.6, Definition 2.7, Proposition 2.8, Lemma 2.9,
  Theorem 2.10.
-/

public section

open FirstOrder FirstOrder.MSLanguage

namespace Papers.arxiv_1910_03917

universe u v w z₁

/-! ### 1. Languages with Sort `nat`, Parameter `η`, and Numerals -/

/-- A multi-sorted language equipped with a distinguished sort `nat` and constructors
`0 : nat` and `s : nat → nat`. -/
structure NatSortLanguage (S : Type w) (L : MSLanguage.{u, v, w} S) : Type (max u w) where
  /-- Sort representing natural numbers. -/
  nat : S
  /-- Zero constant symbol of sort `nat`. -/
  zero : L.Constants nat
  /-- Unary successor function symbol on `nat`. -/
  succ : L.Functions 1 ![nat] nat

/-- Distinguished parameter variable `η` of sort `nat`. -/
inductive ParamVar {S : Type w} (nat : S) : S → Type w
  | eta : ParamVar nat nat

/-- Valuation assigning `a : M nat` to the parameter `η`. -/
def paramVal {S : Type w} {nat : S} {M : S → Type*} (a : M nat) :
    ∀ s, ParamVar nat s → M s
  | _, .eta => a

@[simp] lemma paramVal_eta {S : Type w} {nat : S} {M : S → Type*} (a : M nat) :
    paramVal a nat .eta = a := by
  simp [paramVal]

/-- `n`-fold iteration `f^n(t)` of a unary function symbol `f : L.Functions 1 ![s] s`. -/
def iterFunc {S : Type w} {L : MSLanguage.{u, v, w} S} {α : S → Type z₁} {s : S}
    (f : L.Functions 1 ![s] s) : ℕ → L.MSTerm α s → L.MSTerm α s
  | 0, t => t
  | n + 1, t => .func f (fun i : Fin 1 ↦ match i with | ⟨0, _⟩ => iterFunc f n t)

@[simp] lemma realize_iterFunc {S : Type w} {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}
    {M : S → Type*} [L.MSStructure M] (v : ∀ s, α s → M s) {s : S}
    (f : L.Functions 1 ![s] s) (n : ℕ) (t : L.MSTerm α s) :
    (iterFunc f n t).realize v =
      (fun x ↦ MSStructure.funMap f
        (fun i : Fin 1 ↦ match i with | ⟨0, _⟩ => x))^[n] (t.realize v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterFunc, MSTerm.realize_func, Function.iterate_succ', Function.comp_apply]
    congr 1; funext i; fin_cases i; exact ih

namespace NatSortLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S} (N : NatSortLanguage S L)

/-- Closed term `0` of sort `N.nat`. -/
def zeroTerm {α : S → Type z₁} : L.MSTerm α N.nat := .func N.zero (fun i : Fin 0 ↦ i.elim0)

/-- Successor term `s(t)` of sort `N.nat`. -/
def succTerm {α : S → Type z₁} (t : L.MSTerm α N.nat) : L.MSTerm α N.nat :=
  .func N.succ (fun i : Fin 1 ↦ match i with | ⟨0, _⟩ => t)

/-- Numeral term `s^n(0)` of sort `N.nat`. -/
def numeral {α : S → Type z₁} (n : ℕ) : L.MSTerm α N.nat := iterFunc N.succ n N.zeroTerm

/-- Semantic interpretation of `0` in a structure `M`. -/
def zeroVal {M : S → Type*} [L.MSStructure M] : M N.nat :=
  MSStructure.funMap N.zero (fun i ↦ i.elim0)

/-- Semantic interpretation of `s(a)` in a structure `M`. -/
def succVal {M : S → Type*} [L.MSStructure M] (a : M N.nat) : M N.nat :=
  MSStructure.funMap N.succ (fun i : Fin 1 ↦ match i with | ⟨0, _⟩ => a)

@[simp] lemma realize_zeroTerm {α : S → Type z₁} {M : S → Type*} [L.MSStructure M]
    (v : ∀ s, α s → M s) :
    (N.zeroTerm (α := α)).realize v = N.zeroVal := by
  simp only [zeroTerm, zeroVal, MSTerm.realize_func]
  congr 1; funext i; exact i.elim0

@[simp] lemma realize_succTerm {α : S → Type z₁} {M : S → Type*} [L.MSStructure M]
    (v : ∀ s, α s → M s) (t : L.MSTerm α N.nat) :
    (N.succTerm t).realize v = N.succVal (t.realize v) := by
  simp only [succTerm, succVal, MSTerm.realize_func]
  congr 1; funext i; fin_cases i; rfl

@[simp] lemma realize_numeral {α : S → Type z₁} {M : S → Type*} [L.MSStructure M]
    (v : ∀ s, α s → M s) (n : ℕ) :
    (N.numeral (α := α) n).realize v = (N.succVal)^[n] N.zeroVal := by
  simp only [numeral, realize_iterFunc, realize_zeroTerm]; rfl

/-- Parameter substitution mapping `η` to `u : L.MSTerm α N.nat`. -/
def paramSubst {α : S → Type z₁} (u : L.MSTerm α N.nat) :
    ∀ ⦃s : S⦄, ParamVar N.nat s → L.MSTerm α s
  | _, .eta => u

end NatSortLanguage

/-! ### 2. Bound-Variable Closures, Literals, Clauses, and Clause Sets -/

section Clauses

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

/-- Universal closure `∀ Δ, φ` over a bound-variable prefix `Δ : List S`. -/
def allsNil {α : S → Type z₁} : ∀ {Δ : List S}, L.MSBoundedFormula α Δ → L.MSFormula α
  | [], φ => φ
  | s :: _, φ => allsNil (φ.all s)

lemma allsNil_nil {α : S → Type z₁} (φ : L.MSBoundedFormula α []) :
    allsNil φ = φ := by rw [allsNil]

lemma allsNil_cons {α : S → Type z₁} {s : S} {Δ : List S}
    (φ : L.MSBoundedFormula α (s :: Δ)) :
    allsNil φ = allsNil (φ.all s) := by rw [allsNil]

lemma realize_allsNil {α : S → Type z₁} {M : S → Type*} [L.MSStructure M]
    {v : ∀ s, α s → M s} :
    ∀ {Δ : List S} (φ : L.MSBoundedFormula α Δ),
      (allsNil φ).Realize v ↔ ∀ xs : ∀ ⦃s⦄, BVar Δ s → M s, φ.Realize v xs
  | [], φ =>
    ⟨fun h xs ↦ by rw [BVar.eq_elimNil xs]; exact h, fun h ↦ h BVar.elimNil⟩
  | s :: Δ', φ => by
    simp only [allsNil, realize_allsNil, MSBoundedFormula.realize_all]
    refine ⟨fun h ys ↦ ?_, fun h xs a ↦ h (BVar.cons a xs)⟩
    have hys : ys = BVar.cons (ys BVar.zero) (fun ⦃_⦄ b ↦ ys b.succ) := by
      funext _ b; cases b <;> rfl
    rw [hys]
    exact h (fun ⦃_⦄ b ↦ ys b.succ) (ys BVar.zero)

/-- An `L`-literal in parameter `η` and bound variables `Δ : List S` (Definition 2.1). -/
inductive Literal (N : NatSortLanguage S L) (Δ : List S) : Type (max u v w)
  | posEq {s : S} (t₁ t₂ : L.MSTerm (fun r ↦ ParamVar N.nat r ⊕ BVar Δ r) s) : Literal N Δ
  | negEq {s : S} (t₁ t₂ : L.MSTerm (fun r ↦ ParamVar N.nat r ⊕ BVar Δ r) s) : Literal N Δ
  | posRel {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
      (ts : ∀ i, L.MSTerm (fun r ↦ ParamVar N.nat r ⊕ BVar Δ r) (σ i)) : Literal N Δ
  | negRel {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
      (ts : ∀ i, L.MSTerm (fun r ↦ ParamVar N.nat r ⊕ BVar Δ r) (σ i)) : Literal N Δ

/-- Converts a literal to a quantifier-free `L`-bounded formula. -/
def Literal.toFormula {N : NatSortLanguage S L} {Δ : List S} :
    Literal N Δ → L.MSBoundedFormula (ParamVar N.nat) Δ
  | .posEq t₁ t₂ => .equal t₁ t₂
  | .negEq t₁ t₂ => ∼(.equal t₁ t₂)
  | .posRel R ts => .rel R ts
  | .negRel R ts => ∼(.rel R ts)

lemma Literal.isQF_toFormula {N : NatSortLanguage S L} {Δ : List S} (l : Literal N Δ) :
    l.toFormula.IsQF := by
  cases l <;> rfl

/-- Substitutes a univariate parameter term `u(η)` for `η` inside a literal. -/
def Literal.substParam {N : NatSortLanguage S L} (u : L.MSTerm (ParamVar N.nat) N.nat)
    {Δ : List S} : Literal N Δ → Literal N Δ
  | .posEq t₁ t₂ =>
    .posEq (t₁.subst (fun _ x ↦ x.elim (fun p ↦ (N.paramSubst u p).relabel fun _ ↦ Sum.inl)
        (MSTerm.var ∘ Sum.inr)))
      (t₂.subst (fun _ x ↦ x.elim (fun p ↦ (N.paramSubst u p).relabel fun _ ↦ Sum.inl)
        (MSTerm.var ∘ Sum.inr)))
  | .negEq t₁ t₂ =>
    .negEq (t₁.subst (fun _ x ↦ x.elim (fun p ↦ (N.paramSubst u p).relabel fun _ ↦ Sum.inl)
        (MSTerm.var ∘ Sum.inr)))
      (t₂.subst (fun _ x ↦ x.elim (fun p ↦ (N.paramSubst u p).relabel fun _ ↦ Sum.inl)
        (MSTerm.var ∘ Sum.inr)))
  | .posRel R ts =>
    .posRel R (fun i ↦ (ts i).subst (fun _ x ↦ x.elim
      (fun p ↦ (N.paramSubst u p).relabel fun _ ↦ Sum.inl) (MSTerm.var ∘ Sum.inr)))
  | .negRel R ts =>
    .negRel R (fun i ↦ (ts i).subst (fun _ x ↦ x.elim
      (fun p ↦ (N.paramSubst u p).relabel fun _ ↦ Sum.inl) (MSTerm.var ∘ Sum.inr)))

lemma Literal.toFormula_substParam {N : NatSortLanguage S L}
    (u : L.MSTerm (ParamVar N.nat) N.nat) {Δ : List S} (l : Literal N Δ) :
    (l.substParam u).toFormula = l.toFormula.subst (N.paramSubst u) := by
  cases l <;> rfl

/-- An `L`-clause `∀ Δ, ⋁ᵢ lᵢ` in parameter `η` (Definition 2.1). -/
structure Clause (N : NatSortLanguage S L) : Type (max u v w) where
  /-- Universally quantified bound-variable sorts `Δ`. -/
  vars : List S
  /-- Disjunct literals `l₁, …, lₖ`. -/
  lits : List (Literal N vars)

/-- Formula representation `∀ Δ, ⋁ lits` of a clause. -/
def Clause.toFormula {N : NatSortLanguage S L} (C : Clause N) : L.MSFormula (ParamVar N.nat) :=
  allsNil (MSBoundedFormula.listSup (C.lits.map Literal.toFormula))

/-- Substitutes `u(η)` for `η` in a clause. -/
def Clause.substParam {N : NatSortLanguage S L} (u : L.MSTerm (ParamVar N.nat) N.nat)
    (C : Clause N) : Clause N :=
  ⟨C.vars, C.lits.map (Literal.substParam u)⟩

lemma Clause.realize_substParam {N : NatSortLanguage S L} (u : L.MSTerm (ParamVar N.nat) N.nat)
    (C : Clause N) {M : S → Type*} [L.MSStructure M] (a : M N.nat) :
    (C.substParam u).toFormula.Realize (paramVal a) ↔
      C.toFormula.Realize (paramVal (u.realize (paramVal a))) := by
  simp only [Clause.toFormula, Clause.substParam, realize_allsNil,
    MSBoundedFormula.realize_listSup, List.mem_map, exists_exists_and_eq_and]
  refine forall_congr' fun xs ↦ exists_congr fun l ↦ and_congr_right fun _ ↦ ?_
  rw [Literal.toFormula_substParam, MSBoundedFormula.realize_subst]
  have hv : (fun _ (p : ParamVar N.nat _) ↦ (N.paramSubst u p).realize (paramVal a)) =
      paramVal (u.realize (paramVal a)) := by
    funext _ p; cases p; rfl
  rw [hv]

/-- An `L`-clause set `⋀ᵢ Cᵢ` in parameter `η` (Definition 2.1). -/
abbrev ClauseSet (N : NatSortLanguage S L) : Type (max u v w) := List (Clause N)

/-- Formula representation `⋀ᵢ Cᵢ` of a clause set. -/
def ClauseSet.toFormula {N : NatSortLanguage S L} (R : ClauseSet N) :
    L.MSFormula (ParamVar N.nat) :=
  MSBoundedFormula.listInf (R.map Clause.toFormula)

/-- Substitutes `u(η)` for `η` across all clauses in `R`. -/
def ClauseSet.substParam {N : NatSortLanguage S L} (u : L.MSTerm (ParamVar N.nat) N.nat)
    (R : ClauseSet N) : ClauseSet N :=
  R.map (Clause.substParam u)

lemma ClauseSet.realize_substParam {N : NatSortLanguage S L} (u : L.MSTerm (ParamVar N.nat) N.nat)
    (R : ClauseSet N) {M : S → Type*} [L.MSStructure M] (a : M N.nat) :
    (R.substParam u).toFormula.Realize (paramVal a) ↔
      R.toFormula.Realize (paramVal (u.realize (paramVal a))) := by
  simp only [ClauseSet.toFormula, ClauseSet.substParam, MSFormula.realize_iff,
    MSBoundedFormula.realize_listInf, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun C _ ↦ Clause.realize_substParam u C a

/-! ### 3. Clause Set Cycles, Refutation, and Example 2.4 -/

/-- `S(η)` is an `L`-clause set cycle if `S(s η) ⊨ S(η)` and `S(0) ⊨ ⊥` (Definition 2.2). -/
structure IsClauseSetCycle (N : NatSortLanguage S L) (CSet : ClauseSet N) : Prop where
  /-- Inductive step `S(s η) ⊨ S(η)`. -/
  step : ∀ (M : S → Type (max u v w)) [∀ s, Nonempty (M s)] [L.MSStructure M] (a : M N.nat),
    CSet.toFormula.Realize (paramVal (N.succVal a)) →
    CSet.toFormula.Realize (paramVal a)
  /-- Base inconsistency `S(0) ⊨ ⊥`. -/
  base : ∀ (M : S → Type (max u v w)) [∀ s, Nonempty (M s)] [L.MSStructure M],
    ¬ CSet.toFormula.Realize (paramVal (N.zeroVal (M := M)))

/-- `R(η)` is refuted by a clause set cycle `S(η)` if there exists `n : ℕ` such that
`R(s^n η) ⊨ S(η)` and `R(numeral k) ⊨ ⊥` for all `k < n` (Definition 2.3). -/
def RefutedByClauseSetCycle (N : NatSortLanguage S L) (R : ClauseSet N) : Prop :=
  ∃ (CSet : ClauseSet N) (n : ℕ), IsClauseSetCycle N CSet ∧
    (∀ (M : S → Type (max u v w)) [∀ s, Nonempty (M s)] [L.MSStructure M] (a : M N.nat),
      R.toFormula.Realize (paramVal ((N.succVal)^[n] a)) →
      CSet.toFormula.Realize (paramVal a)) ∧
    (∀ k < n, ∀ (M : S → Type (max u v w)) [∀ s, Nonempty (M s)] [L.MSStructure M],
      ¬ R.toFormula.Realize (paramVal ((N.succVal (M := M))^[k] (N.zeroVal (M := M)))))

/-- Every clause set cycle is trivially refuted by itself with `n = 0`. -/
theorem IsClauseSetCycle.refutedByClauseSetCycle {N : NatSortLanguage S L} {CSet : ClauseSet N}
    (hS : IsClauseSetCycle N CSet) : RefutedByClauseSetCycle N CSet :=
  ⟨CSet, 0, hS, fun _ _ _ _ h ↦ h, fun _ hk ↦ nomatch hk⟩

section Example2_4

/-- Function symbols (`0/0` and `s/1`) of Example 2.4. -/
inductive ExampleFunc : ℕ → Type
  | zero : ExampleFunc 0
  | succ : ExampleFunc 1

/-- Unary predicate symbols (`P/1` and `Q/1`) of Example 2.4. -/
inductive ExampleRel : ℕ → Type
  | predP : ExampleRel 1
  | predQ : ExampleRel 1

/-- Language of Example 2.4 (`0/0`, `s/1`, and unary predicates `P`, `Q` over sort `nat`). -/
abbrev exampleLang : MSLanguage.{0, 0, 0} Unit where
  Functions n _ _ := ExampleFunc n
  Relations n _ := ExampleRel n

/-- `NatSortLanguage` instance for `exampleLang`. -/
def exampleNatLang : NatSortLanguage Unit exampleLang where
  nat := ()
  zero := ExampleFunc.zero
  succ := ExampleFunc.succ

private def exZero {Δ : List Unit} :
    exampleLang.MSTerm (fun r ↦ ParamVar () r ⊕ BVar Δ r) () :=
  exampleNatLang.zeroTerm

private def exSucc {Δ : List Unit}
    (t : exampleLang.MSTerm (fun r ↦ ParamVar () r ⊕ BVar Δ r) ()) :
    exampleLang.MSTerm (fun r ↦ ParamVar () r ⊕ BVar Δ r) () :=
  exampleNatLang.succTerm t

private def exEta {Δ : List Unit} :
    exampleLang.MSTerm (fun r ↦ ParamVar () r ⊕ BVar Δ r) () :=
  .var (.inl .eta)

private def exX0 :
    exampleLang.MSTerm (fun r ↦ ParamVar () r ⊕ BVar [()] r) () :=
  .var (.inr .zero)

/-- Clause set `R(η)` of Example 2.4. -/
def exampleR : ClauseSet exampleNatLang :=
  [ ⟨[], [.posRel ExampleRel.predQ ![exEta] ]⟩,
    ⟨[], [.negRel ExampleRel.predQ ![exZero] ]⟩,
    ⟨[()], [.negRel ExampleRel.predQ ![exSucc exX0], .posRel ExampleRel.predP ![exX0] ]⟩,
    ⟨[], [.negRel ExampleRel.predP ![exZero] ]⟩,
    ⟨[()], [.negRel ExampleRel.predP ![exSucc exX0], .posRel ExampleRel.predP ![exX0] ]⟩ ]

/-- Clause set cycle `S(η)` of Example 2.4: `P(η) ∧ ¬P(0) ∧ ∀ x (P(sx) → P(x))`. -/
def exampleS : ClauseSet exampleNatLang :=
  [ ⟨[], [.posRel ExampleRel.predP ![exEta] ]⟩,
    ⟨[], [.negRel ExampleRel.predP ![exZero] ]⟩,
    ⟨[()], [.negRel ExampleRel.predP ![exSucc exX0], .posRel ExampleRel.predP ![exX0] ]⟩ ]

private lemma exRel_iff {M : Unit → Type*} [exampleLang.MSStructure M]
    (R : exampleLang.Relations 1 ![()])
    {Δ₁ Δ₂ : List Unit} (v₁ v₂ : ∀ s, ParamVar () s → M s)
    (xs₁ : ∀ ⦃s⦄, BVar Δ₁ s → M s) (xs₂ : ∀ ⦃s⦄, BVar Δ₂ s → M s)
    (t₁ : exampleLang.MSTerm (fun r ↦ ParamVar () r ⊕ BVar Δ₁ r) ())
    (t₂ : exampleLang.MSTerm (fun r ↦ ParamVar () r ⊕ BVar Δ₂ r) ())
    (ht : t₁.realize (fun s ↦ Sum.elim (v₁ s) (@xs₁ s)) =
      t₂.realize (fun s ↦ Sum.elim (v₂ s) (@xs₂ s))) :
    (MSBoundedFormula.rel R ![t₁]).Realize v₁ xs₁ ↔
      (MSBoundedFormula.rel R ![t₂]).Realize v₂ xs₂ := by
  have hfun : (fun i : Fin 1 ↦ (![t₁] i).realize (fun s ↦ Sum.elim (v₁ s) (@xs₁ s))) =
      (fun i : Fin 1 ↦ (![t₂] i).realize (fun s ↦ Sum.elim (v₂ s) (@xs₂ s))) := by
    funext i; fin_cases i; exact ht
  exact iff_of_eq (congrArg (· ∈ MSStructure.relMap (L := exampleLang) R) hfun)

/-- `exampleS` is a clause set cycle (`Example 2.4`). -/
theorem isClauseSetCycle_exampleS : IsClauseSetCycle exampleNatLang exampleS where
  step M _ _ a h := by
    simp only [exampleS, ClauseSet.toFormula, Clause.toFormula, Literal.toFormula, allsNil,
      MSFormula.realize_iff, MSBoundedFormula.realize_listInf, MSBoundedFormula.realize_listSup,
      MSBoundedFormula.realize_not, MSBoundedFormula.realize_all, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp] at h ⊢
    rcases h with ⟨⟨_, rfl, hPsa⟩, ⟨_, rfl, hP0⟩, hStep⟩
    refine ⟨⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩, fun y ↦ ?_⟩
    · rcases hStep a with hNot | ⟨_, rfl, hPa⟩
      · exfalso; apply hNot
        exact (exRel_iff _ _ _ _ _ _ _ (by simp [exSucc, exX0, exEta])).mpr hPsa
      · exact (exRel_iff _ _ _ _ _ _ _ (by simp [exX0, exEta])).mp hPa
    · exact fun h0 ↦ hP0 ((exRel_iff _ _ _ _ _ _ _ (by simp [exZero])).mpr h0)
    · rcases hStep y with hNot | ⟨_, rfl, hPy⟩
      · exact Or.inl fun h1 ↦ hNot ((exRel_iff _ _ _ _ _ _ _ (by simp [exSucc, exX0])).mpr h1)
      · exact Or.inr ⟨_, rfl, (exRel_iff _ _ _ _ _ _ _ (by simp [exX0])).mp hPy⟩
  base M _ _ h := by
    simp only [exampleS, ClauseSet.toFormula, Clause.toFormula, Literal.toFormula, allsNil,
      MSFormula.realize_iff, MSBoundedFormula.realize_listInf, MSBoundedFormula.realize_listSup,
      MSBoundedFormula.realize_not, MSBoundedFormula.realize_all, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp] at h
    rcases h with ⟨⟨_, rfl, hP0⟩, ⟨_, rfl, hNotP0⟩, _⟩
    exact hNotP0 ((exRel_iff _ _ _ _ _ _ _ (by simp [exEta, exZero])).mp hP0)

/-- **Example 2.4**: `exampleR` is refuted by
the clause set cycle `exampleS` with `n = 1`. -/
theorem example_refutation_by_clause_set_cycle :
    RefutedByClauseSetCycle exampleNatLang exampleR := by
  refine ⟨exampleS, 1, isClauseSetCycle_exampleS, ?_, ?_⟩
  · intro M _ _ a h
    simp only [exampleR, exampleS, ClauseSet.toFormula, Clause.toFormula, Literal.toFormula,
      allsNil, MSFormula.realize_iff, MSBoundedFormula.realize_listInf,
      MSBoundedFormula.realize_listSup, MSBoundedFormula.realize_not,
      MSBoundedFormula.realize_all, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp] at h ⊢
    rcases h with ⟨⟨_, rfl, hQsa⟩, _, hQP, ⟨_, rfl, hP0⟩, hPP⟩
    refine ⟨⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩, fun y ↦ ?_⟩
    · rcases hQP a with hNot | ⟨_, rfl, hPa⟩
      · exfalso; apply hNot
        exact (exRel_iff _ _ _ _ _ _ _ (by simp [exSucc, exX0, exEta])).mpr hQsa
      · exact (exRel_iff _ _ _ _ _ _ _ (by simp [exX0, exEta])).mp hPa
    · exact fun h0 ↦ hP0 ((exRel_iff _ _ _ _ _ _ _ (by simp [exZero])).mpr h0)
    · rcases hPP y with hNot | ⟨_, rfl, hPy⟩
      · exact Or.inl fun h1 ↦ hNot ((exRel_iff _ _ _ _ _ _ _ (by simp [exSucc, exX0])).mpr h1)
      · exact Or.inr ⟨_, rfl, (exRel_iff _ _ _ _ _ _ _ (by simp [exX0])).mp hPy⟩
  · intro k hk M _ _ h
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    simp only [exampleR, ClauseSet.toFormula, Clause.toFormula, Literal.toFormula, allsNil,
      MSFormula.realize_iff, MSBoundedFormula.realize_listInf, MSBoundedFormula.realize_listSup,
      MSBoundedFormula.realize_not, MSBoundedFormula.realize_all, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp] at h
    rcases h with ⟨⟨_, rfl, hQ0⟩, ⟨_, rfl, hNotQ0⟩, _⟩
    exact hNotQ0 ((exRel_iff _ _ _ _ _ _ _ (by simp [exEta, exZero])).mp hQ0)

end Example2_4

/-! ### 4. Clause Set Cycles with Offset and Step (Definition 2.5 and Proposition 2.6) -/

/-- `S(η)` is a clause set cycle with offset `i` and step `j ≥ 1` (Definition 2.5). -/
structure IsClauseSetCycleWithOffsetStep (N : NatSortLanguage S L) (CSet : ClauseSet N)
    (i j : ℕ) : Prop where
  stepPos : 1 ≤ j
  base : ∀ k < j, ∀ (M : S → Type (max u v w)) [∀ s, Nonempty (M s)] [L.MSStructure M],
    ¬ CSet.toFormula.Realize (paramVal ((N.succVal (M := M))^[k + i] (N.zeroVal (M := M))))
  step : ∀ (M : S → Type (max u v w)) [∀ s, Nonempty (M s)] [L.MSStructure M] (a : M N.nat),
    CSet.toFormula.Realize (paramVal ((N.succVal)^[i + j] a)) →
    CSet.toFormula.Realize (paramVal ((N.succVal)^[i] a))

/-- `R(η)` is refuted by a clause set cycle `S(η)` with offset `i` and step `j` (Definition 2.5).
-/
def RefutedByClauseSetCycleWithOffsetStep (N : NatSortLanguage S L) (R : ClauseSet N) : Prop :=
  ∃ (CSet : ClauseSet N) (i j n : ℕ), IsClauseSetCycleWithOffsetStep N CSet i j ∧
    (∀ k < n, ∀ (M : S → Type (max u v w)) [∀ s, Nonempty (M s)] [L.MSStructure M],
      ¬ R.toFormula.Realize (paramVal ((N.succVal (M := M))^[k] (N.zeroVal (M := M))))) ∧
    (∀ (M : S → Type (max u v w)) [∀ s, Nonempty (M s)] [L.MSStructure M] (a : M N.nat),
      R.toFormula.Realize (paramVal ((N.succVal)^[n] a)) →
      CSet.toFormula.Realize (paramVal ((N.succVal)^[i] a)))

private def bvarAppendLeft : ∀ {Δ₁ Δ₂ : List S} {s : S}, BVar Δ₁ s → BVar (Δ₁ ++ Δ₂) s
  | _ :: _, _, _, .zero => .zero
  | _ :: _, _, _, .succ v => .succ (bvarAppendLeft v)

private def bvarAppendRight : ∀ (Δ₁ : List S) {Δ₂ : List S} {s : S}, BVar Δ₂ s → BVar (Δ₁ ++ Δ₂) s
  | [], _, _, v => v
  | _ :: Δ₁, _, _, v => .succ (bvarAppendRight Δ₁ v)

private def Literal.weakenLeft {N : NatSortLanguage S L} {Δ₁ : List S} (Δ₂ : List S) :
    Literal N Δ₁ → Literal N (Δ₁ ++ Δ₂)
  | .posEq t₁ t₂ =>
    .posEq (t₁.relabel fun _ ↦ Sum.map id bvarAppendLeft)
      (t₂.relabel fun _ ↦ Sum.map id bvarAppendLeft)
  | .negEq t₁ t₂ =>
    .negEq (t₁.relabel fun _ ↦ Sum.map id bvarAppendLeft)
      (t₂.relabel fun _ ↦ Sum.map id bvarAppendLeft)
  | .posRel R ts => .posRel R (fun i ↦ (ts i).relabel fun _ ↦ Sum.map id bvarAppendLeft)
  | .negRel R ts => .negRel R (fun i ↦ (ts i).relabel fun _ ↦ Sum.map id bvarAppendLeft)

private def Literal.weakenRight {N : NatSortLanguage S L} (Δ₁ : List S) {Δ₂ : List S} :
    Literal N Δ₂ → Literal N (Δ₁ ++ Δ₂)
  | .posEq t₁ t₂ =>
    .posEq (t₁.relabel fun _ ↦ Sum.map id (bvarAppendRight Δ₁))
      (t₂.relabel fun _ ↦ Sum.map id (bvarAppendRight Δ₁))
  | .negEq t₁ t₂ =>
    .negEq (t₁.relabel fun _ ↦ Sum.map id (bvarAppendRight Δ₁))
      (t₂.relabel fun _ ↦ Sum.map id (bvarAppendRight Δ₁))
  | .posRel R ts => .posRel R (fun i ↦ (ts i).relabel fun _ ↦ Sum.map id (bvarAppendRight Δ₁))
  | .negRel R ts => .negRel R (fun i ↦ (ts i).relabel fun _ ↦ Sum.map id (bvarAppendRight Δ₁))

private lemma Literal.realize_weakenLeft {N : NatSortLanguage S L} {Δ₁ Δ₂ : List S}
    {M : S → Type*} [L.MSStructure M] (a : M N.nat)
    (xs : ∀ ⦃s⦄, BVar (Δ₁ ++ Δ₂) s → M s) (l : Literal N Δ₁) :
    (l.weakenLeft Δ₂).toFormula.Realize (paramVal a) xs ↔
      l.toFormula.Realize (paramVal a) (fun ⦃_⦄ v ↦ xs (bvarAppendLeft v)) := by
  have ht : ∀ {s} (t : L.MSTerm (fun r ↦ ParamVar N.nat r ⊕ BVar Δ₁ r) s),
      (t.relabel (fun _ ↦ Sum.map id bvarAppendLeft)).realize
        (fun r ↦ Sum.elim (paramVal a r) (@xs r)) =
      t.realize (fun r ↦ Sum.elim (paramVal a r) (fun v ↦ xs (bvarAppendLeft v))) := by
    intro _ t; simp only [MSTerm.realize_relabel]; congr 1; funext _ x; cases x <;> rfl
  cases l <;> simp [Literal.weakenLeft, Literal.toFormula, ht]

private lemma Literal.realize_weakenRight {N : NatSortLanguage S L} {Δ₁ Δ₂ : List S}
    {M : S → Type*} [L.MSStructure M] (a : M N.nat)
    (xs : ∀ ⦃s⦄, BVar (Δ₁ ++ Δ₂) s → M s) (l : Literal N Δ₂) :
    (l.weakenRight Δ₁).toFormula.Realize (paramVal a) xs ↔
      l.toFormula.Realize (paramVal a) (fun ⦃_⦄ v ↦ xs (bvarAppendRight Δ₁ v)) := by
  have ht : ∀ {s} (t : L.MSTerm (fun r ↦ ParamVar N.nat r ⊕ BVar Δ₂ r) s),
      (t.relabel (fun _ ↦ Sum.map id (bvarAppendRight Δ₁))).realize
        (fun r ↦ Sum.elim (paramVal a r) (@xs r)) =
      t.realize (fun r ↦ Sum.elim (paramVal a r) (fun v ↦ xs (bvarAppendRight Δ₁ v))) := by
    intro _ t; simp only [MSTerm.realize_relabel]; congr 1; funext _ x; cases x <;> rfl
  cases l <;> simp [Literal.weakenRight, Literal.toFormula, ht]

private def Clause.orClause {N : NatSortLanguage S L} (C₁ C₂ : Clause N) : Clause N :=
  ⟨C₁.vars ++ C₂.vars,
    C₁.lits.map (Literal.weakenLeft C₂.vars) ++ C₂.lits.map (Literal.weakenRight C₁.vars)⟩

private def bvarSplit {M : S → Type*} :
    ∀ {Δ₁ Δ₂ : List S}, (∀ ⦃s⦄, BVar Δ₁ s → M s) → (∀ ⦃s⦄, BVar Δ₂ s → M s) →
      ∀ ⦃s : S⦄, BVar (Δ₁ ++ Δ₂) s → M s
  | [], _, _, xs₂, _, v => xs₂ v
  | _ :: _, _, xs₁, _, _, .zero => xs₁ .zero
  | _ :: _, _, xs₁, xs₂, _, .succ v => bvarSplit (fun ⦃_⦄ u ↦ xs₁ u.succ) xs₂ v

private lemma bvarSplit_left {M : S → Type*} :
    ∀ {Δ₁ Δ₂ : List S} (xs₁ : ∀ ⦃s⦄, BVar Δ₁ s → M s) (xs₂ : ∀ ⦃s⦄, BVar Δ₂ s → M s)
      {s : S} (v : BVar Δ₁ s), bvarSplit xs₁ xs₂ (bvarAppendLeft v) = xs₁ v
  | _ :: _, _, _, _, _, .zero => rfl
  | _ :: _, _, xs₁, xs₂, _, .succ v => bvarSplit_left (fun ⦃_⦄ u ↦ xs₁ u.succ) xs₂ v

private lemma bvarSplit_right {M : S → Type*} :
    ∀ {Δ₁ Δ₂ : List S} (xs₁ : ∀ ⦃s⦄, BVar Δ₁ s → M s) (xs₂ : ∀ ⦃s⦄, BVar Δ₂ s → M s)
      {s : S} (v : BVar Δ₂ s), bvarSplit xs₁ xs₂ (bvarAppendRight Δ₁ v) = xs₂ v
  | [], _, _, _, _, _ => rfl
  | _ :: _, _, xs₁, xs₂, _, v => bvarSplit_right (fun ⦃_⦄ u ↦ xs₁ u.succ) xs₂ v

private lemma Clause.realize_orClause {N : NatSortLanguage S L} (C₁ C₂ : Clause N)
    {M : S → Type*} [L.MSStructure M] (a : M N.nat) :
    (C₁.orClause C₂).toFormula.Realize (paramVal a) ↔
      C₁.toFormula.Realize (paramVal a) ∨ C₂.toFormula.Realize (paramVal a) := by
  simp only [Clause.toFormula, Clause.orClause, realize_allsNil,
    MSBoundedFormula.realize_listSup, List.map_append, List.mem_append, List.mem_map]
  constructor
  · intro h
    by_cases h₁ : ∀ xs₁ : ∀ ⦃s⦄, BVar C₁.vars s → M s,
        ∃ l ∈ C₁.lits, l.toFormula.Realize (paramVal a) xs₁
    · exact Or.inl (by
        intro xs₁
        obtain ⟨l, hl, hsat⟩ := h₁ xs₁
        exact ⟨l.toFormula, ⟨l, hl, rfl⟩, hsat⟩)
    · push Not at h₁
      obtain ⟨xs₁, hxs₁⟩ := h₁
      refine Or.inr fun xs₂ ↦ ?_
      obtain ⟨φ, (⟨_, ⟨l, hl, rfl⟩, rfl⟩ | ⟨_, ⟨l, hl, rfl⟩, rfl⟩), hsat⟩ :=
        h (bvarSplit xs₁ xs₂)
      · rw [Literal.realize_weakenLeft] at hsat
        have hleft : (fun ⦃_⦄ v ↦ bvarSplit xs₁ xs₂ (bvarAppendLeft v)) = xs₁ :=
          funext fun _ ↦ funext fun v ↦ bvarSplit_left xs₁ xs₂ v
        rw [hleft] at hsat
        exact False.elim (hxs₁ l hl hsat)
      · rw [Literal.realize_weakenRight] at hsat
        have hright : (fun ⦃_⦄ v ↦ bvarSplit xs₁ xs₂ (bvarAppendRight C₁.vars v)) = xs₂ :=
          funext fun _ ↦ funext fun v ↦ bvarSplit_right xs₁ xs₂ v
        rw [hright] at hsat
        exact ⟨l.toFormula, ⟨l, hl, rfl⟩, hsat⟩
  · rintro (h₁ | h₂) xs
    · obtain ⟨_, ⟨l, hl, rfl⟩, hsat⟩ := h₁ (fun ⦃_⦄ v ↦ xs (bvarAppendLeft v))
      exact ⟨(l.weakenLeft C₂.vars).toFormula, Or.inl ⟨_, ⟨l, hl, rfl⟩, rfl⟩,
        (Literal.realize_weakenLeft a xs l).mpr hsat⟩
    · obtain ⟨_, ⟨l, hl, rfl⟩, hsat⟩ := h₂ (fun ⦃_⦄ v ↦ xs (bvarAppendRight C₁.vars v))
      exact ⟨(l.weakenRight C₁.vars).toFormula, Or.inr ⟨_, ⟨l, hl, rfl⟩, rfl⟩,
        (Literal.realize_weakenRight a xs l).mpr hsat⟩

/-- Disjunction of two clause sets distributed into conjunctive normal form as a single clause set.
-/
def ClauseSet.orClauseSet {N : NatSortLanguage S L} (R₁ R₂ : ClauseSet N) : ClauseSet N :=
  R₁.flatMap fun C₁ ↦ R₂.map fun C₂ ↦ C₁.orClause C₂

lemma ClauseSet.realize_orClauseSet {N : NatSortLanguage S L} (R₁ R₂ : ClauseSet N)
    {M : S → Type*} [L.MSStructure M] (a : M N.nat) :
    (R₁.orClauseSet R₂).toFormula.Realize (paramVal a) ↔
      R₁.toFormula.Realize (paramVal a) ∨ R₂.toFormula.Realize (paramVal a) := by
  simp only [ClauseSet.toFormula, ClauseSet.orClauseSet, MSFormula.realize_iff,
    MSBoundedFormula.realize_listInf]
  constructor
  · intro h
    by_cases h₁ : ∀ C₁ ∈ R₁, C₁.toFormula.Realize (paramVal a)
    · refine Or.inl fun φ hφ ↦ ?_
      rcases List.mem_map.mp hφ with ⟨C₁, hC₁, rfl⟩
      exact h₁ C₁ hC₁
    · push Not at h₁
      obtain ⟨C₁, hC₁, hNotC₁⟩ := h₁
      refine Or.inr fun φ hφ ↦ ?_
      rcases List.mem_map.mp hφ with ⟨C₂, hC₂, rfl⟩
      have hmem : (C₁.orClause C₂).toFormula ∈
          (R₁.flatMap fun C₁ ↦ R₂.map fun C₂ ↦ C₁.orClause C₂).map Clause.toFormula :=
        List.mem_map.mpr ⟨C₁.orClause C₂,
          List.mem_flatMap.mpr ⟨C₁, hC₁, List.mem_map.mpr ⟨C₂, hC₂, rfl⟩⟩, rfl⟩
      exact ((C₁.realize_orClause C₂ a).mp (h _ hmem)).resolve_left hNotC₁
  · rintro (h₁ | h₂) φ hφ
    · rcases List.mem_map.mp hφ with ⟨C, hC, rfl⟩
      rcases List.mem_flatMap.mp hC with ⟨C₁, hC₁, hC₂'⟩
      rcases List.mem_map.mp hC₂' with ⟨C₂, _, rfl⟩
      exact (C₁.realize_orClause C₂ a).mpr (Or.inl (h₁ _ (List.mem_map.mpr ⟨C₁, hC₁, rfl⟩)))
    · rcases List.mem_map.mp hφ with ⟨C, hC, rfl⟩
      rcases List.mem_flatMap.mp hC with ⟨C₁, _, hC₂'⟩
      rcases List.mem_map.mp hC₂' with ⟨C₂, hC₂, rfl⟩
      exact (C₁.realize_orClause C₂ a).mpr (Or.inr (h₂ _ (List.mem_map.mpr ⟨C₂, hC₂, rfl⟩)))

/-- CNF disjunction of a list of clause sets. -/
def cnfDisj {N : NatSortLanguage S L} : List (ClauseSet N) → ClauseSet N
  | [] => [⟨[], []⟩]
  | R :: Rs => R.orClauseSet (cnfDisj Rs)

lemma realize_cnfDisj {N : NatSortLanguage S L} (Rs : List (ClauseSet N))
    {M : S → Type*} [L.MSStructure M] (a : M N.nat) :
    (cnfDisj Rs).toFormula.Realize (paramVal a) ↔
      ∃ R ∈ Rs, R.toFormula.Realize (paramVal a) := by
  induction Rs with
  | nil =>
    simp [cnfDisj, ClauseSet.toFormula, Clause.toFormula, MSFormula.realize_iff, allsNil]
  | cons R Rs ih =>
    simp only [cnfDisj, ClauseSet.realize_orClauseSet, ih, List.mem_cons, exists_eq_or_imp]

/-- **Proposition 2.6**: clause set cycles simulate clause set cycles with
offset `i` and step `j`. -/
theorem refutedByClauseSetCycle_of_offset_step {N : NatSortLanguage S L} {R : ClauseSet N}
    (h : RefutedByClauseSetCycleWithOffsetStep N R) :
    RefutedByClauseSetCycle N R := by
  obtain ⟨CSet, i, j, n, hCyc, hBaseR, hStepR⟩ := h
  let T : ClauseSet N := CSet.substParam (iterFunc N.succ i (.var .eta))
  let U : ClauseSet N :=
    cnfDisj ((List.range j).map fun l ↦ T.substParam (iterFunc N.succ l (.var .eta)))
  have hT : ∀ (M : S → Type (max u v w)) [∀ s, Nonempty (M s)] [L.MSStructure M] (a : M N.nat),
      T.toFormula.Realize (paramVal a) ↔
        CSet.toFormula.Realize (paramVal ((N.succVal)^[i] a)) := by
    intro M _ _ a
    dsimp only [T]
    rw [ClauseSet.realize_substParam, realize_iterFunc]
    rfl
  have hU : ∀ (M : S → Type (max u v w)) [∀ s, Nonempty (M s)] [L.MSStructure M] (a : M N.nat),
      U.toFormula.Realize (paramVal a) ↔
        ∃ l < j, T.toFormula.Realize (paramVal ((N.succVal)^[l] a)) := by
    intro M _ _ a
    simp only [U, realize_cnfDisj, List.mem_map, List.mem_range, exists_exists_and_eq_and]
    refine exists_congr fun l ↦ and_congr_right fun _ ↦ ?_
    rw [ClauseSet.realize_substParam, realize_iterFunc]
    rfl
  have hUCyc : IsClauseSetCycle N U := by
    refine ⟨?_, ?_⟩
    · intro M _ _ a hUa
      rw [hU] at hUa ⊢
      obtain ⟨l, hl, hTl⟩ := hUa
      by_cases hlt : l + 1 < j
      · refine ⟨l + 1, hlt, ?_⟩
        convert hTl using 2
        rw [Function.iterate_succ_apply]
      · have hlj : l + 1 = j := by omega
        refine ⟨0, hCyc.stepPos, ?_⟩
        rw [hT] at hTl ⊢
        rw [Function.iterate_zero_apply]
        apply hCyc.step M a
        rw [← hlj, Nat.add_comm i (l + 1), Function.iterate_add_apply]
        convert hTl using 2
        rw [← Function.iterate_add_apply, Nat.add_comm (l + 1) i,
          Function.iterate_add_apply, Function.iterate_succ_apply]
    · intro M _ _ hU0
      rw [hU] at hU0
      obtain ⟨l, hl, hTl⟩ := hU0
      rw [hT] at hTl
      apply hCyc.base l hl M
      convert hTl using 2
      rw [Nat.add_comm l i, Function.iterate_add_apply]
  refine ⟨U, n, hUCyc, ?_, hBaseR⟩
  intro M _ _ a hRa
  rw [hU]
  refine ⟨0, hCyc.stepPos, ?_⟩
  rw [hT, Function.iterate_zero_apply]
  exact hStepR M a hRa

/-! ### 5. Structural Induction, $I\exists_1(L)$, and Upper Bound
(`Proposition 2.8`–`Theorem 2.10`) -/

private def substHeadZeroMap (N : NatSortLanguage S L) {Δ : List S} :
    ∀ (Γ : List S) ⦃s : S⦄, Empty ⊕ BVar (Γ ++ N.nat :: Δ) s →
      L.MSTerm (fun r ↦ Empty ⊕ BVar (Γ ++ Δ) r) s
  | [], _, .inl e => e.elim
  | [], _, .inr .zero => N.zeroTerm
  | [], _, .inr (.succ v) => .var (.inr v)
  | _ :: _, _, .inl e => e.elim
  | _ :: _, _, .inr .zero => .var (.inr .zero)
  | _ :: Γ, _, .inr (.succ v) =>
    (substHeadZeroMap N Γ (.inr v)).relabel fun _ x ↦ x.elim (fun e ↦ e.elim)
      (fun u ↦ .inr (.succ u))

@[simp] private lemma substHeadZeroMap_nil_zero (N : NatSortLanguage S L) {Δ : List S} :
    substHeadZeroMap N (Δ := Δ) [] (.inr .zero) = N.zeroTerm := rfl

@[simp] private lemma substHeadZeroMap_nil_succ (N : NatSortLanguage S L) {Δ : List S}
    {s : S} (v : BVar Δ s) :
    substHeadZeroMap N (Δ := Δ) [] (.inr (.succ v)) = .var (.inr v) := rfl

@[simp] private lemma substHeadZeroMap_cons_succ (N : NatSortLanguage S L) {Δ : List S}
    (s₀ : S) (Γ : List S) {s : S} (v : BVar (Γ ++ N.nat :: Δ) s) :
    substHeadZeroMap N (Δ := Δ) (s₀ :: Γ) (.inr (.succ v)) =
      (substHeadZeroMap N Γ (.inr v)).relabel fun _ x ↦ x.elim (fun e ↦ e.elim)
        (fun u ↦ .inr (.succ u)) := rfl

/-- Substitutes `0` for the head variable of sort `N.nat` in context `N.nat :: Δ`. -/
def substHeadZero (N : NatSortLanguage S L) {Δ : List S} :
    ∀ {Γ : List S}, L.MSBoundedFormula (fun _ ↦ Empty) (Γ ++ N.nat :: Δ) →
      L.MSBoundedFormula (fun _ ↦ Empty) (Γ ++ Δ)
  | _, .falsum => .falsum
  | Γ, .equal t₁ t₂ =>
    .equal (t₁.subst (substHeadZeroMap N Γ)) (t₂.subst (substHeadZeroMap N Γ))
  | Γ, .rel R ts => .rel R (fun i ↦ (ts i).subst (substHeadZeroMap N Γ))
  | _, .imp φ₁ φ₂ => (substHeadZero N φ₁).imp (substHeadZero N φ₂)
  | Γ, .all s φ => (substHeadZero N (Γ := s :: Γ) φ).all s

private def substHeadSuccMap (N : NatSortLanguage S L) {Δ : List S} :
    ∀ (Γ : List S) ⦃s : S⦄, Empty ⊕ BVar (Γ ++ N.nat :: Δ) s →
      L.MSTerm (fun r ↦ Empty ⊕ BVar (Γ ++ N.nat :: Δ) r) s
  | [], _, .inl e => e.elim
  | [], _, .inr .zero => N.succTerm (.var (.inr .zero))
  | [], _, .inr (.succ v) => .var (.inr (.succ v))
  | _ :: _, _, .inl e => e.elim
  | _ :: _, _, .inr .zero => .var (.inr .zero)
  | _ :: Γ, _, .inr (.succ v) =>
    (substHeadSuccMap N Γ (.inr v)).relabel fun _ x ↦ x.elim (fun e ↦ e.elim)
      (fun u ↦ .inr (.succ u))

@[simp] private lemma substHeadSuccMap_nil_zero (N : NatSortLanguage S L) {Δ : List S} :
    substHeadSuccMap N (Δ := Δ) [] (.inr .zero) = N.succTerm (.var (.inr .zero)) := rfl

@[simp] private lemma substHeadSuccMap_nil_succ (N : NatSortLanguage S L) {Δ : List S}
    {s : S} (v : BVar Δ s) :
    substHeadSuccMap N (Δ := Δ) [] (.inr (.succ v)) = .var (.inr (.succ v)) := rfl

@[simp] private lemma substHeadSuccMap_cons_succ (N : NatSortLanguage S L) {Δ : List S}
    (s₀ : S) (Γ : List S) {s : S} (v : BVar (Γ ++ N.nat :: Δ) s) :
    substHeadSuccMap N (Δ := Δ) (s₀ :: Γ) (.inr (.succ v)) =
      (substHeadSuccMap N Γ (.inr v)).relabel fun _ x ↦ x.elim (fun e ↦ e.elim)
        (fun u ↦ .inr (.succ u)) := rfl

/-- Substitutes `s(x)` for the head variable `x` of sort `N.nat` in context `N.nat :: Δ`. -/
def substHeadSucc (N : NatSortLanguage S L) {Δ : List S} :
    ∀ {Γ : List S}, L.MSBoundedFormula (fun _ ↦ Empty) (Γ ++ N.nat :: Δ) →
      L.MSBoundedFormula (fun _ ↦ Empty) (Γ ++ N.nat :: Δ)
  | _, .falsum => .falsum
  | Γ, .equal t₁ t₂ =>
    .equal (t₁.subst (substHeadSuccMap N Γ)) (t₂.subst (substHeadSuccMap N Γ))
  | Γ, .rel R ts => .rel R (fun i ↦ (ts i).subst (substHeadSuccMap N Γ))
  | _, .imp φ₁ φ₂ => (substHeadSucc N φ₁).imp (substHeadSucc N φ₂)
  | Γ, .all s φ => (substHeadSucc N (Γ := s :: Γ) φ).all s

private def bvarPrependZero {M : S → Type*} [L.MSStructure M] (N : NatSortLanguage S L)
    {Δ : List S} :
    ∀ (Γ : List S), (∀ ⦃s⦄, BVar (Γ ++ Δ) s → M s) → ∀ ⦃s⦄, BVar (Γ ++ N.nat :: Δ) s → M s
  | [], _, _, .zero => N.zeroVal
  | [], ys, _, .succ v => ys v
  | _ :: _, ys, _, .zero => ys .zero
  | _ :: Γ, ys, _, .succ v => bvarPrependZero N Γ (fun ⦃_⦄ u ↦ ys u.succ) v

private lemma realize_substHeadZero {M : S → Type*} [L.MSStructure M] (N : NatSortLanguage S L)
    {Δ : List S} :
    ∀ {Γ : List S} (φ : L.MSBoundedFormula (fun _ ↦ Empty) (Γ ++ N.nat :: Δ))
      (ys : ∀ ⦃s⦄, BVar (Γ ++ Δ) s → M s),
      (substHeadZero N φ).Realize (fun _ ↦ Empty.elim) ys ↔
        φ.Realize (fun _ ↦ Empty.elim) (bvarPrependZero N Γ ys) := by
  have ht : ∀ (Γ : List S) (ys : ∀ ⦃s⦄, BVar (Γ ++ Δ) s → M s) {s}
      (t : L.MSTerm (fun r ↦ Empty ⊕ BVar (Γ ++ N.nat :: Δ) r) s),
      (t.subst (substHeadZeroMap N Γ)).realize
        (fun r ↦ Sum.elim Empty.elim (@ys r)) =
      t.realize (fun r ↦ Sum.elim Empty.elim (@bvarPrependZero _ _ M _ N Δ Γ ys r)) := by
    intro Γ ys _ t
    induction t with
    | var x =>
      rcases x with e | v
      · exact e.elim
      · induction Γ with
        | nil =>
          cases v with
          | zero =>
            simp only [MSTerm.realize_subst, MSTerm.realize_var, Sum.elim_inr,
              substHeadZeroMap, bvarPrependZero, NatSortLanguage.realize_zeroTerm]
          | succ v' =>
            simp only [MSTerm.realize_subst, MSTerm.realize_var, Sum.elim_inr,
              substHeadZeroMap, bvarPrependZero]
        | cons _ Γ ih =>
          cases v with
          | zero => rfl
          | succ v' =>
            have hih := ih (fun ⦃_⦄ u ↦ ys u.succ) v'
            simp only [MSTerm.realize_subst, MSTerm.realize_var, Sum.elim_inr,
              substHeadZeroMap_cons_succ, bvarPrependZero, MSTerm.realize_relabel] at hih ⊢
            rw [← hih]
            congr 1; funext _ y; rcases y with e | u <;> [exact e.elim; rfl]
    | func f ts ih =>
      simp only [MSTerm.realize_subst, MSTerm.realize_func]
      congr 1; funext i; rw [← MSTerm.realize_subst]; exact ih i
  suffices hgen : ∀ (Γ' : List S) (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ')
      (Γ : List S) (hΓ : Γ' = Γ ++ N.nat :: Δ) (ys : ∀ ⦃s⦄, BVar (Γ ++ Δ) s → M s),
      (substHeadZero N (hΓ ▸ φ)).Realize (fun _ ↦ Empty.elim) ys ↔
        (hΓ ▸ φ).Realize (fun _ ↦ Empty.elim) (bvarPrependZero N Γ ys) from
    fun {Γ} φ ys ↦ hgen (Γ ++ N.nat :: Δ) φ Γ rfl ys
  intro Γ' φ
  induction φ with
  | falsum => intro Γ hΓ _; subst hΓ; simp [substHeadZero]; rfl
  | equal t₁ t₂ =>
    intro Γ hΓ ys; subst hΓ
    simp only [substHeadZero, MSBoundedFormula.realize_equal, ht]
  | rel R ts =>
    intro Γ hΓ ys; subst hΓ
    simp only [substHeadZero, MSBoundedFormula.realize_rel, ht]
  | imp _ _ ih₁ ih₂ =>
    intro Γ hΓ ys; subst hΓ
    simp only [substHeadZero, MSBoundedFormula.realize_imp, ih₁ Γ rfl ys, ih₂ Γ rfl ys]
  | all s₀ θ ih =>
    intro Γ hΓ ys; subst hΓ
    simp only [substHeadZero, MSBoundedFormula.realize_all]
    refine forall_congr' fun a ↦ ?_
    rw [ih (s₀ :: Γ) rfl (BVar.cons a ys)]
    refine iff_of_eq (congrArg (MSBoundedFormula.Realize θ (fun _ ↦ Empty.elim)) ?_)
    funext _ v; cases v <;> rfl

private def bvarPrependSucc {M : S → Type*} [L.MSStructure M] (N : NatSortLanguage S L)
    {Δ : List S} (a₀ : M N.nat) (zs : ∀ ⦃s⦄, BVar Δ s → M s) :
    ∀ (Γ : List S), (∀ ⦃s⦄, BVar (Γ ++ N.nat :: Δ) s → M s) →
      ∀ ⦃s⦄, BVar (Γ ++ N.nat :: Δ) s → M s
  | [], _, _, .zero => N.succVal a₀
  | [], _, _, .succ v => zs v
  | _ :: _, ys, _, .zero => ys .zero
  | _ :: Γ, ys, _, .succ v => bvarPrependSucc N a₀ zs Γ (fun ⦃_⦄ u ↦ ys u.succ) v

private lemma realize_substHeadSucc {M : S → Type*} [L.MSStructure M] (N : NatSortLanguage S L)
    {Δ : List S} (zs : ∀ ⦃s⦄, BVar Δ s → M s) :
    ∀ {Γ : List S} (φ : L.MSBoundedFormula (fun _ ↦ Empty) (Γ ++ N.nat :: Δ))
      (a₀ : M N.nat) (ys : ∀ ⦃s⦄, BVar (Γ ++ N.nat :: Δ) s → M s)
      (_hys : ∀ {s} (v : BVar Δ s), ys (bvarAppendRight Γ (.succ v)) = zs v)
      (_ha₀ : ys (bvarAppendRight Γ .zero) = a₀),
      (substHeadSucc N φ).Realize (fun _ ↦ Empty.elim) ys ↔
        φ.Realize (fun _ ↦ Empty.elim) (bvarPrependSucc N a₀ zs Γ ys) := by
  have ht : ∀ (Γ : List S) (a₀ : M N.nat) (ys : ∀ ⦃s⦄, BVar (Γ ++ N.nat :: Δ) s → M s)
      (hys : ∀ {s} (v : BVar Δ s), ys (bvarAppendRight Γ (.succ v)) = zs v)
      (ha₀ : ys (bvarAppendRight Γ .zero) = a₀) {s}
      (t : L.MSTerm (fun r ↦ Empty ⊕ BVar (Γ ++ N.nat :: Δ) r) s),
      (t.subst (substHeadSuccMap N Γ)).realize
        (fun r ↦ Sum.elim Empty.elim (@ys r)) =
      t.realize (fun r ↦ Sum.elim Empty.elim (@bvarPrependSucc _ _ M _ N Δ a₀ zs Γ ys r)) := by
    intro Γ a₀ ys hys ha₀ _ t
    induction t with
    | var x =>
      rcases x with e | v
      · exact e.elim
      · induction Γ with
        | nil =>
          cases v with
          | zero =>
            simp only [MSTerm.realize_subst, MSTerm.realize_var, Sum.elim_inr,
              substHeadSuccMap, bvarPrependSucc, NatSortLanguage.realize_succTerm]
            exact congrArg N.succVal ha₀
          | succ v' =>
            simp only [MSTerm.realize_subst, MSTerm.realize_var, Sum.elim_inr,
              substHeadSuccMap, bvarPrependSucc]
            exact hys v'
        | cons _ Γ ih =>
          cases v with
          | zero => rfl
          | succ v' =>
            have hih := ih (fun ⦃_⦄ u ↦ ys u.succ) (fun u ↦ hys u) ha₀ v'
            simp only [MSTerm.realize_subst, MSTerm.realize_var, Sum.elim_inr,
              substHeadSuccMap_cons_succ, bvarPrependSucc, MSTerm.realize_relabel] at hih ⊢
            rw [← hih]
            congr 1; funext _ y; rcases y with e | u <;> [exact e.elim; rfl]
    | func f ts ih =>
      simp only [MSTerm.realize_subst, MSTerm.realize_func]
      congr 1; funext i; rw [← MSTerm.realize_subst]; exact ih i
  suffices hgen : ∀ (Γ' : List S) (φ : L.MSBoundedFormula (fun _ ↦ Empty) Γ')
      (Γ : List S) (hΓ : Γ' = Γ ++ N.nat :: Δ)
      (a₀ : M N.nat) (ys : ∀ ⦃s⦄, BVar (Γ ++ N.nat :: Δ) s → M s)
      (hys : ∀ {s} (v : BVar Δ s), ys (bvarAppendRight Γ (.succ v)) = zs v)
      (ha₀ : ys (bvarAppendRight Γ .zero) = a₀),
      (substHeadSucc N (hΓ ▸ φ)).Realize (fun _ ↦ Empty.elim) ys ↔
        (hΓ ▸ φ).Realize (fun _ ↦ Empty.elim) (bvarPrependSucc N a₀ zs Γ ys) from
    fun {Γ} φ a₀ ys hys ha₀ ↦ hgen (Γ ++ N.nat :: Δ) φ Γ rfl a₀ ys hys ha₀
  intro Γ' φ
  induction φ with
  | falsum => intro Γ hΓ _ _ _ _; subst hΓ; simp [substHeadSucc]; rfl
  | equal t₁ t₂ =>
    intro Γ hΓ a₀ ys hys ha₀; subst hΓ
    simp only [substHeadSucc, MSBoundedFormula.realize_equal, ht _ a₀ ys hys ha₀]
  | rel R ts =>
    intro Γ hΓ a₀ ys hys ha₀; subst hΓ
    simp only [substHeadSucc, MSBoundedFormula.realize_rel, ht _ a₀ ys hys ha₀]
  | imp _ _ ih₁ ih₂ =>
    intro Γ hΓ a₀ ys hys ha₀; subst hΓ
    simp only [substHeadSucc, MSBoundedFormula.realize_imp,
      ih₁ Γ rfl a₀ ys hys ha₀, ih₂ Γ rfl a₀ ys hys ha₀]
  | all s₀ θ ih =>
    intro Γ hΓ a₀ ys hys ha₀; subst hΓ
    simp only [substHeadSucc, MSBoundedFormula.realize_all]
    refine forall_congr' fun a ↦ ?_
    rw [ih (s₀ :: Γ) rfl a₀ (BVar.cons a ys) (fun u ↦ hys u) ha₀]
    refine iff_of_eq (congrArg (MSBoundedFormula.Realize θ (fun _ ↦ Empty.elim)) ?_)
    funext _ v; cases v <;> rfl

/-- Structural induction axiom `I_x ψ` on `x : N.nat` with parameter variables `Δ`
(Definition 2.7). -/
def indAxiom (N : NatSortLanguage S L) (Δ : List S)
    (ψ : L.MSBoundedFormula (fun _ ↦ Empty) (N.nat :: Δ)) : L.MSSentence :=
  allsNil ((substHeadZero N (Γ := []) ψ) ⟹
    ((ψ ⟹ substHeadSucc N (Γ := []) ψ).all N.nat) ⟹ (ψ.all N.nat))

lemma realize_indAxiom {M : S → Type*} [L.MSStructure M] (N : NatSortLanguage S L) (Δ : List S)
    (ψ : L.MSBoundedFormula (fun _ ↦ Empty) (N.nat :: Δ)) :
    M ⊨ indAxiom N Δ ψ ↔
      ∀ zs : ∀ ⦃s⦄, BVar Δ s → M s,
        ψ.Realize (fun _ ↦ Empty.elim) (BVar.cons N.zeroVal zs) →
        (∀ x : M N.nat,
          ψ.Realize (fun _ ↦ Empty.elim) (BVar.cons x zs) →
          ψ.Realize (fun _ ↦ Empty.elim) (BVar.cons (N.succVal x) zs)) →
        ∀ x : M N.nat, ψ.Realize (fun _ ↦ Empty.elim) (BVar.cons x zs) := by
  rw [indAxiom, MSSentence.realize_iff]
  change (allsNil _).Realize (fun _ ↦ Empty.elim) ↔ _
  simp only [realize_allsNil, MSBoundedFormula.realize_imp, MSBoundedFormula.realize_all]
  refine forall_congr' fun zs ↦ imp_congr ?_
    (imp_congr (forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_) Iff.rfl)
  · rw [realize_substHeadZero N (Γ := []) ψ zs]
    refine iff_of_eq (congrArg (MSBoundedFormula.Realize ψ (fun _ ↦ Empty.elim)) ?_)
    funext _ v; cases v <;> rfl
  · rw [realize_substHeadSucc N zs (Γ := []) ψ x (BVar.cons x zs) (fun _ ↦ rfl) rfl]
    refine iff_of_eq (congrArg (MSBoundedFormula.Realize ψ (fun _ ↦ Empty.elim)) ?_)
    funext _ v; cases v <;> rfl

/-- `ψ` in context `N.nat :: Δ` is an `∃₁` formula `∃ Ξ, φ` with `φ` quantifier-free
(Definition 2.7). -/
def IsSigma1InContext (N : NatSortLanguage S L) {Δ : List S}
    (ψ : L.MSBoundedFormula (fun _ ↦ Empty) (N.nat :: Δ)) : Prop :=
  ∃ (Ξ : List S) (φ : L.MSBoundedFormula (fun _ ↦ Empty) (Ξ ++ N.nat :: Δ)),
    φ.IsQF ∧ ψ = MSBoundedFormula.exs Ξ φ

/-- Theory `I∃₁(L)` of structural induction on `∃₁` formulas (Definition 2.7). -/
def theoryIE1 (N : NatSortLanguage S L) : L.MSTheory :=
  { σ | ∃ (Δ : List S) (ψ : L.MSBoundedFormula (fun _ ↦ Empty) (N.nat :: Δ)),
    IsSigma1InContext N ψ ∧ σ = indAxiom N Δ ψ }

/-- Theory `IOpen(L)` of structural induction on quantifier-free formulas (Definition 2.7). -/
def theoryIOpen (N : NatSortLanguage S L) : L.MSTheory :=
  { σ | ∃ (Δ : List S) (ψ : L.MSBoundedFormula (fun _ ↦ Empty) (N.nat :: Δ)),
    ψ.IsQF ∧ σ = indAxiom N Δ ψ }

lemma theoryIOpen_subset_theoryIE1 (N : NatSortLanguage S L) :
    theoryIOpen N ⊆ theoryIE1 N := by
  rintro _ ⟨Δ, ψ, hqf, rfl⟩
  exact ⟨Δ, ψ, ⟨[], ψ, hqf, rfl⟩, rfl⟩

/-- Closed formula `R(x)` with free bound variable `x : N.nat`. -/
def ClauseSet.toOpenNatFormula {N : NatSortLanguage S L} (R : ClauseSet N) :
    L.MSBoundedFormula (fun _ ↦ Empty) [N.nat] :=
  (R.toFormula.mapVars fun _ x ↦ x.elim (fun p ↦ match p with | .eta => .inr .zero)
    (fun v ↦ nomatch v))

lemma ClauseSet.realize_toOpenNatFormula {N : NatSortLanguage S L} (R : ClauseSet N)
    {M : S → Type*} [L.MSStructure M] (a : M N.nat) :
    R.toOpenNatFormula.Realize (fun _ ↦ Empty.elim) (BVar.cons a BVar.elimNil) ↔
      R.toFormula.Realize (paramVal a) := by
  simp only [ClauseSet.toOpenNatFormula, MSFormula.realize_iff, MSBoundedFormula.realize_mapVars]
  refine iff_of_eq (congr_arg₂ (MSBoundedFormula.Realize R.toFormula) ?_ ?_)
  · funext _ p; cases p; rfl
  · funext _ v; exact nomatch v

private def Literal.negateToContext {N : NatSortLanguage S L} {Δ Ξ : List S}
    (emb : ∀ ⦃s⦄, BVar Δ s → BVar (Ξ ++ [N.nat]) s) :
    Literal N Δ → L.MSBoundedFormula (fun _ ↦ Empty) (Ξ ++ [N.nat])
  | .posEq t₁ t₂ =>
    ∼(.equal
      (t₁.relabel fun _ x ↦ x.elim (fun p ↦ match p with | .eta => .inr (bvarAppendRight Ξ .zero))
        (fun v ↦ .inr (emb v)))
      (t₂.relabel fun _ x ↦ x.elim (fun p ↦ match p with | .eta => .inr (bvarAppendRight Ξ .zero))
        (fun v ↦ .inr (emb v))))
  | .negEq t₁ t₂ =>
    .equal
      (t₁.relabel fun _ x ↦ x.elim (fun p ↦ match p with | .eta => .inr (bvarAppendRight Ξ .zero))
        (fun v ↦ .inr (emb v)))
      (t₂.relabel fun _ x ↦ x.elim (fun p ↦ match p with | .eta => .inr (bvarAppendRight Ξ .zero))
        (fun v ↦ .inr (emb v)))
  | .posRel R ts =>
    ∼(.rel R fun i ↦ (ts i).relabel fun _ x ↦ x.elim
      (fun p ↦ match p with | .eta => .inr (bvarAppendRight Ξ .zero)) (fun v ↦ .inr (emb v)))
  | .negRel R ts =>
    .rel R fun i ↦ (ts i).relabel fun _ x ↦ x.elim
      (fun p ↦ match p with | .eta => .inr (bvarAppendRight Ξ .zero)) (fun v ↦ .inr (emb v))

private lemma Literal.isQF_negateToContext {N : NatSortLanguage S L} {Δ Ξ : List S}
    (emb : ∀ ⦃s⦄, BVar Δ s → BVar (Ξ ++ [N.nat]) s) (l : Literal N Δ) :
    (l.negateToContext emb).IsQF := by
  cases l <;> rfl

private lemma Literal.realize_negateToContext {N : NatSortLanguage S L} {Δ Ξ : List S}
    (emb : ∀ ⦃s⦄, BVar Δ s → BVar (Ξ ++ [N.nat]) s)
    {M : S → Type*} [L.MSStructure M] (a : M N.nat)
    (ys : ∀ ⦃s⦄, BVar (Ξ ++ [N.nat]) s → M s)
    (ha : ys (bvarAppendRight Ξ .zero) = a) (l : Literal N Δ) :
    (l.negateToContext emb).Realize (fun _ ↦ Empty.elim) ys ↔
      ¬ l.toFormula.Realize (paramVal a) (fun ⦃_⦄ v ↦ ys (emb v)) := by
  have ht : ∀ {s} (t : L.MSTerm (fun r ↦ ParamVar N.nat r ⊕ BVar Δ r) s),
      (t.relabel fun _ x ↦ x.elim
        (fun p ↦ match p with | .eta => .inr (bvarAppendRight Ξ .zero))
        (fun v ↦ .inr (emb v))).realize (fun r ↦ Sum.elim Empty.elim (@ys r)) =
      t.realize (fun r ↦ Sum.elim (paramVal a r) (fun v ↦ ys (emb v))) := by
    intro _ t; simp only [MSTerm.realize_relabel]; congr 1; funext _ x
    rcases x with p | v
    · cases p; exact ha
    · rfl
  cases l <;> simp [Literal.negateToContext, Literal.toFormula, ht]

private lemma realize_exs_cons {M : S → Type*} [L.MSStructure M] (s : S) (Ξ Δ : List S)
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) ((s :: Ξ) ++ Δ))
    (xs : ∀ ⦃r⦄, BVar Δ r → M r) :
    (MSBoundedFormula.exs (s :: Ξ) φ).Realize (fun _ ↦ Empty.elim) xs ↔
      (MSBoundedFormula.exs Ξ (φ.ex s)).Realize (fun _ ↦ Empty.elim) xs := Iff.rfl

private lemma realize_exs_prefix {M : S → Type*} [L.MSStructure M] :
    ∀ {Ξ Δ : List S} (φ : L.MSBoundedFormula (fun _ ↦ Empty) (Ξ ++ Δ))
      (xs : ∀ ⦃s⦄, BVar Δ s → M s),
      (MSBoundedFormula.exs Ξ φ).Realize (fun _ ↦ Empty.elim) xs ↔
        ∃ ys : ∀ ⦃s⦄, BVar Ξ s → M s, φ.Realize (fun _ ↦ Empty.elim) (bvarSplit ys xs)
  | [], _, φ, xs =>
    ⟨fun h ↦ ⟨BVar.elimNil, h⟩, fun ⟨ys, h⟩ ↦ by
      have hy0 : bvarSplit ys xs = xs := by funext _ v; rfl
      rwa [hy0] at h⟩
  | s :: Ξ', Δ, φ, xs => by
    rw [realize_exs_cons]
    simp only [realize_exs_prefix, MSBoundedFormula.realize_ex]
    refine ⟨fun ⟨ys, a, h⟩ ↦ ⟨BVar.cons a ys, ?_⟩, fun ⟨ys, h⟩ ↦ ?_⟩
    · refine (iff_of_eq (congrArg (MSBoundedFormula.Realize φ (fun _ ↦ Empty.elim)) ?_)).mp h
      funext _ v; cases v <;> rfl
    · refine ⟨fun ⦃_⦄ u ↦ ys u.succ, ys .zero, ?_⟩
      refine (iff_of_eq (congrArg (MSBoundedFormula.Realize φ (fun _ ↦ Empty.elim)) ?_)).mp h
      funext _ v; cases v <;> rfl

private def bvarShiftPrefix {Δ₁ Δ₂ Γ : List S} :
    ∀ {s : S}, BVar (Δ₂ ++ Γ) s → BVar ((Δ₁ ++ Δ₂) ++ Γ) s
  | _, v => by
    induction Δ₁ with
    | nil => exact v
    | cons _ _ ih => exact .succ ih

private lemma bvarSplit_shiftPrefix {M : S → Type*} :
    ∀ {Δ₁ Δ₂ Γ : List S} (xs₁ : ∀ ⦃s⦄, BVar Δ₁ s → M s)
      (xs₂ : ∀ ⦃s⦄, BVar Δ₂ s → M s) (zs : ∀ ⦃s⦄, BVar Γ s → M s)
      {s : S} (v : BVar (Δ₂ ++ Γ) s),
      bvarSplit (bvarSplit xs₁ xs₂) zs (bvarShiftPrefix v) = bvarSplit xs₂ zs v
  | [], _, _, _, _, _, _, _ => rfl
  | _ :: _, _, _, xs₁, xs₂, zs, _, v =>
    bvarSplit_shiftPrefix (fun ⦃_⦄ u ↦ xs₁ u.succ) xs₂ zs v

private lemma bvarSplit_self {M : S → Type*} :
    ∀ {Δ₁ Δ₂ : List S} (ys : ∀ ⦃s⦄, BVar (Δ₁ ++ Δ₂) s → M s) {s : S} (v : BVar (Δ₁ ++ Δ₂) s),
      bvarSplit (fun ⦃_⦄ u ↦ ys (bvarAppendLeft u))
        (fun ⦃_⦄ u ↦ ys (bvarAppendRight Δ₁ u)) v = ys v
  | [], _, _, _, _ => rfl
  | _ :: _, _, _, _, .zero => rfl
  | _ :: _, _, ys, _, .succ v => bvarSplit_self (fun ⦃_⦄ u ↦ ys u.succ) v

private lemma bvarSplit_appendLeft_appendLeft {M : S → Type*}
    {Δ₁ Δ₂ Γ : List S} (xs₁ : ∀ ⦃s⦄, BVar Δ₁ s → M s)
    (xs₂ : ∀ ⦃s⦄, BVar Δ₂ s → M s) (zs : ∀ ⦃s⦄, BVar Γ s → M s)
    {s : S} (v : BVar Δ₁ s) :
    bvarSplit (bvarSplit xs₁ xs₂) zs (bvarAppendLeft (bvarAppendLeft v)) = xs₁ v := by
  rw [bvarSplit_left, bvarSplit_left]

private def cycleWitnessBody {N : NatSortLanguage S L} :
    ∀ (Rs : ClauseSet N),
      L.MSBoundedFormula (fun _ ↦ Empty) (Rs.flatMap Clause.vars ++ [N.nat])
  | [] => ⊥
  | C :: Rs =>
    let emb : ∀ ⦃s⦄, BVar C.vars s → BVar ((C.vars ++ Rs.flatMap Clause.vars) ++ [N.nat]) s :=
      fun ⦃_⦄ v ↦ bvarAppendLeft (bvarAppendLeft v)
    MSBoundedFormula.listInf (C.lits.map (Literal.negateToContext emb)) ⊔
      (cycleWitnessBody Rs).renameBound (fun ⦃_⦄ v ↦ bvarShiftPrefix v)

private lemma isQF_cycleWitnessBody {N : NatSortLanguage S L} :
    ∀ (Rs : ClauseSet N), (cycleWitnessBody Rs).IsQF
  | [] => rfl
  | C :: Rs => by
    dsimp only [cycleWitnessBody]
    simp only [MSBoundedFormula.isQF_iff, MSBoundedFormula.isQFBool_sup, Bool.and_eq_true]
    refine ⟨FirstOrder.MSLanguage.MSBoundedFormula.IsQF.listInf ?_,
      (isQF_cycleWitnessBody Rs).mapVars _⟩
    intro ψ hψ
    rcases List.mem_map.mp hψ with ⟨l, _, rfl⟩
    exact Literal.isQF_negateToContext _ l

private lemma realize_cycleWitnessBody {N : NatSortLanguage S L} :
    ∀ (Rs : ClauseSet N) {M : S → Type*} [∀ s, Nonempty (M s)] [L.MSStructure M]
      (a : M N.nat),
      (∃ ys : ∀ ⦃s⦄, BVar (Rs.flatMap Clause.vars) s → M s,
        (cycleWitnessBody Rs).Realize (fun _ ↦ Empty.elim)
          (bvarSplit ys (BVar.cons a BVar.elimNil))) ↔
      ¬ Rs.toFormula.Realize (paramVal a)
  | [], _, _, _, _ => by simp [cycleWitnessBody, ClauseSet.toFormula, MSFormula.realize_iff]
  | C :: Rs, M, _, _, a => by
    dsimp only [cycleWitnessBody]
    simp only [MSBoundedFormula.realize_sup, MSBoundedFormula.realize_listInf, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, MSBoundedFormula.realize_renameBound]
    rw [ClauseSet.toFormula, MSFormula.realize_iff, List.map_cons, MSBoundedFormula.listInf,
      MSBoundedFormula.realize_inf, not_and_or]
    change _ ↔ ¬ C.toFormula.Realize (paramVal a) ∨
      ¬ (ClauseSet.toFormula Rs).Realize (paramVal a)
    rw [← realize_cycleWitnessBody Rs a]
    constructor
    · rintro ⟨ys, hLeft | hRight⟩
      · refine Or.inl ?_
        simp only [Clause.toFormula, realize_allsNil, MSBoundedFormula.realize_listSup,
          List.mem_map, exists_exists_and_eq_and]
        rw [not_forall]
        simp only [not_exists, not_and]
        have ha : (bvarSplit ys (BVar.cons a BVar.elimNil))
            (bvarAppendRight (C.vars ++ Rs.flatMap Clause.vars) .zero) = a := by
          change (bvarSplit ys (BVar.cons a BVar.elimNil))
            (bvarAppendRight ((C :: Rs).flatMap Clause.vars) .zero) = a
          rw [bvarSplit_right]; rfl
        refine ⟨fun ⦃_⦄ v ↦ (bvarSplit ys (BVar.cons a BVar.elimNil))
            (bvarAppendLeft (bvarAppendLeft v)), fun l hmem ↦ ?_⟩
        exact (Literal.realize_negateToContext _ a _ ha l).mp (hLeft l hmem)
      · refine Or.inr ⟨fun ⦃_⦄ u ↦ ys (bvarAppendRight C.vars u), ?_⟩
        have hys : ys = bvarSplit (fun ⦃_⦄ u ↦ ys (bvarAppendLeft u))
            (fun ⦃_⦄ u ↦ ys (bvarAppendRight C.vars u)) :=
          funext fun _ ↦ funext fun u ↦ (bvarSplit_self ys u).symm
        refine (iff_of_eq (congrArg (MSBoundedFormula.Realize (cycleWitnessBody Rs)
          (fun _ ↦ Empty.elim)) ?_)).mp hRight
        funext _ v
        conv_lhs => rw [hys]
        exact bvarSplit_shiftPrefix (fun ⦃_⦄ u ↦ ys (bvarAppendLeft u))
          (fun ⦃_⦄ u ↦ ys (bvarAppendRight C.vars u)) (BVar.cons a BVar.elimNil) v
    · rintro (hNotC | ⟨ysTail, hTail⟩)
      · simp only [Clause.toFormula, realize_allsNil, MSBoundedFormula.realize_listSup,
          List.mem_map, exists_exists_and_eq_and] at hNotC
        rw [not_forall] at hNotC
        simp only [not_exists, not_and] at hNotC
        obtain ⟨xs, hxs⟩ := hNotC
        let ys₀ : ∀ ⦃s⦄, BVar (Rs.flatMap Clause.vars) s → M s :=
          fun ⦃s⦄ _ ↦ Classical.arbitrary (M s)
        refine ⟨bvarSplit xs ys₀, Or.inl fun l hmem ↦ ?_⟩
        have ha : (bvarSplit (bvarSplit xs ys₀) (BVar.cons a BVar.elimNil))
            (bvarAppendRight (C.vars ++ Rs.flatMap Clause.vars) .zero) = a := by
          rw [bvarSplit_right (Δ₁ := C.vars ++ Rs.flatMap Clause.vars)]; rfl
        refine (Literal.realize_negateToContext _ a _ ha l).mpr ?_
        have harg : (fun ⦃_⦄ v ↦ (bvarSplit (bvarSplit xs ys₀) (BVar.cons a BVar.elimNil))
            (bvarAppendLeft (bvarAppendLeft v))) = xs :=
          funext fun _ ↦ funext fun v ↦ bvarSplit_appendLeft_appendLeft xs ys₀ _ v
        rw [harg]
        exact hxs l hmem
      · let xs₀ : ∀ ⦃s⦄, BVar C.vars s → M s := fun ⦃s⦄ _ ↦ Classical.arbitrary (M s)
        refine ⟨bvarSplit xs₀ ysTail, Or.inr ?_⟩
        refine (iff_of_eq (congrArg (MSBoundedFormula.Realize (cycleWitnessBody Rs)
          (fun _ ↦ Empty.elim)) ?_)).mp hTail
        funext _ v
        exact (bvarSplit_shiftPrefix xs₀ ysTail (BVar.cons a BVar.elimNil) v).symm

/-- **Proposition 2.8**: if `S(x)` is a
clause set cycle, then `I∃₁(L) ⊢ ∀ x, ¬S(x)`. -/
theorem clause_set_cycle_unsat_in_IE1 {N : NatSortLanguage S L} {R : ClauseSet N}
    (hR : IsClauseSetCycle N R) :
    MSTheory.MSProves (theoryIE1 N) ((∼R.toOpenNatFormula).all N.nat) := by
  have _ : Nonempty S := ⟨N.nat⟩
  let ψ : L.MSBoundedFormula (fun _ ↦ Empty) [N.nat] :=
    MSBoundedFormula.exs (R.flatMap Clause.vars) (cycleWitnessBody R)
  have hψSigma : IsSigma1InContext N ψ :=
    ⟨R.flatMap Clause.vars, cycleWitnessBody R, isQF_cycleWitnessBody R, rfl⟩
  have hψRealize : ∀ (M : S → Type (max u v w)) [∀ s, Nonempty (M s)] [L.MSStructure M]
      (a : M N.nat),
      ψ.Realize (fun _ ↦ Empty.elim) (BVar.cons a BVar.elimNil) ↔
        ¬ R.toFormula.Realize (paramVal a) := by
    intro M _ _ a
    rw [realize_exs_prefix]
    exact realize_cycleWitnessBody R a
  rw [msProves_iff_modelsNonempty, modelsNonempty_iff]
  intro M _ _ hM v xs
  have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ Empty.elim e
  rw [BVar.eq_elimNil xs, hv]
  have hInd : M ⊨ indAxiom N [] ψ := hM _ ⟨[], ψ, hψSigma, rfl⟩
  rw [realize_indAxiom] at hInd
  have hall := hInd BVar.elimNil
    ((hψRealize M _).mpr (hR.base M))
    (fun x hx ↦ (hψRealize M _).mpr fun hRx ↦
      (hψRealize M x).mp hx (hR.step M x hRx))
  simp only [MSBoundedFormula.realize_all, MSBoundedFormula.realize_not]
  intro a
  rw [ClauseSet.realize_toOpenNatFormula]
  exact (hψRealize M a).mp (hall a)

/-- Case distinction formula `C_n(x)` (Lemma 2.9), written in `∃₁` form
`∃ y : nat, (⋁_{i < n} x = numeral i) ∨ x = s^n(y)`. -/
def caseDistinctionFormula (N : NatSortLanguage S L) (n : ℕ) :
    L.MSBoundedFormula (fun _ ↦ Empty) [N.nat] :=
  MSBoundedFormula.exs [N.nat]
    ((MSBoundedFormula.listSup
        ((List.range n).map fun i ↦
          .equal (.var (.inr (.succ .zero))) (N.numeral i))) ⊔
      .equal (.var (.inr (.succ .zero)))
        (iterFunc N.succ n (.var (.inr .zero))))

lemma isSigma1_caseDistinctionFormula (N : NatSortLanguage S L) (n : ℕ) :
    IsSigma1InContext N (caseDistinctionFormula N n) := by
  refine ⟨[N.nat], _, ?_, rfl⟩
  simp only [MSBoundedFormula.isQF_iff, MSBoundedFormula.isQFBool_sup, Bool.and_eq_true]
  refine ⟨FirstOrder.MSLanguage.MSBoundedFormula.IsQF.listSup ?_, rfl⟩
  intro ψ hψ
  rcases List.mem_map.mp hψ with ⟨_, _, rfl⟩
  rfl

private lemma realize_exs_nil {S : Type w} {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}
    {M : S → Type*} [L.MSStructure M] (v : ∀ s, α s → M s) (Δ : List S)
    (φ : L.MSBoundedFormula α ([] ++ Δ)) (xs : ∀ ⦃r⦄, BVar Δ r → M r) :
    (MSBoundedFormula.exs [] φ).Realize v xs ↔ φ.Realize v xs := Iff.rfl

lemma realize_caseDistinctionFormula {N : NatSortLanguage S L} (n : ℕ)
    {M : S → Type*} [L.MSStructure M] (a : M N.nat) :
    (caseDistinctionFormula N n).Realize (fun _ ↦ Empty.elim) (BVar.cons a BVar.elimNil) ↔
      (∃ i < n, a = (N.succVal)^[i] N.zeroVal) ∨
      (∃ y : M N.nat, a = (N.succVal)^[n] y) := by
  rw [caseDistinctionFormula, realize_exs_cons, realize_exs_nil]
  simp only [MSBoundedFormula.realize_ex, MSBoundedFormula.realize_sup,
    MSBoundedFormula.realize_listSup, List.mem_map, List.mem_range, exists_exists_and_eq_and,
    MSBoundedFormula.realize_equal, MSTerm.realize_var, Sum.elim_inr, BVar.cons_succ,
    BVar.cons_zero, NatSortLanguage.realize_numeral, realize_iterFunc]
  change (∃ y : M N.nat, (∃ i < n, a = (N.succVal)^[i] N.zeroVal) ∨ a = (N.succVal)^[n] y) ↔ _
  constructor
  · rintro ⟨y, h | h⟩
    · exact Or.inl h
    · exact Or.inr ⟨y, h⟩
  · rintro (h | ⟨y, h⟩)
    · exact ⟨N.zeroVal, Or.inl h⟩
    · exact ⟨y, Or.inr h⟩

/-- **Lemma 2.9**: for every `n : ℕ`,
`I∃₁(L) ⊢ ∀ x, C_n(x)`. -/
theorem ie1_proves_caseDistinction (N : NatSortLanguage S L) (n : ℕ) :
    MSTheory.MSProves (theoryIE1 N) ((caseDistinctionFormula N n).all N.nat) := by
  have _ : Nonempty S := ⟨N.nat⟩
  rw [msProves_iff_modelsNonempty, modelsNonempty_iff]
  intro M _ _ hM v xs
  have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ Empty.elim e
  rw [BVar.eq_elimNil xs, hv]
  have hInd : M ⊨ indAxiom N [] (caseDistinctionFormula N n) :=
    hM _ ⟨[], caseDistinctionFormula N n, isSigma1_caseDistinctionFormula N n, rfl⟩
  rw [realize_indAxiom] at hInd
  simp only [MSBoundedFormula.realize_all]
  refine hInd BVar.elimNil ?_ ?_
  · rw [realize_caseDistinctionFormula]
    cases n with
    | zero => exact Or.inr ⟨N.zeroVal, rfl⟩
    | succ n => exact Or.inl ⟨0, Nat.zero_lt_succ n, rfl⟩
  · intro x hx
    rw [realize_caseDistinctionFormula] at hx ⊢
    rcases hx with ⟨i, hi, rfl⟩ | ⟨y, rfl⟩
    · by_cases hlt : i + 1 < n
      · refine Or.inl ⟨i + 1, hlt, ?_⟩
        rw [Function.iterate_succ_apply']
      · have heq : i + 1 = n := by omega
        refine Or.inr ⟨N.zeroVal, ?_⟩
        rw [← heq, Function.iterate_succ_apply']
    · refine Or.inr ⟨N.succVal y, ?_⟩
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']

/-- **Theorem 2.10**: if a clause set `R(x)` is refuted by a
clause set cycle, then `I∃₁(L) ⊢ ∀ x, ¬R(x)`. -/
theorem refuted_by_clause_set_cycle_provable_in_IE1 {N : NatSortLanguage S L} {R : ClauseSet N}
    (hR : RefutedByClauseSetCycle N R) :
    MSTheory.MSProves (theoryIE1 N) ((∼R.toOpenNatFormula).all N.nat) := by
  have _ : Nonempty S := ⟨N.nat⟩
  obtain ⟨CSet, n, hSCyc, hStep, hBase⟩ := hR
  have hUnsatS := (modelsNonempty_iff (theoryIE1 N) _).mp
    ((msProves_iff_modelsNonempty (theoryIE1 N) _).mp (clause_set_cycle_unsat_in_IE1 hSCyc))
  have hCaseN := (modelsNonempty_iff (theoryIE1 N) _).mp
    ((msProves_iff_modelsNonempty (theoryIE1 N) _).mp (ie1_proves_caseDistinction N n))
  rw [msProves_iff_modelsNonempty, modelsNonempty_iff]
  intro M _ _ hM v xs
  have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ Empty.elim e
  rw [BVar.eq_elimNil xs, hv]
  simp only [MSBoundedFormula.realize_all, MSBoundedFormula.realize_not]
  intro a
  rw [ClauseSet.realize_toOpenNatFormula]
  have hCases := hCaseN M hM (fun _ ↦ Empty.elim) BVar.elimNil a
  rw [realize_caseDistinctionFormula] at hCases
  rcases hCases with ⟨k, hk, rfl⟩ | ⟨y, rfl⟩
  · exact hBase k hk M
  · have hNotSy := hUnsatS M hM (fun _ ↦ Empty.elim) BVar.elimNil y
    simp only [MSBoundedFormula.realize_not, ClauseSet.realize_toOpenNatFormula] at hNotSy
    intro hRny
    apply hNotSy
    apply hStep M y
    exact hRny

lemma NatSortLanguage.zeroTerm_def {N : NatSortLanguage S L} {α : S → Type z₁} :
    N.zeroTerm (α := α) = .func N.zero (fun i : Fin 0 ↦ i.elim0) := by
  rw [NatSortLanguage.zeroTerm]

lemma NatSortLanguage.succTerm_def {N : NatSortLanguage S L} {α : S → Type z₁}
    (t : L.MSTerm α N.nat) :
    N.succTerm t = .func N.succ (fun i : Fin 1 ↦ match i with | ⟨0, _⟩ => t) := by
  rw [NatSortLanguage.succTerm]
  congr 1

lemma NatSortLanguage.zeroVal_def {N : NatSortLanguage S L} {M : S → Type*} [L.MSStructure M] :
    N.zeroVal (M := M) = MSStructure.funMap N.zero (fun i ↦ i.elim0) := by
  rw [NatSortLanguage.zeroVal]

lemma NatSortLanguage.succVal_def {N : NatSortLanguage S L} {M : S → Type*} [L.MSStructure M]
    (a : M N.nat) :
    N.succVal a = MSStructure.funMap N.succ (fun i : Fin 1 ↦ match i with | ⟨0, _⟩ => a) := by
  rw [NatSortLanguage.succVal]
  congr 1

lemma NatSortLanguage.realize_iterFunc_succ {N : NatSortLanguage S L} {α : S → Type z₁}
    {M : S → Type*} [L.MSStructure M] (v : ∀ s, α s → M s) (n : ℕ)
    (t : L.MSTerm α N.nat) :
    (iterFunc N.succ n t).realize v = (N.succVal)^[n] (t.realize v) := by
  rw [realize_iterFunc]
  rfl

@[simp] lemma Literal.toFormula_posEq {N : NatSortLanguage S L} {Δ : List S} {s : S}
    (t₁ t₂ : L.MSTerm (fun r ↦ ParamVar N.nat r ⊕ BVar Δ r) s) :
    (Literal.posEq t₁ t₂).toFormula = .equal t₁ t₂ := by
  rw [Literal.toFormula]

@[simp] lemma Literal.toFormula_negEq {N : NatSortLanguage S L} {Δ : List S} {s : S}
    (t₁ t₂ : L.MSTerm (fun r ↦ ParamVar N.nat r ⊕ BVar Δ r) s) :
    (Literal.negEq t₁ t₂).toFormula = ∼(.equal t₁ t₂) := by
  rw [Literal.toFormula]

@[simp] lemma Literal.toFormula_posRel {N : NatSortLanguage S L} {Δ : List S}
    {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
    (ts : ∀ i, L.MSTerm (fun r ↦ ParamVar N.nat r ⊕ BVar Δ r) (σ i)) :
    (Literal.posRel R ts).toFormula = .rel R ts := by
  rw [Literal.toFormula]

@[simp] lemma Literal.toFormula_negRel {N : NatSortLanguage S L} {Δ : List S}
    {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
    (ts : ∀ i, L.MSTerm (fun r ↦ ParamVar N.nat r ⊕ BVar Δ r) (σ i)) :
    (Literal.negRel R ts).toFormula = ∼(.rel R ts) := by
  rw [Literal.toFormula]

lemma Clause.realize_toFormula {N : NatSortLanguage S L} (C : Clause N)
    {M : S → Type*} [L.MSStructure M] (a : M N.nat) :
    C.toFormula.Realize (paramVal a) ↔
      ∀ xs : ∀ ⦃s⦄, BVar C.vars s → M s,
        ∃ l ∈ C.lits, l.toFormula.Realize (paramVal a) xs := by
  simp only [Clause.toFormula, realize_allsNil, MSBoundedFormula.realize_listSup,
    List.mem_map, exists_exists_and_eq_and]

lemma ClauseSet.realize_toFormula {N : NatSortLanguage S L} (R : ClauseSet N)
    {M : S → Type*} [L.MSStructure M] (a : M N.nat) :
    R.toFormula.Realize (paramVal a) ↔
      ∀ C ∈ R, C.toFormula.Realize (paramVal a) := by
  simp only [ClauseSet.toFormula, MSFormula.realize_iff, MSBoundedFormula.realize_listInf,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

lemma refutedByClauseSetCycle_iff (N : NatSortLanguage S L) (R : ClauseSet N) :
    RefutedByClauseSetCycle N R ↔
      ∃ (CSet : ClauseSet N) (n : ℕ), IsClauseSetCycle N CSet ∧
        (∀ (M : S → Type (max u v w)) [∀ s, Nonempty (M s)] [L.MSStructure M] (a : M N.nat),
          R.toFormula.Realize (paramVal ((N.succVal)^[n] a)) →
          CSet.toFormula.Realize (paramVal a)) ∧
        (∀ k < n, ∀ (M : S → Type (max u v w)) [∀ s, Nonempty (M s)] [L.MSStructure M],
          ¬ R.toFormula.Realize
            (paramVal ((N.succVal (M := M))^[k] (N.zeroVal (M := M))))) := by
  rw [RefutedByClauseSetCycle]

lemma refutedByClauseSetCycleWithOffsetStep_iff (N : NatSortLanguage S L) (R : ClauseSet N) :
    RefutedByClauseSetCycleWithOffsetStep N R ↔
      ∃ (CSet : ClauseSet N) (i j n : ℕ), IsClauseSetCycleWithOffsetStep N CSet i j ∧
        (∀ k < n, ∀ (M : S → Type (max u v w)) [∀ s, Nonempty (M s)] [L.MSStructure M],
          ¬ R.toFormula.Realize (paramVal ((N.succVal (M := M))^[k] (N.zeroVal (M := M))))) ∧
        (∀ (M : S → Type (max u v w)) [∀ s, Nonempty (M s)] [L.MSStructure M] (a : M N.nat),
          R.toFormula.Realize (paramVal ((N.succVal)^[n] a)) →
          CSet.toFormula.Realize (paramVal ((N.succVal)^[i] a))) := by
  rw [RefutedByClauseSetCycleWithOffsetStep]

lemma mem_theoryIOpen_iff (N : NatSortLanguage S L) (σ : L.MSSentence) :
    σ ∈ theoryIOpen N ↔
      ∃ (Δ : List S) (ψ : L.MSBoundedFormula (fun _ ↦ Empty) (N.nat :: Δ)),
        ψ.IsQF ∧ σ = indAxiom N Δ ψ := by
  rw [theoryIOpen]; rfl

lemma mem_theoryIE1_iff (N : NatSortLanguage S L) (σ : L.MSSentence) :
    σ ∈ theoryIE1 N ↔
      ∃ (Δ : List S) (ψ : L.MSBoundedFormula (fun _ ↦ Empty) (N.nat :: Δ)),
        IsSigma1InContext N ψ ∧ σ = indAxiom N Δ ψ := by
  rw [theoryIE1]; rfl

lemma isSigma1InContext_iff (N : NatSortLanguage S L) {Δ : List S}
    (ψ : L.MSBoundedFormula (fun _ ↦ Empty) (N.nat :: Δ)) :
    IsSigma1InContext N ψ ↔
      ∃ (Ξ : List S) (φ : L.MSBoundedFormula (fun _ ↦ Empty) (Ξ ++ N.nat :: Δ)),
        φ.IsQF ∧ ψ = MSBoundedFormula.exs Ξ φ := by
  rw [IsSigma1InContext]

end Clauses

end Papers.arxiv_1910_03917
