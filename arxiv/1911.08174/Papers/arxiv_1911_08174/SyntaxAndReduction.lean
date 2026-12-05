module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Abel, Thierry Coquand, "Failure of
   Normalization in Impredicative Type Theory with Proof-Irrelevant Propositional Equality",
   arXiv:1911.08174, https://arxiv.org/abs/1911.08174, DOI:
   https://doi.org/10.23638/LMCS-16(2:14)2020. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Nontrivial.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Relation
import Batteries.Tactic.Init
import Batteries.Tactic.SeqFocus

/-!
# Syntax, Substitution Algebra, Reduction Systems, and Confluence

This module formalizes under standard Lean axioms the untyped de Bruijn term syntax, universe
hierarchy, parallel substitution algebra, syntactic and conversion-based reduction relations, and
Church–Rosser confluence theory underlying Abel and Coquand's counterexamples to normalization in
impredicative type theory with proof-irrelevant propositional equality.

## Main declarations

* `Papers.arxiv_1911_08174.imax`: impredicative dependent product universe operator vanishing on
  the sort `0` of propositions.
* `Papers.arxiv_1911_08174.Term`, `Papers.arxiv_1911_08174.propSort`,
  `Papers.arxiv_1911_08174.typeSort`, `Papers.arxiv_1911_08174.arrow`: de Bruijn term syntax
  with universes, axiom constants, dependent products, $\lambda$-abstractions, applications,
  propositional equality types, reflexivity proofs, proof-irrelevant coercion `castTm`, and
  Werner's proof-irrelevant equality eliminator `eqRec`.
* `Papers.arxiv_1911_08174.Term.rename`, `Papers.arxiv_1911_08174.Term.wk`,
  `Papers.arxiv_1911_08174.Term.liftN`, `Papers.arxiv_1911_08174.Term.subst`,
  `Papers.arxiv_1911_08174.Term.subst0`: renaming, weakening, iterated lifting, and parallel /
  single-variable de Bruijn substitution with full composition laws.
* `Papers.arxiv_1911_08174.Term.IsClosedAt`, `Papers.arxiv_1911_08174.Term.IsClosed`,
  `Papers.arxiv_1911_08174.Term.UsesNoEqRec`, `Papers.arxiv_1911_08174.Term.UsesNoCast`:
  scoping and syntactic fragment predicates.
* `Papers.arxiv_1911_08174.WhStep`, `Papers.arxiv_1911_08174.SynStep`,
  `Papers.arxiv_1911_08174.ConvStep`, `Papers.arxiv_1911_08174.Conv`,
  `Papers.arxiv_1911_08174.ConvWhStep`, `Papers.arxiv_1911_08174.IsNormalForm`,
  `Papers.arxiv_1911_08174.HasNormalForm`, `Papers.arxiv_1911_08174.IsWHNF`,
  `Papers.arxiv_1911_08174.IsConvWHNF`: syntactic and conversion-based weak-head and contextual
  reduction systems and normal-form predicates over `Mathlib.Logic.Relation`.
* `Papers.arxiv_1911_08174.ParRed`, `Papers.arxiv_1911_08174.ParRed.diamond`,
  `Papers.arxiv_1911_08174.isConfluent_convStep`,
  `Papers.arxiv_1911_08174.isChurchRosser_convStep`,
  `Papers.arxiv_1911_08174.conv_pi_iff`, `Papers.arxiv_1911_08174.conv_sort_iff`: parallel
  reduction, the diamond property, global confluence and Church–Rosser property for `ConvStep`,
  `Π`-injectivity up to conversion, and head-constructor disjointness.

## Source correspondence

* `lmcs20.tex` (Section "Introduction", lines 104–138):
  impredicative universe $\mathsf{Prop}$ (`propSort`, `typeSort`, `imax`), propositional equality
  (`Term.eqTy`, `Term.reflTm`), and proof-irrelevant coercion `cast` (`Term.castTm`,
  `WhStep.cast_refl`, `SynStep.cast_refl`, `ConvStep.cast_conv`).
* `lmcs20.tex` (Section "Counterexample to Normalization", lines 139–257):
  full contextual reduction (`SynStep`, `ConvStep`), definitional conversion (`Conv`), and
  Werner's proof-irrelevant equality recursor $\mathsf{Eq\_rec}$ (`Term.eqRec`,
  `WhStep.eqRec_refl`, `SynStep.eqRec_refl`, `ConvStep.eqRec_conv`, `ParRed`,
  `isConfluent_convStep`, `isChurchRosser_convStep`).
* `lmcs20.tex` (Section "A Counterexample Using Propositional Extensionality", lines 258–323):
  axiom constants (`Term.ax`), closedness (`Term.IsClosed`), and weak head normal forms
  (`WhStep`, `ConvWhStep`, `IsWHNF`, `IsConvWHNF`).
-/

@[expose] public section

namespace Papers.arxiv_1911_08174

/-! ### Impredicative Universe Arithmetic -/

/-- Impredicative dependent-product universe level: `imax u v` is `0` when the codomain sort `v` is
`0` (the impredicative sort of propositions), and `max u v` otherwise. -/
def imax (u v : ℕ) : ℕ := if v = 0 then 0 else max u v

/-- Definitional expansion of `imax`. -/
theorem imax_def (u v : ℕ) : imax u v = if v = 0 then 0 else max u v := rfl

@[simp, grind =] theorem imax_zero (u : ℕ) : imax u 0 = 0 := rfl
@[simp, grind =] theorem imax_succ (u v : ℕ) : imax u (v + 1) = max u (v + 1) := rfl

/-- When the domain sort is `0`, `imax 0 v` simplifies to `v`. -/
@[simp, grind =]
theorem zero_imax (v : ℕ) : imax 0 v = v := by cases v <;> simp [imax_def]

/-! ### De Bruijn Term Syntax -/

/-- Untyped de Bruijn syntax of impredicative dependent type theory with axiom constants,
propositional equality, proof-irrelevant `cast`, and Werner's proof-irrelevant equality recursor
`eqRec`. Both `pi` and `lam` bind one variable in their second argument. -/
inductive Term : Type
  | var : ℕ → Term | sort : ℕ → Term | ax : ℕ → Term
  | pi : Term → Term → Term | lam : Term → Term → Term | app : Term → Term → Term
  | eqTy : Term → Term → Term → Term | reflTm : Term → Term → Term
  | castTm : Term → Term → Term → Term → Term
  | eqRec : Term → Term → Term → Term → Term → Term → Term
  deriving DecidableEq, Repr, Inhabited

/-- `Term` has distinct inhabitants (for instance `.var 0` and `.sort 0`). -/
instance instNontrivialTerm : Nontrivial Term := ⟨⟨.var 0, .sort 0, Term.noConfusion⟩⟩

/-- The impredicative universe `Prop` (`Sort 0`). -/
def propSort : Term := .sort 0
/-- Definitional expansion of `propSort`. -/
theorem propSort_def : propSort = .sort 0 := rfl

/-- The predicative universe `Type u` (`Sort (u + 1)`), defaulting to `Type 0 = Sort 1`. -/
def typeSort (u : ℕ := 0) : Term := .sort (u + 1)
/-- Definitional expansion of `typeSort`. -/
theorem typeSort_def (u : ℕ := 0) : typeSort u = .sort (u + 1) := rfl

/-! ### De Bruijn Renaming, Weakening, and Iterated Lifting -/

/-- Lifts a de Bruijn variable renaming `ρ : ℕ → ℕ` across one binder. -/
def liftRename (ρ : ℕ → ℕ) : ℕ → ℕ | 0 => 0 | n + 1 => ρ n + 1

@[simp, grind =] theorem liftRename_zero (ρ : ℕ → ℕ) : liftRename ρ 0 = 0 := rfl
@[simp, grind =] theorem liftRename_succ (ρ : ℕ → ℕ) (n : ℕ) : liftRename ρ (n + 1) = ρ n + 1 := rfl
/-- Lifting the identity renaming yields the identity on `ℕ`. -/
@[simp, grind =]
theorem liftRename_id : liftRename (fun n ↦ n) = fun n ↦ n := by funext n; cases n <;> rfl
/-- Lifting commutes with function composition of renamings. -/
theorem liftRename_comp (ρ₁ ρ₂ : ℕ → ℕ) :
    liftRename (fun n ↦ ρ₂ (ρ₁ n)) = fun n ↦ liftRename ρ₂ (liftRename ρ₁ n) := by
  funext n; cases n <;> rfl

/-- Applies a de Bruijn index renaming `ρ : ℕ → ℕ` structurally to a term. -/
@[simp, grind =]
def Term.rename (ρ : ℕ → ℕ) : Term → Term
  | .var i => .var (ρ i) | .sort u => .sort u | .ax n => .ax n
  | .pi A B => .pi (A.rename ρ) (B.rename (liftRename ρ))
  | .lam A t => .lam (A.rename ρ) (t.rename (liftRename ρ))
  | .app f a => .app (f.rename ρ) (a.rename ρ)
  | .eqTy A a b => .eqTy (A.rename ρ) (a.rename ρ) (b.rename ρ)
  | .reflTm A a => .reflTm (A.rename ρ) (a.rename ρ)
  | .castTm A B e x => .castTm (A.rename ρ) (B.rename ρ) (e.rename ρ) (x.rename ρ)
  | .eqRec A P a b x e =>
      .eqRec (A.rename ρ) (P.rename ρ) (a.rename ρ) (b.rename ρ) (x.rename ρ) (e.rename ρ)

@[simp, grind =] theorem Term.rename_propSort (ρ : ℕ → ℕ) : propSort.rename ρ = propSort := rfl
@[simp, grind =] theorem Term.rename_typeSort (ρ : ℕ → ℕ) (u : ℕ) :
    (typeSort u).rename ρ = typeSort u := rfl

/-- Renaming by the identity function on indices leaves every term unchanged. -/
@[simp, grind =]
theorem Term.rename_id (t : Term) : t.rename (fun n ↦ n) = t := by induction t <;> simp [*]
/-- Composition law for de Bruijn renamings. -/
theorem Term.rename_comp (ρ₁ ρ₂ : ℕ → ℕ) (t : Term) :
    (t.rename ρ₁).rename ρ₂ = t.rename (fun n ↦ ρ₂ (ρ₁ n)) := by
  induction t generalizing ρ₁ ρ₂ <;> simp [*, liftRename_comp]

/-- Weakens a term by shifting all free de Bruijn indices up by `1`. -/
def Term.wk (t : Term) : Term := t.rename Nat.succ
/-- Definitional expansion of `Term.wk`. -/
theorem Term.wk_def (t : Term) : t.wk = t.rename Nat.succ := rfl
/-- Shifts all free de Bruijn indices in `t` up by `k`. -/
def Term.liftN (k : ℕ) (t : Term) : Term := t.rename (· + k)
/-- Definitional expansion of `Term.liftN`. -/
theorem Term.liftN_def (k : ℕ) (t : Term) : t.liftN k = t.rename (· + k) := rfl
/-- Lifting by `0` is the identity on terms. -/
@[simp, grind =] theorem Term.liftN_zero (t : Term) : t.liftN 0 = t := by simp [Term.liftN_def]
/-- Lifting by `1` coincides with weakening `Term.wk`. -/
theorem Term.liftN_one_eq_wk (t : Term) : t.liftN 1 = t.wk := rfl
/-- Iterated lifting adds shift offsets. -/
theorem Term.liftN_add (j k : ℕ) (t : Term) : (t.liftN j).liftN k = t.liftN (j + k) := by
  simp only [Term.liftN_def, Term.rename_comp, Nat.add_assoc]

@[simp, grind =] theorem Term.wk_var (i : ℕ) : (Term.var i).wk = .var (i + 1) := rfl
@[simp, grind =] theorem Term.wk_sort (u : ℕ) : (Term.sort u).wk = .sort u := rfl
@[simp, grind =] theorem Term.wk_ax (n : ℕ) : (Term.ax n).wk = .ax n := rfl
@[simp, grind =] theorem Term.wk_pi (A B : Term) :
    (Term.pi A B).wk = .pi A.wk (B.rename (liftRename Nat.succ)) := rfl
@[simp, grind =] theorem Term.wk_lam (A t : Term) :
    (Term.lam A t).wk = .lam A.wk (t.rename (liftRename Nat.succ)) := rfl
@[simp, grind =] theorem Term.wk_app (f a : Term) : (Term.app f a).wk = .app f.wk a.wk := rfl
@[simp, grind =] theorem Term.wk_eqTy (A a b : Term) :
    (Term.eqTy A a b).wk = .eqTy A.wk a.wk b.wk := rfl
@[simp, grind =] theorem Term.wk_reflTm (A a : Term) :
    (Term.reflTm A a).wk = .reflTm A.wk a.wk := rfl
@[simp, grind =] theorem Term.wk_castTm (A B e x : Term) :
    (Term.castTm A B e x).wk = .castTm A.wk B.wk e.wk x.wk := rfl
@[simp, grind =] theorem Term.wk_eqRec (A P a b x e : Term) :
    (Term.eqRec A P a b x e).wk = .eqRec A.wk P.wk a.wk b.wk x.wk e.wk := rfl
@[simp, grind =] theorem Term.wk_propSort : propSort.wk = propSort := rfl
@[simp, grind =] theorem Term.wk_typeSort (u : ℕ) : (typeSort u).wk = typeSort u := rfl
@[simp, grind =] theorem Term.liftN_var (k i : ℕ) : (Term.var i).liftN k = .var (i + k) := rfl
@[simp, grind =] theorem Term.liftN_sort (k u : ℕ) : (Term.sort u).liftN k = .sort u := rfl
@[simp, grind =] theorem Term.liftN_ax (k n : ℕ) : (Term.ax n).liftN k = .ax n := rfl
@[simp, grind =] theorem Term.liftN_propSort (k : ℕ) : propSort.liftN k = propSort := rfl
@[simp, grind =] theorem Term.liftN_typeSort (k u : ℕ) : (typeSort u).liftN k = typeSort u := rfl

/-! ### Parallel and Single-Variable Substitution -/

/-- Lifts a parallel substitution `σ : ℕ → Term` across one binder. -/
def upSubst (σ : ℕ → Term) : ℕ → Term | 0 => .var 0 | n + 1 => (σ n).wk
@[simp, grind =] theorem upSubst_zero (σ : ℕ → Term) : upSubst σ 0 = .var 0 := rfl
@[simp, grind =] theorem upSubst_succ (σ : ℕ → Term) (n : ℕ) : upSubst σ (n + 1) = (σ n).wk := rfl

/-- Single-variable substitution map replacing `0` with `u` and decrementing higher indices. -/
def subst0Map (u : Term) : ℕ → Term | 0 => u | n + 1 => .var n
@[simp, grind =] theorem subst0Map_zero (u : Term) : subst0Map u 0 = u := rfl
@[simp, grind =] theorem subst0Map_succ (u : Term) (n : ℕ) : subst0Map u (n + 1) = .var n := rfl

/-- Applies a parallel substitution `σ : ℕ → Term` to all free de Bruijn indices of a term. -/
@[simp, grind =]
def Term.subst (σ : ℕ → Term) : Term → Term
  | .var i => σ i | .sort u => .sort u | .ax n => .ax n
  | .pi A B => .pi (A.subst σ) (B.subst (upSubst σ))
  | .lam A t => .lam (A.subst σ) (t.subst (upSubst σ))
  | .app f a => .app (f.subst σ) (a.subst σ)
  | .eqTy A a b => .eqTy (A.subst σ) (a.subst σ) (b.subst σ)
  | .reflTm A a => .reflTm (A.subst σ) (a.subst σ)
  | .castTm A B e x => .castTm (A.subst σ) (B.subst σ) (e.subst σ) (x.subst σ)
  | .eqRec A P a b x e =>
      .eqRec (A.subst σ) (P.subst σ) (a.subst σ) (b.subst σ) (x.subst σ) (e.subst σ)

/-- Substitutes `u` for de Bruijn index `0` in `t`, shifting higher free indices down by `1`. -/
def Term.subst0 (t u : Term) : Term := t.subst (subst0Map u)
/-- Definitional expansion of `Term.subst0`. -/
theorem Term.subst0_def (t u : Term) : t.subst0 u = t.subst (subst0Map u) := rfl

section SubstSimp
variable (σ : ℕ → Term) (u : Term)
@[simp, grind =] theorem Term.subst_propSort : propSort.subst σ = propSort := rfl
@[simp, grind =] theorem Term.subst_typeSort (v : ℕ) : (typeSort v).subst σ = typeSort v := rfl
@[simp, grind =] theorem Term.subst0_var_zero : (Term.var 0).subst0 u = u := rfl
@[simp, grind =] theorem Term.subst0_var_succ (n : ℕ) : (Term.var (n + 1)).subst0 u = .var n := rfl
@[simp, grind =] theorem Term.subst0_sort (v : ℕ) : (Term.sort v).subst0 u = .sort v := rfl
@[simp, grind =] theorem Term.subst0_ax (n : ℕ) : (Term.ax n).subst0 u = .ax n := rfl
@[simp, grind =] theorem Term.subst0_pi (A B : Term) :
    (Term.pi A B).subst0 u = .pi (A.subst0 u) (B.subst (upSubst (subst0Map u))) := rfl
@[simp, grind =] theorem Term.subst0_lam (A t : Term) :
    (Term.lam A t).subst0 u = .lam (A.subst0 u) (t.subst (upSubst (subst0Map u))) := rfl
@[simp, grind =] theorem Term.subst0_app (f a : Term) :
    (Term.app f a).subst0 u = .app (f.subst0 u) (a.subst0 u) := rfl
@[simp, grind =] theorem Term.subst0_eqTy (A a b : Term) :
    (Term.eqTy A a b).subst0 u = .eqTy (A.subst0 u) (a.subst0 u) (b.subst0 u) := rfl
@[simp, grind =] theorem Term.subst0_reflTm (A a : Term) :
    (Term.reflTm A a).subst0 u = .reflTm (A.subst0 u) (a.subst0 u) := rfl
@[simp, grind =] theorem Term.subst0_castTm (A B e x : Term) :
    (Term.castTm A B e x).subst0 u =
      .castTm (A.subst0 u) (B.subst0 u) (e.subst0 u) (x.subst0 u) := rfl
@[simp, grind =] theorem Term.subst0_eqRec (A P a b x e : Term) :
    (Term.eqRec A P a b x e).subst0 u =
      .eqRec (A.subst0 u) (P.subst0 u) (a.subst0 u) (b.subst0 u) (x.subst0 u) (e.subst0 u) := rfl
@[simp, grind =] theorem Term.subst0_propSort : propSort.subst0 u = propSort := rfl
@[simp, grind =] theorem Term.subst0_typeSort (v : ℕ) : (typeSort v).subst0 u = typeSort v := rfl
end SubstSimp

private lemma upSubst_var : upSubst Term.var = Term.var := by funext n; cases n <;> rfl
/-- Parallel substitution by `Term.var` is the identity on terms. -/
@[simp, grind =]
theorem Term.subst_var (t : Term) : t.subst Term.var = t := by induction t <;> simp [*, upSubst_var]

private lemma upSubst_of_rename (ρ : ℕ → ℕ) :
    upSubst (fun n ↦ Term.var (ρ n)) = fun n ↦ Term.var (liftRename ρ n) := by
  funext n; cases n <;> rfl
/-- Every renaming `t.rename ρ` coincides with parallel substitution by `fun n ↦ .var (ρ n)`. -/
theorem Term.rename_eq_subst (ρ : ℕ → ℕ) (t : Term) :
    t.rename ρ = t.subst (fun n ↦ .var (ρ n)) := by
  induction t generalizing ρ <;> simp [*, upSubst_of_rename]

private lemma upSubst_rename_comm (σ : ℕ → Term) (ρ : ℕ → ℕ) :
    (fun n ↦ (upSubst σ n).rename (liftRename ρ)) = upSubst (fun n ↦ (σ n).rename ρ) := by
  funext n; cases n <;> simp [Term.wk_def, Term.rename_comp]
/-- Renaming after parallel substitution pushes the renaming into the substitution values. -/
theorem Term.rename_subst (σ : ℕ → Term) (ρ : ℕ → ℕ) (t : Term) :
    (t.subst σ).rename ρ = t.subst (fun n ↦ (σ n).rename ρ) := by
  induction t generalizing σ ρ <;> simp [*, ← upSubst_rename_comm]

private lemma upSubst_comp_rename (ρ : ℕ → ℕ) (σ : ℕ → Term) :
    (fun n ↦ upSubst σ (liftRename ρ n)) = upSubst (fun n ↦ σ (ρ n)) := by
  funext n; cases n <;> rfl
/-- Parallel substitution after renaming composes the substitution with the renaming. -/
theorem Term.subst_rename (ρ : ℕ → ℕ) (σ : ℕ → Term) (t : Term) :
    (t.rename ρ).subst σ = t.subst (fun n ↦ σ (ρ n)) := by
  induction t generalizing ρ σ <;> simp [*, upSubst_comp_rename]

private lemma upSubst_comp (σ τ : ℕ → Term) :
    (fun n ↦ (upSubst σ n).subst (upSubst τ)) = upSubst (fun n ↦ (σ n).subst τ) := by
  funext n; cases n <;> simp [Term.wk_def, Term.subst_rename, Term.rename_subst]
/-- Associativity (composition law) for parallel de Bruijn substitutions. -/
theorem Term.subst_comp (σ τ : ℕ → Term) (t : Term) :
    (t.subst σ).subst τ = t.subst (fun n ↦ (σ n).subst τ) := by
  induction t generalizing σ τ <;> simp [*, ← upSubst_comp]

/-- Substituting at index `0` into a weakened term cancels the weakening. -/
@[simp, grind =]
theorem Term.subst0_wk (t u : Term) : t.wk.subst0 u = t := by
  simp only [Term.subst0_def, Term.wk_def, Term.subst_rename]; exact t.subst_var
/-- Substitution distribution law over single-variable substitution `subst0`. -/
theorem Term.subst_subst0 (t u : Term) (σ : ℕ → Term) :
    (t.subst0 u).subst σ = (t.subst (upSubst σ)).subst0 (u.subst σ) := by
  simp only [Term.subst0_def, Term.subst_comp]
  congr 1; funext n; cases n <;> simp [← Term.subst0_def]
/-- Renaming distribution law over single-variable substitution `subst0`. -/
theorem Term.rename_subst0 (t u : Term) (ρ : ℕ → ℕ) :
    (t.subst0 u).rename ρ = (t.rename (liftRename ρ)).subst0 (u.rename ρ) := by
  simp only [Term.subst0_def, Term.rename_subst, Term.subst_rename]
  congr 1; funext n; cases n <;> rfl

/-! ### Scoping, Non-Dependent Arrows, and Eliminator-Free Fragments -/

/-- `t.IsClosedAt k` holds when all free de Bruijn indices occurring in `t` are `< k`. -/
@[simp, grind =]
def Term.IsClosedAt (k : ℕ) : Term → Prop
  | .var i => i < k | .sort _ | .ax _ => True
  | .pi A B | .lam A B => A.IsClosedAt k ∧ B.IsClosedAt (k + 1)
  | .app f a | .reflTm f a => f.IsClosedAt k ∧ a.IsClosedAt k
  | .eqTy A a b => A.IsClosedAt k ∧ a.IsClosedAt k ∧ b.IsClosedAt k
  | .castTm A B e x => A.IsClosedAt k ∧ B.IsClosedAt k ∧ e.IsClosedAt k ∧ x.IsClosedAt k
  | .eqRec A P a b x e =>
      A.IsClosedAt k ∧ P.IsClosedAt k ∧ a.IsClosedAt k ∧ b.IsClosedAt k ∧
        x.IsClosedAt k ∧ e.IsClosedAt k

/-- A term `t` is closed (has no free de Bruijn variables) when `t.IsClosedAt 0`. -/
def Term.IsClosed (t : Term) : Prop := t.IsClosedAt 0
/-- Definitional expansion of `Term.IsClosed`. -/
theorem Term.isClosed_def (t : Term) : t.IsClosed = t.IsClosedAt 0 := rfl

@[simp] theorem Term.isClosedAt_propSort (k : ℕ) : propSort.IsClosedAt k := trivial
@[simp] theorem Term.isClosedAt_typeSort (k u : ℕ) : (typeSort u).IsClosedAt k := trivial
@[simp] theorem Term.not_isClosed_var (i : ℕ) : ¬ (Term.var i).IsClosed := Nat.not_lt_zero i
@[simp] theorem Term.isClosed_sort (u : ℕ) : (Term.sort u).IsClosed := trivial
@[simp] theorem Term.isClosed_ax (n : ℕ) : (Term.ax n).IsClosed := trivial
@[simp] theorem Term.isClosed_propSort : propSort.IsClosed := trivial
@[simp] theorem Term.isClosed_typeSort (u : ℕ) : (typeSort u).IsClosed := trivial

/-- Monotonicity of `Term.IsClosedAt` in the context-length bound. -/
theorem Term.IsClosedAt.mono {k l : ℕ} {t : Term} (ht : t.IsClosedAt k) (hkl : k ≤ l) :
    t.IsClosedAt l := by
  induction t generalizing k l with
  | var i => exact Nat.lt_of_lt_of_le ht hkl
  | sort _ | ax _ => trivial
  | pi A B ihA ihB | lam A B ihA ihB =>
    exact ⟨ihA ht.1 hkl, ihB ht.2 (Nat.add_le_add_right hkl 1)⟩
  | _ => grind

/-- A renaming fixing all indices `< k` acts as the identity on terms closed at depth `k`. -/
theorem Term.IsClosedAt.rename_eq {k : ℕ} {t : Term} (ht : t.IsClosedAt k) {ρ : ℕ → ℕ}
    (hρ : ∀ i < k, ρ i = i) : t.rename ρ = t := by
  induction t generalizing k ρ with
  | var i => exact congrArg Term.var (hρ i ht) | sort _ | ax _ => rfl
  | pi A B ihA ihB | lam A B ihA ihB =>
    have hρ' : ∀ i < k + 1, liftRename ρ i = i := fun i hi ↦ by
      cases i <;> [rfl; exact congrArg (· + 1) (hρ _ (Nat.lt_of_succ_lt_succ hi))]
    simp [ihA ht.1 hρ, ihB ht.2 hρ']
  | _ => simp only [Term.rename.eq_6, Term.rename.eq_7, Term.rename.eq_8, Term.rename.eq_9,
      Term.rename.eq_10]; grind

/-- A substitution fixing all indices `< k` acts as the identity on terms closed at depth `k`. -/
theorem Term.IsClosedAt.subst_eq {k : ℕ} {t : Term} (ht : t.IsClosedAt k) {σ : ℕ → Term}
    (hσ : ∀ i < k, σ i = .var i) : t.subst σ = t := by
  induction t generalizing k σ with
  | var i => exact hσ i ht | sort _ | ax _ => rfl
  | pi A B ihA ihB | lam A B ihA ihB =>
    have hσ' : ∀ i < k + 1, upSubst σ i = .var i := fun i hi ↦ by
      cases i <;> [rfl; simp [hσ _ (Nat.lt_of_succ_lt_succ hi)]]
    simp [ihA ht.1 hσ, ihB ht.2 hσ']
  | _ => simp only [Term.subst.eq_6, Term.subst.eq_7, Term.subst.eq_8, Term.subst.eq_9,
      Term.subst.eq_10]; grind

/-- Closed terms are invariant under arbitrary renamings. -/
theorem Term.IsClosed.rename_eq {t : Term} (ht : t.IsClosed) (ρ : ℕ → ℕ) : t.rename ρ = t :=
  Term.IsClosedAt.rename_eq ht fun i hi ↦ False.elim (Nat.not_lt_zero i hi)
/-- Closed terms are invariant under weakening `Term.wk`. -/
theorem Term.IsClosed.wk_eq {t : Term} (ht : t.IsClosed) : t.wk = t := ht.rename_eq Nat.succ
/-- Closed terms are invariant under iterated lifting `Term.liftN`. -/
theorem Term.IsClosed.liftN_eq {t : Term} (ht : t.IsClosed) (k : ℕ) : t.liftN k = t :=
  ht.rename_eq (· + k)
/-- Closed terms are invariant under arbitrary parallel substitutions. -/
theorem Term.IsClosed.subst_eq {t : Term} (ht : t.IsClosed) (σ : ℕ → Term) : t.subst σ = t :=
  Term.IsClosedAt.subst_eq ht fun i hi ↦ False.elim (Nat.not_lt_zero i hi)
/-- Closed terms are invariant under single-variable substitution `Term.subst0`. -/
theorem Term.IsClosed.subst0_eq {t : Term} (ht : t.IsClosed) (u : Term) : t.subst0 u = t :=
  ht.subst_eq (subst0Map u)

private lemma isClosedAt_rename_iff_of_strictMono {k l : ℕ} {ρ : ℕ → ℕ}
    (hρ : ∀ i, ρ i < l ↔ i < k) (t : Term) : (t.rename ρ).IsClosedAt l ↔ t.IsClosedAt k := by
  induction t generalizing k l ρ with
  | var i => exact hρ i | sort _ | ax _ => simp
  | pi A B ihA ihB | lam A B ihA ihB =>
    have hρ' : ∀ i, liftRename ρ i < l + 1 ↔ i < k + 1 := fun i ↦ by
      cases i <;> simp [Nat.succ_lt_succ_iff, hρ]
    simp [ihA hρ, ihB hρ']
  | _ => simp only [Term.rename.eq_6, Term.rename.eq_7, Term.rename.eq_8, Term.rename.eq_9,
      Term.rename.eq_10, Term.IsClosedAt.eq_6, Term.IsClosedAt.eq_7, Term.IsClosedAt.eq_8,
      Term.IsClosedAt.eq_9, Term.IsClosedAt.eq_10]; grind

@[simp, grind =] theorem Term.isClosedAt_wk_iff (k : ℕ) (t : Term) :
    t.wk.IsClosedAt (k + 1) ↔ t.IsClosedAt k :=
  isClosedAt_rename_iff_of_strictMono (fun _ ↦ Nat.succ_lt_succ_iff) t

/-- Non-dependent function type `A → B`, encoded as `.pi A B.wk`. -/
def arrow (A B : Term) : Term := .pi A B.wk
/-- Definitional expansion of `arrow`. -/
theorem arrow_def (A B : Term) : arrow A B = .pi A B.wk := rfl
@[simp, grind =] theorem rename_arrow (ρ : ℕ → ℕ) (A B : Term) :
    (arrow A B).rename ρ = arrow (A.rename ρ) (B.rename ρ) := by
  simp only [arrow_def, Term.rename.eq_4, Term.wk_def, Term.rename_comp]; rfl
@[simp, grind =] theorem wk_arrow (A B : Term) : (arrow A B).wk = arrow A.wk B.wk :=
  rename_arrow Nat.succ A B
@[simp, grind =] theorem liftN_arrow (k : ℕ) (A B : Term) :
    (arrow A B).liftN k = arrow (A.liftN k) (B.liftN k) := rename_arrow (· + k) A B
@[simp, grind =] theorem subst_arrow (σ : ℕ → Term) (A B : Term) :
    (arrow A B).subst σ = arrow (A.subst σ) (B.subst σ) := by
  simp only [arrow_def, Term.subst.eq_4, Term.wk_def, Term.subst_rename, Term.rename_subst]; rfl
@[simp, grind =] theorem subst0_arrow (u A B : Term) :
    (arrow A B).subst0 u = arrow (A.subst0 u) (B.subst0 u) := subst_arrow (subst0Map u) A B
@[simp, grind =] theorem isClosedAt_arrow_iff (k : ℕ) (A B : Term) :
    (arrow A B).IsClosedAt k ↔ A.IsClosedAt k ∧ B.IsClosedAt k := by simp [arrow_def]
@[simp, grind =] theorem isClosed_arrow_iff (A B : Term) :
    (arrow A B).IsClosed ↔ A.IsClosed ∧ B.IsClosed := by simp [Term.isClosed_def]

/-- `t.UsesNoEqRec` holds when `t` contains no occurrence of the `Term.eqRec` constructor. -/
@[simp, grind =]
def Term.UsesNoEqRec : Term → Prop
  | .var _ | .sort _ | .ax _ => True
  | .pi A B | .lam A B | .app A B | .reflTm A B => A.UsesNoEqRec ∧ B.UsesNoEqRec
  | .eqTy A a b => A.UsesNoEqRec ∧ a.UsesNoEqRec ∧ b.UsesNoEqRec
  | .castTm A B e x => A.UsesNoEqRec ∧ B.UsesNoEqRec ∧ e.UsesNoEqRec ∧ x.UsesNoEqRec
  | .eqRec _ _ _ _ _ _ => False

/-- `t.UsesNoCast` holds when `t` contains no occurrence of the `Term.castTm` constructor. -/
@[simp, grind =]
def Term.UsesNoCast : Term → Prop
  | .var _ | .sort _ | .ax _ => True
  | .pi A B | .lam A B | .app A B | .reflTm A B => A.UsesNoCast ∧ B.UsesNoCast
  | .eqTy A a b => A.UsesNoCast ∧ a.UsesNoCast ∧ b.UsesNoCast
  | .castTm _ _ _ _ => False
  | .eqRec A P a b x e =>
      A.UsesNoCast ∧ P.UsesNoCast ∧ a.UsesNoCast ∧ b.UsesNoCast ∧ x.UsesNoCast ∧ e.UsesNoCast

@[simp] theorem Term.usesNoEqRec_propSort : propSort.UsesNoEqRec := trivial
@[simp] theorem Term.usesNoEqRec_typeSort (u : ℕ) : (typeSort u).UsesNoEqRec := trivial
/-- `Term.UsesNoEqRec` is preserved (and reflected) by arbitrary renamings. -/
@[simp, grind =] theorem Term.usesNoEqRec_rename_iff (ρ : ℕ → ℕ) (t : Term) :
    (t.rename ρ).UsesNoEqRec ↔ t.UsesNoEqRec := by induction t generalizing ρ <;> simp [*]
@[simp, grind =] theorem Term.usesNoEqRec_wk_iff (t : Term) :
    t.wk.UsesNoEqRec ↔ t.UsesNoEqRec := t.usesNoEqRec_rename_iff Nat.succ
@[simp, grind =] theorem Term.usesNoEqRec_liftN_iff (k : ℕ) (t : Term) :
    (t.liftN k).UsesNoEqRec ↔ t.UsesNoEqRec := t.usesNoEqRec_rename_iff (· + k)
@[simp, grind =] theorem usesNoEqRec_arrow_iff (A B : Term) :
    (arrow A B).UsesNoEqRec ↔ A.UsesNoEqRec ∧ B.UsesNoEqRec := by simp [arrow_def]

/-- Parallel substitution preserves `Term.UsesNoEqRec` when all substituted terms satisfy it. -/
theorem Term.UsesNoEqRec.subst {t : Term} (ht : t.UsesNoEqRec) {σ : ℕ → Term}
    (hσ : ∀ i, (σ i).UsesNoEqRec) : (t.subst σ).UsesNoEqRec := by
  induction t generalizing σ with
  | var i => exact hσ i
  | pi A B ihA ihB | lam A B ihA ihB =>
    refine ⟨ihA ht.1 hσ, ihB ht.2 fun i ↦ ?_⟩
    cases i <;> [trivial; exact (Term.usesNoEqRec_wk_iff _).mpr (hσ _)]
  | _ => simp_all
/-- Single-variable substitution preserves `Term.UsesNoEqRec`. -/
theorem Term.UsesNoEqRec.subst0 {t u : Term} (ht : t.UsesNoEqRec) (hu : u.UsesNoEqRec) :
    (t.subst0 u).UsesNoEqRec := ht.subst fun i ↦ by cases i <;> [exact hu; trivial]

@[simp] theorem Term.usesNoCast_propSort : propSort.UsesNoCast := trivial
@[simp] theorem Term.usesNoCast_typeSort (u : ℕ) : (typeSort u).UsesNoCast := trivial
/-- `Term.UsesNoCast` is preserved (and reflected) by arbitrary renamings. -/
@[simp, grind =] theorem Term.usesNoCast_rename_iff (ρ : ℕ → ℕ) (t : Term) :
    (t.rename ρ).UsesNoCast ↔ t.UsesNoCast := by induction t generalizing ρ <;> simp [*]
@[simp, grind =] theorem Term.usesNoCast_wk_iff (t : Term) :
    t.wk.UsesNoCast ↔ t.UsesNoCast := t.usesNoCast_rename_iff Nat.succ
@[simp, grind =] theorem Term.usesNoCast_liftN_iff (k : ℕ) (t : Term) :
    (t.liftN k).UsesNoCast ↔ t.UsesNoCast := t.usesNoCast_rename_iff (· + k)
@[simp, grind =] theorem usesNoCast_arrow_iff (A B : Term) :
    (arrow A B).UsesNoCast ↔ A.UsesNoCast ∧ B.UsesNoCast := by simp [arrow_def]

/-- Parallel substitution preserves `Term.UsesNoCast` when all substituted terms satisfy it. -/
theorem Term.UsesNoCast.subst {t : Term} (ht : t.UsesNoCast) {σ : ℕ → Term}
    (hσ : ∀ i, (σ i).UsesNoCast) : (t.subst σ).UsesNoCast := by
  induction t generalizing σ with
  | var i => exact hσ i
  | pi A B ihA ihB | lam A B ihA ihB =>
    refine ⟨ihA ht.1 hσ, ihB ht.2 fun i ↦ ?_⟩
    cases i <;> [trivial; exact (Term.usesNoCast_wk_iff _).mpr (hσ _)]
  | _ => simp_all
/-- Single-variable substitution preserves `Term.UsesNoCast`. -/
theorem Term.UsesNoCast.subst0 {t u : Term} (ht : t.UsesNoCast) (hu : u.UsesNoCast) :
    (t.subst0 u).UsesNoCast := ht.subst fun i ↦ by cases i <;> [exact hu; trivial]

/-! ### Syntactic and Conversion-Based Reduction Systems -/

/-- One-step syntactic weak-head reduction, firing head $\beta$-redexes and syntactic endpoint-equal
`castTm` / `eqRec` redexes, and reducing in the function position of applications. -/
inductive WhStep : Term → Term → Prop
  | beta (A t u : Term) : WhStep (.app (.lam A t) u) (t.subst0 u)
  | cast_refl (A e x : Term) : WhStep (.castTm A A e x) x
  | eqRec_refl (A P a x e : Term) : WhStep (.eqRec A P a a x e) x
  | app_fn {f f' : Term} (a : Term) : WhStep f f' → WhStep (.app f a) (.app f' a)

/-- One-step full contextual syntactic reduction, closing `WhStep` head contractions under all
term constructors. -/
inductive SynStep : Term → Term → Prop
  | beta (A t u : Term) : SynStep (.app (.lam A t) u) (t.subst0 u)
  | cast_refl (A e x : Term) : SynStep (.castTm A A e x) x
  | eqRec_refl (A P a x e : Term) : SynStep (.eqRec A P a a x e) x
  | pi_dom {A A' : Term} (B : Term) : SynStep A A' → SynStep (.pi A B) (.pi A' B)
  | pi_cod (A : Term) {B B' : Term} : SynStep B B' → SynStep (.pi A B) (.pi A B')
  | lam_dom {A A' : Term} (t : Term) : SynStep A A' → SynStep (.lam A t) (.lam A' t)
  | lam_body (A : Term) {t t' : Term} : SynStep t t' → SynStep (.lam A t) (.lam A t')
  | app_fn {f f' : Term} (a : Term) : SynStep f f' → SynStep (.app f a) (.app f' a)
  | app_arg (f : Term) {a a' : Term} : SynStep a a' → SynStep (.app f a) (.app f a')
  | eqTy_ty {A A' : Term} (a b : Term) : SynStep A A' → SynStep (.eqTy A a b) (.eqTy A' a b)
  | eqTy_lhs (A : Term) {a a' : Term} (b : Term) :
      SynStep a a' → SynStep (.eqTy A a b) (.eqTy A a' b)
  | eqTy_rhs (A a : Term) {b b' : Term} : SynStep b b' → SynStep (.eqTy A a b) (.eqTy A a b')
  | reflTm_ty {A A' : Term} (a : Term) : SynStep A A' → SynStep (.reflTm A a) (.reflTm A' a)
  | reflTm_arg (A : Term) {a a' : Term} : SynStep a a' → SynStep (.reflTm A a) (.reflTm A a')
  | castTm_src {A A'} (B e x) : SynStep A A' → SynStep (.castTm A B e x) (.castTm A' B e x)
  | castTm_dst (A) {B B'} (e x) : SynStep B B' → SynStep (.castTm A B e x) (.castTm A B' e x)
  | castTm_eq (A B) {e e'} (x) : SynStep e e' → SynStep (.castTm A B e x) (.castTm A B e' x)
  | castTm_arg (A B e) {x x'} : SynStep x x' → SynStep (.castTm A B e x) (.castTm A B e x')
  | eqRec_ty {A A'} (P a b x e) :
      SynStep A A' → SynStep (.eqRec A P a b x e) (.eqRec A' P a b x e)
  | eqRec_motive (A) {P P'} (a b x e) :
      SynStep P P' → SynStep (.eqRec A P a b x e) (.eqRec A P' a b x e)
  | eqRec_lhs (A P) {a a'} (b x e) :
      SynStep a a' → SynStep (.eqRec A P a b x e) (.eqRec A P a' b x e)
  | eqRec_rhs (A P a) {b b'} (x e) :
      SynStep b b' → SynStep (.eqRec A P a b x e) (.eqRec A P a b' x e)
  | eqRec_base (A P a b) {x x'} (e) :
      SynStep x x' → SynStep (.eqRec A P a b x e) (.eqRec A P a b x' e)
  | eqRec_eq (A P a b x) {e e'} :
      SynStep e e' → SynStep (.eqRec A P a b x e) (.eqRec A P a b x e')

mutual

/-- One-step contextual reduction for Werner's proof-irrelevant equality, where `castTm` and
`eqRec` contract whenever their endpoints are definitionally convertible (`Conv`) without
inspecting the equality proof term `e`. -/
inductive ConvStep : Term → Term → Prop
  | beta (A t u : Term) : ConvStep (.app (.lam A t) u) (t.subst0 u)
  | cast_conv {A B : Term} (e x : Term) : Conv A B → ConvStep (.castTm A B e x) x
  | eqRec_conv (A P : Term) {a b : Term} (x e : Term) : Conv a b → ConvStep (.eqRec A P a b x e) x
  | pi_dom {A A' : Term} (B : Term) : ConvStep A A' → ConvStep (.pi A B) (.pi A' B)
  | pi_cod (A : Term) {B B' : Term} : ConvStep B B' → ConvStep (.pi A B) (.pi A B')
  | lam_dom {A A' : Term} (t : Term) : ConvStep A A' → ConvStep (.lam A t) (.lam A' t)
  | lam_body (A : Term) {t t' : Term} : ConvStep t t' → ConvStep (.lam A t) (.lam A t')
  | app_fn {f f' : Term} (a : Term) : ConvStep f f' → ConvStep (.app f a) (.app f' a)
  | app_arg (f : Term) {a a' : Term} : ConvStep a a' → ConvStep (.app f a) (.app f a')
  | eqTy_ty {A A' : Term} (a b : Term) : ConvStep A A' → ConvStep (.eqTy A a b) (.eqTy A' a b)
  | eqTy_lhs (A : Term) {a a' : Term} (b : Term) :
      ConvStep a a' → ConvStep (.eqTy A a b) (.eqTy A a' b)
  | eqTy_rhs (A a : Term) {b b' : Term} : ConvStep b b' → ConvStep (.eqTy A a b) (.eqTy A a b')
  | reflTm_ty {A A' : Term} (a : Term) : ConvStep A A' → ConvStep (.reflTm A a) (.reflTm A' a)
  | reflTm_arg (A : Term) {a a' : Term} : ConvStep a a' → ConvStep (.reflTm A a) (.reflTm A a')
  | castTm_src {A A'} (B e x) : ConvStep A A' → ConvStep (.castTm A B e x) (.castTm A' B e x)
  | castTm_dst (A) {B B'} (e x) : ConvStep B B' → ConvStep (.castTm A B e x) (.castTm A B' e x)
  | castTm_eq (A B) {e e'} (x) : ConvStep e e' → ConvStep (.castTm A B e x) (.castTm A B e' x)
  | castTm_arg (A B e) {x x'} : ConvStep x x' → ConvStep (.castTm A B e x) (.castTm A B e x')
  | eqRec_ty {A A'} (P a b x e) :
      ConvStep A A' → ConvStep (.eqRec A P a b x e) (.eqRec A' P a b x e)
  | eqRec_motive (A) {P P'} (a b x e) :
      ConvStep P P' → ConvStep (.eqRec A P a b x e) (.eqRec A P' a b x e)
  | eqRec_lhs (A P) {a a'} (b x e) :
      ConvStep a a' → ConvStep (.eqRec A P a b x e) (.eqRec A P a' b x e)
  | eqRec_rhs (A P a) {b b'} (x e) :
      ConvStep b b' → ConvStep (.eqRec A P a b x e) (.eqRec A P a b' x e)
  | eqRec_base (A P a b) {x x'} (e) :
      ConvStep x x' → ConvStep (.eqRec A P a b x e) (.eqRec A P a b x' e)
  | eqRec_eq (A P a b x) {e e'} :
      ConvStep e e' → ConvStep (.eqRec A P a b x e) (.eqRec A P a b x e')

/-- Untyped definitional conversion generated as the reflexive-symmetric-transitive closure of
`ConvStep`, mutually defined with `ConvStep`. -/
inductive Conv : Term → Term → Prop
  | step {t u : Term} : ConvStep t u → Conv t u
  | refl (t : Term) : Conv t t
  | symm {t u : Term} : Conv t u → Conv u t
  | trans {t u v : Term} : Conv t u → Conv u v → Conv t v

end

@[elab_as_elim]
private theorem Conv.ind {motive : (t u : Term) → Conv t u → Prop}
    (step : ∀ {t u} (hs : ConvStep t u), motive t u (.step hs)) (refl : ∀ t, motive t t (.refl t))
    (symm : ∀ {t u} (hc : Conv t u), motive t u hc → motive u t (.symm hc))
    (trans : ∀ {t u v} (h₁ : Conv t u) (h₂ : Conv u v),
      motive t u h₁ → motive u v h₂ → motive t v (.trans h₁ h₂))
    {t u : Term} (h : Conv t u) : motive t u h := by
  refine @Conv.rec (fun _ _ _ ↦ True) motive
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun hs _ ↦ step hs) refl (fun hc ih ↦ symm hc ih)
    (fun h₁ h₂ ih₁ ih₂ ↦ trans h₁ h₂ ih₁ ih₂) t u h <;> intros <;> trivial

/-- One-step conversion-based weak-head reduction, firing `castTm` and `eqRec` whenever their
endpoints satisfy `Conv`. -/
inductive ConvWhStep : Term → Term → Prop
  | beta (A t u : Term) : ConvWhStep (.app (.lam A t) u) (t.subst0 u)
  | cast_conv {A B : Term} (e x : Term) : Conv A B → ConvWhStep (.castTm A B e x) x
  | eqRec_conv (A P : Term) {a b : Term} (x e : Term) : Conv a b → ConvWhStep (.eqRec A P a b x e) x
  | app_fn {f f' : Term} (a : Term) : ConvWhStep f f' → ConvWhStep (.app f a) (.app f' a)

/-- A term `t` is in normal form for a one-step reduction `r` if no `u` satisfies `r t u`. -/
def IsNormalForm (r : Term → Term → Prop) (t : Term) : Prop := ∀ u, ¬ r t u

/-- Characterization of `IsNormalForm r t`. -/
theorem isNormalForm_iff {r : Term → Term → Prop} {t : Term} :
    IsNormalForm r t ↔ ∀ u, ¬ r t u := Iff.rfl

/-- A term `u` is a normal form of `t` under `r` if `Relation.ReflTransGen r t u` and
`IsNormalForm r u`. -/
def HasNormalForm (r : Term → Term → Prop) (t u : Term) : Prop :=
  Relation.ReflTransGen r t u ∧ IsNormalForm r u

/-- A normal form admits no nontrivial multi-step reductions under `r`. -/
theorem eq_of_isNormalForm_of_reflTransGen {r : Term → Term → Prop} {t u : Term}
    (ht : IsNormalForm r t) (htu : Relation.ReflTransGen r t u) : t = u :=
  ((Relation.reflTransGen_iff_eq ht).mp htu).symm

/-- A term is in syntactic weak head normal form (`IsWHNF`) if it admits no `WhStep` reduct. -/
def IsWHNF (t : Term) : Prop := IsNormalForm WhStep t
/-- Definitional expansion of `IsWHNF`. -/
theorem isWHNF_def (t : Term) : IsWHNF t = IsNormalForm WhStep t := rfl
@[simp, grind =] theorem isWHNF_iff {t : Term} : IsWHNF t ↔ ∀ u, ¬ WhStep t u := Iff.rfl

/-- A term is in conversion-based weak head normal form (`IsConvWHNF`) if it admits no `ConvWhStep`
reduct. -/
def IsConvWHNF (t : Term) : Prop := IsNormalForm ConvWhStep t
/-- Definitional expansion of `IsConvWHNF`. -/
theorem isConvWHNF_def (t : Term) : IsConvWHNF t = IsNormalForm ConvWhStep t := rfl
@[simp, grind =] theorem isConvWHNF_iff {t : Term} : IsConvWHNF t ↔ ∀ u, ¬ ConvWhStep t u := Iff.rfl

/-- Every syntactic weak-head step is a full syntactic step. -/
theorem WhStep.to_synStep {t u : Term} (h : WhStep t u) : SynStep t u := by
  induction h with
  | beta A b a => exact .beta A b a | cast_refl A e x => exact .cast_refl A e x
  | eqRec_refl A P a x e => exact .eqRec_refl A P a x e | app_fn a _ ih => exact .app_fn a ih

/-- Every syntactic weak-head step is a conversion-based weak-head step. -/
theorem WhStep.to_convWhStep {t u : Term} (h : WhStep t u) : ConvWhStep t u := by
  induction h with
  | beta A b a => exact .beta A b a | cast_refl A e x => exact .cast_conv e x (.refl A)
  | eqRec_refl A P a x e => exact .eqRec_conv A P x e (.refl a)
  | app_fn a _ ih => exact .app_fn a ih

/-- Every conversion-based weak-head step is a full conversion-based contextual step. -/
theorem ConvWhStep.to_convStep {t u : Term} (h : ConvWhStep t u) : ConvStep t u := by
  induction h with
  | beta A b a => exact .beta A b a | cast_conv e x hAB => exact .cast_conv e x hAB
  | eqRec_conv A P x e hab => exact .eqRec_conv A P x e hab | app_fn a _ ih => exact .app_fn a ih

/-- Every contextual syntactic step is a conversion-based contextual step. -/
theorem SynStep.to_convStep {t u : Term} (h : SynStep t u) : ConvStep t u := by
  induction h with
  | beta A b a => exact .beta A b a | cast_refl A e x => exact .cast_conv e x (.refl A)
  | eqRec_refl A P a x e => exact .eqRec_conv A P x e (.refl a)
  | pi_dom B _ ih => exact .pi_dom B ih | pi_cod A _ ih => exact .pi_cod A ih
  | lam_dom b _ ih => exact .lam_dom b ih | lam_body A _ ih => exact .lam_body A ih
  | app_fn a _ ih => exact .app_fn a ih | app_arg f _ ih => exact .app_arg f ih
  | eqTy_ty a b _ ih => exact .eqTy_ty a b ih | eqTy_lhs A b _ ih => exact .eqTy_lhs A b ih
  | eqTy_rhs A a _ ih => exact .eqTy_rhs A a ih
  | reflTm_ty a _ ih => exact .reflTm_ty a ih | reflTm_arg A _ ih => exact .reflTm_arg A ih
  | castTm_src B e x _ ih => exact .castTm_src B e x ih
  | castTm_dst A e x _ ih => exact .castTm_dst A e x ih
  | castTm_eq A B x _ ih => exact .castTm_eq A B x ih
  | castTm_arg A B e _ ih => exact .castTm_arg A B e ih
  | eqRec_ty P a b x e _ ih => exact .eqRec_ty P a b x e ih
  | eqRec_motive A a b x e _ ih => exact .eqRec_motive A a b x e ih
  | eqRec_lhs A P b x e _ ih => exact .eqRec_lhs A P b x e ih
  | eqRec_rhs A P a x e _ ih => exact .eqRec_rhs A P a x e ih
  | eqRec_base A P a b e _ ih => exact .eqRec_base A P a b e ih
  | eqRec_eq A P a b x _ ih => exact .eqRec_eq A P a b x ih

/-- Every syntactic weak-head step is a conversion-based contextual step. -/
theorem WhStep.to_convStep {t u : Term} (h : WhStep t u) : ConvStep t u :=
  h.to_convWhStep.to_convStep

/-- Multi-step inclusion `ReflTransGen WhStep ≤ ReflTransGen SynStep`. -/
theorem WhStep.reflTransGen_to_synStep {t u : Term} (h : Relation.ReflTransGen WhStep t u) :
    Relation.ReflTransGen SynStep t u :=
  Relation.ReflTransGen.mono (fun _ _ hs ↦ WhStep.to_synStep hs) t u h
/-- Multi-step inclusion `ReflTransGen WhStep ≤ ReflTransGen ConvWhStep`. -/
theorem WhStep.reflTransGen_to_convWhStep {t u : Term} (h : Relation.ReflTransGen WhStep t u) :
    Relation.ReflTransGen ConvWhStep t u :=
  Relation.ReflTransGen.mono (fun _ _ hs ↦ WhStep.to_convWhStep hs) t u h
/-- Multi-step inclusion `ReflTransGen ConvWhStep ≤ ReflTransGen ConvStep`. -/
theorem ConvWhStep.reflTransGen_to_convStep {t u : Term}
    (h : Relation.ReflTransGen ConvWhStep t u) : Relation.ReflTransGen ConvStep t u :=
  Relation.ReflTransGen.mono (fun _ _ hs ↦ ConvWhStep.to_convStep hs) t u h
/-- Multi-step inclusion `ReflTransGen SynStep ≤ ReflTransGen ConvStep`. -/
theorem SynStep.reflTransGen_to_convStep {t u : Term} (h : Relation.ReflTransGen SynStep t u) :
    Relation.ReflTransGen ConvStep t u :=
  Relation.ReflTransGen.mono (fun _ _ hs ↦ SynStep.to_convStep hs) t u h
/-- Multi-step inclusion `ReflTransGen WhStep ≤ ReflTransGen ConvStep`. -/
theorem WhStep.reflTransGen_to_convStep {t u : Term} (h : Relation.ReflTransGen WhStep t u) :
    Relation.ReflTransGen ConvStep t u :=
  Relation.ReflTransGen.mono (fun _ _ hs ↦ WhStep.to_convStep hs) t u h
/-- Nonempty multi-step inclusion `TransGen WhStep ≤ TransGen SynStep`. -/
theorem WhStep.transGen_to_synStep {t u : Term} (h : Relation.TransGen WhStep t u) :
    Relation.TransGen SynStep t u :=
  Relation.TransGen.mono (fun _ _ hs ↦ WhStep.to_synStep hs) t u h
/-- Nonempty multi-step inclusion `TransGen WhStep ≤ TransGen ConvWhStep`. -/
theorem WhStep.transGen_to_convWhStep {t u : Term} (h : Relation.TransGen WhStep t u) :
    Relation.TransGen ConvWhStep t u :=
  Relation.TransGen.mono (fun _ _ hs ↦ WhStep.to_convWhStep hs) t u h
/-- Nonempty multi-step inclusion `TransGen ConvWhStep ≤ TransGen ConvStep`. -/
theorem ConvWhStep.transGen_to_convStep {t u : Term} (h : Relation.TransGen ConvWhStep t u) :
    Relation.TransGen ConvStep t u :=
  Relation.TransGen.mono (fun _ _ hs ↦ ConvWhStep.to_convStep hs) t u h
/-- Nonempty multi-step inclusion `TransGen SynStep ≤ TransGen ConvStep`. -/
theorem SynStep.transGen_to_convStep {t u : Term} (h : Relation.TransGen SynStep t u) :
    Relation.TransGen ConvStep t u :=
  Relation.TransGen.mono (fun _ _ hs ↦ SynStep.to_convStep hs) t u h
/-- Nonempty multi-step inclusion `TransGen WhStep ≤ TransGen ConvStep`. -/
theorem WhStep.transGen_to_convStep {t u : Term} (h : Relation.TransGen WhStep t u) :
    Relation.TransGen ConvStep t u :=
  Relation.TransGen.mono (fun _ _ hs ↦ WhStep.to_convStep hs) t u h

/-- Every conversion-based WHNF is also a syntactic WHNF. -/
theorem IsConvWHNF.isWHNF {t : Term} (h : IsConvWHNF t) : IsWHNF t :=
  fun u hstep ↦ h u hstep.to_convWhStep
/-- A term admitting a `WhStep` is not in syntactic WHNF. -/
theorem not_isWHNF_of_whStep {t u : Term} (h : WhStep t u) : ¬ IsWHNF t := fun hn ↦ hn u h
/-- A term admitting a `WhStep` is not in conversion-based WHNF. -/
theorem not_isConvWHNF_of_whStep {t u : Term} (h : WhStep t u) : ¬ IsConvWHNF t :=
  fun hn ↦ hn u h.to_convWhStep
/-- A term admitting a `ConvWhStep` is not in conversion-based WHNF. -/
theorem not_isConvWHNF_of_convWhStep {t u : Term} (h : ConvWhStep t u) : ¬ IsConvWHNF t :=
  fun hn ↦ hn u h
/-- A term admitting a `WhStep` is not in `SynStep` normal form. -/
theorem not_isNormalForm_synStep_of_whStep {t u : Term} (h : WhStep t u) :
    ¬ IsNormalForm SynStep t := fun hn ↦ hn u h.to_synStep
/-- A term admitting a `WhStep` is not in `ConvStep` normal form. -/
theorem not_isNormalForm_convStep_of_whStep {t u : Term} (h : WhStep t u) :
    ¬ IsNormalForm ConvStep t := fun hn ↦ hn u h.to_convStep

/-- Equivalence between `Conv` and the equivalence closure `Relation.EqvGen ConvStep`. -/
theorem conv_iff_eqvGen_convStep {t u : Term} : Conv t u ↔ Relation.EqvGen ConvStep t u := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h using Conv.ind with
    | step hs => exact .rel _ _ hs | refl x => exact .refl x
    | symm _ ih => exact .symm _ _ ih | trans _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  · induction h with
    | rel _ _ hs => exact .step hs | refl x => exact .refl x
    | symm _ _ _ ih => exact .symm ih | trans _ _ _ _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Multi-step `ConvStep` reduction implies conversion `Conv`. -/
theorem Conv.of_reflTransGen_convStep {t u : Term} (h : Relation.ReflTransGen ConvStep t u) :
    Conv t u := conv_iff_eqvGen_convStep.mpr (Relation.EqvGen.reflTransGen_le_eqvGen ConvStep t u h)

/-- Head $\beta$-conversion rule in `Conv`. -/
theorem Conv.beta (A t u : Term) : Conv (.app (.lam A t) u) (t.subst0 u) := .step (.beta A t u)

private lemma conv_congr₁ (f : Term → Term) (hf : ∀ {x y}, ConvStep x y → ConvStep (f x) (f y))
    {a b : Term} (h : Conv a b) : Conv (f a) (f b) := by
  induction h using Conv.ind with
  | step hs => exact .step (hf hs) | refl x => exact .refl (f x)
  | symm _ ih => exact .symm ih | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Congruence of `Conv` under `Term.pi`. -/
theorem Conv.pi {A₁ A₂ B₁ B₂ : Term} (hA : Conv A₁ A₂) (hB : Conv B₁ B₂) :
    Conv (.pi A₁ B₁) (.pi A₂ B₂) :=
  (conv_congr₁ (fun x ↦ .pi x B₁) (ConvStep.pi_dom B₁) hA).trans
    (conv_congr₁ (fun y ↦ .pi A₂ y) (ConvStep.pi_cod A₂) hB)
/-- Congruence of `Conv` under `Term.lam`. -/
theorem Conv.lam {A₁ A₂ t₁ t₂ : Term} (hA : Conv A₁ A₂) (ht : Conv t₁ t₂) :
    Conv (.lam A₁ t₁) (.lam A₂ t₂) :=
  (conv_congr₁ (fun x ↦ .lam x t₁) (ConvStep.lam_dom t₁) hA).trans
    (conv_congr₁ (fun y ↦ .lam A₂ y) (ConvStep.lam_body A₂) ht)
/-- Congruence of `Conv` under `Term.app`. -/
theorem Conv.app {f₁ f₂ a₁ a₂ : Term} (hf : Conv f₁ f₂) (ha : Conv a₁ a₂) :
    Conv (.app f₁ a₁) (.app f₂ a₂) :=
  (conv_congr₁ (fun x ↦ .app x a₁) (ConvStep.app_fn a₁) hf).trans
    (conv_congr₁ (fun y ↦ .app f₂ y) (ConvStep.app_arg f₂) ha)
/-- Congruence of `Conv` under `Term.eqTy`. -/
theorem Conv.eqTy {A₁ A₂ a₁ a₂ b₁ b₂ : Term} (hA : Conv A₁ A₂) (ha : Conv a₁ a₂)
    (hb : Conv b₁ b₂) : Conv (.eqTy A₁ a₁ b₁) (.eqTy A₂ a₂ b₂) :=
  ((conv_congr₁ (fun x ↦ .eqTy x a₁ b₁) (ConvStep.eqTy_ty a₁ b₁) hA).trans
    (conv_congr₁ (fun x ↦ .eqTy A₂ x b₁) (ConvStep.eqTy_lhs A₂ b₁) ha)).trans
    (conv_congr₁ (fun x ↦ .eqTy A₂ a₂ x) (ConvStep.eqTy_rhs A₂ a₂) hb)
/-- Congruence of `Conv` under `Term.reflTm`. -/
theorem Conv.reflTm {A₁ A₂ a₁ a₂ : Term} (hA : Conv A₁ A₂) (ha : Conv a₁ a₂) :
    Conv (.reflTm A₁ a₁) (.reflTm A₂ a₂) :=
  (conv_congr₁ (fun x ↦ .reflTm x a₁) (ConvStep.reflTm_ty a₁) hA).trans
    (conv_congr₁ (fun y ↦ .reflTm A₂ y) (ConvStep.reflTm_arg A₂) ha)
/-- Congruence of `Conv` under `Term.castTm`. -/
theorem Conv.castTm {A₁ A₂ B₁ B₂ e₁ e₂ x₁ x₂ : Term} (hA : Conv A₁ A₂) (hB : Conv B₁ B₂)
    (he : Conv e₁ e₂) (hx : Conv x₁ x₂) :
    Conv (.castTm A₁ B₁ e₁ x₁) (.castTm A₂ B₂ e₂ x₂) :=
  (((conv_congr₁ (fun z ↦ .castTm z B₁ e₁ x₁) (ConvStep.castTm_src B₁ e₁ x₁) hA).trans
    (conv_congr₁ (fun z ↦ .castTm A₂ z e₁ x₁) (ConvStep.castTm_dst A₂ e₁ x₁) hB)).trans
    (conv_congr₁ (fun z ↦ .castTm A₂ B₂ z x₁) (ConvStep.castTm_eq A₂ B₂ x₁) he)).trans
    (conv_congr₁ (fun z ↦ .castTm A₂ B₂ e₂ z) (ConvStep.castTm_arg A₂ B₂ e₂) hx)
/-- Congruence of `Conv` under `Term.eqRec`. -/
theorem Conv.eqRec {A₁ A₂ P₁ P₂ a₁ a₂ b₁ b₂ x₁ x₂ e₁ e₂ : Term}
    (hA : Conv A₁ A₂) (hP : Conv P₁ P₂) (ha : Conv a₁ a₂) (hb : Conv b₁ b₂)
    (hx : Conv x₁ x₂) (he : Conv e₁ e₂) :
    Conv (.eqRec A₁ P₁ a₁ b₁ x₁ e₁) (.eqRec A₂ P₂ a₂ b₂ x₂ e₂) :=
  (((((conv_congr₁ (fun z ↦ .eqRec z P₁ a₁ b₁ x₁ e₁)
        (ConvStep.eqRec_ty P₁ a₁ b₁ x₁ e₁) hA).trans
      (conv_congr₁ (fun z ↦ .eqRec A₂ z a₁ b₁ x₁ e₁)
        (ConvStep.eqRec_motive A₂ a₁ b₁ x₁ e₁) hP)).trans
      (conv_congr₁ (fun z ↦ .eqRec A₂ P₂ z b₁ x₁ e₁)
        (ConvStep.eqRec_lhs A₂ P₂ b₁ x₁ e₁) ha)).trans
      (conv_congr₁ (fun z ↦ .eqRec A₂ P₂ a₂ z x₁ e₁)
        (ConvStep.eqRec_rhs A₂ P₂ a₂ x₁ e₁) hb)).trans
      (conv_congr₁ (fun z ↦ .eqRec A₂ P₂ a₂ b₂ z e₁)
        (ConvStep.eqRec_base A₂ P₂ a₂ b₂ e₁) hx)).trans
      (conv_congr₁ (fun z ↦ .eqRec A₂ P₂ a₂ b₂ x₂ z)
        (ConvStep.eqRec_eq A₂ P₂ a₂ b₂ x₂) he)

/-- Stability of `SynStep` under parallel substitution. -/
theorem SynStep.subst {t u : Term} (h : SynStep t u) (σ : ℕ → Term) :
    SynStep (t.subst σ) (u.subst σ) := by
  induction h generalizing σ with
  | beta A b a =>
    rw [Term.subst_subst0]; exact .beta (A.subst σ) (b.subst (upSubst σ)) (a.subst σ)
  | cast_refl A e x => exact .cast_refl (A.subst σ) (e.subst σ) (x.subst σ)
  | eqRec_refl A P a x e =>
    exact .eqRec_refl (A.subst σ) (P.subst σ) (a.subst σ) (x.subst σ) (e.subst σ)
  | pi_dom B _ ih => exact .pi_dom (B.subst (upSubst σ)) (ih σ)
  | pi_cod A _ ih => exact .pi_cod (A.subst σ) (ih (upSubst σ))
  | lam_dom b _ ih => exact .lam_dom (b.subst (upSubst σ)) (ih σ)
  | lam_body A _ ih => exact .lam_body (A.subst σ) (ih (upSubst σ))
  | app_fn a _ ih => exact .app_fn (a.subst σ) (ih σ)
  | app_arg f _ ih => exact .app_arg (f.subst σ) (ih σ)
  | eqTy_ty a b _ ih => exact .eqTy_ty (a.subst σ) (b.subst σ) (ih σ)
  | eqTy_lhs A b _ ih => exact .eqTy_lhs (A.subst σ) (b.subst σ) (ih σ)
  | eqTy_rhs A a _ ih => exact .eqTy_rhs (A.subst σ) (a.subst σ) (ih σ)
  | reflTm_ty a _ ih => exact .reflTm_ty (a.subst σ) (ih σ)
  | reflTm_arg A _ ih => exact .reflTm_arg (A.subst σ) (ih σ)
  | castTm_src B e x _ ih => exact .castTm_src (B.subst σ) (e.subst σ) (x.subst σ) (ih σ)
  | castTm_dst A e x _ ih => exact .castTm_dst (A.subst σ) (e.subst σ) (x.subst σ) (ih σ)
  | castTm_eq A B x _ ih => exact .castTm_eq (A.subst σ) (B.subst σ) (x.subst σ) (ih σ)
  | castTm_arg A B e _ ih => exact .castTm_arg (A.subst σ) (B.subst σ) (e.subst σ) (ih σ)
  | eqRec_ty P a b x e _ ih =>
    exact .eqRec_ty (P.subst σ) (a.subst σ) (b.subst σ) (x.subst σ) (e.subst σ) (ih σ)
  | eqRec_motive A a b x e _ ih =>
    exact .eqRec_motive (A.subst σ) (a.subst σ) (b.subst σ) (x.subst σ) (e.subst σ) (ih σ)
  | eqRec_lhs A P b x e _ ih =>
    exact .eqRec_lhs (A.subst σ) (P.subst σ) (b.subst σ) (x.subst σ) (e.subst σ) (ih σ)
  | eqRec_rhs A P a x e _ ih =>
    exact .eqRec_rhs (A.subst σ) (P.subst σ) (a.subst σ) (x.subst σ) (e.subst σ) (ih σ)
  | eqRec_base A P a b e _ ih =>
    exact .eqRec_base (A.subst σ) (P.subst σ) (a.subst σ) (b.subst σ) (e.subst σ) (ih σ)
  | eqRec_eq A P a b x _ ih =>
    exact .eqRec_eq (A.subst σ) (P.subst σ) (a.subst σ) (b.subst σ) (x.subst σ) (ih σ)

/-- Stability of `SynStep` under de Bruijn renaming. -/
theorem SynStep.rename {t u : Term} (h : SynStep t u) (ρ : ℕ → ℕ) :
    SynStep (t.rename ρ) (u.rename ρ) := by
  rw [Term.rename_eq_subst, Term.rename_eq_subst]; exact h.subst (fun n ↦ .var (ρ n))
/-- Stability of `SynStep` under weakening `Term.wk`. -/
theorem SynStep.wk {t u : Term} (h : SynStep t u) : SynStep t.wk u.wk := h.rename Nat.succ
/-- Stability of `SynStep` under iterated lifting `Term.liftN`. -/
theorem SynStep.liftN {t u : Term} (h : SynStep t u) (k : ℕ) : SynStep (t.liftN k) (u.liftN k) :=
  h.rename (· + k)
/-- Stability of `SynStep` under single-variable substitution `Term.subst0`. -/
theorem SynStep.subst0 {t u : Term} (h : SynStep t u) (v : Term) :
    SynStep (t.subst0 v) (u.subst0 v) := h.subst (subst0Map v)

private lemma convStep_subst_aux {t u : Term} (h : ConvStep t u) :
    ∀ σ, ConvStep (t.subst σ) (u.subst σ) :=
  @ConvStep.rec
    (fun t u _ ↦ ∀ σ, ConvStep (t.subst σ) (u.subst σ))
    (fun t u _ ↦ ∀ σ, Conv (t.subst σ) (u.subst σ))
    (fun A b a σ ↦ by
      rw [Term.subst_subst0]; exact .beta (A.subst σ) (b.subst (upSubst σ)) (a.subst σ))
    (fun e y _ ih σ ↦ .cast_conv (e.subst σ) (y.subst σ) (ih σ))
    (fun A P _ _ y e _ ih σ ↦ .eqRec_conv (A.subst σ) (P.subst σ) (y.subst σ) (e.subst σ) (ih σ))
    (fun B _ ih σ ↦ .pi_dom (B.subst (upSubst σ)) (ih σ))
    (fun A _ _ _ ih σ ↦ .pi_cod (A.subst σ) (ih (upSubst σ)))
    (fun b _ ih σ ↦ .lam_dom (b.subst (upSubst σ)) (ih σ))
    (fun A _ _ _ ih σ ↦ .lam_body (A.subst σ) (ih (upSubst σ)))
    (fun a _ ih σ ↦ .app_fn (a.subst σ) (ih σ)) (fun f _ _ _ ih σ ↦ .app_arg (f.subst σ) (ih σ))
    (fun a b _ ih σ ↦ .eqTy_ty (a.subst σ) (b.subst σ) (ih σ))
    (fun A _ _ b _ ih σ ↦ .eqTy_lhs (A.subst σ) (b.subst σ) (ih σ))
    (fun A a _ _ _ ih σ ↦ .eqTy_rhs (A.subst σ) (a.subst σ) (ih σ))
    (fun a _ ih σ ↦ .reflTm_ty (a.subst σ) (ih σ))
    (fun A _ _ _ ih σ ↦ .reflTm_arg (A.subst σ) (ih σ))
    (fun B e y _ ih σ ↦ .castTm_src (B.subst σ) (e.subst σ) (y.subst σ) (ih σ))
    (fun A _ _ e y _ ih σ ↦ .castTm_dst (A.subst σ) (e.subst σ) (y.subst σ) (ih σ))
    (fun A B _ _ y _ ih σ ↦ .castTm_eq (A.subst σ) (B.subst σ) (y.subst σ) (ih σ))
    (fun A B e _ _ _ ih σ ↦ .castTm_arg (A.subst σ) (B.subst σ) (e.subst σ) (ih σ))
    (fun P a b y e _ ih σ ↦
      .eqRec_ty (P.subst σ) (a.subst σ) (b.subst σ) (y.subst σ) (e.subst σ) (ih σ))
    (fun A _ _ a b y e _ ih σ ↦
      .eqRec_motive (A.subst σ) (a.subst σ) (b.subst σ) (y.subst σ) (e.subst σ) (ih σ))
    (fun A P _ _ b y e _ ih σ ↦
      .eqRec_lhs (A.subst σ) (P.subst σ) (b.subst σ) (y.subst σ) (e.subst σ) (ih σ))
    (fun A P a _ _ y e _ ih σ ↦
      .eqRec_rhs (A.subst σ) (P.subst σ) (a.subst σ) (y.subst σ) (e.subst σ) (ih σ))
    (fun A P a b _ _ e _ ih σ ↦
      .eqRec_base (A.subst σ) (P.subst σ) (a.subst σ) (b.subst σ) (e.subst σ) (ih σ))
    (fun A P a b y _ _ _ ih σ ↦
      .eqRec_eq (A.subst σ) (P.subst σ) (a.subst σ) (b.subst σ) (y.subst σ) (ih σ))
    (fun _ ih σ ↦ .step (ih σ)) (fun y σ ↦ .refl (y.subst σ))
    (fun _ ih σ ↦ .symm (ih σ)) (fun _ _ ih₁ ih₂ σ ↦ .trans (ih₁ σ) (ih₂ σ)) t u h

/-- Stability of `ConvStep` under parallel substitution. -/
theorem ConvStep.subst {t u : Term} (h : ConvStep t u) (σ : ℕ → Term) :
    ConvStep (t.subst σ) (u.subst σ) := convStep_subst_aux h σ
/-- Stability of `Conv` under parallel substitution. -/
theorem Conv.subst {t u : Term} (h : Conv t u) (σ : ℕ → Term) :
    Conv (t.subst σ) (u.subst σ) := by
  induction h using Conv.ind with
  | step hs => exact .step (hs.subst σ) | refl y => exact .refl (y.subst σ)
  | symm _ ih => exact .symm ih | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
/-- Stability of `ConvStep` under de Bruijn renaming. -/
theorem ConvStep.rename {t u : Term} (h : ConvStep t u) (ρ : ℕ → ℕ) :
    ConvStep (t.rename ρ) (u.rename ρ) := by
  rw [Term.rename_eq_subst, Term.rename_eq_subst]; exact h.subst (fun n ↦ .var (ρ n))
/-- Stability of `ConvStep` under weakening `Term.wk`. -/
theorem ConvStep.wk {t u : Term} (h : ConvStep t u) : ConvStep t.wk u.wk := h.rename Nat.succ
/-- Stability of `ConvStep` under iterated lifting `Term.liftN`. -/
theorem ConvStep.liftN {t u : Term} (h : ConvStep t u) (k : ℕ) :
    ConvStep (t.liftN k) (u.liftN k) := h.rename (· + k)
/-- Stability of `ConvStep` under single-variable substitution `Term.subst0`. -/
theorem ConvStep.subst0 {t u : Term} (h : ConvStep t u) (v : Term) :
    ConvStep (t.subst0 v) (u.subst0 v) := h.subst (subst0Map v)
/-- Stability of `Conv` under de Bruijn renaming. -/
theorem Conv.rename {t u : Term} (h : Conv t u) (ρ : ℕ → ℕ) : Conv (t.rename ρ) (u.rename ρ) := by
  rw [Term.rename_eq_subst, Term.rename_eq_subst]; exact h.subst (fun n ↦ .var (ρ n))
/-- Stability of `Conv` under weakening `Term.wk`. -/
theorem Conv.wk {t u : Term} (h : Conv t u) : Conv t.wk u.wk := h.rename Nat.succ
/-- Stability of `Conv` under iterated lifting `Term.liftN`. -/
theorem Conv.liftN {t u : Term} (h : Conv t u) (k : ℕ) : Conv (t.liftN k) (u.liftN k) :=
  h.rename (· + k)
/-- Stability of `Conv` under single-variable substitution `Term.subst0`. -/
theorem Conv.subst0 {t u : Term} (h : Conv t u) (v : Term) : Conv (t.subst0 v) (u.subst0 v) :=
  h.subst (subst0Map v)
/-- Congruence of `Conv` under non-dependent function arrows `arrow`. -/
theorem Conv.arrow {A₁ A₂ B₁ B₂ : Term} (hA : Conv A₁ A₂) (hB : Conv B₁ B₂) :
    Conv (arrow A₁ B₁) (arrow A₂ B₂) := Conv.pi hA hB.wk

/-- Pointwise congruence of `Conv` in parallel substitutions. -/
theorem Conv.subst_congr {t₁ t₂ : Term} {σ τ : ℕ → Term} (ht : Conv t₁ t₂)
    (hστ : ∀ i, Conv (σ i) (τ i)) : Conv (t₁.subst σ) (t₂.subst τ) := by
  have hmap : ∀ s : Term, ∀ {σ' τ' : ℕ → Term},
      (∀ i, Conv (σ' i) (τ' i)) → Conv (s.subst σ') (s.subst τ') := by
    intro s; induction s with
    | var i => exact fun h ↦ h i
    | sort _ | ax _ => exact fun _ ↦ .refl _
    | pi A B ihA ihB =>
      exact fun h ↦ .pi (ihA h) (ihB fun i ↦ by cases i <;> [exact .refl _; exact (h _).wk])
    | lam A b ihA ihb =>
      exact fun h ↦ .lam (ihA h) (ihb fun i ↦ by cases i <;> [exact .refl _; exact (h _).wk])
    | app f a ihf iha => exact fun h ↦ .app (ihf h) (iha h)
    | eqTy A a b ihA iha ihb => exact fun h ↦ .eqTy (ihA h) (iha h) (ihb h)
    | reflTm A a ihA iha => exact fun h ↦ .reflTm (ihA h) (iha h)
    | castTm A B e x ihA ihB ihe ihx => exact fun h ↦ .castTm (ihA h) (ihB h) (ihe h) (ihx h)
    | eqRec A P a b x e ihA ihP iha ihb ihx ihe =>
      exact fun h ↦ .eqRec (ihA h) (ihP h) (iha h) (ihb h) (ihx h) (ihe h)
  exact (ht.subst σ).trans (hmap t₂ hστ)

/-- Joint congruence of `Conv` under single-variable substitution `Term.subst0`. -/
theorem Conv.subst0_congr {t₁ t₂ u₁ u₂ : Term} (ht : Conv t₁ t₂) (hu : Conv u₁ u₂) :
    Conv (t₁.subst0 u₁) (t₂.subst0 u₂) :=
  Conv.subst_congr ht fun i ↦ by cases i <;> [exact hu; exact .refl _]

/-- `ConvStep` preserves the `Term.UsesNoEqRec` fragment. -/
theorem ConvStep.usesNoEqRec {t u : Term} (h : ConvStep t u) (ht : t.UsesNoEqRec) :
    u.UsesNoEqRec := by
  induction t generalizing u with
  | var _ | sort _ | ax _ => cases h
  | pi _ _ ihA ihB | lam _ _ ihA ihB | reflTm _ _ ihA ihB =>
    cases h <;> [exact ⟨ihA ‹_› ht.1, ht.2⟩; exact ⟨ht.1, ihB ‹_› ht.2⟩]
  | app _ _ ihf iha =>
    cases h <;> [exact ht.1.2.subst0 ht.2; exact ⟨ihf ‹_› ht.1, ht.2⟩; exact ⟨ht.1, iha ‹_› ht.2⟩]
  | eqTy _ _ _ ihA iha ihb =>
    cases h <;> [exact ⟨ihA ‹_› ht.1, ht.2⟩; exact ⟨ht.1, iha ‹_› ht.2.1, ht.2.2⟩;
      exact ⟨ht.1, ht.2.1, ihb ‹_› ht.2.2⟩]
  | castTm _ _ _ _ ihA ihB ihe ihx =>
    cases h <;> [exact ht.2.2.2; exact ⟨ihA ‹_› ht.1, ht.2⟩; exact ⟨ht.1, ihB ‹_› ht.2.1, ht.2.2⟩;
      exact ⟨ht.1, ht.2.1, ihe ‹_› ht.2.2.1, ht.2.2.2⟩;
      exact ⟨ht.1, ht.2.1, ht.2.2.1, ihx ‹_› ht.2.2.2⟩]
  | eqRec _ _ _ _ _ _ => exact False.elim ht

/-- `SynStep` preserves the `Term.UsesNoEqRec` fragment. -/
theorem SynStep.usesNoEqRec {t u : Term} (h : SynStep t u) (ht : t.UsesNoEqRec) : u.UsesNoEqRec :=
  h.to_convStep.usesNoEqRec ht

/-- `ConvStep` preserves the `Term.UsesNoCast` fragment. -/
theorem ConvStep.usesNoCast {t u : Term} (h : ConvStep t u) (ht : t.UsesNoCast) : u.UsesNoCast := by
  induction t generalizing u with
  | var _ | sort _ | ax _ => cases h
  | pi _ _ ihA ihB | lam _ _ ihA ihB | reflTm _ _ ihA ihB =>
    cases h <;> [exact ⟨ihA ‹_› ht.1, ht.2⟩; exact ⟨ht.1, ihB ‹_› ht.2⟩]
  | app _ _ ihf iha =>
    cases h <;> [exact ht.1.2.subst0 ht.2; exact ⟨ihf ‹_› ht.1, ht.2⟩; exact ⟨ht.1, iha ‹_› ht.2⟩]
  | eqTy _ _ _ ihA iha ihb =>
    cases h <;> [exact ⟨ihA ‹_› ht.1, ht.2⟩; exact ⟨ht.1, iha ‹_› ht.2.1, ht.2.2⟩;
      exact ⟨ht.1, ht.2.1, ihb ‹_› ht.2.2⟩]
  | castTm _ _ _ _ => exact False.elim ht
  | eqRec _ _ _ _ _ _ ihA ihP iha ihb ihx ihe =>
    cases h <;> [exact ht.2.2.2.2.1; exact ⟨ihA ‹_› ht.1, ht.2⟩;
      exact ⟨ht.1, ihP ‹_› ht.2.1, ht.2.2⟩; exact ⟨ht.1, ht.2.1, iha ‹_› ht.2.2.1, ht.2.2.2⟩;
      exact ⟨ht.1, ht.2.1, ht.2.2.1, ihb ‹_› ht.2.2.2.1, ht.2.2.2.2⟩;
      exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ihx ‹_› ht.2.2.2.2.1, ht.2.2.2.2.2⟩;
      exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ihe ‹_› ht.2.2.2.2.2⟩]

/-- `SynStep` preserves the `Term.UsesNoCast` fragment. -/
theorem SynStep.usesNoCast {t u : Term} (h : SynStep t u) (ht : t.UsesNoCast) : u.UsesNoCast :=
  h.to_convStep.usesNoCast ht

/-! ### Normal-Form and One-Step Inversion Lemmas for `ConvStep` -/

@[simp] theorem not_convStep_var (i : ℕ) (u : Term) : ¬ ConvStep (.var i) u := fun h ↦ by cases h
@[simp] theorem not_convStep_sort (v : ℕ) (u : Term) : ¬ ConvStep (.sort v) u := fun h ↦ by cases h
@[simp] theorem not_convStep_ax (n : ℕ) (u : Term) : ¬ ConvStep (.ax n) u := fun h ↦ by cases h

@[simp, grind =]
theorem convStep_pi_iff {A B u : Term} :
    ConvStep (.pi A B) u ↔
      (∃ A', ConvStep A A' ∧ u = .pi A' B) ∨ (∃ B', ConvStep B B' ∧ u = .pi A B') := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | pi_dom _ hs => exact Or.inl ⟨_, hs, rfl⟩ | pi_cod _ hs => exact Or.inr ⟨_, hs, rfl⟩
  · rintro (⟨_, hs, rfl⟩ | ⟨_, hs, rfl⟩); exacts [.pi_dom B hs, .pi_cod A hs]

@[simp, grind =]
theorem convStep_lam_iff {A t u : Term} :
    ConvStep (.lam A t) u ↔
      (∃ A', ConvStep A A' ∧ u = .lam A' t) ∨ (∃ t', ConvStep t t' ∧ u = .lam A t') := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | lam_dom _ hs => exact Or.inl ⟨_, hs, rfl⟩ | lam_body _ hs => exact Or.inr ⟨_, hs, rfl⟩
  · rintro (⟨_, hs, rfl⟩ | ⟨_, hs, rfl⟩); exacts [.lam_dom t hs, .lam_body A hs]

/-- Inversion of a one-step `ConvStep` out of an application `.app f a`. -/
theorem convStep_app_iff {f a u : Term} :
    ConvStep (.app f a) u ↔
      (∃ A b, f = .lam A b ∧ u = b.subst0 a) ∨
        (∃ f', ConvStep f f' ∧ u = .app f' a) ∨ (∃ a', ConvStep a a' ∧ u = .app f a') := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | beta A b _ => exact Or.inl ⟨A, b, rfl, rfl⟩
    | app_fn _ hs => exact Or.inr (Or.inl ⟨_, hs, rfl⟩)
    | app_arg _ hs => exact Or.inr (Or.inr ⟨_, hs, rfl⟩)
  · rintro (⟨A, b, rfl, rfl⟩ | ⟨_, hs, rfl⟩ | ⟨_, hs, rfl⟩)
    exacts [.beta A b a, .app_fn a hs, .app_arg f hs]

/-- Inversion of a one-step `ConvStep` out of `.castTm A B e x`. -/
theorem convStep_castTm_iff {A B e x u : Term} :
    ConvStep (.castTm A B e x) u ↔
      (Conv A B ∧ u = x) ∨
        (∃ A', ConvStep A A' ∧ u = .castTm A' B e x) ∨
        (∃ B', ConvStep B B' ∧ u = .castTm A B' e x) ∨
        (∃ e', ConvStep e e' ∧ u = .castTm A B e' x) ∨
        (∃ x', ConvStep x x' ∧ u = .castTm A B e x') := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | cast_conv _ _ hAB => exact Or.inl ⟨hAB, rfl⟩
    | castTm_src _ _ _ hs => exact Or.inr (Or.inl ⟨_, hs, rfl⟩)
    | castTm_dst _ _ _ hs => exact Or.inr (Or.inr (Or.inl ⟨_, hs, rfl⟩))
    | castTm_eq _ _ _ hs => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hs, rfl⟩)))
    | castTm_arg _ _ _ hs => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hs, rfl⟩)))
  · rintro (⟨hAB, hu⟩ | ⟨_, hs, rfl⟩ | ⟨_, hs, rfl⟩ | ⟨_, hs, rfl⟩ | ⟨_, hs, rfl⟩)
    exacts [hu ▸ .cast_conv e x hAB, .castTm_src B e x hs, .castTm_dst A e x hs,
      .castTm_eq A B x hs, .castTm_arg A B e hs]

/-- Every variable `.var i` is in `ConvStep` normal form. -/
theorem isNormalForm_convStep_var (i : ℕ) : IsNormalForm ConvStep (.var i) :=
  not_convStep_var i

/-- Every universe sort `.sort u` is in `ConvStep` normal form. -/
theorem isNormalForm_convStep_sort (u : ℕ) : IsNormalForm ConvStep (.sort u) :=
  not_convStep_sort u

/-- Every axiom constant `.ax n` is in `ConvStep` normal form. -/
theorem isNormalForm_convStep_ax (n : ℕ) : IsNormalForm ConvStep (.ax n) :=
  not_convStep_ax n

/-- A `Π`-type `.pi A B` is in `ConvStep` normal form if and only if both `A` and `B` are. -/
@[grind =]
theorem isNormalForm_convStep_pi_iff {A B : Term} :
    IsNormalForm ConvStep (.pi A B) ↔
      IsNormalForm ConvStep A ∧ IsNormalForm ConvStep B := by
  simp only [isNormalForm_iff, convStep_pi_iff, not_or]
  exact ⟨fun h ↦ ⟨fun A' hA ↦ (h (.pi A' B)).1 ⟨A', hA, rfl⟩,
      fun B' hB ↦ (h (.pi A B')).2 ⟨B', hB, rfl⟩⟩,
    fun ⟨hA, hB⟩ u ↦ ⟨fun ⟨A', hs, _⟩ ↦ hA A' hs, fun ⟨B', hs, _⟩ ↦ hB B' hs⟩⟩

/-- A $\lambda$-abstraction `.lam A t` is in `ConvStep` normal form if and only if both `A` and `t`
are. -/
@[grind =]
theorem isNormalForm_convStep_lam_iff {A t : Term} :
    IsNormalForm ConvStep (.lam A t) ↔
      IsNormalForm ConvStep A ∧ IsNormalForm ConvStep t := by
  simp only [isNormalForm_iff, convStep_lam_iff, not_or]
  exact ⟨fun h ↦ ⟨fun A' hA ↦ (h (.lam A' t)).1 ⟨A', hA, rfl⟩,
      fun t' ht ↦ (h (.lam A t')).2 ⟨t', ht, rfl⟩⟩,
    fun ⟨hA, ht⟩ u ↦ ⟨fun ⟨A', hs, _⟩ ↦ hA A' hs, fun ⟨t', hs, _⟩ ↦ ht t' hs⟩⟩

/-- Weakening preserves `ConvStep` normal forms. -/
@[grind =]
theorem isNormalForm_convStep_wk_iff {t : Term} :
    IsNormalForm ConvStep t.wk ↔ IsNormalForm ConvStep t := by
  simp only [isNormalForm_iff]
  exact ⟨fun h u hs ↦ h u.wk hs.wk,
    fun h u hs ↦ h (u.subst0 (.var 0)) (t.subst0_wk (.var 0) ▸ hs.subst0 (.var 0))⟩

/-- A non-dependent arrow `arrow A B` is in `ConvStep` normal form if and only if both `A` and `B`
are. -/
@[grind =]
theorem isNormalForm_convStep_arrow_iff {A B : Term} :
    IsNormalForm ConvStep (arrow A B) ↔
      IsNormalForm ConvStep A ∧ IsNormalForm ConvStep B := by
  rw [arrow_def, isNormalForm_convStep_pi_iff, isNormalForm_convStep_wk_iff]

/-- An application `.app f a` whose head `f` is not a $\lambda$-abstraction and whose components
`f` and `a` are in `ConvStep` normal form is itself in `ConvStep` normal form. -/
theorem isNormalForm_convStep_app_of_not_lam {f a : Term} (hnotlam : ∀ A b, f ≠ .lam A b)
    (hf : IsNormalForm ConvStep f) (ha : IsNormalForm ConvStep a) :
    IsNormalForm ConvStep (.app f a) := by
  intro u hs
  rcases convStep_app_iff.mp hs with ⟨A, b, hfl, _⟩ | ⟨f', hsf, _⟩ | ⟨a', hsa, _⟩
  · exact hnotlam A b hfl
  · exact hf f' hsf
  · exact ha a' hsa

/-! ### Parallel Reduction, Confluence, and Conversion Injectivity -/

/-- Tait–Martin-Löf parallel reduction for `ConvStep`, simultaneously contracting any subset of
$\beta$-redexes and convertible `castTm` / `eqRec` redexes. -/
inductive ParRed : Term → Term → Prop
  | var (i : ℕ) : ParRed (.var i) (.var i)
  | sort (u : ℕ) : ParRed (.sort u) (.sort u)
  | ax (n : ℕ) : ParRed (.ax n) (.ax n)
  | pi {A A' B B'} : ParRed A A' → ParRed B B' → ParRed (.pi A B) (.pi A' B')
  | lam {A A' t t'} : ParRed A A' → ParRed t t' → ParRed (.lam A t) (.lam A' t')
  | app {f f' a a'} : ParRed f f' → ParRed a a' → ParRed (.app f a) (.app f' a')
  | beta (A : Term) {t t' u u' : Term} :
      ParRed t t' → ParRed u u' → ParRed (.app (.lam A t) u) (t'.subst0 u')
  | eqTy {A A' a a' b b'} :
      ParRed A A' → ParRed a a' → ParRed b b' → ParRed (.eqTy A a b) (.eqTy A' a' b')
  | reflTm {A A' a a'} : ParRed A A' → ParRed a a' → ParRed (.reflTm A a) (.reflTm A' a')
  | cast_cong {A A' B B' e e' x x'} :
      ParRed A A' → ParRed B B' → ParRed e e' → ParRed x x' →
        ParRed (.castTm A B e x) (.castTm A' B' e' x')
  | cast_conv {A B e x x'} : Conv A B → ParRed x x' → ParRed (.castTm A B e x) x'
  | eqRec_cong {A A' P P' a a' b b' x x' e e'} :
      ParRed A A' → ParRed P P' → ParRed a a' → ParRed b b' → ParRed x x' → ParRed e e' →
        ParRed (.eqRec A P a b x e) (.eqRec A' P' a' b' x' e')
  | eqRec_conv (A P : Term) {a b x x' : Term} (e : Term) :
      Conv a b → ParRed x x' → ParRed (.eqRec A P a b x e) x'

/-- Reflexivity of parallel reduction `ParRed`. -/
theorem ParRed.refl (t : Term) : ParRed t t := by
  induction t with
  | var i => exact .var i | sort u => exact .sort u | ax n => exact .ax n
  | pi _ _ ihA ihB => exact .pi ihA ihB | lam _ _ ihA iht => exact .lam ihA iht
  | app _ _ ihf iha => exact .app ihf iha | eqTy _ _ _ ihA iha ihb => exact .eqTy ihA iha ihb
  | reflTm _ _ ihA iha => exact .reflTm ihA iha
  | castTm _ _ _ _ ihA ihB ihe ihx => exact .cast_cong ihA ihB ihe ihx
  | eqRec _ _ _ _ _ _ ihA ihP iha ihb ihx ihe => exact .eqRec_cong ihA ihP iha ihb ihx ihe

/-- Every single-step `ConvStep` is a parallel reduction step `ParRed`. -/
theorem ConvStep.to_parRed {t u : Term} (h : ConvStep t u) : ParRed t u := by
  induction t generalizing u with
  | var _ | sort _ | ax _ => cases h
  | pi A B ihA ihB =>
    cases h with
    | pi_dom _ hs => exact .pi (ihA hs) (.refl B) | pi_cod _ hs => exact .pi (.refl A) (ihB hs)
  | lam A b ihA ihb =>
    cases h with
    | lam_dom _ hs => exact .lam (ihA hs) (.refl b) | lam_body _ hs => exact .lam (.refl A) (ihb hs)
  | app f a ihf iha =>
    cases h with
    | beta A b _ => exact .beta A (.refl b) (.refl a)
    | app_fn _ hs => exact .app (ihf hs) (.refl a) | app_arg _ hs => exact .app (.refl f) (iha hs)
  | eqTy A a b ihA iha ihb =>
    cases h with
    | eqTy_ty _ _ hs => exact .eqTy (ihA hs) (.refl a) (.refl b)
    | eqTy_lhs _ _ hs => exact .eqTy (.refl A) (iha hs) (.refl b)
    | eqTy_rhs _ _ hs => exact .eqTy (.refl A) (.refl a) (ihb hs)
  | reflTm A a ihA iha =>
    cases h with
    | reflTm_ty _ hs => exact .reflTm (ihA hs) (.refl a)
    | reflTm_arg _ hs => exact .reflTm (.refl A) (iha hs)
  | castTm A B e x ihA ihB ihe ihx =>
    cases h with
    | cast_conv _ _ hc => exact .cast_conv hc (.refl x)
    | castTm_src _ _ _ hs => exact .cast_cong (ihA hs) (.refl B) (.refl e) (.refl x)
    | castTm_dst _ _ _ hs => exact .cast_cong (.refl A) (ihB hs) (.refl e) (.refl x)
    | castTm_eq _ _ _ hs => exact .cast_cong (.refl A) (.refl B) (ihe hs) (.refl x)
    | castTm_arg _ _ _ hs => exact .cast_cong (.refl A) (.refl B) (.refl e) (ihx hs)
  | eqRec A P a b x e ihA ihP iha ihb ihx ihe =>
    cases h <;> [exact .eqRec_conv A P e ‹_› (.refl x);
      exact .eqRec_cong (ihA ‹_›) (.refl P) (.refl a) (.refl b) (.refl x) (.refl e);
      exact .eqRec_cong (.refl A) (ihP ‹_›) (.refl a) (.refl b) (.refl x) (.refl e);
      exact .eqRec_cong (.refl A) (.refl P) (iha ‹_›) (.refl b) (.refl x) (.refl e);
      exact .eqRec_cong (.refl A) (.refl P) (.refl a) (ihb ‹_›) (.refl x) (.refl e);
      exact .eqRec_cong (.refl A) (.refl P) (.refl a) (.refl b) (ihx ‹_›) (.refl e);
      exact .eqRec_cong (.refl A) (.refl P) (.refl a) (.refl b) (.refl x) (ihe ‹_›)]

private lemma rt_congr₁ (f : Term → Term) (hf : ∀ {x y}, ConvStep x y → ConvStep (f x) (f y))
    {a b : Term} (h : Relation.ReflTransGen ConvStep a b) :
    Relation.ReflTransGen ConvStep (f a) (f b) := by
  induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail (hf hs)

/-- Every parallel reduction step `ParRed` refines into multi-step `ConvStep` reduction. -/
theorem ParRed.to_reflTransGen_convStep {t u : Term} (h : ParRed t u) :
    Relation.ReflTransGen ConvStep t u := by
  induction h with
  | var _ | sort _ | ax _ => exact .refl
  | pi _ _ ihA ihB =>
    exact (rt_congr₁ (fun x ↦ .pi x _) (ConvStep.pi_dom _) ihA).trans
      (rt_congr₁ (fun y ↦ .pi _ y) (ConvStep.pi_cod _) ihB)
  | lam _ _ ihA iht =>
    exact (rt_congr₁ (fun x ↦ .lam x _) (ConvStep.lam_dom _) ihA).trans
      (rt_congr₁ (fun y ↦ .lam _ y) (ConvStep.lam_body _) iht)
  | app _ _ ihf iha =>
    exact (rt_congr₁ (fun x ↦ .app x _) (ConvStep.app_fn _) ihf).trans
      (rt_congr₁ (fun y ↦ .app _ y) (ConvStep.app_arg _) iha)
  | beta A _ _ iht ihu =>
    exact ((rt_congr₁ (fun b ↦ .app (.lam A b) _)
        (fun hs ↦ .app_fn _ (.lam_body A hs)) iht).trans
      (rt_congr₁ (fun y ↦ .app _ y) (ConvStep.app_arg _) ihu)).tail (.beta A _ _)
  | eqTy _ _ _ ihA iha ihb =>
    exact ((rt_congr₁ (fun x ↦ .eqTy x _ _) (ConvStep.eqTy_ty _ _) ihA).trans
      (rt_congr₁ (fun x ↦ .eqTy _ x _) (ConvStep.eqTy_lhs _ _) iha)).trans
      (rt_congr₁ (fun x ↦ .eqTy _ _ x) (ConvStep.eqTy_rhs _ _) ihb)
  | reflTm _ _ ihA iha =>
    exact (rt_congr₁ (fun x ↦ .reflTm x _) (ConvStep.reflTm_ty _) ihA).trans
      (rt_congr₁ (fun y ↦ .reflTm _ y) (ConvStep.reflTm_arg _) iha)
  | cast_cong _ _ _ _ ihA ihB ihe ihx =>
    exact (((rt_congr₁ (fun z ↦ .castTm z _ _ _) (ConvStep.castTm_src _ _ _) ihA).trans
      (rt_congr₁ (fun z ↦ .castTm _ z _ _) (ConvStep.castTm_dst _ _ _) ihB)).trans
      (rt_congr₁ (fun z ↦ .castTm _ _ z _) (ConvStep.castTm_eq _ _ _) ihe)).trans
      (rt_congr₁ (fun z ↦ .castTm _ _ _ z) (ConvStep.castTm_arg _ _ _) ihx)
  | cast_conv hc _ ihx => exact (Relation.ReflTransGen.single (.cast_conv _ _ hc)).trans ihx
  | eqRec_cong _ _ _ _ _ _ ihA ihP iha ihb ihx ihe =>
    exact (((((rt_congr₁ (fun z ↦ .eqRec z _ _ _ _ _) (ConvStep.eqRec_ty _ _ _ _ _) ihA).trans
      (rt_congr₁ (fun z ↦ .eqRec _ z _ _ _ _) (ConvStep.eqRec_motive _ _ _ _ _) ihP)).trans
      (rt_congr₁ (fun z ↦ .eqRec _ _ z _ _ _) (ConvStep.eqRec_lhs _ _ _ _ _) iha)).trans
      (rt_congr₁ (fun z ↦ .eqRec _ _ _ z _ _) (ConvStep.eqRec_rhs _ _ _ _ _) ihb)).trans
      (rt_congr₁ (fun z ↦ .eqRec _ _ _ _ z _) (ConvStep.eqRec_base _ _ _ _ _) ihx)).trans
      (rt_congr₁ (fun z ↦ .eqRec _ _ _ _ _ z) (ConvStep.eqRec_eq _ _ _ _ _) ihe)
  | eqRec_conv A P e hc _ ihx =>
    exact (Relation.ReflTransGen.single (.eqRec_conv A P _ e hc)).trans ihx

/-- Every parallel reduction step implies conversion `Conv`. -/
theorem ParRed.to_conv {t u : Term} (h : ParRed t u) : Conv t u :=
  Conv.of_reflTransGen_convStep h.to_reflTransGen_convStep

/-- Stability of `ParRed` under de Bruijn renaming. -/
theorem ParRed.rename {t u : Term} (h : ParRed t u) (ρ : ℕ → ℕ) :
    ParRed (t.rename ρ) (u.rename ρ) := by
  induction h generalizing ρ with
  | var i => exact .var (ρ i) | sort v => exact .sort v | ax n => exact .ax n
  | pi _ _ ihA ihB => exact .pi (ihA ρ) (ihB (liftRename ρ))
  | lam _ _ ihA iht => exact .lam (ihA ρ) (iht (liftRename ρ))
  | app _ _ ihf iha => exact .app (ihf ρ) (iha ρ)
  | beta A _ _ iht ihu => rw [Term.rename_subst0]; exact .beta (A.rename ρ) (iht _) (ihu ρ)
  | eqTy _ _ _ ihA iha ihb => exact .eqTy (ihA ρ) (iha ρ) (ihb ρ)
  | reflTm _ _ ihA iha => exact .reflTm (ihA ρ) (iha ρ)
  | cast_cong _ _ _ _ ihA ihB ihe ihx => exact .cast_cong (ihA ρ) (ihB ρ) (ihe ρ) (ihx ρ)
  | cast_conv hc _ ihx => exact .cast_conv (hc.rename ρ) (ihx ρ)
  | eqRec_cong _ _ _ _ _ _ ihA ihP iha ihb ihx ihe =>
    exact .eqRec_cong (ihA ρ) (ihP ρ) (iha ρ) (ihb ρ) (ihx ρ) (ihe ρ)
  | eqRec_conv A P e hc _ ihx =>
    exact .eqRec_conv (A.rename ρ) (P.rename ρ) (e.rename ρ) (hc.rename ρ) (ihx ρ)

/-- Pointwise parallel substitution lemma for `ParRed`. -/
theorem ParRed.subst {t u : Term} {σ τ : ℕ → Term} (h : ParRed t u)
    (hστ : ∀ i, ParRed (σ i) (τ i)) : ParRed (t.subst σ) (u.subst τ) := by
  induction h generalizing σ τ with
  | var i => exact hστ i | sort v => exact .sort v | ax n => exact .ax n
  | pi _ _ ihA ihB =>
    exact .pi (ihA hστ) (ihB fun i ↦ by cases i <;> [exact .var 0; exact (hστ _).rename Nat.succ])
  | lam _ _ ihA iht =>
    exact .lam (ihA hστ) (iht fun i ↦ by cases i <;> [exact .var 0; exact (hστ _).rename Nat.succ])
  | app _ _ ihf iha => exact .app (ihf hστ) (iha hστ)
  | beta A _ _ iht ihu =>
    rw [Term.subst_subst0]
    exact .beta (A.subst σ)
      (iht fun i ↦ by cases i <;> [exact .var 0; exact (hστ _).rename Nat.succ]) (ihu hστ)
  | eqTy _ _ _ ihA iha ihb => exact .eqTy (ihA hστ) (iha hστ) (ihb hστ)
  | reflTm _ _ ihA iha => exact .reflTm (ihA hστ) (iha hστ)
  | cast_cong _ _ _ _ ihA ihB ihe ihx => exact .cast_cong (ihA hστ) (ihB hστ) (ihe hστ) (ihx hστ)
  | cast_conv hc _ ihx => exact .cast_conv (hc.subst σ) (ihx hστ)
  | eqRec_cong _ _ _ _ _ _ ihA ihP iha ihb ihx ihe =>
    exact .eqRec_cong (ihA hστ) (ihP hστ) (iha hστ) (ihb hστ) (ihx hστ) (ihe hστ)
  | eqRec_conv A P e hc _ ihx =>
    exact .eqRec_conv (A.subst σ) (P.subst σ) (e.subst σ) (hc.subst σ) (ihx hστ)

/-- Joint parallel reduction under single-variable substitution `Term.subst0`. -/
theorem ParRed.subst0 {t t' u u' : Term} (ht : ParRed t t') (hu : ParRed u u') :
    ParRed (t.subst0 u) (t'.subst0 u') :=
  ht.subst fun i ↦ by cases i <;> [exact hu; exact .var _]

/-- Diamond property for parallel reduction `ParRed`: any two parallel reducts of a common term
join in a single parallel reduction step. -/
theorem ParRed.diamond {t u₁ u₂ : Term} (h₁ : ParRed t u₁) (h₂ : ParRed t u₂) :
    Relation.Join ParRed u₁ u₂ := by
  induction h₁ generalizing u₂ with
  | var _ | sort _ | ax _ => cases h₂; exact ⟨_, .refl _, .refl _⟩
  | pi _ _ ihA ihB =>
    cases h₂ with | pi hA₂ hB₂ =>
      rcases ihA hA₂ with ⟨_, lA, rA⟩; rcases ihB hB₂ with ⟨_, lB, rB⟩
      exact ⟨_, .pi lA lB, .pi rA rB⟩
  | lam _ _ ihA iht =>
    cases h₂ with | lam hA₂ ht₂ =>
      rcases ihA hA₂ with ⟨_, lA, rA⟩; rcases iht ht₂ with ⟨_, lt, rt⟩
      exact ⟨_, .lam lA lt, .lam rA rt⟩
  | app hf₁ _ ihf iha =>
    cases h₂ with
    | app hf₂ ha₂ =>
      rcases ihf hf₂ with ⟨_, lf, rf⟩; rcases iha ha₂ with ⟨_, la, ra⟩
      exact ⟨_, .app lf la, .app rf ra⟩
    | beta A ht₂ hu₂ =>
      cases hf₁ with | lam _ _ =>
        rcases ihf (.lam (.refl A) ht₂) with ⟨_, lf, rf⟩
        cases lf with | lam _ lt => cases rf with | lam _ rt =>
          rcases iha hu₂ with ⟨_, la, ra⟩; exact ⟨_, .beta _ lt la, rt.subst0 ra⟩
  | beta _ _ _ iht ihu =>
    cases h₂ with
    | app hf₂ ha₂ =>
      cases hf₂ with | lam _ ht₂ =>
        rcases iht ht₂ with ⟨_, lt, rt⟩; rcases ihu ha₂ with ⟨_, lu, ru⟩
        exact ⟨_, lt.subst0 lu, .beta _ rt ru⟩
    | beta _ ht₂ hu₂ =>
      rcases iht ht₂ with ⟨_, lt, rt⟩; rcases ihu hu₂ with ⟨_, lu, ru⟩
      exact ⟨_, lt.subst0 lu, rt.subst0 ru⟩
  | eqTy _ _ _ ihA iha ihb =>
    cases h₂ with | eqTy hA₂ ha₂ hb₂ =>
      rcases ihA hA₂ with ⟨_, lA, rA⟩; rcases iha ha₂ with ⟨_, la, ra⟩
      rcases ihb hb₂ with ⟨_, lb, rb⟩; exact ⟨_, .eqTy lA la lb, .eqTy rA ra rb⟩
  | reflTm _ _ ihA iha =>
    cases h₂ with | reflTm hA₂ ha₂ =>
      rcases ihA hA₂ with ⟨_, lA, rA⟩; rcases iha ha₂ with ⟨_, la, ra⟩
      exact ⟨_, .reflTm lA la, .reflTm rA ra⟩
  | cast_cong hA₁ hB₁ _ _ ihA ihB ihe ihx =>
    cases h₂ with
    | cast_cong hA₂ hB₂ he₂ hx₂ =>
      rcases ihA hA₂ with ⟨_, lA, rA⟩; rcases ihB hB₂ with ⟨_, lB, rB⟩
      rcases ihe he₂ with ⟨_, le, re⟩; rcases ihx hx₂ with ⟨_, lx, rx⟩
      exact ⟨_, .cast_cong lA lB le lx, .cast_cong rA rB re rx⟩
    | cast_conv hc hx₂ =>
      rcases ihx hx₂ with ⟨_, lx, rx⟩
      exact ⟨_, .cast_conv ((hA₁.to_conv.symm.trans hc).trans hB₁.to_conv) lx, rx⟩
  | cast_conv hc _ ihx =>
    cases h₂ with
    | cast_cong hA₂ hB₂ _ hx₂ =>
      rcases ihx hx₂ with ⟨_, lx, rx⟩
      exact ⟨_, lx, .cast_conv ((hA₂.to_conv.symm.trans hc).trans hB₂.to_conv) rx⟩
    | cast_conv _ hx₂ => rcases ihx hx₂ with ⟨_, lx, rx⟩; exact ⟨_, lx, rx⟩
  | eqRec_cong _ _ ha₁ hb₁ _ _ ihA ihP iha ihb ihx ihe =>
    cases h₂ with
    | eqRec_cong hA₂ hP₂ ha₂ hb₂ hx₂ he₂ =>
      rcases ihA hA₂ with ⟨_, lA, rA⟩; rcases ihP hP₂ with ⟨_, lP, rP⟩
      rcases iha ha₂ with ⟨_, la, ra⟩; rcases ihb hb₂ with ⟨_, lb, rb⟩
      rcases ihx hx₂ with ⟨_, lx, rx⟩; rcases ihe he₂ with ⟨_, le, re⟩
      exact ⟨_, .eqRec_cong lA lP la lb lx le, .eqRec_cong rA rP ra rb rx re⟩
    | eqRec_conv _ _ _ hc hx₂ =>
      rcases ihx hx₂ with ⟨_, lx, rx⟩
      exact ⟨_, .eqRec_conv _ _ _ ((ha₁.to_conv.symm.trans hc).trans hb₁.to_conv) lx, rx⟩
  | eqRec_conv _ _ _ hc _ ihx =>
    cases h₂ with
    | eqRec_cong _ _ ha₂ hb₂ hx₂ _ =>
      rcases ihx hx₂ with ⟨_, lx, rx⟩
      exact ⟨_, lx, .eqRec_conv _ _ _ ((ha₂.to_conv.symm.trans hc).trans hb₂.to_conv) rx⟩
    | eqRec_conv _ _ _ _ hx₂ => rcases ihx hx₂ with ⟨_, lx, rx⟩; exact ⟨_, lx, rx⟩

private lemma isConfluent_parRed {a b c : Term}
    (hab : Relation.ReflTransGen ParRed a b) (hac : Relation.ReflTransGen ParRed a c) :
    Relation.Join (Relation.ReflTransGen ParRed) b c :=
  Relation.church_rosser (fun _ _ _ h₁ h₂ ↦
    let ⟨d, hbd, hcd⟩ := h₁.diamond h₂
    ⟨d, .single hbd, .single hcd⟩) hab hac

/-- `ConvStep` is globally confluent: any two multi-step reducts of `a` join under
`Relation.ReflTransGen ConvStep`. -/
theorem isConfluent_convStep {a b c : Term}
    (hab : Relation.ReflTransGen ConvStep a b) (hac : Relation.ReflTransGen ConvStep a c) :
    Relation.Join (Relation.ReflTransGen ConvStep) b c := by
  have hpar : ∀ {x y}, Relation.ReflTransGen ConvStep x y → Relation.ReflTransGen ParRed x y :=
    fun {x y} h ↦ Relation.ReflTransGen.mono (fun _ _ hs ↦ ConvStep.to_parRed hs) x y h
  have hback : ∀ {x y}, Relation.ReflTransGen ParRed x y → Relation.ReflTransGen ConvStep x y := by
    intro x y h; induction h with
    | refl => exact .refl | tail _ hs ih => exact ih.trans hs.to_reflTransGen_convStep
  rcases isConfluent_parRed (hpar hab) (hpar hac) with ⟨d, hbd, hcd⟩
  exact ⟨d, hback hbd, hback hcd⟩

/-- `ConvStep` satisfies the Church–Rosser property: any two `ConvStep`-convertible terms join
under `Relation.ReflTransGen ConvStep`. -/
theorem isChurchRosser_convStep {a b : Term} (h : Relation.EqvGen ConvStep a b) :
    Relation.Join (Relation.ReflTransGen ConvStep) a b :=
  have : IsEquiv Term (Relation.Join (Relation.ReflTransGen ConvStep)) :=
    (Relation.equivalence_join fun _ _ _ ↦ isConfluent_convStep).isEquiv
  Relation.EqvGen.eqvGen_le
    (fun _ _ hxy ↦ Relation.le_join_of_refl _ _ (Relation.ReflTransGen.single hxy)) a b h

/-- Conversion `Conv t u` holds if and only if `t` and `u` join under multi-step `ConvStep`. -/
theorem conv_iff_join_convStep {t u : Term} :
    Conv t u ↔ Relation.Join (Relation.ReflTransGen ConvStep) t u :=
  ⟨fun h ↦ isChurchRosser_convStep (conv_iff_eqvGen_convStep.mp h),
    fun ⟨_, hw₁, hw₂⟩ ↦
      (Conv.of_reflTransGen_convStep hw₁).trans (Conv.of_reflTransGen_convStep hw₂).symm⟩

/-- Two `ConvStep` normal forms are convertible if and only if they are syntactically equal. -/
theorem Conv.eq_of_isNormalForm {t u : Term} (h : Conv t u)
    (ht : IsNormalForm ConvStep t) (hu : IsNormalForm ConvStep u) : t = u := by
  rcases conv_iff_join_convStep.mp h with ⟨d, htd, hud⟩
  rw [eq_of_isNormalForm_of_reflTransGen ht htd, eq_of_isNormalForm_of_reflTransGen hu hud]

/-- Multi-step `ConvStep` out of `.pi A B` preserves the `Π`-head constructor. -/
theorem reflTransGen_convStep_pi_inv {A B u : Term}
    (h : Relation.ReflTransGen ConvStep (.pi A B) u) :
    ∃ A' B', u = .pi A' B' ∧
      Relation.ReflTransGen ConvStep A A' ∧ Relation.ReflTransGen ConvStep B B' := by
  generalize hp : Term.pi A B = p at h; induction h generalizing A B with
  | refl => subst hp; exact ⟨A, B, rfl, .refl, .refl⟩
  | tail _ hs ih =>
    rcases ih hp with ⟨A₁, B₁, rfl, hA₁, hB₁⟩
    rcases convStep_pi_iff.mp hs with ⟨A₂, hsA, rfl⟩ | ⟨B₂, hsB, rfl⟩
    · exact ⟨A₂, B₁, rfl, hA₁.tail hsA, hB₁⟩
    · exact ⟨A₁, B₂, rfl, hA₁, hB₁.tail hsB⟩

/-- Multi-step `ConvStep` out of `.lam A t` preserves the $\lambda$-head constructor. -/
theorem reflTransGen_convStep_lam_inv {A t u : Term}
    (h : Relation.ReflTransGen ConvStep (.lam A t) u) :
    ∃ A' t', u = .lam A' t' ∧
      Relation.ReflTransGen ConvStep A A' ∧ Relation.ReflTransGen ConvStep t t' := by
  generalize hl : Term.lam A t = l at h; induction h generalizing A t with
  | refl => subst hl; exact ⟨A, t, rfl, .refl, .refl⟩
  | tail _ hs ih =>
    rcases ih hl with ⟨A₁, t₁, rfl, hA₁, ht₁⟩
    rcases convStep_lam_iff.mp hs with ⟨A₂, hsA, rfl⟩ | ⟨t₂, hst, rfl⟩
    · exact ⟨A₂, t₁, rfl, hA₁.tail hsA, ht₁⟩
    · exact ⟨A₁, t₂, rfl, hA₁, ht₁.tail hst⟩

/-- Multi-step `ConvStep` out of `.eqTy A a b` preserves the equality-type head constructor. -/
theorem reflTransGen_convStep_eqTy_inv {A a b u : Term}
    (h : Relation.ReflTransGen ConvStep (.eqTy A a b) u) :
    ∃ A' a' b', u = .eqTy A' a' b' ∧ Relation.ReflTransGen ConvStep A A' ∧
      Relation.ReflTransGen ConvStep a a' ∧ Relation.ReflTransGen ConvStep b b' := by
  generalize he : Term.eqTy A a b = q at h; induction h generalizing A a b with
  | refl => subst he; exact ⟨A, a, b, rfl, .refl, .refl, .refl⟩
  | tail _ hs ih =>
    rcases ih he with ⟨A₁, a₁, b₁, rfl, hA₁, ha₁, hb₁⟩
    cases hs with
    | eqTy_ty _ _ hsA => exact ⟨_, a₁, b₁, rfl, hA₁.tail hsA, ha₁, hb₁⟩
    | eqTy_lhs _ _ hsa => exact ⟨A₁, _, b₁, rfl, hA₁, ha₁.tail hsa, hb₁⟩
    | eqTy_rhs _ _ hsb => exact ⟨A₁, a₁, _, rfl, hA₁, ha₁, hb₁.tail hsb⟩

/-- `Π`-injectivity up to conversion `Conv`. -/
theorem conv_pi_iff {A₁ A₂ B₁ B₂ : Term} :
    Conv (.pi A₁ B₁) (.pi A₂ B₂) ↔ Conv A₁ A₂ ∧ Conv B₁ B₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB⟩ ↦ .pi hA hB⟩
  rcases conv_iff_join_convStep.mp h with ⟨_, hw₁, hw₂⟩
  rcases reflTransGen_convStep_pi_inv hw₁ with ⟨A₁', B₁', rfl, rA₁, rB₁⟩
  rcases reflTransGen_convStep_pi_inv hw₂ with ⟨_, _, heq, rA₂, rB₂⟩; cases heq
  exact ⟨conv_iff_join_convStep.mpr ⟨A₁', rA₁, rA₂⟩, conv_iff_join_convStep.mpr ⟨B₁', rB₁, rB₂⟩⟩

/-- Equality-type injectivity up to conversion `Conv`. -/
theorem conv_eqTy_iff {A₁ A₂ a₁ a₂ b₁ b₂ : Term} :
    Conv (.eqTy A₁ a₁ b₁) (.eqTy A₂ a₂ b₂) ↔ Conv A₁ A₂ ∧ Conv a₁ a₂ ∧ Conv b₁ b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, ha, hb⟩ ↦ .eqTy hA ha hb⟩
  rcases conv_iff_join_convStep.mp h with ⟨_, hw₁, hw₂⟩
  rcases reflTransGen_convStep_eqTy_inv hw₁ with ⟨A₁', a₁', b₁', rfl, rA₁, ra₁, rb₁⟩
  rcases reflTransGen_convStep_eqTy_inv hw₂ with ⟨_, _, _, heq, rA₂, ra₂, rb₂⟩; cases heq
  exact ⟨conv_iff_join_convStep.mpr ⟨A₁', rA₁, rA₂⟩,
    conv_iff_join_convStep.mpr ⟨a₁', ra₁, ra₂⟩, conv_iff_join_convStep.mpr ⟨b₁', rb₁, rb₂⟩⟩

/-- Universe sort injectivity up to conversion `Conv`. -/
@[simp, grind =] theorem conv_sort_iff {u v : ℕ} : Conv (.sort u) (.sort v) ↔ u = v :=
  ⟨fun h ↦ Term.sort.inj (h.eq_of_isNormalForm (isNormalForm_convStep_sort u)
      (isNormalForm_convStep_sort v)), fun h ↦ h ▸ .refl _⟩
/-- Variable injectivity up to conversion `Conv`. -/
@[simp, grind =] theorem conv_var_iff {i j : ℕ} : Conv (.var i) (.var j) ↔ i = j :=
  ⟨fun h ↦ Term.var.inj (h.eq_of_isNormalForm (isNormalForm_convStep_var i)
      (isNormalForm_convStep_var j)), fun h ↦ h ▸ .refl _⟩
/-- Axiom constant injectivity up to conversion `Conv`. -/
@[simp, grind =] theorem conv_ax_iff {m n : ℕ} : Conv (.ax m) (.ax n) ↔ m = n :=
  ⟨fun h ↦ Term.ax.inj (h.eq_of_isNormalForm (isNormalForm_convStep_ax m)
      (isNormalForm_convStep_ax n)), fun h ↦ h ▸ .refl _⟩

/-- Head-constructor disjointness: a universe sort is never convertible to a `Π`-type. -/
@[simp] theorem not_conv_sort_pi (u : ℕ) (A B : Term) : ¬ Conv (.sort u) (.pi A B) := by
  intro h; rcases conv_iff_join_convStep.mp h with ⟨_, hw₁, hw₂⟩
  rw [← eq_of_isNormalForm_of_reflTransGen (isNormalForm_convStep_sort u) hw₁] at hw₂
  rcases reflTransGen_convStep_pi_inv hw₂ with ⟨_, _, heq, _⟩; cases heq
/-- Head-constructor disjointness: a universe sort is never convertible to an equality type. -/
@[simp] theorem not_conv_sort_eqTy (u : ℕ) (A a b : Term) : ¬ Conv (.sort u) (.eqTy A a b) := by
  intro h; rcases conv_iff_join_convStep.mp h with ⟨_, hw₁, hw₂⟩
  rw [← eq_of_isNormalForm_of_reflTransGen (isNormalForm_convStep_sort u) hw₁] at hw₂
  rcases reflTransGen_convStep_eqTy_inv hw₂ with ⟨_, _, _, heq, _⟩; cases heq
/-- Head-constructor disjointness: a `Π`-type is never convertible to an equality type. -/
@[simp] theorem not_conv_pi_eqTy (A B C a b : Term) : ¬ Conv (.pi A B) (.eqTy C a b) := by
  intro h; rcases conv_iff_join_convStep.mp h with ⟨_, hw₁, hw₂⟩
  rcases reflTransGen_convStep_pi_inv hw₁ with ⟨_, _, rfl, _⟩
  rcases reflTransGen_convStep_eqTy_inv hw₂ with ⟨_, _, _, heq, _⟩; cases heq

end Papers.arxiv_1911_08174
