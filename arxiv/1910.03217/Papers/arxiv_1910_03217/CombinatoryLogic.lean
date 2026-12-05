module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Lester, "Understanding the
   Expressive Power of Unhygienic Substitution in Metaprogramming via Combinatory Logic",
   arXiv:1910.03217, https://arxiv.org/abs/1910.03217. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Languages.CombinatoryLogic.Basic
public import Cslib.Languages.CombinatoryLogic.Confluence
public import Cslib.Languages.LambdaCalculus.Named.Untyped.Basic
public import Mathlib.Logic.Function.Basic

import Mathlib.Data.Finset.Erase

/-!
# Combinatory Logic and Bracket Abstraction

Formalizes Section 2.1 ("Review of Combinatory Logic", `main.tex:170-213`) and the
non-compositionality of standard bracket abstraction in Section 2.2 (`main.tex:214-226`) of
Martin Lester, *Understanding the Expressive Power of Unhygienic Substitution in Metaprogramming
via Combinatory Logic* (`arXiv:1910.03217`).

## Main definitions

- `CLTerm`: combinatory logic terms built from `Cslib.SKI` atoms, named variables, and application.
- `CLTerm.eval`: interpretation of a `CLTerm` in `Cslib.SKI` under a variable valuation.
- `CLTerm.IsSubterm`: syntactic subterm relation on `CLTerm`.
- `bracketAbs`: the bracket abstraction algorithm `A_x[E]` (`main.tex:191-197`).
- `bracketTranslate`: innermost-first translation of named `λ`-terms
  (`Cslib.LambdaCalculus.Named.Untyped.Term`) into `CLTerm`.
- `elimI`: translation eliminating the `I` combinator in favor of `S K K` (`main.tex:200-201`).

## Main results

- `combinator_S_red`, `combinator_K_red`, `combinator_I_red`, `combinator_B_mred`,
  `combinator_C_mred`: the five combinator rewrite rules (`main.tex:177-185`) on `Cslib.SKI`.
- `skk_mred_self`, `elimI_isIFree`, `elimI_mred_sound`: expressibility of `I` as `S K K` and
  soundness of `I`-elimination (`main.tex:200-201`).
- `bracketAbs_fv`, `bracketAbs_correct`, `bracketTranslate_abs_correct`: soundness of bracket
  abstraction (`main.tex:187-197`).
- `bracketTranslate_not_subterm_abs`, `bracketTranslate_not_compositional`: non-compositionality
  of standard bracket abstraction (`main.tex:216-226`).
-/

public section

namespace Papers.arxiv_1910_03217

open Cslib Cslib.SKI
open Cslib.LambdaCalculus.Named.Untyped (Term)

/-! ### Section 2.1: Combinator rewrite rules and `S, K` sufficiency (`main.tex:177-206`) -/

/-- The `S` combinator rewrite rule `S f g x → f x (g x)` (`main.tex:179`). -/
theorem combinator_S_red (f g x : SKI) : SKI.Red (S ⬝ f ⬝ g ⬝ x) (f ⬝ x ⬝ (g ⬝ x)) :=
  SKI.Red.red_S f g x

/-- The `K` combinator rewrite rule `K x y → x` (`main.tex:180`). -/
theorem combinator_K_red (x y : SKI) : SKI.Red (K ⬝ x ⬝ y) x :=
  SKI.Red.red_K x y

/-- The `I` combinator rewrite rule `I x → x` (`main.tex:181`). -/
theorem combinator_I_red (x : SKI) : SKI.Red (I ⬝ x) x :=
  SKI.Red.red_I x

/-- The `B` combinator reduction rule `B f g x ↠ f (g x)` (`main.tex:182`). -/
theorem combinator_B_mred (f g x : SKI) :
    Relation.ReflTransGen SKI.Red (B ⬝ f ⬝ g ⬝ x) (f ⬝ (g ⬝ x)) :=
  SKI.B_def f g x

/-- The `C` combinator reduction rule `C f g x ↠ f x g` (`main.tex:183`). -/
theorem combinator_C_mred (f g x : SKI) :
    Relation.ReflTransGen SKI.Red (C ⬝ f ⬝ g ⬝ x) (f ⬝ x ⬝ g) :=
  SKI.C_def f g x

/-- The combinator `I` is expressible as `S K K`: `S K K x ↠ x` (`main.tex:200-201`). -/
theorem skk_mred_self (x : SKI) :
    Relation.ReflTransGen SKI.Red (S ⬝ K ⬝ K ⬝ x) x := by
  exact Relation.ReflTransGen.trans (SKI.MRed.S K K x) (SKI.MRed.K x (K ⬝ x))

/-- Predicate asserting that an `SKI` term uses only the `S` and `K` combinators. -/
def IsIFree : SKI → Prop
  | .S => True
  | .K => True
  | .I => False
  | .app t₁ t₂ => IsIFree t₁ ∧ IsIFree t₂

@[simp] theorem isIFree_S : IsIFree S := by simp [IsIFree]
@[simp] theorem isIFree_K : IsIFree K := by simp [IsIFree]
@[simp] theorem isIFree_I : ¬ IsIFree I := by simp [IsIFree]
@[simp] theorem isIFree_app (t₁ t₂ : SKI) : IsIFree (t₁ ⬝ t₂) ↔ IsIFree t₁ ∧ IsIFree t₂ := by
  simp [IsIFree]

/-- Translate any `SKI` term into an `I`-free `SK` term by replacing `I` with `S K K`
(`main.tex:200-201`). -/
def elimI : SKI → SKI
  | .S => S
  | .K => K
  | .I => S ⬝ K ⬝ K
  | .app t₁ t₂ => elimI t₁ ⬝ elimI t₂

@[simp] theorem elimI_S : elimI S = S := by simp [elimI]
@[simp] theorem elimI_K : elimI K = K := by simp [elimI]
@[simp] theorem elimI_I : elimI I = S ⬝ K ⬝ K := by simp [elimI]
@[simp] theorem elimI_app (t₁ t₂ : SKI) : elimI (t₁ ⬝ t₂) = elimI t₁ ⬝ elimI t₂ := by
  simp [elimI]

/-- `elimI` always produces an `I`-free term (`main.tex:200-201`). -/
theorem elimI_isIFree (t : SKI) : IsIFree (elimI t) := by
  induction t with
  | S => trivial
  | K => trivial
  | I => exact ⟨⟨trivial, trivial⟩, trivial⟩
  | app t₁ t₂ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

/-- Single-step `SKI` reduction is simulated by multi-step reduction after `I`-elimination. -/
theorem elimI_red_sound {t₁ t₂ : SKI} (h : SKI.Red t₁ t₂) :
    Relation.ReflTransGen SKI.Red (elimI t₁) (elimI t₂) := by
  induction h with
  | red_S x y z => exact SKI.MRed.S (elimI x) (elimI y) (elimI z)
  | red_K x y => exact SKI.MRed.K (elimI x) (elimI y)
  | red_I x => exact skk_mred_self (elimI x)
  | red_head _ _ y _ ih => exact SKI.MRed.head (elimI y) ih
  | red_tail x _ _ _ ih => exact SKI.MRed.tail (elimI x) ih

/-- Multi-step `SKI` reduction is simulated by multi-step reduction after `I`-elimination
(`main.tex:200-201`). -/
theorem elimI_mred_sound {t₁ t₂ : SKI} (h : Relation.ReflTransGen SKI.Red t₁ t₂) :
    Relation.ReflTransGen SKI.Red (elimI t₁) (elimI t₂) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih => exact Relation.ReflTransGen.trans ih (elimI_red_sound step)

/-! ### Section 2.1: Combinatory terms and bracket abstraction (`main.tex:187-197`) -/

/-- Combinatory logic terms built from `Cslib.SKI` constants, named variables, and application. -/
inductive CLTerm (Var : Type*) where
  /-- A closed combinatory logic constant (`Cslib.SKI`). -/
  | comb (c : SKI) : CLTerm Var
  /-- A named variable. -/
  | var (x : Var) : CLTerm Var
  /-- Function application. -/
  | app (e₁ e₂ : CLTerm Var) : CLTerm Var
deriving DecidableEq, Repr

namespace CLTerm

/-- Free variables of a combinatory logic term. -/
def fv {Var : Type*} [DecidableEq Var] : CLTerm Var → Finset Var
  | .comb _ => ∅
  | .var x => {x}
  | .app e₁ e₂ => e₁.fv ∪ e₂.fv

@[simp] theorem fv_comb {Var : Type*} [DecidableEq Var] (c : SKI) :
    (CLTerm.comb c : CLTerm Var).fv = ∅ := by simp [fv]
@[simp] theorem fv_var {Var : Type*} [DecidableEq Var] (x : Var) :
    (CLTerm.var x).fv = {x} := by simp [fv]
@[simp] theorem fv_app {Var : Type*} [DecidableEq Var] (e₁ e₂ : CLTerm Var) :
    (CLTerm.app e₁ e₂).fv = e₁.fv ∪ e₂.fv := by simp [fv]

/-- Evaluate a `CLTerm` in `Cslib.SKI` under an environment mapping variables to `SKI` terms. -/
def eval {Var : Type*} (ρ : Var → SKI) : CLTerm Var → SKI
  | .comb c => c
  | .var x => ρ x
  | .app e₁ e₂ => e₁.eval ρ ⬝ e₂.eval ρ

@[simp] theorem eval_comb {Var : Type*} (ρ : Var → SKI) (c : SKI) :
    (CLTerm.comb c).eval ρ = c := by simp [eval]
@[simp] theorem eval_var {Var : Type*} (ρ : Var → SKI) (x : Var) :
    (CLTerm.var x).eval ρ = ρ x := by simp [eval]
@[simp] theorem eval_app {Var : Type*} (ρ : Var → SKI) (e₁ e₂ : CLTerm Var) :
    (CLTerm.app e₁ e₂).eval ρ = e₁.eval ρ ⬝ e₂.eval ρ := by simp [eval]

/-- Evaluation depends only on the values of the environment on free variables. -/
theorem eval_congr {Var : Type*} [DecidableEq Var] {ρ₁ ρ₂ : Var → SKI} (e : CLTerm Var)
    (h : ∀ x ∈ e.fv, ρ₁ x = ρ₂ x) : e.eval ρ₁ = e.eval ρ₂ := by
  induction e with
  | comb _ => rfl
  | var x => exact h x (Finset.mem_singleton_self x)
  | app e₁ e₂ ih₁ ih₂ =>
    simp only [eval_app]
    rw [ih₁ (fun x hx => h x (Finset.mem_union_left _ hx)),
        ih₂ (fun x hx => h x (Finset.mem_union_right _ hx))]

/-- Convert a closed `CLTerm` (with no free variables) to a `Cslib.SKI` term. -/
def toSKI {Var : Type*} : CLTerm Var → SKI
  | .comb c => c
  | .var _ => I
  | .app e₁ e₂ => e₁.toSKI ⬝ e₂.toSKI

@[simp] theorem toSKI_comb {Var : Type*} (c : SKI) :
    (CLTerm.comb c : CLTerm Var).toSKI = c := by simp [toSKI]
@[simp] theorem toSKI_app {Var : Type*} (e₁ e₂ : CLTerm Var) :
    (CLTerm.app e₁ e₂).toSKI = e₁.toSKI ⬝ e₂.toSKI := by simp [toSKI]

/-- On a closed `CLTerm`, `toSKI` agrees with `eval ρ` for every valuation `ρ`. -/
theorem toSKI_eq_eval_of_fv_empty {Var : Type*} [DecidableEq Var] {e : CLTerm Var}
    (he : e.fv = ∅) (ρ : Var → SKI) : e.toSKI = e.eval ρ := by
  induction e with
  | comb _ => rfl
  | var x =>
    have hx : x ∈ (∅ : Finset Var) := he ▸ Finset.mem_singleton_self x
    exact (Finset.notMem_empty x hx).elim
  | app e₁ e₂ ih₁ ih₂ =>
    simp only [fv_app, Finset.union_eq_empty] at he
    simp only [toSKI_app, eval_app, ih₁ he.1, ih₂ he.2]

/-- Syntactic subterm relation on `CLTerm`. -/
inductive IsSubterm {Var : Type*} : CLTerm Var → CLTerm Var → Prop where
  /-- Every term is a subterm of itself. -/
  | refl (e : CLTerm Var) : IsSubterm e e
  /-- A subterm of the function position is a subterm of an application. -/
  | appL {t e₁ e₂ : CLTerm Var} (h : IsSubterm t e₁) : IsSubterm t (.app e₁ e₂)
  /-- A subterm of the argument position is a subterm of an application. -/
  | appR {t e₁ e₂ : CLTerm Var} (h : IsSubterm t e₂) : IsSubterm t (.app e₁ e₂)

/-- Every free variable of a subterm is a free variable of the enclosing term. -/
theorem IsSubterm.fv_subset {Var : Type*} [DecidableEq Var] {t e : CLTerm Var}
    (h : IsSubterm t e) : t.fv ⊆ e.fv := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | appL _ ih => exact Finset.Subset.trans ih Finset.subset_union_left
  | appR _ ih => exact Finset.Subset.trans ih Finset.subset_union_right

end CLTerm

/-- Standard bracket abstraction `A_x[E]` (`main.tex:191-197`):
- `A_x[E₁ E₂] = S (A_x[E₁]) (A_x[E₂])`
- `A_x[x] = I`
- `A_x[c] = K c` for `c ≠ x` (both variables `y ≠ x` and combinator atoms). -/
def bracketAbs {Var : Type*} [DecidableEq Var] (x : Var) : CLTerm Var → CLTerm Var
  | .app e₁ e₂ => .app (.app (.comb S) (bracketAbs x e₁)) (bracketAbs x e₂)
  | .var y => if y = x then .comb I else .app (.comb K) (.var y)
  | .comb c => .app (.comb K) (.comb c)

@[simp] theorem bracketAbs_app {Var : Type*} [DecidableEq Var] (x : Var) (e₁ e₂ : CLTerm Var) :
    bracketAbs x (.app e₁ e₂) = .app (.app (.comb S) (bracketAbs x e₁)) (bracketAbs x e₂) := by
  simp [bracketAbs]

@[simp] theorem bracketAbs_var_self {Var : Type*} [DecidableEq Var] (x : Var) :
    bracketAbs x (.var x) = .comb I := by
  simp [bracketAbs]

@[simp] theorem bracketAbs_var_ne {Var : Type*} [DecidableEq Var] {x y : Var} (h : y ≠ x) :
    bracketAbs x (.var y) = .app (.comb K) (.var y) := by
  simp [bracketAbs, h]

@[simp] theorem bracketAbs_comb {Var : Type*} [DecidableEq Var] (x : Var) (c : SKI) :
    bracketAbs x (.comb c) = .app (.comb K) (.comb c) := by
  simp [bracketAbs]

/-- Bracket abstraction removes exactly `x` from the set of free variables. -/
theorem bracketAbs_fv {Var : Type*} [DecidableEq Var] (x : Var) (e : CLTerm Var) :
    (bracketAbs x e).fv = e.fv.erase x := by
  induction e with
  | comb c => simp
  | var y =>
    by_cases hyx : y = x
    · subst hyx
      simp
    · rw [bracketAbs_var_ne hyx, CLTerm.fv_app, CLTerm.fv_comb, CLTerm.fv_var, Finset.empty_union,
        Finset.erase_eq_of_notMem (by simp [Ne.symm hyx])]
  | app e₁ e₂ ih₁ ih₂ =>
    simp [ih₁, ih₂, Finset.erase_union_distrib]

/-- The abstracted variable `x` does not occur free in `bracketAbs x e`. -/
theorem bracketAbs_not_mem_fv {Var : Type*} [DecidableEq Var] (x : Var) (e : CLTerm Var) :
    x ∉ (bracketAbs x e).fv := by
  rw [bracketAbs_fv]
  exact Finset.notMem_erase x e.fv

/-- Extensional correctness of bracket abstraction (`main.tex:187-197`):
applying `A_x[E]` to any `SKI` argument `a` reduces to `E` with `x` mapped to `a`. -/
theorem bracketAbs_correct {Var : Type*} [DecidableEq Var] (x : Var) (e : CLTerm Var)
    (ρ : Var → SKI) (a : SKI) :
    Relation.ReflTransGen SKI.Red
      ((bracketAbs x e).eval ρ ⬝ a) (e.eval (Function.update ρ x a)) := by
  induction e with
  | comb c =>
    simpa [CLTerm.eval] using SKI.MRed.K c a
  | var y =>
    by_cases hyx : y = x
    · subst hyx
      simpa [CLTerm.eval] using SKI.MRed.I a
    · simp only [bracketAbs_var_ne hyx, CLTerm.eval_app, CLTerm.eval_comb, CLTerm.eval_var,
        Function.update_of_ne hyx]
      exact SKI.MRed.K (ρ y) a
  | app e₁ e₂ ih₁ ih₂ =>
    simp only [bracketAbs_app, CLTerm.eval_app, CLTerm.eval_comb]
    exact Relation.ReflTransGen.trans
      (SKI.MRed.S ((bracketAbs x e₁).eval ρ) ((bracketAbs x e₂).eval ρ) a)
      (SKI.parallel_mRed ih₁ ih₂)

/-- Standard innermost-first bracket abstraction translation of named `λ`-terms into `CLTerm`
(`main.tex:187-197, 223-225`). -/
def bracketTranslate {Var : Type*} [DecidableEq Var] : Term Var → CLTerm Var
  | .var x => .var x
  | .app e₁ e₂ => .app (bracketTranslate e₁) (bracketTranslate e₂)
  | .abs x e => bracketAbs x (bracketTranslate e)

@[simp] theorem bracketTranslate_var {Var : Type*} [DecidableEq Var] (x : Var) :
    bracketTranslate (Term.var x) = .var x := by simp [bracketTranslate]

@[simp] theorem bracketTranslate_app {Var : Type*} [DecidableEq Var] (e₁ e₂ : Term Var) :
    bracketTranslate (Term.app e₁ e₂) = .app (bracketTranslate e₁) (bracketTranslate e₂) := by
  simp [bracketTranslate]

@[simp] theorem bracketTranslate_abs {Var : Type*} [DecidableEq Var] (x : Var) (e : Term Var) :
    bracketTranslate (Term.abs x e) = bracketAbs x (bracketTranslate e) := by
  simp [bracketTranslate]

/-- `bracketTranslate` preserves the set of free variables. -/
theorem bracketTranslate_fv {Var : Type*} [DecidableEq Var] (e : Term Var) :
    (bracketTranslate e).fv = e.fv := by
  induction e with
  | var x => rfl
  | app e₁ e₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | abs x e ih =>
    have hfv : (Term.abs x e).fv = e.fv \ {x} := rfl
    rw [bracketTranslate_abs, bracketAbs_fv, ih, hfv]
    ext y
    simp [Finset.mem_sdiff, and_comm]

/-- Soundness of `bracketTranslate` on `λ`-abstractions (`main.tex:187-197`):
`(bracketTranslate (λ x. e)) · a ↠ bracketTranslate e` with `x` bound to `a`. -/
theorem bracketTranslate_abs_correct {Var : Type*} [DecidableEq Var] (x : Var) (e : Term Var)
    (ρ : Var → SKI) (a : SKI) :
    Relation.ReflTransGen SKI.Red
      ((bracketTranslate (Term.abs x e)).eval ρ ⬝ a)
      ((bracketTranslate e).eval (Function.update ρ x a)) :=
  bracketAbs_correct x (bracketTranslate e) ρ a

/-- Closed `λ`-terms translate via `bracketTranslate` to closed `Cslib.SKI` terms whose value is
independent of the valuation. -/
theorem bracketTranslate_closed_eval {Var : Type*} [DecidableEq Var] {e : Term Var}
    (he : e.fv = ∅) (ρ : Var → SKI) :
    (bracketTranslate e).toSKI = (bracketTranslate e).eval ρ :=
  CLTerm.toSKI_eq_eval_of_fv_empty (by rw [bracketTranslate_fv, he]) ρ

/-! ### Section 2.2: Non-compositionality of bracket abstraction (`main.tex:216-226`) -/

/-- Whenever `x` occurs free in `e`, the bracket-abstraction translation of `e` cannot appear as
a subterm of the translation of `λ x. e`, because outer abstraction rewrites every subterm
containing `x` (`main.tex:216-226`). -/
theorem bracketTranslate_not_subterm_abs {Var : Type*} [DecidableEq Var] {x : Var} {e : Term Var}
    (hx : x ∈ e.fv) :
    ¬ CLTerm.IsSubterm (bracketTranslate e)
        (bracketTranslate (Term.Context.fill (.abs x .hole) e)) := by
  intro hsub
  have hfv := hsub.fv_subset
  have hx1 : x ∈ (bracketTranslate e).fv := by rwa [bracketTranslate_fv]
  have hx2 : x ∈ (bracketTranslate (Term.abs x e)).fv := hfv hx1
  exact bracketAbs_not_mem_fv x (bracketTranslate e) hx2

/-- Concrete nested-lambda counterexample demonstrating that standard bracket abstraction is not
compositional (`main.tex:216-226`): for `e = λ y. x` and context `C[·] = λ x. [·]`, `e` is a
subterm of `C[e] = λ x. λ y. x`, yet `bracketTranslate e = K x` is not a subterm of
`bracketTranslate (C[e]) = S (K K) I`. -/
theorem bracketTranslate_not_compositional :
    ∃ (e : Term ℕ) (C : Term.Context ℕ),
      bracketTranslate e = .app (.comb K) (.var 0) ∧
      bracketTranslate (C.fill e) =
        .app (.app (.comb S) (.app (.comb K) (.comb K))) (.comb I) ∧
      ¬ CLTerm.IsSubterm (bracketTranslate e) (bracketTranslate (C.fill e)) := by
  refine ⟨Term.abs 1 (Term.var 0), Term.Context.abs 0 Term.Context.hole, ?_, ?_, ?_⟩
  · simp
  · have hfill : (Term.Context.abs 0 Term.Context.hole).fill (Term.abs 1 (Term.var 0)) =
        Term.abs 0 (Term.abs 1 (Term.var 0)) := rfl
    rw [hfill]
    simp
  · apply bracketTranslate_not_subterm_abs (x := 0)
    simp

end Papers.arxiv_1910_03217
