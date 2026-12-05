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

public import Papers.arxiv_1910_03217.CombinatoryLogic
public import Papers.arxiv_1910_03217.Kiselyov
public import Cslib.Languages.LambdaCalculus.Named.Untyped.Properties
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Fin

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn

/-!
# Unhygienic Substitution in `λ_S`, `n!` Closure Denotations, and Permutation Combinators

Formalizes Section 2.4 ("Unhygienic substitution in `λ_S`", `main.tex:287-339`) and Section 3.2
("Translating `λ_S`", including Sections 3.2.1 and 3.2.2, `main.tex:410-535`) of Martin Lester,
*Understanding the Expressive Power of Unhygienic Substitution in Metaprogramming via
Combinatory Logic* (`arXiv:1910.03217`).

## Main definitions

- `LambdaS`, `LambdaS.IsPureLambda`, `LambdaS.IsValue`, `LambdaS.substStage`, `LambdaSRed`:
  staged syntax and unhygienic reduction `unbox (box v) → v` (`main.tex:314-330, 437-452`).
- `SKIExtEquiv`: `n`-ary extensional `Cslib.SKI` joinability equivalence.
- `canonicalVars`, `permVars`, `closeWithPerm`, `permDenotation`, `canonicalDenotation`,
  `closureSetDenotation`: closure-set and canonical-representative denotations of open named
  `λ`-terms (`main.tex:453-493`).
- `permCombinator`, `ClosureOrbitEquiv`: symmetric-group argument-permuting combinators on
  `Cslib.SKI` and closure equivalence classes (`main.tex:494-504`).

## Main results

- `captureExample_reduces`, `alpha_equiv_fails_in_lambdaS`: variable capture in `λ_S`
  (`main.tex:325-330`) and failure of standard `α`-equivalence (`main.tex:430-432, 590`).
- `dynamicBindingExample_reduces`, `dynamicBindingExample_captured_index`: dynamic binding-order
  and de Bruijn index dependence on `(q₁, q₂)` (`main.tex:437-452`).
- `closureSetDenotation_card_le_factorial`, `leftAppChain_closures_pairwise_non_equiv`,
  `leftAppChain_closureSet_card_eq_factorial`, `xyz_closureSet_card_eq_six`: exact `n!`
  semantic lower bound (and `3! = 6` for `x y z`) with pairwise non-joinability in `Cslib.SKI`
  (`main.tex:142-143, 456-474, 593`).
- `permCombinator_spec`, `permCombinator_one`, `permCombinator_mul`,
  `permCombinator_inv_cancel`, `closureOrbitEquiv_equivalence`: `S_n` group action on closures.
- `permCombinator_recovers_permCL`, `permCombinator_recovers_permDenotation_of_applicative`,
  `rev3_recovers_reversed_xyz`: recovery of every binding-order closure from the canonical
  representative (`main.tex:494-504`).
- `no_single_static_order`: impossibility of a single static binding order across splicing
  contexts (`main.tex:505-511`).
-/

public section

namespace Papers.arxiv_1910_03217

open Cslib Cslib.SKI
open Cslib.LambdaCalculus.Named.Untyped (Term)

/-! ### Section 2.4 & 3.2: Staged syntax and unhygienic reduction in `λ_S` -/

/-- Terms of `λ_S` extended with booleans and conditionals as used in Sections 2.4 and 3.2
(`main.tex:312-330, 437-452`). -/
inductive LambdaS (Var : Type*) where
  /-- Variable `x`. -/
  | var (x : Var) : LambdaS Var
  /-- Lambda abstraction `λ x. e`. -/
  | abs (x : Var) (e : LambdaS Var) : LambdaS Var
  /-- Function application `e₁ e₂`. -/
  | app (e₁ e₂ : LambdaS Var) : LambdaS Var
  /-- Code quotation `box e` (may contain free variables). -/
  | box (e : LambdaS Var) : LambdaS Var
  /-- Unhygienic antiquotation / splicing `unbox e`. -/
  | unbox (e : LambdaS Var) : LambdaS Var
  /-- Boolean literal (`main.tex:437-438`). -/
  | boolLit (b : Bool) : LambdaS Var
  /-- Conditional `if c then t else f` (`main.tex:437-446`). -/
  | ite (c t f : LambdaS Var) : LambdaS Var
deriving DecidableEq, Repr

namespace LambdaS

/-- Syntactic sugar `let x = e₁ in e₂ := (λ x. e₂) e₁` (`main.tex:322-323`). -/
def letIn {Var : Type*} (x : Var) (e₁ e₂ : LambdaS Var) : LambdaS Var :=
  .app (.abs x e₂) e₁

/-- Pure `λ`-calculus code templates (free of `box`, `unbox`, and booleans). -/
inductive IsPureLambda {Var : Type*} : LambdaS Var → Prop where
  | var (x : Var) : IsPureLambda (.var x)
  | abs (x : Var) {e : LambdaS Var} : IsPureLambda e → IsPureLambda (.abs x e)
  | app {e₁ e₂ : LambdaS Var} : IsPureLambda e₁ → IsPureLambda e₂ → IsPureLambda (.app e₁ e₂)

/-- Embed a named `Cslib` `λ`-term into `LambdaS`. -/
def ofNamedTerm {Var : Type*} : Term Var → LambdaS Var
  | .var x => .var x
  | .abs x e => .abs x (ofNamedTerm e)
  | .app e₁ e₂ => .app (ofNamedTerm e₁) (ofNamedTerm e₂)

/-- Every embedded named `λ`-term is pure code. -/
theorem isPureLambda_ofNamedTerm {Var : Type*} (e : Term Var) :
    IsPureLambda (ofNamedTerm e) := by
  induction e with
  | var x => exact .var x
  | abs x _ ih => exact .abs x ih
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂

/-- Stage-0 values of `λ_S`: abstractions, booleans, and boxed pure code templates. -/
inductive IsValue {Var : Type*} : LambdaS Var → Prop where
  | abs (x : Var) (e : LambdaS Var) : IsValue (.abs x e)
  | boolLit (b : Bool) : IsValue (.boolLit b)
  | box {e : LambdaS Var} : IsPureLambda e → IsValue (.box e)

/-- Stage-indexed substitution `substStage s x v e` for `λ_S`.
At stage `0`, ordinary variables `x` are replaced by `v`; inside `box` (stage `s + 1`),
quoted binders do not rename or shadow stage-0 variables, while `unbox` drops the stage by `1`
so stage-0 values are spliced unhygienically into stage-1 templates (`main.tex:314-330`). -/
def substStage {Var : Type*} [DecidableEq Var] (stage : ℕ) (x : Var) (v : LambdaS Var) :
    LambdaS Var → LambdaS Var
  | .var y => if stage = 0 ∧ y = x then v else .var y
  | .abs y e =>
    if stage = 0 ∧ y = x then .abs y e
    else .abs y (substStage stage x v e)
  | .app e₁ e₂ => .app (substStage stage x v e₁) (substStage stage x v e₂)
  | .box e => .box (substStage (stage + 1) x v e)
  | .unbox e =>
    match stage with
    | 0 => .unbox (substStage 0 x v e)
    | s + 1 => .unbox (substStage s x v e)
  | .boolLit b => .boolLit b
  | .ite c t f => .ite (substStage stage x v c) (substStage stage x v t) (substStage stage x v f)

end LambdaS

/-- Staged single-step operational semantics of `λ_S` (`main.tex:314-330, 437-452`), featuring
the unhygienic splice rule `unbox (box v) → v` at stage `1` (`main.tex:316`). -/
inductive LambdaSRed {Var : Type*} [DecidableEq Var] : ℕ → LambdaS Var → LambdaS Var → Prop where
  /-- Stage-0 call-by-value `β`-reduction. -/
  | beta0 (x : Var) (e v : LambdaS Var) (hv : LambdaS.IsValue v) :
      LambdaSRed 0 (.app (.abs x e) v) (LambdaS.substStage 0 x v e)
  /-- Stage-0 `if true` reduction. -/
  | iteTrue (t f : LambdaS Var) : LambdaSRed 0 (.ite (.boolLit true) t f) t
  /-- Stage-0 `if false` reduction. -/
  | iteFalse (t f : LambdaS Var) : LambdaSRed 0 (.ite (.boolLit false) t f) f
  /-- Unhygienic `unbox (box v) → v` splice rule (`main.tex:316`). -/
  | unboxBox {v : LambdaS Var} (hv : LambdaS.IsPureLambda v) :
      LambdaSRed 1 (.unbox (.box v)) v
  /-- Congruence under `box` (raises stage by `1`). -/
  | box {s : ℕ} {e e' : LambdaS Var} :
      LambdaSRed (s + 1) e e' → LambdaSRed s (.box e) (.box e')
  /-- Congruence under `unbox` (lowers stage by `1`). -/
  | unbox {s : ℕ} {e e' : LambdaS Var} :
      LambdaSRed s e e' → LambdaSRed (s + 1) (.unbox e) (.unbox e')
  /-- Congruence under stage-1+ `λ`-abstraction (enables splicing under binders). -/
  | abs {s : ℕ} {x : Var} {e e' : LambdaS Var} :
      LambdaSRed (s + 1) e e' → LambdaSRed (s + 1) (.abs x e) (.abs x e')
  /-- Congruence in function position. -/
  | appL {s : ℕ} {e₁ e₁' e₂ : LambdaS Var} :
      LambdaSRed s e₁ e₁' → LambdaSRed s (.app e₁ e₂) (.app e₁' e₂)
  /-- Congruence in argument position. -/
  | appR {s : ℕ} {e₁ e₂ e₂' : LambdaS Var} :
      LambdaSRed s e₂ e₂' → LambdaSRed s (.app e₁ e₂) (.app e₁ e₂')
  /-- Congruence in conditional guard. -/
  | iteC {s : ℕ} {c c' t f : LambdaS Var} :
      LambdaSRed s c c' → LambdaSRed s (.ite c t f) (.ite c' t f)

/-! ### Section 2.4 capture example and failure of `α`-equivalence (`main.tex:325-330, 430-432`) -/

/-- Section 2.4 variable-capture example (`main.tex:326-328`):
`let a = box y in box (λ x. λ y. (unbox a) x)`. -/
def captureExample {Var : Type*} (x y a : Var) : LambdaS Var :=
  LambdaS.letIn a (.box (.var y))
    (.box (.abs x (.abs y (.app (.unbox (.var a)) (.var x)))))

/-- The capture example reduces in `λ_S` to `box (λ x. λ y. y x)`, capturing the previously free
`y` (`main.tex:325-330`). -/
theorem captureExample_reduces {Var : Type*} [DecidableEq Var] (x y a : Var) :
    Relation.ReflTransGen (LambdaSRed 0)
      (captureExample x y a)
      (.box (LambdaS.ofNamedTerm (.abs x (.abs y (.app (.var y) (.var x)))))) := by
  have step1 : LambdaSRed 0 (captureExample x y a)
      (.box (.abs x (.abs y (.app (.unbox (.box (.var y))) (.var x))))) := by
    have h := LambdaSRed.beta0 a
      (.box (.abs x (.abs y (.app (.unbox (.var a)) (.var x)))))
      (.box (.var y)) (.box (.var y))
    simpa [captureExample, LambdaS.letIn, LambdaS.substStage] using h
  have step2 : LambdaSRed 0
      (.box (.abs x (.abs y (.app (.unbox (.box (.var y))) (.var x)))))
      (.box (LambdaS.ofNamedTerm (.abs x (.abs y (.app (.var y) (.var x)))))) :=
    .box (.abs (.abs (.appL (.unboxBox (.var y)))))
  exact Relation.ReflTransGen.trans (.single step1) (.single step2)

/-- Variant of `captureExample` where the inner binder `λ y` has been `α`-renamed to `λ z`. -/
def captureExampleRenamed {Var : Type*} (x y z a : Var) : LambdaS Var :=
  LambdaS.letIn a (.box (.var y))
    (.box (.abs x (.abs z (.app (.unbox (.var a)) (.var x)))))

/-- Failure of standard `α`-equivalence in `λ_S` (`main.tex:430-432, 590`):
renaming the bound variable `y` to a fresh `z` inside `box (λ x. λ y. (unbox a) x)` changes the
evaluated code body from `λ x. λ y. y x` (closed) to `λ x. λ z. y x` (free `y`), which are not
`Cslib` `α`-equivalent. -/
theorem alpha_equiv_fails_in_lambdaS {Var : Type*} [DecidableEq Var]
    {x y z a : Var} (hyx : y ≠ x) (hyz : y ≠ z) :
    let body₁ : Term Var := .abs x (.abs y (.app (.var y) (.var x)))
    let body₂ : Term Var := .abs x (.abs z (.app (.var y) (.var x)))
    Relation.ReflTransGen (LambdaSRed 0) (captureExample x y a)
      (.box (LambdaS.ofNamedTerm body₁)) ∧
    Relation.ReflTransGen (LambdaSRed 0) (captureExampleRenamed x y z a)
      (.box (LambdaS.ofNamedTerm body₂)) ∧
    body₁.fv = ∅ ∧
    y ∈ body₂.fv ∧
    ¬ Term.AlphaEquiv body₁ body₂ := by
  intro body₁ body₂
  refine ⟨captureExample_reduces x y a, ?_, ?_, ?_, ?_⟩
  · have step1 : LambdaSRed 0 (captureExampleRenamed x y z a)
        (.box (.abs x (.abs z (.app (.unbox (.box (.var y))) (.var x))))) := by
      have h := LambdaSRed.beta0 a
        (.box (.abs x (.abs z (.app (.unbox (.var a)) (.var x)))))
        (.box (.var y)) (.box (.var y))
      simpa [captureExampleRenamed, LambdaS.letIn, LambdaS.substStage] using h
    have step2 : LambdaSRed 0
        (.box (.abs x (.abs z (.app (.unbox (.box (.var y))) (.var x)))))
        (.box (LambdaS.ofNamedTerm body₂)) :=
      .box (.abs (.abs (.appL (.unboxBox (.var y)))))
    exact Relation.ReflTransGen.trans (.single step1) (.single step2)
  · ext w; simp [body₁]; tauto
  · simp [body₂, hyx, hyz]
  · intro hα
    have hfv := Term.AlphaEquiv.same_fv hα
    have h1 : body₁.fv = ∅ := by ext w; simp [body₁]; tauto
    have h2 : y ∈ body₂.fv := by simp [body₂, hyx, hyz]
    rw [← hfv, h1] at h2
    exact Finset.notMem_empty y h2

/-! ### Section 3.2 dynamic binding-order example (`main.tex:437-452`) -/

/-- Section 3.2 dynamic binding-order program (`main.tex:439-447`):
```
let a = box x in
let b = box y in
let c = if q₁ then a else b in
if q₂ then box (λ x. λ y. x (unbox c))
      else box (λ y. λ x. x (unbox c))
``` -/
def dynamicBindingExample {Var : Type*} (a b c x y : Var) (q₁ q₂ : Bool) : LambdaS Var :=
  LambdaS.letIn a (.box (.var x))
    (LambdaS.letIn b (.box (.var y))
      (LambdaS.letIn c (.ite (.boolLit q₁) (.var a) (.var b))
        (.ite (.boolLit q₂)
          (.box (.abs x (.abs y (.app (.var x) (.unbox (.var c))))))
          (.box (.abs y (.abs x (.app (.var x) (.unbox (.var c)))))))))

/-- The pure `λ`-term produced inside `box` by `dynamicBindingExample` for booleans `(q₁, q₂)`. -/
def dynamicResultBody {Var : Type*} (x y : Var) (q₁ q₂ : Bool) : Term Var :=
  let v := if q₁ then Term.var x else Term.var y
  if q₂ then Term.abs x (Term.abs y (Term.app (Term.var x) v))
  else Term.abs y (Term.abs x (Term.app (Term.var x) v))

/-- Exact reduction of Lester's dynamic binding-order example for all `(q₁, q₂) : Bool × Bool`
(`main.tex:437-452`). -/
theorem dynamicBindingExample_reduces {Var : Type*} [DecidableEq Var]
    {a b c x y : Var} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (q₁ q₂ : Bool) :
    Relation.ReflTransGen (LambdaSRed 0)
      (dynamicBindingExample a b c x y q₁ q₂)
      (.box (LambdaS.ofNamedTerm (dynamicResultBody x y q₁ q₂))) := by
  have hba : b ≠ a := Ne.symm hab
  have hca : c ≠ a := Ne.symm hac
  have hcb : c ≠ b := Ne.symm hbc
  -- Step 1: reduce `let a = box x`
  have s1 : LambdaSRed 0 (dynamicBindingExample a b c x y q₁ q₂)
      (LambdaS.letIn b (.box (.var y))
        (LambdaS.letIn c (.ite (.boolLit q₁) (.box (.var x)) (.var b))
          (.ite (.boolLit q₂)
            (.box (.abs x (.abs y (.app (.var x) (.unbox (.var c))))))
            (.box (.abs y (.abs x (.app (.var x) (.unbox (.var c))))))))) := by
    have h := LambdaSRed.beta0 a
      (LambdaS.letIn b (.box (.var y))
        (LambdaS.letIn c (.ite (.boolLit q₁) (.var a) (.var b))
          (.ite (.boolLit q₂)
            (.box (.abs x (.abs y (.app (.var x) (.unbox (.var c))))))
            (.box (.abs y (.abs x (.app (.var x) (.unbox (.var c)))))))))
      (.box (.var x)) (.box (.var x))
    simpa [dynamicBindingExample, LambdaS.letIn, LambdaS.substStage, hba, hca] using h
  -- Step 2: reduce `let b = box y`
  let bodyC : LambdaS Var :=
    .ite (.boolLit q₂)
      (.box (.abs x (.abs y (.app (.var x) (.unbox (.var c))))))
      (.box (.abs y (.abs x (.app (.var x) (.unbox (.var c))))))
  have s2 : LambdaSRed 0
      (LambdaS.letIn b (.box (.var y))
        (LambdaS.letIn c (.ite (.boolLit q₁) (.box (.var x)) (.var b)) bodyC))
      (LambdaS.letIn c (.ite (.boolLit q₁) (.box (.var x)) (.box (.var y))) bodyC) := by
    have h := LambdaSRed.beta0 b
      (LambdaS.letIn c (.ite (.boolLit q₁) (.box (.var x)) (.var b)) bodyC)
      (.box (.var y)) (.box (.var y))
    simpa [LambdaS.letIn, LambdaS.substStage, bodyC, hcb] using h
  -- Step 3: reduce `if q₁`, `let c = box v`, `if q₂`, and `unbox (box v)`
  let v : Var := if q₁ then x else y
  have s3 : LambdaSRed 0
      (LambdaS.letIn c (.ite (.boolLit q₁) (.box (.var x)) (.box (.var y))) bodyC)
      (LambdaS.letIn c (.box (.var v)) bodyC) := by
    cases q₁
    · exact .appR (.iteFalse _ _)
    · exact .appR (.iteTrue _ _)
  have s4 : LambdaSRed 0
      (LambdaS.letIn c (.box (.var v)) bodyC)
      (.ite (.boolLit q₂)
        (.box (.abs x (.abs y (.app (.var x) (.unbox (.box (.var v)))))))
        (.box (.abs y (.abs x (.app (.var x) (.unbox (.box (.var v)))))))) := by
    have h := LambdaSRed.beta0 c bodyC (.box (.var v)) (.box (.var v))
    simpa [LambdaS.letIn, LambdaS.substStage, bodyC] using h
  cases q₂
  · have s5 : LambdaSRed 0
        (.ite (.boolLit false)
          (.box (.abs x (.abs y (.app (.var x) (.unbox (.box (.var v)))))))
          (.box (.abs y (.abs x (.app (.var x) (.unbox (.box (.var v))))))))
        (.box (.abs y (.abs x (.app (.var x) (.unbox (.box (.var v))))))) :=
      .iteFalse _ _
    have s6 : LambdaSRed 0
        (.box (.abs y (.abs x (.app (.var x) (.unbox (.box (.var v)))))))
        (.box (LambdaS.ofNamedTerm (dynamicResultBody x y q₁ false))) := by
      cases q₁ <;> exact .box (.abs (.abs (.appR (.unboxBox (.var _)))))
    exact (((((Relation.ReflTransGen.single s1).tail s2).tail s3).tail s4).tail s5).tail s6
  · have s5 : LambdaSRed 0
        (.ite (.boolLit true)
          (.box (.abs x (.abs y (.app (.var x) (.unbox (.box (.var v)))))))
          (.box (.abs y (.abs x (.app (.var x) (.unbox (.box (.var v))))))))
        (.box (.abs x (.abs y (.app (.var x) (.unbox (.box (.var v))))))) :=
      .iteTrue _ _
    have s6 : LambdaSRed 0
        (.box (.abs x (.abs y (.app (.var x) (.unbox (.box (.var v)))))))
        (.box (LambdaS.ofNamedTerm (dynamicResultBody x y q₁ true))) := by
      cases q₁ <;> exact .box (.abs (.abs (.appR (.unboxBox (.var _)))))
    exact (((((Relation.ReflTransGen.single s1).tail s2).tail s3).tail s4).tail s5).tail s6

/-- De Bruijn translation of the evaluated body in `dynamicBindingExample` (`main.tex:448-452`):
the de Bruijn index of the dynamically captured variable is `if q₁ == q₂ then 1 else 0`, so it
depends dynamically on both `q₁` and `q₂`. -/
theorem dynamicBindingExample_captured_index {Var : Type*} [DecidableEq Var]
    {x y : Var} (hxy : x ≠ y) (q₁ q₂ : Bool) :
    namedToDB [] (dynamicResultBody x y q₁ q₂) =
      .abs (.abs (.app (.var (if q₂ then 1 else 0))
        (.var (if q₁ == q₂ then 1 else 0)))) := by
  have hyx : y ≠ x := Ne.symm hxy
  cases q₁ <;> cases q₂ <;> simp [dynamicResultBody, hxy, hyx]

/-! ### Section 3.2.1: Set of `n!` closures and pairwise non-joinability in `Cslib.SKI` -/

/-- `S` has no reductions in `Cslib.SKI`. -/
private theorem ski_S_mred_eq {a : SKI} (h : Relation.ReflTransGen SKI.Red S a) : a = S := by
  rw [← SKI.reflTransGen_parallelReduction_mRed] at h
  induction h with
  | refl => rfl
  | tail _ step ih => subst ih; exact SKI.S_irreducible _ step

/-- `K` has no reductions in `Cslib.SKI`. -/
private theorem ski_K_mred_eq {a : SKI} (h : Relation.ReflTransGen SKI.Red K a) : a = K := by
  rw [← SKI.reflTransGen_parallelReduction_mRed] at h
  induction h with
  | refl => rfl
  | tail _ step ih => subst ih; exact SKI.K_irreducible _ step

/-- `S` and `K` are not joinable in `Cslib.SKI`. -/
theorem ski_S_K_not_join : ¬ Relation.Join (Relation.ReflTransGen SKI.Red) S K := by
  intro ⟨z, hS, hK⟩
  have h1 := ski_S_mred_eq hS
  have h2 := ski_K_mred_eq hK
  rw [h1] at h2
  cases h2

/-- Multi-step reduction is congruent under `applyList` on the function position. -/
theorem applyList_mred_head {f f' : SKI} (xs : List SKI)
    (h : Relation.ReflTransGen SKI.Red f f') :
    Relation.ReflTransGen SKI.Red (f.applyList xs) (f'.applyList xs) := by
  induction xs generalizing f f' with
  | nil => exact h
  | cons x rest ih => exact ih (SKI.MRed.head x h)

/-- Joinability is congruent under `applyList` on the function position. -/
theorem applyList_join_head {f f' : SKI} (xs : List SKI)
    (h : Relation.Join (Relation.ReflTransGen SKI.Red) f f') :
    Relation.Join (Relation.ReflTransGen SKI.Red) (f.applyList xs) (f'.applyList xs) := by
  obtain ⟨z, hz, hz'⟩ := h
  exact ⟨z.applyList xs, applyList_mred_head xs hz, applyList_mred_head xs hz'⟩

/-- `n`-ary extensional equivalence in `Cslib.SKI`: two combinators are `SKIExtEquiv n` iff
applying them to any `n` arguments yields joinable `SKI` terms. -/
def SKIExtEquiv (n : ℕ) (f g : SKI) : Prop :=
  ∀ args : Fin n → SKI,
    Relation.Join (Relation.ReflTransGen SKI.Red)
      (f.applyList (List.ofFn args)) (g.applyList (List.ofFn args))

/-- `SKIExtEquiv n` is an equivalence relation. -/
theorem skiExtEquiv_equivalence (n : ℕ) : Equivalence (SKIExtEquiv n) where
  refl _ _ := SKI.join_mRed_equivalence.refl _
  symm h args := SKI.join_mRed_equivalence.symm (h args)
  trans h₁ h₂ args := SKI.join_mRed_equivalence.trans (h₁ args) (h₂ args)

/-- Joinable `SKI` terms are `n`-arily extensionally equivalent for every `n`. -/
theorem join_implies_skiExtEquiv {n : ℕ} {f g : SKI}
    (h : Relation.Join (Relation.ReflTransGen SKI.Red) f g) : SKIExtEquiv n f g :=
  fun args => applyList_join_head (List.ofFn args) h

/-- Canonical ascending list of free variables of a named `λ`-term under a linear order on `Var`
(`main.tex:484-492`). -/
def canonicalVars {Var : Type*} [LinearOrder Var] (e : Term Var) : List Var :=
  e.fv.sort (· ≤ ·)

/-- Permuted list of free variables of `e` determined by `σ : Equiv.Perm (Fin e.fv.card)`. -/
def permVars {Var : Type*} [LinearOrder Var] (e : Term Var)
    (σ : Equiv.Perm (Fin e.fv.card)) : List Var :=
  List.ofFn fun i : Fin e.fv.card =>
    (canonicalVars e)[(σ i).val]'(by rw [canonicalVars, Finset.length_sort]; exact (σ i).isLt)

@[simp] theorem permVars_length {Var : Type*} [LinearOrder Var] (e : Term Var)
    (σ : Equiv.Perm (Fin e.fv.card)) : (permVars e σ).length = e.fv.card := by
  simp [permVars]

/-- Every element of `permVars e σ` belongs to `e.fv`, and conversely. -/
theorem mem_permVars_iff {Var : Type*} [LinearOrder Var] (e : Term Var)
    (σ : Equiv.Perm (Fin e.fv.card)) (x : Var) :
    x ∈ permVars e σ ↔ x ∈ e.fv := by
  rw [permVars, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    have hmem : (canonicalVars e)[(σ i).val]'(by
        rw [canonicalVars, Finset.length_sort]; exact (σ i).isLt) ∈ canonicalVars e :=
      List.getElem_mem _
    exact (Finset.mem_sort (r := (· ≤ ·))).mp hmem
  · intro hx
    have hmem : x ∈ canonicalVars e := (Finset.mem_sort (r := (· ≤ ·))).mpr hx
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    have hk' : k < e.fv.card := by rwa [canonicalVars, Finset.length_sort] at hk
    refine ⟨σ⁻¹ ⟨k, hk'⟩, ?_⟩
    simpa using hget

/-- `permVars e σ` has no duplicate variables. -/
theorem permVars_nodup {Var : Type*} [LinearOrder Var] (e : Term Var)
    (σ : Equiv.Perm (Fin e.fv.card)) : (permVars e σ).Nodup := by
  rw [permVars, List.nodup_ofFn]
  intro i j h
  have hnd : (canonicalVars e).Nodup := Finset.sort_nodup e.fv (· ≤ ·)
  have heq := (List.Nodup.getElem_inj_iff hnd).mp h
  exact σ.injective (Fin.ext heq)

/-- Close an open named `λ`-term under an explicit outermost-first variable list. -/
def closeWithList {Var : Type*} (vars : List Var) (e : Term Var) : Term Var :=
  vars.foldr Term.abs e

/-- Close an open named `λ`-term under the variable ordering `permVars e σ` (`main.tex:456-473`). -/
def closeWithPerm {Var : Type*} [LinearOrder Var] (e : Term Var)
    (σ : Equiv.Perm (Fin e.fv.card)) : Term Var :=
  closeWithList (permVars e σ) e

/-- Kiselyov `SKI` denotation of closing `e` under variable ordering `vars`. -/
def denoteWithList {Var : Type*} [DecidableEq Var] (vars : List Var) (e : Term Var) : SKI :=
  (kiselyov (namedToDB [] (closeWithList vars e))).toClosure

/-- Kiselyov `SKI` denotation of closing `e` under permutation `σ` (`main.tex:456-473`). -/
def permDenotation {Var : Type*} [LinearOrder Var] (e : Term Var)
    (σ : Equiv.Perm (Fin e.fv.card)) : SKI :=
  denoteWithList (permVars e σ) e

/-- Canonical-representative denotation (`σ = 1`, `main.tex:489-493`): binds free variables in
ascending order from outside in (decreasing order from inside out), yielding
`⟦λ x. λ y. λ z. x y z⟧` for `x < y < z`. -/
def canonicalDenotation {Var : Type*} [LinearOrder Var] (e : Term Var) : SKI :=
  permDenotation e 1

/-- Set-of-closures denotation `(set_of_closures, unbound_count)` for an open term `e`
(`main.tex:456-474`). -/
def closureSetDenotation {Var : Type*} [LinearOrder Var] (e : Term Var) : Finset SKI × ℕ :=
  (Finset.univ.image (permDenotation e), e.fv.card)

/-- Upper bound: the set of closure denotations of a term with `n` free variables has at most
`n!` elements (`main.tex:458`). -/
theorem closureSetDenotation_card_le_factorial {Var : Type*} [LinearOrder Var] (e : Term Var) :
    (closureSetDenotation e).1.card ≤ e.fv.card.factorial := by
  calc
    (closureSetDenotation e).1.card
        = (Finset.univ.image (permDenotation e)).card := rfl
    _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin e.fv.card))).card := Finset.card_image_le
    _ = Fintype.card (Equiv.Perm (Fin e.fv.card)) := Finset.card_univ
    _ = (Fintype.card (Fin e.fv.card)).factorial := Fintype.card_perm
    _ = e.fv.card.factorial := by rw [Fintype.card_fin]

/-- Left-associated application chain `(((x_0 x_1) x_2) ... x_m)` on variables `0, ..., m`. -/
def leftAppChainAux : ℕ → Term ℕ
  | 0 => .var 0
  | m + 1 => .app (leftAppChainAux m) (.var (m + 1))

/-- Family of open terms with exactly `n` free variables generalizing Lester's `x y z`
(`n = 3`, `main.tex:459-473`): `leftAppChain 0 = λ x. x` and
`leftAppChain (m + 1) = (((x_0 x_1) ... ) x_m)`. -/
def leftAppChain : ℕ → Term ℕ
  | 0 => .abs 0 (.var 0)
  | m + 1 => leftAppChainAux m

/-- Lester's concrete 3-variable open term `x y z` (`main.tex:459-473, 491-503`), with
`x = 0 < y = 1 < z = 2`. -/
def xyzTerm : Term ℕ :=
  leftAppChain 3

theorem leftAppChainAux_fv (m : ℕ) : (leftAppChainAux m).fv = Finset.range (m + 1) := by
  induction m with
  | zero => ext x; simp [leftAppChainAux]
  | succ m ih =>
    have hfv : (leftAppChainAux (m + 1)).fv = (leftAppChainAux m).fv ∪ {m + 1} := rfl
    rw [hfv, ih]
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton]
    omega

/-- `leftAppChain n` has exactly `n` free variables. -/
theorem leftAppChain_fv_card (n : ℕ) : (leftAppChain n).fv.card = n := by
  cases n with
  | zero =>
    have h : (leftAppChain 0).fv = ∅ := by ext x; simp [leftAppChain]
    simp [h]
  | succ m =>
    simp [leftAppChain, leftAppChainAux_fv]

private theorem finset_range_sort (n : ℕ) :
    (Finset.range n).sort (· ≤ ·) = List.range n :=
  Finset.sort_range n

/-- Helper: `lookupIndex` in a duplicate-free list recovers the unique position. -/
private theorem lookupIndex_getElem {Var : Type*} [DecidableEq Var] {l : List Var}
    (hnd : l.Nodup) {k : ℕ} (hk : k < l.length) :
    lookupIndex l[k] l = some k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons y rest ih =>
    rw [List.nodup_cons] at hnd
    cases k with
    | zero => simp
    | succ k =>
      have hmem : rest[k]'(Nat.lt_of_succ_lt_succ hk) ∈ rest := List.getElem_mem _
      have hne : rest[k]'(Nat.lt_of_succ_lt_succ hk) ≠ y := fun h => hnd.1 (h ▸ hmem)
      simp only [List.getElem_cons_succ, lookupIndex_cons, hne, ↓reduceIte]
      rw [ih hnd.2 (Nat.lt_of_succ_lt_succ hk)]
      rfl

/-- Evaluation of `denoteWithList vars e` applied to `args` reduces to evaluating
`kiselyov (namedToDB vars.reverse e)` in `args.reverse`. -/
theorem denoteWithList_applyList_sound {Var : Type*} [DecidableEq Var]
    {vars : List Var} {e : Term Var} (hcov : ∀ x ∈ e.fv, x ∈ vars)
    {args : List SKI} (hlen : args.length = vars.length) :
    Relation.ReflTransGen SKI.Red
      ((denoteWithList vars e).applyList args)
      ((kiselyov (namedToDB vars.reverse e)).eval args.reverse) := by
  have hsc : (namedToDB vars.reverse e).Scoped vars.length := by
    have h := namedToDB_scoped (ctx := vars.reverse) (e := e)
      (fun x hx => List.mem_reverse.mpr (hcov x hx))
    rwa [List.length_reverse] at h
  have hd : (kiselyov (namedToDB vars.reverse e)).depth ≤ vars.length :=
    depth_kiselyov_le_of_scoped hsc
  have hcl : denoteWithList vars e =
      KisDen.closeN vars.length (kiselyov (namedToDB vars.reverse e)) := by
    simp only [denoteWithList, closeWithList, namedToDB_foldr_abs, List.append_nil,
      kiselyov_absIter, KisDen.toClosure_lam_iterate]
  rw [hcl]
  have hsound := KisDen.closeN_applyList_sound (n := vars.length)
    (d := kiselyov (namedToDB vars.reverse e)) (env := args.reverse) hd
    (by rw [List.length_reverse, hlen])
  rwa [List.reverse_reverse] at hsound

/-- For any duplicate-free list `vars` of length `n` and `args : Fin n → SKI`, evaluating a
variable `vars[idx]` in `(kiselyov (namedToDB vars.reverse (.var vars[idx]))).eval
(List.ofFn args).reverse` reduces to `args idx`. -/
private theorem kiselyov_namedToDB_var_eval {Var : Type*} [DecidableEq Var]
    {n : ℕ} {vars : List Var} (hnd : vars.Nodup) (hlen : vars.length = n)
    (idx : Fin n) (args : Fin n → SKI) :
    Relation.ReflTransGen SKI.Red
      ((kiselyov (namedToDB vars.reverse (.var (vars[idx.val]'(by omega))))).eval
        (List.ofFn args).reverse)
      (args idx) := by
  have hk_lt : n - 1 - idx.val < vars.reverse.length := by
    rw [List.length_reverse, hlen]; omega
  have hget_rev : vars.reverse[n - 1 - idx.val]'hk_lt = vars[idx.val]'(by omega) := by
    rw [List.getElem_reverse]
    congr 1
    omega
  have hlook : lookupIndex (vars[idx.val]'(by omega)) vars.reverse = some (n - 1 - idx.val) := by
    rw [← hget_rev]
    exact lookupIndex_getElem (List.nodup_reverse.mpr hnd) hk_lt
  have hlen_args : n - 1 - idx.val < (List.ofFn args).reverse.length := by
    rw [List.length_reverse, List.length_ofFn]; omega
  have hget_args : (List.ofFn args).reverse[n - 1 - idx.val]'hlen_args = args idx := by
    rw [List.getElem_reverse, List.getElem_ofFn]
    congr 1
    ext
    simp only [List.length_ofFn]
    omega
  have hv := kiselyov_var_eval (k := n - 1 - idx.val) (env := (List.ofFn args).reverse) hlen_args
  rw [hget_args] at hv
  simpa [hlook] using hv

/-- Constant-discarding combinator `constDiscard k t` taking `k` arguments and reducing to `t`. -/
def constDiscard (k : ℕ) (t : SKI) : SKI :=
  (SKI.Polynomial.term t : SKI.Polynomial k).toSKI

theorem constDiscard_correct (k : ℕ) (t : SKI) (xs : List SKI) (hxs : xs.length = k) :
    Relation.ReflTransGen SKI.Red ((constDiscard k t).applyList xs) t :=
  (SKI.Polynomial.term t : SKI.Polynomial k).toSKI_correct xs hxs

/-- Projection combinator `projComb k i` taking `k` arguments and returning the `i`-th one. -/
def projComb (k : ℕ) (i : Fin k) : SKI :=
  (SKI.Polynomial.var i : SKI.Polynomial k).toSKI

theorem projComb_correct (k : ℕ) (i : Fin k) (xs : List SKI) (hxs : xs.length = k) :
    Relation.ReflTransGen SKI.Red ((projComb k i).applyList xs) (xs[i.val]'(by omega)) :=
  (SKI.Polynomial.var i : SKI.Polynomial k).toSKI_correct xs hxs

/-- Evaluating `leftAppChainAux k` under a permutation `σ` of `Fin (m + 1)` (for `k ≤ m`) reduces
to the left-associated `SKI` application of `args (σ⁻¹ 0), ..., args (σ⁻¹ k)`. -/
private theorem eval_leftAppChainAux_perm {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (args : Fin (m + 1) → SKI) :
    ∀ k (hk : k ≤ m),
      let vars : List ℕ := List.ofFn (fun i : Fin (m + 1) => (σ i).val)
      Relation.ReflTransGen SKI.Red
        ((kiselyov (namedToDB vars.reverse (leftAppChainAux k))).eval (List.ofFn args).reverse)
        ((args (σ⁻¹ ⟨0, Nat.zero_lt_succ m⟩)).applyList
          (List.ofFn fun j : Fin k => args (σ⁻¹ ⟨j.val + 1, by omega⟩))) := by
  intro k hk vars
  have hnd : vars.Nodup := by
    rw [List.nodup_ofFn]
    intro i j hij
    exact σ.injective (Fin.ext hij)
  have hlen : vars.length = m + 1 := List.length_ofFn
  induction k with
  | zero =>
    have hget : vars[(σ⁻¹ ⟨0, Nat.zero_lt_succ m⟩).val]'(by rw [hlen]; exact (σ⁻¹ _).isLt) = 0 := by
      simp only [vars, List.getElem_ofFn, Fin.eta]
      exact congrArg Fin.val (σ.apply_symm_apply ⟨0, Nat.zero_lt_succ m⟩)
    have hv := kiselyov_namedToDB_var_eval hnd hlen (σ⁻¹ ⟨0, Nat.zero_lt_succ m⟩) args
    rw [hget] at hv
    simpa [leftAppChainAux, SKI.applyList] using hv
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hk)
    have hget :
        vars[(σ⁻¹ ⟨k + 1, by omega⟩).val]'(by rw [hlen]; exact (σ⁻¹ _).isLt) = k + 1 := by
      simp only [vars, List.getElem_ofFn, Fin.eta]
      exact congrArg Fin.val (σ.apply_symm_apply ⟨k + 1, by omega⟩)
    have hv := kiselyov_namedToDB_var_eval hnd hlen (σ⁻¹ ⟨k + 1, by omega⟩) args
    rw [hget] at hv
    have happ := kiselyov_app_eval
      (namedToDB vars.reverse (leftAppChainAux k))
      (namedToDB vars.reverse (.var (k + 1)))
      (List.ofFn args).reverse
    have hstep := Relation.ReflTransGen.trans happ (SKI.parallel_mRed ih' hv)
    have hlist :
        List.ofFn (fun j : Fin (k + 1) => args (σ⁻¹ ⟨j.val + 1, by omega⟩)) =
          List.ofFn (fun j : Fin k => args (σ⁻¹ ⟨j.val + 1, by omega⟩)) ++
            [args (σ⁻¹ ⟨k + 1, by omega⟩)] := by
      refine List.ext_getElem (by simp) ?_
      intro i hi₁ hi₂
      by_cases hik : i < k
      · rw [List.getElem_append_left (by simpa using hik)]
        simp only [List.getElem_ofFn]
      · have hieq : i = k := by simp only [List.length_ofFn] at hi₁; omega
        subst hieq
        rw [List.getElem_append_right (by simp)]
        simp only [List.getElem_ofFn, List.length_ofFn, Nat.sub_self, List.getElem_singleton]
    rw [hlist, SKI.applyList_concat]
    simpa [leftAppChainAux] using hstep

/-- Permuted `permVars` of `leftAppChain (m + 1)` equals the `List.ofFn` of `σ`. -/
private theorem permVars_leftAppChain_succ (m : ℕ)
    (σ : Equiv.Perm (Fin (leftAppChain (m + 1)).fv.card)) :
    permVars (leftAppChain (m + 1)) σ =
      List.ofFn (fun i : Fin (m + 1) =>
        ((Equiv.permCongr (finCongr (leftAppChain_fv_card (m + 1))) σ) i).val) := by
  have hsort : canonicalVars (leftAppChain (m + 1)) = List.range (m + 1) := by
    simp only [canonicalVars, leftAppChain, leftAppChainAux_fv]
    exact finset_range_sort (m + 1)
  refine List.ext_getElem (by simp [leftAppChain_fv_card]) ?_
  intro i hi₁ hi₂
  simp only [permVars, List.getElem_ofFn, hsort, List.getElem_range]
  simp [Equiv.permCongr_apply, finCongr_apply]

/-- Pairwise extensional non-joinability of all `n!` closures of `leftAppChain n` in `Cslib.SKI`
(`main.tex:142-143, 456-474, 593`): distinct permutations yield semantically non-equivalent
combinators that cannot be collapsed by any `SKI` reduction. -/
theorem leftAppChain_closures_pairwise_non_equiv (n : ℕ)
    {σ τ : Equiv.Perm (Fin (leftAppChain n).fv.card)} (hne : σ ≠ τ) :
    ¬ SKIExtEquiv (leftAppChain n).fv.card
        (permDenotation (leftAppChain n) σ)
        (permDenotation (leftAppChain n) τ) := by
  cases n with
  | zero =>
    have h0 : (leftAppChain 0).fv.card = 0 := leftAppChain_fv_card 0
    have : σ = τ := by
      ext i
      have hlt : i.val < (leftAppChain 0).fv.card := i.isLt
      omega
    exact (hne this).elim
  | succ m =>
    have hcard : (leftAppChain (m + 1)).fv.card = m + 1 := leftAppChain_fv_card (m + 1)
    let eFin : Fin (leftAppChain (m + 1)).fv.card ≃ Fin (m + 1) := finCongr hcard
    let σ' : Equiv.Perm (Fin (m + 1)) := Equiv.permCongr eFin σ
    let τ' : Equiv.Perm (Fin (m + 1)) := Equiv.permCongr eFin τ
    have hne' : σ' ≠ τ' := fun h => hne ((Equiv.permCongr eFin).injective h)
    have hinv_ne : σ'⁻¹ ≠ τ'⁻¹ := fun h => hne' (inv_injective h)
    -- Helper: reducing `permDenotation (leftAppChain (m + 1)) ρ` on `args' : Fin (m + 1) → SKI`
    have heval : ∀ (ρ : Equiv.Perm (Fin (leftAppChain (m + 1)).fv.card))
        (args' : Fin (m + 1) → SKI),
        Relation.ReflTransGen SKI.Red
          ((permDenotation (leftAppChain (m + 1)) ρ).applyList (List.ofFn args'))
          ((args' ((Equiv.permCongr eFin ρ)⁻¹ ⟨0, Nat.zero_lt_succ m⟩)).applyList
            (List.ofFn fun j : Fin m =>
              args' ((Equiv.permCongr eFin ρ)⁻¹ ⟨j.val + 1, by omega⟩))) := by
      intro ρ args'
      have hcov : ∀ x ∈ (leftAppChain (m + 1)).fv, x ∈ permVars (leftAppChain (m + 1)) ρ :=
        fun x hx => (mem_permVars_iff _ ρ x).mpr hx
      have hlen : (List.ofFn args').length = (permVars (leftAppChain (m + 1)) ρ).length := by
        simp [hcard]
      rw [permDenotation]
      have h1 := denoteWithList_applyList_sound hcov hlen
      rw [permVars_leftAppChain_succ m ρ] at h1 ⊢
      have h2 := eval_leftAppChainAux_perm (Equiv.permCongr eFin ρ) args' m (le_refl m)
      exact Relation.ReflTransGen.trans h1 h2
    -- Distinguish `σ'` and `τ'` via `constDiscard` (head differs) or `projComb` (argument differs)
    intro hext
    have hext' : ∀ args' : Fin (m + 1) → SKI,
        Relation.Join (Relation.ReflTransGen SKI.Red)
          ((permDenotation (leftAppChain (m + 1)) σ).applyList (List.ofFn args'))
          ((permDenotation (leftAppChain (m + 1)) τ).applyList (List.ofFn args')) := by
      intro args'
      have h := hext (args' ∘ eFin)
      have hl : List.ofFn (args' ∘ eFin) = List.ofFn args' := by
        refine List.ext_getElem (by simp [hcard]) ?_
        intro i hi₁ hi₂
        simp only [List.getElem_ofFn, Function.comp_apply, eFin, finCongr_apply, Fin.cast_mk]
      rwa [hl] at h
    by_cases hhead : σ'⁻¹ ⟨0, Nat.zero_lt_succ m⟩ ≠ τ'⁻¹ ⟨0, Nat.zero_lt_succ m⟩
    · -- Case 1: head positions differ (`p ≠ q`)
      let p := σ'⁻¹ ⟨0, Nat.zero_lt_succ m⟩
      let q := τ'⁻¹ ⟨0, Nat.zero_lt_succ m⟩
      let args' : Fin (m + 1) → SKI :=
        fun j => if j = p then constDiscard m S else if j = q then constDiscard m K else I
      have hσ : Relation.ReflTransGen SKI.Red
          ((permDenotation (leftAppChain (m + 1)) σ).applyList (List.ofFn args')) S := by
        refine Relation.ReflTransGen.trans (heval σ args') ?_
        have hp : args' p = constDiscard m S := by simp [args']
        change Relation.ReflTransGen SKI.Red ((args' p).applyList _) S
        rw [hp]
        exact constDiscard_correct m S _ (by simp)
      have hτ : Relation.ReflTransGen SKI.Red
          ((permDenotation (leftAppChain (m + 1)) τ).applyList (List.ofFn args')) K := by
        refine Relation.ReflTransGen.trans (heval τ args') ?_
        have hqp : q ≠ p := Ne.symm hhead
        have hq : args' q = constDiscard m K := by simp [args', hqp]
        change Relation.ReflTransGen SKI.Red ((args' q).applyList _) K
        rw [hq]
        exact constDiscard_correct m K _ (by simp)
      have hSK : Relation.Join (Relation.ReflTransGen SKI.Red) S K :=
        SKI.join_mRed_equivalence.trans
          (SKI.join_mRed_equivalence.symm (Relation.Join.single hσ))
          (SKI.join_mRed_equivalence.trans (hext' args') (Relation.Join.single hτ))
      exact ski_S_K_not_join hSK
    · -- Case 2: same head position `h`, differ at some argument position `r.succ`
      push Not at hhead
      have hex : ∃ k : Fin (m + 1), σ'⁻¹ k ≠ τ'⁻¹ k := by
        by_contra hall
        push Not at hall
        exact hinv_ne (Equiv.ext hall)
      obtain ⟨k, hk⟩ := hex
      have hk0 : k.val ≠ 0 := by
        intro h0
        have : k = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext h0
        exact hk (this ▸ hhead)
      let r : Fin m := ⟨k.val - 1, by omega⟩
      have hrk : (⟨r.val + 1, by omega⟩ : Fin (m + 1)) = k := Fin.ext (by simp [r]; omega)
      let h := σ'⁻¹ ⟨0, Nat.zero_lt_succ m⟩
      let p := σ'⁻¹ k
      let q := τ'⁻¹ k
      have hph : p ≠ h := fun heq => hk0 (congrArg Fin.val (σ'⁻¹.injective heq))
      have hqh : q ≠ h := by
        intro heq
        have : τ'⁻¹ k = τ'⁻¹ ⟨0, Nat.zero_lt_succ m⟩ := heq.trans hhead
        exact hk0 (congrArg Fin.val (τ'⁻¹.injective this))
      have hqp : q ≠ p := Ne.symm hk
      let args' : Fin (m + 1) → SKI :=
        fun j => if j = h then projComb m r else if j = p then S else if j = q then K else I
      have hσ : Relation.ReflTransGen SKI.Red
          ((permDenotation (leftAppChain (m + 1)) σ).applyList (List.ofFn args')) S := by
        refine Relation.ReflTransGen.trans (heval σ args') ?_
        have hh : args' h = projComb m r := by simp [args']
        change Relation.ReflTransGen SKI.Red
          ((args' h).applyList (List.ofFn fun j : Fin m => args' (σ'⁻¹ ⟨j.val + 1, by omega⟩))) S
        rw [hh]
        have hproj := projComb_correct m r
          (List.ofFn fun j : Fin m => args' (σ'⁻¹ ⟨j.val + 1, by omega⟩)) (by simp)
        have hget : (List.ofFn fun j : Fin m => args' (σ'⁻¹ ⟨j.val + 1, by omega⟩))[r.val]'(by
            simp) = S := by
          simp only [List.getElem_ofFn, hrk]
          change args' p = S
          simp [args', hph]
        rwa [hget] at hproj
      have hτ : Relation.ReflTransGen SKI.Red
          ((permDenotation (leftAppChain (m + 1)) τ).applyList (List.ofFn args')) K := by
        refine Relation.ReflTransGen.trans (heval τ args') ?_
        have hh : args' (τ'⁻¹ ⟨0, Nat.zero_lt_succ m⟩) = projComb m r := by
          rw [← hhead]; simp [args', h]
        change Relation.ReflTransGen SKI.Red
          ((args' (τ'⁻¹ ⟨0, Nat.zero_lt_succ m⟩)).applyList
            (List.ofFn fun j : Fin m => args' (τ'⁻¹ ⟨j.val + 1, by omega⟩))) K
        rw [hh]
        have hproj := projComb_correct m r
          (List.ofFn fun j : Fin m => args' (τ'⁻¹ ⟨j.val + 1, by omega⟩)) (by simp)
        have hget : (List.ofFn fun j : Fin m => args' (τ'⁻¹ ⟨j.val + 1, by omega⟩))[r.val]'(by
            simp) = K := by
          simp only [List.getElem_ofFn, hrk]
          change args' q = K
          simp [args', hqh, hqp]
        rwa [hget] at hproj
      have hSK : Relation.Join (Relation.ReflTransGen SKI.Red) S K :=
        SKI.join_mRed_equivalence.trans
          (SKI.join_mRed_equivalence.symm (Relation.Join.single hσ))
          (SKI.join_mRed_equivalence.trans (hext' args') (Relation.Join.single hτ))
      exact ski_S_K_not_join hSK

/-- Exact `n!` lower bound (`main.tex:142-143, 458, 593`): the closure-set denotation of
`leftAppChain n` has cardinality exactly `n!` (and unbound count `n`). -/
theorem leftAppChain_closureSet_card_eq_factorial (n : ℕ) :
    (closureSetDenotation (leftAppChain n)).1.card = n.factorial ∧
    (closureSetDenotation (leftAppChain n)).2 = n := by
  refine ⟨?_, leftAppChain_fv_card n⟩
  have hinj : Function.Injective (permDenotation (leftAppChain n)) := by
    intro σ τ hEq
    by_contra hne
    have hnot := leftAppChain_closures_pairwise_non_equiv n hne
    exact hnot (hEq ▸ (skiExtEquiv_equivalence _).refl _)
  calc
    (closureSetDenotation (leftAppChain n)).1.card
        = (Finset.univ.image (permDenotation (leftAppChain n))).card := rfl
    _ = (Finset.univ : Finset (Equiv.Perm (Fin (leftAppChain n).fv.card))).card :=
        Finset.card_image_of_injective _ hinj
    _ = Fintype.card (Equiv.Perm (Fin (leftAppChain n).fv.card)) := Finset.card_univ
    _ = (leftAppChain n).fv.card.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
    _ = n.factorial := by rw [leftAppChain_fv_card n]

/-- Lester's concrete 3-variable example `x y z` (`main.tex:459-473`): its closure-set denotation
consists of exactly `3! = 6` pairwise extensionally non-equivalent `SKI` terms plus unbound count
`3`. -/
theorem xyz_closureSet_card_eq_six :
    (closureSetDenotation xyzTerm).1.card = 6 ∧
    (closureSetDenotation xyzTerm).2 = 3 ∧
    ∀ σ τ : Equiv.Perm (Fin xyzTerm.fv.card), σ ≠ τ →
      ¬ SKIExtEquiv xyzTerm.fv.card (permDenotation xyzTerm σ) (permDenotation xyzTerm τ) := by
  have h := leftAppChain_closureSet_card_eq_factorial 3
  exact ⟨by simpa [xyzTerm, Nat.factorial] using h.1, h.2, fun _ _ hne =>
    leftAppChain_closures_pairwise_non_equiv 3 hne⟩

/-! ### Section 3.2.2: Canonical representative and permutation combinators (`main.tex:476-535`) -/

/-- `SKI.Polynomial (n + 1)` representing the argument-permuting combinator
`λ f. λ a₀ ... λ a_{n-1}. f a_{σ⁻¹ 0} ... a_{σ⁻¹ (n-1)}` (`main.tex:498-503`). -/
def permPoly (n : ℕ) (σ : Equiv.Perm (Fin n)) : SKI.Polynomial (n + 1) :=
  (List.ofFn fun i : Fin n => SKI.Polynomial.var (σ⁻¹ i).succ).foldl
    SKI.Polynomial.app (SKI.Polynomial.var 0)

/-- Argument-permuting combinator `permCombinator n σ : SKI` (`main.tex:498-503`). -/
def permCombinator (n : ℕ) (σ : Equiv.Perm (Fin n)) : SKI :=
  (permPoly n σ).toSKI

private theorem eval_foldl_app {k : ℕ} (base : SKI.Polynomial k) (ps : List (SKI.Polynomial k))
    (l : List SKI) (hl : l.length = k) :
    (ps.foldl SKI.Polynomial.app base).eval l hl =
      (base.eval l hl).applyList (ps.map fun p => p.eval l hl) := by
  induction ps generalizing base with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons, List.map_cons, SKI.applyList]
    exact ih (SKI.Polynomial.app base p)

/-- Specification of `permCombinator n σ`: applying `permCombinator n σ ⬝ f` to `args` reduces
in `Cslib.SKI` to applying `f` to `args ∘ σ⁻¹`. -/
theorem permCombinator_spec (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : SKI) (args : Fin n → SKI) :
    Relation.ReflTransGen SKI.Red
      ((permCombinator n σ ⬝ f).applyList (List.ofFn args))
      (f.applyList (List.ofFn fun i : Fin n => args (σ⁻¹ i))) := by
  have hlen : (f :: List.ofFn args).length = n + 1 := by simp
  have hcorr := (permPoly n σ).toSKI_correct (f :: List.ofFn args) hlen
  have heval : (permPoly n σ).eval (f :: List.ofFn args) hlen =
      f.applyList (List.ofFn fun i : Fin n => args (σ⁻¹ i)) := by
    rw [permPoly, eval_foldl_app]
    congr 1
    rw [List.map_ofFn]
    refine List.ext_getElem (by simp) ?_
    intro i hi₁ hi₂
    simp only [List.getElem_ofFn, Function.comp_apply]
    change (f :: List.ofFn args)[(σ⁻¹ ⟨i, by simpa using hi₂⟩).succ.val]'(by
      simp) = args (σ⁻¹ ⟨i, by simpa using hi₂⟩)
    simp only [Fin.val_succ, List.getElem_cons_succ, List.getElem_ofFn, Fin.eta]
  rw [heval] at hcorr
  simpa [permCombinator, SKI.applyList] using hcorr

/-- Group-action identity law for `permCombinator`. -/
theorem permCombinator_one (n : ℕ) (f : SKI) :
    SKIExtEquiv n (permCombinator n 1 ⬝ f) f := by
  intro args
  exact Relation.Join.single (by simpa using permCombinator_spec n 1 f args)

/-- Group-action composition law for `permCombinator`. -/
theorem permCombinator_mul (n : ℕ) (σ τ : Equiv.Perm (Fin n)) (f : SKI) :
    SKIExtEquiv n
      (permCombinator n σ ⬝ (permCombinator n τ ⬝ f))
      (permCombinator n (τ * σ) ⬝ f) := by
  intro args
  have h1 := permCombinator_spec n σ (permCombinator n τ ⬝ f) args
  have h2 := permCombinator_spec n τ f (fun i => args (σ⁻¹ i))
  have h3 := permCombinator_spec n (τ * σ) f args
  have hcomp :
      (fun i : Fin n => args (σ⁻¹ (τ⁻¹ i))) = (fun i : Fin n => args ((τ * σ)⁻¹ i)) := by
    funext i
    simp [Equiv.Perm.mul_apply]
  rw [hcomp] at h2
  exact ⟨f.applyList (List.ofFn fun i => args ((τ * σ)⁻¹ i)),
    Relation.ReflTransGen.trans h1 h2, h3⟩

/-- Group-action inverse cancellation law for `permCombinator`. -/
theorem permCombinator_inv_cancel (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : SKI) :
    SKIExtEquiv n (permCombinator n σ⁻¹ ⬝ (permCombinator n σ ⬝ f)) f := by
  have h1 := permCombinator_mul n σ⁻¹ σ f
  have h2 : σ * σ⁻¹ = 1 := mul_inv_cancel σ
  rw [h2] at h1
  exact (skiExtEquiv_equivalence n).trans h1 (permCombinator_one n f)

/-- Equivalence relation identifying closures in the same `S_n` permutation orbit
(`main.tex:494-500`). -/
def ClosureOrbitEquiv (n : ℕ) (f g : SKI) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), SKIExtEquiv n (permCombinator n σ ⬝ f) g

/-- `ClosureOrbitEquiv n` is an equivalence relation (`main.tex:494-497`). -/
theorem closureOrbitEquiv_equivalence (n : ℕ) : Equivalence (ClosureOrbitEquiv n) where
  refl f := ⟨1, permCombinator_one n f⟩
  symm := by
    rintro f g ⟨σ, hσ⟩
    refine ⟨σ⁻¹, ?_⟩
    have h1 : SKIExtEquiv n (permCombinator n σ⁻¹ ⬝ (permCombinator n σ ⬝ f))
        (permCombinator n σ⁻¹ ⬝ g) := by
      intro args
      have ha := permCombinator_spec n σ⁻¹ (permCombinator n σ ⬝ f) args
      have hb := permCombinator_spec n σ⁻¹ g args
      exact SKI.join_mRed_equivalence.trans
        (Relation.Join.single ha)
        (SKI.join_mRed_equivalence.trans
          (hσ (fun i => args ((σ⁻¹)⁻¹ i)))
          (SKI.join_mRed_equivalence.symm (Relation.Join.single hb)))
    exact (skiExtEquiv_equivalence n).trans
      ((skiExtEquiv_equivalence n).symm h1)
      (permCombinator_inv_cancel n σ f)
  trans := by
    rintro f g h ⟨σ, hσ⟩ ⟨τ, hτ⟩
    refine ⟨σ * τ, ?_⟩
    have hstep : SKIExtEquiv n
        (permCombinator n τ ⬝ (permCombinator n σ ⬝ f))
        (permCombinator n τ ⬝ g) := by
      intro args
      have ha := permCombinator_spec n τ (permCombinator n σ ⬝ f) args
      have hb := permCombinator_spec n τ g args
      exact SKI.join_mRed_equivalence.trans
        (Relation.Join.single ha)
        (SKI.join_mRed_equivalence.trans
          (hσ (fun i => args (τ⁻¹ i)))
          (SKI.join_mRed_equivalence.symm (Relation.Join.single hb)))
    exact (skiExtEquiv_equivalence n).trans
      ((skiExtEquiv_equivalence n).symm (permCombinator_mul n τ σ f))
      ((skiExtEquiv_equivalence n).trans hstep hτ)

/-! ### Recovery of all `n!` closures from the canonical representative (`main.tex:494-504`) -/

/-- Bracket-abstraction `SKI` denotation of closing `e` under permutation `σ`. -/
def permCL {Var : Type*} [LinearOrder Var] (e : Term Var)
    (σ : Equiv.Perm (Fin e.fv.card)) : SKI :=
  (bracketTranslate (closeWithPerm e σ)).toSKI

/-- Canonical bracket-abstraction denotation (`σ = 1`). -/
def canonicalCL {Var : Type*} [LinearOrder Var] (e : Term Var) : SKI :=
  permCL e 1

private theorem bracketTranslate_foldr_abs_applyList {Var : Type*} [DecidableEq Var]
    (vars : List Var) (e : Term Var) (ρ : Var → SKI) (args : List SKI)
    (hlen : args.length = vars.length) :
    Relation.ReflTransGen SKI.Red
      (((bracketTranslate (closeWithList vars e)).eval ρ).applyList args)
      ((bracketTranslate e).eval
        (List.foldl (fun env p => Function.update env p.1 p.2) ρ (vars.zip args))) := by
  induction vars generalizing ρ args with
  | nil =>
    cases args with
    | nil => exact .refl
    | cons _ _ => simp at hlen
  | cons x rest ih =>
    cases args with
    | nil => simp at hlen
    | cons a arest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [closeWithList, List.foldr_cons, List.zip_cons_cons, List.foldl_cons,
        SKI.applyList]
      exact Relation.ReflTransGen.trans
        (applyList_mred_head arest (bracketTranslate_abs_correct x _ ρ a))
        (ih (Function.update ρ x a) arest hlen)

private theorem foldl_update_getElem {Var : Type*} [DecidableEq Var]
    (vars : List Var) (hnd : vars.Nodup) (args : List SKI) (hlen : args.length = vars.length)
    (ρ : Var → SKI) (k : ℕ) (hk : k < vars.length) :
    List.foldl (fun env p => Function.update env p.1 p.2) ρ (vars.zip args) (vars[k]'hk) =
      args[k]'(by omega) := by
  induction vars generalizing args ρ k with
  | nil => simp at hk
  | cons x rest ih =>
    cases args with
    | nil => simp at hlen
    | cons a arest =>
      rw [List.nodup_cons] at hnd
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, List.zip_cons_cons, List.foldl_cons]
        have hnotmem : x ∉ (rest.zip arest).map Prod.fst := by
          intro hm
          have hsub : ∀ p ∈ rest.zip arest, p.1 ∈ rest := fun p hp => (List.of_mem_zip hp).1
          rw [List.mem_map] at hm
          obtain ⟨p, hp, rfl⟩ := hm
          exact hnd.1 (hsub p hp)
        have hkeep : ∀ (ps : List (Var × SKI)) (env : Var → SKI),
            x ∉ ps.map Prod.fst →
            List.foldl (fun e p => Function.update e p.1 p.2) env ps x = env x := by
          intro ps env hx
          induction ps generalizing env with
          | nil => rfl
          | cons q qs ihqs =>
            simp only [List.map_cons, List.mem_cons, not_or] at hx
            rw [List.foldl_cons, ihqs _ hx.2, Function.update_of_ne hx.1]
        rw [hkeep _ _ hnotmem, Function.update_self]
      | succ k =>
        simp only [List.getElem_cons_succ, List.zip_cons_cons, List.foldl_cons]
        exact ih hnd.2 arest hlen (Function.update ρ x a) k (Nat.lt_of_succ_lt_succ hk)

private theorem closeWithPerm_fv_empty {Var : Type*} [LinearOrder Var] (e : Term Var)
    (σ : Equiv.Perm (Fin e.fv.card)) : (closeWithPerm e σ).fv = ∅ := by
  have hfold : ∀ (vars : List Var) (t : Term Var),
      (closeWithList vars t).fv = t.fv \ vars.toFinset := by
    intro vars t
    induction vars with
    | nil => simp [closeWithList]
    | cons x rest ih =>
      have hfv : (Term.abs x (closeWithList rest t)).fv = (closeWithList rest t).fv \ {x} := rfl
      change (Term.abs x (closeWithList rest t)).fv = t.fv \ (x :: rest).toFinset
      rw [hfv, ih, List.toFinset_cons]
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, not_or]
      tauto
  rw [closeWithPerm, hfold]
  ext x
  simp only [Finset.mem_sdiff, List.mem_toFinset, mem_permVars_iff, Finset.notMem_empty, iff_false]
  tauto

/-- Universal recovery theorem under bracket abstraction (`main.tex:494-503`):
for EVERY open named `λ`-term `e` (including arbitrary nested abstractions) and EVERY permutation
`σ`, applying `permCombinator e.fv.card σ` to the canonical representative `canonicalCL e` is
extensionally `SKI`-equivalent to `permCL e σ`. -/
theorem permCombinator_recovers_permCL {Var : Type*} [LinearOrder Var] (e : Term Var)
    (σ : Equiv.Perm (Fin e.fv.card)) :
    SKIExtEquiv e.fv.card (permCombinator e.fv.card σ ⬝ canonicalCL e) (permCL e σ) := by
  intro args
  let ρ₀ : Var → SKI := fun _ => I
  have hcl1 := bracketTranslate_closed_eval (closeWithPerm_fv_empty e 1) ρ₀
  have hclσ := bracketTranslate_closed_eval (closeWithPerm_fv_empty e σ) ρ₀
  have h1 := permCombinator_spec e.fv.card σ (canonicalCL e) args
  have h2 : Relation.ReflTransGen SKI.Red
      ((canonicalCL e).applyList (List.ofFn fun i => args (σ⁻¹ i)))
      ((bracketTranslate e).eval
        (List.foldl (fun env p => Function.update env p.1 p.2) ρ₀
          ((permVars e 1).zip (List.ofFn fun i => args (σ⁻¹ i))))) := by
    rw [canonicalCL, permCL, hcl1]
    exact bracketTranslate_foldr_abs_applyList (permVars e 1) e ρ₀ _ (by simp)
  have h3 : Relation.ReflTransGen SKI.Red
      ((permCL e σ).applyList (List.ofFn args))
      ((bracketTranslate e).eval
        (List.foldl (fun env p => Function.update env p.1 p.2) ρ₀
          ((permVars e σ).zip (List.ofFn args)))) := by
    rw [permCL, hclσ]
    exact bracketTranslate_foldr_abs_applyList (permVars e σ) e ρ₀ _ (by simp)
  have hcongr :
      (bracketTranslate e).eval
          (List.foldl (fun env p => Function.update env p.1 p.2) ρ₀
            ((permVars e 1).zip (List.ofFn fun i => args (σ⁻¹ i)))) =
        (bracketTranslate e).eval
          (List.foldl (fun env p => Function.update env p.1 p.2) ρ₀
            ((permVars e σ).zip (List.ofFn args))) := by
    apply CLTerm.eval_congr
    intro x hx
    rw [bracketTranslate_fv] at hx
    have hmem : x ∈ canonicalVars e := (Finset.mem_sort (r := (· ≤ ·))).mpr hx
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    have hk' : k < e.fv.card := by rwa [canonicalVars, Finset.length_sort] at hk
    have hx1 : (permVars e 1)[k]'(by simp [hk']) = x := by
      simpa [permVars] using hget
    have hxσ : (permVars e σ)[(σ⁻¹ ⟨k, hk'⟩).val]'(by simp) = x := by
      simpa [permVars] using hget
    rw [← hx1]
    rw [foldl_update_getElem (permVars e 1) (permVars_nodup e 1) _ (by simp) ρ₀ k (by simp [hk'])]
    rw [hx1, ← hxσ]
    rw [foldl_update_getElem (permVars e σ) (permVars_nodup e σ) _ (by simp) ρ₀
      (σ⁻¹ ⟨k, hk'⟩).val (by simp)]
    simp
  rw [hcongr] at h2
  exact ⟨_, Relation.ReflTransGen.trans h1 h2, h3⟩

/-- Predicate for applicative `λ`-terms (built from variables and applications, such as `x y z`
and `leftAppChain n`). -/
inductive IsApplicative {Var : Type*} : Term Var → Prop where
  | var (x : Var) : IsApplicative (.var x)
  | app {e₁ e₂ : Term Var} : IsApplicative e₁ → IsApplicative e₂ → IsApplicative (.app e₁ e₂)

/-- Direct evaluation of an applicative `Term Var` in `Cslib.SKI` under a variable valuation. -/
def evalAppTerm {Var : Type*} (ρ : Var → SKI) : Term Var → SKI
  | .var x => ρ x
  | .app e₁ e₂ => evalAppTerm ρ e₁ ⬝ evalAppTerm ρ e₂
  | .abs _ _ => I

private theorem kiselyov_namedToDB_eval_applicative {Var : Type*} [DecidableEq Var]
    {n : ℕ} {vars : List Var} (hnd : vars.Nodup) (hlen : vars.length = n)
    (args : Fin n → SKI) (ρ : Var → SKI)
    (hρ : ∀ (i : Fin n), ρ (vars[i.val]'(by omega)) = args i)
    {e : Term Var} (happ : IsApplicative e) (hcov : ∀ x ∈ e.fv, x ∈ vars) :
    Relation.ReflTransGen SKI.Red
      ((kiselyov (namedToDB vars.reverse e)).eval (List.ofFn args).reverse)
      (evalAppTerm ρ e) := by
  induction happ with
  | var x =>
    have hx : x ∈ vars := hcov x (Finset.mem_singleton_self x)
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hx
    have hk' : k < n := by omega
    have hv := kiselyov_namedToDB_var_eval hnd hlen ⟨k, hk'⟩ args
    have hρx : ρ x = args ⟨k, hk'⟩ := by rw [← hget]; exact hρ ⟨k, hk'⟩
    simpa [hget, hρx, evalAppTerm] using hv
  | @app e₁ e₂ _ _ ih₁ ih₂ =>
    rw [namedToDB_app]
    exact Relation.ReflTransGen.trans
      (kiselyov_app_eval (namedToDB vars.reverse e₁) (namedToDB vars.reverse e₂)
        (List.ofFn args).reverse)
      (SKI.parallel_mRed
        (ih₁ (fun x hx => hcov x (by simp [hx])))
        (ih₂ (fun x hx => hcov x (by simp [hx]))))

/-- Recovery of all `n!` Kiselyov closures from the canonical representative via `permCombinator`
(`main.tex:494-504`) for every applicative open term (including `x y z` and `leftAppChain n`). -/
theorem permCombinator_recovers_permDenotation_of_applicative {Var : Type*} [LinearOrder Var]
    {e : Term Var} (happ : IsApplicative e) (σ : Equiv.Perm (Fin e.fv.card)) :
    SKIExtEquiv e.fv.card
      (permCombinator e.fv.card σ ⬝ canonicalDenotation e)
      (permDenotation e σ) := by
  intro args
  let ρ : Var → SKI := fun x =>
    match lookupIndex x (canonicalVars e) with
    | some k => if hk : k < e.fv.card then args (σ⁻¹ ⟨k, hk⟩) else I
    | none => I
  have h1 := permCombinator_spec e.fv.card σ (canonicalDenotation e) args
  have h2 := denoteWithList_applyList_sound (vars := permVars e 1) (e := e)
    (fun x hx => (mem_permVars_iff e 1 x).mpr hx) (by simp)
    (args := List.ofFn fun i => args (σ⁻¹ i))
  have h2' := kiselyov_namedToDB_eval_applicative (permVars_nodup e 1)
    (permVars_length e 1) (fun i => args (σ⁻¹ i)) ρ (by
      intro i
      have hnd : (canonicalVars e).Nodup := Finset.sort_nodup e.fv (· ≤ ·)
      have hlen : (canonicalVars e).length = e.fv.card := Finset.length_sort (· ≤ ·)
      have hget : (permVars e 1)[i.val]'(by simp) = (canonicalVars e)[i.val]'(by omega) := by
        simp [permVars]
      rw [hget]
      have hlook := lookupIndex_getElem hnd (k := i.val) (by omega)
      simp [ρ, hlook, i.isLt])
    happ (fun x hx => (mem_permVars_iff e 1 x).mpr hx)
  have h3 := denoteWithList_applyList_sound (vars := permVars e σ) (e := e)
    (fun x hx => (mem_permVars_iff e σ x).mpr hx) (by simp)
    (args := List.ofFn args)
  have h3' := kiselyov_namedToDB_eval_applicative (permVars_nodup e σ)
    (permVars_length e σ) args ρ (by
      intro i
      have hnd : (canonicalVars e).Nodup := Finset.sort_nodup e.fv (· ≤ ·)
      have hlen : (canonicalVars e).length = e.fv.card := Finset.length_sort (· ≤ ·)
      have hget : (permVars e σ)[i.val]'(by simp) = (canonicalVars e)[(σ i).val]'(by omega) := by
        simp [permVars]
      rw [hget]
      have hlook := lookupIndex_getElem hnd (k := (σ i).val) (by omega)
      simp [ρ, hlook, (σ i).isLt])
    happ (fun x hx => (mem_permVars_iff e σ x).mpr hx)
  exact ⟨evalAppTerm ρ e, Relation.ReflTransGen.trans h1 (Relation.ReflTransGen.trans h2 h2'),
    Relation.ReflTransGen.trans h3 h3'⟩

/-- `xyzTerm` has `3` free variables. -/
theorem xyzTerm_fv_card : xyzTerm.fv.card = 3 :=
  leftAppChain_fv_card 3

/-- Lester's explicit 3-variable reversal example (`main.tex:500-503`):
`(λ f. λ z. λ y. λ x. f x y z) ⟦λ x. λ y. λ z. x y z⟧ ≈ ⟦λ z. λ y. λ x. x y z⟧`. -/
theorem rev3_recovers_reversed_xyz :
    let σ : Equiv.Perm (Fin xyzTerm.fv.card) :=
      (Equiv.permCongr (finCongr xyzTerm_fv_card)).symm (Equiv.swap 0 2)
    closeWithPerm xyzTerm 1 = .abs 0 (.abs 1 (.abs 2 xyzTerm)) ∧
    closeWithPerm xyzTerm σ = .abs 2 (.abs 1 (.abs 0 xyzTerm)) ∧
    SKIExtEquiv xyzTerm.fv.card
      (permCombinator xyzTerm.fv.card σ ⬝ canonicalDenotation xyzTerm)
      (permDenotation xyzTerm σ) := by
  intro σ
  have h1 : closeWithPerm xyzTerm 1 = .abs 0 (.abs 1 (.abs 2 xyzTerm)) := by
    change closeWithList (permVars (leftAppChain 3) 1) xyzTerm = _
    rw [permVars_leftAppChain_succ 2 1]
    decide
  have h2 : closeWithPerm xyzTerm σ = .abs 2 (.abs 1 (.abs 0 xyzTerm)) := by
    let σ' : Equiv.Perm (Fin (leftAppChain 3).fv.card) :=
      (Equiv.permCongr (finCongr (leftAppChain_fv_card 3))).symm (Equiv.swap 0 2)
    change closeWithList (permVars (leftAppChain 3) σ') xyzTerm = _
    rw [permVars_leftAppChain_succ 2 σ']
    have hcong : Equiv.permCongr (finCongr (leftAppChain_fv_card 3)) σ' = Equiv.swap 0 2 :=
      Equiv.apply_symm_apply (Equiv.permCongr (finCongr (leftAppChain_fv_card 3))) _
    rw [hcong]
    decide
  have happ : IsApplicative xyzTerm := .app (.app (.var 0) (.var 1)) (.var 2)
  exact ⟨h1, h2, permCombinator_recovers_permDenotation_of_applicative happ σ⟩

/-- Impossibility of a single static binding order (`main.tex:505-511`):
for the 2-variable open term `x y` (`leftAppChain 2`), no single `Cslib.SKI` combinator `c` can
simultaneously match both splicing contexts `λ x. λ y. [·]` and `λ y. λ x. [·]`. -/
theorem no_single_static_order :
    let xyTerm := leftAppChain 2
    let swap2 : Equiv.Perm (Fin xyTerm.fv.card) :=
      (Equiv.permCongr (finCongr (leftAppChain_fv_card 2))).symm (Equiv.swap 0 1)
    ¬ ∃ c : SKI,
        SKIExtEquiv xyTerm.fv.card c (permDenotation xyTerm 1) ∧
        SKIExtEquiv xyTerm.fv.card c (permDenotation xyTerm swap2) := by
  intro xyTerm swap2 ⟨c, hc1, hc2⟩
  have hne : (1 : Equiv.Perm (Fin xyTerm.fv.card)) ≠ swap2 := by
    intro h
    let e := Equiv.permCongr (finCongr (leftAppChain_fv_card 2))
    have h1 : e 1 = 1 := by ext i; simp [e]
    have h2 : e swap2 = Equiv.swap 0 1 := Equiv.apply_symm_apply e (Equiv.swap 0 1)
    have hswap : (1 : Equiv.Perm (Fin 2)) = Equiv.swap 0 1 := by
      rw [← h1, ← h2]
      exact congrArg e h
    have h0 := congrArg (fun g => g 0) hswap
    simp at h0
  exact leftAppChain_closures_pairwise_non_equiv 2 hne
    ((skiExtEquiv_equivalence _).trans ((skiExtEquiv_equivalence _).symm hc1) hc2)

/-- Unconditional intended-domain joint non-vacuity witness for the `λ_S` examples on concrete
distinct variables `ℕ`: variable capture, failure of `α`-equivalence, and dynamic binding-order
dependence across all four `(q₁, q₂) : Bool × Bool` cases hold simultaneously. -/
theorem lambdaS_examples_nonvacuity_witness :
    (¬ Term.AlphaEquiv
      (.abs (0 : ℕ) (.abs 1 (.app (.var 1) (.var 0))))
      (.abs (0 : ℕ) (.abs 2 (.app (.var 1) (.var 0))))) ∧
    (∀ q₁ q₂ : Bool,
      Relation.ReflTransGen (LambdaSRed 0)
        (dynamicBindingExample (0 : ℕ) 1 2 3 4 q₁ q₂)
        (.box (LambdaS.ofNamedTerm (dynamicResultBody 3 4 q₁ q₂))) ∧
      namedToDB [] (dynamicResultBody (3 : ℕ) 4 q₁ q₂) =
        .abs (.abs (.app (.var (if q₂ then 1 else 0))
          (.var (if q₁ == q₂ then 1 else 0))))) := by
  refine ⟨(alpha_equiv_fails_in_lambdaS (x := (0 : ℕ)) (y := 1) (z := 2) (a := 3)
      (by decide) (by decide)).2.2.2.2, fun q₁ q₂ => ?_⟩
  exact ⟨dynamicBindingExample_reduces (by decide) (by decide) (by decide) q₁ q₂,
    dynamicBindingExample_captured_index (by decide) q₁ q₂⟩

end Papers.arxiv_1910_03217
