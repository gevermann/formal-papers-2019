module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, "The Scott model of PCF in
   univalent type theory", arXiv:1904.09810 (v4), https://arxiv.org/abs/1904.09810. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1904_09810.IndexedWType
public import Papers.arxiv_1904_09810.PCFSyntax
public import Papers.arxiv_1904_09810.RelationClosure

/-!
# Decidable Equality of PCF Terms and $k$-Step Reduction Decidability

This module constructs constructive decidable equality for full combinatory PCF terms (`Term`)
purely via Jasper Hugunin's theorem on indexed W-types (`IndexedWType.decidableEqOfDecidableEq`,
`IndexedWType.decidableEqOfRetract`, and `IndexedWType.decidableEqSimpleTypeViaW`), and then
combines term decidable equality with determinism and constructive step-decidability of
`SmallStep` to prove that $k$-step PCF reduction `StepClos SmallStep k s t` is constructively
decidable.

Every definition, decision procedure, and proof in this file is completely constructive and avoids
`Classical.choice`.

## Main declarations

* `Papers.arxiv_1904_09810.TermCode`, `Papers.arxiv_1904_09810.decidableEqTermCode`,
  `Papers.arxiv_1904_09810.termArity`, `Papers.arxiv_1904_09810.termTarget`,
  `Papers.arxiv_1904_09810.termSource`, `Papers.arxiv_1904_09810.piCompactTermArity`: indexed
  W-type signature encoding all eight constructors of `Term` with `Π`-compact arities and
  decidable constructor equality built from `IndexedWType.decidableEqSimpleTypeViaW`.
* `Papers.arxiv_1904_09810.termToW`, `Papers.arxiv_1904_09810.termOfW`,
  `Papers.arxiv_1904_09810.termEquivIndexedW`, `Papers.arxiv_1904_09810.decidableEqTerm`,
  `Papers.arxiv_1904_09810.instDecidableEqTerm`: equivalence between `Term σ` and its indexed
  W-type encoding and constructive decidable equality of full PCF terms.
* `Papers.arxiv_1904_09810.multiStep_iff_reflTransClos`,
  `Papers.arxiv_1904_09810.multiStep_iff_exists_stepClos`,
  `Papers.arxiv_1904_09810.isSingleValued_smallStep`,
  `Papers.arxiv_1904_09810.stepClos_singleValued`,
  `Papers.arxiv_1904_09810.decidableStepClosPCF`,
  `Papers.arxiv_1904_09810.instDecidableStepClosPCF`,
  `Papers.arxiv_1904_09810.decidableStepClosNumeral`: bridge between `MultiStep` and
  `StepClos SmallStep`, determinism of $k$-step reduction, and constructive decidability of
  $k$-step PCF reduction (including reduction to numerals).
* Concrete equality and reduction benchmarks (`decide_eq_term_zero_self`,
  `decide_eq_term_zero_ne_one`, `stepClos_pred_succ_zero`, `decide_stepClos_pred_succ_zero`,
  `not_stepClos_pred_succ_zero_two`, `decide_stepClos_pred_succ_zero_two`,
  `stepClos_ifz_pred_one`, `decide_stepClos_ifz_pred_one`,
  `not_stepClos_ifz_pred_one_wrong_target`, `decide_stepClos_ifz_pred_one_wrong_target`,
  `not_stepClos_diverge_numeral`, `decide_stepClos_diverge_numeral`).

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:1904.09810v4`):

* Section 8 (`arxiv.tex:1641-1690`, prerequisites to Theorem 53):
  `multiStep_iff_reflTransClos`, `multiStep_iff_exists_stepClos`, `isSingleValued_smallStep`,
  `decidableStepClosPCF`, `instDecidableStepClosPCF`, `decidableStepClosNumeral`.
* Section 8.2.3, Theorem 71 (`arxiv.tex:2038-2062`, extending Example 63 to all eight
  constructors of Definition 31): `TermCode`, `decidableEqTermCode`, `termArity`, `termTarget`,
  `termSource`, `piCompactTermArity`, `termToW`, `termOfW`, `termEquivIndexedW`,
  `decidableEqTerm`, `instDecidableEqTerm`.
-/

@[expose] public section

namespace Papers.arxiv_1904_09810

/-! ### Full PCF terms as an indexed W-type and decidable equality -/

section FullTermsViaW

/-- Constructor codes for all eight constructors of combinatory PCF terms (`Term`). -/
inductive TermCode : Type
  /-- Code for `Term.zero : Term .base`. -/
  | zero : TermCode
  /-- Code for `Term.succ : Term (.arrow .base .base)`. -/
  | succ : TermCode
  /-- Code for `Term.pred : Term (.arrow .base .base)`. -/
  | pred : TermCode
  /-- Code for `Term.ifz`. -/
  | ifz : TermCode
  /-- Code for `Term.k σ τ`. -/
  | k (σ τ : SimpleType) : TermCode
  /-- Code for `Term.s σ τ ρ`. -/
  | s (σ τ ρ : SimpleType) : TermCode
  /-- Code for `Term.fix σ`. -/
  | fix (σ : SimpleType) : TermCode
  /-- Code for typed application `Term.app (σ := σ) (τ := τ)`. -/
  | app (σ τ : SimpleType) : TermCode

/-- Constructive decidable equality on `TermCode`, built explicitly from
`IndexedWType.decidableEqSimpleTypeViaW` so that the entire decidability proof flows through
Hugunin's theorem. -/
def decidableEqTermCode : DecidableEq TermCode
  | .zero, .zero => .isTrue rfl
  | .succ, .succ => .isTrue rfl
  | .pred, .pred => .isTrue rfl
  | .ifz, .ifz => .isTrue rfl
  | .k σ₁ τ₁, .k σ₂ τ₂ =>
    match IndexedWType.decidableEqSimpleTypeViaW σ₁ σ₂,
        IndexedWType.decidableEqSimpleTypeViaW τ₁ τ₂ with
    | .isTrue hσ, .isTrue hτ => .isTrue (congrArg₂ TermCode.k hσ hτ)
    | .isFalse hσ, _ => .isFalse fun h ↦ hσ (TermCode.k.inj h).1
    | _, .isFalse hτ => .isFalse fun h ↦ hτ (TermCode.k.inj h).2
  | .s σ₁ τ₁ ρ₁, .s σ₂ τ₂ ρ₂ =>
    match IndexedWType.decidableEqSimpleTypeViaW σ₁ σ₂,
        IndexedWType.decidableEqSimpleTypeViaW τ₁ τ₂,
        IndexedWType.decidableEqSimpleTypeViaW ρ₁ ρ₂ with
    | .isTrue hσ, .isTrue hτ, .isTrue hρ =>
      .isTrue (by cases hσ; cases hτ; cases hρ; rfl)
    | .isFalse hσ, _, _ => .isFalse fun h ↦ hσ (TermCode.s.inj h).1
    | _, .isFalse hτ, _ => .isFalse fun h ↦ hτ (TermCode.s.inj h).2.1
    | _, _, .isFalse hρ => .isFalse fun h ↦ hρ (TermCode.s.inj h).2.2
  | .fix σ₁, .fix σ₂ =>
    match IndexedWType.decidableEqSimpleTypeViaW σ₁ σ₂ with
    | .isTrue hσ => .isTrue (congrArg TermCode.fix hσ)
    | .isFalse hσ => .isFalse fun h ↦ hσ (TermCode.fix.inj h)
  | .app σ₁ τ₁, .app σ₂ τ₂ =>
    match IndexedWType.decidableEqSimpleTypeViaW σ₁ σ₂,
        IndexedWType.decidableEqSimpleTypeViaW τ₁ τ₂ with
    | .isTrue hσ, .isTrue hτ => .isTrue (congrArg₂ TermCode.app hσ hτ)
    | .isFalse hσ, _ => .isFalse fun h ↦ hσ (TermCode.app.inj h).1
    | _, .isFalse hτ => .isFalse fun h ↦ hτ (TermCode.app.inj h).2
  | .zero, .succ | .zero, .pred | .zero, .ifz | .zero, .k _ _ | .zero, .s _ _ _
  | .zero, .fix _ | .zero, .app _ _
  | .succ, .zero | .succ, .pred | .succ, .ifz | .succ, .k _ _ | .succ, .s _ _ _
  | .succ, .fix _ | .succ, .app _ _
  | .pred, .zero | .pred, .succ | .pred, .ifz | .pred, .k _ _ | .pred, .s _ _ _
  | .pred, .fix _ | .pred, .app _ _
  | .ifz, .zero | .ifz, .succ | .ifz, .pred | .ifz, .k _ _ | .ifz, .s _ _ _
  | .ifz, .fix _ | .ifz, .app _ _
  | .k _ _, .zero | .k _ _, .succ | .k _ _, .pred | .k _ _, .ifz | .k _ _, .s _ _ _
  | .k _ _, .fix _ | .k _ _, .app _ _
  | .s _ _ _, .zero | .s _ _ _, .succ | .s _ _ _, .pred | .s _ _ _, .ifz | .s _ _ _, .k _ _
  | .s _ _ _, .fix _ | .s _ _ _, .app _ _
  | .fix _, .zero | .fix _, .succ | .fix _, .pred | .fix _, .ifz | .fix _, .k _ _
  | .fix _, .s _ _ _ | .fix _, .app _ _
  | .app _ _, .zero | .app _ _, .succ | .app _ _, .pred | .app _ _, .ifz | .app _ _, .k _ _
  | .app _ _, .s _ _ _ | .app _ _, .fix _ =>
    .isFalse fun h ↦ by cases h

/-- Arity family for the indexed W-type encoding of `Term`: empty for the seven constant
combinators and `Unit ⊕ Unit` for binary application `TermCode.app`. -/
def termArity : TermCode → Type
  | .zero => Empty
  | .succ => Empty
  | .pred => Empty
  | .ifz => Empty
  | .k _ _ => Empty
  | .s _ _ _ => Empty
  | .fix _ => Empty
  | .app _ _ => Unit ⊕ Unit

/-- Target-sort map assigning to each `TermCode` the `SimpleType` of the term it constructs. -/
def termTarget : TermCode → SimpleType
  | .zero => .base
  | .succ => .arrow .base .base
  | .pred => .arrow .base .base
  | .ifz => .arrow .base (.arrow .base (.arrow .base .base))
  | .k σ τ => .arrow σ (.arrow τ σ)
  | .s σ τ ρ => .arrow (.arrow σ (.arrow τ ρ)) (.arrow (.arrow σ τ) (.arrow σ ρ))
  | .fix σ => .arrow (.arrow σ σ) σ
  | .app _ τ => τ

/-- Source-sort map assigning to each argument position of a `TermCode` the `SimpleType` of the
expected subterm. -/
def termSource : (Σ a : TermCode, termArity a) → SimpleType
  | ⟨.zero, e⟩ => Empty.elim e
  | ⟨.succ, e⟩ => Empty.elim e
  | ⟨.pred, e⟩ => Empty.elim e
  | ⟨.ifz, e⟩ => Empty.elim e
  | ⟨.k _ _, e⟩ => Empty.elim e
  | ⟨.s _ _ _, e⟩ => Empty.elim e
  | ⟨.fix _, e⟩ => Empty.elim e
  | ⟨.app σ τ, .inl ()⟩ => .arrow σ τ
  | ⟨.app σ _, .inr ()⟩ => σ

/-- Every arity type `termArity a` is `IndexedWType.PiCompact`. -/
def piCompactTermArity (a : TermCode) : IndexedWType.PiCompact.{0, 0} (termArity a) :=
  match a with
  | .zero => IndexedWType.piCompactEmpty
  | .succ => IndexedWType.piCompactEmpty
  | .pred => IndexedWType.piCompactEmpty
  | .ifz => IndexedWType.piCompactEmpty
  | .k _ _ => IndexedWType.piCompactEmpty
  | .s _ _ _ => IndexedWType.piCompactEmpty
  | .fix _ => IndexedWType.piCompactEmpty
  | .app _ _ => IndexedWType.piCompactSum IndexedWType.piCompactUnit IndexedWType.piCompactUnit

/-- Encode a combinatory PCF term `t : Term σ` as an indexed W-tree in
`IndexedWType termSource termTarget σ`. -/
def termToW {σ : SimpleType} : Term σ → IndexedWType termSource termTarget σ
  | .zero =>
    IndexedWType.sup (s := termSource) (t := termTarget) .zero fun e ↦ Empty.elim e
  | .succ =>
    IndexedWType.sup (s := termSource) (t := termTarget) .succ fun e ↦ Empty.elim e
  | .pred =>
    IndexedWType.sup (s := termSource) (t := termTarget) .pred fun e ↦ Empty.elim e
  | .ifz =>
    IndexedWType.sup (s := termSource) (t := termTarget) .ifz fun e ↦ Empty.elim e
  | .k σ' τ' =>
    IndexedWType.sup (s := termSource) (t := termTarget) (.k σ' τ') fun e ↦ Empty.elim e
  | .s σ' τ' ρ' =>
    IndexedWType.sup (s := termSource) (t := termTarget) (.s σ' τ' ρ') fun e ↦ Empty.elim e
  | .fix σ' =>
    IndexedWType.sup (s := termSource) (t := termTarget) (.fix σ') fun e ↦ Empty.elim e
  | .app (σ := σ') (τ := τ') f x =>
    IndexedWType.sup (s := termSource) (t := termTarget) (.app σ' τ') fun b ↦
      Sum.casesOn b (fun _ ↦ termToW f) (fun _ ↦ termToW x)

/-- Decode an indexed W-tree in `IndexedWType termSource termTarget σ` back to a PCF term of
type `Term σ`. -/
def termOfW {σ : SimpleType} : IndexedWType termSource termTarget σ → Term σ
  | .sup .zero _ => .zero
  | .sup .succ _ => .succ
  | .sup .pred _ => .pred
  | .sup .ifz _ => .ifz
  | .sup (.k σ' τ') _ => .k σ' τ'
  | .sup (.s σ' τ' ρ') _ => .s σ' τ' ρ'
  | .sup (.fix σ') _ => .fix σ'
  | .sup (.app _ _) g => .app (termOfW (g (Sum.inl ()))) (termOfW (g (Sum.inr ())))

@[simp]
theorem termOfW_termToW {σ : SimpleType} (t : Term σ) : termOfW (termToW t) = t := by
  induction t with
  | zero => rfl
  | succ => rfl
  | pred => rfl
  | ifz => rfl
  | k _ _ => rfl
  | s _ _ _ => rfl
  | fix _ => rfl
  | app f x ihf ihx => exact congrArg₂ Term.app ihf ihx

@[simp]
theorem termToW_termOfW {σ : SimpleType} (w : IndexedWType termSource termTarget σ) :
    termToW (termOfW w) = w := by
  induction w with
  | sup a g ih =>
    cases a with
    | zero =>
      exact congrArg (IndexedWType.sup (s := termSource) (t := termTarget) .zero)
        (funext fun e ↦ Empty.elim e)
    | succ =>
      exact congrArg (IndexedWType.sup (s := termSource) (t := termTarget) .succ)
        (funext fun e ↦ Empty.elim e)
    | pred =>
      exact congrArg (IndexedWType.sup (s := termSource) (t := termTarget) .pred)
        (funext fun e ↦ Empty.elim e)
    | ifz =>
      exact congrArg (IndexedWType.sup (s := termSource) (t := termTarget) .ifz)
        (funext fun e ↦ Empty.elim e)
    | k σ' τ' =>
      exact congrArg (IndexedWType.sup (s := termSource) (t := termTarget) (.k σ' τ'))
        (funext fun e ↦ Empty.elim e)
    | s σ' τ' ρ' =>
      exact congrArg (IndexedWType.sup (s := termSource) (t := termTarget) (.s σ' τ' ρ'))
        (funext fun e ↦ Empty.elim e)
    | fix σ' =>
      exact congrArg (IndexedWType.sup (s := termSource) (t := termTarget) (.fix σ'))
        (funext fun e ↦ Empty.elim e)
    | app σ' τ' =>
      refine congrArg (IndexedWType.sup (s := termSource) (t := termTarget) (.app σ' τ'))
        (funext fun b ↦ ?_)
      rcases b with ⟨⟩ | ⟨⟩
      · exact ih (Sum.inl ())
      · exact ih (Sum.inr ())

/-- Type equivalence between `Term σ` and its indexed W-type encoding
`IndexedWType termSource termTarget σ`. -/
def termEquivIndexedW (σ : SimpleType) :
    Term σ ≃ IndexedWType termSource termTarget σ where
  toFun := termToW
  invFun := termOfW
  left_inv := termOfW_termToW
  right_inv := termToW_termOfW

@[simp]
theorem termEquivIndexedW_apply (σ : SimpleType) (t : Term σ) :
    termEquivIndexedW σ t = termToW t :=
  rfl

@[simp]
theorem termEquivIndexedW_symm_apply (σ : SimpleType)
    (w : IndexedWType termSource termTarget σ) :
    (termEquivIndexedW σ).symm w = termOfW w :=
  rfl

/-- Constructive decidable equality for full combinatory PCF terms `Term σ` of every type `σ`,
proved via equivalence with `IndexedWType termSource termTarget σ` and Hugunin's theorem on
indexed W-types. -/
def decidableEqTerm (σ : SimpleType) : DecidableEq (Term σ) :=
  @IndexedWType.decidableEqOfRetract
    (Term σ)
    (IndexedWType termSource termTarget σ)
    (IndexedWType.Retract.ofEquiv (termEquivIndexedW σ))
    (@IndexedWType.decidableEqOfDecidableEq
      TermCode SimpleType termArity termSource termTarget
      decidableEqTermCode piCompactTermArity σ)

/-- Canonical constructive `DecidableEq` instance for combinatory PCF terms `Term σ`. -/
instance instDecidableEqTerm (σ : SimpleType) : DecidableEq (Term σ) :=
  decidableEqTerm σ

end FullTermsViaW

/-! ### Bridge to `StepClos` and decidability of $k$-step PCF reduction -/

section StepClosDecidability

/-- Multi-step PCF reduction `MultiStep` coincides with `ReflTransClos` of `SmallStep`. -/
theorem multiStep_iff_reflTransClos {σ : SimpleType} {s t : Term σ} :
    MultiStep s t ↔ ReflTransClos SmallStep s t :=
  multiStep_iff.trans reflTransClos_iff_reflTransGen.symm

/-- Multi-step PCF reduction `MultiStep s t` holds if and only if `t` is reachable from `s` in `k`
small steps for some natural number `k`. -/
theorem multiStep_iff_exists_stepClos {σ : SimpleType} {s t : Term σ} :
    MultiStep s t ↔ ∃ k : ℕ, StepClos SmallStep k s t :=
  multiStep_iff_reflTransClos.trans reflTransClos_iff_exists_stepClos

/-- At every PCF type `σ`, the small-step operational semantics `SmallStep` is single-valued in the
sense of `IsSingleValued`. -/
theorem isSingleValued_smallStep (σ : SimpleType) :
    IsSingleValued (SmallStep (σ := σ)) :=
  fun x y z hxy hxz ↦ smallStep_singleValued x y z hxy hxz

/-- Determinism of $k$-step PCF reduction: for fixed step count `k`, a term `x : Term σ` can
reduce in `k` small steps to at most one term. -/
theorem stepClos_singleValued {σ : SimpleType} {k : ℕ} {x y z : Term σ}
    (hxy : StepClos SmallStep k x y)
    (hxz : StepClos SmallStep k x z) : y = z := by
  induction k generalizing x with
  | zero =>
    exact (stepClos_zero_iff.mp hxy).symm.trans (stepClos_zero_iff.mp hxz)
  | succ k ih =>
    obtain ⟨w₁, hxw₁, hw₁y⟩ := stepClos_succ_iff.mp hxy
    obtain ⟨w₂, hxw₂, hw₂z⟩ := stepClos_succ_iff.mp hxz
    have hw : w₁ = w₂ := smallStep_singleValued x w₁ w₂ hxw₁ hxw₂
    exact ih hw₁y (hw ▸ hw₂z)

/-- Constructive decidability of $k$-step PCF reduction `StepClos SmallStep k s t` for all
`k : ℕ` and `s t : Term σ`. -/
def decidableStepClosPCF {σ : SimpleType} (k : ℕ) (s t : Term σ) :
    Decidable (StepClos SmallStep k s t) :=
  @decidableStepClos (Term σ) (decidableEqTerm σ) SmallStep
    (isSingleValued_smallStep σ) decidableNextStep k s t

/-- Canonical constructive `Decidable` instance for $k$-step PCF reduction. -/
instance instDecidableStepClosPCF {σ : SimpleType} (k : ℕ) (s t : Term σ) :
    Decidable (StepClos SmallStep k s t) :=
  decidableStepClosPCF k s t

/-- Constructive decidability of $k$-step reduction of a ground-type PCF term `t : Term .base`
to the numeral `numeral n`. -/
def decidableStepClosNumeral (k : ℕ) (t : Term .base) (n : ℕ) :
    Decidable (StepClos SmallStep k t (numeral n)) :=
  decidableStepClosPCF k t (numeral n)

end StepClosDecidability

/-! ### Concrete equality and operational reduction benchmarks -/

section Benchmarks

/-- Computational benchmark (positive): `decidableEqTerm` constructively decides `zero = zero` as
`true` by kernel reduction. -/
theorem decide_eq_term_zero_self :
    @decide (Term.zero = Term.zero) (decidableEqTerm .base .zero .zero) = true :=
  rfl

/-- Computational benchmark (negative): `decidableEqTerm` constructively decides
`zero = succ zero` as `false` by kernel reduction. -/
theorem decide_eq_term_zero_ne_one :
    @decide (Term.zero = Term.app .succ .zero)
      (decidableEqTerm .base .zero (.app .succ .zero)) = false :=
  rfl

/-- Computational benchmark (higher-order): `decidableEqTerm` distinguishes `k` applications at
distinct argument types by kernel reduction. -/
theorem decide_eq_term_k_zero_ne_k_one :
    @decide
      (Term.app (.k .base .base) .zero = Term.app (.k .base .base) (numeral 1))
      (decidableEqTerm (.arrow .base .base) _ _) = false :=
  rfl

/-- Concrete 1-step reduction $\mathsf{pred}\,(\mathsf{succ}\,\mathsf{zero}) \leadsto^1
\mathsf{zero}$. -/
theorem stepClos_pred_succ_zero :
    StepClos SmallStep 1 (.app .pred (.app .succ .zero)) .zero :=
  stepClos_single (smallStep_predSucc 0)

/-- Positive benchmark: `decidableStepClosPCF` evaluates to `true` on the 1-step reduction
$\mathsf{pred}\,(\mathsf{succ}\,\mathsf{zero}) \leadsto^1 \mathsf{zero}$. -/
theorem decide_stepClos_pred_succ_zero :
    @decide (StepClos SmallStep 1 (.app .pred (.app .succ .zero)) .zero)
      (decidableStepClosPCF 1 (.app .pred (.app .succ .zero)) .zero) = true :=
  @decide_eq_true _ (decidableStepClosPCF 1 (.app .pred (.app .succ .zero)) .zero)
    stepClos_pred_succ_zero

/-- Concrete negative reduction: $\mathsf{pred}\,(\mathsf{succ}\,\mathsf{zero})$ does not reduce
to $\mathsf{zero}$ in 2 steps, since $\mathsf{zero}$ admits no further small step. -/
theorem not_stepClos_pred_succ_zero_two :
    ¬ StepClos SmallStep 2 (.app .pred (.app .succ .zero)) .zero := by
  intro h
  obtain ⟨y, hy, hy0⟩ := stepClos_succ_iff.mp h
  have hy_eq : y = .zero := smallStep_singleValued _ _ _ hy (smallStep_predSucc 0)
  exact not_smallStep_zero .zero (stepClos_one_iff.mp (hy_eq ▸ hy0))

/-- Negative benchmark: `decidableStepClosPCF` evaluates to `false` on
$\mathsf{pred}\,(\mathsf{succ}\,\mathsf{zero}) \leadsto^2 \mathsf{zero}$. -/
theorem decide_stepClos_pred_succ_zero_two :
    @decide (StepClos SmallStep 2 (.app .pred (.app .succ .zero)) .zero)
      (decidableStepClosPCF 2 (.app .pred (.app .succ .zero)) .zero) = false :=
  @decide_eq_false _ (decidableStepClosPCF 2 (.app .pred (.app .succ .zero)) .zero)
    not_stepClos_pred_succ_zero_two

/-- Concrete 2-step reduction
$\mathsf{ifz}\,\underline{2}\,\underline{5}\,(\mathsf{pred}\,\underline{1}) \leadsto^2
\underline{2}$. -/
theorem stepClos_ifz_pred_one :
    StepClos SmallStep 2
      (.app (.app (.app .ifz (numeral 2)) (numeral 5)) (.app .pred (numeral 1)))
      (numeral 2) :=
  stepClos_succ_iff.mpr
    ⟨.app (.app (.app .ifz (numeral 2)) (numeral 5)) .zero,
      smallStep_ifzStep (numeral 2) (numeral 5) (smallStep_predSucc 0),
      stepClos_single (smallStep_ifzZero (numeral 2) (numeral 5))⟩

/-- Positive benchmark: `decidableStepClosPCF` evaluates to `true` on the 2-step reduction
$\mathsf{ifz}\,\underline{2}\,\underline{5}\,(\mathsf{pred}\,\underline{1}) \leadsto^2
\underline{2}$. -/
theorem decide_stepClos_ifz_pred_one :
    @decide
      (StepClos SmallStep 2
        (.app (.app (.app .ifz (numeral 2)) (numeral 5)) (.app .pred (numeral 1)))
        (numeral 2))
      (decidableStepClosPCF 2
        (.app (.app (.app .ifz (numeral 2)) (numeral 5)) (.app .pred (numeral 1)))
        (numeral 2)) = true :=
  @decide_eq_true _
    (decidableStepClosPCF 2
      (.app (.app (.app .ifz (numeral 2)) (numeral 5)) (.app .pred (numeral 1)))
      (numeral 2))
    stepClos_ifz_pred_one

/-- Concrete negative reduction:
$\mathsf{ifz}\,\underline{2}\,\underline{5}\,(\mathsf{pred}\,\underline{1})$ does not reduce to
$\underline{5}$ in 2 steps. -/
theorem not_stepClos_ifz_pred_one_wrong_target :
    ¬ StepClos SmallStep 2
      (.app (.app (.app .ifz (numeral 2)) (numeral 5)) (.app .pred (numeral 1)))
      (numeral 5) := by
  intro h
  have h25 : (2 : ℕ) = 5 := numeral_injective (stepClos_singleValued stepClos_ifz_pred_one h)
  cases h25

/-- Negative benchmark: `decidableStepClosPCF` evaluates to `false` on
$\mathsf{ifz}\,\underline{2}\,\underline{5}\,(\mathsf{pred}\,\underline{1}) \leadsto^2
\underline{5}$. -/
theorem decide_stepClos_ifz_pred_one_wrong_target :
    @decide
      (StepClos SmallStep 2
        (.app (.app (.app .ifz (numeral 2)) (numeral 5)) (.app .pred (numeral 1)))
        (numeral 5))
      (decidableStepClosPCF 2
        (.app (.app (.app .ifz (numeral 2)) (numeral 5)) (.app .pred (numeral 1)))
        (numeral 5)) = false :=
  @decide_eq_false _
    (decidableStepClosPCF 2
      (.app (.app (.app .ifz (numeral 2)) (numeral 5)) (.app .pred (numeral 1)))
      (numeral 5))
    not_stepClos_ifz_pred_one_wrong_target

/-- For every step count `k : ℕ` and numeral index `n : ℕ`, the diverging term `diverge` does not
reduce to `numeral n` in `k` small steps. -/
theorem not_stepClos_diverge_numeral (k n : ℕ) :
    ¬ StepClos SmallStep k diverge (numeral n) :=
  fun h ↦ not_multiStep_diverge_numeral n (multiStep_iff_exists_stepClos.mpr ⟨k, h⟩)

/-- For every step count `k : ℕ` and numeral index `n : ℕ`, `decidableStepClosNumeral` evaluates
to `false` on `diverge` reducing to `numeral n` in `k` steps. -/
theorem decide_stepClos_diverge_numeral (k n : ℕ) :
    @decide (StepClos SmallStep k diverge (numeral n))
      (decidableStepClosNumeral k diverge n) = false :=
  @decide_eq_false _ (decidableStepClosNumeral k diverge n) (not_stepClos_diverge_numeral k n)

end Benchmarks

end Papers.arxiv_1904_09810
