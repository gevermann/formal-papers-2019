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

public import PaperLib.Computability.TypeTheory.SimpleType

/-!
# Syntax and Operational Semantics of Combinatory PCF

This module formalizes the combinatory presentation of PCF and its small-step and multi-step
operational semantics. PCF types are represented directly by `SimpleType` (with ground type
`SimpleType.base` for $\iota$ and arrow type `SimpleType.arrow` for $\sigma \Rightarrow \tau$).
Over these types we define intrinsically typed combinatory PCF terms (`Term`), numerals
(`numeral`) with a constructive numeral-recognition procedure, the untruncated small-step
pre-relation (`SmallStepPre`) and its proposition-valued truncation (`SmallStep`),
single-valuedness and constructive step-decidability of `SmallStep`, the multi-step reflexive
transitive closure (`MultiStep`) with congruence lemmas, and concrete operational examples
including the diverging term `diverge` ($\mathsf{fix}\,\mathsf{succ}$) and irreducibility of
partially applied $\mathsf{k}$-terms. Every proof and decision procedure is constructive (no
classical choice).

## Main declarations

- `Papers.arxiv_1904_09810.Term`: intrinsically typed combinatory PCF terms over `SimpleType`,
  with scoped left-associative application notation `f ⬝ x`.
- `Papers.arxiv_1904_09810.numeral`, `Papers.arxiv_1904_09810.numeral_injective`,
  `Papers.arxiv_1904_09810.decidableIsNumeral`: PCF numerals $\underline{n}$, injectivity, and
  constructive numeral decidability.
- `Papers.arxiv_1904_09810.SmallStepPre`, `Papers.arxiv_1904_09810.SmallStep`: the 11-rule
  small-step pre-relation $\widetilde{\leadsto}$ and its propositional truncation $\leadsto$.
- `Papers.arxiv_1904_09810.not_smallStep_numeral`,
  `Papers.arxiv_1904_09810.smallStep_singleValued`,
  `Papers.arxiv_1904_09810.decidableNextStep`: irreducibility of combinators and numerals,
  single-valuedness (determinism) of `SmallStep`, and constructive decidability of having a
  small-step successor.
- `Papers.arxiv_1904_09810.MultiStep`, `Papers.arxiv_1904_09810.multiStep_succ`,
  `Papers.arxiv_1904_09810.multiStep_pred`, `Papers.arxiv_1904_09810.multiStep_ifz`,
  `Papers.arxiv_1904_09810.multiStep_app_left`: reflexive transitive closure $\leadsto^\ast$ and
  its congruence lemmas.
- `Papers.arxiv_1904_09810.diverge`, `Papers.arxiv_1904_09810.diverge_def`,
  `Papers.arxiv_1904_09810.smallStep_diverge`,
  `Papers.arxiv_1904_09810.not_multiStep_diverge_numeral`: the diverging computation
  $\mathsf{fix}\,\mathsf{succ}$ never reduces to any numeral.
- `Papers.arxiv_1904_09810.not_multiStep_k_app_of_ne`,
  `Papers.arxiv_1904_09810.not_multiStep_k_zero_k_succ_pred_zero`,
  `Papers.arxiv_1904_09810.not_multiStep_k_succ_pred_zero_k_zero`,
  `Papers.arxiv_1904_09810.not_multiStep_k_zero_k_pred_succ_zero`,
  `Papers.arxiv_1904_09810.not_multiStep_k_pred_succ_zero_k_zero`: non-reducibility of distinct
  partially applied $\mathsf{k}$-terms.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:1904.09810v4`):

- Section 5, Definition 30 (`arxiv.tex:1061`): PCF types via `SimpleType`.
- Definition 31 (`arxiv.tex:1072`): `Papers.arxiv_1904_09810.Term` (handling the minor typo on
  `arxiv.tex:1102` where the second premise prints `$t$ of type $\tau$` instead of $\sigma$).
- Definition 32 (`arxiv.tex:1111`): `Papers.arxiv_1904_09810.numeral`,
  `Papers.arxiv_1904_09810.numeral_zero`, `Papers.arxiv_1904_09810.numeral_succ`,
  `Papers.arxiv_1904_09810.numeral_injective`, `Papers.arxiv_1904_09810.numeral_inj`,
  `Papers.arxiv_1904_09810.numeral_ne_zero_of_succ`,
  `Papers.arxiv_1904_09810.decidableIsNumeral`.
- Definition 33 (`arxiv.tex:1123`): `Papers.arxiv_1904_09810.SmallStepPre`,
  `Papers.arxiv_1904_09810.SmallStep`, `Papers.arxiv_1904_09810.smallStep_def`,
  `Papers.arxiv_1904_09810.smallStep_iff`, and the 11 constructor lemmas `smallStep_predZero`
  through `smallStep_ifzStep`.
- Definition 35 (`arxiv.tex:1221`) and Lemma 36 (`arxiv.tex:1236`):
  `Papers.arxiv_1904_09810.MultiStep`, `Papers.arxiv_1904_09810.multiStep_def`,
  `Papers.arxiv_1904_09810.multiStep_iff`, `Papers.arxiv_1904_09810.multiStep_refl`,
  `Papers.arxiv_1904_09810.multiStep_single`, `Papers.arxiv_1904_09810.multiStep_trans`,
  `Papers.arxiv_1904_09810.multiStep_head`, `Papers.arxiv_1904_09810.multiStep_tail`,
  `Papers.arxiv_1904_09810.multiStep_succ`, `Papers.arxiv_1904_09810.multiStep_pred`,
  `Papers.arxiv_1904_09810.multiStep_ifz`, `Papers.arxiv_1904_09810.multiStep_app_left`.
- Theorem 53 (`arxiv.tex:1682`, operational prerequisites):
  `Papers.arxiv_1904_09810.not_smallStep_numeral`,
  `Papers.arxiv_1904_09810.smallStep_singleValued`, `Papers.arxiv_1904_09810.decidableNextStep`.
- Section 1.1.2 (`arxiv.tex:184-186`): `Papers.arxiv_1904_09810.diverge`,
  `Papers.arxiv_1904_09810.diverge_def`, `Papers.arxiv_1904_09810.smallStep_diverge`,
  `Papers.arxiv_1904_09810.not_multiStep_diverge_numeral`.
- Section 7 non-converse of soundness (`arxiv.tex:1385-1390`, syntactic non-reducibility of
  partially applied $\mathsf{k}$-terms): `Papers.arxiv_1904_09810.not_multiStep_k_app_of_ne`,
  `Papers.arxiv_1904_09810.not_multiStep_k_zero_k_succ_pred_zero`,
  `Papers.arxiv_1904_09810.not_multiStep_k_succ_pred_zero_k_zero`,
  `Papers.arxiv_1904_09810.not_multiStep_k_zero_k_pred_succ_zero`,
  `Papers.arxiv_1904_09810.not_multiStep_k_pred_succ_zero_k_zero`.
-/

@[expose] public section

namespace Papers.arxiv_1904_09810

section Syntax

/-- Intrinsically typed terms of combinatory PCF indexed by `SimpleType`. -/
inductive Term : SimpleType → Type
  /-- The base constant $\mathsf{zero} : \iota$. -/
  | zero : Term .base
  /-- The successor combinator $\mathsf{succ} : \iota \Rightarrow \iota$. -/
  | succ : Term (.arrow .base .base)
  /-- The predecessor combinator $\mathsf{pred} : \iota \Rightarrow \iota$. -/
  | pred : Term (.arrow .base .base)
  /-- The zero-test combinator
  $\mathsf{ifz} : \iota \Rightarrow \iota \Rightarrow \iota \Rightarrow \iota$. -/
  | ifz : Term (.arrow .base (.arrow .base (.arrow .base .base)))
  /-- The constant combinator $\mathsf{k}_{\sigma,\tau} : \sigma \Rightarrow \tau \Rightarrow
  \sigma$. -/
  | k (σ τ : SimpleType) : Term (.arrow σ (.arrow τ σ))
  /-- The substitution combinator
  $\mathsf{s}_{\sigma,\tau,\rho} : (\sigma \Rightarrow \tau \Rightarrow \rho) \Rightarrow
  (\sigma \Rightarrow \tau) \Rightarrow \sigma \Rightarrow \rho$. -/
  | s (σ τ ρ : SimpleType) :
      Term (.arrow (.arrow σ (.arrow τ ρ)) (.arrow (.arrow σ τ) (.arrow σ ρ)))
  /-- The fixed-point combinator
  $\mathsf{fix}_\sigma : (\sigma \Rightarrow \sigma) \Rightarrow \sigma$. -/
  | fix (σ : SimpleType) : Term (.arrow (.arrow σ σ) σ)
  /-- Function application $s\,t : \tau$ for $s : \sigma \Rightarrow \tau$ and $t : \sigma$. -/
  | app {σ τ : SimpleType} : Term (.arrow σ τ) → Term σ → Term τ

/-- Left-associative application notation for combinatory PCF terms. -/
scoped infixl:70 " ⬝ " => Term.app

/-- The $n$-th PCF numeral $\underline{n}$ of base type $\iota$, defined by
$\underline{0} = \mathsf{zero}$ and $\underline{n+1} = \mathsf{succ}\,\underline{n}$. -/
def numeral : ℕ → Term .base
  | 0 => .zero
  | n + 1 => .app .succ (numeral n)

/-- The $0$-th PCF numeral is `Term.zero`. -/
@[simp]
lemma numeral_zero : numeral 0 = .zero := rfl

/-- The $(n + 1)$-st PCF numeral is `Term.app .succ (numeral n)`. -/
@[simp]
lemma numeral_succ (n : ℕ) : numeral (n + 1) = .app .succ (numeral n) := rfl

private lemma app_succ_inj {s t : Term .base} (h : Term.app .succ s = Term.app .succ t) :
    s = t := by
  cases h
  rfl

/-- The numeral embedding `numeral : ℕ → Term .base` is injective. -/
theorem numeral_injective : Function.Injective numeral := by
  intro m n h
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => cases h
  | succ m ih =>
    cases n with
    | zero => cases h
    | succ n => exact congrArg Nat.succ (ih (app_succ_inj h))

/-- Two PCF numerals `numeral m` and `numeral n` are equal if and only if $m = n$. -/
@[simp]
lemma numeral_inj {m n : ℕ} : numeral m = numeral n ↔ m = n :=
  numeral_injective.eq_iff

/-- Every successor numeral `numeral (n + 1)` is distinct from `Term.zero`. -/
theorem numeral_ne_zero_of_succ (n : ℕ) : numeral (n + 1) ≠ .zero := by
  intro h
  cases h

/-- Constructive decision procedure determining whether a base-type PCF term `t : Term .base` is
a PCF numeral `numeral n` for some $n : \mathbb{N}$. -/
def decidableIsNumeral :
    (t : Term .base) →
      (Σ n : ℕ, PLift (t = numeral n)) ⊕ ((Σ n : ℕ, PLift (t = numeral n)) → Empty)
  | .zero => .inl ⟨0, ⟨rfl⟩⟩
  | .app .succ s =>
    match decidableIsNumeral s with
    | .inl ⟨n, ⟨hs⟩⟩ => .inl ⟨n + 1, ⟨congrArg (Term.app .succ) hs⟩⟩
    | .inr hnot =>
      .inr fun ⟨n, ⟨hn⟩⟩ ↦
        match n, hn with
        | 0, h => nomatch h
        | m + 1, h =>
          have hsm : s = numeral m := by cases h; rfl
          hnot ⟨m, ⟨hsm⟩⟩
  | .app .pred _ =>
    .inr fun ⟨n, ⟨hn⟩⟩ ↦ by cases n <;> cases hn
  | .app (.fix _) _ =>
    .inr fun ⟨n, ⟨hn⟩⟩ ↦ by cases n <;> cases hn
  | .app (.app _ _) _ =>
    .inr fun ⟨n, ⟨hn⟩⟩ ↦ by cases n <;> cases hn

end Syntax

section SmallStepSemantics

/-- The untruncated small-step reduction pre-relation $\widetilde{\leadsto}$ on combinatory PCF
terms, generated by the eleven operational rules. -/
inductive SmallStepPre : {σ : SimpleType} → Term σ → Term σ → Type
  /-- $\mathsf{pred}\,\underline{0} \widetilde{\leadsto} \underline{0}$. -/
  | predZero : SmallStepPre (.app .pred .zero) .zero
  /-- $\mathsf{pred}\,\underline{n+1} \widetilde{\leadsto} \underline{n}$. -/
  | predSucc (n : ℕ) : SmallStepPre (.app .pred (numeral (n + 1))) (numeral n)
  /-- $\mathsf{ifz}\,s\,t\,\underline{0} \widetilde{\leadsto} s$. -/
  | ifzZero (s t : Term .base) :
      SmallStepPre (.app (.app (.app .ifz s) t) .zero) s
  /-- $\mathsf{ifz}\,s\,t\,\underline{n+1} \widetilde{\leadsto} t$. -/
  | ifzSucc (s t : Term .base) (n : ℕ) :
      SmallStepPre (.app (.app (.app .ifz s) t) (numeral (n + 1))) t
  /-- $\mathsf{k}_{\sigma,\tau}\,s\,t \widetilde{\leadsto} s$. -/
  | kStep {σ τ : SimpleType} (s : Term σ) (t : Term τ) :
      SmallStepPre (.app (.app (.k σ τ) s) t) s
  /-- $\mathsf{s}_{\sigma,\tau,\rho}\,f\,g\,t \widetilde{\leadsto} (f\,t)(g\,t)$. -/
  | sStep {σ τ ρ : SimpleType} (f : Term (.arrow σ (.arrow τ ρ)))
      (g : Term (.arrow σ τ)) (t : Term σ) :
      SmallStepPre (.app (.app (.app (.s σ τ ρ) f) g) t) (.app (.app f t) (.app g t))
  /-- $\mathsf{fix}_\sigma\,f \widetilde{\leadsto} f(\mathsf{fix}_\sigma\,f)$. -/
  | fixStep {σ : SimpleType} (f : Term (.arrow σ σ)) :
      SmallStepPre (.app (.fix σ) f) (.app f (.app (.fix σ) f))
  /-- Left-application congruence: if $f \widetilde{\leadsto} g$ then
  $f\,t \widetilde{\leadsto} g\,t$. -/
  | appLeft {σ τ : SimpleType} {f g : Term (.arrow σ τ)} (t : Term σ) :
      SmallStepPre f g → SmallStepPre (.app f t) (.app g t)
  /-- Successor congruence: if $s \widetilde{\leadsto} t$ then
  $\mathsf{succ}\,s \widetilde{\leadsto} \mathsf{succ}\,t$. -/
  | succStep {s t : Term .base} :
      SmallStepPre s t → SmallStepPre (.app .succ s) (.app .succ t)
  /-- Predecessor congruence: if $s \widetilde{\leadsto} t$ then
  $\mathsf{pred}\,s \widetilde{\leadsto} \mathsf{pred}\,t$. -/
  | predStep {s t : Term .base} :
      SmallStepPre s t → SmallStepPre (.app .pred s) (.app .pred t)
  /-- Conditional scrutinee congruence: if $r \widetilde{\leadsto} r'$ then
  $\mathsf{ifz}\,s\,t\,r \widetilde{\leadsto} \mathsf{ifz}\,s\,t\,r'$. -/
  | ifzStep (s t : Term .base) {r r' : Term .base} :
      SmallStepPre r r' →
      SmallStepPre (.app (.app (.app .ifz s) t) r) (.app (.app (.app .ifz s) t) r')

/-- The proposition-valued small-step operational semantics relation $\leadsto$ on combinatory PCF
terms, defined as the propositional truncation (`Nonempty`) of `SmallStepPre`. -/
def SmallStep {σ : SimpleType} (s t : Term σ) : Prop :=
  Nonempty (SmallStepPre s t)

/-- Definitional equality unfolding `SmallStep`. -/
lemma smallStep_def {σ : SimpleType} (s t : Term σ) :
    SmallStep s t = Nonempty (SmallStepPre s t) := rfl

/-- Equivalence characterization of `SmallStep`. -/
lemma smallStep_iff {σ : SimpleType} {s t : Term σ} :
    SmallStep s t ↔ Nonempty (SmallStepPre s t) := Iff.rfl

/-- Small-step reduction $\mathsf{pred}\,\underline{0} \leadsto \underline{0}$. -/
theorem smallStep_predZero : SmallStep (.app .pred .zero) .zero :=
  ⟨.predZero⟩

/-- Small-step reduction $\mathsf{pred}\,\underline{n+1} \leadsto \underline{n}$. -/
theorem smallStep_predSucc (n : ℕ) : SmallStep (.app .pred (numeral (n + 1))) (numeral n) :=
  ⟨.predSucc n⟩

/-- Small-step reduction $\mathsf{ifz}\,s\,t\,\underline{0} \leadsto s$. -/
theorem smallStep_ifzZero (s t : Term .base) :
    SmallStep (.app (.app (.app .ifz s) t) .zero) s :=
  ⟨.ifzZero s t⟩

/-- Small-step reduction $\mathsf{ifz}\,s\,t\,\underline{n+1} \leadsto t$. -/
theorem smallStep_ifzSucc (s t : Term .base) (n : ℕ) :
    SmallStep (.app (.app (.app .ifz s) t) (numeral (n + 1))) t :=
  ⟨.ifzSucc s t n⟩

/-- Small-step reduction $\mathsf{k}_{\sigma,\tau}\,s\,t \leadsto s$. -/
theorem smallStep_kStep {σ τ : SimpleType} (s : Term σ) (t : Term τ) :
    SmallStep (.app (.app (.k σ τ) s) t) s :=
  ⟨.kStep s t⟩

/-- Small-step reduction $\mathsf{s}_{\sigma,\tau,\rho}\,f\,g\,t \leadsto (f\,t)(g\,t)$. -/
theorem smallStep_sStep {σ τ ρ : SimpleType} (f : Term (.arrow σ (.arrow τ ρ)))
    (g : Term (.arrow σ τ)) (t : Term σ) :
    SmallStep (.app (.app (.app (.s σ τ ρ) f) g) t) (.app (.app f t) (.app g t)) :=
  ⟨.sStep f g t⟩

/-- Small-step reduction $\mathsf{fix}_\sigma\,f \leadsto f(\mathsf{fix}_\sigma\,f)$. -/
theorem smallStep_fixStep {σ : SimpleType} (f : Term (.arrow σ σ)) :
    SmallStep (.app (.fix σ) f) (.app f (.app (.fix σ) f)) :=
  ⟨.fixStep f⟩

/-- Left-application congruence for `SmallStep`: if $f \leadsto g$ then $f\,t \leadsto g\,t$. -/
theorem smallStep_appLeft {σ τ : SimpleType} {f g : Term (.arrow σ τ)} (t : Term σ)
    (h : SmallStep f g) : SmallStep (.app f t) (.app g t) :=
  h.elim fun p ↦ ⟨.appLeft t p⟩

/-- Successor congruence for `SmallStep`: if $s \leadsto t$ then
$\mathsf{succ}\,s \leadsto \mathsf{succ}\,t$. -/
theorem smallStep_succStep {s t : Term .base} (h : SmallStep s t) :
    SmallStep (.app .succ s) (.app .succ t) :=
  h.elim fun p ↦ ⟨.succStep p⟩

/-- Predecessor congruence for `SmallStep`: if $s \leadsto t$ then
$\mathsf{pred}\,s \leadsto \mathsf{pred}\,t$. -/
theorem smallStep_predStep {s t : Term .base} (h : SmallStep s t) :
    SmallStep (.app .pred s) (.app .pred t) :=
  h.elim fun p ↦ ⟨.predStep p⟩

/-- Conditional scrutinee congruence for `SmallStep`: if $r \leadsto r'$ then
$\mathsf{ifz}\,s\,t\,r \leadsto \mathsf{ifz}\,s\,t\,r'$. -/
theorem smallStep_ifzStep (s t : Term .base) {r r' : Term .base} (h : SmallStep r r') :
    SmallStep (.app (.app (.app .ifz s) t) r) (.app (.app (.app .ifz s) t) r') :=
  h.elim fun p ↦ ⟨.ifzStep s t p⟩

/-- The term `Term.zero` admits no small-step reduction. -/
theorem not_smallStep_zero (t : Term .base) : ¬ SmallStep .zero t :=
  fun ⟨h⟩ ↦ by cases h

/-- The combinator `Term.succ` admits no small-step reduction. -/
theorem not_smallStep_succ (t : Term (.arrow .base .base)) : ¬ SmallStep .succ t :=
  fun ⟨h⟩ ↦ by cases h

/-- The combinator `Term.pred` admits no small-step reduction. -/
theorem not_smallStep_pred (t : Term (.arrow .base .base)) : ¬ SmallStep .pred t :=
  fun ⟨h⟩ ↦ by cases h

/-- The combinator `Term.ifz` admits no small-step reduction. -/
theorem not_smallStep_ifz (t : Term (.arrow .base (.arrow .base (.arrow .base .base)))) :
    ¬ SmallStep .ifz t :=
  fun ⟨h⟩ ↦ by cases h

/-- A singly applied conditional `Term.app .ifz s` admits no small-step reduction. -/
theorem not_smallStep_ifz_app (s : Term .base)
    (t : Term (.arrow .base (.arrow .base .base))) : ¬ SmallStep (.app .ifz s) t :=
  fun ⟨h⟩ ↦ by
    cases h with
    | appLeft _ hf => exact not_smallStep_ifz _ ⟨hf⟩

/-- A doubly applied conditional `Term.app (.app .ifz s) u` admits no small-step reduction. -/
theorem not_smallStep_ifz_app₂ (s u : Term .base) (t : Term (.arrow .base .base)) :
    ¬ SmallStep (.app (.app .ifz s) u) t :=
  fun ⟨h⟩ ↦ by
    cases h with
    | appLeft _ hf => exact not_smallStep_ifz_app s _ ⟨hf⟩

/-- The combinator `Term.k σ τ` admits no small-step reduction. -/
theorem not_smallStep_k (σ τ : SimpleType) (t : Term (.arrow σ (.arrow τ σ))) :
    ¬ SmallStep (.k σ τ) t :=
  fun ⟨h⟩ ↦ by cases h

/-- A singly applied combinator `Term.app (.k σ τ) s` admits no small-step reduction. -/
theorem not_smallStep_k_app {σ τ : SimpleType} (s : Term σ) (t : Term (.arrow τ σ)) :
    ¬ SmallStep (.app (.k σ τ) s) t :=
  fun ⟨h⟩ ↦ by
    cases h with
    | appLeft _ hf => exact not_smallStep_k σ τ _ ⟨hf⟩

/-- The combinator `Term.s σ τ ρ` admits no small-step reduction. -/
theorem not_smallStep_s (σ τ ρ : SimpleType)
    (t : Term (.arrow (.arrow σ (.arrow τ ρ)) (.arrow (.arrow σ τ) (.arrow σ ρ)))) :
    ¬ SmallStep (.s σ τ ρ) t :=
  fun ⟨h⟩ ↦ by cases h

/-- A singly applied combinator `Term.app (.s σ τ ρ) f` admits no small-step reduction. -/
theorem not_smallStep_s_app {σ τ ρ : SimpleType} (f : Term (.arrow σ (.arrow τ ρ)))
    (t : Term (.arrow (.arrow σ τ) (.arrow σ ρ))) :
    ¬ SmallStep (.app (.s σ τ ρ) f) t :=
  fun ⟨h⟩ ↦ by
    cases h with
    | appLeft _ hf => exact not_smallStep_s σ τ ρ _ ⟨hf⟩

/-- A doubly applied combinator `Term.app (.app (.s σ τ ρ) f) g` admits no small-step
reduction. -/
theorem not_smallStep_s_app₂ {σ τ ρ : SimpleType} (f : Term (.arrow σ (.arrow τ ρ)))
    (g : Term (.arrow σ τ)) (t : Term (.arrow σ ρ)) :
    ¬ SmallStep (.app (.app (.s σ τ ρ) f) g) t :=
  fun ⟨h⟩ ↦ by
    cases h with
    | appLeft _ hf => exact not_smallStep_s_app f _ ⟨hf⟩

/-- The combinator `Term.fix σ` admits no small-step reduction. -/
theorem not_smallStep_fix (σ : SimpleType) (t : Term (.arrow (.arrow σ σ) σ)) :
    ¬ SmallStep (.fix σ) t :=
  fun ⟨h⟩ ↦ by cases h

/-- Every PCF numeral `numeral n` is a normal form with respect to `SmallStep`. -/
theorem not_smallStep_numeral (n : ℕ) (t : Term .base) : ¬ SmallStep (numeral n) t := by
  induction n generalizing t with
  | zero => exact not_smallStep_zero t
  | succ n ih =>
    intro ⟨h⟩
    cases h with
    | appLeft _ hf => exact not_smallStep_succ _ ⟨hf⟩
    | succStep hs => exact ih _ ⟨hs⟩

private lemma smallStepPre_pred_inv {s y : Term .base} (q : SmallStepPre (.app .pred s) y) :
    (s = .zero ∧ y = .zero) ∨
      (∃ m : ℕ, s = numeral (m + 1) ∧ y = numeral m) ∨
      (∃ t : Term .base, SmallStep s t ∧ y = .app .pred t) := by
  cases q with
  | predZero => exact Or.inl ⟨rfl, rfl⟩
  | predSucc m => exact Or.inr (Or.inl ⟨m, rfl, rfl⟩)
  | appLeft _ hf => exact False.elim (not_smallStep_pred _ ⟨hf⟩)
  | predStep hs => exact Or.inr (Or.inr ⟨_, ⟨hs⟩, rfl⟩)

private lemma smallStepPre_ifz_inv {s t r y : Term .base}
    (q : SmallStepPre (.app (.app (.app .ifz s) t) r) y) :
    (r = .zero ∧ y = s) ∨
      (∃ m : ℕ, r = numeral (m + 1) ∧ y = t) ∨
      (∃ r' : Term .base, SmallStep r r' ∧ y = .app (.app (.app .ifz s) t) r') := by
  cases q with
  | ifzZero => exact Or.inl ⟨rfl, rfl⟩
  | ifzSucc _ _ m => exact Or.inr (Or.inl ⟨m, rfl, rfl⟩)
  | appLeft _ hf => exact False.elim (not_smallStep_ifz_app₂ s t _ ⟨hf⟩)
  | ifzStep _ _ hr => exact Or.inr (Or.inr ⟨_, ⟨hr⟩, rfl⟩)

private lemma smallStepPre_singleValued {σ : SimpleType} {x y z : Term σ}
    (p : SmallStepPre x y) (q : SmallStepPre x z) : y = z := by
  induction p with
  | predZero =>
    rcases smallStepPre_pred_inv q with ⟨_, rfl⟩ | ⟨m, hm, _⟩ | ⟨_, hs, _⟩
    · rfl
    · exact False.elim (numeral_ne_zero_of_succ m hm.symm)
    · exact False.elim (not_smallStep_zero _ hs)
  | predSucc n =>
    rcases smallStepPre_pred_inv q with ⟨hz, _⟩ | ⟨m, hm, rfl⟩ | ⟨_, hs, _⟩
    · exact False.elim (numeral_ne_zero_of_succ n hz)
    · exact congrArg numeral (Nat.succ.inj (numeral_injective hm))
    · exact False.elim (not_smallStep_numeral (n + 1) _ hs)
  | ifzZero s t =>
    rcases smallStepPre_ifz_inv q with ⟨_, rfl⟩ | ⟨m, hm, _⟩ | ⟨_, hr, _⟩
    · rfl
    · exact False.elim (numeral_ne_zero_of_succ m hm.symm)
    · exact False.elim (not_smallStep_zero _ hr)
  | ifzSucc s t n =>
    rcases smallStepPre_ifz_inv q with ⟨hz, _⟩ | ⟨_, _, rfl⟩ | ⟨_, hr, _⟩
    · exact False.elim (numeral_ne_zero_of_succ n hz)
    · rfl
    · exact False.elim (not_smallStep_numeral (n + 1) _ hr)
  | kStep s _ =>
    cases q with
    | kStep => rfl
    | appLeft _ hf => exact False.elim (not_smallStep_k_app s _ ⟨hf⟩)
  | sStep f g _ =>
    cases q with
    | sStep => rfl
    | appLeft _ hf => exact False.elim (not_smallStep_s_app₂ f g _ ⟨hf⟩)
  | fixStep _ =>
    cases q with
    | fixStep => rfl
    | appLeft _ hf => exact False.elim (not_smallStep_fix _ _ ⟨hf⟩)
  | @appLeft _ _ f g t hfg ih =>
    cases q with
    | predZero => exact False.elim (not_smallStep_pred _ ⟨hfg⟩)
    | predSucc _ => exact False.elim (not_smallStep_pred _ ⟨hfg⟩)
    | ifzZero s u => exact False.elim (not_smallStep_ifz_app₂ s u _ ⟨hfg⟩)
    | ifzSucc s u _ => exact False.elim (not_smallStep_ifz_app₂ s u _ ⟨hfg⟩)
    | kStep => exact False.elim (not_smallStep_k_app _ _ ⟨hfg⟩)
    | sStep u v _ => exact False.elim (not_smallStep_s_app₂ u v _ ⟨hfg⟩)
    | fixStep _ => exact False.elim (not_smallStep_fix _ _ ⟨hfg⟩)
    | appLeft _ hfg' => exact congrArg (fun h ↦ Term.app h t) (ih hfg')
    | succStep _ => exact False.elim (not_smallStep_succ _ ⟨hfg⟩)
    | predStep _ => exact False.elim (not_smallStep_pred _ ⟨hfg⟩)
    | ifzStep _ _ _ => exact False.elim (not_smallStep_ifz_app₂ _ _ _ ⟨hfg⟩)
  | @succStep s t hst ih =>
    cases q with
    | appLeft _ hf => exact False.elim (not_smallStep_succ _ ⟨hf⟩)
    | succStep hst' => exact congrArg (Term.app .succ) (ih hst')
  | @predStep s t hst ih =>
    cases q with
    | predZero => exact False.elim (not_smallStep_zero _ ⟨hst⟩)
    | predSucc n => exact False.elim (not_smallStep_numeral (n + 1) _ ⟨hst⟩)
    | appLeft _ hf => exact False.elim (not_smallStep_pred _ ⟨hf⟩)
    | predStep hst' => exact congrArg (Term.app .pred) (ih hst')
  | @ifzStep s t r r' hrr' ih =>
    cases q with
    | ifzZero => exact False.elim (not_smallStep_zero _ ⟨hrr'⟩)
    | ifzSucc _ _ n => exact False.elim (not_smallStep_numeral (n + 1) _ ⟨hrr'⟩)
    | appLeft _ hf => exact False.elim (not_smallStep_ifz_app₂ _ _ _ ⟨hf⟩)
    | ifzStep _ _ hrr'' => exact congrArg (Term.app (.app (.app .ifz s) t)) (ih hrr'')

/-- The small-step reduction relation `SmallStep` is single-valued (deterministic): if
$x \leadsto y$ and $x \leadsto z$, then $y = z$. -/
theorem smallStep_singleValued {σ : SimpleType} (x y z : Term σ)
    (hxy : SmallStep x y) (hxz : SmallStep x z) : y = z :=
  hxy.elim fun p ↦ hxz.elim fun q ↦ smallStepPre_singleValued p q

/-- Constructive decision procedure determining, for any PCF term `x : Term σ`, whether there
exists a term `y : Term σ` with `SmallStep x y` (producing `y` and a proof) or no such term
exists. -/
def decidableNextStep :
    {σ : SimpleType} → (x : Term σ) →
      (Σ y : Term σ, PLift (SmallStep x y)) ⊕
        ((Σ y : Term σ, PLift (SmallStep x y)) → Empty)
  | _, .zero => .inr fun ⟨y, ⟨hy⟩⟩ ↦ False.elim (not_smallStep_zero y hy)
  | _, .succ => .inr fun ⟨y, ⟨hy⟩⟩ ↦ False.elim (not_smallStep_succ y hy)
  | _, .pred => .inr fun ⟨y, ⟨hy⟩⟩ ↦ False.elim (not_smallStep_pred y hy)
  | _, .ifz => .inr fun ⟨y, ⟨hy⟩⟩ ↦ False.elim (not_smallStep_ifz y hy)
  | _, .k σ τ => .inr fun ⟨y, ⟨hy⟩⟩ ↦ False.elim (not_smallStep_k σ τ y hy)
  | _, .s σ τ ρ => .inr fun ⟨y, ⟨hy⟩⟩ ↦ False.elim (not_smallStep_s σ τ ρ y hy)
  | _, .fix σ => .inr fun ⟨y, ⟨hy⟩⟩ ↦ False.elim (not_smallStep_fix σ y hy)
  | σ, @Term.app α _ f t =>
    match decidableNextStep f with
    | .inl ⟨g, ⟨hg⟩⟩ => .inl ⟨.app g t, ⟨smallStep_appLeft t hg⟩⟩
    | .inr hno_f =>
      have hnf : ∀ g, ¬ SmallStep f g := fun g hg ↦ Empty.elim (hno_f ⟨g, ⟨hg⟩⟩)
      match α, σ, f, t, hnf, decidableNextStep t with
      | _, _, .succ, _, _, .inl ⟨t', ⟨ht'⟩⟩ =>
        .inl ⟨.app .succ t', ⟨smallStep_succStep ht'⟩⟩
      | _, _, .succ, _, _, .inr hno_t =>
        .inr fun ⟨_, ⟨hy⟩⟩ ↦ False.elim <| hy.elim fun h ↦ by
          cases h with
          | appLeft _ hf => exact not_smallStep_succ _ ⟨hf⟩
          | succStep ht => exact Empty.elim (hno_t ⟨_, ⟨⟨ht⟩⟩⟩)
      | _, _, .pred, t, _, ht =>
        match decidableIsNumeral t with
        | .inl ⟨0, ⟨heq⟩⟩ => .inl ⟨.zero, ⟨heq ▸ smallStep_predZero⟩⟩
        | .inl ⟨n + 1, ⟨heq⟩⟩ => .inl ⟨numeral n, ⟨heq ▸ smallStep_predSucc n⟩⟩
        | .inr hnotnum =>
          match ht with
          | .inl ⟨t', ⟨ht'⟩⟩ => .inl ⟨.app .pred t', ⟨smallStep_predStep ht'⟩⟩
          | .inr hno_t =>
            .inr fun ⟨_, ⟨hy⟩⟩ ↦ False.elim <| hy.elim fun h ↦ by
              cases h with
              | predZero => exact Empty.elim (hnotnum ⟨0, ⟨rfl⟩⟩)
              | predSucc n => exact Empty.elim (hnotnum ⟨n + 1, ⟨rfl⟩⟩)
              | appLeft _ hf => exact not_smallStep_pred _ ⟨hf⟩
              | predStep ht' => exact Empty.elim (hno_t ⟨_, ⟨⟨ht'⟩⟩⟩)
      | _, _, .ifz, t, _, _ =>
        .inr fun ⟨y, ⟨hy⟩⟩ ↦ False.elim (not_smallStep_ifz_app t y hy)
      | _, _, .k _ _, t, _, _ =>
        .inr fun ⟨y, ⟨hy⟩⟩ ↦ False.elim (not_smallStep_k_app t y hy)
      | _, _, .s _ _ _, t, _, _ =>
        .inr fun ⟨y, ⟨hy⟩⟩ ↦ False.elim (not_smallStep_s_app t y hy)
      | _, _, .fix σ', t, _, _ =>
        .inl ⟨.app t (.app (.fix σ') t), ⟨smallStep_fixStep t⟩⟩
      | _, _, .app .ifz s, t, _, _ =>
        .inr fun ⟨y, ⟨hy⟩⟩ ↦ False.elim (not_smallStep_ifz_app₂ s t y hy)
      | _, _, .app (.k _ _) s, t, _, _ =>
        .inl ⟨s, ⟨smallStep_kStep s t⟩⟩
      | _, _, .app (.s _ _ _) u, t, _, _ =>
        .inr fun ⟨y, ⟨hy⟩⟩ ↦ False.elim (not_smallStep_s_app₂ u t y hy)
      | _, _, .app (.app .ifz s) u, t, _, ht =>
        match decidableIsNumeral t with
        | .inl ⟨0, ⟨heq⟩⟩ => .inl ⟨s, ⟨heq ▸ smallStep_ifzZero s u⟩⟩
        | .inl ⟨n + 1, ⟨heq⟩⟩ => .inl ⟨u, ⟨heq ▸ smallStep_ifzSucc s u n⟩⟩
        | .inr hnotnum =>
          match ht with
          | .inl ⟨t', ⟨ht'⟩⟩ =>
            .inl ⟨.app (.app (.app .ifz s) u) t', ⟨smallStep_ifzStep s u ht'⟩⟩
          | .inr hno_t =>
            .inr fun ⟨_, ⟨hy⟩⟩ ↦ False.elim <| hy.elim fun h ↦ by
              cases h with
              | ifzZero => exact Empty.elim (hnotnum ⟨0, ⟨rfl⟩⟩)
              | ifzSucc _ _ n => exact Empty.elim (hnotnum ⟨n + 1, ⟨rfl⟩⟩)
              | appLeft _ hf => exact not_smallStep_ifz_app₂ s u _ ⟨hf⟩
              | ifzStep _ _ ht' => exact Empty.elim (hno_t ⟨_, ⟨⟨ht'⟩⟩⟩)
      | _, _, .app (.app (.s _ _ _) u) v, t, _, _ =>
        .inl ⟨.app (.app u t) (.app v t), ⟨smallStep_sStep u v t⟩⟩
      | _, _, .app (.fix _) _, _, hnf, _ =>
        .inr fun ⟨_, ⟨hy⟩⟩ ↦ False.elim <| hy.elim fun h ↦ by
          cases h with | appLeft _ hf => exact hnf _ ⟨hf⟩
      | _, _, .app (.app (.k _ _) _) _, _, hnf, _ =>
        .inr fun ⟨_, ⟨hy⟩⟩ ↦ False.elim <| hy.elim fun h ↦ by
          cases h with | appLeft _ hf => exact hnf _ ⟨hf⟩
      | _, _, .app (.app (.fix _) _) _, _, hnf, _ =>
        .inr fun ⟨_, ⟨hy⟩⟩ ↦ False.elim <| hy.elim fun h ↦ by
          cases h with | appLeft _ hf => exact hnf _ ⟨hf⟩
      | _, _, .app (.app (.app _ _) _) _, _, hnf, _ =>
        .inr fun ⟨_, ⟨hy⟩⟩ ↦ False.elim <| hy.elim fun h ↦ by
          cases h with | appLeft _ hf => exact hnf _ ⟨hf⟩

end SmallStepSemantics

section MultiStepSemantics

/-- The multi-step reduction relation $\leadsto^\ast$ on combinatory PCF terms, defined as the
reflexive transitive closure `Relation.ReflTransGen` of `SmallStep`. -/
def MultiStep {σ : SimpleType} (s t : Term σ) : Prop :=
  Relation.ReflTransGen SmallStep s t

/-- Definitional equality unfolding `MultiStep`. -/
lemma multiStep_def {σ : SimpleType} (s t : Term σ) :
    MultiStep s t = Relation.ReflTransGen SmallStep s t := rfl

/-- Equivalence characterization of `MultiStep`. -/
lemma multiStep_iff {σ : SimpleType} {s t : Term σ} :
    MultiStep s t ↔ Relation.ReflTransGen SmallStep s t := Iff.rfl

/-- Reflexivity of `MultiStep`. -/
@[refl]
theorem multiStep_refl {σ : SimpleType} (s : Term σ) : MultiStep s s :=
  Relation.ReflTransGen.refl

/-- Single-step inclusion into `MultiStep`. -/
theorem multiStep_single {σ : SimpleType} {s t : Term σ} (h : SmallStep s t) :
    MultiStep s t :=
  Relation.ReflTransGen.single h

/-- Transitivity of `MultiStep`. -/
theorem multiStep_trans {σ : SimpleType} {r s t : Term σ}
    (hrs : MultiStep r s) (hst : MultiStep s t) : MultiStep r t :=
  Relation.ReflTransGen.trans hrs hst

/-- Prepending a single small step to a multi-step reduction. -/
theorem multiStep_head {σ : SimpleType} {r s t : Term σ}
    (hrs : SmallStep r s) (hst : MultiStep s t) : MultiStep r t :=
  Relation.ReflTransGen.head hrs hst

/-- Appending a single small step to a multi-step reduction. -/
theorem multiStep_tail {σ : SimpleType} {r s t : Term σ}
    (hrs : MultiStep r s) (hst : SmallStep s t) : MultiStep r t :=
  Relation.ReflTransGen.tail hrs hst

private lemma multiStep_lift {σ τ : SimpleType} (F : Term σ → Term τ)
    (hF : ∀ {x y : Term σ}, SmallStep x y → SmallStep (F x) (F y))
    {x y : Term σ} (h : MultiStep x y) : MultiStep (F x) (F y) := by
  rw [multiStep_iff] at h
  induction h with
  | refl => exact multiStep_refl (F x)
  | tail _ hbc ih => exact multiStep_tail ih (hF hbc)

/-- Successor congruence for `MultiStep`: if $r' \leadsto^\ast r$ then
$\mathsf{succ}\,r' \leadsto^\ast \mathsf{succ}\,r$. -/
theorem multiStep_succ {r' r : Term .base} (h : MultiStep r' r) :
    MultiStep (.app .succ r') (.app .succ r) :=
  multiStep_lift (Term.app .succ) smallStep_succStep h

/-- Predecessor congruence for `MultiStep`: if $r' \leadsto^\ast r$ then
$\mathsf{pred}\,r' \leadsto^\ast \mathsf{pred}\,r$. -/
theorem multiStep_pred {r' r : Term .base} (h : MultiStep r' r) :
    MultiStep (.app .pred r') (.app .pred r) :=
  multiStep_lift (Term.app .pred) smallStep_predStep h

/-- Conditional scrutinee congruence for `MultiStep`: if $r' \leadsto^\ast r$ then
$\mathsf{ifz}\,s\,t\,r' \leadsto^\ast \mathsf{ifz}\,s\,t\,r$. -/
theorem multiStep_ifz (s t : Term .base) {r' r : Term .base} (h : MultiStep r' r) :
    MultiStep (.app (.app (.app .ifz s) t) r') (.app (.app (.app .ifz s) t) r) :=
  multiStep_lift (Term.app (.app (.app .ifz s) t)) (smallStep_ifzStep s t) h

/-- Left-application congruence for `MultiStep`: if $f \leadsto^\ast g$ then
$f\,t \leadsto^\ast g\,t$. -/
theorem multiStep_app_left {σ τ : SimpleType} {f g : Term (.arrow σ τ)} (t : Term σ)
    (h : MultiStep f g) : MultiStep (.app f t) (.app g t) :=
  multiStep_lift (fun u ↦ Term.app u t) (smallStep_appLeft t) h

/-- If a term admits no small-step reduction, any multi-step reduction from it ends at the same
term. -/
theorem eq_of_multiStep_of_not_smallStep {σ : SimpleType} {x y : Term σ}
    (hxy : MultiStep x y) (hx : ∀ z, ¬ SmallStep x z) : x = y := by
  rw [multiStep_iff] at hxy
  induction hxy with
  | refl => rfl
  | @tail b c _ hbc ih => exact False.elim (hx c (ih ▸ hbc))

/-- Distinct numerals cannot multi-step reduce to one another: if
$\underline{m} \leadsto^\ast \underline{n}$, then $m = n$. -/
theorem multiStep_numeral_eq {m n : ℕ} (h : MultiStep (numeral m) (numeral n)) : m = n :=
  numeral_injective (eq_of_multiStep_of_not_smallStep h (not_smallStep_numeral m))

end MultiStepSemantics

section Examples

/-- The diverging base-type PCF term $\mathsf{fix}_\iota\,\mathsf{succ}$. -/
def diverge : Term .base :=
  .app (.fix .base) .succ

/-- Definitional equality unfolding `diverge`. -/
lemma diverge_def : diverge = .app (.fix .base) .succ := rfl

/-- The diverging term reduces in one small step to $\mathsf{succ}\,(\mathsf{fix}_\iota\,
\mathsf{succ})$. -/
theorem smallStep_diverge : SmallStep diverge (.app .succ diverge) :=
  smallStep_fixStep .succ

private def iterSucc : ℕ → Term .base → Term .base
  | 0, t => t
  | k + 1, t => .app .succ (iterSucc k t)

private lemma smallStep_iterSucc_diverge (k : ℕ) :
    SmallStep (iterSucc k diverge) (iterSucc (k + 1) diverge) := by
  induction k with
  | zero => exact smallStep_diverge
  | succ k ih => exact smallStep_succStep ih

private lemma exists_iterSucc_diverge_of_multiStep {k : ℕ} {y : Term .base}
    (h : MultiStep (iterSucc k diverge) y) : ∃ m : ℕ, y = iterSucc m diverge := by
  rw [multiStep_iff] at h
  induction h with
  | refl => exact ⟨k, rfl⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨m, rfl⟩
    exact ⟨m + 1, smallStep_singleValued _ _ _ hbc (smallStep_iterSucc_diverge m)⟩

/-- The diverging computation $\mathsf{fix}_\iota\,\mathsf{succ}$ does not multi-step reduce to
any PCF numeral $\underline{n}$. -/
theorem not_multiStep_diverge_numeral (n : ℕ) : ¬ MultiStep diverge (numeral n) := by
  intro h
  rcases exists_iterSucc_diverge_of_multiStep (k := 0) h with ⟨m, hm⟩
  exact not_smallStep_numeral n _ (hm.symm ▸ smallStep_iterSucc_diverge m)

/-- For distinct terms $s \ne t$ of type $\sigma$, the partially applied combinator
$\mathsf{k}_{\sigma,\tau}\,s$ does not multi-step reduce to $\mathsf{k}_{\sigma,\tau}\,t$. -/
theorem not_multiStep_k_app_of_ne {σ τ : SimpleType} {s t : Term σ} (hne : s ≠ t) :
    ¬ MultiStep (.app (.k σ τ) s) (.app (.k σ τ) t) := by
  intro h
  have heq := eq_of_multiStep_of_not_smallStep h (not_smallStep_k_app s)
  cases heq
  exact hne rfl

/-- Syntactic irreducibility of $\mathsf{k}_{\iota,\tau}\,\mathsf{zero}$ to
$\mathsf{k}_{\iota,\tau}\,(\mathsf{succ}\,(\mathsf{pred}\,\mathsf{zero}))$. -/
theorem not_multiStep_k_zero_k_succ_pred_zero (τ : SimpleType) :
    ¬ MultiStep (.app (.k .base τ) .zero)
        (.app (.k .base τ) (.app .succ (.app .pred .zero))) :=
  not_multiStep_k_app_of_ne fun h ↦ by cases h

/-- Syntactic irreducibility of
$\mathsf{k}_{\iota,\tau}\,(\mathsf{succ}\,(\mathsf{pred}\,\mathsf{zero}))$ to
$\mathsf{k}_{\iota,\tau}\,\mathsf{zero}$. -/
theorem not_multiStep_k_succ_pred_zero_k_zero (τ : SimpleType) :
    ¬ MultiStep (.app (.k .base τ) (.app .succ (.app .pred .zero)))
        (.app (.k .base τ) .zero) :=
  not_multiStep_k_app_of_ne fun h ↦ by cases h

/-- Syntactic irreducibility of $\mathsf{k}_{\iota,\tau}\,\mathsf{zero}$ to
$\mathsf{k}_{\iota,\tau}\,(\mathsf{pred}\,(\mathsf{succ}\,\mathsf{zero}))$. -/
theorem not_multiStep_k_zero_k_pred_succ_zero (τ : SimpleType) :
    ¬ MultiStep (.app (.k .base τ) .zero)
        (.app (.k .base τ) (.app .pred (.app .succ .zero))) :=
  not_multiStep_k_app_of_ne fun h ↦ by cases h

/-- Syntactic irreducibility of
$\mathsf{k}_{\iota,\tau}\,(\mathsf{pred}\,(\mathsf{succ}\,\mathsf{zero}))$ to
$\mathsf{k}_{\iota,\tau}\,\mathsf{zero}$. -/
theorem not_multiStep_k_pred_succ_zero_k_zero (τ : SimpleType) :
    ¬ MultiStep (.app (.k .base τ) (.app .pred (.app .succ .zero)))
        (.app (.k .base τ) .zero) :=
  not_multiStep_k_app_of_ne fun h ↦ by cases h

end Examples

end Papers.arxiv_1904_09810
