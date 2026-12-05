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

public import Papers.arxiv_1911_08174.TypingAndWerner

/-!
# Open and Closed Counterexamples to Normalization and Refutation of Werner's Conjecture

This module formalizes under standard Lean axioms the section "Counterexample to Normalization"
of Abel and Coquand (`lmcs20.tex`, lines 139–257), constructing both the open counterexample
$\Omega\,h$ under the assumption $h : \forall A\,B : \mathsf{Prop},\,A = B$ and the closed term
$\Omega = \lambda h.\,\delta\,(\omega\,h)$ whose under-$\lambda$ reduction diverges, in both the
`cast`-only calculus (`ElimMode.castOnly`) and Werner's `Eq_rec` calculus (`ElimMode.wernerEqRec`),
and refuting `WernerNormalizationConjecture`.

## Main declarations

* `Papers.arxiv_1911_08174.openBot`, `Papers.arxiv_1911_08174.openNeg`,
  `Papers.arxiv_1911_08174.openTop`: impredicative falsity $\bot = \Pi X:\mathsf{Prop}.\,X$,
  negation $\neg A = A \to \bot$, and truth $\top = \neg \bot$, with closedness, normal-form, and
  typing theorems.
* `Papers.arxiv_1911_08174.openDelta`, `Papers.arxiv_1911_08174.allPropEqTy`,
  `Papers.arxiv_1911_08174.openOmegaFn`, `Papers.arxiv_1911_08174.openOmegaTerm`,
  `Papers.arxiv_1911_08174.openOmegaApp`: the self-application combinator
  $\delta = \lambda z:\bot.\,z\,\top\,z$, the universal proposition-equality hypothesis type
  $\forall A\,B : \mathsf{Prop},\,A =_{\mathsf{Prop}} B$, the parameterized terms $\omega$,
  $\Omega = \lambda h.\,\delta\,(\omega\,h)$, and $\Omega\,h = \delta\,(\omega\,h)$ using either
  primitive `castTm` (`useEqRec = false`) or derived `castDerived` (`useEqRec = true`), and their
  typing theorems (`hasType_openDelta`, `hasType_openOmegaFn`, `hasType_openOmegaTerm`,
  `hasType_openOmegaApp`).
* `Papers.arxiv_1911_08174.whStep_cycle_openOmegaApp`,
  `Papers.arxiv_1911_08174.synStep_cycle_openOmegaTerm`,
  `Papers.arxiv_1911_08174.convStep_cycle_openOmegaTerm`: exact non-trivial reduction cycles of
  $\Omega\,h$ under `WhStep` and of closed $\Omega$ under `SynStep` and `ConvStep`.
* `Papers.arxiv_1911_08174.no_whStep_normalForm_openOmegaApp`,
  `Papers.arxiv_1911_08174.no_convWhStep_normalForm_openOmegaApp`,
  `Papers.arxiv_1911_08174.no_synStep_normalForm_openOmegaApp`,
  `Papers.arxiv_1911_08174.no_convStep_normalForm_openOmegaApp`,
  `Papers.arxiv_1911_08174.no_synStep_normalForm_openOmegaTerm`,
  `Papers.arxiv_1911_08174.no_convStep_normalForm_openOmegaTerm`: complete proofs that
  $\Omega\,h$ (`h = .var 0`) has no `WhStep`, `ConvWhStep`, `SynStep`, or `ConvStep` normal form,
  and closed $\Omega$ has no `SynStep` or `ConvStep` normal form.
* `Papers.arxiv_1911_08174.not_wernerNormalizationConjecture`,
  `Papers.arxiv_1911_08174.not_wernerNormalizationConjecture_of_closed`: direct refutations of
  `WernerNormalizationConjecture` via the open counterexample $\Omega\,h$ in context
  `[allPropEqTy]` and via the closed term $\Omega$ in the empty context `[]`.

## Source correspondence

* `lmcs20.tex` (Section "Counterexample to Normalization", lines 141–159):
  impredicative definitions $\bot$, $\neg A$, $\top$ (`openBot`, `openNeg`, `openTop`).
* `lmcs20.tex` (Section "Counterexample to Normalization", lines 160–193):
  self-application combinator $\delta$ (`openDelta`), $\omega$ (`openOmegaFn`), and $\Omega$
  (`openOmegaTerm`, `openOmegaApp`).
* `lmcs20.tex` (Section "Counterexample to Normalization", lines 194–217):
  cyclic reduction of $\Omega\,h$ and divergence of under-$\lambda$ reduction on $\Omega$.
* `lmcs20.tex` (Section "Counterexample to Normalization", lines 219–257):
  implementation via Werner's $\mathsf{Eq\_rec}$ (`useEqRec = true`) and refutation of Werner's
  normalization conjecture (`not_wernerNormalizationConjecture`).
-/

@[expose] public section

namespace Papers.arxiv_1911_08174

/-! ### Impredicative Connectives `⊥`, `¬ A`, and `⊤` -/

/-- Impredicative absurdity $\bot = \Pi X : \mathsf{Prop}.\,X$. -/
def openBot : Term := .pi propSort (.var 0)

/-- Definitional expansion of `openBot`. -/
theorem openBot_def : openBot = .pi propSort (.var 0) := rfl

/-- Impredicative negation $\neg A = A \to \bot$. -/
def openNeg (A : Term) : Term := arrow A openBot

/-- Definitional expansion of `openNeg`. -/
theorem openNeg_def (A : Term) : openNeg A = arrow A openBot := rfl

/-- Impredicative truth $\top = \neg \bot = \bot \to \bot$. -/
def openTop : Term := openNeg openBot

/-- Definitional expansion of `openTop`. -/
theorem openTop_def : openTop = openNeg openBot := rfl

@[simp, grind =] theorem rename_openBot (ρ : ℕ → ℕ) : openBot.rename ρ = openBot := rfl
@[simp, grind =] theorem wk_openBot : openBot.wk = openBot := rfl
@[simp, grind =] theorem liftN_openBot (k : ℕ) : openBot.liftN k = openBot := rfl
@[simp, grind =] theorem subst_openBot (σ : ℕ → Term) : openBot.subst σ = openBot := rfl
@[simp, grind =] theorem subst0_openBot (u : Term) : openBot.subst0 u = openBot := rfl

@[simp, grind =] theorem rename_openNeg (ρ : ℕ → ℕ) (A : Term) :
    (openNeg A).rename ρ = openNeg (A.rename ρ) := by
  simp only [openNeg_def, rename_arrow, rename_openBot]

@[simp, grind =] theorem wk_openNeg (A : Term) : (openNeg A).wk = openNeg A.wk :=
  rename_openNeg Nat.succ A

@[simp, grind =] theorem liftN_openNeg (k : ℕ) (A : Term) :
    (openNeg A).liftN k = openNeg (A.liftN k) :=
  rename_openNeg (· + k) A

@[simp, grind =] theorem subst_openNeg (σ : ℕ → Term) (A : Term) :
    (openNeg A).subst σ = openNeg (A.subst σ) := by
  simp only [openNeg_def, subst_arrow, subst_openBot]

@[simp, grind =] theorem subst0_openNeg (u A : Term) :
    (openNeg A).subst0 u = openNeg (A.subst0 u) :=
  subst_openNeg (subst0Map u) A

@[simp, grind =] theorem rename_openTop (ρ : ℕ → ℕ) : openTop.rename ρ = openTop := rfl
@[simp, grind =] theorem wk_openTop : openTop.wk = openTop := rfl
@[simp, grind =] theorem liftN_openTop (k : ℕ) : openTop.liftN k = openTop := rfl
@[simp, grind =] theorem subst_openTop (σ : ℕ → Term) : openTop.subst σ = openTop := rfl
@[simp, grind =] theorem subst0_openTop (u : Term) : openTop.subst0 u = openTop := rfl

/-- `openBot` is closed at every binder depth `k`. -/
@[simp] theorem isClosedAt_openBot (k : ℕ) : openBot.IsClosedAt k :=
  ⟨trivial, Nat.zero_lt_succ k⟩

/-- `openBot` is a closed term. -/
@[simp] theorem isClosed_openBot : openBot.IsClosed := isClosedAt_openBot 0

/-- `openNeg A` is closed at depth `k` if and only if `A` is closed at depth `k`. -/
@[simp, grind =] theorem isClosedAt_openNeg_iff (k : ℕ) (A : Term) :
    (openNeg A).IsClosedAt k ↔ A.IsClosedAt k := by
  simp [openNeg_def]

/-- `openNeg A` is closed if and only if `A` is closed. -/
@[simp, grind =] theorem isClosed_openNeg_iff (A : Term) :
    (openNeg A).IsClosed ↔ A.IsClosed := by
  simp [openNeg_def]

/-- `openTop` is closed at every binder depth `k`. -/
@[simp] theorem isClosedAt_openTop (k : ℕ) : openTop.IsClosedAt k :=
  (isClosedAt_openNeg_iff k openBot).mpr (isClosedAt_openBot k)

/-- `openTop` is a closed term. -/
@[simp] theorem isClosed_openTop : openTop.IsClosed := isClosedAt_openTop 0

/-- `openBot` is in `ConvStep` normal form. -/
theorem isNormalForm_convStep_openBot : IsNormalForm ConvStep openBot := by
  rw [openBot_def, isNormalForm_convStep_pi_iff]
  exact ⟨isNormalForm_convStep_sort 0, isNormalForm_convStep_var 0⟩

/-- `openTop` is in `ConvStep` normal form. -/
theorem isNormalForm_convStep_openTop : IsNormalForm ConvStep openTop := by
  rw [openTop_def, openNeg_def, isNormalForm_convStep_arrow_iff]
  exact ⟨isNormalForm_convStep_openBot, isNormalForm_convStep_openBot⟩

/-- Typing of impredicative falsity: `Γ ⊢ openBot : Prop` in every mode, signature, and context. -/
theorem hasType_openBot (mode : ElimMode) (sig : Sig) (Γ : Ctx) :
    HasType mode sig Γ openBot propSort := by
  simpa only [openBot_def, propSort_def, imax_zero] using
    HasType.pi (.sort 0) (.var (ctxLookup_cons_zero propSort Γ))

/-- Typing of impredicative negation: if `Γ ⊢ A : Prop`, then `Γ ⊢ openNeg A : Prop`. -/
theorem hasType_openNeg {mode : ElimMode} {sig : Sig} {Γ : Ctx} {A : Term}
    (hA : HasType mode sig Γ A propSort) : HasType mode sig Γ (openNeg A) propSort :=
  HasType.mkArrow hA (hasType_openBot mode sig Γ)

/-- Typing of impredicative truth: `Γ ⊢ openTop : Prop` in every mode, signature, and context. -/
theorem hasType_openTop (mode : ElimMode) (sig : Sig) (Γ : Ctx) :
    HasType mode sig Γ openTop propSort :=
  hasType_openNeg (hasType_openBot mode sig Γ)

/-! ### Self-Application Combinator `δ`, `ω`, `Ω`, and `Ω h` -/

/-- Parameterized coercion operator selecting primitive `Term.castTm` when `useEqRec = false` and
Werner's `castDerived` when `useEqRec = true`. -/
def castOrDerived (useEqRec : Bool) (A B e x : Term) : Term :=
  if useEqRec then castDerived A B e x else .castTm A B e x

/-- Definitional expansion of `castOrDerived`. -/
theorem castOrDerived_def (useEqRec : Bool) (A B e x : Term) :
    castOrDerived useEqRec A B e x =
      if useEqRec then castDerived A B e x else .castTm A B e x := rfl

@[simp, grind =] theorem castOrDerived_false (A B e x : Term) :
    castOrDerived false A B e x = .castTm A B e x := rfl

@[simp, grind =] theorem castOrDerived_true (A B e x : Term) :
    castOrDerived true A B e x = castDerived A B e x := rfl

@[simp, grind =] theorem rename_castOrDerived (ρ : ℕ → ℕ) (useEqRec : Bool) (A B e x : Term) :
    (castOrDerived useEqRec A B e x).rename ρ =
      castOrDerived useEqRec (A.rename ρ) (B.rename ρ) (e.rename ρ) (x.rename ρ) := by
  cases useEqRec <;> rfl

@[simp, grind =] theorem subst_castOrDerived (σ : ℕ → Term) (useEqRec : Bool) (A B e x : Term) :
    (castOrDerived useEqRec A B e x).subst σ =
      castOrDerived useEqRec (A.subst σ) (B.subst σ) (e.subst σ) (x.subst σ) := by
  cases useEqRec <;> rfl

@[simp, grind =] theorem subst0_castOrDerived (u : Term) (useEqRec : Bool) (A B e x : Term) :
    (castOrDerived useEqRec A B e x).subst0 u =
      castOrDerived useEqRec (A.subst0 u) (B.subst0 u) (e.subst0 u) (x.subst0 u) :=
  subst_castOrDerived (subst0Map u) useEqRec A B e x

@[simp, grind =] theorem isClosedAt_castOrDerived_iff (k : ℕ) (useEqRec : Bool) (A B e x : Term) :
    (castOrDerived useEqRec A B e x).IsClosedAt k ↔
      A.IsClosedAt k ∧ B.IsClosedAt k ∧ e.IsClosedAt k ∧ x.IsClosedAt k := by
  cases useEqRec
  · simp [castOrDerived_def]
  · simp [castOrDerived_def, castDerived_def, and_comm]

/-- Syntactic weak-head contraction of `castOrDerived useEqRec A A e x` to `x`. -/
theorem whStep_castOrDerived_refl (useEqRec : Bool) (A e x : Term) :
    WhStep (castOrDerived useEqRec A A e x) x := by
  cases useEqRec
  · exact .cast_refl A e x
  · exact whStep_castDerived_refl A e x

/-- Self-application combinator $\delta = \lambda z : \bot.\,z\,\top\,z : \top$. -/
def openDelta : Term :=
  .lam openBot (.app (.app (.var 0) openTop) (.var 0))

/-- Definitional expansion of `openDelta`. -/
theorem openDelta_def : openDelta = .lam openBot (.app (.app (.var 0) openTop) (.var 0)) := rfl

/-- Universal proposition-equality hypothesis type
$\forall A\,B : \mathsf{Prop},\,A =_{\mathsf{Prop}} B$. -/
def allPropEqTy : Term :=
  .pi propSort (.pi propSort (.eqTy propSort (.var 1) (.var 0)))

/-- Definitional expansion of `allPropEqTy`. -/
theorem allPropEqTy_def :
    allPropEqTy = .pi propSort (.pi propSort (.eqTy propSort (.var 1) (.var 0))) := rfl

/-- Functional self-application term
$\omega = \lambda h : (\forall A\,B : \mathsf{Prop},\,A = B).\,\lambda A : \mathsf{Prop}.\,
\mathsf{cast}\;\top\;A\;(h\;\top\;A)\;\delta$, using primitive `castTm` when `useEqRec = false` and
Werner's `castDerived` when `useEqRec = true`. -/
def openOmegaFn (useEqRec : Bool := false) : Term :=
  .lam allPropEqTy
    (.lam propSort
      (castOrDerived useEqRec openTop (.var 0) (.app (.app (.var 1) openTop) (.var 0)) openDelta))

/-- Definitional expansion of `openOmegaFn`. -/
theorem openOmegaFn_def (useEqRec : Bool := false) :
    openOmegaFn useEqRec =
      .lam allPropEqTy
        (.lam propSort
          (castOrDerived useEqRec openTop (.var 0)
            (.app (.app (.var 1) openTop) (.var 0)) openDelta)) := rfl

/-- Closed diverging term $\Omega = \lambda h : (\forall A\,B : \mathsf{Prop},\,A = B).\,
\delta\,(\omega\,h)$. -/
def openOmegaTerm (useEqRec : Bool := false) : Term :=
  .lam allPropEqTy (.app openDelta (.app (openOmegaFn useEqRec) (.var 0)))

/-- Definitional expansion of `openOmegaTerm`. -/
theorem openOmegaTerm_def (useEqRec : Bool := false) :
    openOmegaTerm useEqRec =
      .lam allPropEqTy (.app openDelta (.app (openOmegaFn useEqRec) (.var 0))) := rfl

/-- Open application $\Omega\,h = \delta\,(\omega\,h)$, defaulting to `h = .var 0`. -/
def openOmegaApp (useEqRec : Bool := false) (h : Term := .var 0) : Term :=
  .app openDelta (.app (openOmegaFn useEqRec) h)

/-- Definitional expansion of `openOmegaApp`. -/
theorem openOmegaApp_def (useEqRec : Bool := false) (h : Term := .var 0) :
    openOmegaApp useEqRec h = .app openDelta (.app (openOmegaFn useEqRec) h) := rfl

/-! ### Closedness and Invariance Under Renaming and Substitution -/

/-- `openDelta` is closed at every binder depth `k`. -/
@[simp] theorem isClosedAt_openDelta (k : ℕ) : openDelta.IsClosedAt k := by
  simp [openDelta_def]

/-- `openDelta` is a closed term. -/
@[simp] theorem isClosed_openDelta : openDelta.IsClosed := isClosedAt_openDelta 0

@[simp, grind =] theorem rename_openDelta (ρ : ℕ → ℕ) : openDelta.rename ρ = openDelta :=
  isClosed_openDelta.rename_eq ρ
@[simp, grind =] theorem wk_openDelta : openDelta.wk = openDelta := rfl
@[simp, grind =] theorem liftN_openDelta (k : ℕ) : openDelta.liftN k = openDelta :=
  isClosed_openDelta.liftN_eq k
@[simp, grind =] theorem subst_openDelta (σ : ℕ → Term) : openDelta.subst σ = openDelta :=
  isClosed_openDelta.subst_eq σ
@[simp, grind =] theorem subst0_openDelta (u : Term) : openDelta.subst0 u = openDelta :=
  isClosed_openDelta.subst0_eq u

/-- `allPropEqTy` is closed at every binder depth `k`. -/
@[simp] theorem isClosedAt_allPropEqTy (k : ℕ) : allPropEqTy.IsClosedAt k := by
  simp [allPropEqTy_def]

/-- `allPropEqTy` is a closed term. -/
@[simp] theorem isClosed_allPropEqTy : allPropEqTy.IsClosed := isClosedAt_allPropEqTy 0

@[simp, grind =] theorem rename_allPropEqTy (ρ : ℕ → ℕ) : allPropEqTy.rename ρ = allPropEqTy :=
  isClosed_allPropEqTy.rename_eq ρ
@[simp, grind =] theorem wk_allPropEqTy : allPropEqTy.wk = allPropEqTy := rfl
@[simp, grind =] theorem liftN_allPropEqTy (k : ℕ) : allPropEqTy.liftN k = allPropEqTy :=
  isClosed_allPropEqTy.liftN_eq k
@[simp, grind =] theorem subst_allPropEqTy (σ : ℕ → Term) : allPropEqTy.subst σ = allPropEqTy :=
  isClosed_allPropEqTy.subst_eq σ
@[simp, grind =] theorem subst0_allPropEqTy (u : Term) : allPropEqTy.subst0 u = allPropEqTy :=
  isClosed_allPropEqTy.subst0_eq u

/-- `openOmegaFn useEqRec` is closed at every binder depth `k`. -/
@[simp] theorem isClosedAt_openOmegaFn (useEqRec : Bool) (k : ℕ) :
    (openOmegaFn useEqRec).IsClosedAt k := by
  simp [openOmegaFn_def]

/-- `openOmegaFn useEqRec` is a closed term. -/
@[simp] theorem isClosed_openOmegaFn (useEqRec : Bool) : (openOmegaFn useEqRec).IsClosed :=
  isClosedAt_openOmegaFn useEqRec 0

@[simp, grind =] theorem rename_openOmegaFn (ρ : ℕ → ℕ) (useEqRec : Bool) :
    (openOmegaFn useEqRec).rename ρ = openOmegaFn useEqRec :=
  (isClosed_openOmegaFn useEqRec).rename_eq ρ
@[simp, grind =] theorem wk_openOmegaFn (useEqRec : Bool) :
    (openOmegaFn useEqRec).wk = openOmegaFn useEqRec :=
  (isClosed_openOmegaFn useEqRec).wk_eq
@[simp, grind =] theorem liftN_openOmegaFn (k : ℕ) (useEqRec : Bool) :
    (openOmegaFn useEqRec).liftN k = openOmegaFn useEqRec :=
  (isClosed_openOmegaFn useEqRec).liftN_eq k
@[simp, grind =] theorem subst_openOmegaFn (σ : ℕ → Term) (useEqRec : Bool) :
    (openOmegaFn useEqRec).subst σ = openOmegaFn useEqRec :=
  (isClosed_openOmegaFn useEqRec).subst_eq σ
@[simp, grind =] theorem subst0_openOmegaFn (u : Term) (useEqRec : Bool) :
    (openOmegaFn useEqRec).subst0 u = openOmegaFn useEqRec :=
  (isClosed_openOmegaFn useEqRec).subst0_eq u

/-- `openOmegaTerm useEqRec` is closed at every binder depth `k`. -/
@[simp] theorem isClosedAt_openOmegaTerm (useEqRec : Bool) (k : ℕ) :
    (openOmegaTerm useEqRec).IsClosedAt k := by
  simp [openOmegaTerm_def]

/-- `openOmegaTerm useEqRec` is a closed term. -/
@[simp] theorem isClosed_openOmegaTerm (useEqRec : Bool) : (openOmegaTerm useEqRec).IsClosed :=
  isClosedAt_openOmegaTerm useEqRec 0

@[simp, grind =] theorem rename_openOmegaTerm (ρ : ℕ → ℕ) (useEqRec : Bool) :
    (openOmegaTerm useEqRec).rename ρ = openOmegaTerm useEqRec :=
  (isClosed_openOmegaTerm useEqRec).rename_eq ρ
@[simp, grind =] theorem wk_openOmegaTerm (useEqRec : Bool) :
    (openOmegaTerm useEqRec).wk = openOmegaTerm useEqRec :=
  (isClosed_openOmegaTerm useEqRec).wk_eq
@[simp, grind =] theorem liftN_openOmegaTerm (k : ℕ) (useEqRec : Bool) :
    (openOmegaTerm useEqRec).liftN k = openOmegaTerm useEqRec :=
  (isClosed_openOmegaTerm useEqRec).liftN_eq k
@[simp, grind =] theorem subst_openOmegaTerm (σ : ℕ → Term) (useEqRec : Bool) :
    (openOmegaTerm useEqRec).subst σ = openOmegaTerm useEqRec :=
  (isClosed_openOmegaTerm useEqRec).subst_eq σ
@[simp, grind =] theorem subst0_openOmegaTerm (u : Term) (useEqRec : Bool) :
    (openOmegaTerm useEqRec).subst0 u = openOmegaTerm useEqRec :=
  (isClosed_openOmegaTerm useEqRec).subst0_eq u

/-- `openOmegaTerm useEqRec` is `.lam allPropEqTy (openOmegaApp useEqRec (.var 0))`. -/
theorem openOmegaTerm_eq_lam_openOmegaApp (useEqRec : Bool) :
    openOmegaTerm useEqRec = .lam allPropEqTy (openOmegaApp useEqRec (.var 0)) := rfl

/-- Applying `openOmegaTerm useEqRec` to `h` $\beta$-reduces in one `WhStep` to
`openOmegaApp useEqRec h`. -/
theorem whStep_app_openOmegaTerm (useEqRec : Bool) (h : Term) :
    WhStep (.app (openOmegaTerm useEqRec) h) (openOmegaApp useEqRec h) := by
  simpa only [openOmegaTerm_def, openOmegaApp_def, Term.subst0_app, subst0_openDelta,
    subst0_openOmegaFn, Term.subst0_var_zero] using
    WhStep.beta allPropEqTy (.app openDelta (.app (openOmegaFn useEqRec) (.var 0))) h

/-- `openOmegaApp useEqRec h` is closed at depth `k` if and only if `h` is closed at depth `k`. -/
@[simp, grind =] theorem isClosedAt_openOmegaApp_iff (k : ℕ) (useEqRec : Bool) (h : Term) :
    (openOmegaApp useEqRec h).IsClosedAt k ↔ h.IsClosedAt k := by
  simp [openOmegaApp_def]

/-- `openOmegaApp useEqRec h` is closed if and only if `h` is closed. -/
@[simp, grind =] theorem isClosed_openOmegaApp_iff (useEqRec : Bool) (h : Term) :
    (openOmegaApp useEqRec h).IsClosed ↔ h.IsClosed := by
  simp [Term.isClosed_def, openOmegaApp_def]

@[simp, grind =] theorem rename_openOmegaApp (ρ : ℕ → ℕ) (useEqRec : Bool) (h : Term) :
    (openOmegaApp useEqRec h).rename ρ = openOmegaApp useEqRec (h.rename ρ) := by
  simp [openOmegaApp_def]

@[simp, grind =] theorem subst_openOmegaApp (σ : ℕ → Term) (useEqRec : Bool) (h : Term) :
    (openOmegaApp useEqRec h).subst σ = openOmegaApp useEqRec (h.subst σ) := by
  simp [openOmegaApp_def]

@[simp, grind =] theorem subst0_openOmegaApp (u : Term) (useEqRec : Bool) (h : Term) :
    (openOmegaApp useEqRec h).subst0 u = openOmegaApp useEqRec (h.subst0 u) :=
  subst_openOmegaApp (subst0Map u) useEqRec h

/-! ### Typing Derivations for `δ`, `ω`, `Ω`, and `Ω h` -/

/-- Typing of self-application: `Γ ⊢ openDelta : openTop` in every mode, signature, and context. -/
theorem hasType_openDelta (mode : ElimMode) (sig : Sig) (Γ : Ctx) :
    HasType mode sig Γ openDelta openTop := by
  have hBot : HasType mode sig Γ openBot propSort := hasType_openBot mode sig Γ
  have hz : HasType mode sig (openBot :: Γ) (.var 0) openBot := .var rfl
  have hzTop : HasType mode sig (openBot :: Γ) (.app (.var 0) openTop) openTop := by
    simpa only [openBot_def, Term.subst0_var_zero] using
      HasType.app hz (hasType_openTop mode sig (openBot :: Γ))
  have hbody :
      HasType mode sig (openBot :: Γ) (.app (.app (.var 0) openTop) (.var 0)) openBot.wk := by
    simpa only [wk_openBot, openTop_def, openNeg_def] using HasType.app_arrow hzTop hz
  exact HasType.lam_arrow hBot hbody

/-- Typing of the universal proposition-equality hypothesis type: `Γ ⊢ allPropEqTy : Prop` in
every mode, signature, and context. -/
theorem hasType_allPropEqTy (mode : ElimMode) (sig : Sig) (Γ : Ctx) :
    HasType mode sig Γ allPropEqTy propSort := by
  have heq : HasType mode sig (propSort :: propSort :: Γ) (.eqTy propSort (.var 1) (.var 0))
      propSort :=
    .eqTy (.sort 0) (.var rfl) (.var rfl)
  exact .pi (.sort 0) (.pi (.sort 0) heq)

/-- Typing of `openOmegaFn useEqRec` in any eliminator mode supporting the selected coercion:
`Γ ⊢ openOmegaFn useEqRec : openNeg allPropEqTy`. -/
theorem hasType_openOmegaFn {mode : ElimMode} {sig : Sig} {Γ : Ctx} {useEqRec : Bool}
    (hm : if useEqRec then mode.AllowsEqRec else mode.AllowsCast) :
    HasType mode sig Γ (openOmegaFn useEqRec) (openNeg allPropEqTy) := by
  let Γ' : Ctx := propSort :: allPropEqTy :: Γ
  have hh : HasType mode sig Γ' (.var 1) allPropEqTy := .var rfl
  have hA : HasType mode sig Γ' (.var 0) propSort := .var rfl
  have hTop : HasType mode sig Γ' openTop propSort := hasType_openTop mode sig Γ'
  have hhTop : HasType mode sig Γ' (.app (.var 1) openTop)
      (.pi propSort (.eqTy propSort openTop (.var 0))) := by
    simpa [allPropEqTy_def, Term.subst0_def] using HasType.app hh hTop
  have he : HasType mode sig Γ' (.app (.app (.var 1) openTop) (.var 0))
      (.eqTy propSort openTop (.var 0)) := by
    simpa only [Term.subst0_eqTy, Term.subst0_propSort, subst0_openTop, Term.subst0_var_zero] using
      HasType.app hhTop hA
  have hDelta : HasType mode sig Γ' openDelta openTop := hasType_openDelta mode sig Γ'
  have hcast : HasType mode sig Γ'
      (castOrDerived useEqRec openTop (.var 0) (.app (.app (.var 1) openTop) (.var 0)) openDelta)
      (.var 0) := by
    cases useEqRec
    · exact .castTm hm hTop hA he hDelta
    · exact HasType.castDerived hm hTop hA he hDelta
  have hlamA : HasType mode sig (allPropEqTy :: Γ)
      (.lam propSort
        (castOrDerived useEqRec openTop (.var 0) (.app (.app (.var 1) openTop) (.var 0)) openDelta))
      openBot.wk := by
    rw [wk_openBot, openBot_def]
    exact HasType.lam (.sort 0) hcast
  exact HasType.lam_arrow (hasType_allPropEqTy mode sig Γ) hlamA

/-- Typing of `openOmegaFn false` in `ElimMode.castOnly`. -/
theorem hasType_openOmegaFn_castOnly (sig : Sig) (Γ : Ctx) :
    HasType .castOnly sig Γ (openOmegaFn false) (openNeg allPropEqTy) :=
  hasType_openOmegaFn trivial

/-- Typing of `openOmegaFn true` in Werner's `ElimMode.wernerEqRec`. -/
theorem hasType_openOmegaFn_wernerEqRec (sig : Sig) (Γ : Ctx) :
    HasType .wernerEqRec sig Γ (openOmegaFn true) (openNeg allPropEqTy) :=
  hasType_openOmegaFn trivial

/-- Typing of the closed term `openOmegaTerm useEqRec` in any eliminator mode supporting the
selected coercion: `Γ ⊢ openOmegaTerm useEqRec : openNeg allPropEqTy`. -/
theorem hasType_openOmegaTerm {mode : ElimMode} {sig : Sig} {Γ : Ctx} {useEqRec : Bool}
    (hm : if useEqRec then mode.AllowsEqRec else mode.AllowsCast) :
    HasType mode sig Γ (openOmegaTerm useEqRec) (openNeg allPropEqTy) := by
  have hωh : HasType mode sig (allPropEqTy :: Γ) (.app (openOmegaFn useEqRec) (.var 0)) openBot :=
    HasType.app_arrow (hasType_openOmegaFn hm) (.var rfl)
  have hbody : HasType mode sig (allPropEqTy :: Γ)
      (.app openDelta (.app (openOmegaFn useEqRec) (.var 0))) openBot.wk := by
    simpa only [wk_openBot, openTop_def, openNeg_def] using
      HasType.app_arrow (hasType_openDelta mode sig (allPropEqTy :: Γ)) hωh
  exact HasType.lam_arrow (hasType_allPropEqTy mode sig Γ) hbody

/-- Typing of closed `openOmegaTerm false` in `ElimMode.castOnly`. -/
theorem hasType_openOmegaTerm_castOnly (sig : Sig) (Γ : Ctx) :
    HasType .castOnly sig Γ (openOmegaTerm false) (openNeg allPropEqTy) :=
  hasType_openOmegaTerm trivial

/-- Typing of closed `openOmegaTerm true` in Werner's `ElimMode.wernerEqRec`. -/
theorem hasType_openOmegaTerm_wernerEqRec (sig : Sig) (Γ : Ctx) :
    HasType .wernerEqRec sig Γ (openOmegaTerm true) (openNeg allPropEqTy) :=
  hasType_openOmegaTerm trivial

/-- The singleton typing context `[allPropEqTy]` is well-formed in every mode and signature. -/
theorem ctxWF_singleton_allPropEqTy (mode : ElimMode) (sig : Sig) :
    CtxWF mode sig [allPropEqTy] :=
  .cons .nil (hasType_allPropEqTy mode sig [])

/-- Typing of `openOmegaApp useEqRec h` whenever `Γ ⊢ h : allPropEqTy`. -/
theorem hasType_openOmegaApp {mode : ElimMode} {sig : Sig} {Γ : Ctx} {useEqRec : Bool} {h : Term}
    (hm : if useEqRec then mode.AllowsEqRec else mode.AllowsCast)
    (hh : HasType mode sig Γ h allPropEqTy) :
    HasType mode sig Γ (openOmegaApp useEqRec h) openBot := by
  have hωh : HasType mode sig Γ (.app (openOmegaFn useEqRec) h) openBot :=
    HasType.app_arrow (hasType_openOmegaFn hm) hh
  simpa only [openOmegaApp_def, openTop_def, openNeg_def] using
    HasType.app_arrow (hasType_openDelta mode sig Γ) hωh

/-- Typing of `openOmegaApp false (.var 0)` in `ElimMode.castOnly` and context `[allPropEqTy]`. -/
theorem hasType_openOmegaApp_castOnly (sig : Sig) :
    HasType .castOnly sig [allPropEqTy] (openOmegaApp false (.var 0)) openBot :=
  hasType_openOmegaApp trivial (.var rfl)

/-- Typing of `openOmegaApp true (.var 0)` in Werner's `ElimMode.wernerEqRec` and context
`[allPropEqTy]`. -/
theorem hasType_openOmegaApp_wernerEqRec (sig : Sig) :
    HasType .wernerEqRec sig [allPropEqTy] (openOmegaApp true (.var 0)) openBot :=
  hasType_openOmegaApp trivial (.var rfl)

/-! ### Exact Weak-Head and Under-Lambda Reduction Cycles -/

/-- Step 1 of the weak-head reduction cycle: $\Omega\,h = \delta\,(\omega\,h) \rhd_{\mathrm{wh}}
\omega\,h\,\top\,(\omega\,h)$. -/
theorem whStep_openOmegaApp_step1 (useEqRec : Bool) (h : Term) :
    WhStep (openOmegaApp useEqRec h)
      (.app (.app (.app (openOmegaFn useEqRec) h) openTop) (.app (openOmegaFn useEqRec) h)) := by
  simpa only [openOmegaApp_def, openDelta_def, Term.subst0_app, Term.subst0_var_zero,
    subst0_openTop] using
    WhStep.beta openBot (.app (.app (.var 0) openTop) (.var 0)) (.app (openOmegaFn useEqRec) h)

/-- Step 2 of the weak-head reduction cycle: $\omega\,h\,\top\,(\omega\,h) \rhd_{\mathrm{wh}}
(\lambda A:\mathsf{Prop}.\,\mathsf{cast}\;\top\;A\;(h\;\top\;A)\;\delta)\;\top\;(\omega\,h)$. -/
theorem whStep_openOmegaApp_step2 (useEqRec : Bool) (h : Term) :
    WhStep (.app (.app (.app (openOmegaFn useEqRec) h) openTop) (.app (openOmegaFn useEqRec) h))
      (.app (.app (.lam propSort
        (castOrDerived useEqRec openTop (.var 0) (.app (.app h.wk openTop) (.var 0)) openDelta))
          openTop) (.app (openOmegaFn useEqRec) h)) := by
  have hβ : WhStep (.app (openOmegaFn useEqRec) h)
      (.lam propSort
        (castOrDerived useEqRec openTop (.var 0)
          (.app (.app h.wk openTop) (.var 0)) openDelta)) := by
    simpa [openOmegaFn_def, Term.subst0_def] using
      WhStep.beta allPropEqTy
        (.lam propSort
          (castOrDerived useEqRec openTop (.var 0)
            (.app (.app (.var 1) openTop) (.var 0)) openDelta)) h
  exact .app_fn _ (.app_fn _ hβ)

/-- Step 3 of the weak-head reduction cycle:
$(\lambda A:\mathsf{Prop}.\,\mathsf{cast}\;\top\;A\;(h\;\top\;A)\;\delta)\;\top\;(\omega\,h)
\rhd_{\mathrm{wh}} \mathsf{cast}\;\top\;\top\;(h\;\top\;\top)\;\delta\;(\omega\,h)$. -/
theorem whStep_openOmegaApp_step3 (useEqRec : Bool) (h : Term) :
    WhStep (.app (.app (.lam propSort
        (castOrDerived useEqRec openTop (.var 0) (.app (.app h.wk openTop) (.var 0)) openDelta))
          openTop) (.app (openOmegaFn useEqRec) h))
      (.app (castOrDerived useEqRec openTop openTop (.app (.app h openTop) openTop) openDelta)
        (.app (openOmegaFn useEqRec) h)) := by
  have hβ : WhStep
      (.app (.lam propSort
        (castOrDerived useEqRec openTop (.var 0) (.app (.app h.wk openTop) (.var 0)) openDelta))
          openTop)
      (castOrDerived useEqRec openTop openTop (.app (.app h openTop) openTop) openDelta) := by
    simpa only [subst0_castOrDerived, subst0_openTop, Term.subst0_var_zero, Term.subst0_app,
      Term.subst0_wk, subst0_openDelta] using
      WhStep.beta propSort
        (castOrDerived useEqRec openTop (.var 0) (.app (.app h.wk openTop) (.var 0)) openDelta)
        openTop
  exact .app_fn _ hβ

/-- Step 4 of the weak-head reduction cycle:
$\mathsf{cast}\;\top\;\top\;(h\;\top\;\top)\;\delta\;(\omega\,h) \rhd_{\mathrm{wh}}
\delta\,(\omega\,h) = \Omega\,h$. -/
theorem whStep_openOmegaApp_step4 (useEqRec : Bool) (h : Term) :
    WhStep
      (.app (castOrDerived useEqRec openTop openTop (.app (.app h openTop) openTop) openDelta)
        (.app (openOmegaFn useEqRec) h))
      (openOmegaApp useEqRec h) :=
  .app_fn _ (whStep_castOrDerived_refl useEqRec openTop (.app (.app h openTop) openTop) openDelta)

/-- `openOmegaApp useEqRec h` reduces to itself in a nonempty 4-step `WhStep` cycle for every
`useEqRec : Bool` and every term `h`. -/
theorem whStep_cycle_openOmegaApp (useEqRec : Bool) (h : Term) :
    Relation.TransGen WhStep (openOmegaApp useEqRec h) (openOmegaApp useEqRec h) :=
  (((Relation.TransGen.single (whStep_openOmegaApp_step1 useEqRec h)).tail
    (whStep_openOmegaApp_step2 useEqRec h)).tail
    (whStep_openOmegaApp_step3 useEqRec h)).tail
    (whStep_openOmegaApp_step4 useEqRec h)

/-- `openOmegaApp useEqRec h` reduces to itself in a nonempty `ConvWhStep` cycle. -/
theorem convWhStep_cycle_openOmegaApp (useEqRec : Bool) (h : Term) :
    Relation.TransGen ConvWhStep (openOmegaApp useEqRec h) (openOmegaApp useEqRec h) :=
  WhStep.transGen_to_convWhStep (whStep_cycle_openOmegaApp useEqRec h)

/-- `openOmegaApp useEqRec h` reduces to itself in a nonempty `SynStep` cycle. -/
theorem synStep_cycle_openOmegaApp (useEqRec : Bool) (h : Term) :
    Relation.TransGen SynStep (openOmegaApp useEqRec h) (openOmegaApp useEqRec h) :=
  WhStep.transGen_to_synStep (whStep_cycle_openOmegaApp useEqRec h)

/-- `openOmegaApp useEqRec h` reduces to itself in a nonempty `ConvStep` cycle. -/
theorem convStep_cycle_openOmegaApp (useEqRec : Bool) (h : Term) :
    Relation.TransGen ConvStep (openOmegaApp useEqRec h) (openOmegaApp useEqRec h) :=
  WhStep.transGen_to_convStep (whStep_cycle_openOmegaApp useEqRec h)

private theorem transGen_synStep_lam_body (A : Term) {t u : Term}
    (h : Relation.TransGen SynStep t u) : Relation.TransGen SynStep (.lam A t) (.lam A u) := by
  induction h with
  | single hs => exact .single (.lam_body A hs)
  | tail _ hs ih => exact ih.tail (.lam_body A hs)

/-- Under-$\lambda$ reduction of the closed term `openOmegaTerm useEqRec` cycles back to itself in
`SynStep`. -/
theorem synStep_cycle_openOmegaTerm (useEqRec : Bool) :
    Relation.TransGen SynStep (openOmegaTerm useEqRec) (openOmegaTerm useEqRec) :=
  transGen_synStep_lam_body allPropEqTy (synStep_cycle_openOmegaApp useEqRec (.var 0))

/-- Under-$\lambda$ reduction of the closed term `openOmegaTerm useEqRec` cycles back to itself in
`ConvStep`. -/
theorem convStep_cycle_openOmegaTerm (useEqRec : Bool) :
    Relation.TransGen ConvStep (openOmegaTerm useEqRec) (openOmegaTerm useEqRec) :=
  SynStep.transGen_to_convStep (synStep_cycle_openOmegaTerm useEqRec)

/-! ### One-Step Non-Normalizability of `Ω h` and `Ω` -/

/-- `openOmegaApp useEqRec h` is never in syntactic weak head normal form. -/
theorem not_isWHNF_openOmegaApp (useEqRec : Bool) (h : Term) :
    ¬ IsWHNF (openOmegaApp useEqRec h) :=
  not_isWHNF_of_whStep (whStep_openOmegaApp_step1 useEqRec h)

/-- `openOmegaApp useEqRec h` is never in conversion-based weak head normal form. -/
theorem not_isConvWHNF_openOmegaApp (useEqRec : Bool) (h : Term) :
    ¬ IsConvWHNF (openOmegaApp useEqRec h) :=
  not_isConvWHNF_of_whStep (whStep_openOmegaApp_step1 useEqRec h)

/-- `openOmegaApp useEqRec h` is never in `SynStep` normal form. -/
theorem not_isNormalForm_synStep_openOmegaApp (useEqRec : Bool) (h : Term) :
    ¬ IsNormalForm SynStep (openOmegaApp useEqRec h) :=
  not_isNormalForm_synStep_of_whStep (whStep_openOmegaApp_step1 useEqRec h)

/-- `openOmegaApp useEqRec h` is never in `ConvStep` normal form. -/
theorem not_isNormalForm_convStep_openOmegaApp (useEqRec : Bool) (h : Term) :
    ¬ IsNormalForm ConvStep (openOmegaApp useEqRec h) :=
  not_isNormalForm_convStep_of_whStep (whStep_openOmegaApp_step1 useEqRec h)

/-- Closed `openOmegaTerm useEqRec` is never in `SynStep` normal form. -/
theorem not_isNormalForm_synStep_openOmegaTerm (useEqRec : Bool) :
    ¬ IsNormalForm SynStep (openOmegaTerm useEqRec) := fun hn ↦
  hn _ (.lam_body allPropEqTy (whStep_openOmegaApp_step1 useEqRec (.var 0)).to_synStep)

/-- Closed `openOmegaTerm useEqRec` is never in `ConvStep` normal form. -/
theorem not_isNormalForm_convStep_openOmegaTerm (useEqRec : Bool) :
    ¬ IsNormalForm ConvStep (openOmegaTerm useEqRec) := fun hn ↦
  hn _ (.lam_body allPropEqTy (whStep_openOmegaApp_step1 useEqRec (.var 0)).to_convStep)

/-! ### Closed `ConvStep` Orbit Invariant and Complete Non-Normalizability -/

private theorem isNormalForm_convStep_allPropEqTy :
    IsNormalForm ConvStep allPropEqTy := by
  intro u hs
  cases hs with
  | pi_dom _ hs => exact not_convStep_sort 0 _ hs
  | pi_cod _ hs =>
    cases hs with
    | pi_dom _ hs => exact not_convStep_sort 0 _ hs
    | pi_cod _ hs =>
      cases hs with
      | eqTy_ty _ _ hs => exact not_convStep_sort 0 _ hs
      | eqTy_lhs _ _ hs => exact not_convStep_var 1 _ hs
      | eqTy_rhs _ _ hs => exact not_convStep_var 0 _ hs

private theorem isNormalForm_convStep_openDelta :
    IsNormalForm ConvStep openDelta := by
  rw [openDelta_def, isNormalForm_convStep_lam_iff]
  refine ⟨isNormalForm_convStep_openBot, ?_⟩
  refine isNormalForm_convStep_app_of_not_lam ?_ ?_ (isNormalForm_convStep_var 0)
  · intro A b h; cases h
  · exact isNormalForm_convStep_app_of_not_lam (fun A b h ↦ by cases h)
      (isNormalForm_convStep_var 0) isNormalForm_convStep_openTop

private theorem not_conv_openTop_var (i : ℕ) : ¬ Conv openTop (.var i) := by
  intro h
  rcases conv_iff_join_convStep.mp h with ⟨_, hw₁, hw₂⟩
  rw [← eq_of_isNormalForm_of_reflTransGen (isNormalForm_convStep_var i) hw₂] at hw₁
  rcases reflTransGen_convStep_pi_inv hw₁ with ⟨_, _, heq, _⟩
  cases heq

private theorem isNormalForm_convStep_omegaInnerBody (useEqRec : Bool) :
    IsNormalForm ConvStep
      (castOrDerived useEqRec openTop (.var 0)
        (.app (.app (.var 1) openTop) (.var 0)) openDelta) := by
  have he : IsNormalForm ConvStep (.app (.app (.var 1) openTop) (.var 0)) :=
    isNormalForm_convStep_app_of_not_lam (fun A b h ↦ by cases h)
      (isNormalForm_convStep_app_of_not_lam (fun A b h ↦ by cases h)
        (isNormalForm_convStep_var 1) isNormalForm_convStep_openTop)
      (isNormalForm_convStep_var 0)
  intro u hs
  cases useEqRec
  · cases hs with
    | cast_conv _ _ hc => exact not_conv_openTop_var 0 hc
    | castTm_src _ _ _ hs => exact isNormalForm_convStep_openTop _ hs
    | castTm_dst _ _ _ hs => exact not_convStep_var 0 _ hs
    | castTm_eq _ _ _ hs => exact he _ hs
    | castTm_arg _ _ _ hs => exact isNormalForm_convStep_openDelta _ hs
  · cases hs with
    | eqRec_conv _ _ _ _ hc => exact not_conv_openTop_var 0 hc
    | eqRec_ty _ _ _ _ _ hs => exact not_convStep_sort 0 _ hs
    | eqRec_motive _ _ _ _ _ hs =>
      exact (isNormalForm_convStep_lam_iff.mpr
        ⟨isNormalForm_convStep_sort 0, isNormalForm_convStep_var 0⟩) _ hs
    | eqRec_lhs _ _ _ _ _ hs => exact isNormalForm_convStep_openTop _ hs
    | eqRec_rhs _ _ _ _ _ hs => exact not_convStep_var 0 _ hs
    | eqRec_base _ _ _ _ _ hs => exact isNormalForm_convStep_openDelta _ hs
    | eqRec_eq _ _ _ _ _ hs => exact he _ hs

private theorem isNormalForm_convStep_omegaRightOne (useEqRec : Bool) :
    IsNormalForm ConvStep
      (.lam propSort
        (castOrDerived useEqRec openTop (.var 0)
          (.app (.app (.var 1) openTop) (.var 0)) openDelta)) :=
  isNormalForm_convStep_lam_iff.mpr
    ⟨isNormalForm_convStep_sort 0, isNormalForm_convStep_omegaInnerBody useEqRec⟩

private theorem isNormalForm_convStep_openOmegaFn (useEqRec : Bool) :
    IsNormalForm ConvStep (openOmegaFn useEqRec) :=
  isNormalForm_convStep_lam_iff.mpr
    ⟨isNormalForm_convStep_allPropEqTy, isNormalForm_convStep_omegaRightOne useEqRec⟩

private def OmegaRight (useEqRec : Bool) (R : Term) : Prop :=
  R = .app (openOmegaFn useEqRec) (.var 0) ∨
    R = .lam propSort
      (castOrDerived useEqRec openTop (.var 0) (.app (.app (.var 1) openTop) (.var 0)) openDelta)

private def OmegaLeft (useEqRec : Bool) (L : Term) : Prop :=
  L = openDelta ∨
    L = .app (.app (openOmegaFn useEqRec) (.var 0)) openTop ∨
    L = .app (.lam propSort
      (castOrDerived useEqRec openTop (.var 0) (.app (.app (.var 1) openTop) (.var 0)) openDelta))
      openTop ∨
    L = castOrDerived useEqRec openTop openTop (.app (.app (.var 0) openTop) openTop) openDelta

private def InOmegaOrbit (useEqRec : Bool) (t : Term) : Prop :=
  ∃ L R, OmegaLeft useEqRec L ∧ OmegaRight useEqRec R ∧ t = .app L R

private theorem inOmegaOrbit_openOmegaApp (useEqRec : Bool) :
    InOmegaOrbit useEqRec (openOmegaApp useEqRec (.var 0)) :=
  ⟨openDelta, .app (openOmegaFn useEqRec) (.var 0), Or.inl rfl, Or.inl rfl, rfl⟩

private theorem omegaLeft_whStep_app {useEqRec : Bool} {L : Term} (hL : OmegaLeft useEqRec L)
    (R : Term) : ∃ u, WhStep (.app L R) u := by
  rw [OmegaLeft] at hL
  rcases hL with rfl | rfl | rfl | rfl
  · exact ⟨_, WhStep.beta openBot (.app (.app (.var 0) openTop) (.var 0)) R⟩
  · have hβ : WhStep (.app (openOmegaFn useEqRec) (.var 0))
        (.lam propSort
          (castOrDerived useEqRec openTop (.var 0)
            (.app (.app (.var 1) openTop) (.var 0)) openDelta)) := by
      simpa [openOmegaFn_def, Term.subst0_def] using
        WhStep.beta allPropEqTy
          (.lam propSort
            (castOrDerived useEqRec openTop (.var 0)
              (.app (.app (.var 1) openTop) (.var 0)) openDelta)) (.var 0)
    exact ⟨_, .app_fn R (.app_fn openTop hβ)⟩
  · have hβ : WhStep
        (.app (.lam propSort
          (castOrDerived useEqRec openTop (.var 0)
            (.app (.app (.var 1) openTop) (.var 0)) openDelta)) openTop)
        (castOrDerived useEqRec openTop openTop
          (.app (.app (.var 0) openTop) openTop) openDelta) := by
      simpa only [subst0_castOrDerived, subst0_openTop, Term.subst0_var_zero, Term.subst0_app,
        Term.subst0_var_succ, subst0_openDelta] using
        WhStep.beta propSort
          (castOrDerived useEqRec openTop (.var 0)
            (.app (.app (.var 1) openTop) (.var 0)) openDelta) openTop
    exact ⟨_, .app_fn R hβ⟩
  · exact ⟨_, .app_fn R
      (whStep_castOrDerived_refl useEqRec openTop (.app (.app (.var 0) openTop) openTop) openDelta)⟩

private theorem convStep_omegaRight {useEqRec : Bool} {R R' : Term} (hR : OmegaRight useEqRec R)
    (hs : ConvStep R R') : OmegaRight useEqRec R' := by
  rw [OmegaRight] at hR ⊢
  rcases hR with rfl | rfl
  · rcases convStep_app_iff.mp hs with ⟨A, b, hlam, rfl⟩ | ⟨f', hsf, _⟩ | ⟨a', hsa, _⟩
    · rw [openOmegaFn_def useEqRec] at hlam
      cases hlam
      exact Or.inr (by simp [Term.subst0_def])
    · exact False.elim (isNormalForm_convStep_openOmegaFn useEqRec f' hsf)
    · exact False.elim (not_convStep_var 0 a' hsa)
  · exact False.elim (isNormalForm_convStep_omegaRightOne useEqRec R' hs)

private theorem convStep_omegaLeft {useEqRec : Bool} {L L' : Term} (hL : OmegaLeft useEqRec L)
    (hs : ConvStep L L') : OmegaLeft useEqRec L' := by
  rw [OmegaLeft] at hL ⊢
  rcases hL with rfl | rfl | rfl | rfl
  · exact False.elim (isNormalForm_convStep_openDelta L' hs)
  · rcases convStep_app_iff.mp hs with ⟨_, _, hlam, _⟩ | ⟨f', hsf, rfl⟩ | ⟨a', hsa, _⟩
    · cases hlam
    · rcases convStep_omegaRight (useEqRec := useEqRec) (Or.inl rfl) hsf with h | h
      · exact Or.inr (Or.inl (congrArg (fun (x : Term) ↦ Term.app x openTop) h))
      · exact Or.inr (Or.inr (Or.inl (congrArg (fun (x : Term) ↦ Term.app x openTop) h)))
    · exact False.elim (isNormalForm_convStep_openTop a' hsa)
  · rcases convStep_app_iff.mp hs with ⟨A, b, hlam, rfl⟩ | ⟨f', hsf, _⟩ | ⟨a', hsa, _⟩
    · cases hlam
      exact Or.inr (Or.inr (Or.inr (by
        simp only [subst0_castOrDerived, subst0_openTop, Term.subst0_var_zero, Term.subst0_app,
          Term.subst0_var_succ, subst0_openDelta])))
    · exact False.elim (isNormalForm_convStep_omegaRightOne useEqRec f' hsf)
    · exact False.elim (isNormalForm_convStep_openTop a' hsa)
  · have he : IsNormalForm ConvStep (.app (.app (.var 0) openTop) openTop) :=
      isNormalForm_convStep_app_of_not_lam (fun A b h ↦ by cases h)
        (isNormalForm_convStep_app_of_not_lam (fun A b h ↦ by cases h)
          (isNormalForm_convStep_var 0) isNormalForm_convStep_openTop)
        isNormalForm_convStep_openTop
    cases useEqRec
    · cases hs with
      | cast_conv _ _ _ => exact Or.inl rfl
      | castTm_src _ _ _ hs => exact False.elim (isNormalForm_convStep_openTop _ hs)
      | castTm_dst _ _ _ hs => exact False.elim (isNormalForm_convStep_openTop _ hs)
      | castTm_eq _ _ _ hs => exact False.elim (he _ hs)
      | castTm_arg _ _ _ hs => exact False.elim (isNormalForm_convStep_openDelta _ hs)
    · cases hs with
      | eqRec_conv _ _ _ _ _ => exact Or.inl rfl
      | eqRec_ty _ _ _ _ _ hs => exact False.elim (not_convStep_sort 0 _ hs)
      | eqRec_motive _ _ _ _ _ hs =>
        exact False.elim ((isNormalForm_convStep_lam_iff.mpr
          ⟨isNormalForm_convStep_sort 0, isNormalForm_convStep_var 0⟩) _ hs)
      | eqRec_lhs _ _ _ _ _ hs => exact False.elim (isNormalForm_convStep_openTop _ hs)
      | eqRec_rhs _ _ _ _ _ hs => exact False.elim (isNormalForm_convStep_openTop _ hs)
      | eqRec_base _ _ _ _ _ hs => exact False.elim (isNormalForm_convStep_openDelta _ hs)
      | eqRec_eq _ _ _ _ _ hs => exact False.elim (he _ hs)

private theorem convStep_inOmegaOrbit {useEqRec : Bool} {t u : Term} (ht : InOmegaOrbit useEqRec t)
    (hs : ConvStep t u) : InOmegaOrbit useEqRec u := by
  rcases ht with ⟨L, R, hL, hR, rfl⟩
  rcases convStep_app_iff.mp hs with ⟨A, b, hlam, rfl⟩ | ⟨L', hsL, rfl⟩ | ⟨R', hsR, rfl⟩
  · rw [OmegaLeft] at hL
    rcases hL with rfl | rfl | rfl | rfl
    · rw [openDelta_def] at hlam
      cases hlam
      have hsub :
          (Term.app (Term.app (.var 0) openTop) (.var 0)).subst0 R =
            Term.app (Term.app R openTop) R := by
        simp only [Term.subst0_app, Term.subst0_var_zero, subst0_openTop]
      rw [hsub]
      rw [OmegaRight] at hR
      rcases hR with rfl | rfl
      · exact ⟨_, _, Or.inr (Or.inl rfl), Or.inl rfl, rfl⟩
      · exact ⟨_, _, Or.inr (Or.inr (Or.inl rfl)), Or.inr rfl, rfl⟩
    · cases hlam
    · cases hlam
    · cases useEqRec <;> cases hlam
  · exact ⟨L', R, convStep_omegaLeft hL hsL, hR, rfl⟩
  · exact ⟨L, R', hL, convStep_omegaRight hR hsR, rfl⟩

private theorem reflTransGen_convStep_inOmegaOrbit {useEqRec : Bool} {t u : Term}
    (ht : InOmegaOrbit useEqRec t) (h : Relation.ReflTransGen ConvStep t u) :
    InOmegaOrbit useEqRec u := by
  induction h with
  | refl => exact ht
  | tail _ hs ih => exact convStep_inOmegaOrbit ih hs

/-- `openOmegaApp useEqRec (.var 0)` admits no syntactic weak head normal form (`WhStep`). -/
theorem no_whStep_normalForm_openOmegaApp (useEqRec : Bool) :
    ¬ ∃ u, HasNormalForm WhStep (openOmegaApp useEqRec (.var 0)) u := by
  rintro ⟨u, hred, hnf⟩
  rcases reflTransGen_convStep_inOmegaOrbit (inOmegaOrbit_openOmegaApp useEqRec)
    (WhStep.reflTransGen_to_convStep hred) with ⟨L, R, hL, _, rfl⟩
  rcases omegaLeft_whStep_app hL R with ⟨v, hv⟩
  exact hnf v hv

/-- `openOmegaApp useEqRec (.var 0)` admits no conversion-based weak head normal form
(`ConvWhStep`). -/
theorem no_convWhStep_normalForm_openOmegaApp (useEqRec : Bool) :
    ¬ ∃ u, HasNormalForm ConvWhStep (openOmegaApp useEqRec (.var 0)) u := by
  rintro ⟨u, hred, hnf⟩
  rcases reflTransGen_convStep_inOmegaOrbit (inOmegaOrbit_openOmegaApp useEqRec)
    (ConvWhStep.reflTransGen_to_convStep hred) with ⟨L, R, hL, _, rfl⟩
  rcases omegaLeft_whStep_app hL R with ⟨v, hv⟩
  exact hnf v hv.to_convWhStep

/-- `openOmegaApp useEqRec (.var 0)` admits no full contextual syntactic normal form (`SynStep`). -/
theorem no_synStep_normalForm_openOmegaApp (useEqRec : Bool) :
    ¬ ∃ u, HasNormalForm SynStep (openOmegaApp useEqRec (.var 0)) u := by
  rintro ⟨u, hred, hnf⟩
  rcases reflTransGen_convStep_inOmegaOrbit (inOmegaOrbit_openOmegaApp useEqRec)
    (SynStep.reflTransGen_to_convStep hred) with ⟨L, R, hL, _, rfl⟩
  rcases omegaLeft_whStep_app hL R with ⟨v, hv⟩
  exact hnf v hv.to_synStep

/-- `openOmegaApp useEqRec (.var 0)` admits no conversion-based normal form (`ConvStep`). -/
theorem no_convStep_normalForm_openOmegaApp (useEqRec : Bool) :
    ¬ ∃ u, HasNormalForm ConvStep (openOmegaApp useEqRec (.var 0)) u := by
  rintro ⟨u, hred, hnf⟩
  rcases reflTransGen_convStep_inOmegaOrbit (inOmegaOrbit_openOmegaApp useEqRec) hred with
    ⟨L, R, hL, _, rfl⟩
  rcases omegaLeft_whStep_app hL R with ⟨v, hv⟩
  exact hnf v hv.to_convStep

/-- Closed `openOmegaTerm useEqRec` admits no full contextual syntactic normal form (`SynStep`). -/
theorem no_synStep_normalForm_openOmegaTerm (useEqRec : Bool) :
    ¬ ∃ u, HasNormalForm SynStep (openOmegaTerm useEqRec) u := by
  rintro ⟨u, hred, hnf⟩
  have hconv : Relation.ReflTransGen ConvStep
      (.lam allPropEqTy (openOmegaApp useEqRec (.var 0))) u := by
    rw [← openOmegaTerm_eq_lam_openOmegaApp]
    exact SynStep.reflTransGen_to_convStep hred
  rcases reflTransGen_convStep_lam_inv hconv with ⟨A', b', rfl, _, hb'⟩
  rcases reflTransGen_convStep_inOmegaOrbit (inOmegaOrbit_openOmegaApp useEqRec) hb' with
    ⟨L, R, hL, _, rfl⟩
  rcases omegaLeft_whStep_app hL R with ⟨v, hv⟩
  exact hnf (.lam A' v) (.lam_body A' hv.to_synStep)

/-- Closed `openOmegaTerm useEqRec` admits no conversion-based normal form (`ConvStep`). -/
theorem no_convStep_normalForm_openOmegaTerm (useEqRec : Bool) :
    ¬ ∃ u, HasNormalForm ConvStep (openOmegaTerm useEqRec) u := by
  rintro ⟨u, hred, hnf⟩
  have hconv : Relation.ReflTransGen ConvStep
      (.lam allPropEqTy (openOmegaApp useEqRec (.var 0))) u := by
    rw [← openOmegaTerm_eq_lam_openOmegaApp]
    exact hred
  rcases reflTransGen_convStep_lam_inv hconv with ⟨A', b', rfl, _, hb'⟩
  rcases reflTransGen_convStep_inOmegaOrbit (inOmegaOrbit_openOmegaApp useEqRec) hb' with
    ⟨L, R, hL, _, rfl⟩
  rcases omegaLeft_whStep_app hL R with ⟨v, hv⟩
  exact hnf (.lam A' v) (.lam_body A' hv.to_convStep)

/-! ### Direct Refutation of Werner's Normalization Conjecture -/

/-- Direct refutation of Werner's normalization conjecture (`WernerNormalizationConjecture`,
Conjecture 3.14 of Werner 2008) using the well-typed open counterexample
`openOmegaApp true (.var 0) : openBot` in the well-formed context `[allPropEqTy]`. -/
theorem not_wernerNormalizationConjecture : ¬ WernerNormalizationConjecture := fun h ↦
  no_convStep_normalForm_openOmegaApp true
    (h [allPropEqTy] (openOmegaApp true (.var 0)) openBot
      (ctxWF_singleton_allPropEqTy .wernerEqRec []) (hasType_openOmegaApp_wernerEqRec []))

/-- Alternative direct refutation of `WernerNormalizationConjecture` using the closed well-typed
term `openOmegaTerm true : openNeg allPropEqTy` in the empty context `[]`. -/
theorem not_wernerNormalizationConjecture_of_closed : ¬ WernerNormalizationConjecture := fun h ↦
  no_convStep_normalForm_openOmegaTerm true
    (h [] (openOmegaTerm true) (openNeg allPropEqTy) .nil (hasType_openOmegaTerm_wernerEqRec [] []))

end Papers.arxiv_1911_08174
