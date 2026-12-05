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
# Closed Counterexample to Normalization Using Propositional Extensionality

This module formalizes under standard Lean axioms the section "A Counterexample Using
Propositional Extensionality" of Abel and Coquand (`lmcs20.tex`, lines 258–323), constructing a
closed term $\Omega : \top$ in the empty context under the axiom $\mathsf{tautext}$ of
tautological extensionality—and hence under propositional extensionality $\mathsf{propext}$—that
reduces to itself in four weak-head steps and admits no weak head normal form and no full normal
form.

## Main declarations

* `Papers.arxiv_1911_08174.not_conv_pi_var`: head-constructor disjointness between `Π`-types and
  de Bruijn variables under definitional conversion `Conv`.
* `Papers.arxiv_1911_08174.propExtTop`, `Papers.arxiv_1911_08174.propExtT`,
  `Papers.arxiv_1911_08174.propExtId`, `Papers.arxiv_1911_08174.propExtDelta`: impredicative
  truth $\top = \Pi A:\mathsf{Prop}.\,A \to A$, the function type $T = \top \to \top$, the identity
  function $\mathsf{id} : \top \to \top$, and the self-application combinator
  $\delta = \lambda z:\top.\,z\,(\top \to \top)\,\mathsf{id}\,z : \top \to \top$, together with
  their closedness, normal-form, and typing theorems.
* `Papers.arxiv_1911_08174.impIff`, `Papers.arxiv_1911_08174.propextTy`,
  `Papers.arxiv_1911_08174.tautextTy`, `Papers.arxiv_1911_08174.sigWF_propextTy`,
  `Papers.arxiv_1911_08174.sigWF_tautextTy`, `Papers.arxiv_1911_08174.tautextFromPropext`,
  `Papers.arxiv_1911_08174.hasType_tautextFromPropext`: impredicative bi-implication, the axiom
  types $\mathsf{propext}$ and $\mathsf{tautext}$, signature well-formedness, and the derivation of
  $\mathsf{tautext}$ from $\mathsf{propext}$.
* `Papers.arxiv_1911_08174.propExtOmegaFn`, `Papers.arxiv_1911_08174.propExtOmegaTerm`,
  `Papers.arxiv_1911_08174.hasType_propExtOmegaFn`,
  `Papers.arxiv_1911_08174.hasType_propExtOmegaTerm`: the closed self-application function
  $\omega : \top$ and closed counterexample term $\Omega = \delta\,\omega : \top$ using either
  primitive `castTm` (`useEqRec = false`) or derived `castDerived` (`useEqRec = true`), typed in the
  empty context `[]` over `[tautextTy]` and over `[propextTy]`.
* `Papers.arxiv_1911_08174.whStep_cycle_propExtOmegaTerm`,
  `Papers.arxiv_1911_08174.convWhStep_cycle_propExtOmegaTerm`,
  `Papers.arxiv_1911_08174.synStep_cycle_propExtOmegaTerm`,
  `Papers.arxiv_1911_08174.convStep_cycle_propExtOmegaTerm`: exact four-step reduction cycles of
  closed $\Omega$.
* `Papers.arxiv_1911_08174.PropExtOmegaOrbit`,
  `Papers.arxiv_1911_08174.no_whStep_whnf_propExtOmegaTerm`,
  `Papers.arxiv_1911_08174.no_convWhStep_whnf_propExtOmegaTerm`,
  `Papers.arxiv_1911_08174.no_synStep_normalForm_propExtOmegaTerm`,
  `Papers.arxiv_1911_08174.no_convStep_normalForm_propExtOmegaTerm`: `ConvStep` reachability
  invariant proving that closed $\Omega$ has no `WhStep` WHNF, no `ConvWhStep` WHNF, no `SynStep`
  normal form, and no `ConvStep` normal form under either `[tautextTy]` or `[propextTy]`.

## Source correspondence

* `lmcs20.tex` (Section "A Counterexample Using Propositional Extensionality", lines 260–271):
  propositional extensionality (`propextTy`), tautological extensionality (`tautextTy`), signature
  well-formedness (`sigWF_propextTy`, `sigWF_tautextTy`), and derivation of `tautext` from
  `propext` (`tautextFromPropext`).
* `lmcs20.tex` (Section "A Counterexample Using Propositional Extensionality", lines 272–293):
  impredicative truth $\top = \Pi A:\mathsf{Prop}.\,A \to A$ (`propExtTop`), identity $\mathsf{id}$
  (`propExtId`), and self-application $\delta$ (`propExtDelta`).
* `lmcs20.tex` (Section "A Counterexample Using Propositional Extensionality", lines 294–323):
  closed terms $\omega$ (`propExtOmegaFn`) and $\Omega = \delta\,\omega$ (`propExtOmegaTerm`),
  cyclic weak-head reduction, and absence of weak head and full normal forms.
-/

@[expose] public section

namespace Papers.arxiv_1911_08174

/-! ### Conversion Disjointness Helper -/

/-- Head-constructor disjointness: a `Π`-type is never convertible to a de Bruijn variable. -/
@[simp]
theorem not_conv_pi_var (A B : Term) (i : ℕ) : ¬ Conv (.pi A B) (.var i) := by
  intro h
  rcases conv_iff_join_convStep.mp h with ⟨_, hw₁, hw₂⟩
  rw [← eq_of_isNormalForm_of_reflTransGen (isNormalForm_convStep_var i) hw₂] at hw₁
  rcases reflTransGen_convStep_pi_inv hw₁ with ⟨_, _, heq, _⟩
  cases heq

/-! ### Impredicative Truth `⊤`, `⊤ → ⊤`, Identity `id`, and Self-Application `δ` -/

/-- Impredicative truth $\top = \Pi A : \mathsf{Prop}.\,A \to A$. -/
def propExtTop : Term := .pi propSort (arrow (.var 0) (.var 0))

/-- Definitional expansion of `propExtTop`. -/
theorem propExtTop_def : propExtTop = .pi propSort (arrow (.var 0) (.var 0)) := rfl

/-- `propExtTop` is closed. -/
@[simp]
theorem isClosed_propExtTop : propExtTop.IsClosed := by
  simp [propExtTop_def, propSort_def, Term.isClosed_def]

/-- `propExtTop` contains no `Term.eqRec` constructor. -/
@[simp]
theorem usesNoEqRec_propExtTop : propExtTop.UsesNoEqRec := by
  simp [propExtTop_def]

/-- `propExtTop` contains no `Term.castTm` constructor. -/
@[simp]
theorem usesNoCast_propExtTop : propExtTop.UsesNoCast := by
  simp [propExtTop_def]

/-- `propExtTop` is in `ConvStep` normal form. -/
theorem isNormalForm_convStep_propExtTop : IsNormalForm ConvStep propExtTop := by
  rw [propExtTop_def, isNormalForm_convStep_pi_iff, isNormalForm_convStep_arrow_iff]
  exact ⟨isNormalForm_convStep_sort 0, isNormalForm_convStep_var 0, isNormalForm_convStep_var 0⟩

/-- `propExtTop` has type `propSort` in every typing context. -/
theorem hasType_propExtTop {mode : ElimMode} {sig : Sig} {Γ : Ctx} :
    HasType mode sig Γ propExtTop propSort := by
  have hProp : HasType mode sig Γ propSort (.sort 1) := .sort 0
  have hVar : HasType mode sig (propSort :: Γ) (.var 0) propSort := .var rfl
  exact .pi hProp (.mkArrow hVar hVar)

/-- Non-dependent function type $T = \top \to \top$. -/
def propExtT : Term := arrow propExtTop propExtTop

/-- Definitional expansion of `propExtT`. -/
theorem propExtT_def : propExtT = arrow propExtTop propExtTop := rfl

/-- `propExtT` is closed. -/
@[simp]
theorem isClosed_propExtT : propExtT.IsClosed := by
  simp [propExtT_def]

/-- `propExtT` contains no `Term.eqRec` constructor. -/
@[simp]
theorem usesNoEqRec_propExtT : propExtT.UsesNoEqRec := by
  simp [propExtT_def]

/-- `propExtT` contains no `Term.castTm` constructor. -/
@[simp]
theorem usesNoCast_propExtT : propExtT.UsesNoCast := by
  simp [propExtT_def]

/-- `propExtT` is in `ConvStep` normal form. -/
theorem isNormalForm_convStep_propExtT : IsNormalForm ConvStep propExtT := by
  rw [propExtT_def, isNormalForm_convStep_arrow_iff]
  exact ⟨isNormalForm_convStep_propExtTop, isNormalForm_convStep_propExtTop⟩

/-- `propExtT` is never convertible to a de Bruijn variable. -/
@[simp]
theorem not_conv_propExtT_var (i : ℕ) : ¬ Conv propExtT (.var i) :=
  not_conv_pi_var propExtTop propExtTop.wk i

/-- `propExtT` has type `propSort` in every typing context. -/
theorem hasType_propExtT {mode : ElimMode} {sig : Sig} {Γ : Ctx} :
    HasType mode sig Γ propExtT propSort :=
  .mkArrow hasType_propExtTop hasType_propExtTop

/-- Identity function $\mathsf{id} = \lambda x : \top.\,x : \top \to \top$. -/
def propExtId : Term := .lam propExtTop (.var 0)

/-- Definitional expansion of `propExtId`. -/
theorem propExtId_def : propExtId = .lam propExtTop (.var 0) := rfl

/-- `propExtId` is closed. -/
@[simp]
theorem isClosed_propExtId : propExtId.IsClosed := by
  have hTop : propExtTop.IsClosedAt 0 := isClosed_propExtTop
  simp [propExtId_def, Term.isClosed_def, hTop]

/-- `propExtId` contains no `Term.eqRec` constructor. -/
@[simp]
theorem usesNoEqRec_propExtId : propExtId.UsesNoEqRec := by
  simp [propExtId_def]

/-- `propExtId` contains no `Term.castTm` constructor. -/
@[simp]
theorem usesNoCast_propExtId : propExtId.UsesNoCast := by
  simp [propExtId_def]

/-- `propExtId` is in `ConvStep` normal form. -/
theorem isNormalForm_convStep_propExtId : IsNormalForm ConvStep propExtId := by
  rw [propExtId_def, isNormalForm_convStep_lam_iff]
  exact ⟨isNormalForm_convStep_propExtTop, isNormalForm_convStep_var 0⟩

/-- `propExtId` has type `propExtT` (`⊤ → ⊤`) in every typing context. -/
theorem hasType_propExtId {mode : ElimMode} {sig : Sig} {Γ : Ctx} :
    HasType mode sig Γ propExtId propExtT :=
  .lam_arrow hasType_propExtTop (.var rfl)

/-- Self-application combinator $\delta = \lambda z : \top.\,z\,(\top \to \top)\,\mathsf{id}\,z$. -/
def propExtDelta : Term :=
  .lam propExtTop (.app (.app (.app (.var 0) propExtT) propExtId) (.var 0))

/-- Definitional expansion of `propExtDelta`. -/
theorem propExtDelta_def :
    propExtDelta = .lam propExtTop (.app (.app (.app (.var 0) propExtT) propExtId) (.var 0)) :=
  rfl

/-- `propExtDelta` is closed. -/
@[simp]
theorem isClosed_propExtDelta : propExtDelta.IsClosed := by
  have hTop : propExtTop.IsClosedAt 0 := isClosed_propExtTop
  have hT : propExtT.IsClosedAt 1 := isClosed_propExtT.mono (Nat.zero_le 1)
  have hId : propExtId.IsClosedAt 1 := isClosed_propExtId.mono (Nat.zero_le 1)
  simp [propExtDelta_def, Term.isClosed_def, hTop, hT, hId]

/-- `propExtDelta` contains no `Term.eqRec` constructor. -/
@[simp]
theorem usesNoEqRec_propExtDelta : propExtDelta.UsesNoEqRec := by
  simp [propExtDelta_def]

/-- `propExtDelta` contains no `Term.castTm` constructor. -/
@[simp]
theorem usesNoCast_propExtDelta : propExtDelta.UsesNoCast := by
  simp [propExtDelta_def]

/-- `propExtDelta` is in `ConvStep` normal form. -/
theorem isNormalForm_convStep_propExtDelta : IsNormalForm ConvStep propExtDelta := by
  rw [propExtDelta_def, isNormalForm_convStep_lam_iff]
  refine ⟨isNormalForm_convStep_propExtTop, ?_⟩
  refine isNormalForm_convStep_app_of_not_lam (fun _ _ h ↦ by cases h) ?_
    (isNormalForm_convStep_var 0)
  refine isNormalForm_convStep_app_of_not_lam (fun _ _ h ↦ by cases h) ?_
    isNormalForm_convStep_propExtId
  exact isNormalForm_convStep_app_of_not_lam (fun _ _ h ↦ by cases h)
    (isNormalForm_convStep_var 0) isNormalForm_convStep_propExtT

/-- `propExtDelta` has type `propExtT` (`⊤ → ⊤`) in every typing context. -/
theorem hasType_propExtDelta {mode : ElimMode} {sig : Sig} {Γ : Ctx} :
    HasType mode sig Γ propExtDelta propExtT := by
  let Γ' : Ctx := propExtTop :: Γ
  have hz : HasType mode sig Γ' (.var 0) propExtTop := by
    have h0 : HasType mode sig Γ' (.var 0) (propExtTop.liftN 1) := .var rfl
    rwa [isClosed_propExtTop.liftN_eq 1] at h0
  have hzT : HasType mode sig Γ' (.app (.var 0) propExtT) (arrow propExtT propExtT) := by
    have h1 := HasType.app hz (hasType_propExtT (Γ := Γ'))
    simpa only [subst0_arrow, Term.subst0_var_zero] using h1
  have hzTId : HasType mode sig Γ' (.app (.app (.var 0) propExtT) propExtId) propExtT :=
    .app_arrow hzT hasType_propExtId
  have hBody :
      HasType mode sig Γ' (.app (.app (.app (.var 0) propExtT) propExtId) (.var 0))
        propExtTop.wk := by
    rw [isClosed_propExtTop.wk_eq]
    exact .app_arrow hzTId hz
  exact .lam_arrow hasType_propExtTop hBody

/-! ### Propositional Extensionality `propext` and Tautological Extensionality `tautext` -/

/-- Impredicative logical equivalence in $\mathsf{Prop}$:
$A \leftrightarrow B := \Pi C : \mathsf{Prop}.\,((A \to B) \to (B \to A) \to C) \to C$. -/
def impIff (A B : Term) : Term :=
  .pi propSort (arrow (arrow (arrow A.wk B.wk) (arrow (arrow B.wk A.wk) (.var 0))) (.var 0))

/-- Definitional expansion of `impIff`. -/
theorem impIff_def (A B : Term) :
    impIff A B =
      .pi propSort
        (arrow (arrow (arrow A.wk B.wk) (arrow (arrow B.wk A.wk) (.var 0))) (.var 0)) :=
  rfl

private lemma wk_subst_upSubst (A : Term) (σ : ℕ → Term) :
    A.wk.subst (upSubst σ) = (A.subst σ).wk := by
  simp only [Term.wk_def, Term.subst_rename, Term.rename_subst]
  rfl

/-- Parallel substitution distributes over `impIff`. -/
@[simp, grind =]
theorem subst_impIff (σ : ℕ → Term) (A B : Term) :
    (impIff A B).subst σ = impIff (A.subst σ) (B.subst σ) := by
  simp [impIff_def, wk_subst_upSubst]

/-- Single-variable substitution distributes over `impIff`. -/
@[simp, grind =]
theorem subst0_impIff (u A B : Term) :
    (impIff A B).subst0 u = impIff (A.subst0 u) (B.subst0 u) :=
  subst_impIff (subst0Map u) A B

/-- Renaming distributes over `impIff`. -/
@[simp, grind =]
theorem rename_impIff (ρ : ℕ → ℕ) (A B : Term) :
    (impIff A B).rename ρ = impIff (A.rename ρ) (B.rename ρ) := by
  simp only [Term.rename_eq_subst, subst_impIff]

/-- Weakening distributes over `impIff`. -/
@[simp, grind =]
theorem wk_impIff (A B : Term) : (impIff A B).wk = impIff A.wk B.wk :=
  rename_impIff Nat.succ A B

/-- Scoping characterization for `impIff A B`. -/
@[simp, grind =]
theorem isClosedAt_impIff_iff (k : ℕ) (A B : Term) :
    (impIff A B).IsClosedAt k ↔ A.IsClosedAt k ∧ B.IsClosedAt k := by
  simp [impIff_def, and_comm]

/-- Type formation rule for impredicative logical equivalence `impIff A B : Prop`. -/
theorem HasType.mkImpIff {mode : ElimMode} {sig : Sig} {Γ : Ctx} {A B : Term}
    (hA : HasType mode sig Γ A propSort) (hB : HasType mode sig Γ B propSort) :
    HasType mode sig Γ (impIff A B) propSort := by
  let Γ' : Ctx := propSort :: Γ
  have hProp : HasType mode sig Γ propSort (.sort 1) := .sort 0
  have hAw : HasType mode sig Γ' A.wk propSort := hA.wk propSort
  have hBw : HasType mode sig Γ' B.wk propSort := hB.wk propSort
  have hC : HasType mode sig Γ' (.var 0) propSort := .var rfl
  exact .pi hProp (.mkArrow (.mkArrow (.mkArrow hAw hBw) (.mkArrow (.mkArrow hBw hAw) hC)) hC)

/-- Axiom type of propositional extensionality:
$\mathsf{propext} : \Pi A\,B : \mathsf{Prop}.\,(A \leftrightarrow B) \to A =_{\mathsf{Prop}} B$. -/
def propextTy : Term :=
  .pi propSort
    (.pi propSort (arrow (impIff (.var 1) (.var 0)) (.eqTy propSort (.var 1) (.var 0))))

/-- Definitional expansion of `propextTy`. -/
theorem propextTy_def :
    propextTy =
      .pi propSort
        (.pi propSort (arrow (impIff (.var 1) (.var 0)) (.eqTy propSort (.var 1) (.var 0)))) :=
  rfl

/-- `propextTy` is closed. -/
@[simp]
theorem isClosed_propextTy : propextTy.IsClosed := by
  simp [propextTy_def, Term.isClosed_def]

/-- `propextTy` contains no `Term.eqRec` constructor. -/
@[simp]
theorem usesNoEqRec_propextTy : propextTy.UsesNoEqRec := by
  simp [propextTy_def, impIff_def]

/-- `propextTy` contains no `Term.castTm` constructor. -/
@[simp]
theorem usesNoCast_propextTy : propextTy.UsesNoCast := by
  simp [propextTy_def, impIff_def]

/-- `propextTy` has type `propSort` in every typing context. -/
theorem hasType_propextTy {mode : ElimMode} {sig : Sig} {Γ : Ctx} :
    HasType mode sig Γ propextTy propSort := by
  have hProp : HasType mode sig Γ propSort (.sort 1) := .sort 0
  have hProp1 : HasType mode sig (propSort :: Γ) propSort (.sort 1) := .sort 0
  let Γ₂ : Ctx := propSort :: propSort :: Γ
  have hA : HasType mode sig Γ₂ (.var 1) propSort := .var rfl
  have hB : HasType mode sig Γ₂ (.var 0) propSort := .var rfl
  have hEq : HasType mode sig Γ₂ (.eqTy propSort (.var 1) (.var 0)) propSort :=
    .eqTy (.sort 0) hA hB
  exact .pi hProp (.pi hProp1 (.mkArrow (.mkImpIff hA hB) hEq))

/-- The singleton signature `[propextTy]` is well-formed in every eliminator mode. -/
theorem sigWF_propextTy (mode : ElimMode) : SigWF mode [propextTy] := by
  intro n T hn
  cases n with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
    subst hn
    exact ⟨isClosed_propextTy, 0, hasType_propextTy⟩
  | succ n => simp at hn

/-- Axiom type of tautological extensionality (equality of true propositions):
$\mathsf{tautext} : \Pi A\,B : \mathsf{Prop}.\,A \to B \to A =_{\mathsf{Prop}} B$. -/
def tautextTy : Term :=
  .pi propSort
    (.pi propSort (arrow (.var 1) (arrow (.var 0) (.eqTy propSort (.var 1) (.var 0)))))

/-- Definitional expansion of `tautextTy`. -/
theorem tautextTy_def :
    tautextTy =
      .pi propSort
        (.pi propSort (arrow (.var 1) (arrow (.var 0) (.eqTy propSort (.var 1) (.var 0))))) :=
  rfl

/-- `tautextTy` is closed. -/
@[simp]
theorem isClosed_tautextTy : tautextTy.IsClosed := by
  simp [tautextTy_def, Term.isClosed_def]

/-- `tautextTy` contains no `Term.eqRec` constructor. -/
@[simp]
theorem usesNoEqRec_tautextTy : tautextTy.UsesNoEqRec := by
  simp [tautextTy_def]

/-- `tautextTy` contains no `Term.castTm` constructor. -/
@[simp]
theorem usesNoCast_tautextTy : tautextTy.UsesNoCast := by
  simp [tautextTy_def]

/-- `tautextTy` has type `propSort` in every typing context. -/
theorem hasType_tautextTy {mode : ElimMode} {sig : Sig} {Γ : Ctx} :
    HasType mode sig Γ tautextTy propSort := by
  have hProp : HasType mode sig Γ propSort (.sort 1) := .sort 0
  have hProp1 : HasType mode sig (propSort :: Γ) propSort (.sort 1) := .sort 0
  let Γ₂ : Ctx := propSort :: propSort :: Γ
  have hA : HasType mode sig Γ₂ (.var 1) propSort := .var rfl
  have hB : HasType mode sig Γ₂ (.var 0) propSort := .var rfl
  have hEq : HasType mode sig Γ₂ (.eqTy propSort (.var 1) (.var 0)) propSort :=
    .eqTy (.sort 0) hA hB
  exact .pi hProp (.pi hProp1 (.mkArrow hA (.mkArrow hB hEq)))

/-- The singleton signature `[tautextTy]` is well-formed in every eliminator mode. -/
theorem sigWF_tautextTy (mode : ElimMode) : SigWF mode [tautextTy] := by
  intro n T hn
  cases n with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
    subst hn
    exact ⟨isClosed_tautextTy, 0, hasType_tautextTy⟩
  | succ n => simp at hn

/-- Derivation of tautological extensionality $\mathsf{tautext}$ from a proof term `propextTerm`
of propositional extensionality $\mathsf{propext}$:
$\lambda A\,B : \mathsf{Prop}.\,\lambda (a : A)\,(b : B).\,
  \mathsf{propext}\;A\;B\;(\lambda C : \mathsf{Prop}.\,\lambda k.\,k\,(\lambda \_:A.\,b)\,
  (\lambda \_:B.\,a))$. -/
def tautextFromPropext (propextTerm : Term) : Term :=
  .lam propSort
    (.lam propSort
      (.lam (.var 1)
        (.lam (.var 1)
          (.app (.app (.app (propextTerm.liftN 4) (.var 3)) (.var 2))
            (.lam propSort
              (.lam
                (arrow (arrow (.var 4) (.var 3)) (arrow (arrow (.var 3) (.var 4)) (.var 0)))
                (.app (.app (.var 0) (.lam (.var 5) (.var 3))) (.lam (.var 4) (.var 4)))))))))

/-- Definitional expansion of `tautextFromPropext`. -/
theorem tautextFromPropext_def (propextTerm : Term) :
    tautextFromPropext propextTerm =
      .lam propSort
        (.lam propSort
          (.lam (.var 1)
            (.lam (.var 1)
              (.app (.app (.app (propextTerm.liftN 4) (.var 3)) (.var 2))
                (.lam propSort
                  (.lam
                    (arrow (arrow (.var 4) (.var 3)) (arrow (arrow (.var 3) (.var 4)) (.var 0)))
                    (.app (.app (.var 0) (.lam (.var 5) (.var 3)))
                      (.lam (.var 4) (.var 4))))))))) :=
  rfl

/-- `tautextFromPropext propextTerm` is closed whenever `propextTerm` is closed. -/
theorem isClosed_tautextFromPropext {propextTerm : Term} (hp : propextTerm.IsClosed) :
    (tautextFromPropext propextTerm).IsClosed := by
  have hp4 : (propextTerm.liftN 4).IsClosedAt 4 := by
    rw [hp.liftN_eq 4]
    exact hp.mono (Nat.zero_le 4)
  simp [tautextFromPropext_def, Term.isClosed_def, hp4]

/-- `tautextFromPropext propextTerm` uses no `eqRec` whenever `propextTerm` uses none. -/
theorem usesNoEqRec_tautextFromPropext {propextTerm : Term} (hp : propextTerm.UsesNoEqRec) :
    (tautextFromPropext propextTerm).UsesNoEqRec := by
  simp [tautextFromPropext_def, hp]

/-- `tautextFromPropext propextTerm` uses no `castTm` whenever `propextTerm` uses none. -/
theorem usesNoCast_tautextFromPropext {propextTerm : Term} (hp : propextTerm.UsesNoCast) :
    (tautextFromPropext propextTerm).UsesNoCast := by
  simp [tautextFromPropext_def, hp]

/-- Typing derivation showing that `tautextFromPropext propextTerm` has type `tautextTy` whenever
`propextTerm` has type `propextTy`. -/
theorem hasType_tautextFromPropext {mode : ElimMode} {sig : Sig} {Γ : Ctx} {propextTerm : Term}
    (hp : HasType mode sig Γ propextTerm propextTy) :
    HasType mode sig Γ (tautextFromPropext propextTerm) tautextTy := by
  let Γ₁ : Ctx := propSort :: Γ
  let Γ₂ : Ctx := propSort :: Γ₁
  let Γ₃ : Ctx := .var 1 :: Γ₂
  let Γ₄ : Ctx := .var 1 :: Γ₃
  let Γ₅ : Ctx := propSort :: Γ₄
  let Kty : Term :=
    arrow (arrow (.var 4) (.var 3)) (arrow (arrow (.var 3) (.var 4)) (.var 0))
  let Γ₆ : Ctx := Kty :: Γ₅
  have hProp : HasType mode sig Γ propSort (.sort 1) := .sort 0
  have hProp₁ : HasType mode sig Γ₁ propSort (.sort 1) := .sort 0
  have hA₂ : HasType mode sig Γ₂ (.var 1) propSort := .var rfl
  have hB₃ : HasType mode sig Γ₃ (.var 1) propSort := .var rfl
  have hA₄ : HasType mode sig Γ₄ (.var 3) propSort := .var rfl
  have hB₄ : HasType mode sig Γ₄ (.var 2) propSort := .var rfl
  have hk₆ : HasType mode sig Γ₆ (.var 0)
      (arrow (arrow (.var 5) (.var 4)) (arrow (arrow (.var 4) (.var 5)) (.var 1))) :=
    .var rfl
  have hb₆ : HasType mode sig Γ₆ (.var 2) (.var 4) := .var rfl
  have ha₆ : HasType mode sig Γ₆ (.var 3) (.var 5) := .var rfl
  have hA₆ : HasType mode sig Γ₆ (.var 5) propSort := .var rfl
  have hB₆ : HasType mode sig Γ₆ (.var 4) propSort := .var rfl
  have hAB₆ : HasType mode sig Γ₆ (.lam (.var 5) (.var 3)) (arrow (.var 5) (.var 4)) :=
    .lam_arrow hA₆ (hb₆.wk (.var 5))
  have hBA₆ : HasType mode sig Γ₆ (.lam (.var 4) (.var 4)) (arrow (.var 4) (.var 5)) :=
    .lam_arrow hB₆ (ha₆.wk (.var 4))
  have hC₆ :
      HasType mode sig Γ₆
        (.app (.app (.var 0) (.lam (.var 5) (.var 3))) (.lam (.var 4) (.var 4))) (.var 1) :=
    .app_arrow (.app_arrow hk₆ hAB₆) hBA₆
  have hKty₅ : HasType mode sig Γ₅ Kty propSort := by
    have hA₅ : HasType mode sig Γ₅ (.var 4) propSort := .var rfl
    have hB₅ : HasType mode sig Γ₅ (.var 3) propSort := .var rfl
    have hC₅ : HasType mode sig Γ₅ (.var 0) propSort := .var rfl
    exact .mkArrow (.mkArrow hA₅ hB₅) (.mkArrow (.mkArrow hB₅ hA₅) hC₅)
  have hIff₄ :
      HasType mode sig Γ₄
        (.lam propSort
          (.lam Kty (.app (.app (.var 0) (.lam (.var 5) (.var 3))) (.lam (.var 4) (.var 4)))))
        (impIff (.var 3) (.var 2)) :=
    .lam (.sort 0) (.lam_arrow hKty₅ hC₆)
  have hp₄ : HasType mode sig Γ₄ (propextTerm.liftN 4) propextTy := by
    have h1 := (((hp.wk propSort).wk propSort).wk (.var 1)).wk (.var 1)
    rw [isClosed_propextTy.wk_eq, isClosed_propextTy.wk_eq, isClosed_propextTy.wk_eq,
      isClosed_propextTy.wk_eq] at h1
    simpa only [Term.liftN_def, Term.wk_def, Term.rename_comp] using h1
  have hpA₄ :
      HasType mode sig Γ₄ (.app (propextTerm.liftN 4) (.var 3))
        (.pi propSort (arrow (impIff (.var 4) (.var 0)) (.eqTy propSort (.var 4) (.var 0)))) := by
    have h1 := HasType.app hp₄ hA₄
    simpa [Term.subst0_pi] using h1
  have hpAB₄ :
      HasType mode sig Γ₄ (.app (.app (propextTerm.liftN 4) (.var 3)) (.var 2))
        (arrow (impIff (.var 3) (.var 2)) (.eqTy propSort (.var 3) (.var 2))) := by
    have h1 := HasType.app hpA₄ hB₄
    simpa only [subst0_arrow, subst0_impIff, Term.subst0_eqTy, Term.subst0_propSort,
      Term.subst0_var_succ, Term.subst0_var_zero] using h1
  have hEq₄ :
      HasType mode sig Γ₄
        (.app (.app (.app (propextTerm.liftN 4) (.var 3)) (.var 2))
          (.lam propSort
            (.lam Kty (.app (.app (.var 0) (.lam (.var 5) (.var 3))) (.lam (.var 4) (.var 4))))))
        (.eqTy propSort (.var 3) (.var 2)) :=
    .app_arrow hpAB₄ hIff₄
  have hLamB :
      HasType mode sig Γ₃
        (.lam (.var 1)
          (.app (.app (.app (propextTerm.liftN 4) (.var 3)) (.var 2))
            (.lam propSort
              (.lam Kty (.app (.app (.var 0) (.lam (.var 5) (.var 3))) (.lam (.var 4) (.var 4)))))))
        (arrow (.var 1) (.eqTy propSort (.var 2) (.var 1))) :=
    .lam_arrow (B := .eqTy propSort (.var 2) (.var 1)) hB₃ hEq₄
  have hLamA :
      HasType mode sig Γ₂
        (.lam (.var 1)
          (.lam (.var 1)
            (.app (.app (.app (propextTerm.liftN 4) (.var 3)) (.var 2))
              (.lam propSort
                (.lam Kty
                  (.app (.app (.var 0) (.lam (.var 5) (.var 3))) (.lam (.var 4) (.var 4))))))))
        (arrow (.var 1) (arrow (.var 0) (.eqTy propSort (.var 1) (.var 0)))) :=
    .lam_arrow (B := arrow (.var 0) (.eqTy propSort (.var 1) (.var 0))) hA₂ hLamB
  exact .lam hProp (.lam hProp₁ hLamA)

/-- Under the global axiom signature `[propextTy]`, `tautextFromPropext (.ax 0)` has type
`tautextTy` in the empty context `[]` for every eliminator mode. -/
theorem hasType_tautextFromPropext_ax0 (mode : ElimMode) :
    HasType mode [propextTy] [] (tautextFromPropext (.ax 0)) tautextTy :=
  hasType_tautextFromPropext (.ax rfl isClosed_propextTy)

/-! ### Closed Counterexample Terms `ω` and `Ω` and Well-Typedness -/

/-- Self-application proof $\omega : \top$ defined from a proof `tautextTerm` of $\mathsf{tautext}$:
$\omega\;A\;a =
  \mathsf{cast}\;(\top \to \top)\;A\;(\mathsf{tautext}\;(\top \to \top)\;A\;\mathsf{id}\;a)\;
  \delta$, using primitive `Term.castTm` when `useEqRec = false` and `castDerived` when
`useEqRec = true`. -/
def propExtOmegaFn (tautextTerm : Term) (useEqRec : Bool := false) : Term :=
  let eqProof :=
    .app (.app (.app (.app (tautextTerm.liftN 2) propExtT) (.var 1)) propExtId) (.var 0)
  let castBody :=
    if useEqRec then castDerived propExtT (.var 1) eqProof propExtDelta
    else .castTm propExtT (.var 1) eqProof propExtDelta
  .lam propSort (.lam (.var 0) castBody)

/-- Definitional expansion of `propExtOmegaFn`. -/
theorem propExtOmegaFn_def (tautextTerm : Term) (useEqRec : Bool := false) :
    propExtOmegaFn tautextTerm useEqRec =
      .lam propSort
        (.lam (.var 0)
          (if useEqRec then
            castDerived propExtT (.var 1)
              (.app (.app (.app (.app (tautextTerm.liftN 2) propExtT) (.var 1)) propExtId)
                (.var 0))
              propExtDelta
          else
            .castTm propExtT (.var 1)
              (.app (.app (.app (.app (tautextTerm.liftN 2) propExtT) (.var 1)) propExtId)
                (.var 0))
              propExtDelta)) :=
  rfl

/-- Closed counterexample term $\Omega = \delta\,\omega : \top$. -/
def propExtOmegaTerm (tautextTerm : Term) (useEqRec : Bool := false) : Term :=
  .app propExtDelta (propExtOmegaFn tautextTerm useEqRec)

/-- Definitional expansion of `propExtOmegaTerm`. -/
theorem propExtOmegaTerm_def (tautextTerm : Term) (useEqRec : Bool := false) :
    propExtOmegaTerm tautextTerm useEqRec =
      .app propExtDelta (propExtOmegaFn tautextTerm useEqRec) :=
  rfl

/-- `propExtOmegaFn tautextTerm useEqRec` is closed whenever `tautextTerm` is closed. -/
theorem isClosed_propExtOmegaFn {tautextTerm : Term} (ht : tautextTerm.IsClosed)
    (useEqRec : Bool := false) : (propExtOmegaFn tautextTerm useEqRec).IsClosed := by
  have ht2 : (tautextTerm.liftN 2).IsClosedAt 2 := by
    rw [ht.liftN_eq 2]
    exact ht.mono (Nat.zero_le 2)
  have hT2 : propExtT.IsClosedAt 2 := isClosed_propExtT.mono (Nat.zero_le 2)
  have hId2 : propExtId.IsClosedAt 2 := isClosed_propExtId.mono (Nat.zero_le 2)
  have hD2 : propExtDelta.IsClosedAt 2 := isClosed_propExtDelta.mono (Nat.zero_le 2)
  cases useEqRec <;>
    simp [propExtOmegaFn_def, castDerived_def, Term.isClosed_def, ht2, hT2, hId2, hD2]

/-- `propExtOmegaTerm tautextTerm useEqRec` is closed whenever `tautextTerm` is closed. -/
theorem isClosed_propExtOmegaTerm {tautextTerm : Term} (ht : tautextTerm.IsClosed)
    (useEqRec : Bool := false) : (propExtOmegaTerm tautextTerm useEqRec).IsClosed :=
  ⟨isClosed_propExtDelta, isClosed_propExtOmegaFn ht useEqRec⟩

/-- When `useEqRec = false`, `propExtOmegaFn tautextTerm false` uses no `eqRec` whenever
`tautextTerm` uses none. -/
theorem usesNoEqRec_propExtOmegaFn {tautextTerm : Term} (ht : tautextTerm.UsesNoEqRec) :
    (propExtOmegaFn tautextTerm false).UsesNoEqRec := by
  simp [propExtOmegaFn_def, ht]

/-- When `useEqRec = false`, `propExtOmegaTerm tautextTerm false` uses no `eqRec` whenever
`tautextTerm` uses none. -/
theorem usesNoEqRec_propExtOmegaTerm {tautextTerm : Term} (ht : tautextTerm.UsesNoEqRec) :
    (propExtOmegaTerm tautextTerm false).UsesNoEqRec :=
  ⟨usesNoEqRec_propExtDelta, usesNoEqRec_propExtOmegaFn ht⟩

/-- When `useEqRec = true`, `propExtOmegaFn tautextTerm true` uses no `castTm` whenever
`tautextTerm` uses none. -/
theorem usesNoCast_propExtOmegaFn {tautextTerm : Term} (ht : tautextTerm.UsesNoCast) :
    (propExtOmegaFn tautextTerm true).UsesNoCast := by
  simp [propExtOmegaFn_def, castDerived_def, ht]

/-- When `useEqRec = true`, `propExtOmegaTerm tautextTerm true` uses no `castTm` whenever
`tautextTerm` uses none. -/
theorem usesNoCast_propExtOmegaTerm {tautextTerm : Term} (ht : tautextTerm.UsesNoCast) :
    (propExtOmegaTerm tautextTerm true).UsesNoCast :=
  ⟨usesNoCast_propExtDelta, usesNoCast_propExtOmegaFn ht⟩

/-- Well-typedness of $\omega$ (`propExtOmegaFn tautextTerm useEqRec : propExtTop`) whenever
`tautextTerm : tautextTy` and `mode` permits the chosen equality eliminator. -/
theorem hasType_propExtOmegaFn {mode : ElimMode} {sig : Sig} {Γ : Ctx} {tautextTerm : Term}
    {useEqRec : Bool}
    (hm : if useEqRec then mode.AllowsEqRec else mode.AllowsCast)
    (ht : HasType mode sig Γ tautextTerm tautextTy) :
    HasType mode sig Γ (propExtOmegaFn tautextTerm useEqRec) propExtTop := by
  let Γ₁ : Ctx := propSort :: Γ
  let Γ₂ : Ctx := .var 0 :: Γ₁
  have hProp : HasType mode sig Γ propSort (.sort 1) := .sort 0
  have hA₁ : HasType mode sig Γ₁ (.var 0) propSort := .var rfl
  have hA₂ : HasType mode sig Γ₂ (.var 1) propSort := .var rfl
  have ha₂ : HasType mode sig Γ₂ (.var 0) (.var 1) := .var rfl
  have ht₂ : HasType mode sig Γ₂ (tautextTerm.liftN 2) tautextTy := by
    have h1 := (ht.wk propSort).wk (.var 0)
    rw [isClosed_tautextTy.wk_eq, isClosed_tautextTy.wk_eq] at h1
    simpa only [Term.liftN_def, Term.wk_def, Term.rename_comp] using h1
  have htT₂ :
      HasType mode sig Γ₂ (.app (tautextTerm.liftN 2) propExtT)
        (.pi propSort (arrow propExtT (arrow (.var 0) (.eqTy propSort propExtT (.var 0))))) := by
    have h1 := HasType.app ht₂ hasType_propExtT
    simpa [Term.subst0_pi, isClosed_propExtT.wk_eq] using h1
  have htTA₂ :
      HasType mode sig Γ₂ (.app (.app (tautextTerm.liftN 2) propExtT) (.var 1))
        (arrow propExtT (arrow (.var 1) (.eqTy propSort propExtT (.var 1)))) := by
    have h1 := HasType.app htT₂ hA₂
    simpa only [subst0_arrow, Term.subst0_eqTy, Term.subst0_propSort, Term.subst0_var_zero,
      isClosed_propExtT.subst0_eq] using h1
  have he₂ :
      HasType mode sig Γ₂
        (.app (.app (.app (.app (tautextTerm.liftN 2) propExtT) (.var 1)) propExtId) (.var 0))
        (.eqTy propSort propExtT (.var 1)) :=
    .app_arrow (.app_arrow htTA₂ hasType_propExtId) ha₂
  have hBody :
      HasType mode sig Γ₂
        (if useEqRec then
          castDerived propExtT (.var 1)
            (.app (.app (.app (.app (tautextTerm.liftN 2) propExtT) (.var 1)) propExtId)
              (.var 0))
            propExtDelta
        else
          .castTm propExtT (.var 1)
            (.app (.app (.app (.app (tautextTerm.liftN 2) propExtT) (.var 1)) propExtId)
              (.var 0))
            propExtDelta)
        (Term.var 0).wk := by
    cases useEqRec with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
      exact .castTm hm hasType_propExtT hA₂ he₂ hasType_propExtDelta
    | true =>
      simp only [↓reduceIte] at hm ⊢
      exact .castDerived hm hasType_propExtT hA₂ he₂ hasType_propExtDelta
  exact .lam hProp (.lam_arrow hA₁ hBody)

/-- Well-typedness of $\Omega = \delta\,\omega$
(`propExtOmegaTerm tautextTerm useEqRec : propExtTop`) whenever `tautextTerm : tautextTy` and
`mode` permits the chosen equality eliminator. -/
theorem hasType_propExtOmegaTerm {mode : ElimMode} {sig : Sig} {Γ : Ctx} {tautextTerm : Term}
    {useEqRec : Bool}
    (hm : if useEqRec then mode.AllowsEqRec else mode.AllowsCast)
    (ht : HasType mode sig Γ tautextTerm tautextTy) :
    HasType mode sig Γ (propExtOmegaTerm tautextTerm useEqRec) propExtTop :=
  .app_arrow hasType_propExtDelta (hasType_propExtOmegaFn hm ht)

/-- Under `[tautextTy]`, `propExtOmegaTerm (.ax 0) useEqRec` is well-typed of type `propExtTop` in
the empty context `[]` whenever `mode` permits the chosen equality eliminator. -/
theorem hasType_propExtOmegaTerm_tautext (mode : ElimMode) (useEqRec : Bool)
    (hm : if useEqRec then mode.AllowsEqRec else mode.AllowsCast) :
    HasType mode [tautextTy] [] (propExtOmegaTerm (.ax 0) useEqRec) propExtTop :=
  hasType_propExtOmegaTerm hm (.ax rfl isClosed_tautextTy)

/-- Under `[tautextTy]` in `ElimMode.castOnly`, `propExtOmegaTerm (.ax 0) false` has type
`propExtTop` in the empty context `[]`. -/
theorem hasType_propExtOmegaTerm_tautext_castOnly :
    HasType .castOnly [tautextTy] [] (propExtOmegaTerm (.ax 0) false) propExtTop :=
  hasType_propExtOmegaTerm_tautext .castOnly false trivial

/-- Under `[tautextTy]` in `ElimMode.wernerEqRec`, `propExtOmegaTerm (.ax 0) true` has type
`propExtTop` in the empty context `[]`. -/
theorem hasType_propExtOmegaTerm_tautext_wernerEqRec :
    HasType .wernerEqRec [tautextTy] [] (propExtOmegaTerm (.ax 0) true) propExtTop :=
  hasType_propExtOmegaTerm_tautext .wernerEqRec true trivial

/-- Under `[propextTy]`, `propExtOmegaTerm (tautextFromPropext (.ax 0)) useEqRec` is well-typed of
type `propExtTop` in the empty context `[]` whenever `mode` permits the chosen eliminator. -/
theorem hasType_propExtOmegaTerm_propext (mode : ElimMode) (useEqRec : Bool)
    (hm : if useEqRec then mode.AllowsEqRec else mode.AllowsCast) :
    HasType mode [propextTy] [] (propExtOmegaTerm (tautextFromPropext (.ax 0)) useEqRec)
      propExtTop :=
  hasType_propExtOmegaTerm hm (hasType_tautextFromPropext_ax0 mode)

/-- Under `[propextTy]` in `ElimMode.castOnly`,
`propExtOmegaTerm (tautextFromPropext (.ax 0)) false` has type `propExtTop` in the empty context
`[]`. -/
theorem hasType_propExtOmegaTerm_propext_castOnly :
    HasType .castOnly [propextTy] [] (propExtOmegaTerm (tautextFromPropext (.ax 0)) false)
      propExtTop :=
  hasType_propExtOmegaTerm_propext .castOnly false trivial

/-- Under `[propextTy]` in `ElimMode.wernerEqRec`,
`propExtOmegaTerm (tautextFromPropext (.ax 0)) true` has type `propExtTop` in the empty context
`[]`. -/
theorem hasType_propExtOmegaTerm_propext_wernerEqRec :
    HasType .wernerEqRec [propextTy] [] (propExtOmegaTerm (tautextFromPropext (.ax 0)) true)
      propExtTop :=
  hasType_propExtOmegaTerm_propext .wernerEqRec true trivial

/-! ### Four-Step Weak-Head Cycle and Absence of WHNF and Normal Forms -/

/-- Parameterized $\omega$-term with arbitrary equality proof subterm `e`. -/
def propExtOmegaWith (useEqRec : Bool) (e : Term) : Term :=
  .lam propSort
    (.lam (.var 0)
      (if useEqRec then castDerived propExtT (.var 1) e propExtDelta
      else .castTm propExtT (.var 1) e propExtDelta))

/-- State 0 of the $\Omega$-orbit: $\delta\,(\omega(e))$. -/
def propExtState0 (useEqRec : Bool) (e : Term) : Term :=
  .app propExtDelta (propExtOmegaWith useEqRec e)

/-- State 1 of the $\Omega$-orbit: $\omega(e)\,(\top \to \top)\,\mathsf{id}\,(\omega(e'))$. -/
def propExtState1 (useEqRec : Bool) (e e' : Term) : Term :=
  .app (.app (.app (propExtOmegaWith useEqRec e) propExtT) propExtId)
    (propExtOmegaWith useEqRec e')

/-- State 2 of the $\Omega$-orbit:
$(\lambda a : \top \to \top.\,\mathsf{cast}\;(\top \to \top)\;(\top \to \top)\;e_1\;\delta)\,
\mathsf{id}\,(\omega(e'))$. -/
def propExtState2 (useEqRec : Bool) (e₁ e' : Term) : Term :=
  .app
    (.app
      (.lam propExtT
        (if useEqRec then castDerived propExtT propExtT e₁ propExtDelta
        else .castTm propExtT propExtT e₁ propExtDelta))
      propExtId)
    (propExtOmegaWith useEqRec e')

/-- Contracted variant of State 2 reachable under full contextual `ConvStep` when the inner
reflexive `castTm`/`eqRec` contracts before $\beta$-reduction:
$(\lambda a : \top \to \top.\,\delta)\,\mathsf{id}\,(\omega(e'))$. -/
def propExtState2b (useEqRec : Bool) (e' : Term) : Term :=
  .app (.app (.lam propExtT propExtDelta) propExtId) (propExtOmegaWith useEqRec e')

/-- State 3 of the $\Omega$-orbit:
$(\mathsf{cast}\;(\top \to \top)\;(\top \to \top)\;e_2\;\delta)\,(\omega(e'))$. -/
def propExtState3 (useEqRec : Bool) (e₂ e' : Term) : Term :=
  .app
    (if useEqRec then castDerived propExtT propExtT e₂ propExtDelta
    else .castTm propExtT propExtT e₂ propExtDelta)
    (propExtOmegaWith useEqRec e')

/-- `propExtOmegaTerm tautextTerm useEqRec` is identically `propExtState0` with the tautological
extensionality proof term. -/
theorem propExtOmegaTerm_eq_propExtState0 (tautextTerm : Term) (useEqRec : Bool := false) :
    propExtOmegaTerm tautextTerm useEqRec =
      propExtState0 useEqRec
        (.app (.app (.app (.app (tautextTerm.liftN 2) propExtT) (.var 1)) propExtId) (.var 0)) :=
  rfl

/-- Weak-head step 1 of 4: `propExtState0 useEqRec e` steps to `propExtState1 useEqRec e e`. -/
theorem whStep_propExtState0 (useEqRec : Bool) (e : Term) :
    WhStep (propExtState0 useEqRec e) (propExtState1 useEqRec e e) := by
  have hsub :
      (Term.app (.app (.app (.var 0) propExtT) propExtId) (.var 0)).subst0
          (propExtOmegaWith useEqRec e) =
        propExtState1 useEqRec e e := by
    simp only [Term.subst0_app, Term.subst0_var_zero, isClosed_propExtT.subst0_eq,
      isClosed_propExtId.subst0_eq]
    rfl
  rw [propExtState0, propExtDelta_def, ← hsub]
  exact .beta propExtTop _ _

/-- Weak-head step 2 of 4: `propExtState1 useEqRec e e'` steps to `propExtState2`. -/
theorem whStep_propExtState1 (useEqRec : Bool) (e e' : Term) :
    WhStep (propExtState1 useEqRec e e')
      (propExtState2 useEqRec (e.subst (upSubst (subst0Map propExtT))) e') := by
  have hTσ : propExtT.subst (upSubst (subst0Map propExtT)) = propExtT :=
    isClosed_propExtT.subst_eq _
  have hDσ : propExtDelta.subst (upSubst (subst0Map propExtT)) = propExtDelta :=
    isClosed_propExtDelta.subst_eq _
  have hsub :
      (Term.lam (.var 0)
        (if useEqRec then castDerived propExtT (.var 1) e propExtDelta
        else .castTm propExtT (.var 1) e propExtDelta)).subst0 propExtT =
      Term.lam propExtT
        (if useEqRec then
          castDerived propExtT propExtT (e.subst (upSubst (subst0Map propExtT))) propExtDelta
        else
          .castTm propExtT propExtT (e.subst (upSubst (subst0Map propExtT))) propExtDelta) := by
    cases useEqRec <;>
      simp [castDerived_def, Term.subst0_lam, isClosed_propExtT.wk_eq, hTσ, hDσ]
  rw [propExtState1, propExtOmegaWith, propExtState2, ← hsub]
  exact .app_fn _ (.app_fn _ (.beta propSort _ _))

/-- Weak-head step 3 of 4: `propExtState2 useEqRec e₁ e'` steps to
`propExtState3 useEqRec (e₁.subst0 propExtId) e'`. -/
theorem whStep_propExtState2 (useEqRec : Bool) (e₁ e' : Term) :
    WhStep (propExtState2 useEqRec e₁ e') (propExtState3 useEqRec (e₁.subst0 propExtId) e') := by
  have hsub :
      (if useEqRec then castDerived propExtT propExtT e₁ propExtDelta
      else .castTm propExtT propExtT e₁ propExtDelta).subst0 propExtId =
      (if useEqRec then castDerived propExtT propExtT (e₁.subst0 propExtId) propExtDelta
      else .castTm propExtT propExtT (e₁.subst0 propExtId) propExtDelta) := by
    cases useEqRec <;>
      simp [castDerived_def, Term.subst0_castTm, Term.subst0_eqRec, Term.subst0_lam,
        isClosed_propExtT.subst0_eq, isClosed_propExtDelta.subst0_eq]
  rw [propExtState2, propExtState3, ← hsub]
  exact .app_fn _ (.beta propExtT _ _)

/-- Weak-head step from `propExtState2b useEqRec e'` directly to `propExtState0 useEqRec e'`. -/
theorem whStep_propExtState2b (useEqRec : Bool) (e' : Term) :
    WhStep (propExtState2b useEqRec e') (propExtState0 useEqRec e') := by
  rw [propExtState2b, propExtState0, ← isClosed_propExtDelta.subst0_eq propExtId]
  exact .app_fn _ (.beta propExtT propExtDelta propExtId)

/-- Weak-head step 4 of 4: `propExtState3 useEqRec e₂ e'` steps back to `propExtState0 useEqRec e'`.
-/
theorem whStep_propExtState3 (useEqRec : Bool) (e₂ e' : Term) :
    WhStep (propExtState3 useEqRec e₂ e') (propExtState0 useEqRec e') := by
  rw [propExtState3, propExtState0]
  cases useEqRec with
  | false => exact .app_fn _ (.cast_refl propExtT e₂ propExtDelta)
  | true => exact .app_fn _ (whStep_castDerived_refl propExtT e₂ propExtDelta)

/-- Exact four-step weak-head reduction cycle `TransGen WhStep Ω Ω` for `propExtOmegaTerm`. -/
theorem whStep_cycle_propExtOmegaTerm (tautextTerm : Term) (useEqRec : Bool := false) :
    Relation.TransGen WhStep
      (propExtOmegaTerm tautextTerm useEqRec) (propExtOmegaTerm tautextTerm useEqRec) := by
  rw [propExtOmegaTerm_eq_propExtState0 tautextTerm useEqRec]
  exact (((Relation.TransGen.single (whStep_propExtState0 useEqRec _)).tail
    (whStep_propExtState1 useEqRec _ _)).tail
    (whStep_propExtState2 useEqRec _ _)).tail
    (whStep_propExtState3 useEqRec _ _)

/-- Exact four-step conversion-based weak-head reduction cycle `TransGen ConvWhStep Ω Ω`. -/
theorem convWhStep_cycle_propExtOmegaTerm (tautextTerm : Term) (useEqRec : Bool := false) :
    Relation.TransGen ConvWhStep
      (propExtOmegaTerm tautextTerm useEqRec) (propExtOmegaTerm tautextTerm useEqRec) :=
  WhStep.transGen_to_convWhStep (whStep_cycle_propExtOmegaTerm tautextTerm useEqRec)

/-- Exact four-step full syntactic reduction cycle `TransGen SynStep Ω Ω`. -/
theorem synStep_cycle_propExtOmegaTerm (tautextTerm : Term) (useEqRec : Bool := false) :
    Relation.TransGen SynStep
      (propExtOmegaTerm tautextTerm useEqRec) (propExtOmegaTerm tautextTerm useEqRec) :=
  WhStep.transGen_to_synStep (whStep_cycle_propExtOmegaTerm tautextTerm useEqRec)

/-- Exact four-step full conversion-based reduction cycle `TransGen ConvStep Ω Ω`. -/
theorem convStep_cycle_propExtOmegaTerm (tautextTerm : Term) (useEqRec : Bool := false) :
    Relation.TransGen ConvStep
      (propExtOmegaTerm tautextTerm useEqRec) (propExtOmegaTerm tautextTerm useEqRec) :=
  WhStep.transGen_to_convStep (whStep_cycle_propExtOmegaTerm tautextTerm useEqRec)

/-- `ConvStep` reachability invariant for `propExtOmegaTerm`, capturing the four weak-head orbit
states together with the contracted-body intermediate `propExtState2b`. -/
inductive PropExtOmegaOrbit (useEqRec : Bool) : Term → Prop
  | state0 (e : Term) : PropExtOmegaOrbit useEqRec (propExtState0 useEqRec e)
  | state1 (e e' : Term) : PropExtOmegaOrbit useEqRec (propExtState1 useEqRec e e')
  | state2 (e₁ e' : Term) : PropExtOmegaOrbit useEqRec (propExtState2 useEqRec e₁ e')
  | state2b (e' : Term) : PropExtOmegaOrbit useEqRec (propExtState2b useEqRec e')
  | state3 (e₂ e' : Term) : PropExtOmegaOrbit useEqRec (propExtState3 useEqRec e₂ e')

/-- `propExtOmegaTerm tautextTerm useEqRec` lies in `PropExtOmegaOrbit useEqRec`. -/
theorem propExtOmegaTerm_mem_orbit (tautextTerm : Term) (useEqRec : Bool := false) :
    PropExtOmegaOrbit useEqRec (propExtOmegaTerm tautextTerm useEqRec) := by
  rw [propExtOmegaTerm_eq_propExtState0 tautextTerm useEqRec]
  exact .state0 _

private lemma isNormalForm_convStep_idMotive :
    IsNormalForm ConvStep (.lam propSort (.var 0)) := by
  rw [isNormalForm_convStep_lam_iff]
  exact ⟨isNormalForm_convStep_sort 0, isNormalForm_convStep_var 0⟩

private lemma convStep_propExtOmegaWith_inv {useEqRec : Bool} {e u : Term}
    (h : ConvStep (propExtOmegaWith useEqRec e) u) :
    ∃ e', ConvStep e e' ∧ u = propExtOmegaWith useEqRec e' := by
  rw [propExtOmegaWith, convStep_lam_iff] at h
  rcases h with ⟨A', hA, _⟩ | ⟨t', ht, rfl⟩
  · exact False.elim (not_convStep_sort 0 A' hA)
  · rw [convStep_lam_iff] at ht
    rcases ht with ⟨A', hA, _⟩ | ⟨b', hb, rfl⟩
    · exact False.elim (not_convStep_var 0 A' hA)
    · cases useEqRec with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hb
        rcases convStep_castTm_iff.mp hb with
          ⟨hconv, _⟩ | ⟨A', hA, _⟩ | ⟨B', hB, _⟩ | ⟨e', he, rfl⟩ | ⟨x', hx, _⟩
        · exact False.elim (not_conv_propExtT_var 1 hconv)
        · exact False.elim (isNormalForm_convStep_propExtT A' hA)
        · exact False.elim (not_convStep_var 1 B' hB)
        · exact ⟨e', he, rfl⟩
        · exact False.elim (isNormalForm_convStep_propExtDelta x' hx)
      | true =>
        simp only [↓reduceIte, castDerived_def] at hb
        cases hb with
        | eqRec_conv _ _ _ _ hconv => exact False.elim (not_conv_propExtT_var 1 hconv)
        | eqRec_ty _ _ _ _ _ hA => exact False.elim (not_convStep_sort 0 _ hA)
        | eqRec_motive _ _ _ _ _ hP => exact False.elim (isNormalForm_convStep_idMotive _ hP)
        | eqRec_lhs _ _ _ _ _ ha => exact False.elim (isNormalForm_convStep_propExtT _ ha)
        | eqRec_rhs _ _ _ _ _ hb' => exact False.elim (not_convStep_var 1 _ hb')
        | eqRec_base _ _ _ _ _ hx => exact False.elim (isNormalForm_convStep_propExtDelta _ hx)
        | eqRec_eq _ _ _ _ _ he => exact ⟨_, he, rfl⟩

private lemma convStep_cast_or_eqRec_refl_inv {useEqRec : Bool} {e u : Term}
    (h :
      ConvStep
        (if useEqRec then castDerived propExtT propExtT e propExtDelta
        else .castTm propExtT propExtT e propExtDelta) u) :
    u = propExtDelta ∨
      ∃ e', ConvStep e e' ∧
        u = (if useEqRec then castDerived propExtT propExtT e' propExtDelta
          else .castTm propExtT propExtT e' propExtDelta) := by
  cases useEqRec with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases convStep_castTm_iff.mp h with
      ⟨_, rfl⟩ | ⟨A', hA, _⟩ | ⟨B', hB, _⟩ | ⟨e', he, rfl⟩ | ⟨x', hx, _⟩
    · exact Or.inl rfl
    · exact False.elim (isNormalForm_convStep_propExtT A' hA)
    · exact False.elim (isNormalForm_convStep_propExtT B' hB)
    · exact Or.inr ⟨e', he, rfl⟩
    · exact False.elim (isNormalForm_convStep_propExtDelta x' hx)
  | true =>
    simp only [↓reduceIte, castDerived_def] at h
    cases h with
    | eqRec_conv => exact Or.inl rfl
    | eqRec_ty _ _ _ _ _ hA => exact False.elim (not_convStep_sort 0 _ hA)
    | eqRec_motive _ _ _ _ _ hP => exact False.elim (isNormalForm_convStep_idMotive _ hP)
    | eqRec_lhs _ _ _ _ _ ha => exact False.elim (isNormalForm_convStep_propExtT _ ha)
    | eqRec_rhs _ _ _ _ _ hb => exact False.elim (isNormalForm_convStep_propExtT _ hb)
    | eqRec_base _ _ _ _ _ hx => exact False.elim (isNormalForm_convStep_propExtDelta _ hx)
    | eqRec_eq _ _ _ _ _ he => exact Or.inr ⟨_, he, rfl⟩

/-- `PropExtOmegaOrbit useEqRec` is closed under single-step `ConvStep` reduction. -/
theorem PropExtOmegaOrbit.convStep {useEqRec : Bool} {t u : Term}
    (ht : PropExtOmegaOrbit useEqRec t) (hs : ConvStep t u) : PropExtOmegaOrbit useEqRec u := by
  cases ht with
  | state0 e =>
    rw [propExtState0, convStep_app_iff] at hs
    rcases hs with ⟨A, b, hlam, rfl⟩ | ⟨f', hf, _⟩ | ⟨a', ha, rfl⟩
    · rw [propExtDelta_def] at hlam
      cases hlam
      have hsub :
          (Term.app (.app (.app (.var 0) propExtT) propExtId) (.var 0)).subst0
              (propExtOmegaWith useEqRec e) =
            propExtState1 useEqRec e e := by
        simp only [Term.subst0_app, Term.subst0_var_zero, isClosed_propExtT.subst0_eq,
          isClosed_propExtId.subst0_eq]
        rfl
      rw [hsub]
      exact .state1 e e
    · exact False.elim (isNormalForm_convStep_propExtDelta f' hf)
    · rcases convStep_propExtOmegaWith_inv ha with ⟨e₁, _, rfl⟩
      exact .state0 e₁
  | state1 e e' =>
    rw [propExtState1, convStep_app_iff] at hs
    rcases hs with ⟨_, _, hlam, _⟩ | ⟨f₁, hf₁, rfl⟩ | ⟨a', ha, rfl⟩
    · cases hlam
    · rcases convStep_app_iff.mp hf₁ with ⟨_, _, hlam, _⟩ | ⟨f₂, hf₂, rfl⟩ | ⟨a', ha, _⟩
      · cases hlam
      · rcases convStep_app_iff.mp hf₂ with ⟨A, b, hlam, rfl⟩ | ⟨f₃, hf₃, rfl⟩ | ⟨a', ha, _⟩
        · rw [propExtOmegaWith] at hlam
          cases hlam
          have hTσ : propExtT.subst (upSubst (subst0Map propExtT)) = propExtT :=
            isClosed_propExtT.subst_eq _
          have hDσ : propExtDelta.subst (upSubst (subst0Map propExtT)) = propExtDelta :=
            isClosed_propExtDelta.subst_eq _
          have hsub :
              (Term.lam (.var 0)
                (if useEqRec then castDerived propExtT (.var 1) e propExtDelta
                else .castTm propExtT (.var 1) e propExtDelta)).subst0 propExtT =
              Term.lam propExtT
                (if useEqRec then
                  castDerived propExtT propExtT
                    (e.subst (upSubst (subst0Map propExtT))) propExtDelta
                else
                  .castTm propExtT propExtT
                    (e.subst (upSubst (subst0Map propExtT))) propExtDelta) := by
            cases useEqRec <;>
              simp [castDerived_def, Term.subst0_lam, isClosed_propExtT.wk_eq, hTσ, hDσ]
          rw [hsub]
          exact .state2 (e.subst (upSubst (subst0Map propExtT))) e'
        · rcases convStep_propExtOmegaWith_inv hf₃ with ⟨e₁, _, rfl⟩
          exact .state1 e₁ e'
        · exact False.elim (isNormalForm_convStep_propExtT a' ha)
      · exact False.elim (isNormalForm_convStep_propExtId a' ha)
    · rcases convStep_propExtOmegaWith_inv ha with ⟨e'', _, rfl⟩
      exact .state1 e e''
  | state2 e₁ e' =>
    rw [propExtState2, convStep_app_iff] at hs
    rcases hs with ⟨_, _, hlam, _⟩ | ⟨f₁, hf₁, rfl⟩ | ⟨a', ha, rfl⟩
    · cases hlam
    · rcases convStep_app_iff.mp hf₁ with ⟨A, b, hlam, rfl⟩ | ⟨f₂, hf₂, rfl⟩ | ⟨a', ha, _⟩
      · cases hlam
        have hsub :
            (if useEqRec then castDerived propExtT propExtT e₁ propExtDelta
            else .castTm propExtT propExtT e₁ propExtDelta).subst0 propExtId =
            (if useEqRec then castDerived propExtT propExtT (e₁.subst0 propExtId) propExtDelta
            else .castTm propExtT propExtT (e₁.subst0 propExtId) propExtDelta) := by
          cases useEqRec <;>
            simp [castDerived_def, Term.subst0_castTm, Term.subst0_eqRec, Term.subst0_lam,
              isClosed_propExtT.subst0_eq, isClosed_propExtDelta.subst0_eq]
        rw [hsub]
        exact .state3 (e₁.subst0 propExtId) e'
      · rw [convStep_lam_iff] at hf₂
        rcases hf₂ with ⟨A', hA, _⟩ | ⟨b', hb, rfl⟩
        · exact False.elim (isNormalForm_convStep_propExtT A' hA)
        · rcases convStep_cast_or_eqRec_refl_inv hb with rfl | ⟨e₁', _, rfl⟩
          · exact .state2b e'
          · exact .state2 e₁' e'
      · exact False.elim (isNormalForm_convStep_propExtId a' ha)
    · rcases convStep_propExtOmegaWith_inv ha with ⟨e'', _, rfl⟩
      exact .state2 e₁ e''
  | state2b e' =>
    rw [propExtState2b, convStep_app_iff] at hs
    rcases hs with ⟨_, _, hlam, _⟩ | ⟨f₁, hf₁, rfl⟩ | ⟨a', ha, rfl⟩
    · cases hlam
    · rcases convStep_app_iff.mp hf₁ with ⟨A, b, hlam, rfl⟩ | ⟨f₂, hf₂, _⟩ | ⟨a', ha, _⟩
      · cases hlam
        rw [isClosed_propExtDelta.subst0_eq]
        exact .state0 e'
      · rw [convStep_lam_iff] at hf₂
        rcases hf₂ with ⟨A', hA, _⟩ | ⟨b', hb, _⟩
        · exact False.elim (isNormalForm_convStep_propExtT A' hA)
        · exact False.elim (isNormalForm_convStep_propExtDelta b' hb)
      · exact False.elim (isNormalForm_convStep_propExtId a' ha)
    · rcases convStep_propExtOmegaWith_inv ha with ⟨e'', _, rfl⟩
      exact .state2b e''
  | state3 e₂ e' =>
    rw [propExtState3, convStep_app_iff] at hs
    rcases hs with ⟨A, b, hlam, _⟩ | ⟨f₁, hf₁, rfl⟩ | ⟨a', ha, rfl⟩
    · cases useEqRec <;> simp [castDerived_def] at hlam
    · rcases convStep_cast_or_eqRec_refl_inv hf₁ with rfl | ⟨e₂', _, rfl⟩
      · exact .state0 e'
      · exact .state3 e₂' e'
    · rcases convStep_propExtOmegaWith_inv ha with ⟨e'', _, rfl⟩
      exact .state3 e₂ e''

/-- `PropExtOmegaOrbit useEqRec` is closed under multi-step `ConvStep` reduction. -/
theorem PropExtOmegaOrbit.reflTransGen_convStep {useEqRec : Bool} {t u : Term}
    (ht : PropExtOmegaOrbit useEqRec t) (hs : Relation.ReflTransGen ConvStep t u) :
    PropExtOmegaOrbit useEqRec u := by
  induction hs with
  | refl => exact ht
  | tail _ hstep ih => exact ih.convStep hstep

/-- Every term in `PropExtOmegaOrbit useEqRec` admits a single weak-head step `WhStep`. -/
theorem PropExtOmegaOrbit.exists_whStep {useEqRec : Bool} {t : Term}
    (ht : PropExtOmegaOrbit useEqRec t) : ∃ u, WhStep t u := by
  cases ht with
  | state0 e => exact ⟨_, whStep_propExtState0 useEqRec e⟩
  | state1 e e' => exact ⟨_, whStep_propExtState1 useEqRec e e'⟩
  | state2 e₁ e' => exact ⟨_, whStep_propExtState2 useEqRec e₁ e'⟩
  | state2b e' => exact ⟨_, whStep_propExtState2b useEqRec e'⟩
  | state3 e₂ e' => exact ⟨_, whStep_propExtState3 useEqRec e₂ e'⟩

/-- No `WhStep`-reduct of `propExtOmegaTerm tautextTerm useEqRec` is in syntactic WHNF. -/
theorem no_whStep_whnf_propExtOmegaTerm (tautextTerm : Term) (useEqRec : Bool := false) :
    ∀ u, Relation.ReflTransGen WhStep (propExtOmegaTerm tautextTerm useEqRec) u → ¬ IsWHNF u := by
  intro u hu
  have horb :=
    (propExtOmegaTerm_mem_orbit tautextTerm useEqRec).reflTransGen_convStep
      (WhStep.reflTransGen_to_convStep hu)
  rcases horb.exists_whStep with ⟨v, hv⟩
  exact not_isWHNF_of_whStep hv

/-- No `ConvWhStep`-reduct of `propExtOmegaTerm tautextTerm useEqRec` is in conversion-based WHNF.
-/
theorem no_convWhStep_whnf_propExtOmegaTerm (tautextTerm : Term) (useEqRec : Bool := false) :
    ∀ u, Relation.ReflTransGen ConvWhStep (propExtOmegaTerm tautextTerm useEqRec) u →
      ¬ IsConvWHNF u := by
  intro u hu
  have horb :=
    (propExtOmegaTerm_mem_orbit tautextTerm useEqRec).reflTransGen_convStep
      (ConvWhStep.reflTransGen_to_convStep hu)
  rcases horb.exists_whStep with ⟨v, hv⟩
  exact not_isConvWHNF_of_whStep hv

/-- `propExtOmegaTerm tautextTerm useEqRec` has no `SynStep` normal form. -/
theorem no_synStep_normalForm_propExtOmegaTerm (tautextTerm : Term) (useEqRec : Bool := false) :
    ¬ ∃ u, HasNormalForm SynStep (propExtOmegaTerm tautextTerm useEqRec) u := by
  rintro ⟨u, hu, hnf⟩
  have horb :=
    (propExtOmegaTerm_mem_orbit tautextTerm useEqRec).reflTransGen_convStep
      (SynStep.reflTransGen_to_convStep hu)
  rcases horb.exists_whStep with ⟨v, hv⟩
  exact not_isNormalForm_synStep_of_whStep hv hnf

/-- `propExtOmegaTerm tautextTerm useEqRec` has no `ConvStep` normal form. -/
theorem no_convStep_normalForm_propExtOmegaTerm (tautextTerm : Term) (useEqRec : Bool := false) :
    ¬ ∃ u, HasNormalForm ConvStep (propExtOmegaTerm tautextTerm useEqRec) u := by
  rintro ⟨u, hu, hnf⟩
  have horb := (propExtOmegaTerm_mem_orbit tautextTerm useEqRec).reflTransGen_convStep hu
  rcases horb.exists_whStep with ⟨v, hv⟩
  exact not_isNormalForm_convStep_of_whStep hv hnf

/-- Under `[tautextTy]`, `propExtOmegaTerm (.ax 0) useEqRec` has no `WhStep` WHNF, no `ConvWhStep`
WHNF, no `SynStep` normal form, and no `ConvStep` normal form. -/
theorem non_normalizing_propExtOmegaTerm_tautext (useEqRec : Bool := false) :
    (∀ u, Relation.ReflTransGen WhStep (propExtOmegaTerm (.ax 0) useEqRec) u → ¬ IsWHNF u) ∧
      (∀ u, Relation.ReflTransGen ConvWhStep (propExtOmegaTerm (.ax 0) useEqRec) u →
        ¬ IsConvWHNF u) ∧
      (¬ ∃ u, HasNormalForm SynStep (propExtOmegaTerm (.ax 0) useEqRec) u) ∧
      (¬ ∃ u, HasNormalForm ConvStep (propExtOmegaTerm (.ax 0) useEqRec) u) :=
  ⟨no_whStep_whnf_propExtOmegaTerm (.ax 0) useEqRec,
   no_convWhStep_whnf_propExtOmegaTerm (.ax 0) useEqRec,
   no_synStep_normalForm_propExtOmegaTerm (.ax 0) useEqRec,
   no_convStep_normalForm_propExtOmegaTerm (.ax 0) useEqRec⟩

/-- Under `[propextTy]`, `propExtOmegaTerm (tautextFromPropext (.ax 0)) useEqRec` has no `WhStep`
WHNF, no `ConvWhStep` WHNF, no `SynStep` normal form, and no `ConvStep` normal form. -/
theorem non_normalizing_propExtOmegaTerm_propext (useEqRec : Bool := false) :
    (∀ u, Relation.ReflTransGen WhStep
        (propExtOmegaTerm (tautextFromPropext (.ax 0)) useEqRec) u → ¬ IsWHNF u) ∧
      (∀ u, Relation.ReflTransGen ConvWhStep
        (propExtOmegaTerm (tautextFromPropext (.ax 0)) useEqRec) u → ¬ IsConvWHNF u) ∧
      (¬ ∃ u, HasNormalForm SynStep
        (propExtOmegaTerm (tautextFromPropext (.ax 0)) useEqRec) u) ∧
      (¬ ∃ u, HasNormalForm ConvStep
        (propExtOmegaTerm (tautextFromPropext (.ax 0)) useEqRec) u) :=
  ⟨no_whStep_whnf_propExtOmegaTerm (tautextFromPropext (.ax 0)) useEqRec,
   no_convWhStep_whnf_propExtOmegaTerm (tautextFromPropext (.ax 0)) useEqRec,
   no_synStep_normalForm_propExtOmegaTerm (tautextFromPropext (.ax 0)) useEqRec,
   no_convStep_normalForm_propExtOmegaTerm (tautextFromPropext (.ax 0)) useEqRec⟩

end Papers.arxiv_1911_08174
