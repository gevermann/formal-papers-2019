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

public import Papers.arxiv_1911_08174.SyntaxAndReduction

/-!
# Typing Judgement, Werner's Normalization Conjecture, and Equality Recursor Implementation

This module formalizes under standard Lean axioms the impredicative dependent typing judgement
of Abel and Coquand, Werner's normalization conjecture (Conjecture 3.14 of Werner 2008), the
implementation `castDerived` of proof-irrelevant coercion via `eqRec`, and a formal counterexample
showing that the motive typo `\lambda a : A.\,\mathsf{Prop}` in `lmcs20.tex` line 232 is
ill-typed on genuine propositions such as $\bot$ (see `README.md`, `## Formalization Notes`).

## Main declarations

* `Papers.arxiv_1911_08174.ElimMode`, `Papers.arxiv_1911_08174.ElimMode.AllowsCast`,
  `Papers.arxiv_1911_08174.ElimMode.AllowsEqRec`: selector between the `cast`-only system,
  Werner's `Eq_rec`-only system, and the combined calculus.
* `Papers.arxiv_1911_08174.Sig`, `Papers.arxiv_1911_08174.Ctx`,
  `Papers.arxiv_1911_08174.ctxLookup`: global axiom signatures and de Bruijn typing contexts.
* `Papers.arxiv_1911_08174.HasType`, `Papers.arxiv_1911_08174.CtxWF`,
  `Papers.arxiv_1911_08174.SigWF`: impredicative dependent typing judgement with proof-irrelevant
  equality, `castTm`, `eqRec`, and conversion, together with context and signature well-formedness.
* `Papers.arxiv_1911_08174.HasType.rename`, `Papers.arxiv_1911_08174.HasType.wk`,
  `Papers.arxiv_1911_08174.HasType.arrow`, `Papers.arxiv_1911_08174.HasType.lam_arrow`,
  `Papers.arxiv_1911_08174.HasType.app_arrow`: structural weakening and derived non-dependent
  function rules.
* `Papers.arxiv_1911_08174.hasType_sort_inv`, `Papers.arxiv_1911_08174.hasType_pi_inv`,
  `Papers.arxiv_1911_08174.hasType_lam_inv`, `Papers.arxiv_1911_08174.hasType_eqRec_inv`,
  `Papers.arxiv_1911_08174.not_hasType_sort_self`: typing inversion and universe irreflexivity.
* `Papers.arxiv_1911_08174.WernerNormalizationConjecture`: formal statement of Werner's
  normalization conjecture (Conjecture 3.14 of Werner 2008) for `ElimMode.wernerEqRec`.
* `Papers.arxiv_1911_08174.castDerived`, `Papers.arxiv_1911_08174.HasType.castDerived`,
  `Papers.arxiv_1911_08174.whStep_castDerived_refl`,
  `Papers.arxiv_1911_08174.convStep_castDerived_conv`: derived coercion from `eqRec` with
  identity motive $\lambda a : \mathsf{Prop}.\,a$, its typing rule, and its reduction rules.
* `Papers.arxiv_1911_08174.paperCastTypo`, `Papers.arxiv_1911_08174.not_hasType_paperCastTypo`:
  formal disproof of well-typedness for the `lmcs20.tex` line 232 motive
  $\lambda a : A.\,\mathsf{Prop}$ when $A$ is not convertible to $\mathsf{Prop}$.

## Source correspondence

* `lmcs20.tex` (Section "Introduction", lines 107–124):
  impredicative universe $\mathsf{Prop}$, equality formation/introduction (`HasType.eqTy`,
  `HasType.reflTm`), primitive coercion (`HasType.castTm`), and Werner's normalization conjecture
  (`WernerNormalizationConjecture`).
* `lmcs20.tex` (Section "Counterexample to Normalization", lines 219–234):
  Werner's proof-irrelevant equality recursor (`HasType.eqRec`, `ElimMode.wernerEqRec`) and the
  implementation of `cast` (`castDerived`, `HasType.castDerived`, `whStep_castDerived_refl`,
  `convStep_castDerived_conv`).
* `lmcs20.tex` (Section "A Counterexample Using Propositional Extensionality", lines 267–270):
  global axiom declarations (`Sig`, `SigWF`, `HasType.ax`).
-/

@[expose] public section

namespace Papers.arxiv_1911_08174

/-! ### Eliminator Fragment Modes, Signatures, and Contexts -/

/-- Selects which proof-irrelevant equality eliminators are primitive in the typing judgement:
`castOnly` has primitive `castTm` without `eqRec`, `wernerEqRec` has Werner's primitive `eqRec`
without `castTm`, and `full` includes both. -/
inductive ElimMode : Type
  | castOnly
  | wernerEqRec
  | full
  deriving DecidableEq, Repr, Inhabited

/-- Whether primitive `Term.castTm` is admitted in `mode`. -/
@[simp, grind =]
def ElimMode.AllowsCast : ElimMode → Prop
  | .castOnly | .full => True
  | .wernerEqRec => False

/-- Whether Werner's primitive `Term.eqRec` is admitted in `mode`. -/
@[simp, grind =]
def ElimMode.AllowsEqRec : ElimMode → Prop
  | .wernerEqRec | .full => True
  | .castOnly => False

/-- Global axiom signature mapping axiom index `n : ℕ` to its closed type `sig[n]?`. -/
abbrev Sig := List Term

/-- De Bruijn typing context ordered from innermost binder (`0`) to outermost binder. -/
abbrev Ctx := List Term

/-- Looks up de Bruijn variable `i` in context `Γ`, shifting its stored type by `i + 1` to account
for the `i + 1` intervening binders. -/
def ctxLookup (Γ : Ctx) (i : ℕ) : Option Term :=
  (Γ[i]?).map fun T ↦ T.liftN (i + 1)

/-- Definitional expansion of `ctxLookup`. -/
theorem ctxLookup_def (Γ : Ctx) (i : ℕ) :
    ctxLookup Γ i = (Γ[i]?).map fun T ↦ T.liftN (i + 1) := rfl

@[simp, grind =] theorem ctxLookup_nil (i : ℕ) : ctxLookup [] i = none := rfl
@[simp, grind =] theorem ctxLookup_cons_zero (A : Term) (Γ : Ctx) :
    ctxLookup (A :: Γ) 0 = some A.wk := rfl
@[simp, grind =] theorem ctxLookup_cons_succ (A : Term) (Γ : Ctx) (i : ℕ) :
    ctxLookup (A :: Γ) (i + 1) = (ctxLookup Γ i).map Term.wk := by
  simp only [ctxLookup_def, List.getElem?_cons_succ, Option.map_map]
  congr 1; funext T; simp only [Function.comp_apply, Term.wk_def, Term.liftN_def, Term.rename_comp]
  rfl

/-! ### Impredicative Dependent Typing Judgement -/

/-- Dependent typing judgement `Γ ⊢ t : A` over global axiom signature `sig` and eliminator mode
`mode`, featuring an impredicative sort `propSort = .sort 0`, predicative universes
`typeSort u = .sort (u + 1)`, proof-irrelevant propositional equality, `castTm`, `eqRec`, and
definitional conversion `Conv`. -/
inductive HasType (mode : ElimMode) (sig : Sig) : Ctx → Term → Term → Prop
  | sort {Γ : Ctx} (u : ℕ) : HasType mode sig Γ (.sort u) (.sort (u + 1))
  | var {Γ : Ctx} {i : ℕ} {T : Term} : ctxLookup Γ i = some T → HasType mode sig Γ (.var i) T
  | ax {Γ : Ctx} {n : ℕ} {T : Term} :
      sig[n]? = some T → T.IsClosed → HasType mode sig Γ (.ax n) T
  | pi {Γ : Ctx} {A B : Term} {u v : ℕ} :
      HasType mode sig Γ A (.sort u) → HasType mode sig (A :: Γ) B (.sort v) →
        HasType mode sig Γ (.pi A B) (.sort (imax u v))
  | lam {Γ : Ctx} {A t B : Term} {u : ℕ} :
      HasType mode sig Γ A (.sort u) → HasType mode sig (A :: Γ) t B →
        HasType mode sig Γ (.lam A t) (.pi A B)
  | app {Γ : Ctx} {f a A B : Term} :
      HasType mode sig Γ f (.pi A B) → HasType mode sig Γ a A →
        HasType mode sig Γ (.app f a) (B.subst0 a)
  | eqTy {Γ : Ctx} {A a b : Term} {u : ℕ} :
      HasType mode sig Γ A (.sort u) → HasType mode sig Γ a A → HasType mode sig Γ b A →
        HasType mode sig Γ (.eqTy A a b) propSort
  | reflTm {Γ : Ctx} {A a : Term} {u : ℕ} :
      HasType mode sig Γ A (.sort u) → HasType mode sig Γ a A →
        HasType mode sig Γ (.reflTm A a) (.eqTy A a a)
  | castTm {Γ : Ctx} {A B e x : Term} :
      mode.AllowsCast → HasType mode sig Γ A propSort → HasType mode sig Γ B propSort →
        HasType mode sig Γ e (.eqTy propSort A B) → HasType mode sig Γ x A →
        HasType mode sig Γ (.castTm A B e x) B
  | eqRec {Γ : Ctx} {A P a b x e : Term} {u v : ℕ} :
      mode.AllowsEqRec → HasType mode sig Γ A (.sort u) →
        HasType mode sig Γ P (arrow A (.sort v)) →
        HasType mode sig Γ a A → HasType mode sig Γ b A →
        HasType mode sig Γ x (.app P a) → HasType mode sig Γ e (.eqTy A a b) →
        HasType mode sig Γ (.eqRec A P a b x e) (.app P b)
  | conv {Γ : Ctx} {t A B : Term} {u : ℕ} :
      HasType mode sig Γ t A → HasType mode sig Γ B (.sort u) → Conv A B → HasType mode sig Γ t B

/-- Inductive well-formedness of a de Bruijn typing context `Γ`: every entry is well-typed as a
sort in the preceding context. -/
inductive CtxWF (mode : ElimMode) (sig : Sig) : Ctx → Prop
  | nil : CtxWF mode sig []
  | cons {Γ : Ctx} {A : Term} {u : ℕ} :
      CtxWF mode sig Γ → HasType mode sig Γ A (.sort u) → CtxWF mode sig (A :: Γ)

/-- Well-formedness of a global axiom signature `sig`: every declared axiom type is closed and
well-typed as a sort in the empty context. -/
def SigWF (mode : ElimMode) (sig : Sig) : Prop :=
  ∀ (n : ℕ) (T : Term), sig[n]? = some T → T.IsClosed ∧ ∃ u, HasType mode sig [] T (.sort u)

/-- Definitional expansion of `SigWF`. -/
theorem sigWF_def (mode : ElimMode) (sig : Sig) :
    SigWF mode sig =
      ∀ (n : ℕ) (T : Term), sig[n]? = some T → T.IsClosed ∧ ∃ u, HasType mode sig [] T (.sort u) :=
  rfl

/-- The empty signature is well-formed in every eliminator mode. -/
@[simp]
theorem sigWF_nil (mode : ElimMode) : SigWF mode [] := by
  intro n T h; simp at h

/-! ### Renaming, Weakening, and Derived Non-Dependent Function Rules -/

/-- A variable renaming `ρ : ℕ → ℕ` maps context `Γ` into context `Δ` when every variable lookup
in `Γ` is preserved (up to `Term.rename ρ`) at `ρ i` in `Δ`. -/
def RenameOk (ρ : ℕ → ℕ) (Γ Δ : Ctx) : Prop :=
  ∀ i T, ctxLookup Γ i = some T → ctxLookup Δ (ρ i) = some (T.rename ρ)

/-- The successor renaming embeds `Γ` into `A :: Γ`. -/
theorem renameOk_succ (A : Term) (Γ : Ctx) : RenameOk Nat.succ Γ (A :: Γ) := by
  intro i T hi
  simp only [ctxLookup_cons_succ, hi, Option.map_some, Term.wk_def]

/-- Lifting a context-respecting renaming preserves `RenameOk` across an extended binder. -/
theorem RenameOk.lift {ρ : ℕ → ℕ} {Γ Δ : Ctx} (hρ : RenameOk ρ Γ Δ) (C : Term) :
    RenameOk (liftRename ρ) (C :: Γ) (C.rename ρ :: Δ) := by
  intro i T hi
  cases i with
  | zero =>
    simp only [ctxLookup_cons_zero, Option.some.injEq] at hi
    subst hi
    simp only [liftRename_zero, ctxLookup_cons_zero, Term.wk_def, Term.rename_comp,
      Option.some.injEq]
    rfl
  | succ i =>
    simp only [ctxLookup_cons_succ, Option.map_eq_some_iff] at hi
    rcases hi with ⟨T₀, hT₀, rfl⟩
    simp only [liftRename_succ, ctxLookup_cons_succ, hρ i T₀ hT₀, Option.map_some,
      Term.wk_def, Term.rename_comp]

/-- Stability of `HasType` under context-respecting de Bruijn renamings. -/
theorem HasType.rename {mode : ElimMode} {sig : Sig} {Γ Δ : Ctx} {t A : Term}
    (ht : HasType mode sig Γ t A) {ρ : ℕ → ℕ} (hρ : RenameOk ρ Γ Δ) :
    HasType mode sig Δ (t.rename ρ) (A.rename ρ) := by
  induction ht generalizing Δ ρ with
  | sort u => exact .sort u
  | var hi => exact .var (hρ _ _ hi)
  | ax hsig hT =>
    rw [hT.rename_eq ρ]
    exact .ax hsig hT
  | pi hA hB ihA ihB => exact .pi (ihA hρ) (ihB (hρ.lift _))
  | lam hA hb ihA ihb => exact .lam (ihA hρ) (ihb (hρ.lift _))
  | app hf ha ihf iha =>
    rw [Term.rename_subst0]
    exact .app (ihf hρ) (iha hρ)
  | eqTy hA ha hb ihA iha ihb => exact .eqTy (ihA hρ) (iha hρ) (ihb hρ)
  | reflTm hA ha ihA iha => exact .reflTm (ihA hρ) (iha hρ)
  | castTm hm hA hB he hx ihA ihB ihe ihx =>
    exact .castTm hm (ihA hρ) (ihB hρ) (ihe hρ) (ihx hρ)
  | eqRec hm hA hP ha hb hx he ihA ihP iha ihb ihx ihe =>
    have ihP' := ihP hρ
    rw [rename_arrow] at ihP'
    exact .eqRec hm (ihA hρ) ihP' (iha hρ) (ihb hρ) (ihx hρ) (ihe hρ)
  | conv ht' hB hc iht ihB => exact .conv (iht hρ) (ihB hρ) (hc.rename ρ)

/-- Weakening rule for `HasType`: prepending `C` to `Γ` shifts free variables via `Term.wk`. -/
theorem HasType.wk {mode : ElimMode} {sig : Sig} {Γ : Ctx} {t A : Term} (C : Term)
    (ht : HasType mode sig Γ t A) : HasType mode sig (C :: Γ) t.wk A.wk :=
  ht.rename (renameOk_succ C Γ)

/-- Derived formation rule for non-dependent function types `arrow A B = .pi A B.wk`. -/
theorem HasType.mkArrow {mode : ElimMode} {sig : Sig} {Γ : Ctx} {A B : Term} {u v : ℕ}
    (hA : HasType mode sig Γ A (.sort u)) (hB : HasType mode sig Γ B (.sort v)) :
    HasType mode sig Γ (arrow A B) (.sort (imax u v)) :=
  .pi hA (hB.wk A)

/-- Derived introduction rule for non-dependent $\lambda$-abstractions into `arrow A B`. -/
theorem HasType.lam_arrow {mode : ElimMode} {sig : Sig} {Γ : Ctx} {A t B : Term} {u : ℕ}
    (hA : HasType mode sig Γ A (.sort u)) (ht : HasType mode sig (A :: Γ) t B.wk) :
    HasType mode sig Γ (.lam A t) (arrow A B) :=
  .lam hA ht

/-- Derived elimination rule for non-dependent function applications of `f : arrow A B`. -/
theorem HasType.app_arrow {mode : ElimMode} {sig : Sig} {Γ : Ctx} {f a A B : Term}
    (hf : HasType mode sig Γ f (arrow A B)) (ha : HasType mode sig Γ a A) :
    HasType mode sig Γ (.app f a) B := by
  simpa only [Term.subst0_wk] using HasType.app hf ha

/-! ### Typing Inversion Lemmas -/

/-- Inversion of typing for universe sorts `.sort u`. -/
theorem hasType_sort_inv {mode : ElimMode} {sig : Sig} {Γ : Ctx} {u : ℕ} {T : Term}
    (h : HasType mode sig Γ (.sort u) T) : Conv (.sort (u + 1)) T := by
  generalize hs : Term.sort u = s at h
  induction h with
  | sort v => cases hs; exact .refl _
  | conv _ _ hc ih => exact (ih hs).trans hc
  | _ => cases hs

/-- Inversion of typing for `Π`-types `.pi A B`. -/
theorem hasType_pi_inv {mode : ElimMode} {sig : Sig} {Γ : Ctx} {A B T : Term}
    (h : HasType mode sig Γ (.pi A B) T) :
    ∃ u v, HasType mode sig Γ A (.sort u) ∧ HasType mode sig (A :: Γ) B (.sort v) ∧
      Conv (.sort (imax u v)) T := by
  generalize hp : Term.pi A B = p at h
  induction h with
  | pi hA hB => cases hp; exact ⟨_, _, hA, hB, .refl _⟩
  | conv _ _ hc ih =>
    rcases ih hp with ⟨u, v, hA, hB, hc'⟩
    exact ⟨u, v, hA, hB, hc'.trans hc⟩
  | _ => cases hp

/-- Inversion of typing for $\lambda$-abstractions `.lam A t`. -/
theorem hasType_lam_inv {mode : ElimMode} {sig : Sig} {Γ : Ctx} {A t T : Term}
    (h : HasType mode sig Γ (.lam A t) T) :
    ∃ u B, HasType mode sig Γ A (.sort u) ∧ HasType mode sig (A :: Γ) t B ∧ Conv (.pi A B) T := by
  generalize hl : Term.lam A t = l at h
  induction h with
  | lam hA ht => cases hl; exact ⟨_, _, hA, ht, .refl _⟩
  | conv _ _ hc ih =>
    rcases ih hl with ⟨u, B, hA, ht, hc'⟩
    exact ⟨u, B, hA, ht, hc'.trans hc⟩
  | _ => cases hl

/-- Inversion of typing for Werner's equality recursor `.eqRec A P a b x e`. -/
theorem hasType_eqRec_inv {mode : ElimMode} {sig : Sig} {Γ : Ctx} {A P a b x e T : Term}
    (h : HasType mode sig Γ (.eqRec A P a b x e) T) :
    mode.AllowsEqRec ∧ ∃ u v, HasType mode sig Γ A (.sort u) ∧
      HasType mode sig Γ P (arrow A (.sort v)) ∧
      HasType mode sig Γ a A ∧ HasType mode sig Γ b A ∧
      HasType mode sig Γ x (.app P a) ∧ HasType mode sig Γ e (.eqTy A a b) ∧
      Conv (.app P b) T := by
  generalize he : Term.eqRec A P a b x e = q at h
  induction h with
  | eqRec hm hA hP ha hb hx heq =>
    cases he
    exact ⟨hm, _, _, hA, hP, ha, hb, hx, heq, .refl _⟩
  | conv _ _ hc ih =>
    rcases ih he with ⟨hm, u, v, hA, hP, ha, hb, hx, heq, hc'⟩
    exact ⟨hm, u, v, hA, hP, ha, hb, hx, heq, hc'.trans hc⟩
  | _ => cases he

/-- No universe sort `.sort u` can inhabit itself (Girard-style type-in-type fails). -/
theorem not_hasType_sort_self {mode : ElimMode} {sig : Sig} {Γ : Ctx} (u : ℕ) :
    ¬ HasType mode sig Γ (.sort u) (.sort u) := by
  intro h
  have hc := conv_sort_iff.mp (hasType_sort_inv h)
  omega

/-! ### Werner's Normalization Conjecture (Conjecture 3.14, LMCS 2008) -/

/-- Statement of Werner's normalization conjecture (Conjecture 3.14 of Werner, LMCS 2008): every
well-typed term in a well-formed context of the impredicative type theory with proof-irrelevant
propositional equality (`ElimMode.wernerEqRec`, empty axiom signature `[]`) reduces to a normal
form under `ConvStep`. -/
def WernerNormalizationConjecture : Prop :=
  ∀ (Γ : Ctx) (t A : Term),
    CtxWF .wernerEqRec [] Γ → HasType .wernerEqRec [] Γ t A →
      ∃ u, HasNormalForm ConvStep t u

/-- Definitional expansion of `WernerNormalizationConjecture`. -/
theorem wernerNormalizationConjecture_def :
    WernerNormalizationConjecture =
      ∀ (Γ : Ctx) (t A : Term),
        CtxWF .wernerEqRec [] Γ → HasType .wernerEqRec [] Γ t A →
          ∃ u, HasNormalForm ConvStep t u := rfl

/-! ### Implementing `cast` via `Eq_rec` and the Motive Typo in `lmcs20.tex` Line 232 -/

/-- Repaired definition of `cast A B e x` in terms of Werner's equality recursor `eqRec`, using the
identity motive $\lambda a : \mathsf{Prop}.\,a$ (`Term.lam propSort (.var 0)`) of type
$\mathsf{Prop} \to \mathsf{Prop}$. -/
def castDerived (A B e x : Term) : Term :=
  .eqRec propSort (.lam propSort (.var 0)) A B x e

/-- Definitional expansion of `castDerived`. -/
theorem castDerived_def (A B e x : Term) :
    castDerived A B e x = .eqRec propSort (.lam propSort (.var 0)) A B x e := rfl

/-- Syntactic weak-head contraction of `castDerived A A e x` to `x`. -/
theorem whStep_castDerived_refl (A e x : Term) : WhStep (castDerived A A e x) x :=
  .eqRec_refl propSort (.lam propSort (.var 0)) A x e

/-- Full syntactic contraction of `castDerived A A e x` to `x`. -/
theorem synStep_castDerived_refl (A e x : Term) : SynStep (castDerived A A e x) x :=
  (whStep_castDerived_refl A e x).to_synStep

/-- Conversion-based contraction of `castDerived A B e x` to `x` whenever `Conv A B`. -/
theorem convStep_castDerived_conv {A B : Term} (e x : Term) (hAB : Conv A B) :
    ConvStep (castDerived A B e x) x :=
  .eqRec_conv propSort (.lam propSort (.var 0)) x e hAB

/-- Derived typing rule for `castDerived`: in any eliminator mode admitting `eqRec`,
`castDerived A B e x : B` whenever `A, B : Prop`, `e : A =_Prop B`, and `x : A`. -/
theorem HasType.castDerived {mode : ElimMode} {sig : Sig} {Γ : Ctx} {A B e x : Term}
    (hm : mode.AllowsEqRec) (hA : HasType mode sig Γ A propSort)
    (hB : HasType mode sig Γ B propSort)
    (he : HasType mode sig Γ e (.eqTy propSort A B)) (hx : HasType mode sig Γ x A) :
    HasType mode sig Γ (_root_.Papers.arxiv_1911_08174.castDerived A B e x) B := by
  have hProp : HasType mode sig Γ propSort (typeSort 0) := .sort 0
  have hP : HasType mode sig Γ (.lam propSort (.var 0)) (arrow propSort propSort) :=
    .lam_arrow (B := propSort) hProp (.var rfl)
  have hx' : HasType mode sig Γ x (.app (.lam propSort (.var 0)) A) :=
    .conv hx (.app hP hA) (.symm (.beta propSort (.var 0) A))
  have hrec :
      HasType mode sig Γ (_root_.Papers.arxiv_1911_08174.castDerived A B e x)
        (.app (.lam propSort (.var 0)) B) :=
    .eqRec hm hProp hP hA hB hx' he
  exact .conv hrec hB (.beta propSort (.var 0) B)

/-- Literal term from `lmcs20.tex` line 232, `\Eqrec \Prop {(\lam a A \Prop)} A B x e`, where the
lambda binder domain is erroneously written `A` instead of `\Prop`. -/
def paperCastTypo (A B e x : Term) : Term :=
  .eqRec propSort (.lam A propSort) A B x e

/-- Definitional expansion of `paperCastTypo`. -/
theorem paperCastTypo_def (A B e x : Term) :
    paperCastTypo A B e x = .eqRec propSort (.lam A propSort) A B x e := rfl

/-- Counterexample showing that `paperCastTypo A B e x` is ill-typed in every eliminator mode,
signature, context, and expected type whenever `A` is not convertible to `propSort` (in particular,
for the concrete impredicative proposition `A = .pi propSort (.var 0)`). -/
theorem not_hasType_paperCastTypo {mode : ElimMode} {sig : Sig} {Γ : Ctx} {A B e x T : Term}
    (hA : ¬ Conv A propSort) : ¬ HasType mode sig Γ (paperCastTypo A B e x) T := by
  intro h
  rcases hasType_eqRec_inv h with ⟨_, _, v, _, hP, _, _, _, _, _⟩
  rcases hasType_lam_inv hP with ⟨_, C, _, hC, hcPi⟩
  have hCDom : Conv A propSort := (conv_pi_iff.mp hcPi).1
  exact hA hCDom

/-- Concrete specialization of `not_hasType_paperCastTypo` at the closed proposition
$\bot = \Pi\,X:\mathsf{Prop}.\,X$, which is well-typed of type `propSort` in the empty context yet
makes `paperCastTypo` ill-typed. -/
theorem not_hasType_paperCastTypo_bot {mode : ElimMode} {sig : Sig} {Γ : Ctx} {B e x T : Term} :
    ¬ HasType mode sig Γ (paperCastTypo (.pi propSort (.var 0)) B e x) T :=
  not_hasType_paperCastTypo fun h ↦ not_conv_sort_pi 0 propSort (.var 0) h.symm

end Papers.arxiv_1911_08174
