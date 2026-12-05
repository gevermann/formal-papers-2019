module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan V. Latkin, "The complexity of the
   first-order theory of pure equality", arXiv:1907.04521, https://arxiv.org/abs/1907.04521,
   DOI: https://doi.org/10.32523/2077-9879-2022-13-1-44-68. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_1907_04521.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Syntax.PrefixParser
import Mathlib.Tactic.Positivity

/-!
# Prefix-Token Encoding and Polynomial-Time Constructors for Boolean Algebra Formulas

This module provides injective prefix-token bit-string encodings `encBAVar`, `encBATerm`, and
`encBAFormula` for the Boolean algebra syntax of `arXiv:1907.04521`, together with `@[fun_prop]`
polynomial-time computability rules for all term, tuple-circuit, and quantifier constructors used in
building `Ω(X, P)` (`PolyTimeOmega.lean`, Corollary 5).
-/

public section

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace Papers.arxiv_1907_04521

/-! ## Prefix-token bit encodings `encBAVar`, `encBATerm`, and `encBAFormula` -/

private def bavarKindIndex : BAVarKind → ℕ
  | .x => 0 | .z => 1 | .q => 2 | .d => 3 | .f => 4 | .u => 5
  | .w => 6 | .g => 7 | .h => 8 | .v => 9 | .a => 10 | .b => 11

private theorem bavarKindIndex_injective : Function.Injective bavarKindIndex :=
  fun k₁ k₂ h => by cases k₁ <;> cases k₂ <;> simp_all [bavarKindIndex]

instance instFintypeBAVarKind : Fintype BAVarKind :=
  ⟨{.x, .z, .q, .d, .f, .u, .w, .g, .h, .v, .a, .b}, fun k => by cases k <;> simp⟩

/-- Unary encoding of `BAVarKind`. -/
def encBAVarKind : BAVarKind ↪ List Bool :=
  ⟨fun k => encUnary (bavarKindIndex k), encUnary.injective.comp bavarKindIndex_injective⟩

/-- Binary-subscript structure encoding of `BAVar`. -/
enc_structure encBAVar : BAVar where
  kind : encBAVarKind, idx1 : encNat, idx2 : encNat

/-- Unified expression syntax for prefix-token encoding of `BATerm` and `BAFormula`. -/
inductive BAExpr where
  | tVar (v : BAVar)
  | tZero
  | tOne
  | tCompl (e : BAExpr)
  | tInter (e₁ e₂ : BAExpr)
  | tUnion (e₁ e₂ : BAExpr)
  | fEq (e₁ e₂ : BAExpr)
  | fNeg (e : BAExpr)
  | fConj (e₁ e₂ : BAExpr)
  | fDisj (e₁ e₂ : BAExpr)
  | fImp (e₁ e₂ : BAExpr)
  | fAll (v : BAVar) (e : BAExpr)
  | fEx (v : BAVar) (e : BAExpr)
  deriving DecidableEq, Inhabited

/-- Embed `BATerm` into `BAExpr`. -/
def BATerm.toExpr : BATerm → BAExpr
  | .var v => .tVar v
  | .zero => .tZero
  | .one => .tOne
  | .compl t => .tCompl t.toExpr
  | .inter t₁ t₂ => .tInter t₁.toExpr t₂.toExpr
  | .union t₁ t₂ => .tUnion t₁.toExpr t₂.toExpr

/-- Embed `BAFormula` into `BAExpr`. -/
def BAFormula.toExpr : BAFormula → BAExpr
  | .eq t₁ t₂ => .fEq t₁.toExpr t₂.toExpr
  | .neg φ => .fNeg φ.toExpr
  | .conj φ ψ => .fConj φ.toExpr ψ.toExpr
  | .disj φ ψ => .fDisj φ.toExpr ψ.toExpr
  | .imp φ ψ => .fImp φ.toExpr ψ.toExpr
  | .all v φ => .fAll v φ.toExpr
  | .ex v φ => .fEx v φ.toExpr

private theorem BATerm.toExpr_injective : Function.Injective BATerm.toExpr := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | var _ | zero | one => cases t₂ <;> simp_all [BATerm.toExpr]
  | compl _ ih =>
    cases t₂ <;> simp only [BATerm.toExpr, BAExpr.tCompl.injEq, BATerm.compl.injEq,
      reduceCtorEq] at h ⊢
    exact ih h
  | inter _ _ ih₁ ih₂ =>
    cases t₂ <;> simp only [BATerm.toExpr, BAExpr.tInter.injEq, BATerm.inter.injEq,
      reduceCtorEq] at h ⊢
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | union _ _ ih₁ ih₂ =>
    cases t₂ <;> simp only [BATerm.toExpr, BAExpr.tUnion.injEq, BATerm.union.injEq,
      reduceCtorEq] at h ⊢
    exact ⟨ih₁ h.1, ih₂ h.2⟩

private theorem BAFormula.toExpr_injective : Function.Injective BAFormula.toExpr := by
  intro φ₁ φ₂ h
  induction φ₁ generalizing φ₂ with
  | eq _ _ =>
    cases φ₂ <;> simp only [BAFormula.toExpr, BAExpr.fEq.injEq, BAFormula.eq.injEq,
      reduceCtorEq] at h ⊢
    exact ⟨BATerm.toExpr_injective h.1, BATerm.toExpr_injective h.2⟩
  | neg _ ih =>
    cases φ₂ <;> simp only [BAFormula.toExpr, BAExpr.fNeg.injEq, BAFormula.neg.injEq,
      reduceCtorEq] at h ⊢
    exact ih h
  | conj _ _ ih₁ ih₂ =>
    cases φ₂ <;> simp only [BAFormula.toExpr, BAExpr.fConj.injEq, BAFormula.conj.injEq,
      reduceCtorEq] at h ⊢
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | disj _ _ ih₁ ih₂ =>
    cases φ₂ <;> simp only [BAFormula.toExpr, BAExpr.fDisj.injEq, BAFormula.disj.injEq,
      reduceCtorEq] at h ⊢
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | imp _ _ ih₁ ih₂ =>
    cases φ₂ <;> simp only [BAFormula.toExpr, BAExpr.fImp.injEq, BAFormula.imp.injEq,
      reduceCtorEq] at h ⊢
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | all _ _ ih =>
    cases φ₂ <;> simp only [BAFormula.toExpr, BAExpr.fAll.injEq, BAFormula.all.injEq,
      reduceCtorEq] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | ex _ _ ih =>
    cases φ₂ <;> simp only [BAFormula.toExpr, BAExpr.fEx.injEq, BAFormula.ex.injEq,
      reduceCtorEq] at h ⊢
    exact ⟨h.1, ih h.2⟩

/-- Node kind for prefix serialization of `BAExpr`. -/
inductive BANodeKind where
  | tVar | tZero | tOne | tCompl | tInter | tUnion
  | fEq | fNeg | fConj | fDisj | fImp | fAll | fEx
  deriving DecidableEq, Inhabited

private def baNodeKindIndex : BANodeKind → ℕ
  | .tVar => 0 | .tZero => 1 | .tOne => 2 | .tCompl => 3 | .tInter => 4 | .tUnion => 5
  | .fEq => 6 | .fNeg => 7 | .fConj => 8 | .fDisj => 9 | .fImp => 10 | .fAll => 11 | .fEx => 12

private theorem baNodeKindIndex_injective : Function.Injective baNodeKindIndex :=
  fun k₁ k₂ h => by cases k₁ <;> cases k₂ <;> simp_all [baNodeKindIndex]

instance instFintypeBANodeKind : Fintype BANodeKind :=
  ⟨{.tVar, .tZero, .tOne, .tCompl, .tInter, .tUnion, .fEq, .fNeg, .fConj, .fDisj, .fImp, .fAll,
    .fEx}, fun k => by cases k <;> simp⟩

/-- Unary encoding of `BANodeKind`. -/
def encBANodeKind : BANodeKind ↪ List Bool :=
  ⟨fun k => encUnary (baNodeKindIndex k), encUnary.injective.comp baNodeKindIndex_injective⟩

/-- Prefix token of a `BAExpr`. -/
structure BAToken where
  /-- Constructor kind. -/
  kind : BANodeKind
  /-- Variable payload (`default` when unused). -/
  var : BAVar
  deriving DecidableEq, Inhabited

/-- Structure encoding of `BAToken`. -/
enc_structure encBAToken : BAToken where
  kind : encBANodeKind, var : encBAVar

/-- Framed list encoding of `List BAToken`. -/
abbrev encBATokenList : List BAToken ↪ List Bool := encList encBAToken

/-- Prefix-order token serialization of `BAExpr`. -/
def baExprTokens : BAExpr → List BAToken
  | .tVar v => [⟨.tVar, v⟩]
  | .tZero => [⟨.tZero, default⟩]
  | .tOne => [⟨.tOne, default⟩]
  | .tCompl e => ⟨.tCompl, default⟩ :: baExprTokens e
  | .tInter e₁ e₂ => ⟨.tInter, default⟩ :: (baExprTokens e₁ ++ baExprTokens e₂)
  | .tUnion e₁ e₂ => ⟨.tUnion, default⟩ :: (baExprTokens e₁ ++ baExprTokens e₂)
  | .fEq e₁ e₂ => ⟨.fEq, default⟩ :: (baExprTokens e₁ ++ baExprTokens e₂)
  | .fNeg e => ⟨.fNeg, default⟩ :: baExprTokens e
  | .fConj e₁ e₂ => ⟨.fConj, default⟩ :: (baExprTokens e₁ ++ baExprTokens e₂)
  | .fDisj e₁ e₂ => ⟨.fDisj, default⟩ :: (baExprTokens e₁ ++ baExprTokens e₂)
  | .fImp e₁ e₂ => ⟨.fImp, default⟩ :: (baExprTokens e₁ ++ baExprTokens e₂)
  | .fAll v e => ⟨.fAll, v⟩ :: baExprTokens e
  | .fEx v e => ⟨.fEx, v⟩ :: baExprTokens e

private def readBAToken : BAToken → Option (Cslib.PrefixParser.Step BAExpr)
  | tk =>
    match tk.kind with
    | .tVar => some (.atom (.tVar tk.var))
    | .tZero => if tk.var == default then some (.atom .tZero) else none
    | .tOne => if tk.var == default then some (.atom .tOne) else none
    | .tCompl => if tk.var == default then some (.unary .tCompl) else none
    | .tInter => if tk.var == default then some (.binary .tInter) else none
    | .tUnion => if tk.var == default then some (.binary .tUnion) else none
    | .fEq => if tk.var == default then some (.binary .fEq) else none
    | .fNeg => if tk.var == default then some (.unary .fNeg) else none
    | .fConj => if tk.var == default then some (.binary .fConj) else none
    | .fDisj => if tk.var == default then some (.binary .fDisj) else none
    | .fImp => if tk.var == default then some (.binary .fImp) else none
    | .fAll => some (.unary (.fAll tk.var))
    | .fEx => some (.unary (.fEx tk.var))

private theorem parseFuel_baExprTokens (e : BAExpr) (rest : List BAToken) (fuel : ℕ)
    (hf : (baExprTokens e).length ≤ fuel) :
    Cslib.PrefixParser.parseFuel readBAToken fuel (baExprTokens e ++ rest) = some (e, rest) := by
  induction e generalizing fuel rest with
  | tVar _ | tZero | tOne =>
    cases fuel <;> simp_all [baExprTokens, Cslib.PrefixParser.parseFuel, readBAToken]
  | tCompl e ih | fNeg e ih | fAll _ e ih | fEx _ e ih =>
    cases fuel with
    | zero => simp [baExprTokens] at hf
    | succ fuel =>
      simp only [baExprTokens, List.length_cons] at hf
      simp only [baExprTokens, List.cons_append, Cslib.PrefixParser.parseFuel, readBAToken,
        beq_self_eq_true, ↓reduceIte]
      rw [ih rest fuel (Nat.le_of_succ_le_succ hf)]
      rfl
  | tInter e₁ e₂ ih₁ ih₂ | tUnion e₁ e₂ ih₁ ih₂ | fEq e₁ e₂ ih₁ ih₂
  | fConj e₁ e₂ ih₁ ih₂ | fDisj e₁ e₂ ih₁ ih₂ | fImp e₁ e₂ ih₁ ih₂ =>
    cases fuel with
    | zero => simp [baExprTokens] at hf
    | succ fuel =>
      simp only [baExprTokens, List.length_cons, List.length_append] at hf
      simp only [baExprTokens, List.cons_append, List.append_assoc,
        Cslib.PrefixParser.parseFuel, readBAToken, beq_self_eq_true, ↓reduceIte]
      rw [ih₁ (baExprTokens e₂ ++ rest) fuel
        ((Nat.le_add_right _ _).trans (Nat.le_of_succ_le_succ hf))]
      dsimp only [Bind.bind, Option.bind]
      rw [ih₂ rest fuel ((Nat.le_add_left _ _).trans (Nat.le_of_succ_le_succ hf))]
      rfl

private theorem baExprTokens_injective : Function.Injective baExprTokens := fun e₁ e₂ h =>
  (Cslib.PrefixParser.append_injective parseFuel_baExprTokens (rest := []) (rest' := [])
    (by simpa using h)).1

/-- Prefix-token serialization of `BATerm`. -/
def baTermTokens (t : BATerm) : List BAToken :=
  baExprTokens t.toExpr

/-- Prefix-token serialization of `BAFormula`. -/
def baFormulaTokens (φ : BAFormula) : List BAToken :=
  baExprTokens φ.toExpr

/-- Injective prefix-token encoding of `BATerm`. -/
def encBATerm : BATerm ↪ List Bool :=
  ⟨fun t => encBATokenList (baTermTokens t),
    fun _ _ h => BATerm.toExpr_injective (baExprTokens_injective (encBATokenList.injective h))⟩

/-- Injective prefix-token encoding of `BAFormula`. -/
def encBAFormula : BAFormula ↪ List Bool :=
  ⟨fun φ => encBATokenList (baFormulaTokens φ),
    fun _ _ h => BAFormula.toExpr_injective (baExprTokens_injective (encBATokenList.injective h))⟩

/-! ### Encoding length bounds for variable kinds and single quantifiers -/

theorem length_encBAVarKind_le (kd : BAVarKind) : (encBAVarKind kd).length ≤ 12 := by
  change (List.replicate (bavarKindIndex kd) true).length ≤ 12
  cases kd <;> simp [bavarKindIndex]

theorem length_encBANodeKind_le (kd : BANodeKind) : (encBANodeKind kd).length ≤ 13 := by
  change (List.replicate (baNodeKindIndex kd) true).length ≤ 13
  cases kd <;> simp [baNodeKindIndex]

theorem length_encBAFormula_all (v : BAVar) (ψ : BAFormula) :
    (encBAFormula (.all v ψ)).length ≤
      (encBAFormula ψ).length + 2 * (encBAVar v).length + 60 := by
  simp only [encBAFormula, encBATokenList, Function.Embedding.coeFn_mk, baFormulaTokens,
    BAFormula.toExpr, baExprTokens, encList_cons, List.length_append, length_frame,
    encBAToken_apply, encBATokenFields, length_encPair]
  have hkLe := length_encBANodeKind_le .fAll
  omega

theorem length_encBAFormula_ex (v : BAVar) (ψ : BAFormula) :
    (encBAFormula (.ex v ψ)).length ≤
      (encBAFormula ψ).length + 2 * (encBAVar v).length + 60 := by
  simp only [encBAFormula, encBATokenList, Function.Embedding.coeFn_mk, baFormulaTokens,
    BAFormula.toExpr, baExprTokens, encList_cons, List.length_append, length_frame,
    encBAToken_apply, encBATokenFields, length_encPair]
  have hkLe := length_encBANodeKind_le .fEx
  omega

/-! ## Polynomial-time constructors for `BATerm` and `BAFormula` -/

section PolyTimeBAConstructors

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop]
private theorem poly_baTermTokens :
    ComputableInPolyTime baTermTokens encBATerm encBATokenList :=
  of_eq fun _ => rfl

@[fun_prop]
private theorem poly_baFormulaTokens :
    ComputableInPolyTime baFormulaTokens encBAFormula encBATokenList :=
  of_eq fun _ => rfl

private theorem poly_of_baTermTokens {f : γ → BATerm} {l : γ → List BAToken}
    (hl : ComputableInPolyTime l encIn encBATokenList) (h : ∀ x, baTermTokens (f x) = l x) :
    ComputableInPolyTime f encIn encBATerm :=
  hl.of_enc_eq fun x => by change encBATokenList (baTermTokens (f x)) = _; rw [h]

private theorem poly_of_baFormulaTokens {f : γ → BAFormula} {l : γ → List BAToken}
    (hl : ComputableInPolyTime l encIn encBATokenList) (h : ∀ x, baFormulaTokens (f x) = l x) :
    ComputableInPolyTime f encIn encBAFormula :=
  hl.of_enc_eq fun x => by change encBATokenList (baFormulaTokens (f x)) = _; rw [h]

@[fun_prop]
theorem poly_bavarTerm {v : γ → BAVar} (hv : ComputableInPolyTime v encIn encBAVar) :
    ComputableInPolyTime (fun x => BATerm.var (v x)) encIn encBATerm :=
  poly_of_baTermTokens (l := fun x => [⟨.tVar, v x⟩]) (by fun_prop) fun _ => rfl

@[fun_prop]
theorem poly_boolTerm : ComputableInPolyTime boolTerm encBool encBATerm :=
  of_finite boolTerm

@[fun_prop]
theorem poly_complTerm {t : γ → BATerm} (ht : ComputableInPolyTime t encIn encBATerm) :
    ComputableInPolyTime (fun x => BATerm.compl (t x)) encIn encBATerm :=
  poly_of_baTermTokens (l := fun x => ⟨.tCompl, default⟩ :: baTermTokens (t x))
    (by fun_prop) fun _ => rfl

@[fun_prop]
theorem poly_interTerm {t₁ t₂ : γ → BATerm}
    (h₁ : ComputableInPolyTime t₁ encIn encBATerm)
    (h₂ : ComputableInPolyTime t₂ encIn encBATerm) :
    ComputableInPolyTime (fun x => BATerm.inter (t₁ x) (t₂ x)) encIn encBATerm :=
  poly_of_baTermTokens
    (l := fun x => ⟨.tInter, default⟩ :: (baTermTokens (t₁ x) ++ baTermTokens (t₂ x)))
    (by fun_prop) fun _ => rfl

@[fun_prop]
theorem poly_unionTerm {t₁ t₂ : γ → BATerm}
    (h₁ : ComputableInPolyTime t₁ encIn encBATerm)
    (h₂ : ComputableInPolyTime t₂ encIn encBATerm) :
    ComputableInPolyTime (fun x => BATerm.union (t₁ x) (t₂ x)) encIn encBATerm :=
  poly_of_baTermTokens
    (l := fun x => ⟨.tUnion, default⟩ :: (baTermTokens (t₁ x) ++ baTermTokens (t₂ x)))
    (by fun_prop) fun _ => rfl

@[fun_prop]
theorem poly_baXor {t₁ t₂ : γ → BATerm}
    (h₁ : ComputableInPolyTime t₁ encIn encBATerm)
    (h₂ : ComputableInPolyTime t₂ encIn encBATerm) :
    ComputableInPolyTime (fun x => baXor (t₁ x) (t₂ x)) encIn encBATerm := by
  have h : ComputableInPolyTime
      (fun x => BATerm.union (.inter (t₁ x) (.compl (t₂ x))) (.inter (.compl (t₁ x)) (t₂ x)))
      encIn encBATerm := by fun_prop
  exact h.of_enc_eq fun _ => rfl

@[fun_prop]
theorem poly_formEq {t₁ t₂ : γ → BATerm}
    (h₁ : ComputableInPolyTime t₁ encIn encBATerm)
    (h₂ : ComputableInPolyTime t₂ encIn encBATerm) :
    ComputableInPolyTime (fun x => BAFormula.eq (t₁ x) (t₂ x)) encIn encBAFormula :=
  poly_of_baFormulaTokens
    (l := fun x => ⟨.fEq, default⟩ :: (baTermTokens (t₁ x) ++ baTermTokens (t₂ x)))
    (by fun_prop) fun _ => rfl

@[fun_prop]
theorem poly_formNeg {φ : γ → BAFormula}
    (hφ : ComputableInPolyTime φ encIn encBAFormula) :
    ComputableInPolyTime (fun x => BAFormula.neg (φ x)) encIn encBAFormula :=
  poly_of_baFormulaTokens (l := fun x => ⟨.fNeg, default⟩ :: baFormulaTokens (φ x))
    (by fun_prop) fun _ => rfl

@[fun_prop]
theorem poly_formConj {φ ψ : γ → BAFormula}
    (hφ : ComputableInPolyTime φ encIn encBAFormula)
    (hψ : ComputableInPolyTime ψ encIn encBAFormula) :
    ComputableInPolyTime (fun x => BAFormula.conj (φ x) (ψ x)) encIn encBAFormula :=
  poly_of_baFormulaTokens
    (l := fun x => ⟨.fConj, default⟩ :: (baFormulaTokens (φ x) ++ baFormulaTokens (ψ x)))
    (by fun_prop) fun _ => rfl

@[fun_prop]
theorem poly_formDisj {φ ψ : γ → BAFormula}
    (hφ : ComputableInPolyTime φ encIn encBAFormula)
    (hψ : ComputableInPolyTime ψ encIn encBAFormula) :
    ComputableInPolyTime (fun x => BAFormula.disj (φ x) (ψ x)) encIn encBAFormula :=
  poly_of_baFormulaTokens
    (l := fun x => ⟨.fDisj, default⟩ :: (baFormulaTokens (φ x) ++ baFormulaTokens (ψ x)))
    (by fun_prop) fun _ => rfl

@[fun_prop]
theorem poly_formImp {φ ψ : γ → BAFormula}
    (hφ : ComputableInPolyTime φ encIn encBAFormula)
    (hψ : ComputableInPolyTime ψ encIn encBAFormula) :
    ComputableInPolyTime (fun x => BAFormula.imp (φ x) (ψ x)) encIn encBAFormula :=
  poly_of_baFormulaTokens
    (l := fun x => ⟨.fImp, default⟩ :: (baFormulaTokens (φ x) ++ baFormulaTokens (ψ x)))
    (by fun_prop) fun _ => rfl

@[fun_prop]
theorem poly_formAll {v : γ → BAVar} {φ : γ → BAFormula}
    (hv : ComputableInPolyTime v encIn encBAVar)
    (hφ : ComputableInPolyTime φ encIn encBAFormula) :
    ComputableInPolyTime (fun x => BAFormula.all (v x) (φ x)) encIn encBAFormula :=
  poly_of_baFormulaTokens (l := fun x => ⟨.fAll, v x⟩ :: baFormulaTokens (φ x))
    (by fun_prop) fun _ => rfl

@[fun_prop]
theorem poly_formEx {v : γ → BAVar} {φ : γ → BAFormula}
    (hv : ComputableInPolyTime v encIn encBAVar)
    (hφ : ComputableInPolyTime φ encIn encBAFormula) :
    ComputableInPolyTime (fun x => BAFormula.ex (v x) (φ x)) encIn encBAFormula :=
  poly_of_baFormulaTokens (l := fun x => ⟨.fEx, v x⟩ :: baFormulaTokens (φ x))
    (by fun_prop) fun _ => rfl

@[fun_prop]
theorem poly_baLt {t₁ t₂ : γ → BATerm}
    (h₁ : ComputableInPolyTime t₁ encIn encBATerm)
    (h₂ : ComputableInPolyTime t₂ encIn encBATerm) :
    ComputableInPolyTime (fun x => baLt (t₁ x) (t₂ x)) encIn encBAFormula := by
  have hz : ComputableInPolyTime (fun _ : γ => BATerm.zero) encIn encBATerm := const BATerm.zero
  have ho : ComputableInPolyTime (fun _ : γ => BATerm.one) encIn encBATerm := const BATerm.one
  have h : ComputableInPolyTime
      (fun x => BAFormula.conj (.eq (t₁ x) .zero) (.eq (t₂ x) .one))
      encIn encBAFormula := by fun_prop
  exact h.of_enc_eq fun _ => rfl

end PolyTimeBAConstructors

private theorem baBigInter_eq_foldl_reverse (ts : List BATerm) :
    baBigInter ts =
      if ts.isEmpty then .one
      else ts.reverse.tail.foldl (fun acc t => .inter t acc) (ts.reverse.headD .one) := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    cases rest with
    | nil => rfl
    | cons t₂ tail =>
      have hne : (t₂ :: tail).reverse ≠ [] := by simp
      rcases hrev : (t₂ :: tail).reverse with _ | ⟨last, revTail⟩
      · exact absurd hrev hne
      · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.reverse_cons, hrev,
          List.cons_append, List.tail_cons, List.headD_cons, List.foldl_append, List.foldl_cons,
          List.foldl_nil, baBigInter_cons_cons] at ih ⊢
        rw [ih]

@[fun_prop]
theorem poly_baBigInter :
    ComputableInPolyTime baBigInter (encList encBATerm) encBATerm := by
  have hrev : ComputableInPolyTime List.reverse (encList encBATerm) (encList encBATerm) :=
    listReverse encBATerm
  have htail : ComputableInPolyTime (fun ts : List BATerm => ts.reverse.tail)
      (encList encBATerm) (encList encBATerm) := (listTail encBATerm).comp hrev
  have hhead : ComputableInPolyTime (fun ts : List BATerm => ts.reverse.headD BATerm.one)
      (encList encBATerm) encBATerm := listHeadDWithInput hrev (const BATerm.one)
  let cTok := (encBATokenList [⟨.tInter, default⟩]).length
  have hfold : ComputableInPolyTime
      (fun ts : List BATerm =>
        ts.reverse.tail.foldl (fun acc t => .inter t acc) (ts.reverse.headD BATerm.one))
      (encList encBATerm) encBATerm :=
    foldlWith_of_bounded_growth (encP := encBool) (par := fun _ : List BATerm => false)
      (step := fun _ acc t => .inter t acc) (const false) htail hhead
      (by fun_prop)
      (growth := fun ts => (encList encBATerm ts).length + cTok)
      (PolyBounded.self.add (.const cTok))
      (fun ts acc t hmem => by
        have htMem : t ∈ ts := List.mem_reverse.mp (List.mem_of_mem_tail hmem)
        have htLe := length_le_encList_of_mem encBATerm htMem
        have hlen : (encBATerm (.inter t acc)).length =
            (encBATerm t).length + (encBATerm acc).length + cTok := by
          dsimp only [cTok, encBATokenList]
          simp only [encBATerm, encBATokenList, Function.Embedding.coeFn_mk, baTermTokens,
            BATerm.toExpr, baExprTokens, encList_cons, encList_append, encList_nil,
            List.append_nil, List.length_append]
          omega
        omega)
  have hfull : ComputableInPolyTime
      (fun ts : List BATerm =>
        if ts.isEmpty then BATerm.one
        else ts.reverse.tail.foldl (fun acc t => .inter t acc) (ts.reverse.headD BATerm.one))
      (encList encBATerm) encBATerm := by
    have hone : ComputableInPolyTime (fun _ : List BATerm => BATerm.one)
        (encList encBATerm) encBATerm := const BATerm.one
    fun_prop
  exact hfull.of_enc_eq fun ts => by rw [baBigInter_eq_foldl_reverse]

private theorem baIncTuple_eq_map_range (ts : List BATerm) :
    baIncTuple ts =
      (List.range ts.length).map fun i =>
        let d := ts.drop i
        baXor (d.headD .zero) (baBigInter d.tail) := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.drop_zero, List.headD_cons, List.tail_cons, baIncTuple_cons, Function.comp_def,
      List.drop_succ_cons]
    rw [← ih]

private theorem baDecTuple_eq_map_range (ts : List BATerm) :
    baDecTuple ts =
      (List.range ts.length).map fun i =>
        let d := ts.drop i
        baXor (d.headD .zero) (baBigInter (d.tail.map .compl)) := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.drop_zero, List.headD_cons, List.tail_cons, baDecTuple_cons, Function.comp_def,
      List.drop_succ_cons]
    rw [← ih]

@[fun_prop]
theorem poly_baIncTuple :
    ComputableInPolyTime baIncTuple (encList encBATerm) (encList encBATerm) := by
  have h : ComputableInPolyTime
      (fun ts : List BATerm =>
        (List.range ts.length).map fun i =>
          baXor ((ts.drop i).headD BATerm.zero) (baBigInter (ts.drop i).tail))
      (encList encBATerm) (encList encBATerm) := by
    apply mapWithInput (range.comp (length (enc := encBATerm)))
    have hd : ComputableInPolyTime (fun p : List BATerm × ℕ => p.1.drop p.2)
        (encPair (encList encBATerm) encUnary) (encList encBATerm) := by fun_prop
    have hh : ComputableInPolyTime (fun p : List BATerm × ℕ => (p.1.drop p.2).headD BATerm.zero)
        (encPair (encList encBATerm) encUnary) encBATerm :=
      listHeadDWithInput hd (const BATerm.zero)
    have ht : ComputableInPolyTime (fun p : List BATerm × ℕ => (p.1.drop p.2).tail)
        (encPair (encList encBATerm) encUnary) (encList encBATerm) :=
      (listTail encBATerm).comp hd
    fun_prop
  exact h.of_enc_eq fun ts => by rw [baIncTuple_eq_map_range]

@[fun_prop]
theorem poly_baDecTuple :
    ComputableInPolyTime baDecTuple (encList encBATerm) (encList encBATerm) := by
  have h : ComputableInPolyTime
      (fun ts : List BATerm =>
        (List.range ts.length).map fun i =>
          baXor ((ts.drop i).headD BATerm.zero) (baBigInter ((ts.drop i).tail.map .compl)))
      (encList encBATerm) (encList encBATerm) := by
    apply mapWithInput (range.comp (length (enc := encBATerm)))
    have hd : ComputableInPolyTime (fun p : List BATerm × ℕ => p.1.drop p.2)
        (encPair (encList encBATerm) encUnary) (encList encBATerm) := by fun_prop
    have hh : ComputableInPolyTime (fun p : List BATerm × ℕ => (p.1.drop p.2).headD BATerm.zero)
        (encPair (encList encBATerm) encUnary) encBATerm :=
      listHeadDWithInput hd (const BATerm.zero)
    have ht : ComputableInPolyTime (fun p : List BATerm × ℕ => (p.1.drop p.2).tail.map .compl)
        (encPair (encList encBATerm) encUnary) (encList encBATerm) :=
      mapWithInput ((listTail encBATerm).comp hd) (by fun_prop)
    fun_prop
  exact h.of_enc_eq fun ts => by rw [baDecTuple_eq_map_range]

private theorem baBigConj_eq_foldl_reverse (fs : List BAFormula) :
    baBigConj fs =
      if fs.isEmpty then .eq .zero .zero
      else fs.reverse.tail.foldl (fun acc φ => .conj φ acc)
        (fs.reverse.headD (.eq .zero .zero)) := by
  induction fs with
  | nil => rfl
  | cons φ rest ih =>
    cases rest with
    | nil => rfl
    | cons ψ tail =>
      have hne : (ψ :: tail).reverse ≠ [] := by simp
      rcases hrev : (ψ :: tail).reverse with _ | ⟨last, revTail⟩
      · exact absurd hrev hne
      · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.reverse_cons, hrev,
          List.cons_append, List.tail_cons, List.headD_cons, List.foldl_append, List.foldl_cons,
          List.foldl_nil, baBigConj_cons_cons] at ih ⊢
        rw [ih]

@[fun_prop]
theorem poly_baBigConj :
    ComputableInPolyTime baBigConj (encList encBAFormula) encBAFormula := by
  let dflt : BAFormula := .eq .zero .zero
  have hrev : ComputableInPolyTime List.reverse (encList encBAFormula) (encList encBAFormula) :=
    listReverse encBAFormula
  have htail : ComputableInPolyTime (fun fs : List BAFormula => fs.reverse.tail)
      (encList encBAFormula) (encList encBAFormula) := (listTail encBAFormula).comp hrev
  have hhead : ComputableInPolyTime (fun fs : List BAFormula => fs.reverse.headD dflt)
      (encList encBAFormula) encBAFormula := listHeadDWithInput hrev (const dflt)
  let cTok := (encBATokenList [⟨.fConj, default⟩]).length
  have hfold : ComputableInPolyTime
      (fun fs : List BAFormula =>
        fs.reverse.tail.foldl (fun acc φ => .conj φ acc) (fs.reverse.headD dflt))
      (encList encBAFormula) encBAFormula :=
    foldlWith_of_bounded_growth (encP := encBool) (par := fun _ : List BAFormula => false)
      (step := fun _ acc φ => .conj φ acc) (const false) htail hhead
      (by fun_prop)
      (growth := fun fs => (encList encBAFormula fs).length + cTok)
      (PolyBounded.self.add (.const cTok))
      (fun fs acc φ hmem => by
        have hφMem : φ ∈ fs := List.mem_reverse.mp (List.mem_of_mem_tail hmem)
        have hφLe := length_le_encList_of_mem encBAFormula hφMem
        have hlen : (encBAFormula (.conj φ acc)).length =
            (encBAFormula φ).length + (encBAFormula acc).length + cTok := by
          dsimp only [cTok, encBATokenList]
          simp only [encBAFormula, encBATokenList, Function.Embedding.coeFn_mk, baFormulaTokens,
            BAFormula.toExpr, baExprTokens, encList_cons, encList_append, encList_nil,
            List.append_nil, List.length_append]
          omega
        omega)
  have hfull : ComputableInPolyTime
      (fun fs : List BAFormula =>
        if fs.isEmpty then dflt
        else fs.reverse.tail.foldl (fun acc φ => .conj φ acc) (fs.reverse.headD dflt))
      (encList encBAFormula) encBAFormula := by
    have hd : ComputableInPolyTime (fun _ : List BAFormula => dflt)
        (encList encBAFormula) encBAFormula := const dflt
    fun_prop
  exact hfull.of_enc_eq fun fs => by rw [baBigConj_eq_foldl_reverse]

private theorem zipWith_eq_map_zip {α β δ : Type*} (f : α → β → δ) :
    ∀ (l₁ : List α) (l₂ : List β), List.zipWith f l₁ l₂ = (l₁.zip l₂).map fun p => f p.1 p.2
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: l₁, _ :: l₂ => by simp [zipWith_eq_map_zip f l₁ l₂]

@[fun_prop]
theorem poly_baTupleEq {γ : Type} {encIn : γ ↪ List Bool} {xs ys : γ → List BATerm}
    (hxs : ComputableInPolyTime xs encIn (encList encBATerm))
    (hys : ComputableInPolyTime ys encIn (encList encBATerm)) :
    ComputableInPolyTime (fun a => baTupleEq (xs a) (ys a)) encIn encBAFormula := by
  have hzip : ComputableInPolyTime (fun a => ((xs a).zip (ys a)).map fun p => BAFormula.eq p.1 p.2)
      encIn (encList encBAFormula) :=
    mapWithInput ((zip encBATerm encBATerm).comp (hxs.prod hys)) (by fun_prop)
  refine (poly_baBigConj.comp hzip).of_enc_eq fun a => ?_
  change encBAFormula (baBigConj (List.zipWith .eq (xs a) (ys a))) =
    encBAFormula (baBigConj (((xs a).zip (ys a)).map fun p => BAFormula.eq p.1 p.2))
  rw [zipWith_eq_map_zip]

@[fun_prop]
theorem poly_baAlls {γ : Type} {encIn : γ ↪ List Bool} {vs : γ → List BAVar}
    {φ : γ → BAFormula} (hvs : ComputableInPolyTime vs encIn (encList encBAVar))
    (hφ : ComputableInPolyTime φ encIn encBAFormula) :
    ComputableInPolyTime (fun a => baAlls (vs a) (φ a)) encIn encBAFormula := by
  let encP := encPair (encList encBAVar) encBAFormula
  have hrev : ComputableInPolyTime (fun p : List BAVar × BAFormula => p.1.reverse)
      encP (encList encBAVar) := (listReverse encBAVar).comp (fst _ _)
  let cAll := 4 * (encBANodeKind .fAll).length + 4
  have hfold : ComputableInPolyTime
      (fun p : List BAVar × BAFormula => p.1.reverse.foldl (fun acc v => .all v acc) p.2)
      encP encBAFormula :=
    foldlWith_of_bounded_growth (encP := encBool) (par := fun _ : List BAVar × BAFormula => false)
      (step := fun _ acc v => .all v acc) (const false) hrev (snd _ _) (by fun_prop)
      (growth := fun p => 2 * (encList encBAVar p.1).length + cAll)
      (((PolyBounded.const 2).mul
        (fst (encList encBAVar) encBAFormula).polyBounded_length).add (.const cAll))
      (fun p acc v hmem => by
        have hvLe := length_le_encList_of_mem encBAVar (List.mem_reverse.mp hmem)
        simp only [encBAFormula, encBATokenList, Function.Embedding.coeFn_mk, baFormulaTokens,
          BAFormula.toExpr, baExprTokens, encList_cons, List.length_append, length_frame,
          encBAToken_apply, encBATokenFields, length_encPair]
        dsimp only [cAll]
        omega)
  refine (hfold.comp (hvs.prod hφ)).of_enc_eq fun a => ?_
  rw [Function.comp_apply, ← baAlls_eq_foldl_reverse]

@[fun_prop]
theorem poly_baExs {γ : Type} {encIn : γ ↪ List Bool} {vs : γ → List BAVar}
    {φ : γ → BAFormula} (hvs : ComputableInPolyTime vs encIn (encList encBAVar))
    (hφ : ComputableInPolyTime φ encIn encBAFormula) :
    ComputableInPolyTime (fun a => baExs (vs a) (φ a)) encIn encBAFormula := by
  let encP := encPair (encList encBAVar) encBAFormula
  have hrev : ComputableInPolyTime (fun p : List BAVar × BAFormula => p.1.reverse)
      encP (encList encBAVar) := (listReverse encBAVar).comp (fst _ _)
  let cEx := 4 * (encBANodeKind .fEx).length + 4
  have hfold : ComputableInPolyTime
      (fun p : List BAVar × BAFormula => p.1.reverse.foldl (fun acc v => .ex v acc) p.2)
      encP encBAFormula :=
    foldlWith_of_bounded_growth (encP := encBool) (par := fun _ : List BAVar × BAFormula => false)
      (step := fun _ acc v => .ex v acc) (const false) hrev (snd _ _) (by fun_prop)
      (growth := fun p => 2 * (encList encBAVar p.1).length + cEx)
      (((PolyBounded.const 2).mul
        (fst (encList encBAVar) encBAFormula).polyBounded_length).add (.const cEx))
      (fun p acc v hmem => by
        have hvLe := length_le_encList_of_mem encBAVar (List.mem_reverse.mp hmem)
        simp only [encBAFormula, encBATokenList, Function.Embedding.coeFn_mk, baFormulaTokens,
          BAFormula.toExpr, baExprTokens, encList_cons, List.length_append, length_frame,
          encBAToken_apply, encBATokenFields, length_encPair]
        dsimp only [cEx]
        omega)
  refine (hfold.comp (hvs.prod hφ)).of_enc_eq fun a => ?_
  rw [Function.comp_apply, ← baExs_eq_foldl_reverse]

private theorem baTupleLt_eq_foldl_zip {xs ys : List BATerm} (hlen : xs.length = ys.length) :
    baTupleLt xs ys =
      let ps := xs.zip ys
      if ps.isEmpty then .eq .zero .one
      else ps.reverse.tail.foldl
        (fun acc p => .disj (baLt p.1 p.2) (.conj (.eq p.1 p.2) acc))
        (let p0 := ps.reverse.headD (.zero, .zero); baLt p0.1 p0.2) := by
  induction xs generalizing ys with
  | nil => cases ys <;> [rfl; simp at hlen]
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases as with
      | nil =>
        cases bs with
        | nil => rfl
        | cons _ _ => simp at hlen
      | cons a' as' =>
        cases bs with
        | nil => simp at hlen
        | cons b' bs' =>
          have ih' := ih hlen
          have hne : ((a' :: as').zip (b' :: bs')).reverse ≠ [] := by simp
          rcases hrev : ((a' :: as').zip (b' :: bs')).reverse with _ | ⟨last, revTail⟩
          · exact absurd hrev hne
          · have hzip : (a' :: as').zip (b' :: bs') = (a', b') :: as'.zip bs' := rfl
            rw [hzip] at hrev
            simp only [hzip, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hrev,
              List.tail_cons, List.headD_cons] at ih'
            simp only [baTupleLt_cons_cons_cons_cons, List.zip_cons_cons, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.reverse_cons, hrev, List.cons_append,
              List.tail_cons, List.headD_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
              ih']

theorem poly_baTupleLt_eqLen {γ : Type} {encIn : γ ↪ List Bool}
    {xs ys : γ → List BATerm}
    (hxs : ComputableInPolyTime xs encIn (encList encBATerm))
    (hys : ComputableInPolyTime ys encIn (encList encBATerm))
    (hlen : ∀ a, (xs a).length = (ys a).length) :
    ComputableInPolyTime (fun a => baTupleLt (xs a) (ys a)) encIn encBAFormula := by
  let encPairT := encPair encBATerm encBATerm
  let encPs := encList encPairT
  have hps : ComputableInPolyTime (fun a => (xs a).zip (ys a)) encIn encPs :=
    (zip encBATerm encBATerm).comp (hxs.prod hys)
  have hrev : ComputableInPolyTime List.reverse encPs encPs := listReverse encPairT
  have htail : ComputableInPolyTime (fun ps : List (BATerm × BATerm) => ps.reverse.tail)
      encPs encPs := (listTail encPairT).comp hrev
  have hhead : ComputableInPolyTime
      (fun ps : List (BATerm × BATerm) =>
        let p0 := ps.reverse.headD (BATerm.zero, BATerm.zero); baLt p0.1 p0.2)
      encPs encBAFormula := by
    have hp0 := listHeadDWithInput hrev (const (BATerm.zero, BATerm.zero))
    exact poly_baLt hp0.fst' hp0.snd'
  let cStep := (encBATokenList
    [⟨.fDisj, default⟩, ⟨.fConj, default⟩, ⟨.fEq, default⟩, ⟨.fConj, default⟩,
     ⟨.fEq, default⟩, ⟨.tZero, default⟩, ⟨.fEq, default⟩, ⟨.tOne, default⟩]).length
  have hfold : ComputableInPolyTime
      (fun ps : List (BATerm × BATerm) =>
        ps.reverse.tail.foldl
          (fun acc p => .disj (baLt p.1 p.2) (.conj (.eq p.1 p.2) acc))
          (let p0 := ps.reverse.headD (BATerm.zero, BATerm.zero); baLt p0.1 p0.2))
      encPs encBAFormula :=
    foldlWith_of_bounded_growth (encP := encBool) (par := fun _ : List (BATerm × BATerm) => false)
      (step := fun _ acc p => .disj (baLt p.1 p.2) (.conj (.eq p.1 p.2) acc))
      (const false) htail hhead
      (by
        let eQ := encPair (encPair encBool encBAFormula) encPairT
        have hacc : ComputableInPolyTime (fun q : (Bool × BAFormula) × (BATerm × BATerm) => q.1.2)
            eQ encBAFormula := (fst _ _).snd'
        have hp1 : ComputableInPolyTime (fun q : (Bool × BAFormula) × (BATerm × BATerm) => q.2.1)
            eQ encBATerm := (snd _ _).fst'
        have hp2 : ComputableInPolyTime (fun q : (Bool × BAFormula) × (BATerm × BATerm) => q.2.2)
            eQ encBATerm := (snd _ _).snd'
        fun_prop)
      (growth := fun ps => 2 * (encPs ps).length + cStep)
      (((PolyBounded.const 2).mul PolyBounded.self).add (.const cStep))
      (fun ps acc p hmem => by
        have hpMem : p ∈ ps := List.mem_reverse.mp (List.mem_of_mem_tail hmem)
        have hpLe := length_le_encList_of_mem encPairT hpMem
        have hpPair : (encBATerm p.1).length + (encBATerm p.2).length ≤ (encPairT p).length := by
          rw [length_encPair]; omega
        have hlenEq : (encBAFormula (.disj (baLt p.1 p.2) (.conj (.eq p.1 p.2) acc))).length =
            (encBAFormula acc).length + 2 * (encBATerm p.1).length +
              2 * (encBATerm p.2).length + cStep := by
          change (encBAFormula (.disj (.conj (.eq p.1 .zero) (.eq p.2 .one))
            (.conj (.eq p.1 p.2) acc))).length = _
          dsimp only [cStep, encBATokenList]
          simp only [encBAFormula, encBATerm, encBATokenList, Function.Embedding.coeFn_mk,
            baFormulaTokens, baTermTokens, BAFormula.toExpr, BATerm.toExpr, baExprTokens,
            encList_cons, encList_append, encList_nil, List.append_nil, List.length_append]
          omega
        dsimp only [encPs] at hpLe ⊢
        omega)
  have hfull : ComputableInPolyTime
      (fun ps : List (BATerm × BATerm) =>
        if ps.isEmpty then BAFormula.eq .zero .one
        else ps.reverse.tail.foldl
          (fun acc p => .disj (baLt p.1 p.2) (.conj (.eq p.1 p.2) acc))
          (let p0 := ps.reverse.headD (BATerm.zero, BATerm.zero); baLt p0.1 p0.2))
      encPs encBAFormula := by
    have hd : ComputableInPolyTime (fun _ : List (BATerm × BATerm) => BAFormula.eq .zero .one)
        encPs encBAFormula := const (BAFormula.eq .zero .one)
    fun_prop
  exact (hfull.comp hps).of_enc_eq fun a => by
    rw [Function.comp_apply, baTupleLt_eq_foldl_zip (hlen a)]

private theorem natToBits_eq_lowBits_reverse (len m : ℕ) :
    natToBits len m = (Cslib.BitString.lowBits len m).reverse := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [Cslib.BitString.lowBits, List.range_succ, List.map_append, List.map_singleton,
      List.reverse_append, List.reverse_singleton, List.singleton_append, ← Cslib.BitString.lowBits,
      ← ih, natToBits_succ]
    congr 1
    rw [Nat.testBit_eq_decide_div_mod_eq]

@[fun_prop]
theorem poly_natToTermTuple {γ : Type} {encIn : γ ↪ List Bool} {len m : γ → ℕ}
    (hlen : ComputableInPolyTime len encIn encUnary)
    (hm : ComputableInPolyTime m encIn encNat) :
    ComputableInPolyTime (fun a => natToTermTuple (len a) (m a)) encIn (encList encBATerm) := by
  have hbits : ComputableInPolyTime
      (fun a => ((Cslib.BitString.lowBits (len a) (m a)).reverse).map boolTerm)
      encIn (encList encBATerm) := by
    apply mapWithInput (bitsToList.comp (bitsReverse.comp (bitsLow hlen hm)))
    exact poly_boolTerm.comp (snd _ _)
  refine hbits.of_enc_eq fun a => ?_
  change encList encBATerm ((natToBits (len a) (m a)).map boolTerm) =
    encList encBATerm (((Cslib.BitString.lowBits (len a) (m a)).reverse).map boolTerm)
  rw [natToBits_eq_lowBits_reverse]

private theorem two_pow_bits (n : ℕ) : (2 ^ n).bits = List.replicate n false ++ [true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hpos : 0 < 2 ^ n := by positivity
    have heq : 2 ^ (n + 1) = Nat.bit false (2 ^ n) := by
      rw [Nat.bit_false, Nat.pow_succ, Nat.mul_comm]
    rw [heq, Nat.bits_append_bit (2 ^ n) false (fun h => by omega), ih, List.replicate_succ,
      List.cons_append]

@[fun_prop]
theorem poly_expStep : ComputableInPolyTime expStep encUnary encNat :=
  (bitsAppend (bitsReplicate false) (const [true])).of_enc_eq fun n => by
    rw [encNat_apply, expStep_eq_pow, two_pow_bits, encBits_apply]

@[fun_prop]
theorem poly_varTuple {γ : Type} {encIn : γ ↪ List Bool}
    (kind : BAVarKind) {idx1 len : γ → ℕ}
    (hidx1 : ComputableInPolyTime idx1 encIn encNat)
    (hlen : ComputableInPolyTime len encIn encUnary) :
    ComputableInPolyTime (fun a => varTuple kind (idx1 a) (len a)) encIn (encList encBAVar) := by
  have h : ComputableInPolyTime
      (fun a => (List.range (len a)).map fun j => BAVar.mk kind (idx1 a) j)
      encIn (encList encBAVar) := by
    apply mapWithInput (range.comp hlen)
    have hj : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair encIn encUnary) encNat :=
      unary_to_binary.comp (snd _ _)
    have hi : ComputableInPolyTime (fun p : γ × ℕ => idx1 p.1) (encPair encIn encUnary) encNat :=
      hidx1.comp (fst _ _)
    have hk : ComputableInPolyTime (fun _ : γ × ℕ => kind) (encPair encIn encUnary) encBAVarKind :=
      const kind
    fun_prop
  exact h.of_enc_eq fun _ => rfl

@[fun_prop]
theorem poly_varTermTuple {γ : Type} {encIn : γ ↪ List Bool}
    (kind : BAVarKind) {idx1 len : γ → ℕ}
    (hidx1 : ComputableInPolyTime idx1 encIn encNat)
    (hlen : ComputableInPolyTime len encIn encUnary) :
    ComputableInPolyTime (fun a => varTermTuple kind (idx1 a) (len a))
      encIn (encList encBATerm) := by
  exact (mapWithInput (poly_varTuple kind hidx1 hlen) (by fun_prop)).of_enc_eq fun _ => rfl

end Papers.arxiv_1907_04521
