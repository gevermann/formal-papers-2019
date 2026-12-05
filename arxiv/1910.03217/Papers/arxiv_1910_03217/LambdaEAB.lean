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

public import Papers.arxiv_1910_03217.Kiselyov

import Mathlib.Data.Finset.Erase

/-!
# Davies and Pfenning's `λ_e^{→□}` and Its Compositional Linear Translation

Formalizes Section 2.3 ("Davies and Pfenning's `λ_e^{→□}` and `Mini-ML^□`", `main.tex:246-286`)
and Section 3.1 ("Translating `λ_e^{→□}`", `main.tex:349-409`) of Martin Lester,
*Understanding the Expressive Power of Unhygienic Substitution in Metaprogramming via
Combinatory Logic* (`arXiv:1910.03217`).

## Main definitions

- `ModalTy`, `UnitTy`, `trTy`: S4 modal types (`□ A ↦ unit → A`, `main.tex:372`).
- `EABTerm`, `EABTyping`, `EABRed`: dual-context syntax, S4 modal typing, and `letbox` / `β`
  reduction (`main.tex:254-262`).
- `ULamTerm`, `ULamTyping`, `ULamRed`, `trEAB`, `trEABSubst`: target `λ`-calculus with `unit`,
  the compositional leaf-thunking translation (`main.tex:384-388`), and Davies–Pfenning's
  substitution-based translation (`main.tex:373-376`).
- `DBEABTerm`, `trDBEAB`, `eabToKisDen`: de Bruijn `λ_e^{→□}` and its composed compositional
  translation into combinatory logic (`Cslib.SKI`) replacing `()` with `I` (`main.tex:380-402`).

## Main results

- `eab_box_closed_fv`, `eab_box_closed`: S4 modal typing guarantees closed code values
  (`main.tex:128-130, 250-251, 364-365`).
- `codeApp_typing`, `codeApp_reduces`, `evalCode_typing`, `evalCode_reduces`: verification of
  the Section 2.3 `codeApp` and `eval` examples (`main.tex:263-274`).
- `trEAB_eq_trEABSubst`: equivalence of compositional and substitution-based translations
  (`main.tex:384-388`).
- `trEAB_typing`: type preservation of the Davies–Pfenning translation (`main.tex:370-378`).
- `trEAB_simulates_letbox`, `trEAB_eraseUnit_simulates_letbox`: simulation of `letbox` reduction
  with `()` or any replacement term (`main.tex:261, 389-392`).
- `trEAB_size_linear`: unconditional linear term-tree size bound `≤ 3 * size`
  (`main.tex:393-394`).
- `trDBEAB_dbSize_linear`, `eabToKisDen_compositional`, `eabToKisDen_letbox_sound`,
  `eabToKisDen_size_linear`: compositional, sound, linear-size translation of `λ_e^{→□}` into
  `Cslib.SKI` (`main.tex:380-402`).
-/

public section

namespace Papers.arxiv_1910_03217

open Cslib Cslib.SKI

/-! ### Types and Davies–Pfenning type translation (`main.tex:372`) -/

/-- Types of Davies and Pfenning's modal calculus `λ_e^{→□}` (`main.tex:113-114, 372`). -/
inductive ModalTy (Base : Type*) where
  /-- Base type. -/
  | base (b : Base) : ModalTy Base
  /-- Function type `A → B`. -/
  | arrow (A B : ModalTy Base) : ModalTy Base
  /-- Modal code type `□ A`. -/
  | box (A : ModalTy Base) : ModalTy Base
deriving DecidableEq, Repr

/-- Types of the simply typed `λ`-calculus extended with `unit` (`main.tex:372`). -/
inductive UnitTy (Base : Type*) where
  /-- Base type. -/
  | base (b : Base) : UnitTy Base
  /-- Unit type `unit`. -/
  | unit : UnitTy Base
  /-- Function type `A → B`. -/
  | arrow (A B : UnitTy Base) : UnitTy Base
deriving DecidableEq, Repr

/-- Davies and Pfenning's type translation `□ A ↦ unit → A` (`main.tex:372`). -/
def trTy {Base : Type*} : ModalTy Base → UnitTy Base
  | .base b => .base b
  | .arrow A B => .arrow (trTy A) (trTy B)
  | .box A => .arrow .unit (trTy A)

@[simp] theorem trTy_base {Base : Type*} (b : Base) : trTy (ModalTy.base b) = .base b := by
  simp [trTy]
@[simp] theorem trTy_arrow {Base : Type*} (A B : ModalTy Base) :
    trTy (ModalTy.arrow A B) = .arrow (trTy A) (trTy B) := by simp [trTy]
@[simp] theorem trTy_box {Base : Type*} (A : ModalTy Base) :
    trTy (ModalTy.box A) = .arrow .unit (trTy A) := by simp [trTy]

/-! ### Syntax, dual-context S4 typing, and reduction of `λ_e^{→□}` (`main.tex:254-275`) -/

/-- Named terms of `λ_e^{→□}` with disjoint ordinary (`Var`) and modal/code (`MVar`) variables,
matching Davies and Pfenning's dual-context formulation (`main.tex:120, 254-262`). -/
inductive EABTerm (Var MVar : Type*) where
  /-- Ordinary variable `x`. -/
  | var (x : Var) : EABTerm Var MVar
  /-- Modal/code variable `u`. -/
  | mvar (u : MVar) : EABTerm Var MVar
  /-- Ordinary `λ`-abstraction `λ x. e`. -/
  | abs (x : Var) (e : EABTerm Var MVar) : EABTerm Var MVar
  /-- Application `e₁ e₂`. -/
  | app (e₁ e₂ : EABTerm Var MVar) : EABTerm Var MVar
  /-- Code quotation `box e` (`main.tex:256`). -/
  | box (e : EABTerm Var MVar) : EABTerm Var MVar
  /-- Hygienic code elimination `let box u = e₁ in e₂` (`main.tex:257`). -/
  | letbox (u : MVar) (e₁ e₂ : EABTerm Var MVar) : EABTerm Var MVar
deriving DecidableEq, Repr

namespace EABTerm

/-- Free ordinary variables of an `EABTerm`. -/
def fv {Var MVar : Type*} [DecidableEq Var] : EABTerm Var MVar → Finset Var
  | .var x => {x}
  | .mvar _ => ∅
  | .abs x e => e.fv.erase x
  | .app e₁ e₂ => e₁.fv ∪ e₂.fv
  | .box e => e.fv
  | .letbox _ e₁ e₂ => e₁.fv ∪ e₂.fv

/-- Free modal variables of an `EABTerm`. -/
def fmv {Var MVar : Type*} [DecidableEq MVar] : EABTerm Var MVar → Finset MVar
  | .var _ => ∅
  | .mvar u => {u}
  | .abs _ e => e.fmv
  | .app e₁ e₂ => e₁.fmv ∪ e₂.fmv
  | .box e => e.fmv
  | .letbox u e₁ e₂ => e₁.fmv ∪ e₂.fmv.erase u

/-- Term-tree node count of an `EABTerm` (`main.tex:393-394`). -/
def eabSize {Var MVar : Type*} : EABTerm Var MVar → ℕ
  | .var _ => 1
  | .mvar _ => 1
  | .abs _ e => 1 + e.eabSize
  | .app e₁ e₂ => 1 + e₁.eabSize + e₂.eabSize
  | .box e => 1 + e.eabSize
  | .letbox _ e₁ e₂ => 1 + e₁.eabSize + e₂.eabSize

@[simp] theorem eabSize_var {Var MVar : Type*} (x : Var) :
    (EABTerm.var x : EABTerm Var MVar).eabSize = 1 := by simp [eabSize]
@[simp] theorem eabSize_mvar {Var MVar : Type*} (u : MVar) :
    (EABTerm.mvar u : EABTerm Var MVar).eabSize = 1 := by simp [eabSize]
@[simp] theorem eabSize_abs {Var MVar : Type*} (x : Var) (e : EABTerm Var MVar) :
    (EABTerm.abs x e).eabSize = 1 + e.eabSize := by simp [eabSize]
@[simp] theorem eabSize_app {Var MVar : Type*} (e₁ e₂ : EABTerm Var MVar) :
    (EABTerm.app e₁ e₂).eabSize = 1 + e₁.eabSize + e₂.eabSize := by simp [eabSize]
@[simp] theorem eabSize_box {Var MVar : Type*} (e : EABTerm Var MVar) :
    (EABTerm.box e).eabSize = 1 + e.eabSize := by simp [eabSize]
@[simp] theorem eabSize_letbox {Var MVar : Type*} (u : MVar) (e₁ e₂ : EABTerm Var MVar) :
    (EABTerm.letbox u e₁ e₂).eabSize = 1 + e₁.eabSize + e₂.eabSize := by simp [eabSize]

/-- Substitution `[s / u] e` of a modal variable `u` in `λ_e^{→□}` (`main.tex:261`). -/
def substMVar {Var MVar : Type*} [DecidableEq MVar] (u : MVar) (s : EABTerm Var MVar) :
    EABTerm Var MVar → EABTerm Var MVar
  | .var x => .var x
  | .mvar v => if v = u then s else .mvar v
  | .abs x e => .abs x (substMVar u s e)
  | .app e₁ e₂ => .app (substMVar u s e₁) (substMVar u s e₂)
  | .box e => .box (substMVar u s e)
  | .letbox v e₁ e₂ =>
    .letbox v (substMVar u s e₁) (if v = u then e₂ else substMVar u s e₂)

/-- Substitution `[s / x] e` of an ordinary variable `x` in `λ_e^{→□}`. -/
def substVar {Var MVar : Type*} [DecidableEq Var] (x : Var) (s : EABTerm Var MVar) :
    EABTerm Var MVar → EABTerm Var MVar
  | .var y => if y = x then s else .var y
  | .mvar u => .mvar u
  | .abs y e => .abs y (if y = x then e else substVar x s e)
  | .app e₁ e₂ => .app (substVar x s e₁) (substVar x s e₂)
  | .box e => .box (substVar x s e)
  | .letbox u e₁ e₂ => .letbox u (substVar x s e₁) (substVar x s e₂)

/-- Substituting a variable that is not free leaves an `EABTerm` unchanged. -/
theorem substMVar_of_not_mem_fmv {Var MVar : Type*} [DecidableEq MVar] {u : MVar}
    {s e : EABTerm Var MVar} (hu : u ∉ e.fmv) : substMVar u s e = e := by
  induction e with
  | var _ => rfl
  | mvar v =>
    have hvu : v ≠ u := by
      intro h; subst h; exact hu (Finset.mem_singleton_self v)
    simp [substMVar, hvu]
  | abs x e ih => exact congrArg (EABTerm.abs x) (ih hu)
  | app e₁ e₂ ih₁ ih₂ =>
    simp only [fmv, Finset.mem_union, not_or] at hu
    exact congrArg₂ EABTerm.app (ih₁ hu.1) (ih₂ hu.2)
  | box e ih => exact congrArg EABTerm.box (ih hu)
  | letbox v e₁ e₂ ih₁ ih₂ =>
    simp only [fmv, Finset.mem_union, Finset.mem_erase, not_or] at hu
    simp only [substMVar, ih₁ hu.1]
    split_ifs with hvu
    · rfl
    · have hu2 : u ∉ e₂.fmv := fun h => hu.2 ⟨Ne.symm hvu, h⟩
      rw [ih₂ hu2]

end EABTerm

/-- Context lookup using `DecidableEq` (avoids `BEq` instance diamonds). -/
def ctxLookup {α β : Type*} [DecidableEq α] (k : α) : List (α × β) → Option β
  | [] => none
  | (a, b) :: rest => if k = a then some b else ctxLookup k rest

@[simp] theorem ctxLookup_nil {α β : Type*} [DecidableEq α] (k : α) :
    ctxLookup k ([] : List (α × β)) = none := by simp [ctxLookup]

@[simp] theorem ctxLookup_cons {α β : Type*} [DecidableEq α] (k a : α) (b : β)
    (rest : List (α × β)) :
    ctxLookup k ((a, b) :: rest) = if k = a then some b else ctxLookup k rest := by
  simp [ctxLookup]

/-- Dual-context S4 modal typing judgment `Δ ; Γ ⊢ e : A` for `λ_e^{→□}`
(`main.tex:113-114, 120, 250-251, 364-365`). -/
inductive EABTyping {Var MVar Base : Type*} [DecidableEq Var] [DecidableEq MVar] :
    List (MVar × ModalTy Base) → List (Var × ModalTy Base) →
    EABTerm Var MVar → ModalTy Base → Prop where
  /-- Ordinary variable rule. -/
  | var {Δ Γ x A} : ctxLookup x Γ = some A → EABTyping Δ Γ (.var x) A
  /-- Modal variable rule. -/
  | mvar {Δ Γ u A} : ctxLookup u Δ = some A → EABTyping Δ Γ (.mvar u) A
  /-- Ordinary `λ`-abstraction rule. -/
  | abs {Δ Γ x A B e} : EABTyping Δ ((x, A) :: Γ) e B →
      EABTyping Δ Γ (.abs x e) (.arrow A B)
  /-- Application rule. -/
  | app {Δ Γ e₁ e₂ A B} : EABTyping Δ Γ e₁ (.arrow A B) → EABTyping Δ Γ e₂ A →
      EABTyping Δ Γ (.app e₁ e₂) B
  /-- S4 `box` introduction: ordinary context must be empty (`main.tex:250-251, 364-365`). -/
  | box {Δ Γ e A} : EABTyping Δ [] e A → EABTyping Δ Γ (.box e) (.box A)
  /-- S4 `letbox` elimination. -/
  | letbox {Δ Γ u e₁ e₂ A B} :
      EABTyping Δ Γ e₁ (.box A) →
      EABTyping ((u, A) :: Δ) Γ e₂ B →
      EABTyping Δ Γ (.letbox u e₁ e₂) B

/-- Every free ordinary variable of a well-typed `λ_e^{→□}` term is bound in `Γ`. -/
theorem eabTyping_fv_mem {Var MVar Base : Type*} [DecidableEq Var] [DecidableEq MVar]
    {Δ : List (MVar × ModalTy Base)} {Γ : List (Var × ModalTy Base)}
    {e : EABTerm Var MVar} {A : ModalTy Base} (ht : EABTyping Δ Γ e A) :
    ∀ x ∈ e.fv, ∃ T, ctxLookup x Γ = some T := by
  induction ht with
  | var h =>
    intro y hy
    have hyx : y = _ := Finset.mem_singleton.mp hy
    subst hyx
    exact ⟨_, h⟩
  | mvar _ => intro y hy; exact (Finset.notMem_empty y hy).elim
  | @abs Δ Γ x A B e _ ih =>
    intro y hy
    simp only [EABTerm.fv, Finset.mem_erase] at hy
    obtain ⟨T, hT⟩ := ih y hy.2
    simp only [ctxLookup_cons, hy.1, ↓reduceIte] at hT
    exact ⟨T, hT⟩
  | app _ _ ih₁ ih₂ =>
    intro y hy
    rcases Finset.mem_union.mp hy with h | h
    · exact ih₁ y h
    · exact ih₂ y h
  | box _ ih =>
    intro y hy
    obtain ⟨T, hT⟩ := ih y hy
    simp at hT
  | letbox _ _ ih₁ ih₂ =>
    intro y hy
    rcases Finset.mem_union.mp hy with h | h
    · exact ih₁ y h
    · exact ih₂ y h

/-- Every free modal variable of a well-typed `λ_e^{→□}` term is bound in `Δ`. -/
theorem eabTyping_fmv_mem {Var MVar Base : Type*} [DecidableEq Var] [DecidableEq MVar]
    {Δ : List (MVar × ModalTy Base)} {Γ : List (Var × ModalTy Base)}
    {e : EABTerm Var MVar} {A : ModalTy Base} (ht : EABTyping Δ Γ e A) :
    ∀ u ∈ e.fmv, ∃ T, ctxLookup u Δ = some T := by
  induction ht with
  | var _ => intro u hu; exact (Finset.notMem_empty u hu).elim
  | mvar h =>
    intro v hv
    have hvu : v = _ := Finset.mem_singleton.mp hv
    subst hvu
    exact ⟨_, h⟩
  | abs _ ih => exact ih
  | app _ _ ih₁ ih₂ =>
    intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · exact ih₁ u h
    · exact ih₂ u h
  | box _ ih => exact ih
  | @letbox Δ Γ u e₁ e₂ A B _ _ ih₁ ih₂ =>
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact ih₁ v h
    · simp only [Finset.mem_erase] at h
      obtain ⟨T, hT⟩ := ih₂ v h.2
      simp only [ctxLookup_cons, h.1, ↓reduceIte] at hT
      exact ⟨T, hT⟩

/-- Hygiene / closedness of `box` in `λ_e^{→□}` (`main.tex:128-130, 250-251, 364-365`):
any well-typed `box e` contains no free ordinary variables. -/
theorem eab_box_closed_fv {Var MVar Base : Type*} [DecidableEq Var] [DecidableEq MVar]
    {Δ : List (MVar × ModalTy Base)} {Γ : List (Var × ModalTy Base)}
    {e : EABTerm Var MVar} {A : ModalTy Base} (ht : EABTyping Δ Γ (.box e) (.box A)) :
    e.fv = ∅ := by
  cases ht with
  | box h =>
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    obtain ⟨T, hT⟩ := eabTyping_fv_mem h x hx
    simp at hT

/-- Under empty modal context `Δ = []`, any well-typed `box e` is completely closed (both `fv = ∅`
and `fmv = ∅`), enforcing closed code splicing (`main.tex:128-130, 364-365`). -/
theorem eab_box_closed {Var MVar Base : Type*} [DecidableEq Var] [DecidableEq MVar]
    {Γ : List (Var × ModalTy Base)} {e : EABTerm Var MVar} {A : ModalTy Base}
    (ht : EABTyping ([] : List (MVar × ModalTy Base)) Γ (.box e) (.box A)) :
    e.fv = ∅ ∧ e.fmv = ∅ := by
  refine ⟨eab_box_closed_fv ht, ?_⟩
  cases ht with
  | box h =>
    ext u
    simp only [Finset.notMem_empty, iff_false]
    intro hu
    obtain ⟨T, hT⟩ := eabTyping_fmv_mem h u hu
    simp at hT

/-- Single-step reduction in `λ_e^{→□}`, including `let box u = box E₁ in E₂ → [E₁/u] E₂`
(`main.tex:259-262`) and capture-free `β`-reduction. -/
inductive EABRed {Var MVar : Type*} [DecidableEq Var] [DecidableEq MVar] :
    EABTerm Var MVar → EABTerm Var MVar → Prop where
  /-- Hygienic `letbox` reduction (`main.tex:261`). -/
  | letboxBeta (u : MVar) (e₁ e₂ : EABTerm Var MVar) (hcl : e₁.fv = ∅ ∧ e₁.fmv = ∅) :
      EABRed (.letbox u (.box e₁) e₂) (EABTerm.substMVar u e₁ e₂)
  /-- Ordinary `β`-reduction for closed arguments. -/
  | appBeta (x : Var) (e₁ e₂ : EABTerm Var MVar) (hcl : e₂.fv = ∅ ∧ e₂.fmv = ∅) :
      EABRed (.app (.abs x e₁) e₂) (EABTerm.substVar x e₂ e₁)
  /-- Congruence under `abs`. -/
  | abs {x e e'} : EABRed e e' → EABRed (.abs x e) (.abs x e')
  /-- Congruence in left of `app`. -/
  | appL {e₁ e₁' e₂} : EABRed e₁ e₁' → EABRed (.app e₁ e₂) (.app e₁' e₂)
  /-- Congruence in right of `app`. -/
  | appR {e₁ e₂ e₂'} : EABRed e₂ e₂' → EABRed (.app e₁ e₂) (.app e₁ e₂')
  /-- Congruence under `box`. -/
  | box {e e'} : EABRed e e' → EABRed (.box e) (.box e')
  /-- Congruence in bound expression of `letbox`. -/
  | letboxL {u e₁ e₁' e₂} : EABRed e₁ e₁' → EABRed (.letbox u e₁ e₂) (.letbox u e₁' e₂)
  /-- Congruence in body of `letbox`. -/
  | letboxR {u e₁ e₂ e₂'} : EABRed e₂ e₂' → EABRed (.letbox u e₁ e₂) (.letbox u e₁ e₂')

/-! ### Section 2.3 examples: code application and `eval` (`main.tex:263-274`) -/

/-- Section 2.3 code-application example (`main.tex:266-270`):
`let box u = x in let box v = y in box (u v)`. -/
def codeApp {Var MVar : Type*} (x y : Var) (u v : MVar) : EABTerm Var MVar :=
  .letbox u (.var x) (.letbox v (.var y) (.box (.app (.mvar u) (.mvar v))))

/-- `codeApp` has type `□ B` when `x : □ (A → B)` and `y : □ A` (`main.tex:263-270`). -/
theorem codeApp_typing {Var MVar Base : Type*} [DecidableEq Var] [DecidableEq MVar]
    {x y : Var} {u v : MVar} (hxy : x ≠ y) (huv : u ≠ v) (A B : ModalTy Base) :
    EABTyping ([] : List (MVar × ModalTy Base))
      [(x, .box (.arrow A B)), (y, .box A)]
      (codeApp x y u v) (.box B) := by
  apply EABTyping.letbox (A := .arrow A B)
  · exact EABTyping.var (by simp)
  · apply EABTyping.letbox (A := A)
    · exact EABTyping.var (by simp [Ne.symm hxy])
    · apply EABTyping.box
      apply EABTyping.app (A := A)
      · exact EABTyping.mvar (by simp [huv])
      · exact EABTyping.mvar (by simp)

/-- Substituting two closed boxed code values into `codeApp` reduces to `box (e₁ e₂)`
(`main.tex:263-270`). -/
theorem codeApp_reduces {Var MVar : Type*} [DecidableEq Var] [DecidableEq MVar]
    {u v : MVar} (huv : u ≠ v) {e₁ e₂ : EABTerm Var MVar}
    (h₁ : e₁.fv = ∅ ∧ e₁.fmv = ∅) (h₂ : e₂.fv = ∅ ∧ e₂.fmv = ∅) :
    Relation.ReflTransGen EABRed
      (.letbox u (.box e₁) (.letbox v (.box e₂) (.box (.app (.mvar u) (.mvar v)))))
      (.box (.app e₁ e₂)) := by
  have step1 : EABRed
      (.letbox u (.box e₁) (.letbox v (.box e₂) (.box (.app (.mvar u) (.mvar v)))))
      (.letbox v (.box e₂) (.box (.app e₁ (.mvar v)))) := by
    have h := EABRed.letboxBeta u e₁ (.letbox v (.box e₂) (.box (.app (.mvar u) (.mvar v)))) h₁
    have hne : v ≠ u := Ne.symm huv
    have hu2 : u ∉ e₂.fmv := by rw [h₂.2]; exact Finset.notMem_empty u
    simpa [EABTerm.substMVar, hne, EABTerm.substMVar_of_not_mem_fmv hu2] using h
  have step2 : EABRed
      (.letbox v (.box e₂) (.box (.app e₁ (.mvar v))))
      (.box (.app e₁ e₂)) := by
    have h := EABRed.letboxBeta v e₂ (.box (.app e₁ (.mvar v))) h₂
    have hv1 : v ∉ e₁.fmv := by rw [h₁.2]; exact Finset.notMem_empty v
    simpa [EABTerm.substMVar, EABTerm.substMVar_of_not_mem_fmv hv1] using h
  exact Relation.ReflTransGen.trans (.single step1) (.single step2)

/-- Section 2.3 `eval` function (`main.tex:271-274`): `λ x. let box u = x in u`. -/
def evalCode {Var MVar : Type*} (x : Var) (u : MVar) : EABTerm Var MVar :=
  .abs x (.letbox u (.var x) (.mvar u))

/-- `evalCode` has modal type `□ A → A` (`main.tex:271-274`). -/
theorem evalCode_typing {Var MVar Base : Type*} [DecidableEq Var] [DecidableEq MVar]
    (x : Var) (u : MVar) (A : ModalTy Base) :
    EABTyping ([] : List (MVar × ModalTy Base)) [] (evalCode x u) (.arrow (.box A) A) := by
  apply EABTyping.abs
  apply EABTyping.letbox (A := A)
  · exact EABTyping.var (by simp)
  · exact EABTyping.mvar (by simp)

/-- Applying `evalCode` to any closed `box e` reduces in two steps to `e` (`main.tex:271-274`). -/
theorem evalCode_reduces {Var MVar : Type*} [DecidableEq Var] [DecidableEq MVar]
    (x : Var) (u : MVar) {e : EABTerm Var MVar} (he : e.fv = ∅ ∧ e.fmv = ∅) :
    Relation.ReflTransGen EABRed (.app (evalCode x u) (.box e)) e := by
  have step1 : EABRed (.app (evalCode x u) (.box e)) (.letbox u (.box e) (.mvar u)) := by
    have h := EABRed.appBeta x (.letbox u (.var x) (.mvar u)) (.box e) he
    simpa [evalCode, EABTerm.substVar] using h
  have step2 : EABRed (.letbox u (.box e) (.mvar u)) e := by
    have h := EABRed.letboxBeta u e (.mvar u) he
    simpa [EABTerm.substMVar] using h
  exact Relation.ReflTransGen.trans (.single step1) (.single step2)

/-! ### Section 3.1: Target `λ`-calculus with `unit` and Davies–Pfenning translation -/

/-- Simply typed / untyped `λ`-calculus extended with the `unit` value `()` (`main.tex:370-392`). -/
inductive ULamTerm (V : Type*) where
  /-- Variable `x`. -/
  | var (x : V) : ULamTerm V
  /-- Unit value `()`. -/
  | unitVal : ULamTerm V
  /-- Lambda abstraction `λ x. e`. -/
  | abs (x : V) (e : ULamTerm V) : ULamTerm V
  /-- Function application `e₁ e₂`. -/
  | app (e₁ e₂ : ULamTerm V) : ULamTerm V
deriving DecidableEq, Repr

namespace ULamTerm

/-- Free variables of a `ULamTerm`. -/
def fv {V : Type*} [DecidableEq V] : ULamTerm V → Finset V
  | .var x => {x}
  | .unitVal => ∅
  | .abs x e => e.fv.erase x
  | .app e₁ e₂ => e₁.fv ∪ e₂.fv

/-- Term-tree node count of a `ULamTerm` (`main.tex:393-394`). -/
def ulSize {V : Type*} : ULamTerm V → ℕ
  | .var _ => 1
  | .unitVal => 1
  | .abs _ e => 1 + e.ulSize
  | .app e₁ e₂ => 1 + e₁.ulSize + e₂.ulSize

@[simp] theorem ulSize_var {V : Type*} (x : V) : (ULamTerm.var x).ulSize = 1 := by simp [ulSize]
@[simp] theorem ulSize_unitVal {V : Type*} : (ULamTerm.unitVal : ULamTerm V).ulSize = 1 := by
  simp [ulSize]
@[simp] theorem ulSize_abs {V : Type*} (x : V) (e : ULamTerm V) :
    (ULamTerm.abs x e).ulSize = 1 + e.ulSize := by simp [ulSize]
@[simp] theorem ulSize_app {V : Type*} (e₁ e₂ : ULamTerm V) :
    (ULamTerm.app e₁ e₂).ulSize = 1 + e₁.ulSize + e₂.ulSize := by simp [ulSize]

/-- Variable substitution `[s / x] e` on `ULamTerm` (respecting shadowing at `abs x`). -/
def subst {V : Type*} [DecidableEq V] (x : V) (s : ULamTerm V) : ULamTerm V → ULamTerm V
  | .var y => if y = x then s else .var y
  | .unitVal => .unitVal
  | .abs y e => .abs y (if y = x then e else subst x s e)
  | .app e₁ e₂ => .app (subst x s e₁) (subst x s e₂)

/-- Substituting a variable that is not free leaves a `ULamTerm` unchanged. -/
theorem subst_of_not_mem_fv {V : Type*} [DecidableEq V] {x : V} {s e : ULamTerm V}
    (hx : x ∉ e.fv) : subst x s e = e := by
  induction e with
  | var y =>
    have hyx : y ≠ x := by
      intro h; subst h; exact hx (Finset.mem_singleton_self y)
    simp [subst, hyx]
  | unitVal => rfl
  | abs y e ih =>
    simp only [fv, Finset.mem_erase, not_and] at hx
    simp only [subst]
    split_ifs with hyx
    · rfl
    · rw [ih (hx (Ne.symm hyx))]
  | app e₁ e₂ ih₁ ih₂ =>
    simp only [fv, Finset.mem_union, not_or] at hx
    exact congrArg₂ ULamTerm.app (ih₁ hx.1) (ih₂ hx.2)

/-- Replace every occurrence of `unitVal` by an arbitrary closed term `uTerm`
(`main.tex:389-392`: any combinator such as `I` can be used in place of `()`). -/
def replaceUnit {V : Type*} (uTerm : ULamTerm V) : ULamTerm V → ULamTerm V
  | .var x => .var x
  | .unitVal => uTerm
  | .abs x e => .abs x (replaceUnit uTerm e)
  | .app e₁ e₂ => .app (replaceUnit uTerm e₁) (replaceUnit uTerm e₂)

/-- `replaceUnit` preserves free variables when `uTerm` is closed. -/
theorem replaceUnit_fv {V : Type*} [DecidableEq V] {uTerm : ULamTerm V} (hu : uTerm.fv = ∅)
    (e : ULamTerm V) : (replaceUnit uTerm e).fv = e.fv := by
  induction e with
  | var _ => rfl
  | unitVal => simpa [replaceUnit, fv] using hu
  | abs x e ih => simp [replaceUnit, fv, ih]
  | app e₁ e₂ ih₁ ih₂ => simp [replaceUnit, fv, ih₁, ih₂]

/-- `replaceUnit` commutes with substitution of closed terms. -/
theorem replaceUnit_subst {V : Type*} [DecidableEq V] {uTerm : ULamTerm V} (hu : uTerm.fv = ∅)
    (x : V) (s e : ULamTerm V) :
    replaceUnit uTerm (subst x s e) = subst x (replaceUnit uTerm s) (replaceUnit uTerm e) := by
  induction e with
  | var y =>
    by_cases hyx : y = x <;> simp [subst, replaceUnit, hyx]
  | unitVal =>
    simp only [subst, replaceUnit]
    have hx : x ∉ uTerm.fv := by rw [hu]; exact Finset.notMem_empty x
    exact (subst_of_not_mem_fv hx).symm
  | abs y e ih =>
    by_cases hyx : y = x <;> simp [subst, replaceUnit, hyx, ih]
  | app e₁ e₂ ih₁ ih₂ => simp [subst, replaceUnit, ih₁, ih₂]

end ULamTerm

/-- Simply typed `λ`-calculus with `unit` typing judgment. -/
inductive ULamTyping {V Base : Type*} [DecidableEq V] :
    List (V × UnitTy Base) → ULamTerm V → UnitTy Base → Prop where
  /-- Variable rule. -/
  | var {Γ x A} : ctxLookup x Γ = some A → ULamTyping Γ (.var x) A
  /-- Unit introduction rule. -/
  | unitVal {Γ} : ULamTyping Γ .unitVal .unit
  /-- Lambda abstraction rule. -/
  | abs {Γ x A B e} : ULamTyping ((x, A) :: Γ) e B → ULamTyping Γ (.abs x e) (.arrow A B)
  /-- Application rule. -/
  | app {Γ e₁ e₂ A B} : ULamTyping Γ e₁ (.arrow A B) → ULamTyping Γ e₂ A →
      ULamTyping Γ (.app e₁ e₂) B

/-- Context-lookup monotonicity for `ULamTyping`. -/
theorem ulamTyping_mono {V Base : Type*} [DecidableEq V]
    {Γ₁ Γ₂ : List (V × UnitTy Base)} {e : ULamTerm V} {A : UnitTy Base}
    (ht : ULamTyping Γ₁ e A)
    (hsub : ∀ x T, ctxLookup x Γ₁ = some T → ctxLookup x Γ₂ = some T) :
    ULamTyping Γ₂ e A := by
  induction ht generalizing Γ₂ with
  | var h => exact ULamTyping.var (hsub _ _ h)
  | unitVal => exact ULamTyping.unitVal
  | @abs Γ x A B e _ ih =>
    apply ULamTyping.abs
    apply ih
    intro y T hT
    simp only [ctxLookup_cons] at hT ⊢
    split_ifs at hT ⊢ with hxy
    · exact hT
    · exact hsub y T hT
  | app _ _ ih₁ ih₂ => exact ULamTyping.app (ih₁ hsub) (ih₂ hsub)

/-- Single-step `β`-reduction on `ULamTerm` (capture-free: requires `e₂.fv = ∅` or `x ∉ e₁.fv`). -/
inductive ULamRed {V : Type*} [DecidableEq V] : ULamTerm V → ULamTerm V → Prop where
  /-- Capture-free `β`-reduction. -/
  | beta (x : V) (e₁ e₂ : ULamTerm V) (hcf : e₂.fv = ∅ ∨ x ∉ e₁.fv) :
      ULamRed (.app (.abs x e₁) e₂) (ULamTerm.subst x e₂ e₁)
  /-- Congruence under `abs`. -/
  | abs {x e e'} : ULamRed e e' → ULamRed (.abs x e) (.abs x e')
  /-- Congruence in function position. -/
  | appL {e₁ e₁' e₂} : ULamRed e₁ e₁' → ULamRed (.app e₁ e₂) (.app e₁' e₂)
  /-- Congruence in argument position. -/
  | appR {e₁ e₂ e₂'} : ULamRed e₂ e₂' → ULamRed (.app e₁ e₂) (.app e₁ e₂')

theorem ulamMRed_abs {V : Type*} [DecidableEq V] {x : V} {e e' : ULamTerm V}
    (h : Relation.ReflTransGen ULamRed e e') :
    Relation.ReflTransGen ULamRed (.abs x e) (.abs x e') := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (.abs step)

theorem ulamMRed_appL {V : Type*} [DecidableEq V] {e₁ e₁' e₂ : ULamTerm V}
    (h : Relation.ReflTransGen ULamRed e₁ e₁') :
    Relation.ReflTransGen ULamRed (.app e₁ e₂) (.app e₁' e₂) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (.appL step)

theorem ulamMRed_appR {V : Type*} [DecidableEq V] {e₁ e₂ e₂' : ULamTerm V}
    (h : Relation.ReflTransGen ULamRed e₂ e₂') :
    Relation.ReflTransGen ULamRed (.app e₁ e₂) (.app e₁ e₂') := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (.appR step)

/-- Compositional leaf-thunking Davies–Pfenning translation `λ_e^{→□} → ULamTerm`
(`main.tex:370-388`), using `none` as the fresh dummy `unit`-binder variable and
`some (Sum.inl x)` / `some (Sum.inr u)` for ordinary and modal variables. -/
def trEAB {Var MVar : Type*} : EABTerm Var MVar → ULamTerm (Option (Var ⊕ MVar))
  | .var x => .var (some (.inl x))
  | .mvar u => .app (.var (some (.inr u))) .unitVal
  | .abs x e => .abs (some (.inl x)) (trEAB e)
  | .app e₁ e₂ => .app (trEAB e₁) (trEAB e₂)
  | .box e => .abs none (trEAB e)
  | .letbox u e₁ e₂ => .app (.abs (some (.inr u)) (trEAB e₂)) (trEAB e₁)

/-- Substitution-based Davies–Pfenning translation (`main.tex:373-376`), which performs
`[x () / u]` at each `letbox` binder rather than directly at `mvar` leaves. -/
def trEABSubst {Var MVar : Type*} [DecidableEq Var] [DecidableEq MVar] :
    EABTerm Var MVar → ULamTerm (Option (Var ⊕ MVar))
  | .var x => .var (some (.inl x))
  | .mvar u => .var (some (.inr u))
  | .abs x e => .abs (some (.inl x)) (trEABSubst e)
  | .app e₁ e₂ => .app (trEABSubst e₁) (trEABSubst e₂)
  | .box e => .abs none (trEABSubst e)
  | .letbox u e₁ e₂ =>
    .app
      (.abs (some (.inr u))
        (ULamTerm.subst (some (.inr u)) (.app (.var (some (.inr u))) .unitVal)
          (trEABSubst e₂)))
      (trEABSubst e₁)

/-- The fresh dummy variable `none` never occurs free in `trEAB e` (`main.tex:373`). -/
theorem none_not_mem_fv_trEAB {Var MVar : Type*} [DecidableEq Var] [DecidableEq MVar]
    (e : EABTerm Var MVar) : none ∉ (trEAB e).fv := by
  induction e with
  | var _ => simp [trEAB, ULamTerm.fv]
  | mvar _ => simp [trEAB, ULamTerm.fv]
  | abs _ _ ih => simp [trEAB, ULamTerm.fv, ih]
  | app _ _ ih₁ ih₂ => simp [trEAB, ULamTerm.fv, ih₁, ih₂]
  | box _ _ => simp [trEAB, ULamTerm.fv]
  | letbox _ _ _ ih₁ ih₂ => simp [trEAB, ULamTerm.fv, ih₁, ih₂]

/-- Free variables of `trEAB e` correspond exactly to `e.fv` and `e.fmv`. -/
theorem fv_trEAB_subset {Var MVar : Type*} [DecidableEq Var] [DecidableEq MVar]
    (e : EABTerm Var MVar) (v : Option (Var ⊕ MVar)) (hv : v ∈ (trEAB e).fv) :
    (∃ x ∈ e.fv, v = some (.inl x)) ∨ (∃ u ∈ e.fmv, v = some (.inr u)) := by
  induction e with
  | var x =>
    simp only [trEAB, ULamTerm.fv, Finset.mem_singleton] at hv
    exact Or.inl ⟨x, Finset.mem_singleton_self x, hv⟩
  | mvar u =>
    simp only [trEAB, ULamTerm.fv, Finset.union_empty, Finset.mem_singleton] at hv
    exact Or.inr ⟨u, Finset.mem_singleton_self u, hv⟩
  | abs x e ih =>
    simp only [trEAB, ULamTerm.fv, Finset.mem_erase] at hv
    rcases ih hv.2 with ⟨y, hy, rfl⟩ | ⟨u, hu, rfl⟩
    · have hyx : y ≠ x := fun h => hv.1 (by rw [h])
      exact Or.inl ⟨y, Finset.mem_erase.mpr ⟨hyx, hy⟩, rfl⟩
    · exact Or.inr ⟨u, hu, rfl⟩
  | app e₁ e₂ ih₁ ih₂ =>
    simp only [trEAB, ULamTerm.fv, Finset.mem_union] at hv
    rcases hv with h | h
    · rcases ih₁ h with ⟨x, hx, rfl⟩ | ⟨u, hu, rfl⟩
      · exact Or.inl ⟨x, Finset.mem_union_left _ hx, rfl⟩
      · exact Or.inr ⟨u, Finset.mem_union_left _ hu, rfl⟩
    · rcases ih₂ h with ⟨x, hx, rfl⟩ | ⟨u, hu, rfl⟩
      · exact Or.inl ⟨x, Finset.mem_union_right _ hx, rfl⟩
      · exact Or.inr ⟨u, Finset.mem_union_right _ hu, rfl⟩
  | box e ih =>
    simp only [trEAB, ULamTerm.fv, Finset.mem_erase] at hv
    exact ih hv.2
  | letbox u e₁ e₂ ih₁ ih₂ =>
    simp only [trEAB, ULamTerm.fv, Finset.mem_union, Finset.mem_erase] at hv
    rcases hv with ⟨hne, h⟩ | h
    · rcases ih₂ h with ⟨x, hx, rfl⟩ | ⟨w, hw, rfl⟩
      · exact Or.inl ⟨x, Finset.mem_union_right _ hx, rfl⟩
      · have hwu : w ≠ u := fun h' => hne (by rw [h'])
        exact Or.inr ⟨w, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwu, hw⟩), rfl⟩
    · rcases ih₁ h with ⟨x, hx, rfl⟩ | ⟨w, hw, rfl⟩
      · exact Or.inl ⟨x, Finset.mem_union_left _ hx, rfl⟩
      · exact Or.inr ⟨w, Finset.mem_union_left _ hw, rfl⟩

/-- If `e` is closed (`e.fv = ∅ ∧ e.fmv = ∅`), then `trEAB e` is closed. -/
theorem fv_trEAB_empty {Var MVar : Type*} [DecidableEq Var] [DecidableEq MVar]
    {e : EABTerm Var MVar} (h : e.fv = ∅ ∧ e.fmv = ∅) : (trEAB e).fv = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false]
  intro hv
  rcases fv_trEAB_subset e v hv with ⟨x, hx, _⟩ | ⟨u, hu, _⟩
  · rw [h.1] at hx; exact Finset.notMem_empty x hx
  · rw [h.2] at hu; exact Finset.notMem_empty u hu

/-- Auxiliary simultaneous leaf-thunking function `thunkMVars S` replacing `var (some (inr u))`
by `app (var (some (inr u))) unitVal` for `u ∈ S`. -/
private def thunkMVars {Var MVar : Type*} [DecidableEq Var] [DecidableEq MVar]
    (S : Finset MVar) : ULamTerm (Option (Var ⊕ MVar)) → ULamTerm (Option (Var ⊕ MVar))
  | .var (some (.inr u)) =>
    if u ∈ S then .app (.var (some (.inr u))) .unitVal else .var (some (.inr u))
  | .var v => .var v
  | .unitVal => .unitVal
  | .abs (some (.inr u)) e => .abs (some (.inr u)) (thunkMVars (S.erase u) e)
  | .abs v e => .abs v (thunkMVars S e)
  | .app e₁ e₂ => .app (thunkMVars S e₁) (thunkMVars S e₂)

private theorem thunkMVars_subst_mvar {Var MVar : Type*} [DecidableEq Var] [DecidableEq MVar]
    (S : Finset MVar) (u : MVar) (t : ULamTerm (Option (Var ⊕ MVar))) :
    thunkMVars (S.erase u)
      (ULamTerm.subst (some (.inr u)) (.app (.var (some (.inr u))) .unitVal) t) =
    thunkMVars (insert u S) t := by
  induction t generalizing S with
  | var v =>
    cases v with
    | none => simp [ULamTerm.subst, thunkMVars]
    | some s =>
      cases s with
      | inl x => simp [ULamTerm.subst, thunkMVars]
      | inr w =>
        by_cases hwu : w = u
        · subst hwu
          simp [ULamTerm.subst, thunkMVars]
        · simp [ULamTerm.subst, thunkMVars, hwu]
  | unitVal => rfl
  | abs v e ih =>
    cases v with
    | none => simp [ULamTerm.subst, thunkMVars, ih]
    | some s =>
      cases s with
      | inl x => simp [ULamTerm.subst, thunkMVars, ih]
      | inr w =>
        by_cases hwu : w = u
        · subst hwu
          have hset : (insert w S).erase w = S.erase w := Finset.erase_insert_eq_erase S w
          simp [ULamTerm.subst, thunkMVars, hset]
        · have hset1 : (S.erase u).erase w = (S.erase w).erase u := Finset.erase_right_comm
          have hset2 : (insert u S).erase w = insert u (S.erase w) :=
            Finset.erase_insert_of_ne (Ne.symm hwu)
          simp only [ULamTerm.subst, Option.some.injEq, Sum.inr.injEq, hwu, ↓reduceIte,
            thunkMVars, hset1, hset2]
          exact congrArg (ULamTerm.abs (some (.inr w))) (ih (S.erase w))
  | app e₁ e₂ ih₁ ih₂ => simp [ULamTerm.subst, thunkMVars, ih₁, ih₂]

private theorem thunkMVars_trEABSubst {Var MVar : Type*} [DecidableEq Var] [DecidableEq MVar]
    (e : EABTerm Var MVar) (S : Finset MVar) (hS : e.fmv ⊆ S) :
    thunkMVars S (trEABSubst e) = trEAB e := by
  induction e generalizing S with
  | var _ => rfl
  | mvar u =>
    have hu : u ∈ S := hS (Finset.mem_singleton_self u)
    simp [trEABSubst, trEAB, thunkMVars, hu]
  | abs x e ih => exact congrArg (ULamTerm.abs (some (.inl x))) (ih S hS)
  | app e₁ e₂ ih₁ ih₂ =>
    simp only [EABTerm.fmv, Finset.union_subset_iff] at hS
    exact congrArg₂ ULamTerm.app (ih₁ S hS.1) (ih₂ S hS.2)
  | box e ih => exact congrArg (ULamTerm.abs none) (ih S hS)
  | letbox u e₁ e₂ ih₁ ih₂ =>
    simp only [EABTerm.fmv, Finset.union_subset_iff] at hS
    simp only [trEABSubst, trEAB, thunkMVars]
    congr 1
    · congr 1
      rw [thunkMVars_subst_mvar]
      apply ih₂
      intro w hw
      by_cases hwu : w = u
      · subst hwu; exact Finset.mem_insert_self w S
      · exact Finset.mem_insert_of_mem (hS.2 (Finset.mem_erase.mpr ⟨hwu, hw⟩))
    · exact ih₁ S hS.1

private theorem thunkMVars_empty {Var MVar : Type*} [DecidableEq Var] [DecidableEq MVar]
    (t : ULamTerm (Option (Var ⊕ MVar))) : thunkMVars ∅ t = t := by
  induction t with
  | var v =>
    cases v with
    | none => rfl
    | some s => cases s <;> simp [thunkMVars]
  | unitVal => rfl
  | abs v e ih =>
    cases v with
    | none => simpa [thunkMVars] using ih
    | some s =>
      cases s with
      | inl _ => simpa [thunkMVars] using ih
      | inr _ => simpa [thunkMVars] using ih
  | app e₁ e₂ ih₁ ih₂ => simp [thunkMVars, ih₁, ih₂]

/-- Equivalence of the compositional translation `trEAB` and Davies–Pfenning's substitution-based
translation `trEABSubst` on any term without free modal variables (`main.tex:384-388`). -/
theorem trEAB_eq_trEABSubst {Var MVar : Type*} [DecidableEq Var] [DecidableEq MVar]
    {e : EABTerm Var MVar} (h : e.fmv = ∅) : trEAB e = trEABSubst e := by
  have hsub : e.fmv ⊆ ∅ := by rw [h]
  have hth := thunkMVars_trEABSubst e ∅ hsub
  rw [thunkMVars_empty] at hth
  exact hth.symm

/-- Context translation for `trEAB` (`main.tex:372`): ordinary variables keep `trTy A`, while
modal variables receive thunk type `unit → trTy A`. -/
def trCtx {Var MVar Base : Type*}
    (Δ : List (MVar × ModalTy Base)) (Γ : List (Var × ModalTy Base)) :
    List (Option (Var ⊕ MVar) × UnitTy Base) :=
  (Γ.map fun p => (some (.inl p.1), trTy p.2)) ++
    (Δ.map fun p => (some (.inr p.1), .arrow .unit (trTy p.2)))

private theorem ctxLookup_map_inl {Var MVar Base : Type*} [DecidableEq Var] [DecidableEq MVar]
    (Γ : List (Var × ModalTy Base)) (x : Var) :
    ctxLookup (some (.inl x))
      (Γ.map fun p => ((some (.inl p.1) : Option (Var ⊕ MVar)), trTy p.2)) =
      (ctxLookup x Γ).map trTy := by
  induction Γ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y, T⟩
    by_cases h : x = y <;> simp [h, ih]

private theorem ctxLookup_map_inl_inr {Var MVar Base : Type*} [DecidableEq Var] [DecidableEq MVar]
    (Γ : List (Var × ModalTy Base)) (u : MVar) :
    ctxLookup (some (.inr u))
      (Γ.map fun p => ((some (.inl p.1) : Option (Var ⊕ MVar)), trTy p.2)) = none := by
  induction Γ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y, T⟩
    simp [ih]

private theorem ctxLookup_map_inr {Var MVar Base : Type*} [DecidableEq Var] [DecidableEq MVar]
    (Δ : List (MVar × ModalTy Base)) (u : MVar) :
    ctxLookup (some (.inr u))
      (Δ.map fun p => ((some (.inr p.1) : Option (Var ⊕ MVar)),
        UnitTy.arrow .unit (trTy p.2))) =
      (ctxLookup u Δ).map (fun A => .arrow .unit (trTy A)) := by
  induction Δ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨w, T⟩
    by_cases h : u = w <;> simp [h, ih]

private theorem ctxLookup_append {α β : Type*} [DecidableEq α] (l₁ l₂ : List (α × β)) (k : α) :
    ctxLookup k (l₁ ++ l₂) =
      match ctxLookup k l₁ with | some v => some v | none => ctxLookup k l₂ := by
  induction l₁ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [List.cons_append, ctxLookup_cons]
    split_ifs with h
    · rfl
    · exact ih

/-- Type preservation of the Davies–Pfenning translation `trEAB` (`main.tex:370-378`):
if `Δ ; Γ ⊢ e : A` in `λ_e^{→□}`, then `trCtx Δ Γ ⊢ trEAB e : trTy A` in STLC + `unit`. -/
theorem trEAB_typing {Var MVar Base : Type*} [DecidableEq Var] [DecidableEq MVar]
    {Δ : List (MVar × ModalTy Base)} {Γ : List (Var × ModalTy Base)}
    {e : EABTerm Var MVar} {A : ModalTy Base} (ht : EABTyping Δ Γ e A) :
    ULamTyping (trCtx Δ Γ) (trEAB e) (trTy A) := by
  induction ht with
  | @var Δ Γ x A hx =>
    apply ULamTyping.var
    rw [trCtx, ctxLookup_append, ctxLookup_map_inl, hx]
    rfl
  | @mvar Δ Γ u A hu =>
    apply ULamTyping.app _ ULamTyping.unitVal
    apply ULamTyping.var
    rw [trCtx, ctxLookup_append, ctxLookup_map_inl_inr, ctxLookup_map_inr, hu]
    rfl
  | abs _ ih =>
    exact ULamTyping.abs ih
  | app _ _ ih₁ ih₂ =>
    exact ULamTyping.app ih₁ ih₂
  | @box Δ Γ e A _ ih =>
    apply ULamTyping.abs
    apply ulamTyping_mono ih
    intro v T hv
    simp only [trCtx, List.map_nil, List.nil_append] at hv
    have hv' : ∃ u, v = some (.inr u) := by
      have haux : ∀ (Δ' : List (MVar × ModalTy Base)),
          ctxLookup v (Δ'.map fun p => ((some (.inr p.1) : Option (Var ⊕ MVar)),
            UnitTy.arrow .unit (trTy p.2))) = some T →
          ∃ u, v = some (.inr u) := by
        intro Δ' h
        induction Δ' with
        | nil => simp at h
        | cons p rest ihΔ =>
          rcases p with ⟨w, U⟩
          simp only [List.map_cons, ctxLookup_cons] at h
          split_ifs at h with heq
          · exact ⟨w, heq⟩
          · exact ihΔ h
      exact haux Δ hv
    obtain ⟨u, rfl⟩ := hv'
    simp only [ctxLookup_cons, reduceCtorEq, ↓reduceIte]
    rw [trCtx, ctxLookup_append, ctxLookup_map_inl_inr]
    exact hv
  | @letbox Δ Γ u e₁ e₂ A B _ _ ih₁ ih₂ =>
    apply ULamTyping.app _ ih₁
    apply ULamTyping.abs
    apply ulamTyping_mono ih₂
    intro v T hv
    rw [trCtx, List.map_cons, ctxLookup_append] at hv
    simp only [ctxLookup_cons]
    cases hΓ : ctxLookup v
        (Γ.map fun p => ((some (.inl p.1) : Option (Var ⊕ MVar)), trTy p.2)) with
    | some val =>
      rw [hΓ] at hv
      have hne : v ≠ some (.inr u) := by
        intro heq; subst heq
        rw [ctxLookup_map_inl_inr] at hΓ
        cases hΓ
      simp only [hne, ↓reduceIte]
      rw [trCtx, ctxLookup_append, hΓ]
      exact hv
    | none =>
      rw [hΓ] at hv
      simp only [ctxLookup_cons] at hv
      split_ifs at hv with h
      · simp only [h, ↓reduceIte]; exact hv
      · simp only [h, ↓reduceIte]
        rw [trCtx, ctxLookup_append, hΓ]
        exact hv

/-- Substituting a thunk `λ none. t` for modal variable `u` in `trEAB e₂` reduces in `ULamRed`
to `trEAB (substMVar u e₁ e₂)` whenever `e₁` is closed. -/
private theorem ulamSubst_trEAB_mred {Var MVar : Type*} [DecidableEq Var] [DecidableEq MVar]
    (u : MVar) (e₁ e₂ : EABTerm Var MVar) :
    Relation.ReflTransGen ULamRed
      (ULamTerm.subst (some (.inr u)) (.abs none (trEAB e₁)) (trEAB e₂))
      (trEAB (EABTerm.substMVar u e₁ e₂)) := by
  induction e₂ with
  | var x => exact .refl
  | mvar v =>
    by_cases hvu : v = u
    · subst hvu
      simp only [trEAB, ULamTerm.subst, ↓reduceIte, EABTerm.substMVar]
      have h := Relation.ReflTransGen.single
        (ULamRed.beta none (trEAB e₁) .unitVal (Or.inl rfl))
      rwa [ULamTerm.subst_of_not_mem_fv (none_not_mem_fv_trEAB e₁)] at h
    · simp only [trEAB, ULamTerm.subst, Option.some.injEq, Sum.inr.injEq, hvu, ↓reduceIte,
        EABTerm.substMVar]
      exact .refl
  | abs x e ih => exact ulamMRed_abs ih
  | app a b iha ihb =>
    exact Relation.ReflTransGen.trans (ulamMRed_appL iha) (ulamMRed_appR ihb)
  | box e ih => exact ulamMRed_abs ih
  | letbox v a b iha ihb =>
    by_cases hvu : v = u
    · subst hvu
      simp only [trEAB, ULamTerm.subst, ↓reduceIte, EABTerm.substMVar]
      exact ulamMRed_appR iha
    · simp only [trEAB, ULamTerm.subst, Option.some.injEq, Sum.inr.injEq, hvu, ↓reduceIte,
        EABTerm.substMVar]
      exact Relation.ReflTransGen.trans (ulamMRed_appL (ulamMRed_abs ihb)) (ulamMRed_appR iha)

/-- Simulation of `letbox` reduction under Davies–Pfenning's translation (`main.tex:261, 370-388`):
`trEAB (let box u = box e₁ in e₂) ↠β trEAB ([e₁ / u] e₂)`. -/
theorem trEAB_simulates_letbox {Var MVar : Type*} [DecidableEq Var] [DecidableEq MVar]
    (u : MVar) {e₁ : EABTerm Var MVar} (h₁ : e₁.fv = ∅ ∧ e₁.fmv = ∅) (e₂ : EABTerm Var MVar) :
    Relation.ReflTransGen ULamRed
      (trEAB (.letbox u (.box e₁) e₂))
      (trEAB (EABTerm.substMVar u e₁ e₂)) := by
  have hcl : (ULamTerm.abs none (trEAB e₁)).fv = ∅ := by
    simp [ULamTerm.fv, fv_trEAB_empty h₁]
  simp only [trEAB]
  exact Relation.ReflTransGen.trans
    (.single (ULamRed.beta (some (.inr u)) (trEAB e₂) (.abs none (trEAB e₁)) (Or.inl hcl)))
    (ulamSubst_trEAB_mred u e₁ e₂)

private theorem ulamMRed_replaceUnit {V : Type*} [DecidableEq V]
    {uTerm : ULamTerm V} (hu : uTerm.fv = ∅) {t₁ t₂ : ULamTerm V}
    (h : Relation.ReflTransGen ULamRed t₁ t₂) :
    Relation.ReflTransGen ULamRed
      (ULamTerm.replaceUnit uTerm t₁) (ULamTerm.replaceUnit uTerm t₂) := by
  have hred : ∀ {a b : ULamTerm V},
      ULamRed a b → ULamRed (ULamTerm.replaceUnit uTerm a) (ULamTerm.replaceUnit uTerm b) := by
    intro a b hr
    induction hr with
    | beta x e₁ e₂ hcf =>
      simp only [ULamTerm.replaceUnit]
      rw [ULamTerm.replaceUnit_subst hu]
      apply ULamRed.beta
      rcases hcf with hb | ha
      · exact Or.inl (by rw [ULamTerm.replaceUnit_fv hu, hb])
      · exact Or.inr (by rw [ULamTerm.replaceUnit_fv hu]; exact ha)
    | abs _ ih => exact ULamRed.abs ih
    | appL _ ih => exact ULamRed.appL ih
    | appR _ ih => exact ULamRed.appR ih
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (hred step)

/-- Replacing `unitVal` by any closed term `uTerm` (such as `λ z. z` or `I`) preserves simulation
of `letbox` reduction (`main.tex:389-392`). -/
theorem trEAB_replaceUnit_simulates_letbox {Var MVar : Type*} [DecidableEq Var] [DecidableEq MVar]
    {uTerm : ULamTerm (Option (Var ⊕ MVar))} (hu : uTerm.fv = ∅)
    (u : MVar) {e₁ : EABTerm Var MVar} (h₁ : e₁.fv = ∅ ∧ e₁.fmv = ∅) (e₂ : EABTerm Var MVar) :
    Relation.ReflTransGen ULamRed
      (ULamTerm.replaceUnit uTerm (trEAB (.letbox u (.box e₁) e₂)))
      (ULamTerm.replaceUnit uTerm (trEAB (EABTerm.substMVar u e₁ e₂))) :=
  ulamMRed_replaceUnit hu (trEAB_simulates_letbox u h₁ e₂)

/-- Unconditional linear term-tree size bound for Davies–Pfenning's translation
(`main.tex:393-394`): `(trEAB e).ulSize ≤ 3 * e.eabSize` for every `e`. -/
theorem trEAB_size_linear {Var MVar : Type*} (e : EABTerm Var MVar) :
    (trEAB e).ulSize ≤ 3 * e.eabSize := by
  induction e with
  | var _ => simp [trEAB]
  | mvar _ => simp [trEAB]
  | abs _ _ ih => simp only [trEAB, ULamTerm.ulSize_abs, EABTerm.eabSize_abs]; omega
  | app _ _ ih₁ ih₂ => simp only [trEAB, ULamTerm.ulSize_app, EABTerm.eabSize_app]; omega
  | box _ ih => simp only [trEAB, ULamTerm.ulSize_abs, EABTerm.eabSize_box]; omega
  | letbox _ _ _ ih₁ ih₂ =>
    simp only [trEAB, ULamTerm.ulSize_app, ULamTerm.ulSize_abs, EABTerm.eabSize_letbox]
    omega

/-! ### Section 3.1: De Bruijn `λ_e^{→□}` and translation to `Cslib.SKI` (`main.tex:380-402`) -/

/-- De Bruijn representation of `λ_e^{→□}` where ordinary `λ`-binders and `letbox` binders share
the same de Bruijn height metric (`main.tex:395-401`). -/
inductive DBEABTerm : Type where
  /-- Ordinary variable at de Bruijn index `k`. -/
  | var (k : ℕ) : DBEABTerm
  /-- Modal/code variable at de Bruijn index `k`. -/
  | mvar (k : ℕ) : DBEABTerm
  /-- Ordinary `λ`-abstraction. -/
  | abs (e : DBEABTerm) : DBEABTerm
  /-- Application. -/
  | app (e₁ e₂ : DBEABTerm) : DBEABTerm
  /-- Code quotation `box e`. -/
  | box (e : DBEABTerm) : DBEABTerm
  /-- Code elimination `letbox e₁ in e₂` binding index `0` in `e₂`. -/
  | letbox (e₁ e₂ : DBEABTerm) : DBEABTerm
deriving DecidableEq, Repr

namespace DBEABTerm

/-- Single-hole contexts for de Bruijn `λ_e^{→□}` terms. -/
inductive Context : Type where
  /-- Context hole `[·]`. -/
  | hole : Context
  | abs (C : Context) : Context
  | appL (C : Context) (e : DBEABTerm) : Context
  | appR (e : DBEABTerm) (C : Context) : Context
  | box (C : Context) : Context
  | letboxL (C : Context) (e₂ : DBEABTerm) : Context
  | letboxR (e₁ : DBEABTerm) (C : Context) : Context
deriving DecidableEq, Repr

/-- Plug a `DBEABTerm` into a single-hole context. -/
def Context.fill : Context → DBEABTerm → DBEABTerm
  | .hole, e => e
  | .abs C, e => .abs (C.fill e)
  | .appL C e₂, e => .app (C.fill e) e₂
  | .appR e₁ C, e => .app e₁ (C.fill e)
  | .box C, e => .box (C.fill e)
  | .letboxL C e₂, e => .letbox (C.fill e) e₂
  | .letboxR e₁ C, e => .letbox e₁ (C.fill e)

/-- De Bruijn size metric for `DBEABTerm` (index `k` has size `k + 1`, matching `DBTerm.dbSize`
and `main.tex:397-399`). -/
def dbSize : DBEABTerm → ℕ
  | .var k => k + 1
  | .mvar k => k + 1
  | .abs e => 1 + e.dbSize
  | .app e₁ e₂ => 1 + e₁.dbSize + e₂.dbSize
  | .box e => 1 + e.dbSize
  | .letbox e₁ e₂ => 1 + e₁.dbSize + e₂.dbSize

/-- Term-tree node count for `DBEABTerm`. -/
def nodeSize : DBEABTerm → ℕ
  | .var _ => 1
  | .mvar _ => 1
  | .abs e => 1 + e.nodeSize
  | .app e₁ e₂ => 1 + e₁.nodeSize + e₂.nodeSize
  | .box e => 1 + e.nodeSize
  | .letbox e₁ e₂ => 1 + e₁.nodeSize + e₂.nodeSize

/-- Maximum de Bruijn scope depth needed in a `DBEABTerm`. -/
def maxScope : DBEABTerm → ℕ
  | .var k => k + 1
  | .mvar k => k + 1
  | .abs e => e.maxScope
  | .app e₁ e₂ => max e₁.maxScope e₂.maxScope
  | .box e => e.maxScope
  | .letbox e₁ e₂ => max e₁.maxScope e₂.maxScope

end DBEABTerm

/-- Compositional translation from de Bruijn `λ_e^{→□}` to pure de Bruijn `λ`-terms (`DBTerm`),
using `λ. 0` (`I`) in place of `()` and `K = λ. λ. 1` to form thunks without shifting indices
(`main.tex:380-401`). -/
def trDBEAB : DBEABTerm → DBTerm
  | .var k => .var k
  | .mvar k => .app (.var k) (.abs (.var 0))
  | .abs e => .abs (trDBEAB e)
  | .app e₁ e₂ => .app (trDBEAB e₁) (trDBEAB e₂)
  | .box e => .app (.abs (.abs (.var 1))) (trDBEAB e)
  | .letbox e₁ e₂ => .app (.abs (trDBEAB e₂)) (trDBEAB e₁)

/-- `trDBEAB` increases de Bruijn size by at most a linear factor of `5` (`main.tex:395-401`). -/
theorem trDBEAB_dbSize_linear (e : DBEABTerm) : (trDBEAB e).dbSize ≤ 5 * e.dbSize := by
  induction e with
  | var k => simp [trDBEAB, DBEABTerm.dbSize]
  | mvar k => simp [trDBEAB, DBEABTerm.dbSize]; omega
  | abs e ih => simp only [trDBEAB, DBTerm.dbSize_abs, DBEABTerm.dbSize]; omega
  | app e₁ e₂ ih₁ ih₂ => simp only [trDBEAB, DBTerm.dbSize_app, DBEABTerm.dbSize]; omega
  | box e ih =>
    simp only [trDBEAB, DBTerm.dbSize_app, DBTerm.dbSize_abs, DBTerm.dbSize_var,
      DBEABTerm.dbSize]
    omega
  | letbox e₁ e₂ ih₁ ih₂ =>
    simp only [trDBEAB, DBTerm.dbSize_app, DBTerm.dbSize_abs, DBEABTerm.dbSize]
    omega

/-- `trDBEAB` increases node count by at most a linear factor of `5`. -/
theorem trDBEAB_nodeSize_linear (e : DBEABTerm) : (trDBEAB e).nodeSize ≤ 5 * e.nodeSize := by
  induction e with
  | var _ => simp [trDBEAB, DBEABTerm.nodeSize]
  | mvar _ => simp [trDBEAB, DBEABTerm.nodeSize]
  | abs e ih => simp only [trDBEAB, DBTerm.nodeSize_abs, DBEABTerm.nodeSize]; omega
  | app e₁ e₂ ih₁ ih₂ => simp only [trDBEAB, DBTerm.nodeSize_app, DBEABTerm.nodeSize]; omega
  | box e ih =>
    simp only [trDBEAB, DBTerm.nodeSize_app, DBTerm.nodeSize_abs, DBTerm.nodeSize_var,
      DBEABTerm.nodeSize]
    omega
  | letbox e₁ e₂ ih₁ ih₂ =>
    simp only [trDBEAB, DBTerm.nodeSize_app, DBTerm.nodeSize_abs, DBEABTerm.nodeSize]
    omega

/-- `trDBEAB` preserves bounded scope depth (with floor `2` for the closed `K` combinator). -/
theorem maxScope_trDBEAB_le (e : DBEABTerm) : (trDBEAB e).maxScope ≤ max e.maxScope 2 := by
  induction e with
  | var k => simp [trDBEAB, DBEABTerm.maxScope]
  | mvar k => simp [trDBEAB, DBEABTerm.maxScope]
  | abs e ih => simpa [trDBEAB, DBEABTerm.maxScope] using ih
  | app e₁ e₂ ih₁ ih₂ =>
    simp only [trDBEAB, DBTerm.maxScope_app, DBEABTerm.maxScope]
    omega
  | box e ih =>
    simp only [trDBEAB, DBTerm.maxScope_app, DBTerm.maxScope_abs, DBTerm.maxScope_var,
      DBEABTerm.maxScope]
    omega
  | letbox e₁ e₂ ih₁ ih₂ =>
    simp only [trDBEAB, DBTerm.maxScope_app, DBTerm.maxScope_abs, DBEABTerm.maxScope]
    omega

/-- Composed compositional translation from `λ_e^{→□}` directly into Kiselyov's combinatory logic
denotations (`main.tex:380-402`): `kiselyov ∘ trDBEAB`. -/
def eabToKisDen (e : DBEABTerm) : KisDen :=
  kiselyov (trDBEAB e)

/-- Semantic compositionality of `eabToKisDen` (`main.tex:380-388`): replacing any subterm by one
with the same combinatory denotation in any `λ_e^{→□}` context preserves the combined denotation. -/
theorem eabToKisDen_compositional (C : DBEABTerm.Context) {e₁ e₂ : DBEABTerm}
    (h : eabToKisDen e₁ = eabToKisDen e₂) :
    eabToKisDen (C.fill e₁) = eabToKisDen (C.fill e₂) := by
  induction C with
  | hole => exact h
  | abs C ih => simpa [eabToKisDen, DBEABTerm.Context.fill, trDBEAB] using congrArg KisDen.lam ih
  | appL C e ih =>
    simpa [eabToKisDen, DBEABTerm.Context.fill, trDBEAB] using
      congrArg (fun d => KisDen.app d (kiselyov (trDBEAB e))) ih
  | appR e C ih =>
    simpa [eabToKisDen, DBEABTerm.Context.fill, trDBEAB] using
      congrArg (fun d => KisDen.app (kiselyov (trDBEAB e)) d) ih
  | box C ih =>
    simpa [eabToKisDen, DBEABTerm.Context.fill, trDBEAB] using
      congrArg (fun d => KisDen.app (kiselyov (.abs (.abs (.var 1)))) d) ih
  | letboxL C e₂ ih =>
    simpa [eabToKisDen, DBEABTerm.Context.fill, trDBEAB] using
      congrArg (fun d => KisDen.app (KisDen.lam (kiselyov (trDBEAB e₂))) d) ih
  | letboxR e₁ C ih =>
    simpa [eabToKisDen, DBEABTerm.Context.fill, trDBEAB] using
      congrArg (fun d => KisDen.app (KisDen.lam d) (kiselyov (trDBEAB e₁))) ih

/-- Operational soundness of `eabToKisDen` on `box` / `mvar` thunking (`main.tex:389-392`):
applying the translated thunk `box e` to `I` (or any combinator `u`) reduces in `Cslib.SKI` to
the evaluation of `e`. -/
theorem eabToKisDen_box_unthunk (e : DBEABTerm) (u : SKI) (env : List SKI) :
    Relation.ReflTransGen SKI.Red
      ((eabToKisDen (.box e)).eval env ⬝ u)
      ((eabToKisDen e).eval env) := by
  have hred : Relation.ReflTransGen SKI.Red
      ((kiselyov (.abs (.abs (.var 1)))).eval env ⬝ (eabToKisDen e).eval env ⬝ u)
      ((eabToKisDen e).eval env) := by
    have ha := kiselyov_abs_eval (.abs (.var 1)) ((eabToKisDen e).eval env) env
    have hb := kiselyov_abs_eval (.var 1) u ((eabToKisDen e).eval env :: env)
    have hv := kiselyov_var_eval (k := 1) (env := u :: (eabToKisDen e).eval env :: env) (by simp)
    exact Relation.ReflTransGen.trans (SKI.MRed.head u ha) (Relation.ReflTransGen.trans hb hv)
  have happ := kiselyov_app_eval (.abs (.abs (.var 1))) (trDBEAB e) env
  exact Relation.ReflTransGen.trans (SKI.MRed.head u happ) hred

/-- Operational soundness of `eabToKisDen` on `letbox (box e₁) (mvar 0)` (`main.tex:261, 389-392`):
unwrapping `box e₁` via `letbox` evaluates in `Cslib.SKI` to `(eabToKisDen e₁).eval env`. -/
theorem eabToKisDen_letbox_sound (e₁ : DBEABTerm) (env : List SKI) :
    Relation.ReflTransGen SKI.Red
      ((eabToKisDen (.letbox (.box e₁) (.mvar 0))).eval env)
      ((eabToKisDen e₁).eval env) := by
  have h1 := kiselyov_beta_eval (trDBEAB (.mvar 0)) (trDBEAB (.box e₁)) env
  have h2 := kiselyov_app_eval (.var 0) (.abs (.var 0)) ((eabToKisDen (.box e₁)).eval env :: env)
  have h3 := kiselyov_var_eval (k := 0) (env := (eabToKisDen (.box e₁)).eval env :: env) (by simp)
  have h4 := eabToKisDen_box_unthunk e₁ ((kiselyov (.abs (.var 0))).eval
    ((eabToKisDen (.box e₁)).eval env :: env)) env
  exact Relation.ReflTransGen.trans h1
    (Relation.ReflTransGen.trans h2
      (Relation.ReflTransGen.trans (SKI.MRed.head _ h3) h4))

/-- Linear combinatory size bound for the composed `λ_e^{→□} → SKI` translation under bounded
active-variable depth (`main.tex:126, 400-402`). -/
theorem eabToKisDen_size_linear {D : ℕ} {e : DBEABTerm} (hD : e.maxScope ≤ D) :
    (eabToKisDen e).skiSize ≤
      5 * (1 + 2 * KisDen.directorConst * (max D 2 + 1) * (max D 2 + 1)) * e.nodeSize := by
  have hscope : (trDBEAB e).maxScope ≤ max D 2 :=
    le_trans (maxScope_trDBEAB_le e) (max_le_max_right 2 hD)
  have hkis := kiselyov_skiSize_linear_of_bounded_depth hscope
  have hnode := trDBEAB_nodeSize_linear e
  have hmul := Nat.mul_le_mul_left
    (1 + 2 * KisDen.directorConst * (max D 2 + 1) * (max D 2 + 1)) hnode
  have hrew :
      (1 + 2 * KisDen.directorConst * (max D 2 + 1) * (max D 2 + 1)) * (5 * e.nodeSize) =
        5 * (1 + 2 * KisDen.directorConst * (max D 2 + 1) * (max D 2 + 1)) * e.nodeSize := by
    ring
  exact le_trans hkis (hrew ▸ hmul)

/-- Unconditional intended-domain joint non-vacuity witness for `λ_e^{→□}`: on concrete closed
code values `idTerm = λ x. x`, S4 modal typing, code closedness, compositional/substitution
translation equivalence, type preservation, `codeApp` reduction, and `letbox` simulation hold
simultaneously. -/
theorem lambdaEAB_nonvacuity_witness :
    let A : ModalTy ℕ := .arrow (.base 0) (.base 0)
    let idTerm : EABTerm ℕ ℕ := .abs 0 (.var 0)
    let prog : EABTerm ℕ ℕ :=
      .letbox 0 (.box idTerm) (.letbox 1 (.box idTerm) (.box (.app (.mvar 0) (.mvar 1))))
    EABTyping ([] : List (ℕ × ModalTy ℕ)) [] (.box idTerm) (.box A) ∧
    (idTerm.fv = ∅ ∧ idTerm.fmv = ∅) ∧
    EABTyping ([] : List (ℕ × ModalTy ℕ)) [] prog (.box A) ∧
    ULamTyping (trCtx ([] : List (ℕ × ModalTy ℕ)) []) (trEAB prog) (trTy (.box A)) ∧
    trEAB prog = trEABSubst prog ∧
    Relation.ReflTransGen EABRed prog (.box (.app idTerm idTerm)) ∧
    Relation.ReflTransGen ULamRed (trEAB (.letbox 0 (.box idTerm) (.mvar 0))) (trEAB idTerm) := by
  intro A idTerm prog
  have hIdA : EABTyping ([] : List (ℕ × ModalTy ℕ)) [] (.box idTerm) (.box A) :=
    .box (.abs (.var (by simp)))
  have hIdAA : EABTyping ([] : List (ℕ × ModalTy ℕ)) [] (.box idTerm) (.box (.arrow A A)) :=
    .box (.abs (.var (by simp)))
  have hcl : idTerm.fv = ∅ ∧ idTerm.fmv = ∅ := eab_box_closed hIdA
  have hprog : EABTyping ([] : List (ℕ × ModalTy ℕ)) [] prog (.box A) := by
    apply EABTyping.letbox (A := .arrow A A) hIdAA
    apply EABTyping.letbox (A := A) (.box (.abs (.var (by simp))))
    apply EABTyping.box
    apply EABTyping.app (A := A)
    · exact EABTyping.mvar (by simp)
    · exact EABTyping.mvar (by simp)
  have hfmv : prog.fmv = ∅ := by
    ext u
    simp only [Finset.notMem_empty, iff_false]
    intro hu
    obtain ⟨T, hT⟩ := eabTyping_fmv_mem hprog u hu
    simp at hT
  have hsim : Relation.ReflTransGen ULamRed
      (trEAB (.letbox 0 (.box idTerm) (.mvar 0))) (trEAB idTerm) := by
    simpa [EABTerm.substMVar] using trEAB_simulates_letbox 0 hcl (.mvar 0)
  exact ⟨hIdA, hcl, hprog, trEAB_typing hprog, trEAB_eq_trEABSubst hfmv,
    codeApp_reduces (by decide) hcl hcl, hsim⟩

end Papers.arxiv_1910_03217
