module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Hetzl, Jannik Vierling, "Clause Set
   Cycles and Induction", arXiv:1910.03917, https://arxiv.org/abs/1910.03917, DOI:
   https://doi.org/10.23638/LMCS-16(4:11)2020 (LMCS 16(4:11), 2020). Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1910_03917.TriangularOpenInduction

/-!
# Separation of Clause Set Cycles from Open Induction

This module formalizes Section 4 of *Clause Set Cycles and Induction*
(`DOI: 10.23638/LMCS-16(4:11)2020`, `arXiv:1910.03917`),
showing that refutability by clause set cycles is not contained in open induction
$I\mathrm{Open}(L)$:
- the $\mathsf{p}$-free sublanguage $L_\triangleright' = \{\mathsf{0}/0, \mathsf{s}/1, +/2,
  \triangleright/2\}$, the subtheory $T_\triangleright' = \{\mathrm{A4}, \mathrm{A5},
  \mathrm{A6}, \mathrm{A7}\}$, and the clause set $S_\triangleright(\eta)$ (`Definition 4.1`);
- `S_▷(η)` is refutable by a clause set cycle (`Lemma 4.2`);
- `IOpen(L'_▷) ⊢ ¬S_▷(η)` iff `T'_▷ + IOpen(L'_▷) ⊢ ∀ x ∃ y (x ▷ y)` (`Lemma 4.3`);
- `T_▷ + IOpen(L_▷) ⊬ ∀ x ∃ y (x ▷ y)` via Theorem 3.11, the universal Herbrand theorem, and the
  quadratic vs. linear growth rate in $\mathbb{N}^\triangleright$ (`Proposition 4.4`);
- `S_▷(η)` is refutable by a clause set cycle yet not refutable in `IOpen(L'_▷)`
  (`Corollary 4.5` and `Theorem 4.6`), together with the open incomparability conjecture
  (`Conjecture 4.7`).

## Main declarations

- `Papers.arxiv_1910_03917.TriPrimeFunc`, `LTriPrime`, `triPrimeNatLang`, `triPrimeToTri`:
  sublanguage $L_\triangleright'$ and embedding into $L_\triangleright$.
- `Papers.arxiv_1910_03917.clauseSetSTri`, `theoryTTriPrime`: clause set $S_\triangleright(\eta)$
  and theory $T_\triangleright'$.
- `Papers.arxiv_1910_03917.sTri_refutable_by_clause_set_cycle`: Lemma 4.2.
- `Papers.arxiv_1910_03917.clauseSetSTri_reduction`: Lemma 4.3.
- `Papers.arxiv_1910_03917.triangular_numbers_not_total_with_open_induction`: Proposition 4.4.
- `Papers.arxiv_1910_03917.sTri_refutable_and_not_in_iOpen`,
  `clause_set_cycles_not_contained_in_open_induction`: Corollary 4.5 and Theorem 4.6.
- `Papers.arxiv_1910_03917.clauseSetCyclesIncomparableWithOpenInduction`: Conjecture 4.7.

## Source correspondence

- Paper: `paper.tex` (`DOI: 10.23638/LMCS-16(4:11)2020`, `arXiv:1910.03917`, updated `2020-11-27`)
- Section 4 (`\label{sec:org567ac08}`, lines 614–729): Definition 4.1, Lemma 4.2, Lemma 4.3,
  Proposition 4.4,
  Corollary 4.5, Theorem 4.6, and Conjecture 4.7.
-/

public section

open FirstOrder FirstOrder.MSLanguage

namespace Papers.arxiv_1910_03917

universe u z₁

/-! ### 1. Sublanguage $L_\triangleright'$, $S_\triangleright(\eta)$, and $T_\triangleright'$ -/

/-- Function symbols `0/0`, `s/1`, `+/2` of `L'_▷` (omitting `p/1`). -/
inductive TriPrimeFunc : ℕ → Type
  | zero : TriPrimeFunc 0
  | succ : TriPrimeFunc 1
  | add : TriPrimeFunc 2
  deriving DecidableEq

/-- One-sorted sublanguage `L'_▷ = {0/0, s/1, +/2, ▷/2}`. -/
abbrev LTriPrime : MSLanguage.{0, 0, 0} Unit where
  Functions n _ _ := TriPrimeFunc n
  Relations n _ := TriRel n

/-- Distinguished natural-number sort structure on `L'_▷`. -/
abbrev triPrimeNatLang : NatSortLanguage Unit LTriPrime where
  nat := ()
  zero := TriPrimeFunc.zero
  succ := TriPrimeFunc.succ

/-- Term `0` in `L'_▷`. -/
def triPrimeZero {α : Unit → Type z₁} : LTriPrime.MSTerm α () :=
  triPrimeNatLang.zeroTerm

/-- Term `s(t)` in `L'_▷`. -/
def triPrimeSucc {α : Unit → Type z₁} (t : LTriPrime.MSTerm α ()) : LTriPrime.MSTerm α () :=
  triPrimeNatLang.succTerm t

/-- Term `t₁ + t₂` in `L'_▷`. -/
def triPrimeAdd {α : Unit → Type z₁} (t₁ t₂ : LTriPrime.MSTerm α ()) : LTriPrime.MSTerm α () :=
  .func (L := LTriPrime) (σ := fun _ ↦ ()) (s := ()) TriPrimeFunc.add
    (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => t₁ | ⟨1, _⟩ => t₂)

/-- Atomic formula `t₁ ▷ t₂` in `L'_▷`. -/
def triPrimeRel {α : Unit → Type z₁} {Γ : List Unit}
    (t₁ t₂ : LTriPrime.MSTerm (fun t ↦ α t ⊕ BVar Γ t) ()) : LTriPrime.MSBoundedFormula α Γ :=
  .rel (L := LTriPrime) (σ := fun _ ↦ ()) TriRel.tri
    (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => t₁ | ⟨1, _⟩ => t₂)

/-- Interpretation of `0` in an `L'_▷`-structure `M`. -/
def triPrimeZeroVal (M : Unit → Type u) [LTriPrime.MSStructure M] : M () :=
  triPrimeNatLang.zeroVal

/-- Interpretation of `s` in an `L'_▷`-structure `M`. -/
def triPrimeSuccVal (M : Unit → Type u) [LTriPrime.MSStructure M] (a : M ()) : M () :=
  triPrimeNatLang.succVal a

/-- Interpretation of `+` in an `L'_▷`-structure `M`. -/
def triPrimeAddVal (M : Unit → Type u) [LTriPrime.MSStructure M] (a b : M ()) : M () :=
  MSStructure.funMap (L := LTriPrime) (σ := fun _ ↦ ()) (s := ()) TriPrimeFunc.add
    (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b)

/-- Interpretation of `▷` in an `L'_▷`-structure `M`. -/
def triPrimeRelVal (M : Unit → Type u) [LTriPrime.MSStructure M] (a b : M ()) : Prop :=
  (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b) ∈
    MSStructure.relMap (L := LTriPrime) (σ := fun _ ↦ ()) TriRel.tri

lemma triPrimeZeroVal_def (M : Unit → Type u) [LTriPrime.MSStructure M] :
    triPrimeZeroVal M = triPrimeNatLang.zeroVal := by rw [triPrimeZeroVal]

lemma triPrimeSuccVal_def (M : Unit → Type u) [LTriPrime.MSStructure M] (a : M ()) :
    triPrimeSuccVal M a = triPrimeNatLang.succVal a := by rw [triPrimeSuccVal]

lemma triPrimeRelVal_def (M : Unit → Type u) [LTriPrime.MSStructure M] (a b : M ()) :
    triPrimeRelVal M a b ↔
      (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b) ∈
        MSStructure.relMap (L := LTriPrime) (σ := fun _ ↦ ()) TriRel.tri := by
  rw [triPrimeRelVal]; exact Iff.rfl

@[simp] lemma realize_triPrimeZero {α : Unit → Type z₁} {M : Unit → Type u}
    [LTriPrime.MSStructure M] (v : ∀ s, α s → M s) :
    (triPrimeZero (α := α)).realize v = triPrimeZeroVal M := by
  rw [triPrimeZero, triPrimeZeroVal]
  exact triPrimeNatLang.realize_zeroTerm v

@[simp] lemma realize_triPrimeSucc {α : Unit → Type z₁} {M : Unit → Type u}
    [LTriPrime.MSStructure M] (v : ∀ s, α s → M s) (t : LTriPrime.MSTerm α ()) :
    (triPrimeSucc t).realize v = triPrimeSuccVal M (t.realize v) := by
  rw [triPrimeSucc, triPrimeSuccVal]
  exact triPrimeNatLang.realize_succTerm v t

@[simp] lemma realize_triPrimeAdd {α : Unit → Type z₁} {M : Unit → Type u}
    [LTriPrime.MSStructure M] (v : ∀ s, α s → M s) (t₁ t₂ : LTriPrime.MSTerm α ()) :
    (triPrimeAdd t₁ t₂).realize v = triPrimeAddVal M (t₁.realize v) (t₂.realize v) := by
  simp only [triPrimeAdd, triPrimeAddVal, MSTerm.realize_func]
  congr 1; funext i; fin_cases i <;> rfl

@[simp] lemma realize_triPrimeRel {α : Unit → Type z₁} {Γ : List Unit}
    {M : Unit → Type u} [LTriPrime.MSStructure M]
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s)
    (t₁ t₂ : LTriPrime.MSTerm (fun t ↦ α t ⊕ BVar Γ t) ()) :
    (triPrimeRel (Γ := Γ) t₁ t₂).Realize v xs ↔
      triPrimeRelVal M (t₁.realize (fun r ↦ Sum.elim (v r) (@xs r)))
        (t₂.realize (fun r ↦ Sum.elim (v r) (@xs r))) := by
  simp only [triPrimeRel, triPrimeRelVal_def, MSBoundedFormula.realize_rel]
  refine iff_of_eq (congrArg (· ∈ MSStructure.relMap (L := LTriPrime) TriRel.tri) ?_)
  funext i; fin_cases i <;> rfl

lemma isQF_triPrimeRel {α : Unit → Type z₁} {Γ : List Unit}
    (t₁ t₂ : LTriPrime.MSTerm (fun t ↦ α t ⊕ BVar Γ t) ()) :
    (triPrimeRel (Γ := Γ) t₁ t₂).IsQF := by
  rw [triPrimeRel]
  exact (MSBoundedFormula.isAtomic_rel _ _).isQF

/-- Language embedding `L'_▷ →ᴸ L_▷` forgetting `p/1`. -/
def triPrimeToTri : LTriPrime →ᴸ LTri where
  onFunction
    | .zero => TriFunc.zero
    | .succ => TriFunc.succ
    | .add => TriFunc.add
  onRelation R := R

private lemma triPrimeToTri_reduct_vals (M : Unit → Type u) [LTri.MSStructure M] :
    let _ : LTriPrime.MSStructure M := triPrimeToTri.reduct M
    triPrimeZeroVal M = triZeroVal M ∧
    (∀ a, triPrimeSuccVal M a = triSuccVal M a) ∧
    (∀ a b, triPrimeAddVal M a b = triAddVal M a b) ∧
    (∀ a b, triPrimeRelVal M a b ↔ triRelVal M a b) := by
  let _ : LTriPrime.MSStructure M := triPrimeToTri.reduct M
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [triPrimeZeroVal_def, NatSortLanguage.zeroVal_def, triZeroVal_def,
      NatSortLanguage.zeroVal_def]; rfl
  · intro a
    rw [triPrimeSuccVal_def, NatSortLanguage.succVal_def, triSuccVal_def,
      NatSortLanguage.succVal_def]; rfl
  · intro a b; rw [triPrimeAddVal, triAddVal_def]; rfl
  · intro a b; rw [triPrimeRelVal_def, triRelVal_def]; exact Iff.rfl

private def tpEta {Δ : List Unit} :
    LTriPrime.MSTerm (fun r ↦ ParamVar () r ⊕ BVar Δ r) () :=
  .var (.inl .eta)

private def tpX0 {α : Unit → Type z₁} {Γ : List Unit} :
    LTriPrime.MSTerm (fun r ↦ α r ⊕ BVar (() :: Γ) r) () :=
  .var (.inr .zero)

private def tpX1 {α : Unit → Type z₁} {Γ : List Unit} :
    LTriPrime.MSTerm (fun r ↦ α r ⊕ BVar (() :: () :: Γ) r) () :=
  .var (.inr (.succ .zero))

/-- Clause set `S_▷(η)` consisting of `(A4)`–`(A7)` and `∀ y, ¬(η ▷ y)` (`Definition 4.1`). -/
def clauseSetSTri : ClauseSet triPrimeNatLang :=
  [ ⟨[()], [.posEq (triPrimeAdd tpX0 triPrimeZero) tpX0]⟩,
    ⟨[(), ()],
      [.posEq (triPrimeAdd tpX1 (triPrimeSucc tpX0)) (triPrimeSucc (triPrimeAdd tpX1 tpX0))]⟩,
    ⟨[], [.posRel TriRel.tri ![triPrimeZero, triPrimeZero] ]⟩,
    ⟨[(), ()],
      [.negRel TriRel.tri ![tpX1, tpX0],
       .posRel TriRel.tri ![triPrimeSucc tpX1, triPrimeAdd (triPrimeSucc tpX1) tpX0] ]⟩,
    ⟨[()], [.negRel TriRel.tri ![tpEta, tpX0] ]⟩ ]

/-- Axiom `(A4)` in `L'_▷`: `∀ x, x + 0 = x`. -/
def tpAxiomA4 : LTriPrime.MSSentence :=
  allsNil (.equal (triPrimeAdd (tpX0 (Γ := [])) triPrimeZero) tpX0)

/-- Axiom `(A5)` in `L'_▷`: `∀ x y, x + s(y) = s(x + y)`. -/
def tpAxiomA5 : LTriPrime.MSSentence :=
  allsNil (.equal (triPrimeAdd (tpX1 (Γ := [])) (triPrimeSucc tpX0))
    (triPrimeSucc (triPrimeAdd tpX1 tpX0)))

/-- Axiom `(A6)` in `L'_▷`: `0 ▷ 0`. -/
def tpAxiomA6 : LTriPrime.MSSentence :=
  allsNil (Δ := ([] : List Unit)) (triPrimeRel triPrimeZero triPrimeZero)

/-- Axiom `(A7)` in `L'_▷`: `∀ x y, x ▷ y → s(x) ▷ s(x) + y`. -/
def tpAxiomA7 : LTriPrime.MSSentence :=
  allsNil (triPrimeRel (tpX1 (Γ := [])) tpX0 ⟹
    triPrimeRel (triPrimeSucc tpX1) (triPrimeAdd (triPrimeSucc tpX1) tpX0))

/-- Theory `T'_▷ = {A4, A5, A6, A7}` over `L'_▷` (`paper.tex` line 654). -/
def theoryTTriPrime : LTriPrime.MSTheory :=
  {tpAxiomA4, tpAxiomA5, tpAxiomA6, tpAxiomA7}

/-- Sentence `∀ x, ∃ y, x ▷ y` in `L'_▷`. -/
def triPrimeTotalSentence : LTriPrime.MSSentence :=
  ((triPrimeRel (tpX1 (Γ := [])) tpX0).ex ()).all ()

/-- Sentence `∀ x, ∃ y, x ▷ y` in `L_▷`. -/
def triTotalSentence : LTri.MSSentence :=
  ((triRel (.var (.inr (.succ .zero))) (.var (.inr .zero))).ex ()).all ()

private lemma realize_triPrimeTotalSentence {M : Unit → Type u} [LTriPrime.MSStructure M] :
    M ⊨ triPrimeTotalSentence ↔ ∀ a : M (), ∃ b : M (), triPrimeRelVal M a b := by
  rw [triPrimeTotalSentence, MSSentence.realize_iff]
  simp only [MSBoundedFormula.realize_all, MSBoundedFormula.realize_ex, realize_triPrimeRel,
    tpX1, tpX0, MSTerm.realize_var, Sum.elim_inr, BVar.cons_succ, BVar.cons_zero]

private lemma realize_triTotalSentence {M : Unit → Type u} [LTri.MSStructure M] :
    M ⊨ triTotalSentence ↔ ∀ a : M (), ∃ b : M (), triRelVal M a b := by
  rw [triTotalSentence, MSSentence.realize_iff]
  simp only [MSBoundedFormula.realize_all, MSBoundedFormula.realize_ex, realize_triRel,
    MSTerm.realize_var, Sum.elim_inr, BVar.cons_succ, BVar.cons_zero]

private lemma tpRel_iff {M : Unit → Type*} [LTriPrime.MSStructure M]
    {Δ : List Unit} (v : ∀ s, ParamVar () s → M s) (xs : ∀ ⦃s⦄, BVar Δ s → M s)
    (t₁ t₂ : LTriPrime.MSTerm (fun r ↦ ParamVar () r ⊕ BVar Δ r) ()) :
    (MSBoundedFormula.rel (L := LTriPrime) TriRel.tri ![t₁, t₂]).Realize v xs ↔
      triPrimeRelVal M (t₁.realize (fun s ↦ Sum.elim (v s) (@xs s)))
        (t₂.realize (fun s ↦ Sum.elim (v s) (@xs s))) := by
  rw [MSBoundedFormula.realize_rel, triPrimeRelVal_def]
  refine iff_of_eq (congrArg (· ∈ MSStructure.relMap (L := LTriPrime) TriRel.tri) ?_)
  funext i; fin_cases i <;> rfl

lemma realize_clauseSetSTri {M : Unit → Type u} [LTriPrime.MSStructure M] (a : M ()) :
    clauseSetSTri.toFormula.Realize (paramVal a) ↔
      (∀ x : M (), triPrimeAddVal M x (triPrimeZeroVal M) = x) ∧
      (∀ x y : M (),
        triPrimeAddVal M x (triPrimeSuccVal M y) = triPrimeSuccVal M (triPrimeAddVal M x y)) ∧
      triPrimeRelVal M (triPrimeZeroVal M) (triPrimeZeroVal M) ∧
      (∀ x y : M (), triPrimeRelVal M x y →
        triPrimeRelVal M (triPrimeSuccVal M x) (triPrimeAddVal M (triPrimeSuccVal M x) y)) ∧
      (∀ y : M (), ¬ triPrimeRelVal M a y) := by
  simp only [clauseSetSTri, ClauseSet.realize_toFormula, Clause.realize_toFormula,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, Literal.toFormula_posEq, Literal.toFormula_posRel,
    Literal.toFormula_negRel, MSBoundedFormula.realize_equal, MSBoundedFormula.realize_not,
    tpRel_iff, realize_triPrimeAdd, realize_triPrimeZero, realize_triPrimeSucc,
    tpX0, tpX1, tpEta, MSTerm.realize_var, Sum.elim_inr, Sum.elim_inl, paramVal_eta]
  refine ⟨?_, ?_⟩
  · rintro ⟨h4, h5, h6, h7, hNot⟩
    refine ⟨fun x ↦ h4 (BVar.cons x BVar.elimNil),
      fun x y ↦ h5 (BVar.cons y (BVar.cons x BVar.elimNil)),
      h6 BVar.elimNil,
      fun x y hxy ↦ ?_,
      fun y ↦ hNot (BVar.cons y BVar.elimNil)⟩
    rcases h7 (BVar.cons y (BVar.cons x BVar.elimNil)) with hnot | hpos
    · exact absurd hxy hnot
    · exact hpos
  · rintro ⟨h4, h5, h6, h7, hNot⟩
    refine ⟨fun xs ↦ h4 (xs .zero),
      fun xs ↦ h5 (xs (.succ .zero)) (xs .zero),
      fun _ ↦ h6,
      fun xs ↦ ?_,
      fun xs ↦ hNot (xs .zero)⟩
    by_cases hxy : triPrimeRelVal M (xs (.succ .zero)) (xs .zero)
    · exact Or.inr (h7 _ _ hxy)
    · exact Or.inl hxy

private lemma models_theoryTTriPrime_iff {M : Unit → Type u} [LTriPrime.MSStructure M] :
    M ⊨ theoryTTriPrime ↔
      (∀ x : M (), triPrimeAddVal M x (triPrimeZeroVal M) = x) ∧
      (∀ x y : M (),
        triPrimeAddVal M x (triPrimeSuccVal M y) = triPrimeSuccVal M (triPrimeAddVal M x y)) ∧
      triPrimeRelVal M (triPrimeZeroVal M) (triPrimeZeroVal M) ∧
      (∀ x y : M (), triPrimeRelVal M x y →
        triPrimeRelVal M (triPrimeSuccVal M x) (triPrimeAddVal M (triPrimeSuccVal M x) y)) := by
  simp only [MSTheory.models_iff, theoryTTriPrime, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq]
  have h4 : M ⊨ tpAxiomA4 ↔ ∀ x : M (), triPrimeAddVal M x (triPrimeZeroVal M) = x := by
    rw [tpAxiomA4, MSSentence.realize_iff]
    change (allsNil _).Realize _ ↔ _
    simp only [realize_allsNil, MSBoundedFormula.realize_equal, realize_triPrimeAdd,
      realize_triPrimeZero, tpX0, MSTerm.realize_var, Sum.elim_inr]
    exact ⟨fun h x ↦ h (BVar.cons x BVar.elimNil), fun h xs ↦ h (xs .zero)⟩
  have h5 : M ⊨ tpAxiomA5 ↔ ∀ x y : M (),
      triPrimeAddVal M x (triPrimeSuccVal M y) = triPrimeSuccVal M (triPrimeAddVal M x y) := by
    rw [tpAxiomA5, MSSentence.realize_iff]
    change (allsNil _).Realize _ ↔ _
    simp only [realize_allsNil, MSBoundedFormula.realize_equal, realize_triPrimeAdd,
      realize_triPrimeSucc, tpX1, tpX0, MSTerm.realize_var, Sum.elim_inr]
    exact ⟨fun h x y ↦ h (BVar.cons y (BVar.cons x BVar.elimNil)),
      fun h xs ↦ h (xs (.succ .zero)) (xs .zero)⟩
  have h6 : M ⊨ tpAxiomA6 ↔ triPrimeRelVal M (triPrimeZeroVal M) (triPrimeZeroVal M) := by
    rw [tpAxiomA6, MSSentence.realize_iff]
    change (allsNil _).Realize _ ↔ _
    simp only [realize_allsNil, realize_triPrimeRel, realize_triPrimeZero]
    exact ⟨fun h ↦ h BVar.elimNil, fun h _ ↦ h⟩
  have h7 : M ⊨ tpAxiomA7 ↔ ∀ x y : M (), triPrimeRelVal M x y →
      triPrimeRelVal M (triPrimeSuccVal M x) (triPrimeAddVal M (triPrimeSuccVal M x) y) := by
    rw [tpAxiomA7, MSSentence.realize_iff]
    change (allsNil _).Realize _ ↔ _
    simp only [realize_allsNil, MSBoundedFormula.realize_imp, realize_triPrimeRel,
      realize_triPrimeSucc, realize_triPrimeAdd, tpX1, tpX0, MSTerm.realize_var, Sum.elim_inr]
    exact ⟨fun h x y ↦ h (BVar.cons y (BVar.cons x BVar.elimNil)),
      fun h xs ↦ h (xs (.succ .zero)) (xs .zero)⟩
  rw [h4, h5, h6, h7]

/-! ### 2. Cycle Refutation, Reduction, and Unprovability (`Lemma 4.2`–`Conjecture 4.7`) -/

/-- `S_▷(η)` is a clause set cycle (`Lemma 4.2`). -/
theorem isClauseSetCycle_clauseSetSTri :
    IsClauseSetCycle triPrimeNatLang clauseSetSTri where
  step M _ _ a h := by
    rw [realize_clauseSetSTri] at h ⊢
    rcases h with ⟨h4, h5, h6, h7, hNot⟩
    refine ⟨h4, h5, h6, h7, fun y hy ↦ ?_⟩
    apply hNot (triPrimeAddVal M (triPrimeSuccVal M a) y)
    rw [← triPrimeSuccVal_def]
    exact h7 a y hy
  base M _ _ h := by
    rw [realize_clauseSetSTri] at h
    rcases h with ⟨_, _, h6, _, hNot⟩
    rw [← triPrimeZeroVal_def] at hNot
    exact hNot (triPrimeZeroVal M) h6

/-- **Lemma 4.2**:
`S_▷(η)` is refutable by a clause set cycle. -/
theorem sTri_refutable_by_clause_set_cycle :
    RefutedByClauseSetCycle triPrimeNatLang clauseSetSTri :=
  isClauseSetCycle_clauseSetSTri.refutedByClauseSetCycle

/-- **Lemma 4.3**:
`IOpen(L'_▷) ⊢ ¬S_▷(η)` if and only if `T'_▷ + IOpen(L'_▷) ⊢ ∀ x ∃ y (x ▷ y)`. -/
theorem clauseSetSTri_reduction :
    MSTheory.MSProves (theoryIOpen triPrimeNatLang) ((∼clauseSetSTri.toOpenNatFormula).all ()) ↔
      MSTheory.MSProves (theoryTTriPrime ∪ theoryIOpen triPrimeNatLang) triPrimeTotalSentence := by
  have _ : Nonempty Unit := ⟨()⟩
  rw [msProves_iff_modelsNonempty, msProves_iff_modelsNonempty,
    modelsNonempty_iff, modelsNonempty_iff]
  constructor
  · intro h M _ _ hM v xs
    have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ Empty.elim e
    rw [BVar.eq_elimNil xs, hv, ← MSSentence.realize_iff, realize_triPrimeTotalSentence]
    intro a
    have hIOpen : M ⊨ theoryIOpen triPrimeNatLang := fun σ hσ ↦ hM σ (Or.inr hσ)
    have hTTriP : M ⊨ theoryTTriPrime := fun σ hσ ↦ hM σ (Or.inl hσ)
    have hNotS := h M hIOpen (fun _ ↦ Empty.elim) BVar.elimNil
    simp only [MSBoundedFormula.realize_all, MSBoundedFormula.realize_not,
      ClauseSet.realize_toOpenNatFormula, realize_clauseSetSTri] at hNotS
    by_contra hNoY
    push Not at hNoY
    obtain ⟨h4, h5, h6, h7⟩ := models_theoryTTriPrime_iff.mp hTTriP
    exact hNotS a ⟨h4, h5, h6, h7, hNoY⟩
  · intro h M _ _ hIOpen v xs
    have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ Empty.elim e
    rw [BVar.eq_elimNil xs, hv]
    simp only [MSBoundedFormula.realize_all, MSBoundedFormula.realize_not,
      ClauseSet.realize_toOpenNatFormula, realize_clauseSetSTri]
    intro a ⟨h4, h5, h6, h7, hNotY⟩
    have hTTriP : M ⊨ theoryTTriPrime := models_theoryTTriPrime_iff.mpr ⟨h4, h5, h6, h7⟩
    have hTot := realize_triPrimeTotalSentence.mp
      (MSSentence.realize_iff.mpr (h M (fun σ hσ ↦ hσ.elim (hTTriP σ) (hIOpen σ))
        (fun _ ↦ Empty.elim) BVar.elimNil))
    obtain ⟨b, hb⟩ := hTot a
    exact hNotY b hb

private lemma unitList_eq_replicate : ∀ Δ : List Unit, Δ = List.replicate Δ.length ()
  | [] => rfl
  | () :: Δ => congrArg (() :: ·) (unitList_eq_replicate Δ)

private lemma allsNil_cast {S : Type*} {L : MSLanguage S} {α : S → Type*}
    {Δ Δ' : List S} (h : Δ = Δ') (φ : L.MSBoundedFormula α Δ) :
    allsNil (h ▸ φ) = allsNil φ := by
  subst h; rfl

private lemma isQF_cast {S : Type*} {L : MSLanguage S} {α : S → Type*}
    {Δ Δ' : List S} (h : Δ = Δ') (φ : L.MSBoundedFormula α Δ) :
    (h ▸ φ).IsQF ↔ φ.IsQF := by
  subst h; rfl

private lemma lhom_onSentence_allsNil {S : Type*} {L L' : MSLanguage S} (ϕ : L →ᴸ L') :
    ∀ {Δ : List S} (φ : L.MSBoundedFormula (fun _ ↦ Empty) Δ),
      ϕ.onSentence (allsNil φ) = allsNil (ϕ.onBoundedFormula φ)
  | [], φ => by simp only [allsNil_nil, LHom.onSentence]
  | s :: _, φ => by
    simp only [allsNil_cons, LHom.onSentence]
    exact lhom_onSentence_allsNil ϕ (φ.all s)

private lemma lhom_onBoundedFormula_isQF {S : Type*} {L L' : MSLanguage S} (ϕ : L →ᴸ L')
    {α : S → Type*} :
    ∀ {Γ : List S} (φ : L.MSBoundedFormula α Γ),
      φ.IsQF → (ϕ.onBoundedFormula φ).IsQF
  | _, .falsum, _ => by simp [MSBoundedFormula.isQF_iff]
  | _, .equal _ _, _ => (MSBoundedFormula.isAtomic_equal _ _).isQF
  | _, .rel _ _, _ => (MSBoundedFormula.isAtomic_rel _ _).isQF
  | _, .imp φ₁ φ₂, h => by
    simp only [LHom.onBoundedFormula, MSBoundedFormula.isQF_iff,
      MSBoundedFormula.isQFBool_imp, Bool.and_eq_true] at h ⊢
    exact ⟨lhom_onBoundedFormula_isQF ϕ φ₁ h.1, lhom_onBoundedFormula_isQF ϕ φ₂ h.2⟩
  | _, .all _ _, h => absurd h (MSBoundedFormula.not_all_isQF _ _)

private lemma isQF_toSingleSorted {L₀ : FirstOrder.Language.{0, 0}} :
    ∀ {n : ℕ} (φ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ ↦ Empty)
      (List.replicate n ())),
      φ.IsQF → (MSBoundedFormula.toSingleSorted (L₀ := L₀) (n := n) φ).IsQF
  | _, .falsum, _ => by
    rw [MSBoundedFormula.toSingleSorted_falsum]
    exact FirstOrder.Language.BoundedFormula.isQF_bot
  | _, .equal _ _, _ => by
    rw [MSBoundedFormula.toSingleSorted_equal]
    exact (FirstOrder.Language.BoundedFormula.IsAtomic.equal _ _).isQF
  | _, .rel _ _, _ => by
    rw [MSBoundedFormula.toSingleSorted_rel]
    exact (FirstOrder.Language.BoundedFormula.IsAtomic.rel _ _).isQF
  | _, .imp φ₁ φ₂, h => by
    simp only [MSBoundedFormula.isQF_iff, MSBoundedFormula.isQFBool_imp, Bool.and_eq_true] at h
    rw [MSBoundedFormula.toSingleSorted_imp]
    exact (isQF_toSingleSorted φ₁ h.1).imp (isQF_toSingleSorted φ₂ h.2)
  | _, .all _ _, h => absurd h (MSBoundedFormula.not_all_isQF _ _)

private lemma isUniversal_toSingleSorted_allsNil {L₀ : FirstOrder.Language.{0, 0}} :
    ∀ (n : ℕ) (φ : (MSLanguage.ofSingleSorted L₀).MSBoundedFormula (fun _ ↦ Empty)
      (List.replicate n ())),
      (MSBoundedFormula.toSingleSorted (L₀ := L₀) (n := n) φ).IsUniversal →
      (MSBoundedFormula.toSingleSorted (L₀ := L₀) (n := 0) (allsNil φ)).IsUniversal
  | 0, φ, h => by
    rw [allsNil_nil]
    exact h
  | m + 1, φ, h => by
    rw [allsNil_cons]
    apply isUniversal_toSingleSorted_allsNil m (φ.all ())
    rw [MSBoundedFormula.toSingleSorted_all]
    exact h.all

private abbrev LTriSingle : FirstOrder.Language.{0, 0} := ⟨TriFunc, TriRel⟩

private noncomputable def lequivTri : LEquiv (MSLanguage.ofSingleSorted LTriSingle) LTri where
  toLHom := { onFunction := fun f ↦ f, onRelation := fun r ↦ r }
  invLHom := { onFunction := fun f ↦ f, onRelation := fun r ↦ r }
  left_inv := rfl
  right_inv := rfl

@[instance_reducible]
private noncomputable def stdTriSingleStruct : LTriSingle.Structure ℕ where
  funMap {_} f args := match f with
    | .zero => 0
    | .succ => args 0 + 1
    | .pred => args 0 - 1
    | .add => args 0 + args 1
  RelMap {_} R args := match R with
    | .tri => args 1 = triNum (args 0)

section StdTriSingleBound

private noncomputable local instance instStdTriSingleStruct : LTriSingle.Structure ℕ :=
  stdTriSingleStruct

private lemma stdTriSingleStruct_term_linear_bound :
    ∀ (t : LTriSingle.Term (Empty ⊕ Fin 1)),
      ∃ C D : ℕ, ∀ m : ℕ, t.realize (Sum.elim Empty.elim ![m]) ≤ C * m + D := by
  intro t
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · fin_cases i
      exact ⟨1, 0, fun m ↦ by simp⟩
  | func f ts ih =>
    cases f with
    | zero => exact ⟨0, 0, fun m ↦ by change (0 : ℕ) ≤ 0 * m + 0; omega⟩
    | succ =>
      obtain ⟨C, D, h⟩ := ih 0
      refine ⟨C, D + 1, fun m ↦ ?_⟩
      have hm := h m
      change (ts 0).realize (Sum.elim Empty.elim ![m]) + 1 ≤ C * m + (D + 1)
      omega
    | pred =>
      obtain ⟨C, D, h⟩ := ih 0
      refine ⟨C, D, fun m ↦ ?_⟩
      have hm := h m
      change (ts 0).realize (Sum.elim Empty.elim ![m]) - 1 ≤ C * m + D
      omega
    | add =>
      obtain ⟨C₁, D₁, h₁⟩ := ih 0
      obtain ⟨C₂, D₂, h₂⟩ := ih 1
      refine ⟨C₁ + C₂, D₁ + D₂, fun m ↦ ?_⟩
      have hm₁ := h₁ m
      have hm₂ := h₂ m
      change (ts 0).realize (Sum.elim Empty.elim ![m]) +
          (ts 1).realize (Sum.elim Empty.elim ![m]) ≤ (C₁ + C₂) * m + (D₁ + D₂)
      nlinarith

private lemma stdTriSingleStruct_termList_linear_bound
    (ts : List (LTriSingle.Term (Empty ⊕ Fin 1))) :
    ∃ C D : ℕ, ∀ t ∈ ts, ∀ m : ℕ,
      t.realize (Sum.elim Empty.elim ![m]) ≤ C * m + D := by
  induction ts with
  | nil => exact ⟨0, 0, fun _ h ↦ nomatch h⟩
  | cons t ts ih =>
    obtain ⟨C₁, D₁, h₁⟩ := stdTriSingleStruct_term_linear_bound t
    obtain ⟨C₂, D₂, h₂⟩ := ih
    refine ⟨max C₁ C₂, max D₁ D₂, fun u hu m ↦ ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact le_trans (h₁ m) (Nat.add_le_add (Nat.mul_le_mul_right m (le_max_left _ _))
        (le_max_left _ _))
    · exact le_trans (h₂ u hu' m) (Nat.add_le_add (Nat.mul_le_mul_right m (le_max_right _ _))
        (le_max_right _ _))

end StdTriSingleBound

private lemma stdTriSingleStruct_isTTriIModel :
    @IsTTriIModel (fun _ : Unit ↦ ℕ)
      (lequivTri.invLHom.reduct (fun _ : Unit ↦ ℕ)
        (S' := @MSStructure.ofSingleSorted LTriSingle ℕ stdTriSingleStruct)) := by
  let _ : (MSLanguage.ofSingleSorted LTriSingle).MSStructure (fun _ : Unit ↦ ℕ) :=
    @MSStructure.ofSingleSorted LTriSingle ℕ stdTriSingleStruct
  let _ : LTri.MSStructure (fun _ : Unit ↦ ℕ) :=
    lequivTri.invLHom.reduct (fun _ : Unit ↦ ℕ)
  have hz : triZeroVal (fun _ ↦ ℕ) = 0 := by
    rw [triZeroVal_def, NatSortLanguage.zeroVal_def]; rfl
  have hs : ∀ a : ℕ, triSuccVal (fun _ ↦ ℕ) a = a + 1 := fun a ↦ by
    rw [triSuccVal_def, NatSortLanguage.succVal_def]; rfl
  have hp : ∀ a : ℕ, triPredVal (fun _ ↦ ℕ) a = a - 1 := fun a ↦ by
    rw [triPredVal_def]; rfl
  have ha : ∀ a b : ℕ, triAddVal (fun _ ↦ ℕ) a b = a + b := fun a b ↦ by
    rw [triAddVal_def]; rfl
  have hr : ∀ a b : ℕ, triRelVal (fun _ ↦ ℕ) a b ↔ b = triNum a := fun a b ↦ by
    rw [triRelVal_def]; exact Iff.rfl
  refine
    { a1 := fun a ↦ by simp only [hs, hz]; omega
      a2 := by simp only [hp, hz]
      a3 := fun a ↦ by simp only [hp, hs]; omega
      a4 := fun a ↦ by simp only [ha, hz]; omega
      a5 := fun a b ↦ by simp only [ha, hs]; omega
      a6 := by simp only [hr, hz]; rfl
      a7 := fun a b h ↦ by simp only [hr, hs, ha, triNum_succ] at h ⊢; omega
      a8 := fun a b h ↦ by simp only [hr, hs, ha, triNum_succ] at h ⊢; omega
      a9 := fun a b c hb hc ↦ by simp only [hr] at hb hc; omega
      b1 := fun a h ↦ by simp only [hz, hs, hp] at h ⊢; omega
      b2 := fun a b ↦ by simp only [ha]; omega
      b3 := fun a b c ↦ by simp only [ha]; omega
      b4 := fun a b c h ↦ by simp only [ha] at h; omega }

/-- **Proposition 4.4**:
`T_▷ + IOpen(L_▷) ⊬ ∀ x ∃ y (x ▷ y)`. -/
theorem triangular_numbers_not_total_with_open_induction :
    ¬ MSTheory.MSProves (theoryTTri ∪ theoryIOpen triNatLang) triTotalSentence := by
  intro hProves
  have hTTriIProves : MSTheory.MSProves theoryTTriI triTotalSentence :=
    (modified_shoenfield_theorem triTotalSentence).mp hProves
  have _ : Nonempty Unit := ⟨()⟩
  have hMod : MSTheory.ModelsNonempty theoryTTriI triTotalSentence :=
    (msProves_iff_modelsNonempty theoryTTriI triTotalSentence).mp hTTriIProves
  let T₀ : LTriSingle.Theory :=
    MSTheory.equivSingleSorted (L₀ := LTriSingle) (lequivTri.invLHom.onTheory theoryTTriI)
  have _ : T₀.IsUniversal := ⟨by
    rintro _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    obtain ⟨Δ, ψ, hqf, rfl⟩ := theoryTTriI_mem_allsNil_qf hσ
    let ψ' := lequivTri.invLHom.onBoundedFormula ψ
    have hψ'qf : ψ'.IsQF := lhom_onBoundedFormula_isQF lequivTri.invLHom ψ hqf
    have hΔ := unitList_eq_replicate Δ
    have hqf₀ := isQF_toSingleSorted (L₀ := LTriSingle) (hΔ ▸ ψ') ((isQF_cast hΔ ψ').mpr hψ'qf)
    change (MSBoundedFormula.toSingleSorted (L₀ := LTriSingle) (n := 0)
      (lequivTri.invLHom.onSentence (allsNil ψ))).IsUniversal
    rw [lhom_onSentence_allsNil, ← allsNil_cast hΔ ψ']
    exact isUniversal_toSingleSorted_allsNil Δ.length (hΔ ▸ ψ') hqf₀.isUniversal⟩
  let φ₀ : LTriSingle.BoundedFormula Empty 2 := Language.BoundedFormula.rel TriRel.tri ![&0, &1]
  have hφ₀QF : φ₀.IsQF := (Language.BoundedFormula.IsAtomic.rel _ _).isQF
  have hProves₀ : T₀.HilbertProves (∀' (∃' φ₀)) := by
    rw [Language.Theory.hilbertProves_iff_models]
    intro N v₀ xs₀
    have hNMod : (N : Type) ⊨ T₀ := Language.Theory.ModelType.is_model N
    have hNMod' : (fun _ : Unit ↦ (N : Type)) ⊨ lequivTri.invLHom.onTheory theoryTTriI :=
      (MSTheory.models_equivSingleSorted (L₀ := LTriSingle) (M := (N : Type)) _).mp hNMod
    let _ : LTri.MSStructure (fun _ : Unit ↦ (N : Type)) :=
      lequivTri.invLHom.reduct (fun _ ↦ (N : Type))
    have _ := lequivTri.invLHom.isExpansionOn_reduct (fun _ : Unit ↦ (N : Type))
    have hNMS : (fun _ : Unit ↦ (N : Type)) ⊨ theoryTTriI :=
      (LHom.models_onTheory lequivTri.invLHom theoryTTriI).mp hNMod'
    have hTot := realize_triTotalSentence.mp
      (MSSentence.realize_iff.mpr ((modelsNonempty_iff theoryTTriI triTotalSentence).mp hMod
        (fun _ : Unit ↦ (N : Type)) hNMS (fun _ ↦ Empty.elim) BVar.elimNil))
    simp only [Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_ex, φ₀]
    intro a
    obtain ⟨b, hb⟩ := hTot a
    refine ⟨b, ?_⟩
    rw [triRelVal_def] at hb
    change Language.Structure.RelMap (L := LTriSingle) TriRel.tri
      (fun i : Fin 2 ↦ (Language.Term.realize (L := LTriSingle) _ (![&0, &1] i)))
    have hvec : (fun i : Fin 2 ↦ Language.Term.realize (L := LTriSingle)
        (Sum.elim v₀ (Fin.snoc (Fin.snoc xs₀ a) b)) (![&0, &1] i)) =
        (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b) := by
      funext i; fin_cases i <;> simp [Fin.snoc]
    rw [hvec]
    exact hb
  obtain ⟨ts, hHerbrand⟩ :=
    exists_fin_terms_of_universal_proves_all_ex (L := LTriSingle) TriFunc.zero hφ₀QF hProves₀
  let _ : LTriSingle.Structure ℕ := stdTriSingleStruct
  let _ : (MSLanguage.ofSingleSorted LTriSingle).MSStructure (fun _ : Unit ↦ ℕ) :=
    @MSStructure.ofSingleSorted LTriSingle ℕ stdTriSingleStruct
  let _ : LTri.MSStructure (fun _ : Unit ↦ ℕ) :=
    lequivTri.invLHom.reduct (fun _ : Unit ↦ ℕ)
  have _ := lequivTri.invLHom.isExpansionOn_reduct (fun _ : Unit ↦ ℕ)
  have hNatTTriI : (fun _ : Unit ↦ ℕ) ⊨ theoryTTriI :=
    isTTriIModel_iff_models_theoryTTriI.mp stdTriSingleStruct_isTTriIModel
  have hNatOn : (fun _ : Unit ↦ ℕ) ⊨ lequivTri.invLHom.onTheory theoryTTriI :=
    (LHom.models_onTheory lequivTri.invLHom theoryTTriI).mpr hNatTTriI
  have _ : (ℕ : Type) ⊨ T₀ :=
    (MSTheory.models_equivSingleSorted (L₀ := LTriSingle) (M := ℕ) _).mpr hNatOn
  have hHerbNat : ∀ m : ℕ, ∃ t ∈ ts, t.realize (Sum.elim Empty.elim ![m]) = triNum m := by
    intro m
    have hm := Language.Theory.HilbertProves.sound hHerbrand ℕ Fin.elim0
    rw [Language.BoundedFormula.realize_all] at hm
    have hm' := hm m
    have hsnoc : Fin.snoc (Fin.elim0 : Fin 0 → ℕ) m = ![m] := by
      funext i; fin_cases i; rfl
    rw [hsnoc, realize_herbrandDisj] at hm'
    obtain ⟨t, ht, hφ⟩ := hm'
    refine ⟨t, ht, ?_⟩
    simp only [φ₀] at hφ
    have hvec : (fun i : Fin 2 ↦ ((![&0, &1] i : LTriSingle.Term _)).realize
        (Sum.elim Empty.elim ![m, t.realize (Sum.elim Empty.elim ![m])])) =
        ![m, t.realize (Sum.elim Empty.elim ![m])] := by
      funext i; fin_cases i <;> simp
    change Language.Structure.RelMap (L := LTriSingle) TriRel.tri _ at hφ
    rw [hvec] at hφ
    exact hφ
  obtain ⟨C, D, hBound⟩ := stdTriSingleStruct_termList_linear_bound ts
  let m := 2 * C + 2 * D + 1
  have hm : m = 2 * C + 2 * D + 1 := rfl
  obtain ⟨t, htMem, htm⟩ := hHerbNat m
  have hle : triNum m ≤ C * m + D := htm ▸ hBound t htMem m
  have h2t := two_mul_triNum m
  nlinarith [hm]

/-- **Corollary 4.5**: `S_▷(η)` is refutable by a clause set cycle and
`IOpen(L'_▷) ⊬ ∀ x, ¬S_▷(η)`. -/
theorem sTri_refutable_and_not_in_iOpen :
    RefutedByClauseSetCycle triPrimeNatLang clauseSetSTri ∧
      ¬ MSTheory.MSProves (theoryIOpen triPrimeNatLang)
        ((∼clauseSetSTri.toOpenNatFormula).all ()) := by
  refine ⟨sTri_refutable_by_clause_set_cycle, fun hIOpenS ↦ ?_⟩
  have hPrimeTot :
      MSTheory.MSProves (theoryTTriPrime ∪ theoryIOpen triPrimeNatLang) triPrimeTotalSentence :=
    clauseSetSTri_reduction.mp hIOpenS
  apply triangular_numbers_not_total_with_open_induction
  have _ : Nonempty Unit := ⟨()⟩
  rw [msProves_iff_modelsNonempty, modelsNonempty_iff] at hPrimeTot ⊢
  intro M _ _ hM v xs
  have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ Empty.elim e
  rw [BVar.eq_elimNil xs, hv, ← MSSentence.realize_iff, realize_triTotalSentence]
  let _ : LTriPrime.MSStructure M := triPrimeToTri.reduct M
  have _ := triPrimeToTri.isExpansionOn_reduct M
  obtain ⟨h0Eq, hsEq, hAddEq, hRelEq⟩ := triPrimeToTri_reduct_vals M
  have hTTri : M ⊨ theoryTTri := fun σ hσ ↦ hM σ (Or.inl hσ)
  have hIOpen : M ⊨ theoryIOpen triNatLang := fun σ hσ ↦ hM σ (Or.inr hσ)
  have hTTriP : M ⊨ theoryTTriPrime := by
    rw [models_theoryTTriPrime_iff]
    have ha4 := realize_axiomA4.mp (hTTri axiomA4 ((mem_theoryTTri_iff _).mpr (by simp)))
    have ha5 := realize_axiomA5.mp (hTTri axiomA5 ((mem_theoryTTri_iff _).mpr (by simp)))
    have ha6 := realize_axiomA6.mp (hTTri axiomA6 ((mem_theoryTTri_iff _).mpr (by simp)))
    have ha7 := realize_axiomA7.mp (hTTri axiomA7 ((mem_theoryTTri_iff _).mpr (by simp)))
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x; rw [hAddEq, h0Eq]; exact ha4 x
    · intro x y; simp only [hAddEq, hsEq]; exact ha5 x y
    · rw [hRelEq, h0Eq]; exact ha6
    · intro x y hxy
      rw [hRelEq] at hxy ⊢
      rw [hsEq, hAddEq]
      exact ha7 x y hxy
  have hIOpenP : M ⊨ theoryIOpen triPrimeNatLang := by
    intro σ hσ
    obtain ⟨Δ, ψ, hqf, rfl⟩ := (mem_theoryIOpen_iff triPrimeNatLang σ).mp hσ
    have hψ' : (triPrimeToTri.onBoundedFormula ψ).IsQF :=
      lhom_onBoundedFormula_isQF triPrimeToTri ψ hqf
    have hInd := (realize_indAxiom triNatLang Δ (triPrimeToTri.onBoundedFormula ψ)).mp
      (hIOpen _ ((mem_theoryIOpen_iff triNatLang _).mpr ⟨Δ, _, hψ', rfl⟩))
    rw [realize_indAxiom]
    intro zs h0 hstep a
    simp only [LHom.realize_onBoundedFormula] at hInd
    have h0' : ψ.Realize (fun _ ↦ Empty.elim) (BVar.cons triNatLang.zeroVal zs) := by
      have hz : (triPrimeNatLang.zeroVal (M := M)) = triNatLang.zeroVal := by
        rw [← triPrimeZeroVal_def, ← triZeroVal_def, h0Eq]
      rwa [← hz]
    have hstep' : ∀ x : M (),
        ψ.Realize (fun _ ↦ Empty.elim) (BVar.cons x zs) →
        ψ.Realize (fun _ ↦ Empty.elim) (BVar.cons (triNatLang.succVal x) zs) := by
      intro x hx
      have hsx : triPrimeNatLang.succVal x = triNatLang.succVal x := by
        rw [← triPrimeSuccVal_def, ← triSuccVal_def, hsEq]
      rw [← hsx]
      exact hstep x hx
    exact hInd zs h0' hstep' a
  have hTotP := realize_triPrimeTotalSentence.mp
    (MSSentence.realize_iff.mpr
      (hPrimeTot M (fun σ hσ ↦ hσ.elim (hTTriP σ) (hIOpenP σ))
        (fun _ ↦ Empty.elim) BVar.elimNil))
  intro a
  obtain ⟨b, hb⟩ := hTotP a
  exact ⟨b, (hRelEq a b).mp hb⟩

/-- **Theorem 4.6**:
there exists a language `L` and an `L`-clause set `S(η)` refutable by clause set cycles such that
`IOpen(L) ⊬ ∀ x, ¬S(x)`. -/
theorem clause_set_cycles_not_contained_in_open_induction :
    ∃ (S : Type) (_ : Finite S) (L : MSLanguage.{0, 0, 0} S) (N : NatSortLanguage S L)
      (R : ClauseSet N),
      RefutedByClauseSetCycle N R ∧
        ¬ MSTheory.MSProves (theoryIOpen N) ((∼R.toOpenNatFormula).all N.nat) :=
  ⟨Unit, inferInstance, LTriPrime, triPrimeNatLang, clauseSetSTri, sTri_refutable_and_not_in_iOpen⟩

/-- **Conjecture 4.7**:
there exists a finite-sort language `L` and an `L`-clause set `S(η)` such that
`IOpen(L) ⊢ ∀ x, ¬S(x)` while `S(η)` is not refutable by a clause set cycle. -/
def clauseSetCyclesIncomparableWithOpenInduction : Prop :=
  ∃ (S : Type) (_ : Finite S) (L : MSLanguage.{0, 0, 0} S) (N : NatSortLanguage S L)
    (R : ClauseSet N),
    MSTheory.MSProves (theoryIOpen N) ((∼R.toOpenNatFormula).all N.nat) ∧
      ¬ RefutedByClauseSetCycle N R

/-- Definitional unfolding of `clauseSetCyclesIncomparableWithOpenInduction`. -/
lemma clauseSetCyclesIncomparableWithOpenInduction_def :
    clauseSetCyclesIncomparableWithOpenInduction =
      ∃ (S : Type) (_ : Finite S) (L : MSLanguage.{0, 0, 0} S) (N : NatSortLanguage S L)
        (R : ClauseSet N),
        MSTheory.MSProves (theoryIOpen N) ((∼R.toOpenNatFormula).all N.nat) ∧
          ¬ RefutedByClauseSetCycle N R := by
  rw [clauseSetCyclesIncomparableWithOpenInduction]

end Papers.arxiv_1910_03917
