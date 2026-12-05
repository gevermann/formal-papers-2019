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

public import Papers.arxiv_1910_03917.ClauseSetCycles

/-!
# Triangular Numbers, $T_\triangleright$, $T_\triangleright^I$, and Elimination of Predecessor

This module formalizes the syntactic and algebraic foundations of Section 3 of
*Clause Set Cycles and Induction* (`DOI: 10.23638/LMCS-16(4:11)2020`, `arXiv:1910.03917`):
- the language $L_\triangleright = \{\mathsf{0}/0, \mathsf{s}/1, \mathsf{p}/1, +/2,
  \triangleright/2\}$, the triangular number function $\triangle_n$, and the standard model
  $\mathbb{N}^\triangleright$;
- the universal theory $T_\triangleright$ (`A1`–`A9`, `Definition 3.1`), derivation of `B1`–`B4`
  in $T_\triangleright + I\mathrm{Open}(L_\triangleright)$ (`Lemma 3.2`), non-redundancy of `A9`,
  and the extended universal theory $T_\triangleright^I$ (`Definition 3.3`);
- the predecessor elimination equivalence (`Equation (3.1)`), normal form of simple terms
  (`Definition 3.4`, `Lemma 3.5`), and elimination of $\mathsf{p}$ from arbitrary
  $L_\triangleright$-formulas (`Proposition 3.6`).

## Main declarations

- `Papers.arxiv_1910_03917.LTri`, `triNatLang`, `triNum`, `stdTriModel`: language
  $L_\triangleright$, triangular numbers, and standard model $\mathbb{N}^\triangleright$.
- `Papers.arxiv_1910_03917.theoryTTri`, `tTri_iOpen_proves_B1_to_B4`, `theoryTTriI`: theories
  $T_\triangleright$ and $T_\triangleright^I$ and proof of `B1`–`B4`.
- `Papers.arxiv_1910_03917.IsSimpleTerm`, `IsSimpleFormula`, `simpleTerm_normal_form`,
  `exists_simpleFormula_equiv`: simple terms/formulas, additive normal form, and $\mathsf{p}$-free
  equivalence in $T_\triangleright^I$.

## Source correspondence

- Paper: `paper.tex` (`DOI: 10.23638/LMCS-16(4:11)2020`, `arXiv:1910.03917`, updated `2020-11-27`)
- Section 3 (`\label{sec:org54c1dd2}`, lines 316–462): Definition 3.1 (`A1`–`A9`), Lemma 3.2
  (`\label{lemma:B1-to-B4-provable-with-open-induction}`, `B1`–`B4`), Definition 3.3
  (`T_\triangleright^I`), Equation (3.1), Definition 3.4, Lemma 3.5, and Proposition 3.6.
-/

public section

open FirstOrder FirstOrder.MSLanguage

namespace Papers.arxiv_1910_03917

universe u z₁

/-! ### 1. Language $L_\triangleright$, Triangular Numbers, and Standard Model
$\mathbb{N}^\triangleright$ -/

/-- Function symbols `0/0`, `s/1`, `p/1`, `+/2` of `L_▷`. -/
inductive TriFunc : ℕ → Type
  | zero : TriFunc 0
  | succ : TriFunc 1
  | pred : TriFunc 1
  | add : TriFunc 2
  deriving DecidableEq

/-- Binary predicate symbol `▷/2` of `L_▷`. -/
inductive TriRel : ℕ → Type
  | tri : TriRel 2
  deriving DecidableEq

/-- One-sorted first-order language `L_▷` of triangular numbers. -/
abbrev LTri : MSLanguage.{0, 0, 0} Unit where
  Functions n _ _ := TriFunc n
  Relations n _ := TriRel n

/-- Distinguished natural-number sort structure on `L_▷`. -/
abbrev triNatLang : NatSortLanguage Unit LTri where
  nat := ()
  zero := TriFunc.zero
  succ := TriFunc.succ

/-- Term `0` in `L_▷`. -/
def triZero {α : Unit → Type z₁} : LTri.MSTerm α () :=
  triNatLang.zeroTerm

/-- Term `s(t)` in `L_▷`. -/
def triSucc {α : Unit → Type z₁} (t : LTri.MSTerm α ()) : LTri.MSTerm α () :=
  triNatLang.succTerm t

/-- Term `p(t)` in `L_▷`. -/
def triPred {α : Unit → Type z₁} (t : LTri.MSTerm α ()) : LTri.MSTerm α () :=
  .func (L := LTri) (σ := fun _ ↦ ()) (s := ()) TriFunc.pred
    (fun i : Fin 1 ↦ match i with | ⟨0, _⟩ => t)

/-- Term `t₁ + t₂` in `L_▷`. -/
def triAdd {α : Unit → Type z₁} (t₁ t₂ : LTri.MSTerm α ()) : LTri.MSTerm α () :=
  .func (L := LTri) (σ := fun _ ↦ ()) (s := ()) TriFunc.add
    (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => t₁ | ⟨1, _⟩ => t₂)

/-- Atomic formula `t₁ ▷ t₂` in `L_▷`. -/
def triRel {α : Unit → Type z₁} {Γ : List Unit}
    (t₁ t₂ : LTri.MSTerm (fun t ↦ α t ⊕ BVar Γ t) ()) : LTri.MSBoundedFormula α Γ :=
  .rel (L := LTri) (σ := fun _ ↦ ()) TriRel.tri
    (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => t₁ | ⟨1, _⟩ => t₂)

/-- Interpretation of `0` in an `L_▷`-structure `M`. -/
def triZeroVal (M : Unit → Type u) [LTri.MSStructure M] : M () :=
  triNatLang.zeroVal

/-- Interpretation of `s` in an `L_▷`-structure `M`. -/
def triSuccVal (M : Unit → Type u) [LTri.MSStructure M] (a : M ()) : M () :=
  triNatLang.succVal a

/-- Interpretation of `p` in an `L_▷`-structure `M`. -/
def triPredVal (M : Unit → Type u) [LTri.MSStructure M] (a : M ()) : M () :=
  MSStructure.funMap (L := LTri) (σ := fun _ ↦ ()) (s := ()) TriFunc.pred
    (fun i : Fin 1 ↦ match i with | ⟨0, _⟩ => a)

/-- Interpretation of `+` in an `L_▷`-structure `M`. -/
def triAddVal (M : Unit → Type u) [LTri.MSStructure M] (a b : M ()) : M () :=
  MSStructure.funMap (L := LTri) (σ := fun _ ↦ ()) (s := ()) TriFunc.add
    (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b)

/-- Interpretation of `▷` in an `L_▷`-structure `M`. -/
def triRelVal (M : Unit → Type u) [LTri.MSStructure M] (a b : M ()) : Prop :=
  (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b) ∈
    MSStructure.relMap (L := LTri) (σ := fun _ ↦ ()) TriRel.tri

lemma triZeroVal_def (M : Unit → Type u) [LTri.MSStructure M] :
    triZeroVal M = triNatLang.zeroVal := by rw [triZeroVal]

lemma triSuccVal_def (M : Unit → Type u) [LTri.MSStructure M] (a : M ()) :
    triSuccVal M a = triNatLang.succVal a := by rw [triSuccVal]

lemma triPredVal_def (M : Unit → Type u) [LTri.MSStructure M] (a : M ()) :
    triPredVal M a = MSStructure.funMap (L := LTri) (σ := fun _ ↦ ()) (s := ()) TriFunc.pred
      (fun i : Fin 1 ↦ match i with | ⟨0, _⟩ => a) := by rw [triPredVal]; rfl

lemma triAddVal_def (M : Unit → Type u) [LTri.MSStructure M] (a b : M ()) :
    triAddVal M a b = MSStructure.funMap (L := LTri) (σ := fun _ ↦ ()) (s := ()) TriFunc.add
      (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b) := by rw [triAddVal]; rfl

lemma triRelVal_def (M : Unit → Type u) [LTri.MSStructure M] (a b : M ()) :
    triRelVal M a b ↔
      (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => a | ⟨1, _⟩ => b) ∈
        MSStructure.relMap (L := LTri) (σ := fun _ ↦ ()) TriRel.tri := by
  rw [triRelVal]; exact Iff.rfl

@[simp] lemma realize_triZero {α : Unit → Type z₁} {M : Unit → Type u} [LTri.MSStructure M]
    (v : ∀ s, α s → M s) : (triZero (α := α)).realize v = triZeroVal M := by
  rw [triZero, triZeroVal]; exact triNatLang.realize_zeroTerm v

@[simp] lemma realize_triSucc {α : Unit → Type z₁} {M : Unit → Type u} [LTri.MSStructure M]
    (v : ∀ s, α s → M s) (t : LTri.MSTerm α ()) :
    (triSucc t).realize v = triSuccVal M (t.realize v) := by
  rw [triSucc, triSuccVal]; exact triNatLang.realize_succTerm v t

@[simp] lemma realize_triPred {α : Unit → Type z₁} {M : Unit → Type u} [LTri.MSStructure M]
    (v : ∀ s, α s → M s) (t : LTri.MSTerm α ()) :
    (triPred t).realize v = triPredVal M (t.realize v) := by
  simp only [triPred, triPredVal, MSTerm.realize_func]
  congr 1; funext i; fin_cases i; rfl

@[simp] lemma realize_triAdd {α : Unit → Type z₁} {M : Unit → Type u} [LTri.MSStructure M]
    (v : ∀ s, α s → M s) (t₁ t₂ : LTri.MSTerm α ()) :
    (triAdd t₁ t₂).realize v = triAddVal M (t₁.realize v) (t₂.realize v) := by
  simp only [triAdd, triAddVal, MSTerm.realize_func]
  congr 1; funext i; fin_cases i <;> rfl

@[simp] lemma realize_triRel {α : Unit → Type z₁} {Γ : List Unit}
    {M : Unit → Type u} [LTri.MSStructure M]
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s)
    (t₁ t₂ : LTri.MSTerm (fun t ↦ α t ⊕ BVar Γ t) ()) :
    (triRel (Γ := Γ) t₁ t₂).Realize v xs ↔
      triRelVal M (t₁.realize (fun r ↦ Sum.elim (v r) (@xs r)))
        (t₂.realize (fun r ↦ Sum.elim (v r) (@xs r))) := by
  simp only [triRel, triRelVal, MSBoundedFormula.realize_rel]
  refine iff_of_eq (congrArg (· ∈ MSStructure.relMap (L := LTri) TriRel.tri) ?_)
  funext i; fin_cases i <;> rfl

/-- The `n`-th triangular number `△_n = ∑_{i = 0}^n i = n(n + 1)/2`. -/
@[expose] def triNum : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) + triNum n

@[simp] lemma triNum_zero : triNum 0 = 0 := rfl

@[simp] lemma triNum_succ (n : ℕ) : triNum (n + 1) = (n + 1) + triNum n := rfl

lemma two_mul_triNum (n : ℕ) : 2 * triNum n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [triNum_succ, Nat.mul_add, ih]; ring

/-- Standard model `ℕ^▷` of `L_▷` on `ℕ`. -/
@[instance_reducible] def stdTriModel : LTri.MSStructure (fun _ : Unit ↦ ℕ) where
  funMap {_ _ s} f args := match s, f with
    | (), TriFunc.zero => 0
    | (), TriFunc.succ => args 0 + 1
    | (), TriFunc.pred => args 0 - 1
    | (), TriFunc.add => args 0 + args 1
  relMap {_ _} R := match R with
    | TriRel.tri => {args | args 1 = triNum (args 0)}

private lemma stdTriModel_zeroVal_raw :
    @triZeroVal (fun _ : Unit ↦ ℕ) stdTriModel = 0 := by
  rw [triZeroVal, @NatSortLanguage.zeroVal_def _ _ triNatLang (fun _ ↦ ℕ) stdTriModel]; rfl

private lemma stdTriModel_succVal_raw (n : ℕ) :
    @triSuccVal (fun _ : Unit ↦ ℕ) stdTriModel n = n + 1 := by
  rw [triSuccVal, @NatSortLanguage.succVal_def _ _ triNatLang (fun _ ↦ ℕ) stdTriModel]; rfl

private lemma stdTriModel_predVal_raw (n : ℕ) :
    @triPredVal (fun _ : Unit ↦ ℕ) stdTriModel n = n - 1 := by rw [triPredVal]; rfl

private lemma stdTriModel_addVal_raw (m n : ℕ) :
    @triAddVal (fun _ : Unit ↦ ℕ) stdTriModel m n = m + n := by rw [triAddVal]; rfl

private lemma stdTriModel_triRelVal_raw (m n : ℕ) :
    @triRelVal (fun _ : Unit ↦ ℕ) stdTriModel m n ↔ n = triNum m := by rw [triRelVal]; rfl

/-! ### 2. Axioms `A1`–`A9`, Theory $T_\triangleright$, and `B1`–`B4` (`Definition 3.1`–`3.3`) -/

private abbrev TriOpenFormula (Γ : List Unit) := LTri.MSBoundedFormula (fun _ ↦ Empty) Γ

private def x0 {Γ : List Unit} : LTri.MSTerm (fun r ↦ Empty ⊕ BVar (() :: Γ) r) () :=
  .var (.inr .zero)

private def x1 {Γ : List Unit} : LTri.MSTerm (fun r ↦ Empty ⊕ BVar (() :: () :: Γ) r) () :=
  .var (.inr (.succ .zero))

private def x2 {Γ : List Unit} :
    LTri.MSTerm (fun r ↦ Empty ⊕ BVar (() :: () :: () :: Γ) r) () :=
  .var (.inr (.succ (.succ .zero)))

/-- Axiom `(A1)`: `∀ x, s(x) ≠ 0`. -/
def axiomA1 : LTri.MSSentence :=
  allsNil (∼(.equal (triSucc (x0 (Γ := []))) (triZero)))

/-- Axiom `(A2)`: `p(0) = 0`. -/
def axiomA2 : LTri.MSSentence :=
  allsNil (Δ := ([] : List Unit)) (.equal (triPred triZero) triZero)

/-- Axiom `(A3)`: `∀ x, p(s(x)) = x`. -/
def axiomA3 : LTri.MSSentence :=
  allsNil (.equal (triPred (triSucc (x0 (Γ := [])))) x0)

/-- Axiom `(A4)`: `∀ x, x + 0 = x`. -/
def axiomA4 : LTri.MSSentence :=
  allsNil (.equal (triAdd (x0 (Γ := [])) triZero) x0)

/-- Axiom `(A5)`: `∀ x y, x + s(y) = s(x + y)`. -/
def axiomA5 : LTri.MSSentence :=
  allsNil (.equal (triAdd (x1 (Γ := [])) (triSucc x0)) (triSucc (triAdd x1 x0)))

/-- Axiom `(A6)`: `0 ▷ 0`. -/
def axiomA6 : LTri.MSSentence :=
  allsNil (Δ := ([] : List Unit)) (triRel triZero triZero)

/-- Axiom `(A7)`: `∀ x y, x ▷ y → s(x) ▷ s(x) + y`. -/
def axiomA7 : LTri.MSSentence :=
  allsNil (triRel (x1 (Γ := [])) x0 ⟹ triRel (triSucc x1) (triAdd (triSucc x1) x0))

/-- Axiom `(A8)`: `∀ x y, s(x) ▷ s(x) + y → x ▷ y`. -/
def axiomA8 : LTri.MSSentence :=
  allsNil (triRel (triSucc (x1 (Γ := []))) (triAdd (triSucc x1) x0) ⟹ triRel x1 x0)

/-- Axiom `(A9)`: `∀ x y z, x ▷ y ∧ x ▷ z → y = z`. -/
def axiomA9 : LTri.MSSentence :=
  allsNil ((triRel (x2 (Γ := [])) x1 ⊓ triRel x2 x0) ⟹ .equal x1 x0)

/-- Universal theory `T_▷` axiomatized by `A1`–`A9` (Definition 3.1). -/
def theoryTTri : LTri.MSTheory :=
  {axiomA1, axiomA2, axiomA3, axiomA4, axiomA5, axiomA6, axiomA7, axiomA8, axiomA9}

/-- Lemma `(B1)`: `∀ x, x ≠ 0 → x = s(p(x))`. -/
def axiomB1 : LTri.MSSentence :=
  allsNil (∼(.equal (x0 (Γ := [])) triZero) ⟹ .equal x0 (triSucc (triPred x0)))

/-- Lemma `(B2)`: `∀ x y, x + y = y + x`. -/
def axiomB2 : LTri.MSSentence :=
  allsNil (.equal (triAdd (x1 (Γ := [])) x0) (triAdd x0 x1))

/-- Lemma `(B3)`: `∀ x y z, (x + y) + z = x + (y + z)`. -/
def axiomB3 : LTri.MSSentence :=
  allsNil (.equal (triAdd (triAdd (x2 (Γ := [])) x1) x0) (triAdd x2 (triAdd x1 x0)))

/-- Lemma `(B4)`: `∀ x y z, x + y = x + z → y = z`. -/
def axiomB4 : LTri.MSSentence :=
  allsNil (.equal (triAdd (x2 (Γ := [])) x1) (triAdd x2 x0) ⟹ .equal x1 x0)

/-- Extended universal theory `T_▷^I = T_▷ + B1 + B2 + B3 + B4` (Definition 3.3). -/
def theoryTTriI : LTri.MSTheory :=
  theoryTTri ∪ {axiomB1, axiomB2, axiomB3, axiomB4}

/-- Semantic packaging of `T_▷^I` (`A1`–`A9` and `B1`–`B4`) on an `L_▷`-structure `M`. -/
structure IsTTriIModel (M : Unit → Type u) [LTri.MSStructure M] : Prop where
  a1 : ∀ a : M (), triSuccVal M a ≠ triZeroVal M
  a2 : triPredVal M (triZeroVal M) = triZeroVal M
  a3 : ∀ a : M (), triPredVal M (triSuccVal M a) = a
  a4 : ∀ a : M (), triAddVal M a (triZeroVal M) = a
  a5 : ∀ a b : M (), triAddVal M a (triSuccVal M b) = triSuccVal M (triAddVal M a b)
  a6 : triRelVal M (triZeroVal M) (triZeroVal M)
  a7 : ∀ a b : M (), triRelVal M a b → triRelVal M (triSuccVal M a) (triAddVal M (triSuccVal M a) b)
  a8 : ∀ a b : M (), triRelVal M (triSuccVal M a) (triAddVal M (triSuccVal M a) b) → triRelVal M a b
  a9 : ∀ a b c : M (), triRelVal M a b → triRelVal M a c → b = c
  b1 : ∀ a : M (), a ≠ triZeroVal M → a = triSuccVal M (triPredVal M a)
  b2 : ∀ a b : M (), triAddVal M a b = triAddVal M b a
  b3 : ∀ a b c : M (), triAddVal M (triAddVal M a b) c = triAddVal M a (triAddVal M b c)
  b4 : ∀ a b c : M (), triAddVal M a b = triAddVal M a c → b = c

private lemma realize_axiomA1 {M : Unit → Type u} [LTri.MSStructure M] :
    M ⊨ axiomA1 ↔ ∀ a : M (), triSuccVal M a ≠ triZeroVal M := by
  rw [axiomA1, MSSentence.realize_iff]
  change (allsNil _).Realize _ ↔ _
  simp only [realize_allsNil, MSBoundedFormula.realize_not, MSBoundedFormula.realize_equal,
    realize_triSucc, realize_triZero, x0, MSTerm.realize_var, Sum.elim_inr]
  exact ⟨fun h a ↦ h (BVar.cons a BVar.elimNil), fun h xs ↦ h (xs .zero)⟩

private lemma realize_axiomA2 {M : Unit → Type u} [LTri.MSStructure M] :
    M ⊨ axiomA2 ↔ triPredVal M (triZeroVal M) = triZeroVal M := by
  rw [axiomA2, MSSentence.realize_iff]
  change (allsNil _).Realize _ ↔ _
  simp only [realize_allsNil, MSBoundedFormula.realize_equal, realize_triPred, realize_triZero]
  exact ⟨fun h ↦ h BVar.elimNil, fun h _ ↦ h⟩

private lemma realize_axiomA3 {M : Unit → Type u} [LTri.MSStructure M] :
    M ⊨ axiomA3 ↔ ∀ a : M (), triPredVal M (triSuccVal M a) = a := by
  rw [axiomA3, MSSentence.realize_iff]
  change (allsNil _).Realize _ ↔ _
  simp only [realize_allsNil, MSBoundedFormula.realize_equal, realize_triPred, realize_triSucc,
    x0, MSTerm.realize_var, Sum.elim_inr]
  exact ⟨fun h a ↦ h (BVar.cons a BVar.elimNil), fun h xs ↦ h (xs .zero)⟩

lemma realize_axiomA4 {M : Unit → Type u} [LTri.MSStructure M] :
    M ⊨ axiomA4 ↔ ∀ a : M (), triAddVal M a (triZeroVal M) = a := by
  rw [axiomA4, MSSentence.realize_iff]
  change (allsNil _).Realize _ ↔ _
  simp only [realize_allsNil, MSBoundedFormula.realize_equal, realize_triAdd, realize_triZero,
    x0, MSTerm.realize_var, Sum.elim_inr]
  exact ⟨fun h a ↦ h (BVar.cons a BVar.elimNil), fun h xs ↦ h (xs .zero)⟩

lemma realize_axiomA5 {M : Unit → Type u} [LTri.MSStructure M] :
    M ⊨ axiomA5 ↔
      ∀ a b : M (), triAddVal M a (triSuccVal M b) = triSuccVal M (triAddVal M a b) := by
  rw [axiomA5, MSSentence.realize_iff]
  change (allsNil _).Realize _ ↔ _
  simp only [realize_allsNil, MSBoundedFormula.realize_equal, realize_triAdd, realize_triSucc,
    x1, x0, MSTerm.realize_var, Sum.elim_inr]
  exact ⟨fun h a b ↦ h (BVar.cons b (BVar.cons a BVar.elimNil)),
    fun h xs ↦ h (xs (.succ .zero)) (xs .zero)⟩

lemma realize_axiomA6 {M : Unit → Type u} [LTri.MSStructure M] :
    M ⊨ axiomA6 ↔ triRelVal M (triZeroVal M) (triZeroVal M) := by
  rw [axiomA6, MSSentence.realize_iff]
  change (allsNil _).Realize _ ↔ _
  simp only [realize_allsNil, realize_triRel, realize_triZero]
  exact ⟨fun h ↦ h BVar.elimNil, fun h _ ↦ h⟩

lemma realize_axiomA7 {M : Unit → Type u} [LTri.MSStructure M] :
    M ⊨ axiomA7 ↔ ∀ a b : M (),
      triRelVal M a b → triRelVal M (triSuccVal M a) (triAddVal M (triSuccVal M a) b) := by
  rw [axiomA7, MSSentence.realize_iff]
  change (allsNil _).Realize _ ↔ _
  simp only [realize_allsNil, MSBoundedFormula.realize_imp, realize_triRel, realize_triSucc,
    realize_triAdd, x1, x0, MSTerm.realize_var, Sum.elim_inr]
  exact ⟨fun h a b ↦ h (BVar.cons b (BVar.cons a BVar.elimNil)),
    fun h xs ↦ h (xs (.succ .zero)) (xs .zero)⟩

private lemma realize_axiomA8 {M : Unit → Type u} [LTri.MSStructure M] :
    M ⊨ axiomA8 ↔ ∀ a b : M (),
      triRelVal M (triSuccVal M a) (triAddVal M (triSuccVal M a) b) → triRelVal M a b := by
  rw [axiomA8, MSSentence.realize_iff]
  change (allsNil _).Realize _ ↔ _
  simp only [realize_allsNil, MSBoundedFormula.realize_imp, realize_triRel, realize_triSucc,
    realize_triAdd, x1, x0, MSTerm.realize_var, Sum.elim_inr]
  exact ⟨fun h a b ↦ h (BVar.cons b (BVar.cons a BVar.elimNil)),
    fun h xs ↦ h (xs (.succ .zero)) (xs .zero)⟩

private lemma realize_axiomA9 {M : Unit → Type u} [LTri.MSStructure M] :
    M ⊨ axiomA9 ↔ ∀ a b c : M (), triRelVal M a b → triRelVal M a c → b = c := by
  rw [axiomA9, MSSentence.realize_iff]
  change (allsNil _).Realize _ ↔ _
  simp only [realize_allsNil, MSBoundedFormula.realize_imp, MSBoundedFormula.realize_inf,
    MSBoundedFormula.realize_equal, realize_triRel, x2, x1, x0, MSTerm.realize_var, Sum.elim_inr,
    and_imp]
  exact ⟨fun h a b c ↦ h (BVar.cons c (BVar.cons b (BVar.cons a BVar.elimNil))),
    fun h xs ↦ h (xs (.succ (.succ .zero))) (xs (.succ .zero)) (xs .zero)⟩

private lemma realize_axiomB1 {M : Unit → Type u} [LTri.MSStructure M] :
    M ⊨ axiomB1 ↔ ∀ a : M (), a ≠ triZeroVal M → a = triSuccVal M (triPredVal M a) := by
  rw [axiomB1, MSSentence.realize_iff]
  change (allsNil _).Realize _ ↔ _
  simp only [realize_allsNil, MSBoundedFormula.realize_imp, MSBoundedFormula.realize_not,
    MSBoundedFormula.realize_equal, realize_triZero, realize_triSucc, realize_triPred,
    x0, MSTerm.realize_var, Sum.elim_inr]
  exact ⟨fun h a ↦ h (BVar.cons a BVar.elimNil), fun h xs ↦ h (xs .zero)⟩

private lemma realize_axiomB2 {M : Unit → Type u} [LTri.MSStructure M] :
    M ⊨ axiomB2 ↔ ∀ a b : M (), triAddVal M a b = triAddVal M b a := by
  rw [axiomB2, MSSentence.realize_iff]
  change (allsNil _).Realize _ ↔ _
  simp only [realize_allsNil, MSBoundedFormula.realize_equal, realize_triAdd,
    x1, x0, MSTerm.realize_var, Sum.elim_inr]
  exact ⟨fun h a b ↦ h (BVar.cons b (BVar.cons a BVar.elimNil)),
    fun h xs ↦ h (xs (.succ .zero)) (xs .zero)⟩

private lemma realize_axiomB3 {M : Unit → Type u} [LTri.MSStructure M] :
    M ⊨ axiomB3 ↔ ∀ a b c : M (),
      triAddVal M (triAddVal M a b) c = triAddVal M a (triAddVal M b c) := by
  rw [axiomB3, MSSentence.realize_iff]
  change (allsNil _).Realize _ ↔ _
  simp only [realize_allsNil, MSBoundedFormula.realize_equal, realize_triAdd,
    x2, x1, x0, MSTerm.realize_var, Sum.elim_inr]
  exact ⟨fun h a b c ↦ h (BVar.cons c (BVar.cons b (BVar.cons a BVar.elimNil))),
    fun h xs ↦ h (xs (.succ (.succ .zero))) (xs (.succ .zero)) (xs .zero)⟩

private lemma realize_axiomB4 {M : Unit → Type u} [LTri.MSStructure M] :
    M ⊨ axiomB4 ↔ ∀ a b c : M (), triAddVal M a b = triAddVal M a c → b = c := by
  rw [axiomB4, MSSentence.realize_iff]
  change (allsNil _).Realize _ ↔ _
  simp only [realize_allsNil, MSBoundedFormula.realize_imp, MSBoundedFormula.realize_equal,
    realize_triAdd, x2, x1, x0, MSTerm.realize_var, Sum.elim_inr]
  exact ⟨fun h a b c ↦ h (BVar.cons c (BVar.cons b (BVar.cons a BVar.elimNil))),
    fun h xs ↦ h (xs (.succ (.succ .zero))) (xs (.succ .zero)) (xs .zero)⟩

lemma isTTriIModel_iff_models_theoryTTriI {M : Unit → Type u} [LTri.MSStructure M] :
    IsTTriIModel M ↔ M ⊨ theoryTTriI := by
  constructor
  · intro h σ hσ
    simp only [theoryTTriI, theoryTTri, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hσ
    rcases hσ with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      (rfl | rfl | rfl | rfl)
    · exact realize_axiomA1.mpr h.a1
    · exact realize_axiomA2.mpr h.a2
    · exact realize_axiomA3.mpr h.a3
    · exact realize_axiomA4.mpr h.a4
    · exact realize_axiomA5.mpr h.a5
    · exact realize_axiomA6.mpr h.a6
    · exact realize_axiomA7.mpr h.a7
    · exact realize_axiomA8.mpr h.a8
    · exact realize_axiomA9.mpr h.a9
    · exact realize_axiomB1.mpr h.b1
    · exact realize_axiomB2.mpr h.b2
    · exact realize_axiomB3.mpr h.b3
    · exact realize_axiomB4.mpr h.b4
  · intro hM
    refine
      { a1 := realize_axiomA1.mp (hM _ (Or.inl (by simp [theoryTTri])))
        a2 := realize_axiomA2.mp (hM _ (Or.inl (by simp [theoryTTri])))
        a3 := realize_axiomA3.mp (hM _ (Or.inl (by simp [theoryTTri])))
        a4 := realize_axiomA4.mp (hM _ (Or.inl (by simp [theoryTTri])))
        a5 := realize_axiomA5.mp (hM _ (Or.inl (by simp [theoryTTri])))
        a6 := realize_axiomA6.mp (hM _ (Or.inl (by simp [theoryTTri])))
        a7 := realize_axiomA7.mp (hM _ (Or.inl (by simp [theoryTTri])))
        a8 := realize_axiomA8.mp (hM _ (Or.inl (by simp [theoryTTri])))
        a9 := realize_axiomA9.mp (hM _ (Or.inl (by simp [theoryTTri])))
        b1 := realize_axiomB1.mp (hM _ (Or.inr (by simp)))
        b2 := realize_axiomB2.mp (hM _ (Or.inr (by simp)))
        b3 := realize_axiomB3.mp (hM _ (Or.inr (by simp)))
        b4 := realize_axiomB4.mp (hM _ (Or.inr (by simp))) }

lemma mem_theoryTTri_iff (σ : LTri.MSSentence) :
    σ ∈ theoryTTri ↔ σ ∈ ({axiomA1, axiomA2, axiomA3, axiomA4, axiomA5,
      axiomA6, axiomA7, axiomA8, axiomA9} : Set LTri.MSSentence) := by
  rw [theoryTTri]

lemma mem_theoryTTriI_iff (σ : LTri.MSSentence) :
    σ ∈ theoryTTriI ↔
      σ ∈ theoryTTri ∨ σ ∈ ({axiomB1, axiomB2, axiomB3, axiomB4} : Set LTri.MSSentence) := by
  rw [theoryTTriI]; rfl

lemma theoryTTriI_mem_allsNil_qf {σ : LTri.MSSentence} (hσ : σ ∈ theoryTTriI) :
    ∃ (Δ : List Unit) (ψ : LTri.MSBoundedFormula (fun _ ↦ Empty) Δ),
      ψ.IsQF ∧ σ = allsNil ψ := by
  simp only [theoryTTriI, theoryTTri, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hσ
  rcases hσ with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
    (rfl | rfl | rfl | rfl)
  · refine ⟨_, _, ?_, by rw [axiomA1]⟩; rfl
  · refine ⟨_, _, ?_, by rw [axiomA2]⟩; rfl
  · refine ⟨_, _, ?_, by rw [axiomA3]⟩; rfl
  · refine ⟨_, _, ?_, by rw [axiomA4]⟩; rfl
  · refine ⟨_, _, ?_, by rw [axiomA5]⟩; rfl
  · refine ⟨_, _, ?_, by rw [axiomA6]⟩
    simp [MSBoundedFormula.isQF_iff, triRel]
  · refine ⟨_, _, ?_, by rw [axiomA7]⟩
    simp [MSBoundedFormula.isQF_iff, triRel]
  · refine ⟨_, _, ?_, by rw [axiomA8]⟩
    simp [MSBoundedFormula.isQF_iff, triRel]
  · refine ⟨_, _, ?_, by rw [axiomA9]⟩
    simp [MSBoundedFormula.isQF_iff, MSBoundedFormula.isQFBool_inf, triRel]
  · refine ⟨_, _, ?_, by rw [axiomB1]⟩; rfl
  · refine ⟨_, _, ?_, by rw [axiomB2]⟩; rfl
  · refine ⟨_, _, ?_, by rw [axiomB3]⟩; rfl
  · refine ⟨_, _, ?_, by rw [axiomB4]⟩; rfl

/-- The standard model `ℕ^▷` is a model of `T_▷^I`. -/
theorem stdTriModel_isTTriIModel :
    @IsTTriIModel (fun _ : Unit ↦ ℕ) stdTriModel := by
  let _ : LTri.MSStructure (fun _ : Unit ↦ ℕ) := stdTriModel
  refine
    { a1 := fun a ↦ by
        rw [stdTriModel_succVal_raw, stdTriModel_zeroVal_raw]; omega
      a2 := by
        rw [stdTriModel_zeroVal_raw, stdTriModel_predVal_raw]
      a3 := fun a ↦ by
        rw [stdTriModel_succVal_raw, stdTriModel_predVal_raw]; omega
      a4 := fun a ↦ by
        rw [stdTriModel_zeroVal_raw, stdTriModel_addVal_raw]; omega
      a5 := fun a b ↦ by
        rw [stdTriModel_succVal_raw, stdTriModel_addVal_raw, stdTriModel_addVal_raw,
          stdTriModel_succVal_raw]; omega
      a6 := by
        rw [stdTriModel_zeroVal_raw, stdTriModel_triRelVal_raw]; rfl
      a7 := fun a b h ↦ by
        rw [stdTriModel_triRelVal_raw] at h ⊢
        rw [stdTriModel_succVal_raw, stdTriModel_addVal_raw, triNum_succ, h]
      a8 := fun a b h ↦ by
        rw [stdTriModel_triRelVal_raw] at h ⊢
        rw [stdTriModel_succVal_raw, stdTriModel_addVal_raw, triNum_succ] at h
        omega
      a9 := fun a b c hb hc ↦ by
        rw [stdTriModel_triRelVal_raw] at hb hc
        omega
      b1 := fun a ha ↦ by
        rw [stdTriModel_zeroVal_raw] at ha
        rw [stdTriModel_predVal_raw, stdTriModel_succVal_raw]
        omega
      b2 := fun a b ↦ by
        rw [stdTriModel_addVal_raw, stdTriModel_addVal_raw]; omega
      b3 := fun a b c ↦ by
        simp only [stdTriModel_addVal_raw]; omega
      b4 := fun a b c h ↦ by
        simp only [stdTriModel_addVal_raw] at h; omega }

private lemma mem_theoryIOpen_of_qf {Γ : List Unit}
    (ψ : LTri.MSBoundedFormula (fun _ ↦ Empty) (() :: Γ)) (hqf : ψ.IsQF) :
    indAxiom triNatLang Γ ψ ∈ theoryIOpen triNatLang :=
  (mem_theoryIOpen_iff triNatLang _).mpr ⟨Γ, ψ, hqf, rfl⟩

/-- **Lemma 3.2**:
`T_▷ + IOpen(L_▷)` proves `B1`, `B2`, `B3`, and `B4`. -/
theorem tTri_iOpen_proves_B1_to_B4 :
    ∀ σ ∈ ({axiomB1, axiomB2, axiomB3, axiomB4} : Set LTri.MSSentence),
      MSTheory.MSProves (theoryTTri ∪ theoryIOpen triNatLang) σ := by
  have hMod : ∀ (M : Unit → Type) [∀ s, Nonempty (M s)] [LTri.MSStructure M],
      M ⊨ (theoryTTri ∪ theoryIOpen triNatLang) → IsTTriIModel M := by
    intro M _ _ hM
    have ha1 := realize_axiomA1.mp (hM _ (Or.inl (by simp [theoryTTri])))
    have ha2 := realize_axiomA2.mp (hM _ (Or.inl (by simp [theoryTTri])))
    have ha3 := realize_axiomA3.mp (hM _ (Or.inl (by simp [theoryTTri])))
    have ha4 := realize_axiomA4.mp (hM _ (Or.inl (by simp [theoryTTri])))
    have ha5 := realize_axiomA5.mp (hM _ (Or.inl (by simp [theoryTTri])))
    have ha6 := realize_axiomA6.mp (hM _ (Or.inl (by simp [theoryTTri])))
    have ha7 := realize_axiomA7.mp (hM _ (Or.inl (by simp [theoryTTri])))
    have ha8 := realize_axiomA8.mp (hM _ (Or.inl (by simp [theoryTTri])))
    have ha9 := realize_axiomA9.mp (hM _ (Or.inl (by simp [theoryTTri])))
    have hb1 : ∀ a : M (), a ≠ triZeroVal M → a = triSuccVal M (triPredVal M a) := by
      let ψ : TriOpenFormula [()] :=
        .equal (x0 (Γ := [])) triZero ⊔ .equal x0 (triSucc (triPred x0))
      have hInd := (realize_indAxiom triNatLang [] ψ).mp
        (hM _ (Or.inr (mem_theoryIOpen_of_qf ψ rfl))) BVar.elimNil
      simp only [ψ, MSBoundedFormula.realize_sup, MSBoundedFormula.realize_equal,
        realize_triZero, realize_triSucc, realize_triPred, x0, MSTerm.realize_var,
        Sum.elim_inr, BVar.cons_zero] at hInd
      have hall := hInd (Or.inl rfl) fun x _ ↦ Or.inr (by
        change triSuccVal M x = triSuccVal M (triPredVal M (triSuccVal M x))
        rw [ha3])
      intro a ha
      exact (hall a).resolve_left ha
    have hZeroAdd : ∀ a : M (), triAddVal M (triZeroVal M) a = a := by
      let ψ : TriOpenFormula [()] := .equal (triAdd triZero (x0 (Γ := []))) x0
      have hInd := (realize_indAxiom triNatLang [] ψ).mp
        (hM _ (Or.inr (mem_theoryIOpen_of_qf ψ rfl))) BVar.elimNil
      simp only [ψ, MSBoundedFormula.realize_equal, realize_triAdd, realize_triZero,
        x0, MSTerm.realize_var, Sum.elim_inr, BVar.cons_zero] at hInd
      exact hInd (ha4 _) fun x ih ↦ by
        change triAddVal M (triZeroVal M) (triSuccVal M x) = triSuccVal M x
        rw [ha5, ih]
    have hSuccAdd : ∀ a b : M (),
        triAddVal M (triSuccVal M a) b = triSuccVal M (triAddVal M a b) := by
      let ψ : TriOpenFormula [(), ()] :=
        .equal (triAdd (triSucc (x1 (Γ := []))) x0) (triSucc (triAdd x1 x0))
      have hInd := (realize_indAxiom triNatLang [()] ψ).mp
        (hM _ (Or.inr (mem_theoryIOpen_of_qf ψ rfl)))
      simp only [ψ, MSBoundedFormula.realize_equal, realize_triAdd, realize_triSucc,
        x1, x0, MSTerm.realize_var, Sum.elim_inr] at hInd
      intro a b
      have ha4' : triAddVal M (triSuccVal M a) triNatLang.zeroVal =
          triSuccVal M (triAddVal M a triNatLang.zeroVal) := by
        change triAddVal M (triSuccVal M a) (triZeroVal M) =
          triSuccVal M (triAddVal M a (triZeroVal M))
        rw [ha4, ha4]
      exact hInd (BVar.cons a BVar.elimNil) ha4'
        (fun y ih ↦ by
          change triAddVal M (triSuccVal M a) (triSuccVal M y) =
            triSuccVal M (triAddVal M a (triSuccVal M y))
          have ih' : triAddVal M (triSuccVal M a) y = triSuccVal M (triAddVal M a y) := ih
          rw [ha5, ha5, ih']) b
    have hb2 : ∀ a b : M (), triAddVal M a b = triAddVal M b a := by
      let ψ : TriOpenFormula [(), ()] := .equal (triAdd (x1 (Γ := [])) x0) (triAdd x0 x1)
      have hInd := (realize_indAxiom triNatLang [()] ψ).mp
        (hM _ (Or.inr (mem_theoryIOpen_of_qf ψ rfl)))
      simp only [ψ, MSBoundedFormula.realize_equal, realize_triAdd,
        x1, x0, MSTerm.realize_var, Sum.elim_inr] at hInd
      intro a b
      have hbase : triAddVal M (BVar.cons a BVar.elimNil .zero) triNatLang.zeroVal =
          triAddVal M triNatLang.zeroVal (BVar.cons a BVar.elimNil .zero) := by
        change triAddVal M a (triZeroVal M) = triAddVal M (triZeroVal M) a
        rw [ha4, hZeroAdd]
      exact hInd (BVar.cons a BVar.elimNil) hbase
        (fun y ih ↦ by
          change triAddVal M a (triSuccVal M y) = triAddVal M (triSuccVal M y) a
          have ih' : triAddVal M a y = triAddVal M y a := ih
          rw [ha5, hSuccAdd, ih']) b
    have hb3 : ∀ a b c : M (),
        triAddVal M (triAddVal M a b) c = triAddVal M a (triAddVal M b c) := by
      let ψ : TriOpenFormula [(), (), ()] :=
        .equal (triAdd (triAdd (x2 (Γ := [])) x1) x0) (triAdd x2 (triAdd x1 x0))
      have hInd := (realize_indAxiom triNatLang [(), ()] ψ).mp
        (hM _ (Or.inr (mem_theoryIOpen_of_qf ψ rfl)))
      simp only [ψ, MSBoundedFormula.realize_equal, realize_triAdd,
        x2, x1, x0, MSTerm.realize_var, Sum.elim_inr] at hInd
      intro a b c
      let zs : ∀ ⦃s⦄, BVar [(), ()] s → M s := BVar.cons b (BVar.cons a BVar.elimNil)
      have hzs0 : zs (.zero : BVar [(), ()] ()) = b := rfl
      have hzs1 : zs (.succ .zero : BVar [(), ()] ()) = a := rfl
      have hbase : triAddVal M (triAddVal M (zs (.succ .zero)) (zs .zero)) triNatLang.zeroVal =
          triAddVal M (zs (.succ .zero)) (triAddVal M (zs .zero) triNatLang.zeroVal) := by
        rw [hzs0, hzs1]
        change triAddVal M (triAddVal M a b) (triZeroVal M) =
          triAddVal M a (triAddVal M b (triZeroVal M))
        rw [ha4, ha4]
      exact hInd zs hbase
        (fun z ih ↦ by
          change triAddVal M (triAddVal M a b) (triSuccVal M z) =
            triAddVal M a (triAddVal M b (triSuccVal M z))
          have ih' : triAddVal M (triAddVal M a b) z = triAddVal M a (triAddVal M b z) := ih
          rw [ha5, ha5, ha5, ih']) c
    have hb4 : ∀ a b c : M (), triAddVal M a b = triAddVal M a c → b = c := by
      let ψ : TriOpenFormula [(), (), ()] :=
        .equal (triAdd (x0 (Γ := [(), ()])) x2) (triAdd x0 x1) ⟹ .equal x2 x1
      have hInd := (realize_indAxiom triNatLang [(), ()] ψ).mp
        (hM _ (Or.inr (mem_theoryIOpen_of_qf ψ rfl)))
      simp only [ψ, MSBoundedFormula.realize_imp, MSBoundedFormula.realize_equal, realize_triAdd,
        x2, x1, x0, MSTerm.realize_var, Sum.elim_inr] at hInd
      intro a b c
      let zs : ∀ ⦃s⦄, BVar [(), ()] s → M s := BVar.cons c (BVar.cons b BVar.elimNil)
      have hzs0 : zs (.zero : BVar [(), ()] ()) = c := rfl
      have hzs1 : zs (.succ .zero : BVar [(), ()] ()) = b := rfl
      have hbase : triAddVal M triNatLang.zeroVal (zs (.succ .zero)) =
          triAddVal M triNatLang.zeroVal (zs .zero) → zs (.succ .zero) = zs .zero := by
        rw [hzs0, hzs1]
        change triAddVal M (triZeroVal M) b = triAddVal M (triZeroVal M) c → b = c
        intro h; rwa [hZeroAdd, hZeroAdd] at h
      exact hInd zs hbase
        (fun x ih h ↦ by
          change triAddVal M (triSuccVal M x) b = triAddVal M (triSuccVal M x) c at h
          rw [hSuccAdd, hSuccAdd] at h
          apply ih
          have hp := congrArg (triPredVal M) h
          rwa [ha3, ha3] at hp) a
    exact ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, hb1, hb2, hb3, hb4⟩
  intro σ hσ
  rw [msProves_iff_modelsNonempty, modelsNonempty_iff]
  intro M _ _ hM v xs
  have hTTriI : M ⊨ theoryTTriI := isTTriIModel_iff_models_theoryTTriI.mp (hMod M hM)
  have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ Empty.elim e
  rw [BVar.eq_elimNil xs, hv]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl | rfl | rfl
  · exact MSSentence.realize_iff.mp (hTTriI axiomB1 (Or.inr (Set.mem_insert _ _)))
  · exact MSSentence.realize_iff.mp
      (hTTriI axiomB2 (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  · exact MSSentence.realize_iff.mp
      (hTTriI axiomB3
        (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
  · exact MSSentence.realize_iff.mp
      (hTTriI axiomB4
        (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_singleton _))))))

/-- Non-redundancy of `(A9)` (`paper.tex` lines 356–357): interpreting `▷` on `ℕ` as
`{(n, △_n)} ∪ {(n, △_n + 1)}` satisfies `A1`–`A8` and `IOpen(L_▷)` while falsifying `A9`. -/
theorem axiomA9_not_provable_from_A1_to_A8_and_iOpen :
    ∃ (M : Unit → Type) (_ : LTri.MSStructure M),
      M ⊨ ({axiomA1, axiomA2, axiomA3, axiomA4, axiomA5, axiomA6, axiomA7, axiomA8} ∪
        theoryIOpen triNatLang) ∧ ¬ (M ⊨ axiomA9) := by
  let M : LTri.MSStructure (fun _ : Unit ↦ ℕ) :=
    { funMap := stdTriModel.funMap
      relMap := fun {_ _} R ↦ match R with
        | TriRel.tri => {args : ∀ i, ℕ | args 1 = triNum (args 0) ∨ args 1 = triNum (args 0) + 1} }
  have h0M : @triZeroVal (fun _ ↦ ℕ) M = 0 := by
    rw [triZeroVal, NatSortLanguage.zeroVal_def]; rfl
  have hsM : ∀ n, @triSuccVal (fun _ ↦ ℕ) M n = n + 1 := fun n ↦ by
    rw [triSuccVal, NatSortLanguage.succVal_def]; rfl
  have hpM : ∀ n, @triPredVal (fun _ ↦ ℕ) M n = n - 1 := fun n ↦ by
    rw [triPredVal]; rfl
  have haM : ∀ m n, @triAddVal (fun _ ↦ ℕ) M m n = m + n := fun m n ↦ by
    rw [triAddVal]; rfl
  have hrM : ∀ m n, @triRelVal (fun _ ↦ ℕ) M m n ↔
      n = triNum m ∨ n = triNum m + 1 := fun m n ↦ by
    rw [triRelVal]; rfl
  have h0N : @NatSortLanguage.zeroVal Unit LTri triNatLang (fun _ ↦ ℕ) M = 0 := by
    rw [NatSortLanguage.zeroVal_def]; rfl
  have hsN : ∀ n, @NatSortLanguage.succVal Unit LTri triNatLang (fun _ ↦ ℕ) M n = n + 1 :=
    fun n ↦ by rw [NatSortLanguage.succVal_def]; rfl
  refine ⟨fun _ ↦ ℕ, M, ?_, ?_⟩
  · intro σ hσ
    rcases hσ with hA | hInd
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact realize_axiomA1.mpr fun a ↦ by rw [hsM, h0M]; omega
      · exact realize_axiomA2.mpr (by rw [h0M, hpM])
      · exact realize_axiomA3.mpr fun a ↦ by rw [hsM, hpM]; omega
      · exact realize_axiomA4.mpr fun a ↦ by rw [h0M, haM]; omega
      · exact realize_axiomA5.mpr fun a b ↦ by rw [hsM, haM, haM, hsM]; omega
      · exact realize_axiomA6.mpr ((hrM _ _).mpr (by rw [h0M]; exact Or.inl rfl))
      · exact realize_axiomA7.mpr fun a b h ↦ by
          rw [hrM] at h ⊢; rw [hsM, haM]
          rcases h with rfl | rfl
          · left; simp [triNum_succ]
          · right; simp [triNum_succ]; omega
      · exact realize_axiomA8.mpr fun a b h ↦ by
          rw [hrM] at h ⊢; rw [hsM, haM] at h
          rcases h with h1 | h2
          · simp [triNum_succ] at h1; omega
          · simp [triNum_succ] at h2; omega
    · obtain ⟨Δ, ψ, _, rfl⟩ := (mem_theoryIOpen_iff triNatLang _).mp hInd
      rw [realize_indAxiom]
      intro zs h0 hstep x
      induction x with
      | zero => rw [← h0N]; exact h0
      | succ n ih => rw [← hsN]; exact hstep n ih
  · rw [realize_axiomA9]
    intro h9
    have h00 : @triRelVal (fun _ : Unit ↦ ℕ) M 0 0 := (hrM 0 0).mpr (Or.inl rfl)
    have h01 : @triRelVal (fun _ : Unit ↦ ℕ) M 0 1 := (hrM 0 1).mpr (Or.inr rfl)
    have heq := h9 0 0 1 h00 h01
    omega

/-! ### 3. Equation (3.1), Simple Terms, and Elimination of $\mathsf{p}$
(`Definition 3.4`–`Proposition 3.6`) -/

/-- **Equation (3.1)**: in every model of `T_▷^I`,
`s(p(a))` equals `s(0)` if `a = 0` and equals `a` if `a ≠ 0`. -/
lemma IsTTriIModel.succ_pred_eq_ite {M : Unit → Type u} [LTri.MSStructure M]
    (hM : IsTTriIModel M) (a : M ()) [Decidable (a = triZeroVal M)] :
    triSuccVal M (triPredVal M a) =
      if a = triZeroVal M then triSuccVal M (triZeroVal M) else a := by
  split_ifs with ha
  · rw [ha, hM.a2]
  · exact (hM.b1 a ha).symm

/-- Predicate checking whether an `L_▷`-term is simple (contains no `p`, Definition 3.4). -/
@[expose] noncomputable def IsSimpleTerm {α : Unit → Type z₁} : LTri.MSTerm α () → Bool :=
  (@MSTerm.rec Unit LTri α (fun _ _ ↦ Bool)
    (fun _ ↦ true)
    (fun {_ _ s} f _ ih ↦ match s, f with
      | (), TriFunc.zero => true
      | (), TriFunc.succ => ih 0
      | (), TriFunc.pred => false
      | (), TriFunc.add => ih 0 && ih 1) ())

/-- Predicate checking whether an `L_▷`-formula is simple (contains no `p`, Definition 3.4). -/
@[expose] noncomputable def IsSimpleFormula {α : Unit → Type z₁} :
    ∀ {Γ : List Unit}, LTri.MSBoundedFormula α Γ → Bool
  | _, .falsum => true
  | _, .equal t₁ t₂ => IsSimpleTerm t₁ && IsSimpleTerm t₂
  | _, .rel TriRel.tri ts => IsSimpleTerm (ts 0) && IsSimpleTerm (ts 1)
  | _, .imp φ₁ φ₂ => IsSimpleFormula φ₁ && IsSimpleFormula φ₂
  | _, .all _ φ => IsSimpleFormula φ

@[simp] lemma isSimpleTerm_var {α : Unit → Type z₁} (x : α ()) :
    IsSimpleTerm (.var x : LTri.MSTerm α ()) = true := rfl

@[simp] lemma isSimpleTerm_zero {α : Unit → Type z₁}
    (ts : ∀ i : Fin 0, LTri.MSTerm α (Fin.elim0 i)) :
    IsSimpleTerm (.func TriFunc.zero ts : LTri.MSTerm α ()) = true := rfl

@[simp] lemma isSimpleTerm_succ {α : Unit → Type z₁}
    (ts : ∀ _ : Fin 1, LTri.MSTerm α ()) :
    IsSimpleTerm (.func (L := LTri) TriFunc.succ ts) = IsSimpleTerm (ts 0) := rfl

@[simp] lemma isSimpleTerm_pred {α : Unit → Type z₁}
    (ts : ∀ _ : Fin 1, LTri.MSTerm α ()) :
    IsSimpleTerm (.func (L := LTri) TriFunc.pred ts) = false := rfl

@[simp] lemma isSimpleTerm_add {α : Unit → Type z₁}
    (ts : ∀ _ : Fin 2, LTri.MSTerm α ()) :
    IsSimpleTerm (.func (L := LTri) TriFunc.add ts) =
      (IsSimpleTerm (ts 0) && IsSimpleTerm (ts 1)) := rfl

@[simp] lemma isSimpleTerm_triZero {α : Unit → Type z₁} :
    IsSimpleTerm (triZero (α := α)) = true := by
  rw [triZero, NatSortLanguage.zeroTerm_def, isSimpleTerm_zero]

@[simp] lemma isSimpleTerm_triSucc {α : Unit → Type z₁} (t : LTri.MSTerm α ()) :
    IsSimpleTerm (triSucc t) = IsSimpleTerm t := by
  rw [triSucc, NatSortLanguage.succTerm_def, isSimpleTerm_succ]

@[simp] lemma isSimpleTerm_triPred {α : Unit → Type z₁} (t : LTri.MSTerm α ()) :
    IsSimpleTerm (triPred t) = false := by
  rw [triPred, isSimpleTerm_pred]

@[simp] lemma isSimpleTerm_triAdd {α : Unit → Type z₁} (t₁ t₂ : LTri.MSTerm α ()) :
    IsSimpleTerm (triAdd t₁ t₂) = (IsSimpleTerm t₁ && IsSimpleTerm t₂) := by
  rw [triAdd, isSimpleTerm_add]

@[simp] lemma isSimpleFormula_falsum {α : Unit → Type z₁} {Γ : List Unit} :
    IsSimpleFormula (.falsum : LTri.MSBoundedFormula α Γ) = true := rfl

@[simp] lemma isSimpleFormula_equal {α : Unit → Type z₁} {Γ : List Unit}
    (t₁ t₂ : LTri.MSTerm (fun t ↦ α t ⊕ BVar Γ t) ()) :
    IsSimpleFormula (.equal t₁ t₂ : LTri.MSBoundedFormula α Γ) =
      (IsSimpleTerm t₁ && IsSimpleTerm t₂) := rfl

@[simp] lemma isSimpleFormula_rel {α : Unit → Type z₁} {Γ : List Unit}
    (ts : ∀ _ : Fin 2, LTri.MSTerm (fun t ↦ α t ⊕ BVar Γ t) ()) :
    IsSimpleFormula (.rel (L := LTri) TriRel.tri ts : LTri.MSBoundedFormula α Γ) =
      (IsSimpleTerm (ts 0) && IsSimpleTerm (ts 1)) := rfl

@[simp] lemma isSimpleFormula_triRel {α : Unit → Type z₁} {Γ : List Unit}
    (t₁ t₂ : LTri.MSTerm (fun t ↦ α t ⊕ BVar Γ t) ()) :
    IsSimpleFormula (triRel (Γ := Γ) t₁ t₂) = (IsSimpleTerm t₁ && IsSimpleTerm t₂) := by
  rw [triRel, isSimpleFormula_rel]

@[simp] lemma isSimpleFormula_imp {α : Unit → Type z₁} {Γ : List Unit}
    (φ₁ φ₂ : LTri.MSBoundedFormula α Γ) :
    IsSimpleFormula (.imp φ₁ φ₂) = (IsSimpleFormula φ₁ && IsSimpleFormula φ₂) := rfl

@[simp] lemma isSimpleFormula_all {α : Unit → Type z₁} {Γ : List Unit} (s : Unit)
    (φ : LTri.MSBoundedFormula α (s :: Γ)) :
    IsSimpleFormula (.all s φ) = IsSimpleFormula φ := rfl

@[simp] lemma isSimpleFormula_sup {α : Unit → Type z₁} {Γ : List Unit}
    (φ₁ φ₂ : LTri.MSBoundedFormula α Γ) :
    IsSimpleFormula (φ₁ ⊔ φ₂) = (IsSimpleFormula φ₁ && IsSimpleFormula φ₂) := by
  change IsSimpleFormula (.imp (.imp φ₁ .falsum) φ₂) = _
  rw [isSimpleFormula_imp, isSimpleFormula_imp, isSimpleFormula_falsum, Bool.and_true]

@[simp] lemma isSimpleFormula_inf {α : Unit → Type z₁} {Γ : List Unit}
    (φ₁ φ₂ : LTri.MSBoundedFormula α Γ) :
    IsSimpleFormula (φ₁ ⊓ φ₂) = (IsSimpleFormula φ₁ && IsSimpleFormula φ₂) := by
  change IsSimpleFormula (.imp (.imp φ₁ (.imp φ₂ .falsum)) .falsum) = _
  rw [isSimpleFormula_imp, isSimpleFormula_imp, isSimpleFormula_imp,
    isSimpleFormula_falsum, Bool.and_true, Bool.and_true]

@[simp] lemma isSimpleFormula_not {α : Unit → Type z₁} {Γ : List Unit}
    (φ : LTri.MSBoundedFormula α Γ) :
    IsSimpleFormula (∼φ) = IsSimpleFormula φ := by
  change IsSimpleFormula (.imp φ .falsum) = _
  rw [isSimpleFormula_imp, isSimpleFormula_falsum, Bool.and_true]

/-- Semantic numeral `s^k(0)` in an `L_▷`-structure `M`. -/
@[expose] def triNumeralVal (M : Unit → Type u) [LTri.MSStructure M] (k : ℕ) : M () :=
  (triSuccVal M)^[k] (triZeroVal M)

/-- Semantic scalar multiplication `m • a = a + (a + ... + 0)` in an `L_▷`-structure `M`. -/
@[expose] def triMulVal (M : Unit → Type u) [LTri.MSStructure M] : ℕ → M () → M ()
  | 0, _ => triZeroVal M
  | m + 1, a => triAddVal M a (triMulVal M m a)

@[simp] lemma triMulVal_zero (M : Unit → Type u) [LTri.MSStructure M] (a : M ()) :
    triMulVal M 0 a = triZeroVal M := rfl

@[simp] lemma triMulVal_succ_fst (M : Unit → Type u) [LTri.MSStructure M] (m : ℕ) (a : M ()) :
    triMulVal M (m + 1) a = triAddVal M a (triMulVal M m a) := rfl

@[simp] lemma triNumeralVal_zero (M : Unit → Type u) [LTri.MSStructure M] :
    triNumeralVal M 0 = triZeroVal M := rfl

@[simp] lemma triNumeralVal_succ (M : Unit → Type u) [LTri.MSStructure M] (k : ℕ) :
    triNumeralVal M (k + 1) = triSuccVal M (triNumeralVal M k) :=
  Function.iterate_succ_apply' _ _ _

lemma IsTTriIModel.triNumeralVal_add {M : Unit → Type u} [LTri.MSStructure M]
    (hM : IsTTriIModel M) (j k : ℕ) :
    triAddVal M (triNumeralVal M j) (triNumeralVal M k) = triNumeralVal M (j + k) := by
  induction k with
  | zero => rw [triNumeralVal_zero, hM.a4, Nat.add_zero]
  | succ k ih =>
    rw [triNumeralVal_succ, hM.a5, ih, ← triNumeralVal_succ, Nat.add_assoc]

lemma IsTTriIModel.triMulVal_add_left {M : Unit → Type u} [LTri.MSStructure M]
    (hM : IsTTriIModel M) (m₁ m₂ : ℕ) (a : M ()) :
    triAddVal M (triMulVal M m₁ a) (triMulVal M m₂ a) = triMulVal M (m₁ + m₂) a := by
  induction m₁ with
  | zero =>
    simp only [triMulVal, Nat.zero_add]
    rw [hM.b2, hM.a4]
  | succ m₁ ih =>
    simp only [triMulVal, Nat.succ_add]
    rw [hM.b3, ih]

lemma IsTTriIModel.triMulVal_succ {M : Unit → Type u} [LTri.MSStructure M]
    (hM : IsTTriIModel M) (m : ℕ) (a : M ()) :
    triMulVal M m (triSuccVal M a) = triAddVal M (triNumeralVal M m) (triMulVal M m a) := by
  induction m with
  | zero =>
    simp only [triMulVal, triNumeralVal_zero]
    exact (hM.a4 _).symm
  | succ m ih =>
    simp only [triMulVal, ih]
    calc
      triAddVal M (triSuccVal M a) (triAddVal M (triNumeralVal M m) (triMulVal M m a))
        = triAddVal M (triAddVal M (triSuccVal M a) (triNumeralVal M m)) (triMulVal M m a) :=
          (hM.b3 _ _ _).symm
      _ = triAddVal M (triAddVal M (triNumeralVal M m) (triSuccVal M a)) (triMulVal M m a) := by
          rw [hM.b2 (triSuccVal M a)]
      _ = triAddVal M (triSuccVal M (triAddVal M (triNumeralVal M m) a)) (triMulVal M m a) := by
          rw [hM.a5]
      _ = triAddVal M (triSuccVal M (triAddVal M a (triNumeralVal M m))) (triMulVal M m a) := by
          rw [hM.b2 (triNumeralVal M m) a]
      _ = triAddVal M (triAddVal M a (triSuccVal M (triNumeralVal M m))) (triMulVal M m a) := by
          rw [← hM.a5]
      _ = triAddVal M (triAddVal M (triSuccVal M (triNumeralVal M m)) a) (triMulVal M m a) := by
          rw [hM.b2 a]
      _ = triAddVal M (triNumeralVal M (m + 1)) (triAddVal M a (triMulVal M m a)) := by
          rw [← triNumeralVal_succ, hM.b3]

/-- Semantic linear combination `∑_{i < n} m_i • x_i + numeral k` in `M`. -/
@[expose] def triLinCombVal (M : Unit → Type u) [LTri.MSStructure M] :
    ∀ {n : ℕ}, (Fin n → ℕ) → ℕ → (Fin n → M ()) → M ()
  | 0, _, k, _ => triNumeralVal M k
  | _ + 1, coeffs, k, xs =>
    triAddVal M (triMulVal M (coeffs 0) (xs 0))
      (triLinCombVal M (fun i ↦ coeffs i.succ) k (fun i ↦ xs i.succ))

@[simp] lemma triLinCombVal_zero (M : Unit → Type u) [LTri.MSStructure M]
    (coeffs : Fin 0 → ℕ) (k : ℕ) (xs : Fin 0 → M ()) :
    triLinCombVal M coeffs k xs = triNumeralVal M k := rfl

@[simp] lemma triLinCombVal_succ (M : Unit → Type u) [LTri.MSStructure M] {n : ℕ}
    (coeffs : Fin (n + 1) → ℕ) (k : ℕ) (xs : Fin (n + 1) → M ()) :
    triLinCombVal M coeffs k xs =
      triAddVal M (triMulVal M (coeffs 0) (xs 0))
        (triLinCombVal M (fun i ↦ coeffs i.succ) k (fun i ↦ xs i.succ)) := rfl

lemma IsTTriIModel.triLinCombVal_add {M : Unit → Type u} [LTri.MSStructure M]
    (hM : IsTTriIModel M) {n : ℕ} (c₁ c₂ : Fin n → ℕ) (k₁ k₂ : ℕ) (xs : Fin n → M ()) :
    triAddVal M (triLinCombVal M c₁ k₁ xs) (triLinCombVal M c₂ k₂ xs) =
      triLinCombVal M (fun i ↦ c₁ i + c₂ i) (k₁ + k₂) xs := by
  induction n with
  | zero =>
    simp only [triLinCombVal]
    exact hM.triNumeralVal_add k₁ k₂
  | succ n ih =>
    simp only [triLinCombVal]
    calc
      triAddVal M (triAddVal M (triMulVal M (c₁ 0) (xs 0)) (triLinCombVal M _ k₁ _))
          (triAddVal M (triMulVal M (c₂ 0) (xs 0)) (triLinCombVal M _ k₂ _))
        = triAddVal M (triMulVal M (c₁ 0) (xs 0))
            (triAddVal M (triLinCombVal M _ k₁ _)
              (triAddVal M (triMulVal M (c₂ 0) (xs 0)) (triLinCombVal M _ k₂ _))) := hM.b3 _ _ _
      _ = triAddVal M (triMulVal M (c₁ 0) (xs 0))
            (triAddVal M (triMulVal M (c₂ 0) (xs 0))
              (triAddVal M (triLinCombVal M _ k₁ _) (triLinCombVal M _ k₂ _))) := by
          rw [← hM.b3 (triLinCombVal M _ k₁ _), hM.b2 (triLinCombVal M _ k₁ _), hM.b3]
      _ = triAddVal M (triAddVal M (triMulVal M (c₁ 0) (xs 0)) (triMulVal M (c₂ 0) (xs 0)))
            (triAddVal M (triLinCombVal M _ k₁ _) (triLinCombVal M _ k₂ _)) :=
          (hM.b3 _ _ _).symm
      _ = triAddVal M (triMulVal M (c₁ 0 + c₂ 0) (xs 0))
            (triLinCombVal M (fun i ↦ c₁ i.succ + c₂ i.succ) (k₁ + k₂) (fun i ↦ xs i.succ)) := by
          rw [hM.triMulVal_add_left, ih]

private lemma realize_func_succ {α : Unit → Type z₁} {M : Unit → Type u} [LTri.MSStructure M]
    (v : ∀ s, α s → M s) (ts : ∀ _ : Fin 1, LTri.MSTerm α ()) :
    (MSTerm.func (L := LTri) TriFunc.succ ts).realize v = triSuccVal M ((ts 0).realize v) := by
  rw [MSTerm.realize_func, triSuccVal, NatSortLanguage.succVal_def]
  congr 1; funext i; fin_cases i; rfl

private lemma realize_func_pred {α : Unit → Type z₁} {M : Unit → Type u} [LTri.MSStructure M]
    (v : ∀ s, α s → M s) (ts : ∀ _ : Fin 1, LTri.MSTerm α ()) :
    (MSTerm.func (L := LTri) TriFunc.pred ts).realize v = triPredVal M ((ts 0).realize v) := by
  rw [MSTerm.realize_func, triPredVal]
  congr 1; funext i; fin_cases i; rfl

private lemma realize_func_add {α : Unit → Type z₁} {M : Unit → Type u} [LTri.MSStructure M]
    (v : ∀ s, α s → M s) (ts : ∀ _ : Fin 2, LTri.MSTerm α ()) :
    (MSTerm.func (L := LTri) TriFunc.add ts).realize v =
      triAddVal M ((ts 0).realize v) ((ts 1).realize v) := by
  rw [MSTerm.realize_func, triAddVal]
  congr 1; funext i; fin_cases i <;> rfl

private lemma realize_func_zero {α : Unit → Type z₁} {M : Unit → Type u} [LTri.MSStructure M]
    (v : ∀ s, α s → M s) (ts : ∀ i : Fin 0, LTri.MSTerm α ((fun _ ↦ ()) i)) :
    (MSTerm.func (L := LTri) TriFunc.zero ts).realize v = triZeroVal M := by
  rw [MSTerm.realize_func, triZeroVal, NatSortLanguage.zeroVal_def]
  congr 1; funext i; exact i.elim0

private lemma triLinCombVal_all_zero {M : Unit → Type u} [LTri.MSStructure M]
    (hM : IsTTriIModel M) :
    ∀ {n : ℕ} (xs : Fin n → M ()), triLinCombVal M (fun _ ↦ 0) 0 xs = triZeroVal M
  | 0, _ => rfl
  | n + 1, xs => by
    simp only [triLinCombVal, triMulVal]
    rw [triLinCombVal_all_zero hM (fun i ↦ xs i.succ), hM.a4]

private lemma triLinCombVal_succ_const {M : Unit → Type u} [LTri.MSStructure M]
    (hM : IsTTriIModel M) :
    ∀ {n : ℕ} (coeffs : Fin n → ℕ) (k : ℕ) (xs : Fin n → M ()),
      triSuccVal M (triLinCombVal M coeffs k xs) = triLinCombVal M coeffs (k + 1) xs
  | 0, _, _, _ => by
    simp only [triLinCombVal, triNumeralVal_succ]
  | n + 1, coeffs, k, xs => by
    simp only [triLinCombVal]
    rw [← hM.a5, triLinCombVal_succ_const hM]

private lemma triLinCombVal_basis {M : Unit → Type u} [LTri.MSStructure M]
    (hM : IsTTriIModel M) :
    ∀ {n : ℕ} (j : Fin n) (xs : Fin n → M ()),
      xs j = triLinCombVal M (fun i ↦ if i = j then 1 else 0) 0 xs
  | 0, j, _ => j.elim0
  | n + 1, j, xs => by
    simp only [triLinCombVal]
    refine Fin.cases ?_ ?_ j
    · simp only [↓reduceIte, triMulVal]
      have hzero : triLinCombVal M (fun i : Fin n ↦ if i.succ = 0 then 1 else 0) 0
          (fun i ↦ xs i.succ) = triZeroVal M := by
        have hcoeffs : (fun i : Fin n ↦ if i.succ = (0 : Fin (n + 1)) then 1 else 0) =
            fun _ ↦ 0 :=
          funext fun i ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero i)
        rw [hcoeffs, triLinCombVal_all_zero hM]
      rw [hM.a4, hzero, hM.a4]
    · intro j'
      have h0 : (if (0 : Fin (n + 1)) = j'.succ then 1 else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.succ_ne_zero j')
      have hs : (fun i : Fin n ↦ if i.succ = j'.succ then 1 else 0) =
          fun i ↦ if i = j' then 1 else 0 := by
        funext i; simp only [Fin.succ_inj]
      simp only [h0, hs, triMulVal]
      rw [← triLinCombVal_basis hM j' (fun i ↦ xs i.succ), hM.b2, hM.a4]

/-- **Lemma 3.5**: in every model of `T_▷^I`, every simple term `t(x_1, …, x_n)`
evaluates to a linear combination `m_1 x_1 + … + m_n x_n + numeral k`. -/
theorem simpleTerm_normal_form {n : ℕ} (t : LTri.MSTerm (fun _ ↦ Fin n) ())
    (ht : IsSimpleTerm t = true) :
    ∃ (coeffs : Fin n → ℕ) (k : ℕ),
      ∀ (M : Unit → Type u) [LTri.MSStructure M], IsTTriIModel M →
        ∀ (xs : Fin n → M ()),
          t.realize (fun _ ↦ xs) = triLinCombVal M coeffs k xs := by
  suffices hgen : ∀ (s : Unit) (t : LTri.MSTerm (fun _ ↦ Fin n) s),
      (hsimple : match s with | () => IsSimpleTerm t = true) →
      match s with
      | () => ∃ (coeffs : Fin n → ℕ) (k : ℕ),
        ∀ (M : Unit → Type u) [LTri.MSStructure M], IsTTriIModel M →
          ∀ (xs : Fin n → M ()),
            t.realize (fun _ ↦ xs) = triLinCombVal M coeffs k xs from
    hgen () t ht
  intro s t
  induction t with
  | @var s j =>
    cases s
    intro _
    exact ⟨fun i ↦ if i = j then 1 else 0, 0, fun M _ hM xs ↦ by
      rw [MSTerm.realize_var, triLinCombVal_basis hM j xs]⟩
  | @func m σ s f ts ih =>
    cases s
    have hσ : σ = fun _ ↦ () := funext fun _ ↦ rfl
    subst hσ
    cases f with
    | zero =>
      intro _
      refine ⟨fun _ ↦ 0, 0, fun M _ hM xs ↦ ?_⟩
      rw [realize_func_zero, triLinCombVal_all_zero hM]
    | succ =>
      intro hsimple
      dsimp only at hsimple
      change IsSimpleTerm (ts 0) = true at hsimple
      obtain ⟨coeffs, k, hts⟩ := ih 0 hsimple
      refine ⟨coeffs, k + 1, fun M _ hM xs ↦ ?_⟩
      rw [realize_func_succ, hts M hM xs, triLinCombVal_succ_const hM]
    | pred =>
      intro hsimple
      dsimp only at hsimple
      change false = true at hsimple
      exact Bool.noConfusion hsimple
    | add =>
      intro hsimple
      dsimp only at hsimple
      change (IsSimpleTerm (ts 0) && IsSimpleTerm (ts 1)) = true at hsimple
      rw [Bool.and_eq_true] at hsimple
      obtain ⟨c₁, k₁, h₁⟩ := ih 0 hsimple.1
      obtain ⟨c₂, k₂, h₂⟩ := ih 1 hsimple.2
      refine ⟨fun i ↦ c₁ i + c₂ i, k₁ + k₂, fun M _ hM xs ↦ ?_⟩
      rw [realize_func_add, h₁ M hM xs, h₂ M hM xs, hM.triLinCombVal_add]

private noncomputable def predCountTerm {α : Unit → Type z₁} : LTri.MSTerm α () → ℕ :=
  (@MSTerm.rec Unit LTri α (fun _ _ ↦ ℕ)
    (fun _ ↦ 0)
    (fun {_ _ s} f _ ih ↦ match s, f with
      | (), TriFunc.zero => 0
      | (), TriFunc.succ => ih 0
      | (), TriFunc.pred => ih 0 + 1
      | (), TriFunc.add => ih 0 + ih 1) ())

@[simp] private lemma predCountTerm_var {α : Unit → Type z₁} (x : α ()) :
    predCountTerm (.var x : LTri.MSTerm α ()) = 0 := rfl

@[simp] private lemma predCountTerm_zero {α : Unit → Type z₁}
    (ts : ∀ i : Fin 0, LTri.MSTerm α (Fin.elim0 i)) :
    predCountTerm (.func TriFunc.zero ts : LTri.MSTerm α ()) = 0 := rfl

@[simp] private lemma predCountTerm_succ {α : Unit → Type z₁}
    (ts : ∀ _ : Fin 1, LTri.MSTerm α ()) :
    predCountTerm (.func (L := LTri) TriFunc.succ ts) = predCountTerm (ts 0) := rfl

@[simp] private lemma predCountTerm_pred {α : Unit → Type z₁}
    (ts : ∀ _ : Fin 1, LTri.MSTerm α ()) :
    predCountTerm (.func (L := LTri) TriFunc.pred ts) = predCountTerm (ts 0) + 1 := rfl

@[simp] private lemma predCountTerm_add {α : Unit → Type z₁}
    (ts : ∀ _ : Fin 2, LTri.MSTerm α ()) :
    predCountTerm (.func (L := LTri) TriFunc.add ts) =
      predCountTerm (ts 0) + predCountTerm (ts 1) := rfl

@[simp] private lemma predCountTerm_triZero {α : Unit → Type z₁} :
    predCountTerm (triZero (α := α)) = 0 := by
  rw [triZero, NatSortLanguage.zeroTerm_def, predCountTerm_zero]

@[simp] private lemma predCountTerm_triSucc {α : Unit → Type z₁} (t : LTri.MSTerm α ()) :
    predCountTerm (triSucc t) = predCountTerm t := by
  rw [triSucc, NatSortLanguage.succTerm_def, predCountTerm_succ]

@[simp] private lemma predCountTerm_triPred {α : Unit → Type z₁} (t : LTri.MSTerm α ()) :
    predCountTerm (triPred t) = predCountTerm t + 1 := by
  rw [triPred, predCountTerm_pred]

@[simp] private lemma predCountTerm_triAdd {α : Unit → Type z₁} (t₁ t₂ : LTri.MSTerm α ()) :
    predCountTerm (triAdd t₁ t₂) = predCountTerm t₁ + predCountTerm t₂ := by
  rw [triAdd, predCountTerm_add]

private lemma predCountTerm_eq_zero_iff {α : Unit → Type z₁} (t : LTri.MSTerm α ()) :
    predCountTerm t = 0 ↔ IsSimpleTerm t = true := by
  suffices hgen : ∀ (s : Unit) (t : LTri.MSTerm α s),
      match s with | () => predCountTerm t = 0 ↔ IsSimpleTerm t = true from
    hgen () t
  intro s t
  induction t with
  | @var s x => cases s; simp
  | @func n σ s f ts ih =>
    cases s
    have hσ : σ = fun _ ↦ () := funext fun _ ↦ rfl
    subst hσ
    cases f with
    | zero => simp
    | succ => simpa using ih 0
    | pred => simp
    | add => simp [ih 0, ih 1]

private noncomputable def pushSuccOverPredAux {Γ : List Unit}
    (t : LTri.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) ()) :
    { p : (LTri.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) () ×
        LTri.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) () ×
        LTri.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) ()) //
      (0 < predCountTerm t →
        predCountTerm p.1 < predCountTerm t ∧
        predCountTerm p.2.1 < predCountTerm t ∧
        predCountTerm p.2.2 < predCountTerm t ∧
        ∀ (M : Unit → Type u) [LTri.MSStructure M], IsTTriIModel M →
          ∀ (xs : ∀ ⦃s⦄, BVar Γ s → M s),
            ∀ [Decidable (p.1.realize (fun r ↦ Sum.elim Empty.elim (@xs r)) = triZeroVal M)],
              triSuccVal M (t.realize (fun r ↦ Sum.elim Empty.elim (@xs r))) =
                if p.1.realize (fun r ↦ Sum.elim Empty.elim (@xs r)) = triZeroVal M then
                  p.2.1.realize (fun r ↦ Sum.elim Empty.elim (@xs r))
                else
                  p.2.2.realize (fun r ↦ Sum.elim Empty.elim (@xs r))) } := by
  classical
  refine MSTerm.rec
    (motive := fun s (t : LTri.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) s) ↦
      { p : (LTri.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) () ×
          LTri.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) () ×
          LTri.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) ()) //
        (match s with
        | () =>
          0 < predCountTerm t →
            predCountTerm p.1 < predCountTerm t ∧
            predCountTerm p.2.1 < predCountTerm t ∧
            predCountTerm p.2.2 < predCountTerm t ∧
            ∀ (M : Unit → Type u) [LTri.MSStructure M], IsTTriIModel M →
              ∀ (xs : ∀ ⦃r⦄, BVar Γ r → M r),
                ∀ [Decidable (p.1.realize (fun r ↦ Sum.elim Empty.elim (@xs r)) = triZeroVal M)],
                  triSuccVal M (t.realize (fun r ↦ Sum.elim Empty.elim (@xs r))) =
                    if p.1.realize (fun r ↦ Sum.elim Empty.elim (@xs r)) = triZeroVal M then
                      p.2.1.realize (fun r ↦ Sum.elim Empty.elim (@xs r))
                    else
                      p.2.2.realize (fun r ↦ Sum.elim Empty.elim (@xs r))) })
    (fun {s} a ↦ by
      cases s
      exact ⟨(.var a, .var a, .var a), fun h ↦ by simp at h⟩)
    (fun {n σ s} f ts ih ↦ by
      have hσ : σ = fun _ ↦ () := funext fun _ ↦ rfl
      subst hσ
      cases s
      cases f with
      | zero =>
        exact ⟨(triZero, triZero, triZero), fun h ↦ by simp at h⟩
      | succ =>
        let r := ih 0
        refine ⟨(r.1.1, triSucc r.1.2.1, triSucc r.1.2.2), fun h ↦ ?_⟩
        rw [predCountTerm_succ] at h
        obtain ⟨hw, hu₀, hu₁, heq⟩ := r.2 h
        refine ⟨?_, ?_, ?_, fun M _ hM xs _ ↦ ?_⟩
        · rw [predCountTerm_succ]; exact hw
        · rw [predCountTerm_triSucc, predCountTerm_succ]; exact hu₀
        · rw [predCountTerm_triSucc, predCountTerm_succ]; exact hu₁
        · rw [realize_func_succ, heq M hM xs]
          split_ifs <;> simp only [realize_triSucc]
      | pred =>
        refine ⟨(ts 0, triSucc triZero, ts 0), fun _ ↦ ?_⟩
        refine ⟨by simp, by simp, by simp, fun M _ hM xs _ ↦ ?_⟩
        rw [realize_func_pred, hM.succ_pred_eq_ite]
        by_cases h0z : (ts 0).realize (fun r ↦ Sum.elim Empty.elim (@xs r)) = triZeroVal M
        · simp only [h0z, ↓reduceIte, realize_triSucc, realize_triZero]
        · simp only [h0z, ↓reduceIte]
      | add =>
        by_cases h1 : 0 < predCountTerm (ts 1)
        · let r := ih 1
          refine ⟨(r.1.1, triAdd (ts 0) r.1.2.1, triAdd (ts 0) r.1.2.2), fun _ ↦ ?_⟩
          obtain ⟨hw, hu₀, hu₁, heq⟩ := r.2 h1
          refine ⟨by simp; omega, by simp; omega, by simp; omega, fun M _ hM xs _ ↦ ?_⟩
          rw [realize_func_add, ← hM.a5, heq M hM xs]
          by_cases h0 : r.1.1.realize (fun r ↦ Sum.elim Empty.elim (@xs r)) = triZeroVal M
          · simp only [h0, ↓reduceIte]
            exact (realize_triAdd (fun r ↦ Sum.elim Empty.elim (@xs r)) (ts 0) r.1.2.1).symm
          · simp only [h0, ↓reduceIte]
            exact (realize_triAdd (fun r ↦ Sum.elim Empty.elim (@xs r)) (ts 0) r.1.2.2).symm
        · let r := ih 0
          refine ⟨(r.1.1, triAdd r.1.2.1 (ts 1), triAdd r.1.2.2 (ts 1)), fun h ↦ ?_⟩
          rw [predCountTerm_add] at h
          have h0 : 0 < predCountTerm (ts 0) := by omega
          obtain ⟨hw, hu₀, hu₁, heq⟩ := r.2 h0
          refine ⟨by simp; omega, by simp; omega, by simp; omega, fun M _ hM xs _ ↦ ?_⟩
          rw [realize_func_add, hM.b2, ← hM.a5, heq M hM xs]
          by_cases h0z : r.1.1.realize (fun r ↦ Sum.elim Empty.elim (@xs r)) = triZeroVal M
          · simp only [h0z, ↓reduceIte]
            rw [hM.b2, realize_triAdd]
          · simp only [h0z, ↓reduceIte]
            rw [hM.b2, realize_triAdd])
    t

private lemma pushSuccOverPred {Γ : List Unit}
    (t : LTri.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) ()) (ht : 0 < predCountTerm t) :
    ∃ (w u₀ u₁ : LTri.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) ()),
      predCountTerm w < predCountTerm t ∧
      predCountTerm u₀ < predCountTerm t ∧
      predCountTerm u₁ < predCountTerm t ∧
      ∀ (M : Unit → Type u) [LTri.MSStructure M], IsTTriIModel M →
        ∀ (xs : ∀ ⦃s⦄, BVar Γ s → M s),
          ∀ [Decidable (w.realize (fun r ↦ Sum.elim Empty.elim (@xs r)) = triZeroVal M)],
            triSuccVal M (t.realize (fun r ↦ Sum.elim Empty.elim (@xs r))) =
              if w.realize (fun r ↦ Sum.elim Empty.elim (@xs r)) = triZeroVal M then
                u₀.realize (fun r ↦ Sum.elim Empty.elim (@xs r))
              else
                u₁.realize (fun r ↦ Sum.elim Empty.elim (@xs r)) := by
  let r := pushSuccOverPredAux.{u} t
  obtain ⟨hw, hu₀, hu₁, heq⟩ := r.2 ht
  exact ⟨r.1.1, r.1.2.1, r.1.2.2, hw, hu₀, hu₁, heq⟩

private lemma isQF_caseSplit {Γ : List Unit} {w f₀ f₁ : TriOpenFormula Γ}
    (hw : w.IsQF) (h0 : f₀.IsQF) (h1 : f₁.IsQF) :
    ((w ⊓ f₀) ⊔ (∼w ⊓ f₁)).IsQF := by
  simp only [MSBoundedFormula.isQF_iff, MSBoundedFormula.isQFBool_sup,
    MSBoundedFormula.isQFBool_inf, MSBoundedFormula.isQFBool_not, Bool.and_eq_true] at *
  exact ⟨⟨hw, h0⟩, ⟨hw, h1⟩⟩

private lemma elimPredEqual {Γ : List Unit} :
    ∀ (k : ℕ) (t₁ t₂ : LTri.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) ()),
      predCountTerm t₁ + predCountTerm t₂ ≤ k →
      ∃ ψ : TriOpenFormula Γ, IsSimpleFormula ψ = true ∧ ψ.IsQF ∧
        ∀ (M : Unit → Type u) [LTri.MSStructure M], IsTTriIModel M →
          ∀ (xs : ∀ ⦃s⦄, BVar Γ s → M s),
            ψ.Realize (fun _ ↦ Empty.elim) xs ↔
              t₁.realize (fun r ↦ Sum.elim Empty.elim (@xs r)) =
                t₂.realize (fun r ↦ Sum.elim Empty.elim (@xs r))
  | 0, t₁, t₂, hk => by
    have hs1 : IsSimpleTerm t₁ = true := (predCountTerm_eq_zero_iff _).mp (by omega)
    have hs2 : IsSimpleTerm t₂ = true := (predCountTerm_eq_zero_iff _).mp (by omega)
    exact ⟨.equal t₁ t₂, by simp [hs1, hs2], rfl, fun _ _ _ _ ↦ Iff.rfl⟩
  | k + 1, t₁, t₂, hk => by
    classical
    by_cases hsum : predCountTerm t₁ + predCountTerm t₂ = 0
    · exact elimPredEqual 0 t₁ t₂ (by omega)
    · by_cases h1 : 0 < predCountTerm t₁
      · obtain ⟨w, u₀, u₁, hw, hu₀, hu₁, heq⟩ := pushSuccOverPred.{u} t₁ h1
        obtain ⟨ψw, hsw, hqfw, hrealw⟩ := elimPredEqual k w triZero (by simp; omega)
        obtain ⟨ψ₀, hs₀, hqf₀, hreal₀⟩ := elimPredEqual k u₀ (triSucc t₂) (by simp; omega)
        obtain ⟨ψ₁, hs₁, hqf₁, hreal₁⟩ := elimPredEqual k u₁ (triSucc t₂) (by simp; omega)
        refine ⟨(ψw ⊓ ψ₀) ⊔ (∼ψw ⊓ ψ₁), ?_, isQF_caseSplit hqfw hqf₀ hqf₁, fun M _ hM xs ↦ ?_⟩
        · simp [hsw, hs₀, hs₁]
        · simp only [MSBoundedFormula.realize_sup, MSBoundedFormula.realize_inf,
            MSBoundedFormula.realize_not, hrealw M hM xs, hreal₀ M hM xs, hreal₁ M hM xs,
            realize_triZero, realize_triSucc]
          have hsucc : t₁.realize (fun r ↦ Sum.elim Empty.elim (@xs r)) =
              t₂.realize (fun r ↦ Sum.elim Empty.elim (@xs r)) ↔
              triSuccVal M (t₁.realize (fun r ↦ Sum.elim Empty.elim (@xs r))) =
                triSuccVal M (t₂.realize (fun r ↦ Sum.elim Empty.elim (@xs r))) :=
            ⟨congrArg _, fun h ↦ by
              have hp := congrArg (triPredVal M) h
              rwa [hM.a3, hM.a3] at hp⟩
          rw [hsucc, heq M hM xs]
          by_cases h0 : w.realize (fun r ↦ Sum.elim Empty.elim (@xs r)) = triZeroVal M <;>
            simp [h0]
      · have h2 : 0 < predCountTerm t₂ := by omega
        obtain ⟨w, u₀, u₁, hw, hu₀, hu₁, heq⟩ := pushSuccOverPred.{u} t₂ h2
        obtain ⟨ψw, hsw, hqfw, hrealw⟩ := elimPredEqual k w triZero (by simp; omega)
        obtain ⟨ψ₀, hs₀, hqf₀, hreal₀⟩ := elimPredEqual k (triSucc t₁) u₀ (by simp; omega)
        obtain ⟨ψ₁, hs₁, hqf₁, hreal₁⟩ := elimPredEqual k (triSucc t₁) u₁ (by simp; omega)
        refine ⟨(ψw ⊓ ψ₀) ⊔ (∼ψw ⊓ ψ₁), ?_, isQF_caseSplit hqfw hqf₀ hqf₁, fun M _ hM xs ↦ ?_⟩
        · simp [hsw, hs₀, hs₁]
        · simp only [MSBoundedFormula.realize_sup, MSBoundedFormula.realize_inf,
            MSBoundedFormula.realize_not, hrealw M hM xs, hreal₀ M hM xs, hreal₁ M hM xs,
            realize_triZero, realize_triSucc]
          have hsucc : t₁.realize (fun r ↦ Sum.elim Empty.elim (@xs r)) =
              t₂.realize (fun r ↦ Sum.elim Empty.elim (@xs r)) ↔
              triSuccVal M (t₁.realize (fun r ↦ Sum.elim Empty.elim (@xs r))) =
                triSuccVal M (t₂.realize (fun r ↦ Sum.elim Empty.elim (@xs r))) :=
            ⟨congrArg _, fun h ↦ by
              have hp := congrArg (triPredVal M) h
              rwa [hM.a3, hM.a3] at hp⟩
          rw [hsucc, heq M hM xs]
          by_cases h0 : w.realize (fun r ↦ Sum.elim Empty.elim (@xs r)) = triZeroVal M <;>
            simp [h0]

private lemma elimPredTriRight {Γ : List Unit} :
    ∀ (k : ℕ) (t₁ t₂ : LTri.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) ()),
      IsSimpleTerm t₁ = true → predCountTerm t₂ ≤ k →
      ∃ ψ : TriOpenFormula Γ, IsSimpleFormula ψ = true ∧ ψ.IsQF ∧
        ∀ (M : Unit → Type u) [LTri.MSStructure M], IsTTriIModel M →
          ∀ (xs : ∀ ⦃s⦄, BVar Γ s → M s),
            ψ.Realize (fun _ ↦ Empty.elim) xs ↔
              triRelVal M (t₁.realize (fun r ↦ Sum.elim Empty.elim (@xs r)))
                (t₂.realize (fun r ↦ Sum.elim Empty.elim (@xs r)))
  | 0, t₁, t₂, hs1, hk => by
    have hs2 : IsSimpleTerm t₂ = true := (predCountTerm_eq_zero_iff _).mp (by omega)
    refine ⟨triRel (Γ := Γ) t₁ t₂, ?_, ?_, fun M _ _ xs ↦ by rw [realize_triRel]⟩
    · rw [isSimpleFormula_triRel, hs1, hs2]; rfl
    · rw [triRel]; rfl
  | k + 1, t₁, t₂, hs1, hk => by
    classical
    by_cases h2 : predCountTerm t₂ = 0
    · exact elimPredTriRight 0 t₁ t₂ hs1 (by omega)
    · have h1zero : predCountTerm t₁ = 0 := (predCountTerm_eq_zero_iff _).mpr hs1
      have hpos : 0 < predCountTerm (triAdd t₁ t₂) := by simp; omega
      obtain ⟨w, u₀, u₁, hw, hu₀, hu₁, heq⟩ := pushSuccOverPred.{u} (triAdd t₁ t₂) hpos
      have hsSucc : IsSimpleTerm (triSucc t₁) = true := by simpa
      obtain ⟨ψw, hsw, hqfw, hrealw⟩ := elimPredEqual.{u} k w triZero (by simp at hw ⊢; omega)
      obtain ⟨ψ₀, hs₀, hqf₀, hreal₀⟩ :=
        elimPredTriRight k (triSucc t₁) u₀ hsSucc (by simp at hu₀; omega)
      obtain ⟨ψ₁, hs₁, hqf₁, hreal₁⟩ :=
        elimPredTriRight k (triSucc t₁) u₁ hsSucc (by simp at hu₁; omega)
      refine ⟨(ψw ⊓ ψ₀) ⊔ (∼ψw ⊓ ψ₁), ?_, isQF_caseSplit hqfw hqf₀ hqf₁, fun M _ hM xs ↦ ?_⟩
      · simp [hsw, hs₀, hs₁]
      · simp only [MSBoundedFormula.realize_sup, MSBoundedFormula.realize_inf,
          MSBoundedFormula.realize_not, hrealw M hM xs, hreal₀ M hM xs, hreal₁ M hM xs,
          realize_triZero, realize_triSucc]
        have hrel : triRelVal M (t₁.realize (fun r ↦ Sum.elim Empty.elim (@xs r)))
            (t₂.realize (fun r ↦ Sum.elim Empty.elim (@xs r))) ↔
            triRelVal M (triSuccVal M (t₁.realize (fun r ↦ Sum.elim Empty.elim (@xs r))))
              (triSuccVal M ((triAdd t₁ t₂).realize (fun r ↦ Sum.elim Empty.elim (@xs r)))) := by
          rw [realize_triAdd]
          have hadd : triSuccVal M (triAddVal M
              (t₁.realize (fun r ↦ Sum.elim Empty.elim (@xs r)))
              (t₂.realize (fun r ↦ Sum.elim Empty.elim (@xs r)))) =
            triAddVal M (triSuccVal M (t₁.realize (fun r ↦ Sum.elim Empty.elim (@xs r))))
              (t₂.realize (fun r ↦ Sum.elim Empty.elim (@xs r))) := by
            rw [hM.b2, ← hM.a5, hM.b2]
          rw [hadd]
          exact ⟨hM.a7 _ _, hM.a8 _ _⟩
        rw [hrel, heq M hM xs]
        by_cases h0 : w.realize (fun r ↦ Sum.elim Empty.elim (@xs r)) = triZeroVal M <;>
          simp [h0]

private lemma elimPredTri {Γ : List Unit} :
    ∀ (k : ℕ) (t₁ t₂ : LTri.MSTerm (fun r ↦ Empty ⊕ BVar Γ r) ()),
      predCountTerm t₁ ≤ k →
      ∃ ψ : TriOpenFormula Γ, IsSimpleFormula ψ = true ∧ ψ.IsQF ∧
        ∀ (M : Unit → Type u) [LTri.MSStructure M], IsTTriIModel M →
          ∀ (xs : ∀ ⦃s⦄, BVar Γ s → M s),
            ψ.Realize (fun _ ↦ Empty.elim) xs ↔
              triRelVal M (t₁.realize (fun r ↦ Sum.elim Empty.elim (@xs r)))
                (t₂.realize (fun r ↦ Sum.elim Empty.elim (@xs r)))
  | 0, t₁, t₂, hk =>
    elimPredTriRight (predCountTerm t₂) t₁ t₂
      ((predCountTerm_eq_zero_iff _).mp (by omega)) (le_refl _)
  | k + 1, t₁, t₂, hk => by
    classical
    by_cases h1 : predCountTerm t₁ = 0
    · exact elimPredTri 0 t₁ t₂ (by omega)
    · obtain ⟨w, u₀, u₁, hw, hu₀, hu₁, heq⟩ := pushSuccOverPred.{u} t₁ (Nat.pos_of_ne_zero h1)
      obtain ⟨ψw, hsw, hqfw, hrealw⟩ := elimPredEqual.{u} k w triZero (by simp; omega)
      obtain ⟨ψ₀, hs₀, hqf₀, hreal₀⟩ := elimPredTri k u₀ (triAdd u₀ t₂) (by omega)
      obtain ⟨ψ₁, hs₁, hqf₁, hreal₁⟩ := elimPredTri k u₁ (triAdd u₁ t₂) (by omega)
      refine ⟨(ψw ⊓ ψ₀) ⊔ (∼ψw ⊓ ψ₁), ?_, isQF_caseSplit hqfw hqf₀ hqf₁, fun M _ hM xs ↦ ?_⟩
      · simp [hsw, hs₀, hs₁]
      · simp only [MSBoundedFormula.realize_sup, MSBoundedFormula.realize_inf,
          MSBoundedFormula.realize_not, hrealw M hM xs, hreal₀ M hM xs, hreal₁ M hM xs,
          realize_triZero, realize_triAdd]
        have hrel : triRelVal M (t₁.realize (fun r ↦ Sum.elim Empty.elim (@xs r)))
            (t₂.realize (fun r ↦ Sum.elim Empty.elim (@xs r))) ↔
            triRelVal M (triSuccVal M (t₁.realize (fun r ↦ Sum.elim Empty.elim (@xs r))))
              (triAddVal M (triSuccVal M (t₁.realize (fun r ↦ Sum.elim Empty.elim (@xs r))))
                (t₂.realize (fun r ↦ Sum.elim Empty.elim (@xs r)))) :=
          ⟨hM.a7 _ _, hM.a8 _ _⟩
        rw [hrel, heq M hM xs]
        by_cases h0 : w.realize (fun r ↦ Sum.elim Empty.elim (@xs r)) = triZeroVal M <;>
          simp [h0]

/-- Bounded-formula predecessor elimination: every `L_▷`-formula `φ` in closed-free context `Γ`
is equivalent across all `T_▷^I`-models (in universe `u`) to a simple formula `ψ`, preserving
quantifier-freeness (`Proposition 3.6`). -/
theorem exists_simpleOpenFormula_equiv {Γ : List Unit}
    (φ : LTri.MSBoundedFormula (fun _ ↦ Empty) Γ) :
    ∃ ψ : LTri.MSBoundedFormula (fun _ ↦ Empty) Γ,
      IsSimpleFormula ψ = true ∧ (φ.IsQF → ψ.IsQF) ∧
      ∀ (M : Unit → Type u) [LTri.MSStructure M], IsTTriIModel M →
        ∀ (xs : ∀ ⦃s⦄, BVar Γ s → M s),
          ψ.Realize (fun _ ↦ Empty.elim) xs ↔ φ.Realize (fun _ ↦ Empty.elim) xs := by
  induction φ with
  | falsum => exact ⟨.falsum, rfl, fun _ ↦ MSBoundedFormula.isQF_iff.mpr rfl, fun _ _ _ _ ↦ Iff.rfl⟩
  | @equal Γ s t₁ t₂ =>
    cases s
    obtain ⟨ψ, hs, hqf, hreal⟩ :=
      elimPredEqual.{u} (predCountTerm t₁ + predCountTerm t₂) t₁ t₂ (le_refl _)
    refine ⟨ψ, hs, fun _ ↦ hqf, fun M _ hM xs ↦ ?_⟩
    simp only [MSBoundedFormula.realize_equal, hreal M hM xs]
  | @rel Γ n σ R ts =>
    cases R with
    | tri =>
      have hσ : σ = fun _ ↦ () := funext fun _ ↦ rfl
      subst hσ
      obtain ⟨ψ, hs, hqf, hreal⟩ :=
        elimPredTri.{u} (predCountTerm (ts 0)) (ts 0) (ts 1) (le_refl _)
      refine ⟨ψ, hs, fun _ ↦ hqf, fun M _ hM xs ↦ ?_⟩
      have hts : (MSBoundedFormula.rel (L := LTri) TriRel.tri ts).Realize
          (fun _ ↦ Empty.elim) xs ↔
          triRelVal M ((ts 0).realize (fun r ↦ Sum.elim Empty.elim (@xs r)))
            ((ts 1).realize (fun r ↦ Sum.elim Empty.elim (@xs r))) := by
        rw [MSBoundedFormula.realize_rel, triRelVal]
        refine iff_of_eq (congrArg (· ∈ MSStructure.relMap (L := LTri) TriRel.tri) ?_)
        funext i; fin_cases i <;> rfl
      rw [hts, hreal M hM xs]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨ψ₁, hs₁, hqf₁, hreal₁⟩ := ih₁
    obtain ⟨ψ₂, hs₂, hqf₂, hreal₂⟩ := ih₂
    refine ⟨ψ₁ ⟹ ψ₂, by simp [hs₁, hs₂], fun hImp ↦ ?_, fun M _ hM xs ↦ ?_⟩
    · simp only [MSBoundedFormula.isQF_iff, MSBoundedFormula.isQFBool_imp,
        Bool.and_eq_true] at hImp ⊢
      exact ⟨hqf₁ hImp.1, hqf₂ hImp.2⟩
    · simp only [MSBoundedFormula.realize_imp, hreal₁ M hM xs, hreal₂ M hM xs]
  | all s θ ih =>
    obtain ⟨ψ, hs, _, hreal⟩ := ih
    refine ⟨ψ.all s, hs, fun hAll ↦ absurd hAll (MSBoundedFormula.not_all_isQF _ _),
      fun M _ hM xs ↦ ?_⟩
    simp only [MSBoundedFormula.realize_all]
    exact forall_congr' fun a ↦ hreal M hM (BVar.cons a xs)

/-- **Proposition 3.6**:
for every `L_▷`-sentence `φ`, there exists a simple `L_▷`-sentence `ψ` such that
`T_▷^I ⊢ φ ↔ ψ`. -/
theorem exists_simpleFormula_equiv (φ : LTri.MSSentence) :
    ∃ ψ : LTri.MSSentence, IsSimpleFormula ψ = true ∧
      MSTheory.MSProves theoryTTriI (φ ⇔ ψ) := by
  obtain ⟨ψ, hs, _, hreal⟩ := exists_simpleOpenFormula_equiv.{0} φ
  refine ⟨ψ, hs, ?_⟩
  rw [msProves_iff_modelsNonempty, modelsNonempty_iff]
  intro M _ _ hM v xs
  have hTTriI : IsTTriIModel M :=
    (isTTriIModel_iff_models_theoryTTriI (M := M)).mpr hM
  have hv : v = fun _ ↦ Empty.elim := funext fun _ ↦ funext fun e ↦ Empty.elim e
  rw [BVar.eq_elimNil xs, hv]
  simp only [MSBoundedFormula.realize_iff]
  exact (hreal M hTTriI BVar.elimNil).symm

end Papers.arxiv_1910_03917
