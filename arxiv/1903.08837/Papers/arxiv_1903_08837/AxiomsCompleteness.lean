module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Bezhanishvili, Jim de Groot, Yde
   Venema, "Coalgebraic Geometric Logic: Basic Theory", arXiv:1903.08837,
   https://arxiv.org/abs/1903.08837, DOI: https://doi.org/10.46298/LMCS-18(4:10)2022. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_08837.Defs
public import PaperLib.Order.Frame.GeneratorPresentation
public import Mathlib.CategoryTheory.Adjunction.Reflective

import all Papers.arxiv_1903_08837.Defs

/-!
# Axioms, Soundness, and Completeness for Coalgebraic Geometric Logic

Formalizes Section 5 (`sec:ax`, `L1727-2162`: §5.1 `L1751-1957`, §5.2 `L1958-2162`) of
`cgl-lmcs-revision1.tex` (`arXiv:1903.08837v7`): one-step formulas and axiomatic frame
endofunctors `axFunctor`, axiom soundness `IsSoundAx`, `ComplexAlgebra`, `GMLDerivation` with
congruence, `OneStepSystem.ProvesScottCont`, `coherentNormalForm`, `LindenbaumFrame`,
`algInterp_eq_eval`, `prop_comp4`, the Coreflective Lemma, and `thm_cor_com`.

## Main definitions

- `OneStepFormula`, `OneStepRule`, `OneStepSystem`, `axRel`, `AxFrame`, `axFunctor` (`def:ax-fun`)
- `IsSoundAx`, `opnFunctor`, `rhoApp`, `soundNatTrans`, `ComplexAlgebra` (`def:sound`)
- `GMLDerivation`, `algEval`, `OneStepSystem.ProvesScottCont`, `LindenbaumFrame`, `toLindenbaum`,
  `lindenbaumAlg`, `IsInitialGMLInterp`, `algInterp`

## Main results

- `GMLDerivation.sound`, `algInterp_eq_eval`, `coherentNormalForm`, `lem_vdash_init`,
  `lindenbaum_universal`, `lindenbaum_isInitial`
- `erratum_lem_init_empty_ax_no_initial`, `erratum_lindenbaum_nonempty_not_initial`
- `prop_comp4`, `prop_comp4_lindenbaum`, `coreflective_algebra_lift`, `thm_cor_com_of_initial`,
  `thm_cor_com`

## Source correspondence

- `cgl-lmcs-revision1.tex` (`arXiv:1903.08837v7`, `L1727-2162`):
  - `eq:rule` (`L1772-1774`), `def:ax-fun` (`L1795-1807`), `def:sound` (`L1809-1819`),
    `asm:ax` (`L1875-1882`), congruence (`L1888-1893`), `lem:init` (`L1914-1916`),
    `lem:vdash-init` (`L1920-1923`), `ComplexAlgebra` & `eq:int-alg-coalg` (`L1932-1942`)
  - `prop:comp4` (`L1981-2007`), Coreflective Lemma (`L2056-2097`), `thm:cor-com` (`L2104-2135`)

## Formalization notes

- `asm:ax` (`L1875-1882`) and `lem:init` (`L1914-1916`) omit boundedness/Scott-continuity and
  emptiness of `Φ`. Without Scott-continuity, `Endofunctor.Algebra (axFunctor Λ Ax)` need not have
  an initial object (`erratum_lem_init_empty_ax_no_initial`); for nonempty `Φ`, `lindenbaumAlg` is
  free rather than initial (`erratum_lindenbaum_nonempty_not_initial`). Both `Ax.ProvesScottCont`
  and `[IsEmpty Ψ]` are explicit in `lindenbaum_isInitial` (matching `Φ = ∅` at `L1739-1743`,
  `L2027-2035` used in `algInterp_eq_eval`, `prop_comp4`, and `thm_cor_com`).
- In `thm:cor-com` (`L2104-2135`), Lean makes explicit the spatiality and duality hypotheses
  (`D`, `U_D`, `E`, `isoOpn`), the restriction `T_D` (`isoT`), and invertibility of `ρ` on
  `U_D.obj Y` (`hρ`), rather than an abstract duality unrelated to `ρ`.

## References

- Nick Bezhanishvili, Jim de Groot, Yde Venema, *Coalgebraic Geometric Logic: Basic Theory*,
  `arXiv:1903.08837v7`, LMCS 18(4:10), 2022, DOI: `10.46298/LMCS-18(4:10)2022`.
- J. Adámek, H. Herrlich, G. E. Strecker, *Abstract and Concrete Categories*, Wiley, 1990.
-/

public section

namespace Papers.arxiv_1903_08837

open CategoryTheory Order TopologicalSpace

universe u u' v' u_Φ u_Ψ w v v_ax u_r u_D v_D v_gml

/-! ### Zero-step substitution, one-step formulas, rules, and axiomatic endofunctors -/

section OneStep

/-- Embed a zero-step formula `GL Φ` into `GML Φ Op arity`. -/
@[expose] def GL.toGML {Φ : Type u_Φ} {Op : Type w} {arity : Op → ℕ} :
    GL.{u_Φ, v} Φ → GML.{u_Φ, w, v} Φ Op arity
  | .top => .top
  | .var p => .var p
  | .and a b => .and a.toGML b.toGML
  | .or f => .or fun i ↦ (f i).toGML

/-- Substitute `GML` formulas for propositional metavariables in a `GL` formula. -/
@[expose] def GL.subst {Φ : Type u_Φ} {Ψ : Type u_Ψ} {Op : Type w} {arity : Op → ℕ}
    (σ : Φ → GML.{u_Ψ, w, max v v_ax} Ψ Op arity) :
    GL.{u_Φ, v_ax} Φ → GML.{u_Ψ, w, max v v_ax} Ψ Op arity
  | .top => .top
  | .var p => σ p
  | .and a b => .and (a.subst σ) (b.subst σ)
  | .or f => .or fun i : ULift.{v} _ ↦ (f i.down).subst σ

/-- A frame homomorphism commutes with `GL.eval`. -/
theorem GL.eval_map {Φ : Type u_Φ} {F : Type u'} {M : Type v'} [Order.Frame F] [Order.Frame M]
    (f : FrameHom F M) (val : Φ → F) (a : GL.{u_Φ, v_ax} Φ) :
    a.eval (f ∘ val) = f (a.eval val) := by
  induction a with
  | top => simp
  | var _ => rfl
  | and _ _ iha ihb => simp [iha, ihb]
  | or _ ih => simp only [GL.eval_or, map_iSup]; exact iSup_congr fun i ↦ ih i

/-- One-step formulas over propositional metavariables `Φ` and modal signature `(Op, arity)`. -/
inductive OneStepFormula (Φ : Type u_Φ) (Op : Type w) (arity : Op → ℕ) :
    Type (max u_Φ w (v + 1)) where
  | top : OneStepFormula Φ Op arity
  | and : OneStepFormula Φ Op arity → OneStepFormula Φ Op arity → OneStepFormula Φ Op arity
  | or {ι : Type v} : (ι → OneStepFormula Φ Op arity) → OneStepFormula Φ Op arity
  | mod (op : Op) : (Fin (arity op) → GL.{u_Φ, v} Φ) → OneStepFormula Φ Op arity

namespace OneStepFormula

section Ops
variable {Φ : Type u_Φ} {Op : Type w} {arity : Op → ℕ}

/-- Bottom one-step formula `⊥ := ⋁ ∅`. -/
@[expose] def bot : OneStepFormula.{u_Φ, w, v} Φ Op arity := .or (ι := PEmpty.{v + 1}) PEmpty.elim

/-- Binary disjunction of one-step formulas. -/
@[expose] def sup (α β : OneStepFormula.{u_Φ, w, v} Φ Op arity) :
    OneStepFormula.{u_Φ, w, v} Φ Op arity :=
  .or fun b : ULift.{v} Bool ↦ if b.down then α else β

/-- Embed a one-step formula into `GML`. -/
@[expose] def toGML : OneStepFormula.{u_Φ, w, v} Φ Op arity → GML.{u_Φ, w, v} Φ Op arity
  | .top => .top
  | .and α β => .and α.toGML β.toGML
  | .or f => .or fun i ↦ (f i).toGML
  | .mod op args => .mod op fun i ↦ (args i).toGML

end Ops

/-- Substitute `GML` formulas for metavariables in a one-step formula. -/
@[expose] def subst {Φ : Type u_Φ} {Op : Type w} {arity : Op → ℕ} {Ψ : Type u_Ψ}
    (σ : Φ → GML.{u_Ψ, w, max v v_ax} Ψ Op arity) :
    OneStepFormula.{u_Φ, w, v_ax} Φ Op arity → GML.{u_Ψ, w, max v v_ax} Ψ Op arity
  | .top => .top
  | .and α β => .and (α.subst σ) (β.subst σ)
  | .or f => .or fun i : ULift.{v} _ ↦ (f i.down).subst σ
  | .mod op args => .mod op fun i ↦ (args i).subst σ

section Eval
variable {Φ : Type u_Φ} {Op : Type w} {arity : Op → ℕ} {F : Type u'} {M : Type v'}
  [Order.Frame F] [Order.Frame M]

/-- Evaluate a one-step formula in a frame `M` using `val : Φ → F` and generator map `m`. -/
@[expose] def eval (val : Φ → F) (m : (Σ op : Op, Fin (arity op) → F) → M) :
    OneStepFormula.{u_Φ, w, v_ax} Φ Op arity → M
  | .top => ⊤
  | .and α β => α.eval val m ⊓ β.eval val m
  | .or f => ⨆ i, (f i).eval val m
  | .mod op args => m ⟨op, fun i ↦ (args i).eval val⟩

@[simp] theorem eval_top (val : Φ → F) (m : (Σ op : Op, Fin (arity op) → F) → M) :
    (OneStepFormula.top : OneStepFormula.{u_Φ, w, v_ax} Φ Op arity).eval val m = ⊤ := rfl
@[simp] theorem eval_and (val : Φ → F) (m : (Σ op : Op, Fin (arity op) → F) → M)
    (α β : OneStepFormula.{u_Φ, w, v_ax} Φ Op arity) :
    (α.and β).eval val m = α.eval val m ⊓ β.eval val m := rfl
@[simp] theorem eval_or (val : Φ → F) (m : (Σ op : Op, Fin (arity op) → F) → M) {ι : Type v_ax}
    (f : ι → OneStepFormula.{u_Φ, w, v_ax} Φ Op arity) :
    (OneStepFormula.or f).eval val m = ⨆ i, (f i).eval val m := rfl
@[simp] theorem eval_bot (val : Φ → F) (m : (Σ op : Op, Fin (arity op) → F) → M) :
    (OneStepFormula.bot : OneStepFormula.{u_Φ, w, v_ax} Φ Op arity).eval val m = ⊥ := by
  change (OneStepFormula.or (ι := PEmpty.{v_ax + 1}) PEmpty.elim).eval val m = ⊥
  rw [eval_or]; exact iSup_eq_bot.mpr fun i ↦ i.elim
@[simp] theorem eval_mod (val : Φ → F) (m : (Σ op : Op, Fin (arity op) → F) → M) (op : Op)
    (args : Fin (arity op) → GL.{u_Φ, v_ax} Φ) :
    (OneStepFormula.mod op args).eval val m = m ⟨op, fun i ↦ (args i).eval val⟩ := rfl

/-- Evaluate a one-step formula into the free frame `FreeGenFrame (Σ op, Fin (arity op) → F)`. -/
@[expose] def evalFree (val : Φ → F) :
    OneStepFormula.{u_Φ, w, v_ax} Φ Op arity → FreeGenFrame (Σ op : Op, Fin (arity op) → F) :=
  eval val FreeGenFrame.of

theorem evalFree_def (val : Φ → F) :
    (evalFree val :
      OneStepFormula.{u_Φ, w, v_ax} Φ Op arity → FreeGenFrame (Σ op : Op, Fin (arity op) → F)) =
      eval val FreeGenFrame.of := rfl

@[simp] theorem lift_evalFree (val : Φ → F) (m : (Σ op : Op, Fin (arity op) → F) → M)
    (α : OneStepFormula.{u_Φ, w, v_ax} Φ Op arity) :
    FreeGenFrame.lift m (α.evalFree val) = α.eval val m := by
  rw [evalFree_def]
  induction α with
  | top => simp
  | and _ _ iha ihb => simp [iha, ihb]
  | or _ ih => simp only [eval_or, map_iSup]; exact iSup_congr fun i ↦ ih i
  | mod _ _ => simp

/-- Functoriality of one-step evaluation along a frame homomorphism `f : FrameHom F F'`. -/
theorem eval_comp_frameHom {F' : Type u_D} [Order.Frame F'] (f : FrameHom F F')
    (val : Φ → F) (m : (Σ op : Op, Fin (arity op) → F') → M)
    (α : OneStepFormula.{u_Φ, w, v_ax} Φ Op arity) :
    α.eval (f ∘ val) m = α.eval val (fun g ↦ m ⟨g.1, f ∘ g.2⟩) := by
  induction α with
  | top => simp
  | and _ _ iha ihb => simp [iha, ihb]
  | or _ ih => simp only [eval_or]; exact iSup_congr fun i ↦ ih i
  | mod _ args => simp only [eval_mod]; congr 2; ext i; exact GL.eval_map f val (args i)

end Eval

end OneStepFormula

/-- A one-step rule `(premises, concl)` with zero-step premises and one-step conclusion. -/
structure OneStepRule (Φ : Type u_Φ) (Op : Type w) (arity : Op → ℕ) :
    Type (max u_Φ w (v + 1)) where
  /-- Zero-step premises `a_i ≤ b_i`. -/
  premises : Set (GL.{u_Φ, v} Φ × GL.{u_Φ, v} Φ)
  /-- One-step conclusion pair `(α, β)`. -/
  concl : OneStepFormula.{u_Φ, w, v} Φ Op arity × OneStepFormula.{u_Φ, w, v} Φ Op arity

/-- A one-step axiomatization over modal signature `(Op, arity)`. -/
structure OneStepSystem (Op : Type w) (arity : Op → ℕ) :
    Type (max (u_Φ + 1) w (v + 1) (u_r + 1)) where
  /-- Type of metavariables used in rules. -/
  Phi : Type u_Φ
  /-- Index type of rules. -/
  Rule : Type u_r
  /-- Rule assigned to each index. -/
  rule : Rule → OneStepRule.{u_Φ, w, v} Phi Op arity

/-- Presentation relations on `FreeGenFrame (Σ op, Fin (arity op) → F)` induced by `Ax`. -/
def axRel {Op : Type w} {arity : Op → ℕ} (Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity)
    (F : Type u') [Order.Frame F] :
    Set (FreeGenFrame (Σ op : Op, Fin (arity op) → F) ×
      FreeGenFrame (Σ op : Op, Fin (arity op) → F)) :=
  { q | ∃ (r : Ax.Rule) (val : Ax.Phi → F),
    (∀ p ∈ (Ax.rule r).premises, p.1.eval val ≤ p.2.eval val) ∧
    q = GenPresentedFrame.relOfLE
      ((Ax.rule r).concl.1.evalFree val) ((Ax.rule r).concl.2.evalFree val) }

theorem axRel_forall_iff {Op : Type w} {arity : Op → ℕ}
    (Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity) {F : Type u'} {M : Type v'}
    [Order.Frame F] [Order.Frame M] (m : (Σ op : Op, Fin (arity op) → F) → M) :
    (∀ q ∈ axRel Ax F, FreeGenFrame.lift m q.1 = FreeGenFrame.lift m q.2) ↔
      ∀ (r : Ax.Rule) (val : Ax.Phi → F),
        (∀ p ∈ (Ax.rule r).premises, p.1.eval val ≤ p.2.eval val) →
        (Ax.rule r).concl.1.eval val m ≤ (Ax.rule r).concl.2.eval val m :=
  ⟨fun h r val hp ↦ by
    simpa [GenPresentedFrame.relOfLE_eq_iff, OneStepFormula.lift_evalFree] using h _ ⟨r, val, hp,
      rfl⟩,
   fun h _ ⟨r, val, hp, hq⟩ ↦ by
    simpa [hq, GenPresentedFrame.relOfLE_eq_iff, OneStepFormula.lift_evalFree] using h r val hp⟩

/-- The frame `L_(Λ, Ax)(F) := Fr(Λ(F)) / axRel(Ax, F)`. -/
@[expose] def AxFrame (Op : Type w) (arity : Op → ℕ)
    (Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity) (F : Type u') [Order.Frame F] :
    Type (max w u') :=
  GenPresentedFrame (Σ op : Op, Fin (arity op) → F) (axRel Ax F)

theorem axFrame_def (Op : Type w) (arity : Op → ℕ)
    (Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity) (F : Type u') [Order.Frame F] :
    AxFrame Op arity Ax F = GenPresentedFrame (Σ op : Op, Fin (arity op) → F) (axRel Ax F) := rfl

noncomputable instance instOrderFrameAxFrame {Op : Type w} {arity : Op → ℕ}
    (Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity) (F : Type u') [Order.Frame F] :
    Order.Frame (AxFrame Op arity Ax F) :=
  inferInstanceAs (Order.Frame (GenPresentedFrame (Σ op : Op, Fin (arity op) → F) (axRel Ax F)))

namespace AxFrame
variable {Op : Type w} {arity : Op → ℕ} (Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity)

/-- Canonical generator in `AxFrame`. -/
@[expose] noncomputable def of {F : Type u'} [Order.Frame F]
    (g : Σ op : Op, Fin (arity op) → F) : AxFrame Op arity Ax F :=
  GenPresentedFrame.of (axRel Ax F) g

/-- Quotient homomorphism from the free frame into `AxFrame`. -/
@[expose] noncomputable def mkHom {F : Type u'} [Order.Frame F] :
    FrameHom (FreeGenFrame (Σ op : Op, Fin (arity op) → F)) (AxFrame Op arity Ax F) :=
  GenPresentedFrame.mkHom (axRel Ax F)

@[simp] theorem mkHom_of {F : Type u'} [Order.Frame F] (g : Σ op : Op, Fin (arity op) → F) :
    mkHom Ax (FreeGenFrame.of g) = of Ax g := rfl

/-- Universal lift out of `AxFrame` into any frame `M`. -/
noncomputable def lift {F : Type u'} {M : Type v'} [Order.Frame F] [Order.Frame M]
    (m : (Σ op : Op, Fin (arity op) → F) → M)
    (hm : ∀ (r : Ax.Rule) (val : Ax.Phi → F),
      (∀ p ∈ (Ax.rule r).premises, p.1.eval val ≤ p.2.eval val) →
      (Ax.rule r).concl.1.eval val m ≤ (Ax.rule r).concl.2.eval val m) :
    FrameHom (AxFrame Op arity Ax F) M :=
  GenPresentedFrame.lift (axRel Ax F) m ((axRel_forall_iff Ax m).mpr hm)

@[simp] theorem lift_of {F : Type u'} {M : Type v'} [Order.Frame F] [Order.Frame M]
    (m : (Σ op : Op, Fin (arity op) → F) → M) (hm) (g : Σ op : Op, Fin (arity op) → F) :
    lift Ax m hm (of Ax g) = m g :=
  GenPresentedFrame.lift_of (axRel Ax F) m ((axRel_forall_iff Ax m).mpr hm) g

theorem frameHom_ext {F : Type u'} {M : Type v'} [Order.Frame F] [Order.Frame M]
    {h₁ h₂ : FrameHom (AxFrame Op arity Ax F) M} (h : ∀ g, h₁ (of Ax g) = h₂ (of Ax g)) :
    h₁ = h₂ := GenPresentedFrame.frameHom_ext h

end AxFrame

/-- Action of a frame homomorphism `f : FrameHom F F'` on `AxFrame`. -/
noncomputable def axMap {Op : Type w} {arity : Op → ℕ}
    (Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity) {F : Type u'} {F' : Type v'}
    [Order.Frame F] [Order.Frame F'] (f : FrameHom F F') :
    FrameHom (AxFrame Op arity Ax F) (AxFrame Op arity Ax F') :=
  AxFrame.lift Ax (fun g ↦ AxFrame.of Ax ⟨g.1, f ∘ g.2⟩) fun r val hprem ↦ by
    have hprem' : ∀ p ∈ (Ax.rule r).premises, p.1.eval (f ∘ val) ≤ p.2.eval (f ∘ val) := by
      intro p hp; rw [GL.eval_map, GL.eval_map]; exact OrderHomClass.mono f (hprem p hp)
    have hle : AxFrame.mkHom Ax ((Ax.rule r).concl.1.evalFree (f ∘ val)) ≤
        AxFrame.mkHom Ax ((Ax.rule r).concl.2.evalFree (f ∘ val)) :=
      GenPresentedFrame.mkHom_le_of_relOfLE ⟨r, f ∘ val, hprem', rfl⟩
    have hcomp : ∀ α : OneStepFormula.{u_Φ, w, v_ax} Ax.Phi Op arity,
        AxFrame.mkHom Ax (α.evalFree (f ∘ val)) =
          α.eval val (fun g ↦ AxFrame.of Ax ⟨g.1, f ∘ g.2⟩) := fun α ↦ by
      have hmk : AxFrame.mkHom Ax = FreeGenFrame.lift (AxFrame.of Ax (F := F')) :=
        FreeGenFrame.frameHom_ext fun g ↦
          (AxFrame.mkHom_of Ax g).trans (FreeGenFrame.lift_of _ g).symm
      rw [hmk, OneStepFormula.lift_evalFree, OneStepFormula.eval_comp_frameHom]
    rwa [← hcomp, ← hcomp]

@[simp] theorem axMap_of {Op : Type w} {arity : Op → ℕ}
    (Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity) {F : Type u'} {F' : Type v'}
    [Order.Frame F] [Order.Frame F'] (f : FrameHom F F') (g : Σ op : Op, Fin (arity op) → F) :
    axMap Ax f (AxFrame.of Ax g) = AxFrame.of Ax ⟨g.1, f ∘ g.2⟩ := AxFrame.lift_of Ax _ _ g

/-- Axiomatic endofunctor `L_(Λ, Ax) : Frm.{max u' w} ⥤ Frm.{max u' w}`. -/
@[expose] noncomputable def axFunctor (Op : Type w) (arity : Op → ℕ)
    (Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity) :
    Frm.{max u' w} ⥤ Frm.{max u' w} where
  obj F := Frm.of (AxFrame Op arity Ax F)
  map f := Frm.ofHom (axMap Ax f.hom)
  map_id _ := by apply Frm.hom_ext; apply AxFrame.frameHom_ext; rintro ⟨o, a⟩; exact axMap_of Ax _ _
  map_comp f g := by
    apply Frm.hom_ext; apply AxFrame.frameHom_ext; rintro ⟨o, a⟩
    change axMap Ax (g.hom.comp f.hom) _ = axMap Ax g.hom (axMap Ax f.hom _)
    simp [axMap_of, Function.comp_assoc]

theorem axFunctor_obj {Op : Type w} {arity : Op → ℕ}
    (Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity) (F : Frm.{max u' w}) :
    (axFunctor.{u', u_Φ, w, v_ax, u_r} Op arity Ax).obj F = Frm.of (AxFrame Op arity Ax F) := rfl

theorem axFunctor_map {Op : Type w} {arity : Op → ℕ}
    (Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity) {F F' : Frm.{max u' w}} (f : F ⟶ F') :
    (axFunctor.{u', u_Φ, w, v_ax, u_r} Op arity Ax).map f = Frm.ofHom (axMap Ax f.hom) := rfl

end OneStep

/-! ### Soundness of axioms and complex algebras -/

section Soundness

/-- Contravariant open-sets functor `Cᵒᵖ ⥤ Frm` induced by `U_Top : C ⥤ TopCat.{u}`. -/
@[expose] def opnFunctor {C : Type u'} [Category.{v'} C] (U_Top : C ⥤ TopCat.{u}) :
    Cᵒᵖ ⥤ Frm.{u} where
  obj X := Frm.of (Opens (U_Top.obj X.unop))
  map f := Frm.ofHom (Opens.comap (U_Top.map f.unop).hom)
  map_id X := by
    apply Frm.hom_ext; ext U x
    change x ∈ Opens.comap (U_Top.map (𝟙 X.unop)).hom U ↔ x ∈ U; simp [Opens.comap]
  map_comp f g := by
    apply Frm.hom_ext; ext U x
    change x ∈ Opens.comap (U_Top.map (g.unop ≫ f.unop)).hom U ↔
      x ∈ Opens.comap (U_Top.map g.unop).hom (Opens.comap (U_Top.map f.unop).hom U)
    rw [Functor.map_comp, TopCat.hom_comp]; rfl

@[simp] theorem opnFunctor_map {C : Type u'} [Category.{v'} C] (U_Top : C ⥤ TopCat.{u})
    {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (opnFunctor U_Top).map f = Frm.ofHom (Opens.comap (U_Top.map f.unop).hom) := rfl

section
variable {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{max u w}} {T : C ⥤ C}
  (Λ : GeometricModalSig.{max u w, u', v', w} U_Top T)
  {Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Λ.Op Λ.arity}

/-- Soundness of a one-step system `Ax` wrt an open geometric modal signature `Λ`. -/
def IsSoundAx (Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Λ.Op Λ.arity) : Prop :=
  ∀ (X : C) (r : Ax.Rule) (val : Ax.Phi → Opens (U_Top.obj X)),
    (∀ p ∈ (Ax.rule r).premises, p.1.eval val ≤ p.2.eval val) →
    (Ax.rule r).concl.1.eval val (fun g ↦ (Λ.lifting g.1).app X g.2) ≤
      (Ax.rule r).concl.2.eval val (fun g ↦ (Λ.lifting g.1).app X g.2)

theorem isSoundAx_iff (Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Λ.Op Λ.arity) :
    IsSoundAx Λ Ax ↔ ∀ (X : C) (r : Ax.Rule) (val : Ax.Phi → Opens (U_Top.obj X)),
      (∀ p ∈ (Ax.rule r).premises, p.1.eval val ≤ p.2.eval val) →
      (Ax.rule r).concl.1.eval val (fun g ↦ (Λ.lifting g.1).app X g.2) ≤
        (Ax.rule r).concl.2.eval val (fun g ↦ (Λ.lifting g.1).app X g.2) := Iff.rfl

/-- Component `ρ_X : L(Ω X) ⟶ Ω(T X)` associated to a sound axiom system `Ax`. -/
noncomputable def rhoApp (hsound : IsSoundAx Λ Ax) (X : C) :
    (axFunctor.{u, u_Φ, w, v_ax, u_r} Λ.Op Λ.arity Ax).obj (Frm.of (Opens (U_Top.obj X))) ⟶
      Frm.of (Opens (U_Top.obj (T.obj X))) :=
  Frm.ofHom (AxFrame.lift Ax (fun g ↦ (Λ.lifting g.1).app X g.2) (hsound X))

@[simp] theorem rhoApp_of (hsound : IsSoundAx Λ Ax) (X : C) (o : Λ.Op)
    (a : Fin (Λ.arity o) → Opens (U_Top.obj X)) :
    rhoApp Λ hsound X (AxFrame.of Ax ⟨o, a⟩) = (Λ.lifting o).app X a :=
  AxFrame.lift_of Ax _ (hsound X) ⟨o, a⟩

/-- Naturality of `ρ` with respect to morphisms in `C`. -/
theorem rhoApp_naturality (hsound : IsSoundAx Λ Ax) {X Y : C} (f : X ⟶ Y) :
    (axFunctor.{u, u_Φ, w, v_ax, u_r} Λ.Op Λ.arity Ax).map ((opnFunctor U_Top).map f.op) ≫
        rhoApp Λ hsound X =
      rhoApp Λ hsound Y ≫ (opnFunctor U_Top).map (T.map f).op := by
  apply Frm.hom_ext; apply AxFrame.frameHom_ext; rintro ⟨o, a⟩
  let a' : Fin (Λ.arity o) → Opens (U_Top.obj Y) := a
  change (rhoApp Λ hsound X) (axMap Ax (Opens.comap (U_Top.map f).hom) (AxFrame.of Ax ⟨o, a'⟩)) =
    Opens.comap (U_Top.map (T.map f)).hom (rhoApp Λ hsound Y (AxFrame.of Ax ⟨o, a'⟩))
  rw [axMap_of, rhoApp_of, rhoApp_of]; exact (Λ.lifting o).naturality f a'

/-- Natural transformation `ρ : L ∘ Ω ⟶ Ω ∘ T` for a sound axiom system `Ax`. -/
noncomputable def soundNatTrans (hsound : IsSoundAx Λ Ax) :
    (opnFunctor U_Top ⋙ axFunctor.{u, u_Φ, w, v_ax, u_r} Λ.Op Λ.arity Ax) ⟶
      (T.op ⋙ opnFunctor U_Top) where
  app X := rhoApp Λ hsound X.unop
  naturality _ _ f := rhoApp_naturality Λ hsound f.unop

/-- The complex `L`-algebra `X⁺ = (Ω X, Ω γ ∘ ρ_X)` of a `T`-coalgebra `(X, γ)`. -/
@[expose] noncomputable def ComplexAlgebra (hsound : IsSoundAx Λ Ax)
    (X : Endofunctor.Coalgebra T) :
    Endofunctor.Algebra (axFunctor.{u, u_Φ, w, v_ax, u_r} Λ.Op Λ.arity Ax) where
  a := Frm.of (Opens (U_Top.obj X.V))
  str := rhoApp Λ hsound X.V ≫ Frm.ofHom (Opens.comap (U_Top.map X.str).hom)

theorem complexAlgebra_a (hsound : IsSoundAx Λ Ax) (X : Endofunctor.Coalgebra T) :
    (ComplexAlgebra Λ hsound X).a = Frm.of (Opens (U_Top.obj X.V)) := rfl

@[simp] theorem complexAlgebra_str_of (hsound : IsSoundAx Λ Ax) (X : Endofunctor.Coalgebra T)
    (o : Λ.Op) (a : Fin (Λ.arity o) → Opens (U_Top.obj X.V)) :
    (ComplexAlgebra Λ hsound X).str (AxFrame.of Ax ⟨o, a⟩) =
      Opens.comap (U_Top.map X.str).hom ((Λ.lifting o).app X.V a) := by
  dsimp [ComplexAlgebra]
  exact congrArg (Opens.comap (U_Top.map X.str).hom) (rhoApp_of Λ hsound X.V o a)

end

end Soundness

/-! ### Geometric modal derivations, soundness, normal form, and Lindenbaum frame -/

section Derivations

/-- Derivability `φ ⊢ ψ` in `GML(Ψ, Op, Ax)` closed under geometric logic, congruence, and `Ax`. -/
inductive GMLDerivation (Ψ : Type u_Ψ) {Op : Type w} {arity : Op → ℕ}
    (Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity) :
    GML.{u_Ψ, w, max v v_ax} Ψ Op arity →
    GML.{u_Ψ, w, max v v_ax} Ψ Op arity → Prop where
  | refl (φ) : GMLDerivation Ψ Ax φ φ
  | trans {φ ψ χ} : GMLDerivation Ψ Ax φ ψ → GMLDerivation Ψ Ax ψ χ → GMLDerivation Ψ Ax φ χ
  | top_right (φ) : GMLDerivation Ψ Ax φ .top
  | inf_left (φ ψ) : GMLDerivation Ψ Ax (.and φ ψ) φ
  | inf_right (φ ψ) : GMLDerivation Ψ Ax (.and φ ψ) ψ
  | inf_intro {φ ψ χ} :
      GMLDerivation Ψ Ax φ ψ → GMLDerivation Ψ Ax φ χ → GMLDerivation Ψ Ax φ (.and ψ χ)
  | iSup_intro {ι : Type (max v v_ax)} (f : ι → GML.{u_Ψ, w, max v v_ax} Ψ Op arity) (i : ι) :
      GMLDerivation Ψ Ax (f i) (.or f)
  | iSup_elim {ι : Type (max v v_ax)} {f : ι → GML.{u_Ψ, w, max v v_ax} Ψ Op arity} {ψ} :
      (∀ i, GMLDerivation Ψ Ax (f i) ψ) → GMLDerivation Ψ Ax (.or f) ψ
  | distrib {ι : Type (max v v_ax)} (φ) (f : ι → GML.{u_Ψ, w, max v v_ax} Ψ Op arity) :
      GMLDerivation Ψ Ax (.and φ (.or f)) (.or fun i ↦ .and φ (f i))
  | mod_congr (op : Op) {φ ψ : Fin (arity op) → GML.{u_Ψ, w, max v v_ax} Ψ Op arity} :
      (∀ i, GMLDerivation Ψ Ax (φ i) (ψ i)) →
      (∀ i, GMLDerivation Ψ Ax (ψ i) (φ i)) →
      GMLDerivation Ψ Ax (.mod op φ) (.mod op ψ)
  | rule (r : Ax.Rule) (σ : Ax.Phi → GML.{u_Ψ, w, max v v_ax} Ψ Op arity) :
      (∀ p ∈ (Ax.rule r).premises, GMLDerivation Ψ Ax (p.1.subst σ) (p.2.subst σ)) →
      GMLDerivation Ψ Ax ((Ax.rule r).concl.1.subst σ) ((Ax.rule r).concl.2.subst σ)

namespace GMLDerivation
variable {Ψ : Type u_Ψ} {Op : Type w} {arity : Op → ℕ}
  {Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity}

private lemma bot_left (φ : GML.{u_Ψ, w, max v v_ax} Ψ Op arity) :
    GMLDerivation.{u_Φ, u_Ψ, w, v, v_ax, u_r} Ψ Ax GML.bot φ := .iSup_elim fun i ↦ i.elim
private lemma sup_left (φ ψ : GML.{u_Ψ, w, max v v_ax} Ψ Op arity) :
    GMLDerivation.{u_Φ, u_Ψ, w, v, v_ax, u_r} Ψ Ax φ (GML.sup φ ψ) :=
  .iSup_intro (fun b : ULift.{max v v_ax} Bool ↦ if b.down then φ else ψ) ⟨true⟩
private lemma sup_right (φ ψ : GML.{u_Ψ, w, max v v_ax} Ψ Op arity) :
    GMLDerivation.{u_Φ, u_Ψ, w, v, v_ax, u_r} Ψ Ax ψ (GML.sup φ ψ) :=
  .iSup_intro (fun b : ULift.{max v v_ax} Bool ↦ if b.down then φ else ψ) ⟨false⟩
private lemma sup_elim {φ ψ χ : GML.{u_Ψ, w, max v v_ax} Ψ Op arity}
    (h₁ : GMLDerivation.{u_Φ, u_Ψ, w, v, v_ax, u_r} Ψ Ax φ χ)
    (h₂ : GMLDerivation.{u_Φ, u_Ψ, w, v, v_ax, u_r} Ψ Ax ψ χ) :
    GMLDerivation.{u_Φ, u_Ψ, w, v, v_ax, u_r} Ψ Ax (GML.sup φ ψ) χ :=
  .iSup_elim fun b ↦ by cases b.down <;> assumption
private lemma and_congr_left {φ φ' ψ ψ' : GML.{u_Ψ, w, max v v_ax} Ψ Op arity}
    (h₁ : GMLDerivation.{u_Φ, u_Ψ, w, v, v_ax, u_r} Ψ Ax φ φ')
    (h₂ : GMLDerivation.{u_Φ, u_Ψ, w, v, v_ax, u_r} Ψ Ax ψ ψ') :
    GMLDerivation.{u_Φ, u_Ψ, w, v, v_ax, u_r} Ψ Ax (.and φ ψ) (.and φ' ψ') :=
  .inf_intro (.trans (.inf_left φ ψ) h₁) (.trans (.inf_right φ ψ) h₂)
private lemma distrib_right {ι : Type (max v v_ax)}
    (f : ι → GML.{u_Ψ, w, max v v_ax} Ψ Op arity) (ψ : GML.{u_Ψ, w, max v v_ax} Ψ Op arity) :
    GMLDerivation.{u_Φ, u_Ψ, w, v, v_ax, u_r} Ψ Ax (.and (.or f) ψ) (.or fun i ↦ .and (f i) ψ) :=
  .trans (.inf_intro (.inf_right _ _) (.inf_left _ _)) (.trans (.distrib ψ f) (.iSup_elim fun i ↦
    .trans (.inf_intro (.inf_right _ _) (.inf_left _ _))
      (.iSup_intro (fun j ↦ GML.and (f j) ψ) i)))

end GMLDerivation

/-- Evaluate `GML` formulas in an arbitrary `axFunctor`-algebra `(A, α)` wrt valuation `v₀`. -/
@[expose] noncomputable def algEval {Op : Type w} {arity : Op → ℕ}
    {Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity} {Ψ : Type u_Ψ}
    (A : Endofunctor.Algebra (axFunctor.{u', u_Φ, w, v_ax, u_r} Op arity Ax)) (v₀ : Ψ → A.a) :
    GML.{u_Ψ, w, v_gml} Ψ Op arity → A.a
  | .top => ⊤
  | .var p => v₀ p
  | .and φ ψ => algEval A v₀ φ ⊓ algEval A v₀ ψ
  | .or f => ⨆ i, algEval A v₀ (f i)
  | .mod o args => A.str (AxFrame.of Ax ⟨o, fun i ↦ algEval A v₀ (args i)⟩)

private lemma algEval_subst_gl {Op : Type w} {arity : Op → ℕ}
    {Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity} {Ψ : Type u_Ψ}
    (A : Endofunctor.Algebra (axFunctor Op arity Ax)) (v₀ : Ψ → A.a)
    (σ : Ax.Phi → GML.{u_Ψ, w, max v v_ax} Ψ Op arity) (a : GL.{u_Φ, v_ax} Ax.Phi) :
    algEval A v₀ (a.subst σ) = a.eval (fun p ↦ algEval A v₀ (σ p)) := by
  induction a with
  | top | var _ => rfl
  | and _ _ iha ihb => simp [GL.subst, algEval, iha, ihb]
  | or f ih =>
    simp only [GL.subst, algEval, GL.eval_or]
    refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun i ↦ ?_)
    · rw [ih i.down]; exact le_iSup (fun j ↦ (f j).eval (fun p ↦ algEval A v₀ (σ p))) i.down
    · exact le_trans (le_of_eq (ih i).symm)
        (le_iSup (fun j : ULift.{v} _ ↦ algEval A v₀ ((f j.down).subst σ)) ⟨i⟩)

private lemma algEval_subst_oneStep {Op : Type w} {arity : Op → ℕ}
    {Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity} {Ψ : Type u_Ψ}
    (A : Endofunctor.Algebra (axFunctor Op arity Ax)) (v₀ : Ψ → A.a)
    (σ : Ax.Phi → GML.{u_Ψ, w, max v v_ax} Ψ Op arity)
    (α : OneStepFormula.{u_Φ, w, v_ax} Ax.Phi Op arity) :
    algEval A v₀ (α.subst σ) =
      A.str (AxFrame.mkHom Ax (α.evalFree (fun p ↦ algEval A v₀ (σ p)))) := by
  induction α with
  | top => exact (map_top A.str.hom).symm
  | and _ _ iha ihb =>
    simp only [OneStepFormula.subst, algEval, OneStepFormula.evalFree, OneStepFormula.eval_and,
      iha, ihb]
    exact (map_inf A.str.hom _ _).symm
  | or f ih =>
    simp only [OneStepFormula.subst, algEval, OneStepFormula.evalFree, OneStepFormula.eval_or]
    rw [map_iSup (AxFrame.mkHom Ax)]
    let fstr : FrameHom (AxFrame Op arity Ax A.a) A.a := A.str.hom
    change _ = fstr (⨆ i, (AxFrame.mkHom Ax)
      ((f i).eval (fun p ↦ algEval A v₀ (σ p)) FreeGenFrame.of))
    rw [map_iSup fstr]
    refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun i ↦ ?_)
    · exact le_trans (le_of_eq (ih i.down))
        (le_iSup (fun j ↦ fstr (AxFrame.mkHom Ax ((f j).eval _ FreeGenFrame.of))) i.down)
    · exact le_trans (le_of_eq (ih i).symm)
        (le_iSup (fun j : ULift.{v} _ ↦ algEval A v₀ ((f j.down).subst σ)) ⟨i⟩)
  | mod o args =>
    simp only [OneStepFormula.subst, algEval, OneStepFormula.evalFree, OneStepFormula.eval_mod,
      AxFrame.mkHom_of]
    congr 3; ext i; exact algEval_subst_gl A v₀ σ (args i)

/-- `GMLDerivation` is sound with respect to `algEval` in every `axFunctor`-algebra. -/
theorem algEval_mono_of_derivation {Op : Type w} {arity : Op → ℕ}
    {Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity} {Ψ : Type u_Ψ}
    (A : Endofunctor.Algebra (axFunctor Op arity Ax)) (v₀ : Ψ → A.a)
    {φ ψ : GML.{u_Ψ, w, max v v_ax} Ψ Op arity}
    (hd : GMLDerivation Ψ Ax φ ψ) : algEval A v₀ φ ≤ algEval A v₀ ψ := by
  induction hd with
  | refl _ => exact le_rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | top_right _ => exact le_top
  | inf_left _ _ => exact inf_le_left
  | inf_right _ _ => exact inf_le_right
  | inf_intro _ _ ih₁ ih₂ => exact le_inf ih₁ ih₂
  | iSup_intro f i => exact le_iSup (fun j ↦ algEval A v₀ (f j)) i
  | iSup_elim _ ih => exact iSup_le ih
  | distrib φ f =>
    simp only [algEval, inf_iSup_eq]
    exact iSup_le fun i ↦ le_iSup (fun j ↦ algEval A v₀ (φ.and (f j))) i
  | mod_congr o _ _ ih₁ ih₂ =>
    exact le_of_eq (congrArg (fun a ↦ A.str (AxFrame.of Ax ⟨o, a⟩))
      (funext fun i ↦ le_antisymm (ih₁ i) (ih₂ i)))
  | rule r σ _ ih =>
    let val : Ax.Phi → A.a := fun p ↦ algEval A v₀ (σ p)
    have hprem : ∀ p ∈ (Ax.rule r).premises, p.1.eval val ≤ p.2.eval val := fun p hp ↦ by
      rw [← algEval_subst_gl A v₀ σ p.1, ← algEval_subst_gl A v₀ σ p.2]; exact ih p hp
    rw [algEval_subst_oneStep A v₀ σ, algEval_subst_oneStep A v₀ σ]
    exact OrderHomClass.mono A.str.hom (GenPresentedFrame.mkHom_le_of_relOfLE ⟨r, val, hprem, rfl⟩)

/-- Model evaluation `⟦φ⟧^X` equals `algEval` in the complex algebra `X⁺`. -/
theorem eval_eq_algEval_complexAlgebra {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{max u w}} {T : C ⥤ C}
    (Λ : GeometricModalSig.{max u w, u', v', w} U_Top T)
    {Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Λ.Op Λ.arity} (hsound : IsSoundAx Λ Ax)
    {Ψ : Type u_Ψ} (X : GeometricModel U_Top T Ψ)
    (φ : GML.{u_Ψ, w, max v v_ax} Ψ Λ.Op Λ.arity) :
    φ.eval Λ X = algEval (ComplexAlgebra Λ hsound X.coalg) X.val φ := by
  let v : Ψ → (ComplexAlgebra Λ hsound X.coalg).a := X.val
  change φ.eval Λ X = algEval (ComplexAlgebra Λ hsound X.coalg) v φ
  induction φ with
  | top | var _ => rfl
  | and _ _ ih₁ ih₂ => rw [GML.eval_and]; dsimp only [algEval]; rw [ih₁, ih₂]; rfl
  | or _ ih => rw [GML.eval_or]; dsimp only [algEval]; exact iSup_congr fun i ↦ ih i
  | mod o args ih =>
    rw [GML.eval_mod]
    let algArgs : Fin (Λ.arity o) → Opens (U_Top.obj X.coalg.V) :=
      fun i ↦ algEval (ComplexAlgebra Λ hsound X.coalg) v (args i)
    change Opens.comap (U_Top.map X.coalg.str).hom
        ((Λ.lifting o).app X.coalg.V (fun i ↦ (args i).eval Λ X)) =
      (ComplexAlgebra Λ hsound X.coalg).str (AxFrame.of Ax ⟨o, algArgs⟩)
    rw [complexAlgebra_str_of]
    exact congrArg (fun a ↦ Opens.comap (U_Top.map X.coalg.str).hom ((Λ.lifting o).app X.coalg.V a))
      (funext ih)

/-- Semantic soundness of `GMLDerivation` wrt `SemConseq` using `ComplexAlgebra` and `ρ`. -/
theorem GMLDerivation.sound {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{max u w}}
    {T : C ⥤ C} (Λ : GeometricModalSig.{max u w, u', v', w} U_Top T)
    {Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Λ.Op Λ.arity} (hsound : IsSoundAx Λ Ax)
    {Ψ : Type u_Ψ} {φ ψ : GML.{u_Ψ, w, max v v_ax} Ψ Λ.Op Λ.arity}
    (hd : GMLDerivation Ψ Ax φ ψ) : SemConseq Λ φ ψ := fun X ↦ by
  rw [eval_eq_algEval_complexAlgebra Λ hsound X φ, eval_eq_algEval_complexAlgebra Λ hsound X ψ]
  exact algEval_mono_of_derivation (ComplexAlgebra Λ hsound X.coalg) X.val hd

/-- A one-step system `Ax` proves Scott-continuity on `Ψ` when modal operators commute up to
`⊣⊢` with nonempty `⊢`-directed joins in every argument. -/
def OneStepSystem.ProvesScottCont {Op : Type w} {arity : Op → ℕ}
    (Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity) (Ψ : Type u_Ψ) : Prop :=
  ∀ (o : Op) (i : Fin (arity o)) (a : Fin (arity o) → GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity)
    {ι : Type (max u_Ψ w v_ax)} [Nonempty ι] (A : ι → GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity),
    (∀ j k, ∃ m,
      GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax (A j) (A m) ∧
      GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax (A k) (A m)) →
    GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
      (.mod o (Function.update a i (.or A))) (.or fun k ↦ .mod o (Function.update a i (A k))) ∧
    GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
      (.or fun k ↦ .mod o (Function.update a i (A k))) (.mod o (Function.update a i (.or A)))

theorem oneStepSystem_provesScottCont_iff {Op : Type w} {arity : Op → ℕ}
    (Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity) (Ψ : Type u_Ψ) :
    Ax.ProvesScottCont Ψ ↔ ∀ (o : Op) (i : Fin (arity o))
      (a : Fin (arity o) → GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity)
      {ι : Type (max u_Ψ w v_ax)} [Nonempty ι] (A : ι → GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity),
      (∀ j k, ∃ m,
        GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax (A j) (A m) ∧
        GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax (A k) (A m)) →
      GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
        (.mod o (Function.update a i (.or A))) (.or fun k ↦ .mod o (Function.update a i (A k))) ∧
      GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
        (.or fun k ↦ .mod o (Function.update a i (A k)))
        (.mod o (Function.update a i (.or A))) := Iff.rfl

section NormalFormAndLindenbaum
variable {Ψ : Type u_Ψ} {Op : Type w} {arity : Op → ℕ}
  {Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity}

/-- Embed a set of coherent formulas as a disjunction in `GML.{u_Ψ, w, max u_Ψ w v_ax}`. -/
@[expose] def gmlOfCoherentSet {Ψ : Type u_Ψ} {Op : Type w} {arity : Op → ℕ}
    (S : Set (CoherentGML.{u_Ψ, w} Ψ Op arity)) : GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity :=
  .or fun c : ULift.{v_ax} S ↦ c.down.1.toGML

private lemma mem_gmlOfCoherentSet {S : Set (CoherentGML.{u_Ψ, w} Ψ Op arity)}
    {c : CoherentGML.{u_Ψ, w} Ψ Op arity} (hc : c ∈ S) :
    GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
      c.toGML (gmlOfCoherentSet.{u_Ψ, w, v_ax} S) :=
  .iSup_intro (fun d : ULift.{v_ax} S ↦ d.down.1.toGML) ⟨⟨c, hc⟩⟩

private lemma elim_gmlOfCoherentSet {S : Set (CoherentGML.{u_Ψ, w} Ψ Op arity)}
    {ψ : GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity}
    (h : ∀ c ∈ S, GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax c.toGML ψ) :
    GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
      (gmlOfCoherentSet.{u_Ψ, w, v_ax} S) ψ := .iSup_elim fun c ↦ h c.down.1 c.down.2

private def listSupCoherent :
    List (CoherentGML.{u_Ψ, w} Ψ Op arity) → CoherentGML.{u_Ψ, w} Ψ Op arity
  | [] => .bot
  | c :: cs => .sup c (listSupCoherent cs)

private lemma listSupCoherent_le_append_left (l₁ l₂ : List (CoherentGML.{u_Ψ, w} Ψ Op arity)) :
    GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
      (listSupCoherent l₁).toGML (listSupCoherent (l₁ ++ l₂)).toGML := by
  induction l₁ with
  | nil => exact .bot_left _
  | cons c cs ih => exact .sup_elim (.sup_left _ _) (.trans ih (.sup_right _ _))

private lemma listSupCoherent_le_append_right (l₁ l₂ : List (CoherentGML.{u_Ψ, w} Ψ Op arity)) :
    GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
      (listSupCoherent l₂).toGML (listSupCoherent (l₁ ++ l₂)).toGML := by
  induction l₁ with | nil => exact .refl _ | cons _ _ ih => exact .trans ih (.sup_right _ _)

private lemma coherentSet_equiv_listSup (S : Set (CoherentGML.{u_Ψ, w} Ψ Op arity)) :
    let ι := ULift.{v_ax} { L : List (CoherentGML.{u_Ψ, w} Ψ Op arity) // ∀ c ∈ L, c ∈ S }
    let A : ι → GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity := fun L ↦ (listSupCoherent L.down.1).toGML
    GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
        (gmlOfCoherentSet.{u_Ψ, w, v_ax} S) (.or A) ∧
      GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax (.or A)
        (gmlOfCoherentSet.{u_Ψ, w, v_ax} S) := by
  intro ι A; refine ⟨elim_gmlOfCoherentSet fun c hc ↦ ?_, .iSup_elim fun ⟨⟨L, hL⟩⟩ ↦ ?_⟩
  · have hmem : ∀ x ∈ [c], x ∈ S := fun x hx ↦ by
      simp only [List.mem_singleton] at hx; subst hx; exact hc
    exact .trans (.sup_left _ _) (.iSup_intro A ⟨⟨[c], hmem⟩⟩)
  · induction L with
    | nil => exact .bot_left _
    | cons c cs ih =>
      exact .sup_elim (mem_gmlOfCoherentSet (hL c List.mem_cons_self))
        (ih fun x hx ↦ hL x (List.mem_cons_of_mem c hx))

private lemma coherentNormalForm_mod_aux (hscott : Ax.ProvesScottCont Ψ) (o : Op) :
    ∀ (m k : ℕ), m + k = arity o →
      ∀ (a : Fin (arity o) → GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity),
      (∀ j : Fin (arity o), j.1 < k → ∃ c : CoherentGML.{u_Ψ, w} Ψ Op arity, a j = c.toGML) →
      (∀ j : Fin (arity o), k ≤ j.1 → ∃ S : Set (CoherentGML.{u_Ψ, w} Ψ Op arity),
        GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax (a j)
          (gmlOfCoherentSet.{u_Ψ, w, v_ax} S) ∧
        GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
          (gmlOfCoherentSet.{u_Ψ, w, v_ax} S) (a j)) →
      ∃ S : Set (CoherentGML.{u_Ψ, w} Ψ Op arity),
        GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax (.mod o a)
          (gmlOfCoherentSet.{u_Ψ, w, v_ax} S) ∧
        GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
          (gmlOfCoherentSet.{u_Ψ, w, v_ax} S) (.mod o a) := by
  intro m; induction m with
  | zero =>
    intro k hk a hc _
    choose c hca using fun j : Fin (arity o) ↦ hc j (by omega)
    have hfun : a = fun j ↦ (c j).toGML := funext hca
    refine ⟨{.mod o c}, hfun ▸ mem_gmlOfCoherentSet (c := .mod o c) rfl,
      elim_gmlOfCoherentSet fun d hd ↦ ?_⟩
    simp only [Set.mem_singleton_iff] at hd; subst hd; rw [hfun]; exact .refl _
  | succ m ih =>
    intro k hk a hc hs
    let i₀ : Fin (arity o) := ⟨k, by omega⟩
    obtain ⟨S₀, hS₀₁, hS₀₂⟩ := hs i₀ le_rfl
    let ι₀ := ULift.{v_ax} { L : List (CoherentGML.{u_Ψ, w} Ψ Op arity) // ∀ c ∈ L, c ∈ S₀ }
    have : Nonempty ι₀ := ⟨⟨⟨[], fun _ h ↦ nomatch h⟩⟩⟩
    let A : ι₀ → GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity := fun L ↦ (listSupCoherent L.down.1).toGML
    have hdir : ∀ j k', ∃ m',
        GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax (A j) (A m') ∧
        GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax (A k') (A m') :=
      fun j k' ↦ ⟨⟨⟨j.down.1 ++ k'.down.1, fun x hx ↦
        (List.mem_append.mp hx).elim (j.down.2 x) (k'.down.2 x)⟩⟩,
        listSupCoherent_le_append_left _ _, listSupCoherent_le_append_right _ _⟩
    obtain ⟨heq₁, heq₂⟩ := coherentSet_equiv_listSup (Ax := Ax) S₀
    have ha₁ : ∀ j, GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax (a j)
        (Function.update a i₀ (.or A) j) := fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simpa using .trans hS₀₁ heq₁
      · simp [hj, GMLDerivation.refl]
    have ha₂ : ∀ j, GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
        (Function.update a i₀ (.or A) j) (a j) := fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simpa using .trans heq₂ hS₀₂
      · simp [hj, GMLDerivation.refl]
    obtain ⟨hsc₁, hsc₂⟩ := hscott o i₀ a A hdir
    have hbranch : ∀ L : ι₀, ∃ S_L : Set (CoherentGML.{u_Ψ, w} Ψ Op arity),
        GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
          (.mod o (Function.update a i₀ (A L))) (gmlOfCoherentSet.{u_Ψ, w, v_ax} S_L) ∧
        GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
          (gmlOfCoherentSet.{u_Ψ, w, v_ax} S_L) (.mod o (Function.update a i₀ (A L))) := fun L ↦
      ih (k + 1) (by omega) (Function.update a i₀ (A L))
        (fun j hj ↦ if hji : j = i₀ then hji ▸ ⟨listSupCoherent L.down.1, by simp [A]⟩
          else by have : j.1 ≠ k := fun h ↦ hji (Fin.ext h); simpa [hji] using hc j (by omega))
        (fun j hj ↦ by
          have hji : j ≠ i₀ := fun h ↦ by subst h; simp [i₀] at hj
          simpa [hji] using hs j (by omega))
    choose S_L hSL₁ hSL₂ using hbranch
    refine ⟨⋃ L : ι₀, S_L L, .trans (.mod_congr o ha₁ ha₂) (.trans hsc₁ (.iSup_elim fun L ↦
      .trans (hSL₁ L) (elim_gmlOfCoherentSet fun c hc ↦
        mem_gmlOfCoherentSet (Set.mem_iUnion.mpr ⟨L, hc⟩)))),
      elim_gmlOfCoherentSet fun c hc ↦ ?_⟩
    obtain ⟨L, hcL⟩ := Set.mem_iUnion.mp hc
    exact .trans (mem_gmlOfCoherentSet hcL) (.trans (hSL₂ L)
      (.trans (.iSup_intro (fun k ↦ .mod o (Function.update a i₀ (A k))) L)
        (.trans hsc₂ (.mod_congr o ha₂ ha₁))))

/-- Normal form theorem: under `Ax.ProvesScottCont Ψ`, every `GML` formula is `⊣⊢`-equivalent to
a disjunction of coherent formulas. -/
theorem coherentNormalForm (hscott : Ax.ProvesScottCont Ψ)
    (φ : GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity) :
    ∃ S : Set (CoherentGML.{u_Ψ, w} Ψ Op arity),
      GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax φ
        (gmlOfCoherentSet.{u_Ψ, w, v_ax} S) ∧
      GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
        (gmlOfCoherentSet.{u_Ψ, w, v_ax} S) φ := by
  induction φ with
  | top =>
    exact ⟨{.top}, mem_gmlOfCoherentSet (c := .top) rfl,
      elim_gmlOfCoherentSet fun _ _ ↦ .top_right _⟩
  | var p =>
    refine ⟨{.var p}, mem_gmlOfCoherentSet (c := .var p) rfl, elim_gmlOfCoherentSet fun c hc ↦ ?_⟩
    simp only [Set.mem_singleton_iff] at hc; subst hc; exact .refl _
  | and _ _ ih₁ ih₂ =>
    obtain ⟨S₁, h₁a, h₁b⟩ := ih₁; obtain ⟨S₂, h₂a, h₂b⟩ := ih₂
    refine ⟨{ c | ∃ c₁ ∈ S₁, ∃ c₂ ∈ S₂, c = .and c₁ c₂ },
      .trans (.and_congr_left h₁a h₂a) (.trans (.distrib_right _ _) (.iSup_elim fun c₁ ↦
        .trans (.distrib _ _) (.iSup_elim fun c₂ ↦
          mem_gmlOfCoherentSet (c := .and c₁.down.1 c₂.down.1)
            ⟨c₁.down.1, c₁.down.2, c₂.down.1, c₂.down.2, rfl⟩))),
      elim_gmlOfCoherentSet fun _ ⟨c₁, hc₁, c₂, hc₂, hce⟩ ↦ hce ▸ .and_congr_left
        (.trans (mem_gmlOfCoherentSet hc₁) h₁b) (.trans (mem_gmlOfCoherentSet hc₂) h₂b)⟩
  | or _ ih =>
    choose S hS₁ hS₂ using ih
    refine ⟨⋃ i, S i, .iSup_elim fun i ↦ .trans (hS₁ i) (elim_gmlOfCoherentSet fun c hc ↦
        mem_gmlOfCoherentSet (Set.mem_iUnion.mpr ⟨i, hc⟩)),
      elim_gmlOfCoherentSet fun c hc ↦ ?_⟩
    obtain ⟨i, hci⟩ := Set.mem_iUnion.mp hc
    exact .trans (mem_gmlOfCoherentSet hci) (.trans (hS₂ i) (.iSup_intro _ i))
  | mod o args ih =>
    exact coherentNormalForm_mod_aux hscott o (arity o) 0 (by simp) args
      (fun j hj ↦ absurd hj (Nat.not_lt_zero _)) (fun j _ ↦ ih j)

/-- Equivalence relation `S₁ ⊣⊢ S₂` on sets of coherent formulas. -/
@[expose] def lindSetoid (Ψ : Type u_Ψ) {Op : Type w} {arity : Op → ℕ}
    (Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity) :
    Setoid (Set (CoherentGML.{u_Ψ, w} Ψ Op arity)) where
  r S₁ S₂ :=
    GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
      (gmlOfCoherentSet.{u_Ψ, w, v_ax} S₁) (gmlOfCoherentSet.{u_Ψ, w, v_ax} S₂) ∧
    GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
      (gmlOfCoherentSet.{u_Ψ, w, v_ax} S₂) (gmlOfCoherentSet.{u_Ψ, w, v_ax} S₁)
  iseqv :=
    { refl := fun _ ↦ ⟨.refl _, .refl _⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h₁ h₂ ↦ ⟨.trans h₁.1 h₂.1, .trans h₂.2 h₁.2⟩ }

/-- The set-sized Lindenbaum–Tarski frame of `GML(Ψ, Op, Ax)` in `Type (max u_Ψ w)`. -/
@[expose] def LindenbaumFrame (Ψ : Type u_Ψ) {Op : Type w} {arity : Op → ℕ}
    (Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity) : Type (max u_Ψ w) :=
  Quotient (lindSetoid Ψ Ax)

namespace LindenbaumFrame

noncomputable instance instOrderFrame : Order.Frame (LindenbaumFrame Ψ Ax) := by
  let s := lindSetoid Ψ Ax
  let mk : Set (CoherentGML.{u_Ψ, w} Ψ Op arity) → LindenbaumFrame Ψ Ax := Quotient.mk s
  let out : LindenbaumFrame Ψ Ax → Set (CoherentGML.{u_Ψ, w} Ψ Op arity) := Quotient.out (s := s)
  have hout : ∀ q : LindenbaumFrame Ψ Ax, mk (out q) = q := Quotient.out_eq (s := s)
  have mem_coh : ∀ {S : Set (CoherentGML.{u_Ψ, w} Ψ Op arity)} {c}, c ∈ S →
      GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
        c.toGML (gmlOfCoherentSet.{u_Ψ, w, v_ax} S) := fun {S c} hc ↦
    .iSup_intro (fun d : ULift.{v_ax} S ↦ d.down.1.toGML) ⟨⟨c, hc⟩⟩
  have elim_coh : ∀ {S : Set (CoherentGML.{u_Ψ, w} Ψ Op arity)} {ψ},
      (∀ c ∈ S, GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax c.toGML ψ) →
      GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
        (gmlOfCoherentSet.{u_Ψ, w, v_ax} S) ψ := fun h ↦ .iSup_elim fun c ↦ h c.down.1 c.down.2
  have distrib_r : ∀ {ι : Type (max u_Ψ w v_ax)}
      (f : ι → GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity) ψ,
      GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
        (.and (.or f) ψ) (.or fun i ↦ .and (f i) ψ) := fun f ψ ↦
    .trans (.inf_intro (.inf_right _ _) (.inf_left _ _)) (.trans (.distrib ψ f) (.iSup_elim fun i ↦
      .trans (.inf_intro (.inf_right _ _) (.inf_left _ _))
        (.iSup_intro (fun j ↦ GML.and (f j) ψ) i)))
  let le : LindenbaumFrame Ψ Ax → LindenbaumFrame Ψ Ax → Prop :=
    Quotient.lift₂ (s₁ := s) (s₂ := s) (fun S₁ S₂ ↦
        GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
          (gmlOfCoherentSet.{u_Ψ, w, v_ax} S₁) (gmlOfCoherentSet.{u_Ψ, w, v_ax} S₂))
      fun _ _ _ _ (p₁ : _ ∧ _) (p₂ : _ ∧ _) ↦
        propext ⟨fun h ↦ .trans p₁.2 (.trans h p₂.1), fun h ↦ .trans p₁.1 (.trans h p₂.2)⟩
  have gml_and : ∀ {A₁ A₂ B₁ B₂ : Set (CoherentGML.{u_Ψ, w} Ψ Op arity)},
      le (mk A₁) (mk B₁) → le (mk A₂) (mk B₂) →
      le (mk { c | ∃ c₁ ∈ A₁, ∃ c₂ ∈ A₂, c = .and c₁ c₂ })
        (mk { c | ∃ c₁ ∈ B₁, ∃ c₂ ∈ B₂, c = .and c₁ c₂ }) :=
    fun ha hb ↦ elim_coh fun _ ⟨_, hc₁, _, hc₂, hce⟩ ↦ hce ▸ .trans
      (.inf_intro (.trans (.inf_left _ _) (.trans (mem_coh hc₁) ha))
        (.trans (.inf_right _ _) (.trans (mem_coh hc₂) hb)))
      (.trans (distrib_r _ _) (.iSup_elim fun d₁ ↦ .trans (.distrib _ _) (.iSup_elim fun d₂ ↦
        mem_coh (c := .and d₁.down.1 d₂.down.1) ⟨d₁.down.1, d₁.down.2, d₂.down.1, d₂.down.2, rfl⟩)))
  let sup : LindenbaumFrame Ψ Ax → LindenbaumFrame Ψ Ax → LindenbaumFrame Ψ Ax :=
    Quotient.lift₂ (s₁ := s) (s₂ := s) (fun S₁ S₂ ↦ mk (S₁ ∪ S₂))
      fun _ _ _ _ (p₁ : _ ∧ _) (p₂ : _ ∧ _) ↦ by
        have step : ∀ {A₁ A₂ B₁ B₂ : Set (CoherentGML.{u_Ψ, w} Ψ Op arity)},
            le (mk A₁) (mk B₁) → le (mk A₂) (mk B₂) → le (mk (A₁ ∪ A₂)) (mk (B₁ ∪ B₂)) :=
          fun ha hb ↦ elim_coh fun _ hc ↦ hc.elim
            (fun h ↦ .trans (mem_coh h) (.trans ha (elim_coh fun _ hd ↦ mem_coh (Or.inl hd))))
            (fun h ↦ .trans (mem_coh h) (.trans hb (elim_coh fun _ hd ↦ mem_coh (Or.inr hd))))
        exact Quotient.sound (s := s) ⟨step p₁.1 p₂.1, step p₁.2 p₂.2⟩
  let inf : LindenbaumFrame Ψ Ax → LindenbaumFrame Ψ Ax → LindenbaumFrame Ψ Ax :=
    Quotient.lift₂ (s₁ := s) (s₂ := s) (fun S₁ S₂ ↦
        mk { c : CoherentGML.{u_Ψ, w} Ψ Op arity | ∃ c₁ ∈ S₁, ∃ c₂ ∈ S₂, c = .and c₁ c₂ })
      fun _ _ _ _ (p₁ : _ ∧ _) (p₂ : _ ∧ _) ↦
        Quotient.sound (s := s) ⟨gml_and p₁.1 p₂.1, gml_and p₁.2 p₂.2⟩
  let sSupFn : Set (LindenbaumFrame Ψ Ax) → LindenbaumFrame Ψ Ax := fun T ↦ mk (⋃ q ∈ T, out q)
  have hsSup_lub : ∀ (T : Set (LindenbaumFrame Ψ Ax)) (u : LindenbaumFrame Ψ Ax),
      le (sSupFn T) u ↔ ∀ q ∈ T, le q u := fun T u ↦ by
    induction u using Quotient.ind with
    | _ Su =>
      refine ⟨fun h q hq ↦ ?_, fun h ↦ elim_coh fun c hc ↦ ?_⟩
      · have hqout : le (mk (out q)) (mk Su) := elim_coh fun _ hc ↦
          .trans (mem_coh (Set.mem_biUnion hq hc)) h
        rwa [hout q] at hqout
      · obtain ⟨q, hq, hcq⟩ := Set.mem_iUnion₂.mp hc
        have hqu : le q (mk Su) := h q hq; rw [← hout q] at hqu; exact .trans (mem_coh hcq) hqu
  let sInfFn : Set (LindenbaumFrame Ψ Ax) → LindenbaumFrame Ψ Ax :=
    fun T ↦ sSupFn { x | ∀ t ∈ T, le x t }
  let _ : CompleteLattice (LindenbaumFrame Ψ Ax) :=
    { le := le, le_refl := Quotient.ind fun _ ↦ .refl _,
      le_trans := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ .trans,
      le_antisymm := Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦
        Quotient.sound (s := s) ⟨h₁, h₂⟩,
      top := mk {.top}, bot := mk ∅, sup := sup, inf := inf, sSup := sSupFn, sInf := sInfFn,
      le_top := Quotient.ind fun _ ↦ .trans (.top_right _) (mem_coh (c := .top) rfl),
      bot_le := Quotient.ind fun _ ↦ elim_coh fun _ hc ↦ absurd hc (Set.notMem_empty _),
      le_sup_left := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ elim_coh fun _ hc ↦
        mem_coh (Or.inl hc),
      le_sup_right := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ elim_coh fun _ hc ↦
        mem_coh (Or.inr hc),
      sup_le := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦
        elim_coh fun _ hx ↦ hx.elim
          (fun hxa ↦ .trans (mem_coh hxa) h₁) (fun hxb ↦ .trans (mem_coh hxb) h₂),
      inf_le_left := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦
        elim_coh fun _ ⟨_, hc₁, _, _, hce⟩ ↦ hce ▸ .trans (.inf_left _ _) (mem_coh hc₁),
      inf_le_right := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦
        elim_coh fun _ ⟨_, _, _, hc₂, hce⟩ ↦ hce ▸ .trans (.inf_right _ _) (mem_coh hc₂),
      le_inf := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦
        elim_coh fun _ hc ↦ .trans (.inf_intro (.trans (mem_coh hc) h₁) (.trans (mem_coh hc) h₂))
          (.trans (distrib_r _ _) (.iSup_elim fun d₁ ↦ .trans (.distrib _ _) (.iSup_elim fun d₂ ↦
            mem_coh (c := .and d₁.down.1 d₂.down.1)
              ⟨d₁.down.1, d₁.down.2, d₂.down.1, d₂.down.2, rfl⟩))),
      isLUB_sSup := fun T ↦
        ⟨fun q hq ↦ (hsSup_lub T (sSupFn T)).mp (.refl _) q hq, fun _ h ↦ (hsSup_lub T _).mpr h⟩,
      isGLB_sInf := fun T ↦
        ⟨fun q hq ↦ (hsSup_lub { x | ∀ t ∈ T, le x t } q).mpr (fun _ hx ↦ hx q hq),
         fun x hx ↦ (hsSup_lub { y | ∀ t ∈ T, le y t } (sInfFn T)).mp (.refl _) x hx⟩ }
  refine Order.Frame.ofMinimalAxioms { inf_sSup_le_iSup_inf := fun a T ↦ ?_ }
  induction a using Quotient.ind with
  | _ Sa =>
    let u : LindenbaumFrame Ψ Ax := ⨆ r ∈ T, mk Sa ⊓ r
    refine le_trans (show mk { c | ∃ c₁ ∈ Sa, ∃ c₂ ∈ ⋃ q ∈ T, out q, c = .and c₁ c₂ } ≤
        mk (out u) from elim_coh fun _ ⟨c₁, hc₁, c₂, hc₂, hce⟩ ↦ ?_) (le_of_eq (hout u))
    rw [hce]; obtain ⟨q, hq, hcq⟩ := Set.mem_iUnion₂.mp hc₂
    let S_q : Set (CoherentGML.{u_Ψ, w} Ψ Op arity) :=
      { d | ∃ d₁ ∈ Sa, ∃ d₂ ∈ out q, d = .and d₁ d₂ }
    have hle' : mk S_q ≤ mk (out u) := le_trans (le_of_eq (congrArg (mk Sa ⊓ ·) (hout q)))
      (le_trans (le_biSup (fun r ↦ mk Sa ⊓ r) hq) (le_of_eq (hout u).symm))
    exact .trans (.iSup_intro (fun v : ULift.{v_ax} ↥S_q ↦ v.down.1.toGML)
      ⟨⟨.and c₁ c₂, ⟨c₁, hc₁, c₂, hcq, rfl⟩⟩⟩) hle'

/-- Quotient map `GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity → LindenbaumFrame Ψ Ax`. -/
noncomputable def toLindenbaum (hscott : Ax.ProvesScottCont Ψ)
    (φ : GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity) : LindenbaumFrame Ψ Ax :=
  Quotient.mk (lindSetoid Ψ Ax) (coherentNormalForm hscott φ).choose

private lemma toLindenbaum_equiv (hscott : Ax.ProvesScottCont Ψ)
    (φ : GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity) :
    GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax φ
      (gmlOfCoherentSet.{u_Ψ, w, v_ax} (coherentNormalForm hscott φ).choose) ∧
    GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
      (gmlOfCoherentSet.{u_Ψ, w, v_ax} (coherentNormalForm hscott φ).choose) φ :=
  (coherentNormalForm hscott φ).choose_spec

/-- Lemma `lem:vdash-init`: `φ ⊢ ψ ↔ toLindenbaum φ ≤ toLindenbaum ψ`. -/
theorem lem_vdash_init (hscott : Ax.ProvesScottCont Ψ)
    (φ ψ : GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity) :
    GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax φ ψ ↔
      toLindenbaum hscott φ ≤ toLindenbaum hscott ψ := by
  let hφ := toLindenbaum_equiv hscott φ; let hψ := toLindenbaum_equiv hscott ψ
  change GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax φ ψ ↔
    GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
      (gmlOfCoherentSet.{u_Ψ, w, v_ax} (coherentNormalForm hscott φ).choose)
      (gmlOfCoherentSet.{u_Ψ, w, v_ax} (coherentNormalForm hscott ψ).choose)
  exact ⟨fun h ↦ .trans hφ.2 (.trans h hψ.1), fun h ↦ .trans hφ.1 (.trans h hψ.2)⟩

private lemma toLindenbaum_gmlOfCoherentSet (hscott : Ax.ProvesScottCont Ψ)
    (S : Set (CoherentGML.{u_Ψ, w} Ψ Op arity)) :
    toLindenbaum hscott (gmlOfCoherentSet.{u_Ψ, w, v_ax} S) =
      Quotient.mk (lindSetoid Ψ Ax) S := by
  have h := toLindenbaum_equiv hscott (gmlOfCoherentSet.{u_Ψ, w, v_ax} S)
  exact Quotient.sound (s := lindSetoid Ψ Ax) ⟨h.2, h.1⟩

private lemma toLindenbaum_out (hscott : Ax.ProvesScottCont Ψ) (x : LindenbaumFrame Ψ Ax) :
    toLindenbaum hscott (gmlOfCoherentSet.{u_Ψ, w, v_ax}
      (Quotient.out (s := lindSetoid Ψ Ax) x)) = x := by
  rw [toLindenbaum_gmlOfCoherentSet]; exact Quotient.out_eq (s := lindSetoid Ψ Ax) x

@[simp] theorem toLindenbaum_top (hscott : Ax.ProvesScottCont Ψ) :
    toLindenbaum hscott .top = ⊤ := by
  refine top_unique ?_
  have htop : (⊤ : LindenbaumFrame Ψ Ax) = Quotient.mk (lindSetoid Ψ Ax) {.top} := rfl
  rw [htop, ← toLindenbaum_gmlOfCoherentSet hscott {.top}, ← lem_vdash_init hscott]
  exact elim_gmlOfCoherentSet fun _ _ ↦ .top_right _

@[simp] theorem toLindenbaum_and (hscott : Ax.ProvesScottCont Ψ)
    (φ ψ : GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity) :
    toLindenbaum hscott (.and φ ψ) = toLindenbaum hscott φ ⊓ toLindenbaum hscott ψ := by
  refine le_antisymm (le_inf ((lem_vdash_init hscott _ _).mp (.inf_left φ ψ))
    ((lem_vdash_init hscott _ _).mp (.inf_right φ ψ))) ?_
  rw [← toLindenbaum_out hscott (toLindenbaum hscott φ ⊓ toLindenbaum hscott ψ),
    ← lem_vdash_init hscott]
  refine .inf_intro ?_ ?_
  · rw [lem_vdash_init hscott, toLindenbaum_out]; exact inf_le_left
  · rw [lem_vdash_init hscott, toLindenbaum_out]; exact inf_le_right

@[simp] theorem toLindenbaum_or (hscott : Ax.ProvesScottCont Ψ) {ι : Type (max u_Ψ w v_ax)}
    (f : ι → GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity) :
    toLindenbaum hscott (.or f) = ⨆ i, toLindenbaum hscott (f i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ (lem_vdash_init hscott _ _).mp (.iSup_intro f i))
  rw [← toLindenbaum_out hscott (⨆ i, toLindenbaum hscott (f i)), ← lem_vdash_init hscott]
  refine .iSup_elim fun i ↦ ?_
  rw [lem_vdash_init hscott, toLindenbaum_out]; exact le_iSup (fun j ↦ toLindenbaum hscott (f j)) i

private noncomputable def lindGen (hscott : Ax.ProvesScottCont Ψ)
    (g : Σ o : Op, Fin (arity o) → LindenbaumFrame Ψ Ax) : LindenbaumFrame Ψ Ax :=
  toLindenbaum hscott (.mod g.1 fun i ↦
    gmlOfCoherentSet.{u_Ψ, w, v_ax} (Quotient.out (s := lindSetoid Ψ Ax) (g.2 i)))

private lemma lindGen_toLindenbaum (hscott : Ax.ProvesScottCont Ψ) (o : Op)
    (args : Fin (arity o) → GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity) :
    lindGen hscott ⟨o, fun i ↦ toLindenbaum hscott (args i)⟩ =
      toLindenbaum hscott (.mod o args) := by
  have h1 : ∀ i, GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
      (gmlOfCoherentSet.{u_Ψ, w, v_ax} (Quotient.out (s := lindSetoid Ψ Ax)
        (toLindenbaum hscott (args i)))) (args i) := fun i ↦
    (lem_vdash_init hscott _ _).mpr (by rw [toLindenbaum_out])
  have h2 : ∀ i, GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax (args i)
      (gmlOfCoherentSet.{u_Ψ, w, v_ax} (Quotient.out (s := lindSetoid Ψ Ax)
        (toLindenbaum hscott (args i)))) := fun i ↦
    (lem_vdash_init hscott _ _).mpr (by rw [toLindenbaum_out])
  exact le_antisymm ((lem_vdash_init hscott _ _).mp (.mod_congr o h1 h2))
    ((lem_vdash_init hscott _ _).mp (.mod_congr o h2 h1))

private lemma toLindenbaum_subst_gl (hscott : Ax.ProvesScottCont Ψ)
    (val : Ax.Phi → LindenbaumFrame Ψ Ax) (a : GL.{u_Φ, v_ax} Ax.Phi) :
    toLindenbaum hscott (GL.subst.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax}
      (fun p ↦ gmlOfCoherentSet.{u_Ψ, w, v_ax} (Quotient.out (s := lindSetoid Ψ Ax) (val p))) a) =
      a.eval val := by
  induction a with
  | top => simp [GL.subst]
  | var p => exact toLindenbaum_out hscott (val p)
  | and _ _ iha ihb => simp [GL.subst, iha, ihb]
  | or f ih =>
    simp only [GL.subst, toLindenbaum_or, GL.eval_or]
    exact le_antisymm (iSup_le fun i ↦ (ih i.down).symm ▸ le_iSup (fun j ↦ (f j).eval val) i.down)
      (iSup_le fun i ↦ le_trans (le_of_eq (ih i).symm) (le_iSup (fun j : ULift.{max u_Ψ w} _ ↦
        toLindenbaum hscott (GL.subst.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax} (fun p ↦
          gmlOfCoherentSet.{u_Ψ, w, v_ax} (Quotient.out (s := lindSetoid Ψ Ax) (val p)))
          (f j.down))) ⟨i⟩))

private lemma toLindenbaum_subst_oneStep (hscott : Ax.ProvesScottCont Ψ)
    (val : Ax.Phi → LindenbaumFrame Ψ Ax) (α : OneStepFormula.{u_Φ, w, v_ax} Ax.Phi Op arity) :
    toLindenbaum hscott (OneStepFormula.subst.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax}
      (fun p ↦ gmlOfCoherentSet.{u_Ψ, w, v_ax} (Quotient.out (s := lindSetoid Ψ Ax) (val p))) α) =
      α.eval val (lindGen hscott) := by
  induction α with
  | top => simp [OneStepFormula.subst]
  | and _ _ iha ihb => simp [OneStepFormula.subst, iha, ihb]
  | or f ih =>
    simp only [OneStepFormula.subst, toLindenbaum_or, OneStepFormula.eval_or]
    exact le_antisymm (iSup_le fun i ↦ (ih i.down).symm ▸
        le_iSup (fun j ↦ (f j).eval val (lindGen hscott)) i.down)
      (iSup_le fun i ↦ le_trans (le_of_eq (ih i).symm) (le_iSup (fun j : ULift.{max u_Ψ w} _ ↦
        toLindenbaum hscott (OneStepFormula.subst.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax} (fun p ↦
          gmlOfCoherentSet.{u_Ψ, w, v_ax} (Quotient.out (s := lindSetoid Ψ Ax) (val p)))
          (f j.down))) ⟨i⟩))
  | mod o args =>
    simp only [OneStepFormula.subst, OneStepFormula.eval_mod]
    rw [← lindGen_toLindenbaum hscott]; congr 2; ext i
    exact toLindenbaum_subst_gl hscott val (args i)

private lemma lindStr_hm (hscott : Ax.ProvesScottCont Ψ) (r : Ax.Rule)
    (val : Ax.Phi → LindenbaumFrame Ψ Ax)
    (hprem : ∀ p ∈ (Ax.rule r).premises, p.1.eval val ≤ p.2.eval val) :
    (Ax.rule r).concl.1.eval val (lindGen hscott) ≤
      (Ax.rule r).concl.2.eval val (lindGen hscott) := by
  let σ : Ax.Phi → GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity :=
    fun p ↦ gmlOfCoherentSet.{u_Ψ, w, v_ax} (Quotient.out (s := lindSetoid Ψ Ax) (val p))
  have hprem' : ∀ p ∈ (Ax.rule r).premises,
      GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax
        (GL.subst.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax} σ p.1)
        (GL.subst.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax} σ p.2) := fun p hp ↦ by
    rw [lem_vdash_init hscott, toLindenbaum_subst_gl hscott, toLindenbaum_subst_gl hscott]
    exact hprem p hp
  have hd := GMLDerivation.rule r σ hprem'
  rwa [lem_vdash_init hscott, toLindenbaum_subst_oneStep hscott,
    toLindenbaum_subst_oneStep hscott] at hd

/-- Structure map `ℓ : L(LindenbaumFrame) ⟶ LindenbaumFrame`. -/
noncomputable def lindStr (hscott : Ax.ProvesScottCont Ψ) :
    (axFunctor.{u_Ψ, u_Φ, w, v_ax, u_r} Op arity Ax).obj (Frm.of (LindenbaumFrame Ψ Ax)) ⟶
      Frm.of (LindenbaumFrame Ψ Ax) :=
  Frm.ofHom (AxFrame.lift Ax (lindGen hscott) (lindStr_hm hscott))

@[simp] theorem lindStr_of_toLindenbaum (hscott : Ax.ProvesScottCont Ψ) (o : Op)
    (args : Fin (arity o) → GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity) :
    lindStr hscott (AxFrame.of Ax ⟨o, fun i ↦ toLindenbaum hscott (args i)⟩) =
      toLindenbaum hscott (.mod o args) := by
  dsimp only [lindStr]
  exact (AxFrame.lift_of Ax (lindGen hscott) (lindStr_hm hscott) ⟨o, _⟩).trans
    (lindGen_toLindenbaum hscott o args)

end LindenbaumFrame

/-- The Lindenbaum–Tarski `axFunctor`-algebra `(LindenbaumFrame Ψ Ax, ℓ)`. -/
@[expose] noncomputable def lindenbaumAlg (Ψ : Type u_Ψ) {Op : Type w} {arity : Op → ℕ}
    {Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity} (hscott : Ax.ProvesScottCont Ψ) :
    Endofunctor.Algebra (axFunctor.{u_Ψ, u_Φ, w, v_ax, u_r} Op arity Ax) where
  a := Frm.of (LindenbaumFrame Ψ Ax)
  str := LindenbaumFrame.lindStr hscott

/-- Freeness of `lindenbaumAlg Ψ hscott`: every valuation `v₀ : Ψ → A.a` extends uniquely to an
`axFunctor`-algebra morphism `lindenbaumAlg Ψ hscott ⟶ A`. -/
theorem lindenbaum_universal (hscott : Ax.ProvesScottCont Ψ)
    (A : Endofunctor.Algebra (axFunctor.{u_Ψ, u_Φ, w, v_ax, u_r} Op arity Ax)) (v₀ : Ψ → A.a) :
    ∃! h : lindenbaumAlg Ψ hscott ⟶ A,
      ∀ p : Ψ, h.f (LindenbaumFrame.toLindenbaum hscott (.var p)) = v₀ p := by
  let evalGML : GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity → A.a := algEval A v₀
  let hfun : LindenbaumFrame Ψ Ax → A.a :=
    Quotient.lift (s := lindSetoid Ψ Ax)
      (fun S ↦ evalGML (gmlOfCoherentSet.{u_Ψ, w, v_ax} S))
      fun _ _ (h : GMLDerivation.{u_Φ, u_Ψ, w, max u_Ψ w, v_ax, u_r} Ψ Ax _ _ ∧ _) ↦
        le_antisymm (algEval_mono_of_derivation A v₀ h.1) (algEval_mono_of_derivation A v₀ h.2)
  have hto : ∀ φ : GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity,
      hfun (LindenbaumFrame.toLindenbaum hscott φ) = evalGML φ := fun φ ↦
    let h := LindenbaumFrame.toLindenbaum_equiv hscott φ
    le_antisymm (algEval_mono_of_derivation A v₀ h.2) (algEval_mono_of_derivation A v₀ h.1)
  let hhom : FrameHom (LindenbaumFrame Ψ Ax) A.a :=
    { toFun := hfun
      map_top' := by rw [← LindenbaumFrame.toLindenbaum_top hscott, hto]; rfl
      map_inf' := fun a b ↦ by
        rw [← LindenbaumFrame.toLindenbaum_out hscott a,
          ← LindenbaumFrame.toLindenbaum_out hscott b,
          ← LindenbaumFrame.toLindenbaum_and, hto, hto, hto]; rfl
      map_sSup' := fun T ↦ by
        have hq_out : ∀ q : LindenbaumFrame Ψ Ax,
            hfun q = evalGML (gmlOfCoherentSet.{u_Ψ, w, v_ax}
              (Quotient.out (s := lindSetoid Ψ Ax) q)) := fun q ↦
          congrArg hfun (Quotient.out_eq (s := lindSetoid Ψ Ax) q).symm
        refine le_antisymm (iSup_le fun c ↦ ?_) (sSup_le fun _ ⟨q, hq, hqeq⟩ ↦ ?_)
        · obtain ⟨q, hq, hcq⟩ := Set.mem_iUnion₂.mp c.down.2
          exact le_trans (le_iSup (fun d : ULift.{v_ax}
              ↥(Quotient.out (s := lindSetoid Ψ Ax) q) ↦ evalGML d.down.1.toGML) ⟨⟨c.down.1, hcq⟩⟩)
            (le_trans (le_of_eq (hq_out q).symm) (le_sSup ⟨q, hq, rfl⟩))
        · subst hqeq
          exact le_trans (le_of_eq (hq_out q)) (iSup_le fun c ↦ le_iSup (fun d : ULift.{v_ax}
              ↥(⋃ r ∈ T, Quotient.out (s := lindSetoid Ψ Ax) r) ↦ evalGML d.down.1.toGML)
            ⟨⟨c.down.1, Set.mem_iUnion₂.mpr ⟨q, hq, c.down.2⟩⟩⟩) }
  let halg : lindenbaumAlg Ψ hscott ⟶ A :=
    { f := Frm.ofHom hhom
      h := by
        apply Frm.hom_ext; apply AxFrame.frameHom_ext; rintro ⟨o, args⟩
        let args' : Fin (arity o) → LindenbaumFrame Ψ Ax := args
        change A.str (axMap Ax hhom (AxFrame.of Ax ⟨o, args'⟩)) =
          hhom (LindenbaumFrame.lindStr hscott (AxFrame.of Ax ⟨o, args'⟩))
        have hlind : (LindenbaumFrame.lindStr hscott) (AxFrame.of Ax ⟨o, args'⟩) =
            LindenbaumFrame.lindGen hscott ⟨o, args'⟩ :=
          AxFrame.lift_of Ax (LindenbaumFrame.lindGen hscott)
            (LindenbaumFrame.lindStr_hm hscott) ⟨o, args'⟩
        have hrhs : hhom (LindenbaumFrame.lindStr hscott (AxFrame.of Ax ⟨o, args'⟩)) =
            A.str (AxFrame.of Ax ⟨o, fun i ↦ evalGML (gmlOfCoherentSet.{u_Ψ, w, v_ax}
              (Quotient.out (s := lindSetoid Ψ Ax) (args' i)))⟩) :=
          (congrArg hhom hlind).trans (hto _)
        have hargs : (fun i ↦ hhom (args' i)) = fun i ↦ evalGML
            (gmlOfCoherentSet.{u_Ψ, w, v_ax} (Quotient.out (s := lindSetoid Ψ Ax) (args' i))) :=
          funext fun i ↦ ((hto _).symm.trans (congrArg hfun
            (LindenbaumFrame.toLindenbaum_out hscott (args' i)))).symm
        exact ((congrArg A.str (axMap_of Ax hhom ⟨o, args'⟩)).trans
          (congrArg (fun a : Fin (arity o) → ↑A.a ↦ A.str (AxFrame.of Ax ⟨o, a⟩)) hargs)).trans
          hrhs.symm }
  refine ⟨halg, fun p ↦ hto (.var p), fun g hg ↦ ?_⟩
  let gf : FrameHom (LindenbaumFrame Ψ Ax) A.a := g.f.hom
  have hg_eval : ∀ φ : GML.{u_Ψ, w, max u_Ψ w v_ax} Ψ Op arity,
      gf (LindenbaumFrame.toLindenbaum hscott φ) = evalGML φ := fun φ ↦ by
    induction φ with
    | top => rw [LindenbaumFrame.toLindenbaum_top]; exact map_top gf
    | var p => exact hg p
    | and _ _ ih₁ ih₂ => rw [LindenbaumFrame.toLindenbaum_and, map_inf gf, ih₁, ih₂]; rfl
    | or _ ih => rw [LindenbaumFrame.toLindenbaum_or, map_iSup gf]; exact iSup_congr fun i ↦ ih i
    | mod o args ih =>
      rw [← LindenbaumFrame.lindStr_of_toLindenbaum hscott]
      have hcomm := congrArg (fun k : _ ⟶ A.a ↦ k (AxFrame.of Ax ⟨o, fun i ↦
        LindenbaumFrame.toLindenbaum hscott (args i)⟩)) g.h
      change A.str (axMap Ax gf (AxFrame.of Ax ⟨o, _⟩)) =
        gf ((LindenbaumFrame.lindStr hscott) (AxFrame.of Ax ⟨o, _⟩)) at hcomm
      rw [axMap_of] at hcomm
      exact hcomm.symm.trans (congrArg (fun a : Fin (arity o) → ↑A.a ↦
        A.str (AxFrame.of Ax ⟨o, a⟩)) (funext ih))
  ext x; let x' : LindenbaumFrame Ψ Ax := x; change gf x' = hhom x'
  exact (congrArg gf (LindenbaumFrame.toLindenbaum_out hscott x').symm).trans
    ((hg_eval _).trans ((hto _).symm.trans
      (congrArg hhom (LindenbaumFrame.toLindenbaum_out hscott x').symm).symm))

/-- Lemma `lem:init`: for empty `Ψ` and `Ax.ProvesScottCont Ψ`, `lindenbaumAlg Ψ hscott` is
initial in `Endofunctor.Algebra (axFunctor.{u_Ψ, u_Φ, w, v_ax, u_r} Op arity Ax)`. -/
noncomputable def lindenbaum_isInitial (Ψ : Type u_Ψ) [IsEmpty Ψ]
    (hscott : Ax.ProvesScottCont Ψ) : Limits.IsInitial (lindenbaumAlg Ψ hscott) :=
  Limits.IsInitial.ofUniqueHom (fun A ↦ (lindenbaum_universal hscott A isEmptyElim).choose)
    (fun A g ↦ (lindenbaum_universal hscott A isEmptyElim).choose_spec.2 g (fun p ↦ isEmptyElim p))

end NormalFormAndLindenbaum

end Derivations

/-! ### Counterexamples to unrestricted initiality (`lem:init`) -/

section InitialityCounterexamples

/-- Without boundedness/Scott-continuity, `Endofunctor.Algebra (axFunctor Λ Ax)` on `Frm.{u}`
need not admit any initial object: here `Λ` has one unary modality `λ_X a = a 0` on `𝟭 TopCat`
and `Ax` is empty, so `IsSoundAx Λ Ax` holds, yet Cantor's theorem rules out an initial algebra. -/
theorem erratum_lem_init_empty_ax_no_initial :
    let Λ : GeometricModalSig.{u, u + 1, u, 0} (𝟭 TopCat.{u}) (𝟭 TopCat.{u}) :=
      { Op := PUnit.{1}, arity := fun _ ↦ 1,
        lifting := fun _ ↦ { app := fun _ a ↦ a 0, naturality := fun _ _ ↦ rfl } }
    let Ax : OneStepSystem.{0, 0, 0, 0} Λ.Op Λ.arity :=
      { Phi := PEmpty, Rule := PEmpty, rule := PEmpty.elim }
    IsSoundAx Λ Ax ∧
      IsEmpty (Σ A : Endofunctor.Algebra (axFunctor Λ.Op Λ.arity Ax), Limits.IsInitial A) := by
  intro Λ Ax
  refine ⟨fun _ r ↦ r.elim, ⟨fun ⟨A, hinit⟩ ↦ ?_⟩⟩
  have : IsIso A.str := Endofunctor.Algebra.Initial.str_isIso hinit
  let G := Σ _ : PUnit.{1}, Fin 1 → A.a
  let toGen : A.a → G := fun x ↦ ⟨(), fun _ ↦ x⟩
  have htoGen_inj : Function.Injective toGen := fun x y h ↦
    congrFun (eq_of_heq (Sigma.ext_iff.mp h).2) 0
  let emb : Set A.a → FreeGenFrame G := fun S ↦ ⨆ x ∈ S, FreeGenFrame.of (toGen x)
  have hemb_inj : Function.Injective emb := fun S₁ S₂ h ↦ by
    ext y
    have hmem : ∀ S : Set A.a, ({toGen y} : Finset G) ∈ emb S ↔ y ∈ S := fun S ↦ by
      change ({toGen y} : Finset G) ∈
        sSup (Set.range fun x ↦ sSup (Set.range fun (_ : x ∈ S) ↦ FreeGenFrame.of (toGen x))) ↔
          y ∈ S
      simp only [FreeGenFrame.mem_sSup, Set.mem_range, exists_exists_eq_and, FreeGenFrame.mem_of,
        Finset.mem_singleton]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ htoGen_inj hxy ▸ hx, fun hy ↦ ⟨y, hy, rfl⟩⟩
    rw [← hmem S₁, ← hmem S₂, h]
  let retract : FrameHom (AxFrame Λ.Op Λ.arity Ax A.a) (FreeGenFrame G) :=
    AxFrame.lift Ax FreeGenFrame.of (fun r ↦ r.elim)
  have hmk_inj : Function.Injective (AxFrame.mkHom Ax (F := A.a)) := by
    have hcomp : retract.comp (AxFrame.mkHom Ax (F := A.a)) = FrameHom.id _ :=
      FreeGenFrame.frameHom_ext fun g ↦ AxFrame.lift_of Ax FreeGenFrame.of (fun r ↦ r.elim) g
    exact fun x y hxy ↦ by
      simpa using (DFunLike.congr_fun hcomp x).symm.trans
        ((congrArg retract hxy).trans (DFunLike.congr_fun hcomp y))
  have hstr_inj : Function.Injective (A.str : AxFrame Λ.Op Λ.arity Ax A.a → A.a) := fun x y h ↦ by
    have hinv := congrArg (inv A.str) h
    change (A.str ≫ inv A.str) x = (A.str ≫ inv A.str) y at hinv; simpa using hinv
  exact Function.cantor_injective (fun S ↦ A.str (AxFrame.mkHom Ax (emb S)))
    (hstr_inj.comp (hmk_inj.comp hemb_inj))

/-- Counterexample for nonempty `Ψ`: when `Ψ = PUnit`, `Op = PEmpty`, `Ax = empty`,
`lindenbaumAlg PUnit hscott` is not initial in `Endofunctor.Algebra (axFunctor Op arity Ax)`. -/
theorem erratum_lindenbaum_nonempty_not_initial :
    let Op := PEmpty.{1}
    let arity : Op → ℕ := PEmpty.elim
    let Ax : OneStepSystem.{0, 0, 0, 0} Op arity :=
      { Phi := PEmpty, Rule := PEmpty, rule := PEmpty.elim }
    have hscott : Ax.ProvesScottCont PUnit.{1} :=
      (oneStepSystem_provesScottCont_iff Ax PUnit.{1}).mpr fun o ↦ o.elim
    ¬ Nonempty (Limits.IsInitial (lindenbaumAlg PUnit.{1} hscott)) := by
  intro Op arity Ax hscott ⟨hinit⟩
  let B : Endofunctor.Algebra (axFunctor.{0, 0, 0, 0, 0} Op arity Ax) :=
    { a := Frm.of Prop, str := Frm.ofHom (AxFrame.lift Ax (fun g ↦ g.1.elim) (fun r ↦ r.elim)) }
  let u₁ := (lindenbaum_universal hscott B (fun _ ↦ True)).choose
  let u₂ := (lindenbaum_universal hscott B (fun _ ↦ False)).choose
  have hu₁ := (lindenbaum_universal hscott B (fun _ ↦ True)).choose_spec.1 ()
  have hu₂ := (lindenbaum_universal hscott B (fun _ ↦ False)).choose_spec.1 ()
  have heq : u₁ = u₂ := hinit.hom_ext u₁ u₂
  have h12 : u₁.f (LindenbaumFrame.toLindenbaum hscott (.var ())) =
      u₂.f (LindenbaumFrame.toLindenbaum hscott (.var ())) :=
    congrArg (fun m : lindenbaumAlg PUnit.{1} hscott ⟶ B ↦
      m.f (LindenbaumFrame.toLindenbaum hscott (.var ()))) heq
  have htf : True = False := hu₁.symm.trans (h12.trans hu₂); exact htf ▸ trivial

end InitialityCounterexamples

/-! ### Algebraic interpretation, `prop:comp4`, Coreflective Lemma, and `thm:cor-com` -/

section Completeness

/-- Specification of a frame-compatible interpretation of `GML` into an `axFunctor`-algebra
`L_init`. -/
structure IsInitialGMLInterp {Ψ : Type u_Ψ} {Op : Type w} {arity : Op → ℕ}
    (Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity)
    (L_init : Endofunctor.Algebra (axFunctor.{u', u_Φ, w, v_ax, u_r} Op arity Ax))
    (interp : GML.{u_Ψ, w, v_gml} Ψ Op arity → L_init.a) : Prop where
  map_top : interp .top = ⊤
  map_and : ∀ φ ψ, interp (.and φ ψ) = interp φ ⊓ interp ψ
  map_or : ∀ {ι : Type v_gml} (f : ι → GML.{u_Ψ, w, v_gml} Ψ Op arity),
    interp (.or f) = ⨆ i, interp (f i)
  map_mod : ∀ o args,
    interp (.mod o args) = L_init.str (AxFrame.of Ax ⟨o, fun i ↦ interp (args i)⟩)

/-- Canonical `IsInitialGMLInterp` for `lindenbaumAlg Ψ hscott` when `Ax.ProvesScottCont Ψ`. -/
theorem lindenbaum_isInitialGMLInterp {Ψ : Type u_Ψ} {Op : Type w} {arity : Op → ℕ}
    {Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity} (hscott : Ax.ProvesScottCont Ψ) :
    IsInitialGMLInterp Ax (lindenbaumAlg Ψ hscott) (LindenbaumFrame.toLindenbaum hscott) where
  map_top := LindenbaumFrame.toLindenbaum_top hscott
  map_and := LindenbaumFrame.toLindenbaum_and hscott
  map_or := LindenbaumFrame.toLindenbaum_or hscott
  map_mod o args := (LindenbaumFrame.lindStr_of_toLindenbaum hscott o args).symm

/-- Algebraic interpretation `⦇φ⦈_A := i_A(⟦φ⟧)` in an `axFunctor`-algebra `A`. -/
noncomputable def algInterp {Ψ : Type u_Ψ} {Op : Type w} {arity : Op → ℕ}
    {Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Op arity}
    {L_init : Endofunctor.Algebra (axFunctor.{u', u_Φ, w, v_ax, u_r} Op arity Ax)}
    (hinit : Limits.IsInitial L_init)
    (interp : GML.{u_Ψ, w, v_gml} Ψ Op arity → L_init.a)
    (A : Endofunctor.Algebra (axFunctor.{u', u_Φ, w, v_ax, u_r} Op arity Ax))
    (φ : GML.{u_Ψ, w, v_gml} Ψ Op arity) : A.a :=
  (hinit.to A).f (interp φ)

/-- Identity `eq:int-alg-coalg`: `⟦φ⟧^X = ⦇φ⦈_{X⁺}` in the complex algebra of a `T`-coalgebra. -/
theorem algInterp_eq_eval {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{max u w}}
    {T : C ⥤ C} (Λ : GeometricModalSig.{max u w, u', v', w} U_Top T)
    {Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Λ.Op Λ.arity} (hsound : IsSoundAx Λ Ax)
    {Ψ : Type u_Ψ} [IsEmpty Ψ]
    {L_init : Endofunctor.Algebra (axFunctor.{u, u_Φ, w, v_ax, u_r} Λ.Op Λ.arity Ax)}
    (hinit : Limits.IsInitial L_init)
    {interp : GML.{u_Ψ, w, v_gml} Ψ Λ.Op Λ.arity → L_init.a}
    (hinterp : IsInitialGMLInterp Ax L_init interp)
    (X : GeometricModel U_Top T Ψ) (φ : GML.{u_Ψ, w, v_gml} Ψ Λ.Op Λ.arity) :
    φ.eval Λ X = algInterp hinit interp (ComplexAlgebra Λ hsound X.coalg) φ := by
  let i := hinit.to (ComplexAlgebra Λ hsound X.coalg)
  change φ.eval Λ X = i.f (interp φ)
  induction φ with
  | top => rw [GML.eval_top, hinterp.map_top, map_top i.f.hom]; rfl
  | var p => exact isEmptyElim p
  | and _ _ ih₁ ih₂ => rw [GML.eval_and, hinterp.map_and, map_inf i.f.hom, ih₁, ih₂]; rfl
  | or _ ih =>
    rw [GML.eval_or, hinterp.map_or, map_iSup i.f.hom]; exact iSup_congr fun j ↦ ih j
  | mod o args ih =>
    rw [GML.eval_mod, hinterp.map_mod]
    have hcomm : (ComplexAlgebra Λ hsound X.coalg).str
        (AxFrame.of Ax ⟨o, fun j ↦ i.f (interp (args j))⟩) =
        i.f (L_init.str (AxFrame.of Ax ⟨o, fun j ↦ interp (args j)⟩)) := by
      have h1 := congrArg (fun k : _ ⟶ (ComplexAlgebra Λ hsound X.coalg).a ↦
        k (AxFrame.of Ax ⟨o, fun j ↦ interp (args j)⟩)) i.h
      change (ComplexAlgebra Λ hsound X.coalg).str
        (axMap Ax i.f.hom (AxFrame.of Ax ⟨o, fun j ↦ interp (args j)⟩)) =
        i.f (L_init.str (AxFrame.of Ax ⟨o, fun j ↦ interp (args j)⟩)) at h1
      rwa [axMap_of] at h1
    exact (congrArg (fun a ↦ Opens.comap (U_Top.map X.coalg.str).hom
      ((Λ.lifting o).app X.coalg.V a)) (funext ih)).trans
      ((complexAlgebra_str_of Λ hsound X.coalg o _).symm.trans hcomm)

/-- Proposition `prop:comp4`: for empty `Ψ`, if there exist a `T`-coalgebra `X` and an `L`-algebra
morphism `h : X⁺ ⟶ L_init`, then `φ ⊩_T ψ → φ ⊢ ψ`. -/
theorem prop_comp4 {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{max u w}}
    {T : C ⥤ C} (Λ : GeometricModalSig.{max u w, u', v', w} U_Top T)
    {Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Λ.Op Λ.arity} (hsound : IsSoundAx Λ Ax)
    {Ψ : Type u_Ψ} [IsEmpty Ψ]
    {L_init : Endofunctor.Algebra (axFunctor.{u, u_Φ, w, v_ax, u_r} Λ.Op Λ.arity Ax)}
    (hinit : Limits.IsInitial L_init)
    {interp : GML.{u_Ψ, w, max v v_ax} Ψ Λ.Op Λ.arity → L_init.a}
    (hinterp : IsInitialGMLInterp Ax L_init interp)
    (hder : ∀ φ ψ, GMLDerivation.{u_Φ, u_Ψ, w, v, v_ax, u_r} Ψ Ax φ ψ ↔ interp φ ≤ interp ψ)
    (X : Endofunctor.Coalgebra T) (h : ComplexAlgebra Λ hsound X ⟶ L_init)
    {φ ψ : GML.{u_Ψ, w, max v v_ax} Ψ Λ.Op Λ.arity}
    (hsem : SemConseq Λ φ ψ) : GMLDerivation.{u_Φ, u_Ψ, w, v, v_ax, u_r} Ψ Ax φ ψ := by
  let i : L_init ⟶ ComplexAlgebra Λ hsound X := hinit.to (ComplexAlgebra Λ hsound X)
  have hcomp : i ≫ h = 𝟙 L_init := hinit.hom_ext (i ≫ h) (𝟙 L_init)
  let Xmod : GeometricModel U_Top T Ψ := ⟨X, isEmptyElim⟩
  have heval : φ.eval Λ Xmod ≤ ψ.eval Λ Xmod := hsem Xmod
  rw [algInterp_eq_eval Λ hsound hinit hinterp Xmod φ,
    algInterp_eq_eval Λ hsound hinit hinterp Xmod ψ] at heval
  have hle : h.f (i.f (interp φ)) ≤ h.f (i.f (interp ψ)) := OrderHomClass.mono h.f.hom heval
  have hid : ∀ x : L_init.a, h.f (i.f x) = x := fun x ↦ by change (i ≫ h).f x = x; rw [hcomp]; rfl
  rw [hid, hid] at hle; exact (hder φ ψ).mpr hle

/-- Proposition `prop:comp4` specialized to `lindenbaumAlg Ψ hscott` for empty `Ψ` and
Scott-continuous `Ax`. -/
theorem prop_comp4_lindenbaum {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{max u w}}
    {T : C ⥤ C} (Λ : GeometricModalSig.{max u w, u', v', w} U_Top T)
    {Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Λ.Op Λ.arity} (hsound : IsSoundAx Λ Ax)
    {Ψ : Type u} [IsEmpty Ψ] (hscott : Ax.ProvesScottCont Ψ) (X : Endofunctor.Coalgebra T)
    (h : ComplexAlgebra Λ hsound X ⟶ lindenbaumAlg Ψ hscott)
    {φ ψ : GML.{u, w, max u w v_ax} Ψ Λ.Op Λ.arity} (hsem : SemConseq Λ φ ψ) :
    GMLDerivation.{u_Φ, u, w, max u w, v_ax, u_r} Ψ Ax φ ψ :=
  prop_comp4 Λ hsound (lindenbaum_isInitial Ψ hscott) (lindenbaum_isInitialGMLInterp hscott)
    (LindenbaumFrame.lem_vdash_init hscott) X h hsem

/-- Coreflective Lemma: if `P : ObjectProperty Frm.{u}` has `Coreflective P.ι` and `L` preserves
`P`, every `L`-algebra `(A, α)` is the codomain of an `L`-algebra morphism `(B, β) ⟶ (A, α)` with
`B ∈ P`. -/
noncomputable def coreflective_algebra_lift (P : ObjectProperty Frm.{u}) [Coreflective P.ι]
    (L : Frm.{u} ⥤ Frm.{u}) (hP : ∀ F, P F → P (L.obj F)) (A : Endofunctor.Algebra L) :
    Σ (B : P.FullSubcategory) (β : L.obj (P.ι.obj B) ⟶ P.ι.obj B),
      (⟨P.ι.obj B, β⟩ : Endofunctor.Algebra L) ⟶ A :=
  let B : P.FullSubcategory := (coreflector P.ι).obj A.a
  let adj := coreflectorAdjunction P.ι
  let c : P.ι.obj B ⟶ A.a := adj.counit.app A.a
  let LB : P.FullSubcategory := ⟨L.obj (P.ι.obj B), hP B.obj B.property⟩
  let β_sub : LB ⟶ B := (adj.homEquiv LB A.a) (L.map c ≫ A.str)
  let β : L.obj (P.ι.obj B) ⟶ P.ι.obj B := P.ι.map β_sub
  let f : (⟨P.ι.obj B, β⟩ : Endofunctor.Algebra L) ⟶ A :=
    { f := c
      h := by
        change L.map c ≫ A.str = P.ι.map β_sub ≫ adj.counit.app A.a
        exact ((adj.homEquiv LB A.a).symm_apply_apply _).symm }
  ⟨B, β, f⟩

/-- Theorem `thm:cor-com` (general initial-algebra form): completeness of `GML(Ψ, Λ, Ax)` wrt
`Coalgebra T` when `L` restricts to a coreflective subcategory `P` whose objects are spatial and
dually equivalent (`E`, `isoOpn`) to `D ⥤ C` with `T`-restriction `isoT` and `ρ` an isomorphism on
`D`. -/
theorem thm_cor_com_of_initial {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{max u w}} {T : C ⥤ C}
    (Λ : GeometricModalSig.{max u w, u', v', w} U_Top T)
    {Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Λ.Op Λ.arity} (hsound : IsSoundAx Λ Ax)
    {Ψ : Type u_Ψ} [IsEmpty Ψ]
    {L_init : Endofunctor.Algebra (axFunctor.{u, u_Φ, w, v_ax, u_r} Λ.Op Λ.arity Ax)}
    (hinit : Limits.IsInitial L_init)
    {interp : GML.{u_Ψ, w, max v v_ax} Ψ Λ.Op Λ.arity → L_init.a}
    (hinterp : IsInitialGMLInterp Ax L_init interp)
    (hder : ∀ φ ψ, GMLDerivation.{u_Φ, u_Ψ, w, v, v_ax, u_r} Ψ Ax φ ψ ↔ interp φ ≤ interp ψ)
    (P : ObjectProperty Frm.{max u w}) [Coreflective P.ι]
    (D : Type u_D) [Category.{v_D} D] (U_D : D ⥤ C) (T_D : D ⥤ D)
    (isoT : T_D ⋙ U_D ≅ U_D ⋙ T)
    (hP : ∀ F, P F → P ((axFunctor.{u, u_Φ, w, v_ax, u_r} Λ.Op Λ.arity Ax).obj F))
    (E : D ≌ P.FullSubcategoryᵒᵖ)
    (isoOpn : U_D.op ⋙ opnFunctor U_Top ≅ E.functor.leftOp ⋙ P.ι)
    (hρ : ∀ Y : D, IsIso ((soundNatTrans Λ hsound).app (Opposite.op (U_D.obj Y))))
    {φ ψ : GML.{u_Ψ, w, max v v_ax} Ψ Λ.Op Λ.arity}
    (hsem : SemConseq Λ φ ψ) : GMLDerivation.{u_Φ, u_Ψ, w, v, v_ax, u_r} Ψ Ax φ ψ := by
  let L := axFunctor.{u, u_Φ, w, v_ax, u_r} Λ.Op Λ.arity Ax
  obtain ⟨B, β, c_alg⟩ := coreflective_algebra_lift P L hP L_init
  let Y : D := E.inverse.obj (Opposite.op B)
  let e : B ≅ (E.functor.obj Y).unop := (E.counitIso.app (Opposite.op B)).unop
  let θ : P.ι.obj B ≅ (opnFunctor U_Top).obj (Opposite.op (U_D.obj Y)) :=
    P.ι.mapIso e ≪≫ isoOpn.symm.app (Opposite.op Y)
  let ρY := (soundNatTrans Λ hsound).app (Opposite.op (U_D.obj Y))
  have hρY : IsIso ρY := hρ Y
  let invρ := @inv _ _ _ _ ρY hρY
  let m_Frm : P.ι.obj (E.functor.obj (T_D.obj Y)).unop ⟶ P.ι.obj (E.functor.obj Y).unop :=
    isoOpn.inv.app (Opposite.op (T_D.obj Y)) ≫ (opnFunctor U_Top).map (isoT.inv.app Y).op ≫
    invρ ≫ L.map (isoOpn.hom.app (Opposite.op Y)) ≫ L.map (P.ι.map e.inv) ≫ β ≫ P.ι.map e.hom
  let m_sub := P.fullyFaithfulι.preimage m_Frm
  let γ_D : Y ⟶ T_D.obj Y := E.fullyFaithfulFunctor.preimage m_sub.op
  let X : Endofunctor.Coalgebra T := ⟨U_D.obj Y, U_D.map γ_D ≫ isoT.hom.app Y⟩
  have hθ : L.map θ.inv ≫ β = (ComplexAlgebra Λ hsound X).str ≫ θ.inv := by
    have hmap : P.ι.map ((E.functor.leftOp).map γ_D.op) = m_Frm := by
      change P.ι.map (E.functor.map γ_D).unop = m_Frm
      rw [E.fullyFaithfulFunctor.map_preimage m_sub.op]; exact P.fullyFaithfulι.map_preimage m_Frm
    have h1 : (U_D.op ⋙ opnFunctor U_Top).map γ_D.op ≫ isoOpn.hom.app (Opposite.op Y) =
        isoOpn.hom.app (Opposite.op (T_D.obj Y)) ≫ m_Frm := hmap ▸ isoOpn.hom.naturality γ_D.op
    have hθinv : θ.inv = isoOpn.hom.app (Opposite.op Y) ≫ P.ι.map e.inv := rfl
    have hcomap_θ : (opnFunctor U_Top).map (U_D.map γ_D).op ≫ θ.inv =
        (opnFunctor U_Top).map (isoT.inv.app Y).op ≫ invρ ≫
          L.map (isoOpn.hom.app (Opposite.op Y)) ≫ L.map (P.ι.map e.inv) ≫ β := by
      calc (opnFunctor U_Top).map (U_D.map γ_D).op ≫ θ.inv
          = ((U_D.op ⋙ opnFunctor U_Top).map γ_D.op ≫ isoOpn.hom.app (Opposite.op Y)) ≫
              P.ι.map e.inv := by rw [hθinv, Category.assoc]; rfl
        _ = (isoOpn.hom.app (Opposite.op (T_D.obj Y)) ≫ m_Frm) ≫ P.ι.map e.inv := by rw [h1]
        _ = (opnFunctor U_Top).map (isoT.inv.app Y).op ≫ invρ ≫ L.map (isoOpn.hom.app
              (Opposite.op Y)) ≫ L.map (P.ι.map e.inv) ≫ β := by
            simp only [m_Frm, Category.assoc, Iso.hom_inv_id_app_assoc, ← P.ι.map_comp,
              e.hom_inv_id, P.ι.map_id, Category.comp_id]
    have h2 : (opnFunctor U_Top).map (isoT.hom.app Y).op ≫
        (opnFunctor U_Top).map (isoT.inv.app Y).op = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, ← op_comp, Iso.inv_hom_id_app, op_id,
        CategoryTheory.Functor.map_id]
    change L.map θ.inv ≫ β =
      (ρY ≫ (opnFunctor U_Top).map (U_D.map γ_D ≫ isoT.hom.app Y).op) ≫ θ.inv
    rw [op_comp, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, hcomap_θ,
      ← Category.assoc ((opnFunctor U_Top).map (isoT.hom.app Y).op), h2, Category.id_comp,
      ← Category.assoc ρY, @IsIso.hom_inv_id _ _ _ _ ρY hρY, Category.id_comp, hθinv, L.map_comp,
      Category.assoc]
  let θalg : ComplexAlgebra Λ hsound X ⟶ ⟨P.ι.obj B, β⟩ := ⟨θ.inv, hθ⟩
  exact prop_comp4 Λ hsound hinit hinterp hder X (θalg ≫ c_alg) hsem

/-- Theorem `thm:cor-com` specialized to `Ax.ProvesScottCont` and `PEmpty.{u + 1}` with
`L_init = lindenbaumAlg PEmpty.{u + 1} hscott`. -/
theorem thm_cor_com {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{max u w}} {T : C ⥤ C}
    (Λ : GeometricModalSig.{max u w, u', v', w} U_Top T)
    {Ax : OneStepSystem.{u_Φ, w, v_ax, u_r} Λ.Op Λ.arity} (hsound : IsSoundAx Λ Ax)
    (hscott : Ax.ProvesScottCont PEmpty.{u + 1})
    (P : ObjectProperty Frm.{max u w}) [Coreflective P.ι]
    (D : Type u_D) [Category.{v_D} D] (U_D : D ⥤ C) (T_D : D ⥤ D)
    (isoT : T_D ⋙ U_D ≅ U_D ⋙ T)
    (hP : ∀ F, P F → P ((axFunctor.{u, u_Φ, w, v_ax, u_r} Λ.Op Λ.arity Ax).obj F))
    (E : D ≌ P.FullSubcategoryᵒᵖ)
    (isoOpn : U_D.op ⋙ opnFunctor U_Top ≅ E.functor.leftOp ⋙ P.ι)
    (hρ : ∀ Y : D, IsIso ((soundNatTrans Λ hsound).app (Opposite.op (U_D.obj Y))))
    {φ ψ : GML.{u, w, max u w v_ax} PEmpty.{u + 1} Λ.Op Λ.arity}
    (hsem : SemConseq Λ φ ψ) :
    GMLDerivation.{u_Φ, u, w, max u w, v_ax, u_r} PEmpty.{u + 1} Ax φ ψ :=
  thm_cor_com_of_initial Λ hsound (lindenbaum_isInitial PEmpty.{u + 1} hscott)
    (lindenbaum_isInitialGMLInterp hscott) (LindenbaumFrame.lem_vdash_init hscott)
    P D U_D T_D isoT hP E isoOpn hρ hsem

end Completeness

end Papers.arxiv_1903_08837
