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

public import Papers.arxiv_1903_08837.MonotoneFunctor
public import Papers.arxiv_1903_08837.AxiomsCompleteness
import PaperLib.Order.Frame.CompletelyRegularIdeal
import all Papers.arxiv_1903_08837.Defs
import all Papers.arxiv_1903_08837.AxiomsCompleteness

/-!
# Soundness and Completeness of Monotone Geometric Modal Logic

Formalizes Example `exm:mon-ax` (`L1821-1865`) and Example `exm:mon-com` (`L2139-2148`) of
`cgl-lmcs-revision1.tex` (`arXiv:1903.08837v7`, LMCS 18(4:10),
2022) under standard Lean axioms: the one-step axiom system `monSystem` for monotone geometric
modal logic `M`, soundness of `(m₁)`–`(m₆)` with respect to `monSig` (`monSystem_isSound`,
including `eq:D3-sound` and `(m₆)` via compactness in `CompHaus`), the natural isomorphism
`axFunctor ... monSystem ≅ monFrameFunctor` (`axFunctorMonIso`), transport of `KRFrmProp`
invariance and `etaNatIso` duality to `axFunctor`, derivability of congruence from `(m₁)` and
`(m₄)` (`mon_derivation_mono`, `mon_derivation_congruence`), Scott-continuity derivability
(`monSystem_provesScottCont`), and soundness and completeness of `M` with respect to
`Endofunctor.Coalgebra monNbhdFunctor` (`mon_gml_sound_and_complete`), together with consistency
and nontrivial model witnesses.

## Main definitions

* `MonPhi`, `MonRule`, `glSup`, `monDirPremises`, `monRule`, `monSystem`: metavariables, rule
  indices `(m₁)`–`(m₆)` with directedness-witness premises for `(m₃)` and `(m₆)`, and the
  one-step axiom system `monSystem` (`exm:mon-ax`).
* `axFrameEquivMonFrame`, `axFunctorMonIso`, `axKRFrmFunctor`, `axKRFrmIsoMonKRFrm`,
  `axEtaNatIso`: order/frame isomorphism between `AxFrame ... monSystem F` and `MonFrame F`,
  natural isomorphism `axFunctor ... monSystem ≅ monFrameFunctor`, restriction to `KRFrmCat`, and
  transported duality `axEtaNatIso`.
* `MonGeometricDerivation`: congruence-free geometric derivation system with `(m₁)`–`(m₆)`.

## Main results

* `monBox_sSup_directed_open`, `monDiamond_sSup_directed_open`, `monSystem_isSound`: soundness of
  `monSystem` with respect to `monSig` (`exm:mon-ax`, `eq:D3-sound`).
* `axFunctor_preserves_KRFrmProp`, `rhoApp_eq_axToMon_comp_eta`, `soundNatTrans_mon_isIso`:
  preservation of compact regular frames and isomorphism of `soundNatTrans` components.
* `mon_derivation_box_mono`, `mon_derivation_diamond_mono`, `mon_derivation_mono`,
  `mon_derivation_congruence`, `monSystem_provesScottCont`: monotonicity and redundancy of
  congruence rules (`exm:mon-com`), plus Scott-continuity derivability.
* `mon_gml_sound`, `mon_gml_complete`, `mon_gml_sound_and_complete`, `mon_gml_consistent`,
  `mon_gml_nontrivial_model_witness`: soundness, completeness (`exm:mon-com`), consistency, and
  nontrivial two-point coalgebra witness for monotone geometric modal logic `M`.

## Source correspondence

`cgl-lmcs-revision1.tex` (`arXiv:1903.08837v7`, §5.1–§5.2):
* §5.1 `exm:mon-ax` (`L1821-1865`, `eq:D3-sound` at `L1850-1861`, functor `M` at `L1863-1864`):
  `MonPhi`, `MonRule`, `monDirPremises`, `monRule`, `monSystem`, `monBox_sSup_directed_open`,
  `monDiamond_sSup_directed_open`, `monSystem_isSound`, `axFrameEquivMonFrame`, `axFunctorMonIso`.
* §5.2 `exm:mon-com` (`L2139-2148`, congruence remark at `L2142-2143`, applying `thm:cor-com`):
  `mon_derivation_mono`, `MonGeometricDerivation`, `mon_derivation_congruence`,
  `monSystem_provesScottCont`, `axFunctor_preserves_KRFrmProp`, `axEtaNatIso`,
  `soundNatTrans_mon_isIso`, `mon_gml_sound`, `mon_gml_complete`, `mon_gml_sound_and_complete`.

## Formalization notes

None.

## References

* N. Bezhanishvili, J. de Groot, and Y. Venema, *Coalgebraic Geometric Logic: Basic Theory*,
  `arXiv:1903.08837v7`, LMCS 18(4:10), 2022, DOI: `10.46298/LMCS-18(4:10)2022`.
* B. F. Chellas, *Modal Logic: An Introduction*, Cambridge University Press, 1980.
* H. H. Hansen, *Monotonic modal logics*, Master's thesis, Institute for Logic, Language and
  Computation, University of Amsterdam, 2003.
-/

public section

namespace Papers.arxiv_1903_08837

open CategoryTheory Order TopologicalSpace Locale

universe u u_Φ u_Ψ w v

/-! ### Monotone one-step axiom system `monSystem` (`exm:mon-ax`) -/

section MonSystem

/-- Metavariables used in the monotone one-step rules `(m₁)`–`(m₆)`. -/
inductive MonPhi : Type (u + 1) where
  | a : MonPhi
  | b : MonPhi
  | dir (I : Type u) (i : I) : MonPhi

/-- Rule indices for the monotone one-step axiomatization `(m₁)`–`(m₆)`. -/
inductive MonRule : Type (u + 1) where
  | m1 : MonRule
  | m2 : MonRule
  | m3 (I : Type u) (hne : Nonempty I) (up : I × I → I) : MonRule
  | m4 : MonRule
  | m5 : MonRule
  | m6 (I : Type u) (hne : Nonempty I) (up : I × I → I) : MonRule

/-- Binary disjunction in `GL.{u_Φ, u} Φ`. -/
@[expose] def glSup {Φ : Type u_Φ} (x y : GL.{u_Φ, u} Φ) : GL.{u_Φ, u} Φ :=
  GL.or fun c : ULift.{u} Bool ↦ if c.down then x else y

private lemma glSup_eval {Φ : Type u_Φ} {F : Type*} [CompleteLattice F] (val : Φ → F)
    (x y : GL.{u_Φ, u} Φ) : (glSup x y).eval val = x.eval val ⊔ y.eval val := by
  change (⨆ c : ULift.{u} Bool, (if c.down then x else y).eval val) = _
  refine le_antisymm (iSup_le fun c ↦ by cases c.down with
    | false => exact le_sup_right | true => exact le_sup_left) (sup_le ?_ ?_)
  · exact le_iSup (fun c : ULift.{u} Bool ↦ (if c.down then x else y).eval val) ⟨true⟩
  · exact le_iSup (fun c : ULift.{u} Bool ↦ (if c.down then x else y).eval val) ⟨false⟩

private lemma oneStepSup_eval {Φ : Type u_Φ} {Op : Type w} {arity : Op → ℕ}
    {F : Type*} {M : Type*} [Order.Frame F] [Order.Frame M] (val : Φ → F)
    (m : (Σ op : Op, Fin (arity op) → F) → M)
    (α β : OneStepFormula.{u_Φ, w, u} Φ Op arity) :
    (OneStepFormula.sup α β).eval val m = α.eval val m ⊔ β.eval val m := by
  change (⨆ c : ULift.{u} Bool, (if c.down then α else β).eval val m) = _
  refine le_antisymm (iSup_le fun c ↦ by cases c.down with
    | false => exact le_sup_right | true => exact le_sup_left) (sup_le ?_ ?_)
  · exact le_iSup (fun c : ULift.{u} Bool ↦ (if c.down then α else β).eval val m) ⟨true⟩
  · exact le_iSup (fun c : ULift.{u} Bool ↦ (if c.down then α else β).eval val m) ⟨false⟩

/-- Directedness-witness premise set for rules `(m₃)` and `(m₆)` indexed by `(I, up)`. -/
@[expose] def monDirPremises (I : Type u) (up : I × I → I) :
    Set (GL.{u + 1, u} MonPhi.{u} × GL.{u + 1, u} MonPhi.{u}) :=
  { p | ∃ i j : I,
    p = (.var (.dir I i), .var (.dir I (up (i, j)))) ∨
    p = (.var (.dir I j), .var (.dir I (up (i, j)))) }

/-- One-step rule assigned to each index `r : MonRule`. -/
@[expose] def monRule :
    MonRule.{u} → OneStepRule.{u + 1, 0, u} MonPhi.{u} MonOp (fun _ ↦ 1)
  | .m1 => ⟨{ (.var .a, .var .b) },
      (.mod .box (fun _ ↦ .var .a), .mod .box (fun _ ↦ .var .b))⟩
  | .m2 => ⟨{ (.and (.var .a) (.var .b), GL.bot) },
      (.and (.mod .box (fun _ ↦ .var .a)) (.mod .diamond (fun _ ↦ .var .b)), OneStepFormula.bot)⟩
  | .m3 I _ up => ⟨monDirPremises I up,
      (.mod .box (fun _ ↦ .or (ι := I) fun i ↦ .var (.dir I i)),
        .or (ι := I) fun i ↦ .mod .box (fun _ ↦ .var (.dir I i)))⟩
  | .m4 => ⟨{ (.var .a, .var .b) },
      (.mod .diamond (fun _ ↦ .var .a), .mod .diamond (fun _ ↦ .var .b))⟩
  | .m5 => ⟨{ (.top, glSup (.var .a) (.var .b)) },
      (.top, OneStepFormula.sup (.mod .box (fun _ ↦ .var .a)) (.mod .diamond (fun _ ↦ .var .b)))⟩
  | .m6 I _ up => ⟨monDirPremises I up,
      (.mod .diamond (fun _ ↦ .or (ι := I) fun i ↦ .var (.dir I i)),
        .or (ι := I) fun i ↦ .mod .diamond (fun _ ↦ .var (.dir I i)))⟩

/-- The monotone one-step axiom system `(m₁)`–`(m₆)` (`exm:mon-ax`). -/
@[expose] def monSystem : OneStepSystem.{u + 1, 0, u, u + 1} MonOp (fun _ ↦ 1) :=
  ⟨MonPhi.{u}, MonRule.{u}, monRule.{u}⟩

end MonSystem

/-! ### Soundness of `monSystem` (`exm:mon-ax`, `eq:D3-sound`) -/

section MonSoundness

private lemma monDirPremises_directed {L : Type*} [CompleteLattice L] {I : Type u}
    (hne : Nonempty I) (up : I × I → I) (val : MonPhi.{u} → L)
    (hprem : ∀ p ∈ monDirPremises I up, p.1.eval val ≤ p.2.eval val) :
    (Set.range (fun i : I ↦ val (.dir I i))).Nonempty ∧
      DirectedOn (· ≤ ·) (Set.range (fun i : I ↦ val (.dir I i))) :=
  ⟨⟨val (.dir I hne.some), hne.some, rfl⟩, by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨val (.dir I (up (i, j))), ⟨up (i, j), rfl⟩,
      hprem _ ⟨i, j, Or.inl rfl⟩, hprem _ ⟨i, j, Or.inr rfl⟩⟩⟩

/-- Soundness equation `eq:D3-sound`: `⊡ (⋃↑ A) ⊆ ⋃↑ { ⊡ a | a ∈ A }` in `D_kh X`. -/
theorem monBox_sSup_directed_open {X : CompHaus.{u}}
    {A : Set (Opens (compHausToTop.obj X))} (hne : A.Nonempty) (hdir : DirectedOn (· ≤ ·) A) :
    dboxOpen (sSup A) ≤ ⨆ a ∈ A, dboxOpen a := by
  have hsc0 : monBoxLifting.{u}.IsScottCont := monSig_isScottCont.{u} .box
  have hsc := hsc0 0 X (fun _ ↦ ⊥) A hne hdir
  simp only [monBoxLifting_app, Function.update_self] at hsc; exact hsc.le

/-- Soundness of `(m₆)`: `◈ (⋃↑ A) ⊆ ⋃↑ { ◈ a | a ∈ A }` in `D_kh X`. -/
theorem monDiamond_sSup_directed_open {X : CompHaus.{u}}
    {A : Set (Opens (compHausToTop.obj X))} (hne : A.Nonempty) (hdir : DirectedOn (· ≤ ·) A) :
    ddiamondOpen (sSup A) ≤ ⨆ a ∈ A, ddiamondOpen a := by
  have hsc0 : monDiamondLifting.{u}.IsScottCont := monSig_isScottCont.{u} .diamond
  have hsc := hsc0 0 X (fun _ ↦ ⊥) A hne hdir
  simp only [monDiamondLifting_app, Function.update_self] at hsc; exact hsc.le

private lemma monSig_eval_eq (X : CompHaus.{u})
    (val : MonPhi.{u} → Opens (compHausToTop.obj X))
    (α : OneStepFormula.{u + 1, 0, u} MonPhi.{u} MonOp (fun _ ↦ 1)) :
    OneStepFormula.eval (Op := monSig.{u}.Op) (arity := monSig.{u}.arity) val
        (fun g ↦ (monSig.{u}.lifting g.1).app X g.2) α =
      OneStepFormula.eval (Op := MonOp) (arity := fun _ ↦ 1) val
        (fun g : Σ _ : MonOp, Fin 1 → Opens (compHausToTop.obj X) ↦
          (monSig.{u}.lifting g.1).app X g.2) α := rfl

/-- Soundness of `monSystem` with respect to `monSig` (`exm:mon-ax`). -/
theorem monSystem_isSound : IsSoundAx monSig.{u} monSystem.{u} := by
  refine (isSoundAx_iff monSig.{u} monSystem.{u}).mpr fun X (r : MonRule.{u})
      (val : MonPhi.{u} → Opens (compHausToTop.obj X)) hprem ↦ ?_
  cases r with
  | m1 =>
    have hle : val .a ≤ val .b := by
      simpa only [monSystem, monRule, GL.eval_var] using
        hprem (.var .a, .var .b) (Set.mem_singleton _)
    dsimp only [monSystem, monRule]; rw [monSig_eval_eq, monSig_eval_eq]
    rw [OneStepFormula.eval_mod, OneStepFormula.eval_mod]
    simp only [GL.eval_var, monSig_lifting_box, monBoxLifting_app]
    exact fun W hW ↦ W.mem_of_subset hW fun _ hx ↦ hle hx
  | m2 =>
    have hbot : val .a ⊓ val .b ≤ ⊥ := by
      simpa only [monSystem, monRule, GL.eval_and, GL.eval_var, GL.eval_bot] using
        hprem (.and (.var .a) (.var .b), GL.bot) (Set.mem_singleton _)
    dsimp only [monSystem, monRule]; rw [monSig_eval_eq, monSig_eval_eq]
    rw [OneStepFormula.eval_and, OneStepFormula.eval_mod, OneStepFormula.eval_mod,
      OneStepFormula.eval_bot]
    simp only [GL.eval_var, monSig_lifting_box, monSig_lifting_diamond,
      monBoxLifting_app, monDiamondLifting_app]
    intro W ⟨hWa, hWnb⟩; exfalso; apply hWnb
    exact W.mem_of_subset hWa fun _ hxa hxb ↦ hbot ⟨hxa, hxb⟩
  | m3 I hne up =>
    obtain ⟨hAne, hAdir⟩ := monDirPremises_directed hne up val (by exact hprem)
    have hle := monBox_sSup_directed_open (X := X) hAne hAdir
    dsimp only [monSystem, monRule]; rw [monSig_eval_eq, monSig_eval_eq]
    rw [OneStepFormula.eval_mod, OneStepFormula.eval_or, GL.eval_or]
    simp only [OneStepFormula.eval_mod, GL.eval_var, monSig_lifting_box, monBoxLifting_app]
    rw [← sSup_range]
    exact hle.trans (iSup₂_le fun _ ⟨i, hi⟩ ↦
      hi ▸ le_iSup (fun j : I ↦ dboxOpen (val (.dir I j))) i)
  | m4 =>
    have hle : val .a ≤ val .b := by
      simpa only [monSystem, monRule, GL.eval_var] using
        hprem (.var .a, .var .b) (Set.mem_singleton _)
    dsimp only [monSystem, monRule]; rw [monSig_eval_eq, monSig_eval_eq]
    rw [OneStepFormula.eval_mod, OneStepFormula.eval_mod]
    simp only [GL.eval_var, monSig_lifting_diamond, monDiamondLifting_app]
    exact fun W hWa hWb ↦ hWa (W.mem_of_subset hWb (Set.compl_subset_compl.mpr fun _ hx ↦ hle hx))
  | m5 =>
    have htop : ⊤ ≤ val .a ⊔ val .b := by
      simpa only [monSystem, monRule, GL.eval_top, glSup_eval, GL.eval_var] using
        hprem (.top, glSup (.var .a) (.var .b)) (Set.mem_singleton _)
    dsimp only [monSystem, monRule]; rw [monSig_eval_eq, monSig_eval_eq]
    rw [OneStepFormula.eval_top, oneStepSup_eval, OneStepFormula.eval_mod, OneStepFormula.eval_mod]
    simp only [GL.eval_var, monSig_lifting_box, monSig_lifting_diamond,
      monBoxLifting_app, monDiamondLifting_app]
    intro W _
    let W' : MonNbhd X := W
    by_cases hWb : (val .b : Set (compHausToTop.obj X))ᶜ ∈ W'
    · refine Opens.mem_sup.mpr (Or.inl ?_)
      exact W'.mem_of_subset hWb fun x hxb ↦ (htop (Opens.mem_top x)).resolve_right hxb
    · exact Opens.mem_sup.mpr (Or.inr hWb)
  | m6 I hne up =>
    obtain ⟨hAne, hAdir⟩ := monDirPremises_directed hne up val (by exact hprem)
    have hle := monDiamond_sSup_directed_open (X := X) hAne hAdir
    dsimp only [monSystem, monRule]; rw [monSig_eval_eq, monSig_eval_eq]
    rw [OneStepFormula.eval_mod, OneStepFormula.eval_or, GL.eval_or]
    simp only [OneStepFormula.eval_mod, GL.eval_var, monSig_lifting_diamond, monDiamondLifting_app]
    rw [← sSup_range]
    exact hle.trans (iSup₂_le fun _ ⟨i, hi⟩ ↦
      hi ▸ le_iSup (fun j : I ↦ ddiamondOpen (val (.dir I j))) i)

end MonSoundness

/-! ### Natural isomorphism `axFunctor ... monSystem ≅ monFrameFunctor` and duality -/

section FunctorIso

private noncomputable def axToMonHom (F : Type u) [Order.Frame F] :
    FrameHom (AxFrame MonOp (fun _ ↦ 1) monSystem.{u} F) (MonFrame F) :=
  AxFrame.lift monSystem.{u}
    (fun g ↦ match g.1 with
      | .box => MonFrame.box (g.2 0)
      | .diamond => MonFrame.diamond (g.2 0))
    fun (r : MonRule.{u}) (val : MonPhi.{u} → F) hprem ↦ by
      cases r with
      | m1 =>
        have hle : val .a ≤ val .b := by
          simpa only [monSystem, monRule, GL.eval_var] using
            hprem (.var .a, .var .b) (Set.mem_singleton _)
        dsimp only [monSystem, monRule]
        rw [OneStepFormula.eval_mod, OneStepFormula.eval_mod]; simp only [GL.eval_var]
        exact MonFrame.box_mono hle
      | m2 =>
        have hbot : val .a ⊓ val .b = ⊥ := le_bot_iff.mp <| by
          simpa only [monSystem, monRule, GL.eval_and, GL.eval_var, GL.eval_bot] using
            hprem (.and (.var .a) (.var .b), GL.bot) (Set.mem_singleton _)
        dsimp only [monSystem, monRule]
        rw [OneStepFormula.eval_and, OneStepFormula.eval_mod, OneStepFormula.eval_mod,
          OneStepFormula.eval_bot]; simp only [GL.eval_var]
        exact (MonFrame.box_inf_diamond_eq_bot hbot).le
      | m3 I hne up =>
        obtain ⟨hAne, hAdir⟩ := monDirPremises_directed hne up val (by exact hprem)
        dsimp only [monSystem, monRule]
        rw [OneStepFormula.eval_mod, OneStepFormula.eval_or, GL.eval_or]
        simp only [OneStepFormula.eval_mod, GL.eval_var]
        rw [← sSup_range, MonFrame.box_sSup_directed hAne hAdir]
        exact iSup₂_le fun _ ⟨i, hi⟩ ↦ hi ▸ le_iSup (fun j ↦ MonFrame.box (val (.dir I j))) i
      | m4 =>
        have hle : val .a ≤ val .b := by
          simpa only [monSystem, monRule, GL.eval_var] using
            hprem (.var .a, .var .b) (Set.mem_singleton _)
        dsimp only [monSystem, monRule]
        rw [OneStepFormula.eval_mod, OneStepFormula.eval_mod]; simp only [GL.eval_var]
        exact MonFrame.diamond_mono hle
      | m5 =>
        have htop : val .a ⊔ val .b = ⊤ := top_unique <| by
          simpa only [monSystem, monRule, GL.eval_top, glSup_eval, GL.eval_var] using
            hprem (.top, glSup (.var .a) (.var .b)) (Set.mem_singleton _)
        dsimp only [monSystem, monRule]
        rw [OneStepFormula.eval_top, oneStepSup_eval, OneStepFormula.eval_mod,
          OneStepFormula.eval_mod]; simp only [GL.eval_var]
        exact (MonFrame.box_sup_diamond_eq_top htop).ge
      | m6 I hne up =>
        obtain ⟨hAne, hAdir⟩ := monDirPremises_directed hne up val (by exact hprem)
        dsimp only [monSystem, monRule]
        rw [OneStepFormula.eval_mod, OneStepFormula.eval_or, GL.eval_or]
        simp only [OneStepFormula.eval_mod, GL.eval_var]
        rw [← sSup_range, MonFrame.diamond_sSup_directed hAne hAdir]
        exact iSup₂_le fun _ ⟨i, hi⟩ ↦ hi ▸ le_iSup (fun j ↦ MonFrame.diamond (val (.dir I j))) i

private lemma axFrame_le_of_rule {F : Type u} [Order.Frame F] (r : MonRule.{u})
    (val : MonPhi.{u} → F)
    (hprem : ∀ p ∈ (monRule.{u} r).premises, p.1.eval val ≤ p.2.eval val) :
    (monRule.{u} r).concl.1.eval val (AxFrame.of monSystem.{u}) ≤
      (monRule.{u} r).concl.2.eval val (AxFrame.of monSystem.{u}) := by
  have hmk : AxFrame.mkHom monSystem.{u} (F := F) = FreeGenFrame.lift (AxFrame.of monSystem.{u}) :=
    FreeGenFrame.frameHom_ext fun g ↦
      (AxFrame.mkHom_of monSystem.{u} g).trans (FreeGenFrame.lift_of _ g).symm
  have heval : ∀ α : OneStepFormula.{u + 1, 0, u} MonPhi.{u} MonOp (fun _ ↦ 1),
      AxFrame.mkHom monSystem.{u} (α.evalFree val) = α.eval val (AxFrame.of monSystem.{u}) :=
    fun α ↦ by rw [hmk, OneStepFormula.lift_evalFree]
  rw [← heval, ← heval]
  exact GenPresentedFrame.mkHom_le_of_relOfLE ⟨r, val, hprem, rfl⟩

private lemma axFrame_mod_sSup_directed {F : Type u} [Order.Frame F] (o : MonOp)
    (A : Set F) (hne : A.Nonempty) (hdir : DirectedOn (· ≤ ·) A) :
    AxFrame.of monSystem.{u} ⟨o, fun _ ↦ sSup A⟩ ≤
      ⨆ a ∈ A, AxFrame.of monSystem.{u} ⟨o, fun _ ↦ a⟩ := by
  classical
  let I : Type u := ↥A
  have hIne : Nonempty I := ⟨⟨hne.some, hne.some_mem⟩⟩
  let up : I × I → I := fun p ↦ ⟨(hdir p.1.1 p.1.2 p.2.1 p.2.2).choose,
    (hdir p.1.1 p.1.2 p.2.1 p.2.2).choose_spec.1⟩
  let val : MonPhi.{u} → F
    | .dir J i => if h : J = I then (h ▸ i).1 else ⊥
    | _ => ⊥
  have hval : ∀ i : I, val (.dir I i) = i.1 := fun i ↦ by
    dsimp only [val]; split_ifs with h <;> [rfl; exact absurd rfl h]
  have hprem : ∀ p ∈ monDirPremises I up, p.1.eval val ≤ p.2.eval val := by
    rintro p ⟨i, j, rfl | rfl⟩
    · simp only [GL.eval_var, hval]; exact (hdir i.1 i.2 j.1 j.2).choose_spec.2.1
    · simp only [GL.eval_var, hval]; exact (hdir i.1 i.2 j.1 j.2).choose_spec.2.2
  have hlhs : (GL.or (ι := I) fun i ↦ .var (.dir I i)).eval val = sSup A := by
    simp only [GL.eval_or, GL.eval_var, hval]
    exact le_antisymm (iSup_le fun i ↦ le_sSup i.2)
      (sSup_le fun a ha ↦ le_iSup (fun i : I ↦ i.1) ⟨a, ha⟩)
  have hrhs : (⨆ i : I, AxFrame.of monSystem.{u} ⟨o, fun _ ↦ val (.dir I i)⟩) =
      ⨆ a ∈ A, AxFrame.of monSystem.{u} ⟨o, fun _ ↦ a⟩ := by
    refine le_antisymm (iSup_le fun i ↦ ?_) (iSup₂_le fun a ha ↦ ?_)
    · rw [hval]; exact le_biSup (fun a ↦ AxFrame.of monSystem.{u} ⟨o, fun _ ↦ a⟩) i.2
    · exact le_trans (le_of_eq (by rw [hval ⟨a, ha⟩]))
        (le_iSup (fun i : I ↦ AxFrame.of monSystem.{u} ⟨o, fun _ ↦ val (.dir I i)⟩) ⟨a, ha⟩)
  cases o with
  | box =>
    have hr := axFrame_le_of_rule (.m3 I hIne up) val hprem
    simpa only [monRule, OneStepFormula.eval_mod, OneStepFormula.eval_or,
      GL.eval_var, hlhs, hrhs] using hr
  | diamond =>
    have hr := axFrame_le_of_rule (.m6 I hIne up) val hprem
    simpa only [monRule, OneStepFormula.eval_mod, OneStepFormula.eval_or,
      GL.eval_var, hlhs, hrhs] using hr

private noncomputable def monToAxHom (F : Type u) [Order.Frame F] :
    FrameHom (MonFrame F) (AxFrame MonOp (fun _ ↦ 1) monSystem.{u} F) :=
  MonFrame.lift
    (fun x ↦ AxFrame.of monSystem.{u} ⟨.box, fun _ ↦ x⟩)
    (fun x ↦ AxFrame.of monSystem.{u} ⟨.diamond, fun _ ↦ x⟩)
    (fun a x ↦ by
      let val : MonPhi.{u} → F | .a => a ⊓ x | .b => a | .dir _ _ => ⊥
      have hr := axFrame_le_of_rule .m1 val fun p hp ↦ by
        rw [Set.mem_singleton_iff.mp hp]; exact inf_le_left
      simpa only [monRule, OneStepFormula.eval_mod, GL.eval_var] using hr)
    (fun a x hax ↦ le_bot_iff.mp <| by
      let val : MonPhi.{u} → F | .a => a | .b => x | .dir _ _ => ⊥
      have hr := axFrame_le_of_rule .m2 val fun p hp ↦ by
        rw [Set.mem_singleton_iff.mp hp]
        simpa only [GL.eval_and, GL.eval_var, GL.eval_bot, val] using hax.le
      simpa only [monRule, OneStepFormula.eval_and, OneStepFormula.eval_mod,
        OneStepFormula.eval_bot, GL.eval_var] using hr)
    (fun A hne hdir ↦ le_antisymm (axFrame_mod_sSup_directed .box A hne hdir)
      (iSup₂_le fun a ha ↦ by
        let val : MonPhi.{u} → F | .a => a | .b => sSup A | .dir _ _ => ⊥
        have hr := axFrame_le_of_rule .m1 val fun p hp ↦ by
          rw [Set.mem_singleton_iff.mp hp]; exact le_sSup ha
        simpa only [monRule, OneStepFormula.eval_mod, GL.eval_var] using hr))
    (fun a x ↦ by
      let val : MonPhi.{u} → F | .a => a | .b => a ⊔ x | .dir _ _ => ⊥
      have hr := axFrame_le_of_rule .m4 val fun p hp ↦ by
        rw [Set.mem_singleton_iff.mp hp]; exact le_sup_left
      simpa only [monRule, OneStepFormula.eval_mod, GL.eval_var] using hr)
    (fun a x hax ↦ top_unique <| by
      let val : MonPhi.{u} → F | .a => a | .b => x | .dir _ _ => ⊥
      have hr := axFrame_le_of_rule .m5 val fun p hp ↦ by
        rw [Set.mem_singleton_iff.mp hp]
        simpa only [GL.eval_top, glSup_eval, GL.eval_var, val] using hax.symm.le
      simpa only [monRule, OneStepFormula.eval_top, oneStepSup_eval,
        OneStepFormula.eval_mod, GL.eval_var] using hr)
    (fun A hne hdir ↦ le_antisymm (axFrame_mod_sSup_directed .diamond A hne hdir)
      (iSup₂_le fun a ha ↦ by
        let val : MonPhi.{u} → F | .a => a | .b => sSup A | .dir _ _ => ⊥
        have hr := axFrame_le_of_rule .m4 val fun p hp ↦ by
          rw [Set.mem_singleton_iff.mp hp]; exact le_sSup ha
        simpa only [monRule, OneStepFormula.eval_mod, GL.eval_var] using hr))

private lemma axToMonHom_of_box {F : Type u} [Order.Frame F] (a : Fin 1 → F) :
    axToMonHom F (AxFrame.of monSystem.{u} ⟨.box, a⟩) = MonFrame.box (a 0) :=
  AxFrame.lift_of monSystem.{u} _ _ ⟨.box, a⟩

private lemma axToMonHom_of_diamond {F : Type u} [Order.Frame F] (a : Fin 1 → F) :
    axToMonHom F (AxFrame.of monSystem.{u} ⟨.diamond, a⟩) = MonFrame.diamond (a 0) :=
  AxFrame.lift_of monSystem.{u} _ _ ⟨.diamond, a⟩

private lemma monToAxHom_box {F : Type u} [Order.Frame F] (a : F) :
    monToAxHom F (MonFrame.box a) = AxFrame.of monSystem.{u} ⟨.box, fun _ ↦ a⟩ :=
  MonFrame.lift_box _ _ _ _ _ _ _ _ a

private lemma monToAxHom_diamond {F : Type u} [Order.Frame F] (a : F) :
    monToAxHom F (MonFrame.diamond a) = AxFrame.of monSystem.{u} ⟨.diamond, fun _ ↦ a⟩ :=
  MonFrame.lift_diamond _ _ _ _ _ _ _ _ a

private lemma monToAxHom_comp_axToMonHom (F : Type u) [Order.Frame F] :
    (monToAxHom F).comp (axToMonHom F) = FrameHom.id _ := by
  apply AxFrame.frameHom_ext; rintro ⟨o, a⟩
  have ha : a = fun _ ↦ a 0 := funext fun i ↦ congrArg a (Subsingleton.elim i 0)
  cases o with
  | box =>
    change monToAxHom F (axToMonHom F (AxFrame.of monSystem.{u} ⟨.box, a⟩)) =
      AxFrame.of monSystem.{u} ⟨.box, a⟩
    rw [axToMonHom_of_box, monToAxHom_box, ← ha]
  | diamond =>
    change monToAxHom F (axToMonHom F (AxFrame.of monSystem.{u} ⟨.diamond, a⟩)) =
      AxFrame.of monSystem.{u} ⟨.diamond, a⟩
    rw [axToMonHom_of_diamond, monToAxHom_diamond, ← ha]

private lemma axToMonHom_comp_monToAxHom (F : Type u) [Order.Frame F] :
    (axToMonHom F).comp (monToAxHom F) = FrameHom.id _ := by
  apply MonFrame.ext_hom <;> intro a
  · change axToMonHom F (monToAxHom F (MonFrame.box a)) = MonFrame.box a
    rw [monToAxHom_box, axToMonHom_of_box]
  · change axToMonHom F (monToAxHom F (MonFrame.diamond a)) = MonFrame.diamond a
    rw [monToAxHom_diamond, axToMonHom_of_diamond]

/-- Order isomorphism between `AxFrame ... monSystem F` and `MonFrame F`. -/
noncomputable def axFrameEquivMonFrame (F : Type u) [Order.Frame F] :
    AxFrame MonOp (fun _ ↦ 1) monSystem.{u} F ≃o MonFrame F :=
  { toFun := axToMonHom F, invFun := monToAxHom F,
    left_inv := DFunLike.congr_fun (monToAxHom_comp_axToMonHom F),
    right_inv := DFunLike.congr_fun (axToMonHom_comp_monToAxHom F),
    map_rel_iff' {x y} := by
      have hx : monToAxHom F (axToMonHom F x) = x :=
        DFunLike.congr_fun (monToAxHom_comp_axToMonHom F) x
      have hy : monToAxHom F (axToMonHom F y) = y :=
        DFunLike.congr_fun (monToAxHom_comp_axToMonHom F) y
      exact ⟨fun hxy ↦ hx ▸ hy ▸ OrderHomClass.mono (monToAxHom F) hxy,
        fun hxy ↦ OrderHomClass.mono (axToMonHom F) hxy⟩ }

@[simp] theorem axFrameEquivMonFrame_of_box {F : Type u} [Order.Frame F] (a : Fin 1 → F) :
    axFrameEquivMonFrame F (AxFrame.of monSystem.{u} ⟨.box, a⟩) = MonFrame.box (a 0) :=
  axToMonHom_of_box a

@[simp] theorem axFrameEquivMonFrame_of_diamond {F : Type u} [Order.Frame F] (a : Fin 1 → F) :
    axFrameEquivMonFrame F (AxFrame.of monSystem.{u} ⟨.diamond, a⟩) = MonFrame.diamond (a 0) :=
  axToMonHom_of_diamond a

@[simp] theorem axFrameEquivMonFrame_symm_box {F : Type u} [Order.Frame F] (a : F) :
    (axFrameEquivMonFrame F).symm (MonFrame.box a) =
      AxFrame.of monSystem.{u} ⟨.box, fun _ ↦ a⟩ :=
  monToAxHom_box a

@[simp] theorem axFrameEquivMonFrame_symm_diamond {F : Type u} [Order.Frame F] (a : F) :
    (axFrameEquivMonFrame F).symm (MonFrame.diamond a) =
      AxFrame.of monSystem.{u} ⟨.diamond, fun _ ↦ a⟩ :=
  monToAxHom_diamond a

/-- Natural isomorphism `axFunctor ... monSystem ≅ monFrameFunctor` in `Frm.{u}`
(`exm:mon-ax`, `L1863-1864`). -/
noncomputable def axFunctorMonIso :
    axFunctor.{u, u + 1, 0, u, u + 1} MonOp (fun _ ↦ 1) monSystem.{u} ≅ monFrameFunctor.{u} :=
  NatIso.ofComponents
    (fun F ↦
      { hom := Frm.ofHom (axToMonHom F), inv := Frm.ofHom (monToAxHom F),
        hom_inv_id := Frm.hom_ext (monToAxHom_comp_axToMonHom F),
        inv_hom_id := Frm.hom_ext (axToMonHom_comp_monToAxHom F) })
    fun {F G} f ↦ by
      apply Frm.hom_ext; apply AxFrame.frameHom_ext; rintro ⟨o, a⟩
      cases o with
      | box =>
        change axToMonHom G (axMap monSystem.{u} f.hom (AxFrame.of monSystem.{u} ⟨.box, a⟩)) =
          monFrameMap f.hom (axToMonHom F (AxFrame.of monSystem.{u} ⟨.box, a⟩))
        rw [axMap_of, axToMonHom_of_box, axToMonHom_of_box, monFrameMap_box]; rfl
      | diamond =>
        change axToMonHom G
            (axMap monSystem.{u} f.hom (AxFrame.of monSystem.{u} ⟨.diamond, a⟩)) =
          monFrameMap f.hom (axToMonHom F (AxFrame.of monSystem.{u} ⟨.diamond, a⟩))
        rw [axMap_of, axToMonHom_of_diamond, axToMonHom_of_diamond, monFrameMap_diamond]; rfl

private lemma isRegularFrame_of_orderIso {L M : Type u} [Order.Frame L] [Order.Frame M]
    (e : L ≃o M) [Order.IsRegularFrame L] : Order.IsRegularFrame M := by
  let f : FrameHom L M :=
    { toFun := e, map_inf' := map_inf e, map_top' := map_top e,
      map_sSup' := fun s ↦ by rw [map_sSup e, sSup_image] }
  refine ⟨fun y ↦ le_antisymm ?_ (sSup_le fun _ h ↦ h.le)⟩
  have hx : e.symm y = sSup {b : L | Order.RatherBelow b (e.symm y)} :=
    Order.IsRegularFrame.eq_sSup_ratherBelow (e.symm y)
  have hy : f (e.symm y) = y := e.apply_symm_apply y
  conv_lhs => rw [← hy, hx, map_sSup]
  refine sSup_le ?_; rintro _ ⟨b, hb, rfl⟩
  have hrb : Order.RatherBelow (f b) y := by simpa only [hy] using f.map_ratherBelow hb
  exact le_sSup hrb

/-- Preservation of `Locale.KRFrmProp` by `axFunctor ... monSystem`. -/
theorem axFunctor_preserves_KRFrmProp (F : Frm.{u}) (hF : Locale.KRFrmProp F) :
    Locale.KRFrmProp
      ((axFunctor.{u, u + 1, 0, u, u + 1} MonOp (fun _ ↦ 1) monSystem.{u}).obj F) :=
  let _ : Order.IsCompactFrame F := hF.1
  let _ : Order.IsRegularFrame F := hF.2
  ⟨Order.IsCompactFrame.of_orderIso (axFrameEquivMonFrame F).symm,
   isRegularFrame_of_orderIso (axFrameEquivMonFrame F).symm⟩

/-- Restriction of `axFunctor ... monSystem` to `Locale.KRFrmCat.{u}`. -/
noncomputable def axKRFrmFunctor : Locale.KRFrmCat.{u} ⥤ Locale.KRFrmCat.{u} where
  obj L := ⟨(axFunctor.{u, u + 1, 0, u, u + 1} MonOp (fun _ ↦ 1) monSystem.{u}).obj L.obj,
    axFunctor_preserves_KRFrmProp L.obj L.property⟩
  map f := ObjectProperty.homMk
    ((axFunctor.{u, u + 1, 0, u, u + 1} MonOp (fun _ ↦ 1) monSystem.{u}).map f.hom)
  map_id L := ObjectProperty.hom_ext _
    ((axFunctor.{u, u + 1, 0, u, u + 1} MonOp (fun _ ↦ 1) monSystem.{u}).map_id L.obj)
  map_comp f g := ObjectProperty.hom_ext _
    ((axFunctor.{u, u + 1, 0, u, u + 1} MonOp (fun _ ↦ 1) monSystem.{u}).map_comp f.hom g.hom)

/-- Natural isomorphism `axKRFrmFunctor ≅ monKRFrmFunctor` on `Locale.KRFrmCat.{u}`. -/
noncomputable def axKRFrmIsoMonKRFrm : axKRFrmFunctor.{u} ≅ monKRFrmFunctor.{u} :=
  NatIso.ofComponents
    (fun L ↦ ObjectProperty.isoMk Locale.KRFrmProp (axFunctorMonIso.{u}.app L.obj))
    fun f ↦ ObjectProperty.hom_ext _ (axFunctorMonIso.{u}.hom.naturality f.hom)

/-- Transported natural isomorphism `monNbhdFunctor ⋙ compHausToKRFrmOp ≅ compHausToKRFrmOp ⋙
axKRFrmFunctor.op`. -/
noncomputable def axEtaNatIso :
    monNbhdFunctor.{u} ⋙ Locale.compHausToKRFrmOp.{u} ≅
      Locale.compHausToKRFrmOp.{u} ⋙ axKRFrmFunctor.{u}.op :=
  NatIso.ofComponents
    (fun X ↦ etaNatIso.{u}.app X ≪≫
      (axKRFrmIsoMonKRFrm.{u}.app (Locale.compHausToKRFrmOp.{u}.obj X).unop).op)
    fun {X Y} f ↦ by
      have h1 := etaNatIso.{u}.hom.naturality f
      have h2 : (Locale.compHausToKRFrmOp.{u} ⋙ monKRFrmFunctor.{u}.op).map f ≫
          (axKRFrmIsoMonKRFrm.{u}.hom.app (Locale.compHausToKRFrmOp.{u}.obj Y).unop).op =
          (axKRFrmIsoMonKRFrm.{u}.hom.app (Locale.compHausToKRFrmOp.{u}.obj X).unop).op ≫
            (Locale.compHausToKRFrmOp.{u} ⋙ axKRFrmFunctor.{u}.op).map f := by
        dsimp only [Functor.comp_map, Functor.op_map]; rw [← op_comp, ← op_comp]
        exact congrArg Quiver.Hom.op
          (axKRFrmIsoMonKRFrm.{u}.hom.naturality (Locale.compHausToKRFrmOp.{u}.map f).unop).symm
      change (monNbhdFunctor.{u} ⋙ Locale.compHausToKRFrmOp.{u}).map f ≫ (etaNatIso.{u}.hom.app Y
        ≫ (axKRFrmIsoMonKRFrm.{u}.hom.app (Locale.compHausToKRFrmOp.{u}.obj Y).unop).op) =
        (etaNatIso.{u}.hom.app X ≫
          (axKRFrmIsoMonKRFrm.{u}.hom.app (Locale.compHausToKRFrmOp.{u}.obj X).unop).op) ≫
          (Locale.compHausToKRFrmOp.{u} ⋙ axKRFrmFunctor.{u}.op).map f
      rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc]

/-- Factorization `ρ_X = η_X ∘ axFunctorMonIso_X` on `Opens X` for `X : CompHaus.{u}`. -/
theorem rhoApp_eq_axToMon_comp_eta (X : CompHaus.{u}) :
    rhoApp monSig.{u} monSystem_isSound.{u} X =
      (axFunctorMonIso.{u}.app (Frm.of (Opens X))).hom ≫ (eta X).hom := by
  apply Frm.hom_ext; apply AxFrame.frameHom_ext; rintro ⟨o, a⟩
  cases o with
  | box =>
    let a' : Fin 1 → Opens X := a
    exact (rhoApp_of monSig.{u} monSystem_isSound.{u} X .box a').trans (by
      change _ = (eta X).hom (axToMonHom (Opens X) (AxFrame.of monSystem.{u} ⟨.box, a'⟩))
      rw [axToMonHom_of_box, eta_hom_box]; rfl)
  | diamond =>
    let a' : Fin 1 → Opens X := a
    exact (rhoApp_of monSig.{u} monSystem_isSound.{u} X .diamond a').trans (by
      change _ = (eta X).hom (axToMonHom (Opens X) (AxFrame.of monSystem.{u} ⟨.diamond, a'⟩))
      rw [axToMonHom_of_diamond, eta_hom_diamond]; rfl)

/-- The component `(soundNatTrans monSig monSystem_isSound).app (op X)` is an isomorphism for
every `X : CompHaus.{u}`. -/
theorem soundNatTrans_mon_isIso (X : CompHaus.{u}) :
    IsIso ((soundNatTrans monSig.{u} monSystem_isSound.{u}).app (Opposite.op X)) := by
  change IsIso (rhoApp monSig.{u} monSystem_isSound.{u} X)
  rw [rhoApp_eq_axToMon_comp_eta X]
  exact (axFunctorMonIso.{u}.app (Frm.of (Opens X)) ≪≫ eta X).isIso_hom

end FunctorIso

/-! ### Monotonicity, congruence, and Scott-continuity derivability (`exm:mon-com`) -/

section DerivationProperties

/-- Monotonicity of `□` derived directly from rule `(m₁)`. -/
theorem mon_derivation_box_mono {Ψ : Type u_Ψ}
    {φ ψ : GML.{u_Ψ, 0, max v u} Ψ MonOp (fun _ ↦ 1)}
    (h : GMLDerivation.{u + 1, u_Ψ, 0, v, u, u + 1} Ψ monSystem.{u} φ ψ) :
    GMLDerivation.{u + 1, u_Ψ, 0, v, u, u + 1} Ψ monSystem.{u}
      (.mod .box (fun _ ↦ φ)) (.mod .box (fun _ ↦ ψ)) :=
  GMLDerivation.rule (Ax := monSystem.{u}) MonRule.m1
    (fun | .a => φ | .b => ψ | .dir _ _ => .top)
    fun p hp ↦ by rw [Set.mem_singleton_iff.mp hp]; exact h

/-- Monotonicity of `◇` derived directly from rule `(m₄)`. -/
theorem mon_derivation_diamond_mono {Ψ : Type u_Ψ}
    {φ ψ : GML.{u_Ψ, 0, max v u} Ψ MonOp (fun _ ↦ 1)}
    (h : GMLDerivation.{u + 1, u_Ψ, 0, v, u, u + 1} Ψ monSystem.{u} φ ψ) :
    GMLDerivation.{u + 1, u_Ψ, 0, v, u, u + 1} Ψ monSystem.{u}
      (.mod .diamond (fun _ ↦ φ)) (.mod .diamond (fun _ ↦ ψ)) :=
  GMLDerivation.rule (Ax := monSystem.{u}) MonRule.m4
    (fun | .a => φ | .b => ψ | .dir _ _ => .top)
    fun p hp ↦ by rw [Set.mem_singleton_iff.mp hp]; exact h

/-- Unary monotonicity rule for `monSystem` derived from `(m₁)` and `(m₄)` without using
`GMLDerivation.mod_congr`. -/
theorem mon_derivation_mono {Ψ : Type u_Ψ} (o : MonOp)
    {φ ψ : Fin 1 → GML.{u_Ψ, 0, max v u} Ψ MonOp (fun _ ↦ 1)}
    (h : ∀ i, GMLDerivation.{u + 1, u_Ψ, 0, v, u, u + 1} Ψ monSystem.{u} (φ i) (ψ i)) :
    GMLDerivation.{u + 1, u_Ψ, 0, v, u, u + 1} Ψ monSystem.{u} (.mod o φ) (.mod o ψ) := by
  have hfun : ∀ a : Fin 1 → GML.{u_Ψ, 0, max v u} Ψ MonOp (fun _ ↦ 1), a = fun _ ↦ a 0 :=
    fun a ↦ funext fun i ↦ congrArg a (Subsingleton.elim i 0)
  rw [hfun φ, hfun ψ]
  cases o with
  | box => exact mon_derivation_box_mono (h 0)
  | diamond => exact mon_derivation_diamond_mono (h 0)

/-- Congruence-free derivation system for `monSystem` (geometric rules plus `(m₁)`–`(m₆)`,
omitting `mod_congr`). -/
inductive MonGeometricDerivation (Ψ : Type u_Ψ) :
    GML.{u_Ψ, 0, u} Ψ MonOp (fun _ ↦ 1) →
    GML.{u_Ψ, 0, u} Ψ MonOp (fun _ ↦ 1) → Prop where
  | refl (φ) : MonGeometricDerivation Ψ φ φ
  | trans {φ ψ χ} :
      MonGeometricDerivation Ψ φ ψ → MonGeometricDerivation Ψ ψ χ → MonGeometricDerivation Ψ φ χ
  | top_right (φ) : MonGeometricDerivation Ψ φ .top
  | inf_left (φ ψ) : MonGeometricDerivation Ψ (.and φ ψ) φ
  | inf_right (φ ψ) : MonGeometricDerivation Ψ (.and φ ψ) ψ
  | inf_intro {φ ψ χ} :
      MonGeometricDerivation Ψ φ ψ → MonGeometricDerivation Ψ φ χ →
      MonGeometricDerivation Ψ φ (.and ψ χ)
  | iSup_intro {ι : Type u}
      (f : ι → GML.{u_Ψ, 0, u} Ψ MonOp (fun _ ↦ 1)) (i : ι) :
      MonGeometricDerivation Ψ (f i) (.or f)
  | iSup_elim {ι : Type u}
      {f : ι → GML.{u_Ψ, 0, u} Ψ MonOp (fun _ ↦ 1)} {ψ} :
      (∀ i, MonGeometricDerivation Ψ (f i) ψ) → MonGeometricDerivation Ψ (.or f) ψ
  | distrib {ι : Type u} (φ)
      (f : ι → GML.{u_Ψ, 0, u} Ψ MonOp (fun _ ↦ 1)) :
      MonGeometricDerivation Ψ (.and φ (.or f)) (.or fun i ↦ .and φ (f i))
  | rule (r : MonRule.{u})
      (σ : MonPhi.{u} → GML.{u_Ψ, 0, u} Ψ MonOp (fun _ ↦ 1)) :
      (∀ p ∈ (monRule.{u} r).premises,
        MonGeometricDerivation Ψ (p.1.subst σ) (p.2.subst σ)) →
      MonGeometricDerivation Ψ
        ((monRule.{u} r).concl.1.subst σ) ((monRule.{u} r).concl.2.subst σ)

/-- Congruence rules for `monSystem` are redundant: `GMLDerivation` coincides with
`MonGeometricDerivation` (`exm:mon-com`, `L2142-2143`). -/
theorem mon_derivation_congruence {Ψ : Type u_Ψ}
    (φ ψ : GML.{u_Ψ, 0, u} Ψ MonOp (fun _ ↦ 1)) :
    GMLDerivation.{u + 1, u_Ψ, 0, u, u, u + 1} Ψ monSystem.{u} φ ψ ↔
      MonGeometricDerivation.{u, u_Ψ} Ψ φ ψ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl φ => exact .refl φ
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | top_right φ => exact .top_right φ
    | inf_left φ ψ => exact .inf_left φ ψ
    | inf_right φ ψ => exact .inf_right φ ψ
    | inf_intro _ _ ih₁ ih₂ => exact .inf_intro ih₁ ih₂
    | iSup_intro f i => exact .iSup_intro f i
    | iSup_elim _ ih => exact .iSup_elim ih
    | distrib φ f => exact .distrib φ f
    | @mod_congr o φ' ψ' _ _ ih₁ _ =>
      have hfun : ∀ a : Fin 1 → GML.{u_Ψ, 0, u} Ψ MonOp (fun _ ↦ 1), a = fun _ ↦ a 0 :=
        fun a ↦ funext fun i ↦ congrArg a (Subsingleton.elim i 0)
      rw [hfun φ', hfun ψ']
      let σ : MonPhi.{u} → GML.{u_Ψ, 0, u} Ψ MonOp (fun _ ↦ 1)
        | .a => φ' 0 | .b => ψ' 0 | .dir _ _ => .top
      cases o with
      | box => exact .rule MonRule.m1 σ fun p hp ↦ by rw [Set.mem_singleton_iff.mp hp]; exact ih₁ 0
      | diamond =>
        exact .rule MonRule.m4 σ fun p hp ↦ by rw [Set.mem_singleton_iff.mp hp]; exact ih₁ 0
    | rule r σ _ ih => exact .rule r σ ih
  · induction h with
    | refl φ => exact .refl φ
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | top_right φ => exact .top_right φ
    | inf_left φ ψ => exact .inf_left φ ψ
    | inf_right φ ψ => exact .inf_right φ ψ
    | inf_intro _ _ ih₁ ih₂ => exact .inf_intro ih₁ ih₂
    | iSup_intro f i => exact .iSup_intro f i
    | iSup_elim _ ih => exact .iSup_elim ih
    | distrib φ f => exact .distrib φ f
    | rule r σ _ ih => exact GMLDerivation.rule (Ax := monSystem.{u}) r σ ih

/-- `monSystem` proves Scott-continuity over `Ψ : Type u` via `(m₁)`, `(m₃)`, `(m₄)`, `(m₆)`. -/
theorem monSystem_provesScottCont (Ψ : Type u) : monSystem.{u}.ProvesScottCont Ψ := by
  rw [oneStepSystem_provesScottCont_iff]
  intro o i a ι hne A hdir
  classical
  have hup : ∀ j : ι, Function.update a i (A j) = fun _ ↦ A j := fun j ↦
    funext fun k ↦ by rw [Subsingleton.elim k i, Function.update_self]
  have hupSup : Function.update a i (.or A) = fun _ ↦ .or A :=
    funext fun k ↦ by rw [Subsingleton.elim k i, Function.update_self]
  rw [hupSup]; simp_rw [hup]
  refine ⟨?_, .iSup_elim fun k ↦ mon_derivation_mono o fun _ ↦ .iSup_intro A k⟩
  let up : ι × ι → ι := fun p ↦ (hdir p.1 p.2).choose
  let σ : MonPhi.{u} → GML.{u, 0, u} Ψ MonOp (fun _ ↦ 1)
    | .a => .top | .b => .top | .dir J k => if h : J = ι then A (h ▸ k) else .top
  have hσ : ∀ k : ι, σ (.dir ι k) = A k := fun k ↦ by
    dsimp only [σ]; split_ifs with h <;> [rfl; exact absurd rfl h]
  have hprem : ∀ p ∈ monDirPremises ι up,
      GMLDerivation.{u + 1, u, 0, u, u, u + 1} Ψ monSystem.{u} (p.1.subst σ) (p.2.subst σ) := by
    rintro p ⟨j, k, rfl | rfl⟩
    · change GMLDerivation.{u + 1, u, 0, u, u, u + 1} Ψ monSystem.{u}
        (σ (.dir ι j)) (σ (.dir ι (up (j, k))))
      rw [hσ j, hσ (up (j, k))]
      exact (hdir j k).choose_spec.1
    · change GMLDerivation.{u + 1, u, 0, u, u, u + 1} Ψ monSystem.{u}
        (σ (.dir ι k)) (σ (.dir ι (up (j, k))))
      rw [hσ k, hσ (up (j, k))]
      exact (hdir j k).choose_spec.2
  have hpre : GMLDerivation.{u + 1, u, 0, u, u, u + 1} Ψ monSystem.{u}
      (.mod o (fun _ ↦ .or A)) (.mod o (fun _ ↦ .or fun k : ULift.{u} ι ↦ A k.down)) :=
    mon_derivation_mono o fun _ ↦
      .iSup_elim fun k ↦ .iSup_intro (fun k' : ULift.{u} ι ↦ A k'.down) ⟨k⟩
  have hpost : GMLDerivation.{u + 1, u, 0, u, u, u + 1} Ψ monSystem.{u}
      (.or fun k : ULift.{u} ι ↦ .mod o (fun _ ↦ A k.down))
      (.or fun k : ι ↦ .mod o (fun _ ↦ A k)) :=
    .iSup_elim fun k ↦ .iSup_intro (fun j : ι ↦ GML.mod o (fun _ ↦ A j)) k.down
  have hrule : GMLDerivation.{u + 1, u, 0, u, u, u + 1} Ψ monSystem.{u}
      (.mod o (fun _ ↦ .or fun k : ULift.{u} ι ↦ A k.down))
      (.or fun k : ULift.{u} ι ↦ .mod o (fun _ ↦ A k.down)) := by
    have hr : GMLDerivation.{u + 1, u, 0, u, u, u + 1} Ψ monSystem.{u}
        (.mod o fun _ ↦ .or fun k : ULift.{u} ι ↦ σ (.dir ι k.down))
        (.or fun k : ULift.{u} ι ↦ .mod o fun _ ↦ σ (.dir ι k.down)) := by
      cases o with
      | box => exact GMLDerivation.rule (Ax := monSystem.{u}) (MonRule.m3 ι hne up) σ hprem
      | diamond => exact GMLDerivation.rule (Ax := monSystem.{u}) (MonRule.m6 ι hne up) σ hprem
    simp only [hσ] at hr; exact hr
  exact .trans hpre (.trans hrule hpost)

end DerivationProperties

/-! ### Soundness and completeness of monotone modal logic `M` (`exm:mon-com`) -/

section Completeness

/-- Soundness of monotone geometric modal logic `M` with respect to `monNbhdFunctor`-models. -/
theorem mon_gml_sound {Ψ : Type u_Ψ}
    {φ ψ : GML.{u_Ψ, 0, max v u} Ψ monSig.{u}.Op monSig.{u}.arity}
    (hd : GMLDerivation.{u + 1, u_Ψ, 0, v, u, u + 1} Ψ monSystem.{u} φ ψ) :
    SemConseq monSig.{u} φ ψ :=
  GMLDerivation.sound monSig.{u} monSystem_isSound.{u} hd

/-- Completeness of monotone geometric modal logic `M` without proposition letters wrt
`monNbhdFunctor`-coalgebras (`exm:mon-com`, `L2139-2148`). -/
theorem mon_gml_complete
    (φ ψ : GML.{u, 0, u} PEmpty.{u + 1} monSig.{u}.Op monSig.{u}.arity)
    (hsem : SemConseq monSig.{u} φ ψ) :
    GMLDerivation.{u + 1, u, 0, u, u, u + 1} PEmpty.{u + 1} monSystem.{u} φ ψ :=
  thm_cor_com
    monSig.{u} monSystem_isSound.{u} (monSystem_provesScottCont.{u} PEmpty.{u + 1})
    Locale.KRFrmProp.{u} CompHaus.{u} (𝟭 CompHaus.{u}) monNbhdFunctor.{u}
    (NatIso.ofComponents (fun X ↦ Iso.refl (monNbhdFunctor.{u}.obj X)) (fun _ ↦ by
      simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
        Iso.refl_hom, Category.comp_id, Category.id_comp]))
    axFunctor_preserves_KRFrmProp.{u} Locale.compHausEquivKRFrmOp.{u}
    (NatIso.ofComponents (fun X ↦ Iso.refl (Frm.of (Opens X.unop))) (fun _ ↦ by rfl))
    (fun Y ↦ soundNatTrans_mon_isIso.{u} Y) hsem

/-- Soundness and completeness of monotone geometric modal logic `M` (`exm:mon-com`). -/
theorem mon_gml_sound_and_complete
    (φ ψ : GML.{u, 0, u} PEmpty.{u + 1} monSig.{u}.Op monSig.{u}.arity) :
    GMLDerivation.{u + 1, u, 0, u, u, u + 1} PEmpty.{u + 1} monSystem.{u} φ ψ ↔
      SemConseq monSig.{u} φ ψ :=
  ⟨mon_gml_sound, mon_gml_complete φ ψ⟩

/-- Non-vacuity / consistency witness: `⊤ ⊢ ⊥` is not derivable in `monSystem`. -/
theorem mon_gml_consistent :
    ¬ GMLDerivation.{u + 1, u, 0, u, u, u + 1} PEmpty.{u + 1} monSystem.{u} .top GML.bot := by
  intro hder
  let X : CompHaus.{u} := CompHaus.of PUnit.{u + 1}
  let topNbhd : MonNbhd X :=
    { carrier := Set.univ
      mem_iff := fun _ ↦ ⟨fun _ ↦ ⟨∅, Set.empty_subset _, isClosed_empty, fun _ _ ↦ trivial⟩,
        fun _ ↦ trivial⟩ }
  let M : GeometricModel compHausToTop.{u} monNbhdFunctor.{u} PEmpty.{u + 1} :=
    ⟨⟨X, CompHausLike.ofHom _ ⟨fun _ ↦ topNbhd, continuous_const⟩⟩, isEmptyElim⟩
  have hle := mon_gml_sound
    (φ := (.top : GML.{u, 0, u} PEmpty.{u + 1} monSig.{u}.Op monSig.{u}.arity))
    (ψ := GML.bot) hder M
  have hmem : (PUnit.unit : X) ∈
      (GML.bot : GML.{u, 0, u} PEmpty.{u + 1} monSig.{u}.Op monSig.{u}.arity).eval
        monSig.{u} M := by
    apply hle; rw [GML.eval_top]; exact Opens.mem_top _
  rw [GML.eval_bot] at hmem; exact hmem

/-- Nontrivial two-point `CompHaus` coalgebra witness over `PUnit.{u + 1} ⊕ PUnit.{u + 1}`
equipped with principal monotone neighborhoods: `□ p` separates `x₁ ≠ x₂`, `◇ p` holds at `x₁`,
and `⊤ ⊢ □ ⊥` is not derivable. -/
theorem mon_gml_nontrivial_model_witness :
    (∃ (M : GeometricModel compHausToTop.{u} monNbhdFunctor.{u} (ULift.{u} Bool))
        (x₁ x₂ : compHausToTop.obj M.coalg.V),
        x₁ ≠ x₂ ∧
        (GML.mod .box (fun _ ↦ .var ⟨true⟩)).models monSig.{u} M x₁ ∧
        ¬ (GML.mod .box (fun _ ↦ .var ⟨true⟩)).models monSig.{u} M x₂ ∧
        (GML.mod .diamond (fun _ ↦ .var ⟨true⟩)).models monSig.{u} M x₁) ∧
      ¬ GMLDerivation.{u + 1, u, 0, u, u, u + 1} PEmpty.{u + 1} monSystem.{u}
        .top (.mod .box (fun _ ↦ .bot)) := by
  let X : CompHaus.{u} := CompHaus.of (PUnit.{u + 1} ⊕ PUnit.{u + 1})
  let x₁ : X := Sum.inl PUnit.unit
  let x₂ : X := Sum.inr PUnit.unit
  have hCases : ∀ x : X, x = x₁ ∨ x = x₂ := fun x ↦ by
    cases x with
    | inl u => cases u; exact Or.inl rfl
    | inr u => cases u; exact Or.inr rfl
  have hAllOpen : ∀ A : Set X, IsOpen A := by
    intro A
    have h1 : ({x₁} : Set X) = ({x₂} : Set X)ᶜ := Set.ext fun x ↦ by
      rcases hCases x with rfl | rfl
      · exact ⟨fun _ ↦ Sum.inl_ne_inr, fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ False.elim (Sum.inr_ne_inl h), fun h ↦ False.elim (h rfl)⟩
    have h2 : ({x₂} : Set X) = ({x₁} : Set X)ᶜ := Set.ext fun x ↦ by
      rcases hCases x with rfl | rfl
      · exact ⟨fun h ↦ False.elim (Sum.inl_ne_inr h), fun h ↦ False.elim (h rfl)⟩
      · exact ⟨fun _ ↦ Sum.inr_ne_inl, fun _ ↦ rfl⟩
    classical
    by_cases hx₁ : x₁ ∈ A <;> by_cases hx₂ : x₂ ∈ A
    · have hEq : A = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
        rcases hCases x with rfl | rfl <;> assumption
      rw [hEq]; exact isOpen_univ
    · have hEq : A = {x₁} := Set.ext fun x ↦ by
        refine ⟨fun hxA ↦ ?_, fun hx ↦ (Set.mem_singleton_iff.mp hx) ▸ hx₁⟩
        rcases hCases x with rfl | rfl
        · rfl
        · exact False.elim (hx₂ hxA)
      rw [hEq, h1]; exact isClosed_singleton.isOpen_compl
    · have hEq : A = {x₂} := Set.ext fun x ↦ by
        refine ⟨fun hxA ↦ ?_, fun hx ↦ (Set.mem_singleton_iff.mp hx) ▸ hx₂⟩
        rcases hCases x with rfl | rfl
        · exact False.elim (hx₁ hxA)
        · rfl
      rw [hEq, h2]; exact isClosed_singleton.isOpen_compl
    · have hEq : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hxA ↦ by
        rcases hCases x with rfl | rfl <;> contradiction
      rw [hEq]; exact isOpen_empty
  let principalNbhd (x₀ : X) : MonNbhd X :=
    { carrier := {S : Set X | x₀ ∈ S}
      mem_iff := fun S ↦
        ⟨fun hx₀ ↦ ⟨{x₀}, Set.singleton_subset_iff.mpr hx₀, isClosed_singleton,
          fun _ hb ↦ hb (Set.mem_singleton x₀)⟩,
        fun ⟨c, hcS, _, hopen⟩ ↦ by
          by_contra hx₀
          have hsub : c ⊆ ({x₀} : Set X)ᶜ := fun y hyc hyx ↦
            hx₀ (hcS (by rw [Set.mem_singleton_iff.mp hyx] at hyc; exact hyc))
          exact False.elim (hopen ⟨{x₀}ᶜ, isClosed_singleton.isOpen_compl⟩ hsub rfl)⟩ }
  let cMap : X → MonNbhd X := fun x ↦ match x with
    | .inl _ => principalNbhd x₁
    | .inr _ => principalNbhd x₂
  have hcCont : Continuous cMap := continuous_def.mpr fun _ _ ↦ hAllOpen _
  let coalg : Endofunctor.Coalgebra monNbhdFunctor.{u} :=
    ⟨X, CompHausLike.ofHom _ ⟨cMap, hcCont⟩⟩
  let U₁ : Opens (compHausToTop.obj X) := ⟨{x₁}, hAllOpen _⟩
  let M : GeometricModel compHausToTop.{u} monNbhdFunctor.{u} (ULift.{u} Bool) :=
    ⟨coalg, fun _ ↦ U₁⟩
  refine ⟨⟨M, x₁, x₂, Sum.inl_ne_inr, ?_, ?_, ?_⟩, fun hder ↦ ?_⟩
  · refine (GML.models_monBox_iff M x₁ _).mpr ?_
    rw [GML.eval_var]
    exact Set.mem_singleton _
  · intro hmem
    have hmem' := (GML.models_monBox_iff M x₂ _).mp hmem
    rw [GML.eval_var] at hmem'
    exact Sum.inr_ne_inl hmem'
  · refine (GML.models_monDiamond_iff M x₁ _).mpr ?_
    intro hmem
    rw [GML.eval_var] at hmem
    exact hmem (Set.mem_singleton _)
  · let M₀ : GeometricModel compHausToTop.{u} monNbhdFunctor.{u} PEmpty.{u + 1} :=
      ⟨coalg, isEmptyElim⟩
    have hle := mon_gml_sound
      (φ := (.top : GML.{u, 0, u} PEmpty.{u + 1} monSig.{u}.Op monSig.{u}.arity))
      (ψ := .mod .box (fun _ ↦ .bot)) hder M₀
    have hmem : (x₁ : compHausToTop.obj M₀.coalg.V) ∈
        (GML.mod .box (fun _ ↦ .bot) :
          GML.{u, 0, u} PEmpty.{u + 1} monSig.{u}.Op monSig.{u}.arity).eval
          monSig.{u} M₀ := by
      apply hle; rw [GML.eval_top]; exact Opens.mem_top _
    change (GML.mod .box (fun _ ↦ .bot)).models monSig.{u} M₀ x₁ at hmem
    have hmem' := (GML.models_monBox_iff M₀ x₁ _).mp hmem
    rw [GML.eval_bot] at hmem'
    exact hmem'

end Completeness

end Papers.arxiv_1903_08837
