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

public import Papers.arxiv_1903_08837.OpenLiftings
public import Papers.arxiv_1903_08837.AxiomsCompleteness
public import PaperLib.Order.Frame.PreframeCoverage
public import PaperLib.Order.Frame.CompactRegular
public import PaperLib.Order.Frame.CompletelyRegularIdeal
import all Papers.arxiv_1903_08837.AxiomsCompleteness

/-!
# The Vietoris Frame Functor and Compact Regularity

Formalizes the Vietoris one-step axiomatization `vietSystem` (`(V₁)`–`(V₁₀)`) of Section 5
(Example 5.5, Example 5.15) of `cgl-lmcs-revision1.tex` (`arXiv:1903.08837v7`),
corresponding to positive modal logic (`[Dun95]`, Section 2) with Scott-continuity and the
Vietoris locale (`[Joh85]`, Section 1): soundness on `CompHaus`, Scott-continuity derivability,
the Vietoris frame `VietorisFrame F`, preservation of regularity (`instIsRegularFrame`) and
compactness (`instIsCompactFrame`) via `PreframeCoverage`, and `vietorisKRFrmFunctor`.

## Main definitions

- `VietPhi`, `VietRule`, `vietSystem`: one-step axiomatization `(V₁)`–`(V₁₀)` over `vietorisSig`.
- `VietorisFrame`, `VietorisFrame.box`, `VietorisFrame.diamond`, `VietorisFrame.lift`: the
  Vietoris frame `V F` and its universal property.
- `VietPrimeRel`, `vietPrimeRel`, `VietFramePrime`, `vietorisFrameFunctor`,
  `vietorisKRFrmFunctor`: join-semilattice presentation `V' F` and endofunctors on `Frm` and
  `Locale.KRFrmCat`.

## Main results

- `vietSystem_isSound`, `vietSystem_provesScottCont`, `vietorisFrame_nontrivial`,
  `vietorisKRFrmFunctor_nonvacuous`: soundness on `CompHaus`, Scott-continuity, and non-vacuity.
- `VietorisFrame.instIsRegularFrame`, `vietorisFrameEquivPrime`,
  `VietorisFrame.instIsCompactFrame`: preservation of regularity and compactness via
  `PresentedSupFrame.liftPreframe` (`[JohVic06]`).

## Source correspondence

- `cgl-lmcs-revision1.tex` (`arXiv:1903.08837v7`, §5):
  Example 5.5 (`L1867-1871`), Example 5.15 (`L2150-2157`).

## Formalization notes

None.

## References

- Nick Bezhanishvili, Jim de Groot, Yde Venema, *Coalgebraic Geometric Logic: Basic Theory*,
  `arXiv:1903.08837v7`, LMCS 18(4:10), 2022, DOI: `10.46298/LMCS-18(4:10)2022`.
- J. M. Dunn, *Positive Modal Logic*, Studia Logica 55 (1995), 301–317.
- P. T. Johnstone, *Vietoris locales and localic semilattices*, Continuous Lattices and Their
  Applications, Dekker, 1985, pp. 155–180.
- P. T. Johnstone and S. J. Vickers, *Preframe representations present*, Category Theory (Como
  1990), Lecture Notes in Mathematics, Springer, 2006, pp. 193–212.
-/

public section

namespace Papers.arxiv_1903_08837

open CategoryTheory Order TopologicalSpace Locale

universe u v

/-! ### Vietoris one-step axiomatization `vietSystem` (`(V₁)`–`(V₁₀)`) -/

section VietSystem

/-- Metavariables for the Vietoris one-step axiomatization `vietSystem`. -/
inductive VietPhi : Type (u + 1)
  | lhs : VietPhi
  | rhs : VietPhi
  | idx (ι : Type u) (i : ι) : VietPhi

/-- Rule indices `(V₁)`–`(V₁₀)` for the Vietoris one-step axiomatization. -/
inductive VietRule : Type (u + 1)
  | v1
  | v2
  | v3
  | v4
  | v5 (ι : Type u) (hne : Nonempty ι) (up : ι → ι → ι)
  | v6
  | v7
  | v8
  | v9
  | v10 (ι : Type u) (hne : Nonempty ι) (up : ι → ι → ι)

private def glSup {Φ : Type*} (a b : GL.{_, u} Φ) : GL.{_, u} Φ :=
  .or fun c : ULift.{u} Bool ↦ if c.down then a else b

private lemma glSup_eval {Φ : Type*} {F : Type*} [CompleteLattice F] (val : Φ → F)
    (a b : GL.{_, u} Φ) : (glSup a b).eval val = a.eval val ⊔ b.eval val := by
  change (GL.or fun c : ULift.{u} Bool ↦ if c.down then a else b).eval val = _
  rw [GL.eval_or]
  exact le_antisymm (iSup_le fun c ↦ by cases c.down <;> simp [le_sup_left, le_sup_right])
    (sup_le (le_iSup_of_le ⟨true⟩ (by simp)) (le_iSup_of_le ⟨false⟩ (by simp)))

private lemma oneStepSup_eval {Φ : Type*} {Op : Type*} {arity : Op → ℕ}
    {F M : Type*} [Order.Frame F] [Order.Frame M] (val : Φ → F)
    (m : (Σ op : Op, Fin (arity op) → F) → M)
    (α β : OneStepFormula.{_, _, u} Φ Op arity) :
    (OneStepFormula.sup α β).eval val m = α.eval val m ⊔ β.eval val m := by
  change (OneStepFormula.or fun c : ULift.{u} Bool ↦ if c.down then α else β).eval val m = _
  rw [OneStepFormula.eval_or]
  exact le_antisymm (iSup_le fun c ↦ by cases c.down <;> simp [le_sup_left, le_sup_right])
    (sup_le (le_iSup_of_le ⟨true⟩ (by simp)) (le_iSup_of_le ⟨false⟩ (by simp)))

private def vBox : vietorisSig.{u}.Op := VietorisOp.box

private def vDia : vietorisSig.{u}.Op := VietorisOp.diamond

private lemma vietorisSig_arity (op : vietorisSig.{u}.Op) : vietorisSig.{u}.arity op = 1 := by
  cases op <;> rfl

private lemma fin_vietoris_eq {op : vietorisSig.{u}.Op} (i j : Fin (vietorisSig.{u}.arity op)) :
    i = j := by
  have hi : i.1 < 1 := vietorisSig_arity op ▸ i.isLt
  have hj : j.1 < 1 := vietorisSig_arity op ▸ j.isLt
  exact Fin.ext (by omega)

private def vietRuleFn :
    VietRule.{u} → OneStepRule.{u + 1, 0, u} VietPhi.{u} vietorisSig.{u}.Op vietorisSig.{u}.arity
  | .v1 =>
    { premises := ∅
      concl := (.top, .mod vBox fun _ ↦ .top) }
  | .v2 =>
    { premises := ∅
      concl := (.and (.mod vBox fun _ ↦ .var .lhs) (.mod vBox fun _ ↦ .var .rhs),
        .mod vBox fun _ ↦ .and (.var .lhs) (.var .rhs)) }
  | .v3 =>
    { premises := {(.var .lhs, .var .rhs)}
      concl := (.mod vBox fun _ ↦ .var .lhs, .mod vBox fun _ ↦ .var .rhs) }
  | .v4 =>
    { premises := ∅
      concl := (.and (.mod vBox fun _ ↦ .var .lhs) (.mod vDia fun _ ↦ .var .rhs),
        .mod vDia fun _ ↦ .and (.var .lhs) (.var .rhs)) }
  | .v5 ι _ up =>
    { premises := { p | ∃ j k : ι,
        p = (.var (.idx ι j), .var (.idx ι (up j k))) ∨
        p = (.var (.idx ι k), .var (.idx ι (up j k))) }
      concl := (.mod vBox fun _ ↦ .or fun i : ι ↦ .var (.idx ι i),
        .or fun i : ι ↦ .mod vBox fun _ ↦ .var (.idx ι i)) }
  | .v6 =>
    { premises := ∅
      concl := (.mod vDia fun _ ↦ GL.bot, OneStepFormula.bot) }
  | .v7 =>
    { premises := ∅
      concl := (.mod vDia fun _ ↦ glSup (.var .lhs) (.var .rhs),
        OneStepFormula.sup (.mod vDia fun _ ↦ .var .lhs)
          (.mod vDia fun _ ↦ .var .rhs)) }
  | .v8 =>
    { premises := {(.var .lhs, .var .rhs)}
      concl := (.mod vDia fun _ ↦ .var .lhs, .mod vDia fun _ ↦ .var .rhs) }
  | .v9 =>
    { premises := ∅
      concl := (.mod vBox fun _ ↦ glSup (.var .lhs) (.var .rhs),
        OneStepFormula.sup (.mod vBox fun _ ↦ .var .lhs) (.mod vDia fun _ ↦ .var .rhs)) }
  | .v10 ι _ up =>
    { premises := { p | ∃ j k : ι,
        p = (.var (.idx ι j), .var (.idx ι (up j k))) ∨
        p = (.var (.idx ι k), .var (.idx ι (up j k))) }
      concl := (.mod vDia fun _ ↦ .or fun i : ι ↦ .var (.idx ι i),
        .or fun i : ι ↦ .mod vDia fun _ ↦ .var (.idx ι i)) }

/-- The one-step axiomatization `vietSystem` (`(V₁)`–`(V₁₀)`) for normal geometric modal logic
over `vietorisSig`. -/
def vietSystem :
    OneStepSystem.{u + 1, 0, u, u + 1} vietorisSig.{u}.Op vietorisSig.{u}.arity where
  Phi := VietPhi.{u}
  Rule := VietRule.{u}
  rule := vietRuleFn.{u}

private lemma exists_upper_finset_of_up {F : Type*} [Preorder F] {ι : Type*} [hne : Nonempty ι]
    (up : ι → ι → ι) (f : ι → F) (hup : ∀ j k : ι, f j ≤ f (up j k) ∧ f k ≤ f (up j k))
    (s : Finset ι) : ∃ m : ι, ∀ i ∈ s, f i ≤ f m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨hne.some, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a s _ ih =>
    obtain ⟨m₀, hm₀⟩ := ih
    refine ⟨up a m₀, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with hia | his
    · exact hia ▸ (hup a m₀).1
    · exact (hm₀ i his).trans (hup a m₀).2

private lemma directed_range_of_up {F : Type*} [Preorder F] {ι : Type*} [hne : Nonempty ι]
    (up : ι → ι → ι) (f : ι → F)
    (hup : ∀ j k : ι, f j ≤ f (up j k) ∧ f k ≤ f (up j k)) :
    (Set.range f).Nonempty ∧ DirectedOn (· ≤ ·) (Set.range f) := by
  refine ⟨⟨f hne.some, hne.some, rfl⟩, ?_⟩
  rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
  exact ⟨f (up j k), ⟨up j k, rfl⟩, (hup j k).1, (hup j k).2⟩

private lemma lifting_vBox_app (X : CompHaus.{u})
    (a : Fin (vietorisSig.{u}.arity vBox) → Opens (compHausToTop.obj X)) :
    (vietorisSig.{u}.lifting vBox).app X a = vietorisBoxLifting.app X a := rfl

private lemma lifting_vDia_app (X : CompHaus.{u})
    (a : Fin (vietorisSig.{u}.arity vDia) → Opens (compHausToTop.obj X)) :
    (vietorisSig.{u}.lifting vDia).app X a = vietorisDiamondLifting.app X a := rfl

/-- Soundness of `vietSystem` with respect to `vietorisSig` on `CompHaus` (Example 5.5). -/
theorem vietSystem_isSound : IsSoundAx vietorisSig.{u} vietSystem.{u} := by
  rw [isSoundAx_iff]
  intro X r val hprem
  dsimp only [vietSystem] at r val hprem ⊢
  cases r with
  | v1 => intro K _ _ _; trivial
  | v2 => intro K hK; exact Set.subset_inter hK.1 hK.2
  | v3 =>
    dsimp only [vietRuleFn] at hprem ⊢
    have hle := hprem (.var .lhs, .var .rhs) rfl
    intro K hK; exact Set.Subset.trans hK hle
  | v4 =>
    dsimp only [vietRuleFn] at hprem ⊢
    rw [OneStepFormula.eval_and]
    rintro K ⟨hKl, x, hxK, hxR⟩; exact ⟨x, hxK, hKl hxK, hxR⟩
  | v5 ι hne up =>
    dsimp only [vietRuleFn] at hprem ⊢
    let f : ι → Opens X := fun i ↦ val (.idx ι i)
    have hup : ∀ j k : ι, f j ≤ f (up j k) ∧ f k ≤ f (up j k) := fun j k ↦
      ⟨hprem _ ⟨j, k, Or.inl rfl⟩, hprem _ ⟨j, k, Or.inr rfl⟩⟩
    rw [OneStepFormula.eval_mod, GL.eval_or, lifting_vBox_app, OneStepFormula.eval_or]
    intro K hK
    let K' : Compacts X := K
    have hK' : (K' : Set X) ⊆ ((⨆ i : ι, f i : Opens X) : Set X) := hK
    rw [Opens.coe_iSup] at hK'
    obtain ⟨s, hs⟩ := K'.isCompact.elim_finite_subcover (fun i ↦ (f i : Set X))
      (fun i ↦ (f i).isOpen) hK'
    obtain ⟨m, hm⟩ := exists_upper_finset_of_up up f hup s
    rw [Opens.mem_iSup]; refine ⟨m, ?_⟩
    rw [OneStepFormula.eval_mod, GL.eval_var, lifting_vBox_app]
    exact hs.trans (Set.iUnion₂_subset fun i hi ↦ hm i hi)
  | v6 =>
    simp only [vietRuleFn, OneStepFormula.eval_mod, lifting_vDia_app, OneStepFormula.eval_bot,
      GL.eval_bot]
    rintro K ⟨x, _, hx⟩; exact hx
  | v7 =>
    dsimp only [vietRuleFn] at hprem ⊢
    rw [OneStepFormula.eval_mod, oneStepSup_eval,
      (glSup_eval val (.var .lhs) (.var .rhs) :
        (glSup (.var .lhs) (.var .rhs) : GL.{u + 1, u} VietPhi.{u}).eval val = _)]
    rintro K ⟨x, hxK, hxl | hxr⟩
    · exact Or.inl ⟨x, hxK, hxl⟩
    · exact Or.inr ⟨x, hxK, hxr⟩
  | v8 =>
    dsimp only [vietRuleFn] at hprem ⊢
    have hle := hprem (.var .lhs, .var .rhs) rfl
    rintro K ⟨x, hxK, hxl⟩; exact ⟨x, hxK, hle hxl⟩
  | v9 =>
    dsimp only [vietRuleFn] at hprem ⊢
    rw [OneStepFormula.eval_mod, oneStepSup_eval, glSup_eval,
      OneStepFormula.eval_mod, OneStepFormula.eval_mod, GL.eval_var, GL.eval_var,
      lifting_vBox_app, lifting_vDia_app, lifting_vBox_app]
    dsimp only
    intro K hK
    classical
    let K' : Compacts X := K
    by_cases hsub : (K' : Set X) ⊆ (val .lhs : Set (compHausToTop.obj X))
    · exact Or.inl hsub
    · obtain ⟨x, hxK, hxn⟩ := Set.not_subset.mp hsub
      exact Or.inr ⟨x, hxK, (hK hxK).resolve_left hxn⟩
  | v10 ι hne up =>
    dsimp only [vietRuleFn] at hprem ⊢
    let f : ι → Opens X := fun i ↦ val (.idx ι i)
    rw [OneStepFormula.eval_mod, GL.eval_or, lifting_vDia_app, OneStepFormula.eval_or]
    intro K hK
    let K' : Compacts X := K
    have hK' : ((K' : Set X) ∩ ((⨆ i : ι, f i : Opens X) : Set X)).Nonempty := hK
    obtain ⟨x, hxK, hx⟩ := hK'
    rw [Opens.coe_iSup, Set.mem_iUnion] at hx
    obtain ⟨i, hxi⟩ := hx
    rw [Opens.mem_iSup]
    refine ⟨i, ?_⟩
    rw [OneStepFormula.eval_mod, GL.eval_var, lifting_vDia_app]
    exact ⟨x, hxK, hxi⟩

/-- `vietSystem` proves Scott-continuity up to `⊣⊢` for every `Ψ : Type u`. -/
theorem vietSystem_provesScottCont (Ψ : Type u) :
    vietSystem.{u}.ProvesScottCont Ψ := by
  rw [oneStepSystem_provesScottCont_iff]
  intro o i a ι hne A hdir
  have hij : ∀ j : Fin (vietorisSig.{u}.arity o), j = i := fun j ↦ fin_vietoris_eq j i
  have hupd_sup : Function.update a i (.or A) = fun _ ↦ .or A :=
    funext fun j ↦ by rw [hij j, Function.update_self]
  have hupd_mem : ∀ k : ι, Function.update a i (A k) = fun _ ↦ A k := fun k ↦
    funext fun j ↦ by rw [hij j, Function.update_self]
  rw [hupd_sup]
  simp_rw [hupd_mem]
  classical
  let up : ι → ι → ι := fun j k ↦ (hdir j k).choose
  let σ : VietPhi.{u} → GML.{u, 0, u} Ψ vietorisSig.{u}.Op vietorisSig.{u}.arity
    | .lhs => .top
    | .rhs => .top
    | .idx ι' x => if h : ι' = ι then A (h ▸ x) else .top
  have hσ_idx : ∀ x : ι, σ (.idx ι x) = A x := fun x ↦ by simp [σ]
  have h_or_to_ulift : GMLDerivation Ψ vietSystem.{u} (.or A)
      (.or fun k : ULift.{u} ι ↦ σ (.idx ι k.down)) :=
    .iSup_elim fun k ↦ by
      have hk : A k = σ (.idx ι k) := (hσ_idx k).symm
      rw [hk]; exact .iSup_intro (fun m : ULift.{u} ι ↦ σ (.idx ι m.down)) ⟨k⟩
  have h_ulift_to_or : GMLDerivation Ψ vietSystem.{u}
      (.or fun k : ULift.{u} ι ↦ σ (.idx ι k.down)) (.or A) :=
    .iSup_elim fun k ↦ by rw [hσ_idx]; exact .iSup_intro A k.down
  cases o
  · have hprem_dir : ∀ p ∈ (vietRuleFn (.v5 ι hne up)).premises,
        GMLDerivation Ψ vietSystem.{u} (p.1.subst σ) (p.2.subst σ) := by
      rintro p ⟨j, k, rfl | rfl⟩
      · change GMLDerivation Ψ vietSystem.{u} (σ (.idx ι j)) (σ (.idx ι (up j k)))
        rw [hσ_idx, hσ_idx]; exact (hdir j k).choose_spec.1
      · change GMLDerivation Ψ vietSystem.{u} (σ (.idx ι k)) (σ (.idx ι (up j k)))
        rw [hσ_idx, hσ_idx]; exact (hdir j k).choose_spec.2
    refine ⟨.trans (.mod_congr vBox (fun _ ↦ h_or_to_ulift) (fun _ ↦ h_ulift_to_or))
      (.trans (GMLDerivation.rule (Ax := vietSystem.{u}) (.v5 ι hne up) σ hprem_dir)
        (.iSup_elim fun k ↦ ?_)), .iSup_elim fun k ↦ ?_⟩
    · change GMLDerivation Ψ vietSystem.{u}
        (.mod (vBox : vietorisSig.{u}.Op) fun _ ↦ σ (.idx ι k.down))
        (.or fun j ↦ .mod (vBox : vietorisSig.{u}.Op) fun _ ↦ A j)
      rw [hσ_idx]; exact .iSup_intro (fun j ↦ .mod (vBox : vietorisSig.{u}.Op) fun _ ↦ A j) k.down
    · let σ' : vietSystem.{u}.Phi → GML.{u, 0, u} Ψ vietorisSig.{u}.Op vietorisSig.{u}.arity
        | .lhs => A k | .rhs => .or A | .idx _ _ => .top
      exact GMLDerivation.rule (Ax := vietSystem.{u}) .v3 σ' fun _ hp ↦
        (Set.mem_singleton_iff.mp hp) ▸ .iSup_intro A k
  · have hprem_dir : ∀ p ∈ (vietRuleFn (.v10 ι hne up)).premises,
        GMLDerivation Ψ vietSystem.{u} (p.1.subst σ) (p.2.subst σ) := by
      rintro p ⟨j, k, rfl | rfl⟩
      · change GMLDerivation Ψ vietSystem.{u} (σ (.idx ι j)) (σ (.idx ι (up j k)))
        rw [hσ_idx, hσ_idx]; exact (hdir j k).choose_spec.1
      · change GMLDerivation Ψ vietSystem.{u} (σ (.idx ι k)) (σ (.idx ι (up j k)))
        rw [hσ_idx, hσ_idx]; exact (hdir j k).choose_spec.2
    refine ⟨.trans (.mod_congr vDia (fun _ ↦ h_or_to_ulift) (fun _ ↦ h_ulift_to_or))
      (.trans (GMLDerivation.rule (Ax := vietSystem.{u}) (.v10 ι hne up) σ hprem_dir)
        (.iSup_elim fun k ↦ ?_)), .iSup_elim fun k ↦ ?_⟩
    · change GMLDerivation Ψ vietSystem.{u}
        (.mod (vDia : vietorisSig.{u}.Op) fun _ ↦ σ (.idx ι k.down))
        (.or fun j ↦ .mod (vDia : vietorisSig.{u}.Op) fun _ ↦ A j)
      rw [hσ_idx]; exact .iSup_intro (fun j ↦ .mod (vDia : vietorisSig.{u}.Op) fun _ ↦ A j) k.down
    · let σ' : vietSystem.{u}.Phi → GML.{u, 0, u} Ψ vietorisSig.{u}.Op vietorisSig.{u}.arity
        | .lhs => A k | .rhs => .or A | .idx _ _ => .top
      exact GMLDerivation.rule (Ax := vietSystem.{u}) .v8 σ' fun _ hp ↦
        (Set.mem_singleton_iff.mp hp) ▸ .iSup_intro A k

end VietSystem

/-! ### The Vietoris frame `VietorisFrame` and preservation of regularity -/

section VietorisFrameDef

/-- The Vietoris frame `V F := L_(vietorisSig, vietSystem)(F)`. -/
@[expose] def VietorisFrame (F : Type u) [Order.Frame F] : Type u :=
  AxFrame vietorisSig.{u}.Op vietorisSig.{u}.arity vietSystem.{u} F

namespace VietorisFrame

variable {F : Type u} [Order.Frame F]

/-- Canonical frame instance on `VietorisFrame F`. -/
noncomputable instance instOrderFrame : Order.Frame (VietorisFrame F) :=
  instOrderFrameAxFrame vietSystem.{u} F

/-- Box generator `□ a` in `VietorisFrame F`. -/
noncomputable def box (a : F) : VietorisFrame F :=
  AxFrame.of vietSystem.{u} ⟨vBox, fun _ ↦ a⟩

/-- Diamond generator `◇ a` in `VietorisFrame F`. -/
noncomputable def diamond (a : F) : VietorisFrame F :=
  AxFrame.of vietSystem.{u} ⟨vDia, fun _ ↦ a⟩

private lemma mkHom_evalFree {Φ : Type (u + 1)} (val : Φ → F)
    (α : OneStepFormula.{u + 1, 0, u} Φ vietorisSig.{u}.Op vietorisSig.{u}.arity) :
    AxFrame.mkHom vietSystem.{u} (α.evalFree val) =
      α.eval val (AxFrame.of vietSystem.{u} (F := F)) := by
  have hmk : AxFrame.mkHom vietSystem.{u} =
      FreeGenFrame.lift (AxFrame.of vietSystem.{u} (F := F)) :=
    FreeGenFrame.frameHom_ext fun g ↦ (AxFrame.mkHom_of _ g).trans (FreeGenFrame.lift_of _ g).symm
  rw [hmk, OneStepFormula.lift_evalFree]

private lemma eval_rule_le (r : VietRule.{u}) (val : VietPhi.{u} → F)
    (hprem : ∀ p ∈ (vietRuleFn r).premises, p.1.eval val ≤ p.2.eval val) :
    (vietRuleFn r).concl.1.eval val (AxFrame.of vietSystem.{u} (F := F)) ≤
      (vietRuleFn r).concl.2.eval val (AxFrame.of vietSystem.{u} (F := F)) := by
  have hle : AxFrame.mkHom vietSystem.{u} ((vietRuleFn r).concl.1.evalFree val) ≤
      AxFrame.mkHom vietSystem.{u} ((vietRuleFn r).concl.2.evalFree val) := by
    refine GenPresentedFrame.mkHom_le_of_relOfLE ?_
    exact ⟨r, val, hprem, rfl⟩
  rwa [mkHom_evalFree, mkHom_evalFree] at hle

/-- Relation `(V₁)`: `□ ⊤ = ⊤`. -/
theorem box_top : box (⊤ : F) = ⊤ :=
  top_unique (eval_rule_le .v1 (fun _ ↦ (⊤ : F)) (fun _ hp ↦ hp.elim))

/-- Relation `(V₂)`: `□ a ⊓ □ b ≤ □ (a ⊓ b)`. -/
theorem box_inf_le (a b : F) : box a ⊓ box b ≤ box (a ⊓ b) := by
  let val : VietPhi.{u} → F | .lhs => a | .rhs => b | .idx _ _ => ⊥
  exact eval_rule_le .v2 val (fun _ hp ↦ hp.elim)

/-- Relation `(V₃)`: `a ≤ b → □ a ≤ □ b`. -/
theorem box_mono : Monotone (box (F := F)) := by
  intro a b hab
  let val : VietPhi.{u} → F | .lhs => a | .rhs => b | .idx _ _ => ⊥
  exact eval_rule_le .v3 val (fun _ hp ↦ (Set.mem_singleton_iff.mp hp) ▸ hab)

/-- `□ (a ⊓ b) = □ a ⊓ □ b`. -/
theorem box_inf (a b : F) : box (a ⊓ b) = box a ⊓ box b :=
  le_antisymm (le_inf (box_mono inf_le_left) (box_mono inf_le_right)) (box_inf_le a b)

/-- Relation `(V₄)`: `□ a ⊓ ◇ b ≤ ◇ (a ⊓ b)`. -/
theorem box_inf_diamond_le (a b : F) : box a ⊓ diamond b ≤ diamond (a ⊓ b) := by
  let val : VietPhi.{u} → F | .lhs => a | .rhs => b | .idx _ _ => ⊥
  exact eval_rule_le .v4 val (fun _ hp ↦ hp.elim)

/-- Relation `(V₅)`: `□ (sSup A) = ⨆ a ∈ A, □ a` for nonempty directed `A`. -/
theorem box_sSup_directed {A : Set F} (hne : A.Nonempty) (hdir : DirectedOn (· ≤ ·) A) :
    box (sSup A) = ⨆ a ∈ A, box a := by
  refine le_antisymm ?_ (iSup₂_le fun _ ha ↦ box_mono (le_sSup ha))
  classical
  let up : ↥A → ↥A → ↥A := fun x y ↦
    ⟨(hdir x.1 x.2 y.1 y.2).choose, (hdir x.1 x.2 y.1 y.2).choose_spec.1⟩
  let val : VietPhi.{u} → F
    | .lhs => ⊥ | .rhs => ⊥ | .idx ι' x => if h : ι' = ↥A then (h ▸ x).1 else ⊥
  have hval : ∀ x : ↥A, val (.idx ↥A x) = x.1 := fun x ↦ by simp [val]
  have hne' : Nonempty ↥A := ⟨⟨hne.some, hne.some_mem⟩⟩
  have h := eval_rule_le (.v5 ↥A hne' up) val (fun p hp ↦ by
    dsimp only [vietRuleFn] at hp
    rcases hp with ⟨j, k, rfl | rfl⟩ <;> simp only [GL.eval_var, hval]
    · exact (hdir j.1 j.2 k.1 k.2).choose_spec.2.1
    · exact (hdir j.1 j.2 k.1 k.2).choose_spec.2.2)
  dsimp only [vietRuleFn] at h; rw [OneStepFormula.eval_mod, OneStepFormula.eval_or] at h
  have hsSup : (⨆ i : ↥A, i.1) = sSup A := by rw [sSup_eq_iSup, iSup_subtype']
  simp only [OneStepFormula.eval_mod, GL.eval_or, GL.eval_var, hval, hsSup] at h
  exact h.trans (iSup_le fun x ↦ le_biSup (fun a ↦ box a) x.2)

/-- Relation `(V₆)`: `◇ ⊥ = ⊥`. -/
theorem diamond_bot : diamond (⊥ : F) = ⊥ := by
  have h := eval_rule_le .v6 (fun _ ↦ (⊥ : F)) (fun _ hp ↦ hp.elim)
  dsimp only [vietRuleFn] at h
  rw [OneStepFormula.eval_mod, OneStepFormula.eval_bot, GL.eval_bot] at h
  exact le_bot_iff.mp h

/-- Derived `(V₄)` special case: `a ⊓ b = ⊥ → □ a ⊓ ◇ b = ⊥`. -/
theorem box_inf_diamond_eq_bot {a b : F} (hab : a ⊓ b = ⊥) : box a ⊓ diamond b = ⊥ :=
  le_bot_iff.mp ((box_inf_diamond_le a b).trans (by rw [hab, diamond_bot]))

/-- Relation `(V₈)`: `a ≤ b → ◇ a ≤ ◇ b`. -/
theorem diamond_mono : Monotone (diamond (F := F)) := by
  intro a b hab
  let val : VietPhi.{u} → F | .lhs => a | .rhs => b | .idx _ _ => ⊥
  exact eval_rule_le .v8 val (fun _ hp ↦ (Set.mem_singleton_iff.mp hp) ▸ hab)

/-- Relation `(V₇)`: `◇ (a ⊔ b) ≤ ◇ a ⊔ ◇ b`. -/
theorem diamond_sup_le (a b : F) : diamond (a ⊔ b) ≤ diamond a ⊔ diamond b := by
  let val : VietPhi.{u} → F | .lhs => a | .rhs => b | .idx _ _ => ⊥
  have h := eval_rule_le .v7 val (fun _ hp ↦ hp.elim)
  dsimp only [vietRuleFn] at h; rwa [OneStepFormula.eval_mod, oneStepSup_eval, glSup_eval] at h

/-- `◇ (a ⊔ b) = ◇ a ⊔ ◇ b`. -/
theorem diamond_sup (a b : F) : diamond (a ⊔ b) = diamond a ⊔ diamond b :=
  le_antisymm (diamond_sup_le a b) (sup_le (diamond_mono le_sup_left) (diamond_mono le_sup_right))

/-- Relation `(V₉)`: `□ (a ⊔ b) ≤ □ a ⊔ ◇ b`. -/
theorem box_sup_le_box_sup_diamond (a b : F) : box (a ⊔ b) ≤ box a ⊔ diamond b := by
  let val : VietPhi.{u} → F | .lhs => a | .rhs => b | .idx _ _ => ⊥
  have h := eval_rule_le .v9 val (fun _ hp ↦ hp.elim)
  dsimp only [vietRuleFn] at h; rwa [OneStepFormula.eval_mod, oneStepSup_eval, glSup_eval] at h

/-- Derived `(V₉)` special case: `a ⊔ b = ⊤ → □ a ⊔ ◇ b = ⊤`. -/
theorem box_sup_diamond_eq_top {a b : F} (hab : a ⊔ b = ⊤) : box a ⊔ diamond b = ⊤ :=
  top_unique (box_top.ge.trans (hab ▸ box_sup_le_box_sup_diamond a b))

/-- Relation `(V₁₀)`: `◇ (sSup A) = ⨆ a ∈ A, ◇ a` for nonempty directed `A`. -/
theorem diamond_sSup_directed {A : Set F} (hne : A.Nonempty) (hdir : DirectedOn (· ≤ ·) A) :
    diamond (sSup A) = ⨆ a ∈ A, diamond a := by
  refine le_antisymm ?_ (iSup₂_le fun _ ha ↦ diamond_mono (le_sSup ha))
  classical
  let up : ↥A → ↥A → ↥A := fun x y ↦
    ⟨(hdir x.1 x.2 y.1 y.2).choose, (hdir x.1 x.2 y.1 y.2).choose_spec.1⟩
  let val : VietPhi.{u} → F
    | .lhs => ⊥ | .rhs => ⊥ | .idx ι' x => if h : ι' = ↥A then (h ▸ x).1 else ⊥
  have hval : ∀ x : ↥A, val (.idx ↥A x) = x.1 := fun x ↦ by simp [val]
  have hne' : Nonempty ↥A := ⟨⟨hne.some, hne.some_mem⟩⟩
  have h := eval_rule_le (.v10 ↥A hne' up) val (fun p hp ↦ by
    dsimp only [vietRuleFn] at hp
    rcases hp with ⟨j, k, rfl | rfl⟩ <;> simp only [GL.eval_var, hval]
    · exact (hdir j.1 j.2 k.1 k.2).choose_spec.2.1
    · exact (hdir j.1 j.2 k.1 k.2).choose_spec.2.2)
  dsimp only [vietRuleFn] at h; rw [OneStepFormula.eval_mod, OneStepFormula.eval_or] at h
  have hsSup : (⨆ i : ↥A, i.1) = sSup A := by rw [sSup_eq_iSup, iSup_subtype']
  simp only [OneStepFormula.eval_mod, GL.eval_or, GL.eval_var, hval, hsSup] at h
  exact h.trans (iSup_le fun x ↦ le_biSup (fun a ↦ diamond a) x.2)

/-- Structural induction on `VietorisFrame F` from `box`, `diamond`, `⊤`, `⊓`, and `sSup`. -/
theorem closure_induction {p : VietorisFrame F → Prop}
    (hbox : ∀ a, p (box a)) (hdiamond : ∀ a, p (diamond a)) (htop : p ⊤)
    (hinf : ∀ x y, p x → p y → p (x ⊓ y))
    (hsSup : ∀ U : Set (VietorisFrame F), (∀ u ∈ U, p u) → p (sSup U))
    (x : VietorisFrame F) : p x := by
  have hx : x ∈ Subframe.closure (Set.range (AxFrame.of vietSystem.{u} (F := F))) := by
    change x ∈ Subframe.closure (Set.range (GenPresentedFrame.of (axRel vietSystem.{u} F)))
    rw [GenPresentedFrame.subframe_closure_range_of]
    exact Subframe.mem_top x
  induction hx using Subframe.closure_induction with
  | mem y hy =>
    obtain ⟨⟨op, a⟩, rfl⟩ := hy
    let z : Fin (vietorisSig.{u}.arity op) := ⟨0, vietorisSig_arity op ▸ Nat.zero_lt_one⟩
    have ha : a = fun _ ↦ a z := funext fun i ↦ congrArg a (fin_vietoris_eq i z)
    rw [ha]; cases op
    · exact hbox (a z)
    · exact hdiamond (a z)
  | top => exact htop
  | inf x y _ _ ihx ihy => exact hinf x y ihx ihy
  | sSup_mem U _ ihU => exact hsSup U fun u hu ↦ ihU u hu

/-- Extensionality for frame homomorphisms out of `VietorisFrame F` on `box` and `diamond`. -/
theorem ext_hom {M : Type v} [Order.Frame M] {h₁ h₂ : FrameHom (VietorisFrame F) M}
    (hb : ∀ a, h₁ (box a) = h₂ (box a)) (hd : ∀ a, h₁ (diamond a) = h₂ (diamond a)) :
    h₁ = h₂ := by
  apply AxFrame.frameHom_ext
  rintro ⟨op, a⟩
  let z : Fin (vietorisSig.{u}.arity op) := ⟨0, vietorisSig_arity op ▸ Nat.zero_lt_one⟩
  have ha : a = fun _ ↦ a z := funext fun i ↦ congrArg a (fin_vietoris_eq i z)
  rw [ha]; cases op
  · exact hb (a z)
  · exact hd (a z)

private def liftGen {M : Type v} (b d : F → M)
    (g : Σ op : vietorisSig.{u}.Op, Fin (vietorisSig.{u}.arity op) → F) : M :=
  match g.1 with
  | .box => b (g.2 ⟨0, vietorisSig_arity _ ▸ Nat.zero_lt_one⟩)
  | .diamond => d (g.2 ⟨0, vietorisSig_arity _ ▸ Nat.zero_lt_one⟩)

omit [Order.Frame F] in
private lemma liftGen_vBox {M : Type v} (b d : F → M)
    (a : Fin (vietorisSig.{u}.arity vBox) → F) :
    liftGen b d ⟨vBox, a⟩ = b (a ⟨0, vietorisSig_arity _ ▸ Nat.zero_lt_one⟩) := rfl

omit [Order.Frame F] in
private lemma liftGen_vDia {M : Type v} (b d : F → M)
    (a : Fin (vietorisSig.{u}.arity vDia) → F) :
    liftGen b d ⟨vDia, a⟩ = d (a ⟨0, vietorisSig_arity _ ▸ Nat.zero_lt_one⟩) := rfl

/-- Universal property of `VietorisFrame F`: any pair `(b, d) : F → M` satisfying `(V₁)`–`(V₁₀)`
extends uniquely to a frame homomorphism `VietorisFrame F → M`. -/
noncomputable def lift {M : Type v} [Order.Frame M] (b d : F → M)
    (h1 : ⊤ ≤ b ⊤)
    (h2 : ∀ x y, b x ⊓ b y ≤ b (x ⊓ y))
    (h3 : ∀ x y, x ≤ y → b x ≤ b y)
    (h4 : ∀ x y, b x ⊓ d y ≤ d (x ⊓ y))
    (h5 : ∀ A : Set F, A.Nonempty → DirectedOn (· ≤ ·) A → b (sSup A) ≤ ⨆ a ∈ A, b a)
    (h6 : d ⊥ = ⊥)
    (h7 : ∀ x y, d (x ⊔ y) ≤ d x ⊔ d y)
    (h8 : ∀ x y, x ≤ y → d x ≤ d y)
    (h9 : ∀ x y, b (x ⊔ y) ≤ b x ⊔ d y)
    (h10 : ∀ A : Set F, A.Nonempty → DirectedOn (· ≤ ·) A → d (sSup A) ≤ ⨆ a ∈ A, d a) :
    FrameHom (VietorisFrame F) M :=
  AxFrame.lift vietSystem.{u} (liftGen b d)
    fun r val hprem ↦ by
      dsimp only [vietSystem] at r val hprem ⊢
      cases r with
      | v1 =>
        dsimp only [vietRuleFn] at hprem ⊢
        rw [OneStepFormula.eval_top, OneStepFormula.eval_mod, liftGen_vBox]; exact h1
      | v2 =>
        dsimp only [vietRuleFn] at hprem ⊢
        rw [OneStepFormula.eval_and, OneStepFormula.eval_mod, OneStepFormula.eval_mod,
          OneStepFormula.eval_mod, liftGen_vBox, liftGen_vBox, liftGen_vBox]; exact h2 _ _
      | v3 =>
        dsimp only [vietRuleFn] at hprem ⊢
        rw [OneStepFormula.eval_mod, OneStepFormula.eval_mod, liftGen_vBox, liftGen_vBox]
        exact h3 _ _ (hprem (.var .lhs, .var .rhs) rfl)
      | v4 =>
        dsimp only [vietRuleFn] at hprem ⊢
        rw [OneStepFormula.eval_and, OneStepFormula.eval_mod, OneStepFormula.eval_mod,
          OneStepFormula.eval_mod, liftGen_vBox, liftGen_vDia, liftGen_vDia, GL.eval_and,
          GL.eval_var, GL.eval_var]; exact h4 _ _
      | v5 ι hne up =>
        dsimp only [vietRuleFn] at hprem ⊢
        let f : ι → F := fun i ↦ val (.idx ι i)
        obtain ⟨hAne, hAdir⟩ := directed_range_of_up up f fun j k ↦
          ⟨hprem _ ⟨j, k, Or.inl rfl⟩, hprem _ ⟨j, k, Or.inr rfl⟩⟩
        rw [OneStepFormula.eval_mod, liftGen_vBox, GL.eval_or, OneStepFormula.eval_or]
        simp only [OneStepFormula.eval_mod, liftGen_vBox, GL.eval_var]; rw [← sSup_range]
        exact (h5 (Set.range f) hAne hAdir).trans
          (iSup₂_le fun a ⟨i, hi⟩ ↦ hi ▸ le_iSup (fun j ↦ b (f j)) i)
      | v6 =>
        dsimp only [vietRuleFn] at hprem ⊢
        rw [OneStepFormula.eval_mod, liftGen_vDia, GL.eval_bot, OneStepFormula.eval_bot]
        exact h6.le
      | v7 =>
        dsimp only [vietRuleFn] at hprem ⊢
        rw [OneStepFormula.eval_mod, liftGen_vDia, oneStepSup_eval, OneStepFormula.eval_mod,
          OneStepFormula.eval_mod, liftGen_vDia, liftGen_vDia, glSup_eval]; exact h7 _ _
      | v8 =>
        dsimp only [vietRuleFn] at hprem ⊢
        rw [OneStepFormula.eval_mod, OneStepFormula.eval_mod, liftGen_vDia, liftGen_vDia]
        exact h8 _ _ (hprem (.var .lhs, .var .rhs) rfl)
      | v9 =>
        dsimp only [vietRuleFn] at hprem ⊢
        rw [OneStepFormula.eval_mod, liftGen_vBox, glSup_eval, oneStepSup_eval,
          OneStepFormula.eval_mod, OneStepFormula.eval_mod, liftGen_vBox, liftGen_vDia,
          GL.eval_var, GL.eval_var]; exact h9 _ _
      | v10 ι hne up =>
        dsimp only [vietRuleFn] at hprem ⊢
        let f : ι → F := fun i ↦ val (.idx ι i)
        obtain ⟨hAne, hAdir⟩ := directed_range_of_up up f fun j k ↦
          ⟨hprem _ ⟨j, k, Or.inl rfl⟩, hprem _ ⟨j, k, Or.inr rfl⟩⟩
        rw [OneStepFormula.eval_mod, liftGen_vDia, GL.eval_or, OneStepFormula.eval_or]
        simp only [OneStepFormula.eval_mod, liftGen_vDia, GL.eval_var]; rw [← sSup_range]
        exact (h10 (Set.range f) hAne hAdir).trans
          (iSup₂_le fun a ⟨i, hi⟩ ↦ hi ▸ le_iSup (fun j ↦ d (f j)) i)

@[simp]
theorem lift_box {M : Type v} [Order.Frame M] (b d : F → M)
    (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) (a : F) :
    lift b d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (box a) = b a :=
  (AxFrame.lift_of vietSystem.{u} _ _ ⟨vBox, fun _ ↦ a⟩).trans (liftGen_vBox b d _)

@[simp]
theorem lift_diamond {M : Type v} [Order.Frame M] (b d : F → M)
    (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) (a : F) :
    lift b d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (diamond a) = d a :=
  (AxFrame.lift_of vietSystem.{u} _ _ ⟨vDia, fun _ ↦ a⟩).trans (liftGen_vDia b d _)

end VietorisFrame

end VietorisFrameDef

/-! ### Preservation of frame regularity by `VietorisFrame` -/

section Regularity

private lemma ratherBelow_box {F : Type u} [Order.Frame F] {a b : F}
    (h : Order.RatherBelow b a) :
    Order.RatherBelow (VietorisFrame.box b) (VietorisFrame.box a) :=
  Order.ratherBelow_iff_exists.mpr ⟨VietorisFrame.diamond bᶜ,
    VietorisFrame.box_inf_diamond_eq_bot inf_compl_eq_bot,
    sup_comm (VietorisFrame.diamond bᶜ) (VietorisFrame.box a) ▸
      VietorisFrame.box_sup_diamond_eq_top (sup_comm bᶜ a ▸ h)⟩

private lemma ratherBelow_diamond {F : Type u} [Order.Frame F] {a b : F}
    (h : Order.RatherBelow b a) :
    Order.RatherBelow (VietorisFrame.diamond b) (VietorisFrame.diamond a) :=
  Order.ratherBelow_iff_exists.mpr ⟨VietorisFrame.box bᶜ,
    inf_comm (VietorisFrame.box bᶜ) (VietorisFrame.diamond b) ▸
      VietorisFrame.box_inf_diamond_eq_bot (inf_comm bᶜ b ▸ inf_compl_eq_bot),
    VietorisFrame.box_sup_diamond_eq_top h⟩

private lemma isRegularElement_box {F : Type u} [Order.Frame F] [Order.IsRegularFrame F]
    (a : F) : Order.IsRegularElement (VietorisFrame.box a) := by
  rw [Order.isRegularElement_iff]; refine le_antisymm ?_ (sSup_le fun _ h ↦ h.le)
  conv_lhs => rw [Order.IsRegularFrame.eq_sSup_ratherBelow a]
  rw [VietorisFrame.box_sSup_directed (Order.nonempty_ratherBelow a)
    (Order.directedOn_ratherBelow a)]
  exact iSup₂_le fun _ hb ↦ le_sSup (ratherBelow_box hb)

private lemma isRegularElement_diamond {F : Type u} [Order.Frame F] [Order.IsRegularFrame F]
    (a : F) : Order.IsRegularElement (VietorisFrame.diamond a) := by
  rw [Order.isRegularElement_iff]; refine le_antisymm ?_ (sSup_le fun _ h ↦ h.le)
  conv_lhs => rw [Order.IsRegularFrame.eq_sSup_ratherBelow a]
  rw [VietorisFrame.diamond_sSup_directed (Order.nonempty_ratherBelow a)
    (Order.directedOn_ratherBelow a)]
  exact iSup₂_le fun _ hb ↦ le_sSup (ratherBelow_diamond hb)

/-- Preservation of frame regularity by `VietorisFrame`. -/
instance VietorisFrame.instIsRegularFrame {F : Type u} [Order.Frame F] [Order.IsRegularFrame F] :
    Order.IsRegularFrame (VietorisFrame F) := by
  rw [Order.isRegularFrame_iff_forall_isRegularElement]
  intro x; induction x using VietorisFrame.closure_induction with
  | hbox a => exact isRegularElement_box a
  | hdiamond a => exact isRegularElement_diamond a
  | htop => exact Order.isRegularElement_top
  | hinf _ _ hx hy => exact hx.inf hy
  | hsSup _ hU => exact Order.isRegularElement_sSup hU

end Regularity

/-! ### Alternative presentation `VietFramePrime` and compactness (Example 5.15) -/

section VietPrimePrivate

private lemma biSup_sup_of_nonempty {L α : Type*} [CompleteLattice L]
    {A : Set α} (hA : A.Nonempty) (f : α → L) (z : L) :
    (⨆ a ∈ A, f a) ⊔ z = ⨆ a ∈ A, (f a ⊔ z) := by
  obtain ⟨a₀, ha₀⟩ := hA
  exact le_antisymm (sup_le (iSup₂_le fun a ha ↦ le_sup_left.trans (le_biSup (fun x ↦ f x ⊔ z) ha))
    (le_sup_right.trans (le_biSup (fun x ↦ f x ⊔ z) ha₀)))
    (iSup₂_le fun a ha ↦ sup_le_sup_right (le_biSup f ha) z)

/-- Classical decidable equality instance for finite-set generators. -/
noncomputable local instance instDecEqVietPrime (α : Type u) : DecidableEq α := Classical.decEq α

private lemma insert_empty_eq_singleton {F : Type u} [DecidableEq F] (a : F) :
    insert a (∅ : Finset F) = {a} := by ext; simp

/-- Generating relations `(V'₁)`–`(V'₁₀)` on `FreeSupFrame (Finset F × Finset F)` for
`VietFramePrime F`. -/
inductive VietPrimeRel (F : Type u) [Order.Frame F] :
    FreeSupFrame (Finset F × Finset F) × FreeSupFrame (Finset F × Finset F) → Prop
  | box_top (γ δ : Finset F) : VietPrimeRel F (⊤, FreeSupFrame.of (insert ⊤ γ, δ))
  | box_inf (γ δ : Finset F) (a b : F) : VietPrimeRel F
      ((FreeSupFrame.of (insert a γ, δ) ⊓ FreeSupFrame.of (insert b γ, δ)) ⊔
        FreeSupFrame.of (insert (a ⊓ b) γ, δ), FreeSupFrame.of (insert (a ⊓ b) γ, δ))
  | box_mono (γ δ : Finset F) {a b : F} (hab : a ≤ b) : VietPrimeRel F
      (FreeSupFrame.of (insert a γ, δ) ⊔ FreeSupFrame.of (insert b γ, δ),
        FreeSupFrame.of (insert b γ, δ))
  | box_inf_diamond_le (γ δ : Finset F) (a b : F) : VietPrimeRel F
      ((FreeSupFrame.of (insert a γ, δ) ⊓ FreeSupFrame.of (γ, insert b δ)) ⊔
        FreeSupFrame.of (γ, insert (a ⊓ b) δ), FreeSupFrame.of (γ, insert (a ⊓ b) δ))
  | box_sSup_dir (γ δ : Finset F) (A : Set F) (hne : A.Nonempty) (hdir : DirectedOn (· ≤ ·) A) :
      VietPrimeRel F
        (FreeSupFrame.of (insert (sSup A) γ, δ) ⊔ ⨆ a ∈ A, FreeSupFrame.of (insert a γ, δ),
         ⨆ a ∈ A, FreeSupFrame.of (insert a γ, δ))
  | diamond_bot (γ δ : Finset F) : VietPrimeRel F
      (FreeSupFrame.of (γ, insert ⊥ δ) ⊔ FreeSupFrame.of (γ, δ), FreeSupFrame.of (γ, δ))
  | diamond_sup (γ δ : Finset F) (a b : F) : VietPrimeRel F
      (FreeSupFrame.of (γ, insert (a ⊔ b) δ) ⊔ FreeSupFrame.of (γ, insert a (insert b δ)),
       FreeSupFrame.of (γ, insert a (insert b δ)))
  | diamond_mono (γ δ : Finset F) {a b : F} (hab : a ≤ b) : VietPrimeRel F
      (FreeSupFrame.of (γ, insert a δ) ⊔ FreeSupFrame.of (γ, insert b δ),
        FreeSupFrame.of (γ, insert b δ))
  | box_sup_le_box_sup_diamond (γ δ : Finset F) (a b : F) : VietPrimeRel F
      (FreeSupFrame.of (insert (a ⊔ b) γ, δ) ⊔ FreeSupFrame.of (insert a γ, insert b δ),
       FreeSupFrame.of (insert a γ, insert b δ))
  | diamond_sSup_dir (γ δ : Finset F) (A : Set F) (hne : A.Nonempty)
      (hdir : DirectedOn (· ≤ ·) A) : VietPrimeRel F
      (FreeSupFrame.of (γ, insert (sSup A) δ) ⊔ ⨆ a ∈ A, FreeSupFrame.of (γ, insert a δ),
       ⨆ a ∈ A, FreeSupFrame.of (γ, insert a δ))

/-- Relation set presenting `VietFramePrime F`. -/
def vietPrimeRel (F : Type u) [Order.Frame F] :
    Set (FreeSupFrame (Finset F × Finset F) × FreeSupFrame (Finset F × Finset F)) :=
  {p | VietPrimeRel F p}

/-- Join-semilattice frame presentation `V' F` generated by `Finset F × Finset F` modulo
`(V'₁)`–`(V'₁₀)`. -/
@[expose] def VietFramePrime (F : Type u) [Order.Frame F] : Type u :=
  PresentedSupFrame (Finset F × Finset F) (vietPrimeRel F)

private noncomputable abbrev ofS {F : Type u} (γ δ : Finset F) :
    FreeSupFrame (Finset F × Finset F) := FreeSupFrame.of (γ, δ)

private noncomputable abbrev relLE {S : Type u} [SemilatticeSup S] [OrderBot S]
    (x y : FreeSupFrame S) : FreeSupFrame S × FreeSupFrame S := (x ⊔ y, y)

private lemma relLE_eq_iff {S : Type u} [SemilatticeSup S] [OrderBot S]
    {M : Type v} [Order.Frame M] (h : FrameHom (FreeSupFrame S) M) (x y : FreeSupFrame S) :
    h (relLE x y).1 = h (relLE x y).2 ↔ h x ≤ h y := by
  change h (x ⊔ y) = h y ↔ h x ≤ h y; rw [map_sup, sup_eq_right]

namespace VietFramePrime

/-- Canonical frame instance on `VietFramePrime F`. -/
noncomputable instance instOrderFrame (F : Type u) [Order.Frame F] :
    Order.Frame (VietFramePrime F) := PresentedSupFrame.instOrderFrame (vietPrimeRel F)

/-- Canonical generator embedding `(γ, δ) ↦ [(γ, δ)]` into `VietFramePrime F`. -/
noncomputable def of {F : Type u} [Order.Frame F] (p : Finset F × Finset F) : VietFramePrime F :=
  PresentedSupFrame.of (vietPrimeRel F) p

@[simp] theorem of_bot {F : Type u} [Order.Frame F] : of (F := F) (∅, ∅) = ⊥ :=
  PresentedSupFrame.of_bot (vietPrimeRel F)

private lemma of_union_classical {F : Type u} [Order.Frame F] (γ₁ γ₂ δ₁ δ₂ : Finset F) :
    of (γ₁ ∪ γ₂, δ₁ ∪ δ₂) = of (γ₁, δ₁) ⊔ of (γ₂, δ₂) :=
  PresentedSupFrame.of_sup (vietPrimeRel F) (γ₁, δ₁) (γ₂, δ₂)

/-- `VietFramePrime.of` turns componentwise finite-set union into join. -/
theorem of_union {F : Type u} [Order.Frame F] [DecidableEq F] (γ₁ γ₂ δ₁ δ₂ : Finset F) :
    of (γ₁ ∪ γ₂, δ₁ ∪ δ₂) = of (γ₁, δ₁) ⊔ of (γ₂, δ₂) := by
  convert of_union_classical γ₁ γ₂ δ₁ δ₂ using 2; exact Prod.ext (by ext; simp) (by ext; simp)

private lemma of_mono {F : Type u} [Order.Frame F] {γ₁ γ₂ δ₁ δ₂ : Finset F}
    (hγ : γ₁ ⊆ γ₂) (hδ : δ₁ ⊆ δ₂) : of (γ₁, δ₁) ≤ of (γ₂, δ₂) := by
  have h : of (γ₁, δ₁) ⊔ of (γ₂, δ₂) = of (γ₂, δ₂) := by
    rw [← of_union_classical, Finset.union_eq_right.mpr hγ, Finset.union_eq_right.mpr hδ]
  exact le_of_le_of_eq le_sup_left h

private lemma mkHom_le_of_relLE {F : Type u} [Order.Frame F]
    {x y : FreeSupFrame (Finset F × Finset F)} (h : VietPrimeRel F (relLE x y)) :
    (PresentedSupFrame.mkHom (vietPrimeRel F) x : VietFramePrime F) ≤
      PresentedSupFrame.mkHom (vietPrimeRel F) y :=
  (relLE_eq_iff (PresentedSupFrame.mkHom (vietPrimeRel F)) x y).mp
    (PresentedSupFrame.mkHom_eq_of_mem (R := vietPrimeRel F) h)

private lemma of_box_sSup_dir {F : Type u} [Order.Frame F] (γ δ : Finset F)
    {A : Set F} (hne : A.Nonempty) (hdir : DirectedOn (· ≤ ·) A) :
    of (insert (sSup A) γ, δ) ≤ ⨆ a ∈ A, of (insert a γ, δ) := by
  have h := mkHom_le_of_relLE (VietPrimeRel.box_sSup_dir γ δ A hne hdir); rw [map_iSup] at h
  exact h.trans (iSup_le fun a ↦ by
    rw [map_iSup]; exact iSup_le fun ha ↦ le_biSup (fun x ↦ of (insert x γ, δ)) ha)

private lemma of_diamond_bot {F : Type u} [Order.Frame F] (γ δ : Finset F) :
    of (γ, insert ⊥ δ) ≤ of (γ, δ) := mkHom_le_of_relLE (VietPrimeRel.diamond_bot γ δ)

private lemma of_diamond_sup {F : Type u} [Order.Frame F] (γ δ : Finset F) (a b : F) :
    of (γ, insert (a ⊔ b) δ) ≤ of (γ, insert a (insert b δ)) :=
  mkHom_le_of_relLE (VietPrimeRel.diamond_sup γ δ a b)

private lemma of_diamond_sSup_dir {F : Type u} [Order.Frame F] (γ δ : Finset F)
    {A : Set F} (hne : A.Nonempty) (hdir : DirectedOn (· ≤ ·) A) :
    of (γ, insert (sSup A) δ) ≤ ⨆ a ∈ A, of (γ, insert a δ) := by
  have h := mkHom_le_of_relLE (VietPrimeRel.diamond_sSup_dir γ δ A hne hdir); rw [map_iSup] at h
  exact h.trans (iSup_le fun a ↦ by
    rw [map_iSup]; exact iSup_le fun ha ↦ le_biSup (fun x ↦ of (γ, insert x δ)) ha)

private lemma of_diamond_finset_sup {F : Type u} [Order.Frame F] (γ δ : Finset F) :
    of (γ, {δ.sup id}) ≤ of (γ, δ) := by
  induction δ using Finset.induction_on with
  | empty => rw [Finset.sup_empty, ← insert_empty_eq_singleton]; exact of_diamond_bot γ ∅
  | insert d δ _ ih =>
    rw [Finset.sup_insert, id_eq, ← insert_empty_eq_singleton]
    refine (of_diamond_sup γ ∅ d (δ.sup id)).trans ?_
    rw [insert_empty_eq_singleton, ← Finset.singleton_union, ← Finset.union_self γ,
      of_union_classical, Finset.union_self]
    exact sup_le (of_mono le_rfl (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self d δ)))
      (ih.trans (of_mono le_rfl (Finset.subset_insert d δ)))

/-- In `VietFramePrime F`, whenever `c ∈ γ` and `c ⊔ δ.sup id = ⊤`, `of (γ, δ) = ⊤`. -/
theorem of_eq_top_of_exists {F : Type u} [Order.Frame F] {γ δ : Finset F}
    (h : ∃ c ∈ γ, c ⊔ δ.sup id = ⊤) : of (γ, δ) = ⊤ := by
  obtain ⟨c, hc, hcd⟩ := h
  have htop : (⊤ : VietFramePrime F) = of (insert ⊤ γ, ∅) :=
    PresentedSupFrame.mkHom_eq_of_mem (R := vietPrimeRel F) (VietPrimeRel.box_top γ ∅)
  have h1 := mkHom_le_of_relLE (VietPrimeRel.box_sup_le_box_sup_diamond γ ∅ c (δ.sup id))
  change of (insert (c ⊔ δ.sup id) γ, ∅) ≤ of (insert c γ, insert (δ.sup id) ∅) at h1
  rw [hcd, ← htop, Finset.insert_eq_of_mem hc, insert_empty_eq_singleton] at h1
  exact top_unique (h1.trans (of_diamond_finset_sup γ δ))

/-- Universal frame property of `VietFramePrime F`. -/
noncomputable def lift {F : Type u} [Order.Frame F] {M : Type v} [Order.Frame M]
    (f : Finset F × Finset F → M) (hf_bot : f (∅, ∅) = ⊥)
    (hf_union : ∀ γ₁ γ₂ δ₁ δ₂, f (γ₁ ∪ γ₂, δ₁ ∪ δ₂) = f (γ₁, δ₁) ⊔ f (γ₂, δ₂))
    (h1 : ∀ γ δ, ⊤ ≤ f (insert ⊤ γ, δ))
    (h2 : ∀ γ δ a b, f (insert a γ, δ) ⊓ f (insert b γ, δ) ≤ f (insert (a ⊓ b) γ, δ))
    (h3 : ∀ γ δ a b, a ≤ b → f (insert a γ, δ) ≤ f (insert b γ, δ))
    (h4 : ∀ γ δ a b, f (insert a γ, δ) ⊓ f (γ, insert b δ) ≤ f (γ, insert (a ⊓ b) δ))
    (h5 : ∀ γ δ (A : Set F), A.Nonempty → DirectedOn (· ≤ ·) A →
      f (insert (sSup A) γ, δ) ≤ ⨆ a ∈ A, f (insert a γ, δ))
    (h6 : ∀ γ δ, f (γ, insert ⊥ δ) ≤ f (γ, δ))
    (h7 : ∀ γ δ a b, f (γ, insert (a ⊔ b) δ) ≤ f (γ, insert a (insert b δ)))
    (h8 : ∀ γ δ a b, a ≤ b → f (γ, insert a δ) ≤ f (γ, insert b δ))
    (h9 : ∀ γ δ a b, f (insert (a ⊔ b) γ, δ) ≤ f (insert a γ, insert b δ))
    (h10 : ∀ γ δ (A : Set F), A.Nonempty → DirectedOn (· ≤ ·) A →
      f (γ, insert (sSup A) δ) ≤ ⨆ a ∈ A, f (γ, insert a δ)) :
    FrameHom (VietFramePrime F) M :=
  PresentedSupFrame.lift (vietPrimeRel F) f hf_bot (fun p q ↦ hf_union p.1 q.1 p.2 q.2)
    fun p hp ↦ by
      let L := FreeSupFrame.lift f hf_bot (fun p q ↦ hf_union p.1 q.1 p.2 q.2)
      have step : ∀ {x y : FreeSupFrame (Finset F × Finset F)},
          L x ≤ L y → L (x ⊔ y) = L y := fun h ↦ (relLE_eq_iff L _ _).mpr h
      rcases hp with ⟨γ, δ⟩ | ⟨γ, δ, a, b⟩ | ⟨γ, δ, hab⟩ | ⟨γ, δ, a, b⟩ |
        ⟨γ, δ, A, hne, hdir⟩ | ⟨γ, δ⟩ | ⟨γ, δ, a, b⟩ | ⟨γ, δ, hab⟩ |
        ⟨γ, δ, a, b⟩ | ⟨γ, δ, A, hne, hdir⟩
      · simp only [map_top, FreeSupFrame.lift_of]; exact (top_unique (h1 γ δ)).symm
      · exact step (by simpa only [L, map_inf, FreeSupFrame.lift_of] using h2 γ δ a b)
      · exact step (by simpa only [L, FreeSupFrame.lift_of] using h3 γ δ _ _ hab)
      · exact step (by simpa only [L, map_inf, FreeSupFrame.lift_of] using h4 γ δ a b)
      · exact step (by simpa only [L, map_iSup, FreeSupFrame.lift_of] using h5 γ δ A hne hdir)
      · exact step (by simpa only [L, FreeSupFrame.lift_of] using h6 γ δ)
      · exact step (by simpa only [L, FreeSupFrame.lift_of] using h7 γ δ a b)
      · exact step (by simpa only [L, FreeSupFrame.lift_of] using h8 γ δ _ _ hab)
      · exact step (by simpa only [L, FreeSupFrame.lift_of] using h9 γ δ a b)
      · exact step (by simpa only [L, map_iSup, FreeSupFrame.lift_of] using h10 γ δ A hne hdir)

@[simp] theorem lift_of {F : Type u} [Order.Frame F] {M : Type v} [Order.Frame M]
    (f : Finset F × Finset F → M)
    (hf_bot hf_union h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) (p : Finset F × Finset F) :
    lift f hf_bot hf_union h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (of p) = f p :=
  PresentedSupFrame.lift_of (vietPrimeRel F) f hf_bot (fun p q ↦ hf_union p.1 q.1 p.2 q.2) _ p

/-- Uniqueness of frame homomorphisms out of `VietFramePrime F` on generators. -/
theorem ext_hom {F : Type u} [Order.Frame F] {M : Type v} [Order.Frame M]
    {h₁ h₂ : FrameHom (VietFramePrime F) M} (h : ∀ p, h₁ (of p) = h₂ (of p)) : h₁ = h₂ := by
  have hf_bot : h₁ (of (∅, ∅)) = ⊥ := by rw [of_bot, map_bot]
  have hf_union : ∀ p q : Finset F × Finset F, h₁ (of (p ⊔ q)) = h₁ (of p) ⊔ h₁ (of q) :=
    fun p q ↦ by
      change h₁ (of (p.1 ∪ q.1, p.2 ∪ q.2)) = h₁ (of p) ⊔ h₁ (of q)
      rw [of_union_classical, map_sup]
  have href : ∀ r ∈ vietPrimeRel F,
      FreeSupFrame.lift (fun s ↦ h₁ (of s)) hf_bot hf_union r.1 =
      FreeSupFrame.lift (fun s ↦ h₁ (of s)) hf_bot hf_union r.2 := fun r hr ↦ by
    rw [← FreeSupFrame.lift_unique (fun s ↦ h₁ (of s)) hf_bot hf_union
      (h₁.comp (PresentedSupFrame.mkHom (vietPrimeRel F))) fun _ ↦ rfl]
    exact congrArg h₁ (PresentedSupFrame.mkHom_eq_of_mem hr)
  exact (PresentedSupFrame.lift_unique (vietPrimeRel F) _ hf_bot hf_union href h₁
    fun _ ↦ rfl).trans (PresentedSupFrame.lift_unique (vietPrimeRel F) _ hf_bot hf_union
      href h₂ fun s ↦ (h s).symm).symm

end VietFramePrime

private lemma vietPrimeRel_stable (F : Type u) [Order.Frame F] :
    ∀ p ∈ vietPrimeRel F, ∀ s : Finset F × Finset F,
      (p.1 ⊔ FreeSupFrame.of s, p.2 ⊔ FreeSupFrame.of s) ∈
        PreframeCongruence.closure (vietPrimeRel F) := by
  rintro p hp ⟨γ', δ'⟩; apply PreframeCongruence.subset_closure
  have hof : ∀ γ δ, ofS γ δ ⊔ FreeSupFrame.of (γ', δ') = ofS (γ ∪ γ') (δ ∪ δ') :=
    fun γ δ ↦ (FreeSupFrame.of_sup (γ, δ) (γ', δ')).symm
  rcases hp with ⟨γ, δ⟩ | ⟨γ, δ, a, b⟩ | ⟨γ, δ, hab⟩ | ⟨γ, δ, a, b⟩ |
    ⟨γ, δ, A, hne, hdir⟩ | ⟨γ, δ⟩ | ⟨γ, δ, a, b⟩ | ⟨γ, δ, hab⟩ |
    ⟨γ, δ, a, b⟩ | ⟨γ, δ, A, hne, hdir⟩
  · rw [top_sup_eq, hof, Finset.insert_union]; exact VietPrimeRel.box_top _ _
  · change ((ofS (insert a γ) δ ⊓ ofS (insert b γ) δ) ⊔ ofS (insert (a ⊓ b) γ) δ ⊔
        FreeSupFrame.of (γ', δ'), ofS (insert (a ⊓ b) γ) δ ⊔ FreeSupFrame.of (γ', δ')) ∈
      vietPrimeRel F
    rw [sup_sup_distrib_right, sup_inf_right]; simp_rw [hof, Finset.insert_union]
    exact VietPrimeRel.box_inf _ _ a b
  · rw [sup_sup_distrib_right]; simp_rw [hof, Finset.insert_union]
    exact VietPrimeRel.box_mono _ _ hab
  · change ((ofS (insert a γ) δ ⊓ ofS γ (insert b δ)) ⊔ ofS γ (insert (a ⊓ b) δ) ⊔
        FreeSupFrame.of (γ', δ'), ofS γ (insert (a ⊓ b) δ) ⊔ FreeSupFrame.of (γ', δ')) ∈
      vietPrimeRel F
    rw [sup_sup_distrib_right, sup_inf_right]; simp_rw [hof, Finset.insert_union]
    exact VietPrimeRel.box_inf_diamond_le _ _ a b
  · rw [sup_sup_distrib_right, biSup_sup_of_nonempty hne]; simp_rw [hof, Finset.insert_union]
    exact VietPrimeRel.box_sSup_dir _ _ A hne hdir
  · rw [sup_sup_distrib_right]; simp_rw [hof, Finset.insert_union]
    exact VietPrimeRel.diamond_bot _ _
  · rw [sup_sup_distrib_right]; simp_rw [hof, Finset.insert_union]
    exact VietPrimeRel.diamond_sup _ _ a b
  · rw [sup_sup_distrib_right]; simp_rw [hof, Finset.insert_union]
    exact VietPrimeRel.diamond_mono _ _ hab
  · rw [sup_sup_distrib_right]; simp_rw [hof, Finset.insert_union]
    exact VietPrimeRel.box_sup_le_box_sup_diamond _ _ a b
  · rw [sup_sup_distrib_right, biSup_sup_of_nonempty hne]; simp_rw [hof, Finset.insert_union]
    exact VietPrimeRel.diamond_sSup_dir _ _ A hne hdir

private noncomputable def vietFrameToPrimeHom (F : Type u) [Order.Frame F] :
    FrameHom (VietorisFrame F) (VietFramePrime F) :=
  VietorisFrame.lift (fun a ↦ VietFramePrime.of ({a}, ∅)) (fun a ↦ VietFramePrime.of (∅, {a}))
    (by
      rw [← insert_empty_eq_singleton]
      exact (PresentedSupFrame.mkHom_eq_of_mem (R := vietPrimeRel F)
        (VietPrimeRel.box_top ∅ ∅)).le)
    (fun x y ↦ by
      simp only [← insert_empty_eq_singleton]
      have h := VietFramePrime.mkHom_le_of_relLE (VietPrimeRel.box_inf ∅ ∅ x y)
      rwa [map_inf] at h)
    (fun x y hxy ↦ by
      simp only [← insert_empty_eq_singleton]
      exact VietFramePrime.mkHom_le_of_relLE (VietPrimeRel.box_mono ∅ ∅ hxy))
    (fun x y ↦ by
      simp only [← insert_empty_eq_singleton]
      have h := VietFramePrime.mkHom_le_of_relLE (VietPrimeRel.box_inf_diamond_le ∅ ∅ x y)
      rwa [map_inf] at h)
    (fun _ hne hdir ↦ by
      simp only [← insert_empty_eq_singleton]; exact VietFramePrime.of_box_sSup_dir ∅ ∅ hne hdir)
    (by
      rw [← insert_empty_eq_singleton]
      exact le_bot_iff.mp ((VietFramePrime.of_diamond_bot ∅ ∅).trans VietFramePrime.of_bot.le))
    (fun x y ↦ by
      rw [← insert_empty_eq_singleton]; refine (VietFramePrime.of_diamond_sup ∅ ∅ x y).trans ?_
      rw [insert_empty_eq_singleton, ← Finset.singleton_union,
        ← Finset.union_self (∅ : Finset F), VietFramePrime.of_union_classical, Finset.union_self])
    (fun x y hxy ↦ by
      simp only [← insert_empty_eq_singleton]
      exact VietFramePrime.mkHom_le_of_relLE (VietPrimeRel.diamond_mono ∅ ∅ hxy))
    (fun x y ↦ by
      rw [← VietFramePrime.of_union_classical, Finset.union_empty, Finset.empty_union,
        ← insert_empty_eq_singleton, ← insert_empty_eq_singleton]
      exact VietFramePrime.mkHom_le_of_relLE (VietPrimeRel.box_sup_le_box_sup_diamond ∅ ∅ x y))
    (fun _ hne hdir ↦ by
      simp only [← insert_empty_eq_singleton]
      exact VietFramePrime.of_diamond_sSup_dir ∅ ∅ hne hdir)

private noncomputable def vietPrimeToFrameHom (F : Type u) [Order.Frame F] :
    FrameHom (VietFramePrime F) (VietorisFrame F) :=
  VietFramePrime.lift
    (fun p ↦ p.1.sup VietorisFrame.box ⊔ p.2.sup VietorisFrame.diamond) (by simp)
    (fun _ _ _ _ ↦ by simp only [Finset.sup_union]; exact sup_sup_sup_comm _ _ _ _)
    (fun _ _ ↦ by rw [Finset.sup_insert, VietorisFrame.box_top, top_sup_eq]; exact le_sup_left)
    (fun γ δ a b ↦ by
      simp only [Finset.sup_insert]
      let t := γ.sup VietorisFrame.box ⊔ δ.sup VietorisFrame.diamond
      have h1 : ∀ c, VietorisFrame.box c ⊔ γ.sup VietorisFrame.box ⊔ δ.sup VietorisFrame.diamond =
          VietorisFrame.box c ⊔ t := fun c ↦ by simp only [t]; ac_rfl
      rw [h1 a, h1 b, ← sup_inf_right]
      exact (sup_le_sup_right (VietorisFrame.box_inf_le a b) t).trans (le_of_eq (h1 (a ⊓ b)).symm))
    (fun _ _ _ _ hab ↦ by
      simp only [Finset.sup_insert]
      exact sup_le_sup_right (sup_le_sup_right (VietorisFrame.box_mono hab) _) _)
    (fun γ δ a b ↦ by
      simp only [Finset.sup_insert]
      let t := γ.sup VietorisFrame.box ⊔ δ.sup VietorisFrame.diamond
      have hb : VietorisFrame.box a ⊔ γ.sup VietorisFrame.box ⊔ δ.sup VietorisFrame.diamond =
          t ⊔ VietorisFrame.box a := by simp only [t]; ac_rfl
      have hd : γ.sup VietorisFrame.box ⊔ (VietorisFrame.diamond b ⊔
          δ.sup VietorisFrame.diamond) = t ⊔ VietorisFrame.diamond b := by
        simp only [t]; ac_rfl
      have hd' : γ.sup VietorisFrame.box ⊔ (VietorisFrame.diamond (a ⊓ b) ⊔
          δ.sup VietorisFrame.diamond) = t ⊔ VietorisFrame.diamond (a ⊓ b) := by
        simp only [t]; ac_rfl
      rw [hb, hd, ← sup_inf_left, hd']
      exact sup_le_sup_left (VietorisFrame.box_inf_diamond_le a b) t)
    (fun γ δ A hne hdir ↦ by
      simp only [Finset.sup_insert]
      rw [VietorisFrame.box_sSup_directed hne hdir, sup_assoc, biSup_sup_of_nonempty hne]
      exact iSup₂_le fun a ha ↦ (sup_assoc _ _ _).symm.le.trans (le_biSup
        (fun a ↦ VietorisFrame.box a ⊔ γ.sup VietorisFrame.box ⊔ δ.sup VietorisFrame.diamond) ha))
    (fun _ _ ↦ by rw [Finset.sup_insert, VietorisFrame.diamond_bot, bot_sup_eq])
    (fun _ _ a b ↦ by
      simp only [Finset.sup_insert]
      exact sup_le_sup_left ((sup_le_sup_right (VietorisFrame.diamond_sup_le a b) _).trans
        (sup_assoc _ _ _).le) _)
    (fun _ _ _ _ hab ↦ by
      simp only [Finset.sup_insert]
      exact sup_le_sup_left (sup_le_sup_right (VietorisFrame.diamond_mono hab) _) _)
    (fun _ _ a b ↦ by
      simp only [Finset.sup_insert]
      refine sup_le (sup_le ((VietorisFrame.box_sup_le_box_sup_diamond a b).trans (sup_le
        (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right)))
        (le_sup_right.trans le_sup_left)) (le_sup_right.trans le_sup_right))
    (fun γ δ A hne hdir ↦ by
      simp only [Finset.sup_insert]
      rw [VietorisFrame.diamond_sSup_directed hne hdir, sup_comm (γ.sup VietorisFrame.box),
        sup_assoc, biSup_sup_of_nonempty hne]
      exact iSup₂_le fun a ha ↦ (le_of_eq (by ac_rfl)).trans (le_biSup
        (fun a ↦ γ.sup VietorisFrame.box ⊔
          (VietorisFrame.diamond a ⊔ δ.sup VietorisFrame.diamond)) ha))

private lemma vietFrameToPrimeHom_box (F : Type u) [Order.Frame F] (a : F) :
    vietFrameToPrimeHom F (VietorisFrame.box a) = VietFramePrime.of ({a}, ∅) :=
  VietorisFrame.lift_box _ _ _ _ _ _ _ _ _ _ _ _ a

private lemma vietFrameToPrimeHom_diamond (F : Type u) [Order.Frame F] (a : F) :
    vietFrameToPrimeHom F (VietorisFrame.diamond a) = VietFramePrime.of (∅, {a}) :=
  VietorisFrame.lift_diamond _ _ _ _ _ _ _ _ _ _ _ _ a

private lemma vietPrimeToFrameHom_of (F : Type u) [Order.Frame F] (p : Finset F × Finset F) :
    vietPrimeToFrameHom F (VietFramePrime.of p) =
      p.1.sup VietorisFrame.box ⊔ p.2.sup VietorisFrame.diamond :=
  VietFramePrime.lift_of _ _ _ _ _ _ _ _ _ _ _ _ _ p

/-- Order isomorphism `VietorisFrame F ≃o VietFramePrime F`. -/
noncomputable def vietorisFrameEquivPrime (F : Type u) [Order.Frame F] :
    VietorisFrame F ≃o VietFramePrime F :=
  let f := vietFrameToPrimeHom F; let g := vietPrimeToFrameHom F
  have hgf : g.comp f = FrameHom.id (VietorisFrame F) := VietorisFrame.ext_hom
    (fun a ↦ by simp [f, g, vietFrameToPrimeHom_box, vietPrimeToFrameHom_of])
    (fun a ↦ by simp [f, g, vietFrameToPrimeHom_diamond, vietPrimeToFrameHom_of])
  have hfg : f.comp g = FrameHom.id (VietFramePrime F) := by
    apply VietFramePrime.ext_hom; rintro ⟨γ, δ⟩
    have hbox : f (γ.sup VietorisFrame.box) = VietFramePrime.of (γ, ∅) := by
      induction γ using Finset.induction_on with
      | empty => simp [map_bot]
      | insert a γ _ ih =>
        have hfa : f (VietorisFrame.box a) = VietFramePrime.of ({a}, ∅) :=
          vietFrameToPrimeHom_box F a
        rw [Finset.sup_insert, map_sup, ih, hfa, ← VietFramePrime.of_union_classical,
          Finset.singleton_union, Finset.empty_union]
    have hdia : f (δ.sup VietorisFrame.diamond) = VietFramePrime.of (∅, δ) := by
      induction δ using Finset.induction_on with
      | empty => simp [map_bot]
      | insert a δ _ ih =>
        have hfa : f (VietorisFrame.diamond a) = VietFramePrime.of (∅, {a}) :=
          vietFrameToPrimeHom_diamond F a
        rw [Finset.sup_insert, map_sup, ih, hfa, ← VietFramePrime.of_union_classical,
          Finset.empty_union, Finset.singleton_union]
    change f (g (VietFramePrime.of (γ, δ))) = VietFramePrime.of (γ, δ)
    have hgo : g (VietFramePrime.of (γ, δ)) =
        γ.sup VietorisFrame.box ⊔ δ.sup VietorisFrame.diamond :=
      vietPrimeToFrameHom_of F (γ, δ)
    rw [hgo, map_sup, hbox, hdia, ← VietFramePrime.of_union_classical,
      Finset.union_empty, Finset.empty_union]
  { toFun := f, invFun := g, left_inv := DFunLike.congr_fun hgf,
    right_inv := DFunLike.congr_fun hfg,
    map_rel_iff' {x y} := ⟨fun hxy ↦ calc x = g (f x) := (DFunLike.congr_fun hgf x).symm
      _ ≤ g (f y) := OrderHomClass.mono g hxy
      _ = y := DFunLike.congr_fun hgf y, fun hxy ↦ OrderHomClass.mono f hxy⟩ }

@[simp] theorem vietorisFrameEquivPrime_box {F : Type u} [Order.Frame F] (a : F) :
    vietorisFrameEquivPrime F (VietorisFrame.box a) = VietFramePrime.of ({a}, ∅) :=
  vietFrameToPrimeHom_box F a

@[simp] theorem vietorisFrameEquivPrime_diamond {F : Type u} [Order.Frame F] (a : F) :
    vietorisFrameEquivPrime F (VietorisFrame.diamond a) = VietFramePrime.of (∅, {a}) :=
  vietFrameToPrimeHom_diamond F a

@[simp] theorem vietorisFrameEquivPrime_symm_of {F : Type u} [Order.Frame F] (γ δ : Finset F) :
    (vietorisFrameEquivPrime F).symm (VietFramePrime.of (γ, δ)) =
      γ.sup VietorisFrame.box ⊔ δ.sup VietorisFrame.diamond :=
  vietPrimeToFrameHom_of F (γ, δ)

private def phi0Viet {F : Type u} [Order.Frame F] (p : Finset F × Finset F) : Prop :=
  ∃ c ∈ p.1, c ⊔ p.2.sup id = ⊤

private lemma phi0Viet_mono {F : Type u} [Order.Frame F] : Monotone (phi0Viet (F := F)) := by
  rintro ⟨γ₁, δ₁⟩ ⟨γ₂, δ₂⟩ ⟨hγ, hδ⟩ ⟨c, hc, hcd⟩
  exact ⟨c, hγ hc, top_unique (hcd ▸ sup_le_sup_left (Finset.sup_mono hδ) c)⟩

private lemma ofS_mono {F : Type u} {γ₁ γ₂ δ₁ δ₂ : Finset F}
    (hγ : γ₁ ⊆ γ₂) (hδ : δ₁ ⊆ δ₂) : ofS γ₁ δ₁ ≤ ofS γ₂ δ₂ := by
  have h : ofS γ₁ δ₁ ⊔ ofS γ₂ δ₂ = ofS γ₂ δ₂ := by
    rw [← FreeSupFrame.of_sup (γ₁, δ₁) (γ₂, δ₂)]
    exact congrArg FreeSupFrame.of
      (Prod.ext (Finset.union_eq_right.mpr hγ) (Finset.union_eq_right.mpr hδ))
  exact le_of_le_of_eq le_sup_left h

private lemma liftFreePreframe_biSup_of {S : Type u} [SemilatticeSup S] [OrderBot S]
    {M : Type v} [Order.Frame M] (f₀ : S → M) (hf₀ : Monotone f₀)
    {B : Set S} (hB : B.Nonempty) :
    PresentedSupFrame.liftFreePreframe f₀ hf₀ (⨆ b ∈ B, FreeSupFrame.of b) =
      ⨆ (G : Finset S) (_ : G.Nonempty) (_ : (G : Set S) ⊆ B), f₀ (G.sup id) := by
  let D : Set (FreeSupFrame S) :=
    {q | ∃ G : Finset S, G.Nonempty ∧ (G : Set S) ⊆ B ∧ q = FreeSupFrame.of (G.sup id)}
  obtain ⟨b₀, hb₀⟩ := hB
  have hD_ne : D.Nonempty := ⟨FreeSupFrame.of (({b₀} : Finset S).sup id), {b₀},
    Finset.singleton_nonempty b₀,
    by simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using hb₀, rfl⟩
  have hD_dir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨G₁, hG₁ne, hG₁B, rfl⟩ _ ⟨G₂, hG₂ne, hG₂B, rfl⟩
    refine ⟨FreeSupFrame.of ((G₁ ∪ G₂).sup id), ⟨G₁ ∪ G₂, hG₁ne.mono Finset.subset_union_left,
      (by rw [Finset.coe_union]; exact Set.union_subset hG₁B hG₂B), rfl⟩, ?_, ?_⟩
    · rw [Finset.sup_union, FreeSupFrame.of_sup]; exact le_sup_left
    · rw [Finset.sup_union, FreeSupFrame.of_sup]; exact le_sup_right
  have hsSup : sSup D = ⨆ b ∈ B, FreeSupFrame.of b := by
    refine le_antisymm (sSup_le ?_) (iSup₂_le fun b hb ↦ le_sSup ⟨{b},
      Finset.singleton_nonempty b, by simpa only [Finset.coe_singleton,
        Set.singleton_subset_iff] using hb, by simp only [Finset.sup_singleton, id_eq]⟩)
    rintro _ ⟨G, -, hGB, rfl⟩
    induction G using Finset.induction_on with
    | empty => simp
    | insert s G _ ih =>
      rw [Finset.sup_insert, id_eq, FreeSupFrame.of_sup]
      exact sup_le (le_biSup (fun x ↦ FreeSupFrame.of x) (hGB (Finset.mem_insert_self s G)))
        (ih (Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert s G)) hGB))
  rw [← hsSup, (PresentedSupFrame.liftFreePreframe f₀ hf₀).map_directed_sSup hD_ne hD_dir]
  refine le_antisymm (sSup_le ?_) (iSup₂_le fun G hGne ↦ iSup_le fun hGB ↦ ?_)
  · rintro _ ⟨_, ⟨G, hGne, hGB, rfl⟩, rfl⟩; rw [PresentedSupFrame.liftFreePreframe_of]
    exact le_iSup₂_of_le G hGne (le_iSup (fun _ ↦ f₀ (G.sup id)) hGB)
  · rw [← PresentedSupFrame.liftFreePreframe_of f₀ hf₀ (G.sup id)]
    exact le_sSup ⟨FreeSupFrame.of (G.sup id), ⟨G, hGne, hGB, rfl⟩, rfl⟩

private lemma liftFreePreframe_insert_biSup_eq {S : Type u} [SemilatticeSup S] [OrderBot S]
    (f₀ : S → Prop) (hf₀ : Monotone f₀) (p : S) {B : Set S} (hB : B.Nonempty)
    (hstep : ∀ G : Finset S, G.Nonempty → (G : Set S) ⊆ insert p B → f₀ (G.sup id) →
      ∃ G' : Finset S, G'.Nonempty ∧ (G' : Set S) ⊆ B ∧ f₀ (G'.sup id)) :
    PresentedSupFrame.liftFreePreframe f₀ hf₀ (FreeSupFrame.of p ⊔ ⨆ b ∈ B, FreeSupFrame.of b) =
      PresentedSupFrame.liftFreePreframe f₀ hf₀ (⨆ b ∈ B, FreeSupFrame.of b) := by
  have hins : FreeSupFrame.of p ⊔ ⨆ b ∈ B, FreeSupFrame.of b =
      ⨆ s ∈ insert p B, FreeSupFrame.of s := by simp only [iSup_insert]
  rw [hins, liftFreePreframe_biSup_of f₀ hf₀ ⟨p, Set.mem_insert p B⟩,
    liftFreePreframe_biSup_of f₀ hf₀ hB]
  apply propext; simp only [iSup_Prop_eq]
  exact ⟨fun ⟨G, hGne, hGB, h⟩ ↦ let ⟨G', h1, h2, h3⟩ := hstep G hGne hGB h; ⟨G', h1, h2, h3⟩,
    fun ⟨G, hGne, hGB, h⟩ ↦ ⟨G, hGne, hGB.trans (Set.subset_insert _ _), h⟩⟩

private lemma mem_finset_sup_prod_fst {F : Type u} {G : Finset (Finset F × Finset F)} {c : F}
    (hc : c ∈ (G.sup id).1) : ∃ s ∈ G, c ∈ s.1 := by
  induction G using Finset.induction_on with
  | empty => simp at hc
  | insert s G _ ih =>
    rw [Finset.sup_insert, id_eq] at hc; rcases Finset.mem_union.mp hc with h | h
    · exact ⟨s, Finset.mem_insert_self _ _, h⟩
    · obtain ⟨t, ht, hct⟩ := ih h; exact ⟨t, Finset.mem_insert_of_mem ht, hct⟩

private lemma mem_finset_sup_prod_snd {F : Type u} {G : Finset (Finset F × Finset F)} {d : F}
    (hd : d ∈ (G.sup id).2) : ∃ s ∈ G, d ∈ s.2 := by
  induction G using Finset.induction_on with
  | empty => simp at hd
  | insert s G _ ih =>
    rw [Finset.sup_insert, id_eq] at hd; rcases Finset.mem_union.mp hd with h | h
    · exact ⟨s, Finset.mem_insert_self _ _, h⟩
    · obtain ⟨t, ht, hdt⟩ := ih h; exact ⟨t, Finset.mem_insert_of_mem ht, hdt⟩

private lemma finset_sup_prod_fst_eq {F : Type u} {G : Finset (Finset F × Finset F)}
    (hG : G.Nonempty) (γ : Finset F) (h : ∀ s ∈ G, s.1 = γ) : (G.sup id).1 = γ :=
  Finset.Subset.antisymm (fun _ hc ↦ let ⟨s, hs, hcs⟩ := mem_finset_sup_prod_fst hc; h s hs ▸ hcs)
    (let ⟨s₀, hs₀⟩ := hG; h s₀ hs₀ ▸ (Finset.le_sup (f := id) hs₀).1)

private lemma finset_sup_prod_snd_eq {F : Type u} {G : Finset (Finset F × Finset F)}
    (hG : G.Nonempty) (δ : Finset F) (h : ∀ s ∈ G, s.2 = δ) : (G.sup id).2 = δ :=
  Finset.Subset.antisymm (fun _ hd ↦ let ⟨s, hs, hds⟩ := mem_finset_sup_prod_snd hd; h s hs ▸ hds)
    (let ⟨s₀, hs₀⟩ := hG; h s₀ hs₀ ▸ (Finset.le_sup (f := id) hs₀).2)

private lemma exists_sup_eq_top_of_sSup_directed {F : Type u} [Order.Frame F]
    [Order.IsCompactFrame F] {A : Set F} (hne : A.Nonempty) (hdir : DirectedOn (· ≤ ·) A)
    {d : F} (hd : sSup A ⊔ d = ⊤) : ∃ a ∈ A, a ⊔ d = ⊤ := by
  let S : Set F := (· ⊔ d) '' A
  have hStop : ⊤ ≤ sSup S := by
    rw [← hd]; obtain ⟨a₀, ha₀⟩ := hne
    exact sup_le (sSup_le fun a ha ↦ le_sup_left.trans (le_sSup ⟨a, ha, rfl⟩))
      (le_sup_right.trans (le_sSup ⟨a₀, ha₀, rfl⟩))
  obtain ⟨_, ⟨a, ha, rfl⟩, ha_top⟩ := (Order.isCompactFrame_iff.mp inferInstance) S (sSup S)
    (hne.image _) (hdir.mono_comp fun _ _ h ↦ sup_le_sup_right h d) (isLUB_sSup S) hStop
  exact ⟨a, ha, top_unique ha_top⟩

private lemma phi0Viet_respects_vietPrimeRel {F : Type u} [Order.Frame F]
    [Order.IsCompactFrame F] :
    ∀ p ∈ vietPrimeRel F,
      PresentedSupFrame.liftFreePreframe (phi0Viet (F := F)) phi0Viet_mono p.1 =
      PresentedSupFrame.liftFreePreframe (phi0Viet (F := F)) phi0Viet_mono p.2 := by
  let ψ := PresentedSupFrame.liftFreePreframe (phi0Viet (F := F)) phi0Viet_mono
  intro p hp
  rcases hp with ⟨γ, δ⟩ | ⟨γ, δ, a, b⟩ | ⟨γ, δ, hab⟩ | ⟨γ, δ, a, b⟩ |
    ⟨γ, δ, A, hne, hdir⟩ | ⟨γ, δ⟩ | ⟨γ, δ, a, b⟩ | ⟨γ, δ, hab⟩ |
    ⟨γ, δ, a, b⟩ | ⟨γ, δ, A, hne, hdir⟩
  · rw [map_top, PresentedSupFrame.liftFreePreframe_of]
    exact propext ⟨fun _ ↦ ⟨⊤, Finset.mem_insert_self ⊤ γ, top_sup_eq _⟩, fun _ ↦ trivial⟩
  · change ψ ((ofS (insert a γ) δ ⊓ ofS (insert b γ) δ) ⊔ ofS (insert (a ⊓ b) γ) δ) =
      ψ (ofS (insert (a ⊓ b) γ) δ)
    rw [sup_inf_right, ← FreeSupFrame.of_sup, ← FreeSupFrame.of_sup, map_inf,
      PresentedSupFrame.liftFreePreframe_of, PresentedSupFrame.liftFreePreframe_of,
      PresentedSupFrame.liftFreePreframe_of]
    apply propext; simp only [phi0Viet, Prod.fst_sup, Prod.snd_sup, Finset.union_self]
    refine ⟨fun ⟨⟨c₁, hc₁, h1⟩, ⟨c₂, hc₂, h2⟩⟩ ↦ ?_, fun ⟨c, hc, h⟩ ↦
      ⟨⟨c, Finset.mem_union_right _ hc, h⟩, ⟨c, Finset.mem_union_right _ hc, h⟩⟩⟩
    by_cases hca : c₁ = a
    · by_cases hcb : c₂ = b
      · exact ⟨a ⊓ b, Finset.mem_insert_self _ γ,
          by rw [sup_inf_right, ← hca, h1, ← hcb, h2, top_inf_eq]⟩
      · exact ⟨c₂, (Finset.mem_union.mp hc₂).elim
          (fun h ↦ Finset.mem_insert_of_mem ((Finset.mem_insert.mp h).resolve_left hcb)) id, h2⟩
    · exact ⟨c₁, (Finset.mem_union.mp hc₁).elim
        (fun h ↦ Finset.mem_insert_of_mem ((Finset.mem_insert.mp h).resolve_left hca)) id, h1⟩
  · rename_i a b
    rw [← FreeSupFrame.of_sup, PresentedSupFrame.liftFreePreframe_of,
      PresentedSupFrame.liftFreePreframe_of]
    apply propext; simp only [phi0Viet, Prod.fst_sup, Prod.snd_sup, Finset.union_self]
    refine ⟨fun ⟨c, hc, hcd⟩ ↦ ?_, fun ⟨c, hc, hcd⟩ ↦ ⟨c, Finset.mem_union_right _ hc, hcd⟩⟩
    rcases Finset.mem_union.mp hc with hc1 | hc2
    · rcases Finset.mem_insert.mp hc1 with rfl | hcγ
      · exact ⟨b, Finset.mem_insert_self b γ, top_unique (hcd ▸ sup_le_sup_right hab _)⟩
      · exact ⟨c, Finset.mem_insert_of_mem hcγ, hcd⟩
    · exact ⟨c, hc2, hcd⟩
  · change ψ ((ofS (insert a γ) δ ⊓ ofS γ (insert b δ)) ⊔ ofS γ (insert (a ⊓ b) δ)) =
      ψ (ofS γ (insert (a ⊓ b) δ))
    rw [sup_inf_right, ← FreeSupFrame.of_sup, ← FreeSupFrame.of_sup, map_inf,
      PresentedSupFrame.liftFreePreframe_of, PresentedSupFrame.liftFreePreframe_of,
      PresentedSupFrame.liftFreePreframe_of]
    apply propext; simp only [phi0Viet, Prod.fst_sup, Prod.snd_sup, Finset.union_self]
    refine ⟨fun ⟨⟨c₁, hc₁, h1⟩, ⟨c₂, hc₂, h2⟩⟩ ↦ ?_, fun ⟨c, hc, h⟩ ↦
      ⟨⟨c, Finset.mem_union_right _ hc,
          top_unique (h ▸ sup_le_sup_left (Finset.sup_mono Finset.subset_union_right) c)⟩,
       ⟨c, hc, top_unique (h ▸ sup_le_sup_left (Finset.sup_mono Finset.subset_union_right) c)⟩⟩⟩
    have hs1 : (δ ∪ insert (a ⊓ b) δ).sup id = (a ⊓ b) ⊔ δ.sup id := by
      rw [Finset.sup_union, Finset.sup_insert, id_eq, sup_left_comm, sup_idem]
    have hs2 : (insert b δ ∪ insert (a ⊓ b) δ).sup id = b ⊔ δ.sup id := by
      rw [Finset.sup_union, Finset.sup_insert, Finset.sup_insert, id_eq]
      exact sup_eq_left.mpr (sup_le (inf_le_right.trans le_sup_left) le_sup_right)
    rw [hs1] at h1; rw [hs2] at h2; rw [Finset.sup_insert, id_eq]
    rcases Finset.mem_union.mp hc₁ with hc₁' | hc₁γ
    · rcases Finset.mem_insert.mp hc₁' with rfl | hc₁γ
      · have h1' : c₁ ⊔ δ.sup id = ⊤ := top_unique
          (h1 ▸ sup_le le_sup_left (sup_le (inf_le_left.trans le_sup_left) le_sup_right))
        have hL : c₂ ⊔ (c₁ ⊔ δ.sup id) = ⊤ := top_unique (h1'.ge.trans le_sup_right)
        have htop : (c₁ ⊔ (c₂ ⊔ δ.sup id)) ⊓ (b ⊔ (c₂ ⊔ δ.sup id)) = ⊤ := by
          rw [sup_left_comm c₁ c₂, sup_left_comm b c₂, hL, h2, top_inf_eq]
        rw [← sup_inf_right, sup_left_comm] at htop; exact ⟨c₂, hc₂, htop⟩
      · exact ⟨c₁, hc₁γ, h1⟩
    · exact ⟨c₁, hc₁γ, h1⟩
  · have himg : (⨆ a ∈ A, FreeSupFrame.of (insert a γ, δ)) =
        ⨆ s ∈ (fun a ↦ (insert a γ, δ)) '' A, FreeSupFrame.of s := by simp only [iSup_image]
    rw [himg]
    refine liftFreePreframe_insert_biSup_eq (phi0Viet (F := F)) phi0Viet_mono _ (hne.image _) ?_
    rintro G hGne hGB ⟨c, hc, hcd⟩
    rw [finset_sup_prod_snd_eq hGne δ fun s hs ↦ by rcases hGB hs with rfl | ⟨_, _, rfl⟩ <;> rfl]
      at hcd
    obtain ⟨s, hsG, hcs⟩ := mem_finset_sup_prod_fst hc
    obtain ⟨a, haA, hphi⟩ : ∃ a ∈ A, phi0Viet (insert a γ, δ) := by
      rcases hGB hsG with rfl | ⟨a, haA, rfl⟩
      · rcases Finset.mem_insert.mp hcs with rfl | hcγ
        · obtain ⟨a, haA, had⟩ := exists_sup_eq_top_of_sSup_directed hne hdir hcd
          exact ⟨a, haA, a, Finset.mem_insert_self a γ, had⟩
        · obtain ⟨a₀, ha₀⟩ := hne; exact ⟨a₀, ha₀, c, Finset.mem_insert_of_mem hcγ, hcd⟩
      · exact ⟨a, haA, c, hcs, hcd⟩
    exact ⟨{(insert a γ, δ)}, Finset.singleton_nonempty _,
      by simp only [Finset.coe_singleton, Set.singleton_subset_iff]; exact ⟨a, haA, rfl⟩,
      by simpa only [Finset.sup_singleton, id_eq] using hphi⟩
  · rw [← FreeSupFrame.of_sup, PresentedSupFrame.liftFreePreframe_of,
      PresentedSupFrame.liftFreePreframe_of]
    simp only [phi0Viet, Prod.fst_sup, Prod.snd_sup,
      Finset.sup_union, Finset.sup_insert, id_eq, bot_sup_eq, sup_idem]
  · rw [← FreeSupFrame.of_sup, PresentedSupFrame.liftFreePreframe_of,
      PresentedSupFrame.liftFreePreframe_of]
    have hsup : (insert (a ⊔ b) δ ∪ insert a (insert b δ)).sup id =
        (insert a (insert b δ)).sup id := by
      rw [Finset.sup_union, Finset.sup_insert, Finset.sup_insert, Finset.sup_insert, id_eq]
      exact sup_eq_right.mpr (sup_le (sup_le le_sup_left (le_sup_left.trans le_sup_right))
        (le_sup_right.trans le_sup_right))
    simp only [phi0Viet, Prod.fst_sup, Prod.snd_sup, Finset.union_self, hsup]
  · rename_i a b
    rw [← FreeSupFrame.of_sup, PresentedSupFrame.liftFreePreframe_of,
      PresentedSupFrame.liftFreePreframe_of]
    have hsup : (insert a δ ∪ insert b δ).sup id = (insert b δ).sup id := by
      rw [Finset.sup_union, Finset.sup_insert, Finset.sup_insert, id_eq]
      exact sup_eq_right.mpr (sup_le (hab.trans le_sup_left) le_sup_right)
    simp only [phi0Viet, Prod.fst_sup, Prod.snd_sup, Finset.union_self, hsup]
  · rw [← FreeSupFrame.of_sup, PresentedSupFrame.liftFreePreframe_of,
      PresentedSupFrame.liftFreePreframe_of]
    apply propext; simp only [phi0Viet, Prod.fst_sup, Prod.snd_sup]
    have hs : (δ ∪ insert b δ).sup id = (insert b δ).sup id := by
      rw [Finset.sup_union, Finset.sup_insert, id_eq, sup_left_comm, sup_idem]
    rw [hs]
    refine ⟨fun ⟨c, hc, hcd⟩ ↦ ?_, fun ⟨c, hc, hcd⟩ ↦ ⟨c, Finset.mem_union_right _ hc, hcd⟩⟩
    rcases Finset.mem_union.mp hc with hc1 | hc2
    · rcases Finset.mem_insert.mp hc1 with rfl | hcγ
      · rw [Finset.sup_insert, id_eq, sup_assoc, ← sup_assoc b, sup_idem] at hcd
        exact ⟨a, Finset.mem_insert_self a γ, by rw [Finset.sup_insert, id_eq]; exact hcd⟩
      · exact ⟨c, Finset.mem_insert_of_mem hcγ, hcd⟩
    · exact ⟨c, hc2, hcd⟩
  · have himg : (⨆ a ∈ A, FreeSupFrame.of (γ, insert a δ)) =
        ⨆ s ∈ (fun a ↦ (γ, insert a δ)) '' A, FreeSupFrame.of s := by simp only [iSup_image]
    rw [himg]
    refine liftFreePreframe_insert_biSup_eq (phi0Viet (F := F)) phi0Viet_mono _ (hne.image _) ?_
    rintro G hGne hGB ⟨c, hc, hcd⟩
    have hfst : (G.sup id).1 = γ := finset_sup_prod_fst_eq hGne γ fun s hs ↦ by
      rcases hGB hs with rfl | ⟨_, _, rfl⟩ <;> rfl
    rw [hfst] at hc
    by_cases htop : (γ, insert (sSup A) δ) ∈ G
    · have hsnd : (G.sup id).2.sup id = sSup A ⊔ δ.sup id := by
        refine le_antisymm (Finset.sup_le fun d hd ↦ ?_) ?_
        · obtain ⟨s, hsG, hds⟩ := mem_finset_sup_prod_snd hd
          rcases hGB hsG with rfl | ⟨a, haA, rfl⟩ <;> rcases Finset.mem_insert.mp hds with rfl | h
          · exact le_sup_left
          · exact (Finset.le_sup (f := id) h).trans le_sup_right
          · exact (le_sSup haA).trans le_sup_left
          · exact (Finset.le_sup (f := id) h).trans le_sup_right
        · have hle : (insert (sSup A) δ).sup id ≤ (G.sup id).2.sup id :=
            Finset.sup_mono (f := id) (Finset.le_sup (f := id) htop).2
          rwa [Finset.sup_insert, id_eq] at hle
      rw [hsnd] at hcd
      have hcd' : sSup A ⊔ (c ⊔ δ.sup id) = ⊤ := by rw [← hcd]; ac_rfl
      obtain ⟨a, haA, hca⟩ := exists_sup_eq_top_of_sSup_directed hne hdir hcd'
      have hphi : phi0Viet (γ, insert a δ) :=
        ⟨c, hc, by rw [Finset.sup_insert, id_eq, ← hca]; ac_rfl⟩
      exact ⟨{(γ, insert a δ)}, Finset.singleton_nonempty _,
        by simp only [Finset.coe_singleton, Set.singleton_subset_iff]; exact ⟨a, haA, rfl⟩,
        by simp only [Finset.sup_singleton, id_eq]; exact hphi⟩
    · exact ⟨G, hGne, fun s hs ↦ (hGB hs).elim (fun h ↦ False.elim (htop (h ▸ hs))) id,
        c, hfst ▸ hc, hcd⟩

private noncomputable def phiPreframeHomViet (F : Type u) [Order.Frame F]
    [Order.IsCompactFrame F] : Order.PreframeMorphism (VietFramePrime F) Prop :=
  PresentedSupFrame.liftPreframe (vietPrimeRel F) (vietPrimeRel_stable F)
    (phi0Viet (F := F)) phi0Viet_mono phi0Viet_respects_vietPrimeRel

private lemma phiPreframeHomViet_imp_top_le {F : Type u} [Order.Frame F] [Order.IsCompactFrame F]
    {x : VietFramePrime F} (hx : phiPreframeHomViet F x) : ⊤ ≤ x := by
  let φ := phiPreframeHomViet F; let mkHomR := PresentedSupFrame.mkHom (vietPrimeRel F)
  obtain ⟨I, rfl⟩ := PresentedSupFrame.mkHom_surjective (vietPrimeRel F) x
  let k := φ.comp mkHomR.toPreframeMorphism
  let D : Set (FreeSupFrame (Finset F × Finset F)) :=
    Order.Ideal.principal '' (I : Set (FreeBoundedDistrib (Finset F × Finset F)))
  have hD_ne : D.Nonempty := ⟨Order.Ideal.principal ⊥, ⊥, I.bot_mem, rfl⟩
  have hD_dir : DirectedOn (· ≤ ·) D := fun _ ⟨d₁, hd₁, h1⟩ _ ⟨d₂, hd₂, h2⟩ ↦
    ⟨Order.Ideal.principal (d₁ ⊔ d₂), ⟨d₁ ⊔ d₂, Order.Ideal.sup_mem hd₁ hd₂, rfl⟩,
      h1 ▸ by simp [le_sup_left], h2 ▸ by simp [le_sup_right]⟩
  have hI_sup : sSup D = I := le_antisymm
    (sSup_le fun _ ⟨_, hd, heq⟩ ↦ heq ▸ Order.Ideal.principal_le_iff.mpr hd)
    fun d hd ↦ Order.Ideal.principal_le_iff.mp (le_sSup ⟨d, hd, rfl⟩)
  have hkI : k I := hx
  rw [← hI_sup, k.map_directed_sSup hD_ne hD_dir, sSup_Prop_eq] at hkI
  obtain ⟨_, ⟨_, ⟨d, hdI, rfl⟩, rfl⟩, hkd⟩ := hkI
  induction d using FreeBoundedDistrib.ind with
  | h K =>
    rw [FreeSupFrame.principal_mkFinset_eq_finset_inf] at hkd
    have hK_one : K.inf (fun s ↦ VietFramePrime.of s) = (⊤ : VietFramePrime F) := by
      rw [← Finset.inf_top (s := K)]
      refine Finset.inf_congr rfl fun s hs ↦ VietFramePrime.of_eq_top_of_exists ?_
      have hks : φ (VietFramePrime.of s) := (OrderHomClass.mono k (Finset.inf_le hs)) hkd
      have hφs : φ (VietFramePrime.of s) = phi0Viet s :=
        PresentedSupFrame.liftPreframe_of (vietPrimeRel F) (vietPrimeRel_stable F)
          (phi0Viet (F := F)) phi0Viet_mono phi0Viet_respects_vietPrimeRel s
      rwa [hφs] at hks
    have hm_le : (mkHomR (Order.Ideal.principal (FreeBoundedDistrib.mkFinset K)) :
        VietFramePrime F) ≤ mkHomR I :=
      OrderHomClass.mono mkHomR (Order.Ideal.principal_le_iff.mpr hdI)
    rw [FreeSupFrame.principal_mkFinset_eq_finset_inf, map_finset_inf] at hm_le
    change K.inf (fun s ↦ VietFramePrime.of s) ≤ mkHomR I at hm_le; rwa [hK_one] at hm_le

private lemma isCompactFrame_vietFramePrime {F : Type u} [Order.Frame F] [Order.IsCompactFrame F] :
    Order.IsCompactFrame (VietFramePrime F) := by
  rw [Order.isCompactFrame_iff]
  intro D _ hne hdir hlub hu
  have hphi : phiPreframeHomViet F (sSup D) := by
    have hD : sSup D = ⊤ := top_unique (hlub.sSup_eq ▸ hu); rw [hD, map_top]; trivial
  rw [(phiPreframeHomViet F).map_directed_sSup hne hdir, sSup_Prop_eq] at hphi
  obtain ⟨_, ⟨x, hxD, rfl⟩, hxphi⟩ := hphi
  exact ⟨x, hxD, phiPreframeHomViet_imp_top_le hxphi⟩

end VietPrimePrivate

/-- Preservation of frame compactness by `VietorisFrame` (Example 5.15). -/
instance VietorisFrame.instIsCompactFrame {F : Type u} [Order.Frame F] [Order.IsCompactFrame F] :
    Order.IsCompactFrame (VietorisFrame F) :=
  let _ : Order.IsCompactFrame (VietFramePrime F) := isCompactFrame_vietFramePrime
  Order.IsCompactFrame.of_orderIso (vietorisFrameEquivPrime F).symm

/-! ### Functoriality on `Frm` and restriction to `KRFrmCat` -/

section VietorisFunctor

/-- Functorial action of `VietorisFrame` on a frame homomorphism `f : FrameHom F F'`. -/
noncomputable def vietorisFrameMap {F F' : Type u} [Order.Frame F] [Order.Frame F']
    (f : FrameHom F F') : FrameHom (VietorisFrame F) (VietorisFrame F') := axMap vietSystem.{u} f

@[simp] theorem vietorisFrameMap_box {F F' : Type u} [Order.Frame F] [Order.Frame F']
    (f : FrameHom F F') (a : F) :
    vietorisFrameMap f (VietorisFrame.box a) = VietorisFrame.box (f a) :=
  axMap_of vietSystem.{u} f ⟨vBox, fun _ ↦ a⟩

@[simp] theorem vietorisFrameMap_diamond {F F' : Type u} [Order.Frame F] [Order.Frame F']
    (f : FrameHom F F') (a : F) :
    vietorisFrameMap f (VietorisFrame.diamond a) = VietorisFrame.diamond (f a) :=
  axMap_of vietSystem.{u} f ⟨vDia, fun _ ↦ a⟩

/-- The Vietoris frame endofunctor `V : Frm.{u} ⥤ Frm.{u}`. -/
@[expose] noncomputable def vietorisFrameFunctor : Frm.{u} ⥤ Frm.{u} where
  obj F := Frm.of (VietorisFrame F)
  map f := Frm.ofHom (vietorisFrameMap f.hom)
  map_id _ := by apply Frm.hom_ext; apply VietorisFrame.ext_hom <;> intro a <;> simp
  map_comp _ _ := by apply Frm.hom_ext; apply VietorisFrame.ext_hom <;> intro a <;> simp

@[simp] theorem vietorisFrameFunctor_obj (F : Frm.{u}) :
    vietorisFrameFunctor.obj F = Frm.of (VietorisFrame F) := rfl

@[simp] theorem vietorisFrameFunctor_map {F G : Frm.{u}} (f : F ⟶ G) :
    vietorisFrameFunctor.map f = Frm.ofHom (vietorisFrameMap f.hom) := rfl

/-- Restriction of `vietorisFrameFunctor` to the full subcategory `Locale.KRFrmCat` of compact
regular frames (Example 5.15). -/
@[expose] noncomputable def vietorisKRFrmFunctor : Locale.KRFrmCat.{u} ⥤ Locale.KRFrmCat.{u} where
  obj L :=
    let _ := L.property.1; let _ := L.property.2
    ⟨vietorisFrameFunctor.obj L.obj,
      VietorisFrame.instIsCompactFrame, VietorisFrame.instIsRegularFrame⟩
  map f := ObjectProperty.homMk (vietorisFrameFunctor.map f.hom)
  map_id L := by apply ObjectProperty.hom_ext; exact vietorisFrameFunctor.map_id L.obj
  map_comp f g := by apply ObjectProperty.hom_ext; exact vietorisFrameFunctor.map_comp f.hom g.hom

@[simp] theorem vietorisKRFrmFunctor_obj_obj (L : Locale.KRFrmCat.{u}) :
    (vietorisKRFrmFunctor.obj L).obj = Frm.of (VietorisFrame L.obj) := rfl

@[simp] theorem vietorisKRFrmFunctor_map_hom {L M : Locale.KRFrmCat.{u}} (f : L ⟶ M) :
    (vietorisKRFrmFunctor.map f).hom = vietorisFrameFunctor.map f.hom := rfl

/-- Non-vacuity: `VietorisFrame F` is nontrivial (`⊤ ≠ ⊥`) for every frame `F`. -/
theorem vietorisFrame_nontrivial (F : Type u) [Order.Frame F] :
    Nontrivial (VietorisFrame F) := by
  let φ : FrameHom (VietorisFrame F) Prop := VietorisFrame.lift (fun _ ↦ True) (fun _ ↦ False)
    (fun _ ↦ trivial) (fun _ _ _ ↦ trivial) (fun _ _ _ h ↦ h) (fun _ _ ⟨_, h⟩ ↦ h)
    (fun A ⟨a, ha⟩ _ _ ↦ by simp only [iSup_Prop_eq]; exact ⟨a, ha, trivial⟩) rfl
    (fun _ _ h ↦ Or.inl h) (fun _ _ _ h ↦ h) (fun _ _ h ↦ Or.inl h) (fun _ _ _ h ↦ h.elim)
  exact ⟨⟨⊤, ⊥, fun h ↦ by
    have h' := congrArg φ h; rw [map_top, map_bot] at h'; exact h'.mp trivial⟩⟩

/-- Non-vacuity of `vietorisKRFrmFunctor`: on `Opens (CompHaus.of PUnit.{u + 1})`,
`box ⊥ ≠ ⊤` and `diamond ⊤ ≠ ⊥`. -/
theorem vietorisKRFrmFunctor_nonvacuous :
    let L : Locale.KRFrmCat.{u} := ⟨Frm.of (Opens (CompHaus.of PUnit.{u + 1})),
      Opens.isCompactFrame_iff_compactSpace.mpr inferInstance,
      Opens.isRegularFrame_iff_regularSpace.mpr inferInstance⟩
    VietorisFrame.box (⊥ : L.obj) ≠ ⊤ ∧ VietorisFrame.diamond (⊤ : L.obj) ≠ ⊥ := by
  intro L
  let pt : CompHaus.of PUnit.{u + 1} := PUnit.unit
  let φ : FrameHom (VietorisFrame L.obj) Prop :=
    VietorisFrame.lift (fun a : L.obj ↦ pt ∈ a) (fun a : L.obj ↦ pt ∈ a)
      (fun _ ↦ Opens.mem_top pt) (fun _ _ ⟨hx, hy⟩ ↦ ⟨hx, hy⟩) (fun _ _ h hx ↦ h hx)
      (fun _ _ ⟨hx, hy⟩ ↦ ⟨hx, hy⟩)
      (fun A _ _ h ↦ by simpa only [iSup_Prop_eq, exists_prop] using Opens.mem_sSup.mp h)
      rfl (fun _ _ hx ↦ hx.elim Or.inl Or.inr) (fun _ _ h hx ↦ h hx)
      (fun _ _ hx ↦ hx.elim Or.inl Or.inr)
      (fun A _ _ h ↦ by simpa only [iSup_Prop_eq, exists_prop] using Opens.mem_sSup.mp h)
  have hbox : φ (VietorisFrame.box (⊥ : L.obj)) = (pt ∈ (⊥ : L.obj)) :=
    VietorisFrame.lift_box _ _ _ _ _ _ _ _ _ _ _ _ ⊥
  have hdia : φ (VietorisFrame.diamond (⊤ : L.obj)) = (pt ∈ (⊤ : L.obj)) :=
    VietorisFrame.lift_diamond _ _ _ _ _ _ _ _ _ _ _ _ ⊤
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg φ h; rw [hbox, map_top] at h'; exact h'.mpr trivial
  · have h' := congrArg φ h; rw [hdia, map_bot] at h'; exact h'.mp (Opens.mem_top pt)

end VietorisFunctor

end Papers.arxiv_1903_08837
