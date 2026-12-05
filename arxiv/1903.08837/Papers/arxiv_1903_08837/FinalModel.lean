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

public import PaperLib.Order.Frame.CompactRegular
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Papers.arxiv_1903_08837.OpenLiftings

import all Papers.arxiv_1903_08837.Defs

/-!
# Final Geometric Models and Modal–Behavioral Equivalence

Formalizes §7 (`L2710-3185`) of `cgl-lmcs-revision1.tex`
(`arXiv:1903.08837v7`, LMCS 18(4:10), 2022): `PreservesSobriety`, `lem-norm`, `FinalFrame` (`E`),
`ch3-def-th-map`, `lem_delta_weldef`, `finalModel` (`thm-final-modT`), `thm-me-be`, `rem-top-sob`.

## Main definitions

- `PreservesSobriety`: sobriety preservation for `TopCat` functors (`asm:final`, `L2761-2776`).
- `ModalFormulaEquiv`, `FinalFrame`, `toFinalFrame`: Lindenbaum–Tarski frame `E` (`L2778-2838`).
- `finalSpace`, `thMap`, `deltaHom`, `finalModel`, `finalModel_isTerminal`: `thm-final-modT` model.
- `finalSpaceSob`, `finalModelSob`, `finalModelSob_isTerminal`: `SobCat` model (`rem-top-sob`).

## Main results

- `coherentNormalForm_sem`, `preimage_spatialOpenHom_thMap`: `lem-norm` (`L2791-2823`) & `eqiii`.
- `lem_delta_weldef_le`, `lem_delta_weldef`: well-definedness of `δ` (`lem-delta-weldef`).
- `finalModel_models_iff`, `modalEquiv_iff_behavEquiv`: Truth Lemma & `thm-me-be` (`L3039-3164`).
- `finalModelSob_models_iff`, `modalEquiv_iff_behavEquiv_sob`: `rem-top-sob`; `finalModel_nonvac`.

## Formalization notes

None.

## References

- N. Bezhanishvili, J. de Groot, Y. Venema, *Coalgebraic Geometric Logic: Basic Theory*,
  `arXiv:1903.08837v7`, LMCS 18(4:10), 2022, DOI: `10.46298/LMCS-18(4:10)2022`.
- J. Adámek, S. Milius, J. Velebil, *A general final coalgebra theorem*, MSCS 15(3) (2005).
- C. Kupke, A. Kurz, Y. Venema, *Stone coalgebras*, Theor. Comput. Sci. 327(1) (2004).
- L. S. Moss, I. D. Viglizzo, *Final coalgebras for functors on measurable spaces*, Inf. Comp. 2006.
-/

public section

namespace Papers.arxiv_1903_08837

open CategoryTheory TopologicalSpace Locale

universe u_Φ w u u_top u_C v_C v v₁ v₂ v₃ v₄

/-! ### Sobriety preservation, semantic equivalence, and normal form (§7) -/

section NormalForm

private lemma le_biSup_mem {α : Type*} {L : Type*} [CompleteLattice L]
    (S : Set α) (f : α → L) {x : α} (hx : x ∈ S) : f x ≤ ⨆ y ∈ S, f y :=
  le_trans (le_iSup (fun _ : x ∈ S ↦ f x) hx) (le_iSup (fun y ↦ ⨆ _ : y ∈ S, f y) x)

/-- An endofunctor `T : TopCat ⥤ TopCat` preserves sobriety if `T.obj X` is `T₀` and
quasi-sober whenever `X` is `T₀` and quasi-sober. -/
@[expose] def PreservesSobriety (T : TopCat.{u_top} ⥤ TopCat.{u_top}) : Prop :=
  ∀ X : TopCat.{u_top}, T0Space X → QuasiSober X → T0Space (T.obj X) ∧ QuasiSober (T.obj X)

/-- Unfolding characterization of `PreservesSobriety`. -/
theorem preservesSobriety_iff (T : TopCat.{u_top} ⥤ TopCat.{u_top}) :
    PreservesSobriety T ↔
      ∀ X : TopCat.{u_top}, T0Space X → QuasiSober X →
        T0Space (T.obj X) ∧ QuasiSober (T.obj X) :=
  Iff.rfl

/-- Semantic equivalence `φ ≡_{T, Λ} ψ` across all geometric `T`-models. -/
@[expose] def ModalFormulaEquiv {C : Type u_C} [Category.{v_C} C]
    {U_Top : C ⥤ TopCat.{u_top}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u_top, u_C, v_C, w} U_Top T)
    (φ ψ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) : Prop :=
  ∀ X : GeometricModel U_Top T Φ, φ.eval Λ X = ψ.eval Λ X

/-- Characterization of `ModalFormulaEquiv` via mutual semantic evaluations. -/
theorem modalFormulaEquiv_iff {C : Type u_C} [Category.{v_C} C]
    {U_Top : C ⥤ TopCat.{u_top}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u_top, u_C, v_C, w} U_Top T)
    (φ ψ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    ModalFormulaEquiv Λ φ ψ ↔ ∀ X : GeometricModel U_Top T Φ, φ.eval Λ X = ψ.eval Λ X :=
  Iff.rfl

/-- Two formulas are semantically equivalent iff each is a semantic consequence of the other. -/
theorem modalFormulaEquiv_iff_semConseq {C : Type u_C} [Category.{v_C} C]
    {U_Top : C ⥤ TopCat.{u_top}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u_top, u_C, v_C, w} U_Top T)
    (φ ψ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    ModalFormulaEquiv Λ φ ψ ↔ SemConseq Λ φ ψ ∧ SemConseq Λ ψ φ :=
  ⟨fun h ↦ ⟨fun X ↦ (h X).le, fun X ↦ (h X).ge⟩,
   fun ⟨h₁, h₂⟩ X ↦ le_antisymm (h₁ X) (h₂ X)⟩

/-- Embed a set of coherent formulas as a disjunction in `GML.{u_Φ, w, max u_Φ w v}`. -/
def semGmlOfCoherentSet {Φ : Type u_Φ} {Op : Type w} {arity : Op → ℕ}
    (S : Set (CoherentGML Φ Op arity)) : GML.{u_Φ, w, max u_Φ w v} Φ Op arity :=
  .or fun c : ULift.{v} S ↦ c.down.1.toGML

private def cohEval {C : Type u_C} [Category.{v_C} C]
    {U_Top : C ⥤ TopCat.{u_top}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u_top, u_C, v_C, w} U_Top T)
    (X : GeometricModel U_Top T Φ) (c : CoherentGML Φ Λ.Op Λ.arity) :
    Opens (U_Top.obj X.coalg.V) :=
  (c.toGML : GML.{u_Φ, w, 0} Φ Λ.Op Λ.arity).eval Λ X

private lemma CoherentGML.eval_toGML_eq {C : Type u_C} [Category.{v_C} C]
    {U_Top : C ⥤ TopCat.{u_top}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u_top, u_C, v_C, w} U_Top T)
    (X : GeometricModel U_Top T Φ) (c : CoherentGML Φ Λ.Op Λ.arity) :
    (c.toGML : GML.{u_Φ, w, v₁} Φ Λ.Op Λ.arity).eval Λ X =
      (c.toGML : GML.{u_Φ, w, v₂} Φ Λ.Op Λ.arity).eval Λ X := by
  induction c with
  | top => rfl
  | bot =>
    change (GML.bot : GML.{u_Φ, w, v₁} Φ Λ.Op Λ.arity).eval Λ X =
      (GML.bot : GML.{u_Φ, w, v₂} Φ Λ.Op Λ.arity).eval Λ X
    simp only [GML.eval_bot]
  | var _ => rfl
  | and a b ih₁ ih₂ =>
    change (a.toGML.and b.toGML : GML.{u_Φ, w, v₁} Φ Λ.Op Λ.arity).eval Λ X =
      (a.toGML.and b.toGML : GML.{u_Φ, w, v₂} Φ Λ.Op Λ.arity).eval Λ X
    simp only [GML.eval_and, ih₁, ih₂]
  | sup a b ih₁ ih₂ =>
    change (GML.sup a.toGML b.toGML : GML.{u_Φ, w, v₁} Φ Λ.Op Λ.arity).eval Λ X =
      (GML.sup a.toGML b.toGML : GML.{u_Φ, w, v₂} Φ Λ.Op Λ.arity).eval Λ X
    simp only [GML.eval_sup, ih₁, ih₂]
  | mod op args ih =>
    change (GML.mod op fun i ↦ (args i).toGML : GML.{u_Φ, w, v₁} Φ Λ.Op Λ.arity).eval Λ X =
      (GML.mod op fun i ↦ (args i).toGML : GML.{u_Φ, w, v₂} Φ Λ.Op Λ.arity).eval Λ X
    simp only [GML.eval_mod]; congr 2; funext i; exact ih i

private lemma eval_semGmlOfCoherentSet {C : Type u_C} [Category.{v_C} C]
    {U_Top : C ⥤ TopCat.{u_top}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u_top, u_C, v_C, w} U_Top T)
    (X : GeometricModel U_Top T Φ) (S : Set (CoherentGML Φ Λ.Op Λ.arity)) :
    (semGmlOfCoherentSet.{u_Φ, w, v} S).eval Λ X = ⨆ c ∈ S, cohEval Λ X c := by
  change (⨆ c : ULift.{v} S,
    (c.down.1.toGML : GML.{u_Φ, w, max u_Φ w v} Φ Λ.Op Λ.arity).eval Λ X) = _
  refine le_antisymm
    (iSup_le fun c ↦ (CoherentGML.eval_toGML_eq Λ X c.down.1).le.trans
      (le_biSup_mem S (cohEval Λ X) c.down.2))
    (iSup₂_le fun c hc ↦ (CoherentGML.eval_toGML_eq Λ X c).le.trans
      (le_iSup (fun d : ULift.{v} S ↦
        (d.down.1.toGML : GML.{u_Φ, w, max u_Φ w v} Φ Λ.Op Λ.arity).eval Λ X) ⟨⟨c, hc⟩⟩))

private lemma biSup_coherent_prod {C : Type u_C} [Category.{v_C} C]
    {U_Top : C ⥤ TopCat.{u_top}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u_top, u_C, v_C, w} U_Top T) (X : GeometricModel U_Top T Φ)
    (A B : Set (CoherentGML Φ Λ.Op Λ.arity)) :
    (⨆ c ∈ { c : CoherentGML Φ Λ.Op Λ.arity | ∃ c₁ ∈ A, ∃ c₂ ∈ B, c = .and c₁ c₂ },
      cohEval Λ X c) =
    (⨆ c₁ ∈ A, cohEval Λ X c₁) ⊓ (⨆ c₂ ∈ B, cohEval Λ X c₂) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun _ ⟨c₁, hc₁, c₂, hc₂, hc⟩ ↦ hc ▸ ?_
    exact inf_le_inf (le_biSup_mem A (cohEval Λ X) hc₁) (le_biSup_mem B (cohEval Λ X) hc₂)
  · rw [iSup_inf_eq]
    refine iSup_le fun c₁ ↦ ?_
    rw [iSup_inf_eq]
    refine iSup_le fun hc₁ ↦ ?_
    rw [inf_iSup_eq]
    refine iSup_le fun c₂ ↦ ?_
    rw [inf_iSup_eq]
    refine iSup_le fun hc₂ ↦ ?_
    exact le_biSup_mem { c : CoherentGML Φ Λ.Op Λ.arity | ∃ c₁ ∈ A, ∃ c₂ ∈ B, c = .and c₁ c₂ }
      (cohEval Λ X) ⟨c₁, hc₁, c₂, hc₂, rfl⟩

private def listSupCoherent {Φ : Type u_Φ} {Op : Type w} {arity : Op → ℕ} :
    List (CoherentGML Φ Op arity) → CoherentGML Φ Op arity
  | [] => .bot
  | c :: cs => .sup c (listSupCoherent cs)

private lemma eval_listSupCoherent {C : Type u_C} [Category.{v_C} C]
    {U_Top : C ⥤ TopCat.{u_top}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u_top, u_C, v_C, w} U_Top T) (X : GeometricModel U_Top T Φ)
    (l : List (CoherentGML Φ Λ.Op Λ.arity)) :
    ((listSupCoherent l).toGML : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity).eval Λ X =
      ⨆ c ∈ l, cohEval Λ X c := by
  induction l with
  | nil =>
    change (GML.bot : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity).eval Λ X = ⨆ c ∈ ([] : List _), cohEval Λ X c
    simp [GML.eval_bot]
  | cons c cs ih =>
    change (GML.sup c.toGML (listSupCoherent cs).toGML :
        GML.{u_Φ, w, v} Φ Λ.Op Λ.arity).eval Λ X = _
    simp only [GML.eval_sup, ih]
    refine le_antisymm (sup_le ?_ ?_) (iSup₂_le fun d hd ↦ ?_)
    · exact (CoherentGML.eval_toGML_eq Λ X c).le.trans
        (le_biSup_mem { d | d ∈ c :: cs } (cohEval Λ X) List.mem_cons_self)
    · exact iSup₂_le fun d hd ↦
        le_biSup_mem { x | x ∈ c :: cs } (cohEval Λ X) (List.mem_cons_of_mem c hd)
    · rcases List.mem_cons.mp hd with rfl | hds
      · exact le_sup_of_le_left (CoherentGML.eval_toGML_eq Λ X d).le
      · exact le_sup_of_le_right (le_biSup_mem { x | x ∈ cs } (cohEval Λ X) hds)

private lemma biSup_coherentSet_eq_listSup {C : Type u_C} [Category.{v_C} C]
    {U_Top : C ⥤ TopCat.{u_top}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u_top, u_C, v_C, w} U_Top T)
    (X : GeometricModel U_Top T Φ) (S : Set (CoherentGML Φ Λ.Op Λ.arity)) :
    (⨆ c ∈ S, cohEval Λ X c) =
      ⨆ l : { l : List (CoherentGML Φ Λ.Op Λ.arity) // ∀ c ∈ l, c ∈ S },
        ((listSupCoherent l.1).toGML : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity).eval Λ X := by
  refine le_antisymm (iSup₂_le fun c hc ↦ ?_) (iSup_le fun ⟨l, hl⟩ ↦ ?_)
  · have hm : ∀ x ∈ [c], x ∈ S := fun x hx ↦ by rcases List.mem_singleton.mp hx with rfl; exact hc
    have hle : cohEval Λ X c ≤
        ((listSupCoherent [c]).toGML : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity).eval Λ X := by
      change cohEval Λ X c ≤
        (GML.sup c.toGML GML.bot : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity).eval Λ X
      simp only [GML.eval_sup, GML.eval_bot, sup_bot_eq]
      exact (CoherentGML.eval_toGML_eq Λ X c).le
    exact hle.trans (le_iSup (fun m : { l : List _ // ∀ d ∈ l, d ∈ S } ↦
      ((listSupCoherent m.1).toGML : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity).eval Λ X) ⟨[c], hm⟩)
  · rw [eval_listSupCoherent]
    exact iSup₂_le fun c hc ↦ le_biSup_mem S (cohEval Λ X) (hl c hc)

private lemma coherentNormalForm_mod_aux {C : Type u_C} [Category.{v_C} C]
    {U_Top : C ⥤ TopCat.{u_top}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u_top, u_C, v_C, w} U_Top T)
    (hScott : Λ.IsScottCont) (op : Λ.Op) :
    ∀ (m k : ℕ), m + k = Λ.arity op →
      ∀ (args : Fin (Λ.arity op) → GML.{u_Φ, w, v} Φ Λ.Op Λ.arity),
      (∀ j : Fin (Λ.arity op), j.1 < k →
        ∃ c : CoherentGML Φ Λ.Op Λ.arity, args j = c.toGML) →
      (∀ j : Fin (Λ.arity op), k ≤ j.1 →
        ∃ S : Set (CoherentGML Φ Λ.Op Λ.arity), ∀ X : GeometricModel U_Top T Φ,
          (args j).eval Λ X = ⨆ c ∈ S, cohEval Λ X c) →
      ∃ S : Set (CoherentGML Φ Λ.Op Λ.arity), ∀ X : GeometricModel U_Top T Φ,
        (GML.mod op args).eval Λ X = ⨆ c ∈ S, cohEval Λ X c := by
  intro m; induction m with
  | zero =>
    intro k hk args hc _
    choose c hca using fun j : Fin (Λ.arity op) ↦ hc j (by omega)
    refine ⟨{.mod op c}, fun X ↦ ?_⟩
    rw [show args = fun j ↦ (c j).toGML from funext hca]
    simp only [iSup_singleton]
    exact CoherentGML.eval_toGML_eq Λ X (.mod op c)
  | succ m ih =>
    intro k hk args hc hs
    let i₀ : Fin (Λ.arity op) := ⟨k, by omega⟩
    obtain ⟨S₀, hS₀⟩ := hs i₀ le_rfl
    let ι₀ := { l : List (CoherentGML Φ Λ.Op Λ.arity) // ∀ c ∈ l, c ∈ S₀ }
    let A : ι₀ → GML.{u_Φ, w, v} Φ Λ.Op Λ.arity := fun l ↦ (listSupCoherent l.1).toGML
    have hbr : ∀ l : ι₀, ∃ S_l : Set (CoherentGML Φ Λ.Op Λ.arity),
        ∀ X : GeometricModel U_Top T Φ,
          (GML.mod op (Function.update args i₀ (A l))).eval Λ X =
            ⨆ c ∈ S_l, cohEval Λ X c := fun l ↦
      ih (k + 1) (by omega) (Function.update args i₀ (A l))
        (fun j hj ↦ if hji : j = i₀ then hji ▸ ⟨listSupCoherent l.1, by simp [A]⟩
          else by have : j.1 ≠ k := fun h ↦ hji (Fin.ext h); simpa [hji] using hc j (by omega))
        (fun j hj ↦ by
          have hji : j ≠ i₀ := fun h ↦ by subst h; simp [i₀] at hj
          simpa [hji] using hs j (by omega))
    choose S_l hSl using hbr
    refine ⟨⋃ l : ι₀, S_l l, fun X ↦ ?_⟩
    let evalL : ι₀ → Opens (U_Top.obj X.coalg.V) := fun l ↦ (A l).eval Λ X
    let A_X : Set (Opens (U_Top.obj X.coalg.V)) := Set.range evalL
    have hAne : A_X.Nonempty := ⟨evalL ⟨[], fun _ h ↦ nomatch h⟩, ⟨_, rfl⟩⟩
    have hAdir : DirectedOn (· ≤ ·) A_X := by
      rintro _ ⟨l₁, rfl⟩ _ ⟨l₂, rfl⟩
      let l' : ι₀ := ⟨l₁.1 ++ l₂.1, fun x hx ↦ (List.mem_append.mp hx).elim (l₁.2 x) (l₂.2 x)⟩
      refine ⟨evalL l', ⟨l', rfl⟩, ?_, ?_⟩
      · simp only [evalL, A, eval_listSupCoherent]
        exact iSup₂_le fun c hc ↦
          le_biSup_mem { x | x ∈ l'.1 } (cohEval Λ X) (List.mem_append_left l₂.1 hc)
      · simp only [evalL, A, eval_listSupCoherent]
        exact iSup₂_le fun c hc ↦
          le_biSup_mem { x | x ∈ l'.1 } (cohEval Λ X) (List.mem_append_right l₁.1 hc)
    have heqArg : (fun j ↦ (args j).eval Λ X) =
        Function.update (fun j ↦ (args j).eval Λ X) i₀ (sSup A_X) := by
      funext j; by_cases hj : j = i₀
      · subst hj; rw [Function.update_self, hS₀ X, biSup_coherentSet_eq_listSup Λ X S₀, sSup_range]
      · simp [hj]
    have hSc := hScott op i₀ X.coalg.V (fun j ↦ (args j).eval Λ X) A_X hAne hAdir
    rw [GML.eval_mod]
    conv_lhs => rw [heqArg, hSc]
    have hupd : ∀ l : ι₀, Function.update (fun j ↦ (args j).eval Λ X) i₀ (evalL l) =
        fun j ↦ (Function.update args i₀ (A l) j).eval Λ X := fun l ↦ by
      funext j; by_cases hj : j = i₀ <;> simp [hj, evalL]
    have hiSup_eq : (⨆ b ∈ A_X, (Λ.lifting op).app X.coalg.V
        (Function.update (fun j ↦ (args j).eval Λ X) i₀ b)) =
        ⨆ l : ι₀, (Λ.lifting op).app X.coalg.V
          (fun j ↦ (Function.update args i₀ (A l) j).eval Λ X) :=
      le_antisymm
        (iSup₂_le fun _ ⟨l, hl⟩ ↦ hl ▸ hupd l ▸ le_iSup (fun m : ι₀ ↦ (Λ.lifting op).app X.coalg.V
          (fun j ↦ (Function.update args i₀ (A m) j).eval Λ X)) l)
        (iSup_le fun l ↦ (hupd l).symm ▸ le_biSup_mem A_X (fun b ↦ (Λ.lifting op).app X.coalg.V
          (Function.update (fun j ↦ (args j).eval Λ X) i₀ b)) ⟨l, rfl⟩)
    rw [hiSup_eq, map_iSup (Opens.comap (U_Top.map X.coalg.str).hom)]
    refine le_antisymm (iSup_le fun l ↦ ?_) (iSup₂_le fun c hc ↦ ?_)
    · change (GML.mod op (Function.update args i₀ (A l))).eval Λ X ≤ _
      rw [hSl l X]
      exact iSup₂_le fun c hc ↦ le_biSup_mem (⋃ l, S_l l) (cohEval Λ X) (Set.mem_iUnion.mpr ⟨l, hc⟩)
    · obtain ⟨l, hcl⟩ := Set.mem_iUnion.mp hc
      have hc' : cohEval Λ X c ≤ (GML.mod op (Function.update args i₀ (A l))).eval Λ X := by
        rw [hSl l X]; exact le_biSup_mem (S_l l) (cohEval Λ X) hcl
      exact hc'.trans (le_iSup (fun m : ι₀ ↦ Opens.comap (U_Top.map X.coalg.str).hom
        ((Λ.lifting op).app X.coalg.V (fun j ↦ (Function.update args i₀ (A m) j).eval Λ X))) l)

private theorem exists_coherentSet_eval_eq {C : Type u_C} [Category.{v_C} C]
    {U_Top : C ⥤ TopCat.{u_top}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u_top, u_C, v_C, w} U_Top T)
    (hScott : Λ.IsScottCont) (φ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    ∃ S : Set (CoherentGML Φ Λ.Op Λ.arity), ∀ X : GeometricModel U_Top T Φ,
      φ.eval Λ X = ⨆ c ∈ S, cohEval Λ X c := by
  induction φ with
  | top => exact ⟨{.top}, fun X ↦ by rw [iSup_singleton]; rfl⟩
  | var p => exact ⟨{.var p}, fun X ↦ by rw [iSup_singleton]; rfl⟩
  | and _ _ ih₁ ih₂ =>
    obtain ⟨S₁, h₁⟩ := ih₁; obtain ⟨S₂, h₂⟩ := ih₂
    exact ⟨{ c : CoherentGML Φ Λ.Op Λ.arity | ∃ c₁ ∈ S₁, ∃ c₂ ∈ S₂, c = .and c₁ c₂ }, fun X ↦ by
      rw [GML.eval_and, h₁ X, h₂ X, biSup_coherent_prod]⟩
  | or f ih =>
    choose S hS using ih
    refine ⟨⋃ i, S i, fun X ↦ ?_⟩
    rw [GML.eval_or]
    refine le_antisymm (iSup_le fun i ↦ ?_) (iSup₂_le fun c hc ↦ ?_)
    · rw [hS i X]
      exact iSup₂_le fun c hc ↦ le_biSup_mem (⋃ i, S i) (cohEval Λ X) (Set.mem_iUnion.mpr ⟨i, hc⟩)
    · obtain ⟨i, hci⟩ := Set.mem_iUnion.mp hc
      exact (hS i X ▸ le_biSup_mem (S i) (cohEval Λ X) hci).trans
        (le_iSup (fun j ↦ (f j).eval Λ X) i)
  | mod op args ih =>
    exact coherentNormalForm_mod_aux Λ hScott op (Λ.arity op) 0 (by simp) args
      (fun j hj ↦ absurd hj (Nat.not_lt_zero _)) (fun j _ ↦ ih j)

/-- Normal form lemma (`lem-norm`): under Scott-continuity of `Λ`, every `GML` formula is
semantically equivalent to an arbitrary disjunction of coherent formulas. -/
theorem coherentNormalForm_sem {C : Type u_C} [Category.{v_C} C]
    {U_Top : C ⥤ TopCat.{u_top}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u_top, u_C, v_C, w} U_Top T)
    (hScott : Λ.IsScottCont) (φ : GML.{u_Φ, w, max u_Φ w v} Φ Λ.Op Λ.arity) :
    ∃ S : Set (CoherentGML Φ Λ.Op Λ.arity),
      ModalFormulaEquiv Λ φ (semGmlOfCoherentSet.{u_Φ, w, v} S) := by
  obtain ⟨S, hS⟩ := exists_coherentSet_eval_eq Λ hScott φ
  exact ⟨S, fun X ↦ (hS X).trans (eval_semGmlOfCoherentSet Λ X S).symm⟩

end NormalForm

/-! ### The semantic Lindenbaum–Tarski frame `FinalFrame` (§7) -/

section FinalFrameDef

/-- Equivalence relation on lifted sets of coherent formulas induced by semantic equivalence. -/
@[expose] def coherentSetoid (Φ : Type u_Φ) {C : Type u_C} [Category.{v_C} C]
    {U_Top : C ⥤ TopCat.{u_top}} {T : C ⥤ C}
    (Λ : GeometricModalSig.{u_top, u_C, v_C, w} U_Top T) :
    Setoid (ULift.{u_top} (Set (CoherentGML Φ Λ.Op Λ.arity))) where
  r S₁ S₂ := ∀ X : GeometricModel U_Top T Φ,
    (⨆ c ∈ S₁.down, (c.toGML : GML.{u_Φ, w, 0} Φ Λ.Op Λ.arity).eval Λ X) =
      (⨆ c ∈ S₂.down, (c.toGML : GML.{u_Φ, w, 0} Φ Λ.Op Λ.arity).eval Λ X)
  iseqv :=
    { refl := fun _ _ ↦ rfl
      symm := fun h X ↦ (h X).symm
      trans := fun h₁ h₂ X ↦ (h₁ X).trans (h₂ X) }

/-- The small Lindenbaum–Tarski frame `E` of `GML(Φ, Λ)` formulas modulo semantic equivalence. -/
@[expose] def FinalFrame (Φ : Type u_Φ) {C : Type u_C} [Category.{v_C} C]
    {U_Top : C ⥤ TopCat.{u_top}} {T : C ⥤ C}
    (Λ : GeometricModalSig.{u_top, u_C, v_C, w} U_Top T) : Type (max u_Φ w u_top) :=
  Quotient (coherentSetoid Φ Λ)

namespace FinalFrame

section FrameInstance

variable (Φ : Type u_Φ) {C : Type u_C} [Category.{v_C} C] {U_Top : C ⥤ TopCat.{u_top}} {T : C ⥤ C}
  (Λ : GeometricModalSig.{u_top, u_C, v_C, w} U_Top T)

/-- Evaluate an equivalence class `e : FinalFrame Φ Λ` in a geometric `T`-model `X`. -/
@[expose] noncomputable def evalModel (X : GeometricModel U_Top T Φ) (e : FinalFrame Φ Λ) :
    Opens (U_Top.obj X.coalg.V) :=
  Quotient.lift
    (fun S ↦ ⨆ c ∈ S.down, (c.toGML : GML.{u_Φ, w, 0} Φ Λ.Op Λ.arity).eval Λ X)
    (fun _ _ h ↦ by dsimp [HasEquiv.Equiv, Setoid.r, coherentSetoid] at h; exact h X) e

@[simp]
theorem evalModel_mk (X : GeometricModel U_Top T Φ)
    (S : ULift.{u_top} (Set (CoherentGML Φ Λ.Op Λ.arity))) :
    evalModel Φ Λ X (Quotient.mk (coherentSetoid Φ Λ) S) =
      ⨆ c ∈ S.down, (c.toGML : GML.{u_Φ, w, 0} Φ Λ.Op Λ.arity).eval Λ X := rfl

noncomputable instance instOrderFrame : Order.Frame (FinalFrame Φ Λ) := by
  let s := coherentSetoid Φ Λ
  let mk : ULift.{u_top} (Set (CoherentGML Φ Λ.Op Λ.arity)) → FinalFrame Φ Λ := Quotient.mk s
  let out : FinalFrame Φ Λ → ULift.{u_top} (Set (CoherentGML Φ Λ.Op Λ.arity)) :=
    Quotient.out (s := s)
  have hout : ∀ q : FinalFrame Φ Λ, mk (out q) = q := Quotient.out_eq (s := s)
  let ev (X : GeometricModel U_Top T Φ) (c : CoherentGML Φ Λ.Op Λ.arity) :=
    (c.toGML : GML.{u_Φ, w, 0} Φ Λ.Op Λ.arity).eval Λ X
  have le_mem : ∀ {α : Type u_top} [CompleteLattice α]
      {S : Set (CoherentGML Φ Λ.Op Λ.arity)} (f : CoherentGML Φ Λ.Op Λ.arity → α)
      {c : CoherentGML Φ Λ.Op Λ.arity}, c ∈ S → f c ≤ ⨆ d ∈ S, f d := fun {α} _ {S} f {c} hc ↦
    le_trans (le_iSup (fun _ : c ∈ S ↦ f c) hc) (le_iSup (fun d ↦ ⨆ _ : d ∈ S, f d) c)
  have hUnion : ∀ (X : GeometricModel U_Top T Φ) (A B : Set (CoherentGML Φ Λ.Op Λ.arity)),
      (⨆ c ∈ A ∪ B, ev X c) = (⨆ c ∈ A, ev X c) ⊔ (⨆ c ∈ B, ev X c) := fun X A B ↦
    le_antisymm
      (iSup₂_le fun _ hc ↦ hc.elim
        (fun h ↦ le_sup_of_le_left (le_mem (ev X) h))
        (fun h ↦ le_sup_of_le_right (le_mem (ev X) h)))
      (sup_le (iSup₂_le fun _ hc ↦ le_mem (ev X) (Or.inl hc))
        (iSup₂_le fun _ hc ↦ le_mem (ev X) (Or.inr hc)))
  have hProd : ∀ (X : GeometricModel U_Top T Φ) (A B : Set (CoherentGML Φ Λ.Op Λ.arity)),
      (⨆ c ∈ { c : CoherentGML Φ Λ.Op Λ.arity | ∃ c₁ ∈ A, ∃ c₂ ∈ B, c = .and c₁ c₂ }, ev X c) =
        (⨆ c₁ ∈ A, ev X c₁) ⊓ (⨆ c₂ ∈ B, ev X c₂) := fun X A B ↦ by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun _ ⟨c₁, hc₁, c₂, hc₂, hc⟩ ↦ hc ▸ ?_
      exact inf_le_inf (le_mem (ev X) hc₁) (le_mem (ev X) hc₂)
    · rw [iSup_inf_eq]
      refine iSup_le fun c₁ ↦ ?_
      rw [iSup_inf_eq]
      refine iSup_le fun hc₁ ↦ ?_
      rw [inf_iSup_eq]
      refine iSup_le fun c₂ ↦ ?_
      rw [inf_iSup_eq]
      refine iSup_le fun hc₂ ↦ ?_
      exact le_mem (S := { c : CoherentGML Φ Λ.Op Λ.arity | ∃ c₁ ∈ A, ∃ c₂ ∈ B, c = .and c₁ c₂ })
        (ev X) ⟨c₁, hc₁, c₂, hc₂, rfl⟩
  let le : FinalFrame Φ Λ → FinalFrame Φ Λ → Prop :=
    fun a b ↦ ∀ X : GeometricModel U_Top T Φ, evalModel Φ Λ X a ≤ evalModel Φ Λ X b
  let top : FinalFrame Φ Λ := mk ⟨{.top}⟩
  let bot : FinalFrame Φ Λ := mk ⟨∅⟩
  let sup : FinalFrame Φ Λ → FinalFrame Φ Λ → FinalFrame Φ Λ :=
    Quotient.lift₂ (s₁ := s) (s₂ := s) (fun S₁ S₂ ↦ mk ⟨S₁.down ∪ S₂.down⟩)
      fun S₁ S₂ T₁ T₂ h₁ h₂ ↦ Quotient.sound (s := s) fun X ↦ by
        dsimp only [HasEquiv.Equiv, Setoid.r, coherentSetoid] at h₁ h₂
        change (⨆ c ∈ S₁.down ∪ S₂.down, ev X c) = ⨆ c ∈ T₁.down ∪ T₂.down, ev X c
        rw [hUnion, hUnion, h₁ X, h₂ X]
  let inf : FinalFrame Φ Λ → FinalFrame Φ Λ → FinalFrame Φ Λ :=
    Quotient.lift₂ (s₁ := s) (s₂ := s)
      (fun S₁ S₂ ↦ mk ⟨{ c | ∃ c₁ ∈ S₁.down, ∃ c₂ ∈ S₂.down, c = .and c₁ c₂ }⟩)
      fun S₁ S₂ T₁ T₂ h₁ h₂ ↦ Quotient.sound (s := s) fun X ↦ by
        dsimp only [HasEquiv.Equiv, Setoid.r, coherentSetoid] at h₁ h₂
        change (⨆ c ∈ { c | ∃ c₁ ∈ S₁.down, ∃ c₂ ∈ S₂.down, c = .and c₁ c₂ }, ev X c) =
          ⨆ c ∈ { c | ∃ c₁ ∈ T₁.down, ∃ c₂ ∈ T₂.down, c = .and c₁ c₂ }, ev X c
        rw [hProd, hProd, h₁ X, h₂ X]
  let sSupFn : Set (FinalFrame Φ Λ) → FinalFrame Φ Λ := fun U ↦ mk ⟨⋃ q ∈ U, (out q).down⟩
  have heval_top : ∀ X, evalModel Φ Λ X top = ⊤ := fun X ↦ by
    change (⨆ c ∈ ({.top} : Set (CoherentGML Φ Λ.Op Λ.arity)), ev X c) = ⊤
    rw [iSup_singleton]; rfl
  have heval_bot : ∀ X, evalModel Φ Λ X bot = ⊥ := fun X ↦ by
    change (⨆ c ∈ (∅ : Set (CoherentGML Φ Λ.Op Λ.arity)), ev X c) = ⊥
    simp
  have heval_sup : ∀ X a b, evalModel Φ Λ X (sup a b) = evalModel Φ Λ X a ⊔ evalModel Φ Λ X b :=
    fun X ↦ Quotient.ind fun Sa ↦ Quotient.ind fun Sb ↦ hUnion X Sa.down Sb.down
  have heval_inf : ∀ X a b, evalModel Φ Λ X (inf a b) = evalModel Φ Λ X a ⊓ evalModel Φ Λ X b :=
    fun X ↦ Quotient.ind fun Sa ↦ Quotient.ind fun Sb ↦ hProd X Sa.down Sb.down
  have heval_sSup : ∀ X U, evalModel Φ Λ X (sSupFn U) = ⨆ q ∈ U, evalModel Φ Λ X q := fun X U ↦ by
    refine le_antisymm (iSup₂_le fun c hc ↦ ?_) (iSup₂_le fun q hq ↦ ?_)
    · obtain ⟨q, hq, hcq⟩ := Set.mem_iUnion₂.mp hc
      have hq' : evalModel Φ Λ X (mk (out q)) = evalModel Φ Λ X q :=
        congrArg (evalModel Φ Λ X) (hout q)
      exact (le_mem (ev X) hcq).trans hq'.le |>.trans
        (le_trans (le_iSup (fun _ : q ∈ U ↦ evalModel Φ Λ X q) hq)
          (le_iSup (fun r ↦ ⨆ _ : r ∈ U, evalModel Φ Λ X r) q))
    · have hq' : evalModel Φ Λ X q = evalModel Φ Λ X (mk (out q)) :=
        congrArg (evalModel Φ Λ X) (hout q).symm
      rw [hq']
      exact iSup₂_le fun c hc ↦ le_mem (ev X) (Set.mem_iUnion₂.mpr ⟨q, hq, hc⟩)
  let _ : CompleteLattice (FinalFrame Φ Λ) :=
    { le := le
      le_refl := fun _ _ ↦ le_rfl
      le_trans := fun _ _ _ h₁ h₂ X ↦ (h₁ X).trans (h₂ X)
      le_antisymm := Quotient.ind fun _ ↦ Quotient.ind fun _ h₁ h₂ ↦
        Quotient.sound (s := s) fun X ↦ le_antisymm (h₁ X) (h₂ X)
      top := top, bot := bot, sup := sup, inf := inf, sSup := sSupFn
      sInf := fun U ↦ sSupFn { x | ∀ t ∈ U, le x t }
      le_top := fun _ X ↦ heval_top X ▸ le_top
      bot_le := fun _ X ↦ heval_bot X ▸ bot_le
      le_sup_left := fun _ _ X ↦ heval_sup X _ _ ▸ le_sup_left
      le_sup_right := fun _ _ X ↦ heval_sup X _ _ ▸ le_sup_right
      sup_le := fun _ _ _ h₁ h₂ X ↦ heval_sup X _ _ ▸ sup_le (h₁ X) (h₂ X)
      inf_le_left := fun _ _ X ↦ heval_inf X _ _ ▸ inf_le_left
      inf_le_right := fun _ _ X ↦ heval_inf X _ _ ▸ inf_le_right
      le_inf := fun _ _ _ h₁ h₂ X ↦ heval_inf X _ _ ▸ le_inf (h₁ X) (h₂ X)
      isLUB_sSup := fun U ↦
        ⟨fun q hq X ↦ heval_sSup X U ▸ le_trans (le_iSup (fun _ : q ∈ U ↦ evalModel Φ Λ X q) hq)
            (le_iSup (fun r ↦ ⨆ _ : r ∈ U, evalModel Φ Λ X r) q),
         fun _ hu X ↦ heval_sSup X U ▸ iSup₂_le fun _ hq ↦ hu hq X⟩
      isGLB_sInf := fun U ↦
        ⟨fun _ hq X ↦ heval_sSup X _ ▸ iSup₂_le fun _ hr ↦ hr _ hq X,
         fun u hu X ↦ heval_sSup X _ ▸ le_trans
            (le_iSup (fun _ : u ∈ { x | ∀ t ∈ U, le x t } ↦ evalModel Φ Λ X u) hu)
            (le_iSup (fun r ↦ ⨆ _ : r ∈ { x | ∀ t ∈ U, le x t }, evalModel Φ Λ X r) u)⟩ }
  refine Order.Frame.ofMinimalAxioms { inf_sSup_le_iSup_inf := fun a U X ↦ ?_ }
  have h1 : evalModel Φ Λ X (a ⊓ sSup U) =
      ⨆ b ∈ U, evalModel Φ Λ X a ⊓ evalModel Φ Λ X b := by
    change evalModel Φ Λ X (inf a (sSupFn U)) = _
    rw [heval_inf, heval_sSup, inf_iSup₂_eq]
  rw [h1]
  exact iSup₂_le fun b hb ↦ (heval_inf X a b).ge.trans
    ((le_iSup (fun _ : b ∈ U ↦ a ⊓ b) hb |>.trans
      (le_iSup (fun r : FinalFrame Φ Λ ↦ ⨆ _ : r ∈ U, a ⊓ r) b)) X)

/-- Frame homomorphism evaluating `FinalFrame Φ Λ` inside `Opens (U_Top.obj X.coalg.V)`. -/
noncomputable def evalModelHom (X : GeometricModel U_Top T Φ) :
    FrameHom (FinalFrame Φ Λ) (Opens (U_Top.obj X.coalg.V)) where
  toFun := evalModel Φ Λ X
  map_inf' := Quotient.ind fun Sa ↦ Quotient.ind fun Sb ↦ by
    change evalModel Φ Λ X (Quotient.mk (coherentSetoid Φ Λ)
        ⟨{ c : CoherentGML Φ Λ.Op Λ.arity |
            ∃ c₁ ∈ Sa.down, ∃ c₂ ∈ Sb.down, c = .and c₁ c₂ }⟩) =
      evalModel Φ Λ X (Quotient.mk (coherentSetoid Φ Λ) Sa) ⊓
        evalModel Φ Λ X (Quotient.mk (coherentSetoid Φ Λ) Sb)
    rw [evalModel_mk, evalModel_mk, evalModel_mk]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun _ ⟨c₁, hc₁, c₂, hc₂, hc⟩ ↦ hc ▸ ?_
      exact inf_le_inf
        ((le_iSup (fun _ : c₁ ∈ Sa.down ↦
            (c₁.toGML : GML.{u_Φ, w, 0} Φ Λ.Op Λ.arity).eval Λ X) hc₁).trans
          (le_iSup (fun d ↦ ⨆ _ : d ∈ Sa.down,
            (d.toGML : GML.{u_Φ, w, 0} Φ Λ.Op Λ.arity).eval Λ X) c₁))
        ((le_iSup (fun _ : c₂ ∈ Sb.down ↦
            (c₂.toGML : GML.{u_Φ, w, 0} Φ Λ.Op Λ.arity).eval Λ X) hc₂).trans
          (le_iSup (fun d ↦ ⨆ _ : d ∈ Sb.down,
            (d.toGML : GML.{u_Φ, w, 0} Φ Λ.Op Λ.arity).eval Λ X) c₂))
    · rw [iSup_inf_eq]
      refine iSup_le fun c₁ ↦ ?_
      rw [iSup_inf_eq]
      refine iSup_le fun hc₁ ↦ ?_
      rw [inf_iSup_eq]
      refine iSup_le fun c₂ ↦ ?_
      rw [inf_iSup_eq]
      refine iSup_le fun hc₂ ↦ ?_
      exact (le_iSup (fun _ : CoherentGML.and c₁ c₂ ∈
          { c : CoherentGML Φ Λ.Op Λ.arity |
            ∃ c₁ ∈ Sa.down, ∃ c₂ ∈ Sb.down, c = .and c₁ c₂ } ↦
          ((CoherentGML.and c₁ c₂).toGML : GML.{u_Φ, w, 0} Φ Λ.Op Λ.arity).eval Λ X)
        ⟨c₁, hc₁, c₂, hc₂, rfl⟩).trans
        (le_iSup (fun d ↦ ⨆ _ : d ∈
          { c : CoherentGML Φ Λ.Op Λ.arity |
            ∃ c₁ ∈ Sa.down, ∃ c₂ ∈ Sb.down, c = .and c₁ c₂ },
          (d.toGML : GML.{u_Φ, w, 0} Φ Λ.Op Λ.arity).eval Λ X) (.and c₁ c₂))
  map_top' := by
    change evalModel Φ Λ X (Quotient.mk (coherentSetoid Φ Λ) ⟨{.top}⟩) = ⊤
    rw [evalModel_mk, iSup_singleton]; rfl
  map_sSup' U := by
    rw [sSup_image]
    change evalModel Φ Λ X (Quotient.mk (coherentSetoid Φ Λ)
        ⟨⋃ q ∈ U, (Quotient.out q).down⟩) = ⨆ q ∈ U, evalModel Φ Λ X q
    rw [evalModel_mk]
    refine le_antisymm (iSup₂_le fun c hc ↦ ?_) (iSup₂_le fun q hq ↦ ?_)
    · obtain ⟨q, hq, hcq⟩ := Set.mem_iUnion₂.mp hc
      have hq' : evalModel Φ Λ X (Quotient.mk (coherentSetoid Φ Λ) (Quotient.out q)) =
          evalModel Φ Λ X q := congrArg (evalModel Φ Λ X) (Quotient.out_eq q)
      exact (le_biSup_mem (Quotient.out q).down
        (fun d ↦ (d.toGML : GML.{u_Φ, w, 0} Φ Λ.Op Λ.arity).eval Λ X) hcq).trans
        hq'.le |>.trans
        (le_biSup_mem U (evalModel Φ Λ X) hq)
    · have hq' : evalModel Φ Λ X q =
          evalModel Φ Λ X (Quotient.mk (coherentSetoid Φ Λ) (Quotient.out q)) :=
        congrArg (evalModel Φ Λ X) (Quotient.out_eq q).symm
      rw [hq']
      exact iSup₂_le fun c hc ↦ le_biSup_mem (⋃ q ∈ U, (Quotient.out q).down)
        (fun d ↦ (d.toGML : GML.{u_Φ, w, 0} Φ Λ.Op Λ.arity).eval Λ X)
        (Set.mem_iUnion₂.mpr ⟨q, hq, hc⟩)

@[simp]
theorem evalModelHom_apply (X : GeometricModel U_Top T Φ) (e : FinalFrame Φ Λ) :
    evalModelHom Φ Λ X e = evalModel Φ Λ X e := by
  rfl

theorem le_iff_forall_evalModel {a b : FinalFrame Φ Λ} :
    a ≤ b ↔ ∀ X : GeometricModel U_Top T Φ, evalModel Φ Λ X a ≤ evalModel Φ Λ X b := by
  exact Iff.rfl

theorem ext_iff {a b : FinalFrame Φ Λ} :
    a = b ↔ ∀ X : GeometricModel U_Top T Φ, evalModel Φ Λ X a = evalModel Φ Λ X b :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ le_antisymm
    ((le_iff_forall_evalModel Φ Λ).mpr fun X ↦ (h X).le)
    ((le_iff_forall_evalModel Φ Λ).mpr fun X ↦ (h X).ge)⟩

end FrameInstance

end FinalFrame

section QuotientAPI

variable {Φ : Type u_Φ} {C : Type u_C} [Category.{v_C} C] {U_Top : C ⥤ TopCat.{u_top}} {T : C ⥤ C}
  {Λ : GeometricModalSig.{u_top, u_C, v_C, w} U_Top T}

/-- Canonical quotient map `GML.{u_Φ, w, v} Φ Λ.Op Λ.arity → FinalFrame Φ Λ`. -/
noncomputable def toFinalFrame (hScott : Λ.IsScottCont)
    (φ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) : FinalFrame Φ Λ :=
  Quotient.mk (coherentSetoid Φ Λ) ⟨(exists_coherentSet_eval_eq Λ hScott φ).choose⟩

@[simp]
theorem evalModel_toFinalFrame (hScott : Λ.IsScottCont) (X : GeometricModel U_Top T Φ)
    (φ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    (toFinalFrame hScott φ).evalModel Φ Λ X = φ.eval Λ X :=
  ((exists_coherentSet_eval_eq Λ hScott φ).choose_spec X).symm

theorem toFinalFrame_le_iff (hScott : Λ.IsScottCont)
    (φ ψ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    toFinalFrame hScott φ ≤ toFinalFrame hScott ψ ↔ SemConseq Λ φ ψ := by
  rw [FinalFrame.le_iff_forall_evalModel]
  exact forall_congr' fun X ↦ by rw [evalModel_toFinalFrame, evalModel_toFinalFrame]

theorem toFinalFrame_eq_iff (hScott : Λ.IsScottCont)
    (φ ψ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    toFinalFrame hScott φ = toFinalFrame hScott ψ ↔ ModalFormulaEquiv Λ φ ψ :=
  (FinalFrame.ext_iff Φ Λ).trans (forall_congr' fun X ↦ by
    rw [evalModel_toFinalFrame, evalModel_toFinalFrame])

@[simp]
theorem toFinalFrame_top (hScott : Λ.IsScottCont) :
    toFinalFrame hScott (.top : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) = ⊤ :=
  (FinalFrame.ext_iff Φ Λ).mpr fun X ↦ by
    rw [evalModel_toFinalFrame, ← FinalFrame.evalModelHom_apply, map_top, GML.eval_top]

@[simp]
theorem toFinalFrame_bot (hScott : Λ.IsScottCont) :
    toFinalFrame hScott (GML.bot : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) = ⊥ :=
  (FinalFrame.ext_iff Φ Λ).mpr fun X ↦ by
    rw [evalModel_toFinalFrame, ← FinalFrame.evalModelHom_apply, map_bot, GML.eval_bot]

@[simp]
theorem toFinalFrame_and (hScott : Λ.IsScottCont)
    (φ ψ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    toFinalFrame hScott (.and φ ψ) = toFinalFrame hScott φ ⊓ toFinalFrame hScott ψ :=
  (FinalFrame.ext_iff Φ Λ).mpr fun X ↦ by
    rw [evalModel_toFinalFrame, ← FinalFrame.evalModelHom_apply, map_inf,
      FinalFrame.evalModelHom_apply, FinalFrame.evalModelHom_apply, evalModel_toFinalFrame,
      evalModel_toFinalFrame, GML.eval_and]

@[simp]
theorem toFinalFrame_sup (hScott : Λ.IsScottCont)
    (φ ψ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    toFinalFrame hScott (GML.sup φ ψ) = toFinalFrame hScott φ ⊔ toFinalFrame hScott ψ :=
  (FinalFrame.ext_iff Φ Λ).mpr fun X ↦ by
    rw [evalModel_toFinalFrame, ← FinalFrame.evalModelHom_apply, map_sup,
      FinalFrame.evalModelHom_apply, FinalFrame.evalModelHom_apply, evalModel_toFinalFrame,
      evalModel_toFinalFrame, GML.eval_sup]

@[simp]
theorem toFinalFrame_or (hScott : Λ.IsScottCont) {ι : Type v}
    (f : ι → GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    toFinalFrame hScott (.or f) = ⨆ i, toFinalFrame hScott (f i) :=
  (FinalFrame.ext_iff Φ Λ).mpr fun X ↦ by
    rw [evalModel_toFinalFrame, ← FinalFrame.evalModelHom_apply, map_iSup, GML.eval_or]
    exact iSup_congr fun i ↦ by rw [FinalFrame.evalModelHom_apply, evalModel_toFinalFrame]

/-- Canonical formula representative of an element `e : FinalFrame Φ Λ` in `GML.{u_Φ, w, 0}`. -/
noncomputable def FinalFrame.rep (e : FinalFrame Φ Λ) :
    GML.{u_Φ, w, max u_Φ w 0} Φ Λ.Op Λ.arity :=
  semGmlOfCoherentSet.{u_Φ, w, 0} (Quotient.out e).down

@[simp]
theorem toFinalFrame_rep (hScott : Λ.IsScottCont) (e : FinalFrame Φ Λ) :
    toFinalFrame hScott (FinalFrame.rep e) = e :=
  (FinalFrame.ext_iff Φ Λ).mpr fun X ↦ by
    rw [evalModel_toFinalFrame, FinalFrame.rep, eval_semGmlOfCoherentSet]
    exact congrArg (FinalFrame.evalModel Φ Λ X) (Quotient.out_eq e)

private lemma finalFrame_eq_biSup_toFinalFrame (hScott : Λ.IsScottCont)
    (S : ULift.{u_top} (Set (CoherentGML Φ Λ.Op Λ.arity))) :
    Quotient.mk (coherentSetoid Φ Λ) S =
      ⨆ c ∈ S.down, toFinalFrame hScott (c.toGML : GML.{u_Φ, w, 0} Φ Λ.Op Λ.arity) :=
  (FinalFrame.ext_iff Φ Λ).mpr fun X ↦ by
    rw [FinalFrame.evalModel_mk, ← FinalFrame.evalModelHom_apply, map_iSup]
    exact iSup_congr fun c ↦ by
      rw [map_iSup]
      exact iSup_congr fun _ ↦ by rw [FinalFrame.evalModelHom_apply, evalModel_toFinalFrame]

end QuotientAPI

end FinalFrameDef

/-! ### Theory maps into `Z := pt(E)` (`ch3-def-th-map`, `eqiii`) -/

section TheoryMap

variable (Φ : Type u_Φ) {C : Type u_C} [Category.{v_C} C] {U_Top : C ⥤ TopCat.{u_top}}
  {T : C ⥤ C} (Λ : GeometricModalSig.{u_top, u_C, v_C, w} U_Top T)

/-- The canonical state space `Z := pt(E)` of the final geometric `T`-model. -/
@[reducible, expose] noncomputable def finalSpace : TopCat.{max u_Φ w u_top} :=
  TopCat.of (Locale.PT (FinalFrame Φ Λ))

/-- The theory point `th_X(x) : pt(E)` sending `[φ] ↦ (X, x ⊩ φ)`. -/
noncomputable def thPoint (X : GeometricModel U_Top T Φ) (x : U_Top.obj X.coalg.V) :
    Locale.PT (FinalFrame Φ Λ) :=
  (Locale.localePointOfSpacePoint (U_Top.obj X.coalg.V) x).comp (FinalFrame.evalModelHom Φ Λ X)

theorem continuous_thPoint (X : GeometricModel U_Top T Φ) :
    Continuous (thPoint Φ Λ X) := by
  rw [continuous_def]
  intro U hU
  obtain ⟨e, rfl⟩ := (Locale.PT.isOpen_iff (FinalFrame Φ Λ) U).mp hU
  exact (FinalFrame.evalModelHom Φ Λ X e).isOpen

/-- Continuous theory map `th_X : U_Top(X) ⟶ finalSpace Φ Λ`. -/
noncomputable def thMap (X : GeometricModel U_Top T Φ) :
    C(U_Top.obj X.coalg.V, finalSpace Φ Λ) :=
  ⟨thPoint Φ Λ X, continuous_thPoint Φ Λ X⟩

@[simp]
theorem thMap_apply (X : GeometricModel U_Top T Φ) (x : U_Top.obj X.coalg.V) :
    (thMap Φ Λ X x : Locale.PT (FinalFrame Φ Λ)) = thPoint Φ Λ X x := by
  rfl

theorem thPoint_apply_toFinalFrame_iff (hScott : Λ.IsScottCont)
    (X : GeometricModel U_Top T Φ) (x : U_Top.obj X.coalg.V)
    (φ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    thPoint Φ Λ X x (toFinalFrame hScott φ) ↔ φ.models Λ X x := by
  change x ∈ (toFinalFrame hScott φ).evalModel Φ Λ X ↔ x ∈ φ.eval Λ X
  rw [evalModel_toFinalFrame]

/-- Equation `eqiii`: `th_X⁻¹(⟦φ⟧̃) = ⟦φ⟧^X`. -/
theorem preimage_spatialOpenHom_thMap (hScott : Λ.IsScottCont)
    (X : GeometricModel U_Top T Φ) (φ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    Opens.comap (thMap Φ Λ X)
      (Locale.spatialOpenHom (FinalFrame Φ Λ) (toFinalFrame hScott φ)) = φ.eval Λ X := by
  ext x
  exact thPoint_apply_toFinalFrame_iff Φ Λ hScott X x φ

end TheoryMap

/-! ### Core construction for `lem-delta-weldef`, `deltaHom`, `zeta`, and finality -/

section CoreConstruction

variable {Φ : Type u_Φ} {C : Type u_C} [Category.{v_C} C] {U_Top : C ⥤ TopCat.{u_top}}
  {T : C ⥤ C} {Λ : GeometricModalSig.{u_top, u_C, v_C, w} U_Top T}

private def homeoToCont {α : Type*} {β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) : C(α, β) :=
  ⟨e, e.continuous⟩

@[simp]
private lemma opens_comap_homeoToCont_refl {α : Type*} [TopologicalSpace α] (U : Opens α) :
    Opens.comap (homeoToCont (Homeomorph.refl α)) U = U := rfl

private lemma frameHom_map_iInf_of_finite {L M : Type*} [Order.Frame L] [Order.Frame M]
    (f : FrameHom L M) {ι : Type*} [Finite ι] (g : ι → L) :
    f (⨅ i, g i) = ⨅ i, f (g i) := by
  have := Fintype.ofFinite ι
  have h1 : (⨅ i, g i) = Finset.univ.inf g :=
    le_antisymm (Finset.le_inf fun i _ ↦ iInf_le g i)
      (le_iInf fun i ↦ Finset.inf_le (Finset.mem_univ i))
  have h2 : (⨅ i, f (g i)) = Finset.univ.inf (fun i ↦ f (g i)) :=
    le_antisymm (Finset.le_inf fun i _ ↦ iInf_le (fun j ↦ f (g j)) i)
      (le_iInf fun i ↦ Finset.inf_le (Finset.mem_univ i))
  rw [h1, h2]
  exact map_finset_inf f Finset.univ g

private lemma finset_inf_eq_iInf_subtype {L : Type*} [CompleteLattice L] {α : Type*}
    (F : Finset α) (g : α → L) : F.inf g = ⨅ p : F, g p.1 :=
  le_antisymm (le_iInf fun p ↦ Finset.inf_le p.2)
    (Finset.le_inf fun p hp ↦ iInf_le (fun q : F ↦ g q.1) ⟨p, hp⟩)

private noncomputable def openOfGenCore (Z_C : C) (eZ : U_Top.obj Z_C ≃ₜ Locale.PT (FinalFrame Φ Λ))
    (p : Σ op : Λ.Op, Fin (Λ.arity op) → FinalFrame Φ Λ) : Opens (U_Top.obj (T.obj Z_C)) :=
  (Λ.lifting p.1).app Z_C
    (fun r ↦ Opens.comap (homeoToCont eZ) (Locale.spatialOpenHom (FinalFrame Φ Λ) (p.2 r)))

private noncomputable def elemOfGenCore (hScott : Λ.IsScottCont)
    (p : Σ op : Λ.Op, Fin (Λ.arity op) → FinalFrame Φ Λ) : FinalFrame Φ Λ :=
  toFinalFrame hScott (.mod p.1 (fun r ↦ FinalFrame.rep (p.2 r)))

private lemma lem_delta_weldef_le_core (hff : U_Top.FullyFaithful)
    (Z_C : C) (eZ : U_Top.obj Z_C ≃ₜ Locale.PT (FinalFrame Φ Λ)) (hScott : Λ.IsScottCont)
    {I : Type v₁} {K : Type v₂} {J : I → Type v₃} [∀ i, Finite (J i)]
    {L : K → Type v₄} [∀ k, Finite (L k)]
    (opL : ∀ i, J i → Λ.Op) (eL : ∀ i (j : J i), Fin (Λ.arity (opL i j)) → FinalFrame Φ Λ)
    (opR : ∀ k, L k → Λ.Op) (eR : ∀ k (l : L k), Fin (Λ.arity (opR k l)) → FinalFrame Φ Λ)
    (hLe :
      (⨆ i : I, ⨅ j : J i, openOfGenCore Z_C eZ ⟨opL i j, eL i j⟩) ≤
      (⨆ k : K, ⨅ l : L k, openOfGenCore Z_C eZ ⟨opR k l, eR k l⟩)) :
    (⨆ i : I, ⨅ j : J i, elemOfGenCore hScott ⟨opL i j, eL i j⟩) ≤
    (⨆ k : K, ⨅ l : L k, elemOfGenCore hScott ⟨opR k l, eR k l⟩) := by
  rw [FinalFrame.le_iff_forall_evalModel]
  intro X
  change (FinalFrame.evalModelHom Φ Λ X) _ ≤ (FinalFrame.evalModelHom Φ Λ X) _
  let thTop : U_Top.obj X.coalg.V ⟶ U_Top.obj Z_C :=
    TopCat.ofHom ((homeoToCont eZ.symm).comp (thMap Φ Λ X))
  let thC : X.coalg.V ⟶ Z_C := hff.preimage thTop
  have heval_rep : ∀ (op : Λ.Op) (e : Fin (Λ.arity op) → FinalFrame Φ Λ),
      FinalFrame.evalModelHom Φ Λ X (elemOfGenCore hScott ⟨op, e⟩) =
        Opens.comap (U_Top.map X.coalg.str).hom
          (Opens.comap (U_Top.map (T.map thC)).hom (openOfGenCore Z_C eZ ⟨op, e⟩)) := by
    intro op e
    rw [FinalFrame.evalModelHom_apply, elemOfGenCore, evalModel_toFinalFrame, GML.eval_mod,
      openOfGenCore, ← (Λ.lifting op).naturality thC]
    congr 2; funext r; rw [Opens.comap_comap]; ext x
    have hpt : eZ ((U_Top.map thC) x) = thPoint Φ Λ X x := by
      change eZ ((U_Top.map (hff.preimage thTop)) x) = thPoint Φ Λ X x
      rw [hff.map_preimage]; exact eZ.apply_symm_apply (thPoint Φ Λ X x)
    change x ∈ (FinalFrame.rep (e r)).eval Λ X ↔ eZ ((U_Top.map thC) x) (e r)
    rw [hpt]
    have hmem := thPoint_apply_toFinalFrame_iff Φ Λ hScott X x (FinalFrame.rep (e r))
    rw [toFinalFrame_rep] at hmem
    exact hmem.symm
  rw [map_iSup (FinalFrame.evalModelHom Φ Λ X), map_iSup (FinalFrame.evalModelHom Φ Λ X)]
  simp only [frameHom_map_iInf_of_finite (FinalFrame.evalModelHom Φ Λ X), heval_rep]
  have hcomap_le := OrderHomClass.mono
    ((Opens.comap (U_Top.map X.coalg.str).hom).comp (Opens.comap (U_Top.map (T.map thC)).hom)) hLe
  simp only [FrameHom.comp_apply, map_iSup,
    frameHom_map_iInf_of_finite (Opens.comap (U_Top.map (T.map thC)).hom),
    frameHom_map_iInf_of_finite (Opens.comap (U_Top.map X.coalg.str).hom)] at hcomap_le
  exact hcomap_le

private lemma lift_eq_openOfGenCore (Z_C : C) (eZ : U_Top.obj Z_C ≃ₜ Locale.PT (FinalFrame Φ Λ))
    (op : Λ.Op) (a : Fin (Λ.arity op) → Opens (U_Top.obj Z_C)) :
    ∃ e : Fin (Λ.arity op) → FinalFrame Φ Λ,
      (Λ.lifting op).app Z_C a = openOfGenCore Z_C eZ ⟨op, e⟩ := by
  have hex : ∀ r : Fin (Λ.arity op), ∃ e : FinalFrame Φ Λ,
      Locale.spatialOpenHom (FinalFrame Φ Λ) e = Opens.comap (homeoToCont eZ.symm) (a r) :=
    fun r ↦ Locale.spatialOpenHom_surjective _
  choose e he using hex
  refine ⟨e, ?_⟩
  have ha : a = fun r ↦ Opens.comap (homeoToCont eZ)
      (Locale.spatialOpenHom (FinalFrame Φ Λ) (e r)) := by
    funext r; ext z
    simp [homeoToCont, he r]
  rw [ha]; rfl

private lemma exists_finset_openOfGenCore (Z_C : C)
    (eZ : U_Top.obj Z_C ≃ₜ Locale.PT (FinalFrame Φ Λ))
    (hChar : Λ.IsCharacteristic) (U : Opens (U_Top.obj (T.obj Z_C))) :
    ∀ x ∈ U, ∃ F : Finset (Σ op : Λ.Op, Fin (Λ.arity op) → FinalFrame Φ Λ),
      x ∈ F.inf (openOfGenCore Z_C eZ) ∧ F.inf (openOfGenCore Z_C eZ) ≤ U := by
  classical
  let S_sub : Set (Set (U_Top.obj (T.obj Z_C))) :=
    { s | ∃ (op : Λ.Op) (a : Fin (Λ.arity op) → Opens (U_Top.obj Z_C)),
      s = ((Λ.lifting op).app Z_C a : Set _) }
  let sU : Set (U_Top.obj (T.obj Z_C)) := U
  have hgen : TopologicalSpace.GenerateOpen S_sub sU := by
    have hU : IsOpen sU := U.isOpen
    rw [hChar Z_C] at hU
    exact hU
  have hind : ∀ s : Set (U_Top.obj (T.obj Z_C)), TopologicalSpace.GenerateOpen S_sub s →
      ∀ x ∈ s, ∃ F : Finset (Σ op : Λ.Op, Fin (Λ.arity op) → FinalFrame Φ Λ),
        x ∈ F.inf (openOfGenCore Z_C eZ) ∧
          ((F.inf (openOfGenCore Z_C eZ) : Opens (U_Top.obj (T.obj Z_C))) : Set _) ⊆ s := by
    intro s hs
    induction hs with
    | basic s hs =>
      obtain ⟨op, a, rfl⟩ := hs
      obtain ⟨e, ha⟩ := lift_eq_openOfGenCore Z_C eZ op a
      intro x hx; rw [ha] at hx ⊢
      exact ⟨{⟨op, e⟩}, by simpa using hx, by simp⟩
    | univ => intro x _; exact ⟨∅, by simp, Set.subset_univ _⟩
    | inter s₁ s₂ _ _ ih₁ ih₂ =>
      intro x ⟨hx₁, hx₂⟩
      obtain ⟨F₁, hF₁, hs₁⟩ := ih₁ x hx₁; obtain ⟨F₂, hF₂, hs₂⟩ := ih₂ x hx₂
      refine ⟨F₁ ∪ F₂, ?_, ?_⟩
      · rw [Finset.inf_union]; exact ⟨hF₁, hF₂⟩
      · rw [Finset.inf_union]
        exact Set.subset_inter (SetLike.coe_subset_coe.mpr inf_le_left |>.trans hs₁)
          (SetLike.coe_subset_coe.mpr inf_le_right |>.trans hs₂)
    | sUnion 𝒮 _ ih =>
      intro x ⟨s, hs𝒮, hxs⟩; obtain ⟨F, hFx, hFsub⟩ := ih s hs𝒮 x hxs
      exact ⟨F, hFx, hFsub.trans (Set.subset_sUnion_of_mem hs𝒮)⟩
  intro x hx; obtain ⟨F, hFx, hFsub⟩ := hind sU hgen x hx
  exact ⟨F, hFx, SetLike.coe_subset_coe.mp hFsub⟩

private lemma open_eq_iSup_openOfGenCore (Z_C : C)
    (eZ : U_Top.obj Z_C ≃ₜ Locale.PT (FinalFrame Φ Λ))
    (hChar : Λ.IsCharacteristic) (U : Opens (U_Top.obj (T.obj Z_C))) :
    U = ⨆ F : { F : Finset (Σ op : Λ.Op, Fin (Λ.arity op) → FinalFrame Φ Λ) //
        F.inf (openOfGenCore Z_C eZ) ≤ U }, F.1.inf (openOfGenCore Z_C eZ) := by
  refine le_antisymm (fun x hx ↦ ?_) (iSup_le fun F ↦ F.2)
  obtain ⟨F, hFx, hFU⟩ := exists_finset_openOfGenCore Z_C eZ hChar U x hx
  rw [Opens.mem_iSup]; exact ⟨⟨F, hFU⟩, hFx⟩

private noncomputable def deltaHomCore (hff : U_Top.FullyFaithful)
    (Z_C : C) (eZ : U_Top.obj Z_C ≃ₜ Locale.PT (FinalFrame Φ Λ))
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic) :
    FrameHom (Opens (U_Top.obj (T.obj Z_C))) (FinalFrame Φ Λ) where
  toFun U := ⨆ F : { F : Finset (Σ op : Λ.Op, Fin (Λ.arity op) → FinalFrame Φ Λ) //
      F.inf (openOfGenCore Z_C eZ) ≤ U }, F.1.inf (elemOfGenCore hScott)
  map_top' := top_unique <| le_trans (by simp) (le_iSup
    (fun F : { F : Finset _ // F.inf (openOfGenCore Z_C eZ) ≤ ⊤ } ↦
      F.1.inf (elemOfGenCore hScott)) ⟨∅, le_top⟩)
  map_inf' U V := by
    classical
    refine le_antisymm (le_inf
      (iSup_le fun F ↦ le_iSup (fun G : { G : Finset _ // G.inf (openOfGenCore Z_C eZ) ≤ U } ↦
        G.1.inf (elemOfGenCore hScott)) ⟨F.1, F.2.trans inf_le_left⟩)
      (iSup_le fun F ↦ le_iSup (fun G : { G : Finset _ // G.inf (openOfGenCore Z_C eZ) ≤ V } ↦
        G.1.inf (elemOfGenCore hScott)) ⟨F.1, F.2.trans inf_le_right⟩)) ?_
    rw [iSup_inf_eq]
    refine iSup_le fun F₁ ↦ ?_
    rw [inf_iSup_eq]
    refine iSup_le fun F₂ ↦ ?_
    have hinf : (F₁.1 ∪ F₂.1).inf (openOfGenCore Z_C eZ) ≤ U ⊓ V := by
      rw [Finset.inf_union]; exact inf_le_inf F₁.2 F₂.2
    have hle := le_iSup (fun G : { G : Finset _ // G.inf (openOfGenCore Z_C eZ) ≤ U ⊓ V } ↦
      G.1.inf (elemOfGenCore hScott)) ⟨F₁.1 ∪ F₂.1, hinf⟩
    simpa [Finset.inf_union] using hle
  map_sSup' 𝒮 := by
    have hmono : ∀ U V : Opens (U_Top.obj (T.obj Z_C)), U ≤ V →
        (⨆ F : { F : Finset _ // F.inf (openOfGenCore Z_C eZ) ≤ U },
          F.1.inf (elemOfGenCore hScott)) ≤
        (⨆ F : { F : Finset _ // F.inf (openOfGenCore Z_C eZ) ≤ V },
          F.1.inf (elemOfGenCore hScott)) := fun _ _ hUV ↦
      iSup_le fun F ↦ le_iSup (fun G : { G : Finset _ // G.inf (openOfGenCore Z_C eZ) ≤ _ } ↦
        G.1.inf (elemOfGenCore hScott)) ⟨F.1, F.2.trans hUV⟩
    refine le_antisymm (iSup_le fun F ↦ ?_)
      (sSup_le fun _ ⟨U, hU, hEq⟩ ↦ hEq ▸ hmono U (sSup 𝒮) (le_sSup hU))
    let Idx := { p : Σ U : 𝒮, Finset (Σ op : Λ.Op, Fin (Λ.arity op) → FinalFrame Φ Λ) //
      p.2.inf (openOfGenCore Z_C eZ) ≤ p.1.1 }
    have hopen : (⨆ _ : PUnit.{1}, ⨅ p : F.1, openOfGenCore Z_C eZ p.1) ≤
        ⨆ q : Idx, ⨅ p : q.1.2, openOfGenCore Z_C eZ p.1 := by
      refine iSup_le fun _ ↦ ?_
      rw [← finset_inf_eq_iInf_subtype]
      refine F.2.trans (sSup_le fun U hU ↦ ?_)
      rw [open_eq_iSup_openOfGenCore Z_C eZ hChar U]
      refine iSup_le fun G ↦ ?_
      simpa [← finset_inf_eq_iInf_subtype] using
        le_iSup (fun q : Idx ↦ ⨅ p : q.1.2, openOfGenCore Z_C eZ p.1) ⟨⟨⟨U, hU⟩, G.1⟩, G.2⟩
    have hwel := lem_delta_weldef_le_core hff Z_C eZ hScott
      (fun _ (p : F.1) ↦ p.1.1) (fun _ p ↦ p.1.2)
      (fun (q : Idx) (p : q.1.2) ↦ p.1.1) (fun _ p ↦ p.1.2) hopen
    rw [show F.1.inf (elemOfGenCore hScott) =
        ⨆ _ : PUnit.{1}, ⨅ p : F.1, elemOfGenCore hScott p.1 from
      (finset_inf_eq_iInf_subtype F.1 _).trans ciSup_const.symm]
    refine hwel.trans (iSup_le fun q ↦ ?_)
    have hq_eq : (⨅ p : q.1.2, elemOfGenCore hScott ⟨p.1.1, p.1.2⟩) =
        q.1.2.inf (elemOfGenCore hScott) :=
      (finset_inf_eq_iInf_subtype q.1.2 (elemOfGenCore hScott)).symm
    rw [hq_eq]
    exact (le_iSup (fun G : { G : Finset _ // G.inf (openOfGenCore Z_C eZ) ≤ q.1.1.1 } ↦
      G.1.inf (elemOfGenCore hScott)) ⟨q.1.2, q.2⟩).trans
      (le_sSup ⟨q.1.1.1, q.1.1.2, rfl⟩)

private lemma deltaHomCore_openOfGenCore (hff : U_Top.FullyFaithful)
    (Z_C : C) (eZ : U_Top.obj Z_C ≃ₜ Locale.PT (FinalFrame Φ Λ))
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    (p : Σ op : Λ.Op, Fin (Λ.arity op) → FinalFrame Φ Λ) :
    deltaHomCore hff Z_C eZ hScott hChar (openOfGenCore Z_C eZ p) =
      elemOfGenCore hScott p := by
  refine le_antisymm (iSup_le fun F ↦ ?_) ?_
  · have hopen : (⨆ _ : PUnit.{1}, ⨅ q : F.1, openOfGenCore Z_C eZ q.1) ≤
        ⨆ _ : PUnit.{1}, ⨅ q : ({p} : Finset _), openOfGenCore Z_C eZ q.1 :=
      iSup_le fun _ ↦ le_trans (by
        rw [← finset_inf_eq_iInf_subtype, ← finset_inf_eq_iInf_subtype, Finset.inf_singleton]
        exact F.2) (le_iSup _ PUnit.unit)
    have hwel := lem_delta_weldef_le_core hff Z_C eZ hScott
      (fun _ (q : F.1) ↦ q.1.1) (fun _ q ↦ q.1.2)
      (fun _ (q : ({p} : Finset _)) ↦ q.1.1) (fun _ q ↦ q.1.2) hopen
    have h1 : (⨆ _ : PUnit.{1}, ⨅ q : F.1, elemOfGenCore hScott q.1) =
        F.1.inf (elemOfGenCore hScott) := by
      rw [← finset_inf_eq_iInf_subtype]; exact ciSup_const
    have h2 : (⨆ _ : PUnit.{1}, ⨅ q : ({p} : Finset _), elemOfGenCore hScott q.1) =
        elemOfGenCore hScott p := by
      rw [← finset_inf_eq_iInf_subtype, Finset.inf_singleton]; exact ciSup_const
    rwa [h1, h2] at hwel
  · exact le_trans (by simp) (le_iSup (fun F : { F : Finset _ //
      F.inf (openOfGenCore Z_C eZ) ≤ openOfGenCore Z_C eZ p } ↦
      F.1.inf (elemOfGenCore hScott)) ⟨{p}, by simp⟩)

private lemma continuous_pt_comp {L M : Type*} [Order.Frame L] [Order.Frame M]
    (f : FrameHom L M) : Continuous (fun γ : Locale.PT M ↦ γ.comp f) :=
  continuous_def.mpr fun S hS ↦ by
    obtain ⟨u, rfl⟩ := (Locale.PT.isOpen_iff L S).mp hS
    exact ⟨f u, rfl⟩

private noncomputable def finalCoalgStrCore (hff : U_Top.FullyFaithful)
    (Z_C : C) (eZ : U_Top.obj Z_C ≃ₜ Locale.PT (FinalFrame Φ Λ))
    (hT0 : T0Space (U_Top.obj (T.obj Z_C))) (hQS : QuasiSober (U_Top.obj (T.obj Z_C)))
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic) : Z_C ⟶ T.obj Z_C :=
  hff.preimage (TopCat.ofHom
    ⟨fun z ↦ (Locale.homeomorphPTOpens (U_Top.obj (T.obj Z_C))).symm
        ((eZ z).comp (deltaHomCore hff Z_C eZ hScott hChar)),
      (Locale.homeomorphPTOpens (U_Top.obj (T.obj Z_C))).symm.continuous.comp
        ((continuous_pt_comp (deltaHomCore hff Z_C eZ hScott hChar)).comp eZ.continuous)⟩)

private lemma mem_lifting_finalCoalgStrCore_iff (hff : U_Top.FullyFaithful)
    (Z_C : C) (eZ : U_Top.obj Z_C ≃ₜ Locale.PT (FinalFrame Φ Λ))
    (hT0 : T0Space (U_Top.obj (T.obj Z_C))) (hQS : QuasiSober (U_Top.obj (T.obj Z_C)))
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    (γ : Locale.PT (FinalFrame Φ Λ)) (op : Λ.Op)
    (e : Fin (Λ.arity op) → FinalFrame Φ Λ) :
    U_Top.map (finalCoalgStrCore hff Z_C eZ hT0 hQS hScott hChar) (eZ.symm γ) ∈
        openOfGenCore Z_C eZ ⟨op, e⟩ ↔ γ (elemOfGenCore hScott ⟨op, e⟩) := by
  rw [finalCoalgStrCore, hff.map_preimage]
  change (Locale.homeomorphPTOpens (U_Top.obj (T.obj Z_C))).symm
      ((eZ (eZ.symm γ)).comp (deltaHomCore hff Z_C eZ hScott hChar)) ∈
        openOfGenCore Z_C eZ ⟨op, e⟩ ↔ _
  rw [eZ.apply_symm_apply, Locale.mem_open_homeomorphPTOpens_symm_iff, FrameHom.comp_apply,
    deltaHomCore_openOfGenCore]

private lemma elemOfGenCore_toFinalFrame (hScott : Λ.IsScottCont) (op : Λ.Op)
    (args : Fin (Λ.arity op) → GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    elemOfGenCore hScott ⟨op, fun r ↦ toFinalFrame hScott (args r)⟩ =
      toFinalFrame hScott (.mod op args) := by
  refine (FinalFrame.ext_iff Φ Λ).mpr fun X ↦ ?_
  dsimp only [elemOfGenCore]
  rw [evalModel_toFinalFrame, evalModel_toFinalFrame, GML.eval_mod, GML.eval_mod]
  congr 2; funext r
  rw [← evalModel_toFinalFrame hScott X (FinalFrame.rep (toFinalFrame hScott (args r))),
    toFinalFrame_rep, evalModel_toFinalFrame]

@[reducible] private noncomputable def finalModelCore (hff : U_Top.FullyFaithful)
    (Z_C : C) (eZ : U_Top.obj Z_C ≃ₜ Locale.PT (FinalFrame Φ Λ))
    (hT0 : T0Space (U_Top.obj (T.obj Z_C))) (hQS : QuasiSober (U_Top.obj (T.obj Z_C)))
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic) :
    GeometricModel U_Top T Φ where
  coalg := { V := Z_C, str := finalCoalgStrCore hff Z_C eZ hT0 hQS hScott hChar }
  val p := Opens.comap (homeoToCont eZ)
    (Locale.spatialOpenHom (FinalFrame Φ Λ) (toFinalFrame hScott (.var p : GML.{u_Φ, w, 0} _ _ _)))

private lemma finalModelCore_models_iff (hff : U_Top.FullyFaithful)
    (Z_C : C) (eZ : U_Top.obj Z_C ≃ₜ Locale.PT (FinalFrame Φ Λ))
    (hT0 : T0Space (U_Top.obj (T.obj Z_C))) (hQS : QuasiSober (U_Top.obj (T.obj Z_C)))
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    (γ : Locale.PT (FinalFrame Φ Λ)) (φ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    φ.models Λ (finalModelCore hff Z_C eZ hT0 hQS hScott hChar) (eZ.symm γ) ↔
      γ (toFinalFrame hScott φ) := by
  induction φ generalizing γ with
  | top => rw [GML.models_iff, GML.eval_top, toFinalFrame_top, map_top]; trivial
  | var p =>
    simp only [GML.models_iff, GML.eval_var, finalModelCore, Opens.mem_comap, homeoToCont,
      ContinuousMap.coe_mk, Locale.mem_spatialOpenHom_iff, eZ.apply_symm_apply]
    have hvar : (toFinalFrame hScott (.var p : GML.{u_Φ, w, 0} Φ Λ.Op Λ.arity)) =
        toFinalFrame hScott (.var p : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :=
      (FinalFrame.ext_iff Φ Λ).mpr fun X ↦ by simp
    rw [hvar]
  | and _ _ ih₁ ih₂ =>
    rw [GML.models_iff, GML.eval_and, Opens.mem_inf, toFinalFrame_and, map_inf]
    exact and_congr (ih₁ γ) (ih₂ γ)
  | or _ ih =>
    rw [GML.models_iff, GML.eval_or, Opens.mem_iSup, toFinalFrame_or, map_iSup, iSup_Prop_eq]
    exact exists_congr fun i ↦ ih i γ
  | mod op args ih =>
    have hargs : (fun r ↦ (args r).eval Λ (finalModelCore hff Z_C eZ hT0 hQS hScott hChar)) =
        fun r ↦ Opens.comap (homeoToCont eZ)
          (Locale.spatialOpenHom (FinalFrame Φ Λ) (toFinalFrame hScott (args r))) := by
      funext r; ext z
      have hz := ih r (eZ z)
      rw [eZ.symm_apply_apply] at hz
      exact hz
    rw [GML.models_iff, GML.eval_mod, Opens.mem_comap, hargs]
    change U_Top.map (finalCoalgStrCore hff Z_C eZ hT0 hQS hScott hChar) (eZ.symm γ) ∈
        openOfGenCore Z_C eZ ⟨op, fun r ↦ toFinalFrame hScott (args r)⟩ ↔
      γ (toFinalFrame hScott (.mod op args))
    rw [mem_lifting_finalCoalgStrCore_iff, elemOfGenCore_toFinalFrame]

private noncomputable def thHomCore (hff : U_Top.FullyFaithful)
    (Z_C : C) (eZ : U_Top.obj Z_C ≃ₜ Locale.PT (FinalFrame Φ Λ))
    (hT0 : T0Space (U_Top.obj (T.obj Z_C))) (hQS : QuasiSober (U_Top.obj (T.obj Z_C)))
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    (X : GeometricModel U_Top T Φ) :
    X ⟶ finalModelCore hff Z_C eZ hT0 hQS hScott hChar where
  toCoalgHom :=
    { f := hff.preimage (TopCat.ofHom ((homeoToCont eZ.symm).comp (thMap Φ Λ X)))
      h := hff.map_injective (by
        rw [Functor.map_comp, Functor.map_comp, hff.map_preimage]
        ext x
        apply (t0Space_iff_inseparable (U_Top.obj (T.obj Z_C))).mp hT0
        rw [inseparable_iff_forall_isOpen]
        let thTop : U_Top.obj X.coalg.V ⟶ U_Top.obj Z_C :=
          TopCat.ofHom ((homeoToCont eZ.symm).comp (thMap Φ Λ X))
        intro s hs
        rw [hChar Z_C] at hs
        induction hs with
        | basic s hs' =>
          obtain ⟨op, a, rfl⟩ := hs'
          obtain ⟨e, ha⟩ := lift_eq_openOfGenCore Z_C eZ op a
          rw [ha]
          have h_lhs : (U_Top.map (T.map (hff.preimage thTop))) (U_Top.map X.coalg.str x) ∈
                (openOfGenCore Z_C eZ ⟨op, e⟩ : Set _) ↔
              (thPoint Φ Λ X x) (elemOfGenCore hScott ⟨op, e⟩) := by
            change U_Top.map X.coalg.str x ∈
              Opens.comap (U_Top.map (T.map (hff.preimage thTop))).hom
                (openOfGenCore Z_C eZ ⟨op, e⟩) ↔ _
            rw [openOfGenCore, ← (Λ.lifting op).naturality (hff.preimage thTop)]
            have hpre : (fun r ↦ Opens.comap (U_Top.map (hff.preimage thTop)).hom
                (Opens.comap (homeoToCont eZ)
                  (Locale.spatialOpenHom (FinalFrame Φ Λ) (e r)))) =
                fun r ↦ (FinalFrame.rep (e r)).eval Λ X := by
              funext r; ext y
              rw [hff.map_preimage]
              change eZ (eZ.symm (thPoint Φ Λ X y)) (e r) ↔ y ∈ (FinalFrame.rep (e r)).eval Λ X
              rw [eZ.apply_symm_apply]
              have hmem := thPoint_apply_toFinalFrame_iff Φ Λ hScott X y (FinalFrame.rep (e r))
              rwa [toFinalFrame_rep] at hmem
            rw [hpre]
            exact (thPoint_apply_toFinalFrame_iff Φ Λ hScott X x
              (.mod op fun r ↦ FinalFrame.rep (e r))).symm
          exact h_lhs.trans (mem_lifting_finalCoalgStrCore_iff hff Z_C eZ hT0 hQS hScott hChar
            (thPoint Φ Λ X x) op e).symm
        | univ => simp
        | inter _ _ _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
        | sUnion _ _ ih => exact exists_congr fun t ↦ and_congr_right fun ht ↦ ih t ht) }
  val_eq p := by
    rw [hff.map_preimage]; ext x
    change eZ (eZ.symm (thPoint Φ Λ X x))
        (toFinalFrame hScott (.var p : GML.{u_Φ, w, 0} _ _ _)) ↔ x ∈ X.val p
    rw [eZ.apply_symm_apply, thPoint_apply_toFinalFrame_iff]; rfl

private lemma hom_finalModelCore_eq_thHomCore (hff : U_Top.FullyFaithful)
    (Z_C : C) (eZ : U_Top.obj Z_C ≃ₜ Locale.PT (FinalFrame Φ Λ))
    (hT0 : T0Space (U_Top.obj (T.obj Z_C))) (hQS : QuasiSober (U_Top.obj (T.obj Z_C)))
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    (X : GeometricModel U_Top T Φ)
    (f : X ⟶ finalModelCore hff Z_C eZ hT0 hQS hScott hChar) :
    f = thHomCore hff Z_C eZ hT0 hQS hScott hChar X := by
  apply GeometricModel.Hom.ext; apply Endofunctor.Coalgebra.ext; apply hff.map_injective
  rw [thHomCore, hff.map_preimage]
  apply TopCat.hom_ext; ext x
  apply eZ.injective
  apply FrameHom.ext; intro u
  have h1 : eZ (U_Top.map f.toCoalgHom.f x) u ↔
      (FinalFrame.rep u).models Λ (finalModelCore hff Z_C eZ hT0 hQS hScott hChar)
        (eZ.symm (eZ (U_Top.map f.toCoalgHom.f x))) :=
    ((finalModelCore_models_iff hff Z_C eZ hT0 hQS hScott hChar
      (eZ (U_Top.map f.toCoalgHom.f x)) (FinalFrame.rep u)).trans
      (by rw [toFinalFrame_rep])).symm
  rw [eZ.symm_apply_apply, ← GeometricModel.Hom.models_iff f (FinalFrame.rep u) x] at h1
  have h2 : eZ (TopCat.ofHom ((homeoToCont eZ.symm).comp (thMap Φ Λ X)) x) u ↔
      (FinalFrame.rep u).models Λ X x := by
    change eZ (eZ.symm (thPoint Φ Λ X x)) u ↔ _
    rw [eZ.apply_symm_apply]
    have hmem := thPoint_apply_toFinalFrame_iff Φ Λ hScott X x (FinalFrame.rep u)
    rwa [toFinalFrame_rep] at hmem
  exact propext (h1.trans h2.symm)

private lemma modalEquiv_iff_behavEquiv_core (hff : U_Top.FullyFaithful)
    (Z_C : C) (eZ : U_Top.obj Z_C ≃ₜ Locale.PT (FinalFrame Φ Λ))
    (hT0 : T0Space (U_Top.obj (T.obj Z_C))) (hQS : QuasiSober (U_Top.obj (T.obj Z_C)))
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    {X₁ X₂ : GeometricModel U_Top T Φ}
    (x₁ : U_Top.obj X₁.coalg.V) (x₂ : U_Top.obj X₂.coalg.V) :
    ModalEquiv.{u_top, u_C, v_C, u_Φ, w, v} Λ x₁ x₂ ↔ BehavEquiv x₁ x₂ := by
  refine ⟨fun hmod ↦ ?_, fun hbeh ↦ hbeh.modalEquiv Λ⟩
  refine ⟨finalModelCore hff Z_C eZ hT0 hQS hScott hChar,
    thHomCore hff Z_C eZ hT0 hQS hScott hChar X₁,
    thHomCore hff Z_C eZ hT0 hQS hScott hChar X₂, ?_⟩
  rw [thHomCore, thHomCore, hff.map_preimage, hff.map_preimage]
  apply eZ.injective
  change eZ (eZ.symm (thPoint Φ Λ X₁ x₁)) = eZ (eZ.symm (thPoint Φ Λ X₂ x₂))
  rw [eZ.apply_symm_apply, eZ.apply_symm_apply]
  apply FrameHom.ext; intro u
  induction u using Quotient.ind with
  | _ S =>
    rw [finalFrame_eq_biSup_toFinalFrame hScott S]
    simp only [map_iSup, iSup_Prop_eq]
    refine propext (exists_congr fun c ↦ exists_congr fun _ ↦ ?_)
    rw [thPoint_apply_toFinalFrame_iff, thPoint_apply_toFinalFrame_iff]
    simp only [GML.models_iff]
    rw [CoherentGML.eval_toGML_eq.{u_Φ, w, u_top, u_C, v_C, 0, v} Λ X₁ c,
      CoherentGML.eval_toGML_eq.{u_Φ, w, u_top, u_C, v_C, 0, v} Λ X₂ c]
    exact hmod (c.toGML : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity)

end CoreConstruction

/-! ### Final `T`-model in `TopCat` (`lem-delta-weldef`, `prop-Z-exists`, `thm-final-modT`) -/

section TopCatFinalModel

variable (Φ : Type u_Φ) {T : TopCat.{max u_Φ w u} ⥤ TopCat.{max u_Φ w u}}
  (Λ : GeometricModalSig.{max u_Φ w u, max u_Φ w u + 1, max u_Φ w u, w} (𝟭 TopCat.{max u_Φ w u}) T)

/-- Lemma `lem-delta-weldef` (inequality form): containment between joins of finite meets of
lifted spatial opens in `T Z` yields the corresponding inequality in `FinalFrame Φ Λ`. -/
theorem lem_delta_weldef_le (hScott : Λ.IsScottCont)
    {I : Type v₁} {K : Type v₂} {J : I → Type v₃} [∀ i, Finite (J i)]
    {L : K → Type v₄} [∀ k, Finite (L k)]
    (opL : ∀ i, J i → Λ.Op)
    (argsL : ∀ i (j : J i), Fin (Λ.arity (opL i j)) → GML.{u_Φ, w, v} Φ Λ.Op Λ.arity)
    (opR : ∀ k, L k → Λ.Op)
    (argsR : ∀ k (l : L k), Fin (Λ.arity (opR k l)) → GML.{u_Φ, w, v} Φ Λ.Op Λ.arity)
    (hLe :
      (⨆ i : I, ⨅ j : J i, (Λ.lifting (opL i j)).app (finalSpace Φ Λ)
        (fun r ↦ Locale.spatialOpenHom (FinalFrame Φ Λ) (toFinalFrame hScott (argsL i j r)))) ≤
      (⨆ k : K, ⨅ l : L k, (Λ.lifting (opR k l)).app (finalSpace Φ Λ)
        (fun r ↦ Locale.spatialOpenHom (FinalFrame Φ Λ) (toFinalFrame hScott (argsR k l r))))) :
    (⨆ i : I, ⨅ j : J i, toFinalFrame hScott (.mod (opL i j) (argsL i j))) ≤
      (⨆ k : K, ⨅ l : L k, toFinalFrame hScott (.mod (opR k l) (argsR k l))) := by
  have h := lem_delta_weldef_le_core (Functor.FullyFaithful.id _) (finalSpace Φ Λ)
    (Homeomorph.refl _) hScott opL (fun i j r ↦ toFinalFrame hScott (argsL i j r))
    opR (fun k l r ↦ toFinalFrame hScott (argsR k l r))
    (by simpa [openOfGenCore, opens_comap_homeoToCont_refl] using hLe)
  simpa only [elemOfGenCore_toFinalFrame] using h

/-- Lemma `lem-delta-weldef`: equality of unions of finite intersections of subbasis elements in
`T Z` implies semantic equivalence of the corresponding modal formulas in `FinalFrame Φ Λ`. -/
theorem lem_delta_weldef (hScott : Λ.IsScottCont)
    {I : Type v₁} {K : Type v₂} {J : I → Type v₃} [∀ i, Finite (J i)]
    {L : K → Type v₄} [∀ k, Finite (L k)]
    (opL : ∀ i, J i → Λ.Op)
    (argsL : ∀ i (j : J i), Fin (Λ.arity (opL i j)) → GML.{u_Φ, w, v} Φ Λ.Op Λ.arity)
    (opR : ∀ k, L k → Λ.Op)
    (argsR : ∀ k (l : L k), Fin (Λ.arity (opR k l)) → GML.{u_Φ, w, v} Φ Λ.Op Λ.arity)
    (hEq :
      (⨆ i : I, ⨅ j : J i, (Λ.lifting (opL i j)).app (finalSpace Φ Λ)
        (fun r ↦ Locale.spatialOpenHom (FinalFrame Φ Λ) (toFinalFrame hScott (argsL i j r)))) =
      (⨆ k : K, ⨅ l : L k, (Λ.lifting (opR k l)).app (finalSpace Φ Λ)
        (fun r ↦ Locale.spatialOpenHom (FinalFrame Φ Λ) (toFinalFrame hScott (argsR k l r))))) :
    (⨆ i : I, ⨅ j : J i, toFinalFrame hScott (.mod (opL i j) (argsL i j))) =
      (⨆ k : K, ⨅ l : L k, toFinalFrame hScott (.mod (opR k l) (argsR k l))) :=
  le_antisymm
    (lem_delta_weldef_le.{u_Φ, w, u} Φ Λ hScott opL argsL opR argsR hEq.le)
    (lem_delta_weldef_le.{u_Φ, w, u} Φ Λ hScott opR argsR opL argsL hEq.ge)

/-- Canonical frame homomorphism `δ : Opens (T Z) → E` extending
`λ_Z(ẽ_1, ..., ẽ_n) ↦ [♡^λ(rep e_1, ..., rep e_n)]`. -/
noncomputable def deltaHom (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic) :
    FrameHom (Opens (T.obj (finalSpace Φ Λ))) (FinalFrame Φ Λ) :=
  deltaHomCore (Functor.FullyFaithful.id _) (finalSpace Φ Λ) (Homeomorph.refl _) hScott hChar

theorem deltaHom_lifting_spatialOpenHom (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    (op : Λ.Op) (e : Fin (Λ.arity op) → FinalFrame Φ Λ) :
    deltaHom.{u_Φ, w, u} Φ Λ hScott hChar
        ((Λ.lifting op).app (finalSpace Φ Λ)
          (fun r ↦ Locale.spatialOpenHom (FinalFrame Φ Λ) (e r))) =
      toFinalFrame hScott (.mod op (fun r ↦ FinalFrame.rep (e r))) := by
  have h := deltaHomCore_openOfGenCore (Functor.FullyFaithful.id _) (finalSpace Φ Λ)
    (Homeomorph.refl _) hScott hChar ⟨op, e⟩
  simpa [deltaHom, openOfGenCore, opens_comap_homeoToCont_refl, elemOfGenCore] using h

theorem deltaHom_lifting_spatialOpenHom_toFinalFrame (hScott : Λ.IsScottCont)
    (hChar : Λ.IsCharacteristic) (op : Λ.Op)
    (args : Fin (Λ.arity op) → GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    deltaHom.{u_Φ, w, u} Φ Λ hScott hChar
        ((Λ.lifting op).app (finalSpace Φ Λ)
          (fun r ↦ Locale.spatialOpenHom (FinalFrame Φ Λ) (toFinalFrame hScott (args r)))) =
      toFinalFrame hScott (.mod op args) := by
  have h := deltaHomCore_openOfGenCore (Functor.FullyFaithful.id _) (finalSpace Φ Λ)
    (Homeomorph.refl _) hScott hChar ⟨op, fun r ↦ toFinalFrame hScott (args r)⟩
  rw [← elemOfGenCore_toFinalFrame hScott op args]
  simpa [deltaHom, openOfGenCore, opens_comap_homeoToCont_refl, elemOfGenCore] using h

/-- Coalgebra structure map `ζ : Z ⟶ T Z` induced by `k_{T Z}⁻¹ ∘ pt(δ)`. -/
noncomputable def finalCoalgStr (hSob : PreservesSobriety T)
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic) :
    finalSpace Φ Λ ⟶ T.obj (finalSpace Φ Λ) :=
  let hsobZ := hSob (finalSpace Φ Λ) inferInstance inferInstance
  finalCoalgStrCore (Functor.FullyFaithful.id _) (finalSpace Φ Λ) (Homeomorph.refl _)
    hsobZ.1 hsobZ.2 hScott hChar

theorem mem_lifting_finalCoalgStr_iff (hSob : PreservesSobriety T)
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    (γ : Locale.PT (FinalFrame Φ Λ)) (op : Λ.Op)
    (args : Fin (Λ.arity op) → GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    (finalCoalgStr.{u_Φ, w, u} Φ Λ hSob hScott hChar) γ ∈
        (Λ.lifting op).app (finalSpace Φ Λ)
          (fun r ↦ Locale.spatialOpenHom (FinalFrame Φ Λ) (toFinalFrame hScott (args r))) ↔
      γ (toFinalFrame hScott (.mod op args)) := by
  let hsobZ := hSob (finalSpace Φ Λ) inferInstance inferInstance
  have h := mem_lifting_finalCoalgStrCore_iff (Functor.FullyFaithful.id _) (finalSpace Φ Λ)
    (Homeomorph.refl _) hsobZ.1 hsobZ.2 hScott hChar γ op (fun r ↦ toFinalFrame hScott (args r))
  simpa [finalCoalgStr, openOfGenCore, opens_comap_homeoToCont_refl,
    elemOfGenCore_toFinalFrame] using h

/-- The canonical final geometric `T`-model `𝔓 = (Z, ζ, V_Z)`. -/
@[expose] noncomputable def finalModel (hSob : PreservesSobriety T)
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic) :
    GeometricModel (𝟭 TopCat.{max u_Φ w u}) T Φ where
  coalg := { V := finalSpace Φ Λ, str := finalCoalgStr.{u_Φ, w, u} Φ Λ hSob hScott hChar }
  val p := Locale.spatialOpenHom (FinalFrame Φ Λ)
    (toFinalFrame hScott (.var p : GML.{u_Φ, w, 0} Φ Λ.Op Λ.arity))

@[simp]
theorem finalModel_val (hSob : PreservesSobriety T)
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic) (p : Φ) :
    (finalModel.{u_Φ, w, u} Φ Λ hSob hScott hChar).val p =
      Locale.spatialOpenHom (FinalFrame Φ Λ)
        (toFinalFrame hScott (.var p : GML.{u_Φ, w, 0} Φ Λ.Op Λ.arity)) := rfl

/-- Truth lemma for `finalModel`: `𝔓, γ ⊩ φ` iff `γ([φ])`. -/
@[simp]
theorem finalModel_models_iff (hSob : PreservesSobriety T)
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    (γ : Locale.PT (FinalFrame Φ Λ)) (φ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    φ.models Λ (finalModel.{u_Φ, w, u} Φ Λ hSob hScott hChar) γ ↔
      γ (toFinalFrame hScott φ) := by
  let hsobZ := hSob (finalSpace Φ Λ) inferInstance inferInstance
  change φ.models Λ (finalModelCore (Functor.FullyFaithful.id _) (finalSpace Φ Λ)
      (Homeomorph.refl _) hsobZ.1 hsobZ.2 hScott hChar) ((Homeomorph.refl _).symm γ) ↔
    γ (toFinalFrame hScott φ)
  exact finalModelCore_models_iff (Functor.FullyFaithful.id _) (finalSpace Φ Λ)
    (Homeomorph.refl _) hsobZ.1 hsobZ.2 hScott hChar γ φ

/-- Proposition `prop-Z-exists`: the theory map `th_X : X ⟶ finalModel` is a geometric
`T`-model morphism for every geometric `T`-model `X`. -/
noncomputable def thHom (hSob : PreservesSobriety T)
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    (X : GeometricModel (𝟭 TopCat.{max u_Φ w u}) T Φ) :
    X ⟶ finalModel.{u_Φ, w, u} Φ Λ hSob hScott hChar where
  toCoalgHom :=
    { f := TopCat.ofHom (thMap Φ Λ X)
      h := by
        let hsobZ := hSob (finalSpace Φ Λ) inferInstance inferInstance
        exact (thHomCore (Functor.FullyFaithful.id _) (finalSpace Φ Λ) (Homeomorph.refl _)
          hsobZ.1 hsobZ.2 hScott hChar X).toCoalgHom.h }
  val_eq p :=
    preimage_spatialOpenHom_thMap Φ Λ hScott X (.var p : GML.{u_Φ, w, 0} Φ Λ.Op Λ.arity)

@[simp]
theorem thHom_toCoalgHom_f (hSob : PreservesSobriety T)
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    (X : GeometricModel (𝟭 TopCat.{max u_Φ w u}) T Φ) :
    (thHom.{u_Φ, w, u} Φ Λ hSob hScott hChar X).toCoalgHom.f = TopCat.ofHom (thMap Φ Λ X) := by
  rfl

/-- Every morphism `f : X ⟶ finalModel` coincides with `thHom X`. -/
theorem hom_finalModel_eq_thHom (hSob : PreservesSobriety T)
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    {X : GeometricModel (𝟭 TopCat.{max u_Φ w u}) T Φ}
    (f : X ⟶ finalModel.{u_Φ, w, u} Φ Λ hSob hScott hChar) :
    f = thHom.{u_Φ, w, u} Φ Λ hSob hScott hChar X := by
  let hsobZ := hSob (finalSpace Φ Λ) inferInstance inferInstance
  have h := hom_finalModelCore_eq_thHomCore (Functor.FullyFaithful.id _) (finalSpace Φ Λ)
    (Homeomorph.refl _) hsobZ.1 hsobZ.2 hScott hChar X f
  apply GeometricModel.Hom.ext
  exact congrArg GeometricModel.Hom.toCoalgHom h

/-- Theorem `thm-final-modT`: `finalModel` is a terminal object in `GeometricModel (𝟭 TopCat) T Φ`.
-/
noncomputable def finalModel_isTerminal (hSob : PreservesSobriety T)
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic) :
    Limits.IsTerminal (finalModel.{u_Φ, w, u} Φ Λ hSob hScott hChar) :=
  Limits.IsTerminal.ofUniqueHom
    (thHom.{u_Φ, w, u} Φ Λ hSob hScott hChar)
    (fun _ f ↦ hom_finalModel_eq_thHom.{u_Φ, w, u} Φ Λ hSob hScott hChar f)

/-- Theorem `thm-me-be`: modal equivalence and behavioral equivalence coincide in
`GeometricModel (𝟭 TopCat) T Φ`. -/
theorem modalEquiv_iff_behavEquiv (hSob : PreservesSobriety T)
    (hScott : Λ.IsScottCont) (hChar : Λ.IsCharacteristic)
    {X₁ X₂ : GeometricModel (𝟭 TopCat.{max u_Φ w u}) T Φ}
    (x₁ : X₁.coalg.V) (x₂ : X₂.coalg.V) :
    ModalEquiv.{max u_Φ w u, max u_Φ w u + 1, max u_Φ w u, u_Φ, w, v} Λ x₁ x₂ ↔
      BehavEquiv (U_Top := 𝟭 TopCat.{max u_Φ w u}) x₁ x₂ :=
  let hsobZ := hSob (finalSpace Φ Λ) inferInstance inferInstance
  modalEquiv_iff_behavEquiv_core (Functor.FullyFaithful.id _) (finalSpace Φ Λ)
    (Homeomorph.refl _) hsobZ.1 hsobZ.2 hScott hChar x₁ x₂

end TopCatFinalModel

/-! ### Final `T`-model on `Locale.SobCat` (`rem-top-sob`) -/

section SobCatFinalModel

variable (Φ : Type u_Φ) {T_sob : SobCat.{max u_Φ w u} ⥤ SobCat.{max u_Φ w u}}
  (Λ_sob : GeometricModalSig.{max u_Φ w u, max u_Φ w u + 1, max u_Φ w u, w} SobProp.ι T_sob)

/-- The canonical sober state space `Z_sob := ⟨pt(E), ...⟩` in `Locale.SobCat`. -/
@[reducible, expose] noncomputable def finalSpaceSob : SobCat.{max u_Φ w u} :=
  ⟨finalSpace Φ Λ_sob, inferInstance, inferInstance⟩

/-- Frame homomorphism `δ : Opens (SobProp.ι (T_sob Z_sob)) → E` on `Locale.SobCat`. -/
noncomputable def deltaHomSob (hScott : Λ_sob.IsScottCont) (hChar : Λ_sob.IsCharacteristic) :
    FrameHom (Opens (SobProp.ι.obj (T_sob.obj (finalSpaceSob.{u_Φ, w, u} Φ Λ_sob))))
      (FinalFrame Φ Λ_sob) :=
  deltaHomCore SobProp.fullyFaithfulι (finalSpaceSob.{u_Φ, w, u} Φ Λ_sob)
    (Homeomorph.refl _) hScott hChar

/-- Coalgebra structure map `ζ : Z_sob ⟶ T_sob Z_sob` in `Locale.SobCat`. -/
noncomputable def finalCoalgStrSob (hScott : Λ_sob.IsScottCont) (hChar : Λ_sob.IsCharacteristic) :
    finalSpaceSob.{u_Φ, w, u} Φ Λ_sob ⟶ T_sob.obj (finalSpaceSob.{u_Φ, w, u} Φ Λ_sob) :=
  let hprop := (T_sob.obj (finalSpaceSob.{u_Φ, w, u} Φ Λ_sob)).property
  finalCoalgStrCore SobProp.fullyFaithfulι (finalSpaceSob.{u_Φ, w, u} Φ Λ_sob)
    (Homeomorph.refl _) hprop.1 hprop.2 hScott hChar

/-- Final geometric `T_sob`-model in `GeometricModel SobProp.ι T_sob Φ` (`rem-top-sob`). -/
@[expose] noncomputable def finalModelSob (hScott : Λ_sob.IsScottCont)
    (hChar : Λ_sob.IsCharacteristic) : GeometricModel SobProp.ι T_sob Φ where
  coalg := { V := finalSpaceSob.{u_Φ, w, u} Φ Λ_sob,
             str := finalCoalgStrSob.{u_Φ, w, u} Φ Λ_sob hScott hChar }
  val p := Locale.spatialOpenHom (FinalFrame Φ Λ_sob)
    (toFinalFrame hScott (.var p : GML.{u_Φ, w, 0} Φ Λ_sob.Op Λ_sob.arity))

/-- Truth lemma for `finalModelSob`: `𝔓_sob, γ ⊩ φ` iff `γ([φ])`. -/
@[simp]
theorem finalModelSob_models_iff (hScott : Λ_sob.IsScottCont) (hChar : Λ_sob.IsCharacteristic)
    (γ : Locale.PT (FinalFrame Φ Λ_sob))
    (φ : GML.{u_Φ, w, v} Φ Λ_sob.Op Λ_sob.arity) :
    φ.models Λ_sob (finalModelSob.{u_Φ, w, u} Φ Λ_sob hScott hChar) γ ↔
      γ (toFinalFrame hScott φ) := by
  let hprop : T0Space (SobProp.ι.obj (T_sob.obj (finalSpaceSob.{u_Φ, w, u} Φ Λ_sob))) ∧
      QuasiSober (SobProp.ι.obj (T_sob.obj (finalSpaceSob.{u_Φ, w, u} Φ Λ_sob))) :=
    (T_sob.obj (finalSpaceSob.{u_Φ, w, u} Φ Λ_sob)).property
  change φ.models Λ_sob (finalModelCore SobProp.fullyFaithfulι
      (finalSpaceSob.{u_Φ, w, u} Φ Λ_sob) (Homeomorph.refl _) hprop.1 hprop.2 hScott hChar)
      ((Homeomorph.refl _).symm γ) ↔ γ (toFinalFrame hScott φ)
  exact finalModelCore_models_iff SobProp.fullyFaithfulι (finalSpaceSob.{u_Φ, w, u} Φ Λ_sob)
    (Homeomorph.refl _) hprop.1 hprop.2 hScott hChar γ φ

/-- Unique geometric model morphism `th_X : X ⟶ finalModelSob` in
`GeometricModel SobProp.ι T_sob Φ`. -/
noncomputable def thHomSob (hScott : Λ_sob.IsScottCont) (hChar : Λ_sob.IsCharacteristic)
    (X : GeometricModel SobProp.ι T_sob Φ) :
    X ⟶ finalModelSob.{u_Φ, w, u} Φ Λ_sob hScott hChar :=
  let hprop := (T_sob.obj (finalSpaceSob.{u_Φ, w, u} Φ Λ_sob)).property
  thHomCore SobProp.fullyFaithfulι (finalSpaceSob.{u_Φ, w, u} Φ Λ_sob)
    (Homeomorph.refl _) hprop.1 hprop.2 hScott hChar X

/-- Theorem `thm-final-modT` on `Locale.SobCat` (`rem-top-sob`): `finalModelSob` is terminal in
`GeometricModel SobProp.ι T_sob Φ`. -/
noncomputable def finalModelSob_isTerminal (hScott : Λ_sob.IsScottCont)
    (hChar : Λ_sob.IsCharacteristic) :
    Limits.IsTerminal (finalModelSob.{u_Φ, w, u} Φ Λ_sob hScott hChar) :=
  let hprop := (T_sob.obj (finalSpaceSob.{u_Φ, w, u} Φ Λ_sob)).property
  Limits.IsTerminal.ofUniqueHom
    (thHomSob.{u_Φ, w, u} Φ Λ_sob hScott hChar)
    (fun _ f ↦ hom_finalModelCore_eq_thHomCore SobProp.fullyFaithfulι
      (finalSpaceSob.{u_Φ, w, u} Φ Λ_sob) (Homeomorph.refl _) hprop.1 hprop.2 hScott hChar _ f)

/-- Theorem `thm-me-be` on `Locale.SobCat` (`rem-top-sob`): modal equivalence and behavioral
equivalence coincide for endofunctors on `Locale.SobCat`. -/
theorem modalEquiv_iff_behavEquiv_sob (hScott : Λ_sob.IsScottCont) (hChar : Λ_sob.IsCharacteristic)
    {X₁ X₂ : GeometricModel SobProp.ι T_sob Φ}
    (x₁ : SobProp.ι.obj X₁.coalg.V) (x₂ : SobProp.ι.obj X₂.coalg.V) :
    ModalEquiv.{max u_Φ w u, max u_Φ w u + 1, max u_Φ w u, u_Φ, w, v} Λ_sob x₁ x₂ ↔
      BehavEquiv x₁ x₂ :=
  let hprop := (T_sob.obj (finalSpaceSob.{u_Φ, w, u} Φ Λ_sob)).property
  modalEquiv_iff_behavEquiv_core SobProp.fullyFaithfulι (finalSpaceSob.{u_Φ, w, u} Φ Λ_sob)
    (Homeomorph.refl _) hprop.1 hprop.2 hScott hChar x₁ x₂

end SobCatFinalModel

@[reducible] private def idSig {C : Type u_C} [Category.{v_C} C] (U_Top : C ⥤ TopCat.{u_top}) :
    GeometricModalSig.{u_top, u_C, v_C, 0} U_Top (𝟭 C) :=
  ⟨Unit, fun _ ↦ 1, fun _ ↦ ⟨fun _ a ↦ a 0, fun _ _ ↦ rfl⟩⟩

private lemma idSig_isScottCont {C : Type u_C} [Category.{v_C} C] (U_Top : C ⥤ TopCat.{u_top}) :
    (idSig U_Top).IsScottCont := fun _ i _ a A _ _ ↦ by
  rcases Fin.eq_zero i with rfl
  change Function.update a 0 (sSup A) 0 = ⨆ b ∈ A, Function.update a 0 b 0
  simp only [Function.update_self]; exact sSup_eq_iSup

private lemma idSig_isCharacteristic {C : Type u_C} [Category.{v_C} C]
    (U_Top : C ⥤ TopCat.{u_top}) : (idSig U_Top).IsCharacteristic := fun _ ↦
  TopologicalSpace.ext_iff.mpr fun s ↦
    ⟨fun hs ↦ TopologicalSpace.isOpen_generateFrom_of_mem ⟨(), fun _ ↦ ⟨s, hs⟩, rfl⟩, fun hs ↦ by
      induction hs with
      | basic _ h => rcases h with ⟨⟨⟩, a, rfl⟩; exact (a 0).isOpen
      | univ => exact isOpen_univ
      | inter _ _ _ _ h₁ h₂ => exact h₁.inter h₂
      | sUnion _ _ ih => exact isOpen_sUnion ih⟩

private lemma idSig_thPoint_ne {C : Type u_C} [Category.{v_C} C] (U_Top : C ⥤ TopCat.{u_top})
    (M : GeometricModel U_Top (𝟭 C) Unit) (x y : U_Top.obj M.coalg.V)
    (hx : x ∈ M.val ()) (hy : y ∉ M.val ()) :
    thPoint Unit (idSig U_Top) M x ≠ thPoint Unit (idSig U_Top) M y := fun heq ↦ by
  have h := congrFun (congrArg DFunLike.coe heq)
    (toFinalFrame (idSig_isScottCont U_Top) (.var () : GML.{0, 0, 0} _ _ _))
  rw [thPoint_apply_toFinalFrame_iff, thPoint_apply_toFinalFrame_iff] at h; exact hy (h.mp hx)

/-- Non-vacuity witness for `finalModel`, `modalEquiv_iff_behavEquiv`, and `finalModelSob` on
`𝟭 TopCat` and `𝟭 SobCat`. -/
theorem finalModel_nonvac :
    (∃ (Λ : GeometricModalSig.{0, 1, 0, 0} (𝟭 TopCat.{0}) (𝟭 TopCat.{0}))
       (hSob : PreservesSobriety (𝟭 TopCat.{0})) (hSc : Λ.IsScottCont) (hCh : Λ.IsCharacteristic),
      Nontrivial (finalModel.{0, 0, 0} Unit Λ hSob hSc hCh).coalg.V ∧
      ∃ (M₁ M₂ : GeometricModel (𝟭 TopCat.{0}) (𝟭 TopCat.{0}) Unit)
        (x₁ y₁ : M₁.coalg.V) (x₂ y₂ : M₂.coalg.V), x₂ ≠ y₂ ∧
        ModalEquiv.{0, 1, 0, 0, 0, 0} Λ x₂ y₂ ∧ ¬ BehavEquiv (U_Top := 𝟭 TopCat.{0}) x₁ y₁) ∧
    (∃ (Λs : GeometricModalSig.{0, 1, 0, 0} SobProp.ι (𝟭 SobCat.{0}))
       (hSc : Λs.IsScottCont) (hCh : Λs.IsCharacteristic),
      Nontrivial (SobProp.ι.obj (finalModelSob.{0, 0, 0} Unit Λs hSc hCh).coalg.V)) := by
  let hSob : PreservesSobriety (𝟭 TopCat.{0}) := fun _ h0 hS ↦ ⟨h0, hS⟩
  let hSc := idSig_isScottCont (𝟭 TopCat.{0}); let hCh := idSig_isCharacteristic (𝟭 TopCat.{0})
  let M₁ : GeometricModel (𝟭 TopCat.{0}) (𝟭 TopCat.{0}) Unit :=
    ⟨⟨TopCat.of Bool, 𝟙 _⟩, fun _ ↦ ⟨{true}, (isOpen_discrete _ : IsOpen ({true} : Set Bool))⟩⟩
  let M₂ : GeometricModel (𝟭 TopCat.{0}) (𝟭 TopCat.{0}) Unit := ⟨⟨TopCat.of Bool, 𝟙 _⟩, fun _ ↦ ⊤⟩
  let M₀ : GeometricModel (𝟭 TopCat.{0}) (𝟭 TopCat.{0}) Unit := ⟨⟨TopCat.of PUnit, 𝟙 _⟩, fun _ ↦ ⊤⟩
  let q : M₂ ⟶ M₀ := ⟨⟨TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩, rfl⟩, fun _ ↦ rfl⟩
  let Ms : GeometricModel SobProp.ι (𝟭 SobCat.{0}) Unit :=
    ⟨⟨⟨M₁.coalg.V, inferInstance, Locale.quasiSober_of_t2Space⟩, 𝟙 _⟩, M₁.val⟩
  refine ⟨⟨idSig _, hSob, hSc, hCh,
    ⟨⟨thPoint Unit _ M₁ true, thPoint Unit _ M₁ false,
      idSig_thPoint_ne _ M₁ true false rfl (fun h ↦ by cases h)⟩⟩,
    ⟨M₁, M₂, true, false, true, false, (fun h ↦ by cases h),
      (modalEquiv_iff_behavEquiv.{0, 0, 0, 0} Unit _ hSob hSc hCh (X₁ := M₂) (X₂ := M₂)
        true false).mpr ⟨M₀, q, q, rfl⟩,
      (fun hb ↦ by
        have h := ((modalEquiv_iff_behavEquiv.{0, 0, 0, 0} Unit _ hSob hSc hCh
          (X₁ := M₁) (X₂ := M₁) true false).mpr hb (.var ())).mp rfl
        change false = true at h; cases h)⟩⟩,
    ⟨idSig _, idSig_isScottCont _, idSig_isCharacteristic _,
      ⟨⟨thPoint Unit _ Ms true, thPoint Unit _ Ms false,
        idSig_thPoint_ne _ Ms true false rfl (fun h ↦ by cases h)⟩⟩⟩⟩

end Papers.arxiv_1903_08837
