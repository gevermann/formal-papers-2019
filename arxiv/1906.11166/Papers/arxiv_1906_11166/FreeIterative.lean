module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiri Adamek, "On free completely iterative
   algebras", arXiv:1906.11166, https://arxiv.org/abs/1906.11166. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1906_11166.CuttingOrder

import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Free Algebras and Free Completely Iterative Algebras (Section 5)

Formalizes Section 5 (`\label{sec5}`, `main.tex:814–986`) of `arXiv:1906.11166` ("On Free
Completely Iterative Algebras" by Jiří Adámek):

* Preservation of filtered colimits and `ℕᵒᵖ`-limits by `plusConst F X = F(-) + X`.
* Remark 5.2: the free `F`-algebra `Φ X = μ(F(-) + X)` and the presentation `ε + id_X`.
* Remark 5.4 & Corollary 5.5: every `(ε + id_X)`-equation is an `ε`-equation, and
  `Φ X ≅ Φ_Σ X / ~`.
* Definition 5.8: recursive equations, solutions, and completely iterative
  `F`-algebras.
* Theorem 5.10 (`\label{T:M}`, Milius): `Ψ X = ν(F(-) + X)` is the free completely iterative
  `F`-algebra on `X`, and `(ν F, τ⁻¹)` is the initial completely iterative `F`-algebra.
* Corollary 5.12 (bicontinuous `F`): `Ψ X` is a cpo and the conservative completion of `Φ X`, and
  its algebra structure is the unique Scott-continuous extension of that of `Φ X`.
* Corollary 5.14 (general finitary `F`): `Φ X` and `Ψ X` have the same conservative completion,
  and the algebra structure of `Ψ X` is the unique Scott-continuous extension of that of `Φ X`.

## Main definitions

* `Papers.arxiv_1906_11166.Phi`, `PhiAlg`, `PhiEta`: free `F`-algebra on `X` (Remark 5.2(1)).
* `Papers.arxiv_1906_11166.Presentation.plusConst`: presentation `ε + id_X` (Remark 5.2(2)).
* `Papers.arxiv_1906_11166.EpsCongOnVars`: congruence on `Φ_Σ X` generated solely by
  `ε`-equations (Remark 5.4).
* `Papers.arxiv_1906_11166.RecursiveEquation`, `IsSolution`, `IsCompletelyIterative`:
  recursive equations and completely iterative algebras (Definition 5.8).
* `Papers.arxiv_1906_11166.Psi`, `PsiAlg`, `PsiEta`: free completely iterative `F`-algebra
  on `X` (Theorem 5.10).

## Main results

* `Papers.arxiv_1906_11166.Phi_universal`: universal property of `Φ X` (Remark 5.2(1)).
* `Papers.arxiv_1906_11166.epsCongOnVars_iff_epsCong_plusConst` &
  `Papers.arxiv_1906_11166.Phi_quot_iso`: Remark 5.4 & Corollary 5.5.
* `Papers.arxiv_1906_11166.PsiAlg_isCompletelyIterative`, `Psi_universal`,
  `terminalCoalgAsAlg_isCompletelyIterative`, `terminalCoalgAsAlg_initial_completelyIterative`:
  Theorem 5.10 (Milius).
* `Papers.arxiv_1906_11166.Psi_hasDirectedSups`, `PhiToPsi_isConservativeCompletion`,
  `Psi_hasSameConservativeCompletion_Phi`, `PsiPlusConstStr_unique_continuous_ext`,
  `PsiAlg_str_unique_continuous_ext`: Corollaries 5.12 & 5.14.
-/

public section

namespace Papers.arxiv_1906_11166

open CategoryTheory CategoryTheory.Limits

universe u v

private lemma type_congr_hom {A B : Type u} {f g : A ⟶ B} (h : f = g) (x : A) : f x = g x := by
  rw [h]

/-! ## Preservation properties of `plusConst F X` -/

/-- If `F` is finitary (preserves filtered colimits), then so is `F(-) + X`. -/
instance plusConst_preservesFilteredColimits (F : Type u ⥤ Type u)
    [PreservesFilteredColimits F] (X : Type u) :
    PreservesFilteredColimits (plusConst F X) where
  preserves_filtered_colimits J _ _ :=
    ⟨fun {D} ↦
      ⟨fun {c} hc ↦ by
        have hcF : IsColimit (F.mapCocone c) := isColimitOfPreserves F hc
        exact ⟨Types.FilteredColimit.isColimitOf' (D ⋙ plusConst F X)
          ((plusConst F X).mapCocone c)
          (fun y ↦ by
            rcases y with a | x
            · obtain ⟨j, a', ha'⟩ := Types.jointly_surjective_of_isColimit hcF a
              exact ⟨j, Sum.inl a', congrArg Sum.inl ha'.symm⟩
            · exact ⟨IsFiltered.nonempty.some, Sum.inr x, rfl⟩)
          (fun j y₁ y₂ hy ↦ by
            rcases y₁ with a₁ | x₁ <;> rcases y₂ with a₂ | x₂
            · have ha : F.map (c.ι.app j) a₁ = F.map (c.ι.app j) a₂ := Sum.inl.inj hy
              obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hcF a₁ a₂).mp ha
              exact ⟨k, f, congrArg Sum.inl hf⟩
            · change Sum.inl _ = Sum.inr _ at hy
              cases hy
            · change Sum.inr _ = Sum.inl _ at hy
              cases hy
            · have hx : x₁ = x₂ := Sum.inr.inj hy
              subst hx
              exact ⟨j, 𝟙 j, rfl⟩)⟩⟩⟩

/-- If `F` preserves `ℕᵒᵖ`-limits, then so does `F(-) + X`. -/
instance plusConst_preservesOmegaOpLimits (F : Type u ⥤ Type u)
    [PreservesLimitsOfShape ℕᵒᵖ F] (X : Type u) :
    PreservesLimitsOfShape ℕᵒᵖ (plusConst F X) where
  preservesLimit {D} :=
    ⟨fun {c} hc ↦ by
      have hcF : Nonempty (IsLimit (F.mapCone c)) := ⟨isLimitOfPreserves F hc⟩
      rw [Types.isLimit_iff] at hcF ⊢
      intro s hs
      cases h0 : s (Opposite.op 0) with
      | inr x =>
        have hconst : ∀ n : ℕᵒᵖ, s n = Sum.inr x := by
          intro n
          have hfn := hs (homOfLE (Nat.zero_le n.unop)).op
          rw [h0] at hfn
          cases hsn : s n with
          | inl a =>
            rw [hsn] at hfn
            change Sum.inl _ = Sum.inr _ at hfn
            cases hfn
          | inr x' =>
            rw [hsn] at hfn
            exact congrArg Sum.inr (Sum.inr.inj hfn)
        refine ⟨Sum.inr x, fun n ↦ (hconst n).symm, fun y hy ↦ ?_⟩
        have hy0 := hy (Opposite.op 0)
        rw [h0] at hy0
        cases y with
        | inl a =>
          change Sum.inl _ = Sum.inr _ at hy0
          cases hy0
        | inr x' => exact congrArg Sum.inr (Sum.inr.inj hy0)
      | inl a₀ =>
        have hinl : ∀ n : ℕᵒᵖ, ∃ a : F.obj (D.obj n), s n = Sum.inl a := by
          intro n
          have hfn := hs (homOfLE (Nat.zero_le n.unop)).op
          rw [h0] at hfn
          cases hsn : s n with
          | inl a => exact ⟨a, rfl⟩
          | inr x' =>
            rw [hsn] at hfn
            change Sum.inr _ = Sum.inl _ at hfn
            cases hfn
        choose t ht using hinl
        have ht_sec : ∀ {n m : ℕᵒᵖ} (f : n ⟶ m), (D ⋙ F).map f (t n) = t m := by
          intro n m f
          have hfn := hs f
          rw [ht n, ht m] at hfn
          exact Sum.inl.inj hfn
        obtain ⟨a, ha, ha_uniq⟩ := hcF t ht_sec
        refine ⟨Sum.inl a, fun n ↦ ?_, fun y hy ↦ ?_⟩
        · rw [ht n]
          exact congrArg Sum.inl (ha n)
        · have hy0 := hy (Opposite.op 0)
          rw [h0] at hy0
          cases y with
          | inr x' =>
            change Sum.inr _ = Sum.inl _ at hy0
            cases hy0
          | inl b =>
            refine congrArg Sum.inl (ha_uniq b fun n ↦ ?_)
            have hyn := hy n
            rw [ht n] at hyn
            exact Sum.inl.inj hyn⟩

/-! ## Remark 5.2: the presentation `ε + id_X` and free `F`-algebra `Φ X` -/

/-- Natural transformation `ε + id_X : H(-) + X ⟶ F(-) + X`. -/
@[expose]
def natTransPlusConst {H F : Type u ⥤ Type u} (ε : H ⟶ F) (X : Type u) :
    plusConst H X ⟶ plusConst F X where
  app Y := ↾Sum.map (ε.app Y) id
  naturality {Y Z} f := by
    apply ConcreteCategory.ext_apply
    intro z
    rcases z with a | x
    · exact congrArg Sum.inl (type_congr_hom (ε.naturality f) a)
    · rfl

/-- Remark 5.2(2) (`main.tex:827–833`): the presentation `ε + id_X : H_{Σ_X} ↠ F(-) + X`
associated to a presentation `P : Presentation F` and a set `X`. -/
@[expose]
def Presentation.plusConst {F : Type u ⥤ Type u} (P : Presentation F) (X : Type u) :
    Presentation (plusConst F X) where
  sig := P.sig.withVars X
  eps := (P.sig.withVarsFunctorIso X).hom ≫ natTransPlusConst P.eps X
  surj Y z := by
    rcases z with a | x
    · obtain ⟨t, ht⟩ := P.surj Y a
      refine ⟨(P.sig.withVarsFunctorIso X).inv.app Y (Sum.inl t), ?_⟩
      have hinv : ((P.sig.withVarsFunctorIso X).hom.app Y)
          (((P.sig.withVarsFunctorIso X).inv.app Y) (Sum.inl t)) = Sum.inl t :=
        type_congr_hom (((P.sig.withVarsFunctorIso X).app Y).inv_hom_id) (Sum.inl t)
      change Sum.map (P.eps.app Y) id
          (((P.sig.withVarsFunctorIso X).hom.app Y)
            (((P.sig.withVarsFunctorIso X).inv.app Y) (Sum.inl t))) = Sum.inl a
      rw [hinv]
      exact congrArg Sum.inl ht
    · exact ⟨⟨⟨0, Sum.inr x⟩, Fin.elim0⟩, rfl⟩

theorem Presentation.plusConst_eps_nullaryPoint_inl {F : Type u ⥤ Type u} (P : Presentation F)
    (X : Type u) (p' : P.sig.ops 0) :
    (P.plusConst X).eps.app PEmpty (Signature.nullaryPoint (S := P.sig.withVars X) (Sum.inl p')) =
      Sum.inl (P.eps.app PEmpty (Signature.nullaryPoint p')) :=
  rfl

theorem Presentation.plusConst_eps_nullaryPoint_inr {F : Type u ⥤ Type u} (P : Presentation F)
    (X : Type u) (x : X) :
    (P.plusConst X).eps.app PEmpty (Signature.nullaryPoint (S := P.sig.withVars X) (Sum.inr x)) =
      Sum.inr x :=
  rfl

/-- Carrier of the free `F`-algebra on `X`: `Φ X = μ(F(-) + X)` (Remark 5.2(1), `main.tex:825`). -/
noncomputable abbrev Phi (F : Type u ⥤ Type u) (X : Type u) : Type u :=
  initialOmegaColimit (plusConst F X)

/-- The free `F`-algebra `Φ X` equipped with its `F`-algebra structure `F(Φ X) ⟶ Φ X`
(Remark 5.2(1)). -/
noncomputable abbrev PhiAlg (F : Type u ⥤ Type u) [PreservesFilteredColimits F] (X : Type u) :
    Endofunctor.Algebra F where
  a := Phi F X
  str := (↾Sum.inl) ≫ initialOmegaStr (plusConst F X)

/-- Universal insertion of generators `η : X ⟶ Φ X` (Remark 5.2(1)). -/
noncomputable def PhiEta (F : Type u ⥤ Type u) [PreservesFilteredColimits F] (X : Type u) :
    X ⟶ Phi F X :=
  (↾Sum.inr) ≫ initialOmegaStr (plusConst F X)

/-- Remark 5.2(1) (`main.tex:824–826`): universal property of the free `F`-algebra
`(PhiAlg F X, PhiEta F X)`. -/
theorem Phi_universal (F : Type u ⥤ Type u) [PreservesFilteredColimits F] (X : Type u)
    (A : Endofunctor.Algebra F) (f : X ⟶ A.a) :
    ∃! h : PhiAlg F X ⟶ A, PhiEta F X ≫ h.f = f := by
  let A' : Endofunctor.Algebra (plusConst F X) :=
    { a := A.a
      str := ↾Sum.elim A.str f }
  let h0 : initialOmegaAlg (plusConst F X) ⟶ A' :=
    (isInitial_initialOmegaAlg (plusConst F X)).to A'
  have h0h : (plusConst F X).map h0.f ≫ A'.str = initialOmegaStr (plusConst F X) ≫ h0.f := h0.h
  have h0_inl : F.map h0.f ≫ A.str = (PhiAlg F X).str ≫ h0.f := by
    apply ConcreteCategory.ext_apply
    intro y
    exact type_congr_hom h0h (Sum.inl y)
  have h0_inr : PhiEta F X ≫ h0.f = f := by
    apply ConcreteCategory.ext_apply
    intro x
    exact (type_congr_hom h0h (Sum.inr x)).symm
  refine ⟨⟨h0.f, h0_inl⟩, h0_inr, ?_⟩
  intro h hh
  let h' : initialOmegaAlg (plusConst F X) ⟶ A' :=
    { f := h.f
      h := by
        apply ConcreteCategory.ext_apply
        intro z
        rcases z with y | x
        · exact type_congr_hom h.h y
        · exact (type_congr_hom hh x).symm }
  have heq : h' = h0 := (isInitial_initialOmegaAlg (plusConst F X)).hom_ext h' h0
  apply Endofunctor.Algebra.Hom.ext
  exact congrArg (Endofunctor.Algebra.Hom.f (F := plusConst F X)) heq

/-! ## Remark 5.4 & Corollary 5.5: `Φ X ≅ Φ_Σ X / ~` -/

/-- Lift an `n`-ary `Σ`-operation symbol to an `n`-ary `Σ_X`-operation symbol. -/
@[expose]
def liftSigOp (S : Signature.{u}) (X : Type u) : (n : ℕ) → S.ops n → (S.withVars X).ops n
  | 0, σ => Sum.inl σ
  | _ + 1, σ => σ

/-- Lift a flat `H_Σ`-term over `Y` to a flat `H_{Σ_X}`-term over `Y`. -/
@[expose]
def liftSigTerm (S : Signature.{u}) (X Y : Type u) (u : S.functor.obj Y) :
    (S.withVars X).functor.obj Y :=
  ⟨⟨u.1.1, liftSigOp S X u.1.1 u.1.2⟩, u.2⟩

/-- Remark 5.4 (`main.tex:839–845`): the presentation `ε + id_X` never merges a `Σ`-term with a
variable from `X` or distinct variables from `X`. -/
theorem plusConst_eps_eq_iff {F : Type u ⥤ Type u} (P : Presentation F) (X Y : Type u)
    (t₁ t₂ : (P.sig.withVars X).functor.obj Y) :
    (P.plusConst X).eps.app Y t₁ = (P.plusConst X).eps.app Y t₂ ↔
      (∃ u₁ u₂ : P.sig.functor.obj Y,
        (P.sig.withVarsFunctorIso X).hom.app Y t₁ = Sum.inl u₁ ∧
        (P.sig.withVarsFunctorIso X).hom.app Y t₂ = Sum.inl u₂ ∧
        P.eps.app Y u₁ = P.eps.app Y u₂) ∨
      (∃ x : X,
        (P.sig.withVarsFunctorIso X).hom.app Y t₁ = Sum.inr x ∧
        (P.sig.withVarsFunctorIso X).hom.app Y t₂ = Sum.inr x) := by
  change Sum.map (P.eps.app Y) id ((P.sig.withVarsFunctorIso X).hom.app Y t₁) =
      Sum.map (P.eps.app Y) id ((P.sig.withVarsFunctorIso X).hom.app Y t₂) ↔ _
  cases h₁ : (P.sig.withVarsFunctorIso X).hom.app Y t₁ with
  | inl u₁ =>
    cases h₂ : (P.sig.withVarsFunctorIso X).hom.app Y t₂ with
    | inl u₂ =>
      constructor
      · intro h
        exact Or.inl ⟨u₁, u₂, rfl, rfl, Sum.inl.inj h⟩
      · rintro (⟨u₁', u₂', h1', h2', heq⟩ | ⟨_, h1', _⟩)
        · cases Sum.inl.inj h1'
          cases Sum.inl.inj h2'
          exact congrArg Sum.inl heq
        · cases h1'
    | inr x₂ =>
      constructor
      · intro h; cases h
      · rintro (⟨_, _, _, h2', _⟩ | ⟨_, h1', _⟩)
        · cases h2'
        · cases h1'
  | inr x₁ =>
    cases h₂ : (P.sig.withVarsFunctorIso X).hom.app Y t₂ with
    | inl u₂ =>
      constructor
      · intro h; cases h
      · rintro (⟨_, _, h1', _, _⟩ | ⟨_, _, h2'⟩)
        · cases h1'
        · cases h2'
    | inr x₂ =>
      constructor
      · intro h
        have hx : x₁ = x₂ := Sum.inr.inj h
        subst hx
        exact Or.inr ⟨x₁, rfl, rfl⟩
      · rintro (⟨_, _, h1', _, _⟩ | ⟨x, h1', h2'⟩)
        · cases h1'
        · cases Sum.inr.inj h1'
          cases Sum.inr.inj h2'
          rfl

/-- Congruence `~` on `Φ_Σ X` generated solely by `ε`-equations `EpsEquation P` (without any
`X`-equations, Notation 5.3 & Remark 5.4, `main.tex:836–845`). -/
inductive EpsCongOnVars {F : Type u ⥤ Type u} (P : Presentation F) (X : Type u) :
    PhiSigma P.sig X → PhiSigma P.sig X → Prop
  | refl (t : PhiSigma P.sig X) : EpsCongOnVars P X t t
  | symm {s t : PhiSigma P.sig X} : EpsCongOnVars P X s t → EpsCongOnVars P X t s
  | trans {r s t : PhiSigma P.sig X} :
      EpsCongOnVars P X r s → EpsCongOnVars P X s t → EpsCongOnVars P X r t
  | congr (a : (P.sig.withVars X).toPFunctor.A)
      {f g : (P.sig.withVars X).toPFunctor.B a → PhiSigma P.sig X}
      (_ : ∀ i, EpsCongOnVars P X (f i) (g i)) :
      EpsCongOnVars P X (WType.mk a f) (WType.mk a g)
  | eq (e : EpsEquation P) (ρ : ULift.{u} (Fin e.arity) → PhiSigma P.sig X) :
      EpsCongOnVars P X
        (WType.mk (liftSigTerm P.sig X _ e.lhs).1 (fun i ↦ ρ (e.lhs.2 i)))
        (WType.mk (liftSigTerm P.sig X _ e.rhs).1 (fun i ↦ ρ (e.rhs.2 i)))

private lemma liftSigTerm_withVarsIso {S : Signature.{u}} {X Y : Type u} (u : S.functor.obj Y) :
    (S.withVarsFunctorIso X).hom.app Y (liftSigTerm S X Y u) = Sum.inl u := by
  obtain ⟨⟨n, σ⟩, g⟩ := u
  cases n <;> rfl

private lemma eq_liftSigTerm_of_inl {S : Signature.{u}} {X Y : Type u}
    (t : (S.withVars X).functor.obj Y) (u : S.functor.obj Y)
    (h : (S.withVarsFunctorIso X).hom.app Y t = Sum.inl u) :
    t = liftSigTerm S X Y u := by
  obtain ⟨⟨n, σ⟩, g⟩ := t
  cases n with
  | zero =>
    cases σ with
    | inl s =>
      have hu : u = ⟨⟨0, s⟩, g⟩ := (Sum.inl.inj h).symm
      subst hu
      rfl
    | inr x =>
      change Sum.inr x = Sum.inl u at h
      cases h
  | succ n =>
    have hu : u = ⟨⟨n + 1, σ⟩, g⟩ := (Sum.inl.inj h).symm
    subst hu
    rfl

private lemma eq_of_inr_eq {S : Signature.{u}} {X Y : Type u}
    (t₁ t₂ : (S.withVars X).functor.obj Y) (x : X)
    (h₁ : (S.withVarsFunctorIso X).hom.app Y t₁ = Sum.inr x)
    (h₂ : (S.withVarsFunctorIso X).hom.app Y t₂ = Sum.inr x) :
    t₁ = t₂ := by
  apply ((S.withVarsFunctorIso X).app Y).toEquiv.injective
  exact h₁.trans h₂.symm

/-- Remark 5.4 (`main.tex:839–845`): the `(ε + id_X)`-congruence on `Φ_Σ X` coincides with the
congruence generated solely by `ε`-equations. -/
theorem epsCongOnVars_iff_epsCong_plusConst {F : Type u ⥤ Type u} (P : Presentation F)
    (X : Type u) (s t : PhiSigma P.sig X) :
    EpsCongOnVars P X s t ↔ EpsCong (P.plusConst X) s t := by
  constructor
  · intro h
    induction h with
    | refl a => exact EpsCong.refl (P := P.plusConst X) a
    | symm _ ih => exact EpsCong.symm ih
    | trans _ _ ih₁ ih₂ => exact EpsCong.trans ih₁ ih₂
    | congr a _ ih => exact EpsCong.congr (P := P.plusConst X) a ih
    | eq e ρ =>
      let e' : EpsEquation (P.plusConst X) :=
        { arity := e.arity
          lhs := liftSigTerm P.sig X _ e.lhs
          rhs := liftSigTerm P.sig X _ e.rhs
          sound := (plusConst_eps_eq_iff P X _ _ _).mpr
            (Or.inl ⟨e.lhs, e.rhs, liftSigTerm_withVarsIso e.lhs,
              liftSigTerm_withVarsIso e.rhs, e.sound⟩) }
      exact EpsCong.eq (P := P.plusConst X) e' ρ
  · intro h
    refine @EpsCong.rec _ (P.plusConst X) (fun a b _ ↦ EpsCongOnVars P X a b)
      (fun a ↦ EpsCongOnVars.refl a)
      (fun _ ih ↦ EpsCongOnVars.symm ih)
      (fun _ _ ih₁ ih₂ ↦ EpsCongOnVars.trans ih₁ ih₂)
      (fun a _ _ _ ih ↦ EpsCongOnVars.congr a ih)
      (fun e' ρ ↦ ?_) s t h
    rcases (plusConst_eps_eq_iff P X _ e'.lhs e'.rhs).mp e'.sound with
      ⟨u₁, u₂, h1, h2, hu⟩ | ⟨x, h1, h2⟩
    · have hl : e'.lhs = liftSigTerm P.sig X _ u₁ := eq_liftSigTerm_of_inl e'.lhs u₁ h1
      have hr : e'.rhs = liftSigTerm P.sig X _ u₂ := eq_liftSigTerm_of_inl e'.rhs u₂ h2
      rw [hl, hr]
      exact EpsCongOnVars.eq ⟨e'.arity, u₁, u₂, hu⟩ ρ
    · have heq : e'.lhs = e'.rhs := eq_of_inr_eq e'.lhs e'.rhs x h1 h2
      rw [heq]
      exact EpsCongOnVars.refl _

/-- Carrier equivalence between `Quot (EpsCongOnVars P X)` and `Quot (EpsCong (P.plusConst X))`. -/
def PhiQuotEquiv {F : Type u ⥤ Type u} (P : Presentation F) (X : Type u) :
    Quot (EpsCongOnVars P X) ≃ Quot (EpsCong (P.plusConst X)) where
  toFun := Quot.lift (Quot.mk _)
    (fun _ _ h ↦ Quot.sound ((epsCongOnVars_iff_epsCong_plusConst P X _ _).mp h))
  invFun := Quot.lift (Quot.mk _)
    (fun _ _ h ↦ Quot.sound ((epsCongOnVars_iff_epsCong_plusConst P X _ _).mpr h))
  left_inv q := by
    obtain ⟨t, rfl⟩ := Quot.exists_rep q
    rfl
  right_inv q := by
    obtain ⟨t, rfl⟩ := Quot.exists_rep q
    rfl

/-- Quotient `F`-algebra `Φ_Σ X / ~` modulo `ε`-equations (Corollary 5.5, `main.tex:847–849`). -/
noncomputable abbrev PhiQuotAlg {F : Type u ⥤ Type u}
    (P : Presentation F) (X : Type u) : Endofunctor.Algebra F where
  a := Quot (EpsCongOnVars P X)
  str :=
    F.map (↾(PhiQuotEquiv P X)) ≫ (↾Sum.inl) ≫
      (initQuotAlg (P.plusConst X)).str ≫ (↾(PhiQuotEquiv P X).symm)

/-- Corollary 5.5 (`main.tex:847–849`): isomorphism of `F`-algebras `Φ_Σ X / ~ ≅ Φ X`. -/
noncomputable def Phi_quot_iso {F : Type u ⥤ Type u} [PreservesFilteredColimits F]
    (P : Presentation F) (X : Type u) :
    PhiQuotAlg P X ≅ PhiAlg F X :=
  let isoPlus := initAlgQuotIso (P.plusConst X)
  let e := PhiQuotEquiv P X
  { hom :=
      { f := (↾e) ≫ isoPlus.hom.f
        h := by
          have hhom : (plusConst F X).map isoPlus.hom.f ≫ initialOmegaStr (plusConst F X) =
              (initQuotAlg (P.plusConst X)).str ≫ isoPlus.hom.f := isoPlus.hom.h
          apply ConcreteCategory.ext_apply
          intro y
          have h1 : F.map ((↾e) ≫ isoPlus.hom.f) y = F.map isoPlus.hom.f (F.map (↾e) y) := by
            rw [F.map_comp]; rfl
          have h3 := type_congr_hom hhom (Sum.inl (F.map (↾e) y))
          have hcancel : e (e.symm ((initQuotAlg (P.plusConst X)).str (Sum.inl (F.map (↾e) y)))) =
              (initQuotAlg (P.plusConst X)).str (Sum.inl (F.map (↾e) y)) :=
            e.apply_symm_apply _
          change initialOmegaStr (plusConst F X) (Sum.inl (F.map ((↾e) ≫ isoPlus.hom.f) y)) =
            isoPlus.hom.f (e (e.symm ((initQuotAlg (P.plusConst X)).str (Sum.inl (F.map (↾e) y)))))
          rw [h1, hcancel]
          exact h3 }
    inv :=
      { f := isoPlus.inv.f ≫ (↾e.symm)
        h := by
          have hinv : (plusConst F X).map isoPlus.inv.f ≫ (initQuotAlg (P.plusConst X)).str =
              initialOmegaStr (plusConst F X) ≫ isoPlus.inv.f := isoPlus.inv.h
          apply ConcreteCategory.ext_apply
          intro y
          have h1 : F.map (isoPlus.inv.f ≫ (↾e.symm)) y =
              F.map (↾e.symm) (F.map isoPlus.inv.f y) := by
            rw [F.map_comp]; rfl
          have h2 : F.map (↾e) (F.map (↾e.symm) (F.map isoPlus.inv.f y)) =
              F.map isoPlus.inv.f y := by
            have hcomp : (↾e.symm) ≫ (↾e) = 𝟙 (Quot (EpsCong (P.plusConst X))) := by
              apply ConcreteCategory.ext_apply
              intro q
              exact e.apply_symm_apply q
            have hf := congrArg (F.map ·) hcomp
            rw [F.map_comp, F.map_id] at hf
            exact type_congr_hom hf (F.map isoPlus.inv.f y)
          have h3 := type_congr_hom hinv (Sum.inl y)
          change e.symm ((initQuotAlg (P.plusConst X)).str
              (Sum.inl (F.map (↾e) (F.map (isoPlus.inv.f ≫ (↾e.symm)) y)))) =
            e.symm (isoPlus.inv.f (initialOmegaStr (plusConst F X) (Sum.inl y)))
          rw [h1, h2]
          exact congrArg e.symm h3 }
    hom_inv_id := by
      apply Endofunctor.Algebra.Hom.ext
      apply ConcreteCategory.ext_apply
      intro q
      change e.symm (isoPlus.inv.f (isoPlus.hom.f (e q))) = q
      have hhi := type_congr_hom
        (congrArg (Endofunctor.Algebra.Hom.f (F := plusConst F X)) isoPlus.hom_inv_id) (e q)
      change isoPlus.inv.f (isoPlus.hom.f (e q)) = e q at hhi
      rw [hhi]
      exact e.symm_apply_apply q
    inv_hom_id := by
      apply Endofunctor.Algebra.Hom.ext
      apply ConcreteCategory.ext_apply
      intro z
      change isoPlus.hom.f (e (e.symm (isoPlus.inv.f z))) = z
      rw [e.apply_symm_apply]
      exact type_congr_hom
        (congrArg (Endofunctor.Algebra.Hom.f (F := plusConst F X)) isoPlus.inv_hom_id) z }

/-! ## Definition 5.8: recursive equations and completely iterative algebras -/

/-- Definition 5.8 (`\label{D:M}`, `main.tex:884–899`): a recursive equation in an `F`-algebra `A`
is a set `vars` of recursion variables together with a morphism `eq : vars ⟶ F vars + A`. -/
@[ext]
structure RecursiveEquation (F : Type u ⥤ Type u) (A : Endofunctor.Algebra F) where
  /-- The set of recursion variables. -/
  vars : Type u
  /-- The equation morphism `e : X ⟶ F X + A`. -/
  eq : vars ⟶ F.obj vars ⊕ A.a

/-- Definition 5.8 (`\label{D:M}`, `main.tex:888–896`): `sol : X ⟶ A` is a solution of `e` if
`sol = [A.str, id] ∘ (F sol + id) ∘ e`. -/
@[expose]
def IsSolution {F : Type u ⥤ Type u} {A : Endofunctor.Algebra F}
    (e : RecursiveEquation F A) (sol : e.vars ⟶ A.a) : Prop :=
  sol = e.eq ≫ (↾Sum.map (F.map sol) id) ≫ (↾Sum.elim A.str id)

/-- Pointwise characterization of `IsSolution`. -/
theorem isSolution_iff {F : Type u ⥤ Type u} {A : Endofunctor.Algebra F}
    (e : RecursiveEquation F A) (sol : e.vars ⟶ A.a) :
    IsSolution e sol ↔
      ∀ x : e.vars,
        match e.eq x with
        | Sum.inl fy => sol x = A.str (F.map sol fy)
        | Sum.inr a => sol x = a := by
  constructor
  · intro h x
    have hx := type_congr_hom h x
    change sol x = Sum.elim A.str id (Sum.map (F.map sol) id (e.eq x)) at hx
    cases he : e.eq x with
    | inl fy => rw [he] at hx; exact hx
    | inr a => rw [he] at hx; exact hx
  · intro h
    apply ConcreteCategory.ext_apply
    intro x
    have hx := h x
    change sol x = Sum.elim A.str id (Sum.map (F.map sol) id (e.eq x))
    cases he : e.eq x with
    | inl fy => rw [he] at hx; exact hx
    | inr a => rw [he] at hx; exact hx

/-- Definition 5.8 (`\label{D:M}`, `main.tex:897–898`): an `F`-algebra `A` is *completely
iterative* if every recursive equation in `A` has a unique solution. -/
@[expose]
def IsCompletelyIterative (F : Type u ⥤ Type u) (A : Endofunctor.Algebra F) : Prop :=
  ∀ e : RecursiveEquation F A, ∃! sol : e.vars ⟶ A.a, IsSolution e sol

/-- The unique solution `e† : X ⟶ A` of a recursive equation `e` in a completely iterative
`F`-algebra `A`. -/
noncomputable def IsCompletelyIterative.sol {F : Type u ⥤ Type u} {A : Endofunctor.Algebra F}
    (hA : IsCompletelyIterative F A) (e : RecursiveEquation F A) : e.vars ⟶ A.a :=
  (hA e).choose

/-- The unique solution `hA.sol e` satisfies `IsSolution e`. -/
theorem IsCompletelyIterative.isSolution_sol {F : Type u ⥤ Type u} {A : Endofunctor.Algebra F}
    (hA : IsCompletelyIterative F A) (e : RecursiveEquation F A) :
    IsSolution e (hA.sol e) :=
  (hA e).choose_spec.1

/-- Uniqueness of solutions in a completely iterative `F`-algebra. -/
theorem IsCompletelyIterative.sol_unique {F : Type u ⥤ Type u} {A : Endofunctor.Algebra F}
    (hA : IsCompletelyIterative F A) (e : RecursiveEquation F A) {sol : e.vars ⟶ A.a}
    (hsol : IsSolution e sol) : sol = hA.sol e :=
  (hA e).choose_spec.2 sol hsol

/-! ## Theorem 5.10 (Milius): `Ψ X = ν(F(-) + X)` is the free completely iterative algebra -/

/-- Carrier of the free completely iterative `F`-algebra on `X`: `Ψ X = ν(F(-) + X)`
(Remark 5.7 & Theorem 5.10, `main.tex:882, 916`). -/
noncomputable abbrev Psi (F : Type u ⥤ Type u) (X : Type u) : Type u :=
  terminalCoalgCarrier (plusConst F X)

/-- The free completely iterative `F`-algebra `Ψ X` with `F`-algebra structure
`F(Ψ X) ⟶ Ψ X` given by the left component of `τ_X⁻¹` (Theorem 5.10, `main.tex:916`). -/
noncomputable abbrev PsiAlg (F : Type u ⥤ Type u) (X : Type u) :
    Endofunctor.Algebra F where
  a := Psi F X
  str := (↾Sum.inl) ≫ stepOmegaOmega (plusConst F X)

/-- Universal insertion of generators `η : X ⟶ Ψ X` given by the right component of `τ_X⁻¹`
(Theorem 5.10, `main.tex:916`). -/
noncomputable def PsiEta (F : Type u ⥤ Type u) (X : Type u) :
    X ⟶ Psi F X :=
  (↾Sum.inr) ≫ stepOmegaOmega (plusConst F X)

theorem PsiAlg_str_comp_terminalCoalgStr (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (X : Type u) :
    (PsiAlg F X).str ≫ terminalCoalgStr (plusConst F X) = ↾Sum.inl := by
  apply ConcreteCategory.ext_apply
  intro y
  exact type_congr_hom (stepOmegaOmega_comp_terminalCoalgStr (plusConst F X)) (Sum.inl y)

theorem PsiEta_comp_terminalCoalgStr (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (X : Type u) :
    PsiEta F X ≫ terminalCoalgStr (plusConst F X) = ↾Sum.inr := by
  apply ConcreteCategory.ext_apply
  intro x
  exact type_congr_hom (stepOmegaOmega_comp_terminalCoalgStr (plusConst F X)) (Sum.inr x)

theorem PsiAlg_str_injective (F : Type u ⥤ Type u) [PreservesFilteredColimits F] (X : Type u) :
    Function.Injective (PsiAlg F X).str := by
  intro y₁ y₂ hy
  have h := congrArg (terminalCoalgStr (plusConst F X)) hy
  have h1 := type_congr_hom (PsiAlg_str_comp_terminalCoalgStr F X) y₁
  have h2 := type_congr_hom (PsiAlg_str_comp_terminalCoalgStr F X) y₂
  simp only [ConcreteCategory.comp_apply] at h1 h2
  exact Sum.inl.inj (h1.symm.trans (h.trans h2))

/-- Theorem 5.10(1) (`\label{T:M}`, Milius, `main.tex:915–917`): `PsiAlg F X` is a completely
iterative `F`-algebra. -/
theorem PsiAlg_isCompletelyIterative (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (X : Type u) : IsCompletelyIterative F (PsiAlg F X) := by
  intro e
  let C : Endofunctor.Coalgebra (plusConst F X) :=
    { V := e.vars ⊕ Psi F X
      str := ↾fun s ↦
        match s with
        | Sum.inr z =>
            (plusConst F X).map (↾Sum.inr) (terminalCoalgStr (plusConst F X) z)
        | Sum.inl y =>
            match e.eq y with
            | Sum.inl fy => Sum.inl (F.map (↾Sum.inl) fy)
            | Sum.inr z =>
                (plusConst F X).map (↾Sum.inr) (terminalCoalgStr (plusConst F X) z) }
  let inrHom : terminalCoalg (plusConst F X) ⟶ C :=
    { f := ↾Sum.inr
      h := rfl }
  let hTerm : C ⟶ terminalCoalg (plusConst F X) :=
    (isTerminal_terminalCoalg (plusConst F X)).from C
  have hinr : (↾Sum.inr) ≫ hTerm.f = 𝟙 (Psi F X) :=
    congrArg Endofunctor.Coalgebra.Hom.f
      ((isTerminal_terminalCoalg (plusConst F X)).hom_ext (inrHom ≫ hTerm) (𝟙 _))
  let sol : e.vars ⟶ Psi F X := (↾Sum.inl) ≫ hTerm.f
  have hsol : IsSolution e sol := by
    rw [isSolution_iff]
    intro y
    have hTh : C.str ≫ (plusConst F X).map hTerm.f =
        hTerm.f ≫ terminalCoalgStr (plusConst F X) := hTerm.h
    have hco := type_congr_hom hTh (Sum.inl y)
    have hinv := type_congr_hom (terminalCoalgStr_comp_stepOmegaOmega (plusConst F X)) (sol y)
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hinv
    cases he : e.eq y with
    | inl fy =>
      have hcy : C.str (Sum.inl y) = Sum.inl (F.map (↾Sum.inl) fy) := by
        change (match e.eq y with
          | Sum.inl fy => Sum.inl (F.map (↾Sum.inl) fy)
          | Sum.inr z => _) = _
        rw [he]
      have hmap : (plusConst F X).map hTerm.f (C.str (Sum.inl y)) = Sum.inl (F.map sol fy) := by
        rw [hcy]
        change Sum.inl (F.map hTerm.f (F.map (↾Sum.inl) fy)) = Sum.inl (F.map sol fy)
        have hfc := type_congr_hom (F.map_comp (↾Sum.inl) hTerm.f) fy
        exact congrArg Sum.inl hfc.symm
      have htau : terminalCoalgStr (plusConst F X) (sol y) = Sum.inl (F.map sol fy) :=
        hco.symm.trans hmap
      exact hinv.symm.trans (congrArg (stepOmegaOmega (plusConst F X)) htau)
    | inr z =>
      have hcy : C.str (Sum.inl y) =
          (plusConst F X).map (↾Sum.inr) (terminalCoalgStr (plusConst F X) z) := by
        change (match e.eq y with
          | Sum.inl fy => _
          | Sum.inr z => (plusConst F X).map (↾Sum.inr) (terminalCoalgStr (plusConst F X) z)) = _
        rw [he]
      have hmap : (plusConst F X).map hTerm.f (C.str (Sum.inl y)) =
          terminalCoalgStr (plusConst F X) z := by
        rw [hcy]
        have hfc := type_congr_hom ((plusConst F X).map_comp (↾Sum.inr) hTerm.f)
          (terminalCoalgStr (plusConst F X) z)
        have hid : (plusConst F X).map ((↾Sum.inr) ≫ hTerm.f) = 𝟙 _ := by
          rw [hinr]
          exact (plusConst F X).map_id (Psi F X)
        exact hfc.symm.trans (type_congr_hom hid _)
      have htau : terminalCoalgStr (plusConst F X) (sol y) = terminalCoalgStr (plusConst F X) z :=
        hco.symm.trans hmap
      have hz := type_congr_hom (terminalCoalgStr_comp_stepOmegaOmega (plusConst F X)) z
      simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hz
      exact hinv.symm.trans ((congrArg (stepOmegaOmega (plusConst F X)) htau).trans hz)
  refine ⟨sol, hsol, ?_⟩
  intro sol' hsol'
  have hsol'_pt := (isSolution_iff e sol').mp hsol'
  let g : C.V ⟶ Psi F X := ↾Sum.elim sol' id
  have ginr : (↾Sum.inr) ≫ g = 𝟙 (Psi F X) := rfl
  have ginl : (↾Sum.inl) ≫ g = sol' := rfl
  let gHom : C ⟶ terminalCoalg (plusConst F X) :=
    { f := g
      h := by
        apply ConcreteCategory.ext_apply
        intro s
        cases s with
        | inr z =>
          change (plusConst F X).map g
              ((plusConst F X).map (↾Sum.inr) (terminalCoalgStr (plusConst F X) z)) =
            terminalCoalgStr (plusConst F X) z
          have hfc := type_congr_hom ((plusConst F X).map_comp (↾Sum.inr) g)
            (terminalCoalgStr (plusConst F X) z)
          have hid : (plusConst F X).map ((↾Sum.inr) ≫ g) = 𝟙 _ := by
            rw [ginr, (plusConst F X).map_id]
          exact hfc.symm.trans (type_congr_hom hid _)
        | inl y =>
          have hy := hsol'_pt y
          cases he : e.eq y with
          | inl fy =>
            rw [he] at hy
            have hcy : C.str (Sum.inl y) = Sum.inl (F.map (↾Sum.inl) fy) := by
              change (match e.eq y with
                | Sum.inl fy => Sum.inl (F.map (↾Sum.inl) fy)
                | Sum.inr z => _) = _
              rw [he]
            have hmap : (plusConst F X).map g (C.str (Sum.inl y)) = Sum.inl (F.map sol' fy) := by
              rw [hcy]
              change Sum.inl (F.map g (F.map (↾Sum.inl) fy)) = Sum.inl (F.map sol' fy)
              have hfc := type_congr_hom (F.map_comp (↾Sum.inl) g) fy
              rw [ginl] at hfc
              exact congrArg Sum.inl hfc.symm
            have htau : terminalCoalgStr (plusConst F X) (sol' y) = Sum.inl (F.map sol' fy) := by
              rw [hy]
              exact type_congr_hom (PsiAlg_str_comp_terminalCoalgStr F X) (F.map sol' fy)
            exact hmap.trans htau.symm
          | inr z =>
            rw [he] at hy
            have hcy : C.str (Sum.inl y) =
                (plusConst F X).map (↾Sum.inr) (terminalCoalgStr (plusConst F X) z) := by
              change (match e.eq y with
                | Sum.inl fy => _
                | Sum.inr z =>
                    (plusConst F X).map (↾Sum.inr) (terminalCoalgStr (plusConst F X) z)) = _
              rw [he]
            have hmap : (plusConst F X).map g (C.str (Sum.inl y)) =
                terminalCoalgStr (plusConst F X) z := by
              rw [hcy]
              have hfc := type_congr_hom ((plusConst F X).map_comp (↾Sum.inr) g)
                (terminalCoalgStr (plusConst F X) z)
              have hid : (plusConst F X).map ((↾Sum.inr) ≫ g) = 𝟙 _ := by
                rw [ginr, (plusConst F X).map_id]
              exact hfc.symm.trans (type_congr_hom hid _)
            change (plusConst F X).map g (C.str (Sum.inl y)) =
              terminalCoalgStr (plusConst F X) (sol' y)
            rw [hy]
            exact hmap }
  have hgf : g = hTerm.f := congrArg Endofunctor.Coalgebra.Hom.f
    ((isTerminal_terminalCoalg (plusConst F X)).hom_ext gHom hTerm)
  apply ConcreteCategory.ext_apply
  intro y
  exact type_congr_hom hgf (Sum.inl y)

/-- Theorem 5.10(2) (`\label{T:M}`, Milius, `main.tex:915–917`): `(PsiAlg F X, PsiEta F X)` is
the free completely iterative `F`-algebra on `X`. -/
theorem Psi_universal (F : Type u ⥤ Type u) [PreservesFilteredColimits F] (X : Type u)
    (A : Endofunctor.Algebra F) (hA : IsCompletelyIterative F A) (f : X ⟶ A.a) :
    ∃! h : PsiAlg F X ⟶ A, PsiEta F X ≫ h.f = f := by
  let e : RecursiveEquation F A :=
    { vars := Psi F X
      eq := terminalCoalgStr (plusConst F X) ≫ (↾Sum.map id f) }
  have hiff : ∀ h : Psi F X ⟶ A.a,
      IsSolution e h ↔ (F.map h ≫ A.str = (PsiAlg F X).str ≫ h) ∧ (PsiEta F X ≫ h = f) := by
    intro h
    rw [isSolution_iff]
    constructor
    · intro hsol
      constructor
      · apply ConcreteCategory.ext_apply
        intro y
        have hy := hsol ((PsiAlg F X).str y)
        have htau := type_congr_hom (PsiAlg_str_comp_terminalCoalgStr F X) y
        simp only [ConcreteCategory.comp_apply] at htau
        have heq : e.eq ((PsiAlg F X).str y) = Sum.inl y := by
          change Sum.map id f (terminalCoalgStr (plusConst F X) ((PsiAlg F X).str y)) = Sum.inl y
          rw [htau]; rfl
        rw [heq] at hy
        exact hy.symm
      · apply ConcreteCategory.ext_apply
        intro x
        have hx := hsol (PsiEta F X x)
        have htau := type_congr_hom (PsiEta_comp_terminalCoalgStr F X) x
        simp only [ConcreteCategory.comp_apply] at htau
        have heq : e.eq (PsiEta F X x) = Sum.inr (f x) := by
          change Sum.map id f (terminalCoalgStr (plusConst F X) (PsiEta F X x)) = Sum.inr (f x)
          rw [htau]; rfl
        rw [heq] at hx
        exact hx
    · rintro ⟨halg, heta⟩ z
      have hinv := type_congr_hom (terminalCoalgStr_comp_stepOmegaOmega (plusConst F X)) z
      simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hinv
      cases htau : terminalCoalgStr (plusConst F X) z with
      | inl y =>
        have hz : z = (PsiAlg F X).str y := by
          rw [← hinv, htau]; rfl
        have heq : e.eq z = Sum.inl y := by
          change Sum.map id f (terminalCoalgStr (plusConst F X) z) = Sum.inl y
          rw [htau]; rfl
        rw [heq, hz]
        exact (type_congr_hom halg y).symm
      | inr x =>
        have hz : z = PsiEta F X x := by
          rw [← hinv, htau]; rfl
        have heq : e.eq z = Sum.inr (f x) := by
          change Sum.map id f (terminalCoalgStr (plusConst F X) z) = Sum.inr (f x)
          rw [htau]; rfl
        rw [heq, hz]
        exact type_congr_hom heta x
  obtain ⟨h0, h0sol, h0uniq⟩ := hA e
  obtain ⟨h0_alg, h0_eta⟩ := (hiff h0).mp h0sol
  refine ⟨⟨h0, h0_alg⟩, h0_eta, ?_⟩
  intro h hh
  exact Endofunctor.Algebra.Hom.ext (h0uniq h.f ((hiff h.f).mpr ⟨h.h, hh⟩))

/-- Theorem 5.10(3a) (`\label{T:M}`, `main.tex:918`): `(ν F, τ⁻¹)` is completely iterative. -/
theorem terminalCoalgAsAlg_isCompletelyIterative (F : Type u ⥤ Type u)
    [PreservesFilteredColimits F] : IsCompletelyIterative F (terminalCoalgAsAlg F) := by
  intro e
  let C : Endofunctor.Coalgebra F :=
    { V := e.vars ⊕ terminalCoalgCarrier F
      str := ↾fun s ↦
        match s with
        | Sum.inr z => F.map (↾Sum.inr) (terminalCoalgStr F z)
        | Sum.inl y =>
            match e.eq y with
            | Sum.inl fy => F.map (↾Sum.inl) fy
            | Sum.inr z => F.map (↾Sum.inr) (terminalCoalgStr F z) }
  let inrHom : terminalCoalg F ⟶ C :=
    { f := ↾Sum.inr
      h := rfl }
  let hTerm : C ⟶ terminalCoalg F := (isTerminal_terminalCoalg F).from C
  have hinr : (↾Sum.inr) ≫ hTerm.f = 𝟙 (terminalCoalgCarrier F) :=
    congrArg Endofunctor.Coalgebra.Hom.f
      ((isTerminal_terminalCoalg F).hom_ext (inrHom ≫ hTerm) (𝟙 _))
  let sol : e.vars ⟶ (terminalCoalgAsAlg F).a := (↾Sum.inl) ≫ hTerm.f
  have hsol : IsSolution e sol := by
    rw [isSolution_iff]
    intro y
    have hTh : C.str ≫ F.map hTerm.f = hTerm.f ≫ terminalCoalgStr F := hTerm.h
    have hco := type_congr_hom hTh (Sum.inl y)
    have hinv : stepOmegaOmega F (terminalCoalgStr F (sol y)) = sol y :=
      type_congr_hom (terminalCoalgStr_comp_stepOmegaOmega F) (sol y)
    cases he : e.eq y with
    | inl fy =>
      have hcy : C.str (Sum.inl y) = F.map (↾Sum.inl) fy := by
        change (match e.eq y with
          | Sum.inl fy => F.map (↾Sum.inl) fy
          | Sum.inr z => _) = _
        rw [he]
      have hmap : F.map hTerm.f (C.str (Sum.inl y)) = F.map sol fy := by
        rw [hcy]
        exact (type_congr_hom (F.map_comp (↾Sum.inl) hTerm.f) fy).symm
      exact hinv.symm.trans (congrArg (stepOmegaOmega F) (hco.symm.trans hmap))
    | inr z =>
      have hcy : C.str (Sum.inl y) = F.map (↾Sum.inr) (terminalCoalgStr F z) := by
        change (match e.eq y with
          | Sum.inl fy => _
          | Sum.inr z => F.map (↾Sum.inr) (terminalCoalgStr F z)) = _
        rw [he]
      have hmap : F.map hTerm.f (C.str (Sum.inl y)) = terminalCoalgStr F z := by
        rw [hcy]
        have hfc := type_congr_hom (F.map_comp (↾Sum.inr) hTerm.f) (terminalCoalgStr F z)
        have hid : F.map ((↾Sum.inr) ≫ hTerm.f) = 𝟙 _ := by
          rw [hinr]
          exact F.map_id (terminalCoalgCarrier F)
        exact hfc.symm.trans (type_congr_hom hid _)
      have hz : stepOmegaOmega F (terminalCoalgStr F z) = z :=
        type_congr_hom (terminalCoalgStr_comp_stepOmegaOmega F) z
      exact hinv.symm.trans ((congrArg (stepOmegaOmega F) (hco.symm.trans hmap)).trans hz)
  refine ⟨sol, hsol, ?_⟩
  intro sol' hsol'
  have hsol'_pt := (isSolution_iff e sol').mp hsol'
  let g : C.V ⟶ terminalCoalgCarrier F := ↾Sum.elim sol' id
  have ginr : (↾Sum.inr) ≫ g = 𝟙 (terminalCoalgCarrier F) := rfl
  have ginl : (↾Sum.inl) ≫ g = sol' := rfl
  let gHom : C ⟶ terminalCoalg F :=
    { f := g
      h := by
        apply ConcreteCategory.ext_apply
        intro s
        cases s with
        | inr z =>
          have hfc := type_congr_hom (F.map_comp (↾Sum.inr) g) (terminalCoalgStr F z)
          have hid : F.map ((↾Sum.inr) ≫ g) = 𝟙 _ := by rw [ginr, F.map_id]
          exact hfc.symm.trans (type_congr_hom hid _)
        | inl y =>
          have hy := hsol'_pt y
          cases he : e.eq y with
          | inl fy =>
            rw [he] at hy
            have hcy : C.str (Sum.inl y) = F.map (↾Sum.inl) fy := by
              change (match e.eq y with
                | Sum.inl fy => F.map (↾Sum.inl) fy
                | Sum.inr z => _) = _
              rw [he]
            have hmap : F.map g (C.str (Sum.inl y)) = F.map sol' fy := by
              rw [hcy]
              have hfc := type_congr_hom (F.map_comp (↾Sum.inl) g) fy
              rw [ginl] at hfc
              exact hfc.symm
            have htau : terminalCoalgStr F (sol' y) = F.map sol' fy := by
              rw [hy]
              exact type_congr_hom (stepOmegaOmega_comp_terminalCoalgStr F) (F.map sol' fy)
            exact hmap.trans htau.symm
          | inr z =>
            rw [he] at hy
            have hcy : C.str (Sum.inl y) = F.map (↾Sum.inr) (terminalCoalgStr F z) := by
              change (match e.eq y with
                | Sum.inl fy => _
                | Sum.inr z => F.map (↾Sum.inr) (terminalCoalgStr F z)) = _
              rw [he]
            have hmap : F.map g (C.str (Sum.inl y)) = terminalCoalgStr F z := by
              rw [hcy]
              have hfc := type_congr_hom (F.map_comp (↾Sum.inr) g) (terminalCoalgStr F z)
              have hid : F.map ((↾Sum.inr) ≫ g) = 𝟙 _ := by rw [ginr, F.map_id]
              exact hfc.symm.trans (type_congr_hom hid _)
            change F.map g (C.str (Sum.inl y)) = terminalCoalgStr F (sol' y)
            rw [hy]
            exact hmap }
  have hgf : g = hTerm.f := congrArg Endofunctor.Coalgebra.Hom.f
    ((isTerminal_terminalCoalg F).hom_ext gHom hTerm)
  apply ConcreteCategory.ext_apply
  intro y
  exact type_congr_hom hgf (Sum.inl y)

/-- Theorem 5.10(3b) (`\label{T:M}`, `main.tex:918`): `(ν F, τ⁻¹)` is the initial completely
iterative `F`-algebra (unique `F`-algebra homomorphism to every completely iterative algebra). -/
theorem terminalCoalgAsAlg_initial_completelyIterative (F : Type u ⥤ Type u)
    [PreservesFilteredColimits F] (A : Endofunctor.Algebra F) (hA : IsCompletelyIterative F A) :
    ∃! h : terminalCoalgCarrier F ⟶ A.a, F.map h ≫ A.str = stepOmegaOmega F ≫ h := by
  let e : RecursiveEquation F A :=
    { vars := terminalCoalgCarrier F
      eq := terminalCoalgStr F ≫ (↾Sum.inl) }
  have hiff : ∀ h : terminalCoalgCarrier F ⟶ A.a,
      IsSolution e h ↔ F.map h ≫ A.str = stepOmegaOmega F ≫ h := by
    intro h
    rw [isSolution_iff]
    constructor
    · intro hsol
      apply ConcreteCategory.ext_apply
      intro y
      have hy := hsol (stepOmegaOmega F y)
      have htau := type_congr_hom (stepOmegaOmega_comp_terminalCoalgStr F) y
      simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at htau
      have heq : e.eq (stepOmegaOmega F y) = Sum.inl y := by
        change Sum.inl (terminalCoalgStr F (stepOmegaOmega F y)) = Sum.inl y
        rw [htau]
      rw [heq] at hy
      exact hy.symm
    · intro halg z
      have hinv := type_congr_hom (terminalCoalgStr_comp_stepOmegaOmega F) z
      simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hinv
      have h1 := type_congr_hom halg (terminalCoalgStr F z)
      simp only [ConcreteCategory.comp_apply, hinv] at h1
      exact h1.symm
  obtain ⟨h0, h0sol, h0uniq⟩ := hA e
  exact ⟨h0, (hiff h0).mp h0sol, fun h hh ↦ h0uniq h ((hiff h).mpr hh)⟩

/-! ## Corollaries 5.12 & 5.14: completions and continuous algebra structure on `Ψ X` -/

/-- Cutting partial order on `Φ X` induced by a basepoint `p ∈ F 0 + X` (Notation 5.3). -/
@[expose, instance_reducible]
noncomputable def PhiPartialOrder (F : Type u ⥤ Type u) (X : Type u)
    (p : (plusConst F X).obj PEmpty) : PartialOrder (Phi F X) :=
  initAlgPartialOrder (plusConst F X) p

/-- Cutting partial order on `Ψ X` induced by a basepoint `p ∈ F 0 + X` (Notation 5.11). -/
@[expose, instance_reducible]
noncomputable def PsiPartialOrder (F : Type u ⥤ Type u) [PreservesFilteredColimits F] (X : Type u)
    (p : (plusConst F X).obj PEmpty) : PartialOrder (Psi F X) :=
  termCoalgPartialOrder (plusConst F X) p

/-- Canonical order embedding `Φ X ↪o Ψ X`. -/
@[expose]
noncomputable def PhiToPsiOrderEmbedding (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (X : Type u) (p : (plusConst F X).obj PEmpty) :
    @OrderEmbedding (Phi F X) (Psi F X)
      (PhiPartialOrder F X p).toLE (PsiPartialOrder F X p).toLE :=
  initToTermOrderEmbedding (plusConst F X) p

/-- Partial order on `F(Ψ X)` induced by the injective `F`-algebra structure
`(PsiAlg F X).str : F(Ψ X) ↪ Ψ X` (restriction of `mapTermCoalgPartialOrder (plusConst F X)`). -/
@[expose, instance_reducible]
noncomputable def mapPsiAlgPartialOrder (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (X : Type u) (p : (plusConst F X).obj PEmpty) : PartialOrder (F.obj (Psi F X)) :=
  @PartialOrder.lift (F.obj (Psi F X)) (Psi F X)
    (PsiPartialOrder F X p) (PsiAlg F X).str (PsiAlg_str_injective F X)

/-- Corollary 5.12(1) (`main.tex:927–929`): for a bicontinuous set functor `F` and `x₀ : X`,
the free completely iterative algebra `Ψ X` (ordered by cutting w.r.t. `x₀`) is a cpo. -/
theorem Psi_hasDirectedSups (F : Type u ⥤ Type u)
    [PreservesFilteredColimits F] [PreservesLimitsOfShape ℕᵒᵖ F]
    (X : Type u) (x₀ : X) :
    @HasDirectedSups (Psi F X) (PsiPartialOrder F X (Sum.inr x₀)).toPreorder :=
  termCoalg_hasDirectedSups (plusConst F X) (Sum.inr x₀)

/-- Corollary 5.12(2) (`main.tex:927–930`): for a bicontinuous set functor `F` and `x₀ : X`,
`Ψ X` is the conservative completion of `Φ X`. -/
theorem PhiToPsi_isConservativeCompletion (F : Type u ⥤ Type u)
    [PreservesFilteredColimits F] [PreservesLimitsOfShape ℕᵒᵖ F]
    (X : Type u) (x₀ : X) :
    @IsConservativeCompletion.{u, v, u} (Phi F X) (Psi F X)
      (PhiPartialOrder F X (Sum.inr x₀)) (PsiPartialOrder F X (Sum.inr x₀))
      (PhiToPsiOrderEmbedding F X (Sum.inr x₀)) :=
  initToTerm_isConservativeCompletion (plusConst F X) (Sum.inr x₀)

/-- Corollary 5.14(1) (`main.tex:971–972`): for every finitary set functor `F` and `x₀ : X`,
the free algebra `Φ X` and the free completely iterative algebra `Ψ X` have the same conservative
completion. -/
theorem Psi_hasSameConservativeCompletion_Phi (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (X : Type u) (x₀ : X) :
    @HasSameConservativeCompletion.{u, v, u} (Phi F X) (Psi F X)
      (PhiPartialOrder F X (Sum.inr x₀)) (PsiPartialOrder F X (Sum.inr x₀)) :=
  termCoalg_hasSameConservativeCompletion_initAlg (plusConst F X) (Sum.inr x₀)

/-- Corollaries 5.12(3) & 5.14(2) (`main.tex:931, 973`, `(F(-) + X)`-algebra form): the
`(F(-) + X)`-algebra structure `τ_X⁻¹ : F(Ψ X) + X → Ψ X` is the unique Scott-continuous
extension of the `(F(-) + X)`-algebra structure `φ_X : F(Φ X) + X → Φ X`. -/
theorem PsiPlusConstStr_unique_continuous_ext (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (X : Type u) (x₀ : X) :
    ∃! g : (plusConst F X).obj (Psi F X) → Psi F X,
      @ScottContinuous ((plusConst F X).obj (Psi F X)) (Psi F X)
        (mapTermCoalgPartialOrder (plusConst F X) (Sum.inr x₀)).toPreorder
        (PsiPartialOrder F X (Sum.inr x₀)).toPreorder g ∧
        g ∘ (plusConst F X).map (initToTerm (plusConst F X)) =
          initToTerm (plusConst F X) ∘ initialOmegaStr (plusConst F X) :=
  stepOmegaOmega_unique_continuous_ext (plusConst F X) (Sum.inr x₀)

private lemma not_psiAlg_le_psiEta_of_ne_bot (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (X : Type u) (p : (plusConst F X).obj PEmpty) (b : F.obj (Psi F X)) (x : X)
    (hle : (PsiPartialOrder F X p).le ((PsiAlg F X).str b) (PsiEta F X x)) :
    (PsiAlg F X).str b = termBot (plusConst F X) p := by
  have hne : (PsiAlg F X).str b ≠ PsiEta F X x := by
    intro heq
    have htau := congrArg (terminalCoalgStr (plusConst F X)) heq
    have h1 := type_congr_hom (PsiAlg_str_comp_terminalCoalgStr F X) b
    have h2 := type_congr_hom (PsiEta_comp_terminalCoalgStr F X) x
    simp only [ConcreteCategory.comp_apply] at h1 h2
    have hsum : Sum.inl b = Sum.inr x := h1.symm.trans (htau.trans h2)
    cases hsum
  rcases hle with heq | ⟨n, hn⟩
  · exact absurd (termEmbed_injective (plusConst F X) heq) hne
  · cases n with
    | zero =>
      apply termEmbed_injective (plusConst F X)
      rw [termEmbed_termBot]
      exact hn.trans ((omegaLimitCutSystem (plusConst F X) p).cut_zero_eq_bot _)
    | succ k =>
      have hcut : termCutToInit (plusConst F X) p (k + 1) (PsiEta F X x) = PhiEta F X x := by
        have h1 := type_congr_hom (termCutToInit_succ (plusConst F X) p k) (PsiEta F X x)
        have h2 := type_congr_hom (PsiEta_comp_terminalCoalgStr F X) x
        simp only [ConcreteCategory.comp_apply] at h1 h2
        rw [h1, h2]
        rfl
      have h_eq : (PsiAlg F X).str b = PsiEta F X x := by
        apply termEmbed_injective (plusConst F X)
        have h3 := type_congr_hom
          (termCutToInit_comp_initToTerm_comp_termEmbed (plusConst F X) p (k + 1)) (PsiEta F X x)
        simp only [ConcreteCategory.comp_apply] at h3
        rw [hcut] at h3
        have halg : initialOmegaStr (plusConst F X) ≫ initToTerm (plusConst F X) =
            (plusConst F X).map (initToTerm (plusConst F X)) ≫ stepOmegaOmega (plusConst F X) :=
          initToTerm_isAlgHom (plusConst F X)
        have h4 : initToTerm (plusConst F X) (PhiEta F X x) = PsiEta F X x :=
          type_congr_hom halg (Sum.inr x)
        rw [h4] at h3
        exact hn.trans h3.symm
      exact absurd h_eq hne

/-- Corollaries 5.12(3) & 5.14(2) (`main.tex:931, 973`, `F`-algebra form): the `F`-algebra
structure `(PsiAlg F X).str : F(Ψ X) → Ψ X` is also the unique Scott-continuous extension of the
`F`-algebra structure `(PhiAlg F X).str : F(Φ X) → Φ X`. -/
theorem PsiAlg_str_unique_continuous_ext (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (X : Type u) (x₀ : X) :
    ∃! g : F.obj (Psi F X) → Psi F X,
      @ScottContinuous (F.obj (Psi F X)) (Psi F X)
        (mapPsiAlgPartialOrder F X (Sum.inr x₀)).toPreorder
        (PsiPartialOrder F X (Sum.inr x₀)).toPreorder g ∧
        g ∘ F.map (initToTerm (plusConst F X)) =
          initToTerm (plusConst F X) ∘ (PhiAlg F X).str := by
  let p : (plusConst F X).obj PEmpty := Sum.inr x₀
  let _ : PartialOrder (Psi F X) := PsiPartialOrder F X p
  let _ : PartialOrder (F.obj (Psi F X)) := mapPsiAlgPartialOrder F X p
  have hstr_cont : ScottContinuous (PsiAlg F X).str := by
    intro d hne hd a ha
    refine ⟨?_, ?_⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact ha.1 hb
    · intro u hu
      have hinv := type_congr_hom (terminalCoalgStr_comp_stepOmegaOmega (plusConst F X)) u
      simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hinv
      cases htau : terminalCoalgStr (plusConst F X) u with
      | inl w =>
        have huw : u = (PsiAlg F X).str w := by rw [← hinv, htau]; rfl
        rw [huw]
        exact ha.2 (fun b hb ↦ by
          have hbu : (PsiAlg F X).str b ≤ u := hu ⟨b, hb, rfl⟩
          rwa [huw] at hbu)
      | inr x =>
        have hux : u = PsiEta F X x := by rw [← hinv, htau]; rfl
        obtain ⟨b₀, hb₀⟩ := hne
        have hall : ∀ b ∈ d, b = b₀ := by
          intro b hb
          have h1 : (PsiAlg F X).str b = termBot (plusConst F X) p :=
            not_psiAlg_le_psiEta_of_ne_bot F X p b x (hux ▸ hu ⟨b, hb, rfl⟩)
          have h2 : (PsiAlg F X).str b₀ = termBot (plusConst F X) p :=
            not_psiAlg_le_psiEta_of_ne_bot F X p b₀ x (hux ▸ hu ⟨b₀, hb₀, rfl⟩)
          exact PsiAlg_str_injective F X (h1.trans h2.symm)
        have hab₀ : a ≤ b₀ := ha.2 (fun b hb ↦ by rw [hall b hb])
        exact le_trans hab₀ (hu ⟨b₀, hb₀, rfl⟩)
  have halg_plus : initialOmegaStr (plusConst F X) ≫ initToTerm (plusConst F X) =
      (plusConst F X).map (initToTerm (plusConst F X)) ≫ stepOmegaOmega (plusConst F X) :=
    initToTerm_isAlgHom (plusConst F X)
  have hstr_ext : (PsiAlg F X).str ∘ F.map (initToTerm (plusConst F X)) =
      initToTerm (plusConst F X) ∘ (PhiAlg F X).str := by
    funext y
    exact (type_congr_hom halg_plus (Sum.inl y)).symm
  refine ⟨(PsiAlg F X).str, ⟨hstr_cont, hstr_ext⟩, ?_⟩
  intro g ⟨hg_cont, hg_ext⟩
  funext y
  let m := initToTerm (plusConst F X)
  let c : ℕ → F.obj (Psi F X) := fun k ↦ F.map (termCutToInit (plusConst F X) p k ≫ m) y
  have hcut_val : ∀ k : ℕ,
      termEmbed (plusConst F X) ((PsiAlg F X).str (c k)) =
        cutOp (plusConst F X) p (k + 1) (termEmbed (plusConst F X) ((PsiAlg F X).str y)) := by
    intro k
    have h1 := type_congr_hom (termCutToInit_succ (plusConst F X) p k) ((PsiAlg F X).str y)
    have h2 := type_congr_hom (PsiAlg_str_comp_terminalCoalgStr F X) y
    simp only [ConcreteCategory.comp_apply] at h1 h2
    have hcut_eq : termCutToInit (plusConst F X) p (k + 1) ((PsiAlg F X).str y) =
        (PhiAlg F X).str (F.map (termCutToInit (plusConst F X) p k) y) := by
      rw [h1, h2]; rfl
    have h3 := type_congr_hom
      (termCutToInit_comp_initToTerm_comp_termEmbed (plusConst F X) p (k + 1)) ((PsiAlg F X).str y)
    simp only [ConcreteCategory.comp_apply] at h3
    rw [hcut_eq] at h3
    have h4 : m ((PhiAlg F X).str (F.map (termCutToInit (plusConst F X) p k) y)) =
        (PsiAlg F X).str (c k) := by
      have h5 := type_congr_hom halg_plus (Sum.inl (F.map (termCutToInit (plusConst F X) p k) y))
      have h6 := type_congr_hom (F.map_comp (termCutToInit (plusConst F X) p k) m) y
      exact h5.trans (congrArg (PsiAlg F X).str h6.symm)
    rw [← h4]
    exact h3
  have hc_mono : Monotone c := by
    intro i j hij
    change (omegaLimitCutSystem (plusConst F X) p).le
      (termEmbed (plusConst F X) ((PsiAlg F X).str (c i)))
      (termEmbed (plusConst F X) ((PsiAlg F X).str (c j)))
    rw [hcut_val i, hcut_val j]
    exact (omegaLimitCutSystem (plusConst F X) p).cut_le_cut (Nat.add_le_add_right hij 1) _
  have hc_dir : DirectedOn (· ≤ ·) (Set.range c) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨c (max i j), ⟨max i j, rfl⟩, hc_mono (le_max_left i j), hc_mono (le_max_right i j)⟩
  let emb : @OrderEmbedding (F.obj (Psi F X)) (terminalOmegaLimit (plusConst F X))
      (mapPsiAlgPartialOrder F X p).toLE
      (omegaLimitCutSystem (plusConst F X) p).partialOrder.toLE :=
    { toFun := fun z ↦ termEmbed (plusConst F X) ((PsiAlg F X).str z)
      inj' := (termEmbed_injective (plusConst F X)).comp (PsiAlg_str_injective F X)
      map_rel_iff' := Iff.rfl }
  have hc_lub : IsLUB (Set.range c) y := by
    let _ : PartialOrder (terminalOmegaLimit (plusConst F X)) :=
      (omegaLimitCutSystem (plusConst F X) p).partialOrder
    apply isLUB_of_orderEmbedding_image emb
    have hcof : IsLUB (emb '' Set.range c) (emb y) ↔
        IsLUB (Set.range (fun n ↦ (omegaLimitCutSystem (plusConst F X) p).cut n (emb y)))
          (emb y) := by
      apply isLUB_iff_of_cofinal
      · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨_, ⟨k + 1, rfl⟩, by
          change (omegaLimitCutSystem (plusConst F X) p).le
            (termEmbed (plusConst F X) ((PsiAlg F X).str (c k))) _
          rw [hcut_val k]
          exact Or.inl rfl⟩
      · rintro _ ⟨n, rfl⟩
        exact ⟨emb (c n), ⟨c n, ⟨n, rfl⟩, rfl⟩, by
          change (omegaLimitCutSystem (plusConst F X) p).le _
            (termEmbed (plusConst F X) ((PsiAlg F X).str (c n)))
          rw [hcut_val n]
          exact (omegaLimitCutSystem (plusConst F X) p).cut_le_cut (Nat.le_succ n) _⟩
    exact hcof.mpr ((omegaLimitCutSystem (plusConst F X) p).isLUB_cut (emb y))
  have h1 := hg_cont (Set.range_nonempty c) hc_dir hc_lub
  have h2 := hstr_cont (Set.range_nonempty c) hc_dir hc_lub
  have himg : g '' Set.range c = (PsiAlg F X).str '' Set.range c := by
    ext z
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor <;> rintro ⟨k, rfl⟩ <;> refine ⟨k, ?_⟩
    · have hck : c k = F.map m (F.map (termCutToInit (plusConst F X) p k) y) :=
        type_congr_hom (F.map_comp (termCutToInit (plusConst F X) p k) m) y
      rw [hck]
      exact ((congrFun hg_ext _).trans (congrFun hstr_ext _).symm).symm
    · have hck : c k = F.map m (F.map (termCutToInit (plusConst F X) p k) y) :=
        type_congr_hom (F.map_comp (termCutToInit (plusConst F X) p k) m) y
      rw [hck]
      exact (congrFun hg_ext _).trans (congrFun hstr_ext _).symm
  rw [himg] at h1
  exact h1.unique h2

end Papers.arxiv_1906_11166
