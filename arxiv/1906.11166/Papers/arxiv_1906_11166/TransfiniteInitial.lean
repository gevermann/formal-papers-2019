module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiri Adamek, "On free completely iterative
   algebras", arXiv:1906.11166, https://arxiv.org/abs/1906.11166. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Papers.arxiv_1906_11166.TransfiniteTerminal

/-!
# Transfinite Initial-Algebra Chain `F^α 0` (Notation 3.5)

Formalization of the full `Ordinal.{u}`-indexed initial-algebra chain `F^α 0` (Notation 3.5
`\label{N:not}`) for `arXiv:1906.11166` ("On Free Completely Iterative Algebras" by Jiří Adámek).

## Main definitions

* `Papers.arxiv_1906_11166.initialChain`: the full initial-algebra chain
  `Ordinal.{u} ⥤ Type u`.
* `Papers.arxiv_1906_11166.initialChainZeroIso`, `initialChainSuccIso`:
  canonical isomorphisms `F^0 0 ≅ 0` and `F^{α+1} 0 ≅ F(F^α 0)`.
* `Papers.arxiv_1906_11166.initialChainCoconeAt`: colimit cocone at any ordinal `l`.

## Main results

* `Papers.arxiv_1906_11166.initialChain_map_succ`: `w_{β+1, γ+1} = F w_{β, γ}` (Notation 3.5).
* `Papers.arxiv_1906_11166.initialChain_isColimit_at`: colimit property at every limit ordinal.
-/

public section

namespace Papers.arxiv_1906_11166

open CategoryTheory Limits TypeCat

universe u

private abbrev memIicSelfInit {α : Ordinal.{u}} : α ∈ Set.Iic α := le_refl α

private lemma init_map_eqToIso_inv_hom (F : Type u ⥤ Type u) {X Y : Type u} (h : X = Y) :
    F.map (eqToIso h).inv ≫ F.map (eqToIso h).hom = 𝟙 (F.obj Y) := by
  rw [← F.map_comp, Iso.inv_hom_id, F.map_id]

private lemma init_map_eqToIso_hom_inv (F : Type u ⥤ Type u) {X Y : Type u} (h : X = Y) :
    F.map (eqToIso h).hom ≫ F.map (eqToIso h).inv = 𝟙 (F.obj X) := by
  rw [← F.map_comp, Iso.hom_inv_id, F.map_id]

private lemma init_map_map_eqToIso_hom_inv (F : Type u ⥤ Type u) {X Y : Type u} (h : X = Y) :
    F.map (F.map (eqToIso h).hom) ≫ F.map (F.map (eqToIso h).inv) = 𝟙 (F.obj (F.obj X)) := by
  rw [← F.map_comp, init_map_eqToIso_hom_inv, F.map_id]

private lemma hasColimit_Iio {α : Ordinal.{u}} (G : Set.Iio α ⥤ Type u) : HasColimit G :=
  Types.hasColimit G

/-! ## Initial segments of the initial-algebra chain -/

/-- Restriction of a covariant diagram on `Set.Iic α` to `Set.Iio β` for `β ≤ α`. -/
abbrev restrictIio {α β : Ordinal.{u}} (D : Set.Iic α ⥤ Type u) (h : β ≤ α) :
    Set.Iio β ⥤ Type u where
  obj x := D.obj ⟨x.1, (Set.mem_Iio.mp x.2).le.trans h⟩
  map f := D.map (homOfLE (leOfHom f))
  map_id x := D.map_id ⟨x.1, (Set.mem_Iio.mp x.2).le.trans h⟩
  map_comp _ _ := by rw [← D.map_comp]; rfl

/-- Cocone with vertex `D.obj ⟨β, h⟩` over `restrictIio D h`. -/
abbrev coconeAt {α β : Ordinal.{u}} (D : Set.Iic α ⥤ Type u) (h : β ≤ α) :
    Cocone (restrictIio D h) where
  pt := D.obj ⟨β, h⟩
  ι :=
    { app := fun x ↦ D.map (homOfLE (Set.mem_Iio.mp x.2).le :
        (⟨x.1, (Set.mem_Iio.mp x.2).le.trans h⟩ : Set.Iic α) ⟶ ⟨β, h⟩)
      naturality := fun {_ _} _ ↦ by
        change D.map _ ≫ D.map _ = D.map _ ≫ 𝟙 _
        rw [Category.comp_id, ← D.map_comp]; rfl }

/-- Initial segment of the initial-algebra chain of `F` up to ordinal `α`. -/
structure InitChainUpTo (F : Type u ⥤ Type u) (α : Ordinal.{u}) where
  /-- Underlying covariant functor `Set.Iic α ⥤ Type u`. -/
  functor : Set.Iic α ⥤ Type u
  /-- Identification `F^0 0 ≅ 0`. -/
  isoZero : functor.obj ⟨0, OrderBot.bot_le α⟩ ≅ PEmpty.{u + 1}
  /-- Identification `F^{β+1} 0 ≅ F(F^β 0)` for `β + 1 ≤ α`. -/
  isoSucc : ∀ (β : Ordinal.{u}) (h : β + 1 ≤ α),
    functor.obj ⟨β + 1, h⟩ ≅ F.obj (functor.obj ⟨β, (ord_le_add_one β).trans h⟩)
  /-- Natural family of connecting steps `w_{β, β+1} : F^β 0 ⟶ F(F^β 0)` for all `β ≤ α`. -/
  step : functor ⟶ functor ⋙ F
  /-- Compatibility of `step` with `w_{β, β+1}` for `β + 1 ≤ α`. -/
  step_succ : ∀ (β : Ordinal.{u}) (h : β + 1 ≤ α),
    step.app ⟨β, (ord_le_add_one β).trans h⟩ ≫ (isoSucc β h).inv =
      functor.map (homOfLE (ord_le_add_one β) :
        (⟨β, (ord_le_add_one β).trans h⟩ : Set.Iic α) ⟶ ⟨β + 1, h⟩)
  /-- Successor formula `step_{β+1} = F(step_β)` under `isoSucc`. -/
  step_at_succ : ∀ (β : Ordinal.{u}) (h : β + 1 ≤ α),
    (isoSucc β h).hom ≫ F.map (step.app ⟨β, (ord_le_add_one β).trans h⟩) =
      step.app ⟨β + 1, h⟩ ≫ F.map (isoSucc β h).hom
  /-- Colimit condition at every limit ordinal `l ≤ α`. -/
  isColimit_at : ∀ (l : Ordinal.{u}) (hl : l ≤ α),
    Order.IsSuccLimit l → Nonempty (IsColimit (coconeAt functor hl))

namespace InitChainUpTo

/-- Top object `F^α 0` of a chain up to `α`. -/
abbrev top {F : Type u ⥤ Type u} {α : Ordinal.{u}} (D : InitChainUpTo F α) : Type u :=
  D.functor.obj ⟨α, Set.mem_Iic.mpr (le_refl α)⟩

/-- Functoriality at successors `w_{β+1, γ+1} = F w_{β, γ}` under `isoSucc`. -/
theorem map_succ {F : Type u ⥤ Type u} {α : Ordinal.{u}} (D : InitChainUpTo F α)
    {β γ : Ordinal.{u}} (hγ : γ + 1 ≤ α) (hβγ : β ≤ γ) :
    D.functor.map (homOfLE (ord_add_one_le hβγ) :
        (⟨β + 1, (ord_add_one_le hβγ).trans hγ⟩ : Set.Iic α) ⟶ ⟨γ + 1, hγ⟩) ≫
      (D.isoSucc γ hγ).hom =
    (D.isoSucc β ((ord_add_one_le hβγ).trans hγ)).hom ≫
      F.map (D.functor.map (homOfLE hβγ :
        (⟨β, (ord_le_add_one β).trans ((ord_add_one_le hβγ).trans hγ)⟩ : Set.Iic α) ⟶
          ⟨γ, (ord_le_add_one γ).trans hγ⟩)) := by
  rcases hβγ.eq_or_lt with rfl | hlt
  · simp only [homOfLE_refl, D.functor.map_id, F.map_id, Category.id_comp, Category.comp_id]
  · have hβ1γ : β + 1 ≤ γ := ord_add_one_le_of_lt hlt
    have hβ1α : β + 1 ≤ α := (ord_add_one_le hβγ).trans hγ
    have hγα : γ ≤ α := (ord_le_add_one γ).trans hγ
    have hβα : β ≤ α := (ord_le_add_one β).trans hβ1α
    have hcomp : D.functor.map (homOfLE (ord_add_one_le hβγ) :
          (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ + 1, hγ⟩) =
        D.functor.map (homOfLE hβ1γ : (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩) ≫
          D.functor.map (homOfLE (ord_le_add_one γ) : (⟨γ, hγα⟩ : Set.Iic α) ⟶ ⟨γ + 1, hγ⟩) := by
      rw [← D.functor.map_comp]; rfl
    have hcomp2 : D.functor.map (homOfLE hβγ : (⟨β, hβα⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩) =
        D.functor.map (homOfLE (ord_le_add_one β) : (⟨β, hβα⟩ : Set.Iic α) ⟶ ⟨β + 1, hβ1α⟩) ≫
          D.functor.map (homOfLE hβ1γ : (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩) := by
      rw [← D.functor.map_comp]; rfl
    have hnat := D.step.naturality (homOfLE hβ1γ : (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩)
    change D.functor.map (homOfLE hβ1γ : (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩) ≫
        D.step.app ⟨γ, hγα⟩ =
      D.step.app ⟨β + 1, hβ1α⟩ ≫
        F.map (D.functor.map (homOfLE hβ1γ : (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩)) at hnat
    calc D.functor.map (homOfLE (ord_add_one_le hβγ) :
            (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ + 1, hγ⟩) ≫ (D.isoSucc γ hγ).hom
        = D.functor.map (homOfLE hβ1γ : (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩) ≫
            D.step.app ⟨γ, hγα⟩ := by
          rw [hcomp, ← D.step_succ γ hγ, Category.assoc, Category.assoc, Iso.inv_hom_id,
            Category.comp_id]
      _ = D.step.app ⟨β + 1, hβ1α⟩ ≫
            F.map (D.functor.map (homOfLE hβ1γ : (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩)) := hnat
      _ = (D.isoSucc β hβ1α).hom ≫ F.map (D.step.app ⟨β, hβα⟩) ≫
            F.map (D.isoSucc β hβ1α).inv ≫
            F.map (D.functor.map (homOfLE hβ1γ : (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩)) := by
          have hst : D.step.app ⟨β + 1, hβ1α⟩ =
              (D.isoSucc β hβ1α).hom ≫ F.map (D.step.app ⟨β, hβα⟩) ≫
                F.map (D.isoSucc β hβ1α).inv := by
            rw [← Category.assoc, D.step_at_succ β hβ1α, Category.assoc, ← F.map_comp,
              Iso.hom_inv_id, F.map_id]
            exact (Category.comp_id _).symm
          rw [hst]; simp only [Category.assoc]
      _ = (D.isoSucc β hβ1α).hom ≫
            F.map ((D.step.app ⟨β, hβα⟩ ≫ (D.isoSucc β hβ1α).inv) ≫
              D.functor.map (homOfLE hβ1γ : (⟨β + 1, hβ1α⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩)) := by
          simp only [← F.map_comp, Category.assoc]
      _ = (D.isoSucc β hβ1α).hom ≫
            F.map (D.functor.map (homOfLE hβγ : (⟨β, hβα⟩ : Set.Iic α) ⟶ ⟨γ, hγα⟩)) := by
          rw [D.step_succ β hβ1α, ← hcomp2]

/-- Restrict an `InitChainUpTo F α` to any `β ≤ α`. -/
abbrev restrict {F : Type u ⥤ Type u} {α β : Ordinal.{u}} (D : InitChainUpTo F α) (h : β ≤ α) :
    InitChainUpTo F β where
  functor :=
    { obj := fun x ↦ D.functor.obj ⟨x.1, (Set.mem_Iic.mp x.2).trans h⟩
      map := fun f ↦ D.functor.map (homOfLE (leOfHom f))
      map_id := fun x ↦ D.functor.map_id ⟨x.1, (Set.mem_Iic.mp x.2).trans h⟩
      map_comp := fun _ _ ↦ by rw [← D.functor.map_comp]; rfl }
  isoZero := D.isoZero
  isoSucc γ hγ := D.isoSucc γ (hγ.trans h)
  step :=
    { app := fun x ↦ D.step.app ⟨x.1, (Set.mem_Iic.mp x.2).trans h⟩
      naturality := fun {x y} f ↦
        D.step.naturality (homOfLE (leOfHom f) :
          (⟨x.1, (Set.mem_Iic.mp x.2).trans h⟩ : Set.Iic α) ⟶
            ⟨y.1, (Set.mem_Iic.mp y.2).trans h⟩) }
  step_succ γ hγ := D.step_succ γ (hγ.trans h)
  step_at_succ γ hγ := D.step_at_succ γ (hγ.trans h)
  isColimit_at l hl hlim := D.isColimit_at l (hl.trans h) hlim

/-- Predicate characterizing the Lemma 3.6(2) natural transformation on an initial segment. -/
@[expose]
def IsNatTransLift {H F : Type u ⥤ Type u} {α : Ordinal.{u}} (ε : H ⟶ F)
    (D₁ : InitChainUpTo H α) (D₂ : InitChainUpTo F α) (η : D₁.functor ⟶ D₂.functor) : Prop :=
  ∀ (β : Ordinal.{u}) (h : β + 1 ≤ α),
    η.app ⟨β + 1, h⟩ ≫ (D₂.isoSucc β h).hom =
      (D₁.isoSucc β h).hom ≫ ε.app (D₁.functor.obj ⟨β, (ord_le_add_one β).trans h⟩) ≫
        F.map (η.app ⟨β, (ord_le_add_one β).trans h⟩)

/-- Uniqueness of Lemma 3.6(2) lifts on any initial segment `Set.Iic α`. -/
theorem natTransLift_unique {H F : Type u ⥤ Type u} {α : Ordinal.{u}} (ε : H ⟶ F)
    (D₁ : InitChainUpTo H α) (D₂ : InitChainUpTo F α) {η₁ η₂ : D₁.functor ⟶ D₂.functor}
    (h₁ : IsNatTransLift ε D₁ D₂ η₁) (h₂ : IsNatTransLift ε D₁ D₂ η₂) : η₁ = η₂ := by
  apply NatTrans.ext
  funext x
  obtain ⟨β, hβα⟩ := x
  induction β using Ordinal.limitRecOn with
  | zero =>
    apply (Iso.cancel_iso_hom_left D₁.isoZero.symm _ _).mp
    exact fromEmpty_eq _ _
  | add_one δ ih =>
    apply (Iso.cancel_iso_hom_right _ _ (D₂.isoSucc δ hβα)).mp
    rw [h₁ δ hβα, h₂ δ hβα, ih ((ord_le_add_one δ).trans hβα)]
  | limit l hl ih =>
    obtain ⟨hcolim⟩ := D₁.isColimit_at l hβα hl
    apply hcolim.hom_ext
    intro y
    have hy : y.1 ≤ α := (Set.mem_Iio.mp y.2).le.trans hβα
    have hnat₁ := η₁.naturality
      (homOfLE (Set.mem_Iio.mp y.2).le : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβα⟩)
    have hnat₂ := η₂.naturality
      (homOfLE (Set.mem_Iio.mp y.2).le : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβα⟩)
    change D₁.functor.map (homOfLE (Set.mem_Iio.mp y.2).le : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβα⟩) ≫
        η₁.app ⟨l, hβα⟩ =
      D₁.functor.map (homOfLE (Set.mem_Iio.mp y.2).le : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβα⟩) ≫
        η₂.app ⟨l, hβα⟩
    rw [hnat₁, hnat₂, ih y.1 (Set.mem_Iio.mp y.2) hy]

/-- Every Lemma 3.6(2) lift commutes with the `step` natural transformations. -/
theorem natTransLift_step {H F : Type u ⥤ Type u} {α : Ordinal.{u}} (ε : H ⟶ F)
    (D₁ : InitChainUpTo H α) (D₂ : InitChainUpTo F α) {η : D₁.functor ⟶ D₂.functor}
    (hη : IsNatTransLift ε D₁ D₂ η) (β : Ordinal.{u}) (hβ : β ≤ α) :
    η.app ⟨β, hβ⟩ ≫ D₂.step.app ⟨β, hβ⟩ =
      D₁.step.app ⟨β, hβ⟩ ≫ ε.app (D₁.functor.obj ⟨β, hβ⟩) ≫ F.map (η.app ⟨β, hβ⟩) := by
  induction β using Ordinal.limitRecOn with
  | zero =>
    apply (Iso.cancel_iso_hom_left D₁.isoZero.symm _ _).mp
    exact fromEmpty_eq _ _
  | add_one δ ih =>
    have hδ : δ ≤ α := (ord_le_add_one δ).trans hβ
    apply (Iso.cancel_iso_hom_right _ _ (F.mapIso (D₂.isoSucc δ hβ))).mp
    change (η.app ⟨δ + 1, hβ⟩ ≫ D₂.step.app ⟨δ + 1, hβ⟩) ≫ F.map (D₂.isoSucc δ hβ).hom =
      (D₁.step.app ⟨δ + 1, hβ⟩ ≫ ε.app (D₁.functor.obj ⟨δ + 1, hβ⟩) ≫
        F.map (η.app ⟨δ + 1, hβ⟩)) ≫ F.map (D₂.isoSucc δ hβ).hom
    have hL : (η.app ⟨δ + 1, hβ⟩ ≫ D₂.step.app ⟨δ + 1, hβ⟩) ≫ F.map (D₂.isoSucc δ hβ).hom =
        (D₁.isoSucc δ hβ).hom ≫ ε.app (D₁.functor.obj ⟨δ, hδ⟩) ≫
          F.map (D₁.step.app ⟨δ, hδ⟩ ≫ ε.app (D₁.functor.obj ⟨δ, hδ⟩) ≫ F.map (η.app ⟨δ, hδ⟩)) := by
      calc (η.app ⟨δ + 1, hβ⟩ ≫ D₂.step.app ⟨δ + 1, hβ⟩) ≫ F.map (D₂.isoSucc δ hβ).hom
          = (η.app ⟨δ + 1, hβ⟩ ≫ (D₂.isoSucc δ hβ).hom) ≫ F.map (D₂.step.app ⟨δ, hδ⟩) := by
            rw [Category.assoc, ← D₂.step_at_succ δ hβ, Category.assoc]
        _ = (D₁.isoSucc δ hβ).hom ≫ ε.app (D₁.functor.obj ⟨δ, hδ⟩) ≫
              F.map (η.app ⟨δ, hδ⟩ ≫ D₂.step.app ⟨δ, hδ⟩) := by
            rw [hη δ hβ, Category.assoc, Category.assoc, ← F.map_comp]
        _ = (D₁.isoSucc δ hβ).hom ≫ ε.app (D₁.functor.obj ⟨δ, hδ⟩) ≫
              F.map (D₁.step.app ⟨δ, hδ⟩ ≫ ε.app (D₁.functor.obj ⟨δ, hδ⟩) ≫
                F.map (η.app ⟨δ, hδ⟩)) := by
            rw [ih hδ]
    have hR : (D₁.step.app ⟨δ + 1, hβ⟩ ≫ ε.app (D₁.functor.obj ⟨δ + 1, hβ⟩) ≫
          F.map (η.app ⟨δ + 1, hβ⟩)) ≫ F.map (D₂.isoSucc δ hβ).hom =
        (D₁.isoSucc δ hβ).hom ≫ ε.app (D₁.functor.obj ⟨δ, hδ⟩) ≫
          F.map (D₁.step.app ⟨δ, hδ⟩ ≫ ε.app (D₁.functor.obj ⟨δ, hδ⟩) ≫ F.map (η.app ⟨δ, hδ⟩)) := by
      calc (D₁.step.app ⟨δ + 1, hβ⟩ ≫ ε.app (D₁.functor.obj ⟨δ + 1, hβ⟩) ≫
              F.map (η.app ⟨δ + 1, hβ⟩)) ≫ F.map (D₂.isoSucc δ hβ).hom
          = D₁.step.app ⟨δ + 1, hβ⟩ ≫ ε.app (D₁.functor.obj ⟨δ + 1, hβ⟩) ≫
              F.map (η.app ⟨δ + 1, hβ⟩ ≫ (D₂.isoSucc δ hβ).hom) := by
            rw [Category.assoc, Category.assoc, ← F.map_comp]
        _ = D₁.step.app ⟨δ + 1, hβ⟩ ≫
              (ε.app (D₁.functor.obj ⟨δ + 1, hβ⟩) ≫ F.map (D₁.isoSucc δ hβ).hom) ≫
              F.map (ε.app (D₁.functor.obj ⟨δ, hδ⟩) ≫ F.map (η.app ⟨δ, hδ⟩)) := by
            rw [hη δ hβ, F.map_comp, Category.assoc]
        _ = (D₁.step.app ⟨δ + 1, hβ⟩ ≫ H.map (D₁.isoSucc δ hβ).hom) ≫
              ε.app (H.obj (D₁.functor.obj ⟨δ, hδ⟩)) ≫
              F.map (ε.app (D₁.functor.obj ⟨δ, hδ⟩) ≫ F.map (η.app ⟨δ, hδ⟩)) := by
            rw [← ε.naturality (D₁.isoSucc δ hβ).hom]; simp only [Category.assoc]
        _ = (D₁.isoSucc δ hβ).hom ≫
              (H.map (D₁.step.app ⟨δ, hδ⟩) ≫ ε.app (H.obj (D₁.functor.obj ⟨δ, hδ⟩))) ≫
              F.map (ε.app (D₁.functor.obj ⟨δ, hδ⟩) ≫ F.map (η.app ⟨δ, hδ⟩)) := by
            rw [← D₁.step_at_succ δ hβ, Category.assoc, Category.assoc]
        _ = (D₁.isoSucc δ hβ).hom ≫ ε.app (D₁.functor.obj ⟨δ, hδ⟩) ≫
              F.map (D₁.step.app ⟨δ, hδ⟩ ≫ ε.app (D₁.functor.obj ⟨δ, hδ⟩) ≫
                F.map (η.app ⟨δ, hδ⟩)) := by
            have hnatε : H.map (D₁.step.app ⟨δ, hδ⟩) ≫ ε.app (H.obj (D₁.functor.obj ⟨δ, hδ⟩)) =
                ε.app (D₁.functor.obj ⟨δ, hδ⟩) ≫ F.map (D₁.step.app ⟨δ, hδ⟩) :=
              ε.naturality (D₁.step.app ⟨δ, hδ⟩)
            rw [hnatε, Category.assoc, ← F.map_comp]
    exact hL.trans hR.symm
  | limit l hl ih =>
    obtain ⟨hcolim⟩ := D₁.isColimit_at l hβ hl
    apply hcolim.hom_ext
    intro y
    have hy : y.1 ≤ α := (Set.mem_Iio.mp y.2).le.trans hβ
    have hyl : y.1 ≤ l := (Set.mem_Iio.mp y.2).le
    change D₁.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩) ≫
        (η.app ⟨l, hβ⟩ ≫ D₂.step.app ⟨l, hβ⟩) =
      D₁.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩) ≫
        (D₁.step.app ⟨l, hβ⟩ ≫ ε.app (D₁.functor.obj ⟨l, hβ⟩) ≫ F.map (η.app ⟨l, hβ⟩))
    have hnat1 := D₁.step.naturality (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩)
    change D₁.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩) ≫
        D₁.step.app ⟨l, hβ⟩ =
      D₁.step.app ⟨y.1, hy⟩ ≫
        H.map (D₁.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩)) at hnat1
    have hnat2 := D₂.step.naturality (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩)
    change D₂.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩) ≫
        D₂.step.app ⟨l, hβ⟩ =
      D₂.step.app ⟨y.1, hy⟩ ≫
        F.map (D₂.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩)) at hnat2
    have hnatη := η.naturality (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩)
    calc D₁.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩) ≫
            (η.app ⟨l, hβ⟩ ≫ D₂.step.app ⟨l, hβ⟩)
        = (η.app ⟨y.1, hy⟩ ≫ D₂.step.app ⟨y.1, hy⟩) ≫
            F.map (D₂.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩)) := by
          rw [← Category.assoc, hnatη, Category.assoc, hnat2, Category.assoc]
      _ = D₁.step.app ⟨y.1, hy⟩ ≫ ε.app (D₁.functor.obj ⟨y.1, hy⟩) ≫
            F.map (η.app ⟨y.1, hy⟩ ≫
              D₂.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩)) := by
          rw [ih y.1 (Set.mem_Iio.mp y.2) hy, Category.assoc, Category.assoc, ← F.map_comp]
      _ = D₁.step.app ⟨y.1, hy⟩ ≫
            (ε.app (D₁.functor.obj ⟨y.1, hy⟩) ≫
              F.map (D₁.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩))) ≫
            F.map (η.app ⟨l, hβ⟩) := by
          rw [← hnatη, F.map_comp, Category.assoc]
      _ = D₁.functor.map (homOfLE hyl : (⟨y.1, hy⟩ : Set.Iic α) ⟶ ⟨l, hβ⟩) ≫
            (D₁.step.app ⟨l, hβ⟩ ≫ ε.app (D₁.functor.obj ⟨l, hβ⟩) ≫ F.map (η.app ⟨l, hβ⟩)) := by
          rw [← ε.naturality, ← Category.assoc (D₁.step.app _),
            ← Category.assoc (D₁.step.app _), ← hnat1]
          simp only [Category.assoc]

/-- Existence of the Lemma 3.6(2) lift on any initial segment `Set.Iic α`. -/
noncomputable def natTransLift {H F : Type u ⥤ Type u} {α : Ordinal.{u}} (ε : H ⟶ F)
    (D₁ : InitChainUpTo H α) (D₂ : InitChainUpTo F α) :
    { η : D₁.functor ⟶ D₂.functor // IsNatTransLift ε D₁ D₂ η } := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    refine ⟨{
      app := fun x ↦
        have hx : x.1 = 0 := le_antisymm x.2 (OrderBot.bot_le _)
        (D₁.functor.mapIso (eqToIso (Subtype.ext hx))).hom ≫
          D₁.isoZero.hom ≫ D₂.isoZero.inv ≫
          (D₂.functor.mapIso (eqToIso (Subtype.ext hx))).inv
      naturality := fun {x y} _ ↦ by
        have hx : x.1 = 0 := le_antisymm x.2 (OrderBot.bot_le _)
        have hy : y.1 = 0 := le_antisymm y.2 (OrderBot.bot_le _)
        cases x; cases y; subst hx hy
        simp only [eqToIso_refl, Functor.mapIso_refl, Iso.refl_hom, Iso.refl_inv,
          Category.id_comp, Category.comp_id]
        apply (Iso.cancel_iso_hom_left D₁.isoZero.symm _ _).mp
        exact fromEmpty_eq _ _ }, fun β h ↦ absurd h (ord_not_add_one_le_zero β)⟩
  | add_one γ ih =>
    have hγ : γ ≤ γ + 1 := ord_le_add_one γ
    obtain ⟨η₀, hη₀⟩ := ih (D₁.restrict hγ) (D₂.restrict hγ)
    let ηTop : D₁.top ⟶ D₂.top :=
      (D₁.isoSucc γ (le_refl _)).hom ≫ ε.app (D₁.functor.obj ⟨γ, hγ⟩) ≫
        F.map (η₀.app ⟨γ, memIicSelfInit⟩) ≫ (D₂.isoSucc γ (le_refl _)).inv
    let appFn : ∀ x : Set.Iic (γ + 1), D₁.functor.obj x ⟶ D₂.functor.obj x := fun x ↦
      if hx : x.1 ≤ γ then
        η₀.app ⟨x.1, hx⟩
      else
        have hEq : x.1 = γ + 1 := le_antisymm x.2 (by
          by_contra hlt
          exact hx (ord_le_of_lt_add_one (lt_of_not_ge hlt)))
        (D₁.functor.mapIso (eqToIso (Subtype.ext hEq))).hom ≫
          ηTop ≫ (D₂.functor.mapIso (eqToIso (Subtype.ext hEq))).inv
    have hstep : D₁.functor.map (homOfLE hγ) ≫ ηTop =
        η₀.app ⟨γ, memIicSelfInit⟩ ≫ D₂.functor.map (homOfLE hγ) := by
      have hst : η₀.app ⟨γ, memIicSelfInit⟩ ≫ D₂.step.app ⟨γ, hγ⟩ =
          D₁.step.app ⟨γ, hγ⟩ ≫ ε.app (D₁.functor.obj ⟨γ, hγ⟩) ≫
            F.map (η₀.app ⟨γ, memIicSelfInit⟩) :=
        natTransLift_step ε (D₁.restrict hγ) (D₂.restrict hγ) hη₀ γ (le_refl γ)
      have h1 := D₁.step_succ γ (le_refl (γ + 1))
      change D₁.step.app ⟨γ, hγ⟩ ≫ (D₁.isoSucc γ (le_refl _)).inv =
        D₁.functor.map (homOfLE hγ) at h1
      have h2 := D₂.step_succ γ (le_refl (γ + 1))
      change D₂.step.app ⟨γ, hγ⟩ ≫ (D₂.isoSucc γ (le_refl _)).inv =
        D₂.functor.map (homOfLE hγ) at h2
      calc D₁.functor.map (homOfLE hγ) ≫ ηTop
          = D₁.step.app ⟨γ, hγ⟩ ≫ ((D₁.isoSucc γ (le_refl _)).inv ≫
              (D₁.isoSucc γ (le_refl _)).hom) ≫ ε.app (D₁.functor.obj ⟨γ, hγ⟩) ≫
              F.map (η₀.app ⟨γ, memIicSelfInit⟩) ≫ (D₂.isoSucc γ (le_refl _)).inv := by
            rw [← h1]; dsimp only [ηTop]; simp only [Category.assoc]
        _ = (D₁.step.app ⟨γ, hγ⟩ ≫ ε.app (D₁.functor.obj ⟨γ, hγ⟩) ≫
              F.map (η₀.app ⟨γ, memIicSelfInit⟩)) ≫ (D₂.isoSucc γ (le_refl _)).inv := by
            rw [Iso.inv_hom_id, Category.id_comp]; simp only [Category.assoc]
        _ = η₀.app ⟨γ, memIicSelfInit⟩ ≫ D₂.step.app ⟨γ, hγ⟩ ≫ (D₂.isoSucc γ (le_refl _)).inv := by
            rw [← hst, Category.assoc]
        _ = η₀.app ⟨γ, memIicSelfInit⟩ ≫ D₂.functor.map (homOfLE hγ) := by rw [h2]
    refine ⟨{
      app := appFn
      naturality := fun {x y} f ↦ by
        have hle : x.1 ≤ y.1 := leOfHom f
        by_cases hy : y.1 ≤ γ
        · have hx : x.1 ≤ γ := hle.trans hy
          change D₁.functor.map f ≫ appFn y = appFn x ≫ D₂.functor.map f
          dsimp only [appFn]; split_ifs
          exact η₀.naturality (homOfLE hle : (⟨x.1, hx⟩ : Set.Iic γ) ⟶ ⟨y.1, hy⟩)
        · have hyEq : y.1 = γ + 1 := le_antisymm y.2 (by
            by_contra hlt
            exact hy (ord_le_of_lt_add_one (lt_of_not_ge hlt)))
          cases y with | mk yv hyle =>
          dsimp only at hy hyEq
          obtain rfl : yv = γ + 1 := hyEq
          by_cases hx : x.1 ≤ γ
          · change D₁.functor.map f ≫ appFn ⟨γ + 1, hyle⟩ = appFn x ≫ D₂.functor.map f
            dsimp only [appFn]; split_ifs
            simp only [eqToIso_refl, Functor.mapIso_refl, Iso.refl_hom, Iso.refl_inv,
              Category.id_comp, Category.comp_id]
            have hf1 : D₁.functor.map f =
                (D₁.restrict hγ).functor.map
                    (homOfLE hx : (⟨x.1, hx⟩ : Set.Iic γ) ⟶ ⟨γ, memIicSelfInit⟩) ≫
                  D₁.functor.map (homOfLE hγ) := by
              change D₁.functor.map f = D₁.functor.map _ ≫ D₁.functor.map _
              rw [← D₁.functor.map_comp]; rfl
            have hf2 : D₂.functor.map f =
                (D₂.restrict hγ).functor.map
                    (homOfLE hx : (⟨x.1, hx⟩ : Set.Iic γ) ⟶ ⟨γ, memIicSelfInit⟩) ≫
                  D₂.functor.map (homOfLE hγ) := by
              change D₂.functor.map f = D₂.functor.map _ ≫ D₂.functor.map _
              rw [← D₂.functor.map_comp]; rfl
            rw [hf1, hf2, Category.assoc, hstep, ← Category.assoc,
              η₀.naturality (homOfLE hx : (⟨x.1, hx⟩ : Set.Iic γ) ⟶ ⟨γ, memIicSelfInit⟩),
              Category.assoc]
          · have hxEq : x.1 = γ + 1 := le_antisymm x.2 (by
              by_contra hlt
              exact hx (ord_le_of_lt_add_one (lt_of_not_ge hlt)))
            cases x with | mk xv hxle =>
            dsimp only at hx hxEq
            obtain rfl : xv = γ + 1 := hxEq
            have hf : f = 𝟙 _ := Subsingleton.elim _ _
            rw [hf, D₁.functor.map_id, D₂.functor.map_id, Category.id_comp, Category.comp_id] },
      fun β hβ ↦ by
        have hβγ : β ≤ γ := ord_le_of_lt_add_one (ord_lt_of_add_one_le hβ)
        by_cases hβ1 : β + 1 ≤ γ
        · change appFn ⟨β + 1, hβ⟩ ≫ (D₂.isoSucc β hβ).hom =
            (D₁.isoSucc β hβ).hom ≫ ε.app _ ≫ F.map (appFn ⟨β, (ord_le_add_one β).trans hβ⟩)
          dsimp only [appFn]; split_ifs
          exact hη₀ β hβ1
        · have hEq : β = γ := le_antisymm hβγ (by
            by_contra hlt
            exact hβ1 (ord_add_one_le_of_lt (lt_of_not_ge hlt)))
          subst β
          change appFn ⟨γ + 1, hβ⟩ ≫ (D₂.isoSucc γ hβ).hom =
            (D₁.isoSucc γ hβ).hom ≫ ε.app _ ≫ F.map (appFn ⟨γ, (ord_le_add_one γ).trans hβ⟩)
          dsimp only [appFn]; split_ifs
          simp only [eqToIso_refl, Functor.mapIso_refl, Iso.refl_hom, Iso.refl_inv,
            Category.id_comp, Category.comp_id, ηTop, Category.assoc, Iso.inv_hom_id]⟩
  | limit l hl ih =>
    let seg : ∀ β (hβ : β < l),
        { η : (D₁.restrict hβ.le).functor ⟶ (D₂.restrict hβ.le).functor //
          IsNatTransLift ε (D₁.restrict hβ.le) (D₂.restrict hβ.le) η } :=
      fun β hβ ↦ ih β hβ (D₁.restrict hβ.le) (D₂.restrict hβ.le)
    have hcompat : ∀ {β₁ β₂ : Ordinal.{u}} (h1 : β₁ < l) (h2 : β₂ < l) (hle : β₁ ≤ β₂),
        (seg β₁ h1).1.app ⟨β₁, memIicSelfInit⟩ = (seg β₂ h2).1.app ⟨β₁, hle⟩ := by
      intro β₁ β₂ h1 h2 hle
      let rη : (D₁.restrict h1.le).functor ⟶ (D₂.restrict h1.le).functor :=
        { app := fun x ↦ (seg β₂ h2).1.app ⟨x.1, (Set.mem_Iic.mp x.2).trans hle⟩
          naturality := fun {x y} f ↦
            (seg β₂ h2).1.naturality (homOfLE (leOfHom f) :
              (⟨x.1, (Set.mem_Iic.mp x.2).trans hle⟩ : Set.Iic β₂) ⟶
                ⟨y.1, (Set.mem_Iic.mp y.2).trans hle⟩) }
      have hr : IsNatTransLift ε (D₁.restrict h1.le) (D₂.restrict h1.le) rη :=
        fun γ hγ ↦ (seg β₂ h2).2 γ (hγ.trans hle)
      have heq := natTransLift_unique ε (D₁.restrict h1.le) (D₂.restrict h1.le) (seg β₁ h1).2 hr
      exact congrArg (fun τ : (D₁.restrict h1.le).functor ⟶ (D₂.restrict h1.le).functor ↦
        τ.app ⟨β₁, memIicSelfInit⟩) heq
    let hcolim := Classical.choice (D₁.isColimit_at l (le_refl l) hl)
    let cTop : Cocone (restrictIio D₁.functor (le_refl l)) :=
      { pt := D₂.top
        ι :=
          { app := fun x ↦
              (seg x.1 (Set.mem_Iio.mp x.2)).1.app ⟨x.1, memIicSelfInit⟩ ≫
                D₂.functor.map (homOfLE (Set.mem_Iio.mp x.2).le :
                  (⟨x.1, (Set.mem_Iio.mp x.2).le⟩ : Set.Iic l) ⟶ ⟨l, memIicSelfInit⟩)
            naturality := fun {x y} f ↦ by
              have hle : x.1 ≤ y.1 := leOfHom f
              have hx : x.1 < l := Set.mem_Iio.mp x.2
              have hy : y.1 < l := Set.mem_Iio.mp y.2
              change D₁.functor.map (homOfLE hle :
                    (⟨x.1, hx.le⟩ : Set.Iic l) ⟶ ⟨y.1, hy.le⟩) ≫
                  ((seg y.1 hy).1.app ⟨y.1, memIicSelfInit⟩ ≫
                    D₂.functor.map (homOfLE hy.le :
                      (⟨y.1, hy.le⟩ : Set.Iic l) ⟶ ⟨l, memIicSelfInit⟩)) =
                ((seg x.1 hx).1.app ⟨x.1, memIicSelfInit⟩ ≫
                  D₂.functor.map (homOfLE hx.le :
                    (⟨x.1, hx.le⟩ : Set.Iic l) ⟶ ⟨l, memIicSelfInit⟩)) ≫ 𝟙 _
              have hnaty := (seg y.1 hy).1.naturality
                (homOfLE hle : (⟨x.1, hle⟩ : Set.Iic y.1) ⟶ ⟨y.1, memIicSelfInit⟩)
              change D₁.functor.map (homOfLE hle :
                    (⟨x.1, hx.le⟩ : Set.Iic l) ⟶ ⟨y.1, hy.le⟩) ≫
                  (seg y.1 hy).1.app ⟨y.1, memIicSelfInit⟩ =
                (seg y.1 hy).1.app ⟨x.1, hle⟩ ≫
                  D₂.functor.map (homOfLE hle :
                    (⟨x.1, hx.le⟩ : Set.Iic l) ⟶ ⟨y.1, hy.le⟩) at hnaty
              rw [Category.comp_id, ← Category.assoc, hnaty, Category.assoc,
                ← hcompat hx hy hle, ← D₂.functor.map_comp]; rfl } }
    let ηTop : D₁.top ⟶ D₂.top := hcolim.desc cTop
    let appFn : ∀ x : Set.Iic l, D₁.functor.obj x ⟶ D₂.functor.obj x := fun x ↦
      if hx : x.1 < l then
        (seg x.1 hx).1.app ⟨x.1, memIicSelfInit⟩
      else
        have hEq : x.1 = l := le_antisymm x.2 (le_of_not_gt hx)
        (D₁.functor.mapIso (eqToIso (Subtype.ext hEq))).hom ≫
          ηTop ≫ (D₂.functor.mapIso (eqToIso (Subtype.ext hEq))).inv
    refine ⟨{
      app := appFn
      naturality := fun {x y} f ↦ by
        have hle : x.1 ≤ y.1 := leOfHom f
        by_cases hy : y.1 < l
        · have hx : x.1 < l := lt_of_le_of_lt hle hy
          change D₁.functor.map f ≫ appFn y = appFn x ≫ D₂.functor.map f
          dsimp only [appFn]; split_ifs
          rw [hcompat hx hy hle]
          exact (seg y.1 hy).1.naturality
            (homOfLE hle : (⟨x.1, hle⟩ : Set.Iic y.1) ⟶ ⟨y.1, memIicSelfInit⟩)
        · have hyEq : y.1 = l := le_antisymm y.2 (le_of_not_gt hy)
          cases y with | mk yv hyle =>
          dsimp only at hy hyEq
          subst yv
          by_cases hx : x.1 < l
          · change D₁.functor.map f ≫ appFn ⟨l, hyle⟩ = appFn x ≫ D₂.functor.map f
            dsimp only [appFn]; split_ifs
            simp only [eqToIso_refl, Functor.mapIso_refl, Iso.refl_hom, Iso.refl_inv,
              Category.id_comp, Category.comp_id]
            exact hcolim.fac cTop ⟨x.1, hx⟩
          · have hxEq : x.1 = l := le_antisymm x.2 (le_of_not_gt hx)
            cases x with | mk xv hxle =>
            dsimp only at hx hxEq
            subst xv
            have hf : f = 𝟙 _ := Subsingleton.elim _ _
            rw [hf, D₁.functor.map_id, D₂.functor.map_id, Category.id_comp, Category.comp_id] },
      fun β hβ ↦ by
        have hβ1 : β + 1 < l := ord_add_one_lt_of_le_limit hl hβ
        have hβl : β < l := lt_trans (ord_lt_add_one β) hβ1
        change appFn ⟨β + 1, hβ⟩ ≫ (D₂.isoSucc β hβ).hom =
          (D₁.isoSucc β hβ).hom ≫ ε.app _ ≫ F.map (appFn ⟨β, (ord_le_add_one β).trans hβ⟩)
        dsimp only [appFn]; split_ifs
        rw [hcompat hβl hβ1 (ord_le_add_one β)]
        exact (seg (β + 1) hβ1).2 β (le_refl _)⟩

/-- Unique isomorphism between any two `InitChainUpTo F α` chains. -/
@[expose]
noncomputable def uniqueIso {F : Type u ⥤ Type u} {α : Ordinal.{u}}
    (D₁ D₂ : InitChainUpTo F α) : D₁.functor ≅ D₂.functor where
  hom := (natTransLift (𝟙 F) D₁ D₂).1
  inv := (natTransLift (𝟙 F) D₂ D₁).1
  hom_inv_id := by
    apply natTransLift_unique (𝟙 F) D₁ D₁
    · intro β h
      simp only [NatTrans.comp_app, Category.assoc]
      rw [(natTransLift (𝟙 F) D₂ D₁).2 β h]
      simp only [NatTrans.id_app, Category.id_comp, ← Category.assoc]
      rw [(natTransLift (𝟙 F) D₁ D₂).2 β h]
      simp only [NatTrans.id_app, Category.id_comp, Category.assoc, ← F.map_comp]
    · intro β h
      simp only [NatTrans.id_app, Category.id_comp, F.map_id, Category.comp_id]
  inv_hom_id := by
    apply natTransLift_unique (𝟙 F) D₂ D₂
    · intro β h
      simp only [NatTrans.comp_app, Category.assoc]
      rw [(natTransLift (𝟙 F) D₁ D₂).2 β h]
      simp only [NatTrans.id_app, Category.id_comp, ← Category.assoc]
      rw [(natTransLift (𝟙 F) D₂ D₁).2 β h]
      simp only [NatTrans.id_app, Category.id_comp, Category.assoc, ← F.map_comp]
    · intro β h
      simp only [NatTrans.id_app, Category.id_comp, F.map_id, Category.comp_id]

theorem uniqueIso_refl {F : Type u ⥤ Type u} {α : Ordinal.{u}} (D : InitChainUpTo F α) :
    (uniqueIso D D).hom = 𝟙 D.functor := by
  apply natTransLift_unique (𝟙 F) D D (natTransLift (𝟙 F) D D).2
  intro β h
  simp only [NatTrans.id_app, Category.id_comp, F.map_id, Category.comp_id]

theorem uniqueIso_trans {F : Type u ⥤ Type u} {α : Ordinal.{u}}
    (D₁ D₂ D₃ : InitChainUpTo F α) :
    (uniqueIso D₁ D₂).hom ≫ (uniqueIso D₂ D₃).hom = (uniqueIso D₁ D₃).hom := by
  apply natTransLift_unique (𝟙 F) D₁ D₃ _ (natTransLift (𝟙 F) D₁ D₃).2
  intro β h
  simp only [NatTrans.comp_app, Category.assoc, uniqueIso]
  rw [(natTransLift (𝟙 F) D₂ D₃).2 β h]
  simp only [NatTrans.id_app, Category.id_comp, ← Category.assoc]
  rw [(natTransLift (𝟙 F) D₁ D₂).2 β h]
  simp only [NatTrans.id_app, Category.id_comp, Category.assoc, ← F.map_comp]

theorem uniqueIso_restrict_refl {F : Type u ⥤ Type u} {α : Ordinal.{u}}
    (D : InitChainUpTo F α) (β : Ordinal.{u}) (hβ : β ≤ α) :
    (uniqueIso (D.restrict (le_refl α)) D).hom.app ⟨β, hβ⟩ =
      𝟙 (D.functor.obj ⟨β, hβ⟩) := by
  let idNat : (D.restrict (le_refl α)).functor ⟶ D.functor :=
    { app := fun x ↦ match x with
        | ⟨γ, hγ⟩ => 𝟙 (D.functor.obj ⟨γ, hγ⟩)
      naturality := fun {x y} f ↦ by
        cases x; cases y
        change D.functor.map f ≫ 𝟙 _ = 𝟙 _ ≫ D.functor.map f
        rw [Category.comp_id, Category.id_comp] }
  have hid : IsNatTransLift (𝟙 F) (D.restrict (le_refl α)) D idNat := by
    intro γ hγ
    change 𝟙 _ ≫ (D.isoSucc γ hγ).hom = (D.isoSucc γ hγ).hom ≫ 𝟙 _ ≫ F.map (𝟙 _)
    rw [F.map_id, Category.id_comp, Category.id_comp, Category.comp_id]
  have heq := natTransLift_unique (𝟙 F) (D.restrict (le_refl α)) D
    (natTransLift (𝟙 F) (D.restrict (le_refl α)) D).2 hid
  exact congrArg (fun τ : (D.restrict (le_refl α)).functor ⟶ D.functor ↦ τ.app ⟨β, hβ⟩) heq

theorem uniqueIso_restrict {F : Type u ⥤ Type u} {α β : Ordinal.{u}}
    (D₁ D₂ : InitChainUpTo F α) (h : β ≤ α) (γ : Ordinal.{u}) (hγ : γ ≤ β) :
    (uniqueIso (D₁.restrict h) (D₂.restrict h)).hom.app ⟨γ, hγ⟩ =
      (uniqueIso D₁ D₂).hom.app ⟨γ, hγ.trans h⟩ := by
  let rη : (D₁.restrict h).functor ⟶ (D₂.restrict h).functor :=
    { app := fun x ↦ (uniqueIso D₁ D₂).hom.app ⟨x.1, (Set.mem_Iic.mp x.2).trans h⟩
      naturality := fun {x y} f ↦
        (uniqueIso D₁ D₂).hom.naturality (homOfLE (leOfHom f) :
          (⟨x.1, (Set.mem_Iic.mp x.2).trans h⟩ : Set.Iic α) ⟶
            ⟨y.1, (Set.mem_Iic.mp y.2).trans h⟩) }
  have hr : IsNatTransLift (𝟙 F) (D₁.restrict h) (D₂.restrict h) rη :=
    fun δ hδ ↦ (natTransLift (𝟙 F) D₁ D₂).2 δ (hδ.trans h)
  have heq := natTransLift_unique (𝟙 F) (D₁.restrict h) (D₂.restrict h)
    (natTransLift (𝟙 F) (D₁.restrict h) (D₂.restrict h)).2 hr
  exact congrArg (fun τ : (D₁.restrict h).functor ⟶ (D₂.restrict h).functor ↦ τ.app ⟨γ, hγ⟩) heq

theorem uniqueIso_step {F : Type u ⥤ Type u} {α : Ordinal.{u}}
    (D₁ D₂ : InitChainUpTo F α) (β : Ordinal.{u}) (hβ : β ≤ α) :
    (uniqueIso D₁ D₂).hom.app ⟨β, hβ⟩ ≫ D₂.step.app ⟨β, hβ⟩ =
      D₁.step.app ⟨β, hβ⟩ ≫ F.map ((uniqueIso D₁ D₂).hom.app ⟨β, hβ⟩) := by
  have h := natTransLift_step (𝟙 F) D₁ D₂ (natTransLift (𝟙 F) D₁ D₂).2 β hβ
  have h1 : (NatTrans.id F).app (D₁.functor.obj ⟨β, hβ⟩) ≫
      F.map ((uniqueIso D₁ D₂).hom.app ⟨β, hβ⟩) =
      F.map ((uniqueIso D₁ D₂).hom.app ⟨β, hβ⟩) :=
    Category.id_comp _
  exact h.trans (congrArg (D₁.step.app ⟨β, hβ⟩ ≫ ·) h1)

private lemma glue_map_comp {F : Type u ⥤ Type u} {α β γ : Ordinal.{u}}
    (Dα : InitChainUpTo F α) (Dβ : InitChainUpTo F β) (Dγ : InitChainUpTo F γ)
    (h1 : α ≤ β) (h2 : β ≤ γ) :
    (uniqueIso Dα (Dγ.restrict (h1.trans h2))).hom.app ⟨α, memIicSelfInit⟩ ≫
        Dγ.functor.map (homOfLE (h1.trans h2) :
          (⟨α, h1.trans h2⟩ : Set.Iic γ) ⟶ ⟨γ, memIicSelfInit⟩) =
      ((uniqueIso Dα (Dβ.restrict h1)).hom.app ⟨α, memIicSelfInit⟩ ≫
        Dβ.functor.map (homOfLE h1 : (⟨α, h1⟩ : Set.Iic β) ⟶ ⟨β, memIicSelfInit⟩)) ≫
      ((uniqueIso Dβ (Dγ.restrict h2)).hom.app ⟨β, memIicSelfInit⟩ ≫
        Dγ.functor.map (homOfLE h2 : (⟨β, h2⟩ : Set.Iic γ) ⟶ ⟨γ, memIicSelfInit⟩)) := by
  have hnat := (uniqueIso Dβ (Dγ.restrict h2)).hom.naturality
    (homOfLE h1 : (⟨α, h1⟩ : Set.Iic β) ⟶ ⟨β, memIicSelfInit⟩)
  change Dβ.functor.map (homOfLE h1 : (⟨α, h1⟩ : Set.Iic β) ⟶ ⟨β, memIicSelfInit⟩) ≫
      (uniqueIso Dβ (Dγ.restrict h2)).hom.app ⟨β, memIicSelfInit⟩ =
    (uniqueIso Dβ (Dγ.restrict h2)).hom.app ⟨α, h1⟩ ≫
      Dγ.functor.map (homOfLE h1 : (⟨α, h1.trans h2⟩ : Set.Iic γ) ⟶ ⟨β, h2⟩) at hnat
  have hres := uniqueIso_restrict Dβ (Dγ.restrict h2) h1 α (le_refl α)
  have htr := congrArg (fun τ : Dα.functor ⟶ ((Dγ.restrict h2).restrict h1).functor ↦
    τ.app ⟨α, memIicSelfInit⟩) (uniqueIso_trans Dα (Dβ.restrict h1) ((Dγ.restrict h2).restrict h1))
  change (uniqueIso Dα (Dβ.restrict h1)).hom.app ⟨α, memIicSelfInit⟩ ≫
      (uniqueIso (Dβ.restrict h1) ((Dγ.restrict h2).restrict h1)).hom.app ⟨α, memIicSelfInit⟩ =
    (uniqueIso Dα (Dγ.restrict (h1.trans h2))).hom.app ⟨α, memIicSelfInit⟩ at htr
  have hcomp : Dγ.functor.map (homOfLE (h1.trans h2) :
        (⟨α, h1.trans h2⟩ : Set.Iic γ) ⟶ ⟨γ, memIicSelfInit⟩) =
      Dγ.functor.map (homOfLE h1 : (⟨α, h1.trans h2⟩ : Set.Iic γ) ⟶ ⟨β, h2⟩) ≫
        Dγ.functor.map (homOfLE h2 : (⟨β, h2⟩ : Set.Iic γ) ⟶ ⟨γ, memIicSelfInit⟩) := by
    rw [← Dγ.functor.map_comp]; rfl
  rw [hcomp, ← htr, hres, Category.assoc, Category.assoc]
  rw [← Category.assoc ((uniqueIso Dβ (Dγ.restrict h2)).hom.app ⟨α, h1⟩), ← hnat]
  simp only [Category.assoc]

/-- Base case `α = 0` for `InitChainUpTo.build`. -/
private noncomputable def buildZero (F : Type u ⥤ Type u) : InitChainUpTo F 0 where
  functor :=
    { obj := fun _ ↦ PEmpty.{u + 1}
      map := fun _ ↦ 𝟙 PEmpty.{u + 1}
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  isoZero := Iso.refl PEmpty.{u + 1}
  isoSucc := fun β h ↦ absurd h (ord_not_add_one_le_zero β)
  step :=
    { app := fun _ ↦ fromEmpty (F.obj PEmpty.{u + 1})
      naturality := fun {_ _} _ ↦ fromEmpty_eq _ _ }
  step_succ := fun β h ↦ absurd h (ord_not_add_one_le_zero β)
  step_at_succ := fun β h ↦ absurd h (ord_not_add_one_le_zero β)
  isColimit_at := fun _ hl hlim ↦ absurd (le_antisymm hl (OrderBot.bot_le _) ▸ hlim)
    Ordinal.not_isSuccLimit_zero

/-- Successor step `γ ↦ γ + 1` for `InitChainUpTo.build`. -/
private noncomputable def buildSucc (F : Type u ⥤ Type u) {γ : Ordinal.{u}}
    (D : InitChainUpTo F γ) : InitChainUpTo F (γ + 1) := by
  let objFn : Set.Iic (γ + 1) → Type u := fun x ↦
    if hx : x.1 ≤ γ then D.functor.obj ⟨x.1, hx⟩ else F.obj D.top
  let mapFn : ∀ {x y : Set.Iic (γ + 1)}, (x ⟶ y) → (objFn x ⟶ objFn y) := fun {x y} f ↦
    have hle : x.1 ≤ y.1 := leOfHom f
    if hy : y.1 ≤ γ then
      have hx : x.1 ≤ γ := hle.trans hy
      (eqToIso (show objFn x = D.functor.obj ⟨x.1, hx⟩ from dite_eq_left hx)).hom ≫
        D.functor.map (homOfLE hle : (⟨x.1, hx⟩ : Set.Iic γ) ⟶ ⟨y.1, hy⟩) ≫
        (eqToIso (show objFn y = D.functor.obj ⟨y.1, hy⟩ from dite_eq_left hy)).inv
    else if hx : x.1 ≤ γ then
      (eqToIso (show objFn x = D.functor.obj ⟨x.1, hx⟩ from dite_eq_left hx)).hom ≫
        D.functor.map (homOfLE hx : (⟨x.1, hx⟩ : Set.Iic γ) ⟶ ⟨γ, memIicSelfInit⟩) ≫
        D.step.app ⟨γ, memIicSelfInit⟩ ≫
        (eqToIso (show objFn y = F.obj D.top from dite_eq_right hy)).inv
    else
      (eqToIso (show objFn x = F.obj D.top from dite_eq_right hx)).hom ≫
        (eqToIso (show objFn y = F.obj D.top from dite_eq_right hy)).inv
  let stepFn : ∀ x : Set.Iic (γ + 1), objFn x ⟶ F.obj (objFn x) := fun x ↦
    if hx : x.1 ≤ γ then
      (eqToIso (show objFn x = D.functor.obj ⟨x.1, hx⟩ from dite_eq_left hx)).hom ≫
        D.step.app ⟨x.1, hx⟩ ≫
        (F.mapIso (eqToIso (show objFn x = D.functor.obj ⟨x.1, hx⟩ from dite_eq_left hx))).inv
    else
      (eqToIso (show objFn x = F.obj D.top from dite_eq_right hx)).hom ≫
        F.map (D.step.app ⟨γ, memIicSelfInit⟩) ≫
        (F.mapIso (eqToIso (show objFn x = F.obj D.top from dite_eq_right hx))).inv
  let G : Set.Iic (γ + 1) ⥤ Type u :=
    { obj := objFn
      map := mapFn
      map_id := fun x ↦ by
        by_cases hx : x.1 ≤ γ
        · simp only [mapFn, dite_eq_left hx, homOfLE_refl, D.functor.map_id,
            Category.id_comp, Iso.hom_inv_id]
        · simp only [mapFn, dite_eq_right hx, Iso.hom_inv_id]
      map_comp := fun {x y z} f g ↦ by
        have h1 : x.1 ≤ y.1 := leOfHom f
        have h2 : y.1 ≤ z.1 := leOfHom g
        by_cases hz : z.1 ≤ γ
        · have hy : y.1 ≤ γ := h2.trans hz
          have hx : x.1 ≤ γ := h1.trans hy
          simp only [mapFn, dite_eq_left hz, dite_eq_left hy, Category.assoc, Iso.inv_hom_id_assoc]
          rw [← Category.assoc (D.functor.map _), ← D.functor.map_comp]; rfl
        · by_cases hy : y.1 ≤ γ
          · have hx : x.1 ≤ γ := h1.trans hy
            simp only [mapFn, dite_eq_right hz, dite_eq_left hy, dite_eq_left hx,
              Category.assoc, Iso.inv_hom_id_assoc]
            have hcomp : D.functor.map (homOfLE h1 : (⟨x.1, hx⟩ : Set.Iic γ) ⟶ ⟨y.1, hy⟩) ≫
                D.functor.map (homOfLE hy : (⟨y.1, hy⟩ : Set.Iic γ) ⟶ ⟨γ, memIicSelfInit⟩) =
                D.functor.map (homOfLE hx : (⟨x.1, hx⟩ : Set.Iic γ) ⟶ ⟨γ, memIicSelfInit⟩) := by
              rw [← D.functor.map_comp]; rfl
            rw [← Category.assoc (D.functor.map (homOfLE h1 :
              (⟨x.1, hx⟩ : Set.Iic γ) ⟶ ⟨y.1, hy⟩)), hcomp]
          · by_cases hx : x.1 ≤ γ
            · simp only [mapFn, dite_eq_right hz, dite_eq_right hy, dite_eq_left hx,
                Category.assoc, Iso.inv_hom_id_assoc]
            · simp only [mapFn, dite_eq_right hz, dite_eq_right hy, dite_eq_right hx,
                Category.assoc, Iso.inv_hom_id_assoc] }
  exact
    { functor := G
      isoZero :=
        eqToIso (show objFn ⟨0, OrderBot.bot_le (γ + 1)⟩ =
            D.functor.obj ⟨0, OrderBot.bot_le γ⟩ from dite_eq_left (OrderBot.bot_le γ)) ≪≫
          D.isoZero
      isoSucc := fun β hβ ↦
        have hβγ : β ≤ γ := ord_le_of_lt_add_one (ord_lt_of_add_one_le hβ)
        if hβ1 : β + 1 ≤ γ then
          eqToIso (show objFn ⟨β + 1, hβ⟩ = D.functor.obj ⟨β + 1, hβ1⟩ from
              dite_eq_left hβ1) ≪≫ D.isoSucc β hβ1 ≪≫
            (F.mapIso (eqToIso (show objFn ⟨β, (ord_le_add_one β).trans hβ⟩ =
              D.functor.obj ⟨β, hβγ⟩ from dite_eq_left hβγ))).symm
        else
          have hEq : β = γ := le_antisymm hβγ (by
            by_contra hlt
            exact hβ1 (ord_add_one_le_of_lt (lt_of_not_ge hlt)))
          eqToIso (show objFn ⟨β + 1, hβ⟩ = F.obj D.top from dite_eq_right hβ1) ≪≫
            F.mapIso (D.functor.mapIso (eqToIso (by subst hEq; rfl))) ≪≫
            (F.mapIso (eqToIso (show objFn ⟨β, (ord_le_add_one β).trans hβ⟩ =
              D.functor.obj ⟨β, hβγ⟩ from dite_eq_left hβγ))).symm
      step :=
        { app := stepFn
          naturality := fun {x y} f ↦ by
            have hle : x.1 ≤ y.1 := leOfHom f
            by_cases hy : y.1 ≤ γ
            · have hx : x.1 ≤ γ := hle.trans hy
              change mapFn f ≫ stepFn y = stepFn x ≫ F.map (mapFn f)
              simp only [mapFn, stepFn, dite_eq_left hy, dite_eq_left hx, F.map_comp,
                Functor.mapIso_inv, Category.assoc, Iso.inv_hom_id_assoc]
              rw [← Category.assoc (F.map (eqToIso (dite_eq_left hx)).inv),
                init_map_eqToIso_inv_hom, Category.id_comp]
              have hnat := D.step.naturality (homOfLE hle : (⟨x.1, hx⟩ : Set.Iic γ) ⟶ ⟨y.1, hy⟩)
              change D.functor.map _ ≫ D.step.app _ = D.step.app _ ≫ F.map (D.functor.map _) at hnat
              rw [← Category.assoc (D.functor.map _), hnat, Category.assoc]
            · by_cases hx : x.1 ≤ γ
              · change mapFn f ≫ stepFn y = stepFn x ≫ F.map (mapFn f)
                simp only [mapFn, stepFn, dite_eq_right hy, dite_eq_left hx, F.map_comp,
                  Functor.mapIso_inv, Category.assoc, Iso.inv_hom_id_assoc]
                rw [← Category.assoc (F.map (eqToIso (dite_eq_left hx)).inv),
                  init_map_eqToIso_inv_hom, Category.id_comp]
                have hnat := D.step.naturality
                  (homOfLE hx : (⟨x.1, hx⟩ : Set.Iic γ) ⟶ ⟨γ, memIicSelfInit⟩)
                change D.functor.map _ ≫ D.step.app _ =
                  D.step.app _ ≫ F.map (D.functor.map _) at hnat
                rw [← Category.assoc (D.functor.map _), hnat, Category.assoc]
              · change mapFn f ≫ stepFn y = stepFn x ≫ F.map (mapFn f)
                simp only [mapFn, stepFn, dite_eq_right hy, dite_eq_right hx, F.map_comp,
                  Functor.mapIso_inv, Category.assoc, Iso.inv_hom_id_assoc]
                rw [← Category.assoc (F.map (eqToIso (dite_eq_right hx)).inv),
                  init_map_eqToIso_inv_hom, Category.id_comp] }
      step_succ := fun β hβ ↦ by
        have hβγ : β ≤ γ := ord_le_of_lt_add_one (ord_lt_of_add_one_le hβ)
        by_cases hβ1 : β + 1 ≤ γ
        · simp only [dite_eq_left hβ1, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom,
            Functor.mapIso_inv, stepFn, mapFn, dite_eq_left hβγ, Category.assoc, G]
          rw [← Category.assoc (F.map (eqToIso (dite_eq_left hβγ)).inv),
            init_map_eqToIso_inv_hom, Category.id_comp,
            ← Category.assoc (D.step.app _), D.step_succ β hβ1]
        · have hEq : β = γ := le_antisymm hβγ (by
            by_contra hlt
            exact hβ1 (ord_add_one_le_of_lt (lt_of_not_ge hlt)))
          subst hEq
          simp only [dite_eq_right hβ1, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_hom,
            Functor.mapIso_inv, eqToIso_refl, Functor.mapIso_refl, Iso.refl_inv,
            stepFn, mapFn, dite_eq_left (le_refl β), homOfLE_refl, D.functor.map_id,
            Category.id_comp, Category.assoc, G]
          rw [← Category.assoc (F.map (eqToIso (dite_eq_left (le_refl β))).inv),
            init_map_eqToIso_inv_hom, Category.id_comp]
      step_at_succ := fun β hβ ↦ by
        have hβγ : β ≤ γ := ord_le_of_lt_add_one (ord_lt_of_add_one_le hβ)
        by_cases hβ1 : β + 1 ≤ γ
        · simp only [dite_eq_left hβ1, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv,
            stepFn, dite_eq_left hβγ, Category.assoc, F.map_comp]
          rw [← Category.assoc (F.map (eqToIso (dite_eq_left hβγ)).inv),
            init_map_eqToIso_inv_hom, Category.id_comp,
            ← Category.assoc (D.isoSucc β hβ1).hom, D.step_at_succ β hβ1, Category.assoc,
            ← Category.assoc (F.map (eqToIso (dite_eq_left hβ1)).inv),
            init_map_eqToIso_inv_hom, Category.id_comp]
        · have hEq : β = γ := le_antisymm hβγ (by
            by_contra hlt
            exact hβ1 (ord_add_one_le_of_lt (lt_of_not_ge hlt)))
          subst hEq
          simp only [dite_eq_right hβ1, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv,
            eqToIso_refl, Functor.mapIso_refl, Iso.refl_hom,
            stepFn, dite_eq_left (le_refl β), Category.id_comp, Category.assoc, F.map_comp]
          rw [← Category.assoc (F.map (eqToIso (dite_eq_left (le_refl β))).inv),
            init_map_eqToIso_inv_hom, Category.id_comp,
            ← Category.assoc (F.map (eqToIso (dite_eq_right hβ1)).inv),
            init_map_eqToIso_inv_hom, Category.id_comp]
      isColimit_at := fun l hl hlim ↦ by
        have hlγ : l ≤ γ := ord_le_of_limit_le_add_one hlim hl
        obtain ⟨hL⟩ := D.isColimit_at l hlγ hlim
        let natIso : restrictIio D.functor hlγ ≅ restrictIio G hl :=
          NatIso.ofComponents
            (fun x ↦
              have hx : x.1 ≤ γ := (Set.mem_Iio.mp x.2).le.trans hlγ
              (eqToIso (show objFn ⟨x.1, (Set.mem_Iio.mp x.2).le.trans hl⟩ =
                D.functor.obj ⟨x.1, hx⟩ from dite_eq_left hx)).symm)
            (fun {x y} f ↦ by
              have hy : y.1 ≤ γ := (Set.mem_Iio.mp y.2).le.trans hlγ
              dsimp only [restrictIio, G, Iso.symm_hom]
              simp only [mapFn, dite_eq_left hy, Iso.inv_hom_id_assoc])
        let coconeIso : (Cocone.precompose natIso.hom).obj (coconeAt G hl) ≅
            coconeAt D.functor hlγ :=
          Cocone.ext (eqToIso (show objFn ⟨l, hl⟩ = D.functor.obj ⟨l, hlγ⟩ from
              dite_eq_left hlγ)) (fun x ↦ by
            dsimp only [Cocone.precompose, coconeAt, natIso, NatIso.ofComponents, Iso.symm, G]
            simp only [NatTrans.comp_app, mapFn, dite_eq_left hlγ, Category.assoc,
              Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id])
        exact ⟨(IsColimit.precomposeHomEquiv natIso (coconeAt G hl)).toFun
          (IsColimit.ofIsoColimit hL coconeIso.symm)⟩ }

/-- Limit step for `InitChainUpTo.build`. -/
private noncomputable def buildLimit (F : Type u ⥤ Type u) {l : Ordinal.{u}}
    (hl : Order.IsSuccLimit l) (prev : ∀ β < l, InitChainUpTo F β) : InitChainUpTo F l := by
  let glued : Set.Iio l ⥤ Type u :=
    { obj := fun x ↦ (prev x.1 (Set.mem_Iio.mp x.2)).top
      map := fun {x y} f ↦
        have hle : x.1 ≤ y.1 := leOfHom f
        (uniqueIso (prev x.1 (Set.mem_Iio.mp x.2))
            ((prev y.1 (Set.mem_Iio.mp y.2)).restrict hle)).hom.app ⟨x.1, memIicSelfInit⟩ ≫
          (prev y.1 (Set.mem_Iio.mp y.2)).functor.map
            (homOfLE hle : (⟨x.1, hle⟩ : Set.Iic y.1) ⟶ ⟨y.1, memIicSelfInit⟩)
      map_id := fun x ↦ by
        simp only [homOfLE_refl, (prev x.1 (Set.mem_Iio.mp x.2)).functor.map_id, Category.comp_id]
        have h := uniqueIso_restrict_refl (prev x.1 (Set.mem_Iio.mp x.2)) x.1 (le_refl _)
        have hinv : (uniqueIso ((prev x.1 (Set.mem_Iio.mp x.2)).restrict (le_refl _))
              (prev x.1 (Set.mem_Iio.mp x.2))).hom.app ⟨x.1, memIicSelfInit⟩ ≫
            (uniqueIso (prev x.1 (Set.mem_Iio.mp x.2))
              ((prev x.1 (Set.mem_Iio.mp x.2)).restrict (le_refl _))).hom.app
                ⟨x.1, memIicSelfInit⟩ = 𝟙 _ :=
          congrArg (fun τ : ((prev x.1 (Set.mem_Iio.mp x.2)).restrict (le_refl _)).functor ⟶
              ((prev x.1 (Set.mem_Iio.mp x.2)).restrict (le_refl _)).functor ↦
            τ.app ⟨x.1, memIicSelfInit⟩) (uniqueIso _ _).hom_inv_id
        rw [h, Category.id_comp] at hinv
        exact hinv
      map_comp := fun {x y z} f g ↦
        glue_map_comp (prev x.1 (Set.mem_Iio.mp x.2)) (prev y.1 (Set.mem_Iio.mp y.2))
          (prev z.1 (Set.mem_Iio.mp z.2)) (leOfHom f) (leOfHom g) }
  have : HasColimit glued := hasColimit_Iio glued
  let objFn : Set.Iic l → Type u := fun x ↦
    if hx : x.1 < l then glued.obj ⟨x.1, hx⟩ else colimit glued
  let mapFn : ∀ {x y : Set.Iic l}, (x ⟶ y) → (objFn x ⟶ objFn y) := fun {x y} f ↦
    have hle : x.1 ≤ y.1 := leOfHom f
    if hy : y.1 < l then
      have hx : x.1 < l := lt_of_le_of_lt hle hy
      (eqToIso (show objFn x = glued.obj ⟨x.1, hx⟩ from dite_eq_left hx)).hom ≫
        glued.map (homOfLE hle : (⟨x.1, hx⟩ : Set.Iio l) ⟶ ⟨y.1, hy⟩) ≫
        (eqToIso (show objFn y = glued.obj ⟨y.1, hy⟩ from dite_eq_left hy)).inv
    else if hx : x.1 < l then
      (eqToIso (show objFn x = glued.obj ⟨x.1, hx⟩ from dite_eq_left hx)).hom ≫
        colimit.ι glued ⟨x.1, hx⟩ ≫
        (eqToIso (show objFn y = colimit glued from dite_eq_right hy)).inv
    else
      (eqToIso (show objFn x = colimit glued from dite_eq_right hx)).hom ≫
        (eqToIso (show objFn y = colimit glued from dite_eq_right hy)).inv
  let G : Set.Iic l ⥤ Type u :=
    { obj := objFn
      map := mapFn
      map_id := fun x ↦ by
        by_cases hx : x.1 < l
        · simp only [mapFn, dite_eq_left hx, homOfLE_refl, glued.map_id,
            Category.id_comp, Iso.hom_inv_id]
        · simp only [mapFn, dite_eq_right hx, Iso.hom_inv_id]
      map_comp := fun {x y z} f g ↦ by
        have h1 : x.1 ≤ y.1 := leOfHom f
        have h2 : y.1 ≤ z.1 := leOfHom g
        by_cases hz : z.1 < l
        · have hy : y.1 < l := lt_of_le_of_lt h2 hz
          have hx : x.1 < l := lt_of_le_of_lt h1 hy
          simp only [mapFn, dite_eq_left hz, dite_eq_left hy, Category.assoc, Iso.inv_hom_id_assoc]
          rw [← Category.assoc (glued.map _), ← glued.map_comp]
        · by_cases hy : y.1 < l
          · have hx : x.1 < l := lt_of_le_of_lt h1 hy
            simp only [mapFn, dite_eq_right hz, dite_eq_left hy, dite_eq_left hx,
              Category.assoc, Iso.inv_hom_id_assoc]
            rw [← Category.assoc (glued.map _),
              colimit.w glued (homOfLE h1 : (⟨x.1, hx⟩ : Set.Iio l) ⟶ ⟨y.1, hy⟩)]
          · by_cases hx : x.1 < l
            · simp only [mapFn, dite_eq_right hz, dite_eq_right hy, dite_eq_left hx,
                Category.assoc, Iso.inv_hom_id_assoc]
            · simp only [mapFn, dite_eq_right hz, dite_eq_right hy, dite_eq_right hx,
                Category.assoc, Iso.inv_hom_id_assoc] }
  have hstepGlued : ∀ {x y : Set.Iio l} (f : x ⟶ y),
      glued.map f ≫ (prev y.1 (Set.mem_Iio.mp y.2)).step.app ⟨y.1, memIicSelfInit⟩ =
        (prev x.1 (Set.mem_Iio.mp x.2)).step.app ⟨x.1, memIicSelfInit⟩ ≫ F.map (glued.map f) := by
    intro x y f
    have hle : x.1 ≤ y.1 := leOfHom f
    let Dx := prev x.1 (Set.mem_Iio.mp x.2)
    let Dy := prev y.1 (Set.mem_Iio.mp y.2)
    have h1 := Dy.step.naturality (homOfLE hle : (⟨x.1, hle⟩ : Set.Iic y.1) ⟶ ⟨y.1, memIicSelfInit⟩)
    change Dy.functor.map (homOfLE hle : (⟨x.1, hle⟩ : Set.Iic y.1) ⟶ ⟨y.1, memIicSelfInit⟩) ≫
        Dy.step.app ⟨y.1, memIicSelfInit⟩ =
      Dy.step.app ⟨x.1, hle⟩ ≫
        F.map (Dy.functor.map (homOfLE hle : (⟨x.1, hle⟩ : Set.Iic y.1) ⟶ ⟨y.1, memIicSelfInit⟩))
      at h1
    have h2 := uniqueIso_step Dx (Dy.restrict hle) x.1 (le_refl _)
    change (uniqueIso Dx (Dy.restrict hle)).hom.app ⟨x.1, memIicSelfInit⟩ ≫ Dy.step.app ⟨x.1, hle⟩ =
      Dx.step.app ⟨x.1, memIicSelfInit⟩ ≫
        F.map ((uniqueIso Dx (Dy.restrict hle)).hom.app ⟨x.1, memIicSelfInit⟩) at h2
    change ((uniqueIso Dx (Dy.restrict hle)).hom.app ⟨x.1, memIicSelfInit⟩ ≫
        Dy.functor.map (homOfLE hle : (⟨x.1, hle⟩ : Set.Iic y.1) ⟶ ⟨y.1, memIicSelfInit⟩)) ≫
        Dy.step.app ⟨y.1, memIicSelfInit⟩ =
      Dx.step.app ⟨x.1, memIicSelfInit⟩ ≫
        F.map ((uniqueIso Dx (Dy.restrict hle)).hom.app ⟨x.1, memIicSelfInit⟩ ≫
          Dy.functor.map (homOfLE hle : (⟨x.1, hle⟩ : Set.Iic y.1) ⟶ ⟨y.1, memIicSelfInit⟩))
    rw [F.map_comp, Category.assoc, h1, ← Category.assoc, h2, Category.assoc]
  let stepTopCocone : Cocone glued :=
    { pt := F.obj (colimit glued)
      ι :=
        { app := fun x ↦
            (prev x.1 (Set.mem_Iio.mp x.2)).step.app ⟨x.1, memIicSelfInit⟩ ≫
              F.map (colimit.ι glued x)
          naturality := fun {x y} f ↦ by
            change glued.map f ≫ ((prev y.1 _).step.app _ ≫ F.map (colimit.ι glued y)) =
              ((prev x.1 _).step.app _ ≫ F.map (colimit.ι glued x)) ≫ 𝟙 _
            rw [Category.comp_id, ← Category.assoc, hstepGlued f, Category.assoc, ← F.map_comp,
              colimit.w glued f] } }
  let stepTop : colimit glued ⟶ F.obj (colimit glued) := colimit.desc glued stepTopCocone
  let stepFn : ∀ x : Set.Iic l, objFn x ⟶ F.obj (objFn x) := fun x ↦
    if hx : x.1 < l then
      (eqToIso (show objFn x = glued.obj ⟨x.1, hx⟩ from dite_eq_left hx)).hom ≫
        (prev x.1 hx).step.app ⟨x.1, memIicSelfInit⟩ ≫
        (F.mapIso (eqToIso (show objFn x = glued.obj ⟨x.1, hx⟩ from dite_eq_left hx))).inv
    else
      (eqToIso (show objFn x = colimit glued from dite_eq_right hx)).hom ≫
        stepTop ≫
        (F.mapIso (eqToIso (show objFn x = colimit glued from dite_eq_right hx))).inv
  have h0l : 0 < l := pos_iff_ne_zero.mpr hl.ne_zero
  let isoSuccFn : ∀ (β : Ordinal.{u}) (hβ : β + 1 ≤ l),
      G.obj ⟨β + 1, hβ⟩ ≅ F.obj (G.obj ⟨β, (ord_le_add_one β).trans hβ⟩) :=
    fun β hβ ↦
      have hβ1 : β + 1 < l := ord_add_one_lt_of_le_limit hl hβ
      have hβl : β < l := lt_trans (ord_lt_add_one β) hβ1
      let D1 := prev (β + 1) hβ1
      let D0 := prev β hβl
      eqToIso (show objFn ⟨β + 1, hβ⟩ = D1.top from dite_eq_left hβ1) ≪≫
        D1.isoSucc β (le_refl _) ≪≫
        F.mapIso ((uniqueIso (D1.restrict (ord_le_add_one β)) D0).app ⟨β, memIicSelfInit⟩) ≪≫
        (F.mapIso (eqToIso (show objFn ⟨β, (ord_le_add_one β).trans hβ⟩ = D0.top from
          dite_eq_left hβl))).symm
  exact
    { functor := G
      isoZero := eqToIso (show objFn ⟨0, OrderBot.bot_le l⟩ = (prev 0 h0l).top from
          dite_eq_left h0l) ≪≫ (prev 0 h0l).isoZero
      isoSucc := isoSuccFn
      step :=
        { app := stepFn
          naturality := fun {x y} f ↦ by
            have hle : x.1 ≤ y.1 := leOfHom f
            by_cases hy : y.1 < l
            · have hx : x.1 < l := lt_of_le_of_lt hle hy
              change mapFn f ≫ stepFn y = stepFn x ≫ F.map (mapFn f)
              simp only [mapFn, stepFn, dite_eq_left hy, dite_eq_left hx, F.map_comp,
                Functor.mapIso_inv, Category.assoc, Iso.inv_hom_id_assoc]
              rw [← Category.assoc (F.map (eqToIso (dite_eq_left hx)).inv),
                init_map_eqToIso_inv_hom, Category.id_comp,
                ← Category.assoc (glued.map _),
                hstepGlued (homOfLE hle : (⟨x.1, hx⟩ : Set.Iio l) ⟶ ⟨y.1, hy⟩), Category.assoc]
            · by_cases hx : x.1 < l
              · change mapFn f ≫ stepFn y = stepFn x ≫ F.map (mapFn f)
                simp only [mapFn, stepFn, dite_eq_right hy, dite_eq_left hx, F.map_comp,
                  Functor.mapIso_inv, Category.assoc, Iso.inv_hom_id_assoc]
                rw [← Category.assoc (F.map (eqToIso (dite_eq_left hx)).inv),
                  init_map_eqToIso_inv_hom, Category.id_comp]
                have hfac : colimit.ι glued ⟨x.1, hx⟩ ≫ stepTop =
                    (prev x.1 hx).step.app ⟨x.1, memIicSelfInit⟩ ≫
                      F.map (colimit.ι glued ⟨x.1, hx⟩) :=
                  colimit.ι_desc stepTopCocone ⟨x.1, hx⟩
                rw [← Category.assoc (colimit.ι glued _), hfac, Category.assoc]
              · change mapFn f ≫ stepFn y = stepFn x ≫ F.map (mapFn f)
                simp only [mapFn, stepFn, dite_eq_right hy, dite_eq_right hx, F.map_comp,
                  Functor.mapIso_inv, Category.assoc, Iso.inv_hom_id_assoc]
                rw [← Category.assoc (F.map (eqToIso (dite_eq_right hx)).inv),
                  init_map_eqToIso_inv_hom, Category.id_comp] }
      step_succ := fun β hβ ↦ by
        have hβ1 : β + 1 < l := ord_add_one_lt_of_le_limit hl hβ
        have hβl : β < l := lt_trans (ord_lt_add_one β) hβ1
        let D1 := prev (β + 1) hβ1
        let D0 := prev β hβl
        change stepFn ⟨β, (ord_le_add_one β).trans hβ⟩ ≫ (isoSuccFn β hβ).inv =
          mapFn (homOfLE (ord_le_add_one β))
        simp only [isoSuccFn, stepFn, mapFn, dite_eq_left hβ1, dite_eq_left hβl, Iso.trans_inv,
          Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc]
        rw [← Category.assoc (F.map (eqToIso (dite_eq_left hβl)).inv),
          init_map_eqToIso_inv_hom, Category.id_comp]
        have hu := uniqueIso_step D0 (D1.restrict (ord_le_add_one β)) β (le_refl _)
        have hinv : (((D1.restrict (ord_le_add_one β)).uniqueIso D0).app
              ⟨β, memIicSelfInit⟩).inv =
            (D0.uniqueIso (D1.restrict (ord_le_add_one β))).hom.app ⟨β, memIicSelfInit⟩ :=
          rfl
        change (eqToIso _).hom ≫ D0.step.app ⟨β, memIicSelfInit⟩ ≫
            F.map ((D0.uniqueIso (D1.restrict (ord_le_add_one β))).hom.app ⟨β, memIicSelfInit⟩) ≫
            (D1.isoSucc β (le_refl _)).inv ≫ (eqToIso _).inv =
          (eqToIso _).hom ≫ glued.map _ ≫ (eqToIso _).inv
        rw [← Category.assoc (D0.step.app _), ← hu, Category.assoc,
          ← Category.assoc (D1.step.app _), D1.step_succ β (le_refl _)]
        simp only [Category.assoc, glued]; rfl
      step_at_succ := fun β hβ ↦ by
        have hβ1 : β + 1 < l := ord_add_one_lt_of_le_limit hl hβ
        have hβl : β < l := lt_trans (ord_lt_add_one β) hβ1
        let D1 := prev (β + 1) hβ1
        let D0 := prev β hβl
        change (isoSuccFn β hβ).hom ≫ F.map (stepFn ⟨β, (ord_le_add_one β).trans hβ⟩) =
          stepFn ⟨β + 1, hβ⟩ ≫ F.map (isoSuccFn β hβ).hom
        simp only [isoSuccFn, stepFn, dite_eq_left hβ1, dite_eq_left hβl, Iso.trans_hom,
          Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, F.map_comp,
          Category.assoc]
        rw [← Category.assoc (F.map (eqToIso (dite_eq_left hβl)).inv),
          init_map_eqToIso_inv_hom, Category.id_comp,
          ← Category.assoc (F.map (eqToIso (dite_eq_left hβ1)).inv),
          init_map_eqToIso_inv_hom, Category.id_comp]
        have hu := uniqueIso_step (D1.restrict (ord_le_add_one β)) D0 β (le_refl _)
        have hhu : F.map (((D1.restrict (ord_le_add_one β)).uniqueIso D0).app
              ⟨β, memIicSelfInit⟩).hom ≫ F.map (D0.step.app ⟨β, memIicSelfInit⟩) =
            F.map (D1.step.app ⟨β, ord_le_add_one β⟩) ≫
              F.map (F.map (((D1.restrict (ord_le_add_one β)).uniqueIso D0).app
                ⟨β, memIicSelfInit⟩).hom) := by
          rw [← F.map_comp, ← F.map_comp]
          exact congrArg F.map hu
        rw [← Category.assoc (F.map (((D1.restrict _).uniqueIso D0).app _).hom), hhu]
        have hst1 := D1.step_at_succ β (le_refl _)
        change ((prev (β + 1) hβ1).isoSucc β (le_refl _)).hom ≫ F.map (D1.step.app _) =
          D1.step.app _ ≫ F.map ((prev (β + 1) hβ1).isoSucc β (le_refl _)).hom at hst1
        rw [← Category.assoc ((prev (β + 1) hβ1).isoSucc β (le_refl _)).hom,
          ← Category.assoc ((prev (β + 1) hβ1).isoSucc β (le_refl _)).hom, hst1]
        simp only [Category.assoc]
        rfl
      isColimit_at := fun m hm hmLim ↦ by
        by_cases hml : m < l
        · obtain ⟨hL⟩ := (prev m hml).isColimit_at m (le_refl m) hmLim
          let natIso : restrictIio (prev m hml).functor (le_refl m) ≅ restrictIio G hm :=
            NatIso.ofComponents
              (fun x ↦
                let hx : x.1 < l := lt_trans (Set.mem_Iio.mp x.2) hml
                ((uniqueIso ((prev m hml).restrict (Set.mem_Iio.mp x.2).le)
                    (prev x.1 hx)).app ⟨x.1, memIicSelfInit⟩) ≪≫
                  (eqToIso (show objFn ⟨x.1, (Set.mem_Iio.mp x.2).le.trans hm⟩ =
                    glued.obj ⟨x.1, hx⟩ from dite_eq_left hx)).symm)
              (fun {x y} f ↦ by
                have hle : x.1 ≤ y.1 := leOfHom f
                have hx : x.1 < l := lt_trans (Set.mem_Iio.mp x.2) hml
                have hy : y.1 < l := lt_trans (Set.mem_Iio.mp y.2) hml
                let Dm := prev m hml
                let Dx := prev x.1 hx
                let Dy := prev y.1 hy
                dsimp only [restrictIio, G, Iso.trans_hom, Iso.symm_hom]
                simp only [mapFn, dite_eq_left hy, Category.assoc, Iso.inv_hom_id_assoc, glued]
                have hnat :=
                  (uniqueIso (Dm.restrict (Set.mem_Iio.mp y.2).le) Dy).hom.naturality
                    (homOfLE hle : (⟨x.1, hle⟩ : Set.Iic y.1) ⟶ ⟨y.1, memIicSelfInit⟩)
                change Dm.functor.map (homOfLE hle :
                      (⟨x.1, (Set.mem_Iio.mp x.2).le⟩ : Set.Iic m) ⟶
                        ⟨y.1, (Set.mem_Iio.mp y.2).le⟩) ≫
                    (uniqueIso (Dm.restrict (Set.mem_Iio.mp y.2).le) Dy).hom.app
                      ⟨y.1, memIicSelfInit⟩ =
                  (uniqueIso (Dm.restrict (Set.mem_Iio.mp y.2).le) Dy).hom.app ⟨x.1, hle⟩ ≫
                    Dy.functor.map (homOfLE hle :
                      (⟨x.1, hle⟩ : Set.Iic y.1) ⟶ ⟨y.1, memIicSelfInit⟩) at hnat
                have hres := uniqueIso_restrict (Dm.restrict (Set.mem_Iio.mp y.2).le) Dy
                  hle x.1 (le_refl _)
                have htr := congrArg (fun τ : (Dm.restrict (Set.mem_Iio.mp x.2).le).functor ⟶
                    (Dy.restrict hle).functor ↦ τ.app ⟨x.1, memIicSelfInit⟩)
                  (uniqueIso_trans (Dm.restrict (Set.mem_Iio.mp x.2).le) Dx (Dy.restrict hle))
                change (uniqueIso (Dm.restrict (Set.mem_Iio.mp x.2).le) Dx).hom.app
                      ⟨x.1, memIicSelfInit⟩ ≫
                    (uniqueIso Dx (Dy.restrict hle)).hom.app ⟨x.1, memIicSelfInit⟩ =
                  (uniqueIso ((Dm.restrict (Set.mem_Iio.mp y.2).le).restrict hle)
                    (Dy.restrict hle)).hom.app ⟨x.1, memIicSelfInit⟩ at htr
                change Dm.functor.map (homOfLE hle :
                      (⟨x.1, (Set.mem_Iio.mp x.2).le⟩ : Set.Iic m) ⟶
                        ⟨y.1, (Set.mem_Iio.mp y.2).le⟩) ≫
                    (uniqueIso (Dm.restrict (Set.mem_Iio.mp y.2).le) Dy).hom.app
                      ⟨y.1, memIicSelfInit⟩ ≫ _ =
                  (uniqueIso (Dm.restrict (Set.mem_Iio.mp x.2).le) Dx).hom.app
                      ⟨x.1, memIicSelfInit⟩ ≫
                    (uniqueIso Dx (Dy.restrict hle)).hom.app ⟨x.1, memIicSelfInit⟩ ≫
                    Dy.functor.map (homOfLE hle :
                      (⟨x.1, hle⟩ : Set.Iic y.1) ⟶ ⟨y.1, memIicSelfInit⟩) ≫ _
                rw [← Category.assoc (Dm.functor.map _), hnat,
                  ← Category.assoc ((uniqueIso _ Dx).hom.app _), htr, hres, Category.assoc])
          let coconeIso : (Cocone.precompose natIso.hom).obj (coconeAt G hm) ≅
              coconeAt (prev m hml).functor (le_refl m) :=
            Cocone.ext (eqToIso (show objFn ⟨m, hm⟩ = (prev m hml).top from
                dite_eq_left hml)) (fun x ↦ by
              have hx : x.1 < l := lt_trans (Set.mem_Iio.mp x.2) hml
              dsimp only [Cocone.precompose, coconeAt, natIso, NatIso.ofComponents, Iso.symm,
                Iso.trans, G]
              simp only [NatTrans.comp_app, mapFn, dite_eq_left hml, Category.assoc,
                Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, glued]
              have hinv : ((uniqueIso ((prev m hml).restrict (Set.mem_Iio.mp x.2).le)
                    (prev x.1 hx)).app ⟨x.1, memIicSelfInit⟩).hom ≫
                  (uniqueIso (prev x.1 hx) ((prev m hml).restrict (Set.mem_Iio.mp x.2).le)).hom.app
                    ⟨x.1, memIicSelfInit⟩ = 𝟙 _ :=
                congrArg (fun τ : ((prev m hml).restrict (Set.mem_Iio.mp x.2).le).functor ⟶
                    ((prev m hml).restrict (Set.mem_Iio.mp x.2).le).functor ↦
                  τ.app ⟨x.1, memIicSelfInit⟩) (uniqueIso _ _).hom_inv_id
              rw [← Category.assoc (((uniqueIso _ _).app _).hom), hinv, Category.id_comp])
          exact ⟨(IsColimit.precomposeHomEquiv natIso (coconeAt G hm)).toFun
            (IsColimit.ofIsoColimit hL coconeIso.symm)⟩
        · obtain rfl : m = l := le_antisymm hm (le_of_not_gt hml)
          let natIso : glued ≅ restrictIio G (le_refl m) :=
            NatIso.ofComponents (fun x ↦
              (eqToIso (show objFn ⟨x.1, (Set.mem_Iio.mp x.2).le⟩ =
                glued.obj x from dite_eq_left (Set.mem_Iio.mp x.2))).symm)
              (fun {x y} f ↦ by
                dsimp only [restrictIio, G, Iso.symm_hom]
                simp only [mapFn, dite_eq_left (Set.mem_Iio.mp y.2), Iso.inv_hom_id_assoc]
                rfl)
          let coconeIso : (Cocone.precompose natIso.hom).obj (coconeAt G (le_refl m)) ≅
              colimit.cocone glued :=
            Cocone.ext (eqToIso (show objFn ⟨m, memIicSelfInit⟩ = colimit glued from
                dite_eq_right hml)) (fun x ↦ by
              dsimp only [Cocone.precompose, coconeAt, natIso, NatIso.ofComponents, Iso.symm, G]
              simp only [NatTrans.comp_app, mapFn, dite_eq_right hml,
                dite_eq_left (Set.mem_Iio.mp x.2), Category.assoc, Iso.inv_hom_id_assoc]
              rw [Iso.inv_hom_id, Category.comp_id]
              rfl)
          exact ⟨(IsColimit.precomposeHomEquiv natIso (coconeAt G (le_refl m))).toFun
            (IsColimit.ofIsoColimit (colimit.isColimit glued) coconeIso.symm)⟩ }

/-- Construct `InitChainUpTo F α` for every ordinal `α : Ordinal.{u}` by transfinite recursion. -/
noncomputable def build (F : Type u ⥤ Type u) (α : Ordinal.{u}) : InitChainUpTo F α :=
  Ordinal.limitRecOn α (buildZero F) (fun _ D ↦ buildSucc F D)
    (fun _ hl prev ↦ buildLimit F hl prev)

end InitChainUpTo

/-! ## Global initial-algebra chain `initialChain F` -/

/-- The global initial-algebra chain `F^• 0 : Ordinal.{u} ⥤ Type u` (Notation 3.5). -/
noncomputable def initialChain (F : Type u ⥤ Type u) : Ordinal.{u} ⥤ Type u where
  obj α := (InitChainUpTo.build F α).top
  map {α β} f :=
    have hle : α ≤ β := leOfHom f
    (InitChainUpTo.uniqueIso (InitChainUpTo.build F α)
        ((InitChainUpTo.build F β).restrict hle)).hom.app ⟨α, memIicSelfInit⟩ ≫
      (InitChainUpTo.build F β).functor.map
        (homOfLE hle : (⟨α, hle⟩ : Set.Iic β) ⟶ ⟨β, memIicSelfInit⟩)
  map_id α := by
    simp only [homOfLE_refl, (InitChainUpTo.build F α).functor.map_id, Category.comp_id]
    have h := InitChainUpTo.uniqueIso_restrict_refl (InitChainUpTo.build F α) α (le_refl _)
    have hinv : (InitChainUpTo.uniqueIso ((InitChainUpTo.build F α).restrict (le_refl _))
          (InitChainUpTo.build F α)).hom.app ⟨α, memIicSelfInit⟩ ≫
        (InitChainUpTo.uniqueIso (InitChainUpTo.build F α)
          ((InitChainUpTo.build F α).restrict (le_refl _))).hom.app ⟨α, memIicSelfInit⟩ = 𝟙 _ :=
      congrArg (fun τ : ((InitChainUpTo.build F α).restrict (le_refl _)).functor ⟶
          ((InitChainUpTo.build F α).restrict (le_refl _)).functor ↦
        τ.app ⟨α, memIicSelfInit⟩) (InitChainUpTo.uniqueIso _ _).hom_inv_id
    rw [h, Category.id_comp] at hinv
    exact hinv
  map_comp {α β γ} f g :=
    InitChainUpTo.glue_map_comp (InitChainUpTo.build F α) (InitChainUpTo.build F β)
      (InitChainUpTo.build F γ) (leOfHom f) (leOfHom g)

/-- Identification `(initialChain F).obj 0 ≅ 0` (Notation 3.5). -/
noncomputable def initialChainZeroIso (F : Type u ⥤ Type u) :
    (initialChain F).obj 0 ≅ PEmpty.{u + 1} :=
  (InitChainUpTo.build F 0).isoZero

/-- Identification `(initialChain F).obj (α + 1) ≅ F((initialChain F).obj α)` (Notation 3.5). -/
noncomputable def initialChainSuccIso (F : Type u ⥤ Type u) (α : Ordinal.{u}) :
    (initialChain F).obj (α + 1) ≅ F.obj ((initialChain F).obj α) :=
  (InitChainUpTo.build F (α + 1)).isoSucc α (le_refl _) ≪≫
    F.mapIso ((InitChainUpTo.uniqueIso
      ((InitChainUpTo.build F (α + 1)).restrict (ord_le_add_one α))
      (InitChainUpTo.build F α)).app ⟨α, memIicSelfInit⟩)

/-- Natural isomorphism between `InitChainUpTo.build F α` and the restriction of `initialChain F`
to `Set.Iic α`. -/
noncomputable def initialChainRestrictIso (F : Type u ⥤ Type u) (α : Ordinal.{u}) :
    (InitChainUpTo.build F α).functor ≅
      (OrderHom.Subtype.val (· ≤ α)).monotone.functor ⋙ initialChain F :=
  NatIso.ofComponents
    (fun x ↦ (InitChainUpTo.uniqueIso ((InitChainUpTo.build F α).restrict x.2)
      (InitChainUpTo.build F x.1)).app ⟨x.1, memIicSelfInit⟩)
    (fun {x y} f ↦ by
      have hle : x.1 ≤ y.1 := leOfHom f
      let Dα := InitChainUpTo.build F α
      let Dx := InitChainUpTo.build F x.1
      let Dy := InitChainUpTo.build F y.1
      change Dα.functor.map f ≫
          (InitChainUpTo.uniqueIso (Dα.restrict y.2) Dy).hom.app ⟨y.1, memIicSelfInit⟩ =
        (InitChainUpTo.uniqueIso (Dα.restrict x.2) Dx).hom.app ⟨x.1, memIicSelfInit⟩ ≫
          (InitChainUpTo.uniqueIso Dx (Dy.restrict hle)).hom.app ⟨x.1, memIicSelfInit⟩ ≫
          Dy.functor.map (homOfLE hle : (⟨x.1, hle⟩ : Set.Iic y.1) ⟶ ⟨y.1, memIicSelfInit⟩)
      have hnat := (InitChainUpTo.uniqueIso (Dα.restrict y.2) Dy).hom.naturality
        (homOfLE hle : (⟨x.1, hle⟩ : Set.Iic y.1) ⟶ ⟨y.1, memIicSelfInit⟩)
      change Dα.functor.map f ≫
          (InitChainUpTo.uniqueIso (Dα.restrict y.2) Dy).hom.app ⟨y.1, memIicSelfInit⟩ =
        (InitChainUpTo.uniqueIso (Dα.restrict y.2) Dy).hom.app ⟨x.1, hle⟩ ≫
          Dy.functor.map (homOfLE hle : (⟨x.1, hle⟩ : Set.Iic y.1) ⟶ ⟨y.1, memIicSelfInit⟩) at hnat
      have hres := InitChainUpTo.uniqueIso_restrict (Dα.restrict y.2) Dy hle x.1 (le_refl _)
      have htr := congrArg (fun τ : (Dα.restrict x.2).functor ⟶ (Dy.restrict hle).functor ↦
        τ.app ⟨x.1, memIicSelfInit⟩)
        (InitChainUpTo.uniqueIso_trans (Dα.restrict x.2) Dx (Dy.restrict hle))
      change (InitChainUpTo.uniqueIso (Dα.restrict x.2) Dx).hom.app ⟨x.1, memIicSelfInit⟩ ≫
          (InitChainUpTo.uniqueIso Dx (Dy.restrict hle)).hom.app ⟨x.1, memIicSelfInit⟩ =
        (InitChainUpTo.uniqueIso ((Dα.restrict y.2).restrict hle) (Dy.restrict hle)).hom.app
          ⟨x.1, memIicSelfInit⟩ at htr
      rw [hnat, ← Category.assoc, htr, hres])

/-- Notation 3.5: successor functoriality `w_{β+1, γ+1} = F w_{β, γ}` under
`initialChainSuccIso`. -/
theorem initialChain_map_succ (F : Type u ⥤ Type u) {β γ : Ordinal.{u}} (hβγ : β ≤ γ) :
    (initialChain F).map (homOfLE (ord_add_one_le hβγ)) ≫ (initialChainSuccIso F γ).hom =
      (initialChainSuccIso F β).hom ≫ F.map ((initialChain F).map (homOfLE hβγ)) := by
  let D := InitChainUpTo.build F (γ + 1)
  have hD := D.map_succ (le_refl (γ + 1)) hβγ
  have htop : (initialChainRestrictIso F (γ + 1)).hom.app ⟨γ + 1, memIicSelfInit⟩ =
      𝟙 ((initialChain F).obj (γ + 1)) :=
    InitChainUpTo.uniqueIso_restrict_refl D (γ + 1) (le_refl _)
  have hnatIso := (initialChainRestrictIso F (γ + 1)).hom.naturality
    (homOfLE (ord_add_one_le hβγ) :
      (⟨β + 1, ord_add_one_le hβγ⟩ : Set.Iic (γ + 1)) ⟶ ⟨γ + 1, memIicSelfInit⟩)
  change D.functor.map (homOfLE (ord_add_one_le hβγ) :
        (⟨β + 1, ord_add_one_le hβγ⟩ : Set.Iic (γ + 1)) ⟶ ⟨γ + 1, memIicSelfInit⟩) ≫
      (initialChainRestrictIso F (γ + 1)).hom.app ⟨γ + 1, memIicSelfInit⟩ =
    (initialChainRestrictIso F (γ + 1)).hom.app ⟨β + 1, ord_add_one_le hβγ⟩ ≫
      (initialChain F).map (homOfLE (ord_add_one_le hβγ)) at hnatIso
  rw [htop] at hnatIso
  replace hnatIso : D.functor.map (homOfLE (ord_add_one_le hβγ) :
        (⟨β + 1, ord_add_one_le hβγ⟩ : Set.Iic (γ + 1)) ⟶ ⟨γ + 1, memIicSelfInit⟩) =
      (initialChainRestrictIso F (γ + 1)).hom.app ⟨β + 1, ord_add_one_le hβγ⟩ ≫
        (initialChain F).map (homOfLE (ord_add_one_le hβγ)) :=
    (Category.comp_id _).symm.trans hnatIso
  have hnatIso0 := (initialChainRestrictIso F (γ + 1)).hom.naturality
    (homOfLE hβγ : (⟨β, (ord_le_add_one β).trans (ord_add_one_le hβγ)⟩ : Set.Iic (γ + 1)) ⟶
      ⟨γ, ord_le_add_one γ⟩)
  change D.functor.map (homOfLE hβγ :
        (⟨β, (ord_le_add_one β).trans (ord_add_one_le hβγ)⟩ : Set.Iic (γ + 1)) ⟶
          ⟨γ, ord_le_add_one γ⟩) ≫
      (initialChainRestrictIso F (γ + 1)).hom.app ⟨γ, ord_le_add_one γ⟩ =
    (initialChainRestrictIso F (γ + 1)).hom.app
        ⟨β, (ord_le_add_one β).trans (ord_add_one_le hβγ)⟩ ≫
      (initialChain F).map (homOfLE hβγ) at hnatIso0
  have hβ1 : (initialChainRestrictIso F (γ + 1)).hom.app ⟨β + 1, ord_add_one_le hβγ⟩ ≫
        (initialChainSuccIso F β).hom =
      (D.isoSucc β (ord_add_one_le hβγ)).hom ≫
        F.map ((initialChainRestrictIso F (γ + 1)).hom.app
          ⟨β, (ord_le_add_one β).trans (ord_add_one_le hβγ)⟩) := by
    let Dβ1 := InitChainUpTo.build F (β + 1)
    let Dβ := InitChainUpTo.build F β
    have hu : (InitChainUpTo.uniqueIso (D.restrict (ord_add_one_le hβγ)) Dβ1).hom.app
          ⟨β + 1, memIicSelfInit⟩ ≫ (Dβ1.isoSucc β (le_refl _)).hom =
        (D.isoSucc β (ord_add_one_le hβγ)).hom ≫
          F.map ((InitChainUpTo.uniqueIso (D.restrict (ord_add_one_le hβγ)) Dβ1).hom.app
            ⟨β, ord_le_add_one β⟩) := by
      have h := (InitChainUpTo.natTransLift (𝟙 F) (D.restrict (ord_add_one_le hβγ)) Dβ1).2
        β (le_refl _)
      simpa only [NatTrans.id_app, Category.id_comp, InitChainUpTo.uniqueIso] using h
    have hres := InitChainUpTo.uniqueIso_restrict (D.restrict (ord_add_one_le hβγ)) Dβ1
      (ord_le_add_one β) β (le_refl _)
    have htr := congrArg (fun τ : ((D.restrict (ord_add_one_le hβγ)).restrict
        (ord_le_add_one β)).functor ⟶ Dβ.functor ↦ τ.app ⟨β, memIicSelfInit⟩)
      (InitChainUpTo.uniqueIso_trans ((D.restrict (ord_add_one_le hβγ)).restrict
        (ord_le_add_one β)) (Dβ1.restrict (ord_le_add_one β)) Dβ)
    change (InitChainUpTo.uniqueIso (D.restrict (ord_add_one_le hβγ)) Dβ1).hom.app
        ⟨β + 1, memIicSelfInit⟩ ≫
        (Dβ1.isoSucc β (le_refl _)).hom ≫
        F.map ((InitChainUpTo.uniqueIso (Dβ1.restrict (ord_le_add_one β)) Dβ).hom.app
          ⟨β, memIicSelfInit⟩) =
      (D.isoSucc β (ord_add_one_le hβγ)).hom ≫
        F.map ((InitChainUpTo.uniqueIso (D.restrict ((ord_le_add_one β).trans (ord_add_one_le hβγ)))
          Dβ).hom.app ⟨β, memIicSelfInit⟩)
    rw [← Category.assoc, hu, Category.assoc, ← F.map_comp, ← hres]
    exact congrArg (fun g ↦ (D.isoSucc β (ord_add_one_le hβγ)).hom ≫ F.map g) htr
  let rβ1 : D.functor.obj ⟨β + 1, ord_add_one_le hβγ⟩ ≅ (initialChain F).obj (β + 1) :=
    (initialChainRestrictIso F (γ + 1)).app ⟨β + 1, ord_add_one_le hβγ⟩
  apply (Iso.cancel_iso_hom_left rβ1 _ _).mp
  let f1 : D.functor.obj ⟨β + 1, ord_add_one_le hβγ⟩ ⟶ D.functor.obj ⟨γ + 1, memIicSelfInit⟩ :=
    D.functor.map (homOfLE (ord_add_one_le hβγ) :
      (⟨β + 1, ord_add_one_le hβγ⟩ : Set.Iic (γ + 1)) ⟶ ⟨γ + 1, memIicSelfInit⟩)
  let f0 : D.functor.obj ⟨β, (ord_le_add_one β).trans (ord_add_one_le hβγ)⟩ ⟶
      D.functor.obj ⟨γ, ord_le_add_one γ⟩ :=
    D.functor.map (homOfLE hβγ :
      (⟨β, (ord_le_add_one β).trans (ord_add_one_le hβγ)⟩ : Set.Iic (γ + 1)) ⟶
        ⟨γ, ord_le_add_one γ⟩)
  let rβ : D.functor.obj ⟨β, (ord_le_add_one β).trans (ord_add_one_le hβγ)⟩ ⟶
      (initialChain F).obj β :=
    (initialChainRestrictIso F (γ + 1)).hom.app ⟨β, (ord_le_add_one β).trans (ord_add_one_le hβγ)⟩
  let rγ : D.functor.obj ⟨γ, ord_le_add_one γ⟩ ⟶ (initialChain F).obj γ :=
    (initialChainRestrictIso F (γ + 1)).hom.app ⟨γ, ord_le_add_one γ⟩
  have s1 : rβ1.hom ≫ (initialChain F).map (homOfLE (ord_add_one_le hβγ)) ≫
        (initialChainSuccIso F γ).hom =
      f1 ≫ (initialChainSuccIso F γ).hom := by
    rw [← Category.assoc]
    exact congrArg (· ≫ (initialChainSuccIso F γ).hom) hnatIso.symm
  have s2 : f1 ≫ (initialChainSuccIso F γ).hom =
      (D.isoSucc β (ord_add_one_le hβγ)).hom ≫ F.map (f0 ≫ rγ) := by
    change f1 ≫ (D.isoSucc γ (le_refl _)).hom ≫ F.map rγ = _
    rw [← Category.assoc, hD, Category.assoc, ← F.map_comp]
  have s3 : (D.isoSucc β (ord_add_one_le hβγ)).hom ≫ F.map (f0 ≫ rγ) =
      (D.isoSucc β (ord_add_one_le hβγ)).hom ≫ F.map (rβ ≫ (initialChain F).map (homOfLE hβγ)) :=
    congrArg (fun g ↦ (D.isoSucc β (ord_add_one_le hβγ)).hom ≫ F.map g) hnatIso0
  have s4 : (D.isoSucc β (ord_add_one_le hβγ)).hom ≫
        F.map (rβ ≫ (initialChain F).map (homOfLE hβγ)) =
      rβ1.hom ≫ (initialChainSuccIso F β).hom ≫ F.map ((initialChain F).map (homOfLE hβγ)) := by
    rw [F.map_comp, ← Category.assoc]
    exact (congrArg (· ≫ F.map ((initialChain F).map (homOfLE hβγ))) hβ1.symm).trans
      (Category.assoc _ _ _)
  exact s1.trans (s2.trans (s3.trans s4))

/-- The global colimit cocone at an ordinal `l` in `initialChain F`. -/
@[expose]
noncomputable def initialChainCoconeAt (F : Type u ⥤ Type u) (l : Ordinal.{u}) :
    Cocone ((OrderHom.Subtype.val (· < l)).monotone.functor ⋙ initialChain F) where
  pt := (initialChain F).obj l
  ι :=
    { app := fun x ↦ (initialChain F).map (homOfLE (Set.mem_Iio.mp x.2).le)
      naturality := fun {x y} f ↦ by
        change (initialChain F).map (homOfLE (leOfHom f)) ≫
            (initialChain F).map (homOfLE (Set.mem_Iio.mp y.2).le) =
          (initialChain F).map (homOfLE (Set.mem_Iio.mp x.2).le) ≫ 𝟙 _
        rw [Category.comp_id, ← (initialChain F).map_comp]; rfl }

/-- Notation 3.5: at every limit ordinal `l`, `initialChainCoconeAt F l` is a colimit cocone. -/
theorem initialChain_isColimit_at (F : Type u ⥤ Type u) (l : Ordinal.{u})
    (hl : Order.IsSuccLimit l) : Nonempty (IsColimit (initialChainCoconeAt F l)) := by
  let D := InitChainUpTo.build F l
  obtain ⟨hL⟩ := D.isColimit_at l (le_refl l) hl
  let natIso : restrictIio D.functor (le_refl l) ≅
      (OrderHom.Subtype.val (· < l)).monotone.functor ⋙ initialChain F :=
    NatIso.ofComponents
      (fun x ↦ (initialChainRestrictIso F l).app ⟨x.1, (Set.mem_Iio.mp x.2).le⟩)
      (fun {x y} f ↦ (initialChainRestrictIso F l).hom.naturality
        (homOfLE (leOfHom f) :
          (⟨x.1, (Set.mem_Iio.mp x.2).le⟩ : Set.Iic l) ⟶ ⟨y.1, (Set.mem_Iio.mp y.2).le⟩))
  have htop : (initialChainRestrictIso F l).hom.app ⟨l, memIicSelfInit⟩ =
      𝟙 ((initialChain F).obj l) :=
    InitChainUpTo.uniqueIso_restrict_refl D l (le_refl l)
  let coconeIso : (Cocone.precompose natIso.hom).obj (initialChainCoconeAt F l) ≅
      coconeAt D.functor (le_refl l) :=
    Cocone.ext (Iso.refl _) (fun x ↦ by
      have hx : x.1 ≤ l := (Set.mem_Iio.mp x.2).le
      have hnat := (initialChainRestrictIso F l).hom.naturality
        (homOfLE hx : (⟨x.1, hx⟩ : Set.Iic l) ⟶ ⟨l, memIicSelfInit⟩)
      change D.functor.map (homOfLE hx : (⟨x.1, hx⟩ : Set.Iic l) ⟶ ⟨l, memIicSelfInit⟩) ≫
          (initialChainRestrictIso F l).hom.app ⟨l, memIicSelfInit⟩ =
        (initialChainRestrictIso F l).hom.app ⟨x.1, hx⟩ ≫
          (initialChain F).map (homOfLE hx) at hnat
      rw [htop] at hnat
      replace hnat : D.functor.map (homOfLE hx : (⟨x.1, hx⟩ : Set.Iic l) ⟶ ⟨l, memIicSelfInit⟩) =
          (initialChainRestrictIso F l).hom.app ⟨x.1, hx⟩ ≫
            (initialChain F).map (homOfLE hx) :=
        (Category.comp_id _).symm.trans hnat
      dsimp only [Cocone.precompose, initialChainCoconeAt, coconeAt, natIso, NatIso.ofComponents,
        Iso.refl]
      simp only [NatTrans.comp_app]
      exact hnat.symm)
  exact ⟨(IsColimit.precomposeHomEquiv natIso (initialChainCoconeAt F l)).toFun
    (IsColimit.ofIsoColimit hL coconeIso.symm)⟩

end Papers.arxiv_1906_11166
