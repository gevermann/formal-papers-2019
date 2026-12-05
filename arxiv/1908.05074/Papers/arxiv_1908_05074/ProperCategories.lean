module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejamol P. R., P. G. Romeo, "Ideal
   categories of rings and ring of cones", arXiv:1908.05074 (v1),
   https://arxiv.org/abs/1908.05074v1.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Order.BoundedOrder.Basic

/-!
# Categories with Subobjects, Normal Categories, and Proper Categories

This module formalizes the foundational categorical and multiplicative cone theory of Sreejamol
P. R. and P. G. Romeo, *Ideal categories of rings and the ring of cones* (`arXiv:1908.05074v1`),
under standard Lean axioms.

Following Nambooripad's cross-connection framework, diagrammatic morphism composition `f · g` for
`f : a ⟶ b` and `g : b ⟶ c` corresponds directly to `CategoryTheory` composition `f ≫ g`. We
develop:
- preadditive categories with a zero object and zero morphisms factoring through the zero object;
- categories with subobjects both as wide strict-preorder subcategories `SubobjectSubcategory C`
  closed under monomorphisms and left cancellation, and as order-indexed inclusion structures
  `CategoryWithSubobjects C`, together with the equivalence between both formulations;
- retractions, split inclusions (`HasSplitInclusions`), canonical epi–inclusion factorizations
  (`IsCanonicalFactorization`, `HasCanonicalFactorizations`), uniqueness of canonical
  factorizations and images (`img`, `epiPart`), and Nambooripad's universal image property;
- cones (`Cone`), normal factorizations (`HasNormalFactorization`), normal cones (`NormalCone`),
  normal categories (`NormalCategory`), stability of normal cones under epimorphic right action,
  and the regular semigroup structure on `NormalCone C`;
- proper cones (`ProperCone`), proper categories (`ProperCategory`), right action of epimorphisms
  and epimorphic components on proper cones, the semigroup structure on `ProperCone C`,
  characterization of idempotent proper cones, and characterization of multiplicative identities
  in `ProperCone C` via top elements of the subobject order.

## Main declarations

- `Papers.arxiv_1908_05074.IsPreadditiveWithZero`,
  `Papers.arxiv_1908_05074.comp_through_isZero_eq_zero`: preadditive categories equipped with a
  zero object and factorization of zero morphisms through any zero object.
- `Papers.arxiv_1908_05074.SubobjectSubcategory`,
  `Papers.arxiv_1908_05074.CategoryWithSubobjects`,
  `Papers.arxiv_1908_05074.SubobjectSubcategory.toPartialOrder`,
  `Papers.arxiv_1908_05074.SubobjectSubcategory.toCategoryWithSubobjects`,
  `Papers.arxiv_1908_05074.CategoryWithSubobjects.toSubobjectSubcategory`: wide strict-preorder
  subobject subcategories, order-indexed subobject inclusions `incl`, and their two-way bridge.
- `Papers.arxiv_1908_05074.IsRetraction`,
  `Papers.arxiv_1908_05074.HasSplitInclusions`,
  `Papers.arxiv_1908_05074.retraction`: retractions of inclusions and chosen splittings.
- `Papers.arxiv_1908_05074.IsCanonicalFactorization`,
  `Papers.arxiv_1908_05074.IsCanonicalFactorization.obj_eq`,
  `Papers.arxiv_1908_05074.HasCanonicalFactorizations`,
  `Papers.arxiv_1908_05074.img`,
  `Papers.arxiv_1908_05074.epiPart`: canonical factorizations, uniqueness of images when
  inclusions split, image objects, epimorphic components, and composition identities.
- `Papers.arxiv_1908_05074.Cone`,
  `Papers.arxiv_1908_05074.HasNormalFactorization`,
  `Papers.arxiv_1908_05074.NormalCone`,
  `Papers.arxiv_1908_05074.NormalCategory`,
  `Papers.arxiv_1908_05074.NormalCone.star`,
  `Papers.arxiv_1908_05074.NormalCone.instSemigroup`,
  `Papers.arxiv_1908_05074.NormalCone.exists_mul_self`: cones, normal cones, normal categories,
  epimorphic star action on normal cones, and the regular semigroup of normal cones.
- `Papers.arxiv_1908_05074.ProperCone`,
  `Papers.arxiv_1908_05074.ProperCategory`,
  `Papers.arxiv_1908_05074.ProperCone.star`,
  `Papers.arxiv_1908_05074.ProperCone.starEpi`,
  `Papers.arxiv_1908_05074.ProperCone.starEpi_comp`,
  `Papers.arxiv_1908_05074.ProperCone.instSemigroup`,
  `Papers.arxiv_1908_05074.ProperCone.isIdempotentElem_iff`,
  `Papers.arxiv_1908_05074.idempotentProperCones`,
  `Papers.arxiv_1908_05074.ProperCone.topCone`,
  `Papers.arxiv_1908_05074.ProperCone.instMonoid`,
  `Papers.arxiv_1908_05074.ProperCone.exists_mul_identity_iff_exists_top`: proper cones, proper
  categories, star action compatibility, the semigroup of proper cones, idempotent proper cones,
  and unitality via top objects.

## Source correspondence

All references below point to `main.tex` (`arXiv:1908.05074v1`):
- Section 2, Definition 1 (lines 70–77): `IsPreadditiveWithZero`, `comp_through_isZero_eq_zero`,
  `exists_isZero_factorization_zero`.
- Section 2, strict preorders and categories with subobjects (lines 78–87): `SubobjectSubcategory`,
  `SubobjectSubcategory.isIso_in_P_iff_eq_and_id`, `CategoryWithSubobjects`, `IsRetraction`,
  `HasSplitInclusions`, `retraction`.
- Section 2, canonical factorizations, normal factorizations, and images (lines 88–89):
  `IsCanonicalFactorization`, `IsCanonicalFactorization.obj_eq`,
  `IsCanonicalFactorization.exists_incl_of_canonicalFactorization`, `HasCanonicalFactorizations`,
  `img`, `epiPart`, `HasNormalFactorization`.
- Section 2, cones, normal cones, and Definition 2 (lines 90–106): `Cone`, `NormalCone`,
  `NormalCone.mSet`, `NormalCategory`, `NormalCategory.toHasCanonicalFactorizations`.
- Section 2, Lemma 1 (lines 107–112): `NormalCone.star`.
- Section 2, Theorem 1 (lines 114–118): `NormalCone.instSemigroup`, `NormalCone.exists_mul_self`,
  `NormalCone.exists_inverse_pair`.
- Section 3, Definition 3 and cone diagram (lines 122–157): `ProperCone`, `ProperCone.mSet`,
  `Cone.incl_comp`, `NormalCone.toProperCone`.
- Section 3, Definition 4 (lines 158–165): `ProperCategory`, `NormalCategory.toProperCategory`.
- Section 3, Proposition 1 (lines 177–191): `ProperCone.star`, `ProperCone.starEpi`,
  `ProperCone.starEpi_comp`.
- Section 3, Theorem 2 (lines 192–207): `ProperCone.instSemigroup`, `NormalCone.toProperCone_mul`.
- Section 3, Proposition 2 (lines 208–214): `ProperCone.isIdempotentElem_iff`,
  `idempotentProperCones`.

## Formalization Notes

- In Section 2, Lemma 1 (`main.tex` lines 108–111), the codomain object of the epimorphism `f` is
  written `a` in `f : c_γ → a`, reused as the bound argument `a` in `(γ ⋆ f)(a) = γ(a) · f`, and
  then written `d` in "is a normal cone with vertex `d`". Formalized cleanly in `NormalCone.star`
  with codomain/vertex `d` and component variable `a`.
-/

@[expose] public section

namespace Papers.arxiv_1908_05074

open CategoryTheory

universe v u

/-! ### Preadditive categories with zero object -/

/-- A preadditive category equipped with a zero object (both initial and terminal), matching the
three-clause convention of a preadditive (`Ab`-)category with abelian hom-groups, bilinear
composition, and a zero object. -/
class IsPreadditiveWithZero (C : Type u) [Category.{v} C] [Preadditive C] : Prop
    extends Limits.HasZeroObject C

/-- In a preadditive category, the composite `a ⟶ z ⟶ b` of the unique morphisms through any zero
object `z` coincides with the additive zero morphism `0 : a ⟶ b`. -/
theorem comp_through_isZero_eq_zero {C : Type u} [Category.{v} C] [Preadditive C]
    {z : C} (hz : Limits.IsZero z) (a b : C) :
    hz.from_ a ≫ hz.to_ b = (0 : a ⟶ b) := by
  rw [hz.from_eq (0 : a ⟶ z), Limits.zero_comp]

/-- In a preadditive category with a zero object, every hom-set has a zero morphism factoring
uniquely through a zero object. -/
theorem exists_isZero_factorization_zero {C : Type u} [Category.{v} C] [Preadditive C]
    [IsPreadditiveWithZero C] (a b : C) :
    ∃ (z : C) (hz : Limits.IsZero z), hz.from_ a ≫ hz.to_ b = (0 : a ⟶ b) :=
  let ⟨z, hz⟩ := (inferInstance : Limits.HasZeroObject C).zero
  ⟨z, hz, comp_through_isZero_eq_zero hz a b⟩

/-! ### Categories with subobjects: wide subcategory and order-indexed formulations -/

/-- A wide subcategory `P` of `C` equipping `(C, P)` with the structure of a category with
subobjects: `P` contains all identities, is closed under composition, is a strict preorder (at most
one morphism in `P` between any two objects and anti-symmetric), consists of monomorphisms in `C`,
and satisfies left-factor closure (`h ≫ g ∈ P` and `g ∈ P` imply `h ∈ P`). -/
structure SubobjectSubcategory (C : Type u) [Category.{v} C] where
  /-- The class of inclusion morphisms defining the wide subcategory `P`. -/
  P : MorphismProperty C
  /-- Every object of `C` belongs to `P` via its identity morphism. -/
  contains_id : ∀ (a : C), P (𝟙 a)
  /-- Inclusion morphisms are closed under composition. -/
  comp_mem : ∀ {a b c : C} {f : a ⟶ b} {g : b ⟶ c}, P f → P g → P (f ≫ g)
  /-- Between any two objects there is at most one morphism in `P` (preorder condition). -/
  subsingleton_hom : ∀ {a b : C} {f g : a ⟶ b}, P f → P g → f = g
  /-- Mutual morphisms in `P` force object equality (strict preorder condition). -/
  eq_of_mem_of_mem : ∀ {a b : C} {f : a ⟶ b} {g : b ⟶ a}, P f → P g → a = b
  /-- Every morphism in `P` is a monomorphism in `C`. -/
  mono_of_mem : ∀ {a b : C} {f : a ⟶ b}, P f → Mono f
  /-- Left-factor closure: if `h ≫ g` and `g` lie in `P`, then `h` lies in `P`. -/
  of_comp_mem : ∀ {a b c : C} {h : a ⟶ b} {g : b ⟶ c}, P (h ≫ g) → P g → P h

namespace SubobjectSubcategory

variable {C : Type u} [Category.{v} C] (S : SubobjectSubcategory C)

/-- In a strict-preorder subobject subcategory `S`, a morphism `f` in `S.P` is an isomorphism in
`C` if and only if its domain and codomain are equal and `f` is the identity morphism. -/
theorem isIso_in_P_iff_eq_and_id {a b : C} {f : a ⟶ b} (hf : S.P f) :
    IsIso f ↔ ∃ h : a = b, f = eqToHom h := by
  refine ⟨fun hIso ↦ ?_, ?_⟩
  · have hinvP : S.P (inv f) := S.of_comp_mem ((IsIso.inv_hom_id f).symm ▸ S.contains_id b) hf
    obtain rfl := S.eq_of_mem_of_mem hf hinvP
    exact ⟨rfl, S.subsingleton_hom hf (S.contains_id a)⟩
  · rintro ⟨rfl, rfl⟩
    simp only [eqToHom_refl]
    infer_instance

/-- Every `eqToHom` morphism belongs to `S.P`. -/
theorem eqToHom_mem {a b : C} (h : a = b) : S.P (eqToHom h) := by
  subst h
  simpa only [eqToHom_refl] using S.contains_id a

/-- The partial order on objects of `C` induced by a `SubobjectSubcategory`: `a ≤ b` holds if and
only if there exists a morphism `f : a ⟶ b` in `S.P`. -/
@[instance_reducible]
def toPartialOrder : PartialOrder C where
  le a b := ∃ f : a ⟶ b, S.P f
  le_refl a := ⟨𝟙 a, S.contains_id a⟩
  le_trans _ _ _ := fun ⟨f, hf⟩ ⟨g, hg⟩ ↦ ⟨f ≫ g, S.comp_mem hf hg⟩
  le_antisymm _ _ := fun ⟨f, hf⟩ ⟨g, hg⟩ ↦ S.eq_of_mem_of_mem hf hg

end SubobjectSubcategory

/-- Order-indexed formulation of a category with subobjects on a category `C` equipped with a
partial order on objects: each relation `a ≤ b` carries a canonical monomorphism `incl hab : a ⟶ b`
functorial with respect to reflexivity and transitivity and closed under left cancellation. -/
class CategoryWithSubobjects (C : Type u) [Category.{v} C] [PartialOrder C] where
  /-- The inclusion morphism `j(a, b) : a ⟶ b` associated with `a ≤ b`. -/
  incl : ∀ {a b : C}, a ≤ b → (a ⟶ b)
  /-- The inclusion `j(a, a)` is the identity morphism `𝟙 a`. -/
  incl_refl : ∀ (a : C), incl (le_refl a) = 𝟙 a
  /-- Inclusions compose according to transitivity of `≤`. -/
  incl_trans : ∀ {a b c : C} (hab : a ≤ b) (hbc : b ≤ c),
    incl hab ≫ incl hbc = incl (hab.trans hbc)
  /-- Every inclusion `j(a, b)` is a monomorphism in `C`. -/
  mono_incl : ∀ {a b : C} (hab : a ≤ b), Mono (incl hab)
  /-- Left-factor closure: if `h ≫ j(b, c) = j(a, c)`, then `a ≤ b` and `h = j(a, b)`. -/
  of_comp_incl : ∀ {a b c : C} {h : a ⟶ b} (hbc : b ≤ c) (hac : a ≤ c),
    h ≫ incl hbc = incl hac → ∃ hab : a ≤ b, h = incl hab

export CategoryWithSubobjects (incl)

section CategoryWithSubobjectsAPI

variable {C : Type u} [Category.{v} C] [PartialOrder C] [CategoryWithSubobjects C]

@[simp, grind =]
theorem incl_refl (a : C) : incl (le_refl a) = 𝟙 a :=
  CategoryWithSubobjects.incl_refl a

@[simp, reassoc, grind =]
theorem incl_trans {a b c : C} (hab : a ≤ b) (hbc : b ≤ c) :
    incl hab ≫ incl hbc = incl (hab.trans hbc) :=
  CategoryWithSubobjects.incl_trans hab hbc

/-- Every inclusion morphism `incl hab` is a monomorphism. -/
instance instMonoIncl {a b : C} (hab : a ≤ b) : Mono (incl hab) :=
  CategoryWithSubobjects.mono_incl hab

/-- If `a = b`, the inclusion `incl hab` coincides with `eqToHom h`. -/
theorem incl_eq_eqToHom {a b : C} (hab : a ≤ b) (h : a = b) : incl hab = eqToHom h := by
  subst h; simp only [incl_refl, eqToHom_refl]

@[simp, grind =]
theorem eqToHom_comp_incl {a a' b : C} (ha : a = a') (h : a' ≤ b) :
    eqToHom ha ≫ incl h = incl (ha ▸ h) := by
  subst ha; simp only [eqToHom_refl, Category.id_comp]

@[simp, grind =]
theorem incl_comp_eqToHom {a b b' : C} (h : a ≤ b) (hb : b = b') :
    incl h ≫ eqToHom hb = incl (hb ▸ h) := by
  subst hb; simp only [eqToHom_refl, Category.comp_id]

/-- An inclusion morphism `incl hab` is an isomorphism only when `a = b`. -/
theorem eq_of_incl_isIso {a b : C} {hab : a ≤ b} (hIso : IsIso (incl hab)) : a = b := by
  have hcomp : inv (incl hab) ≫ incl hab = incl (le_refl b) := by rw [IsIso.inv_hom_id, incl_refl]
  exact hab.antisymm (CategoryWithSubobjects.of_comp_incl hab (le_refl b) hcomp).1

/-- An inclusion `incl hab` is an isomorphism if and only if `a = b`. -/
@[simp, grind =]
theorem isIso_incl_iff {a b : C} (hab : a ≤ b) : IsIso (incl hab) ↔ a = b :=
  ⟨eq_of_incl_isIso, fun h ↦ h ▸ incl_refl a ▸ inferInstance⟩

end CategoryWithSubobjectsAPI

/-- Constructing a `SubobjectSubcategory C` from `[CategoryWithSubobjects C]`: a morphism belongs
to `P` if and only if it is of the form `incl hab` for some `hab : a ≤ b`. -/
def CategoryWithSubobjects.toSubobjectSubcategory (C : Type u) [Category.{v} C] [PartialOrder C]
    [CategoryWithSubobjects C] : SubobjectSubcategory C where
  P := fun {a b} f ↦ ∃ hab : a ≤ b, f = incl hab
  contains_id a := ⟨le_refl a, (incl_refl a).symm⟩
  comp_mem := fun ⟨hab, h₁⟩ ⟨hbc, h₂⟩ ↦ ⟨hab.trans hbc, by rw [h₁, h₂, incl_trans]⟩
  subsingleton_hom := fun ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ h₁.trans h₂.symm
  eq_of_mem_of_mem := fun ⟨hab, _⟩ ⟨hba, _⟩ ↦ hab.antisymm hba
  mono_of_mem := fun ⟨hab, h⟩ ↦ h ▸ inferInstance
  of_comp_mem := fun ⟨hac, hhac⟩ ⟨hbc, h⟩ ↦
    CategoryWithSubobjects.of_comp_incl hbc hac (h ▸ hhac)

@[simp, grind =]
theorem CategoryWithSubobjects.mem_toSubobjectSubcategory_iff {C : Type u} [Category.{v} C]
    [PartialOrder C] [CategoryWithSubobjects C] {a b : C} (f : a ⟶ b) :
    (CategoryWithSubobjects.toSubobjectSubcategory C).P f ↔ ∃ hab : a ≤ b, f = incl hab :=
  Iff.rfl

/-- Constructing an order-indexed `CategoryWithSubobjects C` from a wide strict-preorder
`SubobjectSubcategory C` with respect to its induced partial order `S.toPartialOrder`. -/
@[instance_reducible]
noncomputable def SubobjectSubcategory.toCategoryWithSubobjects {C : Type u} [Category.{v} C]
    (S : SubobjectSubcategory C) : @CategoryWithSubobjects C _ S.toPartialOrder := by
  let _ : PartialOrder C := S.toPartialOrder
  exact
    { incl := fun hab ↦ hab.choose
      incl_refl := fun a ↦ S.subsingleton_hom (le_refl a).choose_spec (S.contains_id a)
      incl_trans := fun hab hbc ↦
        S.subsingleton_hom (S.comp_mem hab.choose_spec hbc.choose_spec)
          (hab.trans hbc).choose_spec
      mono_incl := fun hab ↦ S.mono_of_mem hab.choose_spec
      of_comp_incl := fun {a b c h} hbc hac hhac ↦ by
        have hhP : S.P h := S.of_comp_mem (hhac ▸ hac.choose_spec) hbc.choose_spec
        exact ⟨⟨h, hhP⟩, S.subsingleton_hom hhP (⟨h, hhP⟩ : a ≤ b).choose_spec⟩ }

/-- Under `S.toCategoryWithSubobjects`, the recovered subobject morphism property coincides with
`S.P`. -/
theorem SubobjectSubcategory.mem_P_iff_exists_incl {C : Type u} [Category.{v} C]
    (S : SubobjectSubcategory C) {a b : C} (f : a ⟶ b) :
    S.P f ↔ ∃ hab : @LE.le C S.toPartialOrder.toLE a b,
      f = @CategoryWithSubobjects.incl C _ S.toPartialOrder S.toCategoryWithSubobjects a b hab := by
  let _ : PartialOrder C := S.toPartialOrder
  let _ : CategoryWithSubobjects C := S.toCategoryWithSubobjects
  exact ⟨fun hf ↦ ⟨⟨f, hf⟩, S.subsingleton_hom hf (⟨f, hf⟩ : a ≤ b).choose_spec⟩,
    fun ⟨hab, h⟩ ↦ h ▸ hab.choose_spec⟩

/-! ### Retractions and split inclusions -/

section Retractions

variable {C : Type u} [Category.{v} C] [PartialOrder C] [CategoryWithSubobjects C]

/-- A morphism `e : b ⟶ a` is a retraction of the inclusion `incl hab : a ⟶ b` when
`incl hab ≫ e = 𝟙 a`. -/
def IsRetraction {a b : C} (hab : a ≤ b) (e : b ⟶ a) : Prop := incl hab ≫ e = 𝟙 a

theorem isRetraction_def {a b : C} (hab : a ≤ b) (e : b ⟶ a) :
    IsRetraction hab e = (incl hab ≫ e = 𝟙 a) := rfl

@[simp, grind =]
theorem isRetraction_iff {a b : C} {hab : a ≤ b} {e : b ⟶ a} :
    IsRetraction hab e ↔ incl hab ≫ e = 𝟙 a := Iff.rfl

/-- Every retraction `e : b ⟶ a` of an inclusion `incl hab` is an epimorphism in `C`. -/
theorem IsRetraction.epi {a b : C} {hab : a ≤ b} {e : b ⟶ a} (he : IsRetraction hab e) : Epi e :=
  (SplitEpi.mk (incl hab) he).epi

/-- The identity morphism `𝟙 a` is a retraction of the reflexive inclusion `incl (le_refl a)`. -/
theorem isRetraction_refl (a : C) : IsRetraction (le_refl a) (𝟙 a) := by
  simp only [isRetraction_iff, incl_refl, Category.id_comp]

/-- The only retraction of `incl (le_refl a)` is the identity morphism `𝟙 a`. -/
theorem eq_id_of_isRetraction_refl {a : C} {e : a ⟶ a} (he : IsRetraction (le_refl a) e) :
    e = 𝟙 a := by
  simpa only [isRetraction_iff, incl_refl, Category.id_comp] using he

/-- Any retraction of an inclusion `incl hab` with `a = b` equals `eqToHom h.symm`. -/
theorem IsRetraction.eq_eqToHom_of_eq {a b : C} {hab : a ≤ b} {e : b ⟶ a}
    (he : IsRetraction hab e) (h : a = b) : e = eqToHom h.symm := by
  subst h; simpa only [eqToHom_refl] using eq_id_of_isRetraction_refl he

/-- Retractions compose contravariantly along chains `a ≤ b ≤ c`. -/
theorem IsRetraction.comp {a b c : C} {hab : a ≤ b} {hbc : b ≤ c} {e₁ : b ⟶ a} {e₂ : c ⟶ b}
    (he₁ : IsRetraction hab e₁) (he₂ : IsRetraction hbc e₂) :
    IsRetraction (hab.trans hbc) (e₂ ≫ e₁) := by
  rw [isRetraction_iff, ← incl_trans hab hbc, Category.assoc, ← Category.assoc (incl hbc),
    he₂, Category.id_comp, he₁]

end Retractions

/-- A category with subobjects has split inclusions when every inclusion `incl hab : a ⟶ b`
admits at least one retraction `e : b ⟶ a`. -/
class HasSplitInclusions (C : Type u) [Category.{v} C] [PartialOrder C]
    [CategoryWithSubobjects C] : Prop where
  /-- Every inclusion `a ≤ b` admits a retraction `b ⟶ a`. -/
  exists_retraction : ∀ {a b : C} (hab : a ≤ b), ∃ e : b ⟶ a, IsRetraction hab e

section SplitInclusionsAPI

variable {C : Type u} [Category.{v} C] [PartialOrder C] [CategoryWithSubobjects C]
  [HasSplitInclusions C]

/-- A chosen retraction `e(b, a) : b ⟶ a` splitting the inclusion `incl hab : a ⟶ b`. -/
noncomputable def retraction {a b : C} (hab : a ≤ b) : b ⟶ a :=
  (HasSplitInclusions.exists_retraction hab).choose

/-- The chosen morphism `retraction hab` is a retraction of `incl hab`. -/
theorem isRetraction_retraction {a b : C} (hab : a ≤ b) : IsRetraction hab (retraction hab) :=
  (HasSplitInclusions.exists_retraction hab).choose_spec

@[simp, reassoc, grind =]
theorem incl_comp_retraction {a b : C} (hab : a ≤ b) : incl hab ≫ retraction hab = 𝟙 a :=
  isRetraction_retraction hab

/-- Every chosen retraction `retraction hab` is an epimorphism. -/
instance instEpiRetraction {a b : C} (hab : a ≤ b) : Epi (retraction hab) :=
  (isRetraction_retraction hab).epi

/-- Every inclusion in a category with split inclusions is a split monomorphism. -/
instance instIsSplitMonoIncl {a b : C} (hab : a ≤ b) : IsSplitMono (incl hab) :=
  IsSplitMono.mk' { retraction := retraction hab, id := incl_comp_retraction hab }

@[simp, grind =]
theorem retraction_refl (a : C) : retraction (le_refl a) = 𝟙 a :=
  eq_id_of_isRetraction_refl (isRetraction_retraction (le_refl a))

end SplitInclusionsAPI

/-! ### Canonical factorizations, uniqueness, and images -/

section CanonicalFactorizationPred

variable {C : Type u} [Category.{v} C] [PartialOrder C] [CategoryWithSubobjects C]

/-- A canonical factorization of `f : a ⟶ b` through a subobject `hc : c ≤ b` is an epimorphism
`q : a ⟶ c` satisfying `q ≫ incl hc = f`. -/
def IsCanonicalFactorization {a b c : C} (f : a ⟶ b) (hc : c ≤ b) (q : a ⟶ c) : Prop :=
  Epi q ∧ q ≫ incl hc = f

theorem isCanonicalFactorization_def {a b c : C} (f : a ⟶ b) (hc : c ≤ b) (q : a ⟶ c) :
    IsCanonicalFactorization f hc q = (Epi q ∧ q ≫ incl hc = f) := rfl

@[simp, grind =]
theorem isCanonicalFactorization_iff {a b c : C} {f : a ⟶ b} {hc : c ≤ b} {q : a ⟶ c} :
    IsCanonicalFactorization f hc q ↔ Epi q ∧ q ≫ incl hc = f := Iff.rfl

/-- The first component `q` of a canonical factorization `IsCanonicalFactorization f hc q` is an
epimorphism. -/
theorem IsCanonicalFactorization.epi {a b c : C} {f : a ⟶ b} {hc : c ≤ b} {q : a ⟶ c}
    (hf : IsCanonicalFactorization f hc q) : Epi q := hf.1

/-- A canonical factorization `IsCanonicalFactorization f hc q` satisfies `q ≫ incl hc = f`. -/
theorem IsCanonicalFactorization.fac {a b c : C} {f : a ⟶ b} {hc : c ≤ b} {q : a ⟶ c}
    (hf : IsCanonicalFactorization f hc q) : q ≫ incl hc = f := hf.2

/-- When inclusions split, any two canonical factorizations `f = q₁ ≫ incl hc₁` and
`f = q₂ ≫ incl hc₂` satisfy `c₁ ≤ c₂`. -/
theorem IsCanonicalFactorization.le_of_isCanonicalFactorization [HasSplitInclusions C]
    {a b c₁ c₂ : C} {f : a ⟶ b} {hc₁ : c₁ ≤ b} {q₁ : a ⟶ c₁} {hc₂ : c₂ ≤ b} {q₂ : a ⟶ c₂}
    (hf₁ : IsCanonicalFactorization f hc₁ q₁) (hf₂ : IsCanonicalFactorization f hc₂ q₂) :
    c₁ ≤ c₂ := by
  have hq₁ : Epi q₁ := hf₁.epi
  let h : c₁ ⟶ c₂ := incl hc₁ ≫ retraction hc₂
  have hcomp : q₁ ≫ (h ≫ incl hc₂) = q₁ ≫ incl hc₁ := by
    calc
      q₁ ≫ (h ≫ incl hc₂) = (q₁ ≫ incl hc₁) ≫ retraction hc₂ ≫ incl hc₂ := by
        simp only [h, Category.assoc]
      _ = q₂ ≫ (incl hc₂ ≫ retraction hc₂) ≫ incl hc₂ := by
        rw [hf₁.fac, ← hf₂.fac, Category.assoc, Category.assoc]
      _ = q₁ ≫ incl hc₁ := by rw [incl_comp_retraction, Category.id_comp, hf₂.fac, hf₁.fac]
  exact (CategoryWithSubobjects.of_comp_incl hc₂ hc₁ ((cancel_epi q₁).mp hcomp)).1

/-- Uniqueness of the image object in canonical factorizations when inclusions split: if
`IsCanonicalFactorization f hc₁ q₁` and `IsCanonicalFactorization f hc₂ q₂`, then `c₁ = c₂`. -/
theorem IsCanonicalFactorization.obj_eq [HasSplitInclusions C]
    {a b c₁ c₂ : C} {f : a ⟶ b} {hc₁ : c₁ ≤ b} {q₁ : a ⟶ c₁} {hc₂ : c₂ ≤ b} {q₂ : a ⟶ c₂}
    (hf₁ : IsCanonicalFactorization f hc₁ q₁) (hf₂ : IsCanonicalFactorization f hc₂ q₂) :
    c₁ = c₂ :=
  (hf₁.le_of_isCanonicalFactorization hf₂).antisymm (hf₂.le_of_isCanonicalFactorization hf₁)

/-- Uniqueness of the epimorphic component in canonical factorizations when inclusions split. -/
theorem IsCanonicalFactorization.hom_eq [HasSplitInclusions C]
    {a b c₁ c₂ : C} {f : a ⟶ b} {hc₁ : c₁ ≤ b} {q₁ : a ⟶ c₁} {hc₂ : c₂ ≤ b} {q₂ : a ⟶ c₂}
    (hf₁ : IsCanonicalFactorization f hc₁ q₁) (hf₂ : IsCanonicalFactorization f hc₂ q₂) :
    q₁ ≫ eqToHom (hf₁.obj_eq hf₂) = q₂ := by
  obtain rfl : c₁ = c₂ := hf₁.obj_eq hf₂
  simp only [eqToHom_refl, Category.comp_id]
  exact (cancel_mono (incl hc₁)).mp (hf₁.fac.trans hf₂.fac.symm)

/-- Nambooripad's universal image property: when inclusions split, any canonical factorization
`f = x ≫ incl hc` dominates any other canonical factorization `f = y ≫ incl hc'` via an inclusion
`incl hcc'` satisfying `y = x ≫ incl hcc'`. -/
theorem IsCanonicalFactorization.exists_incl_of_canonicalFactorization [HasSplitInclusions C]
    {a b c c' : C} {f : a ⟶ b} {hc : c ≤ b} {x : a ⟶ c} {hc' : c' ≤ b} {y : a ⟶ c'}
    (hx : IsCanonicalFactorization f hc x) (hy : IsCanonicalFactorization f hc' y) :
    ∃ hcc' : c ≤ c', y = x ≫ incl hcc' := by
  obtain rfl : c = c' := hx.obj_eq hy
  refine ⟨le_refl c, ?_⟩
  rw [incl_refl, Category.comp_id]
  simpa only [eqToHom_refl, Category.comp_id] using (hx.hom_eq hy).symm

end CanonicalFactorizationPred

/-- A category with subobjects has canonical factorizations when every morphism `f : a ⟶ b`
factors as `q ≫ incl hc` for some subobject `c ≤ b` and epimorphism `q : a ⟶ c`. -/
class HasCanonicalFactorizations (C : Type u) [Category.{v} C] [PartialOrder C]
    [CategoryWithSubobjects C] : Prop where
  /-- Every morphism admits a canonical epi–inclusion factorization. -/
  exists_canonicalFactorization :
    ∀ {a b : C} (f : a ⟶ b), ∃ (c : C) (hc : c ≤ b) (q : a ⟶ c), IsCanonicalFactorization f hc q

section CanonicalFactorizations

variable {C : Type u} [Category.{v} C] [PartialOrder C] [CategoryWithSubobjects C]

section ChosenFactorization

variable [HasCanonicalFactorizations C]

/-- The image subobject `im f ≤ b` of a morphism `f : a ⟶ b` (unique whenever inclusions split). -/
noncomputable def img {a b : C} (f : a ⟶ b) : C :=
  (HasCanonicalFactorizations.exists_canonicalFactorization f).choose

/-- The image `img f` of `f : a ⟶ b` is a subobject of the codomain `b`. -/
theorem img_le {a b : C} (f : a ⟶ b) : img f ≤ b :=
  (HasCanonicalFactorizations.exists_canonicalFactorization f).choose_spec.choose

/-- The epimorphic component `f^o : a ⟶ img f` in the canonical factorization of `f`. -/
noncomputable def epiPart {a b : C} (f : a ⟶ b) : a ⟶ img f :=
  (HasCanonicalFactorizations.exists_canonicalFactorization f).choose_spec.choose_spec.choose

/-- `(img_le f, epiPart f)` is a canonical factorization of `f`. -/
theorem isCanonicalFactorization_epiPart {a b : C} (f : a ⟶ b) :
    IsCanonicalFactorization f (img_le f) (epiPart f) :=
  (HasCanonicalFactorizations.exists_canonicalFactorization f).choose_spec.choose_spec.choose_spec

/-- The epimorphic component `epiPart f` is an epimorphism. -/
instance epi_epiPart {a b : C} (f : a ⟶ b) : Epi (epiPart f) :=
  (isCanonicalFactorization_epiPart f).epi

/-- The canonical factorization identity `f^o ≫ j(im f, b) = f`. -/
@[simp, reassoc, grind =]
theorem epiPart_comp_incl {a b : C} (f : a ⟶ b) : epiPart f ≫ incl (img_le f) = f :=
  (isCanonicalFactorization_epiPart f).fac

/-- Cast-free composition of `epiPart f` with a further inclusion `b ≤ d`. -/
theorem epiPart_comp_incl_of_le {a b d : C} (f : a ⟶ b) (hbd : b ≤ d) :
    epiPart f ≫ incl ((img_le f).trans hbd) = f ≫ incl hbd := by
  rw [← incl_trans (img_le f) hbd, ← Category.assoc, epiPart_comp_incl]

@[simp, grind =]
theorem img_comp_eqToHom {a b c : C} (f : a ⟶ b) (h : b = c) : img (f ≫ eqToHom h) = img f := by
  subst h; simp only [eqToHom_refl, Category.comp_id]

/-- Postcomposing `f` with `eqToHom h` shifts `epiPart f` by `eqToHom` along the image
equality `img (f ≫ eqToHom h) = img f`. -/
theorem epiPart_comp_eqToHom {a b c : C} (f : a ⟶ b) (h : b = c) :
    epiPart (f ≫ eqToHom h) = epiPart f ≫ eqToHom (img_comp_eqToHom f h).symm := by
  subst h
  refine (cancel_mono (incl (img_le (f ≫ eqToHom (rfl : b = b))))).mp ?_
  rw [epiPart_comp_incl, Category.assoc, eqToHom_comp_incl, epiPart_comp_incl,
    eqToHom_refl, Category.comp_id]

end ChosenFactorization

section UniqueImages

variable [HasSplitInclusions C] [HasCanonicalFactorizations C]

/-- Any canonical factorization `f = q ≫ incl hc` forces `img f = c`. -/
theorem img_eq_of_isCanonicalFactorization {a b c : C} {f : a ⟶ b} {hc : c ≤ b} {q : a ⟶ c}
    (hf : IsCanonicalFactorization f hc q) : img f = c :=
  (isCanonicalFactorization_epiPart f).obj_eq hf

/-- Any canonical factorization `f = q ≫ incl hc` determines `epiPart f` uniquely as
`q ≫ eqToHom (img_eq_of_isCanonicalFactorization hf).symm`. -/
theorem epiPart_eq_of_isCanonicalFactorization {a b c : C} {f : a ⟶ b} {hc : c ≤ b} {q : a ⟶ c}
    (hf : IsCanonicalFactorization f hc q) :
    epiPart f = q ≫ eqToHom (img_eq_of_isCanonicalFactorization hf).symm :=
  (hf.hom_eq (isCanonicalFactorization_epiPart f)).symm

/-- Cast-free characterization of `epiPart f` when the subobject equals `img f`. -/
theorem epiPart_eq_of_isCanonicalFactorization_self {a b : C} {f : a ⟶ b} {q : a ⟶ img f}
    (hf : IsCanonicalFactorization f (img_le f) q) : epiPart f = q := by
  simpa only [eqToHom_refl, Category.comp_id] using epiPart_eq_of_isCanonicalFactorization hf

@[simp, grind =]
theorem img_id (a : C) : img (𝟙 a) = a :=
  img_eq_of_isCanonicalFactorization (hc := le_refl a) (q := 𝟙 a)
    ⟨inferInstance, by simp only [incl_refl, Category.comp_id]⟩

/-- When inclusions split, `epiPart (𝟙 a)` equals `eqToHom (img_id a).symm`. -/
theorem epiPart_id (a : C) : epiPart (𝟙 a) = eqToHom (img_id a).symm := by
  have hf : IsCanonicalFactorization (𝟙 a) (le_refl a) (𝟙 a) :=
    ⟨inferInstance, by simp only [incl_refl, Category.comp_id]⟩
  simpa only [Category.id_comp] using epiPart_eq_of_isCanonicalFactorization hf

@[simp, grind =]
theorem img_eqToHom {a b : C} (h : a = b) : img (eqToHom h) = b := by
  subst h; simpa only [eqToHom_refl] using img_id a

/-- When inclusions split, `epiPart (eqToHom h)` equals `eqToHom` from `a` to `img (eqToHom h)`. -/
theorem epiPart_eqToHom {a b : C} (h : a = b) :
    epiPart (eqToHom h) = eqToHom (h.trans (img_eqToHom h).symm) := by
  subst h; simpa only [eqToHom_refl] using epiPart_id a

@[simp, grind =]
theorem img_incl {a b : C} (hab : a ≤ b) : img (incl hab) = a :=
  img_eq_of_isCanonicalFactorization (hc := hab) (q := 𝟙 a) ⟨inferInstance, Category.id_comp _⟩

/-- When inclusions split, `epiPart (incl hab)` equals `eqToHom (img_incl hab).symm`. -/
theorem epiPart_incl {a b : C} (hab : a ≤ b) :
    epiPart (incl hab) = eqToHom (img_incl hab).symm := by
  have hf : IsCanonicalFactorization (incl hab) hab (𝟙 a) := ⟨inferInstance, Category.id_comp _⟩
  simpa only [Category.id_comp] using epiPart_eq_of_isCanonicalFactorization hf

/-- Every epimorphism `f : a ⟶ b` has image equal to its codomain `b`. -/
theorem img_eq_self_of_epi {a b : C} (f : a ⟶ b) [Epi f] : img f = b :=
  img_eq_of_isCanonicalFactorization (hc := le_refl b) (q := f)
    ⟨inferInstance, by simp only [incl_refl, Category.comp_id]⟩

/-- The image `img f` equals the codomain `b` if and only if `f : a ⟶ b` is an epimorphism. -/
theorem img_eq_codomain_iff_epi {a b : C} (f : a ⟶ b) : img f = b ↔ Epi f :=
  ⟨fun h ↦ by
    rw [← epiPart_comp_incl f, incl_eq_eqToHom (img_le f) h]
    exact epi_comp (epiPart f) (eqToHom h),
   fun _ ↦ img_eq_self_of_epi f⟩

/-- When `f : a ⟶ b` is an epimorphism, its epimorphic component `epiPart f` is `f` composed with
`eqToHom (img_eq_self_of_epi f).symm`. -/
theorem epiPart_of_epi {a b : C} (f : a ⟶ b) [Epi f] :
    epiPart f = f ≫ eqToHom (img_eq_self_of_epi f).symm :=
  epiPart_eq_of_isCanonicalFactorization (hc := le_refl b)
    ⟨inferInstance, by simp only [incl_refl, Category.comp_id]⟩

@[simp, grind =]
theorem img_epiPart {a b : C} (f : a ⟶ b) : img (epiPart f) = img f :=
  img_eq_self_of_epi (epiPart f)

/-- When inclusions split, `epiPart` is idempotent up to `eqToHom (img_epiPart f).symm`. -/
theorem epiPart_epiPart {a b : C} (f : a ⟶ b) :
    epiPart (epiPart f) = epiPart f ≫ eqToHom (img_epiPart f).symm :=
  epiPart_of_epi (epiPart f)

/-- Monotonicity of images under precomposition: `img (f ≫ g) ≤ img g`. -/
theorem img_comp_le {a b c : C} (f : a ⟶ b) (g : b ⟶ c) : img (f ≫ g) ≤ img g := by
  have hfac : IsCanonicalFactorization (f ≫ g)
      ((img_le (f ≫ epiPart g)).trans (img_le g)) (epiPart (f ≫ epiPart g)) :=
    ⟨inferInstance, by
      rw [← incl_trans (img_le (f ≫ epiPart g)) (img_le g), ← Category.assoc,
        epiPart_comp_incl, Category.assoc, epiPart_comp_incl]⟩
  exact (img_eq_of_isCanonicalFactorization hfac) ▸ img_le (f ≫ epiPart g)

/-- Precomposing with an epimorphism preserves the image subobject: `img (f ≫ g) = img g`. -/
@[simp, grind =]
theorem img_epi_comp {a b c : C} (f : a ⟶ b) [Epi f] (g : b ⟶ c) : img (f ≫ g) = img g :=
  img_eq_of_isCanonicalFactorization (hc := img_le g) (q := f ≫ epiPart g)
    ⟨epi_comp f (epiPart g), by rw [Category.assoc, epiPart_comp_incl]⟩

/-- Formula for the epimorphic component of `f ≫ g` when `f` is an epimorphism:
`(f ≫ g)^o = f ≫ g^o` up to `img (f ≫ g) = img g`. -/
theorem epiPart_epi_comp {a b c : C} (f : a ⟶ b) [Epi f] (g : b ⟶ c) :
    epiPart (f ≫ g) = (f ≫ epiPart g) ≫ eqToHom (img_epi_comp f g).symm :=
  epiPart_eq_of_isCanonicalFactorization (hc := img_le g)
    ⟨epi_comp f (epiPart g), by rw [Category.assoc, epiPart_comp_incl]⟩

/-- Postcomposing with an inclusion preserves the image subobject:
`img (f ≫ incl hbc) = img f`. -/
@[simp, grind =]
theorem img_comp_incl {a b c : C} (f : a ⟶ b) (hbc : b ≤ c) : img (f ≫ incl hbc) = img f :=
  img_eq_of_isCanonicalFactorization (hc := (img_le f).trans hbc) (q := epiPart f)
    ⟨inferInstance, by rw [← incl_trans (img_le f) hbc, ← Category.assoc, epiPart_comp_incl]⟩

/-- Formula for the epimorphic component when postcomposing with an inclusion:
`(f ≫ incl hbc)^o = f^o` up to `img (f ≫ incl hbc) = img f`. -/
theorem epiPart_comp_incl_post {a b c : C} (f : a ⟶ b) (hbc : b ≤ c) :
    epiPart (f ≫ incl hbc) = epiPart f ≫ eqToHom (img_comp_incl f hbc).symm :=
  epiPart_eq_of_isCanonicalFactorization (hc := (img_le f).trans hbc)
    ⟨inferInstance, by rw [← incl_trans (img_le f) hbc, ← Category.assoc, epiPart_comp_incl]⟩

/-- Canonical factorization of a composite `f ≫ g`: its image coincides with the image of
`incl (img_le f) ≫ g`. -/
theorem img_comp_eq_img_incl_comp {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    img (f ≫ g) = img (incl (img_le f) ≫ g) := by
  conv_lhs => rw [← epiPart_comp_incl f, Category.assoc]
  exact img_epi_comp (epiPart f) (incl (img_le f) ≫ g)

/-- Canonical epimorphic component of a composite `f ≫ g`:
`(f ≫ g)^o = f^o ≫ (j(im f, b) ≫ g)^o` up to `img_comp_eq_img_incl_comp`. -/
theorem epiPart_comp_eq_epiPart_comp_epiPart {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    epiPart (f ≫ g) =
      epiPart f ≫ epiPart (incl (img_le f) ≫ g) ≫
        eqToHom (img_comp_eq_img_incl_comp f g).symm := by
  have hfac : IsCanonicalFactorization (f ≫ g) (img_le (incl (img_le f) ≫ g))
      (epiPart f ≫ epiPart (incl (img_le f) ≫ g)) :=
    ⟨epi_comp _ _, by rw [Category.assoc, epiPart_comp_incl, ← Category.assoc, epiPart_comp_incl]⟩
  simpa only [Category.assoc] using epiPart_eq_of_isCanonicalFactorization hfac

end UniqueImages

end CanonicalFactorizations

/-! ### Cones, normal factorizations, normal cones, and normal categories -/

/-- A cone `γ` in a small category `C` with subobjects consists of a vertex `c_γ : C` and a family
of components `γ(a) : a ⟶ c_γ` compatible with all inclusions `j(a, b) ≫ γ(b) = γ(a)`. -/
structure Cone (C : Type u) [SmallCategory C] [PartialOrder C] [CategoryWithSubobjects C] where
  /-- The vertex `c_γ` of the cone `γ`. -/
  vertex : C
  /-- The component morphism `γ(a) : a ⟶ vertex` at each object `a : C`. -/
  component : ∀ (a : C), a ⟶ vertex
  /-- Compatibility with subobject inclusions: `j(a, b) ≫ γ(b) = γ(a)` for `a ≤ b`. -/
  incl_comp : ∀ {a b : C} (hab : a ≤ b), incl hab ≫ component b = component a

section ConeAndNormalFactorization

variable {C : Type u} [SmallCategory C] [PartialOrder C] [CategoryWithSubobjects C]

namespace Cone

@[simp, reassoc, grind =]
theorem incl_comp_component (γ : Cone C) {a b : C} (hab : a ≤ b) :
    incl hab ≫ γ.component b = γ.component a :=
  γ.incl_comp hab

/-- Extensionality for cones: two cones `γ₁` and `γ₂` are equal if their vertices are equal via
`h : γ₁.vertex = γ₂.vertex` and `γ₁.component a ≫ eqToHom h = γ₂.component a` for every `a`. -/
theorem ext_of_vertex_eq {γ₁ γ₂ : Cone C} (h : γ₁.vertex = γ₂.vertex)
    (hc : ∀ a : C, γ₁.component a ≫ eqToHom h = γ₂.component a) : γ₁ = γ₂ := by
  rcases γ₁ with ⟨v₁, c₁, h₁⟩; rcases γ₂ with ⟨v₂, c₂, h₂⟩
  dsimp at h hc; subst h; congr; funext a
  simpa only [eqToHom_refl, Category.comp_id] using hc a

/-- Characterization of equality of two cones. -/
theorem ext_iff {γ₁ γ₂ : Cone C} :
    γ₁ = γ₂ ↔ ∃ h : γ₁.vertex = γ₂.vertex,
      ∀ a : C, γ₁.component a ≫ eqToHom h = γ₂.component a :=
  ⟨fun h ↦ h ▸ ⟨rfl, fun _ ↦ by simp only [eqToHom_refl, Category.comp_id]⟩,
   fun ⟨h, hc⟩ ↦ ext_of_vertex_eq h hc⟩

/-- Right action `γ ⋆ f` of a morphism `f : γ.vertex ⟶ d` on a cone `γ`, producing a cone with
vertex `d` and components `(γ ⋆ f)(a) = γ(a) ≫ f`. -/
def star (γ : Cone C) {d : C} (f : γ.vertex ⟶ d) : Cone C where
  vertex := d
  component a := γ.component a ≫ f
  incl_comp hab := by rw [← Category.assoc, γ.incl_comp hab]

@[simp, grind =]
theorem star_vertex (γ : Cone C) {d : C} (f : γ.vertex ⟶ d) : (γ.star f).vertex = d := rfl

@[simp, grind =]
theorem star_component (γ : Cone C) {d : C} (f : γ.vertex ⟶ d) (a : C) :
    (γ.star f).component a = γ.component a ≫ f := rfl

@[simp, grind =]
theorem star_id (γ : Cone C) : γ.star (𝟙 γ.vertex) = γ := by
  rcases γ with ⟨v, c, h⟩; simp only [star, Category.comp_id]

/-- Right action of morphisms on cones is associative: `γ ⋆ (f ≫ g) = (γ ⋆ f) ⋆ g`. -/
theorem star_comp (γ : Cone C) {d e : C} (f : γ.vertex ⟶ d) (g : d ⟶ e) :
    γ.star (f ≫ g) = (γ.star f).star g := by
  rcases γ with ⟨v, c, h⟩; simp only [star, Category.assoc]

end Cone

/-- A morphism `f : a ⟶ b` has a normal factorization if `f = e ≫ u ≫ incl hb` for some
retraction `e : a ⟶ a₀` of `ha : a₀ ≤ a`, isomorphism `u : a₀ ⟶ b₀`, and inclusion
`incl hb : b₀ ⟶ b`. -/
def HasNormalFactorization {a b : C} (f : a ⟶ b) : Prop :=
  ∃ (a₀ b₀ : C) (ha : a₀ ≤ a) (hb : b₀ ≤ b) (e : a ⟶ a₀) (u : a₀ ⟶ b₀),
    IsRetraction ha e ∧ IsIso u ∧ e ≫ u ≫ incl hb = f

theorem hasNormalFactorization_def {a b : C} (f : a ⟶ b) :
    HasNormalFactorization f =
      ∃ (a₀ b₀ : C) (ha : a₀ ≤ a) (hb : b₀ ≤ b) (e : a ⟶ a₀) (u : a₀ ⟶ b₀),
        IsRetraction ha e ∧ IsIso u ∧ e ≫ u ≫ incl hb = f := rfl

/-- Every normal factorization induces a canonical factorization by grouping `q = e ≫ u`. -/
theorem HasNormalFactorization.exists_canonicalFactorization {a b : C} {f : a ⟶ b}
    (hf : HasNormalFactorization f) :
    ∃ (c : C) (hc : c ≤ b) (q : a ⟶ c), IsCanonicalFactorization f hc q := by
  rcases hf with ⟨a₀, b₀, ha, hb, e, u, he, hu, hfac⟩
  have _ : Epi e := he.epi
  exact ⟨b₀, hb, e ≫ u, ⟨epi_comp e u, by simpa only [Category.assoc] using hfac⟩⟩

end ConeAndNormalFactorization

/-- A normal cone in `C` is a cone `γ` admitting at least one object `a : C` whose component
`γ(a) : a ⟶ γ.vertex` is an isomorphism. -/
structure NormalCone (C : Type u) [SmallCategory C] [PartialOrder C] [CategoryWithSubobjects C]
    extends Cone C where
  /-- Existence of an object `a` at which `γ(a)` is an isomorphism. -/
  exists_isIso : ∃ a : C, IsIso (component a)

section NormalConeBasic

variable {C : Type u} [SmallCategory C] [PartialOrder C] [CategoryWithSubobjects C]

namespace NormalCone

/-- Compatibility of a normal cone `γ` with subobject inclusions: `incl hab ≫ γ(b) = γ(a)`. -/
@[reassoc, grind =]
theorem incl_comp_component (γ : NormalCone C) {a b : C} (hab : a ≤ b) :
    incl hab ≫ γ.component b = γ.component a := γ.incl_comp hab

/-- The `M`-set `M_γ = {c | IsIso (γ(c))}` of a normal cone `γ`. -/
def mSet (γ : NormalCone C) : Set C := {c : C | IsIso (γ.component c)}

theorem mSet_def (γ : NormalCone C) : γ.mSet = {c : C | IsIso (γ.component c)} := rfl

@[simp, grind =]
theorem mem_mSet_iff (γ : NormalCone C) (c : C) : c ∈ γ.mSet ↔ IsIso (γ.component c) := Iff.rfl

/-- Every normal cone `γ` has a nonempty `M`-set `γ.mSet`. -/
theorem mSet_nonempty (γ : NormalCone C) : γ.mSet.Nonempty := γ.exists_isIso

/-- Extensionality for normal cones via equality of underlying cones. -/
@[ext]
theorem ext {γ₁ γ₂ : NormalCone C} (h : γ₁.toCone = γ₂.toCone) : γ₁ = γ₂ := by
  rcases γ₁ with ⟨c₁, h₁⟩; rcases γ₂ with ⟨c₂, h₂⟩; congr

/-- Extensionality for normal cones via vertex equality and component equality. -/
theorem ext_of_vertex_eq {γ₁ γ₂ : NormalCone C} (h : γ₁.vertex = γ₂.vertex)
    (hc : ∀ a : C, γ₁.component a ≫ eqToHom h = γ₂.component a) : γ₁ = γ₂ :=
  ext (Cone.ext_of_vertex_eq h hc)

end NormalCone

end NormalConeBasic

/-- A small category `C` with subobjects is a normal category when every inclusion splits, every
morphism admits a normal factorization, and every object `a : C` is the vertex of a normal cone
`γ` whose component at `a` is the identity `𝟙 a`. -/
class NormalCategory (C : Type u) [SmallCategory C] [PartialOrder C]
    [CategoryWithSubobjects C] : Prop extends HasSplitInclusions C where
  /-- Every morphism in `C` admits a normal factorization `f = e ≫ u ≫ incl hb`. -/
  exists_normalFactorization : ∀ {a b : C} (f : a ⟶ b), HasNormalFactorization f
  /-- For each object `a : C`, there is a normal cone `γ` with vertex `a` and `γ(a) = 𝟙 a`. -/
  exists_idempotent_normalCone :
    ∀ (a : C), ∃ γ : NormalCone C, ∃ h : γ.vertex = a, γ.component a ≫ eqToHom h = 𝟙 a

section NormalCategoryAPI

variable {C : Type u} [SmallCategory C] [PartialOrder C] [CategoryWithSubobjects C]

/-- Every normal category has canonical factorizations. -/
instance NormalCategory.toHasCanonicalFactorizations [NormalCategory C] :
    HasCanonicalFactorizations C where
  exists_canonicalFactorization f :=
    (NormalCategory.exists_normalFactorization f).exists_canonicalFactorization

namespace NormalCone

/-- In a category where inclusions split and morphisms have normal factorizations, any epimorphism
`g : a ⟶ d` admits a subobject `ha : a₀ ≤ a` such that `incl ha ≫ g` is an isomorphism. -/
private theorem exists_subobject_isIso_of_epi [HasSplitInclusions C]
    (hnorm : ∀ {x y : C} (h : x ⟶ y), HasNormalFactorization h)
    {a d : C} (g : a ⟶ d) [Epi g] :
    ∃ (a₀ : C) (ha : a₀ ≤ a), IsIso (incl ha ≫ g) := by
  obtain ⟨a₀, b₀, ha, hb, e, u, he, hu, hfac⟩ := hnorm g
  have _ : Epi ((e ≫ u) ≫ incl hb) := by
    simpa only [Category.assoc, hfac] using (inferInstance : Epi g)
  have _ : Epi (incl hb) := epi_of_epi (e ≫ u) (incl hb)
  obtain rfl : b₀ = d := eq_of_incl_isIso (isIso_of_epi_of_isSplitMono (incl hb))
  refine ⟨a₀, ha, ?_⟩
  rw [← hfac, incl_refl, Category.comp_id, ← Category.assoc, he, Category.id_comp]
  exact hu

/-- Right action `γ ⋆ f` of an epimorphism `f : γ.vertex ⟶ d` on a normal cone `γ` in a normal
category produces a normal cone with vertex `d` and components `γ(a) ≫ f`. -/
def star [NormalCategory C] (γ : NormalCone C) {d : C} (f : γ.vertex ⟶ d) [Epi f] :
    NormalCone C where
  toCone := γ.toCone.star f
  exists_isIso := by
    obtain ⟨c, _⟩ := γ.exists_isIso
    have _ : Epi (γ.component c ≫ f) := epi_comp (γ.component c) f
    obtain ⟨a₀, ha₀, hIso⟩ :=
      exists_subobject_isIso_of_epi NormalCategory.exists_normalFactorization (γ.component c ≫ f)
    refine ⟨a₀, ?_⟩
    change IsIso (γ.component a₀ ≫ f)
    rw [← γ.incl_comp ha₀, Category.assoc]
    exact hIso

@[simp, grind =]
theorem star_toCone [NormalCategory C] (γ : NormalCone C) {d : C} (f : γ.vertex ⟶ d) [Epi f] :
    (NormalCone.star γ f).toCone = γ.toCone.star f := rfl

@[simp, grind =]
theorem star_vertex [NormalCategory C] (γ : NormalCone C) {d : C} (f : γ.vertex ⟶ d) [Epi f] :
    (NormalCone.star γ f).vertex = d := rfl

@[simp, grind =]
theorem star_component [NormalCategory C] (γ : NormalCone C) {d : C} (f : γ.vertex ⟶ d) [Epi f]
    (a : C) : (NormalCone.star γ f).component a = γ.component a ≫ f := rfl

/-- Multiplication of normal cones in a normal category: `γ * η = γ ⋆ (η(c_γ))^o`. -/
noncomputable instance instMul [NormalCategory C] : Mul (NormalCone C) where
  mul γ η := NormalCone.star γ (epiPart (η.component γ.vertex))

theorem mul_def [NormalCategory C] (γ η : NormalCone C) :
    γ * η = NormalCone.star γ (epiPart (η.component γ.vertex)) := rfl

@[simp, grind =]
theorem mul_vertex [NormalCategory C] (γ η : NormalCone C) :
    (γ * η).vertex = img (η.component γ.vertex) := rfl

@[simp, grind =]
theorem mul_component [NormalCategory C] (γ η : NormalCone C) (a : C) :
    (γ * η).component a = γ.component a ≫ epiPart (η.component γ.vertex) := rfl

end NormalCone

end NormalCategoryAPI

/-! ### Proper cones, proper categories, semigroup structure, and idempotents -/

/-- A proper cone `γ` in a small category `C` with subobjects is a cone admitting at least one
object `c : C` whose component `γ(c) : c ⟶ γ.vertex` is an epimorphism. -/
structure ProperCone (C : Type u) [SmallCategory C] [PartialOrder C] [CategoryWithSubobjects C]
    extends Cone C where
  /-- Existence of an object `c` at which `γ(c)` is an epimorphism. -/
  exists_epi : ∃ c : C, Epi (component c)

section ProperConeBasic

variable {C : Type u} [SmallCategory C] [PartialOrder C] [CategoryWithSubobjects C]

/-- Every normal cone is a proper cone, since every isomorphism is an epimorphism. -/
def NormalCone.toProperCone (γ : NormalCone C) : ProperCone C where
  toCone := γ.toCone
  exists_epi := let ⟨c, _⟩ := γ.exists_isIso; ⟨c, inferInstance⟩

@[simp, grind =]
theorem NormalCone.toProperCone_toCone (γ : NormalCone C) : γ.toProperCone.toCone = γ.toCone := rfl

@[simp, grind =]
theorem NormalCone.toProperCone_vertex (γ : NormalCone C) : γ.toProperCone.vertex = γ.vertex := rfl

@[simp, grind =]
theorem NormalCone.toProperCone_component (γ : NormalCone C) (a : C) :
    γ.toProperCone.component a = γ.component a := rfl

/-- The canonical embedding `NormalCone.toProperCone` from normal cones to proper cones is
injective. -/
theorem NormalCone.toProperCone_injective :
    Function.Injective (NormalCone.toProperCone (C := C)) :=
  fun _ _ h ↦ NormalCone.ext (congrArg ProperCone.toCone h)

namespace ProperCone

/-- Compatibility of a proper cone `γ` with subobject inclusions: `incl hab ≫ γ(b) = γ(a)`. -/
@[reassoc, grind =]
theorem incl_comp_component (γ : ProperCone C) {a b : C} (hab : a ≤ b) :
    incl hab ≫ γ.component b = γ.component a := γ.incl_comp hab

/-- The `M`-set `M_γ = {c | Epi (γ(c))}` of a proper cone `γ`. -/
def mSet (γ : ProperCone C) : Set C := {c : C | Epi (γ.component c)}

theorem mSet_def (γ : ProperCone C) : γ.mSet = {c : C | Epi (γ.component c)} := rfl

@[simp, grind =]
theorem mem_mSet_iff (γ : ProperCone C) (c : C) : c ∈ γ.mSet ↔ Epi (γ.component c) := Iff.rfl

/-- For every proper cone `γ`, the `M`-set `M_γ` is nonempty. -/
theorem mSet_nonempty (γ : ProperCone C) : γ.mSet.Nonempty := γ.exists_epi

/-- Extensionality for proper cones via equality of underlying cones. -/
@[ext]
theorem ext {γ₁ γ₂ : ProperCone C} (h : γ₁.toCone = γ₂.toCone) : γ₁ = γ₂ := by
  rcases γ₁ with ⟨c₁, h₁⟩; rcases γ₂ with ⟨c₂, h₂⟩; congr

/-- Extensionality for proper cones via vertex equality and component equality. -/
theorem ext_of_vertex_eq {γ₁ γ₂ : ProperCone C} (h : γ₁.vertex = γ₂.vertex)
    (hc : ∀ a : C, γ₁.component a ≫ eqToHom h = γ₂.component a) : γ₁ = γ₂ :=
  ext (Cone.ext_of_vertex_eq h hc)

/-- Characterization of equality of two proper cones via vertices and components. -/
theorem vertex_component_eq_iff {γ₁ γ₂ : ProperCone C} :
    γ₁ = γ₂ ↔ ∃ h : γ₁.vertex = γ₂.vertex,
      ∀ a : C, γ₁.component a ≫ eqToHom h = γ₂.component a :=
  ⟨fun h ↦ h ▸ ⟨rfl, fun _ ↦ by simp only [eqToHom_refl, Category.comp_id]⟩,
   fun ⟨h, hc⟩ ↦ ext_of_vertex_eq h hc⟩

/-- Right action `γ ⋆ f` of an epimorphism `f : γ.vertex ⟶ d` on a proper cone `γ`, producing a
proper cone with vertex `d` and components `γ(a) ≫ f`. -/
def star (γ : ProperCone C) {d : C} (f : γ.vertex ⟶ d) [Epi f] : ProperCone C where
  toCone := γ.toCone.star f
  exists_epi := let ⟨c, _⟩ := γ.exists_epi; ⟨c, epi_comp (γ.component c) f⟩

@[simp, grind =]
theorem star_toCone (γ : ProperCone C) {d : C} (f : γ.vertex ⟶ d) [Epi f] :
    (ProperCone.star γ f).toCone = γ.toCone.star f := rfl

@[simp, grind =]
theorem star_vertex (γ : ProperCone C) {d : C} (f : γ.vertex ⟶ d) [Epi f] :
    (ProperCone.star γ f).vertex = d := rfl

@[simp, grind =]
theorem star_component (γ : ProperCone C) {d : C} (f : γ.vertex ⟶ d) [Epi f] (a : C) :
    (ProperCone.star γ f).component a = γ.component a ≫ f := rfl

@[simp, grind =]
theorem star_id (γ : ProperCone C) : ProperCone.star γ (𝟙 γ.vertex) = γ :=
  ext (Cone.star_id γ.toCone)

/-- Right action of epimorphisms on proper cones is associative with respect to composition. -/
theorem star_comp (γ : ProperCone C) {d e : C} (f : γ.vertex ⟶ d) [Epi f] (g : d ⟶ e)
    [hg : Epi g] :
    @ProperCone.star C _ _ _ γ e (f ≫ g) (epi_comp f g) =
      @ProperCone.star C _ _ _ (ProperCone.star γ f) e g hg :=
  ext (Cone.star_comp γ.toCone f g)

end ProperCone

end ProperConeBasic

/-- A small category `C` with subobjects is a proper category when every inclusion splits, every
morphism admits a canonical factorization, and every object `d : C` is the vertex of some proper
cone `γ : ProperCone C`. -/
class ProperCategory (C : Type u) [SmallCategory C] [PartialOrder C]
    [CategoryWithSubobjects C] : Prop
    extends HasSplitInclusions C, HasCanonicalFactorizations C where
  /-- Every object `d : C` is the vertex of at least one proper cone in `C`. -/
  exists_properCone : ∀ (d : C), ∃ γ : ProperCone C, γ.vertex = d

section ProperCategories

variable {C : Type u} [SmallCategory C] [PartialOrder C] [CategoryWithSubobjects C]

/-- Every normal category is a proper category. -/
instance NormalCategory.toProperCategory [NormalCategory C] : ProperCategory C where
  exists_properCone d :=
    let ⟨γ, hv, _⟩ := NormalCategory.exists_idempotent_normalCone d
    ⟨γ.toProperCone, hv⟩

namespace ProperCone

section StarEpiAndMul

variable [HasCanonicalFactorizations C]

/-- Right action `γ ⋆ f^o` of the epimorphic component `epiPart f` of an arbitrary morphism
`f : γ.vertex ⟶ c` on a proper cone `γ`, producing a proper cone with vertex `img f`. -/
noncomputable def starEpi (γ : ProperCone C) {c : C} (f : γ.vertex ⟶ c) : ProperCone C :=
  ProperCone.star γ (epiPart f)

theorem starEpi_def (γ : ProperCone C) {c : C} (f : γ.vertex ⟶ c) :
    γ.starEpi f = ProperCone.star γ (epiPart f) := rfl

@[simp, grind =]
theorem starEpi_vertex (γ : ProperCone C) {c : C} (f : γ.vertex ⟶ c) :
    (γ.starEpi f).vertex = img f := rfl

@[simp, grind =]
theorem starEpi_component (γ : ProperCone C) {c : C} (f : γ.vertex ⟶ c) (a : C) :
    (γ.starEpi f).component a = γ.component a ≫ epiPart f := rfl

/-- Every epimorphic witness `a ∈ M_γ` remains an epimorphic witness of `γ ⋆ f^o`. -/
theorem subset_mSet_starEpi (γ : ProperCone C) {c : C} (f : γ.vertex ⟶ c) :
    γ.mSet ⊆ (γ.starEpi f).mSet := by
  intro a ha
  rw [mem_mSet_iff] at ha ⊢
  exact epi_comp (γ.component a) (epiPart f)

/-- Multiplication of proper cones: `γ * η = γ ⋆ (η(c_γ))^o`. -/
noncomputable instance instMul : Mul (ProperCone C) where
  mul γ η := γ.starEpi (η.component γ.vertex)

theorem mul_def (γ η : ProperCone C) : γ * η = γ.starEpi (η.component γ.vertex) := rfl

@[simp, grind =]
theorem mul_vertex (γ η : ProperCone C) : (γ * η).vertex = img (η.component γ.vertex) := rfl

@[simp, grind =]
theorem mul_component (γ η : ProperCone C) (a : C) :
    (γ * η).component a = γ.component a ≫ epiPart (η.component γ.vertex) := rfl

end StarEpiAndMul

section SemigroupAndIdempotents

variable [HasSplitInclusions C] [HasCanonicalFactorizations C]

/-- Composition law for the epimorphic component action on proper cones: for composable morphisms
`f : γ.vertex ⟶ c` and `g : c ⟶ d`, `γ ⋆ (f ≫ g)^o = (γ ⋆ f^o) ⋆ (j(im f, c) ≫ g)^o`. -/
theorem starEpi_comp (γ : ProperCone C) {c d : C} (f : γ.vertex ⟶ c) (g : c ⟶ d) :
    γ.starEpi (f ≫ g) = (γ.starEpi f).starEpi (incl (img_le f) ≫ g) := by
  have hv : img (f ≫ g) = img (incl (img_le f) ≫ g) := img_comp_eq_img_incl_comp f g
  refine ext_of_vertex_eq hv fun a ↦ ?_
  change (γ.component a ≫ epiPart (f ≫ g)) ≫ eqToHom hv =
    (γ.component a ≫ epiPart f) ≫ epiPart (incl (img_le f) ≫ g)
  rw [Category.assoc, Category.assoc, epiPart_comp_eq_epiPart_comp_epiPart f g]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Associativity of multiplication on `ProperCone C` (`𝒫𝒞`), equipping proper cones with a
semigroup structure. -/
noncomputable instance instSemigroup : Semigroup (ProperCone C) where
  mul_assoc α β γ := by
    let f : α.vertex ⟶ β.vertex := β.component α.vertex
    let g : β.vertex ⟶ (β * γ).vertex := epiPart (γ.component β.vertex)
    have hfac : IsCanonicalFactorization (γ.component (img f))
        ((img_le (incl (img_le f) ≫ g)).trans (img_le (γ.component β.vertex)))
        (epiPart (incl (img_le f) ≫ g)) := by
      refine ⟨inferInstance, ?_⟩
      rw [← γ.incl_comp (img_le f),
        ← incl_trans (img_le (incl (img_le f) ≫ g)) (img_le (γ.component β.vertex)),
        ← Category.assoc, epiPart_comp_incl, Category.assoc]
      exact congrArg (incl (img_le f) ≫ ·) (epiPart_comp_incl (γ.component β.vertex))
    have himg1 : img (γ.component (img f)) = img (incl (img_le f) ≫ g) :=
      img_eq_of_isCanonicalFactorization hfac
    have hv : img (γ.component (img f)) = img (f ≫ g) :=
      himg1.trans (img_comp_eq_img_incl_comp f g).symm
    refine ext_of_vertex_eq hv fun c ↦ ?_
    change ((α.component c ≫ epiPart f) ≫ epiPart (γ.component (img f))) ≫ eqToHom hv =
      α.component c ≫ epiPart (f ≫ g)
    rw [Category.assoc, Category.assoc, epiPart_eq_of_isCanonicalFactorization hfac,
      epiPart_comp_eq_epiPart_comp_epiPart f g]
    simp only [Category.assoc, eqToHom_trans]

/-- A proper cone `γ` is an idempotent element of `ProperCone C` (`γ * γ = γ`) if and only if its
component at its own vertex is the identity morphism `𝟙 γ.vertex`. -/
theorem isIdempotentElem_iff (γ : ProperCone C) :
    IsIdempotentElem γ ↔ γ.component γ.vertex = 𝟙 γ.vertex := by
  constructor
  · intro hIdem
    rcases vertex_component_eq_iff.mp hIdem with ⟨hv, hcEq⟩
    have himg : img (γ.component γ.vertex) = γ.vertex := hv
    obtain ⟨c, hcEpi⟩ := γ.exists_epi
    have hc_c : (γ.component c ≫ epiPart (γ.component γ.vertex)) ≫ eqToHom himg =
        γ.component c := hcEq c
    rw [Category.assoc] at hc_c
    have hepi_id : epiPart (γ.component γ.vertex) ≫ eqToHom himg = 𝟙 γ.vertex :=
      (cancel_epi (γ.component c)).mp (by simpa only [Category.comp_id] using hc_c)
    rw [← epiPart_comp_incl (γ.component γ.vertex),
      incl_eq_eqToHom (img_le (γ.component γ.vertex)) himg, hepi_id]
  · intro hId
    have himg : img (γ.component γ.vertex) = γ.vertex := by rw [hId, img_id]
    have hfac : IsCanonicalFactorization (γ.component γ.vertex) (le_refl γ.vertex) (𝟙 γ.vertex) :=
      ⟨inferInstance, by rw [incl_refl, Category.comp_id, hId]⟩
    refine ext_of_vertex_eq himg fun a ↦ ?_
    change (γ.component a ≫ epiPart (γ.component γ.vertex)) ≫ eqToHom himg = γ.component a
    rw [Category.assoc, epiPart_eq_of_isCanonicalFactorization hfac]
    simp only [Category.id_comp, eqToHom_trans, eqToHom_refl, Category.comp_id]

end SemigroupAndIdempotents

end ProperCone

/-- The inclusion `NormalCone.toProperCone : NormalCone C → ProperCone C` preserves cone
multiplication. -/
@[simp, grind =]
theorem NormalCone.toProperCone_mul [NormalCategory C] (γ η : NormalCone C) :
    (γ * η).toProperCone = γ.toProperCone * η.toProperCone :=
  ProperCone.ext rfl

namespace NormalCone

/-- Associativity of normal cone multiplication, equipping `NormalCone C` (`𝒯𝒞`) with a semigroup
structure. -/
noncomputable instance instSemigroup [NormalCategory C] : Semigroup (NormalCone C) where
  mul_assoc α β γ := toProperCone_injective (by simp only [toProperCone_mul, mul_assoc])

private theorem component_congr_arg (ξ : Cone C) {x y : C} (h : x = y) :
    ξ.component x = eqToHom h ≫ ξ.component y := by
  subst h; simp only [eqToHom_refl, Category.id_comp]

private theorem epiPart_comp_eqToHom_of_epi [HasSplitInclusions C] [HasCanonicalFactorizations C]
    {a b : C} (f : a ⟶ b) [Epi f] (h : img f = b) : epiPart f ≫ eqToHom h = f := by
  rw [epiPart_of_epi f]; simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Every normal cone `γ` in a normal category admits a semigroup inverse `η` satisfying both
`γ * η * γ = γ` and `η * γ * η = η`. -/
theorem exists_inverse_pair [NormalCategory C] (γ : NormalCone C) :
    ∃ η : NormalCone C, γ * η * γ = γ ∧ η * γ * η = η := by
  obtain ⟨c, hcIso⟩ := γ.exists_isIso
  let u : c ≅ γ.vertex := @asIso C _ c γ.vertex (γ.component c) hcIso
  have hu_hom : u.hom = γ.component c := rfl
  have hEpi_uinv : Epi u.inv := (SplitEpi.mk u.hom u.hom_inv_id).epi
  have hEpi_uhom : Epi u.hom := (SplitEpi.mk u.inv u.inv_hom_id).epi
  obtain ⟨δ, hδv, hδc⟩ := NormalCategory.exists_idempotent_normalCone γ.vertex
  have hEpi_inv : Epi (eqToHom hδv ≫ u.inv) := @epi_comp C _ _ _ _ (eqToHom hδv) _ u.inv hEpi_uinv
  let η : NormalCone C :=
    { toCone := δ.toCone.star (eqToHom hδv ≫ u.inv)
      exists_isIso :=
        (@NormalCone.star C _ _ _ _ δ c (eqToHom hδv ≫ u.inv) hEpi_inv).exists_isIso }
  have hη_comp : ∀ a : C, η.component a = (δ.component a ≫ eqToHom hδv) ≫ u.inv := fun a ↦
    (Category.assoc (δ.component a) (eqToHom hδv) u.inv).symm
  have hη_at_v : η.component γ.vertex = u.inv := by rw [hη_comp, hδc, Category.id_comp]
  have hEpi_ηv : Epi (η.component γ.vertex) := hη_at_v ▸ hEpi_uinv
  have himg_ηv : img (η.component γ.vertex) = c :=
    @img_eq_self_of_epi C _ _ _ _ _ _ _ (η.component γ.vertex) hEpi_ηv
  have hγ_sub : γ.component (img (η.component γ.vertex)) = eqToHom himg_ηv ≫ u.hom :=
    component_congr_arg γ.toCone himg_ηv
  have hEpi_γsub : Epi (γ.component (img (η.component γ.vertex))) :=
    hγ_sub ▸ @epi_comp C _ _ _ _ (eqToHom himg_ηv) _ u.hom hEpi_uhom
  have himg_γc : img (γ.component (img (η.component γ.vertex))) = γ.vertex :=
    @img_eq_self_of_epi C _ _ _ _ _ _ _ (γ.component (img (η.component γ.vertex))) hEpi_γsub
  have hright₁ : epiPart (γ.component (img (η.component γ.vertex))) ≫ eqToHom himg_γc =
      eqToHom himg_ηv ≫ u.hom :=
    (@epiPart_comp_eqToHom_of_epi C _ _ _ _ _ _ _ _ hEpi_γsub himg_γc).trans hγ_sub
  have hleft₁ : epiPart (η.component γ.vertex) ≫ eqToHom himg_ηv = u.inv :=
    (@epiPart_comp_eqToHom_of_epi C _ _ _ _ _ _ _ _ hEpi_ηv himg_ηv).trans hη_at_v
  refine ⟨η, ?_, ?_⟩
  · apply toProperCone_injective
    rw [toProperCone_mul, toProperCone_mul]
    refine ProperCone.ext_of_vertex_eq himg_γc fun a ↦ ?_
    change ((γ.component a ≫ epiPart (η.component γ.vertex)) ≫
      epiPart (γ.component (img (η.component γ.vertex)))) ≫ eqToHom himg_γc = γ.component a
    rw [Category.assoc, Category.assoc, hright₁, ← Category.assoc (epiPart (η.component γ.vertex)),
      hleft₁, u.inv_hom_id, Category.comp_id]
  · apply toProperCone_injective
    rw [toProperCone_mul, toProperCone_mul]
    have hEpi_γc : Epi (γ.component η.vertex) := by
      change Epi (γ.component c); exact hu_hom ▸ hEpi_uhom
    have himg_γc' : img (γ.component η.vertex) = γ.vertex :=
      @img_eq_self_of_epi C _ _ _ _ _ _ _ (γ.component η.vertex) hEpi_γc
    let uinv_typed : γ.vertex ⟶ η.vertex := u.inv
    let uhom_typed : η.vertex ⟶ γ.vertex := u.hom
    have hη_sub : η.component (img (γ.component η.vertex)) = eqToHom himg_γc' ≫ uinv_typed :=
      (component_congr_arg η.toCone himg_γc').trans (congrArg (eqToHom himg_γc' ≫ ·) hη_at_v)
    have hEpi_ηsub : Epi (η.component (img (γ.component η.vertex))) :=
      hη_sub ▸ @epi_comp C _ _ _ _ (eqToHom himg_γc') _ uinv_typed hEpi_uinv
    have hv₂ : img (η.component (img (γ.component η.vertex))) = η.vertex :=
      @img_eq_self_of_epi C _ _ _ _ _ _ _ (η.component (img (γ.component η.vertex))) hEpi_ηsub
    have hright₂ : epiPart (η.component (img (γ.component η.vertex))) ≫ eqToHom hv₂ =
        eqToHom himg_γc' ≫ uinv_typed :=
      (@epiPart_comp_eqToHom_of_epi C _ _ _ _ _ _ _ _ hEpi_ηsub hv₂).trans hη_sub
    have hleft₂ : epiPart (γ.component η.vertex) ≫ eqToHom himg_γc' = uhom_typed :=
      (@epiPart_comp_eqToHom_of_epi C _ _ _ _ _ _ _ _ hEpi_γc himg_γc').trans hu_hom.symm
    have hmid : uhom_typed ≫ uinv_typed = 𝟙 η.vertex := u.hom_inv_id
    refine ProperCone.ext_of_vertex_eq hv₂ fun a ↦ ?_
    simp only [ProperCone.mul_component, ProperCone.mul_vertex, toProperCone_component,
      toProperCone_vertex, Category.assoc]
    rw [hright₂, ← Category.assoc (epiPart (γ.component η.vertex)), hleft₂, hmid, Category.comp_id]

/-- Regularity of the semigroup of normal cones `NormalCone C` (`𝒯𝒞`) in a normal category: for
every normal cone `γ`, there exists a normal cone `η` such that `γ * η * γ = γ`. -/
theorem exists_mul_self [NormalCategory C] (γ : NormalCone C) :
    ∃ η : NormalCone C, γ * η * γ = γ :=
  let ⟨η, h₁, _⟩ := exists_inverse_pair γ
  ⟨η, h₁⟩

end NormalCone

variable (C) in
/-- The set `E(𝒫𝒞)` of idempotent proper cones in `C`. -/
def idempotentProperCones [HasCanonicalFactorizations C] :
    Set (ProperCone C) :=
  {γ : ProperCone C | IsIdempotentElem γ}

variable (C) in
theorem idempotentProperCones_def [HasCanonicalFactorizations C] :
    idempotentProperCones C = {γ : ProperCone C | IsIdempotentElem γ} := rfl

@[simp, grind =]
theorem mem_idempotentProperCones_iff [HasCanonicalFactorizations C]
    (γ : ProperCone C) : γ ∈ idempotentProperCones C ↔ IsIdempotentElem γ := Iff.rfl

namespace ProperCone

section MultiplicativeIdentity

/-- When `C` has a greatest object `⊤`, the inclusions `incl le_top : a ⟶ ⊤` assemble into a
canonical proper cone `topCone` with vertex `⊤`. -/
def topCone [OrderTop C] : ProperCone C where
  vertex := ⊤
  component _ := incl le_top
  incl_comp hab := incl_trans hab le_top
  exists_epi := ⟨⊤, by change Epi (incl (le_refl (⊤ : C))); rw [incl_refl]; infer_instance⟩

@[simp, grind =]
theorem topCone_vertex [OrderTop C] : (topCone (C := C)).vertex = ⊤ := rfl

@[simp, grind =]
theorem topCone_component [OrderTop C] (a : C) :
    (topCone (C := C)).component a = incl (le_top : a ≤ ⊤) := rfl

/-- The component of `topCone` at the greatest object `⊤` is the identity morphism `𝟙 ⊤`. -/
@[grind =]
theorem topCone_component_top [OrderTop C] : (topCone (C := C)).component ⊤ = 𝟙 (⊤ : C) :=
  incl_refl ⊤

/-- Left identity law for `topCone`. -/
@[simp, grind =]
theorem topCone_mul [HasSplitInclusions C] [HasCanonicalFactorizations C] [OrderTop C]
    (γ : ProperCone C) : topCone * γ = γ := by
  obtain ⟨c, hcEpi⟩ := γ.exists_epi
  have _ : Epi (incl (le_top : c ≤ ⊤) ≫ γ.component ⊤) := (γ.incl_comp le_top).symm ▸ hcEpi
  have _ : Epi (γ.component ⊤) := epi_of_epi (incl (le_top : c ≤ ⊤)) (γ.component ⊤)
  have hv : img (γ.component ⊤) = γ.vertex := img_eq_self_of_epi (γ.component ⊤)
  refine ext_of_vertex_eq hv fun a ↦ ?_
  change (incl (le_top : a ≤ ⊤) ≫ epiPart (γ.component ⊤)) ≫ eqToHom hv = γ.component a
  rw [Category.assoc, epiPart_of_epi (γ.component ⊤)]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact γ.incl_comp le_top

/-- Right identity law for `topCone`. -/
@[simp, grind =]
theorem mul_topCone [HasSplitInclusions C] [HasCanonicalFactorizations C] [OrderTop C]
    (γ : ProperCone C) : γ * topCone = γ := by
  have hv : img (incl (le_top : γ.vertex ≤ ⊤)) = γ.vertex := img_incl le_top
  refine ext_of_vertex_eq hv fun a ↦ ?_
  change (γ.component a ≫ epiPart (incl (le_top : γ.vertex ≤ ⊤))) ≫ eqToHom hv = γ.component a
  rw [Category.assoc, epiPart_incl le_top]
  simp only [eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- When `C` has a top object `⊤`, `topCone` serves as `1 : ProperCone C`. -/
instance instOne [OrderTop C] : One (ProperCone C) where
  one := topCone

theorem one_def [OrderTop C] : (1 : ProperCone C) = topCone := rfl

@[simp, grind =]
theorem one_vertex [OrderTop C] : (1 : ProperCone C).vertex = ⊤ := rfl

@[simp, grind =]
theorem one_component [OrderTop C] (a : C) :
    (1 : ProperCone C).component a = incl (le_top : a ≤ ⊤) := rfl

/-- Unital monoid structure on `ProperCone C` when `C` has a top object `⊤`. -/
noncomputable instance instMonoid [HasSplitInclusions C] [HasCanonicalFactorizations C]
    [OrderTop C] : Monoid (ProperCone C) where
  __ := instSemigroup
  __ := instOne
  one_mul := topCone_mul
  mul_one := mul_topCone

/-- In a proper category `C`, the semigroup `ProperCone C` possesses a two-sided multiplicative
identity if and only if the subobject poset `C` possesses a greatest element `top`. -/
theorem exists_mul_identity_iff_exists_top [ProperCategory C] :
    (∃ e : ProperCone C, ∀ γ : ProperCone C, e * γ = γ ∧ γ * e = γ) ↔
      ∃ top : C, ∀ a : C, a ≤ top := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e.vertex, fun a ↦ ?_⟩
    obtain ⟨γ, rfl⟩ := ProperCategory.exists_properCone a
    have hright : (γ * e).vertex = γ.vertex :=
      congrArg Cone.vertex (congrArg ProperCone.toCone (he γ).2)
    simpa only [mul_vertex, ← hright] using img_le (e.component γ.vertex)
  · rintro ⟨top, htop⟩
    let _ : OrderTop C := { top := top, le_top := htop }
    exact ⟨topCone, fun γ ↦ ⟨topCone_mul γ, mul_topCone γ⟩⟩

end MultiplicativeIdentity

end ProperCone

end ProperCategories

end Papers.arxiv_1908_05074
