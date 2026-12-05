module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth D. Harris, "Characterizing the
   invariances of learning algorithms using category theory", arXiv:1905.02072 (v1),
   https://arxiv.org/abs/1905.02072. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.FintypeCat

/-!
# Categories for Learning-Algorithm Invariances

This module defines and connects the canonical categories of predictor, target, and index spaces
used in Kenneth D. Harris's categorical characterization of learning-algorithm invariances
(`arXiv:1905.02072v1`, Sections 2–3).

## Main declarations

* `SetIsoCat`: finite sets and bijections (`Core FintypeCat`), corresponding to `\cSet_{iso}`.
* `DiscreteIndexCat`: discrete category on finite index sets (`Discrete FintypeCat`).
* `FinVecCat`: finite-dimensional real vector spaces and linear maps (`FGModuleCat ℝ`),
  corresponding to `\cFin`.
* `FinVecIsoCat`: finite-dimensional real vector spaces and invertible linear maps
  (`Core (FGModuleCat ℝ)`), corresponding to `\cFin_{iso}`.
* `FinEuc`: bundled finite-dimensional real inner product spaces.
* `FinEucMono`: Euclidean spaces with isometric linear embeddings (`LinearIsometry`),
  corresponding to `\cEuc_{mono}`.
* `FinEucIso`: Euclidean spaces with linear isometry equivalences (`LinearIsometryEquiv`),
  corresponding to `\cEuc`.
* `FinEucEpi`: Euclidean spaces with linear coisometries (maps whose adjoint preserves norms),
  corresponding to `\cEuc_{epi} \simeq (\cEuc_{mono})^{op}` for contravariant index actions.
* `finEucMonoOpEquivFinEucEpi`: categorical equivalence `(FinEucMono)ᵒᵖ ≌ FinEucEpi` via
  adjoints.
* `finVecIso_not_subset_finEucMono` and `finEucMono_not_subset_finVecIso`: witnesses showing
  that neither `\cFin_{iso}` nor `\cEuc_{mono}` is contained in the other.

## Source correspondence

* `main.tex:73–75`: `\cFin`, `\cFin_{iso}`, `\cEuc`, `\cSet_{iso}`, and discrete index
  categories.
* `main.tex:168–172, 195, 201`: `\cEuc_{mono}`, coisometric index duality, and comparison
  between `\cFin_{iso}` and `\cEuc_{mono}`.

## Formalization notes

See `Papers/arxiv-1905.02072/README.md` (`## Formalization Notes`) and
`Papers/arxiv-1905.02072/Counterexamples.lean` regarding `\cEuc_{mono}` vs `\cEuc_{epi}` for
contravariant index maps (`main.tex:170`).
-/

public section

namespace Papers.arxiv_1905_02072

open CategoryTheory

universe u

/-- Category of finite sets and bijections (`\cSet_{iso}`). -/
abbrev SetIsoCat : Type (u + 1) :=
  Core FintypeCat.{u}

/-- Discrete category of finite index sets (`\cI` discrete). -/
abbrev DiscreteIndexCat : Type (u + 1) :=
  Discrete FintypeCat.{u}

/-- Category of finite-dimensional real vector spaces and linear maps (`\cFin`). -/
abbrev FinVecCat : Type (u + 1) :=
  FGModuleCat.{u} ℝ

/-- Category of finite-dimensional real vector spaces and invertible linear maps
(`\cFin_{iso}`). -/
abbrev FinVecIsoCat : Type (u + 1) :=
  Core (FGModuleCat.{u} ℝ)

/-- Forgetful functor from `SetIsoCat` to `Type u`. -/
@[expose]
noncomputable def setIsoForget : SetIsoCat.{u} ⥤ Type u :=
  Core.inclusion FintypeCat.{u} ⋙ forget FintypeCat.{u}

theorem setIsoForget_obj (I : SetIsoCat.{u}) : setIsoForget.obj I = I.of :=
  rfl

@[simp]
theorem setIsoForget_map {I J : SetIsoCat.{u}} (f : I ⟶ J) (x : I.of) :
    setIsoForget.map f x = f.iso.hom x :=
  rfl

/-- Forgetful functor from `DiscreteIndexCat` to `Type u`. -/
@[expose]
noncomputable def discreteIndexForget : DiscreteIndexCat.{u} ⥤ Type u :=
  Discrete.functor (fun I : FintypeCat.{u} ↦ (I : Type u))

@[simp]
theorem discreteIndexForget_obj (I : DiscreteIndexCat.{u}) :
    discreteIndexForget.obj I = I.as :=
  rfl

/-- Forgetful functor from `FinVecIsoCat` to `FinVecCat`. -/
@[expose]
noncomputable def finVecIsoToFinVec : FinVecIsoCat.{u} ⥤ FinVecCat.{u} :=
  Core.inclusion (FGModuleCat.{u} ℝ)

@[simp]
theorem finVecIsoToFinVec_obj (X : FinVecIsoCat.{u}) : finVecIsoToFinVec.obj X = X.of :=
  rfl

@[simp]
theorem finVecIsoToFinVec_map {X Y : FinVecIsoCat.{u}} (f : X ⟶ Y) :
    finVecIsoToFinVec.map f = f.iso.hom :=
  rfl

/-- Forgetful functor from `FinVecIsoCat` to `Type u`. -/
@[expose]
noncomputable def finVecIsoForget : FinVecIsoCat.{u} ⥤ Type u :=
  finVecIsoToFinVec ⋙ forget (FGModuleCat.{u} ℝ)

theorem finVecIsoForget_obj (X : FinVecIsoCat.{u}) : finVecIsoForget.obj X = X.of :=
  rfl

@[simp]
theorem finVecIsoForget_map {X Y : FinVecIsoCat.{u}} (f : X ⟶ Y) (x : X.of) :
    finVecIsoForget.map f x = f.iso.hom x :=
  rfl

/-- Bundled finite-dimensional real inner product space (object of Euclidean categories). -/
structure FinEuc : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Normed group structure. -/
  normedAddCommGroup : NormedAddCommGroup carrier
  /-- Real inner product structure. -/
  innerProductSpace : InnerProductSpace ℝ carrier
  /-- Finite dimensionality over `ℝ`. -/
  finiteDimensional : FiniteDimensional ℝ carrier

namespace FinEuc

instance instCoeSort : CoeSort FinEuc.{u} (Type u) :=
  ⟨FinEuc.carrier⟩

instance instNormedAddCommGroup (X : FinEuc.{u}) : NormedAddCommGroup X.carrier :=
  X.normedAddCommGroup

instance instInnerProductSpace (X : FinEuc.{u}) : InnerProductSpace ℝ X.carrier :=
  X.innerProductSpace

instance instFiniteDimensional (X : FinEuc.{u}) : FiniteDimensional ℝ X.carrier :=
  X.finiteDimensional

/-- Construct a `FinEuc` object from an existing finite-dimensional real inner product space. -/
@[expose]
def of (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : FinEuc.{u} where
  carrier := V
  normedAddCommGroup := inferInstance
  innerProductSpace := inferInstance
  finiteDimensional := inferInstance

@[simp]
theorem of_carrier (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : (of V : Type u) = V :=
  rfl

/-- Standard `n`-dimensional Euclidean space `ℝ^n` as a `FinEuc` object. -/
@[expose]
noncomputable def std (n : ℕ) : FinEuc.{0} :=
  of (EuclideanSpace ℝ (Fin n))

/-- The underlying finite-dimensional real vector space in `FinVecCat`. -/
abbrev toFinVec (X : FinEuc.{u}) : FinVecCat.{u} :=
  FGModuleCat.of ℝ X

@[simp]
theorem toFinVec_carrier (X : FinEuc.{u}) : (X.toFinVec : Type u) = X :=
  rfl

end FinEuc

/-- Objects of the category `\cEuc_{mono}` of Euclidean spaces and isometric embeddings. -/
structure FinEucMono : Type (u + 1) where
  /-- Underlying finite-dimensional real inner product space. -/
  of : FinEuc.{u}

namespace FinEucMono

instance instCoeSort : CoeSort FinEucMono.{u} (Type u) :=
  ⟨fun X ↦ X.of⟩

/-- Construct a `FinEucMono` object directly from a finite-dimensional inner product space. -/
@[expose]
def mkOf (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : FinEucMono.{u} :=
  ⟨FinEuc.of V⟩

@[simp]
theorem mkOf_of (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : (mkOf V : Type u) = V :=
  rfl

instance instCategory : Category.{u, u + 1} FinEucMono.{u} where
  Hom X Y := X.of →ₗᵢ[ℝ] Y.of
  id X := LinearIsometry.id
  comp f g := g.comp f
  id_comp f := by
    apply LinearIsometry.ext
    intro x
    rfl
  comp_id f := by
    apply LinearIsometry.ext
    intro x
    rfl
  assoc f g h := by
    apply LinearIsometry.ext
    intro x
    rfl

instance instCoeFunHom {X Y : FinEucMono.{u}} : CoeFun (X ⟶ Y) (fun _ ↦ X.of → Y.of) :=
  ⟨fun f x ↦ f.toLinearMap x⟩

@[ext]
theorem hom_ext {X Y : FinEucMono.{u}} {f g : X ⟶ Y}
    (h : ∀ x : X.of, f.toLinearMap x = g.toLinearMap x) : f = g :=
  LinearIsometry.ext h

@[simp]
theorem id_apply (X : FinEucMono.{u}) (x : X.of) : (𝟙 X : X ⟶ X) x = x :=
  rfl

@[simp]
theorem comp_apply {X Y Z : FinEucMono.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.of) :
    (f ≫ g) x = g (f x) :=
  rfl

@[simp]
theorem id_toLinearMap (X : FinEucMono.{u}) :
    (𝟙 X : X.of →ₗᵢ[ℝ] X.of).toLinearMap = LinearMap.id :=
  rfl

@[simp]
theorem comp_toLinearMap {X Y Z : FinEucMono.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toLinearMap = g.toLinearMap.comp f.toLinearMap :=
  rfl

/-- Every morphism `f : X ⟶ Y` in `FinEucMono` satisfies `f† ∘ f = id`. -/
theorem adjoint_comp_self {X Y : FinEucMono.{u}} (f : X ⟶ Y) :
    f.toLinearMap.adjoint ∘ₗ f.toLinearMap = LinearMap.id := by
  ext x
  refine ext_inner_left ℝ fun y ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.id_apply]
  exact LinearIsometry.inner_map_map f y x

/-- Forgetful functor from `FinEucMono` to `FinVecCat`. -/
@[expose]
def toFinVec : FinEucMono.{u} ⥤ FinVecCat.{u} where
  obj X := X.of.toFinVec
  map f := FGModuleCat.ofHom f.toLinearMap
  map_id _ := by
    apply FGModuleCat.hom_ext
    rfl
  map_comp _ _ := by
    apply FGModuleCat.hom_ext
    rfl

@[simp]
theorem toFinVec_obj (X : FinEucMono.{u}) : toFinVec.obj X = X.of.toFinVec :=
  rfl

@[simp]
theorem toFinVec_map {X Y : FinEucMono.{u}} (f : X ⟶ Y) :
    toFinVec.map f = FGModuleCat.ofHom f.toLinearMap :=
  rfl

/-- Forgetful functor from `FinEucMono` to `Type u`. -/
@[expose]
noncomputable def forget : FinEucMono.{u} ⥤ Type u :=
  toFinVec ⋙ CategoryTheory.forget (FGModuleCat.{u} ℝ)

theorem forget_obj (X : FinEucMono.{u}) : forget.obj X = X.of :=
  rfl

@[simp]
theorem forget_map {X Y : FinEucMono.{u}} (f : X ⟶ Y) (x : X.of) : forget.map f x = f x :=
  rfl

end FinEucMono

/-- Objects of the category `\cEuc` of Euclidean spaces and orthogonal isomorphisms. -/
structure FinEucIso : Type (u + 1) where
  /-- Underlying finite-dimensional real inner product space. -/
  of : FinEuc.{u}

namespace FinEucIso

instance instCoeSort : CoeSort FinEucIso.{u} (Type u) :=
  ⟨fun X ↦ X.of⟩

instance instCategory : Category.{u, u + 1} FinEucIso.{u} where
  Hom X Y := X.of ≃ₗᵢ[ℝ] Y.of
  id X := LinearIsometryEquiv.refl ℝ X.of
  comp f g := f.trans g
  id_comp f := by
    apply LinearIsometryEquiv.ext
    intro x
    rfl
  comp_id f := by
    apply LinearIsometryEquiv.ext
    intro x
    rfl
  assoc f g h := by
    apply LinearIsometryEquiv.ext
    intro x
    rfl

instance instCoeFunHom {X Y : FinEucIso.{u}} : CoeFun (X ⟶ Y) (fun _ ↦ X.of → Y.of) :=
  ⟨fun f x ↦ f.toLinearEquiv x⟩

@[ext]
theorem hom_ext {X Y : FinEucIso.{u}} {f g : X ⟶ Y}
    (h : ∀ x : X.of, f.toLinearEquiv x = g.toLinearEquiv x) : f = g :=
  LinearIsometryEquiv.ext h

@[simp]
theorem id_apply (X : FinEucIso.{u}) (x : X.of) : (𝟙 X : X ⟶ X) x = x :=
  rfl

@[simp]
theorem comp_apply {X Y Z : FinEucIso.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.of) :
    (f ≫ g) x = g (f x) :=
  rfl

/-- Inclusion functor `FinEucIso ⥤ FinEucMono`. -/
@[expose]
def toFinEucMono : FinEucIso.{u} ⥤ FinEucMono.{u} where
  obj X := ⟨X.of⟩
  map f := f.toLinearIsometry
  map_id _ := by
    apply LinearIsometry.ext
    intro x
    rfl
  map_comp _ _ := by
    apply LinearIsometry.ext
    intro x
    rfl

/-- Inclusion functor `FinEucIso ⥤ FinVecIsoCat`. -/
@[expose]
def toFinVecIso : FinEucIso.{u} ⥤ FinVecIsoCat.{u} where
  obj X := Core.mk X.of.toFinVec
  map f := CoreHom.mk f.toLinearEquiv.toFGModuleCatIso
  map_id _ := by
    apply Core.hom_ext
    ext
    rfl
  map_comp _ _ := by
    apply Core.hom_ext
    ext
    rfl

end FinEucIso

/-- Objects of the category `\cEuc_{epi}` of Euclidean spaces and linear coisometries. -/
structure FinEucEpi : Type (u + 1) where
  /-- Underlying finite-dimensional real inner product space. -/
  of : FinEuc.{u}

/-- Morphism in `FinEucEpi`: a linear map whose adjoint is an isometry (`a ∘ a† = id`). -/
@[ext]
structure FinEucEpiHom (X Y : FinEucEpi.{u}) : Type u where
  /-- Underlying linear map `X →ₗ[ℝ] Y`. -/
  toLinearMap : X.of →ₗ[ℝ] Y.of
  /-- Adjoint preserves Euclidean norms (`toLinearMap.adjoint` is an isometry). -/
  norm_adjoint : ∀ y : Y.of, ‖toLinearMap.adjoint y‖ = ‖y‖

namespace FinEucEpi

instance instCoeSort : CoeSort FinEucEpi.{u} (Type u) :=
  ⟨fun X ↦ X.of⟩

/-- Construct a `FinEucEpi` object directly from a finite-dimensional inner product space. -/
@[expose]
def mkOf (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : FinEucEpi.{u} :=
  ⟨FinEuc.of V⟩

@[simp]
theorem mkOf_of (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : (mkOf V : Type u) = V :=
  rfl

instance instCategory : Category.{u, u + 1} FinEucEpi.{u} where
  Hom X Y := FinEucEpiHom X Y
  id X :=
    { toLinearMap := LinearMap.id
      norm_adjoint := fun y ↦ by rw [LinearMap.adjoint_id, LinearMap.id_apply] }
  comp f g :=
    { toLinearMap := g.toLinearMap.comp f.toLinearMap
      norm_adjoint := fun z ↦ by
        rw [LinearMap.adjoint_comp, LinearMap.comp_apply, f.norm_adjoint, g.norm_adjoint] }
  id_comp f := by
    apply FinEucEpiHom.ext
    rfl
  comp_id f := by
    apply FinEucEpiHom.ext
    rfl
  assoc f g h := by
    apply FinEucEpiHom.ext
    rfl

@[ext]
theorem hom_ext {X Y : FinEucEpi.{u}} {f g : X ⟶ Y}
    (h : f.toLinearMap = g.toLinearMap) : f = g :=
  FinEucEpiHom.ext h

@[simp]
theorem id_toLinearMap (X : FinEucEpi.{u}) : (𝟙 X : X ⟶ X).toLinearMap = LinearMap.id :=
  rfl

@[simp]
theorem comp_toLinearMap {X Y Z : FinEucEpi.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toLinearMap = g.toLinearMap.comp f.toLinearMap :=
  rfl

/-- The adjoint of a coisometry `f : X ⟶ Y` in `FinEucEpi` is a `LinearIsometry` `Y →ₗᵢ[ℝ] X`. -/
@[expose]
noncomputable def adjointIsometry {X Y : FinEucEpi.{u}} (f : X ⟶ Y) : Y.of →ₗᵢ[ℝ] X.of where
  toLinearMap := f.toLinearMap.adjoint
  norm_map' := f.norm_adjoint

@[simp]
theorem adjointIsometry_toLinearMap {X Y : FinEucEpi.{u}} (f : X ⟶ Y) :
    (adjointIsometry f).toLinearMap = f.toLinearMap.adjoint :=
  rfl

@[simp]
theorem adjointIsometry_apply {X Y : FinEucEpi.{u}} (f : X ⟶ Y) (y : Y.of) :
    adjointIsometry f y = f.toLinearMap.adjoint y :=
  rfl

/-- Every morphism `f : X ⟶ Y` in `FinEucEpi` satisfies `f ∘ f† = id`. -/
theorem self_comp_adjoint {X Y : FinEucEpi.{u}} (f : X ⟶ Y) :
    f.toLinearMap ∘ₗ f.toLinearMap.adjoint = LinearMap.id := by
  have h := FinEucMono.adjoint_comp_self (X := ⟨Y.of⟩) (Y := ⟨X.of⟩) (adjointIsometry f)
  simpa [adjointIsometry] using h

/-- Every morphism `f : X ⟶ Y` in `FinEucEpi` is surjective. -/
theorem surjective {X Y : FinEucEpi.{u}} (f : X ⟶ Y) : Function.Surjective f.toLinearMap := by
  intro y
  refine ⟨f.toLinearMap.adjoint y, ?_⟩
  have h := LinearMap.congr_fun (self_comp_adjoint f) y
  simpa using h

/-- Construct a `FinEucEpi` morphism from a `LinearIsometry` in the opposite direction. -/
@[expose]
noncomputable def ofAdjointIsometry {X Y : FinEucEpi.{u}} (g : Y.of →ₗᵢ[ℝ] X.of) : X ⟶ Y where
  toLinearMap := g.toLinearMap.adjoint
  norm_adjoint := fun y ↦ by
    rw [LinearMap.adjoint_adjoint]
    exact g.norm_map y

@[simp]
theorem ofAdjointIsometry_toLinearMap {X Y : FinEucEpi.{u}} (g : Y.of →ₗᵢ[ℝ] X.of) :
    (ofAdjointIsometry g).toLinearMap = g.toLinearMap.adjoint :=
  rfl

/-- Forgetful functor from `FinEucEpi` to `FinVecCat`. -/
@[expose]
def toFinVec : FinEucEpi.{u} ⥤ FinVecCat.{u} where
  obj X := X.of.toFinVec
  map f := FGModuleCat.ofHom f.toLinearMap
  map_id _ := by
    apply FGModuleCat.hom_ext
    rfl
  map_comp _ _ := by
    apply FGModuleCat.hom_ext
    rfl

@[simp]
theorem toFinVec_obj (X : FinEucEpi.{u}) : toFinVec.obj X = X.of.toFinVec :=
  rfl

@[simp]
theorem toFinVec_map {X Y : FinEucEpi.{u}} (f : X ⟶ Y) :
    toFinVec.map f = FGModuleCat.ofHom f.toLinearMap :=
  rfl

/-- Forgetful functor from `FinEucEpi` to `Type u`. -/
@[expose]
noncomputable def forget : FinEucEpi.{u} ⥤ Type u :=
  toFinVec ⋙ CategoryTheory.forget (FGModuleCat.{u} ℝ)

theorem forget_obj (X : FinEucEpi.{u}) : forget.obj X = X.of :=
  rfl

@[simp]
theorem forget_map {X Y : FinEucEpi.{u}} (f : X ⟶ Y) (x : X.of) :
    forget.map f x = f.toLinearMap x :=
  rfl

end FinEucEpi

/-- Functor `(FinEucMono)ᵒᵖ ⥤ FinEucEpi` sending an isometric embedding `a : I →ₗᵢ[ℝ] I'`
to its adjoint coisometry `a† : I' ⟶ I`. -/
@[expose]
noncomputable def finEucMonoOpToFinEucEpi : (FinEucMono.{u})ᵒᵖ ⥤ FinEucEpi.{u} where
  obj X := ⟨X.unop.of⟩
  map {X Y} f := FinEucEpi.ofAdjointIsometry f.unop
  map_id _ := by
    ext
    simp
  map_comp _ _ := by
    ext
    simp [LinearMap.adjoint_comp]

/-- Functor `FinEucEpi ⥤ (FinEucMono)ᵒᵖ` sending a coisometry `a : I' ⟶ I`
to its adjoint isometric embedding `a† : I →ₗᵢ[ℝ] I'`. -/
@[expose]
noncomputable def finEucEpiToFinEucMonoOp : FinEucEpi.{u} ⥤ (FinEucMono.{u})ᵒᵖ where
  obj X := Opposite.op ⟨X.of⟩
  map {X Y} f := Quiver.Hom.op (FinEucEpi.adjointIsometry f : (⟨Y.of⟩ : FinEucMono.{u}) ⟶ ⟨X.of⟩)
  map_id X := by
    apply Quiver.Hom.unop_inj
    apply LinearIsometry.ext
    intro x
    change (LinearMap.adjoint (LinearMap.id : X.of →ₗ[ℝ] X.of)) x = x
    simp
  map_comp {X Y Z} f g := by
    apply Quiver.Hom.unop_inj
    apply LinearIsometry.ext
    intro x
    change (LinearMap.adjoint (g.toLinearMap.comp f.toLinearMap)) x =
      (LinearMap.adjoint f.toLinearMap) ((LinearMap.adjoint g.toLinearMap) x)
    simp [LinearMap.adjoint_comp]

/-- Categorical equivalence `(FinEucMono)ᵒᵖ ≌ FinEucEpi` via Hilbert-space adjoints. -/
@[expose]
noncomputable def finEucMonoOpEquivFinEucEpi : (FinEucMono.{u})ᵒᵖ ≌ FinEucEpi.{u} :=
  CategoryTheory.Equivalence.mk finEucMonoOpToFinEucEpi finEucEpiToFinEucMonoOp
    (NatIso.ofComponents (fun X ↦ Iso.refl X) (fun {X Y} f ↦ by
      apply Quiver.Hom.unop_inj
      apply LinearIsometry.ext
      intro x
      change f.unop.toLinearMap x = (LinearMap.adjoint (LinearMap.adjoint f.unop.toLinearMap)) x
      rw [LinearMap.adjoint_adjoint]))
    (NatIso.ofComponents (fun X ↦ Iso.refl X) (fun {X Y} f ↦ by
      ext x
      simp [finEucMonoOpToFinEucEpi, finEucEpiToFinEucMonoOp]))

/-- There exists an invertible linear map (`\cFin_{iso}`) that is not norm-preserving
(`\cEuc_{mono}`), namely scaling on `ℝ^2` (or `ℝ`) by `2`. -/
theorem finVecIso_not_subset_finEucMono :
    ∃ (X : FinEuc.{0}) (e : X.toFinVec ≅ X.toFinVec),
      ¬ ∀ v : X, ‖(FGModuleCat.isoToLinearEquiv e v : X)‖ = ‖v‖ := by
  refine ⟨FinEuc.std 1, ?_, ?_⟩
  · exact (LinearEquiv.smulOfNeZero ℝ (FinEuc.std 1) (2 : ℝ) two_ne_zero).toFGModuleCatIso
  · intro h
    let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have hv := h v
    have hnorm : ‖v‖ = 1 := by
      simp [v, PiLp.norm_eq_of_L2]
    have hv2 : ‖(2 : ℝ) • v‖ = ‖v‖ := hv
    rw [norm_smul, Real.norm_ofNat, hnorm] at hv2
    linarith

/-- There exists a morphism in `\cEuc_{mono}` (an isometric linear embedding into a higher
dimensional Euclidean space) that is not an isomorphism in `\cFin_{iso}`. -/
theorem finEucMono_not_subset_finVecIso :
    ∃ (X Y : FinEucMono.{0}) (f : X ⟶ Y),
      ¬ Function.Bijective (f : X.of → Y.of) := by
  let emb : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, 0]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i
        · simp
        · simp
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i
        · simp
        · simp }
  let f : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toLinearMap := emb
      norm_map' := fun x ↦ by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_one]
        simp [emb] }
  refine ⟨FinEucMono.mkOf (EuclideanSpace ℝ (Fin 1)),
    FinEucMono.mkOf (EuclideanSpace ℝ (Fin 2)), f, fun hbij ↦ ?_⟩
  obtain ⟨x, hx⟩ := hbij.2 (WithLp.toLp 2 ![0, (1 : ℝ)])
  have h1 : (f x) 1 = (WithLp.toLp 2 ![0, (1 : ℝ)]) 1 :=
    congrArg (fun (z : EuclideanSpace ℝ (Fin 2)) ↦ z 1) hx
  simp [f, emb] at h1

end Papers.arxiv_1905_02072
