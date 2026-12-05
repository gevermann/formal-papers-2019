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

public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Products.Basic
public import Papers.arxiv_1905_02072.Categories

/-!
# Categorical Framework for Invariant Learning Algorithms

This module formalizes the dataset functor `D`, the output-function functor `P`, and the
naturality/dinaturality characterization of invariant supervised learning algorithms from
`arXiv:1905.02072v1`, Section 2 (`main.tex:77–121`) and Section 3 (`main.tex:170`).

## Main declarations

* `datasetFunctor`: dataset functor `D : 𝒞X × 𝒞Y × 𝒞Iᵒᵖ ⥤ Type w` mapping `(X, Y, op I)`
  to pairs `(x : I → X, y : I → Y)`.
* `outputFunFunctor`: output functor `P : 𝒞Xᵒᵖ × 𝒞Y × 𝒞Iᵒᵖ ⥤ Type w` mapping `(op X, Y, op I)`
  to all functions `X → Y`, contravariant in `X`, covariant in `Y`, and invariant in `I`.
* `linDatasetFunctor`: linear-map dataset functor mapping `(X, Y, op I)` to pairs of linear
  maps `(x : I →ₗ[ℝ] X, y : I →ₗ[ℝ] Y)`.
* `fullRankDatasetFunctor`: subfunctor of `linDatasetFunctor` on `FinVecIsoCat × FinVecCat ×
  FinEucEpiᵒᵖ` restricting to surjective predictor maps `x : I →ₗ[ℝ] X`.
* `linDatasetCovariantFunctor` and `fullRankDatasetCovariantFunctor`: covariant-index dataset
  functors on `FinEucMono` acting by adjoint coisometries `(x, y) ↦ (x ∘ a†, y ∘ a†)`.
* `outputLinFunctor`: linear-map output functor mapping `(op X, Y, op I)` to `X →ₗ[ℝ] Y`.
* `IsInvariantAlgorithm` and `IsInvariantAlgorithmCovariant`: invariance conditions combining
  target naturality (`\cY`), predictor dinaturality (`\cX`), and index naturality (`\cI`).

## Source correspondence

* `main.tex:79–86`: dataset functor `D` and output functor `P` (set-valued).
* `main.tex:87–121`: invariant learning algorithm `\alpha_{X,Y,I}`, target naturality diagram
  (`main.tex:92–96`), predictor dinaturality diagram (`main.tex:106–110`), and index
  naturality diagram (`main.tex:116–120`).
* `main.tex:170`: linear-map dataset functor for vector-space index categories.

## Formalization notes

Uses the consistent contravariant action `D(1_X, 1_Y, σ) : D(X, Y, I) → D(X, Y, I')` for
`σ : I' ⟶ I` (`main.tex:79, 170`) and `f' = f ∘ ξ` (`main.tex:83, 106–110`), correcting the
typo in `main.tex:103` and reversed arrow labels in `main.tex:113, 117`.
See `Papers/arxiv-1905.02072/README.md` (`## Formalization Notes`) and
`Papers/arxiv-1905.02072/Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_1905_02072

open CategoryTheory
open scoped CategoryTheory.Prod

universe v₁ v₂ v₃ u₁ u₂ u₃ w

section SetIndexed

variable {𝒞X : Type u₁} [Category.{v₁} 𝒞X]
variable {𝒞Y : Type u₂} [Category.{v₂} 𝒞Y]
variable {𝒞I : Type u₃} [Category.{v₃} 𝒞I]

/-- Set-indexed dataset functor `D : 𝒞X × 𝒞Y × 𝒞Iᵒᵖ ⥤ Type w` sending `(X, Y, op I)` to pairs
`(x : U_I I → U_X X, y : U_I I → U_Y Y)` (`main.tex:79`). -/
@[expose]
def datasetFunctor (U_X : 𝒞X ⥤ Type w) (U_Y : 𝒞Y ⥤ Type w) (U_I : 𝒞I ⥤ Type w) :
    𝒞X × 𝒞Y × 𝒞Iᵒᵖ ⥤ Type w where
  obj p := (U_I.obj p.2.2.unop → U_X.obj p.1) × (U_I.obj p.2.2.unop → U_Y.obj p.2.1)
  map {p q} f := ↾fun d ↦
    (fun i ↦ U_X.map f.1 (d.1 (U_I.map f.2.2.unop i)),
     fun i ↦ U_Y.map f.2.1 (d.2 (U_I.map f.2.2.unop i)))
  map_id p := by
    ext d i
    · simp
    · simp
  map_comp {p q r} f g := by
    ext d i
    · simp
    · simp

theorem datasetFunctor_obj (U_X : 𝒞X ⥤ Type w) (U_Y : 𝒞Y ⥤ Type w) (U_I : 𝒞I ⥤ Type w)
    (X : 𝒞X) (Y : 𝒞Y) (I : 𝒞I) :
    (datasetFunctor U_X U_Y U_I).obj (X, Y, Opposite.op I) =
      ((U_I.obj I → U_X.obj X) × (U_I.obj I → U_Y.obj Y)) :=
  rfl

@[simp]
theorem datasetFunctor_map_apply (U_X : 𝒞X ⥤ Type w) (U_Y : 𝒞Y ⥤ Type w) (U_I : 𝒞I ⥤ Type w)
    {X X' : 𝒞X} {Y Y' : 𝒞Y} {I I' : 𝒞I}
    (ξ : X ⟶ X') (η : Y ⟶ Y') (σ : I' ⟶ I)
    (d : (U_I.obj I → U_X.obj X) × (U_I.obj I → U_Y.obj Y)) :
    (datasetFunctor U_X U_Y U_I).map (ξ ×ₘ (η ×ₘ σ.op)) d =
      (fun i ↦ U_X.map ξ (d.1 (U_I.map σ i)),
       fun i ↦ U_Y.map η (d.2 (U_I.map σ i))) :=
  rfl

/-- Canonical equivalence identifying a pair `(x : I → X, y : I → Y)` with an indexed family
`i ↦ (x i, y i)` (`main.tex:79`). -/
@[expose]
def datasetProdEquiv (X Y I : Type w) : ((I → X) × (I → Y)) ≃ (I → X × Y) where
  toFun d i := (d.1 i, d.2 i)
  invFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem datasetProdEquiv_apply {X Y I : Type w} (d : (I → X) × (I → Y)) (i : I) :
    datasetProdEquiv X Y I d i = (d.1 i, d.2 i) :=
  rfl

/-- Output-function functor `P : 𝒞Xᵒᵖ × 𝒞Y × 𝒞Iᵒᵖ ⥤ Type w` sending `(op X, Y, op I)` to all
functions `U_X X → U_Y Y`, contravariant in `X` and invariant in `I` (`main.tex:81–83`). -/
@[expose]
def outputFunFunctor (U_X : 𝒞X ⥤ Type w) (U_Y : 𝒞Y ⥤ Type w) (𝒞I : Type u₃)
    [Category.{v₃} 𝒞I] :
    𝒞Xᵒᵖ × 𝒞Y × 𝒞Iᵒᵖ ⥤ Type w where
  obj p := U_X.obj p.1.unop → U_Y.obj p.2.1
  map {p q} f := ↾fun g x ↦ U_Y.map f.2.1 (g (U_X.map f.1.unop x))
  map_id p := by
    ext g x
    simp
  map_comp {p q r} f g := by
    ext h x
    simp

theorem outputFunFunctor_obj (U_X : 𝒞X ⥤ Type w) (U_Y : 𝒞Y ⥤ Type w) (X : 𝒞X) (Y : 𝒞Y)
    (I : 𝒞I) :
    (outputFunFunctor U_X U_Y 𝒞I).obj (Opposite.op X, Y, Opposite.op I) =
      (U_X.obj X → U_Y.obj Y) :=
  rfl

@[simp]
theorem outputFunFunctor_map_apply (U_X : 𝒞X ⥤ Type w) (U_Y : 𝒞Y ⥤ Type w)
    {X X' : 𝒞X} {Y Y' : 𝒞Y} {I I' : 𝒞I}
    (ξ : X' ⟶ X) (η : Y ⟶ Y') (σ : I' ⟶ I)
    (g : U_X.obj X → U_Y.obj Y) (x' : U_X.obj X') :
    (outputFunFunctor U_X U_Y 𝒞I).map (ξ.op ×ₘ (η ×ₘ σ.op)) g x' =
      U_Y.map η (g (U_X.map ξ x')) :=
  rfl

end SetIndexed

section LinearIndexed

variable {𝒞X : Type u₁} [Category.{v₁} 𝒞X]
variable {𝒞Y : Type u₂} [Category.{v₂} 𝒞Y]
variable {𝒞I : Type u₃} [Category.{v₃} 𝒞I]

/-- Linear-map dataset functor `D_{lin} : 𝒞X × 𝒞Y × 𝒞Iᵒᵖ ⥤ Type w` sending `(X, Y, op I)` to
pairs of linear maps `(x : I →ₗ[ℝ] X, y : I →ₗ[ℝ] Y)` (`main.tex:170`). -/
@[expose]
def linDatasetFunctor (F_X : 𝒞X ⥤ FinVecCat.{w}) (F_Y : 𝒞Y ⥤ FinVecCat.{w})
    (F_I : 𝒞I ⥤ FinVecCat.{w}) : 𝒞X × 𝒞Y × 𝒞Iᵒᵖ ⥤ Type w where
  obj p := (F_I.obj p.2.2.unop →ₗ[ℝ] F_X.obj p.1) ×
    (F_I.obj p.2.2.unop →ₗ[ℝ] F_Y.obj p.2.1)
  map {p q} f := ↾fun d ↦
    ((F_X.map f.1).hom.hom ∘ₗ d.1 ∘ₗ (F_I.map f.2.2.unop).hom.hom,
     (F_Y.map f.2.1).hom.hom ∘ₗ d.2 ∘ₗ (F_I.map f.2.2.unop).hom.hom)
  map_id p := by
    ext d v
    · simp
    · simp
  map_comp {p q r} f g := by
    ext d v
    · simp
    · simp

theorem linDatasetFunctor_obj (F_X : 𝒞X ⥤ FinVecCat.{w}) (F_Y : 𝒞Y ⥤ FinVecCat.{w})
    (F_I : 𝒞I ⥤ FinVecCat.{w}) (X : 𝒞X) (Y : 𝒞Y) (I : 𝒞I) :
    (linDatasetFunctor F_X F_Y F_I).obj (X, Y, Opposite.op I) =
      ((F_I.obj I →ₗ[ℝ] F_X.obj X) × (F_I.obj I →ₗ[ℝ] F_Y.obj Y)) :=
  rfl

@[simp]
theorem linDatasetFunctor_map_apply (F_X : 𝒞X ⥤ FinVecCat.{w}) (F_Y : 𝒞Y ⥤ FinVecCat.{w})
    (F_I : 𝒞I ⥤ FinVecCat.{w}) {X X' : 𝒞X} {Y Y' : 𝒞Y} {I I' : 𝒞I}
    (ξ : X ⟶ X') (η : Y ⟶ Y') (σ : I' ⟶ I)
    (d : (F_I.obj I →ₗ[ℝ] F_X.obj X) × (F_I.obj I →ₗ[ℝ] F_Y.obj Y)) :
    (linDatasetFunctor F_X F_Y F_I).map (ξ ×ₘ (η ×ₘ σ.op)) d =
      ((F_X.map ξ).hom.hom ∘ₗ d.1 ∘ₗ (F_I.map σ).hom.hom,
       (F_Y.map η).hom.hom ∘ₗ d.2 ∘ₗ (F_I.map σ).hom.hom) :=
  rfl

/-- Linear-map output functor `P_{lin} : 𝒞Xᵒᵖ × 𝒞Y × 𝒞Iᵒᵖ ⥤ Type w` sending `(op X, Y, op I)`
to `F_X X →ₗ[ℝ] F_Y Y` (`main.tex:81, 148`). -/
@[expose]
def outputLinFunctor (F_X : 𝒞X ⥤ FinVecCat.{w}) (F_Y : 𝒞Y ⥤ FinVecCat.{w})
    (𝒞I : Type u₃) [Category.{v₃} 𝒞I] : 𝒞Xᵒᵖ × 𝒞Y × 𝒞Iᵒᵖ ⥤ Type w where
  obj p := F_X.obj p.1.unop →ₗ[ℝ] F_Y.obj p.2.1
  map {p q} f := ↾fun g ↦ (F_Y.map f.2.1).hom.hom ∘ₗ g ∘ₗ (F_X.map f.1.unop).hom.hom
  map_id p := by
    ext g v
    simp
  map_comp {p q r} f g := by
    ext h v
    simp

theorem outputLinFunctor_obj (F_X : 𝒞X ⥤ FinVecCat.{w}) (F_Y : 𝒞Y ⥤ FinVecCat.{w})
    (X : 𝒞X) (Y : 𝒞Y) (I : 𝒞I) :
    (outputLinFunctor F_X F_Y 𝒞I).obj (Opposite.op X, Y, Opposite.op I) =
      (F_X.obj X →ₗ[ℝ] F_Y.obj Y) :=
  rfl

@[simp]
theorem outputLinFunctor_map_apply (F_X : 𝒞X ⥤ FinVecCat.{w}) (F_Y : 𝒞Y ⥤ FinVecCat.{w})
    {X X' : 𝒞X} {Y Y' : 𝒞Y} {I I' : 𝒞I}
    (ξ : X' ⟶ X) (η : Y ⟶ Y') (σ : I' ⟶ I)
    (g : F_X.obj X →ₗ[ℝ] F_Y.obj Y) :
    (outputLinFunctor F_X F_Y 𝒞I).map (ξ.op ×ₘ (η ×ₘ σ.op)) g =
      (F_Y.map η).hom.hom ∘ₗ g ∘ₗ (F_X.map ξ).hom.hom :=
  rfl

/-- Full-rank subfunctor of `linDatasetFunctor` on `FinVecIsoCat × FinVecCat × FinEucEpiᵒᵖ`
restricting to datasets `(x, y)` whose predictor map `x : I →ₗ[ℝ] X` is surjective
(`main.tex:154, 160`). -/
@[expose]
def fullRankDatasetFunctor :
    FinVecIsoCat.{w} × FinVecCat.{w} × (FinEucEpi.{w})ᵒᵖ ⥤ Type w where
  obj p :=
    { d : (p.2.2.unop.of →ₗ[ℝ] p.1.of) × (p.2.2.unop.of →ₗ[ℝ] p.2.1) //
      Function.Surjective d.1 }
  map {p q} f := ↾fun ⟨d, hd⟩ ↦
    ⟨(f.1.iso.hom.hom.hom ∘ₗ d.1 ∘ₗ f.2.2.unop.toLinearMap,
      f.2.1.hom.hom ∘ₗ d.2 ∘ₗ f.2.2.unop.toLinearMap),
     by
       intro u
       obtain ⟨x₀, hx₀⟩ := (FGModuleCat.isoToLinearEquiv f.1.iso).surjective u
       obtain ⟨v₀, hv₀⟩ := hd x₀
       obtain ⟨w₀, hw₀⟩ := FinEucEpi.surjective f.2.2.unop v₀
       refine ⟨w₀, ?_⟩
       simp only [LinearMap.comp_apply, hw₀, hv₀]
       exact hx₀⟩
  map_id p := by
    ext ⟨d, _⟩ v
    · simp
    · simp
  map_comp {p q r} f g := by
    ext ⟨d, _⟩ v
    · simp
    · simp

theorem fullRankDatasetFunctor_obj (X : FinVecIsoCat.{w}) (Y : FinVecCat.{w})
    (I : FinEucEpi.{w}) :
    fullRankDatasetFunctor.obj (X, Y, Opposite.op I) =
      { d : (I.of →ₗ[ℝ] X.of) × (I.of →ₗ[ℝ] Y) // Function.Surjective d.1 } :=
  rfl

@[simp]
theorem fullRankDatasetFunctor_map_coe {X X' : FinVecIsoCat.{w}} {Y Y' : FinVecCat.{w}}
    {I I' : FinEucEpi.{w}} (ξ : X ⟶ X') (η : Y ⟶ Y') (a : I' ⟶ I)
    (d : fullRankDatasetFunctor.obj (X, Y, Opposite.op I)) :
    (fullRankDatasetFunctor.map (ξ ×ₘ (η ×ₘ a.op)) d).1 =
      (ξ.iso.hom.hom.hom ∘ₗ d.1.1 ∘ₗ a.toLinearMap,
       η.hom.hom ∘ₗ d.1.2 ∘ₗ a.toLinearMap) :=
  rfl

/-- Covariant index functor on `FinEucMono` sending `a : I ⟶ I'` to the adjoint coisometry
`(x, y) ↦ (x ∘ a†, y ∘ a†)` (`main.tex:168`). -/
@[expose]
noncomputable def linDatasetCovariantFunctor (F_X : 𝒞X ⥤ FinVecCat.{w})
    (F_Y : 𝒞Y ⥤ FinVecCat.{w}) : 𝒞X × 𝒞Y × FinEucMono.{w} ⥤ Type w :=
  ((Functor.id 𝒞X).prod ((Functor.id 𝒞Y).prod finEucMonoOpToFinEucEpi.rightOp)) ⋙
    linDatasetFunctor F_X F_Y FinEucEpi.toFinVec

theorem linDatasetCovariantFunctor_obj (F_X : 𝒞X ⥤ FinVecCat.{w})
    (F_Y : 𝒞Y ⥤ FinVecCat.{w}) (X : 𝒞X) (Y : 𝒞Y) (I : FinEucMono.{w}) :
    (linDatasetCovariantFunctor F_X F_Y).obj (X, Y, I) =
      ((I.of →ₗ[ℝ] F_X.obj X) × (I.of →ₗ[ℝ] F_Y.obj Y)) :=
  rfl

@[simp]
theorem linDatasetCovariantFunctor_map_apply (F_X : 𝒞X ⥤ FinVecCat.{w})
    (F_Y : 𝒞Y ⥤ FinVecCat.{w}) {X X' : 𝒞X} {Y Y' : 𝒞Y} {I I' : FinEucMono.{w}}
    (ξ : X ⟶ X') (η : Y ⟶ Y') (a : I ⟶ I')
    (d : (I.of →ₗ[ℝ] F_X.obj X) × (I.of →ₗ[ℝ] F_Y.obj Y)) :
    (linDatasetCovariantFunctor F_X F_Y).map (ξ ×ₘ (η ×ₘ a)) d =
      ((F_X.map ξ).hom.hom ∘ₗ d.1 ∘ₗ a.toLinearMap.adjoint,
       (F_Y.map η).hom.hom ∘ₗ d.2 ∘ₗ a.toLinearMap.adjoint) :=
  rfl

/-- Covariant full-rank dataset functor on `FinVecIsoCat × FinVecCat × FinEucMono`. -/
@[expose]
noncomputable def fullRankDatasetCovariantFunctor :
    FinVecIsoCat.{w} × FinVecCat.{w} × FinEucMono.{w} ⥤ Type w :=
  ((Functor.id FinVecIsoCat.{w}).prod
    ((Functor.id FinVecCat.{w}).prod finEucMonoOpToFinEucEpi.rightOp)) ⋙
    fullRankDatasetFunctor

theorem fullRankDatasetCovariantFunctor_obj (X : FinVecIsoCat.{w}) (Y : FinVecCat.{w})
    (I : FinEucMono.{w}) :
    fullRankDatasetCovariantFunctor.obj (X, Y, I) =
      { d : (I.of →ₗ[ℝ] X.of) × (I.of →ₗ[ℝ] Y) // Function.Surjective d.1 } :=
  rfl

@[simp]
theorem fullRankDatasetCovariantFunctor_map_coe {X X' : FinVecIsoCat.{w}}
    {Y Y' : FinVecCat.{w}} {I I' : FinEucMono.{w}}
    (ξ : X ⟶ X') (η : Y ⟶ Y') (a : I ⟶ I')
    (d : fullRankDatasetCovariantFunctor.obj (X, Y, I)) :
    (fullRankDatasetCovariantFunctor.map (ξ ×ₘ (η ×ₘ a)) d).1 =
      (ξ.iso.hom.hom.hom ∘ₗ d.1.1 ∘ₗ a.toLinearMap.adjoint,
       η.hom.hom ∘ₗ d.1.2 ∘ₗ a.toLinearMap.adjoint) :=
  rfl

end LinearIndexed

section Invariance

variable {𝒞X : Type u₁} [Category.{v₁} 𝒞X]
variable {𝒞Y : Type u₂} [Category.{v₂} 𝒞Y]
variable {𝒞I : Type u₃} [Category.{v₃} 𝒞I]

/-- A learning algorithm from dataset functor `D` to output functor `P` assigns a map
`α X Y I : D(X, Y, op I) → P(op X, Y, op I)` for each `(X, Y, I)` (`main.tex:87`). -/
abbrev LearningAlgorithm (D : 𝒞X × 𝒞Y × 𝒞Iᵒᵖ ⥤ Type w)
    (P : 𝒞Xᵒᵖ × 𝒞Y × 𝒞Iᵒᵖ ⥤ Type w) : Type _ :=
  ∀ (X : 𝒞X) (Y : 𝒞Y) (I : 𝒞I),
    D.obj (X, Y, Opposite.op I) → P.obj (Opposite.op X, Y, Opposite.op I)

/-- An invariant learning algorithm satisfies target naturality (`\cY`), predictor
dinaturality (`\cX`), and index naturality (`\cI`) (`main.tex:89–121`). -/
structure IsInvariantAlgorithm {D : 𝒞X × 𝒞Y × 𝒞Iᵒᵖ ⥤ Type w}
    {P : 𝒞Xᵒᵖ × 𝒞Y × 𝒞Iᵒᵖ ⥤ Type w} (α : LearningAlgorithm D P) : Prop where
  /-- Naturality in the target space `\cY` (`main.tex:92–96`). -/
  natural_target :
    ∀ {X : 𝒞X} {Y Y' : 𝒞Y} {I : 𝒞I} (η : Y ⟶ Y') (d : D.obj (X, Y, Opposite.op I)),
      α X Y' I (D.map (𝟙 X ×ₘ (η ×ₘ 𝟙 (Opposite.op I))) d) =
        P.map (𝟙 (Opposite.op X) ×ₘ (η ×ₘ 𝟙 (Opposite.op I))) (α X Y I d)
  /-- Dinaturality in the predictor space `\cX` (`main.tex:106–110`). -/
  dinatural_predictor :
    ∀ {X' X : 𝒞X} {Y : 𝒞Y} {I : 𝒞I} (ξ : X' ⟶ X) (d' : D.obj (X', Y, Opposite.op I)),
      P.map (ξ.op ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op I)))
        (α X Y I (D.map (ξ ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op I))) d')) = α X' Y I d'
  /-- Naturality in the index space `\cI` (`main.tex:116–120`). -/
  natural_index :
    ∀ {X : 𝒞X} {Y : 𝒞Y} {I' I : 𝒞I} (σ : I' ⟶ I) (d : D.obj (X, Y, Opposite.op I)),
      α X Y I' (D.map (𝟙 X ×ₘ (𝟙 Y ×ₘ σ.op)) d) =
        P.map (𝟙 (Opposite.op X) ×ₘ (𝟙 Y ×ₘ σ.op)) (α X Y I d)

/-- Simultaneous naturality/dinaturality law combining morphisms `ξ : X' ⟶ X`, `η : Y ⟶ Y'`,
and `σ : I' ⟶ I`. -/
theorem IsInvariantAlgorithm.comm_diagram {D : 𝒞X × 𝒞Y × 𝒞Iᵒᵖ ⥤ Type w}
    {P : 𝒞Xᵒᵖ × 𝒞Y × 𝒞Iᵒᵖ ⥤ Type w} {α : LearningAlgorithm D P}
    (hα : IsInvariantAlgorithm α) {X' X : 𝒞X} {Y Y' : 𝒞Y} {I' I : 𝒞I}
    (ξ : X' ⟶ X) (η : Y ⟶ Y') (σ : I' ⟶ I)
    (d' : D.obj (X', Y, Opposite.op I)) :
    P.map (ξ.op ×ₘ (𝟙 Y' ×ₘ 𝟙 (Opposite.op I')))
      (α X Y' I' (D.map (ξ ×ₘ (η ×ₘ σ.op)) d')) =
      P.map (𝟙 (Opposite.op X') ×ₘ (η ×ₘ σ.op)) (α X' Y I d') := by
  have hfac : ξ ×ₘ (η ×ₘ σ.op) =
      (ξ ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op I))) ≫
        (𝟙 X ×ₘ (η ×ₘ 𝟙 (Opposite.op I))) ≫
        (𝟙 X ×ₘ (𝟙 Y' ×ₘ σ.op)) := by
    ext
    · simp
    · simp
    · simp
  have hfacP : (𝟙 (Opposite.op X') ×ₘ (η ×ₘ σ.op)) =
      (𝟙 (Opposite.op X') ×ₘ (η ×ₘ 𝟙 (Opposite.op I))) ≫
        (𝟙 (Opposite.op X') ×ₘ (𝟙 Y' ×ₘ σ.op)) := by
    ext
    · simp
    · simp
    · simp
  have hcomm1 : (𝟙 (Opposite.op X) ×ₘ (η ×ₘ 𝟙 (Opposite.op I))) ≫
      (ξ.op ×ₘ (𝟙 Y' ×ₘ 𝟙 (Opposite.op I))) =
      (ξ.op ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op I))) ≫
        (𝟙 (Opposite.op X') ×ₘ (η ×ₘ 𝟙 (Opposite.op I))) := by
    ext
    · simp
    · simp
    · simp
  have hcomm2 : (𝟙 (Opposite.op X) ×ₘ (𝟙 Y' ×ₘ σ.op)) ≫
      (ξ.op ×ₘ (𝟙 Y' ×ₘ 𝟙 (Opposite.op I'))) =
      (ξ.op ×ₘ (𝟙 Y' ×ₘ 𝟙 (Opposite.op I))) ≫
        (𝟙 (Opposite.op X') ×ₘ (𝟙 Y' ×ₘ σ.op)) := by
    ext
    · simp
    · simp
    · simp
  have hd : D.map (ξ ×ₘ (η ×ₘ σ.op)) d' =
      D.map (𝟙 X ×ₘ (𝟙 Y' ×ₘ σ.op))
        (D.map (𝟙 X ×ₘ (η ×ₘ 𝟙 (Opposite.op I)))
          (D.map (ξ ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op I))) d')) := by
    rw [hfac, Functor.map_comp, Functor.map_comp, types_comp_apply, types_comp_apply]
  rw [hd, hα.natural_index σ]
  have step2 : P.map (ξ.op ×ₘ (𝟙 Y' ×ₘ 𝟙 (Opposite.op I')))
      (P.map (𝟙 (Opposite.op X) ×ₘ (𝟙 Y' ×ₘ σ.op))
        (α X Y' I (D.map (𝟙 X ×ₘ (η ×ₘ 𝟙 (Opposite.op I)))
          (D.map (ξ ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op I))) d')))) =
      P.map (𝟙 (Opposite.op X') ×ₘ (𝟙 Y' ×ₘ σ.op))
        (P.map (ξ.op ×ₘ (𝟙 Y' ×ₘ 𝟙 (Opposite.op I)))
          (α X Y' I (D.map (𝟙 X ×ₘ (η ×ₘ 𝟙 (Opposite.op I)))
            (D.map (ξ ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op I))) d')))) := by
    have hmap := P.map_comp (𝟙 (Opposite.op X) ×ₘ (𝟙 Y' ×ₘ σ.op))
      (ξ.op ×ₘ (𝟙 Y' ×ₘ 𝟙 (Opposite.op I')))
    have hmap' := P.map_comp (ξ.op ×ₘ (𝟙 Y' ×ₘ 𝟙 (Opposite.op I)))
      (𝟙 (Opposite.op X') ×ₘ (𝟙 Y' ×ₘ σ.op))
    have hc := types_congr_hom (hmap.symm.trans (congrArg P.map hcomm2 |>.trans hmap'))
      (α X Y' I (D.map (𝟙 X ×ₘ (η ×ₘ 𝟙 (Opposite.op I)))
        (D.map (ξ ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op I))) d')))
    simpa only [types_comp_apply] using hc
  rw [step2, hα.natural_target η]
  have step3 : P.map (ξ.op ×ₘ (𝟙 Y' ×ₘ 𝟙 (Opposite.op I)))
      (P.map (𝟙 (Opposite.op X) ×ₘ (η ×ₘ 𝟙 (Opposite.op I)))
        (α X Y I (D.map (ξ ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op I))) d'))) =
      P.map (𝟙 (Opposite.op X') ×ₘ (η ×ₘ 𝟙 (Opposite.op I)))
        (P.map (ξ.op ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op I)))
          (α X Y I (D.map (ξ ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op I))) d'))) := by
    have hmap := P.map_comp (𝟙 (Opposite.op X) ×ₘ (η ×ₘ 𝟙 (Opposite.op I)))
      (ξ.op ×ₘ (𝟙 Y' ×ₘ 𝟙 (Opposite.op I)))
    have hmap' := P.map_comp (ξ.op ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op I)))
      (𝟙 (Opposite.op X') ×ₘ (η ×ₘ 𝟙 (Opposite.op I)))
    have hc := types_congr_hom (hmap.symm.trans (congrArg P.map hcomm1 |>.trans hmap'))
      (α X Y I (D.map (ξ ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op I))) d'))
    simpa only [types_comp_apply] using hc
  rw [step3, hα.dinatural_predictor ξ d', hfacP, Functor.map_comp, types_comp_apply]

/-- An invariant linear-output learning algorithm induces an invariant set-output learning
algorithm via coercion of linear maps to functions (`main.tex:81`). -/
theorem IsInvariantAlgorithm.toOutputFun
    {F_X : 𝒞X ⥤ FinVecCat.{w}} {F_Y : 𝒞Y ⥤ FinVecCat.{w}}
    {D : 𝒞X × 𝒞Y × 𝒞Iᵒᵖ ⥤ Type w}
    {α : LearningAlgorithm D (outputLinFunctor F_X F_Y 𝒞I)}
    (hα : IsInvariantAlgorithm α) :
    IsInvariantAlgorithm (D := D)
      (P := outputFunFunctor
        (F_X ⋙ CategoryTheory.forget (FGModuleCat.{w} ℝ))
        (F_Y ⋙ CategoryTheory.forget (FGModuleCat.{w} ℝ)) 𝒞I)
      (fun X Y I d x ↦ (show F_X.obj X →ₗ[ℝ] F_Y.obj Y from α X Y I d) x) where
  natural_target {X Y Y' I} η d := by
    have h0 :
        (show F_X.obj X →ₗ[ℝ] F_Y.obj Y' from
          α X Y' I (D.map (𝟙 X ×ₘ (η ×ₘ 𝟙 (Opposite.op I))) d)) =
        (F_Y.map η).hom.hom ∘ₗ
          (show F_X.obj X →ₗ[ℝ] F_Y.obj Y from α X Y I d) ∘ₗ
          (F_X.map (𝟙 X)).hom.hom :=
      hα.natural_target η d
    change (fun x : F_X.obj X ↦ _) =
      fun x : F_X.obj X ↦ (F_Y.map η).hom.hom
        ((show F_X.obj X →ₗ[ℝ] F_Y.obj Y from α X Y I d) ((F_X.map (𝟙 X)).hom.hom x))
    funext x
    exact LinearMap.congr_fun h0 x
  dinatural_predictor {X' X Y I} ξ d' := by
    have h0 :
        (F_Y.map (𝟙 Y)).hom.hom ∘ₗ
          (show F_X.obj X →ₗ[ℝ] F_Y.obj Y from
            α X Y I (D.map (ξ ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op I))) d')) ∘ₗ
          (F_X.map ξ).hom.hom =
        (show F_X.obj X' →ₗ[ℝ] F_Y.obj Y from α X' Y I d') :=
      hα.dinatural_predictor ξ d'
    change (fun x' : F_X.obj X' ↦ (F_Y.map (𝟙 Y)).hom.hom
      ((show F_X.obj X →ₗ[ℝ] F_Y.obj Y from
        α X Y I (D.map (ξ ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op I))) d')) ((F_X.map ξ).hom.hom x'))) =
      fun x' : F_X.obj X' ↦ (show F_X.obj X' →ₗ[ℝ] F_Y.obj Y from α X' Y I d') x'
    funext x'
    exact LinearMap.congr_fun h0 x'
  natural_index {X Y I' I} σ d := by
    have h0 :
        (show F_X.obj X →ₗ[ℝ] F_Y.obj Y from
          α X Y I' (D.map (𝟙 X ×ₘ (𝟙 Y ×ₘ σ.op)) d)) =
        (F_Y.map (𝟙 Y)).hom.hom ∘ₗ
          (show F_X.obj X →ₗ[ℝ] F_Y.obj Y from α X Y I d) ∘ₗ
          (F_X.map (𝟙 X)).hom.hom :=
      hα.natural_index σ d
    change (fun x : F_X.obj X ↦ _) =
      fun x : F_X.obj X ↦ (F_Y.map (𝟙 Y)).hom.hom
        ((show F_X.obj X →ₗ[ℝ] F_Y.obj Y from α X Y I d) ((F_X.map (𝟙 X)).hom.hom x))
    funext x
    exact LinearMap.congr_fun h0 x

/-- Invariance condition when the index category `𝒞I` acts covariantly on `D`
(e.g. `FinEucMono` acting via adjoint coisometries). -/
structure IsInvariantAlgorithmCovariant (F_X : 𝒞X ⥤ FinVecCat.{w})
    (F_Y : 𝒞Y ⥤ FinVecCat.{w}) (D : 𝒞X × 𝒞Y × 𝒞I ⥤ Type w)
    (α : ∀ (X : 𝒞X) (Y : 𝒞Y) (I : 𝒞I),
      D.obj (X, Y, I) → (F_X.obj X →ₗ[ℝ] F_Y.obj Y)) : Prop where
  /-- Naturality in the target space `\cY`. -/
  natural_target :
    ∀ {X : 𝒞X} {Y Y' : 𝒞Y} {I : 𝒞I} (η : Y ⟶ Y') (d : D.obj (X, Y, I)),
      α X Y' I (D.map (𝟙 X ×ₘ (η ×ₘ 𝟙 I)) d) =
        (F_Y.map η).hom.hom ∘ₗ α X Y I d
  /-- Dinaturality in the predictor space `\cX`. -/
  dinatural_predictor :
    ∀ {X' X : 𝒞X} {Y : 𝒞Y} {I : 𝒞I} (ξ : X' ⟶ X) (d' : D.obj (X', Y, I)),
      α X Y I (D.map (ξ ×ₘ (𝟙 Y ×ₘ 𝟙 I)) d') ∘ₗ (F_X.map ξ).hom.hom = α X' Y I d'
  /-- Covariant invariance under index morphisms `σ : I ⟶ I'`. -/
  invariant_index :
    ∀ {X : 𝒞X} {Y : 𝒞Y} {I I' : 𝒞I} (σ : I ⟶ I') (d : D.obj (X, Y, I)),
      α X Y I' (D.map (𝟙 X ×ₘ (𝟙 Y ×ₘ σ)) d) = α X Y I d

/-- Transfer of invariance from contravariant `FinEucEpi` to covariant adjoint `FinEucMono`. -/
theorem IsInvariantAlgorithm.toCovariantFinEucMono
    {F_X : 𝒞X ⥤ FinVecCat.{w}} {F_Y : 𝒞Y ⥤ FinVecCat.{w}}
    {D : 𝒞X × 𝒞Y × (FinEucEpi.{w})ᵒᵖ ⥤ Type w}
    {α : LearningAlgorithm D (outputLinFunctor F_X F_Y FinEucEpi.{w})}
    (hα : IsInvariantAlgorithm α) :
    IsInvariantAlgorithmCovariant F_X F_Y
      (((Functor.id 𝒞X).prod ((Functor.id 𝒞Y).prod finEucMonoOpToFinEucEpi.rightOp)) ⋙ D)
      (fun X Y I d ↦ α X Y (finEucMonoOpToFinEucEpi.obj (Opposite.op I)) d) where
  natural_target {X Y Y' I} η d := by
    let J := finEucMonoOpToFinEucEpi.obj (Opposite.op I)
    have h :
        (show F_X.obj X →ₗ[ℝ] F_Y.obj Y' from
          α X Y' J (D.map (𝟙 X ×ₘ (η ×ₘ 𝟙 (Opposite.op J))) d)) =
        (F_Y.map η).hom.hom ∘ₗ
          (show F_X.obj X →ₗ[ℝ] F_Y.obj Y from α X Y J d) ∘ₗ
          (F_X.map (𝟙 X)).hom.hom :=
      hα.natural_target (X := X) (Y := Y) (Y' := Y') (I := J) η d
    rw [F_X.map_id, FGModuleCat.hom_hom_id, LinearMap.comp_id] at h
    have hmap :
        (((Functor.id 𝒞X).prod ((Functor.id 𝒞Y).prod finEucMonoOpToFinEucEpi.rightOp)) ⋙ D).map
          (𝟙 X ×ₘ (η ×ₘ 𝟙 I)) d =
        D.map (𝟙 X ×ₘ (η ×ₘ 𝟙 (Opposite.op J))) d := by
      simp [J]
    rw [hmap]
    exact h
  dinatural_predictor {X' X Y I} ξ d' := by
    let J := finEucMonoOpToFinEucEpi.obj (Opposite.op I)
    have h :
        (F_Y.map (𝟙 Y)).hom.hom ∘ₗ
          (show F_X.obj X →ₗ[ℝ] F_Y.obj Y from
            α X Y J (D.map (ξ ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op J))) d')) ∘ₗ
          (F_X.map ξ).hom.hom =
        (show F_X.obj X' →ₗ[ℝ] F_Y.obj Y from α X' Y J d') :=
      hα.dinatural_predictor (X' := X') (X := X) (Y := Y) (I := J) ξ d'
    rw [F_Y.map_id, FGModuleCat.hom_hom_id, LinearMap.id_comp] at h
    have hmap :
        (((Functor.id 𝒞X).prod ((Functor.id 𝒞Y).prod finEucMonoOpToFinEucEpi.rightOp)) ⋙ D).map
          (ξ ×ₘ (𝟙 Y ×ₘ 𝟙 I)) d' =
        D.map (ξ ×ₘ (𝟙 Y ×ₘ 𝟙 (Opposite.op J))) d' := by
      simp [J]
    rw [hmap]
    exact h
  invariant_index {X Y I I'} σ d := by
    let J := finEucMonoOpToFinEucEpi.obj (Opposite.op I)
    let J' := finEucMonoOpToFinEucEpi.obj (Opposite.op I')
    have h :
        (show F_X.obj X →ₗ[ℝ] F_Y.obj Y from
          α X Y J' (D.map (𝟙 X ×ₘ (𝟙 Y ×ₘ (finEucMonoOpToFinEucEpi.map σ.op).op)) d)) =
        (F_Y.map (𝟙 Y)).hom.hom ∘ₗ
          (show F_X.obj X →ₗ[ℝ] F_Y.obj Y from α X Y J d) ∘ₗ
          (F_X.map (𝟙 X)).hom.hom :=
      hα.natural_index (X := X) (Y := Y) (I' := J') (I := J)
        (finEucMonoOpToFinEucEpi.map σ.op) d
    rw [F_X.map_id, F_Y.map_id, FGModuleCat.hom_hom_id, FGModuleCat.hom_hom_id,
      LinearMap.id_comp, LinearMap.comp_id] at h
    exact h

end Invariance

end Papers.arxiv_1905_02072
