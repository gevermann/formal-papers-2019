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

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Topology.Category.CompHaus.Basic
public import Papers.arxiv_1903_08837.Defs
import all Papers.arxiv_1903_08837.Defs

/-!
# Open Predicate Liftings, Geometric Models, and Examples

Formalizes the set-level coalgebraic modal examples of Section 2.2–2.3 and the theory and
examples of open predicate liftings, geometric `T`-models, modal/behavioural equivalence, and the
Vietoris functor on compact Hausdorff spaces from Section 3.1–3.2 of `arXiv:1903.08837v7`.

## Main definitions

* `instCategoryKripkeFrame`, `kripkeFrameEquivPowerCoalg`, `kripkeHomEquivPowerCoalgHom`,
  `kripkeEquivPowerCoalgCat`: categorical isomorphism between Kripke frames with bounded
  morphisms and `powerFunctor`-coalgebras.
* `MonNeighFrame`, `MonNeighHom`, `instCategoryMonNeighFrame`, `monNeighFrameEquivSetDCoalg`,
  `monNeighHomEquivSetDCoalgHom`, `monNeighEquivSetDCoalgCat`: categorical isomorphism between
  monotone neighbourhood frames with bounded morphisms and `setDFunctor`-coalgebras.
* `kripkeLiftings`, `monSetLiftings`: Kripke and monotone neighbourhood set predicate liftings.
* `opensEquivContinuousSierpinski`, `openPredLiftingEquivSierpinskiOpens`,
  `openPredLiftingEquivSierpinskiContinuous`: Sierpinski classifications of `n`-ary open
  predicate liftings via open subsets of `T (Sierpinski ^ n)` and continuous maps
  `T (Sierpinski ^ n) → Sierpinski`.
* `trivialTopFunctor`, `trivialTopLifting`, `trivialTopSig`: the trivial two-point indiscrete
  functor and its unary open predicate lifting.
* `vietorisCompHaus`, `compactsEquivCloseds`, `vietorisBoxLifting`, `vietorisDiamondLifting`,
  `vietorisSig`: the Vietoris endofunctor on `CompHaus` via `TopologicalSpace.Compacts` and its
  geometric modal signature `(□, ◇)`.

## Main results

* `SetML.eval_kripke_box`, `SetML.eval_kripke_diamond`, `kripkeBoxLifting_isMonotone`,
  `kripkeDiamondLifting_isMonotone`, `monSetBoxLifting_isMonotone`,
  `monSetDiamondLifting_isMonotone`, `SetML.eval_monSet_box`, `SetML.eval_monSet_diamond`,
  `SetML.eval_monNeigh_box`, `SetML.eval_monNeigh_diamond`: monotonicity and modal semantics
  for Kripke and monotone neighbourhood set liftings.
* `OpenPredLifting.isMonotoneIn_of_isScottContIn`, `OpenPredLifting.isMonotone_of_isScottCont`,
  `GeometricModalSig.isMonotone_of_isScottCont`: Scott-continuity implies monotonicity.
* `continuous_char_sierpinski_iff`, `charOpen_openPredLiftingEquivSierpinskiContinuous_symm_app`,
  `charOpen_app_eq_openPredLiftingEquivSierpinskiContinuous`: characteristic-map correspondence
  into `Sierpinski`.
* `GeometricModel.Hom.eval_comap`, `GeometricModel.Hom.models_iff`, `BehavEquiv.modalEquiv`:
  morphisms of geometric `T`-models preserve truth and behavioural equivalence implies modal
  equivalence.
* `trivialTopSig_isScottCont`, `trivialTopSig_isCharacteristic`, `GML.eval_trivial_mod_eq_top`,
  `GML.models_trivial_mod_iff`: properties and trivial modal collapse of `trivialTopSig`.
* `vietorisBoxLifting_isScottCont`, `vietorisDiamondLifting_isScottCont`,
  `vietorisSig_isScottCont`, `vietorisSig_isMonotone`, `vietorisSig_isCharacteristic`,
  `GML.models_vietorisBox_iff`, `GML.models_vietorisDiamond_iff`,
  `GML.models_vietorisBox_iff_forall`, `GML.models_vietorisDiamond_iff_exists`:
  Scott-continuity, characteristicness, and box/diamond semantics for `vietorisSig`.
* `kripke_and_monNeigh_nonvac`, `openPredLiftingEquivSierpinskiContinuous_nonvac`,
  `trivialTopSig_nonvac`, `vietoris_model_and_hom_nonvac`: non-vacuity witnesses across all
  sections.

## Source correspondence

`cgl-lmcs-revision1.tex` (`arXiv:1903.08837v7`, LMCS 18(4:10),
2022):
* §2.2 (`subsec:coalg`, L316–363): Kripke frames example (L332–346), `exm-mon-set` (L348–362).
* §2.3 (L366–430): `exm-krip-pred` (L406–416), `exm-mon-set-pred` (L418–427).
* §3.1 (L709–795): `def:open-pred-lift` (L710–743), Scott-continuity-implies-monotonicity
  remark (L745–752), Sierpinski characteristic map paragraph (L754–762), `prop-pred-lift-sier`
  (L763–774), continuous Sierpinski map correspondence paragraph (L776–780).
* §3.2 (L800–929): `def-gml-sem` (L815–836), `prop-mor-pres-truth` (L841–850), `def-beh-eq`
  (L854–866) and consequence (L868–871), `exm-functor-F` (L875–890), `exm-viet` (L898–929).

## Formalization notes

None.

## References

* N. Bezhanishvili, J. de Groot, and Y. Venema, *Coalgebraic Geometric Logic: Basic Theory*,
  Logical Methods in Computer Science 18(4:10), 2022.
* A. Balan, A. Kurz, and J. Velebil, *Positive fragments of coalgebraic logics*, Logical
  Methods in Computer Science 11(3:18), 2015.
* H. H. Hansen and C. Kupke, *A coalgebraic perspective on monotone modal logic*, Electron.
  Notes Theor. Comput. Sci. 106 (2004), 121–143.
* L. Schröder, *Expressivity of coalgebraic modal logic: The limits and beyond*, Proc. FoSSaCS
  2005, pp. 440–454.
* E. Michael, *Topologies on spaces of subsets*, Trans. Amer. Math. Soc. 71 (1951), 152–182.
* C. Kupke, A. Kurz, and Y. Venema, *Stone coalgebras*, Theor. Comput. Sci. 327(1) (2004),
  109–134.
-/

public section

namespace Papers.arxiv_1903_08837

open CategoryTheory TopologicalSpace

universe u u' v' u_Φ w v

/-! ### Kripke frames, monotone neighbourhood frames, and set predicate liftings (§2.2–§2.3) -/

section SetExamples

/-- Identity bounded morphism on a Kripke frame. -/
@[expose] def KripkeHom.id (F : KripkeFrame.{u}) : KripkeHom F F where
  toFun x := x
  forth _ _ h := h
  back _ y' h := ⟨y', h, rfl⟩

/-- Composition of bounded morphisms between Kripke frames. -/
@[expose] def KripkeHom.comp {F₁ F₂ F₃ : KripkeFrame.{u}}
    (f : KripkeHom F₁ F₂) (g : KripkeHom F₂ F₃) : KripkeHom F₁ F₃ where
  toFun := g.toFun ∘ f.toFun
  forth _ _ h := g.forth _ _ (f.forth _ _ h)
  back x z h := by
    obtain ⟨y, hyz, hy⟩ := g.back (f.toFun x) z h
    obtain ⟨w, hwx, hw⟩ := f.back x y hyz
    exact ⟨w, hwx, by simp [hw, hy]⟩

@[simp] theorem KripkeHom.id_toFun (F : KripkeFrame.{u}) (x : F.X) :
    (KripkeHom.id F).toFun x = x := rfl

@[simp] theorem KripkeHom.comp_toFun {F₁ F₂ F₃ : KripkeFrame.{u}}
    (f : KripkeHom F₁ F₂) (g : KripkeHom F₂ F₃) (x : F₁.X) :
    (f.comp g).toFun x = g.toFun (f.toFun x) := rfl

instance instCategoryKripkeFrame : Category.{u} KripkeFrame.{u} where
  Hom := KripkeHom
  id := KripkeHom.id
  comp := KripkeHom.comp
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

@[simp] theorem KripkeHom.cat_id_toFun (F : KripkeFrame.{u}) (x : F.X) :
    (𝟙 F : F ⟶ F).toFun x = x := rfl

@[simp] theorem KripkeHom.cat_comp_toFun {F₁ F₂ F₃ : KripkeFrame.{u}}
    (f : F₁ ⟶ F₂) (g : F₂ ⟶ F₃) (x : F₁.X) :
    (f ≫ g).toFun x = g.toFun (f.toFun x) := rfl

/-- Bijection between Kripke frames and `powerFunctor`-coalgebras. -/
@[expose] def kripkeFrameEquivPowerCoalg :
    KripkeFrame.{u} ≃ Endofunctor.Coalgebra powerFunctor.{u} where
  toFun F := { V := F.X, str := TypeCat.ofHom fun x ↦ {y | F.rel x y} }
  invFun C := { X := C.V, relSet := {p | p.2 ∈ (show Set C.V from C.str p.1)} }
  left_inv F := by cases F; rfl
  right_inv C := by cases C; rfl

@[simp] theorem kripkeFrameEquivPowerCoalg_V (F : KripkeFrame.{u}) :
    (kripkeFrameEquivPowerCoalg F).V = F.X := rfl

theorem mem_kripkeFrameEquivPowerCoalg_str (F : KripkeFrame.{u}) (x y : F.X) :
    y ∈ (show Set F.X from (kripkeFrameEquivPowerCoalg F).str x) ↔ F.rel x y := Iff.rfl

@[simp] theorem kripkeFrameEquivPowerCoalg_symm_X (C : Endofunctor.Coalgebra powerFunctor.{u}) :
    (kripkeFrameEquivPowerCoalg.symm C).X = C.V := rfl

@[simp] theorem kripkeFrameEquivPowerCoalg_symm_rel (C : Endofunctor.Coalgebra powerFunctor.{u})
    (x y : C.V) :
    (kripkeFrameEquivPowerCoalg.symm C).rel x y ↔ y ∈ (show Set C.V from C.str x) := Iff.rfl

/-- Bijection between bounded morphisms of Kripke frames and `powerFunctor`-coalgebra
morphisms. -/
@[expose] def kripkeHomEquivPowerCoalgHom {F₁ F₂ : KripkeFrame.{u}} :
    KripkeHom F₁ F₂ ≃ (kripkeFrameEquivPowerCoalg F₁ ⟶ kripkeFrameEquivPowerCoalg F₂) where
  toFun f :=
    { f := TypeCat.ofHom f.toFun
      h := by
        ext x
        change f.toFun '' {y | F₁.rel x y} = {y' | F₂.rel (f.toFun x) y'}
        ext y'
        exact ⟨fun ⟨y, hy, hy'⟩ ↦ hy' ▸ f.forth x y hy, fun hy' ↦ f.back x y' hy'⟩ }
  invFun g :=
    { toFun := g.f
      forth := fun x y hxy ↦ by
        have hg := congrArg (fun k : F₁.X ⟶ powerFunctor.obj F₂.X ↦ k x) g.h
        change g.f '' {z | F₁.rel x z} = {y' | F₂.rel (g.f x) y'} at hg
        exact (Set.ext_iff.mp hg (g.f y)).mp ⟨y, hxy, rfl⟩
      back := fun x y' hy' ↦ by
        have hg := congrArg (fun k : F₁.X ⟶ powerFunctor.obj F₂.X ↦ k x) g.h
        change g.f '' {z | F₁.rel x z} = {y' | F₂.rel (g.f x) y'} at hg
        exact (Set.ext_iff.mp hg y').mpr hy' }
  left_inv f := by cases f; rfl
  right_inv g := by cases g; rfl

@[simp] theorem kripkeHomEquivPowerCoalgHom_f {F₁ F₂ : KripkeFrame.{u}} (f : KripkeHom F₁ F₂) :
    (kripkeHomEquivPowerCoalgHom f).f = TypeCat.ofHom f.toFun := rfl

@[simp] theorem kripkeHomEquivPowerCoalgHom_symm_toFun {F₁ F₂ : KripkeFrame.{u}}
    (g : kripkeFrameEquivPowerCoalg F₁ ⟶ kripkeFrameEquivPowerCoalg F₂) :
    (kripkeHomEquivPowerCoalgHom.symm g).toFun = g.f := rfl

theorem kripkeHomEquivPowerCoalgHom_id (F : KripkeFrame.{u}) :
    kripkeHomEquivPowerCoalgHom (𝟙 F) = 𝟙 (kripkeFrameEquivPowerCoalg F) := by
  apply Endofunctor.Coalgebra.ext; ext x; rfl

theorem kripkeHomEquivPowerCoalgHom_comp {F₁ F₂ F₃ : KripkeFrame.{u}}
    (f : F₁ ⟶ F₂) (g : F₂ ⟶ F₃) :
    kripkeHomEquivPowerCoalgHom (f ≫ g) =
      kripkeHomEquivPowerCoalgHom f ≫ kripkeHomEquivPowerCoalgHom g := by
  apply Endofunctor.Coalgebra.ext; ext x; rfl

private def powerCoalgHomToKripke {C₁ C₂ : Endofunctor.Coalgebra powerFunctor.{u}}
    (g : C₁ ⟶ C₂) :
    KripkeHom (kripkeFrameEquivPowerCoalg.symm C₁) (kripkeFrameEquivPowerCoalg.symm C₂) where
  toFun := g.f
  forth x y hxy := by
    have hg := congrArg (fun k : C₁.V ⟶ powerFunctor.obj C₂.V ↦ k x) g.h
    change g.f '' (show Set C₁.V from C₁.str x) = (show Set C₂.V from C₂.str (g.f x)) at hg
    exact (Set.ext_iff.mp hg (g.f y)).mp ⟨y, hxy, rfl⟩
  back x y' hy' := by
    have hg := congrArg (fun k : C₁.V ⟶ powerFunctor.obj C₂.V ↦ k x) g.h
    change g.f '' (show Set C₁.V from C₁.str x) = (show Set C₂.V from C₂.str (g.f x)) at hg
    exact (Set.ext_iff.mp hg y').mpr hy'

/-- Categorical equivalence between Kripke frames and `powerFunctor`-coalgebras. -/
def kripkeEquivPowerCoalgCat : KripkeFrame.{u} ≌ Endofunctor.Coalgebra powerFunctor.{u} where
  functor :=
    { obj := kripkeFrameEquivPowerCoalg
      map := fun f ↦ kripkeHomEquivPowerCoalgHom f
      map_id := kripkeHomEquivPowerCoalgHom_id
      map_comp := fun f g ↦ kripkeHomEquivPowerCoalgHom_comp f g }
  inverse :=
    { obj := kripkeFrameEquivPowerCoalg.symm
      map := fun g ↦ powerCoalgHomToKripke g
      map_id := fun _ ↦ KripkeHom.ext rfl
      map_comp := fun _ _ ↦ KripkeHom.ext rfl }
  unitIso := NatIso.ofComponents (fun F ↦ Iso.refl F) (fun _ ↦ KripkeHom.ext rfl)
  counitIso := NatIso.ofComponents
    (fun C ↦ Endofunctor.Coalgebra.isoMk (Iso.refl C.V) (by
      ext x; change (C.str ≫ powerFunctor.map (𝟙 C.V)) x = (𝟙 C.V ≫ C.str) x; simp))
    (fun _ ↦ by apply Endofunctor.Coalgebra.ext; ext x; rfl)

/-- Monotone neighbourhood frame `(X, N)` where each state assigns an upward-closed family
of subsets of `X` (`exm-mon-set`). -/
@[ext]
structure MonNeighFrame : Type (u + 1) where
  /-- State space. -/
  X : Type u
  /-- Monotone neighbourhood assignment `x ↦ N(x) ∈ SetD X`. -/
  nbhd : X → SetD X

/-- Bounded morphism between monotone neighbourhood frames: `a' ∈ N₂ (f x) ↔ f⁻¹' a' ∈ N₁ x`. -/
@[ext]
structure MonNeighHom (M₁ M₂ : MonNeighFrame.{u}) : Type u where
  /-- Underlying map on states. -/
  toFun : M₁.X → M₂.X
  /-- Preservation and reflection of neighbourhoods under preimages. -/
  map_mem_iff : ∀ (x : M₁.X) (a' : Set M₂.X),
    a' ∈ M₂.nbhd (toFun x) ↔ toFun ⁻¹' a' ∈ M₁.nbhd x

/-- Image characterization of bounded morphisms between monotone neighbourhood frames. -/
theorem MonNeighHom.map_mem_iff_exists_image {M₁ M₂ : MonNeighFrame.{u}}
    (f : MonNeighHom M₁ M₂) (x : M₁.X) (a' : Set M₂.X) :
    a' ∈ M₂.nbhd (f.toFun x) ↔ ∃ a ∈ M₁.nbhd x, f.toFun '' a ⊆ a' := by
  rw [f.map_mem_iff]
  exact ⟨fun h ↦ ⟨f.toFun ⁻¹' a', h, Set.image_preimage_subset _ _⟩,
    fun ⟨a, ha, hasub⟩ ↦ (M₁.nbhd x).mem_of_subset ha (Set.image_subset_iff.mp hasub)⟩

/-- Identity bounded morphism on a monotone neighbourhood frame. -/
@[expose] def MonNeighHom.id (M : MonNeighFrame.{u}) : MonNeighHom M M where
  toFun x := x
  map_mem_iff _ _ := Iff.rfl

/-- Composition of bounded morphisms between monotone neighbourhood frames. -/
@[expose] def MonNeighHom.comp {M₁ M₂ M₃ : MonNeighFrame.{u}}
    (f : MonNeighHom M₁ M₂) (g : MonNeighHom M₂ M₃) : MonNeighHom M₁ M₃ where
  toFun := g.toFun ∘ f.toFun
  map_mem_iff x a' := (g.map_mem_iff (f.toFun x) a').trans (f.map_mem_iff x (g.toFun ⁻¹' a'))

@[simp] theorem MonNeighHom.id_toFun (M : MonNeighFrame.{u}) (x : M.X) :
    (MonNeighHom.id M).toFun x = x := rfl

@[simp] theorem MonNeighHom.comp_toFun {M₁ M₂ M₃ : MonNeighFrame.{u}}
    (f : MonNeighHom M₁ M₂) (g : MonNeighHom M₂ M₃) (x : M₁.X) :
    (f.comp g).toFun x = g.toFun (f.toFun x) := rfl

instance instCategoryMonNeighFrame : Category.{u} MonNeighFrame.{u} where
  Hom := MonNeighHom
  id := MonNeighHom.id
  comp := MonNeighHom.comp
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

@[simp] theorem MonNeighHom.cat_id_toFun (M : MonNeighFrame.{u}) (x : M.X) :
    (𝟙 M : M ⟶ M).toFun x = x := rfl

@[simp] theorem MonNeighHom.cat_comp_toFun {M₁ M₂ M₃ : MonNeighFrame.{u}}
    (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) (x : M₁.X) :
    (f ≫ g).toFun x = g.toFun (f.toFun x) := rfl

/-- Bijection between monotone neighbourhood frames and `setDFunctor`-coalgebras. -/
@[expose] def monNeighFrameEquivSetDCoalg :
    MonNeighFrame.{u} ≃ Endofunctor.Coalgebra setDFunctor.{u} where
  toFun M := { V := M.X, str := TypeCat.ofHom M.nbhd }
  invFun C := { X := C.V, nbhd := C.str }
  left_inv M := by cases M; rfl
  right_inv C := by cases C; rfl

@[simp] theorem monNeighFrameEquivSetDCoalg_V (M : MonNeighFrame.{u}) :
    (monNeighFrameEquivSetDCoalg M).V = M.X := rfl

theorem mem_monNeighFrameEquivSetDCoalg_str (M : MonNeighFrame.{u}) (x : M.X) (a : Set M.X) :
    a ∈ (show SetD M.X from (monNeighFrameEquivSetDCoalg M).str x) ↔ a ∈ M.nbhd x :=
  Iff.rfl

@[simp] theorem monNeighFrameEquivSetDCoalg_symm_X
    (C : Endofunctor.Coalgebra setDFunctor.{u}) :
    (monNeighFrameEquivSetDCoalg.symm C).X = C.V := rfl

@[simp] theorem mem_monNeighFrameEquivSetDCoalg_symm_nbhd
    (C : Endofunctor.Coalgebra setDFunctor.{u}) (x : C.V) (a : Set C.V) :
    a ∈ (monNeighFrameEquivSetDCoalg.symm C).nbhd x ↔
      a ∈ (show SetD C.V from C.str x) :=
  Iff.rfl

/-- Bijection between bounded morphisms of monotone neighbourhood frames and
`setDFunctor`-coalgebra morphisms. -/
@[expose] def monNeighHomEquivSetDCoalgHom {M₁ M₂ : MonNeighFrame.{u}} :
    MonNeighHom M₁ M₂ ≃ (monNeighFrameEquivSetDCoalg M₁ ⟶ monNeighFrameEquivSetDCoalg M₂) where
  toFun f :=
    { f := TypeCat.ofHom f.toFun
      h := by
        ext x
        apply SetD.ext
        ext a'
        exact (f.map_mem_iff x a').symm }
  invFun g :=
    { toFun := g.f
      map_mem_iff := fun x a' ↦ by
        have hg := congrArg (fun k : M₁.X ⟶ setDFunctor.obj M₂.X ↦ k x) g.h
        have ha' := Set.ext_iff.mp (congrArg SetD.carrier hg) a'
        exact ha'.symm }
  left_inv f := by cases f; rfl
  right_inv g := by cases g; rfl

@[simp] theorem monNeighHomEquivSetDCoalgHom_f {M₁ M₂ : MonNeighFrame.{u}}
    (f : MonNeighHom M₁ M₂) :
    (monNeighHomEquivSetDCoalgHom f).f = TypeCat.ofHom f.toFun := rfl

@[simp] theorem monNeighHomEquivSetDCoalgHom_symm_toFun {M₁ M₂ : MonNeighFrame.{u}}
    (g : monNeighFrameEquivSetDCoalg M₁ ⟶ monNeighFrameEquivSetDCoalg M₂) :
    (monNeighHomEquivSetDCoalgHom.symm g).toFun = g.f := rfl

private def setDCoalgHomToMonNeigh {C₁ C₂ : Endofunctor.Coalgebra setDFunctor.{u}}
    (g : C₁ ⟶ C₂) :
    MonNeighHom (monNeighFrameEquivSetDCoalg.symm C₁)
      (monNeighFrameEquivSetDCoalg.symm C₂) where
  toFun := g.f
  map_mem_iff x a' := by
    have hg := congrArg (fun k : C₁.V ⟶ setDFunctor.obj C₂.V ↦ k x) g.h
    have ha' := Set.ext_iff.mp (congrArg SetD.carrier hg) a'
    exact ha'.symm

/-- Categorical equivalence between monotone neighbourhood frames and
`setDFunctor`-coalgebras. -/
def monNeighEquivSetDCoalgCat :
    MonNeighFrame.{u} ≌ Endofunctor.Coalgebra setDFunctor.{u} where
  functor :=
    { obj := monNeighFrameEquivSetDCoalg
      map := fun f ↦ monNeighHomEquivSetDCoalgHom f
      map_id := fun _ ↦ by apply Endofunctor.Coalgebra.ext; ext x; rfl
      map_comp := fun _ _ ↦ by apply Endofunctor.Coalgebra.ext; ext x; rfl }
  inverse :=
    { obj := monNeighFrameEquivSetDCoalg.symm
      map := fun g ↦ setDCoalgHomToMonNeigh g
      map_id := fun _ ↦ MonNeighHom.ext rfl
      map_comp := fun _ _ ↦ MonNeighHom.ext rfl }
  unitIso := NatIso.ofComponents (fun M ↦ Iso.refl M) (fun _ ↦ MonNeighHom.ext rfl)
  counitIso := NatIso.ofComponents
    (fun C ↦ Endofunctor.Coalgebra.isoMk (Iso.refl C.V) (by
      ext x; change (C.str ≫ setDFunctor.map (𝟙 C.V)) x = (𝟙 C.V ≫ C.str) x; simp))
    (fun _ ↦ by apply Endofunctor.Coalgebra.ext; ext x; rfl)

/-- Modal operator indices for standard Kripke box and diamond modalities. -/
inductive KripkeOp : Type
  | box
  | diamond
  deriving DecidableEq

/-- Predicate liftings `kripkeBoxLifting` and `kripkeDiamondLifting` indexed by `KripkeOp`. -/
@[expose] def kripkeLiftings : KripkeOp → SetPredLifting powerFunctor.{u} 1
  | .box => kripkeBoxLifting
  | .diamond => kripkeDiamondLifting

/-- View a Kripke frame with a propositional valuation as a `SetModel` for `powerFunctor`. -/
@[expose] def kripkeToSetModel {Φ : Type u_Φ} (F : KripkeFrame.{u})
    (val : Φ → Set F.X) : SetModel powerFunctor.{u} Φ where
  coalg := kripkeFrameEquivPowerCoalg F
  val := val

@[simp]
theorem SetML.eval_kripke_box {Φ : Type u_Φ} (F : KripkeFrame.{u}) (val : Φ → Set F.X)
    (φ : SetML Φ KripkeOp (fun _ ↦ 1)) (x : F.X) :
    x ∈ (SetML.mod .box (fun _ ↦ φ)).eval kripkeLiftings.{u} (kripkeToSetModel F val) ↔
      ∀ y, F.rel x y → y ∈ φ.eval kripkeLiftings.{u} (kripkeToSetModel F val) :=
  Iff.rfl

@[simp]
theorem SetML.eval_kripke_diamond {Φ : Type u_Φ} (F : KripkeFrame.{u}) (val : Φ → Set F.X)
    (φ : SetML Φ KripkeOp (fun _ ↦ 1)) (x : F.X) :
    x ∈ (SetML.mod .diamond (fun _ ↦ φ)).eval kripkeLiftings.{u} (kripkeToSetModel F val) ↔
      ∃ y, F.rel x y ∧ y ∈ φ.eval kripkeLiftings.{u} (kripkeToSetModel F val) :=
  Iff.rfl

/-- `kripkeBoxLifting` is monotone. -/
theorem kripkeBoxLifting_isMonotone : kripkeBoxLifting.{u}.IsMonotone :=
  fun _ _ _ hab _ hx ↦ Set.Subset.trans hx (hab 0)

/-- `kripkeDiamondLifting` is monotone. -/
theorem kripkeDiamondLifting_isMonotone : kripkeDiamondLifting.{u}.IsMonotone :=
  fun _ _ _ hab _ ⟨y, hyb, hya⟩ ↦ ⟨y, hyb, hab 0 hya⟩

/-- `monSetBoxLifting` is monotone. -/
theorem monSetBoxLifting_isMonotone : monSetBoxLifting.{u}.IsMonotone :=
  fun _ _ _ hab W hW ↦ W.mem_of_subset hW (hab 0)

/-- `monSetDiamondLifting` is monotone. -/
theorem monSetDiamondLifting_isMonotone : monSetDiamondLifting.{u}.IsMonotone :=
  fun _ _ _ hab W hW hb ↦ hW (W.mem_of_subset hb (Set.compl_subset_compl.mpr (hab 0)))

/-- Modal operator indices for monotone neighbourhood box and diamond modalities. -/
inductive MonSetOp : Type
  | box
  | diamond
  deriving DecidableEq

/-- Predicate liftings `monSetBoxLifting` and `monSetDiamondLifting` indexed by `MonSetOp`. -/
@[expose] def monSetLiftings : MonSetOp → SetPredLifting setDFunctor.{u} 1
  | .box => monSetBoxLifting
  | .diamond => monSetDiamondLifting

/-- View a monotone neighbourhood frame with a valuation as a `SetModel` for `setDFunctor`. -/
@[expose] def monNeighToSetModel {Φ : Type u_Φ} (M : MonNeighFrame.{u})
    (val : Φ → Set M.X) : SetModel setDFunctor.{u} Φ where
  coalg := monNeighFrameEquivSetDCoalg M
  val := val

@[simp] theorem monNeighToSetModel_coalg {Φ : Type u_Φ} (M : MonNeighFrame.{u})
    (val : Φ → Set M.X) :
    (monNeighToSetModel M val).coalg = monNeighFrameEquivSetDCoalg M := rfl

@[simp] theorem monNeighToSetModel_val {Φ : Type u_Φ} (M : MonNeighFrame.{u})
    (val : Φ → Set M.X) :
    (monNeighToSetModel M val).val = val := rfl

@[simp]
theorem SetML.eval_monSet_box {Φ : Type u_Φ} (X : SetModel setDFunctor.{u} Φ)
    (φ : SetML Φ MonSetOp (fun _ ↦ 1)) (x : X.coalg.V) :
    x ∈ (SetML.mod .box (fun _ ↦ φ)).eval monSetLiftings.{u} X ↔
      φ.eval monSetLiftings.{u} X ∈ (show SetD X.coalg.V from X.coalg.str x) :=
  Iff.rfl

@[simp]
theorem SetML.eval_monSet_diamond {Φ : Type u_Φ} (X : SetModel setDFunctor.{u} Φ)
    (φ : SetML Φ MonSetOp (fun _ ↦ 1)) (x : X.coalg.V) :
    x ∈ (SetML.mod .diamond (fun _ ↦ φ)).eval monSetLiftings.{u} X ↔
      (φ.eval monSetLiftings.{u} X)ᶜ ∉ (show SetD X.coalg.V from X.coalg.str x) :=
  Iff.rfl

theorem SetML.eval_monNeigh_box {Φ : Type u_Φ} (M : MonNeighFrame.{u}) (val : Φ → Set M.X)
    (φ : SetML Φ MonSetOp (fun _ ↦ 1)) (x : M.X) :
    x ∈ (SetML.mod .box (fun _ ↦ φ)).eval monSetLiftings.{u} (monNeighToSetModel M val) ↔
      φ.eval monSetLiftings.{u} (monNeighToSetModel M val) ∈ M.nbhd x :=
  Iff.rfl

theorem SetML.eval_monNeigh_diamond {Φ : Type u_Φ} (M : MonNeighFrame.{u}) (val : Φ → Set M.X)
    (φ : SetML Φ MonSetOp (fun _ ↦ 1)) (x : M.X) :
    x ∈ (SetML.mod .diamond (fun _ ↦ φ)).eval monSetLiftings.{u} (monNeighToSetModel M val) ↔
      (φ.eval monSetLiftings.{u} (monNeighToSetModel M val))ᶜ ∉ M.nbhd x :=
  Iff.rfl

end SetExamples

/-! ### Scott-continuity vs. monotonicity and Sierpinski classification (§3.1) -/

section OpenLiftingProperties

/-- A Scott-continuous open predicate lifting in coordinate `i` is monotone in coordinate `i`. -/
theorem OpenPredLifting.isMonotoneIn_of_isScottContIn {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {n : ℕ} {pl : OpenPredLifting U_Top T n}
    {i : Fin n} (hSc : pl.IsScottContIn i) : pl.IsMonotoneIn i := by
  intro X a b hab
  let A : Set (Opens (U_Top.obj X)) := {a i, a i ⊔ b}
  have hAne : A.Nonempty := ⟨a i, Set.mem_insert _ _⟩
  have hAdir : DirectedOn (· ≤ ·) A := by
    intro u hu v hv
    refine ⟨a i ⊔ b, Set.mem_insert_of_mem _ (Set.mem_singleton _), ?_, ?_⟩
    · rcases hu with rfl | rfl <;> simp
    · rcases hv with rfl | rfl <;> simp
  have hsSup : sSup A = b := by
    refine le_antisymm (sSup_le fun c hc ↦ ?_) ?_
    · rcases hc with rfl | rfl
      · exact hab
      · exact sup_le hab le_rfl
    · refine le_trans ?_ (le_sSup (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      exact le_sup_right
  have hEq := hSc X a A hAne hAdir
  rw [hsSup] at hEq
  rw [hEq]
  have ha_eq : pl.app X a = pl.app X (Function.update a i (a i)) := by simp
  rw [ha_eq]
  exact le_biSup (fun c ↦ pl.app X (Function.update a i c)) (Set.mem_insert (a i) _)

/-- Every Scott-continuous open predicate lifting is monotone. -/
theorem OpenPredLifting.isMonotone_of_isScottCont {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {n : ℕ} {pl : OpenPredLifting U_Top T n}
    (hSc : pl.IsScottCont) : pl.IsMonotone :=
  fun i ↦ pl.isMonotoneIn_of_isScottContIn (hSc i)

/-- Every Scott-continuous geometric modal signature is monotone. -/
theorem GeometricModalSig.isMonotone_of_isScottCont {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C}
    {Λ : GeometricModalSig.{u, u', v', w} U_Top T}
    (hSc : Λ.IsScottCont) : Λ.IsMonotone :=
  fun op ↦ (Λ.lifting op).isMonotone_of_isScottCont (hSc op)

/-- A characteristic map `X → Sierpinski` of a subset `a ⊆ X` is continuous iff `a` is open. -/
theorem continuous_char_sierpinski_iff {X : Type*} [TopologicalSpace X] (a : Set X) :
    Continuous (fun x ↦ (⟨ULift.up (by classical exact decide (x ∈ a))⟩ : Sierpinski.{u})) ↔
      IsOpen a := by
  rw [continuous_sierpinski_iff]
  classical
  simp [decide_eq_true_eq]

private theorem preimage_charOpenTuple_proj {X : Type*} [TopologicalSpace X] {n : ℕ}
    (a : Fin n → Opens X) (i : Fin n) :
    Opens.comap (charOpenTuple.{u} a) (Opens.comap (ContinuousMap.eval i) sierpinskiTrue) =
      a i := by
  ext x
  simp

/-- Classification of `n`-ary open predicate liftings for `T` on a full subcategory `P` of
`TopCat` containing `Sierpinski ^ n` as open subsets of `T (Sierpinski ^ n)`. -/
@[expose] noncomputable def openPredLiftingEquivSierpinskiOpens
    (P : ObjectProperty TopCat.{u}) {n : ℕ} (hSier : P (sierpinskiPowTop.{u} n))
    (T : P.FullSubcategory ⥤ P.FullSubcategory) :
    OpenPredLifting P.ι T n ≃ Opens (P.ι.obj (T.obj ⟨sierpinskiPowTop.{u} n, hSier⟩)) where
  toFun l := l.app ⟨sierpinskiPowTop.{u} n, hSier⟩
    (fun i ↦ Opens.comap (ContinuousMap.eval i) sierpinskiTrue)
  invFun c :=
    { app := fun X a ↦
        Opens.comap (P.ι.map (T.map (P.fullyFaithfulι.preimage (X := X)
          (Y := ⟨sierpinskiPowTop.{u} n, hSier⟩)
          (TopCat.ofHom (charOpenTuple.{u} a))))).hom c
      naturality := fun {X Y} f a ↦ by
        have hpre :
            P.fullyFaithfulι.preimage (X := X) (Y := ⟨sierpinskiPowTop.{u} n, hSier⟩)
              (TopCat.ofHom (charOpenTuple.{u} (fun i ↦ Opens.comap (P.ι.map f).hom (a i)))) =
              f ≫ P.fullyFaithfulι.preimage (X := Y) (Y := ⟨sierpinskiPowTop.{u} n, hSier⟩)
                (TopCat.ofHom (charOpenTuple.{u} a)) := by
          apply P.ι.map_injective
          simp only [Functor.map_comp]
          ext x
          dsimp
          funext i
          rfl
        rw [hpre, T.map_comp, P.ι.map_comp, TopCat.hom_comp, Opens.comap_comp]
        rfl }
  left_inv l := by
    ext X a x
    let χ : X ⟶ ⟨sierpinskiPowTop.{u} n, hSier⟩ :=
      P.fullyFaithfulι.preimage (X := X) (Y := ⟨sierpinskiPowTop.{u} n, hSier⟩)
        (TopCat.ofHom (charOpenTuple.{u} a))
    change x ∈ Opens.comap (P.ι.map (T.map χ)).hom
      (l.app ⟨sierpinskiPowTop.{u} n, hSier⟩
        (fun i ↦ Opens.comap (ContinuousMap.eval i) sierpinskiTrue)) ↔ x ∈ l.app X a
    rw [← l.naturality χ (fun i ↦ Opens.comap (ContinuousMap.eval i) sierpinskiTrue)]
    have harg :
        (fun i ↦ Opens.comap (P.ι.map χ).hom (Opens.comap (ContinuousMap.eval i) sierpinskiTrue)) =
          a := by
      funext i
      have hχ : (P.ι.map χ).hom = charOpenTuple.{u} a := by
        dsimp [χ]
        rfl
      rw [hχ]
      exact preimage_charOpenTuple_proj a i
    rw [harg]
  right_inv c := by
    let sObj : P.FullSubcategory := ⟨sierpinskiPowTop.{u} n, hSier⟩
    let a₀ : Fin n → Opens (P.ι.obj sObj) :=
      fun i ↦ Opens.comap (ContinuousMap.eval i) sierpinskiTrue
    have hid :
        P.fullyFaithfulι.preimage (X := sObj) (Y := sObj)
          (TopCat.ofHom (charOpenTuple.{u} a₀)) = 𝟙 sObj :=
      P.ι.map_injective (TopCat.hom_ext (ContinuousMap.ext fun s ↦ funext fun i ↦
        Sierpinski.ext (ULift.down_injective (Bool.eq_iff_iff.mpr
          ((charOpen_apply.{u} (a₀ i) s).trans (mem_sierpinskiTrue (s i)))))))
    change Opens.comap (P.ι.map (T.map (P.fullyFaithfulι.preimage (X := sObj) (Y := sObj)
      (TopCat.ofHom (charOpenTuple.{u} a₀))))).hom c = c
    rw [hid, T.map_id, P.ι.map_id, TopCat.hom_id, Opens.comap_id]
    rfl

theorem openPredLiftingEquivSierpinskiOpens_apply
    (P : ObjectProperty TopCat.{u}) {n : ℕ} (hSier : P (sierpinskiPowTop.{u} n))
    (T : P.FullSubcategory ⥤ P.FullSubcategory) (l : OpenPredLifting P.ι T n) :
    openPredLiftingEquivSierpinskiOpens P hSier T l =
      l.app ⟨sierpinskiPowTop.{u} n, hSier⟩
        (fun i ↦ Opens.comap (ContinuousMap.eval i) sierpinskiTrue) := rfl

theorem openPredLiftingEquivSierpinskiOpens_symm_app
    (P : ObjectProperty TopCat.{u}) {n : ℕ} (hSier : P (sierpinskiPowTop.{u} n))
    (T : P.FullSubcategory ⥤ P.FullSubcategory)
    (c : Opens (P.ι.obj (T.obj ⟨sierpinskiPowTop.{u} n, hSier⟩)))
    (X : P.FullSubcategory) (a : Fin n → Opens (P.ι.obj X)) :
    ((openPredLiftingEquivSierpinskiOpens P hSier T).symm c).app X a =
      Opens.comap (P.ι.map (T.map (P.fullyFaithfulι.preimage (X := X)
        (Y := ⟨sierpinskiPowTop.{u} n, hSier⟩)
        (TopCat.ofHom (charOpenTuple.{u} a))))).hom c := rfl

/-- Bijective correspondence between open subsets of `X` and continuous characteristic maps
`X → Sierpinski`, identifying each open set `U` with `charOpen U` (`cgl-lmcs-revision1.tex`
L754–758, L776–780). -/
@[expose] noncomputable def opensEquivContinuousSierpinski
    (X : Type u') [TopologicalSpace X] :
    Opens X ≃ C(X, Sierpinski.{u}) where
  toFun U := charOpen.{u} U
  invFun f := Opens.comap f sierpinskiTrue.{u}
  left_inv U := by
    ext x
    simp
  right_inv f := by
    ext x
    exact Bool.eq_iff_iff.mpr (by simp)

@[simp]
theorem opensEquivContinuousSierpinski_apply
    {X : Type u'} [TopologicalSpace X] (U : Opens X) :
    opensEquivContinuousSierpinski.{u, u'} X U = charOpen.{u} U := rfl

@[simp]
theorem opensEquivContinuousSierpinski_symm_apply
    {X : Type u'} [TopologicalSpace X] (f : C(X, Sierpinski.{u})) :
    (opensEquivContinuousSierpinski.{u, u'} X).symm f = Opens.comap f sierpinskiTrue.{u} := rfl

/-- Classification of `n`-ary open predicate liftings for `T` on a full subcategory `P` of
`TopCat` containing `Sierpinski ^ n` as continuous functions `T (Sierpinski ^ n) → Sierpinski`,
via identifying open subsets with their characteristic maps (`cgl-lmcs-revision1.tex`
L776–780). -/
@[expose] noncomputable def openPredLiftingEquivSierpinskiContinuous
    (P : ObjectProperty TopCat.{u}) {n : ℕ} (hSier : P (sierpinskiPowTop.{u} n))
    (T : P.FullSubcategory ⥤ P.FullSubcategory) :
    OpenPredLifting P.ι T n ≃
      C(P.ι.obj (T.obj ⟨sierpinskiPowTop.{u} n, hSier⟩), Sierpinski.{u}) :=
  (openPredLiftingEquivSierpinskiOpens P hSier T).trans
    (opensEquivContinuousSierpinski.{u, u} _)

theorem openPredLiftingEquivSierpinskiContinuous_apply
    (P : ObjectProperty TopCat.{u}) {n : ℕ} (hSier : P (sierpinskiPowTop.{u} n))
    (T : P.FullSubcategory ⥤ P.FullSubcategory) (l : OpenPredLifting P.ι T n) :
    openPredLiftingEquivSierpinskiContinuous P hSier T l =
      charOpen.{u} (l.app ⟨sierpinskiPowTop.{u} n, hSier⟩
        (fun i ↦ Opens.comap (ContinuousMap.eval i) sierpinskiTrue)) := rfl

theorem openPredLiftingEquivSierpinskiContinuous_symm_app
    (P : ObjectProperty TopCat.{u}) {n : ℕ} (hSier : P (sierpinskiPowTop.{u} n))
    (T : P.FullSubcategory ⥤ P.FullSubcategory)
    (f : C(P.ι.obj (T.obj ⟨sierpinskiPowTop.{u} n, hSier⟩), Sierpinski.{u}))
    (X : P.FullSubcategory) (a : Fin n → Opens (P.ι.obj X)) :
    ((openPredLiftingEquivSierpinskiContinuous P hSier T).symm f).app X a =
      Opens.comap (P.ι.map (T.map (P.fullyFaithfulι.preimage (X := X)
        (Y := ⟨sierpinskiPowTop.{u} n, hSier⟩)
        (TopCat.ofHom (charOpenTuple.{u} a))))).hom
        (Opens.comap f sierpinskiTrue.{u}) := rfl

/-- Under `openPredLiftingEquivSierpinskiContinuous.symm`, the characteristic map of the lifted
open subset `((symm f).app X a)` is `f ∘ T⟨χ_{a₁}, …, χ_{aₙ}⟩`. -/
theorem charOpen_openPredLiftingEquivSierpinskiContinuous_symm_app
    (P : ObjectProperty TopCat.{u}) {n : ℕ} (hSier : P (sierpinskiPowTop.{u} n))
    (T : P.FullSubcategory ⥤ P.FullSubcategory)
    (f : C(P.ι.obj (T.obj ⟨sierpinskiPowTop.{u} n, hSier⟩), Sierpinski.{u}))
    (X : P.FullSubcategory) (a : Fin n → Opens (P.ι.obj X)) :
    charOpen.{u}
        (((openPredLiftingEquivSierpinskiContinuous P hSier T).symm f).app X a) =
      f.comp (P.ι.map (T.map (P.fullyFaithfulι.preimage (X := X)
        (Y := ⟨sierpinskiPowTop.{u} n, hSier⟩)
        (TopCat.ofHom (charOpenTuple.{u} a))))).hom := by
  ext y
  refine Bool.eq_iff_iff.mpr ?_
  simp only [charOpen_apply, openPredLiftingEquivSierpinskiContinuous_symm_app,
    Opens.mem_comap, mem_sierpinskiTrue, ContinuousMap.comp_apply]

/-- Characteristic-map factorization of an arbitrary open predicate lifting through
`openPredLiftingEquivSierpinskiContinuous P hSier T l`. -/
theorem charOpen_app_eq_openPredLiftingEquivSierpinskiContinuous
    (P : ObjectProperty TopCat.{u}) {n : ℕ} (hSier : P (sierpinskiPowTop.{u} n))
    (T : P.FullSubcategory ⥤ P.FullSubcategory) (l : OpenPredLifting P.ι T n)
    (X : P.FullSubcategory) (a : Fin n → Opens (P.ι.obj X)) :
    charOpen.{u} (l.app X a) =
      (openPredLiftingEquivSierpinskiContinuous P hSier T l).comp
        (P.ι.map (T.map (P.fullyFaithfulι.preimage (X := X)
          (Y := ⟨sierpinskiPowTop.{u} n, hSier⟩)
          (TopCat.ofHom (charOpenTuple.{u} a))))).hom := by
  have h := congrArg (fun l' : OpenPredLifting P.ι T n ↦ charOpen.{u} (l'.app X a))
    ((openPredLiftingEquivSierpinskiContinuous P hSier T).left_inv l)
  rw [← h]
  exact charOpen_openPredLiftingEquivSierpinskiContinuous_symm_app P hSier T
    (openPredLiftingEquivSierpinskiContinuous P hSier T l) X a

end OpenLiftingProperties

/-! ### Truth preservation and behavioral vs. modal equivalence (§3.2) -/

section TruthPreservation

/-- Morphisms of geometric `T`-models commute with formula evaluation via preimage. -/
theorem GeometricModel.Hom.eval_comap {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u', v', w} U_Top T}
    {X Y : GeometricModel U_Top T Φ} (f : X ⟶ Y)
    (φ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    Opens.comap (U_Top.map f.toCoalgHom.f).hom (φ.eval Λ Y) = φ.eval Λ X := by
  induction φ with
  | top =>
    simp only [GML.eval_top]
    rfl
  | var p =>
    simp only [GML.eval_var, f.val_eq]
  | and _ _ ih₁ ih₂ =>
    simp only [GML.eval_and, map_inf, ih₁, ih₂]
  | or g ih =>
    simp only [GML.eval_or, map_iSup]
    refine iSup_congr fun i ↦ ih i
  | mod op args ih =>
    simp only [GML.eval_mod]
    rw [Opens.comap_comap]
    have hsq :
        (U_Top.map Y.coalg.str).hom.comp (U_Top.map f.toCoalgHom.f).hom =
        (U_Top.map (T.map f.toCoalgHom.f)).hom.comp (U_Top.map X.coalg.str).hom := by
      rw [← TopCat.hom_comp, ← U_Top.map_comp, ← f.toCoalgHom.h,
        U_Top.map_comp, TopCat.hom_comp]
    rw [hsq, ← Opens.comap_comap, ← (Λ.lifting op).naturality f.toCoalgHom.f]
    congr 2
    funext i
    exact ih i

/-- Morphisms of geometric `T`-models preserve and reflect truth of all `GML` formulas. -/
theorem GeometricModel.Hom.models_iff {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    {Λ : GeometricModalSig.{u, u', v', w} U_Top T}
    {X Y : GeometricModel U_Top T Φ} (f : X ⟶ Y)
    (φ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) (x : U_Top.obj X.coalg.V) :
    φ.models Λ X x ↔ φ.models Λ Y (U_Top.map f.toCoalgHom.f x) := by
  rw [GML.models_iff, GML.models_iff, ← f.eval_comap φ]
  rfl

/-- Behavioural equivalence implies geometric modal equivalence. -/
theorem BehavEquiv.modalEquiv {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    {X₁ X₂ : GeometricModel U_Top T Φ}
    {x₁ : U_Top.obj X₁.coalg.V} {x₂ : U_Top.obj X₂.coalg.V}
    (h : BehavEquiv x₁ x₂) : ModalEquiv.{u, u', v', u_Φ, w, v} Λ x₁ x₂ := by
  obtain ⟨Y, f₁, f₂, hxy⟩ := h
  intro φ
  rw [f₁.models_iff φ x₁, f₂.models_iff φ x₂, hxy]

end TruthPreservation

/-! ### Example: Trivial functor to the two-point indiscrete space (§3.2) -/

section TrivialFunctorExample

/-- Constant endofunctor on `TopCat` sending every space to the indiscrete two-point space. -/
@[expose] def trivialTopFunctor : TopCat.{u} ⥤ TopCat.{u} where
  obj _ := indiscreteTwoTop.{u}
  map _ := 𝟙 indiscreteTwoTop.{u}

@[simp]
theorem trivialTopFunctor_obj (X : TopCat.{u}) :
    trivialTopFunctor.{u}.obj X = indiscreteTwoTop.{u} := rfl

@[simp]
theorem trivialTopFunctor_map {X Y : TopCat.{u}} (f : X ⟶ Y) :
    trivialTopFunctor.{u}.map f = 𝟙 indiscreteTwoTop.{u} := rfl

/-- Constant unary open predicate lifting for `trivialTopFunctor` returning `⊤`. -/
@[expose] def trivialTopLifting :
    OpenPredLifting (𝟭 TopCat.{u}) trivialTopFunctor.{u} 1 where
  app _ _ := ⊤
  naturality _ _ := by ext; rfl

@[simp]
theorem trivialTopLifting_app (X : TopCat.{u}) (a : Fin 1 → Opens X) :
    trivialTopLifting.{u}.app X a = ⊤ := rfl

/-- `trivialTopLifting` is Scott-continuous. -/
theorem trivialTopLifting_isScottCont : trivialTopLifting.{u}.IsScottCont := by
  intro _ X a A ⟨b, hb⟩ _
  refine le_antisymm ?_ le_top
  simp only [trivialTopLifting_app]
  exact le_biSup (fun _ ↦ (⊤ : Opens (indiscreteTwoTop.{u}))) hb

/-- `trivialTopLifting` is monotone. -/
theorem trivialTopLifting_isMonotone : trivialTopLifting.{u}.IsMonotone :=
  trivialTopLifting.isMonotone_of_isScottCont trivialTopLifting_isScottCont

/-- Geometric modal signature with a single unary operator for `trivialTopFunctor`. -/
@[expose] def trivialTopSig :
    GeometricModalSig (𝟭 TopCat.{u}) trivialTopFunctor.{u} where
  Op := Unit
  arity _ := 1
  lifting _ := trivialTopLifting.{u}

theorem trivialTopSig_isScottCont : trivialTopSig.{u}.IsScottCont :=
  fun _ ↦ trivialTopLifting_isScottCont

theorem trivialTopSig_isMonotone : trivialTopSig.{u}.IsMonotone :=
  fun _ ↦ trivialTopLifting_isMonotone

theorem trivialTopSig_isCharacteristic : trivialTopSig.{u}.IsCharacteristic := by
  intro X
  refine le_antisymm ?_ le_top
  refine le_generateFrom fun s hs ↦ ?_
  rcases hs with ⟨_, _, rfl⟩
  exact isOpen_univ

theorem GML.eval_trivial_mod_eq_top {Φ : Type u_Φ}
    (X : GeometricModel (𝟭 TopCat.{u}) trivialTopFunctor.{u} Φ)
    (op : trivialTopSig.{u}.Op)
    (args : Fin (trivialTopSig.{u}.arity op) →
      GML.{u_Φ, 0, v} Φ trivialTopSig.{u}.Op trivialTopSig.{u}.arity) :
    (GML.mod op args).eval trivialTopSig.{u} X = ⊤ := rfl

theorem GML.models_trivial_mod_iff {Φ : Type u_Φ}
    (X : GeometricModel (𝟭 TopCat.{u}) trivialTopFunctor.{u} Φ)
    (x : X.coalg.V) (op : trivialTopSig.{u}.Op)
    (args : Fin (trivialTopSig.{u}.arity op) →
      GML.{u_Φ, 0, v} Φ trivialTopSig.{u}.Op trivialTopSig.{u}.arity) :
    (GML.mod op args).models trivialTopSig.{u} X x ↔ True := by
  rw [GML.models_iff, GML.eval_trivial_mod_eq_top]
  simp

end TrivialFunctorExample

/-! ### Example: Vietoris functor on compact Hausdorff spaces (§3.2) -/

section VietorisExample

/-- The Vietoris endofunctor `CompHaus ⥤ CompHaus` sending a compact Hausdorff space `X` to
`TopologicalSpace.Compacts X` equipped with the Vietoris topology. -/
@[expose] def vietorisCompHaus : CompHaus.{u} ⥤ CompHaus.{u} where
  obj X := CompHaus.of (Compacts X)
  map f :=
    CompHausLike.ofHom _ ⟨Compacts.map f f.hom.hom.continuous, f.hom.hom.continuous.compacts_map⟩
  map_id _ := by
    ext K x
    simp
  map_comp _ _ := by
    ext K x
    simp [Compacts.coe_map, Set.image_image]

@[simp]
theorem vietorisCompHaus_map_apply {X Y : CompHaus.{u}} (f : X ⟶ Y) (K : Compacts X) :
    vietorisCompHaus.map f K = Compacts.map f f.hom.hom.continuous K := rfl

/-- Canonical order isomorphism between compact subsets and closed subsets of any compact
Hausdorff space. -/
@[expose] def compactsEquivCloseds (α : Type*) [TopologicalSpace α] [CompactSpace α]
    [T2Space α] :
    Compacts α ≃o Closeds α where
  toFun := Compacts.toCloseds
  invFun F := ⟨F, F.isClosed.isCompact⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem compactsEquivCloseds_apply {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [T2Space α] (K : Compacts α) : compactsEquivCloseds α K = K.toCloseds := rfl

@[simp]
theorem coe_compactsEquivCloseds_symm {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [T2Space α] (F : Closeds α) :
    ((compactsEquivCloseds α).symm F : Set α) = F := rfl

theorem compactsEquivCloseds_map_coe {X Y : CompHaus.{u}} (f : X ⟶ Y) (K : Compacts X) :
    (compactsEquivCloseds Y (vietorisCompHaus.map f K) : Set Y) = f '' (K : Set X) := rfl

/-- Open predicate lifting `λ^□` for `vietorisCompHaus`: `{K | K ⊆ a}`. -/
@[expose] def vietorisBoxLifting :
    OpenPredLifting compHausToTop.{u} vietorisCompHaus.{u} 1 where
  app X a :=
    ⟨{K : Compacts X | (K : Set X) ⊆ (a 0 : Set (compHausToTop.obj X))},
      Compacts.isOpen_subsets_of_isOpen (a 0).isOpen⟩
  naturality f a := by
    ext K
    exact Set.image_subset_iff.symm

/-- Open predicate lifting `λ^◇` for `vietorisCompHaus`: `{K | (K ∩ a).Nonempty}`. -/
@[expose] def vietorisDiamondLifting :
    OpenPredLifting compHausToTop.{u} vietorisCompHaus.{u} 1 where
  app X a :=
    ⟨{K : Compacts X | ((K : Set X) ∩ (a 0 : Set (compHausToTop.obj X))).Nonempty},
      Compacts.isOpen_inter_nonempty_of_isOpen (a 0).isOpen⟩
  naturality f a := by
    ext K
    constructor
    · rintro ⟨x, hxK, hx⟩
      exact ⟨f x, ⟨x, hxK, rfl⟩, hx⟩
    · rintro ⟨_, ⟨x, hxK, rfl⟩, hx⟩
      exact ⟨x, hxK, hx⟩

@[simp]
theorem mem_vietorisBoxLifting_app {X : CompHaus.{u}}
    (a : Fin 1 → Opens (compHausToTop.obj X)) (K : Compacts X) :
    K ∈ vietorisBoxLifting.app X a ↔ (K : Set X) ⊆ (a 0 : Set (compHausToTop.obj X)) := Iff.rfl

@[simp]
theorem mem_vietorisDiamondLifting_app {X : CompHaus.{u}}
    (a : Fin 1 → Opens (compHausToTop.obj X)) (K : Compacts X) :
    K ∈ vietorisDiamondLifting.app X a ↔
      ((K : Set X) ∩ (a 0 : Set (compHausToTop.obj X))).Nonempty := Iff.rfl

private theorem directedOn_exists_upper_finset {α : Type*} [Preorder α] {A : Set α}
    (hAne : A.Nonempty) (hAdir : DirectedOn (· ≤ ·) A) (F : Finset α)
    (hFA : (F : Set α) ⊆ A) : ∃ b ∈ A, ∀ c ∈ F, c ≤ b := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨b, hb⟩ := hAne
    exact ⟨b, hb, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a s _ ih =>
    have hsA : (s : Set α) ⊆ A := fun x hx ↦ hFA (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    obtain ⟨b₀, hb₀A, hb₀⟩ := ih hsA
    have haA : a ∈ A := hFA (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
    obtain ⟨b, hbA, hab, hb₀b⟩ := hAdir a haA b₀ hb₀A
    refine ⟨b, hbA, fun c hc ↦ ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hcs
    · exact hab
    · exact (hb₀ c hcs).trans hb₀b

/-- `vietorisBoxLifting` is Scott-continuous over nonempty directed families of opens. -/
theorem vietorisBoxLifting_isScottCont : vietorisBoxLifting.{u}.IsScottCont := by
  intro i X a A hAne hAdir
  rcases Fin.eq_zero i with rfl
  refine le_antisymm ?_ (iSup₂_le fun b hb K hK ↦ ?_)
  · intro K hK
    let K' : Compacts X := K
    change (K' : Set X) ⊆ (Function.update a 0 (sSup A) 0 : Set (compHausToTop.obj X)) at hK
    rw [Function.update_self] at hK
    rw [Opens.coe_sSup] at hK
    obtain ⟨F, hFA, hFfin, hKF⟩ :=
      K'.isCompact.elim_finite_subcover_image (fun b _ ↦ b.isOpen) hK
    obtain ⟨b₀, hb₀A, hb₀⟩ :=
      directedOn_exists_upper_finset hAne hAdir hFfin.toFinset (by simpa using hFA)
    rw [Opens.mem_iSup]
    refine ⟨b₀, ?_⟩
    rw [Opens.mem_iSup]
    refine ⟨hb₀A, ?_⟩
    change (K' : Set X) ⊆ (Function.update a 0 b₀ 0 : Set (compHausToTop.obj X))
    rw [Function.update_self]
    exact hKF.trans (Set.iUnion₂_subset fun b hbF ↦ hb₀ b (hFfin.mem_toFinset.mpr hbF))
  · let K' : Compacts X := K
    change (K' : Set X) ⊆ (Function.update a 0 b 0 : Set (compHausToTop.obj X)) at hK
    change (K' : Set X) ⊆ (Function.update a 0 (sSup A) 0 : Set (compHausToTop.obj X))
    rw [Function.update_self] at hK ⊢
    exact hK.trans (SetLike.coe_subset_coe.mpr (le_sSup hb))

/-- `vietorisBoxLifting` is monotone. -/
theorem vietorisBoxLifting_isMonotone : vietorisBoxLifting.{u}.IsMonotone :=
  vietorisBoxLifting.isMonotone_of_isScottCont vietorisBoxLifting_isScottCont

/-- `vietorisDiamondLifting` is Scott-continuous over nonempty directed families of opens. -/
theorem vietorisDiamondLifting_isScottCont : vietorisDiamondLifting.{u}.IsScottCont := by
  intro i X a A _ _
  rcases Fin.eq_zero i with rfl
  ext K
  let K' : Compacts X := K
  change ((K' : Set X) ∩ (Function.update a 0 (sSup A) 0 : Set (compHausToTop.obj X))).Nonempty ↔
    K ∈ ⨆ b ∈ A, vietorisDiamondLifting.app X (Function.update a 0 b)
  simp only [Function.update_self, Opens.coe_sSup, Opens.mem_iSup, exists_prop]
  constructor
  · rintro ⟨x, hxK, hx⟩
    let x' : ↑(compHausToTop.obj X) := x
    have hx' : x' ∈ ⋃ i ∈ A, (i : Set (compHausToTop.obj X)) := hx
    rw [Set.mem_iUnion₂] at hx'
    obtain ⟨b, hbA, hxb⟩ := hx'
    refine ⟨b, hbA, ?_⟩
    change ((K' : Set X) ∩ (Function.update a 0 b 0 : Set (compHausToTop.obj X))).Nonempty
    rw [Function.update_self]
    exact ⟨x, hxK, hxb⟩
  · rintro ⟨b, hbA, hb⟩
    change ((K' : Set X) ∩ (Function.update a 0 b 0 : Set (compHausToTop.obj X))).Nonempty at hb
    rw [Function.update_self] at hb
    obtain ⟨x, hxK, hxb⟩ := hb
    exact ⟨x, hxK, Set.mem_iUnion₂.mpr ⟨b, hbA, hxb⟩⟩

/-- `vietorisDiamondLifting` is monotone. -/
theorem vietorisDiamondLifting_isMonotone : vietorisDiamondLifting.{u}.IsMonotone :=
  vietorisDiamondLifting.isMonotone_of_isScottCont vietorisDiamondLifting_isScottCont

/-- Modal operator indices `□` and `◇` for the Vietoris signature on `CompHaus`. -/
inductive VietorisOp : Type
  | box
  | diamond
  deriving DecidableEq

/-- The geometric modal signature `(□, ◇)` for `vietorisCompHaus : CompHaus ⥤ CompHaus`. -/
@[expose] def vietorisSig : GeometricModalSig compHausToTop.{u} vietorisCompHaus.{u} where
  Op := VietorisOp
  arity _ := 1
  lifting
    | .box => vietorisBoxLifting.{u}
    | .diamond => vietorisDiamondLifting.{u}

@[simp] theorem vietorisSig_lifting_box :
    vietorisSig.{u}.lifting .box = vietorisBoxLifting.{u} := rfl

@[simp] theorem vietorisSig_lifting_diamond :
    vietorisSig.{u}.lifting .diamond = vietorisDiamondLifting.{u} := rfl

/-- `vietorisSig` is Scott-continuous. -/
theorem vietorisSig_isScottCont : vietorisSig.{u}.IsScottCont
  | .box => vietorisBoxLifting_isScottCont
  | .diamond => vietorisDiamondLifting_isScottCont

/-- `vietorisSig` is monotone. -/
theorem vietorisSig_isMonotone : vietorisSig.{u}.IsMonotone :=
  vietorisSig.isMonotone_of_isScottCont vietorisSig_isScottCont

/-- `vietorisSig` is characteristic: the box and diamond liftings of opens generate the
Vietoris topology on `Compacts X`. -/
theorem vietorisSig_isCharacteristic : vietorisSig.{u}.IsCharacteristic := by
  intro X
  change Compacts.topology = _
  rw [Compacts.topology, TopologicalSpace.vietoris, induced_generateFrom_eq]
  congr 1
  ext s
  simp only [Set.mem_image, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩), rfl⟩
    · exact ⟨.box, fun _ ↦ ⟨U, hU⟩, by ext K; rfl⟩
    · exact ⟨.diamond, fun _ ↦ ⟨U, hU⟩, by ext K; rfl⟩
  · rintro ⟨op, a, rfl⟩
    let a' : Fin 1 → Opens (compHausToTop.obj X) := a
    cases op with
    | box =>
      exact ⟨(a' 0 : Set (compHausToTop.obj X)).powerset,
        Or.inl ⟨(a' 0 : Set (compHausToTop.obj X)), (a' 0).isOpen, rfl⟩, by ext K; rfl⟩
    | diamond =>
      exact ⟨{t | (t ∩ (a' 0 : Set (compHausToTop.obj X))).Nonempty},
        Or.inr ⟨(a' 0 : Set (compHausToTop.obj X)), (a' 0).isOpen, rfl⟩, by ext K; rfl⟩

/-- Box semantics on a geometric `vietorisCompHaus`-model: `x ⊩ □φ` iff `γ(x) ⊆ ⟦φ⟧`. -/
theorem GML.models_vietorisBox_iff {Φ : Type u_Φ}
    (X : GeometricModel compHausToTop.{u} vietorisCompHaus.{u} Φ)
    (x : compHausToTop.obj X.coalg.V)
    (φ : GML.{u_Φ, 0, v} Φ vietorisSig.{u}.Op vietorisSig.{u}.arity) :
    (GML.mod .box (fun _ ↦ φ)).models vietorisSig.{u} X x ↔
      (SetLike.coe (A := Compacts X.coalg.V) (X.coalg.str x) : Set X.coalg.V) ⊆
        (φ.eval vietorisSig.{u} X : Set (compHausToTop.obj X.coalg.V)) := by
  rw [GML.models_iff]; rfl

/-- Diamond semantics on a geometric `vietorisCompHaus`-model:
`x ⊩ ◇φ` iff `γ(x) ∩ ⟦φ⟧ ≠ ∅`. -/
theorem GML.models_vietorisDiamond_iff {Φ : Type u_Φ}
    (X : GeometricModel compHausToTop.{u} vietorisCompHaus.{u} Φ)
    (x : compHausToTop.obj X.coalg.V)
    (φ : GML.{u_Φ, 0, v} Φ vietorisSig.{u}.Op vietorisSig.{u}.arity) :
    (GML.mod .diamond (fun _ ↦ φ)).models vietorisSig.{u} X x ↔
      ((SetLike.coe (A := Compacts X.coalg.V) (X.coalg.str x) : Set X.coalg.V) ∩
        (φ.eval vietorisSig.{u} X : Set (compHausToTop.obj X.coalg.V))).Nonempty := by
  rw [GML.models_iff]; rfl

/-- Box semantics via successors: `x ⊩ □φ` iff every `y ∈ γ(x)` satisfies `φ`. -/
theorem GML.models_vietorisBox_iff_forall {Φ : Type u_Φ}
    (X : GeometricModel compHausToTop.{u} vietorisCompHaus.{u} Φ)
    (x : compHausToTop.obj X.coalg.V)
    (φ : GML.{u_Φ, 0, v} Φ vietorisSig.{u}.Op vietorisSig.{u}.arity) :
    (GML.mod .box (fun _ ↦ φ)).models vietorisSig.{u} X x ↔
      ∀ y ∈ (SetLike.coe (A := Compacts X.coalg.V) (X.coalg.str x) : Set X.coalg.V),
        φ.models vietorisSig.{u} X y :=
  GML.models_vietorisBox_iff X x φ

/-- Diamond semantics via successors: `x ⊩ ◇φ` iff some `y ∈ γ(x)` satisfies `φ`. -/
theorem GML.models_vietorisDiamond_iff_exists {Φ : Type u_Φ}
    (X : GeometricModel compHausToTop.{u} vietorisCompHaus.{u} Φ)
    (x : compHausToTop.obj X.coalg.V)
    (φ : GML.{u_Φ, 0, v} Φ vietorisSig.{u}.Op vietorisSig.{u}.arity) :
    (GML.mod .diamond (fun _ ↦ φ)).models vietorisSig.{u} X x ↔
      ∃ y ∈ (SetLike.coe (A := Compacts X.coalg.V) (X.coalg.str x) : Set X.coalg.V),
        φ.models vietorisSig.{u} X y :=
  GML.models_vietorisDiamond_iff X x φ

end VietorisExample

/-! ### Non-vacuity witnesses -/

section NonVacuity

/-- Non-vacuity witness for the §2.2–§2.3 set examples: nontrivial two-point Kripke and
monotone neighbourhood frames, bounded morphisms, and separating box/diamond evaluations. -/
theorem kripke_and_monNeigh_nonvac :
    ∃ (F₂ : KripkeFrame.{u}) (F₁ : KripkeFrame.{u}) (fK : F₂ ⟶ F₁)
      (valK : PUnit.{1} → Set F₂.X) (x y : F₂.X)
      (M₂ : MonNeighFrame.{u}) (M₃ : MonNeighFrame.{u}) (M₁ : MonNeighFrame.{u})
      (fMon : M₃ ⟶ M₁) (valM : PUnit.{1} → Set M₂.X) (u₁ u₂ : M₂.X),
      x ≠ y ∧ Function.Surjective fK.toFun ∧
      (x ∈ (SetML.mod .box (fun _ ↦ .var ())).eval kripkeLiftings.{u}
        (kripkeToSetModel F₂ valK)) ∧
      (y ∉ (SetML.mod .box (fun _ ↦ .var ())).eval kripkeLiftings.{u}
        (kripkeToSetModel F₂ valK)) ∧
      (y ∈ (SetML.mod .diamond (fun _ ↦ .var ())).eval kripkeLiftings.{u}
        (kripkeToSetModel F₂ valK)) ∧
      u₁ ≠ u₂ ∧ Nontrivial M₃.X ∧ Function.Surjective fMon.toFun ∧
      (u₁ ∈ (SetML.mod .box (fun _ ↦ .var ())).eval monSetLiftings.{u}
        (monNeighToSetModel M₂ valM)) ∧
      (u₂ ∉ (SetML.mod .box (fun _ ↦ .var ())).eval monSetLiftings.{u}
        (monNeighToSetModel M₂ valM)) ∧
      (u₂ ∈ (SetML.mod .diamond (fun _ ↦ .var ())).eval monSetLiftings.{u}
        (monNeighToSetModel M₂ valM)) := by
  let F₂ : KripkeFrame.{u} :=
    { X := ULift.{u} Bool, relSet := {p | p.1.down = false ∨ p.2.down = true} }
  let F₁ : KripkeFrame.{u} := { X := PUnit.{u + 1}, relSet := Set.univ }
  let fK : F₂ ⟶ F₁ :=
    { toFun := fun _ ↦ PUnit.unit
      forth := fun _ _ _ ↦ Set.mem_univ _
      back := fun _ _ _ ↦ ⟨ULift.up true, Or.inr rfl, rfl⟩ }
  let valK : PUnit.{1} → Set F₂.X := fun _ ↦ {ULift.up true}
  let M₂ : MonNeighFrame.{u} :=
    { X := ULift.{u} Bool
      nbhd := fun x ↦
        { carrier := {s | (if x.down then Set.univ else {ULift.up true}) ⊆ s}
          isUpper := fun _ _ hab h ↦ h.trans hab } }
  let M₁ : MonNeighFrame.{u} :=
    { X := PUnit.{u + 1}
      nbhd := fun _ ↦
        { carrier := {s | Set.univ ⊆ s}
          isUpper := fun _ _ hab h ↦ h.trans hab } }
  let M₃ : MonNeighFrame.{u} :=
    { X := ULift.{u} Bool
      nbhd := fun _ ↦
        { carrier := {s | Set.univ ⊆ s}
          isUpper := fun _ _ hab h ↦ h.trans hab } }
  let fMon : M₃ ⟶ M₁ :=
    { toFun := fun _ ↦ PUnit.unit
      map_mem_iff := fun _ a' ↦
        ⟨fun h _ _ ↦ h (Set.mem_univ (PUnit.unit : PUnit.{u + 1})),
         fun h x _ ↦ by
           have h0 := h (Set.mem_univ (ULift.up.{u} true))
           cases x
           exact h0⟩ }
  let valM : PUnit.{1} → Set M₂.X := fun _ ↦ {ULift.up true}
  refine ⟨F₂, F₁, fK, valK, ULift.up true, ULift.up false,
    M₂, M₃, M₁, fMon, valM, ULift.up false, ULift.up true,
    fun h ↦ Bool.false_ne_true (congrArg ULift.down h).symm,
    fun _ ↦ ⟨ULift.up true, rfl⟩, ?_, ?_, ?_,
    fun h ↦ Bool.false_ne_true (congrArg ULift.down h),
    inferInstance, fun _ ↦ ⟨ULift.up true, rfl⟩, ?_, ?_, ?_⟩
  · rw [SetML.eval_kripke_box]
    intro y hy
    rcases hy with h | h
    · exact False.elim (Bool.false_ne_true h.symm)
    · exact ULift.ext h
  · rw [SetML.eval_kripke_box]
    intro h
    have hmem : ULift.up false ∈ ({ULift.up true} : Set (ULift.{u} Bool)) :=
      h (ULift.up false) (Or.inl rfl)
    exact Bool.false_ne_true (congrArg ULift.down (Set.mem_singleton_iff.mp hmem))
  · rw [SetML.eval_kripke_diamond]
    exact ⟨ULift.up true, Or.inr rfl, rfl⟩
  · rw [SetML.eval_monNeigh_box]
    intro x hx
    exact hx
  · rw [SetML.eval_monNeigh_box]
    intro h
    have hmem : ULift.up false ∈ ({ULift.up true} : Set (ULift.{u} Bool)) :=
      h (Set.mem_univ (ULift.up.{u} false))
    exact Bool.false_ne_true (congrArg ULift.down (Set.mem_singleton_iff.mp hmem))
  · rw [SetML.eval_monNeigh_diamond]
    intro h
    have hmem : ULift.up true ∈ ({ULift.up true} : Set (ULift.{u} Bool))ᶜ :=
      h (Set.mem_univ (ULift.up.{u} true))
    exact hmem rfl

/-- Non-vacuity witness for `openPredLiftingEquivSierpinskiContinuous`: binary meet and join
liftings on `TopCat` are distinguished by their continuous maps `Sierpinski ^ 2 → Sierpinski`. -/
theorem openPredLiftingEquivSierpinskiContinuous_nonvac :
    let P : ObjectProperty TopCat.{u} := ⊤
    let hSier : P (sierpinskiPowTop.{u} 2) := trivial
    let T : P.FullSubcategory ⥤ P.FullSubcategory := 𝟭 P.FullSubcategory
    ∃ l₁ l₂ : OpenPredLifting P.ι T 2,
      openPredLiftingEquivSierpinskiContinuous P hSier T l₁ ≠
        openPredLiftingEquivSierpinskiContinuous P hSier T l₂ := by
  intro P hSier T
  let lInf : OpenPredLifting P.ι T 2 :=
    { app := fun _ a ↦ a 0 ⊓ a 1
      naturality := fun _ _ ↦ by ext; rfl }
  let lSup : OpenPredLifting P.ι T 2 :=
    { app := fun _ a ↦ a 0 ⊔ a 1
      naturality := fun _ _ ↦ by ext; rfl }
  refine ⟨lInf, lSup, fun h ↦ ?_⟩
  let s : P.ι.obj (T.obj ⟨sierpinskiPowTop.{u} 2, hSier⟩) :=
    fun i ↦ ⟨ULift.up (decide (i = 0))⟩
  have hev := congrArg (fun f : C(_, Sierpinski.{u}) ↦ (f s).val.down = true) h
  have h1 : (openPredLiftingEquivSierpinskiContinuous P hSier T lInf s).val.down = true := by
    rw [hev, openPredLiftingEquivSierpinskiContinuous_apply, charOpen_apply]
    change s 0 ∈ sierpinskiTrue ∨ s 1 ∈ sierpinskiTrue
    exact Or.inl rfl
  rw [openPredLiftingEquivSierpinskiContinuous_apply, charOpen_apply] at h1
  exact Bool.false_ne_true h1.2

/-- Non-vacuity witness for `trivialTopSig`: on the two-point indiscrete space, `◇p` holds
everywhere even when `p` evaluates to `⊥`. -/
theorem trivialTopSig_nonvac :
    ∃ (X : GeometricModel (𝟭 TopCat.{u}) trivialTopFunctor.{u} PUnit.{1}) (x : X.coalg.V),
      Nontrivial X.coalg.V ∧
      ¬ (GML.var () : GML.{0, 0, u} PUnit.{1}
          trivialTopSig.{u}.Op trivialTopSig.{u}.arity).models trivialTopSig.{u} X x ∧
      (GML.mod () (fun _ ↦ .var ())).models trivialTopSig.{u} X x := by
  let X : GeometricModel (𝟭 TopCat.{u}) trivialTopFunctor.{u} PUnit.{1} :=
    { coalg := ⟨indiscreteTwoTop.{u}, 𝟙 indiscreteTwoTop.{u}⟩
      val := fun _ ↦ ⊥ }
  let x₀ : X.coalg.V := (⟨ULift.up false⟩ : IndiscreteTwo.{u})
  refine ⟨X, x₀, ⟨⟨⟨ULift.up false⟩, ⟨ULift.up true⟩,
    fun h ↦ Bool.false_ne_true (congrArg (fun z : IndiscreteTwo.{u} ↦ z.val.down) h)⟩⟩,
    by simp [X], (GML.models_trivial_mod_iff X x₀ () (fun _ ↦ .var ())).mpr trivial⟩

/-- Non-vacuity witness for `vietorisSig`, `GeometricModel.Hom`, and `BehavEquiv.modalEquiv`:
a two-point `vietorisCompHaus`-model separating `□p` from `◇p`, plus a non-injective model
morphism witnessing behavioural and modal equivalence of distinct states. -/
theorem vietoris_model_and_hom_nonvac :
    (∃ (M : GeometricModel compHausToTop.{0} vietorisCompHaus.{0} PUnit.{1})
       (x y : compHausToTop.obj M.coalg.V),
      x ≠ y ∧
      (GML.mod .box (fun _ ↦ .var ())).models vietorisSig.{0} M x ∧
      ¬ (GML.mod .box (fun _ ↦ .var ())).models vietorisSig.{0} M y ∧
      (GML.mod .diamond (fun _ ↦ .var ())).models vietorisSig.{0} M y) ∧
    (∃ (N : GeometricModel compHausToTop.{0} vietorisCompHaus.{0} PUnit.{1})
       (x y : compHausToTop.obj N.coalg.V),
      x ≠ y ∧ BehavEquiv x y ∧ ModalEquiv.{0, 1, 0, 0, 0, 0} vietorisSig.{0} x y) := by
  constructor
  · let X₂ : CompHaus.{0} := CompHaus.of Bool
    let kTrue : Compacts Bool := ⟨{true}, isCompact_singleton⟩
    let γ : Bool → Compacts Bool := fun b ↦ if b then ⊤ else kTrue
    have hcont : Continuous γ := continuous_of_discreteTopology
    let M : GeometricModel compHausToTop.{0} vietorisCompHaus.{0} PUnit.{1} :=
      { coalg := ⟨X₂, CompHausLike.ofHom _ ⟨γ, hcont⟩⟩
        val := fun _ ↦ (⟨{true}, isOpen_discrete _⟩ : Opens Bool) }
    let x₀ : compHausToTop.obj M.coalg.V := (false : Bool)
    let x₁ : compHausToTop.obj M.coalg.V := (true : Bool)
    refine ⟨M, x₀, x₁, Bool.false_ne_true, ?_, ?_, ?_⟩
    · exact (GML.models_vietorisBox_iff M x₀ (.var ())).mpr fun z hz ↦ hz
    · intro h
      have hsub := (GML.models_vietorisBox_iff M x₁ (.var ())).mp h
      exact Bool.false_ne_true (hsub (Set.mem_univ false))
    · exact (GML.models_vietorisDiamond_iff M x₁ (.var ())).mpr ⟨true, Set.mem_univ true, rfl⟩
  · let X₂ : CompHaus.{0} := CompHaus.of Bool
    let X₁ : CompHaus.{0} := CompHaus.of PUnit
    let γ₂ : Bool → Compacts Bool := fun _ ↦ ⊤
    let γ₁ : PUnit → Compacts PUnit := fun _ ↦ ⊤
    let N₂ : GeometricModel compHausToTop.{0} vietorisCompHaus.{0} PUnit.{1} :=
      { coalg := ⟨X₂, CompHausLike.ofHom _ ⟨γ₂, continuous_const⟩⟩
        val := fun _ ↦ ⊤ }
    let N₁ : GeometricModel compHausToTop.{0} vietorisCompHaus.{0} PUnit.{1} :=
      { coalg := ⟨X₁, CompHausLike.ofHom _ ⟨γ₁, continuous_const⟩⟩
        val := fun _ ↦ ⊤ }
    let q : X₂ ⟶ X₁ := CompHausLike.ofHom _ ⟨fun _ ↦ PUnit.unit, continuous_const⟩
    let f : N₂ ⟶ N₁ :=
      { toCoalgHom :=
          { f := q
            h := by
              ext b
              change Compacts.map q q.hom.hom.continuous (γ₂ b) = γ₁ (q b)
              ext x
              simp only [γ₁, γ₂, Compacts.coe_map, Compacts.coe_top, Set.mem_image,
                Set.mem_univ, true_and, iff_true]
              exact ⟨true, rfl⟩ }
        val_eq := fun _ ↦ by ext b; rfl }
    have hbeh : BehavEquiv (X₁ := N₂) (X₂ := N₂) (false : Bool) (true : Bool) := ⟨N₁, f, f, rfl⟩
    exact ⟨N₂, (false : Bool), (true : Bool), Bool.false_ne_true, hbeh,
      hbeh.modalEquiv vietorisSig.{0}⟩

end NonVacuity

end Papers.arxiv_1903_08837
