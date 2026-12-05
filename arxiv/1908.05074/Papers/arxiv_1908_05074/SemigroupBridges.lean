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

public import PaperLib.GroupTheory.Semigroup.BoundedNormalCategory
public import PaperLib.GroupTheory.Semigroup.LeftIdealCategory
public import Papers.arxiv_1908_05074.ProperCategories
public import Papers.arxiv_1908_05074.IdealCategories

/-!
# Bridges between Paper Cone Categories and `PaperLib` Semigroup Carriers

This module connects the categorical and ideal-theoretic structures formalized for Sreejamol P. R.
and P. G. Romeo, *Ideal categories of rings and the ring of cones* (`arXiv:1908.05074v1`), with
the upstream normal-category and left-ideal-category theory in `PaperLib.GroupTheory.Semigroup`,
under standard Lean axioms.

All bridges are defined as explicit `def`s (or `theorem`s) rather than global `instance`s to avoid
typeclass diamonds.

## Main declarations

- `Papers.arxiv_1908_05074.CategoryWithSubobjects.toSemigroupSubobjectCategory`,
  `Papers.arxiv_1908_05074.NormalCategory.toSemigroupNormalCategory`,
  `Papers.arxiv_1908_05074.NormalCategory.toSemigroupIsBoundedAbove`,
  `Papers.arxiv_1908_05074.NormalCone.toSemigroupConeEquiv`,
  `Papers.arxiv_1908_05074.NormalCone.toSemigroupConeMulEquiv`: explicit bridges from
  `CategoryWithSubobjects`, `NormalCategory`, `OrderTop`, and `NormalCone` to
  `Semigroup.SubobjectCategory`, `Semigroup.NormalCategory`,
  `Semigroup.IsBoundedAboveNormalCategory`, and `Semigroup.Cone`.
- `Papers.arxiv_1908_05074.PrincipalLeftIdealCat.toSemigroupLeftIdealCatFunctor`,
  `Papers.arxiv_1908_05074.PrincipalLeftIdealCat.fromSemigroupLeftIdealCatFunctor`,
  `Papers.arxiv_1908_05074.PrincipalLeftIdealCat.equivSemigroupLeftIdealCat`,
  `Papers.arxiv_1908_05074.PrincipalLeftIdealCat.normalCatIsoSemigroupLeftIdealCat`: categorical
  equivalence and normal-category isomorphism between `PrincipalLeftIdealCat R` and
  `Semigroup.LeftIdealCat R` over a von Neumann regular ring `R`.
- `Papers.arxiv_1908_05074.PrincipalLeftIdealCat.rhoNormalCone`,
  `Papers.arxiv_1908_05074.PrincipalLeftIdealCat.mapCone_rhoNormalCone`,
  `Papers.arxiv_1908_05074.PrincipalLeftIdealCat.coneMulEquiv_rhoNormalCone`,
  `Papers.arxiv_1908_05074.PrincipalLeftIdealCat.rhoNormalCone_mul`,
  `Papers.arxiv_1908_05074.PrincipalLeftIdealCat.rhoCone_mul_via_semigroup`: normal-cone lift of
  `rhoCone d` and its identification with `Semigroup.principalCone d` under the cone semigroup
  isomorphism.
-/

public section

namespace Papers.arxiv_1908_05074

open CategoryTheory

universe u

/-! ### Subobject, Normal Category, Boundedness, and Cone Semigroup Bridges -/

section CategoryAndConeBridges

/-- Explicit `Semigroup.SubobjectCategory C` structure induced by `[PartialOrder C]` and
`[CategoryWithSubobjects C]`, taking `subLE := (· ≤ ·)` and `incl := CategoryWithSubobjects.incl`.
Defined as a plain `def` (not a global `instance`) to prevent instance diamonds. -/
@[instance_reducible, expose]
def CategoryWithSubobjects.toSemigroupSubobjectCategory (C : Type u) [SmallCategory C]
    [PartialOrder C] [CategoryWithSubobjects C] : Semigroup.SubobjectCategory C where
  subLE := (· ≤ ·)
  subLE_refl := le_refl
  subLE_trans := le_trans
  subLE_antisymm := le_antisymm
  incl := CategoryWithSubobjects.incl
  incl_refl := CategoryWithSubobjects.incl_refl
  incl_comp := CategoryWithSubobjects.incl_trans
  mono_incl := CategoryWithSubobjects.mono_incl
  incl_of_comp hab hcb _k hk := CategoryWithSubobjects.of_comp_incl hcb hab hk

theorem CategoryWithSubobjects.toSemigroupSubobjectCategory_subLE_iff (C : Type u)
    [SmallCategory C] [PartialOrder C] [CategoryWithSubobjects C] (a b : C) :
    @Semigroup.subLE C _ (CategoryWithSubobjects.toSemigroupSubobjectCategory C) a b ↔ a ≤ b :=
  Iff.rfl

/-- The inclusion morphisms of `CategoryWithSubobjects.toSemigroupSubobjectCategory C` coincide
with `CategoryWithSubobjects.incl`. -/
theorem CategoryWithSubobjects.toSemigroupSubobjectCategory_incl (C : Type u) [SmallCategory C]
    [PartialOrder C] [CategoryWithSubobjects C] {a b : C} (h : a ≤ b) :
    @Semigroup.incl C _ (CategoryWithSubobjects.toSemigroupSubobjectCategory C) a b h =
      CategoryWithSubobjects.incl h :=
  rfl

/-- Explicit `Semigroup.NormalCategory C` structure induced by `[NormalCategory C]` over
`CategoryWithSubobjects.toSemigroupSubobjectCategory C`. Defined as a plain `def` (not a global
`instance`) to prevent instance diamonds. -/
@[instance_reducible, expose]
def NormalCategory.toSemigroupNormalCategory (C : Type u) [SmallCategory C]
    [PartialOrder C] [CategoryWithSubobjects C] [NormalCategory C] :
    Semigroup.NormalCategory C where
  toSubobjectCategory := CategoryWithSubobjects.toSemigroupSubobjectCategory C
  split_incl h := HasSplitInclusions.exists_retraction h
  has_normal_fac f := by
    obtain ⟨a₀, b₀, ha, hb, e, u, he, hu, hfac⟩ := NormalCategory.exists_normalFactorization f
    exact ⟨a₀, b₀, e, u, hb, ⟨ha, he⟩, hu, hfac.symm⟩
  exists_idempotent_cone c := by
    let _ := CategoryWithSubobjects.toSemigroupSubobjectCategory C
    obtain ⟨γ, h, hc⟩ := NormalCategory.exists_idempotent_normalCone c
    refine ⟨⟨γ.vertex, γ.component, γ.incl_comp, γ.exists_isIso⟩, h, ?_⟩
    cases h
    simpa only [eqToHom_refl, Category.comp_id] using hc

attribute [local instance] NormalCategory.toSemigroupNormalCategory in
/-- Explicit `Semigroup.IsBoundedAboveNormalCategory C` witness induced by `[OrderTop C]` and
`[NormalCategory C]`. -/
theorem NormalCategory.toSemigroupIsBoundedAbove (C : Type u) [SmallCategory C] [PartialOrder C]
    [CategoryWithSubobjects C] [NormalCategory C] [OrderTop C] :
    @Semigroup.IsBoundedAboveNormalCategory C _ (NormalCategory.toSemigroupNormalCategory C) :=
  ⟨⊤, fun c ↦ le_top (a := c)⟩

attribute [local instance] CategoryWithSubobjects.toSemigroupSubobjectCategory in
/-- Canonical equivalence between `NormalCone C` and `@Semigroup.Cone C` over
`CategoryWithSubobjects.toSemigroupSubobjectCategory C`. -/
@[expose] def NormalCone.toSemigroupConeEquiv (C : Type u) [SmallCategory C] [PartialOrder C]
    [CategoryWithSubobjects C] :
    NormalCone C ≃ @Semigroup.Cone C _ (CategoryWithSubobjects.toSemigroupSubobjectCategory C) where
  toFun γ := ⟨γ.vertex, γ.component, γ.incl_comp, γ.exists_isIso⟩
  invFun δ := ⟨⟨δ.vertex, δ.app, δ.naturality'⟩, δ.exists_isIso'⟩
  left_inv _ := rfl
  right_inv _ := rfl

attribute [local instance] CategoryWithSubobjects.toSemigroupSubobjectCategory in
@[simp, grind =]
theorem NormalCone.toSemigroupConeEquiv_apply_vertex (C : Type u) [SmallCategory C]
    [PartialOrder C] [CategoryWithSubobjects C] (γ : NormalCone C) :
    (NormalCone.toSemigroupConeEquiv C γ).vertex = γ.vertex := by
  rfl

attribute [local instance] CategoryWithSubobjects.toSemigroupSubobjectCategory in
@[simp, grind =]
theorem NormalCone.toSemigroupConeEquiv_apply_app (C : Type u) [SmallCategory C] [PartialOrder C]
    [CategoryWithSubobjects C] (γ : NormalCone C) (a : C) :
    (NormalCone.toSemigroupConeEquiv C γ).app a = γ.component a := by
  rfl

attribute [local instance] CategoryWithSubobjects.toSemigroupSubobjectCategory in
@[simp, grind =]
theorem NormalCone.toSemigroupConeEquiv_symm_apply_vertex (C : Type u) [SmallCategory C]
    [PartialOrder C] [CategoryWithSubobjects C]
    (δ : @Semigroup.Cone C _ (CategoryWithSubobjects.toSemigroupSubobjectCategory C)) :
    ((NormalCone.toSemigroupConeEquiv C).symm δ).vertex = δ.vertex := by
  rfl

attribute [local instance] CategoryWithSubobjects.toSemigroupSubobjectCategory in
@[simp, grind =]
theorem NormalCone.toSemigroupConeEquiv_symm_apply_component (C : Type u) [SmallCategory C]
    [PartialOrder C] [CategoryWithSubobjects C]
    (δ : @Semigroup.Cone C _ (CategoryWithSubobjects.toSemigroupSubobjectCategory C)) (a : C) :
    ((NormalCone.toSemigroupConeEquiv C).symm δ).component a = δ.app a := by
  rfl

attribute [local instance] NormalCategory.toSemigroupNormalCategory in
/-- Semigroup isomorphism `NormalCone C ≃* Semigroup.Cone C` identifying cone multiplication
in `NormalCone C` with `Semigroup.instSemigroupCone`. -/
noncomputable def NormalCone.toSemigroupConeMulEquiv (C : Type u) [SmallCategory C]
    [PartialOrder C] [CategoryWithSubobjects C] [NormalCategory C] :
    NormalCone C ≃*
      @Semigroup.Cone C _ (NormalCategory.toSemigroupNormalCategory C).toSubobjectCategory where
  toEquiv := NormalCone.toSemigroupConeEquiv C
  map_mul' γ η := by
    let f : γ.vertex ⟶ η.vertex := η.component γ.vertex
    have hfac : epiPart f ≫ Semigroup.incl (img_le f) = f := epiPart_comp_incl f
    have hv : Semigroup.im f = img f :=
      Semigroup.im_eq_of_epi_comp_incl (epiPart f) (img_le f) hfac
    have hepi : Semigroup.epiPart f ≫ eqToHom hv = epiPart f :=
      Semigroup.epiPart_eq_of_epi_comp_incl (epiPart f) (img_le f) hfac
    refine Semigroup.Cone.ext_of_vertex_eq hv.symm fun a ↦ ?_
    change (γ.component a ≫ epiPart f) ≫ eqToHom hv.symm =
      γ.component a ≫ Semigroup.epiPart f
    rw [← hepi, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

attribute [local instance] NormalCategory.toSemigroupNormalCategory in
@[simp, grind =]
theorem NormalCone.toSemigroupConeMulEquiv_apply (C : Type u) [SmallCategory C] [PartialOrder C]
    [CategoryWithSubobjects C] [NormalCategory C] (γ : NormalCone C) :
    NormalCone.toSemigroupConeMulEquiv C γ = NormalCone.toSemigroupConeEquiv C γ := by
  rfl

attribute [local instance] NormalCategory.toSemigroupNormalCategory in
@[simp, grind =]
theorem NormalCone.toSemigroupConeMulEquiv_symm_apply (C : Type u) [SmallCategory C]
    [PartialOrder C] [CategoryWithSubobjects C] [NormalCategory C]
    (δ : @Semigroup.Cone C _ (NormalCategory.toSemigroupNormalCategory C).toSubobjectCategory) :
    (NormalCone.toSemigroupConeMulEquiv C).symm δ =
      (NormalCone.toSemigroupConeEquiv C).symm δ := by
  rfl

end CategoryAndConeBridges

/-! ### Principal Left Ideal Category Bridge over Von Neumann Regular Rings -/

section PrincipalLeftIdealBridge

/-- In any associative unital ring `R`, the semigroup principal left ideal `S¹ a` coincides as a
set with the ring left ideal `Ideal.span {a}`. -/
theorem leftPrincipalIdeal_eq_coe_ideal_span {R : Type u} [Ring R] (a : R) :
    Semigroup.leftPrincipalIdeal a = (Ideal.span ({a} : Set R) : Set R) := by
  ext x
  rw [Semigroup.mem_leftPrincipalIdeal_iff, Semigroup.greenLLE_monoid_iff, SetLike.mem_coe,
    Ideal.mem_span_singleton']

/-- Every von Neumann regular ring `R` is a regular multiplicative semigroup. Defined as a plain
`theorem` (not a global `instance`) to prevent typeclass instance diamonds. -/
theorem isRegularSemigroup_of_isVonNeumannRegular (R : Type u) [Ring R]
    [Ring.IsVonNeumannRegular R] : Semigroup.IsRegularSemigroup R :=
  ⟨fun a ↦ let ⟨x, hx⟩ := Ring.IsVonNeumannRegular.exists_mul_self a
    isVonNeumannRegularElem_iff.mpr ⟨x, isInnerInverse_iff.mpr hx⟩⟩

namespace PrincipalLeftIdealCat

variable {R : Type u} [Ring R]

/-- Functor `PrincipalLeftIdealCat R ⥤ Semigroup.LeftIdealCat R` over a von Neumann regular ring
`R`, preserving underlying subsets and right-translation morphisms identically. -/
def toSemigroupLeftIdealCatFunctor [Ring.IsVonNeumannRegular R] :
    PrincipalLeftIdealCat R ⥤ Semigroup.LeftIdealCat R where
  obj I :=
    { carrier := (I.ideal : Set R)
      exists_idempotent' := by
        obtain ⟨a, ha⟩ := I.isPrincipal
        obtain ⟨e, he, hae⟩ := Ring.IsVonNeumannRegular.exists_isIdempotentElem_span_singleton a
        exact ⟨e, he, by rw [ha, hae, leftPrincipalIdeal_eq_coe_ideal_span]⟩ }
  map f := ⟨f.toFun, f.exists_rightMul⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp, grind =]
theorem toSemigroupLeftIdealCatFunctor_obj_carrier [Ring.IsVonNeumannRegular R]
    (I : PrincipalLeftIdealCat R) :
    (toSemigroupLeftIdealCatFunctor.obj I).carrier = (I.ideal : Set R) := by
  rfl

/-- Underlying-element formula for the action of `toSemigroupLeftIdealCatFunctor` on
morphisms. -/
theorem toSemigroupLeftIdealCatFunctor_map_coe [Ring.IsVonNeumannRegular R]
    {I J : PrincipalLeftIdealCat R} (f : I ⟶ J)
    (x : (toSemigroupLeftIdealCatFunctor.obj I).carrier) (y : I.ideal) (hxy : x.1 = (y : R)) :
    ((toSemigroupLeftIdealCatFunctor.map f).toFun x).1 = (f.toFun y : R) := by
  have hx : x.1 ∈ (I.ideal : Set R) := (toSemigroupLeftIdealCatFunctor_obj_carrier I) ▸ x.2
  have hxy' : (⟨x.1, SetLike.mem_coe.mp hx⟩ : I.ideal) = y := Subtype.ext hxy
  change (f.toFun ⟨x.1, SetLike.mem_coe.mp hx⟩ : R) = (f.toFun y : R)
  rw [hxy']

/-- Inverse functor `Semigroup.LeftIdealCat R ⥤ PrincipalLeftIdealCat R` sending `I` to
`⟨Ideal.span {I.gen}, ⟨I.gen, rfl⟩⟩`. -/
noncomputable def fromSemigroupLeftIdealCatFunctor :
    Semigroup.LeftIdealCat R ⥤ PrincipalLeftIdealCat R where
  obj I := ⟨Ideal.span ({I.gen} : Set R), ⟨I.gen, rfl⟩⟩
  map {I J} f :=
    { toFun := fun x ↦
        have hI : (Ideal.span ({I.gen} : Set R) : Set R) = I.carrier := by
          rw [← leftPrincipalIdeal_eq_coe_ideal_span, I.carrier_eq_gen]
        have hJ : J.carrier = (Ideal.span ({J.gen} : Set R) : Set R) := by
          rw [J.carrier_eq_gen, leftPrincipalIdeal_eq_coe_ideal_span]
        have hxI : (x : R) ∈ I.carrier := hI ▸ SetLike.mem_coe.mpr x.2
        ⟨(f.toFun ⟨(x : R), hxI⟩).1, SetLike.mem_coe.mp (hJ ▸ (f.toFun ⟨(x : R), hxI⟩).2)⟩
      exists_rightMul := by
        have hI : (Ideal.span ({I.gen} : Set R) : Set R) = I.carrier := by
          rw [← leftPrincipalIdeal_eq_coe_ideal_span, I.carrier_eq_gen]
        obtain ⟨u, hu⟩ := f.exists_mul_right
        exact ⟨u, fun x ↦ hu ⟨(x : R), hI ▸ SetLike.mem_coe.mpr x.2⟩⟩ }
  map_id _ := hom_ext fun _ ↦ rfl
  map_comp _ _ := hom_ext fun _ ↦ rfl

@[simp, grind =]
theorem fromSemigroupLeftIdealCatFunctor_obj_ideal (I : Semigroup.LeftIdealCat R) :
    (fromSemigroupLeftIdealCatFunctor.obj I).ideal = Ideal.span ({I.gen} : Set R) := by
  rfl

/-- On objects, `fromSemigroupLeftIdealCatFunctor` preserves the underlying carrier subset
of `R`. -/
theorem fromSemigroupLeftIdealCatFunctor_obj_carrier (I : Semigroup.LeftIdealCat R) :
    ((fromSemigroupLeftIdealCatFunctor.obj I).ideal : Set R) = I.carrier := by
  rw [fromSemigroupLeftIdealCatFunctor_obj_ideal, ← leftPrincipalIdeal_eq_coe_ideal_span,
    I.carrier_eq_gen]

/-- Underlying-element formula for the action of `fromSemigroupLeftIdealCatFunctor` on
morphisms. -/
theorem fromSemigroupLeftIdealCatFunctor_map_coe {I J : Semigroup.LeftIdealCat R} (f : I ⟶ J)
    (x : (fromSemigroupLeftIdealCatFunctor.obj I).ideal) (y : I.carrier)
    (hxy : (x : R) = y.1) :
    (Hom.toFun (fromSemigroupLeftIdealCatFunctor.map f) x : R) = (f.toFun y).1 := by
  dsimp only [fromSemigroupLeftIdealCatFunctor]
  exact congrArg (fun z : I.carrier ↦ (f.toFun z).1) (Subtype.ext hxy)

private theorem fromSemigroup_toSemigroup_obj [Ring.IsVonNeumannRegular R]
    (I : PrincipalLeftIdealCat R) :
    fromSemigroupLeftIdealCatFunctor.obj (toSemigroupLeftIdealCatFunctor.obj I) = I := by
  apply PrincipalLeftIdealCat.ext
  apply SetLike.coe_injective
  rw [fromSemigroupLeftIdealCatFunctor_obj_carrier, toSemigroupLeftIdealCatFunctor_obj_carrier]

private theorem toSemigroup_fromSemigroup_obj [Ring.IsVonNeumannRegular R]
    (J : Semigroup.LeftIdealCat R) :
    toSemigroupLeftIdealCatFunctor.obj (fromSemigroupLeftIdealCatFunctor.obj J) = J := by
  apply Semigroup.LeftIdealCat.ext
  rw [toSemigroupLeftIdealCatFunctor_obj_carrier, fromSemigroupLeftIdealCatFunctor_obj_carrier]

attribute [local instance] CategoryWithSubobjects.toSemigroupSubobjectCategory in
/-- Normal-category isomorphism `PrincipalLeftIdealCat R ≅ Semigroup.LeftIdealCat R` over a von
Neumann regular ring `R`. -/
noncomputable def normalCatIsoSemigroupLeftIdealCat [Ring.IsVonNeumannRegular R] :
    @Semigroup.NormalCatIso (PrincipalLeftIdealCat R) (Semigroup.LeftIdealCat R) _ _
      (CategoryWithSubobjects.toSemigroupSubobjectCategory (PrincipalLeftIdealCat R))
      (Semigroup.LeftIdealCat.instSubobjectCategory R) where
  functor := toSemigroupLeftIdealCatFunctor
  inverse := fromSemigroupLeftIdealCatFunctor
  inv_obj_functor := fromSemigroup_toSemigroup_obj
  functor_obj_inv := toSemigroup_fromSemigroup_obj
  inv_map_functor {I J} f := hom_ext fun x ↦ by
    rw [comp_toFun_val, comp_toFun_val, eqToHom_toFun_val]
    have hx :
        (Hom.toFun (eqToHom (fromSemigroup_toSemigroup_obj I).symm) x : R) = (x : R) :=
      eqToHom_toFun_val _ _
    have hxmem : (x : R) ∈ (toSemigroupLeftIdealCatFunctor.obj I).carrier :=
      (toSemigroupLeftIdealCatFunctor_obj_carrier I).symm ▸ SetLike.mem_coe.mpr x.2
    refine (fromSemigroupLeftIdealCatFunctor_map_coe _ _ ⟨(x : R), hxmem⟩ hx).trans ?_
    exact toSemigroupLeftIdealCatFunctor_map_coe f ⟨(x : R), hxmem⟩ x rfl
  functor_map_inv {I J} g := Semigroup.LeftIdealCat.Hom.ext_val fun x ↦ by
    rw [Semigroup.LeftIdealCat.comp_toFun, Semigroup.LeftIdealCat.comp_toFun,
      Semigroup.LeftIdealCat.eqToHom_toFun_coe]
    have hx : ((eqToHom (toSemigroup_fromSemigroup_obj I).symm).toFun x).1 = x.1 :=
      Semigroup.LeftIdealCat.eqToHom_toFun_coe _ _
    have hxmem : x.1 ∈ (fromSemigroupLeftIdealCatFunctor.obj I).ideal :=
      SetLike.mem_coe.mp ((fromSemigroupLeftIdealCatFunctor_obj_carrier I).symm ▸ x.2)
    refine (toSemigroupLeftIdealCatFunctor_map_coe _ _ ⟨x.1, hxmem⟩ hx).trans ?_
    exact fromSemigroupLeftIdealCatFunctor_map_coe g ⟨x.1, hxmem⟩ x rfl
  isInclusionPreserving_functor := ⟨fun {I J} hIJ ↦ by
    have hIJ' : Semigroup.subLE (toSemigroupLeftIdealCatFunctor.obj I)
        (toSemigroupLeftIdealCatFunctor.obj J) := by
      rw [Semigroup.LeftIdealCat.subLE_iff, toSemigroupLeftIdealCatFunctor_obj_carrier,
        toSemigroupLeftIdealCatFunctor_obj_carrier]
      exact fun _ hx ↦ hIJ hx
    refine ⟨hIJ', Semigroup.LeftIdealCat.Hom.ext_val fun x ↦ ?_⟩
    have hxmem : x.1 ∈ I.ideal :=
      SetLike.mem_coe.mp ((toSemigroupLeftIdealCatFunctor_obj_carrier I) ▸ x.2)
    exact (toSemigroupLeftIdealCatFunctor_map_coe (incl hIJ) x ⟨x.1, hxmem⟩ rfl).trans rfl⟩
  isInclusionPreserving_inverse := ⟨fun {I J} hIJ ↦ by
    have hIJ' : fromSemigroupLeftIdealCatFunctor.obj I ≤ fromSemigroupLeftIdealCatFunctor.obj J :=
      fun _ hx ↦
        SetLike.mem_coe.mp ((fromSemigroupLeftIdealCatFunctor_obj_carrier J).symm ▸
          hIJ ((fromSemigroupLeftIdealCatFunctor_obj_carrier I) ▸ SetLike.mem_coe.mpr hx))
    refine ⟨hIJ', hom_ext fun x ↦ ?_⟩
    have hxmem : (x : R) ∈ I.carrier :=
      (fromSemigroupLeftIdealCatFunctor_obj_carrier I) ▸ SetLike.mem_coe.mpr x.2
    exact (fromSemigroupLeftIdealCatFunctor_map_coe (Semigroup.incl hIJ) x
      ⟨(x : R), hxmem⟩ rfl).trans rfl⟩

attribute [local instance] CategoryWithSubobjects.toSemigroupSubobjectCategory in
@[simp]
theorem normalCatIsoSemigroupLeftIdealCat_functor [Ring.IsVonNeumannRegular R] :
    (normalCatIsoSemigroupLeftIdealCat (R := R)).functor = toSemigroupLeftIdealCatFunctor := by
  rfl

attribute [local instance] CategoryWithSubobjects.toSemigroupSubobjectCategory in
@[simp]
theorem normalCatIsoSemigroupLeftIdealCat_inverse [Ring.IsVonNeumannRegular R] :
    (normalCatIsoSemigroupLeftIdealCat (R := R)).inverse = fromSemigroupLeftIdealCatFunctor := by
  rfl

/-- Explicit categorical equivalence `PrincipalLeftIdealCat R ≌ Semigroup.LeftIdealCat R` over a
von Neumann regular ring `R`. -/
noncomputable def equivSemigroupLeftIdealCat [Ring.IsVonNeumannRegular R] :
    PrincipalLeftIdealCat R ≌ Semigroup.LeftIdealCat R where
  functor := toSemigroupLeftIdealCatFunctor
  inverse := fromSemigroupLeftIdealCatFunctor
  unitIso := NatIso.ofComponents (fun I ↦ eqToIso (fromSemigroup_toSemigroup_obj I).symm)
    fun {I _} f ↦ hom_ext fun x ↦ by
      simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map, eqToIso.hom,
        comp_toFun_val, eqToHom_toFun_val]
      have hx :
          (Hom.toFun (eqToHom (fromSemigroup_toSemigroup_obj I).symm) x : R) = (x : R) :=
        eqToHom_toFun_val _ _
      have hxmem : (x : R) ∈ (toSemigroupLeftIdealCatFunctor.obj I).carrier :=
        (toSemigroupLeftIdealCatFunctor_obj_carrier I).symm ▸ SetLike.mem_coe.mpr x.2
      exact ((fromSemigroupLeftIdealCatFunctor_map_coe _ _ ⟨(x : R), hxmem⟩ hx).trans
        (toSemigroupLeftIdealCatFunctor_map_coe f ⟨(x : R), hxmem⟩ x rfl)).symm
  counitIso := NatIso.ofComponents (fun J ↦ eqToIso (toSemigroup_fromSemigroup_obj J))
    fun {I _} g ↦ Semigroup.LeftIdealCat.Hom.ext_val fun x ↦ by
      simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map, eqToIso.hom,
        Semigroup.LeftIdealCat.comp_toFun, Semigroup.LeftIdealCat.eqToHom_toFun_coe]
      have hx : ((eqToHom (toSemigroup_fromSemigroup_obj I)).toFun x).1 = x.1 :=
        Semigroup.LeftIdealCat.eqToHom_toFun_coe _ _
      have hxmem : x.1 ∈ (fromSemigroupLeftIdealCatFunctor.obj I).ideal :=
        SetLike.mem_coe.mp (by rw [← toSemigroupLeftIdealCatFunctor_obj_carrier]; exact x.2)
      exact (toSemigroupLeftIdealCatFunctor_map_coe _ x ⟨x.1, hxmem⟩ rfl).trans
        (fromSemigroupLeftIdealCatFunctor_map_coe g ⟨x.1, hxmem⟩ _ hx.symm)
  functor_unitIso_comp I := Semigroup.LeftIdealCat.Hom.ext_val fun x ↦ by
    simp only [Functor.id_obj, Functor.comp_obj, NatIso.ofComponents_hom_app, eqToIso.hom,
      Semigroup.LeftIdealCat.comp_toFun, Semigroup.LeftIdealCat.eqToHom_toFun_coe,
      Semigroup.LeftIdealCat.id_toFun]
    have hxmem : x.1 ∈ I.ideal :=
      SetLike.mem_coe.mp ((toSemigroupLeftIdealCatFunctor_obj_carrier I) ▸ x.2)
    exact (toSemigroupLeftIdealCatFunctor_map_coe _ x ⟨x.1, hxmem⟩ rfl).trans
      (eqToHom_toFun_val _ _)

@[simp]
theorem equivSemigroupLeftIdealCat_functor [Ring.IsVonNeumannRegular R] :
    (equivSemigroupLeftIdealCat (R := R)).functor = toSemigroupLeftIdealCatFunctor := by
  rfl

@[simp]
theorem equivSemigroupLeftIdealCat_inverse [Ring.IsVonNeumannRegular R] :
    (equivSemigroupLeftIdealCat (R := R)).inverse = fromSemigroupLeftIdealCatFunctor := by
  rfl

/-- Over any ring `R`, if `d * c * d = d`, then `(rhoCone d).component (span (d * c))` is an
isomorphism, lifting `rhoCone d` to a `NormalCone`. -/
theorem rhoCone_exists_isIso_of_regular {d : R} (hd : ∃ x : R, d * x * d = d) :
    ∃ I : PrincipalLeftIdealCat R, IsIso ((rhoCone d).component I) := by
  obtain ⟨c, hc⟩ := hd
  have hmem : (d * c) * d ∈ Ideal.span ({d} : Set R) :=
    Ideal.mem_span_singleton'.mpr ⟨d * c, rfl⟩
  have hcomp : (rhoCone d).component (span (d * c)) = rho (d * c) d d hmem :=
    hom_ext fun _ ↦ rfl
  refine ⟨span (d * c), ?_⟩
  rw [hcomp]
  change IsIso (rho (d * c) d d hmem)
  rw [isIso_rho_iff]
  exact ⟨Semigroup.greenR_monoid_iff.mpr ⟨⟨c, by rw [hc]⟩, ⟨d, rfl⟩⟩, by rw [hc]⟩

/-- Normal-cone lift `rhoNormalCone d` of `rhoCone d` over a von Neumann regular ring `R`. -/
def rhoNormalCone [Ring.IsVonNeumannRegular R] (d : R) : NormalCone (PrincipalLeftIdealCat R) where
  toCone := (rhoCone d).toCone
  exists_isIso := rhoCone_exists_isIso_of_regular (Ring.IsVonNeumannRegular.exists_mul_self d)

@[simp, grind =]
theorem rhoNormalCone_toProperCone [Ring.IsVonNeumannRegular R] (d : R) :
    (rhoNormalCone d).toProperCone = rhoCone d := by
  rfl

/-- The underlying `Cone` of `rhoNormalCone d` equals `(rhoCone d).toCone`. -/
@[grind =]
theorem rhoNormalCone_toCone [Ring.IsVonNeumannRegular R] (d : R) :
    (rhoNormalCone d).toCone = (rhoCone d).toCone := by
  rfl

@[simp, grind =]
theorem rhoNormalCone_vertex [Ring.IsVonNeumannRegular R] (d : R) :
    (rhoNormalCone d).vertex = span d := by
  rfl

@[simp, grind =]
theorem rhoNormalCone_component_val [Ring.IsVonNeumannRegular R] (d : R)
    (I : PrincipalLeftIdealCat R) (x : I.ideal) :
    (Hom.toFun ((rhoNormalCone d).component I) x : R) = (x : R) * d := by
  rfl

attribute [local instance] CategoryWithSubobjects.toSemigroupSubobjectCategory
  isRegularSemigroup_of_isVonNeumannRegular in
/-- Under `NormalCone.toSemigroupConeEquiv` followed by
`normalCatIsoSemigroupLeftIdealCat.mapCone`, `rhoNormalCone d` maps to
`Semigroup.principalCone d`. -/
theorem mapCone_rhoNormalCone [Ring.IsVonNeumannRegular R] (d : R) :
    normalCatIsoSemigroupLeftIdealCat.mapCone
        (NormalCone.toSemigroupConeEquiv (PrincipalLeftIdealCat R) (rhoNormalCone d)) =
      Semigroup.principalCone d := by
  let e := normalCatIsoSemigroupLeftIdealCat (R := R)
  let γ := NormalCone.toSemigroupConeEquiv (PrincipalLeftIdealCat R) (rhoNormalCone d)
  have hv : (e.mapCone γ).vertex = (Semigroup.principalCone d).vertex := by
    apply Semigroup.LeftIdealCat.ext
    rw [Semigroup.NormalCatIso.mapCone_vertex, Semigroup.principalCone_vertex,
      Semigroup.LeftIdealCat.idealObj_carrier, normalCatIsoSemigroupLeftIdealCat_functor,
      NormalCone.toSemigroupConeEquiv_apply_vertex, rhoNormalCone_vertex,
      toSemigroupLeftIdealCatFunctor_obj_carrier, span_ideal, leftPrincipalIdeal_eq_coe_ideal_span]
  refine Semigroup.Cone.ext_of_vertex_eq hv fun J ↦ Semigroup.LeftIdealCat.Hom.ext_val fun x ↦ ?_
  rw [Semigroup.LeftIdealCat.comp_toFun, Semigroup.LeftIdealCat.eqToHom_toFun_coe,
    Semigroup.NormalCatIso.mapCone_app, Semigroup.LeftIdealCat.comp_toFun]
  have hx0 : ((eqToHom (e.functor_obj_inv J).symm).toFun x).1 = x.1 :=
    Semigroup.LeftIdealCat.eqToHom_toFun_coe _ _
  have hmem : x.1 ∈ (fromSemigroupLeftIdealCatFunctor.obj J).ideal :=
    SetLike.mem_coe.mp ((fromSemigroupLeftIdealCatFunctor_obj_carrier J).symm ▸ x.2)
  have hmap := toSemigroupLeftIdealCatFunctor_map_coe
    ((rhoNormalCone d).component (e.inverse.obj J))
    ((eqToHom (e.functor_obj_inv J).symm).toFun x) ⟨x.1, hmem⟩ hx0
  rw [Semigroup.principalCone_app_toFun_coe]
  exact hmap.trans (rhoNormalCone_component_val d (e.inverse.obj J) ⟨x.1, hmem⟩)

attribute [local instance] NormalCategory.toSemigroupNormalCategory
  isRegularSemigroup_of_isVonNeumannRegular in
/-- Under the cone semigroup isomorphism `toSemigroupConeMulEquiv` followed by
`normalCatIsoSemigroupLeftIdealCat.coneMulEquiv`, `rhoNormalCone d` maps to
`Semigroup.principalCone d`. -/
theorem coneMulEquiv_rhoNormalCone [Ring.IsVonNeumannRegular R] (d : R) :
    Semigroup.NormalCatIso.coneMulEquiv normalCatIsoSemigroupLeftIdealCat
        (NormalCone.toSemigroupConeMulEquiv (PrincipalLeftIdealCat R) (rhoNormalCone d)) =
      Semigroup.principalCone d := by
  rw [Semigroup.NormalCatIso.coneMulEquiv_apply, NormalCone.toSemigroupConeMulEquiv_apply]
  exact mapCone_rhoNormalCone d

attribute [local instance] NormalCategory.toSemigroupNormalCategory
  isRegularSemigroup_of_isVonNeumannRegular in
/-- Multiplication of lifted `rhoNormalCone`s agrees with ring multiplication:
`rhoNormalCone a * rhoNormalCone b = rhoNormalCone (a * b)`. -/
@[simp, grind =]
theorem rhoNormalCone_mul [Ring.IsVonNeumannRegular R] (a b : R) :
    rhoNormalCone a * rhoNormalCone b = rhoNormalCone (a * b) := by
  apply (NormalCone.toSemigroupConeMulEquiv (PrincipalLeftIdealCat R)).injective
  apply (Semigroup.NormalCatIso.coneMulEquiv normalCatIsoSemigroupLeftIdealCat).injective
  rw [map_mul, map_mul, coneMulEquiv_rhoNormalCone, coneMulEquiv_rhoNormalCone,
    coneMulEquiv_rhoNormalCone, Semigroup.principalCone_mul]

/-- Over a von Neumann regular ring `R`, `rhoCone a * rhoCone b = rhoCone (a * b)` deduced via
the semigroup bridge. -/
theorem rhoCone_mul_via_semigroup [Ring.IsVonNeumannRegular R] (a b : R) :
    rhoCone a * rhoCone b = rhoCone (a * b) := by
  have h := congrArg NormalCone.toProperCone (rhoNormalCone_mul a b)
  simpa only [NormalCone.toProperCone_mul, rhoNormalCone_toProperCone] using h

end PrincipalLeftIdealCat

end PrincipalLeftIdealBridge

end Papers.arxiv_1908_05074
