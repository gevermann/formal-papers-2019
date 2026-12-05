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

public import PaperLib.Order.Lattice.PrimeCongruence
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Order.Disjoint
public import Mathlib.Order.LatticeIntervals
public import Mathlib.Order.Minimal
public import Papers.arxiv_1908_05074.ProperCategories

/-!
# RR-Proper Categories and the Ring of Proper Cones

This module formalizes the additive and ring-theoretic structure on proper cones in an `RR`-proper
category from Sreejamol P. R. and P. G. Romeo, *Ideal categories of rings and the ring of cones*
(`arXiv:1908.05074v1`), under standard Lean axioms.

Given a preadditive proper category `C` whose subobject poset is a relatively complemented lattice
in which every nonempty bounded-above subset has a maximal element (`RRProperCategory C`), we
establish:
- uniqueness of the zero object `zeroObj C` and the fact that it is the least element of the
  subobject lattice (`le_of_isZero`, `zeroObj_le`);
- existence and uniqueness of the greatest image subobject `γ.maxImg ≤ γ.vertex` among all
  component images `{img (γ(a)) | a : C}` of an arbitrary cone `γ : Cone C`;
- retraction-independent reduction `γ.reduce : ProperCone C` (`γ*`) of any cone `γ : Cone C` to a
  proper cone with vertex `γ.maxImg`, agreeing with `γ.reduceOfRetraction e he` for every splitting
  retraction `e : γ.vertex ⟶ γ.maxImg`, fixing proper cones (`ProperCone.toCone_reduce`), and
  invariant under post-composing with subobject inclusions (`Cone.star_incl_reduce`);
- image preservation `img (γ.reduce.component a) = img (γ.component a)`, characterization of
  epimorphic components of `γ.reduce`, and compatibility
  `(ρ.toCone.star (η.component ρ.vertex)).reduce = ρ * η.reduce` between cone composition and
  proper-cone multiplication;
- the cone sum `γ.osum δ : Cone C` (`γ ⊕ δ`) with vertex `γ.vertex ⊔ δ.vertex`, proper-cone
  addition `γ + δ = (γ.osum δ).reduce`, the additive abelian group structure
  `AddCommGroup (ProperCone C)`, and left and right distributivity of cone multiplication over
  cone addition, yielding `NonUnitalRing (ProperCone C)` unconditionally and `Ring (ProperCone C)`
  whenever `C` has a greatest object `⊤` (equivalently when `Set.univ : Set C` is bounded above).

## Main declarations

- `Papers.arxiv_1908_05074.PreadditiveProperCategory`,
  `Papers.arxiv_1908_05074.isRelativelyComplemented_iff_complementedLattice_Icc`,
  `Papers.arxiv_1908_05074.RRProperCategory`,
  `Papers.arxiv_1908_05074.RRProperCategory.isRelativelyComplemented`: preadditive proper
  categories, interval-complementation equivalence for `IsRelativelyComplemented`, and
  `RR`-proper categories.
- `Papers.arxiv_1908_05074.le_of_isZero`, `Papers.arxiv_1908_05074.zeroObj`,
  `Papers.arxiv_1908_05074.isZero_zeroObj`, `Papers.arxiv_1908_05074.zeroObj_le`,
  `Papers.arxiv_1908_05074.img_zero_hom`: zero objects as bottom elements in categories with
  split subobject inclusions and image of zero morphisms.
- `Papers.arxiv_1908_05074.Cone.imgSet`, `Papers.arxiv_1908_05074.Cone.maxImg`,
  `Papers.arxiv_1908_05074.Cone.existsUnique_isGreatest_imgSet`: the set of component images of
  a cone and its unique maximum element `d₀ ≤ d`.
- `Papers.arxiv_1908_05074.Cone.component_comp_retraction_maxImg`,
  `Papers.arxiv_1908_05074.Cone.reduceOfRetraction`, `Papers.arxiv_1908_05074.Cone.reduce`,
  `Papers.arxiv_1908_05074.Cone.reduceOfRetraction_eq_reduce`,
  `Papers.arxiv_1908_05074.Cone.reduce_component_comp_incl`,
  `Papers.arxiv_1908_05074.Cone.star_incl_reduce`,
  `Papers.arxiv_1908_05074.ProperCone.toCone_reduce`: proper-cone reduction `γ*`, retraction
  independence, factorization through `γ.vertex`, post-inclusion invariance, and idempotence.
- `Papers.arxiv_1908_05074.Cone.img_reduce_component`,
  `Papers.arxiv_1908_05074.Cone.epiPart_reduce_component`,
  `Papers.arxiv_1908_05074.Cone.epi_reduce_component_iff`,
  `Papers.arxiv_1908_05074.ProperCone.mul_toCone_reduce`,
  `Papers.arxiv_1908_05074.ProperCone.compCone`,
  `Papers.arxiv_1908_05074.ProperCone.star_component_reduce`: epimorphic components of `γ*` and
  compatibility of reduction with cone composition.
- `Papers.arxiv_1908_05074.ProperCone.osum`, `Papers.arxiv_1908_05074.ProperCone.instAdd`,
  `Papers.arxiv_1908_05074.ProperCone.osum_component_of_vertex_eq`,
  `Papers.arxiv_1908_05074.ProperCone.zeroCone`, `Papers.arxiv_1908_05074.ProperCone.neg`,
  `Papers.arxiv_1908_05074.ProperCone.instAddCommGroup`: cone direct sum `γ ⊕ δ`, proper-cone
  addition, and the additive abelian group of proper cones.
- `Papers.arxiv_1908_05074.ProperCone.left_distrib`,
  `Papers.arxiv_1908_05074.ProperCone.right_distrib`,
  `Papers.arxiv_1908_05074.ProperCone.instNonUnitalRing`,
  `Papers.arxiv_1908_05074.ProperCone.instRing`,
  `Papers.arxiv_1908_05074.ProperCone.exists_mul_identity_iff_bddAbove_univ`: distributivity,
  associative ring structure on `ProperCone C`, and characterization of multiplicative identity via
  upper boundedness of `C`.

## Source correspondence

All references below point to `main.tex` (`arXiv:1908.05074v1`):
- Section 3, Definition 5 (lines 166–174): `PreadditiveProperCategory`,
  `IsRelativelyComplemented`, `isRelativelyComplemented_iff_complementedLattice_Icc`,
  `RRProperCategory`, `RRProperCategory.isRelativelyComplemented`.
- Section 3, Proposition 3 (lines 216–225): `Cone.imgSet`, `Cone.existsUnique_isGreatest_imgSet`,
  `Cone.maxImg`, `Cone.maxImg_le_vertex`, `Cone.img_le_maxImg`.
- Section 3, Lemma 2 (lines 226–246): `Cone.component_comp_retraction_maxImg`,
  `Cone.reduceOfRetraction`, `Cone.reduce`, `Cone.reduceOfRetraction_eq_reduce`.
- Section 3, Remark 1 (line 247): `ProperCone.toCone_maxImg`, `ProperCone.toCone_reduce`.
- Section 3, Lemma 3 (lines 249–251): `Cone.img_reduce_component`, `Cone.epiPart_reduce_component`,
  `Cone.epi_reduce_component_iff`, `Cone.exists_epi_reduce_component`.
- Section 3, Lemma 4 (lines 255–269): `ProperCone.mul_toCone_reduce`, `ProperCone.compCone`,
  `ProperCone.star_component_reduce`, `ProperCone.compCone_reduce`.
- Section 3, Lemma 5 (lines 270–286): `ProperCone.osum`.
- Section 3, Corollary 1 (lines 287–289): `ProperCone.osum_component_of_vertex_eq`,
  `ProperCone.osum_component_of_vertex_eq_same`.
- Section 3, Definition 6 (lines 290–292): `ProperCone.instAdd`, `ProperCone.add_def`,
  `ProperCone.add_vertex`, `ProperCone.add_component`.
- Section 3, Lemma 6 (lines 293–344): `ProperCone.zeroCone`, `ProperCone.instZero`,
  `ProperCone.neg`, `ProperCone.instNeg`, `ProperCone.instAddCommGroup`.
- Section 3, Theorem 3 (lines 345–369): `ProperCone.left_distrib`, `ProperCone.right_distrib`,
  `ProperCone.instNonUnitalRing`, `ProperCone.instRing`,
  `ProperCone.exists_mul_identity_iff_bddAbove_univ`.

## Formalization Notes

- In Section 3, Definition 5(2) (`main.tex` lines 171–172), the text writes "every subset of the
  object set which has an upper bound contains a unique maximal element". For arbitrary subsets of
  a lattice that is not a chain, a two-element incomparable pair `{a, b}` is bounded above by
  `a ⊔ b` yet has two distinct maximal elements `a` and `b`; uniqueness holds for join-directed
  subsets such as the image set `X = {img (γ(a)) | a ∈ v𝒞}` in Proposition 3 (`main.tex`
  lines 219–223). In agreement with Section 4 (`main.tex` line 436, "any set of principal ideals
  which is bounded above has a maximal element"), `RRProperCategory.exists_maximal_of_bddAbove`
  requires every nonempty bounded-above subset to have a maximal element.
- In Section 3, Lemma 3 (`main.tex` lines 249–251), the claim `(γ*(a))^o = γ*(a)` for all `a`
  asserts that every component `γ*(a) : a ⟶ d₀` of the reduced proper cone `γ*` is an epimorphism.
  Since `img (γ*(a)) = img (γ(a))`, at `a = zeroObj C` one has `img (γ*(0)) = zeroObj C`, which
  differs from `d₀` whenever `γ` is nonzero; thus `γ*(a)` is an epimorphism if and only if
  `img (γ(a)) = γ.maxImg` (`Cone.epi_reduce_component_iff`), while `(γ*(a))^o = γ(a)^o` holds for
  every `a` (`Cone.epiPart_reduce_component`). The downstream applications in Lemma 4 and Theorem 3
  hold unconditionally via `ProperCone.star_component_reduce`.
- In Section 3, Theorem 3 (`main.tex` lines 345–347, cf. line 63 where rings are assumed unital),
  `ProperCone C` is unconditionally an associative `NonUnitalRing` (`ProperCone.instNonUnitalRing`),
  and admits a two-sided multiplicative identity (giving `Ring (ProperCone C)`,
  `ProperCone.instRing`) if and only if `Set.univ : Set C` is bounded above, equivalently `C` has a
  greatest object `⊤` (`ProperCone.exists_mul_identity_iff_bddAbove_univ`). For ideal categories of
  a unital ring `R`, `R` itself is the top principal ideal (`main.tex` line 436).
-/

@[expose] public section

namespace Papers.arxiv_1908_05074

open CategoryTheory

universe u

/-! ### Preadditive proper categories, relatively complemented lattices, and RR-proper categories -/

/-- A preadditive proper category is a small category with subobjects that is both a preadditive
category with a zero object and a proper category. -/
class PreadditiveProperCategory (C : Type u) [SmallCategory C] [Preadditive C]
    [PartialOrder C] [CategoryWithSubobjects C] : Prop
    extends IsPreadditiveWithZero C, ProperCategory C

/-- A lattice `L` is relatively complemented (`IsRelativelyComplemented`) if and only if every
nonempty closed interval `Set.Icc a b` (`a ≤ b`) is a complemented bounded lattice. -/
theorem isRelativelyComplemented_iff_complementedLattice_Icc {L : Type*} [Lattice L] :
    IsRelativelyComplemented L ↔
      ∀ (a b : L) [Fact (a ≤ b)], ComplementedLattice (Set.Icc a b) := by
  rw [isRelativelyComplemented_iff]
  refine ⟨fun h a b _ ↦ ⟨fun ⟨x, hax, hxb⟩ ↦ ?_⟩, fun h {a b x} hax hxb ↦ ?_⟩
  · obtain ⟨y, hay, hyb, hinf, hsup⟩ := h hax hxb
    exact ⟨⟨y, hay, hyb⟩, Set.Icc.isCompl_iff.mpr ⟨hinf, hsup⟩⟩
  · have : Fact (a ≤ b) := ⟨hax.trans hxb⟩
    obtain ⟨⟨y, hay, hyb⟩, hy⟩ := (h a b).exists_isCompl ⟨x, hax, hxb⟩
    exact ⟨y, hay, hyb, Set.Icc.isCompl_iff.mp hy⟩

/-- An `RR`-proper category is a preadditive proper category whose subobject poset is a relatively
complemented lattice in which every nonempty bounded-above subset of objects admits a maximal
element. -/
class RRProperCategory (C : Type u) [SmallCategory C] [Preadditive C]
    [Lattice C] [CategoryWithSubobjects C] : Prop
    extends PreadditiveProperCategory C where
  /-- The subobject lattice of `C` is relatively complemented. -/
  rel_complemented : IsRelativelyComplemented C
  /-- Every nonempty bounded-above subset of objects contains at least one maximal element. -/
  exists_maximal_of_bddAbove :
    ∀ (S : Set C), S.Nonempty → BddAbove S → ∃ m : C, Maximal (· ∈ S) m

/-- The subobject lattice of an `RR`-proper category `C` is relatively complemented. -/
theorem RRProperCategory.isRelativelyComplemented (C : Type u) [SmallCategory C] [Preadditive C]
    [Lattice C] [CategoryWithSubobjects C] [RRProperCategory C] :
    IsRelativelyComplemented C :=
  RRProperCategory.rel_complemented

/-! ### Zero objects as least subobjects -/

section ZeroObjectOrder

/-- In a category with a lattice of subobjects and split inclusions, any zero object `z` is less
than or equal to every object `x`. -/
theorem le_of_isZero {C : Type u} [SmallCategory C] [Lattice C] [CategoryWithSubobjects C]
    [HasSplitInclusions C] {z : C} (hz : Limits.IsZero z) (x : C) : z ≤ x := by
  have hmz : z ⊓ x ≤ z := inf_le_left
  have hcomp : retraction hmz ≫ incl hmz = incl (le_refl z) := hz.eq_of_src _ _
  exact (CategoryWithSubobjects.of_comp_incl hmz (le_refl z) hcomp).1.trans inf_le_right

/-- In a category with a lattice of subobjects and split inclusions, a zero object is unique as an
object (not merely up to isomorphism). -/
theorem eq_of_isZero {C : Type u} [SmallCategory C] [Lattice C] [CategoryWithSubobjects C]
    [HasSplitInclusions C] {z₁ z₂ : C} (hz₁ : Limits.IsZero z₁) (hz₂ : Limits.IsZero z₂) :
    z₁ = z₂ :=
  (le_of_isZero hz₁ z₂).antisymm (le_of_isZero hz₂ z₁)

/-- Every morphism into a zero object is an epimorphism. -/
theorem epi_to_isZero {C : Type u} [SmallCategory C] {a z : C} (hz : Limits.IsZero z)
    (f : a ⟶ z) : Epi f :=
  hz.epi f

/-- In a preadditive category with subobjects, any inclusion out of a zero object equals the zero
morphism. -/
theorem incl_of_isZero_eq_zero {C : Type u} [SmallCategory C] [Preadditive C] [PartialOrder C]
    [CategoryWithSubobjects C] {z a : C} (hz : Limits.IsZero z) (hza : z ≤ a) :
    incl hza = (0 : z ⟶ a) :=
  hz.eq_of_src (incl hza) 0

/-- The unique zero object of an `RR`-proper category `C`. -/
noncomputable def zeroObj (C : Type u) [SmallCategory C] [Preadditive C] [Lattice C]
    [CategoryWithSubobjects C] [RRProperCategory C] : C :=
  (inferInstance : Limits.HasZeroObject C).zero.choose

section RRZeroObjAPI

variable {C : Type u} [SmallCategory C] [Preadditive C] [Lattice C] [CategoryWithSubobjects C]
  [RRProperCategory C]

/-- `zeroObj C` is a zero object in `C`. -/
theorem isZero_zeroObj : Limits.IsZero (zeroObj C) :=
  (inferInstance : Limits.HasZeroObject C).zero.choose_spec

/-- The zero object `zeroObj C` is the least element of the subobject lattice of `C`. -/
theorem zeroObj_le (a : C) : zeroObj C ≤ a :=
  le_of_isZero isZero_zeroObj a

/-- Any zero object in an `RR`-proper category `C` equals `zeroObj C`. -/
theorem eq_zeroObj_of_isZero {z : C} (hz : Limits.IsZero z) : z = zeroObj C :=
  eq_of_isZero hz isZero_zeroObj

/-- Characterization of zero objects in an `RR`-proper category via `zeroObj C`. -/
@[simp, grind =]
theorem isZero_iff_eq_zeroObj {z : C} : Limits.IsZero z ↔ z = zeroObj C :=
  ⟨eq_zeroObj_of_isZero, fun h ↦ h ▸ isZero_zeroObj⟩

/-- The `OrderBot` structure on an `RR`-proper category `C` with bottom element `zeroObj C`. Kept
as an explicit definition rather than a global instance so concrete categories already carrying an
`OrderBot` instance do not incur an instance diamond. -/
@[reducible]
noncomputable def RRProperCategory.toOrderBot : OrderBot C where
  bot := zeroObj C
  bot_le := zeroObj_le

/-- Every inclusion out of `zeroObj C` is the zero morphism. -/
theorem incl_zeroObj_eq_zero (a : C) : incl (zeroObj_le a) = (0 : zeroObj C ⟶ a) :=
  incl_of_isZero_eq_zero isZero_zeroObj (zeroObj_le a)

/-- In an `RR`-proper category, the image of any zero morphism `0 : a ⟶ b` is `zeroObj C`. -/
@[simp, grind =]
theorem img_zero_hom {a b : C} : img (0 : a ⟶ b) = zeroObj C :=
  img_eq_of_isCanonicalFactorization (hc := zeroObj_le b) (q := (0 : a ⟶ zeroObj C))
    (isCanonicalFactorization_iff.mpr ⟨epi_to_isZero isZero_zeroObj 0, Limits.zero_comp⟩)

end RRZeroObjAPI

end ZeroObjectOrder

/-! ### Maximum image subobject of a cone -/

section MaxImg

namespace Cone

section ImgSet

variable {C : Type u} [SmallCategory C] [PartialOrder C] [CategoryWithSubobjects C]
  [HasCanonicalFactorizations C]

/-- The set `X = {img (γ(a)) | a : C}` of image subobjects of all components of a cone `γ`. -/
noncomputable def imgSet (γ : Cone C) : Set C :=
  Set.range (fun a : C ↦ img (γ.component a))

theorem imgSet_def (γ : Cone C) : γ.imgSet = Set.range (fun a : C ↦ img (γ.component a)) := rfl

@[simp, grind =]
theorem mem_imgSet_iff (γ : Cone C) (x : C) :
    x ∈ γ.imgSet ↔ ∃ a : C, img (γ.component a) = x := Iff.rfl

/-- The image `img (γ.component a)` of every component of a cone `γ` lies in `γ.imgSet`. -/
theorem img_component_mem_imgSet (γ : Cone C) (a : C) : img (γ.component a) ∈ γ.imgSet :=
  ⟨a, rfl⟩

/-- The component image set `γ.imgSet` of any cone `γ` is bounded above by `γ.vertex`. -/
theorem bddAbove_imgSet (γ : Cone C) : BddAbove γ.imgSet :=
  ⟨γ.vertex, by rintro _ ⟨a, rfl⟩; exact img_le (γ.component a)⟩

end ImgSet

section RRMaxImg

variable {C : Type u} [SmallCategory C] [Preadditive C] [Lattice C] [CategoryWithSubobjects C]
  [RRProperCategory C]

/-- For every cone `γ` in an `RR`-proper category `C`, the set `γ.imgSet` of component images
possesses a unique greatest element `d₀`, and `d₀ ≤ γ.vertex`. -/
theorem existsUnique_isGreatest_imgSet (γ : Cone C) :
    ∃! d₀ : C, IsGreatest γ.imgSet d₀ := by
  have hne : γ.imgSet.Nonempty := ⟨img (γ.component (zeroObj C)), zeroObj C, rfl⟩
  obtain ⟨d₀, hd₀⟩ := RRProperCategory.exists_maximal_of_bddAbove γ.imgSet hne γ.bddAbove_imgSet
  obtain ⟨b, hb⟩ : ∃ b : C, img (γ.component b) = d₀ := hd₀.1
  have hgreat : IsGreatest γ.imgSet d₀ := by
    refine ⟨hd₀.1, ?_⟩
    rintro _ ⟨a, rfl⟩
    have hba_b : d₀ ≤ img (γ.component (b ⊔ a)) := by
      rw [← hb, ← γ.incl_comp (le_sup_left : b ≤ b ⊔ a)]
      exact img_comp_le (incl le_sup_left) (γ.component (b ⊔ a))
    have hba_eq : img (γ.component (b ⊔ a)) ≤ d₀ :=
      hd₀.2 (γ.img_component_mem_imgSet (b ⊔ a)) hba_b
    have hba_a : img (γ.component a) ≤ img (γ.component (b ⊔ a)) := by
      rw [← γ.incl_comp (le_sup_right : a ≤ b ⊔ a)]
      exact img_comp_le (incl le_sup_right) (γ.component (b ⊔ a))
    exact hba_a.trans hba_eq
  exact ⟨d₀, hgreat, fun d₁ hd₁ ↦ (hgreat.2 hd₁.1).antisymm (hd₁.2 hgreat.1)⟩

/-- The unique greatest element `d₀ = max {img (γ(a)) | a : C}` of `γ.imgSet`. -/
noncomputable def maxImg (γ : Cone C) : C :=
  γ.existsUnique_isGreatest_imgSet.choose

/-- `γ.maxImg` is the greatest element of `γ.imgSet`. -/
theorem isGreatest_maxImg (γ : Cone C) : IsGreatest γ.imgSet γ.maxImg :=
  γ.existsUnique_isGreatest_imgSet.choose_spec.1

/-- `γ.maxImg` belongs to `γ.imgSet`. -/
theorem maxImg_mem_imgSet (γ : Cone C) : γ.maxImg ∈ γ.imgSet :=
  γ.isGreatest_maxImg.1

/-- Some object `a : C` realizes `img (γ.component a) = γ.maxImg`. -/
theorem exists_img_eq_maxImg (γ : Cone C) : ∃ a : C, img (γ.component a) = γ.maxImg :=
  γ.maxImg_mem_imgSet

/-- Every component image `img (γ.component a)` is bounded above by `γ.maxImg`. -/
theorem img_le_maxImg (γ : Cone C) (a : C) : img (γ.component a) ≤ γ.maxImg :=
  γ.isGreatest_maxImg.2 (γ.img_component_mem_imgSet a)

/-- The maximum component image `γ.maxImg` is a subobject of the vertex `γ.vertex`. -/
theorem maxImg_le_vertex (γ : Cone C) : γ.maxImg ≤ γ.vertex := by
  obtain ⟨a, ha⟩ := γ.exists_img_eq_maxImg
  exact ha ▸ img_le (γ.component a)

/-- Universal upper-bound property of `γ.maxImg`. -/
@[grind =]
theorem maxImg_le_iff {γ : Cone C} {d : C} :
    γ.maxImg ≤ d ↔ ∀ a : C, img (γ.component a) ≤ d :=
  ⟨fun h a ↦ (γ.img_le_maxImg a).trans h,
   fun h ↦ let ⟨a, ha⟩ := γ.exists_img_eq_maxImg; ha ▸ h a⟩

/-- Uniqueness of `γ.maxImg` as the greatest element of `γ.imgSet`. -/
theorem maxImg_eq_of_isGreatest {γ : Cone C} {d₀ : C} (h : IsGreatest γ.imgSet d₀) :
    γ.maxImg = d₀ :=
  (γ.existsUnique_isGreatest_imgSet.choose_spec.2 d₀ h).symm

/-- Combined existence, uniqueness, and vertex-bound form: there exists a unique `d₀ ≤ γ.vertex`
that is the greatest element of `γ.imgSet`. -/
theorem existsUnique_isGreatest_imgSet_and_le_vertex (γ : Cone C) :
    ∃! d₀ : C, IsGreatest γ.imgSet d₀ ∧ d₀ ≤ γ.vertex :=
  ⟨γ.maxImg, ⟨γ.isGreatest_maxImg, γ.maxImg_le_vertex⟩,
    fun _ h ↦ (γ.maxImg_eq_of_isGreatest h.1).symm⟩

/-- Criterion for `γ.maxImg = d₀` from upper-bound and attainment conditions. -/
theorem maxImg_eq_of_img_le {γ : Cone C} {d₀ : C}
    (hle : ∀ a : C, img (γ.component a) ≤ d₀) (hex : ∃ a : C, img (γ.component a) = d₀) :
    γ.maxImg = d₀ :=
  γ.maxImg_eq_of_isGreatest ⟨hex, by rintro _ ⟨a, rfl⟩; exact hle a⟩

end RRMaxImg

end Cone

end MaxImg

/-! ### Reduction of cones to proper cones and retraction independence -/

section ConeReduction

variable {C : Type u} [SmallCategory C] [Preadditive C] [Lattice C] [CategoryWithSubobjects C]
  [RRProperCategory C]

namespace Cone

/-- Retraction independence of cone reduction: for every retraction `e : γ.vertex ⟶ γ.maxImg` of
`incl γ.maxImg_le_vertex`, postcomposing `γ.component a` with `e` yields the canonical morphism
`epiPart (γ.component a) ≫ incl (γ.img_le_maxImg a)`, independent of the choice of `e`. -/
theorem component_comp_retraction_maxImg (γ : Cone C) {e : γ.vertex ⟶ γ.maxImg}
    (he : IsRetraction γ.maxImg_le_vertex e) (a : C) :
    γ.component a ≫ e = epiPart (γ.component a) ≫ incl (γ.img_le_maxImg a) := by
  calc
    γ.component a ≫ e
      = (epiPart (γ.component a) ≫ incl (img_le (γ.component a))) ≫ e := by
          rw [epiPart_comp_incl]
    _ = (epiPart (γ.component a) ≫ incl (γ.img_le_maxImg a) ≫ incl γ.maxImg_le_vertex) ≫ e := by
          rw [incl_trans]
    _ = epiPart (γ.component a) ≫ incl (γ.img_le_maxImg a) ≫ (incl γ.maxImg_le_vertex ≫ e) := by
          simp only [Category.assoc]
    _ = epiPart (γ.component a) ≫ incl (γ.img_le_maxImg a) := by
          rw [isRetraction_iff.mp he, Category.comp_id]

/-- Reduction of a cone `γ` along an explicit retraction `e : γ.vertex ⟶ γ.maxImg` of
`incl γ.maxImg_le_vertex`, producing a proper cone with vertex `γ.maxImg` and components
`γ(a) ≫ e`. -/
noncomputable def reduceOfRetraction (γ : Cone C) (e : γ.vertex ⟶ γ.maxImg)
    (he : IsRetraction γ.maxImg_le_vertex e) : ProperCone C where
  toCone := γ.star e
  exists_epi := by
    obtain ⟨d₁, hd₁⟩ := γ.exists_img_eq_maxImg
    refine ⟨d₁, ?_⟩
    change Epi (γ.component d₁ ≫ e)
    rw [γ.component_comp_retraction_maxImg he d₁, incl_eq_eqToHom (γ.img_le_maxImg d₁) hd₁]
    exact epi_comp (epiPart (γ.component d₁)) (eqToHom hd₁)

@[simp, grind =]
theorem reduceOfRetraction_vertex (γ : Cone C) (e : γ.vertex ⟶ γ.maxImg)
    (he : IsRetraction γ.maxImg_le_vertex e) :
    (γ.reduceOfRetraction e he).vertex = γ.maxImg := rfl

@[simp, grind =]
theorem reduceOfRetraction_component (γ : Cone C) (e : γ.vertex ⟶ γ.maxImg)
    (he : IsRetraction γ.maxImg_le_vertex e) (a : C) :
    (γ.reduceOfRetraction e he).component a = γ.component a ≫ e := rfl

/-- Canonical proper-cone reduction `γ*` of a cone `γ : Cone C`, with vertex `γ.maxImg` and
retraction-independent components `epiPart (γ.component a) ≫ incl (γ.img_le_maxImg a)`. -/
noncomputable def reduce (γ : Cone C) : ProperCone C where
  vertex := γ.maxImg
  component a := epiPart (γ.component a) ≫ incl (γ.img_le_maxImg a)
  incl_comp {a b} hab := by
    refine (cancel_mono (incl γ.maxImg_le_vertex)).mp ?_
    simp only [Category.assoc, incl_trans, epiPart_comp_incl, γ.incl_comp hab]
  exists_epi := by
    obtain ⟨d₁, hd₁⟩ := γ.exists_img_eq_maxImg
    refine ⟨d₁, ?_⟩
    rw [incl_eq_eqToHom (γ.img_le_maxImg d₁) hd₁]
    exact epi_comp (epiPart (γ.component d₁)) (eqToHom hd₁)

@[simp, grind =]
theorem reduce_vertex (γ : Cone C) : γ.reduce.vertex = γ.maxImg := rfl

/-- Component formula for the canonical reduced proper cone `γ.reduce`. -/
theorem reduce_component (γ : Cone C) (a : C) :
    γ.reduce.component a = epiPart (γ.component a) ≫ incl (γ.img_le_maxImg a) := rfl

/-- Retraction independence of `γ*`: reducing `γ` via any retraction `e : γ.vertex ⟶ γ.maxImg`
produces the same canonical proper cone `γ.reduce`. -/
@[grind =]
theorem reduceOfRetraction_eq_reduce (γ : Cone C) (e : γ.vertex ⟶ γ.maxImg)
    (he : IsRetraction γ.maxImg_le_vertex e) :
    γ.reduceOfRetraction e he = γ.reduce := by
  refine ProperCone.ext_of_vertex_eq rfl fun a ↦ ?_
  change (γ.component a ≫ e) ≫ eqToHom (rfl : γ.maxImg = γ.maxImg) =
    epiPart (γ.component a) ≫ incl (γ.img_le_maxImg a)
  rw [eqToHom_refl, Category.comp_id]
  exact γ.component_comp_retraction_maxImg he a

/-- Expressing the component of `γ.reduce` via the chosen retraction
`retraction γ.maxImg_le_vertex`. -/
theorem reduce_component_eq_comp_retraction (γ : Cone C) (a : C) :
    γ.reduce.component a = γ.component a ≫ retraction γ.maxImg_le_vertex :=
  (γ.component_comp_retraction_maxImg (isRetraction_retraction γ.maxImg_le_vertex) a).symm

/-- Factorization of `γ` through its reduced proper cone `γ.reduce`: composing `γ.reduce(a)` with
the inclusion `incl γ.maxImg_le_vertex` recovers `γ(a)`. -/
@[simp, reassoc, grind =]
theorem reduce_component_comp_incl (γ : Cone C) (a : C) :
    γ.reduce.component a ≫ incl γ.maxImg_le_vertex = γ.component a := by
  have h : (epiPart (γ.component a) ≫ incl (γ.img_le_maxImg a)) ≫
      incl γ.maxImg_le_vertex = γ.component a := by
    rw [Category.assoc, incl_trans, epiPart_comp_incl]
  exact h

/-- Post-composing a cone `γ` with an inclusion `incl hu : γ.vertex ⟶ u` preserves `imgSet`. -/
@[simp, grind =]
theorem star_incl_imgSet (γ : Cone C) {u : C} (hu : γ.vertex ≤ u) :
    (γ.star (incl hu)).imgSet = γ.imgSet := by
  ext x
  simp only [mem_imgSet_iff]
  refine exists_congr fun a ↦ ?_
  change img (γ.component a ≫ incl hu) = x ↔ img (γ.component a) = x
  rw [img_comp_incl]

/-- Post-composing a cone `γ` with an inclusion `incl hu : γ.vertex ⟶ u` preserves `maxImg`. -/
@[simp, grind =]
theorem star_incl_maxImg (γ : Cone C) {u : C} (hu : γ.vertex ≤ u) :
    (γ.star (incl hu)).maxImg = γ.maxImg := by
  apply maxImg_eq_of_isGreatest
  rw [star_incl_imgSet]
  exact γ.isGreatest_maxImg

/-- Post-inclusion invariance of cone reduction: `(γ ⋆ incl hu)* = γ*`. -/
@[simp, grind =]
theorem star_incl_reduce (γ : Cone C) {u : C} (hu : γ.vertex ≤ u) :
    (γ.star (incl hu)).reduce = γ.reduce := by
  let ξ : Cone C := γ.star (incl hu)
  have hv : ξ.reduce.vertex = γ.reduce.vertex := γ.star_incl_maxImg hu
  have hle : γ.reduce.vertex ≤ u := γ.maxImg_le_vertex.trans hu
  refine ProperCone.ext_of_vertex_eq hv fun a ↦ ?_
  refine (cancel_mono (incl hle)).mp ?_
  have hlhs : (ξ.reduce.component a ≫ eqToHom hv) ≫ incl hle = γ.component a ≫ incl hu := by
    rw [Category.assoc, eqToHom_comp_incl]
    exact ξ.reduce_component_comp_incl a
  have hrhs : γ.reduce.component a ≫ incl hle = γ.component a ≫ incl hu := by
    have h : (epiPart (γ.component a) ≫ incl (γ.img_le_maxImg a)) ≫
        incl (γ.maxImg_le_vertex.trans hu) = γ.component a ≫ incl hu := by
      rw [Category.assoc, ← incl_trans γ.maxImg_le_vertex hu,
        ← Category.assoc (incl (γ.img_le_maxImg a)), incl_trans, epiPart_comp_incl_assoc]
    exact h
  exact hlhs.trans hrhs.symm

end Cone

namespace ProperCone

/-- For any proper cone `γ`, the maximum component image of `γ.toCone` equals `γ.vertex`. -/
@[simp, grind =]
theorem toCone_maxImg (γ : ProperCone C) : γ.toCone.maxImg = γ.vertex := by
  obtain ⟨c, _⟩ := γ.exists_epi
  exact γ.toCone.maxImg_eq_of_img_le (fun a ↦ img_le (γ.component a))
    ⟨c, img_eq_self_of_epi (γ.component c)⟩

/-- Reducing the underlying cone of a proper cone `γ` recovers `γ` (`γ* = γ`). -/
@[simp, grind =]
theorem toCone_reduce (γ : ProperCone C) : γ.toCone.reduce = γ := by
  have hv : γ.toCone.reduce.vertex = γ.vertex := γ.toCone_maxImg
  have hle : γ.toCone.reduce.vertex ≤ γ.vertex := γ.toCone.maxImg_le_vertex
  refine ext_of_vertex_eq hv fun a ↦ ?_
  rw [← incl_eq_eqToHom hle hv]
  exact γ.toCone.reduce_component_comp_incl a

end ProperCone

/-! ### Epimorphic components of reduced cones and compatibility with multiplication -/

namespace Cone

/-- Cone reduction preserves the image subobject of every component:
`img (γ*(a)) = img (γ(a))`. -/
@[simp, grind =]
theorem img_reduce_component (γ : Cone C) (a : C) :
    img (γ.reduce.component a) = img (γ.component a) := by
  have hle : γ.reduce.vertex ≤ γ.vertex := γ.maxImg_le_vertex
  have hcomp : γ.reduce.component a ≫ incl hle = γ.component a := γ.reduce_component_comp_incl a
  rw [← hcomp, img_comp_incl]

/-- Cone reduction preserves the epimorphic component of every component morphism:
`(γ*(a))^o = γ(a)^o` up to `img_reduce_component`. -/
theorem epiPart_reduce_component (γ : Cone C) (a : C) :
    epiPart (γ.reduce.component a) =
      epiPart (γ.component a) ≫ eqToHom (γ.img_reduce_component a).symm :=
  epiPart_eq_of_isCanonicalFactorization (hc := γ.img_le_maxImg a)
    (isCanonicalFactorization_iff.mpr ⟨inferInstance, (γ.reduce_component a).symm⟩)

/-- A component `γ*(a)` of the reduced proper cone `γ*` is an epimorphism if and only if
`img (γ(a)) = γ.maxImg`. -/
theorem epi_reduce_component_iff (γ : Cone C) (a : C) :
    Epi (γ.reduce.component a) ↔ img (γ.component a) = γ.maxImg := by
  rw [← img_eq_codomain_iff_epi, img_reduce_component]
  rfl

/-- Characterization of when the epimorphic component `(γ*(a))^o` coincides with `γ*(a)` up to
`eqToHom`: this holds if and only if `img (γ(a)) = γ.maxImg`. -/
theorem epiPart_reduce_component_eq_iff (γ : Cone C) (a : C) :
    (∃ h : img (γ.reduce.component a) = γ.maxImg,
      epiPart (γ.reduce.component a) ≫ eqToHom h = γ.reduce.component a) ↔
        img (γ.component a) = γ.maxImg := by
  constructor
  · rintro ⟨h, _⟩
    rwa [γ.img_reduce_component a] at h
  · intro h
    have _ : Epi (γ.reduce.component a) := (γ.epi_reduce_component_iff a).mpr h
    have himg : img (γ.reduce.component a) = γ.maxImg := (γ.img_reduce_component a).trans h
    refine ⟨himg, ?_⟩
    have h' : epiPart (γ.reduce.component a) ≫
        eqToHom (img_eq_self_of_epi (γ.reduce.component a)) = γ.reduce.component a := by
      rw [epiPart_of_epi (γ.reduce.component a), Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
    exact h'

/-- Every reduced cone `γ*` possesses at least one object `a : C` at which `γ*(a)` is an
epimorphism. -/
theorem exists_epi_reduce_component (γ : Cone C) : ∃ a : C, Epi (γ.reduce.component a) :=
  γ.reduce.exists_epi

end Cone

end ConeReduction

section ConeCompAndLemma4

namespace ProperCone

section CompConeDef

variable {C : Type u} [SmallCategory C] [PartialOrder C] [CategoryWithSubobjects C]

/-- Unreduced composition of a proper cone `ρ` with an arbitrary cone `η`, defined as
`ρ.toCone.star (η.component ρ.vertex)` with vertex `η.vertex` and components
`a ↦ ρ(a) ≫ η(c_ρ)`. -/
def compCone (ρ : ProperCone C) (η : Cone C) : Cone C :=
  ρ.toCone.star (η.component ρ.vertex)

theorem compCone_def (ρ : ProperCone C) (η : Cone C) :
    ρ.compCone η = ρ.toCone.star (η.component ρ.vertex) := rfl

@[simp, grind =]
theorem compCone_vertex (ρ : ProperCone C) (η : Cone C) :
    (ρ.compCone η).vertex = η.vertex := rfl

@[simp, grind =]
theorem compCone_component (ρ : ProperCone C) (η : Cone C) (a : C) :
    (ρ.compCone η).component a = ρ.component a ≫ η.component ρ.vertex := rfl

end CompConeDef

section CompConeReduce

variable {C : Type u} [SmallCategory C] [Preadditive C] [Lattice C] [CategoryWithSubobjects C]
  [RRProperCategory C]

/-- For two proper cones `γ` and `β`, reducing `γ * β` coincides with `γ * β*`. -/
theorem mul_toCone_reduce (γ β : ProperCone C) :
    (γ * β).toCone.reduce = γ * β.toCone.reduce := by
  rw [toCone_reduce, toCone_reduce]

/-- For a proper cone `ρ` and an arbitrary cone `η`, the maximum image of
`ρ.toCone.star (η.component ρ.vertex)` equals `img (η.component ρ.vertex)`. -/
@[simp, grind =]
theorem star_component_maxImg (ρ : ProperCone C) (η : Cone C) :
    (ρ.toCone.star (η.component ρ.vertex)).maxImg = img (η.component ρ.vertex) := by
  obtain ⟨c, _⟩ := ρ.exists_epi
  exact Cone.maxImg_eq_of_img_le
    (fun a ↦ img_comp_le (ρ.component a) (η.component ρ.vertex))
    ⟨c, img_epi_comp (ρ.component c) (η.component ρ.vertex)⟩

/-- Compatibility of cone reduction with left multiplication by a proper cone: for any proper cone
`ρ` and arbitrary cone `η`, `(ρ.toCone ⋆ η(c_ρ))* = ρ * η*`. -/
@[simp, grind =]
theorem star_component_reduce (ρ : ProperCone C) (η : Cone C) :
    (ρ.toCone.star (η.component ρ.vertex)).reduce = ρ * η.reduce := by
  let ξ : Cone C := ρ.toCone.star (η.component ρ.vertex)
  have hv : ξ.reduce.vertex = (ρ * η.reduce).vertex := by
    change ξ.maxImg = img (η.reduce.component ρ.vertex)
    rw [η.img_reduce_component ρ.vertex]
    exact ρ.star_component_maxImg η
  refine ext_of_vertex_eq hv fun a ↦ ?_
  have hle : (ρ * η.reduce).vertex ≤ η.vertex :=
    (img_le (η.reduce.component ρ.vertex)).trans η.maxImg_le_vertex
  refine (cancel_mono (incl hle)).mp ?_
  have hlhs : (ξ.reduce.component a ≫ eqToHom hv) ≫ incl hle =
      ρ.component a ≫ η.component ρ.vertex := by
    rw [Category.assoc, eqToHom_comp_incl]
    exact ξ.reduce_component_comp_incl a
  have hrhs : (ρ * η.reduce).component a ≫ incl hle =
      ρ.component a ≫ η.component ρ.vertex := by
    have hηle : η.reduce.vertex ≤ η.vertex := η.maxImg_le_vertex
    have hηcomp : η.reduce.component ρ.vertex ≫ incl hηle = η.component ρ.vertex :=
      η.reduce_component_comp_incl ρ.vertex
    have h : (ρ.component a ≫ epiPart (η.reduce.component ρ.vertex)) ≫
        incl ((img_le (η.reduce.component ρ.vertex)).trans hηle) =
        ρ.component a ≫ η.component ρ.vertex := by
      rw [← incl_trans (img_le (η.reduce.component ρ.vertex)) hηle,
        Category.assoc, epiPart_comp_incl_assoc, hηcomp]
    exact h
  exact hlhs.trans hrhs.symm

/-- Reformulation of `star_component_reduce` in terms of `ProperCone.compCone`. -/
@[simp, grind =]
theorem compCone_reduce (ρ : ProperCone C) (η : Cone C) :
    (ρ.compCone η).reduce = ρ * η.reduce :=
  ρ.star_component_reduce η

end CompConeReduce

end ProperCone

end ConeCompAndLemma4

/-! ### Cone direct sum, proper-cone addition, and additive abelian group structure -/

section ConeAddition

namespace ProperCone

section Osum

variable {C : Type u} [SmallCategory C] [Preadditive C] [Lattice C] [CategoryWithSubobjects C]

/-- The cone sum `γ ⊕ δ : Cone C` of two proper cones `γ` and `δ`, with vertex
`γ.vertex ⊔ δ.vertex` and components
`γ(a) ≫ incl le_sup_left + δ(a) ≫ incl le_sup_right`. -/
def osum (γ δ : ProperCone C) : Cone C where
  vertex := γ.vertex ⊔ δ.vertex
  component a :=
    γ.component a ≫ incl (le_sup_left : γ.vertex ≤ γ.vertex ⊔ δ.vertex) +
      δ.component a ≫ incl (le_sup_right : δ.vertex ≤ γ.vertex ⊔ δ.vertex)
  incl_comp hab := by
    rw [Preadditive.comp_add, ← Category.assoc, γ.incl_comp hab,
      ← Category.assoc, δ.incl_comp hab]

theorem osum_def (γ δ : ProperCone C) :
    γ.osum δ =
      { vertex := γ.vertex ⊔ δ.vertex
        component := fun a ↦
          γ.component a ≫ incl (le_sup_left : γ.vertex ≤ γ.vertex ⊔ δ.vertex) +
            δ.component a ≫ incl (le_sup_right : δ.vertex ≤ γ.vertex ⊔ δ.vertex)
        incl_comp := (γ.osum δ).incl_comp } := rfl

@[simp, grind =]
theorem osum_vertex (γ δ : ProperCone C) : (γ.osum δ).vertex = γ.vertex ⊔ δ.vertex := rfl

@[simp, grind =]
theorem osum_component (γ δ : ProperCone C) (a : C) :
    (γ.osum δ).component a =
      γ.component a ≫ incl (le_sup_left : γ.vertex ≤ γ.vertex ⊔ δ.vertex) +
        δ.component a ≫ incl (le_sup_right : δ.vertex ≤ γ.vertex ⊔ δ.vertex) := rfl

/-- When `γ` and `δ` have equal vertices `h : γ.vertex = δ.vertex`, both inclusions into
`γ.vertex ⊔ δ.vertex` reduce to `eqToHom` isomorphisms and `(γ ⊕ δ)(a)` is the hom-group sum of
`γ(a)` and `δ(a)`. -/
theorem osum_component_of_vertex_eq (γ δ : ProperCone C) (h : γ.vertex = δ.vertex) (a : C) :
    (γ.osum δ).component a =
      (γ.component a + δ.component a ≫ eqToHom h.symm) ≫
        eqToHom (by rw [osum_vertex, ← h, sup_idem] : (γ.osum δ).vertex = γ.vertex).symm := by
  have hsup : γ.vertex ⊔ δ.vertex = γ.vertex := by rw [← h, sup_idem]
  have h₁ : incl (le_sup_left : γ.vertex ≤ γ.vertex ⊔ δ.vertex) = eqToHom hsup.symm :=
    incl_eq_eqToHom le_sup_left hsup.symm
  have h₂ : incl (le_sup_right : δ.vertex ≤ γ.vertex ⊔ δ.vertex) =
      eqToHom h.symm ≫ eqToHom hsup.symm := by
    rw [eqToHom_trans]
    exact incl_eq_eqToHom le_sup_right (h.symm.trans hsup.symm)
  have hrhs : γ.component a ≫ incl (le_sup_left : γ.vertex ≤ γ.vertex ⊔ δ.vertex) +
      δ.component a ≫ incl (le_sup_right : δ.vertex ≤ γ.vertex ⊔ δ.vertex) =
      (γ.component a + δ.component a ≫ eqToHom h.symm) ≫ eqToHom hsup.symm := by
    rw [h₁, h₂, Preadditive.add_comp, Category.assoc]
  exact hrhs

/-- Specialization of `osum_component_of_vertex_eq` when `γ` and `δ` share a common vertex `c`. -/
theorem osum_component_of_vertex_eq_same (γ δ : ProperCone C) {c : C}
    (hγ : γ.vertex = c) (hδ : δ.vertex = c) (a : C) :
    (γ.osum δ).component a ≫
        eqToHom (by rw [osum_vertex, hγ, hδ, sup_idem] : (γ.osum δ).vertex = c) =
      γ.component a ≫ eqToHom hγ + δ.component a ≫ eqToHom hδ := by
  rw [osum_component_of_vertex_eq γ δ (hγ.trans hδ.symm) a, Category.assoc, eqToHom_trans,
    Preadditive.add_comp, Category.assoc, eqToHom_trans]

end Osum

section NegCone

variable {C : Type u} [SmallCategory C] [Preadditive C] [PartialOrder C] [CategoryWithSubobjects C]

/-- Additive negation `-γ` of a proper cone `γ`, with vertex `γ.vertex` and negated components
`(-γ)(a) = -γ(a)`. -/
def neg (γ : ProperCone C) : ProperCone C where
  vertex := γ.vertex
  component a := -γ.component a
  incl_comp hab := by rw [Preadditive.comp_neg, γ.incl_comp hab]
  exists_epi := by
    obtain ⟨c, _⟩ := γ.exists_epi
    refine ⟨c, ⟨fun g h hgh ↦ ?_⟩⟩
    rw [Preadditive.neg_comp, Preadditive.neg_comp, neg_inj] at hgh
    exact (cancel_epi (γ.component c)).mp hgh

/-- Negation on `ProperCone C` defined componentwise by `(-γ)(a) = -γ(a)`. -/
instance instNeg : Neg (ProperCone C) where
  neg := ProperCone.neg

theorem neg_def (γ : ProperCone C) : -γ = γ.neg := rfl

@[simp, grind =]
theorem neg_vertex (γ : ProperCone C) : (-γ).vertex = γ.vertex := rfl

@[simp, grind =]
theorem neg_component (γ : ProperCone C) (a : C) : (-γ).component a = -γ.component a := rfl

end NegCone

section AddGroupAndRing

variable {C : Type u} [SmallCategory C] [Preadditive C] [Lattice C] [CategoryWithSubobjects C]
  [RRProperCategory C]

/-- Addition of proper cones in an `RR`-proper category: `γ + δ = (γ ⊕ δ)*`. -/
noncomputable instance instAdd : Add (ProperCone C) where
  add γ δ := (γ.osum δ).reduce

/-- Definitional equation for proper-cone addition: `γ + δ = (γ.osum δ).reduce`. -/
theorem add_def (γ δ : ProperCone C) : γ + δ = (γ.osum δ).reduce := rfl

/-- The vertex of the sum `γ + δ` of two proper cones is `(γ.osum δ).maxImg`. -/
@[simp, grind =]
theorem add_vertex (γ δ : ProperCone C) : (γ + δ).vertex = (γ.osum δ).maxImg := rfl

/-- Each component `(γ + δ).component a` of a proper-cone sum equals
`(γ.osum δ).reduce.component a`. -/
theorem add_component (γ δ : ProperCone C) (a : C) :
    (γ + δ).component a = (γ.osum δ).reduce.component a := rfl

/-- Expresses `(γ + δ).component a` as `(γ.osum δ).component a` composed with the chosen
retraction onto `(γ.osum δ).maxImg`. -/
theorem add_component_eq_comp_retraction (γ δ : ProperCone C) (a : C) :
    (γ + δ).component a = (γ.osum δ).component a ≫ retraction (γ.osum δ).maxImg_le_vertex :=
  (γ.osum δ).reduce_component_eq_comp_retraction a

/-- Composing `(γ + δ).component a` with the inclusion from `(γ.osum δ).maxImg` to
`γ.vertex ⊔ δ.vertex` recovers `(γ.osum δ).component a`. -/
theorem add_component_comp_incl (γ δ : ProperCone C) (a : C) :
    (γ + δ).component a ≫ incl (γ.osum δ).maxImg_le_vertex = (γ.osum δ).component a :=
  (γ.osum δ).reduce_component_comp_incl a

/-- The zero proper cone `γ₀` in an `RR`-proper category `C`, with vertex `zeroObj C` and zero
components `0 : a ⟶ zeroObj C`. -/
noncomputable def zeroCone : ProperCone C where
  vertex := zeroObj C
  component _ := 0
  incl_comp _ := Limits.comp_zero
  exists_epi := ⟨zeroObj C, epi_to_isZero isZero_zeroObj 0⟩

/-- `zeroCone` serves as the additive zero `0 : ProperCone C`. -/
noncomputable instance instZero : Zero (ProperCone C) where
  zero := zeroCone

theorem zero_def : (0 : ProperCone C) = zeroCone := rfl

@[simp, grind =]
theorem zero_vertex : (0 : ProperCone C).vertex = zeroObj C := rfl

@[simp, grind =]
theorem zero_component (a : C) : (0 : ProperCone C).component a = 0 := rfl

/-- The vertex of the zero proper cone `zeroCone` is `zeroObj C`. -/
theorem zeroCone_vertex : (zeroCone (C := C)).vertex = zeroObj C := rfl

/-- Every component of the zero proper cone `zeroCone` is the zero morphism
`0 : a ⟶ zeroObj C`. -/
theorem zeroCone_component (a : C) : (zeroCone (C := C)).component a = 0 := rfl

end AddGroupAndRing

end ProperCone

namespace Cone

section ReduceZero

variable {C : Type u} [SmallCategory C] [Preadditive C] [Lattice C] [CategoryWithSubobjects C]
  [RRProperCategory C]

/-- Any cone `ξ : Cone C` whose components are all `0` reduces to `0 : ProperCone C`. -/
theorem reduce_eq_zero_of_component_eq_zero
    (ξ : Cone C) (hξ : ∀ a : C, ξ.component a = 0) :
    ξ.reduce = (0 : ProperCone C) := by
  have hmax : ξ.maxImg = zeroObj C :=
    ξ.maxImg_eq_of_img_le (fun a ↦ by rw [hξ a, img_zero_hom])
      ⟨zeroObj C, by rw [hξ (zeroObj C), img_zero_hom]⟩
  exact ProperCone.ext_of_vertex_eq hmax fun _ ↦ isZero_zeroObj.eq_of_tgt _ _

end ReduceZero

end Cone

namespace ProperCone

section AddGroupAndRing

variable {C : Type u} [SmallCategory C] [Preadditive C] [Lattice C] [CategoryWithSubobjects C]
  [RRProperCategory C]

omit [Preadditive C] [RRProperCategory C] in
private theorem cone_star_eq (ξ₁ ξ₂ : Cone C) {d : C}
    (f₁ : ξ₁.vertex ⟶ d) (f₂ : ξ₂.vertex ⟶ d)
    (h : ∀ a : C, ξ₁.component a ≫ f₁ = ξ₂.component a ≫ f₂) :
    ξ₁.star f₁ = ξ₂.star f₂ := by
  refine Cone.ext_of_vertex_eq ((ξ₁.star_vertex f₁).trans (ξ₂.star_vertex f₂).symm) fun a ↦ ?_
  have hcomp : (ξ₁.star f₁).component a ≫
      eqToHom ((ξ₁.star_vertex f₁).trans (ξ₂.star_vertex f₂).symm) =
      ξ₁.component a ≫ f₁ := by
    rcases ξ₁ with ⟨v₁, c₁, hc₁⟩; rcases ξ₂ with ⟨v₂, c₂, hc₂⟩
    exact Category.comp_id (c₁ a ≫ f₁)
  exact hcomp.trans (h a)

/-- Commutativity of proper-cone addition. -/
protected theorem add_comm (γ δ : ProperCone C) : γ + δ = δ + γ := by
  have hsup : (γ.osum δ).vertex ≤ (δ.osum γ).vertex := le_of_eq (sup_comm γ.vertex δ.vertex)
  have hcone : (γ.osum δ).star (incl hsup) = (δ.osum γ).star (𝟙 (δ.osum γ).vertex) := by
    refine cone_star_eq _ _ _ _ fun a ↦ ?_
    have h : (γ.component a ≫ incl (le_sup_left : γ.vertex ≤ γ.vertex ⊔ δ.vertex) +
        δ.component a ≫ incl (le_sup_right : δ.vertex ≤ γ.vertex ⊔ δ.vertex)) ≫
          incl (le_of_eq (sup_comm γ.vertex δ.vertex)) =
        (δ.component a ≫ incl (le_sup_left : δ.vertex ≤ δ.vertex ⊔ γ.vertex) +
          γ.component a ≫ incl (le_sup_right : γ.vertex ≤ δ.vertex ⊔ γ.vertex)) ≫
          𝟙 (δ.vertex ⊔ γ.vertex) := by
      simp only [Category.comp_id, Preadditive.add_comp, Category.assoc, incl_trans]
      exact _root_.add_comm _ _
    exact h
  calc
    γ + δ = ((γ.osum δ).star (incl hsup)).reduce := ((γ.osum δ).star_incl_reduce hsup).symm
    _ = ((δ.osum γ).star (𝟙 (δ.osum γ).vertex)).reduce := congrArg Cone.reduce hcone
    _ = δ + γ := by rw [Cone.star_id]; rfl

/-- Right additive identity law for `0 : ProperCone C`. -/
protected theorem add_zero (γ : ProperCone C) : γ + 0 = γ := by
  have hle : γ.vertex ≤ (γ.osum 0).vertex := le_sup_left
  have hcone : (γ.osum 0).star (𝟙 (γ.osum 0).vertex) = γ.toCone.star (incl hle) := by
    refine cone_star_eq _ _ _ _ fun a ↦ ?_
    have h : (γ.component a ≫ incl (le_sup_left : γ.vertex ≤ γ.vertex ⊔ zeroObj C) +
        (0 : a ⟶ zeroObj C) ≫ incl (le_sup_right : zeroObj C ≤ γ.vertex ⊔ zeroObj C)) ≫
          𝟙 (γ.vertex ⊔ zeroObj C) =
        γ.component a ≫ incl (le_sup_left : γ.vertex ≤ γ.vertex ⊔ zeroObj C) := by
      rw [Category.comp_id, Limits.zero_comp, _root_.add_zero]
    exact h
  calc
    γ + 0 = ((γ.osum 0).star (𝟙 (γ.osum 0).vertex)).reduce := by rw [Cone.star_id]; rfl
    _ = (γ.toCone.star (incl hle)).reduce := congrArg Cone.reduce hcone
    _ = γ := by rw [Cone.star_incl_reduce, toCone_reduce]

/-- Associativity of proper-cone addition. -/
protected theorem add_assoc (γ δ ρ : ProperCone C) : γ + δ + ρ = γ + (δ + ρ) := by
  let d : C := (γ.vertex ⊔ δ.vertex) ⊔ ρ.vertex
  have hγ : γ.vertex ≤ d := le_sup_left.trans le_sup_left
  have hδ : δ.vertex ≤ d := le_sup_right.trans le_sup_left
  have hρ : ρ.vertex ≤ d := le_sup_right
  have h₁ : ((γ + δ).osum ρ).vertex ≤ d :=
    sup_le ((γ.osum δ).maxImg_le_vertex.trans le_sup_left) hρ
  have h₂ : (γ.osum (δ + ρ)).vertex ≤ d :=
    sup_le hγ ((δ.osum ρ).maxImg_le_vertex.trans (sup_le hδ hρ))
  have hcone : ((γ + δ).osum ρ).star (incl h₁) = (γ.osum (δ + ρ)).star (incl h₂) := by
    refine cone_star_eq _ _ _ _ fun a ↦ ?_
    have hγδ_le : (γ + δ).vertex ≤ γ.vertex ⊔ δ.vertex := (γ.osum δ).maxImg_le_vertex
    have hγδ_comp : (γ + δ).component a ≫ incl hγδ_le =
        γ.component a ≫ incl (le_sup_left : γ.vertex ≤ γ.vertex ⊔ δ.vertex) +
          δ.component a ≫ incl (le_sup_right : δ.vertex ≤ γ.vertex ⊔ δ.vertex) :=
      add_component_comp_incl γ δ a
    have hδρ_le : (δ + ρ).vertex ≤ δ.vertex ⊔ ρ.vertex := (δ.osum ρ).maxImg_le_vertex
    have hδρ_comp : (δ + ρ).component a ≫ incl hδρ_le =
        δ.component a ≫ incl (le_sup_left : δ.vertex ≤ δ.vertex ⊔ ρ.vertex) +
          ρ.component a ≫ incl (le_sup_right : ρ.vertex ≤ δ.vertex ⊔ ρ.vertex) :=
      add_component_comp_incl δ ρ a
    have h₁' : (γ + δ).vertex ⊔ ρ.vertex ≤ d := sup_le (hγδ_le.trans le_sup_left) hρ
    have h₂' : γ.vertex ⊔ (δ + ρ).vertex ≤ d := sup_le hγ (hδρ_le.trans (sup_le hδ hρ))
    have h : ((γ + δ).component a ≫
          incl (le_sup_left : (γ + δ).vertex ≤ (γ + δ).vertex ⊔ ρ.vertex) +
        ρ.component a ≫
          incl (le_sup_right : ρ.vertex ≤ (γ + δ).vertex ⊔ ρ.vertex)) ≫ incl h₁' =
        (γ.component a ≫ incl (le_sup_left : γ.vertex ≤ γ.vertex ⊔ (δ + ρ).vertex) +
          (δ + ρ).component a ≫
            incl (le_sup_right : (δ + ρ).vertex ≤ γ.vertex ⊔ (δ + ρ).vertex)) ≫
          incl h₂' := by
      simp only [Preadditive.add_comp, Category.assoc, incl_trans]
      rw [← incl_trans hγδ_le (le_sup_left : γ.vertex ⊔ δ.vertex ≤ d),
        ← Category.assoc ((γ + δ).component a), hγδ_comp,
        ← incl_trans hδρ_le (sup_le hδ hρ),
        ← Category.assoc ((δ + ρ).component a), hδρ_comp]
      simp only [Preadditive.add_comp, Category.assoc, incl_trans, _root_.add_assoc]
    exact h
  calc
    γ + δ + ρ = (((γ + δ).osum ρ).star (incl h₁)).reduce :=
      (((γ + δ).osum ρ).star_incl_reduce h₁).symm
    _ = ((γ.osum (δ + ρ)).star (incl h₂)).reduce := congrArg Cone.reduce hcone
    _ = γ + (δ + ρ) := (γ.osum (δ + ρ)).star_incl_reduce h₂

/-- Left additive inverse law `-γ + γ = 0` for proper cones. -/
protected theorem neg_add_cancel (γ : ProperCone C) : -γ + γ = 0 := by
  apply Cone.reduce_eq_zero_of_component_eq_zero
  intro a
  change (-γ.component a) ≫ incl (le_sup_left : γ.vertex ≤ γ.vertex ⊔ γ.vertex) +
    γ.component a ≫ incl (le_sup_right : γ.vertex ≤ γ.vertex ⊔ γ.vertex) = 0
  rw [Preadditive.neg_comp]
  exact _root_.neg_add_cancel
    (γ.component a ≫ incl (le_sup_left : γ.vertex ≤ γ.vertex ⊔ γ.vertex))

/-- In an `RR`-proper category `C`, `ProperCone C` (`𝒫𝒞`) forms an additive abelian group under
`γ + δ = (γ ⊕ δ)*`. -/
noncomputable instance instAddCommGroup : AddCommGroup (ProperCone C) where
  add_assoc := ProperCone.add_assoc
  zero_add γ := (ProperCone.add_comm 0 γ).trans (ProperCone.add_zero γ)
  add_zero := ProperCone.add_zero
  neg_add_cancel := ProperCone.neg_add_cancel
  add_comm := ProperCone.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

/-! ### Distributivity and ring structure on proper cones -/

/-- Left distributivity of proper-cone multiplication over proper-cone addition. -/
protected theorem left_distrib (ρ γ δ : ProperCone C) :
    ρ * (γ + δ) = ρ * γ + ρ * δ := by
  let ξ : Cone C := (ρ * γ).osum (ρ * δ)
  have hd : ξ.vertex ≤ (γ.osum δ).vertex :=
    sup_le ((img_le (γ.component ρ.vertex)).trans le_sup_left)
      ((img_le (δ.component ρ.vertex)).trans le_sup_right)
  have hcone : ξ.star (incl hd) = ρ.toCone.star ((γ.osum δ).component ρ.vertex) := by
    refine cone_star_eq _ _ _ _ fun a ↦ ?_
    let iγ : C := img (γ.component ρ.vertex)
    let iδ : C := img (δ.component ρ.vertex)
    have hd' : iγ ⊔ iδ ≤ γ.vertex ⊔ δ.vertex :=
      sup_le ((img_le (γ.component ρ.vertex)).trans le_sup_left)
        ((img_le (δ.component ρ.vertex)).trans le_sup_right)
    have h : ((ρ.component a ≫ epiPart (γ.component ρ.vertex)) ≫
          incl (le_sup_left : iγ ≤ iγ ⊔ iδ) +
        (ρ.component a ≫ epiPart (δ.component ρ.vertex)) ≫
          incl (le_sup_right : iδ ≤ iγ ⊔ iδ)) ≫ incl hd' =
        ρ.component a ≫
          (γ.component ρ.vertex ≫ incl (le_sup_left : γ.vertex ≤ γ.vertex ⊔ δ.vertex) +
            δ.component ρ.vertex ≫
              incl (le_sup_right : δ.vertex ≤ γ.vertex ⊔ δ.vertex)) := by
      simp only [Preadditive.add_comp, Category.assoc, incl_trans]
      rw [← incl_trans (img_le (γ.component ρ.vertex)) le_sup_left,
        ← incl_trans (img_le (δ.component ρ.vertex)) le_sup_right,
        epiPart_comp_incl_assoc, epiPart_comp_incl_assoc, ← Preadditive.comp_add]
    exact h
  calc
    ρ * (γ + δ) = (ρ.toCone.star ((γ.osum δ).component ρ.vertex)).reduce :=
      (ρ.star_component_reduce (γ.osum δ)).symm
    _ = (ξ.star (incl hd)).reduce := congrArg Cone.reduce hcone.symm
    _ = ρ * γ + ρ * δ := ξ.star_incl_reduce hd

/-- Right distributivity of proper-cone multiplication over proper-cone addition. -/
protected theorem right_distrib (γ δ ρ : ProperCone C) :
    (γ + δ) * ρ = γ * ρ + δ * ρ := by
  let ξ : Cone C := (γ * ρ).osum (δ * ρ)
  have hρ : ξ.vertex ≤ ρ.vertex :=
    sup_le (img_le (ρ.component γ.vertex)) (img_le (ρ.component δ.vertex))
  have hcone : ξ.star (incl hρ) = (γ + δ).toCone.star (ρ.component (γ + δ).vertex) := by
    refine cone_star_eq _ _ _ _ fun a ↦ ?_
    let iγ : C := img (ρ.component γ.vertex)
    let iδ : C := img (ρ.component δ.vertex)
    have hρ' : iγ ⊔ iδ ≤ ρ.vertex :=
      sup_le (img_le (ρ.component γ.vertex)) (img_le (ρ.component δ.vertex))
    have hγδ_le : (γ + δ).vertex ≤ γ.vertex ⊔ δ.vertex := (γ.osum δ).maxImg_le_vertex
    have hγδ_comp : (γ + δ).component a ≫ incl hγδ_le =
        γ.component a ≫ incl (le_sup_left : γ.vertex ≤ γ.vertex ⊔ δ.vertex) +
          δ.component a ≫ incl (le_sup_right : δ.vertex ≤ γ.vertex ⊔ δ.vertex) :=
      add_component_comp_incl γ δ a
    have h : ((γ.component a ≫ epiPart (ρ.component γ.vertex)) ≫
          incl (le_sup_left : iγ ≤ iγ ⊔ iδ) +
        (δ.component a ≫ epiPart (ρ.component δ.vertex)) ≫
          incl (le_sup_right : iδ ≤ iγ ⊔ iδ)) ≫ incl hρ' =
        (γ + δ).component a ≫ ρ.component (γ + δ).vertex := by
      simp only [Preadditive.add_comp, Category.assoc, incl_trans, epiPart_comp_incl]
      rw [← ρ.incl_comp (le_sup_left : γ.vertex ≤ γ.vertex ⊔ δ.vertex),
        ← ρ.incl_comp (le_sup_right : δ.vertex ≤ γ.vertex ⊔ δ.vertex),
        ← Category.assoc (γ.component a), ← Category.assoc (δ.component a),
        ← Preadditive.add_comp, ← hγδ_comp, Category.assoc, ρ.incl_comp hγδ_le]
    exact h
  calc
    (γ + δ) * ρ = (γ + δ) * ρ.toCone.reduce := by rw [toCone_reduce]
    _ = ((γ + δ).toCone.star (ρ.component (γ + δ).vertex)).reduce :=
      ((γ + δ).star_component_reduce ρ.toCone).symm
    _ = (ξ.star (incl hρ)).reduce := congrArg Cone.reduce hcone.symm
    _ = γ * ρ + δ * ρ := ξ.star_incl_reduce hρ

/-- In any `RR`-proper category `C`, the set of proper cones `ProperCone C` (`𝒫𝒞`) is an
associative ring (not necessarily with multiplicative identity unless `C` is bounded above). -/
noncomputable instance instNonUnitalRing : NonUnitalRing (ProperCone C) where
  __ := instAddCommGroup
  __ := instSemigroup
  left_distrib := ProperCone.left_distrib
  right_distrib := ProperCone.right_distrib
  zero_mul ρ := add_left_cancel (a := 0 * ρ)
    (by rw [← ProperCone.right_distrib, _root_.add_zero, _root_.add_zero])
  mul_zero ρ := add_left_cancel (a := ρ * 0)
    (by rw [← ProperCone.left_distrib, _root_.add_zero, _root_.add_zero])

/-- When an `RR`-proper category `C` has a greatest object `⊤`, `ProperCone C` (`𝒫𝒞`) is a unital
associative ring with identity `1 = topCone`. -/
noncomputable instance instRing [OrderTop C] : Ring (ProperCone C) where
  __ := instNonUnitalRing
  __ := instMonoid

end AddGroupAndRing

end ProperCone

section OrderTopBddAbove

variable {C : Type u} [SmallCategory C] [Preadditive C] [Lattice C] [CategoryWithSubobjects C]
  [RRProperCategory C]

/-- Constructing `OrderTop C` in an `RR`-proper category whenever `Set.univ : Set C` is bounded
above. Kept as an explicit definition rather than a global instance to avoid diamonds on concrete
categories that already carry `[OrderTop C]`. -/
@[reducible]
noncomputable def RRProperCategory.orderTopOfBddAboveUniv
    (hbdd : BddAbove (Set.univ : Set C)) : OrderTop C where
  top := (RRProperCategory.exists_maximal_of_bddAbove Set.univ ⟨zeroObj C, trivial⟩ hbdd).choose
  le_top a := by
    have hm :=
      (RRProperCategory.exists_maximal_of_bddAbove Set.univ ⟨zeroObj C, trivial⟩ hbdd).choose_spec
    exact le_sup_right.trans (hm.2 trivial le_sup_left)

end OrderTopBddAbove

namespace ProperCone

section AddGroupAndRing

variable {C : Type u} [SmallCategory C] [Preadditive C] [Lattice C] [CategoryWithSubobjects C]
  [RRProperCategory C]

/-- In an `RR`-proper category `C`, the ring of proper cones `ProperCone C` admits a two-sided
multiplicative identity if and only if `Set.univ : Set C` is bounded above. -/
theorem exists_mul_identity_iff_bddAbove_univ :
    (∃ e : ProperCone C, ∀ γ : ProperCone C, e * γ = γ ∧ γ * e = γ) ↔
      BddAbove (Set.univ : Set C) := by
  rw [exists_mul_identity_iff_exists_top]
  refine ⟨fun ⟨top, htop⟩ ↦ ⟨top, fun a _ ↦ htop a⟩, fun hbdd ↦ ?_⟩
  let ot : OrderTop C := RRProperCategory.orderTopOfBddAboveUniv hbdd
  exact ⟨ot.top, ot.le_top⟩

end AddGroupAndRing

end ProperCone

end ConeAddition

end Papers.arxiv_1908_05074
