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

public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import PaperLib.RingTheory.Semisimple.Homological
public import PaperLib.RingTheory.Noncommutative.VRing
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Order.ModularLattice
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Papers.arxiv_1908_05074.ProperCategories

import Mathlib.Tactic.NoncommRing

/-!
# Principal Left and Right Ideal Categories of Rings

This module formalizes the principal left and right ideal categories $\mathbb{L}(R)$ and
$\mathbb{R}(R)$ of an associative unital ring $R$ from Sreejamol P. R. and P. G. Romeo, *Ideal
categories of rings and the ring of cones* (`arXiv:1908.05074v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1908_05074.greenL_iff_span_eq`,
  `Papers.arxiv_1908_05074.greenR_iff_rightSpan_eq`,
  `Papers.arxiv_1908_05074.greenL_mul_left_iff`,
  `Papers.arxiv_1908_05074.greenR_mul_right_iff`: ring-theoretic specializations of
  `Semigroup.GreenL` and `Semigroup.GreenR`.
- `Papers.arxiv_1908_05074.PrincipalLeftIdealCat`, `PrincipalLeftIdealCat.Hom`,
  `PrincipalLeftIdealCat.rho`, `PrincipalLeftIdealCat.rhoCone`: the category $\mathbb{L}(R)$,
  subobjects, canonical factorizations, preadditive structure, zero object, and cones $\rho^d$.
- `Papers.arxiv_1908_05074.PrincipalRightIdealCat`, `PrincipalRightIdealCat.Hom`,
  `PrincipalRightIdealCat.lam`, `PrincipalRightIdealCat.lamCone`,
  `PrincipalRightIdealCat.catEquivLeftOp`, `PrincipalRightIdealCat.toLeftOpOrderIso`: the dual
  category $\mathbb{R}(R)$ and its equivalence and order isomorphism with
  `PrincipalLeftIdealCat Rᵐᵒᵖ`.
- `PrincipalLeftIdealCat.surjective_rho_iff_greenL`, `PrincipalLeftIdealCat.isIso_rho_iff`,
  `PrincipalLeftIdealCat.epi_rho_iff_greenL`, `PrincipalLeftIdealCat.isSplitMono_rho_iff_greenR`:
  Green's-relation characterizations of epimorphisms, split monomorphisms, and isomorphisms.
- `Papers.arxiv_1908_05074.hasSplitInclusions_principalLeftIdealCat_iff`,
  `Papers.arxiv_1908_05074.properCategory_principalLeftIdealCat_iff`,
  `Papers.arxiv_1908_05074.normalCategory_principalLeftIdealCat_iff`,
  `Papers.arxiv_1908_05074.properCategory_principalRightIdealCat_iff`: equivalence of split
  inclusions, properness, and normality with `Ring.IsVonNeumannRegular R`.
- `PrincipalLeftIdealCat.instLattice`, `PrincipalLeftIdealCat.exists_relCompl`,
  `PrincipalRightIdealCat.instLattice`, `PrincipalRightIdealCat.exists_relCompl`,
  `PrincipalLeftIdealCat.rightAnnihilatorOrderIso`: modular lattices, relative complementation, and
  annihilator order-anti-isomorphism over von Neumann regular rings.

## Source correspondence

References to `main.tex` (`arXiv:1908.05074v1`) Section 4:
- Green's relations (lines 371–374, 397–403): `Semigroup.GreenL`, `Semigroup.GreenR`,
  `greenL_iff_span_eq`, `greenR_iff_rightSpan_eq`, `greenL_mul_left_iff`, `greenR_mul_right_iff`.
- Lemma 7 & dual $\mathbb{R}(R)$ (lines 377–393): `PrincipalLeftIdealCat`, `PrincipalRightIdealCat`,
  `rho`, `lam`, `rho_comp_rho_same`, `rho_comp_rho`, `catEquivLeftOp`, `toLeftOpOrderIso`.
- Proposition 4 (lines 394–404): `surjective_rho_iff_greenL`, `isSplitMono_rho_iff`,
  `isIso_rho_iff`, `epi_rho_iff_greenL`, `isSplitMono_rho_iff_greenR` (and `lam` counterparts).
- Lemma 8 & Theorem 4 (lines 405–434): `instCategoryWithSubobjects`,
  `instHasCanonicalFactorizations`, `rhoCone`, `instPreadditive`, `isZero_bot`, `rho_end_ring`,
  `instNormalCategory`, `instProperCategory`, `properCategory_principalLeftIdealCat_iff`.
- Principal ideal lattice & relative complementation (line 436): `instLattice`, `exists_relCompl`,
  `rightAnnihilatorOrderIso`.

## Formalization Notes

- Proposition 4(1)–(2) (`main.tex` lines 394–404, `arXiv:1908.05074v1`): for arbitrary unital `R`,
  surjectivity of `ρ(a, s, b)` is equivalent to `Semigroup.GreenL (a * s) b` and implies `Epi`,
  while `IsSplitMono` implies `Semigroup.GreenR a (a * s)`, and Proposition 4(3) (`isIso_rho_iff`)
  holds unconditionally; the converses in (1)–(2) require regularity
  (`Ring.IsVonNeumannRegular R`), as shown on `ℤ` by `epi_rho_one_two_one_int`,
  `not_greenL_mul_one_two_one_int`, and `not_isSplitMono_rho_two_one_one_int`.
- Lemma 8 & Theorem 4 (`main.tex` lines 405–434, `arXiv:1908.05074v1`): subobjects, canonical
  factorizations, proper cones `ρ^d` / `λ^d`, preadditive hom-groups, and zero objects hold for
  every unital `R`, whereas `HasSplitInclusions`, `ProperCategory`, and `NormalCategory` hold if
  and only if `Ring.IsVonNeumannRegular R` (`properCategory_principalLeftIdealCat_iff`).
- Euclidean domain remark (`main.tex` line 436, `arXiv:1908.05074v1`): on `ℤ`, inclusions do not
  split (`not_properCategory_principalLeftIdealCat_int`) and `2ℤ` has no relative complement in
  `[4ℤ, ℤ]` (`not_exists_relCompl_principalLeftIdealCat_int`).
-/

@[expose] public section

namespace Papers.arxiv_1908_05074

open CategoryTheory

universe u

/-! ### Green's `ℒ`- and `ℛ`-relations on associative unital rings -/

/-- Membership in the principal right ideal `aR = Submodule.span Rᵐᵒᵖ {a}` of a unital ring `R`. -/
@[simp, grind =] theorem mem_rightSpan_singleton_iff {R : Type*} [Ring R] {a x : R} :
    x ∈ Submodule.span Rᵐᵒᵖ ({a} : Set R) ↔ ∃ r : R, a * r = x := by
  rw [Submodule.mem_span_singleton]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r.unop, hr⟩, fun ⟨r, hr⟩ ↦ ⟨MulOpposite.op r, hr⟩⟩

/-- Ring characterization of Green's `ℒ`-relation: `Semigroup.GreenL a b ↔ Ra = Rb`. -/
theorem greenL_iff_span_eq {R : Type*} [Ring R] {a b : R} :
    Semigroup.GreenL a b ↔ Ideal.span ({a} : Set R) = Ideal.span ({b} : Set R) := by
  rw [Semigroup.greenL_monoid_iff]
  exact ⟨fun ⟨hu, hv⟩ ↦ le_antisymm
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr hu))
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr hv)),
    fun h ↦ ⟨Ideal.mem_span_singleton'.mp (h ▸ Ideal.mem_span_singleton_self a),
      Ideal.mem_span_singleton'.mp (h.symm ▸ Ideal.mem_span_singleton_self b)⟩⟩

/-- Ring characterization of Green's `ℛ`-relation: `Semigroup.GreenR a b ↔ aR = bR`. -/
theorem greenR_iff_rightSpan_eq {R : Type*} [Ring R] {a b : R} :
    Semigroup.GreenR a b ↔
      Submodule.span Rᵐᵒᵖ ({a} : Set R) = Submodule.span Rᵐᵒᵖ ({b} : Set R) := by
  rw [Semigroup.greenR_monoid_iff]
  exact ⟨fun ⟨hu, hv⟩ ↦ le_antisymm
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_rightSpan_singleton_iff.mpr hu))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_rightSpan_singleton_iff.mpr hv)),
    fun h ↦ ⟨mem_rightSpan_singleton_iff.mp (h ▸ Submodule.mem_span_singleton_self a),
      mem_rightSpan_singleton_iff.mp (h.symm ▸ Submodule.mem_span_singleton_self b)⟩⟩

/-- Multiplier characterization of `Semigroup.GreenL a (s * a)` in a unital ring `R`. -/
@[grind =] theorem greenL_mul_left_iff {R : Type*} [Ring R] {a s : R} :
    Semigroup.GreenL a (s * a) ↔ ∃ t : R, t * (s * a) = a := by
  rw [Semigroup.greenL_monoid_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨s, rfl⟩⟩⟩

/-- Multiplier characterization of `Semigroup.GreenR a (a * s)` in a unital ring `R`. -/
@[grind =] theorem greenR_mul_right_iff {R : Type*} [Ring R] {a s : R} :
    Semigroup.GreenR a (a * s) ↔ ∃ t : R, a * s * t = a := by
  rw [Semigroup.greenR_monoid_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨s, rfl⟩⟩⟩

/-! ### Principal left ideal category `𝕃(R)` (`PrincipalLeftIdealCat R`) -/

/-- Object type of the principal left ideal category `𝕃(R)` of an associative unital ring `R`. -/
@[ext] structure PrincipalLeftIdealCat (R : Type u) [Ring R] where
  /-- The underlying left ideal `Ra` of `R`. -/
  ideal : Ideal R
  /-- Witness that `ideal` is generated as a left ideal by a single element (`∃ a, ideal = Ra`). -/
  isPrincipal : ∃ a : R, ideal = Ideal.span ({a} : Set R)

namespace PrincipalLeftIdealCat
variable {R : Type u} [Ring R]

/-- The principal left ideal object `Ra = Ideal.span {a}` generated by `a : R`. -/
def span (a : R) : PrincipalLeftIdealCat R := ⟨Ideal.span ({a} : Set R), ⟨a, rfl⟩⟩
@[simp, grind =] theorem span_ideal (a : R) : (span a).ideal = Ideal.span ({a} : Set R) := rfl
theorem span_eq_span_iff_greenL {a b : R} : span a = span b ↔ Semigroup.GreenL a b :=
  ⟨fun h ↦ greenL_iff_span_eq.mpr (congrArg ideal h),
    fun h ↦ PrincipalLeftIdealCat.ext (greenL_iff_span_eq.mp h)⟩
/-- Every object of `PrincipalLeftIdealCat R` is of the form `span a` for some `a : R`. -/
theorem surjective_span : Function.Surjective (span (R := R)) :=
  fun I ↦ let ⟨a, ha⟩ := I.isPrincipal; ⟨a, PrincipalLeftIdealCat.ext ha.symm⟩

/-- Morphisms in `PrincipalLeftIdealCat R`: right translations `x ↦ x * s` from `I` to `J`. -/
@[ext] structure Hom (I J : PrincipalLeftIdealCat R) where
  /-- Underlying map `I.ideal → J.ideal`. -/
  toFun : I.ideal → J.ideal
  /-- Existence of `s : R` acting by right translation `x ↦ x * s`. -/
  exists_rightMul : ∃ s : R, ∀ x : I.ideal, (toFun x : R) = (x : R) * s

/-- Small category structure on `PrincipalLeftIdealCat R` with diagrammatic composition. -/
instance instSmallCategory : SmallCategory (PrincipalLeftIdealCat R) where
  Hom := Hom; id _ := ⟨id, ⟨1, fun x ↦ (mul_one (x : R)).symm⟩⟩
  comp f g := ⟨g.toFun ∘ f.toFun,
    let ⟨s, hs⟩ := f.exists_rightMul; let ⟨t, ht⟩ := g.exists_rightMul
    ⟨s * t, fun x ↦ by
      change (g.toFun (f.toFun x) : R) = (x : R) * (s * t); rw [ht (f.toFun x), hs x, mul_assoc]⟩⟩

/-- Extensionality for morphisms in `PrincipalLeftIdealCat R` by pointwise equality in `R`. -/
theorem hom_ext {I J : PrincipalLeftIdealCat R} {f g : I ⟶ J}
    (h : ∀ x : I.ideal, (Hom.toFun f x : R) = (Hom.toFun g x : R)) : f = g :=
  Hom.ext (funext fun x ↦ Subtype.ext (h x))
@[simp, grind =] theorem id_toFun_val (I : PrincipalLeftIdealCat R) (x : I.ideal) :
    (Hom.toFun (𝟙 I) x : R) = x := rfl
@[simp, grind =] theorem comp_toFun_val {I J K : PrincipalLeftIdealCat R} (f : I ⟶ J) (g : J ⟶ K)
    (x : I.ideal) : (Hom.toFun (f ≫ g) x : R) = (Hom.toFun g (Hom.toFun f x) : R) := rfl
/-- The underlying map of `eqToHom` in `PrincipalLeftIdealCat R` acts as the identity in `R`. -/
theorem eqToHom_toFun_val {I J : PrincipalLeftIdealCat R} (h : I = J) (x : I.ideal) :
    (Hom.toFun (eqToHom h) x : R) = x := by subst h; rfl
/-- A morphism in `PrincipalLeftIdealCat R` whose underlying map is surjective is `Epi`. -/
theorem epi_of_surjective {I J : PrincipalLeftIdealCat R} {f : I ⟶ J}
    (hf : Function.Surjective (Hom.toFun f)) : Epi f where
  left_cancellation _ _ hcomp := hom_ext fun y ↦ by
    obtain ⟨x, rfl⟩ := hf y; exact congrArg (fun k ↦ (Hom.toFun k x : R)) hcomp

/-- Right multiplication by `s` sends `Ra` into `Rb` whenever `a * s ∈ Rb`. -/
theorem rightMul_mem_span {a s b y : R} (hy : y ∈ Ideal.span ({a} : Set R))
    (h : a * s ∈ Ideal.span ({b} : Set R)) : y * s ∈ Ideal.span ({b} : Set R) := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy; rw [mul_assoc]; exact Ideal.mul_mem_left _ r h

/-- The right-translation morphism `ρ(a, s, b) : span a ⟶ span b` sending `x ∈ Ra` to `x * s`. -/
def rho (a s b : R) (h : a * s ∈ Ideal.span ({b} : Set R)) : span a ⟶ span b :=
  ⟨fun x ↦ ⟨(x : R) * s, rightMul_mem_span x.2 h⟩, ⟨s, fun _ ↦ rfl⟩⟩
@[simp, grind =] theorem rho_val (a s b : R) (h : a * s ∈ Ideal.span ({b} : Set R))
    (x : (span a).ideal) : (Hom.toFun (rho a s b h) x : R) = (x : R) * s := rfl
theorem rho_eq_rho_iff {a s t b : R} (h₁ : a * s ∈ Ideal.span ({b} : Set R))
    (h₂ : a * t ∈ Ideal.span ({b} : Set R)) : rho a s b h₁ = rho a t b h₂ ↔ a * s = a * t := by
  refine ⟨fun heq ↦ congrArg (fun f : span a ⟶ span b ↦
    (Hom.toFun f ⟨a, Ideal.mem_span_singleton_self a⟩ : R)) heq, fun heq ↦ hom_ext fun x ↦ ?_⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.2
  change (x : R) * s = (x : R) * t; rw [← hr, mul_assoc, heq, ← mul_assoc]
@[simp, grind =] theorem rho_one_self (a : R) (h : a * 1 ∈ Ideal.span ({a} : Set R)) :
    rho a 1 a h = 𝟙 (span a) := hom_ext fun x ↦ mul_one (x : R)
/-- Composition of right translations `ρ(a, s, b)` and `ρ(b, t, d)` is `ρ(a, s * t, d)`. -/
@[simp, grind =] theorem rho_comp_rho_same {a s b t d : R} (h₁ : a * s ∈ Ideal.span ({b} : Set R))
    (h₂ : b * t ∈ Ideal.span ({d} : Set R)) : rho a s b h₁ ≫ rho b t d h₂ =
      rho a (s * t) d (by rw [← mul_assoc]; exact rightMul_mem_span h₁ h₂) :=
  hom_ext fun x ↦ mul_assoc (x : R) s t

/-- General composition rule for right translations when `Rb = Rc` (`Semigroup.GreenL b c`). -/
theorem rho_comp_rho {a s b c t d : R} (h₁ : a * s ∈ Ideal.span ({b} : Set R))
    (hbc : Semigroup.GreenL b c) (h₂ : c * t ∈ Ideal.span ({d} : Set R)) :
    rho a s b h₁ ≫ eqToHom (span_eq_span_iff_greenL.mpr hbc) ≫ rho c t d h₂ =
      rho a (s * t) d (by
        rw [← mul_assoc]; exact rightMul_mem_span (greenL_iff_span_eq.mp hbc ▸ h₁) h₂) := by
  refine hom_ext fun x ↦ ?_
  rw [comp_toFun_val, comp_toFun_val, rho_val, eqToHom_toFun_val, rho_val, rho_val, mul_assoc]
/-- Every morphism `span a ⟶ span b` in `PrincipalLeftIdealCat R` equals `rho a s b h`. -/
theorem exists_eq_rho {a b : R} (f : span a ⟶ span b) :
    ∃ (s : R) (h : a * s ∈ Ideal.span ({b} : Set R)), f = rho a s b h := by
  obtain ⟨s, hs⟩ := f.exists_rightMul
  let x₀ : (span a).ideal := ⟨a, Ideal.mem_span_singleton_self a⟩
  exact ⟨s, hs x₀ ▸ (Hom.toFun f x₀).2, hom_ext hs⟩

/-- Partial order on `PrincipalLeftIdealCat R` given by left-ideal inclusion. -/
instance instPartialOrder : PartialOrder (PrincipalLeftIdealCat R) where
  le I J := I.ideal ≤ J.ideal; le_refl I := le_refl I.ideal; le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := PrincipalLeftIdealCat.ext (le_antisymm h₁ h₂)
theorem le_def {I J : PrincipalLeftIdealCat R} : (I ≤ J) = (I.ideal ≤ J.ideal) := rfl
@[simp, grind =] theorem le_iff_ideal_le {I J : PrincipalLeftIdealCat R} :
    I ≤ J ↔ I.ideal ≤ J.ideal := Iff.rfl
/-- Least element `⊥ = span 0` in `PrincipalLeftIdealCat R`. -/
instance instOrderBot : OrderBot (PrincipalLeftIdealCat R) where
  bot := span 0
  bot_le _ := by rw [le_iff_ideal_le, span_ideal, Ideal.span_singleton_eq_bot.mpr rfl]; exact bot_le
/-- The bottom object `⊥` of `PrincipalLeftIdealCat R` equals `span 0`. -/
theorem bot_eq_span_zero : (⊥ : PrincipalLeftIdealCat R) = span 0 := rfl
@[simp, grind =] theorem bot_ideal : (⊥ : PrincipalLeftIdealCat R).ideal = ⊥ :=
  Ideal.span_singleton_eq_bot.mpr rfl
/-- Greatest element `⊤ = span 1` in `PrincipalLeftIdealCat R`. -/
instance instOrderTop : OrderTop (PrincipalLeftIdealCat R) where
  top := span 1
  le_top _ := by rw [le_iff_ideal_le, span_ideal, Ideal.span_singleton_one]; exact le_top
/-- The top object `⊤` of `PrincipalLeftIdealCat R` equals `span 1`. -/
theorem top_eq_span_one : (⊤ : PrincipalLeftIdealCat R) = span 1 := rfl
@[simp, grind =] theorem top_ideal : (⊤ : PrincipalLeftIdealCat R).ideal = ⊤ :=
  Ideal.span_singleton_one
/-- Bounded order structure on `PrincipalLeftIdealCat R`. -/
instance instBoundedOrder : BoundedOrder (PrincipalLeftIdealCat R) :=
  { instOrderBot, instOrderTop with }

/-- Subobject structure on `PrincipalLeftIdealCat R` via set inclusions (`s = 1`). -/
instance instCategoryWithSubobjects : CategoryWithSubobjects (PrincipalLeftIdealCat R) where
  incl hab := ⟨Set.inclusion hab, ⟨1, fun x ↦ (mul_one (x : R)).symm⟩⟩
  incl_refl _ := hom_ext fun _ ↦ rfl; incl_trans _ _ := hom_ext fun _ ↦ rfl
  mono_incl {_ K} _ := ⟨fun {I} _ _ hcomp ↦
    hom_ext fun x ↦ congrArg (fun k : I ⟶ K ↦ (Hom.toFun k x : R)) hcomp⟩
  of_comp_incl {I _ K h} _ _ hcomp :=
    ⟨fun y hy ↦ (show (Hom.toFun h ⟨y, hy⟩ : R) = y from
        congrArg (fun k : I ⟶ K ↦ (Hom.toFun k ⟨y, hy⟩ : R)) hcomp) ▸ (Hom.toFun h ⟨y, hy⟩).2,
      hom_ext fun x ↦ congrArg (fun k : I ⟶ K ↦ (Hom.toFun k x : R)) hcomp⟩
@[simp, grind =] theorem incl_val {I J : PrincipalLeftIdealCat R} (hab : I ≤ J) (x : I.ideal) :
    (Hom.toFun (incl hab) x : R) = x := rfl
/-- When `span a ≤ span b`, right multiplication by `1` coincides with `incl`. -/
theorem rho_one_eq_incl {a b : R} (hab : span a ≤ span b) (h : a * 1 ∈ Ideal.span ({b} : Set R)) :
    rho a 1 b h = incl hab := hom_ext fun x ↦ mul_one (x : R)
/-- Canonical epi-incl factorization of `rho a s b h` through `span (a * s)`. -/
theorem isCanonicalFactorization_rho {a s b : R} (h : a * s ∈ Ideal.span ({b} : Set R)) :
    IsCanonicalFactorization (rho a s b h)
      (show span (a * s) ≤ span b from (Ideal.span_singleton_le_iff_mem _).mpr h)
      (rho a s (a * s) (Ideal.mem_span_singleton_self (a * s))) := by
  rw [isCanonicalFactorization_iff]; refine ⟨epi_of_surjective fun y ↦ ?_, hom_ext fun _ ↦ rfl⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp y.2
  exact ⟨⟨r * a, Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩⟩, Subtype.ext ((mul_assoc r a s).trans hr)⟩

/-- Every morphism in `PrincipalLeftIdealCat R` admits a canonical factorization unconditionally. -/
instance instHasCanonicalFactorizations : HasCanonicalFactorizations (PrincipalLeftIdealCat R) where
  exists_canonicalFactorization {I J} f := by
    obtain ⟨a, rfl⟩ := surjective_span I; obtain ⟨b, rfl⟩ := surjective_span J
    obtain ⟨s, hs, rfl⟩ := exists_eq_rho f
    exact ⟨span (a * s), (Ideal.span_singleton_le_iff_mem _).mpr hs,
      rho a s (a * s) (Ideal.mem_span_singleton_self (a * s)), isCanonicalFactorization_rho hs⟩

/-- Zero morphism in `PrincipalLeftIdealCat R` given by multiplication by `0`. -/
instance instZeroHom (I J : PrincipalLeftIdealCat R) : Zero (I ⟶ J) :=
  ⟨⟨fun _ ↦ 0, ⟨0, fun x ↦ (mul_zero (x : R)).symm⟩⟩⟩
/-- Pointwise addition of morphisms in `PrincipalLeftIdealCat R`. -/
instance instAddHom (I J : PrincipalLeftIdealCat R) : Add (I ⟶ J) :=
  ⟨fun f g ↦ ⟨fun x ↦ f.toFun x + g.toFun x,
    let ⟨s, hs⟩ := f.exists_rightMul; let ⟨t, ht⟩ := g.exists_rightMul
    ⟨s + t, fun x ↦ by
      change (f.toFun x : R) + (g.toFun x : R) = (x : R) * (s + t); rw [hs x, ht x, mul_add]⟩⟩⟩
/-- Pointwise negation of morphisms in `PrincipalLeftIdealCat R`. -/
instance instNegHom (I J : PrincipalLeftIdealCat R) : Neg (I ⟶ J) :=
  ⟨fun f ↦ ⟨fun x ↦ -f.toFun x, let ⟨s, hs⟩ := f.exists_rightMul
    ⟨-s, fun x ↦ by change -(f.toFun x : R) = (x : R) * (-s); rw [hs x, mul_neg]⟩⟩⟩
/-- Pointwise subtraction of morphisms in `PrincipalLeftIdealCat R`. -/
instance instSubHom (I J : PrincipalLeftIdealCat R) : Sub (I ⟶ J) :=
  ⟨fun f g ↦ ⟨fun x ↦ f.toFun x - g.toFun x,
    let ⟨s, hs⟩ := f.exists_rightMul; let ⟨t, ht⟩ := g.exists_rightMul
    ⟨s - t, fun x ↦ by
      change (f.toFun x : R) - (g.toFun x : R) = (x : R) * (s - t); rw [hs x, ht x, mul_sub]⟩⟩⟩
/-- Additive commutative group structure on hom-sets of `PrincipalLeftIdealCat R`. -/
instance instAddCommGroupHom (I J : PrincipalLeftIdealCat R) : AddCommGroup (I ⟶ J) where
  nsmul := nsmulRec; zsmul := zsmulRec; nsmul_zero _ := rfl; nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl; zsmul_succ' _ _ := rfl; zsmul_neg' _ _ := rfl
  add_assoc _ _ _ := hom_ext fun _ ↦ add_assoc _ _ _; add_comm _ _ := hom_ext fun _ ↦ add_comm _ _
  zero_add _ := hom_ext fun _ ↦ zero_add _; add_zero _ := hom_ext fun _ ↦ add_zero _
  neg_add_cancel _ := hom_ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := hom_ext fun _ ↦ sub_eq_add_neg _ _

@[simp, grind =] theorem zero_toFun_val (I J : PrincipalLeftIdealCat R) (x : I.ideal) :
    (Hom.toFun (0 : I ⟶ J) x : R) = 0 := rfl
@[simp, grind =] theorem add_toFun_val {I J : PrincipalLeftIdealCat R} (f g : I ⟶ J) (x : I.ideal) :
    (Hom.toFun (f + g) x : R) = (Hom.toFun f x : R) + (Hom.toFun g x : R) := rfl
@[simp, grind =] theorem neg_toFun_val {I J : PrincipalLeftIdealCat R} (f : I ⟶ J) (x : I.ideal) :
    (Hom.toFun (-f) x : R) = -(Hom.toFun f x : R) := rfl
@[simp, grind =] theorem sub_toFun_val {I J : PrincipalLeftIdealCat R} (f g : I ⟶ J) (x : I.ideal) :
    (Hom.toFun (f - g) x : R) = (Hom.toFun f x : R) - (Hom.toFun g x : R) := rfl
@[simp, grind =] theorem rho_add_rho {a s t b : R} (hs : a * s ∈ Ideal.span ({b} : Set R))
    (ht : a * t ∈ Ideal.span ({b} : Set R)) :
    rho a s b hs + rho a t b ht = rho a (s + t) b (by rw [mul_add]; exact add_mem hs ht) :=
  hom_ext fun x ↦ (mul_add (x : R) s t).symm
@[simp, grind =] theorem rho_zero (a b : R) (h : a * 0 ∈ Ideal.span ({b} : Set R)) :
    rho a 0 b h = 0 := hom_ext fun x ↦ mul_zero (x : R)
@[simp, grind =] theorem neg_rho {a s b : R} (hs : a * s ∈ Ideal.span ({b} : Set R)) :
    -rho a s b hs = rho a (-s) b (by rw [mul_neg]; exact neg_mem hs) :=
  hom_ext fun x ↦ (mul_neg (x : R) s).symm

/-- `PrincipalLeftIdealCat R` is preadditive for every associative unital ring `R`. -/
instance instPreadditive : Preadditive (PrincipalLeftIdealCat R) where
  homGroup := instAddCommGroupHom
  add_comp _ _ _ f f' g := hom_ext fun x ↦ by
    obtain ⟨u, hu⟩ := g.exists_rightMul
    change (g.toFun (f.toFun x + f'.toFun x) : R) =
      (g.toFun (f.toFun x) : R) + (g.toFun (f'.toFun x) : R)
    rw [hu, hu, hu]; exact add_mul (f.toFun x : R) (f'.toFun x : R) u
  comp_add _ _ _ _ _ _ := hom_ext fun _ ↦ rfl

/-- The zero ideal `⊥ = span 0` is a zero object in `PrincipalLeftIdealCat R`. -/
theorem isZero_bot : Limits.IsZero (⊥ : PrincipalLeftIdealCat R) where
  unique_to _ := ⟨⟨⟨0⟩, fun f ↦ hom_ext fun x ↦ by
    obtain ⟨s, hs⟩ := f.exists_rightMul
    have hx0 : (x : R) = 0 :=
      (Submodule.mem_bot R).mp (show (x : R) ∈ (⊥ : Ideal R) from bot_ideal (R := R) ▸ x.2)
    change (Hom.toFun f x : R) = 0; rw [hs x, hx0, zero_mul]⟩⟩
  unique_from _ := ⟨⟨⟨0⟩, fun f ↦ hom_ext fun x ↦ (Submodule.mem_bot R).mp
    (show (Hom.toFun f x : R) ∈ (⊥ : Ideal R) from bot_ideal (R := R) ▸ (Hom.toFun f x).2)⟩⟩
/-- `PrincipalLeftIdealCat R` has a zero object, witnessed by `⊥`. -/
instance instHasZeroObject : Limits.HasZeroObject (PrincipalLeftIdealCat R) := ⟨⟨⊥, isZero_bot⟩⟩
/-- `PrincipalLeftIdealCat R` is preadditive with zero object. -/
instance instIsPreadditiveWithZero : IsPreadditiveWithZero (PrincipalLeftIdealCat R) where

/-- Endomorphism constructor `ρ(a, s, a)` packaged in `End (span a)`. -/
def rhoEnd (a s : R) (h : a * s ∈ Ideal.span ({a} : Set R)) : End (span a) := End.of (rho a s a h)
@[simp, grind =] theorem rhoEnd_asHom (a s : R) (h : a * s ∈ Ideal.span ({a} : Set R)) :
    (rhoEnd a s h).asHom = rho a s a h := rfl
/-- Endomorphism ring operations on `End (span a)` and `(End (span a))ᵐᵒᵖ`. -/
theorem rho_end_ring {a s t : R} (hs : a * s ∈ Ideal.span ({a} : Set R))
    (ht : a * t ∈ Ideal.span ({a} : Set R)) :
    rhoEnd a s hs + rhoEnd a t ht = rhoEnd a (s + t) (by rw [mul_add]; exact add_mem hs ht) ∧
      MulOpposite.op (rhoEnd a s hs) * MulOpposite.op (rhoEnd a t ht) =
        MulOpposite.op (rhoEnd a (s * t) (by rw [← mul_assoc]; exact rightMul_mem_span hs ht)) :=
  ⟨End.ext (rho_add_rho hs ht), MulOpposite.unop_injective (End.ext (rho_comp_rho_same hs ht))⟩

/-- Canonical proper cone `ρ^d` with vertex `span d` and component `x ↦ x * d` (epi at `⊤`). -/
def rhoCone (d : R) : ProperCone (PrincipalLeftIdealCat R) where
  vertex := span d; incl_comp _ := hom_ext fun _ ↦ rfl
  component _ :=
    ⟨fun x ↦ ⟨(x : R) * d, Ideal.mem_span_singleton'.mpr ⟨(x : R), rfl⟩⟩, ⟨d, fun _ ↦ rfl⟩⟩
  exists_epi := ⟨⊤, epi_of_surjective fun y ↦ by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp y.2
    exact ⟨⟨r, top_ideal (R := R) ▸ Submodule.mem_top⟩, Subtype.ext hr⟩⟩
@[simp, grind =] theorem rhoCone_vertex (d : R) : (rhoCone d).vertex = span d := rfl
@[simp, grind =] theorem rhoCone_component_val (d : R) (I : PrincipalLeftIdealCat R) (x : I.ideal) :
    (Hom.toFun ((rhoCone d).component I) x : R) = (x : R) * d := rfl
/-- For an idempotent `e : R`, `(rhoCone e).component (span e)` is the identity. -/
theorem rhoCone_component_idempotent {e : R} (he : IsIdempotentElem e) :
    (rhoCone e).component (span e) = 𝟙 (span e) := hom_ext fun x ↦ by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.2; change (x : R) * e = x
  rw [← hr, mul_assoc, he.eq]

/-- For an idempotent `e : R`, `rhoCone e` is an idempotent normal cone with vertex `span e`. -/
def idempotentNormalCone {e : R} (he : IsIdempotentElem e) :
    NormalCone (PrincipalLeftIdealCat R) :=
  ⟨(rhoCone e).toCone, ⟨span e,
    (rhoCone_component_idempotent he).symm ▸ inferInstanceAs (IsIso (𝟙 (span e)))⟩⟩
@[simp, grind =] theorem idempotentNormalCone_vertex {e : R} (he : IsIdempotentElem e) :
    (idempotentNormalCone he).vertex = span e := rfl
@[simp, grind =] theorem idempotentNormalCone_component_self {e : R} (he : IsIdempotentElem e) :
    (idempotentNormalCone he).component (span e) = 𝟙 (span e) := rhoCone_component_idempotent he

end PrincipalLeftIdealCat

/-! ### Principal right ideal category `ℝ(R)` and opposite-ring equivalence -/

/-- Object type of the principal right ideal category `ℝ(R)` of an associative unital ring `R`. -/
@[ext] structure PrincipalRightIdealCat (R : Type u) [Ring R] where
  /-- The underlying right ideal `aR` of `R`. -/
  ideal : Submodule Rᵐᵒᵖ R
  /-- Witness that `ideal` is generated as a right ideal by a single element (`∃ a, ideal = aR`). -/
  isPrincipal : ∃ a : R, ideal = Submodule.span Rᵐᵒᵖ ({a} : Set R)

namespace PrincipalRightIdealCat
variable {R : Type u} [Ring R]

/-- The principal right ideal object `aR = Submodule.span Rᵐᵒᵖ {a}` generated by `a : R`. -/
def span (a : R) : PrincipalRightIdealCat R := ⟨Submodule.span Rᵐᵒᵖ ({a} : Set R), ⟨a, rfl⟩⟩
@[simp, grind =] theorem span_ideal (a : R) :
    (span a).ideal = Submodule.span Rᵐᵒᵖ ({a} : Set R) := rfl
theorem span_eq_span_iff_greenR {a b : R} : span a = span b ↔ Semigroup.GreenR a b :=
  ⟨fun h ↦ greenR_iff_rightSpan_eq.mpr (congrArg ideal h),
    fun h ↦ PrincipalRightIdealCat.ext (greenR_iff_rightSpan_eq.mp h)⟩
/-- Every object of `PrincipalRightIdealCat R` is of the form `span a` for some `a : R`. -/
theorem surjective_span : Function.Surjective (span (R := R)) :=
  fun I ↦ let ⟨a, ha⟩ := I.isPrincipal; ⟨a, PrincipalRightIdealCat.ext ha.symm⟩

/-- Morphisms in `PrincipalRightIdealCat R`: left translations `x ↦ s * x` from `I` to `J`. -/
@[ext] structure Hom (I J : PrincipalRightIdealCat R) where
  /-- Underlying map `I.ideal → J.ideal`. -/
  toFun : I.ideal → J.ideal
  /-- Existence of `s : R` acting by left translation `x ↦ s * x`. -/
  exists_leftMul : ∃ s : R, ∀ x : I.ideal, (toFun x : R) = s * (x : R)

/-- Small category structure on `PrincipalRightIdealCat R` with diagrammatic composition. -/
instance instSmallCategory : SmallCategory (PrincipalRightIdealCat R) where
  Hom := Hom; id _ := ⟨id, ⟨1, fun x ↦ (one_mul (x : R)).symm⟩⟩
  comp f g := ⟨g.toFun ∘ f.toFun,
    let ⟨s, hs⟩ := f.exists_leftMul; let ⟨t, ht⟩ := g.exists_leftMul
    ⟨t * s, fun x ↦ by
      change (g.toFun (f.toFun x) : R) = (t * s) * (x : R); rw [ht (f.toFun x), hs x, mul_assoc]⟩⟩

/-- Extensionality for morphisms in `PrincipalRightIdealCat R` by pointwise equality in `R`. -/
theorem hom_ext {I J : PrincipalRightIdealCat R} {f g : I ⟶ J}
    (h : ∀ x : I.ideal, (Hom.toFun f x : R) = (Hom.toFun g x : R)) : f = g :=
  Hom.ext (funext fun x ↦ Subtype.ext (h x))
@[simp, grind =] theorem id_toFun_val (I : PrincipalRightIdealCat R) (x : I.ideal) :
    (Hom.toFun (𝟙 I) x : R) = x := rfl
@[simp, grind =] theorem comp_toFun_val {I J K : PrincipalRightIdealCat R} (f : I ⟶ J) (g : J ⟶ K)
    (x : I.ideal) : (Hom.toFun (f ≫ g) x : R) = (Hom.toFun g (Hom.toFun f x) : R) := rfl
/-- The underlying map of `eqToHom` in `PrincipalRightIdealCat R` acts as identity in `R`. -/
theorem eqToHom_toFun_val {I J : PrincipalRightIdealCat R} (h : I = J) (x : I.ideal) :
    (Hom.toFun (eqToHom h) x : R) = x := by subst h; rfl
/-- A morphism in `PrincipalRightIdealCat R` whose underlying map is surjective is `Epi`. -/
theorem epi_of_surjective {I J : PrincipalRightIdealCat R} {f : I ⟶ J}
    (hf : Function.Surjective (Hom.toFun f)) : Epi f where
  left_cancellation _ _ hcomp := hom_ext fun y ↦ by
    obtain ⟨x, rfl⟩ := hf y; exact congrArg (fun k ↦ (Hom.toFun k x : R)) hcomp

/-- Left multiplication by `s` sends `aR` into `bR` whenever `s * a ∈ bR`. -/
theorem leftMul_mem_rightSpan {a s b y : R} (hy : y ∈ Submodule.span Rᵐᵒᵖ ({a} : Set R))
    (h : s * a ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R)) :
    s * y ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R) := by
  obtain ⟨r, rfl⟩ := mem_rightSpan_singleton_iff.mp hy
  obtain ⟨q, hq⟩ := mem_rightSpan_singleton_iff.mp h
  exact mem_rightSpan_singleton_iff.mpr ⟨q * r, by rw [← mul_assoc, hq, mul_assoc]⟩

/-- The left-translation morphism `λ(a, s, b) : span a ⟶ span b` sending `x ∈ aR` to `s * x`. -/
def lam (a s b : R) (h : s * a ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R)) : span a ⟶ span b :=
  ⟨fun x ↦ ⟨s * (x : R), leftMul_mem_rightSpan x.2 h⟩, ⟨s, fun _ ↦ rfl⟩⟩
@[simp, grind =] theorem lam_val (a s b : R) (h : s * a ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R))
    (x : (span a).ideal) : (Hom.toFun (lam a s b h) x : R) = s * (x : R) := rfl
theorem lam_eq_lam_iff {a s t b : R} (h₁ : s * a ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R))
    (h₂ : t * a ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R)) :
    lam a s b h₁ = lam a t b h₂ ↔ s * a = t * a := by
  refine ⟨fun heq ↦ congrArg (fun f : span a ⟶ span b ↦
    (Hom.toFun f ⟨a, Submodule.mem_span_singleton_self a⟩ : R)) heq, fun heq ↦ hom_ext fun x ↦ ?_⟩
  obtain ⟨r, hr⟩ := mem_rightSpan_singleton_iff.mp x.2
  change s * (x : R) = t * (x : R); rw [← hr, ← mul_assoc, heq, mul_assoc]
@[simp, grind =] theorem lam_one_self (a : R) (h : 1 * a ∈ Submodule.span Rᵐᵒᵖ ({a} : Set R)) :
    lam a 1 a h = 𝟙 (span a) := hom_ext fun x ↦ one_mul (x : R)
@[simp, grind =] theorem lam_comp_lam_same {a s b t d : R}
    (h₁ : s * a ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R))
    (h₂ : t * b ∈ Submodule.span Rᵐᵒᵖ ({d} : Set R)) : lam a s b h₁ ≫ lam b t d h₂ =
      lam a (t * s) d (by rw [mul_assoc]; exact leftMul_mem_rightSpan h₁ h₂) :=
  hom_ext fun x ↦ (mul_assoc t s (x : R)).symm
/-- Composition rule for left translations when `bR = cR` (`Semigroup.GreenR b c`). -/
theorem lam_comp_lam {a s b c t d : R} (h₁ : s * a ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R))
    (hbc : Semigroup.GreenR b c) (h₂ : t * c ∈ Submodule.span Rᵐᵒᵖ ({d} : Set R)) :
    lam a s b h₁ ≫ eqToHom (span_eq_span_iff_greenR.mpr hbc) ≫ lam c t d h₂ =
      lam a (t * s) d (by
        rw [mul_assoc]; exact leftMul_mem_rightSpan (greenR_iff_rightSpan_eq.mp hbc ▸ h₁) h₂) := by
  refine hom_ext fun x ↦ ?_
  rw [comp_toFun_val, comp_toFun_val, lam_val, eqToHom_toFun_val, lam_val, lam_val, mul_assoc]
/-- Every morphism `span a ⟶ span b` in `PrincipalRightIdealCat R` equals `lam a s b h`. -/
theorem exists_eq_lam {a b : R} (f : span a ⟶ span b) :
    ∃ (s : R) (h : s * a ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R)), f = lam a s b h := by
  obtain ⟨s, hs⟩ := f.exists_leftMul
  let x₀ : (span a).ideal := ⟨a, Submodule.mem_span_singleton_self a⟩
  exact ⟨s, hs x₀ ▸ (Hom.toFun f x₀).2, hom_ext hs⟩

/-- Right-ideal to opposite-ring left-ideal carrier map. -/
def rightIdealToLeftOp (I : Submodule Rᵐᵒᵖ R) : Ideal Rᵐᵒᵖ where
  carrier := {x : Rᵐᵒᵖ | x.unop ∈ I}
  zero_mem' := I.zero_mem; add_mem' ha hb := I.add_mem ha hb; smul_mem' c _ hx := I.smul_mem c hx
/-- Opposite-ring left-ideal to right-ideal carrier map. -/
def leftOpToRightIdeal (J : Ideal Rᵐᵒᵖ) : Submodule Rᵐᵒᵖ R where
  carrier := {x : R | MulOpposite.op x ∈ J}; zero_mem' := J.zero_mem; add_mem' := J.add_mem
  smul_mem' c x hx := by
    have hmul : MulOpposite.op (x * c.unop) = c • MulOpposite.op x := MulOpposite.unop_injective rfl
    change MulOpposite.op (x * c.unop) ∈ J; rw [hmul]; exact J.smul_mem c hx

/-- `rightIdealToLeftOp` maps the right ideal `aR` to the left ideal `(Rᵐᵒᵖ) * op a`. -/
theorem rightIdealToLeftOp_span (a : R) : rightIdealToLeftOp (Submodule.span Rᵐᵒᵖ ({a} : Set R)) =
    Ideal.span ({MulOpposite.op a} : Set Rᵐᵒᵖ) := by
  ext x; change x.unop ∈ Submodule.span Rᵐᵒᵖ ({a} : Set R) ↔ _
  rw [mem_rightSpan_singleton_iff, Ideal.mem_span_singleton']
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨MulOpposite.op r, MulOpposite.unop_injective hr⟩,
    fun ⟨r, hr⟩ ↦ ⟨r.unop, congrArg MulOpposite.unop hr⟩⟩
/-- `leftOpToRightIdeal` maps the opposite left ideal `(Rᵐᵒᵖ)a` to `a.unop * R`. -/
theorem leftOpToRightIdeal_span (a : Rᵐᵒᵖ) : leftOpToRightIdeal (Ideal.span ({a} : Set Rᵐᵒᵖ)) =
    Submodule.span Rᵐᵒᵖ ({a.unop} : Set R) := by
  ext x; change MulOpposite.op x ∈ Ideal.span ({a} : Set Rᵐᵒᵖ) ↔ _
  rw [Ideal.mem_span_singleton', mem_rightSpan_singleton_iff]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r.unop, congrArg MulOpposite.unop hr⟩,
    fun ⟨r, hr⟩ ↦ ⟨MulOpposite.op r, MulOpposite.unop_injective hr⟩⟩

/-- Covariant functor `PrincipalRightIdealCat R ⥤ PrincipalLeftIdealCat Rᵐᵒᵖ`. -/
def toLeftOp : PrincipalRightIdealCat R ⥤ PrincipalLeftIdealCat Rᵐᵒᵖ where
  obj I := ⟨rightIdealToLeftOp I.ideal,
    let ⟨a, ha⟩ := I.isPrincipal; ⟨MulOpposite.op a, ha ▸ rightIdealToLeftOp_span a⟩⟩
  map f := ⟨fun x ↦ ⟨MulOpposite.op (f.toFun ⟨x.1.unop, x.2⟩).1, (f.toFun ⟨x.1.unop, x.2⟩).2⟩,
    let ⟨s, hs⟩ := f.exists_leftMul
    ⟨MulOpposite.op s, fun x ↦ MulOpposite.unop_injective (hs ⟨x.1.unop, x.2⟩)⟩⟩
/-- Inverse functor `PrincipalLeftIdealCat Rᵐᵒᵖ ⥤ PrincipalRightIdealCat R`. -/
def fromLeftOp : PrincipalLeftIdealCat Rᵐᵒᵖ ⥤ PrincipalRightIdealCat R where
  obj J := ⟨leftOpToRightIdeal J.ideal,
    let ⟨a, ha⟩ := J.isPrincipal; ⟨a.unop, ha ▸ leftOpToRightIdeal_span a⟩⟩
  map g :=
    ⟨fun x ↦ ⟨(g.toFun ⟨MulOpposite.op x.1, x.2⟩).1.unop, (g.toFun ⟨MulOpposite.op x.1, x.2⟩).2⟩,
      let ⟨s, hs⟩ := g.exists_rightMul
      ⟨s.unop, fun x ↦ congrArg MulOpposite.unop (hs ⟨MulOpposite.op x.1, x.2⟩)⟩⟩

@[simp, grind =] theorem fromLeftOp_toLeftOp_obj (I : PrincipalRightIdealCat R) :
    fromLeftOp.obj (toLeftOp.obj I) = I :=
  PrincipalRightIdealCat.ext (Submodule.ext fun _ ↦ Iff.rfl)
@[simp, grind =] theorem toLeftOp_fromLeftOp_obj (J : PrincipalLeftIdealCat Rᵐᵒᵖ) :
    toLeftOp.obj (fromLeftOp.obj J) = J :=
  PrincipalLeftIdealCat.ext (Submodule.ext fun _ ↦ Iff.rfl)
@[simp, grind =] theorem toLeftOp_span (a : R) :
    toLeftOp.obj (span a) = PrincipalLeftIdealCat.span (MulOpposite.op a) :=
  PrincipalLeftIdealCat.ext (rightIdealToLeftOp_span a)
@[simp, grind =] theorem fromLeftOp_span (a : Rᵐᵒᵖ) :
    fromLeftOp.obj (PrincipalLeftIdealCat.span a) = span a.unop :=
  PrincipalRightIdealCat.ext (leftOpToRightIdeal_span a)

/-- Explicit categorical equivalence `PrincipalRightIdealCat R ≌ PrincipalLeftIdealCat Rᵐᵒᵖ`. -/
def catEquivLeftOp : PrincipalRightIdealCat R ≌ PrincipalLeftIdealCat Rᵐᵒᵖ where
  functor := toLeftOp; inverse := fromLeftOp
  unitIso := NatIso.ofComponents (fun I ↦ eqToIso (fromLeftOp_toLeftOp_obj I).symm) fun _ ↦
    hom_ext fun _ ↦ by
      simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map, eqToIso.hom,
        comp_toFun_val, eqToHom_toFun_val]; rfl
  counitIso := NatIso.ofComponents (fun J ↦ eqToIso (toLeftOp_fromLeftOp_obj J)) fun _ ↦
    PrincipalLeftIdealCat.hom_ext fun _ ↦ by
      simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map, eqToIso.hom,
        PrincipalLeftIdealCat.comp_toFun_val, PrincipalLeftIdealCat.eqToHom_toFun_val]; rfl
  functor_unitIso_comp I := PrincipalLeftIdealCat.hom_ext fun x ↦ by
    simp only [Functor.id_obj, Functor.comp_obj, NatIso.ofComponents_hom_app, eqToIso.hom,
      PrincipalLeftIdealCat.comp_toFun_val, PrincipalLeftIdealCat.eqToHom_toFun_val,
      PrincipalLeftIdealCat.id_toFun_val]
    change MulOpposite.op (Hom.toFun (eqToHom (fromLeftOp_toLeftOp_obj I).symm)
      ⟨x.1.unop, x.2⟩ : R) = x.1
    rw [eqToHom_toFun_val, MulOpposite.op_unop]

/-- Partial order on `PrincipalRightIdealCat R` given by right-ideal inclusion. -/
instance instPartialOrder : PartialOrder (PrincipalRightIdealCat R) where
  le I J := I.ideal ≤ J.ideal; le_refl I := le_refl I.ideal; le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := PrincipalRightIdealCat.ext (le_antisymm h₁ h₂)
theorem le_def {I J : PrincipalRightIdealCat R} : (I ≤ J) = (I.ideal ≤ J.ideal) := rfl
@[simp, grind =] theorem le_iff_ideal_le {I J : PrincipalRightIdealCat R} :
    I ≤ J ↔ I.ideal ≤ J.ideal := Iff.rfl

/-- Order isomorphism between `PrincipalRightIdealCat R` and `PrincipalLeftIdealCat Rᵐᵒᵖ`. -/
def toLeftOpOrderIso : PrincipalRightIdealCat R ≃o PrincipalLeftIdealCat Rᵐᵒᵖ where
  toFun := toLeftOp.obj; invFun := fromLeftOp.obj
  left_inv := fromLeftOp_toLeftOp_obj; right_inv := toLeftOp_fromLeftOp_obj
  map_rel_iff' := ⟨fun h x hx ↦ h (x := MulOpposite.op x) hx, fun h x hx ↦ h (x := x.unop) hx⟩
@[simp, grind =] theorem toLeftOpOrderIso_apply (I : PrincipalRightIdealCat R) :
    toLeftOpOrderIso I = toLeftOp.obj I := rfl
@[simp, grind =] theorem toLeftOpOrderIso_symm_apply (J : PrincipalLeftIdealCat Rᵐᵒᵖ) :
    toLeftOpOrderIso.symm J = fromLeftOp.obj J := rfl

/-- Least element `⊥ = span 0` in `PrincipalRightIdealCat R`. -/
instance instOrderBot : OrderBot (PrincipalRightIdealCat R) where
  bot := span 0
  bot_le _ := by
    rw [le_iff_ideal_le, span_ideal, Submodule.span_singleton_eq_bot.mpr rfl]; exact bot_le
@[simp, grind =] theorem bot_ideal : (⊥ : PrincipalRightIdealCat R).ideal = ⊥ :=
  Submodule.span_singleton_eq_bot.mpr rfl
/-- Greatest element `⊤ = span 1` in `PrincipalRightIdealCat R`. -/
instance instOrderTop : OrderTop (PrincipalRightIdealCat R) where
  top := span 1
  le_top _ := by
    rw [le_iff_ideal_le, span_ideal]; exact fun x _ ↦ mem_rightSpan_singleton_iff.mpr ⟨x, one_mul x⟩
@[simp, grind =] theorem top_ideal : (⊤ : PrincipalRightIdealCat R).ideal = ⊤ :=
  top_unique fun x _ ↦ mem_rightSpan_singleton_iff.mpr ⟨x, one_mul x⟩
/-- Bounded order structure on `PrincipalRightIdealCat R`. -/
instance instBoundedOrder : BoundedOrder (PrincipalRightIdealCat R) :=
  { instOrderBot, instOrderTop with }

/-- Subobject structure on `PrincipalRightIdealCat R` via set inclusions (`s = 1`). -/
instance instCategoryWithSubobjects : CategoryWithSubobjects (PrincipalRightIdealCat R) where
  incl hab := ⟨Set.inclusion hab, ⟨1, fun x ↦ (one_mul (x : R)).symm⟩⟩
  incl_refl _ := hom_ext fun _ ↦ rfl; incl_trans _ _ := hom_ext fun _ ↦ rfl
  mono_incl {_ K} _ := ⟨fun {I} _ _ hcomp ↦
    hom_ext fun x ↦ congrArg (fun k : I ⟶ K ↦ (Hom.toFun k x : R)) hcomp⟩
  of_comp_incl {I _ K h} _ _ hcomp :=
    ⟨fun y hy ↦ (show (Hom.toFun h ⟨y, hy⟩ : R) = y from
        congrArg (fun k : I ⟶ K ↦ (Hom.toFun k ⟨y, hy⟩ : R)) hcomp) ▸ (Hom.toFun h ⟨y, hy⟩).2,
      hom_ext fun x ↦ congrArg (fun k : I ⟶ K ↦ (Hom.toFun k x : R)) hcomp⟩
@[simp, grind =] theorem incl_val {I J : PrincipalRightIdealCat R} (hab : I ≤ J) (x : I.ideal) :
    (Hom.toFun (incl hab) x : R) = x := rfl

/-- Every morphism in `PrincipalRightIdealCat R` admits a canonical factorization. -/
instance instHasCanonicalFactorizations :
    HasCanonicalFactorizations (PrincipalRightIdealCat R) where
  exists_canonicalFactorization {I J} f := by
    obtain ⟨a, rfl⟩ := surjective_span I; obtain ⟨b, rfl⟩ := surjective_span J
    obtain ⟨s, hs, rfl⟩ := exists_eq_lam f
    have hle : span (s * a) ≤ span b := (Submodule.span_singleton_le_iff_mem _ _).mpr hs
    refine ⟨span (s * a), hle, lam a s (s * a) (Submodule.mem_span_singleton_self (s * a)), ?_⟩
    rw [isCanonicalFactorization_iff]; refine ⟨epi_of_surjective fun y ↦ ?_, hom_ext fun _ ↦ rfl⟩
    obtain ⟨r, hr⟩ := mem_rightSpan_singleton_iff.mp y.2
    exact ⟨⟨a * r, mem_rightSpan_singleton_iff.mpr ⟨r, rfl⟩⟩,
      Subtype.ext ((mul_assoc s a r).symm.trans hr)⟩

/-- Zero morphism in `PrincipalRightIdealCat R` given by multiplication by `0`. -/
instance instZeroHom (I J : PrincipalRightIdealCat R) : Zero (I ⟶ J) :=
  ⟨⟨fun _ ↦ 0, ⟨0, fun x ↦ (zero_mul (x : R)).symm⟩⟩⟩
/-- Pointwise addition of morphisms in `PrincipalRightIdealCat R`. -/
instance instAddHom (I J : PrincipalRightIdealCat R) : Add (I ⟶ J) :=
  ⟨fun f g ↦ ⟨fun x ↦ f.toFun x + g.toFun x,
    let ⟨s, hs⟩ := f.exists_leftMul; let ⟨t, ht⟩ := g.exists_leftMul
    ⟨s + t, fun x ↦ by
      change (f.toFun x : R) + (g.toFun x : R) = (s + t) * (x : R); rw [hs x, ht x, add_mul]⟩⟩⟩
/-- Pointwise negation of morphisms in `PrincipalRightIdealCat R`. -/
instance instNegHom (I J : PrincipalRightIdealCat R) : Neg (I ⟶ J) :=
  ⟨fun f ↦ ⟨fun x ↦ -f.toFun x, let ⟨s, hs⟩ := f.exists_leftMul
    ⟨-s, fun x ↦ by change -(f.toFun x : R) = (-s) * (x : R); rw [hs x, neg_mul]⟩⟩⟩
/-- Pointwise subtraction of morphisms in `PrincipalRightIdealCat R`. -/
instance instSubHom (I J : PrincipalRightIdealCat R) : Sub (I ⟶ J) :=
  ⟨fun f g ↦ ⟨fun x ↦ f.toFun x - g.toFun x,
    let ⟨s, hs⟩ := f.exists_leftMul; let ⟨t, ht⟩ := g.exists_leftMul
    ⟨s - t, fun x ↦ by
      change (f.toFun x : R) - (g.toFun x : R) = (s - t) * (x : R); rw [hs x, ht x, sub_mul]⟩⟩⟩
/-- Additive commutative group structure on hom-sets of `PrincipalRightIdealCat R`. -/
instance instAddCommGroupHom (I J : PrincipalRightIdealCat R) : AddCommGroup (I ⟶ J) where
  nsmul := nsmulRec; zsmul := zsmulRec; nsmul_zero _ := rfl; nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl; zsmul_succ' _ _ := rfl; zsmul_neg' _ _ := rfl
  add_assoc _ _ _ := hom_ext fun _ ↦ add_assoc _ _ _; add_comm _ _ := hom_ext fun _ ↦ add_comm _ _
  zero_add _ := hom_ext fun _ ↦ zero_add _; add_zero _ := hom_ext fun _ ↦ add_zero _
  neg_add_cancel _ := hom_ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := hom_ext fun _ ↦ sub_eq_add_neg _ _

@[simp, grind =] theorem lam_add_lam {a s t b : R} (hs : s * a ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R))
    (ht : t * a ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R)) :
    lam a s b hs + lam a t b ht = lam a (s + t) b (by rw [add_mul]; exact add_mem hs ht) :=
  hom_ext fun x ↦ (add_mul s t (x : R)).symm
/-- `PrincipalRightIdealCat R` is preadditive for every associative unital ring `R`. -/
instance instPreadditive : Preadditive (PrincipalRightIdealCat R) where
  homGroup := instAddCommGroupHom
  add_comp _ _ _ f f' g := hom_ext fun x ↦ by
    obtain ⟨u, hu⟩ := g.exists_leftMul
    change (g.toFun (f.toFun x + f'.toFun x) : R) =
      (g.toFun (f.toFun x) : R) + (g.toFun (f'.toFun x) : R)
    rw [hu, hu, hu]; exact mul_add u (f.toFun x : R) (f'.toFun x : R)
  comp_add _ _ _ _ _ _ := hom_ext fun _ ↦ rfl

/-- The zero right ideal `⊥ = span 0` is a zero object in `PrincipalRightIdealCat R`. -/
theorem isZero_bot : Limits.IsZero (⊥ : PrincipalRightIdealCat R) where
  unique_to _ := ⟨⟨⟨0⟩, fun f ↦ hom_ext fun x ↦ by
    obtain ⟨s, hs⟩ := f.exists_leftMul
    have hx0 : (x : R) = 0 := (Submodule.mem_bot Rᵐᵒᵖ).mp
      (show (x : R) ∈ (⊥ : Submodule Rᵐᵒᵖ R) from bot_ideal (R := R) ▸ x.2)
    change (Hom.toFun f x : R) = 0; rw [hs x, hx0, mul_zero]⟩⟩
  unique_from _ := ⟨⟨⟨0⟩, fun f ↦ hom_ext fun x ↦ (Submodule.mem_bot Rᵐᵒᵖ).mp
    (show (Hom.toFun f x : R) ∈ (⊥ : Submodule Rᵐᵒᵖ R) from
      bot_ideal (R := R) ▸ (Hom.toFun f x).2)⟩⟩
/-- `PrincipalRightIdealCat R` has a zero object, witnessed by `⊥`. -/
instance instHasZeroObject : Limits.HasZeroObject (PrincipalRightIdealCat R) := ⟨⟨⊥, isZero_bot⟩⟩
/-- `PrincipalRightIdealCat R` is preadditive with zero object. -/
instance instIsPreadditiveWithZero : IsPreadditiveWithZero (PrincipalRightIdealCat R) where

/-- Canonical proper cone `λ^d` with vertex `span d` and component `x ↦ d * x` (epi at `⊤`). -/
def lamCone (d : R) : ProperCone (PrincipalRightIdealCat R) where
  vertex := span d; incl_comp _ := hom_ext fun _ ↦ rfl
  component _ :=
    ⟨fun x ↦ ⟨d * (x : R), mem_rightSpan_singleton_iff.mpr ⟨(x : R), rfl⟩⟩, ⟨d, fun _ ↦ rfl⟩⟩
  exists_epi := ⟨⊤, epi_of_surjective fun y ↦ by
    obtain ⟨r, hr⟩ := mem_rightSpan_singleton_iff.mp y.2
    exact ⟨⟨r, top_ideal (R := R) ▸ Submodule.mem_top⟩, Subtype.ext hr⟩⟩
@[simp, grind =] theorem lamCone_vertex (d : R) : (lamCone d).vertex = span d := rfl
@[simp, grind =] theorem lamCone_component_val (d : R) (I : PrincipalRightIdealCat R)
    (x : I.ideal) : (Hom.toFun ((lamCone d).component I) x : R) = d * (x : R) := rfl

/-- Over a von Neumann regular ring `R`, every principal right ideal `aR` is generated by an
idempotent `f : R`. -/
theorem exists_isIdempotentElem_span_singleton [Ring.IsVonNeumannRegular R] (a : R) :
    ∃ f : R, IsIdempotentElem f ∧
      Submodule.span Rᵐᵒᵖ ({a} : Set R) = Submodule.span Rᵐᵒᵖ ({f} : Set R) := by
  obtain ⟨f, hf, hspan⟩ :=
    Ring.IsVonNeumannRegular.exists_isIdempotentElem_span_singleton (MulOpposite.op a)
  have hf' : IsIdempotentElem f.unop := by
    rw [isIdempotentElem_iff] at hf ⊢; exact congrArg MulOpposite.unop hf
  have hR := congrArg fromLeftOp.obj (PrincipalLeftIdealCat.ext hspan :
    PrincipalLeftIdealCat.span (MulOpposite.op a) = PrincipalLeftIdealCat.span f)
  rw [fromLeftOp_span, fromLeftOp_span] at hR; exact ⟨f.unop, hf', congrArg ideal hR⟩

/-- For an idempotent `f : R`, `(lamCone f).component (span f)` is the identity. -/
theorem lamCone_component_idempotent {f : R} (hf : IsIdempotentElem f) :
    (lamCone f).component (span f) = 𝟙 (span f) := hom_ext fun x ↦ by
  obtain ⟨r, hr⟩ := mem_rightSpan_singleton_iff.mp x.2; change f * (x : R) = x
  rw [← hr, ← mul_assoc, hf.eq]
/-- For an idempotent `f : R`, `lamCone f` is an idempotent normal cone with vertex `span f`. -/
def idempotentNormalCone {f : R} (hf : IsIdempotentElem f) :
    NormalCone (PrincipalRightIdealCat R) :=
  ⟨(lamCone f).toCone, ⟨span f,
    (lamCone_component_idempotent hf).symm ▸ inferInstanceAs (IsIso (𝟙 (span f)))⟩⟩
@[simp, grind =] theorem idempotentNormalCone_vertex {f : R} (hf : IsIdempotentElem f) :
    (idempotentNormalCone hf).vertex = span f := rfl
@[simp, grind =] theorem idempotentNormalCone_component_self {f : R} (hf : IsIdempotentElem f) :
    (idempotentNormalCone hf).component (span f) = 𝟙 (span f) := lamCone_component_idempotent hf

end PrincipalRightIdealCat

/-! ### Green's-relation characterizations of morphisms in `𝕃(R)` and `ℝ(R)` -/

namespace PrincipalLeftIdealCat
variable {R : Type u} [Ring R]

/-- `ρ(a, s, b)` is surjective on underlying ideals if and only if
`Semigroup.GreenL (a * s) b`. -/
theorem surjective_rho_iff_greenL {a s b : R} (h : a * s ∈ Ideal.span ({b} : Set R)) :
    Function.Surjective (Hom.toFun (rho a s b h)) ↔ Semigroup.GreenL (a * s) b := by
  rw [greenL_iff_span_eq]
  refine ⟨fun hsurj ↦ le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr h) ?_, fun hL y ↦ ?_⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨x, hx⟩ := hsurj ⟨b, Ideal.mem_span_singleton_self b⟩
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.2
    exact Ideal.mem_span_singleton'.mpr ⟨r, by
      rw [← mul_assoc, hr]; exact congrArg (Subtype.val : _ → R) hx⟩
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hL.symm ▸ y.2 : (y : R) ∈ Ideal.span {a * s})
    exact ⟨⟨r * a, Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩⟩,
      Subtype.ext ((mul_assoc r a s).trans hr)⟩
/-- Over any unital ring `R`, `Semigroup.GreenL (a * s) b` implies `Epi (rho a s b h)`. -/
theorem epi_rho_of_greenL {a s b : R} (h : a * s ∈ Ideal.span ({b} : Set R))
    (hL : Semigroup.GreenL (a * s) b) : Epi (rho a s b h) :=
  epi_of_surjective ((surjective_rho_iff_greenL h).mpr hL)

/-- Exact characterization of split monomorphisms `ρ(a, s, b)` over any unital ring `R`. -/
theorem isSplitMono_rho_iff {a s b : R} (h : a * s ∈ Ideal.span ({b} : Set R)) :
    IsSplitMono (rho a s b h) ↔ ∃ s' : R, b * s' ∈ Ideal.span ({a} : Set R) ∧ a * s * s' = a := by
  refine ⟨fun hsp ↦ ?_, fun ⟨s', hs', hass'⟩ ↦ ?_⟩
  · obtain ⟨⟨g, hg⟩⟩ := hsp.exists_splitMono; obtain ⟨s', hs', rfl⟩ := exists_eq_rho g
    exact ⟨s', hs', congrArg (fun k : span a ⟶ span a ↦
      (Hom.toFun k ⟨a, Ideal.mem_span_singleton_self a⟩ : R)) hg⟩
  · have ha1 : a * 1 ∈ Ideal.span ({a} : Set R) := by
      rw [mul_one]; exact Ideal.mem_span_singleton_self a
    refine IsSplitMono.mk' ⟨rho b s' a hs', ?_⟩
    rw [rho_comp_rho_same, ← rho_one_self a ha1, rho_eq_rho_iff, ← mul_assoc, hass', mul_one]
/-- If `rho a s b h` is a split monomorphism, then `Semigroup.GreenR a (a * s)`. -/
theorem greenR_of_isSplitMono_rho {a s b : R} {h : a * s ∈ Ideal.span ({b} : Set R)}
    (hsp : IsSplitMono (rho a s b h)) : Semigroup.GreenR a (a * s) :=
  let ⟨s', _, hass'⟩ := (isSplitMono_rho_iff h).mp hsp; greenR_mul_right_iff.mpr ⟨s', hass'⟩

/-- Unconditional isomorphism characterization:
`IsIso (ρ(a, s, b)) ↔ Semigroup.GreenR a (a * s) ∧ Semigroup.GreenL (a * s) b`. -/
theorem isIso_rho_iff {a s b : R} (h : a * s ∈ Ideal.span ({b} : Set R)) :
    IsIso (rho a s b h) ↔ Semigroup.GreenR a (a * s) ∧ Semigroup.GreenL (a * s) b := by
  refine ⟨fun _ ↦ ⟨greenR_of_isSplitMono_rho (h := h) inferInstance,
    (surjective_rho_iff_greenL h).mp fun y ↦ ⟨Hom.toFun (inv (rho a s b h)) y, Subtype.ext ?_⟩⟩,
    fun ⟨hR, hL⟩ ↦ ?_⟩
  · change (Hom.toFun (inv (rho a s b h) ≫ rho a s b h) y : R) = y; rw [IsIso.inv_hom_id]; rfl
  · obtain ⟨t, hast⟩ := greenR_mul_right_iff.mp hR
    obtain ⟨_, ⟨q, hq⟩⟩ := Semigroup.greenL_monoid_iff.mp hL
    have hbt : b * t ∈ Ideal.span ({a} : Set R) :=
      Ideal.mem_span_singleton'.mpr ⟨q, by rw [← hq, mul_assoc, hast]⟩
    have ha1 : a * 1 ∈ Ideal.span ({a} : Set R) := by
      rw [mul_one]; exact Ideal.mem_span_singleton_self a
    have hb1 : b * 1 ∈ Ideal.span ({b} : Set R) := by
      rw [mul_one]; exact Ideal.mem_span_singleton_self b
    exact ⟨⟨rho b t a hbt,
      by rw [rho_comp_rho_same, ← rho_one_self a ha1, rho_eq_rho_iff, ← mul_assoc, hast, mul_one],
      by rw [rho_comp_rho_same, ← rho_one_self b hb1, rho_eq_rho_iff, ← mul_assoc, ← hq,
           mul_assoc q (a * s) t, hast, mul_assoc, hq, mul_one]⟩⟩

/-- Over a von Neumann regular ring `R`, `Epi (ρ(a, s, b)) ↔ Semigroup.GreenL (a * s) b`. -/
theorem epi_rho_iff_greenL [Ring.IsVonNeumannRegular R] {a s b : R}
    (h : a * s ∈ Ideal.span ({b} : Set R)) :
    Epi (rho a s b h) ↔ Semigroup.GreenL (a * s) b := by
  refine ⟨fun hepi ↦ ?_, epi_rho_of_greenL h⟩
  obtain ⟨e, he, hspan⟩ := Ring.IsVonNeumannRegular.exists_isIdempotentElem_span_singleton (a * s)
  let g : span b ⟶ span (b * (1 - e)) :=
    rho b (1 - e) (b * (1 - e)) (Ideal.mem_span_singleton_self _)
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (hspan ▸ Ideal.mem_span_singleton_self (a * s))
  have has_zero : a * s * (1 - e) = 0 := by rw [← hu, mul_assoc, he.mul_one_sub_self, mul_zero]
  have hcomp : rho a s b h ≫ g = 0 := hom_ext fun x ↦ by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.2; change ((x : R) * s) * (1 - e) = 0
    rw [← hr, mul_assoc r a s, mul_assoc r (a * s) (1 - e), has_zero, mul_zero]
  have hb0 : b * (1 - e) = 0 := congrArg (fun k : span b ⟶ span (b * (1 - e)) ↦
    (Hom.toFun k ⟨b, Ideal.mem_span_singleton_self b⟩ : R))
    ((Preadditive.epi_iff_cancel_zero _).mp hepi _ g hcomp)
  have hbe : b * e = b := (sub_eq_zero.mp (by simpa [mul_sub, mul_one] using hb0)).symm
  rw [greenL_iff_span_eq]
  exact le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr h)
    ((Ideal.span_singleton_le_iff_mem _).mpr (hspan.symm ▸ Ideal.mem_span_singleton'.mpr ⟨b, hbe⟩))

/-- Over a von Neumann regular ring `R`,
`IsSplitMono (ρ(a, s, b)) ↔ Semigroup.GreenR a (a * s)`. -/
theorem isSplitMono_rho_iff_greenR [Ring.IsVonNeumannRegular R] {a s b : R}
    (h : a * s ∈ Ideal.span ({b} : Set R)) :
    IsSplitMono (rho a s b h) ↔ Semigroup.GreenR a (a * s) := by
  refine ⟨greenR_of_isSplitMono_rho, fun hR ↦ ?_⟩
  obtain ⟨t, hast⟩ := greenR_mul_right_iff.mp hR
  obtain ⟨c, haca⟩ := Ring.IsVonNeumannRegular.exists_mul_self a; rw [isSplitMono_rho_iff]
  refine ⟨t * c * a, Ideal.mem_span_singleton'.mpr ⟨b * t * c, by simp only [mul_assoc]⟩, ?_⟩
  calc a * s * (t * c * a) = (a * s * t) * c * a := by simp only [mul_assoc]
    _ = a := by rw [hast, haca]

end PrincipalLeftIdealCat

namespace PrincipalRightIdealCat
variable {R : Type u} [Ring R]

/-- `λ(a, s, b)` is surjective on underlying ideals iff `Semigroup.GreenR (s * a) b`. -/
theorem surjective_lam_iff_greenR {a s b : R} (h : s * a ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R)) :
    Function.Surjective (Hom.toFun (lam a s b h)) ↔ Semigroup.GreenR (s * a) b := by
  rw [greenR_iff_rightSpan_eq]
  refine ⟨fun hsurj ↦ le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).mpr h) ?_,
    fun hR y ↦ ?_⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    obtain ⟨x, hx⟩ := hsurj ⟨b, Submodule.mem_span_singleton_self b⟩
    obtain ⟨r, hr⟩ := mem_rightSpan_singleton_iff.mp x.2
    exact mem_rightSpan_singleton_iff.mpr ⟨r, by
      rw [mul_assoc, hr]; exact congrArg (Subtype.val : _ → R) hx⟩
  · obtain ⟨r, hr⟩ := mem_rightSpan_singleton_iff.mp
      (hR.symm ▸ y.2 : (y : R) ∈ Submodule.span Rᵐᵒᵖ ({s * a} : Set R))
    exact ⟨⟨a * r, mem_rightSpan_singleton_iff.mpr ⟨r, rfl⟩⟩,
      Subtype.ext ((mul_assoc s a r).symm.trans hr)⟩
/-- Over any unital ring `R`, `Semigroup.GreenR (s * a) b` implies `Epi (lam a s b h)`. -/
theorem epi_lam_of_greenR {a s b : R} (h : s * a ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R))
    (hR : Semigroup.GreenR (s * a) b) : Epi (lam a s b h) :=
  epi_of_surjective ((surjective_lam_iff_greenR h).mpr hR)

/-- Exact characterization of split monomorphisms `λ(a, s, b)` over any unital ring `R`. -/
theorem isSplitMono_lam_iff {a s b : R} (h : s * a ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R)) :
    IsSplitMono (lam a s b h) ↔
      ∃ s' : R, s' * b ∈ Submodule.span Rᵐᵒᵖ ({a} : Set R) ∧ s' * (s * a) = a := by
  refine ⟨fun hsp ↦ ?_, fun ⟨s', hs', hs'sa⟩ ↦ ?_⟩
  · obtain ⟨⟨g, hg⟩⟩ := hsp.exists_splitMono; obtain ⟨s', hs', rfl⟩ := exists_eq_lam g
    exact ⟨s', hs', congrArg (fun k : span a ⟶ span a ↦
      (Hom.toFun k ⟨a, Submodule.mem_span_singleton_self a⟩ : R)) hg⟩
  · have ha1 : 1 * a ∈ Submodule.span Rᵐᵒᵖ ({a} : Set R) := by
      rw [one_mul]; exact Submodule.mem_span_singleton_self a
    refine IsSplitMono.mk' ⟨lam b s' a hs', ?_⟩
    rw [lam_comp_lam_same, ← lam_one_self a ha1, lam_eq_lam_iff, mul_assoc, hs'sa, one_mul]
/-- If `lam a s b h` is a split monomorphism, then `Semigroup.GreenL a (s * a)`. -/
theorem greenL_of_isSplitMono_lam {a s b : R} {h : s * a ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R)}
    (hsp : IsSplitMono (lam a s b h)) : Semigroup.GreenL a (s * a) :=
  let ⟨s', _, hs'sa⟩ := (isSplitMono_lam_iff h).mp hsp; greenL_mul_left_iff.mpr ⟨s', hs'sa⟩

/-- Isomorphism criterion: `IsIso (lam a s b h) ↔ GreenL a (s * a) ∧ GreenR (s * a) b`. -/
theorem isIso_lam_iff {a s b : R} (h : s * a ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R)) :
    IsIso (lam a s b h) ↔ Semigroup.GreenL a (s * a) ∧ Semigroup.GreenR (s * a) b := by
  refine ⟨fun _ ↦ ⟨greenL_of_isSplitMono_lam (h := h) inferInstance,
    (surjective_lam_iff_greenR h).mp fun y ↦ ⟨Hom.toFun (inv (lam a s b h)) y, Subtype.ext ?_⟩⟩,
    fun ⟨hL, hR⟩ ↦ ?_⟩
  · change (Hom.toFun (inv (lam a s b h) ≫ lam a s b h) y : R) = y; rw [IsIso.inv_hom_id]; rfl
  · obtain ⟨t, htsa⟩ := greenL_mul_left_iff.mp hL
    obtain ⟨_, ⟨q, hq⟩⟩ := Semigroup.greenR_monoid_iff.mp hR
    have htb : t * b ∈ Submodule.span Rᵐᵒᵖ ({a} : Set R) :=
      mem_rightSpan_singleton_iff.mpr ⟨q, by rw [← hq, ← mul_assoc, htsa]⟩
    have ha1 : 1 * a ∈ Submodule.span Rᵐᵒᵖ ({a} : Set R) := by
      rw [one_mul]; exact Submodule.mem_span_singleton_self a
    have hb1 : 1 * b ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R) := by
      rw [one_mul]; exact Submodule.mem_span_singleton_self b
    exact ⟨⟨lam b t a htb,
      by rw [lam_comp_lam_same, ← lam_one_self a ha1, lam_eq_lam_iff, mul_assoc, htsa, one_mul],
      by rw [lam_comp_lam_same, ← lam_one_self b hb1, lam_eq_lam_iff, mul_assoc, ← hq,
           ← mul_assoc t (s * a) q, htsa, ← mul_assoc, hq, one_mul]⟩⟩

/-- Over a von Neumann regular ring `R`, `Epi (lam a s b h) ↔ Semigroup.GreenR (s * a) b`. -/
theorem epi_lam_iff_greenR [Ring.IsVonNeumannRegular R] {a s b : R}
    (h : s * a ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R)) :
    Epi (lam a s b h) ↔ Semigroup.GreenR (s * a) b := by
  refine ⟨fun hepi ↦ ?_, epi_lam_of_greenR h⟩
  obtain ⟨f, hf, hspan⟩ := exists_isIdempotentElem_span_singleton (s * a)
  let g : span b ⟶ span ((1 - f) * b) :=
    lam b (1 - f) ((1 - f) * b) (Submodule.mem_span_singleton_self _)
  obtain ⟨u, hu⟩ := mem_rightSpan_singleton_iff.mp
    (hspan ▸ Submodule.mem_span_singleton_self (s * a))
  have hsa_zero : (1 - f) * (s * a) = 0 := by rw [← hu, ← mul_assoc, hf.one_sub_mul_self, zero_mul]
  have hcomp : lam a s b h ≫ g = 0 := hom_ext fun x ↦ by
    obtain ⟨r, hr⟩ := mem_rightSpan_singleton_iff.mp x.2; change (1 - f) * (s * (x : R)) = 0
    rw [← hr, ← mul_assoc s a r, ← mul_assoc (1 - f) (s * a) r, hsa_zero, zero_mul]
  have hb0 : (1 - f) * b = 0 := congrArg (fun k : span b ⟶ span ((1 - f) * b) ↦
    (Hom.toFun k ⟨b, Submodule.mem_span_singleton_self b⟩ : R))
    ((Preadditive.epi_iff_cancel_zero _).mp hepi _ g hcomp)
  have hfb : f * b = b := (sub_eq_zero.mp (by simpa [sub_mul, one_mul] using hb0)).symm
  rw [greenR_iff_rightSpan_eq]
  exact le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (hspan.symm ▸ mem_rightSpan_singleton_iff.mpr ⟨b, hfb⟩))

/-- Over a von Neumann regular ring `R`, `IsSplitMono (lam a s b h) ↔ GreenL a (s * a)`. -/
theorem isSplitMono_lam_iff_greenL [Ring.IsVonNeumannRegular R] {a s b : R}
    (h : s * a ∈ Submodule.span Rᵐᵒᵖ ({b} : Set R)) :
    IsSplitMono (lam a s b h) ↔ Semigroup.GreenL a (s * a) := by
  refine ⟨greenL_of_isSplitMono_lam, fun hL ↦ ?_⟩
  obtain ⟨t, htsa⟩ := greenL_mul_left_iff.mp hL
  obtain ⟨c, haca⟩ := Ring.IsVonNeumannRegular.exists_mul_self a; rw [isSplitMono_lam_iff]
  refine ⟨a * c * t, mem_rightSpan_singleton_iff.mpr ⟨c * t * b, by simp only [mul_assoc]⟩, ?_⟩
  calc (a * c * t) * (s * a) = a * c * (t * (s * a)) := by simp only [mul_assoc]
    _ = a := by rw [htsa, haca]

end PrincipalRightIdealCat

/-! ### Sharp von Neumann regularity characterizations of proper and normal ideal categories -/

section ProperAndNormalIdealCategories
variable {R : Type u} [Ring R]

namespace PrincipalLeftIdealCat

/-- Over a von Neumann regular ring `R`, every inclusion in `PrincipalLeftIdealCat R` splits. -/
instance instHasSplitInclusions [Ring.IsVonNeumannRegular R] :
    HasSplitInclusions (PrincipalLeftIdealCat R) where
  exists_retraction {I _} _ := by
    obtain ⟨a, ha⟩ := I.isPrincipal
    obtain ⟨p, hp, hap⟩ := Ring.IsVonNeumannRegular.exists_isIdempotentElem_span_singleton a
    have hIp : I.ideal = Ideal.span ({p} : Set R) := ha.trans hap
    refine ⟨⟨fun y ↦ ⟨(y : R) * p, hIp ▸ Ideal.mem_span_singleton'.mpr ⟨(y : R), rfl⟩⟩,
      ⟨p, fun _ ↦ rfl⟩⟩, ?_⟩
    rw [isRetraction_iff]; refine hom_ext fun x ↦ ?_
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hIp ▸ x.2 : (x : R) ∈ Ideal.span ({p} : Set R))
    change (x : R) * p = x; rw [← hr, mul_assoc, hp.eq]

/-- Every morphism in `PrincipalLeftIdealCat R` over a von Neumann regular ring `R` admits a normal
factorization. -/
theorem hasNormalFactorization_of_isVonNeumannRegular [Ring.IsVonNeumannRegular R]
    {I J : PrincipalLeftIdealCat R} (f : I ⟶ J) : HasNormalFactorization f := by
  obtain ⟨a, rfl⟩ := surjective_span I; obtain ⟨b, rfl⟩ := surjective_span J
  obtain ⟨s, hs, rfl⟩ := exists_eq_rho f
  obtain ⟨c, hc⟩ := Ring.IsVonNeumannRegular.exists_mul_self (a * s)
  let a₀ : R := a * (s * c * a)
  have ha₀_s : a₀ * s = a * s := by
    dsimp [a₀]; calc (a * (s * c * a)) * s = (a * s) * c * (a * s) := by simp only [mul_assoc]
      _ = a * s := hc
  have ha : span a₀ ≤ span a := (Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.mem_span_singleton'.mpr ⟨a * s * c, by dsimp [a₀]; simp only [mul_assoc]⟩)
  have hb : span (a * s) ≤ span b := (Ideal.span_singleton_le_iff_mem _).mpr hs
  have hu_mem : a₀ * s ∈ Ideal.span ({a * s} : Set R) :=
    ha₀_s ▸ Ideal.mem_span_singleton_self (a * s)
  rw [hasNormalFactorization_def]
  refine ⟨span a₀, span (a * s), ha, hb,
    rho a (s * c * a) a₀ (Ideal.mem_span_singleton_self a₀), rho a₀ s (a * s) hu_mem, ?_, ?_, ?_⟩
  · rw [isRetraction_iff]; refine hom_ext fun x ↦ ?_
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.2
    have ha₀_idem : a₀ * (s * c * a) = a₀ := by
      calc a₀ * (s * c * a) = (a₀ * s) * (c * a) := by simp only [mul_assoc]
        _ = a₀ := by rw [ha₀_s]; dsimp [a₀]; simp only [mul_assoc]
    change (x : R) * (s * c * a) = x; rw [← hr, mul_assoc, ha₀_idem]
  · rw [isIso_rho_iff]
    exact ⟨greenR_mul_right_iff.mpr ⟨c * a, by rw [ha₀_s]; dsimp [a₀]; simp only [mul_assoc]⟩,
      by rw [ha₀_s]⟩
  · refine hom_ext fun x ↦ ?_
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.2
    change ((x : R) * (s * c * a)) * s = (x : R) * s
    calc ((x : R) * (s * c * a)) * s = r * ((a * s) * c * (a * s)) := by
          rw [← hr]; simp only [mul_assoc]
      _ = (x : R) * s := by rw [hc, ← mul_assoc, hr]

/-- Over a von Neumann regular ring `R`, `PrincipalLeftIdealCat R` is a normal category. -/
instance instNormalCategory [Ring.IsVonNeumannRegular R] :
    NormalCategory (PrincipalLeftIdealCat R) where
  exists_normalFactorization := hasNormalFactorization_of_isVonNeumannRegular
  exists_idempotent_normalCone I := by
    obtain ⟨a, ha⟩ := I.isPrincipal
    obtain ⟨e, he, hae⟩ := Ring.IsVonNeumannRegular.exists_isIdempotentElem_span_singleton a
    have hIe : I = span e := PrincipalLeftIdealCat.ext (ha.trans hae)
    subst hIe; exact ⟨idempotentNormalCone he, rfl, by simp⟩
/-- Over a von Neumann regular ring `R`, `PrincipalLeftIdealCat R` is a proper category. -/
instance instProperCategory [Ring.IsVonNeumannRegular R] :
    ProperCategory (PrincipalLeftIdealCat R) := inferInstance

end PrincipalLeftIdealCat

/-- Splitting of inclusions in `PrincipalLeftIdealCat R` is equivalent to von Neumann regularity. -/
theorem hasSplitInclusions_principalLeftIdealCat_iff :
    HasSplitInclusions (PrincipalLeftIdealCat R) ↔ Ring.IsVonNeumannRegular R := by
  refine ⟨fun hsplit ↦ ?_, fun _ ↦ inferInstance⟩
  rw [Ring.isVonNeumannRegular_iff]; intro a
  have hab : PrincipalLeftIdealCat.span a ≤ PrincipalLeftIdealCat.span (1 : R) := by
    rw [PrincipalLeftIdealCat.le_iff_ideal_le, PrincipalLeftIdealCat.span_ideal,
      PrincipalLeftIdealCat.span_ideal, Ideal.span_singleton_one]; exact le_top
  obtain ⟨e, he⟩ := hsplit.exists_retraction hab; rw [isRetraction_iff] at he
  obtain ⟨s, hs⟩ := e.exists_rightMul
  let x1 : (PrincipalLeftIdealCat.span (1 : R)).ideal := ⟨1, Ideal.mem_span_singleton_self 1⟩
  obtain ⟨c, hca⟩ := Ideal.mem_span_singleton'.mp
    (((hs x1).trans (one_mul s)) ▸ (PrincipalLeftIdealCat.Hom.toFun e x1).2 :
      s ∈ Ideal.span ({a} : Set R))
  let xa : (PrincipalLeftIdealCat.span a).ideal := ⟨a, Ideal.mem_span_singleton_self a⟩
  have has : a * s = a := (hs ⟨a, hab xa.2⟩).symm.trans (congrArg
    (fun f : PrincipalLeftIdealCat.span a ⟶ PrincipalLeftIdealCat.span a ↦
      (PrincipalLeftIdealCat.Hom.toFun f xa : R)) he)
  exact ⟨c, by rw [mul_assoc, hca, has]⟩
/-- `PrincipalLeftIdealCat R` is a proper category if and only if `R` is von Neumann regular. -/
theorem properCategory_principalLeftIdealCat_iff :
    ProperCategory (PrincipalLeftIdealCat R) ↔ Ring.IsVonNeumannRegular R :=
  ⟨fun h ↦ hasSplitInclusions_principalLeftIdealCat_iff.mp h.toHasSplitInclusions,
   fun _ ↦ inferInstance⟩
/-- `PrincipalLeftIdealCat R` is a normal category if and only if `R` is von Neumann regular. -/
theorem normalCategory_principalLeftIdealCat_iff :
    NormalCategory (PrincipalLeftIdealCat R) ↔ Ring.IsVonNeumannRegular R :=
  ⟨fun h ↦ hasSplitInclusions_principalLeftIdealCat_iff.mp h.toHasSplitInclusions,
   fun _ ↦ inferInstance⟩

namespace PrincipalRightIdealCat

/-- Over a von Neumann regular ring `R`, every inclusion in `PrincipalRightIdealCat R` splits. -/
instance instHasSplitInclusions [Ring.IsVonNeumannRegular R] :
    HasSplitInclusions (PrincipalRightIdealCat R) where
  exists_retraction {I _} _ := by
    obtain ⟨a, ha⟩ := I.isPrincipal
    obtain ⟨p, hp, hap⟩ := exists_isIdempotentElem_span_singleton a
    have hIp : I.ideal = Submodule.span Rᵐᵒᵖ ({p} : Set R) := ha.trans hap
    refine ⟨⟨fun y ↦ ⟨p * (y : R), hIp ▸ mem_rightSpan_singleton_iff.mpr ⟨(y : R), rfl⟩⟩,
      ⟨p, fun _ ↦ rfl⟩⟩, ?_⟩
    rw [isRetraction_iff]; refine hom_ext fun x ↦ ?_
    obtain ⟨r, hr⟩ := mem_rightSpan_singleton_iff.mp
      (hIp ▸ x.2 : (x : R) ∈ Submodule.span Rᵐᵒᵖ ({p} : Set R))
    change p * (x : R) = x; rw [← hr, ← mul_assoc, hp.eq]

/-- Morphisms in `PrincipalRightIdealCat R` over a von Neumann regular ring factor normally. -/
theorem hasNormalFactorization_of_isVonNeumannRegular [Ring.IsVonNeumannRegular R]
    {I J : PrincipalRightIdealCat R} (f : I ⟶ J) : HasNormalFactorization f := by
  obtain ⟨a, rfl⟩ := surjective_span I; obtain ⟨b, rfl⟩ := surjective_span J
  obtain ⟨s, hs, rfl⟩ := exists_eq_lam f
  obtain ⟨c, hc⟩ := Ring.IsVonNeumannRegular.exists_mul_self (s * a)
  let a₀ : R := (a * c * s) * a
  have hs_a₀ : s * a₀ = s * a := by
    dsimp [a₀]; calc s * ((a * c * s) * a) = (s * a) * c * (s * a) := by simp only [mul_assoc]
      _ = s * a := hc
  have ha : span a₀ ≤ span a := (Submodule.span_singleton_le_iff_mem _ _).mpr
    (mem_rightSpan_singleton_iff.mpr ⟨c * (s * a), by dsimp [a₀]; simp only [mul_assoc]⟩)
  have hb : span (s * a) ≤ span b := (Submodule.span_singleton_le_iff_mem _ _).mpr hs
  have hu_mem : s * a₀ ∈ Submodule.span Rᵐᵒᵖ ({s * a} : Set R) := by
    rw [hs_a₀]; exact Submodule.mem_span_singleton_self (s * a)
  rw [hasNormalFactorization_def]
  refine ⟨span a₀, span (s * a), ha, hb,
    lam a (a * c * s) a₀ (Submodule.mem_span_singleton_self a₀), lam a₀ s (s * a) hu_mem,
    ?_, ?_, ?_⟩
  · rw [isRetraction_iff]; refine hom_ext fun x ↦ ?_
    obtain ⟨r, hr⟩ := mem_rightSpan_singleton_iff.mp x.2
    have ha₀_idem : (a * c * s) * a₀ = a₀ := by
      calc (a * c * s) * a₀ = a * c * (s * a₀) := by simp only [mul_assoc]
        _ = a₀ := by rw [hs_a₀]; dsimp [a₀]; simp only [mul_assoc]
    change (a * c * s) * (x : R) = x; rw [← hr, ← mul_assoc, ha₀_idem]
  · rw [isIso_lam_iff]
    exact ⟨greenL_mul_left_iff.mpr ⟨a * c, by rw [hs_a₀]; dsimp [a₀]; simp only [mul_assoc]⟩,
      by rw [hs_a₀]⟩
  · refine hom_ext fun x ↦ ?_
    obtain ⟨r, hr⟩ := mem_rightSpan_singleton_iff.mp x.2
    change s * ((a * c * s) * (x : R)) = s * (x : R)
    calc s * ((a * c * s) * (x : R)) = ((s * a) * c * (s * a)) * r := by rw [← hr]; noncomm_ring
      _ = (s * a) * r := by rw [hc]
      _ = s * (x : R) := by rw [mul_assoc, hr]

/-- Over a von Neumann regular ring `R`, `PrincipalRightIdealCat R` is a normal category. -/
instance instNormalCategory [Ring.IsVonNeumannRegular R] :
    NormalCategory (PrincipalRightIdealCat R) where
  exists_normalFactorization := hasNormalFactorization_of_isVonNeumannRegular
  exists_idempotent_normalCone I := by
    obtain ⟨a, ha⟩ := I.isPrincipal
    obtain ⟨f, hf, haf⟩ := exists_isIdempotentElem_span_singleton a
    have hIf : I = span f := PrincipalRightIdealCat.ext (ha.trans haf)
    subst hIf; exact ⟨idempotentNormalCone hf, idempotentNormalCone_vertex hf, by simp⟩
/-- Over a von Neumann regular ring `R`, `PrincipalRightIdealCat R` is a proper category. -/
instance instProperCategory [Ring.IsVonNeumannRegular R] :
    ProperCategory (PrincipalRightIdealCat R) := inferInstance

end PrincipalRightIdealCat

/-- Splitting of inclusions in `PrincipalRightIdealCat R` is equivalent to regularity of `R`. -/
theorem hasSplitInclusions_principalRightIdealCat_iff :
    HasSplitInclusions (PrincipalRightIdealCat R) ↔ Ring.IsVonNeumannRegular R := by
  refine ⟨fun hsplit ↦ ?_, fun _ ↦ inferInstance⟩
  rw [Ring.isVonNeumannRegular_iff]; intro a
  have hab : PrincipalRightIdealCat.span a ≤ PrincipalRightIdealCat.span (1 : R) := by
    rw [PrincipalRightIdealCat.le_iff_ideal_le, PrincipalRightIdealCat.span_ideal]
    exact fun x _ ↦ mem_rightSpan_singleton_iff.mpr ⟨x, one_mul x⟩
  obtain ⟨e, he⟩ := hsplit.exists_retraction hab; rw [isRetraction_iff] at he
  obtain ⟨s, hs⟩ := e.exists_leftMul
  let x1 : (PrincipalRightIdealCat.span (1 : R)).ideal := ⟨1, Submodule.mem_span_singleton_self 1⟩
  obtain ⟨c, hac⟩ := mem_rightSpan_singleton_iff.mp
    (((hs x1).trans (mul_one s)) ▸ (PrincipalRightIdealCat.Hom.toFun e x1).2 :
      s ∈ Submodule.span Rᵐᵒᵖ ({a} : Set R))
  let xa : (PrincipalRightIdealCat.span a).ideal := ⟨a, Submodule.mem_span_singleton_self a⟩
  have hsa : s * a = a := (hs ⟨a, hab xa.2⟩).symm.trans (congrArg
    (fun f : PrincipalRightIdealCat.span a ⟶ PrincipalRightIdealCat.span a ↦
      (PrincipalRightIdealCat.Hom.toFun f xa : R)) he)
  exact ⟨c, by rw [hac, hsa]⟩
/-- `PrincipalRightIdealCat R` is a proper category if and only if `R` is von Neumann regular. -/
theorem properCategory_principalRightIdealCat_iff :
    ProperCategory (PrincipalRightIdealCat R) ↔ Ring.IsVonNeumannRegular R :=
  ⟨fun h ↦ hasSplitInclusions_principalRightIdealCat_iff.mp h.toHasSplitInclusions,
   fun _ ↦ inferInstance⟩
/-- `PrincipalRightIdealCat R` is a normal category if and only if `R` is von Neumann regular. -/
theorem normalCategory_principalRightIdealCat_iff :
    NormalCategory (PrincipalRightIdealCat R) ↔ Ring.IsVonNeumannRegular R :=
  ⟨fun h ↦ hasSplitInclusions_principalRightIdealCat_iff.mp h.toHasSplitInclusions,
   fun _ ↦ inferInstance⟩

end ProperAndNormalIdealCategories

/-! ### Counterexamples on `ℤ` witnessing necessity of von Neumann regularity -/

/-- Over `ℤ`, `ρ(1, 2, 1) : ℤ ⟶ ℤ` is an epimorphism in `PrincipalLeftIdealCat ℤ`. -/
theorem epi_rho_one_two_one_int :
    Epi (PrincipalLeftIdealCat.rho (1 : ℤ) 2 1 (Ideal.mem_span_singleton'.mpr ⟨2, rfl⟩)) := by
  refine ⟨fun {Z} g₁ g₂ hg ↦ ?_⟩
  obtain ⟨z, rfl⟩ := PrincipalLeftIdealCat.surjective_span Z
  obtain ⟨t₁, ht₁, rfl⟩ := PrincipalLeftIdealCat.exists_eq_rho g₁
  obtain ⟨t₂, ht₂, rfl⟩ := PrincipalLeftIdealCat.exists_eq_rho g₂
  rw [PrincipalLeftIdealCat.rho_comp_rho_same, PrincipalLeftIdealCat.rho_comp_rho_same,
    PrincipalLeftIdealCat.rho_eq_rho_iff] at hg
  exact (PrincipalLeftIdealCat.rho_eq_rho_iff ht₁ ht₂).mpr (by omega)
/-- Over `ℤ`, `¬ Semigroup.GreenL (1 * 2) 1`, witnessing necessity of regularity for
`Epi → GreenL`. -/
theorem not_greenL_mul_one_two_one_int : ¬ Semigroup.GreenL ((1 : ℤ) * 2) 1 :=
  fun hL ↦ let ⟨_, ⟨v, hv⟩⟩ := Semigroup.greenL_monoid_iff.mp hL; by omega
/-- Over `ℤ`, `2` and `2 * 1` are `Semigroup.GreenR`-related. -/
theorem greenR_two_mul_one_int : Semigroup.GreenR (2 : ℤ) (2 * 1) := by rw [mul_one]
/-- Over `ℤ`, `ρ(2, 1, 1) : 2ℤ ⟶ ℤ` satisfies `Semigroup.GreenR 2 (2 * 1)` without being split
mono. -/
theorem not_isSplitMono_rho_two_one_one_int :
    ¬ IsSplitMono
      (PrincipalLeftIdealCat.rho (2 : ℤ) 1 1 (Ideal.mem_span_singleton'.mpr ⟨2, rfl⟩)) := by
  rw [PrincipalLeftIdealCat.isSplitMono_rho_iff]
  rintro ⟨s', hs', heq⟩; obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hs'; omega
/-- `PrincipalLeftIdealCat ℤ` fails to have split inclusions. -/
theorem not_hasSplitInclusions_principalLeftIdealCat_int :
    ¬ HasSplitInclusions (PrincipalLeftIdealCat ℤ) :=
  mt hasSplitInclusions_principalLeftIdealCat_iff.mp Int.not_isVonNeumannRegular
/-- `PrincipalLeftIdealCat ℤ` is not a proper category. -/
theorem not_properCategory_principalLeftIdealCat_int :
    ¬ ProperCategory (PrincipalLeftIdealCat ℤ) :=
  mt properCategory_principalLeftIdealCat_iff.mp Int.not_isVonNeumannRegular
/-- `PrincipalLeftIdealCat ℤ` is not a normal category. -/
theorem not_normalCategory_principalLeftIdealCat_int :
    ¬ NormalCategory (PrincipalLeftIdealCat ℤ) :=
  mt normalCategory_principalLeftIdealCat_iff.mp Int.not_isVonNeumannRegular

/-- In `PrincipalLeftIdealCat ℤ`, `2ℤ` admits no relative complement in `[4ℤ, ℤ]`. -/
theorem not_exists_relCompl_principalLeftIdealCat_int :
    ¬ ∃ Y : PrincipalLeftIdealCat ℤ,
      IsGLB {PrincipalLeftIdealCat.span (2 : ℤ), Y} (PrincipalLeftIdealCat.span 4) ∧
      IsLUB {PrincipalLeftIdealCat.span (2 : ℤ), Y} (PrincipalLeftIdealCat.span 1) := by
  rintro ⟨Y, hglb, hlub⟩; obtain ⟨y, rfl⟩ := PrincipalLeftIdealCat.surjective_span Y
  have hle_2 : PrincipalLeftIdealCat.span (2 * y) ≤ PrincipalLeftIdealCat.span 2 :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨y, mul_comm y 2⟩)
  have hle_y : PrincipalLeftIdealCat.span (2 * y) ≤ PrincipalLeftIdealCat.span y :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨2, rfl⟩)
  have hle_4 : PrincipalLeftIdealCat.span (2 * y) ≤ PrincipalLeftIdealCat.span 4 :=
    hglb.2 fun Z hZ ↦ (Set.mem_insert_iff.mp hZ).elim (fun h ↦ h ▸ hle_2)
      (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hle_y)
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp (hle_4 (Ideal.mem_span_singleton_self (2 * y)))
  have hy_le_2 : PrincipalLeftIdealCat.span y ≤ PrincipalLeftIdealCat.span 2 :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr ⟨k, by omega⟩)
  have h1_le_2 : PrincipalLeftIdealCat.span (1 : ℤ) ≤ PrincipalLeftIdealCat.span 2 :=
    hlub.2 fun Z hZ ↦ (Set.mem_insert_iff.mp hZ).elim (fun h ↦ h ▸ le_refl _)
      (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hy_le_2)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (h1_le_2 (Ideal.mem_span_singleton_self 1)); omega

/-! ### Principal ideal lattices, relative complementation, and annihilator duality -/

namespace PrincipalLeftIdealCat
variable {R : Type u} [Ring R] [Ring.IsVonNeumannRegular R]

/-- Over a von Neumann regular ring `R`, the join of two principal left ideals is principal. -/
theorem sup_isPrincipal (I J : PrincipalLeftIdealCat R) :
    ∃ c : R, I.ideal ⊔ J.ideal = Ideal.span ({c} : Set R) := by
  obtain ⟨a, ha⟩ := I.isPrincipal; obtain ⟨b, hb⟩ := J.isPrincipal
  obtain ⟨g, _, hg⟩ := Ring.IsVonNeumannRegular.exists_isIdempotentElem_sup_span_singleton a b
  exact ⟨g, by rw [ha, hb, hg]⟩

/-- Over a von Neumann regular ring `R`, the meet of two principal left ideals is principal. -/
theorem inf_isPrincipal (I J : PrincipalLeftIdealCat R) :
    ∃ c : R, I.ideal ⊓ J.ideal = Ideal.span ({c} : Set R) := by
  obtain ⟨a, ha⟩ := I.isPrincipal; obtain ⟨b, hb⟩ := J.isPrincipal
  obtain ⟨e, he, hae⟩ := Ring.IsVonNeumannRegular.exists_isIdempotentElem_span_singleton a
  obtain ⟨f, hf, hbf⟩ := Ring.IsVonNeumannRegular.exists_isIdempotentElem_span_singleton b
  let d : R := e - e * f
  obtain ⟨u, hu⟩ := Ring.IsVonNeumannRegular.exists_mul_self d
  let c : R := e - d * u * e
  refine ⟨c, ?_⟩; rw [ha, hae, hb, hbf]; refine le_antisymm ?_ ?_
  · rintro x ⟨hxe, hxf⟩
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hxe
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hxf
    have hx_e : x * e = x := by rw [← hr, mul_assoc, he.eq]
    have hx_f : x * f = x := by rw [← hs, mul_assoc, hf.eq]
    have hxd : x * d = 0 := by dsimp [d]; rw [mul_sub, ← mul_assoc, hx_e, hx_f, sub_self]
    exact Ideal.mem_span_singleton'.mpr ⟨x, by
      dsimp [c]; rw [mul_sub, hx_e, ← mul_assoc, ← mul_assoc, hxd, zero_mul, zero_mul, sub_zero]⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    refine ⟨Ideal.mem_span_singleton'.mpr ⟨1 - d * u, by dsimp [c]; noncomm_ring⟩, ?_⟩
    have hc_sub : c - c * f = d - d * u * d := by dsimp [c, d]; noncomm_ring
    rw [hu, sub_self] at hc_sub
    exact Ideal.mem_span_singleton'.mpr ⟨c, (sub_eq_zero.mp hc_sub).symm⟩

/-- Modular lattice structure on `PrincipalLeftIdealCat R` over a von Neumann regular ring `R`
extending `PrincipalLeftIdealCat.instPartialOrder` without a `PartialOrder` diamond. -/
instance instLattice : Lattice (PrincipalLeftIdealCat R) where
  __ := instPartialOrder
  sup I J := ⟨I.ideal ⊔ J.ideal, sup_isPrincipal I J⟩
  le_sup_left I J := le_sup_left (a := I.ideal) (b := J.ideal)
  le_sup_right I J := le_sup_right (a := I.ideal) (b := J.ideal)
  sup_le I J K := sup_le (a := I.ideal) (b := J.ideal) (c := K.ideal)
  inf I J := ⟨I.ideal ⊓ J.ideal, inf_isPrincipal I J⟩
  inf_le_left I J := inf_le_left (a := I.ideal) (b := J.ideal)
  inf_le_right I J := inf_le_right (a := I.ideal) (b := J.ideal)
  le_inf I J K := le_inf (a := J.ideal) (b := K.ideal) (c := I.ideal)
example : (instLattice (R := R)).toPartialOrder = instPartialOrder := rfl
@[simp, grind =] theorem sup_ideal (I J : PrincipalLeftIdealCat R) :
    (I ⊔ J).ideal = I.ideal ⊔ J.ideal := rfl
@[simp, grind =] theorem inf_ideal (I J : PrincipalLeftIdealCat R) :
    (I ⊓ J).ideal = I.ideal ⊓ J.ideal := rfl
/-- Over a von Neumann regular ring `R`, `PrincipalLeftIdealCat R` is a modular lattice. -/
instance instIsModularLattice : IsModularLattice (PrincipalLeftIdealCat R) where
  sup_inf_le_assoc_of_le {I} J {K} hIK :=
    IsModularLattice.sup_inf_le_assoc_of_le (x := I.ideal) J.ideal (z := K.ideal) hIK

/-- Relative complementation in `PrincipalLeftIdealCat R` over a von Neumann regular ring `R`. -/
theorem exists_relCompl {A X B : PrincipalLeftIdealCat R} (hAX : A ≤ X) (hXB : X ≤ B) :
    ∃ Y : PrincipalLeftIdealCat R, A ≤ Y ∧ Y ≤ B ∧ X ⊓ Y = A ∧ X ⊔ Y = B := by
  obtain ⟨x₀, hx₀⟩ := X.isPrincipal
  obtain ⟨e, he, hxe⟩ := Ring.IsVonNeumannRegular.exists_isIdempotentElem_span_singleton x₀
  have hX : X = span e := PrincipalLeftIdealCat.ext (hx₀.trans hxe)
  let K : PrincipalLeftIdealCat R := span (1 - e)
  have hXK_inf : X ⊓ K = ⊥ := by
    apply PrincipalLeftIdealCat.ext
    rw [inf_ideal, hX, span_ideal, span_ideal, bot_ideal, eq_bot_iff]; rintro z ⟨hze, hz1⟩
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hze
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hz1
    have hmul : u * e * e = v * (1 - e) * e := congrArg (· * e) hv.symm
    rw [mul_assoc u e e, he.eq, mul_assoc v (1 - e) e, he.one_sub_mul_self, mul_zero] at hmul
    rw [hmul]; exact Submodule.zero_mem _
  have hXK_sup : X ⊔ K = ⊤ := by
    apply PrincipalLeftIdealCat.ext
    rw [sup_ideal, hX, span_ideal, span_ideal, top_ideal, eq_top_iff]; intro z _
    rw [Submodule.mem_sup]
    exact ⟨z * e, Ideal.mem_span_singleton'.mpr ⟨z, rfl⟩,
      z * (1 - e), Ideal.mem_span_singleton'.mpr ⟨z, rfl⟩, by noncomm_ring⟩
  refine ⟨(A ⊔ K) ⊓ B, le_inf le_sup_left (hAX.trans hXB), inf_le_right, ?_, ?_⟩
  · calc X ⊓ ((A ⊔ K) ⊓ B) = (A ⊔ K) ⊓ X := by
          rw [← inf_assoc, inf_right_comm, inf_eq_left.mpr hXB, inf_comm]
      _ = A := by rw [sup_inf_assoc_of_le K hAX, inf_comm, hXK_inf, sup_bot_eq]
  · rw [← sup_inf_assoc_of_le (A ⊔ K) hXB, ← sup_assoc, sup_eq_left.mpr hAX, hXK_sup, top_inf_eq]

end PrincipalLeftIdealCat

namespace PrincipalRightIdealCat
variable {R : Type u} [Ring R] [Ring.IsVonNeumannRegular R]

/-- Underlying right ideal of `fromLeftOp.obj (toLeftOp.obj I ⊔ toLeftOp.obj J)` is `I ⊔ J`. -/
theorem fromLeftOp_sup_ideal (I J : PrincipalRightIdealCat R) :
    (fromLeftOp.obj (toLeftOp.obj I ⊔ toLeftOp.obj J)).ideal = I.ideal ⊔ J.ideal := by
  ext x
  change MulOpposite.op x ∈ (toLeftOp.obj I).ideal ⊔ (toLeftOp.obj J).ideal ↔ x ∈ I.ideal ⊔ J.ideal
  rw [Submodule.mem_sup, Submodule.mem_sup]
  exact ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨u.unop, hu, v.unop, hv, congrArg MulOpposite.unop huv⟩,
    fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨MulOpposite.op u, hu, MulOpposite.op v, hv,
      MulOpposite.unop_injective huv⟩⟩

/-- Over a von Neumann regular ring `R`, the join of two principal right ideals is principal. -/
theorem sup_isPrincipal (I J : PrincipalRightIdealCat R) :
    ∃ c : R, I.ideal ⊔ J.ideal = Submodule.span Rᵐᵒᵖ ({c} : Set R) :=
  let ⟨c, hc⟩ := (fromLeftOp.obj (toLeftOp.obj I ⊔ toLeftOp.obj J)).isPrincipal
  ⟨c, (fromLeftOp_sup_ideal I J).symm.trans hc⟩
/-- Over a von Neumann regular ring `R`, the meet of two principal right ideals is principal. -/
theorem inf_isPrincipal (I J : PrincipalRightIdealCat R) :
    ∃ c : R, I.ideal ⊓ J.ideal = Submodule.span Rᵐᵒᵖ ({c} : Set R) := by
  obtain ⟨c, hc⟩ := (fromLeftOp.obj (toLeftOp.obj I ⊓ toLeftOp.obj J)).isPrincipal
  refine ⟨c, ?_⟩; rw [← hc]; ext x; rfl

/-- Modular lattice structure on `PrincipalRightIdealCat R` over a von Neumann regular ring `R`
extending `PrincipalRightIdealCat.instPartialOrder` without a `PartialOrder` diamond. -/
instance instLattice : Lattice (PrincipalRightIdealCat R) where
  __ := instPartialOrder
  sup I J := ⟨I.ideal ⊔ J.ideal, sup_isPrincipal I J⟩
  le_sup_left I J := le_sup_left (a := I.ideal) (b := J.ideal)
  le_sup_right I J := le_sup_right (a := I.ideal) (b := J.ideal)
  sup_le I J K := sup_le (a := I.ideal) (b := J.ideal) (c := K.ideal)
  inf I J := ⟨I.ideal ⊓ J.ideal, inf_isPrincipal I J⟩
  inf_le_left I J := inf_le_left (a := I.ideal) (b := J.ideal)
  inf_le_right I J := inf_le_right (a := I.ideal) (b := J.ideal)
  le_inf I J K := le_inf (a := J.ideal) (b := K.ideal) (c := I.ideal)
example : (instLattice (R := R)).toPartialOrder = instPartialOrder := rfl
@[simp, grind =] theorem sup_ideal (I J : PrincipalRightIdealCat R) :
    (I ⊔ J).ideal = I.ideal ⊔ J.ideal := rfl
@[simp, grind =] theorem inf_ideal (I J : PrincipalRightIdealCat R) :
    (I ⊓ J).ideal = I.ideal ⊓ J.ideal := rfl
/-- Over a von Neumann regular ring `R`, `PrincipalRightIdealCat R` is a modular lattice. -/
instance instIsModularLattice : IsModularLattice (PrincipalRightIdealCat R) where
  sup_inf_le_assoc_of_le {I} J {K} hIK :=
    IsModularLattice.sup_inf_le_assoc_of_le (x := I.ideal) J.ideal (z := K.ideal) hIK

/-- Relative complementation in `PrincipalRightIdealCat R` over a von Neumann regular ring `R`. -/
theorem exists_relCompl {A X B : PrincipalRightIdealCat R} (hAX : A ≤ X) (hXB : X ≤ B) :
    ∃ Y : PrincipalRightIdealCat R, A ≤ Y ∧ Y ≤ B ∧ X ⊓ Y = A ∧ X ⊔ Y = B := by
  obtain ⟨Y', hAY', hY'B, hinf, hsup⟩ := PrincipalLeftIdealCat.exists_relCompl
    (toLeftOpOrderIso.monotone hAX) (toLeftOpOrderIso.monotone hXB)
  refine ⟨toLeftOpOrderIso.symm Y', toLeftOpOrderIso.le_symm_apply.mpr hAY',
    toLeftOpOrderIso.symm_apply_le.mpr hY'B, toLeftOpOrderIso.injective ?_, ?_⟩
  · have hmap : toLeftOpOrderIso (X ⊓ toLeftOpOrderIso.symm Y') =
        toLeftOpOrderIso X ⊓ toLeftOpOrderIso (toLeftOpOrderIso.symm Y') :=
      PrincipalLeftIdealCat.ext (Submodule.ext fun _ ↦ Iff.rfl)
    rw [hmap, toLeftOpOrderIso.apply_symm_apply, hinf]
  · calc X ⊔ toLeftOpOrderIso.symm Y'
        = fromLeftOp.obj (toLeftOp.obj X ⊔ toLeftOp.obj (toLeftOpOrderIso.symm Y')) :=
          PrincipalRightIdealCat.ext (fromLeftOp_sup_ideal X (toLeftOpOrderIso.symm Y')).symm
      _ = fromLeftOp.obj (toLeftOpOrderIso X ⊔ Y') := by
          rw [← toLeftOpOrderIso_apply, ← toLeftOpOrderIso_apply, toLeftOpOrderIso.apply_symm_apply]
      _ = B := by rw [hsup, toLeftOpOrderIso_apply, fromLeftOp_toLeftOp_obj]

end PrincipalRightIdealCat

/-! ### Annihilator order-anti-isomorphism between `𝕃(R)` and `ℝ(R)` -/

section AnnihilatorDuality
variable {R : Type u} [Ring R]

/-- The right annihilator `{x : R | ∀ y ∈ I, y * x = 0}` of a left ideal `I : Ideal R`. -/
def rightAnnihilator (I : Ideal R) : Submodule Rᵐᵒᵖ R where
  carrier := {x : R | ∀ y ∈ I, y * x = 0}; zero_mem' y _ := mul_zero y
  add_mem' ha hb y hy := by rw [mul_add, ha y hy, hb y hy, add_zero]
  smul_mem' c x hx y hy := by change y * (x * c.unop) = 0; rw [← mul_assoc, hx y hy, zero_mul]
@[simp, grind =] theorem mem_rightAnnihilator_iff {I : Ideal R} {x : R} :
    x ∈ rightAnnihilator I ↔ ∀ y ∈ I, y * x = 0 := Iff.rfl

/-- The left annihilator `{y : R | ∀ x ∈ J, y * x = 0}` of a right ideal `J : Submodule Rᵐᵒᵖ R`. -/
def leftAnnihilator (J : Submodule Rᵐᵒᵖ R) : Ideal R where
  carrier := {y : R | ∀ x ∈ J, y * x = 0}; zero_mem' x _ := zero_mul x
  add_mem' ha hb x hx := by rw [add_mul, ha x hx, hb x hx, add_zero]
  smul_mem' c y hy x hx := by change (c * y) * x = 0; rw [mul_assoc, hy x hx, mul_zero]
@[simp, grind =] theorem mem_leftAnnihilator_iff {J : Submodule Rᵐᵒᵖ R} {y : R} :
    y ∈ leftAnnihilator J ↔ ∀ x ∈ J, y * x = 0 := Iff.rfl

/-- For an idempotent `e : R`, the right annihilator of `Re` is `(1 - e)R`. -/
theorem rightAnnihilator_span_idempotent {e : R} (he : IsIdempotentElem e) :
    rightAnnihilator (Ideal.span ({e} : Set R)) = Submodule.span Rᵐᵒᵖ ({1 - e} : Set R) := by
  ext x; rw [mem_rightAnnihilator_iff, mem_rightSpan_singleton_iff]
  refine ⟨fun hx ↦ ⟨x, by rw [sub_mul, one_mul, hx e (Ideal.mem_span_singleton_self e), sub_zero]⟩,
    fun ⟨r, hr⟩ y hy ↦ ?_⟩
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  calc (u * e) * x = u * (e * (1 - e)) * r := by rw [← hr]; simp only [mul_assoc]
    _ = 0 := by rw [he.mul_one_sub_self, mul_zero, zero_mul]

/-- For an idempotent `f : R`, the left annihilator of `fR` is `R(1 - f)`. -/
theorem leftAnnihilator_span_idempotent {f : R} (hf : IsIdempotentElem f) :
    leftAnnihilator (Submodule.span Rᵐᵒᵖ ({f} : Set R)) = Ideal.span ({1 - f} : Set R) := by
  ext y; rw [mem_leftAnnihilator_iff, Ideal.mem_span_singleton']
  refine ⟨fun hy ↦ ⟨y, by
    rw [mul_sub, mul_one, hy f (Submodule.mem_span_singleton_self f), sub_zero]⟩,
    fun ⟨u, hu⟩ x hx ↦ ?_⟩
  obtain ⟨r, rfl⟩ := mem_rightSpan_singleton_iff.mp hx
  calc y * (f * r) = u * ((1 - f) * f) * r := by rw [← hu]; simp only [mul_assoc]
    _ = 0 := by rw [hf.one_sub_mul_self, mul_zero, zero_mul]

/-- Double annihilator `l(r(I)) = I` on `PrincipalLeftIdealCat R` for von Neumann regular `R`. -/
theorem leftAnnihilator_rightAnnihilator [Ring.IsVonNeumannRegular R]
    (I : PrincipalLeftIdealCat R) : leftAnnihilator (rightAnnihilator I.ideal) = I.ideal := by
  obtain ⟨a, ha⟩ := I.isPrincipal
  obtain ⟨e, he, hae⟩ := Ring.IsVonNeumannRegular.exists_isIdempotentElem_span_singleton a
  rw [ha, hae, rightAnnihilator_span_idempotent he,
    leftAnnihilator_span_idempotent he.one_sub, sub_sub_cancel]
/-- Double annihilator `r(l(J)) = J` on `PrincipalRightIdealCat R` for von Neumann regular `R`. -/
theorem rightAnnihilator_leftAnnihilator [Ring.IsVonNeumannRegular R]
    (J : PrincipalRightIdealCat R) : rightAnnihilator (leftAnnihilator J.ideal) = J.ideal := by
  obtain ⟨b, hb⟩ := J.isPrincipal
  obtain ⟨f, hf, hbf⟩ := PrincipalRightIdealCat.exists_isIdempotentElem_span_singleton b
  rw [hb, hbf, leftAnnihilator_span_idempotent hf,
    rightAnnihilator_span_idempotent hf.one_sub, sub_sub_cancel]

/-- Intrinsic right-annihilator order isomorphism `PrincipalLeftIdealCat R ≃o
(PrincipalRightIdealCat R)ᵒᵈ` over a von Neumann regular ring `R`, mapping `Re ↦ (1 - e)R`. -/
def PrincipalLeftIdealCat.rightAnnihilatorOrderIso [Ring.IsVonNeumannRegular R] :
    PrincipalLeftIdealCat R ≃o (PrincipalRightIdealCat R)ᵒᵈ where
  toFun I := OrderDual.toDual ⟨rightAnnihilator I.ideal, by
    obtain ⟨a, ha⟩ := I.isPrincipal
    obtain ⟨e, he, hae⟩ := Ring.IsVonNeumannRegular.exists_isIdempotentElem_span_singleton a
    exact ⟨1 - e, by rw [ha, hae, rightAnnihilator_span_idempotent he]⟩⟩
  invFun J := ⟨leftAnnihilator (OrderDual.ofDual J).ideal, by
    obtain ⟨b, hb⟩ := (OrderDual.ofDual J).isPrincipal
    obtain ⟨f, hf, hbf⟩ := PrincipalRightIdealCat.exists_isIdempotentElem_span_singleton b
    exact ⟨1 - f, by rw [hb, hbf, leftAnnihilator_span_idempotent hf]⟩⟩
  left_inv I := PrincipalLeftIdealCat.ext (leftAnnihilator_rightAnnihilator I)
  right_inv J := OrderDual.toDual.injective
    (PrincipalRightIdealCat.ext (rightAnnihilator_leftAnnihilator (OrderDual.ofDual J)))
  map_rel_iff' {I₁ I₂} := ⟨fun h ↦ by
    rw [PrincipalLeftIdealCat.le_iff_ideal_le, ← leftAnnihilator_rightAnnihilator I₁,
      ← leftAnnihilator_rightAnnihilator I₂]
    exact fun y hy x hx ↦ hy x (h hx), fun h x hx y hy ↦ hx y (h hy)⟩
@[simp, grind =]
theorem PrincipalLeftIdealCat.rightAnnihilatorOrderIso_ideal [Ring.IsVonNeumannRegular R]
    (I : PrincipalLeftIdealCat R) :
    (OrderDual.ofDual (PrincipalLeftIdealCat.rightAnnihilatorOrderIso I)).ideal =
      rightAnnihilator I.ideal := rfl
@[simp, grind =]
theorem PrincipalLeftIdealCat.rightAnnihilatorOrderIso_span_idempotent [Ring.IsVonNeumannRegular R]
    {e : R} (he : IsIdempotentElem e) :
    OrderDual.ofDual (PrincipalLeftIdealCat.rightAnnihilatorOrderIso (span e)) =
      PrincipalRightIdealCat.span (1 - e) :=
  PrincipalRightIdealCat.ext (rightAnnihilator_span_idempotent he)

end AnnihilatorDuality

end Papers.arxiv_1908_05074
