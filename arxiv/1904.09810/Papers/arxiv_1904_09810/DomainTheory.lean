module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, "The Scott model of PCF in
   univalent type theory", arXiv:1904.09810 (v4), https://arxiv.org/abs/1904.09810. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.Logic.Small.Defs
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.ScottContinuity

import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Logic.Small.Basic

/-!
# Predicative Domain Theory and Directed Complete Posets

This module formalizes constructive predicative domain theory for universe-polymorphic
`w`-directed complete posets (`w`-dcpos), continuous morphisms, pointed dcpos, Kleene's least
fixed point operator, continuous combinators, and predicative universe-tracked pointed dcpos
verifying the exponential universe calculation without propositional resizing.

## Main declarations

* `Papers.arxiv_1904_09810.IsDirectedFamily`: inhabited directed indexed family in a poset.
* `Papers.arxiv_1904_09810.IsLubFamily`: least upper bound predicate for an indexed family.
* `Papers.arxiv_1904_09810.DirectedComplete` and
  `Papers.arxiv_1904_09810.IsDirectedComplete`: typeclass and fixed-order structure for
  `w`-directed complete posets, bridged at `w = u` to `Order.IsDirectedComplete` via
  `orderIsDirectedComplete_of_directedComplete` and
  `orderIsDirectedComplete_iff_nonempty_isDirectedComplete`.
* `Papers.arxiv_1904_09810.PreservesDirectedLub`: preservation of `Type w`-indexed directed lubs.
* `Papers.arxiv_1904_09810.monotone_of_preservesDirectedLub`: preserving directed lubs implies
  monotonicity.
* `Papers.arxiv_1904_09810.DCPOHom`: bundled continuous morphisms between `w`-dcpos, with
  `PartialOrder`, `DirectedComplete`, and `OrderBot` instances, `DCPOHom.scottContinuous` bridge to
  `ScottContinuous`, plus combinators `evalHom`, `kHom`, `sHom`, `mk₂`, `curry`, and `uncurry`.
* `Papers.arxiv_1904_09810.PointedDCPO` and `Papers.arxiv_1904_09810.PointedDCPO.exp`: bundled
  pointed `w`-dcpos and their exponentials.
* `Papers.arxiv_1904_09810.leastFixedPointHom`,
  `Papers.arxiv_1904_09810.leastFixedPoint_isFixed`,
  `Papers.arxiv_1904_09810.leastFixedPoint_le`: the continuous least fixed point operator.
* `Papers.arxiv_1904_09810.PathEq`, `Papers.arxiv_1904_09810.HProp`,
  `Papers.arxiv_1904_09810.HProp.trunc`, `Papers.arxiv_1904_09810.PredIsLub`,
  `Papers.arxiv_1904_09810.PredicativeDCPOBot`, `Papers.arxiv_1904_09810.PredContinuousHom`,
  `Papers.arxiv_1904_09810.PredicativeDCPOBot.exp`,
  `Papers.arxiv_1904_09810.PredicativeDCPOBot.kHom`,
  `Papers.arxiv_1904_09810.PredicativeDCPOBot.sHom`,
  `Papers.arxiv_1904_09810.PredicativeDCPOBot.leastFixedPointHom`,
  `Papers.arxiv_1904_09810.PredicativeDCPOBot.expZeroOne`,
  `Papers.arxiv_1904_09810.PredicativeDCPOBot.toPointedDCPO`: predicative universe-tracked
  pointed `w`-dcpos with `v`-small proposition-valued order, quotient truncation `HProp.trunc`,
  exponentials, continuous combinators, and Kleene's least fixed point operator without resizing
  through `Prop`.
* `Papers.arxiv_1904_09810.unitPredDCPO`, `Papers.arxiv_1904_09810.largeSetPredDCPO`,
  `Papers.arxiv_1904_09810.not_small_predContinuousHom_unprimed`: sharpness witness at
  `w = u = v = v' = 0` and `u' = 2` confirming that the `\mathcal{U}'` summand in Section 9.2
  Equation `(\dagger)` is necessary (`PredContinuousHom` is not `Small.{1}`).

## Source correspondence

Formalizes Section 2 (`arxiv.tex:448-661`) and Section 9.2 (`arxiv.tex:2325-2380`) of Tom de Jong,
*The Scott model of PCF in univalent type theory* (`arXiv:1904.09810v4`):

* Definition 2 (`arxiv.tex:456`): Mathlib's `PartialOrder`.
* Definition 5 (`arxiv.tex:486`): `Papers.arxiv_1904_09810.IsDirectedFamily`.
* Definition 7 (`arxiv.tex:514`): `Papers.arxiv_1904_09810.DirectedComplete`,
  `Papers.arxiv_1904_09810.IsDirectedComplete`.
* Definition 10 (`arxiv.tex:571`) and Lemma 11 (`arxiv.tex:581`):
  `Papers.arxiv_1904_09810.PreservesDirectedLub`,
  `Papers.arxiv_1904_09810.monotone_of_preservesDirectedLub`.
* Lemma 12 (`arxiv.tex:593`): `Papers.arxiv_1904_09810.DCPOHom.map_directed`.
* Theorem 13 (`arxiv.tex:602`): `Papers.arxiv_1904_09810.DCPOHom.instDirectedComplete`.
* Definition 14 (`arxiv.tex:615`): `Papers.arxiv_1904_09810.PointedDCPO`.
* Theorem 15 (`arxiv.tex:620`): `Papers.arxiv_1904_09810.DCPOHom.instOrderBot`,
  `Papers.arxiv_1904_09810.PointedDCPO.exp`.
* Theorem 16 (`arxiv.tex:634`): `Papers.arxiv_1904_09810.leastFixedPointHom`,
  `Papers.arxiv_1904_09810.leastFixedPoint_isFixed`,
  `Papers.arxiv_1904_09810.leastFixedPoint_le`.
* Section 9.2 Equation `(\dagger)` (`arxiv.tex:2344-2352`) and Theorem 80 (`arxiv.tex:2400`):
  `Papers.arxiv_1904_09810.PredicativeDCPOBot.exp`,
  `Papers.arxiv_1904_09810.PredicativeDCPOBot.expZeroOne`,
  `Papers.arxiv_1904_09810.unitPredDCPO`, `Papers.arxiv_1904_09810.largeSetPredDCPO`,
  `Papers.arxiv_1904_09810.not_small_predContinuousHom_unprimed`.
-/

@[expose] public section

namespace Papers.arxiv_1904_09810

/-! ### Directed families and least upper bounds -/

section DirectedFamilies

universe w u v
variable {D : Type u} {E : Type v} [PartialOrder D] [PartialOrder E]

/-- A family `u : I → D` in a partially ordered type is directed if `I` is inhabited and every
pair of indices has an upper bound in the family. -/
def IsDirectedFamily {I : Type w} (u : I → D) : Prop :=
  Nonempty I ∧ ∀ i j : I, ∃ k : I, u i ≤ u k ∧ u j ≤ u k

theorem isDirectedFamily_def {I : Type w} (u : I → D) :
    IsDirectedFamily u ↔ Nonempty I ∧ ∀ i j : I, ∃ k : I, u i ≤ u k ∧ u j ≤ u k :=
  Iff.rfl

@[simp]
theorem isDirectedFamily_iff_nonempty_directed {I : Type w} (u : I → D) :
    IsDirectedFamily u ↔ Nonempty I ∧ Directed (· ≤ ·) u :=
  Iff.rfl

/-- A directed family has a nonempty index type. -/
theorem IsDirectedFamily.nonempty {I : Type w} {u : I → D} (hu : IsDirectedFamily u) :
    Nonempty I :=
  hu.1

/-- A directed family is `≤`-directed in the sense of `Directed`. -/
theorem IsDirectedFamily.directed {I : Type w} {u : I → D} (hu : IsDirectedFamily u) :
    Directed (· ≤ ·) u :=
  hu.2

/-- A monotone map sends directed families to directed families. -/
theorem IsDirectedFamily.comp_monotone {I : Type w} {u : I → D} {f : D → E}
    (hu : IsDirectedFamily u) (hf : Monotone f) : IsDirectedFamily (f ∘ u) :=
  ⟨hu.1, fun i j ↦
    let ⟨k, hik, hjk⟩ := hu.2 i j
    ⟨k, hf hik, hf hjk⟩⟩

/-- Every constant family indexed by an inhabited type is directed. -/
theorem isDirectedFamily_const {I : Type w} [hI : Nonempty I] (x : D) :
    IsDirectedFamily (fun _ : I ↦ x) :=
  ⟨hI, fun i _ ↦ ⟨i, le_rfl, le_rfl⟩⟩

/-- `x : D` is the least upper bound of a family `u : I → D` if it bounds every `u i` above and
lies below every upper bound of `u`. -/
def IsLubFamily {I : Type w} (u : I → D) (x : D) : Prop :=
  (∀ i : I, u i ≤ x) ∧ ∀ y : D, (∀ i : I, u i ≤ y) → x ≤ y

theorem isLubFamily_def {I : Type w} (u : I → D) (x : D) :
    IsLubFamily u x ↔ (∀ i : I, u i ≤ x) ∧ ∀ y : D, (∀ i : I, u i ≤ y) → x ≤ y :=
  Iff.rfl

@[simp]
theorem isLubFamily_iff_isLUB {I : Type w} (u : I → D) (x : D) :
    IsLubFamily u x ↔ IsLUB (Set.range u) x := by
  constructor
  · intro ⟨hub, hleast⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact hub i
    · intro y hy
      exact hleast y fun i ↦ hy ⟨i, rfl⟩
  · intro ⟨hub, hleast⟩
    refine ⟨fun i ↦ hub ⟨i, rfl⟩, fun y hy ↦ hleast ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hy i

/-- Least upper bounds of a family in a partial order are unique. -/
theorem IsLubFamily.unique {I : Type w} {u : I → D} {x y : D}
    (hx : IsLubFamily u x) (hy : IsLubFamily u y) : x = y :=
  le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)

/-- A constant family on an inhabited index type has its constant value as least upper bound. -/
theorem isLubFamily_const {I : Type w} (hI : Nonempty I) (x : D) :
    IsLubFamily (fun _ : I ↦ x) x :=
  ⟨fun _ ↦ le_rfl, fun _ hy ↦ hI.elim fun i ↦ hy i⟩

end DirectedFamilies

/-- A function `f : D → E` preserves `Type w`-indexed directed least upper bounds if whenever `x`
is the least upper bound of a `Type w`-indexed directed family `u`, `f x` is the least upper
bound of `f ∘ u`. -/
def PreservesDirectedLub.{w, u, v} {D : Type u} {E : Type v}
    [PartialOrder D] [PartialOrder E] (f : D → E) : Prop :=
  ∀ ⦃I : Type w⦄ (u : I → D), IsDirectedFamily u → ∀ ⦃x : D⦄,
    IsLubFamily u x → IsLubFamily (f ∘ u) (f x)

section PreservesDirectedLubAPI

universe w u v
variable {D : Type u} {E : Type v} [PartialOrder D] [PartialOrder E]

theorem preservesDirectedLub_def {f : D → E} :
    PreservesDirectedLub.{w} f ↔
      ∀ ⦃I : Type w⦄ (u : I → D), IsDirectedFamily u → ∀ ⦃x : D⦄,
        IsLubFamily u x → IsLubFamily (f ∘ u) (f x) :=
  Iff.rfl

/-- Any function between partial orders that preserves least upper bounds of `Type w`-indexed
directed families is monotone. -/
theorem monotone_of_preservesDirectedLub {f : D → E}
    (hf : PreservesDirectedLub.{w} f) : Monotone f := by
  intro x y hxy
  let u : PUnit.{w + 1} ⊕ PUnit.{w + 1} → D := Sum.elim (fun _ ↦ x) (fun _ ↦ y)
  have hu : IsDirectedFamily u := by
    refine ⟨⟨Sum.inl PUnit.unit⟩, fun i j ↦ ⟨Sum.inr PUnit.unit, ?_, ?_⟩⟩
    · cases i with
      | inl _ => exact hxy
      | inr _ => exact le_rfl
    · cases j with
      | inl _ => exact hxy
      | inr _ => exact le_rfl
  have hlub : IsLubFamily u y := by
    refine ⟨fun i ↦ ?_, fun z hz ↦ hz (Sum.inr PUnit.unit)⟩
    cases i with
    | inl _ => exact hxy
    | inr _ => exact le_rfl
  exact (hf u hu hlub).1 (Sum.inl PUnit.unit)

end PreservesDirectedLubAPI

/-! ### `w`-Directed complete posets -/

/-- A partially ordered type `D` is `w`-directed complete (`w`-dcpo) if every `Type w`-indexed
directed family in `D` has a least upper bound. -/
@[univ_out_params u]
class DirectedComplete.{w, u} (D : Type u) extends PartialOrder D where
  /-- The least upper bound of a `Type w`-indexed directed family. -/
  dirSup : ∀ {I : Type w} (u : I → D), IsDirectedFamily u → D
  /-- `dirSup u hu` is the least upper bound of `u`. -/
  isLub_dirSup : ∀ {I : Type w} (u : I → D) (hu : IsDirectedFamily u), IsLubFamily u (dirSup u hu)

/-- `w`-directed completeness relative to an already-fixed `PartialOrder D` structure, matching
the definition of a `w`-directed complete poset `(D, ≤)`. -/
structure IsDirectedComplete.{w, u} (D : Type u) [PartialOrder D] : Type (max (w + 1) u) where
  /-- The least upper bound of a `Type w`-indexed directed family. -/
  dirSup : ∀ {I : Type w} (u : I → D), IsDirectedFamily u → D
  /-- `dirSup u hu` is the least upper bound of `u`. -/
  isLub_dirSup : ∀ {I : Type w} (u : I → D) (hu : IsDirectedFamily u), IsLubFamily u (dirSup u hu)

/-- Bundle an `IsDirectedComplete` witness on a poset `D` into a `DirectedComplete` instance. -/
@[instance_reducible]
def IsDirectedComplete.toDirectedComplete.{w, u} {D : Type u} [PartialOrder D]
    (h : IsDirectedComplete.{w} D) : DirectedComplete.{w} D where
  dirSup := h.dirSup
  isLub_dirSup := h.isLub_dirSup

section DirectedCompleteAPI

universe w u
variable {D : Type u} [DirectedComplete.{w} D]

/-- Each element of a directed family lies below its directed supremum. -/
theorem le_dirSup {I : Type w} (u : I → D) (hu : IsDirectedFamily u) (i : I) :
    u i ≤ DirectedComplete.dirSup u hu :=
  (DirectedComplete.isLub_dirSup u hu).1 i

/-- The directed supremum of a family lies below any upper bound of the family. -/
theorem dirSup_le {I : Type w} {u : I → D} {hu : IsDirectedFamily u} {x : D}
    (h : ∀ i : I, u i ≤ x) : DirectedComplete.dirSup u hu ≤ x :=
  (DirectedComplete.isLub_dirSup u hu).2 x h

/-- Characterization of upper bounds of a directed supremum. -/
theorem dirSup_le_iff {I : Type w} {u : I → D} {hu : IsDirectedFamily u} {x : D} :
    DirectedComplete.dirSup u hu ≤ x ↔ ∀ i : I, u i ≤ x :=
  ⟨fun hx i ↦ (le_dirSup u hu i).trans hx, dirSup_le⟩

/-- The directed supremum agrees with any least upper bound of the family. -/
theorem dirSup_eq_of_isLub {I : Type w} {u : I → D} (hu : IsDirectedFamily u) {x : D}
    (hx : IsLubFamily u x) : DirectedComplete.dirSup u hu = x :=
  (DirectedComplete.isLub_dirSup u hu).unique hx

/-- Monotonicity of directed suprema with respect to pointwise comparison of families. -/
theorem dirSup_mono {I : Type w} {u v : I → D} (hu : IsDirectedFamily u) (hv : IsDirectedFamily v)
    (h : ∀ i : I, u i ≤ v i) :
    DirectedComplete.dirSup u hu ≤ DirectedComplete.dirSup v hv :=
  dirSup_le fun i ↦ (h i).trans (le_dirSup v hv i)

/-- Congruence of directed suprema for pointwise equal families. -/
theorem dirSup_congr {I : Type w} {u v : I → D} (hu : IsDirectedFamily u) (hv : IsDirectedFamily v)
    (h : ∀ i : I, u i = v i) :
    DirectedComplete.dirSup u hu = DirectedComplete.dirSup v hv :=
  le_antisymm
    (dirSup_mono hu hv fun i ↦ (h i).le)
    (dirSup_mono hv hu fun i ↦ (h i).symm.le)

/-- The directed supremum of a constant family equals its constant value. -/
theorem dirSup_const {I : Type w} (x : D) (hu : IsDirectedFamily (fun _ : I ↦ x)) :
    DirectedComplete.dirSup (fun _ : I ↦ x) hu = x :=
  dirSup_eq_of_isLub hu (isLubFamily_const hu.1 x)

end DirectedCompleteAPI

/-- Every complete lattice is a `w`-dcpo for any index universe `w`. -/
instance (priority := 50) instDirectedCompleteOfCompleteLattice.{w, u}
    {D : Type u} [CompleteLattice D] : DirectedComplete.{w} D where
  dirSup v _ := sSup (Set.range v)
  isLub_dirSup _ _ :=
    ⟨fun i ↦ le_sSup ⟨i, rfl⟩, fun _ hy ↦ sSup_le fun _ ⟨i, hi⟩ ↦ hi ▸ hy i⟩

section ProdDirectedComplete

universe w u v
variable {D : Type u} {E : Type v} [DirectedComplete.{w} D] [DirectedComplete.{w} E]

/-- Product of two `w`-dcpos, with componentwise directed suprema and the standard componentwise
partial order. -/
instance instDirectedCompleteProd : DirectedComplete.{w} (D × E) where
  toPartialOrder := Prod.instPartialOrder D E
  dirSup f hf :=
    (DirectedComplete.dirSup (Prod.fst ∘ f) (hf.comp_monotone monotone_fst),
     DirectedComplete.dirSup (Prod.snd ∘ f) (hf.comp_monotone monotone_snd))
  isLub_dirSup f hf :=
    ⟨fun i ↦
      ⟨le_dirSup (Prod.fst ∘ f) (hf.comp_monotone monotone_fst) i,
       le_dirSup (Prod.snd ∘ f) (hf.comp_monotone monotone_snd) i⟩,
     fun _ hy ↦ ⟨dirSup_le fun i ↦ (hy i).1, dirSup_le fun i ↦ (hy i).2⟩⟩

@[simp]
theorem fst_dirSup_prod {I : Type w} (f : I → D × E) (hf : IsDirectedFamily f) :
    (DirectedComplete.dirSup f hf).1 =
      DirectedComplete.dirSup (Prod.fst ∘ f) (hf.comp_monotone monotone_fst) :=
  rfl

@[simp]
theorem snd_dirSup_prod {I : Type w} (f : I → D × E) (hf : IsDirectedFamily f) :
    (DirectedComplete.dirSup f hf).2 =
      DirectedComplete.dirSup (Prod.snd ∘ f) (hf.comp_monotone monotone_snd) :=
  rfl

end ProdDirectedComplete

/-! ### Morphisms of `w`-dcpos -/

/-- A continuous (dcpo) morphism between `w`-dcpos is a monotone map preserving least upper
bounds of `Type w`-indexed directed families. -/
structure DCPOHom.{w, u, v} (D : Type u) (E : Type v)
    [DirectedComplete.{w} D] [DirectedComplete.{w} E] extends D →o E where
  /-- Preservation of least upper bounds of `Type w`-indexed directed families. -/
  map_dirSup' : ∀ ⦃I : Type w⦄ (u : I → D) (hu : IsDirectedFamily u),
    IsLubFamily (toFun ∘ u) (toFun (DirectedComplete.dirSup u hu))

namespace DCPOHom

section Basic

universe w u v t
variable {D : Type u} {E : Type v} {F : Type t}
  [DirectedComplete.{w} D] [DirectedComplete.{w} E] [DirectedComplete.{w} F]

instance instFunLike : FunLike (DCPOHom.{w} D E) D E where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr 1
    exact OrderHom.ext _ _ h

instance instOrderHomClass : OrderHomClass (DCPOHom.{w} D E) D E where
  map_rel f _ _ h := f.monotone' h

@[ext]
theorem ext {f g : DCPOHom.{w} D E} (h : ∀ x : D, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Monotonicity of a continuous morphism. -/
protected theorem monotone (f : DCPOHom.{w} D E) : Monotone f :=
  f.monotone'

/-- Every dcpo morphism preserves directed families. -/
theorem map_directed (f : DCPOHom.{w} D E) {I : Type w} {u : I → D}
    (hu : IsDirectedFamily u) : IsDirectedFamily (f ∘ u) :=
  hu.comp_monotone f.monotone

/-- A dcpo morphism sends the directed supremum of a directed family to a least upper bound of
its image family. -/
theorem isLub_map_dirSup (f : DCPOHom.{w} D E) {I : Type w} (u : I → D)
    (hu : IsDirectedFamily u) :
    IsLubFamily (f ∘ u) (f (DirectedComplete.dirSup u hu)) :=
  f.map_dirSup' u hu

/-- A dcpo morphism commutes with `DirectedComplete.dirSup`. -/
theorem map_dirSup (f : DCPOHom.{w} D E) {I : Type w} (u : I → D)
    (hu : IsDirectedFamily u) :
    f (DirectedComplete.dirSup u hu) =
      DirectedComplete.dirSup (f ∘ u) (f.map_directed hu) :=
  (dirSup_eq_of_isLub (f.map_directed hu) (f.isLub_map_dirSup u hu)).symm

/-- Every dcpo morphism preserves all `Type w`-indexed directed least upper bounds. -/
theorem preservesDirectedLub (f : DCPOHom.{w} D E) : PreservesDirectedLub.{w} f := by
  intro I u hu x hx
  have hxeq : DirectedComplete.dirSup u hu = x := dirSup_eq_of_isLub hu hx
  exact hxeq ▸ f.isLub_map_dirSup u hu

/-- Construct a dcpo morphism solely from preservation of `Type w`-indexed directed least upper
bounds (monotonicity follows automatically). -/
def mkOfPreservesLub (f : D → E) (hf : PreservesDirectedLub.{w} f) : DCPOHom.{w} D E where
  toFun := f
  monotone' := monotone_of_preservesDirectedLub hf
  map_dirSup' _ u hu := hf u hu (DirectedComplete.isLub_dirSup u hu)

@[simp]
theorem mkOfPreservesLub_apply (f : D → E) (hf : PreservesDirectedLub.{w} f) (x : D) :
    mkOfPreservesLub f hf x = f x :=
  rfl

/-- The identity dcpo morphism. -/
def id : DCPOHom.{w} D D where
  toFun x := x
  monotone' := monotone_id
  map_dirSup' _ u hu := DirectedComplete.isLub_dirSup u hu

@[simp]
theorem id_apply (x : D) : (id : DCPOHom.{w} D D) x = x :=
  rfl

/-- Composition of dcpo morphisms. -/
def comp (g : DCPOHom.{w} E F) (f : DCPOHom.{w} D E) : DCPOHom.{w} D F where
  toFun x := g (f x)
  monotone' := g.monotone.comp f.monotone
  map_dirSup' _ u hu := by
    have hf : IsLubFamily (f ∘ u) (f (DirectedComplete.dirSup u hu)) := f.isLub_map_dirSup u hu
    exact g.preservesDirectedLub (f ∘ u) (f.map_directed hu) hf

@[simp]
theorem comp_apply (g : DCPOHom.{w} E F) (f : DCPOHom.{w} D E) (x : D) :
    (g.comp f) x = g (f x) :=
  rfl

/-- A constant function as a dcpo morphism. -/
def const (y : E) : DCPOHom.{w} D E where
  toFun _ := y
  monotone' _ _ _ := le_rfl
  map_dirSup' _ _ hu := isLubFamily_const hu.1 y

@[simp]
theorem const_apply (y : E) (x : D) : (const (D := D) y) x = y :=
  rfl

/-- Pointwise partial order on continuous morphisms between `w`-dcpos. -/
instance instPartialOrder : PartialOrder (DCPOHom.{w} D E) where
  le f g := ∀ x : D, f x ≤ g x
  le_refl _ _ := le_rfl
  le_trans _ _ _ hfg hgh x := (hfg x).trans (hgh x)
  le_antisymm _ _ hfg hgf := ext fun x ↦ le_antisymm (hfg x) (hgf x)

@[simp]
theorem le_def (f g : DCPOHom.{w} D E) : f ≤ g ↔ ∀ x : D, f x ≤ g x :=
  Iff.rfl

/-- Evaluating a directed family of continuous morphisms at a point yields a directed family. -/
theorem isDirectedFamily_eval {I : Type w} {u : I → DCPOHom.{w} D E}
    (hu : IsDirectedFamily u) (x : D) :
    IsDirectedFamily (fun i : I ↦ u i x) :=
  ⟨hu.1, fun i j ↦
    let ⟨k, hik, hjk⟩ := hu.2 i j
    ⟨k, hik x, hjk x⟩⟩

/-- Pointwise least upper bound characterization for families of continuous morphisms. -/
theorem isLubFamily_of_pointwise {I : Type w} {u : I → DCPOHom.{w} D E} {f : DCPOHom.{w} D E}
    (h : ∀ x : D, IsLubFamily (fun i : I ↦ u i x) (f x)) :
    IsLubFamily u f :=
  ⟨fun i x ↦ (h x).1 i, fun g hg x ↦ (h x).2 (g x) fun i ↦ hg i x⟩

/-- The continuous morphisms from `D` to `E` form a `w`-dcpo under the pointwise order, with
directed suprema computed pointwise. -/
instance instDirectedComplete : DirectedComplete.{w} (DCPOHom.{w} D E) where
  dirSup u hu :=
    { toFun := fun x ↦ DirectedComplete.dirSup (fun i ↦ u i x) (isDirectedFamily_eval hu x)
      monotone' := fun x y hxy ↦
        dirSup_mono (isDirectedFamily_eval hu x) (isDirectedFamily_eval hu y)
          fun i ↦ (u i).monotone hxy
      map_dirSup' := fun J v hv ↦ by
        refine ⟨fun j ↦ dirSup_mono (isDirectedFamily_eval hu (v j))
          (isDirectedFamily_eval hu (DirectedComplete.dirSup v hv))
          fun i ↦ (u i).monotone (le_dirSup v hv j), fun y hy ↦ ?_⟩
        refine dirSup_le fun i ↦ ?_
        exact ((u i).isLub_map_dirSup v hv).2 y fun j ↦
          (le_dirSup (fun k ↦ u k (v j)) (isDirectedFamily_eval hu (v j)) i).trans (hy j) }
  isLub_dirSup u hu :=
    isLubFamily_of_pointwise fun x ↦
      DirectedComplete.isLub_dirSup (fun i ↦ u i x) (isDirectedFamily_eval hu x)

@[simp]
theorem dirSup_apply {I : Type w} (u : I → DCPOHom.{w} D E) (hu : IsDirectedFamily u) (x : D) :
    (DirectedComplete.dirSup u hu) x =
      DirectedComplete.dirSup (fun i ↦ u i x) (isDirectedFamily_eval hu x) :=
  rfl

/-- If `E` has a least element, then `DCPOHom.{w} D E` has the constant bottom morphism as its
least element. -/
instance instOrderBot [OrderBot E] : OrderBot (DCPOHom.{w} D E) where
  bot := const ⊥
  bot_le _ _ := bot_le

@[simp]
theorem bot_apply [OrderBot E] (x : D) : (⊥ : DCPOHom.{w} D E) x = ⊥ :=
  rfl

/-! ### Continuous combinators -/

/-- Evaluation at a point `x : D` as a continuous morphism `DCPOHom.{w} D E → E`. -/
def evalHom (x : D) : DCPOHom.{w} (DCPOHom.{w} D E) E where
  toFun f := f x
  monotone' _ _ hfg := hfg x
  map_dirSup' _ u hu := DirectedComplete.isLub_dirSup (fun i ↦ u i x) (isDirectedFamily_eval hu x)

@[simp]
theorem evalHom_apply (x : D) (f : DCPOHom.{w} D E) : evalHom x f = f x :=
  rfl

/-- Construct a curried continuous binary morphism `D → E → F` from separate preservation of
`Type w`-indexed directed least upper bounds in each argument. -/
def mk₂ (f : D → E → F)
    (hf_left : ∀ y : E, PreservesDirectedLub.{w} (fun x : D ↦ f x y))
    (hf_right : ∀ x : D, PreservesDirectedLub.{w} (f x)) :
    DCPOHom.{w} D (DCPOHom.{w} E F) :=
  mkOfPreservesLub (fun x ↦ mkOfPreservesLub (f x) (hf_right x)) fun _ u hu _ hx ↦
    isLubFamily_of_pointwise fun y ↦ hf_left y u hu hx

@[simp]
theorem mk₂_apply (f : D → E → F)
    (hf_left : ∀ y : E, PreservesDirectedLub.{w} (fun x : D ↦ f x y))
    (hf_right : ∀ x : D, PreservesDirectedLub.{w} (f x)) (x : D) (y : E) :
    mk₂ f hf_left hf_right x y = f x y :=
  rfl

/-- The constant combinator `K : D → E → D` as a continuous morphism. -/
def kHom : DCPOHom.{w} D (DCPOHom.{w} E D) where
  toFun x := const x
  monotone' _ _ hxy _ := hxy
  map_dirSup' _ u hu :=
    isLubFamily_of_pointwise fun _ ↦ DirectedComplete.isLub_dirSup u hu

@[simp]
theorem kHom_apply (x : D) (y : E) : (kHom : DCPOHom.{w} D (DCPOHom.{w} E D)) x y = x :=
  rfl

/-- Pointwise application of a continuous family of continuous maps `f : D → E → F` to a
continuous map `g : D → E`, returning a continuous map `D → F`. -/
def sApply (f : DCPOHom.{w} D (DCPOHom.{w} E F)) (g : DCPOHom.{w} D E) :
    DCPOHom.{w} D F where
  toFun x := f x (g x)
  monotone' x y hxy :=
    ((f.monotone hxy) (g x)).trans ((f y).monotone (g.monotone hxy))
  map_dirSup' I u hu := by
    refine ⟨fun i ↦ ?_, fun c hc ↦ ?_⟩
    · have hi : u i ≤ DirectedComplete.dirSup u hu := le_dirSup u hu i
      exact ((f.monotone hi) (g (u i))).trans
        ((f (DirectedComplete.dirSup u hu)).monotone (g.monotone hi))
    · have hglub := g.isLub_map_dirSup u hu
      have hfeval : IsLubFamily (fun i : I ↦ f (u i) (g (DirectedComplete.dirSup u hu)))
          (f (DirectedComplete.dirSup u hu) (g (DirectedComplete.dirSup u hu))) := by
        rw [f.map_dirSup u hu, dirSup_apply]
        exact DirectedComplete.isLub_dirSup _ _
      refine hfeval.2 c fun i ↦ ?_
      have hgeval : IsLubFamily (fun j : I ↦ f (u i) (g (u j)))
          (f (u i) (g (DirectedComplete.dirSup u hu))) :=
        (f (u i)).preservesDirectedLub (g ∘ u) (g.map_directed hu) hglub
      refine hgeval.2 c fun j ↦ ?_
      obtain ⟨k, hik, hjk⟩ := hu.2 i j
      exact (((f.monotone hik) (g (u j))).trans
        ((f (u k)).monotone (g.monotone hjk))).trans (hc k)

@[simp]
theorem sApply_apply (f : DCPOHom.{w} D (DCPOHom.{w} E F)) (g : DCPOHom.{w} D E) (x : D) :
    sApply f g x = f x (g x) :=
  rfl

/-- The substitution combinator `S : (D → E → F) → (D → E) → D → F` as a continuous morphism. -/
def sHom :
    DCPOHom.{w} (DCPOHom.{w} D (DCPOHom.{w} E F))
      (DCPOHom.{w} (DCPOHom.{w} D E) (DCPOHom.{w} D F)) :=
  mk₂ sApply
    (fun g _ u hu f hf ↦
      isLubFamily_of_pointwise fun x ↦ by
        have hfx : IsLubFamily (fun i ↦ u i x (g x)) (f x (g x)) :=
          (evalHom (g x)).preservesDirectedLub (fun i ↦ u i x)
            ((evalHom x).map_directed hu)
            ((evalHom x).preservesDirectedLub u hu hf)
        exact hfx)
    (fun f _ u hu g hg ↦
      isLubFamily_of_pointwise fun x ↦
        (f x).preservesDirectedLub (fun i ↦ u i x)
          ((evalHom x).map_directed hu)
          ((evalHom x).preservesDirectedLub u hu hg))

@[simp]
theorem sHom_apply (f : DCPOHom.{w} D (DCPOHom.{w} E F)) (g : DCPOHom.{w} D E) (x : D) :
    sHom f g x = f x (g x) :=
  rfl

/-- First projection from a product of `w`-dcpos as a continuous morphism. -/
def fst : DCPOHom.{w} (D × E) D where
  toFun := Prod.fst
  monotone' := monotone_fst
  map_dirSup' _ _ hu := DirectedComplete.isLub_dirSup _ (hu.comp_monotone monotone_fst)

@[simp]
theorem fst_apply (p : D × E) : (fst : DCPOHom.{w} (D × E) D) p = p.1 :=
  rfl

/-- Second projection from a product of `w`-dcpos as a continuous morphism. -/
def snd : DCPOHom.{w} (D × E) E where
  toFun := Prod.snd
  monotone' := monotone_snd
  map_dirSup' _ _ hu := DirectedComplete.isLub_dirSup _ (hu.comp_monotone monotone_snd)

@[simp]
theorem snd_apply (p : D × E) : (snd : DCPOHom.{w} (D × E) E) p = p.2 :=
  rfl

/-- Pairing of two continuous morphisms into a product of `w`-dcpos. -/
def prod (f : DCPOHom.{w} D E) (g : DCPOHom.{w} D F) : DCPOHom.{w} D (E × F) where
  toFun x := (f x, g x)
  monotone' _ _ hxy := ⟨f.monotone hxy, g.monotone hxy⟩
  map_dirSup' _ u hu :=
    ⟨fun i ↦ ⟨(f.isLub_map_dirSup u hu).1 i, (g.isLub_map_dirSup u hu).1 i⟩,
     fun p hp ↦ ⟨(f.isLub_map_dirSup u hu).2 p.1 fun i ↦ (hp i).1,
                 (g.isLub_map_dirSup u hu).2 p.2 fun i ↦ (hp i).2⟩⟩

@[simp]
theorem prod_apply (f : DCPOHom.{w} D E) (g : DCPOHom.{w} D F) (x : D) :
    (f.prod g) x = (f x, g x) :=
  rfl

/-- Currying a continuous morphism on a product `D × E → F` into `D → E → F`. -/
def curry (f : DCPOHom.{w} (D × E) F) : DCPOHom.{w} D (DCPOHom.{w} E F) :=
  mk₂ (fun x y ↦ f (x, y))
    (fun y ↦ (f.comp (id.prod (const y))).preservesDirectedLub)
    (fun x ↦ (f.comp ((const x).prod id)).preservesDirectedLub)

@[simp]
theorem curry_apply (f : DCPOHom.{w} (D × E) F) (x : D) (y : E) :
    f.curry x y = f (x, y) :=
  rfl

/-- Uncurrying a continuous morphism `D → E → F` into a continuous morphism `D × E → F`. -/
def uncurry (f : DCPOHom.{w} D (DCPOHom.{w} E F)) : DCPOHom.{w} (D × E) F :=
  sHom (f.comp fst) snd

@[simp]
theorem uncurry_apply (f : DCPOHom.{w} D (DCPOHom.{w} E F)) (p : D × E) :
    f.uncurry p = f p.1 p.2 :=
  rfl

end Basic

/-- Bridge to Mathlib's `ScottContinuous`: when the domain lives in the indexing universe `w`,
every `w`-dcpo morphism is Scott continuous on all directed subsets. -/
theorem scottContinuous.{w, v} {D : Type w} {E : Type v}
    [DirectedComplete.{w} D] [DirectedComplete.{w} E]
    (f : DCPOHom.{w} D E) : ScottContinuous f := by
  intro d hne hdir a ha
  let u : d → D := Subtype.val
  have hu : IsDirectedFamily u := by
    refine ⟨let ⟨x, hx⟩ := hne; ⟨⟨x, hx⟩⟩, fun i j ↦ ?_⟩
    obtain ⟨z, hz, hiz, hjz⟩ := hdir i.1 i.2 j.1 j.2
    exact ⟨⟨z, hz⟩, hiz, hjz⟩
  have hlub : IsLubFamily u a :=
    ⟨fun i ↦ ha.1 i.2, fun y hy ↦ ha.2 fun x hx ↦ hy ⟨x, hx⟩⟩
  have hflub : IsLubFamily (f ∘ u) (f a) := f.preservesDirectedLub u hu hlub
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hflub.1 ⟨x, hx⟩
  · intro y hy
    exact hflub.2 y fun i ↦ hy ⟨i.1, i.2, rfl⟩

end DCPOHom

/-! ### Pointed `w`-dcpos -/

/-- A bundled `w`-directed complete poset with a least element `⊥`. -/
structure PointedDCPO.{w, u} : Type (max (w + 1) (u + 1)) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- The `w`-directed completeness structure on `carrier` (including its `PartialOrder`). -/
  directedComplete : DirectedComplete.{w} carrier
  /-- The least element structure on `carrier`. -/
  orderBot : OrderBot carrier

namespace PointedDCPO

section Basic

universe w u v

instance instCoeSort : CoeSort (PointedDCPO.{w, u}) (Type u) :=
  ⟨PointedDCPO.carrier⟩

instance instDirectedComplete (D : PointedDCPO.{w, u}) : DirectedComplete.{w} D :=
  D.directedComplete

instance instOrderBot (D : PointedDCPO.{w, u}) : OrderBot D :=
  D.orderBot

/-- Bundle a type equipped with `DirectedComplete.{w}` and `OrderBot` into a
`PointedDCPO.{w, u}`. -/
def of (D : Type u) [DirectedComplete.{w} D] [OrderBot D] :
    PointedDCPO.{w, u} where
  carrier := D
  directedComplete := inferInstance
  orderBot := inferInstance

/-- The exponential `E^D` of pointed `w`-dcpos, consisting of continuous morphisms ordered
pointwise. -/
def exp (D : PointedDCPO.{w, u}) (E : PointedDCPO.{w, v}) : PointedDCPO.{w, max u v} where
  carrier := DCPOHom.{w} D E
  directedComplete := inferInstance
  orderBot := inferInstance

end Basic

end PointedDCPO

/-! ### Kleene's least fixed point operator -/

section LeastFixedPoint

universe w u
variable {D : Type u} [DirectedComplete.{w} D] [OrderBot D]

/-- The `n`-th iteration functional `f ↦ f^[n] ⊥` as a continuous morphism `D^D → D`. -/
def iterHom : ℕ → DCPOHom.{w} (DCPOHom.{w} D D) D
  | 0 => DCPOHom.const ⊥
  | n + 1 => DCPOHom.sHom DCPOHom.id (iterHom n)

@[simp]
theorem iterHom_apply (n : ℕ) (f : DCPOHom.{w} D D) :
    iterHom n f = f^[n] ⊥ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterHom, DCPOHom.sHom_apply, DCPOHom.id_apply, ih, Function.iterate_succ_apply']

private theorem monotone_nat_of_step {P : Type*} [Preorder P] (g : ℕ → P)
    (hstep : ∀ n : ℕ, g n ≤ g (n + 1)) : Monotone g := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (hstep m)

/-- The sequence of iteration functionals `n ↦ iterHom n` is monotone in `n`. -/
theorem monotone_iterHom :
    Monotone (iterHom : ℕ → DCPOHom.{w} (DCPOHom.{w} D D) D) :=
  monotone_nat_of_step iterHom fun n ↦ by
    induction n with
    | zero =>
      intro f
      exact bot_le
    | succ n ih =>
      intro f
      exact f.monotone (ih f)

/-- The `ULift.{w} ℕ`-indexed family of iteration functionals `n ↦ iterHom n.down` is directed. -/
theorem isDirectedFamily_iterHom :
    IsDirectedFamily (fun n : ULift.{w} ℕ ↦
      (iterHom n.down : DCPOHom.{w} (DCPOHom.{w} D D) D)) :=
  ⟨⟨ULift.up 0⟩, fun i j ↦
    ⟨ULift.up (max i.down j.down),
     monotone_iterHom (le_max_left i.down j.down),
     monotone_iterHom (le_max_right i.down j.down)⟩⟩

/-- For any continuous endomorphism `f : D → D`, the `ULift.{w} ℕ`-indexed chain `n ↦ f^[n] ⊥`
is directed. -/
theorem isDirectedFamily_iterate_bot (f : DCPOHom.{w} D D) :
    IsDirectedFamily (fun n : ULift.{w} ℕ ↦ f^[n.down] ⊥) := by
  have h := DCPOHom.isDirectedFamily_eval (isDirectedFamily_iterHom (D := D)) f
  simpa only [iterHom_apply] using h

/-- Kleene's continuous least fixed point operator `μ : D^D → D`. -/
def leastFixedPointHom : DCPOHom.{w} (DCPOHom.{w} D D) D :=
  DirectedComplete.dirSup
    (fun n : ULift.{w} ℕ ↦ (iterHom n.down : DCPOHom.{w} (DCPOHom.{w} D D) D))
    isDirectedFamily_iterHom

/-- Explicit formula for the least fixed point of a continuous endomorphism as the directed
supremum of the Kleene chain `f^[n] ⊥`. -/
theorem leastFixedPoint_apply (f : DCPOHom.{w} D D) :
    leastFixedPointHom f =
      DirectedComplete.dirSup (fun n : ULift.{w} ℕ ↦ f^[n.down] ⊥)
        (isDirectedFamily_iterate_bot f) := by
  change (DirectedComplete.dirSup
    (fun n : ULift.{w} ℕ ↦ (iterHom n.down : DCPOHom.{w} (DCPOHom.{w} D D) D))
    isDirectedFamily_iterHom) f = _
  rw [DCPOHom.dirSup_apply]
  exact dirSup_congr _ _ fun n ↦ iterHom_apply n.down f

/-- `leastFixedPointHom f` is a fixed point of `f`. -/
theorem leastFixedPoint_isFixed (f : DCPOHom.{w} D D) :
    f (leastFixedPointHom f) = leastFixedPointHom f := by
  apply le_antisymm
  · rw [leastFixedPoint_apply f, f.map_dirSup]
    refine dirSup_le fun n ↦ ?_
    change f (f^[n.down] ⊥) ≤ _
    rw [← Function.iterate_succ_apply' f n.down ⊥]
    exact le_dirSup (fun m : ULift.{w} ℕ ↦ f^[m.down] ⊥)
      (isDirectedFamily_iterate_bot f) (ULift.up (n.down + 1))
  · have hstep : ∀ n : ULift.{w} ℕ, f^[n.down] ⊥ ≤ f (leastFixedPointHom f) := by
      intro n
      cases hn : n.down with
      | zero => exact bot_le
      | succ m =>
        rw [Function.iterate_succ_apply']
        refine f.monotone ?_
        rw [leastFixedPoint_apply f]
        exact le_dirSup (fun k : ULift.{w} ℕ ↦ f^[k.down] ⊥)
          (isDirectedFamily_iterate_bot f) (ULift.up m)
    calc
      leastFixedPointHom f =
          DirectedComplete.dirSup (fun n : ULift.{w} ℕ ↦ f^[n.down] ⊥)
            (isDirectedFamily_iterate_bot f) := leastFixedPoint_apply f
      _ ≤ f (leastFixedPointHom f) := dirSup_le hstep

/-- `leastFixedPointHom f` lies below every pre-fixed point `d` with `f d ≤ d`. -/
theorem leastFixedPoint_le (f : DCPOHom.{w} D D) {d : D} (hd : f d ≤ d) :
    leastFixedPointHom f ≤ d := by
  rw [leastFixedPoint_apply f]
  refine dirSup_le fun n ↦ ?_
  induction n.down with
  | zero => exact bot_le
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (f.monotone ih).trans hd

end LeastFixedPoint

/-! ### Predicative universe-tracked pointed dcpos -/

/-- Universe-preserving identity witness type on `α : Type u`, living directly in `Type u` without
resizing through `Prop`. -/
inductive PathEq.{u} {α : Type u} (a : α) : α → Type u
  /-- Reflexivity path in `Type u`. -/
  | refl : PathEq a a

/-- Proof irrelevance for `PathEq x y` in `Type u`. -/
instance instSubsingletonPathEq.{u} {α : Type u} (x y : α) : Subsingleton (PathEq x y) :=
  ⟨fun p q ↦ by cases p; cases q; rfl⟩

/-- Convert a `Type u`-valued identity witness `PathEq x y` to `x = y`. -/
theorem PathEq.to_eq.{u} {α : Type u} {x y : α} (h : PathEq x y) : x = y := by
  cases h; rfl

/-- Lift `x = y` to a `Type u`-valued identity witness `PathEq x y`. -/
def PathEq.of_eq.{u} {α : Type u} {x y : α} (h : x = y) : PathEq x y :=
  h ▸ PathEq.refl

/-- A homotopy proposition (subsingleton type) in universe `v`, modeling the universe `Ω_v` of
`v`-small truth values in predicative univalent type theory. -/
structure HProp.{v} : Type (v + 1) where
  /-- The underlying type of witnesses. -/
  val : Type v
  /-- Proof irrelevance (subsingleton property). -/
  isProp : Subsingleton val

namespace HProp

instance instSubsingleton.{v} (p : HProp.{v}) : Subsingleton p.val :=
  p.isProp

/-- Embed a Lean `Prop` (`Type 0` truth value) into `HProp.{v}` via `ULift.{v} (PLift P)`. -/
def ofProp.{v} (P : Prop) : HProp.{v} where
  val := ULift.{v, 0} (PLift P)
  isProp := ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ↦ rfl⟩

/-- Predicative propositional truncation of a type `α : Type t` into `HProp.{t}`, constructed
directly in `Type t` as the quotient `Quot (fun _ _ : α ↦ True)` without resizing through `Prop`. -/
def trunc.{t} (α : Type t) : HProp.{t} where
  val := Quot (fun _ _ : α ↦ True)
  isProp := ⟨fun x y ↦ Quot.induction_on₂ x y fun _ _ ↦ Quot.sound trivial⟩

/-- Truncation constructor `|a| : (HProp.trunc α).val`. -/
def truncMk.{t} {α : Type t} (a : α) : (trunc.{t} α).val :=
  Quot.mk _ a

/-- Elimination from `(HProp.trunc α).val` into any subsingleton type `β : Type v`. -/
def truncRec.{t, v} {α : Type t} {β : Type v} [Subsingleton β] (f : α → β)
    (x : (trunc.{t} α).val) : β :=
  Quot.lift f (fun a b _ ↦ Subsingleton.elim (f a) (f b)) x

/-- Nonemptiness of `(HProp.trunc α).val` is equivalent to `Nonempty α`. -/
theorem nonempty_trunc_iff.{t} {α : Type t} : Nonempty (trunc.{t} α).val ↔ Nonempty α :=
  ⟨fun ⟨x⟩ ↦ Quot.induction_on x fun a ↦ ⟨a⟩, fun ⟨a⟩ ↦ ⟨truncMk a⟩⟩

/-- Identity proposition on `α : Type u` living directly in `HProp.{u}` via `PathEq`. -/
def idEq.{u} {α : Type u} (x y : α) : HProp.{u} where
  val := PathEq x y
  isProp := inferInstance

/-- Function-space implication from `α : Type u` into `q : HProp.{v}`, living in
`HProp.{max u v}`. -/
def imp.{u, v} (α : Type u) (q : HProp.{v}) : HProp.{max u v} where
  val := α → q.val
  isProp := ⟨fun f g ↦ funext fun a ↦ Subsingleton.elim (f a) (g a)⟩

/-- Dependent product of `v`-small propositions indexed by a `u`-small type, living in
`HProp.{max u v}`. -/
def pi.{u, v} {α : Type u} (P : α → HProp.{v}) : HProp.{max u v} where
  val := ∀ a : α, (P a).val
  isProp := ⟨fun f g ↦ funext fun a ↦ Subsingleton.elim (f a) (g a)⟩

/-- Conjunction (product) of two `HProp`s. -/
def prod.{u, v} (p : HProp.{u}) (q : HProp.{v}) : HProp.{max u v} where
  val := p.val × q.val
  isProp := ⟨fun a b ↦ Prod.ext (Subsingleton.elim a.1 b.1) (Subsingleton.elim a.2 b.2)⟩

end HProp

/-- Predicative directedness of a family `u : I → D` with respect to an `HProp.{v}`-valued
relation `le`, taking values in `HProp.{max w v}`. -/
def PredDirected.{w, u, v} {D : Type u} (le : D → D → HProp.{v}) {I : Type w} (u : I → D) :
    HProp.{max w v} :=
  HProp.prod (HProp.trunc I)
    (HProp.pi fun i : I ↦ HProp.pi fun j : I ↦
      HProp.trunc (Σ k : I, (le (u i) (u k)).val × (le (u j) (u k)).val))

/-- Predicative least-upper-bound predicate for a family `u : I → D` and element `x : D`
with respect to an `HProp.{v}`-valued order, taking values in `HProp.{max w (max u v)}` without
resizing `(le (u i) y).val` through `Prop`. -/
def PredIsLub.{w, u, v} {D : Type u} (le : D → D → HProp.{v}) {I : Type w} (u : I → D) (x : D) :
    HProp.{max w (max u v)} :=
  HProp.prod
    (HProp.pi fun i : I ↦ le (u i) x)
    (HProp.pi fun y : D ↦ HProp.imp (∀ i : I, (le (u i) y).val) (le x y))

/-- A predicative universe-tracked `w`-directed complete poset with a least element, modeling
`W-(DCPO_⊥)_{U, V}`: carrier in `Type u`, proposition-valued order in `HProp.{v}`, and suprema
of `Type w`-indexed directed families. -/
structure PredicativeDCPOBot.{w, u, v} :
    Type (max (w + 1) (max (u + 1) (v + 1))) where
  /-- The underlying carrier type in `Type u`. -/
  carrier : Type u
  /-- The `v`-small proposition-valued partial order. -/
  le : carrier → carrier → HProp.{v}
  /-- Reflexivity of `le`. -/
  leRefl : ∀ x : carrier, (le x x).val
  /-- Antisymmetry of `le`. -/
  le_antisymm : ∀ {x y : carrier}, (le x y).val → (le y x).val → x = y
  /-- Transitivity of `le`. -/
  leTrans : ∀ {x y z : carrier}, (le x y).val → (le y z).val → (le x z).val
  /-- The least element. -/
  bot : carrier
  /-- `bot` lies below every element. -/
  botLe : ∀ x : carrier, (le bot x).val
  /-- Least upper bound of a `Type w`-indexed directed family. -/
  dirSup : ∀ (I : Type w) (u : I → carrier), (PredDirected le u).val → carrier
  /-- `dirSup I u hu` is the least upper bound of `u`. -/
  isLubDirSup : ∀ (I : Type w) (u : I → carrier) (hu : (PredDirected le u).val),
    (PredIsLub le u (dirSup I u hu)).val

/-- Uniqueness of predicative directed suprema: if `x` is a least upper bound of `u`, then
`D.dirSup I u hu = x`. -/
theorem PredicativeDCPOBot.dirSup_eq_of_isLub.{w, u, v} (D : PredicativeDCPOBot.{w, u, v})
    {I : Type w} {u : I → D.carrier} (hu : (PredDirected D.le u).val) {x : D.carrier}
    (hx : (PredIsLub D.le u x).val) : D.dirSup I u hu = x :=
  D.le_antisymm ((D.isLubDirSup I u hu).2 x hx.1) (hx.2 (D.dirSup I u hu) (D.isLubDirSup I u hu).1)

/-- A continuous morphism between predicative universe-tracked pointed `w`-dcpos
`D : PredicativeDCPOBot.{w, u, v}` and `E : PredicativeDCPOBot.{w, u', v'}`.
Its universe level is `max (w + 1) (max v (max v' (max u u')))`. -/
structure PredContinuousHom.{w, u, v, u', v'}
    (D : PredicativeDCPOBot.{w, u, v}) (E : PredicativeDCPOBot.{w, u', v'}) :
    Type (max (w + 1) (max v (max v' (max u u')))) where
  /-- The underlying function between carriers. -/
  toFun : D.carrier → E.carrier
  /-- Preservation of least upper bounds of `Type w`-indexed directed families. -/
  preservesDirSup : ∀ (I : Type w) (u : I → D.carrier) (hu : (PredDirected D.le u).val),
    (PredIsLub E.le (toFun ∘ u) (toFun (D.dirSup I u hu))).val

namespace PredContinuousHom

section Basic

universe w u v u' v' u'' v''

@[ext]
theorem ext {D : PredicativeDCPOBot.{w, u, v}} {E : PredicativeDCPOBot.{w, u', v'}}
    {f g : PredContinuousHom D E} (h : ∀ x : D.carrier, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      have hfg : f = g := funext h
      subst hfg
      congr 1
      refine funext fun I ↦ funext fun u ↦ funext fun hu ↦ ?_
      exact Subsingleton.elim (hf I u hu) (hg I u hu)

/-- Every predicative continuous morphism preserves the `HProp`-valued order. -/
def monotone {D : PredicativeDCPOBot.{w, u, v}} {E : PredicativeDCPOBot.{w, u', v'}}
    (f : PredContinuousHom D E) {x y : D.carrier} (hxy : (D.le x y).val) :
    (E.le (f.toFun x) (f.toFun y)).val := by
  let I : Type w := PUnit.{w + 1} ⊕ PUnit.{w + 1}
  let u : I → D.carrier := Sum.elim (fun _ ↦ x) (fun _ ↦ y)
  have hu : (PredDirected D.le u).val :=
    ⟨HProp.truncMk (Sum.inl PUnit.unit), fun i j ↦
      HProp.truncMk ⟨Sum.inr PUnit.unit,
        (match i with | Sum.inl _ => hxy | Sum.inr _ => D.leRefl y),
        (match j with | Sum.inl _ => hxy | Sum.inr _ => D.leRefl y)⟩⟩
  have hsup_eq : D.dirSup I u hu = y :=
    D.le_antisymm
      ((D.isLubDirSup I u hu).2 y fun i ↦
        match i with
        | Sum.inl _ => hxy
        | Sum.inr _ => D.leRefl y)
      ((D.isLubDirSup I u hu).1 (Sum.inr PUnit.unit))
  have hflub := f.preservesDirSup I u hu
  rw [hsup_eq] at hflub
  exact hflub.1 (Sum.inl PUnit.unit)

/-- Every predicative continuous morphism preserves `PredDirected` families. -/
def map_directed {D : PredicativeDCPOBot.{w, u, v}} {E : PredicativeDCPOBot.{w, u', v'}}
    (f : PredContinuousHom D E) {I : Type w} {u : I → D.carrier}
    (hu : (PredDirected D.le u).val) : (PredDirected E.le (f.toFun ∘ u)).val :=
  ⟨hu.1, fun i j ↦ HProp.truncRec
    (fun ⟨k, hik, hjk⟩ ↦ HProp.truncMk ⟨k, f.monotone hik, f.monotone hjk⟩) (hu.2 i j)⟩

/-- Identity continuous morphism on `D : PredicativeDCPOBot.{w, u, v}`. -/
def id (D : PredicativeDCPOBot.{w, u, v}) : PredContinuousHom D D where
  toFun x := x
  preservesDirSup I u hu := D.isLubDirSup I u hu

/-- Constant continuous morphism `D → E` with value `y : E.carrier`. -/
def const (D : PredicativeDCPOBot.{w, u, v}) {E : PredicativeDCPOBot.{w, u', v'}}
    (y : E.carrier) : PredContinuousHom D E where
  toFun _ := y
  preservesDirSup _ _ hu := ⟨fun _ ↦ E.leRefl y, fun _ hz ↦ HProp.truncRec hz hu.1⟩

/-- Composition of predicative continuous morphisms. -/
def comp {D : PredicativeDCPOBot.{w, u, v}} {E : PredicativeDCPOBot.{w, u', v'}}
    {F : PredicativeDCPOBot.{w, u'', v''}}
    (g : PredContinuousHom E F) (f : PredContinuousHom D E) : PredContinuousHom D F where
  toFun x := g.toFun (f.toFun x)
  preservesDirSup I u hu := by
    have heq : f.toFun (D.dirSup I u hu) = E.dirSup I (f.toFun ∘ u) (f.map_directed hu) :=
      (E.dirSup_eq_of_isLub (f.map_directed hu) (f.preservesDirSup I u hu)).symm
    change (PredIsLub F.le (g.toFun ∘ (f.toFun ∘ u)) (g.toFun (f.toFun (D.dirSup I u hu)))).val
    rw [heq]
    exact g.preservesDirSup I (f.toFun ∘ u) (f.map_directed hu)

end Basic

end PredContinuousHom

namespace PredicativeDCPOBot

/-- Evaluation of a predicatively directed family of continuous morphisms at a point yields a
predicatively directed family in the codomain. -/
def evalDirected.{w, u, v, u', v'}
    {D : PredicativeDCPOBot.{w, u, v}} {E : PredicativeDCPOBot.{w, u', v'}}
    {I : Type w} {F : I → PredContinuousHom D E}
    (hF : (PredDirected (fun f g : PredContinuousHom D E ↦
      HProp.pi fun x : D.carrier ↦ E.le (f.toFun x) (g.toFun x)) F).val)
    (x : D.carrier) :
    (PredDirected E.le (fun i : I ↦ (F i).toFun x)).val :=
  ⟨hF.1, fun i j ↦ HProp.truncRec
    (fun ⟨k, hik, hjk⟩ ↦ HProp.truncMk ⟨k, hik x, hjk x⟩) (hF.2 i j)⟩

/-- The exponential of predicative universe-tracked pointed `w`-dcpos:
if `D : PredicativeDCPOBot.{w, u, v}` and `E : PredicativeDCPOBot.{w, u', v'}`, then
`D.exp E : PredicativeDCPOBot.{w, max (w + 1) (max v (max v' (max u u'))), max u v'}`. -/
def exp.{w, u, v, u', v'}
    (D : PredicativeDCPOBot.{w, u, v}) (E : PredicativeDCPOBot.{w, u', v'}) :
    PredicativeDCPOBot.{w, max (w + 1) (max v (max v' (max u u'))), max u v'} where
  carrier := PredContinuousHom D E
  le f g := HProp.pi fun x : D.carrier ↦ E.le (f.toFun x) (g.toFun x)
  leRefl f x := E.leRefl (f.toFun x)
  le_antisymm hfg hgf := PredContinuousHom.ext fun x ↦ E.le_antisymm (hfg x) (hgf x)
  leTrans hfg hgh x := E.leTrans (hfg x) (hgh x)
  bot := PredContinuousHom.const D E.bot
  botLe f x := E.botLe (f.toFun x)
  dirSup I F hF :=
    { toFun := fun x ↦ E.dirSup I (fun i ↦ (F i).toFun x) (evalDirected hF x)
      preservesDirSup := fun J u hu ↦
        ⟨fun j ↦ (E.isLubDirSup I (fun i ↦ (F i).toFun (u j)) (evalDirected hF (u j))).2
            (E.dirSup I (fun i ↦ (F i).toFun (D.dirSup J u hu))
              (evalDirected hF (D.dirSup J u hu)))
            fun i ↦ E.leTrans ((F i).monotone ((D.isLubDirSup J u hu).1 j))
              ((E.isLubDirSup I (fun k ↦ (F k).toFun (D.dirSup J u hu))
                (evalDirected hF (D.dirSup J u hu))).1 i),
         fun y hy ↦
          (E.isLubDirSup I (fun i ↦ (F i).toFun (D.dirSup J u hu))
            (evalDirected hF (D.dirSup J u hu))).2 y fun i ↦
            ((F i).preservesDirSup J u hu).2 y fun j ↦
              E.leTrans
                ((E.isLubDirSup I (fun k ↦ (F k).toFun (u j))
                  (evalDirected hF (u j))).1 i)
                (hy j)⟩ }
  isLubDirSup I F hF :=
    ⟨fun i x ↦ (E.isLubDirSup I (fun k ↦ (F k).toFun x) (evalDirected hF x)).1 i,
     fun G hG x ↦
      (E.isLubDirSup I (fun k ↦ (F k).toFun x) (evalDirected hF x)).2 (G.toFun x) fun i ↦ hG i x⟩

/-- Curried binary constructor `PredContinuousHom D (E.exp F)` from separate continuity in each
argument. -/
def mk₂.{w, u, v, u', v', u'', v''}
    {D : PredicativeDCPOBot.{w, u, v}} {E : PredicativeDCPOBot.{w, u', v'}}
    {F : PredicativeDCPOBot.{w, u'', v''}}
    (f : D.carrier → E.carrier → F.carrier)
    (h₁ : ∀ (y : E.carrier) (I : Type w) (u : I → D.carrier) (hu : (PredDirected D.le u).val),
      (PredIsLub F.le (fun i ↦ f (u i) y) (f (D.dirSup I u hu) y)).val)
    (h₂ : ∀ (x : D.carrier) (I : Type w) (u : I → E.carrier) (hu : (PredDirected E.le u).val),
      (PredIsLub F.le (fun i ↦ f x (u i)) (f x (E.dirSup I u hu))).val) :
    PredContinuousHom D (E.exp F) where
  toFun x := { toFun := f x, preservesDirSup := h₂ x }
  preservesDirSup I u hu :=
    ⟨fun i y ↦ (h₁ y I u hu).1 i, fun g hg y ↦ (h₁ y I u hu).2 (g.toFun y) fun i ↦ hg i y⟩

/-- Diagonal application `a ↦ (Φ a) (ψ a)` of predicative continuous morphisms. -/
def diagApp.{w, u, v, u', v', u'', v''}
    {D : PredicativeDCPOBot.{w, u, v}} {E : PredicativeDCPOBot.{w, u', v'}}
    {F : PredicativeDCPOBot.{w, u'', v''}}
    (Φ : PredContinuousHom D (E.exp F)) (ψ : PredContinuousHom D E) : PredContinuousHom D F where
  toFun x := (Φ.toFun x).toFun (ψ.toFun x)
  preservesDirSup I u hu := by
    let xSup := D.dirSup I u hu
    refine ⟨fun i ↦ ?_, fun z hz ↦ ?_⟩
    · have hui := (D.isLubDirSup I u hu).1 i
      exact F.leTrans ((Φ.toFun (u i)).monotone (ψ.monotone hui))
        ((Φ.monotone hui) (ψ.toFun xSup))
    · have hdiag : ∀ i j : I, (F.le ((Φ.toFun (u i)).toFun (ψ.toFun (u j))) z).val := fun i j ↦
        HProp.truncRec (fun ⟨k, hik, hjk⟩ ↦
          F.leTrans ((Φ.toFun (u i)).monotone (ψ.monotone hjk))
            (F.leTrans ((Φ.monotone hik) (ψ.toFun (u k))) (hz k)))
          (hu.2 i j)
      have hψeq : ψ.toFun xSup = E.dirSup I (ψ.toFun ∘ u) (ψ.map_directed hu) :=
        (E.dirSup_eq_of_isLub (ψ.map_directed hu) (ψ.preservesDirSup I u hu)).symm
      have hi_bound : ∀ i : I, (F.le ((Φ.toFun (u i)).toFun (ψ.toFun xSup)) z).val := fun i ↦ by
        rw [hψeq]
        exact ((Φ.toFun (u i)).preservesDirSup I (ψ.toFun ∘ u) (ψ.map_directed hu)).2 z (hdiag i)
      have hΦeq : Φ.toFun xSup = (E.exp F).dirSup I (Φ.toFun ∘ u) (Φ.map_directed hu) :=
        ((E.exp F).dirSup_eq_of_isLub (Φ.map_directed hu) (Φ.preservesDirSup I u hu)).symm
      change (F.le ((Φ.toFun xSup).toFun (ψ.toFun xSup)) z).val
      rw [hΦeq]
      exact (F.isLubDirSup I (fun i ↦ (Φ.toFun (u i)).toFun (ψ.toFun xSup))
        (evalDirected (Φ.map_directed hu) (ψ.toFun xSup))).2 z hi_bound

/-- Predicative constant combinator `kHom : D ⇒ E ⇒ D` in `PredicativeDCPOBot`. -/
def kHom.{w, u, v, u', v'}
    (D : PredicativeDCPOBot.{w, u, v}) (E : PredicativeDCPOBot.{w, u', v'}) :
    (D.exp (E.exp D)).carrier where
  toFun x := PredContinuousHom.const E x
  preservesDirSup I u hu :=
    ⟨fun i _ ↦ (D.isLubDirSup I u hu).1 i,
     fun g hg y ↦ (D.isLubDirSup I u hu).2 (g.toFun y) fun i ↦ hg i y⟩

@[simp]
theorem kHom_apply.{w, u, v, u', v'}
    (D : PredicativeDCPOBot.{w, u, v}) (E : PredicativeDCPOBot.{w, u', v'})
    (x : D.carrier) (y : E.carrier) : ((kHom D E).toFun x).toFun y = x :=
  rfl

/-- Predicative substitution combinator `sHom : (D ⇒ E ⇒ F) ⇒ (D ⇒ E) ⇒ D ⇒ F` in
`PredicativeDCPOBot`. -/
def sHom.{w, u, v, u', v', u'', v''}
    (D : PredicativeDCPOBot.{w, u, v}) (E : PredicativeDCPOBot.{w, u', v'})
    (F : PredicativeDCPOBot.{w, u'', v''}) :
    ((D.exp (E.exp F)).exp ((D.exp E).exp (D.exp F))).carrier :=
  mk₂ (D := D.exp (E.exp F)) (E := D.exp E) (F := D.exp F)
    (fun f g ↦ diagApp f g)
    (fun g I Φ hΦ ↦
      ⟨fun i x ↦ (F.isLubDirSup I (fun k ↦ ((Φ k).toFun x).toFun (g.toFun x))
          (evalDirected (evalDirected hΦ x) (g.toFun x))).1 i,
       fun h hh x ↦ (F.isLubDirSup I (fun k ↦ ((Φ k).toFun x).toFun (g.toFun x))
          (evalDirected (evalDirected hΦ x) (g.toFun x))).2 (h.toFun x) fun i ↦ hh i x⟩)
    (fun f I Ψ hΨ ↦
      ⟨fun i x ↦ ((f.toFun x).preservesDirSup I (fun k ↦ (Ψ k).toFun x)
          (evalDirected hΨ x)).1 i,
       fun h hh x ↦ ((f.toFun x).preservesDirSup I (fun k ↦ (Ψ k).toFun x)
          (evalDirected hΨ x)).2 (h.toFun x) fun i ↦ hh i x⟩)

@[simp]
theorem sHom_apply.{w, u, v, u', v', u'', v''}
    (D : PredicativeDCPOBot.{w, u, v}) (E : PredicativeDCPOBot.{w, u', v'})
    (F : PredicativeDCPOBot.{w, u'', v''})
    (f : (D.exp (E.exp F)).carrier) (g : (D.exp E).carrier) (x : D.carrier) :
    (((sHom D E F).toFun f).toFun g).toFun x = (f.toFun x).toFun (g.toFun x) :=
  rfl

/-- `n`-th Kleene iterate `f ↦ f^[n] D.bot` as a predicative continuous morphism `(D.exp D) → D`. -/
def iterPredHom.{w, u, v} (D : PredicativeDCPOBot.{w, u, v}) :
    ℕ → PredContinuousHom (D.exp D) D
  | 0 => PredContinuousHom.const (D.exp D) D.bot
  | n + 1 => diagApp (PredContinuousHom.id (D.exp D)) (iterPredHom D n)

@[simp]
theorem iterPredHom_zero.{w, u, v} (D : PredicativeDCPOBot.{w, u, v}) (f : (D.exp D).carrier) :
    (iterPredHom D 0).toFun f = D.bot :=
  rfl

@[simp]
theorem iterPredHom_succ.{w, u, v} (D : PredicativeDCPOBot.{w, u, v}) (n : ℕ)
    (f : (D.exp D).carrier) :
    (iterPredHom D (n + 1)).toFun f = f.toFun ((iterPredHom D n).toFun f) :=
  rfl

/-- Pointwise monotonicity step `(iterPredHom D n) f ≤ (iterPredHom D (n + 1)) f`. -/
def iterPredHom_le_succ.{w, u, v} (D : PredicativeDCPOBot.{w, u, v}) :
    ∀ (n : ℕ) (f : (D.exp D).carrier),
      (D.le ((iterPredHom D n).toFun f) ((iterPredHom D (n + 1)).toFun f)).val
  | 0, f => D.botLe (f.toFun D.bot)
  | n + 1, f => f.monotone (iterPredHom_le_succ D n f)

/-- Monotonicity of `n ↦ iterPredHom D n` with respect to `m ≤ n`. -/
def iterPredHom_mono.{w, u, v} (D : PredicativeDCPOBot.{w, u, v}) {m n : ℕ}
    (h : m ≤ n) : (((D.exp D).exp D).le (iterPredHom D m) (iterPredHom D n)).val := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm
    exact fun f ↦ D.leRefl ((iterPredHom D 0).toFun f)
  | succ k ih =>
    by_cases hmk : m ≤ k
    · exact fun f ↦ D.leTrans (ih hmk f) (iterPredHom_le_succ D k f)
    · have hmeq : m = k + 1 := Nat.le_antisymm h (Nat.gt_of_not_le hmk)
      subst hmeq
      exact fun f ↦ D.leRefl ((iterPredHom D (k + 1)).toFun f)

/-- Predicative directedness of the Kleene chain `n : ULift.{w} ℕ ↦ iterPredHom D n.down`. -/
def iterPredDirected.{w, u, v} (D : PredicativeDCPOBot.{w, u, v}) :
    (PredDirected ((D.exp D).exp D).le (fun n : ULift.{w} ℕ ↦ iterPredHom D n.down)).val :=
  ⟨HProp.truncMk ⟨0⟩, fun i j ↦
    HProp.truncMk ⟨⟨max i.down j.down⟩,
      iterPredHom_mono D (Nat.le_max_left i.down j.down),
      iterPredHom_mono D (Nat.le_max_right i.down j.down)⟩⟩

/-- Kleene's continuous least fixed point combinator `μ : (D ⇒ D) ⇒ D` constructed directly on
`D : PredicativeDCPOBot.{w, u, v}`. -/
def leastFixedPointHom.{w, u, v} (D : PredicativeDCPOBot.{w, u, v}) :
    ((D.exp D).exp D).carrier :=
  ((D.exp D).exp D).dirSup (ULift.{w} ℕ) (fun n ↦ iterPredHom D n.down) (iterPredDirected D)

/-- `(leastFixedPointHom D).toFun f` is a fixed point of `f`. -/
theorem leastFixedPoint_isFixed.{w, u, v} (D : PredicativeDCPOBot.{w, u, v})
    (f : (D.exp D).carrier) :
    f.toFun ((leastFixedPointHom D).toFun f) = (leastFixedPointHom D).toFun f := by
  let fam : ULift.{w} ℕ → D.carrier := fun n ↦ (iterPredHom D n.down).toFun f
  let hdir := evalDirected (iterPredDirected D) f
  have hflub := f.preservesDirSup (ULift.{w} ℕ) fam hdir
  have hlub_shift : (PredIsLub D.le (f.toFun ∘ fam) ((leastFixedPointHom D).toFun f)).val :=
    ⟨fun n ↦ (D.isLubDirSup (ULift.{w} ℕ) fam hdir).1 ⟨n.down + 1⟩,
     fun y hy ↦ (D.isLubDirSup (ULift.{w} ℕ) fam hdir).2 y fun m ↦ by
      rcases m with ⟨_ | k⟩
      · exact D.botLe y
      · exact hy ⟨k⟩⟩
  exact D.le_antisymm (hflub.2 _ hlub_shift.1) (hlub_shift.2 _ hflub.1)

/-- `(leastFixedPointHom D).toFun f` is the least pre-fixed point of `f`. -/
def leastFixedPoint_le.{w, u, v} (D : PredicativeDCPOBot.{w, u, v})
    {f : (D.exp D).carrier} {d : D.carrier} (hd : (D.le (f.toFun d) d).val) :
    (D.le ((leastFixedPointHom D).toFun f) d).val :=
  (D.isLubDirSup (ULift.{w} ℕ) (fun n ↦ (iterPredHom D n.down).toFun f)
    (evalDirected (iterPredDirected D) f)).2 d fun n ↦ by
      rcases n with ⟨k⟩
      induction k with
      | zero => exact D.botLe d
      | succ _ ih => exact D.leTrans (f.monotone ih) hd

/-- Closure of `PredicativeDCPOBot.{0, 1, 1}` under exponentials: setting `w = 0` and
`u = v = u' = v' = 1` in `PredicativeDCPOBot.exp` yields `PredicativeDCPOBot.{0, 1, 1}` with
no increase in universe levels. -/
def expZeroOne (D E : PredicativeDCPOBot.{0, 1, 1}) : PredicativeDCPOBot.{0, 1, 1} :=
  D.exp E

/-- Forgetful bridge converting a predicative universe-tracked pointed `w`-dcpo into a
`PointedDCPO.{w, u}` with `Prop`-valued order `Nonempty (D.le x y).val`. -/
noncomputable def toPointedDCPO.{w, u, v} (D : PredicativeDCPOBot.{w, u, v}) :
    PointedDCPO.{w, u} :=
  let po : PartialOrder D.carrier :=
    { le := fun x y ↦ Nonempty (D.le x y).val
      le_refl := fun x ↦ ⟨D.leRefl x⟩
      le_trans := fun _ _ _ ⟨hxy⟩ ⟨hyz⟩ ↦ ⟨D.leTrans hxy hyz⟩
      le_antisymm := fun _ _ ⟨hxy⟩ ⟨hyx⟩ ↦ D.le_antisymm hxy hyx }
  let toPredDir : ∀ {I : Type w} (u : I → D.carrier),
      @IsDirectedFamily D.carrier po I u → (PredDirected D.le u).val := fun _ hu ↦
    ⟨(HProp.nonempty_trunc_iff.mpr hu.1).some, fun i j ↦
      (HProp.nonempty_trunc_iff.mpr
        (let ⟨k, ⟨hik⟩, ⟨hjk⟩⟩ := hu.2 i j; ⟨⟨k, hik, hjk⟩⟩)).some⟩
  { carrier := D.carrier
    directedComplete :=
      { toPartialOrder := po
        dirSup := fun u hu ↦ D.dirSup _ u (toPredDir u hu)
        isLub_dirSup := fun u hu ↦
          ⟨fun i ↦ ⟨(D.isLubDirSup _ u (toPredDir u hu)).1 i⟩,
           fun y hy ↦ ⟨(D.isLubDirSup _ u (toPredDir u hu)).2 y fun i ↦ (hy i).some⟩⟩ }
    orderBot :=
      @OrderBot.mk D.carrier po.toLE ⟨D.bot⟩ fun x ↦ ⟨D.botLe x⟩ }

end PredicativeDCPOBot

/-- Lift any `PointedDCPO.{w, u}` into a predicative universe-tracked
`PredicativeDCPOBot.{w, u, v}` for any order universe `v`. -/
def PointedDCPO.toPredicativeDCPOBot.{w, u, v} (D : PointedDCPO.{w, u}) :
    PredicativeDCPOBot.{w, u, v} where
  carrier := D.carrier
  le x y := HProp.ofProp.{v} (x ≤ y)
  leRefl _ := ULift.up (PLift.up le_rfl)
  le_antisymm hxy hyx := le_antisymm hxy.down.down hyx.down.down
  leTrans hxy hyz := ULift.up (PLift.up (hxy.down.down.trans hyz.down.down))
  bot := ⊥
  botLe _ := ULift.up (PLift.up bot_le)
  dirSup _ u hu :=
    DirectedComplete.dirSup u
      ⟨HProp.nonempty_trunc_iff.mp ⟨hu.1⟩, fun i j ↦
        let ⟨⟨k, hik, hjk⟩⟩ := HProp.nonempty_trunc_iff.mp ⟨hu.2 i j⟩
        ⟨k, hik.down.down, hjk.down.down⟩⟩
  isLubDirSup _ u hu :=
    let hdir : IsDirectedFamily u :=
      ⟨HProp.nonempty_trunc_iff.mp ⟨hu.1⟩, fun i j ↦
        let ⟨⟨k, hik, hjk⟩⟩ := HProp.nonempty_trunc_iff.mp ⟨hu.2 i j⟩
        ⟨k, hik.down.down, hjk.down.down⟩⟩
    ⟨fun i ↦ ULift.up (PLift.up (le_dirSup u hdir i)),
     fun _ hy ↦ ULift.up (PLift.up (dirSup_le fun i ↦ (hy i).down.down))⟩

end Papers.arxiv_1904_09810

end

public section

namespace Papers.arxiv_1904_09810

/-! ### Bridge to subset-based `Order.IsDirectedComplete` at `w = u` -/

/-- When the index universe equals the carrier universe `u`, every constructive `u`-dcpo
`DirectedComplete.{u, u} D` satisfies subset-based directed completeness
`Order.IsDirectedComplete D` (without invoking `Classical.choice`). -/
theorem orderIsDirectedComplete_of_directedComplete.{u} (D : Type u)
    [DirectedComplete.{u, u} D] : Order.IsDirectedComplete D where
  exists_isLUB S hne hdir := by
    let u : S → D := Subtype.val
    have hu : IsDirectedFamily u := by
      refine ⟨let ⟨x, hx⟩ := hne; ⟨⟨x, hx⟩⟩, fun i j ↦ ?_⟩
      obtain ⟨z, hz, hiz, hjz⟩ := hdir i.1 i.2 j.1 j.2
      exact ⟨⟨z, hz⟩, hiz, hjz⟩
    exact ⟨DirectedComplete.dirSup u hu,
      ⟨fun x hx ↦ (DirectedComplete.isLub_dirSup u hu).1 ⟨x, hx⟩,
       fun y hy ↦ (DirectedComplete.isLub_dirSup u hu).2 y fun i ↦ hy i.2⟩⟩

/-- Classical equivalence at `w = u` between subset-based `Order.IsDirectedComplete D` and mere
inhabitation of `IsDirectedComplete.{u, u} D` on a partial order `D : Type u`. -/
theorem orderIsDirectedComplete_iff_nonempty_isDirectedComplete.{u} (D : Type u)
    [PartialOrder D] :
    Order.IsDirectedComplete D ↔ Nonempty (IsDirectedComplete.{u, u} D) := by
  constructor
  · intro hD
    refine ⟨{ dirSup := fun {I} u hu ↦
                Order.directedSup (Set.range u)
                  (let ⟨i⟩ := hu.1; ⟨u i, i, rfl⟩)
                  (by
                    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
                    obtain ⟨k, hik, hjk⟩ := hu.2 i j
                    exact ⟨u k, ⟨k, rfl⟩, hik, hjk⟩)
              isLub_dirSup := fun {I} u hu ↦
                (isLubFamily_iff_isLUB u _).mpr
                  (Order.isLUB_directedSup _ _) }⟩
  · rintro ⟨h⟩
    let _ : DirectedComplete.{u, u} D := h.toDirectedComplete
    exact orderIsDirectedComplete_of_directedComplete D

/-! ### Sharpness witness for the codomain carrier universe in exponentials -/

/-- The one-point pointed `0`-dcpo `PUnit.{1}` viewed as a predicative universe-tracked pointed
`0`-dcpo in `PredicativeDCPOBot.{0, 0, 0}` (`w = 0`, `u = 0`, `v = 0`). -/
def unitPredDCPO : PredicativeDCPOBot.{0, 0, 0} :=
  (PointedDCPO.of PUnit.{1}).toPredicativeDCPOBot.{0, 0, 0}

/-- The powerset complete lattice `Set (Type 1) : Type 2` viewed as a predicative universe-tracked
pointed `0`-dcpo in `PredicativeDCPOBot.{0, 2, 0}` (`w = 0`, `u' = 2`, `v' = 0`). -/
def largeSetPredDCPO : PredicativeDCPOBot.{0, 2, 0} :=
  (PointedDCPO.of (Set (Type 1))).toPredicativeDCPOBot.{0, 2, 0}

/-- Constant predicative continuous morphism `unitPredDCPO → largeSetPredDCPO` sending the unique
point of `PUnit.{1}` to the singleton `{X} : Set (Type 1)` for `X : Type 1`. -/
private def constSingletonPredHom (X : Type 1) :
    PredContinuousHom unitPredDCPO largeSetPredDCPO :=
  PredContinuousHom.const unitPredDCPO ({X} : Set (Type 1))

private theorem constSingletonPredHom_injective :
    Function.Injective constSingletonPredHom := by
  intro X Y hXY
  have hset : ({X} : Set (Type 1)) = {Y} :=
    congrArg (fun f ↦ f.toFun PUnit.unit) hXY
  have hmem : X ∈ ({X} : Set (Type 1)) := rfl
  rw [hset] at hmem
  exact hmem

/-- Sharpness witness for Section 9.2 Equation `(\dagger)` (`arxiv.tex:2344-2352, 2378-2379`): at
`w = u = v = v' = 0` and `u' = 2`, `PredContinuousHom unitPredDCPO largeSetPredDCPO` is not
`Small.{1}`, showing that the codomain carrier universe `\mathcal{U}'` cannot be omitted from
`max (w + 1) (max v (max v' (max u u')))` when `u' > u`. -/
theorem not_small_predContinuousHom_unprimed :
    ¬ Small.{1} (PredContinuousHom unitPredDCPO largeSetPredDCPO) := by
  intro hSmall
  exact not_small_type.{1, 0}
    (@small_of_injective (Type 1) (PredContinuousHom unitPredDCPO largeSetPredDCPO) hSmall
      constSingletonPredHom constSingletonPredHom_injective)

end Papers.arxiv_1904_09810

end
