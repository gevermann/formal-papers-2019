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

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.Data.Part
public import Papers.arxiv_1904_09810.DomainTheory

/-!
# The Lifting Monad, Its DCPO Structure, and Its Universal Property

This module formalizes partiality via the lifting monad `Part X` (`∑ P : Ω, P → X`), proving
its equality characterization, Kleisli triple laws, `w`-directed completeness with least element,
continuity of Kleisli extensions and functorial lifts, its universal property as the free
subsingleton complete poset with a least element, and the universe-tracked predicative lifting
`SizedLifting.{t, u} X : Type (max (t + 1) u)`.

## Main declarations

* `Papers.arxiv_1904_09810.part_eq_iff_dom_iff_get_eq`,
  `Papers.arxiv_1904_09810.partEqToSigma`, `Papers.arxiv_1904_09810.partEqOfSigma`:
  characterization of equality in `Part X` without transport.
* `Papers.arxiv_1904_09810.kleisliExt`, `Papers.arxiv_1904_09810.kleisliExt_some`,
  `Papers.arxiv_1904_09810.kleisliExt_apply_some`, `Papers.arxiv_1904_09810.kleisliExt_comp`,
  `Papers.arxiv_1904_09810.kleisliExt_some_comp`: Kleisli triple structure on `Part` and
  identification of the induced functor with `Part.map`.
* `Papers.arxiv_1904_09810.prop_eq_subsingleton`,
  `Papers.arxiv_1904_09810.part_eq_subsingleton`: set-level truncation (uniqueness of identity
  proofs) for propositions and `Part X`.
* `Papers.arxiv_1904_09810.part_le_iff_dom_imp_eq`: equivalence between Mathlib's
  `PartialOrder (Part X)` and the partial-element order `l.Dom → l = m`.
* `Papers.arxiv_1904_09810.part_directed_get_eq`, `Papers.arxiv_1904_09810.partDirSup`,
  `Papers.arxiv_1904_09810.isLubFamily_partDirSup`,
  `Papers.arxiv_1904_09810.instDirectedCompletePart`,
  `Papers.arxiv_1904_09810.partPointedDCPO`: `w`-directed completeness of `Part X` via weak
  constancy of the value map on directed families.
* `Papers.arxiv_1904_09810.preservesDirectedLub_kleisliExt`,
  `Papers.arxiv_1904_09810.kleisliExtHom`, `Papers.arxiv_1904_09810.partMapHom`: continuity
  of Kleisli extensions and functorial lifts.
* `Papers.arxiv_1904_09810.IsLubPropFamily`, `Papers.arxiv_1904_09810.SubsingletonComplete`,
  `Papers.arxiv_1904_09810.SubsingletonCompleteBotObj`,
  `Papers.arxiv_1904_09810.SubsingletonCompleteBotHom`,
  `Papers.arxiv_1904_09810.instSubsingletonCompletePart`,
  `Papers.arxiv_1904_09810.partSubsingletonCompleteBotObj`,
  `Papers.arxiv_1904_09810.existsUnique_subsingletonCompleteBotHom`,
  `Papers.arxiv_1904_09810.liftingFreeFunctor`,
  `Papers.arxiv_1904_09810.subsingletonCompleteForgetFunctor`,
  `Papers.arxiv_1904_09810.liftingFreeAdjunction`: subsingleton complete pointed posets and the
  free adjunction exhibiting `Part` as left adjoint to the forgetful functor.
* `Papers.arxiv_1904_09810.SizedLifting`, `Papers.arxiv_1904_09810.SizedLifting.predLe`,
  `Papers.arxiv_1904_09810.SizedLifting.orderIsoPart`,
  `Papers.arxiv_1904_09810.SizedLifting.instDirectedCompleteZero`,
  `Papers.arxiv_1904_09810.sizedLiftingPredDCPO`,
  `Papers.arxiv_1904_09810.sizedLiftingNatPredDCPO`,
  `Papers.arxiv_1904_09810.sizedLiftingKleisliHom`,
  `Papers.arxiv_1904_09810.sizedLiftingMapHom`: universe-tracked lifting
  `SizedLifting.{t, u} X : Type (max (t + 1) u)`, its `HProp.{max (t + 1) u}`-valued order and
  `0`-dcpo structure, and its realization of `L_{U_0}(ℕ) : PredicativeDCPOBot.{0, 1, 1}`.

## Source correspondence

Formalizes Section 4 (`arxiv.tex:735-1048`) and Section 9.1 (`arxiv.tex:2295-2324`) of Tom de Jong,
*The Scott model of PCF in univalent type theory* (`arXiv:1904.09810v4`):

* Definitions 18–21 (`arxiv.tex:757-811`): Mathlib's `Part.none` (`⊥`) and `Part.some`, with
  `Part.Dom` and `Part.get` modeling definedness and value extraction (and `Part.equivOption` for
  the classical equivalence remark).
* Lemma 22 (`arxiv.tex:812`): `Papers.arxiv_1904_09810.part_eq_iff_dom_iff_get_eq`,
  `Papers.arxiv_1904_09810.partEqToSigma`, `Papers.arxiv_1904_09810.partEqOfSigma`.
* Definition 23 (`arxiv.tex:875`) and Theorem 24 (`arxiv.tex:885`):
  `Papers.arxiv_1904_09810.kleisliExt`, `Papers.arxiv_1904_09810.kleisliExt_some`,
  `Papers.arxiv_1904_09810.kleisliExt_apply_some`, `Papers.arxiv_1904_09810.kleisliExt_comp`.
* Theorem 25 (`arxiv.tex:916`): `Papers.arxiv_1904_09810.prop_eq_subsingleton`,
  `Papers.arxiv_1904_09810.part_eq_subsingleton`.
* Theorem 26 (`arxiv.tex:945`): `Papers.arxiv_1904_09810.part_le_iff_dom_imp_eq`,
  `Papers.arxiv_1904_09810.part_directed_get_eq`, `Papers.arxiv_1904_09810.partDirSup`,
  `Papers.arxiv_1904_09810.isLubFamily_partDirSup`,
  `Papers.arxiv_1904_09810.instDirectedCompletePart`, `Papers.arxiv_1904_09810.partPointedDCPO`.
* Theorem 27 (`arxiv.tex:1003`): `Papers.arxiv_1904_09810.preservesDirectedLub_kleisliExt`,
  `Papers.arxiv_1904_09810.kleisliExtHom`.
* Remark 28 (`arxiv.tex:1026`): `Papers.arxiv_1904_09810.kleisliExt_some_comp`,
  `Papers.arxiv_1904_09810.partMapHom`.
* Remark 29 (`arxiv.tex:1035`): `Papers.arxiv_1904_09810.SubsingletonComplete`,
  `Papers.arxiv_1904_09810.SubsingletonCompleteBotObj`,
  `Papers.arxiv_1904_09810.SubsingletonCompleteBotHom`,
  `Papers.arxiv_1904_09810.instSubsingletonCompletePart`,
  `Papers.arxiv_1904_09810.existsUnique_subsingletonCompleteBotHom`,
  `Papers.arxiv_1904_09810.liftingFreeAdjunction`.
* Section 9.1 (`arxiv.tex:2295-2324`): `Papers.arxiv_1904_09810.SizedLifting`,
  `Papers.arxiv_1904_09810.SizedLifting.predLe`,
  `Papers.arxiv_1904_09810.SizedLifting.orderIsoPart`,
  `Papers.arxiv_1904_09810.SizedLifting.kleisliExt`,
  `Papers.arxiv_1904_09810.SizedLifting.instDirectedCompleteZero`,
  `Papers.arxiv_1904_09810.sizedLiftingPredDCPO`,
  `Papers.arxiv_1904_09810.sizedLiftingNatPredDCPO`,
  `Papers.arxiv_1904_09810.sizedLiftingKleisliHom`,
  `Papers.arxiv_1904_09810.sizedLiftingMapHom`.
-/

@[expose] public section

namespace Papers.arxiv_1904_09810

/-! ### Equality characterization for partial elements -/

section EqualityCharacterization

universe u

/-- Characterization of equality in `Part X`: two partial elements are equal if and only if
their definedness predicates are logically equivalent and their values agree under the
equivalence. -/
theorem part_eq_iff_dom_iff_get_eq {X : Type u} {l m : Part X} :
    l = m ↔ ∃ e : l.Dom ↔ m.Dom, ∀ p : m.Dom, l.get (e.mpr p) = m.get p := by
  constructor
  · intro h
    subst h
    exact ⟨Iff.rfl, fun _ ↦ rfl⟩
  · rintro ⟨e, hv⟩
    exact Part.ext' e fun _ p ↦ hv p

/-- Extract the logical equivalence of domains and pointwise agreement of values from an
equality of partial elements. -/
def partEqToSigma {X : Type u} {l m : Part X} (h : l = m) :
    Σ e : PLift (l.Dom ↔ m.Dom), PLift (∀ p : m.Dom, l.get (e.down.mpr p) = m.get p) :=
  ⟨PLift.up (h ▸ Iff.rfl), PLift.up fun p ↦ by subst h; rfl⟩

/-- Construct an equality of partial elements from a logical equivalence of their domains and
pointwise agreement of their values. -/
theorem partEqOfSigma {X : Type u} {l m : Part X}
    (s : Σ e : PLift (l.Dom ↔ m.Dom), PLift (∀ p : m.Dom, l.get (e.down.mpr p) = m.get p)) :
    l = m :=
  part_eq_iff_dom_iff_get_eq.mpr ⟨s.1.down, s.2.down⟩

end EqualityCharacterization

/-! ### The lifting monad (Kleisli triple) -/

section LiftingMonad

universe u v w

/-- The Kleisli extension `f^# : Part X → Part Y` of a map `f : X → Part Y`, given by
`Part.bind`. -/
def kleisliExt {X : Type u} {Y : Type v} (f : X → Part Y) (l : Part X) : Part Y :=
  l.bind f

/-- Unfolding lemma for `kleisliExt`. -/
theorem kleisliExt_def {X : Type u} {Y : Type v} (f : X → Part Y) (l : Part X) :
    kleisliExt f l = l.bind f :=
  rfl

@[simp]
theorem kleisliExt_dom {X : Type u} {Y : Type v} (f : X → Part Y) (l : Part X) :
    (kleisliExt f l).Dom ↔ ∃ p : l.Dom, (f (l.get p)).Dom :=
  Part.bind_dom

@[simp]
theorem kleisliExt_get {X : Type u} {Y : Type v} (f : X → Part Y) (l : Part X)
    (h : (kleisliExt f l).Dom) :
    (kleisliExt f l).get h = (f (l.get h.1)).get h.2 :=
  rfl

/-- Right unit law for the lifting Kleisli triple: `η_X^# = id`. -/
@[simp]
theorem kleisliExt_some {X : Type u} (l : Part X) :
    kleisliExt Part.some l = l :=
  Part.bind_some_right l

/-- Left unit law for the lifting Kleisli triple: `f^# (η_X x) = f x`. -/
@[simp]
theorem kleisliExt_apply_some {X : Type u} {Y : Type v} (f : X → Part Y) (x : X) :
    kleisliExt f (Part.some x) = f x :=
  Part.bind_some x f

/-- Associativity law for the lifting Kleisli triple: `g^# (f^# l) = (g^# ∘ f)^# l`. -/
theorem kleisliExt_comp {X : Type u} {Y : Type v} {Z : Type w}
    (f : X → Part Y) (g : Y → Part Z) (l : Part X) :
    kleisliExt g (kleisliExt f l) = kleisliExt (fun x ↦ kleisliExt g (f x)) l :=
  Part.bind_assoc l f g

/-- The functorial action induced by the Kleisli triple agrees with postcomposition `Part.map`. -/
theorem kleisliExt_some_comp {X : Type u} {Y : Type v} (f : X → Y) (l : Part X) :
    kleisliExt (Part.some ∘ f) l = Part.map f l :=
  Part.bind_some_eq_map f l

end LiftingMonad

/-! ### The lifting as a `w`-dcpo with least element -/

section LiftingDCPO

universe u v w

/-- Any two equality proofs between propositions are equal, verified via the weakly constant
endomap `(P = Q) → (P ↔ Q) → (P = Q)` factoring through `propext`. -/
theorem prop_eq_subsingleton (P Q : Prop) (e₁ e₂ : P = Q) : e₁ = e₂ := by
  have hconst : ∀ a b : P = Q,
      propext (Eq.mp (congrArg (fun R : Prop ↦ P ↔ R) a) Iff.rfl) =
      propext (Eq.mp (congrArg (fun R : Prop ↦ P ↔ R) b) Iff.rfl) :=
    fun _ _ ↦ rfl
  have hid : ∀ {A B : Prop} (p : A = B),
      (propext (Eq.mp (congrArg (fun R : Prop ↦ A ↔ R) (rfl : A = A)) Iff.rfl)).symm.trans
        (propext (Eq.mp (congrArg (fun R : Prop ↦ A ↔ R) p) Iff.rfl)) = p := by
    intro A B p
    cases p
    rfl
  rw [← hid e₁, ← hid e₂, hconst e₁ e₂]

/-- Any two equality proofs between partial elements in `Part X` are equal. -/
theorem part_eq_subsingleton {X : Type u} (l m : Part X) (p q : l = m) : p = q :=
  Subsingleton.elim p q

/-- Mathlib's partial order on `Part X` coincides with the lifting order `l.Dom → l = m`. -/
theorem part_le_iff_dom_imp_eq {X : Type u} {l m : Part X} :
    l ≤ m ↔ (l.Dom → l = m) := by
  constructor
  · intro hle hl
    have hmem : l.get hl ∈ m := hle (l.get hl) (Part.get_mem hl)
    have hm : m.Dom := Part.dom_iff_mem.mpr ⟨l.get hl, hmem⟩
    exact Part.ext' ⟨fun _ ↦ hm, fun _ ↦ hl⟩ fun _ _ ↦ (Part.get_eq_of_mem hmem _).symm
  · intro himp x hx
    have hl : l.Dom := Part.dom_iff_mem.mpr ⟨x, hx⟩
    exact himp hl ▸ hx

/-- Weak constancy of the value map on a directed family in `Part X`: any two defined elements
of a directed family agree in value. -/
theorem part_directed_get_eq {X : Type u} {I : Type w} {u : I → Part X}
    (hu : IsDirectedFamily u) {i₀ i₁ : I} (d₀ : (u i₀).Dom) (d₁ : (u i₁).Dom) :
    (u i₀).get d₀ = (u i₁).get d₁ := by
  obtain ⟨k, hik₀, hik₁⟩ := hu.2 i₀ i₁
  have heq₀ : u i₀ = u k := part_le_iff_dom_imp_eq.mp hik₀ d₀
  have heq₁ : u i₁ = u k := part_le_iff_dom_imp_eq.mp hik₁ d₁
  have hmem₀ : (u i₀).get d₀ ∈ u k := heq₀ ▸ Part.get_mem d₀
  have hmem₁ : (u i₁).get d₁ ∈ u k := heq₁ ▸ Part.get_mem d₁
  exact Part.mem_unique hmem₀ hmem₁

/-- The directed supremum of a `Type w`-indexed directed family `u : I → Part X`. Its domain is
`∃ i : I, (u i).Dom`, and its value factors the weakly constant map `(i, d) ↦ (u i).get d`
through anonymous existence. -/
noncomputable def partDirSup {X : Type u} {I : Type w} (u : I → Part X)
    (hu : IsDirectedFamily u) : Part X where
  Dom := ∃ i : I, (u i).Dom
  get h :=
    let _ := hu
    (u h.choose).get h.choose_spec

@[simp]
theorem partDirSup_dom {X : Type u} {I : Type w} (u : I → Part X) (hu : IsDirectedFamily u) :
    (partDirSup u hu).Dom ↔ ∃ i : I, (u i).Dom :=
  Iff.rfl

theorem partDirSup_get {X : Type u} {I : Type w} (u : I → Part X) (hu : IsDirectedFamily u)
    (i : I) (d : (u i).Dom) (h : (partDirSup u hu).Dom) :
    (partDirSup u hu).get h = (u i).get d :=
  part_directed_get_eq hu h.choose_spec d

/-- `partDirSup u hu` is the least upper bound of the directed family `u : I → Part X`. -/
theorem isLubFamily_partDirSup {X : Type u} {I : Type w} (u : I → Part X)
    (hu : IsDirectedFamily u) : IsLubFamily u (partDirSup u hu) := by
  refine ⟨fun i ↦ part_le_iff_dom_imp_eq.mpr fun hi ↦ ?_, fun y hy ↦ ?_⟩
  · refine Part.ext' ⟨fun _ ↦ ⟨i, hi⟩, fun _ ↦ hi⟩ fun _ hsup ↦ ?_
    exact (partDirSup_get u hu i hi hsup).symm
  · refine part_le_iff_dom_imp_eq.mpr fun hsup ↦ ?_
    obtain ⟨i, hi⟩ := hsup
    have hui_y : u i = y := part_le_iff_dom_imp_eq.mp (hy i) hi
    have hui_sup : u i = partDirSup u hu :=
      Part.ext' ⟨fun _ ↦ ⟨i, hi⟩, fun _ ↦ hi⟩ fun _ hs ↦
        (partDirSup_get u hu i hi hs).symm
    exact hui_sup.symm.trans hui_y

/-- `Part X` is a `w`-directed complete poset for every index universe `w`. -/
noncomputable instance instDirectedCompletePart {X : Type u} :
    DirectedComplete.{w, u} (Part X) where
  toPartialOrder := Part.instPartialOrder
  dirSup u hu := partDirSup u hu
  isLub_dirSup u hu := isLubFamily_partDirSup u hu

/-- The lifting `Part X` bundled as a pointed `w`-dcpo. -/
noncomputable def partPointedDCPO (X : Type u) : PointedDCPO.{w, u} :=
  PointedDCPO.of (Part X)

/-- Every Kleisli extension `kleisliExt f : Part X → Part Y` is monotone. -/
theorem monotone_kleisliExt {X : Type u} {Y : Type v} (f : X → Part Y) :
    Monotone (kleisliExt f) := by
  intro l m hlm
  refine part_le_iff_dom_imp_eq.mpr fun hdom ↦ ?_
  have hl : l.Dom := hdom.1
  have heq : l = m := part_le_iff_dom_imp_eq.mp hlm hl
  exact congrArg (kleisliExt f) heq

/-- Every Kleisli extension `kleisliExt f : Part X → Part Y` preserves `Type w`-indexed
directed least upper bounds. -/
theorem preservesDirectedLub_kleisliExt {X : Type u} {Y : Type v} (f : X → Part Y) :
    PreservesDirectedLub.{w} (kleisliExt f) := by
  intro I u hu v hv
  refine ⟨fun i ↦ monotone_kleisliExt f (hv.1 i), fun l hl ↦ ?_⟩
  refine part_le_iff_dom_imp_eq.mpr fun hq ↦ ?_
  have hp : v.Dom := hq.1
  have hv_eq : v = partDirSup u hu := hv.unique (isLubFamily_partDirSup u hu)
  have hsup_dom : (partDirSup u hu).Dom := hv_eq ▸ hp
  obtain ⟨i, di⟩ := hsup_dom
  have hui_v : u i = v := part_le_iff_dom_imp_eq.mp (hv.1 i) di
  have hfi_dom : (kleisliExt f (u i)).Dom := hui_v.symm ▸ hq
  have hfi_l : kleisliExt f (u i) = l := part_le_iff_dom_imp_eq.mp (hl i) hfi_dom
  exact (congrArg (kleisliExt f) hui_v).symm.trans hfi_l

/-- The Kleisli extension `f^# : Part X → Part Y` as a continuous `w`-dcpo morphism. -/
noncomputable def kleisliExtHom {X : Type u} {Y : Type v} (f : X → Part Y) :
    DCPOHom.{w} (Part X) (Part Y) :=
  DCPOHom.mkOfPreservesLub (kleisliExt f) (preservesDirectedLub_kleisliExt f)

@[simp]
theorem kleisliExtHom_apply {X : Type u} {Y : Type v} (f : X → Part Y) (l : Part X) :
    (kleisliExtHom.{u, v, w} f) l = kleisliExt f l :=
  rfl

/-- The lifting functor action `Part.map f : Part X → Part Y` as a continuous `w`-dcpo
morphism. -/
noncomputable def partMapHom {X : Type u} {Y : Type v} (f : X → Y) :
    DCPOHom.{w} (Part X) (Part Y) :=
  DCPOHom.mkOfPreservesLub (Part.map f) <| by
    have hfun : Part.map f = kleisliExt (Part.some ∘ f) :=
      funext fun l ↦ (kleisliExt_some_comp f l).symm
    rw [hfun]
    exact preservesDirectedLub_kleisliExt (Part.some ∘ f)

@[simp]
theorem partMapHom_apply {X : Type u} {Y : Type v} (f : X → Y) (l : Part X) :
    (partMapHom.{u, v, w} f) l = Part.map f l :=
  rfl

end LiftingDCPO

/-! ### The lifting as the free subsingleton complete pointed poset -/

section SubsingletonCompleteness

universe u

/-- `x : D` is the least upper bound of a proposition-indexed family `u : P → D`. -/
def IsLubPropFamily {D : Type u} [PartialOrder D] {P : Prop} (u : P → D) (x : D) : Prop :=
  (∀ p : P, u p ≤ x) ∧ ∀ y : D, (∀ p : P, u p ≤ y) → x ≤ y

/-- Unfolding lemma for `IsLubPropFamily`. -/
theorem isLubPropFamily_def {D : Type u} [PartialOrder D] {P : Prop} (u : P → D) (x : D) :
    IsLubPropFamily u x ↔ (∀ p : P, u p ≤ x) ∧ ∀ y : D, (∀ p : P, u p ≤ y) → x ≤ y :=
  Iff.rfl

/-- Least upper bounds of a proposition-indexed family are unique. -/
theorem IsLubPropFamily.unique {D : Type u} [PartialOrder D] {P : Prop} {u : P → D} {x y : D}
    (hx : IsLubPropFamily u x) (hy : IsLubPropFamily u y) : x = y :=
  le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)

/-- A partially ordered type `D` is subsingleton complete if every proposition-indexed family
`u : P → D` has a least upper bound. -/
class SubsingletonComplete (D : Type u) extends PartialOrder D where
  /-- The least upper bound of a proposition-indexed family. -/
  propSup : ∀ (P : Prop), (P → D) → D
  /-- `propSup P u` is the least upper bound of `u`. -/
  isLub_propSup : ∀ (P : Prop) (u : P → D), IsLubPropFamily u (propSup P u)

section SubsingletonCompleteAPI

variable {D : Type u} [SubsingletonComplete D]

/-- Each element of a proposition-indexed family lies below its supremum. -/
theorem le_propSup (P : Prop) (u : P → D) (p : P) : u p ≤ SubsingletonComplete.propSup P u :=
  (SubsingletonComplete.isLub_propSup P u).1 p

/-- The supremum of a proposition-indexed family lies below any upper bound. -/
theorem propSup_le {P : Prop} {u : P → D} {y : D} (hy : ∀ p : P, u p ≤ y) :
    SubsingletonComplete.propSup P u ≤ y :=
  (SubsingletonComplete.isLub_propSup P u).2 y hy

/-- The supremum of a proposition-indexed family agrees with any least upper bound. -/
theorem propSup_eq_of_isLub {P : Prop} {u : P → D} {x : D} (hx : IsLubPropFamily u x) :
    SubsingletonComplete.propSup P u = x :=
  (SubsingletonComplete.isLub_propSup P u).unique hx

/-- The supremum of a `True`-indexed family equals its value at `trivial`. -/
@[simp]
theorem propSup_true (u : True → D) : SubsingletonComplete.propSup True u = u trivial :=
  le_antisymm (propSup_le fun _ ↦ le_rfl) (le_propSup True u trivial)

/-- In a pointed subsingleton complete poset, the supremum of a family indexed by a negated
proposition `¬ P` is `⊥`. -/
theorem propSup_of_not [OrderBot D] {P : Prop} (hP : ¬ P) (u : P → D) :
    SubsingletonComplete.propSup P u = ⊥ :=
  le_antisymm (propSup_le fun p ↦ (hP p).elim) bot_le

/-- The supremum of an inhabited proposition-indexed family equals its value at any witness. -/
theorem propSup_eq_of_proof {P : Prop} (u : P → D) (p : P) :
    SubsingletonComplete.propSup P u = u p :=
  le_antisymm (propSup_le fun _ ↦ le_rfl) (le_propSup P u p)

end SubsingletonCompleteAPI

/-- `Part X` is a subsingleton complete poset: the supremum of `u : P → Part X` is given
constructively by `⟨∃ p : P, (u p).Dom, fun ⟨p, d⟩ ↦ (u p).get d⟩`. -/
instance instSubsingletonCompletePart (X : Type u) : SubsingletonComplete (Part X) where
  toPartialOrder := Part.instPartialOrder
  propSup P u := Part.assert P u
  isLub_propSup P u := by
    refine ⟨fun p ↦ part_le_iff_dom_imp_eq.mpr fun hup ↦ ?_, fun y hy ↦ ?_⟩
    · refine Part.ext' ⟨fun _ ↦ ⟨p, hup⟩, fun _ ↦ hup⟩ fun _ _ ↦ rfl
    · refine part_le_iff_dom_imp_eq.mpr fun hsup ↦ ?_
      have hp : P := hsup.1
      have hup : (u hp).Dom := hsup.2
      have huy : u hp = y := part_le_iff_dom_imp_eq.mp (hy hp) hup
      have hasrt : Part.assert P u = u hp := Part.assert_pos hp
      exact hasrt.trans huy

/-- Every partial element `l : Part X` is the proposition-indexed supremum of `Part.some ∘ l.get`
indexed by `l.Dom`. -/
theorem part_eq_propSup_some {X : Type u} (l : Part X) :
    l = SubsingletonComplete.propSup l.Dom (fun p ↦ Part.some (l.get p)) := by
  refine Part.ext' ⟨fun h ↦ ⟨h, trivial⟩, fun h ↦ h.1⟩ fun _ _ ↦ rfl

/-- Objects of the category `Ω-complete_⊥` of subsingleton complete posets with a least
element. -/
structure SubsingletonCompleteBotObj : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  /-- Subsingleton completeness structure (including `PartialOrder`). -/
  subsingletonComplete : SubsingletonComplete carrier
  /-- Least element structure on the carrier. -/
  orderBot : OrderBot carrier

namespace SubsingletonCompleteBotObj

instance instCoeSort : CoeSort SubsingletonCompleteBotObj.{u} (Type u) :=
  ⟨SubsingletonCompleteBotObj.carrier⟩

instance instSubsingletonComplete (D : SubsingletonCompleteBotObj.{u}) :
    SubsingletonComplete D :=
  D.subsingletonComplete

instance instOrderBot (D : SubsingletonCompleteBotObj.{u}) : OrderBot D :=
  D.orderBot

/-- Bundle a type equipped with `SubsingletonComplete` and `OrderBot` into a
`SubsingletonCompleteBotObj`. -/
def of (D : Type u) [SubsingletonComplete D] [OrderBot D] : SubsingletonCompleteBotObj.{u} where
  carrier := D
  subsingletonComplete := inferInstance
  orderBot := inferInstance

end SubsingletonCompleteBotObj

/-- Morphisms in `Ω-complete_⊥`: monotone maps between subsingleton complete pointed posets
that preserve proposition-indexed suprema. -/
structure SubsingletonCompleteBotHom (D E : SubsingletonCompleteBotObj.{u}) : Type u where
  /-- The underlying function between carriers. -/
  toFun : D → E
  /-- Monotonicity with respect to the partial orders. -/
  monotone' : Monotone toFun
  /-- Preservation of proposition-indexed suprema. -/
  map_propSup' : ∀ (P : Prop) (u : P → D),
    toFun (SubsingletonComplete.propSup P u) = SubsingletonComplete.propSup P (toFun ∘ u)

namespace SubsingletonCompleteBotHom

instance instFunLike (D E : SubsingletonCompleteBotObj.{u}) :
    FunLike (SubsingletonCompleteBotHom D E) D E where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr 1

instance instOrderHomClass (D E : SubsingletonCompleteBotObj.{u}) :
    OrderHomClass (SubsingletonCompleteBotHom D E) D E where
  map_rel f _ _ h := f.monotone' h

@[ext]
theorem ext {D E : SubsingletonCompleteBotObj.{u}} {f g : SubsingletonCompleteBotHom D E}
    (h : ∀ x : D, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Monotonicity of a morphism in `Ω-complete_⊥`. -/
protected theorem monotone {D E : SubsingletonCompleteBotObj.{u}}
    (f : SubsingletonCompleteBotHom D E) : Monotone f :=
  f.monotone'

/-- A morphism in `Ω-complete_⊥` preserves proposition-indexed suprema. -/
theorem map_propSup {D E : SubsingletonCompleteBotObj.{u}}
    (f : SubsingletonCompleteBotHom D E) (P : Prop) (u : P → D) :
    f (SubsingletonComplete.propSup P u) = SubsingletonComplete.propSup P (fun p ↦ f (u p)) :=
  f.map_propSup' P u

/-- Every morphism in `Ω-complete_⊥` preserves the least element `⊥` (as the empty
`False`-indexed supremum). -/
@[simp]
theorem map_bot {D E : SubsingletonCompleteBotObj.{u}}
    (f : SubsingletonCompleteBotHom D E) : f ⊥ = ⊥ := by
  rw [← propSup_of_not (D := D) not_false False.elim, f.map_propSup,
    propSup_of_not (D := E) not_false]

/-- The identity morphism in `Ω-complete_⊥`. -/
def id (D : SubsingletonCompleteBotObj.{u}) : SubsingletonCompleteBotHom D D where
  toFun x := x
  monotone' := monotone_id
  map_propSup' _ _ := rfl

@[simp]
theorem id_apply (D : SubsingletonCompleteBotObj.{u}) (x : D) : id D x = x :=
  rfl

/-- Composition of morphisms in `Ω-complete_⊥`. -/
def comp {D E F : SubsingletonCompleteBotObj.{u}}
    (g : SubsingletonCompleteBotHom E F) (f : SubsingletonCompleteBotHom D E) :
    SubsingletonCompleteBotHom D F where
  toFun x := g (f x)
  monotone' := g.monotone.comp f.monotone
  map_propSup' P u := by
    change g (f (SubsingletonComplete.propSup P u)) =
      SubsingletonComplete.propSup P (fun p ↦ g (f (u p)))
    rw [f.map_propSup, g.map_propSup]

@[simp]
theorem comp_apply {D E F : SubsingletonCompleteBotObj.{u}}
    (g : SubsingletonCompleteBotHom E F) (f : SubsingletonCompleteBotHom D E) (x : D) :
    comp g f x = g (f x) :=
  rfl

end SubsingletonCompleteBotHom

/-- Category structure on `Ω-complete_⊥`. -/
instance instCategorySubsingletonCompleteBotObj :
    CategoryTheory.Category.{u, u + 1} SubsingletonCompleteBotObj.{u} where
  Hom D E := SubsingletonCompleteBotHom D E
  id D := SubsingletonCompleteBotHom.id D
  comp f g := SubsingletonCompleteBotHom.comp g f
  id_comp _ := SubsingletonCompleteBotHom.ext fun _ ↦ rfl
  comp_id _ := SubsingletonCompleteBotHom.ext fun _ ↦ rfl
  assoc _ _ _ := SubsingletonCompleteBotHom.ext fun _ ↦ rfl

/-- The lifting `Part X` bundled as an object of `Ω-complete_⊥`. -/
def partSubsingletonCompleteBotObj (X : Type u) : SubsingletonCompleteBotObj.{u} :=
  SubsingletonCompleteBotObj.of (Part X)

/-- Free extension `f̃ : Part X → D` of a map `f : X → D` into a subsingleton complete pointed
poset `D`, sending `l` to `⨆_{p : l.Dom} f (l.get p)`. -/
def liftFreeHom {X : Type u} {D : SubsingletonCompleteBotObj.{u}} (f : X → D) :
    SubsingletonCompleteBotHom (partSubsingletonCompleteBotObj X) D where
  toFun l := SubsingletonComplete.propSup l.Dom (fun p ↦ f (l.get p))
  monotone' l m hlm :=
    propSup_le fun hl ↦ by
      have heq : l = m := part_le_iff_dom_imp_eq.mp hlm hl
      have hm : m.Dom := heq ▸ hl
      have hget : l.get hl = m.get hm := by cases heq; rfl
      rw [hget]
      exact le_propSup m.Dom (fun p ↦ f (m.get p)) hm
  map_propSup' P u := by
    apply le_antisymm
    · refine propSup_le fun h ↦ ?_
      have hp : P := h.1
      have hup : (u hp).Dom := h.2
      exact (le_propSup (u hp).Dom (fun q ↦ f ((u hp).get q)) hup).trans
        (le_propSup P
          (fun p ↦ SubsingletonComplete.propSup (u p).Dom (fun q ↦ f ((u p).get q)))
          hp)
    · refine propSup_le fun p ↦ propSup_le fun hup ↦ ?_
      exact le_propSup (∃ q : P, (u q).Dom)
        (fun h ↦ f ((Part.assert P u).get h)) ⟨p, hup⟩

theorem liftFreeHom_apply {X : Type u} {D : SubsingletonCompleteBotObj.{u}}
    (f : X → D) (l : Part X) :
    liftFreeHom f l = SubsingletonComplete.propSup l.Dom (fun p ↦ f (l.get p)) :=
  rfl

@[simp]
theorem liftFreeHom_some {X : Type u} {D : SubsingletonCompleteBotObj.{u}}
    (f : X → D) (x : X) :
    liftFreeHom f (Part.some x) = f x :=
  propSup_true fun _ ↦ f x

/-- Universal property of the lifting: for every function `f : X → D` into a subsingleton
complete pointed poset `D`, there is a unique morphism `g : Part X → D` in `Ω-complete_⊥`
satisfying `g (Part.some x) = f x` for all `x : X`. -/
theorem existsUnique_subsingletonCompleteBotHom {X : Type u}
    {D : SubsingletonCompleteBotObj.{u}} (f : X → D) :
    ∃! g : SubsingletonCompleteBotHom (partSubsingletonCompleteBotObj X) D,
      ∀ x : X, g (Part.some x) = f x := by
  refine ⟨liftFreeHom f, fun x ↦ liftFreeHom_some f x, fun g hg ↦ ?_⟩
  refine SubsingletonCompleteBotHom.ext fun l ↦ ?_
  calc
    g l = g (SubsingletonComplete.propSup l.Dom (fun p ↦ Part.some (l.get p))) :=
      congrArg g (part_eq_propSup_some l)
    _ = SubsingletonComplete.propSup l.Dom (fun p ↦ g (Part.some (l.get p))) :=
      g.map_propSup l.Dom (fun p ↦ Part.some (l.get p))
    _ = SubsingletonComplete.propSup l.Dom (fun p ↦ f (l.get p)) := by
      congr 1
      funext p
      exact hg (l.get p)
    _ = liftFreeHom f l := rfl

/-- The lifting functor `Part.map` as a morphism in `Ω-complete_⊥`. -/
def partMapSubsingletonCompleteHom {X Y : Type u} (f : X → Y) :
    SubsingletonCompleteBotHom (partSubsingletonCompleteBotObj X)
      (partSubsingletonCompleteBotObj Y) where
  toFun := Part.map f
  monotone' _ _ hlm :=
    part_le_iff_dom_imp_eq.mpr fun hl ↦
      congrArg (Part.map f) (part_le_iff_dom_imp_eq.mp hlm hl)
  map_propSup' _ _ :=
    Part.ext' Iff.rfl fun _ _ ↦ rfl

@[simp]
theorem partMapSubsingletonCompleteHom_apply {X Y : Type u} (f : X → Y) (l : Part X) :
    partMapSubsingletonCompleteHom f l = Part.map f l :=
  rfl

/-- The free lifting functor from `Type u` to `Ω-complete_⊥`. -/
def liftingFreeFunctor : CategoryTheory.Functor (Type u) SubsingletonCompleteBotObj.{u} where
  obj X := partSubsingletonCompleteBotObj X
  map f := partMapSubsingletonCompleteHom (fun x ↦ f x)
  map_id _ := SubsingletonCompleteBotHom.ext fun _ ↦ Part.ext' Iff.rfl fun _ _ ↦ rfl
  map_comp _ _ := SubsingletonCompleteBotHom.ext fun _ ↦ Part.ext' Iff.rfl fun _ _ ↦ rfl

/-- The forgetful functor from `Ω-complete_⊥` to `Type u`. -/
def subsingletonCompleteForgetFunctor :
    CategoryTheory.Functor SubsingletonCompleteBotObj.{u} (Type u) where
  obj D := D.carrier
  map {D E} (f : SubsingletonCompleteBotHom D E) := TypeCat.ofHom (fun x ↦ f x)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The lifting functor is left adjoint to the forgetful functor from subsingleton complete
pointed posets to types. -/
def liftingFreeAdjunction :
    liftingFreeFunctor.{u} ⊣ subsingletonCompleteForgetFunctor.{u} :=
  CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun X D ↦
        { toFun := fun (g : SubsingletonCompleteBotHom (partSubsingletonCompleteBotObj X) D) ↦
            TypeCat.ofHom (fun x : X ↦ g (Part.some x))
          invFun := fun (f : X ⟶ D.carrier) ↦
            liftFreeHom (fun x : X ↦ f x)
          left_inv := fun (g : SubsingletonCompleteBotHom (partSubsingletonCompleteBotObj X) D) ↦
            SubsingletonCompleteBotHom.ext fun (l : Part X) ↦ by
              calc
                liftFreeHom (fun x : X ↦ g (Part.some x)) l
                    = SubsingletonComplete.propSup l.Dom (fun p ↦ g (Part.some (l.get p))) := rfl
                _ = g (SubsingletonComplete.propSup l.Dom (fun p ↦ Part.some (l.get p))) :=
                    (g.map_propSup l.Dom (fun p ↦ Part.some (l.get p))).symm
                _ = g l := congrArg g (part_eq_propSup_some l).symm
          right_inv := fun (f : X ⟶ D.carrier) ↦ by
            change TypeCat.ofHom (fun x : X ↦ liftFreeHom (fun y : X ↦ f y) (Part.some x)) = f
            have hext : (fun x : X ↦ liftFreeHom (fun y : X ↦ f y) (Part.some x)) =
                fun x : X ↦ f x := by
              funext x
              exact liftFreeHom_some (fun y : X ↦ f y) x
            rw [hext]
            rfl }
      homEquiv_naturality_left_symm := fun {X' X D} (f : X' ⟶ X) (g : X ⟶ D.carrier) ↦
        SubsingletonCompleteBotHom.ext fun (l : Part X') ↦ rfl
      homEquiv_naturality_right := fun {X D D'} _ _ ↦ rfl }

end SubsingletonCompleteness

/-! ### Universe-tracked predicative lifting -/

/-- The universe-tracked lifting `L_t(X)` of a type `X : Type u` using `t`-tracked propositions,
living in `Type (max (t + 1) u)` matching the predicative universe formula `T^+ ⊔ U`. Because
Lean 4 provides propositional extensionality (`propext`) on `Prop : Type 0` rather than univalence
on `Type t`, `dom : ULift.{t + 1, 0} Prop` models `Ω_T : T^+` while retaining `propext` for the
Kleisli monad equations; directed suprema are restricted to index universe `0` (`Type 0`) below to
match the predicative `U_0`-dcpo bound of Section 9.1. -/
structure SizedLifting.{t, u} (X : Type u) : Type (max (t + 1) u) where
  /-- The universe-tracked definedness proposition. -/
  dom : ULift.{t + 1, 0} Prop
  /-- The value function on witnesses of definedness. -/
  value : dom.down → X

namespace SizedLifting

section Basic

universe t u v w

/-- Extensionality for `SizedLifting`: two elements are equal iff their domains are logically
equivalent and their value functions agree. -/
theorem ext {X : Type u} {l m : SizedLifting.{t, u} X}
    (hdom : l.dom.down ↔ m.dom.down)
    (hval : ∀ (p : l.dom.down) (q : m.dom.down), l.value p = m.value q) : l = m := by
  cases l with
  | mk dl vl =>
    cases m with
    | mk dm vm =>
      cases dl with
      | up pl =>
        cases dm with
        | up pm =>
          have hp : pl = pm := propext hdom
          subst hp
          congr 1
          funext p
          exact hval p p

/-- The least element `⊥` of `SizedLifting.{t, u} X`. -/
def bot {X : Type u} : SizedLifting.{t, u} X where
  dom := ULift.up False
  value := False.elim

/-- The unit embedding `η_X : X → SizedLifting.{t, u} X`. -/
def eta {X : Type u} (x : X) : SizedLifting.{t, u} X where
  dom := ULift.up True
  value _ := x

@[simp]
theorem eta_dom {X : Type u} (x : X) : (eta.{t, u} x).dom.down ↔ True :=
  Iff.rfl

@[simp]
theorem eta_value {X : Type u} (x : X) (h : (eta.{t, u} x).dom.down) :
    (eta.{t, u} x).value h = x :=
  rfl

/-- Kleisli extension across universe levels for `SizedLifting`. -/
def kleisliExt {X : Type u} {Y : Type v} (f : X → SizedLifting.{t, v} Y)
    (l : SizedLifting.{t, u} X) : SizedLifting.{t, v} Y where
  dom := ULift.up (∃ p : l.dom.down, (f (l.value p)).dom.down)
  value h := (f (l.value h.1)).value h.2

@[simp]
theorem kleisliExt_dom {X : Type u} {Y : Type v} (f : X → SizedLifting.{t, v} Y)
    (l : SizedLifting.{t, u} X) :
    (kleisliExt f l).dom.down ↔ ∃ p : l.dom.down, (f (l.value p)).dom.down :=
  Iff.rfl

@[simp]
theorem kleisliExt_value {X : Type u} {Y : Type v} (f : X → SizedLifting.{t, v} Y)
    (l : SizedLifting.{t, u} X) (h : (kleisliExt f l).dom.down) :
    (kleisliExt f l).value h = (f (l.value h.1)).value h.2 :=
  rfl

/-- Right unit law for `SizedLifting.kleisliExt`. -/
@[simp]
theorem kleisliExt_eta {X : Type u} (l : SizedLifting.{t, u} X) :
    kleisliExt eta l = l :=
  ext ⟨fun h ↦ h.1, fun h ↦ ⟨h, trivial⟩⟩ fun _ _ ↦ rfl

/-- Left unit law for `SizedLifting.kleisliExt`. -/
@[simp]
theorem kleisliExt_apply_eta {X : Type u} {Y : Type v}
    (f : X → SizedLifting.{t, v} Y) (x : X) :
    kleisliExt f (eta x) = f x :=
  ext ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩ fun _ _ ↦ rfl

/-- Associativity law for `SizedLifting.kleisliExt`. -/
theorem kleisliExt_comp {X : Type u} {Y : Type v} {Z : Type w}
    (f : X → SizedLifting.{t, v} Y) (g : Y → SizedLifting.{t, w} Z)
    (l : SizedLifting.{t, u} X) :
    kleisliExt g (kleisliExt f l) = kleisliExt (fun x ↦ kleisliExt g (f x)) l :=
  ext
    ⟨fun ⟨⟨p, q⟩, r⟩ ↦ ⟨p, q, r⟩, fun ⟨p, q, r⟩ ↦ ⟨⟨p, q⟩, r⟩⟩
    fun _ _ ↦ rfl

/-- Iterated application of `SizedLifting.{t}` does not raise the universe level further:
`SizedLifting.{t, max (t + 1) u} (SizedLifting.{t, u} X)` still lives in
`Type (max (t + 1) u)`. -/
def join {X : Type u} :
    SizedLifting.{t, max (t + 1) u} (SizedLifting.{t, u} X) → SizedLifting.{t, u} X :=
  kleisliExt id

/-- Conversion from `SizedLifting.{t, u} X` to `Part X`. -/
def toPart {X : Type u} (l : SizedLifting.{t, u} X) : Part X where
  Dom := l.dom.down
  get := l.value

/-- Conversion from `Part X` to `SizedLifting.{t, u} X`. -/
def ofPart {X : Type u} (l : Part X) : SizedLifting.{t, u} X where
  dom := ULift.up l.Dom
  value := l.get

@[simp]
theorem toPart_ofPart {X : Type u} (l : Part X) :
    toPart (ofPart.{t, u} l) = l :=
  rfl

@[simp]
theorem ofPart_toPart {X : Type u} (l : SizedLifting.{t, u} X) :
    ofPart (toPart l) = l :=
  ext Iff.rfl fun _ _ ↦ rfl

@[simp]
theorem toPart_eta {X : Type u} (x : X) : toPart (eta.{t, u} x) = Part.some x :=
  rfl

@[simp]
theorem toPart_kleisliExt {X : Type u} {Y : Type v} (f : X → SizedLifting.{t, v} Y)
    (l : SizedLifting.{t, u} X) :
    toPart (kleisliExt f l) =
      Papers.arxiv_1904_09810.kleisliExt (fun x ↦ toPart (f x)) (toPart l) :=
  rfl

/-- Partial order on `SizedLifting.{t, u} X`: `l ≤ m ↔ (l.dom.down → l = m)`. -/
instance instPartialOrder {X : Type u} : PartialOrder (SizedLifting.{t, u} X) where
  le l m := l.dom.down → l = m
  le_refl _ _ := rfl
  le_trans l m n hlm hmn hl := by
    have heq := hlm hl
    exact heq.trans (hmn (heq ▸ hl))
  le_antisymm l m hlm hml :=
    ext
      ⟨fun hl ↦ hlm hl ▸ hl, fun hm ↦ hml hm ▸ hm⟩
      fun hl _ ↦ by
        have heq := hlm hl
        cases heq
        rfl

/-- Unfolding lemma for the partial order on `SizedLifting`. -/
theorem le_def {X : Type u} {l m : SizedLifting.{t, u} X} :
    l ≤ m ↔ (l.dom.down → l = m) :=
  Iff.rfl

/-- Definedness of `l : SizedLifting.{t, u} X` viewed as a `t`-small proposition in `HProp.{t}`. -/
def isDefinedHProp {X : Type u} (l : SizedLifting.{t, u} X) : HProp.{t} :=
  HProp.ofProp.{t} l.dom.down

/-- Universe-tracked partial order `l ⊑ m := isdefined(l) → PathEq l m` on `SizedLifting.{t, u} X`,
taking values directly in `HProp.{max (t + 1) u}` (`HProp.{1}` for `SizedLifting.{0, 0} ℕ`) because
identity witnesses `PathEq l m` on `SizedLifting.{t, u} X` live in `Type (max (t + 1) u)`. -/
def predLe {X : Type u} (l m : SizedLifting.{t, u} X) : HProp.{max (t + 1) u} :=
  HProp.imp (isDefinedHProp l).val (HProp.idEq l m)

/-- Convert a witness of `(predLe l m).val` to `l ≤ m`. -/
theorem le_of_predLe {X : Type u} {l m : SizedLifting.{t, u} X} (h : (predLe l m).val) : l ≤ m :=
  fun hl ↦ (h (ULift.up (PLift.up hl))).to_eq

/-- Lift `l ≤ m` to a witness of `(predLe l m).val`. -/
def predLe_of_le {X : Type u} {l m : SizedLifting.{t, u} X} (h : l ≤ m) : (predLe l m).val :=
  fun hl ↦ PathEq.of_eq (h hl.down.down)

/-- Equivalence between nonemptiness of `(predLe l m).val` and `l ≤ m`. -/
theorem nonempty_predLe_iff {X : Type u} {l m : SizedLifting.{t, u} X} :
    Nonempty (predLe l m).val ↔ l ≤ m :=
  ⟨fun ⟨h⟩ ↦ le_of_predLe h, fun h ↦ ⟨predLe_of_le h⟩⟩

/-- Least element instance on `SizedLifting.{t, u} X`. -/
instance instOrderBot {X : Type u} : OrderBot (SizedLifting.{t, u} X) where
  bot := bot
  bot_le _ h := h.elim

@[simp]
theorem bot_eq_bot {X : Type u} : (bot : SizedLifting.{t, u} X) = ⊥ :=
  rfl

@[simp]
theorem bot_dom {X : Type u} : (⊥ : SizedLifting.{t, u} X).dom.down ↔ False :=
  Iff.rfl

@[simp]
theorem toPart_bot {X : Type u} : toPart (⊥ : SizedLifting.{t, u} X) = Part.none :=
  rfl

/-- Canonical order isomorphism `SizedLifting.{t, u} X ≃o Part X`. -/
def orderIsoPart {X : Type u} : SizedLifting.{t, u} X ≃o Part X where
  toFun := toPart
  invFun := ofPart
  left_inv := ofPart_toPart
  right_inv := toPart_ofPart
  map_rel_iff' {l m} := by
    constructor
    · intro h hl
      have heq : toPart l = toPart m := part_le_iff_dom_imp_eq.mp h hl
      calc
        l = ofPart (toPart l) := (ofPart_toPart l).symm
        _ = ofPart (toPart m) := congrArg ofPart heq
        _ = m := ofPart_toPart m
    · intro h
      refine part_le_iff_dom_imp_eq.mpr fun hl ↦ congrArg toPart (h hl)

@[simp]
theorem orderIsoPart_apply {X : Type u} (l : SizedLifting.{t, u} X) :
    orderIsoPart l = toPart l :=
  rfl

@[simp]
theorem orderIsoPart_symm_apply {X : Type u} (l : Part X) :
    orderIsoPart.symm l = ofPart.{t, u} l :=
  rfl

/-- Directed supremum of a `Type 0`-indexed directed family `u : I → SizedLifting.{t, u} X`,
matching Section 9.1 (`V = U_0`). -/
noncomputable def dirSupZero {X : Type u} {I : Type 0} (u : I → SizedLifting.{t, u} X)
    (hu : IsDirectedFamily u) : SizedLifting.{t, u} X where
  dom := ULift.up (∃ i : I, (u i).dom.down)
  value h :=
    let _ := hu
    (u h.choose).value h.choose_spec

@[simp]
theorem toPart_dirSupZero {X : Type u} {I : Type 0} (u : I → SizedLifting.{t, u} X)
    (hu : IsDirectedFamily u) :
    toPart (dirSupZero u hu) =
      partDirSup (toPart ∘ u) (hu.comp_monotone orderIsoPart.monotone) :=
  rfl

/-- `dirSupZero u hu` is the least upper bound of `u : I → SizedLifting.{t, u} X`. -/
theorem isLubFamily_dirSupZero {X : Type u} {I : Type 0} (u : I → SizedLifting.{t, u} X)
    (hu : IsDirectedFamily u) : IsLubFamily u (dirSupZero u hu) := by
  have hlub := isLubFamily_partDirSup (toPart ∘ u) (hu.comp_monotone orderIsoPart.monotone)
  refine ⟨fun i ↦ orderIsoPart.le_iff_le.mp (hlub.1 i), fun y hy ↦ ?_⟩
  exact orderIsoPart.le_iff_le.mp (hlub.2 (toPart y) fun i ↦ orderIsoPart.monotone (hy i))

/-- `SizedLifting.{t, u} X` is a `0`-directed complete poset (`U_0`-dcpo), restricting the index
universe to `Type 0` as required by the predicative universe analysis in Section 9.1. -/
noncomputable instance instDirectedCompleteZero {X : Type u} :
    DirectedComplete.{0, max (t + 1) u} (SizedLifting.{t, u} X) where
  toPartialOrder := instPartialOrder
  dirSup u hu := dirSupZero u hu
  isLub_dirSup u hu := isLubFamily_dirSupZero u hu

/-- Convert `PredDirected predLe u` for `I : Type 0` into `IsDirectedFamily u`. -/
theorem isDirectedFamily_of_predDirected {X : Type u} {I : Type 0}
    {u : I → SizedLifting.{t, u} X} (hu : (PredDirected predLe u).val) : IsDirectedFamily u :=
  ⟨HProp.nonempty_trunc_iff.mp ⟨hu.1⟩, fun i j ↦
    let ⟨⟨k, hik, hjk⟩⟩ := HProp.nonempty_trunc_iff.mp ⟨hu.2 i j⟩
    ⟨k, le_of_predLe hik, le_of_predLe hjk⟩⟩

end Basic

end SizedLifting

/-- Universe-tracked predicative pointed `0`-dcpo `L_T(X) : U_0-(DCPO_⊥)_{T^+ ⊔ U, T^+ ⊔ U}` built
directly from `SizedLifting.predLe`, `SizedLifting.bot`, and `SizedLifting.dirSupZero`. -/
noncomputable def sizedLiftingPredDCPO.{t, u} (X : Type u) :
    PredicativeDCPOBot.{0, max (t + 1) u, max (t + 1) u} where
  carrier := SizedLifting.{t, u} X
  le := SizedLifting.predLe
  leRefl x := SizedLifting.predLe_of_le (le_refl x)
  le_antisymm hxy hyx := le_antisymm (SizedLifting.le_of_predLe hxy) (SizedLifting.le_of_predLe hyx)
  leTrans hxy hyz := SizedLifting.predLe_of_le
    ((SizedLifting.le_of_predLe hxy).trans (SizedLifting.le_of_predLe hyz))
  bot := SizedLifting.bot
  botLe _ := SizedLifting.predLe_of_le bot_le
  dirSup _ u hu := SizedLifting.dirSupZero u (SizedLifting.isDirectedFamily_of_predDirected hu)
  isLubDirSup _ u hu :=
    let hdir := SizedLifting.isDirectedFamily_of_predDirected hu
    ⟨fun i ↦ SizedLifting.predLe_of_le ((SizedLifting.isLubFamily_dirSupZero u hdir).1 i),
     fun y hy ↦ SizedLifting.predLe_of_le ((SizedLifting.isLubFamily_dirSupZero u hdir).2 y
       fun i ↦ SizedLifting.le_of_predLe (hy i))⟩

/-- The predicative lifting `L_{U_0}(ℕ)` realized directly as a universe-tracked pointed `0`-dcpo
`PredicativeDCPOBot.{0, 1, 1}`, matching `L_{U_0}(ℕ) : U_0-(DCPO_⊥)_{U_1, U_1}`. -/
noncomputable abbrev sizedLiftingNatPredDCPO : PredicativeDCPOBot.{0, 1, 1} :=
  sizedLiftingPredDCPO.{0, 0} ℕ

/-- Predicative continuous Kleisli extension morphism `f^# : L_T(X) → L_T(Y)` between
`sizedLiftingPredDCPO` domains. -/
noncomputable def sizedLiftingKleisliHom.{t, u, v} {X : Type u} {Y : Type v}
    (f : X → SizedLifting.{t, v} Y) :
    PredContinuousHom (sizedLiftingPredDCPO.{t, u} X) (sizedLiftingPredDCPO.{t, v} Y) where
  toFun := SizedLifting.kleisliExt f
  preservesDirSup I u hu := by
    let u' : I → SizedLifting.{t, u} X := u
    let hdir : IsDirectedFamily u' := SizedLifting.isDirectedFamily_of_predDirected hu
    have hlub_u := SizedLifting.isLubFamily_dirSupZero u' hdir
    have hlub_part : IsLubFamily (SizedLifting.toPart ∘ u')
        (SizedLifting.toPart (SizedLifting.dirSupZero u' hdir)) :=
      ⟨fun i ↦ SizedLifting.orderIsoPart.monotone (hlub_u.1 i), fun w hw ↦
        SizedLifting.orderIsoPart.le_iff_le.mpr
          (hlub_u.2 (SizedLifting.ofPart w) fun i ↦ SizedLifting.orderIsoPart.le_iff_le.mp (hw i))⟩
    have hcont := preservesDirectedLub_kleisliExt.{u, v, 0}
      (fun x ↦ SizedLifting.toPart (f x)) (SizedLifting.toPart ∘ u')
      (hdir.comp_monotone SizedLifting.orderIsoPart.monotone) hlub_part
    refine ⟨fun i ↦ SizedLifting.predLe_of_le (SizedLifting.orderIsoPart.le_iff_le.mp (hcont.1 i)),
      fun y hy ↦ SizedLifting.predLe_of_le (SizedLifting.orderIsoPart.le_iff_le.mp ?_)⟩
    exact hcont.2 (SizedLifting.toPart y) fun i ↦
      SizedLifting.orderIsoPart.monotone (SizedLifting.le_of_predLe (hy i))

@[simp]
theorem sizedLiftingKleisliHom_apply.{t, u, v} {X : Type u} {Y : Type v}
    (f : X → SizedLifting.{t, v} Y) (l : SizedLifting.{t, u} X) :
    (sizedLiftingKleisliHom f).toFun l = SizedLifting.kleisliExt f l :=
  rfl

/-- Predicative continuous functorial lift `L_T(g) := (η ∘ g)^# : L_T(X) → L_T(Y)` between
`sizedLiftingPredDCPO` domains. -/
noncomputable def sizedLiftingMapHom.{t, u, v} {X : Type u} {Y : Type v} (g : X → Y) :
    PredContinuousHom (sizedLiftingPredDCPO.{t, u} X) (sizedLiftingPredDCPO.{t, v} Y) :=
  sizedLiftingKleisliHom (fun x ↦ SizedLifting.eta.{t, v} (g x))

@[simp]
theorem sizedLiftingMapHom_apply.{t, u, v} {X : Type u} {Y : Type v} (g : X → Y)
    (l : SizedLifting.{t, u} X) :
    (sizedLiftingMapHom.{t, u, v} g).toFun l =
      SizedLifting.kleisliExt (fun x ↦ SizedLifting.eta.{t, v} (g x)) l :=
  rfl

/-- Applying `sizedLiftingMapHom g` to `SizedLifting.eta x` yields `SizedLifting.eta (g x)`. -/
theorem sizedLiftingMapHom_eta.{t, u, v} {X : Type u} {Y : Type v} (g : X → Y) (x : X) :
    (sizedLiftingMapHom.{t, u, v} g).toFun (SizedLifting.eta.{t, u} x) =
      SizedLifting.eta.{t, v} (g x) :=
  SizedLifting.kleisliExt_apply_eta (fun a ↦ SizedLifting.eta.{t, v} (g a)) x

end Papers.arxiv_1904_09810
