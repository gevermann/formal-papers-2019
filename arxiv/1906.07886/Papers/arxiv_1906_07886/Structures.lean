module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jane Chandlee, Remi Eyraud, Jeffrey Heinz,
   Adam Jardine, Jonathan Rawski, "Learning with Partially Ordered Representations",
   arXiv:1906.07886, https://arxiv.org/abs/1906.07886. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.FirstOrder.Locality.Gaifman
public import Mathlib.ModelTheory.Substructures
public import Mathlib.Order.PFilter

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation

/-!
# Finite Relational Structures, Subfactors, Ideals, and Filters

This module formalizes Sections 2.2 and 3 of Jane Chandlee, Remi Eyraud, Jeffrey Heinz,
Adam Jardine, and Jonathan Rawski, *"Learning with Partially Ordered Representations"*
(`arXiv:1906.07886`, `main.tex:347-582`).

## Main definitions

- `Papers.arxiv_1906_07886.FinRelStructure`: finite relational structures over a
  `FirstOrder.Language` signature (Definition 1, `main.tex:351-357`).
- `Papers.arxiv_1906_07886.ObjectModel`, `Papers.arxiv_1906_07886.WordModel`: injective models
  for a set of objects and for `List α` (Definition 1, `main.tex:356-357`).
- `Papers.arxiv_1906_07886.FinRelStructure.IsConnected`: connectedness of a structure via
  `Cslib.Logic.FO.Locality.gaifmanGraph` (Definition 2, `main.tex:495-505`).
- `Papers.arxiv_1906_07886.IsSubfactor`: subfactor relation via restrictions
  (`FirstOrder.Language.Substructure`) and bijective forward homomorphisms
  (Definitions 3–4, `main.tex:527-536`).
- `Papers.arxiv_1906_07886.ConnectedStructureClass`: isomorphism classes of finite connected
  relational structures with `PartialOrder` and `OrderBot`.
- `Papers.arxiv_1906_07886.subfact`, `subfactK`, `subfactUniv`, `subfactKUniv`, `supfact`,
  `SubfactPoset`, `SubfactK`: subfactor and superfactor sets and posets (`main.tex:539-545`).

## Main results

- `Papers.arxiv_1906_07886.FinRelStructure.isConnected_iff_reflTransGen`: equivalence of
  Gaifman-graph preconnectedness with the reflexive-symmetric-transitive closure `C*`.
- `Papers.arxiv_1906_07886.isSubfactor_iff_exists_injective_hom`: equivalence of the
  restriction-bijection subfactor definition with injective `FirstOrder.Language.Hom`.
- `Papers.arxiv_1906_07886.ConnectedStructureClass.instPartialOrder`: partial-order structure
  on connected isomorphism classes.
- `Papers.arxiv_1906_07886.ConnectedStructureClass.finite_size_le`: finiteness of isomorphism
  classes of size `≤ k` over a finite relational signature.
- `Papers.arxiv_1906_07886.subfactInPoset_eq_principal_ideal`,
  `supfactInPoset_eq_principal_pfilter`, `emptySubfact_le`: Remark 1 (`main.tex:578-582`).
-/

public section

namespace Papers.arxiv_1906_07886

open FirstOrder Language Structure

universe u v w

/-! ### Finite Relational Structures and Models (Definition 1) -/

/-- A finite relational structure over a first-order signature `L` with domain `{0, ..., size - 1}`.
Corresponds to Definition 1 (`main.tex:351-357`). -/
@[ext]
structure FinRelStructure (L : FirstOrder.Language.{u, v}) where
  /-- Size `|S|` of the finite domain (`main.tex:488`). -/
  size : ℕ
  /-- Interpretation of the relational signature on `Fin size`. -/
  str : L.Structure (Fin size)

namespace FinRelStructure

/-- The underlying domain of a finite relational structure `S`, wrapped so that `L.Structure S.Dom`
is uniquely determined by `S` without typeclass diamonds on `Fin n`. -/
@[ext]
structure Dom {L : FirstOrder.Language.{u, v}} (S : FinRelStructure L) where
  /-- Position index in `Fin S.size`. -/
  val : Fin S.size
deriving DecidableEq

/-- Canonical equivalence between `S.Dom` and `Fin S.size`. -/
@[expose, simps]
def domEquiv {L : FirstOrder.Language.{u, v}} (S : FinRelStructure L) : S.Dom ≃ Fin S.size where
  toFun := Dom.val
  invFun := Dom.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeDom {L : FirstOrder.Language.{u, v}} (S : FinRelStructure L) :
    Fintype S.Dom :=
  Fintype.ofEquiv (Fin S.size) S.domEquiv.symm

/-- The cardinality of `S.Dom` equals `S.size`. -/
@[simp]
theorem card_dom {L : FirstOrder.Language.{u, v}} (S : FinRelStructure L) :
    Fintype.card S.Dom = S.size := by
  simpa using Fintype.card_congr S.domEquiv

instance instStructureDom {L : FirstOrder.Language.{u, v}} (S : FinRelStructure L) :
    L.Structure S.Dom where
  funMap f x := Dom.mk (S.str.funMap f (fun i => (x i).val))
  RelMap r x := S.str.RelMap r (fun i => (x i).val)

/-- Evaluating a relation in `S.Dom` unpacks directly to `S.str.RelMap`. -/
theorem relMap_dom_iff {L : FirstOrder.Language.{u, v}} (S : FinRelStructure L)
    {n : ℕ} (r : L.Relations n) (x : Fin n → S.Dom) :
    RelMap r x ↔ S.str.RelMap r (fun i => (x i).val) := by
  rfl

/-- The empty relational structure `⟨∅; ∅, ..., ∅⟩` (`main.tex:581`). -/
def empty (L : FirstOrder.Language.{u, v}) [L.IsRelational] : FinRelStructure L where
  size := 0
  str :=
    { funMap := fun {_} f => isEmptyElim f
      RelMap := fun {_} _ _ => False }

/-- The empty structure has size `0`. -/
@[simp]
theorem empty_size (L : FirstOrder.Language.{u, v}) [L.IsRelational] :
    (empty L).size = 0 := by
  rfl

/-- The empty structure has an empty domain. -/
instance instIsEmptyDomEmpty (L : FirstOrder.Language.{u, v}) [L.IsRelational] :
    IsEmpty (empty L).Dom :=
  ⟨fun x => Fin.elim0 x.val⟩

/-! ### Connectedness (Definition 2) -/

/-- Direct co-occurrence relation `C` from `main.tex:495-499`: `x` and `y` belong to a common tuple
of some relation `R` in the signature. -/
def CoOccurs {L : FirstOrder.Language.{u, v}} (S : FinRelStructure L) (x y : S.Dom) : Prop :=
  ∃ (l : ℕ) (R : L.Relations l) (t : Fin l → S.Dom),
    RelMap R t ∧ (∃ i, t i = x) ∧ ∃ j, t j = y

/-- Characterization of `CoOccurs`. -/
theorem coOccurs_iff {L : FirstOrder.Language.{u, v}} (S : FinRelStructure L) (x y : S.Dom) :
    S.CoOccurs x y ↔ ∃ (l : ℕ) (R : L.Relations l) (t : Fin l → S.Dom),
      RelMap R t ∧ (∃ i, t i = x) ∧ ∃ j, t j = y := by
  rfl

/-- A finite relational structure is connected iff its Gaifman graph is preconnected
(`main.tex:503-505`), equivalently every pair of domain elements lies in the reflexive, symmetric,
transitive closure `C*` of `CoOccurs`. -/
def IsConnected {L : FirstOrder.Language.{u, v}} (S : FinRelStructure L) : Prop :=
  (Cslib.Logic.FO.Locality.gaifmanGraph L S.Dom).Preconnected

/-- Characterization of `IsConnected` via Gaifman-graph preconnectedness. -/
theorem isConnected_iff_preconnected {L : FirstOrder.Language.{u, v}} (S : FinRelStructure L) :
    S.IsConnected ↔ (Cslib.Logic.FO.Locality.gaifmanGraph L S.Dom).Preconnected := by
  rfl

/-- Gaifman-graph reachability coincides with the reflexive-symmetric-transitive closure `C*` of
`CoOccurs` (`main.tex:495-505`). -/
theorem reachable_gaifmanGraph_iff_reflTransGen {L : FirstOrder.Language.{u, v}}
    (S : FinRelStructure L) (x y : S.Dom) :
    (Cslib.Logic.FO.Locality.gaifmanGraph L S.Dom).Reachable x y ↔
      Relation.ReflTransGen S.CoOccurs x y := by
  constructor
  · intro h
    obtain ⟨w⟩ := h
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | cons hadj _ ih =>
      exact Relation.ReflTransGen.head
        ((Cslib.Logic.FO.Locality.gaifmanGraph_adj).1 hadj).2 ih
  · intro h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail b c _ hbc ih =>
      by_cases hEq : b = c
      · exact hEq ▸ ih
      · have hadj : (Cslib.Logic.FO.Locality.gaifmanGraph L S.Dom).Adj b c :=
          (Cslib.Logic.FO.Locality.gaifmanGraph_adj).2 ⟨hEq, hbc⟩
        exact ih.trans hadj.reachable

/-- A structure is connected iff every pair of elements lies in `Relation.ReflTransGen S.CoOccurs`
(Definition 2, `main.tex:503-505`). -/
theorem isConnected_iff_reflTransGen {L : FirstOrder.Language.{u, v}} (S : FinRelStructure L) :
    S.IsConnected ↔ ∀ x y : S.Dom, Relation.ReflTransGen S.CoOccurs x y := by
  constructor
  · intro h x y
    exact (reachable_gaifmanGraph_iff_reflTransGen S x y).1 (h x y)
  · intro h x y
    exact (reachable_gaifmanGraph_iff_reflTransGen S x y).2 (h x y)

/-- Connectedness is preserved by first-order structure isomorphisms. -/
theorem isConnected_of_equiv {L : FirstOrder.Language.{u, v}} {A B : FinRelStructure L}
    (e : A.Dom ≃[L] B.Dom) (hA : A.IsConnected) : B.IsConnected := by
  rw [isConnected_iff_reflTransGen] at hA ⊢
  intro x y
  have hpath := hA (e.symm x) (e.symm y)
  have hmap : ∀ a b : A.Dom, Relation.ReflTransGen A.CoOccurs a b →
      Relation.ReflTransGen B.CoOccurs (e a) (e b) := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      rcases hbc with ⟨l, R, t, hR, ⟨i, hi⟩, ⟨j, hj⟩⟩
      refine Relation.ReflTransGen.tail ih ⟨l, R, e ∘ t, ?_, ⟨i, ?_⟩, ⟨j, ?_⟩⟩
      · exact (e.map_rel R t).2 hR
      · simp [hi]
      · simp [hj]
  simpa using hmap (e.symm x) (e.symm y) hpath

/-- The empty structure is vacuously connected. -/
theorem isConnected_empty (L : FirstOrder.Language.{u, v}) [L.IsRelational] :
    (empty L).IsConnected := by
  intro x
  exact isEmptyElim x

/-- Every structure of domain size `≤ 1` is connected. -/
theorem isConnected_of_size_le_one {L : FirstOrder.Language.{u, v}} (S : FinRelStructure L)
    (h : S.size ≤ 1) : S.IsConnected := by
  intro x y
  have hxy : x = y := by
    ext
    have hx := x.val.isLt
    have hy := y.val.isLt
    omega
  subst hxy
  exact SimpleGraph.Reachable.refl _

end FinRelStructure

/-! ### Models of Objects and Strings (Definition 1) -/

/-- A model for a set of objects `Ω` is a total, injective function from `Ω` to finite relational
structures over signature `L` (Definition 1, `main.tex:356-357`). -/
structure ObjectModel (L : FirstOrder.Language.{u, v}) (Ω : Type w) where
  /-- Assignment of a finite relational structure to each object. -/
  toFun : Ω → FinRelStructure L
  /-- Distinct objects receive distinct structures. -/
  injective' : Function.Injective toFun

instance instFunLikeObjectModel {L : FirstOrder.Language.{u, v}} {Ω : Type w} :
    FunLike (ObjectModel L Ω) Ω (FinRelStructure L) where
  coe := ObjectModel.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- An `ObjectModel` is injective on its domain. -/
theorem ObjectModel.injective {L : FirstOrder.Language.{u, v}} {Ω : Type w}
    (M : ObjectModel L Ω) : Function.Injective M :=
  M.injective'

/-- A word model for `α*` (`List α`) over relational signature `L` (`main.tex:358`). -/
abbrev WordModel (L : FirstOrder.Language.{u, v}) (α : Type w) :=
  ObjectModel L (List α)

/-! ### Restrictions and Subfactors (Definitions 3 and 4) -/

/-- The restriction of a relational structure `B` to an arbitrary subset `D ⊆ B.Dom`
(Definition 3, `main.tex:527-531`), represented directly via `FirstOrder.Language.Substructure`. -/
def FinRelStructure.restriction {L : FirstOrder.Language.{u, v}} [L.IsRelational]
    (B : FinRelStructure L) (D : Set B.Dom) : L.Substructure B.Dom where
  carrier := D
  fun_mem {_} f := isEmptyElim f

/-- A relation holds in a restriction `B.restriction D` iff it holds in `B` on the underlying
elements (Definition 3, `main.tex:529-530`). -/
theorem FinRelStructure.relMap_restriction_iff {L : FirstOrder.Language.{u, v}} [L.IsRelational]
    (B : FinRelStructure L) (D : Set B.Dom) {n : ℕ} (R : L.Relations n)
    (x : Fin n → B.restriction D) :
    RelMap R x ↔ RelMap R (fun i => (x i : B.Dom)) := by
  rfl

/-- Structure `A` is a subfactor of structure `B` (`A ⊑ B`, Definition 4, `main.tex:534-536`):
`A` is connected and there exist a restriction `B'` of `B` and a bijective forward homomorphism
`h : A →[L] B'`. -/
def IsSubfactor {L : FirstOrder.Language.{u, v}} (A B : FinRelStructure L) : Prop :=
  A.IsConnected ∧ ∃ (B' : L.Substructure B.Dom) (h : A.Dom →[L] B'), Function.Bijective h

/-- Characterization of `IsSubfactor`: `A ⊑ B` iff `A` is connected and there exists an injective
forward homomorphism `h : A.Dom →[L] B.Dom`. -/
theorem isSubfactor_iff_exists_injective_hom {L : FirstOrder.Language.{u, v}}
    (A B : FinRelStructure L) :
    IsSubfactor A B ↔ A.IsConnected ∧ ∃ h : A.Dom →[L] B.Dom, Function.Injective h := by
  constructor
  · rintro ⟨hconn, B', h, hbij⟩
    refine ⟨hconn, B'.subtype.toHom.comp h, ?_⟩
    exact B'.subtype_injective.comp hbij.injective
  · rintro ⟨hconn, h, hinj⟩
    refine ⟨hconn, h.range, h.codRestrict h.range (fun a => Hom.mem_range_self h a), ?_, ?_⟩
    · intro x y hxy
      exact hinj (congrArg Subtype.val hxy)
    · rintro ⟨b, hb⟩
      rcases (Hom.mem_range).1 hb with ⟨a, rfl⟩
      exact ⟨a, Subtype.ext rfl⟩

/-- If `A` is a subfactor of `B`, then `|A| ≤ |B|`. -/
theorem IsSubfactor.size_le {L : FirstOrder.Language.{u, v}} {A B : FinRelStructure L}
    (h : IsSubfactor A B) : A.size ≤ B.size := by
  rcases (isSubfactor_iff_exists_injective_hom A B).1 h with ⟨_, f, hfinj⟩
  have hcard := Fintype.card_le_of_injective f hfinj
  simpa using hcard

/-- Every connected structure is a subfactor of itself. -/
theorem IsSubfactor.refl {L : FirstOrder.Language.{u, v}} {A : FinRelStructure L}
    (hA : A.IsConnected) : IsSubfactor A A := by
  rw [isSubfactor_iff_exists_injective_hom]
  exact ⟨hA, Hom.id L A.Dom, Function.injective_id⟩

/-- The subfactor relation is transitive. -/
theorem IsSubfactor.trans {L : FirstOrder.Language.{u, v}} {A B C : FinRelStructure L}
    (hAB : IsSubfactor A B) (hBC : IsSubfactor B C) : IsSubfactor A C := by
  rw [isSubfactor_iff_exists_injective_hom] at hAB hBC ⊢
  rcases hAB with ⟨hA, f, hf⟩
  rcases hBC with ⟨_, g, hg⟩
  exact ⟨hA, g.comp f, hg.comp hf⟩

/-- `IsSubfactor` respects structure isomorphism on both arguments. -/
theorem IsSubfactor.congr {L : FirstOrder.Language.{u, v}} {A A' B B' : FinRelStructure L}
    (eA : A.Dom ≃[L] A'.Dom) (eB : B.Dom ≃[L] B'.Dom) (h : IsSubfactor A B) :
    IsSubfactor A' B' := by
  rw [isSubfactor_iff_exists_injective_hom] at h ⊢
  rcases h with ⟨hA, f, hf⟩
  refine ⟨FinRelStructure.isConnected_of_equiv eA hA,
    eB.toHom.comp (f.comp eA.symm.toHom), ?_⟩
  exact eB.injective.comp (hf.comp eA.symm.injective)

/-- Mutual subfactors of finite structures are isomorphic (antisymmetry up to isomorphism). -/
theorem nonempty_equiv_of_isSubfactor_antisymm {L : FirstOrder.Language.{u, v}}
    {A B : FinRelStructure L} (hAB : IsSubfactor A B) (hBA : IsSubfactor B A) :
    Nonempty (A.Dom ≃[L] B.Dom) := by
  classical
  rcases (isSubfactor_iff_exists_injective_hom A B).1 hAB with ⟨_, f, hf⟩
  rcases (isSubfactor_iff_exists_injective_hom B A).1 hBA with ⟨_, g, hg⟩
  have hcard : Fintype.card A.Dom = Fintype.card B.Dom :=
    le_antisymm (Fintype.card_le_of_injective f hf) (Fintype.card_le_of_injective g hg)
  have hfbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩
  let e : A.Dom ≃ B.Dom := Equiv.ofBijective f hfbij
  refine ⟨{ e with
    map_fun' := fun {n} fn x => f.map_fun fn x
    map_rel' := fun {n} R x => ?_ }⟩
  constructor
  · intro hRf
    let sA : Finset (Fin n → A.Dom) := Finset.univ.filter (fun t => RelMap R t)
    let sB : Finset (Fin n → B.Dom) := Finset.univ.filter (fun t => RelMap R t)
    have hcomp_f_inj : Function.Injective (fun t : Fin n → A.Dom => f ∘ t) := by
      intro t₁ t₂ ht
      funext i
      exact hf (congrFun ht i)
    have hcomp_g_inj : Function.Injective (fun t : Fin n → B.Dom => g ∘ t) := by
      intro t₁ t₂ ht
      funext i
      exact hg (congrFun ht i)
    have hsubAB : sA.image (fun t => f ∘ t) ⊆ sB := by
      intro u hu
      rcases Finset.mem_image.1 hu with ⟨t, ht, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, f.map_rel R t (Finset.mem_filter.1 ht).2⟩
    have hsubBA : sB.image (fun t => g ∘ t) ⊆ sA := by
      intro u hu
      rcases Finset.mem_image.1 hu with ⟨t, ht, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, g.map_rel R t (Finset.mem_filter.1 ht).2⟩
    have hle2 : sB.card ≤ sA.card := by
      calc sB.card = (sB.image (fun t => g ∘ t)).card :=
            (Finset.card_image_of_injective sB hcomp_g_inj).symm
        _ ≤ sA.card := Finset.card_le_card hsubBA
    have himgEq : sA.image (fun t => f ∘ t) = sB :=
      Finset.eq_of_subset_of_card_le hsubAB (by
        rw [Finset.card_image_of_injective sA hcomp_f_inj]
        exact hle2)
    have hmem : f ∘ x ∈ sB := Finset.mem_filter.2 ⟨Finset.mem_univ _, hRf⟩
    rw [← himgEq, Finset.mem_image] at hmem
    rcases hmem with ⟨t, ht, hft⟩
    have htx : t = x := hcomp_f_inj hft
    subst htx
    exact (Finset.mem_filter.1 ht).2
  · intro hR
    exact f.map_rel R x hR

/-- The empty structure is a subfactor of every finite relational structure (`main.tex:581`). -/
theorem isSubfactor_empty {L : FirstOrder.Language.{u, v}} [L.IsRelational]
    (B : FinRelStructure L) : IsSubfactor (FinRelStructure.empty L) B := by
  rw [isSubfactor_iff_exists_injective_hom]
  refine ⟨FinRelStructure.isConnected_empty L, ?_, ?_⟩
  · exact
      { toFun := fun x => isEmptyElim x
        map_fun' := fun {_} f => isEmptyElim f
        map_rel' := fun {_} _ _ h => False.elim h }
  · intro x
    exact isEmptyElim x

/-! ### Connected Isomorphism Classes and Partial Order -/

/-- A connected finite relational structure. -/
@[ext]
structure ConnectedFinRelStructure (L : FirstOrder.Language.{u, v}) where
  /-- Underlying finite relational structure. -/
  toFinRel : FinRelStructure L
  /-- Connectedness proof. -/
  connected : toFinRel.IsConnected

/-- Isomorphism equivalence relation on connected finite relational structures. -/
def connectedIsoSetoid (L : FirstOrder.Language.{u, v}) :
    Setoid (ConnectedFinRelStructure L) where
  r A B := Nonempty (A.toFinRel.Dom ≃[L] B.toFinRel.Dom)
  iseqv :=
    { refl := fun A => ⟨FirstOrder.Language.Equiv.refl L A.toFinRel.Dom⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₂.comp e₁⟩ }

/-- Isomorphism classes of finite connected relational structures over signature `L`. -/
@[expose]
def ConnectedStructureClass (L : FirstOrder.Language.{u, v}) : Type (max u v) :=
  Quotient (connectedIsoSetoid L)

namespace ConnectedStructureClass

/-- Quotient projection sending a connected finite relational structure to its isomorphism class. -/
def mk {L : FirstOrder.Language.{u, v}} (A : ConnectedFinRelStructure L) :
    ConnectedStructureClass L :=
  Quotient.mk (connectedIsoSetoid L) A

/-- Construct a connected isomorphism class from a structure and a connectedness proof. -/
def ofFinRel {L : FirstOrder.Language.{u, v}} (A : FinRelStructure L) (hA : A.IsConnected) :
    ConnectedStructureClass L :=
  mk ⟨A, hA⟩

/-- Induction principle on `ConnectedStructureClass L` exposing `ofFinRel A hA`. -/
theorem ind {L : FirstOrder.Language.{u, v}} {p : ConnectedStructureClass L → Prop}
    (h : ∀ (A : FinRelStructure L) (hA : A.IsConnected), p (ofFinRel A hA))
    (c : ConnectedStructureClass L) : p c := by
  induction c using Quotient.ind with
  | _ A => exact h A.toFinRel A.connected

/-- Two connected structures represent the same class iff they are isomorphic. -/
theorem ofFinRel_eq_iff {L : FirstOrder.Language.{u, v}} {A B : FinRelStructure L}
    (hA : A.IsConnected) (hB : B.IsConnected) :
    ofFinRel A hA = ofFinRel B hB ↔ Nonempty (A.Dom ≃[L] B.Dom) := by
  exact Quotient.eq (r := connectedIsoSetoid L)

/-- Domain size `|S|` of an isomorphism class of connected structures. -/
def size {L : FirstOrder.Language.{u, v}} : ConnectedStructureClass L → ℕ :=
  Quotient.lift (fun A => A.toFinRel.size) fun _ _ ⟨e⟩ => by
    have hcard := Fintype.card_congr e.toEquiv
    simpa using hcard

/-- The size of `ofFinRel A hA` is `A.size`. -/
@[simp]
theorem size_ofFinRel {L : FirstOrder.Language.{u, v}} (A : FinRelStructure L)
    (hA : A.IsConnected) : (ofFinRel A hA).size = A.size := by
  rfl

/-- Subfactor relation between an isomorphism class `c` and a (not necessarily connected) finite
relational structure `B`. -/
def SubfactorOf {L : FirstOrder.Language.{u, v}} (c : ConnectedStructureClass L)
    (B : FinRelStructure L) : Prop :=
  Quotient.liftOn c (fun A => IsSubfactor A.toFinRel B) fun _ _ ⟨e⟩ =>
    propext ⟨fun h => h.congr e (FirstOrder.Language.Equiv.refl L B.Dom),
      fun h => h.congr e.symm (FirstOrder.Language.Equiv.refl L B.Dom)⟩

/-- Unfolding `SubfactorOf` on `ofFinRel A hA`. -/
@[simp]
theorem subfactorOf_ofFinRel {L : FirstOrder.Language.{u, v}} (A : FinRelStructure L)
    (hA : A.IsConnected) (B : FinRelStructure L) :
    (ofFinRel A hA).SubfactorOf B ↔ IsSubfactor A B := by
  rfl

/-- If `c` is a subfactor of `B`, then `c.size ≤ B.size`. -/
theorem size_le_of_subfactorOf {L : FirstOrder.Language.{u, v}} {c : ConnectedStructureClass L}
    {B : FinRelStructure L} (h : c.SubfactorOf B) : c.size ≤ B.size := by
  induction c using Quotient.ind with
  | _ A => exact IsSubfactor.size_le h

/-- Subfactor relation lifted to isomorphism classes of connected structures. -/
instance instLE {L : FirstOrder.Language.{u, v}} : LE (ConnectedStructureClass L) where
  le := Quotient.lift₂ (s₁ := connectedIsoSetoid L) (s₂ := connectedIsoSetoid L)
    (fun (A B : ConnectedFinRelStructure L) => IsSubfactor A.toFinRel B.toFinRel)
    (by
      rintro _ _ _ _ ⟨eA⟩ ⟨eB⟩
      exact propext ⟨fun h => h.congr eA eB, fun h => h.congr eA.symm eB.symm⟩)

/-- `ofFinRel A hA ≤ ofFinRel B hB` iff `IsSubfactor A B`. -/
@[simp]
theorem ofFinRel_le_ofFinRel {L : FirstOrder.Language.{u, v}} {A B : FinRelStructure L}
    (hA : A.IsConnected) (hB : B.IsConnected) :
    ofFinRel A hA ≤ ofFinRel B hB ↔ IsSubfactor A B := by
  rfl

/-- Connected isomorphism classes form a partial order under the subfactor relation
(`main.tex:545`). -/
instance instPartialOrder {L : FirstOrder.Language.{u, v}} :
    PartialOrder (ConnectedStructureClass L) where
  le_refl c := by
    induction c using Quotient.ind with
    | _ A => exact IsSubfactor.refl A.connected
  le_trans a b c hab hbc := by
    induction a using Quotient.ind with
    | _ A =>
      induction b using Quotient.ind with
      | _ B =>
        induction c using Quotient.ind with
        | _ C => exact IsSubfactor.trans hab hbc
  le_antisymm a b hab hba := by
    induction a using Quotient.ind with
    | _ A =>
      induction b using Quotient.ind with
      | _ B =>
        exact Quotient.sound (nonempty_equiv_of_isSubfactor_antisymm hab hba)

/-- Size is monotone with respect to the subfactor partial order. -/
@[gcongr]
theorem size_le_size_of_le {L : FirstOrder.Language.{u, v}} {a b : ConnectedStructureClass L}
    (h : a ≤ b) : a.size ≤ b.size := by
  induction a using Quotient.ind with
  | _ A =>
    induction b using Quotient.ind with
    | _ B => exact IsSubfactor.size_le h

/-- Transitivity between `≤` on connected classes and `SubfactorOf` into any structure `B`. -/
theorem subfactorOf_of_le {L : FirstOrder.Language.{u, v}} {a b : ConnectedStructureClass L}
    {B : FinRelStructure L} (hab : a ≤ b) (hbB : b.SubfactorOf B) : a.SubfactorOf B := by
  induction a using Quotient.ind with
  | _ A =>
    induction b using Quotient.ind with
    | _ B' => exact IsSubfactor.trans hab hbB

/-- When `B` is connected, `c.SubfactorOf B` coincides with `c ≤ ofFinRel B hB`. -/
theorem subfactorOf_iff_le {L : FirstOrder.Language.{u, v}} (c : ConnectedStructureClass L)
    (B : FinRelStructure L) (hB : B.IsConnected) :
    c.SubfactorOf B ↔ c ≤ ofFinRel B hB := by
  induction c using Quotient.ind with
  | _ A => rfl

/-- Isomorphism class of the empty relational structure `⟨∅; ∅, ..., ∅⟩`. -/
def empty (L : FirstOrder.Language.{u, v}) [L.IsRelational] : ConnectedStructureClass L :=
  ofFinRel (FinRelStructure.empty L) (FinRelStructure.isConnected_empty L)

/-- Unfolding `empty L` to `ofFinRel`. -/
theorem empty_eq_ofFinRel (L : FirstOrder.Language.{u, v}) [L.IsRelational] :
    empty L = ofFinRel (FinRelStructure.empty L) (FinRelStructure.isConnected_empty L) := by
  rfl

/-- The empty class has size `0`. -/
@[simp]
theorem size_empty (L : FirstOrder.Language.{u, v}) [L.IsRelational] :
    (empty L).size = 0 := by
  rfl

/-- The empty class is a subfactor of every finite relational structure (`main.tex:581`). -/
theorem empty_subfactorOf {L : FirstOrder.Language.{u, v}} [L.IsRelational]
    (B : FinRelStructure L) : (empty L).SubfactorOf B :=
  isSubfactor_empty B

/-- The empty structure is the bottom element of `ConnectedStructureClass L` (`main.tex:581`). -/
instance instOrderBot (L : FirstOrder.Language.{u, v}) [L.IsRelational] :
    OrderBot (ConnectedStructureClass L) where
  bot := empty L
  bot_le c := by
    induction c using Quotient.ind with
    | _ A => exact isSubfactor_empty A.toFinRel

/-- `⊥` is `empty L`. -/
@[simp]
theorem bot_eq_empty (L : FirstOrder.Language.{u, v}) [L.IsRelational] :
    (⊥ : ConnectedStructureClass L) = empty L := by
  rfl

/-- Over a finite relational signature, there are only finitely many isomorphism classes of
connected structures of size at most `k`. -/
theorem finite_size_le (L : FirstOrder.Language.{u, v}) [L.IsRelational]
    [Finite (Σ n, L.Relations n)] (k : ℕ) :
    Finite { c : ConnectedStructureClass L // c.size ≤ k } := by
  classical
  have hStrFin : ∀ d : ℕ, Finite (L.Structure (Fin d)) := by
    intro d
    let embed : L.Structure (Fin d) →
        ∀ r : (Σ n, L.Relations n), (Fin r.1 → Fin d) → Prop :=
      fun s r t => s.RelMap r.2 t
    have hinj : Function.Injective embed := by
      intro s₁ s₂ h
      ext n f x
      · exact isEmptyElim f
      · exact iff_of_eq (congrFun (congrFun h ⟨n, f⟩) x)
    exact Finite.of_injective embed hinj
  let _ : ∀ d : Fin (k + 1), Fintype (L.Structure (Fin d.val)) :=
    fun d => Fintype.ofFinite (L.Structure (Fin d.val))
  have hTotFin : Finite (Σ d : Fin (k + 1), L.Structure (Fin d.val)) :=
    Finite.of_fintype _
  let toClass : (Σ d : Fin (k + 1), L.Structure (Fin d.val)) →
      { c : ConnectedStructureClass L // c.size ≤ k } :=
    fun p =>
      if h : (⟨p.1.val, p.2⟩ : FinRelStructure L).IsConnected then
        ⟨ofFinRel ⟨p.1.val, p.2⟩ h, Nat.le_of_lt_succ p.1.isLt⟩
      else
        ⟨empty L, Nat.zero_le k⟩
  have hsurj : Function.Surjective toClass := by
    rintro ⟨c, hc⟩
    induction c using Quotient.ind with
    | _ A =>
      refine ⟨⟨⟨A.toFinRel.size, Nat.lt_succ_of_le hc⟩, A.toFinRel.str⟩, ?_⟩
      simp only [toClass, A.connected, dite_true]
      exact Subtype.ext rfl
  exact Finite.of_surjective toClass hsurj

end ConnectedStructureClass

/-! ### Subfactor and Superfactor Sets (Section 3, `main.tex:539-582`) -/

section Subfactors

variable {L : FirstOrder.Language.{u, v}} {α : Type w}

/-- The set `Subfact(M, w)` of all subfactors of `M(w)` (`main.tex:540`). -/
def subfact (M : WordModel L α) (w : List α) : Set (ConnectedStructureClass L) :=
  { c | c.SubfactorOf (M w) }

/-- The set `Subfact_k(M, w)` of all subfactors of `M(w)` of size `≤ k` (`main.tex:540`). -/
def subfactK (M : WordModel L α) (k : ℕ) (w : List α) : Set (ConnectedStructureClass L) :=
  { c | c.SubfactorOf (M w) ∧ c.size ≤ k }

/-- The set `Subfact(M, α*) = ⋃ w, Subfact(M, w)` (`main.tex:541`). -/
def subfactUniv (M : WordModel L α) : Set (ConnectedStructureClass L) :=
  ⋃ w : List α, subfact M w

/-- The set `Subfact_k(M, α*) = ⋃ w, Subfact_k(M, w)` (`main.tex:541`). -/
def subfactKUniv (M : WordModel L α) (k : ℕ) : Set (ConnectedStructureClass L) :=
  ⋃ w : List α, subfactK M k w

/-- The set `Supfact(g)` of all connected superfactors of `g` (`main.tex:543, 651`). -/
def supfact (g : ConnectedStructureClass L) : Set (ConnectedStructureClass L) :=
  { c | g ≤ c }

/-- Membership characterization for `subfact M w`. -/
theorem mem_subfact_iff (M : WordModel L α) (w : List α) (c : ConnectedStructureClass L) :
    c ∈ subfact M w ↔ c.SubfactorOf (M w) := by
  rfl

/-- Membership characterization for `subfactK M k w`. -/
theorem mem_subfactK_iff (M : WordModel L α) (k : ℕ) (w : List α) (c : ConnectedStructureClass L) :
    c ∈ subfactK M k w ↔ c.SubfactorOf (M w) ∧ c.size ≤ k := by
  rfl

/-- Membership characterization for `subfactUniv M`. -/
theorem mem_subfactUniv_iff (M : WordModel L α) (c : ConnectedStructureClass L) :
    c ∈ subfactUniv M ↔ ∃ w : List α, c.SubfactorOf (M w) :=
  Set.mem_iUnion

/-- Membership characterization for `subfactKUniv M k`. -/
theorem mem_subfactKUniv_iff (M : WordModel L α) (k : ℕ) (c : ConnectedStructureClass L) :
    c ∈ subfactKUniv M k ↔ c ∈ subfactUniv M ∧ c.size ≤ k := by
  simp only [subfactKUniv, subfactUniv, Set.mem_iUnion, subfactK, subfact, Set.mem_ofPred_eq]
  exact ⟨fun ⟨w, hw, hle⟩ => ⟨⟨w, hw⟩, hle⟩, fun ⟨⟨w, hw⟩, hle⟩ => ⟨w, hw, hle⟩⟩

/-- Membership characterization for `supfact g`. -/
theorem mem_supfact_iff (g c : ConnectedStructureClass L) :
    c ∈ supfact g ↔ g ≤ c := by
  rfl

/-- `subfact M w` is downward closed. -/
theorem isLowerSet_subfact (M : WordModel L α) (w : List α) :
    IsLowerSet (subfact M w) := fun _ _ hle hb =>
  ConnectedStructureClass.subfactorOf_of_le hle hb

/-- `subfactK M k w` is downward closed. -/
theorem isLowerSet_subfactK (M : WordModel L α) (k : ℕ) (w : List α) :
    IsLowerSet (subfactK M k w) := fun _ _ hle ⟨hb, hsz⟩ =>
  ⟨ConnectedStructureClass.subfactorOf_of_le hle hb,
    (ConnectedStructureClass.size_le_size_of_le hle).trans hsz⟩

/-- `subfactUniv M` is downward closed. -/
theorem isLowerSet_subfactUniv (M : WordModel L α) :
    IsLowerSet (subfactUniv M) := fun _ _ hle hb => by
  rcases (mem_subfactUniv_iff M _).1 hb with ⟨w, hw⟩
  exact (mem_subfactUniv_iff M _).2 ⟨w, ConnectedStructureClass.subfactorOf_of_le hle hw⟩

/-- `subfactKUniv M k` is downward closed. -/
theorem isLowerSet_subfactKUniv (M : WordModel L α) (k : ℕ) :
    IsLowerSet (subfactKUniv M k) := fun _ _ hle hb => by
  rcases (mem_subfactKUniv_iff M k _).1 hb with ⟨hu, hsz⟩
  exact (mem_subfactKUniv_iff M k _).2
    ⟨isLowerSet_subfactUniv M hle hu,
      (ConnectedStructureClass.size_le_size_of_le hle).trans hsz⟩

/-- The empty structure belongs to `subfact M w` for every word `w`. -/
theorem empty_mem_subfact [L.IsRelational] (M : WordModel L α) (w : List α) :
    ConnectedStructureClass.empty L ∈ subfact M w :=
  ConnectedStructureClass.empty_subfactorOf (M w)

/-- The empty structure belongs to `subfactK M k w` for every `k` and `w`. -/
theorem empty_mem_subfactK [L.IsRelational] (M : WordModel L α) (k : ℕ) (w : List α) :
    ConnectedStructureClass.empty L ∈ subfactK M k w :=
  ⟨ConnectedStructureClass.empty_subfactorOf (M w), Nat.zero_le k⟩

/-- The empty structure belongs to `subfactUniv M` (witnessed by `[]`). -/
theorem empty_mem_subfactUniv [L.IsRelational] (M : WordModel L α) :
    ConnectedStructureClass.empty L ∈ subfactUniv M :=
  (mem_subfactUniv_iff M _).2 ⟨[], empty_mem_subfact M []⟩

/-- The empty structure belongs to `subfactKUniv M k`. -/
theorem empty_mem_subfactKUniv [L.IsRelational] (M : WordModel L α) (k : ℕ) :
    ConnectedStructureClass.empty L ∈ subfactKUniv M k :=
  (mem_subfactKUniv_iff M k _).2 ⟨empty_mem_subfactUniv M, Nat.zero_le k⟩

/-- The ambient poset `(Subfact(M, α*), ⊑)` (`main.tex:545, 579`). -/
abbrev SubfactPoset (M : WordModel L α) : Type (max u v) :=
  { c : ConnectedStructureClass L // c ∈ subfactUniv M }

/-- The bounded subfactor poset `(Subfact_k(M, α*), ⊑)` (`main.tex:541, 927`). -/
abbrev SubfactK (M : WordModel L α) (k : ℕ) : Type (max u v) :=
  { c : ConnectedStructureClass L // c ∈ subfactKUniv M k }

/-- Over a finite relational signature, the bounded subfactor poset `SubfactK M k` is finite. -/
instance instFiniteSubfactK [L.IsRelational] [Finite (Σ n, L.Relations n)]
    (M : WordModel L α) (k : ℕ) : Finite (SubfactK M k) := by
  have hfin := ConnectedStructureClass.finite_size_le L k
  let embed : SubfactK M k → { c : ConnectedStructureClass L // c.size ≤ k } :=
    fun x => ⟨x.1, ((mem_subfactKUniv_iff M k x.1).1 x.2).2⟩
  exact Finite.of_injective embed
    (fun _ _ h => Subtype.ext (congrArg (fun p : { c : ConnectedStructureClass L // c.size ≤ k } =>
      p.1) h))

/-- The empty structure as the bottom element of `SubfactPoset M` (`main.tex:581`). -/
instance instOrderBotSubfactPoset [L.IsRelational] (M : WordModel L α) :
    OrderBot (SubfactPoset M) where
  bot := ⟨ConnectedStructureClass.empty L, empty_mem_subfactUniv M⟩
  bot_le x := bot_le (a := x.1)

/-- The empty structure as the bottom element of `SubfactK M k` (`main.tex:581, 893`). -/
instance instOrderBotSubfactK [L.IsRelational] (M : WordModel L α) (k : ℕ) :
    OrderBot (SubfactK M k) where
  bot := ⟨ConnectedStructureClass.empty L, empty_mem_subfactKUniv M k⟩
  bot_le x := bot_le (a := x.1)

/-! ### Principal Ideals and Filters (Definitions 5–7 and Remark 1, `main.tex:547-582`) -/

/-- `Subfact(M, w)` viewed inside the poset `SubfactPoset M`. -/
def subfactInPoset (M : WordModel L α) (w : List α) : Set (SubfactPoset M) :=
  { c | c.1 ∈ subfact M w }

/-- `Subfact_k(M, w)` viewed inside the poset `SubfactPoset M`. -/
def subfactKInPoset (M : WordModel L α) (k : ℕ) (w : List α) : Set (SubfactPoset M) :=
  { c | c.1 ∈ subfactK M k w }

/-- Membership characterization for `subfactKInPoset`. -/
theorem mem_subfactKInPoset_iff (M : WordModel L α) (k : ℕ) (w : List α) (c : SubfactPoset M) :
    c ∈ subfactKInPoset M k w ↔ c.1.SubfactorOf (M w) ∧ c.1.size ≤ k := by
  rfl

/-- `Supfact(M, w)` viewed inside the poset `SubfactPoset M` (for connected `M w`). -/
def supfactInPoset (M : WordModel L α) (w : List α) (hw : (M w).IsConnected) :
    Set (SubfactPoset M) :=
  { c | ConnectedStructureClass.ofFinRel (M w) hw ≤ c.1 }

/-- A connected word model `M(w)` as an element of `SubfactPoset M`. -/
def wordClassInPoset (M : WordModel L α) (w : List α) (hw : (M w).IsConnected) :
    SubfactPoset M :=
  ⟨ConnectedStructureClass.ofFinRel (M w) hw,
    (mem_subfactUniv_iff M _).2 ⟨w, IsSubfactor.refl hw⟩⟩

/-- Underlying connected class of `wordClassInPoset`. -/
@[simp]
theorem wordClassInPoset_val (M : WordModel L α) (w : List α) (hw : (M w).IsConnected) :
    (wordClassInPoset M w hw).1 = ConnectedStructureClass.ofFinRel (M w) hw := by
  rfl

/-- Remark 1 (part 1, `main.tex:579`): when `M(w)` is connected, `Subfact(M, w)` equals the
principal ideal `Order.Ideal.principal (M w)` in `SubfactPoset M`. -/
theorem subfactInPoset_eq_principal_ideal (M : WordModel L α) (w : List α)
    (hw : (M w).IsConnected) :
    subfactInPoset M w = (Order.Ideal.principal (wordClassInPoset M w hw) : Set (SubfactPoset M)) :=
  Set.ext fun c => ConnectedStructureClass.subfactorOf_iff_le c.1 (M w) hw

/-- Remark 1 (part 1, ideal predicate): when `M(w)` is connected, `Subfact(M, w)` is an
`Order.IsIdeal` in `SubfactPoset M`. -/
theorem isIdeal_subfactInPoset (M : WordModel L α) (w : List α) (hw : (M w).IsConnected) :
    Order.IsIdeal (subfactInPoset M w) := by
  rw [subfactInPoset_eq_principal_ideal M w hw]
  exact (Order.Ideal.principal (wordClassInPoset M w hw)).isIdeal

/-- Remark 1 (bounded case): when `M(w)` is connected and `|M(w)| ≤ k`, `Subfact_k(M, w)`
coincides with `Subfact(M, w)` and is therefore the principal ideal of `M(w)` in
`SubfactPoset M`. -/
theorem subfactKInPoset_eq_principal_ideal (M : WordModel L α) (k : ℕ) (w : List α)
    (hw : (M w).IsConnected) (hsz : (M w).size ≤ k) :
    subfactKInPoset M k w =
      (Order.Ideal.principal (wordClassInPoset M w hw) : Set (SubfactPoset M)) := by
  ext c
  simp only [subfactKInPoset, mem_subfactK_iff, Set.mem_ofPred_eq, SetLike.mem_coe,
    Order.Ideal.mem_principal]
  constructor
  · exact fun ⟨hsub, _⟩ => (ConnectedStructureClass.subfactorOf_iff_le c.1 (M w) hw).1 hsub
  · intro hle
    have hsub : c.1.SubfactorOf (M w) :=
      (ConnectedStructureClass.subfactorOf_iff_le c.1 (M w) hw).2 hle
    exact ⟨hsub, (ConnectedStructureClass.size_le_of_subfactorOf hsub).trans hsz⟩

/-- Remark 1 (part 2, `main.tex:580`): when `M(w)` is connected, `Supfact(M, w)` equals the
principal filter `Order.PFilter.principal (M w)` in `SubfactPoset M`. -/
theorem supfactInPoset_eq_principal_pfilter (M : WordModel L α) (w : List α)
    (hw : (M w).IsConnected) :
    supfactInPoset M w hw =
      (Order.PFilter.principal (wordClassInPoset M w hw) : Set (SubfactPoset M)) := by
  rfl

/-- Remark 1 (part 2, filter predicate): when `M(w)` is connected, `Supfact(M, w)` is an
`Order.IsPFilter` in `SubfactPoset M`. -/
theorem isPFilter_supfactInPoset (M : WordModel L α) (w : List α) (hw : (M w).IsConnected) :
    Order.IsPFilter (supfactInPoset M w hw) := by
  rw [supfactInPoset_eq_principal_pfilter M w hw]
  exact (Order.PFilter.principal (wordClassInPoset M w hw)).isPFilter

/-- Remark 1 (part 3, `main.tex:581`): the empty structure is a subfactor of every structure in
`Subfact(M, α*)`. -/
theorem emptySubfact_le [L.IsRelational] (M : WordModel L α) (c : SubfactPoset M) :
    (⊥ : SubfactPoset M) ≤ c :=
  bot_le

end Subfactors

end Papers.arxiv_1906_07886
