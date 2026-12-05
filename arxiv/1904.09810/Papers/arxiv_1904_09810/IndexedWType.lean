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

public import PaperLib.Computability.TypeTheory.SimpleType
public import Mathlib.Logic.Equiv.Defs

/-!
# Indexed W-types and Decidable Equality

This file formalizes indexed W-types, homotopy fibers, `Π`-compact types, retracts, and Jasper
Hugunin's constructive decidable-equality theorem for indexed W-types, together with concrete
examples on binary trees, `SimpleType`, and the PCF term fragment.

Every proof in this file is constructive and avoids `Classical.choice`.

## Main declarations

* `Papers.arxiv_1904_09810.IndexedWType`: the indexed W-type family
  `IndexedWType s t : I → Type (max u w)` with constructor `IndexedWType.sup`.
* `Papers.arxiv_1904_09810.IndexedWType.Fiber`: the homotopy fiber `{ x : X // f x = y }` with
  `IndexedWType.Fiber_def` and `IndexedWType.Fiber.ext`.
* `Papers.arxiv_1904_09810.IndexedWType.PiCompact`: `Π`-compact types and
  `IndexedWType.PiCompact.decidableForall`, with closure under empty, unit, coproduct
  (`IndexedWType.piCompactSum`), boolean, and retract types.
* `Papers.arxiv_1904_09810.IndexedWType.Retract` and
  `Papers.arxiv_1904_09810.IndexedWType.decidableEqOfRetract`: preservation of decidable equality
  under retracts.
* `Papers.arxiv_1904_09810.IndexedWType.sigma_mk_right_injective`,
  `Papers.arxiv_1904_09810.IndexedWType.subtrees`,
  `Papers.arxiv_1904_09810.IndexedWType.sup_right_injective`,
  `Papers.arxiv_1904_09810.IndexedWType.getFib`,
  `Papers.arxiv_1904_09810.IndexedWType.getFib_cast`, and
  `Papers.arxiv_1904_09810.IndexedWType.decidableTransportEq`: auxiliary constructions for
  Hugunin's theorem.
* `Papers.arxiv_1904_09810.IndexedWType.decidableEqOfFiber`: Hugunin's theorem deriving
  `DecidableEq (IndexedWType s t i)` from `Π`-compact arities and decidable equality on fibers of
  `t`.
* `Papers.arxiv_1904_09810.IndexedWType.decidableEqFiber` and
  `Papers.arxiv_1904_09810.IndexedWType.decidableEqOfDecidableEq`: specialization when the
  constructor type `A` has decidable equality.
* `Papers.arxiv_1904_09810.IndexedWType.BinaryTree`,
  `Papers.arxiv_1904_09810.IndexedWType.decidableEqBinaryTree`,
  `Papers.arxiv_1904_09810.IndexedWType.simpleTypeEquivBinaryTree`,
  `Papers.arxiv_1904_09810.IndexedWType.decidableEqSimpleTypeViaW`,
  `Papers.arxiv_1904_09810.IndexedWType.TermFragment`,
  `Papers.arxiv_1904_09810.IndexedWType.termFragmentEquiv`,
  `Papers.arxiv_1904_09810.IndexedWType.decidableEqTermFragment`,
  `Papers.arxiv_1904_09810.IndexedWType.LiteralTermFragment`, and
  `Papers.arxiv_1904_09810.IndexedWType.isEmpty_literalTermFragment_base_equiv`: concrete
  non-vacuity and PCF-fragment examples over `SimpleType`, together with the literal constant-`app`
  counterexample at base sort `ι` (`SimpleType.base`).

## Source correspondence

Formalizes Section 8.2 (`arxiv.tex:1863-2269`) of Tom de Jong,
*The Scott model of PCF in univalent type theory* (`arXiv:1904.09810v4`):

* Definition 62 (`arxiv.tex:1879`): `IndexedWType`.
* Example 63 (`arxiv.tex:1903`): `IndexedWType.TermFragment`, `IndexedWType.termFragmentEquiv`,
  `IndexedWType.LiteralTermFragment`, `IndexedWType.isEmpty_literalTermFragment_base_equiv`.
* Definition 64 (`arxiv.tex:1950`): `IndexedWType.PiCompact`.
* Example 65 (`arxiv.tex:1958`): `IndexedWType.piCompactPEmpty`, `IndexedWType.piCompactEmpty`,
  `IndexedWType.piCompactPUnit`, `IndexedWType.piCompactUnit`.
* Theorem 66 (`arxiv.tex:1972`): `IndexedWType.decidableEqFiber`,
  `IndexedWType.decidableEqOfDecidableEq`.
* Lemma 67 (`arxiv.tex:1988`): `IndexedWType.decidableTypeOfIff`, `IndexedWType.decidableTypeIff`.
* Definition 68 and Lemma 69 (`arxiv.tex:1997-2012`): `IndexedWType.Retract`,
  `IndexedWType.decidableEqOfRetract`.
* Lemma 70 (`arxiv.tex:2014`): `IndexedWType.piCompactSum`, `IndexedWType.piCompactBool`.
* Decidable equality for PCF types and the PCF fragment (`arxiv.tex:2038-2062`):
  `IndexedWType.retractSimpleTypeBinaryTree`, `IndexedWType.simpleTypeEquivBinaryTree`,
  `IndexedWType.decidableEqSimpleTypeViaW`, `IndexedWType.decidableEqTermFragment`.
* Definition 72 (`arxiv.tex:2074`): `IndexedWType.Fiber`.
* Theorem 73 (`arxiv.tex:2082`, Jasper Hugunin): `IndexedWType.decidableEqOfFiber`.
* Lemma 74 (`arxiv.tex:2116`): `IndexedWType.sigma_mk_right_injective`.
* Definition 75 (`arxiv.tex:2130`): `IndexedWType.subtrees`.
* Lemma 76 (`arxiv.tex:2144`): `IndexedWType.sup_right_injective`.
* Definition 77 (`arxiv.tex:2163`): `IndexedWType.getFib`.
* Lemma 78 (`arxiv.tex:2173`): `IndexedWType.getFib_cast`.
* Lemma 79 (`arxiv.tex:2188`): `IndexedWType.decidableTransportEq`.

## Implementation notes

* In the proof of Lemma 69 (`arxiv.tex:2007-2010`), the local names `r` and `s` are swapped
  relative to Definition 68 (`s : X → Y`, `r : Y → X`, `r (s x) = x`).
* In the proof of Lemma 76 (`arxiv.tex:2158`), the prose states that `\mathsf{fib}_t(i)` "is
  decidable" where the lemma hypothesis and Theorem 73 use decidable equality on each fiber.
* In Lean's type theory every type satisfies uniqueness of identity proofs (`Eq` is `Prop`-valued),
  so the set-level hypotheses on `X` in Lemma 74 and on `I` in Theorem 66, as well as the
  decidable-fiber hypothesis in Lemma 76, hold automatically and are omitted.
* In Section 8.2.1, Example 63 (`arxiv.tex:1903-1942`), clause (iii) prints
  `\mathsf{app}_{\sigma,\tau}` as a constant term of PCF object type
  `(\sigma \Rightarrow \tau) \Rightarrow \sigma \Rightarrow \tau` rather than the binary application
  constructor `T(\sigma \Rightarrow \tau) \to T(\sigma) \to T(\tau)`, whereas lines 1919–1938 encode
  binary application as an indexed W-type and line 1941 states `T(\sigma) \simeq W_{s,t}(\sigma)`.
  Under the literal clauses (`IndexedWType.LiteralTermFragment`), the base-sort family
  `LiteralTermFragment .base` is a subsingleton containing only `zero`, so no equivalence with
  `IndexedWType termFragmentSource termFragmentTarget .base` exists
  (`IndexedWType.isEmpty_literalTermFragment_base_equiv`). `IndexedWType.TermFragment` and
  `IndexedWType.termFragmentEquiv` formalize the repaired binary-application fragment matching
  Definition 31 (`arxiv.tex:1072-1110`).
-/

@[expose] public section

namespace Papers.arxiv_1904_09810

/-- Given a constructor type `A`, an index (sort) type `I`, an arity family `B : A → Type w`,
a source-sort map `s : (Σ a : A, B a) → I`, and a target-sort map `t : A → I`,
`IndexedWType s t i` is the indexed W-type of well-founded trees of sort `i`. -/
inductive IndexedWType.{u, v, w} {A : Type u} {I : Type v} {B : A → Type w}
    (s : (Σ a : A, B a) → I) (t : A → I) : I → Type (max u w)
  /-- Form a tree of sort `t a` from a constructor `a : A` and a family of subtrees `f` assigning
  to each argument label `b : B a` a tree of sort `s ⟨a, b⟩`. -/
  | sup (a : A) (f : (b : B a) → IndexedWType s t (s ⟨a, b⟩)) : IndexedWType s t (t a)

namespace IndexedWType

/-! ### Homotopy fibers -/

/-- The homotopy fiber of a map `f : X → Y` over a point `y : Y`, namely `{ x : X // f x = y }`. -/
def Fiber.{u, v} {X : Type u} {Y : Type v} (f : X → Y) (y : Y) : Type u :=
  { x : X // f x = y }

/-- Definitional unfolding of `Fiber f y`. -/
theorem Fiber_def.{u, v} {X : Type u} {Y : Type v} (f : X → Y) (y : Y) :
    Fiber f y = { x : X // f x = y } :=
  rfl

/-- Two points in `Fiber f y` are equal if their underlying elements of `X` are equal. -/
@[ext]
theorem Fiber.ext.{u, v} {X : Type u} {Y : Type v} {f : X → Y} {y : Y}
    {p q : Fiber f y} (h : p.1 = q.1) : p = q :=
  Subtype.ext h

/-! ### `Π`-compact types, decidable types, and retracts -/

/-- A type `X` is `PiCompact` (at universe `v`) if for every type family `Y : X → Type v`
that is pointwise decidable (`Y x ⊕ (Y x → Empty)`), the dependent product `∀ x, Y x` is
decidable. -/
def PiCompact.{u, v} (X : Type u) : Type (max u (v + 1)) :=
  ∀ (Y : X → Type v), (∀ x, Y x ⊕ (Y x → Empty)) → (∀ x, Y x) ⊕ ((∀ x, Y x) → Empty)

/-- Definitional unfolding of `PiCompact X`. -/
theorem PiCompact_def.{u, v} (X : Type u) :
    PiCompact.{u, v} X =
      (∀ (Y : X → Type v), (∀ x, Y x ⊕ (Y x → Empty)) → (∀ x, Y x) ⊕ ((∀ x, Y x) → Empty)) :=
  rfl

/-- If `X` is `PiCompact` at universe `0`, then universal quantification over `X` preserves
decidability of predicates `P : X → Prop`. -/
def PiCompact.decidableForall.{u} {X : Type u} (hX : PiCompact.{u, 0} X) {P : X → Prop}
    (hP : ∀ x, Decidable (P x)) : Decidable (∀ x, P x) :=
  match hX (fun x ↦ PLift (P x)) (fun x ↦
    match hP x with
    | .isTrue hp => .inl ⟨hp⟩
    | .isFalse hnp => .inr fun ⟨hp⟩ ↦ (hnp hp).elim) with
  | .inl h => .isTrue fun x ↦ (h x).down
  | .inr hn => .isFalse fun h ↦ (hn fun x ↦ ⟨h x⟩).elim

/-- The universe-polymorphic empty type `PEmpty` is vacuously `PiCompact`. -/
def piCompactPEmpty.{u, v} : PiCompact.{u, v} PEmpty :=
  fun _ _ ↦ .inl fun x ↦ PEmpty.elim x

/-- The empty type `Empty` is vacuously `PiCompact`. -/
def piCompactEmpty.{v} : PiCompact.{0, v} Empty :=
  fun _ _ ↦ .inl fun x ↦ Empty.elim x

/-- The universe-polymorphic unit type `PUnit` is `PiCompact`. -/
def piCompactPUnit.{u, v} : PiCompact.{u, v} PUnit :=
  fun _ hY ↦
    match hY PUnit.unit with
    | .inl y => .inl fun ⟨⟩ ↦ y
    | .inr hy => .inr fun f ↦ hy (f PUnit.unit)

/-- The unit type `Unit` is `PiCompact`. -/
def piCompactUnit.{v} : PiCompact.{0, v} Unit :=
  piCompactPUnit.{0, v}

/-- If `X` and `Y` are logically equivalent types and `X` is decidable, then `Y` is decidable. -/
def decidableTypeOfIff.{u, v} {X : Type u} {Y : Type v} (f : X → Y) (g : Y → X)
    (hX : X ⊕ (X → Empty)) : Y ⊕ (Y → Empty) :=
  match hX with
  | .inl x => .inl (f x)
  | .inr hx => .inr fun y ↦ hx (g y)

/-- Logically equivalent types are mutually decidable. -/
def decidableTypeIff.{u, v} {X : Type u} {Y : Type v} (f : X → Y) (g : Y → X) :
    ((X ⊕ (X → Empty)) → (Y ⊕ (Y → Empty))) ×
    ((Y ⊕ (Y → Empty)) → (X ⊕ (X → Empty))) :=
  ⟨decidableTypeOfIff f g, decidableTypeOfIff g f⟩

/-- The product of two decidable types is decidable. -/
def decidableTypeProd.{u, v} {X : Type u} {Y : Type v}
    (hX : X ⊕ (X → Empty)) (hY : Y ⊕ (Y → Empty)) :
    (X × Y) ⊕ (X × Y → Empty) :=
  match hX, hY with
  | .inl x, .inl y => .inl (x, y)
  | .inr hx, _ => .inr fun p ↦ hx p.1
  | _, .inr hy => .inr fun p ↦ hy p.2

/-- A retract witness exhibiting `Y` as a retract of `X`: a section `sectionMap : Y → X` and a
retraction `retraction : X → Y` satisfying `retraction (sectionMap y) = y` for all `y : Y`. -/
@[ext]
structure Retract.{u, v} (Y : Type u) (X : Type v) where
  /-- The section map `Y → X`. -/
  sectionMap : Y → X
  /-- The retraction map `X → Y`. -/
  retraction : X → Y
  /-- The left-inverse law `retraction (sectionMap y) = y`. -/
  left_inv : Function.LeftInverse retraction sectionMap

/-- Every equivalence `Y ≃ X` exhibits `Y` as a retract of `X`. -/
def Retract.ofEquiv.{u, v} {Y : Type u} {X : Type v} (e : Y ≃ X) : Retract Y X where
  sectionMap := e
  retraction := e.symm
  left_inv := e.left_inv

@[simp]
theorem Retract.ofEquiv_sectionMap.{u, v} {Y : Type u} {X : Type v} (e : Y ≃ X) (y : Y) :
    (Retract.ofEquiv e).sectionMap y = e y :=
  rfl

@[simp]
theorem Retract.ofEquiv_retraction.{u, v} {Y : Type u} {X : Type v} (e : Y ≃ X) (x : X) :
    (Retract.ofEquiv e).retraction x = e.symm x :=
  rfl

/-- If `Y` is a retract of a type `X` with decidable equality, then `Y` has decidable equality. -/
def decidableEqOfRetract.{u, v} {Y : Type u} {X : Type v} (r : Retract Y X) [DecidableEq X] :
    DecidableEq Y := fun a b ↦
  if h : r.sectionMap a = r.sectionMap b then
    .isTrue <| (r.left_inv a).symm.trans <| (congrArg r.retraction h).trans (r.left_inv b)
  else
    .isFalse fun hab ↦ h (congrArg r.sectionMap hab)

/-- `PiCompact` transfers to retracts: if `Y` is a retract of a `PiCompact` type `X`, then `Y`
is `PiCompact`. -/
def piCompactOfRetract.{u₁, u₂, v} {Y : Type u₁} {X : Type u₂} (r : Retract Y X)
    (hX : PiCompact.{u₂, v} X) : PiCompact.{u₁, v} Y :=
  fun F hF ↦
    match hX (fun x ↦ F (r.retraction x)) (fun x ↦ hF (r.retraction x)) with
    | .inl g => .inl fun y ↦ r.left_inv y ▸ g (r.sectionMap y)
    | .inr hg => .inr fun f ↦ hg fun x ↦ f (r.retraction x)

/-- The binary coproduct of two `PiCompact` types is `PiCompact`. -/
def piCompactSum.{u₁, u₂, v} {X : Type u₁} {Y : Type u₂}
    (hX : PiCompact.{u₁, v} X) (hY : PiCompact.{u₂, v} Y) :
    PiCompact.{max u₁ u₂, v} (X ⊕ Y) :=
  fun F hF ↦
    let hFX := hX (fun x ↦ F (.inl x)) (fun x ↦ hF (.inl x))
    let hFY := hY (fun y ↦ F (.inr y)) (fun y ↦ hF (.inr y))
    decidableTypeOfIff
      (fun ⟨fx, fy⟩ z ↦ Sum.casesOn z fx fy)
      (fun f ↦ ⟨fun x ↦ f (.inl x), fun y ↦ f (.inr y)⟩)
      (decidableTypeProd hFX hFY)

/-- The boolean type `Bool` is `PiCompact`. -/
def piCompactBool.{v} : PiCompact.{0, v} Bool :=
  piCompactOfRetract
    { sectionMap := fun b ↦ Bool.casesOn b (.inl ()) (.inr ())
      retraction := fun s ↦ Sum.casesOn s (fun _ ↦ false) (fun _ ↦ true)
      left_inv := fun b ↦ by cases b <;> rfl }
    (piCompactSum piCompactUnit piCompactUnit)

/-! ### Proof of Hugunin's theorem on decidable equality for indexed W-types -/

/-- Injectivity of the second projection of a dependent pair with fixed first component. Since
equality in Lean is `Prop`-valued, uniqueness of identity proofs holds for every type `X`. -/
theorem sigma_mk_right_injective.{u, v} {X : Type u} {Y : X → Type v} {x : X} {y y' : Y x}
    (h : (⟨x, y⟩ : Sigma Y) = ⟨x, y'⟩) : y = y' := by
  cases h
  rfl

section Hugunin

universe u v w

variable {A : Type u} {I : Type v} {B : A → Type w}
  {s : (Σ a : A, B a) → I} {t : A → I}

/-- Decompose an indexed W-tree of sort `i` into its root constructor fiber element in `Fiber t i`
and its family of immediate subtrees. -/
def subtrees {i : I} :
    IndexedWType s t i → Σ p : Fiber t i, (b : B p.1) → IndexedWType s t (s ⟨p.1, b⟩)
  | .sup a f => ⟨⟨a, rfl⟩, f⟩

@[simp]
theorem subtrees_sup (a : A) (f : (b : B a) → IndexedWType s t (s ⟨a, b⟩)) :
    subtrees (IndexedWType.sup a f : IndexedWType s t (t a)) = ⟨⟨a, rfl⟩, f⟩ :=
  rfl

/-- Equality of two indexed W-trees with the same root constructor `a` implies equality of their
subtree families. -/
theorem sup_right_injective {a : A}
    {f g : (b : B a) → IndexedWType s t (s ⟨a, b⟩)}
    (h : (IndexedWType.sup a f : IndexedWType s t (t a)) = IndexedWType.sup a g) :
    f = g := by
  have hsub :
      subtrees (IndexedWType.sup a f : IndexedWType s t (t a)) =
        subtrees (IndexedWType.sup a g) :=
    congrArg subtrees h
  exact sigma_mk_right_injective hsub

/-- Extract the root constructor of an indexed W-tree of sort `i` as an element of `Fiber t i`. -/
def getFib {i : I} : IndexedWType s t i → Fiber t i
  | .sup a _ => ⟨a, rfl⟩

@[simp]
theorem getFib_sup (a : A) (f : (b : B a) → IndexedWType s t (s ⟨a, b⟩)) :
    getFib (IndexedWType.sup a f : IndexedWType s t (t a)) = ⟨a, rfl⟩ :=
  rfl

/-- Extracting the root fiber commutes with transporting an indexed W-tree along an index path
`p : i = j`. -/
theorem getFib_cast {i j : I} (p : i = j) (w : IndexedWType s t i) :
    getFib (p ▸ w) = ⟨(getFib w).1, (getFib w).2.trans p⟩ := by
  cases p
  rfl

/-- Transported equality `p ▸ u = v` between indexed W-trees along any index path `p : i = j` is
decidable whenever every arity type `B a` is `PiCompact` and every fiber `Fiber t k` has decidable
equality. -/
def decidableTransportEq (hB : ∀ a, PiCompact.{w, 0} (B a))
    (hf : ∀ k, DecidableEq (Fiber t k))
    {i : I} (u : IndexedWType s t i) {j : I} (p : i = j) (v : IndexedWType s t j) :
    Decidable (p ▸ u = v) :=
  match i, u, j, v, p with
  | _, .sup a f, _, .sup a' f', p =>
    let ih : ∀ (b : B a) {j' : I} (p' : s ⟨a, b⟩ = j') (v' : IndexedWType s t j'),
        Decidable (p' ▸ f b = v') :=
      fun b _ p' v' ↦ decidableTransportEq hB hf (f b) p' v'
    match hf (t a') ⟨a', rfl⟩ ⟨a, p⟩ with
    | .isFalse hne =>
      .isFalse fun h ↦ by
        have hfib : (⟨a, p⟩ : Fiber t (t a')) = ⟨a', rfl⟩ :=
          (getFib_cast p (.sup a f)).symm.trans (congrArg getFib h)
        exact hne hfib.symm
    | .isTrue heq => by
      have ha : a' = a := congrArg Subtype.val heq
      cases ha
      match PiCompact.decidableForall (hB a) (fun b ↦ ih b rfl (f' b)) with
      | .isTrue hfg =>
        exact .isTrue (congrArg (IndexedWType.sup a) (funext hfg))
      | .isFalse hfg =>
        exact .isFalse fun h ↦ hfg fun b ↦ congrFun (sup_right_injective h) b

/-- Jasper Hugunin's theorem: if every arity type `B a` is `PiCompact` and every fiber `Fiber t k`
has decidable equality, then `IndexedWType s t i` has decidable equality for every `i : I`. -/
def decidableEqOfFiber (hB : ∀ a, PiCompact.{w, 0} (B a))
    (hf : ∀ k, DecidableEq (Fiber t k)) (i : I) :
    DecidableEq (IndexedWType s t i) :=
  fun u v ↦ decidableTransportEq hB hf u rfl v

/-- If `A` has decidable equality, then for any `t : A → I` and `i : I`, the fiber `Fiber t i`
has decidable equality. -/
def decidableEqFiber [DecidableEq A] (t : A → I) (i : I) :
    DecidableEq (Fiber t i) := fun ⟨a, _⟩ ⟨a', _⟩ ↦
  if h : a = a' then
    .isTrue (Fiber.ext h)
  else
    .isFalse fun hab ↦ h (congrArg Subtype.val hab)

/-- If the constructor type `A` has decidable equality and every arity type `B a` is `PiCompact`,
then `IndexedWType s t i` has decidable equality for every `i : I`. -/
def decidableEqOfDecidableEq [DecidableEq A] (hB : ∀ a, PiCompact.{w, 0} (B a)) (i : I) :
    DecidableEq (IndexedWType s t i) :=
  decidableEqOfFiber hB (decidableEqFiber t) i

end Hugunin

/-! ### Concrete benchmark example: binary trees -/

/-- Arity family for binary trees: leaves (`Sum.inl ()`) have arity `Empty` and internal nodes
(`Sum.inr ()`) have arity `Bool`. -/
def binaryTreeArity : Unit ⊕ Unit → Type
  | .inl () => Empty
  | .inr () => Bool

/-- Source-sort map for binary trees into `Unit`. -/
def binaryTreeSource : (Σ a : Unit ⊕ Unit, binaryTreeArity a) → Unit :=
  fun _ ↦ ()

/-- Target-sort map for binary trees into `Unit`. -/
def binaryTreeTarget : Unit ⊕ Unit → Unit :=
  fun _ ↦ ()

/-- Unlabelled binary trees realized as an indexed W-type over `Unit` with constructor type
`Unit ⊕ Unit` and arities `Empty` (leaf) and `Bool` (internal node). -/
abbrev BinaryTree : Type :=
  IndexedWType binaryTreeSource binaryTreeTarget ()

/-- A leaf in `BinaryTree`. -/
def BinaryTree.leaf : BinaryTree :=
  IndexedWType.sup (s := binaryTreeSource) (t := binaryTreeTarget) (Sum.inl ()) fun e ↦
    Empty.elim e

/-- An internal binary node in `BinaryTree` with left child `l` and right child `r`. -/
def BinaryTree.node (l r : BinaryTree) : BinaryTree :=
  IndexedWType.sup (s := binaryTreeSource) (t := binaryTreeTarget) (Sum.inr ()) fun b ↦
    Bool.casesOn b l r

/-- Every arity type of `BinaryTree` is `PiCompact`. -/
def piCompactBinaryTreeArity (a : Unit ⊕ Unit) : PiCompact.{0, 0} (binaryTreeArity a) :=
  match a with
  | .inl () => piCompactEmpty
  | .inr () => piCompactBool

/-- `BinaryTree` has constructive decidable equality via `decidableEqOfDecidableEq`. -/
def decidableEqBinaryTree : DecidableEq BinaryTree :=
  decidableEqOfDecidableEq piCompactBinaryTreeArity ()

/-- Sanity check (non-vacuity): `BinaryTree.leaf` is distinct from `BinaryTree.node leaf leaf`. -/
theorem binaryTree_leaf_ne_node :
    BinaryTree.leaf ≠ BinaryTree.node BinaryTree.leaf BinaryTree.leaf := by
  intro h
  have hfib : getFib BinaryTree.leaf = getFib (BinaryTree.node BinaryTree.leaf BinaryTree.leaf) :=
    congrArg getFib h
  have ha : (Sum.inl () : Unit ⊕ Unit) = Sum.inr () := congrArg Subtype.val hfib
  cases ha

/-- Sanity check (asymmetry): left-nested and right-nested three-leaf trees are distinct. -/
theorem binaryTree_node_asymmetric :
    BinaryTree.node BinaryTree.leaf (BinaryTree.node BinaryTree.leaf BinaryTree.leaf) ≠
      BinaryTree.node (BinaryTree.node BinaryTree.leaf BinaryTree.leaf) BinaryTree.leaf := by
  intro h
  have hsub := congrFun (sup_right_injective h) false
  exact binaryTree_leaf_ne_node hsub

/-- Computational benchmark (positive): `decidableEqBinaryTree` decides equal trees as `true`. -/
theorem decidableEq_binaryTree_node_self :
    @decide (BinaryTree.node BinaryTree.leaf BinaryTree.leaf =
      BinaryTree.node BinaryTree.leaf BinaryTree.leaf)
      (decidableEqBinaryTree _ _) = true :=
  rfl

/-- Computational benchmark (negative): `decidableEqBinaryTree` decides distinct trees as
`false`. -/
theorem decidableEq_binaryTree_asymmetric_false :
    @decide (BinaryTree.node BinaryTree.leaf (BinaryTree.node BinaryTree.leaf BinaryTree.leaf) =
      BinaryTree.node (BinaryTree.node BinaryTree.leaf BinaryTree.leaf) BinaryTree.leaf)
      (decidableEqBinaryTree _ _) = false :=
  rfl

/-! ### Example: PCF types (`SimpleType`) and the term fragment as indexed W-types -/

/-- Embed a PCF simple type (`SimpleType`) into the indexed W-type `BinaryTree`. -/
def simpleTypeToBinaryTree : SimpleType → BinaryTree
  | .base => BinaryTree.leaf
  | .arrow σ τ => BinaryTree.node (simpleTypeToBinaryTree σ) (simpleTypeToBinaryTree τ)

@[simp]
theorem simpleTypeToBinaryTree_base :
    simpleTypeToBinaryTree .base = BinaryTree.leaf :=
  rfl

@[simp]
theorem simpleTypeToBinaryTree_arrow (σ τ : SimpleType) :
    simpleTypeToBinaryTree (.arrow σ τ) =
      BinaryTree.node (simpleTypeToBinaryTree σ) (simpleTypeToBinaryTree τ) :=
  rfl

/-- Decode an indexed W-tree of binary-tree signature at any unit index `u : Unit` back to
`SimpleType`. -/
def binaryTreeToSimpleTypeOfIndex {u : Unit} :
    IndexedWType binaryTreeSource binaryTreeTarget u → SimpleType
  | .sup (Sum.inl ()) _ => .base
  | .sup (Sum.inr ()) g =>
    .arrow (binaryTreeToSimpleTypeOfIndex (g false)) (binaryTreeToSimpleTypeOfIndex (g true))

/-- Decode an element of `BinaryTree` back to `SimpleType`. -/
def binaryTreeToSimpleType (t : BinaryTree) : SimpleType :=
  binaryTreeToSimpleTypeOfIndex t

@[simp]
theorem binaryTreeToSimpleType_leaf :
    binaryTreeToSimpleType BinaryTree.leaf = .base :=
  rfl

@[simp]
theorem binaryTreeToSimpleType_node (l r : BinaryTree) :
    binaryTreeToSimpleType (BinaryTree.node l r) =
      .arrow (binaryTreeToSimpleType l) (binaryTreeToSimpleType r) :=
  rfl

@[simp]
theorem binaryTreeToSimpleType_simpleTypeToBinaryTree (σ : SimpleType) :
    binaryTreeToSimpleType (simpleTypeToBinaryTree σ) = σ := by
  induction σ with
  | base => rfl
  | arrow σ τ ihσ ihτ => exact congrArg₂ SimpleType.arrow ihσ ihτ

private theorem simpleTypeToBinaryTree_binaryTreeToSimpleType_aux {u : Unit}
    (t : IndexedWType binaryTreeSource binaryTreeTarget u) :
    match u, t with
    | (), t => simpleTypeToBinaryTree (binaryTreeToSimpleType t) = t := by
  induction t with
  | sup a g ih =>
    rcases a with ⟨⟩ | ⟨⟩
    · exact congrArg
        (IndexedWType.sup (s := binaryTreeSource) (t := binaryTreeTarget) (Sum.inl ()))
        (funext fun e ↦ Empty.elim e)
    · refine congrArg
        (IndexedWType.sup (s := binaryTreeSource) (t := binaryTreeTarget) (Sum.inr ()))
        (funext fun b ↦ ?_)
      cases b
      · exact ih false
      · exact ih true

@[simp]
theorem simpleTypeToBinaryTree_binaryTreeToSimpleType (t : BinaryTree) :
    simpleTypeToBinaryTree (binaryTreeToSimpleType t) = t :=
  simpleTypeToBinaryTree_binaryTreeToSimpleType_aux t

/-- Retract witness exhibiting `SimpleType` as a retract of `BinaryTree`. -/
def retractSimpleTypeBinaryTree : Retract SimpleType BinaryTree where
  sectionMap := simpleTypeToBinaryTree
  retraction := binaryTreeToSimpleType
  left_inv := binaryTreeToSimpleType_simpleTypeToBinaryTree

@[simp]
theorem retractSimpleTypeBinaryTree_sectionMap (σ : SimpleType) :
    retractSimpleTypeBinaryTree.sectionMap σ = simpleTypeToBinaryTree σ :=
  rfl

@[simp]
theorem retractSimpleTypeBinaryTree_retraction (t : BinaryTree) :
    retractSimpleTypeBinaryTree.retraction t = binaryTreeToSimpleType t :=
  rfl

/-- Type equivalence between `SimpleType` and `BinaryTree`. -/
def simpleTypeEquivBinaryTree : SimpleType ≃ BinaryTree where
  toFun := simpleTypeToBinaryTree
  invFun := binaryTreeToSimpleType
  left_inv := binaryTreeToSimpleType_simpleTypeToBinaryTree
  right_inv := simpleTypeToBinaryTree_binaryTreeToSimpleType

@[simp]
theorem simpleTypeEquivBinaryTree_apply (σ : SimpleType) :
    simpleTypeEquivBinaryTree σ = simpleTypeToBinaryTree σ :=
  rfl

@[simp]
theorem simpleTypeEquivBinaryTree_symm_apply (t : BinaryTree) :
    simpleTypeEquivBinaryTree.symm t = binaryTreeToSimpleType t :=
  rfl

/-- Constructive decidable equality for PCF types (`SimpleType`), derived purely via retraction
into `BinaryTree` and Hugunin's theorem on indexed W-types. -/
def decidableEqSimpleTypeViaW : DecidableEq SimpleType :=
  @decidableEqOfRetract SimpleType BinaryTree retractSimpleTypeBinaryTree decidableEqBinaryTree

/-- The fragment `T` of PCF terms over `SimpleType` generated by `zero`, `succ`, and typed binary
application. -/
inductive TermFragment : SimpleType → Type
  /-- The numeral zero of base type `ι` (`SimpleType.base`). -/
  | zero : TermFragment .base
  /-- The successor constant of type `ι ⇒ ι`. -/
  | succ : TermFragment (.arrow .base .base)
  /-- Typed application of a term of type `σ ⇒ τ` to a term of type `σ`. -/
  | app {σ τ : SimpleType} : TermFragment (.arrow σ τ) → TermFragment σ → TermFragment τ

/-- Constructor type `(Unit ⊕ Unit) ⊕ (SimpleType × SimpleType)` encoding `TermFragment`. -/
abbrev TermFragmentCode : Type :=
  (Unit ⊕ Unit) ⊕ (SimpleType × SimpleType)

/-- Arity family for the indexed W-type encoding of `TermFragment`. -/
def termFragmentArity : TermFragmentCode → Type
  | .inl _ => Empty
  | .inr _ => Unit ⊕ Unit

/-- Target-sort map for the indexed W-type encoding of `TermFragment`. -/
def termFragmentTarget : TermFragmentCode → SimpleType
  | .inl (.inl ()) => .base
  | .inl (.inr ()) => .arrow .base .base
  | .inr (_, τ) => τ

/-- Source-sort map for the indexed W-type encoding of `TermFragment`. -/
def termFragmentSource : (Σ a : TermFragmentCode, termFragmentArity a) → SimpleType
  | ⟨.inl _, e⟩ => Empty.elim e
  | ⟨.inr (σ, τ), .inl ()⟩ => .arrow σ τ
  | ⟨.inr (σ, _), .inr ()⟩ => σ

/-- Encoding a term of `TermFragment σ` as an indexed W-tree of sort `σ`. -/
def termFragmentToW {σ : SimpleType} :
    TermFragment σ → IndexedWType termFragmentSource termFragmentTarget σ
  | .zero =>
    IndexedWType.sup (s := termFragmentSource) (t := termFragmentTarget)
      (Sum.inl (Sum.inl ())) fun e ↦ Empty.elim e
  | .succ =>
    IndexedWType.sup (s := termFragmentSource) (t := termFragmentTarget)
      (Sum.inl (Sum.inr ())) fun e ↦ Empty.elim e
  | .app (σ := σ') (τ := τ') f x =>
    IndexedWType.sup (s := termFragmentSource) (t := termFragmentTarget)
      (Sum.inr (σ', τ')) fun b ↦
        Sum.casesOn b (fun _ ↦ termFragmentToW f) (fun _ ↦ termFragmentToW x)

/-- Decoding an indexed W-tree of sort `σ` back to `TermFragment σ`. -/
def termFragmentOfW {σ : SimpleType} :
    IndexedWType termFragmentSource termFragmentTarget σ → TermFragment σ
  | .sup (Sum.inl (Sum.inl ())) _ => .zero
  | .sup (Sum.inl (Sum.inr ())) _ => .succ
  | .sup (Sum.inr (_, _)) g =>
    .app (termFragmentOfW (g (Sum.inl ()))) (termFragmentOfW (g (Sum.inr ())))

/-- Type equivalence between `TermFragment σ` and its indexed W-type encoding. -/
def termFragmentEquiv (σ : SimpleType) :
    TermFragment σ ≃ IndexedWType termFragmentSource termFragmentTarget σ where
  toFun := termFragmentToW
  invFun := termFragmentOfW
  left_inv t := by
    induction t with
    | zero => rfl
    | succ => rfl
    | app f x ihf ihx => exact congrArg₂ TermFragment.app ihf ihx
  right_inv w := by
    induction w with
    | sup a g ih =>
      rcases a with ⟨⟨⟩ | ⟨⟩⟩ | ⟨σ', τ'⟩
      · exact congrArg
          (IndexedWType.sup (s := termFragmentSource) (t := termFragmentTarget)
            (Sum.inl (Sum.inl ())))
          (funext fun e ↦ Empty.elim e)
      · exact congrArg
          (IndexedWType.sup (s := termFragmentSource) (t := termFragmentTarget)
            (Sum.inl (Sum.inr ())))
          (funext fun e ↦ Empty.elim e)
      · refine congrArg
          (IndexedWType.sup (s := termFragmentSource) (t := termFragmentTarget)
            (Sum.inr (σ', τ')))
          (funext fun b ↦ ?_)
        rcases b with ⟨⟩ | ⟨⟩
        · exact ih (Sum.inl ())
        · exact ih (Sum.inr ())

@[simp]
theorem termFragmentEquiv_apply (σ : SimpleType) (t : TermFragment σ) :
    termFragmentEquiv σ t = termFragmentToW t :=
  rfl

@[simp]
theorem termFragmentEquiv_symm_apply (σ : SimpleType)
    (w : IndexedWType termFragmentSource termFragmentTarget σ) :
    (termFragmentEquiv σ).symm w = termFragmentOfW w :=
  rfl

/-- Every arity type of `TermFragmentCode` is `PiCompact`. -/
def piCompactTermFragmentArity (a : TermFragmentCode) :
    PiCompact.{0, 0} (termFragmentArity a) :=
  match a with
  | .inl _ => piCompactEmpty
  | .inr _ => piCompactSum piCompactUnit piCompactUnit

/-- The PCF term fragment `TermFragment σ` has constructive decidable equality for every
`σ : SimpleType`. -/
def decidableEqTermFragment (σ : SimpleType) : DecidableEq (TermFragment σ) :=
  let _ : DecidableEq TermFragmentCode :=
    @instDecidableEqSum _ _ inferInstance
      (@instDecidableEqProd _ _ decidableEqSimpleTypeViaW decidableEqSimpleTypeViaW)
  let _ : DecidableEq (IndexedWType termFragmentSource termFragmentTarget σ) :=
    decidableEqOfDecidableEq piCompactTermFragmentArity σ
  decidableEqOfRetract (Retract.ofEquiv (termFragmentEquiv σ))

/-- Computational benchmark (negative): `zero` and `succ zero` are constructively decided to be
unequal by `decidableEqTermFragment`. -/
theorem decidableEq_termFragment_zero_ne_one :
    @decide (TermFragment.zero = TermFragment.app TermFragment.succ TermFragment.zero)
      (decidableEqTermFragment .base _ _) = false :=
  rfl

/-- Computational benchmark (positive): `succ zero = succ zero` is constructively decided as
`true` by `decidableEqTermFragment`. -/
theorem decidableEq_termFragment_one_eq_one :
    @decide (TermFragment.app TermFragment.succ TermFragment.zero =
      TermFragment.app TermFragment.succ TermFragment.zero)
      (decidableEqTermFragment .base _ _) = true :=
  rfl

/-- The indexed family over `SimpleType` literally specified by the constant-`app` clauses for the
PCF fragment, where `app σ τ` is a constant of object type `(σ ⇒ τ) ⇒ σ ⇒ τ` rather than a binary
application constructor. -/
inductive LiteralTermFragment : SimpleType → Type
  /-- The numeral zero of base type `ι` (`SimpleType.base`). -/
  | zero : LiteralTermFragment .base
  /-- The successor constant of type `ι ⇒ ι`. -/
  | succ : LiteralTermFragment (.arrow .base .base)
  /-- Constant combinator of object type `(σ ⇒ τ) ⇒ σ ⇒ τ` for types `σ` and `τ`. -/
  | app (σ τ : SimpleType) : LiteralTermFragment (.arrow (.arrow σ τ) (.arrow σ τ))

/-- At base sort `ι` (`SimpleType.base`), `LiteralTermFragment .base` has at most one inhabitant
(`zero`), since both `succ` and `app σ τ` inhabit arrow sorts. -/
instance instSubsingletonLiteralTermFragmentBase :
    Subsingleton (LiteralTermFragment .base) where
  allEq a b := by
    cases a
    cases b
    rfl

/-- No type equivalence exists between `LiteralTermFragment .base` and the indexed W-type
`IndexedWType termFragmentSource termFragmentTarget .base`, because `LiteralTermFragment .base`
is a subsingleton whereas the indexed W-type distinguishes the encodings of `zero` and
`app succ zero`. -/
theorem isEmpty_literalTermFragment_base_equiv :
    IsEmpty (LiteralTermFragment .base ≃
      IndexedWType termFragmentSource termFragmentTarget .base) :=
  ⟨fun e ↦ by
    have hw :
        termFragmentToW TermFragment.zero =
          termFragmentToW (TermFragment.app TermFragment.succ TermFragment.zero) :=
      e.symm.injective (Subsingleton.elim _ _)
    have ht :
        TermFragment.zero = TermFragment.app TermFragment.succ TermFragment.zero :=
      (termFragmentEquiv .base).injective hw
    nomatch ht⟩

end IndexedWType

end Papers.arxiv_1904_09810
