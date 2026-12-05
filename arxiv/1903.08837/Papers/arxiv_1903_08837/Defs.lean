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

public import PaperLib.Order.Frame.CompactRegular
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.Topology.ContinuousMap.T0Sierpinski
public import Mathlib.Topology.Sets.VietorisTopology

/-!
# Shared Definitions for Coalgebraic Geometric Logic

Defines the core topological spaces (`Sierpinski`, `IndiscreteTwo`, `CompHausProp`), set-level
coalgebraic preliminaries (`SetD`, `setDFunctor`, `KripkeFrame`, `PowerFunctor`,
`SetPredLifting`, `SetML`, `SetModel`), geometric logic (`GL`), open predicate liftings
(`OpenPredLifting`), geometric modal signatures (`GeometricModalSig`), geometric modal
languages (`GML`, `CoherentGML`), geometric models (`GeometricModel`), and modal/behavioral
equivalence for `arXiv:1903.08837`.
-/

public section

namespace Papers.arxiv_1903_08837

open CategoryTheory TopologicalSpace

universe u u' v' u_Φ w v

/-! ### Topological spaces: Sierpinski, indiscrete two-point space, and compact Hausdorff -/

section Spaces

/-- The Sierpinski space in universe `u`, represented on `ULift.{u} Bool` with `{true}` open. -/
@[ext]
structure Sierpinski : Type u where
  /-- Underlying lifted Boolean value. -/
  val : ULift.{u} Bool

instance instTopologicalSpaceSierpinski : TopologicalSpace (Sierpinski.{u}) :=
  sierpinskiSpace.induced (fun s : Sierpinski.{u} ↦ s.val.down = true)

theorem continuous_sierpinski_iff {X : Type*} [TopologicalSpace X] {f : X → Sierpinski.{u}} :
    Continuous f ↔ IsOpen {x : X | (f x).val.down = true} := by
  rw [continuous_induced_rng, continuous_Prop]
  rfl

/-- Canonical `TopCat` object for `Sierpinski`. -/
@[expose] noncomputable def sierpinskiTop : TopCat.{u} :=
  TopCat.of (Sierpinski.{u})

/-- The nontrivial open singleton `{true}` in `Sierpinski`. -/
@[expose] def sierpinskiTrue : Opens (Sierpinski.{u}) :=
  ⟨{s : Sierpinski.{u} | s.val.down = true}, by
    rw [isOpen_induced_iff]
    exact ⟨{True}, isOpen_singleton_true, by ext s; simp⟩⟩

@[simp]
theorem mem_sierpinskiTrue (s : Sierpinski.{u}) :
    s ∈ (sierpinskiTrue.{u} : Opens (Sierpinski.{u})) ↔ s.val.down = true := Iff.rfl

/-- Continuous characteristic map `X → Sierpinski` of an open set `U`. -/
@[expose] noncomputable def charOpen {X : Type*} [TopologicalSpace X] (U : Opens X) :
    C(X, Sierpinski.{u}) where
  toFun x := by classical exact ⟨ULift.up (decide (x ∈ U))⟩
  continuous_toFun := by
    rw [continuous_sierpinski_iff]
    simpa [decide_eq_true_eq] using U.isOpen

@[simp]
theorem charOpen_apply {X : Type*} [TopologicalSpace X] (U : Opens X) (x : X) :
    ((charOpen.{u} U x).val.down = true) ↔ x ∈ U := by
  simp [charOpen]

theorem preimage_charOpen_sierpinskiTrue {X : Type*} [TopologicalSpace X] (U : Opens X) :
    charOpen.{u} U ⁻¹' (sierpinskiTrue.{u} : Set (Sierpinski.{u})) = (U : Set X) := by
  ext x; simp

/-- The `n`-fold power `Sierpinski ^ n` in `TopCat.{u}`. -/
@[expose] noncomputable def sierpinskiPowTop (n : ℕ) : TopCat.{u} :=
  TopCat.of (Fin n → Sierpinski.{u})

/-- Characteristic tuple `X → (Fin n → Sierpinski)` of `n` opens. -/
@[expose] noncomputable def charOpenTuple {X : Type*} [TopologicalSpace X] {n : ℕ}
    (a : Fin n → Opens X) : C(X, Fin n → Sierpinski.{u}) where
  toFun x i := charOpen.{u} (a i) x
  continuous_toFun := continuous_pi fun i ↦ (charOpen.{u} (a i)).continuous

@[simp]
theorem charOpenTuple_apply {X : Type*} [TopologicalSpace X] {n : ℕ}
    (a : Fin n → Opens X) (x : X) (i : Fin n) :
    charOpenTuple.{u} a x i = charOpen.{u} (a i) x := rfl

/-- The two-point space in universe `u` with the trivial (indiscrete) topology. -/
@[ext]
structure IndiscreteTwo : Type u where
  /-- Underlying lifted Boolean value. -/
  val : ULift.{u} Bool

instance instTopologicalSpaceIndiscreteTwo : TopologicalSpace (IndiscreteTwo.{u}) := ⊤

/-- Canonical `TopCat` object for `IndiscreteTwo`. -/
@[expose] def indiscreteTwoTop : TopCat.{u} :=
  TopCat.of (IndiscreteTwo.{u})

/-- The `n`-fold power `IndiscreteTwo ^ n` in `TopCat.{u}`. -/
@[expose] def indiscreteTwoPowTop (n : ℕ) : TopCat.{u} :=
  TopCat.of (Fin n → IndiscreteTwo.{u})

/-- Characteristic map into `IndiscreteTwo` for an arbitrary subset `s : Set X`. -/
@[expose] noncomputable def charSet {X : Type*} [TopologicalSpace X] (s : Set X) :
    C(X, IndiscreteTwo.{u}) where
  toFun x := by classical exact ⟨ULift.up (decide (x ∈ s))⟩
  continuous_toFun := continuous_top

@[simp]
theorem charSet_apply {X : Type*} [TopologicalSpace X] (s : Set X) (x : X) :
    ((charSet.{u} s x).val.down = true) ↔ x ∈ s := by
  simp [charSet]

/-- Characteristic tuple into `Fin n → IndiscreteTwo` for `n` arbitrary subsets. -/
@[expose] noncomputable def charSetTuple {X : Type*} [TopologicalSpace X] {n : ℕ}
    (a : Fin n → Set X) : C(X, Fin n → IndiscreteTwo.{u}) where
  toFun x i := charSet.{u} (a i) x
  continuous_toFun := continuous_pi fun _ ↦ continuous_top

@[simp]
theorem charSetTuple_apply {X : Type*} [TopologicalSpace X] {n : ℕ}
    (a : Fin n → Set X) (x : X) (i : Fin n) :
    charSetTuple.{u} a x i = charSet.{u} (a i) x := rfl

/-- Continuous identity bijection `Sierpinski → IndiscreteTwo`. -/
@[expose] def sierpinskiToTwo : C(Sierpinski.{u}, IndiscreteTwo.{u}) where
  toFun x := ⟨x.val⟩
  continuous_toFun := continuous_top

@[simp]
theorem sierpinskiToTwo_apply (x : Sierpinski.{u}) :
    sierpinskiToTwo x = ⟨x.val⟩ := rfl

theorem sierpinskiToTwo_bijective : Function.Bijective (sierpinskiToTwo.{u}) :=
  ⟨fun _ _ h ↦ by ext1; exact congrArg IndiscreteTwo.val h,
   fun y ↦ ⟨⟨y.val⟩, rfl⟩⟩

/-- Product map `(Fin n → Sierpinski) → (Fin n → IndiscreteTwo)`. -/
@[expose] def sierpinskiPowToTwo (n : ℕ) :
    C(Fin n → Sierpinski.{u}, Fin n → IndiscreteTwo.{u}) where
  toFun f i := sierpinskiToTwo (f i)
  continuous_toFun := continuous_pi fun _ ↦ continuous_top

@[simp]
theorem sierpinskiPowToTwo_apply {n : ℕ} (f : Fin n → Sierpinski.{u}) (i : Fin n) :
    sierpinskiPowToTwo n f i = sierpinskiToTwo (f i) := rfl

theorem sierpinskiPowToTwo_bijective (n : ℕ) :
    Function.Bijective (sierpinskiPowToTwo.{u} n) :=
  ⟨fun _ _ h ↦ funext fun i ↦ sierpinskiToTwo_bijective.1 (congrFun h i),
   fun g ↦ ⟨fun i ↦ ⟨(g i).val⟩, funext fun _ ↦ rfl⟩⟩

theorem sierpinskiPowToTwo_comp_charOpenTuple {X : Type*} [TopologicalSpace X] {n : ℕ}
    (a : Fin n → Opens X) :
    (sierpinskiPowToTwo.{u} n : _) ∘ charOpenTuple.{u} a =
      charSetTuple.{u} (fun i ↦ (a i : Set X)) := by
  ext x i; rfl

/-- Compact Hausdorff property on `TopCat`. -/
@[expose] def CompHausProp : ObjectProperty TopCat.{u} :=
  fun X ↦ CompactSpace X ∧ T2Space X

end Spaces

/-! ### Preliminaries: Set functors, Kripke frames, monotone frames, and set predicate liftings -/

section SetCoalgebra

/-- Covariant powerset endofunctor on `Type u`. -/
@[expose] def powerFunctor : Type u ⥤ Type u where
  obj X := Set X
  map f := TypeCat.ofHom fun s ↦ f '' s
  map_id _ := by ext s; simp
  map_comp _ _ := by ext s; simp [Set.image_image]

@[simp] theorem powerFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (s : Set X) :
    powerFunctor.map f s = f '' s := rfl

/-- Kripke frame `(X, R)` with accessibility relation `R ⊆ X × X`. -/
@[ext]
structure KripkeFrame : Type (u + 1) where
  /-- State space. -/
  X : Type u
  /-- Accessibility relation as a subset of `X × X`. -/
  relSet : Set (X × X)

/-- Accessibility relation `F.rel x y` on a Kripke frame `F`. -/
@[expose] def KripkeFrame.rel (F : KripkeFrame.{u}) (x y : F.X) : Prop :=
  (x, y) ∈ F.relSet

/-- Unfolding characterization of `KripkeFrame.rel`. -/
theorem KripkeFrame.rel_iff (F : KripkeFrame.{u}) (x y : F.X) :
    F.rel x y ↔ (x, y) ∈ F.relSet := Iff.rfl

/-- Bounded morphism between Kripke frames. -/
@[ext]
structure KripkeHom (F₁ F₂ : KripkeFrame.{u}) : Type u where
  /-- Underlying map. -/
  toFun : F₁.X → F₂.X
  /-- Forth condition. -/
  forth : ∀ x y, F₁.rel x y → F₂.rel (toFun x) (toFun y)
  /-- Back condition. -/
  back : ∀ x y', F₂.rel (toFun x) y' → ∃ y, F₁.rel x y ∧ toFun y = y'

/-- Monotone neighborhood collections over `X`: upward-closed families of subsets of `X`. -/
@[ext]
structure SetD (X : Type u) : Type u where
  /-- Underlying family of neighborhoods. -/
  carrier : Set (Set X)
  /-- Upward closure under subset inclusion. -/
  isUpper : IsUpperSet carrier

instance instSetLikeSetD (X : Type u) : SetLike (SetD X) (Set X) where
  coe W := W.carrier
  coe_injective := by intro ⟨_, _⟩ ⟨_, _⟩ h; congr

@[simp]
theorem mem_setD_mk {X : Type u} {carrier : Set (Set X)} {h} {s : Set X} :
    s ∈ (⟨carrier, h⟩ : SetD X) ↔ s ∈ carrier := Iff.rfl

theorem SetD.mem_of_subset {X : Type u} {W : SetD X} {a b : Set X}
    (ha : a ∈ W) (hab : a ⊆ b) : b ∈ W :=
  W.isUpper hab ha

/-- Covariant monotone neighborhood functor `SetD : Type u ⥤ Type u`. -/
@[expose] def setDFunctor : Type u ⥤ Type u where
  obj X := SetD X
  map f := TypeCat.ofHom fun W ↦
    { carrier := {a | f ⁻¹' a ∈ W}
      isUpper := fun _ _ hab ha ↦ W.mem_of_subset ha (Set.preimage_mono hab) }
  map_id _ := by ext W a; rfl
  map_comp _ _ := by ext W a; rfl

@[simp]
theorem mem_setDFunctor_map {X Y : Type u} (f : X ⟶ Y) (W : SetD X) (a : Set Y) :
    a ∈ (show SetD Y from setDFunctor.map f W) ↔ f ⁻¹' a ∈ W := Iff.rfl

/-- An `n`-ary predicate lifting for an endofunctor `T : Type u ⥤ Type u`. -/
@[ext]
structure SetPredLifting (T : Type u ⥤ Type u) (n : ℕ) : Type (u + 1) where
  /-- Component at `X : Type u`. -/
  app : ∀ X : Type u, (Fin n → Set X) → Set (T.obj X)
  /-- Naturality with respect to preimages. -/
  naturality : ∀ {X Y : Type u} (f : X ⟶ Y) (a : Fin n → Set Y),
    app X (fun i ↦ f ⁻¹' a i) = T.map f ⁻¹' app Y a

/-- Monotonicity of a set predicate lifting in every argument. -/
def SetPredLifting.IsMonotone {T : Type u ⥤ Type u} {n : ℕ} (pl : SetPredLifting T n) : Prop :=
  ∀ (X : Type u) (a b : Fin n → Set X), (∀ i, a i ⊆ b i) → pl.app X a ⊆ pl.app X b

/-- Classical coalgebraic modal language `ML(Φ, Λ)` for set predicate liftings. -/
inductive SetML (Φ : Type u_Φ) (Op : Type w) (arity : Op → ℕ) : Type (max u_Φ w) where
  | var : Φ → SetML Φ Op arity
  | neg : SetML Φ Op arity → SetML Φ Op arity
  | and : SetML Φ Op arity → SetML Φ Op arity → SetML Φ Op arity
  | mod (op : Op) : (Fin (arity op) → SetML Φ Op arity) → SetML Φ Op arity

/-- A `T`-model over a `Type u` endofunctor `T`. -/
structure SetModel (T : Type u ⥤ Type u) (Φ : Type u_Φ) : Type (max (u + 1) u_Φ) where
  /-- Underlying `T`-coalgebra. -/
  coalg : Endofunctor.Coalgebra T
  /-- Propositional valuation. -/
  val : Φ → Set coalg.V

/-- Semantics of `SetML` on a `SetModel`. -/
@[expose] def SetML.eval {T : Type u ⥤ Type u} {Φ : Type u_Φ} {Op : Type w} {arity : Op → ℕ}
    (liftings : ∀ op : Op, SetPredLifting T (arity op)) (X : SetModel T Φ) :
    SetML Φ Op arity → Set X.coalg.V
  | .var p => X.val p
  | .neg φ => (φ.eval liftings X)ᶜ
  | .and φ ψ => φ.eval liftings X ∩ ψ.eval liftings X
  | .mod op args => X.coalg.str ⁻¹' (liftings op).app X.coalg.V (fun i ↦ (args i).eval liftings X)

/-- Kripke box predicate lifting for `powerFunctor`. -/
@[expose] def kripkeBoxLifting : SetPredLifting powerFunctor.{u} 1 where
  app X a := ({b : Set X | b ⊆ a 0} : Set (Set X))
  naturality f a := by
    ext b
    change b ⊆ f ⁻¹' a 0 ↔ f '' b ⊆ a 0
    exact Set.image_subset_iff.symm

/-- Kripke diamond predicate lifting for `powerFunctor`. -/
@[expose] def kripkeDiamondLifting : SetPredLifting powerFunctor.{u} 1 where
  app X a := ({b : Set X | (b ∩ a 0).Nonempty} : Set (Set X))
  naturality f a := by
    ext b
    change (b ∩ f ⁻¹' a 0).Nonempty ↔ ((f '' b) ∩ a 0).Nonempty
    exact ⟨fun ⟨x, hxb, hx⟩ ↦ ⟨f x, ⟨x, hxb, rfl⟩, hx⟩,
      fun ⟨_, ⟨x, hxb, rfl⟩, hx⟩ ↦ ⟨x, hxb, hx⟩⟩

/-- Monotone box predicate lifting for `setDFunctor`. -/
@[expose] def monSetBoxLifting : SetPredLifting setDFunctor.{u} 1 where
  app X a := ({W : SetD X | a 0 ∈ W} : Set (SetD X))
  naturality _ _ := by ext; rfl

/-- Monotone diamond predicate lifting for `setDFunctor`. -/
@[expose] def monSetDiamondLifting : SetPredLifting setDFunctor.{u} 1 where
  app X a := ({W : SetD X | (a 0)ᶜ ∉ W} : Set (SetD X))
  naturality _ _ := by ext; rfl

end SetCoalgebra

/-! ### Geometric logic and open predicate liftings -/

section GeometricLogic

/-- Propositional geometric logic formulas `GL(Φ)` with arbitrary disjunctions. -/
inductive GL (Φ : Type u_Φ) : Type (max u_Φ (v + 1)) where
  | top : GL Φ
  | var : Φ → GL Φ
  | and : GL Φ → GL Φ → GL Φ
  | or {ι : Type v} : (ι → GL Φ) → GL Φ

/-- Bottom formula `⊥ := ⋁ ∅` in `GL(Φ)`. -/
@[expose] def GL.bot {Φ : Type u_Φ} : GL.{u_Φ, v} Φ :=
  GL.or (ι := PEmpty.{v + 1}) PEmpty.elim

/-- Frame evaluation of `GL(Φ)` in any complete lattice / frame `F`. -/
@[expose] def GL.eval {Φ : Type u_Φ} {F : Type*} [CompleteLattice F] (val : Φ → F) :
    GL.{u_Φ, v} Φ → F
  | .top => ⊤
  | .var p => val p
  | .and a b => a.eval val ⊓ b.eval val
  | .or f => ⨆ i, (f i).eval val

@[simp] theorem GL.eval_top {Φ : Type u_Φ} {F : Type*} [CompleteLattice F] (val : Φ → F) :
    (GL.top : GL.{u_Φ, v} Φ).eval val = ⊤ := rfl
@[simp] theorem GL.eval_var {Φ : Type u_Φ} {F : Type*} [CompleteLattice F] (val : Φ → F)
    (p : Φ) : (GL.var p : GL.{u_Φ, v} Φ).eval val = val p := rfl
@[simp] theorem GL.eval_and {Φ : Type u_Φ} {F : Type*} [CompleteLattice F] (val : Φ → F)
    (a b : GL.{u_Φ, v} Φ) : (a.and b).eval val = a.eval val ⊓ b.eval val := rfl
@[simp] theorem GL.eval_or {Φ : Type u_Φ} {F : Type*} [CompleteLattice F] (val : Φ → F)
    {ι : Type v} (f : ι → GL.{u_Φ, v} Φ) : (GL.or f).eval val = ⨆ i, (f i).eval val := rfl
@[simp] theorem GL.eval_bot {Φ : Type u_Φ} {F : Type*} [CompleteLattice F] (val : Φ → F) :
    (GL.bot : GL.{u_Φ, v} Φ).eval val = ⊥ := by
  change (GL.or (ι := PEmpty.{v + 1}) PEmpty.elim).eval val = ⊥
  rw [GL.eval_or]
  exact iSup_eq_bot.mpr fun i ↦ i.elim

end GeometricLogic

section OpenPredicates

/-- An `n`-ary open predicate lifting `λ : Ω^n ⟶ Ω ∘ T` for an endofunctor `T : C ⥤ C`
over a category `C` equipped with a functor `U_Top : C ⥤ TopCat.{u}`. -/
@[ext]
structure OpenPredLifting {C : Type u'} [Category.{v'} C]
    (U_Top : C ⥤ TopCat.{u}) (T : C ⥤ C) (n : ℕ) : Type (max u u' v') where
  /-- Component at `X : C` acting on `n`-tuples of open subsets. -/
  app : ∀ X : C, (Fin n → Opens (U_Top.obj X)) → Opens (U_Top.obj (T.obj X))
  /-- Naturality wrt morphisms `f : X ⟶ Y` in `C`. -/
  naturality : ∀ {X Y : C} (f : X ⟶ Y) (a : Fin n → Opens (U_Top.obj Y)),
    app X (fun i ↦ Opens.comap (U_Top.map f).hom (a i)) =
      Opens.comap (U_Top.map (T.map f)).hom (app Y a)

/-- Monotonicity of an open predicate lifting in its `i`-th argument. -/
def OpenPredLifting.IsMonotoneIn {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}}
    {T : C ⥤ C} {n : ℕ} (pl : OpenPredLifting U_Top T n) (i : Fin n) : Prop :=
  ∀ (X : C) (a : Fin n → Opens (U_Top.obj X)) (b : Opens (U_Top.obj X)),
    a i ≤ b → pl.app X a ≤ pl.app X (Function.update a i b)

/-- Monotonicity of an open predicate lifting in every argument. -/
def OpenPredLifting.IsMonotone {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}}
    {T : C ⥤ C} {n : ℕ} (pl : OpenPredLifting U_Top T n) : Prop :=
  ∀ i : Fin n, pl.IsMonotoneIn i

theorem OpenPredLifting.mono_of_isMonotone {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {n : ℕ} {pl : OpenPredLifting U_Top T n}
    (hm : pl.IsMonotone) (X : C) {a b : Fin n → Opens (U_Top.obj X)} (hab : ∀ i, a i ≤ b i) :
    pl.app X a ≤ pl.app X b := by
  classical
  have step : ∀ k : ℕ, k ≤ n →
      pl.app X a ≤ pl.app X (fun i ↦ if (i : ℕ) < k then b i else a i) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < n := hk
      have hle := ih (Nat.le_of_lt hk')
      let i0 : Fin n := ⟨k, hk'⟩
      have hup := hm i0 X (fun i ↦ if (i : ℕ) < k then b i else a i) (b i0) (by
        simp [i0, hab i0])
      refine hle.trans (le_trans hup ?_)
      refine le_of_eq (congrArg (pl.app X) (funext fun j ↦ ?_))
      by_cases hj : j = i0
      · subst hj; simp [i0]
      · have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
        simp only [Function.update, hj, ↓reduceDIte, Nat.lt_succ_iff]
        by_cases hlt : (j : ℕ) < k
        · have hle' : (j : ℕ) ≤ k := Nat.le_of_lt hlt
          simp [hlt, hle']
        · have hnot : ¬ (j : ℕ) ≤ k := fun h ↦ hlt (lt_of_le_of_ne h hne)
          simp [hlt, hnot]
  have hfin := step n le_rfl
  simpa using hfin

/-- Scott-continuity of an open predicate lifting in its `i`-th argument (over nonempty directed
families of opens). -/
def OpenPredLifting.IsScottContIn {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}}
    {T : C ⥤ C} {n : ℕ} (pl : OpenPredLifting U_Top T n) (i : Fin n) : Prop :=
  ∀ (X : C) (a : Fin n → Opens (U_Top.obj X)) (A : Set (Opens (U_Top.obj X))),
    A.Nonempty → DirectedOn (· ≤ ·) A →
      pl.app X (Function.update a i (sSup A)) = ⨆ b ∈ A, pl.app X (Function.update a i b)

/-- Scott-continuity of an open predicate lifting in every argument. -/
def OpenPredLifting.IsScottCont {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}}
    {T : C ⥤ C} {n : ℕ} (pl : OpenPredLifting U_Top T n) : Prop :=
  ∀ i : Fin n, pl.IsScottContIn i

/-- A geometric modal signature `Λ` for `T : C ⥤ C`. -/
structure GeometricModalSig {C : Type u'} [Category.{v'} C]
    (U_Top : C ⥤ TopCat.{u}) (T : C ⥤ C) : Type (max u u' v' (w + 1)) where
  /-- Index type of modal operators. -/
  Op : Type w
  /-- Arity of each modal operator. -/
  arity : Op → ℕ
  /-- Open predicate lifting associated to each modal operator. -/
  lifting : ∀ op : Op, OpenPredLifting U_Top T (arity op)

/-- Monotonicity of a geometric modal signature. -/
def GeometricModalSig.IsMonotone {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}}
    {T : C ⥤ C} (Λ : GeometricModalSig U_Top T) : Prop :=
  ∀ op : Λ.Op, (Λ.lifting op).IsMonotone

/-- Scott-continuity of a geometric modal signature. -/
def GeometricModalSig.IsScottCont {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}}
    {T : C ⥤ C} (Λ : GeometricModalSig U_Top T) : Prop :=
  ∀ op : Λ.Op, (Λ.lifting op).IsScottCont

/-- Characteristicness of a geometric modal signature: the sets `λ_X(a_1, ..., a_n)` generate
the topology on `U_Top(T X)` as a subbase. -/
def GeometricModalSig.IsCharacteristic {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}}
    {T : C ⥤ C} (Λ : GeometricModalSig U_Top T) : Prop :=
  ∀ X : C, (U_Top.obj (T.obj X)).str = TopologicalSpace.generateFrom
    { s : Set (U_Top.obj (T.obj X)) |
      ∃ (op : Λ.Op) (a : Fin (Λ.arity op) → Opens (U_Top.obj X)),
        s = ((Λ.lifting op).app X a : Set _) }

/-! ### Geometric modal language, models, semantics, and equivalences -/

/-- Geometric modal language `GML(Φ, Λ)` allowing arbitrary disjunctions `⋁_{i : ι} φ_i`. -/
inductive GML (Φ : Type u_Φ) (Op : Type w) (arity : Op → ℕ) :
    Type (max u_Φ w (v + 1)) where
  | top : GML Φ Op arity
  | var : Φ → GML Φ Op arity
  | and : GML Φ Op arity → GML Φ Op arity → GML Φ Op arity
  | or {ι : Type v} : (ι → GML Φ Op arity) → GML Φ Op arity
  | mod (op : Op) : (Fin (arity op) → GML Φ Op arity) → GML Φ Op arity

/-- Bottom formula `⊥ := ⋁ ∅` in `GML`. -/
@[expose] def GML.bot {Φ : Type u_Φ} {Op : Type w} {arity : Op → ℕ} :
    GML.{u_Φ, w, v} Φ Op arity :=
  GML.or (ι := PEmpty.{v + 1}) PEmpty.elim

/-- Binary disjunction `φ ∨ ψ` in `GML`. -/
@[expose] def GML.sup {Φ : Type u_Φ} {Op : Type w} {arity : Op → ℕ}
    (φ ψ : GML.{u_Φ, w, v} Φ Op arity) : GML.{u_Φ, w, v} Φ Op arity :=
  GML.or (fun b : ULift.{v} Bool ↦ if b.down then φ else ψ)

/-- Coherent (finitary-disjunction) formulas over `(Φ, Op, arity)`. -/
inductive CoherentGML (Φ : Type u_Φ) (Op : Type w) (arity : Op → ℕ) :
    Type (max u_Φ w) where
  | top : CoherentGML Φ Op arity
  | bot : CoherentGML Φ Op arity
  | var : Φ → CoherentGML Φ Op arity
  | and : CoherentGML Φ Op arity → CoherentGML Φ Op arity → CoherentGML Φ Op arity
  | sup : CoherentGML Φ Op arity → CoherentGML Φ Op arity → CoherentGML Φ Op arity
  | mod (op : Op) : (Fin (arity op) → CoherentGML Φ Op arity) → CoherentGML Φ Op arity

/-- Embed a coherent formula into `GML.{u_Φ, w, v}`. -/
@[expose] def CoherentGML.toGML {Φ : Type u_Φ} {Op : Type w} {arity : Op → ℕ} :
    CoherentGML Φ Op arity → GML.{u_Φ, w, v} Φ Op arity
  | .top => .top
  | .bot => GML.bot
  | .var p => .var p
  | .and φ ψ => .and φ.toGML ψ.toGML
  | .sup φ ψ => GML.sup φ.toGML ψ.toGML
  | .mod op args => .mod op (fun i ↦ (args i).toGML)

/-- Predicate selecting coherent formulas in `GML` (no infinite disjunctions). -/
inductive GML.IsCoherent {Φ : Type u_Φ} {Op : Type w} {arity : Op → ℕ} :
    GML.{u_Φ, w, v} Φ Op arity → Prop where
  | top : GML.IsCoherent .top
  | var (p : Φ) : GML.IsCoherent (.var p)
  | and {φ ψ : GML.{u_Φ, w, v} Φ Op arity} :
      GML.IsCoherent φ → GML.IsCoherent ψ → GML.IsCoherent (.and φ ψ)
  | or {ι : Type v} [Finite ι] {f : ι → GML.{u_Φ, w, v} Φ Op arity} :
      (∀ i, GML.IsCoherent (f i)) → GML.IsCoherent (.or f)
  | mod (op : Op) {args : Fin (arity op) → GML.{u_Φ, w, v} Φ Op arity} :
      (∀ i, GML.IsCoherent (args i)) → GML.IsCoherent (.mod op args)

theorem CoherentGML.toGML_isCoherent {Φ : Type u_Φ} {Op : Type w} {arity : Op → ℕ}
    (c : CoherentGML Φ Op arity) : (c.toGML : GML.{u_Φ, w, v} Φ Op arity).IsCoherent := by
  induction c with
  | top => exact .top
  | bot => exact .or (ι := PEmpty.{v + 1}) fun i ↦ i.elim
  | var p => exact .var p
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | sup _ _ ih₁ ih₂ =>
    refine .or (ι := ULift.{v} Bool) fun b ↦ ?_
    cases b.down <;> simp [ih₁, ih₂]
  | mod op _ ih => exact .mod op ih

/-- A geometric `T`-model `(X, γ, V)` for `T : C ⥤ C` and proposition letters `Φ`. -/
structure GeometricModel {C : Type u'} [Category.{v'} C]
    (U_Top : C ⥤ TopCat.{u}) (T : C ⥤ C) (Φ : Type u_Φ) : Type (max u u' v' u_Φ) where
  /-- Underlying `T`-coalgebra `(X, γ)`. -/
  coalg : Endofunctor.Coalgebra T
  /-- Open valuation `V : Φ → Ω X`. -/
  val : Φ → Opens (U_Top.obj coalg.V)

/-- Morphism of geometric `T`-models: coalgebra morphism preserving valuations. -/
@[ext]
structure GeometricModel.Hom {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ}
    (X Y : GeometricModel U_Top T Φ) : Type (max u' v') where
  /-- Underlying coalgebra morphism. -/
  toCoalgHom : X.coalg ⟶ Y.coalg
  /-- Valuation preservation `f⁻¹ ∘ V' = V`. -/
  val_eq : ∀ p : Φ, Opens.comap (U_Top.map toCoalgHom.f).hom (Y.val p) = X.val p

instance instCategoryGeometricModel {C : Type u'} [Category.{v'} C]
    (U_Top : C ⥤ TopCat.{u}) (T : C ⥤ C) (Φ : Type u_Φ) :
    Category.{max u' v'} (GeometricModel U_Top T Φ) where
  Hom X Y := GeometricModel.Hom X Y
  id X :=
    { toCoalgHom := 𝟙 X.coalg
      val_eq := fun p ↦ by simp [Opens.comap] }
  comp f g :=
    { toCoalgHom := f.toCoalgHom ≫ g.toCoalgHom
      val_eq := fun p ↦ by
        ext x
        have h1 := Set.ext_iff.mp (congrArg (fun u : Opens _ ↦ (u : Set _)) (g.val_eq p))
          ((U_Top.map f.toCoalgHom.f).hom x)
        have h2 := Set.ext_iff.mp (congrArg (fun u : Opens _ ↦ (u : Set _)) (f.val_eq p)) x
        simp only [Endofunctor.Coalgebra.comp_f, Functor.map_comp, TopCat.hom_comp,
          ContinuousMap.comp_apply, Opens.coe_comap, Set.mem_preimage, SetLike.mem_coe] at h1 h2 ⊢
        exact h1.trans h2 }
  id_comp _ := by ext; simp
  comp_id _ := by ext; simp
  assoc _ _ _ := by ext; simp

@[simp] theorem GeometricModel.Hom.id_toCoalgHom {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ} (X : GeometricModel U_Top T Φ) :
    (𝟙 X : X ⟶ X).toCoalgHom = 𝟙 X.coalg := rfl

@[simp] theorem GeometricModel.Hom.comp_toCoalgHom {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {Φ : Type u_Φ} {X Y Z : GeometricModel U_Top T Φ}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toCoalgHom = f.toCoalgHom ≫ g.toCoalgHom := rfl

/-- Open truth set `⟦φ⟧^X` of a `GML` formula `φ` in a geometric `T`-model `X`. -/
@[expose] def GML.eval {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C}
    {Φ : Type u_Φ} (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    (X : GeometricModel U_Top T Φ) :
    GML.{u_Φ, w, v} Φ Λ.Op Λ.arity → Opens (U_Top.obj X.coalg.V)
  | .top => ⊤
  | .var p => X.val p
  | .and φ ψ => φ.eval Λ X ⊓ ψ.eval Λ X
  | .or f => ⨆ i, (f i).eval Λ X
  | .mod op args =>
      Opens.comap (U_Top.map X.coalg.str).hom
        ((Λ.lifting op).app X.coalg.V (fun i ↦ (args i).eval Λ X))

@[simp] theorem GML.eval_top {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}}
    {T : C ⥤ C} {Φ : Type u_Φ} (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    (X : GeometricModel U_Top T Φ) :
    (GML.top : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity).eval Λ X = ⊤ := rfl

@[simp] theorem GML.eval_var {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}}
    {T : C ⥤ C} {Φ : Type u_Φ} (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    (X : GeometricModel U_Top T Φ) (p : Φ) :
    (GML.var p : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity).eval Λ X = X.val p := rfl

@[simp] theorem GML.eval_and {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}}
    {T : C ⥤ C} {Φ : Type u_Φ} (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    (X : GeometricModel U_Top T Φ) (φ ψ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    (φ.and ψ).eval Λ X = φ.eval Λ X ⊓ ψ.eval Λ X := rfl

@[simp] theorem GML.eval_or {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}}
    {T : C ⥤ C} {Φ : Type u_Φ} (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    (X : GeometricModel U_Top T Φ) {ι : Type v} (f : ι → GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    (GML.or f).eval Λ X = ⨆ i, (f i).eval Λ X := rfl

@[simp] theorem GML.eval_bot {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}}
    {T : C ⥤ C} {Φ : Type u_Φ} (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    (X : GeometricModel U_Top T Φ) :
    (GML.bot : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity).eval Λ X = ⊥ := by
  change (GML.or (ι := PEmpty.{v + 1}) PEmpty.elim).eval Λ X = ⊥
  rw [GML.eval_or]
  exact iSup_eq_bot.mpr fun i ↦ i.elim

@[simp] theorem GML.eval_sup {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}}
    {T : C ⥤ C} {Φ : Type u_Φ} (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    (X : GeometricModel U_Top T Φ) (φ ψ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    (GML.sup φ ψ).eval Λ X = φ.eval Λ X ⊔ ψ.eval Λ X := by
  change (GML.or (fun b : ULift.{v} Bool ↦ if b.down then φ else ψ)).eval Λ X =
    φ.eval Λ X ⊔ ψ.eval Λ X
  rw [GML.eval_or]
  refine le_antisymm (iSup_le fun b ↦ ?_) (sup_le ?_ ?_)
  · cases h : b.down
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_sup_right
    · simp only [↓reduceIte]; exact le_sup_left
  · exact le_trans (le_of_eq (by simp))
      (le_iSup (fun b : ULift.{v} Bool ↦ (if b.down then φ else ψ).eval Λ X) ⟨true⟩)
  · exact le_trans (le_of_eq (by simp))
      (le_iSup (fun b : ULift.{v} Bool ↦ (if b.down then φ else ψ).eval Λ X) ⟨false⟩)

@[simp] theorem GML.eval_mod {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}}
    {T : C ⥤ C} {Φ : Type u_Φ} (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    (X : GeometricModel U_Top T Φ) (op : Λ.Op)
    (args : Fin (Λ.arity op) → GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    (GML.mod op args).eval Λ X =
      Opens.comap (U_Top.map X.coalg.str).hom
        ((Λ.lifting op).app X.coalg.V (fun i ↦ (args i).eval Λ X)) := rfl

/-- Satisfaction relation `X, x ⊩ φ`. -/
def GML.models {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C}
    {Φ : Type u_Φ} (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    (X : GeometricModel U_Top T Φ) (x : U_Top.obj X.coalg.V)
    (φ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) : Prop :=
  x ∈ φ.eval Λ X

@[simp]
theorem GML.models_iff {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C}
    {Φ : Type u_Φ} (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    (X : GeometricModel U_Top T Φ) (x : U_Top.obj X.coalg.V)
    (φ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) :
    φ.models Λ X x ↔ x ∈ φ.eval Λ X := Iff.rfl

/-- Modal equivalence `x ≡_Λ x'` between states in geometric `T`-models. -/
def ModalEquiv {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C}
    {Φ : Type u_Φ} (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    {X₁ X₂ : GeometricModel U_Top T Φ}
    (x₁ : U_Top.obj X₁.coalg.V) (x₂ : U_Top.obj X₂.coalg.V) : Prop :=
  ∀ φ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity, φ.models Λ X₁ x₁ ↔ φ.models Λ X₂ x₂

/-- Semantic consequence `φ ⊩_T ψ` across all geometric `T`-models. -/
def SemConseq {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C}
    {Φ : Type u_Φ} (Λ : GeometricModalSig.{u, u', v', w} U_Top T)
    (φ ψ : GML.{u_Φ, w, v} Φ Λ.Op Λ.arity) : Prop :=
  ∀ X : GeometricModel U_Top T Φ, φ.eval Λ X ≤ ψ.eval Λ X

/-- Behavioural equivalence `x₁ ≃_{Mod(T)} x₂` via a cospan of `GeometricModel.Hom`. -/
def BehavEquiv {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C}
    {Φ : Type u_Φ} {X₁ X₂ : GeometricModel U_Top T Φ}
    (x₁ : U_Top.obj X₁.coalg.V) (x₂ : U_Top.obj X₂.coalg.V) : Prop :=
  ∃ (Y : GeometricModel U_Top T Φ) (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y),
    U_Top.map f₁.toCoalgHom.f x₁ = U_Top.map f₂.toCoalgHom.f x₂

end OpenPredicates

end Papers.arxiv_1903_08837
