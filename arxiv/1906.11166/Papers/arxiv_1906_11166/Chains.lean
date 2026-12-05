module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiri Adamek, "On free completely iterative
   algebras", arXiv:1906.11166, https://arxiv.org/abs/1906.11166. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Papers.arxiv_1906_11166.OrderCompletion

import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Initial-Algebra and Terminal-Coalgebra `ω`-Chains and `F^ω 1` as a CPO (Section 3.1–3.4)

Formalization of Notation 3.1, Theorem 3.2, Remark 3.4,
Remark 3.7, and Lemma 3.11(1) of `arXiv:1906.11166`
("On Free Completely Iterative Algebras" by Jiří Adámek).

## Main definitions

* `Papers.arxiv_1906_11166.initialOmegaChain`, `initialOmegaColimit`, `initialOmegaAlg`:
  the initial-algebra `ω`-chain `F^n 0`, its colimit `F^ω 0`, and its algebra structure `φ`.
* `Papers.arxiv_1906_11166.terminalOmegaChain`, `terminalOmegaLimit`:
  the terminal-coalgebra `ω`-chain `F^n 1` and its limit `F^ω 1`.
* `Papers.arxiv_1906_11166.uBar`: the unique monomorphism `ū : F^ω 0 ⟶ F^ω 1`.
* `Papers.arxiv_1906_11166.cutEmbed`, `cutToInit`, `cutOp`: the cutting morphisms `e_n`, `∂_n`,
  and `r_n = e_n ∘ t_n = ū ∘ ∂_n` for a chosen `p ∈ F 0`.
* `Papers.arxiv_1906_11166.natTransTermOmega`, `natTransInitOmega`: lifts `ε̂_ω` and `ε̃_ω`.

## Main results

* `Papers.arxiv_1906_11166.isInitial_initialOmegaAlg`: Adámek's initial-algebra theorem.
* `Papers.arxiv_1906_11166.uBar_injective`: `ū : F^ω 0 ⟶ F^ω 1` is injective.
* `Papers.arxiv_1906_11166.omegaLimitCompletePartialOrder`, `omegaLimit_hasDirectedSups`,
  `omegaLimit_existsUnique_upperBound_of_strictMono`: Theorem 3.2.
* `Papers.arxiv_1906_11166.natTransInitOmega_isAlgHom`: Lemma 3.11(1).
-/

public section

namespace Papers.arxiv_1906_11166

open CategoryTheory Limits TypeCat Opposite

universe u

/-! ## Sequence functors with transparent object evaluation -/

/-- Recursive composition of a forward `ω`-sequence of morphisms. -/
@[expose]
def seqMap {C : Type*} [Category C] (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1)) :
    ∀ {n m : ℕ}, n ≤ m → (X n ⟶ X m)
  | _, 0, h => eqToHom (congrArg X (Nat.le_zero.mp h))
  | n, m + 1, h =>
    if hEq : n = m + 1 then eqToHom (congrArg X hEq)
    else seqMap X f (Nat.le_of_lt_succ (lt_of_le_of_ne h hEq)) ≫ f m

theorem seqMap_refl {C : Type*} [Category C] (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1)) (n : ℕ) :
    seqMap X f (le_refl n) = 𝟙 (X n) := by
  cases n with
  | zero => rfl
  | succ n => simp only [seqMap, dite_eq_left rfl, eqToHom_refl]

theorem seqMap_succ {C : Type*} [Category C] (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1)) (n : ℕ) :
    seqMap X f (Nat.le_succ n) = f n := by
  have hne : n ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_self n)
  simp only [seqMap, dite_eq_right hne, seqMap_refl, Category.id_comp]

theorem seqMap_step {C : Type*} [Category C] (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1))
    {n m : ℕ} (h : n ≤ m) :
    seqMap X f (Nat.le_succ_of_le h) = seqMap X f h ≫ f m := by
  have hne : n ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  simp only [seqMap, dite_eq_right hne]

theorem seqMap_comp {C : Type*} [Category C] (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1))
    {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) :
    seqMap X f (hnm.trans hmk) = seqMap X f hnm ≫ seqMap X f hmk := by
  induction k with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmk
    obtain rfl : n = 0 := Nat.le_zero.mp hnm
    simp only [seqMap_refl, Category.id_comp]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hmk with rfl | hlt
    · simp only [seqMap_refl, Category.comp_id]
    · have hmk' : m ≤ k := Nat.le_of_lt_succ hlt
      rw [seqMap_step X f (hnm.trans hmk'), seqMap_step X f hmk', ih hmk', Category.assoc]

/-- Forward `ω`-chain functor `ℕ ⥤ C` whose object map is definitionally `X`. -/
@[expose]
def seqFunctor {C : Type*} [Category C] (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1)) : ℕ ⥤ C where
  obj := X
  map g := seqMap X f (leOfHom g)
  map_id n := seqMap_refl X f n
  map_comp g h := seqMap_comp X f (leOfHom g) (leOfHom h)

/-- Construct a cocone on `seqFunctor X f` from single-step compatibility. -/
abbrev mkSeqCocone {C : Type*} [Category C] {X : ℕ → C} {f : ∀ n, X n ⟶ X (n + 1)}
    (pt : C) (app : ∀ n, X n ⟶ pt) (hstep : ∀ n, f n ≫ app (n + 1) = app n) :
    Cocone (seqFunctor X f) where
  pt := pt
  ι :=
    { app := app
      naturality := fun {n m} g ↦ by
        change seqMap X f (leOfHom g) ≫ app m = app n ≫ 𝟙 pt
        rw [Category.comp_id]
        have hle := leOfHom g
        induction m with
        | zero =>
          obtain rfl : n = 0 := Nat.le_zero.mp hle
          rw [seqMap_refl, Category.id_comp]
        | succ m ih =>
          rcases Nat.eq_or_lt_of_le hle with rfl | hlt
          · rw [seqMap_refl, Category.id_comp]
          · have hnm : n ≤ m := Nat.le_of_lt_succ hlt
            rw [seqMap_step X f hnm, Category.assoc, hstep m]
            exact ih (homOfLE hnm) hnm }

/-- Recursive composition of a backward `ωᵒᵖ`-sequence of morphisms. -/
@[expose]
def opSeqMap {C : Type*} [Category C] (X : ℕ → C) (f : ∀ n, X (n + 1) ⟶ X n) :
    ∀ {n m : ℕ}, m ≤ n → (X n ⟶ X m)
  | 0, _, h => eqToHom (congrArg X (Nat.le_zero.mp h).symm)
  | n + 1, m, h =>
    if hEq : m = n + 1 then eqToHom (congrArg X hEq.symm)
    else f n ≫ opSeqMap X f (Nat.le_of_lt_succ (lt_of_le_of_ne h hEq))

theorem opSeqMap_refl {C : Type*} [Category C] (X : ℕ → C) (f : ∀ n, X (n + 1) ⟶ X n) (n : ℕ) :
    opSeqMap X f (le_refl n) = 𝟙 (X n) := by
  cases n with
  | zero => rfl
  | succ n => simp only [opSeqMap, dite_eq_left rfl, eqToHom_refl]

theorem opSeqMap_succ {C : Type*} [Category C] (X : ℕ → C) (f : ∀ n, X (n + 1) ⟶ X n) (n : ℕ) :
    opSeqMap X f (Nat.le_succ n) = f n := by
  have hne : n ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_self n)
  simp only [opSeqMap, dite_eq_right hne, opSeqMap_refl, Category.comp_id]

theorem opSeqMap_step {C : Type*} [Category C] (X : ℕ → C) (f : ∀ n, X (n + 1) ⟶ X n)
    {n m : ℕ} (h : m ≤ n) :
    opSeqMap X f (Nat.le_succ_of_le h) = f n ≫ opSeqMap X f h := by
  have hne : m ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  simp only [opSeqMap, dite_eq_right hne]

theorem opSeqMap_comp {C : Type*} [Category C] (X : ℕ → C) (f : ∀ n, X (n + 1) ⟶ X n)
    {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    opSeqMap X f (hkm.trans hmn) = opSeqMap X f hmn ≫ opSeqMap X f hkm := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    obtain rfl : k = 0 := Nat.le_zero.mp hkm
    simp only [opSeqMap_refl, Category.id_comp]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · simp only [opSeqMap_refl, Category.id_comp]
    · have hmn' : m ≤ n := Nat.le_of_lt_succ hlt
      rw [opSeqMap_step X f (hkm.trans hmn'), opSeqMap_step X f hmn', ih hmn', Category.assoc]

/-- Backward `ωᵒᵖ`-chain functor `ℕᵒᵖ ⥤ C` whose object map is definitionally `X ∘ unop`. -/
@[expose]
def opSeqFunctor {C : Type*} [Category C] (X : ℕ → C) (f : ∀ n, X (n + 1) ⟶ X n) : ℕᵒᵖ ⥤ C where
  obj n := X n.unop
  map g := opSeqMap X f (leOfHom g.unop)
  map_id n := opSeqMap_refl X f n.unop
  map_comp g h := opSeqMap_comp X f (leOfHom h.unop) (leOfHom g.unop)

/-- Construct a cone on `opSeqFunctor X f` from single-step compatibility. -/
abbrev mkOpSeqCone {C : Type*} [Category C] {X : ℕ → C} {f : ∀ n, X (n + 1) ⟶ X n}
    (pt : C) (app : ∀ n, pt ⟶ X n) (hstep : ∀ n, app (n + 1) ≫ f n = app n) :
    Cone (opSeqFunctor X f) where
  pt := pt
  π :=
    { app := fun n ↦ app n.unop
      naturality := fun {n m} g ↦ by
        change 𝟙 pt ≫ app m.unop = app n.unop ≫ opSeqMap X f (leOfHom g.unop)
        rw [Category.id_comp]
        have hle := leOfHom g.unop
        symm
        cases n with | op n =>
        cases m with | op m =>
        induction n with
        | zero =>
          obtain rfl : m = 0 := Nat.le_zero.mp hle
          rw [opSeqMap_refl, Category.comp_id]
        | succ n ih =>
          rcases Nat.eq_or_lt_of_le hle with rfl | hlt
          · rw [opSeqMap_refl, Category.comp_id]
          · have hmn : m ≤ n := Nat.le_of_lt_succ hlt
            rw [opSeqMap_step X f hmn, ← Category.assoc, hstep n]
            exact ih (homOfLE hmn).op hmn }

/-! ## Finite iterates and the `ω`-chains (Notation 3.1) -/

/-- `n`-fold iterate `F^n X` of an endofunctor `F : Type u ⥤ Type u`. -/
@[expose]
def iterObj (F : Type u ⥤ Type u) : ℕ → Type u → Type u
  | 0, X => X
  | n + 1, X => F.obj (iterObj F n X)

/-- `n`-fold action `F^n f : F^n X ⟶ F^n Y`. -/
@[expose]
def iterMap (F : Type u ⥤ Type u) : ∀ (n : ℕ) {X Y : Type u}, (X ⟶ Y) →
    (iterObj F n X ⟶ iterObj F n Y)
  | 0, _, _, f => f
  | n + 1, _, _, f => F.map (iterMap F n f)

/-- `n`-fold forward step `F^n f : F^n X ⟶ F^{n+1} Y` for `f : X ⟶ F Y`. -/
@[expose]
def iterStep (F : Type u ⥤ Type u) {X Y : Type u} (f : X ⟶ F.obj Y) :
    ∀ n : ℕ, iterObj F n X ⟶ iterObj F (n + 1) Y
  | 0 => f
  | n + 1 => F.map (iterStep F f n)

/-- `n`-fold backward step `F^n f : F^{n+1} X ⟶ F^n Y` for `f : F X ⟶ Y`. -/
@[expose]
def iterCoStep (F : Type u ⥤ Type u) {X Y : Type u} (f : F.obj X ⟶ Y) :
    ∀ n : ℕ, iterObj F (n + 1) X ⟶ iterObj F n Y
  | 0 => f
  | n + 1 => F.map (iterCoStep F f n)

theorem iterMap_id (F : Type u ⥤ Type u) :
    ∀ (n : ℕ) (X : Type u), iterMap F n (𝟙 X) = 𝟙 (iterObj F n X)
  | 0, _ => rfl
  | n + 1, X => by
    change F.map (iterMap F n (𝟙 X)) = 𝟙 (F.obj (iterObj F n X))
    rw [iterMap_id F n X, F.map_id]

theorem iterMap_comp (F : Type u ⥤ Type u) :
    ∀ (n : ℕ) {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z),
      iterMap F n (f ≫ g) = iterMap F n f ≫ iterMap F n g
  | 0, _, _, _, _, _ => rfl
  | n + 1, _, _, _, f, g => by
    change F.map (iterMap F n (f ≫ g)) = F.map (iterMap F n f) ≫ F.map (iterMap F n g)
    rw [iterMap_comp F n f g, F.map_comp]

theorem iterStep_comp_iterMap_comp_iterCoStep (F : Type u ⥤ Type u)
    {X Y Z W : Type u} (f : X ⟶ F.obj Y) (g : Y ⟶ Z) (h : F.obj Z ⟶ W) :
    ∀ n : ℕ, iterStep F f n ≫ iterMap F (n + 1) g ≫ iterCoStep F h n =
      iterMap F n (f ≫ F.map g ≫ h)
  | 0 => rfl
  | n + 1 => by
    change F.map (iterStep F f n) ≫ F.map (iterMap F (n + 1) g) ≫ F.map (iterCoStep F h n) =
      F.map (iterMap F n (f ≫ F.map g ≫ h))
    rw [← F.map_comp, ← F.map_comp, iterStep_comp_iterMap_comp_iterCoStep F f g h n]

theorem iterMap_comp_iterStep (F : Type u ⥤ Type u)
    {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ F.obj Z) :
    ∀ n : ℕ, iterMap F n f ≫ iterStep F g n = iterStep F (f ≫ g) n
  | 0 => rfl
  | n + 1 => by
    change F.map (iterMap F n f) ≫ F.map (iterStep F g n) = F.map (iterStep F (f ≫ g) n)
    rw [← F.map_comp, iterMap_comp_iterStep F f g n]

/-- Unique morphism `0 ⟶ X` from `PEmpty`. -/
@[expose]
def fromEmpty (X : Type u) : PEmpty.{u + 1} ⟶ X :=
  ↾PEmpty.elim

/-- Unique morphism `X ⟶ 1` into `PUnit`. -/
@[expose]
def toUnit (X : Type u) : X ⟶ PUnit.{u + 1} :=
  ↾fun _ ↦ PUnit.unit

theorem fromEmpty_eq {X : Type u} (f g : PEmpty.{u + 1} ⟶ X) : f = g := by
  ext x; exact PEmpty.elim x

theorem toUnit_eq {X : Type u} (f g : X ⟶ PUnit.{u + 1}) : f = g := by
  ext

/-- The initial-algebra `ω`-chain `0 → F 0 → F^2 0 → ⋯` (Notation 3.1(2)). -/
abbrev initialOmegaChain (F : Type u ⥤ Type u) : ℕ ⥤ Type u :=
  seqFunctor (fun n ↦ iterObj F n PEmpty) (iterStep F (fromEmpty (F.obj PEmpty)))

/-- The colimit `F^ω 0` of the initial-algebra `ω`-chain (Notation 3.1(2)). -/
noncomputable abbrev initialOmegaColimit (F : Type u ⥤ Type u) : Type u :=
  colimit (initialOmegaChain F)

/-- The `n`-th colimit injection `i_n : F^n 0 ⟶ F^ω 0`. -/
noncomputable abbrev initIn (F : Type u ⥤ Type u) (n : ℕ) :
    iterObj F n PEmpty ⟶ initialOmegaColimit F :=
  colimit.ι (initialOmegaChain F) n

/-- Transition map `F^n 0 ⟶ F^m 0` in `initialOmegaChain F`. -/
abbrev initChainMap (F : Type u ⥤ Type u) {n m : ℕ} (h : n ≤ m) :
    iterObj F n PEmpty ⟶ iterObj F m PEmpty :=
  seqMap (fun k ↦ iterObj F k PEmpty) (iterStep F (fromEmpty (F.obj PEmpty))) h

/-- One-step recursion for `iterStep`. -/
theorem iterStep_succ (F : Type u ⥤ Type u) {X : Type u} (f : X ⟶ F.obj X) (n : ℕ) :
    iterStep F f (n + 1) = F.map (iterStep F f n) :=
  rfl

/-- One-step recursion for `iterCoStep`. -/
theorem iterCoStep_succ (F : Type u ⥤ Type u) {X : Type u} (f : F.obj X ⟶ X) (n : ℕ) :
    iterCoStep F f (n + 1) = F.map (iterCoStep F f n) :=
  rfl

/-- Reflexivity law for `initChainMap`. -/
theorem initChainMap_refl (F : Type u ⥤ Type u) (n : ℕ) :
    initChainMap F (le_refl n) = 𝟙 _ :=
  seqMap_refl _ _ n

/-- Step law for `initChainMap`. -/
theorem initChainMap_step (F : Type u ⥤ Type u) {n m : ℕ} (h : n ≤ m) :
    initChainMap F (Nat.le_succ_of_le h) =
      initChainMap F h ≫ iterStep F (fromEmpty (F.obj PEmpty)) m :=
  seqMap_step _ _ h

theorem initIn_step (F : Type u ⥤ Type u) (n : ℕ) :
    iterStep F (fromEmpty (F.obj PEmpty)) n ≫ initIn F (n + 1) = initIn F n := by
  have hw := colimit.w (initialOmegaChain F) (homOfLE (Nat.le_succ n))
  change initChainMap F (Nat.le_succ n) ≫ initIn F (n + 1) = initIn F n at hw
  rwa [initChainMap, seqMap_succ] at hw

theorem map_seqMap_iterStep (F : Type u ⥤ Type u) {X : Type u} (f : X ⟶ F.obj X)
    {n m : ℕ} (h : n ≤ m) :
    F.map (seqMap (fun k ↦ iterObj F k X) (iterStep F f) h) =
      seqMap (fun k ↦ iterObj F k X) (iterStep F f) (Nat.add_le_add_right h 1) := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp h
    rw [seqMap_refl, seqMap_refl, F.map_id]
    rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rw [seqMap_refl, seqMap_refl, F.map_id]
      rfl
    · have hnm : n ≤ m := Nat.le_of_lt_succ hlt
      rw [seqMap_step _ _ hnm, F.map_comp, ih hnm, seqMap_step _ _ (Nat.add_le_add_right hnm 1)]
      rfl

/-- The shifted cocone `(i_{n+1} : F(F^n 0) ⟶ F^ω 0)` on `initialOmegaChain F ⋙ F`. -/
noncomputable def shiftedInitialCocone (F : Type u ⥤ Type u) :
    Cocone (initialOmegaChain F ⋙ F) where
  pt := initialOmegaColimit F
  ι :=
    { app := fun n ↦ initIn F (n + 1)
      naturality := fun {n m} g ↦ by
        change F.map (initChainMap F (leOfHom g)) ≫ initIn F (m + 1) = initIn F (n + 1) ≫ 𝟙 _
        rw [Category.comp_id, initChainMap, map_seqMap_iterStep]
        exact colimit.w (initialOmegaChain F) (homOfLE (Nat.add_le_add_right (leOfHom g) 1)) }

/-- For a finitary functor `F`, `F` preserves the colimit of `initialOmegaChain F`. -/
noncomputable def isColimitMapInitialOmega (F : Type u ⥤ Type u)
    [PreservesFilteredColimits F] :
    IsColimit (F.mapCocone (colimit.cocone (initialOmegaChain F))) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} F :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits F
  exact isColimitOfPreserves F (colimit.isColimit (initialOmegaChain F))

/-- The initial-algebra structure `φ : F(F^ω 0) ⟶ F^ω 0` for a finitary functor `F`
(Notation 3.1(2)). -/
noncomputable def initialOmegaStr (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    F.obj (initialOmegaColimit F) ⟶ initialOmegaColimit F :=
  (isColimitMapInitialOmega F).desc (shiftedInitialCocone F)

theorem map_initIn_comp_initialOmegaStr (F : Type u ⥤ Type u) [PreservesFilteredColimits F]
    (n : ℕ) : F.map (initIn F n) ≫ initialOmegaStr F = initIn F (n + 1) :=
  (isColimitMapInitialOmega F).fac (shiftedInitialCocone F) n

/-- The initial algebra `μ F = (F^ω 0, φ)` of a finitary set functor `F`. -/
@[expose]
noncomputable def initialOmegaAlg (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    Endofunctor.Algebra F where
  a := initialOmegaColimit F
  str := initialOmegaStr F

/-- The `n`-th step morphism `F^n 0 ⟶ A.a` into any `F`-algebra `A`. -/
def algStep (F : Type u ⥤ Type u) (A : Endofunctor.Algebra F) :
    ∀ n : ℕ, iterObj F n PEmpty ⟶ A.a
  | 0 => fromEmpty A.a
  | n + 1 => F.map (algStep F A n) ≫ A.str

theorem algStep_compat (F : Type u ⥤ Type u) (A : Endofunctor.Algebra F) :
    ∀ n : ℕ, iterStep F (fromEmpty (F.obj PEmpty)) n ≫ algStep F A (n + 1) = algStep F A n
  | 0 => fromEmpty_eq _ _
  | n + 1 => by
    change F.map (iterStep F (fromEmpty (F.obj PEmpty)) n) ≫ F.map (algStep F A (n + 1)) ≫ A.str =
      F.map (algStep F A n) ≫ A.str
    rw [← Category.assoc, ← F.map_comp, algStep_compat F A n]

/-- Cocone from `initialOmegaChain F` to any `F`-algebra `A`. -/
abbrev algCocone (F : Type u ⥤ Type u) (A : Endofunctor.Algebra F) :
    Cocone (initialOmegaChain F) :=
  mkSeqCocone A.a (algStep F A) (algStep_compat F A)

/-- Adámek's initial-algebra theorem (Notation 3.1(2), `[A1]`): for every finitary set functor `F`,
`initialOmegaAlg F = (F^ω 0, φ)` is the initial `F`-algebra. -/
noncomputable def isInitial_initialOmegaAlg (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    IsInitial (initialOmegaAlg F) :=
  IsInitial.ofUniqueHom
    (fun A ↦
      { f := colimit.desc (initialOmegaChain F) (algCocone F A)
        h := by
          apply (isColimitMapInitialOmega F).hom_ext
          intro n
          have hι : ∀ k, initIn F k ≫ colimit.desc (initialOmegaChain F) (algCocone F A) =
              algStep F A k := fun k ↦ colimit.ι_desc (algCocone F A) k
          have h1 : F.map (initIn F n) ≫
              F.map (colimit.desc (initialOmegaChain F) (algCocone F A)) ≫ A.str =
              algStep F A (n + 1) := by
            rw [← Category.assoc, ← F.map_comp, hι n]; rfl
          have h2 : F.map (initIn F n) ≫ initialOmegaStr F ≫
              colimit.desc (initialOmegaChain F) (algCocone F A) = algStep F A (n + 1) := by
            rw [← Category.assoc, map_initIn_comp_initialOmegaStr]
            exact hι (n + 1)
          exact h1.trans h2.symm })
    (fun A m ↦ by
      apply Endofunctor.Algebra.Hom.ext
      let mf : initialOmegaColimit F ⟶ A.a := m.f
      have hm : initialOmegaStr F ≫ mf = F.map mf ≫ A.str := m.h.symm
      change mf = colimit.desc (initialOmegaChain F) (algCocone F A)
      apply colimit.hom_ext
      intro n
      have hstep : ∀ k : ℕ, initIn F k ≫ mf = algStep F A k := by
        intro k
        induction k with
        | zero => exact fromEmpty_eq _ _
        | succ k ih =>
          have h1 : initIn F (k + 1) ≫ mf = F.map (initIn F k) ≫ initialOmegaStr F ≫ mf := by
            rw [← Category.assoc, map_initIn_comp_initialOmegaStr]; rfl
          rw [h1, hm, ← Category.assoc, ← F.map_comp, ih]
          rfl
      exact (hstep n).trans (colimit.ι_desc (algCocone F A) n).symm)

/-- Inverse `φ⁻¹ : F^ω 0 ⟶ F(F^ω 0)` of the initial algebra structure. -/
noncomputable def initialOmegaStrInv (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    initialOmegaColimit F ⟶ F.obj (initialOmegaColimit F) :=
  Endofunctor.Algebra.Initial.strInv (isInitial_initialOmegaAlg F)

theorem initialOmegaStrInv_comp_str (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    initialOmegaStrInv F ≫ initialOmegaStr F = 𝟙 _ :=
  Endofunctor.Algebra.Initial.left_inv (isInitial_initialOmegaAlg F)

theorem initialOmegaStr_comp_strInv (F : Type u ⥤ Type u) [PreservesFilteredColimits F] :
    initialOmegaStr F ≫ initialOmegaStrInv F = 𝟙 _ :=
  Endofunctor.Algebra.Initial.right_inv (isInitial_initialOmegaAlg F)

theorem initIn_succ_comp_strInv (F : Type u ⥤ Type u) [PreservesFilteredColimits F] (n : ℕ) :
    initIn F (n + 1) ≫ initialOmegaStrInv F = F.map (initIn F n) := by
  have h : (F.map (initIn F n) ≫ initialOmegaStr F) ≫ initialOmegaStrInv F =
      F.map (initIn F n) := by
    rw [Category.assoc, initialOmegaStr_comp_strInv, Category.comp_id]
  have h' : initIn F (n + 1) ≫ initialOmegaStrInv F =
      (F.map (initIn F n) ≫ initialOmegaStr F) ≫ initialOmegaStrInv F := by
    rw [map_initIn_comp_initialOmegaStr]
    rfl
  exact h'.trans h

/-! ## Terminal-coalgebra `ω`-chain `F^ω 1` and the CPO Theorem 3.2 -/

/-- The terminal-coalgebra `ω`-chain `1 ← F 1 ← F^2 1 ← ⋯` (Notation 3.1(3)). -/
abbrev terminalOmegaChain (F : Type u ⥤ Type u) : ℕᵒᵖ ⥤ Type u :=
  opSeqFunctor (fun n ↦ iterObj F n PUnit) (iterCoStep F (toUnit (F.obj PUnit)))

/-- Transition map `F^n 1 ⟶ F^m 1` (for `m ≤ n`) in `terminalOmegaChain F`. -/
abbrev termChainMap (F : Type u ⥤ Type u) {n m : ℕ} (h : m ≤ n) :
    iterObj F n PUnit ⟶ iterObj F m PUnit :=
  opSeqMap (fun k ↦ iterObj F k PUnit) (iterCoStep F (toUnit (F.obj PUnit))) h

/-- Reflexivity law for `termChainMap`. -/
theorem termChainMap_refl (F : Type u ⥤ Type u) (n : ℕ) :
    termChainMap F (le_refl n) = 𝟙 _ :=
  opSeqMap_refl _ _ n

/-- Step law for `termChainMap`. -/
theorem termChainMap_step (F : Type u ⥤ Type u) {m n : ℕ} (h : m ≤ n) :
    termChainMap F (Nat.le_succ_of_le h) =
      iterCoStep F (toUnit (F.obj PUnit)) n ≫ termChainMap F h :=
  opSeqMap_step _ _ h

/-- The limit `F^ω 1` of the terminal-coalgebra `ω`-chain (Notation 3.1(3)). -/
noncomputable abbrev terminalOmegaLimit (F : Type u ⥤ Type u) : Type u :=
  limit (terminalOmegaChain F)

/-- The `n`-th limit projection `t_n : F^ω 1 ⟶ F^n 1`. -/
noncomputable abbrev termProj (F : Type u ⥤ Type u) (n : ℕ) :
    terminalOmegaLimit F ⟶ iterObj F n PUnit :=
  limit.π (terminalOmegaChain F) (op n)

theorem termProj_step (F : Type u ⥤ Type u) (n : ℕ) :
    termProj F (n + 1) ≫ iterCoStep F (toUnit (F.obj PUnit)) n = termProj F n := by
  have hw := limit.w (terminalOmegaChain F) (homOfLE (Nat.le_succ n)).op
  change termProj F (n + 1) ≫ termChainMap F (Nat.le_succ n) = termProj F n at hw
  rwa [termChainMap, opSeqMap_succ] at hw

theorem map_opSeqMap_iterCoStep (F : Type u ⥤ Type u) {X : Type u} (f : F.obj X ⟶ X)
    {a b : ℕ} (h : b ≤ a) :
    F.map (opSeqMap (fun k ↦ iterObj F k X) (iterCoStep F f) h) =
      opSeqMap (fun k ↦ iterObj F k X) (iterCoStep F f) (Nat.add_le_add_right h 1) := by
  induction a with
  | zero =>
    obtain rfl : b = 0 := Nat.le_zero.mp h
    rw [opSeqMap_refl, opSeqMap_refl, F.map_id]
    rfl
  | succ a ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rw [opSeqMap_refl, opSeqMap_refl, F.map_id]
      rfl
    · have hba : b ≤ a := Nat.le_of_lt_succ hlt
      rw [opSeqMap_step _ _ hba, F.map_comp, ih hba,
        opSeqMap_step _ _ (Nat.add_le_add_right hba 1)]
      rfl

/-- Applying `F.map` shifts `termChainMap` up by one index. -/
theorem map_termChainMap_eq (F : Type u ⥤ Type u) {m n : ℕ} (h : m ≤ n) :
    F.map (termChainMap F h) = termChainMap F (Nat.add_le_add_right h 1) :=
  map_opSeqMap_iterCoStep F (toUnit (F.obj PUnit)) h

/-- Auxiliary transition map `F^n 0 ⟶ F^k 1` for constructing `ū : F^ω 0 ⟶ F^ω 1`. -/
def initToTermStep (F : Type u ⥤ Type u) (k n : ℕ) :
    iterObj F n PEmpty ⟶ iterObj F k PUnit :=
  if h : n ≤ k then
    initChainMap F h ≫ iterMap F k (fromEmpty PUnit)
  else
    iterMap F n (fromEmpty PUnit) ≫ termChainMap F (le_of_not_ge h)

private lemma step_square_u (F : Type u ⥤ Type u) (k : ℕ) :
    iterStep F (fromEmpty (F.obj PEmpty)) k ≫
      iterMap F (k + 1) (fromEmpty PUnit) ≫ iterCoStep F (toUnit (F.obj PUnit)) k =
    iterMap F k (fromEmpty PUnit) := by
  rw [iterStep_comp_iterMap_comp_iterCoStep]
  congr 1

theorem initToTermStep_compat (F : Type u ⥤ Type u) (k n : ℕ) :
    iterStep F (fromEmpty (F.obj PEmpty)) n ≫ initToTermStep F k (n + 1) =
      initToTermStep F k n := by
  by_cases h1 : n + 1 ≤ k
  · have h0 : n ≤ k := Nat.le_of_succ_le h1
    simp only [initToTermStep, dite_eq_left h1, dite_eq_left h0, ← Category.assoc]
    congr 1
    rw [initChainMap, initChainMap,
      ← seqMap_succ (fun j ↦ iterObj F j PEmpty) (iterStep F (fromEmpty (F.obj PEmpty))) n,
      ← seqMap_comp]
  · by_cases h0 : n ≤ k
    · have hnk : n = k := by omega
      subst hnk
      simp only [initToTermStep, dite_eq_right h1, dite_eq_left (le_refl n),
        initChainMap, termChainMap, seqMap_refl, Category.id_comp, opSeqMap_succ]
      exact step_square_u F n
    · have hkn : k ≤ n := le_of_not_ge h0
      simp only [initToTermStep, dite_eq_right h1, dite_eq_right h0, termChainMap]
      rw [opSeqMap_step _ _ hkn, ← Category.assoc, ← Category.assoc]
      congr 1
      simpa only [Category.assoc] using step_square_u F n

theorem initToTermStep_termCompat (F : Type u ⥤ Type u) (k n : ℕ) :
    initToTermStep F (k + 1) n ≫ iterCoStep F (toUnit (F.obj PUnit)) k =
      initToTermStep F k n := by
  by_cases h0 : n ≤ k
  · have h1 : n ≤ k + 1 := Nat.le_succ_of_le h0
    simp only [initToTermStep, dite_eq_left h1, dite_eq_left h0, initChainMap]
    rw [seqMap_step _ _ h0, Category.assoc, Category.assoc, step_square_u F k]
  · by_cases h1 : n ≤ k + 1
    · have hnk1 : n = k + 1 := by omega
      subst hnk1
      simp only [initToTermStep, dite_eq_left (le_refl (k + 1)), dite_eq_right h0,
        initChainMap, termChainMap, seqMap_refl, Category.id_comp, opSeqMap_succ]
    · have hk1n : k + 1 ≤ n := le_of_not_ge h1
      simp only [initToTermStep, dite_eq_right h1, dite_eq_right h0, termChainMap, Category.assoc]
      congr 1
      rw [← opSeqMap_succ (fun j ↦ iterObj F j PUnit) (iterCoStep F (toUnit (F.obj PUnit))) k,
        ← opSeqMap_comp]

/-- Cocone from `initialOmegaChain F` to `F^k 1`. -/
abbrev initToTermCocone (F : Type u ⥤ Type u) (k : ℕ) : Cocone (initialOmegaChain F) :=
  mkSeqCocone (iterObj F k PUnit) (initToTermStep F k) (initToTermStep_compat F k)

/-- Cone from `F^ω 0` to `terminalOmegaChain F`. -/
noncomputable abbrev uBarCone (F : Type u ⥤ Type u) : Cone (terminalOmegaChain F) :=
  mkOpSeqCone (initialOmegaColimit F)
    (fun k ↦ colimit.desc (initialOmegaChain F) (initToTermCocone F k))
    (fun k ↦ by
      apply colimit.hom_ext
      intro n
      have h1 : initIn F n ≫ colimit.desc (initialOmegaChain F) (initToTermCocone F (k + 1)) =
          initToTermStep F (k + 1) n := colimit.ι_desc (initToTermCocone F (k + 1)) n
      have h2 : initIn F n ≫ colimit.desc (initialOmegaChain F) (initToTermCocone F k) =
          initToTermStep F k n := colimit.ι_desc (initToTermCocone F k) n
      have h3 : initIn F n ≫ colimit.desc (initialOmegaChain F) (initToTermCocone F (k + 1)) ≫
          iterCoStep F (toUnit (F.obj PUnit)) k = initToTermStep F k n := by
        rw [← Category.assoc, h1]
        exact initToTermStep_termCompat F k n
      exact h3.trans h2.symm)

/-- The canonical morphism `ū : F^ω 0 ⟶ F^ω 1` (Notation 3.1(4), `main.tex:278`). -/
noncomputable def uBar (F : Type u ⥤ Type u) :
    initialOmegaColimit F ⟶ terminalOmegaLimit F :=
  limit.lift (terminalOmegaChain F) (uBarCone F)

theorem initIn_comp_uBar_comp_termProj (F : Type u ⥤ Type u) (n : ℕ) :
    initIn F n ≫ uBar F ≫ termProj F n = iterMap F n (fromEmpty PUnit) := by
  have h1 : uBar F ≫ termProj F n =
      colimit.desc (initialOmegaChain F) (initToTermCocone F n) :=
    limit.lift_π (uBarCone F) (op n)
  have h2 : initIn F n ≫ colimit.desc (initialOmegaChain F) (initToTermCocone F n) =
      initToTermStep F n n := colimit.ι_desc (initToTermCocone F n) n
  rw [h1, h2]
  simp only [initToTermStep, dite_eq_left (le_refl n), initChainMap, seqMap_refl, Category.id_comp]

theorem uBar_unique (F : Type u ⥤ Type u) (v : initialOmegaColimit F ⟶ terminalOmegaLimit F)
    (hv : ∀ n : ℕ, initIn F n ≫ v ≫ termProj F n = iterMap F n (fromEmpty PUnit)) :
    v = uBar F := by
  apply limit.hom_ext
  intro k
  cases k with | op k =>
  apply colimit.hom_ext
  intro n
  have h1 : uBar F ≫ termProj F k =
      colimit.desc (initialOmegaChain F) (initToTermCocone F k) :=
    limit.lift_π (uBarCone F) (op k)
  have h2 : initIn F n ≫ uBar F ≫ termProj F k = initToTermStep F k n := by
    rw [h1]
    exact colimit.ι_desc (initToTermCocone F k) n
  change initIn F n ≫ v ≫ termProj F k = initIn F n ≫ uBar F ≫ termProj F k
  rw [h2]
  by_cases hnk : n ≤ k
  · simp only [initToTermStep, dite_eq_left hnk]
    have hw : initChainMap F hnk ≫ initIn F k = initIn F n :=
      colimit.w (initialOmegaChain F) (homOfLE hnk)
    rw [← hw, Category.assoc, hv k]
  · have hkn : k ≤ n := le_of_not_ge hnk
    simp only [initToTermStep, dite_eq_right hnk]
    have hw : termProj F n ≫ termChainMap F hkn = termProj F k :=
      limit.w (terminalOmegaChain F) (homOfLE hkn).op
    rw [← hw, ← Category.assoc, ← Category.assoc, Category.assoc (initIn F n), hv n]

/-- Monomorphism property of `ū : F^ω 0 ⟶ F^ω 1` (Notation 3.1(4), `[A, Lemma 2.4]`):
`ū` is injective for every set endofunctor `F`. -/
theorem uBar_injective (F : Type u ⥤ Type u) : Function.Injective (uBar F) := by
  intro x y hxy
  by_cases hp : Nonempty (F.obj PEmpty)
  · obtain ⟨p⟩ := hp
    let pHom : PUnit.{u + 1} ⟶ F.obj PEmpty := ↾fun _ ↦ p
    obtain ⟨n, x', y', hx', hy'⟩ :=
      Types.FilteredColimit.jointly_surjective_of_isColimit₂
        (colimit.isColimit (initialOmegaChain F)) x y
    subst hx' hy'
    have h1 : iterMap F n (fromEmpty PUnit) x' = iterMap F n (fromEmpty PUnit) y' := by
      have hproj := congrArg (termProj F n) hxy
      have hl := ConcreteCategory.congr_hom (initIn_comp_uBar_comp_termProj F n) x'
      have hr := ConcreteCategory.congr_hom (initIn_comp_uBar_comp_termProj F n) y'
      simpa only [ConcreteCategory.comp_apply] using hl.symm.trans (hproj.trans hr)
    have h2 : iterStep F (fromEmpty (F.obj PEmpty)) n x' =
        iterStep F (fromEmpty (F.obj PEmpty)) n y' := by
      have hpu : fromEmpty PUnit ≫ pHom = fromEmpty (F.obj PEmpty) := fromEmpty_eq _ _
      have hmap := congrArg (iterStep F pHom n) h1
      have hcomp := iterMap_comp_iterStep F (fromEmpty PUnit) pHom n
      rw [hpu] at hcomp
      have hl := ConcreteCategory.congr_hom hcomp x'
      have hr := ConcreteCategory.congr_hom hcomp y'
      simpa only [ConcreteCategory.comp_apply] using hl.symm.trans (hmap.trans hr)
    have hl := ConcreteCategory.congr_hom (initIn_step F n) x'
    have hr := ConcreteCategory.congr_hom (initIn_step F n) y'
    exact hl.symm.trans ((congrArg (initIn F (n + 1)) h2).trans hr)
  · rw [not_nonempty_iff] at hp
    have hempty : ∀ n : ℕ, IsEmpty (iterObj F n PEmpty) := by
      intro n
      induction n with
      | zero => exact inferInstanceAs (IsEmpty PEmpty)
      | succ m ih =>
        have e : iterObj F m PEmpty ≅ PEmpty :=
          { hom := ↾ih.elim
            inv := fromEmpty _
            hom_inv_id := by ext z; exact ih.elim z
            inv_hom_id := fromEmpty_eq _ _ }
        exact (F.mapIso e).toEquiv.isEmpty
    obtain ⟨n, x', _⟩ := Types.jointly_surjective' x
    exact (hempty n).elim x'

/-- Point morphism `1 ⟶ F 0` corresponding to `p ∈ F 0`. -/
@[expose]
def pointHom {F : Type u ⥤ Type u} (p : F.obj PEmpty) : PUnit.{u + 1} ⟶ F.obj PEmpty :=
  ↾fun _ ↦ p

/-- Morphism `e_n = ū ∘ i_{n+1} ∘ F^n p : F^n 1 ⟶ F^ω 1` (Notation 3.1(5), `main.tex:283`). -/
@[expose]
noncomputable def cutEmbed (F : Type u ⥤ Type u) (p : F.obj PEmpty) (n : ℕ) :
    iterObj F n PUnit ⟶ terminalOmegaLimit F :=
  iterStep F (pointHom p) n ≫ initIn F (n + 1) ≫ uBar F

/-- Morphism `∂_n = i_{n+1} ∘ F^n p ∘ t_n : F^ω 1 ⟶ F^ω 0` (Remark 3.4). -/
@[expose]
noncomputable def cutToInit (F : Type u ⥤ Type u) (p : F.obj PEmpty) (n : ℕ) :
    terminalOmegaLimit F ⟶ initialOmegaColimit F :=
  termProj F n ≫ iterStep F (pointHom p) n ≫ initIn F (n + 1)

/-- Factorization equation for `cutToInit`. -/
theorem cutToInit_eq (F : Type u ⥤ Type u) (p : F.obj PEmpty) (n : ℕ) :
    cutToInit F p n = termProj F n ≫ iterStep F (pointHom p) n ≫ initIn F (n + 1) :=
  rfl

/-- Morphism `r_n = e_n ∘ t_n = ū ∘ ∂_n : F^ω 1 ⟶ F^ω 1` (Notation 3.1(5), `main.tex:285`). -/
@[expose]
noncomputable def cutOp (F : Type u ⥤ Type u) (p : F.obj PEmpty) (n : ℕ) :
    terminalOmegaLimit F ⟶ terminalOmegaLimit F :=
  termProj F n ≫ cutEmbed F p n

theorem cutOp_eq_cutToInit_comp_uBar (F : Type u ⥤ Type u) (p : F.obj PEmpty) (n : ℕ) :
    cutOp F p n = cutToInit F p n ≫ uBar F := by
  simp only [cutOp, cutEmbed, cutToInit, Category.assoc]

theorem cutEmbed_comp_termProj (F : Type u ⥤ Type u) (p : F.obj PEmpty) (n : ℕ) :
    cutEmbed F p n ≫ termProj F n = 𝟙 (iterObj F n PUnit) := by
  calc cutEmbed F p n ≫ termProj F n
      = iterStep F (pointHom p) n ≫ (initIn F (n + 1) ≫ uBar F ≫ termProj F (n + 1)) ≫
          iterCoStep F (toUnit (F.obj PUnit)) n := by
        simp only [cutEmbed, Category.assoc, termProj_step]
    _ = iterStep F (pointHom p) n ≫ iterMap F (n + 1) (fromEmpty PUnit) ≫
          iterCoStep F (toUnit (F.obj PUnit)) n := by
        rw [initIn_comp_uBar_comp_termProj]
    _ = iterMap F n (pointHom p ≫ F.map (fromEmpty PUnit) ≫ toUnit (F.obj PUnit)) :=
        iterStep_comp_iterMap_comp_iterCoStep F _ _ _ n
    _ = iterMap F n (𝟙 PUnit) := by congr 1
    _ = 𝟙 (iterObj F n PUnit) := iterMap_id F n PUnit

theorem cutEmbed_comp_termProj_of_le (F : Type u ⥤ Type u) (p : F.obj PEmpty) {n m : ℕ}
    (hnm : n ≤ m) :
    cutEmbed F p m ≫ termProj F n = termChainMap F hnm := by
  have hw : termProj F m ≫ termChainMap F hnm = termProj F n :=
    limit.w (terminalOmegaChain F) (homOfLE hnm).op
  rw [← hw, ← Category.assoc, cutEmbed_comp_termProj, Category.id_comp]

theorem iterMap_u_comp_cutEmbed (F : Type u ⥤ Type u) (p : F.obj PEmpty) (n : ℕ) :
    iterMap F n (fromEmpty PUnit) ≫ cutEmbed F p n = initIn F n ≫ uBar F := by
  calc iterMap F n (fromEmpty PUnit) ≫ cutEmbed F p n
      = (iterMap F n (fromEmpty PUnit) ≫ iterStep F (pointHom p) n) ≫
          initIn F (n + 1) ≫ uBar F := by simp only [cutEmbed, Category.assoc]
    _ = iterStep F (fromEmpty (F.obj PEmpty)) n ≫ initIn F (n + 1) ≫ uBar F := by
        rw [iterMap_comp_iterStep]
        congr 2
        exact fromEmpty_eq _ _
    _ = initIn F n ≫ uBar F := by rw [← Category.assoc, initIn_step]

theorem initIn_comp_uBar_comp_cutOp_of_le (F : Type u ⥤ Type u) (p : F.obj PEmpty)
    {k n : ℕ} (hkn : k ≤ n) :
    initIn F k ≫ uBar F ≫ cutOp F p n = initIn F k ≫ uBar F := by
  have hw : initChainMap F hkn ≫ initIn F n = initIn F k :=
    colimit.w (initialOmegaChain F) (homOfLE hkn)
  calc initIn F k ≫ uBar F ≫ cutOp F p n
      = initChainMap F hkn ≫
          (initIn F n ≫ uBar F ≫ termProj F n) ≫ cutEmbed F p n := by
        rw [← hw]; simp only [cutOp, Category.assoc]
    _ = initChainMap F hkn ≫
          iterMap F n (fromEmpty PUnit) ≫ cutEmbed F p n := by
        rw [initIn_comp_uBar_comp_termProj]
    _ = initChainMap F hkn ≫ initIn F n ≫ uBar F := by
        rw [iterMap_u_comp_cutEmbed]
    _ = initIn F k ≫ uBar F := by rw [← Category.assoc, hw]

theorem cutOp_comp_cutOp (F : Type u ⥤ Type u) (p : F.obj PEmpty) (n m : ℕ) :
    cutOp F p m ≫ cutOp F p n = cutOp F p (min n m) := by
  rcases le_total n m with hnm | hmn
  · rw [min_eq_left hnm]
    calc cutOp F p m ≫ cutOp F p n
        = termProj F m ≫ (cutEmbed F p m ≫ termProj F n) ≫ cutEmbed F p n := by
          simp only [cutOp, Category.assoc]
      _ = termProj F m ≫ termChainMap F hnm ≫ cutEmbed F p n := by
          rw [cutEmbed_comp_termProj_of_le F p hnm]
      _ = termProj F n ≫ cutEmbed F p n := by
          have hw : termProj F m ≫ termChainMap F hnm = termProj F n :=
            limit.w (terminalOmegaChain F) (homOfLE hnm).op
          rw [← Category.assoc, hw]
      _ = cutOp F p n := rfl
  · rw [min_eq_right hmn]
    rcases hmn.eq_or_lt with rfl | hlt
    · calc cutOp F p m ≫ cutOp F p m
          = termProj F m ≫ (cutEmbed F p m ≫ termProj F m) ≫ cutEmbed F p m := by
            simp only [cutOp, Category.assoc]
        _ = cutOp F p m := by rw [cutEmbed_comp_termProj, Category.id_comp]; rfl
    · have hm1 : m + 1 ≤ n := hlt
      calc cutOp F p m ≫ cutOp F p n
          = termProj F m ≫ iterStep F (pointHom p) m ≫
              (initIn F (m + 1) ≫ uBar F ≫ cutOp F p n) := by
            simp only [cutOp, cutEmbed, Category.assoc]
        _ = termProj F m ≫ iterStep F (pointHom p) m ≫ initIn F (m + 1) ≫ uBar F := by
            rw [initIn_comp_uBar_comp_cutOp_of_le F p hm1]
        _ = cutOp F p m := by simp only [cutOp, cutEmbed]

theorem cutOp_zero_const (F : Type u ⥤ Type u) (p : F.obj PEmpty) (x y : terminalOmegaLimit F) :
    cutOp F p 0 x = cutOp F p 0 y := by
  change cutEmbed F p 0 (termProj F 0 x) = cutEmbed F p 0 (termProj F 0 y)
  congr 1

/-- The `CutSystem` on `F^ω 1` induced by `p ∈ F 0` (Theorem 3.2). -/
@[expose]
noncomputable def omegaLimitCutSystem (F : Type u ⥤ Type u) (p : F.obj PEmpty) :
    CutSystem (terminalOmegaLimit F) where
  cut n x := cutOp F p n x
  cut_cut n m x := ConcreteCategory.congr_hom (cutOp_comp_cutOp F p n m) x
  cut_zero_const := cutOp_zero_const F p
  ext_cut {x y} h := by
    apply (Types.limitEquivSections (terminalOmegaChain F)).injective
    apply Subtype.ext
    funext n
    simp only [Types.limitEquivSections_apply]
    have hx := ConcreteCategory.congr_hom (cutEmbed_comp_termProj F p n.unop)
      (termProj F n.unop x)
    have hy := ConcreteCategory.congr_hom (cutEmbed_comp_termProj F p n.unop)
      (termProj F n.unop y)
    have hnx : termProj F n.unop (cutOp F p n.unop x) = termProj F n.unop x := hx
    have hny : termProj F n.unop (cutOp F p n.unop y) = termProj F n.unop y := hy
    exact hnx.symm.trans ((congrArg (termProj F n.unop) (h n.unop)).trans hny)
  exists_limit c hc := by
    have hsec : (fun n : ℕᵒᵖ ↦ termProj F n.unop (c n.unop)) ∈
        (terminalOmegaChain F).sections := by
      intro n m g
      have hle : m.unop ≤ n.unop := leOfHom g.unop
      change termChainMap F hle (termProj F n.unop (c n.unop)) = termProj F m.unop (c m.unop)
      cases n with | op a =>
      cases m with | op b =>
      induction a with
      | zero =>
        obtain rfl : b = 0 := Nat.le_zero.mp hle
        rw [termChainMap, opSeqMap_refl]; rfl
      | succ a ih =>
        rcases Nat.eq_or_lt_of_le hle with rfl | hlt
        · rw [termChainMap, opSeqMap_refl]; rfl
        · have hba : b ≤ a := Nat.le_of_lt_succ hlt
          rw [termChainMap, opSeqMap_step _ _ hba, ConcreteCategory.comp_apply]
          have hstep : iterCoStep F (toUnit (F.obj PUnit)) a (termProj F (a + 1) (c (a + 1))) =
              termProj F a (c (a + 1)) :=
            ConcreteCategory.congr_hom (termProj_step F a) (c (a + 1))
          have hcut : termProj F a (c a) = termProj F a (c (a + 1)) := by
            rw [← hc a]
            exact ConcreteCategory.congr_hom (cutEmbed_comp_termProj F p a)
              (termProj F a (c (a + 1)))
          rw [hstep, ← hcut]
          exact ih (homOfLE hba).op hba
    let s : terminalOmegaLimit F :=
      (Types.limitEquivSections (terminalOmegaChain F)).symm ⟨_, hsec⟩
    refine ⟨s, fun n ↦ ?_⟩
    have hts : termProj F n s = termProj F n (c n) :=
      Types.isLimitEquivSections_symm_apply (limit.isLimit _) ⟨_, hsec⟩ (op n)
    have hfix : cutOp F p n (c n) = c n := by
      have h1 : cutOp F p n (cutOp F p n (c (n + 1))) = cutOp F p n (c (n + 1)) := by
        have := ConcreteCategory.congr_hom (cutOp_comp_cutOp F p n n) (c (n + 1))
        simpa only [ConcreteCategory.comp_apply, min_self] using this
      rwa [hc n] at h1
    change cutEmbed F p n (termProj F n s) = c n
    rw [hts]
    exact hfix
  nonempty := ⟨cutEmbed F p 0 PUnit.unit⟩

/-- Cut projection of `omegaLimitCutSystem F p`. -/
theorem omegaLimitCutSystem_cut (F : Type u ⥤ Type u) (p : F.obj PEmpty) (n : ℕ)
    (x : terminalOmegaLimit F) :
    (omegaLimitCutSystem F p).cut n x = cutOp F p n x :=
  rfl

/-- Theorem 3.2 (`\label{T:chain}`, `main.tex:293–300`): `F^ω 1` is a `CompletePartialOrder`
(hence a cpo) under the ordering `x ⊑ y ↔ x = y ∨ ∃ n, x = r_n y`. -/
@[instance_reducible]
noncomputable def omegaLimitCompletePartialOrder (F : Type u ⥤ Type u) (p : F.obj PEmpty) :
    CompletePartialOrder (terminalOmegaLimit F) :=
  (omegaLimitCutSystem F p).completePartialOrder

/-- Theorem 3.2: `F^ω 1` has all directed joins. -/
theorem omegaLimit_hasDirectedSups (F : Type u ⥤ Type u) (p : F.obj PEmpty) :
    @HasDirectedSups (terminalOmegaLimit F) (omegaLimitCutSystem F p).partialOrder.toPreorder :=
  (omegaLimitCutSystem F p).hasDirectedSups

/-- Theorem 3.2: every strictly increasing `ω`-chain in `F^ω 1` has a
unique upper bound. -/
theorem omegaLimit_existsUnique_upperBound_of_strictMono (F : Type u ⥤ Type u)
    (p : F.obj PEmpty) {c : ℕ → terminalOmegaLimit F}
    (hc : @StrictMono ℕ (terminalOmegaLimit F) _
      (omegaLimitCutSystem F p).partialOrder.toPreorder c) :
    ∃! s : terminalOmegaLimit F, ∀ k : ℕ, (omegaLimitCutSystem F p).le (c k) s :=
  (omegaLimitCutSystem F p).existsUnique_upperBound_of_strictMono hc

/-! ## Natural transformations on the `ω`-chains (Remark 3.7 & Lemma 3.11(1)) -/

/-- Natural transformation lift `ε̂_n : H^n 1 ⟶ F^n 1` on finite steps (Lemma 3.6(1)). -/
@[expose]
def natTransTermStep {H F : Type u ⥤ Type u} (ε : H ⟶ F) :
    ∀ n : ℕ, iterObj H n PUnit ⟶ iterObj F n PUnit
  | 0 => 𝟙 PUnit
  | n + 1 => ε.app (iterObj H n PUnit) ≫ F.map (natTransTermStep ε n)

/-- Successor recursion for `natTransTermStep`. -/
theorem natTransTermStep_succ {H F : Type u ⥤ Type u} (ε : H ⟶ F) (n : ℕ) :
    natTransTermStep ε (n + 1) = ε.app (iterObj H n PUnit) ≫ F.map (natTransTermStep ε n) :=
  rfl

/-- Natural transformation lift `ε̃_n : H^n 0 ⟶ F^n 0` on finite steps (Lemma 3.6(2)). -/
@[expose]
def natTransInitStep {H F : Type u ⥤ Type u} (ε : H ⟶ F) :
    ∀ n : ℕ, iterObj H n PEmpty ⟶ iterObj F n PEmpty
  | 0 => 𝟙 PEmpty
  | n + 1 => ε.app (iterObj H n PEmpty) ≫ F.map (natTransInitStep ε n)

/-- Successor recursion for `natTransInitStep`. -/
theorem natTransInitStep_succ {H F : Type u ⥤ Type u} (ε : H ⟶ F) (n : ℕ) :
    natTransInitStep ε (n + 1) = ε.app (iterObj H n PEmpty) ≫ F.map (natTransInitStep ε n) :=
  rfl

theorem natTransTermStep_compat {H F : Type u ⥤ Type u} (ε : H ⟶ F) :
    ∀ n : ℕ, natTransTermStep ε (n + 1) ≫ iterCoStep F (toUnit (F.obj PUnit)) n =
      iterCoStep H (toUnit (H.obj PUnit)) n ≫ natTransTermStep ε n
  | 0 => toUnit_eq _ _
  | n + 1 => by
    change (ε.app _ ≫ F.map (natTransTermStep ε (n + 1))) ≫
        F.map (iterCoStep F (toUnit (F.obj PUnit)) n) =
      H.map (iterCoStep H (toUnit (H.obj PUnit)) n) ≫ ε.app _ ≫ F.map (natTransTermStep ε n)
    rw [Category.assoc, ← F.map_comp, natTransTermStep_compat ε n, F.map_comp,
      ← Category.assoc, ← ε.naturality, Category.assoc]

theorem natTransInitStep_compat {H F : Type u ⥤ Type u} (ε : H ⟶ F) :
    ∀ n : ℕ, iterStep H (fromEmpty (H.obj PEmpty)) n ≫ natTransInitStep ε (n + 1) =
      natTransInitStep ε n ≫ iterStep F (fromEmpty (F.obj PEmpty)) n
  | 0 => fromEmpty_eq _ _
  | n + 1 => by
    change H.map (iterStep H (fromEmpty (H.obj PEmpty)) n) ≫
        ε.app _ ≫ F.map (natTransInitStep ε (n + 1)) =
      (ε.app _ ≫ F.map (natTransInitStep ε n)) ≫ F.map (iterStep F (fromEmpty (F.obj PEmpty)) n)
    rw [← Category.assoc, ε.naturality, Category.assoc, Category.assoc, ← F.map_comp,
      natTransInitStep_compat ε n, F.map_comp]

/-- `ε̂_ω : H^ω 1 ⟶ F^ω 1` (Remark 3.7 `\label{R:simple}`). -/
noncomputable def natTransTermOmega {H F : Type u ⥤ Type u} (ε : H ⟶ F) :
    terminalOmegaLimit H ⟶ terminalOmegaLimit F :=
  limit.lift (terminalOmegaChain F)
    (mkOpSeqCone (terminalOmegaLimit H) (fun n ↦ termProj H n ≫ natTransTermStep ε n)
      (fun n ↦ by
        rw [Category.assoc, natTransTermStep_compat ε n, ← Category.assoc, termProj_step H n]))

theorem natTransTermOmega_comp_termProj {H F : Type u ⥤ Type u} (ε : H ⟶ F) (n : ℕ) :
    natTransTermOmega ε ≫ termProj F n = termProj H n ≫ natTransTermStep ε n :=
  limit.lift_π _ (op n)

/-- `ε̃_ω : H^ω 0 ⟶ F^ω 0` (Remark 3.7 `\label{R:simple}`). -/
noncomputable def natTransInitOmega {H F : Type u ⥤ Type u} (ε : H ⟶ F) :
    initialOmegaColimit H ⟶ initialOmegaColimit F :=
  colimit.desc (initialOmegaChain H)
    (mkSeqCocone (initialOmegaColimit F) (fun n ↦ natTransInitStep ε n ≫ initIn F n)
      (fun n ↦ by
        rw [← Category.assoc, natTransInitStep_compat ε n, Category.assoc, initIn_step F n]))

theorem initIn_comp_natTransInitOmega {H F : Type u ⥤ Type u} (ε : H ⟶ F) (n : ℕ) :
    initIn H n ≫ natTransInitOmega ε = natTransInitStep ε n ≫ initIn F n :=
  colimit.ι_desc _ n

/-- Lemma 3.11(1) (`\label{L:basic}`, `main.tex:446–468`): `ε̃_ω : (μ H, φ') → (μ F, φ ∘ ε_{μ F})`
is an `H`-algebra homomorphism. -/
theorem natTransInitOmega_isAlgHom {H F : Type u ⥤ Type u}
    [PreservesFilteredColimits H] [PreservesFilteredColimits F] (ε : H ⟶ F) :
    initialOmegaStr H ≫ natTransInitOmega ε =
      H.map (natTransInitOmega ε) ≫ ε.app (initialOmegaColimit F) ≫ initialOmegaStr F := by
  apply (isColimitMapInitialOmega H).hom_ext
  intro n
  have h1 : H.map (initIn H n) ≫ initialOmegaStr H ≫ natTransInitOmega ε =
      natTransInitStep ε (n + 1) ≫ initIn F (n + 1) := by
    rw [← Category.assoc, map_initIn_comp_initialOmegaStr]
    exact initIn_comp_natTransInitOmega ε (n + 1)
  have h1' : natTransInitStep ε (n + 1) ≫ initIn F (n + 1) =
      ε.app (iterObj H n PEmpty) ≫ F.map (natTransInitStep ε n) ≫
        F.map (initIn F n) ≫ initialOmegaStr F := by
    have hi : (initIn F (n + 1) : F.obj (iterObj F n PEmpty) ⟶ initialOmegaColimit F) =
        F.map (initIn F n) ≫ initialOmegaStr F :=
      (map_initIn_comp_initialOmegaStr F n).symm
    change (ε.app (iterObj H n PEmpty) ≫ F.map (natTransInitStep ε n)) ≫
        (initIn F (n + 1) : F.obj (iterObj F n PEmpty) ⟶ initialOmegaColimit F) = _
    rw [hi, Category.assoc]
  have h2 : ε.app (iterObj H n PEmpty) ≫ F.map (natTransInitStep ε n) ≫
        F.map (initIn F n) ≫ initialOmegaStr F =
      H.map (initIn H n) ≫ H.map (natTransInitOmega ε) ≫ ε.app (initialOmegaColimit F) ≫
        initialOmegaStr F := by
    calc ε.app (iterObj H n PEmpty) ≫ F.map (natTransInitStep ε n) ≫
            F.map (initIn F n) ≫ initialOmegaStr F
        = ε.app (iterObj H n PEmpty) ≫ F.map (natTransInitStep ε n ≫ initIn F n) ≫
            initialOmegaStr F := by rw [F.map_comp, Category.assoc]
      _ = H.map (natTransInitStep ε n ≫ initIn F n) ≫ ε.app (initialOmegaColimit F) ≫
            initialOmegaStr F := by rw [← Category.assoc, ← ε.naturality, Category.assoc]
      _ = H.map (initIn H n ≫ natTransInitOmega ε) ≫ ε.app (initialOmegaColimit F) ≫
            initialOmegaStr F := by rw [initIn_comp_natTransInitOmega]
      _ = H.map (initIn H n) ≫ H.map (natTransInitOmega ε) ≫ ε.app (initialOmegaColimit F) ≫
            initialOmegaStr F := by rw [H.map_comp, Category.assoc]
  exact h1.trans (h1'.trans h2)

end Papers.arxiv_1906_11166
