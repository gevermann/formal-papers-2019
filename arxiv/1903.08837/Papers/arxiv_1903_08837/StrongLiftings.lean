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

public import Papers.arxiv_1903_08837.OpenLiftings
import all Papers.arxiv_1903_08837.Defs

/-!
# Strong and Extendable Open Predicate Liftings

Formalizes Section 3.2 (strong and extendable open predicate liftings) of `arXiv:1903.08837v7`
under standard Lean axioms: `StrongOpenPredLifting`, `OpenPredLifting.IsExtendable`,
`OpenPredLifting.IsMonotoneExtendable`, Vietoris and trivial-functor examples,
`IndiscreteTwo ^ n` / `Sierpinski ^ n` classification (`prop-ext-open`), injectivity-preservation
and `PreCat` sufficient conditions, `CompHaus` monotone implies monotone extendable
(`prop-strong-pred-lift`), and non-vacuity witnesses.

## Main definitions

* `StrongOpenPredLifting`, `StrongOpenPredLifting.IsMonotone`, `StrongOpenPredLifting.IsScottCont`:
  strong `n`-ary open predicate liftings acting on all subsets and sending opens to opens.
* `OpenPredLifting.IsExtendable`, `OpenPredLifting.IsMonotoneExtendable` (and
  `GeometricModalSig` counterparts): extendable and monotone extendable open liftings/signatures.
* `SetLiftNatTrans`, `setLiftNatTransEquivIndiscreteTwo`: subset-level natural transformations and
  their bijection with subsets of `T (IndiscreteTwo ^ n)`.
* `PreCat`, `preCatIncl`, `ExtendsToPreCat`: pre-category of underlying sets and extension
  predicate for endofunctors.
* `strongExtension`: canonical monotone strong extension on `CompHaus`.

## Main results

* `vietorisSig_isMonotoneExtendable`, `trivialTopSig_isMonotoneExtendable`: Vietoris and
  trivial-functor liftings/signatures are monotone extendable.
* `isOpen_setLiftNatTrans_symm_iff`, `exists_strongOpenPredLifting_setLiftNatTrans_symm_iff`:
  `prop-ext-open` characterization via openness of preimages along `T (s_n)`.
* `isExtendable_of_preserves_injective`, `isExtendable_of_extendsToPreCat`: sufficient conditions
  for all `n`-ary open predicate liftings to be extendable.
* `OpenPredLifting.isMonotoneExtendable_of_isMonotone_compHaus`: `prop-strong-pred-lift` on
  compact Hausdorff spaces (`CompHaus` and `CompHausProp`).

## Source correspondence

`cgl-lmcs-revision1.tex` (`arXiv:1903.08837v7`, §3.2, `L934-1115`):
* `L945-963`: Definition of strong, extendable, and monotone extendable open predicate liftings.
* `L972-979`: Vietoris and trivial-functor examples (`vietorisSig`, `trivialTopSig`).
* `L984-997`: Set-level lifting classification via `IndiscreteTwo ^ n`.
* `L999-1027`: `prop-ext-open` (openness of `(T s_n)⁻¹(c)` in `T (Sierpinski ^ n)`).
* `L1029-1059`: Injective-preservation and `PreCat` criteria.
* `L1064-1112`: `prop-strong-pred-lift` (monotone open liftings on `CompHaus` are monotone
  extendable).

## Formalization notes

None.

## References

* Nick Bezhanishvili, Jim de Groot, and Yde Venema, *Coalgebraic Geometric Logic: Basic Theory*,
  Logical Methods in Computer Science 18(4:10), 2022 (`arXiv:1903.08837v7`,
  DOI: `10.46298/LMCS-18(4:10)2022`).
* Sebastian Enqvist and Sumit Sourabh (2018), cited as `[EnqSou17]` for the compact Hausdorff
  monotone extension construction (`prop-strong-pred-lift`).
-/

public section

namespace Papers.arxiv_1903_08837

open CategoryTheory TopologicalSpace

universe u u' v' w

/-! ### Strong and extendable open predicate liftings (§3.2) -/

section StrongLiftingsDef

/-- A strong `n`-ary open predicate lifting `μ : (P̆ ∘ U)^n ⟶ P̆ ∘ U ∘ T` acting on all
subsets of `U_Top.obj X` and sending tuples of opens to open subsets of `U_Top.obj (T.obj X)`. -/
@[ext] structure StrongOpenPredLifting {C : Type u'} [Category.{v'} C]
    (U_Top : C ⥤ TopCat.{u}) (T : C ⥤ C) (n : ℕ) : Type (max u u' v') where
  /-- Component at `X : C` acting on `n`-tuples of arbitrary subsets. -/
  app : ∀ X : C, (Fin n → Set (U_Top.obj X)) → Set (U_Top.obj (T.obj X))
  /-- Naturality wrt morphisms `f : X ⟶ Y` in `C`. -/
  naturality : ∀ {X Y : C} (f : X ⟶ Y) (a : Fin n → Set (U_Top.obj Y)),
    app X (fun i ↦ U_Top.map f ⁻¹' a i) = U_Top.map (T.map f) ⁻¹' app Y a
  /-- Openness on tuples of open subsets. -/
  isOpen_app : ∀ (X : C) (a : Fin n → Opens (U_Top.obj X)),
    IsOpen (app X (fun i ↦ (a i : Set (U_Top.obj X))))

variable {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C}

section Arity
variable {n : ℕ}

/-- Monotonicity of a strong open predicate lifting across all subset arguments. -/
def StrongOpenPredLifting.IsMonotone (μ : StrongOpenPredLifting U_Top T n) : Prop :=
  ∀ (X : C) (a b : Fin n → Set (U_Top.obj X)), (∀ i, a i ⊆ b i) → μ.app X a ⊆ μ.app X b

theorem StrongOpenPredLifting.isMonotone_iff (μ : StrongOpenPredLifting U_Top T n) :
    μ.IsMonotone ↔ ∀ (X : C) (a b : Fin n → Set (U_Top.obj X)),
      (∀ i, a i ⊆ b i) → μ.app X a ⊆ μ.app X b := Iff.rfl

/-- Apply monotonicity of a strong open predicate lifting to coordinatewise inclusions. -/
theorem StrongOpenPredLifting.IsMonotone.mono {μ : StrongOpenPredLifting U_Top T n}
    (hm : μ.IsMonotone) (X : C) {a b : Fin n → Set (U_Top.obj X)} (hab : ∀ i, a i ⊆ b i) :
    μ.app X a ⊆ μ.app X b := hm X a b hab

/-- Scott-continuity of a strong open predicate lifting in its `i`-th argument over nonempty
directed families of subsets. -/
def StrongOpenPredLifting.IsScottContIn (μ : StrongOpenPredLifting U_Top T n) (i : Fin n) :
    Prop :=
  ∀ (X : C) (a : Fin n → Set (U_Top.obj X)) (A : Set (Set (U_Top.obj X))),
    A.Nonempty → DirectedOn (· ⊆ ·) A →
      μ.app X (Function.update a i (⋃₀ A)) = ⋃ b ∈ A, μ.app X (Function.update a i b)

/-- Scott-continuity of a strong open predicate lifting in every argument. -/
def StrongOpenPredLifting.IsScottCont (μ : StrongOpenPredLifting U_Top T n) : Prop :=
  ∀ i : Fin n, μ.IsScottContIn i

theorem StrongOpenPredLifting.isScottCont_iff (μ : StrongOpenPredLifting U_Top T n) :
    μ.IsScottCont ↔ ∀ i : Fin n, μ.IsScottContIn i := Iff.rfl

/-- Every Scott-continuous strong open predicate lifting is monotone. -/
theorem StrongOpenPredLifting.isMonotone_of_isScottCont
    {μ : StrongOpenPredLifting U_Top T n} (hSc : μ.IsScottCont) : μ.IsMonotone := by
  classical
  have monoIn : ∀ (i : Fin n) (X : C) (a : Fin n → Set (U_Top.obj X))
      (b : Set (U_Top.obj X)), a i ⊆ b → μ.app X a ⊆ μ.app X (Function.update a i b) := by
    intro i X a b hab
    let A : Set (Set (U_Top.obj X)) := {a i, a i ∪ b}
    have hEq := hSc i X a A ⟨a i, Set.mem_insert _ _⟩ fun u hu v hv ↦
      ⟨a i ∪ b, Set.mem_insert_of_mem _ (Set.mem_singleton _),
        by rcases hu with rfl | rfl <;> simp, by rcases hv with rfl | rfl <;> simp⟩
    have hsU : ⋃₀ A = b := Set.Subset.antisymm
      (Set.sUnion_subset fun _ hc ↦ by
        rcases hc with rfl | rfl; exacts [hab, Set.union_subset hab .rfl])
      ((Set.subset_union_right (s := a i) (t := b)).trans
        (Set.subset_sUnion_of_mem (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    rw [hsU] at hEq
    have hself : μ.app X a = μ.app X (Function.update a i (a i)) := by simp
    rw [hEq, hself]
    exact fun _ hx ↦ Set.mem_biUnion (Set.mem_insert (a i) _) hx
  intro X a b hab
  have step : ∀ s : Finset (Fin n),
      μ.app X a ⊆ μ.app X (fun i ↦ if i ∈ s then b i else a i) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      refine ih.trans ((monoIn j X _ (b j) (by simp [hj, hab j])).trans
        (le_of_eq (congrArg (μ.app X) (funext fun k ↦ ?_))))
      by_cases hk : k = j <;> simp [Function.update, hk, Finset.mem_insert]
  simpa using step Finset.univ

/-- Restrict a strong open predicate lifting to tuples of open subsets. -/
def StrongOpenPredLifting.toOpenPredLifting
    (μ : StrongOpenPredLifting U_Top T n) : OpenPredLifting U_Top T n where
  app X a := ⟨μ.app X (fun i ↦ (a i : Set (U_Top.obj X))), μ.isOpen_app X a⟩
  naturality f a := by
    ext x; exact Set.ext_iff.mp (μ.naturality f (fun i ↦ (a i : Set (U_Top.obj _)))) x

@[simp] theorem StrongOpenPredLifting.coe_toOpenPredLifting_app
    (μ : StrongOpenPredLifting U_Top T n) (X : C) (a : Fin n → Opens (U_Top.obj X)) :
    (μ.toOpenPredLifting.app X a : Set (U_Top.obj (T.obj X))) =
      μ.app X (fun i ↦ (a i : Set (U_Top.obj X))) := by
  unfold StrongOpenPredLifting.toOpenPredLifting; rfl

@[simp] theorem StrongOpenPredLifting.mem_toOpenPredLifting_app
    (μ : StrongOpenPredLifting U_Top T n) (X : C) (a : Fin n → Opens (U_Top.obj X))
    (x : U_Top.obj (T.obj X)) :
    x ∈ μ.toOpenPredLifting.app X a ↔ x ∈ μ.app X (fun i ↦ (a i : Set (U_Top.obj X))) := by
  rw [← SetLike.mem_coe, coe_toOpenPredLifting_app]

/-- If a strong open predicate lifting is monotone, its restriction to opens is monotone. -/
theorem StrongOpenPredLifting.isMonotone_toOpenPredLifting
    {μ : StrongOpenPredLifting U_Top T n} (hm : μ.IsMonotone) :
    μ.toOpenPredLifting.IsMonotone := by
  classical
  intro i X a b hab x hx; rw [mem_toOpenPredLifting_app] at hx ⊢
  refine hm.mono X (fun j ↦ ?_) hx
  by_cases hj : j = i <;> simp [Function.update, hj, hab]

/-- If a strong open predicate lifting is Scott-continuous, its restriction to opens is
Scott-continuous. -/
theorem StrongOpenPredLifting.isScottCont_toOpenPredLifting
    {μ : StrongOpenPredLifting U_Top T n} (hSc : μ.IsScottCont) :
    μ.toOpenPredLifting.IsScottCont := by
  classical
  intro i X a A hAne hAdir
  let A' : Set (Set (U_Top.obj X)) := SetLike.coe '' A
  have hEq := hSc i X (fun j ↦ (a j : Set (U_Top.obj X))) A' (hAne.image _) (by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, huw, hvw⟩ := hAdir u hu v hv
    exact ⟨(w : Set _), ⟨w, hw, rfl⟩, huw, hvw⟩)
  have hfun : ∀ c : Opens (U_Top.obj X),
      (fun j ↦ (Function.update a i c j : Set (U_Top.obj X))) =
        Function.update (fun j ↦ (a j : Set (U_Top.obj X))) i (c : Set _) := fun c ↦
    funext fun j ↦ by by_cases hj : j = i <;> simp [Function.update, hj]
  have hsup : (⋃₀ A') = (sSup A : Opens (U_Top.obj X)) := by ext y; simp [A', Opens.coe_sSup]
  ext x; rw [SetLike.mem_coe, mem_toOpenPredLifting_app, hfun (sSup A), ← hsup, hEq]
  simp [A', hfun]

/-- An open predicate lifting is extendable if it is the restriction of a strong open lifting. -/
def OpenPredLifting.IsExtendable (pl : OpenPredLifting U_Top T n) : Prop :=
  ∃ μ : StrongOpenPredLifting U_Top T n, μ.toOpenPredLifting = pl

theorem OpenPredLifting.isExtendable_iff (pl : OpenPredLifting U_Top T n) :
    pl.IsExtendable ↔
      ∃ μ : StrongOpenPredLifting U_Top T n, μ.toOpenPredLifting = pl := Iff.rfl

/-- An open predicate lifting is monotone extendable if it restricts from a monotone strong
one. -/
def OpenPredLifting.IsMonotoneExtendable (pl : OpenPredLifting U_Top T n) : Prop :=
  ∃ μ : StrongOpenPredLifting U_Top T n, μ.IsMonotone ∧ μ.toOpenPredLifting = pl

theorem OpenPredLifting.isMonotoneExtendable_iff (pl : OpenPredLifting U_Top T n) :
    pl.IsMonotoneExtendable ↔
      ∃ μ : StrongOpenPredLifting U_Top T n, μ.IsMonotone ∧ μ.toOpenPredLifting = pl := Iff.rfl

/-- Every monotone extendable open predicate lifting is extendable. -/
theorem OpenPredLifting.isExtendable_of_isMonotoneExtendable {pl : OpenPredLifting U_Top T n}
    (h : pl.IsMonotoneExtendable) : pl.IsExtendable := let ⟨μ, _, hμ⟩ := h; ⟨μ, hμ⟩

/-- Every monotone extendable open predicate lifting is monotone. -/
theorem OpenPredLifting.isMonotone_of_isMonotoneExtendable {pl : OpenPredLifting U_Top T n}
    (h : pl.IsMonotoneExtendable) : pl.IsMonotone := by
  obtain ⟨μ, hm, rfl⟩ := h; exact μ.isMonotone_toOpenPredLifting hm

/-- Every strong open predicate lifting restricts to an extendable open predicate lifting. -/
theorem StrongOpenPredLifting.isExtendable_toOpenPredLifting
    (μ : StrongOpenPredLifting U_Top T n) : μ.toOpenPredLifting.IsExtendable :=
  ⟨μ, rfl⟩

/-- The restriction of a monotone strong open predicate lifting is monotone extendable. -/
theorem StrongOpenPredLifting.isMonotoneExtendable_toOpenPredLifting
    {μ : StrongOpenPredLifting U_Top T n} (hm : μ.IsMonotone) :
    μ.toOpenPredLifting.IsMonotoneExtendable :=
  ⟨μ, hm, rfl⟩

end Arity

/-- A geometric modal signature is extendable if every open predicate lifting in it is
extendable. -/
def GeometricModalSig.IsExtendable (Λ : GeometricModalSig.{u, u', v', w} U_Top T) : Prop :=
  ∀ op : Λ.Op, (Λ.lifting op).IsExtendable

theorem GeometricModalSig.isExtendable_iff (Λ : GeometricModalSig.{u, u', v', w} U_Top T) :
    Λ.IsExtendable ↔ ∀ op : Λ.Op, (Λ.lifting op).IsExtendable := Iff.rfl

/-- A geometric modal signature is monotone extendable if each lifting is monotone
extendable. -/
def GeometricModalSig.IsMonotoneExtendable (Λ : GeometricModalSig.{u, u', v', w} U_Top T) :
    Prop := ∀ op : Λ.Op, (Λ.lifting op).IsMonotoneExtendable

theorem GeometricModalSig.isMonotoneExtendable_iff
    (Λ : GeometricModalSig.{u, u', v', w} U_Top T) :
    Λ.IsMonotoneExtendable ↔ ∀ op : Λ.Op, (Λ.lifting op).IsMonotoneExtendable := Iff.rfl

/-- Every monotone extendable geometric modal signature is extendable. -/
theorem GeometricModalSig.isExtendable_of_isMonotoneExtendable
    {Λ : GeometricModalSig.{u, u', v', w} U_Top T} (h : Λ.IsMonotoneExtendable) :
    Λ.IsExtendable :=
  fun op ↦ OpenPredLifting.isExtendable_of_isMonotoneExtendable (h op)

/-- Every monotone extendable geometric modal signature is monotone. -/
theorem GeometricModalSig.isMonotone_of_isMonotoneExtendable
    {Λ : GeometricModalSig.{u, u', v', w} U_Top T} (h : Λ.IsMonotoneExtendable) :
    Λ.IsMonotone := fun op ↦ OpenPredLifting.isMonotone_of_isMonotoneExtendable (h op)

end StrongLiftingsDef

/-! ### Examples: Vietoris and trivial-functor liftings are extendable (§3.2) -/

section Examples

/-- Monotone strong extension of `vietorisBoxLifting` acting on arbitrary subsets. -/
def vietorisStrongBoxLifting :
    StrongOpenPredLifting compHausToTop.{u} vietorisCompHaus.{u} 1 where
  app X u := {K : Compacts X | (K : Set X) ⊆ u 0}
  naturality _ _ := by ext; exact Set.image_subset_iff.symm
  isOpen_app _ u := Compacts.isOpen_subsets_of_isOpen (u 0).isOpen

@[simp] theorem mem_vietorisStrongBoxLifting_app {X : CompHaus.{u}}
    (u : Fin 1 → Set (compHausToTop.obj X)) (K : Compacts X) :
    K ∈ vietorisStrongBoxLifting.app X u ↔ (K : Set X) ⊆ u 0 := by
  unfold vietorisStrongBoxLifting; rfl

/-- `vietorisBoxLifting` is monotone extendable. -/
theorem vietorisBoxLifting_isMonotoneExtendable : vietorisBoxLifting.{u}.IsMonotoneExtendable :=
  ⟨vietorisStrongBoxLifting.{u}, fun _ _ _ hab _ hx ↦ Set.Subset.trans hx (hab 0), by
    ext X a K; dsimp [StrongOpenPredLifting.toOpenPredLifting, vietorisStrongBoxLifting]; rfl⟩

/-- `vietorisBoxLifting` is extendable. -/
theorem vietorisBoxLifting_isExtendable : vietorisBoxLifting.{u}.IsExtendable :=
  OpenPredLifting.isExtendable_of_isMonotoneExtendable vietorisBoxLifting_isMonotoneExtendable

/-- Monotone strong extension of `vietorisDiamondLifting` acting on arbitrary subsets. -/
def vietorisStrongDiamondLifting :
    StrongOpenPredLifting compHausToTop.{u} vietorisCompHaus.{u} 1 where
  app X u := {K : Compacts X | ((K : Set X) ∩ u 0).Nonempty}
  naturality f _ := by
    ext K
    exact ⟨fun ⟨x, hxK, hx⟩ ↦ ⟨f x, ⟨x, hxK, rfl⟩, hx⟩,
      fun ⟨_, ⟨x, hxK, rfl⟩, hx⟩ ↦ ⟨x, hxK, hx⟩⟩
  isOpen_app _ u := Compacts.isOpen_inter_nonempty_of_isOpen (u 0).isOpen

@[simp] theorem mem_vietorisStrongDiamondLifting_app {X : CompHaus.{u}}
    (u : Fin 1 → Set (compHausToTop.obj X)) (K : Compacts X) :
    K ∈ vietorisStrongDiamondLifting.app X u ↔ ((K : Set X) ∩ u 0).Nonempty := by
  unfold vietorisStrongDiamondLifting; rfl

/-- `vietorisDiamondLifting` is monotone extendable. -/
theorem vietorisDiamondLifting_isMonotoneExtendable :
    vietorisDiamondLifting.{u}.IsMonotoneExtendable :=
  ⟨vietorisStrongDiamondLifting.{u}, fun _ _ _ hab _ ⟨x, hxK, hxa⟩ ↦ ⟨x, hxK, hab 0 hxa⟩, by
    ext X a K; dsimp [StrongOpenPredLifting.toOpenPredLifting, vietorisStrongDiamondLifting]; rfl⟩

/-- `vietorisDiamondLifting` is extendable. -/
theorem vietorisDiamondLifting_isExtendable : vietorisDiamondLifting.{u}.IsExtendable :=
  OpenPredLifting.isExtendable_of_isMonotoneExtendable vietorisDiamondLifting_isMonotoneExtendable

/-- `vietorisSig` is monotone extendable and extendable. -/
theorem vietorisSig_isMonotoneExtendable : vietorisSig.{u}.IsMonotoneExtendable
  | .box => vietorisBoxLifting_isMonotoneExtendable
  | .diamond => vietorisDiamondLifting_isMonotoneExtendable

theorem vietorisSig_isExtendable : vietorisSig.{u}.IsExtendable :=
  GeometricModalSig.isExtendable_of_isMonotoneExtendable vietorisSig_isMonotoneExtendable

/-- Monotone strong extension of `trivialTopLifting` returning `Set.univ`. -/
def trivialStrongTopLifting :
    StrongOpenPredLifting (𝟭 TopCat.{u}) trivialTopFunctor.{u} 1 where
  app _ _ := Set.univ
  naturality _ _ := rfl
  isOpen_app _ _ := isOpen_univ

@[simp] theorem trivialStrongTopLifting_app (X : TopCat.{u}) (u : Fin 1 → Set X) :
    trivialStrongTopLifting.{u}.app X u = Set.univ := by unfold trivialStrongTopLifting; rfl

/-- `trivialTopLifting` is monotone extendable. -/
theorem trivialTopLifting_isMonotoneExtendable : trivialTopLifting.{u}.IsMonotoneExtendable :=
  ⟨trivialStrongTopLifting.{u}, fun _ _ _ _ ↦ Set.Subset.rfl, by
    ext X a x; dsimp [StrongOpenPredLifting.toOpenPredLifting, trivialStrongTopLifting]; rfl⟩

/-- `trivialTopLifting` is extendable. -/
theorem trivialTopLifting_isExtendable : trivialTopLifting.{u}.IsExtendable :=
  OpenPredLifting.isExtendable_of_isMonotoneExtendable trivialTopLifting_isMonotoneExtendable

/-- `trivialTopSig` is monotone extendable and extendable. -/
theorem trivialTopSig_isMonotoneExtendable : trivialTopSig.{u}.IsMonotoneExtendable :=
  fun _ ↦ trivialTopLifting_isMonotoneExtendable

theorem trivialTopSig_isExtendable : trivialTopSig.{u}.IsExtendable :=
  GeometricModalSig.isExtendable_of_isMonotoneExtendable trivialTopSig_isMonotoneExtendable

end Examples

/-! ### Classification via `IndiscreteTwo ^ n` and `prop-ext-open` (§3.2) -/

section ClassificationAndOpenness

/-- A natural transformation `(P̆ ∘ U_Top)^n ⟶ P̆ ∘ U_Top ∘ T` on arbitrary subsets without the
openness condition on opens. -/
@[ext] structure SetLiftNatTrans {C : Type u'} [Category.{v'} C]
    (U_Top : C ⥤ TopCat.{u}) (T : C ⥤ C) (n : ℕ) : Type (max u u' v') where
  /-- Component at `X : C` acting on `n`-tuples of subsets. -/
  app : ∀ X : C, (Fin n → Set (U_Top.obj X)) → Set (U_Top.obj (T.obj X))
  /-- Naturality wrt morphisms `f : X ⟶ Y` in `C`. -/
  naturality : ∀ {X Y : C} (f : X ⟶ Y) (a : Fin n → Set (U_Top.obj Y)),
    app X (fun i ↦ U_Top.map f ⁻¹' a i) = U_Top.map (T.map f) ⁻¹' app Y a

section NatTransAPI
variable {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {n : ℕ}

/-- Forget openness of a strong open predicate lifting to obtain a `SetLiftNatTrans`. -/
def StrongOpenPredLifting.toSetLiftNatTrans
    (μ : StrongOpenPredLifting U_Top T n) : SetLiftNatTrans U_Top T n where
  app := μ.app; naturality := μ.naturality

@[simp] theorem StrongOpenPredLifting.toSetLiftNatTrans_app
    (μ : StrongOpenPredLifting U_Top T n) (X : C) (a : Fin n → Set (U_Top.obj X)) :
    μ.toSetLiftNatTrans.app X a = μ.app X a := by
  unfold StrongOpenPredLifting.toSetLiftNatTrans; rfl

/-- Promote a `SetLiftNatTrans` sending open tuples to opens into a `StrongOpenPredLifting`. -/
def SetLiftNatTrans.toStrongOpenPredLifting (μ : SetLiftNatTrans U_Top T n)
    (hOpen : ∀ (X : C) (a : Fin n → Opens (U_Top.obj X)),
      IsOpen (μ.app X (fun i ↦ (a i : Set (U_Top.obj X))))) :
    StrongOpenPredLifting U_Top T n where
  app := μ.app; naturality := μ.naturality; isOpen_app := hOpen

@[simp] theorem SetLiftNatTrans.toStrongOpenPredLifting_app (μ : SetLiftNatTrans U_Top T n)
    (hOpen : ∀ (X : C) (a : Fin n → Opens (U_Top.obj X)),
      IsOpen (μ.app X (fun i ↦ (a i : Set (U_Top.obj X)))))
    (X : C) (a : Fin n → Set (U_Top.obj X)) :
    (μ.toStrongOpenPredLifting hOpen).app X a = μ.app X a := by
  unfold SetLiftNatTrans.toStrongOpenPredLifting; rfl
end NatTransAPI

/-- Bijection between `n`-ary set-level natural transformations `SetLiftNatTrans P.ι T n` and
subsets of `T (IndiscreteTwo ^ n)`. -/
noncomputable def setLiftNatTransEquivIndiscreteTwo (P : ObjectProperty TopCat.{u}) {n : ℕ}
    (hTwo : P (indiscreteTwoPowTop.{u} n)) (T : P.FullSubcategory ⥤ P.FullSubcategory) :
    SetLiftNatTrans P.ι T n ≃ Set (P.ι.obj (T.obj ⟨indiscreteTwoPowTop.{u} n, hTwo⟩)) where
  toFun μ := μ.app ⟨indiscreteTwoPowTop.{u} n, hTwo⟩
    (fun i ↦ (fun x ↦ x i) ⁻¹' {s : IndiscreteTwo.{u} | s.val.down = true})
  invFun c :=
    { app := fun X a ↦ P.ι.map (T.map (P.fullyFaithfulι.preimage (X := X)
        (Y := ⟨indiscreteTwoPowTop.{u} n, hTwo⟩) (TopCat.ofHom (charSetTuple.{u} a)))) ⁻¹' c
      naturality := fun {X Y} f a ↦ by
        have hpre : P.fullyFaithfulι.preimage (X := X) (Y := ⟨indiscreteTwoPowTop.{u} n, hTwo⟩)
              (TopCat.ofHom (charSetTuple.{u} (fun i ↦ P.ι.map f ⁻¹' a i))) =
            f ≫ P.fullyFaithfulι.preimage (X := Y) (Y := ⟨indiscreteTwoPowTop.{u} n, hTwo⟩)
              (TopCat.ofHom (charSetTuple.{u} a)) := by
          apply P.ι.map_injective; simp only [Functor.map_comp]; ext x; funext i; rfl
        rw [hpre, T.map_comp, P.ι.map_comp, Set.preimage_preimage]; rfl }
  left_inv μ := by
    ext X a x
    let χ : X ⟶ ⟨indiscreteTwoPowTop.{u} n, hTwo⟩ :=
      P.fullyFaithfulι.preimage (TopCat.ofHom (charSetTuple.{u} a))
    let p₀ : Fin n → Set (P.ι.obj ⟨indiscreteTwoPowTop.{u} n, hTwo⟩) :=
      fun i ↦ (fun y ↦ y i) ⁻¹' {s : IndiscreteTwo.{u} | s.val.down = true}
    change x ∈ P.ι.map (T.map χ) ⁻¹' μ.app ⟨indiscreteTwoPowTop.{u} n, hTwo⟩ p₀ ↔ x ∈ μ.app X a
    have hpre : (fun i ↦ P.ι.map χ ⁻¹' p₀ i) = a := by
      funext i; ext z; change ((charSetTuple.{u} a z i).val.down = true) ↔ z ∈ a i; simp
    rw [← μ.naturality χ p₀, hpre]
  right_inv c := by
    let twoObj : P.FullSubcategory := ⟨indiscreteTwoPowTop.{u} n, hTwo⟩
    let p₀ : Fin n → Set (P.ι.obj twoObj) :=
      fun i ↦ (fun y ↦ y i) ⁻¹' {s : IndiscreteTwo.{u} | s.val.down = true}
    have hid : P.fullyFaithfulι.preimage (X := twoObj) (Y := twoObj)
        (TopCat.ofHom (charSetTuple.{u} p₀)) = 𝟙 twoObj := by
      apply P.ι.map_injective; apply TopCat.hom_ext; ext y; funext i
      refine IndiscreteTwo.ext (ULift.down_injective (Bool.eq_iff_iff.mpr ?_))
      change ((charSetTuple.{u} p₀ y i).val.down = true) ↔ (y i).val.down = true; simp [p₀]
    change P.ι.map (T.map (P.fullyFaithfulι.preimage (X := twoObj) (Y := twoObj)
      (TopCat.ofHom (charSetTuple.{u} p₀)))) ⁻¹' c = c
    rw [hid, T.map_id, P.ι.map_id]; rfl

theorem setLiftNatTransEquivIndiscreteTwo_apply (P : ObjectProperty TopCat.{u}) {n : ℕ}
    (hTwo : P (indiscreteTwoPowTop.{u} n)) (T : P.FullSubcategory ⥤ P.FullSubcategory)
    (μ : SetLiftNatTrans P.ι T n) :
    setLiftNatTransEquivIndiscreteTwo P hTwo T μ =
      μ.app ⟨indiscreteTwoPowTop.{u} n, hTwo⟩
        (fun i ↦ (fun x ↦ x i) ⁻¹' {s : IndiscreteTwo.{u} | s.val.down = true}) := by
  unfold setLiftNatTransEquivIndiscreteTwo; rfl

theorem setLiftNatTransEquivIndiscreteTwo_symm_app (P : ObjectProperty TopCat.{u}) {n : ℕ}
    (hTwo : P (indiscreteTwoPowTop.{u} n)) (T : P.FullSubcategory ⥤ P.FullSubcategory)
    (c : Set (P.ι.obj (T.obj ⟨indiscreteTwoPowTop.{u} n, hTwo⟩)))
    (X : P.FullSubcategory) (a : Fin n → Set (P.ι.obj X)) :
    ((setLiftNatTransEquivIndiscreteTwo P hTwo T).symm c).app X a =
      P.ι.map (T.map (P.fullyFaithfulι.preimage (X := X)
        (Y := ⟨indiscreteTwoPowTop.{u} n, hTwo⟩) (TopCat.ofHom (charSetTuple.{u} a)))) ⁻¹' c := by
  unfold setLiftNatTransEquivIndiscreteTwo; rfl

private noncomputable def sierpinskiProjOpens (P : ObjectProperty TopCat.{u}) {n : ℕ}
    (hSier : P (sierpinskiPowTop.{u} n)) :
    Fin n → Opens (P.ι.obj ⟨sierpinskiPowTop.{u} n, hSier⟩) :=
  fun i ↦ Opens.comap (ContinuousMap.eval i) sierpinskiTrue

private lemma preimage_charSetTuple_sierpinski_eq (P : ObjectProperty TopCat.{u}) {n : ℕ}
    (hSier : P (sierpinskiPowTop.{u} n)) (hTwo : P (indiscreteTwoPowTop.{u} n)) :
    P.fullyFaithfulι.preimage (X := ⟨sierpinskiPowTop.{u} n, hSier⟩)
      (Y := ⟨indiscreteTwoPowTop.{u} n, hTwo⟩)
      (TopCat.ofHom (charSetTuple.{u}
        (fun i ↦ (sierpinskiProjOpens P hSier i :
          Set (P.ι.obj ⟨sierpinskiPowTop.{u} n, hSier⟩))))) =
      P.fullyFaithfulι.preimage (X := ⟨sierpinskiPowTop.{u} n, hSier⟩)
        (Y := ⟨indiscreteTwoPowTop.{u} n, hTwo⟩)
        (TopCat.ofHom (sierpinskiPowToTwo.{u} n)) := by
  apply P.ι.map_injective; apply TopCat.hom_ext; ext s; funext i
  refine IndiscreteTwo.ext (ULift.down_injective (Bool.eq_iff_iff.mpr ?_))
  change (charSet.{u} _ s).val.down = true ↔ (sierpinskiToTwo (s i)).val.down = true
  rw [charSet_apply]; exact Iff.rfl

/-- The natural transformation `μ^c` induced by `c ⊆ T (IndiscreteTwo ^ n)` sends every
`n`-tuple of open subsets to an open subset iff `(T s^n)⁻¹(c)` is open in `T (Sierpinski ^ n)`
for arbitrary arity `n : ℕ`. -/
theorem isOpen_setLiftNatTrans_symm_iff (P : ObjectProperty TopCat.{u}) {n : ℕ}
    (hSier : P (sierpinskiPowTop.{u} n)) (hTwo : P (indiscreteTwoPowTop.{u} n))
    (T : P.FullSubcategory ⥤ P.FullSubcategory)
    (c : Set (P.ι.obj (T.obj ⟨indiscreteTwoPowTop.{u} n, hTwo⟩))) :
    (∀ (X : P.FullSubcategory) (a : Fin n → Opens (P.ι.obj X)),
      IsOpen (((setLiftNatTransEquivIndiscreteTwo P hTwo T).symm c).app X
        (fun i ↦ (a i : Set (P.ι.obj X))))) ↔
      IsOpen (P.ι.map (T.map (P.fullyFaithfulι.preimage
        (X := ⟨sierpinskiPowTop.{u} n, hSier⟩) (Y := ⟨indiscreteTwoPowTop.{u} n, hTwo⟩)
        (TopCat.ofHom (sierpinskiPowToTwo.{u} n)))) ⁻¹' c) := by
  constructor
  · intro hOpen
    have h := hOpen ⟨sierpinskiPowTop.{u} n, hSier⟩ (sierpinskiProjOpens P hSier)
    rw [setLiftNatTransEquivIndiscreteTwo_symm_app] at h
    exact Eq.mp (congrArg (fun k ↦ IsOpen (P.ι.map (T.map k) ⁻¹' c))
      (preimage_charSetTuple_sierpinski_eq P hSier hTwo)) h
  · intro hsOpen X a
    let χOpen : X ⟶ ⟨sierpinskiPowTop.{u} n, hSier⟩ :=
      P.fullyFaithfulι.preimage (TopCat.ofHom (charOpenTuple.{u} a))
    let χSet : X ⟶ ⟨indiscreteTwoPowTop.{u} n, hTwo⟩ :=
      P.fullyFaithfulι.preimage (TopCat.ofHom (charSetTuple.{u} (fun i ↦ (a i : Set (P.ι.obj X)))))
    have hcomp : χSet = χOpen ≫ P.fullyFaithfulι.preimage
        (X := ⟨sierpinskiPowTop.{u} n, hSier⟩) (Y := ⟨indiscreteTwoPowTop.{u} n, hTwo⟩)
        (TopCat.ofHom (sierpinskiPowToTwo.{u} n)) := by
      apply P.ι.map_injective; rw [P.ι.map_comp]; apply TopCat.hom_ext; apply ContinuousMap.ext
      exact fun x ↦ congrFun (sierpinskiPowToTwo_comp_charOpenTuple.{u} a).symm x
    rw [setLiftNatTransEquivIndiscreteTwo_symm_app]
    change IsOpen (P.ι.map (T.map χSet) ⁻¹' c)
    rw [hcomp, T.map_comp, P.ι.map_comp]
    exact hsOpen.preimage (P.ι.map (T.map χOpen)).hom.continuous

/-- The natural transformation `μ^c` associated to `c ⊆ T (IndiscreteTwo ^ n)` extends to a
`StrongOpenPredLifting` iff `(T s^n)⁻¹(c)` is open in `T (Sierpinski ^ n)` for all `n : ℕ`. -/
theorem exists_strongOpenPredLifting_setLiftNatTrans_symm_iff
    (P : ObjectProperty TopCat.{u}) {n : ℕ}
    (hSier : P (sierpinskiPowTop.{u} n)) (hTwo : P (indiscreteTwoPowTop.{u} n))
    (T : P.FullSubcategory ⥤ P.FullSubcategory)
    (c : Set (P.ι.obj (T.obj ⟨indiscreteTwoPowTop.{u} n, hTwo⟩))) :
    (∃ μ : StrongOpenPredLifting P.ι T n,
      μ.toSetLiftNatTrans = (setLiftNatTransEquivIndiscreteTwo P hTwo T).symm c) ↔
      IsOpen (P.ι.map (T.map (P.fullyFaithfulι.preimage
        (X := ⟨sierpinskiPowTop.{u} n, hSier⟩) (Y := ⟨indiscreteTwoPowTop.{u} n, hTwo⟩)
        (TopCat.ofHom (sierpinskiPowToTwo.{u} n)))) ⁻¹' c) := by
  rw [← isOpen_setLiftNatTrans_symm_iff P hSier hTwo T c]
  refine ⟨?_, fun hOpen ↦
    ⟨((setLiftNatTransEquivIndiscreteTwo P hTwo T).symm c).toStrongOpenPredLifting hOpen,
      by ext X a x; simp⟩⟩
  rintro ⟨μ, hμ⟩ X a; have h := μ.isOpen_app X a
  rwa [← μ.toSetLiftNatTrans_app X, hμ] at h

end ClassificationAndOpenness

/-! ### Sufficient conditions for open predicate liftings to be extendable (§3.2) -/

section SufficientConditions

/-- If `T` maps `s_n : Sierpinski ^ n ⟶ IndiscreteTwo ^ n` to an injective function, then every
`n`-ary open predicate lifting for `T` is extendable. -/
theorem isExtendable_of_injective_map_sierpinskiPowToTwo
    (P : ObjectProperty TopCat.{u}) {n : ℕ}
    (hSier : P (sierpinskiPowTop.{u} n)) (hTwo : P (indiscreteTwoPowTop.{u} n))
    (T : P.FullSubcategory ⥤ P.FullSubcategory)
    (hinj : Function.Injective (P.ι.map (T.map (P.fullyFaithfulι.preimage
      (X := ⟨sierpinskiPowTop.{u} n, hSier⟩) (Y := ⟨indiscreteTwoPowTop.{u} n, hTwo⟩)
      (TopCat.ofHom (sierpinskiPowToTwo.{u} n))))))
    (pl : OpenPredLifting P.ι T n) : pl.IsExtendable := by
  let s_n : (⟨sierpinskiPowTop.{u} n, hSier⟩ : P.FullSubcategory) ⟶
      ⟨indiscreteTwoPowTop.{u} n, hTwo⟩ :=
    P.fullyFaithfulι.preimage (TopCat.ofHom (sierpinskiPowToTwo.{u} n))
  let o := openPredLiftingEquivSierpinskiOpens P hSier T pl
  let c : Set (P.ι.obj (T.obj ⟨indiscreteTwoPowTop.{u} n, hTwo⟩)) :=
    P.ι.map (T.map s_n) '' (o : Set _)
  have hpre : P.ι.map (T.map s_n) ⁻¹' c = (o : Set _) := Set.preimage_image_eq _ hinj
  have hOpen : ∀ (X : P.FullSubcategory) (a : Fin n → Opens (P.ι.obj X)),
      IsOpen (((setLiftNatTransEquivIndiscreteTwo P hTwo T).symm c).app X
        (fun i ↦ (a i : Set (P.ι.obj X)))) := by
    rw [isOpen_setLiftNatTrans_symm_iff P hSier hTwo T c]
    change IsOpen (P.ι.map (T.map s_n) ⁻¹' c); rw [hpre]; exact o.isOpen
  let μ := ((setLiftNatTransEquivIndiscreteTwo P hTwo T).symm c).toStrongOpenPredLifting hOpen
  refine ⟨μ, (openPredLiftingEquivSierpinskiOpens P hSier T).injective
    (Opens.ext (Set.ext fun x ↦ ?_))⟩
  rw [SetLike.mem_coe, openPredLiftingEquivSierpinskiOpens_apply]
  change x ∈ μ.toOpenPredLifting.app ⟨sierpinskiPowTop.{u} n, hSier⟩
    (sierpinskiProjOpens P hSier) ↔ x ∈ (o : Set _)
  rw [StrongOpenPredLifting.mem_toOpenPredLifting_app]
  dsimp only [μ]
  rw [SetLiftNatTrans.toStrongOpenPredLifting_app, setLiftNatTransEquivIndiscreteTwo_symm_app]
  exact (iff_of_eq (congrArg (fun k ↦ x ∈ P.ι.map (T.map k) ⁻¹' c)
    (preimage_charSetTuple_sierpinski_eq P hSier hTwo))).trans (iff_of_eq (congrArg (x ∈ ·) hpre))

/-- If `T` preserves injective morphisms, then every `n`-ary open predicate lifting for `T` is
extendable (whenever `Sierpinski ^ n` and `IndiscreteTwo ^ n` belong to `P`). -/
theorem isExtendable_of_preserves_injective
    (P : ObjectProperty TopCat.{u}) {n : ℕ}
    (hSier : P (sierpinskiPowTop.{u} n)) (hTwo : P (indiscreteTwoPowTop.{u} n))
    (T : P.FullSubcategory ⥤ P.FullSubcategory)
    (hPres : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y),
      Function.Injective (P.ι.map f) → Function.Injective (P.ι.map (T.map f)))
    (pl : OpenPredLifting P.ι T n) : pl.IsExtendable :=
  isExtendable_of_injective_map_sierpinskiPowToTwo P hSier hTwo T
    (hPres _ (sierpinskiPowToTwo_bijective.{u} n).injective) pl

/-- Object wrapper for the pre-category `pre(C)` whose morphisms `X ⟶ Y` are arbitrary (not
necessarily continuous) functions `U_Top.obj X.obj → U_Top.obj Y.obj`. -/
@[ext] structure PreCat {C : Type u'} [Category.{v'} C] (U_Top : C ⥤ TopCat.{u}) :
    Type u' where
  /-- Underlying object in `C`. -/
  obj : C

instance instCategoryPreCat {C : Type u'} [Category.{v'} C] (U_Top : C ⥤ TopCat.{u}) :
    Category.{u} (PreCat U_Top) where
  Hom X Y := U_Top.obj X.obj → U_Top.obj Y.obj
  id _ := id
  comp f g := g ∘ f

/-- Canonical faithful inclusion functor `C ⥤ PreCat U_Top`. -/
@[expose] def preCatIncl {C : Type u'} [Category.{v'} C] (U_Top : C ⥤ TopCat.{u}) :
    C ⥤ PreCat U_Top where
  obj X := ⟨X⟩
  map f := ⇑(U_Top.map f)
  map_id _ := by funext x; simp; rfl
  map_comp _ _ := by funext x; simp; rfl

@[simp] theorem preCatIncl_obj {C : Type u'} [Category.{v'} C] (U_Top : C ⥤ TopCat.{u}) (X : C) :
    (preCatIncl U_Top).obj X = ⟨X⟩ := rfl

@[simp] theorem preCatIncl_map {C : Type u'} [Category.{v'} C] (U_Top : C ⥤ TopCat.{u})
    {X Y : C} (f : X ⟶ Y) : (preCatIncl U_Top).map f = ⇑(U_Top.map f) := rfl

/-- An endofunctor `T : C ⥤ C` extends to `PreCat U_Top` if there exists an endofunctor on
`PreCat U_Top` extending `T` along `preCatIncl U_Top`. -/
def ExtendsToPreCat {C : Type u'} [Category.{v'} C]
    (U_Top : C ⥤ TopCat.{u}) (T : C ⥤ C) : Prop :=
  ∃ T_pre : PreCat U_Top ⥤ PreCat U_Top, preCatIncl U_Top ⋙ T_pre = T ⋙ preCatIncl U_Top

theorem extendsToPreCat_iff {C : Type u'} [Category.{v'} C]
    (U_Top : C ⥤ TopCat.{u}) (T : C ⥤ C) :
    ExtendsToPreCat U_Top T ↔ ∃ T_pre : PreCat U_Top ⥤ PreCat U_Top,
      preCatIncl U_Top ⋙ T_pre = T ⋙ preCatIncl U_Top := Iff.rfl

/-- If `T` extends to `PreCat U_Top`, then any morphism `f : X ⟶ Y` with a set-theoretic left
inverse is mapped to an injective function `U_Top.map (T.map f)`. -/
theorem injective_of_extendsToPreCat_of_hasLeftInverse {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} (hExt : ExtendsToPreCat U_Top T)
    {X Y : C} (f : X ⟶ Y) (g : U_Top.obj Y → U_Top.obj X) (hg : ∀ x, g (U_Top.map f x) = x) :
    Function.Injective (U_Top.map (T.map f)) := by
  obtain ⟨T_pre, hEq⟩ := hExt
  let gHom : (preCatIncl U_Top).obj Y ⟶ (preCatIncl U_Top).obj X := g
  have hX : T_pre.obj ((preCatIncl U_Top).obj X) = (preCatIncl U_Top).obj (T.obj X) :=
    Functor.congr_obj hEq X
  have hY : T_pre.obj ((preCatIncl U_Top).obj Y) = (preCatIncl U_Top).obj (T.obj Y) :=
    Functor.congr_obj hEq Y
  have hfEq : T_pre.map ((preCatIncl U_Top).map f) =
      eqToHom hX ≫ (preCatIncl U_Top).map (T.map f) ≫ eqToHom hY.symm :=
    Functor.congr_hom hEq f
  have h1 : eqToHom hX.symm ≫ T_pre.map ((preCatIncl U_Top).map f) ≫ eqToHom hY =
      (preCatIncl U_Top).map (T.map f) := by
    rw [hfEq]; simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      eqToHom_trans, Category.comp_id]
  let k : (preCatIncl U_Top).obj (T.obj Y) ⟶ (preCatIncl U_Top).obj (T.obj X) :=
    eqToHom hY.symm ≫ T_pre.map gHom ≫ eqToHom hX
  have hk : (preCatIncl U_Top).map (T.map f) ≫ k = 𝟙 ((preCatIncl U_Top).obj (T.obj X)) := by
    have hfg : (preCatIncl U_Top).map f ≫ gHom = 𝟙 _ := by funext x; exact hg x
    rw [← h1]; dsimp only [k]; simp only [Category.assoc]
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc (T_pre.map _),
      ← T_pre.map_comp, hfg, T_pre.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  intro z₁ z₂ hz
  have hz₁ : k (U_Top.map (T.map f) z₁) = z₁ := congrFun hk z₁
  have hz₂ : k (U_Top.map (T.map f) z₂) = z₂ := congrFun hk z₂
  rw [← hz₁, ← hz₂, hz]

/-- If `T` extends to `PreCat U_Top`, then `T` sends any injective morphism with nonempty domain
to an injective morphism. -/
theorem injective_of_extendsToPreCat {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} (hExt : ExtendsToPreCat U_Top T)
    {X Y : C} [Nonempty (U_Top.obj X)] (f : X ⟶ Y) (hf : Function.Injective (U_Top.map f)) :
    Function.Injective (U_Top.map (T.map f)) := by
  classical
  exact injective_of_extendsToPreCat_of_hasLeftInverse hExt f (Function.invFun (U_Top.map f))
    (Function.leftInverse_invFun hf)

/-- If `T` extends to `PreCat P.ι`, then every `n`-ary open predicate lifting for `T` is
extendable (whenever `Sierpinski ^ n` and `IndiscreteTwo ^ n` belong to `P`). -/
theorem isExtendable_of_extendsToPreCat
    (P : ObjectProperty TopCat.{u}) {n : ℕ}
    (hSier : P (sierpinskiPowTop.{u} n)) (hTwo : P (indiscreteTwoPowTop.{u} n))
    (T : P.FullSubcategory ⥤ P.FullSubcategory) (hExt : ExtendsToPreCat P.ι T)
    (pl : OpenPredLifting P.ι T n) : pl.IsExtendable := by
  refine isExtendable_of_injective_map_sierpinskiPowToTwo P hSier hTwo T ?_ pl
  have : Nonempty (P.ι.obj ⟨sierpinskiPowTop.{u} n, hSier⟩) := ⟨fun _ ↦ ⟨ULift.up true⟩⟩
  exact injective_of_extendsToPreCat hExt _ (sierpinskiPowToTwo_bijective.{u} n).injective

/-- The constant functor `trivialTopFunctor` extends to `PreCat (𝟭 TopCat.{u})`. -/
theorem trivialTopFunctor_extendsToPreCat :
    ExtendsToPreCat (𝟭 TopCat.{u}) trivialTopFunctor.{u} := by
  refine ⟨{ obj := fun _ ↦ ⟨indiscreteTwoTop.{u}⟩, map := fun _ ↦ id }, ?_⟩
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ ?_
  simp only [Functor.id_obj, Functor.comp_obj, preCatIncl_obj, Functor.comp_map,
    trivialTopFunctor_obj, eqToHom_refl, trivialTopFunctor_map, preCatIncl_map,
    Functor.id_map, TopCat.hom_id, ContinuousMap.coe_id, Category.id_comp]
  funext x; rfl

end SufficientConditions

/-! ### Monotone liftings on compact Hausdorff spaces are monotone extendable (§3.2) -/

section CompactHausdorffExtendable

private theorem strongExtension_iInter_opens_eq {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C} {n : ℕ} (pl : OpenPredLifting U_Top T n)
    (hm : pl.IsMonotone) (X : C) (a : Fin n → Opens (U_Top.obj X)) :
    (⋂ (c : Fin n → Opens (U_Top.obj X))
        (_ : ∀ i, (a i : Set (U_Top.obj X)) ⊆ (c i : Set (U_Top.obj X))),
      (pl.app X c : Set (U_Top.obj (T.obj X)))) =
      (pl.app X a : Set (U_Top.obj (T.obj X))) := by
  ext x; simp only [Set.mem_iInter, SetLike.mem_coe]
  exact ⟨fun h ↦ h a fun _ _ hy ↦ hy, fun hx c hc ↦ pl.mono_of_isMonotone hm X hc hx⟩

private theorem naturality_mem_iff {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}}
    {T : C ⥤ C} {n : ℕ} (pl : OpenPredLifting U_Top T n) {X X' : C} (f : X ⟶ X')
    (a' : Fin n → Opens (U_Top.obj X')) (x : U_Top.obj (T.obj X)) :
    x ∈ (pl.app X (fun i ↦ Opens.comap (U_Top.map f).hom (a' i)) : Set _) ↔
      U_Top.map (T.map f) x ∈ (pl.app X' a' : Set _) :=
  iff_of_eq (congrArg (fun u : Opens _ ↦ x ∈ (u : Set _)) (pl.naturality f a'))

private def strongExtensionOfCompactT2 {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C}
    (hKH : ∀ X : C, CompactSpace (U_Top.obj X) ∧ T2Space (U_Top.obj X))
    {n : ℕ} (pl : OpenPredLifting U_Top T n) (hm : pl.IsMonotone) :
    StrongOpenPredLifting U_Top T n where
  app X b :=
    ⋂ (a : Fin n → Opens (U_Top.obj X)) (_ : ∀ i, b i ⊆ (a i : Set (U_Top.obj X))),
      (pl.app X a : Set (U_Top.obj (T.obj X)))
  naturality {X X'} f b' := by
    ext x; simp only [Set.mem_preimage, Set.mem_iInter]; constructor
    · intro h a' ha'
      exact (naturality_mem_iff pl f a' x).mp
        (h (fun i ↦ Opens.comap (U_Top.map f).hom (a' i)) fun i _ hy ↦ ha' i hy)
    · intro h c hc
      have : CompactSpace (U_Top.obj X) := (hKH X).1
      have : T2Space (U_Top.obj X') := (hKH X').2
      let a' : Fin n → Opens (U_Top.obj X') := fun i ↦
        ⟨((U_Top.map f).hom '' ((c i : Set (U_Top.obj X))ᶜ))ᶜ,
          (((c i).isOpen.isClosed_compl.isCompact.image
            (U_Top.map f).hom.continuous).isClosed).isOpen_compl⟩
      have hx' := h a' fun i _ hyb ⟨_, hxc, hfx⟩ ↦ hxc (hc i (by simpa [hfx] using hyb))
      have hsub : ∀ i, Opens.comap (U_Top.map f).hom (a' i) ≤ c i :=
        fun i _ hx ↦ by_contra fun hxc ↦ hx ⟨_, hxc, rfl⟩
      exact pl.mono_of_isMonotone hm X hsub ((naturality_mem_iff pl f a' x).mpr hx')
  isOpen_app X a := by
    rw [strongExtension_iInter_opens_eq pl hm X a]; exact (pl.app X a).isOpen

private theorem strongExtensionOfCompactT2_isMonotone {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C}
    (hKH : ∀ X : C, CompactSpace (U_Top.obj X) ∧ T2Space (U_Top.obj X))
    {n : ℕ} (pl : OpenPredLifting U_Top T n) (hm : pl.IsMonotone) :
    (strongExtensionOfCompactT2 hKH pl hm).IsMonotone := fun X b₁ b₂ hb x hx ↦ by
  simp only [strongExtensionOfCompactT2, Set.mem_iInter] at hx ⊢
  exact fun a ha ↦ hx a fun i ↦ Set.Subset.trans (hb i) (ha i)

private theorem strongExtensionOfCompactT2_toOpenPredLifting {C : Type u'} [Category.{v'} C]
    {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C}
    (hKH : ∀ X : C, CompactSpace (U_Top.obj X) ∧ T2Space (U_Top.obj X))
    {n : ℕ} (pl : OpenPredLifting U_Top T n) (hm : pl.IsMonotone) :
    (strongExtensionOfCompactT2 hKH pl hm).toOpenPredLifting = pl := by
  ext X a x; rw [SetLike.mem_coe, StrongOpenPredLifting.mem_toOpenPredLifting_app]
  exact iff_of_eq (congrArg (x ∈ ·) (strongExtension_iInter_opens_eq pl hm X a))

/-- Every monotone `n`-ary open predicate lifting over compact Hausdorff spaces is monotone
extendable. -/
theorem OpenPredLifting.isMonotoneExtendable_of_isMonotone_of_compactT2
    {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C}
    (hKH : ∀ X : C, CompactSpace (U_Top.obj X) ∧ T2Space (U_Top.obj X))
    {n : ℕ} {pl : OpenPredLifting U_Top T n} (hm : pl.IsMonotone) : pl.IsMonotoneExtendable :=
  ⟨strongExtensionOfCompactT2 hKH pl hm,
    strongExtensionOfCompactT2_isMonotone hKH pl hm,
    strongExtensionOfCompactT2_toOpenPredLifting hKH pl hm⟩

/-- Every monotone geometric modal signature over compact Hausdorff spaces is monotone
extendable. -/
theorem GeometricModalSig.isMonotoneExtendable_of_isMonotone_of_compactT2
    {C : Type u'} [Category.{v'} C] {U_Top : C ⥤ TopCat.{u}} {T : C ⥤ C}
    (hKH : ∀ X : C, CompactSpace (U_Top.obj X) ∧ T2Space (U_Top.obj X))
    {Λ : GeometricModalSig.{u, u', v', w} U_Top T} (hm : Λ.IsMonotone) :
    Λ.IsMonotoneExtendable :=
  fun op ↦ OpenPredLifting.isMonotoneExtendable_of_isMonotone_of_compactT2 hKH (hm op)

variable {T : CompHaus.{u} ⥤ CompHaus.{u}}

/-- Canonical monotone strong extension `λ̃` of a monotone `n`-ary open predicate lifting
`pl : OpenPredLifting compHausToTop T n` on `CompHaus`. -/
def strongExtension {n : ℕ} (pl : OpenPredLifting compHausToTop.{u} T n) (hm : pl.IsMonotone) :
    StrongOpenPredLifting compHausToTop.{u} T n :=
  strongExtensionOfCompactT2 (fun X ↦ ⟨X.is_compact, X.is_hausdorff⟩) pl hm

@[simp] theorem mem_strongExtension_app {n : ℕ} (pl : OpenPredLifting compHausToTop.{u} T n)
    (hm : pl.IsMonotone) (X : CompHaus.{u}) (b : Fin n → Set (compHausToTop.obj X))
    (x : compHausToTop.obj (T.obj X)) :
    x ∈ (strongExtension pl hm).app X b ↔
      ∀ a : Fin n → Opens (compHausToTop.obj X),
        (∀ i, b i ⊆ (a i : Set (compHausToTop.obj X))) → x ∈ pl.app X a := by
  unfold strongExtension strongExtensionOfCompactT2; simp

/-- `strongExtension pl hm` equals the intersection of `pl.app X a` over open supersets `a`. -/
theorem strongExtension_app_eq_sInter {n : ℕ} (pl : OpenPredLifting compHausToTop.{u} T n)
    (hm : pl.IsMonotone) (X : CompHaus.{u}) (b : Fin n → Set (compHausToTop.obj X)) :
    (strongExtension pl hm).app X b =
      ⋂₀ {S : Set (compHausToTop.obj (T.obj X)) |
        ∃ a : Fin n → Opens (compHausToTop.obj X),
          (∀ i, b i ⊆ (a i : Set (compHausToTop.obj X))) ∧ S = (pl.app X a : Set _)} := by
  ext x; simp only [mem_strongExtension_app, Set.mem_sInter, Set.mem_ofPred_eq]
  exact ⟨by rintro h _ ⟨a, ha, rfl⟩; exact h a ha,
    fun h a ha ↦ h (pl.app X a : Set _) ⟨a, ha, rfl⟩⟩

/-- `strongExtension pl hm` is monotone for every arity `n : ℕ`. -/
theorem strongExtension_isMonotone {n : ℕ} (pl : OpenPredLifting compHausToTop.{u} T n)
    (hm : pl.IsMonotone) : (strongExtension pl hm).IsMonotone :=
  strongExtensionOfCompactT2_isMonotone (fun X ↦ ⟨X.is_compact, X.is_hausdorff⟩) pl hm

/-- `strongExtension pl hm` restricts to `pl` for every arity `n : ℕ`. -/
theorem strongExtension_toOpenPredLifting {n : ℕ} (pl : OpenPredLifting compHausToTop.{u} T n)
    (hm : pl.IsMonotone) : (strongExtension pl hm).toOpenPredLifting = pl :=
  strongExtensionOfCompactT2_toOpenPredLifting (fun X ↦ ⟨X.is_compact, X.is_hausdorff⟩) pl hm

/-- Every monotone `n`-ary open predicate lifting on `CompHaus` is monotone extendable. -/
theorem OpenPredLifting.isMonotoneExtendable_of_isMonotone_compHaus {n : ℕ}
    {pl : OpenPredLifting compHausToTop.{u} T n} (hm : pl.IsMonotone) :
    pl.IsMonotoneExtendable :=
  ⟨strongExtension pl hm, strongExtension_isMonotone pl hm,
    strongExtension_toOpenPredLifting pl hm⟩

/-- Every monotone geometric modal signature on `CompHaus` is monotone extendable. -/
theorem GeometricModalSig.isMonotoneExtendable_of_isMonotone_compHaus
    {Λ : GeometricModalSig.{u, u + 1, u, w} compHausToTop.{u} T} (hm : Λ.IsMonotone) :
    Λ.IsMonotoneExtendable :=
  fun op ↦ OpenPredLifting.isMonotoneExtendable_of_isMonotone_compHaus (hm op)

/-- Every monotone `n`-ary open predicate lifting on `CompHausProp.FullSubcategory` is monotone
extendable. -/
theorem OpenPredLifting.isMonotoneExtendable_of_isMonotone_compHausProp
    {T : CompHausProp.{u}.FullSubcategory ⥤ CompHausProp.{u}.FullSubcategory} {n : ℕ}
    {pl : OpenPredLifting CompHausProp.{u}.ι T n} (hm : pl.IsMonotone) :
    pl.IsMonotoneExtendable :=
  OpenPredLifting.isMonotoneExtendable_of_isMonotone_of_compactT2 (fun X ↦ X.property) hm

/-- Every monotone geometric modal signature on `CompHausProp.FullSubcategory` is monotone
extendable. -/
theorem GeometricModalSig.isMonotoneExtendable_of_isMonotone_compHausProp
    {T : CompHausProp.{u}.FullSubcategory ⥤ CompHausProp.{u}.FullSubcategory}
    {Λ : GeometricModalSig.{u, u + 1, u, w} CompHausProp.{u}.ι T} (hm : Λ.IsMonotone) :
    Λ.IsMonotoneExtendable :=
  fun op ↦ OpenPredLifting.isMonotoneExtendable_of_isMonotone_compHausProp (hm op)

end CompactHausdorffExtendable

/-! ### Non-vacuity witnesses -/

section NonVacuity

/-- Non-vacuity of monotone extendable signatures and `strongExtension` on the non-subsingleton
compact Hausdorff space `PUnit.{u + 1} ⊕ PUnit.{u + 1}`. -/
theorem vietorisSig_monotoneExtendable_witness :
    ∃ (X : CompHaus.{u}) (U : Opens (compHausToTop.obj X))
      (K₁ K₀ : compHausToTop.obj (vietorisCompHaus.{u}.obj X)),
      K₁ ≠ K₀ ∧ vietorisSig.{u}.IsMonotoneExtendable ∧
        (let hm := vietorisBoxLifting.{u}.isMonotone_of_isMonotoneExtendable
          vietorisBoxLifting_isMonotoneExtendable
        K₁ ∈ (strongExtension vietorisBoxLifting.{u} hm).app X (fun _ ↦ (U : Set _)) ∧
        K₀ ∉ (strongExtension vietorisBoxLifting.{u} hm).app X (fun _ ↦ (U : Set _))) := by
  let X : CompHaus.{u} := CompHaus.of (PUnit.{u + 1} ⊕ PUnit.{u + 1})
  let U : Opens (compHausToTop.obj X) :=
    ⟨{(Sum.inl PUnit.unit : compHausToTop.obj X)}, by
      have : T2Space (compHausToTop.obj X) := X.is_hausdorff
      have hEq : ({(Sum.inl PUnit.unit : compHausToTop.obj X)} :
          Set (compHausToTop.obj X)) =
          ({(Sum.inr PUnit.unit : compHausToTop.obj X)} :
            Set (compHausToTop.obj X))ᶜ := by
        refine Set.ext fun x ↦ ?_
        change x = Sum.inl PUnit.unit ↔ x ≠ Sum.inr PUnit.unit
        cases x with
        | inl u => cases u; exact ⟨fun _ ↦ Sum.inl_ne_inr, fun _ ↦ rfl⟩
        | inr u => cases u; exact ⟨fun h ↦ False.elim (Sum.inr_ne_inl h),
          fun h ↦ False.elim (h rfl)⟩
      rw [hEq]
      exact isClosed_singleton.isOpen_compl⟩
  let K₁' : Compacts X := ⟨{Sum.inl PUnit.unit}, isCompact_singleton⟩
  let K₀' : Compacts X := ⟨{Sum.inr PUnit.unit}, isCompact_singleton⟩
  let K₁ : compHausToTop.obj (vietorisCompHaus.{u}.obj X) := K₁'
  let K₀ : compHausToTop.obj (vietorisCompHaus.{u}.obj X) := K₀'
  have hne : K₁ ≠ K₀ := by
    intro h
    have hmem : Sum.inl PUnit.unit ∈ (K₁' : Set X) := Set.mem_singleton _
    have hEq' : K₁' = K₀' := h
    rw [hEq'] at hmem
    exact Sum.inl_ne_inr hmem
  let hm := vietorisBoxLifting.{u}.isMonotone_of_isMonotoneExtendable
    vietorisBoxLifting_isMonotoneExtendable
  have hiff : ∀ K : compHausToTop.obj (vietorisCompHaus.{u}.obj X),
      K ∈ (strongExtension vietorisBoxLifting.{u} hm).app X (fun _ ↦ (U : Set _)) ↔
        K ∈ vietorisBoxLifting.{u}.app X (fun _ ↦ U) := by
    intro K
    rw [← StrongOpenPredLifting.mem_toOpenPredLifting_app, strongExtension_toOpenPredLifting]
  refine ⟨X, U, K₁, K₀, hne, vietorisSig_isMonotoneExtendable, (hiff K₁).mpr ?_, ?_⟩
  · exact Set.Subset.rfl
  · intro hK₀
    have hsub : (K₀' : Set X) ⊆ (U : Set (compHausToTop.obj X)) := (hiff K₀).mp hK₀
    have hmem : (Sum.inr PUnit.unit : compHausToTop.obj X) ∈ (U : Set (compHausToTop.obj X)) :=
      hsub (Set.mem_singleton _)
    exact Sum.inr_ne_inl hmem

/-- Non-vacuity of `setLiftNatTransEquivIndiscreteTwo` and
`exists_strongOpenPredLifting_setLiftNatTrans_symm_iff` at arity `2` over `TopCat.{u}`,
exhibiting two distinct strong open predicate liftings with distinct open restrictions. -/
theorem prop_ext_open_witness :
    let P : ObjectProperty TopCat.{u} := ⊤
    let T : P.FullSubcategory ⥤ P.FullSubcategory := 𝟭 P.FullSubcategory
    ∃ (c₁ c₂ : Set (P.ι.obj (T.obj ⟨indiscreteTwoPowTop.{u} 2, trivial⟩)))
      (μ₁ μ₂ : StrongOpenPredLifting P.ι T 2),
      c₁ ≠ c₂ ∧
      μ₁.toSetLiftNatTrans = (setLiftNatTransEquivIndiscreteTwo P trivial T).symm c₁ ∧
      μ₂.toSetLiftNatTrans = (setLiftNatTransEquivIndiscreteTwo P trivial T).symm c₂ ∧
      μ₁.toOpenPredLifting ≠ μ₂.toOpenPredLifting := by
  let P : ObjectProperty TopCat.{u} := ⊤
  let T : P.FullSubcategory ⥤ P.FullSubcategory := 𝟭 P.FullSubcategory
  let hTwo : P (indiscreteTwoPowTop.{u} 2) := trivial
  let hSier : P (sierpinskiPowTop.{u} 2) := trivial
  let twoObj : P.FullSubcategory := ⟨indiscreteTwoPowTop.{u} 2, hTwo⟩
  let sierObj : P.FullSubcategory := ⟨sierpinskiPowTop.{u} 2, hSier⟩
  let c₁ : Set (P.ι.obj (T.obj twoObj)) :=
    {y | (y 0).val.down = true ∧ (y 1).val.down = true}
  let c₂ : Set (P.ι.obj (T.obj twoObj)) :=
    {y | (y 0).val.down = true}
  have hcne : c₁ ≠ c₂ := by
    intro h
    let y₀ : P.ι.obj (T.obj twoObj) :=
      fun i ↦ if i = 0 then ⟨ULift.up true⟩ else ⟨ULift.up false⟩
    have hy₂ : y₀ ∈ c₂ := rfl
    have hy₁ : y₀ ∈ c₁ := h.symm ▸ hy₂
    have hfalse : (y₀ 1).val.down = true := hy₁.2
    change false = true at hfalse
    exact Bool.false_ne_true hfalse
  let s_2 : sierObj ⟶ twoObj :=
    P.fullyFaithfulι.preimage (TopCat.ofHom (sierpinskiPowToTwo.{u} 2))
  have hpre₁ : P.ι.map (T.map s_2) ⁻¹' c₁ =
      (sierpinskiProjOpens P hSier 0 : Set (P.ι.obj sierObj)) ∩
        (sierpinskiProjOpens P hSier 1 : Set (P.ι.obj sierObj)) := by
    ext s; rfl
  have hpre₂ : P.ι.map (T.map s_2) ⁻¹' c₂ =
      (sierpinskiProjOpens P hSier 0 : Set (P.ι.obj sierObj)) := by
    ext s; rfl
  have hopen₁ : IsOpen (P.ι.map (T.map s_2) ⁻¹' c₁) := by
    rw [hpre₁]
    exact (sierpinskiProjOpens P hSier 0).isOpen.inter (sierpinskiProjOpens P hSier 1).isOpen
  have hopen₂ : IsOpen (P.ι.map (T.map s_2) ⁻¹' c₂) := by
    rw [hpre₂]
    exact (sierpinskiProjOpens P hSier 0).isOpen
  obtain ⟨μ₁, hμ₁⟩ :=
    (exists_strongOpenPredLifting_setLiftNatTrans_symm_iff P hSier hTwo T c₁).mpr hopen₁
  obtain ⟨μ₂, hμ₂⟩ :=
    (exists_strongOpenPredLifting_setLiftNatTrans_symm_iff P hSier hTwo T c₂).mpr hopen₂
  refine ⟨c₁, c₂, μ₁, μ₂, hcne, hμ₁, hμ₂, ?_⟩
  intro heq
  let s₁ : P.ι.obj (T.obj sierObj) :=
    fun i ↦ if i = 0 then ⟨ULift.up true⟩ else ⟨ULift.up false⟩
  have hmem₂ : s₁ ∈ μ₂.toOpenPredLifting.app sierObj (sierpinskiProjOpens P hSier) := by
    rw [StrongOpenPredLifting.mem_toOpenPredLifting_app, ← μ₂.toSetLiftNatTrans_app, hμ₂,
      setLiftNatTransEquivIndiscreteTwo_symm_app]
    change (charSet.{u} (sierpinskiProjOpens P hSier 0 : Set (P.ι.obj sierObj)) s₁).val.down =
      true
    rw [charSet_apply]; rfl
  have hmem₁ : s₁ ∈ μ₁.toOpenPredLifting.app sierObj (sierpinskiProjOpens P hSier) :=
    heq ▸ hmem₂
  rw [StrongOpenPredLifting.mem_toOpenPredLifting_app, ← μ₁.toSetLiftNatTrans_app, hμ₁,
    setLiftNatTransEquivIndiscreteTwo_symm_app] at hmem₁
  change (charSet.{u} (sierpinskiProjOpens P hSier 0 : Set (P.ι.obj sierObj)) s₁).val.down =
      true ∧
    (charSet.{u} (sierpinskiProjOpens P hSier 1 : Set (P.ι.obj sierObj)) s₁).val.down =
      true at hmem₁
  have h1 : (charSet.{u} (sierpinskiProjOpens P hSier 1 : Set (P.ι.obj sierObj)) s₁).val.down =
      true := hmem₁.2
  rw [charSet_apply] at h1
  change false = true at h1
  exact Bool.false_ne_true h1

/-- Non-vacuity of `ExtendsToPreCat` and `isExtendable_of_extendsToPreCat` for a non-trivial
binary open predicate lifting on `TopCat.{u}`, together with `trivialTopFunctor_extendsToPreCat`. -/
theorem extendsToPreCat_witness :
    let P : ObjectProperty TopCat.{u} := ⊤
    let T : P.FullSubcategory ⥤ P.FullSubcategory := 𝟭 P.FullSubcategory
    ∃ pl : OpenPredLifting P.ι T 2,
      ExtendsToPreCat P.ι T ∧
      pl.IsExtendable ∧
      ExtendsToPreCat (𝟭 TopCat.{u}) trivialTopFunctor.{u} ∧
      trivialTopSig.{u}.IsMonotoneExtendable ∧
      pl.app ⟨sierpinskiPowTop.{u} 2, trivial⟩ (fun _ ↦ ⊤) ≠
        pl.app ⟨sierpinskiPowTop.{u} 2, trivial⟩ (fun i ↦ if i = 0 then ⊤ else ⊥) := by
  let P : ObjectProperty TopCat.{u} := ⊤
  let T : P.FullSubcategory ⥤ P.FullSubcategory := 𝟭 P.FullSubcategory
  let pl : OpenPredLifting P.ι T 2 :=
    { app := fun _ a ↦ a 0 ⊓ a 1
      naturality := fun _ _ ↦ rfl }
  have hExt : ExtendsToPreCat P.ι T := ⟨𝟭 (PreCat P.ι), rfl⟩
  refine ⟨pl, hExt, isExtendable_of_extendsToPreCat P trivial trivial T hExt pl,
    trivialTopFunctor_extendsToPreCat, trivialTopSig_isMonotoneExtendable, ?_⟩
  intro heq
  let s₀ : P.ι.obj ⟨sierpinskiPowTop.{u} 2, trivial⟩ := fun _ ↦ ⟨ULift.up true⟩
  have hmem : s₀ ∈ (pl.app ⟨sierpinskiPowTop.{u} 2, trivial⟩ (fun _ ↦ ⊤) : Opens _) := by
    dsimp [pl]; exact ⟨trivial, trivial⟩
  rw [heq] at hmem
  exact hmem.2

end NonVacuity

end Papers.arxiv_1903_08837
