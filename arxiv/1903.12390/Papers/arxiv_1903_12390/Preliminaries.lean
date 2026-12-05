module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin B Bhalekar, "Simple way to prove
   compactness of closed intervals in simply ordered set with order topology", arXiv:1903.12390,
   https://arxiv.org/abs/1903.12390. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Order.LinearContinuum

/-!
# Preliminaries on Ordered Sets, Order Topology, and Compactness

Lean 4 formalization of Section 2 (Preliminaries) of Sachin B. Bhalekar,
*Simple way to prove compactness of closed intervals in simply ordered set with order topology*
(`arXiv:1903.12390`), built directly on `Mathlib` and `PaperLib.Topology.Order.LinearContinuum`.

## Main declarations

- `Papers.arxiv_1903_12390.IsTopologyCollection`,
  `Papers.arxiv_1903_12390.topologyCollectionEquiv`: open-set collection characterization of
  topological spaces and its equivalence with `TopologicalSpace`.
- `Papers.arxiv_1903_12390.IsSimplyOrdered`,
  `Papers.arxiv_1903_12390.isSimplyOrdered_iff_isStrictTotalOrder`,
  `Papers.arxiv_1903_12390.linearOrderOfIsSimplyOrdered`: strict total order axioms and
  associated `LinearOrder`.
- `Papers.arxiv_1903_12390.HasLUBProperty`: least upper bound property for ordered sets,
  equivalent to conditional greatest lower bounds and implied by `ConditionallyCompleteLinearOrder`
  and `Order.IsLinearContinuum`.
- `Papers.arxiv_1903_12390.orderBasis`,
  `Papers.arxiv_1903_12390.isTopologicalBasis_orderBasis`,
  `Papers.arxiv_1903_12390.preorderTopology_eq_generateFrom_orderBasis`: interval basis for the
  order topology on a nontrivial simply ordered set, together with a negative witness showing
  nontriviality is required.
- `Papers.arxiv_1903_12390.SeqConvergesTo`,
  `Papers.arxiv_1903_12390.seqConvergesTo_iff_tendsto`: sequential convergence in a topological
  space and equivalence with `Filter.Tendsto`.
- `Papers.arxiv_1903_12390.compactSpace_subtype_iff_open_cover`,
  `Papers.arxiv_1903_12390.compactSpace_subtype_iff_indexed_open_cover`: compactness of a
  subspace via ambient open covers.
- `Papers.arxiv_1903_12390.compactSpace_of_isTopologicalBasis_cover`,
  `Papers.arxiv_1903_12390.isCompact_of_isTopologicalBasis_cover`,
  `Papers.arxiv_1903_12390.compactSpace_of_isTopologicalBasis_indexed_cover`: compactness from
  finite subcovers of basis covers.

## Source correspondence (`Compactness.tex`)

- Section 2, Definition 2.1 (`Compactness.tex` lines 40–42): `IsTopologyCollection`,
  `isTopologyCollection_sInter_of_finite`, `topologicalSpaceOfCollection`,
  `topologyCollectionEquiv`.
- Section 2, Definition 2.2 (`Compactness.tex` lines 46–51): `IsSimplyOrdered`,
  `isSimplyOrdered_iff_isStrictTotalOrder`, `isSimplyOrdered_lt`, `linearOrderOfIsSimplyOrdered`.
- Section 2, Definition 2.3 (`Compactness.tex` lines 53–55): canonical Mathlib intervals
  `Set.Ioo` and `Set.Icc` (`openInterval_subset_closedInterval`).
- Section 2, Definition 2.4 (`Compactness.tex` lines 57–59): `HasLUBProperty`,
  `hasLUBProperty_of_conditionallyCompleteLinearOrder`, `hasLUBProperty_of_isLinearContinuum`,
  `hasLUBProperty_iff_exists_isGLB`.
- Section 2, Definition 2.5 (`Compactness.tex` lines 61–66): `orderBasis`,
  `isTopologicalBasis_orderBasis`, `preorderTopology_eq_generateFrom_orderBasis`,
  `not_isTopologicalBasis_orderBasis_unit`.
- Section 2, Definition 2.6 (`Compactness.tex` lines 68–70): `SeqConvergesTo`,
  `seqConvergesTo_iff_tendsto`.
- Section 2, Lemma 2.1 (`Compactness.tex` lines 72–74):
  `compactSpace_subtype_iff_open_cover`, `compactSpace_subtype_iff_indexed_open_cover`.
- Section 2, Theorem 2.1 (`Compactness.tex` lines 76–78):
  `compactSpace_of_isTopologicalBasis_cover`, `isCompact_of_isTopologicalBasis_cover`,
  `isCompact_iff_isTopologicalBasis_cover`, `compactSpace_of_isTopologicalBasis_indexed_cover`.

## Formalization Notes

None for Section 2.
-/

@[expose] public section

open Filter Set TopologicalSpace Topology

universe u

namespace Papers.arxiv_1903_12390

/-! ### Definition 2.1: Topology on a set -/

/-- A collection $\tau$ of subsets of $X$ is a *topology* on $X$ if it contains $\emptyset$ and $X$,
is closed under binary (hence finite) intersections, and is closed under arbitrary unions. -/
def IsTopologyCollection {X : Type*} (τ : Set (Set X)) : Prop :=
  (∅ : Set X) ∈ τ ∧ (Set.univ : Set X) ∈ τ ∧
    (∀ u ∈ τ, ∀ v ∈ τ, u ∩ v ∈ τ) ∧
    (∀ S : Set (Set X), S ⊆ τ → ⋃₀ S ∈ τ)

/-- Definitional equation for `IsTopologyCollection`. -/
theorem isTopologyCollection_def {X : Type*} (τ : Set (Set X)) :
    IsTopologyCollection τ ↔
      (∅ : Set X) ∈ τ ∧ (Set.univ : Set X) ∈ τ ∧
        (∀ u ∈ τ, ∀ v ∈ τ, u ∩ v ∈ τ) ∧
        (∀ S : Set (Set X), S ⊆ τ → ⋃₀ S ∈ τ) :=
  Iff.rfl

/-- Unfolding characterization of `IsTopologyCollection`. -/
@[simp, grind =]
theorem isTopologyCollection_iff {X : Type*} (τ : Set (Set X)) :
    IsTopologyCollection τ ↔
      (∅ : Set X) ∈ τ ∧ (Set.univ : Set X) ∈ τ ∧
        (∀ u ∈ τ, ∀ v ∈ τ, u ∩ v ∈ τ) ∧
        (∀ S : Set (Set X), S ⊆ τ → ⋃₀ S ∈ τ) :=
  Iff.rfl

/-- A topology collection is closed under arbitrary finite intersections. -/
theorem isTopologyCollection_sInter_of_finite {X : Type*} {τ : Set (Set X)}
    (hτ : IsTopologyCollection τ) {F : Set (Set X)} (hF : F.Finite) (hFτ : F ⊆ τ) :
    ⋂₀ F ∈ τ := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simpa only [sInter_empty] using hτ.2.1
  | @insert u s _ _ ih =>
    rw [sInter_insert]
    exact hτ.2.2.1 u (hFτ (mem_insert u s)) (⋂₀ s)
      (ih (Subset.trans (subset_insert u s) hFτ))

/-- Characterization of `IsTopologyCollection` directly in terms of arbitrary unions and
arbitrary finite intersections ($\emptyset = \bigcup \emptyset$ and $X = \bigcap \emptyset$). -/
theorem isTopologyCollection_iff_sInter {X : Type*} {τ : Set (Set X)} :
    IsTopologyCollection τ ↔
      (∀ F : Set (Set X), F.Finite → F ⊆ τ → ⋂₀ F ∈ τ) ∧
        (∀ S : Set (Set X), S ⊆ τ → ⋃₀ S ∈ τ) := by
  refine ⟨fun hτ ↦ ⟨fun _ hF hFτ ↦ isTopologyCollection_sInter_of_finite hτ hF hFτ, hτ.2.2.2⟩,
    fun ⟨hinter, hunion⟩ ↦ ⟨?_, ?_, fun u hu v hv ↦ ?_, hunion⟩⟩
  · simpa only [sUnion_empty] using hunion ∅ (empty_subset _)
  · simpa only [sInter_empty] using hinter ∅ finite_empty (empty_subset _)
  · rw [← sInter_pair]
    exact hinter {u, v} ((finite_singleton v).insert u) (pair_subset hu hv)

/-- Construct a Mathlib `TopologicalSpace X` from a collection of open sets satisfying
`IsTopologyCollection`. -/
@[instance_reducible]
def topologicalSpaceOfCollection {X : Type*} (τ : Set (Set X)) (hτ : IsTopologyCollection τ) :
    TopologicalSpace X where
  IsOpen s := s ∈ τ
  isOpen_univ := hτ.2.1
  isOpen_inter s t hs ht := hτ.2.2.1 s hs t ht
  isOpen_sUnion S hS := hτ.2.2.2 S hS

/-- Open sets in `topologicalSpaceOfCollection τ hτ` are precisely the members of `τ`. -/
@[simp]
theorem isOpen_topologicalSpaceOfCollection_iff {X : Type*} {τ : Set (Set X)}
    (hτ : IsTopologyCollection τ) {s : Set X} :
    @IsOpen X (topologicalSpaceOfCollection τ hτ) s ↔ s ∈ τ :=
  Iff.rfl

/-- The open sets of any `TopologicalSpace X` form an `IsTopologyCollection`. -/
theorem isTopologyCollection_isOpen (X : Type*) [TopologicalSpace X] :
    IsTopologyCollection { s : Set X | IsOpen s } :=
  ⟨isOpen_empty, isOpen_univ, fun _ hu _ hv ↦ hu.inter hv, fun _ hS ↦ isOpen_sUnion hS⟩

/-- Bijection between open-set collections satisfying `IsTopologyCollection` and
`TopologicalSpace X`. -/
def topologyCollectionEquiv (X : Type*) :
    { τ : Set (Set X) // IsTopologyCollection τ } ≃ TopologicalSpace X where
  toFun τ := topologicalSpaceOfCollection τ.1 τ.2
  invFun t := ⟨{ s : Set X | @IsOpen X t s }, @isTopologyCollection_isOpen X t⟩
  left_inv τ := by
    ext s
    rfl
  right_inv t := by
    ext s
    rfl

/-- Forward evaluation of `topologyCollectionEquiv`. -/
@[simp, grind =]
theorem topologyCollectionEquiv_apply {X : Type*}
    (τ : { τ : Set (Set X) // IsTopologyCollection τ }) :
    topologyCollectionEquiv X τ = topologicalSpaceOfCollection τ.1 τ.2 :=
  rfl

/-- Inverse evaluation of `topologyCollectionEquiv`. -/
@[simp, grind =]
theorem topologyCollectionEquiv_symm_apply {X : Type*} (t : TopologicalSpace X) :
    (topologyCollectionEquiv X).symm t =
      ⟨{ s : Set X | @IsOpen X t s }, @isTopologyCollection_isOpen X t⟩ :=
  rfl

/-! ### Definition 2.2: Simply ordered sets -/

/-- A set $X$ with binary relation `<` is *simply ordered* if distinct elements are comparable, `<`
is irreflexive, and `<` is transitive. -/
def IsSimplyOrdered (X : Type*) (lt : X → X → Prop) : Prop :=
  (∀ x y : X, x ≠ y → lt x y ∨ lt y x) ∧
    (∀ x : X, ¬ lt x x) ∧
    (∀ x y z : X, lt x y → lt y z → lt x z)

/-- Definitional equation for `IsSimplyOrdered`. -/
theorem isSimplyOrdered_def (X : Type*) (lt : X → X → Prop) :
    IsSimplyOrdered X lt ↔
      (∀ x y : X, x ≠ y → lt x y ∨ lt y x) ∧
        (∀ x : X, ¬ lt x x) ∧
        (∀ x y z : X, lt x y → lt y z → lt x z) :=
  Iff.rfl

/-- Unfolding characterization of `IsSimplyOrdered`. -/
@[simp, grind =]
theorem isSimplyOrdered_iff (X : Type*) (lt : X → X → Prop) :
    IsSimplyOrdered X lt ↔
      (∀ x y : X, x ≠ y → lt x y ∨ lt y x) ∧
        (∀ x : X, ¬ lt x x) ∧
        (∀ x y z : X, lt x y → lt y z → lt x z) :=
  Iff.rfl

/-- `IsSimplyOrdered X lt` is equivalent to Mathlib's `IsStrictTotalOrder X lt`. -/
theorem isSimplyOrdered_iff_isStrictTotalOrder (X : Type*) (lt : X → X → Prop) :
    IsSimplyOrdered X lt ↔ IsStrictTotalOrder X lt := by
  constructor
  · rintro ⟨hcomp, hirr, htr⟩
    refine
      { trichotomous := fun a b h1 h2 ↦ ?_
        irrefl := hirr
        trans := htr }
    by_contra hab
    exact (hcomp a b hab).elim h1 h2
  · intro h
    refine ⟨fun x y hxy ↦ ?_, h.irrefl, fun _ _ _ ↦ h.trans _ _ _⟩
    rcases trichotomous_of lt x y with hlt | rfl | hgt
    · exact Or.inl hlt
    · exact (hxy rfl).elim
    · exact Or.inr hgt

/-- Every Mathlib `LinearOrder X` satisfies `IsSimplyOrdered X (· < ·)`. -/
theorem isSimplyOrdered_lt (X : Type*) [LinearOrder X] : IsSimplyOrdered X (· < ·) :=
  (isSimplyOrdered_iff_isStrictTotalOrder X (· < ·)).mpr inferInstance

/-- Construct a `LinearOrder X` from a relation `lt` satisfying `IsSimplyOrdered X lt`. -/
@[instance_reducible]
noncomputable def linearOrderOfIsSimplyOrdered (X : Type*) (lt : X → X → Prop)
    (h : IsSimplyOrdered X lt) : LinearOrder X := by
  classical
  have : IsStrictTotalOrder X lt := (isSimplyOrdered_iff_isStrictTotalOrder X lt).mp h
  exact linearOrderOfSTO lt

/-- Strict inequality in `linearOrderOfIsSimplyOrdered X lt h` coincides with `lt`. -/
@[simp]
theorem linearOrderOfIsSimplyOrdered_lt_iff {X : Type*} {lt : X → X → Prop}
    (h : IsSimplyOrdered X lt) {x y : X} :
    @LT.lt X (linearOrderOfIsSimplyOrdered X lt h).toLT x y ↔ lt x y :=
  Iff.rfl

/-- Non-strict inequality in `linearOrderOfIsSimplyOrdered X lt h` coincides with `x = y ∨ lt x y`.
-/
@[simp]
theorem linearOrderOfIsSimplyOrdered_le_iff {X : Type*} {lt : X → X → Prop}
    (h : IsSimplyOrdered X lt) {x y : X} :
    @LE.le X (linearOrderOfIsSimplyOrdered X lt h).toLE x y ↔ x = y ∨ lt x y :=
  Iff.rfl

/-! ### Definition 2.3: Open and closed intervals -/

/-- For any elements `a` and `b` of a preorder `X`, the open interval `Set.Ioo a b` is contained
in the closed interval `Set.Icc a b`. -/
theorem openInterval_subset_closedInterval {X : Type*} [Preorder X] {a b : X} :
    Set.Ioo a b ⊆ Set.Icc a b :=
  Set.Ioo_subset_Icc_self

/-! ### Definition 2.4: Least upper bound property -/

/-- An ordered set $X$ has the *least upper bound (lub) property* if every nonempty subset of $X$
that is bounded above has a least upper bound in $X$. -/
def HasLUBProperty (X : Type*) [Preorder X] : Prop :=
  ∀ ⦃A : Set X⦄, A.Nonempty → BddAbove A → ∃ s : X, IsLUB A s

/-- Definitional equation for `HasLUBProperty`. -/
theorem hasLUBProperty_def (X : Type*) [Preorder X] :
    HasLUBProperty X ↔ ∀ ⦃A : Set X⦄, A.Nonempty → BddAbove A → ∃ s : X, IsLUB A s :=
  Iff.rfl

/-- Unfolding characterization of `HasLUBProperty`. -/
@[simp, grind =]
theorem hasLUBProperty_iff (X : Type*) [Preorder X] :
    HasLUBProperty X ↔ ∀ ⦃A : Set X⦄, A.Nonempty → BddAbove A → ∃ s : X, IsLUB A s :=
  Iff.rfl

/-- Every `ConditionallyCompleteLinearOrder` satisfies `HasLUBProperty`. -/
theorem hasLUBProperty_of_conditionallyCompleteLinearOrder (X : Type*)
    [ConditionallyCompleteLinearOrder X] : HasLUBProperty X :=
  fun _ hne hbdd ↦ ⟨sSup _, isLUB_csSup hne hbdd⟩

/-- Every linear continuum (`Order.IsLinearContinuum`) satisfies `HasLUBProperty`. -/
theorem hasLUBProperty_of_isLinearContinuum (X : Type*) [LinearOrder X]
    [Order.IsLinearContinuum X] : HasLUBProperty X :=
  fun _ hne hbdd ↦ Order.IsLinearContinuum.exists_isLUB hne hbdd

/-- For a `LinearOrder`, `HasLUBProperty X` is equivalent to every nonempty bounded-below subset
having a greatest lower bound. -/
theorem hasLUBProperty_iff_exists_isGLB (X : Type*) [LinearOrder X] :
    HasLUBProperty X ↔ ∀ ⦃A : Set X⦄, A.Nonempty → BddBelow A → ∃ i : X, IsGLB A i := by
  constructor
  · intro h A hne hbdd
    obtain ⟨a₀, ha₀⟩ := hne
    obtain ⟨i, hi⟩ := h hbdd ⟨a₀, fun _ hb ↦ hb ha₀⟩
    exact ⟨i, isLUB_lowerBounds.mp hi⟩
  · intro h A hne hbdd
    obtain ⟨a₀, ha₀⟩ := hne
    obtain ⟨s, hs⟩ := h hbdd ⟨a₀, fun _ hu ↦ hu ha₀⟩
    exact ⟨s, isGLB_upperBounds.mp hs⟩

/-! ### Definition 2.5: Basis for the order topology -/

/-- Canonical basis $\mathcal{B}$ for the order topology on a simply ordered set $X$:
1. all open intervals $(a, b)$ with $a < b$;
2. all intervals $[a_0, b)$ with $a_0 < b$ where $a_0$ is the smallest element of $X$, if any;
3. all intervals $(a, b_0]$ with $a < b_0$ where $b_0$ is the largest element of $X$, if any. -/
def orderBasis (X : Type*) [LinearOrder X] : Set (Set X) :=
  { s : Set X |
    (∃ a b : X, a < b ∧ s = Set.Ioo a b) ∨
    (∃ a₀ b : X, IsBot a₀ ∧ a₀ < b ∧ s = Set.Ico a₀ b) ∨
    (∃ a b₀ : X, IsTop b₀ ∧ a < b₀ ∧ s = Set.Ioc a b₀) }

/-- Definitional equation for `orderBasis`. -/
theorem orderBasis_def (X : Type*) [LinearOrder X] :
    orderBasis X =
      { s : Set X |
        (∃ a b : X, a < b ∧ s = Set.Ioo a b) ∨
        (∃ a₀ b : X, IsBot a₀ ∧ a₀ < b ∧ s = Set.Ico a₀ b) ∨
        (∃ a b₀ : X, IsTop b₀ ∧ a < b₀ ∧ s = Set.Ioc a b₀) } :=
  rfl

/-- Membership characterization for `orderBasis`. -/
@[simp, grind =]
theorem mem_orderBasis_iff {X : Type*} [LinearOrder X] {s : Set X} :
    s ∈ orderBasis X ↔
      (∃ a b : X, a < b ∧ s = Set.Ioo a b) ∨
      (∃ a₀ b : X, IsBot a₀ ∧ a₀ < b ∧ s = Set.Ico a₀ b) ∨
      (∃ a b₀ : X, IsTop b₀ ∧ a < b₀ ∧ s = Set.Ioc a b₀) :=
  Iff.rfl

/-- Every element of `orderBasis X` is open in the order topology. -/
theorem isOpen_of_mem_orderBasis {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] {s : Set X} (hs : s ∈ orderBasis X) : IsOpen s := by
  rcases hs with ⟨a, b, _, rfl⟩ | ⟨a₀, b, ha₀, _, rfl⟩ | ⟨a, b₀, hb₀, _, rfl⟩
  · exact isOpen_Ioo
  · have hEq : Set.Ico a₀ b = Set.Iio b := by
      ext x
      simp [ha₀ x]
    rw [hEq]
    exact isOpen_Iio
  · have hEq : Set.Ioc a b₀ = Set.Ioi a := by
      ext x
      simp [hb₀ x]
    rw [hEq]
    exact isOpen_Ioi

/-- When `X` has more than one element (`Nontrivial X`), `orderBasis X` is a topological basis for
the order topology on `X`. -/
theorem isTopologicalBasis_orderBasis (X : Type*) [LinearOrder X] [Nontrivial X]
    [TopologicalSpace X] [OrderTopology X] :
    IsTopologicalBasis (orderBasis X) := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hs ↦ isOpen_of_mem_orderBasis hs) ?_
  intro x u hxu hu
  have hmem : u ∈ 𝓝 x := hu.mem_nhds hxu
  by_cases hbot : IsBot x
  · obtain ⟨y, hy⟩ := exists_ne x
    have hxy : x < y := lt_of_le_of_ne (hbot y) hy.symm
    obtain ⟨b, hxb, hbu⟩ := exists_Ico_subset_of_mem_nhds hmem ⟨y, hxy⟩
    exact ⟨Set.Ico x b, Or.inr (Or.inl ⟨x, b, hbot, hxb, rfl⟩), ⟨le_rfl, hxb⟩, hbu⟩
  · by_cases htop : IsTop x
    · obtain ⟨y, hy⟩ := exists_ne x
      have hyx : y < x := lt_of_le_of_ne (htop y) hy
      obtain ⟨a, hax, hau⟩ := exists_Ioc_subset_of_mem_nhds hmem ⟨y, hyx⟩
      exact ⟨Set.Ioc a x, Or.inr (Or.inr ⟨a, x, htop, hax, rfl⟩), ⟨hax, le_rfl⟩, hau⟩
    · simp only [IsBot, not_forall, not_le] at hbot
      simp only [IsTop, not_forall, not_le] at htop
      obtain ⟨l, hlx, hlu⟩ := exists_Ioc_subset_of_mem_nhds hmem hbot
      obtain ⟨r, hxr, hru⟩ := exists_Ico_subset_of_mem_nhds hmem htop
      refine ⟨Set.Ioo l r, Or.inl ⟨l, r, hlx.trans hxr, rfl⟩, ⟨hlx, hxr⟩, ?_⟩
      intro z hz
      rcases le_or_gt z x with hzx | hxz
      · exact hlu ⟨hz.1, hzx⟩
      · exact hru ⟨hxz.le, hz.2⟩

/-- When `X` has more than one element, `Preorder.topology X` coincides with the topology generated
by `orderBasis X`. -/
theorem preorderTopology_eq_generateFrom_orderBasis (X : Type*) [LinearOrder X] [Nontrivial X] :
    Preorder.topology X = TopologicalSpace.generateFrom (orderBasis X) := by
  let _ : TopologicalSpace X := Preorder.topology X
  have : OrderTopology X := ⟨rfl⟩
  exact (isTopologicalBasis_orderBasis X).eq_generateFrom

/-- When `X` has more than one element, `orderBasis X` is a topological basis for the topology
it generates (`TopologicalSpace.generateFrom (orderBasis X)`). -/
theorem isTopologicalBasis_generateFrom_orderBasis (X : Type*) [LinearOrder X] [Nontrivial X] :
    @IsTopologicalBasis X (TopologicalSpace.generateFrom (orderBasis X)) (orderBasis X) := by
  let _ : TopologicalSpace X := Preorder.topology X
  have : OrderTopology X := ⟨rfl⟩
  rw [← preorderTopology_eq_generateFrom_orderBasis X]
  exact isTopologicalBasis_orderBasis X

/-- Sharpness witness for the nontriviality condition on `orderBasis`: on a one-element space
(`Unit`), `orderBasis Unit` is empty and therefore does not form a topological basis. -/
theorem not_isTopologicalBasis_orderBasis_unit :
    ¬ @IsTopologicalBasis Unit (Preorder.topology Unit) (orderBasis Unit) := by
  intro hB
  have hEmpty : orderBasis Unit = ∅ := by
    ext s
    simp only [mem_orderBasis_iff, mem_empty_iff_false, iff_false]
    rintro (⟨a, b, hab, _⟩ | ⟨a₀, b, _, hab, _⟩ | ⟨a, b₀, _, hab, _⟩) <;>
      exact hab.ne (Subsingleton.elim _ _)
  have huniv := @IsTopologicalBasis.sUnion_eq Unit (Preorder.topology Unit) (orderBasis Unit) hB
  rw [hEmpty, sUnion_empty] at huniv
  have hmem : () ∈ (∅ : Set Unit) := huniv ▸ mem_univ ()
  exact hmem

/-! ### Definition 2.6: Sequence convergence -/

/-- A sequence $u : \mathbb{N} \to X$ converges to $x \in X$ if for every open set $U$ containing
$x$, there exists a positive integer $n_0 \ge 1$ such that $u(n) \in U$ for all $n > n_0$. -/
def SeqConvergesTo {X : Type*} [TopologicalSpace X] (u : ℕ → X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n, n₀ < n → u n ∈ U

/-- Definitional equation for `SeqConvergesTo`. -/
theorem seqConvergesTo_def {X : Type*} [TopologicalSpace X] (u : ℕ → X) (x : X) :
    SeqConvergesTo u x ↔
      ∀ U : Set X, IsOpen U → x ∈ U → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n, n₀ < n → u n ∈ U :=
  Iff.rfl

/-- `SeqConvergesTo u x` is equivalent to `Filter.Tendsto u Filter.atTop (𝓝 x)`. -/
@[simp, grind =]
theorem seqConvergesTo_iff_tendsto {X : Type*} [TopologicalSpace X] {u : ℕ → X} {x : X} :
    SeqConvergesTo u x ↔ Tendsto u atTop (𝓝 x) := by
  rw [seqConvergesTo_def, (nhds_basis_opens x).tendsto_right_iff]
  constructor
  · intro h U ⟨hxU, hUo⟩
    obtain ⟨n₀, _, hn₀⟩ := h U hUo hxU
    exact eventually_atTop.mpr ⟨n₀ + 1, fun n hn ↦ hn₀ n hn⟩
  · intro h U hUo hxU
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h U ⟨hxU, hUo⟩)
    exact ⟨max N 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1),
      fun n hn ↦ hN n (le_of_lt (lt_of_le_of_lt (le_max_left N 1) hn))⟩

/-! ### Lemma 2.1: Compactness of subspaces via ambient open covers -/

/-- A subspace $Y$ of a topological space $X$ is compact if and only if every covering of $Y$ by
sets open in $X$ contains a finite subcollection covering $Y$. -/
theorem compactSpace_subtype_iff_open_cover {X : Type*} [TopologicalSpace X] (Y : Set X) :
    CompactSpace Y ↔
      ∀ 𝒞 : Set (Set X), (∀ U ∈ 𝒞, IsOpen U) → Y ⊆ ⋃₀ 𝒞 →
        ∃ ℱ ⊆ 𝒞, ℱ.Finite ∧ Y ⊆ ⋃₀ ℱ := by
  rw [← isCompact_iff_compactSpace, isCompact_iff_finite_subcover]
  constructor
  · intro h 𝒞 h𝒞 hcov
    let U : 𝒞 → Set X := fun c ↦ c.1
    have hUo : ∀ c : 𝒞, IsOpen (U c) := fun c ↦ h𝒞 c.1 c.2
    have hY : Y ⊆ ⋃ c : 𝒞, U c := by
      intro y hy
      obtain ⟨V, hV𝒞, hyV⟩ := mem_sUnion.mp (hcov hy)
      exact mem_iUnion.mpr ⟨⟨V, hV𝒞⟩, hyV⟩
    obtain ⟨t, ht⟩ := h U hUo hY
    refine ⟨Subtype.val '' (t : Set 𝒞), ?_, t.finite_toSet.image _, ?_⟩
    · rintro _ ⟨c, _, rfl⟩
      exact c.2
    · intro y hy
      obtain ⟨c, hct, hyc⟩ := mem_iUnion₂.mp (ht hy)
      exact mem_sUnion.mpr ⟨c.1, mem_image_of_mem _ hct, hyc⟩
  · intro h ι U hUo hY
    obtain ⟨ℱ, hℱsub, hℱfin, hℱcov⟩ :=
      h (Set.range U) (by rintro _ ⟨i, rfl⟩; exact hUo i) (by simpa [sUnion_range] using hY)
    classical
    choose f hf using fun s : ℱ ↦ hℱsub s.2
    have : Fintype ℱ := hℱfin.fintype
    refine ⟨Finset.univ.image f, fun y hy ↦ ?_⟩
    obtain ⟨s, hsℱ, hys⟩ := mem_sUnion.mp (hℱcov hy)
    refine mem_iUnion₂.mpr ⟨f ⟨s, hsℱ⟩, Finset.mem_image_of_mem f (Finset.mem_univ _), ?_⟩
    rwa [hf ⟨s, hsℱ⟩]

/-- Indexed-family formulation of subspace compactness: a subspace $Y$ of $X$ is compact if and
only if every cover of $Y$ by indexed open sets in $X$ admits a finite subcover. -/
theorem compactSpace_subtype_iff_indexed_open_cover {X : Type u} [TopologicalSpace X] (Y : Set X) :
    CompactSpace Y ↔
      ∀ {ι : Type u} (U : ι → Set X), (∀ i, IsOpen (U i)) → Y ⊆ ⋃ i, U i →
        ∃ t : Finset ι, Y ⊆ ⋃ i ∈ t, U i := by
  rw [← isCompact_iff_compactSpace]
  constructor
  · intro hY ι U hUo hcov
    exact hY.elim_finite_subcover U hUo hcov
  · intro h
    exact isCompact_of_finite_subcover fun {ι} U hUo hcov ↦ h U hUo hcov

/-! ### Theorem 2.1: Compactness from basis covers -/

/-- A subset $s$ of a topological space $X$ with topological basis $B$ is compact if every cover of
$s$ by elements of $B$ has a finite subcover. -/
theorem isCompact_of_isTopologicalBasis_cover {X : Type*} [TopologicalSpace X]
    {B : Set (Set X)} (hB : IsTopologicalBasis B) {s : Set X}
    (hcov : ∀ 𝒞 : Set (Set X), 𝒞 ⊆ B → s ⊆ ⋃₀ 𝒞 → ∃ ℱ ⊆ 𝒞, ℱ.Finite ∧ s ⊆ ⋃₀ ℱ) :
    IsCompact s := by
  rw [isCompact_iff_compactSpace, compactSpace_subtype_iff_open_cover]
  intro 𝒞 h𝒞 hs𝒞
  let ℬ' : Set (Set X) := { b ∈ B | ∃ U ∈ 𝒞, b ⊆ U }
  have hℬ'B : ℬ' ⊆ B := fun _ hb ↦ hb.1
  have hsℬ' : s ⊆ ⋃₀ ℬ' := by
    intro x hx
    obtain ⟨U, hU𝒞, hxU⟩ := mem_sUnion.mp (hs𝒞 hx)
    obtain ⟨b, hbB, hxb, hbU⟩ := hB.exists_subset_of_mem_open hxU (h𝒞 U hU𝒞)
    exact mem_sUnion.mpr ⟨b, ⟨hbB, U, hU𝒞, hbU⟩, hxb⟩
  obtain ⟨ℱ₀, hℱ₀sub, hℱ₀fin, hℱ₀cov⟩ := hcov ℬ' hℬ'B hsℬ'
  classical
  have : Finite ℱ₀ := hℱ₀fin
  choose U_of hU_of_mem hU_of_sub using fun b : ℱ₀ ↦ (hℱ₀sub b.2).2
  refine ⟨Set.range U_of, ?_, (finite_range U_of), ?_⟩
  · rintro _ ⟨b, rfl⟩
    exact hU_of_mem b
  · intro x hx
    obtain ⟨b, hbℱ₀, hxb⟩ := mem_sUnion.mp (hℱ₀cov hx)
    exact mem_sUnion.mpr ⟨U_of ⟨b, hbℱ₀⟩, mem_range_self _, hU_of_sub ⟨b, hbℱ₀⟩ hxb⟩

/-- A subset $s$ of a topological space $X$ with topological basis $B$ is compact if and only if
every cover of $s$ by elements of $B$ has a finite subcover. -/
theorem isCompact_iff_isTopologicalBasis_cover {X : Type*} [TopologicalSpace X]
    {B : Set (Set X)} (hB : IsTopologicalBasis B) {s : Set X} :
    IsCompact s ↔
      ∀ 𝒞 : Set (Set X), 𝒞 ⊆ B → s ⊆ ⋃₀ 𝒞 → ∃ ℱ ⊆ 𝒞, ℱ.Finite ∧ s ⊆ ⋃₀ ℱ := by
  constructor
  · intro hs 𝒞 h𝒞 hcov
    rw [isCompact_iff_compactSpace, compactSpace_subtype_iff_open_cover] at hs
    exact hs 𝒞 (fun U hU ↦ hB.isOpen (h𝒞 hU)) hcov
  · exact isCompact_of_isTopologicalBasis_cover hB

/-- A topological space $X$ with topological basis $B$ is compact if every cover of $X$ by
elements of $B$ has a finite subcover. -/
theorem compactSpace_of_isTopologicalBasis_cover {X : Type*} [TopologicalSpace X]
    {B : Set (Set X)} (hB : IsTopologicalBasis B)
    (hcov : ∀ 𝒞 : Set (Set X), 𝒞 ⊆ B → Set.univ ⊆ ⋃₀ 𝒞 →
      ∃ ℱ ⊆ 𝒞, ℱ.Finite ∧ Set.univ ⊆ ⋃₀ ℱ) :
    CompactSpace X :=
  isCompact_univ_iff.mp (isCompact_of_isTopologicalBasis_cover hB hcov)

/-- Indexed-family formulation of basis compactness: a topological space $X$ with topological
basis $B$ is compact if every open cover of $X$ by indexed elements of $B$ admits a finite
subcover. -/
theorem compactSpace_of_isTopologicalBasis_indexed_cover {X : Type u} [TopologicalSpace X]
    {B : Set (Set X)} (hB : IsTopologicalBasis B)
    (hcov : ∀ {ι : Type u} (U : ι → Set X), (∀ i, U i ∈ B) → Set.univ ⊆ ⋃ i, U i →
      ∃ t : Finset ι, Set.univ ⊆ ⋃ i ∈ t, U i) :
    CompactSpace X := by
  refine compactSpace_of_isTopologicalBasis_cover hB fun 𝒞 h𝒞 h𝒞cov ↦ ?_
  obtain ⟨t, ht⟩ := hcov (fun c : 𝒞 ↦ (c : Set X)) (fun c ↦ h𝒞 c.2) (by
    intro x hx
    obtain ⟨U, hU𝒞, hxU⟩ := mem_sUnion.mp (h𝒞cov hx)
    exact mem_iUnion.mpr ⟨⟨U, hU𝒞⟩, hxU⟩)
  refine ⟨Subtype.val '' (t : Set 𝒞), ?_, t.finite_toSet.image _, ?_⟩
  · rintro _ ⟨c, _, rfl⟩
    exact c.2
  · intro x hx
    obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_sUnion.mpr ⟨c.1, mem_image_of_mem _ hct, hxc⟩

end Papers.arxiv_1903_12390
