module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ganesa Moorthy, SG. Karpagavalli,
   "Reduction of Quasi-Lattices to Lattices", arXiv:1905.04834 (v1, 2019-05-12),
   https://arxiv.org/abs/1905.04834v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_04834.AssociativeModular
public import Papers.arxiv_1905_04834.Congruence

/-!
# Infinite-Poset Counterexamples and Statement Discrepancy Witnesses

This module formalizes infinite-poset counterexamples and typographical discrepancy witnesses for
C. Ganesa Moorthy and SG. Karpagavalli, *"Reduction of Quasi-Lattices to Lattices"*
(`arXiv:1905.04834v1`), under standard Lean axioms.

While the reductions of associative and modular quasi-lattices to lattices and the quotient half of
the fundamental homomorphism theorem hold unconditionally for arbitrary partially ordered sets, two
auxiliary characterizations in `arXiv:1905.04834v1` implicitly rely on well-foundedness (or
finiteness) to extract extremal bounds above or below arbitrary non-minimal/non-maximal bounds:

1. A bounded infinite quasi-lattice `SingletonBoundPoset` in which `{a} ∨ {b}` and `{a} ∧ {b}` are
   singletons for every pair of elements `a, b`, yet `{leftChain 0, midRight}` admits no least
   upper bound (`not_exists_isLUB_singletonBoundPoset`), showing that the singleton
   characterization of lattices requires chain well-foundedness when passaging from unique minimal
   upper bounds to least upper bounds.
2. A bounded infinite quasi-lattice `HomKernelPoset` admitting a surjective quasi-lattice
   homomorphism `homKernelMap : HomKernelPoset → Bool × Bool` onto the four-element diamond lattice
   whose kernel congruence fails the star condition (`not_isStarCondition_ker_homKernelMap`),
   showing that the converse half of the fundamental homomorphism theorem requires well-foundedness
   on the domain quasi-lattice.
3. A witness `LiteralSetRelClause` recording that the literal variable repetition `a ∈ B` in the
   printed second clause of setwise congruence fails symmetry even for the equality relation on
   `Bool`, confirming the intended symmetric reading `SetRel`.

## Main declarations

* `Papers.arxiv_1905_04834.SingletonBoundPoset`,
  `Papers.arxiv_1905_04834.singletonBoundPoset_exists_singleton_qJoin`,
  `Papers.arxiv_1905_04834.singletonBoundPoset_exists_singleton_qMeet`,
  `Papers.arxiv_1905_04834.instIsQuasiLatticeSingletonBoundPoset`,
  `Papers.arxiv_1905_04834.not_exists_isLUB_singletonBoundPoset`,
  `Papers.arxiv_1905_04834.not_isLatticeOrder_singletonBoundPoset`,
  `Papers.arxiv_1905_04834.exists_quasiLattice_singleton_bounds_not_isLatticeOrder`:
  infinite bounded quasi-lattice with singleton pairwise `qJoin` and `qMeet` that is not a lattice.
* `Papers.arxiv_1905_04834.HomKernelPoset`,
  `Papers.arxiv_1905_04834.homKernelMap`,
  `Papers.arxiv_1905_04834.instIsQuasiLatticeHomKernelPoset`,
  `Papers.arxiv_1905_04834.homKernelMap_surjective`,
  `Papers.arxiv_1905_04834.isQLatticeHom_homKernelMap`,
  `Papers.arxiv_1905_04834.homKernelPoset_qJoin_alphaChain_betaChain`,
  `Papers.arxiv_1905_04834.not_isStarCondition_ker_homKernelMap`,
  `Papers.arxiv_1905_04834.exists_surjective_isQLatticeHom_not_isStarCondition`:
  surjective quasi-lattice homomorphism onto `Bool × Bool` whose kernel fails `IsStarCondition`.
* `Papers.arxiv_1905_04834.LiteralSetRelClause`,
  `Papers.arxiv_1905_04834.literalSetRelClause_true_singleton_pair`,
  `Papers.arxiv_1905_04834.not_literalSetRelClause_pair_true_singleton`,
  `Papers.arxiv_1905_04834.not_symmetric_literalSetRelClause_bool`:
  asymmetry witness for the literal printed clause in the definition of setwise equivalence.

## Source correspondence

* Section 2 (`main.tex`, line 127): singleton `qJoin`/`qMeet` characterization of lattices on
  infinite posets -> `SingletonBoundPoset`,
  `exists_quasiLattice_singleton_bounds_not_isLatticeOrder` (complementing
  `isLatticeOrder_iff_singleton_of_wellFounded` in `AssociativeModular.lean`).
* Section 4, Theorem 4.5, Second Part (`main.tex`, lines 189, 198–199): star condition for kernels
  of surjective quasi-lattice homomorphisms on infinite posets -> `HomKernelPoset`, `homKernelMap`,
  `exists_surjective_isQLatticeHom_not_isStarCondition` (complementing
  `isStarCondition_ker_of_wellFounded` in `Congruence.lean`).
* Section 4, Definition 4.1(ii) (`main.tex`, line 172): typographical `a ∈ B` vs `a ∈ A` in
  setwise equivalence -> `LiteralSetRelClause`, `not_symmetric_literalSetRelClause_bool`.
-/

@[expose] public section

namespace Papers.arxiv_1905_04834

/-! ### Part 1: Infinite quasi-lattice with singleton `qJoin` and `qMeet` that is not a lattice -/

/-- Infinite bounded partially ordered set realizing the ordinal sum
`{0} ⊕ (ℕ ⊔ {y}) ⊕ ({u} ⊔ ℕᵒᵖ) ⊕ {1}`, in which every pairwise `qJoin` and `qMeet` is a singleton
subset even though `{leftChain 0, midRight}` has no least upper bound. -/
inductive SingletonBoundPoset : Type
  /-- Bottom element `0`. -/
  | bot : SingletonBoundPoset
  /-- Ascending chain `x₀ < x₁ < ⋯` in the lower middle layer. -/
  | leftChain (n : ℕ) : SingletonBoundPoset
  /-- Element `y` in the lower middle layer incomparable with every `leftChain n`. -/
  | midRight : SingletonBoundPoset
  /-- Isolated minimal upper bound `u` of `{leftChain n, midRight}` in the upper middle layer. -/
  | minUpper : SingletonBoundPoset
  /-- Descending chain `c₀ > c₁ > ⋯` in the upper middle layer incomparable with `minUpper`. -/
  | rightChain (n : ℕ) : SingletonBoundPoset
  /-- Top element `1`. -/
  | top : SingletonBoundPoset
  deriving DecidableEq

/-- Order relation underlying the partial order on `SingletonBoundPoset`. -/
def SingletonBoundPoset.lePred : SingletonBoundPoset → SingletonBoundPoset → Prop
  | .bot, _ => True
  | _, .top => True
  | .leftChain m, .leftChain n => m ≤ n
  | .leftChain _, .minUpper => True
  | .leftChain _, .rightChain _ => True
  | .midRight, .midRight => True
  | .midRight, .minUpper => True
  | .midRight, .rightChain _ => True
  | .minUpper, .minUpper => True
  | .rightChain m, .rightChain n => n ≤ m
  | _, _ => False

/-- Default inhabitant `SingletonBoundPoset.bot`. -/
instance instInhabitedSingletonBoundPoset : Inhabited SingletonBoundPoset :=
  ⟨.bot⟩

/-- Partial order structure on `SingletonBoundPoset`. -/
instance instPartialOrderSingletonBoundPoset : PartialOrder SingletonBoundPoset where
  le := SingletonBoundPoset.lePred
  le_refl a := by cases a <;> simp [SingletonBoundPoset.lePred]
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;>
      simp only [SingletonBoundPoset.lePred] at hab hbc ⊢ <;> omega
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp only [SingletonBoundPoset.lePred] at hab hba <;>
      first | rfl | (congr; omega)

/-- Bounded order structure on `SingletonBoundPoset` with bottom `bot` and top `top`. -/
instance instBoundedOrderSingletonBoundPoset : BoundedOrder SingletonBoundPoset where
  top := .top
  le_top a := by cases a <;> trivial
  bot := .bot
  bot_le _ := trivial

/-- Explicit unfolding of `≤` on `SingletonBoundPoset` to `SingletonBoundPoset.lePred`. -/
theorem SingletonBoundPoset.le_iff {x y : SingletonBoundPoset} : x ≤ y ↔ x.lePred y := Iff.rfl

section SingletonBoundPosetBounds

private theorem singletonBoundPoset_qJoin_leftChain_midRight (n : ℕ) :
    qJoin {SingletonBoundPoset.leftChain n} {.midRight} = {.minUpper} := by
  ext u
  rw [mem_qJoin_singleton, Set.mem_singleton_iff, isMinUpperBound_pair_iff]
  refine ⟨fun ⟨h1, h2, hmin⟩ ↦ ?_, ?_⟩
  · cases u with
    | bot | leftChain _ | midRight =>
      simp [SingletonBoundPoset.le_iff, SingletonBoundPoset.lePred] at h1 h2
    | minUpper => rfl
    | rightChain k =>
      have hk := hmin (d := .rightChain (k + 1)) trivial trivial (Nat.le_succ k)
      cases hk
    | top => exact (hmin (d := .minUpper) trivial trivial trivial).symm
  · rintro rfl
    refine ⟨trivial, trivial, fun d h1 h2 hdu ↦ ?_⟩
    cases d <;> simp [SingletonBoundPoset.le_iff, SingletonBoundPoset.lePred] at h1 h2 hdu ⊢

private theorem singletonBoundPoset_qMeet_leftChain_midRight (n : ℕ) :
    qMeet {SingletonBoundPoset.leftChain n} {.midRight} = {.bot} := by
  ext l
  rw [mem_qMeet_singleton, Set.mem_singleton_iff, isMaxLowerBound_pair_iff]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ?_, ?_⟩
  · cases l <;> simp [SingletonBoundPoset.le_iff, SingletonBoundPoset.lePred] at h1 h2 ⊢
  · rintro rfl
    refine ⟨trivial, trivial, fun d h1 h2 _ ↦ ?_⟩
    cases d <;> simp [SingletonBoundPoset.le_iff, SingletonBoundPoset.lePred] at h1 h2 ⊢

private theorem singletonBoundPoset_qJoin_minUpper_rightChain (n : ℕ) :
    qJoin {SingletonBoundPoset.minUpper} {.rightChain n} = {.top} := by
  ext u
  rw [mem_qJoin_singleton, Set.mem_singleton_iff, isMinUpperBound_pair_iff]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ?_, ?_⟩
  · cases u <;> simp [SingletonBoundPoset.le_iff, SingletonBoundPoset.lePred] at h1 h2 ⊢
  · rintro rfl
    refine ⟨trivial, trivial, fun d h1 h2 _ ↦ ?_⟩
    cases d <;> simp [SingletonBoundPoset.le_iff, SingletonBoundPoset.lePred] at h1 h2 ⊢

private theorem singletonBoundPoset_qMeet_minUpper_rightChain (n : ℕ) :
    qMeet {SingletonBoundPoset.minUpper} {.rightChain n} = {.midRight} := by
  ext l
  rw [mem_qMeet_singleton, Set.mem_singleton_iff, isMaxLowerBound_pair_iff]
  refine ⟨fun ⟨h1, h2, hmax⟩ ↦ ?_, ?_⟩
  · cases l with
    | bot => exact (hmax (d := .midRight) trivial trivial trivial).symm
    | leftChain k =>
      have hk := hmax (d := .leftChain (k + 1)) trivial trivial (Nat.le_succ k)
      cases hk
    | midRight => rfl
    | minUpper | rightChain _ | top =>
      simp [SingletonBoundPoset.le_iff, SingletonBoundPoset.lePred] at h1 h2
  · rintro rfl
    refine ⟨trivial, trivial, fun d h1 h2 hld ↦ ?_⟩
    cases d <;> simp [SingletonBoundPoset.le_iff, SingletonBoundPoset.lePred] at h1 h2 hld ⊢

private theorem singletonBoundPoset_pair_cases (a b : SingletonBoundPoset) :
    a ≤ b ∨ b ≤ a ∨
      (∃ n, a = .leftChain n ∧ b = .midRight) ∨ (∃ n, a = .midRight ∧ b = .leftChain n) ∨
      (∃ n, a = .minUpper ∧ b = .rightChain n) ∨ (∃ n, a = .rightChain n ∧ b = .minUpper) := by
  match a, b with
  | .bot, _ => exact Or.inl bot_le
  | _, .bot => exact Or.inr (Or.inl bot_le)
  | _, .top => exact Or.inl le_top
  | .top, _ => exact Or.inr (Or.inl le_top)
  | .leftChain m, .leftChain n => exact (le_total m n).elim Or.inl (Or.inr ∘ Or.inl)
  | .leftChain n, .midRight => exact Or.inr (Or.inr (Or.inl ⟨n, rfl, rfl⟩))
  | .leftChain _, .minUpper | .leftChain _, .rightChain _ => exact Or.inl trivial
  | .midRight, .leftChain n => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl, rfl⟩)))
  | .midRight, .midRight | .midRight, .minUpper | .midRight, .rightChain _ =>
    exact Or.inl trivial
  | .minUpper, .leftChain _ | .minUpper, .midRight => exact Or.inr (Or.inl trivial)
  | .minUpper, .minUpper => exact Or.inl trivial
  | .minUpper, .rightChain n => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl, rfl⟩))))
  | .rightChain _, .leftChain _ | .rightChain _, .midRight => exact Or.inr (Or.inl trivial)
  | .rightChain n, .minUpper => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, rfl, rfl⟩))))
  | .rightChain m, .rightChain n => exact (le_total n m).elim Or.inl (Or.inr ∘ Or.inl)

/-- Every pair of elements in `SingletonBoundPoset` has a singleton setwise quasi-join. -/
theorem singletonBoundPoset_exists_singleton_qJoin (a b : SingletonBoundPoset) :
    ∃ u, qJoin {a} {b} = {u} := by
  rcases singletonBoundPoset_pair_cases a b with
    hab | hba | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
  · exact ⟨b, qJoin_singleton_of_le hab⟩
  · exact ⟨a, qJoin_singleton_of_ge hba⟩
  · exact ⟨.minUpper, singletonBoundPoset_qJoin_leftChain_midRight n⟩
  · rw [qJoin_comm]; exact ⟨.minUpper, singletonBoundPoset_qJoin_leftChain_midRight n⟩
  · exact ⟨.top, singletonBoundPoset_qJoin_minUpper_rightChain n⟩
  · rw [qJoin_comm]; exact ⟨.top, singletonBoundPoset_qJoin_minUpper_rightChain n⟩

/-- Every pair of elements in `SingletonBoundPoset` has a singleton setwise quasi-meet. -/
theorem singletonBoundPoset_exists_singleton_qMeet (a b : SingletonBoundPoset) :
    ∃ l, qMeet {a} {b} = {l} := by
  rcases singletonBoundPoset_pair_cases a b with
    hab | hba | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
  · exact ⟨a, qMeet_singleton_of_le hab⟩
  · exact ⟨b, qMeet_singleton_of_ge hba⟩
  · exact ⟨.bot, singletonBoundPoset_qMeet_leftChain_midRight n⟩
  · rw [qMeet_comm]; exact ⟨.bot, singletonBoundPoset_qMeet_leftChain_midRight n⟩
  · exact ⟨.midRight, singletonBoundPoset_qMeet_minUpper_rightChain n⟩
  · rw [qMeet_comm]; exact ⟨.midRight, singletonBoundPoset_qMeet_minUpper_rightChain n⟩

/-- `SingletonBoundPoset` is a quasi-lattice. -/
instance instIsQuasiLatticeSingletonBoundPoset : IsQuasiLattice SingletonBoundPoset := by
  rw [isQuasiLattice_iff_qJoin_qMeet_nonempty]
  intro a b
  obtain ⟨u, hu⟩ := singletonBoundPoset_exists_singleton_qJoin a b
  obtain ⟨l, hl⟩ := singletonBoundPoset_exists_singleton_qMeet a b
  exact ⟨hu ▸ Set.singleton_nonempty u, hl ▸ Set.singleton_nonempty l⟩

/-- The pair `{leftChain 0, midRight}` in `SingletonBoundPoset` admits no least upper bound, since
`minUpper` is its unique minimal upper bound while `rightChain 0` is an incomparable upper bound. -/
theorem not_exists_isLUB_singletonBoundPoset :
    ¬ ∃ u : SingletonBoundPoset, IsLUB {.leftChain 0, .midRight} u := by
  rintro ⟨u, hu⟩
  have hu_mem : u ∈ qJoin {SingletonBoundPoset.leftChain 0} {.midRight} :=
    mem_qJoin_singleton.mpr (IsLUB.isMinUpperBound hu)
  rw [singletonBoundPoset_qJoin_leftChain_midRight 0, Set.mem_singleton_iff] at hu_mem
  subst hu_mem
  have hrc : SingletonBoundPoset.rightChain 0 ∈
      upperBounds ({.leftChain 0, .midRight} : Set SingletonBoundPoset) := by
    intro x hx
    rcases hx with rfl | rfl <;> trivial
  exact hu.2 hrc

/-- `SingletonBoundPoset` does not satisfy `IsLatticeOrder`. -/
theorem not_isLatticeOrder_singletonBoundPoset : ¬ IsLatticeOrder SingletonBoundPoset := fun h ↦
  not_exists_isLUB_singletonBoundPoset ((isLatticeOrder_iff.mp h).1 (.leftChain 0) .midRight)

/-- `SingletonBoundPoset` is not an associative quasi-lattice. -/
theorem not_isAssocQuasiLattice_singletonBoundPoset :
    ¬ IsAssocQuasiLattice SingletonBoundPoset := fun h ↦
  not_isLatticeOrder_singletonBoundPoset (isAssocQuasiLattice_iff_isLatticeOrder.mp h)

/-- `SingletonBoundPoset` is not a modular quasi-lattice. -/
theorem not_isModularQuasiLattice_singletonBoundPoset :
    ¬ IsModularQuasiLattice SingletonBoundPoset := fun h ↦
  not_isLatticeOrder_singletonBoundPoset
    (@IsModularQuasiLattice.isLatticeOrder SingletonBoundPoset _ _ h)

/-- Existence of a nonempty quasi-lattice in which `{a} ∨ {b}` and `{a} ∧ {b}` are singletons for
all `a, b`, yet the partial order is not a lattice. -/
theorem exists_quasiLattice_singleton_bounds_not_isLatticeOrder :
    ∃ (P : Type) (_ : Nonempty P) (_ : PartialOrder P) (_ : IsQuasiLattice P),
      (∀ a b : P, (∃ u, qJoin {a} {b} = {u}) ∧ (∃ l, qMeet {a} {b} = {l})) ∧
        ¬ IsLatticeOrder P :=
  ⟨SingletonBoundPoset, inferInstance, inferInstance, inferInstance,
    fun a b ↦ ⟨singletonBoundPoset_exists_singleton_qJoin a b,
      singletonBoundPoset_exists_singleton_qMeet a b⟩,
    not_isLatticeOrder_singletonBoundPoset⟩

end SingletonBoundPosetBounds

/-! ### Part 2: Surjective quasi-lattice homomorphism whose kernel fails the star condition -/

/-- Infinite bounded partially ordered set admitting a surjective quasi-lattice homomorphism onto
`Bool × Bool` whose kernel congruence does not satisfy `IsStarCondition`. -/
inductive HomKernelPoset : Type
  /-- Bottom element `0`. -/
  | bot : HomKernelPoset
  /-- First descending chain `α₀ > α₁ > ⋯` mapped to `(true, false)`. -/
  | alphaChain (i : ℕ) : HomKernelPoset
  /-- Second descending chain `β₀ > β₁ > ⋯` mapped to `(false, true)`. -/
  | betaChain (j : ℕ) : HomKernelPoset
  /-- Minimal upper bounds `u_{p,q}` of `{α_p, β_q}`, mapped to `(true, true)`. -/
  | upperU (p q : ℕ) : HomKernelPoset
  /-- Descending chains `z_{p,q,0} > z_{p,q,1} > ⋯` above `{α_p, β_q}` with no `upperU` below them,
  mapped to `(true, true)`. -/
  | upperZ (p q k : ℕ) : HomKernelPoset
  /-- Top element `1`, mapped to `(true, true)`. -/
  | top : HomKernelPoset
  deriving DecidableEq

/-- Order relation underlying the partial order on `HomKernelPoset`. -/
def HomKernelPoset.lePred : HomKernelPoset → HomKernelPoset → Prop
  | .bot, _ => True
  | _, .top => True
  | .alphaChain i₁, .alphaChain i₂ => i₂ ≤ i₁
  | .betaChain j₁, .betaChain j₂ => j₂ ≤ j₁
  | .alphaChain i, .upperU p _ => p ≤ i
  | .alphaChain i, .upperZ p _ _ => p ≤ i
  | .betaChain j, .upperU _ q => q ≤ j
  | .betaChain j, .upperZ _ q _ => q ≤ j
  | .upperU p₁ q₁, .upperU p₂ q₂ => p₂ ≤ p₁ ∧ q₂ ≤ q₁
  | .upperZ p₁ q₁ _, .upperU p₂ q₂ => p₂ ≤ p₁ ∧ q₂ ≤ q₁ ∧ (p₁ ≠ p₂ ∨ q₁ ≠ q₂)
  | .upperZ p₁ q₁ k₁, .upperZ p₂ q₂ k₂ => p₂ ≤ p₁ ∧ q₂ ≤ q₁ ∧ k₂ ≤ k₁
  | _, _ => False

/-- Default inhabitant `HomKernelPoset.bot`. -/
instance instInhabitedHomKernelPoset : Inhabited HomKernelPoset :=
  ⟨.bot⟩

/-- Partial order structure on `HomKernelPoset`. -/
instance instPartialOrderHomKernelPoset : PartialOrder HomKernelPoset where
  le := HomKernelPoset.lePred
  le_refl a := by cases a <;> simp [HomKernelPoset.lePred]
  le_trans a b c hab hbc := by
    cases a
    · trivial
    all_goals
      cases c <;> cases b <;> simp only [HomKernelPoset.lePred] at hab hbc ⊢ <;> omega
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp only [HomKernelPoset.lePred] at hab hba <;>
      first | rfl | (congr; all_goals omega)

/-- Bounded order structure on `HomKernelPoset` with bottom `bot` and top `top`. -/
instance instBoundedOrderHomKernelPoset : BoundedOrder HomKernelPoset where
  top := .top
  le_top a := by cases a <;> trivial
  bot := .bot
  bot_le _ := trivial

/-- Explicit unfolding of `≤` on `HomKernelPoset` to `HomKernelPoset.lePred`. -/
theorem HomKernelPoset.le_iff {x y : HomKernelPoset} : x ≤ y ↔ x.lePred y := Iff.rfl

/-- Map from `HomKernelPoset` onto the four-element diamond lattice `Bool × Bool` collapsing
`alphaChain` to `(true, false)`, `betaChain` to `(false, true)`, and `upperU`, `upperZ`, `top` to
`(true, true)`. -/
def homKernelMap : HomKernelPoset → Bool × Bool
  | .bot => (false, false)
  | .alphaChain _ => (true, false)
  | .betaChain _ => (false, true)
  | .upperU _ _ | .upperZ _ _ _ | .top => (true, true)

section HomKernelPosetQuasiLattice

private theorem homKernelPoset_isMinUpperBound_of_le {x y : HomKernelPoset} (h : x ≤ y) :
    IsMinUpperBound {x, y} y := by
  rw [← mem_qJoin_singleton, qJoin_singleton_of_le h]
  exact Set.mem_singleton y

private theorem homKernelPoset_isMaxLowerBound_of_le {x y : HomKernelPoset} (h : x ≤ y) :
    IsMaxLowerBound {x, y} x := by
  rw [← mem_qMeet_singleton, qMeet_singleton_of_le h]
  exact Set.mem_singleton x

private theorem homKernelPoset_isMinUpperBound_alpha_beta (i j : ℕ) :
    IsMinUpperBound {HomKernelPoset.alphaChain i, .betaChain j} (.upperU i j) := by
  rw [isMinUpperBound_pair_iff]
  refine ⟨Nat.le_refl i, Nat.le_refl j, fun d h1 h2 hdu ↦ ?_⟩
  cases d <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at h1 h2 hdu ⊢ <;> omega

private theorem homKernelPoset_isMinUpperBound_alpha_upperU {i p q : ℕ} (hip : i < p) :
    IsMinUpperBound {HomKernelPoset.alphaChain i, .upperU p q} (.upperU i q) := by
  rw [isMinUpperBound_pair_iff]
  refine ⟨Nat.le_refl i, ⟨hip.le, Nat.le_refl q⟩, fun d h1 h2 hdu ↦ ?_⟩
  cases d <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at h1 h2 hdu ⊢; omega

private theorem homKernelPoset_isMinUpperBound_alpha_upperZ {i p q k : ℕ} (hip : i < p) :
    IsMinUpperBound {HomKernelPoset.alphaChain i, .upperZ p q k} (.upperU i q) := by
  rw [isMinUpperBound_pair_iff]
  refine ⟨Nat.le_refl i, ⟨hip.le, Nat.le_refl q, Or.inl hip.ne'⟩, fun d h1 h2 hdu ↦ ?_⟩
  cases d <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at h1 h2 hdu ⊢ <;> omega

private theorem homKernelPoset_isMinUpperBound_beta_upperU {j p q : ℕ} (hjq : j < q) :
    IsMinUpperBound {HomKernelPoset.betaChain j, .upperU p q} (.upperU p j) := by
  rw [isMinUpperBound_pair_iff]
  refine ⟨Nat.le_refl j, ⟨Nat.le_refl p, hjq.le⟩, fun d h1 h2 hdu ↦ ?_⟩
  cases d <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at h1 h2 hdu ⊢; omega

private theorem homKernelPoset_isMinUpperBound_beta_upperZ {j p q k : ℕ} (hjq : j < q) :
    IsMinUpperBound {HomKernelPoset.betaChain j, .upperZ p q k} (.upperU p j) := by
  rw [isMinUpperBound_pair_iff]
  refine ⟨Nat.le_refl j, ⟨Nat.le_refl p, hjq.le, Or.inr hjq.ne'⟩, fun d h1 h2 hdu ↦ ?_⟩
  cases d <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at h1 h2 hdu ⊢ <;> omega

private theorem homKernelPoset_isMinUpperBound_upperU_upperU (p₁ q₁ p₂ q₂ : ℕ) :
    IsMinUpperBound {HomKernelPoset.upperU p₁ q₁, .upperU p₂ q₂}
      (.upperU (min p₁ p₂) (min q₁ q₂)) := by
  rw [isMinUpperBound_pair_iff]
  refine ⟨⟨min_le_left _ _, min_le_left _ _⟩, ⟨min_le_right _ _, min_le_right _ _⟩,
    fun d h1 h2 hdu ↦ ?_⟩
  cases d <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at h1 h2 hdu ⊢; omega

private theorem homKernelPoset_exists_isMinUpperBound_upperU_upperZ (p₁ q₁ p₂ q₂ k₂ : ℕ) :
    ∃ u, IsMinUpperBound {HomKernelPoset.upperU p₁ q₁, .upperZ p₂ q₂ k₂} u := by
  by_cases hne : p₂ ≠ min p₁ p₂ ∨ q₂ ≠ min q₁ q₂
  · refine ⟨.upperU (min p₁ p₂) (min q₁ q₂), isMinUpperBound_pair_iff.mpr
      ⟨⟨min_le_left _ _, min_le_left _ _⟩, ⟨min_le_right _ _, min_le_right _ _, hne⟩,
        fun d h1 h2 hdu ↦ ?_⟩⟩
    cases d <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at h1 h2 hdu ⊢; omega
  · push Not at hne
    have hp : p₂ ≤ p₁ := hne.1 ▸ min_le_left p₁ p₂
    have hq : q₂ ≤ q₁ := hne.2 ▸ min_le_left q₁ q₂
    by_cases hp0 : 0 < p₂
    · refine ⟨.upperU (p₂ - 1) q₂, isMinUpperBound_pair_iff.mpr
        ⟨⟨by omega, hq⟩, ⟨by omega, Nat.le_refl q₂, Or.inl (by omega)⟩, fun d h1 h2 hdu ↦ ?_⟩⟩
      cases d <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at h1 h2 hdu ⊢; omega
    · by_cases hq0 : 0 < q₂
      · refine ⟨.upperU p₂ (q₂ - 1), isMinUpperBound_pair_iff.mpr
          ⟨⟨hp, by omega⟩, ⟨Nat.le_refl p₂, by omega, Or.inr (by omega)⟩, fun d h1 h2 hdu ↦ ?_⟩⟩
        cases d <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at h1 h2 hdu ⊢; omega
      · refine ⟨.top, isMinUpperBound_pair_iff.mpr ⟨le_top, le_top, fun d h1 h2 _ ↦ ?_⟩⟩
        cases d <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at h1 h2 ⊢; omega

private theorem homKernelPoset_isMinUpperBound_upperZ_upperZ (p₁ q₁ k₁ p₂ q₂ k₂ : ℕ) :
    IsMinUpperBound {HomKernelPoset.upperZ p₁ q₁ k₁, .upperZ p₂ q₂ k₂}
      (.upperZ (min p₁ p₂) (min q₁ q₂) (min k₁ k₂)) := by
  rw [isMinUpperBound_pair_iff]
  refine ⟨⟨min_le_left _ _, min_le_left _ _, min_le_left _ _⟩,
    ⟨min_le_right _ _, min_le_right _ _, min_le_right _ _⟩, fun d h1 h2 hdu ↦ ?_⟩
  cases d <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at h1 h2 hdu ⊢; omega

private theorem homKernelPoset_isMaxLowerBound_alpha_beta (i j : ℕ) :
    IsMaxLowerBound {HomKernelPoset.alphaChain i, .betaChain j} .bot := by
  rw [isMaxLowerBound_pair_iff]
  refine ⟨bot_le, bot_le, fun d h1 h2 _ ↦ ?_⟩
  cases d <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at h1 h2 ⊢

private theorem homKernelPoset_isMaxLowerBound_alpha_upperU {i p q : ℕ} (hip : i < p) :
    IsMaxLowerBound {HomKernelPoset.alphaChain i, .upperU p q} (.alphaChain p) := by
  rw [isMaxLowerBound_pair_iff]
  refine ⟨hip.le, Nat.le_refl p, fun d h1 h2 hld ↦ ?_⟩
  cases d <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at h1 h2 hld ⊢; omega

private theorem homKernelPoset_isMaxLowerBound_alpha_upperZ {i p q k : ℕ} (hip : i < p) :
    IsMaxLowerBound {HomKernelPoset.alphaChain i, .upperZ p q k} (.alphaChain p) := by
  rw [isMaxLowerBound_pair_iff]
  refine ⟨hip.le, Nat.le_refl p, fun d h1 h2 hld ↦ ?_⟩
  cases d <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at h1 h2 hld ⊢; omega

private theorem homKernelPoset_isMaxLowerBound_beta_upperU {j p q : ℕ} (hjq : j < q) :
    IsMaxLowerBound {HomKernelPoset.betaChain j, .upperU p q} (.betaChain q) := by
  rw [isMaxLowerBound_pair_iff]
  refine ⟨hjq.le, Nat.le_refl q, fun d h1 h2 hld ↦ ?_⟩
  cases d <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at h1 h2 hld ⊢; omega

private theorem homKernelPoset_isMaxLowerBound_beta_upperZ {j p q k : ℕ} (hjq : j < q) :
    IsMaxLowerBound {HomKernelPoset.betaChain j, .upperZ p q k} (.betaChain q) := by
  rw [isMaxLowerBound_pair_iff]
  refine ⟨hjq.le, Nat.le_refl q, fun d h1 h2 hld ↦ ?_⟩
  cases d <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at h1 h2 hld ⊢; omega

private theorem homKernelPoset_isMaxLowerBound_upperU_upperU (p₁ q₁ p₂ q₂ : ℕ) :
    IsMaxLowerBound {HomKernelPoset.upperU p₁ q₁, .upperU p₂ q₂}
      (.upperU (max p₁ p₂) (max q₁ q₂)) := by
  rw [isMaxLowerBound_pair_iff]
  refine ⟨⟨le_max_left _ _, le_max_left _ _⟩, ⟨le_max_right _ _, le_max_right _ _⟩,
    fun d h1 h2 hld ↦ ?_⟩
  cases d <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at h1 h2 hld ⊢; omega

private theorem homKernelPoset_exists_isMaxLowerBound_upperU_upperZ (p₁ q₁ p₂ q₂ k₂ : ℕ) :
    ∃ l, IsMaxLowerBound {HomKernelPoset.upperU p₁ q₁, .upperZ p₂ q₂ k₂} l := by
  by_cases hne : max p₁ p₂ ≠ p₁ ∨ max q₁ q₂ ≠ q₁
  · refine ⟨.upperZ (max p₁ p₂) (max q₁ q₂) k₂, isMaxLowerBound_pair_iff.mpr
      ⟨⟨le_max_left _ _, le_max_left _ _, hne⟩,
        ⟨le_max_right _ _, le_max_right _ _, Nat.le_refl k₂⟩, fun d h1 h2 hld ↦ ?_⟩⟩
    cases d <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at h1 h2 hld ⊢; omega
  · push Not at hne
    have hp : p₂ ≤ p₁ := hne.1 ▸ le_max_right p₁ p₂
    have hq : q₂ ≤ q₁ := hne.2 ▸ le_max_right q₁ q₂
    refine ⟨.upperZ (p₁ + 1) q₁ k₂, isMaxLowerBound_pair_iff.mpr
      ⟨⟨Nat.le_succ p₁, Nat.le_refl q₁, Or.inl (Nat.succ_ne_self p₁)⟩,
        ⟨hp.trans (Nat.le_succ p₁), hq, Nat.le_refl k₂⟩, fun d h1 h2 hld ↦ ?_⟩⟩
    cases d <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at h1 h2 hld ⊢; omega

private theorem homKernelPoset_isMaxLowerBound_upperZ_upperZ (p₁ q₁ k₁ p₂ q₂ k₂ : ℕ) :
    IsMaxLowerBound {HomKernelPoset.upperZ p₁ q₁ k₁, .upperZ p₂ q₂ k₂}
      (.upperZ (max p₁ p₂) (max q₁ q₂) (max k₁ k₂)) := by
  rw [isMaxLowerBound_pair_iff]
  refine ⟨⟨le_max_left _ _, le_max_left _ _, le_max_left _ _⟩,
    ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩, fun d h1 h2 hld ↦ ?_⟩
  cases d <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at h1 h2 hld ⊢; omega

private theorem homKernelPoset_exists_isMinUpperBound (x y : HomKernelPoset) :
    ∃ u, IsMinUpperBound {x, y} u := by
  classical
  by_cases hxy : x ≤ y
  · exact ⟨y, homKernelPoset_isMinUpperBound_of_le hxy⟩
  · by_cases hyx : y ≤ x
    · exact ⟨x, (homKernelPoset_isMinUpperBound_of_le hyx).symm⟩
    · cases x with
      | bot => exact absurd bot_le hxy
      | top => exact absurd le_top hyx
      | alphaChain i =>
        cases y with
        | bot => exact absurd bot_le hyx
        | top => exact absurd le_top hxy
        | alphaChain i₂ => exact absurd (le_total i₂ i) (not_or.mpr ⟨hxy, hyx⟩)
        | betaChain j => exact ⟨.upperU i j, homKernelPoset_isMinUpperBound_alpha_beta i j⟩
        | upperU _ q =>
          exact ⟨.upperU i q, homKernelPoset_isMinUpperBound_alpha_upperU (not_le.mp hxy)⟩
        | upperZ _ q _ =>
          exact ⟨.upperU i q, homKernelPoset_isMinUpperBound_alpha_upperZ (not_le.mp hxy)⟩
      | betaChain j =>
        cases y with
        | bot => exact absurd bot_le hyx
        | top => exact absurd le_top hxy
        | alphaChain i => exact ⟨.upperU i j, (homKernelPoset_isMinUpperBound_alpha_beta i j).symm⟩
        | betaChain j₂ => exact absurd (le_total j₂ j) (not_or.mpr ⟨hxy, hyx⟩)
        | upperU p _ =>
          exact ⟨.upperU p j, homKernelPoset_isMinUpperBound_beta_upperU (not_le.mp hxy)⟩
        | upperZ p _ _ =>
          exact ⟨.upperU p j, homKernelPoset_isMinUpperBound_beta_upperZ (not_le.mp hxy)⟩
      | upperU p₁ q₁ =>
        cases y with
        | bot => exact absurd bot_le hyx
        | top => exact absurd le_top hxy
        | alphaChain i =>
          exact ⟨.upperU i q₁, (homKernelPoset_isMinUpperBound_alpha_upperU (not_le.mp hyx)).symm⟩
        | betaChain j =>
          exact ⟨.upperU p₁ j, (homKernelPoset_isMinUpperBound_beta_upperU (not_le.mp hyx)).symm⟩
        | upperU p₂ q₂ =>
          exact ⟨.upperU (min p₁ p₂) (min q₁ q₂),
            homKernelPoset_isMinUpperBound_upperU_upperU _ _ _ _⟩
        | upperZ p₂ q₂ k₂ =>
          exact homKernelPoset_exists_isMinUpperBound_upperU_upperZ p₁ q₁ p₂ q₂ k₂
      | upperZ p₁ q₁ k₁ =>
        cases y with
        | bot => exact absurd bot_le hyx
        | top => exact absurd le_top hxy
        | alphaChain i =>
          exact ⟨.upperU i q₁, (homKernelPoset_isMinUpperBound_alpha_upperZ (not_le.mp hyx)).symm⟩
        | betaChain j =>
          exact ⟨.upperU p₁ j, (homKernelPoset_isMinUpperBound_beta_upperZ (not_le.mp hyx)).symm⟩
        | upperU p₂ q₂ =>
          obtain ⟨u, hu⟩ := homKernelPoset_exists_isMinUpperBound_upperU_upperZ p₂ q₂ p₁ q₁ k₁
          exact ⟨u, hu.symm⟩
        | upperZ p₂ q₂ k₂ =>
          exact ⟨.upperZ (min p₁ p₂) (min q₁ q₂) (min k₁ k₂),
            homKernelPoset_isMinUpperBound_upperZ_upperZ _ _ _ _ _ _⟩

private theorem homKernelPoset_exists_isMaxLowerBound (x y : HomKernelPoset) :
    ∃ l, IsMaxLowerBound {x, y} l := by
  classical
  by_cases hxy : x ≤ y
  · exact ⟨x, homKernelPoset_isMaxLowerBound_of_le hxy⟩
  · by_cases hyx : y ≤ x
    · exact ⟨y, (homKernelPoset_isMaxLowerBound_of_le hyx).symm⟩
    · cases x with
      | bot => exact absurd bot_le hxy
      | top => exact absurd le_top hyx
      | alphaChain i =>
        cases y with
        | bot => exact absurd bot_le hyx
        | top => exact absurd le_top hxy
        | alphaChain i₂ => exact absurd (le_total i₂ i) (not_or.mpr ⟨hxy, hyx⟩)
        | betaChain j => exact ⟨.bot, homKernelPoset_isMaxLowerBound_alpha_beta i j⟩
        | upperU p _ =>
          exact ⟨.alphaChain p, homKernelPoset_isMaxLowerBound_alpha_upperU (not_le.mp hxy)⟩
        | upperZ p _ _ =>
          exact ⟨.alphaChain p, homKernelPoset_isMaxLowerBound_alpha_upperZ (not_le.mp hxy)⟩
      | betaChain j =>
        cases y with
        | bot => exact absurd bot_le hyx
        | top => exact absurd le_top hxy
        | alphaChain i => exact ⟨.bot, (homKernelPoset_isMaxLowerBound_alpha_beta i j).symm⟩
        | betaChain j₂ => exact absurd (le_total j₂ j) (not_or.mpr ⟨hxy, hyx⟩)
        | upperU _ q =>
          exact ⟨.betaChain q, homKernelPoset_isMaxLowerBound_beta_upperU (not_le.mp hxy)⟩
        | upperZ _ q _ =>
          exact ⟨.betaChain q, homKernelPoset_isMaxLowerBound_beta_upperZ (not_le.mp hxy)⟩
      | upperU p₁ q₁ =>
        cases y with
        | bot => exact absurd bot_le hyx
        | top => exact absurd le_top hxy
        | alphaChain _ =>
          exact ⟨.alphaChain p₁, (homKernelPoset_isMaxLowerBound_alpha_upperU (not_le.mp hyx)).symm⟩
        | betaChain _ =>
          exact ⟨.betaChain q₁, (homKernelPoset_isMaxLowerBound_beta_upperU (not_le.mp hyx)).symm⟩
        | upperU p₂ q₂ =>
          exact ⟨.upperU (max p₁ p₂) (max q₁ q₂),
            homKernelPoset_isMaxLowerBound_upperU_upperU _ _ _ _⟩
        | upperZ p₂ q₂ k₂ =>
          exact homKernelPoset_exists_isMaxLowerBound_upperU_upperZ p₁ q₁ p₂ q₂ k₂
      | upperZ p₁ q₁ k₁ =>
        cases y with
        | bot => exact absurd bot_le hyx
        | top => exact absurd le_top hxy
        | alphaChain _ =>
          exact ⟨.alphaChain p₁, (homKernelPoset_isMaxLowerBound_alpha_upperZ (not_le.mp hyx)).symm⟩
        | betaChain _ =>
          exact ⟨.betaChain q₁, (homKernelPoset_isMaxLowerBound_beta_upperZ (not_le.mp hyx)).symm⟩
        | upperU p₂ q₂ =>
          obtain ⟨l, hl⟩ := homKernelPoset_exists_isMaxLowerBound_upperU_upperZ p₂ q₂ p₁ q₁ k₁
          exact ⟨l, hl.symm⟩
        | upperZ p₂ q₂ k₂ =>
          exact ⟨.upperZ (max p₁ p₂) (max q₁ q₂) (max k₁ k₂),
            homKernelPoset_isMaxLowerBound_upperZ_upperZ _ _ _ _ _ _⟩

/-- `HomKernelPoset` is a quasi-lattice. -/
instance instIsQuasiLatticeHomKernelPoset : IsQuasiLattice HomKernelPoset where
  exists_isMinUpperBound := homKernelPoset_exists_isMinUpperBound
  exists_isMaxLowerBound := homKernelPoset_exists_isMaxLowerBound

/-- `HomKernelPoset` does not satisfy `IsLatticeOrder`, since `{alphaChain 0, upperZ 1 0 0}` has
minimal upper bound `upperU 0 0` and incomparable upper bound `upperZ 0 0 0`. -/
theorem not_isLatticeOrder_homKernelPoset : ¬ IsLatticeOrder HomKernelPoset := by
  intro h
  obtain ⟨u, hu⟩ := (isLatticeOrder_iff.mp h).1 (.alphaChain 0) (.upperZ 1 0 0)
  have hu_eq : HomKernelPoset.upperU 0 0 = u :=
    (isMinUpperBound_iff_eq_of_isLUB hu).mp
      (homKernelPoset_isMinUpperBound_alpha_upperZ Nat.zero_lt_one)
  subst hu_eq
  have hz : HomKernelPoset.upperZ 0 0 0 ∈
      upperBounds ({.alphaChain 0, .upperZ 1 0 0} : Set HomKernelPoset) := by
    intro x hx
    rcases hx with rfl | rfl
    · exact Nat.le_refl 0
    · exact ⟨Nat.zero_le 1, Nat.le_refl 0, Nat.le_refl 0⟩
  exact hu.2 hz

end HomKernelPosetQuasiLattice

section HomKernelMapProperties

/-- `homKernelMap` is surjective onto `Bool × Bool`. -/
theorem homKernelMap_surjective : Function.Surjective homKernelMap := by
  rintro ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂
  · exact ⟨.bot, rfl⟩
  · exact ⟨.betaChain 0, rfl⟩
  · exact ⟨.alphaChain 0, rfl⟩
  · exact ⟨.top, rfl⟩

private theorem homKernelMap_mono : Monotone homKernelMap := by
  intro x y hxy
  cases x <;> cases y <;> simp only [HomKernelPoset.le_iff, HomKernelPoset.lePred] at hxy <;>
    simp only [homKernelMap] <;> decide

private theorem image_eq_singleton_of_nonempty {α β : Type*} {f : α → β} {S : Set α} {c : β}
    (hS : S.Nonempty) (hc : ∀ x ∈ S, f x = c) : f '' S = {c} := by
  ext y
  rw [Set.mem_image, Set.mem_singleton_iff]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ hc x hx, fun hy ↦ let ⟨x, hx⟩ := hS; ⟨x, hx, hy ▸ hc x hx⟩⟩

private def homKernelPosetPCoord : HomKernelPoset → ℕ
  | .upperU p _ | .upperZ p _ _ => p
  | _ => 0

private def homKernelPosetQCoord : HomKernelPoset → ℕ
  | .upperU _ q | .upperZ _ q _ => q
  | _ => 0

private def homKernelPosetKCoord : HomKernelPoset → ℕ
  | .upperZ _ _ k => k
  | _ => 0

private theorem upperZ_le_of_coords {x : HomKernelPoset} (hx : homKernelMap x = (true, true))
    {p q k : ℕ} (hp : homKernelPosetPCoord x ≤ p) (hq : homKernelPosetQCoord x ≤ q)
    (hk : homKernelPosetKCoord x ≤ k)
    (hstrict : homKernelPosetPCoord x < p ∨ homKernelPosetQCoord x < q) :
    HomKernelPoset.upperZ p q k ≤ x := by
  cases x with
  | bot | alphaChain _ | betaChain _ => cases hx
  | top => exact le_top
  | upperU p₀ q₀ =>
    simp only [homKernelPosetPCoord, homKernelPosetQCoord] at hp hq hstrict
    exact ⟨hp, hq, hstrict.imp ne_of_gt ne_of_gt⟩
  | upperZ p₀ q₀ k₀ => exact ⟨hp, hq, hk⟩

private theorem homKernelMap_eq_true_true_of_mem_qMeet {x y l : HomKernelPoset}
    (hx : homKernelMap x = (true, true)) (hy : homKernelMap y = (true, true))
    (hl : l ∈ qMeet {x} {y}) : homKernelMap l = (true, true) := by
  have hl_max := mem_qMeet_singleton.mp hl
  let P := homKernelPosetPCoord x + homKernelPosetPCoord y + 1
  let Q := homKernelPosetQCoord x + homKernelPosetQCoord y + 1
  let K := homKernelPosetKCoord x + homKernelPosetKCoord y
  cases l with
  | upperU _ _ | upperZ _ _ _ | top => rfl
  | bot =>
    have hdx : HomKernelPoset.upperZ P Q K ≤ x :=
      upperZ_le_of_coords hx (by omega) (by omega) (by omega) (Or.inl (by omega))
    have hdy : HomKernelPoset.upperZ P Q K ≤ y :=
      upperZ_le_of_coords hy (by omega) (by omega) (by omega) (Or.inl (by omega))
    have heq := hl_max.eq_of_le hdx hdy bot_le
    nomatch heq
  | alphaChain i =>
    have hix : homKernelPosetPCoord x ≤ i := by
      have h := hl_max.left
      cases x <;> cases hx <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred,
        homKernelPosetPCoord] at h ⊢ <;> omega
    have hiy : homKernelPosetPCoord y ≤ i := by
      have h := hl_max.right
      cases y <;> cases hy <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred,
        homKernelPosetPCoord] at h ⊢ <;> omega
    have hdx : HomKernelPoset.upperZ i Q K ≤ x :=
      upperZ_le_of_coords hx hix (by omega) (by omega) (Or.inr (by omega))
    have hdy : HomKernelPoset.upperZ i Q K ≤ y :=
      upperZ_le_of_coords hy hiy (by omega) (by omega) (Or.inr (by omega))
    have heq := hl_max.eq_of_le hdx hdy (Nat.le_refl i)
    nomatch heq
  | betaChain j =>
    have hjx : homKernelPosetQCoord x ≤ j := by
      have h := hl_max.left
      cases x <;> cases hx <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred,
        homKernelPosetQCoord] at h ⊢ <;> omega
    have hjy : homKernelPosetQCoord y ≤ j := by
      have h := hl_max.right
      cases y <;> cases hy <;> simp [HomKernelPoset.le_iff, HomKernelPoset.lePred,
        homKernelPosetQCoord] at h ⊢ <;> omega
    have hdx : HomKernelPoset.upperZ P j K ≤ x :=
      upperZ_le_of_coords hx (by omega) hjx (by omega) (Or.inl (by omega))
    have hdy : HomKernelPoset.upperZ P j K ≤ y :=
      upperZ_le_of_coords hy (by omega) hjy (by omega) (Or.inl (by omega))
    have heq := hl_max.eq_of_le hdx hdy (Nat.le_refl j)
    nomatch heq

private theorem homKernelMap_eq_sup_of_mem_qJoin {x y u : HomKernelPoset}
    (hu : u ∈ qJoin {x} {y}) : homKernelMap u = homKernelMap x ⊔ homKernelMap y := by
  have hu_min := mem_qJoin_singleton.mp hu
  refine le_antisymm ?_ (sup_le (homKernelMap_mono hu_min.left) (homKernelMap_mono hu_min.right))
  have hcomp : x ≤ y ∨ y ≤ x ∨ homKernelMap x ⊔ homKernelMap y = (true, true) := by
    match x, y with
    | .bot, _ => exact Or.inl bot_le
    | _, .bot => exact Or.inr (Or.inl bot_le)
    | _, .top => exact Or.inl le_top
    | .top, _ => exact Or.inr (Or.inl le_top)
    | .alphaChain i₁, .alphaChain i₂ => exact (le_total i₂ i₁).elim Or.inl (Or.inr ∘ Or.inl)
    | .betaChain j₁, .betaChain j₂ => exact (le_total j₂ j₁).elim Or.inl (Or.inr ∘ Or.inl)
    | .alphaChain _, .betaChain _ | .betaChain _, .alphaChain _ => exact Or.inr (Or.inr rfl)
    | .alphaChain _, .upperU _ _ | .alphaChain _, .upperZ _ _ _ => exact Or.inr (Or.inr rfl)
    | .betaChain _, .upperU _ _ | .betaChain _, .upperZ _ _ _ => exact Or.inr (Or.inr rfl)
    | .upperU _ _, .alphaChain _ | .upperU _ _, .betaChain _ => exact Or.inr (Or.inr rfl)
    | .upperZ _ _ _, .alphaChain _ | .upperZ _ _ _, .betaChain _ => exact Or.inr (Or.inr rfl)
    | .upperU _ _, .upperU _ _ | .upperU _ _, .upperZ _ _ _ => exact Or.inr (Or.inr rfl)
    | .upperZ _ _ _, .upperU _ _ | .upperZ _ _ _, .upperZ _ _ _ => exact Or.inr (Or.inr rfl)
  rcases hcomp with hxy | hyx | htop
  · have huy : u = y := Set.mem_singleton_iff.mp (qJoin_singleton_of_le hxy ▸ hu)
    rw [huy, sup_eq_right.mpr (homKernelMap_mono hxy)]
  · have hux : u = x := Set.mem_singleton_iff.mp (qJoin_singleton_of_ge hyx ▸ hu)
    rw [hux, sup_eq_left.mpr (homKernelMap_mono hyx)]
  · rw [htop]
    exact ⟨Bool.le_true _, Bool.le_true _⟩

private theorem homKernelMap_eq_true_false_of_mem_qMeet_alpha {i : ℕ} {y l : HomKernelPoset}
    (hnotle : ¬ HomKernelPoset.alphaChain i ≤ y) (hy : homKernelMap y = (true, true))
    (hl : l ∈ qMeet {HomKernelPoset.alphaChain i} {y}) :
    homKernelMap l = (true, false) := by
  have hl_max := mem_qMeet_singleton.mp hl
  have hp_ub : ∃ p, i ≤ p ∧ HomKernelPoset.alphaChain p ≤ y := by
    cases y with
    | bot | alphaChain _ | betaChain _ => cases hy
    | top => exact absurd le_top hnotle
    | upperU p _ => exact ⟨p, le_of_not_ge hnotle, Nat.le_refl p⟩
    | upperZ p _ _ => exact ⟨p, le_of_not_ge hnotle, Nat.le_refl p⟩
  obtain ⟨p, hip, hpy⟩ := hp_ub
  have hl_le := hl_max.left
  cases l with
  | alphaChain _ => rfl
  | betaChain _ | upperU _ _ | upperZ _ _ _ | top =>
    simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at hl_le
  | bot =>
    have heq := hl_max.eq_of_le (d := .alphaChain p) hip hpy bot_le
    nomatch heq

private theorem homKernelMap_eq_false_true_of_mem_qMeet_beta {j : ℕ} {y l : HomKernelPoset}
    (hnotle : ¬ HomKernelPoset.betaChain j ≤ y) (hy : homKernelMap y = (true, true))
    (hl : l ∈ qMeet {HomKernelPoset.betaChain j} {y}) :
    homKernelMap l = (false, true) := by
  have hl_max := mem_qMeet_singleton.mp hl
  have hq_ub : ∃ q, j ≤ q ∧ HomKernelPoset.betaChain q ≤ y := by
    cases y with
    | bot | alphaChain _ | betaChain _ => cases hy
    | top => exact absurd le_top hnotle
    | upperU _ q => exact ⟨q, le_of_not_ge hnotle, Nat.le_refl q⟩
    | upperZ _ q _ => exact ⟨q, le_of_not_ge hnotle, Nat.le_refl q⟩
  obtain ⟨q, hjq, hqy⟩ := hq_ub
  have hl_le := hl_max.left
  cases l with
  | betaChain _ => rfl
  | alphaChain _ | upperU _ _ | upperZ _ _ _ | top =>
    simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at hl_le
  | bot =>
    have heq := hl_max.eq_of_le (d := .betaChain q) hjq hqy bot_le
    nomatch heq

private theorem homKernelMap_eq_inf_of_mem_qMeet {x y l : HomKernelPoset}
    (hl : l ∈ qMeet {x} {y}) : homKernelMap l = homKernelMap x ⊓ homKernelMap y := by
  classical
  by_cases hxy : x ≤ y
  · have hlx : l = x := Set.mem_singleton_iff.mp (qMeet_singleton_of_le hxy ▸ hl)
    rw [hlx, inf_eq_left.mpr (homKernelMap_mono hxy)]
  · by_cases hyx : y ≤ x
    · have hly : l = y := Set.mem_singleton_iff.mp (qMeet_singleton_of_ge hyx ▸ hl)
      rw [hly, inf_eq_right.mpr (homKernelMap_mono hyx)]
    · have hl_max := mem_qMeet_singleton.mp hl
      have hle : homKernelMap l ≤ homKernelMap x ⊓ homKernelMap y :=
        le_inf (homKernelMap_mono hl_max.left) (homKernelMap_mono hl_max.right)
      cases x with
      | bot => exact absurd bot_le hxy
      | top => exact absurd le_top hyx
      | alphaChain i =>
        cases y with
        | bot => exact absurd bot_le hyx
        | top => exact absurd le_top hxy
        | alphaChain i₂ => exact absurd (le_total i₂ i) (not_or.mpr ⟨hxy, hyx⟩)
        | betaChain _ => exact le_antisymm hle ⟨Bool.false_le _, Bool.false_le _⟩
        | upperU _ _ | upperZ _ _ _ =>
          exact homKernelMap_eq_true_false_of_mem_qMeet_alpha hxy rfl hl
      | betaChain j =>
        cases y with
        | bot => exact absurd bot_le hyx
        | top => exact absurd le_top hxy
        | alphaChain _ => exact le_antisymm hle ⟨Bool.false_le _, Bool.false_le _⟩
        | betaChain j₂ => exact absurd (le_total j₂ j) (not_or.mpr ⟨hxy, hyx⟩)
        | upperU _ _ | upperZ _ _ _ =>
          exact homKernelMap_eq_false_true_of_mem_qMeet_beta hxy rfl hl
      | upperU _ _ | upperZ _ _ _ =>
        cases y with
        | bot => exact absurd bot_le hyx
        | top => exact absurd le_top hxy
        | alphaChain _ =>
          rw [qMeet_comm] at hl
          exact homKernelMap_eq_true_false_of_mem_qMeet_alpha hyx rfl hl
        | betaChain _ =>
          rw [qMeet_comm] at hl
          exact homKernelMap_eq_false_true_of_mem_qMeet_beta hyx rfl hl
        | upperU _ _ | upperZ _ _ _ =>
          exact homKernelMap_eq_true_true_of_mem_qMeet rfl rfl hl

/-- `homKernelMap : HomKernelPoset → Bool × Bool` is a quasi-lattice homomorphism. -/
theorem isQLatticeHom_homKernelMap : IsQLatticeHom homKernelMap := by
  rw [isQLatticeHom_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [qJoin_singleton_eq_sup]
    exact image_eq_singleton_of_nonempty (qJoin_singleton_nonempty x y)
      fun _ hu ↦ homKernelMap_eq_sup_of_mem_qJoin hu
  · rw [qMeet_singleton_eq_inf]
    exact image_eq_singleton_of_nonempty (qMeet_singleton_nonempty x y)
      fun _ hl ↦ homKernelMap_eq_inf_of_mem_qMeet hl

/-- In `HomKernelPoset`, the setwise quasi-join of `{alphaChain i}` and `{betaChain j}` is the
singleton `{upperU i j}`. -/
theorem homKernelPoset_qJoin_alphaChain_betaChain (i j : ℕ) :
    qJoin {HomKernelPoset.alphaChain i} {HomKernelPoset.betaChain j} =
      {HomKernelPoset.upperU i j} := by
  ext u
  rw [mem_qJoin_singleton, Set.mem_singleton_iff]
  refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ homKernelPoset_isMinUpperBound_alpha_beta i j⟩
  cases u with
  | bot | alphaChain _ | betaChain _ =>
    have h1 := hu.left; have h2 := hu.right
    simp [HomKernelPoset.le_iff, HomKernelPoset.lePred] at h1 h2
  | upperU p q =>
    have h1 : p ≤ i := hu.left
    have h2 : q ≤ j := hu.right
    exact (hu.eq_of_ge (d := .upperU i j) (Nat.le_refl i) (Nat.le_refl j)
      (⟨h1, h2⟩ : HomKernelPoset.upperU i j ≤ .upperU p q)).symm
  | upperZ p q k =>
    have h1 : p ≤ i := hu.left
    have h2 : q ≤ j := hu.right
    have hk := hu.eq_of_ge (d := .upperZ p q (k + 1)) h1 h2
      (⟨Nat.le_refl p, Nat.le_refl q, Nat.le_succ k⟩ :
        HomKernelPoset.upperZ p q (k + 1) ≤ .upperZ p q k)
    cases hk
  | top => exact (hu.eq_of_ge (d := .upperU i j) (Nat.le_refl i) (Nat.le_refl j) le_top).symm

/-- The kernel equivalence relation `Setoid.ker homKernelMap` of the surjective quasi-lattice
homomorphism `homKernelMap` does not satisfy `IsStarCondition`. -/
theorem not_isStarCondition_ker_homKernelMap :
    ¬ IsStarCondition (Setoid.ker homKernelMap) := by
  intro hstar
  have h1 := (isStarCondition_iff.mp hstar).1
  have hne : equivClass (Setoid.ker homKernelMap) (.alphaChain 0) ≠
      equivClass (Setoid.ker homKernelMap) (.betaChain 0) := by
    rw [ne_eq, equivClass_eq_iff]
    change homKernelMap (.alphaChain 0) ≠ homKernelMap (.betaChain 0)
    decide
  have hx : HomKernelPoset.alphaChain 0 ≤ .upperZ 0 0 0 := Nat.le_refl 0
  have hy : HomKernelPoset.betaChain 0 ≤ .upperZ 0 0 0 := Nat.le_refl 0
  obtain ⟨a, ha, b, hb, d, hd, hdz⟩ := h1 hne hx hy
  have ha' : homKernelMap a = (true, false) := mem_equivClass.mp ha
  have hb' : homKernelMap b = (false, true) := mem_equivClass.mp hb
  cases a with
  | bot | betaChain _ | upperU _ _ | upperZ _ _ _ | top => cases ha'
  | alphaChain i =>
    cases b with
    | bot | alphaChain _ | upperU _ _ | upperZ _ _ _ | top => cases hb'
    | betaChain j =>
      rw [homKernelPoset_qJoin_alphaChain_betaChain i j, Set.mem_singleton_iff] at hd
      subst hd
      exact hdz

/-- Existence of a surjective quasi-lattice homomorphism from a nonempty quasi-lattice onto a
nonempty lattice whose kernel fails `IsStarCondition`. -/
theorem exists_surjective_isQLatticeHom_not_isStarCondition :
    ∃ (P L : Type) (_ : Nonempty P) (_ : PartialOrder P) (_ : IsQuasiLattice P)
      (_ : Nonempty L) (_ : Lattice L) (T : P → L),
      Function.Surjective T ∧ IsQLatticeHom T ∧ ¬ IsStarCondition (Setoid.ker T) :=
  ⟨HomKernelPoset, Bool × Bool, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, homKernelMap,
    homKernelMap_surjective, isQLatticeHom_homKernelMap, not_isStarCondition_ker_homKernelMap⟩

end HomKernelMapProperties

/-! ### Part 3: Asymmetry witness for the literal printed clause in setwise equivalence -/

/-- The literal printed two-clause formula for setwise equivalence modulo `θ`, in which the second
clause quantifies `a ∈ B` rather than `a ∈ A`. -/
def LiteralSetRelClause {P : Type*} (θ : Setoid P) (A B : Set P) : Prop :=
  (∀ a ∈ A, ∃ b ∈ B, θ a b) ∧ (∀ b ∈ B, ∃ a ∈ B, θ a b)

theorem literalSetRelClause_def {P : Type*} (θ : Setoid P) (A B : Set P) :
    LiteralSetRelClause θ A B = ((∀ a ∈ A, ∃ b ∈ B, θ a b) ∧ (∀ b ∈ B, ∃ a ∈ B, θ a b)) := rfl

@[simp, grind =]
theorem literalSetRelClause_iff {P : Type*} {θ : Setoid P} {A B : Set P} :
    LiteralSetRelClause θ A B ↔ (∀ a ∈ A, ∃ b ∈ B, θ a b) ∧ (∀ b ∈ B, ∃ a ∈ B, θ a b) := Iff.rfl

/-- Under the equality relation `⊥ : Setoid Bool`, `{true}` and `{true, false}` satisfy
`LiteralSetRelClause`. -/
theorem literalSetRelClause_true_singleton_pair :
    LiteralSetRelClause (⊥ : Setoid Bool) {true} {true, false} :=
  ⟨fun _ ha ↦ ⟨true, Set.mem_insert true {false}, Set.mem_singleton_iff.mp ha⟩,
    fun b hb ↦ ⟨b, hb, rfl⟩⟩

/-- Under the equality relation `⊥ : Setoid Bool`, `{true, false}` and `{true}` do not satisfy
`LiteralSetRelClause`. -/
theorem not_literalSetRelClause_pair_true_singleton :
    ¬ LiteralSetRelClause (⊥ : Setoid Bool) {true, false} {true} := by
  rintro ⟨h1, _⟩
  obtain ⟨b, hb, hfb⟩ := h1 false (Set.mem_insert_of_mem true (Set.mem_singleton false))
  rw [Set.mem_singleton_iff] at hb
  subst hb
  exact Bool.false_ne_true hfb

/-- `LiteralSetRelClause (⊥ : Setoid Bool)` is not a symmetric relation on `Set Bool`. -/
theorem not_symmetric_literalSetRelClause_bool :
    ¬ Std.Symm (LiteralSetRelClause (⊥ : Setoid Bool)) := fun hsymm ↦
  not_literalSetRelClause_pair_true_singleton
    (hsymm.symm _ _ literalSetRelClause_true_singleton_pair)

end Papers.arxiv_1905_04834
