module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Iturrioz, "Rough sets and
   three-valued structures", arXiv:1905.09926, https://arxiv.org/abs/1905.09926v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1905_09926.RoughSetAlgebra
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

/-!
# Rough Sets and Three-Valued Structures — Section 4: Quotients and Membership Functions

Formalization of Section 4 (pp. 602–603) of Luisa Iturrioz,
*"Rough sets and three-valued structures"*, `arXiv:1905.09926v1` (`2019-05-19`, published in
*Logic at Work*, Chapter 33, Physica-Verlag, 1999, pp. 596–603;
`main.tex`, lines 309–350).

## Main declarations

- **Monteiro congruence and quotient three-valued Łukasiewicz algebra**:
  `Papers.arxiv_1905_09926.monteiroRel`,
  `Papers.arxiv_1905_09926.monteiroSetoid`,
  `Papers.arxiv_1905_09926.monteiroRel_monteiroInter`,
  `Papers.arxiv_1905_09926.monteiroRel_monteiroUnion`,
  `Papers.arxiv_1905_09926.monteiroRel_compl`,
  `Papers.arxiv_1905_09926.monteiroRel_upperApprox`,
  `Papers.arxiv_1905_09926.RoughQuotient`,
  `Papers.arxiv_1905_09926.RoughQuotient.mk`,
  `Papers.arxiv_1905_09926.RoughQuotient.instThreeValuedLukasiewiczAlgebra`,
  `Papers.arxiv_1905_09926.RoughQuotient.indiscernibilityRoughQuotientAlgebra`,
  `Papers.arxiv_1905_09926.roughQuotientEquivRoughSet`.
- **Pawlak rough membership function `μ_A : Ob → {0, 1/2, 1}` and Proposition 4.1**:
  `Papers.arxiv_1905_09926.roughMem`,
  `Papers.arxiv_1905_09926.roughMem_eq_one_iff`,
  `Papers.arxiv_1905_09926.roughMem_eq_half_iff`,
  `Papers.arxiv_1905_09926.roughMem_eq_zero_iff`,
  `Papers.arxiv_1905_09926.roughMem_mem_values`,
  `Papers.arxiv_1905_09926.roughMem_eq_iff_monteiroRel`,
  `Papers.arxiv_1905_09926.roughMemQuot`,
  `Papers.arxiv_1905_09926.roughMemQuot_injective`,
  `Papers.arxiv_1905_09926.roughMem_monteiroUnion`,
  `Papers.arxiv_1905_09926.roughMem_monteiroUnion_cases`,
  `Papers.arxiv_1905_09926.roughMem_monteiroInter`,
  `Papers.arxiv_1905_09926.roughMem_compl`,
  `Papers.arxiv_1905_09926.roughMem_upperApprox`,
  `Papers.arxiv_1905_09926.roughMem_lowerApprox`,
  `Papers.arxiv_1905_09926.roughTruth`,
  `Papers.arxiv_1905_09926.kleeneThreeChainToReal`,
  `Papers.arxiv_1905_09926.kleeneThreeChainToReal_roughTruth`.
- **Concrete witnesses on `sampleInfoSystem`**:
  `Papers.arxiv_1905_09926.sampleInfoSystem_roughMem_0_02`,
  `Papers.arxiv_1905_09926.sampleInfoSystem_roughMem_0_13`,
  `Papers.arxiv_1905_09926.sampleInfoSystem_monteiro_roughMem_0`,
  `Papers.arxiv_1905_09926.sampleInfoSystem_ordinary_union_fails_roughMem`,
  `Papers.arxiv_1905_09926.sampleInfoSystem_ordinary_inter_fails_roughMem`.

## Source correspondence

- `main.tex`, lines 313–325 (Monteiro congruence `A ≡ B (mod R)`,
  congruence properties on `∩̇, ⊎, ¬, M`, quotient Łukasiewicz algebra `P(Ob)/≡`, and
  isomorphism with `RoughSet R`):
  `monteiroRel`, `monteiroSetoid`, `monteiroRel_monteiroInter`, `monteiroRel_monteiroUnion`,
  `monteiroRel_compl`, `monteiroRel_upperApprox`, `RoughQuotient`, `RoughQuotient.mk`,
  `RoughQuotient.instThreeValuedLukasiewiczAlgebra`,
  `RoughQuotient.indiscernibilityRoughQuotientAlgebra`, `roughQuotientEquivRoughSet`.
- `main.tex`, lines 327–336 (Pawlak rough membership function
  `μ_A : Ob → {0, 1/2, 1}`):
  `roughMem`, `roughMem_eq_one_iff`, `roughMem_eq_half_iff`, `roughMem_eq_zero_iff`,
  `roughMem_mem_values`, `roughMem_eq_iff_monteiroRel`, `roughMemQuot`,
  `roughMemQuot_injective`.
- `main.tex`, lines 339–349 (**Proposition 4.1**: extension of
  `μ_A` to `⊎`, `∩̇`, and `¬`, and three-valued truth-value interpretation):
  `roughMem_monteiroUnion`, `roughMem_monteiroUnion_cases`, `roughMem_monteiroInter`,
  `roughMem_compl`, `roughMem_upperApprox`, `roughMem_lowerApprox`, `roughTruth`,
  `kleeneThreeChainToReal`, `kleeneThreeChainToReal_roughTruth`,
  `sampleInfoSystem_monteiro_roughMem_0`, `sampleInfoSystem_ordinary_union_fails_roughMem`,
  `sampleInfoSystem_ordinary_inter_fails_roughMem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1905_09926

open Order
open scoped SetRel

/-! ### Monteiro Congruence and Quotient Three-Valued Łukasiewicz Algebra `P(Ob)/≡` -/

section MonteiroQuotient

section Congruence

variable {Ob : Type*}

/-- Monteiro equivalence relation `A ≡ B (mod R)` on `Set Ob`: `L A = L B ∧ M A = M B`. -/
def monteiroRel (R : SetRel Ob Ob) (A B : Set Ob) : Prop :=
  lowerApprox R A = lowerApprox R B ∧ upperApprox R A = upperApprox R B

theorem monteiroRel_def (R : SetRel Ob Ob) (A B : Set Ob) :
    monteiroRel R A B ↔ lowerApprox R A = lowerApprox R B ∧ upperApprox R A = upperApprox R B :=
  Iff.rfl

@[simp, grind =]
theorem monteiroRel_iff (R : SetRel Ob Ob) (A B : Set Ob) :
    monteiroRel R A B ↔ lowerApprox R A = lowerApprox R B ∧ upperApprox R A = upperApprox R B :=
  Iff.rfl

/-- `monteiroRel R` is an equivalence relation on `Set Ob`. -/
theorem monteiroRel_equivalence (R : SetRel Ob Ob) : Equivalence (monteiroRel R) where
  refl _ := ⟨rfl, rfl⟩
  symm h := ⟨h.1.symm, h.2.symm⟩
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- The `Setoid` on `Set Ob` induced by `monteiroRel R`. -/
def monteiroSetoid (R : SetRel Ob Ob) : Setoid (Set Ob) :=
  ⟨monteiroRel R, monteiroRel_equivalence R⟩

@[simp]
theorem monteiroSetoid_r (R : SetRel Ob Ob) (A B : Set Ob) :
    (monteiroSetoid R).r A B ↔ monteiroRel R A B :=
  Iff.rfl

/-- Complement is compatible with `monteiroRel R`. -/
theorem monteiroRel_compl {R : SetRel Ob Ob} {A₁ A₂ : Set Ob} (h : monteiroRel R A₁ A₂) :
    monteiroRel R A₁ᶜ A₂ᶜ := by
  rw [monteiroRel_iff, lowerApprox_compl, lowerApprox_compl, upperApprox_compl,
    upperApprox_compl, h.1, h.2]
  exact ⟨rfl, rfl⟩

/-- `monteiroInter` is compatible with `monteiroRel R` when `R` is an equivalence relation. -/
theorem monteiroRel_monteiroInter {R : SetRel Ob Ob} [R.IsEquiv]
    {A₁ A₂ B₁ B₂ : Set Ob} (hA : monteiroRel R A₁ A₂) (hB : monteiroRel R B₁ B₂) :
    monteiroRel R (monteiroInter R A₁ B₁) (monteiroInter R A₂ B₂) := by
  rw [monteiroRel_iff, lowerApprox_monteiroInter, lowerApprox_monteiroInter,
    upperApprox_monteiroInter, upperApprox_monteiroInter, hA.1, hB.1, hA.2, hB.2]
  exact ⟨rfl, rfl⟩

/-- `monteiroUnion` is compatible with `monteiroRel R` when `R` is an equivalence relation. -/
theorem monteiroRel_monteiroUnion {R : SetRel Ob Ob} [R.IsEquiv]
    {A₁ A₂ B₁ B₂ : Set Ob} (hA : monteiroRel R A₁ A₂) (hB : monteiroRel R B₁ B₂) :
    monteiroRel R (monteiroUnion R A₁ B₁) (monteiroUnion R A₂ B₂) := by
  rw [monteiroRel_iff, lowerApprox_monteiroUnion, lowerApprox_monteiroUnion,
    upperApprox_monteiroUnion, upperApprox_monteiroUnion, hA.1, hB.1, hA.2, hB.2]
  exact ⟨rfl, rfl⟩

/-- `upperApprox` is compatible with `monteiroRel R` when `R` is an equivalence relation. -/
theorem monteiroRel_upperApprox {R : SetRel Ob Ob} [R.IsEquiv]
    {A₁ A₂ : Set Ob} (h : monteiroRel R A₁ A₂) :
    monteiroRel R (upperApprox R A₁) (upperApprox R A₂) := by
  rw [monteiroRel_iff, lowerApprox_upperApprox, lowerApprox_upperApprox,
    upperApprox_idem, upperApprox_idem, h.2]
  exact ⟨rfl, rfl⟩

/-- `lowerApprox` is compatible with `monteiroRel R` when `R` is an equivalence relation. -/
theorem monteiroRel_lowerApprox {R : SetRel Ob Ob} [R.IsEquiv]
    {A₁ A₂ : Set Ob} (h : monteiroRel R A₁ A₂) :
    monteiroRel R (lowerApprox R A₁) (lowerApprox R A₂) := by
  rw [monteiroRel_iff, lowerApprox_idem, lowerApprox_idem,
    upperApprox_lowerApprox, upperApprox_lowerApprox, h.1]
  exact ⟨rfl, rfl⟩

end Congruence

/-- Monteiro's rough quotient `P(Ob) / ≡` associated with a relation `R : SetRel Ob Ob`. -/
def RoughQuotient {Ob : Type*} (R : SetRel Ob Ob) : Type _ :=
  Quotient (monteiroSetoid R)

namespace RoughQuotient

section QuotientAPI

variable {Ob : Type*}

/-- Canonical quotient projection `|A|` sending `A : Set Ob` to its Monteiro congruence class. -/
def mk (R : SetRel Ob Ob) (A : Set Ob) : RoughQuotient R :=
  Quotient.mk (monteiroSetoid R) A

theorem mk_def (R : SetRel Ob Ob) (A : Set Ob) :
    mk R A = Quotient.mk (monteiroSetoid R) A := rfl

@[elab_as_elim]
private theorem ind {R : SetRel Ob Ob} {P : RoughQuotient R → Prop}
    (h : ∀ A : Set Ob, P (mk R A)) (q : RoughQuotient R) : P q :=
  Quotient.ind h q

@[elab_as_elim]
private theorem ind₂ {R : SetRel Ob Ob} {P : RoughQuotient R → RoughQuotient R → Prop}
    (h : ∀ A B : Set Ob, P (mk R A) (mk R B)) (q₁ q₂ : RoughQuotient R) : P q₁ q₂ :=
  Quotient.ind₂ h q₁ q₂

/-- Lift a unary function from `Set Ob` to `RoughQuotient R`. -/
def lift {R : SetRel Ob Ob} {α : Sort*} (f : Set Ob → α)
    (hf : ∀ A B : Set Ob, monteiroRel R A B → f A = f B) (q : RoughQuotient R) : α :=
  Quotient.lift f hf q

@[simp]
theorem lift_mk {R : SetRel Ob Ob} {α : Sort*} (f : Set Ob → α)
    (hf : ∀ A B : Set Ob, monteiroRel R A B → f A = f B) (A : Set Ob) :
    lift f hf (mk R A) = f A := rfl

/-- Lift a binary function from `Set Ob` to `RoughQuotient R`. -/
def lift₂ {R : SetRel Ob Ob} {α : Sort*} (f : Set Ob → Set Ob → α)
    (hf : ∀ A₁ B₁ A₂ B₂ : Set Ob, monteiroRel R A₁ A₂ → monteiroRel R B₁ B₂ → f A₁ B₁ = f A₂ B₂)
    (q₁ q₂ : RoughQuotient R) : α :=
  Quotient.lift₂ f hf q₁ q₂

@[simp]
theorem lift₂_mk {R : SetRel Ob Ob} {α : Sort*} (f : Set Ob → Set Ob → α)
    (hf : ∀ A₁ B₁ A₂ B₂ : Set Ob, monteiroRel R A₁ A₂ → monteiroRel R B₁ B₂ → f A₁ B₁ = f A₂ B₂)
    (A B : Set Ob) : lift₂ f hf (mk R A) (mk R B) = f A B := rfl

/-- Map a unary operation on `Set Ob` to `RoughQuotient R`. -/
def map (R : SetRel Ob Ob) (f : Set Ob → Set Ob)
    (hf : ∀ A B : Set Ob, monteiroRel R A B → monteiroRel R (f A) (f B)) :
    RoughQuotient R → RoughQuotient R :=
  Quotient.map f hf

@[simp]
theorem map_mk {R : SetRel Ob Ob} (f : Set Ob → Set Ob)
    (hf : ∀ A B : Set Ob, monteiroRel R A B → monteiroRel R (f A) (f B)) (A : Set Ob) :
    map R f hf (mk R A) = mk R (f A) := rfl

/-- Map a binary operation on `Set Ob` to `RoughQuotient R`. -/
def map₂ (R : SetRel Ob Ob) (f : Set Ob → Set Ob → Set Ob)
    (hf : ∀ A₁ A₂ : Set Ob, monteiroRel R A₁ A₂ →
      ∀ B₁ B₂ : Set Ob, monteiroRel R B₁ B₂ → monteiroRel R (f A₁ B₁) (f A₂ B₂)) :
    RoughQuotient R → RoughQuotient R → RoughQuotient R :=
  Quotient.map₂ f hf

@[simp]
theorem map₂_mk {R : SetRel Ob Ob} (f : Set Ob → Set Ob → Set Ob)
    (hf : ∀ A₁ A₂ : Set Ob, monteiroRel R A₁ A₂ →
      ∀ B₁ B₂ : Set Ob, monteiroRel R B₁ B₂ → monteiroRel R (f A₁ B₁) (f A₂ B₂))
    (A B : Set Ob) : map₂ R f hf (mk R A) (mk R B) = mk R (f A B) := rfl

theorem eq_iff_monteiroRel {R : SetRel Ob Ob} {A B : Set Ob} :
    mk R A = mk R B ↔ monteiroRel R A B :=
  Quotient.eq (r := monteiroSetoid R)

theorem sound {R : SetRel Ob Ob} {A B : Set Ob} (h : monteiroRel R A B) :
    mk R A = mk R B :=
  Quotient.sound h

/-- Componentwise inclusion partial order on `RoughQuotient R`:
`|A| ≤ |B| ↔ L A ⊆ L B ∧ M A ⊆ M B`. -/
instance instPartialOrder (R : SetRel Ob Ob) : PartialOrder (RoughQuotient R) where
  le := lift₂
    (fun A B ↦ lowerApprox R A ⊆ lowerApprox R B ∧ upperApprox R A ⊆ upperApprox R B)
    fun _ _ _ _ h₁ h₂ ↦ propext (by rw [h₁.1, h₁.2, h₂.1, h₂.2])
  le_refl p := by
    induction p using RoughQuotient.ind with | h A => exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  le_trans p q r := by
    induction p using RoughQuotient.ind with | h A =>
    induction q using RoughQuotient.ind with | h B =>
    induction r using RoughQuotient.ind with | h C =>
    exact fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm p q := by
    induction p using RoughQuotient.ind with | h A =>
    induction q using RoughQuotient.ind with | h B =>
    exact fun h₁ h₂ ↦ sound ⟨Set.Subset.antisymm h₁.1 h₂.1, Set.Subset.antisymm h₁.2 h₂.2⟩

@[simp]
theorem mk_le_mk_iff {R : SetRel Ob Ob} {A B : Set Ob} :
    mk R A ≤ mk R B ↔ lowerApprox R A ⊆ lowerApprox R B ∧ upperApprox R A ⊆ upperApprox R B :=
  Iff.rfl

end QuotientAPI

section QuotientAlgebra

variable {Ob : Type*} {R : SetRel Ob Ob} [R.IsEquiv]

/-- Distributive lattice structure on `RoughQuotient R` with `|A| ⊔ |B| = |A ⊎ B|` and
`|A| ⊓ |B| = |A ∩̇ B|`. -/
instance instDistribLattice : DistribLattice (RoughQuotient R) :=
  { instPartialOrder R with
    sup := map₂ R (monteiroUnion R) fun _ _ hA _ _ hB ↦ monteiroRel_monteiroUnion hA hB
    inf := map₂ R (monteiroInter R) fun _ _ hA _ _ hB ↦ monteiroRel_monteiroInter hA hB
    le_sup_left p q := by
      induction p using RoughQuotient.ind with | h A =>
      induction q using RoughQuotient.ind with | h B =>
      rw [map₂_mk, mk_le_mk_iff, lowerApprox_monteiroUnion, upperApprox_monteiroUnion]
      exact ⟨Set.subset_union_left, Set.subset_union_left⟩
    le_sup_right p q := by
      induction p using RoughQuotient.ind with | h A =>
      induction q using RoughQuotient.ind with | h B =>
      rw [map₂_mk, mk_le_mk_iff, lowerApprox_monteiroUnion, upperApprox_monteiroUnion]
      exact ⟨Set.subset_union_right, Set.subset_union_right⟩
    sup_le p q r := by
      induction p using RoughQuotient.ind with | h A =>
      induction q using RoughQuotient.ind with | h B =>
      induction r using RoughQuotient.ind with | h C =>
      intro hAC hBC
      rw [map₂_mk, mk_le_mk_iff, lowerApprox_monteiroUnion, upperApprox_monteiroUnion]
      exact ⟨Set.union_subset hAC.1 hBC.1, Set.union_subset hAC.2 hBC.2⟩
    inf_le_left p q := by
      induction p using RoughQuotient.ind with | h A =>
      induction q using RoughQuotient.ind with | h B =>
      rw [map₂_mk, mk_le_mk_iff, lowerApprox_monteiroInter, upperApprox_monteiroInter]
      exact ⟨Set.inter_subset_left, Set.inter_subset_left⟩
    inf_le_right p q := by
      induction p using RoughQuotient.ind with | h A =>
      induction q using RoughQuotient.ind with | h B =>
      rw [map₂_mk, mk_le_mk_iff, lowerApprox_monteiroInter, upperApprox_monteiroInter]
      exact ⟨Set.inter_subset_right, Set.inter_subset_right⟩
    le_inf p q r := by
      induction p using RoughQuotient.ind with | h A =>
      induction q using RoughQuotient.ind with | h B =>
      induction r using RoughQuotient.ind with | h C =>
      intro hAB hAC
      rw [map₂_mk, mk_le_mk_iff, lowerApprox_monteiroInter, upperApprox_monteiroInter]
      exact ⟨Set.subset_inter hAB.1 hAC.1, Set.subset_inter hAB.2 hAC.2⟩
    le_sup_inf p q r := by
      induction p using RoughQuotient.ind with | h A =>
      induction q using RoughQuotient.ind with | h B =>
      induction r using RoughQuotient.ind with | h C =>
      change mk R (monteiroInter R (monteiroUnion R A B) (monteiroUnion R A C)) ≤
        mk R (monteiroUnion R A (monteiroInter R B C))
      rw [mk_le_mk_iff, lowerApprox_monteiroInter, lowerApprox_monteiroUnion,
        lowerApprox_monteiroUnion, lowerApprox_monteiroUnion, lowerApprox_monteiroInter,
        upperApprox_monteiroInter, upperApprox_monteiroUnion, upperApprox_monteiroUnion,
        upperApprox_monteiroUnion, upperApprox_monteiroInter]
      exact ⟨le_sup_inf, le_sup_inf⟩ }

/-- Bounded order on `RoughQuotient R` with `⊥ = |∅|` and `⊤ = |Ob|`. -/
instance instBoundedOrder : BoundedOrder (RoughQuotient R) where
  top := mk R Set.univ
  bot := mk R ∅
  le_top p := by
    induction p using RoughQuotient.ind with | h A =>
      rw [mk_le_mk_iff, lowerApprox_univ, upperApprox_univ]
      exact ⟨Set.subset_univ _, Set.subset_univ _⟩
  bot_le p := by
    induction p using RoughQuotient.ind with | h A =>
      rw [mk_le_mk_iff, lowerApprox_empty, upperApprox_empty]
      exact ⟨Set.empty_subset _, Set.empty_subset _⟩

/-- Default inhabitant `⊥` of `RoughQuotient R`. -/
instance instInhabited : Inhabited (RoughQuotient R) := ⟨⊥⟩

@[simp, grind =]
theorem mk_sup_mk (A B : Set Ob) :
    mk R A ⊔ mk R B = mk R (monteiroUnion R A B) := rfl

@[simp, grind =]
theorem mk_inf_mk (A B : Set Ob) :
    mk R A ⊓ mk R B = mk R (monteiroInter R A B) := rfl

theorem top_eq_mk : (⊤ : RoughQuotient R) = mk R Set.univ := rfl

theorem bot_eq_mk : (⊥ : RoughQuotient R) = mk R ∅ := rfl

/-- **Monteiro quotient Łukasiewicz algebra**: `(P(Ob) / ≡, ∩̇, ⊎, ∼, ∇, |∅|, |Ob|)` is a
three-valued Łukasiewicz algebra. -/
instance instThreeValuedLukasiewiczAlgebra : ThreeValuedLukasiewiczAlgebra (RoughQuotient R) where
  inv := map R compl fun _ _ h ↦ monteiroRel_compl h
  inv_antitone p q := by
    induction p using RoughQuotient.ind with | h A =>
    induction q using RoughQuotient.ind with | h B =>
    intro h
    change mk R Bᶜ ≤ mk R Aᶜ
    rw [mk_le_mk_iff, lowerApprox_compl, lowerApprox_compl, upperApprox_compl, upperApprox_compl]
    exact ⟨Set.compl_subset_compl.mpr h.2, Set.compl_subset_compl.mpr h.1⟩
  inv_inv p := by
    induction p using RoughQuotient.ind with | h A =>
    change mk R Aᶜᶜ = mk R A
    rw [compl_compl]
  nabla := map R (upperApprox R) fun _ _ h ↦ monteiroRel_upperApprox h
  inv_sup_nabla p := by
    induction p using RoughQuotient.ind with | h A =>
    apply sound
    rw [monteiroRel_iff, lowerApprox_monteiroUnion, upperApprox_monteiroUnion,
      lowerApprox_compl, lowerApprox_upperApprox, lowerApprox_univ, upperApprox_compl,
      upperApprox_idem, upperApprox_univ, Set.compl_union_self]
    refine ⟨rfl, Set.eq_univ_of_forall fun x ↦ ?_⟩
    by_cases hx : x ∈ lowerApprox R A
    · exact Or.inr ((lowerApprox_subset A).trans (subset_upperApprox A) hx)
    · exact Or.inl hx
  inf_inv_eq_inv_inf_nabla p := by
    induction p using RoughQuotient.ind with | h A =>
    apply sound
    rw [monteiroRel_iff, lowerApprox_monteiroInter, lowerApprox_monteiroInter,
      lowerApprox_compl, lowerApprox_upperApprox, upperApprox_monteiroInter,
      upperApprox_monteiroInter, upperApprox_compl, upperApprox_idem, Set.compl_inter_self]
    refine ⟨Set.eq_empty_of_forall_notMem fun x ⟨hx1, hx2⟩ ↦
      hx2 ((lowerApprox_subset A).trans (subset_upperApprox A) hx1),
      Set.inter_comm _ _⟩
  nabla_inf p q := by
    induction p using RoughQuotient.ind with | h A =>
    induction q using RoughQuotient.ind with | h B =>
    apply sound
    rw [monteiroRel_iff, lowerApprox_upperApprox, upperApprox_idem,
      lowerApprox_monteiroInter, lowerApprox_upperApprox, lowerApprox_upperApprox,
      upperApprox_monteiroInter, upperApprox_monteiroInter, upperApprox_idem, upperApprox_idem]
    exact ⟨rfl, rfl⟩

@[simp, grind =]
theorem inv_mk (A : Set Ob) : InvolutionLattice.inv (mk R A) = mk R Aᶜ := rfl

@[simp, grind =]
theorem nabla_mk (A : Set Ob) :
    ThreeValuedLukasiewiczAlgebra.nabla (mk R A) = mk R (upperApprox R A) := rfl

@[simp, grind =]
theorem delta_mk (A : Set Ob) :
    ThreeValuedLukasiewiczAlgebra.delta (mk R A) = mk R (lowerApprox R A) := by
  rw [ThreeValuedLukasiewiczAlgebra.delta_def, inv_mk, nabla_mk, inv_mk,
    ← lowerApprox_eq_compl_upperApprox_compl]

/-- Specialization of the Monteiro quotient Łukasiewicz algebra to an information system. -/
@[instance_reducible]
def indiscernibilityRoughQuotientAlgebra (S : InformationSystem) :
    ThreeValuedLukasiewiczAlgebra (RoughQuotient (indiscernibilityRel S)) :=
  instThreeValuedLukasiewiczAlgebra

end QuotientAlgebra

end RoughQuotient

/-- Canonical three-valued Łukasiewicz homomorphism `|A| ↦ (L A, M A)` from `RoughQuotient R`
to `RoughSet R`. -/
def roughQuotientToRoughSet {Ob : Type*} (R : SetRel Ob Ob) [R.IsEquiv] :
    LukasiewiczThreeHom (RoughQuotient R) (RoughSet R) where
  toFun q := RoughQuotient.lift (RoughSet.ofSet R)
    (fun _ _ h ↦ RoughSet.ext h.1 h.2) q
  map_sup' p q := by
    induction p using RoughQuotient.ind with | h A =>
    induction q using RoughQuotient.ind with | h B =>
    change RoughSet.ofSet R (monteiroUnion R A B) = RoughSet.ofSet R A ⊔ RoughSet.ofSet R B
    exact (RoughSet.ofSet_sup_ofSet A B).symm
  map_inf' p q := by
    induction p using RoughQuotient.ind with | h A =>
    induction q using RoughQuotient.ind with | h B =>
    change RoughSet.ofSet R (monteiroInter R A B) = RoughSet.ofSet R A ⊓ RoughSet.ofSet R B
    exact (RoughSet.ofSet_inf_ofSet A B).symm
  map_top' := RoughSet.top_eq_ofSet.symm
  map_bot' := RoughSet.bot_eq_ofSet.symm
  map_inv' p := by
    induction p using RoughQuotient.ind with | h A =>
    change RoughSet.ofSet R Aᶜ = InvolutionLattice.inv (RoughSet.ofSet R A)
    exact (RoughSet.inv_ofSet A).symm
  map_nabla' p := by
    induction p using RoughQuotient.ind with | h A =>
    change RoughSet.ofSet R (upperApprox R A) =
      ThreeValuedLukasiewiczAlgebra.nabla (RoughSet.ofSet R A)
    exact (RoughSet.nabla_ofSet A).symm

theorem roughQuotientToRoughSet_mk {Ob : Type*} (R : SetRel Ob Ob) [R.IsEquiv] (A : Set Ob) :
    roughQuotientToRoughSet R (RoughQuotient.mk R A) = RoughSet.ofSet R A := rfl

theorem roughQuotientToRoughSet_bijective {Ob : Type*} (R : SetRel Ob Ob) [R.IsEquiv] :
    Function.Bijective (roughQuotientToRoughSet R) := by
  refine ⟨fun p q ↦ ?_, fun p ↦ ?_⟩
  · induction p using RoughQuotient.ind with | h A =>
    induction q using RoughQuotient.ind with | h B =>
    intro h
    apply RoughQuotient.sound
    exact ⟨congrArg RoughSet.lower h, congrArg RoughSet.upper h⟩
  · obtain ⟨A, hAl, hAu⟩ := p.exists_set
    exact ⟨RoughQuotient.mk R A, RoughSet.ext hAl.symm hAu.symm⟩

/-- Canonical isomorphism `P(Ob)/≡ ≃ RoughSet R` of three-valued Łukasiewicz algebras. -/
noncomputable def roughQuotientEquivRoughSet {Ob : Type*} (R : SetRel Ob Ob) [R.IsEquiv] :
    LukasiewiczThreeEquiv (RoughQuotient R) (RoughSet R) :=
  LukasiewiczThreeEquiv.ofBijective (roughQuotientToRoughSet R)
    (roughQuotientToRoughSet_bijective R)

@[simp]
theorem roughQuotientEquivRoughSet_mk {Ob : Type*} (R : SetRel Ob Ob) [R.IsEquiv] (A : Set Ob) :
    roughQuotientEquivRoughSet R (RoughQuotient.mk R A) = RoughSet.ofSet R A := by
  rw [roughQuotientEquivRoughSet, LukasiewiczThreeEquiv.coe_ofBijective]
  rfl

end MonteiroQuotient

/-! ### Pawlak Rough Membership Function and Proposition 4.1 -/

section RoughMembership

section MembershipDef

variable {Ob : Type*}

/-- Pawlak rough membership function `μ_A : Ob → ℝ` taking value `1` on `L A`, `1/2` on
`M A ∩ (L A)ᶜ`, and `0` on `(M A)ᶜ`. -/
noncomputable def roughMem (R : SetRel Ob Ob) (A : Set Ob) (x : Ob) : ℝ :=
  by
    classical
    exact if x ∈ lowerApprox R A then 1 else if x ∈ upperApprox R A then (1 / 2 : ℝ) else 0

theorem roughMem_def (R : SetRel Ob Ob) (A : Set Ob) (x : Ob) :
    roughMem R A x =
      @ite ℝ (x ∈ lowerApprox R A) (Classical.propDecidable _) 1
        (@ite ℝ (x ∈ upperApprox R A) (Classical.propDecidable _) (1 / 2 : ℝ) 0) :=
  rfl

/-- `μ_A(x) = 1 ↔ x ∈ L A`. -/
theorem roughMem_eq_one_iff {R : SetRel Ob Ob} {A : Set Ob} {x : Ob} :
    roughMem R A x = 1 ↔ x ∈ lowerApprox R A := by
  classical
  simp only [roughMem]
  split_ifs with hL hM
  · exact iff_of_true rfl hL
  · exact iff_of_false (by norm_num) hL
  · exact iff_of_false (by norm_num) hL

/-- `μ_A(x) = 1/2 ↔ x ∈ M A ∩ (L A)ᶜ`. -/
theorem roughMem_eq_half_iff {R : SetRel Ob Ob} {A : Set Ob} {x : Ob} :
    roughMem R A x = (1 / 2 : ℝ) ↔ x ∈ upperApprox R A ∩ (lowerApprox R A)ᶜ := by
  classical
  simp only [roughMem, Set.mem_inter_iff, Set.mem_compl_iff]
  split_ifs with hL hM
  · exact iff_of_false (by norm_num) (fun h ↦ h.2 hL)
  · exact iff_of_true rfl ⟨hM, hL⟩
  · exact iff_of_false (by norm_num) (fun h ↦ hM h.1)

/-- `μ_A(x) = 0 ↔ x ∈ (M A)ᶜ` whenever `R` is reflexive. -/
theorem roughMem_eq_zero_iff {R : SetRel Ob Ob} [R.IsRefl] {A : Set Ob} {x : Ob} :
    roughMem R A x = 0 ↔ x ∈ (upperApprox R A)ᶜ := by
  classical
  simp only [roughMem, Set.mem_compl_iff]
  split_ifs with hL hM
  · exact iff_of_false (by norm_num) fun h ↦
      h ((lowerApprox_subset A).trans (subset_upperApprox A) hL)
  · exact iff_of_false (by norm_num) fun h ↦ h hM
  · exact iff_of_true rfl hM

/-- The rough membership function takes values strictly in `{0, 1/2, 1}`. -/
theorem roughMem_mem_values (R : SetRel Ob Ob) (A : Set Ob) (x : Ob) :
    roughMem R A x = 0 ∨ roughMem R A x = (1 / 2 : ℝ) ∨ roughMem R A x = 1 := by
  classical
  simp only [roughMem]
  split_ifs <;> simp

theorem roughMem_nonneg (R : SetRel Ob Ob) (A : Set Ob) (x : Ob) :
    0 ≤ roughMem R A x := by
  rcases roughMem_mem_values R A x with h | h | h <;> rw [h] <;> norm_num

theorem roughMem_le_one (R : SetRel Ob Ob) (A : Set Ob) (x : Ob) :
    roughMem R A x ≤ 1 := by
  rcases roughMem_mem_values R A x with h | h | h <;> rw [h] <;> norm_num

/-- Two subsets `A, B ⊆ Ob` are Monteiro-equivalent iff they induce the same rough membership
function `μ_A = μ_B`. -/
theorem roughMem_eq_iff_monteiroRel {R : SetRel Ob Ob} [R.IsRefl] {A B : Set Ob} :
    roughMem R A = roughMem R B ↔ monteiroRel R A B := by
  constructor
  · intro h
    rw [monteiroRel_iff]
    constructor
    · ext x
      rw [← roughMem_eq_one_iff (R := R), ← roughMem_eq_one_iff (R := R), h]
    · ext x
      have hnot : (x ∈ (upperApprox R A)ᶜ) ↔ (x ∈ (upperApprox R B)ᶜ) := by
        rw [← roughMem_eq_zero_iff (R := R), ← roughMem_eq_zero_iff (R := R), h]
      simpa only [Set.mem_compl_iff, not_iff_not] using hnot
  · intro h
    ext x
    classical
    simp only [roughMem, h.1, h.2]

/-- Rough membership function factored through Monteiro's quotient `RoughQuotient R`. -/
noncomputable def roughMemQuot {R : SetRel Ob Ob} (q : RoughQuotient R) (x : Ob) : ℝ :=
  Quotient.liftOn q (fun A ↦ roughMem R A x) fun _ _ h ↦ by
    classical
    simp only [roughMem, h.1, h.2]

@[simp]
theorem roughMemQuot_mk (R : SetRel Ob Ob) (A : Set Ob) (x : Ob) :
    roughMemQuot (RoughQuotient.mk R A) x = roughMem R A x := rfl

/-- `roughMemQuot` separates distinct elements of `RoughQuotient R`. -/
theorem roughMemQuot_injective {R : SetRel Ob Ob} [R.IsRefl] :
    Function.Injective (roughMemQuot (R := R)) :=
  RoughQuotient.ind₂ fun _ _ h ↦
    RoughQuotient.sound (roughMem_eq_iff_monteiroRel.mp h)

end MembershipDef

section RoughMemOperations

variable {Ob : Type*} {R : SetRel Ob Ob} [R.IsEquiv]

/-- Exact value characterization of `μ_{A ⊎ B}(x)` at `1`, `1/2`, and `0` in terms of
`max (μ_A x) (μ_B x)`. -/
theorem roughMem_monteiroUnion_cases (A B : Set Ob) (x : Ob) :
    (roughMem R (monteiroUnion R A B) x = 1 ↔
        max (roughMem R A x) (roughMem R B x) = 1) ∧
      (roughMem R (monteiroUnion R A B) x = (1 / 2 : ℝ) ↔
        max (roughMem R A x) (roughMem R B x) = (1 / 2 : ℝ)) ∧
      (roughMem R (monteiroUnion R A B) x = 0 ↔
        max (roughMem R A x) (roughMem R B x) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [roughMem_eq_one_iff, lowerApprox_monteiroUnion, Set.mem_union,
      ← roughMem_eq_one_iff (R := R), ← roughMem_eq_one_iff (R := R)]
    rcases roughMem_mem_values R A x with hA | hA | hA <;>
      rcases roughMem_mem_values R B x with hB | hB | hB <;>
      rw [hA, hB] <;> norm_num
  · rw [roughMem_eq_half_iff, upperApprox_monteiroUnion, lowerApprox_monteiroUnion,
      Set.compl_union, Set.mem_inter_iff, Set.mem_union, Set.mem_inter_iff]
    constructor
    · rintro ⟨hM | hM, hnA, hnB⟩
      · have hAhalf : roughMem R A x = (1 / 2 : ℝ) :=
          roughMem_eq_half_iff.mpr ⟨hM, hnA⟩
        have hBne : roughMem R B x ≠ 1 := by
          intro h1
          exact hnB (roughMem_eq_one_iff.mp h1)
        rcases roughMem_mem_values R B x with hB | hB | hB
        · rw [hAhalf, hB]; norm_num
        · rw [hAhalf, hB]; norm_num
        · exact False.elim (hBne hB)
      · have hBhalf : roughMem R B x = (1 / 2 : ℝ) :=
          roughMem_eq_half_iff.mpr ⟨hM, hnB⟩
        have hAne : roughMem R A x ≠ 1 := by
          intro h1
          exact hnA (roughMem_eq_one_iff.mp h1)
        rcases roughMem_mem_values R A x with hA | hA | hA
        · rw [hA, hBhalf]; norm_num
        · rw [hA, hBhalf]; norm_num
        · exact False.elim (hAne hA)
    · intro hmax
      rcases roughMem_mem_values R A x with hA | hA | hA <;>
        rcases roughMem_mem_values R B x with hB | hB | hB
      · rw [hA, hB] at hmax; norm_num at hmax
      · obtain ⟨hMB, hnLB⟩ := roughMem_eq_half_iff.mp hB
        have hnLA : x ∉ lowerApprox R A := fun h1 ↦ by
          have : roughMem R A x = 1 := roughMem_eq_one_iff.mpr h1
          rw [this] at hA; norm_num at hA
        exact ⟨Or.inr hMB, hnLA, hnLB⟩
      · rw [hA, hB] at hmax; norm_num at hmax
      · obtain ⟨hMA, hnLA⟩ := roughMem_eq_half_iff.mp hA
        have hnLB : x ∉ lowerApprox R B := fun h1 ↦ by
          have : roughMem R B x = 1 := roughMem_eq_one_iff.mpr h1
          rw [this] at hB; norm_num at hB
        exact ⟨Or.inl hMA, hnLA, hnLB⟩
      · obtain ⟨hMA, hnLA⟩ := roughMem_eq_half_iff.mp hA
        obtain ⟨_, hnLB⟩ := roughMem_eq_half_iff.mp hB
        exact ⟨Or.inl hMA, hnLA, hnLB⟩
      · rw [hA, hB] at hmax; norm_num at hmax
      · rw [hA, hB] at hmax; norm_num at hmax
      · rw [hA, hB] at hmax; norm_num at hmax
      · rw [hA, hB] at hmax; norm_num at hmax
  · rw [roughMem_eq_zero_iff, upperApprox_monteiroUnion, Set.compl_union, Set.mem_inter_iff,
      ← roughMem_eq_zero_iff (R := R), ← roughMem_eq_zero_iff (R := R)]
    rcases roughMem_mem_values R A x with hA | hA | hA <;>
      rcases roughMem_mem_values R B x with hB | hB | hB <;>
      rw [hA, hB] <;> norm_num

/-- Rough membership of Monteiro union: `μ_{A ⊎ B}(x) = max (μ_A x) (μ_B x)`. -/
theorem roughMem_monteiroUnion (A B : Set Ob) (x : Ob) :
    roughMem R (monteiroUnion R A B) x = max (roughMem R A x) (roughMem R B x) := by
  have hcases := roughMem_monteiroUnion_cases (R := R) A B x
  rcases roughMem_mem_values R (monteiroUnion R A B) x with h | h | h
  · rw [h, (hcases.2.2.mp h).symm]
  · rw [h, (hcases.2.1.mp h).symm]
  · rw [h, (hcases.1.mp h).symm]

/-- Rough membership of set complement: `μ_{Aᶜ}(x) = 1 - μ_A(x)`. -/
theorem roughMem_compl (A : Set Ob) (x : Ob) :
    roughMem R Aᶜ x = 1 - roughMem R A x := by
  rcases roughMem_mem_values R A x with h | h | h
  · rw [h]
    have hx : x ∈ lowerApprox R Aᶜ := by
      rw [lowerApprox_compl]
      exact roughMem_eq_zero_iff.mp h
    rw [roughMem_eq_one_iff.mpr hx]
    norm_num
  · rw [h]
    obtain ⟨hMA, hnLA⟩ := roughMem_eq_half_iff.mp h
    have hx : x ∈ upperApprox R Aᶜ ∩ (lowerApprox R Aᶜ)ᶜ := by
      rw [upperApprox_compl, lowerApprox_compl]
      exact ⟨hnLA, fun hnotin ↦ hnotin hMA⟩
    rw [roughMem_eq_half_iff.mpr hx]
    norm_num
  · rw [h]
    have hx : x ∈ (upperApprox R Aᶜ)ᶜ := by
      rw [upperApprox_compl, compl_compl]
      exact roughMem_eq_one_iff.mp h
    rw [roughMem_eq_zero_iff.mpr hx]
    norm_num

/-- Rough membership of Monteiro intersection: `μ_{A ∩̇ B}(x) = min (μ_A x) (μ_B x)`. -/
theorem roughMem_monteiroInter (A B : Set Ob) (x : Ob) :
    roughMem R (monteiroInter R A B) x = min (roughMem R A x) (roughMem R B x) := by
  rw [monteiroInter_eq_compl_monteiroUnion_compl, roughMem_compl, roughMem_monteiroUnion,
    roughMem_compl, roughMem_compl]
  rcases roughMem_mem_values R A x with hA | hA | hA <;>
    rcases roughMem_mem_values R B x with hB | hB | hB <;>
    rw [hA, hB] <;> norm_num

/-- Exact value characterization of `μ_{A ∩̇ B}(x)` at `1`, `1/2`, and `0`. -/
theorem roughMem_monteiroInter_cases (A B : Set Ob) (x : Ob) :
    (roughMem R (monteiroInter R A B) x = 1 ↔
        min (roughMem R A x) (roughMem R B x) = 1) ∧
      (roughMem R (monteiroInter R A B) x = (1 / 2 : ℝ) ↔
        min (roughMem R A x) (roughMem R B x) = (1 / 2 : ℝ)) ∧
      (roughMem R (monteiroInter R A B) x = 0 ↔
        min (roughMem R A x) (roughMem R B x) = 0) := by
  rw [roughMem_monteiroInter]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Rough membership of the upper approximation `M A`: `μ_{M A}(x) = 0` if `μ_A(x) = 0`, else `1`.
-/
theorem roughMem_upperApprox (A : Set Ob) (x : Ob) :
    roughMem R (upperApprox R A) x = if roughMem R A x = 0 then 0 else 1 := by
  rcases roughMem_mem_values R A x with h | h | h
  · rw [h]
    split_ifs with h0
    · apply roughMem_eq_zero_iff.mpr
      rw [upperApprox_idem]
      exact roughMem_eq_zero_iff.mp h
    · exact absurd rfl h0
  · rw [h]
    split_ifs with h0
    · norm_num at h0
    · apply roughMem_eq_one_iff.mpr
      rw [lowerApprox_upperApprox]
      exact (roughMem_eq_half_iff.mp h).1
  · rw [h]
    split_ifs with h0
    · norm_num at h0
    · apply roughMem_eq_one_iff.mpr
      rw [lowerApprox_upperApprox]
      exact (lowerApprox_subset A).trans (subset_upperApprox A) (roughMem_eq_one_iff.mp h)

/-- Rough membership of the lower approximation `L A`: `μ_{L A}(x) = 1` if `μ_A(x) = 1`, else `0`.
-/
theorem roughMem_lowerApprox (A : Set Ob) (x : Ob) :
    roughMem R (lowerApprox R A) x = if roughMem R A x = 1 then 1 else 0 := by
  rcases roughMem_mem_values R A x with h | h | h
  · rw [h]
    split_ifs with h1
    · norm_num at h1
    · apply roughMem_eq_zero_iff.mpr
      rw [upperApprox_lowerApprox]
      intro hmem
      exact roughMem_eq_zero_iff.mp h ((lowerApprox_subset A).trans (subset_upperApprox A) hmem)
  · rw [h]
    split_ifs with h1
    · norm_num at h1
    · apply roughMem_eq_zero_iff.mpr
      rw [upperApprox_lowerApprox]
      exact (roughMem_eq_half_iff.mp h).2
  · rw [h]
    split_ifs with h1
    · apply roughMem_eq_one_iff.mpr
      rw [lowerApprox_idem]
      exact roughMem_eq_one_iff.mp h
    · exact absurd rfl h1

end RoughMemOperations

section ThreeValuedChainBridge

variable {Ob : Type*}

/-- Canonical embedding of Pawlak rough membership values `{0, 1/2, 1}` into `KleeneThreeChain`.
-/
noncomputable def roughTruth (R : SetRel Ob Ob) (A : Set Ob) (x : Ob) : KleeneThreeChain := by
  classical
  exact if x ∈ lowerApprox R A then .top else if x ∈ upperApprox R A then .mid else .bot

/-- Canonical embedding of `KleeneThreeChain` (`{⊥, mid, ⊤}`) into `ℝ` (`{0, 1/2, 1}`). -/
noncomputable def kleeneThreeChainToReal : KleeneThreeChain → ℝ
  | .bot => 0
  | .mid => (1 / 2 : ℝ)
  | .top => 1

/-- `kleeneThreeChainToReal` is injective. -/
theorem kleeneThreeChainToReal_injective : Function.Injective kleeneThreeChainToReal := by
  intro a b h
  cases a <;> cases b <;> simp only [kleeneThreeChainToReal] at h <;> first | rfl | norm_num at h

/-- `roughMem R A x` factors through `roughTruth R A x : KleeneThreeChain`. -/
@[simp]
theorem kleeneThreeChainToReal_roughTruth (R : SetRel Ob Ob) (A : Set Ob) (x : Ob) :
    kleeneThreeChainToReal (roughTruth R A x) = roughMem R A x := by
  classical
  simp only [roughTruth, roughMem]
  split_ifs <;> rfl

private lemma kleeneThreeChainToReal_sup (a b : KleeneThreeChain) :
    kleeneThreeChainToReal (a ⊔ b) =
      max (kleeneThreeChainToReal a) (kleeneThreeChainToReal b) := by
  cases a <;> cases b <;>
    · change kleeneThreeChainToReal (KleeneThreeChain.sup _ _) = _
      simp only [KleeneThreeChain.sup_top_left, KleeneThreeChain.sup_top_right,
        KleeneThreeChain.sup_bot_left, KleeneThreeChain.sup_bot_right,
        KleeneThreeChain.sup_mid_mid, kleeneThreeChainToReal]
      norm_num

private lemma kleeneThreeChainToReal_inf (a b : KleeneThreeChain) :
    kleeneThreeChainToReal (a ⊓ b) =
      min (kleeneThreeChainToReal a) (kleeneThreeChainToReal b) := by
  cases a <;> cases b <;>
    · change kleeneThreeChainToReal (KleeneThreeChain.inf _ _) = _
      simp only [KleeneThreeChain.inf_bot_left, KleeneThreeChain.inf_bot_right,
        KleeneThreeChain.inf_top_left, KleeneThreeChain.inf_top_right,
        KleeneThreeChain.inf_mid_mid, kleeneThreeChainToReal]
      norm_num

private lemma kleeneThreeChainToReal_inv (a : KleeneThreeChain) :
    kleeneThreeChainToReal (InvolutionLattice.inv a) = 1 - kleeneThreeChainToReal a := by
  cases a <;>
    · change kleeneThreeChainToReal (KleeneThreeChain.inv _) = _
      simp only [KleeneThreeChain.inv_bot, KleeneThreeChain.inv_mid,
        KleeneThreeChain.inv_top, kleeneThreeChainToReal]
      norm_num

private lemma kleeneThreeChainToReal_nabla (a : KleeneThreeChain) :
    kleeneThreeChainToReal (ThreeValuedLukasiewiczAlgebra.nabla a) =
      if kleeneThreeChainToReal a = 0 then 0 else 1 := by
  cases a <;>
    · change kleeneThreeChainToReal (KleeneThreeChain.nabla _) = _
      simp only [KleeneThreeChain.nabla_bot, KleeneThreeChain.nabla_mid,
        KleeneThreeChain.nabla_top, kleeneThreeChainToReal]
      norm_num

/-- On `KleeneThreeChain`, `roughTruth` transforms `monteiroUnion` to `⊔`. -/
theorem roughTruth_monteiroUnion {R : SetRel Ob Ob} [R.IsEquiv] (A B : Set Ob) (x : Ob) :
    roughTruth R (monteiroUnion R A B) x = roughTruth R A x ⊔ roughTruth R B x := by
  apply kleeneThreeChainToReal_injective
  rw [kleeneThreeChainToReal_roughTruth, roughMem_monteiroUnion, kleeneThreeChainToReal_sup,
    kleeneThreeChainToReal_roughTruth, kleeneThreeChainToReal_roughTruth]

/-- On `KleeneThreeChain`, `roughTruth` transforms `monteiroInter` to `⊓`. -/
theorem roughTruth_monteiroInter {R : SetRel Ob Ob} [R.IsEquiv] (A B : Set Ob) (x : Ob) :
    roughTruth R (monteiroInter R A B) x = roughTruth R A x ⊓ roughTruth R B x := by
  apply kleeneThreeChainToReal_injective
  rw [kleeneThreeChainToReal_roughTruth, roughMem_monteiroInter, kleeneThreeChainToReal_inf,
    kleeneThreeChainToReal_roughTruth, kleeneThreeChainToReal_roughTruth]

/-- On `KleeneThreeChain`, `roughTruth` transforms `compl` to `InvolutionLattice.inv`. -/
theorem roughTruth_compl {R : SetRel Ob Ob} [R.IsEquiv] (A : Set Ob) (x : Ob) :
    roughTruth R Aᶜ x = InvolutionLattice.inv (roughTruth R A x) := by
  apply kleeneThreeChainToReal_injective
  rw [kleeneThreeChainToReal_roughTruth, roughMem_compl, kleeneThreeChainToReal_inv,
    kleeneThreeChainToReal_roughTruth]

/-- On `KleeneThreeChain`, `roughTruth` transforms `upperApprox` to `∇`. -/
theorem roughTruth_upperApprox {R : SetRel Ob Ob} [R.IsEquiv] (A : Set Ob) (x : Ob) :
    roughTruth R (upperApprox R A) x = ThreeValuedLukasiewiczAlgebra.nabla (roughTruth R A x) := by
  apply kleeneThreeChainToReal_injective
  rw [kleeneThreeChainToReal_roughTruth, roughMem_upperApprox, kleeneThreeChainToReal_nabla,
    kleeneThreeChainToReal_roughTruth]

end ThreeValuedChainBridge

end RoughMembership

/-! ### Concrete Witnesses on `sampleInfoSystem` -/

section SampleMembershipWitnesses

local instance instSampleEquiv : (indiscernibilityRel sampleInfoSystem).IsEquiv :=
  instIsEquivIndiscernibilityRel sampleInfoSystem

/-- In `sampleInfoSystem`, `μ_{{0, 2}}(0) = 1/2`. -/
theorem sampleInfoSystem_roughMem_0_02 :
    roughMem (indiscernibilityRel sampleInfoSystem) ({0, 2} : Set (Fin 4)) 0 = (1 / 2 : ℝ) := by
  rw [roughMem_eq_half_iff, sampleInfoSystem_lowerApprox_02, sampleInfoSystem_upperApprox_02]
  refine ⟨Or.inl rfl, ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  decide

private lemma sampleInfoSystem_lowerApprox_13 :
    lowerApprox (indiscernibilityRel sampleInfoSystem) ({1, 3} : Set (Fin 4)) = {3} := by
  ext y
  rw [@mem_lowerApprox_iff sampleInfoSystem.Ob (indiscernibilityRel sampleInfoSystem)
    instSampleEquiv.toSymm ({1, 3} : Set (Fin 4)) y]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  change (∀ z : Fin 4,
      (∀ a : Fin 2, sampleInfoSystem.eval y a = sampleInfoSystem.eval z a) → z = 1 ∨ z = 3) ↔
    y = 3
  fin_cases y <;> decide

private lemma sampleInfoSystem_upperApprox_13 :
    upperApprox (indiscernibilityRel sampleInfoSystem) ({1, 3} : Set (Fin 4)) = {0, 1, 3} := by
  ext y
  simp only [mem_upperApprox_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  change (∃ x : Fin 4, (x = 1 ∨ x = 3) ∧
      ∀ a : Fin 2, sampleInfoSystem.eval x a = sampleInfoSystem.eval y a) ↔
    y = 0 ∨ y = 1 ∨ y = 3
  fin_cases y <;> decide

/-- In `sampleInfoSystem`, `μ_{{1, 3}}(0) = 1/2`. -/
theorem sampleInfoSystem_roughMem_0_13 :
    roughMem (indiscernibilityRel sampleInfoSystem) ({1, 3} : Set (Fin 4)) 0 = (1 / 2 : ℝ) := by
  rw [roughMem_eq_half_iff, sampleInfoSystem_lowerApprox_13, sampleInfoSystem_upperApprox_13]
  refine ⟨Or.inl rfl, ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  decide

/-- In `sampleInfoSystem`, both the Monteiro union and Monteiro intersection of `{0, 2}` and
`{1, 3}` evaluate to rough membership value `1/2` at object `0`. -/
theorem sampleInfoSystem_monteiro_roughMem_0 :
    roughMem (indiscernibilityRel sampleInfoSystem)
        (monteiroUnion (indiscernibilityRel sampleInfoSystem)
          ({0, 2} : Set (Fin 4)) ({1, 3} : Set (Fin 4))) 0 = (1 / 2 : ℝ) ∧
      roughMem (indiscernibilityRel sampleInfoSystem)
        (monteiroInter (indiscernibilityRel sampleInfoSystem)
          ({0, 2} : Set (Fin 4)) ({1, 3} : Set (Fin 4))) 0 = (1 / 2 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [roughMem_monteiroUnion, sampleInfoSystem_roughMem_0_02, sampleInfoSystem_roughMem_0_13,
      max_self]
  · rw [roughMem_monteiroInter, sampleInfoSystem_roughMem_0_02, sampleInfoSystem_roughMem_0_13,
      min_self]

/-- Separation witness: ordinary set union `∪` fails to satisfy `μ_{A ∪ B}(0) = max (μ_A 0) (μ_B 0)`
on `sampleInfoSystem` (`μ_{{0,2} ∪ {1,3}}(0) = 1 ≠ 1/2`). -/
theorem sampleInfoSystem_ordinary_union_fails_roughMem :
    roughMem (indiscernibilityRel sampleInfoSystem)
        (({0, 2} : Set (Fin 4)) ∪ ({1, 3} : Set (Fin 4))) 0 ≠
      max (roughMem (indiscernibilityRel sampleInfoSystem) ({0, 2} : Set (Fin 4)) 0)
        (roughMem (indiscernibilityRel sampleInfoSystem) ({1, 3} : Set (Fin 4)) 0) := by
  have huniv : ({0, 2} : Set (Fin 4)) ∪ ({1, 3} : Set (Fin 4)) = Set.univ := by
    ext x
    fin_cases x <;> simp
  rw [huniv, roughMem_eq_one_iff.mpr (by rw [lowerApprox_univ]; trivial),
    sampleInfoSystem_roughMem_0_02, sampleInfoSystem_roughMem_0_13, max_self]
  norm_num

/-- Separation witness: ordinary set intersection `∩` fails to satisfy
`μ_{A ∩ B}(0) = min (μ_A 0) (μ_B 0)` on `sampleInfoSystem` (`μ_{{0,2} ∩ {1,3}}(0) = 0 ≠ 1/2`). -/
theorem sampleInfoSystem_ordinary_inter_fails_roughMem :
    roughMem (indiscernibilityRel sampleInfoSystem)
        (({0, 2} : Set (Fin 4)) ∩ ({1, 3} : Set (Fin 4))) 0 ≠
      min (roughMem (indiscernibilityRel sampleInfoSystem) ({0, 2} : Set (Fin 4)) 0)
        (roughMem (indiscernibilityRel sampleInfoSystem) ({1, 3} : Set (Fin 4)) 0) := by
  have hempty : ({0, 2} : Set (Fin 4)) ∩ ({1, 3} : Set (Fin 4)) = ∅ := by
    ext x
    fin_cases x <;> simp
  rw [hempty, roughMem_eq_zero_iff.mpr (by rw [upperApprox_empty]; exact Set.notMem_empty 0),
    sampleInfoSystem_roughMem_0_02, sampleInfoSystem_roughMem_0_13, min_self]
  norm_num

end SampleMembershipWitnesses

end Papers.arxiv_1905_09926
