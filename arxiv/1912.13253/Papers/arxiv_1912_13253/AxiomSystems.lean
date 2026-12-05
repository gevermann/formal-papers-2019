module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Proof of Nash-Williams'
   Intersection Conjecture for countable matroids", arXiv:1912.13253v6,
   https://arxiv.org/abs/1912.13253v6 (published in Advances in Mathematics, 2021,
   https://doi.org/10.1016/j.aim.2021.107608). Original paper copyright (c) 2019 Attila Joó,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.InfiniteMatroid.CantorBernstein
public import PaperLib.Combinatorics.InfiniteMatroid.CountableCommonBase

/-!
# Finitary and B-Matroid Independence Axiom Systems and Intended-Domain Separations

This module formalizes the set-system independence axiomatizations, duality properties,
finite-ground axiom reductions, and strictly nearly (co)finitary countable separation witnesses
from Attila Joó, *Proof of Nash-Williams' Intersection Conjecture for countable matroids*
(arXiv:1912.13253v6):

1. **Finitary and B-matroid independence set systems**: `IsFinitaryIndepSystem` (Section 1,
   axioms `(i)–(iv)`) and `IsBMatroidIndepSystem` (Section 1, Higgs–Oxley–BDKPW B-matroid axioms
   `(1)–(4)`), their bijective cryptomorphic correspondence with `Matroid α` and
   `Matroid.Finitary`, and the equivalence between finitary compactness `(iv)` and finiteness of
   all circuits.
2. **Set-system duality and non-closure of finitary matroids**: `dualIndepSystem`, exact
   agreement with Whitney duality `M✶`, closure of `IsBMatroidIndepSystem` under duality,
   double-duality involution, and an explicit countable witness showing that finitary independence
   systems are not closed under `dualIndepSystem`.
3. **Finite-ground redundancy of axiom `(4)` and infinite sharpness**: on finite ground sets,
   axioms `(1)–(3)` already imply `IsBMatroidIndepSystem` and `IsFinitaryIndepSystem` and coincide
   with finite cardinality augmentation; on `ℕ`, the family `{I : Set ℕ | I.Finite}` satisfies
   `(1)–(3)` while violating `(4)`. Domain-authentic `[Nontrivial α]` positive and negative
   witnesses are also provided.
4. **Strictly nearly (co)finitary countable witnesses**: using the binary direct-sum and
   ground-equivalence invariance lemmas of
   `PaperLib.Combinatorics.InfiniteMatroid.Finitarization`, constructs
   `strictNearlyFinitaryMatroid`, its dual `strictNearlyCofinitaryMatroid`, and distinct countable
   pairs inhabiting the strict intended domains of Theorems 1.4 and 1.5.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_1912_13253`:

- `IsFinitaryIndepSystem`, `isFinitaryIndepSystem_def`, `IsBMatroidIndepSystem`,
  `isBMatroidIndepSystem_def`: set-system independence axiomatizations for finitary matroids and
  B-matroids.
- `isBMatroidIndepSystem`, `isBMatroidIndepSystem_iff_exists_matroid`,
  `isBMatroidIndepSystem_iff_existsUnique_matroid`, `isFinitaryIndepSystem`,
  `isFinitaryIndepSystem_indep_iff`, `isFinitaryIndepSystem_iff_exists_matroid`,
  `isFinitaryIndepSystem_iff_existsUnique_matroid`,
  `isFinitaryIndepSystem_iff_isBMatroidIndepSystem`,
  `isFinitaryIndepSystem_indep_iff_forall_isCircuit_finite`: cryptomorphic correspondences and
  finite-circuit characterization.
- `dualIndepSystem`, `dualIndepSystem_def`, `mem_dualIndepSystem_iff`, `dualIndepSystem_indep_eq`,
  `IsBMatroidIndepSystem.dual`, `exists_isFinitaryIndepSystem_not_dual_finitary`: set-system
  duality and failure of dual closure for finitary matroids.
- `isBMatroidIndepSystem_of_finite`, `isFinitaryIndepSystem_of_finite`,
  `isBMatroidIndepSystem_iff_card_augment_of_finite`,
  `not_isBMatroidIndepSystem_finite_subsets_nat`, `exists_axiom123_not_axiom4_nat`: finite
  redundancy and infinite sharpness of axiom `(4)`.
- `strictNearlyFinitaryMatroid`, `strictNearlyCofinitaryMatroid`,
  `instNearlyFinitaryStrictNearlyFinitaryMatroid`, `not_finitary_strictNearlyFinitaryMatroid`,
  `not_nearlyCofinitary_strictNearlyFinitaryMatroid`,
  `instNearlyCofinitaryStrictNearlyCofinitaryMatroid`,
  `not_cofinitary_strictNearlyCofinitaryMatroid`,
  `not_nearlyFinitary_strictNearlyCofinitaryMatroid`,
  `exists_countable_strictNearlyFinitary_pair_intersection_and_indep_base`,
  `exists_countable_strictNearlyCofinitary_pair_intersection_and_indep_base`: strictly nearly
  (co)finitary countable intended-domain witnesses.

## Source correspondence

In arXiv:1912.13253v6 (`main.tex`):
- Section 1, axioms `(i)–(iv)`: `IsFinitaryIndepSystem`, `isFinitaryIndepSystem_def`,
  `isFinitaryIndepSystem`, `isFinitaryIndepSystem_iff_exists_matroid`,
  `isFinitaryIndepSystem_iff_existsUnique_matroid`,
  `isFinitaryIndepSystem_iff_isBMatroidIndepSystem`.
- Section 1, duality discussion: `dualIndepSystem`, `dualIndepSystem_def`,
  `mem_dualIndepSystem_iff`, `dualIndepSystem_indep_eq`, `IsBMatroidIndepSystem.dual`,
  `IsBMatroidIndepSystem.dualIndepSystem_dualIndepSystem`,
  `exists_isFinitaryIndepSystem_not_dual_finitary`.
- Section 1, axioms `(1)–(4)`: `IsBMatroidIndepSystem`, `isBMatroidIndepSystem_def`,
  `isBMatroidIndepSystem`, `isBMatroidIndepSystem_iff_exists_matroid`,
  `isBMatroidIndepSystem_iff_existsUnique_matroid`.
- Section 1, finite-circuit equivalence: `finitary_iff_forall_finite_subset_of_subset_ground`,
  `isFinitaryIndepSystem_indep_iff_forall_isCircuit_finite`.
- Theorems 1.4 and 1.5 (strict intended-domain witnesses): `strictNearlyFinitaryMatroid`,
  `strictNearlyCofinitaryMatroid`,
  `exists_countable_strictNearlyFinitary_pair_intersection_and_indep_base`,
  `exists_countable_strictNearlyCofinitary_pair_intersection_and_indep_base`.
- Section 2 (finite redundancy and infinite sharpness of axiom `(4)`):
  `isBMatroidIndepSystem_of_finite`, `isFinitaryIndepSystem_of_finite`,
  `isBMatroidIndepSystem_iff_card_augment_of_finite`,
  `not_isBMatroidIndepSystem_finite_subsets_nat`, `exists_axiom123_not_axiom4_nat`.
-/

public section

open Set Matroid

namespace Papers.arxiv_1912_13253

/-! ### 1. Set-System Independence Axiomatizations and Cryptomorphic Correspondence -/

section IndepSystems

variable {α : Type*} {E : Set α} {ℐ : Set (Set α)}

/-- Set-system independence axioms `(i)–(iv)` for a finitary matroid on ground set `E`:
every member of `ℐ` is a subset of `E`, `∅ ∈ ℐ`, `ℐ` is downward closed under inclusion, finite
members satisfy `+1`-cardinality augmentation, and any subset `X ⊆ E` whose finite subsets all
belong to `ℐ` belongs to `ℐ`. -/
@[expose] def IsFinitaryIndepSystem (E : Set α) (ℐ : Set (Set α)) : Prop :=
  (∀ I ∈ ℐ, I ⊆ E) ∧
    ∅ ∈ ℐ ∧
    (∀ ⦃I J⦄, J ∈ ℐ → I ⊆ J → I ∈ ℐ) ∧
    (∀ ⦃I J⦄, I ∈ ℐ → J ∈ ℐ → I.Finite → J.Finite → J.ncard = I.ncard + 1 →
      ∃ e ∈ J \ I, insert e I ∈ ℐ) ∧
    (∀ ⦃X⦄, X ⊆ E → (∀ ⦃F⦄, F ⊆ X → F.Finite → F ∈ ℐ) → X ∈ ℐ)

/-- Definitional expansion of `IsFinitaryIndepSystem`. -/
theorem isFinitaryIndepSystem_def :
    IsFinitaryIndepSystem E ℐ ↔
      (∀ I ∈ ℐ, I ⊆ E) ∧
        ∅ ∈ ℐ ∧
        (∀ ⦃I J⦄, J ∈ ℐ → I ⊆ J → I ∈ ℐ) ∧
        (∀ ⦃I J⦄, I ∈ ℐ → J ∈ ℐ → I.Finite → J.Finite → J.ncard = I.ncard + 1 →
          ∃ e ∈ J \ I, insert e I ∈ ℐ) ∧
        (∀ ⦃X⦄, X ⊆ E → (∀ ⦃F⦄, F ⊆ X → F.Finite → F ∈ ℐ) → X ∈ ℐ) :=
  Iff.rfl

/-- General finite cardinality augmentation (`I.ncard < J.ncard`) in a finitary independence
system `(E, ℐ)`. -/
theorem IsFinitaryIndepSystem.augment_lt (h : IsFinitaryIndepSystem E ℐ) ⦃I J : Set α⦄
    (hI : I ∈ ℐ) (hIfin : I.Finite) (hJ : J ∈ ℐ) (hJfin : J.Finite) (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J \ I, insert e I ∈ ℐ := by
  have henc : ((I.ncard + 1 : ℕ) : ℕ∞) ≤ J.encard := by
    rw [← hJfin.cast_ncard_eq]; exact Nat.cast_le.mpr hlt
  obtain ⟨J₀, hJ₀J, hJ₀enc⟩ := exists_subset_encard_eq henc
  have hJ₀fin : J₀.Finite := hJfin.subset hJ₀J
  have hJ₀card : J₀.ncard = I.ncard + 1 :=
    Nat.cast_injective (R := ℕ∞) (hJ₀fin.cast_ncard_eq.trans hJ₀enc)
  obtain ⟨e, heJ₀I, hins⟩ := h.2.2.2.1 hI (h.2.2.1 hJ hJ₀J) hIfin hJ₀fin hJ₀card
  exact ⟨e, ⟨hJ₀J heJ₀I.1, heJ₀I.2⟩, hins⟩

/-- Higgs–Oxley–BDKPW set-system independence axioms `(1)–(4)` for a B-matroid on ground set `E`:
every member of `ℐ` is a subset of `E`, `∅ ∈ ℐ`, `ℐ` is downward closed, any non-maximal member
`I ∈ ℐ` can be augmented from any `⊆`-maximal member `J ∈ ℐ`, and for every `X ⊆ E` every member
`I ∈ ℐ` with `I ⊆ X` extends to a `⊆`-maximal element of `{K ∈ ℐ | K ⊆ X}`. -/
@[expose] def IsBMatroidIndepSystem (E : Set α) (ℐ : Set (Set α)) : Prop :=
  (∀ I ∈ ℐ, I ⊆ E) ∧
    ∅ ∈ ℐ ∧
    (∀ ⦃I J⦄, J ∈ ℐ → I ⊆ J → I ∈ ℐ) ∧
    (∀ ⦃I J⦄, I ∈ ℐ → J ∈ ℐ → Maximal (· ∈ ℐ) J → ¬ Maximal (· ∈ ℐ) I →
      ∃ e ∈ J \ I, insert e I ∈ ℐ) ∧
    (∀ ⦃X⦄, X ⊆ E → ∀ ⦃I⦄, I ∈ ℐ → I ⊆ X → ∃ B, Maximal (fun K ↦ K ∈ ℐ ∧ K ⊆ X) B ∧ I ⊆ B)

/-- Definitional expansion of `IsBMatroidIndepSystem`. -/
theorem isBMatroidIndepSystem_def :
    IsBMatroidIndepSystem E ℐ ↔
      (∀ I ∈ ℐ, I ⊆ E) ∧
        ∅ ∈ ℐ ∧
        (∀ ⦃I J⦄, J ∈ ℐ → I ⊆ J → I ∈ ℐ) ∧
        (∀ ⦃I J⦄, I ∈ ℐ → J ∈ ℐ → Maximal (· ∈ ℐ) J → ¬ Maximal (· ∈ ℐ) I →
          ∃ e ∈ J \ I, insert e I ∈ ℐ) ∧
        (∀ ⦃X⦄, X ⊆ E → ∀ ⦃I⦄, I ∈ ℐ → I ⊆ X → ∃ B, Maximal (fun K ↦ K ∈ ℐ ∧ K ⊆ X) B ∧ I ⊆ B) :=
  Iff.rfl

/-- The canonical `Matroid α` constructed from a B-matroid independence system `(E, ℐ)`. -/
@[expose] def IsBMatroidIndepSystem.toMatroid (h : IsBMatroidIndepSystem E ℐ) : Matroid α :=
  (IndepMatroid.mk E (· ∈ ℐ) h.2.1 h.2.2.1
    (fun _ _ hI hnot hB ↦ h.2.2.2.1 hI hB.prop hB hnot)
    (fun _ hXE _ hI hIX ↦
      let ⟨B, hmax, hIB⟩ := h.2.2.2.2 hXE hI hIX
      ⟨B, hIB, hmax⟩)
    h.1).matroid

/-- Extensional characterization of `IsBMatroidIndepSystem.toMatroid`. -/
theorem IsBMatroidIndepSystem.toMatroid_def (h : IsBMatroidIndepSystem E ℐ) :
    h.toMatroid.E = E ∧ ∀ I, h.toMatroid.Indep I ↔ I ∈ ℐ := ⟨rfl, fun _ ↦ Iff.rfl⟩

/-- The ground set of `h.toMatroid` is `E`. -/
@[simp, grind =]
theorem IsBMatroidIndepSystem.toMatroid_ground (h : IsBMatroidIndepSystem E ℐ) :
    h.toMatroid.E = E := rfl

/-- Membership in `ℐ` characterizes independence in `h.toMatroid`. -/
@[simp, grind =]
theorem IsBMatroidIndepSystem.toMatroid_indep_iff (h : IsBMatroidIndepSystem E ℐ) {I : Set α} :
    h.toMatroid.Indep I ↔ I ∈ ℐ := Iff.rfl

/-- The canonical finitary `Matroid α` constructed from a finitary independence system `(E, ℐ)`. -/
@[expose] def IsFinitaryIndepSystem.toMatroid (h : IsFinitaryIndepSystem E ℐ) : Matroid α :=
  (IndepMatroid.ofFinitaryCardAugment E (· ∈ ℐ) h.2.1 h.2.2.1
    (fun _ _ hI hIfin hJ hJfin hlt ↦
      let ⟨e, ⟨heJ, heI⟩, hins⟩ := IsFinitaryIndepSystem.augment_lt h hI hIfin hJ hJfin hlt
      ⟨e, heJ, heI, hins⟩)
    (fun _ hfin ↦ h.2.2.2.2
      (fun x hx ↦ h.1 _ (hfin {x} (singleton_subset_iff.mpr hx) (finite_singleton x))
        (mem_singleton x))
      (fun _ hFX hFfin ↦ hfin _ hFX hFfin))
    h.1).matroid

/-- Extensional characterization of `IsFinitaryIndepSystem.toMatroid`. -/
theorem IsFinitaryIndepSystem.toMatroid_def (h : IsFinitaryIndepSystem E ℐ) :
    h.toMatroid.E = E ∧ ∀ I, h.toMatroid.Indep I ↔ I ∈ ℐ := ⟨rfl, fun _ ↦ Iff.rfl⟩

/-- The ground set of `h.toMatroid` is `E`. -/
@[simp, grind =]
theorem IsFinitaryIndepSystem.toMatroid_ground (h : IsFinitaryIndepSystem E ℐ) :
    h.toMatroid.E = E := rfl

/-- Membership in `ℐ` characterizes independence in `h.toMatroid`. -/
@[simp, grind =]
theorem IsFinitaryIndepSystem.toMatroid_indep_iff (h : IsFinitaryIndepSystem E ℐ) {I : Set α} :
    h.toMatroid.Indep I ↔ I ∈ ℐ := Iff.rfl

/-- The matroid constructed from a finitary independence system is finitary. -/
scoped instance instFinitaryToMatroid (h : IsFinitaryIndepSystem E ℐ) :
    h.toMatroid.Finitary :=
  ⟨fun _ hfin ↦ h.toMatroid_indep_iff.mpr <|
    h.2.2.2.2
      (fun x hx ↦ h.1 _
        (h.toMatroid_indep_iff.mp (hfin {x} (singleton_subset_iff.mpr hx) (finite_singleton x)))
        (mem_singleton x))
      fun _ hFX hFfin ↦ h.toMatroid_indep_iff.mp (hfin _ hFX hFfin)⟩

/-- Every `M : Matroid α` satisfies the B-matroid independence axioms `(1)–(4)` on
`(M.E, {I | M.Indep I})`. -/
@[simp]
theorem isBMatroidIndepSystem (M : Matroid α) :
    IsBMatroidIndepSystem M.E {I | M.Indep I} := by
  refine ⟨fun _ hI ↦ hI.subset_ground, M.empty_indep, fun _ _ hJ hIJ ↦ hJ.subset hIJ,
    fun _ _ hI _ hJmax hInot ↦ Indep.exists_insert_of_not_maximal M hI hInot hJmax,
    fun X hXE I hI hIX ↦ ?_⟩
  obtain ⟨B, hIB, hmax⟩ := M.existsMaximalSubsetProperty_indep X hXE I hI hIX
  exact ⟨B, hmax, hIB⟩

/-- `(E, ℐ)` satisfies the B-matroid independence axioms `(1)–(4)` if and only if it is the ground
set and independent-set family of some `M : Matroid α`. -/
theorem isBMatroidIndepSystem_iff_exists_matroid :
    IsBMatroidIndepSystem E ℐ ↔ ∃ M : Matroid α, M.E = E ∧ {I | M.Indep I} = ℐ :=
  ⟨fun h ↦ ⟨h.toMatroid, rfl, Set.ext fun _ ↦ h.toMatroid_indep_iff⟩,
    fun ⟨M, hE, hℐ⟩ ↦ hE ▸ hℐ ▸ isBMatroidIndepSystem M⟩

/-- `(E, ℐ)` satisfies the B-matroid independence axioms `(1)–(4)` if and only if there exists a
unique `M : Matroid α` with ground set `E` and independent-set family `ℐ`. -/
theorem isBMatroidIndepSystem_iff_existsUnique_matroid :
    IsBMatroidIndepSystem E ℐ ↔ ∃! M : Matroid α, M.E = E ∧ {I | M.Indep I} = ℐ := by
  refine ⟨fun h ↦ ⟨h.toMatroid, ⟨rfl, Set.ext fun _ ↦ h.toMatroid_indep_iff⟩,
    fun M ⟨hME, hMℐ⟩ ↦ ext_indep hME fun I _ ↦ (Set.ext_iff.mp hMℐ I).trans
      h.toMatroid_indep_iff.symm⟩,
    fun hex ↦ isBMatroidIndepSystem_iff_exists_matroid.mpr hex.exists⟩

/-- Every finitary matroid `M : Matroid α` satisfies the finitary independence axioms `(i)–(iv)` on
`(M.E, {I | M.Indep I})`. -/
theorem isFinitaryIndepSystem (M : Matroid α) [M.Finitary] :
    IsFinitaryIndepSystem M.E {I | M.Indep I} := by
  refine ⟨fun _ hI ↦ hI.subset_ground, M.empty_indep, fun _ _ hJ hIJ ↦ hJ.subset hIJ,
    fun I J hI hJ hIfin hJfin hcard ↦ hI.augment hJ ?_,
    fun X _ hfin ↦ indep_of_forall_finite_subset_indep X fun F hFX hFfin ↦ hfin hFX hFfin⟩
  rw [← hIfin.cast_ncard_eq, ← hJfin.cast_ncard_eq, hcard]
  exact Nat.cast_lt.mpr (Nat.lt_succ_self I.ncard)

/-- A matroid `M` is finitary if and only if every subset `X ⊆ M.E` whose finite subsets are
independent in `M` is itself independent in `M`. -/
theorem finitary_iff_forall_finite_subset_of_subset_ground (M : Matroid α) :
    M.Finitary ↔ ∀ ⦃X⦄, X ⊆ M.E → (∀ ⦃F⦄, F ⊆ X → F.Finite → M.Indep F) → M.Indep X := by
  refine ⟨fun _ _ _ hfin ↦ indep_of_forall_finite_subset_indep _ fun F hFX hFfin ↦ hfin hFX hFfin,
    fun h ↦ ⟨fun X hfin ↦ h (fun x hx ↦ ?_) fun _ hFX hFfin ↦ hfin _ hFX hFfin⟩⟩
  exact (hfin {x} (singleton_subset_iff.mpr hx) (finite_singleton x)).subset_ground
    (mem_singleton x)

/-- For any `M : Matroid α`, `(M.E, {I | M.Indep I})` satisfies the finitary independence axioms
`(i)–(iv)` if and only if `M.Finitary` holds. -/
@[simp, grind =]
theorem isFinitaryIndepSystem_indep_iff (M : Matroid α) :
    IsFinitaryIndepSystem M.E {I | M.Indep I} ↔ M.Finitary :=
  ⟨fun h ↦ (finitary_iff_forall_finite_subset_of_subset_ground M).mpr h.2.2.2.2,
    fun _ ↦ isFinitaryIndepSystem M⟩

/-- Equivalence between the finitary independence axioms `(i)–(iv)` and finiteness of all circuits
of `M : Matroid α`. -/
theorem isFinitaryIndepSystem_indep_iff_forall_isCircuit_finite (M : Matroid α) :
    IsFinitaryIndepSystem M.E {I | M.Indep I} ↔ ∀ C, M.IsCircuit C → C.Finite := by
  rw [isFinitaryIndepSystem_indep_iff, finitary_iff_forall_isCircuit_finite]

/-- `(E, ℐ)` satisfies the finitary independence axioms `(i)–(iv)` if and only if it is the ground
set and independent-set family of some finitary `M : Matroid α`. -/
theorem isFinitaryIndepSystem_iff_exists_matroid :
    IsFinitaryIndepSystem E ℐ ↔
      ∃ M : Matroid α, M.Finitary ∧ M.E = E ∧ {I | M.Indep I} = ℐ :=
  ⟨fun h ↦ ⟨h.toMatroid, inferInstance, rfl, Set.ext fun _ ↦ h.toMatroid_indep_iff⟩,
    fun ⟨M, _, hE, hℐ⟩ ↦ hE ▸ hℐ ▸ isFinitaryIndepSystem M⟩

/-- `(E, ℐ)` satisfies the finitary independence axioms `(i)–(iv)` if and only if there exists a
unique finitary `M : Matroid α` with ground set `E` and independent-set family `ℐ`. -/
theorem isFinitaryIndepSystem_iff_existsUnique_matroid :
    IsFinitaryIndepSystem E ℐ ↔
      ∃! M : Matroid α, M.Finitary ∧ M.E = E ∧ {I | M.Indep I} = ℐ := by
  refine ⟨fun h ↦ ⟨h.toMatroid, ⟨inferInstance, rfl, Set.ext fun _ ↦ h.toMatroid_indep_iff⟩,
    fun M ⟨_, hME, hMℐ⟩ ↦ ext_indep hME fun I _ ↦ (Set.ext_iff.mp hMℐ I).trans
      h.toMatroid_indep_iff.symm⟩,
    fun hex ↦ isFinitaryIndepSystem_iff_exists_matroid.mpr hex.exists⟩

/-- Every finitary independence system `(E, ℐ)` is a B-matroid independence system. -/
theorem IsFinitaryIndepSystem.isBMatroidIndepSystem (h : IsFinitaryIndepSystem E ℐ) :
    IsBMatroidIndepSystem E ℐ :=
  isBMatroidIndepSystem_iff_exists_matroid.mpr
    ⟨h.toMatroid, rfl, Set.ext fun _ ↦ h.toMatroid_indep_iff⟩

/-- `(E, ℐ)` satisfies the finitary axioms `(i)–(iv)` if and only if it satisfies the B-matroid
axioms `(1)–(4)` together with the finitary compactness axiom `(iv)`. -/
theorem isFinitaryIndepSystem_iff_isBMatroidIndepSystem :
    IsFinitaryIndepSystem E ℐ ↔
      IsBMatroidIndepSystem E ℐ ∧
        ∀ ⦃X⦄, X ⊆ E → (∀ ⦃F⦄, F ⊆ X → F.Finite → F ∈ ℐ) → X ∈ ℐ := by
  refine ⟨fun h ↦ ⟨h.isBMatroidIndepSystem, h.2.2.2.2⟩, fun ⟨hB, hcomp⟩ ↦ ?_⟩
  have hfinM : hB.toMatroid.Finitary :=
    (finitary_iff_forall_finite_subset_of_subset_ground hB.toMatroid).mpr fun X hXE hfin ↦
      hB.toMatroid_indep_iff.mpr <| hcomp hXE fun F hFX hFfin ↦
        hB.toMatroid_indep_iff.mp (hfin hFX hFfin)
  exact isFinitaryIndepSystem_iff_exists_matroid.mpr
    ⟨hB.toMatroid, hfinM, rfl, Set.ext fun _ ↦ hB.toMatroid_indep_iff⟩

end IndepSystems

/-! ### 2. Set-System Duality and Non-Closure of Finitary Matroids -/

section DualSystem

variable {α : Type*} {E : Set α} {ℐ : Set (Set α)} {I : Set α}

/-- The dual independence family of `(E, ℐ)`, consisting of all subsets `I ⊆ E` disjoint from some
`⊆`-maximal element of `ℐ`. -/
@[expose] def dualIndepSystem (E : Set α) (ℐ : Set (Set α)) : Set (Set α) :=
  {I | I ⊆ E ∧ ∃ B, Maximal (· ∈ ℐ) B ∧ Disjoint I B}

/-- Definitional expansion of `dualIndepSystem`. -/
theorem dualIndepSystem_def (E : Set α) (ℐ : Set (Set α)) :
    dualIndepSystem E ℐ = {I | I ⊆ E ∧ ∃ B, Maximal (· ∈ ℐ) B ∧ Disjoint I B} := rfl

/-- Membership characterization for `dualIndepSystem`. -/
@[simp, grind =]
theorem mem_dualIndepSystem_iff :
    I ∈ dualIndepSystem E ℐ ↔ I ⊆ E ∧ ∃ B, Maximal (· ∈ ℐ) B ∧ Disjoint I B := Iff.rfl

/-- For any `M : Matroid α`, `dualIndepSystem M.E {I | M.Indep I}` agrees with
`{I | M✶.Indep I}`. -/
@[simp]
theorem dualIndepSystem_indep_eq (M : Matroid α) :
    dualIndepSystem M.E {I | M.Indep I} = {I | M✶.Indep I} := by
  ext I
  simp only [mem_dualIndepSystem_iff, mem_ofPred_eq, dual_indep_iff_exists',
    isBase_iff_maximal_indep]

/-- B-matroid independence systems are closed under taking dual independence systems. -/
theorem IsBMatroidIndepSystem.dual (h : IsBMatroidIndepSystem E ℐ) :
    IsBMatroidIndepSystem E (dualIndepSystem E ℐ) := by
  obtain ⟨M, rfl, rfl⟩ := isBMatroidIndepSystem_iff_exists_matroid.mp h
  rw [dualIndepSystem_indep_eq, ← dual_ground (M := M)]
  exact isBMatroidIndepSystem M✶

/-- Double duality `dualIndepSystem E (dualIndepSystem E ℐ) = ℐ` for B-matroid independence
systems. -/
theorem IsBMatroidIndepSystem.dualIndepSystem_dualIndepSystem (h : IsBMatroidIndepSystem E ℐ) :
    dualIndepSystem E (dualIndepSystem E ℐ) = ℐ := by
  obtain ⟨M, rfl, rfl⟩ := isBMatroidIndepSystem_iff_exists_matroid.mp h
  rw [dualIndepSystem_indep_eq, ← dual_ground (M := M), dualIndepSystem_indep_eq, dual_dual]

/-- Finitary independence systems are not closed under duality: on `ℕ`, the rank-`1` uniform
matroid yields a finitary independence system `(E, ℐ)` whose dual `dualIndepSystem E ℐ` is a
B-matroid independence system that fails `IsFinitaryIndepSystem`. -/
theorem exists_isFinitaryIndepSystem_not_dual_finitary :
    ∃ (E : Set ℕ) (ℐ : Set (Set ℕ)),
      IsFinitaryIndepSystem E ℐ ∧
        IsBMatroidIndepSystem E (dualIndepSystem E ℐ) ∧
        ¬ IsFinitaryIndepSystem E (dualIndepSystem E ℐ) := by
  let M : Matroid ℕ := unifOn univ 1
  refine ⟨M.E, {I | M.Indep I}, isFinitaryIndepSystem M, (isBMatroidIndepSystem M).dual, ?_⟩
  rw [dualIndepSystem_indep_eq, ← dual_ground (M := M), isFinitaryIndepSystem_indep_iff]
  exact not_finitary_dual_unifOn_univ_nat_one

end DualSystem

/-! ### 3. Finite-Ground Redundancy of Axiom `(4)`, Infinite Sharpness, and Non-Vacuity -/

section FiniteRedundancyAndWitnesses

variable {α : Type*} {E : Set α} {ℐ : Set (Set α)}

/-- On a finite ground set `E`, B-matroid axioms `(1)–(3)` already imply `IsFinitaryIndepSystem`
(and hence axiom `(4)` is redundant). -/
theorem isFinitaryIndepSystem_of_finite (hE : E.Finite) (hsub : ∀ I ∈ ℐ, I ⊆ E) (hemp : ∅ ∈ ℐ)
    (hdown : ∀ ⦃I J⦄, J ∈ ℐ → I ⊆ J → I ∈ ℐ)
    (haug : ∀ ⦃I J⦄, I ∈ ℐ → J ∈ ℐ → Maximal (· ∈ ℐ) J → ¬ Maximal (· ∈ ℐ) I →
      ∃ e ∈ J \ I, insert e I ∈ ℐ) :
    IsFinitaryIndepSystem E ℐ := by
  have hbdd : ∃ n : ℕ, ∀ I, I ∈ ℐ → I.encard ≤ n :=
    ⟨E.ncard, fun I hI ↦ hE.cast_ncard_eq ▸ encard_mono (hsub I hI)⟩
  let M : Matroid α :=
    (IndepMatroid.ofBdd E (· ∈ ℐ) hemp hdown
      (fun _ _ hI hnot hB ↦ haug hI hB.prop hB hnot) hsub hbdd).matroid
  exact isFinitaryIndepSystem_iff_exists_matroid.mpr ⟨M, inferInstance, rfl, by ext; rfl⟩

/-- On a finite ground set `E`, B-matroid axioms `(1)–(3)` already imply `IsBMatroidIndepSystem`
without assuming the relative maximal-extension axiom `(4)`. -/
theorem isBMatroidIndepSystem_of_finite (hE : E.Finite) (hsub : ∀ I ∈ ℐ, I ⊆ E) (hemp : ∅ ∈ ℐ)
    (hdown : ∀ ⦃I J⦄, J ∈ ℐ → I ⊆ J → I ∈ ℐ)
    (haug : ∀ ⦃I J⦄, I ∈ ℐ → J ∈ ℐ → Maximal (· ∈ ℐ) J → ¬ Maximal (· ∈ ℐ) I →
      ∃ e ∈ J \ I, insert e I ∈ ℐ) :
    IsBMatroidIndepSystem E ℐ :=
  (isFinitaryIndepSystem_of_finite hE hsub hemp hdown haug).isBMatroidIndepSystem

/-- On a finite ground set `E`, `IsBMatroidIndepSystem E ℐ` and `IsFinitaryIndepSystem E ℐ` are
equivalent. -/
theorem isBMatroidIndepSystem_iff_isFinitaryIndepSystem_of_finite (hE : E.Finite) :
    IsBMatroidIndepSystem E ℐ ↔ IsFinitaryIndepSystem E ℐ :=
  ⟨fun h ↦ isFinitaryIndepSystem_of_finite hE h.1 h.2.1 h.2.2.1 h.2.2.2.1,
    IsFinitaryIndepSystem.isBMatroidIndepSystem⟩

/-- On a finite ground set `E`, the B-matroid axioms `(1)–(4)` are equivalent to the finite
independence axioms `(i)–(iii)` with `+1` cardinality augmentation. -/
theorem isBMatroidIndepSystem_iff_card_augment_of_finite (hE : E.Finite) :
    IsBMatroidIndepSystem E ℐ ↔
      (∀ I ∈ ℐ, I ⊆ E) ∧
        ∅ ∈ ℐ ∧
        (∀ ⦃I J⦄, J ∈ ℐ → I ⊆ J → I ∈ ℐ) ∧
        ∀ ⦃I J⦄, I ∈ ℐ → J ∈ ℐ → J.ncard = I.ncard + 1 → ∃ e ∈ J \ I, insert e I ∈ ℐ := by
  rw [isBMatroidIndepSystem_iff_isFinitaryIndepSystem_of_finite hE]
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1,
    fun I J hI hJ hcard ↦ h.2.2.2.1 hI hJ (hE.subset (h.1 I hI)) (hE.subset (h.1 J hJ)) hcard⟩,
    fun ⟨hsub, hemp, hdown, haug⟩ ↦
      ⟨hsub, hemp, hdown, fun _ _ hI hJ _ _ hcard ↦ haug hI hJ hcard,
        fun X hXE hfin ↦ hfin Subset.rfl (hE.subset hXE)⟩⟩

/-- On the infinite ground set `Set.univ : Set ℕ`, the family `{I : Set ℕ | I.Finite}` satisfies
ground containment and B-matroid axioms `(1)`, `(2)`, and `(3)` (since `{I : Set ℕ | I.Finite}` has
no `⊆`-maximal element), whereas axiom `(4)` fails at `X = Set.univ` and `I = ∅`. -/
theorem not_isBMatroidIndepSystem_finite_subsets_nat :
    let E : Set ℕ := univ
    let ℐ : Set (Set ℕ) := {I : Set ℕ | I.Finite}
    (∀ I ∈ ℐ, I ⊆ E) ∧
      ∅ ∈ ℐ ∧
      (∀ ⦃I J⦄, J ∈ ℐ → I ⊆ J → I ∈ ℐ) ∧
      (∀ ⦃I J⦄, I ∈ ℐ → J ∈ ℐ → Maximal (· ∈ ℐ) J → ¬ Maximal (· ∈ ℐ) I →
        ∃ e ∈ J \ I, insert e I ∈ ℐ) ∧
      ¬ (∀ ⦃X⦄, X ⊆ E → ∀ ⦃I⦄, I ∈ ℐ → I ⊆ X →
        ∃ B, Maximal (fun K ↦ K ∈ ℐ ∧ K ⊆ X) B ∧ I ⊆ B) ∧
      ¬ IsBMatroidIndepSystem E ℐ := by
  intro E ℐ
  have hno_max : ∀ J : Set ℕ, ¬ Maximal (· ∈ ℐ) J := fun J hmax ↦ by
    have hJfin : J.Finite := hmax.prop
    obtain ⟨x, -, hxJ⟩ := (infinite_univ.sdiff hJfin).nonempty
    exact hmax.not_prop_of_ssuperset (ssubset_insert hxJ) (hJfin.insert x)
  have hnot4 : ¬ (∀ ⦃X⦄, X ⊆ E → ∀ ⦃I⦄, I ∈ ℐ → I ⊆ X →
      ∃ B, Maximal (fun K ↦ K ∈ ℐ ∧ K ⊆ X) B ∧ I ⊆ B) := fun h4 ↦ by
    obtain ⟨B, hBmax, -⟩ := h4 Subset.rfl finite_empty (empty_subset E)
    exact hno_max B ⟨hBmax.1.1, fun K hK hBK ↦ hBmax.2 ⟨hK, subset_univ K⟩ hBK⟩
  exact ⟨fun _ _ ↦ subset_univ _, finite_empty, fun _ _ hJ hIJ ↦ hJ.subset hIJ,
    fun _ J _ _ hJmax _ ↦ False.elim (hno_max J hJmax), hnot4, fun hB ↦ hnot4 hB.2.2.2.2⟩

/-- Sharpness of B-matroid axiom `(4)` on infinite ground sets: there exists a pair `(E, ℐ)` on `ℕ`
satisfying `ℐ ⊆ 𝒫(E)` and axioms `(1)–(3)` while violating `IsBMatroidIndepSystem E ℐ`. -/
theorem exists_axiom123_not_axiom4_nat :
    ∃ (E : Set ℕ) (ℐ : Set (Set ℕ)),
      (∀ I ∈ ℐ, I ⊆ E) ∧
        ∅ ∈ ℐ ∧
        (∀ ⦃I J⦄, J ∈ ℐ → I ⊆ J → I ∈ ℐ) ∧
        (∀ ⦃I J⦄, I ∈ ℐ → J ∈ ℐ → Maximal (· ∈ ℐ) J → ¬ Maximal (· ∈ ℐ) I →
          ∃ e ∈ J \ I, insert e I ∈ ℐ) ∧
        ¬ IsBMatroidIndepSystem E ℐ := by
  obtain ⟨hsub, hemp, hdown, haug, -, hnotB⟩ := not_isBMatroidIndepSystem_finite_subsets_nat
  exact ⟨univ, {I : Set ℕ | I.Finite}, hsub, hemp, hdown, haug, hnotB⟩

/-- Positive non-vacuity witness: on any `[Nontrivial α]`, there exists a nontrivial ground set `E`
and a family `ℐ` satisfying `IsFinitaryIndepSystem E ℐ`. -/
theorem exists_isFinitaryIndepSystem_nontrivial [Nontrivial α] :
    ∃ (E : Set α) (ℐ : Set (Set α)), E.Nontrivial ∧ IsFinitaryIndepSystem E ℐ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨{a, b}, {I | (freeOn ({a, b} : Set α)).Indep I},
    ⟨a, mem_insert a {b}, b, mem_insert_of_mem a (mem_singleton b), hab⟩, ?_⟩
  simpa only [freeOn_ground] using isFinitaryIndepSystem (freeOn ({a, b} : Set α))

/-- Positive non-vacuity witness: on any `[Nontrivial α]`, there exists a nontrivial ground set `E`
and a family `ℐ` satisfying `IsBMatroidIndepSystem E ℐ`. -/
theorem exists_isBMatroidIndepSystem_nontrivial [Nontrivial α] :
    ∃ (E : Set α) (ℐ : Set (Set α)), E.Nontrivial ∧ IsBMatroidIndepSystem E ℐ := by
  obtain ⟨E, ℐ, hE, hℐ⟩ := exists_isFinitaryIndepSystem_nontrivial (α := α)
  exact ⟨E, ℐ, hE, hℐ.isBMatroidIndepSystem⟩

/-- Negative non-tautology witness: on any `[Nontrivial α]`, there exists a nontrivial ground set
`E` and a nonempty family `ℐ ⊆ 𝒫(E)` with `∅ ∈ ℐ` that fails `IsBMatroidIndepSystem E ℐ`. -/
theorem exists_not_isBMatroidIndepSystem_nontrivial [Nontrivial α] :
    ∃ (E : Set α) (ℐ : Set (Set α)),
      E.Nontrivial ∧ (∀ I ∈ ℐ, I ⊆ E) ∧ ∅ ∈ ℐ ∧ ¬ IsBMatroidIndepSystem E ℐ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  let ℐ : Set (Set α) := {∅, E}
  refine ⟨E, ℐ, ⟨a, mem_insert a {b}, b, mem_insert_of_mem a (mem_singleton b), hab⟩,
    fun I hI ↦ ?_, mem_insert ∅ {E}, fun hB ↦ ?_⟩
  · rcases hI with rfl | hIE
    · exact empty_subset E
    · exact (mem_singleton_iff.mp hIE).subset
  · have ha : ({a} : Set α) ∈ ℐ := hB.2.2.1
      (mem_insert_of_mem ∅ (mem_singleton E)) (singleton_subset_iff.mpr (mem_insert a {b}))
    rcases ha with ha_emp | ha_E
    · exact singleton_ne_empty a ha_emp
    · have hb : b ∈ ({a} : Set α) := (mem_singleton_iff.mp ha_E).symm ▸
        mem_insert_of_mem a (mem_singleton b)
      exact hab (mem_singleton_iff.mp hb).symm

/-- Negative non-tautology witness: on any `[Nontrivial α]`, there exists a nontrivial ground set
`E` and a nonempty family `ℐ ⊆ 𝒫(E)` with `∅ ∈ ℐ` that fails `IsFinitaryIndepSystem E ℐ`. -/
theorem exists_not_isFinitaryIndepSystem_nontrivial [Nontrivial α] :
    ∃ (E : Set α) (ℐ : Set (Set α)),
      E.Nontrivial ∧ (∀ I ∈ ℐ, I ⊆ E) ∧ ∅ ∈ ℐ ∧ ¬ IsFinitaryIndepSystem E ℐ := by
  obtain ⟨E, ℐ, hE, hsub, hemp, hnotB⟩ := exists_not_isBMatroidIndepSystem_nontrivial (α := α)
  exact ⟨E, ℐ, hE, hsub, hemp, fun hF ↦ hnotB hF.isBMatroidIndepSystem⟩

end FiniteRedundancyAndWitnesses

/-! ### 4. Strictly Nearly (Co)Finitary Countable Intended-Domain Witnesses -/

section StrictNearlyDefinitions

/-- A countable matroid on `ℕ ⊕ (ℕ × ℕ)` that is strictly nearly finitary: it is nearly finitary,
neither finitary nor nearly cofinitary, with ground set `Set.univ`. -/
@[expose] def strictNearlyFinitaryMatroid : Matroid (ℕ ⊕ (ℕ × ℕ)) :=
  ((unifOn (univ : Set ℕ) 1)✶).sum (Matroid.sum' fun _ : ℕ ↦ unifOn (univ : Set ℕ) 1)

/-- Definitional expansion of `strictNearlyFinitaryMatroid`. -/
theorem strictNearlyFinitaryMatroid_def :
    strictNearlyFinitaryMatroid =
      ((unifOn (univ : Set ℕ) 1)✶).sum (Matroid.sum' fun _ : ℕ ↦ unifOn (univ : Set ℕ) 1) := rfl

/-- The ground set of `strictNearlyFinitaryMatroid` is `Set.univ`. -/
@[simp, grind =]
theorem strictNearlyFinitaryMatroid_ground :
    strictNearlyFinitaryMatroid.E = univ := by
  rw [strictNearlyFinitaryMatroid_def, sum_ground, dual_ground, unifOn_ground, sum'_ground_eq]
  ext x
  rcases x with n | ⟨i, j⟩ <;> simp

/-- The ground set of `strictNearlyFinitaryMatroid` is countable. -/
theorem countable_strictNearlyFinitaryMatroid_ground :
    strictNearlyFinitaryMatroid.E.Countable :=
  to_countable _

/-- `strictNearlyFinitaryMatroid` is nearly finitary. -/
scoped instance instNearlyFinitaryStrictNearlyFinitaryMatroid :
    strictNearlyFinitaryMatroid.NearlyFinitary := by
  rw [strictNearlyFinitaryMatroid_def, sum_nearlyFinitary_iff]
  exact ⟨inferInstance, @instNearlyFinitaryOfFinitary _ _ finitary_sum'_unifOn_univ_nat_one⟩

/-- `strictNearlyFinitaryMatroid` is not finitary. -/
theorem not_finitary_strictNearlyFinitaryMatroid :
    ¬ strictNearlyFinitaryMatroid.Finitary := by
  rw [strictNearlyFinitaryMatroid_def, sum_finitary_iff]
  exact fun h ↦ not_finitary_dual_unifOn_univ_nat_one h.1

/-- `strictNearlyFinitaryMatroid` is not nearly cofinitary. -/
theorem not_nearlyCofinitary_strictNearlyFinitaryMatroid :
    ¬ strictNearlyFinitaryMatroid.NearlyCofinitary := by
  rw [strictNearlyFinitaryMatroid_def, sum_nearlyCofinitary_iff]
  exact fun h ↦ not_nearlyCofinitary_sum'_unifOn_univ_nat_one h.2

/-- `strictNearlyFinitaryMatroid` is not cofinitary. -/
theorem not_cofinitary_strictNearlyFinitaryMatroid :
    ¬ strictNearlyFinitaryMatroid.Cofinitary :=
  fun h ↦ not_nearlyCofinitary_strictNearlyFinitaryMatroid (@instNearlyCofinitaryOfCofinitary _ _ h)

/-- The dual of `strictNearlyFinitaryMatroid`: a countable matroid on `ℕ ⊕ (ℕ × ℕ)` that is
strictly nearly cofinitary (nearly cofinitary, yet neither cofinitary nor nearly finitary). -/
@[expose] def strictNearlyCofinitaryMatroid : Matroid (ℕ ⊕ (ℕ × ℕ)) :=
  strictNearlyFinitaryMatroid✶

/-- Definitional expansion of `strictNearlyCofinitaryMatroid`. -/
theorem strictNearlyCofinitaryMatroid_def :
    strictNearlyCofinitaryMatroid = strictNearlyFinitaryMatroid✶ := rfl

/-- The ground set of `strictNearlyCofinitaryMatroid` is `Set.univ`. -/
@[simp, grind =]
theorem strictNearlyCofinitaryMatroid_ground :
    strictNearlyCofinitaryMatroid.E = univ := by
  rw [strictNearlyCofinitaryMatroid_def, dual_ground, strictNearlyFinitaryMatroid_ground]

/-- The ground set of `strictNearlyCofinitaryMatroid` is countable. -/
theorem countable_strictNearlyCofinitaryMatroid_ground :
    strictNearlyCofinitaryMatroid.E.Countable :=
  to_countable _

/-- `strictNearlyCofinitaryMatroid` is nearly cofinitary. -/
scoped instance instNearlyCofinitaryStrictNearlyCofinitaryMatroid :
    strictNearlyCofinitaryMatroid.NearlyCofinitary := by
  rw [strictNearlyCofinitaryMatroid_def]
  infer_instance

/-- `strictNearlyCofinitaryMatroid` is not cofinitary. -/
theorem not_cofinitary_strictNearlyCofinitaryMatroid :
    ¬ strictNearlyCofinitaryMatroid.Cofinitary := by
  rw [strictNearlyCofinitaryMatroid_def, dual_cofinitary_iff]
  exact not_finitary_strictNearlyFinitaryMatroid

/-- `strictNearlyCofinitaryMatroid` is not nearly finitary. -/
theorem not_nearlyFinitary_strictNearlyCofinitaryMatroid :
    ¬ strictNearlyCofinitaryMatroid.NearlyFinitary := by
  rw [strictNearlyCofinitaryMatroid_def, ← nearlyCofinitary_iff]
  exact not_nearlyCofinitary_strictNearlyFinitaryMatroid

/-- `strictNearlyCofinitaryMatroid` is not finitary. -/
theorem not_finitary_strictNearlyCofinitaryMatroid :
    ¬ strictNearlyCofinitaryMatroid.Finitary :=
  fun h ↦ not_nearlyFinitary_strictNearlyCofinitaryMatroid (@instNearlyFinitaryOfFinitary _ _ h)

end StrictNearlyDefinitions

section StrictNearlyWitnesses

private lemma exists_strictNearlyFinitary_pair_common_isBase :
    ∃ M N : Matroid (ℕ ⊕ (ℕ × ℕ)),
      M ≠ N ∧
        M.E = univ ∧
        N.E = univ ∧
        M.NearlyFinitary ∧
        N.NearlyFinitary ∧
        ¬ M.Finitary ∧
        ¬ N.Finitary ∧
        ¬ M.NearlyCofinitary ∧
        ¬ N.NearlyCofinitary ∧
        ∃ B, M.IsBase B ∧ N.IsBase B := by
  classical
  let σ : (ℕ ⊕ (ℕ × ℕ)) ≃ (ℕ ⊕ (ℕ × ℕ)) := Equiv.swap (.inr (0, 0)) (.inr (1, 0))
  let N : Matroid (ℕ ⊕ (ℕ × ℕ)) := strictNearlyFinitaryMatroid.mapEquiv σ
  have hNE : N.E = univ := by
    rw [mapEquiv_ground_eq, strictNearlyFinitaryMatroid_ground]
    ext x
    exact ⟨fun _ ↦ mem_univ x, fun _ ↦ ⟨σ.symm x, mem_univ _, σ.apply_symm_apply x⟩⟩
  have hNF_N : N.NearlyFinitary :=
    (mapEquiv_nearlyFinitary_iff strictNearlyFinitaryMatroid σ).mpr inferInstance
  have hnotF_N : ¬ N.Finitary :=
    (mapEquiv_finitary_iff strictNearlyFinitaryMatroid σ).not.mpr
      not_finitary_strictNearlyFinitaryMatroid
  have hnotNC_N : ¬ N.NearlyCofinitary :=
    (mapEquiv_nearlyCofinitary_iff strictNearlyFinitaryMatroid σ).not.mpr
      not_nearlyCofinitary_strictNearlyFinitaryMatroid
  have hMN_ne : strictNearlyFinitaryMatroid ≠ N := fun hEq ↦ by
    let I₀ : Set (ℕ ⊕ (ℕ × ℕ)) := {.inr (0, 0), .inr (0, 1)}
    have hnotM : ¬ strictNearlyFinitaryMatroid.Indep I₀ := fun hI₀ ↦ by
      rw [strictNearlyFinitaryMatroid_def, sum_indep_iff, sum'_indep_iff] at hI₀
      have h0 := (unifOn_indep_iff.mp (hI₀.2 0)).2
      have hpre : Prod.mk 0 ⁻¹' (Sum.inr ⁻¹' I₀) = ({0, 1} : Set ℕ) := by ext j; simp [I₀]
      rw [hpre, encard_pair (by decide : (0 : ℕ) ≠ 1)] at h0
      have hle : (2 : ℕ) ≤ 1 := Nat.cast_le.mp h0
      omega
    have hN_ind : N.Indep I₀ := by
      rw [mapEquiv_indep_iff, Equiv.symm_swap, strictNearlyFinitaryMatroid_def, sum_indep_iff,
        sum'_indep_iff]
      have himg : σ '' I₀ = {.inr (1, 0), .inr (0, 1)} := by
        ext x
        simp only [I₀, σ, mem_image, mem_insert_iff, mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨y, rfl | rfl, rfl⟩
          · exact Or.inl (Equiv.swap_apply_left _ _)
          · exact Or.inr (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))
        · rintro (rfl | rfl)
          · exact ⟨.inr (0, 0), Or.inl rfl, Equiv.swap_apply_left _ _⟩
          · exact ⟨.inr (0, 1), Or.inr rfl,
              Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)⟩
      rw [himg]
      refine ⟨?_, fun i ↦ unifOn_indep_iff.mpr ⟨subset_univ _, ?_⟩⟩
      · have hemp : Sum.inl ⁻¹' ({Sum.inr (1, 0), Sum.inr (0, 1)} : Set (ℕ ⊕ (ℕ × ℕ))) = ∅ := by
          ext n; simp
        rw [hemp]; exact empty_indep _
      · by_cases hi0 : i = 0
        · subst hi0
          have hp : Prod.mk 0 ⁻¹' (Sum.inr ⁻¹'
              ({Sum.inr (1, 0), Sum.inr (0, 1)} : Set (ℕ ⊕ (ℕ × ℕ)))) = {1} := by ext j; simp
          simp [hp]
        · by_cases hi1 : i = 1
          · subst hi1
            have hp : Prod.mk 1 ⁻¹' (Sum.inr ⁻¹'
                ({Sum.inr (1, 0), Sum.inr (0, 1)} : Set (ℕ ⊕ (ℕ × ℕ)))) = {0} := by ext j; simp
            simp [hp]
          · have hp : Prod.mk i ⁻¹' (Sum.inr ⁻¹'
                ({Sum.inr (1, 0), Sum.inr (0, 1)} : Set (ℕ ⊕ (ℕ × ℕ)))) = ∅ := by
              ext j; simp [hi0, hi1]
            simp [hp]
    exact hnotM (hEq ▸ hN_ind)
  let B : Set (ℕ ⊕ (ℕ × ℕ)) := Sum.inl '' (univ \ {0}) ∪ Sum.inr '' {p : ℕ × ℕ | p.2 = 1}
  have h1le : (1 : ℕ∞) ≤ (univ : Set ℕ).encard := by simp
  have hBM : strictNearlyFinitaryMatroid.IsBase B := by
    rw [strictNearlyFinitaryMatroid_def]
    refine sum_isBase_inl_inr ?_ (sum'_isBase_iff.mpr fun i ↦ ?_)
    · have hB0 : (unifOn (univ : Set ℕ) 1).IsBase {0} :=
        (unifOn_isBase_iff_of_le h1le).mpr ⟨subset_univ _, by simp⟩
      simpa only [unifOn_ground] using hB0.compl_isBase_dual
    · have hp : Prod.mk i ⁻¹' {p : ℕ × ℕ | p.2 = 1} = ({1} : Set ℕ) := by ext j; simp
      rw [hp]
      exact (unifOn_isBase_iff_of_le h1le).mpr ⟨subset_univ _, by simp⟩
  have hBN : N.IsBase B := by
    rw [mapEquiv_isBase_iff, Equiv.symm_swap]
    have hfix : σ '' B = B := by
      ext x
      simp only [mem_image]
      refine ⟨fun ⟨y, hyB, hxy⟩ ↦ ?_, fun hxB ↦ ⟨x, hxB, ?_⟩⟩
      · have hy00 : y ≠ .inr (0, 0) := by rintro rfl; simp [B] at hyB
        have hy10 : y ≠ .inr (1, 0) := by rintro rfl; simp [B] at hyB
        rwa [← hxy, Equiv.swap_apply_of_ne_of_ne hy00 hy10]
      · have hx00 : x ≠ .inr (0, 0) := by rintro rfl; simp [B] at hxB
        have hx10 : x ≠ .inr (1, 0) := by rintro rfl; simp [B] at hxB
        exact Equiv.swap_apply_of_ne_of_ne hx00 hx10
    rwa [hfix]
  exact ⟨strictNearlyFinitaryMatroid, N, hMN_ne, strictNearlyFinitaryMatroid_ground, hNE,
    inferInstance, hNF_N, not_finitary_strictNearlyFinitaryMatroid, hnotF_N,
    not_nearlyCofinitary_strictNearlyFinitaryMatroid, hnotNC_N, B, hBM, hBN⟩

/-- Joint intended-domain witness for countable nearly finitary matroid intersection and the
independent-base wave theorem: there exist two distinct countable matroids `M, N` on
`Set.univ : Set (ℕ ⊕ (ℕ × ℕ))` such that both are nearly finitary, neither is finitary or nearly
cofinitary, `M.HasIntersectionProperty N` holds, `M.HasWaveCondition N` holds, and `N` admits an
`M`-independent base. -/
theorem exists_countable_strictNearlyFinitary_pair_intersection_and_indep_base :
    ∃ M N : Matroid (ℕ ⊕ (ℕ × ℕ)),
      M ≠ N ∧
        M.E = univ ∧
        N.E = univ ∧
        M.E.Countable ∧
        M.NearlyFinitary ∧
        N.NearlyFinitary ∧
        ¬ M.Finitary ∧
        ¬ N.Finitary ∧
        ¬ M.NearlyCofinitary ∧
        ¬ N.NearlyCofinitary ∧
        M.HasIntersectionProperty N ∧
        M.HasWaveCondition N ∧
        ∃ B, N.IsBase B ∧ M.Indep B := by
  obtain ⟨M, N, hne, hME, hNE, hMF, hNF, hnMF, hnNF, hnMC, hnNC, B, hBM, hBN⟩ :=
    exists_strictNearlyFinitary_pair_common_isBase
  have hE : M.E = N.E := hME.trans hNE.symm
  have hcnt : M.E.Countable := to_countable _
  have hint : M.HasIntersectionProperty N :=
    @HasIntersectionProperty.of_countable_nearlyFinitary _ M N hMF hNF hE hcnt
  have hex : ∃ B, N.IsBase B ∧ M.Indep B := ⟨B, hBN, hBM.indep⟩
  have hwave : M.HasWaveCondition N :=
    (@exists_isBase_indep_iff_hasWaveCondition_of_countable_nearlyFinitary _ M N hMF hNF hE
      hcnt).mp hex
  exact ⟨M, N, hne, hME, hNE, hcnt, hMF, hNF, hnMF, hnNF, hnMC, hnNC, hint, hwave, hex⟩

/-- Dual intended-domain witness for countable nearly cofinitary matroid intersection and the
independent-base wave theorem: there exist two distinct countable matroids `M, N` on
`Set.univ : Set (ℕ ⊕ (ℕ × ℕ))` such that both are nearly cofinitary, neither is cofinitary or
nearly finitary, `M.HasIntersectionProperty N` holds, `M.HasWaveCondition N` holds, and `N` admits
an `M`-independent base. -/
theorem exists_countable_strictNearlyCofinitary_pair_intersection_and_indep_base :
    ∃ M N : Matroid (ℕ ⊕ (ℕ × ℕ)),
      M ≠ N ∧
        M.E = univ ∧
        N.E = univ ∧
        M.E.Countable ∧
        M.NearlyCofinitary ∧
        N.NearlyCofinitary ∧
        ¬ M.Cofinitary ∧
        ¬ N.Cofinitary ∧
        ¬ M.NearlyFinitary ∧
        ¬ N.NearlyFinitary ∧
        M.HasIntersectionProperty N ∧
        M.HasWaveCondition N ∧
        ∃ B, N.IsBase B ∧ M.Indep B := by
  obtain ⟨M₀, N₀, hne, hM₀E, hN₀E, hM₀F, hN₀F, hnM₀F, hnN₀F, hnM₀C, hnN₀C, B, hBM₀, hBN₀⟩ :=
    exists_strictNearlyFinitary_pair_common_isBase
  let M : Matroid (ℕ ⊕ (ℕ × ℕ)) := M₀✶
  let N : Matroid (ℕ ⊕ (ℕ × ℕ)) := N₀✶
  have hMC : M.NearlyCofinitary := @instNearlyCofinitaryDual _ M₀ hM₀F
  have hNC : N.NearlyCofinitary := @instNearlyCofinitaryDual _ N₀ hN₀F
  have hME : M.E = univ := by simpa [M] using hM₀E
  have hNE : N.E = univ := by simpa [N] using hN₀E
  have hE : M.E = N.E := hME.trans hNE.symm
  have hcnt : M.E.Countable := to_countable _
  have hint : M.HasIntersectionProperty N :=
    @HasIntersectionProperty.of_countable_nearlyCofinitary _ M N hMC hNC hE hcnt
  have hBM : M.IsBase (univ \ B) := hM₀E ▸ hBM₀.compl_isBase_dual
  have hBN : N.IsBase (univ \ B) := hN₀E ▸ hBN₀.compl_isBase_dual
  have hex : ∃ B', N.IsBase B' ∧ M.Indep B' := ⟨univ \ B, hBN, hBM.indep⟩
  have hwave : M.HasWaveCondition N :=
    (@exists_isBase_indep_iff_hasWaveCondition_of_countable_nearlyCofinitary _ M N hMC hNC hE
      hcnt).mp hex
  refine ⟨M, N, fun hEq ↦ hne (dual_inj.mp hEq), hME, hNE, hcnt, hMC, hNC,
    fun h ↦ hnM₀F (dual_cofinitary_iff.mp h), fun h ↦ hnN₀F (dual_cofinitary_iff.mp h),
    fun h ↦ hnM₀C ⟨h⟩, fun h ↦ hnN₀C ⟨h⟩, hint, hwave, hex⟩

end StrictNearlyWitnesses

end Papers.arxiv_1912_13253
