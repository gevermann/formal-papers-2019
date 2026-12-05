module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Iturrioz, "Rough sets and
   three-valued structures", arXiv:1905.09926, https://arxiv.org/abs/1905.09926v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Topology.Spectral.QuantifierAlgebra
public import PaperLib.Topology.Spectral.CylindricDuality
public import PaperLib.Logic.NonClassical.ModalAlgebra
public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Order.Setoid.Partition

/-!
# Rough Sets and Three-Valued Structures — Section 2: Preliminaries

Formalization of Section 2 (Preliminaries) of Luisa Iturrioz,
*"Rough sets and three-valued structures"*, `arXiv:1905.09926v1` (`2019-05-19`, published in
*Logic at Work*, Chapter 33, Physica-Verlag, 1999, pp. 596–603;
`main.tex`, lines 84–143).

## Main declarations

- **Equivalence classes, partitions, and rough-set approximations**:
  `Papers.arxiv_1905_09926.eqvSetoid`, `Papers.arxiv_1905_09926.eqvClass`,
  `Papers.arxiv_1905_09926.eqvPartition`, `Papers.arxiv_1905_09926.isPartition_eqvPartition`,
  `Papers.arxiv_1905_09926.upperApprox`, `Papers.arxiv_1905_09926.lowerApprox`,
  `Papers.arxiv_1905_09926.upperApprox_eq_sUnion_mem`,
  `Papers.arxiv_1905_09926.upperApprox_eq_iUnion`,
  `Papers.arxiv_1905_09926.upperApprox_eq_sUnion_inter_nonempty`,
  `Papers.arxiv_1905_09926.lowerApprox_eq_sUnion_subset`,
  `Papers.arxiv_1905_09926.upperApprox_eq_diamondRel`,
  `Papers.arxiv_1905_09926.lowerApprox_eq_boxRel`,
  `Papers.arxiv_1905_09926.upperApprox_inter_upperApprox`,
  `Papers.arxiv_1905_09926.lowerApprox_subset_self_subset_upperApprox`,
  `Papers.arxiv_1905_09926.approxMonadicBooleanAlgebra`,
  `Papers.arxiv_1905_09926.approxMonadic_existsOp`,
  `Papers.arxiv_1905_09926.approxMonadic_forallOp`.
- **Halmos monadic Boolean algebra axioms, S5 equivalence, and closed subalgebra**:
  `Papers.arxiv_1905_09926.isMonadicQuantifier_iff_halmos`,
  `Papers.arxiv_1905_09926.MonadicBooleanAlgebra.toS5ModalAlgebra`,
  `Papers.arxiv_1905_09926.monadic_s5_axioms`,
  `Papers.arxiv_1905_09926.monadic_diamond_eq_existsOp`,
  `Papers.arxiv_1905_09926.ModalAlgebra.isMonadicQuantifier_diamond_of_s5`,
  `Papers.arxiv_1905_09926.monadicFixedSubalgebra`,
  `Papers.arxiv_1905_09926.instMonadicBooleanAlgebraMonadicFixedSubalgebra`,
  `Papers.arxiv_1905_09926.monadicFixedSubalgebraHom`,
  `Papers.arxiv_1905_09926.approxClosedSubalgebra`,
  `Papers.arxiv_1905_09926.upperApprox_mem_approxClosedSubalgebra`,
  `Papers.arxiv_1905_09926.lowerApprox_mem_approxClosedSubalgebra`.
- **Pawlak information systems and indiscernibility**:
  `Papers.arxiv_1905_09926.InformationSystem`,
  `Papers.arxiv_1905_09926.InformationSystem.ofSharedVal`,
  `Papers.arxiv_1905_09926.indiscernibilityRel`,
  `Papers.arxiv_1905_09926.instIsEquivIndiscernibilityRel`,
  `Papers.arxiv_1905_09926.indiscernibility_lower_subset_upper`,
  `Papers.arxiv_1905_09926.indiscernibility_approx_mem_closedSubalgebra`,
  `Papers.arxiv_1905_09926.sampleInfoSystem`,
  `Papers.arxiv_1905_09926.sampleInfoSystem_indiscernible_0_1`,
  `Papers.arxiv_1905_09926.sampleInfoSystem_not_indiscernible_0_2`,
  `Papers.arxiv_1905_09926.sampleInfoSystem_lowerApprox_02`,
  `Papers.arxiv_1905_09926.sampleInfoSystem_upperApprox_02`,
  `Papers.arxiv_1905_09926.sampleInfoSystem_strict_inclusions_02`.

## Source correspondence

- `main.tex`, line 90 (equivalence classes $R^*$ and partition of
  $Ob$): `eqvSetoid`, `eqvClass`, `eqvPartition`, `isPartition_eqvPartition`,
  `mem_eqvPartition_iff`.
- `main.tex`, lines 92–103 (upper approximation $M$ on
  $\mathcal{P}(Ob)$, partition/intersection characterizations, $M(\emptyset) = \emptyset$,
  $A \subseteq MA$, and $M(A \cap MB) = MA \cap MB$): `upperApprox`, `upperApprox_eq_sUnion_mem`,
  `upperApprox_eq_iUnion`, `upperApprox_eq_sUnion_inter_nonempty`, `upperApprox_empty`,
  `subset_upperApprox`, `upperApprox_inter_upperApprox`, `approxMonadicBooleanAlgebra`.
- `main.tex`, lines 107–115 (Halmos axioms `(M0)`–`(M2)` and
  equivalence with S5 modal algebras): `isMonadicQuantifier_iff_halmos`,
  `MonadicBooleanAlgebra.toS5ModalAlgebra`, `monadic_s5_axioms`, `monadic_diamond_eq_existsOp`,
  `ModalAlgebra.isMonadicQuantifier_diamond_of_s5`.
- `main.tex`, lines 117–122 (universal quantifier
  $Lx = \neg M \neg x$, lower approximation $LA = \bigcup \{|x| \in R^* : |x| \subseteq A\}$, and
  monadic Boolean subalgebra of closed fixed points $M(B)$):
  `lowerApprox`, `lowerApprox_eq_compl_upperApprox_compl`, `lowerApprox_eq_sUnion_subset`,
  `approxMonadic_forallOp`, `upperApprox_eq_diamondRel`, `lowerApprox_eq_boxRel`,
  `existsOp_eq_self_iff_forallOp_eq_self`, `monadicFixedSubalgebra`,
  `instMonadicBooleanAlgebraMonadicFixedSubalgebra`, `monadicFixedSubalgebraHom`,
  `approxClosedSubalgebra`.
- `main.tex`, lines 126–143 (Pawlak information systems,
  indiscernibility relation $R$, and rough approximation inclusions $LX \subseteq X \subseteq MX$
  in $M(\mathcal{P}(Ob))$):
  `InformationSystem`, `InformationSystem.ofSharedVal`, `indiscernibilityRel`,
  `instIsEquivIndiscernibilityRel`, `indiscernibility_lower_subset_upper`,
  `indiscernibility_approx_mem_closedSubalgebra`, `sampleInfoSystem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1905_09926

open scoped SetRel

/-! ### Equivalence classes, partitions, and relational monadic approximations -/

section EquivalencePartition

variable {Ob : Type*}

/-- The `Setoid` on `Ob` induced by an equivalence relation `R : SetRel Ob Ob`. -/
def eqvSetoid (R : SetRel Ob Ob) [hR : R.IsEquiv] : Setoid Ob :=
  ⟨(· ~[R] ·), hR.equivalence⟩

/-- Equivalence class `|x|` of `x : Ob` under `R : SetRel Ob Ob`. -/
def eqvClass (R : SetRel Ob Ob) (x : Ob) : Set Ob := {y | x ~[R] y}

/-- Definitional expansion of `eqvClass`. -/
lemma eqvClass_def (R : SetRel Ob Ob) (x : Ob) : eqvClass R x = {y | x ~[R] y} := rfl

/-- Membership in `eqvClass R x` means `x ~[R] y`. -/
@[simp, grind =]
lemma mem_eqvClass_iff {R : SetRel Ob Ob} {x y : Ob} : y ∈ eqvClass R x ↔ x ~[R] y := Iff.rfl

/-- Every element belongs to its own equivalence class when `R` is reflexive. -/
lemma self_mem_eqvClass {R : SetRel Ob Ob} [R.IsRefl] (x : Ob) : x ∈ eqvClass R x := R.refl x

/-- Two elements generate the same equivalence class under an equivalence relation `R` iff they are
`R`-related. -/
lemma eqvClass_eq_iff {R : SetRel Ob Ob} [R.IsEquiv] {x y : Ob} :
    eqvClass R x = eqvClass R y ↔ x ~[R] y := by
  refine ⟨fun h ↦ ?_, fun hxy ↦ Set.ext fun z ↦
    ⟨fun hxz ↦ R.trans (R.symm hxy) hxz, fun hyz ↦ R.trans hxy hyz⟩⟩
  have hy : y ∈ eqvClass R x := h ▸ self_mem_eqvClass y
  exact hy

/-- The family `R*` of all equivalence classes of an equivalence relation `R : SetRel Ob Ob`. -/
def eqvPartition (R : SetRel Ob Ob) [R.IsEquiv] : Set (Set Ob) := (eqvSetoid R).classes

/-- Definitional expansion of `eqvPartition`. -/
lemma eqvPartition_def (R : SetRel Ob Ob) [R.IsEquiv] :
    eqvPartition R = (eqvSetoid R).classes := rfl

/-- The family of equivalence classes `eqvPartition R` forms a partition of `Ob`. -/
theorem isPartition_eqvPartition (R : SetRel Ob Ob) [R.IsEquiv] :
    Setoid.IsPartition (eqvPartition R) :=
  Setoid.isPartition_classes (eqvSetoid R)

/-- A subset `C : Set Ob` belongs to `eqvPartition R` iff `C = eqvClass R x` for
some `x : Ob`. -/
@[simp, grind =]
lemma mem_eqvPartition_iff {R : SetRel Ob Ob} [R.IsEquiv] {C : Set Ob} :
    C ∈ eqvPartition R ↔ ∃ x : Ob, C = eqvClass R x := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩⟩
  · subst hx; ext y; exact R.comm
  · subst hx; ext y; exact R.comm

end EquivalencePartition

section Approximations

variable {Ob : Type*}

/-- Upper approximation operator `M A := R.image A` on `Set Ob` induced by `R : SetRel Ob Ob`. -/
def upperApprox (R : SetRel Ob Ob) (A : Set Ob) : Set Ob := R.image A

/-- Definitional expansion of `upperApprox`. -/
lemma upperApprox_def (R : SetRel Ob Ob) (A : Set Ob) : upperApprox R A = R.image A := rfl

/-- Membership in `upperApprox R A` means `∃ x ∈ A, x ~[R] y`. -/
@[simp, grind =]
lemma mem_upperApprox_iff {R : SetRel Ob Ob} {A : Set Ob} {y : Ob} :
    y ∈ upperApprox R A ↔ ∃ x ∈ A, x ~[R] y := SetRel.mem_image

/-- Lower approximation operator `L A := (R.image Aᶜ)ᶜ` on `Set Ob` induced by
`R : SetRel Ob Ob`. -/
def lowerApprox (R : SetRel Ob Ob) (A : Set Ob) : Set Ob := (R.image Aᶜ)ᶜ

/-- Definitional expansion of `lowerApprox`. -/
lemma lowerApprox_def (R : SetRel Ob Ob) (A : Set Ob) : lowerApprox R A = (R.image Aᶜ)ᶜ := rfl

/-- Duality expressing `lowerApprox` via `upperApprox` as
`L A = (M Aᶜ)ᶜ`. -/
lemma lowerApprox_eq_compl_upperApprox_compl (R : SetRel Ob Ob) (A : Set Ob) :
    lowerApprox R A = (upperApprox R Aᶜ)ᶜ := rfl

/-- Membership in `lowerApprox R A` for a symmetric relation `R` means every
`R`-related object belongs to `A` (equivalently `eqvClass R y ⊆ A`). -/
@[simp, grind =]
lemma mem_lowerApprox_iff {R : SetRel Ob Ob} [R.IsSymm] {A : Set Ob} {y : Ob} :
    y ∈ lowerApprox R A ↔ ∀ z, y ~[R] z → z ∈ A := by
  simp only [lowerApprox_def, Set.mem_compl_iff, SetRel.mem_image, not_exists, not_and]
  exact ⟨fun h z hyz ↦ Classical.not_not.mp fun hz ↦ h z hz (R.symm hyz),
    fun h z hz hzy ↦ hz (h z (R.symm hzy))⟩

/-- Equivalence-class subset form of membership in `lowerApprox R A`. -/
lemma mem_lowerApprox_iff_eqvClass_subset {R : SetRel Ob Ob} [R.IsSymm] {A : Set Ob} {y : Ob} :
    y ∈ lowerApprox R A ↔ eqvClass R y ⊆ A := mem_lowerApprox_iff

/-- Partition union characterization `M A = ⋃₀ {C ∈ eqvPartition R | ∃ x ∈ A, C = eqvClass R x}`. -/
theorem upperApprox_eq_sUnion_mem {R : SetRel Ob Ob} [R.IsEquiv] (A : Set Ob) :
    upperApprox R A = ⋃₀ {C ∈ eqvPartition R | ∃ x ∈ A, C = eqvClass R x} := by
  ext y
  simp only [mem_upperApprox_iff, Set.mem_sUnion, mem_eqvPartition_iff]
  refine ⟨fun ⟨x, hxA, hxy⟩ ↦ ⟨eqvClass R x, ⟨⟨x, rfl⟩, x, hxA, rfl⟩, hxy⟩, ?_⟩
  rintro ⟨_, ⟨_, x, hxA, rfl⟩, hxy⟩
  exact ⟨x, hxA, hxy⟩

/-- Indexed union characterization `M A = ⋃ x ∈ A, eqvClass R x`. -/
theorem upperApprox_eq_iUnion (R : SetRel Ob Ob) (A : Set Ob) :
    upperApprox R A = ⋃ x ∈ A, eqvClass R x := by
  ext y; simp

/-- Nonempty-intersection partition union characterization
`M A = ⋃₀ {C ∈ eqvPartition R | (C ∩ A).Nonempty}`. -/
theorem upperApprox_eq_sUnion_inter_nonempty {R : SetRel Ob Ob} [R.IsEquiv] (A : Set Ob) :
    upperApprox R A = ⋃₀ {C ∈ eqvPartition R | (C ∩ A).Nonempty} := by
  ext y
  simp only [mem_upperApprox_iff, Set.mem_sUnion, mem_eqvPartition_iff]
  refine ⟨fun ⟨x, hxA, hxy⟩ ↦ ⟨eqvClass R x, ⟨⟨x, rfl⟩, ⟨x, R.refl x, hxA⟩⟩, hxy⟩, ?_⟩
  rintro ⟨_, ⟨⟨z, rfl⟩, ⟨x, hzx, hxA⟩⟩, hzy⟩
  exact ⟨x, hxA, R.trans (R.symm hzx) hzy⟩

/-- Partition union characterization of the lower approximation
`L A = ⋃₀ {C ∈ eqvPartition R | C ⊆ A}`. -/
theorem lowerApprox_eq_sUnion_subset {R : SetRel Ob Ob} [R.IsEquiv] (A : Set Ob) :
    lowerApprox R A = ⋃₀ {C ∈ eqvPartition R | C ⊆ A} := by
  ext y
  simp only [mem_lowerApprox_iff, Set.mem_sUnion, mem_eqvPartition_iff]
  refine ⟨fun hy ↦ ⟨eqvClass R y, ⟨⟨y, rfl⟩, hy⟩, R.refl y⟩, ?_⟩
  rintro ⟨_, ⟨⟨x, rfl⟩, hsub⟩, hxy⟩ z hyz
  exact hsub (R.trans hxy hyz)

/-- Compatibility of `upperApprox` with `KripkeFrame.diamondRel`. -/
theorem upperApprox_eq_diamondRel {R : SetRel Ob Ob} [R.IsSymm] (A : Set Ob) :
    upperApprox R A = KripkeFrame.diamondRel (· ~[R] ·) A := by
  ext y
  simp only [mem_upperApprox_iff, KripkeFrame.mem_diamondRel_iff]
  exact ⟨fun ⟨x, hxA, hxy⟩ ↦ ⟨x, hxA, R.symm hxy⟩, fun ⟨x, hxA, hyx⟩ ↦ ⟨x, hxA, R.symm hyx⟩⟩

/-- Compatibility of `lowerApprox` with `KripkeFrame.boxRel`. -/
theorem lowerApprox_eq_boxRel {R : SetRel Ob Ob} [R.IsSymm] (A : Set Ob) :
    lowerApprox R A = KripkeFrame.boxRel (· ~[R] ·) A := by
  ext y; simp

/-- `M ∅ = ∅` for any relation `R`. -/
@[simp]
theorem upperApprox_empty (R : SetRel Ob Ob) : upperApprox R ∅ = ∅ := SetRel.image_empty_right

/-- Extensiveness `A ⊆ M A` when `R` is reflexive. -/
theorem subset_upperApprox {R : SetRel Ob Ob} [R.IsRefl] (A : Set Ob) : A ⊆ upperApprox R A :=
  R.self_subset_image A

/-- Halmos's quasi-multiplicativity law `M (A ∩ M B) = M A ∩ M B` for symmetric and transitive
relations `R`. -/
theorem upperApprox_inter_upperApprox {R : SetRel Ob Ob} [R.IsSymm] [R.IsTrans] (A B : Set Ob) :
    upperApprox R (A ∩ upperApprox R B) = upperApprox R A ∩ upperApprox R B :=
  SetRel.image_inter_image R A B

/-- Intensiveness `L A ⊆ A` when `R` is reflexive. -/
theorem lowerApprox_subset {R : SetRel Ob Ob} [R.IsRefl] (A : Set Ob) : lowerApprox R A ⊆ A :=
  fun x hx ↦ by
    by_contra hxA
    exact hx ⟨x, hxA, R.refl x⟩

/-- Fundamental rough-set sandwich inclusions `L A ⊆ A ∧ A ⊆ M A` when `R` is reflexive. -/
theorem lowerApprox_subset_self_subset_upperApprox {R : SetRel Ob Ob} [R.IsRefl] (A : Set Ob) :
    lowerApprox R A ⊆ A ∧ A ⊆ upperApprox R A :=
  ⟨lowerApprox_subset A, subset_upperApprox A⟩

/-- Idempotence `M (M A) = M A` when `R` is reflexive and transitive. -/
@[simp]
theorem upperApprox_idem {R : SetRel Ob Ob} [R.IsRefl] [R.IsTrans] (A : Set Ob) :
    upperApprox R (upperApprox R A) = upperApprox R A :=
  SetRel.image_idem R A

/-- Idempotence `L (L A) = L A` when `R` is reflexive and transitive. -/
@[simp]
theorem lowerApprox_idem {R : SetRel Ob Ob} [R.IsRefl] [R.IsTrans] (A : Set Ob) :
    lowerApprox R (lowerApprox R A) = lowerApprox R A := by
  rw [lowerApprox_def, lowerApprox_def, compl_compl, SetRel.image_idem]

/-- `M Set.univ = Set.univ` when `R` is reflexive. -/
@[simp]
theorem upperApprox_univ {R : SetRel Ob Ob} [R.IsRefl] : upperApprox R Set.univ = Set.univ :=
  SetRel.image_univ_of_isRefl R

/-- `L Set.univ = Set.univ` for any relation `R`. -/
@[simp]
theorem lowerApprox_univ (R : SetRel Ob Ob) : lowerApprox R Set.univ = Set.univ := by
  rw [lowerApprox_def, Set.compl_univ, SetRel.image_empty_right, Set.compl_empty]

/-- `L ∅ = ∅` when `R` is reflexive. -/
@[simp]
theorem lowerApprox_empty {R : SetRel Ob Ob} [R.IsRefl] : lowerApprox R ∅ = ∅ := by
  rw [lowerApprox_def, Set.compl_empty, SetRel.image_univ_of_isRefl, Set.compl_univ]

/-- Multiplicativity `L (A ∩ B) = L A ∩ L B` for any relation `R`. -/
@[simp]
theorem lowerApprox_inter (R : SetRel Ob Ob) (A B : Set Ob) :
    lowerApprox R (A ∩ B) = lowerApprox R A ∩ lowerApprox R B := by
  rw [lowerApprox_def, lowerApprox_def, lowerApprox_def, Set.compl_inter, SetRel.image_union,
    Set.compl_union]

/-- Additivity `M (A ∪ B) = M A ∪ M B` for any relation `R`. -/
@[simp]
theorem upperApprox_union (R : SetRel Ob Ob) (A B : Set Ob) :
    upperApprox R (A ∪ B) = upperApprox R A ∪ upperApprox R B :=
  SetRel.image_union R A B

/-- Monotonicity of `upperApprox R`. -/
theorem upperApprox_mono (R : SetRel Ob Ob) : Monotone (upperApprox R) := R.image_mono

/-- Monotonicity of `lowerApprox R`. -/
theorem lowerApprox_mono (R : SetRel Ob Ob) : Monotone (lowerApprox R) :=
  fun _ _ hAB ↦ Set.compl_subset_compl.mpr (R.image_mono (Set.compl_subset_compl.mpr hAB))

/-- Absorption `M (L A) = L A` for an equivalence relation `R`. -/
@[simp]
theorem upperApprox_lowerApprox {R : SetRel Ob Ob} [R.IsRefl] [R.IsSymm] [R.IsTrans] (A : Set Ob) :
    upperApprox R (lowerApprox R A) = lowerApprox R A :=
  SetRel.image_compl_image R Aᶜ

/-- Absorption `L (M A) = M A` for an equivalence relation `R`. -/
@[simp]
theorem lowerApprox_upperApprox {R : SetRel Ob Ob} [R.IsRefl] [R.IsSymm] [R.IsTrans] (A : Set Ob) :
    lowerApprox R (upperApprox R A) = upperApprox R A := by
  rw [lowerApprox_def, upperApprox_def, SetRel.image_compl_image, compl_compl]

/-- The monadic Boolean algebra structure on `Set Ob` induced by an equivalence relation
`R : SetRel Ob Ob`, with existential quantifier `upperApprox R`. -/
@[instance_reducible]
def approxMonadicBooleanAlgebra {Ob : Type*} (R : SetRel Ob Ob) [R.IsEquiv] :
    MonadicBooleanAlgebra (Set Ob) :=
  (SetRel.isMonadicQuantifier_image R).monadicBooleanAlgebra

/-- The existential quantifier of `approxMonadicBooleanAlgebra R` is `upperApprox R`. -/
lemma approxMonadic_existsOp (R : SetRel Ob Ob) [R.IsEquiv] (A : Set Ob) :
    @existsOp (Set Ob) (approxMonadicBooleanAlgebra R) A = upperApprox R A := rfl

/-- The dual universal quantifier of `approxMonadicBooleanAlgebra R` is `lowerApprox R`. -/
lemma approxMonadic_forallOp (R : SetRel Ob Ob) [R.IsEquiv] (A : Set Ob) :
    @forallOp (Set Ob) (approxMonadicBooleanAlgebra R) A = lowerApprox R A := rfl

end Approximations

/-! ### Halmos's monadic Boolean algebra axioms and S5 equivalence -/

section HalmosAndS5

/-- Characterization of `IsMonadicQuantifier` by Halmos's axioms `(M0)`, `(M1)` (`a ⊓ M a = a`),
and `(M2)`. -/
theorem isMonadicQuantifier_iff_halmos {B : Type*} [BooleanAlgebra B] (M : B → B) :
    IsMonadicQuantifier M ↔
      M ⊥ = ⊥ ∧ (∀ a : B, a ⊓ M a = a) ∧ ∀ a b : B, M (a ⊓ M b) = M a ⊓ M b := by
  rw [isMonadicQuantifier_iff]
  simp only [inf_eq_left]

/-- Every `MonadicBooleanAlgebra` carries an S5 `ModalAlgebra` structure with `box := forallOp`,
sharing its underlying `BooleanAlgebra` definitionally. -/
@[instance_reducible]
def MonadicBooleanAlgebra.toS5ModalAlgebra {B : Type*} [MonadicBooleanAlgebra B] :
    ModalAlgebra B where
  box := forallOp
  box_top := forallOp_top
  box_inf := forallOp_inf

/-- Necessity `ModalAlgebra.box` of `MonadicBooleanAlgebra.toS5ModalAlgebra` is `forallOp`. -/
lemma toS5ModalAlgebra_box {B : Type*} [MonadicBooleanAlgebra B] (a : B) :
    @ModalAlgebra.box B MonadicBooleanAlgebra.toS5ModalAlgebra a = forallOp a := rfl

/-- In any `MonadicBooleanAlgebra`, `forallOp` and `existsOp` satisfy the modal S5 axioms
`(T)`, `(4)`, and `(5)`. -/
theorem monadic_s5_axioms {B : Type*} [MonadicBooleanAlgebra B] :
    ∀ a : B, forallOp a ≤ a ∧ forallOp a ≤ forallOp (forallOp a) ∧
      existsOp a ≤ forallOp (existsOp a) :=
  fun a ↦ ⟨forallOp_le a, (forallOp_idem a).ge, (forallOp_existsOp a).ge⟩

/-- Dual possibility `ModalAlgebra.diamond` of `MonadicBooleanAlgebra.toS5ModalAlgebra` coincides
with `existsOp`. -/
theorem monadic_diamond_eq_existsOp {B : Type*} [MonadicBooleanAlgebra B] (a : B) :
    @ModalAlgebra.diamond B MonadicBooleanAlgebra.toS5ModalAlgebra a = existsOp a := by
  let _ : ModalAlgebra B := MonadicBooleanAlgebra.toS5ModalAlgebra
  rw [ModalAlgebra.diamond_def, toS5ModalAlgebra_box, forallOp_def, compl_compl, compl_compl]

/-- Fixed points of `existsOp` coincide with fixed points of `forallOp` in any
`MonadicBooleanAlgebra`. -/
theorem existsOp_eq_self_iff_forallOp_eq_self {B : Type*} [MonadicBooleanAlgebra B] (a : B) :
    existsOp a = a ↔ forallOp a = a :=
  ⟨fun h ↦ by rw [← h, forallOp_existsOp], fun h ↦ by rw [← h, existsOp_forallOp]⟩

/-- The `BooleanSubalgebra` of closed (fixed-point) elements
`M(B) = {x : B | existsOp x = x} = {x : B | forallOp x = x}` of a monadic Boolean algebra `B`. -/
def monadicFixedSubalgebra (B : Type*) [MonadicBooleanAlgebra B] : BooleanSubalgebra B where
  carrier := {x : B | existsOp x = x}
  supClosed' _ hx _ hy := by
    change existsOp (_ ⊔ _) = _ ⊔ _
    rw [existsOp_sup, hx, hy]
  infClosed' a ha b hb := by
    change existsOp (a ⊓ b) = a ⊓ b
    have hb' : existsOp b = b := hb
    rw [← hb', existsOp_inf_existsOp, ha, hb']
  compl_mem' {a} ha := by
    have ha' : existsOp a = a := ha
    change existsOp aᶜ = aᶜ
    rw [← ha', existsOp_compl]
  bot_mem' := existsOp_bot

/-- Carrier of `monadicFixedSubalgebra B` equals `{x : B | existsOp x = x}`. -/
@[simp, grind =]
lemma mem_monadicFixedSubalgebra_iff {B : Type*} [MonadicBooleanAlgebra B] {x : B} :
    x ∈ monadicFixedSubalgebra B ↔ existsOp x = x := Iff.rfl

/-- Membership in `monadicFixedSubalgebra B` is equivalent to `forallOp x = x`. -/
lemma mem_monadicFixedSubalgebra_iff_forallOp {B : Type*} [MonadicBooleanAlgebra B] {x : B} :
    x ∈ monadicFixedSubalgebra B ↔ forallOp x = x :=
  existsOp_eq_self_iff_forallOp_eq_self x

/-- The closed subalgebra `monadicFixedSubalgebra B` is a `MonadicBooleanAlgebra` with
`existsOp = id` (matching its inherited `BooleanAlgebra` structure definitionally). -/
@[instance_reducible]
def instMonadicBooleanAlgebraMonadicFixedSubalgebra (B : Type*) [MonadicBooleanAlgebra B] :
    MonadicBooleanAlgebra (monadicFixedSubalgebra B) where
  existsOp := id
  existsOp_bot := rfl
  le_existsOp _ := le_rfl
  existsOp_inf_existsOp _ _ := rfl

/-- Canonical monadic Boolean algebra embedding `M(B) ↪ B` of the closed fixed-point
subalgebra. -/
def monadicFixedSubalgebraHom (B : Type*) [MonadicBooleanAlgebra B] :
    @MonadicBooleanHom (monadicFixedSubalgebra B) B
      (instMonadicBooleanAlgebraMonadicFixedSubalgebra B) _ :=
  @MonadicBooleanHom.mk (monadicFixedSubalgebra B) B
    (instMonadicBooleanAlgebraMonadicFixedSubalgebra B) _
    (monadicFixedSubalgebra B).subtype fun x ↦ x.2.symm

/-- `monadicFixedSubalgebraHom B` is injective. -/
theorem monadicFixedSubalgebraHom_injective (B : Type*) [MonadicBooleanAlgebra B] :
    Function.Injective (monadicFixedSubalgebraHom B) :=
  fun _ _ h ↦ Subtype.ext h

/-- Converse S5 equivalence: if a `ModalAlgebra` satisfies axioms `(T)`, `(4)`, and `(5)`, then
its possibility operator `ModalAlgebra.diamond` is a Halmos monadic quantifier. -/
theorem ModalAlgebra.isMonadicQuantifier_diamond_of_s5 {B : Type*} [_root_.ModalAlgebra B]
    (hT : ∀ a : B, _root_.ModalAlgebra.box a ≤ a)
    (h4 : ∀ a : B, _root_.ModalAlgebra.box a ≤ _root_.ModalAlgebra.box (_root_.ModalAlgebra.box a))
    (h5 : ∀ a : B, _root_.ModalAlgebra.diamond a ≤
      _root_.ModalAlgebra.box (_root_.ModalAlgebra.diamond a)) :
    IsMonadicQuantifier (_root_.ModalAlgebra.diamond : B → B) := by
  rw [isMonadicQuantifier_iff]
  refine ⟨_root_.ModalAlgebra.diamond_bot, fun a ↦ ?_, fun a b ↦ le_antisymm ?_ ?_⟩
  · rw [_root_.ModalAlgebra.diamond_def, le_compl_iff_le_compl]
    exact hT aᶜ
  · have hdd : _root_.ModalAlgebra.diamond (_root_.ModalAlgebra.diamond b) ≤
        _root_.ModalAlgebra.diamond b := by
      rw [_root_.ModalAlgebra.diamond_def, _root_.ModalAlgebra.compl_diamond,
        _root_.ModalAlgebra.diamond_def, compl_le_compl_iff_le]
      exact h4 bᶜ
    exact le_inf (_root_.ModalAlgebra.diamond_mono inf_le_left)
      ((_root_.ModalAlgebra.diamond_mono inf_le_right).trans hdd)
  · refine (inf_le_inf_left (_root_.ModalAlgebra.diamond a) (h5 b)).trans ?_
    rw [← disjoint_compl_right_iff, disjoint_iff, inf_assoc]
    have hle : _root_.ModalAlgebra.box (_root_.ModalAlgebra.diamond b) ⊓
        (_root_.ModalAlgebra.diamond (a ⊓ _root_.ModalAlgebra.diamond b))ᶜ ≤
        (_root_.ModalAlgebra.diamond a)ᶜ := by
      rw [_root_.ModalAlgebra.compl_diamond, ← _root_.ModalAlgebra.box_inf,
        _root_.ModalAlgebra.compl_diamond]
      refine _root_.ModalAlgebra.box_mono ?_
      rw [compl_inf, inf_sup_left, inf_compl_eq_bot, sup_bot_eq]
      exact inf_le_right
    exact le_bot_iff.mp ((inf_le_inf_left (_root_.ModalAlgebra.diamond a) hle).trans
      (by rw [inf_compl_eq_bot]))

/-- The monadic Boolean subalgebra `M(P(Ob))` of `R`-saturated subsets of `Ob`. -/
def approxClosedSubalgebra {Ob : Type*} (R : SetRel Ob Ob) [R.IsEquiv] :
    BooleanSubalgebra (Set Ob) :=
  @monadicFixedSubalgebra (Set Ob) (approxMonadicBooleanAlgebra R)

/-- Membership in `approxClosedSubalgebra R` holds iff `upperApprox R A = A`. -/
@[simp, grind =]
lemma mem_approxClosedSubalgebra_iff {Ob : Type*} {R : SetRel Ob Ob} [R.IsEquiv] {A : Set Ob} :
    A ∈ approxClosedSubalgebra R ↔ upperApprox R A = A := Iff.rfl

/-- Every upper approximation `upperApprox R X` lies in `approxClosedSubalgebra R`. -/
theorem upperApprox_mem_approxClosedSubalgebra {Ob : Type*} (R : SetRel Ob Ob) [R.IsEquiv]
    (X : Set Ob) : upperApprox R X ∈ approxClosedSubalgebra R :=
  upperApprox_idem X

/-- Every lower approximation `lowerApprox R X` lies in `approxClosedSubalgebra R`. -/
theorem lowerApprox_mem_approxClosedSubalgebra {Ob : Type*} (R : SetRel Ob Ob) [R.IsEquiv]
    (X : Set Ob) : lowerApprox R X ∈ approxClosedSubalgebra R :=
  upperApprox_lowerApprox X

end HalmosAndS5

/-! ### Pawlak Information Systems and Indiscernibility -/

section InformationSystems

universe u v w

/-- A Pawlak information system `(Ob, Att, {Val_a : a ∈ Att}, eval)`, storing objects, attributes,
per-attribute value types, and the evaluation map. -/
structure InformationSystem : Type (max (u + 1) (v + 1) (w + 1)) where
  /-- Universe of objects `Ob`. -/
  Ob : Type u
  /-- Set of attributes `Att`. -/
  Att : Type v
  /-- Value type `Val a` of attribute `a`. -/
  Val : Att → Type w
  /-- Attribute evaluation map assigning to each object `x` and attribute `a` a value in `Val a`. -/
  eval : Ob → (a : Att) → Val a

/-- Construct an `InformationSystem` from a shared value type `Val`, per-attribute value subsets
`valSet : Att → Set Val`, and a function `f : Ob × Att → Val` satisfying `f (x, a) ∈ valSet a`. -/
@[reducible]
def InformationSystem.ofSharedVal {Ob : Type u} {Att : Type v} {Val : Type w}
    (valSet : Att → Set Val) (f : Ob × Att → Val) (hf : ∀ x a, f (x, a) ∈ valSet a) :
    InformationSystem.{u, v, w} where
  Ob := Ob
  Att := Att
  Val a := {v : Val // v ∈ valSet a}
  eval x a := ⟨f (x, a), hf x a⟩

/-- Evaluation of `InformationSystem.ofSharedVal` yields `⟨f (x, a), hf x a⟩`. -/
lemma InformationSystem.ofSharedVal_eval {Ob : Type u} {Att : Type v} {Val : Type w}
    (valSet : Att → Set Val) (f : Ob × Att → Val) (hf : ∀ x a, f (x, a) ∈ valSet a)
    (x : Ob) (a : Att) :
    (InformationSystem.ofSharedVal valSet f hf).eval x a = ⟨f (x, a), hf x a⟩ := rfl

/-- The indiscernibility relation `R` of a Pawlak information system `S`: two objects are related
iff they agree on every attribute. -/
def indiscernibilityRel (S : InformationSystem.{u, v, w}) : SetRel S.Ob S.Ob :=
  {p | ∀ a : S.Att, S.eval p.1 a = S.eval p.2 a}

/-- Definitional expansion of `indiscernibilityRel`. -/
lemma indiscernibilityRel_def (S : InformationSystem.{u, v, w}) :
    indiscernibilityRel S = {p | ∀ a : S.Att, S.eval p.1 a = S.eval p.2 a} := rfl

/-- Membership in `indiscernibilityRel S` holds iff `x` and `y` agree on every
attribute `a : S.Att`. -/
@[simp, grind =]
lemma mem_indiscernibilityRel_iff {S : InformationSystem.{u, v, w}} {x y : S.Ob} :
    x ~[indiscernibilityRel S] y ↔ ∀ a : S.Att, S.eval x a = S.eval y a := Iff.rfl

/-- Characterization of `indiscernibilityRel` for `InformationSystem.ofSharedVal` directly via `f`.
-/
lemma indiscernibilityRel_ofSharedVal_iff {Ob : Type u} {Att : Type v} {Val : Type w}
    (valSet : Att → Set Val) (f : Ob × Att → Val) (hf : ∀ x a, f (x, a) ∈ valSet a)
    {x y : Ob} :
    x ~[indiscernibilityRel (InformationSystem.ofSharedVal valSet f hf)] y ↔
      ∀ a : Att, f (x, a) = f (y, a) :=
  ⟨fun h a ↦ congrArg Subtype.val (h a), fun h a ↦ Subtype.ext (h a)⟩

/-- The indiscernibility relation of any Pawlak information system is an equivalence relation. -/
instance instIsEquivIndiscernibilityRel (S : InformationSystem.{u, v, w}) :
    (indiscernibilityRel S).IsEquiv :=
  SetRel.IsEquiv.of_equivalence
    ⟨fun _ _ ↦ rfl, fun h a ↦ (h a).symm, fun h₁ h₂ a ↦ (h₁ a).trans (h₂ a)⟩

/-- Lower and upper approximations along the indiscernibility relation of an information system
`S` satisfy `L X ⊆ X ⊆ M X` for every subset `X ⊆ S.Ob`. -/
theorem indiscernibility_lower_subset_upper (S : InformationSystem.{u, v, w}) (X : Set S.Ob) :
    lowerApprox (indiscernibilityRel S) X ⊆ X ∧ X ⊆ upperApprox (indiscernibilityRel S) X :=
  lowerApprox_subset_self_subset_upperApprox X

/-- Both `lowerApprox (indiscernibilityRel S) X` and `upperApprox (indiscernibilityRel S) X` belong
to the monadic Boolean subalgebra `approxClosedSubalgebra (indiscernibilityRel S)` of
indiscernibility-closed subsets of `S.Ob`. -/
theorem indiscernibility_approx_mem_closedSubalgebra (S : InformationSystem.{u, v, w})
    (X : Set S.Ob) :
    lowerApprox (indiscernibilityRel S) X ∈ approxClosedSubalgebra (indiscernibilityRel S) ∧
      upperApprox (indiscernibilityRel S) X ∈ approxClosedSubalgebra (indiscernibilityRel S) :=
  ⟨lowerApprox_mem_approxClosedSubalgebra (indiscernibilityRel S) X,
    upperApprox_mem_approxClosedSubalgebra (indiscernibilityRel S) X⟩

/-- Concrete finite non-degenerate Pawlak information system with 4 objects, 2 Boolean attributes,
indiscernible pair `{0, 1}`, and singleton classes `{2}` and `{3}`. -/
@[reducible]
def sampleInfoSystem : InformationSystem.{0, 0, 0} where
  Ob := Fin 4
  Att := Fin 2
  Val _ := Bool
  eval x a :=
    match x.1, a.1 with
    | 0, _ => true
    | 1, _ => true
    | 2, 0 => true
    | _, _ => false

/-- The object universe `sampleInfoSystem.Ob` is nonempty. -/
theorem sampleInfoSystem_nonempty_ob : Nonempty sampleInfoSystem.Ob := ⟨0⟩

/-- The attribute set `sampleInfoSystem.Att` is nonempty. -/
theorem sampleInfoSystem_nonempty_att : Nonempty sampleInfoSystem.Att := ⟨0⟩

/-- The attribute set `sampleInfoSystem.Att` is finite. -/
theorem sampleInfoSystem_finite_att : Finite sampleInfoSystem.Att := inferInstance

/-- Every attribute value set `sampleInfoSystem.Val a` is nonempty. -/
theorem sampleInfoSystem_nonempty_val (a : sampleInfoSystem.Att) :
    Nonempty (sampleInfoSystem.Val a) := ⟨true⟩

/-- Objects `0` and `1` are indiscernible in `sampleInfoSystem`. -/
theorem sampleInfoSystem_indiscernible_0_1 :
    ((0 : Fin 4), (1 : Fin 4)) ∈ indiscernibilityRel sampleInfoSystem := by
  intro a
  fin_cases a <;> rfl

/-- Objects `0` and `2` are not indiscernible in `sampleInfoSystem`. -/
theorem sampleInfoSystem_not_indiscernible_0_2 :
    ((0 : Fin 4), (2 : Fin 4)) ∉ indiscernibilityRel sampleInfoSystem :=
  fun h ↦ Bool.false_ne_true (h 1).symm

/-- Lower approximation of `{0, 2}` in `sampleInfoSystem` equals `{2}`. -/
theorem sampleInfoSystem_lowerApprox_02 :
    lowerApprox (indiscernibilityRel sampleInfoSystem) ({0, 2} : Set (Fin 4)) = {2} := by
  ext y
  rw [@mem_lowerApprox_iff sampleInfoSystem.Ob (indiscernibilityRel sampleInfoSystem)
    (instIsEquivIndiscernibilityRel sampleInfoSystem).toSymm ({0, 2} : Set (Fin 4)) y]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  change (∀ z : Fin 4,
      (∀ a : Fin 2, sampleInfoSystem.eval y a = sampleInfoSystem.eval z a) → z = 0 ∨ z = 2) ↔
    y = 2
  fin_cases y <;> decide

/-- Upper approximation of `{0, 2}` in `sampleInfoSystem` equals `{0, 1, 2}`. -/
theorem sampleInfoSystem_upperApprox_02 :
    upperApprox (indiscernibilityRel sampleInfoSystem) ({0, 2} : Set (Fin 4)) = {0, 1, 2} := by
  ext y
  simp only [mem_upperApprox_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  change (∃ x : Fin 4, (x = 0 ∨ x = 2) ∧
      ∀ a : Fin 2, sampleInfoSystem.eval x a = sampleInfoSystem.eval y a) ↔
    y = 0 ∨ y = 1 ∨ y = 2
  fin_cases y <;> decide

/-- The subset `{0, 2}` in `sampleInfoSystem` exhibits strict rough approximation inclusions
`L {0, 2} ⊂ {0, 2} ⊂ M {0, 2}`. -/
theorem sampleInfoSystem_strict_inclusions_02 :
    lowerApprox (indiscernibilityRel sampleInfoSystem) ({0, 2} : Set (Fin 4)) ⊂
        ({0, 2} : Set (Fin 4)) ∧
      ({0, 2} : Set (Fin 4)) ⊂
        upperApprox (indiscernibilityRel sampleInfoSystem) ({0, 2} : Set (Fin 4)) := by
  rw [sampleInfoSystem_lowerApprox_02, sampleInfoSystem_upperApprox_02]
  refine ⟨⟨fun y hy ↦ Or.inr hy, fun hsub ↦ ?_⟩,
    ⟨fun y hy ↦ by
        rcases hy with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl),
      fun hsub ↦ ?_⟩⟩
  · have h0 : (0 : Fin 4) ∈ ({2} : Set (Fin 4)) := hsub (Or.inl rfl)
    revert h0; decide
  · have h1 : (1 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) := hsub (Or.inr (Or.inl rfl))
    revert h1; decide

end InformationSystems

end Papers.arxiv_1905_09926
