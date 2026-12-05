module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Iturrioz, "Rough sets and
   three-valued structures", arXiv:1905.09926, https://arxiv.org/abs/1905.09926v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1905_09926.Preliminaries
public import PaperLib.Order.Lattice.LukasiewiczAlgebra.Basic

/-!
# Rough Sets and Three-Valued Structures — Section 3 (Part 1): Rough-Set Łukasiewicz Algebras

Formalization of the first half of Section 3 (pp. 598–599) and the footnote identities `(*)` and
`(**)` of Luisa Iturrioz, *"Rough sets and three-valued structures"*, `arXiv:1905.09926v1`
(`2019-05-19`, published in *Logic at Work*, Chapter 33, Physica-Verlag, 1999, pp. 596–603;
`main.tex`, lines 151–203 and 381–385).

## Main declarations

- **Monteiro rough-set operations and footnote identities `(*)`–`(**)`**:
  `Papers.arxiv_1905_09926.monteiroInter`, `Papers.arxiv_1905_09926.monteiroUnion`,
  `Papers.arxiv_1905_09926.monteiroInter_eq_union`,
  `Papers.arxiv_1905_09926.monteiroUnion_eq_inter`,
  `Papers.arxiv_1905_09926.lowerApprox_monteiroInter`,
  `Papers.arxiv_1905_09926.upperApprox_monteiroInter`,
  `Papers.arxiv_1905_09926.lowerApprox_monteiroUnion`,
  `Papers.arxiv_1905_09926.upperApprox_monteiroUnion`,
  `Papers.arxiv_1905_09926.lowerApprox_compl`,
  `Papers.arxiv_1905_09926.upperApprox_compl`,
  `Papers.arxiv_1905_09926.lowerApprox_inter_lowerApprox_eq`,
  `Papers.arxiv_1905_09926.upperApprox_inter_upperApprox_eq`,
  `Papers.arxiv_1905_09926.lowerApprox_union_lowerApprox_eq`,
  `Papers.arxiv_1905_09926.upperApprox_union_upperApprox_eq`.
- **Rough-set carrier `B^*` and Theorem 3.1**:
  `Papers.arxiv_1905_09926.RoughSet`, `Papers.arxiv_1905_09926.RoughSet.ofSet`,
  `Papers.arxiv_1905_09926.RoughSet.instThreeValuedLukasiewiczAlgebra`,
  `Papers.arxiv_1905_09926.RoughSet.ofSet_inf_ofSet`,
  `Papers.arxiv_1905_09926.RoughSet.ofSet_sup_ofSet`,
  `Papers.arxiv_1905_09926.RoughSet.inv_ofSet`,
  `Papers.arxiv_1905_09926.RoughSet.nabla_ofSet`,
  `Papers.arxiv_1905_09926.RoughSet.delta_ofSet`,
  `Papers.arxiv_1905_09926.roughSet_nablaFixedSet_iff`,
  `Papers.arxiv_1905_09926.roughSet_heyting_implication`,
  `Papers.arxiv_1905_09926.roughSet_heyting_adjunction`,
  `Papers.arxiv_1905_09926.roughSet_kleene_regular`,
  `Papers.arxiv_1905_09926.roughSet_stone_identity`,
  `Papers.arxiv_1905_09926.roughSet_dual_stone_identity`,
  `Papers.arxiv_1905_09926.roughSet_doubleStone_determination`.
- **Moisil construction and subalgebra embedding Remark**:
  `Papers.arxiv_1905_09926.MoisilPair`,
  `Papers.arxiv_1905_09926.MoisilPair.instCenteredThreeValuedLukasiewiczAlgebra`,
  `Papers.arxiv_1905_09926.roughSetToMoisil`,
  `Papers.arxiv_1905_09926.roughSetToMoisil_injective`,
  `Papers.arxiv_1905_09926.RoughSet.has_center_iff_no_singleton_class`,
  `Papers.arxiv_1905_09926.sampleInfoSystem_roughSet_no_center`,
  `Papers.arxiv_1905_09926.sampleInfoSystem_roughSet_not_isCompl`,
  `Papers.arxiv_1905_09926.sampleInfoSystem_roughSetToMoisil_not_surjective`,
  `Papers.arxiv_1905_09926.boolUniv_roughSet_has_center`,
  `Papers.arxiv_1905_09926.boolUniv_roughSet_not_isCompl`,
  `Papers.arxiv_1905_09926.boolUniv_roughSetToMoisil_surjective`.

## Source correspondence

- `main.tex`, lines 162–176 and 381–385 (rough sets `B^*` and
  algebraic operations `∧, ∨, ∼, ∇, 0, 1`, plus `(*)` and `(**)`):
  `monteiroInter`, `monteiroUnion`, `monteiroInter_eq_union`, `monteiroUnion_eq_inter`,
  `lowerApprox_monteiroInter`, `upperApprox_monteiroInter`, `lowerApprox_monteiroUnion`,
  `upperApprox_monteiroUnion`, `lowerApprox_compl`, `upperApprox_compl`,
  `lowerApprox_inter_lowerApprox_eq`, `upperApprox_inter_upperApprox_eq`,
  `lowerApprox_union_lowerApprox_eq`, `upperApprox_union_upperApprox_eq`, `RoughSet`,
  `RoughSet.ofSet`, `RoughSet.ofSet_inf_ofSet`, `RoughSet.ofSet_inf_ofSet_approx`,
  `RoughSet.ofSet_sup_ofSet`, `RoughSet.ofSet_sup_ofSet_approx`, `RoughSet.inv_ofSet`,
  `RoughSet.inv_ofSet_approx`, `RoughSet.nabla_ofSet`, `RoughSet.nabla_ofSet_approx`.
- `main.tex`, lines 184–190 (Theorem 3.1):
  `RoughSet.instThreeValuedLukasiewiczAlgebra`, `RoughSet.indiscernibilityRoughSetAlgebra`.
- `main.tex`, line 194 (Remark on the Moisil construction and
  centered subalgebra embedding):
  `MoisilPair`, `MoisilPair.instCenteredThreeValuedLukasiewiczAlgebra`, `roughSetToMoisil`,
  `roughSetToMoisil_injective`, `RoughSet.has_center_iff_no_singleton_class`,
  `sampleInfoSystem_roughSet_no_center`, `sampleInfoSystem_roughSet_not_isCompl`,
  `sampleInfoSystem_roughSetToMoisil_not_surjective`, `boolUniv_roughSet_has_center`,
  `boolUniv_roughSet_not_isCompl`, `boolUniv_roughSetToMoisil_surjective`.
- `main.tex`, lines 156 and 198–202 (invariant elements, Heyting,
  Kleene, Stone, and regular double Stone consequences for rough sets):
  `roughSet_nablaFixedSet_iff`, `roughSet_heyting_implication`, `roughSet_heyting_adjunction`,
  `roughSet_kleene_regular`, `roughSet_stone_identity`, `roughSet_dual_stone_identity`,
  `roughSet_doubleStone_determination`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1905_09926

open Order
open scoped SetRel

/-! ### Monteiro operations `∩̇`, `⊎` and approximation identities -/

section MonteiroSetOps

variable {Ob : Type*}

/-- Monteiro intersection operation `A ∩̇ B := M A ∩ B ∩ (A ∪ M Bᶜ)` on subsets of `Ob`. -/
def monteiroInter (R : SetRel Ob Ob) (A B : Set Ob) : Set Ob :=
  upperApprox R A ∩ B ∩ (A ∪ upperApprox R Bᶜ)

/-- Definitional expansion of `monteiroInter`. -/
lemma monteiroInter_def (R : SetRel Ob Ob) (A B : Set Ob) :
    monteiroInter R A B = upperApprox R A ∩ B ∩ (A ∪ upperApprox R Bᶜ) := rfl

/-- Membership characterization of `monteiroInter R A B`. -/
@[simp, grind =]
lemma mem_monteiroInter_iff {R : SetRel Ob Ob} {A B : Set Ob} {x : Ob} :
    x ∈ monteiroInter R A B ↔
      x ∈ upperApprox R A ∧ x ∈ B ∧ (x ∈ A ∨ x ∈ upperApprox R Bᶜ) :=
  ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨⟨h₁, h₂⟩, h₃⟩⟩

/-- Monteiro union operation `A ⊎ B := L A ∪ B ∪ (A ∩ L Bᶜ)` on subsets of `Ob`. -/
def monteiroUnion (R : SetRel Ob Ob) (A B : Set Ob) : Set Ob :=
  lowerApprox R A ∪ B ∪ (A ∩ lowerApprox R Bᶜ)

/-- Definitional expansion of `monteiroUnion`. -/
lemma monteiroUnion_def (R : SetRel Ob Ob) (A B : Set Ob) :
    monteiroUnion R A B = lowerApprox R A ∪ B ∪ (A ∩ lowerApprox R Bᶜ) := rfl

/-- Membership characterization of `monteiroUnion R A B`. -/
@[simp, grind =]
lemma mem_monteiroUnion_iff {R : SetRel Ob Ob} {A B : Set Ob} {x : Ob} :
    x ∈ monteiroUnion R A B ↔
      x ∈ lowerApprox R A ∨ x ∈ B ∨ (x ∈ A ∧ x ∈ lowerApprox R Bᶜ) := by
  simp only [monteiroUnion_def, Set.mem_union, Set.mem_inter_iff, or_assoc]

/-- Duality between `monteiroUnion` and `monteiroInter`:
`A ⊎ B = (Aᶜ ∩̇ Bᶜ)ᶜ`. -/
theorem monteiroUnion_eq_compl_monteiroInter_compl (R : SetRel Ob Ob) (A B : Set Ob) :
    monteiroUnion R A B = (monteiroInter R Aᶜ Bᶜ)ᶜ := by
  ext x
  simp only [Set.mem_compl_iff, mem_monteiroInter_iff, mem_monteiroUnion_iff,
    lowerApprox_eq_compl_upperApprox_compl, compl_compl]
  tauto

/-- Duality between `monteiroInter` and `monteiroUnion`:
`A ∩̇ B = (Aᶜ ⊎ Bᶜ)ᶜ`. -/
theorem monteiroInter_eq_compl_monteiroUnion_compl (R : SetRel Ob Ob) (A B : Set Ob) :
    monteiroInter R A B = (monteiroUnion R Aᶜ Bᶜ)ᶜ := by
  rw [monteiroUnion_eq_compl_monteiroInter_compl, compl_compl, compl_compl, compl_compl]

/-- Equivalent union decomposition of `monteiroInter`:
`M X ∩ Y ∩ (X ∪ M Yᶜ) = (X ∩ Y) ∪ (M X ∩ Y ∩ M Yᶜ)` whenever `R` is reflexive. -/
theorem monteiroInter_eq_union {R : SetRel Ob Ob} [R.IsRefl] (X Y : Set Ob) :
    monteiroInter R X Y = (X ∩ Y) ∪ (upperApprox R X ∩ Y ∩ upperApprox R Yᶜ) := by
  ext x
  simp only [mem_monteiroInter_iff, Set.mem_union, Set.mem_inter_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hxMX, hxY, hxX | hxMYc⟩
    · exact Or.inl ⟨hxX, hxY⟩
    · exact Or.inr ⟨⟨hxMX, hxY⟩, hxMYc⟩
  · rintro (⟨hxX, hxY⟩ | ⟨⟨hxMX, hxY⟩, hxMYc⟩)
    · exact ⟨subset_upperApprox X hxX, hxY, Or.inl hxX⟩
    · exact ⟨hxMX, hxY, Or.inr hxMYc⟩

/-- Equivalent intersection decomposition of `monteiroUnion`:
`L X ∪ Y ∪ (X ∩ L Yᶜ) = (X ∪ Y) ∩ (L X ∪ Y ∪ L Yᶜ)` whenever `R` is reflexive. -/
theorem monteiroUnion_eq_inter {R : SetRel Ob Ob} [R.IsRefl] (X Y : Set Ob) :
    monteiroUnion R X Y = (X ∪ Y) ∩ (lowerApprox R X ∪ Y ∪ lowerApprox R Yᶜ) := by
  ext x
  simp only [mem_monteiroUnion_iff, Set.mem_inter_iff, Set.mem_union]
  refine ⟨?_, ?_⟩
  · rintro (hxLX | hxY | ⟨hxX, hxLYc⟩)
    · exact ⟨Or.inl (lowerApprox_subset X hxLX), Or.inl (Or.inl hxLX)⟩
    · exact ⟨Or.inr hxY, Or.inl (Or.inr hxY)⟩
    · exact ⟨Or.inl hxX, Or.inr hxLYc⟩
  · rintro ⟨hxX | hxY, (hxLX | hxY') | hxLYc⟩
    · exact Or.inl hxLX
    · exact Or.inr (Or.inl hxY')
    · exact Or.inr (Or.inr ⟨hxX, hxLYc⟩)
    · exact Or.inr (Or.inl hxY)
    · exact Or.inr (Or.inl hxY)
    · exact absurd hxY (lowerApprox_subset Yᶜ hxLYc)

/-- Complement duality for `lowerApprox`: `L (Xᶜ) = (M X)ᶜ`. -/
@[simp]
theorem lowerApprox_compl (R : SetRel Ob Ob) (X : Set Ob) :
    lowerApprox R Xᶜ = (upperApprox R X)ᶜ := by
  rw [lowerApprox_eq_compl_upperApprox_compl, compl_compl]

/-- Complement duality for `upperApprox`: `M (Xᶜ) = (L X)ᶜ`. -/
@[simp]
theorem upperApprox_compl (R : SetRel Ob Ob) (X : Set Ob) :
    upperApprox R Xᶜ = (lowerApprox R X)ᶜ := by
  rw [lowerApprox_eq_compl_upperApprox_compl, compl_compl]

/-- Lower approximation of the complement of `upperApprox R X`:
`L ((M X)ᶜ) = (M X)ᶜ` for any equivalence relation `R`. -/
theorem lowerApprox_compl_upperApprox {R : SetRel Ob Ob} [R.IsEquiv] (X : Set Ob) :
    lowerApprox R (upperApprox R X)ᶜ = (upperApprox R X)ᶜ := by
  rw [lowerApprox_compl, upperApprox_idem]

/-- Upper approximation of the complement of `lowerApprox R X`:
`M ((L X)ᶜ) = (L X)ᶜ` for any equivalence relation `R`. -/
theorem upperApprox_compl_lowerApprox {R : SetRel Ob Ob} [R.IsEquiv] (X : Set Ob) :
    upperApprox R (lowerApprox R X)ᶜ = (lowerApprox R X)ᶜ := by
  rw [upperApprox_compl, lowerApprox_idem]

/-- Lower approximation of `L X ∩ L Y` fixes `L X ∩ L Y`. -/
theorem lowerApprox_inter_lowerApprox_eq {R : SetRel Ob Ob} [R.IsEquiv] (X Y : Set Ob) :
    lowerApprox R (lowerApprox R X ∩ lowerApprox R Y) = lowerApprox R X ∩ lowerApprox R Y := by
  rw [lowerApprox_inter, lowerApprox_idem, lowerApprox_idem]

/-- Upper approximation of `M X ∩ M Y` fixes `M X ∩ M Y`. -/
theorem upperApprox_inter_upperApprox_eq {R : SetRel Ob Ob} [R.IsEquiv] (X Y : Set Ob) :
    upperApprox R (upperApprox R X ∩ upperApprox R Y) = upperApprox R X ∩ upperApprox R Y := by
  rw [upperApprox_inter_upperApprox, upperApprox_idem]

/-- Lower approximation of `L X ∪ L Y` fixes `L X ∪ L Y`. -/
theorem lowerApprox_union_lowerApprox_eq {R : SetRel Ob Ob} [R.IsEquiv] (X Y : Set Ob) :
    lowerApprox R (lowerApprox R X ∪ lowerApprox R Y) = lowerApprox R X ∪ lowerApprox R Y := by
  rw [lowerApprox_def, Set.compl_union, ← upperApprox_def, ← upperApprox_compl,
    ← upperApprox_compl, upperApprox_inter_upperApprox_eq, upperApprox_compl, upperApprox_compl,
    Set.compl_inter, compl_compl, compl_compl]

/-- Upper approximation of `M X ∪ M Y` fixes `M X ∪ M Y`. -/
theorem upperApprox_union_upperApprox_eq {R : SetRel Ob Ob} [R.IsEquiv] (X Y : Set Ob) :
    upperApprox R (upperApprox R X ∪ upperApprox R Y) = upperApprox R X ∪ upperApprox R Y := by
  rw [upperApprox_union, upperApprox_idem, upperApprox_idem]

/-- Lower approximation commutes with `monteiroInter`:
`L (A ∩̇ B) = L A ∩ L B` for any equivalence relation `R`. -/
@[simp]
theorem lowerApprox_monteiroInter {R : SetRel Ob Ob} [R.IsEquiv] (A B : Set Ob) :
    lowerApprox R (monteiroInter R A B) = lowerApprox R A ∩ lowerApprox R B := by
  ext z
  simp only [Set.mem_inter_iff, mem_lowerApprox_iff, mem_monteiroInter_iff]
  refine ⟨fun hz ↦ ⟨fun w hzw ↦ ?_, fun w hzw ↦ (hz w hzw).2.1⟩,
    fun ⟨hzA, hzB⟩ w hzw ↦ ⟨subset_upperApprox A (hzA w hzw), hzB w hzw, Or.inl (hzA w hzw)⟩⟩
  rcases (hz w hzw).2.2 with hwA | ⟨u, huBc, huw⟩
  · exact hwA
  · exact absurd (hz u (R.trans hzw (R.symm huw))).2.1 huBc

/-- Upper approximation commutes with `monteiroInter`:
`M (A ∩̇ B) = M A ∩ M B` for any equivalence relation `R`. -/
@[simp]
theorem upperApprox_monteiroInter {R : SetRel Ob Ob} [R.IsEquiv] (A B : Set Ob) :
    upperApprox R (monteiroInter R A B) = upperApprox R A ∩ upperApprox R B := by
  apply Set.Subset.antisymm
  · have hsub : monteiroInter R A B ⊆ B ∩ upperApprox R A := fun x hx ↦
      ⟨(mem_monteiroInter_iff.mp hx).2.1, (mem_monteiroInter_iff.mp hx).1⟩
    have hmono := upperApprox_mono R hsub
    rwa [upperApprox_inter_upperApprox, Set.inter_comm (upperApprox R B)] at hmono
  · rintro z ⟨⟨a, haA, haz⟩, ⟨b, hbB, hbz⟩⟩
    rw [mem_upperApprox_iff]
    simp only [mem_monteiroInter_iff]
    by_cases hBc : ∃ w ∈ Bᶜ, w ~[R] z
    · obtain ⟨w, hwBc, hwz⟩ := hBc
      refine ⟨b, ⟨⟨a, haA, R.trans haz (R.symm hbz)⟩, hbB, Or.inr ⟨w, hwBc, ?_⟩⟩, hbz⟩
      exact R.trans hwz (R.symm hbz)
    · push Not at hBc
      have haB : a ∈ B := by
        by_contra haBc
        exact hBc a haBc haz
      exact ⟨a, ⟨subset_upperApprox A haA, haB, Or.inl haA⟩, haz⟩

/-- Lower approximation commutes with `monteiroUnion`:
`L (A ⊎ B) = L A ∪ L B` for any equivalence relation `R`. -/
@[simp]
theorem lowerApprox_monteiroUnion {R : SetRel Ob Ob} [R.IsEquiv] (A B : Set Ob) :
    lowerApprox R (monteiroUnion R A B) = lowerApprox R A ∪ lowerApprox R B := by
  rw [monteiroUnion_eq_compl_monteiroInter_compl, lowerApprox_compl, upperApprox_monteiroInter,
    Set.compl_inter, upperApprox_compl, upperApprox_compl, compl_compl, compl_compl]

/-- Upper approximation commutes with `monteiroUnion`:
`M (A ⊎ B) = M A ∪ M B` for any equivalence relation `R`. -/
@[simp]
theorem upperApprox_monteiroUnion {R : SetRel Ob Ob} [R.IsEquiv] (A B : Set Ob) :
    upperApprox R (monteiroUnion R A B) = upperApprox R A ∪ upperApprox R B := by
  rw [monteiroUnion_eq_compl_monteiroInter_compl, upperApprox_compl, lowerApprox_monteiroInter,
    Set.compl_inter, lowerApprox_compl, lowerApprox_compl, compl_compl, compl_compl]

end MonteiroSetOps

/-! ### Rough sets `B^*` and Theorem 3.1 -/

section RoughSetCarrier

/-- The collection `B^*` of all rough sets `(L X, M X)` of an approximation space `(Ob, R)`. -/
def RoughSet {Ob : Type*} (R : SetRel Ob Ob) : Type _ :=
  {p : Set Ob × Set Ob // ∃ X : Set Ob, p = (lowerApprox R X, upperApprox R X)}

namespace RoughSet

section BasicAPI

variable {Ob : Type*} {R : SetRel Ob Ob}

/-- The lower approximation component `L X` of a rough set. -/
def lower (p : RoughSet R) : Set Ob := p.1.1

/-- The upper approximation component `M X` of a rough set. -/
def upper (p : RoughSet R) : Set Ob := p.1.2

theorem lower_def (p : RoughSet R) : p.lower = p.1.1 := rfl

theorem upper_def (p : RoughSet R) : p.upper = p.1.2 := rfl

/-- Underlying pair `(p.lower, p.upper)` in `Set Ob × Set Ob`. -/
@[coe] def val (p : RoughSet R) : Set Ob × Set Ob := p.1

theorem val_def (p : RoughSet R) : p.val = p.1 := rfl

instance instCoeOut : CoeOut (RoughSet R) (Set Ob × Set Ob) := ⟨val⟩

theorem val_injective : Function.Injective (val (R := R)) := Subtype.coe_injective

/-- Extensionality for rough sets in terms of their lower and upper approximation components. -/
@[ext]
theorem ext {p q : RoughSet R} (hl : p.lower = q.lower) (hu : p.upper = q.upper) : p = q :=
  Subtype.ext (Prod.ext hl hu)

@[simp, norm_cast]
theorem val_inj {p q : RoughSet R} : (p : Set Ob × Set Ob) = q ↔ p = q :=
  val_injective.eq_iff

/-- Every rough set is realized as `(lowerApprox R X, upperApprox R X)` for some `X ⊆ Ob`. -/
theorem exists_set (p : RoughSet R) :
    ∃ X : Set Ob, p.lower = lowerApprox R X ∧ p.upper = upperApprox R X := by
  obtain ⟨X, hX⟩ := p.2
  exact ⟨X, congrArg Prod.fst hX, congrArg Prod.snd hX⟩

/-- Package a subset `X ⊆ Ob` as its rough set `(L X, M X)` in `RoughSet R`. -/
def ofSet (R : SetRel Ob Ob) (X : Set Ob) : RoughSet R :=
  ⟨(lowerApprox R X, upperApprox R X), X, rfl⟩

theorem ofSet_def (R : SetRel Ob Ob) (X : Set Ob) :
    ofSet R X = ⟨(lowerApprox R X, upperApprox R X), X, rfl⟩ := rfl

@[simp, grind =]
theorem lower_ofSet (R : SetRel Ob Ob) (X : Set Ob) : (ofSet R X).lower = lowerApprox R X := rfl

@[simp, grind =]
theorem upper_ofSet (R : SetRel Ob Ob) (X : Set Ob) : (ofSet R X).upper = upperApprox R X := rfl

theorem val_ofSet (R : SetRel Ob Ob) (X : Set Ob) :
    (ofSet R X : Set Ob × Set Ob) = (lowerApprox R X, upperApprox R X) := rfl

/-- Componentwise inclusion order on `RoughSet R`. -/
instance instPartialOrder : PartialOrder (RoughSet R) :=
  PartialOrder.lift val val_injective

theorem le_iff {p q : RoughSet R} : p ≤ q ↔ p.lower ⊆ q.lower ∧ p.upper ⊆ q.upper := Iff.rfl

@[simp, norm_cast]
theorem val_le_val {p q : RoughSet R} : (p : Set Ob × Set Ob) ≤ q ↔ p ≤ q := Iff.rfl

/-- For every reflexive relation `R`, `p.lower ⊆ p.upper`. -/
theorem lower_subset_upper [R.IsRefl] (p : RoughSet R) : p.lower ⊆ p.upper := by
  obtain ⟨X, hl, hu⟩ := p.exists_set
  rw [hl, hu]
  exact (lowerApprox_subset X).trans (subset_upperApprox X)

/-- Both components of any rough set lie in `approxClosedSubalgebra R`. -/
theorem mem_approxClosedSubalgebra [R.IsEquiv] (p : RoughSet R) :
    p.lower ∈ approxClosedSubalgebra R ∧ p.upper ∈ approxClosedSubalgebra R := by
  obtain ⟨X, hl, hu⟩ := p.exists_set
  rw [hl, hu]
  exact ⟨lowerApprox_mem_approxClosedSubalgebra R X, upperApprox_mem_approxClosedSubalgebra R X⟩

end BasicAPI

section AlgebraicStructure

variable {Ob : Type*} {R : SetRel Ob Ob} [R.IsEquiv]

/-- Distributive lattice structure on `RoughSet R` with componentwise intersections and unions. -/
instance instDistribLattice : DistribLattice (RoughSet R) :=
  { instPartialOrder with
    sup p q := ⟨(p.lower ∪ q.lower, p.upper ∪ q.upper), by
      obtain ⟨X, hXl, hXu⟩ := p.exists_set
      obtain ⟨Y, hYl, hYu⟩ := q.exists_set
      refine ⟨monteiroUnion R X Y, Prod.ext ?_ ?_⟩
      · rw [hXl, hYl, lowerApprox_monteiroUnion]
      · rw [hXu, hYu, upperApprox_monteiroUnion]⟩
    inf p q := ⟨(p.lower ∩ q.lower, p.upper ∩ q.upper), by
      obtain ⟨X, hXl, hXu⟩ := p.exists_set
      obtain ⟨Y, hYl, hYu⟩ := q.exists_set
      refine ⟨monteiroInter R X Y, Prod.ext ?_ ?_⟩
      · rw [hXl, hYl, lowerApprox_monteiroInter]
      · rw [hXu, hYu, upperApprox_monteiroInter]⟩
    le_sup_left _ _ := ⟨Set.subset_union_left, Set.subset_union_left⟩
    le_sup_right _ _ := ⟨Set.subset_union_right, Set.subset_union_right⟩
    sup_le _ _ _ h₁ h₂ := ⟨Set.union_subset h₁.1 h₂.1, Set.union_subset h₁.2 h₂.2⟩
    inf_le_left _ _ := ⟨Set.inter_subset_left, Set.inter_subset_left⟩
    inf_le_right _ _ := ⟨Set.inter_subset_right, Set.inter_subset_right⟩
    le_inf _ _ _ h₁ h₂ := ⟨Set.subset_inter h₁.1 h₂.1, Set.subset_inter h₁.2 h₂.2⟩
    le_sup_inf _ _ _ := ⟨le_sup_inf, le_sup_inf⟩ }

/-- Bounded order on `RoughSet R` with bottom `(∅, ∅)` and top `(Ob, Ob)`. -/
instance instBoundedOrder : BoundedOrder (RoughSet R) where
  top := ⟨(Set.univ, Set.univ), Set.univ, by rw [lowerApprox_univ, upperApprox_univ]⟩
  bot := ⟨(∅, ∅), ∅, by rw [lowerApprox_empty, upperApprox_empty R]⟩
  le_top _ := ⟨Set.subset_univ _, Set.subset_univ _⟩
  bot_le _ := ⟨Set.empty_subset _, Set.empty_subset _⟩

/-- Default inhabitant `⊥` of `RoughSet R`. -/
instance instInhabited : Inhabited (RoughSet R) := ⟨⊥⟩

@[simp, grind =]
theorem lower_inf (p q : RoughSet R) : (p ⊓ q).lower = p.lower ∩ q.lower := rfl

@[simp, grind =]
theorem upper_inf (p q : RoughSet R) : (p ⊓ q).upper = p.upper ∩ q.upper := rfl

@[simp, grind =]
theorem lower_sup (p q : RoughSet R) : (p ⊔ q).lower = p.lower ∪ q.lower := rfl

@[simp, grind =]
theorem upper_sup (p q : RoughSet R) : (p ⊔ q).upper = p.upper ∪ q.upper := rfl

@[simp, grind =]
theorem lower_bot : (⊥ : RoughSet R).lower = ∅ := rfl

@[simp, grind =]
theorem upper_bot : (⊥ : RoughSet R).upper = ∅ := rfl

@[simp, grind =]
theorem lower_top : (⊤ : RoughSet R).lower = Set.univ := rfl

@[simp, grind =]
theorem upper_top : (⊤ : RoughSet R).upper = Set.univ := rfl

/-- For every approximation space `(Ob, R)` (with `R` an equivalence relation), the system
`(RoughSet R, ∧, ∨, ∼, ∇, 0, 1)` is a three-valued Łukasiewicz algebra. -/
instance instThreeValuedLukasiewiczAlgebra : ThreeValuedLukasiewiczAlgebra (RoughSet R) where
  inv p := ⟨(p.upperᶜ, p.lowerᶜ), by
    obtain ⟨X, hXl, hXu⟩ := p.exists_set
    refine ⟨Xᶜ, Prod.ext ?_ ?_⟩
    · rw [hXu, lowerApprox_compl]
    · rw [hXl, upperApprox_compl]⟩
  inv_antitone _ _ h := ⟨Set.compl_subset_compl.mpr h.2, Set.compl_subset_compl.mpr h.1⟩
  inv_inv p := ext (compl_compl p.lower) (compl_compl p.upper)
  nabla p := ⟨(p.upper, p.upper), by
    obtain ⟨X, _, hXu⟩ := p.exists_set
    refine ⟨upperApprox R X, Prod.ext ?_ ?_⟩
    · rw [hXu, lowerApprox_upperApprox]
    · rw [hXu, upperApprox_idem]⟩
  inv_sup_nabla p := ext (Set.compl_union_self p.upper)
    (Set.eq_univ_of_forall fun x ↦ by
      by_cases hx : x ∈ p.lower
      · exact Or.inr (p.lower_subset_upper hx)
      · exact Or.inl hx)
  inf_inv_eq_inv_inf_nabla p := ext
    (by
      change p.lower ∩ p.upperᶜ = p.upperᶜ ∩ p.upper
      rw [Set.compl_inter_self]
      exact Set.eq_empty_of_forall_notMem fun x ⟨hx1, hx2⟩ ↦ hx2 (p.lower_subset_upper hx1))
    (Set.inter_comm p.upper p.lowerᶜ)
  nabla_inf _ _ := rfl

@[simp, grind =]
theorem lower_inv (p : RoughSet R) : (InvolutionLattice.inv p).lower = p.upperᶜ := rfl

@[simp, grind =]
theorem upper_inv (p : RoughSet R) : (InvolutionLattice.inv p).upper = p.lowerᶜ := rfl

@[simp, grind =]
theorem lower_nabla (p : RoughSet R) : (ThreeValuedLukasiewiczAlgebra.nabla p).lower = p.upper :=
  rfl

@[simp, grind =]
theorem upper_nabla (p : RoughSet R) : (ThreeValuedLukasiewiczAlgebra.nabla p).upper = p.upper :=
  rfl

@[simp, grind =]
theorem lower_delta (p : RoughSet R) : (ThreeValuedLukasiewiczAlgebra.delta p).lower = p.lower := by
  rw [ThreeValuedLukasiewiczAlgebra.delta_def, lower_inv, upper_nabla, upper_inv, compl_compl]

@[simp, grind =]
theorem upper_delta (p : RoughSet R) : (ThreeValuedLukasiewiczAlgebra.delta p).upper = p.lower := by
  rw [ThreeValuedLukasiewiczAlgebra.delta_def, upper_inv, lower_nabla, upper_inv, compl_compl]

/-- Meet of rough sets `ofSet R X` and `ofSet R Y` equals `(L (L X ∩ L Y), M (M X ∩ M Y))`,
`(L X ∩ L Y, M X ∩ M Y)`, and `ofSet R (monteiroInter R X Y)`. -/
theorem ofSet_inf_ofSet (X Y : Set Ob) :
    ofSet R X ⊓ ofSet R Y = ofSet R (monteiroInter R X Y) :=
  ext (lowerApprox_monteiroInter X Y).symm (upperApprox_monteiroInter X Y).symm

/-- Explicit approximation equality for the meet of rough sets:
`(L X, M X) ∧ (L Y, M Y) = (L (L X ∩ L Y), M (M X ∩ M Y)) = (L (X ∩̇ Y), M (X ∩̇ Y))`. -/
theorem ofSet_inf_ofSet_approx (X Y : Set Ob) :
    ((ofSet R X ⊓ ofSet R Y : RoughSet R) : Set Ob × Set Ob) =
        (lowerApprox R (lowerApprox R X ∩ lowerApprox R Y),
          upperApprox R (upperApprox R X ∩ upperApprox R Y)) ∧
      (lowerApprox R (lowerApprox R X ∩ lowerApprox R Y),
          upperApprox R (upperApprox R X ∩ upperApprox R Y)) =
        (lowerApprox R (monteiroInter R X Y), upperApprox R (monteiroInter R X Y)) := by
  refine ⟨Prod.ext (lowerApprox_inter_lowerApprox_eq X Y).symm
      (upperApprox_inter_upperApprox_eq X Y).symm,
    Prod.ext ?_ ?_⟩
  · rw [lowerApprox_inter_lowerApprox_eq, lowerApprox_monteiroInter]
  · rw [upperApprox_inter_upperApprox_eq, upperApprox_monteiroInter]

/-- Join of rough sets `ofSet R X` and `ofSet R Y` corresponds to `monteiroUnion R X Y`. -/
theorem ofSet_sup_ofSet (X Y : Set Ob) :
    ofSet R X ⊔ ofSet R Y = ofSet R (monteiroUnion R X Y) :=
  ext (lowerApprox_monteiroUnion X Y).symm (upperApprox_monteiroUnion X Y).symm

/-- Explicit approximation equality for the join of rough sets:
`(L X, M X) ∨ (L Y, M Y) = (L (L X ∪ L Y), M (M X ∪ M Y)) = (L (X ⊎ Y), M (X ⊎ Y))`. -/
theorem ofSet_sup_ofSet_approx (X Y : Set Ob) :
    ((ofSet R X ⊔ ofSet R Y : RoughSet R) : Set Ob × Set Ob) =
        (lowerApprox R (lowerApprox R X ∪ lowerApprox R Y),
          upperApprox R (upperApprox R X ∪ upperApprox R Y)) ∧
      (lowerApprox R (lowerApprox R X ∪ lowerApprox R Y),
          upperApprox R (upperApprox R X ∪ upperApprox R Y)) =
        (lowerApprox R (monteiroUnion R X Y), upperApprox R (monteiroUnion R X Y)) := by
  refine ⟨Prod.ext (lowerApprox_union_lowerApprox_eq X Y).symm
      (upperApprox_union_upperApprox_eq X Y).symm,
    Prod.ext ?_ ?_⟩
  · rw [lowerApprox_union_lowerApprox_eq, lowerApprox_monteiroUnion]
  · rw [upperApprox_union_upperApprox_eq, upperApprox_monteiroUnion]

/-- Involution of `ofSet R X` equals `ofSet R Xᶜ`. -/
theorem inv_ofSet (X : Set Ob) :
    InvolutionLattice.inv (ofSet R X) = ofSet R Xᶜ :=
  ext (lowerApprox_compl R X).symm (upperApprox_compl R X).symm

/-- Explicit involution equality `∼(L X, M X) = (L (M X)ᶜ, M (L X)ᶜ) = (L Xᶜ, M Xᶜ)`. -/
theorem inv_ofSet_approx (X : Set Ob) :
    ((InvolutionLattice.inv (ofSet R X) : RoughSet R) : Set Ob × Set Ob) =
        (lowerApprox R (upperApprox R X)ᶜ, upperApprox R (lowerApprox R X)ᶜ) ∧
      (lowerApprox R (upperApprox R X)ᶜ, upperApprox R (lowerApprox R X)ᶜ) =
        (lowerApprox R Xᶜ, upperApprox R Xᶜ) := by
  refine ⟨Prod.ext (lowerApprox_compl_upperApprox X).symm
      (upperApprox_compl_lowerApprox X).symm,
    Prod.ext ?_ ?_⟩
  · rw [lowerApprox_compl_upperApprox, lowerApprox_compl]
  · rw [upperApprox_compl_lowerApprox, upperApprox_compl]

/-- Possibility of `ofSet R X` equals `ofSet R (upperApprox R X)`. -/
theorem nabla_ofSet (X : Set Ob) :
    ThreeValuedLukasiewiczAlgebra.nabla (ofSet R X) = ofSet R (upperApprox R X) :=
  ext (lowerApprox_upperApprox X).symm (upperApprox_idem X).symm

/-- Explicit possibility equality `∇(L X, M X) = (L (M X), M (M X)) = (M X, M X)`. -/
theorem nabla_ofSet_approx (X : Set Ob) :
    ((ThreeValuedLukasiewiczAlgebra.nabla (ofSet R X) : RoughSet R) : Set Ob × Set Ob) =
        (lowerApprox R (upperApprox R X), upperApprox R (upperApprox R X)) ∧
      (lowerApprox R (upperApprox R X), upperApprox R (upperApprox R X)) =
        (upperApprox R X, upperApprox R X) := by
  refine ⟨Prod.ext (lowerApprox_upperApprox X).symm (upperApprox_idem X).symm,
    Prod.ext (lowerApprox_upperApprox X) (upperApprox_idem X)⟩

/-- Necessity of `ofSet R X` equals `ofSet R (lowerApprox R X)`. -/
theorem delta_ofSet (X : Set Ob) :
    ThreeValuedLukasiewiczAlgebra.delta (ofSet R X) = ofSet R (lowerApprox R X) := by
  apply ext
  · rw [lower_delta, lower_ofSet, lower_ofSet, lowerApprox_idem]
  · rw [upper_delta, lower_ofSet, upper_ofSet, upperApprox_lowerApprox]

/-- Bottom rough set equals `ofSet R ∅`. -/
theorem bot_eq_ofSet : (⊥ : RoughSet R) = ofSet R ∅ :=
  ext lowerApprox_empty.symm (upperApprox_empty R).symm

/-- Top rough set equals `ofSet R Set.univ`. -/
theorem top_eq_ofSet : (⊤ : RoughSet R) = ofSet R Set.univ :=
  ext (lowerApprox_univ R).symm upperApprox_univ.symm

/-- Three-valued Łukasiewicz algebra structure on the rough sets of the indiscernibility relation
of a Pawlak information system. -/
@[instance_reducible]
def indiscernibilityRoughSetAlgebra (S : InformationSystem) :
    ThreeValuedLukasiewiczAlgebra (RoughSet (indiscernibilityRel S)) :=
  instThreeValuedLukasiewiczAlgebra

end AlgebraicStructure

end RoughSet

end RoughSetCarrier

/-! ### Heyting, Kleene, and Regular Double Stone Consequences for `RoughSet` -/

section RoughSetConsequences

variable {Ob : Type*} {R : SetRel Ob Ob} [R.IsEquiv]

/-- A rough set `p` is `∇`-invariant (Boolean-complemented in `RoughSet R`) iff `p.lower = p.upper`
(equivalently `p` represents an exact/crisp `R`-saturated set). -/
theorem roughSet_nablaFixedSet_iff (p : RoughSet R) :
    p ∈ ThreeValuedLukasiewiczAlgebra.nablaFixedSet (RoughSet R) ↔ p.lower = p.upper := by
  rw [ThreeValuedLukasiewiczAlgebra.mem_nablaFixedSet_iff]
  exact ⟨fun h ↦ (congrArg RoughSet.lower h).symm, fun h ↦ RoughSet.ext h.symm rfl⟩

/-- Every rough-set algebra `RoughSet R` carries a canonical Heyting algebra structure with
implication `x ⇨ y = ∼(∇ x) ⊔ y ⊔ (∇(∼x) ⊓ ∇ y)`. -/
theorem roughSet_heyting_implication (x y : RoughSet R) :
    let _ : HeytingAlgebra (RoughSet R) := ThreeValuedLukasiewiczAlgebra.toHeytingAlgebra _
    x ⇨ y = InvolutionLattice.inv (ThreeValuedLukasiewiczAlgebra.nabla x) ⊔ y ⊔
      (ThreeValuedLukasiewiczAlgebra.nabla (InvolutionLattice.inv x) ⊓
        ThreeValuedLukasiewiczAlgebra.nabla y) :=
  rfl

/-- Heyting adjunction on `RoughSet R` for `ThreeValuedLukasiewiczAlgebra.toHeytingAlgebra`. -/
theorem roughSet_heyting_adjunction (z x y : RoughSet R) :
    let _ : HeytingAlgebra (RoughSet R) := ThreeValuedLukasiewiczAlgebra.toHeytingAlgebra _
    z ≤ x ⇨ y ↔ z ⊓ x ≤ y :=
  ThreeValuedLukasiewiczAlgebra.le_lukasiewiczHImp_iff z x y

/-- Every rough-set algebra `RoughSet R` satisfies the Kleene regularity law
`x ⊓ ∼x ≤ y ⊔ ∼y`. -/
theorem roughSet_kleene_regular (x y : RoughSet R) :
    x ⊓ InvolutionLattice.inv x ≤ y ⊔ InvolutionLattice.inv y :=
  InvolutionLattice.isKleeneRegular_iff (RoughSet R) |>.mp
    (ThreeValuedLukasiewiczAlgebra.isKleeneRegular (RoughSet R)) x y

/-- Every rough-set algebra `RoughSet R` satisfies the Stone identity. -/
theorem roughSet_stone_identity (x : RoughSet R) :
    let _ : HeytingAlgebra (RoughSet R) := ThreeValuedLukasiewiczAlgebra.toHeytingAlgebra _
    xᶜ ⊔ xᶜᶜ = ⊤ :=
  ThreeValuedLukasiewiczAlgebra.stone_identity x

/-- Every rough-set algebra `RoughSet R` satisfies the dual Stone identity
`x⁺ ⊓ x⁺⁺ = ⊥`. -/
theorem roughSet_dual_stone_identity (x : RoughSet R) :
    ThreeValuedLukasiewiczAlgebra.dualPseudocompl x ⊓
      ThreeValuedLukasiewiczAlgebra.dualPseudocompl
        (ThreeValuedLukasiewiczAlgebra.dualPseudocompl x) = ⊥ :=
  ThreeValuedLukasiewiczAlgebra.dualPseudocompl_inf_dualPseudocompl_dualPseudocompl x

/-- Regular double Stone determination on `RoughSet R`. -/
theorem roughSet_doubleStone_determination {x y : RoughSet R}
    (h1 : InvolutionLattice.inv (ThreeValuedLukasiewiczAlgebra.nabla x) =
      InvolutionLattice.inv (ThreeValuedLukasiewiczAlgebra.nabla y))
    (h2 : ThreeValuedLukasiewiczAlgebra.dualPseudocompl x =
      ThreeValuedLukasiewiczAlgebra.dualPseudocompl y) : x = y :=
  ThreeValuedLukasiewiczAlgebra.eq_of_inv_nabla_eq_of_dualPseudocompl_eq h1 h2

end RoughSetConsequences

/-! ### Moisil Construction and Subalgebra Embedding Remark -/

section MoisilConstruction

/-- **Moisil construction**: pairs `(b₁, b₂)` in a Boolean algebra `B` with `b₁ ≤ b₂`. -/
def MoisilPair (B : Type*) [BooleanAlgebra B] : Type _ := {p : B × B // p.1 ≤ p.2}

namespace MoisilPair

variable {B : Type*} [BooleanAlgebra B]

/-- Underlying pair `(p.1, p.2)` in `B × B`. -/
@[coe] def val (p : MoisilPair B) : B × B := p.1

instance instCoeOut : CoeOut (MoisilPair B) (B × B) := ⟨val⟩

theorem val_injective : Function.Injective (val (B := B)) := Subtype.coe_injective

@[ext]
theorem ext {p q : MoisilPair B} (h1 : p.1.1 = q.1.1) (h2 : p.1.2 = q.1.2) : p = q :=
  Subtype.ext (Prod.ext h1 h2)

instance instPartialOrder : PartialOrder (MoisilPair B) := PartialOrder.lift val val_injective

instance instDistribLattice : DistribLattice (MoisilPair B) :=
  { instPartialOrder with
    sup p q := ⟨(p.1.1 ⊔ q.1.1, p.1.2 ⊔ q.1.2), sup_le_sup p.2 q.2⟩
    inf p q := ⟨(p.1.1 ⊓ q.1.1, p.1.2 ⊓ q.1.2), inf_le_inf p.2 q.2⟩
    le_sup_left _ _ := ⟨le_sup_left, le_sup_left⟩
    le_sup_right _ _ := ⟨le_sup_right, le_sup_right⟩
    sup_le _ _ _ h₁ h₂ := ⟨sup_le h₁.1 h₂.1, sup_le h₁.2 h₂.2⟩
    inf_le_left _ _ := ⟨inf_le_left, inf_le_left⟩
    inf_le_right _ _ := ⟨inf_le_right, inf_le_right⟩
    le_inf _ _ _ h₁ h₂ := ⟨le_inf h₁.1 h₂.1, le_inf h₁.2 h₂.2⟩
    le_sup_inf _ _ _ := ⟨le_sup_inf, le_sup_inf⟩ }

instance instBoundedOrder : BoundedOrder (MoisilPair B) where
  top := ⟨(⊤, ⊤), le_rfl⟩
  bot := ⟨(⊥, ⊥), le_rfl⟩
  le_top _ := ⟨le_top, le_top⟩
  bot_le _ := ⟨bot_le, bot_le⟩

instance instInhabited : Inhabited (MoisilPair B) := ⟨⊥⟩

/-- Moisil's centered three-valued Łukasiewicz algebra (Post algebra of order 3) on `MoisilPair B`,
with center `(⊥, ⊤)`. -/
instance instCenteredThreeValuedLukasiewiczAlgebra :
    CenteredThreeValuedLukasiewiczAlgebra (MoisilPair B) where
  inv p := ⟨(p.1.2ᶜ, p.1.1ᶜ), compl_le_compl p.2⟩
  inv_antitone _ _ h := ⟨compl_le_compl h.2, compl_le_compl h.1⟩
  inv_inv p := ext (compl_compl p.1.1) (compl_compl p.1.2)
  nabla p := ⟨(p.1.2, p.1.2), le_rfl⟩
  inv_sup_nabla p := ext compl_sup_eq_top
    (top_unique <| by
      have hp : p.1.1ᶜ ⊔ p.1.1 = ⊤ := compl_sup_eq_top
      exact hp.ge.trans (sup_le_sup_left p.2 p.1.1ᶜ))
  inf_inv_eq_inv_inf_nabla p := ext
    (by
      change p.1.1 ⊓ p.1.2ᶜ = p.1.2ᶜ ⊓ p.1.2
      rw [compl_inf_eq_bot,
        le_bot_iff.mp ((inf_le_inf_right p.1.2ᶜ p.2).trans_eq inf_compl_eq_bot)])
    (inf_comm p.1.2 p.1.1ᶜ)
  nabla_inf _ _ := rfl
  center := ⟨(⊥, ⊤), bot_le⟩
  inv_center := ext compl_top compl_bot

@[simp, grind =]
theorem center_fst : ((CenteredThreeValuedLukasiewiczAlgebra.center : MoisilPair B).1.1) = ⊥ := rfl

@[simp, grind =]
theorem center_snd : ((CenteredThreeValuedLukasiewiczAlgebra.center : MoisilPair B).1.2) = ⊤ := rfl

end MoisilPair

/-- Canonical embedding of `RoughSet R` as a three-valued Łukasiewicz subalgebra of the centered
Moisil algebra `MoisilPair (approxClosedSubalgebra R)` built on `M(P(Ob))`. -/
def roughSetToMoisil {Ob : Type*} (R : SetRel Ob Ob) [R.IsEquiv] :
    LukasiewiczThreeHom (RoughSet R) (MoisilPair (approxClosedSubalgebra R)) where
  toFun p :=
    ⟨(⟨p.lower, p.mem_approxClosedSubalgebra.1⟩, ⟨p.upper, p.mem_approxClosedSubalgebra.2⟩),
      p.lower_subset_upper⟩
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_inv' _ := rfl
  map_nabla' _ := rfl

/-- The Moisil subalgebra embedding `roughSetToMoisil R` is injective. -/
theorem roughSetToMoisil_injective {Ob : Type*} (R : SetRel Ob Ob) [R.IsEquiv] :
    Function.Injective (roughSetToMoisil R) := fun _ _ h ↦
  RoughSet.ext (congrArg (fun z ↦ (z.1.1 : Set Ob)) h)
    (congrArg (fun z ↦ (z.1.2 : Set Ob)) h)

/-- Characterization of when `RoughSet R` admits a center: `RoughSet R` has a center `(∅, Ob)`
iff no `R`-equivalence class is a singleton (equivalently every `x` is `R`-related to some
`y ≠ x`). -/
theorem RoughSet.has_center_iff_no_singleton_class {Ob : Type*} (R : SetRel Ob Ob) [R.IsEquiv] :
    (∃ c : RoughSet R, ThreeValuedLukasiewiczAlgebra.IsCenter c) ↔
      ∀ x : Ob, ∃ y : Ob, y ≠ x ∧ x ~[R] y := by
  constructor
  · rintro ⟨c, hc⟩ x
    have hfull : c.lower = ∅ ∧ c.upper = Set.univ := by
      have htop : ThreeValuedLukasiewiczAlgebra.nabla c = ⊤ := hc.nabla_eq_top
      have hbot : ThreeValuedLukasiewiczAlgebra.delta c = ⊥ := hc.delta_eq_bot
      refine ⟨?_, ?_⟩
      · rw [← RoughSet.lower_delta c, hbot, RoughSet.lower_bot]
      · rw [← RoughSet.upper_nabla c, htop, RoughSet.upper_top]
    obtain ⟨X, hXl, hXu⟩ := c.exists_set
    rw [hfull.1] at hXl
    rw [hfull.2] at hXu
    have hxM : x ∈ upperApprox R X := by rw [← hXu]; trivial
    obtain ⟨a, haX, hax⟩ := mem_upperApprox_iff.mp hxM
    have hxnotL : x ∉ lowerApprox R X := by rw [← hXl]; exact Set.notMem_empty x
    by_cases hxa : a = x
    · subst hxa
      rw [mem_lowerApprox_iff] at hxnotL
      push Not at hxnotL
      obtain ⟨y, hxy, hynotX⟩ := hxnotL
      exact ⟨y, fun hyx ↦ hynotX (hyx ▸ haX), hxy⟩
    · exact ⟨a, hxa, R.symm hax⟩
  · intro hnosingle
    let s : Setoid Ob := eqvSetoid R
    let X : Set Ob := Set.range (Quotient.out : Quotient s → Ob)
    have hL : lowerApprox R X = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro z hz
      let q : Quotient s := Quotient.mk s z
      let w : Ob := q.out
      have hwz : w ~[R] z := Quotient.exact (Quotient.out_eq q)
      obtain ⟨y, hyw, hwy⟩ := hnosingle w
      have hzy : z ~[R] y := R.trans (R.symm hwz) hwy
      have hyX : y ∈ X := mem_lowerApprox_iff.mp hz y hzy
      rcases hyX with ⟨q', hq'⟩
      have hq'q : q' = q := by
        calc
          q' = Quotient.mk s q'.out := (Quotient.out_eq q').symm
          _ = Quotient.mk s y := by rw [hq']
          _ = Quotient.mk s w := (Quotient.sound hwy).symm
          _ = q := Quotient.out_eq q
      exact hyw (by rw [← hq', hq'q])
    have hM : upperApprox R X = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      let q : Quotient s := Quotient.mk s z
      have hqz : q.out ~[R] z := Quotient.exact (Quotient.out_eq q)
      exact mem_upperApprox_iff.mpr ⟨q.out, ⟨q, rfl⟩, hqz⟩
    refine ⟨RoughSet.ofSet R X, ?_⟩
    apply RoughSet.ext
    · rw [RoughSet.lower_inv, RoughSet.upper_ofSet, hM, Set.compl_univ, RoughSet.lower_ofSet, hL]
    · rw [RoughSet.upper_inv, RoughSet.lower_ofSet, hL, Set.compl_empty, RoughSet.upper_ofSet, hM]

section SampleWitnesses

local instance instSampleIsEquiv : (indiscernibilityRel sampleInfoSystem).IsEquiv :=
  instIsEquivIndiscernibilityRel sampleInfoSystem

/-- Concrete separation witness: the rough-set algebra of `sampleInfoSystem` admits no center
because object `2 : Fin 4` lies in a singleton indiscernibility class `{2}`. -/
theorem sampleInfoSystem_roughSet_no_center :
    ¬ ∃ c : RoughSet (indiscernibilityRel sampleInfoSystem),
      ThreeValuedLukasiewiczAlgebra.IsCenter c := by
  rw [RoughSet.has_center_iff_no_singleton_class]
  intro h
  obtain ⟨y, hy2, hrel⟩ := h (2 : Fin 4)
  have heq : y = 2 := by
    have h0 : (2 : Fin 4) ~[indiscernibilityRel sampleInfoSystem] y := hrel
    fin_cases y
    · have h1 := h0 (1 : Fin 2)
      revert h1; decide
    · have h1 := h0 (1 : Fin 2)
      revert h1; decide
    · rfl
    · have h2 := h0 (0 : Fin 2)
      revert h2; decide
  exact hy2 heq

/-- Concrete non-Boolean witness: `ofSet (indiscernibilityRel sampleInfoSystem) {0}` has no
lattice complement in `RoughSet (indiscernibilityRel sampleInfoSystem)`. -/
theorem sampleInfoSystem_roughSet_not_isCompl :
    ¬ ∃ q : RoughSet (indiscernibilityRel sampleInfoSystem),
      IsCompl (RoughSet.ofSet (indiscernibilityRel sampleInfoSystem) ({0} : Set (Fin 4))) q := by
  rintro ⟨q, hq⟩
  have hL0 : (0 : Fin 4) ∉
      lowerApprox (indiscernibilityRel sampleInfoSystem) ({0} : Set (Fin 4)) := by
    intro hy
    have h1 := mem_lowerApprox_iff.mp hy 1 sampleInfoSystem_indiscernible_0_1
    revert h1
    decide
  have hsup : (RoughSet.ofSet (indiscernibilityRel sampleInfoSystem) ({0} : Set (Fin 4)) ⊔
      q).lower = Set.univ := congrArg RoughSet.lower hq.sup_eq_top
  have h0in : (0 : Fin 4) ∈ q.lower := by
    have hmem : (0 : Fin 4) ∈
        (RoughSet.ofSet (indiscernibilityRel sampleInfoSystem) ({0} : Set (Fin 4))).lower ∪
          q.lower := by
      rw [← RoughSet.lower_sup, hsup]
      trivial
    exact hmem.resolve_left (by rw [RoughSet.lower_ofSet]; exact hL0)
  have h0inU : (0 : Fin 4) ∈ q.upper := q.lower_subset_upper h0in
  have hinf : (RoughSet.ofSet (indiscernibilityRel sampleInfoSystem) ({0} : Set (Fin 4)) ⊓
      q).upper = ∅ := congrArg RoughSet.upper hq.inf_eq_bot
  have h0not : (0 : Fin 4) ∉
      (RoughSet.ofSet (indiscernibilityRel sampleInfoSystem) ({0} : Set (Fin 4))).upper ∩
        q.upper := by
    rw [← RoughSet.upper_inf, hinf]
    exact Set.notMem_empty 0
  have h0M : (0 : Fin 4) ∈
      upperApprox (indiscernibilityRel sampleInfoSystem) ({0} : Set (Fin 4)) :=
    subset_upperApprox ({0} : Set (Fin 4)) (by simp)
  exact h0not ⟨h0M, h0inU⟩

/-- Concrete non-surjectivity witness: `roughSetToMoisil` into the centered Moisil algebra on
`M(P(Fin 4))` is not surjective for `sampleInfoSystem`. -/
theorem sampleInfoSystem_roughSetToMoisil_not_surjective :
    ¬ Function.Surjective (roughSetToMoisil (indiscernibilityRel sampleInfoSystem)) := by
  intro hsurj
  obtain ⟨c, hc⟩ := hsurj
    (CenteredThreeValuedLukasiewiczAlgebra.center :
      MoisilPair (approxClosedSubalgebra (indiscernibilityRel sampleInfoSystem)))
  apply sampleInfoSystem_roughSet_no_center
  refine ⟨c, roughSetToMoisil_injective _ ?_⟩
  rw [(roughSetToMoisil (indiscernibilityRel sampleInfoSystem)).map_inv, hc]
  exact CenteredThreeValuedLukasiewiczAlgebra.inv_center

end SampleWitnesses

/-- Concrete centered non-trivial witness: on `Bool` with the indiscrete total equivalence
relation `Set.univ : SetRel Bool Bool`, no equivalence class is a singleton, so
`RoughSet (Set.univ : SetRel Bool Bool)` admits the center `ofSet Set.univ {true}`. -/
theorem boolUniv_roughSet_has_center :
    ∃ c : RoughSet (Set.univ : SetRel Bool Bool), ThreeValuedLukasiewiczAlgebra.IsCenter c := by
  refine ⟨RoughSet.ofSet (Set.univ : SetRel Bool Bool) {true}, RoughSet.ext ?_ ?_⟩
  · ext x
    simp only [RoughSet.lower_inv, RoughSet.upper_ofSet, RoughSet.lower_ofSet,
      Set.mem_compl_iff, mem_upperApprox_iff, mem_lowerApprox_iff, Set.mem_singleton_iff]
    constructor
    · intro hx _ _
      exact (hx ⟨true, rfl, Set.mem_univ _⟩).elim
    · intro h
      have hf : false = true := h false (Set.mem_univ _)
      cases hf
  · ext x
    simp only [RoughSet.upper_inv, RoughSet.lower_ofSet, RoughSet.upper_ofSet,
      Set.mem_compl_iff, mem_lowerApprox_iff, mem_upperApprox_iff, Set.mem_singleton_iff]
    constructor
    · intro _
      exact ⟨true, rfl, Set.mem_univ _⟩
    · intro _ h
      have hf : false = true := h false (Set.mem_univ _)
      cases hf

/-- The centered rough-set algebra `RoughSet (Set.univ : SetRel Bool Bool)` is not Boolean: its
center has no lattice complement. -/
theorem boolUniv_roughSet_not_isCompl :
    ¬ ∃ q : RoughSet (Set.univ : SetRel Bool Bool),
      IsCompl (RoughSet.ofSet (Set.univ : SetRel Bool Bool) {true}) q := by
  rintro ⟨q, hq⟩
  have hL : lowerApprox (Set.univ : SetRel Bool Bool) ({true} : Set Bool) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have hf : false = true := mem_lowerApprox_iff.mp hx false (Set.mem_univ _)
    cases hf
  have hM : upperApprox (Set.univ : SetRel Bool Bool) ({true} : Set Bool) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ mem_upperApprox_iff.mpr ⟨true, rfl, Set.mem_univ _⟩
  have hsup : (RoughSet.ofSet (Set.univ : SetRel Bool Bool) {true} ⊔ q).lower = Set.univ :=
    congrArg RoughSet.lower hq.sup_eq_top
  have htq : true ∈ q.lower := by
    have hmem : true ∈
        (RoughSet.ofSet (Set.univ : SetRel Bool Bool) {true}).lower ∪ q.lower := by
      rw [← RoughSet.lower_sup, hsup]
      trivial
    rwa [RoughSet.lower_ofSet, hL, Set.empty_union] at hmem
  have hinf : (RoughSet.ofSet (Set.univ : SetRel Bool Bool) {true} ⊓ q).upper = ∅ :=
    congrArg RoughSet.upper hq.inf_eq_bot
  have htnot : true ∉
      (RoughSet.ofSet (Set.univ : SetRel Bool Bool) {true}).upper ∩ q.upper := by
    rw [← RoughSet.upper_inf, hinf]
    exact Set.notMem_empty true
  refine htnot ⟨?_, q.lower_subset_upper htq⟩
  rw [RoughSet.upper_ofSet, hM]
  trivial

/-- When all equivalence classes are non-singletons (as for `Set.univ : SetRel Bool Bool`),
`roughSetToMoisil` is surjective onto the centered Moisil algebra `MoisilPair`. -/
theorem boolUniv_roughSetToMoisil_surjective :
    Function.Surjective (roughSetToMoisil (Set.univ : SetRel Bool Bool)) := by
  intro ⟨⟨b₁, b₂⟩, hb⟩
  have hclosed : ∀ b : approxClosedSubalgebra (Set.univ : SetRel Bool Bool),
      (b : Set Bool) = ∅ ∨ (b : Set Bool) = Set.univ := by
    intro b
    have hfix : upperApprox (Set.univ : SetRel Bool Bool) (b : Set Bool) = (b : Set Bool) := b.2
    by_cases hne : (b : Set Bool).Nonempty
    · right
      apply Set.eq_univ_of_forall
      intro y
      rw [← hfix, mem_upperApprox_iff]
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, hx, Set.mem_univ _⟩
    · left
      exact Set.not_nonempty_iff_eq_empty.mp hne
  rcases hclosed b₁ with h1 | h1 <;> rcases hclosed b₂ with h2 | h2
  · refine ⟨RoughSet.ofSet Set.univ ∅, MoisilPair.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change lowerApprox (Set.univ : SetRel Bool Bool) ∅ = (b₁ : Set Bool)
      rw [lowerApprox_empty, h1]
    · change upperApprox (Set.univ : SetRel Bool Bool) ∅ = (b₂ : Set Bool)
      rw [upperApprox_empty, h2]
  · refine ⟨RoughSet.ofSet Set.univ {true}, MoisilPair.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change lowerApprox (Set.univ : SetRel Bool Bool) {true} = (b₁ : Set Bool)
      rw [h1]
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      have hf : false = true := mem_lowerApprox_iff.mp hx false (Set.mem_univ _)
      cases hf
    · change upperApprox (Set.univ : SetRel Bool Bool) {true} = (b₂ : Set Bool)
      rw [h2]
      exact Set.eq_univ_of_forall fun _ ↦ mem_upperApprox_iff.mpr ⟨true, rfl, Set.mem_univ _⟩
  · exfalso
    have hfalse : true ∈ (∅ : Set Bool) := by
      have ht : true ∈ (b₁ : Set Bool) := by rw [h1]; trivial
      have ht2 : true ∈ (b₂ : Set Bool) := hb ht
      rwa [h2] at ht2
    exact hfalse
  · refine ⟨RoughSet.ofSet Set.univ Set.univ, MoisilPair.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change lowerApprox (Set.univ : SetRel Bool Bool) Set.univ = (b₁ : Set Bool)
      rw [lowerApprox_univ, h1]
    · change upperApprox (Set.univ : SetRel Bool Bool) Set.univ = (b₂ : Set Bool)
      rw [upperApprox_univ, h2]

end MoisilConstruction

end Papers.arxiv_1905_09926
