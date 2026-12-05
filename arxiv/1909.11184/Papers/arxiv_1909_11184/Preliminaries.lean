module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shiv Narain, Sunil Kumar, Sandeep Kumar, and Gaurav Mittal, "Fuzzy Generalizations Of
Automorphism and Inner Automorphism of Groups", arXiv:1909.11184v3 (2024-05-17),
https://arxiv.org/abs/1909.11184. Original paper copyright (c) 2019-2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.Subgroup.FuzzyGroup.FuzzyHom
public import PaperLib.GroupTheory.Subgroup.FuzzyGroup.FuzzyMap
public import PaperLib.GroupTheory.Subgroup.FuzzyGroup.FuzzySubgroup

/-!
# Preliminaries on Fuzzy Maps, Fuzzy Subgroups, and Fuzzy Homomorphisms

Formalizes Section 2 (*Preliminaries*, `main.tex:78-131`) of Shiv Narain, Sunil Kumar, Sandeep
Kumar, and Gaurav Mittal, *Fuzzy Generalizations Of Automorphism and Inner Automorphism of Groups*
(`arXiv:1909.11184v3`, revised 2024-05-17), connecting directly to the reusable carriers in
`PaperLib.GroupTheory.FuzzyGroup`:

- **Definitions 2.1–2.4 & Remark 2.1**: fuzzy subsets `X → unitInterval`, fuzzy maps `FuzzyMap`,
  image-equality `FuzzyMap.Equiv`, bijectivity `FuzzyMap.IsBijective`, relational composition
  `FuzzyMap.compRel`, and fuzzy-map evaluation `FuzzyMap.compRel_apply_of_isFuzzyMap`.
- **Definitions 2.5–2.8**: fuzzy subgroups `FuzzySubgroup`, normal fuzzy subgroups
  `NormalFuzzySubgroup`, fuzzy homomorphisms `FuzzyHom`, and kernels `FuzzyHom.ker`.
- **Theorem 2.1** (`fuzzyHom_basic_properties`): the four basic homomorphism laws for fuzzy
  homomorphisms (image of product, identity preservation, image of inverse, and `1`-level inverse
  implication).
- **Theorem 2.2** (`fuzzyHom_ker_normal_and_injective_iff`): the kernel of any fuzzy homomorphism
  is a normal subgroup of the domain group, and the fuzzy homomorphism is one-one if and only if
  its kernel is trivial (`⊥`).

## Main declarations

- `FuzzySubset`, `fuzzySubsetEquivUnitInterval`, `fuzzyMap_sameImage_iff`.
- `fuzzyMap_compRel_apply`, `fuzzyMap_compRel_empty`.
- `fuzzyHom_basic_properties`, `fuzzyHom_ker_normal`, `fuzzyHom_isInjective_iff_ker_eq_bot`,
  `fuzzyHom_ker_normal_and_injective_iff`.

## Source correspondence

All references are to `main.tex` (`arXiv:1909.11184v3`, Section 2, lines 78–131):
- Definition 2.1 (`main.tex:79-81`): `FuzzySubset`, `fuzzySubsetEquivUnitInterval`.
- Definition 2.2 & image equality (`main.tex:83-88`): `FuzzyMap`, `IsFuzzyMap`,
  `fuzzyMap_sameImage_iff`.
- Definition 2.3 (`main.tex:89-90`): `FuzzyMap.IsInjective`, `FuzzyMap.IsSurjective`,
  `FuzzyMap.IsBijective`.
- Definition 2.4 & Remark 2.1 (`main.tex:91-96`): `fuzzyMap_compRel_empty`,
  `fuzzyMap_compRel_apply`.
- Definition 2.5 (`main.tex:98-103`): `IsFuzzySubgroup`, `FuzzySubgroup`.
- Definition 2.6 (`main.tex:104-107`): `IsNormalFuzzySubgroup`, `NormalFuzzySubgroup`.
- Definition 2.7 (`main.tex:108-110`): `IsFuzzyHom`, `FuzzyHom`.
- Definition 2.8 (`main.tex:115`): `FuzzyHom.ker`, `FuzzyHom.mem_ker_iff`.
- Theorem 2.1 (`main.tex:117-124`): `fuzzyHom_basic_properties`.
- Theorem 2.2 (`main.tex:126-131`): `fuzzyHom_ker_normal`, `fuzzyHom_isInjective_iff_ker_eq_bot`,
  `fuzzyHom_ker_normal_and_injective_iff`.
-/

public section

open PaperLib unitInterval

namespace Papers.arxiv_1909_11184

section SectionTwo

/-- A fuzzy subset of a type `X` is a membership function `X → unitInterval`. -/
abbrev FuzzySubset (X : Type*) : Type _ := X → unitInterval

/-- Equivalence between `FuzzySubset X` and functions `X → unitInterval`. -/
def fuzzySubsetEquivUnitInterval (X : Type*) : FuzzySubset X ≃ (X → unitInterval) :=
  Equiv.refl _

/-- Two fuzzy maps `f, g : FuzzyMap X Y` have the same fuzzy images if and only if
`∀ x y, f x y = 1 ↔ g x y = 1`. -/
theorem fuzzyMap_sameImage_iff {X Y : Type*} (f g : FuzzyMap X Y) :
    f.Equiv g ↔ ∀ x : X, ∀ y : Y, f x y = 1 ↔ g x y = 1 :=
  FuzzyMap.equiv_iff_apply_eq_one

/-- Empty-fiber evaluation for relational fuzzy composition: if no `a : X` satisfies `g z a = 1`,
then `FuzzyMap.compRel f g z y = 0`. -/
theorem fuzzyMap_compRel_empty {X Y Z : Type*} (f : X → Y → unitInterval)
    (g : Z → X → unitInterval) {z : Z} (hz : ∀ a : X, g z a ≠ 1) (y : Y) :
    FuzzyMap.compRel f g z y = 0 :=
  FuzzyMap.compRel_eq_zero_of_forall_ne_one hz y

/-- Relational fuzzy composition with a fuzzy map: if `g : FuzzyMap Z X` satisfies `g z a = 1`,
then `FuzzyMap.compRel f g z y = f a y`. -/
theorem fuzzyMap_compRel_apply {X Y Z : Type*} (f : X → Y → unitInterval) (g : FuzzyMap Z X)
    {z : Z} {a : X} (hga : g z a = 1) (y : Y) : FuzzyMap.compRel f g z y = f a y :=
  FuzzyMap.compRel_apply_of_isFuzzyMap g.isFuzzyMap hga y

/-- Basic homomorphism laws for any fuzzy homomorphism `f : FuzzyHom G G'`:
image of a product, identity preservation, image of an inverse, and `1`-level inversion. -/
theorem fuzzyHom_basic_properties {G G' : Type*} [Group G] [Group G'] (f : FuzzyHom G G') :
    (∀ x₁ x₂ : G, f.image (x₁ * x₂) = f.image x₁ * f.image x₂) ∧
      f 1 1 = 1 ∧
      (∀ x : G, (f.image x)⁻¹ = f.image x⁻¹) ∧
      (∀ x : G, ∀ y : G', f x y = 1 → f x⁻¹ y⁻¹ = 1) :=
  ⟨f.image_mul, f.apply_one_one, fun x ↦ (f.image_inv x).symm,
    fun _ _ h ↦ f.apply_inv_inv_eq_one h⟩

/-- The kernel `f.ker = {x | f x 1 = 1}` of a fuzzy homomorphism `f : FuzzyHom G G'` is a normal
subgroup of `G`. -/
theorem fuzzyHom_ker_normal {G G' : Type*} [Group G] [Group G'] (f : FuzzyHom G G') :
    f.ker.Normal :=
  inferInstance

/-- A fuzzy homomorphism `f : FuzzyHom G G'` is injective if and only if `f.ker = ⊥`. -/
theorem fuzzyHom_isInjective_iff_ker_eq_bot {G G' : Type*} [Group G] [Group G']
    (f : FuzzyHom G G') : f.IsInjective ↔ f.ker = ⊥ :=
  f.isInjective_iff_ker_eq_bot

/-- The kernel `f.ker` of any fuzzy homomorphism `f : FuzzyHom G G'` is normal in `G`, and `f`
is injective if and only if `f.ker = ⊥`. -/
theorem fuzzyHom_ker_normal_and_injective_iff {G G' : Type*} [Group G] [Group G']
    (f : FuzzyHom G G') : f.ker.Normal ∧ (f.IsInjective ↔ f.ker = ⊥) :=
  ⟨inferInstance, f.isInjective_iff_ker_eq_bot⟩

end SectionTwo

end Papers.arxiv_1909_11184
