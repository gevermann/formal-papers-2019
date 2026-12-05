module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Hamada and Shunsuke Ichiki,
   "Characterization of the equality of weak efficiency and efficiency on convex free disposal
   hulls", arXiv:1910.02867 (arXiv math.OC, submitted 2019-10-07, updated 2021-03-05; staged
   TeX main.tex), https://arxiv.org/abs/1910.02867. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Characterization of Equality of Weak Efficiency and Efficiency on Convex Free Disposal Hulls

This module formalizes the preliminaries (Section 2), separation lemma (Section 4), and main
characterization theorems (Theorem 2.1, Remark 2.2, and Proposition 2.3) from `main.tex`
(`arXiv:1910.02867`, submitted 2019-10-07, updated 2021-03-05):

- **Pareto sets, free disposal hulls, and subproblem bridges**: `paretoSet`, `weakParetoSet`,
  `subproblemObj`, `paretoSet_subproblemObj_univ`, `nonnegOrthant`,
  `upperImage_id_eq_add_nonnegOrthant`, `upperImage_image_id_eq`, `convex_upperImage_id`,
  `mem_paretoSet_subproblemObj_iff`, `mem_weakParetoSet_subproblemObj_iff`, `orderedSubproblemObj`,
  `paretoSet_orderedSubproblemObj_eq`, `weakParetoSet_orderedSubproblemObj_eq`, and the preimage
  bridges `paretoSet_subproblemObj_eq_inter_preimage`,
  `weakParetoSet_subproblemObj_eq_inter_preimage`, `paretoSet_subproblemObj_univ_eq_preimage`,
  `weakParetoSet_subproblemObj_univ_eq_preimage`, `paretoSet_univ_eq_preimage`, and
  `weakParetoSet_univ_eq_preimage`.
- **Convex disjoint separation (Lemma 4.1)**: `convex_disjoint_separation_inner` over
  finite-dimensional real inner product spaces and its Euclidean coordinate specialization
  `convex_disjoint_separation`.
- **Main characterization (Theorem 2.1, Remark 2.2, Proposition 2.3)**:
  `iUnion_paretoSet_subproblemObj_subset_of_weakParetoSet_eq`,
  `iUnion_paretoSet_subproblemObj_subset_of_weakParetoSet_eq_fun`,
  `weakParetoSet_eq_paretoSet_iff_of_convex_upperImage`,
  `weakParetoSet_eq_paretoSet_iff_of_convex_upperImage_fun`,
  `weakParetoSet_eq_paretoSet_iff_of_convex_upperImage_image`, and
  `weakParetoSet_univ_eq_paretoSet_iff_of_convex_upperImage`.

## Main declarations

- `Papers.arxiv_1910_02867.paretoSet`, `Papers.arxiv_1910_02867.weakParetoSet`,
  `Papers.arxiv_1910_02867.subproblemObj`, `Papers.arxiv_1910_02867.nonnegOrthant`,
  `Papers.arxiv_1910_02867.upperImage_id_eq_add_nonnegOrthant`,
  `Papers.arxiv_1910_02867.orderedSubproblemObj`.
- `Papers.arxiv_1910_02867.convex_disjoint_separation_inner`,
  `Papers.arxiv_1910_02867.convex_disjoint_separation`.
- `Papers.arxiv_1910_02867.weakParetoSet_eq_paretoSet_iff_of_convex_upperImage`,
  `Papers.arxiv_1910_02867.weakParetoSet_eq_paretoSet_iff_of_convex_upperImage_fun`,
  `Papers.arxiv_1910_02867.weakParetoSet_eq_paretoSet_iff_of_convex_upperImage_image`,
  `Papers.arxiv_1910_02867.weakParetoSet_univ_eq_paretoSet_iff_of_convex_upperImage`.

## Source correspondence

Anchored to `main.tex` (`arXiv:1910.02867`, submitted 2019-10-07, updated 2021-03-05):

- Section 2 (Preliminaries): `paretoSet`, `weakParetoSet`, `subproblemObj`, `nonnegOrthant`,
  `upperImage_id_eq_add_nonnegOrthant`, `upperImage_image_id_eq`, `convex_upperImage_id`,
  `mem_paretoSet_subproblemObj_iff`, `mem_weakParetoSet_subproblemObj_iff`, `orderedSubproblemObj`,
  `paretoSet_orderedSubproblemObj_eq`, `weakParetoSet_orderedSubproblemObj_eq`, and the
  preimage bridges.
- Theorem 2.1: `weakParetoSet_eq_paretoSet_iff_of_convex_upperImage`.
- Remark 2.2: `iUnion_paretoSet_subproblemObj_subset_of_weakParetoSet_eq`,
  `iUnion_paretoSet_subproblemObj_subset_of_weakParetoSet_eq_fun`.
- Proposition 2.3: `weakParetoSet_eq_paretoSet_iff_of_convex_upperImage_fun`,
  `weakParetoSet_eq_paretoSet_iff_of_convex_upperImage_image`,
  `weakParetoSet_univ_eq_paretoSet_iff_of_convex_upperImage`.
- Section 4, Lemma 4.1: `convex_disjoint_separation_inner`, `convex_disjoint_separation`,
  and the proof of `weakParetoSet_eq_paretoSet_iff_of_convex_upperImage`.
-/

public section

namespace Papers.arxiv_1910_02867

open Multiobjective
open scoped Pointwise InnerProductSpace

/-! ### Pareto sets, free disposal hulls, and subproblem bridges -/

section Preliminaries

/-- The Pareto set `{x | IsEfficient S f x}` of all Pareto-efficient decisions for `f` on `S`. -/
@[expose] def paretoSet {U ι : Type*} (S : Set U) (f : U → ι → ℝ) : Set U :=
  {x | IsEfficient S f x}

/-- Definitional equality for `paretoSet`. -/
theorem paretoSet_def {U ι : Type*} (S : Set U) (f : U → ι → ℝ) :
    paretoSet S f = {x | IsEfficient S f x} := rfl

/-- Membership characterization for `paretoSet`. -/
@[simp, grind =]
theorem mem_paretoSet_iff {U ι : Type*} {S : Set U} {f : U → ι → ℝ} {x : U} :
    x ∈ paretoSet S f ↔ IsEfficient S f x := Iff.rfl

/-- Every point of `paretoSet S f` belongs to the feasible set `S`. -/
theorem paretoSet_subset {U ι : Type*} (S : Set U) (f : U → ι → ℝ) :
    paretoSet S f ⊆ S := fun _ hx ↦ hx.mem

/-- The weak Pareto set `{u | IsWeaklyEfficient S J u}` of all weakly Pareto-efficient decisions
for `J` on `S`. -/
@[expose] def weakParetoSet {U ι α : Type*} [LT α] (S : Set U) (J : U → ι → α) : Set U :=
  {u | IsWeaklyEfficient S J u}

/-- Definitional equality for `weakParetoSet`. -/
theorem weakParetoSet_def {U ι α : Type*} [LT α] (S : Set U) (J : U → ι → α) :
    weakParetoSet S J = {u | IsWeaklyEfficient S J u} := rfl

/-- Membership characterization for `weakParetoSet`. -/
@[simp, grind =]
theorem mem_weakParetoSet_iff {U ι α : Type*} [LT α] {S : Set U} {J : U → ι → α} {u : U} :
    u ∈ weakParetoSet S J ↔ IsWeaklyEfficient S J u := Iff.rfl

/-- Every point of `weakParetoSet S J` belongs to the feasible set `S`. -/
theorem weakParetoSet_subset {U ι α : Type*} [LT α] (S : Set U) (J : U → ι → α) :
    weakParetoSet S J ⊆ S := fun _ hu ↦ hu.mem

/-- On `[Nonempty ι]`, the Pareto set is contained in the weak Pareto set. -/
theorem paretoSet_subset_weakParetoSet {U ι : Type*} [Nonempty ι] (S : Set U)
    (J : U → ι → ℝ) : paretoSet S J ⊆ weakParetoSet S J := fun _ hu ↦ hu.isWeaklyEfficient

/-- Subproblem objective `f_I : U → ↥I → ℝ` restricting `f` to the criterion subset `I`. -/
@[expose] def subproblemObj {U : Type*} {m : ℕ} (f : U → Fin m → ℝ) (I : Finset (Fin m)) :
    U → ↥I → ℝ :=
  fun x i ↦ f x i.1

/-- Definitional equality for `subproblemObj`. -/
theorem subproblemObj_def {U : Type*} {m : ℕ} (f : U → Fin m → ℝ) (I : Finset (Fin m)) :
    subproblemObj f I = fun x i ↦ f x i.1 := rfl

/-- Evaluation of `subproblemObj` at a decision `x` and criterion `i : ↥I`. -/
@[simp, grind =]
theorem subproblemObj_apply {U : Type*} {m : ℕ} (f : U → Fin m → ℝ) (I : Finset (Fin m))
    (x : U) (i : ↥I) : subproblemObj f I x i = f x i.1 := rfl

/-- The full subproblem `subproblemObj f Finset.univ` has the same Pareto set as `f`. -/
@[simp, grind =]
theorem paretoSet_subproblemObj_univ {U : Type*} {m : ℕ} (S : Set U) (f : U → Fin m → ℝ) :
    paretoSet S (subproblemObj f Finset.univ) = paretoSet S f := by
  ext x
  exact isEfficient_comp_right_equiv
    ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    (S := S) (J := f) (uStar := x)

/-- The nonnegative orthant `{z : ι → ℝ | ∀ i, 0 ≤ z i}`. -/
@[expose] def nonnegOrthant (ι : Type*) : Set (ι → ℝ) := {z | ∀ i, 0 ≤ z i}

/-- Definitional equality for `nonnegOrthant`. -/
theorem nonnegOrthant_def (ι : Type*) : nonnegOrthant ι = {z | ∀ i, 0 ≤ z i} := rfl

/-- Membership characterization for `nonnegOrthant`. -/
theorem mem_nonnegOrthant_iff {ι : Type*} {z : ι → ℝ} :
    z ∈ nonnegOrthant ι ↔ ∀ i, 0 ≤ z i := Iff.rfl

/-- The nonnegative orthant `nonnegOrthant ι` is convex over `ℝ`. -/
theorem convex_nonnegOrthant (ι : Type*) : Convex ℝ (nonnegOrthant ι) := by
  rintro x hx y hy a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- The upper image `upperImage Y id` coincides with the Minkowski sum `Y + nonnegOrthant ι`. -/
theorem upperImage_id_eq_add_nonnegOrthant {ι : Type*} (Y : Set (ι → ℝ)) :
    upperImage Y id = Y + nonnegOrthant ι := by
  ext z
  simp only [mem_upperImage_iff, Set.mem_add, id_eq, mem_nonnegOrthant_iff]
  constructor
  · rintro ⟨y, hy, hle⟩
    exact ⟨y, hy, z - y, fun i ↦ sub_nonneg.mpr (hle i), add_sub_cancel y z⟩
  · rintro ⟨y, hy, w, hw, rfl⟩
    exact ⟨y, hy, fun i ↦ le_add_of_nonneg_right (hw i)⟩

/-- The free disposal hull of the image `f '' S` coincides with `upperImage S f`. -/
theorem upperImage_image_id_eq {U ι : Type*} (S : Set U) (f : U → ι → ℝ) :
    upperImage (f '' S) id = upperImage S f := by
  ext z
  simp only [mem_upperImage_iff, Set.mem_image, id_eq]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hle⟩
    exact ⟨x, hx, hle⟩
  · rintro ⟨x, hx, hle⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, hle⟩

/-- If `Y : Set (ι → ℝ)` is convex, then its free disposal hull `upperImage Y id` is convex. -/
theorem convex_upperImage_id {ι : Type*} {Y : Set (ι → ℝ)} (hY : Convex ℝ Y) :
    Convex ℝ (upperImage Y id) := by
  rw [upperImage_id_eq_add_nonnegOrthant]
  exact hY.add (convex_nonnegOrthant ι)

/-- Membership in the subproblem Pareto set `paretoSet S (subproblemObj f I)` in terms of the
criterion subset `I`. -/
theorem mem_paretoSet_subproblemObj_iff {U : Type*} {m : ℕ} {S : Set U}
    {f : U → Fin m → ℝ} {I : Finset (Fin m)} {xStar : U} :
    xStar ∈ paretoSet S (subproblemObj f I) ↔
      xStar ∈ S ∧ ∀ x ∈ S, ¬ ((∀ i ∈ I, f x i ≤ f xStar i) ∧ ∃ j ∈ I, f x j < f xStar j) := by
  simp only [mem_paretoSet_iff, isEfficient_iff, Pi.lt_def, Pi.le_def, subproblemObj_apply]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ not_congr ?_
  constructor
  · rintro ⟨hle, j, hlt⟩
    exact ⟨fun i hi ↦ hle ⟨i, hi⟩, j.1, j.2, hlt⟩
  · rintro ⟨hle, j, hj, hlt⟩
    exact ⟨fun i ↦ hle i.1 i.2, ⟨j, hj⟩, hlt⟩

/-- Membership in the weak subproblem Pareto set `weakParetoSet S (subproblemObj f I)` in terms
of the criterion subset `I`. -/
theorem mem_weakParetoSet_subproblemObj_iff {U : Type*} {m : ℕ} {S : Set U}
    {f : U → Fin m → ℝ} {I : Finset (Fin m)} {xStar : U} :
    xStar ∈ weakParetoSet S (subproblemObj f I) ↔
      xStar ∈ S ∧ ∀ x ∈ S, ¬ ∀ i ∈ I, f x i < f xStar i := by
  simp only [mem_weakParetoSet_iff, isWeaklyEfficient_iff, stronglyDominates_iff,
    subproblemObj_apply]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ not_congr ?_
  exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.1 i.2⟩

/-- Ordered subproblem objective `f_I : U → Fin I.card → ℝ` enumerating criteria of `I` in
increasing order. -/
@[expose] def orderedSubproblemObj {U : Type*} {m : ℕ} (f : U → Fin m → ℝ) (I : Finset (Fin m)) :
    U → Fin I.card → ℝ :=
  fun x j ↦ f x (I.orderEmbOfFin rfl j)

/-- Definitional equality for `orderedSubproblemObj`. -/
theorem orderedSubproblemObj_def {U : Type*} {m : ℕ} (f : U → Fin m → ℝ) (I : Finset (Fin m)) :
    orderedSubproblemObj f I = fun x j ↦ f x (I.orderEmbOfFin rfl j) := rfl

/-- Evaluation of `orderedSubproblemObj` at decision `x` and index `j`. -/
@[simp, grind =]
theorem orderedSubproblemObj_apply {U : Type*} {m : ℕ} (f : U → Fin m → ℝ)
    (I : Finset (Fin m)) (x : U) (j : Fin I.card) :
    orderedSubproblemObj f I x j = f x (I.orderEmbOfFin rfl j) := rfl

private lemma orderedSubproblemObj_eq_comp {U : Type*} {m : ℕ} (f : U → Fin m → ℝ)
    (I : Finset (Fin m)) :
    orderedSubproblemObj f I = fun x ↦ subproblemObj f I x ∘ (I.orderIsoOfFin rfl).toEquiv := by
  ext x j
  rw [orderedSubproblemObj_apply, Function.comp_apply, subproblemObj_apply]
  rfl

/-- The ordered subproblem `orderedSubproblemObj f I` has the same Pareto set as
`subproblemObj f I`. -/
theorem paretoSet_orderedSubproblemObj_eq {U : Type*} {m : ℕ} (S : Set U)
    (f : U → Fin m → ℝ) (I : Finset (Fin m)) :
    paretoSet S (orderedSubproblemObj f I) = paretoSet S (subproblemObj f I) := by
  ext x
  rw [mem_paretoSet_iff, mem_paretoSet_iff, orderedSubproblemObj_eq_comp]
  exact isEfficient_comp_right_equiv (I.orderIsoOfFin rfl).toEquiv

/-- The ordered subproblem `orderedSubproblemObj f I` has the same weak Pareto set as
`subproblemObj f I`. -/
theorem weakParetoSet_orderedSubproblemObj_eq {U : Type*} {m : ℕ} (S : Set U)
    (f : U → Fin m → ℝ) (I : Finset (Fin m)) :
    weakParetoSet S (orderedSubproblemObj f I) = weakParetoSet S (subproblemObj f I) := by
  ext x
  rw [mem_weakParetoSet_iff, mem_weakParetoSet_iff, orderedSubproblemObj_eq_comp]
  exact isWeaklyEfficient_comp_right_equiv (I.orderIsoOfFin rfl).toEquiv

/-- Preimage bridge characterizing `paretoSet S (subproblemObj f I)` via the image `f '' S`. -/
theorem paretoSet_subproblemObj_eq_inter_preimage {U : Type*} {m : ℕ} (S : Set U)
    (f : U → Fin m → ℝ) (I : Finset (Fin m)) :
    paretoSet S (subproblemObj f I) = S ∩ f ⁻¹' paretoSet (f '' S) (subproblemObj id I) := by
  have hcomp : subproblemObj f I = subproblemObj id I ∘ f := by
    ext x i
    simp only [subproblemObj_apply, Function.comp_apply, id_eq]
  ext x
  simp only [mem_paretoSet_iff, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · intro hx
    refine ⟨hx.mem, ?_⟩
    rw [hcomp] at hx
    exact (isEfficient_image_iff hx.mem).mpr hx
  · rintro ⟨hxS, hfx⟩
    rw [hcomp]
    exact (isEfficient_image_iff hxS).mp hfx

/-- Preimage bridge characterizing `weakParetoSet S (subproblemObj f I)` via `f '' S`. -/
theorem weakParetoSet_subproblemObj_eq_inter_preimage {U : Type*} {m : ℕ} (S : Set U)
    (f : U → Fin m → ℝ) (I : Finset (Fin m)) :
    weakParetoSet S (subproblemObj f I) =
      S ∩ f ⁻¹' weakParetoSet (f '' S) (subproblemObj id I) := by
  have hcomp : subproblemObj f I = subproblemObj id I ∘ f := by
    ext x i
    simp only [subproblemObj_apply, Function.comp_apply, id_eq]
  ext x
  simp only [mem_weakParetoSet_iff, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · intro hx
    refine ⟨hx.mem, ?_⟩
    rw [hcomp] at hx
    exact (isWeaklyEfficient_image_iff hx.mem).mpr hx
  · rintro ⟨hxS, hfx⟩
    rw [hcomp]
    exact (isWeaklyEfficient_image_iff hxS).mp hfx

/-- Unconstrained preimage bridge `S(f_I, U) = f⁻¹(Min_I f(U))`. -/
theorem paretoSet_subproblemObj_univ_eq_preimage {U : Type*} {m : ℕ} (f : U → Fin m → ℝ)
    (I : Finset (Fin m)) :
    paretoSet Set.univ (subproblemObj f I) =
      f ⁻¹' paretoSet (Set.range f) (subproblemObj id I) := by
  rw [paretoSet_subproblemObj_eq_inter_preimage, Set.univ_inter, Set.image_univ]

/-- Unconstrained preimage bridge `WS(f_I, U) = f⁻¹(WMin_I f(U))`. -/
theorem weakParetoSet_subproblemObj_univ_eq_preimage {U : Type*} {m : ℕ} (f : U → Fin m → ℝ)
    (I : Finset (Fin m)) :
    weakParetoSet Set.univ (subproblemObj f I) =
      f ⁻¹' weakParetoSet (Set.range f) (subproblemObj id I) := by
  rw [weakParetoSet_subproblemObj_eq_inter_preimage, Set.univ_inter, Set.image_univ]

/-- Unconstrained preimage bridge `S(f, U) = f⁻¹(Min f(U))`. -/
theorem paretoSet_univ_eq_preimage {U ι : Type*} (f : U → ι → ℝ) :
    paretoSet Set.univ f = f ⁻¹' paretoSet (Set.range f) id := by
  ext x
  simp only [mem_paretoSet_iff, Set.mem_preimage, ← Set.image_univ]
  exact (isEfficient_image_iff (g := f) (J := id) (Set.mem_univ x)).symm

/-- Unconstrained preimage bridge `WS(f, U) = f⁻¹(WMin f(U))`. -/
theorem weakParetoSet_univ_eq_preimage {U ι : Type*} (f : U → ι → ℝ) :
    weakParetoSet Set.univ f = f ⁻¹' weakParetoSet (Set.range f) id := by
  ext x
  simp only [mem_weakParetoSet_iff, Set.mem_preimage, ← Set.image_univ]
  exact (isWeaklyEfficient_image_iff (g := f) (J := id) (Set.mem_univ x)).symm

end Preliminaries

/-! ### Convex disjoint separation lemma -/

section Separation

/-- Separation of two nonempty disjoint convex sets in a finite-dimensional real inner product
space by a nonzero vector `a` and scalar threshold `b`. -/
theorem convex_disjoint_separation_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {D₁ D₂ : Set E}
    (hD₁_ne : D₁.Nonempty) (hD₂_ne : D₂.Nonempty) (hD₁ : Convex ℝ D₁) (hD₂ : Convex ℝ D₂)
    (hdisj : Disjoint D₁ D₂) :
    ∃ (a : E) (b : ℝ), a ≠ 0 ∧ (∀ y ∈ D₁, b ≤ ⟪a, y⟫_ℝ) ∧ ∀ y ∈ D₂, ⟪a, y⟫_ℝ ≤ b := by
  classical
  let C : Set E := D₁ - D₂
  have hC_conv : Convex ℝ C := hD₁.sub hD₂
  have hC_ne : C.Nonempty := by
    obtain ⟨y₁, hy₁⟩ := hD₁_ne
    obtain ⟨y₂, hy₂⟩ := hD₂_ne
    exact ⟨y₁ - y₂, Set.sub_mem_sub hy₁ hy₂⟩
  have h0_not_C : (0 : E) ∉ C := by
    rintro ⟨y₁, hy₁, y₂, hy₂, heq⟩
    have hy : y₁ = y₂ := sub_eq_zero.mp heq
    exact Set.disjoint_left.mp hdisj hy₁ (hy ▸ hy₂)
  have hex_vec : ∃ a : E, a ≠ 0 ∧ ∀ z ∈ C, 0 ≤ ⟪a, z⟫_ℝ := by
    by_cases hspan : affineSpan ℝ C = ⊤
    · have hint_ne : (interior C).Nonempty :=
        (hC_conv.interior_nonempty_iff_affineSpan_eq_top).mpr hspan
      have h0_not_int : (0 : E) ∉ interior C := fun h0 ↦ h0_not_C (interior_subset h0)
      obtain ⟨f, hf_ne, hf_le⟩ :=
        geometric_hahn_banach_of_nonempty_interior_point hC_conv h0_not_int hint_ne
      let a : E := -(InnerProductSpace.toDual ℝ E).symm f
      have ha_ne : a ≠ 0 := by
        intro ha0
        apply hf_ne
        have heq0 : (InnerProductSpace.toDual ℝ E).symm f = 0 := neg_eq_zero.mp ha0
        exact (InnerProductSpace.toDual ℝ E).symm.injective (heq0.trans (map_zero _).symm)
      refine ⟨a, ha_ne, fun z hz ↦ ?_⟩
      have hle : f z ≤ f 0 := hf_le z hz
      rw [map_zero] at hle
      have hinner : ⟪a, z⟫_ℝ = -f z := by
        dsimp [a]
        rw [inner_neg_left, InnerProductSpace.toDual_symm_apply]
      linarith
    · obtain ⟨p₀, hp₀⟩ := hC_ne
      let S_aff : AffineSubspace ℝ E := affineSpan ℝ C
      let V : Submodule ℝ E := S_aff.direction
      have hp₀_aff : p₀ ∈ S_aff := subset_affineSpan ℝ C hp₀
      have hV_ne_top : V ≠ ⊤ := by
        intro htop
        apply hspan
        change S_aff = ⊤
        ext x
        simp only [AffineSubspace.mem_top, iff_true]
        have hx_dir : x -ᵥ p₀ ∈ V := htop.symm ▸ Submodule.mem_top
        simpa [vsub_eq_sub, sub_add_cancel] using
          AffineSubspace.vadd_mem_of_mem_direction hx_dir hp₀_aff
      have hV_orth_ne_bot : Vᗮ ≠ ⊥ := by
        intro hbot
        exact hV_ne_top ((Submodule.orthogonal_eq_bot_iff).mp hbot)
      obtain ⟨a₀, ha₀_mem, ha₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_orth_ne_bot
      have hconst : ∀ z ∈ C, ⟪a₀, z⟫_ℝ = ⟪a₀, p₀⟫_ℝ := fun z hz ↦ by
        have hz_aff : z ∈ S_aff := subset_affineSpan ℝ C hz
        have hmem_V : z - p₀ ∈ V := AffineSubspace.vsub_mem_direction hz_aff hp₀_aff
        have horth : ⟪z - p₀, a₀⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal V a₀).mp ha₀_mem (z - p₀) hmem_V
        rw [real_inner_comm, inner_sub_right] at horth
        linarith
      by_cases hp₀_nonneg : 0 ≤ ⟪a₀, p₀⟫_ℝ
      · exact ⟨a₀, ha₀_ne, fun z hz ↦ (hconst z hz) ▸ hp₀_nonneg⟩
      · refine ⟨-a₀, neg_ne_zero.mpr ha₀_ne, fun z hz ↦ ?_⟩
        rw [inner_neg_left, hconst z hz]
        linarith
  obtain ⟨a, ha_ne, ha_nonneg⟩ := hex_vec
  let S₂ : Set ℝ := (fun y ↦ ⟪a, y⟫_ℝ) '' D₂
  have hS₂_ne : S₂.Nonempty := hD₂_ne.image _
  obtain ⟨y₁₀, hy₁₀⟩ := hD₁_ne
  have hS₂_bdd : BddAbove S₂ := by
    refine ⟨⟪a, y₁₀⟫_ℝ, ?_⟩
    rintro _ ⟨y₂, hy₂, rfl⟩
    have h0 : 0 ≤ ⟪a, y₁₀ - y₂⟫_ℝ := ha_nonneg (y₁₀ - y₂) (Set.sub_mem_sub hy₁₀ hy₂)
    rw [inner_sub_right] at h0
    linarith
  refine ⟨a, sSup S₂, ha_ne, fun y₁ hy₁ ↦ ?_, fun y₂ hy₂ ↦ le_csSup hS₂_bdd ⟨y₂, hy₂, rfl⟩⟩
  refine csSup_le hS₂_ne ?_
  rintro _ ⟨y₂, hy₂, rfl⟩
  have h0 : 0 ≤ ⟪a, y₁ - y₂⟫_ℝ := ha_nonneg (y₁ - y₂) (Set.sub_mem_sub hy₁ hy₂)
  rw [inner_sub_right] at h0
  linarith

/-- Separation of two nonempty disjoint convex subsets of `Fin m → ℝ` by a nonzero vector
`a : Fin m → ℝ` and scalar threshold `b : ℝ`. -/
theorem convex_disjoint_separation {m : ℕ} {D₁ D₂ : Set (Fin m → ℝ)}
    (hD₁_ne : D₁.Nonempty) (hD₂_ne : D₂.Nonempty) (hD₁ : Convex ℝ D₁) (hD₂ : Convex ℝ D₂)
    (hdisj : Disjoint D₁ D₂) :
    ∃ (a : Fin m → ℝ) (b : ℝ), a ≠ 0 ∧ (∀ y ∈ D₁, b ≤ ∑ i, a i * y i) ∧
      ∀ y ∈ D₂, ∑ i, a i * y i ≤ b := by
  let e : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] (Fin m → ℝ) := WithLp.linearEquiv 2 ℝ (Fin m → ℝ)
  let D₁' : Set (EuclideanSpace ℝ (Fin m)) := e.symm '' D₁
  let D₂' : Set (EuclideanSpace ℝ (Fin m)) := e.symm '' D₂
  have hD₁'_ne : D₁'.Nonempty := hD₁_ne.image e.symm
  have hD₂'_ne : D₂'.Nonempty := hD₂_ne.image e.symm
  have hD₁' : Convex ℝ D₁' := hD₁.linear_image e.symm.toLinearMap
  have hD₂' : Convex ℝ D₂' := hD₂.linear_image e.symm.toLinearMap
  have hdisj' : Disjoint D₁' D₂' := by
    rw [Set.disjoint_left]
    rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
    exact Set.disjoint_left.mp hdisj hy₁ ((e.symm.injective heq).symm ▸ hy₂)
  obtain ⟨a₀, b, ha₀_ne, h1, h2⟩ :=
    convex_disjoint_separation_inner hD₁'_ne hD₂'_ne hD₁' hD₂' hdisj'
  refine ⟨e a₀, b, fun ha0 ↦ ha₀_ne (e.injective (ha0.trans (map_zero e).symm)), ?_, ?_⟩
  · intro y hy
    have hle := h1 (e.symm y) ⟨y, hy, rfl⟩
    rw [PiLp.inner_apply] at hle
    simpa [e, RCLike.inner_apply, mul_comm] using hle
  · intro y hy
    have hle := h2 (e.symm y) ⟨y, hy, rfl⟩
    rw [PiLp.inner_apply] at hle
    simpa [e, RCLike.inner_apply, mul_comm] using hle

end Separation

/-! ### Main characterization theorems -/

section MainCharacterization

private lemma paretoSet_subproblemObj_subset_weakParetoSet {U : Type*} {m : ℕ} {S : Set U}
    {f : U → Fin m → ℝ} {I : Finset (Fin m)} (hI : I.Nonempty) :
    paretoSet S (subproblemObj f I) ⊆ weakParetoSet S f := by
  intro x hx
  rw [mem_weakParetoSet_iff, isWeaklyEfficient_iff]
  have hx_eff : IsEfficient S (subproblemObj f I) x := mem_paretoSet_iff.mp hx
  refine ⟨hx_eff.mem, fun u hu hdom ↦ ?_⟩
  have : Nonempty ↥I := hI.to_subtype
  exact hx_eff.isWeaklyEfficient.not_stronglyDominates hu fun i ↦ hdom i.1

/-- Necessity direction on `Fin m → ℝ` without assuming convexity of the free disposal hull:
if `weakParetoSet Y id = paretoSet Y id`, then every nonempty subproblem Pareto set is contained
in `paretoSet Y id`. -/
theorem iUnion_paretoSet_subproblemObj_subset_of_weakParetoSet_eq {m : ℕ}
    {Y : Set (Fin m → ℝ)} (hα : weakParetoSet Y id = paretoSet Y id) :
    (⋃ (I : Finset (Fin m)) (_ : I.Nonempty), paretoSet Y (subproblemObj id I)) ⊆
      paretoSet Y id := by
  intro y hy
  simp only [Set.mem_iUnion, exists_prop] at hy
  obtain ⟨I, hI, hyI⟩ := hy
  exact hα ▸ paretoSet_subproblemObj_subset_weakParetoSet hI hyI

/-- Necessity direction for objective maps `f : U → Fin m → ℝ` without assuming convexity of the
free disposal hull: if `weakParetoSet S f = paretoSet S f`, then every nonempty subproblem
Pareto set is contained in `paretoSet S f`. -/
theorem iUnion_paretoSet_subproblemObj_subset_of_weakParetoSet_eq_fun {U : Type*} {m : ℕ}
    {S : Set U} {f : U → Fin m → ℝ} (hα : weakParetoSet S f = paretoSet S f) :
    (⋃ (I : Finset (Fin m)) (_ : I.Nonempty), paretoSet S (subproblemObj f I)) ⊆
      paretoSet S f := by
  intro x hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨I, hI, hxI⟩ := hx
  exact hα ▸ paretoSet_subproblemObj_subset_weakParetoSet hI hxI

/-- **Main characterization theorem** in objective space: for `Y ⊆ Fin m → ℝ` (`[NeZero m]`) with
convex free disposal hull `upperImage Y id`, the weakly efficient set coincides with the efficient
set if and only if the efficient set of every nonempty coordinate subproblem is contained in
`paretoSet Y id`. -/
theorem weakParetoSet_eq_paretoSet_iff_of_convex_upperImage {m : ℕ} [NeZero m]
    {Y : Set (Fin m → ℝ)} (hFDH : Convex ℝ (upperImage Y id)) :
    weakParetoSet Y id = paretoSet Y id ↔
      (⋃ (I : Finset (Fin m)) (_ : I.Nonempty), paretoSet Y (subproblemObj id I)) ⊆
        paretoSet Y id := by
  refine ⟨fun hα ↦ iUnion_paretoSet_subproblemObj_subset_of_weakParetoSet_eq hα, fun hβ ↦ ?_⟩
  refine Set.Subset.antisymm (fun yStar hyStar ↦ ?_) (paretoSet_subset_weakParetoSet Y id)
  rw [mem_weakParetoSet_iff, isWeaklyEfficient_iff] at hyStar
  obtain ⟨hyStar_mem, hyStar_weak⟩ := hyStar
  let A : Set (Fin m → ℝ) := (fun y ↦ y - yStar) '' upperImage Y id
  let B : Set (Fin m → ℝ) := {y | ∀ i, y i < 0}
  have hA_ne : A.Nonempty := ⟨0, yStar, mem_upperImage_of_mem hyStar_mem, sub_self yStar⟩
  have hB_ne : B.Nonempty := ⟨fun _ ↦ -1, fun _ ↦ by norm_num⟩
  have hA_conv : Convex ℝ A := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ s t hs ht hst
    refine ⟨s • y₁ + t • y₂, hFDH hy₁ hy₂ hs ht hst, ?_⟩
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc s * y₁ i + t * y₂ i - yStar i = s * y₁ i + t * y₂ i - (s + t) * yStar i := by
          rw [hst, one_mul]
      _ = s * (y₁ i - yStar i) + t * (y₂ i - yStar i) := by ring
  have hB_conv : Convex ℝ B := by
    rintro y₁ hy₁ y₂ hy₂ s t hs ht hst i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      subst ht1
      simpa using hy₂ i
    · have h1 : s * y₁ i < 0 := mul_neg_of_pos_of_neg hs_pos (hy₁ i)
      have h2 : t * y₂ i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (hy₂ i).le
      linarith
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hwB
    obtain ⟨y', hy', hy'y⟩ := mem_upperImage_iff.mp hy
    refine hyStar_weak y' hy' fun i ↦ ?_
    have hi : y i - yStar i < 0 := hwB i
    have hle : y' i ≤ y i := hy'y i
    simp only [id_eq] at hle ⊢
    linarith
  obtain ⟨a, b, ha_ne, hA_le, hB_le⟩ :=
    convex_disjoint_separation hA_ne hB_ne hA_conv hB_conv hAB_disj
  have hb_zero : b = 0 := by
    have hb_le : b ≤ 0 := by
      have h0 : (0 : Fin m → ℝ) ∈ A := ⟨yStar, mem_upperImage_of_mem hyStar_mem, sub_self yStar⟩
      simpa using hA_le 0 h0
    refine le_antisymm hb_le ?_
    by_contra hb_neg
    push Not at hb_neg
    let S_abs : ℝ := ∑ i, |a i| + 1
    have hS_pos : 0 < S_abs := by positivity
    let eps : ℝ := (-b) / (2 * S_abs)
    have heps_pos : 0 < eps := div_pos (neg_pos.mpr hb_neg) (by positivity)
    have hyB : (fun _ : Fin m ↦ -eps) ∈ B := fun _ ↦ neg_lt_zero.mpr heps_pos
    have hsum_le : ∑ i, a i * (-eps) ≤ b := hB_le (fun _ ↦ -eps) hyB
    have hsum_ge : -(eps * ∑ i, |a i|) ≤ ∑ i, a i * (-eps) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have ha_abs : a i ≤ |a i| := le_abs_self (a i)
      nlinarith
    have hbound : eps * ∑ i, |a i| < -b := by
      calc eps * ∑ i, |a i| ≤ eps * S_abs := by
            refine mul_le_mul_of_nonneg_left ?_ heps_pos.le
            dsimp [S_abs]; linarith
        _ = (-b) / 2 := by
            dsimp [eps]; field_simp [hS_pos.ne']
        _ < -b := by linarith
    linarith
  subst hb_zero
  have ha_nonneg : ∀ i, 0 ≤ a i := by
    intro i
    by_contra hi_neg
    push Not at hi_neg
    let y : Fin m → ℝ := fun j ↦
      if j = i then ((∑ k ∈ Finset.univ.erase i, |a k|) + 1) / a i else -1
    have hyB : y ∈ B := fun j ↦ by
      by_cases hj : j = i
      · subst hj
        simp only [y, ↓reduceIte]
        exact div_neg_of_pos_of_neg (by positivity) hi_neg
      · simp [y, hj]
    have hsum_le : ∑ j, a j * y j ≤ 0 := hB_le y hyB
    have hsum_ge : 1 ≤ ∑ j, a j * y j := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ a j * y j) (Finset.mem_univ i)]
      have hhead : a i * y i = (∑ k ∈ Finset.univ.erase i, |a k|) + 1 := by
        simp only [y, ↓reduceIte]
        exact mul_div_cancel₀ _ hi_neg.ne
      have htail : ∑ k ∈ Finset.univ.erase i, a k * y k = -∑ k ∈ Finset.univ.erase i, a k := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        simp [y, hki]
      have hsum_abs : ∑ k ∈ Finset.univ.erase i, a k ≤ ∑ k ∈ Finset.univ.erase i, |a k| :=
        Finset.sum_le_sum fun k _ ↦ le_abs_self (a k)
      linarith
    linarith
  let I : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < a i
  have hI_ne : I.Nonempty := by
    by_contra hI_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hI_empty
    apply ha_ne
    ext i
    have hi_not : i ∉ I := hI_empty ▸ Finset.notMem_empty i
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi_not
    exact le_antisymm hi_not (ha_nonneg i)
  have hyStar_I : yStar ∈ paretoSet Y (subproblemObj id I) := by
    rw [mem_paretoSet_subproblemObj_iff]
    refine ⟨hyStar_mem, fun y hy ⟨hle, j, hjI, hlt⟩ ↦ ?_⟩
    have hyA : y - yStar ∈ A := ⟨y, mem_upperImage_of_mem hy, rfl⟩
    have hsum_nonneg : 0 ≤ ∑ i, a i * (y i - yStar i) := by
      simpa using hA_le (y - yStar) hyA
    have hsum_eq : ∑ i, a i * (y i - yStar i) = ∑ i ∈ I, a i * (y i - yStar i) := by
      refine (Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ ?_).symm
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      have hai0 : a i = 0 := le_antisymm hi (ha_nonneg i)
      simp [hai0]
    have hsum_lt : ∑ i ∈ I, a i * (y i - yStar i) < 0 := by
      have hterm_le : ∀ i ∈ I, a i * (y i - yStar i) ≤ 0 := fun i hi ↦ by
        have hai : 0 < a i := (Finset.mem_filter.mp hi).2
        exact mul_nonpos_of_nonneg_of_nonpos hai.le (sub_nonpos.mpr (hle i hi))
      have hj_lt : a j * (y j - yStar j) < 0 := by
        have haj : 0 < a j := (Finset.mem_filter.mp hjI).2
        exact mul_neg_of_pos_of_neg haj (sub_neg.mpr hlt)
      have hlt_sum := Finset.sum_lt_sum hterm_le ⟨j, hjI, hj_lt⟩
      simpa using hlt_sum
    linarith
  exact hβ (Set.mem_iUnion₂.mpr ⟨I, hI_ne, hyStar_I⟩)

/-- Main characterization for objective maps `f : U → Fin m → ℝ` (`[NeZero m]`) with convex
image free disposal hull `upperImage (f '' S) id`. -/
theorem weakParetoSet_eq_paretoSet_iff_of_convex_upperImage_image {U : Type*} {m : ℕ} [NeZero m]
    {S : Set U} {f : U → Fin m → ℝ} (hFDH : Convex ℝ (upperImage (f '' S) id)) :
    weakParetoSet S f = paretoSet S f ↔
      (⋃ (I : Finset (Fin m)) (_ : I.Nonempty), paretoSet S (subproblemObj f I)) ⊆
        paretoSet S f := by
  have hmain := weakParetoSet_eq_paretoSet_iff_of_convex_upperImage hFDH
  have hiff_lhs : weakParetoSet S f = paretoSet S f ↔
      weakParetoSet (f '' S) id = paretoSet (f '' S) id := by
    constructor
    · intro h
      refine Set.Subset.antisymm (fun y hy ↦ ?_) (paretoSet_subset_weakParetoSet (f '' S) id)
      rw [mem_weakParetoSet_iff, isWeaklyEfficient_iff] at hy
      obtain ⟨⟨x, hxS, rfl⟩, hy_weak⟩ := hy
      have hxW : x ∈ weakParetoSet S f := by
        rw [mem_weakParetoSet_iff, isWeaklyEfficient_iff]
        refine ⟨hxS, fun u hu hdom ↦ hy_weak (f u) ⟨u, hu, rfl⟩ hdom⟩
      rw [h, mem_paretoSet_iff] at hxW
      exact mem_paretoSet_iff.mpr ((isEfficient_image_iff (g := f) (J := id) hxS).mpr hxW)
    · intro h
      refine Set.Subset.antisymm (fun x hx ↦ ?_) (paretoSet_subset_weakParetoSet S f)
      rw [mem_weakParetoSet_iff, isWeaklyEfficient_iff] at hx
      have hfxW : f x ∈ weakParetoSet (f '' S) id := by
        rw [mem_weakParetoSet_iff, isWeaklyEfficient_iff]
        refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
        rintro _ ⟨u, hu, rfl⟩ hdom
        exact hx.2 u hu hdom
      rw [h, mem_paretoSet_iff] at hfxW
      exact mem_paretoSet_iff.mpr ((isEfficient_image_iff (g := f) (J := id) hx.1).mp hfxW)
  have hiff_rhs :
      (⋃ (I : Finset (Fin m)) (_ : I.Nonempty), paretoSet S (subproblemObj f I)) ⊆
        paretoSet S f ↔
      (⋃ (I : Finset (Fin m)) (_ : I.Nonempty), paretoSet (f '' S) (subproblemObj id I)) ⊆
        paretoSet (f '' S) id := by
    constructor
    · intro h y hy
      simp only [Set.mem_iUnion, exists_prop] at hy
      obtain ⟨I, hI, hyI⟩ := hy
      have hy_mem : y ∈ f '' S := (paretoSet_subset (f '' S) (subproblemObj id I)) hyI
      obtain ⟨x, hxS, rfl⟩ := hy_mem
      have hxI : x ∈ paretoSet S (subproblemObj f I) := by
        rw [paretoSet_subproblemObj_eq_inter_preimage]
        exact ⟨hxS, hyI⟩
      have hxP : x ∈ paretoSet S f := h (Set.mem_iUnion₂.mpr ⟨I, hI, hxI⟩)
      exact mem_paretoSet_iff.mpr ((isEfficient_image_iff (g := f) (J := id) hxS).mpr
        (mem_paretoSet_iff.mp hxP))
    · intro h x hx
      simp only [Set.mem_iUnion, exists_prop] at hx
      obtain ⟨I, hI, hxI⟩ := hx
      rw [paretoSet_subproblemObj_eq_inter_preimage] at hxI
      have hfxP : f x ∈ paretoSet (f '' S) id := h (Set.mem_iUnion₂.mpr ⟨I, hI, hxI.2⟩)
      exact mem_paretoSet_iff.mpr ((isEfficient_image_iff (g := f) (J := id) hxI.1).mp
        (mem_paretoSet_iff.mp hfxP))
  exact hiff_lhs.trans (hmain.trans hiff_rhs.symm)

/-- Main characterization for objective maps `f : U → Fin m → ℝ` (`[NeZero m]`) with convex
upper image `upperImage S f`. -/
theorem weakParetoSet_eq_paretoSet_iff_of_convex_upperImage_fun {U : Type*} {m : ℕ} [NeZero m]
    {S : Set U} {f : U → Fin m → ℝ} (hFDH : Convex ℝ (upperImage S f)) :
    weakParetoSet S f = paretoSet S f ↔
      (⋃ (I : Finset (Fin m)) (_ : I.Nonempty), paretoSet S (subproblemObj f I)) ⊆
        paretoSet S f :=
  weakParetoSet_eq_paretoSet_iff_of_convex_upperImage_image
    (by rw [upperImage_image_id_eq]; exact hFDH)

/-- Preimage form of the main characterization on `Set.univ`, matching
`WS(f, X) = f⁻¹(WMin f(X))` and `S(f_I, X) = f⁻¹(Min_I f(X))`. -/
theorem weakParetoSet_univ_eq_paretoSet_iff_of_convex_upperImage {U : Type*} {m : ℕ} [NeZero m]
    {f : U → Fin m → ℝ} (hFDH : Convex ℝ (upperImage (Set.range f) id)) :
    f ⁻¹' weakParetoSet (Set.range f) id = f ⁻¹' paretoSet (Set.range f) id ↔
      (⋃ (I : Finset (Fin m)) (_ : I.Nonempty),
        f ⁻¹' paretoSet (Set.range f) (subproblemObj id I)) ⊆
          f ⁻¹' paretoSet (Set.range f) id := by
  have hmain := weakParetoSet_eq_paretoSet_iff_of_convex_upperImage_image
    (S := Set.univ) (f := f) (by simpa only [Set.image_univ] using hFDH)
  rw [weakParetoSet_univ_eq_preimage, paretoSet_univ_eq_preimage] at hmain
  simpa only [paretoSet_subproblemObj_univ_eq_preimage] using hmain

end MainCharacterization

end Papers.arxiv_1910_02867
