module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifu Zheng, "Generalized Watson Transforms
   II: The Complementary Series of GL(2, R)", arXiv:1901.06004 (v1),
   https://arxiv.org/abs/1901.06004. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Generalized Watson Transforms on Hilbert Spaces

This module formalizes the general Hilbert-space theory of generalized Watson transforms and
generalized skew Watson transforms reviewed in Section 2 of Qifu Zheng, *Generalized Watson
Transforms II: The Complementary Series of $\mathrm{GL}(2, \mathbb{R})$* (`arXiv:1901.06004v1`),
under standard Lean axioms.

Given two continuous representations `R` and `L` of a monoid `G₀` on a complex Hilbert space `H`,
a bounded linear operator `W : H →L[ℂ] H` is a *generalized Watson transform* with respect to `R`
and `L` when `W` is unitary, intertwines `R` with `L` (`W ∘L R g = L g ∘L W` for every `g : G₀`),
and is an involution (`W ^ 2 = 1`). Replacing `W ^ 2 = 1` by `W ^ 2 = -1` defines a *generalized
skew Watson transform*.

When `G₀` is a commutative group, inversion `g ↦ g⁻¹` is a group homomorphism, so `L g = R g⁻¹`
defines the inverse continuous representation `invContRepresentation R`. For a unitary
representation `R` of `G₀` and a vector `φ : H` whose `G₀`-orbit spans a dense subspace of `H`,
we prove that a generalized Watson transform `W` intertwining `R` with `invContRepresentation R`
and satisfying `W φ = ±φ` exists if and only if every diagonal matrix coefficient `⟪φ, R g φ⟫_ℂ`
has zero imaginary part, together with sign-specific uniqueness among all continuous intertwining
operators.

## Main declarations

* `Papers.arxiv_1901_06004.IsGeneralizedWatsonTransform`: predicate characterizing a unitary
  involutive intertwining operator `W : H →L[ℂ] H` (`W ^ 2 = 1`) from `R` to `L`, together with
  norm/inner-product preservation, self-adjointness, and `R`–`L` symmetry.
* `Papers.arxiv_1901_06004.IsGeneralizedSkewWatsonTransform`: predicate characterizing a unitary
  skew-involutive intertwining operator `W : H →L[ℂ] H` (`W ^ 2 = -1`) from `R` to `L`, together
  with skew-adjointness and correspondence with `IsGeneralizedWatsonTransform` via `Complex.I • W`.
* `Papers.arxiv_1901_06004.invContRepresentation`: the continuous representation `g ↦ R g⁻¹` of
  a commutative group `G₀`, preserving unitarity (`isUnitary_invContRepresentation`).
* `Papers.arxiv_1901_06004.im_inner_self_map_eq_zero_iff`: equivalence between
  `(⟪φ, R g φ⟫_ℂ).im = 0` and `(⟪R g φ, φ⟫_ℂ).im = 0` across inner-product conventions.
* `Papers.arxiv_1901_06004.existsUnique_generalizedWatsonTransform_of_im_inner_eq_zero`:
  sign-specific constructive existence and uniqueness of the generalized Watson transform sending
  `φ ↦ ε • φ` (`ε = 1 ∨ ε = -1`) when `(⟪φ, R g φ⟫_ℂ).im = 0` for all `g : G₀`.
* `Papers.arxiv_1901_06004.exists_isGeneralizedWatsonTransform_iff_im_inner_eq_zero`: necessary
  and sufficient realness criterion for the existence of a generalized Watson transform sending
  `φ` to `±φ`.
* `Papers.arxiv_1901_06004.isUnitary_of_intertwining_of_im_inner_eq_zero`: criterion upgrading a
  given continuous intertwining operator `T` with `T φ = φ ∨ T φ = -φ` to a generalized Watson
  transform via uniqueness.
* `Papers.arxiv_1901_06004.pythagoreanRotRep` and
  `Papers.arxiv_1901_06004.exists_generalizedWatsonTransform_pythagoreanRotRep`: non-vacuity and
  sharpness witnesses on `EuclideanSpace ℂ (Fin 2)` for `G₀ = Multiplicative ℤ`.

## Source correspondence

* `main.tex`, Section 2 (lines 68–74): `IsGeneralizedWatsonTransform`,
  `IsGeneralizedSkewWatsonTransform`, `invContRepresentation`.
* `main.tex`, Proposition 2.1 (lines 75–79):
  `exists_isGeneralizedWatsonTransform_iff_im_inner_eq_zero`,
  `existsUnique_generalizedWatsonTransform_of_im_inner_eq_zero`, and
  `isUnitary_of_intertwining_of_im_inner_eq_zero`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_1901_06004

/-! ### Generalized Watson and skew Watson transforms -/

section Monoid

variable {G₀ H : Type*} [Monoid G₀] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- A continuous linear operator `W : H →L[ℂ] H` is a *generalized Watson transform* with respect
to continuous representations `R` and `L` of `G₀` on `H` if `W` is unitary, intertwines `R` with
`L`, and satisfies `W ^ 2 = 1`. -/
def IsGeneralizedWatsonTransform (R L : ContRepresentation ℂ G₀ H) (W : H →L[ℂ] H) : Prop :=
  W ∈ unitary (H →L[ℂ] H) ∧ (∀ g : G₀, W.comp (R g) = (L g).comp W) ∧ W ^ 2 = 1

theorem isGeneralizedWatsonTransform_def (R L : ContRepresentation ℂ G₀ H) (W : H →L[ℂ] H) :
    IsGeneralizedWatsonTransform R L W =
      (W ∈ unitary (H →L[ℂ] H) ∧ (∀ g : G₀, W.comp (R g) = (L g).comp W) ∧ W ^ 2 = 1) := by
  rfl

@[simp, grind =]
theorem isGeneralizedWatsonTransform_iff (R L : ContRepresentation ℂ G₀ H) (W : H →L[ℂ] H) :
    IsGeneralizedWatsonTransform R L W ↔
      W ∈ unitary (H →L[ℂ] H) ∧ (∀ g : G₀, W.comp (R g) = (L g).comp W) ∧ W ^ 2 = 1 := by
  rfl

namespace IsGeneralizedWatsonTransform

variable {R L : ContRepresentation ℂ G₀ H} {W : H →L[ℂ] H}

/-- A generalized Watson transform belongs to the unitary group of `H →L[ℂ] H`. -/
theorem mem_unitary (hW : IsGeneralizedWatsonTransform R L W) : W ∈ unitary (H →L[ℂ] H) :=
  hW.1

/-- A generalized Watson transform intertwines `R g` with `L g` at the operator level. -/
theorem comp_eq (hW : IsGeneralizedWatsonTransform R L W) (g : G₀) :
    W.comp (R g) = (L g).comp W :=
  hW.2.1 g

/-- Pointwise intertwining identity `W (R g v) = L g (W v)` for a generalized Watson transform. -/
theorem apply_map (hW : IsGeneralizedWatsonTransform R L W) (g : G₀) (v : H) :
    W (R g v) = L g (W v) :=
  DFunLike.congr_fun (hW.comp_eq g) v

/-- A generalized Watson transform satisfies `W ^ 2 = 1`. -/
theorem sq_eq_one (hW : IsGeneralizedWatsonTransform R L W) : W ^ 2 = 1 :=
  hW.2.2

/-- A generalized Watson transform is an involution under operator composition. -/
theorem comp_self (hW : IsGeneralizedWatsonTransform R L W) : W.comp W = 1 := by
  simpa [sq, ContinuousLinearMap.mul_def] using hW.sq_eq_one

/-- Applying a generalized Watson transform twice returns the original vector. -/
theorem apply_apply (hW : IsGeneralizedWatsonTransform R L W) (v : H) : W (W v) = v :=
  DFunLike.congr_fun hW.comp_self v

/-- A generalized Watson transform preserves norms. -/
theorem norm_map (hW : IsGeneralizedWatsonTransform R L W) (v : H) : ‖W v‖ = ‖v‖ :=
  W.norm_map_of_mem_unitary hW.mem_unitary v

/-- A generalized Watson transform preserves the inner product. -/
theorem inner_map_map (hW : IsGeneralizedWatsonTransform R L W) (u v : H) :
    ⟪W u, W v⟫_ℂ = ⟪u, v⟫_ℂ :=
  W.inner_map_map_of_mem_unitary hW.mem_unitary u v

/-- Every generalized Watson transform is self-adjoint (`W† = W`), since `W† * W = 1` and
`W ^ 2 = 1`. -/
theorem adjoint_eq (hW : IsGeneralizedWatsonTransform R L W) :
    ContinuousLinearMap.adjoint W = W := by
  have hstar : star W * W = 1 := Unitary.star_mul_self_of_mem hW.mem_unitary
  have hsq : W * W = 1 := by simpa [sq] using hW.sq_eq_one
  calc
    ContinuousLinearMap.adjoint W = star W * 1 := by
      rw [ContinuousLinearMap.star_eq_adjoint, mul_one]
    _ = star W * (W * W) := by rw [hsq]
    _ = (star W * W) * W := (mul_assoc _ _ _).symm
    _ = W := by rw [hstar, one_mul]

/-- Every generalized Watson transform is a self-adjoint continuous linear operator. -/
theorem isSelfAdjoint (hW : IsGeneralizedWatsonTransform R L W) : IsSelfAdjoint W :=
  hW.adjoint_eq

/-- Bundled continuous intertwining map underlying a generalized Watson transform. -/
def toContIntertwiningMap (hW : IsGeneralizedWatsonTransform R L W) : ContIntertwiningMap R L where
  toContinuousLinearMap := W
  isIntertwining' := hW.comp_eq

@[simp]
theorem coe_toContIntertwiningMap (hW : IsGeneralizedWatsonTransform R L W) :
    (hW.toContIntertwiningMap : H → H) = W := by
  rfl

/-- Symmetry of generalized Watson transforms: because `W ^ 2 = 1`, intertwining `R` with `L`
also intertwines `L` with `R`. -/
@[symm]
theorem symm (hW : IsGeneralizedWatsonTransform R L W) : IsGeneralizedWatsonTransform L R W := by
  refine ⟨hW.mem_unitary, fun g ↦ ?_, hW.sq_eq_one⟩
  have hsq : W * W = 1 := by simpa [sq] using hW.sq_eq_one
  have hg : W * R g = L g * W := hW.comp_eq g
  change W * L g = R g * W
  calc
    W * L g = W * L g * (W * W) := by rw [hsq, mul_one]
    _ = W * (L g * W) * W := by simp only [mul_assoc]
    _ = W * (W * R g) * W := by rw [hg]
    _ = (W * W) * R g * W := by simp only [mul_assoc]
    _ = R g * W := by rw [hsq, one_mul]

end IsGeneralizedWatsonTransform

/-- Being a generalized Watson transform is symmetric in the two representations `R` and `L`. -/
theorem isGeneralizedWatsonTransform_comm (R L : ContRepresentation ℂ G₀ H) (W : H →L[ℂ] H) :
    IsGeneralizedWatsonTransform R L W ↔ IsGeneralizedWatsonTransform L R W :=
  ⟨IsGeneralizedWatsonTransform.symm, IsGeneralizedWatsonTransform.symm⟩

/-- A continuous linear operator `W : H →L[ℂ] H` is a *generalized skew Watson transform* with
respect to continuous representations `R` and `L` of `G₀` on `H` if `W` is unitary, intertwines
`R` with `L`, and satisfies `W ^ 2 = -1`. -/
def IsGeneralizedSkewWatsonTransform (R L : ContRepresentation ℂ G₀ H) (W : H →L[ℂ] H) : Prop :=
  W ∈ unitary (H →L[ℂ] H) ∧ (∀ g : G₀, W.comp (R g) = (L g).comp W) ∧ W ^ 2 = -1

theorem isGeneralizedSkewWatsonTransform_def (R L : ContRepresentation ℂ G₀ H) (W : H →L[ℂ] H) :
    IsGeneralizedSkewWatsonTransform R L W =
      (W ∈ unitary (H →L[ℂ] H) ∧ (∀ g : G₀, W.comp (R g) = (L g).comp W) ∧ W ^ 2 = -1) := by
  rfl

@[simp, grind =]
theorem isGeneralizedSkewWatsonTransform_iff (R L : ContRepresentation ℂ G₀ H) (W : H →L[ℂ] H) :
    IsGeneralizedSkewWatsonTransform R L W ↔
      W ∈ unitary (H →L[ℂ] H) ∧ (∀ g : G₀, W.comp (R g) = (L g).comp W) ∧ W ^ 2 = -1 := by
  rfl

namespace IsGeneralizedSkewWatsonTransform

variable {R L : ContRepresentation ℂ G₀ H} {W : H →L[ℂ] H}

/-- A generalized skew Watson transform belongs to the unitary group of `H →L[ℂ] H`. -/
theorem mem_unitary (hW : IsGeneralizedSkewWatsonTransform R L W) : W ∈ unitary (H →L[ℂ] H) :=
  hW.1

/-- A generalized skew Watson transform intertwines `R g` with `L g` at the operator level. -/
theorem comp_eq (hW : IsGeneralizedSkewWatsonTransform R L W) (g : G₀) :
    W.comp (R g) = (L g).comp W :=
  hW.2.1 g

/-- Pointwise intertwining identity `W (R g v) = L g (W v)` for a generalized skew Watson
transform. -/
theorem apply_map (hW : IsGeneralizedSkewWatsonTransform R L W) (g : G₀) (v : H) :
    W (R g v) = L g (W v) :=
  DFunLike.congr_fun (hW.comp_eq g) v

/-- A generalized skew Watson transform satisfies `W ^ 2 = -1`. -/
theorem sq_eq_neg_one (hW : IsGeneralizedSkewWatsonTransform R L W) : W ^ 2 = -1 :=
  hW.2.2

/-- A generalized skew Watson transform squares to `-1` under operator composition. -/
theorem comp_self (hW : IsGeneralizedSkewWatsonTransform R L W) : W.comp W = -1 := by
  simpa [sq, ContinuousLinearMap.mul_def] using hW.sq_eq_neg_one

/-- Applying a generalized skew Watson transform twice negates the vector. -/
theorem apply_apply (hW : IsGeneralizedSkewWatsonTransform R L W) (v : H) : W (W v) = -v :=
  DFunLike.congr_fun hW.comp_self v

/-- A generalized skew Watson transform preserves norms. -/
theorem norm_map (hW : IsGeneralizedSkewWatsonTransform R L W) (v : H) : ‖W v‖ = ‖v‖ :=
  W.norm_map_of_mem_unitary hW.mem_unitary v

/-- A generalized skew Watson transform preserves the inner product. -/
theorem inner_map_map (hW : IsGeneralizedSkewWatsonTransform R L W) (u v : H) :
    ⟪W u, W v⟫_ℂ = ⟪u, v⟫_ℂ :=
  W.inner_map_map_of_mem_unitary hW.mem_unitary u v

/-- Every generalized skew Watson transform is skew-adjoint (`W† = -W`), since `W† * W = 1` and
`W ^ 2 = -1`. -/
theorem adjoint_eq (hW : IsGeneralizedSkewWatsonTransform R L W) :
    ContinuousLinearMap.adjoint W = -W := by
  have hstar : star W * W = 1 := Unitary.star_mul_self_of_mem hW.mem_unitary
  have hsq : W * W = -1 := by simpa [sq] using hW.sq_eq_neg_one
  calc
    ContinuousLinearMap.adjoint W = -(star W * (-1)) := by
      rw [ContinuousLinearMap.star_eq_adjoint, mul_neg, mul_one, neg_neg]
    _ = -(star W * (W * W)) := by rw [hsq]
    _ = -((star W * W) * W) := by rw [mul_assoc]
    _ = -W := by rw [hstar, one_mul]

/-- Symmetry of generalized skew Watson transforms: because `W ^ 2 = -1`, intertwining `R` with `L`
also intertwines `L` with `R`. -/
@[symm]
theorem symm (hW : IsGeneralizedSkewWatsonTransform R L W) :
    IsGeneralizedSkewWatsonTransform L R W := by
  refine ⟨hW.mem_unitary, fun g ↦ ?_, hW.sq_eq_neg_one⟩
  have hsq : W * W = -1 := by simpa [sq] using hW.sq_eq_neg_one
  have hg : W * R g = L g * W := hW.comp_eq g
  change W * L g = R g * W
  calc
    W * L g = -(W * L g * (-1)) := by rw [mul_neg, mul_one, neg_neg]
    _ = -(W * L g * (W * W)) := by rw [hsq]
    _ = -(W * (L g * W) * W) := by simp only [mul_assoc]
    _ = -(W * (W * R g) * W) := by rw [hg]
    _ = -((W * W) * R g * W) := by simp only [mul_assoc]
    _ = R g * W := by rw [hsq, neg_one_mul, neg_mul, neg_neg]

end IsGeneralizedSkewWatsonTransform

/-- Being a generalized skew Watson transform is symmetric in the two representations `R` and
`L`. -/
theorem isGeneralizedSkewWatsonTransform_comm (R L : ContRepresentation ℂ G₀ H) (W : H →L[ℂ] H) :
    IsGeneralizedSkewWatsonTransform R L W ↔ IsGeneralizedSkewWatsonTransform L R W :=
  ⟨IsGeneralizedSkewWatsonTransform.symm, IsGeneralizedSkewWatsonTransform.symm⟩

private lemma smul_I_mem_unitary_iff (W : H →L[ℂ] H) :
    Complex.I • W ∈ unitary (H →L[ℂ] H) ↔ W ∈ unitary (H →L[ℂ] H) := by
  have hconjI : star Complex.I * Complex.I = 1 := by simp
  have hIconj : Complex.I * star Complex.I = 1 := by simp
  simp only [Unitary.mem_iff, star_smul, smul_mul_smul_comm, hconjI, hIconj, one_smul]

/-- Scaling a continuous linear operator by `Complex.I` intertwines generalized skew Watson
transforms and generalized Watson transforms. -/
theorem isGeneralizedSkewWatsonTransform_smul_I_iff
    (R L : ContRepresentation ℂ G₀ H) (W : H →L[ℂ] H) :
    IsGeneralizedSkewWatsonTransform R L (Complex.I • W) ↔
      IsGeneralizedWatsonTransform R L W := by
  rw [isGeneralizedSkewWatsonTransform_iff, isGeneralizedWatsonTransform_iff,
    smul_I_mem_unitary_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall_congr' fun g ↦ ?_
    rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    exact smul_right_inj Complex.I_ne_zero
  · rw [smul_pow, Complex.I_sq, neg_one_smul, neg_inj]

/-- Scaling by `Complex.I` turns a generalized skew Watson transform into a generalized Watson
transform, and conversely. -/
theorem isGeneralizedWatsonTransform_smul_I_iff
    (R L : ContRepresentation ℂ G₀ H) (W : H →L[ℂ] H) :
    IsGeneralizedWatsonTransform R L (Complex.I • W) ↔
      IsGeneralizedSkewWatsonTransform R L W := by
  rw [← isGeneralizedSkewWatsonTransform_smul_I_iff, smul_smul, Complex.I_mul_I, neg_one_smul]
  simp only [isGeneralizedSkewWatsonTransform_iff, Unitary.mem_iff, star_neg, neg_mul_neg,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_inj, neg_sq]

/-- Multiplying a generalized Watson transform by `Complex.I` produces a generalized skew Watson
transform. -/
theorem IsGeneralizedWatsonTransform.smul_I {R L : ContRepresentation ℂ G₀ H} {W : H →L[ℂ] H}
    (hW : IsGeneralizedWatsonTransform R L W) :
    IsGeneralizedSkewWatsonTransform R L (Complex.I • W) :=
  (isGeneralizedSkewWatsonTransform_smul_I_iff R L W).mpr hW

end Monoid

/-! ### Inverse continuous representation of a commutative group -/

section InvContRepresentation

/-- For a commutative group `G₀`, inversion `g ↦ g⁻¹` is a group homomorphism, so precomposing a
continuous representation `R` with inversion yields the *inverse continuous representation*
`g ↦ R g⁻¹`. -/
def invContRepresentation {G₀ H : Type*} [CommGroup G₀] [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] [Module ℂ H] (R : ContRepresentation ℂ G₀ H) :
    ContRepresentation ℂ G₀ H :=
  R.restrict invMonoidHom

theorem invContRepresentation_def {G₀ H : Type*} [CommGroup G₀] [AddCommGroup H]
    [TopologicalSpace H] [IsTopologicalAddGroup H] [Module ℂ H]
    (R : ContRepresentation ℂ G₀ H) :
    invContRepresentation R = R.restrict invMonoidHom := by
  rfl

@[simp, grind =]
theorem invContRepresentation_apply {G₀ H : Type*} [CommGroup G₀] [AddCommGroup H]
    [TopologicalSpace H] [IsTopologicalAddGroup H] [Module ℂ H]
    (R : ContRepresentation ℂ G₀ H) (g : G₀) :
    invContRepresentation R g = R g⁻¹ := by
  rfl

@[simp]
theorem invContRepresentation_invContRepresentation {G₀ H : Type*} [CommGroup G₀] [AddCommGroup H]
    [TopologicalSpace H] [IsTopologicalAddGroup H] [Module ℂ H]
    (R : ContRepresentation ℂ G₀ H) :
    invContRepresentation (invContRepresentation R) = R := by
  apply DFunLike.ext
  intro g
  simp

/-- Precomposing a unitary representation of a commutative group with inversion preserves
unitarity. -/
theorem isUnitary_invContRepresentation {G₀ H : Type*} [CommGroup G₀] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {R : ContRepresentation ℂ G₀ H} (hR : R.IsUnitary) :
    (invContRepresentation R).IsUnitary :=
  hR.restrict invMonoidHom

@[simp]
theorem isUnitary_invContRepresentation_iff {G₀ H : Type*} [CommGroup G₀] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (R : ContRepresentation ℂ G₀ H) :
    (invContRepresentation R).IsUnitary ↔ R.IsUnitary :=
  ⟨fun h ↦ invContRepresentation_invContRepresentation R ▸ h.restrict invMonoidHom,
    isUnitary_invContRepresentation⟩

end InvContRepresentation

/-! ### Diagonal matrix coefficients and constructive existence/uniqueness -/

section Criterion

/-- Realness of a diagonal matrix coefficient `⟪φ, R g φ⟫_ℂ` is invariant under swapping the two
inner-product arguments, matching both conjugate-first and conjugate-second inner-product
conventions. -/
theorem im_inner_self_map_eq_zero_iff {G₀ H : Type*} [Monoid G₀] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (R : ContRepresentation ℂ G₀ H) (φ : H) (g : G₀) :
    (⟪φ, R g φ⟫_ℂ).im = 0 ↔ (⟪R g φ, φ⟫_ℂ).im = 0 := by
  rw [← inner_conj_symm (R g φ) φ, Complex.conj_im, neg_eq_zero]

/-- For a unitary group representation `R`, a diagonal matrix coefficient `⟪φ, R g φ⟫_ℂ` has zero
imaginary part if and only if it is invariant under replacing `g` by `g⁻¹`. -/
theorem im_inner_self_map_eq_zero_iff_inner_eq_inv {G₀ H : Type*} [Group G₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {R : ContRepresentation ℂ G₀ H}
    (hR : R.IsUnitary) (φ : H) (g : G₀) :
    (⟪φ, R g φ⟫_ℂ).im = 0 ↔ ⟪φ, R g φ⟫_ℂ = ⟪φ, R g⁻¹ φ⟫_ℂ := by
  rw [← hR.inner_map_left g φ φ, ← inner_conj_symm (R g φ) φ, @eq_comm ℂ, Complex.conj_eq_iff_im]

private lemma ext_of_dense_span_orbit {G₀ H : Type*} [Monoid G₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {R : ContRepresentation ℂ G₀ H} {φ : H}
    (hdense : Dense (Submodule.span ℂ (Set.range fun g : G₀ ↦ R g φ) : Set H))
    {A B : H →L[ℂ] H} (h : ∀ g : G₀, A (R g φ) = B (R g φ)) : A = B := by
  have hsub : (Submodule.span ℂ (Set.range fun g : G₀ ↦ R g φ) : Set H) ⊆
      {y : H | A y = B y} := by
    intro y hy
    have hker : y ∈ LinearMap.ker (A.toLinearMap - B.toLinearMap) := by
      refine Submodule.span_le.mpr ?_ hy
      rintro _ ⟨g, rfl⟩
      simp [h g]
    exact sub_eq_zero.mp hker
  have hcl : closure (Submodule.span ℂ (Set.range fun g : G₀ ↦ R g φ) : Set H) ⊆
      {y : H | A y = B y} :=
    (isClosed_eq A.continuous B.continuous).closure_subset_iff.mpr hsub
  rw [hdense.closure_eq] at hcl
  ext x
  exact hcl (Set.mem_univ x)

private lemma inner_orbit_inv_eq {G₀ H : Type*} [CommGroup G₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {R : ContRepresentation ℂ G₀ H}
    (hR : R.IsUnitary) {φ : H} (hreal : ∀ g : G₀, (⟪φ, R g φ⟫_ℂ).im = 0) (g₁ g₂ : G₀) :
    ⟪R g₁⁻¹ φ, R g₂⁻¹ φ⟫_ℂ = ⟪R g₁ φ, R g₂ φ⟫_ℂ := by
  rw [← hR.inner_map_inv_mul, inv_inv,
    (im_inner_self_map_eq_zero_iff_inner_eq_inv hR φ (g₁ * g₂⁻¹)).mp (hreal (g₁ * g₂⁻¹)),
    mul_inv_rev, inv_inv, mul_comm g₂ g₁⁻¹, hR.inner_map_inv_mul]

private lemma norm_linearCombination_inv_orbit_eq {G₀ H : Type*} [CommGroup G₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {R : ContRepresentation ℂ G₀ H}
    (hR : R.IsUnitary) {φ : H} (hreal : ∀ g : G₀, (⟪φ, R g φ⟫_ℂ).im = 0)
    {ε : ℂ} (hε : ‖ε‖ = 1) (c : G₀ →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (fun g : G₀ ↦ ε • R g⁻¹ φ) c‖ =
      ‖Finsupp.linearCombination ℂ (fun g : G₀ ↦ R g φ) c‖ := by
  have hsmul :
      Finsupp.linearCombination ℂ (fun g : G₀ ↦ ε • R g⁻¹ φ) c =
        ε • Finsupp.linearCombination ℂ (fun g : G₀ ↦ R g⁻¹ φ) c := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, smul_comm _ ε]
  rw [hsmul, norm_smul, hε, one_mul]
  suffices hinner :
      ⟪Finsupp.linearCombination ℂ (fun g : G₀ ↦ R g⁻¹ φ) c,
        Finsupp.linearCombination ℂ (fun g : G₀ ↦ R g⁻¹ φ) c⟫_ℂ =
      ⟪Finsupp.linearCombination ℂ (fun g : G₀ ↦ R g φ) c,
        Finsupp.linearCombination ℂ (fun g : G₀ ↦ R g φ) c⟫_ℂ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ), hinner]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, inner_orbit_inv_eq hR hreal]

/-- General unit-scalar constructive existence and uniqueness: if `R` is a unitary representation
of a commutative group `G₀`, the `G₀`-orbit of `φ` spans a dense subspace of `H`, and every
`⟪φ, R g φ⟫_ℂ` has zero imaginary part, then for every `ε : ℂ` with `‖ε‖ = 1` there exists a
unique continuous linear operator `W` intertwining `R` with `invContRepresentation R` such that
`W φ = ε • φ`; moreover `W` is unitary and satisfies `W ^ 2 = (ε ^ 2) • 1`. -/
theorem existsUnique_unitary_intertwining_of_im_inner_eq_zero
    {G₀ H : Type*} [CommGroup G₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ContRepresentation ℂ G₀ H} (hR : R.IsUnitary) {φ : H}
    (hdense : Dense (Submodule.span ℂ (Set.range fun g : G₀ ↦ R g φ) : Set H))
    (hreal : ∀ g : G₀, (⟪φ, R g φ⟫_ℂ).im = 0)
    {ε : ℂ} (hε : ‖ε‖ = 1) :
    ∃ W : H →L[ℂ] H,
      W ∈ unitary (H →L[ℂ] H) ∧
      (∀ g : G₀, W.comp (R g) = (invContRepresentation R g).comp W) ∧
      W ^ 2 = (ε ^ 2) • (1 : H →L[ℂ] H) ∧
      W φ = ε • φ ∧
      ∀ T : H →L[ℂ] H,
        (∀ g : G₀, T.comp (R g) = (invContRepresentation R g).comp T) →
        T φ = ε • φ → T = W := by
  let e : (G₀ →₀ ℂ) →ₗ[ℂ] H := Finsupp.linearCombination ℂ (fun g : G₀ ↦ R g φ)
  let f : (G₀ →₀ ℂ) →ₗ[ℂ] H := Finsupp.linearCombination ℂ (fun g : G₀ ↦ ε • R g⁻¹ φ)
  have hde : DenseRange e := by
    change Dense (LinearMap.range e : Set H)
    rwa [Finsupp.range_linearCombination]
  let W₀ : H →ₗᵢ[ℂ] H := f.extendOfIsometry hde (norm_linearCombination_inv_orbit_eq hR hreal hε)
  let W : H →L[ℂ] H := W₀.toContinuousLinearMap
  have hW_orbit (g : G₀) : W (R g φ) = ε • R g⁻¹ φ := by
    have hsingle := LinearMap.extendOfIsometry_eq f hde
      (norm_linearCombination_inv_orbit_eq hR hreal hε) (Finsupp.single g 1)
    simpa [W, W₀, e, f] using hsingle
  have hmap_mul (a b : G₀) (v : H) : R (a * b) v = R a (R b v) := by
    rw [map_mul]
    rfl
  have hinter (g : G₀) : W.comp (R g) = (invContRepresentation R g).comp W := by
    refine ext_of_dense_span_orbit hdense fun h ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, invContRepresentation_apply]
    rw [← hmap_mul, hW_orbit, hW_orbit, map_smul, ← hmap_mul, mul_inv_rev, mul_comm h⁻¹ g⁻¹]
  have hsq : W ^ 2 = (ε ^ 2) • (1 : H →L[ℂ] H) := by
    rw [sq, ContinuousLinearMap.mul_def]
    refine ext_of_dense_span_orbit hdense fun g ↦ ?_
    simp [ContinuousLinearMap.comp_apply, hW_orbit, smul_smul, ← sq]
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mp (by simp [hε]))
  have hunit : IsUnit W := by
    refine isUnit_iff_exists.mpr ⟨(ε ^ 2)⁻¹ • W, ?_, ?_⟩
    · rw [mul_smul_comm, ← sq, hsq, smul_smul, inv_mul_cancel₀ hε2, one_smul]
    · rw [smul_mul_assoc, ← sq, hsq, smul_smul, inv_mul_cancel₀ hε2, one_smul]
  have hmem : W ∈ unitary (H →L[ℂ] H) :=
    hunit.mem_unitary_of_star_mul_self (W.norm_map_iff_adjoint_comp_self.mp W₀.norm_map)
  have hWφ : W φ = ε • φ := by
    simpa using hW_orbit 1
  refine ⟨W, hmem, hinter, hsq, hWφ, fun T hTinter hTφ ↦ ?_⟩
  refine ext_of_dense_span_orbit hdense fun g ↦ ?_
  calc
    T (R g φ) = (T.comp (R g)) φ := rfl
    _ = ((invContRepresentation R g).comp T) φ := by rw [hTinter g]
    _ = R g⁻¹ (ε • φ) := by simp [hTφ]
    _ = ε • R g⁻¹ φ := map_smul (R g⁻¹) ε φ
    _ = W (R g φ) := (hW_orbit g).symm

/-- Sign-specific constructive existence and uniqueness of generalized Watson transforms: for a
unitary representation `R` of a commutative group `G₀`, a cyclic vector `φ : H` with dense orbit
span, real diagonal matrix coefficients `(⟪φ, R g φ⟫_ℂ).im = 0`, and a sign `ε = 1 ∨ ε = -1`,
there exists a unique continuous linear operator `W` intertwining `R` with
`invContRepresentation R` such that `W φ = ε • φ`, and this `W` is a generalized Watson
transform. -/
theorem existsUnique_generalizedWatsonTransform_of_im_inner_eq_zero
    {G₀ H : Type*} [CommGroup G₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ContRepresentation ℂ G₀ H} (hR : R.IsUnitary) {φ : H}
    (hdense : Dense (Submodule.span ℂ (Set.range fun g : G₀ ↦ R g φ) : Set H))
    (hreal : ∀ g : G₀, (⟪φ, R g φ⟫_ℂ).im = 0)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    ∃ W : H →L[ℂ] H,
      IsGeneralizedWatsonTransform R (invContRepresentation R) W ∧
      W φ = ε • φ ∧
      ∀ T : H →L[ℂ] H,
        (∀ g : G₀, T.comp (R g) = (invContRepresentation R g).comp T) →
        T φ = ε • φ → T = W := by
  have hnorm : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hsqε : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨W, hmem, hinter, hsq, hWφ, huniq⟩ :=
    existsUnique_unitary_intertwining_of_im_inner_eq_zero hR hdense hreal hnorm
  rw [hsqε, one_smul] at hsq
  exact ⟨W, ⟨hmem, hinter, hsq⟩, hWφ, huniq⟩

/-- `ExistsUnique` form of `existsUnique_generalizedWatsonTransform_of_im_inner_eq_zero`: among
all continuous linear operators intertwining `R` with `invContRepresentation R`, there is a unique
operator sending `φ` to `ε • φ` (`ε = 1 ∨ ε = -1`). -/
theorem existsUnique_intertwining_of_im_inner_eq_zero
    {G₀ H : Type*} [CommGroup G₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ContRepresentation ℂ G₀ H} (hR : R.IsUnitary) {φ : H}
    (hdense : Dense (Submodule.span ℂ (Set.range fun g : G₀ ↦ R g φ) : Set H))
    (hreal : ∀ g : G₀, (⟪φ, R g φ⟫_ℂ).im = 0)
    {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    ∃! W : H →L[ℂ] H,
      (∀ g : G₀, W.comp (R g) = (invContRepresentation R g).comp W) ∧ W φ = ε • φ := by
  obtain ⟨W, hW, hWφ, huniq⟩ :=
    existsUnique_generalizedWatsonTransform_of_im_inner_eq_zero hR hdense hreal hε
  exact ⟨W, ⟨hW.comp_eq, hWφ⟩, fun T ⟨hTinter, hTφ⟩ ↦ huniq T hTinter hTφ⟩

/-- Realness criterion for generalized Watson transforms on cyclic representations of commutative
groups: for a unitary representation `R` of a commutative group `G₀` on a complex Hilbert space `H`
and a vector `φ : H` whose `G₀`-orbit spans a dense subspace of `H`, there exists a generalized
Watson transform `W` intertwining `R` with `invContRepresentation R` such that `W φ = φ` or
`W φ = -φ` if and only if `(⟪φ, R g φ⟫_ℂ).im = 0` for every `g : G₀`. -/
theorem exists_isGeneralizedWatsonTransform_iff_im_inner_eq_zero
    {G₀ H : Type*} [CommGroup G₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ContRepresentation ℂ G₀ H} (hR : R.IsUnitary) {φ : H}
    (hdense : Dense (Submodule.span ℂ (Set.range fun g : G₀ ↦ R g φ) : Set H)) :
    (∃ W : H →L[ℂ] H,
      IsGeneralizedWatsonTransform R (invContRepresentation R) W ∧ (W φ = φ ∨ W φ = -φ)) ↔
    ∀ g : G₀, (⟪φ, R g φ⟫_ℂ).im = 0 := by
  constructor
  · rintro ⟨W, hW, hφ⟩ g
    rw [im_inner_self_map_eq_zero_iff_inner_eq_inv hR φ g]
    rcases hφ with hpos | hneg
    · calc
        ⟪φ, R g φ⟫_ℂ = ⟪W φ, W (R g φ)⟫_ℂ := (hW.inner_map_map φ (R g φ)).symm
        _ = ⟪φ, R g⁻¹ φ⟫_ℂ := by rw [hW.apply_map, invContRepresentation_apply, hpos]
    · calc
        ⟪φ, R g φ⟫_ℂ = ⟪W φ, W (R g φ)⟫_ℂ := (hW.inner_map_map φ (R g φ)).symm
        _ = ⟪-φ, -(R g⁻¹ φ)⟫_ℂ := by
          rw [hW.apply_map, invContRepresentation_apply, hneg, map_neg]
        _ = ⟪φ, R g⁻¹ φ⟫_ℂ := by rw [inner_neg_left, inner_neg_right, neg_neg]
  · intro hreal
    obtain ⟨W, hW, hWφ, -⟩ :=
      existsUnique_generalizedWatsonTransform_of_im_inner_eq_zero hR hdense hreal (Or.inl rfl)
    exact ⟨W, hW, Or.inl (by simpa using hWφ)⟩

/-- Uniqueness upgrade for intertwining operators: if `T : H →L[ℂ] H` already intertwines a
unitary representation `R` of a commutative group `G₀` with `invContRepresentation R` and fixes
`φ` up to sign (`T φ = φ ∨ T φ = -φ`), where the `G₀`-orbit of `φ` spans a dense subspace of `H`
and every `⟪φ, R g φ⟫_ℂ` has zero imaginary part, then `T` is automatically unitary and satisfies
`IsGeneralizedWatsonTransform R (invContRepresentation R) T`. -/
theorem isUnitary_of_intertwining_of_im_inner_eq_zero
    {G₀ H : Type*} [CommGroup G₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ContRepresentation ℂ G₀ H} (hR : R.IsUnitary) {φ : H}
    (hdense : Dense (Submodule.span ℂ (Set.range fun g : G₀ ↦ R g φ) : Set H))
    (hreal : ∀ g : G₀, (⟪φ, R g φ⟫_ℂ).im = 0)
    {T : H →L[ℂ] H}
    (hinter : ∀ g : G₀, T.comp (R g) = (invContRepresentation R g).comp T)
    (hφ : T φ = φ ∨ T φ = -φ) :
    IsGeneralizedWatsonTransform R (invContRepresentation R) T := by
  rcases hφ with hpos | hneg
  · obtain ⟨W, hW, _, huniq⟩ :=
      existsUnique_generalizedWatsonTransform_of_im_inner_eq_zero hR hdense hreal (Or.inl rfl)
    exact huniq T hinter (by simpa using hpos) ▸ hW
  · obtain ⟨W, hW, _, huniq⟩ :=
      existsUnique_generalizedWatsonTransform_of_im_inner_eq_zero hR hdense hreal (Or.inr rfl)
    exact huniq T hinter (by simpa using hneg) ▸ hW

/-- Unit-scalar uniqueness upgrade: if `T : H →L[ℂ] H` intertwines `R` with
`invContRepresentation R` and satisfies `T φ = ε • φ` with `‖ε‖ = 1` on a cyclic vector `φ` whose
diagonal matrix coefficients have zero imaginary part, then `T` belongs to `unitary (H →L[ℂ] H)`. -/
theorem mem_unitary_of_intertwining_of_im_inner_eq_zero
    {G₀ H : Type*} [CommGroup G₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ContRepresentation ℂ G₀ H} (hR : R.IsUnitary) {φ : H}
    (hdense : Dense (Submodule.span ℂ (Set.range fun g : G₀ ↦ R g φ) : Set H))
    (hreal : ∀ g : G₀, (⟪φ, R g φ⟫_ℂ).im = 0)
    {ε : ℂ} (hε : ‖ε‖ = 1) {T : H →L[ℂ] H}
    (hinter : ∀ g : G₀, T.comp (R g) = (invContRepresentation R g).comp T)
    (hφ : T φ = ε • φ) :
    T ∈ unitary (H →L[ℂ] H) := by
  obtain ⟨W, hmem, _, _, _, huniq⟩ :=
    existsUnique_unitary_intertwining_of_im_inner_eq_zero hR hdense hreal hε
  exact huniq T hinter hφ ▸ hmem

end Criterion

/-! ### Non-vacuity and sharpness on `EuclideanSpace ℂ (Fin 2)` -/

section NonVacuity

/-- The Pythagorean unit `(3 + 4i) / 5` on the complex unit circle. -/
private noncomputable def pythagoreanUnit : ℂ :=
  3 / 5 + (4 / 5) * Complex.I

private lemma normSq_pythagoreanUnit : Complex.normSq pythagoreanUnit = 1 := by
  rw [pythagoreanUnit, Complex.normSq_apply]
  norm_num

private lemma norm_pythagoreanUnit : ‖pythagoreanUnit‖ = 1 := by
  rw [Complex.norm_def, normSq_pythagoreanUnit, Real.sqrt_one]

private lemma pythagoreanUnit_ne_zero : pythagoreanUnit ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_pythagoreanUnit]; exact one_ne_zero)

private lemma star_pythagoreanUnit : star pythagoreanUnit = pythagoreanUnit⁻¹ := by
  apply mul_right_cancel₀ pythagoreanUnit_ne_zero
  rw [inv_mul_cancel₀ pythagoreanUnit_ne_zero, Complex.star_def, Complex.conj_mul',
    norm_pythagoreanUnit]
  norm_num

private lemma star_zpow_pythagoreanUnit (n : ℤ) :
    star (pythagoreanUnit ^ n) = pythagoreanUnit ^ (-n) := by
  rw [star_zpow₀, star_pythagoreanUnit, inv_zpow']

private noncomputable def pythagoreanRotIsometry (n : ℤ) :
    EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toLinearMap :=
    { toFun v := !₂[pythagoreanUnit ^ n * v 0, pythagoreanUnit ^ (-n) * v 1]
      map_add' u v := by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' c v := by
        ext i
        fin_cases i <;> simp [mul_left_comm] }
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [norm_zpow, norm_pythagoreanUnit]

/-- Non-degenerate unitary continuous representation of `Multiplicative ℤ` on
`EuclideanSpace ℂ (Fin 2)` acting by opposite Pythagorean-unit rotations `(ζⁿ z₀, ζ⁻ⁿ z₁)` with
`ζ = (3 + 4i) / 5`. -/
noncomputable def pythagoreanRotRep :
    ContRepresentation ℂ (Multiplicative ℤ) (EuclideanSpace ℂ (Fin 2)) :=
  .ofMonoidHom
    { toFun g := (pythagoreanRotIsometry (Multiplicative.toAdd g)).toContinuousLinearMap
      map_one' := by
        ext v i
        fin_cases i <;> simp [pythagoreanRotIsometry]
      map_mul' g h := by
        ext v i
        fin_cases i <;>
          simp [pythagoreanRotIsometry, zpow_add₀ pythagoreanUnit_ne_zero, neg_add_rev, mul_assoc,
            add_comm] }

@[simp]
private lemma pythagoreanRotRep_apply (g : Multiplicative ℤ) (v : EuclideanSpace ℂ (Fin 2)) :
    pythagoreanRotRep g v =
      !₂[pythagoreanUnit ^ Multiplicative.toAdd g * v 0,
        pythagoreanUnit ^ (-Multiplicative.toAdd g) * v 1] := by
  rfl

/-- `pythagoreanRotRep` is a unitary representation of `Multiplicative ℤ` on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem isUnitary_pythagoreanRotRep : pythagoreanRotRep.IsUnitary := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  intro g v
  exact (pythagoreanRotIsometry (Multiplicative.toAdd g)).norm_map v

/-- `pythagoreanRotRep` is non-self-inverse: `invContRepresentation pythagoreanRotRep` differs
from `pythagoreanRotRep`. -/
theorem invContRepresentation_pythagoreanRotRep_ne_self :
    invContRepresentation pythagoreanRotRep ≠ pythagoreanRotRep := by
  intro h
  have hv := congrArg (fun π : ContRepresentation ℂ (Multiplicative ℤ) (EuclideanSpace ℂ (Fin 2)) ↦
    (π (Multiplicative.ofAdd 1) !₂[1, 0] 0).im) h
  have him : ((invContRepresentation pythagoreanRotRep) (Multiplicative.ofAdd 1) !₂[1, 0] 0).im ≠
      (pythagoreanRotRep (Multiplicative.ofAdd 1) !₂[1, 0] 0).im := by
    rw [invContRepresentation_apply, ← ofAdd_neg, pythagoreanRotRep_apply, pythagoreanRotRep_apply]
    simp only [toAdd_ofAdd, zpow_neg, zpow_one, ← star_pythagoreanUnit, Matrix.cons_val_zero,
      mul_one]
    norm_num [pythagoreanUnit, Complex.star_def]
  exact him hv

private lemma span_orbit_pythagoreanRotRep_eq_top {v₀ v₁ : ℂ} (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0) :
    Submodule.span ℂ
      (Set.range fun g : Multiplicative ℤ ↦ pythagoreanRotRep g !₂[v₀, v₁]) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hdiff : star pythagoreanUnit - pythagoreanUnit ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    norm_num [pythagoreanUnit, Complex.star_def] at him
  let u₀ : EuclideanSpace ℂ (Fin 2) := pythagoreanRotRep 1 !₂[v₀, v₁]
  let u₁ : EuclideanSpace ℂ (Fin 2) := pythagoreanRotRep (Multiplicative.ofAdd 1) !₂[v₀, v₁]
  have hu₀ : u₀ ∈ Submodule.span ℂ
      (Set.range fun g : Multiplicative ℤ ↦ pythagoreanRotRep g !₂[v₀, v₁]) :=
    Submodule.subset_span ⟨1, rfl⟩
  have hu₁ : u₁ ∈ Submodule.span ℂ
      (Set.range fun g : Multiplicative ℤ ↦ pythagoreanRotRep g !₂[v₀, v₁]) :=
    Submodule.subset_span ⟨Multiplicative.ofAdd 1, rfl⟩
  let a : ℂ := (w 0 / v₀ * star pythagoreanUnit - w 1 / v₁ * pythagoreanUnit) /
    (star pythagoreanUnit - pythagoreanUnit)
  let b : ℂ := (w 1 / v₁ - w 0 / v₀) /
    (star pythagoreanUnit - pythagoreanUnit)
  have hw : a • u₀ + b • u₁ = w := by
    ext i
    revert i
    rw [Fin.forall_fin_two]
    constructor
    · change a * u₀ 0 + b * u₁ 0 = w 0
      simp only [a, b, u₀, u₁, pythagoreanRotRep_apply, toAdd_one, toAdd_ofAdd, zpow_zero,
        zpow_one, one_mul, WithLp.ofLp_toLp, Matrix.cons_val_zero]
      field_simp [hv₀, hv₁, hdiff]
      ring
    · change a * u₀ 1 + b * u₁ 1 = w 1
      simp only [a, b, u₀, u₁, pythagoreanRotRep_apply, toAdd_one, toAdd_ofAdd, neg_zero,
        zpow_zero, zpow_neg, zpow_one, ← star_pythagoreanUnit, one_mul, WithLp.ofLp_toLp,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [hv₀, hv₁, hdiff]
      ring
  exact hw ▸ Submodule.add_mem _ (Submodule.smul_mem _ a hu₀) (Submodule.smul_mem _ b hu₁)

/-- Joint non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: the cyclic vector `!₂[1, 1]` for
`pythagoreanRotRep` satisfies all hypotheses of
`existsUnique_generalizedWatsonTransform_of_im_inner_eq_zero`, yielding a unique generalized Watson
transform between the distinct representations `pythagoreanRotRep` and
`invContRepresentation pythagoreanRotRep` fixing `!₂[1, 1]`. -/
theorem exists_generalizedWatsonTransform_pythagoreanRotRep :
    ∃ W : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsGeneralizedWatsonTransform pythagoreanRotRep
        (invContRepresentation pythagoreanRotRep) W ∧
      W !₂[1, 1] = !₂[1, 1] := by
  have hdense : Dense (Submodule.span ℂ
      (Set.range fun g : Multiplicative ℤ ↦ pythagoreanRotRep g !₂[(1 : ℂ), 1]) :
      Set (EuclideanSpace ℂ (Fin 2))) := by
    rw [span_orbit_pythagoreanRotRep_eq_top one_ne_zero one_ne_zero]
    exact dense_univ
  have hreal (g : Multiplicative ℤ) :
      (⟪!₂[(1 : ℂ), 1], pythagoreanRotRep g !₂[1, 1]⟫_ℂ).im = 0 := by
    rw [pythagoreanRotRep_apply, EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.star_apply, star_one, mul_one]
    rw [← star_zpow_pythagoreanUnit, Complex.star_def, Complex.add_im, Complex.conj_im,
      add_neg_cancel]
  obtain ⟨W, hW, hWφ, -⟩ :=
    existsUnique_generalizedWatsonTransform_of_im_inner_eq_zero
      isUnitary_pythagoreanRotRep hdense hreal (Or.inl rfl)
  exact ⟨W, hW, by simpa using hWφ⟩

/-- Sharpness witness on `EuclideanSpace ℂ (Fin 2)`: although `!₂[1, 2]` is also a cyclic vector
for `pythagoreanRotRep` with dense orbit span, its diagonal matrix coefficient at
`Multiplicative.ofAdd 1` has nonzero imaginary part, so no generalized Watson transform
intertwining `pythagoreanRotRep` with `invContRepresentation pythagoreanRotRep` sends `!₂[1, 2]`
to `±!₂[1, 2]`. -/
theorem not_exists_generalizedWatsonTransform_pythagoreanRotRep_asymmetric :
    ¬ ∃ W : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsGeneralizedWatsonTransform pythagoreanRotRep
        (invContRepresentation pythagoreanRotRep) W ∧
      (W !₂[1, 2] = !₂[1, 2] ∨ W !₂[1, 2] = -!₂[1, 2]) := by
  have hdense : Dense (Submodule.span ℂ
      (Set.range fun g : Multiplicative ℤ ↦ pythagoreanRotRep g !₂[(1 : ℂ), 2]) :
      Set (EuclideanSpace ℂ (Fin 2))) := by
    rw [span_orbit_pythagoreanRotRep_eq_top one_ne_zero two_ne_zero]
    exact dense_univ
  rw [exists_isGeneralizedWatsonTransform_iff_im_inner_eq_zero isUnitary_pythagoreanRotRep hdense]
  intro hall
  have h1 := hall (Multiplicative.ofAdd 1)
  rw [pythagoreanRotRep_apply, EuclideanSpace.inner_toLp_toLp] at h1
  simp only [toAdd_ofAdd, zpow_one, zpow_neg, ← star_pythagoreanUnit, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, star_one, star_ofNat, mul_one] at h1
  norm_num [pythagoreanUnit, Complex.star_def] at h1

end NonVacuity

end Papers.arxiv_1901_06004
