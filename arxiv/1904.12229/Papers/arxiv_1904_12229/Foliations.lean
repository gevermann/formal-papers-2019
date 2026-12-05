module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Rodríguez Peña, "The Poincar\'e
   Problem for foliations on Compact Toric Orbifolds", arXiv:1904.12229v2,
   https://arxiv.org/abs/1904.12229. Original paper copyright (c) 2019-2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Toric.CoxEuler
public import PaperLib.AlgebraicGeometry.Toric.CoxQuotient.Basic
public import PaperLib.AlgebraicGeometry.Toric.CoxQuotient.Geometry
public import PaperLib.AlgebraicGeometry.Toric.CoxRing
public import PaperLib.AlgebraicGeometry.Toric.InvariantDivisor
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Quasi-Smooth Hypersurfaces and One-Dimensional Foliations on Toric Varieties

This module formalizes the foundational definitions and structural results on quasi-smooth and
strongly quasi-smooth toric hypersurfaces, quasi-homogeneous vector fields, one-dimensional toric
foliations, foliation-invariant hypersurfaces, foliation singular loci, and the rational function
field of a toric variety in Cox homogeneous coordinates.

## Main declarations

- **Quasi-smooth and strongly quasi-smooth hypersurfaces**:
  - `Papers.arxiv_1904_12229.IsQuasiSmoothHypersurface`: absence of common zeros of `f` and all
    partial derivatives `∂f/∂x_ρ` inside the Cox regular locus `Φ.coxRegularOpen ℂ`.
  - `Papers.arxiv_1904_12229.IsStronglyQuasiSmoothHypersurface`: absence of common zeros of `f`
    and all partial derivatives `∂f/∂x_ρ` away from `0 : Φ.Ray → ℂ`.
  - `Papers.arxiv_1904_12229.IsStronglyQuasiSmoothHypersurface.isQuasiSmoothHypersurface`:
    strongly quasi-smooth hypersurfaces on complete fans are quasi-smooth.
  - `Papers.arxiv_1904_12229.IsQuasiSmoothHypersurface.slice_singularLocus_eq_empty`: chart
    slice smoothness on every full-dimensional simplicial cone via
    `TauCeti.Toric.Fan.coxChartSingularLocus_eq_empty_iff_slice`.
  - `Papers.arxiv_1904_12229.IsStronglyQuasiSmoothHypersurface.eq_zero_of_forall_pderiv_eq_zero`:
    common zeros of all partial derivatives of a non-constant homogeneous strongly quasi-smooth
    polynomial on a complete fan reduce to `{0}` via Generalized Euler's Formula.
- **Quasi-homogeneous vector fields and toric foliations**:
  - `Papers.arxiv_1904_12229.QuasiHomogeneousVectorField`: polynomial vector fields
    `∑ ρ, P_ρ ∂/∂x_ρ` with `deg(P_ρ) = δ + [D_ρ]`, equipped with `toDerivation`, `AddCommGroup`,
    and `Module ℂ` structures.
  - `Papers.arxiv_1904_12229.ToricFoliation` and
    `Papers.arxiv_1904_12229.ToricFoliation.IsNontrivial`: quotient of degree-`δ`
    quasi-homogeneous vector fields by the Euler kernel `Φ.radialModule ℂ` (`S · Lie(G)`).
- **Invariance, singular locus, and rational functions**:
  - `Papers.arxiv_1904_12229.IsFoliationInvariantHypersurface` and
    `Papers.arxiv_1904_12229.isFoliationInvariantHypersurface_iff_of_sub_mem_radialModule`:
    invariance `X(f) = g · f` of homogeneous hypersurfaces and independence of the representative
    modulo `Φ.radialModule ℂ`.
  - `Papers.arxiv_1904_12229.toricFoliationSingularLocus` and
    `Papers.arxiv_1904_12229.toricFoliationSingularLocus_eq_of_sub_mem_radialModule`:
    foliation singular locus `Sing(ℱ)` inside `Φ.CoxQuotient ℂ` and well-definedness modulo
    `Φ.radialModule ℂ`.
  - `Papers.arxiv_1904_12229.homogeneousRatioSet` and
    `Papers.arxiv_1904_12229.toricRationalFunctionSubfield`: the homogeneous ratio set
    `\widetilde{K}(ℙ_Δ)` and the subfield `K(ℙ_Δ)` of equal-degree homogeneous ratios in
    `FractionRing (Φ.CoxRing ℂ)`.

## Formalization Notes

Compiled source `main.tex` (`arXiv:1904.12229v2`):
- Section 2.3 (lines 381–423): `IsQuasiSmoothHypersurface`, `homogeneousRatioSet`,
  `toricRationalFunctionSubfield`.
- Section 3 (`One-dimensional foliations`, lines 539–603): `QuasiHomogeneousVectorField`,
  `ToricFoliation`, `ToricFoliation.IsNontrivial`, `toricFoliationSingularLocus`,
  `IsFoliationInvariantHypersurface`.
- Section 4 (`Poincaré problem`, Definition 4.1, line 661): `IsStronglyQuasiSmoothHypersurface`,
  `IsStronglyQuasiSmoothHypersurface.isQuasiSmoothHypersurface`,
  `IsStronglyQuasiSmoothHypersurface.eq_zero_of_forall_pderiv_eq_zero_of_eulerWeight_ne_zero`.
-/

public section

namespace Papers.arxiv_1904_12229

open TauCeti.Toric

/-! ### 1. Quasi-Smooth and Strongly Quasi-Smooth Hypersurfaces -/

section QuasiSmoothHypersurfaces

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- A Cox polynomial `f ∈ Φ.CoxRing ℂ` defines a *quasi-smooth hypersurface* `{f = 0}` if `f` and
all partial derivatives `∂f/∂x_ρ` have no common zero in `Φ.coxRegularOpen ℂ`. -/
def IsQuasiSmoothHypersurface (Φ : Fan i) (f : Φ.CoxRing ℂ) : Prop :=
  ∀ z ∈ Φ.coxRegularOpen ℂ, MvPolynomial.eval z f = 0 →
    ¬ ∀ ρ : Φ.Ray, MvPolynomial.eval z (MvPolynomial.pderiv ρ f) = 0

/-- Definitional unfolding of `IsQuasiSmoothHypersurface Φ f`. -/
theorem isQuasiSmoothHypersurface_def (Φ : Fan i) (f : Φ.CoxRing ℂ) :
    IsQuasiSmoothHypersurface Φ f ↔
      ∀ z ∈ Φ.coxRegularOpen ℂ, MvPolynomial.eval z f = 0 →
        ¬ ∀ ρ : Φ.Ray, MvPolynomial.eval z (MvPolynomial.pderiv ρ f) = 0 := Iff.rfl

/-- Negated-existential characterization of `IsQuasiSmoothHypersurface Φ f`. -/
theorem isQuasiSmoothHypersurface_iff (Φ : Fan i) (f : Φ.CoxRing ℂ) :
    IsQuasiSmoothHypersurface Φ f ↔
      ¬ ∃ z ∈ Φ.coxRegularOpen ℂ, MvPolynomial.eval z f = 0 ∧
        ∀ ρ : Φ.Ray, MvPolynomial.eval z (MvPolynomial.pderiv ρ f) = 0 := by
  simp only [isQuasiSmoothHypersurface_def, not_exists, not_and]

/-- A Cox polynomial `f ∈ Φ.CoxRing ℂ` defines a *strongly quasi-smooth hypersurface* `{f = 0}` if
the affine cone `{f = 0}` is smooth away from `0 : Φ.Ray → ℂ`, i.e., `f` and all partial
derivatives `∂f/∂x_ρ` have no common zero `z ≠ 0`. -/
def IsStronglyQuasiSmoothHypersurface (Φ : Fan i) (f : Φ.CoxRing ℂ) : Prop :=
  ∀ z : Φ.Ray → ℂ, z ≠ 0 → MvPolynomial.eval z f = 0 →
    ¬ ∀ ρ : Φ.Ray, MvPolynomial.eval z (MvPolynomial.pderiv ρ f) = 0

/-- Definitional unfolding of `IsStronglyQuasiSmoothHypersurface Φ f`. -/
theorem isStronglyQuasiSmoothHypersurface_def (Φ : Fan i) (f : Φ.CoxRing ℂ) :
    IsStronglyQuasiSmoothHypersurface Φ f ↔
      ∀ z : Φ.Ray → ℂ, z ≠ 0 → MvPolynomial.eval z f = 0 →
        ¬ ∀ ρ : Φ.Ray, MvPolynomial.eval z (MvPolynomial.pderiv ρ f) = 0 := Iff.rfl

/-- Negated-existential characterization of `IsStronglyQuasiSmoothHypersurface Φ f`. -/
theorem isStronglyQuasiSmoothHypersurface_iff (Φ : Fan i) (f : Φ.CoxRing ℂ) :
    IsStronglyQuasiSmoothHypersurface Φ f ↔
      ¬ ∃ z : Φ.Ray → ℂ, z ≠ 0 ∧ MvPolynomial.eval z f = 0 ∧
        ∀ ρ : Φ.Ray, MvPolynomial.eval z (MvPolynomial.pderiv ρ f) = 0 := by
  simp only [isStronglyQuasiSmoothHypersurface_def, not_exists, not_and]

/-- The origin `0 : Φ.Ray → ℂ` lies in `Φ.coxIrrelevantLocus ℂ` if and only if every cone of `Φ`
omits at least one ray of `Φ`. -/
theorem zero_mem_coxIrrelevantLocus_iff (Φ : Fan i) :
    (0 : Φ.Ray → ℂ) ∈ Φ.coxIrrelevantLocus ℂ ↔
      ∀ σ : Φ.cones, (Φ.complRayFinset σ).Nonempty := by
  rw [Φ.mem_coxIrrelevantLocus_iff_forall_cone_exists_ray]
  refine forall_congr' fun σ ↦ ⟨fun ⟨ρ, hρ, _⟩ ↦ ⟨ρ, (Φ.mem_complRayFinset σ ρ).2 hρ⟩, ?_⟩
  rintro ⟨ρ, hρ⟩
  exact ⟨ρ, (Φ.mem_complRayFinset σ ρ).1 hρ, rfl⟩

/-- On a complete fan `Φ` with at least one ray, `0 : Φ.Ray → ℂ` lies in
`Φ.coxIrrelevantLocus ℂ`. -/
theorem zero_mem_coxIrrelevantLocus_of_isComplete {Φ : Fan i} (hcomp : Φ.IsComplete)
    [Nonempty Φ.Ray] : (0 : Φ.Ray → ℂ) ∈ Φ.coxIrrelevantLocus ℂ := by
  rw [zero_mem_coxIrrelevantLocus_iff]
  intro σ
  by_contra hnot
  rw [Finset.not_nonempty_iff_eq_empty] at hnot
  have hall : ∀ ρ : Φ.Ray, ρ.toCone ≤ σ := fun ρ ↦ by
    by_contra hρ
    have hmem : ρ ∈ Φ.complRayFinset σ := (Φ.mem_complRayFinset σ ρ).2 hρ
    rw [hnot] at hmem
    exact Finset.notMem_empty ρ hmem
  obtain ⟨ρ₀⟩ := ‹Nonempty Φ.Ray›
  have hv₀ : i (Φ.rayGenerator ρ₀) ∈ σ.1 := hall ρ₀ (Φ.rayGenerator_mem ρ₀)
  obtain ⟨τ, hτ, hneg⟩ := Φ.isComplete_iff.1 hcomp (-i (Φ.rayGenerator ρ₀))
  have hτσ : (⟨τ, hτ⟩ : Φ.cones) ≤ σ := (Φ.forall_ray_le_iff_forall_le σ).1 hall ⟨τ, hτ⟩
  exact (Φ.isToricCone σ.2).salient (i (Φ.rayGenerator ρ₀)) hv₀
    (Φ.map_rayGenerator_ne_zero ρ₀) (hτσ hneg)

/-- Whenever `0 ∈ Φ.coxIrrelevantLocus ℂ`, every strongly quasi-smooth hypersurface is
quasi-smooth. -/
theorem IsStronglyQuasiSmoothHypersurface.isQuasiSmoothHypersurface_of_zero_mem {Φ : Fan i}
    {f : Φ.CoxRing ℂ} (h0 : (0 : Φ.Ray → ℂ) ∈ Φ.coxIrrelevantLocus ℂ)
    (hf : IsStronglyQuasiSmoothHypersurface Φ f) : IsQuasiSmoothHypersurface Φ f := by
  intro z hz hfz hpderiv
  have hz_ne : z ≠ 0 := fun hz0 ↦ (Φ.mem_coxRegularOpen_iff.1 hz) (hz0 ▸ h0)
  exact hf z hz_ne hfz hpderiv

/-- On a complete fan `Φ` with at least one ray, every strongly quasi-smooth hypersurface is
quasi-smooth. -/
theorem IsStronglyQuasiSmoothHypersurface.isQuasiSmoothHypersurface {Φ : Fan i}
    (hcomp : Φ.IsComplete) [Nonempty Φ.Ray] {f : Φ.CoxRing ℂ}
    (hf : IsStronglyQuasiSmoothHypersurface Φ f) : IsQuasiSmoothHypersurface Φ f :=
  hf.isQuasiSmoothHypersurface_of_zero_mem (zero_mem_coxIrrelevantLocus_of_isComplete hcomp)

/-- A Cox polynomial `f` is quasi-smooth if and only if its Jacobian singular locus is empty on
every basic Cox chart open `Φ.coxChartOpen ℂ σ`. -/
theorem isQuasiSmoothHypersurface_iff_forall_coxChartOpen (Φ : Fan i) (f : Φ.CoxRing ℂ) :
    IsQuasiSmoothHypersurface Φ f ↔
      ∀ σ : Φ.cones, {z ∈ Φ.coxChartOpen ℂ σ | MvPolynomial.eval z f = 0 ∧
        ∀ ρ : Φ.Ray, MvPolynomial.eval z (MvPolynomial.pderiv ρ f) = 0} = ∅ := by
  simp only [isQuasiSmoothHypersurface_def, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq,
    not_and, ← Φ.iUnion_coxChartOpen_eq_coxRegularOpen ℂ, Set.mem_iUnion]
  exact ⟨fun h σ z hz hfz hp ↦ h z ⟨σ, hz⟩ hfz hp, fun h z ⟨σ, hz⟩ hfz hp ↦ h σ z hz hfz hp⟩

/-- On every basic Cox chart open `Φ.coxChartOpen ℂ σ`, a quasi-smooth hypersurface has empty
Jacobian singular locus. -/
theorem IsQuasiSmoothHypersurface.coxChartSingularLocus_eq_empty {Φ : Fan i} {f : Φ.CoxRing ℂ}
    (hf : IsQuasiSmoothHypersurface Φ f) (σ : Φ.cones) :
    {z ∈ Φ.coxChartOpen ℂ σ | MvPolynomial.eval z f = 0 ∧
      ∀ ρ : Φ.Ray, MvPolynomial.eval z (MvPolynomial.pderiv ρ f) = 0} = ∅ :=
  (isQuasiSmoothHypersurface_iff_forall_coxChartOpen Φ f).1 hf σ

/-- **Chart Slice Smoothness**: on a simplicial fan `Φ`, if `f ∈ Φ.coxHomogeneousSubmodule ℂ α`
defines a quasi-smooth hypersurface, then for every full-dimensional cone `σ` of `Φ` its slice
`u ↦ f(extendByOne σ u)` has no common zero with the cone-ray partial derivatives
`∂f/∂x_ρ` (`ρ ∈ σ(1)`). -/
theorem IsQuasiSmoothHypersurface.slice_singularLocus_eq_empty {Φ : Fan i}
    (hsim : Φ.IsSimplicial) {α : Φ.ToricClassGroup} {f : Φ.CoxRing ℂ}
    (hhom : f ∈ Φ.coxHomogeneousSubmodule ℂ α) (hf : IsQuasiSmoothHypersurface Φ f)
    {σ : Φ.cones} (hdim : (Φ.coneRayFinset σ).card = Module.finrank ℝ V) :
    {u : Φ.coneRayFinset σ → ℂ | MvPolynomial.eval (Φ.extendByOne σ u) f = 0 ∧
      ∀ ρ : Φ.coneRayFinset σ,
        MvPolynomial.eval (Φ.extendByOne σ u) (MvPolynomial.pderiv ρ.1 f) = 0} = ∅ := by
  have hσ : σ.1.IsSimplicial := ((Φ.isSimplicial_iff.1 hsim) σ.1 σ.2).isSimplicial
  exact (Φ.coxChartSingularLocus_eq_empty_iff_slice hσ hdim hhom).1
    (hf.coxChartSingularLocus_eq_empty σ)

/-- **Jacobian Zero-Locus Theorem (given a nonvanishing Euler weight)**: if `f` is a strongly
quasi-smooth `α`-homogeneous polynomial and `a : Φ.Ray → ℂ` is a ray relation with
`Φ.eulerWeight a ha α ≠ 0`, then the only common zero of all partial derivatives `∂f/∂x_ρ` in
`Φ.Ray → ℂ` is `0`. -/
theorem IsStronglyQuasiSmoothHypersurface.eq_zero_of_forall_pderiv_eq_zero_of_eulerWeight_ne_zero
    {Φ : Fan i} {α : Φ.ToricClassGroup} {f : Φ.CoxRing ℂ}
    (hhom : f ∈ Φ.coxHomogeneousSubmodule ℂ α) (hf : IsStronglyQuasiSmoothHypersurface Φ f)
    {a : Φ.Ray → ℂ} (ha : Φ.IsRayRelation ℂ a) (hw : Φ.eulerWeight a ha α ≠ 0)
    {z : Φ.Ray → ℂ} (hp : ∀ ρ : Φ.Ray, MvPolynomial.eval z (MvPolynomial.pderiv ρ f) = 0) :
    z = 0 := by
  let _ := Fintype.ofFinite Φ.Ray
  have heuler := congrArg (MvPolynomial.eval z)
    (Φ.radialDerivation_eq_eulerWeight_smul a ha hhom)
  rw [Φ.radialDerivation_eq_sum_pderiv a f, map_sum,
    Finset.sum_eq_zero fun ρ _ ↦ by rw [map_mul, hp ρ, mul_zero],
    Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C] at heuler
  have hfz : MvPolynomial.eval z f = 0 :=
    (mul_eq_zero.1 heuler.symm).resolve_left hw
  by_contra hz0
  exact hf z hz0 hfz hp

/-- **Complete-Fan Jacobian Zero-Locus Theorem**: on a complete fan `Φ`, if
`f ∈ Φ.coxHomogeneousSubmodule ℂ α` is non-constant and strongly quasi-smooth, then the only
common zero of all partial derivatives `∂f/∂x_ρ` in `Φ.Ray → ℂ` is `0`. -/
theorem IsStronglyQuasiSmoothHypersurface.eq_zero_of_forall_pderiv_eq_zero {Φ : Fan i}
    (hcomp : Φ.IsComplete) {α : Φ.ToricClassGroup} {f : Φ.CoxRing ℂ}
    (hhom : f ∈ Φ.coxHomogeneousSubmodule ℂ α)
    (hf_nc : f ∉ Set.range (MvPolynomial.C : ℂ → Φ.CoxRing ℂ))
    (hf : IsStronglyQuasiSmoothHypersurface Φ f)
    {z : Φ.Ray → ℂ} (hp : ∀ ρ : Φ.Ray, MvPolynomial.eval z (MvPolynomial.pderiv ρ f) = 0) :
    z = 0 := by
  obtain ⟨a, ha, hw⟩ := hcomp.exists_int_rayRelation_eulerWeight_ne_zero hhom hf_nc
  exact hf.eq_zero_of_forall_pderiv_eq_zero_of_eulerWeight_ne_zero hhom (ha.intCast ℂ) hw hp

end QuasiSmoothHypersurfaces

/-! ### 2. Quasi-Homogeneous Vector Fields and One-Dimensional Toric Foliations -/

section ToricFoliations

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- A *quasi-homogeneous vector field* of class-group degree `δ : Φ.ToricClassGroup` on `Φ`,
represented in Cox homogeneous coordinates as `∑ ρ : Φ.Ray, coeff ρ • ∂/∂x_ρ` where each
coefficient `coeff ρ` is homogeneous of degree `δ + [D_ρ]`. -/
@[ext] structure QuasiHomogeneousVectorField (Φ : Fan i) (δ : Φ.ToricClassGroup) where
  /-- Polynomial coefficient `P_ρ` of `∂/∂x_ρ` in Cox coordinates. -/
  coeff : Φ.Ray → Φ.CoxRing ℂ
  /-- Homogeneity condition `deg(P_ρ) = δ + [D_ρ]` for every ray `ρ`. -/
  homogeneous : ∀ ρ : Φ.Ray, coeff ρ ∈ Φ.coxHomogeneousSubmodule ℂ (δ + Φ.coxRayWeight ρ)

namespace QuasiHomogeneousVectorField

/-- The `ℂ`-derivation `∑ ρ : Φ.Ray, X.coeff ρ • ∂/∂x_ρ` on `Φ.CoxRing ℂ` associated with a
quasi-homogeneous vector field `X`. -/
noncomputable def toDerivation {Φ : Fan i} {δ : Φ.ToricClassGroup}
    (X : QuasiHomogeneousVectorField Φ δ) :
    Derivation ℂ (Φ.CoxRing ℂ) (Φ.CoxRing ℂ) :=
  let _ := Fintype.ofFinite Φ.Ray
  ∑ ρ : Φ.Ray, X.coeff ρ • MvPolynomial.pderiv ρ

/-- Definitional unfolding of `QuasiHomogeneousVectorField.toDerivation`. -/
theorem toDerivation_def {Φ : Fan i} {δ : Φ.ToricClassGroup}
    (X : QuasiHomogeneousVectorField Φ δ) :
    X.toDerivation = (let _ := Fintype.ofFinite Φ.Ray
      ∑ ρ : Φ.Ray, X.coeff ρ • MvPolynomial.pderiv ρ) := (rfl)

/-- Action of `X.toDerivation` on a coordinate variable `MvPolynomial.X ρ`. -/
@[simp, grind =] theorem toDerivation_X {Φ : Fan i} {δ : Φ.ToricClassGroup}
    (X : QuasiHomogeneousVectorField Φ δ) (ρ : Φ.Ray) :
    X.toDerivation (MvPolynomial.X ρ) = X.coeff ρ := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  rw [toDerivation_def, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap,
    LinearMap.sum_apply, Finset.sum_eq_single ρ]
  · simp
  · intro ν _ hνρ
    simp [MvPolynomial.pderiv_X_of_ne hνρ.symm]
  · exact fun hnot ↦ (hnot (Finset.mem_univ ρ)).elim

/-- Pointwise evaluation `X.toDerivation f = ∑ ρ, X.coeff ρ * MvPolynomial.pderiv ρ f`. -/
theorem toDerivation_apply {Φ : Fan i} {δ : Φ.ToricClassGroup}
    (X : QuasiHomogeneousVectorField Φ δ) (f : Φ.CoxRing ℂ) :
    X.toDerivation f = (let _ := Fintype.ofFinite Φ.Ray
      ∑ ρ : Φ.Ray, X.coeff ρ * MvPolynomial.pderiv ρ f) := by
  let _ := Fintype.ofFinite Φ.Ray
  rw [toDerivation_def, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap,
    LinearMap.sum_apply]
  rfl

/-- `QuasiHomogeneousVectorField.toDerivation` is injective. -/
theorem toDerivation_injective {Φ : Fan i} {δ : Φ.ToricClassGroup} :
    Function.Injective (toDerivation (Φ := Φ) (δ := δ)) := by
  intro X Y h
  apply QuasiHomogeneousVectorField.ext
  funext ρ
  have hX := Derivation.congr_fun h (MvPolynomial.X ρ)
  rwa [toDerivation_X, toDerivation_X] at hX

/-- Two degree-`δ` quasi-homogeneous vector fields have equal derivations iff they are equal. -/
@[simp, grind =] theorem toDerivation_inj {Φ : Fan i} {δ : Φ.ToricClassGroup}
    {X Y : QuasiHomogeneousVectorField Φ δ} :
    X.toDerivation = Y.toDerivation ↔ X = Y :=
  toDerivation_injective.eq_iff

noncomputable instance instZero {Φ : Fan i} {δ : Φ.ToricClassGroup} :
    Zero (QuasiHomogeneousVectorField Φ δ) where
  zero := { coeff := 0, homogeneous := fun _ ↦ Submodule.zero_mem _ }

noncomputable instance instAdd {Φ : Fan i} {δ : Φ.ToricClassGroup} :
    Add (QuasiHomogeneousVectorField Φ δ) where
  add X Y :=
    { coeff := X.coeff + Y.coeff
      homogeneous := fun ρ ↦ Submodule.add_mem _ (X.homogeneous ρ) (Y.homogeneous ρ) }

noncomputable instance instNeg {Φ : Fan i} {δ : Φ.ToricClassGroup} :
    Neg (QuasiHomogeneousVectorField Φ δ) where
  neg X :=
    { coeff := -X.coeff
      homogeneous := fun ρ ↦ Submodule.neg_mem _ (X.homogeneous ρ) }

noncomputable instance instSub {Φ : Fan i} {δ : Φ.ToricClassGroup} :
    Sub (QuasiHomogeneousVectorField Φ δ) where
  sub X Y :=
    { coeff := X.coeff - Y.coeff
      homogeneous := fun ρ ↦ Submodule.sub_mem _ (X.homogeneous ρ) (Y.homogeneous ρ) }

noncomputable instance instSMulComplex {Φ : Fan i} {δ : Φ.ToricClassGroup} :
    SMul ℂ (QuasiHomogeneousVectorField Φ δ) where
  smul c X :=
    { coeff := c • X.coeff
      homogeneous := fun ρ ↦ Submodule.smul_mem _ c (X.homogeneous ρ) }

@[simp, grind =] theorem zero_coeff {Φ : Fan i} {δ : Φ.ToricClassGroup} (ρ : Φ.Ray) :
    (0 : QuasiHomogeneousVectorField Φ δ).coeff ρ = 0 := (rfl)

@[simp, grind =] theorem add_coeff {Φ : Fan i} {δ : Φ.ToricClassGroup}
    (X Y : QuasiHomogeneousVectorField Φ δ) (ρ : Φ.Ray) :
    (X + Y).coeff ρ = X.coeff ρ + Y.coeff ρ := (rfl)

@[simp, grind =] theorem neg_coeff {Φ : Fan i} {δ : Φ.ToricClassGroup}
    (X : QuasiHomogeneousVectorField Φ δ) (ρ : Φ.Ray) :
    (-X).coeff ρ = -X.coeff ρ := (rfl)

@[simp, grind =] theorem sub_coeff {Φ : Fan i} {δ : Φ.ToricClassGroup}
    (X Y : QuasiHomogeneousVectorField Φ δ) (ρ : Φ.Ray) :
    (X - Y).coeff ρ = X.coeff ρ - Y.coeff ρ := (rfl)

@[simp, grind =] theorem smul_coeff {Φ : Fan i} {δ : Φ.ToricClassGroup} (c : ℂ)
    (X : QuasiHomogeneousVectorField Φ δ) (ρ : Φ.Ray) :
    (c • X).coeff ρ = c • X.coeff ρ := (rfl)

noncomputable instance instAddCommGroup {Φ : Fan i} {δ : Φ.ToricClassGroup} :
    AddCommGroup (QuasiHomogeneousVectorField Φ δ) where
  add_assoc _ _ _ := by apply QuasiHomogeneousVectorField.ext; funext ρ; simp [add_assoc]
  zero_add _ := by apply QuasiHomogeneousVectorField.ext; funext ρ; simp
  add_zero _ := by apply QuasiHomogeneousVectorField.ext; funext ρ; simp
  nsmul n X :=
    { coeff := n • X.coeff
      homogeneous := fun ρ ↦ by
        rw [← Nat.cast_smul_eq_nsmul ℂ]
        exact Submodule.smul_mem _ (n : ℂ) (X.homogeneous ρ) }
  nsmul_zero x := by
    apply QuasiHomogeneousVectorField.ext; funext ρ
    exact zero_smul ℕ (x.coeff ρ)
  nsmul_succ n x := by
    apply QuasiHomogeneousVectorField.ext; funext ρ
    exact succ_nsmul (x.coeff ρ) n
  zsmul z X :=
    { coeff := z • X.coeff
      homogeneous := fun ρ ↦ by
        rw [← Int.cast_smul_eq_zsmul ℂ]
        exact Submodule.smul_mem _ (z : ℂ) (X.homogeneous ρ) }
  zsmul_zero' x := by
    apply QuasiHomogeneousVectorField.ext; funext ρ
    exact zero_smul ℤ (x.coeff ρ)
  zsmul_succ' n x := by
    apply QuasiHomogeneousVectorField.ext; funext ρ
    change ((n + 1 : ℕ) : ℤ) • x.coeff ρ = (n : ℤ) • x.coeff ρ + x.coeff ρ
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    apply QuasiHomogeneousVectorField.ext; funext ρ
    change Int.negSucc n • x.coeff ρ = -(((n + 1 : ℕ) : ℤ) • x.coeff ρ)
    rw [Int.negSucc_eq, neg_smul, Nat.cast_add, Nat.cast_one]
  neg_add_cancel _ := by apply QuasiHomogeneousVectorField.ext; funext ρ; simp
  add_comm _ _ := by apply QuasiHomogeneousVectorField.ext; funext ρ; simp [add_comm]
  sub_eq_add_neg _ _ := by apply QuasiHomogeneousVectorField.ext; funext ρ; simp [sub_eq_add_neg]

noncomputable instance instModuleComplex {Φ : Fan i} {δ : Φ.ToricClassGroup} :
    Module ℂ (QuasiHomogeneousVectorField Φ δ) where
  one_smul _ := by apply QuasiHomogeneousVectorField.ext; funext ρ; simp
  mul_smul _ _ _ := by apply QuasiHomogeneousVectorField.ext; funext ρ; simp [mul_smul]
  smul_zero _ := by apply QuasiHomogeneousVectorField.ext; funext ρ; simp
  smul_add _ _ _ := by apply QuasiHomogeneousVectorField.ext; funext ρ; simp [smul_add]
  add_smul _ _ _ := by apply QuasiHomogeneousVectorField.ext; funext ρ; simp [add_smul]
  zero_smul _ := by apply QuasiHomogeneousVectorField.ext; funext ρ; simp

@[simp, grind =] theorem toDerivation_zero (Φ : Fan i) (δ : Φ.ToricClassGroup) :
    (0 : QuasiHomogeneousVectorField Φ δ).toDerivation = 0 := by
  apply MvPolynomial.derivation_ext; intro ρ; simp

@[simp, grind =] theorem toDerivation_add {Φ : Fan i} {δ : Φ.ToricClassGroup}
    (X Y : QuasiHomogeneousVectorField Φ δ) :
    (X + Y).toDerivation = X.toDerivation + Y.toDerivation := by
  apply MvPolynomial.derivation_ext; intro ρ; simp

@[simp, grind =] theorem toDerivation_neg {Φ : Fan i} {δ : Φ.ToricClassGroup}
    (X : QuasiHomogeneousVectorField Φ δ) :
    (-X).toDerivation = -X.toDerivation := by
  apply MvPolynomial.derivation_ext; intro ρ; simp

@[simp, grind =] theorem toDerivation_sub {Φ : Fan i} {δ : Φ.ToricClassGroup}
    (X Y : QuasiHomogeneousVectorField Φ δ) :
    (X - Y).toDerivation = X.toDerivation - Y.toDerivation := by
  apply MvPolynomial.derivation_ext; intro ρ; simp

@[simp, grind =] theorem toDerivation_smul {Φ : Fan i} {δ : Φ.ToricClassGroup} (c : ℂ)
    (X : QuasiHomogeneousVectorField Φ δ) :
    (c • X).toDerivation = c • X.toDerivation := by
  apply MvPolynomial.derivation_ext; intro ρ; simp

/-- `QuasiHomogeneousVectorField.toDerivation` bundled as a `ℂ`-linear map. -/
noncomputable def toDerivationLinearMap (Φ : Fan i) (δ : Φ.ToricClassGroup) :
    QuasiHomogeneousVectorField Φ δ →ₗ[ℂ] Derivation ℂ (Φ.CoxRing ℂ) (Φ.CoxRing ℂ) where
  toFun := toDerivation
  map_add' := toDerivation_add
  map_smul' := toDerivation_smul

@[simp, grind =] theorem toDerivationLinearMap_apply (Φ : Fan i) (δ : Φ.ToricClassGroup)
    (X : QuasiHomogeneousVectorField Φ δ) :
    toDerivationLinearMap Φ δ X = X.toDerivation := (rfl)

/-- Every ray relation `a : Φ.Ray → ℂ` defines a degree-`0` quasi-homogeneous vector field whose
derivation is `Φ.radialDerivation a`. -/
noncomputable def ofRadialDerivation (Φ : Fan i) (a : Φ.Ray → ℂ) :
    QuasiHomogeneousVectorField Φ 0 where
  coeff ρ := a ρ • MvPolynomial.X ρ
  homogeneous ρ := by
    rw [zero_add, Φ.coxRayWeight_apply]
    exact Submodule.smul_mem _ (a ρ) (Φ.X_mem_coxHomogeneousSubmodule ℂ ρ)

@[simp, grind =] theorem ofRadialDerivation_coeff (Φ : Fan i) (a : Φ.Ray → ℂ) (ρ : Φ.Ray) :
    (ofRadialDerivation Φ a).coeff ρ = a ρ • MvPolynomial.X ρ := (rfl)

@[simp, grind =] theorem toDerivation_ofRadialDerivation (Φ : Fan i) (a : Φ.Ray → ℂ) :
    (ofRadialDerivation Φ a).toDerivation = Φ.radialDerivation a := by
  apply MvPolynomial.derivation_ext; intro ρ; simp

end QuasiHomogeneousVectorField

/-- The `ℂ`-submodule of degree-`δ` quasi-homogeneous vector fields whose derivations lie in the
Euler kernel `Φ.radialModule ℂ` (`S · Lie(G)`). -/
noncomputable def radialVectorFieldSubmodule (Φ : Fan i) (δ : Φ.ToricClassGroup) :
    Submodule ℂ (QuasiHomogeneousVectorField Φ δ) :=
  ((Φ.radialModule ℂ).restrictScalars ℂ).comap
    (QuasiHomogeneousVectorField.toDerivationLinearMap Φ δ)

@[simp, grind =] theorem mem_radialVectorFieldSubmodule_iff (Φ : Fan i)
    {δ : Φ.ToricClassGroup} {X : QuasiHomogeneousVectorField Φ δ} :
    X ∈ radialVectorFieldSubmodule Φ δ ↔ X.toDerivation ∈ Φ.radialModule ℂ := Iff.rfl

/-- A *one-dimensional toric foliation* of degree `δ : Φ.ToricClassGroup` on `Φ`: an equivalence
class of degree-`δ` quasi-homogeneous vector fields modulo the Euler sequence kernel
`Φ.radialModule ℂ`. -/
@[expose] def ToricFoliation (Φ : Fan i) (δ : Φ.ToricClassGroup) : Type _ :=
  QuasiHomogeneousVectorField Φ δ ⧸ radialVectorFieldSubmodule Φ δ

noncomputable instance instAddCommGroupToricFoliation (Φ : Fan i) (δ : Φ.ToricClassGroup) :
    AddCommGroup (ToricFoliation Φ δ) :=
  inferInstanceAs
    (AddCommGroup (QuasiHomogeneousVectorField Φ δ ⧸ radialVectorFieldSubmodule Φ δ))

noncomputable instance instModuleComplexToricFoliation (Φ : Fan i) (δ : Φ.ToricClassGroup) :
    Module ℂ (ToricFoliation Φ δ) :=
  inferInstanceAs
    (Module ℂ (QuasiHomogeneousVectorField Φ δ ⧸ radialVectorFieldSubmodule Φ δ))

/-- Two quasi-homogeneous vector fields define the same toric foliation if and only if the
difference of their derivations belongs to `Φ.radialModule ℂ`. -/
theorem toricFoliation_mk_eq_iff {Φ : Fan i} {δ : Φ.ToricClassGroup}
    (X Y : QuasiHomogeneousVectorField Φ δ) :
    (⟦X⟧ : ToricFoliation Φ δ) = ⟦Y⟧ ↔ X.toDerivation - Y.toDerivation ∈ Φ.radialModule ℂ := by
  change Submodule.Quotient.mk X = Submodule.Quotient.mk Y ↔ _
  rw [Submodule.Quotient.eq, mem_radialVectorFieldSubmodule_iff,
    QuasiHomogeneousVectorField.toDerivation_sub]

/-- A toric foliation `ℱ : ToricFoliation Φ δ` is *nontrivial* if it is represented by a
quasi-homogeneous vector field `X` whose derivation does not lie in `Φ.radialModule ℂ`. -/
def ToricFoliation.IsNontrivial {Φ : Fan i} {δ : Φ.ToricClassGroup}
    (ℱ : ToricFoliation Φ δ) : Prop :=
  ∃ X : QuasiHomogeneousVectorField Φ δ, ⟦X⟧ = ℱ ∧ X.toDerivation ∉ Φ.radialModule ℂ

/-- Definitional unfolding of `ToricFoliation.IsNontrivial`. -/
theorem ToricFoliation.isNontrivial_def {Φ : Fan i} {δ : Φ.ToricClassGroup}
    (ℱ : ToricFoliation Φ δ) :
    ℱ.IsNontrivial ↔
      ∃ X : QuasiHomogeneousVectorField Φ δ, ⟦X⟧ = ℱ ∧ X.toDerivation ∉ Φ.radialModule ℂ :=
  Iff.rfl

/-- A class `⟦X⟧ : ToricFoliation Φ δ` is nontrivial if and only if
`X.toDerivation ∉ Φ.radialModule ℂ`. -/
@[simp, grind =] theorem ToricFoliation.isNontrivial_mk_iff {Φ : Fan i} {δ : Φ.ToricClassGroup}
    (X : QuasiHomogeneousVectorField Φ δ) :
    ToricFoliation.IsNontrivial (⟦X⟧ : ToricFoliation Φ δ) ↔
      X.toDerivation ∉ Φ.radialModule ℂ := by
  refine ⟨?_, fun hX ↦ ⟨X, rfl, hX⟩⟩
  rintro ⟨Y, hYX, hY⟩ hX
  have hsub : Y.toDerivation - X.toDerivation ∈ Φ.radialModule ℂ :=
    (toricFoliation_mk_eq_iff Y X).1 hYX
  have hY' : Y.toDerivation ∈ Φ.radialModule ℂ := by
    simpa using (Φ.radialModule ℂ).add_mem hsub hX
  exact hY hY'

/-- A toric foliation `ℱ : ToricFoliation Φ δ` is nontrivial if and only if `ℱ ≠ 0`. -/
theorem ToricFoliation.isNontrivial_iff_ne_zero {Φ : Fan i} {δ : Φ.ToricClassGroup}
    (ℱ : ToricFoliation Φ δ) : ℱ.IsNontrivial ↔ ℱ ≠ 0 := by
  induction ℱ using Quotient.inductionOn' with | h X =>
  change ToricFoliation.IsNontrivial (⟦X⟧ : ToricFoliation Φ δ) ↔ Submodule.Quotient.mk X ≠ 0
  rw [ToricFoliation.isNontrivial_mk_iff, ne_eq, Submodule.Quotient.mk_eq_zero,
    mem_radialVectorFieldSubmodule_iff]

/-- Any ray relation `ha : Φ.IsRayRelation ℂ a` induces a trivial degree-`0` toric foliation. -/
theorem not_isNontrivial_mk_ofRadialDerivation {Φ : Fan i} {a : Φ.Ray → ℂ}
    (ha : Φ.IsRayRelation ℂ a) :
    ¬ ToricFoliation.IsNontrivial
      (⟦QuasiHomogeneousVectorField.ofRadialDerivation Φ a⟧ : ToricFoliation Φ 0) := by
  rw [ToricFoliation.isNontrivial_mk_iff, not_not,
    QuasiHomogeneousVectorField.toDerivation_ofRadialDerivation]
  exact Φ.radialDerivation_mem_radialModule ha

end ToricFoliations

/-! ### 3. Invariant Hypersurfaces, Foliation Singular Locus, and Rational Function Field -/

section InvarianceSingularLocusAndRationalFunctions

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- A hypersurface `{f = 0}` is *invariant* under a quasi-homogeneous vector field `X` if
`X.toDerivation f = g * f` for some Cox polynomial `g : Φ.CoxRing ℂ`. -/
def IsFoliationInvariantHypersurface (Φ : Fan i) {δ : Φ.ToricClassGroup}
    (X : QuasiHomogeneousVectorField Φ δ) (f : Φ.CoxRing ℂ) : Prop :=
  ∃ g : Φ.CoxRing ℂ, X.toDerivation f = g * f

/-- Definitional unfolding of `IsFoliationInvariantHypersurface Φ X f`. -/
theorem isFoliationInvariantHypersurface_def (Φ : Fan i) {δ : Φ.ToricClassGroup}
    (X : QuasiHomogeneousVectorField Φ δ) (f : Φ.CoxRing ℂ) :
    IsFoliationInvariantHypersurface Φ X f ↔ ∃ g : Φ.CoxRing ℂ, X.toDerivation f = g * f :=
  Iff.rfl

/-- Every derivation `D ∈ Φ.radialModule ℂ` acts on any homogeneous polynomial
`f ∈ Φ.coxHomogeneousSubmodule ℂ α` as multiplication by some polynomial `h : Φ.CoxRing ℂ`. -/
theorem exists_mul_eq_of_mem_radialModule {Φ : Fan i} {α : Φ.ToricClassGroup}
    {f : Φ.CoxRing ℂ} (hf : f ∈ Φ.coxHomogeneousSubmodule ℂ α)
    {D : Derivation ℂ (Φ.CoxRing ℂ) (Φ.CoxRing ℂ)} (hD : D ∈ Φ.radialModule ℂ) :
    ∃ h : Φ.CoxRing ℂ, D f = h * f := by
  rw [Φ.radialModule_def] at hD
  refine Submodule.span_induction ?_ ⟨0, by simp⟩
    (fun D₁ D₂ _ _ ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₁ + h₂, by simp [hh₁, hh₂, add_mul]⟩)
    (fun p D _ ⟨h, hh⟩ ↦ ⟨p * h, by simp [hh, mul_assoc]⟩) hD
  intro R hR
  obtain ⟨a, ha, rfl⟩ := Φ.mem_lieAlgebraSpan_iff.1 hR
  refine ⟨MvPolynomial.C (Φ.eulerWeight a ha α), ?_⟩
  rw [Φ.radialDerivation_eq_eulerWeight_smul a ha hf, Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- Invariance of a homogeneous hypersurface `{f = 0}` depends only on the equivalence class of
`X` modulo `Φ.radialModule ℂ`. -/
theorem isFoliationInvariantHypersurface_iff_of_sub_mem_radialModule {Φ : Fan i}
    {δ : Φ.ToricClassGroup} {X Y : QuasiHomogeneousVectorField Φ δ}
    (hsub : X.toDerivation - Y.toDerivation ∈ Φ.radialModule ℂ)
    {α : Φ.ToricClassGroup} {f : Φ.CoxRing ℂ} (hf : f ∈ Φ.coxHomogeneousSubmodule ℂ α) :
    IsFoliationInvariantHypersurface Φ X f ↔ IsFoliationInvariantHypersurface Φ Y f := by
  obtain ⟨h, hh⟩ := exists_mul_eq_of_mem_radialModule hf hsub
  rw [sub_apply, sub_eq_iff_eq_add] at hh
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g - h, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g + h, ?_⟩⟩
  · rw [hh, add_comm] at hg
    rw [eq_sub_of_add_eq hg, sub_mul]
  · rw [hh, hg, add_mul, add_comm]

/-- A homogeneous hypersurface `{f = 0}` is *invariant* under a toric foliation `ℱ` if it is
invariant under every (equivalently, some) representative quasi-homogeneous vector field of `ℱ`. -/
def IsFoliationInvariantByFoliation (Φ : Fan i) {δ : Φ.ToricClassGroup}
    (ℱ : ToricFoliation Φ δ) (f : Φ.CoxRing ℂ) : Prop :=
  ∀ X : QuasiHomogeneousVectorField Φ δ, ⟦X⟧ = ℱ → IsFoliationInvariantHypersurface Φ X f

/-- For a homogeneous polynomial `f ∈ Φ.coxHomogeneousSubmodule ℂ α`, invariance under `⟦X⟧`
coincides with `IsFoliationInvariantHypersurface Φ X f`. -/
theorem isFoliationInvariantByFoliation_mk_iff {Φ : Fan i} {δ : Φ.ToricClassGroup}
    (X : QuasiHomogeneousVectorField Φ δ) {α : Φ.ToricClassGroup} {f : Φ.CoxRing ℂ}
    (hf : f ∈ Φ.coxHomogeneousSubmodule ℂ α) :
    IsFoliationInvariantByFoliation Φ (⟦X⟧ : ToricFoliation Φ δ) f ↔
      IsFoliationInvariantHypersurface Φ X f := by
  refine ⟨fun h ↦ h X rfl, fun hX Y hYX ↦ ?_⟩
  exact (isFoliationInvariantHypersurface_iff_of_sub_mem_radialModule
    ((toricFoliation_mk_eq_iff Y X).1 hYX) hf).2 hX

/-- The singular locus `Sing(ℱ) ⊆ Φ.CoxQuotient ℂ` of the foliation defined by a quasi-homogeneous
vector field `X`, given as the quotient image of points `z ∈ Φ.coxRegularOpen ℂ` where the
coordinate vector of `X` lies in the evaluation of `Φ.lieAlgebraSpan ℂ` at `z`. -/
noncomputable def toricFoliationSingularLocus (Φ : Fan i) {δ : Φ.ToricClassGroup}
    (X : QuasiHomogeneousVectorField Φ δ) : Set (Φ.CoxQuotient ℂ) :=
  Quotient.mk'' '' {z : Φ.coxRegularOpen ℂ | ∃ R ∈ Φ.lieAlgebraSpan ℂ,
    ∀ ρ : Φ.Ray, MvPolynomial.eval z.1 (R (MvPolynomial.X ρ)) = MvPolynomial.eval z.1 (X.coeff ρ)}

/-- Definitional unfolding of `toricFoliationSingularLocus Φ X`. -/
theorem toricFoliationSingularLocus_def (Φ : Fan i) {δ : Φ.ToricClassGroup}
    (X : QuasiHomogeneousVectorField Φ δ) :
    toricFoliationSingularLocus Φ X =
      Quotient.mk'' '' {z : Φ.coxRegularOpen ℂ | ∃ R ∈ Φ.lieAlgebraSpan ℂ,
        ∀ ρ : Φ.Ray,
          MvPolynomial.eval z.1 (R (MvPolynomial.X ρ)) = MvPolynomial.eval z.1 (X.coeff ρ)} :=
  (rfl)

/-- Membership criterion for `toricFoliationSingularLocus Φ X`. -/
theorem mem_toricFoliationSingularLocus_iff (Φ : Fan i) {δ : Φ.ToricClassGroup}
    (X : QuasiHomogeneousVectorField Φ δ) (q : Φ.CoxQuotient ℂ) :
    q ∈ toricFoliationSingularLocus Φ X ↔
      ∃ (z : Φ.coxRegularOpen ℂ) (R : Derivation ℂ (Φ.CoxRing ℂ) (Φ.CoxRing ℂ)),
        R ∈ Φ.lieAlgebraSpan ℂ ∧
        (∀ ρ : Φ.Ray,
          MvPolynomial.eval z.1 (R (MvPolynomial.X ρ)) = MvPolynomial.eval z.1 (X.coeff ρ)) ∧
        Quotient.mk'' z = q := by
  simp only [toricFoliationSingularLocus_def]
  exact ⟨fun ⟨z, ⟨R, hR, hEval⟩, hq⟩ ↦ ⟨z, R, hR, hEval, hq⟩,
    fun ⟨z, R, hR, hEval, hq⟩ ↦ ⟨z, ⟨R, hR, hEval⟩, hq⟩⟩

private theorem exists_lieAlgebraSpan_eval_eq_of_mem_radialModule {Φ : Fan i}
    {D : Derivation ℂ (Φ.CoxRing ℂ) (Φ.CoxRing ℂ)} (hD : D ∈ Φ.radialModule ℂ)
    (z : Φ.Ray → ℂ) :
    ∃ R ∈ Φ.lieAlgebraSpan ℂ,
      ∀ ρ : Φ.Ray, MvPolynomial.eval z (R (MvPolynomial.X ρ)) =
        MvPolynomial.eval z (D (MvPolynomial.X ρ)) := by
  rw [Φ.radialModule_def] at hD
  refine Submodule.span_induction ?_ ⟨0, Submodule.zero_mem _, fun _ ↦ by simp⟩
    (fun D₁ D₂ _ _ ⟨R₁, hR₁, h1⟩ ⟨R₂, hR₂, h2⟩ ↦
      ⟨R₁ + R₂, Submodule.add_mem _ hR₁ hR₂, fun ρ ↦ by simp [h1 ρ, h2 ρ]⟩)
    (fun p D _ ⟨R, hR, h1⟩ ↦
      ⟨MvPolynomial.eval z p • R, Submodule.smul_mem _ _ hR, fun ρ ↦ by
        simp [Algebra.smul_def, MvPolynomial.algebraMap_eq, h1 ρ]⟩) hD
  intro R hR
  exact ⟨R, hR, fun _ ↦ rfl⟩

/-- The foliation singular locus `toricFoliationSingularLocus Φ X` is invariant under changing
`X` by an element of `Φ.radialModule ℂ`, hence depends only on the toric foliation `⟦X⟧`. -/
theorem toricFoliationSingularLocus_eq_of_sub_mem_radialModule {Φ : Fan i}
    {δ : Φ.ToricClassGroup} {X Y : QuasiHomogeneousVectorField Φ δ}
    (hsub : X.toDerivation - Y.toDerivation ∈ Φ.radialModule ℂ) :
    toricFoliationSingularLocus Φ X = toricFoliationSingularLocus Φ Y := by
  have hpoint : ∀ z : Φ.coxRegularOpen ℂ,
      (∃ R ∈ Φ.lieAlgebraSpan ℂ,
        ∀ ρ : Φ.Ray,
          MvPolynomial.eval z.1 (R (MvPolynomial.X ρ)) = MvPolynomial.eval z.1 (X.coeff ρ)) ↔
      (∃ R ∈ Φ.lieAlgebraSpan ℂ,
        ∀ ρ : Φ.Ray,
          MvPolynomial.eval z.1 (R (MvPolynomial.X ρ)) = MvPolynomial.eval z.1 (Y.coeff ρ)) := by
    intro z
    obtain ⟨R₀, hR₀, hEval₀⟩ := exists_lieAlgebraSpan_eval_eq_of_mem_radialModule hsub z.1
    refine ⟨fun ⟨R, hR, hEval⟩ ↦ ⟨R - R₀, Submodule.sub_mem _ hR hR₀, fun ρ ↦ ?_⟩,
      fun ⟨R, hR, hEval⟩ ↦ ⟨R + R₀, Submodule.add_mem _ hR hR₀, fun ρ ↦ ?_⟩⟩
    · have h0 := hEval₀ ρ
      simp only [sub_apply, QuasiHomogeneousVectorField.toDerivation_X, map_sub] at h0 ⊢
      rw [hEval ρ, h0]
      ring
    · have h0 := hEval₀ ρ
      simp only [add_apply, sub_apply, QuasiHomogeneousVectorField.toDerivation_X,
        map_add, map_sub] at h0 ⊢
      rw [hEval ρ, h0]
      ring
  ext q
  simp only [mem_toricFoliationSingularLocus_iff]
  exact exists_congr fun z ↦ by
    have hz := hpoint z
    constructor
    · rintro ⟨R, hR, hEval, hq⟩
      obtain ⟨R', hR', hEval'⟩ := hz.1 ⟨R, hR, hEval⟩
      exact ⟨R', hR', hEval', hq⟩
    · rintro ⟨R, hR, hEval, hq⟩
      obtain ⟨R', hR', hEval'⟩ := hz.2 ⟨R, hR, hEval⟩
      exact ⟨R', hR', hEval', hq⟩

/-- The set `\widetilde{K}(\mathbb{P}_\Delta)` of ratios `P / Q` of homogeneous polynomials
`P ∈ Φ.coxHomogeneousSubmodule ℂ α` and `Q ∈ Φ.coxHomogeneousSubmodule ℂ β` (`Q ≠ 0`) in
`FractionRing (Φ.CoxRing ℂ)`. -/
def homogeneousRatioSet (Φ : Fan i) : Set (FractionRing (Φ.CoxRing ℂ)) :=
  {x | ∃ (α β : Φ.ToricClassGroup) (P Q : Φ.CoxRing ℂ),
    P ∈ Φ.coxHomogeneousSubmodule ℂ α ∧ Q ∈ Φ.coxHomogeneousSubmodule ℂ β ∧ Q ≠ 0 ∧
      x = algebraMap (Φ.CoxRing ℂ) (FractionRing (Φ.CoxRing ℂ)) P /
        algebraMap (Φ.CoxRing ℂ) (FractionRing (Φ.CoxRing ℂ)) Q}

/-- Membership criterion for `homogeneousRatioSet Φ`. -/
theorem mem_homogeneousRatioSet_iff (Φ : Fan i) (x : FractionRing (Φ.CoxRing ℂ)) :
    x ∈ homogeneousRatioSet Φ ↔
      ∃ (α β : Φ.ToricClassGroup) (P Q : Φ.CoxRing ℂ),
        P ∈ Φ.coxHomogeneousSubmodule ℂ α ∧ Q ∈ Φ.coxHomogeneousSubmodule ℂ β ∧ Q ≠ 0 ∧
          x = algebraMap (Φ.CoxRing ℂ) (FractionRing (Φ.CoxRing ℂ)) P /
            algebraMap (Φ.CoxRing ℂ) (FractionRing (Φ.CoxRing ℂ)) Q := Iff.rfl

private theorem one_mem_coxHomogeneousSubmodule_zero (Φ : Fan i) :
    (1 : Φ.CoxRing ℂ) ∈ Φ.coxHomogeneousSubmodule ℂ 0 := by
  have hm := Φ.monomial_mem_coxHomogeneousSubmodule ℂ 0 (1 : ℂ)
  simpa only [map_zero, ← MvPolynomial.one_def] using hm

private theorem algebraMap_coxRing_injective (Φ : Fan i) :
    Function.Injective (algebraMap (Φ.CoxRing ℂ) (FractionRing (Φ.CoxRing ℂ))) :=
  IsFractionRing.injective (Φ.CoxRing ℂ) (FractionRing (Φ.CoxRing ℂ))

private theorem algebraMap_coxRing_ne_zero {Φ : Fan i} {Q : Φ.CoxRing ℂ} (hQ : Q ≠ 0) :
    algebraMap (Φ.CoxRing ℂ) (FractionRing (Φ.CoxRing ℂ)) Q ≠ 0 := by
  rw [ne_eq, ← map_zero (algebraMap (Φ.CoxRing ℂ) (FractionRing (Φ.CoxRing ℂ)))]
  exact fun h ↦ hQ (algebraMap_coxRing_injective Φ h)

/-- The rational function subfield `K(\mathbb{P}_\Delta) ⊆ FractionRing (Φ.CoxRing ℂ)` consisting
of ratios `P / Q` of homogeneous polynomials of equal class-group degree (`P, Q ∈ S_α`, `Q ≠ 0`). -/
noncomputable def toricRationalFunctionSubfield (Φ : Fan i) :
    Subfield (FractionRing (Φ.CoxRing ℂ)) where
  carrier := {x | ∃ (α : Φ.ToricClassGroup) (P Q : Φ.CoxRing ℂ),
    P ∈ Φ.coxHomogeneousSubmodule ℂ α ∧ Q ∈ Φ.coxHomogeneousSubmodule ℂ α ∧ Q ≠ 0 ∧
      x = algebraMap (Φ.CoxRing ℂ) (FractionRing (Φ.CoxRing ℂ)) P /
        algebraMap (Φ.CoxRing ℂ) (FractionRing (Φ.CoxRing ℂ)) Q}
  zero_mem' := ⟨0, 0, 1, Submodule.zero_mem _, one_mem_coxHomogeneousSubmodule_zero Φ,
    one_ne_zero, by simp⟩
  one_mem' := ⟨0, 1, 1, one_mem_coxHomogeneousSubmodule_zero Φ,
    one_mem_coxHomogeneousSubmodule_zero Φ, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨α, P₁, Q₁, hP₁, hQ₁, hQ₁0, rfl⟩ ⟨β, P₂, Q₂, hP₂, hQ₂, hQ₂0, rfl⟩
    refine ⟨α + β, P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, ?_, ?_, mul_ne_zero hQ₁0 hQ₂0, ?_⟩
    · refine Submodule.add_mem _ (SetLike.mul_mem_graded hP₁ hQ₂) ?_
      rw [add_comm α β]
      exact SetLike.mul_mem_graded hP₂ hQ₁
    · exact SetLike.mul_mem_graded hQ₁ hQ₂
    · rw [div_add_div _ _ (algebraMap_coxRing_ne_zero hQ₁0) (algebraMap_coxRing_ne_zero hQ₂0),
        map_add, map_mul, map_mul, map_mul]
      ring
  neg_mem' := by
    rintro _ ⟨α, P, Q, hP, hQ, hQ0, rfl⟩
    exact ⟨α, -P, Q, Submodule.neg_mem _ hP, hQ, hQ0, by rw [map_neg, neg_div]⟩
  mul_mem' := by
    rintro _ _ ⟨α, P₁, Q₁, hP₁, hQ₁, hQ₁0, rfl⟩ ⟨β, P₂, Q₂, hP₂, hQ₂, hQ₂0, rfl⟩
    refine ⟨α + β, P₁ * P₂, Q₁ * Q₂, SetLike.mul_mem_graded hP₁ hP₂,
      SetLike.mul_mem_graded hQ₁ hQ₂, mul_ne_zero hQ₁0 hQ₂0, ?_⟩
    rw [div_mul_div_comm, map_mul, map_mul]
  inv_mem' := by
    rintro _ ⟨α, P, Q, hP, hQ, hQ0, rfl⟩
    by_cases hP0 : P = 0
    · subst hP0
      rw [map_zero, zero_div, inv_zero]
      exact ⟨0, 0, 1, Submodule.zero_mem _, one_mem_coxHomogeneousSubmodule_zero Φ,
        one_ne_zero, by simp⟩
    · exact ⟨α, Q, P, hQ, hP, hP0, inv_div _ _⟩

/-- Membership criterion for `toricRationalFunctionSubfield Φ`. -/
theorem mem_toricRationalFunctionSubfield_iff (Φ : Fan i) (x : FractionRing (Φ.CoxRing ℂ)) :
    x ∈ toricRationalFunctionSubfield Φ ↔
      ∃ (α : Φ.ToricClassGroup) (P Q : Φ.CoxRing ℂ),
        P ∈ Φ.coxHomogeneousSubmodule ℂ α ∧ Q ∈ Φ.coxHomogeneousSubmodule ℂ α ∧ Q ≠ 0 ∧
          x = algebraMap (Φ.CoxRing ℂ) (FractionRing (Φ.CoxRing ℂ)) P /
            algebraMap (Φ.CoxRing ℂ) (FractionRing (Φ.CoxRing ℂ)) Q := Iff.rfl

/-- `toricRationalFunctionSubfield Φ` is contained in `homogeneousRatioSet Φ`. -/
theorem toricRationalFunctionSubfield_subset_homogeneousRatioSet (Φ : Fan i) :
    (toricRationalFunctionSubfield Φ : Set (FractionRing (Φ.CoxRing ℂ))) ⊆
      homogeneousRatioSet Φ := by
  rintro x ⟨α, P, Q, hP, hQ, hQ0, hx⟩
  exact ⟨α, α, P, Q, hP, hQ, hQ0, hx⟩

/-- Every constant scalar `c : ℂ` belongs to `toricRationalFunctionSubfield Φ`. -/
theorem algebraMap_mem_toricRationalFunctionSubfield (Φ : Fan i) (c : ℂ) :
    algebraMap ℂ (FractionRing (Φ.CoxRing ℂ)) c ∈ toricRationalFunctionSubfield Φ := by
  refine ⟨0, MvPolynomial.C c, 1, ?_, one_mem_coxHomogeneousSubmodule_zero Φ, one_ne_zero, ?_⟩
  · have hm := Φ.monomial_mem_coxHomogeneousSubmodule ℂ 0 c
    simpa only [map_zero, MvPolynomial.monomial_zero'] using hm
  · simp [IsScalarTower.algebraMap_apply ℂ (Φ.CoxRing ℂ) (FractionRing (Φ.CoxRing ℂ)),
      MvPolynomial.algebraMap_eq]

end InvarianceSingularLocusAndRationalFunctions

end Papers.arxiv_1904_12229
