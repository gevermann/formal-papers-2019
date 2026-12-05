module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Pradovera, "Interpolatory Rational
   Model Order Reduction of Parametric Problems Lacking Uniform Inf-Sup Stability",
   arXiv:1905.12954v2, https://arxiv.org/abs/1905.12954v2,
   DOI: https://doi.org/10.1137/19M1269695. Original paper copyright (c) 2019-2020 Davide Pradovera,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.JordanCurveL2
public import PaperLib.Analysis.Polynomial.Norm

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.MeasureTheory.Function.AreaFormula.Circle

/-!
# Hilbertian Polynomial Norms, Root-Product Scaling, and Jordan-Curve $L^2(\Gamma)$ Bounds

Formalizes the polynomial norm and denominator-root localization infrastructure of
Davide Pradovera, *Interpolatory rational model order reduction of parametric problems lacking
uniform inf-sup stability* (`arXiv:1905.12954v2`):

1. **Hilbertian norms on `Polynomial.degreeLE ℂ N`**:
   - Extension `degreeLENorm` of `InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)`
     to `ℂ[X]`, definiteness on `Polynomial.degreeLE ℂ N`, homogeneity, Cauchy–Schwarz, triangle
     inequality, parallelogram law, compactness and nonemptiness of the unit sphere
     `{Q : ↥(Polynomial.degreeLE ℂ N) | Real.sqrt (c.inner Q Q).re = 1}`, orthonormal bases with
     Fourier expansion and Parseval's identity, isometric Euclidean coordinates, and
     finite-dimensional norm equivalence across arbitrary `InnerProductSpace.Core` structures.
2. **Shifted monomial Hilbertian norm**:
   - `monomialInnerCore μ₀ N` realizing the Taylor-shifted coefficient inner product at
     `μ₀ : ℂ`, its identification with `(Q.comp (X + C μ₀)).l2Norm`, and its exact coincidence with
     `Complex.curveL2Inner (Metric.sphere μ₀ 1)` on the unit circle centered at `μ₀`.
3. **Uniform vs fixed-degree monic root-product bounds and simple-root localization**:
   - `HasUniformRootBoundsAt` and `HasUniformRootBounds` with `[Nontrivial]`
     positive (`monomialInnerCore μ₀`) and negative (`superexpMonomialInnerCore`) witnesses,
     fixed-degree root-product bounds for arbitrary Hilbertian norm families, normalized polynomial
     root-product lower bounds, unconditional single-point $N$-th-root localization, and the
     reusable pigeonhole simple-root localization and compact-set uniform lower-bound theorem.
4. **Jordan-curve $L^2(\Gamma)$ Hilbertian norms and countable-set avoidance**:
   - `curveL2InnerCore` for rectifiable Jordan curves `Γ ⊆ ℂ`, hierarchical orthonormal
     polynomial Parseval formulas, uniform root-product bounds at every interior point
     `μ₀ ∈ TauCeti.jordanInside Γ`, and existence of uniform root-bound centers avoiding any
     countable set `Λ ⊆ ℂ` for both `curveL2InnerCore` and `monomialInnerCore`.

## Main declarations

- Hilbertian norms on `degreeLE`: `degreeLENorm`, `degreeLENorm_of_mem`,
  `degreeLENorm_eq_zero_iff`, `degreeLENorm_smul`,
  `degreeLENorm_add_le`, `parallelogram_degreeLENorm`,
  `isCompact_unitSphere_degreeLE`, `nonempty_unitSphere_degreeLE`,
  `exists_orthonormalBasis_degreeLE`,
  `exists_linearEquiv_euclideanSpace_degreeLE`,
  `exists_pos_equiv_degreeLENorm`, `scaleInnerCore`.
- Shifted monomial norm: `monomialInnerCore`,
  `degreeLENorm_monomialInnerCore_of_mem`,
  `monomialInnerCore_inner_eq_curveL2Inner_sphere`,
  `degreeLENorm_monomialInnerCore_eq_curveL2Norm_sphere`.
- Root-product scaling & localization: `HasUniformRootBoundsAt`,
  `HasUniformRootBounds`, `hasUniformRootBoundsAt_monomialInnerCore`,
  `superexpMonomialInnerCore`,
  `not_hasUniformRootBounds_superexpMonomialInnerCore`,
  `exists_root_bounds_degreeLENorm`, `exists_no_scale_root_bounds`,
  `inv_mul_prod_roots_le_norm_eval`,
  `HasUniformRootBoundsAt.inv_mul_prod_roots_le_norm_eval`,
  `exists_mem_roots_norm_sub_le_rpow_of_tendsto`,
  `pigeonhole_simple_root_localization`.
- Appendix A Jordan-curve norms: `curveL2InnerCore`,
  `degreeLENorm_curveL2InnerCore_of_mem`,
  `degreeLENorm_curveL2InnerCore_eq_sqrt_sum`,
  `degreeLENorm_curveL2InnerCore_sum_orthonormal`,
  `hasUniformRootBoundsAt_curveL2InnerCore`,
  `exists_notMem_hasUniformRootBoundsAt_curveL2InnerCore`,
  `exists_notMem_hasUniformRootBoundsAt_monomialInnerCore`.

## Source correspondence

- `RMOR.tex` (`\label{sec:Preliminary results}`, lines 65–70, 91–99):
  `degreeLENorm`, `isCompact_unitSphere_degreeLE`,
  `nonempty_unitSphere_degreeLE`, `exists_orthonormalBasis_degreeLE`.
- `\label{eq:monomial_norm}` (lines 220–223, 320, 933): `monomialInnerCore`,
  `degreeLENorm_monomialInnerCore_of_mem`,
  `monomialInnerCore_inner_eq_curveL2Inner_sphere`.
- `\label{as:with_scale}` (lines 212–218): `HasUniformRootBoundsAt`,
  `HasUniformRootBounds`, `hasUniformRootBoundsAt_monomialInnerCore`,
  `not_hasUniformRootBounds_superexpMonomialInnerCore`.
- `\label{as:no_scale}` (lines 227–237): `exists_root_bounds_degreeLENorm_one`,
  `exists_root_bounds_degreeLENorm`, `exists_no_scale_root_bounds`.
- `\label{eq:poles_N_den_norm}`, `\label{th:poles_N}`, `\label{th:poles_notN}`,
  `\label{th:poles_N_no}` (lines 311–328, 352–366, 568–598):
  `inv_mul_prod_roots_le_norm_eval`,
  `HasUniformRootBoundsAt.inv_mul_prod_roots_le_norm_eval`,
  `HasUniformRootBoundsAt.exists_mem_roots_div_le_rpow`,
  `exists_mem_roots_norm_sub_le_rpow_of_tendsto`,
  `eventually_natDegree_and_card_roots_eq_of_tendsto`,
  `exists_roots_localization_of_tendsto`,
  `exists_pos_le_norm_eval_on_isCompact_of_tendsto`,
  `pigeonhole_simple_root_localization`.
- `\label{ap:with_scale}`, `\label{eq:hierarchical_norm}` (Appendix A, lines 927–966):
  `curveL2InnerCore`, `degreeLENorm_curveL2InnerCore_of_mem`,
  `degreeLENorm_curveL2InnerCore_eq_sqrt_sum`,
  `degreeLENorm_curveL2InnerCore_sum_orthonormal`,
  `hasUniformRootBoundsAt_curveL2InnerCore`,
  `exists_hasUniformRootBoundsAt_curveL2InnerCore`,
  `exists_notMem_hasUniformRootBoundsAt_curveL2InnerCore`,
  `exists_notMem_hasUniformRootBoundsAt_monomialInnerCore`.

-/

public section

noncomputable section

namespace Papers.arxiv_1905_12954

open Filter MeasureTheory Metric Polynomial Set Topology
open scoped Polynomial Real InnerProductSpace ENNReal

/-! ### 1. Hilbertian Norms on `Polynomial.degreeLE ℂ N` -/

section DegreeLENorm

private def degreeLEEquivPi (N : ℕ) : ↥(degreeLE ℂ N) ≃ₗ[ℂ] Fin (N + 1) → ℂ :=
  (LinearEquiv.ofEq _ _ degreeLT_succ_eq_degreeLE.symm).trans (degreeLTEquiv ℂ (N + 1))

private lemma finiteDimensional_degreeLE (N : ℕ) : FiniteDimensional ℂ ↥(degreeLE ℂ N) :=
  Module.Finite.equiv (degreeLEEquivPi N).symm

private lemma finrank_degreeLE_eq (N : ℕ) : Module.finrank ℂ ↥(degreeLE ℂ N) = N + 1 := by
  rw [(degreeLEEquivPi N).finrank_eq, Module.finrank_fin_fun]

private lemma innerProductSpace_core_ext {F : Type*} [AddCommGroup F] [Module ℂ F]
    {c₁ c₂ : InnerProductSpace.Core ℂ F} (h : ∀ x y : F, c₁.inner x y = c₂.inner x y) :
    c₁ = c₂ := by
  rcases c₁ with ⟨⟨⟨i₁⟩, _, _, _, _⟩, _⟩; rcases c₂ with ⟨⟨⟨i₂⟩, _, _, _, _⟩, _⟩
  congr; ext x y; exact h x y

/-- For every `N : ℕ`, the polynomial subspace `↥(Polynomial.degreeLE ℂ N)` is nontrivial. -/
scoped instance instNontrivialDegreeLE (N : ℕ) : Nontrivial ↥(degreeLE ℂ N) :=
  ⟨⟨0, Submodule.zero_mem _⟩, ⟨1, mem_degreeLE.mpr (degree_one_le.trans (by simp))⟩,
    fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩

/-- Extension to `ℂ[X]` of the Hilbertian norm on `Polynomial.degreeLE ℂ N` induced by an
`InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)` structure, taking the value `0` outside
`Polynomial.degreeLE ℂ N`. -/
def degreeLENorm {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) (Q : ℂ[X]) : ℝ :=
  let _ := Classical.propDecidable (Q ∈ degreeLE ℂ N)
  if h : Q ∈ degreeLE ℂ N then Real.sqrt (c.inner ⟨Q, h⟩ ⟨Q, h⟩).re else 0

/-- Explicit unfolding equation for `degreeLENorm`. -/
theorem degreeLENorm_def {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) (Q : ℂ[X]) :
    degreeLENorm c Q =
      let _ := Classical.propDecidable (Q ∈ degreeLE ℂ N)
      if h : Q ∈ degreeLE ℂ N then Real.sqrt (c.inner ⟨Q, h⟩ ⟨Q, h⟩).re else 0 := by rfl

@[simp, grind =]
theorem degreeLENorm_of_mem {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) {Q : ℂ[X]}
    (hQ : Q ∈ degreeLE ℂ N) :
    degreeLENorm c Q = Real.sqrt (c.inner ⟨Q, hQ⟩ ⟨Q, hQ⟩).re := by
  simp [degreeLENorm_def, hQ]

@[simp, grind =]
theorem degreeLENorm_of_notMem {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) {Q : ℂ[X]}
    (hQ : Q ∉ degreeLE ℂ N) :
    degreeLENorm c Q = 0 := by
  simp [degreeLENorm_def, hQ]

theorem degreeLENorm_coe {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N))
    (Q : ↥(degreeLE ℂ N)) :
    degreeLENorm c Q.1 = Real.sqrt (c.inner Q Q).re :=
  degreeLENorm_of_mem c Q.2

/-- `degreeLENorm` is everywhere nonnegative on `ℂ[X]`. -/
theorem degreeLENorm_nonneg {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) (Q : ℂ[X]) :
    0 ≤ degreeLENorm c Q := by
  by_cases hQ : Q ∈ degreeLE ℂ N <;> simp [hQ, Real.sqrt_nonneg]

/-- On `Polynomial.degreeLE ℂ N`, the square of `degreeLENorm` equals the real part of
the self-inner product. -/
theorem sq_degreeLENorm_of_mem {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) {Q : ℂ[X]}
    (hQ : Q ∈ degreeLE ℂ N) :
    degreeLENorm c Q ^ 2 = (c.inner ⟨Q, hQ⟩ ⟨Q, hQ⟩).re := by
  have hnn : 0 ≤ (c.inner ⟨Q, hQ⟩ ⟨Q, hQ⟩).re := c.re_inner_nonneg ⟨Q, hQ⟩
  rw [degreeLENorm_of_mem c hQ, Real.sq_sqrt hnn]

@[grind =]
theorem degreeLENorm_zero {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) :
    degreeLENorm c 0 = 0 := by
  let : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N) := c
  let : NormedAddCommGroup ↥(degreeLE ℂ N) := c.toNormedAddCommGroup
  rw [degreeLENorm_of_mem c (Submodule.zero_mem _)]
  exact norm_zero (E := ↥(degreeLE ℂ N))

@[simp, grind =]
theorem degreeLENorm_neg {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) (Q : ℂ[X]) :
    degreeLENorm c (-Q) = degreeLENorm c Q := by
  let : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N) := c
  let : NormedAddCommGroup ↥(degreeLE ℂ N) := c.toNormedAddCommGroup
  by_cases hQ : Q ∈ degreeLE ℂ N
  · rw [degreeLENorm_of_mem c (Submodule.neg_mem _ hQ), degreeLENorm_of_mem c hQ]
    exact norm_neg (⟨Q, hQ⟩ : ↥(degreeLE ℂ N))
  · have hneg : -Q ∉ degreeLE ℂ N := fun h ↦ hQ (by simpa using Submodule.neg_mem _ h)
    rw [degreeLENorm_of_notMem c hneg, degreeLENorm_of_notMem c hQ]

/-- Definiteness of `degreeLENorm` on `Polynomial.degreeLE ℂ N`: for
`Q ∈ Polynomial.degreeLE ℂ N`, `degreeLENorm c Q = 0` if and only if `Q = 0`. -/
theorem degreeLENorm_eq_zero_iff {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) {Q : ℂ[X]}
    (hQ : Q ∈ degreeLE ℂ N) :
    degreeLENorm c Q = 0 ↔ Q = 0 := by
  let : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N) := c
  let : NormedAddCommGroup ↥(degreeLE ℂ N) := c.toNormedAddCommGroup
  rw [degreeLENorm_of_mem c hQ]
  exact (norm_eq_zero (a := (⟨Q, hQ⟩ : ↥(degreeLE ℂ N)))).trans Subtype.ext_iff

/-- Strict positivity characterization of `degreeLENorm` on `Polynomial.degreeLE ℂ N`. -/
theorem degreeLENorm_pos_iff {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) {Q : ℂ[X]}
    (hQ : Q ∈ degreeLE ℂ N) :
    0 < degreeLENorm c Q ↔ Q ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, degreeLENorm_eq_zero_iff c hQ]
  exact ⟨And.right, fun h ↦ ⟨degreeLENorm_nonneg c Q, h⟩⟩

/-- Complex scalar homogeneity of `degreeLENorm` on all of `ℂ[X]`. -/
@[simp, grind =]
theorem degreeLENorm_smul {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) (α : ℂ)
    (Q : ℂ[X]) :
    degreeLENorm c (α • Q) = ‖α‖ * degreeLENorm c Q := by
  rcases eq_or_ne α 0 with rfl | hα
  · rw [zero_smul, norm_zero, zero_mul, degreeLENorm_zero]
  · let : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N) := c
    let : NormedAddCommGroup ↥(degreeLE ℂ N) := c.toNormedAddCommGroup
    let : InnerProductSpace ℂ ↥(degreeLE ℂ N) := .ofCore _
    by_cases hQ : Q ∈ degreeLE ℂ N
    · rw [degreeLENorm_of_mem c (Submodule.smul_mem _ α hQ), degreeLENorm_of_mem c hQ]
      exact norm_smul α (⟨Q, hQ⟩ : ↥(degreeLE ℂ N))
    · have hαQ : α • Q ∉ degreeLE ℂ N := fun h ↦
        hQ (by simpa [inv_smul_smul₀ hα] using Submodule.smul_mem _ α⁻¹ h)
      rw [degreeLENorm_of_notMem c hαQ, degreeLENorm_of_notMem c hQ, mul_zero]

@[simp, grind =]
theorem degreeLENorm_C_mul {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) (α : ℂ)
    (Q : ℂ[X]) :
    degreeLENorm c (C α * Q) = ‖α‖ * degreeLENorm c Q := by
  rw [← smul_eq_C_mul, degreeLENorm_smul]

/-- Cauchy–Schwarz inequality for `InnerProductSpace.Core` expressed in terms of
`degreeLENorm`. -/
theorem norm_inner_le_degreeLENorm {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N))
    (P Q : ↥(degreeLE ℂ N)) :
    ‖c.inner P Q‖ ≤ degreeLENorm c P.1 * degreeLENorm c Q.1 := by
  let : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N) := c
  let : NormedAddCommGroup ↥(degreeLE ℂ N) := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ ↥(degreeLE ℂ N) := .ofCore _
  rw [degreeLENorm_coe, degreeLENorm_coe]
  exact norm_inner_le_norm P Q

/-- Triangle inequality for `degreeLENorm` on `Polynomial.degreeLE ℂ N`. -/
theorem degreeLENorm_add_le {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) {P Q : ℂ[X]}
    (hP : P ∈ degreeLE ℂ N) (hQ : Q ∈ degreeLE ℂ N) :
    degreeLENorm c (P + Q) ≤ degreeLENorm c P + degreeLENorm c Q := by
  let : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N) := c
  let : NormedAddCommGroup ↥(degreeLE ℂ N) := c.toNormedAddCommGroup
  rw [degreeLENorm_of_mem c (Submodule.add_mem _ hP hQ), degreeLENorm_of_mem c hP,
    degreeLENorm_of_mem c hQ]
  exact norm_add_le (⟨P, hP⟩ : ↥(degreeLE ℂ N)) ⟨Q, hQ⟩

/-- Difference triangle inequality for `degreeLENorm` on `Polynomial.degreeLE ℂ N`. -/
theorem degreeLENorm_sub_le {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) {P Q : ℂ[X]}
    (hP : P ∈ degreeLE ℂ N) (hQ : Q ∈ degreeLE ℂ N) :
    degreeLENorm c (P - Q) ≤ degreeLENorm c P + degreeLENorm c Q := by
  simpa only [sub_eq_add_neg, degreeLENorm_neg] using
    degreeLENorm_add_le c hP (Submodule.neg_mem _ hQ)

/-- Parallelogram law for `degreeLENorm` on `Polynomial.degreeLE ℂ N`. -/
theorem parallelogram_degreeLENorm {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N))
    {P Q : ℂ[X]} (hP : P ∈ degreeLE ℂ N) (hQ : Q ∈ degreeLE ℂ N) :
    degreeLENorm c (P + Q) ^ 2 + degreeLENorm c (P - Q) ^ 2 =
      2 * (degreeLENorm c P ^ 2 + degreeLENorm c Q ^ 2) := by
  let : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N) := c
  let : NormedAddCommGroup ↥(degreeLE ℂ N) := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ ↥(degreeLE ℂ N) := .ofCore _
  rw [degreeLENorm_of_mem c (Submodule.add_mem _ hP hQ),
    degreeLENorm_of_mem c (Submodule.sub_mem _ hP hQ),
    degreeLENorm_of_mem c hP, degreeLENorm_of_mem c hQ]
  have hp := parallelogram_law_with_norm (𝕜 := ℂ) (⟨P, hP⟩ : ↥(degreeLE ℂ N)) ⟨Q, hQ⟩
  change ‖(⟨P, hP⟩ : ↥(degreeLE ℂ N)) + ⟨Q, hQ⟩‖ ^ 2 +
      ‖(⟨P, hP⟩ : ↥(degreeLE ℂ N)) - ⟨Q, hQ⟩‖ ^ 2 =
    2 * (‖(⟨P, hP⟩ : ↥(degreeLE ℂ N))‖ ^ 2 + ‖(⟨Q, hQ⟩ : ↥(degreeLE ℂ N))‖ ^ 2)
  linarith

/-- The unit sphere `{Q : ↥(Polynomial.degreeLE ℂ N) | Real.sqrt (c.inner Q Q).re = 1}` of any
Hilbertian norm on `Polynomial.degreeLE ℂ N` is compact. -/
theorem isCompact_unitSphere_degreeLE {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) :
    let _ : NormedAddCommGroup ↥(degreeLE ℂ N) := c.toNormedAddCommGroup
    IsCompact {Q : ↥(degreeLE ℂ N) | Real.sqrt (c.inner Q Q).re = 1} := by
  let : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N) := c
  let : NormedAddCommGroup ↥(degreeLE ℂ N) := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ ↥(degreeLE ℂ N) := .ofCore _
  have : FiniteDimensional ℂ ↥(degreeLE ℂ N) := finiteDimensional_degreeLE N
  have : ProperSpace ↥(degreeLE ℂ N) := FiniteDimensional.proper ℂ ↥(degreeLE ℂ N)
  have hset : {Q : ↥(degreeLE ℂ N) | Real.sqrt (c.inner Q Q).re = 1} =
      Metric.sphere (0 : ↥(degreeLE ℂ N)) 1 := by
    ext Q; simp only [Set.mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]; rfl
  exact hset ▸ isCompact_sphere (0 : ↥(degreeLE ℂ N)) 1

/-- The unit sphere `{Q : ↥(Polynomial.degreeLE ℂ N) | Real.sqrt (c.inner Q Q).re = 1}` of any
Hilbertian norm on `Polynomial.degreeLE ℂ N` is nonempty. -/
theorem nonempty_unitSphere_degreeLE {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) :
    {Q : ↥(degreeLE ℂ N) | Real.sqrt (c.inner Q Q).re = 1}.Nonempty := by
  let : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N) := c
  let : NormedAddCommGroup ↥(degreeLE ℂ N) := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ ↥(degreeLE ℂ N) := .ofCore _
  obtain ⟨v, hv⟩ := exists_ne (0 : ↥(degreeLE ℂ N))
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_⟩
  change ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
    inv_mul_cancel₀ hv_pos.ne']

/-- Every continuous real-valued functional on `↥(Polynomial.degreeLE ℂ N)` attains a global minimum
on the unit sphere `{Q : ↥(Polynomial.degreeLE ℂ N) | Real.sqrt (c.inner Q Q).re = 1}`. -/
theorem exists_isMinOn_unitSphere_degreeLE {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) (f : ↥(degreeLE ℂ N) → ℝ) :
    let _ : NormedAddCommGroup ↥(degreeLE ℂ N) := c.toNormedAddCommGroup
    Continuous f →
      ∃ Q ∈ {Q : ↥(degreeLE ℂ N) | Real.sqrt (c.inner Q Q).re = 1},
        IsMinOn f {Q : ↥(degreeLE ℂ N) | Real.sqrt (c.inner Q Q).re = 1} Q := by
  intro _ hf
  exact (isCompact_unitSphere_degreeLE c).exists_isMinOn (nonempty_unitSphere_degreeLE c)
    hf.continuousOn

/-- Every `InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)` admits an orthonormal basis
`ψ : Fin (N + 1) → ↥(Polynomial.degreeLE ℂ N)` spanning `↥(Polynomial.degreeLE ℂ N)` and satisfying
the Fourier expansion and Parseval's identity. -/
theorem exists_orthonormalBasis_degreeLE {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) :
    ∃ ψ : Fin (N + 1) → ↥(degreeLE ℂ N),
      (∀ l m : Fin (N + 1), c.inner (ψ l) (ψ m) = if l = m then 1 else 0) ∧
      Submodule.span ℂ (Set.range ψ) = ⊤ ∧
      (∀ Q : ↥(degreeLE ℂ N), Q = ∑ l : Fin (N + 1), c.inner (ψ l) Q • ψ l) ∧
      (∀ Q : ↥(degreeLE ℂ N),
        Real.sqrt (c.inner Q Q).re ^ 2 = ∑ l : Fin (N + 1), ‖c.inner (ψ l) Q‖ ^ 2) := by
  let : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N) := c
  let : NormedAddCommGroup ↥(degreeLE ℂ N) := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ ↥(degreeLE ℂ N) := .ofCore _
  have : FiniteDimensional ℂ ↥(degreeLE ℂ N) := finiteDimensional_degreeLE N
  let b : OrthonormalBasis (Fin (N + 1)) ℂ ↥(degreeLE ℂ N) :=
    (stdOrthonormalBasis ℂ ↥(degreeLE ℂ N)).reindex (finCongr (finrank_degreeLE_eq N))
  exact ⟨b, orthonormal_iff_ite.mp b.orthonormal, b.toBasis.span_eq,
    fun Q ↦ (b.sum_repr' Q).symm, fun Q ↦ (b.sum_sq_norm_inner_right Q).symm⟩

/-- Every `InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)` induces a `ℂ`-linear equivalence
`↥(Polynomial.degreeLE ℂ N) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (N + 1))` preserving both inner products
and norms. -/
theorem exists_linearEquiv_euclideanSpace_degreeLE {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) :
    ∃ e : ↥(degreeLE ℂ N) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (N + 1)),
      (∀ P Q : ↥(degreeLE ℂ N), ⟪e P, e Q⟫_ℂ = c.inner P Q) ∧
      (∀ Q : ↥(degreeLE ℂ N), ‖e Q‖ = degreeLENorm c Q.1) := by
  let : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N) := c
  let : NormedAddCommGroup ↥(degreeLE ℂ N) := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ ↥(degreeLE ℂ N) := .ofCore _
  have : FiniteDimensional ℂ ↥(degreeLE ℂ N) := finiteDimensional_degreeLE N
  let b : OrthonormalBasis (Fin (N + 1)) ℂ ↥(degreeLE ℂ N) :=
    (stdOrthonormalBasis ℂ ↥(degreeLE ℂ N)).reindex (finCongr (finrank_degreeLE_eq N))
  exact ⟨b.repr.toLinearEquiv, fun P Q ↦ b.repr.inner_map_map P Q,
    fun Q ↦ (b.repr.norm_map Q).trans (degreeLENorm_coe c Q).symm⟩

/-- Any two `InnerProductSpace.Core` structures on `↥(Polynomial.degreeLE ℂ N)` induce equivalent
norms on `ℂ[X]`. -/
theorem exists_pos_equiv_degreeLENorm {N : ℕ}
    (c₁ c₂ : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) :
    ∃ m > 0, ∃ M > 0, ∀ Q : ℂ[X],
      m * degreeLENorm c₁ Q ≤ degreeLENorm c₂ Q ∧
      degreeLENorm c₂ Q ≤ M * degreeLENorm c₁ Q := by
  obtain ⟨e₁, -, he₁⟩ := exists_linearEquiv_euclideanSpace_degreeLE c₁
  obtain ⟨e₂, -, he₂⟩ := exists_linearEquiv_euclideanSpace_degreeLE c₂
  let T : EuclideanSpace ℂ (Fin (N + 1)) ≃L[ℂ] EuclideanSpace ℂ (Fin (N + 1)) :=
    (e₁.symm.trans e₂).toContinuousLinearEquiv
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℂ (Fin (N + 1)))
  have hTv : T v ≠ 0 := by simpa using T.injective.ne hv
  have hM_pos : 0 < ‖(T : EuclideanSpace ℂ (Fin (N + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (N + 1)))‖ :=
    lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hTv) (norm_pos_iff.mpr hv))
      ((div_le_iff₀ (norm_pos_iff.mpr hv)).mpr (T.toContinuousLinearMap.le_opNorm v))
  have hm_inv_pos :
      0 < ‖(T.symm : EuclideanSpace ℂ (Fin (N + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (N + 1)))‖ :=
    lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hTv))
      ((div_le_iff₀ (norm_pos_iff.mpr hTv)).mpr
        (by simpa using T.symm.toContinuousLinearMap.le_opNorm (T v)))
  refine ⟨‖(T.symm : EuclideanSpace ℂ (Fin (N + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (N + 1)))‖⁻¹,
    inv_pos.mpr hm_inv_pos,
    ‖(T : EuclideanSpace ℂ (Fin (N + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (N + 1)))‖, hM_pos,
    fun Q ↦ ?_⟩
  by_cases hQ : Q ∈ degreeLE ℂ N
  · set q : ↥(degreeLE ℂ N) := ⟨Q, hQ⟩
    have hupper : ‖e₂ q‖ ≤
        ‖(T : EuclideanSpace ℂ (Fin (N + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (N + 1)))‖ * ‖e₁ q‖ := by
      simpa [T] using T.toContinuousLinearMap.le_opNorm (e₁ q)
    have hlower : ‖e₁ q‖ ≤
        ‖(T.symm : EuclideanSpace ℂ (Fin (N + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (N + 1)))‖ *
          ‖e₂ q‖ := by
      simpa [T] using T.symm.toContinuousLinearMap.le_opNorm (e₂ q)
    rw [← he₁ q, ← he₂ q]
    exact ⟨(inv_mul_le_iff₀ hm_inv_pos).mpr hlower, hupper⟩
  · simp [hQ]

/-- Positive scalar rescaling of an `InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)` structure
multiplying the induced norm by `α > 0`. -/
@[instance_reducible]
def scaleInnerCore {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) {α : ℝ} (hα : 0 < α) :
    InnerProductSpace.Core ℂ ↥(degreeLE ℂ N) where
  inner P Q := ((α ^ 2 : ℝ) : ℂ) * c.inner P Q
  conj_inner_symm P Q := by rw [map_mul, Complex.conj_ofReal, c.conj_inner_symm]
  re_inner_nonneg P := by
    change 0 ≤ (((α ^ 2 : ℝ) : ℂ) * c.inner P P).re
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg (sq_nonneg α) (c.re_inner_nonneg P)
  add_left P Q R := by rw [c.add_left, mul_add]
  smul_left P Q r := by rw [c.smul_left, mul_left_comm]
  definite P h0 :=
    c.definite P ((mul_eq_zero.mp h0).resolve_left
      (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hα.ne')))

@[simp]
theorem scaleInnerCore_inner_apply {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N))
    {α : ℝ} (hα : 0 < α) (P Q : ↥(degreeLE ℂ N)) :
    (scaleInnerCore c hα).inner P Q = ((α ^ 2 : ℝ) : ℂ) * c.inner P Q := by rfl

@[simp]
theorem degreeLENorm_scaleInnerCore {N : ℕ} (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N))
    {α : ℝ} (hα : 0 < α) (Q : ℂ[X]) :
    degreeLENorm (scaleInnerCore c hα) Q = α * degreeLENorm c Q := by
  by_cases hQ : Q ∈ degreeLE ℂ N
  · rw [degreeLENorm_of_mem _ hQ, degreeLENorm_of_mem c hQ, scaleInnerCore_inner_apply,
      Complex.re_ofReal_mul, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
  · simp [hQ]

end DegreeLENorm

/-! ### 2. Shifted Monomial Hilbertian Norm -/

section MonomialInnerCore

private lemma comp_X_add_C_mem_degreeLE {N : ℕ} {Q : ℂ[X]} (hQ : Q ∈ degreeLE ℂ N) (μ₀ : ℂ) :
    Q.comp (X + C μ₀) ∈ degreeLE ℂ N := by
  rcases eq_or_ne Q 0 with rfl | hne
  · simp
  · rw [mem_degreeLE]
    refine degree_le_of_natDegree_le (Nat.le_trans natDegree_comp_le ?_)
    rw [natDegree_X_add_C, mul_one]
    exact natDegree_le_of_degree_le (mem_degreeLE.mp hQ)

private lemma comp_X_add_C_comp_X_sub_C (Q : ℂ[X]) (μ₀ : ℂ) :
    (Q.comp (X + C μ₀)).comp (X - C μ₀) = Q := by
  have hid : (X + C μ₀).comp (X - C μ₀) = X := by simp
  rw [comp_assoc, hid, comp_X]

private lemma support_subset_range_of_mem_degreeLE {N : ℕ} {R : ℂ[X]} (hR : R ∈ degreeLE ℂ N) :
    R.support ⊆ Finset.range (N + 1) := fun k hk ↦ by
  rw [Finset.mem_range, Nat.lt_succ_iff]
  by_contra! hgt
  exact mem_support_iff.mp hk
    (coeff_eq_zero_of_degree_lt (lt_of_le_of_lt (mem_degreeLE.mp hR) (WithBot.coe_lt_coe.mpr hgt)))

/-- Taylor-shifted monomial expansion of any polynomial `Q ∈ Polynomial.degreeLE ℂ N` around
`μ₀ : ℂ`. -/
theorem eq_sum_comp_X_add_C_mul_X_sub_C_pow {N : ℕ} {Q : ℂ[X]} (hQ : Q ∈ degreeLE ℂ N) (μ₀ : ℂ) :
    Q = ∑ j ∈ Finset.range (N + 1), C ((Q.comp (X + C μ₀)).coeff j) * (X - C μ₀) ^ j := by
  set R : ℂ[X] := Q.comp (X + C μ₀)
  have hR_deg : R.natDegree < N + 1 := by
    rcases eq_or_ne R 0 with h0 | hne
    · rw [h0, natDegree_zero]; exact Nat.succ_pos N
    · exact Nat.lt_succ_of_le
        (natDegree_le_of_degree_le (mem_degreeLE.mp (comp_X_add_C_mem_degreeLE hQ μ₀)))
  have hR_sum : R = ∑ j ∈ Finset.range (N + 1), C (R.coeff j) * X ^ j := by
    simpa [C_mul_X_pow_eq_monomial] using R.as_sum_range' (N + 1) hR_deg
  calc Q = R.comp (X - C μ₀) := (comp_X_add_C_comp_X_sub_C Q μ₀).symm
    _ = (∑ j ∈ Finset.range (N + 1), C (R.coeff j) * X ^ j).comp (X - C μ₀) := by rw [← hR_sum]
    _ = ∑ j ∈ Finset.range (N + 1), C (R.coeff j) * (X - C μ₀) ^ j := by simp [sum_comp]

/-- The shifted monomial Hilbertian inner product on `Polynomial.degreeLE ℂ N` centered at
`μ₀ : ℂ`, whose coordinates are the coefficients of `Q` in the basis `{(X - C μ₀) ^ j}`. -/
@[instance_reducible]
def monomialInnerCore (μ₀ : ℂ) (N : ℕ) : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N) where
  inner P Q :=
    ∑ j ∈ Finset.range (N + 1),
      starRingEnd ℂ ((P.1.comp (X + C μ₀)).coeff j) * (Q.1.comp (X + C μ₀)).coeff j
  conj_inner_symm P Q := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  re_inner_nonneg P := by
    have hsum : (∑ j ∈ Finset.range (N + 1),
        starRingEnd ℂ ((P.1.comp (X + C μ₀)).coeff j) * (P.1.comp (X + C μ₀)).coeff j) =
        (((∑ j ∈ Finset.range (N + 1), ‖(P.1.comp (X + C μ₀)).coeff j‖ ^ 2 : ℝ)) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.conj_mul]; norm_cast
    change 0 ≤ (∑ j ∈ Finset.range (N + 1),
      starRingEnd ℂ ((P.1.comp (X + C μ₀)).coeff j) * (P.1.comp (X + C μ₀)).coeff j).re
    rw [hsum, Complex.ofReal_re]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  add_left P Q R := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [add_comp, add_mul]
  smul_left P Q r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_comp, mul_assoc]
  definite P h0 := by
    have hsum : (∑ j ∈ Finset.range (N + 1),
        starRingEnd ℂ ((P.1.comp (X + C μ₀)).coeff j) * (P.1.comp (X + C μ₀)).coeff j) =
        (((∑ j ∈ Finset.range (N + 1), ‖(P.1.comp (X + C μ₀)).coeff j‖ ^ 2 : ℝ)) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.conj_mul]; norm_cast
    have hreal : ∑ j ∈ Finset.range (N + 1), ‖(P.1.comp (X + C μ₀)).coeff j‖ ^ 2 = 0 :=
      Complex.ofReal_eq_zero.mp (hsum ▸ h0)
    have hcomp_zero : P.1.comp (X + C μ₀) = 0 := by
      ext j; rw [coeff_zero]
      by_cases hj : j < N + 1
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hreal j
            (Finset.mem_range.mpr hj)))
      · exact notMem_support_iff.mp fun hmem ↦
          hj (Finset.mem_range.mp
            (support_subset_range_of_mem_degreeLE (comp_X_add_C_mem_degreeLE P.2 μ₀) hmem))
    exact Subtype.ext (by rw [← comp_X_add_C_comp_X_sub_C P.1 μ₀, hcomp_zero, zero_comp]; rfl)

@[simp]
theorem monomialInnerCore_inner_apply (μ₀ : ℂ) (N : ℕ) (P Q : ↥(degreeLE ℂ N)) :
    (monomialInnerCore μ₀ N).inner P Q =
      ∑ j ∈ Finset.range (N + 1),
        starRingEnd ℂ ((P.1.comp (X + C μ₀)).coeff j) * (Q.1.comp (X + C μ₀)).coeff j := by rfl

/-- On `Polynomial.degreeLE ℂ N`, the norm induced by `monomialInnerCore μ₀ N` equals the
Euclidean coefficient norm `(Q.comp (X + C μ₀)).l2Norm`. -/
theorem degreeLENorm_monomialInnerCore_of_mem (μ₀ : ℂ) {N : ℕ} {Q : ℂ[X]}
    (hQ : Q ∈ degreeLE ℂ N) :
    degreeLENorm (monomialInnerCore μ₀ N) Q = (Q.comp (X + C μ₀)).l2Norm := by
  have hsub := support_subset_range_of_mem_degreeLE (comp_X_add_C_mem_degreeLE hQ μ₀)
  refine (sq_eq_sq₀ (degreeLENorm_nonneg _ _) (Q.comp (X + C μ₀)).l2Norm_nonneg).mp ?_
  rw [sq_degreeLENorm_of_mem _ hQ, monomialInnerCore_inner_apply,
    (Q.comp (X + C μ₀)).sq_l2Norm_eq_sum_of_support_subset hsub]
  have hsum : (∑ j ∈ Finset.range (N + 1),
      starRingEnd ℂ ((Q.comp (X + C μ₀)).coeff j) * (Q.comp (X + C μ₀)).coeff j) =
      (((∑ j ∈ Finset.range (N + 1), ‖(Q.comp (X + C μ₀)).coeff j‖ ^ 2 : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.conj_mul]; norm_cast
  rw [hsum, Complex.ofReal_re]

/-- At `μ₀ = 0`, `monomialInnerCore 0 N` induces `Polynomial.l2Norm` on
`Polynomial.degreeLE ℂ N`. -/
theorem degreeLENorm_monomialInnerCore_zero_of_mem {N : ℕ} {Q : ℂ[X]} (hQ : Q ∈ degreeLE ℂ N) :
    degreeLENorm (monomialInnerCore 0 N) Q = Q.l2Norm := by
  simpa using degreeLENorm_monomialInnerCore_of_mem 0 hQ

private lemma curveL2Inner_sum_right {ι : Type*} {Γ : Set ℂ} (hΓ : Bornology.IsBounded Γ)
    (s : Finset ι) (P : ℂ[X]) (f : ι → ℂ[X]) :
    Complex.curveL2Inner Γ P (∑ i ∈ s, f i) = ∑ i ∈ s, Complex.curveL2Inner Γ P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Complex.curveL2Inner_add_right hΓ, ih, Finset.sum_insert ha]

private lemma curveL2Inner_sum_left {ι : Type*} {Γ : Set ℂ} (hΓ : Bornology.IsBounded Γ)
    (s : Finset ι) (f : ι → ℂ[X]) (Q : ℂ[X]) :
    Complex.curveL2Inner Γ (∑ i ∈ s, f i) Q = ∑ i ∈ s, Complex.curveL2Inner Γ (f i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Complex.curveL2Inner_add_left hΓ, ih, Finset.sum_insert ha]

/-- The shifted monomial inner product `monomialInnerCore μ₀ N` coincides with the
normalized arclength $L^2(\partial B(\mu_0, 1))$ inner product
`Complex.curveL2Inner (Metric.sphere μ₀ 1)`. -/
theorem monomialInnerCore_inner_eq_curveL2Inner_sphere (μ₀ : ℂ) (N : ℕ)
    (P Q : ↥(degreeLE ℂ N)) :
    (monomialInnerCore μ₀ N).inner P Q =
      Complex.curveL2Inner (Metric.sphere μ₀ 1) P.1 Q.1 := by
  have hb : Bornology.IsBounded (Metric.sphere μ₀ 1) := Metric.isBounded_sphere
  have hφ : ∀ j : ℕ, (X - C μ₀) ^ j = Complex.circleOrthonormalPoly μ₀ 1 j := fun j ↦ by
    simp [Complex.circleOrthonormalPoly_def]
  conv_rhs =>
    rw [eq_sum_comp_X_add_C_mul_X_sub_C_pow P.2 μ₀,
      eq_sum_comp_X_add_C_mul_X_sub_C_pow Q.2 μ₀]
  rw [curveL2Inner_sum_left hb, monomialInnerCore_inner_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [curveL2Inner_sum_right hb]
  have hterm : ∀ j ∈ Finset.range (N + 1),
      Complex.curveL2Inner (Metric.sphere μ₀ 1)
        (C ((P.1.comp (X + C μ₀)).coeff i) * (X - C μ₀) ^ i)
        (C ((Q.1.comp (X + C μ₀)).coeff j) * (X - C μ₀) ^ j) =
      if i = j then
        starRingEnd ℂ ((P.1.comp (X + C μ₀)).coeff i) * (Q.1.comp (X + C μ₀)).coeff j
      else 0 := fun j _ ↦ by
    rw [Complex.curveL2Inner_C_mul_left, Complex.curveL2Inner_C_mul_right, hφ i, hφ j,
      Complex.curveL2Inner_circleOrthonormalPoly μ₀ zero_lt_one i j]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  simp [hi]

/-- On `Polynomial.degreeLE ℂ N`, the norm induced by `monomialInnerCore μ₀ N` coincides
with `Complex.curveL2Norm (Metric.sphere μ₀ 1)`. -/
theorem degreeLENorm_monomialInnerCore_eq_curveL2Norm_sphere (μ₀ : ℂ) {N : ℕ} {Q : ℂ[X]}
    (hQ : Q ∈ degreeLE ℂ N) :
    degreeLENorm (monomialInnerCore μ₀ N) Q =
      Complex.curveL2Norm (Metric.sphere μ₀ 1) Q := by
  rw [degreeLENorm_of_mem _ hQ,
    monomialInnerCore_inner_eq_curveL2Inner_sphere μ₀ N ⟨Q, hQ⟩ ⟨Q, hQ⟩,
    Complex.curveL2Inner_self_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re,
    Real.sqrt_sq (Complex.curveL2Norm_nonneg _ Q)]

end MonomialInnerCore

/-! ### 3. Root-Product Scaling Bounds and Simple-Root Localization -/

section RootBoundsAndLocalization

private lemma prod_X_sub_C_mem_degreeLE {D N : ℕ} (hDN : D ≤ N) (z : Fin D → ℂ) :
    (∏ j : Fin D, (X - C (z j))) ∈ degreeLE ℂ N := by
  rw [mem_degreeLE]
  refine (degree_prod_le Finset.univ fun j ↦ X - C (z j)).trans ?_
  calc ∑ j : Fin D, (X - C (z j)).degree
      = ∑ _j : Fin D, (1 : WithBot ℕ) := Finset.sum_congr rfl fun j _ ↦ degree_X_sub_C (z j)
    _ = (D : WithBot ℕ) := by simp
    _ ≤ (N : WithBot ℕ) := WithBot.coe_le_coe.mpr hDN

/-- Degree-uniform two-sided monic root-product scaling bounds centered at `μ₀ : ℂ` with positive
parameters `(R, c₀, C₀)` for a family `c : (N : ℕ) → InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)`. -/
def HasUniformRootBoundsAt (c : (N : ℕ) → InnerProductSpace.Core ℂ ↥(degreeLE ℂ N))
    (μ₀ : ℂ) (R c₀ C₀ : ℝ) : Prop :=
  0 < R ∧ 0 < c₀ ∧ 0 < C₀ ∧
    ∀ (N D : ℕ), D ≤ N → ∀ z : Fin D → ℂ,
      c₀ * (∏ j : Fin D, ‖μ₀ - z j‖) ≤ degreeLENorm (c N) (∏ j : Fin D, (X - C (z j))) ∧
      degreeLENorm (c N) (∏ j : Fin D, (X - C (z j))) ≤ C₀ * ∏ j : Fin D, (R + ‖μ₀ - z j‖)

theorem hasUniformRootBoundsAt_def (c : (N : ℕ) → InnerProductSpace.Core ℂ ↥(degreeLE ℂ N))
    (μ₀ : ℂ) (R c₀ C₀ : ℝ) :
    HasUniformRootBoundsAt c μ₀ R c₀ C₀ =
      (0 < R ∧ 0 < c₀ ∧ 0 < C₀ ∧
        ∀ (N D : ℕ), D ≤ N → ∀ z : Fin D → ℂ,
          c₀ * (∏ j : Fin D, ‖μ₀ - z j‖) ≤ degreeLENorm (c N) (∏ j : Fin D, (X - C (z j))) ∧
          degreeLENorm (c N) (∏ j : Fin D, (X - C (z j))) ≤
            C₀ * ∏ j : Fin D, (R + ‖μ₀ - z j‖)) := by rfl

@[simp, grind =]
theorem hasUniformRootBoundsAt_iff {c : (N : ℕ) → InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)}
    {μ₀ : ℂ} {R c₀ C₀ : ℝ} :
    HasUniformRootBoundsAt c μ₀ R c₀ C₀ ↔
      0 < R ∧ 0 < c₀ ∧ 0 < C₀ ∧
        ∀ (N D : ℕ), D ≤ N → ∀ z : Fin D → ℂ,
          c₀ * (∏ j : Fin D, ‖μ₀ - z j‖) ≤ degreeLENorm (c N) (∏ j : Fin D, (X - C (z j))) ∧
          degreeLENorm (c N) (∏ j : Fin D, (X - C (z j))) ≤
            C₀ * ∏ j : Fin D, (R + ‖μ₀ - z j‖) := by rfl

theorem HasUniformRootBoundsAt.radius_pos
    {c : (N : ℕ) → InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)} {μ₀ : ℂ} {R c₀ C₀ : ℝ}
    (h : HasUniformRootBoundsAt c μ₀ R c₀ C₀) : 0 < R := h.1

theorem HasUniformRootBoundsAt.lower_pos
    {c : (N : ℕ) → InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)} {μ₀ : ℂ} {R c₀ C₀ : ℝ}
    (h : HasUniformRootBoundsAt c μ₀ R c₀ C₀) : 0 < c₀ := h.2.1

theorem HasUniformRootBoundsAt.upper_pos
    {c : (N : ℕ) → InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)} {μ₀ : ℂ} {R c₀ C₀ : ℝ}
    (h : HasUniformRootBoundsAt c μ₀ R c₀ C₀) : 0 < C₀ := h.2.2.1

theorem HasUniformRootBoundsAt.mul_prod_le
    {c : (N : ℕ) → InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)} {μ₀ : ℂ} {R c₀ C₀ : ℝ}
    (h : HasUniformRootBoundsAt c μ₀ R c₀ C₀) {N D : ℕ} (hDN : D ≤ N) (z : Fin D → ℂ) :
    c₀ * (∏ j : Fin D, ‖μ₀ - z j‖) ≤ degreeLENorm (c N) (∏ j : Fin D, (X - C (z j))) :=
  (h.2.2.2 N D hDN z).1

theorem HasUniformRootBoundsAt.le_mul_prod
    {c : (N : ℕ) → InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)} {μ₀ : ℂ} {R c₀ C₀ : ℝ}
    (h : HasUniformRootBoundsAt c μ₀ R c₀ C₀) {N D : ℕ} (hDN : D ≤ N) (z : Fin D → ℂ) :
    degreeLENorm (c N) (∏ j : Fin D, (X - C (z j))) ≤ C₀ * ∏ j : Fin D, (R + ‖μ₀ - z j‖) :=
  (h.2.2.2 N D hDN z).2

/-- Existence of a center `μ₀ : ℂ` and positive constants `R, c₀, C₀` independent of `N` satisfying
`HasUniformRootBoundsAt`. -/
def HasUniformRootBounds (c : (N : ℕ) → InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) : Prop :=
  ∃ μ₀ R c₀ C₀, HasUniformRootBoundsAt c μ₀ R c₀ C₀

theorem hasUniformRootBounds_def (c : (N : ℕ) → InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) :
    HasUniformRootBounds c = ∃ μ₀ R c₀ C₀, HasUniformRootBoundsAt c μ₀ R c₀ C₀ := by rfl

@[simp, grind =]
theorem hasUniformRootBounds_iff {c : (N : ℕ) → InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)} :
    HasUniformRootBounds c ↔ ∃ μ₀ R c₀ C₀, HasUniformRootBoundsAt c μ₀ R c₀ C₀ := by rfl

theorem HasUniformRootBoundsAt.hasUniformRootBounds
    {c : (N : ℕ) → InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)} {μ₀ : ℂ} {R c₀ C₀ : ℝ}
    (h : HasUniformRootBoundsAt c μ₀ R c₀ C₀) : HasUniformRootBounds c :=
  ⟨μ₀, R, c₀, C₀, h⟩

/-- The shifted monomial Hilbertian norm family `monomialInnerCore μ₀` satisfies
`HasUniformRootBoundsAt` at `μ₀` with `R = 1`, `c₀ = 1`, and `C₀ = 1`. -/
theorem hasUniformRootBoundsAt_monomialInnerCore (μ₀ : ℂ) :
    HasUniformRootBoundsAt (monomialInnerCore μ₀) μ₀ 1 1 1 := by
  refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, fun N D hDN z ↦ ?_⟩
  set P : ℂ[X] := ∏ j : Fin D, (X - C (z j))
  rw [degreeLENorm_monomialInnerCore_of_mem μ₀ (prod_X_sub_C_mem_degreeLE hDN z), one_mul, one_mul]
  set R : ℂ[X] := P.comp (X + C μ₀)
  have hR_eq : R = ∏ j : Fin D, (X + C (μ₀ - z j)) := by
    simp only [R, P, prod_comp, sub_comp, X_comp, C_comp]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [add_sub_assoc, ← map_sub]
  refine ⟨?_, R.l2Norm_le_circleSupNorm.trans (circleSupNorm_le_iff.mpr fun w hw ↦ ?_)⟩
  · have hc0 : ‖R.coeff 0‖ = ∏ j : Fin D, ‖μ₀ - z j‖ := by
      rw [coeff_zero_eq_eval_zero, hR_eq, eval_prod, norm_prod]; simp
    exact hc0 ▸ R.norm_coeff_le_l2Norm 0
  · rw [hR_eq, eval_prod, norm_prod]
    gcongr with j
    simpa [hw] using norm_add_le w (μ₀ - z j)

/-- `monomialInnerCore μ₀` satisfies `HasUniformRootBounds`. -/
theorem hasUniformRootBounds_monomialInnerCore (μ₀ : ℂ) :
    HasUniformRootBounds (monomialInnerCore μ₀) :=
  (hasUniformRootBoundsAt_monomialInnerCore μ₀).hasUniformRootBounds

/-- Positive `[Nontrivial]` witness for `HasUniformRootBounds`. -/
theorem exists_hasUniformRootBounds :
    ∃ c : (N : ℕ) → InnerProductSpace.Core ℂ ↥(degreeLE ℂ N), HasUniformRootBounds c :=
  ⟨monomialInnerCore 0, hasUniformRootBounds_monomialInnerCore 0⟩

/-- Superexponentially scaled monomial Hilbertian norm family multiplying `monomialInnerCore 0 N` by
`(N + 1 : ℝ) ^ N` on `Polynomial.degreeLE ℂ N`. -/
@[instance_reducible]
def superexpMonomialInnerCore (N : ℕ) : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N) :=
  scaleInnerCore (monomialInnerCore 0 N) (pow_pos (Nat.cast_add_one_pos N) N)

theorem superexpMonomialInnerCore_def (N : ℕ) :
    superexpMonomialInnerCore N =
      scaleInnerCore (monomialInnerCore 0 N) (pow_pos (Nat.cast_add_one_pos N) N) := by rfl

@[simp]
theorem degreeLENorm_superexpMonomialInnerCore (N : ℕ) (Q : ℂ[X]) :
    degreeLENorm (superexpMonomialInnerCore N) Q =
      ((N + 1 : ℝ) ^ N) * degreeLENorm (monomialInnerCore 0 N) Q :=
  degreeLENorm_scaleInnerCore _ _ Q

/-- Scaling `monomialInnerCore 0 N` by `(N + 1 : ℝ) ^ N` violates
`HasUniformRootBounds`. -/
theorem not_hasUniformRootBounds_superexpMonomialInnerCore :
    ¬ HasUniformRootBounds superexpMonomialInnerCore := by
  rintro ⟨μ₀, R, c₀, C₀, hR, -, hC₀, hbounds⟩
  set B : ℝ := max 1 C₀ * (R + ‖μ₀‖)
  have hB_pos : 0 < B := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀))
    (add_pos_of_pos_of_nonneg hR (norm_nonneg μ₀))
  obtain ⟨k, hk⟩ := exists_nat_gt B
  set N : ℕ := k + 1
  have hupper := (hbounds N N le_rfl fun _ ↦ 0).2
  have hX_mem : (X ^ N : ℂ[X]) ∈ degreeLE ℂ N := mem_degreeLE.mpr (degree_X_pow_le N)
  rw [show (∏ _ : Fin N, (X - C (0 : ℂ))) = X ^ N by simp,
    degreeLENorm_superexpMonomialInnerCore, degreeLENorm_monomialInnerCore_zero_of_mem hX_mem,
    l2Norm_X_pow, mul_one] at hupper
  simp only [sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hupper
  have hC₀_pow : C₀ * (R + ‖μ₀‖) ^ N ≤ B ^ N := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) N)
    exact (le_max_right 1 C₀).trans
      ((pow_one (max 1 C₀)).symm.le.trans (pow_le_pow_right₀ (le_max_left 1 C₀) (Nat.succ_pos k)))
  have hlt : B ^ N < ((N : ℝ) + 1) ^ N := by
    refine pow_lt_pow_left₀ ?_ hB_pos.le (by omega)
    have hk' : B < (k : ℝ) := hk
    push_cast [N]; linarith
  linarith

/-- Negative `[Nontrivial]` witness refuting `HasUniformRootBounds`. -/
theorem exists_not_hasUniformRootBounds :
    ∃ c : (N : ℕ) → InnerProductSpace.Core ℂ ↥(degreeLE ℂ N), ¬ HasUniformRootBounds c :=
  ⟨superexpMonomialInnerCore, not_hasUniformRootBounds_superexpMonomialInnerCore⟩

/-- Fixed-degree monic root-product bounds with unit radius `R = 1` for a single
`InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)` and arbitrary center `μ₀ : ℂ`. -/
theorem exists_root_bounds_degreeLENorm_one {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) (μ₀ : ℂ) :
    ∃ c_N > 0, ∃ C_N > 0, ∀ (D : ℕ), D ≤ N → ∀ z : Fin D → ℂ,
      c_N * (∏ j : Fin D, ‖μ₀ - z j‖) ≤ degreeLENorm c (∏ j : Fin D, (X - C (z j))) ∧
      degreeLENorm c (∏ j : Fin D, (X - C (z j))) ≤ C_N * ∏ j : Fin D, (1 + ‖μ₀ - z j‖) := by
  obtain ⟨m, hm, M, hM, hequiv⟩ := exists_pos_equiv_degreeLENorm (monomialInnerCore μ₀ N) c
  have hmon := hasUniformRootBoundsAt_monomialInnerCore μ₀
  refine ⟨m, hm, M, hM, fun D hDN z ↦ ?_⟩
  have h1 := hmon.mul_prod_le hDN z
  have h2 := hmon.le_mul_prod hDN z
  rw [one_mul] at h1 h2
  exact ⟨(mul_le_mul_of_nonneg_left h1 hm.le).trans (hequiv _).1,
    (hequiv _).2.trans (mul_le_mul_of_nonneg_left h2 hM.le)⟩

/-- Fixed-degree monic root-product bounds for a single
`InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)` and arbitrary center `μ₀ : ℂ`. -/
theorem exists_root_bounds_degreeLENorm {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) (μ₀ : ℂ) :
    ∃ R > 0, ∃ c_N > 0, ∃ C_N > 0, ∀ (D : ℕ), D ≤ N → ∀ z : Fin D → ℂ,
      c_N * (∏ j : Fin D, ‖μ₀ - z j‖) ≤ degreeLENorm c (∏ j : Fin D, (X - C (z j))) ∧
      degreeLENorm c (∏ j : Fin D, (X - C (z j))) ≤ C_N * ∏ j : Fin D, (R + ‖μ₀ - z j‖) :=
  ⟨1, zero_lt_one, exists_root_bounds_degreeLENorm_one c μ₀⟩

/-- For every family `c : (N : ℕ) → InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)` and every
`μ₀ : ℂ`, there exist `R > 0` independent of `N` and `N`-dependent positive constants `c_N, C_N`
satisfying two-sided monic root-product bounds for all `D ≤ N` and `z : Fin D → ℂ`. -/
theorem exists_no_scale_root_bounds
    (c : (N : ℕ) → InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) (μ₀ : ℂ) :
    ∃ R > 0, ∃ c_N C_N : ℕ → ℝ,
      (∀ N, 0 < c_N N) ∧ (∀ N, 0 < C_N N) ∧
      ∀ (N D : ℕ), D ≤ N → ∀ z : Fin D → ℂ,
        c_N N * (∏ j : Fin D, ‖μ₀ - z j‖) ≤ degreeLENorm (c N) (∏ j : Fin D, (X - C (z j))) ∧
        degreeLENorm (c N) (∏ j : Fin D, (X - C (z j))) ≤
          C_N N * ∏ j : Fin D, (R + ‖μ₀ - z j‖) := by
  choose c_N hc_pos C_N hC_pos hbounds using fun N ↦ exists_root_bounds_degreeLENorm_one (c N) μ₀
  exact ⟨1, zero_lt_one, c_N, C_N, hc_pos, hC_pos, fun N D hDN z ↦ hbounds N D hDN z⟩

/-- Normalized polynomial root-product lower bound under fixed-degree upper root-product bounds
`(R, C_N)`: for any `Q ∈ Polynomial.degreeLE ℂ N` with `degreeLENorm c Q = 1` and any `z : ℂ`,
`C_N⁻¹ * (Q.roots.map fun ξ ↦ ‖z - ξ‖ / (R + ‖z - μ₀‖ + ‖z - ξ‖)).prod ≤ ‖Q.eval z‖`. -/
theorem inv_mul_prod_roots_le_norm_eval {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) {μ₀ : ℂ} {R C_N : ℝ}
    (hR : 0 < R) (hC_N : 0 < C_N)
    (hupper : ∀ (D : ℕ), D ≤ N → ∀ w : Fin D → ℂ,
      degreeLENorm c (∏ j : Fin D, (X - C (w j))) ≤ C_N * ∏ j : Fin D, (R + ‖μ₀ - w j‖))
    {Q : ℂ[X]} (hQ : Q ∈ degreeLE ℂ N) (hnorm : degreeLENorm c Q = 1) (z : ℂ) :
    C_N⁻¹ * (Q.roots.map fun ξ ↦ ‖z - ξ‖ / (R + ‖z - μ₀‖ + ‖z - ξ‖)).prod ≤ ‖Q.eval z‖ := by
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, degreeLENorm_zero] at hnorm; norm_num at hnorm
  have hsplit : Splits Q := IsAlgClosed.splits Q
  set L : List ℂ := Q.roots.toList
  set D : ℕ := L.length
  set w : Fin D → ℂ := L.get
  have hroots_eq : Q.roots = Multiset.ofList (List.ofFn w) := by
    rw [List.ofFn_get L]; exact (Multiset.coe_toList Q.roots).symm
  have hDN : D ≤ N := by
    have hcard : Q.roots.card = D := by simp [D, L]
    rw [← hcard, ← hsplit.natDegree_eq_card_roots]
    exact natDegree_le_of_degree_le (mem_degreeLE.mp hQ)
  set M : ℂ[X] := ∏ j : Fin D, (X - C (w j))
  have hQ_fact : Q = C Q.leadingCoeff * M := by
    conv_lhs => rw [hsplit.eq_prod_roots]
    congr 1
    rw [hroots_eq, Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn]; rfl
  have hnorm_M_eq : ‖Q.leadingCoeff‖ * degreeLENorm c M = 1 := by
    rw [← degreeLENorm_C_mul, ← hQ_fact, hnorm]
  have hM_upper : degreeLENorm c M ≤ C_N * ∏ j : Fin D, (R + ‖μ₀ - w j‖) := hupper D hDN w
  have hM_tri : C_N * (∏ j : Fin D, (R + ‖μ₀ - w j‖)) ≤
      C_N * ∏ j : Fin D, (R + ‖z - μ₀‖ + ‖z - w j‖) := by
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ ?_ ?_) hC_N.le
    · intro _ _; positivity
    · intro j _
      have htri : ‖μ₀ - w j‖ ≤ ‖z - μ₀‖ + ‖z - w j‖ := by
        calc ‖μ₀ - w j‖ = ‖(z - w j) - (z - μ₀)‖ := by ring_nf
          _ ≤ ‖z - w j‖ + ‖z - μ₀‖ := norm_sub_le _ _
          _ = ‖z - μ₀‖ + ‖z - w j‖ := add_comm _ _
      linarith
  have hden_pos : 0 < C_N * ∏ j : Fin D, (R + ‖z - μ₀‖ + ‖z - w j‖) :=
    mul_pos hC_N (Finset.prod_pos fun _ _ ↦ by positivity)
  have h1_le : 1 ≤ (C_N * ∏ j : Fin D, (R + ‖z - μ₀‖ + ‖z - w j‖)) * ‖Q.leadingCoeff‖ := by
    rw [mul_comm]
    exact hnorm_M_eq.symm.trans_le
      (mul_le_mul_of_nonneg_left (hM_upper.trans hM_tri) (norm_nonneg _))
  have hinv_le : (C_N * ∏ j : Fin D, (R + ‖z - μ₀‖ + ‖z - w j‖))⁻¹ ≤ ‖Q.leadingCoeff‖ :=
    (inv_le_iff_one_le_mul₀' hden_pos).mpr h1_le
  have heval_Q : ‖Q.eval z‖ = ‖Q.leadingCoeff‖ * ∏ j : Fin D, ‖z - w j‖ := by
    conv_lhs => rw [hQ_fact]
    rw [eval_mul, eval_C, eval_prod, norm_mul, norm_prod]
    simp only [eval_sub, eval_X, eval_C]
  have hprod_roots : (Q.roots.map fun ξ ↦ ‖z - ξ‖ / (R + ‖z - μ₀‖ + ‖z - ξ‖)).prod =
      (∏ j : Fin D, ‖z - w j‖) / ∏ j : Fin D, (R + ‖z - μ₀‖ + ‖z - w j‖) := by
    rw [hroots_eq, Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn,
      ← Finset.prod_div_distrib]
    rfl
  rw [hprod_roots, heval_Q]
  calc C_N⁻¹ * ((∏ j : Fin D, ‖z - w j‖) / ∏ j : Fin D, (R + ‖z - μ₀‖ + ‖z - w j‖))
      = (C_N * ∏ j : Fin D, (R + ‖z - μ₀‖ + ‖z - w j‖))⁻¹ * ∏ j : Fin D, ‖z - w j‖ := by
          rw [mul_inv, div_eq_mul_inv]; ring
    _ ≤ ‖Q.leadingCoeff‖ * ∏ j : Fin D, ‖z - w j‖ :=
        mul_le_mul_of_nonneg_right hinv_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- Degree-uniform normalized polynomial root-product lower bound under
`HasUniformRootBoundsAt c μ₀ R c₀ C₀`. -/
theorem HasUniformRootBoundsAt.inv_mul_prod_roots_le_norm_eval
    {c : (N : ℕ) → InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)} {μ₀ : ℂ} {R c₀ C₀ : ℝ}
    (h : HasUniformRootBoundsAt c μ₀ R c₀ C₀) {N : ℕ} {Q : ℂ[X]}
    (hQ : Q ∈ degreeLE ℂ N) (hnorm : degreeLENorm (c N) Q = 1) (z : ℂ) :
    C₀⁻¹ * (Q.roots.map fun ξ ↦ ‖z - ξ‖ / (R + ‖z - μ₀‖ + ‖z - ξ‖)).prod ≤ ‖Q.eval z‖ :=
  Papers.arxiv_1905_12954.inv_mul_prod_roots_le_norm_eval (c N) h.radius_pos h.upper_pos
    (fun _ hDN w ↦ h.le_mul_prod hDN w) hQ hnorm z

private lemma pow_card_le_multiset_prod {m : Multiset ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hle : ∀ x ∈ m, a ≤ x) : a ^ m.card ≤ m.prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.prod_cons]
    exact mul_le_mul (hle x (Multiset.mem_cons_self x s))
      (ih fun y hy ↦ hle y (Multiset.mem_cons_of_mem hy)) (pow_nonneg ha _)
      (ha.trans (hle x (Multiset.mem_cons_self x s)))

private lemma exists_mem_roots_div_le_rpow_of_bounds {N : ℕ} (hN : 1 ≤ N)
    (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) {μ₀ : ℂ} {R C_N : ℝ}
    (hR : 0 < R) (hC_N : 0 < C_N)
    (hupper : ∀ (D : ℕ), D ≤ N → ∀ w : Fin D → ℂ,
      degreeLENorm c (∏ j : Fin D, (X - C (w j))) ≤ C_N * ∏ j : Fin D, (R + ‖μ₀ - w j‖))
    {Q : ℂ[X]} (hQ : Q ∈ degreeLE ℂ N) (hnorm : degreeLENorm c Q = 1) {z : ℂ}
    (hsmall : C_N * ‖Q.eval z‖ < 1) :
    ∃ ξ ∈ Q.roots,
      ‖z - ξ‖ / (R + ‖z - μ₀‖ + ‖z - ξ‖) ≤ (C_N * ‖Q.eval z‖) ^ ((1 : ℝ) / (N : ℝ)) := by
  classical
  set φ : ℂ → ℝ := fun ξ ↦ ‖z - ξ‖ / (R + ‖z - μ₀‖ + ‖z - ξ‖)
  have hprod_le : (Q.roots.map φ).prod ≤ C_N * ‖Q.eval z‖ := by
    have hlow := inv_mul_prod_roots_le_norm_eval c hR hC_N hupper hQ hnorm z
    calc (Q.roots.map φ).prod = C_N * (C_N⁻¹ * (Q.roots.map φ).prod) := by
          rw [← mul_assoc, mul_inv_cancel₀ hC_N.ne', one_mul]
      _ ≤ C_N * ‖Q.eval z‖ := mul_le_mul_of_nonneg_left hlow hC_N.le
  have hroots_ne : Q.roots ≠ 0 := fun hemp ↦ by
    rw [hemp, Multiset.map_zero, Multiset.prod_zero] at hprod_le; linarith
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_min⟩ := Q.roots.toFinset.exists_min_image φ
    (Finset.nonempty_iff_ne_empty.mpr (Multiset.toFinset_eq_empty.not.mpr hroots_ne))
  have hφ_nonneg : 0 ≤ φ ξ₀ := div_nonneg (norm_nonneg _) (by positivity)
  have hφ_le_one : φ ξ₀ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [norm_nonneg (z - μ₀)])
  have hcard_le : Q.roots.card ≤ N :=
    (IsAlgClosed.splits Q).natDegree_eq_card_roots ▸ natDegree_le_of_degree_le (mem_degreeLE.mp hQ)
  have hcard_pow : φ ξ₀ ^ Q.roots.card ≤ (Q.roots.map φ).prod := by
    rw [← Multiset.card_map φ Q.roots]
    refine pow_card_le_multiset_prod hφ_nonneg fun y hy ↦ ?_
    obtain ⟨ξ, hξ, rfl⟩ := Multiset.mem_map.mp hy
    exact hξ₀_min ξ (Multiset.mem_toFinset.mpr hξ)
  have hpow_le : φ ξ₀ ^ N ≤ C_N * ‖Q.eval z‖ :=
    (pow_le_pow_of_le_one hφ_nonneg hφ_le_one hcard_le).trans (hcard_pow.trans hprod_le)
  refine ⟨ξ₀, Multiset.mem_toFinset.mp hξ₀_mem, ?_⟩
  calc φ ξ₀ = (φ ξ₀ ^ N) ^ ((1 : ℝ) / (N : ℝ)) := by
        rw [one_div, Real.pow_rpow_inv_natCast hφ_nonneg (by omega)]
    _ ≤ (C_N * ‖Q.eval z‖) ^ ((1 : ℝ) / (N : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg hφ_nonneg N) hpow_le (by positivity)

/-- Quantitative single-root ratio estimate under `HasUniformRootBoundsAt`. -/
theorem HasUniformRootBoundsAt.exists_mem_roots_div_le_rpow
    {c : (N : ℕ) → InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)} {μ₀ : ℂ} {R c₀ C₀ : ℝ}
    (h : HasUniformRootBoundsAt c μ₀ R c₀ C₀) {N : ℕ} (hN : 1 ≤ N) {Q : ℂ[X]}
    (hQ : Q ∈ degreeLE ℂ N) (hnorm : degreeLENorm (c N) Q = 1) {z : ℂ}
    (hsmall : C₀ * ‖Q.eval z‖ < 1) :
    ∃ ξ ∈ Q.roots,
      ‖z - ξ‖ / (R + ‖z - μ₀‖ + ‖z - ξ‖) ≤ (C₀ * ‖Q.eval z‖) ^ ((1 : ℝ) / (N : ℝ)) :=
  exists_mem_roots_div_le_rpow_of_bounds hN (c N) h.radius_pos h.upper_pos
    (fun _ hDN w ↦ h.le_mul_prod hDN w) hQ hnorm hsmall

/-- Unconditional single-point root localization: if `1 ≤ N` and a normalized polynomial family
`Q : ι → ℂ[X]` in `Polynomial.degreeLE ℂ N` satisfies `‖(Q S).eval z₀‖ → 0` along a filter `l`,
then there exists `C' > 0` such that eventually some root `ξ ∈ (Q S).roots` lies within
`C' * ‖(Q S).eval z₀‖ ^ ((1 : ℝ) / (N : ℝ))` of `z₀`. -/
theorem exists_mem_roots_norm_sub_le_rpow_of_tendsto {ι : Type*} {l : Filter ι} {N : ℕ}
    (hN : 1 ≤ N) (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) (z₀ : ℂ) {Q : ι → ℂ[X]}
    (hmem : ∀ᶠ S in l, Q S ∈ degreeLE ℂ N) (hnorm : ∀ᶠ S in l, degreeLENorm c (Q S) = 1)
    (htend : Tendsto (fun S ↦ ‖(Q S).eval z₀‖) l (𝓝 0)) :
    ∃ C' > 0, ∀ᶠ S in l, ∃ ξ ∈ (Q S).roots,
      ‖ξ - z₀‖ ≤ C' * ‖(Q S).eval z₀‖ ^ ((1 : ℝ) / (N : ℝ)) := by
  obtain ⟨_, -, C_N, hC_N, hbounds⟩ := exists_root_bounds_degreeLENorm_one c 0
  set C' : ℝ := 2 * (1 + ‖z₀‖) * C_N ^ ((1 : ℝ) / (N : ℝ))
  have hC'_pos : 0 < C' := mul_pos (by positivity) (Real.rpow_pos_of_pos hC_N _)
  have hev_small : ∀ᶠ S in l, ‖(Q S).eval z₀‖ < ((1 / 2 : ℝ) ^ N) / C_N :=
    htend.eventually (gt_mem_nhds (div_pos (pow_pos (by norm_num) N) hC_N))
  refine ⟨C', hC'_pos, (hmem.and (hnorm.and hev_small)).mono fun S ⟨hQS, hnormS, hlt⟩ ↦ ?_⟩
  have hCN_lt_half : C_N * ‖(Q S).eval z₀‖ < (1 / 2 : ℝ) ^ N := (lt_div_iff₀' hC_N).mp hlt
  have hCN_lt_one : C_N * ‖(Q S).eval z₀‖ < 1 :=
    hCN_lt_half.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨ξ, hξ, hratio⟩ := exists_mem_roots_div_le_rpow_of_bounds hN c zero_lt_one hC_N
    (fun D hDN w ↦ (hbounds D hDN w).2) hQS hnormS hCN_lt_one
  rw [sub_zero] at hratio
  have hrpow_half : (C_N * ‖(Q S).eval z₀‖) ^ ((1 : ℝ) / (N : ℝ)) ≤ 1 / 2 := by
    calc (C_N * ‖(Q S).eval z₀‖) ^ ((1 : ℝ) / (N : ℝ))
        ≤ ((1 / 2 : ℝ) ^ N) ^ ((1 : ℝ) / (N : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hCN_lt_half.le (by positivity)
      _ = 1 / 2 := by
          rw [show (1 : ℝ) / (N : ℝ) = ((N : ℝ))⁻¹ from one_div (N : ℝ),
            Real.pow_rpow_inv_natCast (by norm_num) (by omega)]
  have hφ_half : ‖z₀ - ξ‖ / (1 + ‖z₀‖ + ‖z₀ - ξ‖) ≤ 1 / 2 := hratio.trans hrpow_half
  have hdist_le : ‖z₀ - ξ‖ ≤ 1 + ‖z₀‖ := by
    have h1 := (div_le_iff₀ (by positivity : 0 < 1 + ‖z₀‖ + ‖z₀ - ξ‖)).mp hφ_half
    linarith
  refine ⟨ξ, hξ, ?_⟩
  rw [norm_sub_rev]
  calc ‖z₀ - ξ‖
      = (1 + ‖z₀‖ + ‖z₀ - ξ‖) * (‖z₀ - ξ‖ / (1 + ‖z₀‖ + ‖z₀ - ξ‖)) :=
        (mul_div_cancel₀ _ (by positivity)).symm
    _ ≤ (2 * (1 + ‖z₀‖)) * ((C_N * ‖(Q S).eval z₀‖) ^ ((1 : ℝ) / (N : ℝ))) :=
        mul_le_mul (by linarith) hratio (by positivity) (by positivity)
    _ = C' * ‖(Q S).eval z₀‖ ^ ((1 : ℝ) / (N : ℝ)) := by
        rw [Real.mul_rpow hC_N.le (norm_nonneg _)]; dsimp [C']; ring

private lemma exists_pos_sep_of_injective {N : ℕ} {lam : Fin N → ℂ}
    (hinj : Function.Injective lam) :
    ∃ δ > 0, ∀ i j : Fin N, i ≠ j → 3 * δ ≤ ‖lam i - lam j‖ := by
  let pairs : Finset (Fin N × Fin N) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
  by_cases hne : pairs.Nonempty
  · set m : ℝ := pairs.inf' hne fun p ↦ ‖lam p.1 - lam p.2‖
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun p hp ↦
      norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne (Finset.mem_filter.mp hp).2))
    refine ⟨m / 3, by positivity, fun i j hij ↦ ?_⟩
    have hmem : (i, j) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩
    have hle : m ≤ ‖lam i - lam j‖ :=
      Finset.inf'_le (fun p : Fin N × Fin N ↦ ‖lam p.1 - lam p.2‖) hmem
    linarith
  · refine ⟨1, zero_lt_one, fun i j hij ↦ False.elim (hne ⟨(i, j), ?_⟩)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩

private lemma multiset_eq_of_nodup_mem_and_card_le {α : Type*} {M R : Multiset α}
    (hnodup : M.Nodup) (hmem : ∀ x ∈ M, x ∈ R) (hcard : R.card ≤ M.card) : M = R := by
  classical
  refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr fun a ↦ ?_) hcard
  by_cases ha : a ∈ M
  · rw [Multiset.count_eq_one_of_mem hnodup ha]
    exact Multiset.one_le_count_iff_mem.mpr (hmem a ha)
  · rw [Multiset.count_eq_zero.mpr ha]; exact Nat.zero_le _

private lemma eventually_exists_bijection_roots_lt {ι : Type*} {l : Filter ι} {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) {lam : Fin N → ℂ}
    (hinj : Function.Injective lam) {Q : ι → ℂ[X]}
    (hmem : ∀ᶠ S in l, Q S ∈ degreeLE ℂ N) (hnorm : ∀ᶠ S in l, degreeLENorm c (Q S) = 1)
    (htend : ∀ j : Fin N, Tendsto (fun S ↦ ‖(Q S).eval (lam j)‖) l (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ S in l, (Q S).natDegree = N ∧ (Q S).roots.card = N ∧
      ∃ σ : Fin N → ℂ, Multiset.ofList (List.ofFn σ) = (Q S).roots ∧
        ∀ j : Fin N, ‖σ j - lam j‖ < r := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · refine (hmem.and hnorm).mono fun S ⟨hQS, _⟩ ↦ ?_
    have hdeg0 : (Q S).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (natDegree_le_of_degree_le (mem_degreeLE.mp hQS))
    have hcard0 : (Q S).roots.card = 0 := by
      rw [← (IsAlgClosed.splits (Q S)).natDegree_eq_card_roots, hdeg0]
    refine ⟨hdeg0, hcard0, Fin.elim0, ?_, fun j ↦ j.elim0⟩
    rw [List.ofFn_zero, Multiset.coe_nil, Multiset.card_eq_zero.mp hcard0]
  · obtain ⟨δ, hδ_pos, hsep⟩ := exists_pos_sep_of_injective hinj
    set ρ : ℝ := min r δ
    have hρ_pos : 0 < ρ := lt_min hr hδ_pos
    have hloc_each : ∀ j : Fin N, ∀ᶠ S in l, ∃ ξ ∈ (Q S).roots, ‖ξ - lam j‖ < ρ := fun j ↦ by
      obtain ⟨C', hC'_pos, hev⟩ := exists_mem_roots_norm_sub_le_rpow_of_tendsto hN_pos c (lam j)
        hmem hnorm (htend j)
      have h_eval_small : ∀ᶠ S in l, ‖(Q S).eval (lam j)‖ < (ρ / C') ^ (N : ℝ) :=
        (htend j).eventually (gt_mem_nhds (Real.rpow_pos_of_pos (div_pos hρ_pos hC'_pos) _))
      refine (hev.and h_eval_small).mono fun S ⟨⟨ξ, hξ, hbound⟩, hlt⟩ ↦ ⟨ξ, hξ, ?_⟩
      have h1 : ‖(Q S).eval (lam j)‖ ^ ((1 : ℝ) / (N : ℝ)) < ρ / C' := by
        calc ‖(Q S).eval (lam j)‖ ^ ((1 : ℝ) / (N : ℝ))
            < ((ρ / C') ^ (N : ℝ)) ^ ((1 : ℝ) / (N : ℝ)) :=
              Real.rpow_lt_rpow (norm_nonneg _) hlt (by positivity)
          _ = ρ / C' := by
              rw [← Real.rpow_mul (div_nonneg hρ_pos.le hC'_pos.le),
                mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
      exact hbound.trans_lt ((lt_div_iff₀' hC'_pos).mp h1)
    refine (hmem.and (eventually_all.mpr hloc_each)).mono fun S ⟨hQS, hall⟩ ↦ ?_
    choose σ hσ_mem hσ_lt using hall
    have hσ_inj : Function.Injective σ := fun i j hij ↦ by
      by_contra hne_ij
      have h3δ := hsep i j hne_ij
      have htri : ‖lam i - lam j‖ ≤ ‖σ i - lam i‖ + ‖σ j - lam j‖ := by
        calc ‖lam i - lam j‖ = ‖(lam i - σ i) + (σ j - lam j)‖ := by rw [hij]; ring_nf
          _ ≤ ‖lam i - σ i‖ + ‖σ j - lam j‖ := norm_add_le _ _
          _ = ‖σ i - lam i‖ + ‖σ j - lam j‖ := by rw [norm_sub_rev]
      linarith [(hσ_lt i).trans_le (min_le_right r δ), (hσ_lt j).trans_le (min_le_right r δ)]
    have hmult_eq : Multiset.ofList (List.ofFn σ) = (Q S).roots :=
      multiset_eq_of_nodup_mem_and_card_le
        (Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr hσ_inj))
        (fun x hx ↦ by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hx); exact hσ_mem j)
        (by
          rw [Multiset.coe_card, List.length_ofFn,
            ← (IsAlgClosed.splits (Q S)).natDegree_eq_card_roots]
          exact natDegree_le_of_degree_le (mem_degreeLE.mp hQS))
    have hcard_eq : (Q S).roots.card = N := by
      rw [← hmult_eq, Multiset.coe_card, List.length_ofFn]
    exact ⟨(IsAlgClosed.splits (Q S)).natDegree_eq_card_roots.trans hcard_eq, hcard_eq,
      σ, hmult_eq, fun j ↦ (hσ_lt j).trans_le (min_le_left r δ)⟩

/-- If `lam : Fin N → ℂ` is injective and a normalized family `Q : ι → ℂ[X]` in
`Polynomial.degreeLE ℂ N` satisfies `‖(Q S).eval (lam j)‖ → 0` for every `j : Fin N`, then
eventually `(Q S).natDegree = N` and `(Q S).roots.card = N`. -/
theorem eventually_natDegree_and_card_roots_eq_of_tendsto {ι : Type*} {l : Filter ι} {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) {lam : Fin N → ℂ}
    (hinj : Function.Injective lam) {Q : ι → ℂ[X]}
    (hmem : ∀ᶠ S in l, Q S ∈ degreeLE ℂ N) (hnorm : ∀ᶠ S in l, degreeLENorm c (Q S) = 1)
    (htend : ∀ j : Fin N, Tendsto (fun S ↦ ‖(Q S).eval (lam j)‖) l (𝓝 0)) :
    ∀ᶠ S in l, (Q S).natDegree = N ∧ (Q S).roots.card = N :=
  (eventually_exists_bijection_roots_lt c hinj hmem hnorm htend zero_lt_one).mono
    fun _ ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩

private lemma div_add_mono {A a b : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (A + a) ≤ b / (A + b) := by
  have hb : 0 ≤ b := ha.trans hab
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Linear simple-root localization via pigeonhole separation: if `lam : Fin N → ℂ` is injective and
`‖(Q S).eval (lam j)‖ → 0` for every `j : Fin N`, there exist positive constants `C' : Fin N → ℝ`
such that eventually `(Q S).roots` is enumerated by `σ : Fin N → ℂ` satisfying
`‖σ j - lam j‖ ≤ C' j * ‖(Q S).eval (lam j)‖` for every `j : Fin N`. -/
theorem exists_roots_localization_of_tendsto {ι : Type*} {l : Filter ι} {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) {lam : Fin N → ℂ}
    (hinj : Function.Injective lam) {Q : ι → ℂ[X]}
    (hmem : ∀ᶠ S in l, Q S ∈ degreeLE ℂ N) (hnorm : ∀ᶠ S in l, degreeLENorm c (Q S) = 1)
    (htend : ∀ j : Fin N, Tendsto (fun S ↦ ‖(Q S).eval (lam j)‖) l (𝓝 0)) :
    ∃ C' : Fin N → ℝ, (∀ j : Fin N, 0 < C' j) ∧
      ∀ᶠ S in l,
        (∃ σ : Fin N → ℂ, Multiset.ofList (List.ofFn σ) = (Q S).roots ∧
          ∀ j : Fin N, ‖σ j - lam j‖ ≤ C' j * ‖(Q S).eval (lam j)‖) ∧
        (∀ j : Fin N, ∃ ξ ∈ (Q S).roots, ‖ξ - lam j‖ ≤ C' j * ‖(Q S).eval (lam j)‖) := by
  obtain ⟨_, -, C_N, hC_N, hbounds⟩ := exists_root_bounds_degreeLENorm_one c 0
  obtain ⟨δ, hδ_pos, hsep⟩ := exists_pos_sep_of_injective hinj
  set α : Fin N → ℝ := fun j ↦ ((2 * δ) / (1 + ‖lam j‖ + 2 * δ)) ^ (N - 1)
  have hα_pos : ∀ j : Fin N, 0 < α j := fun _ ↦ pow_pos (by positivity) (N - 1)
  set C' : Fin N → ℝ := fun j ↦ C_N * (1 + ‖lam j‖ + δ) / α j
  have hC'_pos : ∀ j : Fin N, 0 < C' j := fun j ↦ div_pos (by positivity) (hα_pos j)
  have hev_bij := eventually_exists_bijection_roots_lt c hinj hmem hnorm htend hδ_pos
  refine ⟨C', hC'_pos,
    (hmem.and (hnorm.and hev_bij)).mono fun S ⟨hQS, hnormS, _, _, σ, hσ_eq, hσ_lt⟩ ↦ ?_⟩
  have hlin : ∀ j : Fin N, ‖σ j - lam j‖ ≤ C' j * ‖(Q S).eval (lam j)‖ := fun j ↦ by
    have hlow := inv_mul_prod_roots_le_norm_eval c zero_lt_one hC_N
      (fun D hDN w ↦ (hbounds D hDN w).2) hQS hnormS (lam j)
    rw [sub_zero, ← hσ_eq, Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn]
      at hlow
    have hfactor_j : ‖σ j - lam j‖ / (1 + ‖lam j‖ + δ) ≤
        ‖lam j - σ j‖ / (1 + ‖lam j‖ + ‖lam j - σ j‖) := by
      rw [norm_sub_rev (lam j) (σ j)]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by linarith [hσ_lt j])
    have hfactor_other : α j ≤
        ∏ i ∈ Finset.univ.erase j, ‖lam j - σ i‖ / (1 + ‖lam j‖ + ‖lam j - σ i‖) := by
      calc α j = ∏ _i ∈ Finset.univ.erase j, ((2 * δ) / (1 + ‖lam j‖ + 2 * δ)) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
              Fintype.card_fin]
        _ ≤ ∏ i ∈ Finset.univ.erase j, ‖lam j - σ i‖ / (1 + ‖lam j‖ + ‖lam j - σ i‖) := by
            refine Finset.prod_le_prod₀ ?_ ?_
            · intro _ _; positivity
            · intro i hi
              have h3δ := hsep j i (Finset.ne_of_mem_erase hi).symm
              have htri : ‖lam j - lam i‖ ≤ ‖lam j - σ i‖ + ‖σ i - lam i‖ := by
                calc ‖lam j - lam i‖ = ‖(lam j - σ i) + (σ i - lam i)‖ := by ring_nf
                  _ ≤ ‖lam j - σ i‖ + ‖σ i - lam i‖ := norm_add_le _ _
              exact div_add_mono (by positivity) (by positivity) (by linarith [hσ_lt i])
    have hprod_ge : (‖σ j - lam j‖ / (1 + ‖lam j‖ + δ)) * α j ≤
        ∏ i : Fin N, ‖lam j - σ i‖ / (1 + ‖lam j‖ + ‖lam j - σ i‖) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      exact mul_le_mul hfactor_j hfactor_other (hα_pos j).le (by positivity)
    have hcomb := (mul_le_mul_of_nonneg_left hprod_ge (inv_nonneg.mpr hC_N.le)).trans hlow
    have hpos_den : 0 < 1 + ‖lam j‖ + δ := by positivity
    have hαj : α j ≠ 0 := (hα_pos j).ne'
    have hCN_ne : C_N ≠ 0 := hC_N.ne'
    calc ‖σ j - lam j‖
        = C' j * (C_N⁻¹ * ((‖σ j - lam j‖ / (1 + ‖lam j‖ + δ)) * α j)) := by
          dsimp [C']; field_simp [hpos_den.ne']
      _ ≤ C' j * ‖(Q S).eval (lam j)‖ := mul_le_mul_of_nonneg_left hcomb (hC'_pos j).le
  refine ⟨⟨σ, hσ_eq, hlin⟩, fun j ↦ ⟨σ j, ?_, hlin j⟩⟩
  rw [← hσ_eq]; exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)

/-- Uniform positive lower bound on any compact set `E ⊆ ℂ` disjoint from `Set.range lam` for a
normalized family `Q : ι → ℂ[X]` whose values at the distinct points `lam j` tend to `0`. -/
theorem exists_pos_le_norm_eval_on_isCompact_of_tendsto {ι : Type*} {l : Filter ι} {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) {lam : Fin N → ℂ}
    (hinj : Function.Injective lam) {Q : ι → ℂ[X]}
    (hmem : ∀ᶠ S in l, Q S ∈ degreeLE ℂ N) (hnorm : ∀ᶠ S in l, degreeLENorm c (Q S) = 1)
    (htend : ∀ j : Fin N, Tendsto (fun S ↦ ‖(Q S).eval (lam j)‖) l (𝓝 0))
    {E : Set ℂ} (hE : IsCompact E) (hdisj : Disjoint E (Set.range lam)) :
    ∃ δ_E > 0, ∀ᶠ S in l, ∀ μ ∈ E, δ_E ≤ ‖(Q S).eval μ‖ := by
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · exact ⟨1, zero_lt_one, Eventually.of_forall fun _ _ hμ ↦ False.elim hμ⟩
  obtain ⟨_, -, C_N, hC_N, hbounds⟩ := exists_root_bounds_degreeLENorm_one c 0
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · refine ⟨C_N⁻¹, inv_pos.mpr hC_N, (hmem.and hnorm).mono fun S ⟨hQS, hnormS⟩ μ _ ↦ ?_⟩
    have hlow := inv_mul_prod_roots_le_norm_eval c zero_lt_one hC_N
      (fun D hDN w ↦ (hbounds D hDN w).2) hQS hnormS μ
    have hcard0 : (Q S).roots.card = 0 := by
      rw [← (IsAlgClosed.splits (Q S)).natDegree_eq_card_roots]
      exact Nat.eq_zero_of_le_zero (natDegree_le_of_degree_le (mem_degreeLE.mp hQS))
    simpa [Multiset.card_eq_zero.mp hcard0] using hlow
  · obtain ⟨B, hB⟩ := hE.isBounded.exists_norm_le
    have hB0 : 0 ≤ B := (norm_nonneg hE_ne.some).trans (hB hE_ne.some hE_ne.some_mem)
    have hdist_each : ∀ i : Fin N, ∃ d > 0, ∀ μ ∈ E, d ≤ ‖μ - lam i‖ := fun i ↦ by
      obtain ⟨μ₀, hμ₀E, hmin⟩ := hE.exists_isMinOn hE_ne
        ((continuous_id.sub continuous_const).norm.continuousOn)
      exact ⟨‖μ₀ - lam i‖, norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦
        hdisj.le_bot ⟨hμ₀E, heq ▸ mem_range_self i⟩), fun μ hμ ↦ hmin hμ⟩
    choose d hd_pos hd_le using hdist_each
    have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hN_pos⟩⟩
    set η : ℝ := (Finset.univ.inf' huniv_ne d) / 2
    have hη_pos : 0 < η := half_pos ((Finset.lt_inf'_iff huniv_ne).mpr fun i _ ↦ hd_pos i)
    have hev_bij := eventually_exists_bijection_roots_lt c hinj hmem hnorm htend hη_pos
    refine ⟨C_N⁻¹ * (η / (1 + B + η)) ^ N,
      mul_pos (inv_pos.mpr hC_N) (pow_pos (by positivity) N),
      (hmem.and (hnorm.and hev_bij)).mono
        fun S ⟨hQS, hnormS, _, _, σ, hσ_eq, hσ_lt⟩ μ hμ ↦ ?_⟩
    have hlow := inv_mul_prod_roots_le_norm_eval c zero_lt_one hC_N
      (fun D hDN w ↦ (hbounds D hDN w).2) hQS hnormS μ
    rw [sub_zero, ← hσ_eq, Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn]
      at hlow
    refine (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hC_N.le)).trans hlow
    calc (η / (1 + B + η)) ^ N = ∏ _i : Fin N, (η / (1 + B + η)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin N, ‖μ - σ i‖ / (1 + ‖μ‖ + ‖μ - σ i‖) := by
          refine Finset.prod_le_prod₀ ?_ ?_
          · intro _ _; positivity
          · intro i _
            have h2η : 2 * η ≤ ‖μ - lam i‖ := by
              have hinf := Finset.inf'_le d (Finset.mem_univ i)
              have hdμ := hd_le i μ hμ
              dsimp [η]; linarith
            have htri : ‖μ - lam i‖ ≤ ‖μ - σ i‖ + ‖σ i - lam i‖ := by
              calc ‖μ - lam i‖ = ‖(μ - σ i) + (σ i - lam i)‖ := by ring_nf
                _ ≤ ‖μ - σ i‖ + ‖σ i - lam i‖ := norm_add_le _ _
            exact (div_le_div_of_nonneg_left hη_pos.le (by positivity)
              (by linarith [hB μ hμ])).trans
              (div_add_mono (by positivity) hη_pos.le (by linarith [hσ_lt i]))

/-- **Reusable Pigeonhole Simple-Root Localization Theorem**: if `lam : Fin N → ℂ` is injective,
`c : InnerProductSpace.Core ℂ ↥(Polynomial.degreeLE ℂ N)`, `Q : ℕ → ℂ[X]` satisfies
`Q S ∈ Polynomial.degreeLE ℂ N` and `degreeLENorm c (Q S) = 1` eventually as `S → ∞`, and
`‖(Q S).eval (lam j)‖ → 0` for every `j : Fin N`, then:
(i) eventually `(Q S).natDegree = N` and `(Q S).roots.card = N`;
(ii) there exists `C' : Fin N → ℝ` (`∀ j, 0 < C' j`) such that eventually `(Q S).roots` is
enumerated by `σ : Fin N → ℂ` with `‖σ j - lam j‖ ≤ C' j * ‖(Q S).eval (lam j)‖` (and hence
`∃ ξ ∈ (Q S).roots, ‖ξ - lam j‖ ≤ C' j * ‖(Q S).eval (lam j)‖` for every `j : Fin N`);
(iii) on any compact `E ⊆ ℂ` disjoint from `Set.range lam`, `‖(Q S).eval μ‖` is eventually bounded
away from `0` uniformly in `μ ∈ E`. -/
theorem pigeonhole_simple_root_localization {N : ℕ}
    (c : InnerProductSpace.Core ℂ ↥(degreeLE ℂ N)) {lam : Fin N → ℂ}
    (hinj : Function.Injective lam) {Q : ℕ → ℂ[X]}
    (hmem : ∀ᶠ S in atTop, Q S ∈ degreeLE ℂ N)
    (hnorm : ∀ᶠ S in atTop, degreeLENorm c (Q S) = 1)
    (htend : ∀ j : Fin N, Tendsto (fun S ↦ ‖(Q S).eval (lam j)‖) atTop (𝓝 0)) :
    (∀ᶠ S in atTop, (Q S).natDegree = N ∧ (Q S).roots.card = N) ∧
    (∃ C' : Fin N → ℝ, (∀ j : Fin N, 0 < C' j) ∧
      ∀ᶠ S in atTop,
        (∃ σ : Fin N → ℂ, Multiset.ofList (List.ofFn σ) = (Q S).roots ∧
          ∀ j : Fin N, ‖σ j - lam j‖ ≤ C' j * ‖(Q S).eval (lam j)‖) ∧
        (∀ j : Fin N, ∃ ξ ∈ (Q S).roots, ‖ξ - lam j‖ ≤ C' j * ‖(Q S).eval (lam j)‖)) ∧
    (∀ ⦃E : Set ℂ⦄, IsCompact E → Disjoint E (Set.range lam) →
      ∃ δ_E > 0, ∀ᶠ S in atTop, ∀ μ ∈ E, δ_E ≤ ‖(Q S).eval μ‖) :=
  ⟨eventually_natDegree_and_card_roots_eq_of_tendsto c hinj hmem hnorm htend,
    exists_roots_localization_of_tendsto c hinj hmem hnorm htend,
    fun _ hE hdisj ↦
      exists_pos_le_norm_eval_on_isCompact_of_tendsto c hinj hmem hnorm htend hE hdisj⟩

end RootBoundsAndLocalization

/-! ### 4. Jordan-Curve $L^2(\Gamma)$ Hilbertian Norms and Countable-Set Avoidance -/

section JordanCurveNorms

/-- Normalized arclength $L^2(\Gamma)$ `InnerProductSpace.Core` on `Polynomial.degreeLE ℂ N` for any
rectifiable planar Jordan curve `Γ ⊆ ℂ`. -/
@[instance_reducible]
def curveL2InnerCore {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ)
    (hlen : MeasureTheory.Measure.hausdorffMeasure 1 Γ ≠ ⊤) (N : ℕ) :
    InnerProductSpace.Core ℂ ↥(degreeLE ℂ N) where
  inner P Q := Complex.curveL2Inner Γ P.1 Q.1
  conj_inner_symm P Q := Complex.curveL2Inner_conj_symm Γ Q.1 P.1
  re_inner_nonneg P := by
    change 0 ≤ (Complex.curveL2Inner Γ P.1 P.1).re
    rw [Complex.curveL2Inner_self_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _
  add_left P Q R := Complex.curveL2Inner_add_left hΓ.isCompact.isBounded P.1 Q.1 R.1
  smul_left P Q r := Complex.curveL2Inner_smul_left Γ r P.1 Q.1
  definite P h0 := by
    rw [Complex.curveL2Inner_self_eq_norm_sq, ← Complex.ofReal_pow] at h0
    exact Subtype.ext ((Complex.curveL2Norm_eq_zero_iff hΓ hlen.lt_top).mp
      (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp h0)))

@[simp]
theorem curveL2InnerCore_inner_apply {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ)
    (hlen : MeasureTheory.Measure.hausdorffMeasure 1 Γ ≠ ⊤) (N : ℕ)
    (P Q : ↥(degreeLE ℂ N)) :
    (curveL2InnerCore hΓ hlen N).inner P Q = Complex.curveL2Inner Γ P.1 Q.1 := by rfl

/-- On `Polynomial.degreeLE ℂ N`, `degreeLENorm (curveL2InnerCore hΓ hlen N)` coincides
with `Complex.curveL2Norm Γ`. -/
theorem degreeLENorm_curveL2InnerCore_of_mem {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ)
    (hlen : MeasureTheory.Measure.hausdorffMeasure 1 Γ ≠ ⊤) {N : ℕ} {Q : ℂ[X]}
    (hQ : Q ∈ degreeLE ℂ N) :
    degreeLENorm (curveL2InnerCore hΓ hlen N) Q = Complex.curveL2Norm Γ Q := by
  rw [degreeLENorm_of_mem _ hQ, curveL2InnerCore_inner_apply,
    Complex.curveL2Inner_self_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re,
    Real.sqrt_sq (Complex.curveL2Norm_nonneg Γ Q)]

/-- Hierarchical orthonormal polynomial Parseval identity for `curveL2InnerCore`: if
`φ : ℕ → ℂ[X]` satisfies `(φ j).natDegree = j` and is orthonormal under `Complex.curveL2Inner Γ`,
then `degreeLENorm (curveL2InnerCore hΓ hlen N) Q = √(∑ j ∈ range (N + 1), ‖⟨φ_j, Q⟩_{L^2(Γ)}‖^2)`
for every `Q ∈ Polynomial.degreeLE ℂ N`. -/
theorem degreeLENorm_curveL2InnerCore_eq_sqrt_sum {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ)
    (hlen : MeasureTheory.Measure.hausdorffMeasure 1 Γ ≠ ⊤) {φ : ℕ → ℂ[X]}
    (hdeg : ∀ j, (φ j).natDegree = j)
    (horth : ∀ i j, Complex.curveL2Inner Γ (φ i) (φ j) = if i = j then 1 else 0)
    {N : ℕ} {Q : ℂ[X]} (hQ : Q ∈ degreeLE ℂ N) :
    degreeLENorm (curveL2InnerCore hΓ hlen N) Q =
      Real.sqrt (∑ j ∈ Finset.range (N + 1), ‖Complex.curveL2Inner Γ (φ j) Q‖ ^ 2) := by
  rw [degreeLENorm_curveL2InnerCore_of_mem hΓ hlen hQ]
  exact Complex.curveL2Norm_eq_sqrt_sum_of_degreeLE hΓ.isCompact.isBounded hdeg horth hQ

/-- Coordinate-sum form of the hierarchical orthonormal polynomial norm identity: for any
degree-graded `L^2(Γ)`-orthonormal sequence `φ : ℕ → ℂ[X]` and coefficients `q : ℕ → ℂ`,
`degreeLENorm (curveL2InnerCore hΓ hlen N) (∑ j ∈ range (N + 1), C (q j) * φ j)` equals
`√(∑ j ∈ range (N + 1), ‖q j‖ ^ 2)`. -/
theorem degreeLENorm_curveL2InnerCore_sum_orthonormal {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ)
    (hlen : MeasureTheory.Measure.hausdorffMeasure 1 Γ ≠ ⊤) {φ : ℕ → ℂ[X]}
    (hdeg : ∀ j, (φ j).natDegree = j)
    (horth : ∀ i j, Complex.curveL2Inner Γ (φ i) (φ j) = if i = j then 1 else 0)
    (N : ℕ) (q : ℕ → ℂ) :
    degreeLENorm (curveL2InnerCore hΓ hlen N)
      (∑ j ∈ Finset.range (N + 1), C (q j) * φ j) =
      Real.sqrt (∑ j ∈ Finset.range (N + 1), ‖q j‖ ^ 2) := by
  set Q : ℂ[X] := ∑ j ∈ Finset.range (N + 1), C (q j) * φ j
  have hQ_mem : Q ∈ degreeLE ℂ N := by
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    rw [← smul_eq_C_mul]
    refine Submodule.smul_mem _ (q j) ?_
    rw [mem_degreeLE]
    exact degree_le_of_natDegree_le ((hdeg j).trans_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  rw [degreeLENorm_curveL2InnerCore_eq_sqrt_sum hΓ hlen hdeg horth hQ_mem]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hcoeff : Complex.curveL2Inner Γ (φ i) Q = q i := by
    dsimp [Q]
    rw [curveL2Inner_sum_right hΓ.isCompact.isBounded]
    have hterm : ∀ j ∈ Finset.range (N + 1),
        Complex.curveL2Inner Γ (φ i) (C (q j) * φ j) = if i = j then q j else 0 := fun j _ ↦ by
      rw [Complex.curveL2Inner_C_mul_right, horth i j]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]; simp [hi]
  rw [hcoeff]

/-- For every rectifiable Jordan curve `Γ ⊆ ℂ` and interior point `μ₀ ∈ TauCeti.jordanInside Γ`,
`curveL2InnerCore hΓ hlen` satisfies `HasUniformRootBoundsAt` at `μ₀` with
explicit constants `R = Metric.infDist μ₀ Γ + Metric.diam Γ`,
`c₀ = 2 * π * Metric.infDist μ₀ Γ / (μH[1] Γ).toReal`, and `C₀ = 1`. -/
theorem hasUniformRootBoundsAt_curveL2InnerCore {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ)
    (hlen : MeasureTheory.Measure.hausdorffMeasure 1 Γ ≠ ⊤)
    {μ₀ : ℂ} (hμ₀ : μ₀ ∈ TauCeti.jordanInside Γ) :
    HasUniformRootBoundsAt (curveL2InnerCore hΓ hlen) μ₀
      (Metric.infDist μ₀ Γ + Metric.diam Γ)
      (2 * Real.pi * Metric.infDist μ₀ Γ /
        (MeasureTheory.Measure.hausdorffMeasure 1 Γ).toReal) 1 := by
  have hd : 0 < Metric.infDist μ₀ Γ := Complex.infDist_pos_of_mem_jordanInside hΓ hμ₀
  have hL : 0 < (MeasureTheory.Measure.hausdorffMeasure 1 Γ).toReal :=
    Complex.hausdorffMeasure_toReal_pos hΓ hlen.lt_top
  refine ⟨add_pos_of_pos_of_nonneg hd Metric.diam_nonneg,
    div_pos (mul_pos Real.two_pi_pos hd) hL, zero_lt_one, fun N D hDN z ↦ ?_⟩
  rw [degreeLENorm_curveL2InnerCore_of_mem hΓ hlen (prod_X_sub_C_mem_degreeLE hDN z), one_mul]
  exact ⟨Complex.mul_prod_norm_sub_le_curveL2Norm hΓ hlen.lt_top hμ₀ D z,
    Complex.curveL2Norm_prod_X_sub_C_le hΓ hlen.lt_top μ₀ D z⟩

/-- Every interior point `μ₀ ∈ TauCeti.jordanInside Γ` of a rectifiable Jordan curve `Γ ⊆ ℂ`
admits positive constants `R, c₀, C₀` witnessing `HasUniformRootBoundsAt` for
`curveL2InnerCore hΓ hlen`. -/
theorem exists_hasUniformRootBoundsAt_curveL2InnerCore {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ)
    (hlen : MeasureTheory.Measure.hausdorffMeasure 1 Γ ≠ ⊤)
    {μ₀ : ℂ} (hμ₀ : μ₀ ∈ TauCeti.jordanInside Γ) :
    ∃ R c₀ C₀, HasUniformRootBoundsAt (curveL2InnerCore hΓ hlen) μ₀ R c₀ C₀ :=
  ⟨_, _, _, hasUniformRootBoundsAt_curveL2InnerCore hΓ hlen hμ₀⟩

/-- `curveL2InnerCore hΓ hlen` satisfies `HasUniformRootBounds`. -/
theorem hasUniformRootBounds_curveL2InnerCore {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ)
    (hlen : MeasureTheory.Measure.hausdorffMeasure 1 Γ ≠ ⊤) :
    HasUniformRootBounds (curveL2InnerCore hΓ hlen) := by
  obtain ⟨μ₀, hμ₀⟩ := hΓ.jordanInside_nonempty
  exact (hasUniformRootBoundsAt_curveL2InnerCore hΓ hlen hμ₀).hasUniformRootBounds

private lemma hausdorffMeasure_sphere_ne_top (c : ℂ) (r : ℝ) :
    MeasureTheory.Measure.hausdorffMeasure 1 (Metric.sphere c r) ≠ ⊤ := by
  rw [← Measure.euclideanHausdorffMeasure_one, Complex.euclideanHausdorffMeasure_sphere]
  exact ENNReal.ofReal_ne_top

/-- `monomialInnerCore μ₀ N` is equal as an `InnerProductSpace.Core` to
`curveL2InnerCore` on the unit circle `Metric.sphere μ₀ 1`. -/
theorem monomialInnerCore_eq_curveL2InnerCore_sphere (μ₀ : ℂ)
    (hΓ : TauCeti.IsJordanCurve (Metric.sphere μ₀ 1))
    (hlen : MeasureTheory.Measure.hausdorffMeasure 1 (Metric.sphere μ₀ 1) ≠ ⊤) (N : ℕ) :
    monomialInnerCore μ₀ N = curveL2InnerCore hΓ hlen N :=
  innerProductSpace_core_ext (monomialInnerCore_inner_eq_curveL2Inner_sphere μ₀ N)

/-- Every point `μ₁ ∈ Metric.ball μ₀ 1` in the open unit disk around `μ₀` satisfies
`HasUniformRootBoundsAt` for `monomialInnerCore μ₀`. -/
theorem exists_hasUniformRootBoundsAt_monomialInnerCore_of_mem_ball (μ₀ : ℂ) {μ₁ : ℂ}
    (hμ₁ : μ₁ ∈ Metric.ball μ₀ 1) :
    ∃ R c₀ C₀, HasUniformRootBoundsAt (monomialInnerCore μ₀) μ₁ R c₀ C₀ := by
  have hmem_in : μ₁ ∈ TauCeti.jordanInside (Metric.sphere μ₀ 1) := by
    rwa [TauCeti.jordanInside_sphere μ₀ zero_le_one]
  have heq : monomialInnerCore μ₀ =
      curveL2InnerCore (TauCeti.isJordanCurve_sphere μ₀ zero_lt_one)
        (hausdorffMeasure_sphere_ne_top μ₀ 1) :=
    _root_.funext fun N ↦ monomialInnerCore_eq_curveL2InnerCore_sphere μ₀ _ _ N
  rw [heq]
  exact exists_hasUniformRootBoundsAt_curveL2InnerCore _ _ hmem_in

private lemma exists_notMem_of_isOpen_nonempty_countable {U Λ : Set ℂ} (hU : IsOpen U)
    (hne : U.Nonempty) (hΛ : Λ.Countable) : ∃ z ∈ U, z ∉ Λ := by
  have hpos : 0 < volume U := hU.measure_pos volume hne
  have hzero : volume Λ = 0 := hΛ.measure_zero volume
  have hdiff : (U \ Λ).Nonempty := by
    by_contra! hemp
    rw [Set.sdiff_eq_empty] at hemp
    exact hpos.ne' (measure_mono_null hemp hzero)
  exact ⟨hdiff.some, hdiff.some_mem.1, hdiff.some_mem.2⟩

/-- For any rectifiable Jordan curve `Γ ⊆ ℂ` and any countable set `Λ ⊆ ℂ`, there exists a center
`μ₁ ∉ Λ` at which `curveL2InnerCore hΓ hlen` satisfies
`HasUniformRootBoundsAt`. -/
theorem exists_notMem_hasUniformRootBoundsAt_curveL2InnerCore {Γ : Set ℂ}
    (hΓ : TauCeti.IsJordanCurve Γ) (hlen : MeasureTheory.Measure.hausdorffMeasure 1 Γ ≠ ⊤)
    {Λ : Set ℂ} (hΛ : Λ.Countable) :
    ∃ μ₁ ∉ Λ, ∃ R c₀ C₀, HasUniformRootBoundsAt (curveL2InnerCore hΓ hlen) μ₁ R c₀ C₀ := by
  obtain ⟨μ₁, hμ₁_in, hμ₁_notMem⟩ := exists_notMem_of_isOpen_nonempty_countable
    hΓ.isOpen_jordanInside hΓ.jordanInside_nonempty hΛ
  exact ⟨μ₁, hμ₁_notMem, exists_hasUniformRootBoundsAt_curveL2InnerCore hΓ hlen hμ₁_in⟩

/-- For any `μ₀ : ℂ` and any countable set `Λ ⊆ ℂ`, there exists a center `μ₁ ∉ Λ` at which
`monomialInnerCore μ₀` satisfies `HasUniformRootBoundsAt`. -/
theorem exists_notMem_hasUniformRootBoundsAt_monomialInnerCore (μ₀ : ℂ) {Λ : Set ℂ}
    (hΛ : Λ.Countable) :
    ∃ μ₁ ∉ Λ, ∃ R c₀ C₀, HasUniformRootBoundsAt (monomialInnerCore μ₀) μ₁ R c₀ C₀ := by
  obtain ⟨μ₁, hμ₁_ball, hμ₁_notMem⟩ := exists_notMem_of_isOpen_nonempty_countable
    Metric.isOpen_ball ⟨μ₀, Metric.mem_ball_self zero_lt_one⟩ hΛ
  exact ⟨μ₁, hμ₁_notMem, exists_hasUniformRootBoundsAt_monomialInnerCore_of_mem_ball μ₀ hμ₁_ball⟩

end JordanCurveNorms

end Papers.arxiv_1905_12954
