module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Bilyk, Alexey Glazyrin, Ryan
   Matzke, Josiah Park, Oleksandr Vlasiuk, "Energy on spheres and discreteness of minimizing
   measures", arXiv:1908.10354 (v1), https://arxiv.org/abs/1908.10354, DOI:
   https://doi.org/10.1016/j.jfa.2021.108995. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.BallSphere
public import Papers.arxiv_1908_10354.Defs

import PaperLib.Geometry.Sphere.Cap
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_1908_10354.GreatCircleKernel
import Papers.arxiv_1908_10354.PotentialTheory
import Papers.arxiv_1908_10354.SphereDiffOp

/-!
# Empty Interior of Support for $p$-Frame Energy Minimizers

This module completes the proof of the main $p$-frame theorem of Bilyk–Glazyrin–Matzke–Park–Vlasiuk
(`arXiv:1908.10354v1`, Section 4): for any $d \ge 2$ and any positive non-even-integer exponent
$p \in (0, \infty) \setminus 2\mathbb{N}$, every Borel probability measure minimizing the $p$-frame
energy $I_{|t|^p}(\mu)$ on $\mathbb{S}^{d-1} \subset \mathbb{R}^d$ has support with empty
interior.

The proof combines two mutually exclusive properties of any interior point
$z \in (\mathrm{supp}\,\mu)^\circ$:
1. **Proposition 4.2**: $\mathrm{supp}\,\mu \cap z^\perp = \emptyset$,
   derived by evaluating the $p$-frame quadratic form on the great-circle Vandermonde
   configuration near $z$ plus an orthogonal point $y \in \mathrm{supp}\,\mu \cap z^\perp$
   (`exists_neg_pFrame_quadForm_greatCircle`) against positive semidefiniteness on the support
   (`isSpherePosDefOn_support_of_minimizer`).
2. **Proposition 4.3**: $\mathrm{supp}\,\mu \cap z^\perp \neq \emptyset$,
   derived by folding $\mu$ into the hemisphere centered at $z$ via `hemisphereFoldMeasure z μ`,
   deducing constancy of the positive-hemisphere potential on an open neighborhood of $z$ from
   equilibrium potential theory (`spherePotential_eq_sphereEnergy_of_mem_support`), and invoking
   the iterated spherical differential operator contradiction
   (`not_constOn_posHemisphere_rpow_integral`). We also formalize the direct analytic-continuation
   shortcut along a great circle for odd integers $p = 2k + 1$.

Finally, we establish sharpness of the dimension hypothesis $d \ge 2$ via a Dirac minimizer on
$\mathbb{S}^0 \subset \mathbb{R}^1$ whose support has nonempty interior, and jointly inhabit the
hypotheses of Theorem 1.3 on $\mathbb{S}^2 \subset \mathbb{R}^3$ at $p = 3/2$.

## Main declarations

- **Hemisphere folding measure**:
  `Papers.arxiv_1908_10354.hemisphereFoldMeasure`,
  `Papers.arxiv_1908_10354.hemisphereFoldMeasure_def`,
  `Papers.arxiv_1908_10354.isProbabilityMeasure_hemisphereFoldMeasure`,
  `Papers.arxiv_1908_10354.hemisphereFoldMeasure_apply_pos`,
  `Papers.arxiv_1908_10354.hemisphereFoldMeasure_apply_neg`,
  `Papers.arxiv_1908_10354.hemisphereFoldMeasure_apply_eq`,
  `Papers.arxiv_1908_10354.spherePotential_hemisphereFoldMeasure_pFrame`,
  `Papers.arxiv_1908_10354.sphereEnergy_hemisphereFoldMeasure_pFrame`,
  `Papers.arxiv_1908_10354.isSphereEnergyMinimizer_hemisphereFoldMeasure_pFrame`,
  `Papers.arxiv_1908_10354.support_hemisphereFoldMeasure_subset_posHemisphere`,
  `Papers.arxiv_1908_10354.mem_interior_support_hemisphereFoldMeasure`.
- **Orthogonality dichotomy and main theorem**:
  `Papers.arxiv_1908_10354.disjoint_support_orthogonal_of_mem_interior_pFrame_minimizer`,
  `Papers.arxiv_1908_10354.odd_nat_hemisphere_rpow_contradiction`,
  `Papers.arxiv_1908_10354.nonempty_support_inter_orthogonal_of_mem_interior_pFrame_minimizer`,
  `Papers.arxiv_1908_10354.interior_support_eq_empty_of_isSphereEnergyMinimizer_pFrame`.
- **Sharpness and intended-domain non-vacuity**:
  `Papers.arxiv_1908_10354.exists_pFrame_minimizer_nonempty_interior_dim_one`,
  `Papers.arxiv_1908_10354.exists_pFrame_minimizer_dim_three_three_halves`.

## Source correspondence

Coverage of `arXiv:1908.10354v1` (Section 4):
- Proposition 4.2:
  `Papers.arxiv_1908_10354.disjoint_support_orthogonal_of_mem_interior_pFrame_minimizer`.
- Hemisphere fold measure $\mu_z$ (proof of Proposition 4.3):
  `Papers.arxiv_1908_10354.hemisphereFoldMeasure`,
  `Papers.arxiv_1908_10354.isProbabilityMeasure_hemisphereFoldMeasure`,
  `Papers.arxiv_1908_10354.hemisphereFoldMeasure_apply_pos`,
  `Papers.arxiv_1908_10354.hemisphereFoldMeasure_apply_neg`,
  `Papers.arxiv_1908_10354.hemisphereFoldMeasure_apply_eq`,
  `Papers.arxiv_1908_10354.sphereEnergy_hemisphereFoldMeasure_pFrame`,
  `Papers.arxiv_1908_10354.isSphereEnergyMinimizer_hemisphereFoldMeasure_pFrame`,
  `Papers.arxiv_1908_10354.support_hemisphereFoldMeasure_subset_posHemisphere`,
  `Papers.arxiv_1908_10354.mem_interior_support_hemisphereFoldMeasure`.
- Odd-integer analytic shortcut remark (proof of Proposition 4.3):
  `Papers.arxiv_1908_10354.odd_nat_hemisphere_rpow_contradiction`.
- Proposition 4.3:
  `Papers.arxiv_1908_10354.nonempty_support_inter_orthogonal_of_mem_interior_pFrame_minimizer`.
- Theorem 1.3:
  `Papers.arxiv_1908_10354.interior_support_eq_empty_of_isSphereEnergyMinimizer_pFrame`.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace Papers.arxiv_1908_10354

local notation:max "Eucl" d:max => EuclideanSpace ℝ (Fin d)
local notation:max "Sph" d:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### 1. Hemisphere Folding Measure and Its API -/

section HemisphereFold

variable {d : ℕ}

private noncomputable def sphereNegEquiv (d : ℕ) : Sph d ≃ᵐ Sph d where
  toEquiv := Equiv.neg (Sph d)
  measurable_toFun := continuous_neg.measurable
  measurable_invFun := continuous_neg.measurable

private lemma isOpen_posHemisphere (z : Sph d) :
    IsOpen {x : Sph d | 0 < ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ} :=
  isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)

private lemma isOpen_negHemisphere (z : Sph d) :
    IsOpen {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ < 0} :=
  isOpen_lt (continuous_const.inner continuous_subtype_val) continuous_const

private lemma isClosed_eqHemisphere (z : Sph d) :
    IsClosed {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ = 0} :=
  isClosed_eq (continuous_const.inner continuous_subtype_val) continuous_const

private lemma hemisphere_disjoint_pos_neg (z : Sph d) :
    Disjoint {x : Sph d | 0 < ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ}
      {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ < 0} :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦
    lt_asymm (mem_ofPred_eq.mp h1) (mem_ofPred_eq.mp h2)

private lemma hemisphere_disjoint_union_eq (z : Sph d) :
    Disjoint ({x : Sph d | 0 < ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ} ∪
        {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ < 0})
      {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ = 0} := by
  refine Set.disjoint_left.mpr fun _ h1 h2 ↦ ?_
  rw [mem_ofPred_eq] at h2
  rcases h1 with hpos | hneg
  · exact ne_of_gt (mem_ofPred_eq.mp hpos) h2
  · exact ne_of_lt (mem_ofPred_eq.mp hneg) h2

private lemma hemisphere_union_univ (z : Sph d) :
    ({x : Sph d | 0 < ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ} ∪
      {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ < 0}) ∪
      {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ = 0} = univ := by
  ext x
  simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
  rcases lt_trichotomy 0 ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr h.symm
  · exact Or.inl (Or.inr h)

private lemma neg_preimage_eq_image (E : Set (Sph d)) :
    (Neg.neg : Sph d → Sph d) ⁻¹' E = Neg.neg '' E := by
  ext x
  simp only [mem_preimage, mem_image]
  exact ⟨fun hx ↦ ⟨-x, hx, neg_neg x⟩, fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, neg_neg]; exact hy⟩

/-- The hemisphere-folded measure `μ_z` obtained by reflecting the mass of `μ` in the negative
open hemisphere `{x | ⟪z, x⟫_ℝ < 0}` antipodally into `{x | 0 < ⟪z, x⟫_ℝ}`, while keeping the mass
in `{x | 0 < ⟪z, x⟫_ℝ}` and on the equator `{x | ⟪z, x⟫_ℝ = 0}` fixed. -/
noncomputable def hemisphereFoldMeasure (z : Sph d) (μ : Measure (Sph d)) : Measure (Sph d) :=
  μ.restrict {x : Sph d | 0 < ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ} +
    (μ.restrict {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ < 0}).map Neg.neg +
    μ.restrict {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ = 0}

/-- Definitional formula for `Papers.arxiv_1908_10354.hemisphereFoldMeasure`. -/
theorem hemisphereFoldMeasure_def (z : Sph d) (μ : Measure (Sph d)) :
    hemisphereFoldMeasure z μ =
      μ.restrict {x : Sph d | 0 < ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ} +
        (μ.restrict {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ < 0}).map Neg.neg +
        μ.restrict {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ = 0} := by rfl

private lemma hemisphereFoldMeasure_apply_eq_sum (z : Sph d) (μ : Measure (Sph d))
    (E : Set (Sph d)) :
    hemisphereFoldMeasure z μ E =
      μ (E ∩ {x : Sph d | 0 < ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ}) +
        μ ((Neg.neg : Sph d → Sph d) ⁻¹' E ∩ {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ < 0}) +
        μ (E ∩ {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ = 0}) := by
  rw [hemisphereFoldMeasure_def, _root_.add_apply, _root_.add_apply]
  change μ.restrict _ E + ((μ.restrict _).map (sphereNegEquiv d)) E + μ.restrict _ E = _
  rw [Measure.restrict_apply' (isOpen_posHemisphere z).measurableSet,
    MeasurableEquiv.map_apply, Measure.restrict_apply' (isOpen_negHemisphere z).measurableSet,
    Measure.restrict_apply' (isClosed_eqHemisphere z).measurableSet]
  rfl

/-- Folding a Borel probability measure into the hemisphere centered at `z` preserves total mass
and yields a Borel probability measure. -/
theorem isProbabilityMeasure_hemisphereFoldMeasure (z : Sph d) (μ : Measure (Sph d))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (hemisphereFoldMeasure z μ) := by
  refine ⟨?_⟩
  rw [hemisphereFoldMeasure_apply_eq_sum, preimage_univ, univ_inter, univ_inter, univ_inter,
    ← measure_union (hemisphere_disjoint_pos_neg z) (isOpen_negHemisphere z).measurableSet,
    ← measure_union (hemisphere_disjoint_union_eq z) (isClosed_eqHemisphere z).measurableSet,
    hemisphere_union_univ z, measure_univ]

/-- On any subset `E` of the open positive hemisphere `{x | 0 < ⟪z, x⟫_ℝ}`, the folded measure
satisfies `hemisphereFoldMeasure z μ E = μ (Neg.neg '' E ∪ E)`. -/
theorem hemisphereFoldMeasure_apply_pos (z : Sph d) (μ : Measure (Sph d)) {E : Set (Sph d)}
    (hE : E ⊆ {x : Sph d | 0 < ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ}) :
    hemisphereFoldMeasure z μ E = μ (Neg.neg '' E ∪ E) := by
  have hnegE : Neg.neg '' E ⊆ {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ < 0} := by
    rintro _ ⟨y, hy, rfl⟩
    change ⟪(z : Eucl d), ((-y : Sph d) : Eucl d)⟫_ℝ < 0
    rw [coe_neg_sphere, inner_neg_right]
    linarith [show 0 < ⟪(z : Eucl d), (y : Eucl d)⟫_ℝ from hE hy]
  have hpos_i : E ∩ {x : Sph d | 0 < ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ} = E := inter_eq_left.mpr hE
  have hneg_i : (Neg.neg : Sph d → Sph d) ⁻¹' E ∩
      {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ < 0} = Neg.neg '' E := by
    rw [neg_preimage_eq_image, inter_eq_left.mpr hnegE]
  have heq_i : E ∩ {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ = 0} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x ⟨hxE, hx0⟩ ↦
      ne_of_gt (mem_ofPred_eq.mp (hE hxE)) (mem_ofPred_eq.mp hx0)
  have hU_i : (Neg.neg '' E ∪ E) ∩ {x : Sph d | 0 < ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ} = E := by
    ext x
    refine ⟨fun ⟨hmem, hxpos⟩ ↦ ?_, fun hxE ↦ ⟨Or.inr hxE, hE hxE⟩⟩
    rcases hmem with hxneg | hxE
    · exact (lt_asymm (mem_ofPred_eq.mp hxpos) (mem_ofPred_eq.mp (hnegE hxneg))).elim
    · exact hxE
  have hU_d : (Neg.neg '' E ∪ E) \ {x : Sph d | 0 < ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ} =
      Neg.neg '' E := by
    ext x
    refine ⟨fun ⟨hmem, hxnot⟩ ↦ ?_, fun hxneg ↦ ⟨Or.inl hxneg, fun hxpos ↦
      lt_asymm (mem_ofPred_eq.mp hxpos) (mem_ofPred_eq.mp (hnegE hxneg))⟩⟩
    rcases hmem with hxneg | hxE
    · exact hxneg
    · exact (hxnot (hE hxE)).elim
  have hsplit := measure_inter_add_sdiff (μ := μ) (Neg.neg '' E ∪ E)
    (isOpen_posHemisphere z).measurableSet
  rw [hU_i, hU_d] at hsplit
  rw [hemisphereFoldMeasure_apply_eq_sum, hpos_i, hneg_i, heq_i, measure_empty, add_zero]
  exact hsplit

/-- On any subset `E` of the open negative hemisphere `{x | ⟪z, x⟫_ℝ < 0}`, the folded measure
vanishes: `hemisphereFoldMeasure z μ E = 0`. -/
theorem hemisphereFoldMeasure_apply_neg (z : Sph d) (μ : Measure (Sph d)) {E : Set (Sph d)}
    (hE : E ⊆ {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ < 0}) :
    hemisphereFoldMeasure z μ E = 0 := by
  have hpos_i : E ∩ {x : Sph d | 0 < ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x ⟨hxE, hxpos⟩ ↦
      lt_asymm (mem_ofPred_eq.mp (hE hxE)) (mem_ofPred_eq.mp hxpos)
  have hneg_i : (Neg.neg : Sph d → Sph d) ⁻¹' E ∩
      {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ < 0} = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x ⟨hxpre, hxneg⟩ ↦ ?_
    have h1 : ⟪(z : Eucl d), ((-x : Sph d) : Eucl d)⟫_ℝ < 0 := hE hxpre
    rw [coe_neg_sphere, inner_neg_right] at h1
    linarith [show ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ < 0 from hxneg]
  have heq_i : E ∩ {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ = 0} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x ⟨hxE, hx0⟩ ↦
      ne_of_lt (mem_ofPred_eq.mp (hE hxE)) (mem_ofPred_eq.mp hx0)
  rw [hemisphereFoldMeasure_apply_eq_sum, hpos_i, hneg_i, heq_i, measure_empty, add_zero, add_zero]

/-- On any subset `E` of the equator `{x | ⟪z, x⟫_ℝ = 0}`, the folded measure agrees with `μ`:
`hemisphereFoldMeasure z μ E = μ E`. -/
theorem hemisphereFoldMeasure_apply_eq (z : Sph d) (μ : Measure (Sph d)) {E : Set (Sph d)}
    (hE : E ⊆ {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ = 0}) :
    hemisphereFoldMeasure z μ E = μ E := by
  have hpos_i : E ∩ {x : Sph d | 0 < ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x ⟨hxE, hxpos⟩ ↦
      ne_of_gt (mem_ofPred_eq.mp hxpos) (mem_ofPred_eq.mp (hE hxE))
  have hneg_i : (Neg.neg : Sph d → Sph d) ⁻¹' E ∩
      {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ < 0} = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x ⟨hxpre, hxneg⟩ ↦ ?_
    have h1 : ⟪(z : Eucl d), ((-x : Sph d) : Eucl d)⟫_ℝ = 0 := hE hxpre
    rw [coe_neg_sphere, inner_neg_right, neg_eq_zero] at h1
    exact ne_of_lt (mem_ofPred_eq.mp hxneg) h1
  have heq_i : E ∩ {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ = 0} = E := inter_eq_left.mpr hE
  rw [hemisphereFoldMeasure_apply_eq_sum, hpos_i, hneg_i, heq_i, measure_empty, zero_add, zero_add]

private lemma integral_hemisphereFoldMeasure_of_even (z : Sph d) (μ : Measure (Sph d))
    [IsFiniteMeasure μ] {g : Sph d → ℝ} (hg_cont : Continuous g) (hg_even : ∀ x, g (-x) = g x) :
    ∫ y, g y ∂(hemisphereFoldMeasure z μ) = ∫ y, g y ∂μ := by
  let Hpos := {x : Sph d | 0 < ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ}
  let Hneg := {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ < 0}
  let Heq := {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ = 0}
  have hfin_map : IsFiniteMeasure ((μ.restrict Hneg).map Neg.neg) :=
    ⟨by
      change ((μ.restrict Hneg).map (sphereNegEquiv d)) univ < ⊤
      rw [MeasurableEquiv.map_apply]
      exact measure_lt_top _ _⟩
  have hint (ρ : Measure (Sph d)) [IsFiniteMeasure ρ] : Integrable g ρ :=
    hg_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [hemisphereFoldMeasure_def]
  change ∫ y, g y ∂(μ.restrict Hpos + (μ.restrict Hneg).map Neg.neg + μ.restrict Heq) = _
  rw [integral_add_measure (hint _) (hint _), integral_add_measure (hint _) (hint _),
    integral_map continuous_neg.measurable.aemeasurable hg_cont.aestronglyMeasurable]
  simp_rw [hg_even]
  rw [← setIntegral_union (hemisphere_disjoint_pos_neg z) (isOpen_negHemisphere z).measurableSet
        (hint μ).integrableOn (hint μ).integrableOn,
    ← setIntegral_union (hemisphere_disjoint_union_eq z) (isClosed_eqHemisphere z).measurableSet
        (hint μ).integrableOn (hint μ).integrableOn,
    hemisphere_union_univ z, setIntegral_univ]

/-- Because the $p$-frame kernel `|⟪x, y⟫_ℝ|^p` is even in `y`, the hemisphere-folded measure
`hemisphereFoldMeasure z μ` generates the exact same $p$-frame potential as `μ`. -/
theorem spherePotential_hemisphereFoldMeasure_pFrame {p : ℝ} (hp : 0 ≤ p) (z : Sph d)
    (μ : Measure (Sph d)) [IsFiniteMeasure μ] (x : Sph d) :
    spherePotential (pFrameKernel p) (hemisphereFoldMeasure z μ) x =
      spherePotential (pFrameKernel p) μ x := by
  rw [spherePotential_def, spherePotential_def]
  exact integral_hemisphereFoldMeasure_of_even z μ
    ((continuous_pFrameKernel hp).comp (continuous_const.inner continuous_subtype_val))
    fun y ↦ by simp only [coe_neg_sphere, inner_neg_right, pFrameKernel_neg]

/-- Folding a finite measure into the hemisphere centered at `z` leaves its $p$-frame energy
invariant for every `p ≥ 0`. -/
theorem sphereEnergy_hemisphereFoldMeasure_pFrame {p : ℝ} (hp : 0 ≤ p) (z : Sph d)
    (μ : Measure (Sph d)) [IsFiniteMeasure μ] :
    sphereEnergy (pFrameKernel p) (hemisphereFoldMeasure z μ) =
      sphereEnergy (pFrameKernel p) μ := by
  rw [sphereEnergy_eq_integral_spherePotential, sphereEnergy_eq_integral_spherePotential]
  simp_rw [spherePotential_hemisphereFoldMeasure_pFrame hp z μ]
  exact integral_hemisphereFoldMeasure_of_even z μ
    (continuous_spherePotential (continuousOn_pFrameKernel hp) μ)
    fun x ↦ by
      simp only [spherePotential_def, coe_neg_sphere, inner_neg_left, pFrameKernel_neg]

/-- If `μ` minimizes the $p$-frame energy (`p ≥ 0`), then so does its hemisphere fold
`hemisphereFoldMeasure z μ`. -/
theorem isSphereEnergyMinimizer_hemisphereFoldMeasure_pFrame {p : ℝ} (hp : 0 ≤ p) (z : Sph d)
    {μ : Measure (Sph d)} (hμ : IsSphereEnergyMinimizer (pFrameKernel p) μ) :
    IsSphereEnergyMinimizer (pFrameKernel p) (hemisphereFoldMeasure z μ) := by
  have : IsProbabilityMeasure μ := (isSphereEnergyMinimizer_iff.mp hμ).1
  refine isSphereEnergyMinimizer_iff.mpr ⟨isProbabilityMeasure_hemisphereFoldMeasure z μ,
    fun ν hν ↦ ?_⟩
  rw [sphereEnergy_hemisphereFoldMeasure_pFrame hp z μ]
  exact (isSphereEnergyMinimizer_iff.mp hμ).2 ν hν

/-- If `μ.support` is disjoint from the equator `z^⊥`, then `(hemisphereFoldMeasure z μ).support`
lies strictly inside the open positive hemisphere `{y | 0 < ⟪z, y⟫_ℝ}`. -/
theorem support_hemisphereFoldMeasure_subset_posHemisphere (z : Sph d) (μ : Measure (Sph d))
    (hdisj : μ.support ∩ {y : Sph d | ⟪(y : Eucl d), (z : Eucl d)⟫_ℝ = 0} = ∅) :
    (hemisphereFoldMeasure z μ).support ⊆ {y : Sph d | 0 < ⟪(z : Eucl d), (y : Eucl d)⟫_ℝ} := by
  intro y hy
  change 0 < ⟪(z : Eucl d), (y : Eucl d)⟫_ℝ
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hpos : 0 < hemisphereFoldMeasure z μ {x : Sph d | ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ < 0} :=
      (Measure.mem_support_iff_forall y).mp hy _ ((isOpen_negHemisphere z).mem_nhds hlt)
    rw [hemisphereFoldMeasure_apply_neg z μ Subset.rfl] at hpos
    exact lt_irrefl 0 hpos
  · have hy_not : y ∉ μ.support := fun hys ↦ by
      have hmem : y ∈ μ.support ∩ {x : Sph d | ⟪(x : Eucl d), (z : Eucl d)⟫_ℝ = 0} :=
        ⟨hys, mem_ofPred_eq.mpr (by rwa [real_inner_comm])⟩
      rw [hdisj] at hmem
      exact hmem
    have hny_not : -y ∉ μ.support := fun hnys ↦ by
      have hmem : -y ∈ μ.support ∩ {x : Sph d | ⟪(x : Eucl d), (z : Eucl d)⟫_ℝ = 0} :=
        ⟨hnys, mem_ofPred_eq.mpr (by
          rw [coe_neg_sphere, inner_neg_left, real_inner_comm, heq, neg_zero])⟩
      rw [hdisj] at hmem
      exact hmem
    let U : Set (Sph d) := μ.supportᶜ ∩ (Neg.neg : Sph d → Sph d) ⁻¹' μ.supportᶜ
    have hU_open : IsOpen U :=
      Measure.isClosed_support.isOpen_compl.inter
        (Measure.isClosed_support.isOpen_compl.preimage continuous_neg)
    have hyU : y ∈ U := ⟨hy_not, hny_not⟩
    have hU_pos : 0 < hemisphereFoldMeasure z μ U :=
      (Measure.mem_support_iff_forall y).mp hy U (hU_open.mem_nhds hyU)
    have hμU : μ U = 0 := measure_mono_null inter_subset_left Measure.measure_compl_support
    have hμnU : μ ((Neg.neg : Sph d → Sph d) ⁻¹' U) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) Measure.measure_compl_support
      have hx' : -(-x) ∈ μ.supportᶜ := hx.2
      rwa [neg_neg] at hx'
    have hU_zero : hemisphereFoldMeasure z μ U = 0 := by
      rw [hemisphereFoldMeasure_apply_eq_sum, measure_mono_null inter_subset_left hμU,
        measure_mono_null inter_subset_left hμnU, measure_mono_null inter_subset_left hμU,
        add_zero, add_zero]
    rw [hU_zero] at hU_pos
    exact lt_irrefl 0 hU_pos

/-- If `z` lies in the interior of `μ.support`, then `z` also lies in the interior of
`(hemisphereFoldMeasure z μ).support`. -/
theorem mem_interior_support_hemisphereFoldMeasure (z : Sph d) (μ : Measure (Sph d))
    (hz : z ∈ interior μ.support) :
    z ∈ interior (hemisphereFoldMeasure z μ).support := by
  let V : Set (Sph d) := interior μ.support ∩ {x : Sph d | 0 < ⟪(z : Eucl d), (x : Eucl d)⟫_ℝ}
  have hV_open : IsOpen V := isOpen_interior.inter (isOpen_posHemisphere z)
  have hzV : z ∈ V := ⟨hz, by
    change 0 < ⟪(z : Eucl d), (z : Eucl d)⟫_ℝ
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp z.property, one_pow]
    exact zero_lt_one⟩
  have hV_sub : V ⊆ (hemisphereFoldMeasure z μ).support := by
    intro x hx
    rw [Measure.mem_support_iff_forall]
    intro U hU
    have hU' : U ∩ {w : Sph d | 0 < ⟪(z : Eucl d), (w : Eucl d)⟫_ℝ} ∈ 𝓝 x :=
      inter_mem hU ((isOpen_posHemisphere z).mem_nhds hx.2)
    have hpos : 0 < μ (U ∩ {w : Sph d | 0 < ⟪(z : Eucl d), (w : Eucl d)⟫_ℝ}) :=
      (Measure.mem_support_iff_forall x).mp (interior_subset hx.1) _ hU'
    have hle : μ (U ∩ {w : Sph d | 0 < ⟪(z : Eucl d), (w : Eucl d)⟫_ℝ}) ≤
        hemisphereFoldMeasure z μ U := by
      rw [← Measure.restrict_apply' (isOpen_posHemisphere z).measurableSet,
        hemisphereFoldMeasure_def, _root_.add_apply, _root_.add_apply]
      exact le_add_right (le_add_right le_rfl)
    exact lt_of_lt_of_le hpos hle
  exact mem_interior.mpr ⟨V, hV_sub, hV_open, hzV⟩

end HemisphereFold

/-! ### 2. Proposition 4.2, Odd-Integer Shortcut, Proposition 4.3, and Theorem 1.3 -/

section PFrameSupportInterior

variable {d : ℕ}

private lemma exists_pos_lower_bound_inner_on_support {ν : Measure (Sph d)}
    [IsProbabilityMeasure ν] {z : Sph d}
    (hpos : ∀ y ∈ ν.support, 0 < ⟪(z : Eucl d), (y : Eucl d)⟫_ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ y ∈ ν.support, m ≤ ⟪(z : Eucl d), (y : Eucl d)⟫_ℝ := by
  have hne : ν.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
  have hcomp : IsCompact ν.support := Measure.isClosed_support.isCompact
  obtain ⟨y₀, hy₀, hmin⟩ := hcomp.exists_isMinOn hne
    (continuous_const.inner (𝕜 := ℝ) continuous_subtype_val).continuousOn
  exact ⟨⟪(z : Eucl d), (y₀ : Eucl d)⟫_ℝ, hpos y₀ hy₀, fun y hy ↦ hmin hy⟩

private lemma exists_orthogonal_unit_vector (hd : 2 ≤ d) (z : Sph d) :
    ∃ w : Sph d, ⟪(z : Eucl d), (w : Eucl d)⟫_ℝ = 0 := by
  let K : Submodule ℝ (Eucl d) := ℝ ∙ (z : Eucl d)
  have hfinK : Module.finrank ℝ K = 1 :=
    finrank_span_singleton (ne_zero_of_mem_sphere one_ne_zero z)
  have hsum : Module.finrank ℝ K + Module.finrank ℝ Kᗮ = d := by
    rw [Submodule.finrank_add_finrank_orthogonal (𝕜 := ℝ) K, finrank_euclideanSpace_fin]
  have hfin_pos : 0 < Module.finrank ℝ Kᗮ := by omega
  have : Nontrivial Kᗮ := Module.nontrivial_of_finrank_pos hfin_pos
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : Kᗮ)
  have hv_coe_ne : (v : Eucl d) ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  have hv_norm : ‖(v : Eucl d)‖ ≠ 0 := norm_ne_zero_iff.mpr hv_coe_ne
  refine ⟨⟨‖(v : Eucl d)‖⁻¹ • (v : Eucl d), ?_⟩, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_norm]
  · rw [real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property, mul_zero]

/-- **Orthogonal-equator disjointness for interior support points**: for `p > 0` not an even
natural number, if `μ` is a minimizer of the `p`-frame energy on `S^{d-1}` and
`z ∈ interior μ.support`, then `μ.support` does not intersect the orthogonal equator `z^⊥`. -/
theorem disjoint_support_orthogonal_of_mem_interior_pFrame_minimizer {p : ℝ} (hp : 0 < p)
    (hp_not_even : ∀ m : ℕ, p ≠ 2 * (m : ℝ)) {μ : Measure (Sph d)}
    (hμ : IsSphereEnergyMinimizer (pFrameKernel p) μ) {z : Sph d} (hz : z ∈ interior μ.support) :
    μ.support ∩ {y : Sph d | ⟪(y : Eucl d), (z : Eucl d)⟫_ℝ = 0} = ∅ := by
  by_contra hne
  obtain ⟨y, hy_supp, hy_orth⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hzy : ⟪(z : Eucl d), (y : Eucl d)⟫_ℝ = 0 := by rwa [real_inner_comm]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨N, x, u, hx, hneg⟩ := exists_neg_pFrame_quadForm_greatCircle hp hp_not_even hzy hδ
  have hx_supp : ∀ i : Fin N, x i ∈ μ.support := fun i ↦ by
    rcases hx i with rfl | hdist
    · exact hy_supp
    · exact hball (mem_ball.mpr hdist)
  have hnonneg : 0 ≤ sphereEnergy (pFrameKernel p) μ := by
    rw [sphereEnergy_def]
    exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ pFrameKernel_nonneg p _
  have hpd := isSpherePosDefOn_support_of_minimizer (continuousOn_pFrameKernel hp.le) hμ hnonneg
  have hge := (isSpherePosDefOn_iff_real_quadForm.mp hpd) N x hx_supp u
  simp only [pFrameKernel_apply] at hge
  linarith

/-- **Odd-integer analytic continuation shortcut**: for `d ≥ 2`, an odd exponent `2 * k + 1`, a
probability measure `ν` supported inside the open positive hemisphere `{y | 0 < ⟪z, y⟫_ℝ}`, and an
open neighborhood `U` of `z`, the polynomial potential `x ↦ ∫ y, ⟪x, y⟫_ℝ ^ (2 * k + 1) ∂ν` cannot
be constant on `U`. -/
theorem odd_nat_hemisphere_rpow_contradiction (hd : 2 ≤ d) (k : ℕ)
    {ν : Measure (Sph d)} [IsProbabilityMeasure ν] {U : Set (Sph d)} {z : Sph d}
    (hU_open : IsOpen U) (hz : z ∈ U)
    (hpos : ∀ y ∈ ν.support, 0 < ⟪(z : Eucl d), (y : Eucl d)⟫_ℝ) :
    ¬ ∃ c : ℝ, ∀ x ∈ U,
      ∫ y, ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ ^ (2 * k + 1) ∂ν = c := by
  rintro ⟨c, hc⟩
  obtain ⟨w, hzw⟩ := exists_orthogonal_unit_vector hd z
  let γ : ℝ → Sph d := TauCeti.greatCircle z w hzw
  let φ : ℝ → ℝ := fun θ ↦ ∫ y, ⟪(γ θ : Eucl d), (y : Eucl d)⟫_ℝ ^ (2 * k + 1) ∂ν
  let A : ℕ → ℝ := fun m ↦ ∫ y, ((2 * k + 1).choose m : ℝ) *
      ⟪(z : Eucl d), (y : Eucl d)⟫_ℝ ^ m *
      ⟪(w : Eucl d), (y : Eucl d)⟫_ℝ ^ (2 * k + 1 - m) ∂ν
  have hφ_eq : φ = ∑ m ∈ Finset.range (2 * k + 2),
      fun θ : ℝ ↦ A m * (Real.cos θ ^ m * Real.sin θ ^ (2 * k + 1 - m)) := by
    ext θ
    rw [Finset.sum_apply]
    have hexp (y : Sph d) :
        ⟪(γ θ : Eucl d), (y : Eucl d)⟫_ℝ ^ (2 * k + 1) =
          ∑ m ∈ Finset.range (2 * k + 2),
            (Real.cos θ ^ m * Real.sin θ ^ (2 * k + 1 - m)) *
              (((2 * k + 1).choose m : ℝ) * ⟪(z : Eucl d), (y : Eucl d)⟫_ℝ ^ m *
                ⟪(w : Eucl d), (y : Eucl d)⟫_ℝ ^ (2 * k + 1 - m)) := by
      have hlin : ⟪(γ θ : Eucl d), (y : Eucl d)⟫_ℝ =
          Real.cos θ * ⟪(z : Eucl d), (y : Eucl d)⟫_ℝ +
            Real.sin θ * ⟪(w : Eucl d), (y : Eucl d)⟫_ℝ := by
        simp only [γ, TauCeti.coe_greatCircle_apply, inner_add_left, real_inner_smul_left]
      rw [hlin, add_pow]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_pow, mul_pow]
      ring
    have hint (m : ℕ) : Integrable (fun y : Sph d ↦
        (Real.cos θ ^ m * Real.sin θ ^ (2 * k + 1 - m)) *
          (((2 * k + 1).choose m : ℝ) * ⟪(z : Eucl d), (y : Eucl d)⟫_ℝ ^ m *
            ⟪(w : Eucl d), (y : Eucl d)⟫_ℝ ^ (2 * k + 1 - m))) ν := by
      have hcont : Continuous (fun y : Sph d ↦
          (Real.cos θ ^ m * Real.sin θ ^ (2 * k + 1 - m)) *
            (((2 * k + 1).choose m : ℝ) * ⟪(z : Eucl d), (y : Eucl d)⟫_ℝ ^ m *
              ⟪(w : Eucl d), (y : Eucl d)⟫_ℝ ^ (2 * k + 1 - m))) := by
        fun_prop
      exact hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
    dsimp only [φ]
    simp_rw [hexp]
    rw [integral_finsetSum _ fun m _ ↦ hint m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul, mul_comm]
  have hφ_an : AnalyticOnNhd ℝ φ univ := by
    rw [hφ_eq]
    exact Finset.analyticOnNhd_sum _ fun m _ ↦
      analyticOnNhd_const.mul
        ((Real.analyticOnNhd_cos.pow m).mul (Real.analyticOnNhd_sin.pow (2 * k + 1 - m)))
  have hγ_cont : Continuous γ := by
    refine continuous_induced_rng.mpr ?_
    change Continuous fun θ : ℝ ↦ (γ θ : Eucl d)
    simp only [γ, TauCeti.coe_greatCircle_apply]
    fun_prop
  have hγ0 : γ 0 = z := TauCeti.greatCircle_zero z w hzw
  have hγ_nhds : γ ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    (hU_open.preimage hγ_cont).mem_nhds (by simpa [hγ0] using hz)
  have hev : φ =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ c :=
    Filter.eventually_of_mem hγ_nhds fun θ hθ ↦ hc (γ θ) hθ
  have hφ_const : φ = fun _ ↦ c :=
    AnalyticOnNhd.eq_of_eventuallyEq hφ_an analyticOnNhd_const hev
  have hφ_pi : φ Real.pi = -φ 0 := by
    have hγpi : γ Real.pi = -z := by
      simpa [γ, zero_add, hγ0] using TauCeti.greatCircle_add_pi z w hzw 0
    dsimp only [φ]
    rw [hγpi, hγ0, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [coe_neg_sphere, inner_neg_left, (odd_two_mul_add_one k).neg_pow]
  have hφ0_zero : φ 0 = 0 := by
    have h0 : φ 0 = c := congrFun hφ_const 0
    have hpi : φ Real.pi = c := congrFun hφ_const Real.pi
    linarith
  obtain ⟨m, hm_pos, hm_le⟩ := exists_pos_lower_bound_inner_on_support hpos
  have hint_z : Integrable (fun y : Sph d ↦ ⟪(z : Eucl d), (y : Eucl d)⟫_ℝ ^ (2 * k + 1)) ν := by
    have hcont : Continuous (fun y : Sph d ↦ ⟪(z : Eucl d), (y : Eucl d)⟫_ℝ ^ (2 * k + 1)) := by
      fun_prop
    exact hcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hφ0_pos : m ^ (2 * k + 1) ≤ φ 0 := by
    have hconst : ∫ _ : Sph d, m ^ (2 * k + 1) ∂ν = m ^ (2 * k + 1) := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← hconst]
    dsimp only [φ]
    rw [hγ0]
    refine integral_mono_ae (integrable_const _) hint_z ?_
    filter_upwards [ν.support_mem_ae] with y hy
    exact pow_le_pow_left₀ hm_pos.le (hm_le y hy) (2 * k + 1)
  linarith [pow_pos hm_pos (2 * k + 1)]

/-- **Orthogonal-equator intersection for interior support points**: for `d ≥ 2` and `p > 0` not
an even natural number, if `μ` minimizes the `p`-frame energy on `S^{d-1}` and
`z ∈ interior μ.support`, then `μ.support` must intersect the orthogonal equator `z^⊥`. -/
theorem nonempty_support_inter_orthogonal_of_mem_interior_pFrame_minimizer (hd : 2 ≤ d)
    {p : ℝ} (hp : 0 < p) (hp_not_even : ∀ m : ℕ, p ≠ 2 * (m : ℝ)) {μ : Measure (Sph d)}
    (hμ : IsSphereEnergyMinimizer (pFrameKernel p) μ) {z : Sph d} (hz : z ∈ interior μ.support) :
    (μ.support ∩ {y : Sph d | ⟪(y : Eucl d), (z : Eucl d)⟫_ℝ = 0}).Nonempty := by
  by_contra hnot
  rw [Set.not_nonempty_iff_eq_empty] at hnot
  have : IsProbabilityMeasure μ := (isSphereEnergyMinimizer_iff.mp hμ).1
  let ν : Measure (Sph d) := hemisphereFoldMeasure z μ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_hemisphereFoldMeasure z μ
  have hν_min : IsSphereEnergyMinimizer (pFrameKernel p) ν :=
    isSphereEnergyMinimizer_hemisphereFoldMeasure_pFrame hp.le z hμ
  have hν_supp : ∀ y ∈ ν.support, 0 < ⟪(z : Eucl d), (y : Eucl d)⟫_ℝ :=
    support_hemisphereFoldMeasure_subset_posHemisphere z μ hnot
  have hz_int : z ∈ interior ν.support := mem_interior_support_hemisphereFoldMeasure z μ hz
  obtain ⟨m, hm_pos, hm_le⟩ := exists_pos_lower_bound_inner_on_support hν_supp
  set δ : ℝ := m / 2
  have hδ : 0 < δ := half_pos hm_pos
  let U : Set (Sph d) := interior ν.support ∩ ball z δ
  have hU_open : IsOpen U := isOpen_interior.inter isOpen_ball
  have hzU : z ∈ U := ⟨hz_int, mem_ball_self hδ⟩
  have hpos_U : ∀ x ∈ U, ∀ y ∈ ν.support, δ < ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ := by
    intro x hx y hy
    have hdist : ‖(x : Eucl d) - (z : Eucl d)‖ < δ := by
      simpa [Subtype.dist_eq, dist_eq_norm] using mem_ball.mp hx.2
    have hcs : |⟪(x : Eucl d) - (z : Eucl d), (y : Eucl d)⟫_ℝ| < δ :=
      (abs_real_inner_le_norm _ _).trans_lt (by
        simpa [mem_sphere_zero_iff_norm.mp y.property] using hdist)
    have hsub := inner_sub_left (𝕜 := ℝ) (x : Eucl d) (z : Eucl d) (y : Eucl d)
    have hδ_eq : δ = m / 2 := rfl
    linarith [(abs_lt.mp hcs).1, hm_le y hy]
  have hconst : ∀ x ∈ U,
      ∫ y, ⟪(x : Eucl d), (y : Eucl d)⟫_ℝ ^ p ∂ν = sphereEnergy (pFrameKernel p) ν := by
    intro x hx
    have hpot := spherePotential_eq_sphereEnergy_of_mem_support (continuousOn_pFrameKernel hp.le)
      hν_min (interior_subset hx.1)
    rw [← hpot, spherePotential_def]
    refine integral_congr_ae ?_
    filter_upwards [ν.support_mem_ae] with y hy
    rw [pFrameKernel_apply, abs_of_pos (hδ.trans (hpos_U x hx y hy))]
  exact not_constOn_posHemisphere_rpow_integral hd hp hp_not_even hU_open hzU hδ hpos_U
    ⟨sphereEnergy (pFrameKernel p) ν, hconst⟩

/-- **Empty interior of non-even `p`-frame minimizer supports**: for `d ≥ 2` and any positive
non-even-integer exponent `p ∈ (0, ∞) \ 2ℕ`, every Borel probability measure minimizing the
`p`-frame energy on `S^{d-1}` has support with empty interior. -/
theorem interior_support_eq_empty_of_isSphereEnergyMinimizer_pFrame (hd : 2 ≤ d)
    {p : ℝ} (hp : 0 < p) (hp_not_even : ∀ m : ℕ, p ≠ 2 * (m : ℝ)) {μ : Measure (Sph d)}
    (hμ : IsSphereEnergyMinimizer (pFrameKernel p) μ) :
    interior μ.support = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro z hz
  have hempty := disjoint_support_orthogonal_of_mem_interior_pFrame_minimizer hp hp_not_even hμ hz
  have hne := nonempty_support_inter_orthogonal_of_mem_interior_pFrame_minimizer hd hp hp_not_even
    hμ hz
  exact hne.ne_empty hempty

end PFrameSupportInterior

/-! ### 3. Sharpness (`d = 1`) and Joint Intended-Domain Non-Vacuity (`S²`, `p = 3/2`) -/

section SharpnessAndNonVacuity

private lemma three_halves_ne_two_mul_nat : ∀ m : ℕ, (3 / 2 : ℝ) ≠ 2 * (m : ℝ) := by
  intro m hm
  have hmul : (3 : ℝ) = ((4 * m : ℕ) : ℝ) := by push_cast; linarith
  have hnat : 3 = 4 * m := by exact_mod_cast hmul
  omega

/-- **Dimension sharpness (`d = 1`)**: on `S⁰ ⊂ ℝ¹`, the Dirac probability measure at `e₀`
minimizes the $p$-frame energy for `p = 3/2` and has nonempty support interior, showing that
`2 ≤ d` in `interior_support_eq_empty_of_isSphereEnergyMinimizer_pFrame` is indispensable. -/
theorem exists_pFrame_minimizer_nonempty_interior_dim_one :
    ∃ μ : Measure (Sph 1),
      IsSphereEnergyMinimizer (pFrameKernel (3 / 2)) μ ∧ (interior μ.support).Nonempty := by
  let e₀ : Sph 1 := ⟨EuclideanSpace.single (0 : Fin 1) 1, by simp⟩
  have hcoord (x : Sph 1) : |(x : Eucl 1) 0| = 1 := by
    have hn : ‖(x : Eucl 1)‖ ^ 2 = 1 ^ 2 := by
      rw [mem_sphere_zero_iff_norm.mp x.property]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs] at hn
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hn
  have hker (x y : Sph 1) : pFrameKernel (3 / 2) ⟪(x : Eucl 1), (y : Eucl 1)⟫_ℝ = 1 := by
    have hinner : |⟪(x : Eucl 1), (y : Eucl 1)⟫_ℝ| = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, abs_mul,
        hcoord x, hcoord y, mul_one]
    rw [pFrameKernel_apply, hinner, Real.one_rpow]
  have hmin : IsSphereEnergyMinimizer (pFrameKernel (3 / 2)) (Measure.dirac e₀) := by
    refine isSphereEnergyMinimizer_iff.mpr ⟨inferInstance, fun ν hν ↦ ?_⟩
    rw [sphereEnergy_dirac, pFrameKernel_one, sphereEnergy_def]
    simp_rw [hker]
    rw [integral_const, probReal_univ, one_smul, integral_const, probReal_univ, one_smul]
  have hopen_sing : IsOpen ({e₀} : Set (Sph 1)) := by
    have hcompl : ({e₀} : Set (Sph 1)) = ({-e₀} : Set (Sph 1))ᶜ := by
      ext x
      simp only [mem_singleton_iff, mem_compl_iff]
      have hx_cases : (x : Eucl 1) 0 = 1 ∨ (x : Eucl 1) 0 = -1 :=
        eq_or_eq_neg_of_abs_eq (hcoord x)
      have he0 : (e₀ : Eucl 1) 0 = 1 := by simp [e₀]
      have hne0 : ((-e₀ : Sph 1) : Eucl 1) 0 = -1 := by simp [coe_neg_sphere, e₀]
      constructor
      · rintro rfl hneg
        have := congrArg (fun v : Sph 1 ↦ (v : Eucl 1) 0) hneg
        linarith
      · intro hne
        rcases hx_cases with h1 | hm1
        · exact Subtype.ext (by ext i; fin_cases i; exact h1.trans he0.symm)
        · exfalso
          exact hne (Subtype.ext (by ext i; fin_cases i; exact hm1.trans hne0.symm))
    rw [hcompl]
    exact isClosed_singleton.isOpen_compl
  have he₀_supp : e₀ ∈ (Measure.dirac e₀).support := by
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, hVU, hV_open, heV⟩ := _root_.mem_nhds_iff.mp hU
    have hV_pos : 0 < Measure.dirac e₀ V := by
      rw [Measure.dirac_apply' e₀ hV_open.measurableSet, indicator_of_mem heV]
      exact zero_lt_one
    exact lt_of_lt_of_le hV_pos (measure_mono hVU)
  refine ⟨Measure.dirac e₀, hmin, ⟨e₀, mem_interior.mpr ⟨{e₀}, singleton_subset_iff.mpr he₀_supp,
    hopen_sing, mem_singleton e₀⟩⟩⟩

/-- **Joint intended-domain non-vacuity (`S² ⊂ ℝ³`, `p = 3/2`)**: there exists a Borel probability
measure on `S²` minimizing the `(3/2)`-frame energy, and its support has empty interior. -/
theorem exists_pFrame_minimizer_dim_three_three_halves :
    ∃ μ : Measure (Sph 3),
      IsSphereEnergyMinimizer (pFrameKernel (3 / 2)) μ ∧ interior μ.support = ∅ := by
  obtain ⟨μ, hμ⟩ := exists_isSphereEnergyMinimizer (d := 3) (by decide)
    (continuousOn_pFrameKernel (by norm_num : (0 : ℝ) ≤ 3 / 2))
  exact ⟨μ, hμ, interior_support_eq_empty_of_isSphereEnergyMinimizer_pFrame (by decide)
    (by norm_num) three_halves_ne_two_mul_nat hμ⟩

end SharpnessAndNonVacuity

end Papers.arxiv_1908_10354
