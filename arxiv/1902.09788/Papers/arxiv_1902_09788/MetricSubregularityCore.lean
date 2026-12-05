module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernest K. Ryu, Robert Hannah, Wotao Yin,
   "Scaled Relative Graphs: Nonexpansive operators via 2D Euclidean Geometry", arXiv:1902.09788v4,
   https://arxiv.org/abs/1902.09788, DOI: https://doi.org/10.1007/s10107-021-01639-w. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_09788.SplittingCore

/-!
# Metric Subregularity, Inverse Lipschitz Continuity, and DRS Impossibility Core

Foundational theory for Section 5 (lines 4714–5844) of `arXiv:1902.09788v4` (`main.tex`), proved
under standard Lean axioms, covering Section 5.1 (inverse Lipschitz continuity, metric
subregularity, and calmness) and the DRS operator setup and `1 / γ ≤ L` impossibility theorems of
Section 5.2:

- Section 5.1 (`mem_onSpace_classInv_lipschitzClass_iff`, `classSRG_classInv_lipschitzClass_eq`,
  `finiteClassSRG_classInv_lipschitzClass_eq`,
  `stronglyMonotoneClass_inv_subset_classInv_lipschitzClass`): exact characterization of the
  inverse Lipschitz class `(ℒ_γ)⁻¹`, its extended and finite SRG `{z : ℂ | (1 / γ) ^ 2 ≤ ‖z‖ ^ 2}
  ∪ {∞}`, and containment `ℳ_{1/γ} ⊆ (ℒ_γ)⁻¹`.
- Metric subregularity and calmness (`IsMetricallySubregularAt`, `IsCalmAt`,
  `isMetricallySubregularAt_iff_infDist`, `isMetricallySubregularAt_iff_isCalmAt_opInv`,
  `isMetricallySubregularAt_of_mem_classInv_lipschitzClass`, `metricallySubregularClass`,
  `classInv_lipschitzClass_subset_metricallySubregularClass`): guarded via `Metric.infEDist` so
  empty values `A x = ∅` never trigger `Metric.infDist y₀ ∅ = 0` junk values.
- Section 5.2 (`drsReflOp`, `drsSetOp`, `drsClass`, reusing `reflectedResolventClass` from
  `Papers.arxiv_1902_09788.SplittingCore`): class-level and concrete impossibility theorems for
  `D_{α,θ}(𝒜, ℬ)` and `D_{α,θ}(ℬ, 𝒜)` when `1 / γ ≤ L` and arbitrary `α, θ : ℝ`, covering
  Theorem 5.1, Corollary 1, Theorem 5.2 (Part 1), and Corollary 2.

The sharp contraction rate (`drsSubregRate`), step-size discrepancy (`α > γ`), amended contraction
theorem (`α ≤ γ`), and infinite-dimensional `lp (fun _ : ℕ ↦ ℝ) 2` witnesses live in
`Papers.arxiv_1902_09788.MetricSubregularity` and
`Papers.arxiv_1902_09788.MetricSubregularityWitnesses`.

## Main declarations

- `mem_onSpace_classInv_lipschitzClass_iff`, `mem_onSpace_classInv_lipschitzClass_sq_iff`,
  `classSRG_classInv_lipschitzClass_eq`, `finiteClassSRG_classInv_lipschitzClass_eq`,
  `stronglyMonotoneClass_inv_subset_classInv_lipschitzClass`
- `IsMetricallySubregularAt`, `isMetricallySubregularAt_iff_infDist`, `IsCalmAt`,
  `isMetricallySubregularAt_iff_isCalmAt_opInv`,
  `isMetricallySubregularAt_of_mem_classInv_lipschitzClass`, `metricallySubregularClass`,
  `classInv_lipschitzClass_subset_metricallySubregularClass`
- `drsReflOp`, `drsSetOp`, `drsClass`, `drsClass_eq`, `drsSetOp_complexMulOpULift`,
  `isSetMonotone_complexMulOpULift`, `isSetLipschitz_complexMulOpULift_iff`
- `drs_impossibility_inv_lipschitz`, `drs_impossibility_inv_lipschitz_swapped`,
  `drs_impossibility_metrically_subregular_class`,
  `drs_impossibility_metrically_subregular_class_swapped`,
  `exists_metrically_subregular_drs_not_contraction`
- `drs_impossibility_inv_lipschitz_mono_lip`, `drs_impossibility_inv_lipschitz_mono_lip_swapped`,
  `drs_impossibility_metrically_subregular_mono_lip_class`,
  `drs_impossibility_metrically_subregular_mono_lip_class_swapped`,
  `exists_metrically_subregular_mono_lip_drs_not_contraction`

## Source correspondence

Anchored to `arXiv:1902.09788v4` (`main.tex`), Section 5 (lines 4714–5844):
- Section 5.1 (lines 4734–4807): `mem_onSpace_classInv_lipschitzClass_iff`,
  `classSRG_classInv_lipschitzClass_eq`, `finiteClassSRG_classInv_lipschitzClass_eq`,
  `stronglyMonotoneClass_inv_subset_classInv_lipschitzClass`, `IsMetricallySubregularAt`,
  `IsCalmAt`, `isMetricallySubregularAt_iff_isCalmAt_opInv`,
  `isMetricallySubregularAt_of_mem_classInv_lipschitzClass`, `metricallySubregularClass`,
  `classInv_lipschitzClass_subset_metricallySubregularClass`.
- Section 5.2, DRS operators (lines 4815–4826): `drsReflOp`, `drsSetOp`, `drsClass`, `drsClass_eq`
  (with `reflectedResolventClass` from `Papers.arxiv_1902_09788.SplittingCore`).
- Section 5.2, Theorem 5.1 (lines 4830–4842): `drs_impossibility_inv_lipschitz`,
  `drs_impossibility_inv_lipschitz_swapped` (proved unconditionally for all `α, θ : ℝ`,
  specializing immediately to `0 < α` and `θ ≠ 0`).
- Section 5.2, Corollary 1 (lines 4991–4996):
  `drs_impossibility_metrically_subregular_class`,
  `drs_impossibility_metrically_subregular_class_swapped`,
  `exists_metrically_subregular_drs_not_contraction` (valid for all `α, θ : ℝ`).
- Section 5.2, Theorem 5.2, Part 1 (lines 5002–5015):
  `drs_impossibility_inv_lipschitz_mono_lip`,
  `drs_impossibility_inv_lipschitz_mono_lip_swapped` (valid for all `α, θ : ℝ`; note `0 < L`
  follows from `0 < γ` and `1 / γ ≤ L`).
- Section 5.2, Corollary 2 (lines 5839–5844):
  `drs_impossibility_metrically_subregular_mono_lip_class`,
  `drs_impossibility_metrically_subregular_mono_lip_class_swapped`,
  `exists_metrically_subregular_mono_lip_drs_not_contraction` (valid for all `α, θ : ℝ`).

## Formalization Notes

See `Papers.arxiv_1902_09788.MetricSubregularity` for the Theorem 5.2 Part 2 (`α > γ`) step-size
discrepancy and its sharp `α ≤ γ` amendment.
-/

@[expose] public section

namespace Papers.arxiv_1902_09788

open ComplexConjugate Filter MonotoneOperator Set Topology
open scoped ENNReal InnerProductSpace Pointwise Real

universe u

/-! ### Inverse Lipschitz Continuity and Metric Subregularity -/

section InverseLipschitz

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Fiber characterization of `classInv (lipschitzClass γ)`: an operator `A` lies in
`onSpace H (classInv (lipschitzClass γ))` if and only if `‖x - y‖ ≤ γ * ‖u - v‖` for all `u ∈ A x`
and `v ∈ A y`. -/
theorem mem_onSpace_classInv_lipschitzClass_iff {γ : ℝ} {A : H → Set H} :
    A ∈ onSpace H (classInv (lipschitzClass.{u} γ)) ↔
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ‖x - y‖ ≤ γ * ‖u - v‖ := by
  rw [mem_onSpace_classInv_iff, mem_onSpace_iff, mem_lipschitzClass_iff]
  change (∀ ⦃x y u v : H⦄, u ∈ opInv A x → v ∈ opInv A y → ‖u - v‖ ≤ γ * ‖x - y‖) ↔ _
  refine ⟨fun h x y u v hu hv ↦ h hu hv, fun h u v x y hu hv ↦ h hu hv⟩

/-- Squared-norm characterization of `classInv (lipschitzClass γ)` for `0 ≤ γ`. -/
theorem mem_onSpace_classInv_lipschitzClass_sq_iff {γ : ℝ} (hγ : 0 ≤ γ) {A : H → Set H} :
    A ∈ onSpace H (classInv (lipschitzClass.{u} γ)) ↔
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ‖x - y‖ ^ 2 ≤ γ ^ 2 * ‖u - v‖ ^ 2 := by
  rw [mem_onSpace_classInv_lipschitzClass_iff]
  refine forall₄_congr fun x y u v ↦ forall₂_congr fun _ _ ↦ ?_
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hγ (norm_nonneg _))).symm

end InverseLipschitz

/-- Exact extended SRG of `classInv (lipschitzClass γ)` for `0 < γ`:
`𝒢((ℒ_γ)⁻¹) = {z : ℂ | (1 / γ) ^ 2 ≤ ‖z‖ ^ 2} ∪ {∞}`. -/
theorem classSRG_classInv_lipschitzClass_eq {γ : ℝ} (hγ : 0 < γ) :
    classSRG (classInv (lipschitzClass.{u} γ)) =
      (OnePoint.some '' {z : ℂ | (1 / γ) ^ 2 ≤ ‖z‖ ^ 2}) ∪ {OnePoint.infty} := by
  rw [classSRG_classInv, classSRG_lipschitzClass hγ.le]
  ext p
  induction p using OnePoint.rec with
  | infty =>
    simp only [OnePoint.mem_invSet_iff, OnePoint.extInv_infty, Set.mem_union,
      Set.mem_singleton_iff, or_true, iff_true]
    refine ⟨(0 : ℂ), ?_, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hγ.le
  | coe z =>
    simp only [OnePoint.mem_invSet_iff, Set.mem_union, Set.mem_image, OnePoint.coe_eq_coe,
      Metric.mem_closedBall, dist_zero_right, Set.mem_singleton_iff, OnePoint.coe_ne_infty,
      or_false]
    constructor
    · intro hz
      rcases eq_or_ne z 0 with rfl | hz0
      · simp at hz
      · rw [OnePoint.extInv_coe_of_ne_zero hz0] at hz
        obtain ⟨w, hw, hw_eq⟩ := hz
        have hw' : ‖w‖ ≤ γ := hw
        have hzw : w = z⁻¹ := OnePoint.coe_injective hw_eq
        have hwn : 1 / ‖z‖ ≤ γ := by simpa [hzw, norm_inv, one_div] using hw'
        refine ⟨z, ?_, rfl⟩
        have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have h1 : 1 / γ ≤ ‖z‖ := (one_div_le hγ hpos).mpr hwn
        change (1 / γ) ^ 2 ≤ ‖z‖ ^ 2
        exact pow_le_pow_left₀ (by positivity) h1 2
    · rintro ⟨w, hw, hweq⟩
      have hw_sq : (1 / γ) ^ 2 ≤ ‖z‖ ^ 2 := by simpa [← hweq] using hw
      have hz0 : z ≠ 0 := by
        intro h0
        rw [h0, norm_zero, zero_pow two_ne_zero] at hw_sq
        linarith [sq_pos_of_pos (by positivity : 0 < 1 / γ)]
      rw [OnePoint.extInv_coe_of_ne_zero hz0]
      refine ⟨z⁻¹, ?_, rfl⟩
      have h1 : 1 / γ ≤ ‖z‖ :=
        (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (by simpa using hw_sq)
      change ‖z⁻¹‖ ≤ γ
      rw [norm_inv, ← one_div]
      exact (one_div_le (norm_pos_iff.mpr hz0) hγ).mpr h1

/-- Exact finite SRG of `classInv (lipschitzClass γ)` for `0 < γ`:
`𝒢_fin((ℒ_γ)⁻¹) = {z : ℂ | (1 / γ) ^ 2 ≤ ‖z‖ ^ 2}`. -/
theorem finiteClassSRG_classInv_lipschitzClass_eq {γ : ℝ} (hγ : 0 < γ) :
    finiteClassSRG (classInv (lipschitzClass.{u} γ)) = {z : ℂ | (1 / γ) ^ 2 ≤ ‖z‖ ^ 2} := by
  rw [finiteClassSRG_def, classSRG_classInv_lipschitzClass_eq hγ]
  ext z; simp [OnePoint.mem_finitePart_iff]

/-- `(1 / γ)`-strong monotonicity implies `γ`-inverse Lipschitz continuity for `0 < γ`:
`stronglyMonotoneClass (1 / γ) ⊆ classInv (lipschitzClass γ)`. -/
theorem stronglyMonotoneClass_inv_subset_classInv_lipschitzClass {γ : ℝ} (hγ : 0 < γ) :
    stronglyMonotoneClass.{u} (1 / γ) ⊆ classInv (lipschitzClass.{u} γ) := by
  intro T hT; cases T with | mk H A =>
  change A ∈ onSpace H (stronglyMonotoneClass.{u} (1 / γ)) at hT
  rw [mem_onSpace_iff, mem_stronglyMonotoneClass_iff] at hT
  change A ∈ onSpace H (classInv (lipschitzClass.{u} γ))
  rw [mem_onSpace_classInv_lipschitzClass_iff]
  intro x y u v hu hv
  rcases eq_or_ne x y with rfl | hxy
  · simp [mul_nonneg hγ.le (norm_nonneg _)]
  · have hsm := hT hu hv
    have hcs : ‖x - y‖ ^ 2 ≤ ‖x - y‖ * ‖u - v‖ * γ := by
      have h1 : (1 / γ) * ‖x - y‖ ^ 2 ≤ ‖x - y‖ * ‖u - v‖ :=
        hsm.trans (real_inner_le_norm (x - y) (u - v))
      have h2 := mul_le_mul_of_nonneg_right h1 hγ.le
      rwa [mul_assoc, mul_comm (‖x - y‖ ^ 2) γ, ← mul_assoc, one_div_mul_cancel hγ.ne',
        one_mul] at h2
    have hmul : ‖x - y‖ * ‖x - y‖ ≤ (γ * ‖u - v‖) * ‖x - y‖ := by
      calc ‖x - y‖ * ‖x - y‖ = ‖x - y‖ ^ 2 := (sq _).symm
        _ ≤ ‖x - y‖ * ‖u - v‖ * γ := hcs
        _ = (γ * ‖u - v‖) * ‖x - y‖ := by ring
    exact le_of_mul_le_mul_right hmul (norm_sub_pos_iff.mpr hxy)

section SubregularityDefs

variable {H : Type*} [PseudoMetricSpace H]

/-- `A : H → Set H` is *`γ`-metrically subregular* at `x₀` for `y₀` if `y₀ ∈ A x₀` and there
exists a neighborhood `V ∈ 𝓝 x₀` such that `infEDist x (opInv A y₀) ≤ ofReal γ * infEDist y₀ (A x)`
for all `x ∈ V`. Using `Metric.infEDist` ensures `A x = ∅` yields `∞` on the right-hand side rather
than the junk value `Metric.infDist y₀ ∅ = 0`. -/
def IsMetricallySubregularAt (γ : ℝ) (A : H → Set H) (x₀ y₀ : H) : Prop :=
  y₀ ∈ A x₀ ∧ ∃ V ∈ 𝓝 x₀, ∀ x ∈ V,
    Metric.infEDist x (opInv A y₀) ≤ ENNReal.ofReal γ * Metric.infEDist y₀ (A x)

theorem isMetricallySubregularAt_def (γ : ℝ) (A : H → Set H) (x₀ y₀ : H) :
    IsMetricallySubregularAt γ A x₀ y₀ = (y₀ ∈ A x₀ ∧ ∃ V ∈ 𝓝 x₀, ∀ x ∈ V,
      Metric.infEDist x (opInv A y₀) ≤ ENNReal.ofReal γ * Metric.infEDist y₀ (A x)) := rfl

@[simp, grind =] theorem isMetricallySubregularAt_iff {γ : ℝ} {A : H → Set H} {x₀ y₀ : H} :
    IsMetricallySubregularAt γ A x₀ y₀ ↔ y₀ ∈ A x₀ ∧ ∃ V ∈ 𝓝 x₀, ∀ x ∈ V,
      Metric.infEDist x (opInv A y₀) ≤ ENNReal.ofReal γ * Metric.infEDist y₀ (A x) := Iff.rfl

/-- Calmness (upper Lipschitz continuity) of a set-valued map `F : H → Set H` at `(y₀, x₀)`:
`x₀ ∈ F y₀` and there exist neighborhoods `U ∈ 𝓝 y₀`, `V ∈ 𝓝 x₀` such that
`infEDist x (F y₀) ≤ ofReal γ * edist y y₀` for all `y ∈ U` and `x ∈ F y ∩ V`. -/
def IsCalmAt (γ : ℝ) (F : H → Set H) (y₀ x₀ : H) : Prop :=
  x₀ ∈ F y₀ ∧ ∃ U ∈ 𝓝 y₀, ∃ V ∈ 𝓝 x₀, ∀ y ∈ U, ∀ x ∈ F y ∩ V,
    Metric.infEDist x (F y₀) ≤ ENNReal.ofReal γ * edist y y₀

theorem isCalmAt_def (γ : ℝ) (F : H → Set H) (y₀ x₀ : H) :
    IsCalmAt γ F y₀ x₀ = (x₀ ∈ F y₀ ∧ ∃ U ∈ 𝓝 y₀, ∃ V ∈ 𝓝 x₀, ∀ y ∈ U, ∀ x ∈ F y ∩ V,
      Metric.infEDist x (F y₀) ≤ ENNReal.ofReal γ * edist y y₀) := rfl

@[simp, grind =] theorem isCalmAt_iff {γ : ℝ} {F : H → Set H} {y₀ x₀ : H} :
    IsCalmAt γ F y₀ x₀ ↔ x₀ ∈ F y₀ ∧ ∃ U ∈ 𝓝 y₀, ∃ V ∈ 𝓝 x₀, ∀ y ∈ U, ∀ x ∈ F y ∩ V,
      Metric.infEDist x (F y₀) ≤ ENNReal.ofReal γ * edist y y₀ := Iff.rfl

end SubregularityDefs

/-- Real-valued characterization of `IsMetricallySubregularAt` when `0 < γ`: on a metric space,
points `x ∈ V` with `A x = ∅` satisfy the `infEDist` inequality automatically via
`infEDist y₀ ∅ = ⊤`, and for `(A x).Nonempty` it reduces to
`Metric.infDist x (opInv A y₀) ≤ γ * Metric.infDist y₀ (A x)`. -/
theorem isMetricallySubregularAt_iff_infDist {H : Type*} [MetricSpace H] {γ : ℝ} (hγ : 0 < γ)
    {A : H → Set H} {x₀ y₀ : H} :
    IsMetricallySubregularAt γ A x₀ y₀ ↔ y₀ ∈ A x₀ ∧ ∃ V ∈ 𝓝 x₀, ∀ x ∈ V,
      (A x).Nonempty → Metric.infDist x (opInv A y₀) ≤ γ * Metric.infDist y₀ (A x) := by
  rw [isMetricallySubregularAt_iff]
  refine and_congr_right fun hy₀ ↦ exists_congr fun V ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ ?_
  have hinv_ne : (opInv A y₀).Nonempty := ⟨x₀, hy₀⟩
  have hinv_fin : Metric.infEDist x (opInv A y₀) ≠ ⊤ := Metric.infEDist_ne_top hinv_ne
  rcases (A x).eq_empty_or_nonempty with hAx | hAx
  · simp [hAx, hγ]
  · have hAx_fin : Metric.infEDist y₀ (A x) ≠ ⊤ := Metric.infEDist_ne_top hAx
    have hrhs_fin : ENNReal.ofReal γ * Metric.infEDist y₀ (A x) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAx_fin
    simp only [hAx, true_imp_iff]
    rw [← ENNReal.toReal_le_toReal hinv_fin hrhs_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hγ.le]
    rfl

private lemma infEDist_le_ofReal_mul_infEDist_of_bound {H : Type*} [PseudoMetricSpace H]
    {γ : ℝ} (hγ : 0 < γ) {S T : Set H} {x y₀ : H}
    (hbound : ∀ y ∈ T, Metric.infEDist x S ≤ ENNReal.ofReal γ * edist y₀ y) :
    Metric.infEDist x S ≤ ENNReal.ofReal γ * Metric.infEDist y₀ T := by
  have hγ_pos : ENNReal.ofReal γ ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  have hγ_top : ENNReal.ofReal γ ≠ ⊤ := ENNReal.ofReal_ne_top
  calc Metric.infEDist x S
      = ENNReal.ofReal γ * ((ENNReal.ofReal γ)⁻¹ * Metric.infEDist x S) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hγ_pos hγ_top, one_mul]
    _ ≤ ENNReal.ofReal γ * Metric.infEDist y₀ T := by
        refine mul_le_mul_right ?_ (ENNReal.ofReal γ)
        refine Metric.le_infEDist.mpr fun y hy ↦ ?_
        rw [ENNReal.inv_mul_le_iff hγ_pos hγ_top]
        exact hbound y hy

/-- Equivalence of `γ`-metric subregularity of `A` at `(x₀, y₀)` and `γ`-calmness of `opInv A` at
`(y₀, x₀)` for `0 < γ` on a metric space. -/
theorem isMetricallySubregularAt_iff_isCalmAt_opInv {H : Type*} [MetricSpace H]
    {γ : ℝ} (hγ : 0 < γ) {A : H → Set H} {x₀ y₀ : H} :
    IsMetricallySubregularAt γ A x₀ y₀ ↔ IsCalmAt γ (opInv A) y₀ x₀ := by
  rw [isMetricallySubregularAt_iff, isCalmAt_iff, mem_opInv_iff]
  refine and_congr_right fun hy₀ ↦ ⟨?_, ?_⟩
  · rintro ⟨V, hV, hsub⟩
    refine ⟨Set.univ, Filter.univ_mem, V, hV, fun y _ x ⟨hyA, hxV⟩ ↦ ?_⟩
    calc Metric.infEDist x (opInv A y₀)
        ≤ ENNReal.ofReal γ * Metric.infEDist y₀ (A x) := hsub x hxV
      _ ≤ ENNReal.ofReal γ * edist y₀ y :=
          mul_le_mul_right (Metric.infEDist_le_edist_of_mem (mem_opInv_iff.mp hyA)) _
      _ = ENNReal.ofReal γ * edist y y₀ := by rw [edist_comm]
  · rintro ⟨U, hU, V, hV, hcalm⟩
    obtain ⟨δ, hδ, hball_U⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨r, hr, hball_V⟩ := Metric.mem_nhds_iff.mp hV
    let ε : ℝ := min r (γ * δ)
    have hε : 0 < ε := lt_min hr (mul_pos hγ hδ)
    refine ⟨Metric.ball x₀ ε, Metric.ball_mem_nhds x₀ hε, fun x hx ↦ ?_⟩
    have hx_dist : dist x x₀ < ε := Metric.mem_ball.mp hx
    have hxV : x ∈ V := hball_V (lt_of_lt_of_le hx_dist (min_le_left _ _))
    refine infEDist_le_ofReal_mul_infEDist_of_bound hγ fun y hyA ↦ ?_
    by_cases hyU : y ∈ U
    · exact (hcalm y hyU x ⟨hyA, hxV⟩).trans_eq (by rw [edist_comm])
    · have hδ_le : δ ≤ dist y y₀ := not_lt.mp fun hlt ↦ hyU (hball_U hlt)
      have hdx0 : Metric.infEDist x (opInv A y₀) ≤ edist x x₀ :=
        Metric.infEDist_le_edist_of_mem hy₀
      have hxx0 : dist x x₀ < γ * δ := lt_of_lt_of_le hx_dist (min_le_right _ _)
      calc Metric.infEDist x (opInv A y₀)
          ≤ edist x x₀ := hdx0
        _ = ENNReal.ofReal (dist x x₀) := edist_dist x x₀
        _ ≤ ENNReal.ofReal (γ * δ) := ENNReal.ofReal_le_ofReal hxx0.le
        _ ≤ ENNReal.ofReal (γ * dist y y₀) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hδ_le hγ.le)
        _ = ENNReal.ofReal γ * ENNReal.ofReal (dist y y₀) := ENNReal.ofReal_mul hγ.le
        _ = ENNReal.ofReal γ * edist y₀ y := by rw [edist_dist, dist_comm]

/-- Every operator in `onSpace H (classInv (lipschitzClass γ))` with `0 < γ` is `γ`-metrically
subregular at every point `(x₀, y₀)` of its graph. -/
theorem isMetricallySubregularAt_of_mem_classInv_lipschitzClass {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {γ : ℝ} (hγ : 0 < γ)
    {A : H → Set H} (hA : A ∈ onSpace H (classInv (lipschitzClass.{u} γ)))
    {x₀ y₀ : H} (hy₀ : y₀ ∈ A x₀) : IsMetricallySubregularAt γ A x₀ y₀ := by
  rw [mem_onSpace_classInv_lipschitzClass_iff] at hA
  refine ⟨hy₀, Set.univ, Filter.univ_mem, fun x _ ↦ ?_⟩
  have hle : Metric.infEDist x (opInv A y₀) ≤ edist x x₀ :=
    Metric.infEDist_le_edist_of_mem hy₀
  refine infEDist_le_ofReal_mul_infEDist_of_bound hγ fun y hy ↦ ?_
  calc Metric.infEDist x (opInv A y₀)
      ≤ edist x x₀ := hle
    _ = ENNReal.ofReal ‖x - x₀‖ := by rw [edist_dist, dist_eq_norm]
    _ ≤ ENNReal.ofReal (γ * ‖y - y₀‖) := ENNReal.ofReal_le_ofReal (hA hy hy₀)
    _ = ENNReal.ofReal γ * ENNReal.ofReal ‖y - y₀‖ := ENNReal.ofReal_mul hγ.le
    _ = ENNReal.ofReal γ * edist y₀ y := by rw [edist_dist, dist_comm, dist_eq_norm]

/-- Class of Hilbert-space operators that are `γ`-metrically subregular at every point `(x₀, y₀)`
of their graph. -/
def metricallySubregularClass (γ : ℝ) : Set HilbertOperator.{u} :=
  {A | ∀ x₀ y₀, y₀ ∈ A.op x₀ → IsMetricallySubregularAt γ A.op x₀ y₀}

theorem metricallySubregularClass_def (γ : ℝ) :
    metricallySubregularClass.{u} γ =
      {A | ∀ x₀ y₀, y₀ ∈ A.op x₀ → IsMetricallySubregularAt γ A.op x₀ y₀} := rfl

@[simp, grind =] theorem mem_metricallySubregularClass_iff {γ : ℝ} {A : HilbertOperator.{u}} :
    A ∈ metricallySubregularClass.{u} γ ↔
      ∀ x₀ y₀, y₀ ∈ A.op x₀ → IsMetricallySubregularAt γ A.op x₀ y₀ := Iff.rfl

/-- Containment of the `γ`-inverse Lipschitz operator class in `metricallySubregularClass γ` for
`0 < γ`. -/
theorem classInv_lipschitzClass_subset_metricallySubregularClass {γ : ℝ} (hγ : 0 < γ) :
    classInv (lipschitzClass.{u} γ) ⊆ metricallySubregularClass.{u} γ := by
  intro T hT; cases T with | mk H A =>
  intro x₀ y₀ hy₀
  exact isMetricallySubregularAt_of_mem_classInv_lipschitzClass hγ hT hy₀

/-! ### DRS Operator Classes and Impossibility Results -/

section DRSOperators

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Set-valued reflected resolvent operator `R_{α A} = 2 J_{α A} - Id`. -/
def drsReflOp (α : ℝ) (A : H → Set H) : H → Set H :=
  opAdd (opSmul (-1 : ℝ) (ofFun id)) (opSmul 2 (setResolvent A α))

theorem drsReflOp_def (α : ℝ) (A : H → Set H) :
    drsReflOp α A = opAdd (opSmul (-1 : ℝ) (ofFun id)) (opSmul 2 (setResolvent A α)) := rfl

@[simp, grind =] theorem drsReflOp_apply (α : ℝ) (A : H → Set H) (x : H) :
    drsReflOp α A x = (-1 : ℝ) • ({x} : Set H) + (2 : ℝ) • setResolvent A α x := by
  change ((-1 : ℝ) • (ofFun id x) + (2 : ℝ) • setResolvent A α x) = _
  simp only [ofFun_def]; rfl

/-- Set-valued Douglas–Rachford splitting (DRS) operator
`D_{α,θ}(A, B) = (1 - θ) Id + θ (2 J_{α A} - Id) ∘ (2 J_{α B} - Id)`. -/
def drsSetOp (α θ : ℝ) (A B : H → Set H) : H → Set H :=
  opAdd (opSmul (1 - θ) (ofFun id)) (opSmul θ (opComp (drsReflOp α A) (drsReflOp α B)))

theorem drsSetOp_def (α θ : ℝ) (A B : H → Set H) :
    drsSetOp α θ A B =
      opAdd (opSmul (1 - θ) (ofFun id)) (opSmul θ (opComp (drsReflOp α A) (drsReflOp α B))) :=
  rfl

@[simp, grind =] theorem drsSetOp_apply (α θ : ℝ) (A B : H → Set H) (x : H) :
    drsSetOp α θ A B x =
      (1 - θ) • ({x} : Set H) + θ • opComp (drsReflOp α A) (drsReflOp α B) x := by
  change ((1 - θ) • (ofFun id x) + θ • opComp (drsReflOp α A) (drsReflOp α B) x) = _
  simp only [ofFun_def]; rfl

end DRSOperators

/-- Class of Douglas–Rachford splitting operators `D_{α,θ}(𝒜, ℬ)` over all real Hilbert spaces. -/
def drsClass (α θ : ℝ) (𝒜 ℬ : Set HilbertOperator.{u}) : Set HilbertOperator.{u} :=
  {T | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (A B : H → Set H), A ∈ onSpace H 𝒜 ∧ B ∈ onSpace H ℬ ∧
      T = HilbertOperator.of (drsSetOp α θ A B)}

theorem drsClass_def (α θ : ℝ) (𝒜 ℬ : Set HilbertOperator.{u}) :
    drsClass α θ 𝒜 ℬ =
      {T | ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (A B : H → Set H), A ∈ onSpace H 𝒜 ∧ B ∈ onSpace H ℬ ∧
          T = HilbertOperator.of (drsSetOp α θ A B)} := rfl

/-- Fiber characterization of `drsClass α θ 𝒜 ℬ` on a real Hilbert space `H`. -/
theorem mem_onSpace_drsClass_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {α θ : ℝ} {𝒜 ℬ : Set HilbertOperator.{u}} {T : H → Set H} :
    T ∈ onSpace H (drsClass α θ 𝒜 ℬ) ↔
      ∃ A ∈ onSpace H 𝒜, ∃ B ∈ onSpace H ℬ, T = drsSetOp α θ A B := by
  constructor
  · rintro ⟨H', _, _, _, A, B, hA, hB, heq⟩
    change HilbertOperator.of T = HilbertOperator.of (drsSetOp α θ A B) at heq
    have hH : H = H' := congrArg HilbertOperator.Space heq
    subst hH
    cases heq
    exact ⟨A, hA, B, hB, rfl⟩
  · rintro ⟨A, hA, B, hB, rfl⟩
    exact ⟨H, inferInstance, inferInstance, inferInstance, A, B, hA, hB, rfl⟩

/-- Decomposition of `drsClass α θ 𝒜 ℬ` in terms of `classShiftId`, `classSmul`, `classComp`, and
`reflectedResolventClass`. -/
theorem drsClass_eq (α θ : ℝ) (𝒜 ℬ : Set HilbertOperator.{u}) :
    drsClass α θ 𝒜 ℬ =
      classShiftId (1 - θ)
        (classSmul θ (classComp (reflectedResolventClass α 𝒜) (reflectedResolventClass α ℬ))) := by
  ext T; cases T with | mk H T =>
  change T ∈ onSpace H (drsClass α θ 𝒜 ℬ) ↔
    T ∈ onSpace H (classShiftId (1 - θ)
      (classSmul θ (classComp (reflectedResolventClass α 𝒜) (reflectedResolventClass α ℬ))))
  constructor
  · intro hT
    rw [mem_onSpace_drsClass_iff] at hT
    obtain ⟨A, hA, B, hB, rfl⟩ := hT
    rw [mem_onSpace_classShiftId_iff]
    refine ⟨_, ?_, rfl⟩
    rw [mem_onSpace_classSmul_iff]
    refine ⟨_, ?_, rfl⟩
    rw [mem_onSpace_classComp_iff]
    exact ⟨drsReflOp α A, mem_onSpace_reflectedResolventClass_iff.mpr ⟨A, hA, rfl⟩,
      drsReflOp α B, mem_onSpace_reflectedResolventClass_iff.mpr ⟨B, hB, rfl⟩, rfl⟩
  · intro hT
    rw [mem_onSpace_classShiftId_iff] at hT
    obtain ⟨_, hS, rfl⟩ := hT
    rw [mem_onSpace_classSmul_iff] at hS
    obtain ⟨_, hC, rfl⟩ := hS
    rw [mem_onSpace_classComp_iff] at hC
    obtain ⟨R₁, hR₁, R₂, hR₂, rfl⟩ := hC
    rw [mem_onSpace_reflectedResolventClass_iff] at hR₁ hR₂
    obtain ⟨A, hA, rfl⟩ := hR₁
    obtain ⟨B, hB, rfl⟩ := hR₂
    exact mem_onSpace_drsClass_iff.mpr ⟨A, hA, B, hB, rfl⟩

/-! ### Complex-Multiplication Helpers for DRS Witnesses -/

private noncomputable def e2Vec (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then a else b

private lemma e2Vec_eq (x : EuclideanSpace ℝ (Fin 2)) :
    e2Vec (x.ofLp 0) (x.ofLp 1) = x := by
  apply (WithLp.ofLp_injective 2); funext i; fin_cases i <;> simp [e2Vec]

private lemma norm_sq_e2Vec (a b : ℝ) : ‖e2Vec a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, e2Vec, WithLp.ofLp_toLp, Fin.isValue, ↓reduceIte,
    Fin.one_eq_zero_iff]
  norm_num; ring

private lemma norm_sq_complex_eq' (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z).symm

private lemma complexMulOp_add (z w : ℂ) :
    opAdd (complexMulOp z) (complexMulOp w) = complexMulOp (z + w) :=
  opAdd_complexMulOp z w

private lemma complexMulOp_smul (c : ℝ) (z : ℂ) :
    opSmul c (complexMulOp z) = complexMulOp ((c : ℂ) * z) := by
  funext x; ext y
  simp only [mem_opSmul_iff, mem_complexMulOp_iff]
  constructor
  · rintro ⟨w, rfl, rfl⟩; apply (WithLp.ofLp_injective 2); funext i; fin_cases i <;> simp <;> ring
  · intro hy; refine ⟨_, rfl, ?_⟩; rw [hy]
    apply (WithLp.ofLp_injective 2); funext i; fin_cases i <;> simp <;> ring

private lemma complexMulOp_one : complexMulOp (1 : ℂ) = ofFun id := by
  funext x; ext y
  simp only [mem_complexMulOp_iff, mem_ofFun_iff, id_eq]
  constructor
  · intro hy; rw [hy]; apply (WithLp.ofLp_injective 2); funext i; fin_cases i <;> simp
  · intro hy; rw [hy]; apply (WithLp.ofLp_injective 2); funext i; fin_cases i <;> simp

private lemma complexMulOpULift_smul (c : ℝ) (z : ℂ) :
    opSmul c (complexMulOpULift.{u} z) = complexMulOpULift.{u} ((c : ℂ) * z) := by
  funext x; ext y
  simp only [mem_opSmul_iff, complexMulOpULift_def, mem_ofFun_iff]
  constructor
  · rintro ⟨w, rfl, rfl⟩; apply (WithLp.ofLp_injective 2); funext ⟨i⟩; fin_cases i <;> simp <;> ring
  · intro hy; refine ⟨_, rfl, ?_⟩; rw [hy]
    apply (WithLp.ofLp_injective 2); funext ⟨i⟩; fin_cases i <;> simp <;> ring

private lemma complexMulOpULift_one : complexMulOpULift.{u} (1 : ℂ) = ofFun id := by
  funext x; ext y
  simp only [complexMulOpULift_def, mem_ofFun_iff, id_eq]
  constructor
  · intro hy; rw [hy]; apply (WithLp.ofLp_injective 2); funext ⟨i⟩; fin_cases i <;> simp
  · intro hy; rw [hy]; apply (WithLp.ofLp_injective 2); funext ⟨i⟩; fin_cases i <;> simp

private lemma setResolvent_complexMulOp {z : ℂ} {α : ℝ} (h1 : (1 : ℂ) + (α : ℂ) * z ≠ 0) :
    setResolvent (complexMulOp z) α = complexMulOp (((1 : ℂ) + (α : ℂ) * z)⁻¹) := by
  let w : ℂ := ((1 : ℂ) + (α : ℂ) * z)⁻¹
  have hw_mul : ((1 : ℂ) + (α : ℂ) * z) * w = 1 := mul_inv_cancel₀ h1
  have hcomp : opComp (opAdd (ofFun id) (opSmul α (complexMulOp z))) (complexMulOp w) =
      ofFun id := by
    rw [← complexMulOp_one, complexMulOp_smul, complexMulOp_add, opComp_complexMulOp, hw_mul]
  have hmem_op : ∀ x : EuclideanSpace ℝ (Fin 2),
      ∃ y ∈ complexMulOp w x, x ∈ opAdd (ofFun id) (opSmul α (complexMulOp z)) y := fun x ↦ by
    have hx : x ∈ opComp (opAdd (ofFun id) (opSmul α (complexMulOp z))) (complexMulOp w) x := by
      rw [hcomp, mem_ofFun_iff, id_eq]
    exact mem_opComp_iff.mp hx
  have hinv_sv : IsAtMostSingleValued (opInv (opAdd (ofFun id) (opSmul α (complexMulOp z)))) := by
    rw [← complexMulOp_one, complexMulOp_smul, complexMulOp_add]
    refine isAtMostSingleValued_iff.mpr fun p q₁ hq₁ q₂ hq₂ ↦ ?_
    rw [mem_opInv_iff, mem_complexMulOp_iff] at hq₁ hq₂
    let c : ℂ := (1 : ℂ) + (α : ℂ) * z
    have hdiff : (0 : EuclideanSpace ℝ (Fin 2)) =
        e2Vec (c.re * (q₁ - q₂).ofLp 0 - c.im * (q₁ - q₂).ofLp 1)
          (c.im * (q₁ - q₂).ofLp 0 + c.re * (q₁ - q₂).ofLp 1) := by
      apply (WithLp.ofLp_injective 2); funext i
      have h1i := congrArg (fun t : EuclideanSpace ℝ (Fin 2) ↦ t.ofLp i) hq₁
      have h2i := congrArg (fun t : EuclideanSpace ℝ (Fin 2) ↦ t.ofLp i) hq₂
      fin_cases i
      · change p.ofLp 0 = c.re * q₁.ofLp 0 - c.im * q₁.ofLp 1 at h1i
        change p.ofLp 0 = c.re * q₂.ofLp 0 - c.im * q₂.ofLp 1 at h2i
        change 0 = c.re * (q₁.ofLp 0 - q₂.ofLp 0) - c.im * (q₁.ofLp 1 - q₂.ofLp 1)
        have h12 : c.re * q₁.ofLp 0 - c.im * q₁.ofLp 1 = c.re * q₂.ofLp 0 - c.im * q₂.ofLp 1 :=
          h1i.symm.trans h2i
        linarith
      · change p.ofLp 1 = c.im * q₁.ofLp 0 + c.re * q₁.ofLp 1 at h1i
        change p.ofLp 1 = c.im * q₂.ofLp 0 + c.re * q₂.ofLp 1 at h2i
        change 0 = c.im * (q₁.ofLp 0 - q₂.ofLp 0) + c.re * (q₁.ofLp 1 - q₂.ofLp 1)
        have h12 : c.im * q₁.ofLp 0 + c.re * q₁.ofLp 1 = c.im * q₂.ofLp 0 + c.re * q₂.ofLp 1 :=
          h1i.symm.trans h2i
        linarith
    have hsq0 := congrArg (fun t ↦ ‖t‖ ^ 2) hdiff
    rw [norm_zero, zero_pow two_ne_zero, norm_sq_e2Vec] at hsq0
    have hq := norm_sq_e2Vec ((q₁ - q₂).ofLp 0) ((q₁ - q₂).ofLp 1)
    rw [e2Vec_eq (q₁ - q₂)] at hq
    have hmul0 : ‖c‖ ^ 2 * ‖q₁ - q₂‖ ^ 2 = 0 := by
      rw [norm_sq_complex_eq' c, hq]; linarith [hsq0, show (c.re * (q₁ - q₂).ofLp 0 -
        c.im * (q₁ - q₂).ofLp 1) ^ 2 + (c.im * (q₁ - q₂).ofLp 0 +
        c.re * (q₁ - q₂).ofLp 1) ^ 2 = (c.re ^ 2 + c.im ^ 2) *
        ((q₁ - q₂).ofLp 0 ^ 2 + (q₁ - q₂).ofLp 1 ^ 2) by ring]
    have hq_sq0 : ‖q₁ - q₂‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr h1))
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hq_sq0))
  funext x; ext y
  rw [setResolvent_def, mem_opInv_iff]
  obtain ⟨y₀, hy₀, hx₀⟩ := hmem_op x
  have hy₀_eq : y₀ = WithLp.toLp 2 (fun i : Fin 2 ↦
      if i = 0 then w.re * x.ofLp 0 - w.im * x.ofLp 1
      else w.im * x.ofLp 0 + w.re * x.ofLp 1) := mem_complexMulOp_iff.mp hy₀
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have := isAtMostSingleValued_iff.mp hinv_sv x hy hx₀; rw [this, hy₀_eq]; rfl
  · rw [mem_complexMulOp_iff] at hy; rw [hy, ← hy₀_eq]; exact hx₀

private lemma setResolvent_complexMulOpULift {z : ℂ} {α : ℝ} (h1 : (1 : ℂ) + (α : ℂ) * z ≠ 0) :
    setResolvent (complexMulOpULift.{u} z) α =
      complexMulOpULift.{u} (((1 : ℂ) + (α : ℂ) * z)⁻¹) := by
  let w : ℂ := ((1 : ℂ) + (α : ℂ) * z)⁻¹
  have hw_mul : ((1 : ℂ) + (α : ℂ) * z) * w = 1 := mul_inv_cancel₀ h1
  have hcomp : opComp (opAdd (ofFun id) (opSmul α (complexMulOpULift.{u} z)))
      (complexMulOpULift.{u} w) = ofFun id := by
    rw [← complexMulOpULift_one, complexMulOpULift_smul, opAdd_complexMulOpULift,
      opComp_complexMulOpULift, hw_mul]
  have hmem_op : ∀ x : EuclideanSpace ℝ (ULift.{u} (Fin 2)),
      ∃ y ∈ complexMulOpULift.{u} w x,
        x ∈ opAdd (ofFun id) (opSmul α (complexMulOpULift.{u} z)) y := fun x ↦ by
    have hx : x ∈ opComp (opAdd (ofFun id) (opSmul α (complexMulOpULift.{u} z)))
        (complexMulOpULift.{u} w) x := by
      rw [hcomp, mem_ofFun_iff, id_eq]
    exact mem_opComp_iff.mp hx
  have hinv_sv : IsAtMostSingleValued
      (opInv (opAdd (ofFun id) (opSmul α (complexMulOpULift.{u} z)))) := by
    rw [← complexMulOpULift_one, complexMulOpULift_smul, opAdd_complexMulOpULift]
    refine isAtMostSingleValued_iff.mpr fun p q₁ hq₁ q₂ hq₂ ↦ ?_
    rw [mem_opInv_iff, complexMulOpULift_def, mem_ofFun_iff] at hq₁ hq₂
    have hdiff_mem : (0 : EuclideanSpace ℝ (ULift.{u} (Fin 2))) ∈
        complexMulOpULift.{u} ((1 : ℂ) + (α : ℂ) * z) (q₁ - q₂) := by
      rw [complexMulOpULift_def, mem_ofFun_iff]
      apply (WithLp.ofLp_injective 2); funext ⟨i⟩
      have h1i := congrArg (fun t : EuclideanSpace ℝ (ULift.{u} (Fin 2)) ↦ t.ofLp (ULift.up i)) hq₁
      have h2i := congrArg (fun t : EuclideanSpace ℝ (ULift.{u} (Fin 2)) ↦ t.ofLp (ULift.up i)) hq₂
      fin_cases i
      · change p.ofLp (ULift.up 0) =
            (1 + (α : ℂ) * z).re * q₁.ofLp (ULift.up 0) -
              (1 + (α : ℂ) * z).im * q₁.ofLp (ULift.up 1) at h1i
        change p.ofLp (ULift.up 0) =
            (1 + (α : ℂ) * z).re * q₂.ofLp (ULift.up 0) -
              (1 + (α : ℂ) * z).im * q₂.ofLp (ULift.up 1) at h2i
        change 0 = (1 + (α : ℂ) * z).re * (q₁.ofLp (ULift.up 0) - q₂.ofLp (ULift.up 0)) -
          (1 + (α : ℂ) * z).im * (q₁.ofLp (ULift.up 1) - q₂.ofLp (ULift.up 1))
        have h12 : (1 + (α : ℂ) * z).re * q₁.ofLp (ULift.up 0) -
            (1 + (α : ℂ) * z).im * q₁.ofLp (ULift.up 1) =
            (1 + (α : ℂ) * z).re * q₂.ofLp (ULift.up 0) -
            (1 + (α : ℂ) * z).im * q₂.ofLp (ULift.up 1) := h1i.symm.trans h2i
        linarith
      · change p.ofLp (ULift.up 1) =
            (1 + (α : ℂ) * z).im * q₁.ofLp (ULift.up 0) +
              (1 + (α : ℂ) * z).re * q₁.ofLp (ULift.up 1) at h1i
        change p.ofLp (ULift.up 1) =
            (1 + (α : ℂ) * z).im * q₂.ofLp (ULift.up 0) +
              (1 + (α : ℂ) * z).re * q₂.ofLp (ULift.up 1) at h2i
        change 0 = (1 + (α : ℂ) * z).im * (q₁.ofLp (ULift.up 0) - q₂.ofLp (ULift.up 0)) +
          (1 + (α : ℂ) * z).re * (q₁.ofLp (ULift.up 1) - q₂.ofLp (ULift.up 1))
        have h12 : (1 + (α : ℂ) * z).im * q₁.ofLp (ULift.up 0) +
            (1 + (α : ℂ) * z).re * q₁.ofLp (ULift.up 1) =
            (1 + (α : ℂ) * z).im * q₂.ofLp (ULift.up 0) +
            (1 + (α : ℂ) * z).re * q₂.ofLp (ULift.up 1) := h1i.symm.trans h2i
        linarith
    have h0_mem : (0 : EuclideanSpace ℝ (ULift.{u} (Fin 2))) ∈
        complexMulOpULift.{u} ((1 : ℂ) + (α : ℂ) * z) 0 := by
      rw [complexMulOpULift_def, mem_ofFun_iff]; apply (WithLp.ofLp_injective 2); funext ⟨i⟩
      fin_cases i <;> simp
    have hsq := norm_sub_sq_of_mem_complexMulOpULift hdiff_mem h0_mem
    rw [sub_zero, sub_zero, norm_zero, zero_pow two_ne_zero, eq_comm, mul_eq_zero] at hsq
    have hq0 : ‖q₁ - q₂‖ = 0 := sq_eq_zero_iff.mp
      (hsq.resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr h1)))
    exact sub_eq_zero.mp (norm_eq_zero.mp hq0)
  funext x; ext y
  rw [setResolvent_def, mem_opInv_iff]
  obtain ⟨y₀, hy₀, hx₀⟩ := hmem_op x
  have hy₀_eq : y₀ = WithLp.toLp 2 (fun i : ULift.{u} (Fin 2) ↦
      if i.down = 0 then w.re * x.ofLp (ULift.up 0) - w.im * x.ofLp (ULift.up 1)
      else w.im * x.ofLp (ULift.up 0) + w.re * x.ofLp (ULift.up 1)) := by
    rw [complexMulOpULift_def, mem_ofFun_iff] at hy₀; exact hy₀
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have := isAtMostSingleValued_iff.mp hinv_sv x hy hx₀; rw [this, hy₀_eq]; rfl
  · rw [complexMulOpULift_def, mem_ofFun_iff] at hy; rw [hy, ← hy₀_eq]; exact hx₀

private lemma drsReflOp_complexMulOp {z : ℂ} {α : ℝ} (h1 : (1 : ℂ) + (α : ℂ) * z ≠ 0) :
    drsReflOp α (complexMulOp z) =
      complexMulOp (((1 : ℂ) - (α : ℂ) * z) / ((1 : ℂ) + (α : ℂ) * z)) := by
  rw [drsReflOp_def, setResolvent_complexMulOp h1, ← complexMulOp_one, complexMulOp_smul,
    complexMulOp_smul, complexMulOp_add]
  congr 1; push_cast; field_simp [h1]; ring

private lemma drsReflOp_complexMulOpULift {z : ℂ} {α : ℝ} (h1 : (1 : ℂ) + (α : ℂ) * z ≠ 0) :
    drsReflOp α (complexMulOpULift.{u} z) =
      complexMulOpULift.{u} (((1 : ℂ) - (α : ℂ) * z) / ((1 : ℂ) + (α : ℂ) * z)) := by
  rw [drsReflOp_def, setResolvent_complexMulOpULift h1, ← complexMulOpULift_one,
    complexMulOpULift_smul, complexMulOpULift_smul, opAdd_complexMulOpULift]
  congr 1; push_cast; field_simp [h1]; ring

private lemma drsSetOp_complexMulOp {z₁ z₂ : ℂ} {α θ : ℝ}
    (h1 : (1 : ℂ) + (α : ℂ) * z₁ ≠ 0) (h2 : (1 : ℂ) + (α : ℂ) * z₂ ≠ 0) :
    drsSetOp α θ (complexMulOp z₁) (complexMulOp z₂) =
      complexMulOp ((1 - (θ : ℂ)) + (θ : ℂ) *
        ((((1 : ℂ) - (α : ℂ) * z₁) / ((1 : ℂ) + (α : ℂ) * z₁)) *
         (((1 : ℂ) - (α : ℂ) * z₂) / ((1 : ℂ) + (α : ℂ) * z₂)))) := by
  rw [drsSetOp_def, drsReflOp_complexMulOp h1, drsReflOp_complexMulOp h2, opComp_complexMulOp,
    ← complexMulOp_one, complexMulOp_smul, complexMulOp_smul, complexMulOp_add]
  congr 1; simp

/-- Evaluation of `drsSetOp α θ` on a pair of lifted complex-multiplication operators
`complexMulOpULift z₁` and `complexMulOpULift z₂` when `1 + α * z₁ ≠ 0` and `1 + α * z₂ ≠ 0`. -/
theorem drsSetOp_complexMulOpULift {z₁ z₂ : ℂ} {α θ : ℝ}
    (h1 : (1 : ℂ) + (α : ℂ) * z₁ ≠ 0) (h2 : (1 : ℂ) + (α : ℂ) * z₂ ≠ 0) :
    drsSetOp α θ (complexMulOpULift.{u} z₁) (complexMulOpULift.{u} z₂) =
      complexMulOpULift.{u} ((1 - (θ : ℂ)) + (θ : ℂ) *
        ((((1 : ℂ) - (α : ℂ) * z₁) / ((1 : ℂ) + (α : ℂ) * z₁)) *
         (((1 : ℂ) - (α : ℂ) * z₂) / ((1 : ℂ) + (α : ℂ) * z₂)))) := by
  rw [drsSetOp_def, drsReflOp_complexMulOpULift h1, drsReflOp_complexMulOpULift h2,
    opComp_complexMulOpULift, ← complexMulOpULift_one, complexMulOpULift_smul,
    complexMulOpULift_smul, opAdd_complexMulOpULift]
  congr 1; simp

private lemma isMaximalMonotone_complexMulOp {z : ℂ} (hz : 0 ≤ z.re) :
    IsMaximalMonotone (complexMulOp z) := by
  have hmono : IsMonotoneOperator (fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then z.re * x.ofLp 0 - z.im * x.ofLp 1
        else z.im * x.ofLp 0 + z.re * x.ofLp 1) := by
    intro x y
    rw [real_inner_comm, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply,
      Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
    have hsq : 0 ≤ (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by positivity
    have hid : (z.re * x.ofLp 0 - z.im * x.ofLp 1 - (z.re * y.ofLp 0 - z.im * y.ofLp 1)) *
          (x.ofLp 0 - y.ofLp 0) +
        (z.im * x.ofLp 0 + z.re * x.ofLp 1 - (z.im * y.ofLp 0 + z.re * y.ofLp 1)) *
          (x.ofLp 1 - y.ofLp 1) =
        z.re * ((x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2) := by
      ring
    norm_num; rw [hid]
    exact mul_nonneg hz hsq
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then z.re * x.ofLp 0 - z.im * x.ofLp 1
        else z.im * x.ofLp 0 + z.re * x.ofLp 1) := by
    apply (PiLp.continuous_toLp 2 _).comp
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · simpa only [Fin.zero_eta, Fin.isValue, ↓reduceIte] using by fun_prop
    · simpa only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte] using by fun_prop
  simpa [complexMulOp_def] using isMaximalMonotone_ofFun_of_continuous hmono hcont

/-- Monotonicity of the lifted complex-multiplication operator `complexMulOpULift z` when
`0 ≤ z.re`. -/
theorem isSetMonotone_complexMulOpULift {z : ℂ} (hz : 0 ≤ z.re) :
    IsSetMonotone (complexMulOpULift.{u} z) := by
  intro x y u v hu hv
  rw [real_inner_comm, inner_sub_of_mem_complexMulOpULift hu hv]
  exact mul_nonneg hz (sq_nonneg _)

private noncomputable def e0ULift : EuclideanSpace ℝ (ULift.{u} (Fin 2)) :=
  WithLp.toLp 2 fun i ↦ if i.down = 0 then 1 else 0

private lemma norm_e0ULift : ‖e0ULift.{u}‖ = 1 := by
  have hsq : ‖e0ULift.{u}‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    have huniv : (Finset.univ : Finset (ULift.{u} (Fin 2))) = {ULift.up 0, ULift.up 1} := by
      ext ⟨j⟩; fin_cases j <;> simp
    have hne : (ULift.up 0 : ULift.{u} (Fin 2)) ≠ ULift.up 1 := fun h ↦
      Fin.zero_ne_one (congrArg ULift.down h)
    rw [huniv, Finset.sum_pair hne]; simp [e0ULift]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

private lemma zero_mem_complexMulOpULift_zero (z : ℂ) :
    (0 : EuclideanSpace ℝ (ULift.{u} (Fin 2))) ∈ complexMulOpULift.{u} z 0 := by
  rw [complexMulOpULift_def, mem_ofFun_iff]; apply (WithLp.ofLp_injective 2); funext ⟨i⟩
  fin_cases i <;> simp

/-- The lifted complex-multiplication operator `complexMulOpULift z` is `L`-Lipschitz if and only
if `‖z‖ ≤ L`. -/
theorem isSetLipschitz_complexMulOpULift_iff {z : ℂ} {L : ℝ} :
    IsSetLipschitz L (complexMulOpULift.{u} z) ↔ ‖z‖ ≤ L := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ : ∃ u, u ∈ complexMulOpULift.{u} z e0ULift.{u} := ⟨_, rfl⟩
    have h1 := h hu (zero_mem_complexMulOpULift_zero.{u} z)
    have hsq := norm_sub_sq_of_mem_complexMulOpULift hu (zero_mem_complexMulOpULift_zero.{u} z)
    rw [sub_zero, sub_zero, norm_e0ULift, one_pow, mul_one] at hsq
    have hu_norm : ‖u‖ = ‖z‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rwa [sub_zero, sub_zero, norm_e0ULift, mul_one, hu_norm] at h1
  · intro hz x y u v hu hv
    have hL : 0 ≤ L := (norm_nonneg z).trans hz
    have hsq := norm_sub_sq_of_mem_complexMulOpULift hu hv
    have hsq_le : ‖u - v‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
      rw [hsq, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp hsq_le

private lemma isSetLipschitz_complexMulOp_iff {z : ℂ} {L : ℝ} (hL : 0 ≤ L) :
    IsSetLipschitz L (complexMulOp z) ↔ ‖z‖ ≤ L := by
  constructor
  · intro h
    let e0 : EuclideanSpace ℝ (Fin 2) := e2Vec 1 0
    have he0_norm : ‖e0‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by dsimp [e0]; rw [norm_sq_e2Vec]; norm_num)
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ complexMulOp z 0 := by
      rw [mem_complexMulOp_iff]; apply (WithLp.ofLp_injective 2); funext i; fin_cases i <;> simp
    obtain ⟨u, hu⟩ : ∃ u, u ∈ complexMulOp z e0 := ⟨_, rfl⟩
    have h1 := h hu h0
    have hu_sq : ‖u‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [mem_complexMulOp_iff] at hu; rw [hu]
      rw [show (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then z.re * e0.ofLp 0 - z.im * e0.ofLp 1
        else z.im * e0.ofLp 0 + z.re * e0.ofLp 1) = e2Vec z.re z.im from by
        apply (WithLp.ofLp_injective 2); funext i; fin_cases i <;> simp [e0, e2Vec]]
      rw [norm_sq_e2Vec, norm_sq_complex_eq' z]
    have hu_norm : ‖u‖ = ‖z‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hu_sq
    rwa [sub_zero, sub_zero, he0_norm, mul_one, hu_norm] at h1
  · intro hz x y u v hu hv
    rw [mem_complexMulOp_iff] at hu hv; subst hu; subst hv
    have hxy_sq := norm_sq_e2Vec ((x - y).ofLp 0) ((x - y).ofLp 1)
    rw [e2Vec_eq (x - y)] at hxy_sq
    let diff : EuclideanSpace ℝ (Fin 2) :=
      (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then z.re * x.ofLp 0 - z.im * x.ofLp 1
        else z.im * x.ofLp 0 + z.re * x.ofLp 1) -
      (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then z.re * y.ofLp 0 - z.im * y.ofLp 1
        else z.im * y.ofLp 0 + z.re * y.ofLp 1)
    have hvec : diff = e2Vec (z.re * (x - y).ofLp 0 - z.im * (x - y).ofLp 1)
        (z.im * (x - y).ofLp 0 + z.re * (x - y).ofLp 1) := by
      apply (WithLp.ofLp_injective 2); funext i; fin_cases i <;> simp [diff, e2Vec] <;> ring
    have huv_sq : ‖diff‖ ^ 2 = ‖z‖ ^ 2 * ‖x - y‖ ^ 2 := by
      rw [hvec, norm_sq_e2Vec]
      have hid : (z.re * (x - y).ofLp 0 - z.im * (x - y).ofLp 1) ^ 2 +
          (z.im * (x - y).ofLp 0 + z.re * (x - y).ofLp 1) ^ 2 =
          (z.re ^ 2 + z.im ^ 2) * ((x - y).ofLp 0 ^ 2 + (x - y).ofLp 1 ^ 2) := by ring
      rw [hid, ← norm_sq_complex_eq' z, ← hxy_sq]
    have hle : ‖diff‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
      rw [huv_sq, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp hle

private lemma not_isSetLipschitz_ofFun_id_e2 {ε : ℝ} (hε : 0 < ε) :
    ¬ IsSetLipschitz (1 - ε)
      (ofFun (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) := by
  intro h
  let e0 : EuclideanSpace ℝ (Fin 2) := e2Vec 1 0
  have he0_norm : ‖e0‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by dsimp [e0]; rw [norm_sq_e2Vec]; norm_num)
  have h1 := h (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl) (x := e0) (y := 0)
  simp only [id_eq, sub_zero, he0_norm, mul_one] at h1
  linarith

private lemma not_isSetLipschitz_ofFun_id_e2ULift {ε : ℝ} (hε : 0 < ε) :
    ¬ IsSetLipschitz (1 - ε)
      (ofFun (id : EuclideanSpace ℝ (ULift.{u} (Fin 2)) →
        EuclideanSpace ℝ (ULift.{u} (Fin 2)))) := by
  rw [← complexMulOpULift_one]
  intro h
  have hle : ‖(1 : ℂ)‖ ≤ 1 - ε := isSetLipschitz_complexMulOpULift_iff.mp h
  simp only [norm_one] at hle
  linarith

private lemma one_add_mul_I_ne_zero {α s : ℝ} :
    (1 : ℂ) + (α : ℂ) * ((s : ℂ) * Complex.I) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp at hre

private lemma drs_imag_witness_mul_eq {α γ : ℝ} (hγ : γ ≠ 0) :
    (((1 : ℂ) - (α : ℂ) * (Complex.I / (γ : ℂ))) /
      ((1 : ℂ) + (α : ℂ) * (Complex.I / (γ : ℂ)))) *
    (((1 : ℂ) - (α : ℂ) * (-Complex.I / (γ : ℂ))) /
      ((1 : ℂ) + (α : ℂ) * (-Complex.I / (γ : ℂ)))) = 1 := by
  have h1 : (1 : ℂ) + (α : ℂ) * (Complex.I / (γ : ℂ)) ≠ 0 := by
    rw [show (Complex.I / (γ : ℂ)) = ((1 / γ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_add_mul_I_ne_zero
  have h2 : (1 : ℂ) + (α : ℂ) * (-Complex.I / (γ : ℂ)) ≠ 0 := by
    rw [show (-Complex.I / (γ : ℂ)) = ((-1 / γ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_add_mul_I_ne_zero
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have hmul : ((1 : ℂ) - (α : ℂ) * (Complex.I / (γ : ℂ))) *
      ((1 : ℂ) - (α : ℂ) * (-Complex.I / (γ : ℂ))) =
      ((1 : ℂ) + (α : ℂ) * (Complex.I / (γ : ℂ))) *
      ((1 : ℂ) + (α : ℂ) * (-Complex.I / (γ : ℂ))) := by
    field_simp [hγc]
    calc ((γ : ℂ) - (α : ℂ) * Complex.I) * ((γ : ℂ) - -(↑α * Complex.I))
        = (γ : ℂ) ^ 2 - (α : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = ((γ : ℂ) + (α : ℂ) * Complex.I) * ((γ : ℂ) + -(↑α * Complex.I)) := by ring
  rw [div_mul_div_comm, hmul, div_self (mul_ne_zero h1 h2)]

private lemma ofFun_id_mem_drsClass_of_imag {γ L α θ : ℝ} (hγ : 0 < γ) (hL : 1 / γ ≤ L) :
    HilbertOperator.of (ofFun (id : EuclideanSpace ℝ (ULift.{u} (Fin 2)) →
      EuclideanSpace ℝ (ULift.{u} (Fin 2)))) ∈
      drsClass α θ
        (monotoneClass.{u} ∩ lipschitzClass.{u} L ∩ classInv (lipschitzClass.{u} γ))
        (monotoneClass.{u} ∩ lipschitzClass.{u} L) := by
  have h1 : (1 : ℂ) + (α : ℂ) * (Complex.I / (γ : ℂ)) ≠ 0 := by
    rw [show (Complex.I / (γ : ℂ)) = ((1 / γ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_add_mul_I_ne_zero
  have h2 : (1 : ℂ) + (α : ℂ) * (-Complex.I / (γ : ℂ)) ≠ 0 := by
    rw [show (-Complex.I / (γ : ℂ)) = ((-1 / γ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_add_mul_I_ne_zero
  have hn1 : ‖Complex.I / (γ : ℂ)‖ = 1 / γ := by
    rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hγ.le]
  have hn2 : ‖-Complex.I / (γ : ℂ)‖ = 1 / γ := by
    rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hγ.le]
  have hA_mono : HilbertOperator.of (complexMulOpULift.{u} (Complex.I / (γ : ℂ))) ∈
      monotoneClass.{u} :=
    isSetMonotone_complexMulOpULift (by simp)
  have hA_lip : HilbertOperator.of (complexMulOpULift.{u} (Complex.I / (γ : ℂ))) ∈
      lipschitzClass.{u} L :=
    isSetLipschitz_complexMulOpULift_iff.mpr (hn1 ▸ hL)
  have hA_inv : HilbertOperator.of (complexMulOpULift.{u} (Complex.I / (γ : ℂ))) ∈
      classInv (lipschitzClass.{u} γ) := by
    change complexMulOpULift.{u} (Complex.I / (γ : ℂ)) ∈
      onSpace _ (classInv (lipschitzClass.{u} γ))
    rw [mem_onSpace_classInv_lipschitzClass_iff]
    intro x y u v hu hv
    have hsq := norm_sub_sq_of_mem_complexMulOpULift hu hv
    rw [hn1] at hsq
    have hmul_sq : ‖x - y‖ ^ 2 = (γ * ‖u - v‖) ^ 2 := by
      rw [mul_pow, hsq]; field_simp [hγ.ne']
    exact ((sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hγ.le (norm_nonneg _))).mp hmul_sq).le
  have hB_mono : HilbertOperator.of (complexMulOpULift.{u} (-Complex.I / (γ : ℂ))) ∈
      monotoneClass.{u} :=
    isSetMonotone_complexMulOpULift (by simp)
  have hB_lip : HilbertOperator.of (complexMulOpULift.{u} (-Complex.I / (γ : ℂ))) ∈
      lipschitzClass.{u} L :=
    isSetLipschitz_complexMulOpULift_iff.mpr (hn2 ▸ hL)
  have hdrs : drsSetOp α θ (complexMulOpULift.{u} (Complex.I / (γ : ℂ)))
      (complexMulOpULift.{u} (-Complex.I / (γ : ℂ))) = ofFun id := by
    rw [drsSetOp_complexMulOpULift h1 h2, drs_imag_witness_mul_eq hγ.ne', mul_one,
      show (1 - (θ : ℂ)) + (θ : ℂ) = 1 by ring, complexMulOpULift_one]
  refine ⟨EuclideanSpace ℝ (ULift.{u} (Fin 2)), inferInstance, inferInstance, inferInstance,
    complexMulOpULift.{u} (Complex.I / (γ : ℂ)), complexMulOpULift.{u} (-Complex.I / (γ : ℂ)),
    ⟨⟨hA_mono, hA_lip⟩, hA_inv⟩, ⟨hB_mono, hB_lip⟩, ?_⟩
  rw [hdrs]

private lemma ofFun_id_mem_drsClass_swapped_of_imag {γ L α θ : ℝ} (hγ : 0 < γ) (hL : 1 / γ ≤ L) :
    HilbertOperator.of (ofFun (id : EuclideanSpace ℝ (ULift.{u} (Fin 2)) →
      EuclideanSpace ℝ (ULift.{u} (Fin 2)))) ∈
      drsClass α θ
        (monotoneClass.{u} ∩ lipschitzClass.{u} L)
        (monotoneClass.{u} ∩ lipschitzClass.{u} L ∩ classInv (lipschitzClass.{u} γ)) := by
  have h1 : (1 : ℂ) + (α : ℂ) * (-Complex.I / (γ : ℂ)) ≠ 0 := by
    rw [show (-Complex.I / (γ : ℂ)) = ((-1 / γ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_add_mul_I_ne_zero
  have h2 : (1 : ℂ) + (α : ℂ) * (Complex.I / (γ : ℂ)) ≠ 0 := by
    rw [show (Complex.I / (γ : ℂ)) = ((1 / γ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_add_mul_I_ne_zero
  have hn1 : ‖Complex.I / (γ : ℂ)‖ = 1 / γ := by
    rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hγ.le]
  have hn2 : ‖-Complex.I / (γ : ℂ)‖ = 1 / γ := by
    rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hγ.le]
  have hA_mono : HilbertOperator.of (complexMulOpULift.{u} (Complex.I / (γ : ℂ))) ∈
      monotoneClass.{u} :=
    isSetMonotone_complexMulOpULift (by simp)
  have hA_lip : HilbertOperator.of (complexMulOpULift.{u} (Complex.I / (γ : ℂ))) ∈
      lipschitzClass.{u} L :=
    isSetLipschitz_complexMulOpULift_iff.mpr (hn1 ▸ hL)
  have hA_inv : HilbertOperator.of (complexMulOpULift.{u} (Complex.I / (γ : ℂ))) ∈
      classInv (lipschitzClass.{u} γ) := by
    change complexMulOpULift.{u} (Complex.I / (γ : ℂ)) ∈
      onSpace _ (classInv (lipschitzClass.{u} γ))
    rw [mem_onSpace_classInv_lipschitzClass_iff]
    intro x y u v hu hv
    have hsq := norm_sub_sq_of_mem_complexMulOpULift hu hv
    rw [hn1] at hsq
    have hmul_sq : ‖x - y‖ ^ 2 = (γ * ‖u - v‖) ^ 2 := by
      rw [mul_pow, hsq]; field_simp [hγ.ne']
    exact ((sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hγ.le (norm_nonneg _))).mp hmul_sq).le
  have hB_mono : HilbertOperator.of (complexMulOpULift.{u} (-Complex.I / (γ : ℂ))) ∈
      monotoneClass.{u} :=
    isSetMonotone_complexMulOpULift (by simp)
  have hB_lip : HilbertOperator.of (complexMulOpULift.{u} (-Complex.I / (γ : ℂ))) ∈
      lipschitzClass.{u} L :=
    isSetLipschitz_complexMulOpULift_iff.mpr (hn2 ▸ hL)
  have hdrs : drsSetOp α θ (complexMulOpULift.{u} (-Complex.I / (γ : ℂ)))
      (complexMulOpULift.{u} (Complex.I / (γ : ℂ))) = ofFun id := by
    rw [drsSetOp_complexMulOpULift h1 h2,
      mul_comm (((1 : ℂ) - (α : ℂ) * (-Complex.I / (γ : ℂ))) /
        ((1 : ℂ) + (α : ℂ) * (-Complex.I / (γ : ℂ)))),
      drs_imag_witness_mul_eq hγ.ne', mul_one,
      show (1 - (θ : ℂ)) + (θ : ℂ) = 1 by ring, complexMulOpULift_one]
  refine ⟨EuclideanSpace ℝ (ULift.{u} (Fin 2)), inferInstance, inferInstance, inferInstance,
    complexMulOpULift.{u} (-Complex.I / (γ : ℂ)), complexMulOpULift.{u} (Complex.I / (γ : ℂ)),
    ⟨hB_mono, hB_lip⟩, ⟨⟨hA_mono, hA_lip⟩, hA_inv⟩, ?_⟩
  rw [hdrs]

private lemma drsClass_mono_left {α θ : ℝ} {𝒜₁ 𝒜₂ ℬ : Set HilbertOperator.{u}} (h : 𝒜₁ ⊆ 𝒜₂) :
    drsClass α θ 𝒜₁ ℬ ⊆ drsClass α θ 𝒜₂ ℬ := by
  rintro T ⟨H, _, _, _, A, B, hA, hB, rfl⟩
  exact ⟨H, _, _, _, A, B, h hA, hB, rfl⟩

private lemma drsClass_mono_right {α θ : ℝ} {𝒜 ℬ₁ ℬ₂ : Set HilbertOperator.{u}} (h : ℬ₁ ⊆ ℬ₂) :
    drsClass α θ 𝒜 ℬ₁ ⊆ drsClass α θ 𝒜 ℬ₂ := by
  rintro T ⟨H, _, _, _, A, B, hA, hB, rfl⟩
  exact ⟨H, _, _, _, A, B, hA, h hB, rfl⟩

/-! ### DRS Contraction Impossibility Theorems -/

/-- For `0 < γ`, `1 / γ ≤ L`, `0 < ε`, and arbitrary `α, θ : ℝ`, the DRS operator class
`drsClass α θ (monotoneClass ∩ lipschitzClass L ∩ classInv (lipschitzClass γ)) monotoneClass`
is not contained in `lipschitzClass (1 - ε)`. -/
theorem drs_impossibility_inv_lipschitz {γ L α θ ε : ℝ} (hγ : 0 < γ) (hL : 1 / γ ≤ L)
    (hε : 0 < ε) :
    ¬ drsClass α θ (monotoneClass.{u} ∩ lipschitzClass.{u} L ∩ classInv (lipschitzClass.{u} γ))
        monotoneClass.{u} ⊆ lipschitzClass.{u} (1 - ε) := by
  intro hsub
  have hmem : HilbertOperator.of (ofFun (id : EuclideanSpace ℝ (ULift.{u} (Fin 2)) →
      EuclideanSpace ℝ (ULift.{u} (Fin 2)))) ∈
      drsClass α θ (monotoneClass.{u} ∩ lipschitzClass.{u} L ∩ classInv (lipschitzClass.{u} γ))
        monotoneClass.{u} :=
    drsClass_mono_right (fun T hT ↦ by exact hT.1)
      (ofFun_id_mem_drsClass_of_imag.{u} (α := α) (θ := θ) hγ hL)
  exact not_isSetLipschitz_ofFun_id_e2ULift.{u} hε (hsub hmem)

/-- Swapped DRS impossibility for inverse Lipschitz operators: for `0 < γ`, `1 / γ ≤ L`, `0 < ε`,
and arbitrary `α, θ : ℝ`, the class
`drsClass α θ monotoneClass (monotoneClass ∩ lipschitzClass L ∩ classInv (lipschitzClass γ))`
is not contained in `lipschitzClass (1 - ε)`. -/
theorem drs_impossibility_inv_lipschitz_swapped {γ L α θ ε : ℝ} (hγ : 0 < γ)
    (hL : 1 / γ ≤ L) (hε : 0 < ε) :
    ¬ drsClass α θ monotoneClass.{u}
        (monotoneClass.{u} ∩ lipschitzClass.{u} L ∩ classInv (lipschitzClass.{u} γ)) ⊆
        lipschitzClass.{u} (1 - ε) := by
  intro hsub
  have hmem : HilbertOperator.of (ofFun (id : EuclideanSpace ℝ (ULift.{u} (Fin 2)) →
      EuclideanSpace ℝ (ULift.{u} (Fin 2)))) ∈
      drsClass α θ monotoneClass.{u}
        (monotoneClass.{u} ∩ lipschitzClass.{u} L ∩ classInv (lipschitzClass.{u} γ)) :=
    drsClass_mono_left (fun T hT ↦ by exact hT.1)
      (ofFun_id_mem_drsClass_swapped_of_imag.{u} (α := α) (θ := θ) hγ hL)
  exact not_isSetLipschitz_ofFun_id_e2ULift.{u} hε (hsub hmem)

/-- Replacing `γ`-inverse Lipschitz continuity by global `γ`-metric subregularity still precludes
any `(1 - ε)`-Lipschitz contraction bound: for `0 < γ`, `1 / γ ≤ L`, `0 < ε`, and arbitrary
`α, θ : ℝ`, the class
`drsClass α θ (monotoneClass ∩ lipschitzClass L ∩ metricallySubregularClass γ) monotoneClass`
is not contained in `lipschitzClass (1 - ε)`. -/
theorem drs_impossibility_metrically_subregular_class {γ L α θ ε : ℝ} (hγ : 0 < γ)
    (hL : 1 / γ ≤ L) (hε : 0 < ε) :
    ¬ drsClass α θ
        (monotoneClass.{u} ∩ lipschitzClass.{u} L ∩ metricallySubregularClass.{u} γ)
        monotoneClass.{u} ⊆ lipschitzClass.{u} (1 - ε) := by
  intro hsub
  apply drs_impossibility_inv_lipschitz.{u} (α := α) (θ := θ) hγ hL hε
  refine Set.Subset.trans ?_ hsub
  exact drsClass_mono_left (Set.inter_subset_inter_right _
    (classInv_lipschitzClass_subset_metricallySubregularClass hγ))

/-- Swapped DRS impossibility for metrically subregular and Lipschitz monotone operators: for
`0 < γ`, `1 / γ ≤ L`, `0 < ε`, and arbitrary `α, θ : ℝ`, the class
`drsClass α θ monotoneClass (monotoneClass ∩ lipschitzClass L ∩ metricallySubregularClass γ)`
is not contained in `lipschitzClass (1 - ε)`. -/
theorem drs_impossibility_metrically_subregular_class_swapped {γ L α θ ε : ℝ} (hγ : 0 < γ)
    (hL : 1 / γ ≤ L) (hε : 0 < ε) :
    ¬ drsClass α θ monotoneClass.{u}
        (monotoneClass.{u} ∩ lipschitzClass.{u} L ∩ metricallySubregularClass.{u} γ) ⊆
        lipschitzClass.{u} (1 - ε) := by
  intro hsub
  apply drs_impossibility_inv_lipschitz_swapped.{u} (α := α) (θ := θ) hγ hL hε
  refine Set.Subset.trans ?_ hsub
  exact drsClass_mono_right (Set.inter_subset_inter_right _
    (classInv_lipschitzClass_subset_metricallySubregularClass hγ))

private lemma isMetricallySubregularAt_complexMulOp_imag {γ : ℝ} (hγ : 0 < γ)
    {z : ℂ} (hn : ‖z‖ = 1 / γ) (x₀ y₀ : EuclideanSpace ℝ (Fin 2))
    (hy₀ : y₀ ∈ complexMulOp z x₀) :
    IsMetricallySubregularAt γ (complexMulOp z) x₀ y₀ := by
  refine ⟨hy₀, Set.univ, Filter.univ_mem, fun x _ ↦ ?_⟩
  refine infEDist_le_ofReal_mul_infEDist_of_bound hγ fun y hy ↦ ?_
  have hsq : ‖y - y₀‖ ^ 2 = (1 / γ) ^ 2 * ‖x - x₀‖ ^ 2 := by
    rw [mem_complexMulOp_iff] at hy hy₀
    have hsub_vec : y - y₀ = e2Vec (z.re * (x - x₀).ofLp 0 - z.im * (x - x₀).ofLp 1)
        (z.im * (x - x₀).ofLp 0 + z.re * (x - x₀).ofLp 1) := by
      rw [hy, hy₀]; apply (WithLp.ofLp_injective 2); funext i
      fin_cases i <;> simp [e2Vec] <;> ring
    rw [hsub_vec, norm_sq_e2Vec]
    have hxy_sq := norm_sq_e2Vec ((x - x₀).ofLp 0) ((x - x₀).ofLp 1)
    rw [e2Vec_eq (x - x₀)] at hxy_sq
    have hid : (z.re * (x - x₀).ofLp 0 - z.im * (x - x₀).ofLp 1) ^ 2 +
        (z.im * (x - x₀).ofLp 0 + z.re * (x - x₀).ofLp 1) ^ 2 =
        (z.re ^ 2 + z.im ^ 2) * ((x - x₀).ofLp 0 ^ 2 + (x - x₀).ofLp 1 ^ 2) := by
      ring
    rw [hid, ← norm_sq_complex_eq' z, ← hxy_sq, hn]
  have hnorm : ‖x - x₀‖ = γ * ‖y - y₀‖ := (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg hγ.le (norm_nonneg _))).mp (by rw [mul_pow, hsq]; field_simp [hγ.ne'])
  calc Metric.infEDist x (opInv (complexMulOp z) y₀)
      ≤ edist x x₀ := Metric.infEDist_le_edist_of_mem hy₀
    _ = ENNReal.ofReal ‖x - x₀‖ := by rw [edist_dist, dist_eq_norm]
    _ = ENNReal.ofReal (γ * ‖y - y₀‖) := by rw [hnorm]
    _ = ENNReal.ofReal γ * ENNReal.ofReal ‖y - y₀‖ := ENNReal.ofReal_mul hγ.le
    _ = ENNReal.ofReal γ * edist y₀ y := by rw [edist_dist, dist_comm, dist_eq_norm]

/-- For `0 < γ`, `1 / γ ≤ L`, `0 < ε`, and arbitrary `α, θ : ℝ`, there exist maximally monotone
operators `A, B` on `EuclideanSpace ℝ (Fin 2)` with `0 ∈ opAdd A B 0` such that `A` is
`L`-Lipschitz and `γ`-metrically subregular at every graph pair (including `(0, 0)`), yet neither
`drsSetOp α θ A B` nor `drsSetOp α θ B A` is `(1 - ε)`-Lipschitz. -/
theorem exists_metrically_subregular_drs_not_contraction {γ L α θ ε : ℝ} (hγ : 0 < γ)
    (hL : 1 / γ ≤ L) (hε : 0 < ε) :
    ∃ A B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)),
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ opAdd A B 0 ∧
      IsSetMonotone A ∧ IsSetLipschitz L A ∧
      (∀ x₀ y₀, y₀ ∈ A x₀ → IsMetricallySubregularAt γ A x₀ y₀) ∧
      IsMetricallySubregularAt γ A 0 0 ∧ IsSetMonotone B ∧
      ¬ IsSetLipschitz (1 - ε) (drsSetOp α θ A B) ∧
      ¬ IsSetLipschitz (1 - ε) (drsSetOp α θ B A) := by
  let zA : ℂ := Complex.I / (γ : ℂ)
  let zB : ℂ := -Complex.I / (γ : ℂ)
  let A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := complexMulOp zA
  let B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := complexMulOp zB
  have hL_pos : 0 ≤ L := (by positivity : (0 : ℝ) ≤ 1 / γ).trans hL
  have hnA : ‖zA‖ = 1 / γ := by
    dsimp [zA]; rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hγ.le]
  have hA_max : IsMaximalMonotone A := isMaximalMonotone_complexMulOp (by simp [zA])
  have hB_max : IsMaximalMonotone B := isMaximalMonotone_complexMulOp (by simp [zB])
  have hA_lip : IsSetLipschitz L A := (isSetLipschitz_complexMulOp_iff hL_pos).mpr (hnA ▸ hL)
  have hA_0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ A 0 := by
    dsimp [A]; rw [mem_complexMulOp_iff]; apply (WithLp.ofLp_injective 2); funext i
    fin_cases i <;> simp
  have hB_0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B 0 := by
    dsimp [B]; rw [mem_complexMulOp_iff]; apply (WithLp.ofLp_injective 2); funext i
    fin_cases i <;> simp
  have hA_subreg : ∀ x₀ y₀, y₀ ∈ A x₀ → IsMetricallySubregularAt γ A x₀ y₀ :=
    fun x₀ y₀ hy₀ ↦ isMetricallySubregularAt_complexMulOp_imag hγ hnA x₀ y₀ hy₀
  have h1A : (1 : ℂ) + (α : ℂ) * zA ≠ 0 := by
    dsimp [zA]; rw [show Complex.I / (γ : ℂ) = ((1 / γ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_add_mul_I_ne_zero
  have h1B : (1 : ℂ) + (α : ℂ) * zB ≠ 0 := by
    dsimp [zB]; rw [show -Complex.I / (γ : ℂ) = ((-1 / γ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_add_mul_I_ne_zero
  have hAB : drsSetOp α θ A B = ofFun id := by
    dsimp [A, B]; rw [drsSetOp_complexMulOp h1A h1B]
    dsimp [zA, zB]; rw [drs_imag_witness_mul_eq hγ.ne', mul_one,
      show (1 - (θ : ℂ)) + (θ : ℂ) = 1 by ring, complexMulOp_one]
  have hBA : drsSetOp α θ B A = ofFun id := by
    dsimp [A, B]; rw [drsSetOp_complexMulOp h1B h1A]
    dsimp [zA, zB]
    rw [mul_comm (((1 : ℂ) - (α : ℂ) * (-Complex.I / (γ : ℂ))) /
        ((1 : ℂ) + (α : ℂ) * (-Complex.I / (γ : ℂ)))),
      drs_imag_witness_mul_eq hγ.ne', mul_one,
      show (1 - (θ : ℂ)) + (θ : ℂ) = 1 by ring, complexMulOp_one]
  refine ⟨A, B, hA_max, hB_max, ⟨0, hA_0, 0, hB_0, add_zero 0⟩, hA_max.isSetMonotone,
    hA_lip, hA_subreg, hA_subreg 0 0 hA_0, hB_max.isSetMonotone, ?_, ?_⟩
  · rw [hAB]; exact not_isSetLipschitz_ofFun_id_e2 hε
  · rw [hBA]; exact not_isSetLipschitz_ofFun_id_e2 hε

/-- Split-regularity DRS impossibility for inverse Lipschitz and Lipschitz monotone classes: for
`0 < γ`, `1 / γ ≤ L`, `0 < ε`, and arbitrary `α, θ : ℝ`, the class
`drsClass α θ (monotoneClass ∩ classInv (lipschitzClass γ)) (monotoneClass ∩ lipschitzClass L)`
is not contained in `lipschitzClass (1 - ε)`. -/
theorem drs_impossibility_inv_lipschitz_mono_lip {γ L α θ ε : ℝ} (hγ : 0 < γ)
    (hL : 1 / γ ≤ L) (hε : 0 < ε) :
    ¬ drsClass α θ (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} γ))
        (monotoneClass.{u} ∩ lipschitzClass.{u} L) ⊆ lipschitzClass.{u} (1 - ε) := by
  intro hsub
  have hmem : HilbertOperator.of (ofFun (id : EuclideanSpace ℝ (ULift.{u} (Fin 2)) →
      EuclideanSpace ℝ (ULift.{u} (Fin 2)))) ∈
      drsClass α θ (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} γ))
        (monotoneClass.{u} ∩ lipschitzClass.{u} L) :=
    drsClass_mono_left (fun T hT ↦ by exact ⟨hT.1.1, hT.2⟩)
      (ofFun_id_mem_drsClass_of_imag.{u} (α := α) (θ := θ) hγ hL)
  exact not_isSetLipschitz_ofFun_id_e2ULift.{u} hε (hsub hmem)

/-- Swapped split-regularity DRS impossibility for Lipschitz and inverse Lipschitz monotone
classes: for `0 < γ`, `1 / γ ≤ L`, `0 < ε`, and arbitrary `α, θ : ℝ`, the class
`drsClass α θ (monotoneClass ∩ lipschitzClass L) (monotoneClass ∩ classInv (lipschitzClass γ))`
is not contained in `lipschitzClass (1 - ε)`. -/
theorem drs_impossibility_inv_lipschitz_mono_lip_swapped {γ L α θ ε : ℝ} (hγ : 0 < γ)
    (hL : 1 / γ ≤ L) (hε : 0 < ε) :
    ¬ drsClass α θ (monotoneClass.{u} ∩ lipschitzClass.{u} L)
        (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} γ)) ⊆ lipschitzClass.{u} (1 - ε) := by
  intro hsub
  have hmem : HilbertOperator.of (ofFun (id : EuclideanSpace ℝ (ULift.{u} (Fin 2)) →
      EuclideanSpace ℝ (ULift.{u} (Fin 2)))) ∈
      drsClass α θ (monotoneClass.{u} ∩ lipschitzClass.{u} L)
        (monotoneClass.{u} ∩ classInv (lipschitzClass.{u} γ)) :=
    drsClass_mono_right (fun T hT ↦ by exact ⟨hT.1.1, hT.2⟩)
      (ofFun_id_mem_drsClass_swapped_of_imag.{u} (α := α) (θ := θ) hγ hL)
  exact not_isSetLipschitz_ofFun_id_e2ULift.{u} hε (hsub hmem)

/-- Split-regularity DRS impossibility under global `γ`-metric subregularity: for `0 < γ`,
`1 / γ ≤ L`, `0 < ε`, and arbitrary `α, θ : ℝ`, the class
`drsClass α θ (monotoneClass ∩ metricallySubregularClass γ) (monotoneClass ∩ lipschitzClass L)`
is not contained in `lipschitzClass (1 - ε)`. -/
theorem drs_impossibility_metrically_subregular_mono_lip_class {γ L α θ ε : ℝ} (hγ : 0 < γ)
    (hL : 1 / γ ≤ L) (hε : 0 < ε) :
    ¬ drsClass α θ (monotoneClass.{u} ∩ metricallySubregularClass.{u} γ)
        (monotoneClass.{u} ∩ lipschitzClass.{u} L) ⊆ lipschitzClass.{u} (1 - ε) := by
  intro hsub
  apply drs_impossibility_inv_lipschitz_mono_lip.{u} (α := α) (θ := θ) hγ hL hε
  exact Set.Subset.trans
    (drsClass_mono_left (Set.inter_subset_inter_right _
      (classInv_lipschitzClass_subset_metricallySubregularClass hγ))) hsub

/-- Swapped split-regularity DRS impossibility under global `γ`-metric subregularity: for `0 < γ`,
`1 / γ ≤ L`, `0 < ε`, and arbitrary `α, θ : ℝ`, the class
`drsClass α θ (monotoneClass ∩ lipschitzClass L) (monotoneClass ∩ metricallySubregularClass γ)`
is not contained in `lipschitzClass (1 - ε)`. -/
theorem drs_impossibility_metrically_subregular_mono_lip_class_swapped {γ L α θ ε : ℝ}
    (hγ : 0 < γ) (hL : 1 / γ ≤ L) (hε : 0 < ε) :
    ¬ drsClass α θ (monotoneClass.{u} ∩ lipschitzClass.{u} L)
        (monotoneClass.{u} ∩ metricallySubregularClass.{u} γ) ⊆ lipschitzClass.{u} (1 - ε) := by
  intro hsub
  apply drs_impossibility_inv_lipschitz_mono_lip_swapped.{u} (α := α) (θ := θ) hγ hL hε
  exact Set.Subset.trans
    (drsClass_mono_right (Set.inter_subset_inter_right _
      (classInv_lipschitzClass_subset_metricallySubregularClass hγ))) hsub

/-- For `0 < γ`, `1 / γ ≤ L`, `0 < ε`, and arbitrary `α, θ : ℝ`, there exist maximally monotone
operators `A, B` on `EuclideanSpace ℝ (Fin 2)` with `0 ∈ opAdd A B 0`, `B` `L`-Lipschitz, and `A`
`γ`-metrically subregular at every graph pair (including `(0, 0)`), such that neither
`drsSetOp α θ A B` nor `drsSetOp α θ B A` is `(1 - ε)`-Lipschitz. -/
theorem exists_metrically_subregular_mono_lip_drs_not_contraction {γ L α θ ε : ℝ} (hγ : 0 < γ)
    (hL : 1 / γ ≤ L) (hε : 0 < ε) :
    ∃ A B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)),
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ opAdd A B 0 ∧
      IsSetMonotone A ∧ (∀ x₀ y₀, y₀ ∈ A x₀ → IsMetricallySubregularAt γ A x₀ y₀) ∧
      IsMetricallySubregularAt γ A 0 0 ∧ IsSetMonotone B ∧ IsSetLipschitz L B ∧
      ¬ IsSetLipschitz (1 - ε) (drsSetOp α θ A B) ∧
      ¬ IsSetLipschitz (1 - ε) (drsSetOp α θ B A) := by
  let zA : ℂ := Complex.I / (γ : ℂ)
  let zB : ℂ := -Complex.I / (γ : ℂ)
  have hL_pos : 0 ≤ L := (by positivity : (0 : ℝ) ≤ 1 / γ).trans hL
  have hnB : ‖zB‖ = 1 / γ := by
    dsimp [zB]
    rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hγ.le]
  have hB_lip : IsSetLipschitz L (complexMulOp zB) :=
    (isSetLipschitz_complexMulOp_iff hL_pos).mpr (hnB ▸ hL)
  have hA0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ complexMulOp zA 0 := by
    rw [mem_complexMulOp_iff]; apply (WithLp.ofLp_injective 2); funext i; fin_cases i <;> simp
  have hB0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ complexMulOp zB 0 := by
    rw [mem_complexMulOp_iff]; apply (WithLp.ofLp_injective 2); funext i; fin_cases i <;> simp
  have hA_max' : IsMaximalMonotone (complexMulOp zA) :=
    isMaximalMonotone_complexMulOp (by simp [zA])
  have hB_max' : IsMaximalMonotone (complexMulOp zB) :=
    isMaximalMonotone_complexMulOp (by simp [zB])
  have hnA : ‖zA‖ = 1 / γ := by
    dsimp [zA]; rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hγ.le]
  have hA_sub' : ∀ x₀ y₀, y₀ ∈ complexMulOp zA x₀ →
      IsMetricallySubregularAt γ (complexMulOp zA) x₀ y₀ :=
    fun x₀ y₀ hy₀ ↦ isMetricallySubregularAt_complexMulOp_imag hγ hnA x₀ y₀ hy₀
  have h1A : (1 : ℂ) + (α : ℂ) * zA ≠ 0 := by
    dsimp [zA]; rw [show Complex.I / (γ : ℂ) = ((1 / γ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_add_mul_I_ne_zero
  have h1B : (1 : ℂ) + (α : ℂ) * zB ≠ 0 := by
    dsimp [zB]; rw [show -Complex.I / (γ : ℂ) = ((-1 / γ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact one_add_mul_I_ne_zero
  have hdrs1 : drsSetOp α θ (complexMulOp zA) (complexMulOp zB) = ofFun id := by
    rw [drsSetOp_complexMulOp h1A h1B]; dsimp [zA, zB]
    rw [drs_imag_witness_mul_eq hγ.ne', mul_one, show (1 - (θ : ℂ)) + (θ : ℂ) = 1 by ring,
      complexMulOp_one]
  have hdrs2 : drsSetOp α θ (complexMulOp zB) (complexMulOp zA) = ofFun id := by
    rw [drsSetOp_complexMulOp h1B h1A]; dsimp [zA, zB]
    rw [mul_comm (((1 : ℂ) - (α : ℂ) * (-Complex.I / (γ : ℂ))) /
        ((1 : ℂ) + (α : ℂ) * (-Complex.I / (γ : ℂ)))),
      drs_imag_witness_mul_eq hγ.ne', mul_one,
      show (1 - (θ : ℂ)) + (θ : ℂ) = 1 by ring, complexMulOp_one]
  refine ⟨complexMulOp zA, complexMulOp zB, hA_max', hB_max',
    ⟨0, hA0, 0, hB0, add_zero 0⟩, hA_max'.isSetMonotone, hA_sub', hA_sub' 0 0 hA0,
    hB_max'.isSetMonotone, hB_lip, ?_, ?_⟩
  · rw [hdrs1]; exact not_isSetLipschitz_ofFun_id_e2 hε
  · rw [hdrs2]; exact not_isSetLipschitz_ofFun_id_e2 hε

end Papers.arxiv_1902_09788
