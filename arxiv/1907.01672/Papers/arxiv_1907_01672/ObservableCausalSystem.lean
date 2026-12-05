module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irineo Cabreros, John D. Storey, "Causal
   models on probability spaces", arXiv:1907.01672 (v1), https://arxiv.org/abs/1907.01672v1.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Observable Causal Systems

This module formalizes the axiomatic framework of observable causal systems (OCSs) on
probability spaces, together with generalized set-to-variable causality, potential-outcome
contraction operators, sub-system restriction, sample-space indicator partitions, potential-outcome
identification, and the generalized fundamental problem of causal inference, in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_1907_01672.FullAssignment`, `Papers.arxiv_1907_01672.PartialAssignment`,
  `Papers.arxiv_1907_01672.obsFullAssignment`, `Papers.arxiv_1907_01672.obsPartialAssignment`,
  `Papers.arxiv_1907_01672.mergeComplement`, `Papers.arxiv_1907_01672.mergeComplementEquiv`:
  full and partial assignments in `Set.range (X j)`, realized assignments, and complement gluing.
* `Papers.arxiv_1907_01672.fullIndicator`, `Papers.arxiv_1907_01672.partialIndicator`:
  joint indicator random variables for full assignments and contracted partial indicators.
* `Papers.arxiv_1907_01672.ObservableCausalSystem`,
  `Papers.arxiv_1907_01672.ObservableCausalSystem.partialOutcome`,
  `Papers.arxiv_1907_01672.ocsConst`: axiomatic complete potential outcomes, partial contraction,
  and canonical constant-off-diagonal OCS constructor.
* `Papers.arxiv_1907_01672.IsSetCausal`,
  `Papers.arxiv_1907_01672.exists_bidirectional_feedback_ocs`: generalized set-to-variable
  causality and concrete probability-space witness exhibiting mutual causal feedback.
* `Papers.arxiv_1907_01672.partialOutcome_empty`: full contraction over `S = ∅` recovers `X i`.
* `Papers.arxiv_1907_01672.PartialOutcomeFamily`, `Papers.arxiv_1907_01672.mergeSplit`,
  `Papers.arxiv_1907_01672.contractFamily`, `Papers.arxiv_1907_01672.contractOp`,
  `Papers.arxiv_1907_01672.contractOp_comp`, `Papers.arxiv_1907_01672.contractOp_foldr_comp`,
  `Papers.arxiv_1907_01672.contractOp_fin_comp`: contraction operators and composition laws.
* `Papers.arxiv_1907_01672.ObservableCausalSystem.restrict`,
  `Papers.arxiv_1907_01672.restrict_partialOutcome`: induced sub-OCS on a subset `T : Set ι`.
* `Papers.arxiv_1907_01672.indicatorSet`, `Papers.arxiv_1907_01672.iUnion_indicatorSet`,
  `Papers.arxiv_1907_01672.indicatorSet_inter_eq_empty`,
  `Papers.arxiv_1907_01672.IsIdentifiedAt`, `Papers.arxiv_1907_01672.identifiedSet`,
  `Papers.arxiv_1907_01672.identifiedSet_eq_indicatorSet`,
  `Papers.arxiv_1907_01672.identifiedSet_inter_eq_empty`: indicator partition, non-tautological
  identification across all compatible OCSs, and disjointness of identified loci.

## Source correspondence

* Section 5.1–5.2: `FullAssignment`,
  `PartialAssignment`, `fullIndicator`, `partialIndicator`, `ObservableCausalSystem`,
  `ObservableCausalSystem.partialOutcome`.
* Section 5.3: `IsSetCausal`,
  `exists_bidirectional_feedback_ocs`.
* Section 5.5: `partialOutcome_empty`.
* Section 5.5 & Appendix B:
  `contractFamily`, `contractOp`, `contractOp_comp`, `contractOp_foldr_comp`,
  `contractOp_fin_comp`, `contractOp_comm`, `contractOp_assoc`,
  `ObservableCausalSystem.restrict`, `restrict_partialOutcome`.
* Section 5.5 & Appendix C: `indicatorSet`,
  `iUnion_indicatorSet`, `indicatorSet_inter_eq_empty`, `partialOutcome_eq_double_finsum`,
  `IsIdentifiedAt`, `identifiedSet`, `identifiedSet_eq_indicatorSet`,
  `identifiedSet_inter_eq_empty`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_1907_01672

/-! ### Assignments and Complement Gluing -/

section Assignments

variable {Ω ι : Type*}

/-- Full assignment for observables `X : ι → Ω → ℝ`, choosing a value in `Set.range (X j)` for
each index `j : ι`. -/
abbrev FullAssignment (X : ι → Ω → ℝ) : Type _ := (j : ι) → Set.range (X j)

/-- Partial assignment on `S : Set ι` for observables `X : ι → Ω → ℝ`, choosing a value in
`Set.range (X j)` for each `j : S`. -/
abbrev PartialAssignment (X : ι → Ω → ℝ) (S : Set ι) : Type _ := (j : S) → Set.range (X j)

/-- Realized full assignment of `X` at sample point `ω`, mapping `j` to `X j ω`. -/
def obsFullAssignment (X : ι → Ω → ℝ) (ω : Ω) : FullAssignment X := fun j ↦ ⟨X j ω, ⟨ω, rfl⟩⟩

theorem obsFullAssignment_def (X : ι → Ω → ℝ) (ω : Ω) :
    obsFullAssignment X ω = fun j ↦ ⟨X j ω, ⟨ω, rfl⟩⟩ := by rfl

@[simp, grind =] theorem obsFullAssignment_apply (X : ι → Ω → ℝ) (ω : Ω) (j : ι) :
    obsFullAssignment X ω j = ⟨X j ω, ⟨ω, rfl⟩⟩ := by rfl

theorem coe_obsFullAssignment_apply (X : ι → Ω → ℝ) (ω : Ω) (j : ι) :
    (obsFullAssignment X ω j : ℝ) = X j ω := by rfl

/-- Realized partial assignment of `X` on `S : Set ι` at sample point `ω`. -/
def obsPartialAssignment (X : ι → Ω → ℝ) (S : Set ι) (ω : Ω) : PartialAssignment X S :=
  fun j ↦ ⟨X j.1 ω, ⟨ω, rfl⟩⟩

theorem obsPartialAssignment_def (X : ι → Ω → ℝ) (S : Set ι) (ω : Ω) :
    obsPartialAssignment X S ω = fun j ↦ ⟨X j.1 ω, ⟨ω, rfl⟩⟩ := by rfl

@[simp, grind =] theorem obsPartialAssignment_apply (X : ι → Ω → ℝ) (S : Set ι) (ω : Ω) (j : S) :
    obsPartialAssignment X S ω j = ⟨X j.1 ω, ⟨ω, rfl⟩⟩ := by rfl

theorem coe_obsPartialAssignment_apply (X : ι → Ω → ℝ) (S : Set ι) (ω : Ω) (j : S) :
    (obsPartialAssignment X S ω j : ℝ) = X j.1 ω := by rfl

/-- Glues partial assignments `xS` on `S` and `xSc` on `Sᶜ` into a full assignment on `ι`. -/
noncomputable def mergeComplement {X : ι → Ω → ℝ} {S : Set ι}
    (xS : PartialAssignment X S) (xSc : PartialAssignment X Sᶜ) : FullAssignment X :=
  fun j ↦ @dite _ (j ∈ S) (Classical.propDecidable (j ∈ S))
    (fun hj ↦ xS ⟨j, hj⟩) (fun hj ↦ xSc ⟨j, hj⟩)

theorem mergeComplement_def {X : ι → Ω → ℝ} {S : Set ι}
    (xS : PartialAssignment X S) (xSc : PartialAssignment X Sᶜ) (j : ι) :
    mergeComplement xS xSc j = @dite _ (j ∈ S) (Classical.propDecidable (j ∈ S))
      (fun hj ↦ xS ⟨j, hj⟩) (fun hj ↦ xSc ⟨j, hj⟩) := by rfl

@[simp, grind =] theorem mergeComplement_of_mem {X : ι → Ω → ℝ} {S : Set ι}
    (xS : PartialAssignment X S) (xSc : PartialAssignment X Sᶜ) {j : ι} (hj : j ∈ S) :
    mergeComplement xS xSc j = xS ⟨j, hj⟩ := by
  classical
  change (if h : j ∈ S then xS ⟨j, h⟩ else xSc ⟨j, h⟩) = xS ⟨j, hj⟩; simp [hj]

@[simp, grind =] theorem mergeComplement_of_notMem {X : ι → Ω → ℝ} {S : Set ι}
    (xS : PartialAssignment X S) (xSc : PartialAssignment X Sᶜ) {j : ι} (hj : j ∉ S) :
    mergeComplement xS xSc j = xSc ⟨j, hj⟩ := by
  classical
  change (if h : j ∈ S then xS ⟨j, h⟩ else xSc ⟨j, h⟩) = xSc ⟨j, hj⟩; simp [hj]

@[simp, grind =] theorem mergeComplement_obsPartialAssignment (X : ι → Ω → ℝ) (S : Set ι) (ω : Ω) :
    mergeComplement (obsPartialAssignment X S ω) (obsPartialAssignment X Sᶜ ω) =
      obsFullAssignment X ω := by
  funext j; by_cases hj : j ∈ S <;> simp [hj]

theorem mergeComplement_eq_obsFullAssignment_iff {X : ι → Ω → ℝ} {S : Set ι}
    (xS : PartialAssignment X S) (xSc : PartialAssignment X Sᶜ) (ω : Ω) :
    mergeComplement xS xSc = obsFullAssignment X ω ↔
      xS = obsPartialAssignment X S ω ∧ xSc = obsPartialAssignment X Sᶜ ω := by
  refine ⟨fun h ↦ ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩, ?_⟩
  · simpa [j.2] using congr_fun h j.1
  · have hnot : j.1 ∉ S := j.2; simpa [hnot] using congr_fun h j.1
  · rintro ⟨rfl, rfl⟩; exact mergeComplement_obsPartialAssignment X S ω

/-- Canonical equivalence between pairs of complementary partial assignments on `S` and `Sᶜ` and
full assignments on `ι`. -/
noncomputable def mergeComplementEquiv (X : ι → Ω → ℝ) (S : Set ι) :
    (PartialAssignment X S × PartialAssignment X Sᶜ) ≃ FullAssignment X where
  toFun p := mergeComplement p.1 p.2
  invFun x := (fun j ↦ x j.1, fun j ↦ x j.1)
  left_inv := by
    rintro ⟨xS, xSc⟩; ext j
    · simp [j.2]
    · have hnot : j.1 ∉ S := j.2; simp [hnot]
  right_inv x := by funext j; by_cases hj : j ∈ S <;> simp [hj]

@[simp, grind =] theorem mergeComplementEquiv_apply (X : ι → Ω → ℝ) (S : Set ι)
    (p : PartialAssignment X S × PartialAssignment X Sᶜ) :
    mergeComplementEquiv X S p = mergeComplement p.1 p.2 := by rfl

@[simp, grind =] theorem mergeComplementEquiv_symm_apply (X : ι → Ω → ℝ) (S : Set ι)
    (x : FullAssignment X) :
    (mergeComplementEquiv X S).symm x =
      (fun (j : ↑S) ↦ x j.1, fun (j : ↑(Sᶜ)) ↦ x j.1) := by rfl

end Assignments

/-! ### Full and Partial Indicators -/

section Indicators

variable {Ω ι : Type*}

/-- Full indicator random variable $I_{\boldsymbol{X} = \boldsymbol{x}}$, taking value `1` at `ω`
when `X j ω = x j` for every `j : ι` and `0` otherwise. -/
noncomputable def fullIndicator (X : ι → Ω → ℝ) (x : FullAssignment X) : Ω → ℝ :=
  {ω | ∀ j, X j ω = (x j : ℝ)}.indicator 1

theorem fullIndicator_def (X : ι → Ω → ℝ) (x : FullAssignment X) :
    fullIndicator X x = {ω | ∀ j, X j ω = (x j : ℝ)}.indicator 1 := by rfl

@[simp, grind =] theorem fullIndicator_eq_one_iff (X : ι → Ω → ℝ) (x : FullAssignment X) (ω : Ω) :
    fullIndicator X x ω = 1 ↔ ∀ j, X j ω = (x j : ℝ) := by
  classical simp [fullIndicator, Set.indicator_apply]

@[simp, grind =] theorem fullIndicator_eq_zero_iff (X : ι → Ω → ℝ) (x : FullAssignment X) (ω : Ω) :
    fullIndicator X x ω = 0 ↔ ¬ ∀ j, X j ω = (x j : ℝ) := by
  classical simp [fullIndicator, Set.indicator_apply]

/-- Every full indicator takes only the values `0` or `1`. -/
theorem fullIndicator_eq_zero_or_one (X : ι → Ω → ℝ) (x : FullAssignment X) (ω : Ω) :
    fullIndicator X x ω = 0 ∨ fullIndicator X x ω = 1 := by
  by_cases h : ∀ j, X j ω = (x j : ℝ)
  · exact Or.inr ((fullIndicator_eq_one_iff X x ω).mpr h)
  · exact Or.inl ((fullIndicator_eq_zero_iff X x ω).mpr h)

@[simp, grind =]
theorem fullIndicator_obsFullAssignment (X : ι → Ω → ℝ) (ω : Ω) :
    fullIndicator X (obsFullAssignment X ω) ω = 1 := by simp

/-- `fullIndicator X x ω` equals `1` if and only if `x` is the realized full assignment at `ω`. -/
theorem fullIndicator_eq_one_iff_eq_obs (X : ι → Ω → ℝ) (x : FullAssignment X) (ω : Ω) :
    fullIndicator X x ω = 1 ↔ x = obsFullAssignment X ω := by
  rw [fullIndicator_eq_one_iff]
  exact ⟨fun h ↦ funext fun j ↦ Subtype.ext (h j).symm, fun h ↦ h ▸ fun _ ↦ rfl⟩

private theorem fullIndicator_eq_zero_of_ne_obs (X : ι → Ω → ℝ) {x : FullAssignment X} {ω : Ω}
    (hne : x ≠ obsFullAssignment X ω) : fullIndicator X x ω = 0 :=
  (fullIndicator_eq_zero_or_one X x ω).resolve_right fun h1 ↦
    hne ((fullIndicator_eq_one_iff_eq_obs X x ω).mp h1)

/-- If `ι` is finite and each coordinate observable `X j` is measurable, then `fullIndicator X x`
is measurable. -/
theorem measurable_fullIndicator [MeasurableSpace Ω] [Finite ι] {X : ι → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (x : FullAssignment X) : Measurable (fullIndicator X x) := by
  have heq : {ω | ∀ j, X j ω = (x j : ℝ)} = ⋂ j, {ω | X j ω = (x j : ℝ)} := by ext ω; simp
  exact measurable_const.indicator
    (heq ▸ MeasurableSet.iInter fun j ↦ measurableSet_eq_fun (hX j) measurable_const)

/-- Partial indicator random variable
$I_{\boldsymbol{X}^{\mathcal{S}} = \boldsymbol{x}^{\mathcal{S}}}$, defined by contracting the full
indicator over all complementary partial assignments on `Sᶜ`. -/
noncomputable def partialIndicator (X : ι → Ω → ℝ) (S : Set ι)
    (xS : PartialAssignment X S) (ω : Ω) : ℝ :=
  ∑ᶠ (xSc : PartialAssignment X Sᶜ), fullIndicator X (mergeComplement xS xSc) ω

theorem partialIndicator_def (X : ι → Ω → ℝ) (S : Set ι)
    (xS : PartialAssignment X S) (ω : Ω) :
    partialIndicator X S xS ω =
      ∑ᶠ (xSc : PartialAssignment X Sᶜ), fullIndicator X (mergeComplement xS xSc) ω := by rfl

/-- Contraction of full indicators over `Sᶜ` coincides pointwise with the indicator of the event
`{ω | ∀ j : S, X j.1 ω = xS j}`. -/
theorem partialIndicator_eq_indicator (X : ι → Ω → ℝ) (S : Set ι)
    (xS : PartialAssignment X S) (ω : Ω) :
    partialIndicator X S xS ω =
      ({ω | ∀ j : S, X j.1 ω = (xS j : ℝ)} : Set Ω).indicator 1 ω := by
  rw [partialIndicator_def, finsum_eq_single _ (obsPartialAssignment X Sᶜ ω)]
  · by_cases h : ∀ j : S, X j.1 ω = (xS j : ℝ)
    · have hxS : xS = obsPartialAssignment X S ω := funext fun j ↦ Subtype.ext (h j).symm
      rw [Set.indicator_of_mem h, hxS, mergeComplement_obsPartialAssignment,
        fullIndicator_obsFullAssignment]
      rfl
    · have hne : mergeComplement xS (obsPartialAssignment X Sᶜ ω) ≠ obsFullAssignment X ω := by
        rw [Ne, mergeComplement_eq_obsFullAssignment_iff]; rintro ⟨rfl, -⟩; exact h fun _ ↦ rfl
      rw [fullIndicator_eq_zero_of_ne_obs X hne, Set.indicator_of_notMem h]
  · intro xSc hxSc
    apply fullIndicator_eq_zero_of_ne_obs
    rw [Ne, mergeComplement_eq_obsFullAssignment_iff]; rintro ⟨-, h2⟩; exact hxSc h2

@[simp, grind =]
theorem partialIndicator_eq_one_iff (X : ι → Ω → ℝ) (S : Set ι)
    (xS : PartialAssignment X S) (ω : Ω) :
    partialIndicator X S xS ω = 1 ↔ ∀ j : S, X j.1 ω = (xS j : ℝ) := by
  classical rw [partialIndicator_eq_indicator]; simp [Set.indicator_apply]

@[simp, grind =]
theorem partialIndicator_eq_zero_iff (X : ι → Ω → ℝ) (S : Set ι)
    (xS : PartialAssignment X S) (ω : Ω) :
    partialIndicator X S xS ω = 0 ↔ ¬ ∀ j : S, X j.1 ω = (xS j : ℝ) := by
  classical rw [partialIndicator_eq_indicator]; simp [Set.indicator_apply]

/-- Every partial indicator takes only the values `0` or `1`. -/
theorem partialIndicator_eq_zero_or_one (X : ι → Ω → ℝ) (S : Set ι)
    (xS : PartialAssignment X S) (ω : Ω) :
    partialIndicator X S xS ω = 0 ∨ partialIndicator X S xS ω = 1 := by
  by_cases h : ∀ j : S, X j.1 ω = (xS j : ℝ)
  · exact Or.inr ((partialIndicator_eq_one_iff X S xS ω).mpr h)
  · exact Or.inl ((partialIndicator_eq_zero_iff X S xS ω).mpr h)

@[simp, grind =]
theorem partialIndicator_obsPartialAssignment (X : ι → Ω → ℝ) (S : Set ι) (ω : Ω) :
    partialIndicator X S (obsPartialAssignment X S ω) ω = 1 := by simp

/-- `partialIndicator X S xS ω` equals `1` if and only if `xS` is the realized partial assignment
on `S` at `ω`. -/
theorem partialIndicator_eq_one_iff_eq_obs (X : ι → Ω → ℝ) (S : Set ι)
    (xS : PartialAssignment X S) (ω : Ω) :
    partialIndicator X S xS ω = 1 ↔ xS = obsPartialAssignment X S ω := by
  rw [partialIndicator_eq_one_iff]
  exact ⟨fun h ↦ funext fun j ↦ Subtype.ext (h j).symm, fun h ↦ h ▸ fun _ ↦ rfl⟩

private theorem partialIndicator_eq_zero_of_ne_obs (X : ι → Ω → ℝ) (S : Set ι)
    {xS : PartialAssignment X S} {ω : Ω} (hne : xS ≠ obsPartialAssignment X S ω) :
    partialIndicator X S xS ω = 0 :=
  (partialIndicator_eq_zero_or_one X S xS ω).resolve_right fun h1 ↦
    hne ((partialIndicator_eq_one_iff_eq_obs X S xS ω).mp h1)

/-- If `ι` is finite and each coordinate observable `X j` is measurable, then every partial
indicator `partialIndicator X S xS` is measurable. -/
theorem measurable_partialIndicator [MeasurableSpace Ω] [Finite ι] {X : ι → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (S : Set ι) (xS : PartialAssignment X S) :
    Measurable (partialIndicator X S xS) := by
  have heq : partialIndicator X S xS =
      ({ω | ∀ j : S, X j.1 ω = (xS j : ℝ)} : Set Ω).indicator 1 :=
    funext (partialIndicator_eq_indicator X S xS)
  have hInter :
      {ω | ∀ j : S, X j.1 ω = (xS j : ℝ)} = ⋂ j : S, {ω | X j.1 ω = (xS j : ℝ)} := by ext ω; simp
  rw [heq]
  exact measurable_const.indicator
    (hInter ▸ MeasurableSet.iInter fun j ↦ measurableSet_eq_fun (hX j.1) measurable_const)

end Indicators

/-! ### Observable Causal Systems and Partial Potential-Outcome Contraction -/

section OCS

/-- An observable causal system (OCS) associated with real-valued observable random variables
`X : ι → Ω → ℝ` on a measurable space `Ω`, equipping `X` with measurable complete potential
outcomes $X^i_{\boldsymbol{X} = \boldsymbol{x}}$ satisfying observational consistency. -/
@[ext]
structure ObservableCausalSystem {Ω ι : Type*} [MeasurableSpace Ω] (X : ι → Ω → ℝ) where
  /-- Complete potential outcomes $X^i_{\boldsymbol{X} = \boldsymbol{x}}$ for each variable
  index `i : ι` and full assignment `x : FullAssignment X`. -/
  complete : ι → FullAssignment X → Ω → ℝ
  /-- Measurability of every complete potential outcome random variable. -/
  measurable_complete : ∀ i x, Measurable (complete i x)
  /-- Observational consistency: whenever `X` realizes `x` at `ω`, the complete potential outcome
  of variable `i` under `x` equals `x i`. -/
  obs_consistent : ∀ ω x, fullIndicator X x ω = 1 → ∀ i, complete i x ω = (x i : ℝ)

variable {Ω ι : Type*} [MeasurableSpace Ω] {X : ι → Ω → ℝ}

@[simp, grind =]
theorem complete_obsFullAssignment (ocs : ObservableCausalSystem X) (i : ι) (ω : Ω) :
    ocs.complete i (obsFullAssignment X ω) ω = X i ω :=
  ocs.obs_consistent ω (obsFullAssignment X ω) (fullIndicator_obsFullAssignment X ω) i

/-- Partial potential outcome $X^i_{\boldsymbol{X}^{\mathcal{S}} = \boldsymbol{x}^{\mathcal{S}}}$
derived from `ocs.complete` by contracting over the complementary index set `Sᶜ`. -/
noncomputable def ObservableCausalSystem.partialOutcome (ocs : ObservableCausalSystem X)
    (i : ι) (S : Set ι) (xS : PartialAssignment X S) (ω : Ω) : ℝ :=
  ∑ᶠ (xSc : PartialAssignment X Sᶜ),
    partialIndicator X Sᶜ xSc ω * ocs.complete i (mergeComplement xS xSc) ω

theorem partialOutcome_def (ocs : ObservableCausalSystem X) (i : ι) (S : Set ι)
    (xS : PartialAssignment X S) (ω : Ω) :
    ocs.partialOutcome i S xS ω =
      ∑ᶠ (xSc : PartialAssignment X Sᶜ),
        partialIndicator X Sᶜ xSc ω * ocs.complete i (mergeComplement xS xSc) ω := by rfl

/-- At sample point `ω`, `ocs.partialOutcome i S xS ω` selects the complete potential outcome
obtained by gluing `xS` with the realized values of `X` on `Sᶜ` at `ω`. -/
theorem partialOutcome_apply_eq_complete (ocs : ObservableCausalSystem X) (i : ι) (S : Set ι)
    (xS : PartialAssignment X S) (ω : Ω) :
    ocs.partialOutcome i S xS ω =
      ocs.complete i (mergeComplement xS (obsPartialAssignment X Sᶜ ω)) ω := by
  rw [partialOutcome_def, finsum_eq_single _ (obsPartialAssignment X Sᶜ ω)]
  · simp
  · intro xSc hxSc; rw [partialIndicator_eq_zero_of_ne_obs X Sᶜ hxSc, zero_mul]

/-- For finitely many finite-range measurable observables `X`, every contracted partial potential
outcome `ocs.partialOutcome i S xS` is measurable. -/
theorem measurable_partialOutcome [Finite ι] [∀ j, Finite (Set.range (X j))]
    (ocs : ObservableCausalSystem X) (hX : ∀ j, Measurable (X j)) (i : ι) (S : Set ι)
    (xS : PartialAssignment X S) : Measurable (ocs.partialOutcome i S xS) := by
  classical
  let _ : Fintype (PartialAssignment X Sᶜ) := Fintype.ofFinite (PartialAssignment X Sᶜ)
  have heq : ocs.partialOutcome i S xS =
      fun ω ↦ ∑ xSc : PartialAssignment X Sᶜ,
        partialIndicator X Sᶜ xSc ω * ocs.complete i (mergeComplement xS xSc) ω := by
    funext ω; rw [partialOutcome_def, finsum_eq_sum_of_fintype]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun xSc _ ↦
    (measurable_partialIndicator hX Sᶜ xSc).mul (ocs.measurable_complete i _)

/-- Contracting over the empty complement (`S = Set.univ`) recovers `ocs.complete`. -/
@[simp, grind =] theorem partialOutcome_univ (ocs : ObservableCausalSystem X) (i : ι)
    (xS : PartialAssignment X Set.univ) :
    ocs.partialOutcome i Set.univ xS = ocs.complete i (fun j ↦ xS ⟨j, Set.mem_univ j⟩) := by
  funext ω; rw [partialOutcome_apply_eq_complete]; congr 1; funext j; simp

/-- Whenever `partialIndicator X S xS ω = 1`, the partial potential outcome
`ocs.partialOutcome i S xS ω` equals the realized observable `X i ω`. -/
theorem partialOutcome_of_partialIndicator_eq_one (ocs : ObservableCausalSystem X) (i : ι)
    {S : Set ι} {xS : PartialAssignment X S} {ω : Ω} (h : partialIndicator X S xS ω = 1) :
    ocs.partialOutcome i S xS ω = X i ω := by
  rw [partialOutcome_apply_eq_complete, (partialIndicator_eq_one_iff_eq_obs X S xS ω).mp h,
    mergeComplement_obsPartialAssignment, complete_obsFullAssignment]

@[simp, grind =] theorem partialOutcome_obsPartialAssignment (ocs : ObservableCausalSystem X)
    (i : ι) (S : Set ι) (ω : Ω) :
    ocs.partialOutcome i S (obsPartialAssignment X S ω) ω = X i ω :=
  partialOutcome_of_partialIndicator_eq_one ocs i (partialIndicator_obsPartialAssignment X S ω)

/-- Canonical observable causal system associated with measurable observables `X` and `c : ℝ`,
assigning `x i` on `{ω | ∀ j, X j ω = x j}` and `c` everywhere else. -/
noncomputable def ocsConst [Finite ι] (X : ι → Ω → ℝ) (hX : ∀ j, Measurable (X j)) (c : ℝ) :
    ObservableCausalSystem X where
  complete i x ω :=
    @ite ℝ (∀ j, X j ω = (x j : ℝ)) (Classical.propDecidable _) (x i : ℝ) c
  measurable_complete i x := by
    have hInter : {ω | ∀ j, X j ω = (x j : ℝ)} = ⋂ j, {ω | X j ω = (x j : ℝ)} := by ext ω; simp
    have hset : MeasurableSet {ω | ∀ j, X j ω = (x j : ℝ)} :=
      hInter ▸ MeasurableSet.iInter fun j ↦ measurableSet_eq_fun (hX j) measurable_const
    have heq : (fun ω ↦ @ite ℝ (∀ j, X j ω = (x j : ℝ)) (Classical.propDecidable _) (x i : ℝ) c) =
        ({ω | ∀ j, X j ω = (x j : ℝ)} : Set Ω).indicator
          (fun _ ↦ (x i : ℝ) - c) + fun _ ↦ c := by
      funext ω; by_cases h : ∀ j, X j ω = (x j : ℝ)
      · rw [Pi.add_apply, Set.indicator_of_mem h, sub_add_cancel]; split_ifs; rfl
      · rw [Pi.add_apply, Set.indicator_of_notMem h, zero_add]; split_ifs; rfl
    exact heq ▸ (measurable_const.indicator hset).add measurable_const
  obs_consistent ω x hx i := by
    split_ifs with h
    · rfl
    · exact False.elim (h ((fullIndicator_eq_one_iff X x ω).mp hx))

private theorem ocsConst_partialOutcome_of_ne_one [Finite ι] (X : ι → Ω → ℝ)
    (hX : ∀ j, Measurable (X j)) (c : ℝ) (i : ι) {S : Set ι} {xS : PartialAssignment X S}
    {ω : Ω} (hne : partialIndicator X S xS ω ≠ 1) :
    (ocsConst X hX c).partialOutcome i S xS ω = c := by
  rw [partialOutcome_apply_eq_complete]; dsimp only [ocsConst]; split_ifs with hall
  · exact False.elim (hne ((partialIndicator_eq_one_iff X S xS ω).mpr fun j ↦ by
      simpa [j.2] using hall j.1))
  · rfl

/-- Every indexed family of observables admits at least one `ObservableCausalSystem` (for
instance, with constant complete potential outcomes `fun _ ↦ x i`). -/
instance instNonemptyObservableCausalSystem (X : ι → Ω → ℝ) :
    Nonempty (ObservableCausalSystem X) :=
  ⟨⟨fun i x _ ↦ (x i : ℝ), fun _ _ ↦ measurable_const, fun _ _ _ _ ↦ rfl⟩⟩

/-- Every finite family of measurable observables admits an `ObservableCausalSystem` given by
`ocsConst`. -/
theorem nonempty_observableCausalSystem [Finite ι] (X : ι → Ω → ℝ)
    (hX : ∀ j, Measurable (X j)) : Nonempty (ObservableCausalSystem X) := ⟨ocsConst X hX 0⟩

end OCS

/-! ### Generalized Causality and Bidirectional Feedback -/

section Causality

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Generalized set-to-variable causality ($\boldsymbol{X}^{\mathcal{S}} \to X^i$): `S` is causal
for `X i` under `P` if two distinct partial assignments on `S` yield pointwise distinct partial
potential outcomes on a measurable event of nonzero `P`-measure. -/
def IsSetCausal (P : Measure Ω) {X : ι → Ω → ℝ} (ocs : ObservableCausalSystem X)
    (S : Set ι) (i : ι) : Prop :=
  ∃ x₁ x₂ : PartialAssignment X S, x₁ ≠ x₂ ∧
    ∃ F : Set Ω, MeasurableSet F ∧ P F ≠ 0 ∧
      ∀ ω ∈ F, ocs.partialOutcome i S x₁ ω ≠ ocs.partialOutcome i S x₂ ω

theorem isSetCausal_def (P : Measure Ω) {X : ι → Ω → ℝ} (ocs : ObservableCausalSystem X)
    (S : Set ι) (i : ι) :
    IsSetCausal P ocs S i =
      (∃ x₁ x₂ : PartialAssignment X S, x₁ ≠ x₂ ∧
        ∃ F : Set Ω, MeasurableSet F ∧ P F ≠ 0 ∧
          ∀ ω ∈ F, ocs.partialOutcome i S x₁ ω ≠ ocs.partialOutcome i S x₂ ω) := by rfl

@[simp, grind =] theorem isSetCausal_iff (P : Measure Ω) {X : ι → Ω → ℝ}
    (ocs : ObservableCausalSystem X) (S : Set ι) (i : ι) :
    IsSetCausal P ocs S i ↔
      ∃ x₁ x₂ : PartialAssignment X S, x₁ ≠ x₂ ∧
        ∃ F : Set Ω, MeasurableSet F ∧ P F ≠ 0 ∧
          ∀ ω ∈ F, ocs.partialOutcome i S x₁ ω ≠ ocs.partialOutcome i S x₂ ω := by rfl

/-- Under measurability and finiteness of ranges, `IsSetCausal P ocs S i` holds if and only if
some pair of distinct partial assignments produces partial potential outcomes differing on a set of
nonzero `P`-measure. -/
theorem isSetCausal_iff_measure_ne_zero [Finite ι] {X : ι → Ω → ℝ}
    [∀ j, Finite (Set.range (X j))] (P : Measure Ω) (ocs : ObservableCausalSystem X)
    (hX : ∀ j, Measurable (X j)) (S : Set ι) (i : ι) :
    IsSetCausal P ocs S i ↔
      ∃ x₁ x₂ : PartialAssignment X S, x₁ ≠ x₂ ∧
        P {ω | ocs.partialOutcome i S x₁ ω ≠ ocs.partialOutcome i S x₂ ω} ≠ 0 := by
  rw [isSetCausal_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x₁, x₂, hne, F, _, hPF, hdiff⟩
    exact ⟨x₁, x₂, hne, fun hzero ↦ hPF (measure_mono_null (fun ω hω ↦ hdiff ω hω) hzero)⟩
  · rintro ⟨x₁, x₂, hne, hP⟩
    have hm : MeasurableSet {ω | ocs.partialOutcome i S x₁ ω ≠ ocs.partialOutcome i S x₂ ω} :=
      (measurableSet_eq_fun (measurable_partialOutcome ocs hX i S x₁)
        (measurable_partialOutcome ocs hX i S x₂)).compl
    exact ⟨x₁, x₂, hne, _, hm, hP, fun _ hω ↦ hω⟩

/-- The empty set of variables is never causal for any variable `X i`. -/
theorem not_isSetCausal_empty (P : Measure Ω) {X : ι → Ω → ℝ} (ocs : ObservableCausalSystem X)
    (i : ι) : ¬ IsSetCausal P ocs ∅ i := by
  rintro ⟨x₁, x₂, hne, -⟩; exact hne (Subsingleton.elim x₁ x₂)

/-- Observable causal systems admit bidirectional causal feedback: there exists a probability
space `(Ω, P)` with two non-constant finite-range binary observables `X : Fin 2 → Ω → ℝ` and a
valid `ocs : ObservableCausalSystem X` such that `{0}` is causal for `1` and `{1}` is causal for
`0`. -/
theorem exists_bidirectional_feedback_ocs :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin 2 → Ω → ℝ) (_ : ∀ j, Measurable (X j))
      (_ : ∀ j, Finite (Set.range (X j))) (ocs : ObservableCausalSystem X),
      IsSetCausal P ocs {0} 1 ∧ IsSetCausal P ocs {1} 0 := by
  let P : Measure Bool :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  have hProb : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  let X : Fin 2 → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  let ocs : ObservableCausalSystem X :=
    { complete := fun i x _ ↦ if i = 0 then (x 1 : ℝ) else (x 0 : ℝ)
      measurable_complete := fun _ _ ↦ measurable_const
      obs_consistent := fun ω x hx i ↦ by
        have hall := (fullIndicator_eq_one_iff X x ω).mp hx
        have hx01 : (x 0 : ℝ) = (x 1 : ℝ) := by simpa [X] using (hall 0).symm.trans (hall 1)
        fin_cases i <;> simp [hx01] }
  have hP : P Set.univ ≠ 0 := by rw [hProb.measure_univ]; exact one_ne_zero
  refine ⟨Bool, inferInstance, P, hProb, X, fun _ ↦ measurable_of_countable _,
    fun j ↦ Set.finite_range (X j), ocs, ?_, ?_⟩
  · let x₀ : PartialAssignment X ({0} : Set (Fin 2)) := fun _ ↦ ⟨0, ⟨false, rfl⟩⟩
    let x₁ : PartialAssignment X ({0} : Set (Fin 2)) := fun _ ↦ ⟨1, ⟨true, rfl⟩⟩
    have hne : x₀ ≠ x₁ := fun h ↦ by
      have hval := congr_arg Subtype.val (congr_fun h ⟨0, rfl⟩); norm_num [x₀, x₁] at hval
    refine ⟨x₀, x₁, hne, Set.univ, MeasurableSet.univ, hP, fun ω _ ↦ ?_⟩
    rw [partialOutcome_apply_eq_complete, partialOutcome_apply_eq_complete]; simp [ocs, x₀, x₁]
  · let y₀ : PartialAssignment X ({1} : Set (Fin 2)) := fun _ ↦ ⟨0, ⟨false, rfl⟩⟩
    let y₁ : PartialAssignment X ({1} : Set (Fin 2)) := fun _ ↦ ⟨1, ⟨true, rfl⟩⟩
    have hne : y₀ ≠ y₁ := fun h ↦ by
      have hval := congr_arg Subtype.val (congr_fun h ⟨1, rfl⟩); norm_num [y₀, y₁] at hval
    refine ⟨y₀, y₁, hne, Set.univ, MeasurableSet.univ, hP, fun ω _ ↦ ?_⟩
    rw [partialOutcome_apply_eq_complete, partialOutcome_apply_eq_complete]; simp [ocs, y₀, y₁]

end Causality

/-! ### Fully Marginalized Potential Outcomes, Contractions, and Sub-OCSs -/

section Contraction

variable {Ω ι : Type*}

/-- Fully contracting complete potential outcomes over all indices (`S = ∅`) recovers the original
observable random variable `X i`. -/
@[simp, grind =] theorem partialOutcome_empty [MeasurableSpace Ω] {X : ι → Ω → ℝ}
    (ocs : ObservableCausalSystem X) (i : ι) (x₀ : PartialAssignment X ∅) :
    ocs.partialOutcome i ∅ x₀ = X i :=
  funext fun _ ↦ partialOutcome_of_partialIndicator_eq_one ocs i (by simp)

/-- Family of potential outcome random variables indexed by partial assignments on some index
subset `A : Set ι`. -/
abbrev PartialOutcomeFamily (X : ι → Ω → ℝ) : Type _ :=
  Σ A : Set ι, (PartialAssignment X A → Ω → ℝ)

private theorem partialOutcomeFamily_ext {X : ι → Ω → ℝ}
    {A₁ A₂ : Set ι} {F₁ : PartialAssignment X A₁ → Ω → ℝ}
    {F₂ : PartialAssignment X A₂ → Ω → ℝ} (hA : A₁ = A₂)
    (hF : ∀ (x₁ : PartialAssignment X A₁) (ω : Ω),
      F₁ x₁ ω = F₂ (fun j ↦ x₁ ⟨j.1, hA ▸ j.2⟩) ω) :
    (⟨A₁, F₁⟩ : PartialOutcomeFamily X) = ⟨A₂, F₂⟩ := by
  subst hA; congr; funext x₁ ω; exact hF x₁ ω

/-- Glues partial assignments on `A \ C` and `A ∩ C` into a partial assignment on `A`. -/
noncomputable def mergeSplit {X : ι → Ω → ℝ} {A C : Set ι}
    (xDiff : PartialAssignment X (A \ C)) (xInter : PartialAssignment X (A ∩ C)) :
    PartialAssignment X A :=
  fun j ↦ @dite _ (j.1 ∈ C) (Classical.propDecidable (j.1 ∈ C))
    (fun hj ↦ xInter ⟨j.1, ⟨j.2, hj⟩⟩) (fun hj ↦ xDiff ⟨j.1, ⟨j.2, hj⟩⟩)

theorem mergeSplit_def {X : ι → Ω → ℝ} {A C : Set ι}
    (xDiff : PartialAssignment X (A \ C)) (xInter : PartialAssignment X (A ∩ C)) (j : A) :
    mergeSplit xDiff xInter j = @dite _ (j.1 ∈ C) (Classical.propDecidable (j.1 ∈ C))
      (fun hj ↦ xInter ⟨j.1, ⟨j.2, hj⟩⟩) (fun hj ↦ xDiff ⟨j.1, ⟨j.2, hj⟩⟩) := by rfl

@[simp, grind =] theorem mergeSplit_of_mem {X : ι → Ω → ℝ} {A C : Set ι}
    (xDiff : PartialAssignment X (A \ C)) (xInter : PartialAssignment X (A ∩ C))
    {j : A} (hj : j.1 ∈ C) :
    mergeSplit xDiff xInter j = xInter ⟨j.1, ⟨j.2, hj⟩⟩ := by
  classical
  change (if h : j.1 ∈ C then xInter ⟨j.1, ⟨j.2, h⟩⟩ else xDiff ⟨j.1, ⟨j.2, h⟩⟩) =
    xInter ⟨j.1, ⟨j.2, hj⟩⟩; simp [hj]

@[simp, grind =] theorem mergeSplit_of_notMem {X : ι → Ω → ℝ} {A C : Set ι}
    (xDiff : PartialAssignment X (A \ C)) (xInter : PartialAssignment X (A ∩ C))
    {j : A} (hj : j.1 ∉ C) :
    mergeSplit xDiff xInter j = xDiff ⟨j.1, ⟨j.2, hj⟩⟩ := by
  classical
  change (if h : j.1 ∈ C then xInter ⟨j.1, ⟨j.2, h⟩⟩ else xDiff ⟨j.1, ⟨j.2, h⟩⟩) =
    xDiff ⟨j.1, ⟨j.2, hj⟩⟩; simp [hj]

/-- Equivalence between pairs of partial assignments on `A \ C` and `A ∩ C` and partial assignments
on `A`. -/
noncomputable def mergeSplitEquiv (X : ι → Ω → ℝ) (A C : Set ι) :
    (PartialAssignment X (A \ C) × PartialAssignment X (A ∩ C)) ≃ PartialAssignment X A where
  toFun p := mergeSplit p.1 p.2
  invFun xA := (fun j ↦ xA ⟨j.1, j.2.1⟩, fun j ↦ xA ⟨j.1, j.2.1⟩)
  left_inv := by rintro ⟨xDiff, xInter⟩; ext j <;> simp [j.2.2]
  right_inv xA := by funext j; by_cases hj : j.1 ∈ C <;> simp [hj]

@[simp, grind =] theorem mergeSplitEquiv_apply (X : ι → Ω → ℝ) (A C : Set ι)
    (p : PartialAssignment X (A \ C) × PartialAssignment X (A ∩ C)) :
    mergeSplitEquiv X A C p = mergeSplit p.1 p.2 := by rfl

@[simp, grind =] theorem mergeSplitEquiv_symm_apply (X : ι → Ω → ℝ) (A C : Set ι)
    (xA : PartialAssignment X A) :
    (mergeSplitEquiv X A C).symm xA =
      (fun (j : ↑(A \ C)) ↦ xA ⟨j.1, j.2.1⟩, fun (j : ↑(A ∩ C)) ↦ xA ⟨j.1, j.2.1⟩) := by rfl

/-- Contraction of a potential-outcome family `F` indexed by `A` over an index set `C`, removing
the common indices `A ∩ C` by summing against `partialIndicator X (A ∩ C)`. -/
noncomputable def contractFamily (X : ι → Ω → ℝ) (A C : Set ι)
    (F : PartialAssignment X A → Ω → ℝ) (xDiff : PartialAssignment X (A \ C)) (ω : Ω) : ℝ :=
  ∑ᶠ (xInter : PartialAssignment X (A ∩ C)),
    partialIndicator X (A ∩ C) xInter ω * F (mergeSplit xDiff xInter) ω

theorem contractFamily_def (X : ι → Ω → ℝ) (A C : Set ι)
    (F : PartialAssignment X A → Ω → ℝ) (xDiff : PartialAssignment X (A \ C)) (ω : Ω) :
    contractFamily X A C F xDiff ω =
      ∑ᶠ (xInter : PartialAssignment X (A ∩ C)),
        partialIndicator X (A ∩ C) xInter ω * F (mergeSplit xDiff xInter) ω := by rfl

/-- Pointwise evaluation of `contractFamily`: at sample point `ω`, only the realized partial
assignment `obsPartialAssignment X (A ∩ C) ω` survives in the contraction sum. -/
theorem contractFamily_apply_eq (X : ι → Ω → ℝ) (A C : Set ι)
    (F : PartialAssignment X A → Ω → ℝ) (xDiff : PartialAssignment X (A \ C)) (ω : Ω) :
    contractFamily X A C F xDiff ω =
      F (mergeSplit xDiff (obsPartialAssignment X (A ∩ C) ω)) ω := by
  rw [contractFamily_def, finsum_eq_single _ (obsPartialAssignment X (A ∩ C) ω)]
  · simp
  · intro xInter hxInter; rw [partialIndicator_eq_zero_of_ne_obs X (A ∩ C) hxInter, zero_mul]

/-- Contracting the complete potential-outcome family on `Set.univ` over `Sᶜ` agrees with
`ocs.partialOutcome i S`. -/
theorem contractFamily_univ_compl [MeasurableSpace Ω] {X : ι → Ω → ℝ}
    (ocs : ObservableCausalSystem X) (i : ι) (S : Set ι)
    (xDiff : PartialAssignment X (Set.univ \ Sᶜ)) :
    contractFamily X Set.univ Sᶜ
      (fun x ↦ ocs.complete i (fun j ↦ x ⟨j, Set.mem_univ j⟩)) xDiff =
      ocs.partialOutcome i S (fun j ↦ xDiff ⟨j.1, ⟨Set.mem_univ j.1, fun hc ↦ hc j.2⟩⟩) := by
  funext ω; rw [contractFamily_apply_eq, partialOutcome_apply_eq_complete]; congr 1; funext j
  by_cases hj : j ∈ S
  · have hnot : j ∉ Sᶜ := fun hc ↦ hc hj; simp [hj, hnot]
  · have hmem : j ∈ Sᶜ := hj; simp [hj, hmem]

/-- Contraction operator $M_C$ on `PartialOutcomeFamily X`, sending a family indexed by `A` to its
contracted family indexed by `A \ C`. -/
noncomputable def contractOp (X : ι → Ω → ℝ) (C : Set ι) :
    PartialOutcomeFamily X → PartialOutcomeFamily X :=
  fun ⟨A, F⟩ ↦ ⟨A \ C, contractFamily X A C F⟩

theorem contractOp_def (X : ι → Ω → ℝ) (C : Set ι) (fam : PartialOutcomeFamily X) :
    contractOp X C fam = ⟨fam.1 \ C, contractFamily X fam.1 C fam.2⟩ := by
  rcases fam with ⟨A, F⟩; rfl

@[simp, grind =] theorem contractOp_fst (X : ι → Ω → ℝ) (C : Set ι) (fam : PartialOutcomeFamily X) :
    (contractOp X C fam).1 = fam.1 \ C := by rcases fam with ⟨A, F⟩; rfl

/-- Contracting over the empty set of indices acts as the identity on potential-outcome families. -/
@[simp, grind =] theorem contractOp_empty (X : ι → Ω → ℝ) : contractOp X ∅ = id := by
  funext ⟨A, F⟩; refine partialOutcomeFamily_ext Set.sdiff_empty fun x₁ ω ↦ ?_
  rw [contractFamily_apply_eq]; congr 1; funext j; simp

/-- Composition of two contraction operators equals contraction over the union of their index
sets: $M_{C_1} \circ M_{C_2} = M_{C_1 \cup C_2}$. -/
theorem contractOp_comp (X : ι → Ω → ℝ) (C₁ C₂ : Set ι) :
    contractOp X C₁ ∘ contractOp X C₂ = contractOp X (C₁ ∪ C₂) := by
  funext ⟨A, F⟩
  have hA : (A \ C₂) \ C₁ = A \ (C₁ ∪ C₂) := by rw [Set.sdiff_sdiff, Set.union_comm]
  refine partialOutcomeFamily_ext hA fun x₁ ω ↦ ?_
  rw [contractFamily_apply_eq, contractFamily_apply_eq, contractFamily_apply_eq]
  congr 1; funext j
  by_cases hj₂ : j.1 ∈ C₂
  · have hunion : j.1 ∈ C₁ ∪ C₂ := Or.inr hj₂; simp [hj₂, hunion]
  · by_cases hj₁ : j.1 ∈ C₁
    · have hunion : j.1 ∈ C₁ ∪ C₂ := Or.inl hj₁; simp [hj₂, hj₁, hunion]
    · have hunion : j.1 ∉ C₁ ∪ C₂ := by simp [hj₁, hj₂]
      simp [hj₂, hj₁, hunion]

/-- Iterated composition of any finite list of contraction operators equals a single contraction
over the union of all listed index sets. -/
theorem contractOp_foldr_comp (X : ι → Ω → ℝ) (Cs : List (Set ι)) :
    (Cs.map (contractOp X)).foldr (· ∘ ·) id = contractOp X (⋃ C ∈ Cs, C) := by
  induction Cs with
  | nil => simp
  | cons C Cs ih =>
    have hunion : (⋃ D ∈ C :: Cs, D) = C ∪ ⋃ D ∈ Cs, D := by ext j; simp
    simp only [List.map_cons, List.foldr_cons, ih, contractOp_comp, hunion]

/-- Composition of a nonempty finite sequence of contraction operators $M_{C_0} \circ \dots \circ
M_{C_m}$ equals $M_{\bigcup_r C_r}$. -/
theorem contractOp_fin_comp (X : ι → Ω → ℝ) {m : ℕ} (C : Fin (m + 1) → Set ι) :
    ((List.finRange (m + 1)).map (fun r ↦ contractOp X (C r))).foldr (· ∘ ·) id =
      contractOp X (⋃ r, C r) := by
  have hmap : (List.finRange (m + 1)).map (fun r ↦ contractOp X (C r)) =
      ((List.finRange (m + 1)).map C).map (contractOp X) := by rw [List.map_map]; rfl
  rw [hmap, contractOp_foldr_comp]; congr 1; ext j; simp

/-- Contraction operators commute under composition. -/
theorem contractOp_comm (X : ι → Ω → ℝ) (C₁ C₂ : Set ι) :
    contractOp X C₁ ∘ contractOp X C₂ = contractOp X C₂ ∘ contractOp X C₁ := by
  rw [contractOp_comp, contractOp_comp, Set.union_comm]

/-- Union-indexed contraction operators satisfy associativity with respect to composition. -/
theorem contractOp_assoc (X : ι → Ω → ℝ) (C₁ C₂ C₃ : Set ι) :
    contractOp X (C₁ ∪ C₂) ∘ contractOp X C₃ =
      contractOp X C₁ ∘ contractOp X (C₂ ∪ C₃) := by
  rw [contractOp_comp, contractOp_comp, Set.union_assoc]

/-- Restriction of an `ObservableCausalSystem X` to a subset of observables `T : Set ι`, forming a
genuine sub-OCS on `fun j : T ↦ X j.1` whose complete potential outcomes contract `ocs.complete`
over `Tᶜ`. -/
noncomputable def ObservableCausalSystem.restrict [MeasurableSpace Ω] [Finite ι]
    {X : ι → Ω → ℝ} [∀ j, Finite (Set.range (X j))] (ocs : ObservableCausalSystem X) (T : Set ι)
    (hX : ∀ j, Measurable (X j)) : ObservableCausalSystem (fun j : T ↦ X j.1) where
  complete i xT := ocs.partialOutcome i.1 T xT
  measurable_complete i xT := measurable_partialOutcome ocs hX i.1 T xT
  obs_consistent ω xT hxT i := by
    have hall : ∀ j : T, X j.1 ω = (xT j : ℝ) :=
      (fullIndicator_eq_one_iff (fun j : T ↦ X j.1) xT ω).mp hxT
    rw [partialOutcome_of_partialIndicator_eq_one ocs i.1
      ((partialIndicator_eq_one_iff X T xT ω).mpr hall), hall i]

@[simp, grind =] theorem restrict_complete [MeasurableSpace Ω] [Finite ι] {X : ι → Ω → ℝ}
    [∀ j, Finite (Set.range (X j))] (ocs : ObservableCausalSystem X) (T : Set ι)
    (hX : ∀ j, Measurable (X j)) (i : T) (xT : FullAssignment (fun j : T ↦ X j.1)) :
    (ocs.restrict T hX).complete i xT = ocs.partialOutcome i.1 T xT := by rfl

/-- Partial contractions computed inside the restricted sub-OCS `ocs.restrict T hX` on any subset
`S ⊆ T` agree with the partial outcomes `ocs.partialOutcome i.1 S` of the ambient OCS. -/
theorem restrict_partialOutcome [MeasurableSpace Ω] [Finite ι] {X : ι → Ω → ℝ}
    [∀ j, Finite (Set.range (X j))] (ocs : ObservableCausalSystem X) {S T : Set ι}
    (hST : S ⊆ T) (hX : ∀ j, Measurable (X j)) (i : T) (xS : PartialAssignment X S) :
    (ocs.restrict T hX).partialOutcome i (Subtype.val ⁻¹' S)
      (fun j ↦ xS ⟨j.1.1, j.2⟩) = ocs.partialOutcome i.1 S xS := by
  funext ω
  rw [partialOutcome_apply_eq_complete, restrict_complete, partialOutcome_apply_eq_complete,
    partialOutcome_apply_eq_complete]
  congr 1; funext k
  by_cases hkT : k ∈ T
  · by_cases hkS : k ∈ S
    · have hmem : (⟨k, hkT⟩ : T) ∈ Subtype.val ⁻¹' S := hkS; simp [hkT, hkS, hmem]
    · have hnot : (⟨k, hkT⟩ : T) ∉ Subtype.val ⁻¹' S := hkS; simp [hkT, hkS, hnot]
  · have hkS : k ∉ S := fun h ↦ hkT (hST h); simp [hkT, hkS]

end Contraction

/-! ### Indicator Partition, Identification, and the Fundamental Problem of Causal Inference -/

section Identification

variable {Ω ι : Type*}

/-- Indicator level set $\mathcal{I}_{\boldsymbol{x}^{\mathcal{S}}} = \{\omega \mid
I_{\boldsymbol{x}^{\mathcal{S}}}(\omega) = 1\}$ where `X` realizes the partial assignment `xS`. -/
def indicatorSet (X : ι → Ω → ℝ) (S : Set ι) (xS : PartialAssignment X S) : Set Ω :=
  {ω | partialIndicator X S xS ω = 1}

theorem indicatorSet_def (X : ι → Ω → ℝ) (S : Set ι) (xS : PartialAssignment X S) :
    indicatorSet X S xS = {ω | partialIndicator X S xS ω = 1} := by rfl

@[simp, grind =] theorem mem_indicatorSet_iff (X : ι → Ω → ℝ) (S : Set ι)
    (xS : PartialAssignment X S) (ω : Ω) :
    ω ∈ indicatorSet X S xS ↔ ∀ j : S, X j.1 ω = (xS j : ℝ) := by simp [indicatorSet]

/-- `ω` belongs to `indicatorSet X S xS` if and only if `xS` equals the realized partial assignment
on `S` at `ω`. -/
theorem mem_indicatorSet_iff_eq_obs (X : ι → Ω → ℝ) (S : Set ι)
    (xS : PartialAssignment X S) (ω : Ω) :
    ω ∈ indicatorSet X S xS ↔ xS = obsPartialAssignment X S ω := by
  rw [indicatorSet, Set.mem_ofPred_eq, partialIndicator_eq_one_iff_eq_obs]

/-- Every outcome `ω` belongs to the indicator level set of its own realized partial assignment. -/
theorem obs_mem_indicatorSet (X : ι → Ω → ℝ) (S : Set ι) (ω : Ω) :
    ω ∈ indicatorSet X S (obsPartialAssignment X S ω) := by simp

/-- Each partial indicator level set decomposes as the union of full indicator level sets over all
complementary assignments on `Sᶜ`. -/
theorem indicatorSet_eq_iUnion_compl (X : ι → Ω → ℝ) (S : Set ι) (xS : PartialAssignment X S) :
    indicatorSet X S xS =
      ⋃ xSc : PartialAssignment X Sᶜ, {ω | fullIndicator X (mergeComplement xS xSc) ω = 1} := by
  ext ω; rw [mem_indicatorSet_iff_eq_obs]
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, fullIndicator_eq_one_iff_eq_obs,
    mergeComplement_eq_obsFullAssignment_iff]
  exact ⟨fun h ↦ ⟨obsPartialAssignment X Sᶜ ω, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩

/-- For finite `ι` and measurable coordinate observables `X j`, `indicatorSet X S xS` is
measurable. -/
theorem measurableSet_indicatorSet [MeasurableSpace Ω] [Finite ι] {X : ι → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (S : Set ι) (xS : PartialAssignment X S) :
    MeasurableSet (indicatorSet X S xS) := by
  have heq : indicatorSet X S xS = ⋂ j : S, {ω | X j.1 ω = (xS j : ℝ)} := by ext ω; simp
  exact heq ▸ MeasurableSet.iInter fun j ↦ measurableSet_eq_fun (hX j.1) measurable_const

/-- Indicator level sets $\mathcal{I}_{\boldsymbol{x}^{\mathcal{S}}}$ cover the entire sample space
`Ω`. -/
theorem iUnion_indicatorSet (X : ι → Ω → ℝ) (S : Set ι) :
    (⋃ xS : PartialAssignment X S, indicatorSet X S xS) = Set.univ := by
  ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨obsPartialAssignment X S ω, obs_mem_indicatorSet X S ω⟩

/-- Indicator level sets associated with distinct partial assignments on `S` are pairwise
disjoint. -/
theorem indicatorSet_inter_eq_empty {X : ι → Ω → ℝ} {S : Set ι}
    {x₁ x₂ : PartialAssignment X S} (hne : x₁ ≠ x₂) :
    indicatorSet X S x₁ ∩ indicatorSet X S x₂ = ∅ := by
  ext ω; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun h₁ h₂ ↦ hne (((mem_indicatorSet_iff_eq_obs X S x₁ ω).mp h₁).trans
    ((mem_indicatorSet_iff_eq_obs X S x₂ ω).mp h₂).symm)

/-- Double-finsum expansion of a partial potential outcome over complementary assignments `xSc` on
`Sᶜ` and full-indicator contractions over `xS'` on `S`. -/
theorem partialOutcome_eq_double_finsum [MeasurableSpace Ω] {X : ι → Ω → ℝ}
    (ocs : ObservableCausalSystem X) (i : ι) (S : Set ι)
    (xS : PartialAssignment X S) (ω : Ω) :
    ocs.partialOutcome i S xS ω =
      ∑ᶠ (xSc : PartialAssignment X Sᶜ), ∑ᶠ (xS' : PartialAssignment X S),
        fullIndicator X (mergeComplement xS' xSc) ω *
          ocs.complete i (mergeComplement xS xSc) ω := by
  rw [partialOutcome_apply_eq_complete, finsum_eq_single _ (obsPartialAssignment X Sᶜ ω)]
  · rw [finsum_eq_single _ (obsPartialAssignment X S ω)]
    · rw [mergeComplement_obsPartialAssignment, fullIndicator_obsFullAssignment, one_mul]
    · intro xS' hxS'
      have hne : mergeComplement xS' (obsPartialAssignment X Sᶜ ω) ≠ obsFullAssignment X ω := by
        rw [Ne, mergeComplement_eq_obsFullAssignment_iff]; rintro ⟨h1, -⟩; exact hxS' h1
      rw [fullIndicator_eq_zero_of_ne_obs X hne, zero_mul]
  · intro xSc hxSc
    have hzero : ∀ xS' : PartialAssignment X S,
        fullIndicator X (mergeComplement xS' xSc) ω *
          ocs.complete i (mergeComplement xS xSc) ω = 0 := fun xS' ↦ by
      have hne : mergeComplement xS' xSc ≠ obsFullAssignment X ω := by
        rw [Ne, mergeComplement_eq_obsFullAssignment_iff]; rintro ⟨-, h2⟩; exact hxSc h2
      rw [fullIndicator_eq_zero_of_ne_obs X hne, zero_mul]
    simp [hzero]

/-- Non-tautological potential-outcome identification: the partial potential outcome of variable
`i` under assignment `xS` is identified at `ω` if all observable causal systems compatible with `X`
assign the same value to `ocs.partialOutcome i S xS ω`. -/
def IsIdentifiedAt [MeasurableSpace Ω] (X : ι → Ω → ℝ) (i : ι) (S : Set ι)
    (xS : PartialAssignment X S) (ω : Ω) : Prop :=
  ∃ v : ℝ, ∀ ocs : ObservableCausalSystem X, ocs.partialOutcome i S xS ω = v

theorem isIdentifiedAt_def [MeasurableSpace Ω] (X : ι → Ω → ℝ) (i : ι) (S : Set ι)
    (xS : PartialAssignment X S) (ω : Ω) :
    IsIdentifiedAt X i S xS ω =
      (∃ v : ℝ, ∀ ocs : ObservableCausalSystem X, ocs.partialOutcome i S xS ω = v) := by rfl

@[simp, grind =] theorem isIdentifiedAt_iff [MeasurableSpace Ω] (X : ι → Ω → ℝ) (i : ι) (S : Set ι)
    (xS : PartialAssignment X S) (ω : Ω) :
    IsIdentifiedAt X i S xS ω ↔
      ∃ v : ℝ, ∀ ocs : ObservableCausalSystem X, ocs.partialOutcome i S xS ω = v := by rfl

/-- Identified subset $\mathcal{X}^i_{\boldsymbol{x}^{\mathcal{S}}}$ of sample points at which the
partial potential outcome for `(i, S, xS)` is uniquely determined across all compatible observable
causal systems. -/
def identifiedSet [MeasurableSpace Ω] (X : ι → Ω → ℝ) (i : ι) (S : Set ι)
    (xS : PartialAssignment X S) : Set Ω := {ω | IsIdentifiedAt X i S xS ω}

theorem identifiedSet_def [MeasurableSpace Ω] (X : ι → Ω → ℝ) (i : ι) (S : Set ι)
    (xS : PartialAssignment X S) :
    identifiedSet X i S xS = {ω | IsIdentifiedAt X i S xS ω} := by rfl

@[simp, grind =] theorem mem_identifiedSet_iff [MeasurableSpace Ω] (X : ι → Ω → ℝ) (i : ι)
    (S : Set ι) (xS : PartialAssignment X S) (ω : Ω) :
    ω ∈ identifiedSet X i S xS ↔ IsIdentifiedAt X i S xS ω := by rfl

/-- Characterization of the identified locus: for finitely many measurable observables `X`, the
set of sample points where the partial potential outcome for `(i, S, xS)` is identified equals
`indicatorSet X S xS`. -/
theorem identifiedSet_eq_indicatorSet [MeasurableSpace Ω] [Finite ι] {X : ι → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (i : ι) (S : Set ι) (xS : PartialAssignment X S) :
    identifiedSet X i S xS = indicatorSet X S xS := by
  ext ω
  rw [mem_identifiedSet_iff, isIdentifiedAt_iff, indicatorSet_def, Set.mem_ofPred_eq]
  refine ⟨?_, fun hind ↦ ⟨X i ω, fun ocs ↦ partialOutcome_of_partialIndicator_eq_one ocs i hind⟩⟩
  rintro ⟨v, hv⟩
  by_contra hne
  have h0 := ocsConst_partialOutcome_of_ne_one X hX 0 i hne
  have h1 := ocsConst_partialOutcome_of_ne_one X hX 1 i hne
  exact zero_ne_one (((hv (ocsConst X hX 0)).symm.trans h0).symm.trans
    ((hv (ocsConst X hX 1)).symm.trans h1))

/-- Generalized fundamental problem of causal inference: for any two distinct partial assignments
`x₁ ≠ x₂` on `S`, the sets of sample points at which their corresponding potential outcomes for
`X i` are identified have empty intersection. -/
theorem identifiedSet_inter_eq_empty [MeasurableSpace Ω] [Finite ι] {X : ι → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (i : ι) {S : Set ι} {x₁ x₂ : PartialAssignment X S}
    (hne : x₁ ≠ x₂) :
    identifiedSet X i S x₁ ∩ identifiedSet X i S x₂ = ∅ := by
  rw [identifiedSet_eq_indicatorSet hX i S x₁, identifiedSet_eq_indicatorSet hX i S x₂]
  exact indicatorSet_inter_eq_empty hne

end Identification

end Papers.arxiv_1907_01672
