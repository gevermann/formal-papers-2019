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

public import Papers.arxiv_1907_01672.TwoVariables
public import Papers.arxiv_1907_01672.ObservableCausalSystem

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Causal Inference on Three Variables over Probability Spaces

This module formalizes three-variable causal models on probability spaces from Section 4 and the
Section 5.3 bridge of Irineo Cabreros and John D. Storey, *"Causal models on probability spaces"*
(`arXiv:1907.01672v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_01672.jointEventIndicator`, `Papers.arxiv_1907_01672.contractOverZ`,
  `Papers.arxiv_1907_01672.contractOverX`, `Papers.arxiv_1907_01672.contractBothXZ`,
  `Papers.arxiv_1907_01672.contractBinaryZ`, `Papers.arxiv_1907_01672.contractBinaryX`,
  `Papers.arxiv_1907_01672.contractBinaryXZ`: joint indicators, finite-discrete and binary
  potential-outcome contractions, and contraction consistency identities.
* `Papers.arxiv_1907_01672.IsBinaryJointlyCausal`, `Papers.arxiv_1907_01672.IsJointlyCausal`,
  `Papers.arxiv_1907_01672.IsJointlyCausalOCS`: binary, finite-discrete, and multi-variable
  observable causal system (OCS) joint causality, together with bridges to `IsSetCausal` and
  singleton binary `IsCausal` (`isSetCausal_singleton_iff_isCausal`).
* `Papers.arxiv_1907_01672.JointRandomization`,
  `Papers.arxiv_1907_01672.BinaryJointRandomization`,
  `Papers.arxiv_1907_01672.JointRandomization.ofIndependent`,
  `Papers.arxiv_1907_01672.JointRandomization.condProbLaw_randY_eq_probLaw`: joint
  experimental randomization on `(Ω × Ω_R, P × P_R)`, independent and correlated witnesses, and
  conditional law recovery of doubly indexed potential outcomes.
* `Papers.arxiv_1907_01672.covariatePrefix`, `Papers.arxiv_1907_01672.covariateProductRange`,
  `Papers.arxiv_1907_01672.matchedStrata`, `Papers.arxiv_1907_01672.matchedRegion`,
  `Papers.arxiv_1907_01672.matchedRegion_succ_subset`,
  `Papers.arxiv_1907_01672.literalMatchedStrata`,
  `Papers.arxiv_1907_01672.literalMatchedRegion`: exact paired matching strata and nested
  matched regions as additional covariates are included.

## Source correspondence

* Section 4.2 (, Equation ):
  `jointEventIndicator`, `contractOverZ`, `contractOverX`, `contractBothXZ`,
  `sum_contractOverZ_eq_contractBothXZ`, `sum_contractOverX_eq_contractBothXZ`, `contractBinaryZ`,
  `contractBinaryX`, `contractBinaryXZ`, `switchedOutcome_contractBinaryZ_eq_contractBinaryXZ`.
* Section 4.3 (, Definition 4 ) and
  Section 5.3: `IsBinaryJointlyCausal`, `IsJointlyCausal`,
  `IsJointlyCausalOCS`, `IsJointlyCausalOCS.isSetCausal`, `isJointlyCausalOCS_singleton_iff`,
  `isSetCausal_singleton_iff_isCausal`.
* Section 4.4 (, Definition 5 ,
  Theorem 2 ): `JointRandomization`, `BinaryJointRandomization`,
  `JointRandomization.ofIndependent`, `not_indepFun_nonIndepJointRandomization`,
  `JointRandomization.condProbLaw_randY_eq_probLaw`,
  `JointRandomization.condProbLaw_randY_real_singleton`.
* Section 4.5 (exact paired matching, Equation , Theorem 3
  ): `covariatePrefix`, `covariateProductRange`, `matchedStrata`,
  `mem_matchedStrata_iff_real_lt`, `matchedRegion`, `notMem_matchedStrata_succ`,
  `measure_inter_covariatePrefix_eq_finsum`, `matchedRegion_succ_subset`,
  `matchedRegion_antitone`, `measure_matchedRegion_succ_le`, `measureReal_matchedRegion_succ_le`,
  `literalMatchedStrata`, `literalMatchedRegion`,
  `literalMatchedRegion_succ_subset_of_prob_one_lt_one`.

## Formalization Notes

* Section 4.5 (`exact paired matching`): the display defining `\mathcal{Z}_{1:k}` writes `< 1` on
  the joint probability `P(X^{-1}(1) \cap \boldsymbol{Z}_{1:k}^{-1}(\boldsymbol{z}_{1:k}))`
  rather than `< P(\boldsymbol{Z}_{1:k}^{-1}(\boldsymbol{z}_{1:k}))`. The accompanying prose
  requires both `X = 1` and `X = 0` to occur with positive probability on the stratum, which is
  the condition used in the proof that the matched regions form nested subsets. We formalize the
  intended condition in `matchedStrata` and `matchedRegion`, prove its equivalence with the
  stratum upper bound `P.real (X ⁻¹' {1} ∩ covariatePrefix Z k ⁻¹' {z}) <`
  `P.real (covariatePrefix Z k ⁻¹' {z})` in `mem_matchedStrata_iff_real_lt`, and also formalize the
  literal inequality in `literalMatchedStrata` and `literalMatchedRegion` together with
  `literalMatchedRegion_succ_subset_of_prob_one_lt_one` under `P.real (X ⁻¹' {1}) < 1`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_1907_01672

/-! ### Section 4.2: Three-Variable Contraction and Consistency -/

section Contraction

variable {Ω : Type*}

/-- The joint event indicator `I_{(X, Z) = (x, z)}` taking value `1` when `X ω = x` and
`Z ω = z`, and `0` otherwise. -/
noncomputable def jointEventIndicator (X Z : Ω → ℝ) (x z : ℝ) : Ω → ℝ :=
  eventIndicator (fun ω ↦ (X ω, Z ω)) (x, z)

/-- Unfolding identity for `jointEventIndicator`. -/
theorem jointEventIndicator_def (X Z : Ω → ℝ) (x z : ℝ) :
    jointEventIndicator X Z x z = eventIndicator (fun ω ↦ (X ω, Z ω)) (x, z) :=
  rfl

/-- Factorizes the joint event indicator `I_{(X, Z) = (x, z)}` as the pointwise product
`I_{X = x} * I_{Z = z}`. -/
@[simp, grind =]
theorem jointEventIndicator_eq_mul (X Z : Ω → ℝ) (x z : ℝ) (ω : Ω) :
    jointEventIndicator X Z x z ω = eventIndicator X x ω * eventIndicator Z z ω := by
  by_cases hx : X ω = x <;> by_cases hz : Z ω = z
  · have hxz : (X ω, Z ω) = (x, z) := Prod.ext hx hz
    rw [jointEventIndicator_def, eventIndicator_of_eq (X := fun ω ↦ (X ω, Z ω)) hxz,
      eventIndicator_of_eq hx, eventIndicator_of_eq hz, mul_one]
  · have hxz : (X ω, Z ω) ≠ (x, z) := fun h ↦ hz (congrArg Prod.snd h)
    rw [jointEventIndicator_def, eventIndicator_of_ne (X := fun ω ↦ (X ω, Z ω)) hxz,
      eventIndicator_of_ne hz, mul_zero]
  · have hxz : (X ω, Z ω) ≠ (x, z) := fun h ↦ hx (congrArg Prod.fst h)
    rw [jointEventIndicator_def, eventIndicator_of_ne (X := fun ω ↦ (X ω, Z ω)) hxz,
      eventIndicator_of_ne hx, zero_mul]
  · have hxz : (X ω, Z ω) ≠ (x, z) := fun h ↦ hx (congrArg Prod.fst h)
    rw [jointEventIndicator_def, eventIndicator_of_ne (X := fun ω ↦ (X ω, Z ω)) hxz,
      eventIndicator_of_ne hx, zero_mul]

/-- Measurability of `jointEventIndicator X Z x z` from measurability of `X` and `Z`. -/
theorem measurable_jointEventIndicator [MeasurableSpace Ω] {X Z : Ω → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (x z : ℝ) :
    Measurable (jointEventIndicator X Z x z) := by
  rw [jointEventIndicator_def]
  exact measurable_eventIndicator (hX.prodMk hZ) (x, z)

/-- Contracts double-subscripted potential outcomes `Y (x, z)` over the `z` range of `Z` to
obtain the single-subscripted potential outcome `Y_{X = x}`. -/
noncomputable def contractOverZ (Z : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) (x : ℝ) (ω : Ω) : ℝ :=
  ∑ᶠ (z : Set.range Z), eventIndicator Z (z : ℝ) ω * Y (x, (z : ℝ)) ω

/-- Unfolding identity for `contractOverZ`. -/
theorem contractOverZ_def (Z : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) (x : ℝ) (ω : Ω) :
    contractOverZ Z Y x ω =
      ∑ᶠ (z : Set.range Z), eventIndicator Z (z : ℝ) ω * Y (x, (z : ℝ)) ω :=
  rfl

/-- Contracts double-subscripted potential outcomes `Y (x, z)` over the `x` range of `X` to
obtain the single-subscripted potential outcome `Y_{Z = z}`. -/
noncomputable def contractOverX (X : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) (z : ℝ) (ω : Ω) : ℝ :=
  ∑ᶠ (x : Set.range X), eventIndicator X (x : ℝ) ω * Y ((x : ℝ), z) ω

/-- Unfolding identity for `contractOverX`. -/
theorem contractOverX_def (X : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) (z : ℝ) (ω : Ω) :
    contractOverX X Y z ω =
      ∑ᶠ (x : Set.range X), eventIndicator X (x : ℝ) ω * Y ((x : ℝ), z) ω :=
  rfl

/-- Doubly contracts potential outcomes `Y (x, z)` over both `X` and `Z` using the joint indicator
`jointEventIndicator X Z`. -/
noncomputable def contractBothXZ (X Z : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ᶠ (x : Set.range X), ∑ᶠ (z : Set.range Z),
    jointEventIndicator X Z (x : ℝ) (z : ℝ) ω * Y ((x : ℝ), (z : ℝ)) ω

/-- Unfolding identity for `contractBothXZ`. -/
theorem contractBothXZ_def (X Z : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) (ω : Ω) :
    contractBothXZ X Z Y ω =
      ∑ᶠ (x : Set.range X), ∑ᶠ (z : Set.range Z),
        jointEventIndicator X Z (x : ℝ) (z : ℝ) ω * Y ((x : ℝ), (z : ℝ)) ω :=
  rfl

/-- Pointwise evaluation of `contractOverZ Z Y x ω` selects the realized value `Y (x, Z ω) ω`. -/
theorem contractOverZ_apply_eq (Z : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) (x : ℝ) (ω : Ω) :
    contractOverZ Z Y x ω = Y (x, Z ω) ω := by
  rw [contractOverZ_def, finsum_eq_single _ (⟨Z ω, ω, rfl⟩ : Set.range Z)]
  · rw [eventIndicator_of_eq rfl, one_mul]
  · intro z hz
    have hne : Z ω ≠ (z : ℝ) := fun h ↦ hz (Subtype.ext h.symm)
    rw [eventIndicator_of_ne hne, zero_mul]

/-- Pointwise evaluation of `contractOverX X Y z ω` selects the realized value `Y (X ω, z) ω`. -/
theorem contractOverX_apply_eq (X : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) (z : ℝ) (ω : Ω) :
    contractOverX X Y z ω = Y (X ω, z) ω := by
  rw [contractOverX_def, finsum_eq_single _ (⟨X ω, ω, rfl⟩ : Set.range X)]
  · rw [eventIndicator_of_eq rfl, one_mul]
  · intro x hx
    have hne : X ω ≠ (x : ℝ) := fun h ↦ hx (Subtype.ext h.symm)
    rw [eventIndicator_of_ne hne, zero_mul]

/-- Pointwise evaluation of `contractBothXZ X Z Y ω` selects the doubly realized outcome
`Y (X ω, Z ω) ω`. -/
theorem contractBothXZ_apply_eq (X Z : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) (ω : Ω) :
    contractBothXZ X Z Y ω = Y (X ω, Z ω) ω := by
  rw [contractBothXZ_def, finsum_eq_single _ (⟨X ω, ω, rfl⟩ : Set.range X)]
  · rw [finsum_eq_single _ (⟨Z ω, ω, rfl⟩ : Set.range Z)]
    · rw [jointEventIndicator_eq_mul, eventIndicator_of_eq rfl, eventIndicator_of_eq rfl,
        one_mul, one_mul]
    · intro z hz
      have hne : Z ω ≠ (z : ℝ) := fun h ↦ hz (Subtype.ext h.symm)
      rw [jointEventIndicator_eq_mul, eventIndicator_of_ne hne, mul_zero, zero_mul]
  · intro x hx
    have hne : X ω ≠ (x : ℝ) := fun h ↦ hx (Subtype.ext h.symm)
    have hzero : ∀ z : Set.range Z,
        jointEventIndicator X Z (x : ℝ) (z : ℝ) ω * Y ((x : ℝ), (z : ℝ)) ω = 0 := fun z ↦ by
      rw [jointEventIndicator_eq_mul, eventIndicator_of_ne hne, zero_mul, zero_mul]
    simp only [hzero, finsum_zero]

/-- Measurability of `contractOverZ Z Y x` when `Z` is finite-range and measurable and each fiber
`Y (x, z)` for `z ∈ Set.range Z` is measurable. -/
theorem measurable_contractOverZ [MeasurableSpace Ω] {Z : Ω → ℝ} [Finite (Set.range Z)]
    {Y : ℝ × ℝ → Ω → ℝ} {x : ℝ} (hZ : Measurable Z)
    (hY : ∀ z ∈ Set.range Z, Measurable (Y (x, z))) :
    Measurable (contractOverZ Z Y x) := by
  classical
  let _ : Fintype (Set.range Z) := Fintype.ofFinite (Set.range Z)
  have heq : contractOverZ Z Y x =
      fun ω ↦ ∑ z : Set.range Z, eventIndicator Z (z : ℝ) ω * Y (x, (z : ℝ)) ω := by
    funext ω
    rw [contractOverZ_def, finsum_eq_sum_of_fintype]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun z _ ↦
    (measurable_eventIndicator hZ (z : ℝ)).mul (hY (z : ℝ) z.2)

/-- Measurability of `contractOverX X Y z` when `X` is finite-range and measurable and each fiber
`Y (x, z)` for `x ∈ Set.range X` is measurable. -/
theorem measurable_contractOverX [MeasurableSpace Ω] {X : Ω → ℝ} [Finite (Set.range X)]
    {Y : ℝ × ℝ → Ω → ℝ} {z : ℝ} (hX : Measurable X)
    (hY : ∀ x ∈ Set.range X, Measurable (Y (x, z))) :
    Measurable (contractOverX X Y z) := by
  classical
  let _ : Fintype (Set.range X) := Fintype.ofFinite (Set.range X)
  have heq : contractOverX X Y z =
      fun ω ↦ ∑ x : Set.range X, eventIndicator X (x : ℝ) ω * Y ((x : ℝ), z) ω := by
    funext ω
    rw [contractOverX_def, finsum_eq_sum_of_fintype]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun x _ ↦
    (measurable_eventIndicator hX (x : ℝ)).mul (hY (x : ℝ) x.2)

/-- Measurability of `contractBothXZ X Z Y` when `X` and `Z` are finite-range measurable
observables and `Y (x, z)` is measurable for all `(x, z) ∈ Set.range X ×ˢ Set.range Z`. -/
theorem measurable_contractBothXZ [MeasurableSpace Ω] {X Z : Ω → ℝ}
    [Finite (Set.range X)] [Finite (Set.range Z)] {Y : ℝ × ℝ → Ω → ℝ}
    (hX : Measurable X) (hZ : Measurable Z)
    (hY : ∀ x ∈ Set.range X, ∀ z ∈ Set.range Z, Measurable (Y (x, z))) :
    Measurable (contractBothXZ X Z Y) := by
  classical
  let _ : Fintype (Set.range X) := Fintype.ofFinite (Set.range X)
  let _ : Fintype (Set.range Z) := Fintype.ofFinite (Set.range Z)
  have heq : contractBothXZ X Z Y =
      fun ω ↦ ∑ x : Set.range X, ∑ z : Set.range Z,
        jointEventIndicator X Z (x : ℝ) (z : ℝ) ω * Y ((x : ℝ), (z : ℝ)) ω := by
    funext ω
    rw [contractBothXZ_def]
    simp_rw [finsum_eq_sum_of_fintype]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun x _ ↦ Finset.measurable_sum Finset.univ fun z _ ↦ ?_
  exact (measurable_jointEventIndicator hX hZ (x : ℝ) (z : ℝ)).mul (hY (x : ℝ) x.2 (z : ℝ) z.2)

/-- Three-variable contraction consistency over `X`: contracting `contractOverZ Z Y x` over `X`
recovers `contractBothXZ X Z Y`. -/
theorem sum_contractOverZ_eq_contractBothXZ (X Z : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) (ω : Ω) :
    (∑ᶠ (x : Set.range X), eventIndicator X (x : ℝ) ω * contractOverZ Z Y (x : ℝ) ω) =
      contractBothXZ X Z Y ω := by
  rw [finsum_eq_single _ (⟨X ω, ω, rfl⟩ : Set.range X)]
  · rw [eventIndicator_of_eq rfl, one_mul, contractOverZ_apply_eq, contractBothXZ_apply_eq]
  · intro x hx
    have hne : X ω ≠ (x : ℝ) := fun h ↦ hx (Subtype.ext h.symm)
    rw [eventIndicator_of_ne hne, zero_mul]

/-- Three-variable contraction consistency over `Z`: contracting `contractOverX X Y z` over `Z`
recovers `contractBothXZ X Z Y`. -/
theorem sum_contractOverX_eq_contractBothXZ (X Z : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) (ω : Ω) :
    (∑ᶠ (z : Set.range Z), eventIndicator Z (z : ℝ) ω * contractOverX X Y (z : ℝ) ω) =
      contractBothXZ X Z Y ω := by
  rw [finsum_eq_single _ (⟨Z ω, ω, rfl⟩ : Set.range Z)]
  · rw [eventIndicator_of_eq rfl, one_mul, contractOverX_apply_eq, contractBothXZ_apply_eq]
  · intro z hz
    have hne : Z ω ≠ (z : ℝ) := fun h ↦ hz (Subtype.ext h.symm)
    rw [eventIndicator_of_ne hne, zero_mul]

/-- Binary specialization of contraction over `Z`, summing over `z ∈ {0, 1}`. -/
noncomputable def contractBinaryZ (Z : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) (x : ℝ) (ω : Ω) : ℝ :=
  eventIndicator Z 0 ω * Y (x, 0) ω + eventIndicator Z 1 ω * Y (x, 1) ω

/-- Unfolding identity for `contractBinaryZ`. -/
theorem contractBinaryZ_def (Z : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) (x : ℝ) (ω : Ω) :
    contractBinaryZ Z Y x ω =
      eventIndicator Z 0 ω * Y (x, 0) ω + eventIndicator Z 1 ω * Y (x, 1) ω :=
  rfl

/-- Pointwise evaluation of `contractBinaryZ`. -/
@[simp, grind =]
theorem contractBinaryZ_apply (Z : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) (x : ℝ) (ω : Ω) :
    contractBinaryZ Z Y x ω =
      eventIndicator Z 0 ω * Y (x, 0) ω + eventIndicator Z 1 ω * Y (x, 1) ω :=
  rfl

/-- Binary specialization of contraction over `X`, summing over `x ∈ {0, 1}`. -/
noncomputable def contractBinaryX (X : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) (z : ℝ) (ω : Ω) : ℝ :=
  eventIndicator X 0 ω * Y (0, z) ω + eventIndicator X 1 ω * Y (1, z) ω

/-- Unfolding identity for `contractBinaryX`. -/
theorem contractBinaryX_def (X : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) (z : ℝ) (ω : Ω) :
    contractBinaryX X Y z ω =
      eventIndicator X 0 ω * Y (0, z) ω + eventIndicator X 1 ω * Y (1, z) ω :=
  rfl

/-- Pointwise evaluation of `contractBinaryX`. -/
@[simp, grind =]
theorem contractBinaryX_apply (X : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) (z : ℝ) (ω : Ω) :
    contractBinaryX X Y z ω =
      eventIndicator X 0 ω * Y (0, z) ω + eventIndicator X 1 ω * Y (1, z) ω :=
  rfl

/-- Binary specialization of joint contraction over `(X, Z)`, summing over `{0, 1} × {0, 1}`. -/
noncomputable def contractBinaryXZ (X Z : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  (jointEventIndicator X Z 0 0 ω * Y (0, 0) ω +
      jointEventIndicator X Z 0 1 ω * Y (0, 1) ω) +
    (jointEventIndicator X Z 1 0 ω * Y (1, 0) ω +
      jointEventIndicator X Z 1 1 ω * Y (1, 1) ω)

/-- Unfolding identity for `contractBinaryXZ`. -/
theorem contractBinaryXZ_def (X Z : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) (ω : Ω) :
    contractBinaryXZ X Z Y ω =
      (jointEventIndicator X Z 0 0 ω * Y (0, 0) ω +
          jointEventIndicator X Z 0 1 ω * Y (0, 1) ω) +
        (jointEventIndicator X Z 1 0 ω * Y (1, 0) ω +
          jointEventIndicator X Z 1 1 ω * Y (1, 1) ω) :=
  rfl

/-- Pointwise evaluation of `contractBinaryXZ`. -/
@[simp, grind =]
theorem contractBinaryXZ_apply (X Z : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) (ω : Ω) :
    contractBinaryXZ X Z Y ω =
      (jointEventIndicator X Z 0 0 ω * Y (0, 0) ω +
          jointEventIndicator X Z 0 1 ω * Y (0, 1) ω) +
        (jointEventIndicator X Z 1 0 ω * Y (1, 0) ω +
          jointEventIndicator X Z 1 1 ω * Y (1, 1) ω) :=
  rfl

/-- Measurability of `contractBinaryZ Z Y x`. -/
theorem measurable_contractBinaryZ [MeasurableSpace Ω] {Z : Ω → ℝ} {Y : ℝ × ℝ → Ω → ℝ} {x : ℝ}
    (hZ : Measurable Z) (hY0 : Measurable (Y (x, 0))) (hY1 : Measurable (Y (x, 1))) :
    Measurable (contractBinaryZ Z Y x) :=
  ((measurable_eventIndicator hZ 0).mul hY0).add ((measurable_eventIndicator hZ 1).mul hY1)

/-- Measurability of `contractBinaryX X Y z`. -/
theorem measurable_contractBinaryX [MeasurableSpace Ω] {X : Ω → ℝ} {Y : ℝ × ℝ → Ω → ℝ} {z : ℝ}
    (hX : Measurable X) (hY0 : Measurable (Y (0, z))) (hY1 : Measurable (Y (1, z))) :
    Measurable (contractBinaryX X Y z) :=
  ((measurable_eventIndicator hX 0).mul hY0).add ((measurable_eventIndicator hX 1).mul hY1)

/-- Measurability of `contractBinaryXZ X Z Y`. -/
theorem measurable_contractBinaryXZ [MeasurableSpace Ω] {X Z : Ω → ℝ} {Y : ℝ × ℝ → Ω → ℝ}
    (hX : Measurable X) (hZ : Measurable Z)
    (hY00 : Measurable (Y (0, 0))) (hY01 : Measurable (Y (0, 1)))
    (hY10 : Measurable (Y (1, 0))) (hY11 : Measurable (Y (1, 1))) :
    Measurable (contractBinaryXZ X Z Y) :=
  (((measurable_jointEventIndicator hX hZ 0 0).mul hY00).add
      ((measurable_jointEventIndicator hX hZ 0 1).mul hY01)).add
    (((measurable_jointEventIndicator hX hZ 1 0).mul hY10).add
      ((measurable_jointEventIndicator hX hZ 1 1).mul hY11))

/-- For a binary variable `Z`, `contractBinaryZ` agrees pointwise with `contractOverZ`. -/
theorem contractBinaryZ_eq_contractOverZ {Z : Ω → ℝ} (hZ : IsBinaryRV Z)
    (Y : ℝ × ℝ → Ω → ℝ) (x : ℝ) (ω : Ω) :
    contractBinaryZ Z Y x ω = contractOverZ Z Y x ω := by
  rw [contractBinaryZ_apply, contractOverZ_apply_eq]
  rcases hZ ω with h0 | h1
  · have hne : Z ω ≠ 1 := by linarith
    rw [eventIndicator_of_eq h0, eventIndicator_of_ne hne, one_mul, zero_mul, add_zero, h0]
  · have hne : Z ω ≠ 0 := by linarith
    rw [eventIndicator_of_ne hne, eventIndicator_of_eq h1, zero_mul, one_mul, zero_add, h1]

/-- For a binary variable `X`, `contractBinaryX` agrees pointwise with `contractOverX`. -/
theorem contractBinaryX_eq_contractOverX {X : Ω → ℝ} (hX : IsBinaryRV X)
    (Y : ℝ × ℝ → Ω → ℝ) (z : ℝ) (ω : Ω) :
    contractBinaryX X Y z ω = contractOverX X Y z ω := by
  rw [contractBinaryX_apply, contractOverX_apply_eq]
  rcases hX ω with h0 | h1
  · have hne : X ω ≠ 1 := by linarith
    rw [eventIndicator_of_eq h0, eventIndicator_of_ne hne, one_mul, zero_mul, add_zero, h0]
  · have hne : X ω ≠ 0 := by linarith
    rw [eventIndicator_of_ne hne, eventIndicator_of_eq h1, zero_mul, one_mul, zero_add, h1]

/-- For binary variables `X` and `Z`, `contractBinaryXZ` agrees pointwise with
`contractBothXZ`. -/
theorem contractBinaryXZ_eq_contractBothXZ {X Z : Ω → ℝ} (hX : IsBinaryRV X) (hZ : IsBinaryRV Z)
    (Y : ℝ × ℝ → Ω → ℝ) (ω : Ω) :
    contractBinaryXZ X Z Y ω = contractBothXZ X Z Y ω := by
  rw [contractBinaryXZ_apply, contractBothXZ_apply_eq]
  simp only [jointEventIndicator_eq_mul]
  rcases hX ω with hx0 | hx1 <;> rcases hZ ω with hz0 | hz1
  · simp [hx0, hz0]
  · simp [hx0, hz1]
  · simp [hx1, hz0]
  · simp [hx1, hz1]

/-- Binary three-variable contraction identity: switching the single-subscripted potential outcomes
`contractBinaryZ Z Y 0` and `contractBinaryZ Z Y 1` along `X` recovers `contractBinaryXZ X Z Y`. -/
theorem switchedOutcome_contractBinaryZ_eq_contractBinaryXZ (X Z : Ω → ℝ)
    (Y : ℝ × ℝ → Ω → ℝ) (ω : Ω) :
    switchedOutcome X (contractBinaryZ Z Y 0) (contractBinaryZ Z Y 1) ω =
      contractBinaryXZ X Z Y ω := by
  rw [switchedOutcome_apply, contractBinaryZ_apply, contractBinaryZ_apply, contractBinaryXZ_apply]
  simp only [jointEventIndicator_eq_mul]
  ring

end Contraction

/-! ### Sections 4.3 & 5.3: Joint Causality and Bridges to Observable Causal Systems -/

section JointCausality

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Binary joint causality: binary treatments `X` and `Z` are jointly causal for `Y` with respect
to `P` if `Z` is causal for `Y_{X = x}` for some `x ∈ {0, 1}` and `X` is causal for `Y_{Z = z}`
for some `z ∈ {0, 1}`. -/
def IsBinaryJointlyCausal (P : Measure Ω) (Y : ℝ × ℝ → Ω → ℝ) : Prop :=
  (∃ x ∈ ({0, 1} : Set ℝ), IsCausal P (Y (x, 0)) (Y (x, 1))) ∧
    (∃ z ∈ ({0, 1} : Set ℝ), IsCausal P (Y (0, z)) (Y (1, z)))

/-- Unfolding identity for `IsBinaryJointlyCausal`. -/
theorem isBinaryJointlyCausal_def (P : Measure Ω) (Y : ℝ × ℝ → Ω → ℝ) :
    IsBinaryJointlyCausal P Y =
      ((∃ x ∈ ({0, 1} : Set ℝ), IsCausal P (Y (x, 0)) (Y (x, 1))) ∧
        (∃ z ∈ ({0, 1} : Set ℝ), IsCausal P (Y (0, z)) (Y (1, z)))) :=
  rfl

/-- Logical equivalence unfolding `IsBinaryJointlyCausal`. -/
@[simp, grind =]
theorem isBinaryJointlyCausal_iff {P : Measure Ω} {Y : ℝ × ℝ → Ω → ℝ} :
    IsBinaryJointlyCausal P Y ↔
      (∃ x ∈ ({0, 1} : Set ℝ), IsCausal P (Y (x, 0)) (Y (x, 1))) ∧
        (∃ z ∈ ({0, 1} : Set ℝ), IsCausal P (Y (0, z)) (Y (1, z))) :=
  Iff.rfl

/-- Symmetry of binary joint causality under swapping the two treatment coordinates. -/
theorem IsBinaryJointlyCausal.swap {P : Measure Ω} {Y : ℝ × ℝ → Ω → ℝ}
    (h : IsBinaryJointlyCausal P Y) :
    IsBinaryJointlyCausal P (fun p ↦ Y (p.2, p.1)) :=
  ⟨h.2, h.1⟩

/-- Finite-discrete joint causality of `(X, Z)` for `Y`: for some realized value `x` of `X`,
changing `Z` between two values in `Set.range Z` is causal for `Y_{X = x}`, and symmetrically for
some realized value `z` of `Z`, changing `X` between two values in `Set.range X` is causal for
`Y_{Z = z}`. -/
def IsJointlyCausal (P : Measure Ω) (X Z : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) : Prop :=
  (∃ x ∈ Set.range X, ∃ z₁ ∈ Set.range Z, ∃ z₂ ∈ Set.range Z,
      IsCausal P (Y (x, z₁)) (Y (x, z₂))) ∧
    (∃ z ∈ Set.range Z, ∃ x₁ ∈ Set.range X, ∃ x₂ ∈ Set.range X,
      IsCausal P (Y (x₁, z)) (Y (x₂, z)))

/-- Unfolding identity for `IsJointlyCausal`. -/
theorem isJointlyCausal_def (P : Measure Ω) (X Z : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ) :
    IsJointlyCausal P X Z Y =
      ((∃ x ∈ Set.range X, ∃ z₁ ∈ Set.range Z, ∃ z₂ ∈ Set.range Z,
          IsCausal P (Y (x, z₁)) (Y (x, z₂))) ∧
        (∃ z ∈ Set.range Z, ∃ x₁ ∈ Set.range X, ∃ x₂ ∈ Set.range X,
          IsCausal P (Y (x₁, z)) (Y (x₂, z)))) :=
  rfl

/-- Logical equivalence unfolding `IsJointlyCausal`. -/
@[simp, grind =]
theorem isJointlyCausal_iff {P : Measure Ω} {X Z : Ω → ℝ} {Y : ℝ × ℝ → Ω → ℝ} :
    IsJointlyCausal P X Z Y ↔
      (∃ x ∈ Set.range X, ∃ z₁ ∈ Set.range Z, ∃ z₂ ∈ Set.range Z,
          IsCausal P (Y (x, z₁)) (Y (x, z₂))) ∧
        (∃ z ∈ Set.range Z, ∃ x₁ ∈ Set.range X, ∃ x₂ ∈ Set.range X,
          IsCausal P (Y (x₁, z)) (Y (x₂, z))) :=
  Iff.rfl

/-- When both `X` and `Z` attain all of `{0, 1}`, general `IsJointlyCausal P X Z Y` coincides with
`IsBinaryJointlyCausal P Y`. -/
theorem isJointlyCausal_iff_isBinaryJointlyCausal {P : Measure Ω} {X Z : Ω → ℝ}
    {Y : ℝ × ℝ → Ω → ℝ} (hX : Set.range X = ({0, 1} : Set ℝ))
    (hZ : Set.range Z = ({0, 1} : Set ℝ)) :
    IsJointlyCausal P X Z Y ↔ IsBinaryJointlyCausal P Y := by
  rw [isJointlyCausal_iff, isBinaryJointlyCausal_iff, hX, hZ]
  constructor
  · rintro ⟨⟨x, hx, z₁, hz₁, z₂, hz₂, hcZ⟩, ⟨z, hz, x₁, hx₁, x₂, hx₂, hcX⟩⟩
    refine ⟨⟨x, hx, ?_⟩, ⟨z, hz, ?_⟩⟩
    · rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl
      · exact False.elim (not_isCausal_self P _ hcZ)
      · exact hcZ
      · exact hcZ.symm
      · exact False.elim (not_isCausal_self P _ hcZ)
    · rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
      · exact False.elim (not_isCausal_self P _ hcX)
      · exact hcX
      · exact hcX.symm
      · exact False.elim (not_isCausal_self P _ hcX)
  · rintro ⟨⟨x, hx, hcZ⟩, ⟨z, hz, hcX⟩⟩
    exact ⟨⟨x, hx, 0, Set.mem_insert 0 _, 1, Set.mem_insert_of_mem 0 rfl, hcZ⟩,
      ⟨z, hz, 0, Set.mem_insert 0 _, 1, Set.mem_insert_of_mem 0 rfl, hcX⟩⟩

/-- Multi-variable (`k`-variable) joint causality in an observable causal system: for every
variable `s ∈ S`, holding all coordinates `t ≠ s` in `S` fixed at some partial values, varying
the coordinate `s` yields causal partial potential outcomes for `X i`. -/
def IsJointlyCausalOCS (P : Measure Ω) {X : ι → Ω → ℝ}
    (ocs : ObservableCausalSystem X) (S : Set ι) (i : ι) : Prop :=
  ∀ s ∈ S, ∃ x₁ x₂ : PartialAssignment X S,
    (∀ t : S, t.1 ≠ s → x₁ t = x₂ t) ∧
      IsCausal P (ocs.partialOutcome i S x₁) (ocs.partialOutcome i S x₂)

/-- Unfolding identity for `IsJointlyCausalOCS`. -/
theorem isJointlyCausalOCS_def (P : Measure Ω) {X : ι → Ω → ℝ}
    (ocs : ObservableCausalSystem X) (S : Set ι) (i : ι) :
    IsJointlyCausalOCS P ocs S i =
      (∀ s ∈ S, ∃ x₁ x₂ : PartialAssignment X S,
        (∀ t : S, t.1 ≠ s → x₁ t = x₂ t) ∧
          IsCausal P (ocs.partialOutcome i S x₁) (ocs.partialOutcome i S x₂)) :=
  rfl

/-- Logical equivalence unfolding `IsJointlyCausalOCS`. -/
@[simp, grind =]
theorem isJointlyCausalOCS_iff (P : Measure Ω) {X : ι → Ω → ℝ}
    (ocs : ObservableCausalSystem X) (S : Set ι) (i : ι) :
    IsJointlyCausalOCS P ocs S i ↔
      ∀ s ∈ S, ∃ x₁ x₂ : PartialAssignment X S,
        (∀ t : S, t.1 ≠ s → x₁ t = x₂ t) ∧
          IsCausal P (ocs.partialOutcome i S x₁) (ocs.partialOutcome i S x₂) :=
  Iff.rfl

/-- Any nonempty jointly causal variable set `S` in an observable causal system is also set-causal
(`IsSetCausal P ocs S i`). -/
theorem IsJointlyCausalOCS.isSetCausal {P : Measure Ω} {X : ι → Ω → ℝ}
    {ocs : ObservableCausalSystem X} {S : Set ι} {i : ι}
    (hS : S.Nonempty) (h : IsJointlyCausalOCS P ocs S i) :
    IsSetCausal P ocs S i := by
  rcases hS with ⟨s, hs⟩
  rcases h s hs with ⟨x₁, x₂, _, hc⟩
  have hne : x₁ ≠ x₂ := by
    rintro rfl
    exact not_isCausal_self P _ hc
  rw [isCausal_iff] at hc
  rcases hc with ⟨F, hF, hPF, hdiff⟩
  rw [isSetCausal_iff]
  exact ⟨x₁, x₂, hne, F, hF, hPF, hdiff⟩

/-- For a singleton variable set `{j}`, OCS joint causality coincides with generalized set
causality `IsSetCausal P ocs {j} i`. -/
theorem isJointlyCausalOCS_singleton_iff (P : Measure Ω) {X : ι → Ω → ℝ}
    (ocs : ObservableCausalSystem X) (j i : ι) :
    IsJointlyCausalOCS P ocs {j} i ↔ IsSetCausal P ocs {j} i := by
  constructor
  · exact IsJointlyCausalOCS.isSetCausal (Set.singleton_nonempty j)
  · intro h s hs
    rw [Set.mem_singleton_iff] at hs
    subst hs
    rw [isSetCausal_iff] at h
    rcases h with ⟨x₁, x₂, _, F, hF, hPF, hdiff⟩
    refine ⟨x₁, x₂, fun t ht ↦ False.elim (ht t.2), ?_⟩
    rw [isCausal_iff]
    exact ⟨F, hF, hPF, hdiff⟩

/-- For a single binary observable `X j` taking both values `0` and `1`, generalized OCS causality
`IsSetCausal P ocs {j} i` reduces to two-variable causality `IsCausal` on the `0` and `1`
singleton partial assignments. -/
theorem isSetCausal_singleton_iff_isCausal (P : Measure Ω) {X : ι → Ω → ℝ}
    (ocs : ObservableCausalSystem X) {j i : ι}
    (h0 : (0 : ℝ) ∈ Set.range (X j)) (h1 : (1 : ℝ) ∈ Set.range (X j))
    (hbin : IsBinaryRV (X j)) :
    IsSetCausal P ocs {j} i ↔
      IsCausal P
        (ocs.partialOutcome i {j} (fun t ↦ ⟨0, (Set.mem_singleton_iff.mp t.2).symm ▸ h0⟩))
        (ocs.partialOutcome i {j} (fun t ↦ ⟨1, (Set.mem_singleton_iff.mp t.2).symm ▸ h1⟩)) := by
  let x₀ : PartialAssignment X ({j} : Set ι) :=
    fun t ↦ ⟨0, (Set.mem_singleton_iff.mp t.2).symm ▸ h0⟩
  let x₁ : PartialAssignment X ({j} : Set ι) :=
    fun t ↦ ⟨1, (Set.mem_singleton_iff.mp t.2).symm ▸ h1⟩
  rw [isSetCausal_iff]
  constructor
  · rintro ⟨y₁, y₂, hne, F, hF, hPF, hdiff⟩
    have hc : IsCausal P (ocs.partialOutcome i {j} y₁) (ocs.partialOutcome i {j} y₂) := by
      rw [isCausal_iff]
      exact ⟨F, hF, hPF, hdiff⟩
    have hval_ne : (y₁ ⟨j, rfl⟩ : ℝ) ≠ (y₂ ⟨j, rfl⟩ : ℝ) := by
      intro heq
      apply hne
      funext t
      have ht : t = ⟨j, rfl⟩ := Subtype.ext t.2
      rw [ht]
      exact Subtype.ext heq
    have hy1_mem : (y₁ ⟨j, rfl⟩ : ℝ) = 0 ∨ (y₁ ⟨j, rfl⟩ : ℝ) = 1 := by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
        hbin.range_subset (y₁ ⟨j, rfl⟩).2
    have hy2_mem : (y₂ ⟨j, rfl⟩ : ℝ) = 0 ∨ (y₂ ⟨j, rfl⟩ : ℝ) = 1 := by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
        hbin.range_subset (y₂ ⟨j, rfl⟩).2
    have eq_x0 : ∀ y : PartialAssignment X ({j} : Set ι), (y ⟨j, rfl⟩ : ℝ) = 0 → y = x₀ := by
      intro y hy
      funext t
      have ht : t = ⟨j, rfl⟩ := Subtype.ext t.2
      rw [ht]
      exact Subtype.ext hy
    have eq_x1 : ∀ y : PartialAssignment X ({j} : Set ι), (y ⟨j, rfl⟩ : ℝ) = 1 → y = x₁ := by
      intro y hy
      funext t
      have ht : t = ⟨j, rfl⟩ := Subtype.ext t.2
      rw [ht]
      exact Subtype.ext hy
    rcases hy1_mem with h10 | h11 <;> rcases hy2_mem with h20 | h21
    · exact False.elim (hval_ne (h10.trans h20.symm))
    · rw [eq_x0 y₁ h10, eq_x1 y₂ h21] at hc
      exact hc
    · rw [eq_x1 y₁ h11, eq_x0 y₂ h20] at hc
      exact hc.symm
    · exact False.elim (hval_ne (h11.trans h21.symm))
  · intro hc
    have hne : x₀ ≠ x₁ := by
      intro heq
      have h01 : (0 : ℝ) = 1 := congrArg (fun x ↦ (x ⟨j, rfl⟩ : ℝ)) heq
      norm_num at h01
    rw [isCausal_iff] at hc
    rcases hc with ⟨F, hF, hPF, hdiff⟩
    exact ⟨x₀, x₁, hne, F, hF, hPF, hdiff⟩

/-- Uniform probability measure on the four-point sample space `Bool × Bool`. -/
private noncomputable def uniformPairMeasure : Measure (Bool × Bool) :=
  (4⁻¹ : ℝ≥0∞) • Measure.dirac (false, false) +
    (4⁻¹ : ℝ≥0∞) • Measure.dirac (false, true) +
    (4⁻¹ : ℝ≥0∞) • Measure.dirac (true, false) +
    (4⁻¹ : ℝ≥0∞) • Measure.dirac (true, true)

private instance instIsProbabilityMeasureUniformPair :
    IsProbabilityMeasure uniformPairMeasure := by
  refine ⟨?_⟩
  simp only [uniformPairMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [show (4⁻¹ : ℝ≥0∞) + 4⁻¹ + 4⁻¹ + 4⁻¹ = (1 + 1 + 1 + 1 : ℝ≥0∞) * 4⁻¹ by ring,
    show (1 + 1 + 1 + 1 : ℝ≥0∞) = 4 by norm_num,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private theorem uniformPairMeasure_singleton_ne_zero (b : Bool × Bool) :
    uniformPairMeasure {b} ≠ 0 := by
  rcases b with ⟨_ | _, _ | _⟩ <;>
    simp [uniformPairMeasure, Measure.dirac_apply']

/-- Benchmark witness for joint causality without individual causality: there exists a probability
space `(Ω, P)` with binary treatments `X, Z` and potential outcomes `Y` such that `X` and `Z` are
jointly causal for `Y`, yet all contracted marginal potential outcomes `contractBinaryZ Z Y 0`,
`contractBinaryZ Z Y 1`, `contractBinaryX X Y 0`, and `contractBinaryX X Y 1` are identically zero
(so neither `X` nor `Z` is individually causal for `Y`). -/
theorem exists_jointlyCausal_not_individually_causal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Z : Ω → ℝ) (Y : ℝ × ℝ → Ω → ℝ),
      IsBinaryRV X ∧ IsBinaryRV Z ∧ IsBinaryJointlyCausal P Y ∧
        ¬ IsCausal P (contractBinaryZ Z Y 0) (contractBinaryZ Z Y 1) ∧
        ¬ IsCausal P (contractBinaryX X Y 0) (contractBinaryX X Y 1) := by
  let X : Bool × Bool → ℝ := fun b ↦ if b.1 then 1 else 0
  let Z : Bool × Bool → ℝ := fun b ↦ if b.2 then 1 else 0
  let Y : ℝ × ℝ → Bool × Bool → ℝ := fun p b ↦
    if (1 - p.1) = X b ∧ (1 - p.2) = Z b then 1 else 0
  refine ⟨Bool × Bool, inferInstance, uniformPairMeasure, inferInstance, X, Z, Y,
    fun b ↦ by cases b.1 <;> simp [X], fun b ↦ by cases b.2 <;> simp [Z], ?_, ?_, ?_⟩
  · refine ⟨⟨0, Set.mem_insert 0 _, ?_⟩, ⟨0, Set.mem_insert 0 _, ?_⟩⟩
    · refine ⟨{(true, true)}, measurableSet_singleton _,
        uniformPairMeasure_singleton_ne_zero _, fun b hb ↦ ?_⟩
      rw [Set.mem_singleton_iff] at hb; subst hb; norm_num [Y, X, Z]
    · refine ⟨{(true, true)}, measurableSet_singleton _,
        uniformPairMeasure_singleton_ne_zero _, fun b hb ↦ ?_⟩
      rw [Set.mem_singleton_iff] at hb; subst hb; norm_num [Y, X, Z]
  · have hz : ∀ x, contractBinaryZ Z Y x = 0 := fun x ↦ by
      funext b; rcases b with ⟨_ | _, _ | _⟩ <;> simp [contractBinaryZ_apply, Y, X, Z]
    rw [hz 0, hz 1]
    exact not_isCausal_self _ _
  · have hx : ∀ z, contractBinaryX X Y z = 0 := fun z ↦ by
      funext b; rcases b with ⟨_ | _, _ | _⟩ <;> simp [contractBinaryX_apply, Y, X, Z]
    rw [hx 0, hx 1]
    exact not_isCausal_self _ _

/-- Sharpness witness for `IsBinaryJointlyCausal`: `Z` can be causal for both `Y_{X = 0}` and
`Y_{X = 1}` without `(X, Z)` being jointly causal for `Y`. -/
theorem exists_individually_causal_not_jointly_causal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℝ × ℝ → Ω → ℝ),
      IsCausal P (Y (0, 0)) (Y (0, 1)) ∧ IsCausal P (Y (1, 0)) (Y (1, 1)) ∧
        ¬ IsBinaryJointlyCausal P Y := by
  let Y : ℝ × ℝ → Bool → ℝ := fun p _ ↦ p.2
  have hc : IsCausal (Measure.dirac true) (Y (0, 0)) (Y (0, 1)) :=
    ⟨Set.univ, MeasurableSet.univ, by simp, fun _ _ ↦ by norm_num [Y]⟩
  refine ⟨Bool, inferInstance, Measure.dirac true, inferInstance, Y, hc, hc, ?_⟩
  rintro ⟨_, ⟨z, _, hcz⟩⟩
  have heq : Y (0, z) = Y (1, z) := funext fun _ ↦ rfl
  rw [heq] at hcz
  exact not_isCausal_self (Measure.dirac true) _ hcz

end JointCausality

/-! ### Section 4.4: Joint Experimental Randomization and Law Recovery -/

section JointRandomization

/-- Measure-theoretic model of a joint experimental randomization of `(X, Z)`: pairs doubly
indexed potential outcomes `Y (x, z)` on `(Ω, P)` with external randomization variables
`(X_R, Z_R)` on `(Ω_R, P_R)` supported on `supportX × supportZ` such that every pair `(x, z)`
occurs with strictly interior joint probability `0 < P_R(X_R = x, Z_R = z) < 1`. -/
@[ext]
structure JointRandomization {Ω Ω_R : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_R]
    (P : Measure Ω) (P_R : Measure Ω_R) (supportX supportZ : Finset ℝ) where
  /-- Doubly indexed potential outcome random variable `Y_{(X, Z) = (x, z)}` on `Ω`. -/
  Y : ℝ × ℝ → Ω → ℝ
  /-- External randomization variable replacing `X` on `Ω_R`. -/
  X_R : Ω_R → ℝ
  /-- External randomization variable replacing `Z` on `Ω_R`. -/
  Z_R : Ω_R → ℝ
  /-- Measurability of every potential outcome `Y (x, z)` for `x ∈ supportX`, `z ∈ supportZ`. -/
  measurable_Y : ∀ x ∈ supportX, ∀ z ∈ supportZ, Measurable (Y (x, z))
  /-- Measurability of the external randomization variable `X_R`. -/
  measurable_X_R : Measurable X_R
  /-- Measurability of the external randomization variable `Z_R`. -/
  measurable_Z_R : Measurable Z_R
  /-- Every sample point `ω_R` maps `X_R ω_R` into `supportX`. -/
  mem_supportX : ∀ ω_R, X_R ω_R ∈ supportX
  /-- Every sample point `ω_R` maps `Z_R ω_R` into `supportZ`. -/
  mem_supportZ : ∀ ω_R, Z_R ω_R ∈ supportZ
  /-- Strict positivity `0 < P_R(X_R = x, Z_R = z)` for all `(x, z) ∈ supportX ×ˢ supportZ`. -/
  prob_joint_pos :
    ∀ x ∈ supportX, ∀ z ∈ supportZ, 0 < P_R.real (X_R ⁻¹' {x} ∩ Z_R ⁻¹' {z})
  /-- Strict upper bound `P_R(X_R = x, Z_R = z) < 1` for all
  `(x, z) ∈ supportX ×ˢ supportZ`. -/
  prob_joint_lt_one :
    ∀ x ∈ supportX, ∀ z ∈ supportZ, P_R.real (X_R ⁻¹' {x} ∩ Z_R ⁻¹' {z}) < 1

/-- Binary specialization of `JointRandomization` with supports `{0, 1}`. -/
abbrev BinaryJointRandomization {Ω Ω_R : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_R]
    (P : Measure Ω) (P_R : Measure Ω_R) : Type _ :=
  JointRandomization P P_R {0, 1} {0, 1}

namespace JointRandomization

variable {Ω Ω_R : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_R]
  {P : Measure Ω} {P_R : Measure Ω_R} {supportX supportZ : Finset ℝ}
  (JR : JointRandomization P P_R supportX supportZ)

/-- The product measure `P × P_R` on `Ω × Ω_R` induced by joint experimental randomization. -/
noncomputable def prodMeasure (_ : JointRandomization P P_R supportX supportZ) :
    Measure (Ω × Ω_R) :=
  P.prod P_R

/-- Unfolding identity for `JointRandomization.prodMeasure`. -/
theorem prodMeasure_def : JR.prodMeasure = P.prod P_R :=
  rfl

/-- When both `(Ω, P)` and `(Ω_R, P_R)` are probability spaces, `JR.prodMeasure` is a probability
measure. -/
instance instIsProbabilityMeasureProdMeasure [IsProbabilityMeasure P] [IsProbabilityMeasure P_R] :
    IsProbabilityMeasure JR.prodMeasure := by
  rw [prodMeasure_def]
  infer_instance

/-- The jointly randomized first treatment variable `randX (ω, ω_R) = X_R ω_R`. -/
def randX (p : Ω × Ω_R) : ℝ :=
  JR.X_R p.2

/-- Unfolding identity for `JointRandomization.randX`. -/
theorem randX_def : JR.randX = fun p ↦ JR.X_R p.2 :=
  rfl

/-- Pointwise evaluation of `JointRandomization.randX`. -/
@[simp, grind =]
theorem randX_apply (p : Ω × Ω_R) : JR.randX p = JR.X_R p.2 :=
  rfl

/-- Measurability of `JR.randX`. -/
theorem measurable_randX : Measurable JR.randX :=
  JR.measurable_X_R.comp measurable_snd

/-- The jointly randomized second treatment variable `randZ (ω, ω_R) = Z_R ω_R`. -/
def randZ (p : Ω × Ω_R) : ℝ :=
  JR.Z_R p.2

/-- Unfolding identity for `JointRandomization.randZ`. -/
theorem randZ_def : JR.randZ = fun p ↦ JR.Z_R p.2 :=
  rfl

/-- Pointwise evaluation of `JointRandomization.randZ`. -/
@[simp, grind =]
theorem randZ_apply (p : Ω × Ω_R) : JR.randZ p = JR.Z_R p.2 :=
  rfl

/-- Measurability of `JR.randZ`. -/
theorem measurable_randZ : Measurable JR.randZ :=
  JR.measurable_Z_R.comp measurable_snd

/-- The jointly randomized response variable
`randY (ω, ω_R) = ∑ x ∈ supportX, ∑ z ∈ supportZ, I_{(X_R, Z_R) = (x, z)}(ω_R) Y (x, z) ω`. -/
noncomputable def randY (p : Ω × Ω_R) : ℝ :=
  ∑ x ∈ supportX, ∑ z ∈ supportZ,
    jointEventIndicator JR.X_R JR.Z_R x z p.2 * JR.Y (x, z) p.1

/-- Unfolding identity for `JointRandomization.randY`. -/
theorem randY_def :
    JR.randY =
      fun p ↦ ∑ x ∈ supportX, ∑ z ∈ supportZ,
        jointEventIndicator JR.X_R JR.Z_R x z p.2 * JR.Y (x, z) p.1 :=
  rfl

/-- Pointwise evaluation of `JointRandomization.randY`. -/
@[simp, grind =]
theorem randY_apply (p : Ω × Ω_R) :
    JR.randY p =
      ∑ x ∈ supportX, ∑ z ∈ supportZ,
        jointEventIndicator JR.X_R JR.Z_R x z p.2 * JR.Y (x, z) p.1 :=
  rfl

/-- At every product sample point `(ω, ω_R)`, `JR.randY (ω, ω_R)` equals the switched potential
outcome `JR.Y (JR.X_R ω_R, JR.Z_R ω_R) ω`. -/
theorem randY_eq_apply (p : Ω × Ω_R) :
    JR.randY p = JR.Y (JR.X_R p.2, JR.Z_R p.2) p.1 := by
  rw [randY_apply, Finset.sum_eq_single (JR.X_R p.2)]
  · rw [Finset.sum_eq_single (JR.Z_R p.2)]
    · rw [jointEventIndicator_eq_mul, eventIndicator_of_eq rfl, eventIndicator_of_eq rfl,
        one_mul, one_mul]
    · intro z _ hzne
      rw [jointEventIndicator_eq_mul, eventIndicator_of_ne hzne.symm, mul_zero, zero_mul]
    · intro hznot
      exact False.elim (hznot (JR.mem_supportZ p.2))
  · intro x _ hxne
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [jointEventIndicator_eq_mul, eventIndicator_of_ne hxne.symm, zero_mul, zero_mul]
  · intro hxnot
    exact False.elim (hxnot (JR.mem_supportX p.2))

/-- Measurability of `JR.randY`. -/
theorem measurable_randY : Measurable JR.randY := by
  rw [randY_def]
  refine Finset.measurable_sum supportX fun x hx ↦ Finset.measurable_sum supportZ fun z hz ↦ ?_
  exact ((measurable_jointEventIndicator JR.measurable_X_R JR.measurable_Z_R x z).comp
    measurable_snd).mul ((JR.measurable_Y x hx z hz).comp measurable_fst)

/-- Constructs a `JointRandomization` on `(Ω_RX × Ω_RZ, P_RX × P_RZ)` from separate
randomization variables `X_R : Ω_RX → ℝ` and `Z_R : Ω_RZ → ℝ`. -/
noncomputable def ofIndependent {Ω_RX Ω_RZ : Type*} [MeasurableSpace Ω_RX] [MeasurableSpace Ω_RZ]
    (P : Measure Ω) (P_RX : Measure Ω_RX) (P_RZ : Measure Ω_RZ)
    [IsProbabilityMeasure P_RZ]
    (supportX supportZ : Finset ℝ) (Y : ℝ × ℝ → Ω → ℝ) (X_R : Ω_RX → ℝ) (Z_R : Ω_RZ → ℝ)
    (hY : ∀ x ∈ supportX, ∀ z ∈ supportZ, Measurable (Y (x, z)))
    (hX : Measurable X_R) (hZ : Measurable Z_R)
    (hmemX : ∀ ωx, X_R ωx ∈ supportX) (hmemZ : ∀ ωz, Z_R ωz ∈ supportZ)
    (hposX : ∀ x ∈ supportX, 0 < P_RX.real (X_R ⁻¹' {x}))
    (hltX : ∀ x ∈ supportX, P_RX.real (X_R ⁻¹' {x}) < 1)
    (hposZ : ∀ z ∈ supportZ, 0 < P_RZ.real (Z_R ⁻¹' {z}))
    (hltZ : ∀ z ∈ supportZ, P_RZ.real (Z_R ⁻¹' {z}) < 1) :
    JointRandomization P (P_RX.prod P_RZ) supportX supportZ where
  Y := Y
  X_R q := X_R q.1
  Z_R q := Z_R q.2
  measurable_Y := hY
  measurable_X_R := hX.comp measurable_fst
  measurable_Z_R := hZ.comp measurable_snd
  mem_supportX q := hmemX q.1
  mem_supportZ q := hmemZ q.2
  prob_joint_pos x hx z hz := by
    have hpre : (fun q : Ω_RX × Ω_RZ ↦ X_R q.1) ⁻¹' {x} ∩
        (fun q : Ω_RX × Ω_RZ ↦ Z_R q.2) ⁻¹' {z} = (X_R ⁻¹' {x}) ×ˢ (Z_R ⁻¹' {z}) := by
      ext q; simp
    rw [hpre, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    exact mul_pos (hposX x hx) (hposZ z hz)
  prob_joint_lt_one x hx z hz := by
    have hpre : (fun q : Ω_RX × Ω_RZ ↦ X_R q.1) ⁻¹' {x} ∩
        (fun q : Ω_RX × Ω_RZ ↦ Z_R q.2) ⁻¹' {z} = (X_R ⁻¹' {x}) ×ˢ (Z_R ⁻¹' {z}) := by
      ext q; simp
    rw [hpre, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    calc
      P_RX.real (X_R ⁻¹' {x}) * P_RZ.real (Z_R ⁻¹' {z})
          < 1 * P_RZ.real (Z_R ⁻¹' {z}) := mul_lt_mul_of_pos_right (hltX x hx) (hposZ z hz)
      _ = P_RZ.real (Z_R ⁻¹' {z}) := one_mul _
      _ < 1 := hltZ z hz

/-- In `JointRandomization.ofIndependent`, the randomized treatments `randX` and `randZ` are
independent with respect to `prodMeasure` when `P`, `P_RX`, and `P_RZ` are probability
measures. -/
theorem ofIndependent_indepFun {Ω_RX Ω_RZ : Type*} [MeasurableSpace Ω_RX] [MeasurableSpace Ω_RZ]
    (P : Measure Ω) (P_RX : Measure Ω_RX) (P_RZ : Measure Ω_RZ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure P_RX] [IsProbabilityMeasure P_RZ]
    (supportX supportZ : Finset ℝ) (Y : ℝ × ℝ → Ω → ℝ) (X_R : Ω_RX → ℝ) (Z_R : Ω_RZ → ℝ)
    (hY : ∀ x ∈ supportX, ∀ z ∈ supportZ, Measurable (Y (x, z)))
    (hX : Measurable X_R) (hZ : Measurable Z_R)
    (hmemX : ∀ ωx, X_R ωx ∈ supportX) (hmemZ : ∀ ωz, Z_R ωz ∈ supportZ)
    (hposX : ∀ x ∈ supportX, 0 < P_RX.real (X_R ⁻¹' {x}))
    (hltX : ∀ x ∈ supportX, P_RX.real (X_R ⁻¹' {x}) < 1)
    (hposZ : ∀ z ∈ supportZ, 0 < P_RZ.real (Z_R ⁻¹' {z}))
    (hltZ : ∀ z ∈ supportZ, P_RZ.real (Z_R ⁻¹' {z}) < 1) :
    let JR := ofIndependent P P_RX P_RZ supportX supportZ Y X_R Z_R hY hX hZ hmemX hmemZ
      hposX hltX hposZ hltZ
    ProbabilityTheory.IndepFun JR.randX JR.randZ JR.prodMeasure := by
  intro JR
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have hs : JR.randX ⁻¹' s = Set.univ ×ˢ ((X_R ⁻¹' s) ×ˢ Set.univ) := by
    ext p; simp [JR, ofIndependent, randX_apply]
  have ht : JR.randZ ⁻¹' t = Set.univ ×ˢ (Set.univ ×ˢ (Z_R ⁻¹' t)) := by
    ext p; simp [JR, ofIndependent, randZ_apply]
  have hst : JR.randX ⁻¹' s ∩ JR.randZ ⁻¹' t = Set.univ ×ˢ ((X_R ⁻¹' s) ×ˢ (Z_R ⁻¹' t)) := by
    ext p; simp [JR, ofIndependent, randX_apply, randZ_apply]
  rw [hst, hs, ht, prodMeasure_def, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  simp only [measure_univ, one_mul, mul_one]

/-- Under joint experimental randomization of `X` and `Z`, the conditional probability law of
`JR.randY` given `(JR.randX, JR.randZ) = (x, z)` equals the marginal probability law
`probLaw P (JR.Y (x, z))`. -/
theorem condProbLaw_randY_eq_probLaw [IsProbabilityMeasure P] [IsProbabilityMeasure P_R]
    {x z : ℝ} (hx : x ∈ supportX) (hz : z ∈ supportZ) :
    condProbLaw JR.prodMeasure (fun p ↦ (JR.randX p, JR.randZ p)) (x, z) JR.randY =
      probLaw P (JR.Y (x, z)) := by
  ext B hB
  let XZ : Ω × Ω_R → ℝ × ℝ := fun p ↦ (JR.randX p, JR.randZ p)
  have hXZ_meas : Measurable XZ := JR.measurable_randX.prodMk JR.measurable_randZ
  have hpreXZ : XZ ⁻¹' {(x, z)} = Set.univ ×ˢ (JR.X_R ⁻¹' {x} ∩ JR.Z_R ⁻¹' {z}) := by
    ext ⟨ω, ω_R⟩
    simp [XZ, Prod.ext_iff]
  have hinter : XZ ⁻¹' {(x, z)} ∩ JR.randY ⁻¹' B =
      (JR.Y (x, z) ⁻¹' B) ×ˢ (JR.X_R ⁻¹' {x} ∩ JR.Z_R ⁻¹' {z}) := by
    ext ⟨ω, ω_R⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod,
      XZ, randX_apply, randZ_apply, Prod.ext_iff, JR.randY_eq_apply]
    constructor
    · rintro ⟨⟨hx', hz'⟩, hy⟩
      refine ⟨?_, hx', hz'⟩
      simpa [hx', hz'] using hy
    · rintro ⟨hy, hx', hz'⟩
      refine ⟨⟨hx', hz'⟩, ?_⟩
      simpa [hx', hz'] using hy
  have hP_R_ne : P_R (JR.X_R ⁻¹' {x} ∩ JR.Z_R ⁻¹' {z}) ≠ 0 := by
    intro h0
    have hr0 : P_R.real (JR.X_R ⁻¹' {x} ∩ JR.Z_R ⁻¹' {z}) = 0 := by simp [Measure.real, h0]
    exact (JR.prob_joint_pos x hx z hz).ne' hr0
  rw [condProbLaw_apply JR.measurable_randY (hXZ_meas (measurableSet_singleton (x, z))) hB,
    probLaw_apply (JR.measurable_Y x hx z hz) hB, hinter, hpreXZ, prodMeasure_def,
    Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul,
    mul_comm (P (JR.Y (x, z) ⁻¹' B)), ← mul_assoc,
    ENNReal.inv_mul_cancel hP_R_ne (measure_ne_top P_R _), one_mul]

/-- Singleton evaluation of potential-outcome law recovery under joint experimental randomization:
`(condProbLaw JR.prodMeasure (fun p ↦ (JR.randX p, JR.randZ p)) (x, z) JR.randY).real {y} =`
`(probLaw P (JR.Y (x, z))).real {y}`. -/
theorem condProbLaw_randY_real_singleton [IsProbabilityMeasure P] [IsProbabilityMeasure P_R]
    {x z : ℝ} (hx : x ∈ supportX) (hz : z ∈ supportZ) (y : ℝ) :
    (condProbLaw JR.prodMeasure (fun p ↦ (JR.randX p, JR.randZ p)) (x, z) JR.randY).real {y} =
      (probLaw P (JR.Y (x, z))).real {y} :=
  congr_arg (fun μ : Measure ℝ ↦ μ.real {y}) (JR.condProbLaw_randY_eq_probLaw hx hz)

end JointRandomization

/-- Correlated probability measure on `Bool × Bool` assigning weights `(1/8, 3/8, 3/8, 1/8)` so
that every cell has probability in `(0, 1)` while the coordinates are dependent. -/
noncomputable def nonIndepMeasure : Measure (Bool × Bool) :=
  (8⁻¹ : ℝ≥0∞) • Measure.dirac (false, false) +
    (3 * 8⁻¹ : ℝ≥0∞) • Measure.dirac (false, true) +
    (3 * 8⁻¹ : ℝ≥0∞) • Measure.dirac (true, false) +
    (8⁻¹ : ℝ≥0∞) • Measure.dirac (true, true)

/-- `nonIndepMeasure` is a probability measure on `Bool × Bool`. -/
instance instIsProbabilityMeasureNonIndepMeasure : IsProbabilityMeasure nonIndepMeasure := by
  refine ⟨?_⟩
  simp only [nonIndepMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [show (8⁻¹ : ℝ≥0∞) + 3 * 8⁻¹ + 3 * 8⁻¹ + 8⁻¹ = (1 + 3 + 3 + 1 : ℝ≥0∞) * 8⁻¹ by ring,
    show (1 + 3 + 3 + 1 : ℝ≥0∞) = 8 by norm_num,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- Every binary cell `(x, z) ∈ {0, 1} × {0, 1}` under `nonIndepMeasure` has probability strictly
between `0` and `1`. -/
theorem nonIndepMeasure_cell_bounds (x z : ℝ) (hx : x ∈ ({0, 1} : Finset ℝ))
    (hz : z ∈ ({0, 1} : Finset ℝ)) :
    0 < nonIndepMeasure.real ((fun b : Bool × Bool ↦ if b.1 then (1 : ℝ) else 0) ⁻¹' {x} ∩
        (fun b : Bool × Bool ↦ if b.2 then (1 : ℝ) else 0) ⁻¹' {z}) ∧
      nonIndepMeasure.real ((fun b : Bool × Bool ↦ if b.1 then (1 : ℝ) else 0) ⁻¹' {x} ∩
        (fun b : Bool × Bool ↦ if b.2 then (1 : ℝ) else 0) ⁻¹' {z}) < 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hz
  rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
  · have hpre : (fun b : Bool × Bool ↦ if b.1 then (1 : ℝ) else 0) ⁻¹' {0} ∩
        (fun b : Bool × Bool ↦ if b.2 then (1 : ℝ) else 0) ⁻¹' {0} = {(false, false)} := by
      ext ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp
    rw [hpre, measureReal_def, nonIndepMeasure]; simp [Measure.dirac_apply']; norm_num
  · have hpre : (fun b : Bool × Bool ↦ if b.1 then (1 : ℝ) else 0) ⁻¹' {0} ∩
        (fun b : Bool × Bool ↦ if b.2 then (1 : ℝ) else 0) ⁻¹' {1} = {(false, true)} := by
      ext ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp
    rw [hpre, measureReal_def, nonIndepMeasure]; simp [Measure.dirac_apply']; norm_num
  · have hpre : (fun b : Bool × Bool ↦ if b.1 then (1 : ℝ) else 0) ⁻¹' {1} ∩
        (fun b : Bool × Bool ↦ if b.2 then (1 : ℝ) else 0) ⁻¹' {0} = {(true, false)} := by
      ext ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp
    rw [hpre, measureReal_def, nonIndepMeasure]; simp [Measure.dirac_apply']; norm_num
  · have hpre : (fun b : Bool × Bool ↦ if b.1 then (1 : ℝ) else 0) ⁻¹' {1} ∩
        (fun b : Bool × Bool ↦ if b.2 then (1 : ℝ) else 0) ⁻¹' {1} = {(true, true)} := by
      ext ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp
    rw [hpre, measureReal_def, nonIndepMeasure]; simp [Measure.dirac_apply']; norm_num

/-- Concrete binary `JointRandomization` witness built on `(Bool × Bool, nonIndepMeasure)` where
`X_R` and `Z_R` are not independent. -/
noncomputable def nonIndepJointRandomization {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Y : ℝ × ℝ → Ω → ℝ}
    (hY : ∀ x ∈ ({0, 1} : Finset ℝ), ∀ z ∈ ({0, 1} : Finset ℝ), Measurable (Y (x, z))) :
    BinaryJointRandomization P nonIndepMeasure where
  Y := Y
  X_R b := if b.1 then 1 else 0
  Z_R b := if b.2 then 1 else 0
  measurable_Y := hY
  measurable_X_R := measurable_of_countable _
  measurable_Z_R := measurable_of_countable _
  mem_supportX b := by cases b.1 <;> simp
  mem_supportZ b := by cases b.2 <;> simp
  prob_joint_pos x hx z hz := (nonIndepMeasure_cell_bounds x z hx hz).1
  prob_joint_lt_one x hx z hz := (nonIndepMeasure_cell_bounds x z hx hz).2

/-- Confirms that joint experimental randomization does not require `randX` and `randZ` to be
mutually independent: in `nonIndepJointRandomization`, `randX` and `randZ` fail `IndepFun`. -/
theorem not_indepFun_nonIndepJointRandomization {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : ℝ × ℝ → Ω → ℝ}
    (hY : ∀ x ∈ ({0, 1} : Finset ℝ), ∀ z ∈ ({0, 1} : Finset ℝ), Measurable (Y (x, z))) :
    let JR := nonIndepJointRandomization P hY
    ¬ ProbabilityTheory.IndepFun JR.randX JR.randZ JR.prodMeasure := by
  intro JR hind
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul] at hind
  have heq := hind {0} {0} (measurableSet_singleton 0) (measurableSet_singleton 0)
  have hpreX : JR.randX ⁻¹' {0} = Set.univ ×ˢ (JR.X_R ⁻¹' {0}) := by ext p; simp
  have hpreZ : JR.randZ ⁻¹' {0} = Set.univ ×ˢ (JR.Z_R ⁻¹' {0}) := by ext p; simp
  have hpreXZ : JR.randX ⁻¹' {0} ∩ JR.randZ ⁻¹' {0} =
      Set.univ ×ˢ (JR.X_R ⁻¹' {0} ∩ JR.Z_R ⁻¹' {0}) := by ext p; simp
  rw [hpreXZ, hpreX, hpreZ, JointRandomization.prodMeasure_def, Measure.prod_prod,
    Measure.prod_prod, Measure.prod_prod, measure_univ] at heq
  simp only [one_mul] at heq
  have hX0 : JR.X_R ⁻¹' {0} = {(false, false), (false, true)} := by
    ext ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp [JR, nonIndepJointRandomization]
  have hZ0 : JR.Z_R ⁻¹' {0} = {(false, false), (true, false)} := by
    ext ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp [JR, nonIndepJointRandomization]
  have hXZ0 : JR.X_R ⁻¹' {0} ∩ JR.Z_R ⁻¹' {0} = {(false, false)} := by
    ext ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp [JR, nonIndepJointRandomization]
  rw [hXZ0, hX0, hZ0] at heq
  have h_real := congrArg ENNReal.toReal heq
  have hL : (nonIndepMeasure {(false, false)}).toReal = 1 / 8 := by
    simp [nonIndepMeasure, Measure.dirac_apply']
  have hMX : (nonIndepMeasure {(false, false), (false, true)}).toReal = 1 / 2 := by
    have hdisj : Disjoint ({(false, false)} : Set (Bool × Bool)) {(false, true)} := by simp
    rw [show ({(false, false), (false, true)} : Set (Bool × Bool)) =
        {(false, false)} ∪ {(false, true)} from rfl,
      measure_union hdisj (measurableSet_singleton _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    simp [nonIndepMeasure, Measure.dirac_apply']; norm_num
  have hMZ : (nonIndepMeasure {(false, false), (true, false)}).toReal = 1 / 2 := by
    have hdisj : Disjoint ({(false, false)} : Set (Bool × Bool)) {(true, false)} := by simp
    rw [show ({(false, false), (true, false)} : Set (Bool × Bool)) =
        {(false, false)} ∪ {(true, false)} from rfl,
      measure_union hdisj (measurableSet_singleton _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    simp [nonIndepMeasure, Measure.dirac_apply']; norm_num
  rw [ENNReal.toReal_mul, hL, hMX, hMZ] at h_real
  norm_num at h_real

end JointRandomization

/-! ### Section 4.5: Exact Paired Matching on Probability Spaces and Theorem 3 -/

section ExactPairedMatching

variable {Ω : Type*}

/-- Prefix vector `Z_{1:k}(ω) = (Z 0 ω, ..., Z (k - 1) ω)` of the first `k` matching
covariates. -/
def covariatePrefix (Z : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : Fin k → ℝ :=
  fun j ↦ Z j ω

/-- Unfolding identity for `covariatePrefix`. -/
theorem covariatePrefix_def (Z : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    covariatePrefix Z k ω = fun (j : Fin k) ↦ Z j ω :=
  rfl

/-- Pointwise coordinate evaluation of `covariatePrefix`. -/
@[simp, grind =]
theorem covariatePrefix_apply (Z : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) (j : Fin k) :
    covariatePrefix Z k ω j = Z j ω :=
  rfl

/-- Measurability of `covariatePrefix Z k` when the first `k` covariates `Z 0, ..., Z (k - 1)`
are measurable. -/
theorem measurable_covariatePrefix [MeasurableSpace Ω] {Z : ℕ → Ω → ℝ} {k : ℕ}
    (hZ : ∀ j < k, Measurable (Z j)) :
    Measurable (covariatePrefix Z k) :=
  measurable_pi_iff.mpr fun j ↦ hZ j.1 j.2

/-- Product image `Z_{1:k}(Ω) = ∏_{j < k} Z_j(Ω)` of realized covariate tuples. -/
def covariateProductRange (Z : ℕ → Ω → ℝ) (k : ℕ) : Set (Fin k → ℝ) :=
  {z | ∀ j : Fin k, z j ∈ Set.range (Z j)}

/-- Unfolding identity for `covariateProductRange`. -/
theorem covariateProductRange_def (Z : ℕ → Ω → ℝ) (k : ℕ) :
    covariateProductRange Z k = {z | ∀ j : Fin k, z j ∈ Set.range (Z j)} :=
  rfl

/-- Membership characterization for `covariateProductRange`. -/
@[simp, grind =]
theorem mem_covariateProductRange_iff (Z : ℕ → Ω → ℝ) (k : ℕ) (z : Fin k → ℝ) :
    z ∈ covariateProductRange Z k ↔ ∀ j : Fin k, z j ∈ Set.range (Z j) :=
  Iff.rfl

/-- Every realized covariate prefix `covariatePrefix Z k ω` lies in `covariateProductRange Z k`. -/
theorem covariatePrefix_mem_covariateProductRange (Z : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    covariatePrefix Z k ω ∈ covariateProductRange Z k :=
  fun _ ↦ ⟨ω, rfl⟩

/-- Matched covariate strata `mathcal{Z}_{1:k}`: covariate profiles `z ∈ Z_{1:k}(Ω)` for which
both treatment `X = 1` and non-treatment `X = 0` occur with positive probability. -/
def matchedStrata [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (Z : ℕ → Ω → ℝ) (k : ℕ) :
    Set (Fin k → ℝ) :=
  {z ∈ covariateProductRange Z k |
    P (X ⁻¹' {1} ∩ covariatePrefix Z k ⁻¹' {z}) ≠ 0 ∧
      P (X ⁻¹' {0} ∩ covariatePrefix Z k ⁻¹' {z}) ≠ 0}

/-- Unfolding identity for `matchedStrata`. -/
theorem matchedStrata_def [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (Z : ℕ → Ω → ℝ)
    (k : ℕ) :
    matchedStrata P X Z k =
      {z ∈ covariateProductRange Z k |
        P (X ⁻¹' {1} ∩ covariatePrefix Z k ⁻¹' {z}) ≠ 0 ∧
          P (X ⁻¹' {0} ∩ covariatePrefix Z k ⁻¹' {z}) ≠ 0} :=
  rfl

/-- Membership characterization for `matchedStrata`. -/
@[simp, grind =]
theorem mem_matchedStrata_iff [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (Z : ℕ → Ω → ℝ)
    (k : ℕ) (z : Fin k → ℝ) :
    z ∈ matchedStrata P X Z k ↔
      z ∈ covariateProductRange Z k ∧
        P (X ⁻¹' {1} ∩ covariatePrefix Z k ⁻¹' {z}) ≠ 0 ∧
          P (X ⁻¹' {0} ∩ covariatePrefix Z k ⁻¹' {z}) ≠ 0 :=
  Iff.rfl

/-- For a measurable binary treatment `X` on a finite measure space, a stratum `z` belongs to
`matchedStrata P X Z k` if and only if `0 < P.real (X = 1, Z_{1:k} = z) < P.real (Z_{1:k} = z)`. -/
theorem mem_matchedStrata_iff_real_lt [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {Z : ℕ → Ω → ℝ} {k : ℕ} (hbin : IsBinaryRV X) (hX : Measurable X)
    (z : Fin k → ℝ) :
    z ∈ matchedStrata P X Z k ↔
      z ∈ covariateProductRange Z k ∧
        0 < P.real (X ⁻¹' {1} ∩ covariatePrefix Z k ⁻¹' {z}) ∧
          P.real (X ⁻¹' {1} ∩ covariatePrefix Z k ⁻¹' {z}) <
            P.real (covariatePrefix Z k ⁻¹' {z}) := by
  let A : Set Ω := covariatePrefix Z k ⁻¹' {z}
  let E : Set Ω := X ⁻¹' {1}
  have hE : MeasurableSet E := hX (measurableSet_singleton 1)
  have hdiff_eq : A \ E = X ⁻¹' {0} ∩ A := by
    ext ω
    simp only [Set.mem_sdiff, Set.mem_inter_iff, E, A, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hA, hne1⟩
      exact ⟨(hbin ω).resolve_right hne1, hA⟩
    · rintro ⟨h0, hA⟩
      exact ⟨hA, by simp [h0]⟩
  have hsplit : P (E ∩ A) + P (X ⁻¹' {0} ∩ A) = P A := by
    rw [Set.inter_comm E A, ← hdiff_eq]
    exact measure_inter_add_sdiff A hE
  have hsplit_real : P.real (E ∩ A) + P.real (X ⁻¹' {0} ∩ A) = P.real A := by
    rw [measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), hsplit]
  have h1_iff : P (E ∩ A) ≠ 0 ↔ 0 < P.real (E ∩ A) := by
    rw [← measureReal_ne_zero_iff (measure_ne_top P _)]
    exact ⟨fun hne ↦ lt_of_le_of_ne measureReal_nonneg hne.symm, fun hpos ↦ hpos.ne'⟩
  have h0_iff : P (X ⁻¹' {0} ∩ A) ≠ 0 ↔ P.real (E ∩ A) < P.real A := by
    rw [← measureReal_ne_zero_iff (measure_ne_top P _)]
    constructor
    · intro hne
      have hpos : 0 < P.real (X ⁻¹' {0} ∩ A) := lt_of_le_of_ne measureReal_nonneg hne.symm
      linarith [hsplit_real]
    · intro hlt
      linarith [hsplit_real]
  rw [mem_matchedStrata_iff]
  exact ⟨fun ⟨hz, h1, h0⟩ ↦ ⟨hz, h1_iff.mp h1, h0_iff.mp h0⟩,
    fun ⟨hz, h1, h0⟩ ↦ ⟨hz, h1_iff.mpr h1, h0_iff.mpr h0⟩⟩

/-- Matched sample-space region `\Omega^M_{1:k}` on which exact paired matching finds both
treated and untreated individuals with positive probability. -/
def matchedRegion [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (Z : ℕ → Ω → ℝ) (k : ℕ) :
    Set Ω :=
  ⋃ z ∈ matchedStrata P X Z k, covariatePrefix Z k ⁻¹' {z}

/-- Unfolding identity for `matchedRegion`. -/
theorem matchedRegion_def [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (Z : ℕ → Ω → ℝ)
    (k : ℕ) :
    matchedRegion P X Z k =
      ⋃ z ∈ matchedStrata P X Z k, covariatePrefix Z k ⁻¹' {z} :=
  rfl

/-- A sample point `ω` lies in `matchedRegion P X Z k` if and only if its realized covariate prefix
`covariatePrefix Z k ω` lies in `matchedStrata P X Z k`. -/
theorem mem_matchedRegion_iff [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (Z : ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) :
    ω ∈ matchedRegion P X Z k ↔ covariatePrefix Z k ω ∈ matchedStrata P X Z k := by
  simp only [matchedRegion_def, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
    exists_prop]
  exact ⟨fun ⟨z, hz, heq⟩ ↦ heq ▸ hz, fun h ↦ ⟨covariatePrefix Z k ω, h, rfl⟩⟩

/-- When the first `k` covariates are measurable and finite-range, `matchedRegion P X Z k` is a
measurable subset of `Ω`. -/
theorem measurableSet_matchedRegion [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (Z : ℕ → Ω → ℝ) (k : ℕ) (hZ : ∀ j < k, Measurable (Z j))
    (hfin : ∀ j < k, Finite (Set.range (Z j))) :
    MeasurableSet (matchedRegion P X Z k) := by
  have : ∀ j : Fin k, Finite (Set.range (Z j)) := fun j ↦ hfin j.1 j.2
  have hprod_fin : (covariateProductRange Z k).Finite := by
    let φ : ((j : Fin k) → Set.range (Z j)) → (Fin k → ℝ) := fun f j ↦ (f j : ℝ)
    have hsub : covariateProductRange Z k ⊆ Set.range φ := by
      intro z hz
      exact ⟨fun j ↦ ⟨z j, hz j⟩, rfl⟩
    exact (Set.finite_range φ).subset hsub
  have hstrata_fin : (matchedStrata P X Z k).Finite :=
    hprod_fin.subset fun _ hz ↦ hz.1
  rw [matchedRegion_def]
  exact hstrata_fin.measurableSet_biUnion fun z _ ↦
    (measurable_covariatePrefix hZ) (measurableSet_singleton z)

/-- At `k = 0` (matching on no covariates), if both treatment arms `X = 1` and `X = 0` have
nonzero measure, then `matchedRegion P X Z 0 = Set.univ`. -/
theorem matchedRegion_zero [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} (Z : ℕ → Ω → ℝ)
    (h1 : P (X ⁻¹' {1}) ≠ 0) (h0 : P (X ⁻¹' {0}) ≠ 0) :
    matchedRegion P X Z 0 = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro ω
  rw [mem_matchedRegion_iff, mem_matchedStrata_iff]
  have hpre : covariatePrefix Z 0 ⁻¹' {covariatePrefix Z 0 ω} = Set.univ := by
    ext ω'
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  refine ⟨covariatePrefix_mem_covariateProductRange Z 0 ω, ?_, ?_⟩ <;>
    simpa [hpre, Set.inter_univ]

/-- Stratum inheritance lemma: if `z ∉ matchedStrata P X Z k`, then any extension `z'` of `z`
to length `k + 1` satisfies `z' ∉ matchedStrata P X Z (k + 1)`. -/
theorem notMem_matchedStrata_succ [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (Z : ℕ → Ω → ℝ) {k : ℕ} {z : Fin k → ℝ} {z' : Fin (k + 1) → ℝ}
    (hz : z ∉ matchedStrata P X Z k) (hext : ∀ j : Fin k, z' j.castSucc = z j) :
    z' ∉ matchedStrata P X Z (k + 1) := by
  intro hz'
  apply hz
  rw [mem_matchedStrata_iff] at hz' ⊢
  have hpre_sub : covariatePrefix Z (k + 1) ⁻¹' {z'} ⊆ covariatePrefix Z k ⁻¹' {z} := by
    intro ω hω
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hω ⊢
    funext j
    have hj := congrFun hω j.castSucc
    simpa [covariatePrefix_apply, Fin.val_castSucc, hext j] using hj
  refine ⟨fun j ↦ ?_, fun h1 ↦ hz'.2.1 ?_, fun h0 ↦ hz'.2.2 ?_⟩
  · simpa [Fin.val_castSucc, hext j] using hz'.1 j.castSucc
  · exact measure_mono_null (Set.inter_subset_inter_right (X ⁻¹' {1}) hpre_sub) h1
  · exact measure_mono_null (Set.inter_subset_inter_right (X ⁻¹' {0}) hpre_sub) h0

/-- Finite-range partition sum identity along the `(k + 1)`-th matching covariate: for any
measurable event `A` and finite-range measurable covariates `Z_0, ..., Z_k`,
`P(A ∩ Z_{1:k}⁻¹(z)) = ∑_{z_last ∈ Z_k(Ω)} P(A ∩ Z_{1:(k+1)}⁻¹(z, z_last))`. -/
theorem measure_inter_covariatePrefix_eq_finsum [MeasurableSpace Ω] (P : Measure Ω)
    {Z : ℕ → Ω → ℝ} {k : ℕ} [Finite (Set.range (Z k))]
    (hZ : ∀ j < k + 1, Measurable (Z j)) {A : Set Ω} (hA : MeasurableSet A)
    (z : Fin k → ℝ) :
    P (A ∩ covariatePrefix Z k ⁻¹' {z}) =
      ∑ᶠ (zLast : Set.range (Z k)),
        P (A ∩ covariatePrefix Z (k + 1) ⁻¹' {Fin.snoc z (zLast : ℝ)}) := by
  classical
  let _ : Fintype (Set.range (Z k)) := Fintype.ofFinite (Set.range (Z k))
  have hunion : A ∩ covariatePrefix Z k ⁻¹' {z} =
      ⋃ zLast : Set.range (Z k), A ∩ covariatePrefix Z (k + 1) ⁻¹' {Fin.snoc z (zLast : ℝ)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨hωA, hωz⟩
      refine ⟨⟨Z k ω, ω, rfl⟩, hωA, ?_⟩
      funext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [covariatePrefix_apply]
      · simp [covariatePrefix_apply, Fin.val_castSucc, ← hωz]
    · rintro ⟨zLast, hωA, hωsnoc⟩
      refine ⟨hωA, ?_⟩
      funext i
      have hi := congrFun hωsnoc i.castSucc
      simpa [covariatePrefix_apply, Fin.val_castSucc] using hi
  have hdisj : Pairwise fun a b : Set.range (Z k) ↦
      Disjoint (A ∩ covariatePrefix Z (k + 1) ⁻¹' {Fin.snoc z (a : ℝ)})
        (A ∩ covariatePrefix Z (k + 1) ⁻¹' {Fin.snoc z (b : ℝ)}) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro ω ⟨_, ha⟩ ⟨_, hb⟩
    apply hab
    apply Subtype.ext
    have ha' := congrFun ha (Fin.last k)
    have hb' := congrFun hb (Fin.last k)
    simp only [covariatePrefix_apply, Fin.val_last, Fin.snoc_last] at ha' hb'
    exact ha'.symm.trans hb'
  have hmeas : ∀ zLast : Set.range (Z k),
      MeasurableSet (A ∩ covariatePrefix Z (k + 1) ⁻¹' {Fin.snoc z (zLast : ℝ)}) := fun zLast ↦
    hA.inter ((measurable_covariatePrefix hZ) (measurableSet_singleton _))
  rw [hunion, measure_iUnion hdisj hmeas, finsum_eq_sum_of_fintype]
  exact tsum_fintype _

/-- Exact paired matching regions form nested subsets:
`matchedRegion P X Z (k + 1) ⊆ matchedRegion P X Z k`. -/
theorem matchedRegion_succ_subset [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (Z : ℕ → Ω → ℝ) (k : ℕ) :
    matchedRegion P X Z (k + 1) ⊆ matchedRegion P X Z k := by
  intro ω hω
  rw [mem_matchedRegion_iff] at hω ⊢
  by_contra hnot
  exact notMem_matchedStrata_succ P X Z hnot (fun _ ↦ rfl) hω

/-- Exact paired matching regions are antitone in the number of matching covariates `k`. -/
theorem matchedRegion_antitone [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (Z : ℕ → Ω → ℝ) :
    Antitone (matchedRegion P X Z) :=
  antitone_nat_of_succ_le (matchedRegion_succ_subset P X Z)

/-- The measure of the matched region decreases as additional matching covariates are added. -/
theorem measure_matchedRegion_succ_le [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (Z : ℕ → Ω → ℝ) (k : ℕ) :
    P (matchedRegion P X Z (k + 1)) ≤ P (matchedRegion P X Z k) :=
  measure_mono (matchedRegion_succ_subset P X Z k)

/-- The real-valued measure of the matched region decreases as additional matching covariates are
added on a finite measure space. -/
theorem measureReal_matchedRegion_succ_le [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → ℝ) (Z : ℕ → Ω → ℝ) (k : ℕ) :
    P.real (matchedRegion P X Z (k + 1)) ≤ P.real (matchedRegion P X Z k) :=
  measureReal_mono (matchedRegion_succ_subset P X Z k)

/-- Literal matched covariate strata defined using the literal `< 1` upper bound on the joint
probability `P.real (X ⁻¹' {1} ∩ covariatePrefix Z k ⁻¹' {z})`. -/
def literalMatchedStrata [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (Z : ℕ → Ω → ℝ)
    (k : ℕ) : Set (Fin k → ℝ) :=
  {z ∈ covariateProductRange Z k |
    0 < P.real (X ⁻¹' {1} ∩ covariatePrefix Z k ⁻¹' {z}) ∧
      P.real (X ⁻¹' {1} ∩ covariatePrefix Z k ⁻¹' {z}) < 1}

/-- Unfolding identity for `literalMatchedStrata`. -/
theorem literalMatchedStrata_def [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (Z : ℕ → Ω → ℝ)
    (k : ℕ) :
    literalMatchedStrata P X Z k =
      {z ∈ covariateProductRange Z k |
        0 < P.real (X ⁻¹' {1} ∩ covariatePrefix Z k ⁻¹' {z}) ∧
          P.real (X ⁻¹' {1} ∩ covariatePrefix Z k ⁻¹' {z}) < 1} :=
  rfl

/-- Membership characterization for `literalMatchedStrata`. -/
@[simp, grind =]
theorem mem_literalMatchedStrata_iff [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (Z : ℕ → Ω → ℝ) (k : ℕ) (z : Fin k → ℝ) :
    z ∈ literalMatchedStrata P X Z k ↔
      z ∈ covariateProductRange Z k ∧
        0 < P.real (X ⁻¹' {1} ∩ covariatePrefix Z k ⁻¹' {z}) ∧
          P.real (X ⁻¹' {1} ∩ covariatePrefix Z k ⁻¹' {z}) < 1 :=
  Iff.rfl

/-- Literal matched sample-space region formed from `literalMatchedStrata`. -/
def literalMatchedRegion [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (Z : ℕ → Ω → ℝ)
    (k : ℕ) : Set Ω :=
  ⋃ z ∈ literalMatchedStrata P X Z k, covariatePrefix Z k ⁻¹' {z}

/-- Unfolding identity for `literalMatchedRegion`. -/
theorem literalMatchedRegion_def [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (Z : ℕ → Ω → ℝ)
    (k : ℕ) :
    literalMatchedRegion P X Z k =
      ⋃ z ∈ literalMatchedStrata P X Z k, covariatePrefix Z k ⁻¹' {z} :=
  rfl

/-- A sample point `ω` lies in `literalMatchedRegion P X Z k` if and only if its realized
covariate prefix belongs to `literalMatchedStrata P X Z k`. -/
theorem mem_literalMatchedRegion_iff [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (Z : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ω ∈ literalMatchedRegion P X Z k ↔
      covariatePrefix Z k ω ∈ literalMatchedStrata P X Z k := by
  simp only [literalMatchedRegion_def, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
    exists_prop]
  exact ⟨fun ⟨z, hz, heq⟩ ↦ heq ▸ hz, fun h ↦ ⟨covariatePrefix Z k ω, h, rfl⟩⟩

/-- When `P.real (X ⁻¹' {1}) < 1` on a probability space, the literal matched regions still form
nested subsets `literalMatchedRegion P X Z (k + 1) ⊆ literalMatchedRegion P X Z k`. -/
theorem literalMatchedRegion_succ_subset_of_prob_one_lt_one [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (Z : ℕ → Ω → ℝ) (k : ℕ)
    (hX1 : P.real (X ⁻¹' {1}) < 1) :
    literalMatchedRegion P X Z (k + 1) ⊆ literalMatchedRegion P X Z k := by
  intro ω hω
  rw [mem_literalMatchedRegion_iff, mem_literalMatchedStrata_iff] at hω ⊢
  have hpre_sub :
      covariatePrefix Z (k + 1) ⁻¹' {covariatePrefix Z (k + 1) ω} ⊆
        covariatePrefix Z k ⁻¹' {covariatePrefix Z k ω} := by
    intro ω' hω'
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hω' ⊢
    funext j
    have hj := congrFun hω' j.castSucc
    simpa [covariatePrefix_apply, Fin.val_castSucc] using hj
  have hmono_inter :
      P.real (X ⁻¹' {1} ∩ covariatePrefix Z (k + 1) ⁻¹' {covariatePrefix Z (k + 1) ω}) ≤
        P.real (X ⁻¹' {1} ∩ covariatePrefix Z k ⁻¹' {covariatePrefix Z k ω}) :=
    measureReal_mono (Set.inter_subset_inter_right (X ⁻¹' {1}) hpre_sub)
  have hmono_one :
      P.real (X ⁻¹' {1} ∩ covariatePrefix Z k ⁻¹' {covariatePrefix Z k ω}) ≤
        P.real (X ⁻¹' {1}) :=
    measureReal_mono Set.inter_subset_left
  exact ⟨covariatePrefix_mem_covariateProductRange Z k ω,
    lt_of_lt_of_le hω.2.1 hmono_inter, lt_of_le_of_lt hmono_one hX1⟩

/-- Discrepancy witness for the literal `< 1` inequality: even on a probability space with binary
treatment `X` satisfying `0 < P(X = 1) < 1`, `literalMatchedStrata` can admit a stratum whose
`X = 0` intersection has measure `0`, so `literalMatchedStrata` strictly contains
`matchedStrata`. -/
theorem exists_literalMatchedStrata_notMem_matchedStrata :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℝ) (Z : ℕ → Ω → ℝ) (z : Fin 1 → ℝ),
      IsBinaryRV X ∧ 0 < P.real (X ⁻¹' {1}) ∧ P.real (X ⁻¹' {1}) < 1 ∧
        z ∈ literalMatchedStrata P X Z 1 ∧ z ∉ matchedStrata P X Z 1 := by
  let X : Bool × Bool → ℝ := fun b ↦ if b = (false, false) then 0 else 1
  let Z : ℕ → Bool × Bool → ℝ := fun _ b ↦ if b.1 then 1 else 0
  let z : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨Bool × Bool, inferInstance, uniformPairMeasure, inferInstance, X, Z, z, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro b
    by_cases h : b = (false, false) <;> simp [X, h]
  · have hpre : X ⁻¹' {1} = {(false, true), (true, false), (true, true)} := by
      ext ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp [X]
    rw [hpre]
    have hpos : uniformPairMeasure {(false, true), (true, false), (true, true)} ≠ 0 := by
      intro h0
      have hmem : (true, true) ∈ ({(false, true), (true, false), (true, true)} :
          Set (Bool × Bool)) := by simp
      exact uniformPairMeasure_singleton_ne_zero (true, true)
        (measure_mono_null (Set.singleton_subset_iff.mpr hmem) h0)
    exact lt_of_le_of_ne measureReal_nonneg
      ((measureReal_ne_zero_iff (measure_ne_top _ _)).mpr hpos).symm
  · have hpre : X ⁻¹' {1} = ({(false, false)} : Set (Bool × Bool))ᶜ := by
      ext ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp [X]
    have huniv : uniformPairMeasure.real Set.univ = 1 := by
      simp [measureReal_def, measure_univ]
    rw [hpre, measureReal_compl (measurableSet_singleton _), huniv]
    have hpt : 0 < uniformPairMeasure.real {(false, false)} :=
      lt_of_le_of_ne measureReal_nonneg ((measureReal_ne_zero_iff (measure_ne_top _ _)).mpr
        (uniformPairMeasure_singleton_ne_zero _)).symm
    linarith
  · have hpreZ : covariatePrefix Z 1 ⁻¹' {z} = {(true, false), (true, true)} := by
      ext ⟨b1, b2⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        have h0 := congrFun h 0
        cases b1 <;> cases b2 <;> simp_all [covariatePrefix_apply, Z, z]
      · rintro (h | h) <;> rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩ <;> funext _ <;>
          simp [covariatePrefix_apply, Z, z]
    have hinter : X ⁻¹' {1} ∩ covariatePrefix Z 1 ⁻¹' {z} = {(true, false), (true, true)} := by
      rw [hpreZ]
      ext ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp [X]
    have hr : uniformPairMeasure.real {(true, false), (true, true)} = 1 / 2 := by
      have hdisj : Disjoint ({(true, false)} : Set (Bool × Bool)) {(true, true)} := by simp
      rw [show ({(true, false), (true, true)} : Set (Bool × Bool)) =
          {(true, false)} ∪ {(true, true)} from rfl,
        measureReal_union hdisj (measurableSet_singleton _), measureReal_def, measureReal_def]
      simp [uniformPairMeasure, Measure.dirac_apply']
      norm_num
    rw [mem_literalMatchedStrata_iff, hinter, hr]
    refine ⟨fun _ ↦ ⟨(true, false), by simp [Z, z]⟩, by norm_num, by norm_num⟩
  · intro hz
    rw [mem_matchedStrata_iff] at hz
    have hempty : X ⁻¹' {0} ∩ covariatePrefix Z 1 ⁻¹' {z} = ∅ := by
      ext ⟨b1, b2⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hX0 hZ1
      have h0 := congrFun hZ1 0
      cases b1 <;> cases b2 <;> simp_all [X, Z, z, covariatePrefix_apply]
    rw [hempty, measure_empty] at hz
    exact hz.2.2 rfl

end ExactPairedMatching

end Papers.arxiv_1907_01672
