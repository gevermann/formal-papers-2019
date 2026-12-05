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

public import Papers.arxiv_1907_01672.ThreeVariables
public import Papers.arxiv_1907_01672.SquareSpaceTwoVars

/-!
# Canonical Three-Variable Causal Models on the Square Space

This module formalizes the concrete three-variable geometric constructions on the unit square
probability space `([0,1]^2, \mathcal{B}_2, \mu_2)` (`SquareSpace`, `squareMeasure`) from
Sections 4.3, 4.4, and 4.5 of Irineo Cabreros and John D. Storey, *"Causal models on probability
spaces"* (`arXiv:1907.01672v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_01672.jointOnlyY`, `Papers.arxiv_1907_01672.jointOnlyObs`,
  `Papers.arxiv_1907_01672.jointOnlyOCS`, `Papers.arxiv_1907_01672.jointOnlyRand`:
  four-quadrant potential outcomes exhibiting joint causality without individual causality, their
  three-variable observable causal system, and joint experimental randomization.
* `Papers.arxiv_1907_01672.falselyJointY`, `Papers.arxiv_1907_01672.falselyJointObsY`,
  `Papers.arxiv_1907_01672.falselyJointObs`, `Papers.arxiv_1907_01672.falselyJointOCS`:
  potential outcomes depending only on the second treatment coordinate, separating `IsSetCausal`
  from `IsJointlyCausalOCS` on `SquareSpace`.
* `Papers.arxiv_1907_01672.ternaryBin`, `Papers.arxiv_1907_01672.nonarySubBin`,
  `Papers.arxiv_1907_01672.gridMatchingZ`, `Papers.arxiv_1907_01672.matchedBlindY₀`,
  `Papers.arxiv_1907_01672.matchedBlindY₁`: exact paired matching along nested `3 × 3` and
  `9 × 9` grid partitions (areas `1`, `1 / 3`, `1 / 9`) and a causal potential-outcome pair whose
  effect vanishes inside the `3 × 3` matched region.
* `Papers.arxiv_1907_01672.literalMatchedStrata_ne_matchedStrata_grid`,
  `Papers.arxiv_1907_01672.almostAllTreatedX`, `Papers.arxiv_1907_01672.boundarySplitZ`,
  `Papers.arxiv_1907_01672.literalMatchedRegion_one_eq_empty`,
  `Papers.arxiv_1907_01672.squareMeasure_real_literalMatchedRegion_two`,
  `Papers.arxiv_1907_01672.not_literalMatchedRegion_two_subset_one`: concrete `SquareSpace`
  witnesses comparing `literalMatchedStrata` and `literalMatchedRegion` with `matchedStrata` and
  `matchedRegion`.

## Source correspondence

* Section 4.3 (, Figure 6 ):
  `jointOnlyY`, `contractBinaryZ_jointOnlyY_zero`, `contractBinaryZ_jointOnlyY_one`,
  `contractBinaryX_jointOnlyY_zero`, `contractBinaryX_jointOnlyY_one`,
  `contractBinaryXZ_jointOnlyY`, `not_isCausal_contractBinaryZ_jointOnlyY`,
  `not_isCausal_contractBinaryX_jointOnlyY`, `isBinaryJointlyCausal_jointOnlyY`,
  `isJointlyCausal_jointOnlyY`, `jointOnlyOCS`, `isJointlyCausalOCS_jointOnlyOCS`,
  `isSetCausal_jointOnlyOCS_pair`, `not_isSetCausal_jointOnlyOCS_zero`,
  `not_isSetCausal_jointOnlyOCS_one`.
* Section 4.4 (, Theorem 2 ):
  `jointOnlyRand`, `indepFun_jointOnlyRand`, `condProbLaw_jointOnlyRand_eq_probLaw`,
  `condProbLaw_jointOnlyRand_real_one`.
* Section 4.3 (, Figure 7 ):
  `falselyJointY`, `isCausal_falselyJointY_zero`, `isCausal_falselyJointY_one`,
  `not_isCausal_falselyJointY_X_zero`, `not_isCausal_falselyJointY_X_one`,
  `not_isBinaryJointlyCausal_falselyJointY`, `not_isJointlyCausal_falselyJointY`,
  `falselyJointOCS`, `isSetCausal_falselyJointOCS_pair`,
  `not_isJointlyCausalOCS_falselyJointOCS_pair`.
* Section 4.5 (exact paired matching, Theorem 3 , Figure 8
  ): `ternaryBin`, `nonarySubBin`, `gridMatchingZ`,
  `matchedRegion_grid_zero`, `matchedRegion_grid_one`, `matchedRegion_grid_two`,
  `squareMeasure_real_matchedRegion_grid_zero`, `squareMeasure_real_matchedRegion_grid_one`,
  `squareMeasure_real_matchedRegion_grid_two`, `matchedRegion_grid_two_ssubset_one`,
  `matchedRegion_grid_one_ssubset_zero`, `matchedBlindY₀`, `matchedBlindY₀_def`, `matchedBlindY₁`,
  `eqOn_matchedBlindY_matchedRegion_one`, `avgObservedEffect_cond_matchedRegion_matchedBlind`,
  `isCausal_matchedBlind`, `avgCausalEffect_matchedBlind_ne_zero`.

## Formalization Notes

* Section 4.5 (line 1008 of `arXiv:1907.01672v1`): the displayed formula for `\mathcal{Z}_{1:k}`
  writes `0 < P(X^{-1}(1) \cap \boldsymbol{Z}_{1:k}^{-1}(\boldsymbol{z}_{1:k})) < 1` rather than
  bounding above by `P(\boldsymbol{Z}_{1:k}^{-1}(\boldsymbol{z}_{1:k}))`. On the `3 × 3` grid of
  Figure 8 (`squareX`, `gridMatchingZ`), `literalMatchedStrata_ne_matchedStrata_grid` shows that
  top-row cells satisfy `< 1` with treated probability `1 / 9` while having zero `X = 0` measure,
  giving `literalMatchedRegion` area `2 / 3` rather than `1 / 3`. Moreover, for surjective binary
  `almostAllTreatedX` and `boundarySplitZ` on `SquareSpace`, `literalMatchedRegion` has measure `0`
  at `k = 1` (`literalMatchedRegion_one_eq_empty`) and measure `1` at `k = 2`
  (`squareMeasure_real_literalMatchedRegion_two`), so `not_literalMatchedRegion_two_subset_one`
  witnesses failure of nesting under `< 1` when `P(X = 1) = 1`.
-/

public section

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_1907_01672

/-! ### Helper Measure-Calculation Lemmas on `SquareSpace` -/

section SquareHelpers

private theorem volume_real_Iio_coe {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (volume : Measure unitInterval).real {u : unitInterval | (u : ℝ) < b} = b := by
  let bI : unitInterval := ⟨b, ⟨hb0, hb1⟩⟩
  have hset : {u : unitInterval | (u : ℝ) < b} = Set.Iio bI := by
    ext u; simp [bI, ← Subtype.coe_lt_coe]
  rw [hset, measureReal_def, unitInterval.volume_Iio, ENNReal.toReal_ofReal hb0]
private theorem volume_real_Ici_coe {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (volume : Measure unitInterval).real {u : unitInterval | a ≤ (u : ℝ)} = 1 - a := by
  let aI : unitInterval := ⟨a, ⟨ha0, ha1⟩⟩
  have hset : {u : unitInterval | a ≤ (u : ℝ)} = Set.Ici aI := by
    ext u; simp [aI, ← Subtype.coe_le_coe]
  rw [hset, measureReal_def, unitInterval.volume_Ici, ENNReal.toReal_ofReal (by linarith)]
private theorem volume_real_Ico_coe {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    (volume : Measure unitInterval).real {u : unitInterval | a ≤ (u : ℝ) ∧ (u : ℝ) < b} =
      b - a := by
  let sL : Set unitInterval := {u : unitInterval | (u : ℝ) < a}
  let sM : Set unitInterval := {u : unitInterval | a ≤ (u : ℝ) ∧ (u : ℝ) < b}
  let sR : Set unitInterval := {u : unitInterval | (u : ℝ) < b}
  have hdisj : Disjoint sL sM := Set.disjoint_left.mpr fun _ huL huM ↦ not_lt_of_ge huM.1 huL
  have hmeasM : MeasurableSet sM :=
    (measurableSet_le measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  have hunion : sL ∪ sM = sR := by
    ext u; simp only [Set.mem_union, sL, sM, sR, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ lt_of_lt_of_le h1 hab) And.right,
      fun h ↦ by by_cases ha : (u : ℝ) < a <;> [exact Or.inl ha; exact Or.inr ⟨not_lt.mp ha, h⟩]⟩
  have hadd : (volume : Measure unitInterval).real sL +
      (volume : Measure unitInterval).real sM = (volume : Measure unitInterval).real sR := by
    rw [← measureReal_union hdisj hmeasM, hunion]
  rw [volume_real_Iio_coe ha0 (hab.trans hb1), volume_real_Iio_coe (ha0.trans hab) hb1] at hadd
  linarith
private theorem squareMeasure_real_rect (A B : Set unitInterval) :
    squareMeasure.real (A ×ˢ B) =
      (volume : Measure unitInterval).real A * (volume : Measure unitInterval).real B := by
  rw [measureReal_def, squareMeasure_def, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def]
private theorem range_squareX : Set.range squareX = ({0, 1} : Set ℝ) := by
  simpa using range_squareObs_zero
private theorem range_squareProdY : Set.range squareProdY = ({0, 1} : Set ℝ) := by
  refine Set.Subset.antisymm isBinaryRV_squareProdY.range_subset fun y hy ↦ ?_
  rcases hy with rfl | rfl
  · have hnot : ((1, 1) : SquareSpace) ∉ leftHalf := by rw [mem_leftHalf_iff]; norm_num
    exact ⟨(1, 1), by rw [squareProdY_def, Set.indicator_of_notMem hnot]⟩
  · have hmem : ((0, 0) : SquareSpace) ∈ leftHalf := by rw [mem_leftHalf_iff]; norm_num
    exact ⟨(0, 0), by rw [squareProdY_def, Set.indicator_of_mem hmem]; rfl⟩
private theorem squareMeasure_real_quadrant {a b : ℝ}
    (ha : squareMeasure.real (squareX ⁻¹' {a}) = 1 / 2)
    (hb : squareMeasure.real (squareProdY ⁻¹' {b}) = 1 / 2) :
    squareMeasure.real (squareX ⁻¹' {a} ∩ squareProdY ⁻¹' {b}) = 1 / 4 := by
  have hind := (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp
    indepFun_squareX_squareProdY) {a} {b} (measurableSet_singleton a) (measurableSet_singleton b)
  rw [measureReal_def, hind, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ha, hb]
  norm_num

/-- Area of the top-left quadrant `upperHalf ∩ leftHalf` in `SquareSpace` is `1 / 4`. -/
theorem squareMeasure_real_upperHalf_inter_leftHalf :
    squareMeasure.real (upperHalf ∩ leftHalf) = 1 / 4 := by
  rw [← squareX_preimage_one, ← squareProdY_preimage_one]
  exact squareMeasure_real_quadrant (by rw [squareX_preimage_one, squareMeasure_real_upperHalf])
    (by rw [squareProdY_preimage_one, squareMeasure_real_leftHalf])

/-- Area of the top-right quadrant `upperHalf ∩ leftHalfᶜ` in `SquareSpace` is `1 / 4`. -/
theorem squareMeasure_real_upperHalf_inter_leftHalf_compl :
    squareMeasure.real (upperHalf ∩ leftHalfᶜ) = 1 / 4 := by
  rw [← squareX_preimage_one, ← squareProdY_preimage_zero]
  exact squareMeasure_real_quadrant (by rw [squareX_preimage_one, squareMeasure_real_upperHalf])
    (by rw [squareProdY_preimage_zero, squareMeasure_real_leftHalf_compl])

/-- Area of the bottom-left quadrant `upperHalfᶜ ∩ leftHalf` in `SquareSpace` is `1 / 4`. -/
theorem squareMeasure_real_upperHalf_compl_inter_leftHalf :
    squareMeasure.real (upperHalfᶜ ∩ leftHalf) = 1 / 4 := by
  rw [← squareX_preimage_zero, ← squareProdY_preimage_one]
  exact squareMeasure_real_quadrant
    (by rw [squareX_preimage_zero, squareMeasure_real_upperHalf_compl])
    (by rw [squareProdY_preimage_one, squareMeasure_real_leftHalf])

/-- Area of the bottom-right quadrant `upperHalfᶜ ∩ leftHalfᶜ` in `SquareSpace` is `1 / 4`. -/
theorem squareMeasure_real_upperHalf_compl_inter_leftHalf_compl :
    squareMeasure.real (upperHalfᶜ ∩ leftHalfᶜ) = 1 / 4 := by
  rw [← squareX_preimage_zero, ← squareProdY_preimage_zero]
  exact squareMeasure_real_quadrant
    (by rw [squareX_preimage_zero, squareMeasure_real_upperHalf_compl])
    (by rw [squareProdY_preimage_zero, squareMeasure_real_leftHalf_compl])

private noncomputable def pairAssignXZ (X : Fin 3 → SquareSpace → ℝ) (h0X : X 0 = squareX)
    (h1X : X 1 = squareProdY) (bx bz : Bool) :
    PartialAssignment X ({0, 1} : Set (Fin 3)) := fun j ↦
  if h0 : j.1 = 0 then
    ⟨if bx then 1 else 0, by rw [h0, h0X, range_squareX]; cases bx <;> simp⟩
  else
    ⟨if bz then 1 else 0, by
      have h1 : j.1 = 1 := j.2.elim (fun hj ↦ False.elim (h0 hj)) Set.mem_singleton_iff.mp
      rw [h1, h1X, range_squareProdY]; cases bz <;> simp⟩

private noncomputable def mkSquareThreeOCS (X : Fin 3 → SquareSpace → ℝ) (h0X : X 0 = squareX)
    (h1X : X 1 = squareProdY) (Y : ℝ × ℝ → SquareSpace → ℝ) (hY : ∀ xz, Measurable (Y xz))
    (hcons : ∀ ω, Y (squareX ω, squareProdY ω) ω = X 2 ω) : ObservableCausalSystem X where
  complete i x ω := match i with
    | ⟨0, _⟩ => (x 0 : ℝ)
    | ⟨1, _⟩ => (x 1 : ℝ)
    | ⟨2, _⟩ => Y ((x 0 : ℝ), (x 1 : ℝ)) ω
  measurable_complete i x := by
    fin_cases i
    · exact measurable_const
    · exact measurable_const
    · exact hY ((x 0 : ℝ), (x 1 : ℝ))
  obs_consistent ω x hx i := by
    have hall := (fullIndicator_eq_one_iff X x ω).mp hx
    have hx0 : squareX ω = (x 0 : ℝ) := h0X ▸ hall 0
    have hx1 : squareProdY ω = (x 1 : ℝ) := h1X ▸ hall 1
    have hx2 : X 2 ω = (x 2 : ℝ) := hall 2
    fin_cases i
    · rfl
    · rfl
    · change Y ((x 0 : ℝ), (x 1 : ℝ)) ω = (x 2 : ℝ)
      rw [← hx0, ← hx1, hcons, hx2]

private theorem mkSquareThreeOCS_partialOutcome_pair (X : Fin 3 → SquareSpace → ℝ)
    (h0X : X 0 = squareX) (h1X : X 1 = squareProdY) (Y : ℝ × ℝ → SquareSpace → ℝ)
    (hY : ∀ xz, Measurable (Y xz)) (hcons : ∀ ω, Y (squareX ω, squareProdY ω) ω = X 2 ω)
    (xS : PartialAssignment X ({0, 1} : Set (Fin 3))) :
    (mkSquareThreeOCS X h0X h1X Y hY hcons).partialOutcome 2 ({0, 1} : Set (Fin 3)) xS =
      Y ((xS ⟨0, Set.mem_insert 0 _⟩ : ℝ), (xS ⟨1, Set.mem_insert_of_mem 0 rfl⟩ : ℝ)) := by
  funext ω
  have h0 : (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := Set.mem_insert 0 _
  have h1 : (1 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := Set.mem_insert_of_mem 0 rfl
  rw [partialOutcome_apply_eq_complete]
  change Y
      (((mergeComplement xS (obsPartialAssignment X ({0, 1} : Set (Fin 3))ᶜ ω) 0 : _) : ℝ),
       ((mergeComplement xS (obsPartialAssignment X ({0, 1} : Set (Fin 3))ᶜ ω) 1 : _) : ℝ)) ω = _
  rw [mergeComplement_of_mem _ _ h0, mergeComplement_of_mem _ _ h1]

end SquareHelpers

/-! ### Pure Joint Causality Without Individual Causality on `SquareSpace` -/

section PureJointCausality

/-- Four-quadrant doubly indexed potential outcomes on `SquareSpace` for treatments `squareX` and
`squareProdY`, assigning `1` to the quadrant where `squareX = 1 - xz.1` and
`squareProdY = 1 - xz.2`, and `0` elsewhere. -/
noncomputable def jointOnlyY (xz : ℝ × ℝ) (ω : SquareSpace) : ℝ :=
  eventIndicator squareX (1 - xz.1) ω * eventIndicator squareProdY (1 - xz.2) ω

/-- Unfolding identity for `jointOnlyY`. -/
theorem jointOnlyY_def (xz : ℝ × ℝ) (ω : SquareSpace) :
    jointOnlyY xz ω =
      eventIndicator squareX (1 - xz.1) ω * eventIndicator squareProdY (1 - xz.2) ω := by rfl

/-- Pointwise evaluation of `jointOnlyY`. -/
@[simp, grind =] theorem jointOnlyY_apply (xz : ℝ × ℝ) (ω : SquareSpace) :
    jointOnlyY xz ω =
      eventIndicator squareX (1 - xz.1) ω * eventIndicator squareProdY (1 - xz.2) ω := by rfl

/-- Measurability of `jointOnlyY xz` for every treatment pair `xz`. -/
theorem measurable_jointOnlyY (xz : ℝ × ℝ) : Measurable (jointOnlyY xz) :=
  (measurable_eventIndicator measurable_squareX (1 - xz.1)).mul
    (measurable_eventIndicator measurable_squareProdY (1 - xz.2))

/-- Every potential outcome `jointOnlyY xz` is binary `{0, 1}`-valued. -/
theorem isBinaryRV_jointOnlyY (xz : ℝ × ℝ) : IsBinaryRV (jointOnlyY xz) := fun ω ↦ by
  rw [jointOnlyY_apply]
  rcases eventIndicator_isBinaryRV squareX (1 - xz.1) ω with hx | hx <;>
    rcases eventIndicator_isBinaryRV squareProdY (1 - xz.2) ω with hz | hz <;> simp [hx, hz]

private theorem jointOnlyY_preimage_one_eq (a b : ℝ) :
    jointOnlyY (a, b) ⁻¹' {1} = squareX ⁻¹' {1 - a} ∩ squareProdY ⁻¹' {1 - b} := by
  ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, jointOnlyY_apply]
  by_cases ha : squareX ω = 1 - a <;> by_cases hb : squareProdY ω = 1 - b <;> simp [ha, hb]

/-- The `1`-fiber of `jointOnlyY (0, 0)` is the top-left quadrant `upperHalf ∩ leftHalf`. -/
@[simp, grind =] theorem jointOnlyY_zero_zero_preimage_one :
    jointOnlyY (0, 0) ⁻¹' {1} = upperHalf ∩ leftHalf := by
  rw [jointOnlyY_preimage_one_eq, sub_zero, squareX_preimage_one, squareProdY_preimage_one]

/-- The `1`-fiber of `jointOnlyY (0, 1)` is the top-right quadrant `upperHalf ∩ leftHalfᶜ`. -/
@[simp, grind =] theorem jointOnlyY_zero_one_preimage_one :
    jointOnlyY (0, 1) ⁻¹' {1} = upperHalf ∩ leftHalfᶜ := by
  rw [jointOnlyY_preimage_one_eq, sub_zero, sub_self, squareX_preimage_one,
    squareProdY_preimage_zero]

/-- The `1`-fiber of `jointOnlyY (1, 0)` is the bottom-left quadrant `upperHalfᶜ ∩ leftHalf`. -/
@[simp, grind =] theorem jointOnlyY_one_zero_preimage_one :
    jointOnlyY (1, 0) ⁻¹' {1} = upperHalfᶜ ∩ leftHalf := by
  rw [jointOnlyY_preimage_one_eq, sub_self, sub_zero, squareX_preimage_zero,
    squareProdY_preimage_one]

/-- The `1`-fiber of `jointOnlyY (1, 1)` is the bottom-right quadrant `upperHalfᶜ ∩ leftHalfᶜ`. -/
@[simp, grind =] theorem jointOnlyY_one_one_preimage_one :
    jointOnlyY (1, 1) ⁻¹' {1} = upperHalfᶜ ∩ leftHalfᶜ := by
  rw [jointOnlyY_preimage_one_eq, sub_self, squareX_preimage_zero, squareProdY_preimage_zero]

/-- Each binary quadrant potential outcome `jointOnlyY (x, z)` for `x, z ∈ {0, 1}` assigns
probability `1 / 4` to `1` under `squareMeasure`. -/
theorem squareMeasure_real_jointOnlyY_preimage_one {x z : ℝ}
    (hx : x ∈ ({0, 1} : Set ℝ)) (hz : z ∈ ({0, 1} : Set ℝ)) :
    squareMeasure.real (jointOnlyY (x, z) ⁻¹' {1}) = 1 / 4 := by
  rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
  · rw [jointOnlyY_zero_zero_preimage_one, squareMeasure_real_upperHalf_inter_leftHalf]
  · rw [jointOnlyY_zero_one_preimage_one, squareMeasure_real_upperHalf_inter_leftHalf_compl]
  · rw [jointOnlyY_one_zero_preimage_one, squareMeasure_real_upperHalf_compl_inter_leftHalf]
  · rw [jointOnlyY_one_one_preimage_one, squareMeasure_real_upperHalf_compl_inter_leftHalf_compl]

/-- At every point of `SquareSpace`, the four binary potential outcomes `jointOnlyY (x, z)` sum to
`1`, so exactly one of the four equals `1` and the other three equal `0`. -/
theorem sum_jointOnlyY_eq_one (ω : SquareSpace) :
    jointOnlyY (0, 0) ω + jointOnlyY (0, 1) ω + jointOnlyY (1, 0) ω + jointOnlyY (1, 1) ω = 1 := by
  have hx := isBinaryRV_squareX.eventIndicator_zero_add_one ω
  have hz := isBinaryRV_squareProdY.eventIndicator_zero_add_one ω
  simp only [jointOnlyY_apply, sub_zero, sub_self]
  linear_combination (eventIndicator squareProdY 0 ω + eventIndicator squareProdY 1 ω) * hx + hz

private theorem eventIndicator_zero_mul_one {X : SquareSpace → ℝ} (ω : SquareSpace) :
    eventIndicator X 0 ω * eventIndicator X 1 ω = 0 := by
  by_cases h0 : X ω = 0
  · rw [eventIndicator_of_ne (by linarith : X ω ≠ 1), mul_zero]
  · rw [eventIndicator_of_ne h0, zero_mul]

private theorem contractBinaryZ_jointOnlyY_eq_zero (x : ℝ) :
    contractBinaryZ squareProdY jointOnlyY x = 0 := by
  funext ω
  rw [contractBinaryZ_apply, jointOnlyY_apply, jointOnlyY_apply, Pi.zero_apply, sub_zero, sub_self]
  linear_combination 2 * eventIndicator squareX (1 - x) ω *
    eventIndicator_zero_mul_one (X := squareProdY) ω

private theorem contractBinaryX_jointOnlyY_eq_zero (z : ℝ) :
    contractBinaryX squareX jointOnlyY z = 0 := by
  funext ω
  rw [contractBinaryX_apply, jointOnlyY_apply, jointOnlyY_apply, Pi.zero_apply, sub_zero, sub_self]
  linear_combination 2 * eventIndicator squareProdY (1 - z) ω *
    eventIndicator_zero_mul_one (X := squareX) ω

/-- Contracting `jointOnlyY` over `squareProdY` at `x = 0` vanishes everywhere on `SquareSpace`. -/
@[simp, grind =] theorem contractBinaryZ_jointOnlyY_zero :
    contractBinaryZ squareProdY jointOnlyY 0 = 0 := contractBinaryZ_jointOnlyY_eq_zero 0

/-- Contracting `jointOnlyY` over `squareProdY` at `x = 1` vanishes everywhere on `SquareSpace`. -/
@[simp, grind =] theorem contractBinaryZ_jointOnlyY_one :
    contractBinaryZ squareProdY jointOnlyY 1 = 0 := contractBinaryZ_jointOnlyY_eq_zero 1

/-- Contracting `jointOnlyY` over `squareX` at `z = 0` vanishes everywhere on `SquareSpace`. -/
@[simp, grind =] theorem contractBinaryX_jointOnlyY_zero :
    contractBinaryX squareX jointOnlyY 0 = 0 := contractBinaryX_jointOnlyY_eq_zero 0

/-- Contracting `jointOnlyY` over `squareX` at `z = 1` vanishes everywhere on `SquareSpace`. -/
@[simp, grind =] theorem contractBinaryX_jointOnlyY_one :
    contractBinaryX squareX jointOnlyY 1 = 0 := contractBinaryX_jointOnlyY_eq_zero 1

/-- Doubly contracting `jointOnlyY` over both `squareX` and `squareProdY` yields `Y ≡ 0`. -/
@[simp, grind =] theorem contractBinaryXZ_jointOnlyY :
    contractBinaryXZ squareX squareProdY jointOnlyY = 0 := by
  funext ω
  rw [← switchedOutcome_contractBinaryZ_eq_contractBinaryXZ, contractBinaryZ_jointOnlyY_zero,
    contractBinaryZ_jointOnlyY_one, switchedOutcome_apply]; simp

/-- `squareX` is not individually causal for `Y` under `jointOnlyY`. -/
theorem not_isCausal_contractBinaryZ_jointOnlyY :
    ¬ IsCausal squareMeasure (contractBinaryZ squareProdY jointOnlyY 0)
        (contractBinaryZ squareProdY jointOnlyY 1) := by
  rw [contractBinaryZ_jointOnlyY_zero, contractBinaryZ_jointOnlyY_one]
  exact not_isCausal_self squareMeasure 0

/-- `squareProdY` is not individually causal for `Y` under `jointOnlyY`. -/
theorem not_isCausal_contractBinaryX_jointOnlyY :
    ¬ IsCausal squareMeasure (contractBinaryX squareX jointOnlyY 0)
        (contractBinaryX squareX jointOnlyY 1) := by
  rw [contractBinaryX_jointOnlyY_zero, contractBinaryX_jointOnlyY_one]
  exact not_isCausal_self squareMeasure 0

private theorem isCausal_jointOnlyY_zero_zero_of_zero_on_tl {xz : ℝ × ℝ}
    (h0 : ∀ ω ∈ upperHalf ∩ leftHalf, jointOnlyY xz ω = 0) :
    IsCausal squareMeasure (jointOnlyY (0, 0)) (jointOnlyY xz) := by
  rw [isCausal_iff]
  refine ⟨upperHalf ∩ leftHalf, measurableSet_upperHalf.inter measurableSet_leftHalf, fun h ↦ ?_,
    fun ω hω ↦ ?_⟩
  · have hr : squareMeasure.real (upperHalf ∩ leftHalf) = 0 := by
      rw [measureReal_def, h, ENNReal.toReal_zero]
    rw [squareMeasure_real_upperHalf_inter_leftHalf] at hr; norm_num at hr
  · have h1 : jointOnlyY (0, 0) ω = 1 := by
      rwa [← Set.mem_singleton_iff, ← Set.mem_preimage, jointOnlyY_zero_zero_preimage_one]
    rw [h1, h0 ω hω]; exact one_ne_zero

/-- Fixing `X = 0`, `squareProdY` is causal for `jointOnlyY (0, ·)` under `squareMeasure`. -/
theorem isCausal_jointOnlyY_zero_Z :
    IsCausal squareMeasure (jointOnlyY (0, 0)) (jointOnlyY (0, 1)) :=
  isCausal_jointOnlyY_zero_zero_of_zero_on_tl fun ω hω ↦ by
    have hL : ω ∈ leftHalf := hω.2
    rw [← squareProdY_preimage_one, Set.mem_preimage, Set.mem_singleton_iff] at hL
    rw [jointOnlyY_apply, sub_self, eventIndicator_of_ne (by linarith : squareProdY ω ≠ 0),
      mul_zero]

/-- Fixing `Z = 0`, `squareX` is causal for `jointOnlyY (·, 0)` under `squareMeasure`. -/
theorem isCausal_jointOnlyY_X_zero :
    IsCausal squareMeasure (jointOnlyY (0, 0)) (jointOnlyY (1, 0)) :=
  isCausal_jointOnlyY_zero_zero_of_zero_on_tl fun ω hω ↦ by
    have hU : ω ∈ upperHalf := hω.1
    rw [← squareX_preimage_one, Set.mem_preimage, Set.mem_singleton_iff] at hU
    rw [jointOnlyY_apply, sub_self, eventIndicator_of_ne (by linarith : squareX ω ≠ 0), zero_mul]

/-- `jointOnlyY` satisfies binary joint causality `IsBinaryJointlyCausal` under `squareMeasure`. -/
theorem isBinaryJointlyCausal_jointOnlyY : IsBinaryJointlyCausal squareMeasure jointOnlyY := by
  rw [isBinaryJointlyCausal_iff]
  exact ⟨⟨0, Set.mem_insert 0 _, isCausal_jointOnlyY_zero_Z⟩,
    ⟨0, Set.mem_insert 0 _, isCausal_jointOnlyY_X_zero⟩⟩

/-- `squareX` and `squareProdY` are jointly causal (`IsJointlyCausal`) for `jointOnlyY`. -/
theorem isJointlyCausal_jointOnlyY :
    IsJointlyCausal squareMeasure squareX squareProdY jointOnlyY := by
  rw [isJointlyCausal_iff_isBinaryJointlyCausal range_squareX range_squareProdY]
  exact isBinaryJointlyCausal_jointOnlyY

/-- Three-variable observable family `![squareX, squareProdY, 0]` on `SquareSpace` realizing
`jointOnlyY` with identically zero observed third variable. -/
noncomputable def jointOnlyObs : Fin 3 → SquareSpace → ℝ := ![squareX, squareProdY, 0]

/-- Unfolding identity for `jointOnlyObs`. -/
theorem jointOnlyObs_def : jointOnlyObs = ![squareX, squareProdY, 0] := by rfl

/-- Evaluates `jointOnlyObs` at index `0` as `squareX`. -/
@[simp, grind =] theorem jointOnlyObs_zero : jointOnlyObs 0 = squareX := by rfl
/-- Evaluates `jointOnlyObs` at index `1` as `squareProdY`. -/
@[simp, grind =] theorem jointOnlyObs_one : jointOnlyObs 1 = squareProdY := by rfl
/-- Evaluates `jointOnlyObs` at index `2` as `0`. -/
@[simp, grind =] theorem jointOnlyObs_two : jointOnlyObs 2 = 0 := by rfl

/-- Concrete three-variable `ObservableCausalSystem` on `SquareSpace` for `jointOnlyObs` whose
complete potential outcomes at index `2` are given directly by `jointOnlyY`. -/
noncomputable def jointOnlyOCS : ObservableCausalSystem jointOnlyObs :=
  mkSquareThreeOCS jointOnlyObs jointOnlyObs_zero jointOnlyObs_one jointOnlyY measurable_jointOnlyY
    fun ω ↦ by
      rw [jointOnlyY_apply, jointOnlyObs_two, Pi.zero_apply]
      have hne : squareX ω ≠ 1 - squareX ω := by
        rcases isBinaryRV_squareX ω with h0 | h1 <;> linarith
      rw [eventIndicator_of_ne hne, zero_mul]

/-- In `jointOnlyOCS`, `{0, 1}` is jointly causal (`IsJointlyCausalOCS`) for variable `2` under
`squareMeasure`. -/
theorem isJointlyCausalOCS_jointOnlyOCS :
    IsJointlyCausalOCS squareMeasure jointOnlyOCS ({0, 1} : Set (Fin 3)) 2 := by
  let a := pairAssignXZ jointOnlyObs jointOnlyObs_zero jointOnlyObs_one
  rw [isJointlyCausalOCS_iff]
  intro s hs
  rcases hs with rfl | hs1
  · refine ⟨a false false, a true false, fun t ht ↦ ?_, ?_⟩
    · have ht1 : t.1 = 1 := t.2.elim (fun h0 ↦ False.elim (ht h0)) Set.mem_singleton_iff.mp
      have hteq : t = ⟨1, Set.mem_insert_of_mem 0 rfl⟩ := Subtype.ext ht1
      subst hteq; rfl
    · dsimp only [jointOnlyOCS]
      rw [mkSquareThreeOCS_partialOutcome_pair, mkSquareThreeOCS_partialOutcome_pair]
      simpa [a, pairAssignXZ] using isCausal_jointOnlyY_X_zero
  · have hs_eq : s = 1 := Set.mem_singleton_iff.mp hs1
    subst hs_eq
    refine ⟨a false false, a false true, fun t ht ↦ ?_, ?_⟩
    · have ht0 : t.1 = 0 := t.2.elim id fun h1 ↦ False.elim (ht (Set.mem_singleton_iff.mp h1))
      have hteq : t = ⟨0, Set.mem_insert 0 _⟩ := Subtype.ext ht0
      subst hteq; rfl
    · dsimp only [jointOnlyOCS]
      rw [mkSquareThreeOCS_partialOutcome_pair, mkSquareThreeOCS_partialOutcome_pair]
      simpa [a, pairAssignXZ] using isCausal_jointOnlyY_zero_Z

/-- In `jointOnlyOCS`, `{0, 1}` is set-causal (`IsSetCausal`) for variable `2`. -/
theorem isSetCausal_jointOnlyOCS_pair :
    IsSetCausal squareMeasure jointOnlyOCS ({0, 1} : Set (Fin 3)) 2 :=
  isJointlyCausalOCS_jointOnlyOCS.isSetCausal ⟨0, Set.mem_insert 0 _⟩

private theorem not_isSetCausal_of_zero {S : Set (Fin 3)}
    (hzero : ∀ xS : PartialAssignment jointOnlyObs S, jointOnlyOCS.partialOutcome 2 S xS = 0) :
    ¬ IsSetCausal squareMeasure jointOnlyOCS S 2 := by
  rw [isSetCausal_iff]
  rintro ⟨x₁, x₂, _, F, _, hPF, hdiff⟩
  rw [hzero x₁, hzero x₂] at hdiff
  have hF : F = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ hdiff ω hω rfl
  exact hPF (by simp [hF])

/-- In `jointOnlyOCS`, singleton `{0}` is not set-causal for variable `2` under `squareMeasure`. -/
theorem not_isSetCausal_jointOnlyOCS_zero :
    ¬ IsSetCausal squareMeasure jointOnlyOCS ({0} : Set (Fin 3)) 2 := by
  refine not_isSetCausal_of_zero fun xS ↦ funext fun ω ↦ ?_
  have h0 : (0 : Fin 3) ∈ ({0} : Set (Fin 3)) := Set.mem_singleton 0
  have h1 : (1 : Fin 3) ∉ ({0} : Set (Fin 3)) := by decide
  rw [partialOutcome_apply_eq_complete]
  change jointOnlyY
      (((mergeComplement xS (obsPartialAssignment jointOnlyObs ({0} : Set _)ᶜ ω) 0 : _) : ℝ),
       ((mergeComplement xS (obsPartialAssignment jointOnlyObs ({0} : Set _)ᶜ ω) 1 : _) : ℝ)) ω = 0
  rw [mergeComplement_of_mem _ _ h0, mergeComplement_of_notMem _ _ h1,
    coe_obsPartialAssignment_apply, jointOnlyObs_one,
    ← contractOverZ_apply_eq squareProdY jointOnlyY,
    ← contractBinaryZ_eq_contractOverZ isBinaryRV_squareProdY,
    contractBinaryZ_jointOnlyY_eq_zero]; rfl

/-- In `jointOnlyOCS`, singleton `{1}` is not set-causal for variable `2` under `squareMeasure`. -/
theorem not_isSetCausal_jointOnlyOCS_one :
    ¬ IsSetCausal squareMeasure jointOnlyOCS ({1} : Set (Fin 3)) 2 := by
  refine not_isSetCausal_of_zero fun xS ↦ funext fun ω ↦ ?_
  have h0 : (0 : Fin 3) ∉ ({1} : Set (Fin 3)) := by decide
  have h1 : (1 : Fin 3) ∈ ({1} : Set (Fin 3)) := Set.mem_singleton 1
  rw [partialOutcome_apply_eq_complete]
  change jointOnlyY
      (((mergeComplement xS (obsPartialAssignment jointOnlyObs ({1} : Set _)ᶜ ω) 0 : _) : ℝ),
       ((mergeComplement xS (obsPartialAssignment jointOnlyObs ({1} : Set _)ᶜ ω) 1 : _) : ℝ)) ω = 0
  rw [mergeComplement_of_notMem _ _ h0, mergeComplement_of_mem _ _ h1,
    coe_obsPartialAssignment_apply, jointOnlyObs_zero,
    ← contractOverX_apply_eq squareX jointOnlyY,
    ← contractBinaryX_eq_contractOverX isBinaryRV_squareX,
    contractBinaryX_jointOnlyY_eq_zero]; rfl

private theorem unitCoinRV_mem_finset (u : unitInterval) : unitCoinRV u ∈ ({0, 1} : Finset ℝ) := by
  rcases isBinaryRV_unitCoinRV u with h | h <;> simp [h]
private theorem volume_real_unitCoinRV_pos :
    ∀ x ∈ ({0, 1} : Finset ℝ), 0 < (volume : Measure unitInterval).real (unitCoinRV ⁻¹' {x}) := by
  intro x hx; rcases Finset.mem_insert.mp hx with rfl | h1 <;>
    [rw [volume_real_unitCoinRV_zero]; rw [Finset.mem_singleton.mp h1, volume_real_unitCoinRV_one]]
    <;> norm_num
private theorem volume_real_unitCoinRV_lt_one :
    ∀ x ∈ ({0, 1} : Finset ℝ), (volume : Measure unitInterval).real (unitCoinRV ⁻¹' {x}) < 1 := by
  intro x hx; rcases Finset.mem_insert.mp hx with rfl | h1 <;>
    [rw [volume_real_unitCoinRV_zero]; rw [Finset.mem_singleton.mp h1, volume_real_unitCoinRV_one]]
    <;> norm_num

/-- Joint experimental randomization of `jointOnlyY` on
`SquareSpace × (unitInterval × unitInterval)` driven by two independent `unitCoinRV` randomizers. -/
noncomputable def jointOnlyRand :
    BinaryJointRandomization squareMeasure
      ((volume : Measure unitInterval).prod (volume : Measure unitInterval)) :=
  JointRandomization.ofIndependent squareMeasure (volume : Measure unitInterval)
    (volume : Measure unitInterval) {0, 1} {0, 1} jointOnlyY unitCoinRV unitCoinRV
    (fun x _ z _ ↦ measurable_jointOnlyY (x, z)) measurable_unitCoinRV measurable_unitCoinRV
    unitCoinRV_mem_finset unitCoinRV_mem_finset volume_real_unitCoinRV_pos
    volume_real_unitCoinRV_lt_one volume_real_unitCoinRV_pos volume_real_unitCoinRV_lt_one

/-- In `jointOnlyRand`, `randX` and `randZ` are independent under `prodMeasure`. -/
theorem indepFun_jointOnlyRand :
    ProbabilityTheory.IndepFun jointOnlyRand.randX jointOnlyRand.randZ
      jointOnlyRand.prodMeasure :=
  JointRandomization.ofIndependent_indepFun squareMeasure (volume : Measure unitInterval)
    (volume : Measure unitInterval) {0, 1} {0, 1} jointOnlyY unitCoinRV unitCoinRV
    (fun x _ z _ ↦ measurable_jointOnlyY (x, z)) measurable_unitCoinRV measurable_unitCoinRV
    unitCoinRV_mem_finset unitCoinRV_mem_finset volume_real_unitCoinRV_pos
    volume_real_unitCoinRV_lt_one volume_real_unitCoinRV_pos volume_real_unitCoinRV_lt_one

/-- Conditioning `jointOnlyRand.randY` on `(randX, randZ) = xz` for any
`xz ∈ ({0, 1} : Set ℝ) ×ˢ ({0, 1} : Set ℝ)` recovers `probLaw squareMeasure (jointOnlyY xz)`. -/
theorem condProbLaw_jointOnlyRand_eq_probLaw {xz : ℝ × ℝ}
    (hxz : xz ∈ ({0, 1} : Set ℝ) ×ˢ ({0, 1} : Set ℝ)) :
    condProbLaw jointOnlyRand.prodMeasure
        (fun p ↦ (jointOnlyRand.randX p, jointOnlyRand.randZ p)) xz jointOnlyRand.randY =
      probLaw squareMeasure (jointOnlyY xz) := by
  rcases xz with ⟨x, z⟩
  exact jointOnlyRand.condProbLaw_randY_eq_probLaw (by simpa using hxz.1) (by simpa using hxz.2)

/-- Under `jointOnlyRand`, each conditional distribution given
`xz ∈ ({0, 1} : Set ℝ) ×ˢ ({0, 1} : Set ℝ)` assigns probability `1 / 4` to `1`. -/
theorem condProbLaw_jointOnlyRand_real_one {xz : ℝ × ℝ}
    (hxz : xz ∈ ({0, 1} : Set ℝ) ×ˢ ({0, 1} : Set ℝ)) :
    (condProbLaw jointOnlyRand.prodMeasure
        (fun p ↦ (jointOnlyRand.randX p, jointOnlyRand.randZ p)) xz jointOnlyRand.randY).real
        {1} = 1 / 4 := by
  rw [condProbLaw_jointOnlyRand_eq_probLaw hxz,
    probLaw_real_apply (measurable_jointOnlyY xz) (measurableSet_singleton 1)]
  exact squareMeasure_real_jointOnlyY_preimage_one hxz.1 hxz.2

end PureJointCausality

/-! ### Redundant Variable and Non-Joint Causality on `SquareSpace` -/

section FalselyJointCausality

/-- Doubly indexed potential outcomes on `SquareSpace` depending solely on `xz.2`: equal to
`squareX` (`upperHalf.indicator 1`) when `xz.2 = 0` and `(upperHalfᶜ).indicator 1` otherwise. -/
noncomputable def falselyJointY (xz : ℝ × ℝ) (ω : SquareSpace) : ℝ :=
  if xz.2 = 0 then squareX ω else (upperHalfᶜ : Set SquareSpace).indicator 1 ω

/-- Unfolding identity for `falselyJointY`. -/
theorem falselyJointY_def (xz : ℝ × ℝ) (ω : SquareSpace) :
    falselyJointY xz ω =
      if xz.2 = 0 then squareX ω else (upperHalfᶜ : Set SquareSpace).indicator 1 ω := by rfl

/-- Pointwise evaluation of `falselyJointY`. -/
@[simp, grind =] theorem falselyJointY_apply (xz : ℝ × ℝ) (ω : SquareSpace) :
    falselyJointY xz ω =
      if xz.2 = 0 then squareX ω else (upperHalfᶜ : Set SquareSpace).indicator 1 ω := by rfl

/-- Equivalence of `falselyJointY` with its indicator-sum representation for `z ∈ {0, 1}`. -/
theorem falselyJointY_eq_indicator_sum {x z : ℝ} (hz : z ∈ ({0, 1} : Set ℝ)) (ω : SquareSpace) :
    falselyJointY (x, z) ω =
      eventIndicator (fun _ : SquareSpace ↦ z) 0 ω * squareX ω +
        eventIndicator (fun _ : SquareSpace ↦ z) 1 ω *
          (upperHalfᶜ : Set SquareSpace).indicator 1 ω := by
  rcases hz with rfl | rfl <;> simp [falselyJointY_apply]

/-- `falselyJointY (x, z)` is independent of its first treatment coordinate `x`. -/
theorem falselyJointY_indep_fst (x₁ x₂ z : ℝ) :
    falselyJointY (x₁, z) = falselyJointY (x₂, z) := by rfl
/-- Measurability of `falselyJointY xz` for every `xz : ℝ × ℝ`. -/
theorem measurable_falselyJointY (xz : ℝ × ℝ) : Measurable (falselyJointY xz) := by
  by_cases hz : xz.2 = 0
  · have heq : falselyJointY xz = squareX := funext fun ω ↦ by rw [falselyJointY_apply]; simp [hz]
    rw [heq]; exact measurable_squareX
  · have heq : falselyJointY xz = (upperHalfᶜ : Set SquareSpace).indicator 1 := funext fun ω ↦ by
      rw [falselyJointY_apply]; simp [hz]
    rw [heq]; exact measurable_const.indicator measurableSet_upperHalf.compl
/-- Every `falselyJointY xz` is binary `{0, 1}`-valued on `SquareSpace`. -/
theorem isBinaryRV_falselyJointY (xz : ℝ × ℝ) : IsBinaryRV (falselyJointY xz) := fun ω ↦ by
  rw [falselyJointY_apply]; split_ifs
  · exact isBinaryRV_squareX ω
  · by_cases h : ω ∈ upperHalfᶜ <;>
      [exact Or.inr (Set.indicator_of_mem h _); exact Or.inl (Set.indicator_of_notMem h _)]

/-- For any `x : ℝ`, `falselyJointY (x, 0)` and `falselyJointY (x, 1)` differ everywhere on
`SquareSpace`. -/
theorem falselyJointY_zero_ne_one (x : ℝ) (ω : SquareSpace) :
    falselyJointY (x, 0) ω ≠ falselyJointY (x, 1) ω := by
  simp only [falselyJointY_apply, ↓reduceIte, one_ne_zero]
  by_cases h : ω ∈ upperHalf
  · rw [squareX_def, Set.indicator_of_mem h, Set.indicator_of_notMem (by simp [h])]
    exact one_ne_zero
  · rw [squareX_def, Set.indicator_of_notMem h, Set.indicator_of_mem h]; exact zero_ne_one

/-- Fixing `X = 0`, changing `Z` from `0` to `1` is causal for `falselyJointY (0, ·)`. -/
theorem isCausal_falselyJointY_zero :
    IsCausal squareMeasure (falselyJointY (0, 0)) (falselyJointY (0, 1)) := by
  rw [isCausal_iff]; exact ⟨Set.univ, MeasurableSet.univ, by rw [measure_univ]; exact one_ne_zero,
    fun ω _ ↦ falselyJointY_zero_ne_one 0 ω⟩
/-- Fixing `X = 1`, changing `Z` from `0` to `1` is causal for `falselyJointY (1, ·)`. -/
theorem isCausal_falselyJointY_one :
    IsCausal squareMeasure (falselyJointY (1, 0)) (falselyJointY (1, 1)) := by
  rw [isCausal_iff]; exact ⟨Set.univ, MeasurableSet.univ, by rw [measure_univ]; exact one_ne_zero,
    fun ω _ ↦ falselyJointY_zero_ne_one 1 ω⟩
/-- Fixing `Z = 0`, changing `X` from `0` to `1` is not causal for `falselyJointY (·, 0)`. -/
theorem not_isCausal_falselyJointY_X_zero :
    ¬ IsCausal squareMeasure (falselyJointY (0, 0)) (falselyJointY (1, 0)) := by
  rw [falselyJointY_indep_fst 0 1 0]; exact not_isCausal_self squareMeasure _
/-- Fixing `Z = 1`, changing `X` from `0` to `1` is not causal for `falselyJointY (·, 1)`. -/
theorem not_isCausal_falselyJointY_X_one :
    ¬ IsCausal squareMeasure (falselyJointY (0, 1)) (falselyJointY (1, 1)) := by
  rw [falselyJointY_indep_fst 0 1 1]; exact not_isCausal_self squareMeasure _
/-- `falselyJointY` is not binary jointly causal (`¬ IsBinaryJointlyCausal`). -/
theorem not_isBinaryJointlyCausal_falselyJointY :
    ¬ IsBinaryJointlyCausal squareMeasure falselyJointY := by
  rw [isBinaryJointlyCausal_iff]; rintro ⟨_, ⟨z, _, hcz⟩⟩
  rw [falselyJointY_indep_fst 0 1 z] at hcz; exact not_isCausal_self squareMeasure _ hcz
/-- `squareX` and `squareProdY` are not jointly causal (`¬ IsJointlyCausal`) for `falselyJointY`. -/
theorem not_isJointlyCausal_falselyJointY :
    ¬ IsJointlyCausal squareMeasure squareX squareProdY falselyJointY := by
  rw [isJointlyCausal_iff_isBinaryJointlyCausal range_squareX range_squareProdY]
  exact not_isBinaryJointlyCausal_falselyJointY

/-- Realized observed third variable on `SquareSpace` obtained by doubly contracting
`falselyJointY` along `squareX` and `squareProdY`. -/
noncomputable def falselyJointObsY : SquareSpace → ℝ :=
  contractBinaryXZ squareX squareProdY falselyJointY
/-- Unfolding identity for `falselyJointObsY`. -/
theorem falselyJointObsY_def :
    falselyJointObsY = contractBinaryXZ squareX squareProdY falselyJointY := by rfl

/-- Pointwise evaluation of `falselyJointObsY` as `falselyJointY (squareX ω, squareProdY ω) ω`. -/
theorem falselyJointObsY_apply_eq (ω : SquareSpace) :
    falselyJointObsY ω = falselyJointY (squareX ω, squareProdY ω) ω := by
  rw [falselyJointObsY_def,
    contractBinaryXZ_eq_contractBothXZ isBinaryRV_squareX isBinaryRV_squareProdY,
    contractBothXZ_apply_eq]

/-- `falselyJointObsY` is measurable on `SquareSpace`. -/
theorem measurable_falselyJointObsY : Measurable falselyJointObsY :=
  measurable_contractBinaryXZ measurable_squareX measurable_squareProdY
    (measurable_falselyJointY (0, 0)) (measurable_falselyJointY (0, 1))
    (measurable_falselyJointY (1, 0)) (measurable_falselyJointY (1, 1))

/-- Three-variable observable family `![squareX, squareProdY, falselyJointObsY]` on
`SquareSpace`. -/
noncomputable def falselyJointObs : Fin 3 → SquareSpace → ℝ :=
  ![squareX, squareProdY, falselyJointObsY]

/-- Unfolding identity for `falselyJointObs`. -/
theorem falselyJointObs_def :
    falselyJointObs = ![squareX, squareProdY, falselyJointObsY] := by rfl

/-- Evaluates `falselyJointObs` at index `0` as `squareX`. -/
@[simp, grind =] theorem falselyJointObs_zero : falselyJointObs 0 = squareX := by rfl
/-- Evaluates `falselyJointObs` at index `1` as `squareProdY`. -/
@[simp, grind =] theorem falselyJointObs_one : falselyJointObs 1 = squareProdY := by rfl
/-- Evaluates `falselyJointObs` at index `2` as `falselyJointObsY`. -/
@[simp, grind =] theorem falselyJointObs_two : falselyJointObs 2 = falselyJointObsY := by rfl

/-- Three-variable `ObservableCausalSystem` on `SquareSpace` realizing `falselyJointY` at index `2`
and separating `IsSetCausal` from `IsJointlyCausalOCS`. -/
noncomputable def falselyJointOCS : ObservableCausalSystem falselyJointObs :=
  mkSquareThreeOCS falselyJointObs falselyJointObs_zero falselyJointObs_one falselyJointY
    measurable_falselyJointY fun ω ↦ by rw [falselyJointObs_two, falselyJointObsY_apply_eq]

/-- In `falselyJointOCS`, `{0, 1}` is set-causal (`IsSetCausal`) for variable `2` under
`squareMeasure`. -/
theorem isSetCausal_falselyJointOCS_pair :
    IsSetCausal squareMeasure falselyJointOCS ({0, 1} : Set (Fin 3)) 2 := by
  let a := pairAssignXZ falselyJointObs falselyJointObs_zero falselyJointObs_one
  rw [isSetCausal_iff]
  have hne : a false false ≠ a false true := fun heq ↦ by
    have hval := congrArg (fun f ↦ (f ⟨1, Set.mem_insert_of_mem 0 rfl⟩ : ℝ)) heq
    simp [a, pairAssignXZ] at hval
  refine ⟨a false false, a false true, hne, Set.univ, MeasurableSet.univ,
    by rw [measure_univ]; exact one_ne_zero, fun ω _ ↦ ?_⟩
  dsimp only [falselyJointOCS]
  rw [mkSquareThreeOCS_partialOutcome_pair, mkSquareThreeOCS_partialOutcome_pair]
  simpa [a, pairAssignXZ] using falselyJointY_zero_ne_one 0 ω

/-- In `falselyJointOCS`, `{0, 1}` is NOT jointly causal (`¬ IsJointlyCausalOCS`) for variable `2`,
sharply separating `IsSetCausal` from `IsJointlyCausalOCS` on `SquareSpace`. -/
theorem not_isJointlyCausalOCS_falselyJointOCS_pair :
    ¬ IsJointlyCausalOCS squareMeasure falselyJointOCS ({0, 1} : Set (Fin 3)) 2 := by
  rw [isJointlyCausalOCS_iff]
  intro h
  rcases h 0 (Set.mem_insert 0 _) with ⟨x₁, x₂, hfix, hc⟩
  have h1 : (1 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := Set.mem_insert_of_mem 0 rfl
  have hne10 : (⟨1, h1⟩ : ({0, 1} : Set (Fin 3))).1 ≠ 0 := by change (1 : Fin 3) ≠ 0; decide
  have hz_eq : (x₁ ⟨1, h1⟩ : ℝ) = (x₂ ⟨1, h1⟩ : ℝ) := congrArg Subtype.val (hfix ⟨1, h1⟩ hne10)
  dsimp only [falselyJointOCS] at hc
  rw [mkSquareThreeOCS_partialOutcome_pair, mkSquareThreeOCS_partialOutcome_pair, hz_eq,
    falselyJointY_indep_fst _ (x₂ ⟨0, Set.mem_insert 0 _⟩ : ℝ)] at hc
  exact not_isCausal_self squareMeasure _ hc

end FalselyJointCausality

/-! ### Exact Paired Matching Grid Refinement and Bias on `SquareSpace` -/

section GridMatching

/-- Coarse ternary bin index on `ℝ` mapping `(-∞, 1/3)` to `0`, `[1/3, 2/3)` to `1`, and
`[2/3, ∞)` to `2`. -/
noncomputable def ternaryBin (t : ℝ) : ℝ :=
  if t < 1 / 3 then 0 else if t < 2 / 3 then 1 else 2

/-- Unfolding identity for `ternaryBin`. -/
theorem ternaryBin_def (t : ℝ) :
    ternaryBin t = if t < 1 / 3 then 0 else if t < 2 / 3 then 1 else 2 := by rfl

/-- Second-level ternary sub-bin index on `[0, 1]` refining each `1 / 3`-bin into three `1 / 9`
sub-bins. -/
noncomputable def nonarySubBin (t : ℝ) : ℝ := ternaryBin (3 * t - ternaryBin t)

/-- Unfolding identity for `nonarySubBin`. -/
theorem nonarySubBin_def (t : ℝ) : nonarySubBin t = ternaryBin (3 * t - ternaryBin t) := by rfl

/-- Sequence of finite-discrete grid matching covariates on `SquareSpace`: index `0` partitions
`SquareSpace` into a `3 × 3` grid of `9` equiprobable cells, and index `1` refines each cell into a
`3 × 3` sub-grid yielding the `9 × 9` grid of `81` equiprobable cells. -/
noncomputable def gridMatchingZ : ℕ → SquareSpace → ℝ
  | 0, ω => 3 * ternaryBin (ω.2 : ℝ) + ternaryBin (ω.1 : ℝ)
  | 1, ω => 3 * nonarySubBin (ω.2 : ℝ) + nonarySubBin (ω.1 : ℝ)
  | _ + 2, _ => 0

/-- Evaluates `gridMatchingZ 0` on `SquareSpace`. -/
@[simp, grind =] theorem gridMatchingZ_zero (ω : SquareSpace) :
    gridMatchingZ 0 ω = 3 * ternaryBin (ω.2 : ℝ) + ternaryBin (ω.1 : ℝ) := by rfl

/-- Evaluates `gridMatchingZ 1` on `SquareSpace`. -/
@[simp, grind =] theorem gridMatchingZ_one (ω : SquareSpace) :
    gridMatchingZ 1 ω = 3 * nonarySubBin (ω.2 : ℝ) + nonarySubBin (ω.1 : ℝ) := by rfl

/-- Measurability of `ternaryBin`. -/
theorem measurable_ternaryBin : Measurable ternaryBin :=
  Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

/-- Measurability of `nonarySubBin`. -/
theorem measurable_nonarySubBin : Measurable nonarySubBin :=
  measurable_ternaryBin.comp ((measurable_id.const_mul 3).sub measurable_ternaryBin)

/-- Every covariate `gridMatchingZ k` is measurable on `SquareSpace`. -/
theorem measurable_gridMatchingZ (k : ℕ) : Measurable (gridMatchingZ k) := by
  match k with
  | 0 =>
    exact ((measurable_ternaryBin.comp (measurable_subtype_coe.comp measurable_snd)).const_mul
      3).add (measurable_ternaryBin.comp (measurable_subtype_coe.comp measurable_fst))
  | 1 =>
    exact ((measurable_nonarySubBin.comp (measurable_subtype_coe.comp measurable_snd)).const_mul
      3).add (measurable_nonarySubBin.comp (measurable_subtype_coe.comp measurable_fst))
  | _ + 2 => exact measurable_const

private theorem fin3_cases (r : Fin 3) : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> decide
private theorem fin3_coe_mem_three (r : Fin 3) : (r : ℝ) = 0 ∨ (r : ℝ) = 1 ∨ (r : ℝ) = 2 := by
  rcases fin3_cases r with rfl | rfl | rfl <;> norm_num
private theorem ternaryBin_mem_three (t : ℝ) :
    ternaryBin t = 0 ∨ ternaryBin t = 1 ∨ ternaryBin t = 2 := by
  rw [ternaryBin_def]; split_ifs <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
    exact Or.inr (Or.inr rfl)]
private theorem nonarySubBin_mem_three (t : ℝ) :
    nonarySubBin t = 0 ∨ nonarySubBin t = 1 ∨ nonarySubBin t = 2 := ternaryBin_mem_three _

/-- Every covariate `gridMatchingZ k` has finite range. -/
theorem finite_range_gridMatchingZ (k : ℕ) : (Set.range (gridMatchingZ k)).Finite := by
  let S : Finset ℝ := {0, 1, 2, 3, 4, 5, 6, 7, 8}
  refine S.finite_toSet.subset ?_
  rintro _ ⟨ω, rfl⟩
  have mem_of_bins : ∀ a b : ℝ, (a = 0 ∨ a = 1 ∨ a = 2) → (b = 0 ∨ b = 1 ∨ b = 2) →
      3 * a + b ∈ (S : Set ℝ) := by
    rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;> norm_num [S]
  match k with
  | 0 => exact mem_of_bins _ _ (ternaryBin_mem_three _) (ternaryBin_mem_three _)
  | 1 => exact mem_of_bins _ _ (nonarySubBin_mem_three _) (nonarySubBin_mem_three _)
  | _ + 2 => norm_num [gridMatchingZ, S]

private theorem ternaryDigit_inj {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2) (hb₁ : b₁ = 0 ∨ b₁ = 1 ∨ b₁ = 2)
    (ha₂ : a₂ = 0 ∨ a₂ = 1 ∨ a₂ = 2) (hb₂ : b₂ = 0 ∨ b₂ = 1 ∨ b₂ = 2)
    (heq : 3 * a₁ + b₁ = 3 * a₂ + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  rcases ha₁ with rfl | rfl | rfl <;> rcases hb₁ with rfl | rfl | rfl <;>
    rcases ha₂ with rfl | rfl | rfl <;> rcases hb₂ with rfl | rfl | rfl <;>
    exact ⟨by linarith, by linarith⟩

private theorem ternaryBin_eq_zero_iff (t : ℝ) : ternaryBin t = 0 ↔ t < 1 / 3 := by
  rw [ternaryBin_def]; split_ifs with h1 <;>
    [exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩; exact ⟨by norm_num, fun h ↦ absurd h h1⟩;
      exact ⟨by norm_num, fun h ↦ absurd h h1⟩]
private theorem ternaryBin_eq_one_iff (t : ℝ) :
    ternaryBin t = 1 ↔ 1 / 3 ≤ t ∧ t < 2 / 3 := by
  rw [ternaryBin_def]; split_ifs with h1 h2
  · exact ⟨by norm_num, fun h ↦ absurd h1 (not_lt_of_ge h.1)⟩
  · exact ⟨fun _ ↦ ⟨not_lt.mp h1, h2⟩, fun _ ↦ rfl⟩
  · exact ⟨by norm_num, fun h ↦ absurd h.2 h2⟩
private theorem ternaryBin_eq_two_iff (t : ℝ) : ternaryBin t = 2 ↔ 2 / 3 ≤ t := by
  rw [ternaryBin_def]; split_ifs with h1 h2
  · exact ⟨by norm_num, fun h ↦ by linarith⟩
  · exact ⟨by norm_num, fun h ↦ absurd h2 (not_lt_of_ge h)⟩
  · exact ⟨fun _ ↦ not_lt.mp h2, fun _ ↦ rfl⟩

private def ternarySlice (r : Fin 3) : Set unitInterval := match r with
  | ⟨0, _⟩ => {u | (u : ℝ) < 1 / 3}
  | ⟨1, _⟩ => {u | 1 / 3 ≤ (u : ℝ) ∧ (u : ℝ) < 2 / 3}
  | ⟨2, _⟩ => {u | 2 / 3 ≤ (u : ℝ)}

private theorem mem_ternarySlice_iff (r : Fin 3) (u : unitInterval) :
    u ∈ ternarySlice r ↔ ternaryBin (u : ℝ) = (r : ℝ) := by
  rcases fin3_cases r with rfl | rfl | rfl
  · simpa [ternarySlice] using (ternaryBin_eq_zero_iff (u : ℝ)).symm
  · simpa [ternarySlice] using (ternaryBin_eq_one_iff (u : ℝ)).symm
  · simpa [ternarySlice] using (ternaryBin_eq_two_iff (u : ℝ)).symm

private theorem volume_real_ternarySlice (r : Fin 3) :
    (volume : Measure unitInterval).real (ternarySlice r) = 1 / 3 := by
  rcases fin3_cases r with rfl | rfl | rfl <;> dsimp only [ternarySlice]
  · exact volume_real_Iio_coe (by norm_num) (by norm_num)
  · rw [volume_real_Ico_coe (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [volume_real_Ici_coe (by norm_num) (by norm_num)]; norm_num

private theorem preimage_gridMatchingZ_zero_cell (r c : Fin 3) :
    gridMatchingZ 0 ⁻¹' {(3 * (r : ℝ) + (c : ℝ) : ℝ)} = ternarySlice c ×ˢ ternarySlice r := by
  ext ⟨u, v⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, gridMatchingZ_zero, Set.mem_prod,
    mem_ternarySlice_iff]
  exact ⟨fun heq ↦ (ternaryDigit_inj (ternaryBin_mem_three _) (ternaryBin_mem_three _)
    (fin3_coe_mem_three r) (fin3_coe_mem_three c) heq).symm, fun ⟨hu, hv⟩ ↦ by rw [hv, hu]⟩

/-- Each of the `9` cells of `gridMatchingZ 0` has exact `squareMeasure.real` equal to `1 / 9`. -/
theorem squareMeasure_real_gridMatchingZ_zero_cell (r c : Fin 3) :
    squareMeasure.real (gridMatchingZ 0 ⁻¹' {(3 * (r : ℝ) + (c : ℝ) : ℝ)}) = 1 / 9 := by
  rw [preimage_gridMatchingZ_zero_cell, squareMeasure_real_rect,
    volume_real_ternarySlice, volume_real_ternarySlice]; norm_num

private def nonarySlice (r s : Fin 3) : Set unitInterval :=
  {u | ternaryBin (u : ℝ) = (r : ℝ) ∧ nonarySubBin (u : ℝ) = (s : ℝ)}
private theorem nonarySlice_eq_interval (r s : Fin 3) :
    nonarySlice r s =
      if r = 2 ∧ s = 2 then {u : unitInterval | (8 / 9 : ℝ) ≤ (u : ℝ)}
      else {u : unitInterval |
        ((3 * (r : ℝ) + (s : ℝ)) / 9 : ℝ) ≤ (u : ℝ) ∧
          (u : ℝ) < ((3 * (r : ℝ) + (s : ℝ) + 1) / 9 : ℝ)} := by
  ext u
  have hu0 : 0 ≤ (u : ℝ) := unitInterval.nonneg u
  have hcongr : u ∈ nonarySlice r s ↔
      ternaryBin (u : ℝ) = (r : ℝ) ∧ ternaryBin (3 * (u : ℝ) - (r : ℝ)) = (s : ℝ) :=
    and_congr_right fun h ↦ by rw [nonarySubBin_def, h]
  rw [hcongr]
  rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases s with rfl | rfl | rfl <;>
    norm_num [ternaryBin_eq_zero_iff, ternaryBin_eq_one_iff, ternaryBin_eq_two_iff] <;>
    ((try intro _); constructor <;> intro h <;> (try casesm* _ ∧ _) <;>
      (try refine ⟨?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;> linarith)
private theorem volume_real_nonarySlice (r s : Fin 3) :
    (volume : Measure unitInterval).real (nonarySlice r s) = 1 / 9 := by
  rw [nonarySlice_eq_interval]
  rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases s with rfl | rfl | rfl <;>
    first
    | (norm_num; rw [volume_real_Ico_coe (by norm_num) (by norm_num) (by norm_num)]; norm_num)
    | (norm_num; rw [volume_real_Ici_coe (by norm_num) (by norm_num)]; norm_num)
private theorem preimage_covariatePrefix_grid_two_cell (r₀ c₀ r₁ c₁ : Fin 3) :
    covariatePrefix gridMatchingZ 2 ⁻¹'
        {![3 * (r₀ : ℝ) + (c₀ : ℝ), 3 * (r₁ : ℝ) + (c₁ : ℝ)]} =
      nonarySlice c₀ c₁ ×ˢ nonarySlice r₀ r₁ := by
  ext ⟨u, v⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, nonarySlice, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩ ↦
    funext fun j ↦ by fin_cases j <;> simp [covariatePrefix_apply, hu0, hu1, hv0, hv1]⟩
  have i0 := ternaryDigit_inj (ternaryBin_mem_three _) (ternaryBin_mem_three _)
    (fin3_coe_mem_three r₀) (fin3_coe_mem_three c₀) (congrFun h 0)
  have i1 := ternaryDigit_inj (nonarySubBin_mem_three _) (nonarySubBin_mem_three _)
    (fin3_coe_mem_three r₁) (fin3_coe_mem_three c₁) (congrFun h 1)
  exact ⟨⟨i0.2, i1.2⟩, ⟨i0.1, i1.1⟩⟩

/-- Each of the `81` cells of `(gridMatchingZ 0, gridMatchingZ 1)` has exact `squareMeasure.real`
equal to `1 / 81`. -/
theorem squareMeasure_real_gridMatchingZ_two_cell (r₀ c₀ r₁ c₁ : Fin 3) :
    squareMeasure.real (covariatePrefix gridMatchingZ 2 ⁻¹'
      {![3 * (r₀ : ℝ) + (c₀ : ℝ), 3 * (r₁ : ℝ) + (c₁ : ℝ)]}) = 1 / 81 := by
  rw [preimage_covariatePrefix_grid_two_cell, squareMeasure_real_rect,
    volume_real_nonarySlice, volume_real_nonarySlice]; norm_num

/-- At `k = 0`, exact paired matching on `SquareSpace` for `squareX` retains all of `Set.univ`. -/
theorem matchedRegion_grid_zero :
    matchedRegion squareMeasure squareX gridMatchingZ 0 = Set.univ := by
  refine matchedRegion_zero gridMatchingZ (fun h0 ↦ ?_) (fun h0 ↦ ?_)
  · have hr : squareMeasure.real (squareX ⁻¹' {1}) = 0 := by
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    rw [squareX_preimage_one, squareMeasure_real_upperHalf] at hr; norm_num at hr
  · have hr : squareMeasure.real (squareX ⁻¹' {0}) = 0 := by
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    rw [squareX_preimage_zero, squareMeasure_real_upperHalf_compl] at hr; norm_num at hr

/-- Area of `matchedRegion squareMeasure squareX gridMatchingZ 0` is `1`. -/
theorem squareMeasure_real_matchedRegion_grid_zero :
    squareMeasure.real (matchedRegion squareMeasure squareX gridMatchingZ 0) = 1 := by
  rw [matchedRegion_grid_zero, measureReal_def, measure_univ, ENNReal.toReal_one]

private theorem binVal_exists_fin3 {v : ℝ} (hv : v = 0 ∨ v = 1 ∨ v = 2) :
    ∃ r : Fin 3, (r : ℝ) = v := by
  rcases hv with rfl | rfl | rfl <;> [exact ⟨0, by norm_num⟩; exact ⟨1, by norm_num⟩;
    exact ⟨2, by norm_num⟩]
private theorem preimage_covariatePrefix_grid_one_eq (r c : Fin 3) :
    covariatePrefix gridMatchingZ 1 ⁻¹' {![3 * (r : ℝ) + (c : ℝ)]} =
      ternarySlice c ×ˢ ternarySlice r := by
  rw [← preimage_gridMatchingZ_zero_cell]; ext ω; simp only [mem_preimage, mem_singleton_iff]
  exact ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun j ↦ by fin_cases j; exact h⟩
private theorem squareX_one_inter_Ico_ne_zero {A : Set unitInterval}
    (hA : 0 < (volume : Measure unitInterval).real A) {a b : ℝ}
    (ha : a ≤ 1 / 2) (hb : 1 / 2 < b) (hb1 : b ≤ 1) :
    squareMeasure (squareX ⁻¹' {1} ∩ (A ×ˢ {v : unitInterval | a ≤ (v : ℝ) ∧ (v : ℝ) < b})) ≠
      0 := by
  have hinter : squareX ⁻¹' {1} ∩ (A ×ˢ {v : unitInterval | a ≤ (v : ℝ) ∧ (v : ℝ) < b}) =
      A ×ˢ {v : unitInterval | (1 / 2 : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) < b} := by
    ext ⟨u, v⟩; simp only [squareX_preimage_one, Set.mem_inter_iff, mem_upperHalf_iff, Set.mem_prod,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨hv1, hu, _, hv2⟩ ↦ ⟨hu, hv1, hv2⟩,
      fun ⟨hu, hv1, hv2⟩ ↦ ⟨hv1, hu, ha.trans hv1, hv2⟩⟩
  intro h0
  have hr : squareMeasure.real
      (squareX ⁻¹' {1} ∩ (A ×ˢ {v : unitInterval | a ≤ (v : ℝ) ∧ (v : ℝ) < b})) = 0 := by
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  rw [hinter, squareMeasure_real_rect, volume_real_Ico_coe (by norm_num) hb.le hb1] at hr
  linarith [mul_pos hA (by linarith : 0 < b - 1 / 2)]
private theorem squareX_zero_inter_Ico_ne_zero {A : Set unitInterval}
    (hA : 0 < (volume : Measure unitInterval).real A) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha : a < 1 / 2) (hb : 1 / 2 ≤ b) :
    squareMeasure (squareX ⁻¹' {0} ∩ (A ×ˢ {v : unitInterval | a ≤ (v : ℝ) ∧ (v : ℝ) < b})) ≠
      0 := by
  have hinter : squareX ⁻¹' {0} ∩ (A ×ˢ {v : unitInterval | a ≤ (v : ℝ) ∧ (v : ℝ) < b}) =
      A ×ˢ {v : unitInterval | a ≤ (v : ℝ) ∧ (v : ℝ) < 1 / 2} := by
    ext ⟨u, v⟩; simp only [squareX_preimage_zero, Set.mem_inter_iff, Set.mem_compl_iff,
      mem_upperHalf_iff, not_le, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hv0, hu, hv1, _⟩ ↦ ⟨hu, hv1, hv0⟩,
      fun ⟨hu, hv1, hv0⟩ ↦ ⟨hv0, hu, hv1, hv0.trans_le hb⟩⟩
  intro h0
  have hr : squareMeasure.real
      (squareX ⁻¹' {0} ∩ (A ×ˢ {v : unitInterval | a ≤ (v : ℝ) ∧ (v : ℝ) < b})) = 0 := by
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  rw [hinter, squareMeasure_real_rect, volume_real_Ico_coe ha0 ha.le (by norm_num)] at hr
  linarith [mul_pos hA (by linarith : 0 < 1 / 2 - a)]
private theorem squareX_one_inter_row_zero_empty (c : Fin 3) :
    squareX ⁻¹' {1} ∩ (ternarySlice c ×ˢ ternarySlice 0) = ∅ := by
  ext ⟨u, v⟩; simp only [squareX_preimage_one, Set.mem_inter_iff, mem_upperHalf_iff, Set.mem_prod,
    ternarySlice, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hv1 _ hv0 ↦ by linarith
private theorem squareX_zero_inter_row_two_empty (c : Fin 3) :
    squareX ⁻¹' {0} ∩ (ternarySlice c ×ˢ ternarySlice 2) = ∅ := by
  ext ⟨u, v⟩; simp only [squareX_preimage_zero, Set.mem_inter_iff, Set.mem_compl_iff,
    mem_upperHalf_iff, not_le, Set.mem_prod, ternarySlice, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hv0 _ ↦ by linarith

/-- At `k = 1` (`3 × 3` grid), the exact paired matching region on `SquareSpace` for `squareX` is
the middle horizontal strip `{ω | 1 / 3 ≤ ω.2 ∧ ω.2 < 2 / 3}`. -/
theorem matchedRegion_grid_one :
    matchedRegion squareMeasure squareX gridMatchingZ 1 =
      {ω : SquareSpace | (1 / 3 : ℝ) ≤ (ω.2 : ℝ) ∧ (ω.2 : ℝ) < 2 / 3} := by
  ext ω
  rw [mem_matchedRegion_iff, mem_matchedStrata_iff, Set.mem_ofPred_eq]
  rcases binVal_exists_fin3 (ternaryBin_mem_three (ω.2 : ℝ)) with ⟨r, hr⟩
  rcases binVal_exists_fin3 (ternaryBin_mem_three (ω.1 : ℝ)) with ⟨c, hc⟩
  have hpref : covariatePrefix gridMatchingZ 1 ω = ![3 * (r : ℝ) + (c : ℝ)] :=
    funext fun j ↦ by fin_cases j; simp [covariatePrefix_apply, gridMatchingZ_zero, hr, hc]
  have hrange := covariatePrefix_mem_covariateProductRange gridMatchingZ 1 ω
  rw [hpref] at hrange ⊢; rw [preimage_covariatePrefix_grid_one_eq]
  constructor
  · rintro ⟨_, h1, h0⟩
    rcases fin3_cases r with rfl | rfl | rfl
    · rw [squareX_one_inter_row_zero_empty, measure_empty] at h1; exact False.elim (h1 rfl)
    · refine (ternaryBin_eq_one_iff (ω.2 : ℝ)).mp ?_; norm_num at hr; exact hr.symm
    · rw [squareX_zero_inter_row_two_empty, measure_empty] at h0; exact False.elim (h0 rfl)
  · intro hmid
    have hr1 : r = 1 := Fin.ext (Nat.cast_injective (R := ℝ)
      ((hr.trans ((ternaryBin_eq_one_iff (ω.2 : ℝ)).mpr hmid)).trans Nat.cast_one.symm))
    subst hr1
    have hpos : 0 < (volume : Measure unitInterval).real (ternarySlice c) := by
      rw [volume_real_ternarySlice]; norm_num
    exact ⟨hrange,
      squareX_one_inter_Ico_ne_zero hpos (by norm_num) (by norm_num) (by norm_num),
      squareX_zero_inter_Ico_ne_zero hpos (by norm_num) (by norm_num) (by norm_num)⟩

/-- Area of `matchedRegion squareMeasure squareX gridMatchingZ 1` is `1 / 3`. -/
theorem squareMeasure_real_matchedRegion_grid_one :
    squareMeasure.real (matchedRegion squareMeasure squareX gridMatchingZ 1) = 1 / 3 := by
  have hprod : {ω : SquareSpace | (1 / 3 : ℝ) ≤ (ω.2 : ℝ) ∧ (ω.2 : ℝ) < 2 / 3} =
      Set.univ ×ˢ {v : unitInterval | (1 / 3 : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) < 2 / 3} := by
    ext ⟨u, v⟩; simp
  rw [matchedRegion_grid_one, hprod, squareMeasure_real_rect, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_mul, volume_real_Ico_coe (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- At `k = 2` (`9 × 9` grid), the exact paired matching region on `SquareSpace` for `squareX` is
the central horizontal `1 / 9`-strip `{ω | 4 / 9 ≤ ω.2 ∧ ω.2 < 5 / 9}`. -/
theorem matchedRegion_grid_two :
    matchedRegion squareMeasure squareX gridMatchingZ 2 =
      {ω : SquareSpace | (4 / 9 : ℝ) ≤ (ω.2 : ℝ) ∧ (ω.2 : ℝ) < 5 / 9} := by
  ext ω
  rw [mem_matchedRegion_iff, mem_matchedStrata_iff, Set.mem_ofPred_eq]
  rcases binVal_exists_fin3 (ternaryBin_mem_three (ω.2 : ℝ)) with ⟨r₀, hr₀⟩
  rcases binVal_exists_fin3 (ternaryBin_mem_three (ω.1 : ℝ)) with ⟨c₀, hc₀⟩
  rcases binVal_exists_fin3 (nonarySubBin_mem_three (ω.2 : ℝ)) with ⟨r₁, hr₁⟩
  rcases binVal_exists_fin3 (nonarySubBin_mem_three (ω.1 : ℝ)) with ⟨c₁, hc₁⟩
  have hpref : covariatePrefix gridMatchingZ 2 ω =
      ![3 * (r₀ : ℝ) + (c₀ : ℝ), 3 * (r₁ : ℝ) + (c₁ : ℝ)] := by
    funext j; fin_cases j <;> simp [covariatePrefix_apply, hr₀, hc₀, hr₁, hc₁]
  have hv_mem : ω.2 ∈ nonarySlice r₀ r₁ := ⟨hr₀.symm, hr₁.symm⟩
  have hrange := covariatePrefix_mem_covariateProductRange gridMatchingZ 2 ω
  rw [hpref] at hrange ⊢; rw [preimage_covariatePrefix_grid_two_cell]
  have hns11 : nonarySlice 1 1 =
      {v : unitInterval | (4 / 9 : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) < 5 / 9} := by
    rw [nonarySlice_eq_interval]; norm_num
  constructor
  · rintro ⟨_, h1, h0⟩
    by_cases hmid : r₀ = 1 ∧ r₁ = 1
    · rcases hmid with ⟨rfl, rfl⟩; rw [hns11] at hv_mem; exact hv_mem
    · exfalso
      have hsub_or : (∀ v ∈ nonarySlice r₀ r₁, (v : ℝ) < 1 / 2) ∨
          (∀ v ∈ nonarySlice r₀ r₁, (1 / 2 : ℝ) ≤ (v : ℝ)) := by
        rcases fin3_cases r₀ with rfl | rfl | rfl <;> rcases fin3_cases r₁ with rfl | rfl | rfl <;>
          first
          | exact False.elim (hmid ⟨rfl, rfl⟩)
          | (left; intro v hv; rw [nonarySlice_eq_interval] at hv; norm_num at hv; linarith)
          | (right; intro v hv; rw [nonarySlice_eq_interval] at hv; norm_num at hv; linarith)
      rcases hsub_or with hlt | hge
      · refine h1 (measure_mono_null ?_ measure_empty)
        rintro ⟨u, v⟩ ⟨hv1, _, hvS⟩
        rw [squareX_preimage_one, mem_upperHalf_iff] at hv1; exact not_lt_of_ge hv1 (hlt v hvS)
      · refine h0 (measure_mono_null ?_ measure_empty)
        rintro ⟨u, v⟩ ⟨hv0, _, hvS⟩
        rw [squareX_preimage_zero, Set.mem_compl_iff, mem_upperHalf_iff] at hv0
        exact hv0 (hge v hvS)
  · intro hstrip
    have hslice11 : ω.2 ∈ nonarySlice 1 1 := hns11 ▸ hstrip
    have hr₀_eq : r₀ = 1 := Fin.ext (Nat.cast_injective (R := ℝ) (hr₀.trans hslice11.1))
    have hr₁_eq : r₁ = 1 := Fin.ext (Nat.cast_injective (R := ℝ) (hr₁.trans hslice11.2))
    subst hr₀_eq; subst hr₁_eq
    have hpos : 0 < (volume : Measure unitInterval).real (nonarySlice c₀ c₁) := by
      rw [volume_real_nonarySlice]; norm_num
    rw [hns11]
    exact ⟨hrange,
      squareX_one_inter_Ico_ne_zero hpos (by norm_num) (by norm_num) (by norm_num),
      squareX_zero_inter_Ico_ne_zero hpos (by norm_num) (by norm_num) (by norm_num)⟩

/-- Area of `matchedRegion squareMeasure squareX gridMatchingZ 2` is `1 / 9`. -/
theorem squareMeasure_real_matchedRegion_grid_two :
    squareMeasure.real (matchedRegion squareMeasure squareX gridMatchingZ 2) = 1 / 9 := by
  have hprod : {ω : SquareSpace | (4 / 9 : ℝ) ≤ (ω.2 : ℝ) ∧ (ω.2 : ℝ) < 5 / 9} =
      Set.univ ×ˢ {v : unitInterval | (4 / 9 : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) < 5 / 9} := by
    ext ⟨u, v⟩; simp
  rw [matchedRegion_grid_two, hprod, squareMeasure_real_rect, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_mul, volume_real_Ico_coe (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Strict inclusion between the `9 × 9` and `3 × 3` matched regions on `SquareSpace`. -/
theorem matchedRegion_grid_two_ssubset_one :
    matchedRegion squareMeasure squareX gridMatchingZ 2 ⊂
      matchedRegion squareMeasure squareX gridMatchingZ 1 := by
  refine lt_of_le_of_ne (matchedRegion_succ_subset squareMeasure squareX gridMatchingZ 1) fun h ↦ ?_
  have hr := congrArg squareMeasure.real h
  rw [squareMeasure_real_matchedRegion_grid_two, squareMeasure_real_matchedRegion_grid_one] at hr
  norm_num at hr

/-- Strict inclusion between the `3 × 3` and `k = 0` matched regions on `SquareSpace`. -/
theorem matchedRegion_grid_one_ssubset_zero :
    matchedRegion squareMeasure squareX gridMatchingZ 1 ⊂
      matchedRegion squareMeasure squareX gridMatchingZ 0 := by
  refine lt_of_le_of_ne (matchedRegion_succ_subset squareMeasure squareX gridMatchingZ 0) fun h ↦ ?_
  have hr := congrArg squareMeasure.real h
  rw [squareMeasure_real_matchedRegion_grid_one, squareMeasure_real_matchedRegion_grid_zero] at hr
  norm_num at hr

/-- Control potential outcome on `SquareSpace` for the exact paired matching bias witness (`0`). -/
def matchedBlindY₀ : SquareSpace → ℝ := 0

/-- Treated potential outcome on `SquareSpace` for the exact paired matching bias witness, equal to
`0` throughout `{ω | 1 / 3 ≤ ω.2 ∧ ω.2 < 2 / 3}` and `1` on its complement. -/
noncomputable def matchedBlindY₁ : SquareSpace → ℝ :=
  ({ω : SquareSpace | (ω.2 : ℝ) < 1 / 3 ∨ (2 / 3 : ℝ) ≤ (ω.2 : ℝ)} : Set SquareSpace).indicator 1

/-- Unfolding identity for `matchedBlindY₀`. -/
theorem matchedBlindY₀_def : matchedBlindY₀ = 0 := by rfl
/-- Unfolding identity for `matchedBlindY₁`. -/
theorem matchedBlindY₁_def :
    matchedBlindY₁ =
      ({ω : SquareSpace |
        (ω.2 : ℝ) < 1 / 3 ∨ (2 / 3 : ℝ) ≤ (ω.2 : ℝ)} : Set SquareSpace).indicator 1 := by rfl
/-- `matchedBlindY₀` is measurable on `SquareSpace`. -/
theorem measurable_matchedBlindY₀ : Measurable matchedBlindY₀ := measurable_const
/-- `matchedBlindY₁` is measurable on `SquareSpace`. -/
theorem measurable_matchedBlindY₁ : Measurable matchedBlindY₁ :=
  measurable_const.indicator
    ((measurableSet_lt (measurable_subtype_coe.comp measurable_snd) measurable_const).union
      (measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_snd)))
/-- `matchedBlindY₀` is binary `{0, 1}`-valued. -/
theorem isBinaryRV_matchedBlindY₀ : IsBinaryRV matchedBlindY₀ := fun _ ↦ Or.inl rfl
/-- `matchedBlindY₁` is binary `{0, 1}`-valued. -/
theorem isBinaryRV_matchedBlindY₁ : IsBinaryRV matchedBlindY₁ := fun ω ↦ by
  rw [matchedBlindY₁_def]
  by_cases h : (ω.2 : ℝ) < 1 / 3 ∨ (2 / 3 : ℝ) ≤ (ω.2 : ℝ) <;>
    [exact Or.inr (Set.indicator_of_mem h _); exact Or.inl (Set.indicator_of_notMem h _)]

/-- `matchedBlindY₀` and `matchedBlindY₁` are identical (`= 0`) throughout
`matchedRegion squareMeasure squareX gridMatchingZ 1`. -/
theorem eqOn_matchedBlindY_matchedRegion_one :
    Set.EqOn matchedBlindY₀ matchedBlindY₁
      (matchedRegion squareMeasure squareX gridMatchingZ 1) := fun ω hω ↦ by
  rw [matchedRegion_grid_one, Set.mem_ofPred_eq] at hω
  have hnot : ω ∉ ({p : SquareSpace | (p.2 : ℝ) < 1 / 3 ∨ (2 / 3 : ℝ) ≤ (p.2 : ℝ)} : Set _) := by
    rintro (h1 | h2) <;> linarith [hω.1, hω.2]
  rw [matchedBlindY₀_def, matchedBlindY₁_def, Pi.zero_apply, Set.indicator_of_notMem hnot]

/-- Outside `matchedRegion squareMeasure squareX gridMatchingZ 1` (area `2 / 3`), `matchedBlindY₀`
and `matchedBlindY₁` differ at every sample point. -/
theorem matchedBlindY_ne_on_matchedRegion_one_compl :
    (∀ ω ∈ (matchedRegion squareMeasure squareX gridMatchingZ 1)ᶜ,
      matchedBlindY₀ ω ≠ matchedBlindY₁ ω) ∧
      squareMeasure.real (matchedRegion squareMeasure squareX gridMatchingZ 1)ᶜ = 2 / 3 := by
  have hm : MeasurableSet (matchedRegion squareMeasure squareX gridMatchingZ 1) :=
    measurableSet_matchedRegion squareMeasure squareX gridMatchingZ 1
      (fun j _ ↦ measurable_gridMatchingZ j)
      (fun j _ ↦ (finite_range_gridMatchingZ j).to_subtype)
  refine ⟨fun ω hω ↦ ?_, ?_⟩
  · rw [matchedRegion_grid_one, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le,
      not_lt] at hω
    rw [matchedBlindY₀_def, matchedBlindY₁_def, Pi.zero_apply, Set.indicator_of_mem hω]
    exact zero_ne_one
  · have hsum := measureReal_add_measureReal_compl₀ (μ := squareMeasure) hm.nullMeasurableSet
    have huniv : squareMeasure.real Set.univ = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    rw [squareMeasure_real_matchedRegion_grid_one, huniv] at hsum; linarith

/-- The observed arm contrast (`avgObservedEffect`) of `switchedOutcome squareX matchedBlindY₀
matchedBlindY₁` restricted to `matchedRegion squareMeasure squareX gridMatchingZ 1` is `0`. -/
theorem avgObservedEffect_cond_matchedRegion_matchedBlind :
    avgObservedEffect
      (squareMeasure[|matchedRegion squareMeasure squareX gridMatchingZ 1]) squareX
      (switchedOutcome squareX matchedBlindY₀ matchedBlindY₁) = 0 := by
  let M : Set SquareSpace := matchedRegion squareMeasure squareX gridMatchingZ 1
  let Yobs : SquareSpace → ℝ := switchedOutcome squareX matchedBlindY₀ matchedBlindY₁
  have hM : MeasurableSet M :=
    measurableSet_matchedRegion squareMeasure squareX gridMatchingZ 1
      (fun j _ ↦ measurable_gridMatchingZ j)
      (fun j _ ↦ (finite_range_gridMatchingZ j).to_subtype)
  have hzero_on_M : ∀ ω ∈ M, Yobs ω = 0 := fun ω hω ↦ by
    dsimp only [Yobs]
    have heq := eqOn_matchedBlindY_matchedRegion_one hω
    rcases isBinaryRV_squareX ω with hx0 | hx1
    · rw [switchedOutcome_of_zero hx0, matchedBlindY₀_def, Pi.zero_apply]
    · rw [switchedOutcome_of_one hx1, ← heq, matchedBlindY₀_def, Pi.zero_apply]
  have hint_zero : ∀ A : Set SquareSpace, ∫ ω, Yobs ω ∂((squareMeasure[|M])[|A]) = 0 := fun A ↦ by
    have hcondM : (squareMeasure[|M]) Mᶜ = 0 := by
      rw [ProbabilityTheory.cond_apply hM, Set.inter_compl_self, measure_empty, mul_zero]
    have hle : ((squareMeasure[|M])[|A]) Mᶜ ≤ 0 := by
      rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left (Measure.restrict_apply_le A Mᶜ) (by positivity)).trans
        (by rw [hcondM, mul_zero])
    have hnull : ((squareMeasure[|M])[|A]) Mᶜ = 0 := le_antisymm hle (by positivity)
    have hsub : {ω | Yobs ω ≠ 0} ⊆ Mᶜ := fun ω hne hmem ↦ hne (hzero_on_M ω hmem)
    have hae : Yobs =ᵐ[(squareMeasure[|M])[|A]] (fun _ : SquareSpace ↦ (0 : ℝ)) := by
      rw [Filter.EventuallyEq, ae_iff]; exact measure_mono_null hsub hnull
    rw [integral_congr_ae hae, integral_zero]
  rw [avgObservedEffect_def, hint_zero, hint_zero, sub_self]

/-- The true Average Causal Effect of `(matchedBlindY₀, matchedBlindY₁)` on `SquareSpace` equals
`2 / 3`. -/
theorem avgCausalEffect_matchedBlind :
    avgCausalEffect squareMeasure matchedBlindY₀ matchedBlindY₁ = 2 / 3 := by
  let S : Set SquareSpace := {ω | (ω.2 : ℝ) < 1 / 3 ∨ (2 / 3 : ℝ) ≤ (ω.2 : ℝ)}
  have hS : matchedBlindY₁ ⁻¹' {1} = S := by
    ext ω; rw [Set.mem_preimage, Set.mem_singleton_iff, matchedBlindY₁_def]
    change S.indicator (1 : SquareSpace → ℝ) ω = 1 ↔ ω ∈ S
    by_cases h : ω ∈ S
    · rw [Set.indicator_of_mem h]; exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
    · rw [Set.indicator_of_notMem h]
      exact ⟨fun h01 ↦ absurd h01 zero_ne_one, fun hm ↦ absurd hm h⟩
  have hcompl : (matchedRegion squareMeasure squareX gridMatchingZ 1)ᶜ = S := by
    ext ω; simp only [Set.mem_compl_iff, matchedRegion_grid_one, Set.mem_ofPred_eq, S,
      not_and_or, not_le, not_lt]
  have hpre0 : matchedBlindY₀ ⁻¹' {1} = ∅ := by ext ω; simp [matchedBlindY₀_def]
  rw [avgCausalEffect_binary measurable_matchedBlindY₀ measurable_matchedBlindY₁
      isBinaryRV_matchedBlindY₀ isBinaryRV_matchedBlindY₁,
    hS, ← hcompl, hpre0, matchedBlindY_ne_on_matchedRegion_one_compl.2, measureReal_def,
    measure_empty, ENNReal.toReal_zero, sub_zero]

/-- The Average Causal Effect of `(matchedBlindY₀, matchedBlindY₁)` is nonzero (`2 / 3 ≠ 0`). -/
theorem avgCausalEffect_matchedBlind_ne_zero :
    avgCausalEffect squareMeasure matchedBlindY₀ matchedBlindY₁ ≠ 0 := by
  rw [avgCausalEffect_matchedBlind]; norm_num

/-- `(matchedBlindY₀, matchedBlindY₁)` is causal under `squareMeasure` despite being identical
throughout `matchedRegion squareMeasure squareX gridMatchingZ 1`. -/
theorem isCausal_matchedBlind : IsCausal squareMeasure matchedBlindY₀ matchedBlindY₁ :=
  isCausal_of_avgCausalEffect_ne_zero measurable_matchedBlindY₀ measurable_matchedBlindY₁
    avgCausalEffect_matchedBlind_ne_zero

end GridMatching

/-! ### `SquareSpace` Disproofs for the Literal `< 1` Stratum Formula -/

section MatchingErrataWitnesses

private theorem squareX_one_inter_top_row_eq (c : Fin 3) :
    squareX ⁻¹' {1} ∩ (ternarySlice c ×ˢ ternarySlice 2) = ternarySlice c ×ˢ ternarySlice 2 := by
  ext ⟨u, v⟩; simp only [squareX_preimage_one, Set.mem_inter_iff, mem_upperHalf_iff, Set.mem_prod,
    ternarySlice, Set.mem_ofPred_eq]
  exact ⟨And.right, fun ⟨hu, hv⟩ ↦ ⟨by linarith, hu, hv⟩⟩

/-- Under the literal `< 1` stratum inequality on the `3 × 3` grid (`squareX`, `gridMatchingZ`),
`literalMatchedRegion` retains both the middle and top rows `{ω | 1 / 3 ≤ ω.2}`. -/
theorem literalMatchedRegion_grid_one :
    literalMatchedRegion squareMeasure squareX gridMatchingZ 1 =
      {ω : SquareSpace | (1 / 3 : ℝ) ≤ (ω.2 : ℝ)} := by
  ext ω
  rw [mem_literalMatchedRegion_iff, mem_literalMatchedStrata_iff, Set.mem_ofPred_eq]
  rcases binVal_exists_fin3 (ternaryBin_mem_three (ω.2 : ℝ)) with ⟨r, hr⟩
  rcases binVal_exists_fin3 (ternaryBin_mem_three (ω.1 : ℝ)) with ⟨c, hc⟩
  have hpref : covariatePrefix gridMatchingZ 1 ω = ![3 * (r : ℝ) + (c : ℝ)] :=
    funext fun j ↦ by fin_cases j; simp [covariatePrefix_apply, gridMatchingZ_zero, hr, hc]
  have hrange := covariatePrefix_mem_covariateProductRange gridMatchingZ 1 ω
  rw [hpref] at hrange ⊢; rw [preimage_covariatePrefix_grid_one_eq]
  constructor
  · rintro ⟨_, hpos, _⟩
    rcases fin3_cases r with rfl | rfl | rfl
    · rw [squareX_one_inter_row_zero_empty, measureReal_def, measure_empty,
        ENNReal.toReal_zero] at hpos
      exact False.elim (lt_irrefl 0 hpos)
    · refine ((ternaryBin_eq_one_iff (ω.2 : ℝ)).mp ?_).1; norm_num at hr; exact hr.symm
    · refine le_trans (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3) ((ternaryBin_eq_two_iff _).mp ?_)
      norm_num at hr; exact hr.symm
  · intro (hge : (1 / 3 : ℝ) ≤ (ω.2 : ℝ))
    refine ⟨hrange, ?_, ?_⟩
    · rcases fin3_cases r with rfl | rfl | rfl
      · exfalso
        have hlt : (ω.2 : ℝ) < 1 / 3 := by
          refine (ternaryBin_eq_zero_iff _).mp ?_; norm_num at hr; exact hr.symm
        linarith
      · have hpos : 0 < (volume : Measure unitInterval).real (ternarySlice c) := by
          rw [volume_real_ternarySlice]; norm_num
        have hne := squareX_one_inter_Ico_ne_zero hpos (a := 1 / 3) (b := 2 / 3)
          (by norm_num) (by norm_num) (by norm_num)
        exact lt_of_le_of_ne measureReal_nonneg
          ((measureReal_ne_zero_iff (measure_ne_top _ _)).mpr hne).symm
      · rw [squareX_one_inter_top_row_eq, squareMeasure_real_rect, volume_real_ternarySlice,
          volume_real_ternarySlice]; norm_num
    · have hle : squareMeasure.real (squareX ⁻¹' {1} ∩ (ternarySlice c ×ˢ ternarySlice r)) ≤
          squareMeasure.real (ternarySlice c ×ˢ ternarySlice r) :=
        measureReal_mono Set.inter_subset_right
      rw [squareMeasure_real_rect, volume_real_ternarySlice, volume_real_ternarySlice] at hle
      linarith

/-- Area of `literalMatchedRegion squareMeasure squareX gridMatchingZ 1` is `2 / 3`. -/
theorem squareMeasure_real_literalMatchedRegion_grid_one :
    squareMeasure.real (literalMatchedRegion squareMeasure squareX gridMatchingZ 1) = 2 / 3 := by
  have hprod : {ω : SquareSpace | (1 / 3 : ℝ) ≤ (ω.2 : ℝ)} =
      Set.univ ×ˢ {v : unitInterval | (1 / 3 : ℝ) ≤ (v : ℝ)} := by ext ⟨u, v⟩; simp
  rw [literalMatchedRegion_grid_one, hprod, squareMeasure_real_rect, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_mul, volume_real_Ici_coe (by norm_num) (by norm_num)]; norm_num

/-- On the `3 × 3` grid (`squareX`, `gridMatchingZ`), there exists a top-row cell `z_top` in
`covariateProductRange gridMatchingZ 1` belonging to `literalMatchedStrata` (with treated joint
probability `1 / 9 ∈ (0, 1)`) whose untreated `X = 0` intersection has measure `0`, so
`z_top ∉ matchedStrata`, `literalMatchedStrata ≠ matchedStrata`, and `literalMatchedRegion` has
measure `2 / 3` whereas `matchedRegion` has measure `1 / 3`. -/
theorem literalMatchedStrata_ne_matchedStrata_grid :
    (∃ z_top ∈ covariateProductRange gridMatchingZ 1,
      z_top ∈ literalMatchedStrata squareMeasure squareX gridMatchingZ 1 ∧
        squareMeasure.real
          (squareX ⁻¹' {1} ∩ covariatePrefix gridMatchingZ 1 ⁻¹' {z_top}) = 1 / 9 ∧
        squareMeasure
          (squareX ⁻¹' {0} ∩ covariatePrefix gridMatchingZ 1 ⁻¹' {z_top}) = 0 ∧
        z_top ∉ matchedStrata squareMeasure squareX gridMatchingZ 1) ∧
      literalMatchedStrata squareMeasure squareX gridMatchingZ 1 ≠
        matchedStrata squareMeasure squareX gridMatchingZ 1 ∧
      squareMeasure.real (literalMatchedRegion squareMeasure squareX gridMatchingZ 1) = 2 / 3 ∧
      squareMeasure.real (matchedRegion squareMeasure squareX gridMatchingZ 1) = 1 / 3 := by
  let z_top : Fin 1 → ℝ := ![3 * ((2 : Fin 3) : ℝ) + ((0 : Fin 3) : ℝ)]
  have hz_range : z_top ∈ covariateProductRange gridMatchingZ 1 := by
    rw [mem_covariateProductRange_iff]
    intro j; fin_cases j; refine ⟨(0, 1), ?_⟩
    have hv : ternaryBin (((1 : unitInterval) : ℝ)) = 2 := by
      rw [ternaryBin_eq_two_iff]; norm_num
    have hu : ternaryBin (((0 : unitInterval) : ℝ)) = 0 := by
      rw [ternaryBin_eq_zero_iff]; norm_num
    dsimp only [z_top]; rw [gridMatchingZ_zero]; dsimp only; rw [hv, hu]; norm_num
  have h1_area :
      squareMeasure.real (squareX ⁻¹' {1} ∩ covariatePrefix gridMatchingZ 1 ⁻¹' {z_top}) =
        1 / 9 := by
    rw [preimage_covariatePrefix_grid_one_eq 2 0, squareX_one_inter_top_row_eq,
      squareMeasure_real_rect, volume_real_ternarySlice, volume_real_ternarySlice]; norm_num
  have h0_zero :
      squareMeasure (squareX ⁻¹' {0} ∩ covariatePrefix gridMatchingZ 1 ⁻¹' {z_top}) = 0 := by
    rw [preimage_covariatePrefix_grid_one_eq 2 0, squareX_zero_inter_row_two_empty, measure_empty]
  have hz_lit : z_top ∈ literalMatchedStrata squareMeasure squareX gridMatchingZ 1 := by
    rw [mem_literalMatchedStrata_iff, h1_area]; exact ⟨hz_range, by norm_num, by norm_num⟩
  have hz_not_mat : z_top ∉ matchedStrata squareMeasure squareX gridMatchingZ 1 := by
    rw [mem_matchedStrata_iff]; exact fun ⟨_, _, h0⟩ ↦ h0 h0_zero
  exact ⟨⟨z_top, hz_range, hz_lit, h1_area, h0_zero, hz_not_mat⟩,
    fun heq ↦ hz_not_mat (heq ▸ hz_lit),
    squareMeasure_real_literalMatchedRegion_grid_one,
    squareMeasure_real_matchedRegion_grid_one⟩

/-- Surjective binary measurable treatment on `SquareSpace`, equal to `0` on the bottom edge
`{ω | ω.2 = 0}` and `1` everywhere else (`P(X = 1) = 1`). -/
noncomputable def almostAllTreatedX (ω : SquareSpace) : ℝ := if (ω.2 : ℝ) = 0 then 0 else 1

/-- Unfolding identity for `almostAllTreatedX`. -/
theorem almostAllTreatedX_def (ω : SquareSpace) :
    almostAllTreatedX ω = if (ω.2 : ℝ) = 0 then 0 else 1 := by rfl
/-- `almostAllTreatedX` is a binary `{0, 1}`-valued random variable. -/
theorem isBinaryRV_almostAllTreatedX : IsBinaryRV almostAllTreatedX := fun ω ↦ by
  rw [almostAllTreatedX_def]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
/-- `almostAllTreatedX` is measurable on `SquareSpace`. -/
theorem measurable_almostAllTreatedX : Measurable almostAllTreatedX :=
  Measurable.ite
    (measurableSet_eq_fun (measurable_subtype_coe.comp measurable_snd) measurable_const)
    measurable_const measurable_const
/-- `almostAllTreatedX` is surjective onto `{0, 1}`. -/
theorem range_almostAllTreatedX : Set.range almostAllTreatedX = ({0, 1} : Set ℝ) := by
  refine Set.Subset.antisymm isBinaryRV_almostAllTreatedX.range_subset fun y hy ↦ ?_
  rcases hy with rfl | rfl <;> [exact ⟨(0, 0), by simp [almostAllTreatedX_def]⟩;
    exact ⟨(1, 1), by simp [almostAllTreatedX_def]⟩]

/-- Sequence of surjective binary measurable covariates on `SquareSpace`: index `0` separates the
bottom edge `{ω | ω.2 = 0}` from `{ω | ω.2 ≠ 0}`, and indices `≥ 1` split horizontally along
`leftHalf`. -/
noncomputable def boundarySplitZ : ℕ → SquareSpace → ℝ
  | 0, ω => if (ω.2 : ℝ) = 0 then 1 else 0
  | _ + 1, ω => leftHalf.indicator 1 ω

/-- Evaluates `boundarySplitZ 0` on `SquareSpace`. -/
@[simp, grind =] theorem boundarySplitZ_zero (ω : SquareSpace) :
    boundarySplitZ 0 ω = if (ω.2 : ℝ) = 0 then 1 else 0 := by rfl
/-- Evaluates `boundarySplitZ 1` on `SquareSpace`. -/
@[simp, grind =] theorem boundarySplitZ_one (ω : SquareSpace) :
    boundarySplitZ 1 ω = leftHalf.indicator 1 ω := by rfl
/-- Every covariate `boundarySplitZ k` is binary `{0, 1}`-valued. -/
theorem isBinaryRV_boundarySplitZ (k : ℕ) : IsBinaryRV (boundarySplitZ k) := by
  match k with
  | 0 => intro ω; rw [boundarySplitZ_zero]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  | _ + 1 => exact isBinaryRV_squareProdY
/-- Every covariate `boundarySplitZ k` is measurable on `SquareSpace`. -/
theorem measurable_boundarySplitZ (k : ℕ) : Measurable (boundarySplitZ k) := by
  match k with
  | 0 =>
    exact Measurable.ite
      (measurableSet_eq_fun (measurable_subtype_coe.comp measurable_snd) measurable_const)
      measurable_const measurable_const
  | _ + 1 => exact measurable_const.indicator measurableSet_leftHalf
/-- Every `boundarySplitZ k` (in particular `k = 0` and `k = 1`) has exact range `{0, 1}`. -/
theorem range_boundarySplitZ (k : ℕ) : Set.range (boundarySplitZ k) = ({0, 1} : Set ℝ) := by
  match k with
  | 0 =>
    refine Set.Subset.antisymm (isBinaryRV_boundarySplitZ 0).range_subset fun y hy ↦ ?_
    rcases hy with rfl | rfl <;> [exact ⟨(1, 1), by simp [boundarySplitZ_zero]⟩;
      exact ⟨(0, 0), by simp [boundarySplitZ_zero]⟩]
  | _ + 1 => exact range_squareProdY

private theorem squareMeasure_bottomEdge :
    squareMeasure {ω : SquareSpace | (ω.2 : ℝ) = 0} = 0 := by
  have hprod : {ω : SquareSpace | (ω.2 : ℝ) = 0} = Set.univ ×ˢ Set.Iic (0 : unitInterval) := by
    ext ⟨u, v⟩; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Iic,
      ← Subtype.coe_le_coe, show ((0 : unitInterval) : ℝ) = 0 from rfl]
    exact ⟨le_of_eq, fun h ↦ le_antisymm h (unitInterval.nonneg v)⟩
  rw [squareMeasure_def, hprod, Measure.prod_prod, unitInterval.volume_Iic]; simp
private theorem squareMeasure_real_diff_bottomEdge (A : Set SquareSpace) :
    squareMeasure.real (A \ {ω : SquareSpace | (ω.2 : ℝ) = 0}) = squareMeasure.real A := by
  have hB : MeasurableSet {ω : SquareSpace | (ω.2 : ℝ) = 0} :=
    measurableSet_eq_fun (measurable_subtype_coe.comp measurable_snd) measurable_const
  have hinter0 : squareMeasure (A ∩ {ω : SquareSpace | (ω.2 : ℝ) = 0}) = 0 :=
    measure_mono_null Set.inter_subset_right squareMeasure_bottomEdge
  have hsplit := measure_inter_add_sdiff A hB (μ := squareMeasure)
  rw [hinter0, zero_add] at hsplit; rw [measureReal_def, measureReal_def, hsplit]
private theorem treated_inter_prefix_empty_of_snd_zero {k : ℕ} (hk : 0 < k) {ω : SquareSpace}
    (hv : (ω.2 : ℝ) = 0) :
    almostAllTreatedX ⁻¹' {1} ∩
      covariatePrefix boundarySplitZ k ⁻¹' {covariatePrefix boundarySplitZ k ω} = ∅ := by
  ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
    almostAllTreatedX_def, Set.mem_empty_iff_false, iff_false, not_and]
  intro hp1 hpZ
  have hp0 : boundarySplitZ 0 p = boundarySplitZ 0 ω := congrFun hpZ ⟨0, hk⟩
  rw [boundarySplitZ_zero, boundarySplitZ_zero] at hp0
  split_ifs at hp0 hp1 <;> exact zero_ne_one (by assumption)

/-- At `k = 1`, `literalMatchedRegion squareMeasure almostAllTreatedX boundarySplitZ 1` is empty
because the bottom-edge stratum has treated probability `0` while the interior stratum has treated
probability `1` (violating `< 1`). -/
theorem literalMatchedRegion_one_eq_empty :
    literalMatchedRegion squareMeasure almostAllTreatedX boundarySplitZ 1 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro ω hω
  rw [mem_literalMatchedRegion_iff, mem_literalMatchedStrata_iff] at hω
  by_cases hv : (ω.2 : ℝ) = 0
  · rw [treated_inter_prefix_empty_of_snd_zero Nat.zero_lt_one hv, measureReal_def,
      measure_empty, ENNReal.toReal_zero] at hω; exact lt_irrefl 0 hω.2.1
  · have hinter : almostAllTreatedX ⁻¹' {1} ∩
        covariatePrefix boundarySplitZ 1 ⁻¹' {covariatePrefix boundarySplitZ 1 ω} =
          Set.univ \ {p : SquareSpace | (p.2 : ℝ) = 0} := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        almostAllTreatedX_def, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hp1, _⟩ hp0 ↦ by simp [hp0] at hp1, fun hp_ne ↦
        ⟨by simp [hp_ne], funext fun j ↦ by fin_cases j; simp [hv, hp_ne]⟩⟩
    have hreal : squareMeasure.real (Set.univ \ {p : SquareSpace | (p.2 : ℝ) = 0}) = 1 := by
      rw [squareMeasure_real_diff_bottomEdge, measureReal_def, measure_univ, ENNReal.toReal_one]
    rw [hinter, hreal] at hω; exact lt_irrefl 1 hω.2.2

private theorem literalMatchedRegion_two_eq :
    literalMatchedRegion squareMeasure almostAllTreatedX boundarySplitZ 2 =
      Set.univ \ {ω : SquareSpace | (ω.2 : ℝ) = 0} := by
  classical
  ext ω; rw [mem_literalMatchedRegion_iff, mem_literalMatchedStrata_iff]
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, hpos, _⟩ hv0 ↦ ?_, fun hv_ne ↦
    ⟨covariatePrefix_mem_covariateProductRange boundarySplitZ 2 ω, ?_⟩⟩
  · rw [treated_inter_prefix_empty_of_snd_zero (by decide) hv0, measureReal_def,
      measure_empty, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
  · have hinter : almostAllTreatedX ⁻¹' {1} ∩
        covariatePrefix boundarySplitZ 2 ⁻¹' {covariatePrefix boundarySplitZ 2 ω} =
          (if ω ∈ leftHalf then leftHalf else leftHalfᶜ) \ {p : SquareSpace | (p.2 : ℝ) = 0} := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        almostAllTreatedX_def, Set.mem_sdiff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hp1, hpZ⟩ ↦ ?_, fun ⟨hpS, hp_ne⟩ ↦ ⟨by simp [hp_ne], funext fun j ↦ ?_⟩⟩
      · have hp_ne : (p.2 : ℝ) ≠ 0 := fun h0 ↦ by simp [h0] at hp1
        have hp1_eq : leftHalf.indicator (1 : SquareSpace → ℝ) p =
            leftHalf.indicator (1 : SquareSpace → ℝ) ω := congrFun hpZ 1
        refine ⟨?_, hp_ne⟩; split_ifs with hL
        · by_contra hnot; rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hL] at hp1_eq
          exact zero_ne_one hp1_eq
        · intro hpL; rw [Set.indicator_of_mem hpL, Set.indicator_of_notMem hL] at hp1_eq
          exact one_ne_zero hp1_eq
      · fin_cases j
        · simp [hv_ne, hp_ne]
        · split_ifs at hpS with hL <;>
            [simp [Set.indicator_of_mem hL, Set.indicator_of_mem hpS];
              simp [Set.indicator_of_notMem hL, Set.indicator_of_notMem hpS]]
    rw [hinter, squareMeasure_real_diff_bottomEdge]
    split_ifs <;> [rw [squareMeasure_real_leftHalf]; rw [squareMeasure_real_leftHalf_compl]] <;>
      exact ⟨by norm_num, by norm_num⟩

/-- At `k = 2`, `literalMatchedRegion squareMeasure almostAllTreatedX boundarySplitZ 2` has full
measure `1` because `boundarySplitZ 1` splits `{ω | ω.2 ≠ 0}` into two cells of treated probability
`1 / 2 ∈ (0, 1)`. -/
theorem squareMeasure_real_literalMatchedRegion_two :
    squareMeasure.real (literalMatchedRegion squareMeasure almostAllTreatedX boundarySplitZ 2) =
      1 := by
  rw [literalMatchedRegion_two_eq, squareMeasure_real_diff_bottomEdge, measureReal_def,
    measure_univ, ENNReal.toReal_one]

/-- Direct `SquareSpace` counterexample showing that `literalMatchedRegion` fails to be nested as
additional matching covariates are added when `P(X = 1) = 1`. -/
theorem not_literalMatchedRegion_two_subset_one :
    ¬ (literalMatchedRegion squareMeasure almostAllTreatedX boundarySplitZ 2 ⊆
        literalMatchedRegion squareMeasure almostAllTreatedX boundarySplitZ 1) := fun hsub ↦ by
  have hmem : ((1, 1) : SquareSpace) ∈
      literalMatchedRegion squareMeasure almostAllTreatedX boundarySplitZ 2 := by
    rw [literalMatchedRegion_two_eq]; simp
  have hemp := hsub hmem; rw [literalMatchedRegion_one_eq_empty] at hemp; exact hemp

end MatchingErrataWitnesses

end Papers.arxiv_1907_01672
