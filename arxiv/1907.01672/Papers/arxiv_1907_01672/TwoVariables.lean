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

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# Causal Inference on Two Variables over Probability Spaces

This module formalizes the measure-theoretic foundations of two-variable causal models from
Sections 2, 3, and Appendix A of Irineo Cabreros and John D. Storey, *"Causal models on
probability spaces"* (`arXiv:1907.01672v1`), under standard Lean axioms.

Potential outcome random variables live on the same measurable sample space `(Ω, P)` as the
observed random variables, linked via indicator switching rather than informal counterfactual
semantics.

## Main declarations

* `Papers.arxiv_1907_01672.probLaw`, `Papers.arxiv_1907_01672.jointProbLaw`,
  `Papers.arxiv_1907_01672.condProbLaw`: univariate, bivariate, and event-conditioned pushforward
  probability laws, marginal recovery, rectangle characterization of independence
  (`indepFun_iff_jointProbLaw_prod`), product-space lift independence (`indepFun_fst_snd_prod`),
  and finite-range discrete expectation (`integral_eq_sum_range_mul_measureReal`).
* `Papers.arxiv_1907_01672.IsBinaryRV`, `Papers.arxiv_1907_01672.eventIndicator`: binary
  `{0, 1}`-valued random variables and event indicator random variables `I_{X = x}`.
* `Papers.arxiv_1907_01672.avgObservedEffect`, `Papers.arxiv_1907_01672.empiricalAOE`,
  `Papers.arxiv_1907_01672.tendsto_empiricalAOE_ae`: population Average Observed Effect (AOE),
  its finite-sample estimator, and strong-law almost-sure consistency.
* `Papers.arxiv_1907_01672.switchedOutcome`: potential-outcome switching identity
  `Y(ω) = I_0(ω) Y_0(ω) + I_1(ω) Y_1(ω)` and armwise consistency equivalences.
* `Papers.arxiv_1907_01672.IsCausal`, `Papers.arxiv_1907_01672.avgCausalEffect`,
  `Papers.arxiv_1907_01672.isCausal_of_avgCausalEffect_ne_zero`,
  `Papers.arxiv_1907_01672.measure_sdiff_ne_of_avgCausalEffect_ne_zero`,
  `Papers.arxiv_1907_01672.binary_isCausal_of_avgCausalEffect_ne_zero`: measure-theoretic
  causality on potential outcomes, the Average Causal Effect (ACE), and proof that nonzero ACE
  implies causality.
* `Papers.arxiv_1907_01672.avgObservedEffect_eq_avgCausalEffect_of_indepFun`: equality
  `AOE = ACE` when treatment is independent of the potential outcome pair `(Y₀, Y₁)`.
* `Papers.arxiv_1907_01672.ExperimentalRandomization`: product-space model of experimental
  randomization `(Ω × Ω_R, P × P_R)`, proving `AOE = ACE`
  (`ExperimentalRandomization.avgObservedEffect_rand_eq_avgCausalEffect`) and recovery of marginal
  potential-outcome laws from observed conditional laws
  (`ExperimentalRandomization.condProbLaw_randY_zero`,
  `ExperimentalRandomization.condProbLaw_randY_one`,
  `ExperimentalRandomization.condProbLaw_randY_eq_probLaw`), instantiated canonically on fair
  coin-flip randomization (`fairCoinRandomization`).

## Source correspondence

* Section 2 & Appendix A (`sec:review`, `app:detailed_background`, Equations `eq:expectation`,
  `eq:conditional_law`, `eq:product`): `probLaw`, `jointProbLaw`, `probLaw_fst_eq_jointProbLaw`,
  `probLaw_snd_eq_jointProbLaw`, `indepFun_iff_jointProbLaw_prod`, `indepFun_fst_snd_prod`,
  `condProbLaw`, `condProbLaw_real_singleton`, `integral_eq_sum_range_mul_measureReal`.
* Section 3.1 (`sec:smoking_lung`, Equation `eq:aoe`): `IsBinaryRV`, `eventIndicator`,
  `avgObservedEffect`, `empiricalAOE`, `tendsto_empiricalAOE_ae`.
* Section 3.2 (`sec:potential_outcomes`, Equation `eq:marginalization_simple`): `switchedOutcome`,
  `switchedOutcome_congr_on_arms`, `IsBinaryRV.eq_switchedOutcome_iff`.
* Section 3.3 (`sec:causal_effects`, Definition 2 `def:causal_definition`, Equation `eq:ace`,
  Corollary 1 `cor:ace_causation`): `IsCausal`, `avgCausalEffect`,
  `isCausal_of_avgCausalEffect_ne_zero`, `measure_sdiff_ne_of_avgCausalEffect_ne_zero`,
  `binary_isCausal_of_avgCausalEffect_ne_zero`.
* Section 3.4 (`sec:randomization`, Definition 3 `def:randomization_definition`, Theorem 1
  `thm:random`): `avgObservedEffect_eq_avgCausalEffect_of_indepFun`, `ExperimentalRandomization`,
  `ExperimentalRandomization.avgObservedEffect_rand_eq_avgCausalEffect`,
  `ExperimentalRandomization.condProbLaw_randY_zero`,
  `ExperimentalRandomization.condProbLaw_randY_one`,
  `ExperimentalRandomization.condProbLaw_randY_eq_probLaw`.

## Formalization Notes

None in Sections 2, 3, or Appendix A.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_1907_01672

/-! ### Section 2 & Appendix A: Probability Laws, Conditional Laws, and Product Spaces -/

section ProbabilityLaws

variable {Ω Ω₁ Ω₂ α β : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  [MeasurableSpace α] [MeasurableSpace β]

/-- The probability law (pushforward distribution) `P_X` of a random variable `X : Ω → α` with
respect to a measure `P` on `Ω`, mapping each measurable set `B` to `P (X ⁻¹' B)`. -/
noncomputable def probLaw (P : Measure Ω) (X : Ω → α) : Measure α :=
  P.map X

/-- Unfolding identity for `probLaw`. -/
theorem probLaw_def (P : Measure Ω) (X : Ω → α) : probLaw P X = P.map X := by
  rfl

/-- Evaluates the probability law `probLaw P X` on a measurable set `B` as `P (X ⁻¹' B)`. -/
@[simp, grind =]
theorem probLaw_apply {P : Measure Ω} {X : Ω → α} {B : Set α}
    (hX : Measurable X) (hB : MeasurableSet B) :
    probLaw P X B = P (X ⁻¹' B) :=
  Measure.map_apply hX hB

/-- Evaluates the real-valued probability law `(probLaw P X).real` on a measurable set `B`. -/
@[simp, grind =]
theorem probLaw_real_apply {P : Measure Ω} {X : Ω → α} {B : Set α}
    (hX : Measurable X) (hB : MeasurableSet B) :
    (probLaw P X).real B = P.real (X ⁻¹' B) :=
  map_measureReal_apply hX hB

/-- The probability law of a measurable random variable on a probability space is itself a
probability measure. -/
theorem isProbabilityMeasure_probLaw (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → α} (hX : Measurable X) :
    IsProbabilityMeasure (probLaw P X) := by
  rw [probLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance

/-- The joint probability law `P_{X, Y}` of two random variables `X : Ω → α` and `Y : Ω → β`
defined on a common measurable space `Ω`, given by the pushforward of `P` under
`ω ↦ (X ω, Y ω)`. -/
noncomputable def jointProbLaw (P : Measure Ω) (X : Ω → α) (Y : Ω → β) : Measure (α × β) :=
  P.map (fun ω ↦ (X ω, Y ω))

/-- Unfolding identity for `jointProbLaw`. -/
theorem jointProbLaw_def (P : Measure Ω) (X : Ω → α) (Y : Ω → β) :
    jointProbLaw P X Y = P.map (fun ω ↦ (X ω, Y ω)) := by
  rfl

/-- Evaluates the joint probability law `jointProbLaw P X Y` on a measurable set `B` of `α × β`. -/
@[simp, grind =]
theorem jointProbLaw_apply {P : Measure Ω} {X : Ω → α} {Y : Ω → β} {B : Set (α × β)}
    (hX : Measurable X) (hY : Measurable Y) (hB : MeasurableSet B) :
    jointProbLaw P X Y B = P ((fun ω ↦ (X ω, Y ω)) ⁻¹' B) :=
  Measure.map_apply (hX.prodMk hY) hB

/-- Evaluates the real-valued joint probability law `(jointProbLaw P X Y).real` on a measurable
set `B`. -/
@[simp, grind =]
theorem jointProbLaw_real_apply {P : Measure Ω} {X : Ω → α} {Y : Ω → β} {B : Set (α × β)}
    (hX : Measurable X) (hY : Measurable Y) (hB : MeasurableSet B) :
    (jointProbLaw P X Y).real B = P.real ((fun ω ↦ (X ω, Y ω)) ⁻¹' B) :=
  map_measureReal_apply (hX.prodMk hY) hB

/-- Evaluates `jointProbLaw P X Y` on a measurable rectangle `B₁ ×ˢ B₂` as the measure of the
intersection of preimages `X ⁻¹' B₁ ∩ Y ⁻¹' B₂`. -/
theorem jointProbLaw_prod_apply {P : Measure Ω} {X : Ω → α} {Y : Ω → β}
    {B₁ : Set α} {B₂ : Set β} (hX : Measurable X) (hY : Measurable Y)
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
    jointProbLaw P X Y (B₁ ×ˢ B₂) = P (X ⁻¹' B₁ ∩ Y ⁻¹' B₂) := by
  rw [jointProbLaw_apply hX hY (hB₁.prod hB₂)]
  rfl

/-- The joint probability law of two measurable random variables on a probability space is a
probability measure. -/
theorem isProbabilityMeasure_jointProbLaw (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) :
    IsProbabilityMeasure (jointProbLaw P X Y) := by
  rw [jointProbLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (hX.prodMk hY).aemeasurable).mpr inferInstance

/-- Recovers the first marginal probability law `P_X(B₁)` from the joint probability law evaluated
on the cylinder `B₁ ×ˢ Set.univ`. -/
theorem probLaw_fst_eq_jointProbLaw {P : Measure Ω} {X : Ω → α} {Y : Ω → β} {B₁ : Set α}
    (hX : Measurable X) (hY : Measurable Y) (hB₁ : MeasurableSet B₁) :
    probLaw P X B₁ = jointProbLaw P X Y (B₁ ×ˢ Set.univ) := by
  rw [probLaw_apply hX hB₁, jointProbLaw_prod_apply hX hY hB₁ MeasurableSet.univ,
    preimage_univ, inter_univ]

/-- Recovers the second marginal probability law `P_Y(B₂)` from the joint probability law evaluated
on the cylinder `Set.univ ×ˢ B₂`. -/
theorem probLaw_snd_eq_jointProbLaw {P : Measure Ω} {X : Ω → α} {Y : Ω → β} {B₂ : Set β}
    (hX : Measurable X) (hY : Measurable Y) (hB₂ : MeasurableSet B₂) :
    probLaw P Y B₂ = jointProbLaw P X Y (Set.univ ×ˢ B₂) := by
  rw [probLaw_apply hY hB₂, jointProbLaw_prod_apply hX hY MeasurableSet.univ hB₂,
    preimage_univ, univ_inter]

/-- Pushforward of `jointProbLaw P X Y` under the first projection recovers `probLaw P X`. -/
theorem map_fst_jointProbLaw {P : Measure Ω} {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) :
    (jointProbLaw P X Y).map Prod.fst = probLaw P X := by
  rw [jointProbLaw_def, probLaw_def, Measure.map_map measurable_fst (hX.prodMk hY)]
  rfl

/-- Pushforward of `jointProbLaw P X Y` under the second projection recovers `probLaw P Y`. -/
theorem map_snd_jointProbLaw {P : Measure Ω} {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) :
    (jointProbLaw P X Y).map Prod.snd = probLaw P Y := by
  rw [jointProbLaw_def, probLaw_def, Measure.map_map measurable_snd (hX.prodMk hY)]
  rfl

/-- Two measurable random variables `X` and `Y` are independent with respect to `P` if and only if
their joint probability law factors as `P_X(B₁) * P_Y(B₂)` on all measurable rectangles
`B₁ ×ˢ B₂`. -/
theorem indepFun_iff_jointProbLaw_prod {P : Measure Ω} {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) :
    ProbabilityTheory.IndepFun X Y P ↔
      ∀ B₁ B₂, MeasurableSet B₁ → MeasurableSet B₂ →
        jointProbLaw P X Y (B₁ ×ˢ B₂) = probLaw P X B₁ * probLaw P Y B₂ := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  constructor <;> intro h B₁ B₂ hB₁ hB₂
  · rw [jointProbLaw_prod_apply hX hY hB₁ hB₂, probLaw_apply hX hB₁, probLaw_apply hY hB₂]
    exact h B₁ B₂ hB₁ hB₂
  · have hrect := h B₁ B₂ hB₁ hB₂
    rwa [jointProbLaw_prod_apply hX hY hB₁ hB₂, probLaw_apply hX hB₁,
      probLaw_apply hY hB₂] at hrect

/-- Random variables `X : Ω₁ → α` and `Y : Ω₂ → β` defined on separate probability spaces are
independent when lifted to the product probability space `(Ω₁ × Ω₂, P₁.prod P₂)`. -/
theorem indepFun_fst_snd_prod (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X : Ω₁ → α} {Y : Ω₂ → β} (hX : Measurable X) (hY : Measurable Y) :
    ProbabilityTheory.IndepFun (fun p : Ω₁ × Ω₂ ↦ X p.1) (fun p : Ω₁ × Ω₂ ↦ Y p.2)
      (P₁.prod P₂) :=
  ProbabilityTheory.indepFun_prod hX hY

/-- For a measurable real-valued random variable `X` with finite range on a finite measure space,
the Bochner integral equals the finite sum `∑ x, x * P.real (X ⁻¹' {x})`. -/
theorem integral_eq_sum_range_mul_measureReal {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hfin : (Set.range X).Finite) :
    ∫ ω, X ω ∂P = ∑ x ∈ hfin.toFinset, x * P.real (X ⁻¹' {x}) := by
  have hpoint : ∀ ω, X ω = ∑ x ∈ hfin.toFinset, (X ⁻¹' {x}).indicator (fun _ ↦ x) ω := by
    intro ω
    rw [Finset.sum_eq_single (X ω)]
    · simp
    · intro x _ hxne
      exact indicator_of_notMem (by simp [hxne.symm]) _
    · intro hnotMem
      exact False.elim (hnotMem (hfin.mem_toFinset.mpr ⟨ω, rfl⟩))
  have hint : ∀ x ∈ hfin.toFinset, Integrable ((X ⁻¹' {x}).indicator (fun _ ↦ x)) P := fun x _ ↦
    (integrable_const x).indicator (hX (measurableSet_singleton x))
  simp_rw [hpoint]
  rw [integral_finsetSum hfin.toFinset hint]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_indicator_const x (hX (measurableSet_singleton x)), smul_eq_mul, mul_comm]

/-- Finite-discrete expectation expressed in terms of singleton values of `(probLaw P X).real`. -/
theorem integral_eq_sum_range_mul_probLaw_real {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hfin : (Set.range X).Finite) :
    ∫ ω, X ω ∂P = ∑ x ∈ hfin.toFinset, x * (probLaw P X).real {x} := by
  rw [integral_eq_sum_range_mul_measureReal hX hfin]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [probLaw_real_apply hX (measurableSet_singleton x)]

end ProbabilityLaws

section ConditionalProbabilityLaws

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]

/-- The conditional probability law `P_{Y | X = x}` of `Y` given the event `X = x`, defined as the
pushforward of the conditional measure `P[|X ⁻¹' {x}]` under `Y`. -/
noncomputable def condProbLaw (P : Measure Ω) (X : Ω → α) (x : α) (Y : Ω → β) : Measure β :=
  (P[|X ⁻¹' {x}]).map Y

/-- Unfolding identity for `condProbLaw`. -/
theorem condProbLaw_def (P : Measure Ω) (X : Ω → α) (x : α) (Y : Ω → β) :
    condProbLaw P X x Y = (P[|X ⁻¹' {x}]).map Y := by
  rfl

/-- Evaluates the conditional probability law `condProbLaw P X x Y` on a measurable set `B`. -/
theorem condProbLaw_apply {P : Measure Ω} {X : Ω → α} {x : α} {Y : Ω → β} {B : Set β}
    (hY : Measurable Y) (hx : MeasurableSet (X ⁻¹' {x})) (hB : MeasurableSet B) :
    condProbLaw P X x Y B = (P (X ⁻¹' {x}))⁻¹ * P (X ⁻¹' {x} ∩ Y ⁻¹' B) := by
  rw [condProbLaw_def, Measure.map_apply hY hB, ProbabilityTheory.cond_apply hx]

/-- When `P` is finite and the conditioning event `X ⁻¹' {x}` has nonzero measure, the conditional
probability law `condProbLaw P X x Y` of a measurable random variable `Y` is a probability
measure. -/
theorem isProbabilityMeasure_condProbLaw {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {x : α} {Y : Ω → β} (hx0 : P (X ⁻¹' {x}) ≠ 0) (hY : Measurable Y) :
    IsProbabilityMeasure (condProbLaw P X x Y) := by
  let _ : IsProbabilityMeasure (P[|X ⁻¹' {x}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hx0
  rw [condProbLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance

/-- Evaluates the real-valued conditional probability law on a singleton `{y}` as the ratio of
joint and marginal event probabilities `P(X = x, Y = y) / P(X = x)`. -/
theorem condProbLaw_real_singleton {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → α} {x : α} {Y : Ω → β} {y : β}
    (hx : MeasurableSet (X ⁻¹' {x})) (hx0 : P (X ⁻¹' {x}) ≠ 0)
    (hY : Measurable Y) (hy : MeasurableSet ({y} : Set β)) :
    (condProbLaw P X x Y).real {y} =
      P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) / P.real (X ⁻¹' {x}) := by
  have hx_real_ne : P.real (X ⁻¹' {x}) ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top P _)).mpr hx0
  rw [eq_div_iff hx_real_ne, condProbLaw_def, map_measureReal_apply hY hy, measureReal_def,
    measureReal_def, measureReal_def, ← ENNReal.toReal_mul,
    ProbabilityTheory.cond_mul_eq_inter hx (Y ⁻¹' {y}) P]

end ConditionalProbabilityLaws

/-! ### Sections 3.1–3.2: Binary Random Variables, AOE, SLLN, and Potential Outcomes -/

section BinaryAndPotentialOutcomes

variable {Ω α : Type*}

/-- Predicate asserting that a real-valued random variable `X : Ω → ℝ` takes values exclusively in
`{0, 1}`. -/
def IsBinaryRV (X : Ω → ℝ) : Prop :=
  ∀ ω, X ω = 0 ∨ X ω = 1

/-- Unfolding identity for `IsBinaryRV`. -/
theorem isBinaryRV_def (X : Ω → ℝ) : IsBinaryRV X = ∀ ω, X ω = 0 ∨ X ω = 1 := by
  rfl

/-- Pointwise characterization of `IsBinaryRV`. -/
@[simp, grind =]
theorem isBinaryRV_iff {X : Ω → ℝ} : IsBinaryRV X ↔ ∀ ω, X ω = 0 ∨ X ω = 1 :=
  Iff.rfl

/-- The range of a binary random variable is contained in `{0, 1}`. -/
theorem IsBinaryRV.range_subset {X : Ω → ℝ} (hbin : IsBinaryRV X) :
    Set.range X ⊆ ({0, 1} : Set ℝ) := by
  rintro _ ⟨ω, rfl⟩
  exact hbin ω

/-- Every binary random variable has finite range. -/
theorem IsBinaryRV.finite_range {X : Ω → ℝ} (hbin : IsBinaryRV X) :
    (Set.range X).Finite :=
  (Set.finite_singleton (0 : ℝ) |>.insert 1).subset (by
    intro y hy
    simpa [Set.mem_insert_iff, or_comm] using hbin.range_subset hy)

/-- Every binary random variable equals the `{0, 1}`-indicator of its `1`-fiber `X ⁻¹' {1}`. -/
theorem IsBinaryRV.eq_indicator_preimage_one {X : Ω → ℝ} (hbin : IsBinaryRV X) :
    X = (X ⁻¹' {1}).indicator 1 := by
  ext ω
  rcases hbin ω with h | h <;> simp [Set.indicator, h]

/-- For a binary random variable `X`, the complement of `X ⁻¹' {1}` is `X ⁻¹' {0}`. -/
theorem IsBinaryRV.preimage_one_compl {X : Ω → ℝ} (hbin : IsBinaryRV X) :
    (X ⁻¹' {1})ᶜ = X ⁻¹' {0} := by
  ext ω
  rcases hbin ω with h | h <;> simp [h]

/-- For a binary random variable `X`, the complement of `X ⁻¹' {0}` is `X ⁻¹' {1}`. -/
theorem IsBinaryRV.preimage_zero_compl {X : Ω → ℝ} (hbin : IsBinaryRV X) :
    (X ⁻¹' {0})ᶜ = X ⁻¹' {1} := by
  ext ω
  rcases hbin ω with h | h <;> simp [h]

/-- A measurable binary random variable on a finite measure space is integrable. -/
theorem IsBinaryRV.integrable [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} (hbin : IsBinaryRV X) (hX : Measurable X) :
    Integrable X P := by
  rw [hbin.eq_indicator_preimage_one]
  exact (integrable_const (1 : ℝ)).indicator (hX (measurableSet_singleton 1))

/-- The expectation of a measurable binary random variable equals the real measure of its `1`-fiber
`P.real (X ⁻¹' {1})`. -/
theorem IsBinaryRV.integral_eq_measureReal_one [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hbin : IsBinaryRV X) (hX : Measurable X) :
    ∫ ω, X ω ∂P = P.real (X ⁻¹' {1}) := by
  conv_lhs => rw [hbin.eq_indicator_preimage_one]
  simpa using integral_indicator_one (hX (measurableSet_singleton 1))

/-- For a measurable binary random variable on a probability space, the probabilities of the `0`-
and `1`-fibers sum to `1`. -/
theorem IsBinaryRV.measureReal_zero_add_one [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hbin : IsBinaryRV X) (hX : Measurable X) :
    P.real (X ⁻¹' {0}) + P.real (X ⁻¹' {1}) = 1 := by
  rw [← hbin.preimage_one_compl, add_comm,
    measureReal_add_measureReal_compl₀ (hX (measurableSet_singleton 1)).nullMeasurableSet]
  simp

/-- The real-valued indicator random variable `I_{X = x}` taking value `1` when `X ω = x` and `0`
otherwise. -/
noncomputable def eventIndicator (X : Ω → α) (x : α) : Ω → ℝ :=
  (X ⁻¹' {x}).indicator 1

/-- Unfolding identity for `eventIndicator`. -/
theorem eventIndicator_def (X : Ω → α) (x : α) :
    eventIndicator X x = (X ⁻¹' {x}).indicator 1 := by
  rfl

/-- Evaluates `eventIndicator X x ω` to `1` when `X ω = x`. -/
@[simp, grind =]
theorem eventIndicator_of_eq {X : Ω → α} {x : α} {ω : Ω} (h : X ω = x) :
    eventIndicator X x ω = 1 := by
  simp [eventIndicator, h]

/-- Evaluates `eventIndicator X x ω` to `0` when `X ω ≠ x`. -/
@[simp, grind =]
theorem eventIndicator_of_ne {X : Ω → α} {x : α} {ω : Ω} (h : X ω ≠ x) :
    eventIndicator X x ω = 0 := by
  simp [eventIndicator, h]

/-- Every event indicator `eventIndicator X x` is a binary random variable. -/
theorem eventIndicator_isBinaryRV (X : Ω → α) (x : α) :
    IsBinaryRV (eventIndicator X x) := by
  intro ω
  by_cases h : X ω = x <;> simp [h]

/-- If `X` is measurable into a measurable singleton space, then `eventIndicator X x` is
measurable. -/
theorem measurable_eventIndicator [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] {X : Ω → α} (hX : Measurable X) (x : α) :
    Measurable (eventIndicator X x) :=
  measurable_const.indicator (hX (measurableSet_singleton x))

/-- For a binary random variable `X`, the indicators of `{X = 0}` and `{X = 1}` sum to `1` at every
sample point. -/
theorem IsBinaryRV.eventIndicator_zero_add_one {X : Ω → ℝ} (hbin : IsBinaryRV X) (ω : Ω) :
    eventIndicator X 0 ω + eventIndicator X 1 ω = 1 := by
  rcases hbin ω with h | h <;> simp [h]

/-- The finite-sample plug-in estimator `widehat{AOE}_n` computed from `n` bivariate realizations
`(X i, Y i)` for `i ∈ Finset.range n`. -/
noncomputable def empiricalAOE (n : ℕ) (X Y : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, eventIndicator (X i) 1 ω * Y i ω) /
      (∑ i ∈ Finset.range n, eventIndicator (X i) 1 ω) -
    (∑ i ∈ Finset.range n, eventIndicator (X i) 0 ω * Y i ω) /
      (∑ i ∈ Finset.range n, eventIndicator (X i) 0 ω)

/-- Unfolding identity for `empiricalAOE`. -/
theorem empiricalAOE_def (n : ℕ) (X Y : ℕ → Ω → ℝ) (ω : Ω) :
    empiricalAOE n X Y ω =
      (∑ i ∈ Finset.range n, eventIndicator (X i) 1 ω * Y i ω) /
          (∑ i ∈ Finset.range n, eventIndicator (X i) 1 ω) -
        (∑ i ∈ Finset.range n, eventIndicator (X i) 0 ω * Y i ω) /
          (∑ i ∈ Finset.range n, eventIndicator (X i) 0 ω) := by
  rfl

section AOE

variable [MeasurableSpace Ω]

/-- Integral with respect to the conditional probability measure `P[|s]` coincides with the Bochner
set average `⨍ ω in s, Y ω ∂P`. -/
private theorem integral_cond_eq_setAverage (P : Measure Ω) (s : Set Ω) (Y : Ω → ℝ) :
    ∫ ω, Y ω ∂(P[|s]) = ⨍ ω in s, Y ω ∂P := by
  rw [setAverage_eq', ProbabilityTheory.cond]

/-- The Average Observed Effect `AOE = 𝔼[Y | X = 1] - 𝔼[Y | X = 0]` of a treatment variable `X`
on an observed response `Y` with respect to `P`. -/
noncomputable def avgObservedEffect (P : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  (∫ ω, Y ω ∂(P[|X ⁻¹' {1}])) - (∫ ω, Y ω ∂(P[|X ⁻¹' {0}]))

/-- Unfolding identity for `avgObservedEffect`. -/
theorem avgObservedEffect_def (P : Measure Ω) (X Y : Ω → ℝ) :
    avgObservedEffect P X Y =
      (∫ ω, Y ω ∂(P[|X ⁻¹' {1}])) - (∫ ω, Y ω ∂(P[|X ⁻¹' {0}])) := by
  rfl

/-- Expresses `avgObservedEffect` as the difference of Bochner set averages on `X ⁻¹' {1}` and
`X ⁻¹' {0}`. -/
theorem avgObservedEffect_eq_setAverage_sub (P : Measure Ω) (X Y : Ω → ℝ) :
    avgObservedEffect P X Y =
      (⨍ ω in X ⁻¹' {1}, Y ω ∂P) - (⨍ ω in X ⁻¹' {0}, Y ω ∂P) := by
  rw [avgObservedEffect_def, integral_cond_eq_setAverage, integral_cond_eq_setAverage]

/-- For a binary response `Y` and nonzero conditioning events `X = 1` and `X = 0`, the Average
Observed Effect equals `P(X = 1, Y = 1) / P(X = 1) - P(X = 0, Y = 1) / P(X = 0)`. -/
theorem avgObservedEffect_binary {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hbinY : IsBinaryRV Y)
    (hX1 : P (X ⁻¹' {1}) ≠ 0) (hX0 : P (X ⁻¹' {0}) ≠ 0) :
    avgObservedEffect P X Y =
      P.real (X ⁻¹' {1} ∩ Y ⁻¹' {1}) / P.real (X ⁻¹' {1}) -
        P.real (X ⁻¹' {0} ∩ Y ⁻¹' {1}) / P.real (X ⁻¹' {0}) := by
  have arm_eq : ∀ x : ℝ, P (X ⁻¹' {x}) ≠ 0 →
      (∫ ω, Y ω ∂(P[|X ⁻¹' {x}])) =
        P.real (X ⁻¹' {x} ∩ Y ⁻¹' {1}) / P.real (X ⁻¹' {x}) := by
    intro x hx0
    let _ : IsProbabilityMeasure (P[|X ⁻¹' {x}]) :=
      ProbabilityTheory.cond_isProbabilityMeasure hx0
    rw [hbinY.integral_eq_measureReal_one hY,
      ← map_measureReal_apply hY (measurableSet_singleton 1), ← condProbLaw_def,
      condProbLaw_real_singleton (hX (measurableSet_singleton x)) hx0 hY
        (measurableSet_singleton 1)]
  rw [avgObservedEffect_def, arm_eq 1 hX1, arm_eq 0 hX0]

/-- Helper strong-law convergence for a single treatment arm `x` of the empirical conditional
mean. -/
private theorem tendsto_empiricalArm_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℕ → Ω → ℝ} {x : ℝ}
    (hindep : Pairwise fun i j ↦
      ProbabilityTheory.IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i,
      ProbabilityTheory.IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX0 : Measurable (X 0)) (hY0 : Integrable (Y 0) P) (hx_ne : P (X 0 ⁻¹' {x}) ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ (∑ i ∈ Finset.range n, eventIndicator (X i) x ω * Y i ω) /
        (∑ i ∈ Finset.range n, eventIndicator (X i) x ω))
      atTop (𝓝 (∫ ω, Y 0 ω ∂(P[|X 0 ⁻¹' {x}]))) := by
  let φNum : ℝ × ℝ → ℝ := fun p ↦ ({x} : Set ℝ).indicator 1 p.1 * p.2
  let φDen : ℝ × ℝ → ℝ := fun p ↦ ({x} : Set ℝ).indicator 1 p.1
  have hφDen_meas : Measurable φDen :=
    (measurable_const.indicator (measurableSet_singleton x)).comp measurable_fst
  have hφNum_meas : Measurable φNum := hφDen_meas.mul measurable_snd
  have hNum_eq : ∀ i ω, φNum (X i ω, Y i ω) = eventIndicator (X i) x ω * Y i ω := by
    intro i ω
    by_cases h : X i ω = x <;> simp [φNum, eventIndicator, Set.indicator, h]
  have hDen_eq : ∀ i ω, φDen (X i ω, Y i ω) = eventIndicator (X i) x ω := by
    intro i ω
    by_cases h : X i ω = x <;> simp [φDen, eventIndicator, Set.indicator, h]
  have hNum0_ind : (fun ω ↦ eventIndicator (X 0) x ω * Y 0 ω) = (X 0 ⁻¹' {x}).indicator (Y 0) := by
    ext ω
    by_cases h : X 0 ω = x <;> simp [eventIndicator, Set.indicator, h]
  have hNum_int : Integrable (fun ω ↦ φNum (X 0 ω, Y 0 ω)) P := by
    simp_rw [hNum_eq, hNum0_ind]
    exact hY0.indicator (hX0 (measurableSet_singleton x))
  have hDen_int : Integrable (fun ω ↦ φDen (X 0 ω, Y 0 ω)) P := by
    simp_rw [hDen_eq, eventIndicator_def]
    exact (integrable_const (1 : ℝ)).indicator (hX0 (measurableSet_singleton x))
  have hNum_slln := ProbabilityTheory.strong_law_ae_real
    (fun i ω ↦ φNum (X i ω, Y i ω)) hNum_int
    (fun i j hij ↦ (hindep hij).comp hφNum_meas hφNum_meas)
    (fun i ↦ (hident i).comp hφNum_meas)
  have hDen_slln := ProbabilityTheory.strong_law_ae_real
    (fun i ω ↦ φDen (X i ω, Y i ω)) hDen_int
    (fun i j hij ↦ (hindep hij).comp hφDen_meas hφDen_meas)
    (fun i ↦ (hident i).comp hφDen_meas)
  have hNum_exp : (∫ ω, φNum (X 0 ω, Y 0 ω) ∂P) = ∫ ω in X 0 ⁻¹' {x}, Y 0 ω ∂P := by
    simp_rw [hNum_eq, hNum0_ind]
    exact integral_indicator (hX0 (measurableSet_singleton x))
  have hDen_exp : (∫ ω, φDen (X 0 ω, Y 0 ω) ∂P) = P.real (X 0 ⁻¹' {x}) := by
    simp_rw [hDen_eq, eventIndicator_def]
    simpa using integral_indicator_one (hX0 (measurableSet_singleton x))
  have hDen_ne : P.real (X 0 ⁻¹' {x}) ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top P _)).mpr hx_ne
  filter_upwards [hNum_slln, hDen_slln] with ω hωNum hωDen
  rw [hNum_exp] at hωNum
  rw [hDen_exp] at hωDen
  have hdiv := hωNum.div hωDen hDen_ne
  have hlim_eq :
      (∫ ω' in X 0 ⁻¹' {x}, Y 0 ω' ∂P) / P.real (X 0 ⁻¹' {x}) =
        ∫ ω', Y 0 ω' ∂(P[|X 0 ⁻¹' {x}]) := by
    rw [integral_cond_eq_setAverage, setAverage_eq, smul_eq_mul, div_eq_inv_mul]
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Ici_mem_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  simp only [Pi.div_apply, hNum_eq, hDen_eq]
  exact div_div_div_cancel_right₀ hn0 _ _

/-- Almost-sure strong-law consistency of the sample estimator `empiricalAOE`: for pairwise
independent and identically distributed bivariate samples `(X i, Y i)` with measurable `X 0`,
integrable `Y 0`, and positive probabilities for both treatment arms `X 0 = 1` and `X 0 = 0`,
`empiricalAOE n X Y` converges almost surely to `avgObservedEffect P (X 0) (Y 0)`. -/
theorem tendsto_empiricalAOE_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦
      ProbabilityTheory.IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) P)
    (hident : ∀ i,
      ProbabilityTheory.IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX0 : Measurable (X 0)) (hY0_int : Integrable (Y 0) P)
    (hX1_ne : P (X 0 ⁻¹' {1}) ≠ 0) (hX0_ne : P (X 0 ⁻¹' {0}) ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empiricalAOE n X Y ω) atTop
      (𝓝 (avgObservedEffect P (X 0) (Y 0))) := by
  have h1 := tendsto_empiricalArm_ae hindep hident hX0 hY0_int hX1_ne
  have h0 := tendsto_empiricalArm_ae hindep hident hX0 hY0_int hX0_ne
  filter_upwards [h1, h0] with ω hω1 hω0
  simpa only [empiricalAOE_def, avgObservedEffect_def] using hω1.sub hω0

/-- Almost-sure consistency of `empiricalAOE` specialized to mutually independent and identically
distributed binary response samples. -/
theorem tendsto_empiricalAOE_ae_binary {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℕ → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hident : ∀ i,
      ProbabilityTheory.IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (hX0 : Measurable (X 0)) (hY0 : Measurable (Y 0)) (hbinY0 : IsBinaryRV (Y 0))
    (hX1_ne : P (X 0 ⁻¹' {1}) ≠ 0) (hX0_ne : P (X 0 ⁻¹' {0}) ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empiricalAOE n X Y ω) atTop
      (𝓝 (avgObservedEffect P (X 0) (Y 0))) :=
  tendsto_empiricalAOE_ae (fun _ _ hij ↦ hindep.indepFun hij) hident hX0
    (hbinY0.integrable hY0) hX1_ne hX0_ne

end AOE

/-- The potential-outcome switching map `Y(ω) = I_0(ω) Y_0(ω) + I_1(ω) Y_1(ω)` linking an observed
response random variable to potential outcomes `Y₀` and `Y₁` via the treatment `X`. -/
noncomputable def switchedOutcome (X Y₀ Y₁ : Ω → ℝ) (ω : Ω) : ℝ :=
  eventIndicator X 0 ω * Y₀ ω + eventIndicator X 1 ω * Y₁ ω

/-- Unfolding identity for `switchedOutcome`. -/
theorem switchedOutcome_def (X Y₀ Y₁ : Ω → ℝ) :
    switchedOutcome X Y₀ Y₁ =
      fun ω ↦ eventIndicator X 0 ω * Y₀ ω + eventIndicator X 1 ω * Y₁ ω := by
  rfl

/-- Pointwise evaluation of `switchedOutcome`. -/
@[simp, grind =]
theorem switchedOutcome_apply (X Y₀ Y₁ : Ω → ℝ) (ω : Ω) :
    switchedOutcome X Y₀ Y₁ ω = eventIndicator X 0 ω * Y₀ ω + eventIndicator X 1 ω * Y₁ ω := by
  rfl

/-- When `X ω = 0`, `switchedOutcome X Y₀ Y₁ ω` evaluates to `Y₀ ω`. -/
theorem switchedOutcome_of_zero {X Y₀ Y₁ : Ω → ℝ} {ω : Ω} (h : X ω = 0) :
    switchedOutcome X Y₀ Y₁ ω = Y₀ ω := by
  simp [switchedOutcome, h]

/-- When `X ω = 1`, `switchedOutcome X Y₀ Y₁ ω` evaluates to `Y₁ ω`. -/
theorem switchedOutcome_of_one {X Y₀ Y₁ : Ω → ℝ} {ω : Ω} (h : X ω = 1) :
    switchedOutcome X Y₀ Y₁ ω = Y₁ ω := by
  simp [switchedOutcome, h]

/-- Measurability of `switchedOutcome X Y₀ Y₁` from measurability of `X`, `Y₀`, and `Y₁`. -/
theorem Measurable.switchedOutcome [MeasurableSpace Ω] {X Y₀ Y₁ : Ω → ℝ}
    (hX : Measurable X) (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁) :
    Measurable (switchedOutcome X Y₀ Y₁) :=
  ((measurable_eventIndicator hX 0).mul hY₀).add ((measurable_eventIndicator hX 1).mul hY₁)

/-- Integrability of `switchedOutcome X Y₀ Y₁` when `X` is measurable and `Y₀`, `Y₁` are
integrable. -/
theorem Integrable.switchedOutcome [MeasurableSpace Ω] {P : Measure Ω} {X Y₀ Y₁ : Ω → ℝ}
    (hX : Measurable X) (hY₀ : Integrable Y₀ P) (hY₁ : Integrable Y₁ P) :
    Integrable (switchedOutcome X Y₀ Y₁) P := by
  have h0 : (fun ω ↦ eventIndicator X 0 ω * Y₀ ω) = (X ⁻¹' {0}).indicator Y₀ := by
    ext ω
    by_cases h : X ω = 0 <;> simp [eventIndicator, Set.indicator, h]
  have h1 : (fun ω ↦ eventIndicator X 1 ω * Y₁ ω) = (X ⁻¹' {1}).indicator Y₁ := by
    ext ω
    by_cases h : X ω = 1 <;> simp [eventIndicator, Set.indicator, h]
  rw [switchedOutcome_def]
  exact (h0 ▸ hY₀.indicator (hX (measurableSet_singleton 0))).add
    (h1 ▸ hY₁.indicator (hX (measurableSet_singleton 1)))

/-- If `X`, `Y₀`, and `Y₁` are binary random variables, then `switchedOutcome X Y₀ Y₁` is also a
binary random variable. -/
theorem IsBinaryRV.switchedOutcome {X Y₀ Y₁ : Ω → ℝ}
    (hX : IsBinaryRV X) (hY₀ : IsBinaryRV Y₀) (hY₁ : IsBinaryRV Y₁) :
    IsBinaryRV (switchedOutcome X Y₀ Y₁) := by
  intro ω
  rcases hX ω with h0 | h1
  · rw [switchedOutcome_of_zero h0]
    exact hY₀ ω
  · rw [switchedOutcome_of_one h1]
    exact hY₁ ω

/-- Distinct potential outcome pairs `(Y₀, Y₁)` and `(Y₀', Y₁')` that agree on the observed fibers
`X ⁻¹' {0}` and `X ⁻¹' {1}` of a binary treatment `X` yield the exact same observed
`switchedOutcome` (the fundamental problem of causal inference). -/
theorem switchedOutcome_congr_on_arms {X Y₀ Y₁ Y₀' Y₁' : Ω → ℝ}
    (hX : IsBinaryRV X) (h₀ : Set.EqOn Y₀ Y₀' (X ⁻¹' {0})) (h₁ : Set.EqOn Y₁ Y₁' (X ⁻¹' {1})) :
    switchedOutcome X Y₀ Y₁ = switchedOutcome X Y₀' Y₁' := by
  ext ω
  rcases hX ω with hx0 | hx1
  · rw [switchedOutcome_of_zero hx0, switchedOutcome_of_zero hx0, h₀ hx0]
  · rw [switchedOutcome_of_one hx1, switchedOutcome_of_one hx1, h₁ hx1]

/-- For a binary treatment `X`, an observed variable `Y` satisfies `Y = switchedOutcome X Y₀ Y₁`
if and only if `Y` agrees with `Y₀` on `X ⁻¹' {0}` and with `Y₁` on `X ⁻¹' {1}`. -/
theorem IsBinaryRV.eq_switchedOutcome_iff {X Y Y₀ Y₁ : Ω → ℝ} (hbin : IsBinaryRV X) :
    Y = Papers.arxiv_1907_01672.switchedOutcome X Y₀ Y₁ ↔
      Set.EqOn Y Y₀ (X ⁻¹' {0}) ∧ Set.EqOn Y Y₁ (X ⁻¹' {1}) := by
  constructor
  · rintro rfl
    exact ⟨fun ω h0 ↦ switchedOutcome_of_zero h0, fun ω h1 ↦ switchedOutcome_of_one h1⟩
  · rintro ⟨h₀, h₁⟩
    ext ω
    rcases hbin ω with hx0 | hx1
    · rw [switchedOutcome_of_zero hx0, h₀ hx0]
    · rw [switchedOutcome_of_one hx1, h₁ hx1]

end BinaryAndPotentialOutcomes

/-! ### Section 3.3: Formal Definition of Causality, ACE, and Nonzero ACE Implies Causality -/

section CausalEffects

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Measure-theoretic definition of two-variable causality (`X → Y`): a binary treatment with
potential outcomes `(Y₀, Y₁)` is causal with respect to `P` when `Y₀ ω ≠ Y₁ ω` throughout a
measurable event `F` of nonzero `P`-measure. -/
def IsCausal (P : Measure Ω) (Y₀ Y₁ : Ω → ℝ) : Prop :=
  ∃ F : Set Ω, MeasurableSet F ∧ P F ≠ 0 ∧ ∀ ω ∈ F, Y₀ ω ≠ Y₁ ω

/-- Unfolding identity for `IsCausal`. -/
theorem isCausal_def (P : Measure Ω) (Y₀ Y₁ : Ω → ℝ) :
    IsCausal P Y₀ Y₁ = ∃ F : Set Ω, MeasurableSet F ∧ P F ≠ 0 ∧ ∀ ω ∈ F, Y₀ ω ≠ Y₁ ω := by
  rfl

/-- Logical equivalence unfolding `IsCausal`. -/
@[simp, grind =]
theorem isCausal_iff {P : Measure Ω} {Y₀ Y₁ : Ω → ℝ} :
    IsCausal P Y₀ Y₁ ↔ ∃ F : Set Ω, MeasurableSet F ∧ P F ≠ 0 ∧ ∀ ω ∈ F, Y₀ ω ≠ Y₁ ω :=
  Iff.rfl

/-- Symmetry of `IsCausal` under swapping the two potential outcomes `Y₀` and `Y₁`. -/
theorem IsCausal.symm {P : Measure Ω} {Y₀ Y₁ : Ω → ℝ} (h : IsCausal P Y₀ Y₁) :
    IsCausal P Y₁ Y₀ := by
  rcases h with ⟨F, hF_meas, hPF, hne⟩
  exact ⟨F, hF_meas, hPF, fun ω hω ↦ (hne ω hω).symm⟩

/-- Identical potential outcomes `(Y₀, Y₀)` are never causal. -/
theorem not_isCausal_self (P : Measure Ω) (Y₀ : Ω → ℝ) : ¬ IsCausal P Y₀ Y₀ := by
  rintro ⟨F, _, hPF, hne⟩
  have hF_empty : F = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ hne ω hω rfl
  exact hPF (by simp [hF_empty])

/-- For measurable potential outcomes `Y₀` and `Y₁`, `IsCausal P Y₀ Y₁` holds if and only if the
disagreement event `{ω | Y₀ ω ≠ Y₁ ω}` has nonzero measure. -/
theorem isCausal_iff_measure_ne_zero {P : Measure Ω} {Y₀ Y₁ : Ω → ℝ}
    (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁) :
    IsCausal P Y₀ Y₁ ↔ P {ω | Y₀ ω ≠ Y₁ ω} ≠ 0 := by
  constructor
  · rintro ⟨F, _, hPF, hne⟩ h0
    have hsub : F ⊆ {ω | Y₀ ω ≠ Y₁ ω} := fun ω hω ↦ hne ω hω
    exact hPF (measure_mono_null hsub h0)
  · intro hne
    exact ⟨{ω | Y₀ ω ≠ Y₁ ω}, (measurableSet_eq_fun hY₀ hY₁).compl, hne, fun _ hω ↦ hω⟩

/-- For measurable potential outcomes `Y₀` and `Y₁`, `IsCausal P Y₀ Y₁` holds if and only if `Y₀`
and `Y₁` are not `P`-almost everywhere equal. -/
theorem isCausal_iff_not_ae_eq {P : Measure Ω} {Y₀ Y₁ : Ω → ℝ}
    (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁) :
    IsCausal P Y₀ Y₁ ↔ ¬ (Y₀ =ᵐ[P] Y₁) := by
  rw [isCausal_iff_measure_ne_zero hY₀ hY₁, Filter.EventuallyEq, ae_iff]

/-- The Average Causal Effect `ACE = 𝔼[Y₁] - 𝔼[Y₀]` comparing marginal expectations of the two
potential outcome random variables on `(Ω, P)`. -/
noncomputable def avgCausalEffect (P : Measure Ω) (Y₀ Y₁ : Ω → ℝ) : ℝ :=
  (∫ ω, Y₁ ω ∂P) - (∫ ω, Y₀ ω ∂P)

/-- Unfolding identity for `avgCausalEffect`. -/
theorem avgCausalEffect_def (P : Measure Ω) (Y₀ Y₁ : Ω → ℝ) :
    avgCausalEffect P Y₀ Y₁ = (∫ ω, Y₁ ω ∂P) - (∫ ω, Y₀ ω ∂P) := by
  rfl

/-- For integrable potential outcomes `Y₀` and `Y₁`, `avgCausalEffect` equals the expectation of
the individual treatment effect `Y₁ - Y₀`. -/
theorem avgCausalEffect_eq_integral_sub {P : Measure Ω} {Y₀ Y₁ : Ω → ℝ}
    (hY₀ : Integrable Y₀ P) (hY₁ : Integrable Y₁ P) :
    avgCausalEffect P Y₀ Y₁ = ∫ ω, (Y₁ ω - Y₀ ω) ∂P :=
  (integral_sub hY₁ hY₀).symm

/-- For measurable binary potential outcomes `Y₀` and `Y₁`, the Average Causal Effect equals
`P.real (Y₁ ⁻¹' {1}) - P.real (Y₀ ⁻¹' {1})`. -/
theorem avgCausalEffect_binary {P : Measure Ω} {Y₀ Y₁ : Ω → ℝ}
    (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hbin₀ : IsBinaryRV Y₀) (hbin₁ : IsBinaryRV Y₁) :
    avgCausalEffect P Y₀ Y₁ = P.real (Y₁ ⁻¹' {1}) - P.real (Y₀ ⁻¹' {1}) := by
  rw [avgCausalEffect_def, hbin₁.integral_eq_measureReal_one hY₁,
    hbin₀.integral_eq_measureReal_one hY₀]

/-- Nonzero Average Causal Effect implies formal causality (`ACE ≠ 0 → IsCausal P Y₀ Y₁`) for
arbitrary measurable real-valued potential outcomes. -/
theorem isCausal_of_avgCausalEffect_ne_zero {P : Measure Ω} {Y₀ Y₁ : Ω → ℝ}
    (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁) (hace : avgCausalEffect P Y₀ Y₁ ≠ 0) :
    IsCausal P Y₀ Y₁ := by
  rw [isCausal_iff_not_ae_eq hY₀ hY₁]
  intro hae
  apply hace
  rw [avgCausalEffect_def, integral_congr_ae hae.symm, sub_self]

/-- For binary potential outcomes `Y₀` and `Y₁` on a finite measure space, a nonzero Average Causal
Effect forces the asymmetrical difference events `Y₁ ⁻¹' {1} \ Y₀ ⁻¹' {1}` and
`Y₀ ⁻¹' {1} \ Y₁ ⁻¹' {1}` to have distinct measures. -/
theorem measure_sdiff_ne_of_avgCausalEffect_ne_zero {P : Measure Ω} [IsFiniteMeasure P]
    {Y₀ Y₁ : Ω → ℝ} (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hbin₀ : IsBinaryRV Y₀) (hbin₁ : IsBinaryRV Y₁)
    (hace : avgCausalEffect P Y₀ Y₁ ≠ 0) :
    P (Y₁ ⁻¹' {1} \ Y₀ ⁻¹' {1}) ≠ P (Y₀ ⁻¹' {1} \ Y₁ ⁻¹' {1}) := by
  intro hsdiff_eq
  apply hace
  rw [avgCausalEffect_binary hY₀ hY₁ hbin₀ hbin₁, sub_eq_zero, measureReal_eq_measureReal_iff]
  have hF₀ : MeasurableSet (Y₀ ⁻¹' {1}) := hY₀ (measurableSet_singleton 1)
  have hF₁ : MeasurableSet (Y₁ ⁻¹' {1}) := hY₁ (measurableSet_singleton 1)
  calc
    P (Y₁ ⁻¹' {1}) = P (Y₁ ⁻¹' {1} ∩ Y₀ ⁻¹' {1}) + P (Y₁ ⁻¹' {1} \ Y₀ ⁻¹' {1}) :=
      (measure_inter_add_sdiff (Y₁ ⁻¹' {1}) hF₀).symm
    _ = P (Y₀ ⁻¹' {1} ∩ Y₁ ⁻¹' {1}) + P (Y₀ ⁻¹' {1} \ Y₁ ⁻¹' {1}) := by
      rw [Set.inter_comm, hsdiff_eq]
    _ = P (Y₀ ⁻¹' {1}) := measure_inter_add_sdiff (Y₀ ⁻¹' {1}) hF₁

/-- For binary potential outcomes `Y₀` and `Y₁` on a finite measure space, `ACE ≠ 0` implies
`IsCausal P Y₀ Y₁` via the set-difference decomposition of `Y₁ ⁻¹' {1}` and `Y₀ ⁻¹' {1}`. -/
theorem binary_isCausal_of_avgCausalEffect_ne_zero {P : Measure Ω} [IsFiniteMeasure P]
    {Y₀ Y₁ : Ω → ℝ} (hbin₀ : IsBinaryRV Y₀) (hbin₁ : IsBinaryRV Y₁)
    (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁)
    (hace : avgCausalEffect P Y₀ Y₁ ≠ 0) :
    IsCausal P Y₀ Y₁ := by
  have hsdiff := measure_sdiff_ne_of_avgCausalEffect_ne_zero hY₀ hY₁ hbin₀ hbin₁ hace
  have hF₀ : MeasurableSet (Y₀ ⁻¹' {1}) := hY₀ (measurableSet_singleton 1)
  have hF₁ : MeasurableSet (Y₁ ⁻¹' {1}) := hY₁ (measurableSet_singleton 1)
  by_cases h10 : P (Y₁ ⁻¹' {1} \ Y₀ ⁻¹' {1}) = 0
  · have h01 : P (Y₀ ⁻¹' {1} \ Y₁ ⁻¹' {1}) ≠ 0 := fun h ↦ hsdiff (h10.trans h.symm)
    refine ⟨Y₀ ⁻¹' {1} \ Y₁ ⁻¹' {1}, hF₀.diff hF₁, h01, fun ω hω h_eq ↦ ?_⟩
    exact hω.2 (by simpa [h_eq] using hω.1)
  · refine ⟨Y₁ ⁻¹' {1} \ Y₀ ⁻¹' {1}, hF₁.diff hF₀, h10, fun ω hω h_eq ↦ ?_⟩
    exact hω.2 (by simpa [← h_eq] using hω.1)

end CausalEffects

/-! ### Section 3.4: Unconfounded Independence, Experimental Randomization, and Law Recovery -/

section Randomization

variable {Ω Ω_R : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_R]

/-- Helper lemma: if `X` and `Z` are independent on a finite measure space and `X = x` has nonzero
probability, the conditional expectation of `Z` given `X = x` equals the unconditional expectation
of `Z`. -/
private theorem integral_cond_eq_integral_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → ℝ} {x : ℝ} (hX : Measurable X) (hx0 : P (X ⁻¹' {x}) ≠ 0)
    (hZ : Integrable Z P) (hindep : ProbabilityTheory.IndepFun X Z P) :
    ∫ ω, Z ω ∂(P[|X ⁻¹' {x}]) = ∫ ω, Z ω ∂P := by
  let φ : ℝ → ℝ := ({x} : Set ℝ).indicator 1
  have hφ : Measurable φ := measurable_const.indicator (measurableSet_singleton x)
  have hind_ind : ProbabilityTheory.IndepFun (φ ∘ X) Z P := hindep.comp hφ measurable_id
  have hcomp_eq : φ ∘ X = (X ⁻¹' {x}).indicator 1 := by
    ext ω
    by_cases h : X ω = x <;> simp [φ, Set.indicator, h]
  have hφX_int : Integrable (φ ∘ X) P := by
    rw [hcomp_eq]
    exact (integrable_const (1 : ℝ)).indicator (hX (measurableSet_singleton x))
  have hbilin := hind_ind.integral_bilin hφX_int hZ (ContinuousLinearMap.mul ℝ ℝ)
  simp only [ContinuousLinearMap.mul_apply'] at hbilin
  have hlhs : (∫ ω, (φ ∘ X) ω * Z ω ∂P) = ∫ ω in X ⁻¹' {x}, Z ω ∂P := by
    have hpt : (fun ω ↦ (φ ∘ X) ω * Z ω) = (X ⁻¹' {x}).indicator Z := by
      ext ω
      by_cases h : X ω = x <;> simp [φ, Set.indicator, h]
    rw [hpt, integral_indicator (hX (measurableSet_singleton x))]
  have hrhs : (∫ ω, (φ ∘ X) ω ∂P) = P.real (X ⁻¹' {x}) := by
    rw [hcomp_eq]
    simpa using integral_indicator_one (hX (measurableSet_singleton x))
  have hx_real_ne : P.real (X ⁻¹' {x}) ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top P _)).mpr hx0
  rw [integral_cond_eq_setAverage, setAverage_eq, smul_eq_mul, ← hlhs, hbilin, hrhs,
    inv_mul_cancel_left₀ hx_real_ne]

/-- When treatment `X` is independent of the potential outcome pair `(Y₀, Y₁)` and both treatment
arms `X = 0` and `X = 1` have nonzero probability, the Average Observed Effect of `X` on
`switchedOutcome X Y₀ Y₁` equals the Average Causal Effect `avgCausalEffect P Y₀ Y₁`. -/
theorem avgObservedEffect_eq_avgCausalEffect_of_indepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y₀ Y₁ : Ω → ℝ} (hX : Measurable X)
    (hX0 : P (X ⁻¹' {0}) ≠ 0) (hX1 : P (X ⁻¹' {1}) ≠ 0)
    (hY₀ : Integrable Y₀ P) (hY₁ : Integrable Y₁ P)
    (hindep : ProbabilityTheory.IndepFun X (fun ω ↦ (Y₀ ω, Y₁ ω)) P) :
    avgObservedEffect P X (switchedOutcome X Y₀ Y₁) = avgCausalEffect P Y₀ Y₁ := by
  have h1_ae : switchedOutcome X Y₀ Y₁ =ᵐ[P[|X ⁻¹' {1}]] Y₁ :=
    ProbabilityTheory.ae_cond_of_forall_mem (hX (measurableSet_singleton 1))
      fun ω hω ↦ switchedOutcome_of_one hω
  have h0_ae : switchedOutcome X Y₀ Y₁ =ᵐ[P[|X ⁻¹' {0}]] Y₀ :=
    ProbabilityTheory.ae_cond_of_forall_mem (hX (measurableSet_singleton 0))
      fun ω hω ↦ switchedOutcome_of_zero hω
  have hind0 : ProbabilityTheory.IndepFun X Y₀ P := hindep.comp measurable_id measurable_fst
  have hind1 : ProbabilityTheory.IndepFun X Y₁ P := hindep.comp measurable_id measurable_snd
  rw [avgObservedEffect_def, integral_congr_ae h1_ae, integral_congr_ae h0_ae,
    integral_cond_eq_integral_of_indepFun hX hX1 hY₁ hind1,
    integral_cond_eq_integral_of_indepFun hX hX0 hY₀ hind0, avgCausalEffect_def]

/-- For a binary treatment `X` with interior treatment probability `0 < P.real (X ⁻¹' {1}) < 1`
that is independent of `(Y₀, Y₁)`, `AOE` equals `ACE`. -/
theorem IsBinaryRV.avgObservedEffect_eq_avgCausalEffect_of_indepFun
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y₀ Y₁ : Ω → ℝ} (hbinX : IsBinaryRV X) (hX : Measurable X)
    (hpos1 : 0 < P.real (X ⁻¹' {1})) (hlt1 : P.real (X ⁻¹' {1}) < 1)
    (hY₀ : Integrable Y₀ P) (hY₁ : Integrable Y₁ P)
    (hindep : ProbabilityTheory.IndepFun X (fun ω ↦ (Y₀ ω, Y₁ ω)) P) :
    avgObservedEffect P X (Papers.arxiv_1907_01672.switchedOutcome X Y₀ Y₁) =
      avgCausalEffect P Y₀ Y₁ := by
  have hsum := hbinX.measureReal_zero_add_one (P := P) hX
  have hpos0 : 0 < P.real (X ⁻¹' {0}) := by linarith
  exact Papers.arxiv_1907_01672.avgObservedEffect_eq_avgCausalEffect_of_indepFun hX
    ((measureReal_ne_zero_iff (measure_ne_top P _)).mp hpos0.ne')
    ((measureReal_ne_zero_iff (measure_ne_top P _)).mp hpos1.ne') hY₀ hY₁ hindep

/-- Measure-theoretic model of an experimental randomization of binary treatment `X`: combines
potential outcomes `(Y₀, Y₁)` on the population space `(Ω, P)` with an external binary
randomization variable `X_R` on `(Ω_R, P_R)` having strictly interior arm probabilities in
`(0, 1)`. -/
@[ext]
structure ExperimentalRandomization (P : Measure Ω) (P_R : Measure Ω_R) where
  /-- Potential outcome random variable under control (`x = 0`) on `Ω`. -/
  Y₀ : Ω → ℝ
  /-- Potential outcome random variable under treatment (`x = 1`) on `Ω`. -/
  Y₁ : Ω → ℝ
  /-- External randomization treatment variable defined on `Ω_R`. -/
  X_R : Ω_R → ℝ
  /-- Measurability of the control potential outcome `Y₀`. -/
  measurable_Y₀ : Measurable Y₀
  /-- Measurability of the treated potential outcome `Y₁`. -/
  measurable_Y₁ : Measurable Y₁
  /-- Measurability of the external randomization variable `X_R`. -/
  measurable_X_R : Measurable X_R
  /-- Binary `{0, 1}`-valuedness of the external randomization variable `X_R`. -/
  binary_X_R : ∀ ω_R, X_R ω_R = 0 ∨ X_R ω_R = 1
  /-- Strict positivity of the randomized control probability `P_R(X_R = 0) > 0`. -/
  prob_zero_pos : 0 < P_R.real (X_R ⁻¹' {0})
  /-- Upper bound `P_R(X_R = 0) < 1` ensuring randomized control is non-degenerate. -/
  prob_zero_lt_one : P_R.real (X_R ⁻¹' {0}) < 1
  /-- Strict positivity of the randomized treatment probability `P_R(X_R = 1) > 0`. -/
  prob_one_pos : 0 < P_R.real (X_R ⁻¹' {1})
  /-- Upper bound `P_R(X_R = 1) < 1` ensuring randomized treatment is non-degenerate. -/
  prob_one_lt_one : P_R.real (X_R ⁻¹' {1}) < 1

namespace ExperimentalRandomization

variable {P : Measure Ω} {P_R : Measure Ω_R} (R : ExperimentalRandomization P P_R)

/-- The product probability measure `P × P_R` on `Ω × Ω_R` induced by experimental
randomization. -/
noncomputable def prodMeasure (_ : ExperimentalRandomization P P_R) : Measure (Ω × Ω_R) :=
  P.prod P_R

/-- Unfolding identity for `ExperimentalRandomization.prodMeasure`. -/
theorem prodMeasure_def : R.prodMeasure = P.prod P_R := by
  rfl

/-- When both `(Ω, P)` and `(Ω_R, P_R)` are probability spaces, the randomized product measure
`R.prodMeasure` is a probability measure. -/
instance instIsProbabilityMeasureProdMeasure [IsProbabilityMeasure P] [IsProbabilityMeasure P_R] :
    IsProbabilityMeasure R.prodMeasure := by
  rw [prodMeasure_def]
  infer_instance

/-- The experimentally randomized treatment variable `tilde{X}(ω, ω_R) = X_R(ω_R)` on the product
space `Ω × Ω_R`. -/
def randX (p : Ω × Ω_R) : ℝ :=
  R.X_R p.2

/-- Unfolding identity for `ExperimentalRandomization.randX`. -/
theorem randX_def : R.randX = fun p ↦ R.X_R p.2 := by
  rfl

/-- Pointwise evaluation of `ExperimentalRandomization.randX`. -/
@[simp, grind =]
theorem randX_apply (p : Ω × Ω_R) : R.randX p = R.X_R p.2 := by
  rfl

/-- Measurability of the randomized treatment variable `R.randX`. -/
theorem measurable_randX : Measurable R.randX :=
  R.measurable_X_R.comp measurable_snd

/-- The external randomization variable `R.X_R` satisfies `IsBinaryRV`. -/
theorem isBinaryRV_X_R : IsBinaryRV R.X_R :=
  R.binary_X_R

/-- The lifted randomized treatment variable `R.randX` satisfies `IsBinaryRV`. -/
theorem isBinaryRV_randX : IsBinaryRV R.randX :=
  fun p ↦ R.binary_X_R p.2

/-- The event `R.X_R ⁻¹' {0}` has nonzero `P_R`-measure. -/
theorem measure_X_R_zero_ne_zero : P_R (R.X_R ⁻¹' {0}) ≠ 0 := by
  intro h0
  have : P_R.real (R.X_R ⁻¹' {0}) = 0 := by simp [Measure.real, h0]
  exact R.prob_zero_pos.ne' this

/-- The event `R.X_R ⁻¹' {1}` has nonzero `P_R`-measure. -/
theorem measure_X_R_one_ne_zero : P_R (R.X_R ⁻¹' {1}) ≠ 0 := by
  intro h1
  have : P_R.real (R.X_R ⁻¹' {1}) = 0 := by simp [Measure.real, h1]
  exact R.prob_one_pos.ne' this

/-- On the product probability space, the randomized control event `R.randX ⁻¹' {0}` has nonzero
measure. -/
theorem measure_randX_zero_ne_zero [IsProbabilityMeasure P] [IsProbabilityMeasure P_R] :
    R.prodMeasure (R.randX ⁻¹' {0}) ≠ 0 := by
  have hpre : R.randX ⁻¹' {0} = Set.univ ×ˢ (R.X_R ⁻¹' {0}) := by ext p; simp
  rw [prodMeasure_def, hpre, Measure.prod_prod, measure_univ, one_mul]
  exact R.measure_X_R_zero_ne_zero

/-- On the product probability space, the randomized treatment event `R.randX ⁻¹' {1}` has nonzero
measure. -/
theorem measure_randX_one_ne_zero [IsProbabilityMeasure P] [IsProbabilityMeasure P_R] :
    R.prodMeasure (R.randX ⁻¹' {1}) ≠ 0 := by
  have hpre : R.randX ⁻¹' {1} = Set.univ ×ˢ (R.X_R ⁻¹' {1}) := by ext p; simp
  rw [prodMeasure_def, hpre, Measure.prod_prod, measure_univ, one_mul]
  exact R.measure_X_R_one_ne_zero

/-- The experimentally randomized response variable
`tilde{Y}(ω, ω_R) = I_{X_R = 0}(ω_R) Y_0(ω) + I_{X_R = 1}(ω_R) Y_1(ω)` on `Ω × Ω_R`. -/
noncomputable def randY (p : Ω × Ω_R) : ℝ :=
  eventIndicator R.X_R 0 p.2 * R.Y₀ p.1 + eventIndicator R.X_R 1 p.2 * R.Y₁ p.1

/-- Unfolding identity for `ExperimentalRandomization.randY`. -/
theorem randY_def :
    R.randY =
      fun p ↦ eventIndicator R.X_R 0 p.2 * R.Y₀ p.1 + eventIndicator R.X_R 1 p.2 * R.Y₁ p.1 := by
  rfl

/-- Pointwise evaluation of `ExperimentalRandomization.randY`. -/
@[simp, grind =]
theorem randY_apply (p : Ω × Ω_R) :
    R.randY p =
      eventIndicator R.X_R 0 p.2 * R.Y₀ p.1 + eventIndicator R.X_R 1 p.2 * R.Y₁ p.1 := by
  rfl

/-- Expresses `R.randY` as `switchedOutcome` applied to `R.randX` and the lifted potential outcomes
`p ↦ R.Y₀ p.1`, `p ↦ R.Y₁ p.1`. -/
theorem randY_eq_switchedOutcome :
    R.randY = switchedOutcome R.randX (fun p ↦ R.Y₀ p.1) (fun p ↦ R.Y₁ p.1) := by
  ext p
  simp [randY_apply, switchedOutcome_apply, eventIndicator, Set.indicator]

/-- Measurability of the randomized response variable `R.randY`. -/
theorem measurable_randY : Measurable R.randY := by
  rw [R.randY_eq_switchedOutcome]
  exact Measurable.switchedOutcome R.measurable_randX
    (R.measurable_Y₀.comp measurable_fst) (R.measurable_Y₁.comp measurable_fst)

/-- On the product probability space `R.prodMeasure`, the randomized treatment `R.randX` is
independent of the lifted potential outcome pair `p ↦ (R.Y₀ p.1, R.Y₁ p.1)`. -/
theorem indepFun_randX_potentialOutcomes [IsProbabilityMeasure P] [IsProbabilityMeasure P_R] :
    ProbabilityTheory.IndepFun R.randX (fun p ↦ (R.Y₀ p.1, R.Y₁ p.1)) R.prodMeasure := by
  rw [prodMeasure_def]
  exact (indepFun_fst_snd_prod P P_R (R.measurable_Y₀.prodMk R.measurable_Y₁)
    R.measurable_X_R).symm

/-- Under experimental randomization of `X`, the Average Observed Effect of `R.randX` on `R.randY`
equals the population Average Causal Effect `avgCausalEffect P R.Y₀ R.Y₁`. -/
theorem avgObservedEffect_rand_eq_avgCausalEffect
    [IsProbabilityMeasure P] [IsProbabilityMeasure P_R]
    (hY₀ : Integrable R.Y₀ P) (hY₁ : Integrable R.Y₁ P) :
    avgObservedEffect R.prodMeasure R.randX R.randY = avgCausalEffect P R.Y₀ R.Y₁ := by
  have hfst_map : (P.prod P_R).map Prod.fst = P := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hY₀_lift : Integrable (fun p : Ω × Ω_R ↦ R.Y₀ p.1) R.prodMeasure := by
    rw [prodMeasure_def]
    exact (integrable_map_measure (R.measurable_Y₀.aestronglyMeasurable)
      measurable_fst.aemeasurable).mp (hfst_map.symm ▸ hY₀)
  have hY₁_lift : Integrable (fun p : Ω × Ω_R ↦ R.Y₁ p.1) R.prodMeasure := by
    rw [prodMeasure_def]
    exact (integrable_map_measure (R.measurable_Y₁.aestronglyMeasurable)
      measurable_fst.aemeasurable).mp (hfst_map.symm ▸ hY₁)
  rw [R.randY_eq_switchedOutcome,
    avgObservedEffect_eq_avgCausalEffect_of_indepFun R.measurable_randX
      R.measure_randX_zero_ne_zero R.measure_randX_one_ne_zero hY₀_lift hY₁_lift
      R.indepFun_randX_potentialOutcomes,
    avgCausalEffect_def, avgCausalEffect_def, prodMeasure_def]
  have hint_fst : ∀ {f : Ω → ℝ}, Measurable f →
      (∫ p : Ω × Ω_R, f p.1 ∂P.prod P_R) = ∫ ω, f ω ∂P := by
    intro f hf
    have hmap := integral_map (μ := P.prod P_R) measurable_fst.aemeasurable hf.aestronglyMeasurable
    rw [hfst_map] at hmap
    exact hmap.symm
  rw [hint_fst R.measurable_Y₁, hint_fst R.measurable_Y₀]

/-- Under experimental randomization, the observed conditional probability law of `R.randY` given
`R.randX = 0` equals the marginal probability law `probLaw P R.Y₀` of the control potential
outcome `Y₀`. -/
theorem condProbLaw_randY_zero [IsProbabilityMeasure P] [IsProbabilityMeasure P_R] :
    condProbLaw R.prodMeasure R.randX 0 R.randY = probLaw P R.Y₀ := by
  ext B hB
  have hpreX : R.randX ⁻¹' {0} = Set.univ ×ˢ (R.X_R ⁻¹' {0}) := by ext p; simp
  have hinter : R.randX ⁻¹' {0} ∩ R.randY ⁻¹' B = (R.Y₀ ⁻¹' B) ×ˢ (R.X_R ⁻¹' {0}) := by
    ext ⟨ω, ω_R⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod,
      randX_apply, randY_apply]
    constructor
    · rintro ⟨hx0, hy⟩
      refine ⟨?_, hx0⟩
      simpa [hx0] using hy
    · rintro ⟨hy, hx0⟩
      refine ⟨hx0, ?_⟩
      simpa [hx0] using hy
  rw [condProbLaw_apply R.measurable_randY (R.measurable_randX (measurableSet_singleton 0)) hB,
    probLaw_apply R.measurable_Y₀ hB, hinter, hpreX, prodMeasure_def,
    Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, mul_comm (P (R.Y₀ ⁻¹' B)),
    ← mul_assoc, ENNReal.inv_mul_cancel R.measure_X_R_zero_ne_zero (measure_ne_top P_R _),
    one_mul]

/-- Under experimental randomization, the observed conditional probability law of `R.randY` given
`R.randX = 1` equals the marginal probability law `probLaw P R.Y₁` of the treated potential
outcome `Y₁`. -/
theorem condProbLaw_randY_one [IsProbabilityMeasure P] [IsProbabilityMeasure P_R] :
    condProbLaw R.prodMeasure R.randX 1 R.randY = probLaw P R.Y₁ := by
  ext B hB
  have hpreX : R.randX ⁻¹' {1} = Set.univ ×ˢ (R.X_R ⁻¹' {1}) := by ext p; simp
  have hinter : R.randX ⁻¹' {1} ∩ R.randY ⁻¹' B = (R.Y₁ ⁻¹' B) ×ˢ (R.X_R ⁻¹' {1}) := by
    ext ⟨ω, ω_R⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod,
      randX_apply, randY_apply]
    constructor
    · rintro ⟨hx1, hy⟩
      refine ⟨?_, hx1⟩
      simpa [hx1] using hy
    · rintro ⟨hy, hx1⟩
      refine ⟨hx1, ?_⟩
      simpa [hx1] using hy
  rw [condProbLaw_apply R.measurable_randY (R.measurable_randX (measurableSet_singleton 1)) hB,
    probLaw_apply R.measurable_Y₁ hB, hinter, hpreX, prodMeasure_def,
    Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, mul_comm (P (R.Y₁ ⁻¹' B)),
    ← mul_assoc, ENNReal.inv_mul_cancel R.measure_X_R_one_ne_zero (measure_ne_top P_R _),
    one_mul]

/-- Unified binary-arm form of law recovery under experimental randomization: for either arm
`b : Bool`, conditioning `R.randY` on `R.randX = if b then 1 else 0` recovers the marginal law of
the corresponding potential outcome `if b then R.Y₁ else R.Y₀`. -/
theorem condProbLaw_randY_eq_probLaw [IsProbabilityMeasure P] [IsProbabilityMeasure P_R]
    (b : Bool) :
    condProbLaw R.prodMeasure R.randX (if b then 1 else 0) R.randY =
      probLaw P (if b then R.Y₁ else R.Y₀) := by
  cases b
  · simpa using R.condProbLaw_randY_zero
  · simpa using R.condProbLaw_randY_one

/-- Singleton evaluation of control potential-outcome law recovery:
`P_{tilde{Y} | tilde{X} = 0}(y) = P_{Y_0}(y)`. -/
theorem condProbLaw_randY_zero_real_singleton [IsProbabilityMeasure P] [IsProbabilityMeasure P_R]
    (y : ℝ) :
    (condProbLaw R.prodMeasure R.randX 0 R.randY).real {y} = (probLaw P R.Y₀).real {y} :=
  congr_arg (fun μ : Measure ℝ ↦ μ.real {y}) R.condProbLaw_randY_zero

/-- Singleton evaluation of treated potential-outcome law recovery:
`P_{tilde{Y} | tilde{X} = 1}(y) = P_{Y_1}(y)`. -/
theorem condProbLaw_randY_one_real_singleton [IsProbabilityMeasure P] [IsProbabilityMeasure P_R]
    (y : ℝ) :
    (condProbLaw R.prodMeasure R.randX 1 R.randY).real {y} = (probLaw P R.Y₁).real {y} :=
  congr_arg (fun μ : Measure ℝ ↦ μ.real {y}) R.condProbLaw_randY_one

/-- Unified binary-arm singleton evaluation of potential-outcome law recovery under experimental
randomization. -/
theorem condProbLaw_randY_real_singleton [IsProbabilityMeasure P] [IsProbabilityMeasure P_R]
    (b : Bool) (y : ℝ) :
    (condProbLaw R.prodMeasure R.randX (if b then 1 else 0) R.randY).real {y} =
      (probLaw P (if b then R.Y₁ else R.Y₀)).real {y} :=
  congr_arg (fun μ : Measure ℝ ↦ μ.real {y}) (R.condProbLaw_randY_eq_probLaw b)

end ExperimentalRandomization

/-! ### Canonical Fair Coin-Toss Instantiation of `ExperimentalRandomization` -/

/-- The fair coin-toss probability measure `(1 / 2) • (δ_false + δ_true)` on `Bool`. -/
noncomputable def fairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

/-- `fairCoinMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairCoinMeasure : IsProbabilityMeasure fairCoinMeasure := by
  refine ⟨?_⟩
  simp only [fairCoinMeasure, smul_apply, FunLike.coe_add, Pi.add_apply,
    MeasurableSet.univ, Measure.dirac_apply', Set.indicator_univ, Pi.one_apply, smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 = 2 from one_add_one_eq_two,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- The `{0, 1}`-valued coin-flip treatment variable on `Bool` mapping `false ↦ 0` and
`true ↦ 1`. -/
def coinFlipRV (b : Bool) : ℝ :=
  if b then 1 else 0

/-- `coinFlipRV` is measurable on `Bool`. -/
theorem measurable_coinFlipRV : Measurable coinFlipRV :=
  measurable_of_countable coinFlipRV

/-- `coinFlipRV` is a binary random variable. -/
theorem isBinaryRV_coinFlipRV : IsBinaryRV coinFlipRV := by
  intro b
  cases b <;> simp [coinFlipRV]

/-- Under `fairCoinMeasure`, `coinFlipRV = 0` occurs with probability `1 / 2`. -/
@[simp]
theorem fairCoinMeasure_real_coinFlipRV_zero :
    fairCoinMeasure.real (coinFlipRV ⁻¹' {0}) = 1 / 2 := by
  have hpre : coinFlipRV ⁻¹' {0} = {false} := by
    ext b
    cases b <;> simp [coinFlipRV]
  rw [hpre, fairCoinMeasure, measureReal_ennreal_smul_apply,
    measureReal_add_apply]
  simp [Measure.real]

/-- Under `fairCoinMeasure`, `coinFlipRV = 1` occurs with probability `1 / 2`. -/
@[simp]
theorem fairCoinMeasure_real_coinFlipRV_one :
    fairCoinMeasure.real (coinFlipRV ⁻¹' {1}) = 1 / 2 := by
  have hpre : coinFlipRV ⁻¹' {1} = {true} := by
    ext b
    cases b <;> simp [coinFlipRV]
  rw [hpre, fairCoinMeasure, measureReal_ennreal_smul_apply,
    measureReal_add_apply]
  simp [Measure.real]

/-- Canonical instantiation of `ExperimentalRandomization` by an unbiased external coin toss on
`(Bool, fairCoinMeasure)` for any population space `(Ω, P)` and measurable potential outcomes
`(Y₀, Y₁)`. -/
noncomputable def fairCoinRandomization (P : Measure Ω) {Y₀ Y₁ : Ω → ℝ}
    (hY₀ : Measurable Y₀) (hY₁ : Measurable Y₁) :
    ExperimentalRandomization P fairCoinMeasure where
  Y₀ := Y₀
  Y₁ := Y₁
  X_R := coinFlipRV
  measurable_Y₀ := hY₀
  measurable_Y₁ := hY₁
  measurable_X_R := measurable_coinFlipRV
  binary_X_R := isBinaryRV_coinFlipRV
  prob_zero_pos := by rw [fairCoinMeasure_real_coinFlipRV_zero]; norm_num
  prob_zero_lt_one := by rw [fairCoinMeasure_real_coinFlipRV_zero]; norm_num
  prob_one_pos := by rw [fairCoinMeasure_real_coinFlipRV_one]; norm_num
  prob_one_lt_one := by rw [fairCoinMeasure_real_coinFlipRV_one]; norm_num

end Randomization

end Papers.arxiv_1907_01672
