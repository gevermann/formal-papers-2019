module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Paturet, Uros Markovic, Stefanos
   Delikaraoglou, Evangelos Vrettos, Petros Aristidou, Gabriela Hug, "Stochastic Unit Commitment
   in Low-Inertia Grids", arXiv:1904.03030 (v1), https://arxiv.org/abs/1904.03030. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.StochasticProgramming.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Data.Fintype.Option

/-!
# Equipment-Failure and Wind Power Uncertainty Modeling

Formalization under standard Lean axioms of the equipment-failure contingency probability model
and the joint equipment-failure / wind-power two-stage scenario tree for stochastic unit
commitment in low-inertia power grids:

1. **Exponential equipment-failure event probabilities**: inverse mean-time-to-failure hazard rate
   `failureRate`, single-hour outage event probability `outageHourProb`, full-horizon survival
   probability `noOutageProb`, difference-of-exponentials identity, first-hour partition of unity,
   strict unit-interval bounds, and homogeneous-rate invariance across contingencies.
2. **Credible contingency scenario probabilities**: finite contingency space `Option K` comprising
   the no-contingency scenario `none` (`noContingencyProb`) and single-generator outage scenarios
   `some κ` (`singleContingencyProb`), unified into `contingencyProb` without requiring
   `[DecidableEq K]` in public signatures, with positivity and closed-form power formulas under
   homogeneous generator failure rates.
3. **Simultaneous multi-outage residual and strict sub-probability**: exact multilinear subset
   expansion over all outage subsets `S ⊆ K` separating `contingencyProb` on `Option K` from the
   omitted simultaneous multi-generator outage probability `simultaneousMultiOutageProb`
   (`|S| ≥ 2`), first-hour probability conservation, upper bound `≤ 1`, strict positivity of the
   residual for `|K| ≥ 2`, and the strict inequality `∑ c : Option K, contingencyProb < 1`.
4. **Rigorous benchmark bounds (`MTTF = 1000 h`, `|K| = 4`, `τ = 1`)**: Taylor-series bounds on
   `Real.exp` certifying `outageHourProb ≈ 0.9995 × 10⁻³`, `noOutageProb ≈ 0.9990`,
   `noContingencyProb ≈ 0.9960`, `singleContingencyProb ≈ 0.9965 × 10⁻³`, and total credible
   contingency mass strictly in `(0.9999, 1)`.
5. **Two-stage scenario tree (`Option K × Ω`)**: equiprobable wind power scenarios
   `windScenarioProb`, independent product scenario weights `jointScenarioProb`, mass conservation,
   normalization via `normalizeScenarioWeights`, iterated recourse decomposition with
   `Optimization.recourseObjective`, and scenario-tree cardinality (`50` scenarios for `4`
   generator contingencies and `10` wind realizations).

## Main declarations

- **Single-component event probabilities**: `failureRate`, `outageHourProb`, `noOutageProb`,
  `outageHourProb_eq_sub_exp`, `outageHourProb_add_noOutageProb`,
  `outageHourProb_add_noOutageProb_one`, `outageHourProb_pos`, `noOutageProb_pos`,
  `outageHourProb_lt_one`, `noOutageProb_lt_one`, `outageHourProb_add_noOutageProb_le_one`.
- **Credible contingency scenarios**: `noContingencyProb`, `remainingNoOutageProb`,
  `singleContingencyProb`, `contingencyProb`, `contingencyProb_pos`, `noContingencyProb_const`,
  `singleContingencyProb_const`, `singleContingencyProb_eq_of_const_rate`.
- **Multi-outage residual & sub-probability**: `multiOutageSetProb`,
  `simultaneousMultiOutageProb`, `prod_outage_add_noOutage_eq_sum_contingencyProb_add_multi`,
  `sum_contingencyProb_add_simultaneous_eq_one`, `sum_contingencyProb_le_one`,
  `simultaneousMultiOutageProb_pos`, `sum_contingencyProb_lt_one`.
- **Numerical benchmark (`MTTF = 1000`, `K = Fin 4`)**: `outageHourProb_mttf1000_bounds`,
  `noOutageProb_mttf1000_bounds`, `noContingencyProb_mttf1000_fin4_bounds`,
  `singleContingencyProb_mttf1000_fin4_bounds`, `sum_contingencyProb_mttf1000_fin4_bounds`,
  `simultaneousMultiOutageProb_mttf1000_fin4_bounds`.
- **Joint scenario tree**: `windScenarioProb`, `jointScenarioProb`, `normalizeScenarioWeights`,
  `isProbWeights_windScenarioProb`, `sum_jointScenarioProb`,
  `sum_jointScenarioProb_uniform_wind`, `sum_jointScenarioProb_lt_one`,
  `isProbWeights_jointScenarioProb`, `isProbWeights_normalizeScenarioWeights`,
  `recourseObjective_jointScenarioProb`, `card_scenarioTree`, `card_caseStudy_scenarioTree`.

## Source correspondence

Corresponds to `arXiv:1904.03030v1` (`main00.tex`):
- Section IV: equipment-failure event probabilities, no-contingency probability, single-generator
  contingency probability, strict sub-probability and `MTTF = 1000 h`,
  `K = 4` benchmark, and the independent product scenario tree.
- Section VI-A: `50`-scenario tree from `4` generator contingencies and
  `10` wind power scenarios.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1904_03030

/-! ### 1. Exponential Equipment-Failure Event Probabilities -/

section EventProbabilities

/-- Constant equipment hazard (failure) rate `λ = 1 / MTTF` for mean time to failure `mttf`. -/
noncomputable def failureRate (mttf : ℝ) : ℝ := 1 / mttf

@[grind =] lemma failureRate_def (mttf : ℝ) : failureRate mttf = 1 / mttf := by rfl

/-- Strict positivity of `failureRate mttf` for positive mean time to failure `0 < mttf`. -/
theorem failureRate_pos {mttf : ℝ} (hmttf : 0 < mttf) : 0 < failureRate mttf :=
  one_div_pos.mpr hmttf

/-- Nonnegativity of `failureRate mttf` for nonnegative `0 ≤ mttf`. -/
theorem failureRate_nonneg {mttf : ℝ} (hmttf : 0 ≤ mttf) : 0 ≤ failureRate mttf :=
  one_div_nonneg.mpr hmttf

/-- Probability `exp(-λ τ) * (exp(λ) - 1)` that a component with failure rate `lam` experiences an
outage during unit-length time period `tau`, i.e., within `(τ - 1, τ]`. -/
noncomputable def outageHourProb (lam tau : ℝ) : ℝ :=
  Real.exp (-lam * tau) * (Real.exp lam - 1)

@[grind =] lemma outageHourProb_def (lam tau : ℝ) :
    outageHourProb lam tau = Real.exp (-lam * tau) * (Real.exp lam - 1) := by rfl

/-- Probability `exp(-λ τ)` that a component with failure rate `lam` survives without outage
through time `tau`. -/
noncomputable def noOutageProb (lam tau : ℝ) : ℝ := Real.exp (-lam * tau)

@[grind =] lemma noOutageProb_def (lam tau : ℝ) : noOutageProb lam tau = Real.exp (-lam * tau) := by
  rfl

@[simp, grind =] lemma outageHourProb_zero_left (tau : ℝ) : outageHourProb 0 tau = 0 := by
  simp [outageHourProb_def]

@[simp, grind =] lemma noOutageProb_zero_left (tau : ℝ) : noOutageProb 0 tau = 1 := by
  simp [noOutageProb_def]

@[simp, grind =] lemma noOutageProb_zero_right (lam : ℝ) : noOutageProb lam 0 = 1 := by
  simp [noOutageProb_def]

/-- Difference-of-exponentials representation `exp(-λ (τ - 1)) - exp(-λ τ)` of the single-hour
outage probability `outageHourProb lam tau`. -/
theorem outageHourProb_eq_sub_exp (lam tau : ℝ) :
    outageHourProb lam tau = Real.exp (-lam * (tau - 1)) - Real.exp (-lam * tau) := by
  rw [outageHourProb_def, mul_sub, mul_one, ← Real.exp_add]
  have harg : -lam * tau + lam = -lam * (tau - 1) := by ring
  rw [harg]

/-- Sum of the hour-`tau` outage probability and the survival probability through `tau`, equal to
the survival probability `exp(-λ (τ - 1))` up to the start of hour `tau`. -/
theorem outageHourProb_add_noOutageProb (lam tau : ℝ) :
    outageHourProb lam tau + noOutageProb lam tau = Real.exp (-lam * (tau - 1)) := by
  rw [outageHourProb_eq_sub_exp, noOutageProb_def, sub_add_cancel]

/-- In the first scheduling hour `tau = 1`, `outageHourProb lam 1` and `noOutageProb lam 1` form
an exact partition of unity. -/
@[simp, grind =] theorem outageHourProb_add_noOutageProb_one (lam : ℝ) :
    outageHourProb lam 1 + noOutageProb lam 1 = 1 := by
  rw [outageHourProb_add_noOutageProb, sub_self, mul_zero, Real.exp_zero]

/-- At `tau = 1`, `outageHourProb lam 1` equals `1 - noOutageProb lam 1`. -/
theorem outageHourProb_one_eq_one_sub_noOutageProb (lam : ℝ) :
    outageHourProb lam 1 = 1 - noOutageProb lam 1 := by
  linarith [outageHourProb_add_noOutageProb_one lam]

/-- Nonnegativity of `outageHourProb lam tau` for nonnegative failure rate `0 ≤ lam`. -/
theorem outageHourProb_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (tau : ℝ) :
    0 ≤ outageHourProb lam tau := by
  rw [outageHourProb_def]
  exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (Real.one_le_exp hlam))

/-- Strict positivity of `outageHourProb lam tau` for positive failure rate `0 < lam`. -/
theorem outageHourProb_pos {lam : ℝ} (hlam : 0 < lam) (tau : ℝ) :
    0 < outageHourProb lam tau := by
  rw [outageHourProb_def]
  exact mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hlam))

/-- Strict positivity of `noOutageProb lam tau` for all real `lam` and `tau`. -/
theorem noOutageProb_pos (lam tau : ℝ) : 0 < noOutageProb lam tau := Real.exp_pos _

/-- Nonnegativity of `noOutageProb lam tau` for all real `lam` and `tau`. -/
theorem noOutageProb_nonneg (lam tau : ℝ) : 0 ≤ noOutageProb lam tau :=
  (noOutageProb_pos lam tau).le

/-- Upper bound `outageHourProb lam tau + noOutageProb lam tau ≤ 1` when `0 ≤ lam` and `1 ≤ tau`. -/
theorem outageHourProb_add_noOutageProb_le_one {lam tau : ℝ} (hlam : 0 ≤ lam) (htau : 1 ≤ tau) :
    outageHourProb lam tau + noOutageProb lam tau ≤ 1 := by
  rw [outageHourProb_add_noOutageProb, Real.exp_le_one_iff]; nlinarith [sub_nonneg.mpr htau]

/-- Upper bound `outageHourProb lam tau ≤ 1` when `0 ≤ lam` and `1 ≤ tau`. -/
theorem outageHourProb_le_one {lam tau : ℝ} (hlam : 0 ≤ lam) (htau : 1 ≤ tau) :
    outageHourProb lam tau ≤ 1 := by
  linarith [outageHourProb_add_noOutageProb_le_one hlam htau, noOutageProb_nonneg lam tau]

/-- Strict upper bound `outageHourProb lam tau < 1` when `0 < lam` and `1 ≤ tau`. -/
theorem outageHourProb_lt_one {lam tau : ℝ} (hlam : 0 < lam) (htau : 1 ≤ tau) :
    outageHourProb lam tau < 1 := by
  linarith [outageHourProb_add_noOutageProb_le_one hlam.le htau, noOutageProb_pos lam tau]

/-- Upper bound `noOutageProb lam tau ≤ 1` when `0 ≤ lam` and `0 ≤ tau`. -/
theorem noOutageProb_le_one {lam tau : ℝ} (hlam : 0 ≤ lam) (htau : 0 ≤ tau) :
    noOutageProb lam tau ≤ 1 := by
  rw [noOutageProb_def, Real.exp_le_one_iff]; nlinarith

/-- Strict upper bound `noOutageProb lam tau < 1` when `0 < lam` and `0 < tau`. -/
theorem noOutageProb_lt_one_of_pos {lam tau : ℝ} (hlam : 0 < lam) (htau : 0 < tau) :
    noOutageProb lam tau < 1 := by
  rw [noOutageProb_def, Real.exp_lt_one_iff]; nlinarith

/-- Strict upper bound `noOutageProb lam tau < 1` when `0 < lam` and `1 ≤ tau`. -/
theorem noOutageProb_lt_one {lam tau : ℝ} (hlam : 0 < lam) (htau : 1 ≤ tau) :
    noOutageProb lam tau < 1 := noOutageProb_lt_one_of_pos hlam (by linarith)

/-- Strict positivity of `outageHourProb (failureRate mttf) tau` when `0 < mttf`. -/
theorem outageHourProb_failureRate_pos {mttf : ℝ} (hmttf : 0 < mttf) (tau : ℝ) :
    0 < outageHourProb (failureRate mttf) tau := outageHourProb_pos (failureRate_pos hmttf) tau

/-- Strict upper bound `outageHourProb (failureRate mttf) tau < 1` when `0 < mttf` and `1 ≤ tau`. -/
theorem outageHourProb_failureRate_lt_one {mttf tau : ℝ} (hmttf : 0 < mttf) (htau : 1 ≤ tau) :
    outageHourProb (failureRate mttf) tau < 1 :=
  outageHourProb_lt_one (failureRate_pos hmttf) htau

/-- Strict upper bound `noOutageProb (failureRate mttf) tau < 1` when `0 < mttf` and `1 ≤ tau`. -/
theorem noOutageProb_failureRate_lt_one {mttf tau : ℝ} (hmttf : 0 < mttf) (htau : 1 ≤ tau) :
    noOutageProb (failureRate mttf) tau < 1 := noOutageProb_lt_one (failureRate_pos hmttf) htau

/-- Upper bound `outageHourProb + noOutageProb ≤ 1` for `failureRate mttf` when `0 < mttf`,
`1 ≤ tau`. -/
theorem outageHourProb_add_noOutageProb_failureRate_le_one {mttf tau : ℝ}
    (hmttf : 0 < mttf) (htau : 1 ≤ tau) :
    outageHourProb (failureRate mttf) tau + noOutageProb (failureRate mttf) tau ≤ 1 :=
  outageHourProb_add_noOutageProb_le_one (failureRate_pos hmttf).le htau

/-- Contingency-index invariance of `outageHourProb` under `fun _ : K ↦ lam₀`. -/
theorem outageHourProb_const {K : Type*} (lam₀ tau : ℝ) (κ : K) :
    outageHourProb ((fun _ : K ↦ lam₀) κ) tau = outageHourProb lam₀ tau := by rfl

/-- Contingency-index invariance of `noOutageProb` under `fun _ : K ↦ lam₀`. -/
theorem noOutageProb_const {K : Type*} (lam₀ tau : ℝ) (κ : K) :
    noOutageProb ((fun _ : K ↦ lam₀) κ) tau = noOutageProb lam₀ tau := by rfl

/-- Homogeneous-rate invariance of `outageHourProb` when `∀ κ, lam κ = lam κ₀`. -/
theorem outageHourProb_eq_of_const_rate {K : Type*} {lam : K → ℝ} {κ₀ : K}
    (hlam : ∀ κ, lam κ = lam κ₀) (tau : ℝ) (κ : K) :
    outageHourProb (lam κ) tau = outageHourProb (lam κ₀) tau := by rw [hlam κ]

/-- Homogeneous-rate invariance of `noOutageProb` when `∀ κ, lam κ = lam κ₀`. -/
theorem noOutageProb_eq_of_const_rate {K : Type*} {lam : K → ℝ} {κ₀ : K}
    (hlam : ∀ κ, lam κ = lam κ₀) (tau : ℝ) (κ : K) :
    noOutageProb (lam κ) tau = noOutageProb (lam κ₀) tau := by rw [hlam κ]

end EventProbabilities

/-! ### 2. No-Contingency and Single-Generator Contingency Scenarios -/

section ContingencyScenarios

/-- Probability `∏ κ, noOutageProb (lam κ) tau` of the no-contingency scenario under independent
generator outages. -/
noncomputable def noContingencyProb {K : Type*} [Fintype K] (lam : K → ℝ) (tau : ℝ) : ℝ :=
  ∏ κ : K, noOutageProb (lam κ) tau

@[grind =] lemma noContingencyProb_def {K : Type*} [Fintype K] (lam : K → ℝ) (tau : ℝ) :
    noContingencyProb lam tau = ∏ κ : K, noOutageProb (lam κ) tau := by rfl

/-- Joint survival probability `∏ y ≠ κ, noOutageProb (lam y) tau` of all generators other than
`κ`, defined without requiring `[DecidableEq K]` in public signatures. -/
noncomputable def remainingNoOutageProb {K : Type*} [Fintype K] (lam : K → ℝ) (tau : ℝ)
    (κ : K) : ℝ := by
  classical exact ∏ y ∈ Finset.univ.filter (· ≠ κ), noOutageProb (lam y) tau

/-- Probability of the single-generator contingency scenario in which generator `κ` fails during
hour `tau` while every other generator `y ≠ κ` survives the scheduling horizon. -/
noncomputable def singleContingencyProb {K : Type*} [Fintype K] (lam : K → ℝ) (tau : ℝ)
    (κ : K) : ℝ := by
  classical exact outageHourProb (lam κ) tau * ∏ y ∈ Finset.univ.filter (· ≠ κ),
    noOutageProb (lam y) tau

@[grind =] lemma singleContingencyProb_eq_mul_remaining {K : Type*} [Fintype K] (lam : K → ℝ)
    (tau : ℝ) (κ : K) :
    singleContingencyProb lam tau κ =
      outageHourProb (lam κ) tau * remainingNoOutageProb lam tau κ := by rfl

/-- Credible contingency probability distribution on `Option K`, assigning `noContingencyProb` to
`none` (no generator outage) and `singleContingencyProb lam tau κ` to `some κ` (single outage of
generator `κ`). -/
noncomputable def contingencyProb {K : Type*} [Fintype K] (lam : K → ℝ) (tau : ℝ) :
    Option K → ℝ
  | none => noContingencyProb lam tau
  | some κ => singleContingencyProb lam tau κ

@[simp, grind =] lemma contingencyProb_none {K : Type*} [Fintype K] (lam : K → ℝ) (tau : ℝ) :
    contingencyProb lam tau none = noContingencyProb lam tau := by rfl

@[simp, grind =] lemma contingencyProb_some {K : Type*} [Fintype K] (lam : K → ℝ) (tau : ℝ)
    (κ : K) : contingencyProb lam tau (some κ) = singleContingencyProb lam tau κ := by rfl

/-- Product factorization `remainingNoOutageProb lam tau κ * noOutageProb (lam κ) tau =
noContingencyProb lam tau`. -/
theorem remainingNoOutageProb_mul_noOutageProb {K : Type*} [Fintype K] (lam : K → ℝ) (tau : ℝ)
    (κ : K) :
    remainingNoOutageProb lam tau κ * noOutageProb (lam κ) tau = noContingencyProb lam tau := by
  classical
  change (∏ y ∈ Finset.univ.filter (· ≠ κ), noOutageProb (lam y) tau) *
      noOutageProb (lam κ) tau = ∏ y : K, noOutageProb (lam y) tau
  have hfilter : Finset.univ.filter (· ≠ κ) = Finset.univ.erase κ := by ext y; simp [and_comm]
  rw [hfilter, Finset.prod_erase_mul _ _ (Finset.mem_univ κ)]

/-- Strict positivity of `noContingencyProb lam tau` for all failure-rate profiles `lam` and times
`tau`. -/
theorem noContingencyProb_pos {K : Type*} [Fintype K] (lam : K → ℝ) (tau : ℝ) :
    0 < noContingencyProb lam tau :=
  Finset.prod_pos fun κ _ ↦ noOutageProb_pos (lam κ) tau

/-- Nonnegativity of `noContingencyProb lam tau`. -/
theorem noContingencyProb_nonneg {K : Type*} [Fintype K] (lam : K → ℝ) (tau : ℝ) :
    0 ≤ noContingencyProb lam tau :=
  (noContingencyProb_pos lam tau).le

/-- Strict positivity of `remainingNoOutageProb lam tau κ` for all `lam`, `tau`, and `κ`. -/
theorem remainingNoOutageProb_pos {K : Type*} [Fintype K] (lam : K → ℝ) (tau : ℝ) (κ : K) :
    0 < remainingNoOutageProb lam tau κ := by
  classical exact Finset.prod_pos fun y _ ↦ noOutageProb_pos (lam y) tau

/-- Nonnegativity of `singleContingencyProb lam tau κ` when `0 ≤ lam κ`. -/
theorem singleContingencyProb_nonneg {K : Type*} [Fintype K] {lam : K → ℝ} {κ : K}
    (hlam : 0 ≤ lam κ) (tau : ℝ) :
    0 ≤ singleContingencyProb lam tau κ := by
  rw [singleContingencyProb_eq_mul_remaining]
  exact mul_nonneg (outageHourProb_nonneg hlam tau) (remainingNoOutageProb_pos lam tau κ).le

/-- Strict positivity of `singleContingencyProb lam tau κ` when `0 < lam κ`. -/
theorem singleContingencyProb_pos {K : Type*} [Fintype K] {lam : K → ℝ} {κ : K}
    (hlam : 0 < lam κ) (tau : ℝ) :
    0 < singleContingencyProb lam tau κ := by
  rw [singleContingencyProb_eq_mul_remaining]
  exact mul_pos (outageHourProb_pos hlam tau) (remainingNoOutageProb_pos lam tau κ)

/-- Nonnegativity of `contingencyProb lam tau c` when `∀ κ, 0 ≤ lam κ`. -/
theorem contingencyProb_nonneg {K : Type*} [Fintype K] {lam : K → ℝ}
    (hlam : ∀ κ, 0 ≤ lam κ) (tau : ℝ) : ∀ c : Option K, 0 ≤ contingencyProb lam tau c
  | none => noContingencyProb_nonneg lam tau
  | some κ => singleContingencyProb_nonneg (hlam κ) tau

/-- Strict positivity of `contingencyProb lam tau c` when `∀ κ, 0 < lam κ`. -/
theorem contingencyProb_pos {K : Type*} [Fintype K] {lam : K → ℝ}
    (hlam : ∀ κ, 0 < lam κ) (tau : ℝ) : ∀ c : Option K, 0 < contingencyProb lam tau c
  | none => noContingencyProb_pos lam tau
  | some κ => singleContingencyProb_pos (hlam κ) tau

/-- Under a homogeneous failure rate `lam₀`, the no-contingency probability equals
`noOutageProb lam₀ tau ^ Fintype.card K`. -/
theorem noContingencyProb_const {K : Type*} [Fintype K] (lam₀ tau : ℝ) :
    noContingencyProb (fun _ : K ↦ lam₀) tau = noOutageProb lam₀ tau ^ Fintype.card K := by
  rw [noContingencyProb_def, Finset.prod_const, Finset.card_univ]

/-- Under a homogeneous failure rate `lam₀`, the survival probability of the remaining
`Fintype.card K - 1` generators equals `noOutageProb lam₀ tau ^ (Fintype.card K - 1)`. -/
theorem remainingNoOutageProb_const {K : Type*} [Fintype K] (lam₀ tau : ℝ) (κ : K) :
    remainingNoOutageProb (fun _ : K ↦ lam₀) tau κ =
      noOutageProb lam₀ tau ^ (Fintype.card K - 1) := by
  classical
  change (∏ _y ∈ Finset.univ.filter (· ≠ κ), noOutageProb lam₀ tau) =
    noOutageProb lam₀ tau ^ (Fintype.card K - 1)
  have hfilter : Finset.univ.filter (· ≠ κ) = Finset.univ.erase κ := by ext y; simp [and_comm]
  rw [hfilter, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ κ), Finset.card_univ]

/-- Under a homogeneous failure rate `lam₀`, every single-generator contingency `κ` has probability
`outageHourProb lam₀ tau * noOutageProb lam₀ tau ^ (Fintype.card K - 1)`. -/
theorem singleContingencyProb_const {K : Type*} [Fintype K] (lam₀ tau : ℝ) (κ : K) :
    singleContingencyProb (fun _ : K ↦ lam₀) tau κ =
      outageHourProb lam₀ tau * noOutageProb lam₀ tau ^ (Fintype.card K - 1) := by
  rw [singleContingencyProb_eq_mul_remaining, remainingNoOutageProb_const]

/-- When all generators share a common failure rate `∀ κ, lam κ = lam κ₀`, the single-generator
contingency probability `singleContingencyProb lam tau κ` factors through the reference outage
probability `outageHourProb (lam κ₀) tau` and `remainingNoOutageProb lam tau κ`. -/
theorem singleContingencyProb_eq_of_const_rate {K : Type*} [Fintype K] {lam : K → ℝ} {κ₀ : K}
    (hlam : ∀ κ, lam κ = lam κ₀) (tau : ℝ) (κ : K) :
    singleContingencyProb lam tau κ =
      outageHourProb (lam κ₀) tau * remainingNoOutageProb lam tau κ := by
  rw [singleContingencyProb_eq_mul_remaining, hlam κ]

/-- Closed-form power evaluation of `singleContingencyProb lam tau κ` when `∀ κ, lam κ = lam κ₀`. -/
theorem singleContingencyProb_eq_pow_of_const_rate {K : Type*} [Fintype K] {lam : K → ℝ} {κ₀ : K}
    (hlam : ∀ κ, lam κ = lam κ₀) (tau : ℝ) (κ : K) :
    singleContingencyProb lam tau κ =
      outageHourProb (lam κ₀) tau * noOutageProb (lam κ₀) tau ^ (Fintype.card K - 1) := by
  rw [funext hlam, singleContingencyProb_const]

end ContingencyScenarios

/-! ### 3. Simultaneous Multi-Outage Residual and Strict Sub-Probability -/

section MultiOutageResidual

/-- Probability `(∏ κ ∈ S, outageHourProb (lam κ) tau) * (∏ y ∉ S, noOutageProb (lam y) tau)` that
precisely the subset `S : Finset K` of generators suffers an outage in hour `tau` while all
generators outside `S` survive. -/
noncomputable def multiOutageSetProb {K : Type*} [Fintype K] (lam : K → ℝ) (tau : ℝ)
    (S : Finset K) : ℝ := by
  classical exact (∏ κ ∈ S, outageHourProb (lam κ) tau) *
    (∏ y ∈ Finset.univ.filter (· ∉ S), noOutageProb (lam y) tau)

/-- Total probability of simultaneous multi-generator outages (`2 ≤ S.card`), omitted from the
single-contingency scenario model `Option K`. -/
noncomputable def simultaneousMultiOutageProb {K : Type*} [Fintype K] (lam : K → ℝ)
    (tau : ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset K).powerset.filter (fun S ↦ 2 ≤ S.card),
    multiOutageSetProb lam tau S

@[grind =] lemma simultaneousMultiOutageProb_def {K : Type*} [Fintype K] (lam : K → ℝ)
    (tau : ℝ) :
    simultaneousMultiOutageProb lam tau =
      ∑ S ∈ (Finset.univ : Finset K).powerset.filter (fun S ↦ 2 ≤ S.card),
        multiOutageSetProb lam tau S := by rfl

/-- At the empty outage set `∅`, `multiOutageSetProb` equals `noContingencyProb lam tau`. -/
@[simp] theorem multiOutageSetProb_empty {K : Type*} [Fintype K] (lam : K → ℝ) (tau : ℝ) :
    multiOutageSetProb lam tau ∅ = noContingencyProb lam tau := by
  classical
  change (∏ κ ∈ (∅ : Finset K), outageHourProb (lam κ) tau) *
      (∏ y ∈ Finset.univ.filter (· ∉ (∅ : Finset K)), noOutageProb (lam y) tau) =
    ∏ y : K, noOutageProb (lam y) tau
  simp

/-- At a singleton outage set `{κ}`, `multiOutageSetProb` equals
`singleContingencyProb lam tau κ`. -/
@[simp] theorem multiOutageSetProb_singleton {K : Type*} [Fintype K] (lam : K → ℝ) (tau : ℝ)
    (κ : K) : multiOutageSetProb lam tau {κ} = singleContingencyProb lam tau κ := by
  classical
  change (∏ x ∈ ({κ} : Finset K), outageHourProb (lam x) tau) *
      (∏ y ∈ Finset.univ.filter (· ∉ ({κ} : Finset K)), noOutageProb (lam y) tau) =
    outageHourProb (lam κ) tau * ∏ y ∈ Finset.univ.filter (· ≠ κ), noOutageProb (lam y) tau
  simp

/-- Nonnegativity of `multiOutageSetProb lam tau S` when all failure rates are nonnegative. -/
theorem multiOutageSetProb_nonneg {K : Type*} [Fintype K] {lam : K → ℝ}
    (hlam : ∀ κ, 0 ≤ lam κ) (tau : ℝ) (S : Finset K) :
    0 ≤ multiOutageSetProb lam tau S := by
  classical
  exact mul_nonneg (Finset.prod_nonneg fun κ _ ↦ outageHourProb_nonneg (hlam κ) tau)
    (Finset.prod_nonneg fun y _ ↦ noOutageProb_nonneg (lam y) tau)

/-- Strict positivity of `multiOutageSetProb lam tau S` when all failure rates are strictly
positive. -/
theorem multiOutageSetProb_pos {K : Type*} [Fintype K] {lam : K → ℝ}
    (hlam : ∀ κ, 0 < lam κ) (tau : ℝ) (S : Finset K) :
    0 < multiOutageSetProb lam tau S := by
  classical
  exact mul_pos (Finset.prod_pos fun κ _ ↦ outageHourProb_pos (hlam κ) tau)
    (Finset.prod_pos fun y _ ↦ noOutageProb_pos (lam y) tau)

/-- Nonnegativity of `simultaneousMultiOutageProb lam tau` when all failure rates are
nonnegative. -/
theorem simultaneousMultiOutageProb_nonneg {K : Type*} [Fintype K] {lam : K → ℝ}
    (hlam : ∀ κ, 0 ≤ lam κ) (tau : ℝ) :
    0 ≤ simultaneousMultiOutageProb lam tau :=
  Finset.sum_nonneg fun S _ ↦ multiOutageSetProb_nonneg hlam tau S

/-- Exact multilinear expansion decomposing `∏ κ, (outageHourProb (lam κ) tau +
noOutageProb (lam κ) tau)` into the credible contingency mass `∑ c : Option K,
contingencyProb lam tau c` plus the simultaneous multi-outage residual
`simultaneousMultiOutageProb lam tau`. -/
theorem prod_outage_add_noOutage_eq_sum_contingencyProb_add_multi {K : Type*} [Fintype K]
    (lam : K → ℝ) (tau : ℝ) :
    (∏ κ : K, (outageHourProb (lam κ) tau + noOutageProb (lam κ) tau)) =
      (∑ c : Option K, contingencyProb lam tau c) + simultaneousMultiOutageProb lam tau := by
  classical
  rw [Finset.prod_add]
  have hsdiff : ∀ S ∈ (Finset.univ : Finset K).powerset,
      (∏ κ ∈ S, outageHourProb (lam κ) tau) *
        (∏ y ∈ Finset.univ \ S, noOutageProb (lam y) tau) = multiOutageSetProb lam tau S := by
    intro S _
    change _ = (∏ κ ∈ S, outageHourProb (lam κ) tau) *
      (∏ y ∈ Finset.univ.filter (· ∉ S), noOutageProb (lam y) tau)
    rw [Finset.sdiff_eq_filter]
  rw [Finset.sum_congr rfl hsdiff, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset K).powerset (fun S : Finset K ↦ 2 ≤ S.card) (multiOutageSetProb lam tau),
    add_comm]
  congr 1
  symm
  refine Finset.sum_bij
    (fun (c : Option K) _ ↦ match c with | none => (∅ : Finset K) | some κ => {κ})
    (fun c _ ↦ by cases c <;> simp) (fun c₁ _ c₂ _ h ↦ ?_) (fun S hS ↦ ?_)
    (fun c _ ↦ by cases c <;> simp [contingencyProb_none, contingencyProb_some])
  · cases c₁ with
    | none =>
      cases c₂ with
      | none => rfl
      | some κ₂ => exact absurd h.symm (Finset.singleton_ne_empty κ₂)
    | some κ₁ =>
      cases c₂ with
      | none => exact absurd h (Finset.singleton_ne_empty κ₁)
      | some κ₂ => exact congrArg some (Finset.singleton_injective h)
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    rcases (by omega : S.card = 0 ∨ S.card = 1) with h0 | h1
    · exact ⟨none, Finset.mem_univ _, (Finset.card_eq_zero.mp h0).symm⟩
    · rcases Finset.card_eq_one.mp h1 with ⟨κ, rfl⟩
      exact ⟨some κ, Finset.mem_univ _, rfl⟩

/-- In the first hour `tau = 1`, the credible single-contingency probabilities and the simultaneous
multi-outage probability sum to `1`. -/
theorem sum_contingencyProb_add_simultaneous_eq_one {K : Type*} [Fintype K] (lam : K → ℝ) :
    (∑ c : Option K, contingencyProb lam 1 c) + simultaneousMultiOutageProb lam 1 = 1 := by
  rw [← prod_outage_add_noOutage_eq_sum_contingencyProb_add_multi]; simp

/-- For nonnegative failure rates and `1 ≤ tau`, the credible contingency probabilities sum to at
most `1`. -/
theorem sum_contingencyProb_le_one {K : Type*} [Fintype K] {lam : K → ℝ} {tau : ℝ}
    (hlam : ∀ κ, 0 ≤ lam κ) (htau : 1 ≤ tau) :
    ∑ c : Option K, contingencyProb lam tau c ≤ 1 := by
  have hprod : (∏ κ : K, (outageHourProb (lam κ) tau + noOutageProb (lam κ) tau)) ≤ 1 :=
    Finset.prod_le_one₀
      (fun κ _ ↦ add_nonneg (outageHourProb_nonneg (hlam κ) tau) (noOutageProb_nonneg (lam κ) tau))
      (fun κ _ ↦ outageHourProb_add_noOutageProb_le_one (hlam κ) htau)
  linarith [prod_outage_add_noOutage_eq_sum_contingencyProb_add_multi lam tau,
    simultaneousMultiOutageProb_nonneg hlam tau]

/-- Whenever there are at least two distinct contingencies (`[Nontrivial K]`) with strictly positive
failure rates, the simultaneous multi-outage residual `simultaneousMultiOutageProb lam tau` is
strictly positive. -/
theorem simultaneousMultiOutageProb_pos {K : Type*} [Fintype K] [Nontrivial K] {lam : K → ℝ}
    {tau : ℝ} (hlam : ∀ κ, 0 < lam κ) :
    0 < simultaneousMultiOutageProb lam tau := by
  classical
  rcases exists_pair_ne K with ⟨κ₁, κ₂, hne⟩
  have hmem : ({κ₁, κ₂} : Finset K) ∈
      (Finset.univ : Finset K).powerset.filter (fun S ↦ 2 ≤ S.card) := by
    simp [Finset.card_pair hne]
  exact lt_of_lt_of_le (multiOutageSetProb_pos hlam tau {κ₁, κ₂})
    (Finset.single_le_sum (fun S _ ↦ (multiOutageSetProb_pos hlam tau S).le) hmem)

/-- For at least two distinct contingencies (`[Nontrivial K]`), strictly positive failure rates
`∀ κ, 0 < lam κ`, and `1 ≤ tau`, the sum of no-contingency and single-generator contingency
probabilities is strictly less than `1` because simultaneous multi-generator outages carry strictly
positive probability. -/
theorem sum_contingencyProb_lt_one {K : Type*} [Fintype K] [Nontrivial K] {lam : K → ℝ}
    {tau : ℝ} (hlam : ∀ κ, 0 < lam κ) (htau : 1 ≤ tau) :
    ∑ c : Option K, contingencyProb lam tau c < 1 := by
  have hprod : (∏ κ : K, (outageHourProb (lam κ) tau + noOutageProb (lam κ) tau)) ≤ 1 :=
    Finset.prod_le_one₀
      (fun κ _ ↦ add_nonneg (outageHourProb_pos (hlam κ) tau).le (noOutageProb_nonneg (lam κ) tau))
      (fun κ _ ↦ outageHourProb_add_noOutageProb_le_one (hlam κ).le htau)
  linarith [prod_outage_add_noOutage_eq_sum_contingencyProb_add_multi lam tau,
    simultaneousMultiOutageProb_pos (tau := tau) hlam]

end MultiOutageResidual

/-! ### 4. Rigorous Numerical Verification of the `MTTF = 1000 h`, `K = 4` Benchmark -/

section BenchmarkBounds

/-- Sharp auxiliary Taylor-series enclosure for `noOutageProb (failureRate 1000) 1 = exp(-1/1000)`,
bounding it within `10⁻⁸` of `0.99900050`. -/
private lemma noOutageProb_mttf1000_sharp_bounds :
    99900049 / 100000000 < noOutageProb (failureRate 1000) 1 ∧
      noOutageProb (failureRate 1000) 1 < 99900051 / 100000000 := by
  have hval : noOutageProb (failureRate 1000) 1 = (Real.exp (1 / 1000))⁻¹ := by
    rw [noOutageProb_def, failureRate_def, mul_one, Real.exp_neg]
  rw [hval]
  have hlow_exp : 2002001 / 2000000 ≤ Real.exp (1 / 1000) := by
    linarith [Real.quadratic_le_exp_of_nonneg (x := (1 : ℝ) / 1000) (by norm_num)]
  have hhigh_exp : Real.exp (1 / 1000) ≤ 4504502251 / 4500000000 := by
    have hb := Real.exp_bound' (x := (1 : ℝ) / 1000) (by norm_num) (by norm_num) (n := 3)
      (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    norm_num at hb; exact hb
  have hexp_pos : 0 < Real.exp (1 / 1000) := Real.exp_pos _
  exact ⟨(lt_inv_comm₀ (by norm_num) hexp_pos).mpr (by linarith),
    (inv_lt_comm₀ hexp_pos (by norm_num)).mpr (by linarith)⟩

/-- For `MTTF = 1000` hours at `tau = 1`, the single-hour outage probability lies strictly in
`(0.9994 × 10⁻³, 0.9996 × 10⁻³)`. -/
theorem outageHourProb_mttf1000_bounds :
    9994 / 10000000 < outageHourProb (failureRate 1000) 1 ∧
      outageHourProb (failureRate 1000) 1 < 9996 / 10000000 := by
  obtain ⟨hlow, hhigh⟩ := noOutageProb_mttf1000_sharp_bounds
  rw [outageHourProb_one_eq_one_sub_noOutageProb]; constructor <;> linarith

/-- For `MTTF = 1000` hours at `tau = 1`, the survival probability `noOutageProb` lies strictly in
`(0.9990, 0.9991)`. -/
theorem noOutageProb_mttf1000_bounds :
    9990 / 10000 < noOutageProb (failureRate 1000) 1 ∧
      noOutageProb (failureRate 1000) 1 < 9991 / 10000 := by
  obtain ⟨hlow, hhigh⟩ := noOutageProb_mttf1000_sharp_bounds; constructor <;> linarith

/-- For `4` independent generators with `MTTF = 1000` hours at `tau = 1`, the no-contingency
probability lies strictly in `(0.9960, 0.9961)`. -/
theorem noContingencyProb_mttf1000_fin4_bounds :
    9960 / 10000 < noContingencyProb (fun _ : Fin 4 ↦ failureRate 1000) 1 ∧
      noContingencyProb (fun _ : Fin 4 ↦ failureRate 1000) 1 < 9961 / 10000 := by
  obtain ⟨hlow, hhigh⟩ := noOutageProb_mttf1000_sharp_bounds
  rw [noContingencyProb_const, Fintype.card_fin]
  have hp_nonneg : 0 ≤ noOutageProb (failureRate 1000) 1 := noOutageProb_nonneg _ _
  constructor
  · linarith [pow_lt_pow_left₀ hlow (by norm_num) (n := 4) (by decide),
      show (9960 / 10000 : ℝ) < (99900049 / 100000000 : ℝ) ^ 4 by norm_num]
  · linarith [pow_lt_pow_left₀ hhigh hp_nonneg (n := 4) (by decide),
      show (99900051 / 100000000 : ℝ) ^ 4 < (9961 / 10000 : ℝ) by norm_num]

/-- For `4` independent generators with `MTTF = 1000` hours at `tau = 1`, each single-generator
contingency probability lies strictly in `(0.9964 × 10⁻³, 0.9966 × 10⁻³)`. -/
theorem singleContingencyProb_mttf1000_fin4_bounds (κ : Fin 4) :
    9964 / 10000000 < singleContingencyProb (fun _ : Fin 4 ↦ failureRate 1000) 1 κ ∧
      singleContingencyProb (fun _ : Fin 4 ↦ failureRate 1000) 1 κ < 9966 / 10000000 := by
  obtain ⟨hlow, hhigh⟩ := noOutageProb_mttf1000_sharp_bounds
  rw [singleContingencyProb_const, Fintype.card_fin]
  change 9964 / 10000000 < outageHourProb (failureRate 1000) 1 *
      noOutageProb (failureRate 1000) 1 ^ 3 ∧
    outageHourProb (failureRate 1000) 1 *
      noOutageProb (failureRate 1000) 1 ^ 3 < 9966 / 10000000
  rw [outageHourProb_one_eq_one_sub_noOutageProb]
  have hq_low : 99949 / 100000000 < 1 - noOutageProb (failureRate 1000) 1 := by linarith
  have hq_high : 1 - noOutageProb (failureRate 1000) 1 < 99951 / 100000000 := by linarith
  have hp_nonneg : 0 ≤ noOutageProb (failureRate 1000) 1 := noOutageProb_nonneg _ _
  have hp3_low : (99900049 / 100000000 : ℝ) ^ 3 < noOutageProb (failureRate 1000) 1 ^ 3 :=
    pow_lt_pow_left₀ hlow (by norm_num) (by decide)
  have hp3_high : noOutageProb (failureRate 1000) 1 ^ 3 < (99900051 / 100000000 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hhigh hp_nonneg (by decide)
  constructor
  · linarith [mul_lt_mul'' hq_low hp3_low (by norm_num) (by norm_num),
      show (9964 / 10000000 : ℝ) <
        (99949 / 100000000 : ℝ) * (99900049 / 100000000 : ℝ) ^ 3 by norm_num]
  · linarith [mul_lt_mul'' hq_high hp3_high (by linarith) (pow_nonneg hp_nonneg 3),
      show (99951 / 100000000 : ℝ) * (99900051 / 100000000 : ℝ) ^ 3 <
        (9966 / 10000000 : ℝ) by norm_num]

/-- For `4` independent generators with `MTTF = 1000` hours at `tau = 1`, the sum of the `5`
credible contingency probabilities on `Option (Fin 4)` lies strictly in `(0.9999, 1)`. -/
theorem sum_contingencyProb_mttf1000_fin4_bounds :
    9999 / 10000 <
        ∑ c : Option (Fin 4), contingencyProb (fun _ : Fin 4 ↦ failureRate 1000) 1 c ∧
      (∑ c : Option (Fin 4), contingencyProb (fun _ : Fin 4 ↦ failureRate 1000) 1 c) < 1 := by
  constructor
  · rw [Fintype.sum_option, contingencyProb_none]
    have hsc : ∀ κ ∈ (Finset.univ : Finset (Fin 4)),
        (9964 / 10000000 : ℝ) ≤
          contingencyProb (fun _ : Fin 4 ↦ failureRate 1000) 1 (some κ) :=
      fun κ _ ↦ (singleContingencyProb_mttf1000_fin4_bounds κ).1.le
    have hsum := Finset.sum_le_sum hsc
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith [noContingencyProb_mttf1000_fin4_bounds.1]
  · exact sum_contingencyProb_lt_one (fun _ ↦ failureRate_pos (by norm_num)) le_rfl

/-- For `4` independent generators with `MTTF = 1000` hours at `tau = 1`, the omitted simultaneous
multi-outage probability is strictly positive and strictly smaller than `10⁻⁴`. -/
theorem simultaneousMultiOutageProb_mttf1000_fin4_bounds :
    0 < simultaneousMultiOutageProb (fun _ : Fin 4 ↦ failureRate 1000) 1 ∧
      simultaneousMultiOutageProb (fun _ : Fin 4 ↦ failureRate 1000) 1 < 1 / 10000 := by
  obtain ⟨hlow, hhigh⟩ := sum_contingencyProb_mttf1000_fin4_bounds
  have htot := sum_contingencyProb_add_simultaneous_eq_one (fun _ : Fin 4 ↦ failureRate 1000)
  constructor <;> linarith

end BenchmarkBounds

/-! ### 5. Two-Stage Scenario Tree (`Option K × Ω`) -/

section ScenarioTree

/-- Equiprobable wind power realization weights on a finite wind scenario set `Ω`, defined via
`Optimization.uniformWeights Ω`. -/
noncomputable def windScenarioProb (Ω : Type*) [Fintype Ω] : Ω → ℝ :=
  Optimization.uniformWeights Ω

lemma windScenarioProb_def (Ω : Type*) [Fintype Ω] :
    windScenarioProb Ω = Optimization.uniformWeights Ω := by rfl

@[simp, grind =] lemma windScenarioProb_apply (Ω : Type*) [Fintype Ω] (ω : Ω) :
    windScenarioProb Ω ω = (Fintype.card Ω : ℝ)⁻¹ :=
  Optimization.uniformWeights_apply Ω ω

/-- On any nonempty finite wind scenario space `Ω`, `windScenarioProb Ω` satisfies
`Optimization.IsProbWeights`. -/
theorem isProbWeights_windScenarioProb (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    Optimization.IsProbWeights (windScenarioProb Ω) :=
  Optimization.isProbWeights_uniformWeights Ω

/-- Joint scenario weight `π_ξ = π_ω * π_c` on the product scenario set `C × Ω` under statistical
independence between equipment contingencies `c : C` and wind power realizations `ω : Ω`. -/
def jointScenarioProb {C Ω : Type*} (πc : C → ℝ) (πω : Ω → ℝ) (ξ : C × Ω) : ℝ :=
  πω ξ.2 * πc ξ.1

lemma jointScenarioProb_def {C Ω : Type*} (πc : C → ℝ) (πω : Ω → ℝ) (ξ : C × Ω) :
    jointScenarioProb πc πω ξ = πω ξ.2 * πc ξ.1 := by rfl

@[simp, grind =] lemma jointScenarioProb_apply {C Ω : Type*} (πc : C → ℝ) (πω : Ω → ℝ)
    (ξ : C × Ω) : jointScenarioProb πc πω ξ = πω ξ.2 * πc ξ.1 := by rfl

lemma jointScenarioProb_mk {C Ω : Type*} (πc : C → ℝ) (πω : Ω → ℝ) (c : C) (ω : Ω) :
    jointScenarioProb πc πω (c, ω) = πω ω * πc c := by rfl

/-- Nonnegativity of `jointScenarioProb πc πω ξ` under nonnegative marginal weights. -/
theorem jointScenarioProb_nonneg {C Ω : Type*} {πc : C → ℝ} {πω : Ω → ℝ}
    (hc : ∀ c, 0 ≤ πc c) (hω : ∀ ω, 0 ≤ πω ω) (ξ : C × Ω) :
    0 ≤ jointScenarioProb πc πω ξ := mul_nonneg (hω ξ.2) (hc ξ.1)

/-- Strict positivity of `jointScenarioProb πc πω ξ` under strictly positive marginal weights. -/
theorem jointScenarioProb_pos {C Ω : Type*} {πc : C → ℝ} {πω : Ω → ℝ}
    (hc : ∀ c, 0 < πc c) (hω : ∀ ω, 0 < πω ω) (ξ : C × Ω) :
    0 < jointScenarioProb πc πω ξ := mul_pos (hω ξ.2) (hc ξ.1)

/-- Total joint scenario mass over `C × Ω` factors as `(∑ ω, πω ω) * (∑ c, πc c)`. -/
theorem sum_jointScenarioProb {C Ω : Type*} [Fintype C] [Fintype Ω] (πc : C → ℝ) (πω : Ω → ℝ) :
    (∑ ξ : C × Ω, jointScenarioProb πc πω ξ) = (∑ ω : Ω, πω ω) * (∑ c : C, πc c) := by
  rw [Fintype.sum_prod_type]
  simp only [jointScenarioProb_apply, ← Finset.sum_mul, ← Finset.mul_sum]

/-- With equiprobable wind scenarios on nonempty `Ω`, total joint scenario mass on `Option K × Ω`
equals `∑ c : Option K, contingencyProb lam tau c`. -/
theorem sum_jointScenarioProb_uniform_wind {K Ω : Type*} [Fintype K] [Fintype Ω] [Nonempty Ω]
    (lam : K → ℝ) (tau : ℝ) :
    (∑ ξ : Option K × Ω, jointScenarioProb (contingencyProb lam tau) (windScenarioProb Ω) ξ) =
      ∑ c : Option K, contingencyProb lam tau c := by
  rw [sum_jointScenarioProb, (isProbWeights_windScenarioProb Ω).sum_eq_one, one_mul]

/-- Upper bound `≤ 1` on total joint scenario mass on `Option K × Ω` when `∀ κ, 0 ≤ lam κ`,
`1 ≤ tau`. -/
theorem sum_jointScenarioProb_le_one {K Ω : Type*} [Fintype K] [Fintype Ω] [Nonempty Ω]
    {lam : K → ℝ} {tau : ℝ} (hlam : ∀ κ, 0 ≤ lam κ) (htau : 1 ≤ tau) :
    ∑ ξ : Option K × Ω, jointScenarioProb (contingencyProb lam tau) (windScenarioProb Ω) ξ ≤ 1 := by
  rw [sum_jointScenarioProb_uniform_wind]; exact sum_contingencyProb_le_one hlam htau

/-- For `[Nontrivial K]`, nonempty `Ω`, strictly positive failure rates, and `1 ≤ tau`, the
unnormalized joint scenario weights on `Option K × Ω` sum to strictly less than `1`. -/
theorem sum_jointScenarioProb_lt_one {K Ω : Type*} [Fintype K] [Fintype Ω]
    [Nontrivial K] [Nonempty Ω] {lam : K → ℝ} {tau : ℝ}
    (hlam : ∀ κ, 0 < lam κ) (htau : 1 ≤ tau) :
    ∑ ξ : Option K × Ω, jointScenarioProb (contingencyProb lam tau) (windScenarioProb Ω) ξ < 1 := by
  rw [sum_jointScenarioProb_uniform_wind]; exact sum_contingencyProb_lt_one hlam htau

/-- Product of normalized probability distributions `IsProbWeights πc` and `IsProbWeights πω` is a
normalized probability distribution on `C × Ω`. -/
theorem isProbWeights_jointScenarioProb {C Ω : Type*} [Fintype C] [Fintype Ω]
    {πc : C → ℝ} {πω : Ω → ℝ}
    (hc : Optimization.IsProbWeights πc) (hω : Optimization.IsProbWeights πω) :
    Optimization.IsProbWeights (jointScenarioProb πc πω) := by
  rw [Optimization.isProbWeights_iff]
  refine ⟨fun ξ ↦ mul_nonneg (hω.nonneg ξ.2) (hc.nonneg ξ.1), ?_⟩
  rw [sum_jointScenarioProb, hω.sum_eq_one, hc.sum_eq_one, mul_one]

/-- Normalization `ξ ↦ π ξ / ∑ η, π η` rescaling nonnegative scenario weights to unit mass. -/
noncomputable def normalizeScenarioWeights {Ξ : Type*} [Fintype Ξ] (π : Ξ → ℝ) (ξ : Ξ) : ℝ :=
  π ξ / ∑ η : Ξ, π η

lemma normalizeScenarioWeights_def {Ξ : Type*} [Fintype Ξ] (π : Ξ → ℝ) (ξ : Ξ) :
    normalizeScenarioWeights π ξ = π ξ / ∑ η : Ξ, π η := by rfl

@[simp, grind =] lemma normalizeScenarioWeights_apply {Ξ : Type*} [Fintype Ξ] (π : Ξ → ℝ)
    (ξ : Ξ) : normalizeScenarioWeights π ξ = π ξ / ∑ η : Ξ, π η := by rfl

/-- Any nonnegative scenario weight family with at least one strictly positive weight normalizes to
`Optimization.IsProbWeights`. -/
theorem isProbWeights_normalizeScenarioWeights {Ξ : Type*} [Fintype Ξ] {π : Ξ → ℝ}
    (hπ : ∀ ξ, 0 ≤ π ξ) (hpos : ∃ ξ, 0 < π ξ) :
    Optimization.IsProbWeights (normalizeScenarioWeights π) := by
  rcases hpos with ⟨ξ₀, hξ₀⟩
  have hsum_pos : 0 < ∑ η : Ξ, π η :=
    lt_of_lt_of_le hξ₀ (Finset.single_le_sum (fun η _ ↦ hπ η) (Finset.mem_univ ξ₀))
  rw [Optimization.isProbWeights_iff]
  refine ⟨fun ξ ↦ div_nonneg (hπ ξ) hsum_pos.le, ?_⟩
  simp only [normalizeScenarioWeights_apply, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hsum_pos.ne'

/-- For nonnegative failure rates, normalizing `contingencyProb lam tau` yields probability weights
on `Option K`. -/
theorem isProbWeights_normalize_contingencyProb {K : Type*} [Fintype K] {lam : K → ℝ}
    (hlam : ∀ κ, 0 ≤ lam κ) (tau : ℝ) :
    Optimization.IsProbWeights (normalizeScenarioWeights (contingencyProb lam tau)) :=
  isProbWeights_normalizeScenarioWeights (contingencyProb_nonneg hlam tau)
    ⟨none, noContingencyProb_pos lam tau⟩

/-- Normalizing `jointScenarioProb πc πω` when `IsProbWeights πω` commutes with normalizing `πc`. -/
theorem normalizeScenarioWeights_jointScenarioProb_of_isProbWeights
    {C Ω : Type*} [Fintype C] [Fintype Ω] (πc : C → ℝ) {πω : Ω → ℝ}
    (hω : Optimization.IsProbWeights πω) (ξ : C × Ω) :
    normalizeScenarioWeights (jointScenarioProb πc πω) ξ =
      jointScenarioProb (normalizeScenarioWeights πc) πω ξ := by
  rw [normalizeScenarioWeights_apply, sum_jointScenarioProb, hω.sum_eq_one, one_mul,
    jointScenarioProb_apply, jointScenarioProb_apply, normalizeScenarioWeights_apply, mul_div_assoc]

/-- Fubini decomposition of `Optimization.recourseObjective` over `jointScenarioProb πc πω` into
nested contingency and wind recourse expectations. -/
theorem recourseObjective_jointScenarioProb {C Ω X : Type*} [Fintype C] [Fintype Ω]
    (πc : C → ℝ) (πω : Ω → ℝ) (q : C × Ω → X → ℝ) (x : X) :
    Optimization.recourseObjective (jointScenarioProb πc πω) q x =
      Optimization.recourseObjective πc
        (fun c y ↦ Optimization.recourseObjective πω (fun ω z ↦ q (c, ω) z) y) x := by
  simp only [Optimization.recourseObjective_apply, Fintype.sum_prod_type, jointScenarioProb_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring

/-- Cardinality of the two-stage scenario tree `Option K × Ω`: `(|K| + 1) * |Ω|`. -/
theorem card_scenarioTree {K Ω : Type*} [Fintype K] [Fintype Ω] :
    Fintype.card (Option K × Ω) = (Fintype.card K + 1) * Fintype.card Ω := by
  rw [Fintype.card_prod, Fintype.card_option]

/-- In the modified IEEE RTS-96 benchmark (`4` contingencies, `10` wind scenarios), the scenario
tree has `50` scenarios. -/
theorem card_caseStudy_scenarioTree : Fintype.card (Option (Fin 4) × Fin 10) = 50 := by
  rw [card_scenarioTree, Fintype.card_fin, Fintype.card_fin]

end ScenarioTree

end Papers.arxiv_1904_03030
