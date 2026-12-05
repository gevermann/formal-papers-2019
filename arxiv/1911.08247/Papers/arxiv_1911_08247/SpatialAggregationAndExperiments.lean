module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herb Kunze, Davide La Torre, Simone
   Marsiglio, "A Multicriteria Macroeconomic Model with Intertemporal Equity and Spatial
   Spillovers", arXiv:1911.08247 (v1), https://arxiv.org/abs/1911.08247. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_08247.HamiltonianNecessity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spatial Aggregation and Numerical Experiments I–III

This module formalizes Section 5 of Kunze, La Torre, and Marsiglio (`arXiv:1911.08247v1`):
1. Experiment I (Section 5.1): control-eliminated $\epsilon$-constraint formulation
   Eqs. (16)--(19) and equivalence with the primal parabolic control problem.
2. Experiment II (Section 5.2): spatial aggregation of capital $K_M(t) = \int_\Omega K(x, t)\,dx$,
   consumption $C_M(t) = \int_\Omega C(x, t)\,dx$, and rate $c_M(t) = C_M(t)/K_M(t)$ in the
   linear-utility AK case ($U(C) = C, \alpha = 1$), exact spatial-to-1D ODE reduction,
   spatially homogeneous lifting, integration-by-parts objective representation, and closed-form
   bang-bang optimal control.
3. Experiment III (Section 5.3): continuous-time spatial-to-1D goal programming reduction
   Eqs. (24)--(27) and the discretized linear-programming goal programming model Eqs. (28)--(29)
   with its closed-form capital trajectory and $L^1$ deviation characterization.

## Main declarations

* `Papers.arxiv_1911_08247.reducedUtilityObjective`,
  `Papers.arxiv_1911_08247.IsReducedModelIIFeasible`,
  `Papers.arxiv_1911_08247.reducedModelII_of_modelIIUtilityFeasible`,
  `Papers.arxiv_1911_08247.modelIIUtilityFeasible_of_reducedModelII`: Experiment I control
  elimination equivalence.
* `Papers.arxiv_1911_08247.spatialTotalCapital`,
  `Papers.arxiv_1911_08247.spatialTotalConsumption`,
  `Papers.arxiv_1911_08247.averageConsumptionRate`,
  `Papers.arxiv_1911_08247.IsAggregatedODEFeasible`,
  `Papers.arxiv_1911_08247.spatialSolution_to_aggregatedODE`,
  `Papers.arxiv_1911_08247.aggregatedODE_to_spatialSolution`: Experiment II spatial aggregation
  reduction and homogeneous lifting.
* `Papers.arxiv_1911_08247.aggregatedUtilityObjective_eq_sub_add_integral`,
  `Papers.arxiv_1911_08247.bangBangImpatient_feasible`,
  `Papers.arxiv_1911_08247.bangBangImpatient_optimal`: Experiment II integration-by-parts
  identity and bang-bang optimal control.
* `Papers.arxiv_1911_08247.IsAggregatedContinuousGPFeasible`,
  `Papers.arxiv_1911_08247.spatialGP_to_aggregatedGP`,
  `Papers.arxiv_1911_08247.IsDiscreteGPFeasible`,
  `Papers.arxiv_1911_08247.discreteGP_capital_formula`,
  `Papers.arxiv_1911_08247.exists_zero_deviation_discreteGP`: Experiment III continuous GP
  reduction and discrete-time LP goal programming model.

## Source correspondence

* Section 5.1 (L461--522): Eqs. (16)--(19) and benchmark parameters.
* Section 5.2 (L524--576): spatial aggregate definitions $C_M, K_M, c_M$, 1D aggregate ODE
  system Eqs. (20)--(23), and bang-bang optimal control.
* Section 5.3 (L578--633): continuous and discretized goal programming systems Eqs. (24)--(29).
-/

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace Papers.arxiv_1911_08247

public section

noncomputable section

section PiecewiseCalculusHelpers

private lemma mem_sdiff_insert_of_mem_sdiff_left {a b c : ℝ} {G : Finset ℝ}
    (hc : c ∈ Ioo a b) {x : ℝ} (hx : x ∈ Ioo a c \ (G : Set ℝ)) :
    x ∈ Ioo a b \ ((insert c G : Finset ℝ) : Set ℝ) := by
  refine ⟨⟨hx.1.1, lt_trans hx.1.2 hc.2⟩, ?_⟩
  rw [Finset.coe_insert, mem_insert_iff, not_or]
  exact ⟨hx.1.2.ne, hx.2⟩

private lemma mem_sdiff_insert_of_mem_sdiff_right {a b c : ℝ} {G : Finset ℝ}
    (hc : c ∈ Ioo a b) {x : ℝ} (hx : x ∈ Ioo c b \ (G : Set ℝ)) :
    x ∈ Ioo a b \ ((insert c G : Finset ℝ) : Set ℝ) := by
  refine ⟨⟨lt_trans hc.1 hx.1.1, hx.1.2⟩, ?_⟩
  rw [Finset.coe_insert, mem_insert_iff, not_or]
  exact ⟨hx.1.1.ne', hx.2⟩

private lemma sdiff_insert_of_notMem_Ioo {a b c : ℝ} {G : Finset ℝ}
    (hc : c ∉ Ioo a b) :
    Ioo a b \ ((insert c G : Finset ℝ) : Set ℝ) = Ioo a b \ (G : Set ℝ) := by
  ext x
  simp only [Set.mem_sdiff, Finset.coe_insert, mem_insert_iff, not_or]
  refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ⟨?_, h.2⟩⟩⟩
  rintro rfl
  exact hc h.1

private lemma monotoneOn_of_deriv_nonneg_of_finset {f : ℝ → ℝ} :
    ∀ (G : Finset ℝ) {a b : ℝ}, a ≤ b →
      ContinuousOn f (Icc a b) →
      (∀ x ∈ Ioo a b \ (G : Set ℝ), HasDerivAt f (deriv f x) x) →
      (∀ x ∈ Ioo a b \ (G : Set ℝ), 0 ≤ deriv f x) →
      MonotoneOn f (Icc a b) := by
  intro G
  induction G using Finset.induction_on with
  | empty =>
    intro a b hab hf_cont hf_deriv hf_nonneg
    simp only [Finset.coe_empty, sdiff_empty] at hf_deriv hf_nonneg
    exact monotoneOn_of_deriv_nonneg (convex_Icc a b) hf_cont
      (fun x hx ↦
        (hf_deriv x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ hf_nonneg x (by simpa [interior_Icc] using hx))
  | @insert c G _ ih =>
    intro a b hab hf_cont hf_deriv hf_nonneg
    by_cases hc_mem : c ∈ Ioo a b
    · have hmono1 : MonotoneOn f (Icc a c) :=
        ih hc_mem.1.le (hf_cont.mono (Icc_subset_Icc_right hc_mem.2.le))
          (fun x hx ↦ hf_deriv x (mem_sdiff_insert_of_mem_sdiff_left hc_mem hx))
          (fun x hx ↦ hf_nonneg x (mem_sdiff_insert_of_mem_sdiff_left hc_mem hx))
      have hmono2 : MonotoneOn f (Icc c b) :=
        ih hc_mem.2.le (hf_cont.mono (Icc_subset_Icc_left hc_mem.1.le))
          (fun x hx ↦ hf_deriv x (mem_sdiff_insert_of_mem_sdiff_right hc_mem hx))
          (fun x hx ↦ hf_nonneg x (mem_sdiff_insert_of_mem_sdiff_right hc_mem hx))
      intro x hx y hy hxy
      by_cases hyc : y ≤ c
      · exact hmono1 ⟨hx.1, le_trans hxy hyc⟩ ⟨hy.1, hyc⟩ hxy
      · push Not at hyc
        by_cases hxc : x ≤ c
        · exact le_trans
            (hmono1 ⟨hx.1, hxc⟩ ⟨hc_mem.1.le, le_rfl⟩ hxc)
            (hmono2 ⟨le_rfl, hc_mem.2.le⟩ ⟨hyc.le, hy.2⟩ hyc.le)
        · push Not at hxc
          exact hmono2 ⟨hxc.le, hx.2⟩ ⟨hyc.le, hy.2⟩ hxy
    · rw [sdiff_insert_of_notMem_Ioo hc_mem] at hf_deriv hf_nonneg
      exact ih hab hf_cont hf_deriv hf_nonneg

private lemma antitoneOn_of_deriv_nonpos_of_finset {f : ℝ → ℝ} :
    ∀ (G : Finset ℝ) {a b : ℝ}, a ≤ b →
      ContinuousOn f (Icc a b) →
      (∀ x ∈ Ioo a b \ (G : Set ℝ), HasDerivAt f (deriv f x) x) →
      (∀ x ∈ Ioo a b \ (G : Set ℝ), deriv f x ≤ 0) →
      AntitoneOn f (Icc a b) := by
  intro G
  induction G using Finset.induction_on with
  | empty =>
    intro a b hab hf_cont hf_deriv hf_nonpos
    simp only [Finset.coe_empty, sdiff_empty] at hf_deriv hf_nonpos
    exact antitoneOn_of_deriv_nonpos (convex_Icc a b) hf_cont
      (fun x hx ↦
        (hf_deriv x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ hf_nonpos x (by simpa [interior_Icc] using hx))
  | @insert c G _ ih =>
    intro a b hab hf_cont hf_deriv hf_nonpos
    by_cases hc_mem : c ∈ Ioo a b
    · have hanti1 : AntitoneOn f (Icc a c) :=
        ih hc_mem.1.le (hf_cont.mono (Icc_subset_Icc_right hc_mem.2.le))
          (fun x hx ↦ hf_deriv x (mem_sdiff_insert_of_mem_sdiff_left hc_mem hx))
          (fun x hx ↦ hf_nonpos x (mem_sdiff_insert_of_mem_sdiff_left hc_mem hx))
      have hanti2 : AntitoneOn f (Icc c b) :=
        ih hc_mem.2.le (hf_cont.mono (Icc_subset_Icc_left hc_mem.1.le))
          (fun x hx ↦ hf_deriv x (mem_sdiff_insert_of_mem_sdiff_right hc_mem hx))
          (fun x hx ↦ hf_nonpos x (mem_sdiff_insert_of_mem_sdiff_right hc_mem hx))
      intro x hx y hy hxy
      by_cases hyc : y ≤ c
      · exact hanti1 ⟨hx.1, le_trans hxy hyc⟩ ⟨hy.1, hyc⟩ hxy
      · push Not at hyc
        by_cases hxc : x ≤ c
        · exact le_trans
            (hanti2 ⟨le_rfl, hc_mem.2.le⟩ ⟨hyc.le, hy.2⟩ hyc.le)
            (hanti1 ⟨hx.1, hxc⟩ ⟨hc_mem.1.le, le_rfl⟩ hxc)
        · push Not at hxc
          exact hanti2 ⟨hxc.le, hx.2⟩ ⟨hyc.le, hy.2⟩ hxy
    · rw [sdiff_insert_of_notMem_Ioo hc_mem] at hf_deriv hf_nonpos
      exact ih hab hf_cont hf_deriv hf_nonpos

private lemma integral_eq_sub_of_hasDerivAt_of_finset {f f' : ℝ → ℝ} :
    ∀ (G : Finset ℝ) {a b : ℝ}, a ≤ b →
      ContinuousOn f (Icc a b) →
      (∀ x ∈ Ioo a b \ (G : Set ℝ), HasDerivAt f (f' x) x) →
      IntervalIntegrable f' volume a b →
      (∫ x in a..b, f' x) = f b - f a := by
  intro G
  induction G using Finset.induction_on with
  | empty =>
    intro a b hab hf_cont hf_deriv hint
    simp only [Finset.coe_empty, sdiff_empty] at hf_deriv
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf_cont hf_deriv hint
  | @insert c G _ ih =>
    intro a b hab hf_cont hf_deriv hint
    by_cases hc_mem : c ∈ Ioo a b
    · have hint1 : IntervalIntegrable f' volume a c :=
        hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hc_mem.1.le hc_mem.2.le))
      have hint2 : IntervalIntegrable f' volume c b :=
        hint.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hc_mem.1.le hc_mem.2.le) right_mem_uIcc)
      have h1 := ih hc_mem.1.le (hf_cont.mono (Icc_subset_Icc_right hc_mem.2.le))
        (fun x hx ↦ hf_deriv x (mem_sdiff_insert_of_mem_sdiff_left hc_mem hx)) hint1
      have h2 := ih hc_mem.2.le (hf_cont.mono (Icc_subset_Icc_left hc_mem.1.le))
        (fun x hx ↦ hf_deriv x (mem_sdiff_insert_of_mem_sdiff_right hc_mem hx)) hint2
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h1, h2]
      ring
    · rw [sdiff_insert_of_notMem_Ioo hc_mem] at hf_deriv
      exact ih hab hf_cont hf_deriv hint

end PiecewiseCalculusHelpers

section ExperimentOneEpsilonControlElimination

variable {n : ℕ}

/-- Control-eliminated discounted utility objective for Experiment I (`\label{exp1}`, L485, L502):
$J(K) = \int_0^T \left(\int_\Omega U(C_K(x, t))\,dx\right) e^{-\rho t}\,dt$, where
$C_K(x, t) = -\partial_t K + \nabla \cdot (d\nabla K) + A K^\alpha - \delta_K K$. -/
def reducedUtilityObjective (D : GaussGreenBundle n) (T ρ : ℝ)
    (d : EuclideanSpace ℝ (Fin n) → ℝ) (U : ℝ → ℝ) (A δK α : ℝ)
    (K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : ℝ :=
  discountedUtilityCriterion D T ρ U (eliminatedConsumption d A δK α K) K

/-- Definitional equality for `reducedUtilityObjective`. -/
theorem reducedUtilityObjective_def (D : GaussGreenBundle n) (T ρ : ℝ)
    (d : EuclideanSpace ℝ (Fin n) → ℝ) (U : ℝ → ℝ) (A δK α : ℝ)
    (K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    reducedUtilityObjective D T ρ d U A δK α K =
      discountedUtilityCriterion D T ρ U (eliminatedConsumption d A δK α K) K := by
  unfold reducedUtilityObjective; rfl

/-- Feasibility of a state trajectory `K` in the control-eliminated $\epsilon$-constraint
formulation (`\eqref{eq_system2}`, L488–498): `K` satisfies spatial $C^2$ and temporal $C^0$/$C^1$
regularity, $\int_\Omega K(x, T)\,dx \ge \epsilon$, nonnegativity of implied consumption
$C_K(x, t) \ge 0$, homogeneous Neumann boundary conditions, and $K(x, 0) = K_0(x)$. -/
def IsReducedModelIIFeasible (D : GaussGreenBundle n) (T : ℝ)
    (d : EuclideanSpace ℝ (Fin n) → ℝ) (A δK α : ℝ)
    (K₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ K x t)) ∧
  (∀ x ∈ D.interiorSet, ContinuousOn (fun t ↦ K x t) (Icc 0 T)) ∧
  (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T,
    HasDerivAt (fun s ↦ K x s) (deriv (fun s ↦ K x s) t) t) ∧
  (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, 0 ≤ eliminatedConsumption d A δK α K x t) ∧
  (∀ t ∈ Ioo 0 T, ∀ x ∈ frontier D.interiorSet,
    ⟪spatialDiffusionFlux d K t x, D.outwardNormal x⟫_ℝ = 0) ∧
  (∀ x ∈ D.interiorSet, K x 0 = K₀ x) ∧
  ε ≤ terminalCapitalCriterion D T (eliminatedConsumption d A δK α K) K

/-- Forward direction of Experiment I control elimination (L482–498): every nonnegative
control-state solution `(C, K)` of the $\epsilon$-constraint problem `\eqref{eq_system2}`
eliminates to a feasible `K` with $C(x, t) = C_K(x, t)$ on $\Omega \times (0, T)$ and identical
objective value. -/
theorem reducedModelII_of_modelIIUtilityFeasible {D : GaussGreenBundle n}
    (hΩ : MeasurableSet D.interiorSet) {T ρ : ℝ} (hT : 0 ≤ T)
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {U : ℝ → ℝ} {A δK α : ℝ}
    {K₀ : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    {C K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hfeas : (C, K) ∈ modelIIUtilityFeasible D T d (ramseyNetProduction A δK α) K₀ ε)
    (hC_nn : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, 0 ≤ C x t) :
    IsReducedModelIIFeasible D T d A δK α K₀ ε K ∧
      (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T,
        C x t = eliminatedConsumption d A δK α K x t) ∧
      reducedUtilityObjective D T ρ d U A δK α K =
        discountedUtilityCriterion D T ρ U C K := by
  rw [mem_modelIIUtilityFeasible_iff] at hfeas
  rcases hfeas with ⟨hsol, hε⟩
  rcases (isParabolicNeumannSolution_iff.mp hsol) with
    ⟨hK_cd, hK_cont, hK_deriv, hK_neu, hK_init⟩
  have hC_eq : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T,
      C x t = eliminatedConsumption d A δK α K x t := by
    intro x hx t ht
    have hd := hK_deriv x hx t ht
    dsimp only at hd
    simp only [eliminatedConsumption_apply]
    rw [hd.deriv, ramseyNetProduction_apply]
    ring
  refine ⟨⟨hK_cd, hK_cont, ?_, ?_, hK_neu, hK_init, ?_⟩, hC_eq, ?_⟩
  · intro x hx t ht
    have hd := hK_deriv x hx t ht
    dsimp only at hd
    rwa [hd.deriv]
  · intro x hx t ht
    rw [← hC_eq x hx t ht]
    exact hC_nn x hx t ht
  · simpa [terminalCapitalCriterion_def] using hε
  · simp only [reducedUtilityObjective_def, discountedUtilityCriterion_def]
    refine intervalIntegral.integral_congr_ae ?_
    have hneT : ∀ᵐ t ∂volume, t ≠ T := by
      rw [ae_iff]; simp
    filter_upwards [hneT] with t htT ht_uIoc
    rw [uIoc_of_le hT] at ht_uIoc
    have ht : t ∈ Ioo 0 T := ⟨ht_uIoc.1, lt_of_le_of_ne ht_uIoc.2 htT⟩
    congr 1
    refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
    rw [← hC_eq x hx t ht]

/-- Converse direction of Experiment I control elimination (L482–498): any reduced-feasible
trajectory `K` pairs with $C = C_K$ to yield a nonnegative feasible solution `(C, K)` of the
$\epsilon$-constraint problem `\eqref{eq_system2}` with the same objective value. -/
theorem modelIIUtilityFeasible_of_reducedModelII {D : GaussGreenBundle n} {T ρ : ℝ}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {U : ℝ → ℝ} {A δK α : ℝ}
    {K₀ : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hred : IsReducedModelIIFeasible D T d A δK α K₀ ε K) :
    (eliminatedConsumption d A δK α K, K) ∈
      modelIIUtilityFeasible D T d (ramseyNetProduction A δK α) K₀ ε ∧
      (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T,
        0 ≤ eliminatedConsumption d A δK α K x t) ∧
      discountedUtilityCriterion D T ρ U (eliminatedConsumption d A δK α K) K =
        reducedUtilityObjective D T ρ d U A δK α K := by
  rcases hred with ⟨hK_cd, hK_cont, hK_deriv, hC_nn, hK_neu, hK_init, hε⟩
  refine ⟨mem_modelIIUtilityFeasible_iff.mpr ⟨isParabolicNeumannSolution_iff.mpr
    ⟨hK_cd, hK_cont, ?_, hK_neu, hK_init⟩, hε⟩, hC_nn, rfl⟩
  intro x hx t ht
  convert hK_deriv x hx t ht using 1
  simp only [eliminatedConsumption_apply, ramseyNetProduction_apply]
  ring

/-- Experiment I benchmark time horizon $T = 1$ (L500). -/
def exp1Horizon : ℝ := 1

/-- Experiment I benchmark terminal capital floor $\epsilon = 1.3$ (L508). -/
def exp1Epsilon : ℝ := 1.3

/-- Experiment I benchmark total factor productivity $A = 1$ (L502). -/
def exp1Productivity : ℝ := 1

/-- Experiment I benchmark capital depreciation rate $\delta_K = 0.01$ (L500). -/
def exp1Depreciation : ℝ := 0.01

/-- Experiment I benchmark capital elasticity $\alpha = 1$ (L500). -/
def exp1CapitalShare : ℝ := 1

end ExperimentOneEpsilonControlElimination

section ExperimentTwoSpatialAggregation

variable {n : ℕ}

/-- Spatial aggregate capital $K_M(t) = \int_\Omega K(x, t)\,dx$ (`\label{exp2}`, L535). -/
def spatialTotalCapital (D : GaussGreenBundle n)
    (K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in D.interiorSet, K x t

/-- Definitional equality for `spatialTotalCapital`. -/
theorem spatialTotalCapital_def (D : GaussGreenBundle n)
    (K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) :
    spatialTotalCapital D K t = ∫ x in D.interiorSet, K x t := by
  unfold spatialTotalCapital; rfl

/-- Spatial aggregate consumption $C_M(t) = \int_\Omega C(x, t)\,dx$ (`\label{exp2}`, L531). -/
def spatialTotalConsumption (D : GaussGreenBundle n)
    (C : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in D.interiorSet, C x t

/-- Definitional equality for `spatialTotalConsumption`. -/
theorem spatialTotalConsumption_def (D : GaussGreenBundle n)
    (C : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) :
    spatialTotalConsumption D C t = ∫ x in D.interiorSet, C x t := by
  unfold spatialTotalConsumption; rfl

/-- Average consumption per unit capital $c_M(t) = C_M(t) / K_M(t)$ (`\label{exp2}`, L539). -/
def averageConsumptionRate (D : GaussGreenBundle n)
    (C K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) : ℝ :=
  spatialTotalConsumption D C t / spatialTotalCapital D K t

/-- Definitional equality for `averageConsumptionRate`. -/
theorem averageConsumptionRate_def (D : GaussGreenBundle n)
    (C K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) :
    averageConsumptionRate D C K t =
      spatialTotalConsumption D C t / spatialTotalCapital D K t := by
  unfold averageConsumptionRate; rfl

/-- One-dimensional aggregated discounted utility objective
$J_{1\mathrm{D}}(K_M, c_M) = \int_0^T c_M(t) K_M(t) e^{-\rho t}\,dt$ (`\eqref{eq_system2}`). -/
def aggregatedUtilityObjective (T ρ : ℝ) (K_M c_M : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, c_M t * K_M t * Real.exp (-ρ * t)

/-- Definitional equality for `aggregatedUtilityObjective`. -/
theorem aggregatedUtilityObjective_def (T ρ : ℝ) (K_M c_M : ℝ → ℝ) :
    aggregatedUtilityObjective T ρ K_M c_M =
      ∫ t in (0 : ℝ)..T, c_M t * K_M t * Real.exp (-ρ * t) := by
  unfold aggregatedUtilityObjective; rfl

/-- Feasibility of a piecewise-smooth pair `(K_M, c_M)` in the one-dimensional spatially aggregated
ODE control problem (`\eqref{eq_system2}`, L566–574): $K_M$ is continuous on $[0, T]$, satisfies
$\dot{K}_M(t) = (A - \delta_K) K_M(t) - c_M(t) K_M(t)$ outside a finite switching set $S$,
$c_M(t) \in [0, 1]$, $K_M(T) \ge \epsilon$, and $K_M(0) = K_{M,0}$. -/
def IsAggregatedODEFeasible (T A δK K_M0 ε : ℝ) (K_M c_M : ℝ → ℝ) : Prop :=
  ContinuousOn K_M (Icc 0 T) ∧
  (∃ S : Set ℝ, S.Finite ∧
    ∀ t ∈ Ioo 0 T \ S, HasDerivAt K_M ((A - δK) * K_M t - c_M t * K_M t) t) ∧
  (∀ t ∈ Ioo 0 T, 0 ≤ c_M t ∧ c_M t ≤ 1) ∧
  ε ≤ K_M T ∧
  K_M 0 = K_M0

/-- Exact spatial-to-1D ODE reduction theorem (`\label{exp2}`, L541–574): for linear utility
$U(C) = C$ and AK production $\alpha = 1$, integrating the parabolic Neumann PDE over $\Omega$
eliminates the diffusion term via Gauss–Green (`integral_spatialDiffusion_eq_zero`) and maps any
spatial solution `(C, K)` with $0 \le C \le K$ and $K_M(t) > 0$ to a feasible trajectory
`(K_M, c_M)` of the 1D aggregate control model `\eqref{eq_system2}` with identical objective
value. -/
theorem spatialSolution_to_aggregatedODE {D : GaussGreenBundle n}
    (hΩ : MeasurableSet D.interiorSet) (hD : IsGaussGreenBoundaryDomain D.interiorSet D)
    {T ρ A δK ε : ℝ} (hT : 0 ≤ T)
    {d : EuclideanSpace ℝ (Fin n) → ℝ} (hd : ContDiff ℝ 1 d)
    {C K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {K₀_init : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfeas : (C, K) ∈ modelIIUtilityFeasible D T d (ramseyNetProduction A δK 1) K₀_init ε)
    (hKM_cont : ContinuousOn (spatialTotalCapital D K) (Icc 0 T))
    (hKM_pos : ∀ t ∈ Ioo 0 T, 0 < spatialTotalCapital D K t)
    (hC_bounds : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, 0 ≤ C x t ∧ C x t ≤ K x t)
    (hK_int : ∀ t ∈ Ioo 0 T, IntegrableOn (fun x ↦ K x t) D.interiorSet)
    (hC_int : ∀ t ∈ Ioo 0 T, IntegrableOn (fun x ↦ C x t) D.interiorSet)
    (hdiff_meas : ∀ t ∈ Ioo 0 T,
      AEStronglyMeasurable
        (fun x ↦ spatialDiffusion d K x t + ramseyNetProduction A δK 1 (K x t) (C x t))
        (volume.restrict D.interiorSet))
    (bound : EuclideanSpace ℝ (Fin n) → ℝ)
    (hbound_int : IntegrableOn bound D.interiorSet)
    (hbound : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T,
      ‖spatialDiffusion d K x t + ramseyNetProduction A δK 1 (K x t) (C x t)‖ ≤ bound x) :
    IsAggregatedODEFeasible T A δK (∫ x in D.interiorSet, K₀_init x) ε
      (spatialTotalCapital D K) (averageConsumptionRate D C K) ∧
      aggregatedUtilityObjective T ρ (spatialTotalCapital D K) (averageConsumptionRate D C K) =
        discountedUtilityCriterion D T ρ id C K := by
  rw [mem_modelIIUtilityFeasible_iff] at hfeas
  rcases hfeas with ⟨hsol, hε⟩
  rcases (isParabolicNeumannSolution_iff.mp hsol) with
    ⟨hK_cd, _hK_cont, hK_deriv, hK_neu, hK_init⟩
  refine ⟨⟨hKM_cont, ⟨∅, Set.finite_empty, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht_diff
    have ht : t ∈ Ioo 0 T := ht_diff.1
    have hs : Ioo 0 T ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    have hF_meas : ∀ᶠ s in 𝓝 t,
        AEStronglyMeasurable (fun x ↦ K x s) (volume.restrict D.interiorSet) :=
      Filter.Eventually.mono hs fun s hs' ↦ (hK_int s hs').aestronglyMeasurable
    have h_ae_bound : ∀ᵐ x ∂(volume.restrict D.interiorSet), ∀ s ∈ Ioo 0 T,
        ‖spatialDiffusion d K x s + ramseyNetProduction A δK 1 (K x s) (C x s)‖ ≤ bound x := by
      rw [ae_restrict_iff' hΩ]
      exact Filter.Eventually.of_forall fun x hx s hs' ↦ hbound x hx s hs'
    have h_ae_diff : ∀ᵐ x ∂(volume.restrict D.interiorSet), ∀ s ∈ Ioo 0 T,
        HasDerivAt (fun r ↦ K x r)
          (spatialDiffusion d K x s + ramseyNetProduction A δK 1 (K x s) (C x s)) s := by
      rw [ae_restrict_iff' hΩ]
      exact Filter.Eventually.of_forall fun x hx s hs' ↦ hK_deriv x hx s hs'
    have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas (hK_int t ht)
      (hdiff_meas t ht) h_ae_bound hbound_int h_ae_diff).2
    have hdiff_int : IntegrableOn (fun x ↦ spatialDiffusion d K x t) D.interiorSet := by
      have hD' := hD
      rw [isGaussGreenBoundaryDomain_iff] at hD'
      obtain ⟨_, _, _, _, _, _, _, hgg⟩ := hD'
      obtain ⟨hint, _, _⟩ := hgg (spatialDiffusionFlux d K t)
        (contDiff_spatialDiffusionFlux hd (hK_cd t ht))
      simpa only [spatialDiffusion_apply] using hint
    have hprod_int : IntegrableOn (fun x ↦ ramseyNetProduction A δK 1 (K x t) (C x t))
        D.interiorSet := by
      have hfun : (fun x ↦ ramseyNetProduction A δK 1 (K x t) (C x t)) =
          (fun x ↦ (A - δK) * K x t - C x t) := funext fun x ↦ by
        simp only [ramseyNetProduction_apply, Real.rpow_one]
        ring
      rw [hfun]
      exact ((hK_int t ht).const_mul (A - δK)).sub (hC_int t ht)
    have hint_eq :
        (∫ x in D.interiorSet,
            spatialDiffusion d K x t + ramseyNetProduction A δK 1 (K x t) (C x t)) =
          (A - δK) * spatialTotalCapital D K t -
            averageConsumptionRate D C K t * spatialTotalCapital D K t := by
      rw [integral_add hdiff_int hprod_int,
        integral_spatialDiffusion_eq_zero hD hd (hK_cd t ht) (hK_neu t ht), zero_add]
      have hcongr : EqOn (fun x ↦ ramseyNetProduction A δK 1 (K x t) (C x t))
          (fun x ↦ (A - δK) * K x t - C x t) D.interiorSet := by
        intro x _
        simp only [ramseyNetProduction_apply, Real.rpow_one]
        ring
      rw [setIntegral_congr_fun hΩ hcongr,
        integral_sub ((hK_int t ht).const_mul (A - δK)) (hC_int t ht),
        integral_const_mul, averageConsumptionRate_def,
        div_mul_cancel₀ _ (hKM_pos t ht).ne', spatialTotalCapital_def,
        spatialTotalConsumption_def]
    rw [hint_eq] at hdom
    exact hdom
  · intro t ht
    have hKMt := hKM_pos t ht
    refine ⟨div_nonneg ?_ hKMt.le, (div_le_one hKMt).mpr ?_⟩
    · exact setIntegral_nonneg hΩ fun x hx ↦ (hC_bounds x hx t ht).1
    · exact setIntegral_mono_on (hC_int t ht) (hK_int t ht) hΩ fun x hx ↦
        (hC_bounds x hx t ht).2
  · simpa [spatialTotalCapital_def, terminalCapitalCriterion_def] using hε
  · simp only [spatialTotalCapital_def]
    exact setIntegral_congr_fun hΩ fun x hx ↦ hK_init x hx
  · simp only [aggregatedUtilityObjective_def, discountedUtilityCriterion_def]
    refine intervalIntegral.integral_congr_ae ?_
    have hneT : ∀ᵐ t ∂volume, t ≠ T := by
      rw [ae_iff]; simp
    filter_upwards [hneT] with t htT ht_uIoc
    rw [uIoc_of_le hT] at ht_uIoc
    have ht : t ∈ Ioo 0 T := ⟨ht_uIoc.1, lt_of_le_of_ne ht_uIoc.2 htT⟩
    simp only [averageConsumptionRate_def, div_mul_cancel₀ _ (hKM_pos t ht).ne',
      spatialTotalConsumption_def, id_eq]

/-- Spatially homogeneous lifting converse for Experiment II (`\label{exp2}`): on a Gauss–Green
domain `D` of positive volume, any differentiable feasible trajectory `(K_M, c_M)` of the 1D
aggregate ODE `\eqref{eq_system2}` lifts to a spatially uniform parabolic Neumann solution
$K(x, t) = K_M(t) / \mathrm{vol}(\Omega)$, $C(x, t) = c_M(t) K(x, t)$ with identical
discounted utility and terminal capital. -/
theorem aggregatedODE_to_spatialSolution {D : GaussGreenBundle n}
    (hvol_pos : 0 < volume.real D.interiorSet)
    {T ρ A δK K_M0 ε : ℝ} {K_M c_M : ℝ → ℝ}
    (hagg : IsAggregatedODEFeasible T A δK K_M0 ε K_M c_M)
    (hKM_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt K_M ((A - δK) * K_M t - c_M t * K_M t) t) :
    let V : ℝ := volume.real D.interiorSet
    let K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun _ t ↦ K_M t / V
    let C : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun _ t ↦ c_M t * (K_M t / V)
    let K₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ K_M0 / V
    (C, K) ∈ modelIIUtilityFeasible D T (fun _ ↦ 1) (ramseyNetProduction A δK 1) K₀ ε ∧
      discountedUtilityCriterion D T ρ id C K = aggregatedUtilityObjective T ρ K_M c_M := by
  intro V K C K₀
  rcases hagg with ⟨hKM_cont, _hKM_pw, _hc_bounds, hε, hKM0⟩
  have hV_ne : V ≠ 0 := hvol_pos.ne'
  have hdiff_zero : ∀ t x,
      spatialDiffusion (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) K x t = 0 := by
    intro t x
    have hgrad : ∀ y, spatialGradient K y t = 0 := by
      intro y
      simp only [spatialGradient_def, K]
      rw [fderiv_const_apply]
      simp
    have hflux : spatialDiffusionFlux (fun _ ↦ 1) K t = 0 := by
      ext y
      simp [spatialDiffusionFlux_apply, hgrad y]
    simp [spatialDiffusion_apply, fderivDivergence_apply, hflux]
  refine ⟨mem_modelIIUtilityFeasible_iff.mpr
    ⟨isParabolicNeumannSolution_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro t _
    exact contDiff_const
  · intro x _
    exact hKM_cont.div_const V
  · intro x _ t ht
    have hd := (hKM_deriv t ht).div_const V
    convert hd using 1
    rw [hdiff_zero t x, zero_add]
    simp only [ramseyNetProduction_apply, Real.rpow_one, K, C]
    field_simp [hV_ne]
  · intro t _ x _
    have hgrad : spatialGradient K x t = 0 := by
      simp only [spatialGradient_def, K]
      rw [fderiv_const_apply]
      simp
    simp [spatialDiffusionFlux_apply, hgrad]
  · intro x _
    simp [K, K₀, hKM0]
  · simp only [terminalCapitalCriterion_def, K, setIntegral_const, smul_eq_mul,
      Measure.real, V]
    have hmul : (volume D.interiorSet).toReal * (K_M T / (volume D.interiorSet).toReal) = K_M T :=
      mul_div_cancel₀ _ hV_ne
    linarith
  · simp only [discountedUtilityCriterion_def, aggregatedUtilityObjective_def, C, id_eq]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [setIntegral_const, smul_eq_mul, Measure.real, V]
    congr 1
    rw [mul_left_comm]
    congr 2
    exact mul_div_cancel₀ _ hV_ne

/-- Integration-by-parts objective identity for Experiment II (`\label{exp2}`): along any
piecewise-differentiable solution of $\dot{K}_M(t) = (A - \delta_K - c_M(t)) K_M(t)$ on $[0, T]$,
$\int_0^T c_M(t) K_M(t) e^{-\rho t}\,dt = K_M(0) - e^{-\rho T} K_M(T) +
(A - \delta_K - \rho)\int_0^T K_M(t) e^{-\rho t}\,dt$. -/
theorem aggregatedUtilityObjective_eq_sub_add_integral {T ρ A δK : ℝ} (hT : 0 ≤ T)
    {K_M c_M : ℝ → ℝ} {S : Set ℝ} (hS : S.Finite)
    (hKM_cont : ContinuousOn K_M (Icc 0 T))
    (hKM_deriv : ∀ t ∈ Ioo 0 T \ S, HasDerivAt K_M ((A - δK) * K_M t - c_M t * K_M t) t)
    (hint_obj : IntervalIntegrable (fun t ↦ c_M t * K_M t * Real.exp (-ρ * t)) volume 0 T)
    (hint_K : IntervalIntegrable (fun t ↦ K_M t * Real.exp (-ρ * t)) volume 0 T) :
    aggregatedUtilityObjective T ρ K_M c_M =
      K_M 0 - Real.exp (-ρ * T) * K_M T +
        (A - δK - ρ) * ∫ t in (0 : ℝ)..T, K_M t * Real.exp (-ρ * t) := by
  let Φ : ℝ → ℝ := fun t ↦ K_M t * Real.exp (-ρ * t)
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) :=
    hKM_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hΦ_deriv : ∀ t ∈ Ioo 0 T \ (hS.toFinset : Set ℝ),
      HasDerivAt Φ ((A - δK - ρ) * (K_M t * Real.exp (-ρ * t)) -
        c_M t * K_M t * Real.exp (-ρ * t)) t := by
    intro t ht
    have ht' : t ∈ Ioo 0 T \ S := ⟨ht.1, by simpa using ht.2⟩
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-ρ * s))
        (Real.exp (-ρ * t) * (-ρ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-ρ)).exp
    have hd := (hKM_deriv t ht').mul hexp
    convert hd using 1
    ring
  have hint_rhs : IntervalIntegrable
      (fun t ↦ (A - δK - ρ) * (K_M t * Real.exp (-ρ * t)) -
        c_M t * K_M t * Real.exp (-ρ * t)) volume 0 T :=
    (hint_K.const_mul (A - δK - ρ)).sub hint_obj
  have hftc := integral_eq_sub_of_hasDerivAt_of_finset hS.toFinset hT hΦ_cont hΦ_deriv hint_rhs
  rw [intervalIntegral.integral_sub (hint_K.const_mul (A - δK - ρ)) hint_obj,
    intervalIntegral.integral_const_mul] at hftc
  simp only [Φ, mul_zero, Real.exp_zero, mul_one] at hftc
  rw [aggregatedUtilityObjective_def]
  linarith

/-- Optimal bang-bang switching time $t^* = \ln(K_{M,0} e^{(A - \delta_K)T} / \epsilon)$
for an impatient planner ($A - \delta_K \le \rho$) in Experiment II (`\label{exp2}`). -/
def bangBangImpatientSwitchTime (T A δK K_M0 ε : ℝ) : ℝ :=
  Real.log (K_M0 * Real.exp ((A - δK) * T) / ε)

/-- Closed-form bang-bang consumption rate $c_M^*(t) = \mathbf{1}_{[0, t^*)}(t)$
(`c_M^*(t) = 1` for $t < t^*$, `0` for $t \ge t^*$) in Experiment II (`\label{exp2}`, L576). -/
def bangBangImpatientControl (tStar t : ℝ) : ℝ :=
  if t < tStar then 1 else 0

/-- Closed-form bang-bang capital trajectory $K_M^*(t)$ corresponding to
`bangBangImpatientControl`: $K_{M,0} e^{(A - \delta_K - 1)t}$ for $t \le t^*$ and
$\epsilon e^{-(A - \delta_K)(T - t)}$ for $t > t^*$ (`\label{exp2}`, L576). -/
def bangBangImpatientCapital (T A δK K_M0 ε t : ℝ) : ℝ :=
  if t ≤ bangBangImpatientSwitchTime T A δK K_M0 ε then
    K_M0 * Real.exp ((A - δK - 1) * t)
  else
    ε * Real.exp (-(A - δK) * (T - t))

/-- Continuity of `bangBangImpatientCapital` at the switching time $t^*$. -/
theorem bangBangImpatientCapital_switch_eq {T A δK K_M0 ε : ℝ}
    (hKM0 : 0 < K_M0) (hε : 0 < ε) :
    let tStar := bangBangImpatientSwitchTime T A δK K_M0 ε
    K_M0 * Real.exp ((A - δK - 1) * tStar) = ε * Real.exp (-(A - δK) * (T - tStar)) := by
  intro tStar
  have hpos : 0 < K_M0 * Real.exp ((A - δK) * T) / ε :=
    div_pos (mul_pos hKM0 (Real.exp_pos _)) hε
  have hexp_tStar : Real.exp tStar = K_M0 * Real.exp ((A - δK) * T) / ε :=
    Real.exp_log hpos
  have hsplit1 : Real.exp ((A - δK - 1) * tStar) =
      Real.exp ((A - δK) * tStar) * (Real.exp tStar)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1; ring
  have hsplit2 : Real.exp (-(A - δK) * (T - tStar)) =
      Real.exp ((A - δK) * tStar) * (Real.exp ((A - δK) * T))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1; ring
  rw [hsplit1, hsplit2, hexp_tStar]
  field_simp [hε.ne', (Real.exp_pos ((A - δK) * T)).ne']

/-- Feasibility of the closed-form bang-bang trajectory `(K_M^*, c_M^*)` in Experiment II
(`\label{exp2}`, L576) whenever $\epsilon$ lies in the reachable terminal capital interval
$[K_{M,0} e^{(A - \delta_K - 1)T}, K_{M,0} e^{(A - \delta_K)T}]$. -/
theorem bangBangImpatient_feasible {T A δK K_M0 ε : ℝ}
    (hKM0 : 0 < K_M0) (hε : 0 < ε)
    (hreach_lo : K_M0 * Real.exp ((A - δK - 1) * T) ≤ ε)
    (hreach_hi : ε ≤ K_M0 * Real.exp ((A - δK) * T)) :
    let tStar := bangBangImpatientSwitchTime T A δK K_M0 ε
    IsAggregatedODEFeasible T A δK K_M0 ε
      (bangBangImpatientCapital T A δK K_M0 ε) (bangBangImpatientControl tStar) := by
  intro tStar
  have hratio_ge1 : 1 ≤ K_M0 * Real.exp ((A - δK) * T) / ε :=
    (one_le_div hε).mpr hreach_hi
  have htStar_nonneg : 0 ≤ tStar := Real.log_nonneg hratio_ge1
  have hratio_le_expT : K_M0 * Real.exp ((A - δK) * T) / ε ≤ Real.exp T := by
    rw [div_le_iff₀ hε]
    have h1 : K_M0 * Real.exp ((A - δK) * T) =
        K_M0 * Real.exp ((A - δK - 1) * T) * Real.exp T := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [h1, mul_comm (Real.exp T) ε]
    exact mul_le_mul_of_nonneg_right hreach_lo (Real.exp_pos T).le
  have htStar_le_T : tStar ≤ T := (Real.log_le_iff_le_exp
    (div_pos (mul_pos hKM0 (Real.exp_pos _)) hε)).mpr hratio_le_expT
  have hswitch := bangBangImpatientCapital_switch_eq (T := T) (A := A) (δK := δK) hKM0 hε
  let f₁ : ℝ → ℝ := fun t ↦ K_M0 * Real.exp ((A - δK - 1) * t)
  let f₂ : ℝ → ℝ := fun t ↦ ε * Real.exp (-(A - δK) * (T - t))
  have hf₁_cont : Continuous f₁ :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hf₂_cont : Continuous f₂ :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id)))
  have hKM_eq_piecewise : bangBangImpatientCapital T A δK K_M0 ε =
      Set.piecewise (Iic tStar) f₁ f₂ := by
    ext t; rfl
  refine ⟨?_, ⟨{tStar}, Set.finite_singleton tStar, ?_⟩, ?_, ?_, ?_⟩
  · rw [hKM_eq_piecewise]
    refine (Continuous.piecewise ?_ hf₁_cont hf₂_cont).continuousOn
    intro t ht
    rw [frontier_Iic, mem_singleton_iff] at ht
    subst ht
    exact hswitch
  · intro t ht
    rcases lt_trichotomy t tStar with hlt | rfl | hgt
    · have hev : bangBangImpatientCapital T A δK K_M0 ε =ᶠ[𝓝 t] f₁ := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        dsimp only [bangBangImpatientCapital, f₁]
        split_ifs with hle
        · rfl
        · exact absurd hs.le hle
      have hd₁ : HasDerivAt f₁ ((A - δK) * f₁ t - 1 * f₁ t) t := by
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp ((A - δK - 1) * s))
            (Real.exp ((A - δK - 1) * t) * (A - δK - 1)) t := by
          simpa using ((hasDerivAt_id t).const_mul (A - δK - 1)).exp
        convert hexp.const_mul K_M0 using 1
        simp only [f₁]; ring
      have hc : bangBangImpatientControl tStar t = 1 := by
        dsimp only [bangBangImpatientControl]
        split_ifs with hlt'
        · rfl
        · exact absurd hlt hlt'
      have hK : bangBangImpatientCapital T A δK K_M0 ε t = f₁ t := by
        dsimp only [bangBangImpatientCapital, f₁]
        split_ifs with hle'
        · rfl
        · exact absurd hlt.le hle'
      rw [hc, hK]
      exact hd₁.congr_of_eventuallyEq hev
    · exact absurd rfl ht.2
    · have hev : bangBangImpatientCapital T A δK K_M0 ε =ᶠ[𝓝 t] f₂ := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        dsimp only [bangBangImpatientCapital, f₂]
        split_ifs with hle
        · exact absurd hle (not_le.mpr hs)
        · rfl
      have hd₂ : HasDerivAt f₂ ((A - δK) * f₂ t - 0 * f₂ t) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub T
        have harg : HasDerivAt (fun s : ℝ ↦ -(A - δK) * (T - s)) (A - δK) t := by
          convert h1.const_mul (-(A - δK)) using 1
          ring
        convert (harg.exp).const_mul ε using 1
        simp only [f₂]; ring
      have hc : bangBangImpatientControl tStar t = 0 := by
        dsimp only [bangBangImpatientControl]
        split_ifs with hlt'
        · exact absurd hlt' (not_lt.mpr hgt.le)
        · rfl
      have hK : bangBangImpatientCapital T A δK K_M0 ε t = f₂ t := by
        dsimp only [bangBangImpatientCapital, f₂]
        split_ifs with hle'
        · exact absurd hle' (not_le.mpr hgt)
        · rfl
      rw [hc, hK]
      exact hd₂.congr_of_eventuallyEq hev
  · intro t _
    dsimp only [bangBangImpatientControl]
    split_ifs <;> norm_num
  · dsimp only [bangBangImpatientCapital]
    split_ifs with hT_le
    · have hTeq : T = tStar := le_antisymm hT_le htStar_le_T
      have hTT : T - tStar = 0 := sub_eq_zero.mpr hTeq
      calc
        ε ≤ ε * Real.exp (-(A - δK) * (T - tStar)) := by rw [hTT]; simp
        _ = K_M0 * Real.exp ((A - δK - 1) * tStar) := hswitch.symm
        _ = K_M0 * Real.exp ((A - δK - 1) * T) := by rw [← hTeq]
    · simp
  · dsimp only [bangBangImpatientCapital]
    split_ifs with h0_le
    · simp
    · exact absurd htStar_nonneg h0_le

/-- Global optimality of the closed-form bang-bang control `(K_M^*, c_M^*)` in Experiment II
(`\label{exp2}`, L576) for an impatient planner ($A - \delta_K \le \rho$): among all positive
feasible trajectories `(K_M, c_M)` of `\eqref{eq_system2}`, `bangBangImpatientControl` maximizes
`aggregatedUtilityObjective`. -/
theorem bangBangImpatient_optimal {T ρ A δK K_M0 ε : ℝ}
    (hT : 0 < T) (hKM0 : 0 < K_M0) (hε : 0 < ε) (himp : A - δK ≤ ρ)
    (hreach_lo : K_M0 * Real.exp ((A - δK - 1) * T) ≤ ε)
    (hreach_hi : ε ≤ K_M0 * Real.exp ((A - δK) * T))
    {K_M c_M : ℝ → ℝ}
    (hfeas : IsAggregatedODEFeasible T A δK K_M0 ε K_M c_M)
    (hKM_pos : ∀ t ∈ Icc 0 T, 0 < K_M t)
    (hint_obj : IntervalIntegrable (fun t ↦ c_M t * K_M t * Real.exp (-ρ * t)) volume 0 T)
    (hint_K : IntervalIntegrable (fun t ↦ K_M t * Real.exp (-ρ * t)) volume 0 T)
    (hint_obj_star : IntervalIntegrable
      (fun t ↦ bangBangImpatientControl (bangBangImpatientSwitchTime T A δK K_M0 ε) t *
        bangBangImpatientCapital T A δK K_M0 ε t * Real.exp (-ρ * t)) volume 0 T) :
    let tStar := bangBangImpatientSwitchTime T A δK K_M0 ε
    aggregatedUtilityObjective T ρ K_M c_M ≤
      aggregatedUtilityObjective T ρ (bangBangImpatientCapital T A δK K_M0 ε)
        (bangBangImpatientControl tStar) := by
  intro tStar
  have hfeas_star := bangBangImpatient_feasible hKM0 hε hreach_lo hreach_hi
  rcases hfeas with ⟨hKM_cont, ⟨S, hS_fin, hKM_deriv⟩, hc_bounds, hKMT_ge, hKM0_eq⟩
  rcases hfeas_star with
    ⟨hKMs_cont, ⟨S_star, hSs_fin, hKMs_deriv⟩, _hcs_bounds, _hKMsT_ge, hKMs0_eq⟩
  have hint_Ks : IntervalIntegrable
      (fun t ↦ bangBangImpatientCapital T A δK K_M0 ε t * Real.exp (-ρ * t)) volume 0 T :=
    (hKMs_cont.mul
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc hT.le
  have hfwd : ∀ t ∈ Icc 0 T, K_M0 * Real.exp ((A - δK - 1) * t) ≤ K_M t := by
    intro t ht
    let ψ : ℝ → ℝ := fun s ↦ K_M s * Real.exp (-(A - δK - 1) * s)
    have hψ_cont : ContinuousOn ψ (Icc 0 t) :=
      (hKM_cont.mono (Icc_subset_Icc_right ht.2)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hψ_deriv : ∀ s ∈ Ioo 0 t \ (hS_fin.toFinset : Set ℝ),
        HasDerivAt ψ ((1 - c_M s) * K_M s * Real.exp (-(A - δK - 1) * s)) s := by
      intro s hs
      have hs' : s ∈ Ioo 0 T \ S := ⟨⟨hs.1.1, lt_of_lt_of_le hs.1.2 ht.2⟩, by simpa using hs.2⟩
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-(A - δK - 1) * r))
          (Real.exp (-(A - δK - 1) * s) * (-(A - δK - 1))) s := by
        simpa using ((hasDerivAt_id s).const_mul (-(A - δK - 1))).exp
      convert (hKM_deriv s hs').mul hexp using 1
      ring
    have hmono : MonotoneOn ψ (Icc 0 t) :=
      monotoneOn_of_deriv_nonneg_of_finset hS_fin.toFinset ht.1 hψ_cont
        (fun s hs ↦ by
          have hd := hψ_deriv s hs
          rwa [hd.deriv])
        (fun s hs ↦ by
          have hsT : s ∈ Ioo 0 T := ⟨hs.1.1, lt_of_lt_of_le hs.1.2 ht.2⟩
          rw [(hψ_deriv s hs).deriv]
          exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hc_bounds s hsT).2)
            (hKM_pos s (Ioo_subset_Icc_self hsT)).le) (Real.exp_pos _).le)
    have h0t := hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    simp only [ψ, mul_zero, Real.exp_zero, mul_one, hKM0_eq] at h0t
    have hmul := mul_le_mul_of_nonneg_right h0t (Real.exp_pos ((A - δK - 1) * t)).le
    have hzero : -(A - δK - 1) * t + (A - δK - 1) * t = 0 := by ring
    rw [mul_assoc, ← Real.exp_add, hzero, Real.exp_zero, mul_one] at hmul
    exact hmul
  have hbwd : ∀ t ∈ Icc 0 T, ε * Real.exp (-(A - δK) * (T - t)) ≤ K_M t := by
    intro t ht
    let χ : ℝ → ℝ := fun s ↦ K_M s * Real.exp (-(A - δK) * s)
    have hχ_cont : ContinuousOn χ (Icc t T) :=
      (hKM_cont.mono (Icc_subset_Icc_left ht.1)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hχ_deriv : ∀ s ∈ Ioo t T \ (hS_fin.toFinset : Set ℝ),
        HasDerivAt χ (-c_M s * K_M s * Real.exp (-(A - δK) * s)) s := by
      intro s hs
      have hs' : s ∈ Ioo 0 T \ S := ⟨⟨lt_of_le_of_lt ht.1 hs.1.1, hs.1.2⟩, by simpa using hs.2⟩
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-(A - δK) * r))
          (Real.exp (-(A - δK) * s) * (-(A - δK))) s := by
        simpa using ((hasDerivAt_id s).const_mul (-(A - δK))).exp
      convert (hKM_deriv s hs').mul hexp using 1
      ring
    have hanti : AntitoneOn χ (Icc t T) :=
      antitoneOn_of_deriv_nonpos_of_finset hS_fin.toFinset ht.2 hχ_cont
        (fun s hs ↦ by
          have hd := hχ_deriv s hs
          rwa [hd.deriv])
        (fun s hs ↦ by
          have hsT : s ∈ Ioo 0 T := ⟨lt_of_le_of_lt ht.1 hs.1.1, hs.1.2⟩
          rw [(hχ_deriv s hs).deriv]
          have hnonneg : 0 ≤ c_M s * K_M s * Real.exp (-(A - δK) * s) :=
            mul_nonneg (mul_nonneg (hc_bounds s hsT).1
              (hKM_pos s (Ioo_subset_Icc_self hsT)).le) (Real.exp_pos _).le
          linarith)
    have htT := hanti ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2
    simp only [χ] at htT
    have hmul := mul_le_mul_of_nonneg_right htT (Real.exp_pos ((A - δK) * t)).le
    have hzero : -(A - δK) * t + (A - δK) * t = 0 := by ring
    rw [mul_assoc (K_M t), ← Real.exp_add, hzero, Real.exp_zero, mul_one] at hmul
    calc
      ε * Real.exp (-(A - δK) * (T - t)) ≤ K_M T * Real.exp (-(A - δK) * (T - t)) :=
        mul_le_mul_of_nonneg_right hKMT_ge (Real.exp_pos _).le
      _ = K_M T * Real.exp (-(A - δK) * T) * Real.exp ((A - δK) * t) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring
      _ ≤ K_M t := hmul
  have hK_ge_star : ∀ t ∈ Icc 0 T,
      bangBangImpatientCapital T A δK K_M0 ε t ≤ K_M t := by
    intro t ht
    dsimp only [bangBangImpatientCapital]
    split_ifs
    · exact hfwd t ht
    · exact hbwd t ht
  have hKMsT_eq : bangBangImpatientCapital T A δK K_M0 ε T = ε := by
    have hswitch := bangBangImpatientCapital_switch_eq (T := T) (A := A) (δK := δK) hKM0 hε
    dsimp only [bangBangImpatientCapital]
    split_ifs with hT_le
    · have hratio_le_expT : K_M0 * Real.exp ((A - δK) * T) / ε ≤ Real.exp T := by
        rw [div_le_iff₀ hε]
        have h1 : K_M0 * Real.exp ((A - δK) * T) =
            K_M0 * Real.exp ((A - δK - 1) * T) * Real.exp T := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [h1, mul_comm (Real.exp T) ε]
        exact mul_le_mul_of_nonneg_right hreach_lo (Real.exp_pos T).le
      have htStar_le_T : tStar ≤ T := (Real.log_le_iff_le_exp
        (div_pos (mul_pos hKM0 (Real.exp_pos _)) hε)).mpr hratio_le_expT
      have hTeq : T = tStar := le_antisymm hT_le htStar_le_T
      have hTT : T - tStar = 0 := sub_eq_zero.mpr hTeq
      calc
        K_M0 * Real.exp ((A - δK - 1) * T) = K_M0 * Real.exp ((A - δK - 1) * tStar) := by
          rw [← hTeq]
        _ = ε * Real.exp (-(A - δK) * (T - tStar)) := hswitch
        _ = ε := by rw [hTT]; simp
    · simp
  have hibp := aggregatedUtilityObjective_eq_sub_add_integral hT.le hS_fin hKM_cont
    hKM_deriv hint_obj hint_K
  have hibp_s := aggregatedUtilityObjective_eq_sub_add_integral hT.le hSs_fin hKMs_cont
    hKMs_deriv hint_obj_star hint_Ks
  rw [hibp, hibp_s, hKM0_eq, hKMs0_eq, hKMsT_eq]
  have hint_le :
      (∫ t in (0 : ℝ)..T, bangBangImpatientCapital T A δK K_M0 ε t * Real.exp (-ρ * t)) ≤
        ∫ t in (0 : ℝ)..T, K_M t * Real.exp (-ρ * t) :=
    intervalIntegral.integral_mono_on hT.le hint_Ks hint_K fun t ht ↦
      mul_le_mul_of_nonneg_right (hK_ge_star t ht) (Real.exp_pos _).le
  have hterm1 : Real.exp (-ρ * T) * ε ≤ Real.exp (-ρ * T) * K_M T :=
    mul_le_mul_of_nonneg_left hKMT_ge (Real.exp_pos _).le
  have hterm2 :
      (A - δK - ρ) * ∫ t in (0 : ℝ)..T, K_M t * Real.exp (-ρ * t) ≤
        (A - δK - ρ) *
          ∫ t in (0 : ℝ)..T, bangBangImpatientCapital T A δK K_M0 ε t * Real.exp (-ρ * t) :=
    mul_le_mul_of_nonpos_left hint_le (sub_nonpos.mpr himp)
  linarith

end ExperimentTwoSpatialAggregation

section ExperimentThreeGoalProgramming

variable {n : ℕ}

/-- Continuous-time one-dimensional aggregated goal programming feasibility (`\eqref{eq_system3}`,
L601–615) for linear utility $U(C) = C$, $\alpha = 1$, and unit deviation weights:
$K_M(T) - \delta_1^+ + \delta_1^- = g_1$,
$\int_0^T C_M(t) e^{-\rho t}\,dt - \delta_2^+ + \delta_2^- = g_2$,
$\dot{K}_M(t) = (A - \delta_K) K_M(t) - C_M(t)$, and $K_M(0) = K_{M,0}$. -/
def IsAggregatedContinuousGPFeasible (T A δK ρ K_M0 g₁ g₂ : ℝ)
    (K_M C_M : ℝ → ℝ) (d1p d1m d2p d2m : ℝ) : Prop :=
  0 ≤ d1p ∧ 0 ≤ d1m ∧ 0 ≤ d2p ∧ 0 ≤ d2m ∧
  ContinuousOn K_M (Icc 0 T) ∧
  (∀ t ∈ Ioo 0 T, HasDerivAt K_M ((A - δK) * K_M t - C_M t) t) ∧
  K_M 0 = K_M0 ∧
  K_M T - d1p + d1m = g₁ ∧
  (∫ t in (0 : ℝ)..T, C_M t * Real.exp (-ρ * t)) - d2p + d2m = g₂

/-- Spatial-to-1D continuous goal programming reduction (`\eqref{eq_system3}`, L582–615):
integrating the spatial PDE over $\Omega$ eliminates the Neumann diffusion term and maps any
spatial GP feasible tuple `(C, K, δ)` to a 1D aggregate GP feasible tuple
`(K_M, C_M, δ.pos 0, δ.neg 0, δ.pos 1, δ.neg 1)` with identical goal objective. -/
theorem spatialGP_to_aggregatedGP {D : GaussGreenBundle n}
    (hΩ : MeasurableSet D.interiorSet) (hD : IsGaussGreenBoundaryDomain D.interiorSet D)
    {T ρ A δK g₁ g₂ : ℝ}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} (hd : ContDiff ℝ 1 d)
    {K₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {C K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {δ : GoalProgramSlack (Fin 2)}
    (hgp : isModelIIIGoalFeasible D T ρ d id (ramseyNetProduction A δK 1) K₀ g₁ g₂ C K δ)
    (hKM_cont : ContinuousOn (spatialTotalCapital D K) (Icc 0 T))
    (hK_int : ∀ t ∈ Ioo 0 T, IntegrableOn (fun x ↦ K x t) D.interiorSet)
    (hC_int : ∀ t ∈ Ioo 0 T, IntegrableOn (fun x ↦ C x t) D.interiorSet)
    (hdiff_meas : ∀ t ∈ Ioo 0 T,
      AEStronglyMeasurable
        (fun x ↦ spatialDiffusion d K x t + ramseyNetProduction A δK 1 (K x t) (C x t))
        (volume.restrict D.interiorSet))
    (bound : EuclideanSpace ℝ (Fin n) → ℝ)
    (hbound_int : IntegrableOn bound D.interiorSet)
    (hbound : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T,
      ‖spatialDiffusion d K x t + ramseyNetProduction A δK 1 (K x t) (C x t)‖ ≤ bound x) :
    IsAggregatedContinuousGPFeasible T A δK ρ (∫ x in D.interiorSet, K₀ x) g₁ g₂
      (spatialTotalCapital D K) (spatialTotalConsumption D C)
      (δ.pos 0) (δ.neg 0) (δ.pos 1) (δ.neg 1) ∧
      δ.pos 0 + δ.neg 0 + δ.pos 1 + δ.neg 1 =
        modelIIIGoalObjective (fun _ ↦ 1) (fun _ ↦ 1) δ := by
  rw [isModelIIIGoalFeasible_def, isGoalProgramFeasible_def] at hgp
  rcases hgp with ⟨hsol, hpos, hneg, hg⟩
  rw [mem_parabolicFeasibleSet_iff] at hsol
  rcases (isParabolicNeumannSolution_iff.mp hsol) with
    ⟨hK_cd, _hK_cont, hK_deriv, hK_neu, hK_init⟩
  have hg1 : terminalCapitalCriterion D T C K + δ.neg 0 - δ.pos 0 = g₁ := by
    simpa using hg 0
  have hg2 : discountedUtilityCriterion D T ρ id C K + δ.neg 1 - δ.pos 1 = g₂ := by
    simpa using hg 1
  refine ⟨⟨hpos 0, hneg 0, hpos 1, hneg 1, hKM_cont, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    have hs : Ioo 0 T ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    have hF_meas : ∀ᶠ s in 𝓝 t,
        AEStronglyMeasurable (fun x ↦ K x s) (volume.restrict D.interiorSet) :=
      Filter.Eventually.mono hs fun s hs' ↦ (hK_int s hs').aestronglyMeasurable
    have h_ae_bound : ∀ᵐ x ∂(volume.restrict D.interiorSet), ∀ s ∈ Ioo 0 T,
        ‖spatialDiffusion d K x s + ramseyNetProduction A δK 1 (K x s) (C x s)‖ ≤ bound x := by
      rw [ae_restrict_iff' hΩ]
      exact Filter.Eventually.of_forall fun x hx s hs' ↦ hbound x hx s hs'
    have h_ae_diff : ∀ᵐ x ∂(volume.restrict D.interiorSet), ∀ s ∈ Ioo 0 T,
        HasDerivAt (fun r ↦ K x r)
          (spatialDiffusion d K x s + ramseyNetProduction A δK 1 (K x s) (C x s)) s := by
      rw [ae_restrict_iff' hΩ]
      exact Filter.Eventually.of_forall fun x hx s hs' ↦ hK_deriv x hx s hs'
    have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas (hK_int t ht)
      (hdiff_meas t ht) h_ae_bound hbound_int h_ae_diff).2
    have hdiff_int : IntegrableOn (fun x ↦ spatialDiffusion d K x t) D.interiorSet := by
      have hD' := hD
      rw [isGaussGreenBoundaryDomain_iff] at hD'
      obtain ⟨_, _, _, _, _, _, _, hgg⟩ := hD'
      obtain ⟨hint, _, _⟩ := hgg (spatialDiffusionFlux d K t)
        (contDiff_spatialDiffusionFlux hd (hK_cd t ht))
      simpa only [spatialDiffusion_apply] using hint
    have hprod_int : IntegrableOn (fun x ↦ ramseyNetProduction A δK 1 (K x t) (C x t))
        D.interiorSet := by
      have hfun : (fun x ↦ ramseyNetProduction A δK 1 (K x t) (C x t)) =
          (fun x ↦ (A - δK) * K x t - C x t) := funext fun x ↦ by
        simp only [ramseyNetProduction_apply, Real.rpow_one]
        ring
      rw [hfun]
      exact ((hK_int t ht).const_mul (A - δK)).sub (hC_int t ht)
    have hint_eq :
        (∫ x in D.interiorSet,
            spatialDiffusion d K x t + ramseyNetProduction A δK 1 (K x t) (C x t)) =
          (A - δK) * spatialTotalCapital D K t - spatialTotalConsumption D C t := by
      rw [integral_add hdiff_int hprod_int,
        integral_spatialDiffusion_eq_zero hD hd (hK_cd t ht) (hK_neu t ht), zero_add]
      have hcongr : EqOn (fun x ↦ ramseyNetProduction A δK 1 (K x t) (C x t))
          (fun x ↦ (A - δK) * K x t - C x t) D.interiorSet := by
        intro x _
        simp only [ramseyNetProduction_apply, Real.rpow_one]
        ring
      rw [setIntegral_congr_fun hΩ hcongr,
        integral_sub ((hK_int t ht).const_mul (A - δK)) (hC_int t ht),
        integral_const_mul, spatialTotalCapital_def, spatialTotalConsumption_def]
    rw [hint_eq] at hdom
    exact hdom
  · simp only [spatialTotalCapital_def]
    exact setIntegral_congr_fun hΩ fun x hx ↦ hK_init x hx
  · rw [spatialTotalCapital_def, ← terminalCapitalCriterion_def D T C K]
    linarith
  · rw [discountedUtilityCriterion_def] at hg2
    simp only [spatialTotalConsumption_def, id_eq] at hg2 ⊢
    linarith
  · rw [modelIIIGoalObjective_def, goalProgramObjective_def, Fin.sum_univ_two]
    ring

/-- Discrete-time linear-programming goal programming feasibility (`\eqref{eq_system3}`, L617–631)
for an integer horizon $T \in \mathbb{N}$:
$K_M(T) - \delta_1^+ + \delta_1^- = g_1$,
$\sum_{i=0}^T C_M(i) e^{-\rho i} - \delta_2^+ + \delta_2^- = g_2$,
$K_M(i+1) - K_M(i) = (A - \delta_K) K_M(i) - C_M(i)$ for $i = 0, \dots, T-1$, and
$K_M(0) = K_{M,0}$. -/
def IsDiscreteGPFeasible (T : ℕ) (A δK ρ K_M0 g₁ g₂ : ℝ)
    (K_M C_M : ℕ → ℝ) (d1p d1m d2p d2m : ℝ) : Prop :=
  0 ≤ d1p ∧ 0 ≤ d1m ∧ 0 ≤ d2p ∧ 0 ≤ d2m ∧
  K_M T - d1p + d1m = g₁ ∧
  (∑ i ∈ Finset.range (T + 1), C_M i * Real.exp (-ρ * (i : ℝ))) - d2p + d2m = g₂ ∧
  (∀ i ∈ Finset.range T, K_M (i + 1) - K_M i = (A - δK) * K_M i - C_M i) ∧
  K_M 0 = K_M0

/-- Discrete-time goal programming objective $\delta_1^+ + \delta_1^- + \delta_2^+ + \delta_2^-$
(`\eqref{eq_system3}`, L618). -/
def discreteGPObjective (d1p d1m d2p d2m : ℝ) : ℝ :=
  d1p + d1m + d2p + d2m

/-- Closed-form capital trajectory for the discrete-time linear difference equation
$K_M(i+1) = (1 + A - \delta_K) K_M(i) - C_M(i)$ (`\eqref{eq_system3}`, L627): for all $i \le T$,
$K_M(i) = (1 + A - \delta_K)^i K_{M,0} - \sum_{j=0}^{i-1} (1 + A - \delta_K)^{i - 1 - j} C_M(j)$. -/
theorem discreteGP_capital_formula {T : ℕ} {A δK K_M0 : ℝ} {K_M C_M : ℕ → ℝ}
    (hstep : ∀ i ∈ Finset.range T, K_M (i + 1) - K_M i = (A - δK) * K_M i - C_M i)
    (hinit : K_M 0 = K_M0) :
    ∀ i ≤ T, K_M i = (1 + A - δK) ^ i * K_M0 -
      ∑ j ∈ Finset.range i, (1 + A - δK) ^ (i - 1 - j) * C_M j := by
  intro i
  induction i with
  | zero =>
    intro _
    simp [hinit]
  | succ k ih =>
    intro hk
    have hk_lt : k < T := Nat.lt_of_succ_le hk
    have hrec := hstep k (Finset.mem_range.mpr hk_lt)
    have ihk := ih (Nat.le_of_succ_le hk)
    have hstep_eq : K_M (k + 1) = (1 + A - δK) * K_M k - C_M k := by linarith
    rw [hstep_eq, ihk, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      one_mul, pow_succ']
    have hsum_mul :
        (1 + A - δK) * ∑ j ∈ Finset.range k, (1 + A - δK) ^ (k - 1 - j) * C_M j =
          ∑ j ∈ Finset.range k, (1 + A - δK) ^ (k - j) * C_M j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hexp : k - j = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ', mul_assoc]
    linarith

/-- Every feasible point of the discrete-time goal programming LP (`\eqref{eq_system3}`) bounds
the unweighted $L^1$ goal deviation from above by `discreteGPObjective`. -/
theorem discreteGP_objective_ge_l1 {T : ℕ} {A δK ρ K_M0 g₁ g₂ : ℝ}
    {K_M C_M : ℕ → ℝ} {d1p d1m d2p d2m : ℝ}
    (hfeas : IsDiscreteGPFeasible T A δK ρ K_M0 g₁ g₂ K_M C_M d1p d1m d2p d2m) :
    |K_M T - g₁| + |(∑ i ∈ Finset.range (T + 1), C_M i * Real.exp (-ρ * (i : ℝ))) - g₂| ≤
      discreteGPObjective d1p d1m d2p d2m := by
  rcases hfeas with ⟨hd1p, hd1m, hd2p, hd2m, hg1, hg2, _hstep, _hinit⟩
  have h1 : |K_M T - g₁| ≤ d1p + d1m := by
    rw [abs_le]; constructor <;> linarith
  have h2 : |(∑ i ∈ Finset.range (T + 1), C_M i * Real.exp (-ρ * (i : ℝ))) - g₂| ≤
      d2p + d2m := by
    rw [abs_le]; constructor <;> linarith
  simp only [discreteGPObjective]
  linarith

/-- Exact zero-deviation attainment in the unconstrained discrete-time linear goal program
(`\eqref{eq_system3}`, L617–631): for any positive integer horizon $T \ge 1$ and arbitrary
targets $(g_1, g_2) \in \mathbb{R}^2$, setting $C_M(T - 1) = (1 + A - \delta_K)^T K_{M,0} - g_1$,
$C_M(T) = e^{\rho T}(g_2 - e^{-\rho(T - 1)} C_M(T - 1))$, and $C_M(i) = 0$ otherwise achieves
both goals with $\delta_1^+ = \delta_1^- = \delta_2^+ = \delta_2^- = 0$. -/
theorem exists_zero_deviation_discreteGP {T : ℕ} (hT : 1 ≤ T) (A δK ρ K_M0 g₁ g₂ : ℝ) :
    ∃ K_M C_M : ℕ → ℝ,
      IsDiscreteGPFeasible T A δK ρ K_M0 g₁ g₂ K_M C_M 0 0 0 0 ∧
        discreteGPObjective 0 0 0 0 = 0 := by
  let c_prev : ℝ := (1 + A - δK) ^ T * K_M0 - g₁
  let c_last : ℝ := Real.exp (ρ * (T : ℝ)) *
    (g₂ - c_prev * Real.exp (-ρ * ((T - 1 : ℕ) : ℝ)))
  let C_M : ℕ → ℝ := fun i ↦ if i = T - 1 then c_prev else if i = T then c_last else 0
  let K_M : ℕ → ℝ := fun i ↦ (1 + A - δK) ^ i * K_M0 -
    ∑ j ∈ Finset.range i, (1 + A - δK) ^ (i - 1 - j) * C_M j
  have hprev_lt_T : T - 1 < T := by omega
  have hprev_ne_T : T - 1 ≠ T := by omega
  refine ⟨K_M, C_M, ⟨le_rfl, le_rfl, le_rfl, le_rfl, ?_, ?_, ?_, ?_⟩, by simp [discreteGPObjective]⟩
  · have hsumT : ∑ j ∈ Finset.range T, (1 + A - δK) ^ (T - 1 - j) * C_M j = c_prev := by
      rw [Finset.sum_eq_single (T - 1)]
      · simp [C_M]
      · intro j hj hj_ne
        have hj_lt : j < T := Finset.mem_range.mp hj
        simp [C_M, hj_ne, hj_lt.ne]
      · intro hnot
        exfalso; exact hnot (Finset.mem_range.mpr hprev_lt_T)
    simp only [K_M, hsumT, c_prev]
    ring
  · have hsumT1 :
        ∑ i ∈ Finset.range (T + 1), C_M i * Real.exp (-ρ * (i : ℝ)) =
          c_prev * Real.exp (-ρ * ((T - 1 : ℕ) : ℝ)) +
            c_last * Real.exp (-ρ * (T : ℝ)) := by
      rw [Finset.sum_range_succ, Finset.sum_eq_single (T - 1)]
      · simp [C_M, hprev_ne_T.symm, add_comm]
      · intro j hj hj_ne
        have hj_lt : j < T := Finset.mem_range.mp hj
        simp [C_M, hj_ne, hj_lt.ne]
      · intro hnot
        exfalso; exact hnot (Finset.mem_range.mpr hprev_lt_T)
    rw [hsumT1]
    simp only [c_last]
    have hexp_cancel :
        Real.exp (ρ * (T : ℝ)) * Real.exp (-ρ * (T : ℝ)) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      c_prev * Real.exp (-ρ * ((T - 1 : ℕ) : ℝ)) +
          Real.exp (ρ * (T : ℝ)) * (g₂ - c_prev * Real.exp (-ρ * ((T - 1 : ℕ) : ℝ))) *
            Real.exp (-ρ * (T : ℝ)) - 0 + 0 =
        c_prev * Real.exp (-ρ * ((T - 1 : ℕ) : ℝ)) +
          (Real.exp (ρ * (T : ℝ)) * Real.exp (-ρ * (T : ℝ))) *
            (g₂ - c_prev * Real.exp (-ρ * ((T - 1 : ℕ) : ℝ))) := by ring
      _ = g₂ := by rw [hexp_cancel]; ring
  · intro i _
    simp only [K_M, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      one_mul, pow_succ']
    have hsum_mul :
        (1 + A - δK) * ∑ j ∈ Finset.range i, (1 + A - δK) ^ (i - 1 - j) * C_M j =
          ∑ j ∈ Finset.range i, (1 + A - δK) ^ (i - j) * C_M j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < i := Finset.mem_range.mp hj
      have hexp : i - j = (i - 1 - j) + 1 := by omega
      rw [hexp, pow_succ', mul_assoc]
    linarith
  · simp [K_M]

end ExperimentThreeGoalProgramming

end

end

end Papers.arxiv_1911_08247
