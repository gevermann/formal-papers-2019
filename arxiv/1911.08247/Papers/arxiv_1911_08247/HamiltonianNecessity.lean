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

public import Papers.arxiv_1911_08247.HamiltonianAndAscent

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pontryagin Necessary Optimality Conditions (Proposition 2, Necessity Direction)

This module formalizes the necessity (`=>`) direction of Proposition 2 (Section 4, L346--361) of
Kunze, La Torre, and Marsiglio (`arXiv:1911.08247v1`) for smooth interior optima of the scalarized
Ramsey spatial macroeconomic model. Using control elimination, compactly supported smooth product
variations, differentiation under the integral sign, Green's second identity, and the fundamental
theorem of calculus, it derives:
1. the repaired current-value costate PDE with $+\delta_K \lambda$ damping on
   $\Omega \times (0, T)$,
2. the marginal utility condition $U'(C(x, t)) = \lambda(x, t)$, and
3. the repaired terminal transversality condition $\lambda(x, T) = e^{\rho T}\Theta$ on $\Omega$.

## Main declarations

* `Papers.arxiv_1911_08247.costatePDE_and_transversality_of_isMaxOn_modelIScalarizedObjective`:
  repaired costate PDE, marginal utility optimality, and terminal transversality for any smooth
  interior maximizer `(C, K)` of `modelIScalarizedObjective` (requiring no boundary hypothesis on
  the costate).
* `Papers.arxiv_1911_08247.isCurrentHamiltonianSystem_of_isMaxOn_modelIScalarizedObjective`:
  full membership in `IsCurrentHamiltonianSystem` when the costate also satisfies the homogeneous
  Neumann boundary condition on $\partial\Omega$.

## Source correspondence

Corresponds to `MOPGP_Kunze_LaTorre_Marsiglio_19_11_2019_Final.tex`:
* Section 4, Proposition 2 (L346--361, `=>` direction) —
  `costatePDE_and_transversality_of_isMaxOn_modelIScalarizedObjective`,
  `isCurrentHamiltonianSystem_of_isMaxOn_modelIScalarizedObjective`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace Papers.arxiv_1911_08247

section RamseyHamiltonianNecessity

variable {n : ℕ}

private lemma spatialDiffusionFlux_add_const_mul {d : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hd1 : DifferentiableAt ℝ u₁ x) (hd2 : DifferentiableAt ℝ u₂ x) :
    spatialDiffusionFlux d (fun y _ ↦ u₁ y + c * u₂ y) 0 x =
      spatialDiffusionFlux d (fun y _ ↦ u₁ y) 0 x +
        c • spatialDiffusionFlux d (fun y _ ↦ u₂ y) 0 x := by
  simp only [spatialDiffusionFlux_apply, spatialGradient_def]
  have hfun : (fun y ↦ u₁ y + c * u₂ y) = u₁ + (fun y ↦ c * u₂ y) := rfl
  rw [hfun, fderiv_add hd1 (hd2.const_mul c), fderiv_const_mul hd2, map_add, map_smul,
    smul_add, smul_comm]

private lemma spatialDiffusion_add_const_mul {d : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hd : ContDiff ℝ 1 d) (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spatialDiffusion d (fun y _ ↦ u₁ y + c * u₂ y) x 0 =
      spatialDiffusion d (fun y _ ↦ u₁ y) x 0 +
        c * spatialDiffusion d (fun y _ ↦ u₂ y) x 0 := by
  simp only [spatialDiffusion_apply, fderivDivergence_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hflux_eq :
      (fun y ↦ spatialDiffusionFlux d (fun z _ ↦ u₁ z + c * u₂ z) 0 y j) =
      (fun y ↦ spatialDiffusionFlux d (fun z _ ↦ u₁ z) 0 y j) +
        (fun y ↦ c * spatialDiffusionFlux d (fun z _ ↦ u₂ z) 0 y j) := by
    ext y
    have hd1 : DifferentiableAt ℝ u₁ y := (hu₁.differentiable (by decide)).differentiableAt
    have hd2 : DifferentiableAt ℝ u₂ y := (hu₂.differentiable (by decide)).differentiableAt
    have hf := spatialDiffusionFlux_add_const_mul (d := d) (c := c) hd1 hd2
    have hproj := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hf
    simpa [Pi.add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using hproj
  have hG1 : DifferentiableAt ℝ
      (fun y ↦ spatialDiffusionFlux d (fun z _ ↦ u₁ z) 0 y j) x :=
    ((pj.contDiff (n := (1 : WithTop ℕ∞))).comp
      (contDiff_spatialDiffusionFlux hd hu₁)).differentiable one_ne_zero |>.differentiableAt
  have hG2 : DifferentiableAt ℝ
      (fun y ↦ spatialDiffusionFlux d (fun z _ ↦ u₂ z) 0 y j) x :=
    ((pj.contDiff (n := (1 : WithTop ℕ∞))).comp
      (contDiff_spatialDiffusionFlux hd hu₂)).differentiable one_ne_zero |>.differentiableAt
  rw [hflux_eq, fderiv_add hG1 (hG2.const_mul c), fderiv_const_mul hG2]
  simp [smul_eq_mul]

private lemma spatialDiffusion_const_mul {d : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hd : ContDiff ℝ 1 d) (hu : ContDiff ℝ 2 u)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spatialDiffusion d (fun y _ ↦ c * u y) x 0 =
      c * spatialDiffusion d (fun y _ ↦ u y) x 0 := by
  have h0 : spatialDiffusion d (fun _ _ ↦ (0 : ℝ)) x 0 = 0 := by
    have hfl : spatialDiffusionFlux d (fun _ _ ↦ (0 : ℝ)) 0 = 0 := by
      ext y j; simp [spatialDiffusionFlux_apply, spatialGradient_def]
    simp [spatialDiffusion_apply, fderivDivergence_apply, hfl]
  have h1 := spatialDiffusion_add_const_mul hd (contDiff_const (c := (0 : ℝ))) hu c x
  have hfun : (fun y (_ : ℝ) ↦ (0 : ℝ) + c * u y) = fun y _ ↦ c * u y := by ext y _; simp
  rw [hfun, h0, zero_add] at h1
  exact h1

private lemma spatialDiffusionFlux_eq_zero_of_eventuallyEq_zero
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : u =ᶠ[𝓝 x] 0) :
    spatialDiffusionFlux d (fun y _ ↦ u y) 0 x = 0 := by
  have hfd : fderiv ℝ u x = 0 := by
    rw [hu.fderiv_eq]
    change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) x = 0
    exact fderiv_const_apply (0 : ℝ)
  simp [spatialDiffusionFlux_apply, spatialGradient_def, hfd]

private lemma spatialDiffusion_eq_zero_of_eventuallyEq_zero
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : u =ᶠ[𝓝 x] 0) :
    spatialDiffusion d (fun y _ ↦ u y) x 0 = 0 := by
  have hflux_ev : spatialDiffusionFlux d (fun y _ ↦ u y) 0 =ᶠ[𝓝 x] 0 := by
    filter_upwards [eventually_eventually_nhds.mpr hu] with y hy
    exact spatialDiffusionFlux_eq_zero_of_eventuallyEq_zero hy
  simp only [spatialDiffusion_apply, fderivDivergence_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj_ev : (fun y ↦ spatialDiffusionFlux d (fun z _ ↦ u z) 0 y j) =ᶠ[𝓝 x]
      (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hflux_ev] with y hy
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hy
    simpa using h0
  rw [hj_ev.fderiv_eq, fderiv_const_apply]
  simp

private lemma continuous_spatialDiffusion {d : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hd : ContDiff ℝ 1 d) (hu : ContDiff ℝ 2 u) :
    Continuous (fun x ↦ spatialDiffusion d (fun y _ ↦ u y) x 0) := by
  simp only [spatialDiffusion_apply, fderivDivergence_apply]
  refine continuous_finsetSum _ fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hcd : ContDiff ℝ 1 (fun y ↦ spatialDiffusionFlux d (fun z _ ↦ u z) 0 y j) :=
    (pj.contDiff (n := (1 : WithTop ℕ∞))).comp (contDiff_spatialDiffusionFlux hd hu)
  exact (hcd.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma contDiffBump_eventuallyEq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] {x₀ x : E} (φ : ContDiffBump x₀) (hx : x ∉ Metric.closedBall x₀ φ.rOut) :
    (φ : E → ℝ) =ᶠ[𝓝 x] 0 := by
  filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
  exact φ.zero_of_le_dist (le_of_lt (not_le.mp hy))

private lemma integrableOn_of_support_subset_closedBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {Ω : Set E} {x₀ : E} {r : ℝ} {f : E → ℝ}
    (hf_cont : ContinuousOn f (Metric.closedBall x₀ r))
    (hf_supp : ∀ x, x ∉ Metric.closedBall x₀ r → f x = 0) :
    IntegrableOn f Ω := by
  have h1 : IntegrableOn f (Metric.closedBall x₀ r) :=
    hf_cont.integrableOn_compact (isCompact_closedBall x₀ r)
  rw [integrableOn_iff_integrable_of_support_subset fun x hx ↦
    by_contra fun hnot ↦ hx (hf_supp x hnot)] at h1
  exact h1.integrableOn

private lemma eq_zero_of_integral_bump_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    {Ω : Set E} (hΩ_open : IsOpen Ω) {f : E → ℝ} (hf : ContinuousOn f Ω)
    (horth : ∀ (x₀ : E) (φ : ContDiffBump x₀),
      Metric.closedBall x₀ φ.rOut ⊆ Ω → ∫ x in Ω, f x * φ x = 0) :
    ∀ x ∈ Ω, f x = 0 := by
  intro x₀ hx₀
  by_contra hne
  let sgn : ℝ := if 0 < f x₀ then 1 else -1
  have hsgn_pos : 0 < sgn * f x₀ := by
    simp only [sgn]; split_ifs with h
    · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp h) hne]
  have hcont_at : ContinuousAt (fun x ↦ sgn * f x) x₀ :=
    continuousAt_const.mul (hf.continuousAt (hΩ_open.mem_nhds hx₀))
  have hmem : {x | sgn * f x₀ / 2 < sgn * f x} ∩ Ω ∈ 𝓝 x₀ :=
    Filter.inter_mem (hcont_at.eventually (Ioi_mem_nhds (by linarith))) (hΩ_open.mem_nhds hx₀)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hmem
  let φ : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hcb_sub : Metric.closedBall x₀ φ.rOut ⊆ Metric.ball x₀ r :=
    Metric.closedBall_subset_ball (by change r / 2 < r; linarith)
  have hφ_sub : Metric.closedBall x₀ φ.rOut ⊆ Ω := fun x hx ↦ (hr_sub (hcb_sub hx)).2
  have hball_sub : Metric.ball x₀ φ.rIn ⊆ Ω :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall φ.rIn_lt_rOut.le)).trans hφ_sub
  have hint : IntegrableOn (fun x ↦ sgn * f x * φ x) Ω :=
    integrableOn_of_support_subset_closedBall
      ((continuousOn_const.mul (hf.mono hφ_sub)).mul φ.continuous.continuousOn)
      fun x hx ↦ by simp [φ.zero_of_le_dist (le_of_lt (not_le.mp hx))]
  have hmono1 : ∫ x in Metric.ball x₀ φ.rIn, sgn * f x * φ x ≤ ∫ x in Ω, sgn * f x * φ x :=
    setIntegral_mono_set hint (ae_of_all _ fun x ↦ by
      by_cases hx_cb : x ∈ Metric.closedBall x₀ φ.rOut
      · have hgt : sgn * f x₀ / 2 < sgn * f x := (hr_sub (hcb_sub hx_cb)).1
        exact mul_nonneg (by linarith) φ.nonneg
      · simp [φ.zero_of_le_dist (le_of_lt (not_le.mp hx_cb))])
      (Eventually.of_forall hball_sub)
  have hvol_lt : volume (Metric.ball x₀ φ.rIn) < ⊤ := MeasureTheory.measure_ball_lt_top
  have hmono2 : (sgn * f x₀ / 2) * volume.real (Metric.ball x₀ φ.rIn) ≤
      ∫ x in Metric.ball x₀ φ.rIn, sgn * f x * φ x := by
    have hle := setIntegral_mono_on (integrableOn_const (C := sgn * f x₀ / 2) hvol_lt.ne)
      (hint.mono_set hball_sub) Metric.isOpen_ball.measurableSet fun x hx ↦ by
        have h1 : φ x = 1 := φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
        have hgt : sgn * f x₀ / 2 < sgn * f x :=
          (hr_sub (hcb_sub (Metric.closedBall_subset_closedBall φ.rIn_lt_rOut.le
            (Metric.ball_subset_closedBall hx)))).1
        rw [h1, mul_one]; exact hgt.le
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hle
  have h0 : ∫ x in Ω, sgn * f x * φ x = 0 := by
    have heq : (fun x ↦ sgn * f x * φ x) = fun x ↦ sgn * (f x * φ x) := by ext x; ring
    rw [heq, integral_const_mul, horth x₀ φ hφ_sub, mul_zero]
  have hvol_pos : 0 < volume.real (Metric.ball x₀ φ.rIn) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ φ.rIn_pos).ne'
      MeasureTheory.measure_ball_lt_top.ne
  have hprod_pos : 0 < (sgn * f x₀ / 2) * volume.real (Metric.ball x₀ φ.rIn) :=
    mul_pos (half_pos hsgn_pos) hvol_pos
  linarith

/-- Admissible integrable positive competitor `(C', K')` relative to a baseline trajectory `(C, K)`
for the scalarized Model I optimal control problem: `(K', C')` solves the Ramsey spatial Neumann
PDE with positive interior state and control, has integrable utility and terminal capital criteria,
and has space-, time-, and space-time-integrable state perturbation `K' - K` and time derivative
`∂_t(K' - K)`. -/
def IsAdmissibleModelICompetitor (D : GaussGreenBundle n) (T ρ : ℝ)
    (d : EuclideanSpace ℝ (Fin n) → ℝ) (U : ℝ → ℝ)
    (A δK α : ℝ) (K₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (K K' C' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  IsParabolicNeumannSolution D T d (ramseyNetProduction A δK α) K₀ K' C' ∧
  (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, 0 < K' x t) ∧
  (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, 0 < C' x t) ∧
  (∀ t ∈ Ioo 0 T, IntegrableOn (fun x ↦ U (C' x t)) D.interiorSet) ∧
  IntervalIntegrable
    (fun t ↦ (∫ x in D.interiorSet, U (C' x t)) * Real.exp (-ρ * t)) volume 0 T ∧
  IntegrableOn (fun x ↦ K' x T) D.interiorSet ∧
  (∀ t ∈ Ioo 0 T, IntegrableOn (fun x ↦ K' x t - K x t) D.interiorSet ∧
    IntegrableOn (fun x ↦ deriv (fun s ↦ K' x s - K x s) t) D.interiorSet) ∧
  (∀ x ∈ D.interiorSet,
    IntervalIntegrable (fun t ↦ deriv (fun s ↦ K' x s - K x s) t) volume 0 T) ∧
  Integrable (Function.uncurry fun t x ↦ K' x t - K x t)
    ((volume.restrict (uIoc 0 T)).prod (volume.restrict D.interiorSet)) ∧
  Integrable (Function.uncurry fun t x ↦ deriv (fun s ↦ K' x s - K x s) t)
    ((volume.restrict (uIoc 0 T)).prod (volume.restrict D.interiorSet))

/-- Unfolding lemma for `IsAdmissibleModelICompetitor`. -/
theorem isAdmissibleModelICompetitor_def {D : GaussGreenBundle n} {T ρ : ℝ}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {U : ℝ → ℝ}
    {A δK α : ℝ} {K₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {K K' C' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsAdmissibleModelICompetitor D T ρ d U A δK α K₀ K K' C' ↔
      IsParabolicNeumannSolution D T d (ramseyNetProduction A δK α) K₀ K' C' ∧
      (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, 0 < K' x t) ∧
      (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, 0 < C' x t) ∧
      (∀ t ∈ Ioo 0 T, IntegrableOn (fun x ↦ U (C' x t)) D.interiorSet) ∧
      IntervalIntegrable
        (fun t ↦ (∫ x in D.interiorSet, U (C' x t)) * Real.exp (-ρ * t)) volume 0 T ∧
      IntegrableOn (fun x ↦ K' x T) D.interiorSet ∧
      (∀ t ∈ Ioo 0 T, IntegrableOn (fun x ↦ K' x t - K x t) D.interiorSet ∧
        IntegrableOn (fun x ↦ deriv (fun s ↦ K' x s - K x s) t) D.interiorSet) ∧
      (∀ x ∈ D.interiorSet,
        IntervalIntegrable (fun t ↦ deriv (fun s ↦ K' x s - K x s) t) volume 0 T) ∧
      Integrable (Function.uncurry fun t x ↦ K' x t - K x t)
        ((volume.restrict (uIoc 0 T)).prod (volume.restrict D.interiorSet)) ∧
      Integrable (Function.uncurry fun t x ↦ deriv (fun s ↦ K' x s - K x s) t)
        ((volume.restrict (uIoc 0 T)).prod (volume.restrict D.interiorSet)) := Iff.rfl

/-- Any positive integrable feasible trajectory `(C, K)` is an admissible competitor to itself. -/
theorem isAdmissibleModelICompetitor_self {D : GaussGreenBundle n} {T ρ : ℝ}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {U : ℝ → ℝ}
    {A δK α : ℝ} {K₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {K C : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hfeas : IsParabolicNeumannSolution D T d (ramseyNetProduction A δK α) K₀ K C)
    (hK_pos : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, 0 < K x t)
    (hC_pos : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, 0 < C x t)
    (hint_U : ∀ t ∈ Ioo 0 T, IntegrableOn (fun x ↦ U (C x t)) D.interiorSet)
    (hint_J1 : IntervalIntegrable
      (fun t ↦ (∫ x in D.interiorSet, U (C x t)) * Real.exp (-ρ * t)) volume 0 T)
    (hint_KT : IntegrableOn (fun x ↦ K x T) D.interiorSet) :
    IsAdmissibleModelICompetitor D T ρ d U A δK α K₀ K K C := by
  refine ⟨hfeas, hK_pos, hC_pos, hint_U, hint_J1, hint_KT,
    fun _ _ ↦ ⟨by simp, by simp [deriv_const]⟩,
    fun _ _ ↦ by simp [deriv_const, intervalIntegrable_const], ?_, ?_⟩
  · have h0 : (Function.uncurry fun t x ↦ K x t - K x t) = 0 := by ext ⟨_, _⟩; simp
    rw [h0]; exact integrable_zero _ _ _
  · have h0 : (Function.uncurry fun t x ↦ deriv (fun s ↦ K x s - K x s) t) = 0 := by
      ext ⟨_, _⟩; simp [deriv_const]
    rw [h0]; exact integrable_zero _ _ _

private lemma reducedGateauxDeriv_product_eq_zero_of_isMax
    {D : GaussGreenBundle n} (hΩ_open : IsOpen D.interiorSet)
    {T ρ : ℝ} (hT : 0 < T)
    {d : EuclideanSpace ℝ (Fin n) → ℝ} (hd : ContDiff ℝ 1 d)
    {U : ℝ → ℝ} (hU : ContDiffOn ℝ 1 U (Ioi 0))
    {A δK α Θ : ℝ} {K₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {K C : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hfeas : IsParabolicNeumannSolution D T d (ramseyNetProduction A δK α) K₀ K C)
    (hK_cont_tx : ContinuousOn (Function.uncurry K) (D.interiorSet ×ˢ Icc 0 T))
    (hC_cont_tx : ContinuousOn (Function.uncurry C) (D.interiorSet ×ˢ Icc 0 T))
    (hK_pos : ∀ x ∈ D.interiorSet, ∀ t ∈ Icc 0 T, 0 < K x t)
    (hC_pos : ∀ x ∈ D.interiorSet, ∀ t ∈ Icc 0 T, 0 < C x t)
    (hint_U : ∀ t ∈ Ioo 0 T, IntegrableOn (fun x ↦ U (C x t)) D.interiorSet)
    (hint_J1 : IntervalIntegrable
      (fun t ↦ (∫ x in D.interiorSet, U (C x t)) * Real.exp (-ρ * t)) volume 0 T)
    (hint_KT : IntegrableOn (fun x ↦ K x T) D.interiorSet)
    (hmax : ∀ C' K',
      IsAdmissibleModelICompetitor D T ρ d U A δK α K₀ K K' C' →
      modelIScalarizedObjective D T ρ U Θ (C', K') ≤
        modelIScalarizedObjective D T ρ U Θ (C, K))
    {x₀ : EuclideanSpace ℝ (Fin n)} (φ : ContDiffBump x₀)
    (hφ_sub : Metric.closedBall x₀ φ.rOut ⊆ D.interiorSet)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψ0 : ψ 0 = 0) :
    reducedGateauxDeriv D T ρ d (deriv U) A δK α Θ K (fun x t ↦ φ x * ψ t) = 0 := by
  have hΩ : MeasurableSet D.interiorSet := hΩ_open.measurableSet
  rcases isParabolicNeumannSolution_iff.mp hfeas with
    ⟨hK_cd, hK_cont, hK_deriv, hK_neu, hK_init⟩
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x₀ φ.rOut
  let S : Set (EuclideanSpace ℝ (Fin n) × ℝ) := B ×ˢ Icc 0 T
  have hS_comp : IsCompact S := (isCompact_closedBall x₀ φ.rOut).prod isCompact_Icc
  have hS_sub : S ⊆ D.interiorSet ×ˢ Icc 0 T := prod_mono hφ_sub subset_rfl
  have hS_ne : S.Nonempty := ⟨(x₀, 0), Metric.mem_closedBall_self φ.rOut_pos.le,
    left_mem_Icc.mpr hT.le⟩
  obtain ⟨pK, hpK_mem, hpK_min⟩ := hS_comp.exists_isMinOn hS_ne (hK_cont_tx.mono hS_sub)
  obtain ⟨pC, hpC_mem, hpC_min⟩ := hS_comp.exists_isMinOn hS_ne (hC_cont_tx.mono hS_sub)
  have hmK_pos : 0 < K pK.1 pK.2 := hK_pos pK.1 (hφ_sub hpK_mem.1) pK.2 hpK_mem.2
  have hmC_pos : 0 < C pC.1 pC.2 := hC_pos pC.1 (hφ_sub hpC_mem.1) pC.2 hpC_mem.2
  have hφ_cd2 : ContDiff ℝ 2 (φ : EuclideanSpace ℝ (Fin n) → ℝ) := φ.contDiff
  have hφ_diff_cont : Continuous (fun x ↦ spatialDiffusion d (fun y _ ↦ φ y) x 0) :=
    continuous_spatialDiffusion hd hφ_cd2
  have hψ'_cont : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  let linC : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
    -φ p.1 * deriv ψ p.2 + spatialDiffusion d (fun y _ ↦ φ y) p.1 0 * ψ p.2 - δK * (φ p.1 * ψ p.2)
  have hlinC_cont : Continuous linC :=
    ((φ.continuous.neg.comp continuous_fst).mul (hψ'_cont.comp continuous_snd)).add
      ((hφ_diff_cont.comp continuous_fst).mul (hψ.continuous.comp continuous_snd)) |>.sub
      (continuous_const.mul ((φ.continuous.comp continuous_fst).mul
        (hψ.continuous.comp continuous_snd)))
  let Kpert : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ := fun q ↦
    K q.2.1 q.2.2 + q.1 * (φ q.2.1 * ψ q.2.2)
  obtain ⟨Mh, hMh⟩ := hS_comp.exists_bound_of_continuousOn
    ((φ.continuous.comp continuous_fst).mul (hψ.continuous.comp continuous_snd)).continuousOn
  let ε₁ : ℝ := K pK.1 pK.2 / (2 * (max Mh 0 + 1))
  have hε₁_pos : 0 < ε₁ := div_pos hmK_pos (by positivity)
  have hKpert_pos : ∀ ε ∈ Icc (-ε₁) ε₁, ∀ p ∈ S, K pK.1 pK.2 / 2 ≤ Kpert (ε, p) := by
    intro ε hε p hp
    have hK_ge : K pK.1 pK.2 ≤ K p.1 p.2 := hpK_min hp
    have hprod_le : |ε * (φ p.1 * ψ p.2)| ≤ K pK.1 pK.2 / 2 := by
      rw [abs_mul]
      calc
        |ε| * |φ p.1 * ψ p.2| ≤ ε₁ * max Mh 0 :=
          mul_le_mul (abs_le.mpr hε) ((hMh p hp).trans (le_max_left _ _)) (abs_nonneg _) hε₁_pos.le
        _ ≤ ε₁ * (max Mh 0 + 1) := mul_le_mul_of_nonneg_left (by linarith) hε₁_pos.le
        _ = K pK.1 pK.2 / 2 := by dsimp [ε₁]; field_simp
    dsimp [Kpert]; linarith [(abs_le.mp hprod_le).1]
  let Cpert : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ := fun q ↦
    C q.2.1 q.2.2 + q.1 * linC q.2 + A * ((Kpert q) ^ α - (K q.2.1 q.2.2) ^ α)
  let Q₁ : Set (ℝ × (EuclideanSpace ℝ (Fin n) × ℝ)) := Icc (-ε₁) ε₁ ×ˢ S
  have hQ₁_comp : IsCompact Q₁ := isCompact_Icc.prod hS_comp
  have hKpert_cont : ContinuousOn Kpert Q₁ :=
    ((hK_cont_tx.mono hS_sub).comp continuousOn_snd
      fun (q : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ)) (hq : q ∈ Q₁) ↦ hq.2).add
      (continuousOn_fst.mul (((φ.continuous.comp continuous_fst).mul
        (hψ.continuous.comp continuous_snd)).continuousOn.comp continuousOn_snd
        fun _ _ ↦ mem_univ _))
  have hCpert_cont : ContinuousOn Cpert Q₁ := by
    have hC_on : ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) ↦ C q.2.1 q.2.2) Q₁ :=
      (hC_cont_tx.mono hS_sub).comp continuousOn_snd fun q hq ↦ hq.2
    have hK_on : ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) ↦ K q.2.1 q.2.2) Q₁ :=
      (hK_cont_tx.mono hS_sub).comp continuousOn_snd fun q hq ↦ hq.2
    refine (hC_on.add (continuousOn_fst.mul (hlinC_cont.continuousOn.comp continuousOn_snd
      fun _ _ ↦ mem_univ _))).add (continuousOn_const.mul ?_)
    exact (hKpert_cont.rpow_const fun q hq ↦ Or.inl (by
      have := hKpert_pos q.1 hq.1 q.2 hq.2; linarith)).sub
      (hK_on.rpow_const fun q hq ↦ Or.inl (hK_pos q.2.1 (hφ_sub hq.2.1) q.2.2 hq.2.2).ne')
  have hE_uc : UniformContinuousOn
      (fun q : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) ↦ Cpert q - C q.2.1 q.2.2) Q₁ :=
    hQ₁_comp.uniformContinuousOn_of_continuous
      (hCpert_cont.sub ((hC_cont_tx.mono hS_sub).comp continuousOn_snd fun q hq ↦ hq.2))
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp hE_uc (C pC.1 pC.2 / 2) (half_pos hmC_pos)
  let ε₀ : ℝ := min ε₁ (δ_uc / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε₁_pos (half_pos hδ_uc_pos)
  have hCpert_pos : ∀ ε ∈ Icc (-ε₀) ε₀, ∀ p ∈ S, C pC.1 pC.2 / 2 ≤ Cpert (ε, p) := by
    intro ε hε p hp
    have hC_ge : C pC.1 pC.2 ≤ C p.1 p.2 := hpC_min hp
    have hε_le : ε₀ ≤ ε₁ := min_le_left _ _
    have hq_mem : (ε, p) ∈ Q₁ := ⟨⟨by linarith [hε.1], by linarith [hε.2]⟩, hp⟩
    have h0_mem : ((0 : ℝ), p) ∈ Q₁ := ⟨⟨by linarith, hε₁_pos.le⟩, hp⟩
    have hdist : dist (ε, p) ((0 : ℝ), p) < δ_uc := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero]
      have : |ε| ≤ ε₀ := abs_le.mpr hε
      have : ε₀ ≤ δ_uc / 2 := min_le_right _ _
      linarith
    have hlt := hδ_uc (ε, p) hq_mem (0, p) h0_mem hdist
    have hE0 : Cpert (0, p) - C p.1 p.2 = 0 := by simp [Cpert, Kpert]
    rw [hE0, Real.dist_eq, sub_zero] at hlt
    linarith [(abs_lt.mp hlt).1]
  have hφ_out_flux : ∀ x ∈ frontier D.interiorSet,
      ⟪spatialDiffusionFlux d (fun y _ ↦ φ y) 0 x, D.outwardNormal x⟫_ℝ = 0 := by
    intro x hx
    have hx_not_Ω : x ∉ D.interiorSet := by
      rw [frontier, hΩ_open.interior_eq] at hx; exact hx.2
    rw [spatialDiffusionFlux_eq_zero_of_eventuallyEq_zero
      (contDiffBump_eventuallyEq_zero φ fun hm ↦ hx_not_Ω (hφ_sub hm))]
    simp
  let Kε : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun ε x t ↦ K x t + ε * (φ x * ψ t)
  let Cε : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun ε ↦
    eliminatedConsumption d A δK α (Kε ε)
  have hCε_eq : ∀ ε : ℝ, ∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T,
      Cε ε x t = Cpert (ε, (x, t)) := by
    intro ε x hx t ht
    have hK_d := hK_deriv x hx t ht
    have hψ_d : HasDerivAt ψ (deriv ψ t) t := (hψ.differentiable one_ne_zero t).hasDerivAt
    have hKε_d : HasDerivAt (fun s ↦ Kε ε x s)
        ((spatialDiffusion d K x t + ramseyNetProduction A δK α (K x t) (C x t)) +
          ε * (φ x * deriv ψ t)) t :=
      hK_d.add ((hψ_d.const_mul (φ x)).const_mul ε)
    have hsd : spatialDiffusion d (Kε ε) x t =
        spatialDiffusion d K x t + (ε * ψ t) * spatialDiffusion d (fun y _ ↦ φ y) x 0 := by
      have hfun : (fun y ↦ Kε ε y t) = fun y ↦ K y t + (ε * ψ t) * φ y := by
        ext y; simp [Kε]; ring
      have h1 := spatialDiffusion_add_const_mul hd (hK_cd t ht) hφ_cd2 (ε * ψ t) x
      simp only [spatialDiffusion_apply, fderivDivergence_apply, spatialDiffusionFlux_apply,
        spatialGradient_def] at h1 ⊢
      rw [hfun]; exact h1
    simp only [Cε, eliminatedConsumption_apply, hKε_d.deriv, hsd, ramseyNetProduction_apply,
      Cpert, Kpert, linC, Kε]
    ring
  have hCε_out : ∀ ε : ℝ, ∀ x ∈ D.interiorSet, x ∉ B → ∀ t ∈ Ioo 0 T,
      Cε ε x t = C x t ∧ Kε ε x t = K x t := by
    intro ε x hx hxB t ht
    have hev := contDiffBump_eventuallyEq_zero φ hxB
    have hφ0 : φ x = 0 := hev.self_of_nhds
    have hsd0 : spatialDiffusion d (fun y _ ↦ φ y) x 0 = 0 :=
      spatialDiffusion_eq_zero_of_eventuallyEq_zero hev
    rw [hCε_eq ε x hx t ht]
    simp only [Cpert, Kpert, linC, Kε, hφ0, hsd0]
    simp
  have hfeas_ε : ∀ ε : ℝ,
      IsParabolicNeumannSolution D T d (ramseyNetProduction A δK α) K₀ (Kε ε) (Cε ε) := by
    intro ε
    rw [isParabolicNeumannSolution_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have hfun : (fun x ↦ Kε ε x t) = fun x ↦ K x t + (ε * ψ t) * φ x := by
        ext x; simp [Kε]; ring
      rw [hfun]; exact (hK_cd t ht).add (contDiff_const.mul hφ_cd2)
    · intro x hx
      exact (hK_cont x hx).add
        (continuousOn_const.mul (continuousOn_const.mul hψ.continuous.continuousOn))
    · intro x hx t ht
      have hK_d := hK_deriv x hx t ht
      have hψ_d : HasDerivAt ψ (deriv ψ t) t := (hψ.differentiable one_ne_zero t).hasDerivAt
      have hKε_d : HasDerivAt (fun s ↦ Kε ε x s)
          ((spatialDiffusion d K x t + ramseyNetProduction A δK α (K x t) (C x t)) +
            ε * (φ x * deriv ψ t)) t :=
        hK_d.add ((hψ_d.const_mul (φ x)).const_mul ε)
      convert hKε_d using 1
      simp only [Cε, eliminatedConsumption_apply, hKε_d.deriv, ramseyNetProduction_apply]; ring
    · intro t ht x hx
      have hd1 : DifferentiableAt ℝ (fun y ↦ K y t) x :=
        ((hK_cd t ht).differentiable (by decide)).differentiableAt
      have hd2 : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x :=
        (hφ_cd2.differentiable (by decide)).differentiableAt
      have hfun : (fun y ↦ Kε ε y t) = fun y ↦ K y t + (ε * ψ t) * φ y := by
        ext y; simp [Kε]; ring
      have hf := spatialDiffusionFlux_add_const_mul (d := d) (c := ε * ψ t) hd1 hd2
      have hflux_eq : spatialDiffusionFlux d (Kε ε) t x =
          spatialDiffusionFlux d K t x +
            (ε * ψ t) • spatialDiffusionFlux d (fun y _ ↦ φ y) 0 x := by
        simp only [spatialDiffusionFlux_apply, spatialGradient_def] at hf ⊢
        rw [hfun]; exact hf
      rw [hflux_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real, hK_neu t ht x hx,
        hφ_out_flux x hx]
      ring
    · intro x hx; simp [Kε, hψ0, hK_init x hx]
  let Φobj : ℝ → ℝ := fun ε ↦
    (∫ t in (0 : ℝ)..T,
      (∫ x in B, (U (Cpert (ε, (x, t))) - U (C x t))) * Real.exp (-ρ * t)) +
    ε * (Θ * ∫ x in B, φ x * ψ T)
  have hΦ_eq_sub : ∀ ε ∈ Icc (-ε₀) ε₀,
      Φobj ε = modelIScalarizedObjective D T ρ U Θ (Cε ε, Kε ε) -
        modelIScalarizedObjective D T ρ U Θ (C, K) ∧
      (∀ t ∈ Ioo 0 T, IntegrableOn (fun x ↦ U (Cε ε x t)) D.interiorSet) ∧
      IntervalIntegrable
        (fun t ↦ (∫ x in D.interiorSet, U (Cε ε x t)) * Real.exp (-ρ * t)) volume 0 T ∧
      IntegrableOn (fun x ↦ Kε ε x T) D.interiorSet := by
    intro ε hε
    have hε_le : ε₀ ≤ ε₁ := min_le_left _ _
    have hdiff_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        U (Cpert (ε, p)) - U (C p.1 p.2)) S := by
      have hU_cont : ContinuousOn U (Ioi 0) := hU.continuousOn
      have h1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ U (Cpert (ε, p))) S :=
        hU_cont.comp (hCpert_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun p hp ↦ ⟨⟨by linarith [hε.1], by linarith [hε.2]⟩, hp⟩)
          fun p hp ↦ lt_of_lt_of_le (half_pos hmC_pos) (hCpert_pos ε hε p hp)
      have h2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ U (C p.1 p.2)) S :=
        hU_cont.comp (hC_cont_tx.mono hS_sub) fun p hp ↦ hC_pos p.1 (hφ_sub hp.1) p.2 hp.2
      exact h1.sub h2
    have hspatial_both : ∀ t ∈ Ioo 0 T,
        IntegrableOn (fun x ↦ U (Cε ε x t)) D.interiorSet ∧
        ∫ x in D.interiorSet, U (Cε ε x t) =
          (∫ x in D.interiorSet, U (C x t)) + ∫ x in B, (U (Cpert (ε, (x, t))) - U (C x t)) := by
      intro t ht
      have hcongr_B : EqOn (fun x ↦ U (Cε ε x t) - U (C x t))
          (fun x ↦ U (Cpert (ε, (x, t))) - U (C x t)) B := fun x hx ↦ by
        dsimp only
        rw [hCε_eq ε x (hφ_sub hx) t ht]
      have hint_diff_Ω : IntegrableOn (fun x ↦ U (Cε ε x t) - U (C x t)) D.interiorSet := by
        have hint_B : IntegrableOn (fun x ↦ U (Cpert (ε, (x, t))) - U (C x t)) B :=
          (hdiff_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun x hx ↦ ⟨hx, Ioo_subset_Icc_self ht⟩).integrableOn_compact
            (isCompact_closedBall x₀ φ.rOut)
        classical
        have hint_Ω' : IntegrableOn
            (fun x ↦ if x ∈ B then U (Cpert (ε, (x, t))) - U (C x t) else 0) D.interiorSet := by
          have h1 : IntegrableOn (fun x ↦ if x ∈ B then U (Cpert (ε, (x, t))) - U (C x t) else 0)
              B := hint_B.congr_fun (fun x hx ↦ by simp [hx])
                Metric.isClosed_closedBall.measurableSet
          rw [integrableOn_iff_integrable_of_support_subset fun x hx ↦
            by_contra fun hnot ↦ hx (by simp [hnot])] at h1
          exact h1.integrableOn
        exact hint_Ω'.congr_fun (fun x hx ↦ by
          by_cases hxB : x ∈ B
          · simp [hxB, hCε_eq ε x hx t ht]
          · simp [hxB, (hCε_out ε x hx hxB t ht).1]) hΩ
      have hsum_eq : (fun x ↦ U (Cε ε x t)) =
          fun x ↦ U (C x t) + (U (Cε ε x t) - U (C x t)) := by ext x; ring
      refine ⟨by rw [hsum_eq]; exact (hint_U t ht).add hint_diff_Ω, ?_⟩
      rw [hsum_eq, integral_add (hint_U t ht) hint_diff_Ω]
      congr 1
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hφ_sub
        (fun x hx ↦ by rw [(hCε_out ε x hx.1 hx.2 t ht).1, sub_self])]
      exact setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet hcongr_B
    have hcont_t : ContinuousOn (fun t : ℝ ↦
        (∫ x in B, (U (Cpert (ε, (x, t))) - U (C x t))) * Real.exp (-ρ * t)) (Icc 0 T) := by
      obtain ⟨M, hM⟩ := hS_comp.exists_bound_of_continuousOn hdiff_cont
      refine ContinuousOn.mul ?_
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_of_dominated
        (bound := fun _ : EuclideanSpace ℝ (Fin n) ↦ max M 0) ?_ ?_
        (integrableOn_const MeasureTheory.measure_closedBall_lt_top.ne) ?_
      · rintro ⟨t, ht⟩
        exact (hdiff_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, ht⟩).aestronglyMeasurable Metric.isClosed_closedBall.measurableSet
      · rintro ⟨t, ht⟩
        rw [ae_restrict_iff' Metric.isClosed_closedBall.measurableSet]
        exact Eventually.of_forall fun x hx ↦ (hM (x, t) ⟨hx, ht⟩).trans (le_max_left _ _)
      · rw [ae_restrict_iff' Metric.isClosed_closedBall.measurableSet]
        exact Eventually.of_forall fun x hx ↦
          continuousOn_iff_continuous_domRestrict.mp
            (hdiff_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hx, ht⟩)
    have hJ1_ae : ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
        (∫ x in D.interiorSet, U (C x t)) * Real.exp (-ρ * t) +
          (∫ x in B, (U (Cpert (ε, (x, t))) - U (C x t))) * Real.exp (-ρ * t) =
        (∫ x in D.interiorSet, U (Cε ε x t)) * Real.exp (-ρ * t) := by
      filter_upwards [show ∀ᵐ t ∂volume, t ≠ T by rw [ae_iff]; simp] with t htT ht_uIoc
      rw [uIoc_of_le hT.le] at ht_uIoc
      have ht : t ∈ Ioo 0 T := ⟨ht_uIoc.1, lt_of_le_of_ne ht_uIoc.2 htT⟩
      rw [(hspatial_both t ht).2]; ring
    have hJ1_int : IntervalIntegrable
        (fun t ↦ (∫ x in D.interiorSet, U (Cε ε x t)) * Real.exp (-ρ * t)) volume 0 T :=
      (hint_J1.add (hcont_t.intervalIntegrable_of_Icc hT.le)).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr hJ1_ae)
    have hJ1_eq : discountedUtilityCriterion D T ρ U (Cε ε) (Kε ε) =
        discountedUtilityCriterion D T ρ U C K +
          ∫ t in (0 : ℝ)..T,
            (∫ x in B, (U (Cpert (ε, (x, t))) - U (C x t))) * Real.exp (-ρ * t) := by
      simp only [discountedUtilityCriterion_def]
      rw [← intervalIntegral.integral_add hint_J1 (hcont_t.intervalIntegrable_of_Icc hT.le)]
      exact intervalIntegral.integral_congr_ae (hJ1_ae.mono fun t ht hmem ↦ (ht hmem).symm)
    have hint_φ : IntegrableOn (fun x ↦ ε * (φ x * ψ T)) D.interiorSet :=
      integrableOn_of_support_subset_closedBall (x₀ := x₀) (r := φ.rOut)
        (continuous_const.mul (φ.continuous.mul continuous_const)).continuousOn
        fun x hx ↦ by simp [φ.zero_of_le_dist (le_of_lt (not_le.mp hx))]
    have hKT_eq : terminalCapitalCriterion D T (Cε ε) (Kε ε) =
        terminalCapitalCriterion D T C K + ε * ∫ x in B, φ x * ψ T := by
      simp only [terminalCapitalCriterion_def, Kε]
      rw [integral_add hint_KT hint_φ, integral_const_mul]
      congr 2
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hφ_sub
        (fun x hx ↦ by simp [φ.zero_of_le_dist (le_of_lt (not_le.mp hx.2))])
    refine ⟨?_, fun t ht ↦ (hspatial_both t ht).1, hJ1_int, hint_KT.add hint_φ⟩
    rw [modelIScalarizedObjective_def, modelIScalarizedObjective_def, hJ1_eq, hKT_eq]
    dsimp [Φobj]; ring
  have hloc_max : IsLocalMax Φobj 0 := by
    have hΦ0 : Φobj 0 = 0 := by simp [Φobj, Cpert, Kpert]
    filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hε₀_pos) hε₀_pos] with ε hε
    obtain ⟨hΦ_sub, hint_Uε, hint_J1ε, hint_KTε⟩ := hΦ_eq_sub ε hε
    rw [hΦ_sub, hΦ0, sub_nonpos]
    have hdiff_eq : ∀ x t, Kε ε x t - K x t = ε * (φ x * ψ t) := fun x t ↦ by simp [Kε]
    have hderiv_diff : ∀ x t,
        deriv (fun s ↦ Kε ε x s - K x s) t = ε * (φ x * deriv ψ t) := fun x t ↦ by
      have hfun : (fun s ↦ Kε ε x s - K x s) = fun s ↦ (ε * φ x) * ψ s := by
        ext s; simp [Kε]; ring
      rw [hfun]
      have hψ_d : HasDerivAt ψ (deriv ψ t) t := (hψ.differentiable one_ne_zero t).hasDerivAt
      rw [(hψ_d.const_mul (ε * φ x)).deriv]; ring
    have hint_φ_Ω : IntegrableOn (fun x ↦ (φ x : ℝ)) D.interiorSet :=
      integrableOn_of_support_subset_closedBall (x₀ := x₀) (r := φ.rOut)
        φ.continuous.continuousOn fun x hx ↦ φ.zero_of_le_dist (le_of_lt (not_le.mp hx))
    refine hmax (Cε ε) (Kε ε) ⟨hfeas_ε ε, fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_,
      hint_Uε, hint_J1ε, hint_KTε, fun t _ ↦ ⟨?_, ?_⟩, fun x _ ↦ ?_, ?_, ?_⟩
    · by_cases hxB : x ∈ B
      · have hle := hKpert_pos ε ⟨by linarith [hε.1, min_le_left ε₁ (δ_uc / 2)],
          by linarith [hε.2, min_le_left ε₁ (δ_uc / 2)]⟩ (x, t) ⟨hxB, Ioo_subset_Icc_self ht⟩
        change 0 < Kpert (ε, (x, t)); linarith
      · rw [(hCε_out ε x hx hxB t ht).2]; exact hK_pos x hx t (Ioo_subset_Icc_self ht)
    · by_cases hxB : x ∈ B
      · rw [hCε_eq ε x hx t ht]
        have hle := hCpert_pos ε hε (x, t) ⟨hxB, Ioo_subset_Icc_self ht⟩
        linarith
      · rw [(hCε_out ε x hx hxB t ht).1]; exact hC_pos x hx t (Ioo_subset_Icc_self ht)
    · simp_rw [hdiff_eq]
      exact (hint_φ_Ω.mul_const (ψ t)).const_mul ε
    · simp_rw [hderiv_diff]
      exact (hint_φ_Ω.mul_const (deriv ψ t)).const_mul ε
    · simp_rw [hderiv_diff]
      exact (continuous_const.mul (continuous_const.mul hψ'_cont)).intervalIntegrable 0 T
    · have ht_int : Integrable (fun t : ℝ ↦ ε * ψ t) (volume.restrict (uIoc 0 T)) :=
        ((continuous_const.mul hψ.continuous).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set (by rw [uIoc_of_le hT.le]; exact Ioc_subset_Icc_self)
      refine (ht_int.mul_prod hint_φ_Ω).congr (ae_of_all _ fun ⟨t, x⟩ ↦ ?_)
      simp only [Function.uncurry, hdiff_eq]; ring
    · have ht_int : Integrable (fun t : ℝ ↦ ε * deriv ψ t) (volume.restrict (uIoc 0 T)) :=
        ((continuous_const.mul hψ'_cont).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set (by rw [uIoc_of_le hT.le]; exact Ioc_subset_Icc_self)
      refine (ht_int.mul_prod hint_φ_Ω).congr (ae_of_all _ fun ⟨t, x⟩ ↦ ?_)
      simp only [Function.uncurry, hderiv_diff]; ring
  let Q₀ : Set (ℝ × (EuclideanSpace ℝ (Fin n) × ℝ)) := Icc (-ε₀) ε₀ ×ˢ S
  have hQ₀_comp : IsCompact Q₀ := isCompact_Icc.prod hS_comp
  have hQ₀_sub : Q₀ ⊆ Q₁ := prod_mono (Icc_subset_Icc (by linarith [min_le_left ε₁ (δ_uc / 2)])
    (min_le_left _ _)) subset_rfl
  let F' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun ε x t ↦
    deriv U (Cpert (ε, (x, t))) *
      (linC (x, t) + α * A * (Kpert (ε, (x, t))) ^ (α - 1) * (φ x * ψ t))
  have hU'_cont : ContinuousOn (deriv U) (Ioi 0) :=
    hU.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hF'_cont : ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) ↦ F' q.1 q.2.1 q.2.2)
      Q₀ := by
    refine (hU'_cont.comp (hCpert_cont.mono hQ₀_sub) fun q hq ↦
      lt_of_lt_of_le (half_pos hmC_pos) (hCpert_pos q.1 hq.1 q.2 hq.2)).mul ?_
    refine (hlinC_cont.continuousOn.comp continuousOn_snd fun _ _ ↦ mem_univ _).add ?_
    refine ((continuousOn_const.mul ((hKpert_cont.mono hQ₀_sub).rpow_const fun q hq ↦
      Or.inl (lt_of_lt_of_le (half_pos hmK_pos)
        (hKpert_pos q.1 (hQ₀_sub hq).1 q.2 hq.2)).ne')).mul
      (((φ.continuous.comp continuous_fst).mul
        (hψ.continuous.comp continuous_snd)).continuousOn.comp continuousOn_snd
        fun _ _ ↦ mem_univ _))
  obtain ⟨M', hM'⟩ := hQ₀_comp.exists_bound_of_continuousOn hF'_cont
  have hF_deriv_pt : ∀ t ∈ Icc 0 T, ∀ x ∈ B, ∀ ε ∈ Ioo (-ε₀) ε₀,
      HasDerivAt (fun r ↦ U (Cpert (r, (x, t))) - U (C x t)) (F' ε x t) ε := by
    intro t ht x hx ε hε
    have hε_cc : ε ∈ Icc (-ε₀) ε₀ := Ioo_subset_Icc_self hε
    have hKp : 0 < Kpert (ε, (x, t)) := by
      have := hKpert_pos ε ⟨by linarith [hε_cc.1, min_le_left ε₁ (δ_uc / 2)],
        by linarith [hε_cc.2, min_le_left ε₁ (δ_uc / 2)]⟩ (x, t) ⟨hx, ht⟩
      linarith
    have hCp : 0 < Cpert (ε, (x, t)) := by
      have := hCpert_pos ε hε_cc (x, t) ⟨hx, ht⟩; linarith
    have hKd : HasDerivAt (fun r ↦ Kpert (r, (x, t))) (φ x * ψ t) ε := by
      simpa [Kpert] using ((hasDerivAt_id ε).mul_const (φ x * ψ t)).const_add (K x t)
    have hrpow : HasDerivAt (fun r ↦ (Kpert (r, (x, t))) ^ α)
        (α * (Kpert (ε, (x, t))) ^ (α - 1) * (φ x * ψ t)) ε := by
      convert hKd.rpow_const (Or.inl hKp.ne') using 1; ring
    have hCd : HasDerivAt (fun r ↦ Cpert (r, (x, t)))
        (linC (x, t) + α * A * (Kpert (ε, (x, t))) ^ (α - 1) * (φ x * ψ t)) ε := by
      have h1 : HasDerivAt (fun r : ℝ ↦ (C x t + r * linC (x, t)) +
          A * ((Kpert (r, (x, t))) ^ α - (K x t) ^ α))
          (1 * linC (x, t) + A * (α * (Kpert (ε, (x, t))) ^ (α - 1) * (φ x * ψ t))) ε :=
        (((hasDerivAt_id ε).mul_const (linC (x, t))).const_add (C x t)).add
          ((hrpow.sub_const ((K x t) ^ α)).const_mul A)
      convert h1 using 1; ring
    have hUd : HasDerivAt U (deriv U (Cpert (ε, (x, t)))) (Cpert (ε, (x, t))) :=
      ((hU.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hCp)).hasDerivAt
    exact (hUd.comp ε hCd).sub_const (U (C x t))
  have hspatial_deriv : ∀ t ∈ Icc 0 T, ∀ ε ∈ Ioo (-ε₀) ε₀,
      HasDerivAt (fun r ↦ (∫ x in B, (U (Cpert (r, (x, t))) - U (C x t))) * Real.exp (-ρ * t))
        ((∫ x in B, F' ε x t) * Real.exp (-ρ * t)) ε := by
    intro t ht ε hε
    have hs : Ioo (-ε₀) ε₀ ∈ 𝓝 ε := isOpen_Ioo.mem_nhds hε
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict B)
      (bound := fun _ ↦ max M' 0) hs
      (Filter.Eventually.mono hs fun r hr ↦
        ((hU.continuousOn.comp (hCpert_cont.comp (continuousOn_const.prodMk
          (continuousOn_id.prodMk continuousOn_const))
          fun x hx ↦ hQ₀_sub ⟨Ioo_subset_Icc_self hr, hx, ht⟩)
          fun x hx ↦ lt_of_lt_of_le (half_pos hmC_pos)
            (hCpert_pos r (Ioo_subset_Icc_self hr) (x, t) ⟨hx, ht⟩)).sub
          (hU.continuousOn.comp (hC_cont_tx.comp (continuousOn_id.prodMk continuousOn_const)
            fun x hx ↦ ⟨hφ_sub hx, ht⟩)
            fun x hx ↦ hC_pos x (hφ_sub hx) t ht)).aestronglyMeasurable
          Metric.isClosed_closedBall.measurableSet)
      (((hU.continuousOn.comp (hCpert_cont.comp (continuousOn_const.prodMk
          (continuousOn_id.prodMk continuousOn_const))
          fun x hx ↦ hQ₀_sub ⟨Ioo_subset_Icc_self hε, hx, ht⟩)
          fun x hx ↦ lt_of_lt_of_le (half_pos hmC_pos)
            (hCpert_pos ε (Ioo_subset_Icc_self hε) (x, t) ⟨hx, ht⟩)).sub
          (hU.continuousOn.comp (hC_cont_tx.comp (continuousOn_id.prodMk continuousOn_const)
            fun x hx ↦ ⟨hφ_sub hx, ht⟩)
            fun x hx ↦ hC_pos x (hφ_sub hx) t ht)).integrableOn_compact
            (isCompact_closedBall x₀ φ.rOut))
      ((hF'_cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
        fun x hx ↦ ⟨Ioo_subset_Icc_self hε, hx, ht⟩).aestronglyMeasurable
        Metric.isClosed_closedBall.measurableSet)
      (by
        rw [ae_restrict_iff' Metric.isClosed_closedBall.measurableSet]
        exact Eventually.of_forall fun x hx r hr ↦
          (hM' (r, (x, t)) ⟨Ioo_subset_Icc_self hr, hx, ht⟩).trans (le_max_left _ _))
      (integrableOn_const MeasureTheory.measure_closedBall_lt_top.ne)
      (by
        rw [ae_restrict_iff' Metric.isClosed_closedBall.measurableSet]
        exact Eventually.of_forall fun x hx r hr ↦ hF_deriv_pt t ht x hx r hr)
    exact hdom.2.mul_const (Real.exp (-ρ * t))
  obtain ⟨Mexp, hMexp⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (show Continuous (fun t : ℝ ↦ Real.exp (-ρ * t)) from
      Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have houter_deriv : HasDerivAt Φobj
      ((∫ t in (0 : ℝ)..T, (∫ x in B, F' 0 x t) * Real.exp (-ρ * t)) +
        Θ * ∫ x in B, φ x * ψ T) 0 := by
    have hs0 : Ioo (-ε₀) ε₀ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hε₀_pos) hε₀_pos
    have hcont_inner : ∀ r ∈ Ioo (-ε₀) ε₀,
        ContinuousOn (fun t : ℝ ↦
          (∫ x in B, (U (Cpert (r, (x, t))) - U (C x t))) * Real.exp (-ρ * t)) (Icc 0 T) := by
      intro r hr
      have hdiff_r : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          U (Cpert (r, p)) - U (C p.1 p.2)) S :=
        (hU.continuousOn.comp (hCpert_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun p hp ↦ hQ₀_sub ⟨Ioo_subset_Icc_self hr, hp⟩)
          fun p hp ↦ lt_of_lt_of_le (half_pos hmC_pos)
            (hCpert_pos r (Ioo_subset_Icc_self hr) p hp)).sub
          (hU.continuousOn.comp (hC_cont_tx.mono hS_sub) fun p hp ↦
            hC_pos p.1 (hφ_sub hp.1) p.2 hp.2)
      obtain ⟨Mr, hMr⟩ := hS_comp.exists_bound_of_continuousOn hdiff_r
      refine ContinuousOn.mul ?_
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_of_dominated
        (bound := fun _ : EuclideanSpace ℝ (Fin n) ↦ max Mr 0) ?_ ?_
        (integrableOn_const MeasureTheory.measure_closedBall_lt_top.ne) ?_
      · rintro ⟨t, ht⟩
        exact (hdiff_r.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, ht⟩).aestronglyMeasurable Metric.isClosed_closedBall.measurableSet
      · rintro ⟨t, ht⟩
        rw [ae_restrict_iff' Metric.isClosed_closedBall.measurableSet]
        exact Eventually.of_forall fun x hx ↦ (hMr (x, t) ⟨hx, ht⟩).trans (le_max_left _ _)
      · rw [ae_restrict_iff' Metric.isClosed_closedBall.measurableSet]
        exact Eventually.of_forall fun x hx ↦
          continuousOn_iff_continuous_domRestrict.mp
            (hdiff_r.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hx, ht⟩)
    have hcont_F'0 : ContinuousOn (fun t : ℝ ↦ (∫ x in B, F' 0 x t) * Real.exp (-ρ * t))
        (Icc 0 T) := by
      refine ContinuousOn.mul ?_
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_of_dominated
        (bound := fun _ : EuclideanSpace ℝ (Fin n) ↦ max M' 0) ?_ ?_
        (integrableOn_const MeasureTheory.measure_closedBall_lt_top.ne) ?_
      · rintro ⟨t, ht⟩
        exact (hF'_cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
          fun x hx ↦ ⟨⟨neg_nonpos.mpr hε₀_pos.le, hε₀_pos.le⟩, hx, ht⟩).aestronglyMeasurable
          Metric.isClosed_closedBall.measurableSet
      · rintro ⟨t, ht⟩
        rw [ae_restrict_iff' Metric.isClosed_closedBall.measurableSet]
        exact Eventually.of_forall fun x hx ↦
          (hM' (0, (x, t)) ⟨⟨neg_nonpos.mpr hε₀_pos.le, hε₀_pos.le⟩, hx, ht⟩).trans
            (le_max_left _ _)
      · rw [ae_restrict_iff' Metric.isClosed_closedBall.measurableSet]
        exact Eventually.of_forall fun x hx ↦
          continuousOn_iff_continuous_domRestrict.mp
            (hF'_cont.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
              fun t ht ↦ ⟨⟨neg_nonpos.mpr hε₀_pos.le, hε₀_pos.le⟩, hx, ht⟩)
    have hdom_t := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (a := (0 : ℝ)) (b := T) (bound := fun _ ↦ max M' 0 * volume.real B * max Mexp 0) hs0
      (Filter.Eventually.mono hs0 fun r hr ↦
        (hcont_inner r hr).aestronglyMeasurable measurableSet_Icc |>.mono_set
          (by rw [uIoc_of_le hT.le]; exact Ioc_subset_Icc_self))
      ((hcont_inner 0 ⟨neg_lt_zero.mpr hε₀_pos, hε₀_pos⟩).intervalIntegrable_of_Icc hT.le)
      ((hcont_F'0.mono (by rw [uIoc_of_le hT.le]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc)
      (Eventually.of_forall fun t ht r hr ↦ by
        rw [uIoc_of_le hT.le] at ht
        have ht_cc : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
        rw [norm_mul]
        have h1 : ‖∫ x in B, F' r x t‖ ≤ max M' 0 * volume.real B := by
          calc
            ‖∫ x in B, F' r x t‖ ≤ ∫ x in B, ‖F' r x t‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ _ in B, max M' 0 := setIntegral_mono_on
              ((hF'_cont.comp
                (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
                fun x hx ↦ ⟨Ioo_subset_Icc_self hr, hx, ht_cc⟩).integrableOn_compact
                (isCompact_closedBall x₀ φ.rOut)).norm
              (integrableOn_const MeasureTheory.measure_closedBall_lt_top.ne)
              Metric.isClosed_closedBall.measurableSet
              fun x hx ↦ (hM' (r, (x, t)) ⟨Ioo_subset_Icc_self hr, hx, ht_cc⟩).trans
                (le_max_left _ _)
            _ = max M' 0 * volume.real B := by simp [smul_eq_mul, mul_comm]
        have h2 : ‖Real.exp (-ρ * t)‖ ≤ max Mexp 0 := (hMexp t ht_cc).trans (le_max_left _ _)
        exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
      intervalIntegrable_const
      (Eventually.of_forall fun t ht r hr ↦ by
        rw [uIoc_of_le hT.le] at ht
        exact hspatial_deriv t (Ioc_subset_Icc_self ht) r hr)
    have hlin : HasDerivAt (fun r : ℝ ↦ r * (Θ * ∫ x in B, φ x * ψ T))
        (Θ * ∫ x in B, φ x * ψ T) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Θ * ∫ x in B, φ x * ψ T)
    exact hdom_t.2.add hlin
  have hderiv_zero : (∫ t in (0 : ℝ)..T, (∫ x in B, F' 0 x t) * Real.exp (-ρ * t)) +
      Θ * ∫ x in B, φ x * ψ T = 0 := hloc_max.hasDerivAt_eq_zero houter_deriv
  have hgat_eq : reducedGateauxDeriv D T ρ d (deriv U) A δK α Θ K (fun x t ↦ φ x * ψ t) =
      (∫ t in (0 : ℝ)..T, (∫ x in B, F' 0 x t) * Real.exp (-ρ * t)) +
        Θ * ∫ x in B, φ x * ψ T := by
    simp only [reducedGateauxDeriv_def]
    congr 1
    · refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ t ∂volume, t ≠ T by rw [ae_iff]; simp] with t htT ht_uIoc
      rw [uIoc_of_le hT.le] at ht_uIoc
      have ht : t ∈ Ioo 0 T := ⟨ht_uIoc.1, lt_of_le_of_ne ht_uIoc.2 htT⟩
      congr 1
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hφ_sub (fun x hx ↦ by
        have hev := contDiffBump_eventuallyEq_zero φ hx.2
        have hφ0 : φ x = 0 := hev.self_of_nhds
        have hsd0 : spatialDiffusion d (fun y s ↦ φ y * ψ s) x t = 0 := by
          have h1 : spatialDiffusion d (fun y _ ↦ ψ t * φ y) x 0 = 0 := by
            rw [spatialDiffusion_const_mul hd hφ_cd2 (ψ t) x,
              spatialDiffusion_eq_zero_of_eventuallyEq_zero hev, mul_zero]
          have hfun : (fun y ↦ φ y * ψ t) = fun y ↦ ψ t * φ y := by ext y; ring
          simp only [spatialDiffusion_apply, fderivDivergence_apply, spatialDiffusionFlux_apply,
            spatialGradient_def] at h1 ⊢
          rw [hfun]; exact h1
        have hd0 : deriv (fun s ↦ φ x * ψ s) t = 0 := by simp [hφ0]
        rw [hd0, hsd0, hφ0]; ring)]
      refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun x hx ↦ ?_
      have hC_elim : eliminatedConsumption d A δK α K x t = C x t := by
        have h1 := hCε_eq 0 x (hφ_sub hx) t ht
        simpa [Cε, Kε, Cpert, Kpert] using h1
      have hd_h : deriv (fun s ↦ φ x * ψ s) t = φ x * deriv ψ t := by
        have hψ_d : HasDerivAt ψ (deriv ψ t) t := (hψ.differentiable one_ne_zero t).hasDerivAt
        exact (hψ_d.const_mul (φ x)).deriv
      have hsd_h : spatialDiffusion d (fun y s ↦ φ y * ψ s) x t =
          spatialDiffusion d (fun y _ ↦ φ y) x 0 * ψ t := by
        have h1 := spatialDiffusion_const_mul hd hφ_cd2 (ψ t) x
        have hfun : (fun y ↦ φ y * ψ t) = fun y ↦ ψ t * φ y := by ext y; ring
        simp only [spatialDiffusion_apply, fderivDivergence_apply, spatialDiffusionFlux_apply,
          spatialGradient_def] at h1 ⊢
        rw [hfun, h1]; ring
      rw [hC_elim, hd_h, hsd_h]
      simp only [F', Cpert, Kpert, linC, zero_mul, add_zero, sub_self, mul_zero]; ring
    · congr 1
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hφ_sub fun x hx ↦ by
        simp [φ.zero_of_le_dist (le_of_lt (not_le.mp hx.2))]
  rw [hgat_eq, hderiv_zero]

private lemma reducedGateauxDeriv_product_eq_ibp
    {D : GaussGreenBundle n} (hΩ_open : IsOpen D.interiorSet)
    (hD : IsGaussGreenBoundaryDomain D.interiorSet D)
    {T ρ : ℝ} (hT : 0 < T)
    {d : EuclideanSpace ℝ (Fin n) → ℝ} (hd : ContDiff ℝ 1 d)
    {U : ℝ → ℝ} (hU : ContDiffOn ℝ 1 U (Ioi 0))
    {A δK α Θ : ℝ} {K₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {K C : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hfeas : IsParabolicNeumannSolution D T d (ramseyNetProduction A δK α) K₀ K C)
    (hK_cont_tx : ContinuousOn (Function.uncurry K) (D.interiorSet ×ˢ Icc 0 T))
    (hC_cont_tx : ContinuousOn (Function.uncurry C) (D.interiorSet ×ˢ Icc 0 T))
    (hK_pos : ∀ x ∈ D.interiorSet, ∀ t ∈ Icc 0 T, 0 < K x t)
    (hC_pos : ∀ x ∈ D.interiorSet, ∀ t ∈ Icc 0 T, 0 < C x t)
    (hlam_cd : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ deriv U (C x t)))
    (hlam_diff_t : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T,
      DifferentiableAt ℝ (fun s ↦ deriv U (C x s)) t)
    (hlam_dt_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (fun s ↦ deriv U (C p.1 s)) p.2)
      (D.interiorSet ×ˢ Icc 0 T))
    (hlam_diff_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        spatialDiffusion d (fun y s ↦ deriv U (C y s)) p.1 p.2)
      (D.interiorSet ×ˢ Icc 0 T))
    {x₀ : EuclideanSpace ℝ (Fin n)} (φ : ContDiffBump x₀)
    (hφ_sub : Metric.closedBall x₀ φ.rOut ⊆ D.interiorSet)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψ0 : ψ 0 = 0) :
    let lam : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦ deriv U (C x t)
    reducedGateauxDeriv D T ρ d (deriv U) A δK α Θ K (fun x t ↦ φ x * ψ t) =
      (∫ t in (0 : ℝ)..T,
        (∫ x in D.interiorSet,
          Real.exp (-ρ * t) *
            (deriv (fun s ↦ lam x s) t - ρ * lam x t + spatialDiffusion d lam x t +
              lam x t * α * A * (K x t) ^ (α - 1) - δK * lam x t) *
            (φ x * ψ t))) +
      ∫ x in D.interiorSet, (Θ - Real.exp (-ρ * T) * lam x T) * (φ x * ψ T) := by
  intro lam
  have hΩ : MeasurableSet D.interiorSet := hΩ_open.measurableSet
  rcases isParabolicNeumannSolution_iff.mp hfeas with ⟨_, _, hK_deriv, _, _⟩
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall x₀ φ.rOut
  let S : Set (EuclideanSpace ℝ (Fin n) × ℝ) := B ×ˢ Icc 0 T
  have hS_sub : S ⊆ D.interiorSet ×ˢ Icc 0 T := prod_mono hφ_sub subset_rfl
  have hφ_cd2 : ContDiff ℝ 2 (φ : EuclideanSpace ℝ (Fin n) → ℝ) := φ.contDiff
  have hU'_cont : ContinuousOn (deriv U) (Ioi 0) :=
    hU.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hlam_cont_tx : ContinuousOn (Function.uncurry lam) (D.interiorSet ×ˢ Icc 0 T) :=
    hU'_cont.comp hC_cont_tx fun p hp ↦ hC_pos p.1 hp.1 p.2 hp.2
  let ibp : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦
    Real.exp (-ρ * t) *
      ((deriv (fun s ↦ lam x s) t - ρ * lam x t) * ψ t + lam x t * deriv ψ t) * φ x
  have hibp_cont_on : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ibp p.1 p.2)
      (Icc 0 T ×ˢ B) := by
    have hswap : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (p.2, p.1))
        (Icc 0 T ×ˢ B) := continuousOn_snd.prodMk continuousOn_fst
    have hlam_p : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ lam p.2 p.1)
        (Icc 0 T ×ˢ B) :=
      (hlam_cont_tx.mono hS_sub).comp hswap fun p hp ↦ ⟨hp.2, hp.1⟩
    have hdt_p : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        deriv (fun s ↦ lam p.2 s) p.1) (Icc 0 T ×ˢ B) :=
      (hlam_dt_cont.mono hS_sub).comp hswap fun p hp ↦ ⟨hp.2, hp.1⟩
    exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.comp
      continuousOn_fst fun _ _ ↦ mem_univ _).mul
      (((hdt_p.sub (continuousOn_const.mul hlam_p)).mul
        (hψ.continuous.continuousOn.comp continuousOn_fst fun _ _ ↦ mem_univ _)).add
        (hlam_p.mul ((hψ.continuous_deriv le_rfl).continuousOn.comp continuousOn_fst
          fun _ _ ↦ mem_univ _)))).mul
      (φ.continuous.continuousOn.comp continuousOn_snd fun _ _ ↦ mem_univ _)
  have hibp_prod : Integrable (Function.uncurry ibp)
      ((volume.restrict (uIoc 0 T)).prod (volume.restrict D.interiorSet)) := by
    have hcomp : IntegrableOn (Function.uncurry ibp) (Icc 0 T ×ˢ B) :=
      hibp_cont_on.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall x₀ φ.rOut))
    have hprod_eq : ((volume.restrict (uIoc 0 T)).prod (volume.restrict D.interiorSet)) =
        volume.restrict (uIoc 0 T ×ˢ D.interiorSet) := by
      rw [Measure.volume_eq_prod]
      exact Measure.prod_restrict (uIoc 0 T) D.interiorSet
    rw [hprod_eq]
    have hsub_int : IntegrableOn (Function.uncurry ibp) (uIoc 0 T ×ˢ B) :=
      hcomp.mono_set (prod_mono (by rw [uIoc_of_le hT.le]; exact Ioc_subset_Icc_self) subset_rfl)
    have hsub2 : uIoc 0 T ×ˢ B ⊆ uIoc 0 T ×ˢ D.interiorSet := prod_mono subset_rfl hφ_sub
    have hunion : (uIoc 0 T ×ˢ D.interiorSet \ (uIoc 0 T ×ˢ B)) ∪ (uIoc 0 T ×ˢ B) =
        uIoc 0 T ×ˢ D.interiorSet := sdiff_union_of_subset hsub2
    rw [← IntegrableOn, ← hunion]
    refine IntegrableOn.union ?_ hsub_int
    refine (integrableOn_zero (μ := volume)).congr_fun (fun p hp ↦ ?_)
      ((measurableSet_uIoc.prod hΩ).diff
        (measurableSet_uIoc.prod Metric.isClosed_closedBall.measurableSet))
    have hpB : p.2 ∉ B := fun hm ↦ hp.2 ⟨hp.1.1, hm⟩
    simp [Function.uncurry, ibp, φ.zero_of_le_dist (le_of_lt (not_le.mp hpB))]
  have hibp_swap : (∫ t in (0 : ℝ)..T, ∫ x in D.interiorSet, ibp t x) =
      ∫ x in D.interiorSet, Real.exp (-ρ * T) * lam x T * (φ x * ψ T) := by
    rw [intervalIntegral_integral_swap hibp_prod]
    refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
    let Ψ : ℝ → ℝ := fun t ↦ Real.exp (-ρ * t) * lam x t * (φ x * ψ t)
    have hΨ_cont : ContinuousOn Ψ (Icc 0 T) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hlam_cont_tx.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hx, ht⟩)).mul
        (continuousOn_const.mul hψ.continuous.continuousOn)
    have hΨ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt Ψ (ibp t x) t := fun t ht ↦ by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-ρ * s)) (Real.exp (-ρ * t) * (-ρ)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-ρ)).exp
      have hlam_d := (hlam_diff_t x hx t ht).hasDerivAt
      have hψ_d := (hψ.differentiable one_ne_zero t).hasDerivAt
      convert ((hexp.mul hlam_d).mul (hψ_d.const_mul (φ x))) using 1
      simp only [ibp, Pi.mul_apply]; ring
    have hibp_t : IntervalIntegrable (fun t ↦ ibp t x) volume 0 T := by
      by_cases hxB : x ∈ B
      · exact (hibp_cont_on.comp (continuousOn_id.prodMk continuousOn_const)
          fun t ht ↦ ⟨ht, hxB⟩).intervalIntegrable_of_Icc hT.le
      · have h0 : (fun t ↦ ibp t x) = 0 := by
          ext t; simp [ibp, φ.zero_of_le_dist (le_of_lt (not_le.mp hxB))]
        rw [h0]; exact intervalIntegrable_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hΨ_cont hΨ_deriv hibp_t]
    simp [Ψ, hψ0]
  have hspatial_rel : ∀ t ∈ Ioo 0 T,
      (∫ x in D.interiorSet,
        deriv U (eliminatedConsumption d A δK α K x t) *
          (-deriv (fun s ↦ φ x * ψ s) t + spatialDiffusion d (fun y s ↦ φ y * ψ s) x t +
            α * A * (K x t) ^ (α - 1) * (φ x * ψ t) - δK * (φ x * ψ t))) * Real.exp (-ρ * t) =
      (∫ x in D.interiorSet,
        Real.exp (-ρ * t) *
          (deriv (fun s ↦ lam x s) t - ρ * lam x t + spatialDiffusion d lam x t +
            lam x t * α * A * (K x t) ^ (α - 1) - δK * lam x t) *
          (φ x * ψ t)) -
      ∫ x in D.interiorSet, ibp t x := by
    intro t ht
    have hgreen : ∫ x in D.interiorSet,
        (lam x t * spatialDiffusion d (fun y _ ↦ φ y) x 0 -
          φ x * spatialDiffusion d (fun y _ ↦ lam y t) x 0) = 0 := by
      refine integral_mul_spatialDiffusion_sub_eq_zero_of_eq_zero_on_frontier hΩ hD hd hφ_cd2
        (hlam_cd t ht) ?_ ?_
      · intro x hx
        have hx_not_Ω : x ∉ D.interiorSet := by
          rw [frontier, hΩ_open.interior_eq] at hx; exact hx.2
        exact φ.zero_of_le_dist (le_of_lt (not_le.mp fun hm ↦ hx_not_Ω (hφ_sub hm)))
      · intro x hx
        have hx_not_Ω : x ∉ D.interiorSet := by
          rw [frontier, hΩ_open.interior_eq] at hx; exact hx.2
        rw [spatialDiffusionFlux_eq_zero_of_eventuallyEq_zero
          (contDiffBump_eventuallyEq_zero φ fun hm ↦ hx_not_Ω (hφ_sub hm))]
        simp
    have hint_ibp_x : IntegrableOn (fun x ↦ ibp t x) D.interiorSet :=
      integrableOn_of_support_subset_closedBall
        (hibp_cont_on.comp (continuousOn_const.prodMk continuousOn_id)
          fun x hx ↦ ⟨Ioo_subset_Icc_self ht, hx⟩)
        fun x hx ↦ by simp [ibp, φ.zero_of_le_dist (le_of_lt (not_le.mp hx))]
    let R_x : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      Real.exp (-ρ * t) *
        (deriv (fun s ↦ lam x s) t - ρ * lam x t + spatialDiffusion d lam x t +
          lam x t * α * A * (K x t) ^ (α - 1) - δK * lam x t) *
        (φ x * ψ t)
    have hint_R_x : IntegrableOn R_x D.interiorSet := by
      refine integrableOn_of_support_subset_closedBall (x₀ := x₀) (r := φ.rOut) ?_ fun x hx ↦ by
        simp [R_x, φ.zero_of_le_dist (le_of_lt (not_le.mp hx))]
      have ht_cc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
      have hlam_x : ContinuousOn (fun x ↦ lam x t) B :=
        (hlam_cont_tx.mono hS_sub).comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, ht_cc⟩
      have hdt_x : ContinuousOn (fun x ↦ deriv (fun s ↦ lam x s) t) B :=
        (hlam_dt_cont.mono hS_sub).comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, ht_cc⟩
      have hdiff_x : ContinuousOn (fun x ↦ spatialDiffusion d lam x t) B :=
        (hlam_diff_cont.mono hS_sub).comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, ht_cc⟩
      have hK_x : ContinuousOn (fun x ↦ K x t) B :=
        (hK_cont_tx.mono hS_sub).comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, ht_cc⟩
      exact (continuousOn_const.mul ((((hdt_x.sub (continuousOn_const.mul hlam_x)).add hdiff_x).add
        ((((hlam_x.mul continuousOn_const).mul continuousOn_const).mul
          (hK_x.rpow_const fun x hx ↦ Or.inl (hK_pos x (hφ_sub hx) t ht_cc).ne')))).sub
        (continuousOn_const.mul hlam_x))).mul (φ.continuous.continuousOn.mul continuousOn_const)
    have hint_green : Integrable (fun x ↦
        (Real.exp (-ρ * t) * ψ t) *
          (lam x t * spatialDiffusion d (fun y _ ↦ φ y) x 0 -
            φ x * spatialDiffusion d (fun y _ ↦ lam y t) x 0)) (volume.restrict D.interiorSet) :=
      (integrableOn_mul_spatialDiffusion_sub hΩ hD hd hφ_cd2 (hlam_cd t ht)).const_mul _
    have hint_sub : Integrable (fun x ↦ R_x x - ibp t x) (volume.restrict D.interiorSet) :=
      hint_R_x.sub hint_ibp_x
    rw [← integral_mul_const, ← integral_sub hint_R_x hint_ibp_x]
    have hgreen_scaled : ∫ x in D.interiorSet,
        (Real.exp (-ρ * t) * ψ t) *
          (lam x t * spatialDiffusion d (fun y _ ↦ φ y) x 0 -
            φ x * spatialDiffusion d (fun y _ ↦ lam y t) x 0) = 0 := by
      rw [integral_const_mul, hgreen, mul_zero]
    rw [← add_zero (∫ x in D.interiorSet, (R_x x - ibp t x)), ← hgreen_scaled,
      ← integral_add hint_sub hint_green]
    refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
    have hC_elim : eliminatedConsumption d A δK α K x t = C x t := by
      have hdK := hK_deriv x hx t ht
      simp only [eliminatedConsumption_apply, hdK.deriv, ramseyNetProduction_apply]; ring
    have hd_h : deriv (fun s ↦ φ x * ψ s) t = φ x * deriv ψ t :=
      ((hψ.differentiable one_ne_zero t).hasDerivAt.const_mul (φ x)).deriv
    have hsd_h : spatialDiffusion d (fun y s ↦ φ y * ψ s) x t =
        ψ t * spatialDiffusion d (fun y _ ↦ φ y) x 0 := by
      have h1 := spatialDiffusion_const_mul hd hφ_cd2 (ψ t) x
      have hfun : (fun y ↦ φ y * ψ t) = fun y ↦ ψ t * φ y := by ext y; ring
      simp only [spatialDiffusion_apply, fderivDivergence_apply, spatialDiffusionFlux_apply,
        spatialGradient_def] at h1 ⊢
      rw [hfun, h1]
    have hsd_lam : spatialDiffusion d (fun y _ ↦ lam y t) x 0 = spatialDiffusion d lam x t := by
      simp only [spatialDiffusion_apply, fderivDivergence_apply, spatialDiffusionFlux_apply,
        spatialGradient_def]
    rw [hC_elim, hd_h, hsd_h, hsd_lam]
    dsimp [R_x, ibp, lam]; ring
  have hint_R_t : IntervalIntegrable (fun t ↦
      ∫ x in D.interiorSet,
        Real.exp (-ρ * t) *
          (deriv (fun s ↦ lam x s) t - ρ * lam x t + spatialDiffusion d lam x t +
            lam x t * α * A * (K x t) ^ (α - 1) - δK * lam x t) *
          (φ x * ψ t)) volume 0 T := by
    let G : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦
      Real.exp (-ρ * p.1) *
        (deriv (fun s ↦ lam p.2 s) p.1 - ρ * lam p.2 p.1 + spatialDiffusion d lam p.2 p.1 +
          lam p.2 p.1 * α * A * (K p.2 p.1) ^ (α - 1) - δK * lam p.2 p.1) *
        (φ p.2 * ψ p.1)
    have hG_cont : ContinuousOn G (Icc 0 T ×ˢ B) := by
      have hswap : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (p.2, p.1))
          (Icc 0 T ×ˢ B) := continuousOn_snd.prodMk continuousOn_fst
      have hlam_p := (hlam_cont_tx.mono hS_sub).comp hswap fun p hp ↦ ⟨hp.2, hp.1⟩
      have hdt_p := (hlam_dt_cont.mono hS_sub).comp hswap fun p hp ↦ ⟨hp.2, hp.1⟩
      have hdiff_p := (hlam_diff_cont.mono hS_sub).comp hswap fun p hp ↦ ⟨hp.2, hp.1⟩
      have hK_p := (hK_cont_tx.mono hS_sub).comp hswap fun p hp ↦ ⟨hp.2, hp.1⟩
      exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.comp
        continuousOn_fst fun _ _ ↦ mem_univ _).mul
        ((((hdt_p.sub (continuousOn_const.mul hlam_p)).add hdiff_p).add
          ((((hlam_p.mul continuousOn_const).mul continuousOn_const).mul
            (hK_p.rpow_const fun p hp ↦ Or.inl (hK_pos p.2 (hφ_sub hp.2) p.1 hp.1).ne')))).sub
          (continuousOn_const.mul hlam_p))).mul
        ((φ.continuous.continuousOn.comp continuousOn_snd fun _ _ ↦ mem_univ _).mul
          (hψ.continuous.continuousOn.comp continuousOn_fst fun _ _ ↦ mem_univ _))
    obtain ⟨MG, hMG⟩ :=
      (isCompact_Icc.prod (isCompact_closedBall x₀ φ.rOut)).exists_bound_of_continuousOn hG_cont
    have hcont_G : ContinuousOn (fun t ↦ ∫ x in B, G (t, x)) (Icc 0 T) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_of_dominated (bound := fun _ ↦ max MG 0) ?_ ?_
        (integrableOn_const MeasureTheory.measure_closedBall_lt_top.ne) ?_
      · rintro ⟨t, ht⟩
        exact (hG_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun x hx ↦ ⟨ht, hx⟩).aestronglyMeasurable Metric.isClosed_closedBall.measurableSet
      · rintro ⟨t, ht⟩
        rw [ae_restrict_iff' Metric.isClosed_closedBall.measurableSet]
        exact Eventually.of_forall fun x hx ↦ (hMG (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)
      · rw [ae_restrict_iff' Metric.isClosed_closedBall.measurableSet]
        exact Eventually.of_forall fun x hx ↦
          continuousOn_iff_continuous_domRestrict.mp
            (hG_cont.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hx⟩)
    refine (hcont_G.intervalIntegrable_of_Icc hT.le).congr fun t _ ↦ ?_
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hφ_sub fun x hx ↦ by
      simp [G, φ.zero_of_le_dist (le_of_lt (not_le.mp hx.2))]).symm
  have hint_ibp_t : IntervalIntegrable (fun t ↦ ∫ x in D.interiorSet, ibp t x) volume 0 T := by
    rw [intervalIntegrable_iff]
    exact hibp_prod.integral_prod_left
  have houter :
      (∫ t in (0 : ℝ)..T,
        (∫ x in D.interiorSet,
          deriv U (eliminatedConsumption d A δK α K x t) *
            (-deriv (fun s ↦ φ x * ψ s) t + spatialDiffusion d (fun y s ↦ φ y * ψ s) x t +
              α * A * (K x t) ^ (α - 1) * (φ x * ψ t) - δK * (φ x * ψ t))) * Real.exp (-ρ * t)) =
      (∫ t in (0 : ℝ)..T,
        ∫ x in D.interiorSet,
          Real.exp (-ρ * t) *
            (deriv (fun s ↦ lam x s) t - ρ * lam x t + spatialDiffusion d lam x t +
              lam x t * α * A * (K x t) ^ (α - 1) - δK * lam x t) *
            (φ x * ψ t)) -
      ∫ t in (0 : ℝ)..T, ∫ x in D.interiorSet, ibp t x := by
    rw [← intervalIntegral.integral_sub hint_R_t hint_ibp_t]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ t ∂volume, t ≠ T by rw [ae_iff]; simp] with t htT ht_uIoc
    rw [uIoc_of_le hT.le] at ht_uIoc
    exact hspatial_rel t ⟨ht_uIoc.1, lt_of_le_of_ne ht_uIoc.2 htT⟩
  have hint_term1 : IntegrableOn (fun x ↦ Θ * (φ x * ψ T)) D.interiorSet :=
    integrableOn_of_support_subset_closedBall (x₀ := x₀) (r := φ.rOut)
      (continuous_const.mul (φ.continuous.mul continuous_const)).continuousOn
      fun x hx ↦ by simp [φ.zero_of_le_dist (le_of_lt (not_le.mp hx))]
  have hint_term2 : IntegrableOn (fun x ↦ Real.exp (-ρ * T) * lam x T * (φ x * ψ T))
      D.interiorSet :=
    integrableOn_of_support_subset_closedBall
      ((continuousOn_const.mul
        ((hlam_cont_tx.mono hS_sub).comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, right_mem_Icc.mpr hT.le⟩)).mul
        (φ.continuous.continuousOn.mul continuousOn_const))
      fun x hx ↦ by simp [φ.zero_of_le_dist (le_of_lt (not_le.mp hx))]
  have hterm_comb : Θ * (∫ x in D.interiorSet, φ x * ψ T) -
      ∫ x in D.interiorSet, Real.exp (-ρ * T) * lam x T * (φ x * ψ T) =
      ∫ x in D.interiorSet, (Θ - Real.exp (-ρ * T) * lam x T) * (φ x * ψ T) := by
    rw [← integral_const_mul, ← integral_sub hint_term1 hint_term2]
    refine setIntegral_congr_fun hΩ fun x _ ↦ by ring
  rw [reducedGateauxDeriv_def, houter, hibp_swap]
  linarith [hterm_comb]

/-- **Proposition 2 (Section 4, L346--361, Pontryagin Necessity — Costate PDE & Transversality)**:
If `(C, K)` is a smooth interior maximizer of `modelIScalarizedObjective D T ρ U Θ` over positive
solutions of the Ramsey spatial Neumann PDE on an open Gauss--Green domain `D`, then the
current-value
costate $\lambda(x, t) = U'(C(x, t))$ necessarily satisfies:
1. the repaired current-value costate PDE with $+\delta_K \lambda$ damping on
   $\Omega \times (0, T)$,
2. the marginal-utility condition $U'(C(x, t)) = \lambda(x, t)$ on $\Omega \times (0, T)$, and
3. the repaired terminal transversality condition $\lambda(x, T) = e^{\rho T}\Theta$ on $\Omega$. -/
theorem costatePDE_and_transversality_of_isMaxOn_modelIScalarizedObjective
    {D : GaussGreenBundle n} (hΩ_open : IsOpen D.interiorSet)
    (hD : IsGaussGreenBoundaryDomain D.interiorSet D)
    {T ρ : ℝ} (hT : 0 < T)
    {d : EuclideanSpace ℝ (Fin n) → ℝ} (hd : ContDiff ℝ 1 d)
    {U : ℝ → ℝ} (hU : ContDiffOn ℝ 1 U (Ioi 0))
    {A δK α Θ : ℝ} {K₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {K C : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hfeas : IsParabolicNeumannSolution D T d (ramseyNetProduction A δK α) K₀ K C)
    (hK_cont_tx : ContinuousOn (Function.uncurry K) (D.interiorSet ×ˢ Icc 0 T))
    (hC_cont_tx : ContinuousOn (Function.uncurry C) (D.interiorSet ×ˢ Icc 0 T))
    (hK_pos : ∀ x ∈ D.interiorSet, ∀ t ∈ Icc 0 T, 0 < K x t)
    (hC_pos : ∀ x ∈ D.interiorSet, ∀ t ∈ Icc 0 T, 0 < C x t)
    (hlam_cd : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ deriv U (C x t)))
    (hlam_diff_t : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T,
      DifferentiableAt ℝ (fun s ↦ deriv U (C x s)) t)
    (hlam_dt_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (fun s ↦ deriv U (C p.1 s)) p.2)
      (D.interiorSet ×ˢ Icc 0 T))
    (hlam_diff_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        spatialDiffusion d (fun y s ↦ deriv U (C y s)) p.1 p.2)
      (D.interiorSet ×ˢ Icc 0 T))
    (hint_U : ∀ t ∈ Ioo 0 T, IntegrableOn (fun x ↦ U (C x t)) D.interiorSet)
    (hint_J1 : IntervalIntegrable
      (fun t ↦ (∫ x in D.interiorSet, U (C x t)) * Real.exp (-ρ * t)) volume 0 T)
    (hint_KT : IntegrableOn (fun x ↦ K x T) D.interiorSet)
    (hmax : ∀ C' K',
      IsAdmissibleModelICompetitor D T ρ d U A δK α K₀ K K' C' →
      modelIScalarizedObjective D T ρ U Θ (C', K') ≤
        modelIScalarizedObjective D T ρ U Θ (C, K)) :
    let lam : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦ deriv U (C x t)
    (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ lam x s)
        (ρ * lam x t - spatialDiffusion d lam x t -
          lam x t * α * A * (K x t) ^ (α - 1) + δK * lam x t) t) ∧
    (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, HasDerivAt U (lam x t) (C x t)) ∧
    (∀ x ∈ D.interiorSet, lam x T = Real.exp (ρ * T) * Θ) := by
  intro lam
  have hU'_cont : ContinuousOn (deriv U) (Ioi 0) :=
    hU.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hlam_cont_tx : ContinuousOn (Function.uncurry lam) (D.interiorSet ×ˢ Icc 0 T) :=
    hU'_cont.comp hC_cont_tx fun p hp ↦ hC_pos p.1 hp.1 p.2 hp.2
  let res : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦
    Real.exp (-ρ * t) *
      (deriv (fun s ↦ lam x s) t - ρ * lam x t + spatialDiffusion d lam x t +
        lam x t * α * A * (K x t) ^ (α - 1) - δK * lam x t)
  have hres_cont : ContinuousOn (Function.uncurry res) (D.interiorSet ×ˢ Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.comp
      continuousOn_snd fun _ _ ↦ mem_univ _).mul
      ((((hlam_dt_cont.sub (continuousOn_const.mul hlam_cont_tx)).add hlam_diff_cont).add
        ((((hlam_cont_tx.mul continuousOn_const).mul continuousOn_const).mul
          (hK_cont_tx.rpow_const fun p hp ↦ Or.inl (hK_pos p.1 hp.1 p.2 hp.2).ne')))).sub
        (continuousOn_const.mul hlam_cont_tx))
  -- Step 1: Interior costate PDE residual vanishes on Ω × (0, T).
  have hres_zero : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, res x t = 0 := by
    intro x₀ hx₀ t₀ ht₀
    have hspatial_zero : ∀ t ∈ Ioo 0 T,
        ∀ (x₁ : EuclideanSpace ℝ (Fin n)) (φ : ContDiffBump x₁),
          Metric.closedBall x₁ φ.rOut ⊆ D.interiorSet →
          ∫ x in D.interiorSet, res x t * φ x = 0 := by
      intro t ht x₁ φ hφ_sub
      let g : ℝ → ℝ := fun s ↦ ∫ x in D.interiorSet, res x s * φ x
      have hg_cont : ContinuousOn g (Ioo 0 T) := by
        let B := Metric.closedBall x₁ φ.rOut
        have hS_sub : B ×ˢ Icc 0 T ⊆ D.interiorSet ×ˢ Icc 0 T := prod_mono hφ_sub subset_rfl
        have hrf : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ res p.1 p.2 * φ p.1)
            (B ×ˢ Icc 0 T) :=
          (hres_cont.mono hS_sub).mul (φ.continuous.continuousOn.comp continuousOn_fst
            fun _ _ ↦ mem_univ _)
        obtain ⟨M, hM⟩ :=
          ((isCompact_closedBall x₁ φ.rOut).prod isCompact_Icc).exists_bound_of_continuousOn hrf
        have hcongr : EqOn g (fun s ↦ ∫ x in B, res x s * φ x) (Icc 0 T) := fun s _ ↦ by
          dsimp only [g]
          exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ_open.measurableSet hφ_sub
            fun x hx ↦ by simp [φ.zero_of_le_dist (le_of_lt (not_le.mp hx.2))]
        have hcont_B : ContinuousOn (fun s ↦ ∫ x in B, res x s * φ x) (Icc 0 T) := by
          rw [continuousOn_iff_continuous_domRestrict]
          refine continuous_of_dominated (bound := fun _ ↦ max M 0) ?_ ?_
            (integrableOn_const MeasureTheory.measure_closedBall_lt_top.ne) ?_
          · rintro ⟨s, hs⟩
            exact (hrf.comp (continuousOn_id.prodMk continuousOn_const)
              fun x hx ↦ ⟨hx, hs⟩).aestronglyMeasurable Metric.isClosed_closedBall.measurableSet
          · rintro ⟨s, hs⟩
            rw [ae_restrict_iff' Metric.isClosed_closedBall.measurableSet]
            exact Eventually.of_forall fun x hx ↦ (hM (x, s) ⟨hx, hs⟩).trans (le_max_left _ _)
          · rw [ae_restrict_iff' Metric.isClosed_closedBall.measurableSet]
            exact Eventually.of_forall fun x hx ↦
              continuousOn_iff_continuous_domRestrict.mp
                (hrf.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hx, hs⟩)
        exact (hcont_B.congr fun s hs ↦ hcongr hs).mono Ioo_subset_Icc_self
      refine eq_zero_of_integral_bump_eq_zero isOpen_Ioo hg_cont (fun t₁ ψ hψ_sub ↦ ?_) t ht
      have hψ0 : ψ 0 = 0 := ψ.zero_of_le_dist (le_of_lt (not_le.mp fun hm ↦ (hψ_sub hm).1.ne rfl))
      have hψT : ψ T = 0 := ψ.zero_of_le_dist (le_of_lt (not_le.mp fun hm ↦ (hψ_sub hm).2.ne rfl))
      have hgat0 := reducedGateauxDeriv_product_eq_zero_of_isMax hΩ_open hT hd hU hfeas
        hK_cont_tx hC_cont_tx hK_pos hC_pos hint_U hint_J1 hint_KT hmax φ hφ_sub ψ.contDiff hψ0
      have hibp := reducedGateauxDeriv_product_eq_ibp (ρ := ρ) (Θ := Θ) hΩ_open hD hT hd hU hfeas
        hK_cont_tx hC_cont_tx hK_pos hC_pos hlam_cd hlam_diff_t hlam_dt_cont hlam_diff_cont φ hφ_sub
        ψ.contDiff hψ0
      rw [hgat0, hψT] at hibp
      simp only [mul_zero, integral_zero, add_zero] at hibp
      have hrew : (∫ s in Ioo 0 T, g s * ψ s) =
          ∫ s in (0 : ℝ)..T, ∫ x in D.interiorSet, res x s * (φ x * ψ s) := by
        rw [intervalIntegral.integral_of_le hT.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        dsimp [g]; rw [← integral_mul_const]
        refine setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ by ring
      rw [hrew, ← hibp]
    refine eq_zero_of_integral_bump_eq_zero hΩ_open
      (hres_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, Ioo_subset_Icc_self ht₀⟩)
      (hspatial_zero t₀ ht₀) x₀ hx₀
  -- Step 2: Terminal transversality λ(x, T) = exp(ρ T) Θ on Ω.
  have htrans : ∀ x ∈ D.interiorSet, Θ - Real.exp (-ρ * T) * lam x T = 0 := by
    refine eq_zero_of_integral_bump_eq_zero hΩ_open
      (continuousOn_const.sub (continuousOn_const.mul
        (hlam_cont_tx.comp (continuousOn_id.prodMk continuousOn_const)
          fun x hx ↦ ⟨hx, right_mem_Icc.mpr hT.le⟩))) ?_
    intro x₁ φ hφ_sub
    have hgat0 := reducedGateauxDeriv_product_eq_zero_of_isMax hΩ_open hT hd hU hfeas
      hK_cont_tx hC_cont_tx hK_pos hC_pos hint_U hint_J1 hint_KT hmax φ hφ_sub
      (contDiff_id : ContDiff ℝ 1 (id : ℝ → ℝ)) rfl
    have hibp := reducedGateauxDeriv_product_eq_ibp (ρ := ρ) (Θ := Θ) hΩ_open hD hT hd hU hfeas
      hK_cont_tx hC_cont_tx hK_pos hC_pos hlam_cd hlam_diff_t hlam_dt_cont hlam_diff_cont φ hφ_sub
      (contDiff_id : ContDiff ℝ 1 (id : ℝ → ℝ)) rfl
    rw [hgat0] at hibp
    have hbulk0 : (∫ t in (0 : ℝ)..T,
        ∫ x in D.interiorSet, res x t * (φ x * t)) = 0 := by
      rw [intervalIntegral.integral_of_le hT.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rw [hres_zero x hx t ht, zero_mul]
    dsimp only [id_eq] at hibp
    have hterm_eq : (∫ x in D.interiorSet, (Θ - Real.exp (-ρ * T) * lam x T) * (φ x * T)) =
        T * ∫ x in D.interiorSet, (Θ - Real.exp (-ρ * T) * lam x T) * φ x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ by ring
    have hTmul0 : T * ∫ x in D.interiorSet, (Θ - Real.exp (-ρ * T) * lam x T) * φ x = 0 := by
      linarith [hibp, hbulk0, hterm_eq]
    exact (mul_eq_zero.mp hTmul0).resolve_left hT.ne'
  refine ⟨fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_, fun x hx ↦ ?_⟩
  · have h0 := hres_zero x hx t ht
    have hlin : deriv (fun s ↦ lam x s) t - ρ * lam x t + spatialDiffusion d lam x t +
        lam x t * α * A * (K x t) ^ (α - 1) - δK * lam x t = 0 :=
      (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'
    have hd_lam := (hlam_diff_t x hx t ht).hasDerivAt
    convert hd_lam using 1; linarith
  · exact ((hU.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioi.mem_nhds (hC_pos x hx t (Ioo_subset_Icc_self ht)))).hasDerivAt
  · have h0 := htrans x hx
    have hmul : Real.exp (ρ * T) * (Real.exp (-ρ * T) * lam x T) = Real.exp (ρ * T) * Θ := by
      congr 1; linarith
    have hcancel : Real.exp (ρ * T) * Real.exp (-ρ * T) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      lam x T = (Real.exp (ρ * T) * Real.exp (-ρ * T)) * lam x T := by rw [hcancel, one_mul]
      _ = Real.exp (ρ * T) * (Real.exp (-ρ * T) * lam x T) := by ring
      _ = Real.exp (ρ * T) * Θ := hmul

/-- **Proposition 2 (Section 4, L346--361, Full Necessity for `IsCurrentHamiltonianSystem`)**:
Under the classical smoothness and interior maximality assumptions of
`costatePDE_and_transversality_of_isMaxOn_modelIScalarizedObjective`, if the current-value
costate $\lambda(x, t) = U'(C(x, t))$ also satisfies the homogeneous Neumann boundary condition
$d(x)\langle \nabla_x \lambda(x, t), \nu(x)\rangle = 0$ on $\partial\Omega$, then
`(K, C, fun x t ↦ deriv U (C x t))` solves the repaired current-value Hamiltonian system
`IsCurrentHamiltonianSystem`. -/
theorem isCurrentHamiltonianSystem_of_isMaxOn_modelIScalarizedObjective
    {D : GaussGreenBundle n} (hΩ_open : IsOpen D.interiorSet)
    (hD : IsGaussGreenBoundaryDomain D.interiorSet D)
    {T ρ : ℝ} (hT : 0 < T)
    {d : EuclideanSpace ℝ (Fin n) → ℝ} (hd : ContDiff ℝ 1 d)
    {U : ℝ → ℝ} (hU : ContDiffOn ℝ 1 U (Ioi 0))
    {A δK α Θ : ℝ} {K₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {K C : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hfeas : IsParabolicNeumannSolution D T d (ramseyNetProduction A δK α) K₀ K C)
    (hK_cont_tx : ContinuousOn (Function.uncurry K) (D.interiorSet ×ˢ Icc 0 T))
    (hC_cont_tx : ContinuousOn (Function.uncurry C) (D.interiorSet ×ˢ Icc 0 T))
    (hK_pos : ∀ x ∈ D.interiorSet, ∀ t ∈ Icc 0 T, 0 < K x t)
    (hC_pos : ∀ x ∈ D.interiorSet, ∀ t ∈ Icc 0 T, 0 < C x t)
    (hlam_cd : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ deriv U (C x t)))
    (hlam_diff_t : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T,
      DifferentiableAt ℝ (fun s ↦ deriv U (C x s)) t)
    (hlam_dt_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (fun s ↦ deriv U (C p.1 s)) p.2)
      (D.interiorSet ×ˢ Icc 0 T))
    (hlam_diff_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        spatialDiffusion d (fun y s ↦ deriv U (C y s)) p.1 p.2)
      (D.interiorSet ×ˢ Icc 0 T))
    (hlam_neu : ∀ t ∈ Ioo 0 T, ∀ x ∈ frontier D.interiorSet,
      ⟪spatialDiffusionFlux d (fun y s ↦ deriv U (C y s)) t x, D.outwardNormal x⟫_ℝ = 0)
    (hint_U : ∀ t ∈ Ioo 0 T, IntegrableOn (fun x ↦ U (C x t)) D.interiorSet)
    (hint_J1 : IntervalIntegrable
      (fun t ↦ (∫ x in D.interiorSet, U (C x t)) * Real.exp (-ρ * t)) volume 0 T)
    (hint_KT : IntegrableOn (fun x ↦ K x T) D.interiorSet)
    (hmax : ∀ C' K',
      IsAdmissibleModelICompetitor D T ρ d U A δK α K₀ K K' C' →
      modelIScalarizedObjective D T ρ U Θ (C', K') ≤
        modelIScalarizedObjective D T ρ U Θ (C, K)) :
    IsCurrentHamiltonianSystem D T ρ d U A δK α Θ K₀ K C (fun x t ↦ deriv U (C x t)) := by
  obtain ⟨hpde, hUderiv, htrans⟩ :=
    costatePDE_and_transversality_of_isMaxOn_modelIScalarizedObjective hΩ_open hD hT hd hU
      hfeas hK_cont_tx hC_cont_tx hK_pos hC_pos hlam_cd hlam_diff_t hlam_dt_cont hlam_diff_cont
      hint_U hint_J1 hint_KT hmax
  have hU'_cont : ContinuousOn (deriv U) (Ioi 0) :=
    hU.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  rw [isCurrentHamiltonianSystem_def]
  refine ⟨hfeas, hlam_cd, fun x hx ↦ ?_, hpde, hUderiv, hlam_neu, htrans⟩
  exact hU'_cont.comp
    (hC_cont_tx.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hx, ht⟩)
    fun t ht ↦ hC_pos x hx t ht

end RamseyHamiltonianNecessity

end Papers.arxiv_1911_08247
