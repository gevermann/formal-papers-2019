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

public import Papers.arxiv_1911_08247.SpatialModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hamiltonian Optimality Conditions and Ascent Algorithm

This module formalizes Section 4 of Kunze, La Torre, and Marsiglio (`arXiv:1911.08247v1`): the
Ramsey-type spatial macroeconomic model, Green's second identity for variable-diffusivity Neumann
operators, the Pontryagin current-value Hamiltonian optimality system (Proposition 2 sufficiency;
the companion necessity direction is proved in `Papers.arxiv_1911_08247.HamiltonianNecessity`),
the control-eliminated functional with its Gateaux directional derivative, the monotone ascent
theorem for the iterative algorithm (Proposition 3), and the Section 4 numerical benchmark
specification.

## Main declarations

* `Papers.arxiv_1911_08247.ramseyNetProduction`: Ramsey net capital production
  $f(K, C) = A K^\alpha - \delta_K K - C$.
* `Papers.arxiv_1911_08247.currentHamiltonian`: current-value Hamiltonian
  $H(x, t, C, K, \lambda) = U(C) + \lambda(\nabla \cdot (d(x)\nabla_x K) + A K^\alpha -
  \delta_K K - C)$.
* `Papers.arxiv_1911_08247.integral_mul_spatialDiffusion_sub_eq_zero`,
  `Papers.arxiv_1911_08247.integral_mul_spatialDiffusion_sub_eq_zero_of_eq_zero_on_frontier`:
  Green's second identity
  $\int_\Omega (v\,\nabla \cdot (d\nabla u) - u\,\nabla \cdot (d\nabla v))\,dx = 0$ under
  homogeneous Neumann or vanishing-trace boundary conditions.
* `Papers.arxiv_1911_08247.IsCurrentHamiltonianSystem`,
  `Papers.arxiv_1911_08247.isMaxOn_modelIScalarizedObjective_of_isCurrentHamiltonianSystem`:
  Proposition 2 establishing global sufficiency of solutions to the Pontryagin Hamiltonian system
  under concavity of $U$ and $K \mapsto A K^\alpha$ (with corrected costate damping sign
  $+\delta_K \lambda$ and terminal transversality $\lambda(x, T) = e^{\rho T}\Theta$).
* `Papers.arxiv_1911_08247.eliminatedConsumption`,
  `Papers.arxiv_1911_08247.reducedObjective`,
  `Papers.arxiv_1911_08247.reducedGateauxDeriv`,
  `Papers.arxiv_1911_08247.IsAscentDirection`,
  `Papers.arxiv_1911_08247.reducedGateauxDeriv_eq_mul_volume`,
  `Papers.arxiv_1911_08247.exists_pos_step_reducedObjective_ge`: control-eliminated functional
  (Eq. (14)), directional derivative $J'(K_n; h) = T\,\mathrm{vol}(\Omega)$, and Proposition 3
  monotone ascent for small step sizes $\delta > 0$.
* `Papers.arxiv_1911_08247.benchmarkUtility`,
  `Papers.arxiv_1911_08247.benchmarkDiffusivity`,
  `Papers.arxiv_1911_08247.benchmarkInitialCapital`: Section 4 benchmark model functions and
  concavity/positivity properties.

## Source correspondence

Corresponds to `MOPGP_Kunze_LaTorre_Marsiglio_19_11_2019_Final.tex`:
* Section 4 (Eqs. (14)--(15), L310--343) — `ramseyNetProduction`, `currentHamiltonian`.
* Section 4, Proposition 2 (L346--361) — `integral_mul_spatialDiffusion_sub_eq_zero`,
  `IsCurrentHamiltonianSystem`,
  `isMaxOn_modelIScalarizedObjective_of_isCurrentHamiltonianSystem` (necessity in
  `HamiltonianNecessity.lean`).
* Section 4, Proposition 3 (L364--419) — `eliminatedConsumption`, `reducedObjective`,
  `reducedGateauxDeriv`, `IsAscentDirection`, `reducedGateauxDeriv_eq_mul_volume`,
  `exists_pos_step_reducedObjective_ge`.
* Section 4 numerical parametrization (L421--435) — `benchmarkUtility`, `benchmarkDiffusivity`,
  `benchmarkInitialCapital`.

## Formalization notes

* In Proposition 2 (L352), the source writes $-\delta_K \lambda$ instead of $+\delta_K \lambda$
  in the current-value costate PDE $\partial_t \lambda = \rho \lambda - \nabla \cdot
  (d\nabla\lambda) - \lambda \alpha A K^{\alpha - 1} + \delta_K \lambda$, and in L356 writes
  $\lambda(x, T) = \Theta$ instead of $\lambda(x, T) = e^{\rho T}\Theta$. Also sufficiency
  requires concavity of $K \mapsto A K^\alpha$ ($0 < \alpha \le 1$, $A \ge 0$). See `README.md`
  (`## Formalization Notes`).
* In the directional derivative formula (L382) and ascent PDE (L390), the source writes
  $A h^\alpha$ in place of the Gateaux derivative $\alpha A K^{\alpha - 1} h$ (which agrees
  with $A h^\alpha$ when $\alpha = 1$), and at L394 prints $d(x)\,\partial K/\partial n = 0$
  for $d(x)\,\partial h/\partial n = 0$.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace Papers.arxiv_1911_08247

section TangentInequality

private lemma concaveOn_sub_le_mul {S : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ S f)
    {x y f' : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hderiv : HasDerivAt f f' x) :
    f y - f x ≤ f' * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hslope := hf.neg.le_slope_of_hasDerivAt hx hy hxy hderiv.neg
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hslope
    simp only [Pi.neg_apply] at hslope
    linarith
  · simp
  · have hslope := hf.neg.slope_le_of_hasDerivAt hy hx hyx hderiv.neg
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hyx)] at hslope
    simp only [Pi.neg_apply] at hslope
    linarith

private lemma rpow_sub_le_mul {A α K K' : ℝ} (hA : 0 ≤ A) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hK : 0 < K) (hK' : 0 < K') :
    A * K' ^ α - A * K ^ α ≤ α * A * K ^ (α - 1) * (K' - K) := by
  have hconc : ConcaveOn ℝ (Ici 0) (fun r : ℝ ↦ A * r ^ α) :=
    (Real.concaveOn_rpow hα0.le hα1).smul hA
  have hderiv : HasDerivAt (fun r : ℝ ↦ A * r ^ α) (A * (α * K ^ (α - 1))) K :=
    (Real.hasDerivAt_rpow_const (Or.inl hK.ne')).const_mul A
  have hineq := concaveOn_sub_le_mul hconc (le_of_lt hK) (le_of_lt hK') hderiv
  linarith [show A * (α * K ^ (α - 1)) * (K' - K) = α * A * K ^ (α - 1) * (K' - K) by ring]

end TangentInequality

section RamseyHamiltonian

variable {n : ℕ}

/-- Ramsey net capital production function
$f(K, C) = A K^\alpha - \delta_K K - C$ (`\eqref{eq_system1}`, L319). -/
def ramseyNetProduction (A δK α K C : ℝ) : ℝ :=
  A * K ^ α - δK * K - C

/-- Pointwise evaluation of `ramseyNetProduction`. -/
@[simp, grind =]
theorem ramseyNetProduction_apply (A δK α K C : ℝ) :
    ramseyNetProduction A δK α K C = A * K ^ α - δK * K - C := by
  unfold ramseyNetProduction; rfl

/-- Current-value Hamiltonian (Section 4, L342):
$H(x, t, C, K, \lambda) = U(C) + \lambda(\nabla \cdot (d(x)\nabla_x K(x, t)) + A K(x, t)^\alpha -
\delta_K K(x, t) - C)$. -/
def currentHamiltonian (d : EuclideanSpace ℝ (Fin n) → ℝ) (U : ℝ → ℝ)
    (A δK α : ℝ) (K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t C lam : ℝ) : ℝ :=
  U C + lam * (spatialDiffusion d K x t + ramseyNetProduction A δK α (K x t) C)

/-- Pointwise evaluation of `currentHamiltonian`. -/
@[simp, grind =]
theorem currentHamiltonian_apply (d : EuclideanSpace ℝ (Fin n) → ℝ) (U : ℝ → ℝ)
    (A δK α : ℝ) (K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t C lam : ℝ) :
    currentHamiltonian d U A δK α K x t C lam =
      U C + lam * (spatialDiffusion d K x t + ramseyNetProduction A δK α (K x t) C) := by
  unfold currentHamiltonian; rfl

private lemma fderivDivergence_skew_flux {d : EuclideanSpace ℝ (Fin n) → ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hd : ContDiff ℝ 1 d) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderivDivergence
      (fun y ↦ v y • spatialDiffusionFlux d (fun z _ ↦ u z) 0 y -
        u y • spatialDiffusionFlux d (fun z _ ↦ v z) 0 y) x =
    v x * spatialDiffusion d (fun y _ ↦ u y) x 0 -
      u x * spatialDiffusion d (fun y _ ↦ v y) x 0 := by
  let Gu := spatialDiffusionFlux d (fun y _ ↦ u y) 0
  let Gv := spatialDiffusionFlux d (fun y _ ↦ v y) 0
  have hGu_cd : ContDiff ℝ 1 Gu := contDiff_spatialDiffusionFlux hd hu
  have hGv_cd : ContDiff ℝ 1 Gv := contDiff_spatialDiffusionFlux hd hv
  let W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ v y • Gu y - u y • Gv y
  change fderivDivergence W x = _
  simp only [fderivDivergence_apply, spatialDiffusion_apply, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have hv_diff : DifferentiableAt ℝ v x := (hv.differentiable (by decide)).differentiableAt
  have hu_diff : DifferentiableAt ℝ u x := (hu.differentiable (by decide)).differentiableAt
  have hGu_j : DifferentiableAt ℝ (fun y ↦ Gu y j) x :=
    (((pj.contDiff (n := (1 : WithTop ℕ∞))).comp hGu_cd).differentiable
      one_ne_zero).differentiableAt
  have hGv_j : DifferentiableAt ℝ (fun y ↦ Gv y j) x :=
    (((pj.contDiff (n := (1 : WithTop ℕ∞))).comp hGv_cd).differentiable
      one_ne_zero).differentiableAt
  have hWj_eq : (fun y ↦ W y j) = (v * fun y ↦ Gu y j) - (u * fun y ↦ Gv y j) := by
    ext y; simp [W]
  have hderiv := ((hv_diff.hasFDerivAt.mul hGu_j.hasFDerivAt).sub
    (hu_diff.hasFDerivAt.mul hGv_j.hasFDerivAt)).fderiv
  have hWj_fderiv : fderiv ℝ (fun y ↦ W y j) x ej =
      (fderiv ℝ v x ej * Gu x j + v x * fderiv ℝ (fun y ↦ Gu y j) x ej) -
        (fderiv ℝ u x ej * Gv x j + u x * fderiv ℝ (fun y ↦ Gv y j) x ej) := by
    rw [hWj_eq, hderiv]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  have hGu_x : Gu x j = d x * fderiv ℝ u x ej := by
    have h1 : Gu x j = ⟪Gu x, ej⟫_ℝ := by simp [ej, EuclideanSpace.inner_single_right]
    rw [h1]; simp [Gu, inner_smul_left]
  have hGv_x : Gv x j = d x * fderiv ℝ v x ej := by
    have h1 : Gv x j = ⟪Gv x, ej⟫_ℝ := by simp [ej, EuclideanSpace.inner_single_right]
    rw [h1]; simp [Gv, inner_smul_left]
  rw [hWj_fderiv, hGu_x, hGv_x]
  ring

private lemma gaussGreen_skew_flux {D : GaussGreenBundle n}
    (hΩ : MeasurableSet D.interiorSet)
    (hD : IsGaussGreenBoundaryDomain D.interiorSet D)
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hd : ContDiff ℝ 1 d) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    IntegrableOn
      (fun x ↦ v x * spatialDiffusion d (fun y _ ↦ u y) x 0 -
        u x * spatialDiffusion d (fun y _ ↦ v y) x 0)
      D.interiorSet ∧
    (∫ x in D.interiorSet,
      (v x * spatialDiffusion d (fun y _ ↦ u y) x 0 -
        u x * spatialDiffusion d (fun y _ ↦ v y) x 0)) =
      ∫ x in frontier D.interiorSet,
        (v x * ⟪spatialDiffusionFlux d (fun y _ ↦ u y) 0 x, D.outwardNormal x⟫_ℝ -
          u x * ⟪spatialDiffusionFlux d (fun y _ ↦ v y) 0 x, D.outwardNormal x⟫_ℝ)
        ∂D.boundaryMeasure := by
  let W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ v x • spatialDiffusionFlux d (fun y _ ↦ u y) 0 x -
      u x • spatialDiffusionFlux d (fun y _ ↦ v y) 0 x
  have hW_cd : ContDiff ℝ 1 W :=
    ((hv.of_le one_le_two).smul (contDiff_spatialDiffusionFlux hd hu)).sub
      ((hu.of_le one_le_two).smul (contDiff_spatialDiffusionFlux hd hv))
  rw [isGaussGreenBoundaryDomain_iff] at hD
  obtain ⟨_, _, _, _, _, _, _, hgg⟩ := hD
  obtain ⟨hint, _, hdiv⟩ := hgg W hW_cd
  refine ⟨hint.congr_fun (fun x _ ↦ fderivDivergence_skew_flux hd hu hv x) hΩ, ?_⟩
  have hcongr :
      (∫ x in D.interiorSet,
        (v x * spatialDiffusion d (fun y _ ↦ u y) x 0 -
          u x * spatialDiffusion d (fun y _ ↦ v y) x 0)) =
      ∫ x in D.interiorSet, fderivDivergence W x :=
    setIntegral_congr_fun hΩ fun x _ ↦ (fderivDivergence_skew_flux hd hu hv x).symm
  rw [hcongr, hdiv]
  refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ ↦ ?_
  simp only [W, inner_sub_left, inner_smul_left, RCLike.conj_to_real]

/-- Integrability of the Green's second identity skew-diffusion integrand
$v\,\nabla \cdot (d\nabla u) - u\,\nabla \cdot (d\nabla v)$ on a Gauss--Green domain `D`. -/
theorem integrableOn_mul_spatialDiffusion_sub {D : GaussGreenBundle n}
    (hΩ : MeasurableSet D.interiorSet)
    (hD : IsGaussGreenBoundaryDomain D.interiorSet D)
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hd : ContDiff ℝ 1 d) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    IntegrableOn
      (fun x ↦ v x * spatialDiffusion d (fun y _ ↦ u y) x 0 -
        u x * spatialDiffusion d (fun y _ ↦ v y) x 0)
      D.interiorSet :=
  (gaussGreen_skew_flux hΩ hD hd hu hv).1

/-- **Green's second identity for compactly-supported test functions**: on a Gauss--Green domain
`D`, if `d` is $C^1$, `u, v : ℝ^n → ℝ` are $C^2$, and `u` together with its diffusive flux
vanishes on $\partial\Omega$, then
$\int_\Omega (v(x)\,\nabla \cdot (d(x)\nabla u(x)) - u(x)\,\nabla \cdot (d(x)\nabla v(x)))\,dx
= 0$ without requiring a boundary condition on `v`. -/
theorem integral_mul_spatialDiffusion_sub_eq_zero_of_eq_zero_on_frontier {D : GaussGreenBundle n}
    (hΩ : MeasurableSet D.interiorSet)
    (hD : IsGaussGreenBoundaryDomain D.interiorSet D)
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hd : ContDiff ℝ 1 d) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu_zero : ∀ x ∈ frontier D.interiorSet, u x = 0)
    (hu_neumann : ∀ x ∈ frontier D.interiorSet,
      ⟪spatialDiffusionFlux d (fun y _ ↦ u y) 0 x, D.outwardNormal x⟫_ℝ = 0) :
    ∫ x in D.interiorSet,
      (v x * spatialDiffusion d (fun y _ ↦ u y) x 0 -
        u x * spatialDiffusion d (fun y _ ↦ v y) x 0) = 0 := by
  rw [(gaussGreen_skew_flux hΩ hD hd hu hv).2]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  rw [hu_neumann x hx, hu_zero x hx]; ring

/-- **Green's second identity for variable-diffusivity operators**: on a Gauss--Green domain `D`,
if `d` is $C^1$ and `u, v : ℝ^n → ℝ` are $C^2$ with homogeneous Neumann flux
$d(x)\langle \nabla u(x), \nu(x)\rangle = 0$ and $d(x)\langle \nabla v(x), \nu(x)\rangle = 0$ on
$\partial\Omega$, then
$\int_\Omega (v(x)\,\nabla \cdot (d(x)\nabla u(x)) - u(x)\,\nabla \cdot (d(x)\nabla v(x)))\,dx
= 0$. -/
theorem integral_mul_spatialDiffusion_sub_eq_zero {D : GaussGreenBundle n}
    (hΩ : MeasurableSet D.interiorSet)
    (hD : IsGaussGreenBoundaryDomain D.interiorSet D)
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hd : ContDiff ℝ 1 d) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hu_neumann : ∀ x ∈ frontier D.interiorSet,
      ⟪spatialDiffusionFlux d (fun y _ ↦ u y) 0 x, D.outwardNormal x⟫_ℝ = 0)
    (hv_neumann : ∀ x ∈ frontier D.interiorSet,
      ⟪spatialDiffusionFlux d (fun y _ ↦ v y) 0 x, D.outwardNormal x⟫_ℝ = 0) :
    ∫ x in D.interiorSet,
      (v x * spatialDiffusion d (fun y _ ↦ u y) x 0 -
        u x * spatialDiffusion d (fun y _ ↦ v y) x 0) = 0 := by
  rw [(gaussGreen_skew_flux hΩ hD hd hu hv).2]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  rw [hu_neumann x hx, hv_neumann x hx]; ring

private lemma spatialDiffusion_sub {d : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hd : ContDiff ℝ 1 d) (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    spatialDiffusion d (fun y _ ↦ u₁ y - u₂ y) x 0 =
      spatialDiffusion d (fun y _ ↦ u₁ y) x 0 - spatialDiffusion d (fun y _ ↦ u₂ y) x 0 := by
  simp only [spatialDiffusion_apply, fderivDivergence_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hflux_eq :
      (fun y ↦ spatialDiffusionFlux d (fun z _ ↦ u₁ z - u₂ z) 0 y j) =
      (fun y ↦ spatialDiffusionFlux d (fun z _ ↦ u₁ z) 0 y j) -
        (fun y ↦ spatialDiffusionFlux d (fun z _ ↦ u₂ z) 0 y j) := by
    ext y
    have hd1 : DifferentiableAt ℝ u₁ y := (hu₁.differentiable (by decide)).differentiableAt
    have hd2 : DifferentiableAt ℝ u₂ y := (hu₂.differentiable (by decide)).differentiableAt
    simp only [spatialDiffusionFlux_apply, spatialGradient_def]
    change (d y • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (u₁ - u₂) y)).ofLp j =
      (d y • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ u₁ y)).ofLp j -
      (d y • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ u₂ y)).ofLp j
    rw [fderiv_sub hd1 hd2, map_sub, smul_sub]
    rfl
  have hG1 : DifferentiableAt ℝ
      (fun y ↦ spatialDiffusionFlux d (fun z _ ↦ u₁ z) 0 y j) x :=
    ((pj.contDiff (n := (1 : WithTop ℕ∞))).comp
      (contDiff_spatialDiffusionFlux hd hu₁)).differentiable one_ne_zero |>.differentiableAt
  have hG2 : DifferentiableAt ℝ
      (fun y ↦ spatialDiffusionFlux d (fun z _ ↦ u₂ z) 0 y j) x :=
    ((pj.contDiff (n := (1 : WithTop ℕ∞))).comp
      (contDiff_spatialDiffusionFlux hd hu₂)).differentiable one_ne_zero |>.differentiableAt
  rw [hflux_eq, fderiv_sub hG1 hG2]
  rfl

/-- Pontryagin current-value Hamiltonian optimality system (Section 4, Proposition 2, L347--360)
with corrected current-value costate damping sign $+\delta_K \lambda$ and terminal transversality
$\lambda(x, T) = e^{\rho T}\Theta$. -/
def IsCurrentHamiltonianSystem (D : GaussGreenBundle n) (T ρ : ℝ)
    (d : EuclideanSpace ℝ (Fin n) → ℝ) (U : ℝ → ℝ)
    (A δK α Θ : ℝ) (K₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (K C lam : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  IsParabolicNeumannSolution D T d (ramseyNetProduction A δK α) K₀ K C ∧
  (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ lam x t)) ∧
  (∀ x ∈ D.interiorSet, ContinuousOn (fun t ↦ lam x t) (Icc 0 T)) ∧
  (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T,
    HasDerivAt (fun s ↦ lam x s)
      (ρ * lam x t - spatialDiffusion d lam x t -
        lam x t * α * A * (K x t) ^ (α - 1) + δK * lam x t) t) ∧
  (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, HasDerivAt U (lam x t) (C x t)) ∧
  (∀ t ∈ Ioo 0 T, ∀ x ∈ frontier D.interiorSet,
    ⟪spatialDiffusionFlux d lam t x, D.outwardNormal x⟫_ℝ = 0) ∧
  (∀ x ∈ D.interiorSet, lam x T = Real.exp (ρ * T) * Θ)

/-- Definitional unfolding lemma for `IsCurrentHamiltonianSystem`. -/
theorem isCurrentHamiltonianSystem_def (D : GaussGreenBundle n) (T ρ : ℝ)
    (d : EuclideanSpace ℝ (Fin n) → ℝ) (U : ℝ → ℝ)
    (A δK α Θ : ℝ) (K₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (K C lam : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    IsCurrentHamiltonianSystem D T ρ d U A δK α Θ K₀ K C lam ↔
      IsParabolicNeumannSolution D T d (ramseyNetProduction A δK α) K₀ K C ∧
      (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ lam x t)) ∧
      (∀ x ∈ D.interiorSet, ContinuousOn (fun t ↦ lam x t) (Icc 0 T)) ∧
      (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T,
        HasDerivAt (fun s ↦ lam x s)
          (ρ * lam x t - spatialDiffusion d lam x t -
            lam x t * α * A * (K x t) ^ (α - 1) + δK * lam x t) t) ∧
      (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, HasDerivAt U (lam x t) (C x t)) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ frontier D.interiorSet,
        ⟪spatialDiffusionFlux d lam t x, D.outwardNormal x⟫_ℝ = 0) ∧
      (∀ x ∈ D.interiorSet, lam x T = Real.exp (ρ * T) * Θ) := by
  unfold IsCurrentHamiltonianSystem; exact Iff.rfl

/-- **Proposition 2 (`\label{numericsec}`, Pontryagin Sufficiency)**:
Suppose $U$ is concave on $(0, \infty)$, $A \ge 0$, $0 < \alpha \le 1$ (so $K \mapsto A K^\alpha$
is concave on $(0, \infty)$), and $(K, C, \lambda)$ is a positive solution of the current-value
Hamiltonian system with $\lambda \ge 0$. Then $(C, K)$ maximizes the Model I scalarized
objective $J_\Theta(C, K) = J_1(C, K) + \Theta J_2(C, K)$ over all positive feasible pairs
$(C', K')$. -/
theorem isMaxOn_modelIScalarizedObjective_of_isCurrentHamiltonianSystem
    {D : GaussGreenBundle n} (hΩ : MeasurableSet D.interiorSet)
    (hD : IsGaussGreenBoundaryDomain D.interiorSet D)
    {T ρ : ℝ} (hT : 0 < T)
    {d : EuclideanSpace ℝ (Fin n) → ℝ} (hd : ContDiff ℝ 1 d)
    {U : ℝ → ℝ} (hU : ConcaveOn ℝ (Ioi 0) U)
    {A δK α Θ : ℝ} (hA : 0 ≤ A) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {K₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {K C lam : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hham : IsCurrentHamiltonianSystem D T ρ d U A δK α Θ K₀ K C lam)
    (hK_pos : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, 0 < K x t)
    (hC_pos : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, 0 < C x t)
    (hlam_nn : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, 0 ≤ lam x t)
    {C' K' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hfeas' : IsParabolicNeumannSolution D T d (ramseyNetProduction A δK α) K₀ K' C')
    (hK'_pos : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, 0 < K' x t)
    (hC'_pos : ∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, 0 < C' x t)
    (hint_J1 : IntervalIntegrable
      (fun t ↦ (∫ x in D.interiorSet, U (C x t)) * Real.exp (-ρ * t)) volume 0 T)
    (hint_J1' : IntervalIntegrable
      (fun t ↦ (∫ x in D.interiorSet, U (C' x t)) * Real.exp (-ρ * t)) volume 0 T)
    (hint_U : ∀ t ∈ Ioo 0 T,
      IntegrableOn (fun x ↦ U (C x t)) D.interiorSet ∧
      IntegrableOn (fun x ↦ U (C' x t)) D.interiorSet)
    (hint_ibp_x : ∀ t ∈ Ioo 0 T,
      IntegrableOn
        (fun x ↦
          ((ρ * lam x t - spatialDiffusion d lam x t -
              lam x t * α * A * (K x t) ^ (α - 1) + δK * lam x t) - ρ * lam x t) *
            Real.exp (-ρ * t) * (K' x t - K x t) +
          Real.exp (-ρ * t) * lam x t *
            ((spatialDiffusion d K' x t + ramseyNetProduction A δK α (K' x t) (C' x t)) -
              (spatialDiffusion d K x t + ramseyNetProduction A δK α (K x t) (C x t))))
        D.interiorSet)
    (hint_ibp_t : ∀ x ∈ D.interiorSet,
      IntervalIntegrable
        (fun t ↦
          ((ρ * lam x t - spatialDiffusion d lam x t -
              lam x t * α * A * (K x t) ^ (α - 1) + δK * lam x t) - ρ * lam x t) *
            Real.exp (-ρ * t) * (K' x t - K x t) +
          Real.exp (-ρ * t) * lam x t *
            ((spatialDiffusion d K' x t + ramseyNetProduction A δK α (K' x t) (C' x t)) -
              (spatialDiffusion d K x t + ramseyNetProduction A δK α (K x t) (C x t))))
        volume 0 T)
    (hint_ibp_int : IntervalIntegrable
      (fun t ↦ ∫ x in D.interiorSet,
        ((ρ * lam x t - spatialDiffusion d lam x t -
            lam x t * α * A * (K x t) ^ (α - 1) + δK * lam x t) - ρ * lam x t) *
          Real.exp (-ρ * t) * (K' x t - K x t) +
        Real.exp (-ρ * t) * lam x t *
          ((spatialDiffusion d K' x t + ramseyNetProduction A δK α (K' x t) (C' x t)) -
            (spatialDiffusion d K x t + ramseyNetProduction A δK α (K x t) (C x t))))
      volume 0 T)
    (hint_ibp_prod : Integrable
      (Function.uncurry fun (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦
        ((ρ * lam x t - spatialDiffusion d lam x t -
            lam x t * α * A * (K x t) ^ (α - 1) + δK * lam x t) - ρ * lam x t) *
          Real.exp (-ρ * t) * (K' x t - K x t) +
        Real.exp (-ρ * t) * lam x t *
          ((spatialDiffusion d K' x t + ramseyNetProduction A δK α (K' x t) (C' x t)) -
            (spatialDiffusion d K x t + ramseyNetProduction A δK α (K x t) (C x t))))
      ((volume.restrict (uIoc 0 T)).prod (volume.restrict D.interiorSet)))
    (hint_T : IntegrableOn (fun x ↦ K x T) D.interiorSet ∧
      IntegrableOn (fun x ↦ K' x T) D.interiorSet) :
    modelIScalarizedObjective D T ρ U Θ (C', K') ≤
      modelIScalarizedObjective D T ρ U Θ (C, K) := by
  unfold IsCurrentHamiltonianSystem at hham
  rw [isParabolicNeumannSolution_iff] at hham hfeas'
  rcases hham with
    ⟨⟨hK_cd, hK_cont, hK_deriv, hK_neu, hK_init⟩, hlam_cd, hlam_cont, hlam_deriv, hU_deriv,
      hlam_neu, hlam_T⟩
  rcases hfeas' with ⟨hK'_cd, hK'_cont, hK'_deriv, hK'_neu, hK'_init⟩
  let ibp : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦
    ((ρ * lam x t - spatialDiffusion d lam x t -
        lam x t * α * A * (K x t) ^ (α - 1) + δK * lam x t) - ρ * lam x t) *
      Real.exp (-ρ * t) * (K' x t - K x t) +
    Real.exp (-ρ * t) * lam x t *
      ((spatialDiffusion d K' x t + ramseyNetProduction A δK α (K' x t) (C' x t)) -
        (spatialDiffusion d K x t + ramseyNetProduction A δK α (K x t) (C x t)))
  have hspatial_int : ∀ t ∈ Ioo 0 T,
      ((∫ x in D.interiorSet, U (C' x t)) - ∫ x in D.interiorSet, U (C x t)) *
        Real.exp (-ρ * t) ≤
        -(∫ x in D.interiorSet, ibp t x) := by
    intro t ht
    have hpt : ∀ x ∈ D.interiorSet,
        (U (C' x t) - U (C x t)) * Real.exp (-ρ * t) + ibp t x ≤
          Real.exp (-ρ * t) *
            (lam x t * (spatialDiffusion d K' x t - spatialDiffusion d K x t) -
              (K' x t - K x t) * spatialDiffusion d lam x t) := by
      intro x hx
      have hU_ineq : U (C' x t) - U (C x t) ≤ lam x t * (C' x t - C x t) :=
        concaveOn_sub_le_mul hU (hC_pos x hx t ht) (hC'_pos x hx t ht) (hU_deriv x hx t ht)
      have hP_ineq : A * (K' x t) ^ α - A * (K x t) ^ α ≤
          α * A * (K x t) ^ (α - 1) * (K' x t - K x t) :=
        rpow_sub_le_mul hA hα0 hα1 (hK_pos x hx t ht) (hK'_pos x hx t ht)
      have hμ : 0 ≤ Real.exp (-ρ * t) * lam x t :=
        mul_nonneg (Real.exp_nonneg _) (hlam_nn x hx t ht)
      have hid :
          ibp t x +
            Real.exp (-ρ * t) *
              ((K' x t - K x t) * spatialDiffusion d lam x t -
                lam x t * (spatialDiffusion d K' x t - spatialDiffusion d K x t)) +
          (Real.exp (-ρ * t) * lam x t) * (C' x t - C x t) =
          -(Real.exp (-ρ * t) * lam x t) *
            (α * A * (K x t) ^ (α - 1) * (K' x t - K x t) -
              (A * (K' x t) ^ α - A * (K x t) ^ α)) := by
        simp only [ibp, ramseyNetProduction_apply]
        ring
      have hdiff : -(Real.exp (-ρ * t) * lam x t) *
          (α * A * (K x t) ^ (α - 1) * (K' x t - K x t) -
            (A * (K' x t) ^ α - A * (K x t) ^ α)) ≤ 0 := by
        have hpos : 0 ≤ (Real.exp (-ρ * t) * lam x t) *
            (α * A * (K x t) ^ (α - 1) * (K' x t - K x t) -
              (A * (K' x t) ^ α - A * (K x t) ^ α)) :=
          mul_nonneg hμ (sub_nonneg.mpr hP_ineq)
        linarith
      have h1 : (U (C' x t) - U (C x t)) * Real.exp (-ρ * t) ≤
          (Real.exp (-ρ * t) * lam x t) * (C' x t - C x t) := by
        calc
          (U (C' x t) - U (C x t)) * Real.exp (-ρ * t) ≤
              (lam x t * (C' x t - C x t)) * Real.exp (-ρ * t) :=
            mul_le_mul_of_nonneg_right hU_ineq (Real.exp_nonneg _)
          _ = (Real.exp (-ρ * t) * lam x t) * (C' x t - C x t) := by ring
      rw [← hid] at hdiff
      have hneg_id :
          Real.exp (-ρ * t) *
            (lam x t * (spatialDiffusion d K' x t - spatialDiffusion d K x t) -
              (K' x t - K x t) * spatialDiffusion d lam x t) =
          -(Real.exp (-ρ * t) *
            ((K' x t - K x t) * spatialDiffusion d lam x t -
              lam x t * (spatialDiffusion d K' x t - spatialDiffusion d K x t))) := by ring
      linarith [hdiff, h1, hneg_id]
    have hu_sub_cd : ContDiff ℝ 2 (fun y ↦ K' y t - K y t) := (hK'_cd t ht).sub (hK_cd t ht)
    have hgreen_diff :
        ∫ x in D.interiorSet,
          (lam x t * (spatialDiffusion d K' x t - spatialDiffusion d K x t) -
            (K' x t - K x t) * spatialDiffusion d lam x t) = 0 := by
      have h0 := integral_mul_spatialDiffusion_sub_eq_zero hΩ hD hd hu_sub_cd (hlam_cd t ht)
        (fun x hx ↦ by
          have hd1 : DifferentiableAt ℝ (fun y ↦ K' y t) x :=
            ((hK'_cd t ht).differentiable (by decide)).differentiableAt
          have hd2 : DifferentiableAt ℝ (fun y ↦ K y t) x :=
            ((hK_cd t ht).differentiable (by decide)).differentiableAt
          have hflux : spatialDiffusionFlux d (fun y _ ↦ K' y t - K y t) 0 x =
              spatialDiffusionFlux d K' t x - spatialDiffusionFlux d K t x := by
            simp only [spatialDiffusionFlux_apply, spatialGradient_def]
            change d x • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
                (fderiv ℝ ((fun y ↦ K' y t) - fun y ↦ K y t) x) =
              d x • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
                (fderiv ℝ (fun y ↦ K' y t) x) -
              d x • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
                (fderiv ℝ (fun y ↦ K y t) x)
            rw [fderiv_sub hd1 hd2, map_sub, smul_sub]
          rw [hflux, inner_sub_left, hK'_neu t ht x hx, hK_neu t ht x hx, sub_self])
        (fun x hx ↦ by
          simpa [spatialDiffusionFlux_apply, spatialGradient_def] using hlam_neu t ht x hx)
      have hcongr :
          (∫ x in D.interiorSet,
            (lam x t * (spatialDiffusion d K' x t - spatialDiffusion d K x t) -
              (K' x t - K x t) * spatialDiffusion d lam x t)) =
          ∫ x in D.interiorSet,
            (lam x t * spatialDiffusion d (fun y _ ↦ K' y t - K y t) x 0 -
              (K' x t - K x t) * spatialDiffusion d (fun y _ ↦ lam y t) x 0) :=
        setIntegral_congr_fun hΩ fun x _ ↦ by
          have hsub0 := spatialDiffusion_sub hd (hK'_cd t ht) (hK_cd t ht) x
          simp only [spatialDiffusion_apply, fderivDivergence_apply,
            spatialDiffusionFlux_apply, spatialGradient_def] at hsub0 ⊢
          rw [hsub0]
      rw [hcongr, h0]
    have hgreen_scaled :
        ∫ x in D.interiorSet,
          Real.exp (-ρ * t) *
            (lam x t * (spatialDiffusion d K' x t - spatialDiffusion d K x t) -
              (K' x t - K x t) * spatialDiffusion d lam x t) = 0 := by
      rw [integral_const_mul, hgreen_diff, mul_zero]
    have hint_u_diff : IntegrableOn
        (fun x ↦ (U (C' x t) - U (C x t)) * Real.exp (-ρ * t)) D.interiorSet :=
      ((hint_U t ht).2.sub (hint_U t ht).1).mul_const (Real.exp (-ρ * t))
    have hint_lhs : IntegrableOn
        (fun x ↦ (U (C' x t) - U (C x t)) * Real.exp (-ρ * t) + ibp t x)
        D.interiorSet :=
      hint_u_diff.add (hint_ibp_x t ht)
    have hint_green : IntegrableOn
        (fun x ↦ Real.exp (-ρ * t) *
          (lam x t * (spatialDiffusion d K' x t - spatialDiffusion d K x t) -
            (K' x t - K x t) * spatialDiffusion d lam x t))
        D.interiorSet := by
      have hint0 := integrableOn_mul_spatialDiffusion_sub hΩ hD hd hu_sub_cd (hlam_cd t ht)
      have hcongr2 :
          EqOn
            (fun x ↦ Real.exp (-ρ * t) *
              (lam x t * spatialDiffusion d (fun y _ ↦ K' y t - K y t) x 0 -
                (K' x t - K x t) * spatialDiffusion d (fun y _ ↦ lam y t) x 0))
            (fun x ↦ Real.exp (-ρ * t) *
              (lam x t * (spatialDiffusion d K' x t - spatialDiffusion d K x t) -
                (K' x t - K x t) * spatialDiffusion d lam x t))
            D.interiorSet := fun x _ ↦ by
        have hsub0 := spatialDiffusion_sub hd (hK'_cd t ht) (hK_cd t ht) x
        simp only [spatialDiffusion_apply, fderivDivergence_apply,
          spatialDiffusionFlux_apply, spatialGradient_def] at hsub0 ⊢
        rw [hsub0]
      exact IntegrableOn.congr_fun (hint0.const_mul (Real.exp (-ρ * t))) hcongr2 hΩ
    have hint_sum := setIntegral_mono_on hint_lhs hint_green hΩ hpt
    rw [integral_add hint_u_diff (hint_ibp_x t ht), hgreen_scaled] at hint_sum
    have hlhs_eq :
        ∫ x in D.interiorSet, (U (C' x t) - U (C x t)) * Real.exp (-ρ * t) =
          ((∫ x in D.interiorSet, U (C' x t)) - ∫ x in D.interiorSet, U (C x t)) *
            Real.exp (-ρ * t) := by
      rw [integral_mul_const, integral_sub (hint_U t ht).2 (hint_U t ht).1]
    rw [hlhs_eq] at hint_sum
    linarith
  have htime_int :
      discountedUtilityCriterion D T ρ U C' K' - discountedUtilityCriterion D T ρ U C K ≤
        -(∫ t in (0 : ℝ)..T, ∫ x in D.interiorSet, ibp t x) := by
    rw [discountedUtilityCriterion_def, discountedUtilityCriterion_def,
      ← intervalIntegral.integral_sub hint_J1' hint_J1, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hT.le (hint_J1'.sub hint_J1)
      hint_ibp_int.neg fun t ht ↦ ?_
    calc
      (∫ x in D.interiorSet, U (C' x t)) * Real.exp (-ρ * t) -
          (∫ x in D.interiorSet, U (C x t)) * Real.exp (-ρ * t) =
        ((∫ x in D.interiorSet, U (C' x t)) - ∫ x in D.interiorSet, U (C x t)) *
          Real.exp (-ρ * t) := by ring
      _ ≤ -(∫ x in D.interiorSet, ibp t x) := hspatial_int t ht
  have hswap :
      (∫ t in (0 : ℝ)..T, ∫ x in D.interiorSet, ibp t x) =
        ∫ x in D.interiorSet, ∫ t in (0 : ℝ)..T, ibp t x :=
    intervalIntegral_integral_swap hint_ibp_prod
  have hftc_x : ∀ x ∈ D.interiorSet,
      (∫ t in (0 : ℝ)..T, ibp t x) = Θ * (K' x T - K x T) := by
    intro x hx
    let Φ : ℝ → ℝ := fun t ↦ Real.exp (-ρ * t) * lam x t * (K' x t - K x t)
    have hΦ_cont : ContinuousOn Φ (Icc 0 T) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hlam_cont x hx)).mul ((hK'_cont x hx).sub (hK_cont x hx))
    have hΦ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt Φ (ibp t x) t := by
      intro t ht
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-ρ * s))
          (Real.exp (-ρ * t) * (-ρ)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-ρ)).exp
      have hd1 := hexp.mul (hlam_deriv x hx t ht)
      have hd2 := hd1.mul ((hK'_deriv x hx t ht).sub (hK_deriv x hx t ht))
      convert hd2 using 1
      simp only [ibp, Pi.mul_apply, Pi.sub_apply]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hΦ_cont hΦ_deriv
      (hint_ibp_t x hx)]
    simp only [Φ, hK'_init x hx, hK_init x hx, sub_self, mul_zero, sub_zero, hlam_T x hx]
    calc
      Real.exp (-ρ * T) * (Real.exp (ρ * T) * Θ) * (K' x T - K x T) =
          (Real.exp (-ρ * T) * Real.exp (ρ * T)) * (Θ * (K' x T - K x T)) := by ring
      _ = Real.exp (-ρ * T + ρ * T) * (Θ * (K' x T - K x T)) := by rw [← Real.exp_add]
      _ = Θ * (K' x T - K x T) := by simp
  have hT_int :
      (∫ x in D.interiorSet, ∫ t in (0 : ℝ)..T, ibp t x) =
        Θ * (terminalCapitalCriterion D T C' K' - terminalCapitalCriterion D T C K) := by
    rw [setIntegral_congr_fun hΩ hftc_x, integral_const_mul,
      integral_sub hint_T.2 hint_T.1, terminalCapitalCriterion_def,
      terminalCapitalCriterion_def]
  rw [modelIScalarizedObjective_def, modelIScalarizedObjective_def,
    terminalCapitalCriterion_def, terminalCapitalCriterion_def]
  dsimp only
  rw [hswap, hT_int, terminalCapitalCriterion_def, terminalCapitalCriterion_def] at htime_int
  have hfinal := add_le_add_left htime_int
    (discountedUtilityCriterion D T ρ U C K + Θ * ∫ x in D.interiorSet, K' x T)
  convert hfinal using 1 <;> ring

end RamseyHamiltonian

section ControlEliminationAndAscent

variable {n : ℕ}

/-- Consumption recovered from the state trajectory $K(x, t)$ via the dynamic constraint
`\eqref{eq_system1}` (Section 4, L365):
$C_K(x, t) = -\partial_t K(x, t) + \nabla \cdot (d(x)\nabla_x K(x, t)) + A K(x, t)^\alpha -
\delta_K K(x, t)$. -/
def eliminatedConsumption (d : EuclideanSpace ℝ (Fin n) → ℝ) (A δK α : ℝ)
    (K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  -deriv (fun s ↦ K x s) t + spatialDiffusion d K x t + A * (K x t) ^ α - δK * K x t

/-- Pointwise evaluation of `eliminatedConsumption`. -/
@[simp, grind =]
theorem eliminatedConsumption_apply (d : EuclideanSpace ℝ (Fin n) → ℝ) (A δK α : ℝ)
    (K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    eliminatedConsumption d A δK α K x t =
      -deriv (fun s ↦ K x s) t + spatialDiffusion d K x t + A * (K x t) ^ α - δK * K x t := by
  unfold eliminatedConsumption; rfl

/-- Control-eliminated scalarized functional $J(K)$ (`\eqref{W1}`, L365--367). -/
def reducedObjective (D : GaussGreenBundle n) (T ρ : ℝ)
    (d : EuclideanSpace ℝ (Fin n) → ℝ) (U : ℝ → ℝ)
    (A δK α Θ : ℝ) (K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T,
    (∫ x in D.interiorSet, U (eliminatedConsumption d A δK α K x t)) * Real.exp (-ρ * t)) +
    Θ * ∫ x in D.interiorSet, K x T

/-- Gateaux directional derivative $J'(K; h)$ of the control-eliminated functional along a
variation $h$ (L379--383, using the exact linearization $\alpha A K^{\alpha - 1} h$). -/
def reducedGateauxDeriv (D : GaussGreenBundle n) (T ρ : ℝ)
    (d : EuclideanSpace ℝ (Fin n) → ℝ) (U' : ℝ → ℝ)
    (A δK α Θ : ℝ) (K h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T,
    (∫ x in D.interiorSet,
      U' (eliminatedConsumption d A δK α K x t) *
        (-deriv (fun s ↦ h x s) t + spatialDiffusion d h x t +
          α * A * (K x t) ^ (α - 1) * h x t - δK * h x t)) *
      Real.exp (-ρ * t)) +
    Θ * ∫ x in D.interiorSet, h x T

/-- Definitional equality for `reducedGateauxDeriv`. -/
theorem reducedGateauxDeriv_def (D : GaussGreenBundle n) (T ρ : ℝ)
    (d : EuclideanSpace ℝ (Fin n) → ℝ) (U' : ℝ → ℝ)
    (A δK α Θ : ℝ) (K h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    reducedGateauxDeriv D T ρ d U' A δK α Θ K h =
      (∫ t in (0 : ℝ)..T,
        (∫ x in D.interiorSet,
          U' (eliminatedConsumption d A δK α K x t) *
            (-deriv (fun s ↦ h x s) t + spatialDiffusion d h x t +
              α * A * (K x t) ^ (α - 1) * h x t - δK * h x t)) *
          Real.exp (-ρ * t)) +
        Θ * ∫ x in D.interiorSet, h x T := by
  unfold reducedGateauxDeriv; rfl

/-- Linearized ascent direction condition (Section 4, L387--396) for the iterative algorithm:
$h(x, 0) = 0$ and
$-\partial_t h + \nabla \cdot (d\nabla h) + \alpha A K^{\alpha - 1} h - \delta_K h =
[U'(C_K)]^{-1}(-\Theta\,\partial_t h + 1)e^{\rho t}$. -/
def IsAscentDirection (D : GaussGreenBundle n) (T ρ : ℝ)
    (d : EuclideanSpace ℝ (Fin n) → ℝ) (U' : ℝ → ℝ)
    (A δK α Θ : ℝ) (K h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T,
    U' (eliminatedConsumption d A δK α K x t) ≠ 0 ∧
    -deriv (fun s ↦ h x s) t + spatialDiffusion d h x t +
        α * A * (K x t) ^ (α - 1) * h x t - δK * h x t =
      (U' (eliminatedConsumption d A δK α K x t))⁻¹ *
        (-Θ * deriv (fun s ↦ h x s) t + 1) * Real.exp (ρ * t)) ∧
  (∀ x ∈ D.interiorSet, ContinuousOn (fun t ↦ h x t) (Icc 0 T)) ∧
  (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ h x s) t) ∧
  (∀ x ∈ D.interiorSet, IntervalIntegrable (fun t ↦ deriv (fun s ↦ h x s) t) volume 0 T) ∧
  (∀ x ∈ D.interiorSet, h x 0 = 0)

/-- Definitional unfolding lemma for `IsAscentDirection`. -/
theorem isAscentDirection_def (D : GaussGreenBundle n) (T ρ : ℝ)
    (d : EuclideanSpace ℝ (Fin n) → ℝ) (U' : ℝ → ℝ)
    (A δK α Θ : ℝ) (K h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    IsAscentDirection D T ρ d U' A δK α Θ K h ↔
      (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T,
        U' (eliminatedConsumption d A δK α K x t) ≠ 0 ∧
        -deriv (fun s ↦ h x s) t + spatialDiffusion d h x t +
            α * A * (K x t) ^ (α - 1) * h x t - δK * h x t =
          (U' (eliminatedConsumption d A δK α K x t))⁻¹ *
            (-Θ * deriv (fun s ↦ h x s) t + 1) * Real.exp (ρ * t)) ∧
      (∀ x ∈ D.interiorSet, ContinuousOn (fun t ↦ h x t) (Icc 0 T)) ∧
      (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ h x s) t) ∧
      (∀ x ∈ D.interiorSet, IntervalIntegrable (fun t ↦ deriv (fun s ↦ h x s) t) volume 0 T) ∧
      (∀ x ∈ D.interiorSet, h x 0 = 0) := by
  unfold IsAscentDirection; exact Iff.rfl

/-- **Exact directional derivative identity (Proposition 3, L414--416)**:
For any ascent direction $h$ satisfying `IsAscentDirection`,
$J'(K; h) = T \cdot \mathrm{vol}(\Omega)$. -/
theorem reducedGateauxDeriv_eq_mul_volume
    {D : GaussGreenBundle n} (hΩ : MeasurableSet D.interiorSet)
    {T ρ : ℝ} (hT : 0 < T)
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {U' : ℝ → ℝ}
    {A δK α Θ : ℝ} {K h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hasc : IsAscentDirection D T ρ d U' A δK α Θ K h)
    (hint_lhs : IntervalIntegrable
      (fun t ↦
        (∫ x in D.interiorSet,
          U' (eliminatedConsumption d A δK α K x t) *
            (-deriv (fun s ↦ h x s) t + spatialDiffusion d h x t +
              α * A * (K x t) ^ (α - 1) * h x t - δK * h x t)) *
          Real.exp (-ρ * t))
      volume 0 T)
    (hint_rhs : IntervalIntegrable
      (fun t ↦ ∫ x in D.interiorSet, (-Θ * deriv (fun s ↦ h x s) t + 1)) volume 0 T)
    (hint_prod : Integrable
      (Function.uncurry fun (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) ↦
        -Θ * deriv (fun s ↦ h x s) t + 1)
      ((volume.restrict (uIoc 0 T)).prod (volume.restrict D.interiorSet)))
    (hint_hT : IntegrableOn (fun x ↦ h x T) D.interiorSet)
    (hΩ_fin : volume D.interiorSet < ⊤) :
    reducedGateauxDeriv D T ρ d U' A δK α Θ K h = T * volume.real D.interiorSet := by
  rcases hasc with ⟨hpde, hcont, hdiff, hint_dh, hinit⟩
  have hspatial_eq : ∀ t ∈ Ioo 0 T,
      (∫ x in D.interiorSet,
        U' (eliminatedConsumption d A δK α K x t) *
          (-deriv (fun s ↦ h x s) t + spatialDiffusion d h x t +
            α * A * (K x t) ^ (α - 1) * h x t - δK * h x t)) *
        Real.exp (-ρ * t) =
      ∫ x in D.interiorSet, (-Θ * deriv (fun s ↦ h x s) t + 1) := by
    intro t ht
    rw [← integral_mul_const]
    refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
    obtain ⟨hU'ne, heq⟩ := hpde x hx t ht
    rw [heq]
    calc
      U' (eliminatedConsumption d A δK α K x t) *
          ((U' (eliminatedConsumption d A δK α K x t))⁻¹ *
            (-Θ * deriv (fun s ↦ h x s) t + 1) * Real.exp (ρ * t)) * Real.exp (-ρ * t) =
        (U' (eliminatedConsumption d A δK α K x t) *
          (U' (eliminatedConsumption d A δK α K x t))⁻¹) *
          (-Θ * deriv (fun s ↦ h x s) t + 1) * (Real.exp (ρ * t) * Real.exp (-ρ * t)) := by
        ring
      _ = 1 * (-Θ * deriv (fun s ↦ h x s) t + 1) * Real.exp (ρ * t + -ρ * t) := by
        rw [mul_inv_cancel₀ hU'ne, ← Real.exp_add]
      _ = -Θ * deriv (fun s ↦ h x s) t + 1 := by simp
  have hint_eq :
      (∫ t in (0 : ℝ)..T,
        (∫ x in D.interiorSet,
          U' (eliminatedConsumption d A δK α K x t) *
            (-deriv (fun s ↦ h x s) t + spatialDiffusion d h x t +
              α * A * (K x t) ^ (α - 1) * h x t - δK * h x t)) *
          Real.exp (-ρ * t)) =
      ∫ t in (0 : ℝ)..T, ∫ x in D.interiorSet, (-Θ * deriv (fun s ↦ h x s) t + 1) := by
    refine le_antisymm
      (intervalIntegral.integral_mono_on_of_le_Ioo hT.le hint_lhs hint_rhs
        fun t ht ↦ (hspatial_eq t ht).le)
      (intervalIntegral.integral_mono_on_of_le_Ioo hT.le hint_rhs hint_lhs
        fun t ht ↦ (hspatial_eq t ht).ge)
  have hswap :
      (∫ t in (0 : ℝ)..T, ∫ x in D.interiorSet, (-Θ * deriv (fun s ↦ h x s) t + 1)) =
        ∫ x in D.interiorSet, ∫ t in (0 : ℝ)..T, (-Θ * deriv (fun s ↦ h x s) t + 1) :=
    intervalIntegral_integral_swap hint_prod
  have hftc_x : ∀ x ∈ D.interiorSet,
      (∫ t in (0 : ℝ)..T, (-Θ * deriv (fun s ↦ h x s) t + 1)) = -Θ * h x T + T := by
    intro x hx
    let Ψ : ℝ → ℝ := fun t ↦ -Θ * h x t + t
    have hΨ_cont : ContinuousOn Ψ (Icc 0 T) :=
      (continuousOn_const.mul (hcont x hx)).add continuousOn_id
    have hΨ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt Ψ (-Θ * deriv (fun s ↦ h x s) t + 1) t := by
      intro t ht
      exact ((hdiff x hx t ht).hasDerivAt.const_mul (-Θ)).add (hasDerivAt_id t)
    have hΨ_int : IntervalIntegrable (fun t ↦ -Θ * deriv (fun s ↦ h x s) t + 1) volume 0 T :=
      ((hint_dh x hx).const_mul (-Θ)).add intervalIntegrable_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hΨ_cont hΨ_deriv hΨ_int]
    simp [Ψ, hinit x hx]
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ T) D.interiorSet :=
    integrableOn_const (hs := hΩ_fin.ne)
  have hx_int :
      (∫ x in D.interiorSet, ∫ t in (0 : ℝ)..T, (-Θ * deriv (fun s ↦ h x s) t + 1)) =
        -Θ * (∫ x in D.interiorSet, h x T) + T * volume.real D.interiorSet := by
    rw [setIntegral_congr_fun hΩ hftc_x, integral_add (hint_hT.const_mul (-Θ)) hconst_int,
      integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (volume.real _)]
  simp only [reducedGateauxDeriv]
  linarith [hint_eq, hswap, hx_int]

/-- **Proposition 3 (`\label{numericsec}`, Monotone Ascent for Small Step Sizes, L406--419)**:
If the reduced objective $J(K_n + \delta h)$ has Gateaux directional derivative
$J'(K_n; h) = T\,\mathrm{vol}(\Omega) > 0$ at $\delta = 0$ (`T > 0`, `volume.real Ω > 0`),
then there exists $\delta_0 > 0$ such that for all $\delta \in [0, \delta_0]$,
$J(K_n + \delta h) \ge J(K_n)$. -/
theorem exists_pos_step_reducedObjective_ge
    {D : GaussGreenBundle n} {T ρ : ℝ} (hT : 0 < T)
    (hΩ_pos : 0 < volume.real D.interiorSet)
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {U U' : ℝ → ℝ}
    {A δK α Θ : ℝ} {K h : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hderiv : HasDerivAt
      (fun δ ↦ reducedObjective D T ρ d U A δK α Θ (fun x t ↦ K x t + δ * h x t))
      (reducedGateauxDeriv D T ρ d U' A δK α Θ K h) 0)
    (hpos : reducedGateauxDeriv D T ρ d U' A δK α Θ K h = T * volume.real D.interiorSet) :
    ∃ δ₀ > 0, ∀ δ ∈ Icc 0 δ₀,
      reducedObjective D T ρ d U A δK α Θ K ≤
        reducedObjective D T ρ d U A δK α Θ (fun x t ↦ K x t + δ * h x t) := by
  let φ : ℝ → ℝ := fun δ ↦ reducedObjective D T ρ d U A δK α Θ (fun x t ↦ K x t + δ * h x t)
  have hφ0 : φ 0 = reducedObjective D T ρ d U A δK α Θ K := by
    simp [φ]
  have hd0 : HasDerivAt φ (T * volume.real D.interiorSet) 0 := hpos ▸ hderiv
  have htend := hd0.tendsto_slope_zero_right
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (0 : ℝ) < δ⁻¹ * (φ (0 + δ) - φ 0) := by
    have hmem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ⁻¹ • (φ (0 + δ) - φ 0) ∈ Ioi (0 : ℝ) :=
      htend.eventually_mem (Ioi_mem_nhds (mul_pos hT hΩ_pos))
    exact hmem.mono fun δ hδ ↦ by simpa [smul_eq_mul] using hδ
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hslope⟩ := hev
  refine ⟨r / 2, half_pos hr_pos, fun δ hδ ↦ ?_⟩
  rcases eq_or_lt_of_le hδ.1 with rfl | hδ_pos
  · simp
  · have hdist : dist δ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      linarith [hδ.2]
    have hsl := hslope hdist hδ_pos
    rw [zero_add] at hsl
    have hdiff : 0 < φ δ - φ 0 := (mul_pos_iff_of_pos_left (inv_pos.mpr hδ_pos)).mp hsl
    rw [← hφ0]
    linarith

end ControlEliminationAndAscent

section SectionFourBenchmark

/-- Section 4 benchmark utility function $U(C) = (1 + C)^{2/3} - 1$ (L421). -/
def benchmarkUtility (C : ℝ) : ℝ :=
  (1 + C) ^ ((2 : ℝ) / 3) - 1

/-- Definitional application lemma for `benchmarkUtility`. -/
@[simp, grind =]
theorem benchmarkUtility_apply (C : ℝ) :
    benchmarkUtility C = (1 + C) ^ ((2 : ℝ) / 3) - 1 := by
  unfold benchmarkUtility; rfl

/-- Section 4 benchmark spatial diffusivity $d_k(x) = 1 - 0.5 x^2$ on $\mathbb{R}^1$ (L421). -/
def benchmarkDiffusivity (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 - (1 / 2 : ℝ) * (x 0) ^ 2

/-- Section 4 benchmark initial capital $K_0(x) = 1 + x$ on $\mathbb{R}^1$ (L431). -/
def benchmarkInitialCapital (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 + x 0

/-- `benchmarkUtility 0 = 0`. -/
theorem benchmarkUtility_zero : benchmarkUtility 0 = 0 := by
  simp [benchmarkUtility]

/-- Concavity of `benchmarkUtility` on $(-1, \infty)$. -/
theorem concaveOn_benchmarkUtility : ConcaveOn ℝ (Ioi (-1 : ℝ)) benchmarkUtility := by
  have hpow : ConcaveOn ℝ (Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ ((2 : ℝ) / 3)) :=
    Real.concaveOn_rpow (by norm_num) (by norm_num)
  refine ⟨convex_Ioi _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx0 : 0 ≤ 1 + x := by linarith [show (-1 : ℝ) < x from hx]
  have hy0 : 0 ≤ 1 + y := by linarith [show (-1 : ℝ) < y from hy]
  have h1 := hpow.2 hx0 hy0 ha hb hab
  simp only [smul_eq_mul] at h1
  have hlin : a * (1 + x) + b * (1 + y) = 1 + (a * x + b * y) := by
    calc
      a * (1 + x) + b * (1 + y) = (a + b) + (a * x + b * y) := by ring
      _ = 1 + (a * x + b * y) := by rw [hab]
  rw [hlin] at h1
  simp only [benchmarkUtility, smul_eq_mul]
  linarith [show a + b = 1 from hab]

/-- Lower bound `1 / 2 ≤ benchmarkDiffusivity x` for $x_0 \in [0, 1]$. -/
theorem half_le_benchmarkDiffusivity {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ∈ Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) ≤ benchmarkDiffusivity x := by
  have hsq : (x 0) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  simp only [benchmarkDiffusivity]
  linarith

/-- Lower bound `1 ≤ benchmarkInitialCapital x` for $x_0 \in [0, 1]$. -/
theorem one_le_benchmarkInitialCapital {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ∈ Icc (0 : ℝ) 1) :
    1 ≤ benchmarkInitialCapital x := by
  simp only [benchmarkInitialCapital]
  linarith [hx.1]

end SectionFourBenchmark

end Papers.arxiv_1911_08247
