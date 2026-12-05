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

public import Papers.arxiv_1911_08247.MultiobjectivePrelims
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spatial Multicriteria Macroeconomic Model and Scalarizations

This module formalizes Section 3 (`\label{modelsec}`) of Kunze, La Torre, and Marsiglio
(`arXiv:1911.08247v1`): the spatial-temporal bi-criteria macroeconomic optimization problem
subject to a parabolic Neumann initial-boundary value problem on a Gauss--Green domain
$\Omega \subset \mathbb{R}^n$, together with its three single-criterion reformulations:
Model I (linear scalarization), Model II ($\epsilon$-constraint formulations), and Model III
(weighted goal programming).

## Main declarations

* `Papers.arxiv_1911_08247.spatialGradient`,
  `Papers.arxiv_1911_08247.spatialDiffusionFlux`,
  `Papers.arxiv_1911_08247.spatialDiffusion`: spatial gradient $\nabla_x K(x,t)$, diffusive
  flux $d(x)\nabla_x K(x,t)$, and divergence operator $\nabla \cdot (d(x)\nabla_x K(x,t))$.
* `Papers.arxiv_1911_08247.IsParabolicNeumannSolution`: classical solution predicate for the
  parabolic Neumann initial-boundary value problem Eq. (8).
* `Papers.arxiv_1911_08247.integral_spatialDiffusion_eq_zero`: vanishing of the spatial
  integral $\int_\Omega \nabla \cdot (d(x)\nabla_x K(x,t))\,dx$ under homogeneous Neumann
  boundary conditions via the Gauss--Green divergence theorem.
* `Papers.arxiv_1911_08247.discountedUtilityCriterion`,
  `Papers.arxiv_1911_08247.terminalCapitalCriterion`,
  `Papers.arxiv_1911_08247.socialWelfare`: the bi-criteria social welfare functional
  $W(C,K) = (J_1(C,K), J_2(C,K))$ in Eq. (7).
* `Papers.arxiv_1911_08247.modelIWeightedObjective`,
  `Papers.arxiv_1911_08247.modelIScalarizedObjective`,
  `Papers.arxiv_1911_08247.isMaxOn_modelIWeightedObjective_iff`,
  `Papers.arxiv_1911_08247.isParetoOptimal_of_isMaxOn_modelIScalarizedObjective`,
  `Papers.arxiv_1911_08247.concaveOn_modelIScalarizedObjective`: Model I linear scalarization
  equivalence under $\Theta = \Phi / (1 - \Phi)$, Pareto efficiency, and concavity.
* `Papers.arxiv_1911_08247.modelIIUtilityFeasible`,
  `Papers.arxiv_1911_08247.modelIICapitalFeasible`,
  `Papers.arxiv_1911_08247.isWeaklyParetoOptimal_of_isMaxOn_modelIIUtility`,
  `Papers.arxiv_1911_08247.isWeaklyParetoOptimal_of_isMaxOn_modelIICapital`: Model II
  $\epsilon$-constraint formulations Eqs. (9)--(10) and Eqs. (11)--(12).
* `Papers.arxiv_1911_08247.isModelIIIGoalFeasible`,
  `Papers.arxiv_1911_08247.modelIIIGoalObjective`,
  `Papers.arxiv_1911_08247.modelIIIGoalL1Deviation`: Model III weighted goal programming
  formulation (Eq. (13)).

## Source correspondence

Corresponds to `MOPGP_Kunze_LaTorre_Marsiglio_19_11_2019_Final.tex`:
* Section 3 (Eqs. (7)--(8), L190--216) — `spatialGradient`, `spatialDiffusionFlux`,
  `spatialDiffusion`, `IsParabolicNeumannSolution`, `discountedUtilityCriterion`,
  `terminalCapitalCriterion`, `socialWelfare`.
* Section 3.1 Model I (L217--245) — `modelIWeightedObjective`, `modelIScalarizedObjective`,
  `isMaxOn_modelIWeightedObjective_iff`,
  `isParetoOptimal_of_isMaxOn_modelIScalarizedObjective`,
  `concaveOn_modelIScalarizedObjective`.
* Section 3.2 Model II (Eqs. (9)--(12), L247--283) — `modelIIUtilityFeasible`,
  `modelIICapitalFeasible`, `isWeaklyParetoOptimal_of_isMaxOn_modelIIUtility`,
  `isWeaklyParetoOptimal_of_isMaxOn_modelIICapital`.
* Section 3.3 Model III (Eq. (13), L285--305) — `isModelIIIGoalFeasible`,
  `modelIIIGoalObjective`, `modelIIIGoalL1Deviation`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace Papers.arxiv_1911_08247

section SpatialOperators

variable {n : ℕ}

/-- Spatial gradient $\nabla_x K(x, t) \in \mathbb{R}^n$ defined via the Riesz isomorphism on
`EuclideanSpace ℝ (Fin n)`. -/
def spatialGradient (K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (fderiv ℝ (fun y ↦ K y t) x)

/-- Definitional equality for `spatialGradient`. -/
theorem spatialGradient_def (K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    spatialGradient K x t =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (fderiv ℝ (fun y ↦ K y t) x) := by
  unfold spatialGradient; rfl

/-- Inner product identity $\langle \nabla_x K(x, t), v \rangle = D_x K(x, t)(v)$. -/
@[simp, grind =]
theorem inner_spatialGradient (K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ⟪spatialGradient K x t, v⟫_ℝ = fderiv ℝ (fun y ↦ K y t) x v := by
  simp [spatialGradient_def, InnerProductSpace.toDual_symm_apply]

/-- Diffusive capital flux vector field $x \mapsto d(x) \nabla_x K(x, t)$. -/
def spatialDiffusionFlux (d : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  d x • spatialGradient K x t

/-- Pointwise evaluation of `spatialDiffusionFlux`. -/
@[simp, grind =]
theorem spatialDiffusionFlux_apply (d : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    spatialDiffusionFlux d K t x = d x • spatialGradient K x t := by
  unfold spatialDiffusionFlux; rfl

/-- Spatial diffusion operator $\nabla \cdot (d(x) \nabla_x K(x, t))$. -/
def spatialDiffusion (d : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  fderivDivergence (spatialDiffusionFlux d K t) x

/-- Pointwise evaluation of `spatialDiffusion`. -/
@[simp, grind =]
theorem spatialDiffusion_apply (d : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    spatialDiffusion d K x t = fderivDivergence (spatialDiffusionFlux d K t) x := by
  unfold spatialDiffusion; rfl

/-- If `d` is $C^1$ and `y ↦ K y t` is $C^2$, then `spatialDiffusionFlux d K t` is $C^1$. -/
theorem contDiff_spatialDiffusionFlux {d : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {t : ℝ}
    (hd : ContDiff ℝ 1 d) (hK : ContDiff ℝ 2 (fun y ↦ K y t)) :
    ContDiff ℝ 1 (spatialDiffusionFlux d K t) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgrad : ContDiff ℝ 1 (fun x ↦ spatialGradient K x t) :=
    (L.contDiff (n := (1 : WithTop ℕ∞))).comp (hK.fderiv_right le_rfl)
  exact hd.smul hgrad

/-- **Zero-flux Gauss--Green diffusion integral lemma**: on a Gauss--Green boundary domain `D`,
if `d` is $C^1$, `y ↦ K y t` is $C^2$, and the homogeneous Neumann boundary condition
$d(x)\langle \nabla_x K(x, t), \nu(x)\rangle = 0$ holds on $\partial\Omega$, then
$\int_{x \in \Omega} \nabla \cdot (d(x) \nabla_x K(x, t))\,dx = 0$. -/
theorem integral_spatialDiffusion_eq_zero {D : GaussGreenBundle n}
    (hD : IsGaussGreenBoundaryDomain D.interiorSet D)
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {t : ℝ}
    (hd : ContDiff ℝ 1 d) (hK : ContDiff ℝ 2 (fun y ↦ K y t))
    (hneumann : ∀ x ∈ frontier D.interiorSet,
      ⟪spatialDiffusionFlux d K t x, D.outwardNormal x⟫_ℝ = 0) :
    ∫ x in D.interiorSet, spatialDiffusion d K x t = 0 := by
  rw [isGaussGreenBoundaryDomain_iff] at hD
  obtain ⟨_, _, _, _, _, _, _, hgg⟩ := hD
  obtain ⟨_, _, hdiv⟩ := hgg (spatialDiffusionFlux d K t) (contDiff_spatialDiffusionFlux hd hK)
  unfold spatialDiffusion
  rw [hdiv]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hneumann x hx

end SpatialOperators

section ParabolicModel

variable {n : ℕ}

/-- Classical solution predicate for the parabolic Neumann initial-boundary value problem
`\eqref{eq_system1}` on $\Omega \times (0, T)$ where $\Omega = D.\mathrm{interiorSet}$:
1. For each $t \in (0, T)$, $x \mapsto K(x, t)$ is $C^2$;
2. For each $x \in \Omega$, $t \mapsto K(x, t)$ is continuous on $[0, T]$ and differentiable on
   $(0, T)$ with time derivative $\partial_t K(x, t) = \nabla \cdot (d(x)\nabla_x K(x, t)) +
   f(K(x, t), C(x, t))$;
3. Homogeneous Neumann boundary condition $d(x)\langle \nabla_x K(x, t), \nu(x)\rangle = 0$ for
   all $x \in \partial\Omega$ and $t \in (0, T)$;
4. Initial condition $K(x, 0) = K_0(x)$ for all $x \in \Omega$. -/
def IsParabolicNeumannSolution (D : GaussGreenBundle n) (T : ℝ)
    (d : EuclideanSpace ℝ (Fin n) → ℝ) (f : ℝ → ℝ → ℝ)
    (K₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (K C : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ K x t)) ∧
  (∀ x ∈ D.interiorSet, ContinuousOn (fun t ↦ K x t) (Icc 0 T)) ∧
  (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T,
    HasDerivAt (fun s ↦ K x s)
      (spatialDiffusion d K x t + f (K x t) (C x t)) t) ∧
  (∀ t ∈ Ioo 0 T, ∀ x ∈ frontier D.interiorSet,
    ⟪spatialDiffusionFlux d K t x, D.outwardNormal x⟫_ℝ = 0) ∧
  (∀ x ∈ D.interiorSet, K x 0 = K₀ x)

/-- Characterization of `IsParabolicNeumannSolution`. -/
@[simp, grind =]
theorem isParabolicNeumannSolution_iff {D : GaussGreenBundle n} {T : ℝ}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ → ℝ}
    {K₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {K C : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsParabolicNeumannSolution D T d f K₀ K C ↔
      (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (fun x ↦ K x t)) ∧
      (∀ x ∈ D.interiorSet, ContinuousOn (fun t ↦ K x t) (Icc 0 T)) ∧
      (∀ x ∈ D.interiorSet, ∀ t ∈ Ioo 0 T,
        HasDerivAt (fun s ↦ K x s)
          (spatialDiffusion d K x t + f (K x t) (C x t)) t) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ frontier D.interiorSet,
        ⟪spatialDiffusionFlux d K t x, D.outwardNormal x⟫_ℝ = 0) ∧
      (∀ x ∈ D.interiorSet, K x 0 = K₀ x) := by
  unfold IsParabolicNeumannSolution; rfl

/-- Feasible set of control-state pairs `(C, K)` solving `\eqref{eq_system1}`. -/
def parabolicFeasibleSet (D : GaussGreenBundle n) (T : ℝ)
    (d : EuclideanSpace ℝ (Fin n) → ℝ) (f : ℝ → ℝ → ℝ)
    (K₀ : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set ((EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)) :=
  {p | IsParabolicNeumannSolution D T d f K₀ p.2 p.1}

/-- Characterization of membership in `parabolicFeasibleSet`. -/
@[simp, grind =]
theorem mem_parabolicFeasibleSet_iff {D : GaussGreenBundle n} {T : ℝ}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ → ℝ}
    {K₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)} :
    p ∈ parabolicFeasibleSet D T d f K₀ ↔ IsParabolicNeumannSolution D T d f K₀ p.2 p.1 := by
  unfold parabolicFeasibleSet; rfl

/-- Discounted utilitarian intertemporal welfare criterion
$J_1(C, K) = \int_0^T \left(\int_\Omega U(C(x, t))\,dx\right) e^{-\rho t}\,dt$. -/
def discountedUtilityCriterion (D : GaussGreenBundle n) (T ρ : ℝ) (U : ℝ → ℝ)
    (C _K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (∫ x in D.interiorSet, U (C x t)) * Real.exp (-ρ * t)

/-- Definitional equality for `discountedUtilityCriterion`. -/
theorem discountedUtilityCriterion_def (D : GaussGreenBundle n) (T ρ : ℝ) (U : ℝ → ℝ)
    (C K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    discountedUtilityCriterion D T ρ U C K =
      ∫ t in (0 : ℝ)..T, (∫ x in D.interiorSet, U (C x t)) * Real.exp (-ρ * t) := by
  unfold discountedUtilityCriterion; rfl

/-- Intergenerational sustainability terminal capital criterion
$J_2(C, K) = \int_\Omega K(x, T)\,dx$. -/
def terminalCapitalCriterion (D : GaussGreenBundle n) (T : ℝ)
    (_C K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : ℝ :=
  ∫ x in D.interiorSet, K x T

/-- Definitional equality for `terminalCapitalCriterion`. -/
theorem terminalCapitalCriterion_def (D : GaussGreenBundle n) (T : ℝ)
    (C K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    terminalCapitalCriterion D T C K = ∫ x in D.interiorSet, K x T := by
  unfold terminalCapitalCriterion; rfl

/-- Bi-criteria social welfare functional $W(C, K) = (J_1(C, K), J_2(C, K)) \in \mathbb{R}^2$
indexed by `Fin 2` (`\eqref{W}`). -/
def socialWelfare (D : GaussGreenBundle n) (T ρ : ℝ) (U : ℝ → ℝ)
    (p : (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)) :
    Fin 2 → ℝ
  | 0 => discountedUtilityCriterion D T ρ U p.1 p.2
  | 1 => terminalCapitalCriterion D T p.1 p.2

/-- First component of `socialWelfare` is `discountedUtilityCriterion`. -/
@[simp, grind =]
theorem socialWelfare_zero (D : GaussGreenBundle n) (T ρ : ℝ) (U : ℝ → ℝ)
    (p : (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)) :
    socialWelfare D T ρ U p 0 = discountedUtilityCriterion D T ρ U p.1 p.2 := by
  unfold socialWelfare; rfl

/-- Second component of `socialWelfare` is `terminalCapitalCriterion`. -/
@[simp, grind =]
theorem socialWelfare_one (D : GaussGreenBundle n) (T ρ : ℝ) (U : ℝ → ℝ)
    (p : (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)) :
    socialWelfare D T ρ U p 1 = terminalCapitalCriterion D T p.1 p.2 := by
  unfold socialWelfare; rfl

end ParabolicModel

section ModelsOneTwoThree

variable {n : ℕ}

/-- **Model I** convex-combination scalarized objective
$J_\Phi(C, K) = (1 - \Phi) J_1(C, K) + \Phi J_2(C, K)$ (Section 3.1, L221). -/
def modelIWeightedObjective (D : GaussGreenBundle n) (T ρ : ℝ) (U : ℝ → ℝ) (Φ : ℝ)
    (p : (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)) : ℝ :=
  (1 - Φ) * discountedUtilityCriterion D T ρ U p.1 p.2 +
    Φ * terminalCapitalCriterion D T p.1 p.2

/-- **Model I** reparametrized scalarized objective
$J_\Theta(C, K) = J_1(C, K) + \Theta J_2(C, K)$ with $\Theta = \Phi / (1 - \Phi)$ (L243). -/
def modelIScalarizedObjective (D : GaussGreenBundle n) (T ρ : ℝ) (U : ℝ → ℝ) (Θ : ℝ)
    (p : (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)) : ℝ :=
  discountedUtilityCriterion D T ρ U p.1 p.2 +
    Θ * terminalCapitalCriterion D T p.1 p.2

/-- Definitional equality for `modelIScalarizedObjective`. -/
theorem modelIScalarizedObjective_def (D : GaussGreenBundle n) (T ρ : ℝ) (U : ℝ → ℝ) (Θ : ℝ)
    (p : (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)) :
    modelIScalarizedObjective D T ρ U Θ p =
      discountedUtilityCriterion D T ρ U p.1 p.2 +
        Θ * terminalCapitalCriterion D T p.1 p.2 := by
  unfold modelIScalarizedObjective; rfl

/-- Exact scaling relation $J_\Phi(C, K) = (1 - \Phi) J_{\Phi / (1 - \Phi)}(C, K)$ when
$\Phi \neq 1$ (Section 3.1, L241--243). -/
theorem modelIWeightedObjective_eq_mul_modelIScalarizedObjective
    (D : GaussGreenBundle n) (T ρ : ℝ) (U : ℝ → ℝ) {Φ : ℝ} (hΦ : Φ ≠ 1)
    (p : (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)) :
    modelIWeightedObjective D T ρ U Φ p =
      (1 - Φ) * modelIScalarizedObjective D T ρ U (Φ / (1 - Φ)) p := by
  have h1 : 1 - Φ ≠ 0 := sub_ne_zero.mpr (Ne.symm hΦ)
  simp only [modelIWeightedObjective, modelIScalarizedObjective]
  field_simp [h1]

/-- **Model I Reparametrization Equivalence**: for $\Phi < 1$ and $\Theta = \Phi / (1 - \Phi)$,
maximizing $J_\Phi$ on any feasible set $S$ is equivalent to maximizing $J_\Theta$ on $S$. -/
theorem isMaxOn_modelIWeightedObjective_iff
    (D : GaussGreenBundle n) (T ρ : ℝ) (U : ℝ → ℝ) {Φ : ℝ} (hΦ : Φ < 1)
    {S : Set ((EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ))}
    {pStar : (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)} :
    IsMaxOn (modelIWeightedObjective D T ρ U Φ) S pStar ↔
      IsMaxOn (modelIScalarizedObjective D T ρ U (Φ / (1 - Φ))) S pStar := by
  have hpos : 0 < 1 - Φ := sub_pos.mpr hΦ
  have hne : Φ ≠ 1 := ne_of_lt hΦ
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal,
    modelIWeightedObjective_eq_mul_modelIScalarizedObjective D T ρ U hne]
  exact forall₂_congr fun p _ ↦ mul_le_mul_iff_of_pos_left hpos

/-- **Model I Pareto Optimality**: for any trade-off weight $\Theta > 0$, every maximizer of
$J_\Theta(C, K)$ on `parabolicFeasibleSet` is Pareto optimal for the bi-criteria social welfare
functional $W(C, K) = (J_1(C, K), J_2(C, K))$. -/
theorem isParetoOptimal_of_isMaxOn_modelIScalarizedObjective
    {D : GaussGreenBundle n} {T ρ : ℝ} {d : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {K₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : ℝ} (hΘ : 0 < Θ)
    {pStar : (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)}
    (hpStar : pStar ∈ parabolicFeasibleSet D T d f K₀)
    (hmax : IsMaxOn (modelIScalarizedObjective D T ρ U Θ)
      (parabolicFeasibleSet D T d f K₀) pStar) :
    IsParetoOptimal (parabolicFeasibleSet D T d f K₀) (socialWelfare D T ρ U) pStar := by
  let β : Fin 2 → ℝ := ![1, Θ]
  have hβ : ∀ i : Fin 2, 0 < β i := by
    intro i; fin_cases i
    · exact zero_lt_one
    · exact hΘ
  have hlin : linearScalarizedObj β (socialWelfare D T ρ U) =
      modelIScalarizedObjective D T ρ U Θ := by
    ext p
    simp [linearScalarizedObj_apply, Fin.sum_univ_two, β, modelIScalarizedObjective]
  apply isParetoOptimal_of_isMaxOn_linearScalarizedObj hpStar hβ
  rwa [hlin]

/-- **Concavity of Model I Objective (L245)**: if $U$ is concave on $\mathbb{R}$, $T \ge 0$,
$\Omega$ is measurable, and the integrands are integrable on a convex set $S$, then
$(C, K) \mapsto J_\Theta(C, K)$ is concave on $S$. -/
theorem concaveOn_modelIScalarizedObjective
    {D : GaussGreenBundle n} (hΩ : MeasurableSet D.interiorSet)
    {T ρ : ℝ} (hT : 0 ≤ T) {U : ℝ → ℝ} {Θ : ℝ}
    (hU : ConcaveOn ℝ univ U)
    {S : Set ((EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ))}
    (hS : Convex ℝ S)
    (hint_x : ∀ p ∈ S, ∀ t ∈ uIoc 0 T,
      IntegrableOn (fun x ↦ U (p.1 x t)) D.interiorSet)
    (hint_t : ∀ p ∈ S,
      IntervalIntegrable (fun t ↦ (∫ x in D.interiorSet, U (p.1 x t)) * Real.exp (-ρ * t))
        volume 0 T)
    (hint_T : ∀ p ∈ S, IntegrableOn (fun x ↦ p.2 x T) D.interiorSet) :
    ConcaveOn ℝ S (modelIScalarizedObjective D T ρ U Θ) := by
  refine ⟨hS, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hpab : a • p₁ + b • p₂ ∈ S := hS hp₁ hp₂ ha hb hab
  have hlin_T :
      ∫ x in D.interiorSet, (a • p₁ + b • p₂).2 x T =
        a * (∫ x in D.interiorSet, p₁.2 x T) + b * (∫ x in D.interiorSet, p₂.2 x T) := by
    have hfun : (fun x ↦ (a • p₁ + b • p₂).2 x T) =
        (fun x ↦ a * p₁.2 x T + b * p₂.2 x T) := by
      ext x; simp [smul_eq_mul]
    rw [hfun, integral_add ((hint_T p₁ hp₁).const_mul a) ((hint_T p₂ hp₂).const_mul b),
      integral_const_mul, integral_const_mul]
  have hJ1 :
      a * discountedUtilityCriterion D T ρ U p₁.1 p₁.2 +
        b * discountedUtilityCriterion D T ρ U p₂.1 p₂.2 ≤
      discountedUtilityCriterion D T ρ U (a • p₁ + b • p₂).1 (a • p₁ + b • p₂).2 := by
    simp only [discountedUtilityCriterion]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hint_t p₁ hp₁).const_mul a) ((hint_t p₂ hp₂).const_mul b)]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hT
      (((hint_t p₁ hp₁).const_mul a).add ((hint_t p₂ hp₂).const_mul b)) (hint_t _ hpab)
      fun t ht ↦ ?_
    have htu : t ∈ uIoc 0 T := by
      rw [uIoc_of_le hT]
      exact ⟨ht.1, ht.2.le⟩
    have hx_pt : ∀ x, a * U (p₁.1 x t) + b * U (p₂.1 x t) ≤ U ((a • p₁ + b • p₂).1 x t) := by
      intro x
      simpa [smul_eq_mul] using hU.2 (mem_univ _) (mem_univ _) ha hb hab
    have hx_int :
        a * (∫ x in D.interiorSet, U (p₁.1 x t)) + b * (∫ x in D.interiorSet, U (p₂.1 x t)) ≤
          ∫ x in D.interiorSet, U ((a • p₁ + b • p₂).1 x t) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hint_x p₁ hp₁ t htu).const_mul a) ((hint_x p₂ hp₂ t htu).const_mul b)]
      refine setIntegral_mono_on
        (((hint_x p₁ hp₁ t htu).const_mul a).add ((hint_x p₂ hp₂ t htu).const_mul b))
        (hint_x _ hpab t htu) hΩ fun x _ ↦ hx_pt x
    calc
      a * ((∫ x in D.interiorSet, U (p₁.1 x t)) * Real.exp (-ρ * t)) +
          b * ((∫ x in D.interiorSet, U (p₂.1 x t)) * Real.exp (-ρ * t)) =
        (a * (∫ x in D.interiorSet, U (p₁.1 x t)) +
          b * (∫ x in D.interiorSet, U (p₂.1 x t))) * Real.exp (-ρ * t) := by ring
      _ ≤ (∫ x in D.interiorSet, U ((a • p₁ + b • p₂).1 x t)) * Real.exp (-ρ * t) :=
        mul_le_mul_of_nonneg_right hx_int (Real.exp_nonneg _)
  have hJ2 :
      Θ * (a * terminalCapitalCriterion D T p₁.1 p₁.2 +
        b * terminalCapitalCriterion D T p₂.1 p₂.2) ≤
      Θ * terminalCapitalCriterion D T (a • p₁ + b • p₂).1 (a • p₁ + b • p₂).2 := by
    simp only [terminalCapitalCriterion, hlin_T, le_refl]
  simp only [modelIScalarizedObjective, smul_eq_mul]
  linarith

/-- **Model II (Utility Formulation)** feasible set (`\eqref{eq_system2}`, L251--265):
parabolic Neumann solutions with terminal capital floor
$\int_\Omega K(x, T)\,dx \ge \epsilon$. -/
def modelIIUtilityFeasible (D : GaussGreenBundle n) (T : ℝ)
    (d : EuclideanSpace ℝ (Fin n) → ℝ) (f : ℝ → ℝ → ℝ)
    (K₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    Set ((EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)) :=
  epsilonConstraintFeasible (parabolicFeasibleSet D T d f K₀)
    (fun p ↦ ![0, terminalCapitalCriterion D T p.1 p.2]) 0 ![0, ε]

/-- Characterization of membership in `modelIIUtilityFeasible`. -/
@[simp, grind =]
theorem mem_modelIIUtilityFeasible_iff {D : GaussGreenBundle n} {T : ℝ}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ → ℝ}
    {K₀ : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    {p : (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)} :
    p ∈ modelIIUtilityFeasible D T d f K₀ ε ↔
      IsParabolicNeumannSolution D T d f K₀ p.2 p.1 ∧
        ε ≤ terminalCapitalCriterion D T p.1 p.2 := by
  simp only [modelIIUtilityFeasible, mem_epsilonConstraintFeasible_iff,
    mem_parabolicFeasibleSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h i hi ↦ ?_⟩
  · simpa using h 1 (by decide)
  · fin_cases i
    · exact absurd rfl hi
    · simpa using h

/-- Any optimal solution of Model II (Utility Formulation) is weakly Pareto optimal for
$W(C, K) = (J_1(C, K), J_2(C, K))$. -/
theorem isWeaklyParetoOptimal_of_isMaxOn_modelIIUtility
    {D : GaussGreenBundle n} {T ρ : ℝ} {d : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {K₀ : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    {pStar : (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)}
    (hpStar : pStar ∈ modelIIUtilityFeasible D T d f K₀ ε)
    (hmax : IsMaxOn (fun p ↦ discountedUtilityCriterion D T ρ U p.1 p.2)
      (modelIIUtilityFeasible D T d f K₀ ε) pStar) :
    IsWeaklyParetoOptimal (parabolicFeasibleSet D T d f K₀) (socialWelfare D T ρ U) pStar := by
  have heps : pStar ∈ epsilonConstraintFeasible (parabolicFeasibleSet D T d f K₀)
      (socialWelfare D T ρ U) 0 ![0, ε] := by
    rw [mem_modelIIUtilityFeasible_iff] at hpStar
    rw [mem_epsilonConstraintFeasible_iff]
    refine ⟨hpStar.1, fun i hi ↦ ?_⟩
    fin_cases i
    · exact absurd rfl hi
    · simpa using hpStar.2
  have hmax' : IsMaxOn (fun p ↦ socialWelfare D T ρ U p 0)
      (epsilonConstraintFeasible (parabolicFeasibleSet D T d f K₀)
        (socialWelfare D T ρ U) 0 ![0, ε]) pStar := by
    intro p hp
    have hp' : p ∈ modelIIUtilityFeasible D T d f K₀ ε := by
      rw [mem_epsilonConstraintFeasible_iff] at hp
      rw [mem_modelIIUtilityFeasible_iff]
      exact ⟨hp.1, by simpa using hp.2 1 (by decide)⟩
    exact hmax hp'
  exact isWeaklyParetoOptimal_of_isMaxOn_epsilonConstraintFeasible heps hmax'

/-- **Model II (Sustainability Capital Formulation)** feasible set (`\eqref{eq_system3}`,
L270--283): parabolic Neumann solutions with utility floor
$\int_0^T \int_\Omega U(C(x, t))e^{-\rho t}\,dx\,dt \ge \epsilon$. -/
def modelIICapitalFeasible (D : GaussGreenBundle n) (T ρ : ℝ)
    (d : EuclideanSpace ℝ (Fin n) → ℝ) (U : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (K₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) :
    Set ((EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)) :=
  epsilonConstraintFeasible (parabolicFeasibleSet D T d f K₀)
    (socialWelfare D T ρ U) 1 ![ε, 0]

/-- Characterization of membership in `modelIICapitalFeasible`. -/
@[simp, grind =]
theorem mem_modelIICapitalFeasible_iff {D : GaussGreenBundle n} {T ρ : ℝ}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {U : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {K₀ : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    {p : (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)} :
    p ∈ modelIICapitalFeasible D T ρ d U f K₀ ε ↔
      IsParabolicNeumannSolution D T d f K₀ p.2 p.1 ∧
        ε ≤ discountedUtilityCriterion D T ρ U p.1 p.2 := by
  simp only [modelIICapitalFeasible, mem_epsilonConstraintFeasible_iff,
    mem_parabolicFeasibleSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h i hi ↦ ?_⟩
  · simpa using h 0 (by decide)
  · fin_cases i
    · simpa using h
    · exact absurd rfl hi

/-- Any optimal solution of Model II (Sustainability Capital Formulation) is weakly Pareto optimal
for $W(C, K) = (J_1(C, K), J_2(C, K))$. -/
theorem isWeaklyParetoOptimal_of_isMaxOn_modelIICapital
    {D : GaussGreenBundle n} {T ρ : ℝ} {d : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {K₀ : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    {pStar : (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)}
    (hpStar : pStar ∈ modelIICapitalFeasible D T ρ d U f K₀ ε)
    (hmax : IsMaxOn (fun p ↦ terminalCapitalCriterion D T p.1 p.2)
      (modelIICapitalFeasible D T ρ d U f K₀ ε) pStar) :
    IsWeaklyParetoOptimal (parabolicFeasibleSet D T d f K₀) (socialWelfare D T ρ U) pStar :=
  isWeaklyParetoOptimal_of_isMaxOn_epsilonConstraintFeasible hpStar hmax

/-- **Model III (Weighted Goal Programming)** feasibility predicate (Section 3.3, L290--305):
parabolic Neumann solution `(C, K)` and nonnegative slacks $(\delta_1^+, \delta_1^-, \delta_2^+,
\delta_2^-)$ satisfying $J_2(C, K) - \delta_1^+ + \delta_1^- = g_1$ and
$J_1(C, K) - \delta_2^+ + \delta_2^- = g_2$. -/
def isModelIIIGoalFeasible (D : GaussGreenBundle n) (T ρ : ℝ)
    (d : EuclideanSpace ℝ (Fin n) → ℝ) (U : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (K₀ : EuclideanSpace ℝ (Fin n) → ℝ) (g₁ g₂ : ℝ)
    (C K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (δ : GoalProgramSlack (Fin 2)) : Prop :=
  isGoalProgramFeasible (parabolicFeasibleSet D T d f K₀)
    (fun p : (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) ↦
      ![terminalCapitalCriterion D T p.1 p.2, discountedUtilityCriterion D T ρ U p.1 p.2])
    ![g₁, g₂] (C, K) δ

/-- Definitional equality for `isModelIIIGoalFeasible`. -/
theorem isModelIIIGoalFeasible_def (D : GaussGreenBundle n) (T ρ : ℝ)
    (d : EuclideanSpace ℝ (Fin n) → ℝ) (U : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (K₀ : EuclideanSpace ℝ (Fin n) → ℝ) (g₁ g₂ : ℝ)
    (C K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (δ : GoalProgramSlack (Fin 2)) :
    isModelIIIGoalFeasible D T ρ d U f K₀ g₁ g₂ C K δ =
      isGoalProgramFeasible (parabolicFeasibleSet D T d f K₀)
        (fun p : (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ) ↦
          ![terminalCapitalCriterion D T p.1 p.2, discountedUtilityCriterion D T ρ U p.1 p.2])
        ![g₁, g₂] (C, K) δ := by
  unfold isModelIIIGoalFeasible; rfl

/-- **Model III** weighted goal programming objective
$\sum_{i=1}^2 (\theta^+_i \delta^+_i + \theta^-_i \delta^-_i)$. -/
def modelIIIGoalObjective (θPos θNeg : Fin 2 → ℝ) (δ : GoalProgramSlack (Fin 2)) : ℝ :=
  goalProgramObjective θPos θNeg δ

/-- Definitional equality for `modelIIIGoalObjective`. -/
theorem modelIIIGoalObjective_def (θPos θNeg : Fin 2 → ℝ) (δ : GoalProgramSlack (Fin 2)) :
    modelIIIGoalObjective θPos θNeg δ = goalProgramObjective θPos θNeg δ := by
  unfold modelIIIGoalObjective; rfl

/-- **Model III** weighted $L^1$ goal-deviation lower bound
$\theta^+_1 \max(J_2 - g_1, 0) + \theta^-_1 \max(g_1 - J_2, 0) +
\theta^+_2 \max(J_1 - g_2, 0) + \theta^-_2 \max(g_2 - J_1, 0)$. -/
def modelIIIGoalL1Deviation (D : GaussGreenBundle n) (T ρ : ℝ) (U : ℝ → ℝ)
    (θPos θNeg : Fin 2 → ℝ) (g₁ g₂ : ℝ)
    (C K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : ℝ :=
  θPos 0 * max (terminalCapitalCriterion D T C K - g₁) 0 +
    θNeg 0 * max (g₁ - terminalCapitalCriterion D T C K) 0 +
    (θPos 1 * max (discountedUtilityCriterion D T ρ U C K - g₂) 0 +
      θNeg 1 * max (g₂ - discountedUtilityCriterion D T ρ U C K) 0)

/-- Lower bound of Model III goal objective by `modelIIIGoalL1Deviation` for nonnegative weights. -/
theorem modelIIIGoalL1Deviation_le_modelIIIGoalObjective
    {D : GaussGreenBundle n} {T ρ : ℝ} {d : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {K₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {θPos θNeg : Fin 2 → ℝ} (hθPos : ∀ i, 0 ≤ θPos i) (hθNeg : ∀ i, 0 ≤ θNeg i)
    {g₁ g₂ : ℝ} {C K : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {δ : GoalProgramSlack (Fin 2)}
    (hfeas : isModelIIIGoalFeasible D T ρ d U f K₀ g₁ g₂ C K δ) :
    modelIIIGoalL1Deviation D T ρ U θPos θNeg g₁ g₂ C K ≤
      modelIIIGoalObjective θPos θNeg δ := by
  have h := weightedL1GoalDeviation_le_goalProgramObjective hθPos hθNeg hfeas
  simpa [modelIIIGoalL1Deviation, modelIIIGoalObjective, weightedL1GoalDeviation_apply,
    Fin.sum_univ_two] using h

end ModelsOneTwoThree

end Papers.arxiv_1911_08247
