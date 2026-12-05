module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehsan Taheri, John L. Junkins, Ilya
   Kolmanovsky, Anouck Girard, "A Novel Approach for Optimal Trajectory Design with Multiple
   Operation Modes of Propulsion System, Part 1", arXiv:1910.09109 (v1),
   https://arxiv.org/abs/1910.09109. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.CompositeSmoothControl
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Defs
public import Papers.arxiv_1910_09109.CompositeSmoothing
public import Papers.arxiv_1910_09109.CostateDynamics

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Order.Interval.Set.ProjIcc


/-!
# Invariant Embedding Convergence for Coupled Smoothed MEE Trajectory Dynamics

Formalization of Section 4.4 (invariant embedding, Eq. (59)) from `arXiv:1910.09109v1`
(`ProblemFormulation.tex`).

## Main declarations

1. **MEE specialization and bridge to general indirect formulation**:
   `meePrimerVector`, `meePrimerVector_apply`, `meePrimerVector_eq_neg_primerVector`,
   `optimalExhaustVel`, `optimalExhaustVel_eq_vivtUnconstrainedCOp`, `powerSwitchingFunction`,
   `powerSwitchingFunction_eq_powerSwitchingFun`, `meeVivtHamiltonian`,
   `meeVivtHamiltonian_eq_vivtHamiltonian_add`, `smoothedControlTriple`, `extremalControlTriple`,
   `vivtTrajectoryRHS`, `vivtTrajectoryRHS_costate_eq_split`, `smoothedTrajectoryRHS`,
   `extremalTrajectoryRHS`, `massCostateRate_primerVector_eq`.
2. **Smoothness and invariant-embedding convergence**:
   `contDiffAt_meePosition`, `contDiffAt_smoothedTrajectoryRHS`,
   `contDiffOn_smoothedTrajectoryRHS`, `contDiff_smoothedTrajectoryRHS`,
   `tendsto_smoothedControlTriple`, `tendsto_smoothedTrajectoryRHS`,
   `tendsto_smoothedTrajectoryRHS_of_tendsto`.

## Source correspondence

From `ProblemFormulation.tex` (Section 4.4, Eq. (59), `arXiv:1910.09109v1`):
- Invariant embedding mapping ($\mathbf{U}^s \to \mathbf{U}^*$ and
  $(\dot{\mathbf{x}}^s, \dot{m}^s, \dot{\boldsymbol{\lambda}}^s, \dot{\lambda}_m^s) \to
  (\dot{\mathbf{x}}^*, \dot{m}^*, \dot{\boldsymbol{\lambda}}^*, \dot{\lambda}_m^*)$ as
  $(\rho_b, \rho_c) \to (0^+, 0^+)$) with MEE-coupled secondary-body perturbations
  $\mathbf{a}_{\mathrm{sb}}(\mathbf{r}(\mathbf{x}), \mathbf{v}(\mu, \mathbf{x}))$ and
  state-and-time-dependent available power $P_{\mathrm{ava}}(\mathbf{x}, t)$:
  `smoothedControlTriple`, `extremalControlTriple`, `vivtTrajectoryRHS`,
  `vivtTrajectoryRHS_costate_eq_split`, `smoothedTrajectoryRHS`, `extremalTrajectoryRHS`,
  `contDiffAt_meePosition`, `contDiffAt_smoothedTrajectoryRHS`,
  `contDiffOn_smoothedTrajectoryRHS`, `contDiff_smoothedTrajectoryRHS`,
  `tendsto_smoothedControlTriple`, `tendsto_smoothedTrajectoryRHS`,
  `tendsto_smoothedTrajectoryRHS_of_tendsto`.
-/

public section

open Filter Finset Metric PaperLib Set
open scoped Topology

noncomputable section

namespace Papers.arxiv_1910_09109

/-! ### 1. MEE Specialization, Indirect-Formulation Bridge, and Vector Fields -/

section InvariantEmbeddingAndTrajectoryRHS

/-- MEE primer vector $\mathbf{p} = -\mathbb{B}(\mathbf{x})^{\top} \boldsymbol{\lambda}$ in
$\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`). -/
@[expose] def meePrimerVector (mu : ℝ) (x lam : Fin 6 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (-Matrix.mulVec (meeControlMat mu x).transpose lam)

/-- Definitional unfolding of `meePrimerVector`. -/
theorem meePrimerVector_def (mu : ℝ) (x lam : Fin 6 → ℝ) :
    meePrimerVector mu x lam =
      WithLp.toLp 2 (-Matrix.mulVec (meeControlMat mu x).transpose lam) := rfl

/-- Coordinate evaluation of `meePrimerVector`. -/
theorem meePrimerVector_apply (mu : ℝ) (x lam : Fin 6 → ℝ) (j : Fin 3) :
    (meePrimerVector mu x lam).ofLp j = -(∑ k : Fin 6, meeControlMat mu x k j * lam k) := by
  simp only [meePrimerVector_def, WithLp.ofLp_toLp, Pi.neg_apply, Matrix.mulVec_apply, dotProduct,
    Matrix.row_apply, Matrix.transpose_apply]

/-- Bridge identity relating `meePrimerVector`
($\mathbf{p} = -\mathbb{B}^{\top}\boldsymbol{\lambda}$) to the general `primerVector`
($\mathbb{B}^{\top}\boldsymbol{\lambda}$). -/
theorem meePrimerVector_eq_neg_primerVector (mu : ℝ) (x lam : Fin 6 → ℝ) :
    meePrimerVector mu x lam = -primerVector (fun y _ ↦ meeControlMat mu y) x lam 0 := rfl

/-- Unconstrained optimal exhaust velocity
$c_{\mathrm{op}} = -2 m \lambda_m / \|\mathbb{B}(\mathbf{x})^{\top} \boldsymbol{\lambda}\|$. -/
@[expose] def optimalExhaustVel (mu : ℝ) (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ) : ℝ :=
  -(2 * m * lamM) / ‖meePrimerVector mu x lam‖

/-- Definitional unfolding of `optimalExhaustVel`. -/
theorem optimalExhaustVel_def (mu : ℝ) (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ) :
    optimalExhaustVel mu x m lam lamM = -(2 * m * lamM) / ‖meePrimerVector mu x lam‖ := rfl

/-- Bridge identity identifying `optimalExhaustVel` with `vivtUnconstrainedCOp` for the MEE
control influence matrix. -/
theorem optimalExhaustVel_eq_vivtUnconstrainedCOp
    (mu : ℝ) (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ) :
    optimalExhaustVel mu x m lam lamM =
      vivtUnconstrainedCOp (fun y _ ↦ meeControlMat mu y) x m lam lamM 0 := by
  rw [optimalExhaustVel_def, vivtUnconstrainedCOp_apply, meePrimerVector_eq_neg_primerVector,
    norm_neg]

/-- VIVT power switching function
$S = \|\mathbb{B}(\mathbf{x})^{\top} \boldsymbol{\lambda}\| / m + \lambda_m / c$. -/
@[expose]
def powerSwitchingFunction (mu : ℝ) (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM c : ℝ) : ℝ :=
  ‖meePrimerVector mu x lam‖ / m + lamM / c

/-- Definitional unfolding of `powerSwitchingFunction`. -/
theorem powerSwitchingFunction_def (mu : ℝ) (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ)
    (lamM c : ℝ) :
    powerSwitchingFunction mu x m lam lamM c = ‖meePrimerVector mu x lam‖ / m + lamM / c := rfl

/-- Bridge identity identifying `powerSwitchingFunction` with `powerSwitchingFun` for the MEE
control influence matrix. -/
theorem powerSwitchingFunction_eq_powerSwitchingFun
    (mu : ℝ) (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM c : ℝ) :
    powerSwitchingFunction mu x m lam lamM c =
      powerSwitchingFun (fun y _ ↦ meeControlMat mu y) x m lam lamM c 0 := by
  rw [powerSwitchingFunction_def, powerSwitchingFun_apply, meePrimerVector_eq_neg_primerVector,
    norm_neg]

/-- Smoothed control triple
$\mathbf{U}^s(\rho_b, \rho_c) = (\hat{\bm{\alpha}}^s(\rho_c), P^s(\rho_b, \rho_c), c^*(\rho_c))$. -/
@[expose] def smoothedControlTriple (p alphaDesired : EuclideanSpace ℝ (Fin 3))
    (pMax pAva pAvaMin cMin cMax S cOp tl tu t rhoB rhoC : ℝ) :
    EuclideanSpace ℝ (Fin 3) × ℝ × ℝ :=
  (smoothThrustDirection p alphaDesired tl tu t rhoC,
   smoothPowerWithZeroThrust pMax pAva pAvaMin S tl tu t rhoB rhoC,
   smoothCompositeC cMin cMax cOp rhoC)

/-- Definitional unfolding of `smoothedControlTriple`. -/
theorem smoothedControlTriple_def (p alphaDesired : EuclideanSpace ℝ (Fin 3))
    (pMax pAva pAvaMin cMin cMax S cOp tl tu t rhoB rhoC : ℝ) :
    smoothedControlTriple p alphaDesired pMax pAva pAvaMin cMin cMax S cOp tl tu t rhoB rhoC =
      (smoothThrustDirection p alphaDesired tl tu t rhoC,
       smoothPowerWithZeroThrust pMax pAva pAvaMin S tl tu t rhoB rhoC,
       smoothCompositeC cMin cMax cOp rhoC) := rfl

/-- Ideal extremal control triple
$\mathbf{U}^* = (\hat{\bm{\alpha}}^*, P^*, c^*)$ in the sharp switching limit. -/
@[expose] def extremalControlTriple (p alphaDesired : EuclideanSpace ℝ (Fin 3))
    (pMax pAva pAvaMin cMin cMax S cOp tl tu t : ℝ) :
    EuclideanSpace ℝ (Fin 3) × ℝ × ℝ :=
  (idealThrustDirection p alphaDesired tl tu t,
   idealPowerWithZeroThrust pMax pAva pAvaMin S tl tu t,
   max cMin (min cOp cMax))

/-- Definitional unfolding of `extremalControlTriple`. -/
theorem extremalControlTriple_def (p alphaDesired : EuclideanSpace ℝ (Fin 3))
    (pMax pAva pAvaMin cMin cMax S cOp tl tu t : ℝ) :
    extremalControlTriple p alphaDesired pMax pAva pAvaMin cMin cMax S cOp tl tu t =
      (idealThrustDirection p alphaDesired tl tu t,
       idealPowerWithZeroThrust pMax pAva pAvaMin S tl tu t,
       max cMin (min cOp cMax)) := rfl

/-- MEE Pontryagin control Hamiltonian
$H = \boldsymbol{\lambda}^{\top} \dot{\mathbf{x}} + \lambda_m \dot{m}$
with state-coupled secondary-body perturbations evaluated at
$(\mathbf{r}(\mathbf{x}), \mathbf{v}(\mu, \mathbf{x}))$. -/
@[expose] def meeVivtHamiltonian {ι : Type*} [Fintype ι] (mu : ℝ) (bodies : ι → SecondaryBody)
    (rSun : EuclideanSpace ℝ (Fin 3)) (eta : ℝ) (x : Fin 6 → ℝ) (m : ℝ)
    (lam : Fin 6 → ℝ) (lamM : ℝ) (alphaHat : EuclideanSpace ℝ (Fin 3)) (P c t : ℝ) : ℝ :=
  let sm := vivtStateMassRHS mu bodies rSun eta P c alphaHat x m t
  (∑ i : Fin 6, lam i * sm.1 i) + lamM * sm.2

/-- Definitional unfolding of `meeVivtHamiltonian`. -/
theorem meeVivtHamiltonian_def {ι : Type*} [Fintype ι] (mu : ℝ) (bodies : ι → SecondaryBody)
    (rSun : EuclideanSpace ℝ (Fin 3)) (eta : ℝ) (x : Fin 6 → ℝ) (m : ℝ)
    (lam : Fin 6 → ℝ) (lamM : ℝ) (alphaHat : EuclideanSpace ℝ (Fin 3)) (P c t : ℝ) :
    meeVivtHamiltonian mu bodies rSun eta x m lam lamM alphaHat P c t =
      (∑ i : Fin 6, lam i * (vivtStateMassRHS mu bodies rSun eta P c alphaHat x m t).1 i) +
        lamM * (vivtStateMassRHS mu bodies rSun eta P c alphaHat x m t).2 := rfl

/-- Bridge identity splitting `meeVivtHamiltonian` into `vivtHamiltonian` plus
state-coupled `secondaryBodyHamiltonian`. -/
theorem meeVivtHamiltonian_eq_vivtHamiltonian_add
    {ι : Type*} [Fintype ι] (mu : ℝ) (bodies : ι → SecondaryBody)
    (rSun : EuclideanSpace ℝ (Fin 3)) (eta : ℝ) (x : Fin 6 → ℝ) (m : ℝ)
    (lam : Fin 6 → ℝ) (lamM : ℝ) (alphaHat : EuclideanSpace ℝ (Fin 3)) (P c t : ℝ) :
    meeVivtHamiltonian mu bodies rSun eta x m lam lamM alphaHat P c t =
      vivtHamiltonian (fun y _ ↦ meeDrift mu y) (fun y _ ↦ meeControlMat mu y)
          eta x m lam lamM alphaHat P c t +
        secondaryBodyHamiltonian (fun y _ ↦ meeControlMat mu y) x lam
          (secondaryBodyLvlhAccel bodies rSun (meePosition x) (meeVelocity mu x)) t := by
  rw [meeVivtHamiltonian_def, vivtStateMassRHS_def]
  exact totalHamiltonian_eq_vivt_add_secondaryBody
    (fun y _ ↦ meeDrift mu y) (fun y _ ↦ meeControlMat mu y)
    eta x m lam lamM alphaHat P c t bodies rSun (meePosition x) (meeVelocity mu x)

/-- Complete state-costate right-hand side
$(\dot{\mathbf{x}}, \dot{m}, \dot{\boldsymbol{\lambda}}, \dot{\lambda}_m)$ with state-coupled
secondary-body perturbations $\mathbf{a}_{\mathrm{sb}}(\mathbf{r}(\mathbf{x}),
\mathbf{v}(\mu, \mathbf{x}))$ and state-and-time-dependent maximum available power
$P_{\mathrm{ava}}(\mathbf{x}, t)$, evaluated at steering direction $\hat{\bm{\alpha}}$,
dimensionless throttle factor $\theta$ ($P = \theta\,P_{\mathrm{ava}}(\mathbf{x}, t)$), and
exhaust velocity $c$. Differentiating `meeVivtHamiltonian` with respect to the MEE state
$\mathbf{y}$ retains both $-\bigl[\frac{\partial \mathbf{a}_{\mathrm{sb}}}{\partial \mathbf{x}}
\bigr]^{\top}\mathbb{B}^{\top}\bm{\lambda}$ and the available-power sensitivity
$-\theta \frac{\partial H}{\partial P}\bigl[\frac{\partial P_{\mathrm{ava}}}{\partial \mathbf{x}}
\bigr]^{\top}$. -/
@[expose] def vivtTrajectoryRHS {ι : Type*} [Fintype ι] (mu : ℝ) (bodies : ι → SecondaryBody)
    (rSun : EuclideanSpace ℝ (Fin 3)) (eta : ℝ) (pAva : (Fin 6 → ℝ) → ℝ → ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ)
    (alphaHat : EuclideanSpace ℝ (Fin 3)) (pThrottle c t : ℝ) :
    (Fin 6 → ℝ) × ℝ × (Fin 6 → ℝ) × ℝ :=
  let P := pThrottle * pAva x t
  let sm := vivtStateMassRHS mu bodies rSun eta P c alphaHat x m t
  (sm.1, sm.2,
   fun i ↦ -(fderiv ℝ (fun y : Fin 6 → ℝ ↦
     meeVivtHamiltonian mu bodies rSun eta y m lam lamM alphaHat (pThrottle * pAva y t) c t) x
       (Pi.single i 1)),
   -(2 * eta * P / (m ^ 2 * c)) * inner ℝ (meePrimerVector mu x lam) alphaHat)

/-- Definitional unfolding of `vivtTrajectoryRHS`. -/
theorem vivtTrajectoryRHS_def {ι : Type*} [Fintype ι] (mu : ℝ) (bodies : ι → SecondaryBody)
    (rSun : EuclideanSpace ℝ (Fin 3)) (eta : ℝ) (pAva : (Fin 6 → ℝ) → ℝ → ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ)
    (alphaHat : EuclideanSpace ℝ (Fin 3)) (pThrottle c t : ℝ) :
    vivtTrajectoryRHS mu bodies rSun eta pAva x m lam lamM alphaHat pThrottle c t =
      (let P := pThrottle * pAva x t
       let sm := vivtStateMassRHS mu bodies rSun eta P c alphaHat x m t
       (sm.1, sm.2, fun i ↦ -(fderiv ℝ (fun y : Fin 6 → ℝ ↦
         meeVivtHamiltonian mu bodies rSun eta y m lam lamM alphaHat (pThrottle * pAva y t) c t) x
           (Pi.single i 1)),
        -(2 * eta * P / (m ^ 2 * c)) * inner ℝ (meePrimerVector mu x lam) alphaHat)) := rfl

/-- Smoothed TPBVP state-costate right-hand side
$(\dot{\mathbf{x}}^s, \dot{m}^s, \dot{\boldsymbol{\lambda}}^s, \dot{\lambda}_m^s)$ with
state-coupled secondary-body perturbations and state-and-time-dependent solar available power
$P_{\mathrm{ava}}(\mathbf{x}, t)$. -/
@[expose] def smoothedTrajectoryRHS {ι : Type*} [Fintype ι] (mu : ℝ) (bodies : ι → SecondaryBody)
    (rSun : EuclideanSpace ℝ (Fin 3)) (eta : ℝ) (pAva : (Fin 6 → ℝ) → ℝ → ℝ)
    (pAvaMin cMin cMax : ℝ) (alphaDesired : EuclideanSpace ℝ (Fin 3)) (tl tu : ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM t rhoB rhoC : ℝ) :
    (Fin 6 → ℝ) × ℝ × (Fin 6 → ℝ) × ℝ :=
  let p := meePrimerVector mu x lam; let cOp := optimalExhaustVel mu x m lam lamM
  let c := smoothCompositeC cMin cMax cOp rhoC; let S := powerSwitchingFunction mu x m lam lamM c
  let u := smoothedControlTriple p alphaDesired 1 (pAva x t) pAvaMin cMin cMax S cOp tl tu t
    rhoB rhoC
  vivtTrajectoryRHS mu bodies rSun eta pAva x m lam lamM u.1 u.2.1 u.2.2 t

/-- Definitional unfolding of `smoothedTrajectoryRHS`. -/
theorem smoothedTrajectoryRHS_def {ι : Type*} [Fintype ι] (mu : ℝ) (bodies : ι → SecondaryBody)
    (rSun : EuclideanSpace ℝ (Fin 3)) (eta : ℝ) (pAva : (Fin 6 → ℝ) → ℝ → ℝ)
    (pAvaMin cMin cMax : ℝ) (alphaDesired : EuclideanSpace ℝ (Fin 3)) (tl tu : ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM t rhoB rhoC : ℝ) :
    smoothedTrajectoryRHS mu bodies rSun eta pAva pAvaMin cMin cMax alphaDesired tl tu
        x m lam lamM t rhoB rhoC =
      (let p := meePrimerVector mu x lam; let cOp := optimalExhaustVel mu x m lam lamM
       let c := smoothCompositeC cMin cMax cOp rhoC
       let S := powerSwitchingFunction mu x m lam lamM c
       let u := smoothedControlTriple p alphaDesired 1 (pAva x t) pAvaMin cMin cMax S cOp tl tu t
         rhoB rhoC
       vivtTrajectoryRHS mu bodies rSun eta pAva x m lam lamM u.1 u.2.1 u.2.2 t) := rfl

/-- Ideal MPBVP extremal state-costate right-hand side
$(\dot{\mathbf{x}}^*, \dot{m}^*, \dot{\boldsymbol{\lambda}}^*, \dot{\lambda}_m^*)$ with
state-coupled secondary-body perturbations and state-and-time-dependent solar available power
$P_{\mathrm{ava}}(\mathbf{x}, t)$. -/
@[expose] def extremalTrajectoryRHS {ι : Type*} [Fintype ι] (mu : ℝ) (bodies : ι → SecondaryBody)
    (rSun : EuclideanSpace ℝ (Fin 3)) (eta : ℝ) (pAva : (Fin 6 → ℝ) → ℝ → ℝ)
    (pAvaMin cMin cMax : ℝ) (alphaDesired : EuclideanSpace ℝ (Fin 3)) (tl tu : ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM t : ℝ) :
    (Fin 6 → ℝ) × ℝ × (Fin 6 → ℝ) × ℝ :=
  let p := meePrimerVector mu x lam; let cOp := optimalExhaustVel mu x m lam lamM
  let c := max cMin (min cOp cMax); let S := powerSwitchingFunction mu x m lam lamM c
  let u := extremalControlTriple p alphaDesired 1 (pAva x t) pAvaMin cMin cMax S cOp tl tu t
  vivtTrajectoryRHS mu bodies rSun eta pAva x m lam lamM u.1 u.2.1 u.2.2 t

/-- Definitional unfolding of `extremalTrajectoryRHS`. -/
theorem extremalTrajectoryRHS_def {ι : Type*} [Fintype ι] (mu : ℝ) (bodies : ι → SecondaryBody)
    (rSun : EuclideanSpace ℝ (Fin 3)) (eta : ℝ) (pAva : (Fin 6 → ℝ) → ℝ → ℝ)
    (pAvaMin cMin cMax : ℝ) (alphaDesired : EuclideanSpace ℝ (Fin 3)) (tl tu : ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM t : ℝ) :
    extremalTrajectoryRHS mu bodies rSun eta pAva pAvaMin cMin cMax alphaDesired tl tu
        x m lam lamM t =
      (let p := meePrimerVector mu x lam; let cOp := optimalExhaustVel mu x m lam lamM
       let c := max cMin (min cOp cMax); let S := powerSwitchingFunction mu x m lam lamM c
       let u := extremalControlTriple p alphaDesired 1 (pAva x t) pAvaMin cMin cMax S cOp tl tu t
       vivtTrajectoryRHS mu bodies rSun eta pAva x m lam lamM u.1 u.2.1 u.2.2 t) := rfl

/-- Exact reduction of the mass-costate rate along the unit primer vector
$\hat{\bm{\alpha}} = \mathbf{p} / \|\mathbf{p}\|$. -/
theorem massCostateRate_primerVector_eq (mu eta : ℝ) (x : Fin 6 → ℝ) (m : ℝ)
    (lam : Fin 6 → ℝ) (P c : ℝ) (hp : meePrimerVector mu x lam ≠ 0) :
    -(2 * eta * P / (m ^ 2 * c)) *
        inner ℝ (meePrimerVector mu x lam) ((‖meePrimerVector mu x lam‖⁻¹) •
          meePrimerVector mu x lam) =
      -(‖meePrimerVector mu x lam‖ / m ^ 2) * (2 * eta * P / c) := by
  have hnorm : ‖meePrimerVector mu x lam‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hnorm]

/-! ### 2. Smoothness of Coupled MEE Kinematics and Invariant Embedding Convergence -/

private lemma contDiffAt_meeDrift {mu : ℝ} (hmu : mu ≠ 0) {x : Fin 6 → ℝ}
    (hx0 : x 0 ≠ 0) (k : Fin 6) : ContDiffAt ℝ ⊤ (fun y : Fin 6 → ℝ ↦ meeDrift mu y k) x := by
  fin_cases k <;> try exact contDiffAt_const
  change ContDiffAt ℝ ⊤ (fun y : Fin 6 → ℝ ↦
      Real.sqrt (mu * y 0) * ((1 + y 1 * Real.cos (y 5) + y 2 * Real.sin (y 5)) / y 0) ^ 2) x
  let c (i : Fin 6) : ContDiffAt ℝ ⊤ (fun y : Fin 6 → ℝ ↦ y i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i).contDiff.contDiffAt
  have hw := ((contDiffAt_const (c := (1 : ℝ))).add
    ((c 1).mul (Real.contDiff_cos.contDiffAt.comp x (c 5)))).add
    ((c 2).mul (Real.contDiff_sin.contDiffAt.comp x (c 5)))
  exact (((contDiffAt_const (c := mu)).mul (c 0)).sqrt (mul_ne_zero hmu hx0)).mul
    ((hw.div (c 0) hx0).pow 2)

private lemma contDiffAt_meeControlMat {mu : ℝ} (hmu : mu ≠ 0) {x : Fin 6 → ℝ}
    (hx0 : x 0 ≠ 0) (hw0 : 1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5) ≠ 0)
    (k : Fin 6) (j : Fin 3) : ContDiffAt ℝ ⊤ (fun y : Fin 6 → ℝ ↦ meeControlMat mu y k j) x := by
  let c (i : Fin 6) : ContDiffAt ℝ ⊤ (fun y : Fin 6 → ℝ ↦ y i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i).contDiff.contDiffAt
  have hsl := Real.contDiff_sin.contDiffAt.comp x (c 5)
  have hcl := Real.contDiff_cos.contDiffAt.comp x (c 5)
  have hw := ((contDiffAt_const (c := (1 : ℝ))).add ((c 1).mul hcl)).add ((c 2).mul hsl)
  have hsSq := ((contDiffAt_const (c := (1 : ℝ))).add ((c 3).pow 2)).add ((c 4).pow 2)
  have hm1 := ((c 0).div_const mu).sqrt (div_ne_zero hx0 hmu)
  have hm2 := ((c 3).mul hsl).sub ((c 4).mul hcl)
  have h2w0 := mul_ne_zero two_ne_zero hw0
  fin_cases k <;> fin_cases j <;> simp only [meeControlMat_def] <;>
    try exact contDiffAt_const
  · exact (((contDiffAt_const (c := (2 : ℝ))).mul (c 0)).div hw hw0).mul hm1
  · exact hm1.mul hsl
  · exact hm1.mul ((((hw.add (contDiffAt_const (c := (1 : ℝ)))).mul hcl).add (c 1)).div hw hw0)
  · exact ((((c 2).div hw hw0).neg).mul hm1).mul hm2
  · exact (hm1.mul hcl).neg
  · exact hm1.mul ((((hw.add (contDiffAt_const (c := (1 : ℝ)))).mul hsl).add (c 2)).div hw hw0)
  · exact (((c 1).div hw hw0).mul hm1).mul hm2
  · exact hm1.mul ((hsSq.mul hcl).div ((contDiffAt_const (c := (2 : ℝ))).mul hw) h2w0)
  · exact hm1.mul ((hsSq.mul hsl).div ((contDiffAt_const (c := (2 : ℝ))).mul hw) h2w0)
  · exact (((contDiffAt_const (c := (1 : ℝ))).div hw hw0).mul hm1).mul hm2

/-- Smoothness ($C^\infty$) of the MEE-to-Cartesian position map `meePosition` whenever
$w = 1 + f \cos l + g \sin l \neq 0$. -/
theorem contDiffAt_meePosition {x : Fin 6 → ℝ}
    (hw0 : 1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5) ≠ 0) :
    ContDiffAt ℝ ⊤ meePosition x := by
  let c (i : Fin 6) : ContDiffAt ℝ ⊤ (fun y : Fin 6 → ℝ ↦ y i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i).contDiff.contDiffAt
  have hsl := Real.contDiff_sin.contDiffAt.comp x (c 5)
  have hcl := Real.contDiff_cos.contDiffAt.comp x (c 5)
  have hw := ((contDiffAt_const (c := (1 : ℝ))).add ((c 1).mul hcl)).add ((c 2).mul hsl)
  have hsSq := ((contDiffAt_const (c := (1 : ℝ))).add ((c 3).pow 2)).add ((c 4).pow 2)
  have haSq := ((c 3).pow 2).sub ((c 4).pow 2)
  have hden : (1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5)) * (1 + x 3 ^ 2 + x 4 ^ 2) ≠ 0 :=
    mul_ne_zero hw0 (by positivity)
  have hcoeff := (c 0).div (hw.mul hsSq) hden
  have h2hk := ((contDiffAt_const (c := (2 : ℝ))).mul (c 3)).mul (c 4)
  refine contDiffAt_piLp' 2 fun j ↦ ?_
  fin_cases j <;> simp only [meePosition_def, WithLp.ofLp_toLp]
  · exact hcoeff.mul ((((contDiffAt_const (c := (1 : ℝ))).add haSq).mul hcl).add (h2hk.mul hsl))
  · exact hcoeff.mul ((((contDiffAt_const (c := (1 : ℝ))).sub haSq).mul hsl).add (h2hk.mul hcl))
  · exact hcoeff.mul ((contDiffAt_const (c := (2 : ℝ))).mul (((c 3).mul hsl).sub ((c 4).mul hcl)))

private lemma contDiffAt_meeVelocity {mu : ℝ} (hmu : mu ≠ 0) {x : Fin 6 → ℝ} (hx0 : x 0 ≠ 0) :
    ContDiffAt ℝ ⊤ (meeVelocity mu) x := by
  let c (i : Fin 6) : ContDiffAt ℝ ⊤ (fun y : Fin 6 → ℝ ↦ y i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i).contDiff.contDiffAt
  have hsl := Real.contDiff_sin.contDiffAt.comp x (c 5)
  have hcl := Real.contDiff_cos.contDiffAt.comp x (c 5)
  have hsSq := ((contDiffAt_const (c := (1 : ℝ))).add ((c 3).pow 2)).add ((c 4).pow 2)
  have haSq := ((c 3).pow 2).sub ((c 4).pow 2)
  have hfac := (((contDiffAt_const (c := mu)).div (c 0) hx0).sqrt (div_ne_zero hmu hx0)).div
    hsSq (by positivity) |>.neg
  have h2hk := ((contDiffAt_const (c := (2 : ℝ))).mul (c 3)).mul (c 4)
  refine contDiffAt_piLp' 2 fun j ↦ ?_
  fin_cases j <;> simp only [meeVelocity_def, WithLp.ofLp_toLp]
  · exact hfac.mul (((((((contDiffAt_const (c := (1 : ℝ))).add haSq).mul hsl).sub
      (h2hk.mul hcl)).add (c 2)).sub ((((contDiffAt_const (c := (2 : ℝ))).mul (c 1)).mul
      (c 3)).mul (c 4))).add (haSq.mul (c 2)))
  · exact hfac.mul (((((((contDiffAt_const (c := (1 : ℝ))).sub haSq).neg.mul hcl).add
      (h2hk.mul hsl)).sub (c 1)).add ((((contDiffAt_const (c := (2 : ℝ))).mul (c 2)).mul
      (c 3)).mul (c 4))).add (haSq.mul (c 1)))
  · exact hfac.mul ((contDiffAt_const (c := (-2 : ℝ))).mul
      (((((c 3).mul hcl).add ((c 4).mul hsl)).add ((c 1).mul (c 3))).add ((c 2).mul (c 4))))

private lemma contDiffAt_vecCross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → EuclideanSpace ℝ (Fin 3)} {z₀ : E} {n : WithTop ℕ∞}
    (hu : ContDiffAt ℝ n u z₀) (hv : ContDiffAt ℝ n v z₀) :
    ContDiffAt ℝ n (fun q ↦ vecCross (u q) (v q)) z₀ := by
  have huJ : ∀ j : Fin 3, ContDiffAt ℝ n (fun q ↦ (u q).ofLp j) z₀ := fun j ↦
    (contDiffAt_piLp_apply (p := 2) (i := j)).comp z₀ hu
  have hvJ : ∀ j : Fin 3, ContDiffAt ℝ n (fun q ↦ (v q).ofLp j) z₀ := fun j ↦
    (contDiffAt_piLp_apply (p := 2) (i := j)).comp z₀ hv
  refine contDiffAt_piLp' 2 fun j ↦ ?_
  fin_cases j <;> simp only [vecCross_def, WithLp.ofLp_toLp, cross_apply]
  · exact ((huJ 1).mul (hvJ 2)).sub ((huJ 2).mul (hvJ 1))
  · exact ((huJ 2).mul (hvJ 0)).sub ((huJ 0).mul (hvJ 2))
  · exact ((huJ 0).mul (hvJ 1)).sub ((huJ 1).mul (hvJ 0))

private lemma contDiffAt_secondaryBodyLvlhAccel_mee {ι : Type*} [Fintype ι] {mu : ℝ}
    (hmu : 0 < mu) (bodies : ι → SecondaryBody) (rSun : EuclideanSpace ℝ (Fin 3))
    {x : Fin 6 → ℝ} (hx0 : 0 < x 0)
    (hw0 : 1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5) ≠ 0)
    (hrSun : meePosition x ≠ rSun) (hrj : ∀ j : ι, meePosition x ≠ (bodies j).pos) :
    ContDiffAt ℝ ⊤
      (fun y : Fin 6 → ℝ ↦
        secondaryBodyLvlhAccel bodies rSun (meePosition y) (meeVelocity mu y)) x := by
  have hr : ContDiffAt ℝ ⊤ meePosition x := contDiffAt_meePosition hw0
  have hv : ContDiffAt ℝ ⊤ (meeVelocity mu) x := contDiffAt_meeVelocity hmu.ne' hx0.ne'
  have hrv : vecCross (meePosition x) (meeVelocity mu x) ≠ 0 :=
    vecCross_meePosition_meeVelocity_ne_zero hmu hx0 hw0
  have hr0 : meePosition x ≠ 0 := r_ne_zero_of_vecCross_ne_zero hrv
  have hcross : ContDiffAt ℝ ⊤ (fun y ↦ vecCross (meePosition y) (meeVelocity mu y)) x :=
    contDiffAt_vecCross hr hv
  have hur : ContDiffAt ℝ ⊤ (fun y ↦ lvlhRadial (meePosition y)) x :=
    ((hr.norm ℝ hr0).inv (norm_ne_zero_iff.mpr hr0)).smul hr
  have huh : ContDiffAt ℝ ⊤ (fun y ↦ lvlhNormal (meePosition y) (meeVelocity mu y)) x :=
    ((hcross.norm ℝ hrv).inv (norm_ne_zero_iff.mpr hrv)).smul hcross
  have hut : ContDiffAt ℝ ⊤ (fun y ↦ lvlhTransverse (meePosition y) (meeVelocity mu y)) x :=
    contDiffAt_vecCross huh hur
  have hinert : ContDiffAt ℝ ⊤
      (fun y ↦ secondaryBodyInertialAccel bodies rSun (meePosition y)) x := by
    simp_rw [secondaryBodyInertialAccel_def]
    refine ContDiffAt.sum fun j _ ↦ ?_
    have hdSun : ContDiffAt ℝ ⊤ (fun y ↦ meePosition y - rSun) x := hr.sub contDiffAt_const
    have hdJ : ContDiffAt ℝ ⊤ (fun y ↦ meePosition y - (bodies j).pos) x := hr.sub contDiffAt_const
    have hSunNe : meePosition x - rSun ≠ 0 := sub_ne_zero.mpr hrSun
    have hJNe : meePosition x - (bodies j).pos ≠ 0 := sub_ne_zero.mpr (hrj j)
    exact (contDiffAt_const (c := (bodies j).mu)).smul
      ((((((hdSun.norm ℝ hSunNe).pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr hSunNe))).smul
        hdSun).add
      ((((hdJ.norm ℝ hJNe).pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr hJNe))).smul hdJ)))
  have hinertJ : ∀ j : Fin 3, ContDiffAt ℝ ⊤
      (fun y ↦ (secondaryBodyInertialAccel bodies rSun (meePosition y)).ofLp j) x := fun j ↦
    (contDiffAt_piLp_apply (p := 2) (i := j)).comp x hinert
  have hurJ : ∀ j : Fin 3, ContDiffAt ℝ ⊤ (fun y ↦ (lvlhRadial (meePosition y)).ofLp j) x :=
    fun j ↦ (contDiffAt_piLp_apply (p := 2) (i := j)).comp x hur
  have hutJ : ∀ j : Fin 3,
      ContDiffAt ℝ ⊤ (fun y ↦ (lvlhTransverse (meePosition y) (meeVelocity mu y)).ofLp j) x :=
    fun j ↦ (contDiffAt_piLp_apply (p := 2) (i := j)).comp x hut
  have huhJ : ∀ j : Fin 3,
      ContDiffAt ℝ ⊤ (fun y ↦ (lvlhNormal (meePosition y) (meeVelocity mu y)).ofLp j) x :=
    fun j ↦ (contDiffAt_piLp_apply (p := 2) (i := j)).comp x huh
  refine contDiffAt_piLp' 2 fun i ↦ ?_
  fin_cases i <;>
    simp only [secondaryBodyLvlhAccel_def, WithLp.ofLp_neg, Pi.neg_apply,
      inertialToLvlhMatrix_def, Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
      Matrix.of_apply]
  · exact (ContDiffAt.sum fun j _ ↦ (hurJ j).mul (hinertJ j)).neg
  · exact (ContDiffAt.sum fun j _ ↦ (hutJ j).mul (hinertJ j)).neg
  · exact (ContDiffAt.sum fun j _ ↦ (huhJ j).mul (hinertJ j)).neg

/-- Exact splitting of the MEE costate right-hand side of `vivtTrajectoryRHS` into the
variable-power two-body costate derivative `vivtCostateTwoBodyVarPowerRHS` plus the full
product-rule secondary-body costate derivative `secondaryBodyCostateRHS_eq_productRule`
(including both the sensitivity of $\mathbb{B}$ and the sensitivity
$-\bigl[\frac{\partial \mathbf{a}_{\mathrm{sb}}}{\partial \mathbf{x}}\bigr]^{\top}
\mathbb{B}^{\top}\bm{\lambda}$ through $(\mathbf{r}(\mathbf{x}), \mathbf{v}(\mu, \mathbf{x}))$). -/
theorem vivtTrajectoryRHS_costate_eq_split {ι : Type*} [Fintype ι] {mu : ℝ} (hmu : 0 < mu)
    (bodies : ι → SecondaryBody) (rSun : EuclideanSpace ℝ (Fin 3)) (eta : ℝ)
    (pAva : (Fin 6 → ℝ) → ℝ → ℝ) {x : Fin 6 → ℝ} (m : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ)
    (alphaHat : EuclideanSpace ℝ (Fin 3)) (pThrottle c t : ℝ)
    (hx0 : 0 < x 0) (hw0 : 1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5) ≠ 0)
    (hrSun : meePosition x ≠ rSun) (hrj : ∀ j : ι, meePosition x ≠ (bodies j).pos)
    (hpAva : DifferentiableAt ℝ (fun y ↦ pAva y t) x) (i : Fin 6) :
    let aSb : (Fin 6 → ℝ) → EuclideanSpace ℝ (Fin 3) :=
      fun y ↦ secondaryBodyLvlhAccel bodies rSun (meePosition y) (meeVelocity mu y)
    (vivtTrajectoryRHS mu bodies rSun eta pAva x m lam lamM alphaHat pThrottle c t).2.2.1 i =
      vivtCostateTwoBodyVarPowerRHS (fun y _ ↦ meeDrift mu y) (fun y _ ↦ meeControlMat mu y)
          eta pAva x m lam lamM alphaHat pThrottle c t i -
        (∑ j : Fin 3, (∑ k : Fin 6,
          lam k * fderiv ℝ (fun y ↦ meeControlMat mu y k j) x (Pi.single i 1)) *
            (aSb x).ofLp j) -
        ∑ j : Fin 3, (∑ k : Fin 6, lam k * meeControlMat mu x k j) *
          fderiv ℝ (fun y ↦ (aSb y).ofLp j) x (Pi.single i 1) := by
  intro aSb
  have hA : ∀ k : Fin 6, DifferentiableAt ℝ (fun y ↦ meeDrift mu y k) x := fun k ↦
    (contDiffAt_meeDrift hmu.ne' hx0.ne' k).differentiableAt (by simp)
  have hB : ∀ k : Fin 6, ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ meeControlMat mu y k j) x :=
    fun k j ↦ (contDiffAt_meeControlMat hmu.ne' hx0.ne' hw0 k j).differentiableAt (by simp)
  have haSb_cd := contDiffAt_secondaryBodyLvlhAccel_mee hmu bodies rSun hx0 hw0 hrSun hrj
  have haSb : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ (aSb y).ofLp j) x := fun j ↦
    ((contDiffAt_piLp_apply (p := 2) (i := j)).comp x haSb_cd).differentiableAt (by simp)
  have hTwo : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦
      vivtHamiltonian (fun y' _ ↦ meeDrift mu y') (fun y' _ ↦ meeControlMat mu y')
        eta y m lam lamM alphaHat (pThrottle * pAva y t) c t) x := by
    have hfn : (fun y : Fin 6 → ℝ ↦
        vivtHamiltonian (fun y' _ ↦ meeDrift mu y') (fun y' _ ↦ meeControlMat mu y')
          eta y m lam lamM alphaHat (pThrottle * pAva y t) c t) =
        fun y ↦ (∑ k : Fin 6, lam k * meeDrift mu y k) +
          ((1 / m) * (2 * eta / c) * (pThrottle * pAva y t)) *
            (∑ k : Fin 6, ∑ j : Fin 3, lam k * alphaHat.ofLp j * meeControlMat mu y k j) -
          (lamM * (2 * eta * pThrottle / c ^ 2)) * pAva y t := by
      ext y; rw [vivtHamiltonian_def, vivtPropulsiveAccel_def, vivtMassRate_def]
      simp only [dotProduct, Pi.add_apply, Matrix.mulVec_apply, Matrix.row_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have h1 : (∑ k : Fin 6, ∑ j : Fin 3, lam k * (meeControlMat mu y k j *
            ((1 / m) * (2 * eta * (pThrottle * pAva y t) / c) * alphaHat.ofLp j))) =
          ∑ k : Fin 6, ∑ j : Fin 3, ((1 / m) * (2 * eta / c) * (pThrottle * pAva y t)) *
            (lam k * alphaHat.ofLp j * meeControlMat mu y k j) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1]; ring
    rw [hfn]
    refine ((DifferentiableAt.fun_sum fun k _ ↦ (hA k).const_mul _).add
      (((hpAva.const_mul pThrottle).const_mul _).mul
        (DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun j _ ↦
          (hB k j).const_mul _))).sub ?_
    exact (differentiableAt_const (lamM * (2 * eta * pThrottle / c ^ 2))).mul hpAva
  have hSb : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦
      secondaryBodyHamiltonian (fun y' _ ↦ meeControlMat mu y') y lam (aSb y) t) x := by
    have hfn : (fun y : Fin 6 → ℝ ↦
        secondaryBodyHamiltonian (fun y' _ ↦ meeControlMat mu y') y lam (aSb y) t) =
        fun y ↦ ∑ k : Fin 6, ∑ j : Fin 3, lam k * (meeControlMat mu y k j * (aSb y).ofLp j) := by
      ext y; rw [secondaryBodyHamiltonian_apply, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec_apply, dotProduct, Finset.mul_sum]; simp only [Matrix.row_apply]
    rw [hfn]
    exact DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.fun_sum fun j _ ↦
      ((hB k j).mul (haSb j)).const_mul _
  have hsplit : (fun y : Fin 6 → ℝ ↦
      meeVivtHamiltonian mu bodies rSun eta y m lam lamM alphaHat (pThrottle * pAva y t) c t) =
      fun y ↦ vivtHamiltonian (fun y' _ ↦ meeDrift mu y') (fun y' _ ↦ meeControlMat mu y')
          eta y m lam lamM alphaHat (pThrottle * pAva y t) c t +
        secondaryBodyHamiltonian (fun y' _ ↦ meeControlMat mu y') y lam (aSb y) t :=
    funext fun y ↦ meeVivtHamiltonian_eq_vivtHamiltonian_add mu bodies rSun eta y m lam lamM
      alphaHat (pThrottle * pAva y t) c t
  have hadd := congrFun (secondaryBodyCostateRHS_add hTwo hSb) i
  have hprod := secondaryBodyCostateRHS_eq_productRule
    (fun y _ ↦ meeControlMat mu y) aSb lam t hB haSb i
  rw [vivtTrajectoryRHS_def]
  change costateNegGrad (fun y : Fin 6 → ℝ ↦
    meeVivtHamiltonian mu bodies rSun eta y m lam lamM alphaHat (pThrottle * pAva y t) c t) x i = _
  rw [hsplit, hadd]
  simp only [Pi.add_apply, hprod, costateNegGrad_apply, vivtCostateTwoBodyVarPowerRHS_def]
  ring

private lemma contDiffAt_meePrimerVector {mu : ℝ} (hmu : mu ≠ 0) {x : Fin 6 → ℝ} {m : ℝ}
    {lam : Fin 6 → ℝ} {lamM : ℝ} (hx0 : x 0 ≠ 0)
    (hw0 : 1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5) ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n
      (fun q : (Fin 6 → ℝ) × ℝ × (Fin 6 → ℝ) × ℝ ↦ meePrimerVector mu q.1 q.2.2.1)
      (x, m, lam, lamM) := by
  refine contDiffAt_piLp' 2 fun j ↦ ?_
  simp only [meePrimerVector_def, WithLp.ofLp_toLp, Pi.neg_apply, Matrix.mulVec_apply, dotProduct,
    Matrix.row_apply, Matrix.transpose_apply]
  exact (ContDiffAt.sum fun k _ ↦
    (ContDiffAt.comp (g := fun y : Fin 6 → ℝ ↦ meeControlMat mu y k j) (x, m, lam, lamM)
      ((contDiffAt_meeControlMat hmu hx0 hw0 k j).of_le le_top) contDiffAt_fst).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) k).contDiff.contDiffAt.comp _
        contDiffAt_snd.snd.fst)).neg

private abbrev TrajArg :=
  ((Fin 6 → ℝ) × ℝ × (Fin 6 → ℝ) × ℝ) × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ × ℝ

private lemma contDiffAt_meeVivtHamiltonian_joint {ι : Type*} [Fintype ι] {mu : ℝ} (hmu : 0 < mu)
    (bodies : ι → SecondaryBody) (rSun : EuclideanSpace ℝ (Fin 3)) (eta : ℝ)
    (pAva : (Fin 6 → ℝ) → ℝ → ℝ) {q₀ : TrajArg} {y₀ : Fin 6 → ℝ} {n : WithTop ℕ∞}
    (hy0 : 0 < y₀ 0) (hw0 : 1 + y₀ 1 * Real.cos (y₀ 5) + y₀ 2 * Real.sin (y₀ 5) ≠ 0)
    (hrSun : meePosition y₀ ≠ rSun) (hrj : ∀ j : ι, meePosition y₀ ≠ (bodies j).pos)
    (hm0 : q₀.1.2.1 ≠ 0) (hc0 : q₀.2.2.2.1 ≠ 0)
    (hpAva : ContDiffAt ℝ n (fun p : (Fin 6 → ℝ) × ℝ ↦ pAva p.1 p.2) (y₀, q₀.2.2.2.2)) :
    ContDiffAt ℝ n
      (fun p : TrajArg × (Fin 6 → ℝ) ↦
        meeVivtHamiltonian mu bodies rSun eta p.2 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2
          p.1.2.1 (p.1.2.2.1 * pAva p.2 p.1.2.2.2.2) p.1.2.2.2.1 p.1.2.2.2.2)
      (q₀, y₀) := by
  let P := TrajArg × (Fin 6 → ℝ); let p₀ : P := (q₀, y₀)
  have hy : ContDiffAt ℝ n (fun p : P ↦ p.2) p₀ := contDiffAt_snd
  have hm : ContDiffAt ℝ n (fun p : P ↦ p.1.1.2.1) p₀ := contDiffAt_fst.fst.snd.fst
  have hlam : ContDiffAt ℝ n (fun p : P ↦ p.1.1.2.2.1) p₀ := contDiffAt_fst.fst.snd.snd.fst
  have hlamM : ContDiffAt ℝ n (fun p : P ↦ p.1.1.2.2.2) p₀ := contDiffAt_fst.fst.snd.snd.snd
  have halpha : ContDiffAt ℝ n (fun p : P ↦ p.1.2.1) p₀ := contDiffAt_fst.snd.fst
  have hthr : ContDiffAt ℝ n (fun p : P ↦ p.1.2.2.1) p₀ := contDiffAt_fst.snd.snd.fst
  have hc : ContDiffAt ℝ n (fun p : P ↦ p.1.2.2.2.1) p₀ := contDiffAt_fst.snd.snd.snd.fst
  have ht : ContDiffAt ℝ n (fun p : P ↦ p.1.2.2.2.2) p₀ := contDiffAt_fst.snd.snd.snd.snd
  have hlamK : ∀ k : Fin 6, ContDiffAt ℝ n (fun p : P ↦ p.1.1.2.2.1 k) p₀ := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) k).contDiff.contDiffAt.comp p₀ hlam
  have halphaJ : ∀ j : Fin 3, ContDiffAt ℝ n (fun p : P ↦ p.1.2.1.ofLp j) p₀ := fun j ↦
    (contDiffAt_piLp_apply (p := 2) (i := j)).comp p₀ halpha
  have hpAva_c : ContDiffAt ℝ n (fun p : P ↦ pAva p.2 p.1.2.2.2.2) p₀ :=
    hpAva.comp (g := fun p : (Fin 6 → ℝ) × ℝ ↦ pAva p.1 p.2) p₀ (hy.prodMk ht)
  have hP : ContDiffAt ℝ n (fun p : P ↦ p.1.2.2.1 * pAva p.2 p.1.2.2.2.2) p₀ := hthr.mul hpAva_c
  have hA : ∀ k : Fin 6, ContDiffAt ℝ n (fun p : P ↦ meeDrift mu p.2 k) p₀ := fun k ↦
    ((contDiffAt_meeDrift hmu.ne' hy0.ne' k).of_le le_top).comp
      (g := fun y : Fin 6 → ℝ ↦ meeDrift mu y k) p₀ hy
  have hB : ∀ k : Fin 6, ∀ j : Fin 3, ContDiffAt ℝ n (fun p : P ↦ meeControlMat mu p.2 k j) p₀ :=
    fun k j ↦ ((contDiffAt_meeControlMat hmu.ne' hy0.ne' hw0 k j).of_le le_top).comp
      (g := fun y : Fin 6 → ℝ ↦ meeControlMat mu y k j) p₀ hy
  have haSb_all :=
    ((contDiffAt_secondaryBodyLvlhAccel_mee hmu bodies rSun hy0 hw0 hrSun hrj).of_le le_top).comp
      (g := fun y : Fin 6 → ℝ ↦
        secondaryBodyLvlhAccel bodies rSun (meePosition y) (meeVelocity mu y)) p₀ hy
  have haSb : ∀ j : Fin 3, ContDiffAt ℝ n (fun p : P ↦
      (secondaryBodyLvlhAccel bodies rSun (meePosition p.2) (meeVelocity mu p.2)).ofLp j) p₀ :=
    fun j ↦ (contDiffAt_piLp_apply (p := 2) (i := j)).comp p₀ haSb_all
  have hcoeff := ((contDiffAt_const (c := (1 : ℝ))).div hm hm0).mul
    (((contDiffAt_const (c := (2 : ℝ) * eta)).mul hP).div hc hc0)
  have hfn : (fun p : P ↦ meeVivtHamiltonian mu bodies rSun eta p.2 p.1.1.2.1 p.1.1.2.2.1
        p.1.1.2.2.2 p.1.2.1 (p.1.2.2.1 * pAva p.2 p.1.2.2.2.2) p.1.2.2.2.1 p.1.2.2.2.2) =
      fun p : P ↦ (∑ k : Fin 6, p.1.1.2.2.1 k *
          (meeDrift mu p.2 k +
            (∑ j : Fin 3, meeControlMat mu p.2 k j *
              (((1 / p.1.1.2.1) * (2 * eta * (p.1.2.2.1 * pAva p.2 p.1.2.2.2.2) / p.1.2.2.2.1)) *
                p.1.2.1.ofLp j)) +
            (∑ j : Fin 3, meeControlMat mu p.2 k j *
              (secondaryBodyLvlhAccel bodies rSun
                (meePosition p.2) (meeVelocity mu p.2)).ofLp j))) +
        p.1.1.2.2.2 * -(2 * eta * (p.1.2.2.1 * pAva p.2 p.1.2.2.2.2) / p.1.2.2.2.1 ^ 2) := by
    ext p
    rw [meeVivtHamiltonian_def, vivtStateMassRHS_fst_eq, vivtStateMassRHS_def, vivtMassRate_def,
      vivtPropulsiveAccel_def]
    simp only [Pi.add_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
  rw [hfn]
  refine (ContDiffAt.sum fun k _ ↦ (hlamK k).mul
    (((hA k).add (ContDiffAt.sum fun j _ ↦ (hB k j).mul (hcoeff.mul (halphaJ j)))).add
      (ContDiffAt.sum fun j _ ↦ (hB k j).mul (haSb j)))).add ?_
  exact hlamM.mul
    ((((contDiffAt_const (c := (2 : ℝ) * eta)).mul hP).div (hc.pow 2) (pow_ne_zero 2 hc0)).neg)

private lemma contDiffAt_vivtTrajectoryRHS_arg {ι : Type*} [Fintype ι] {mu : ℝ} (hmu : 0 < mu)
    (bodies : ι → SecondaryBody) (rSun : EuclideanSpace ℝ (Fin 3)) (eta : ℝ)
    (pAva : (Fin 6 → ℝ) → ℝ → ℝ) {q₀ : TrajArg} {n : WithTop ℕ∞} (hx0 : 0 < q₀.1.1 0)
    (hw0 : 1 + q₀.1.1 1 * Real.cos (q₀.1.1 5) + q₀.1.1 2 * Real.sin (q₀.1.1 5) ≠ 0)
    (hrSun : meePosition q₀.1.1 ≠ rSun) (hrj : ∀ j : ι, meePosition q₀.1.1 ≠ (bodies j).pos)
    (hm0 : q₀.1.2.1 ≠ 0) (hc0 : q₀.2.2.2.1 ≠ 0)
    (hpAva : ContDiffAt ℝ (n + 1) (fun p : (Fin 6 → ℝ) × ℝ ↦ pAva p.1 p.2) (q₀.1.1, q₀.2.2.2.2)) :
    ContDiffAt ℝ n
      (fun q : TrajArg ↦ vivtTrajectoryRHS mu bodies rSun eta pAva
        q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) q₀ := by
  have hpAva_n : ContDiffAt ℝ n (fun p : (Fin 6 → ℝ) × ℝ ↦ pAva p.1 p.2) (q₀.1.1, q₀.2.2.2.2) :=
    hpAva.of_le le_self_add
  have hx : ContDiffAt ℝ n (fun q : TrajArg ↦ q.1.1) q₀ := contDiffAt_fst.fst
  have hm : ContDiffAt ℝ n (fun q : TrajArg ↦ q.1.2.1) q₀ := contDiffAt_fst.snd.fst
  have halpha : ContDiffAt ℝ n (fun q : TrajArg ↦ q.2.1) q₀ := contDiffAt_snd.fst
  have hthr : ContDiffAt ℝ n (fun q : TrajArg ↦ q.2.2.1) q₀ := contDiffAt_snd.snd.fst
  have hc : ContDiffAt ℝ n (fun q : TrajArg ↦ q.2.2.2.1) q₀ := contDiffAt_snd.snd.snd.fst
  have ht : ContDiffAt ℝ n (fun q : TrajArg ↦ q.2.2.2.2) q₀ := contDiffAt_snd.snd.snd.snd
  have hp : ContDiffAt ℝ n (fun q : TrajArg ↦ meePrimerVector mu q.1.1 q.1.2.2.1) q₀ :=
    (contDiffAt_meePrimerVector hmu.ne' hx0.ne' hw0 n).comp
      (g := fun q' : (Fin 6 → ℝ) × ℝ × (Fin 6 → ℝ) × ℝ ↦ meePrimerVector mu q'.1 q'.2.2.1)
      q₀ contDiffAt_fst
  have hP : ContDiffAt ℝ n (fun q : TrajArg ↦ q.2.2.1 * pAva q.1.1 q.2.2.2.2) q₀ :=
    hthr.mul (hpAva_n.comp (g := fun p : (Fin 6 → ℝ) × ℝ ↦ pAva p.1 p.2) q₀ (hx.prodMk ht))
  have hcoeff := ((contDiffAt_const (c := (1 : ℝ))).div hm hm0).mul
    (((contDiffAt_const (c := (2 : ℝ) * eta)).mul hP).div hc hc0)
  have halphaJ : ∀ j : Fin 3, ContDiffAt ℝ n (fun q : TrajArg ↦ q.2.1.ofLp j) q₀ := fun j ↦
    (contDiffAt_piLp_apply (p := 2) (i := j)).comp q₀ halpha
  have haSb_all :=
    ((contDiffAt_secondaryBodyLvlhAccel_mee hmu bodies rSun hx0 hw0 hrSun hrj).of_le le_top).comp
      (g := fun y : Fin 6 → ℝ ↦
        secondaryBodyLvlhAccel bodies rSun (meePosition y) (meeVelocity mu y)) q₀ hx
  have haSbJ : ∀ j : Fin 3, ContDiffAt ℝ n (fun q : TrajArg ↦
      (secondaryBodyLvlhAccel bodies rSun (meePosition q.1.1) (meeVelocity mu q.1.1)).ofLp j) q₀ :=
    fun j ↦ (contDiffAt_piLp_apply (p := 2) (i := j)).comp q₀ haSb_all
  refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ ?_))
  · refine contDiffAt_pi.2 fun k ↦ ?_
    simp only [vivtStateMassRHS_fst_eq, vivtPropulsiveAccel_def, Pi.add_apply, Matrix.mulVec_apply,
      dotProduct, Matrix.row_apply, WithLp.ofLp_smul]
    have hA := ((contDiffAt_meeDrift hmu.ne' hx0.ne' k).of_le le_top).comp
      (g := fun y : Fin 6 → ℝ ↦ meeDrift mu y k) q₀ hx
    have hB : ∀ j : Fin 3, ContDiffAt ℝ n (fun q : TrajArg ↦ meeControlMat mu q.1.1 k j) q₀ :=
      fun j ↦ ((contDiffAt_meeControlMat hmu.ne' hx0.ne' hw0 k j).of_le le_top).comp
        (g := fun y : Fin 6 → ℝ ↦ meeControlMat mu y k j) q₀ hx
    exact (hA.add (ContDiffAt.sum fun j _ ↦ (hB j).mul (hcoeff.mul (halphaJ j)))).add
      (ContDiffAt.sum fun j _ ↦ (hB j).mul (haSbJ j))
  · simp only [vivtStateMassRHS_def, vivtMassRate_def]
    exact (((contDiffAt_const (c := (2 : ℝ) * eta)).mul hP).div (hc.pow 2)
      (pow_ne_zero 2 hc0)).neg
  · have hHjoint := contDiffAt_meeVivtHamiltonian_joint hmu bodies rSun eta pAva
      (q₀ := q₀) (y₀ := q₀.1.1) (n := n + 1) hx0 hw0 hrSun hrj hm0 hc0 hpAva
    have hfderiv_q : ContDiffAt ℝ n
        (fun q : TrajArg ↦
          fderiv ℝ (fun y : Fin 6 → ℝ ↦
            meeVivtHamiltonian mu bodies rSun eta y q.1.2.1 q.1.2.2.1 q.1.2.2.2
              q.2.1 (q.2.2.1 * pAva y q.2.2.2.2) q.2.2.2.1 q.2.2.2.2) q.1.1)
        q₀ :=
      ContDiffAt.fderiv
        (f := fun q : TrajArg ↦ fun y : Fin 6 → ℝ ↦
          meeVivtHamiltonian mu bodies rSun eta y q.1.2.1 q.1.2.2.1 q.1.2.2.2
            q.2.1 (q.2.2.1 * pAva y q.2.2.2.2) q.2.2.2.1 q.2.2.2.2)
        (g := fun q : TrajArg ↦ q.1.1) hHjoint hx le_rfl
    refine contDiffAt_pi.2 fun i ↦ ?_
    exact (hfderiv_q.clm_apply contDiffAt_const).neg
  · exact (((contDiffAt_const (c := (2 : ℝ) * eta)).mul hP).div ((hm.pow 2).mul hc)
      (mul_ne_zero (pow_ne_zero 2 hm0) hc0)).neg.mul (hp.inner ℝ halpha)

/-- **$C^\infty$ (and $C^n$) regularity of the coupled smoothed TPBVP ODE vector field** with
state-coupled secondary-body perturbations $\mathbf{a}_{\mathrm{sb}}(\mathbf{r}(\mathbf{x}),
\mathbf{v}(\mu, \mathbf{x}))$ and state-and-time-dependent available power
$P_{\mathrm{ava}}(\mathbf{x}, t)$. -/
theorem contDiffAt_smoothedTrajectoryRHS {ι : Type*} [Fintype ι] {mu : ℝ} (hmu : 0 < mu)
    (bodies : ι → SecondaryBody) (rSun : EuclideanSpace ℝ (Fin 3)) (eta : ℝ)
    (pAva : (Fin 6 → ℝ) → ℝ → ℝ) (pAvaMin cMin cMax : ℝ)
    (alphaDesired : EuclideanSpace ℝ (Fin 3)) (tl tu : ℝ)
    {x : Fin 6 → ℝ} {m : ℝ} {lam : Fin 6 → ℝ} {lamM t rhoB rhoC : ℝ}
    (hx0 : 0 < x 0) (hw0 : 1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5) ≠ 0)
    (hrSun : meePosition x ≠ rSun) (hrj : ∀ j : ι, meePosition x ≠ (bodies j).pos)
    (hp0 : meePrimerVector mu x lam ≠ 0) (hm0 : m ≠ 0)
    (hc0 : smoothCompositeC cMin cMax (optimalExhaustVel mu x m lam lamM) rhoC ≠ 0)
    (hrhoB : rhoB ≠ 0) (hrhoC : rhoC ≠ 0) (n : WithTop ℕ∞)
    (hpAva : ContDiffAt ℝ (n + 1) (fun p : (Fin 6 → ℝ) × ℝ ↦ pAva p.1 p.2) (x, t)) :
    ContDiffAt ℝ n
      (fun q : ((Fin 6 → ℝ) × ℝ × (Fin 6 → ℝ) × ℝ) × ℝ ↦
        smoothedTrajectoryRHS mu bodies rSun eta pAva pAvaMin cMin cMax alphaDesired
          tl tu q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 rhoB rhoC)
      ((x, m, lam, lamM), t) := by
  let Z := ((Fin 6 → ℝ) × ℝ × (Fin 6 → ℝ) × ℝ) × ℝ; let z₀ : Z := ((x, m, lam, lamM), t)
  have hx : ContDiffAt ℝ n (fun q : Z ↦ q.1.1) z₀ := contDiffAt_fst.fst
  have hm : ContDiffAt ℝ n (fun q : Z ↦ q.1.2.1) z₀ := contDiffAt_fst.snd.fst
  have hlamM : ContDiffAt ℝ n (fun q : Z ↦ q.1.2.2.2) z₀ := contDiffAt_fst.snd.snd.snd
  have ht : ContDiffAt ℝ n (fun q : Z ↦ q.2) z₀ := contDiffAt_snd
  have hp : ContDiffAt ℝ n (fun q : Z ↦ meePrimerVector mu q.1.1 q.1.2.2.1) z₀ :=
    (contDiffAt_meePrimerVector hmu.ne' hx0.ne' hw0 n).comp
      (g := fun q' : (Fin 6 → ℝ) × ℝ × (Fin 6 → ℝ) × ℝ ↦ meePrimerVector mu q'.1 q'.2.2.1)
      z₀ contDiffAt_fst
  have hpNorm := hp.norm ℝ hp0
  have hcOp : ContDiffAt ℝ n
      (fun q : Z ↦ optimalExhaustVel mu q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2) z₀ := by
    simp_rw [optimalExhaustVel_def]
    exact ((((contDiffAt_const (c := (2 : ℝ))).mul hm).mul hlamM).neg).div hpNorm
      (norm_ne_zero_iff.mpr hp0)
  let cF : Z → ℝ := fun q ↦
    smoothCompositeC cMin cMax (optimalExhaustVel mu q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2) rhoC
  have hc := ContDiffAt.comp (g := fun cOp ↦ smoothCompositeC cMin cMax cOp rhoC) z₀
    (contDiff_smoothCompositeC cMin cMax rhoC).contDiffAt hcOp
  let SF : Z → ℝ := fun q ↦ powerSwitchingFunction mu q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 (cF q)
  have hS : ContDiffAt ℝ n SF z₀ := by
    simp_rw [SF, powerSwitchingFunction_def]; exact (hpNorm.div hm hm0).add (hlamM.div hc hc0)
  have hWin : ContDiffAt ℝ n (fun q : Z ↦ zeroThrustWindow tl tu q.2 rhoC) z₀ := by
    simp_rw [zeroThrustWindow_def, Optimization.htsWindow_eq_mul_htsActivation,
      Optimization.htsActivation_def]
    exact ((contDiffAt_const (c := (1 / 2 : ℝ))).mul ((contDiffAt_const (c := (1 : ℝ))).sub
      ((Real.contDiff_tanh.of_le le_top).contDiffAt.comp z₀
        (((contDiffAt_const (c := tl)).sub ht).div (contDiffAt_const (c := rhoC)) hrhoC)))).mul
      ((contDiffAt_const (c := (1 / 2 : ℝ))).mul ((contDiffAt_const (c := (1 : ℝ))).sub
        ((Real.contDiff_tanh.of_le le_top).contDiffAt.comp z₀
          ((ht.sub (contDiffAt_const (c := tu))).div (contDiffAt_const (c := rhoC)) hrhoC))))
  let aF : Z → EuclideanSpace ℝ (Fin 3) := fun q ↦
    smoothThrustDirection (meePrimerVector mu q.1.1 q.1.2.2.1) alphaDesired tl tu q.2 rhoC
  have hAlpha : ContDiffAt ℝ n aF z₀ := by
    simp_rw [aF, smoothThrustDirection_def]
    exact (((contDiffAt_const (c := (1 : ℝ))).sub hWin).smul
      ((hpNorm.inv (norm_ne_zero_iff.mpr hp0)).smul hp)).add
      (hWin.smul (contDiffAt_const (c := alphaDesired)))
  have hpAva_z : ContDiffAt ℝ n (fun q : Z ↦ pAva q.1.1 q.2) z₀ :=
    (hpAva.of_le le_self_add).comp (g := fun p : (Fin 6 → ℝ) × ℝ ↦ pAva p.1 p.2)
      z₀ (hx.prodMk ht)
  let thrF : Z → ℝ := fun q ↦
    smoothPowerWithZeroThrust 1 (pAva q.1.1 q.2) pAvaMin (SF q) tl tu q.2 rhoB rhoC
  have hThr : ContDiffAt ℝ n thrF z₀ := by
    have hpow_rw : ∀ q : Z, smoothBangOffBangPower 1 (SF q) rhoB =
        (1 / 2 * (1 + Real.tanh (SF q / rhoB))) * 1 := fun q ↦ by
      rw [smoothBangOffBangPower_def, Optimization.htsStep_def]
    simp_rw [thrF, smoothPowerWithZeroThrust_def, smoothPowerWithNoPower_def,
      noPowerActivation_def, Optimization.htsStep_def, hpow_rw]
    exact ((contDiffAt_const (c := (1 : ℝ))).sub hWin).mul
      ((((contDiffAt_const (c := (1 / 2 : ℝ))).mul ((contDiffAt_const (c := (1 : ℝ))).add
        ((Real.contDiff_tanh.of_le le_top).contDiffAt.comp z₀
          ((hpAva_z.sub (contDiffAt_const (c := pAvaMin))).div
            (contDiffAt_const (c := rhoB)) hrhoB)))).mul
        (((contDiffAt_const (c := (1 / 2 : ℝ))).mul ((contDiffAt_const (c := (1 : ℝ))).add
          ((Real.contDiff_tanh.of_le le_top).contDiffAt.comp z₀
            (hS.div (contDiffAt_const (c := rhoB)) hrhoB)))).mul
          (contDiffAt_const (c := (1 : ℝ))))))
  let g : Z → TrajArg := fun q ↦ (q.1, aF q, thrF q, cF q, q.2)
  have hg : ContDiffAt ℝ n g z₀ :=
    contDiffAt_fst.prodMk (hAlpha.prodMk (hThr.prodMk (hc.prodMk ht)))
  have hRHS := contDiffAt_vivtTrajectoryRHS_arg hmu bodies rSun eta pAva
    (q₀ := g z₀) (n := n) hx0 hw0 hrSun hrj hm0 hc0 hpAva
  change ContDiffAt ℝ n
    ((fun q : TrajArg ↦ vivtTrajectoryRHS mu bodies rSun eta pAva
      q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ∘ g) z₀
  exact hRHS.comp z₀ hg

/-- Open-domain `ContDiffOn ℝ n` version of `contDiffAt_smoothedTrajectoryRHS`. -/
theorem contDiffOn_smoothedTrajectoryRHS {ι : Type*} [Fintype ι] {mu : ℝ} (hmu : 0 < mu)
    (bodies : ι → SecondaryBody) (rSun : EuclideanSpace ℝ (Fin 3)) (eta : ℝ)
    (pAva : (Fin 6 → ℝ) → ℝ → ℝ) (pAvaMin cMin cMax : ℝ)
    (alphaDesired : EuclideanSpace ℝ (Fin 3)) (tl tu rhoB rhoC : ℝ)
    (hrhoB : rhoB ≠ 0) (hrhoC : rhoC ≠ 0) (n : WithTop ℕ∞)
    (hpAva : ∀ x t, 0 < x 0 → 1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5) ≠ 0 →
      meePosition x ≠ rSun → (∀ j : ι, meePosition x ≠ (bodies j).pos) →
      ContDiffAt ℝ (n + 1) (fun p : (Fin 6 → ℝ) × ℝ ↦ pAva p.1 p.2) (x, t)) :
    ContDiffOn ℝ n
      (fun q : ((Fin 6 → ℝ) × ℝ × (Fin 6 → ℝ) × ℝ) × ℝ ↦
        smoothedTrajectoryRHS mu bodies rSun eta pAva pAvaMin cMin cMax alphaDesired
          tl tu q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 rhoB rhoC)
      {q | 0 < q.1.1 0 ∧ 1 + q.1.1 1 * Real.cos (q.1.1 5) + q.1.1 2 * Real.sin (q.1.1 5) ≠ 0 ∧
        meePosition q.1.1 ≠ rSun ∧ (∀ j : ι, meePosition q.1.1 ≠ (bodies j).pos) ∧
        meePrimerVector mu q.1.1 q.1.2.2.1 ≠ 0 ∧ q.1.2.1 ≠ 0 ∧
        smoothCompositeC cMin cMax
          (optimalExhaustVel mu q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2) rhoC ≠ 0} := by
  rintro ⟨⟨x, m, lam, lamM⟩, t⟩ ⟨hx0, hw0, hrSun, hrj, hp0, hm0, hc0⟩
  exact (contDiffAt_smoothedTrajectoryRHS hmu bodies rSun eta pAva pAvaMin cMin cMax
    alphaDesired tl tu hx0 hw0 hrSun hrj hp0 hm0 hc0 hrhoB hrhoC n
    (hpAva x t hx0 hw0 hrSun hrj)).contDiffWithinAt

/-- Global time-regularity (`ContDiff ℝ n`) of $t \mapsto \dot{\mathbf{z}}^s(\mathbf{z}, t)$
at any non-singular non-collision state-costate vector
$\mathbf{z} = (x, m, \boldsymbol{\lambda}, \lambda_m)$. -/
theorem contDiff_smoothedTrajectoryRHS {ι : Type*} [Fintype ι] {mu : ℝ} (hmu : 0 < mu)
    (bodies : ι → SecondaryBody) (rSun : EuclideanSpace ℝ (Fin 3)) (eta : ℝ)
    (pAva : (Fin 6 → ℝ) → ℝ → ℝ) (pAvaMin cMin cMax : ℝ)
    (alphaDesired : EuclideanSpace ℝ (Fin 3)) (tl tu : ℝ)
    {x : Fin 6 → ℝ} {m : ℝ} {lam : Fin 6 → ℝ} {lamM rhoB rhoC : ℝ}
    (hx0 : 0 < x 0) (hw0 : 1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5) ≠ 0)
    (hrSun : meePosition x ≠ rSun) (hrj : ∀ j : ι, meePosition x ≠ (bodies j).pos)
    (hp0 : meePrimerVector mu x lam ≠ 0) (hm0 : m ≠ 0)
    (hc0 : smoothCompositeC cMin cMax (optimalExhaustVel mu x m lam lamM) rhoC ≠ 0)
    (hrhoB : rhoB ≠ 0) (hrhoC : rhoC ≠ 0) (n : WithTop ℕ∞)
    (hpAva : ∀ t : ℝ, ContDiffAt ℝ (n + 1) (fun p : (Fin 6 → ℝ) × ℝ ↦ pAva p.1 p.2) (x, t)) :
    ContDiff ℝ n
      (fun t : ℝ ↦
        smoothedTrajectoryRHS mu bodies rSun eta pAva pAvaMin cMin cMax alphaDesired
          tl tu x m lam lamM t rhoB rhoC) :=
  contDiff_iff_contDiffAt.mpr fun t ↦
    (contDiffAt_smoothedTrajectoryRHS hmu bodies rSun eta pAva pAvaMin cMin cMax
      alphaDesired tl tu hx0 hw0 hrSun hrj hp0 hm0 hc0 hrhoB hrhoC n (hpAva t)).comp t
      (contDiffAt_const.prodMk contDiffAt_id)

/-- **Invariant embedding convergence of the smoothed control triple
$\mathbf{U}^s(\rho_b, \rho_c) \to \mathbf{U}^*$.** -/
theorem tendsto_smoothedControlTriple (p alphaDesired : EuclideanSpace ℝ (Fin 3))
    (pMax pAva pAvaMin : ℝ) {cMin cMax : ℝ} (hcc : cMin < cMax) (S cOp : ℝ)
    {tl tu : ℝ} (hlt : tl < tu) (t : ℝ) :
    Tendsto
      (fun q : ℝ × ℝ ↦
        smoothedControlTriple p alphaDesired pMax pAva pAvaMin cMin cMax S cOp tl tu t q.1 q.2)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0))
      (𝓝 (extremalControlTriple p alphaDesired pMax pAva pAvaMin cMin cMax S cOp tl tu t)) := by
  simp_rw [smoothedControlTriple_def, extremalControlTriple_def]
  exact ((tendsto_smoothThrustDirection_nhdsGT_zero p alphaDesired hlt t).comp
    (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))).prodMk_nhds
    ((tendsto_smoothPowerWithZeroThrust_prod pMax pAva pAvaMin S hlt t).prodMk_nhds
      (((tendstoUniformly_smoothCompositeC hcc).tendsto_at cOp).comp
        (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))))

private lemma tendsto_htsActivation_comp_prod {α : Type*} {F : Filter α}
    {f g : α → ℝ} {a₀ : ℝ} (hf : Tendsto f F (𝓝 a₀)) (hg : Tendsto g F (𝓝[>] 0)) (ha₀ : a₀ ≠ 0) :
    Tendsto (fun x ↦ Optimization.htsActivation (f x) (g x)) F (𝓝 (if a₀ < 0 then 1 else 0)) := by
  rcases lt_or_gt_of_ne ha₀ with ha | ha
  · have hsub : Tendsto (fun x ↦ 1 - Optimization.htsActivation (f x) (g x)) F (𝓝 0) := by
      refine squeeze_zero'
        (Eventually.of_forall fun x ↦ sub_nonneg.mpr (Optimization.htsActivation_lt_one _ _).le)
        ?_ (by simpa [div_eq_mul_inv] using (Real.tendsto_exp_atBot.comp
          ((tendsto_inv_nhdsGT_zero.comp hg).const_mul_atTop_of_neg (by linarith : a₀ / 2 < 0))))
      filter_upwards [hf.eventually (gt_mem_nhds (by linarith : a₀ < a₀ / 2)),
        hg.eventually self_mem_nhdsWithin] with x hfx hgx
      refine (Optimization.one_sub_htsActivation_le (f x) (g x)).trans (Real.exp_le_exp.mpr ?_)
      dsimp only
      rw [show a₀ * 2⁻¹ * (g x)⁻¹ = (a₀ / 2) / g x by ring]
      exact div_le_div_of_nonneg_right (by linarith) hgx.le
    simpa [ha] using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub
  · have h0 : Tendsto (fun x ↦ Optimization.htsActivation (f x) (g x)) F (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun x ↦ (Optimization.htsActivation_pos _ _).le)
        ?_ (by simpa [div_eq_mul_inv] using (Real.tendsto_exp_atBot.comp
          ((tendsto_inv_nhdsGT_zero.comp hg).const_mul_atTop_of_neg (by linarith : -(a₀ / 2) < 0))))
      filter_upwards [hf.eventually (lt_mem_nhds (by linarith : a₀ / 2 < a₀)),
        hg.eventually self_mem_nhdsWithin] with x hfx hgx
      refine (Optimization.htsActivation_le_exp (f x) (g x)).trans (Real.exp_le_exp.mpr ?_)
      dsimp only
      rw [show -(a₀ * 2⁻¹ * (g x)⁻¹) = -(a₀ / 2) / g x by ring]
      exact div_le_div_of_nonneg_right (by linarith) hgx.le
    simpa [ha.not_gt] using h0

private lemma tendsto_htsStep_comp_prod {α : Type*} {F : Filter α}
    {f g : α → ℝ} {s₀ : ℝ} (hf : Tendsto f F (𝓝 s₀)) (hg : Tendsto g F (𝓝[>] 0)) (hs₀ : s₀ ≠ 0) :
    Tendsto (fun x ↦ Optimization.htsStep (f x) (g x)) F (𝓝 (if 0 < s₀ then 1 else 0)) := by
  simp_rw [← Optimization.htsActivation_neg]
  have h := tendsto_htsActivation_comp_prod hf.neg hg (neg_ne_zero.mpr hs₀)
  rwa [show (if -s₀ < 0 then (1 : ℝ) else 0) = if 0 < s₀ then 1 else 0 by simp] at h

private lemma tendsto_noPowerActivation_prod (pAva pAvaMin : ℝ) :
    Tendsto (fun q : ℝ × ℝ ↦ noPowerActivation pAva pAvaMin q.1)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0))
      (𝓝 (if pAvaMin < pAva then (1 : ℝ) else if pAva = pAvaMin then 1 / 2 else 0)) := by
  simp_rw [noPowerActivation_def]
  have h := (Optimization.tendsto_htsStep_nhdsGT_zero (pAva - pAvaMin)).comp
    (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
  rwa [show (if 0 < pAva - pAvaMin then (1 : ℝ) else if pAva - pAvaMin = 0 then 1 / 2 else 0) =
      if pAvaMin < pAva then 1 else if pAva = pAvaMin then 1 / 2 else 0 by
    simp [sub_pos, sub_eq_zero]] at h

private lemma tendsto_noPowerActivation_comp_prod {pAvaF : ℝ × ℝ → ℝ} {pAva₀ pAvaMin : ℝ}
    (hp : Tendsto pAvaF ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 pAva₀)) (hne : pAva₀ ≠ pAvaMin) :
    Tendsto (fun q : ℝ × ℝ ↦ noPowerActivation (pAvaF q) pAvaMin q.1)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0))
      (𝓝 (if pAvaMin < pAva₀ then (1 : ℝ) else if pAva₀ = pAvaMin then 1 / 2 else 0)) := by
  simp_rw [noPowerActivation_def]
  have h := tendsto_htsStep_comp_prod (hp.sub_const pAvaMin)
    (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ))) (sub_ne_zero.mpr hne)
  rwa [show (if 0 < pAva₀ - pAvaMin then (1 : ℝ) else 0) =
      if pAvaMin < pAva₀ then 1 else if pAva₀ = pAvaMin then 1 / 2 else 0 by
    simp [sub_pos, hne]] at h

private lemma tendsto_vivtTrajectoryRHS_of_tendsto {ι α : Type*} [Fintype ι] {F : Filter α}
    {mu : ℝ} (hmu : 0 < mu) (bodies : ι → SecondaryBody)
    (rSun : EuclideanSpace ℝ (Fin 3)) (eta : ℝ) (pAva : (Fin 6 → ℝ) → ℝ → ℝ)
    {xF : α → Fin 6 → ℝ} {mF : α → ℝ} {lamF : α → Fin 6 → ℝ} {lamMF : α → ℝ}
    {alphaF : α → EuclideanSpace ℝ (Fin 3)} {thrF cF : α → ℝ} {t : ℝ}
    {x : Fin 6 → ℝ} {m : ℝ} {lam : Fin 6 → ℝ} {lamM : ℝ}
    {alphaHat : EuclideanSpace ℝ (Fin 3)} {pThrottle c : ℝ}
    (hx : Tendsto xF F (𝓝 x)) (hm : Tendsto mF F (𝓝 m))
    (hlam : Tendsto lamF F (𝓝 lam)) (hlamM : Tendsto lamMF F (𝓝 lamM))
    (hAlpha : Tendsto alphaF F (𝓝 alphaHat)) (hThr : Tendsto thrF F (𝓝 pThrottle))
    (hc : Tendsto cF F (𝓝 c))
    (hx0 : 0 < x 0) (hw0 : 1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5) ≠ 0)
    (hrSun : meePosition x ≠ rSun) (hrj : ∀ j : ι, meePosition x ≠ (bodies j).pos)
    (hm0 : m ≠ 0) (hc0 : c ≠ 0)
    (hpAva : ContDiffAt ℝ 1 (fun p : (Fin 6 → ℝ) × ℝ ↦ pAva p.1 p.2) (x, t)) :
    Tendsto (fun q ↦ vivtTrajectoryRHS mu bodies rSun eta pAva (xF q) (mF q) (lamF q) (lamMF q)
        (alphaF q) (thrF q) (cF q) t)
      F (𝓝 (vivtTrajectoryRHS mu bodies rSun eta pAva x m lam lamM alphaHat pThrottle c t)) := by
  let Fq : α → TrajArg := fun q ↦ ((xF q, mF q, lamF q, lamMF q), alphaF q, thrF q, cF q, t)
  have hFq : Tendsto Fq F (𝓝 ((x, m, lam, lamM), alphaHat, pThrottle, c, t)) :=
    (hx.prodMk_nhds (hm.prodMk_nhds (hlam.prodMk_nhds hlamM))).prodMk_nhds
      (hAlpha.prodMk_nhds (hThr.prodMk_nhds (hc.prodMk_nhds tendsto_const_nhds)))
  have hcont : ContinuousAt
      (fun q : TrajArg ↦ vivtTrajectoryRHS mu bodies rSun eta pAva
        q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      ((x, m, lam, lamM), alphaHat, pThrottle, c, t) :=
    (contDiffAt_vivtTrajectoryRHS_arg hmu bodies rSun eta pAva
      (q₀ := ((x, m, lam, lamM), alphaHat, pThrottle, c, t)) (n := 0)
      hx0 hw0 hrSun hrj hm0 hc0 (by simpa only [zero_add] using hpAva)).continuousAt
  change Tendsto
    ((fun q : TrajArg ↦ vivtTrajectoryRHS mu bodies rSun eta pAva
      q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ∘ Fq)
    F (𝓝 ((fun q : TrajArg ↦ vivtTrajectoryRHS mu bodies rSun eta pAva
      q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      ((x, m, lam, lamM), alphaHat, pThrottle, c, t)))
  exact hcont.tendsto.comp hFq

private lemma tendsto_smoothedThrottle_of_switching {pAvaF : ℝ × ℝ → ℝ}
    {pAva₀ pAvaMin tl tu t : ℝ} (hlt : tl < tu)
    (hNoPow : Tendsto (fun q : ℝ × ℝ ↦ noPowerActivation (pAvaF q) pAvaMin q.1)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0))
      (𝓝 (if pAvaMin < pAva₀ then (1 : ℝ) else if pAva₀ = pAvaMin then 1 / 2 else 0)))
    {SF lamMF cF : ℝ × ℝ → ℝ} {SStar : ℝ}
    (hS : Tendsto (fun q ↦ SF q + lamMF q / cF q) ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 SStar))
    (hSne : SStar ≠ 0) :
    Tendsto (fun q : ℝ × ℝ ↦
        smoothPowerWithZeroThrust 1 (pAvaF q) pAvaMin (SF q + lamMF q / cF q) tl tu t q.1 q.2)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (idealPowerWithZeroThrust 1 pAva₀ pAvaMin SStar tl tu t)) := by
  let F : Filter (ℝ × ℝ) := (𝓝[>] 0) ×ˢ (𝓝[>] 0)
  have hStep := tendsto_htsStep_comp_prod hS
    (tendsto_fst (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ))) hSne
  simp_rw [smoothPowerWithZeroThrust_def, smoothPowerWithNoPower_def,
    smoothBangOffBangPower_def, zeroThrustWindow_def]
  have hw := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((Optimization.tendsto_htsWindow_nhdsGT_zero hlt t).comp
      (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ))))
  rw [idealPowerWithZeroThrust_def, show idealBangOffBangPower 1 SStar =
      if 0 < SStar then 1 else 0 by rw [idealBangOffBangPower_def]; split_ifs <;> rfl]
  have hpow : Tendsto (fun q : ℝ × ℝ ↦ Optimization.htsStep (SF q + lamMF q / cF q) q.1 * 1)
      F (𝓝 (if 0 < SStar then 1 else 0)) := by
    simpa only [mul_one] using hStep
  exact hw.mul (hNoPow.mul hpow)

/-- **Invariant embedding convergence of the coupled smoothed state-costate vector field** at a
fixed state-costate point $\mathbf{z}$ as $(\rho_b, \rho_c) \to (0^+, 0^+)$. -/
theorem tendsto_smoothedTrajectoryRHS {ι : Type*} [Fintype ι] {mu : ℝ} (hmu : 0 < mu)
    (bodies : ι → SecondaryBody) (rSun : EuclideanSpace ℝ (Fin 3)) (eta : ℝ)
    (pAva : (Fin 6 → ℝ) → ℝ → ℝ) (pAvaMin : ℝ) {cMin cMax : ℝ} (hcc : cMin < cMax)
    (alphaDesired : EuclideanSpace ℝ (Fin 3)) {tl tu : ℝ} (hlt : tl < tu)
    {x : Fin 6 → ℝ} {m : ℝ} {lam : Fin 6 → ℝ} {lamM t : ℝ}
    (hx0 : 0 < x 0) (hw0 : 1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5) ≠ 0)
    (hrSun : meePosition x ≠ rSun) (hrj : ∀ j : ι, meePosition x ≠ (bodies j).pos)
    (hm0 : m ≠ 0) (hcStar : max cMin (min (optimalExhaustVel mu x m lam lamM) cMax) ≠ 0)
    (hS : powerSwitchingFunction mu x m lam lamM
      (max cMin (min (optimalExhaustVel mu x m lam lamM) cMax)) ≠ 0)
    (hpAva : ContDiffAt ℝ 1 (fun p : (Fin 6 → ℝ) × ℝ ↦ pAva p.1 p.2) (x, t)) :
    Tendsto (fun q : ℝ × ℝ ↦
        smoothedTrajectoryRHS mu bodies rSun eta pAva pAvaMin cMin cMax alphaDesired
          tl tu x m lam lamM t q.1 q.2)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0))
      (𝓝 (extremalTrajectoryRHS mu bodies rSun eta pAva pAvaMin cMin cMax alphaDesired
        tl tu x m lam lamM t)) := by
  let p := meePrimerVector mu x lam; let cOp := optimalExhaustVel mu x m lam lamM
  let cStar := max cMin (min cOp cMax); let F : Filter (ℝ × ℝ) := (𝓝[>] 0) ×ˢ (𝓝[>] 0)
  have hc := ((tendstoUniformly_smoothCompositeC hcc).tendsto_at cOp).comp
    (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
  have hThr := tendsto_smoothedThrottle_of_switching (pAvaF := fun _ ↦ pAva x t)
    (pAva₀ := pAva x t) (pAvaMin := pAvaMin) (t := t) hlt
    (tendsto_noPowerActivation_prod (pAva x t) pAvaMin)
    ((tendsto_const_nhds (x := ‖p‖ / m)).add ((tendsto_const_nhds (x := lamM)).div hc hcStar) :
      Tendsto (fun q : ℝ × ℝ ↦ ‖p‖ / m + lamM / smoothCompositeC cMin cMax cOp q.2) F
        (𝓝 (powerSwitchingFunction mu x m lam lamM cStar))) hS
  have hAlpha := (tendsto_smoothThrustDirection_nhdsGT_zero p alphaDesired hlt t).comp
    (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
  exact tendsto_vivtTrajectoryRHS_of_tendsto hmu bodies rSun eta pAva
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    hAlpha hThr hc hx0 hw0 hrSun hrj hm0 hcStar hpAva

/-- **Joint state-costate and homotopy-parameter convergence** of the coupled smoothed vector field
along converging trajectories $\mathbf{z}^s(\rho_b, \rho_c) \to \mathbf{z}^*$ as
$(\rho_b, \rho_c) \to (0^+, 0^+)$, including full state-coupled secondary-body and available-power
costate sensitivities. -/
theorem tendsto_smoothedTrajectoryRHS_of_tendsto {ι : Type*} [Fintype ι] {mu : ℝ} (hmu : 0 < mu)
    (bodies : ι → SecondaryBody) (rSun : EuclideanSpace ℝ (Fin 3)) (eta : ℝ)
    (pAva : (Fin 6 → ℝ) → ℝ → ℝ) (pAvaMin : ℝ) {cMin cMax : ℝ} (hcc : cMin < cMax)
    (alphaDesired : EuclideanSpace ℝ (Fin 3)) {tl tu : ℝ} (hlt : tl < tu) (t : ℝ)
    (zs : ℝ × ℝ → (Fin 6 → ℝ) × ℝ × (Fin 6 → ℝ) × ℝ)
    {x : Fin 6 → ℝ} {m : ℝ} {lam : Fin 6 → ℝ} {lamM : ℝ}
    (hzs : Tendsto zs ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (x, m, lam, lamM)))
    (hx0 : 0 < x 0) (hw0 : 1 + x 1 * Real.cos (x 5) + x 2 * Real.sin (x 5) ≠ 0)
    (hrSun : meePosition x ≠ rSun) (hrj : ∀ j : ι, meePosition x ≠ (bodies j).pos)
    (hp0 : meePrimerVector mu x lam ≠ 0) (hm0 : m ≠ 0)
    (hcStar : max cMin (min (optimalExhaustVel mu x m lam lamM) cMax) ≠ 0)
    (hS : powerSwitchingFunction mu x m lam lamM
      (max cMin (min (optimalExhaustVel mu x m lam lamM) cMax)) ≠ 0)
    (hpAvaNe : pAva x t ≠ pAvaMin) (htl : t ≠ tl) (htu : t ≠ tu)
    (hpAva : ContDiffAt ℝ 1 (fun p : (Fin 6 → ℝ) × ℝ ↦ pAva p.1 p.2) (x, t)) :
    Tendsto (fun q : ℝ × ℝ ↦
        smoothedTrajectoryRHS mu bodies rSun eta pAva pAvaMin cMin cMax alphaDesired
          tl tu (zs q).1 (zs q).2.1 (zs q).2.2.1 (zs q).2.2.2 t q.1 q.2)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0))
      (𝓝 (extremalTrajectoryRHS mu bodies rSun eta pAva pAvaMin cMin cMax alphaDesired
        tl tu x m lam lamM t)) := by
  let F : Filter (ℝ × ℝ) := (𝓝[>] 0) ×ˢ (𝓝[>] 0)
  have hx : Tendsto (fun q ↦ (zs q).1) F (𝓝 x) := continuous_fst.continuousAt.tendsto.comp hzs
  have hm : Tendsto (fun q ↦ (zs q).2.1) F (𝓝 m) :=
    continuous_fst.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hzs)
  have hlam : Tendsto (fun q ↦ (zs q).2.2.1) F (𝓝 lam) := continuous_fst.continuousAt.tendsto.comp
    (continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hzs))
  have hlamM : Tendsto (fun q ↦ (zs q).2.2.2) F (𝓝 lamM) :=
    continuous_snd.continuousAt.tendsto.comp
      (continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hzs))
  have hp : Tendsto (fun q ↦ meePrimerVector mu (zs q).1 (zs q).2.2.1) F
      (𝓝 (meePrimerVector mu x lam)) :=
    (contDiffAt_meePrimerVector hmu.ne' hx0.ne' hw0 0).continuousAt.tendsto.comp hzs
  have hpNorm := hp.norm
  let cOpStar := optimalExhaustVel mu x m lam lamM
  have hcOp : Tendsto
      (fun q : ℝ × ℝ ↦ optimalExhaustVel mu (zs q).1 (zs q).2.1 (zs q).2.2.1 (zs q).2.2.2) F
      (𝓝 cOpStar) := by
    change Tendsto
        (fun q : ℝ × ℝ ↦
          -(2 * (zs q).2.1 * (zs q).2.2.2) / ‖meePrimerVector mu (zs q).1 (zs q).2.2.1‖) F
        (𝓝 (-(2 * m * lamM) / ‖meePrimerVector mu x lam‖))
    exact ((((tendsto_const_nhds (x := (2 : ℝ))).mul hm).mul hlamM).neg).div hpNorm
      (norm_ne_zero_iff.mpr hp0)
  let cStar := max cMin (min cOpStar cMax)
  have hc : Tendsto (fun q : ℝ × ℝ ↦ smoothCompositeC cMin cMax
        (optimalExhaustVel mu (zs q).1 (zs q).2.1 (zs q).2.2.1 (zs q).2.2.2) q.2) F (𝓝 cStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    obtain ⟨C, _, hbound⟩ := Optimization.exists_pos_abs_cscClamp_sub_projIcc_le hcc
    have hcStar_eq : cStar = (Set.projIcc cMin cMax hcc.le cOpStar : ℝ) := by
      dsimp only [cStar]
      rcases le_total cOpStar cMin with h1 | h1
      · rw [Set.projIcc_of_le_left hcc.le h1, min_eq_left (h1.trans hcc.le), max_eq_left h1]
      · rcases le_total cOpStar cMax with h2 | h2
        · rw [Set.projIcc_of_mem hcc.le ⟨h1, h2⟩, min_eq_left h2, max_eq_right h1]
        · rw [Set.projIcc_of_right_le hcc.le h2, min_eq_right h2, max_eq_right hcc.le]
    have hq2_zero := (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).comp
      (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
      simpa using ((tendsto_const_nhds (x := C)).mul hq2_zero).add
        (by simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hcOp))
    filter_upwards
      [(tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ))).eventually self_mem_nhdsWithin]
      with q hq2
    set cOpQ := optimalExhaustVel mu (zs q).1 (zs q).2.1 (zs q).2.2.1 (zs q).2.2.2
    rw [Real.norm_eq_abs, hcStar_eq]
    exact (abs_sub_le _ (Set.projIcc cMin cMax hcc.le cOpQ : ℝ) _).trans
      (add_le_add (by rw [smoothCompositeC_eq_cscClamp]; exact hbound cOpQ hq2)
        (Set.abs_projIcc_sub_projIcc hcc.le))
  have hpAvaLim : Tendsto (fun q : ℝ × ℝ ↦ pAva (zs q).1 t) F (𝓝 (pAva x t)) :=
    hpAva.continuousAt.tendsto.comp (hx.prodMk_nhds tendsto_const_nhds)
  have hThr := tendsto_smoothedThrottle_of_switching (pAvaF := fun q ↦ pAva (zs q).1 t)
    (pAva₀ := pAva x t) (pAvaMin := pAvaMin) (t := t) hlt
    (tendsto_noPowerActivation_comp_prod hpAvaLim hpAvaNe)
    ((hpNorm.div hm hm0).add (hlamM.div hc hcStar) :
      Tendsto (fun q : ℝ × ℝ ↦ ‖meePrimerVector mu (zs q).1 (zs q).2.2.1‖ / (zs q).2.1 +
          (zs q).2.2.2 / smoothCompositeC cMin cMax
            (optimalExhaustVel mu (zs q).1 (zs q).2.1 (zs q).2.2.1 (zs q).2.2.2) q.2)
        F (𝓝 (powerSwitchingFunction mu x m lam lamM cStar))) hS
  have hAlpha : Tendsto (fun q : ℝ × ℝ ↦
        smoothThrustDirection (meePrimerVector mu (zs q).1 (zs q).2.2.1) alphaDesired tl tu t q.2)
      F (𝓝 (idealThrustDirection (meePrimerVector mu x lam) alphaDesired tl tu t)) := by
    simp_rw [smoothThrustDirection_def, zeroThrustWindow_def]
    have hWin := (Optimization.tendsto_htsWindow_nhdsGT_zero hlt t).comp
      (tendsto_snd (f := 𝓝[>] (0 : ℝ)) (g := 𝓝[>] (0 : ℝ)))
    have hcomb := (((tendsto_const_nhds (x := (1 : ℝ))).sub hWin).smul
      ((hpNorm.inv₀ (norm_ne_zero_iff.mpr hp0)).smul hp)).add (hWin.smul_const alphaDesired)
    rw [idealThrustDirection_def]; split_ifs with h1 h2
    · simpa [h1] using hcomb
    · exact absurd h2 (not_or.mpr ⟨htl, htu⟩)
    · simpa [h1, h2] using hcomb
  exact tendsto_vivtTrajectoryRHS_of_tendsto hmu bodies rSun eta pAva
    hx hm hlam hlamM hAlpha hThr hc hx0 hw0 hrSun hrj hm0 hcStar hpAva

end InvariantEmbeddingAndTrajectoryRHS

end Papers.arxiv_1910_09109
