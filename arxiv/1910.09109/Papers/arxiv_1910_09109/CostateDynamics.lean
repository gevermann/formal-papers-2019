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

public import PaperLib.NumericalAnalysis.FiniteDifference.ComplexStepDerivative
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_1910_09109.FuelOptimalIndirect

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# TPBVP Boundary Conditions, Costate Dynamics, and Complex-Step Evaluation for VIVT Engines

Formalization of the two-point boundary-value problem (TPBVP) boundary conditions, analytical
two-body and secondary-body MEE costate differential equations, Cartesian switching function,
and boxed-control complex-step derivative (CX) costate evaluation from `arXiv:1910.09109v1`
(`ProblemFormulation.tex`, Sections 3.1–3.3).

## Main declarations

1. **TPBVP boundary conditions, two-body vector field, and mass/MEE costate dynamics**:
   `tpbvpTerminalResidual`, `multiRevTrueLongitude`, `vivtCostateMassRHS`,
   `vivtCostateMassRHS_nonpos`, `vivtCostateMassRHS_neg`, `hasDerivAt_vivtHamiltonian_mass`,
   `vivtCostateTwoBodyRHS`, `heliocentricAvailablePower`, `vivtCostateTwoBodyVarPowerRHS`,
   `vivtCostateTwoBodyVarPowerRHS_const`, `vivtCostateTwoBodyVarPowerRHS_eq_add_powerChainRule`,
   `vivtTwoBodyTPBVPRHS`.
2. **Secondary-body Hamiltonian decomposition and costate product rule**:
   `secondaryBodyHamiltonian`, `secondaryBodyHamiltonian_eq_inner_primerVector`,
   `secondaryBodyHamiltonian_sum`, `secondaryBodyHamiltonian_bodies_sum`,
   `totalHamiltonian_eq_vivt_add_secondaryBody`, `costateNegGrad`,
   `secondaryBodyCostateRHS_add`, `secondaryBodyCostateRHS_sum`,
   `secondaryBodyCostateRHS_eq_productRule`, `cartesianPowerSwitchingFun`,
   `cartesianPowerSwitchingFun_le_cMax`.
3. **Complex-step derivative (CX) costate evaluation with boxed controls**:
   `vivtHamiltonianComplex`, `isRealOnReal_vivtHamiltonianComplex`,
   `vivtHamiltonianComplex_ofRealVec_re`, `cxCostateDeriv`, `cxCostateDeriv_eq_neg_div`,
   `cxCostateDeriv_frozen_isBigO`, `abs_cxCostateDeriv_frozen_sub_le`,
   `contDiffAt_vivtHamiltonianComplex`, `vivtHamiltonianComplex_frozen_isBigO`,
   `exists_vivtHamiltonianComplex_frozen_witness`,
   `errata_vivtHamiltonianComplex_missing_P_counterexample`.

## Source correspondence

From `ProblemFormulation.tex` (Sections 3.1–3.3, `arXiv:1910.09109v1`):
- Eqs. (25)–(29) (and Section 3.1 solar-distance power sensitivity):
  `tpbvpTerminalResidual`, `multiRevTrueLongitude`, `vivtCostateMassRHS`,
  `hasDerivAt_vivtHamiltonian_mass`, `vivtCostateTwoBodyRHS`, `heliocentricAvailablePower`,
  `vivtCostateTwoBodyVarPowerRHS`, `vivtCostateTwoBodyVarPowerRHS_eq_add_powerChainRule`,
  `vivtTwoBodyTPBVPRHS`.
- Section 3.3.1, Eqs. (30)–(33) ($H_{\mathbf{sb}}$, $\dot{\bm{\lambda}}_{\mathrm{sb}}$ product
  rule, and Section 3.3.2 Cartesian switching function Eq. (35)): `secondaryBodyHamiltonian`,
  `secondaryBodyCostateRHS_add`, `secondaryBodyCostateRHS_sum`,
  `secondaryBodyCostateRHS_eq_productRule`, `cartesianPowerSwitchingFun`.
- Section 3.3.2, Eqs. (34)–(37) (complex-step costate derivatives and boxed-control Hamiltonian):
  `vivtHamiltonianComplex`, `isRealOnReal_vivtHamiltonianComplex`,
  `vivtHamiltonianComplex_ofRealVec_re`, `cxCostateDeriv`, `cxCostateDeriv_frozen_isBigO`,
  `abs_cxCostateDeriv_frozen_sub_le`, `vivtHamiltonianComplex_frozen_isBigO`,
  `exists_vivtHamiltonianComplex_frozen_witness`,
  `errata_vivtHamiltonianComplex_missing_P_counterexample`.

## Formalization notes

In `ProblemFormulation.tex` (Section 3.3.2, Eq. (37)), the boxed-control complexified Hamiltonian
omits the boxed power factor $\boxed{P}$ in the propulsive acceleration term, printing
$\frac{2\eta}{m\,\boxed{c}}\,\boxed{\hat{\bm{\alpha}}}$ rather than
$\frac{2\eta\,\boxed{P}}{m\,\boxed{c}}\,\boxed{\hat{\bm{\alpha}}}$ (compare Eqs. (7), (17), and
(26)). We repair `vivtHamiltonianComplex` to include $\boxed{P}$
(`vivtHamiltonianComplex_ofRealVec_re`) and prove
`errata_vivtHamiltonianComplex_missing_P_counterexample` showing that the printed formula
disagrees with the real Hamiltonian and mass costate rate whenever $P \neq 1$.
-/

public section

open Matrix
open scoped Topology

noncomputable section

namespace Papers.arxiv_1910_09109

/-! ### 1. TPBVP Boundary Conditions, Two-Body Vector Field, and Costate Dynamics -/

/-- Terminal seven-component equality constraint residual
$\bm{\psi}(\mathbf{x}(t_f), \lambda_m(t_f)) = [[\mathbf{x}(t_f) - \mathbf{x}_T]^{\top},\,
\lambda_m(t_f) + 1]^{\top}$
for the time-fixed free-final-mass rendezvous TPBVP. -/
@[expose]
def tpbvpTerminalResidual (xf xT : Fin 6 → ℝ) (lamMf : ℝ) : (Fin 6 → ℝ) × ℝ := (xf - xT, lamMf + 1)

/-- Definitional unfolding of `tpbvpTerminalResidual`. -/
theorem tpbvpTerminalResidual_def (xf xT : Fin 6 → ℝ) (lamMf : ℝ) :
    tpbvpTerminalResidual xf xT lamMf = (xf - xT, lamMf + 1) := rfl

/-- Evaluation formula for `tpbvpTerminalResidual`. -/
@[simp, grind =]
theorem tpbvpTerminalResidual_apply (xf xT : Fin 6 → ℝ) (lamMf : ℝ) :
    tpbvpTerminalResidual xf xT lamMf = (xf - xT, lamMf + 1) := rfl

/-- The TPBVP terminal residual vanishes if and only if $\mathbf{x}(t_f) = \mathbf{x}_T$ and
$\lambda_m(t_f) = -1$ (the free-final-mass transversality condition). -/
theorem tpbvpTerminalResidual_eq_zero_iff (xf xT : Fin 6 → ℝ) (lamMf : ℝ) :
    tpbvpTerminalResidual xf xT lamMf = (0, 0) ↔ xf = xT ∧ lamMf = -1 := by
  rw [tpbvpTerminalResidual_apply, Prod.mk.injEq, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- Multi-revolution target true longitude $l_T = \tilde{l}_f + 2\pi N_{\mathrm{rev}}$ for
integer revolution count $N_{\mathrm{rev}} \in \mathbb{Z}$. -/
@[expose] def multiRevTrueLongitude (lTilde : ℝ) (nRev : ℤ) : ℝ := lTilde + 2 * Real.pi * (nRev : ℝ)

/-- Definitional unfolding of `multiRevTrueLongitude`. -/
theorem multiRevTrueLongitude_def (lTilde : ℝ) (nRev : ℤ) :
    multiRevTrueLongitude lTilde nRev = lTilde + 2 * Real.pi * (nRev : ℝ) := rfl

/-- Evaluation formula for `multiRevTrueLongitude`. -/
@[simp, grind =]
theorem multiRevTrueLongitude_apply (lTilde : ℝ) (nRev : ℤ) :
    multiRevTrueLongitude lTilde nRev = lTilde + 2 * Real.pi * (nRev : ℝ) := rfl

/-- For zero en-route revolutions ($N_{\mathrm{rev}} = 0$), `multiRevTrueLongitude` reduces to
$\tilde{l}_f$. -/
theorem multiRevTrueLongitude_zero (lTilde : ℝ) :
    multiRevTrueLongitude lTilde 0 = lTilde := by simp [multiRevTrueLongitude_apply]

/-- Mass costate right-hand side
$\dot{\lambda}_m = -\frac{\|\mathbb{B}(\mathbf{x}, t)^{\top}\bm{\lambda}\|}{m^2}
\frac{2\eta P}{c}$. -/
@[expose] def vivtCostateMassRHS (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (eta : ℝ) (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (P c t : ℝ) : ℝ :=
  -(‖primerVector B x lam t‖ / m ^ 2) * (2 * eta * P / c)

/-- Definitional unfolding of `vivtCostateMassRHS`. -/
theorem vivtCostateMassRHS_def (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (eta : ℝ) (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (P c t : ℝ) :
    vivtCostateMassRHS B eta x m lam P c t =
      -(‖primerVector B x lam t‖ / m ^ 2) * (2 * eta * P / c) := rfl

/-- Evaluation formula for `vivtCostateMassRHS`. -/
@[simp, grind =]
theorem vivtCostateMassRHS_apply (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (eta : ℝ) (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (P c t : ℝ) :
    vivtCostateMassRHS B eta x m lam P c t =
      -(‖primerVector B x lam t‖ / m ^ 2) * (2 * eta * P / c) := rfl

/-- Nonpositivity of $\dot{\lambda}_m$ along any extremal trajectory whenever $\eta \ge 0$,
$P \ge 0$, and $c \ge 0$. -/
theorem vivtCostateMassRHS_nonpos (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    {eta P c : ℝ} (heta : 0 ≤ eta) (hP : 0 ≤ P) (hc : 0 ≤ c)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (t : ℝ) :
    vivtCostateMassRHS B eta x m lam P c t ≤ 0 := by
  rw [vivtCostateMassRHS_apply, neg_mul, neg_nonpos]; positivity

/-- Strict negativity of $\dot{\lambda}_m$ during active thrusting ($\eta > 0$, $P > 0$, $c > 0$,
$m \neq 0$, and $\mathbb{B}^{\top}\bm{\lambda} \neq \mathbf{0}$). -/
theorem vivtCostateMassRHS_neg (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    {eta P c m : ℝ} (heta : 0 < eta) (hP : 0 < P) (hc : 0 < c) (hm : m ≠ 0)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (t : ℝ) (hp : primerVector B x lam t ≠ 0) :
    vivtCostateMassRHS B eta x m lam P c t < 0 := by
  rw [vivtCostateMassRHS_apply, neg_mul, neg_lt_zero]
  have hnorm : 0 < ‖primerVector B x lam t‖ := norm_pos_iff.mpr hp
  have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
  positivity

/-- Exact mass partial derivative of `vivtHamiltonian` at optimal primer steering: for every
$m \neq 0$, $\frac{\partial H}{\partial m}(\hat{\bm{\alpha}}^*, P, c) = -\dot{\lambda}_m$, so
$-\frac{\partial H}{\partial m} = \text{vivtCostateMassRHS}$. -/
theorem hasDerivAt_vivtHamiltonian_mass
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (eta : ℝ)
    (x : Fin 6 → ℝ) {m : ℝ} (hm : m ≠ 0) (lam : Fin 6 → ℝ) (lamM P c t : ℝ) :
    HasDerivAt
      (fun mass : ℝ ↦
        vivtHamiltonian A B eta x mass lam lamM (optimalPrimerVector B x lam t) P c t)
      (-vivtCostateMassRHS B eta x m lam P c t) m := by
  set p := primerVector B x lam t
  let k : ℝ := -(2 * eta * P * ‖p‖ / c)
  have hinner : inner ℝ p (optimalPrimerVector B x lam t) = -‖p‖ := by
    rw [optimalPrimerVector_def, inner_smul_right, real_inner_self_eq_norm_sq]
    change -(‖p‖⁻¹) * ‖p‖ ^ 2 = -‖p‖
    by_cases hp : ‖p‖ = 0
    · simp [hp]
    · field_simp [hp]
  have hfn :
      (fun mass : ℝ ↦
        vivtHamiltonian A B eta x mass lam lamM (optimalPrimerVector B x lam t) P c t) =
      fun mass : ℝ ↦
        vivtUnforcedHamiltonian A x lam t + k * mass⁻¹ - lamM * (2 * eta * P / c ^ 2) := by
    ext mass
    rw [vivtHamiltonian_eq_inner_primerVector]
    change vivtUnforcedHamiltonian A x lam t +
        1 / mass * (2 * eta * P / c) * inner ℝ p (optimalPrimerVector B x lam t) -
        lamM * (2 * eta * P / c ^ 2) = _
    rw [hinner]
    dsimp only [k, p]; ring
  rw [hfn]
  have hfull := (((hasDerivAt_inv hm).const_mul k).const_add
    (vivtUnforcedHamiltonian A x lam t)).sub_const (lamM * (2 * eta * P / c ^ 2))
  refine hfull.congr_deriv ?_
  rw [vivtCostateMassRHS_apply]; dsimp only [k, p]; ring

/-- Analytical two-body MEE costate right-hand side
$\dot{\bm{\lambda}}_{\mathrm{two-body}} = -[\partial H / \partial \mathbf{x}]^{\top}$. -/
@[expose] def vivtCostateTwoBodyRHS
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (eta : ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ)
    (alphaHat : EuclideanSpace ℝ (Fin 3)) (P c t : ℝ) : Fin 6 → ℝ :=
  fun i ↦ -fderiv ℝ (fun y ↦ vivtHamiltonian A B eta y m lam lamM alphaHat P c t) x
    (Pi.single i 1)

/-- Definitional unfolding of `vivtCostateTwoBodyRHS`. -/
theorem vivtCostateTwoBodyRHS_def
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (eta : ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ)
    (alphaHat : EuclideanSpace ℝ (Fin 3)) (P c t : ℝ) :
    vivtCostateTwoBodyRHS A B eta x m lam lamM alphaHat P c t =
      fun i ↦ -fderiv ℝ (fun y ↦ vivtHamiltonian A B eta y m lam lamM alphaHat P c t) x
        (Pi.single i 1) := rfl

/-- Evaluation formula for `vivtCostateTwoBodyRHS`. -/
@[simp, grind =]
theorem vivtCostateTwoBodyRHS_apply
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (eta : ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ)
    (alphaHat : EuclideanSpace ℝ (Fin 3)) (P c t : ℝ) (i : Fin 6) :
    vivtCostateTwoBodyRHS A B eta x m lam lamM alphaHat P c t i =
      -fderiv ℝ (fun y ↦ vivtHamiltonian A B eta y m lam lamM alphaHat P c t) x
        (Pi.single i 1) := rfl

/-- Heliocentric available thruster power $P_{\mathrm{ava}}(\mathbf{x}, t) =
P_{\mathrm{ava}}(\tau(t), \|\mathbf{r}(\mathbf{x}) - \mathbf{r}_{\odot}\| / \mathrm{AU})$
evaluated along the MEE state $\mathbf{x}$. -/
@[expose] def heliocentricAvailablePower (spec : SolarArray) (load : SpacecraftPpuLoad)
    (rSun : EuclideanSpace ℝ (Fin 3)) (auScale : ℝ) (tauOfTime : ℝ → ℝ)
    (x : Fin 6 → ℝ) (t : ℝ) : ℝ :=
  availablePower spec load (tauOfTime t) (‖meePosition x - rSun‖ / auScale)

/-- Definitional unfolding of `heliocentricAvailablePower`. -/
theorem heliocentricAvailablePower_def (spec : SolarArray) (load : SpacecraftPpuLoad)
    (rSun : EuclideanSpace ℝ (Fin 3)) (auScale : ℝ) (tauOfTime : ℝ → ℝ)
    (x : Fin 6 → ℝ) (t : ℝ) :
    heliocentricAvailablePower spec load rSun auScale tauOfTime x t =
      availablePower spec load (tauOfTime t) (‖meePosition x - rSun‖ / auScale) := rfl

/-- Two-body MEE costate right-hand side
$\dot{\bm{\lambda}}_{\mathrm{two-body}} = -[\partial H / \partial \mathbf{x}]^{\top}$
for state-and-time-dependent maximum available power $P_{\mathrm{ava}}(\mathbf{x}, t)$ with
Pontryagin throttle factor $\theta \in [0, 1]$ ($P = \theta\,P_{\mathrm{ava}}(\mathbf{x}, t)$). -/
@[expose] def vivtCostateTwoBodyVarPowerRHS
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (eta : ℝ)
    (pAva : (Fin 6 → ℝ) → ℝ → ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ)
    (alphaHat : EuclideanSpace ℝ (Fin 3)) (pThrottle c t : ℝ) : Fin 6 → ℝ :=
  fun i ↦ -fderiv ℝ
    (fun y ↦ vivtHamiltonian A B eta y m lam lamM alphaHat (pThrottle * pAva y t) c t) x
    (Pi.single i 1)

/-- Definitional unfolding of `vivtCostateTwoBodyVarPowerRHS`. -/
theorem vivtCostateTwoBodyVarPowerRHS_def
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (eta : ℝ)
    (pAva : (Fin 6 → ℝ) → ℝ → ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ)
    (alphaHat : EuclideanSpace ℝ (Fin 3)) (pThrottle c t : ℝ) :
    vivtCostateTwoBodyVarPowerRHS A B eta pAva x m lam lamM alphaHat pThrottle c t =
      fun i ↦ -fderiv ℝ
        (fun y ↦ vivtHamiltonian A B eta y m lam lamM alphaHat (pThrottle * pAva y t) c t) x
        (Pi.single i 1) := rfl

/-- When $P_{\mathrm{ava}}(\mathbf{x}, t) \equiv P_{\max}$ is state-independent,
`vivtCostateTwoBodyVarPowerRHS` reduces identically to `vivtCostateTwoBodyRHS` at
$P = \theta P_{\max}$. -/
@[simp]
theorem vivtCostateTwoBodyVarPowerRHS_const
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (eta pMax : ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ)
    (alphaHat : EuclideanSpace ℝ (Fin 3)) (pThrottle c t : ℝ) :
    vivtCostateTwoBodyVarPowerRHS A B eta (fun _ _ ↦ pMax) x m lam lamM alphaHat pThrottle c t =
      vivtCostateTwoBodyRHS A B eta x m lam lamM alphaHat (pThrottle * pMax) c t := rfl

/-- Explicit solar-distance chain-rule decomposition of `vivtCostateTwoBodyVarPowerRHS`:
differentiating $H(\mathbf{y}, \theta P_{\mathrm{ava}}(\mathbf{y}, t))$ with respect to MEE state
$\mathbf{y}$ splits into the fixed-power two-body costate derivative `vivtCostateTwoBodyRHS` at
$P = \theta P_{\mathrm{ava}}(\mathbf{x}, t)$ plus the available-power sensitivity term
$-\theta \bigl(\frac{2\eta}{m c}\langle \mathbb{B}^{\top}\bm{\lambda}, \hat{\bm{\alpha}}\rangle
- \lambda_m \frac{2\eta}{c^2}\bigr)\frac{\partial P_{\mathrm{ava}}}{\partial x_i}$ (which equals
$+\theta S \frac{2\eta}{c}\frac{\partial P_{\mathrm{ava}}}{\partial x_i}$ along
$\hat{\bm{\alpha}}^*$). -/
theorem vivtCostateTwoBodyVarPowerRHS_eq_add_powerChainRule
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (eta : ℝ)
    (pAva : (Fin 6 → ℝ) → ℝ → ℝ)
    {x : Fin 6 → ℝ} (m : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ)
    (alphaHat : EuclideanSpace ℝ (Fin 3)) (pThrottle c t : ℝ)
    (hA : ∀ k : Fin 6, DifferentiableAt ℝ (fun y ↦ A y t k) x)
    (hB : ∀ k : Fin 6, ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ B y t k j) x)
    (hpAva : DifferentiableAt ℝ (fun y ↦ pAva y t) x) (i : Fin 6) :
    vivtCostateTwoBodyVarPowerRHS A B eta pAva x m lam lamM alphaHat pThrottle c t i =
      vivtCostateTwoBodyRHS A B eta x m lam lamM alphaHat (pThrottle * pAva x t) c t i -
        pThrottle * ((1 / m) * (2 * eta / c) * inner ℝ (primerVector B x lam t) alphaHat -
          lamM * (2 * eta / c ^ 2)) * fderiv ℝ (fun y ↦ pAva y t) x (Pi.single i 1) := by
  let g : (Fin 6 → ℝ) → ℝ := fun y ↦
    (1 / m) * (2 * eta / c) * inner ℝ (primerVector B y lam t) alphaHat - lamM * (2 * eta / c ^ 2)
  have hBsum : DifferentiableAt ℝ
      (fun y ↦ ∑ k : Fin 6, ∑ j : Fin 3, lam k * alphaHat.ofLp j * B y t k j) x :=
    DifferentiableAt.fun_sum fun k _ ↦
      DifferentiableAt.fun_sum fun j _ ↦ (hB k j).const_mul _
  have hg_eq : g = fun y ↦ (1 / m) * (2 * eta / c) *
      (∑ k : Fin 6, ∑ j : Fin 3, lam k * alphaHat.ofLp j * B y t k j) -
      lamM * (2 * eta / c ^ 2) := by
    ext y; dsimp only [g]
    congr 2
    simp only [primerVector_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hg_diff : DifferentiableAt ℝ g x := by
    rw [hg_eq]; exact (hBsum.const_mul _).sub_const _
  have hH0_diff : DifferentiableAt ℝ (fun y ↦ vivtUnforcedHamiltonian A y lam t) x := by
    have hfn : (fun y ↦ vivtUnforcedHamiltonian A y lam t) =
        fun y ↦ ∑ k : Fin 6, lam k * A y t k := by
      ext y; rw [vivtUnforcedHamiltonian_def, dotProduct]
    rw [hfn]; exact DifferentiableAt.fun_sum fun k _ ↦ (hA k).const_mul _
  have hham : ∀ (Pfn : (Fin 6 → ℝ) → ℝ) (y : Fin 6 → ℝ),
      vivtHamiltonian A B eta y m lam lamM alphaHat (Pfn y) c t =
        vivtUnforcedHamiltonian A y lam t + Pfn y * g y := fun Pfn y ↦ by
    rw [vivtHamiltonian_eq_inner_primerVector]; dsimp only [g]; ring
  have hd_var := hH0_diff.hasFDerivAt.fun_add
    ((hpAva.const_mul pThrottle).hasFDerivAt.fun_mul hg_diff.hasFDerivAt)
  have hd_const := hH0_diff.hasFDerivAt.fun_add
    ((hasFDerivAt_const (pThrottle * pAva x t) x).fun_mul hg_diff.hasFDerivAt)
  rw [vivtCostateTwoBodyVarPowerRHS_def, vivtCostateTwoBodyRHS_apply,
    show (fun y ↦ vivtHamiltonian A B eta y m lam lamM alphaHat (pThrottle * pAva y t) c t) =
      fun y ↦ vivtUnforcedHamiltonian A y lam t + (pThrottle * pAva y t) * g y from
      funext (hham (fun y ↦ pThrottle * pAva y t)),
    show (fun y ↦ vivtHamiltonian A B eta y m lam lamM alphaHat (pThrottle * pAva x t) c t) =
      fun y ↦ vivtUnforcedHamiltonian A y lam t + (pThrottle * pAva x t) * g y from
      funext (hham (fun _ ↦ pThrottle * pAva x t)),
    hd_var.fderiv, hd_const.fderiv]
  simp only [add_apply, smul_apply, zero_apply, fderiv_const_mul hpAva,
    smul_eq_mul]
  dsimp only [g]; ring

/-- Coupled 14-dimensional two-body TPBVP state-costate vector field
$\mathbf{F} = [\dot{\mathbf{x}}^{\top}, \dot{m}, \dot{\bm{\lambda}}_{\mathrm{two-body}}^{\top},
\dot{\lambda}_m]^{\top}$ evaluated at the Pontryagin-optimal feedback controls
$(\hat{\bm{\alpha}}^*, P^*(S(c^*)), c^*)$ with state-and-time-dependent maximum available power
$P_{\mathrm{ava}}(\mathbf{x}, t)$ (recovering constant $P_{\max}$ when
`pAva := fun _ _ ↦ eng.pMax`). -/
@[expose] def vivtTwoBodyTPBVPRHS (mu : ℝ) (eng : VivtThruster)
    (pAva : (Fin 6 → ℝ) → ℝ → ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM t : ℝ) :
    (Fin 6 → ℝ) × ℝ × (Fin 6 → ℝ) × ℝ :=
  let A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ) := fun y _ ↦ meeDrift mu y
  let B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ := fun y _ ↦ meeControlMat mu y
  let alphaStar := optimalPrimerVector B x lam t
  let cStar := vivtOptimalC eng.cMin eng.cMax (vivtUnconstrainedCOp B x m lam lamM t)
  let S := powerSwitchingFun B x m lam lamM cStar t
  let pThrottle := vivtOptimalPower 1 S
  let pStar := vivtOptimalPower (pAva x t) S
  let sm := vivtStateMassRHS mu (fun _ : Empty ↦ ⟨0, 0⟩) 0
    eng.eta pStar cStar alphaStar x m t
  (sm.1, sm.2,
   vivtCostateTwoBodyVarPowerRHS A B eng.eta pAva x m lam lamM alphaStar pThrottle cStar t,
   vivtCostateMassRHS B eng.eta x m lam pStar cStar t)

/-- Definitional unfolding of `vivtTwoBodyTPBVPRHS`. -/
theorem vivtTwoBodyTPBVPRHS_def (mu : ℝ) (eng : VivtThruster)
    (pAva : (Fin 6 → ℝ) → ℝ → ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM t : ℝ) :
    vivtTwoBodyTPBVPRHS mu eng pAva x m lam lamM t =
      (let A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ) := fun y _ ↦ meeDrift mu y
       let B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ := fun y _ ↦ meeControlMat mu y
       let alphaStar := optimalPrimerVector B x lam t
       let cStar := vivtOptimalC eng.cMin eng.cMax (vivtUnconstrainedCOp B x m lam lamM t)
       let S := powerSwitchingFun B x m lam lamM cStar t
       let pThrottle := vivtOptimalPower 1 S
       let pStar := vivtOptimalPower (pAva x t) S
       let sm := vivtStateMassRHS mu (fun _ : Empty ↦ ⟨0, 0⟩) 0
         eng.eta pStar cStar alphaStar x m t
       (sm.1, sm.2,
        vivtCostateTwoBodyVarPowerRHS A B eng.eta pAva x m lam lamM alphaStar pThrottle cStar t,
        vivtCostateMassRHS B eng.eta x m lam pStar cStar t)) := rfl

/-- Evaluation formula for `vivtTwoBodyTPBVPRHS`. -/
@[simp, grind =]
theorem vivtTwoBodyTPBVPRHS_apply (mu : ℝ) (eng : VivtThruster)
    (pAva : (Fin 6 → ℝ) → ℝ → ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM t : ℝ) :
    vivtTwoBodyTPBVPRHS mu eng pAva x m lam lamM t =
      (let A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ) := fun y _ ↦ meeDrift mu y
       let B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ := fun y _ ↦ meeControlMat mu y
       let alphaStar := optimalPrimerVector B x lam t
       let cStar := vivtOptimalC eng.cMin eng.cMax (vivtUnconstrainedCOp B x m lam lamM t)
       let S := powerSwitchingFun B x m lam lamM cStar t
       let pThrottle := vivtOptimalPower 1 S
       let pStar := vivtOptimalPower (pAva x t) S
       let sm := vivtStateMassRHS mu (fun _ : Empty ↦ ⟨0, 0⟩) 0
         eng.eta pStar cStar alphaStar x m t
       (sm.1, sm.2,
        vivtCostateTwoBodyVarPowerRHS A B eng.eta pAva x m lam lamM alphaStar pThrottle cStar t,
        vivtCostateMassRHS B eng.eta x m lam pStar cStar t)) := rfl

/-! ### 2. Secondary-Body Hamiltonian Decomposition and Costate Product Rule -/

/-- Secondary-body perturbation contribution to the Pontryagin Hamiltonian
$H_{\mathbf{sb}} = \bm{\lambda}^{\top} \mathbb{B}(\mathbf{x}, t) \mathbf{a}_{\mathrm{sb}}$. -/
@[expose] def secondaryBodyHamiltonian
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (aSb : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  dotProduct lam (B x t *ᵥ aSb.ofLp)

/-- Definitional unfolding of `secondaryBodyHamiltonian`. -/
theorem secondaryBodyHamiltonian_def
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (aSb : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    secondaryBodyHamiltonian B x lam aSb t = dotProduct lam (B x t *ᵥ aSb.ofLp) := rfl

/-- Evaluation formula for `secondaryBodyHamiltonian`. -/
@[simp, grind =]
theorem secondaryBodyHamiltonian_apply
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (aSb : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    secondaryBodyHamiltonian B x lam aSb t = dotProduct lam (B x t *ᵥ aSb.ofLp) := rfl

/-- Inner-product form $H_{\mathbf{sb}} = \langle \mathbb{B}(\mathbf{x}, t)^{\top}\bm{\lambda},
\mathbf{a}_{\mathrm{sb}} \rangle$. -/
theorem secondaryBodyHamiltonian_eq_inner_primerVector
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (aSb : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    secondaryBodyHamiltonian B x lam aSb t = inner ℝ (primerVector B x lam t) aSb := by
  rw [secondaryBodyHamiltonian_apply, Matrix.dotProduct_mulVec]
  have h1 : inner ℝ (primerVector B x lam t) aSb = (lam ᵥ* B x t) ⬝ᵥ aSb.ofLp := by
    simp only [primerVector_def, PiLp.inner_apply, dotProduct, mul_comm, RCLike.inner_apply,
      conj_trivial]
    rw [← Matrix.vecMul_transpose]
    simp
  rw [h1]

/-- Additive decomposition of the secondary-body Hamiltonian over a finite family of perturbing
bodies: $H_{\mathbf{sb}}\bigl(\sum_{\upsilon} \mathbf{a}_{\mathrm{sb}, \upsilon}\bigr) =
\sum_{\upsilon} H_{\mathbf{sb}}(\mathbf{a}_{\mathrm{sb}, \upsilon})$. -/
theorem secondaryBodyHamiltonian_sum {ι : Type*} [Fintype ι]
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (aSb : ι → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    secondaryBodyHamiltonian B x lam (∑ υ : ι, aSb υ) t =
      ∑ υ : ι, secondaryBodyHamiltonian B x lam (aSb υ) t := by
  simp only [secondaryBodyHamiltonian_eq_inner_primerVector, inner_sum]

/-- Additive decomposition of `secondaryBodyHamiltonian` directly over `SecondaryBody` entries via
`secondaryBodyLvlhAccel`. -/
theorem secondaryBodyHamiltonian_bodies_sum {ι : Type*} [Fintype ι]
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ)
    (bodies : ι → SecondaryBody) (rSun r v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    secondaryBodyHamiltonian B x lam (secondaryBodyLvlhAccel bodies rSun r v) t =
      ∑ υ : ι, secondaryBodyHamiltonian B x lam
        (secondaryBodyLvlhAccel (fun _ : Unit ↦ bodies υ) rSun r v) t := by
  have haccel :
      secondaryBodyLvlhAccel bodies rSun r v =
        ∑ υ : ι, secondaryBodyLvlhAccel (fun _ : Unit ↦ bodies υ) rSun r v := by
    have hinert : secondaryBodyInertialAccel bodies rSun r =
        ∑ υ : ι, secondaryBodyInertialAccel (fun _ : Unit ↦ bodies υ) rSun r := by
      simp [secondaryBodyInertialAccel_def]
    rw [secondaryBodyLvlhAccel_def, hinert]; ext i
    simp [secondaryBodyLvlhAccel_def, Matrix.mulVec_sum, Finset.sum_neg_distrib]
  rw [haccel, secondaryBodyHamiltonian_sum]

/-- Splitting of the total perturbed Hamiltonian (with `totalLvlhAccel`) into `vivtHamiltonian`
plus `secondaryBodyHamiltonian`. -/
theorem totalHamiltonian_eq_vivt_add_secondaryBody
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    {ι : Type*} [Fintype ι] (eta : ℝ) (x : Fin 6 → ℝ) (m : ℝ)
    (lam : Fin 6 → ℝ) (lamM : ℝ) (alphaHat : EuclideanSpace ℝ (Fin 3)) (P c t : ℝ)
    (bodies : ι → SecondaryBody) (rSun r v : EuclideanSpace ℝ (Fin 3)) :
    dotProduct lam
        (meeStateRHS A B x (totalLvlhAccel eta P c m alphaHat bodies rSun r v) t) +
        lamM * vivtMassRate eta P c =
      vivtHamiltonian A B eta x m lam lamM alphaHat P c t +
        secondaryBodyHamiltonian B x lam (secondaryBodyLvlhAccel bodies rSun r v) t := by
  rw [totalLvlhAccel_def, meeStateRHS_add_accel, dotProduct_add,
    vivtHamiltonian_def, secondaryBodyHamiltonian_def, meeStateRHS_def]
  ring

/-- Negative state gradient costate right-hand side $-[\partial H / \partial \mathbf{x}]^{\top}$
for a state-dependent Hamiltonian $H : \mathbb{R}^6 \to \mathbb{R}$. -/
@[expose] def costateNegGrad (H : (Fin 6 → ℝ) → ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun i ↦ -fderiv ℝ H x (Pi.single i 1)

/-- Definitional unfolding of `costateNegGrad`. -/
theorem costateNegGrad_def (H : (Fin 6 → ℝ) → ℝ) (x : Fin 6 → ℝ) :
    costateNegGrad H x = fun i ↦ -fderiv ℝ H x (Pi.single i 1) := rfl

/-- Evaluation formula for `costateNegGrad`. -/
@[simp, grind =]
theorem costateNegGrad_apply (H : (Fin 6 → ℝ) → ℝ) (x : Fin 6 → ℝ) (i : Fin 6) :
    costateNegGrad H x i = -fderiv ℝ H x (Pi.single i 1) := rfl

/-- Additive decomposition of the MEE costate dynamics
$\dot{\bm{\lambda}} = \dot{\bm{\lambda}}_{\mathrm{two-body}} + \dot{\bm{\lambda}}_{\mathrm{sb}}$
when $H_{\mathrm{total}} = H_{\mathrm{two-body}} + H_{\mathbf{sb}}$ with differentiable components
at $\mathbf{x}$. -/
theorem secondaryBodyCostateRHS_add
    {HTwoBody HSb : (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ}
    (hTwo : DifferentiableAt ℝ HTwoBody x) (hSb : DifferentiableAt ℝ HSb x) :
    costateNegGrad (fun y ↦ HTwoBody y + HSb y) x =
      costateNegGrad HTwoBody x + costateNegGrad HSb x := by
  ext i; simp only [costateNegGrad_apply, Pi.add_apply, fderiv_fun_add hTwo hSb, add_apply]; ring

/-- Additive decomposition of the secondary-body costate contribution across a finite family of
perturbing bodies $\dot{\bm{\lambda}}_{\mathrm{sb}} = \sum_{\upsilon}
\dot{\bm{\lambda}}_{\mathrm{sb}, \upsilon}$. -/
theorem secondaryBodyCostateRHS_sum {ι : Type*} [Fintype ι]
    {HSb : ι → (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ}
    (hSb : ∀ υ : ι, DifferentiableAt ℝ (HSb υ) x) :
    costateNegGrad (fun y ↦ ∑ υ : ι, HSb υ y) x =
      ∑ υ : ι, costateNegGrad (HSb υ) x := by
  ext i
  simp only [costateNegGrad_apply, Finset.sum_apply,
    fderiv_fun_sum (fun υ _ ↦ hSb υ), sum_apply, Finset.sum_neg_distrib]

/-- Product-rule expansion of the secondary-body costate right-hand side: for any differentiable
state-dependent secondary-body LVLH acceleration $\mathbf{a}_{\mathrm{sb}}(\mathbf{x})$ and
differentiable control influence matrix $\mathbb{B}(\mathbf{x}, t)$,
$-\frac{\partial}{\partial x_i}\bigl(\bm{\lambda}^{\top}\mathbb{B}(\mathbf{x}, t)
\mathbf{a}_{\mathrm{sb}}(\mathbf{x})\bigr)$ splits into the sensitivity of the columns of
$\mathbb{B}$ contracted against $\bm{\lambda}$ and $\mathbf{a}_{\mathrm{sb}}$, plus the sensitivity
of $\mathbf{a}_{\mathrm{sb}}$ contracted against $\mathbb{B}^{\top}\bm{\lambda}$. -/
theorem secondaryBodyCostateRHS_eq_productRule
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (aSb : (Fin 6 → ℝ) → EuclideanSpace ℝ (Fin 3))
    {x : Fin 6 → ℝ} (lam : Fin 6 → ℝ) (t : ℝ)
    (hB : ∀ k : Fin 6, ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ B y t k j) x)
    (haSb : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ (aSb y).ofLp j) x)
    (i : Fin 6) :
    costateNegGrad (fun y ↦ secondaryBodyHamiltonian B y lam (aSb y) t) x i =
      -(∑ j : Fin 3, (∑ k : Fin 6,
          lam k * fderiv ℝ (fun y ↦ B y t k j) x (Pi.single i 1)) * (aSb x).ofLp j) -
        ∑ j : Fin 3, (∑ k : Fin 6, lam k * B x t k j) *
          fderiv ℝ (fun y ↦ (aSb y).ofLp j) x (Pi.single i 1) := by
  have hfn : (fun y ↦ secondaryBodyHamiltonian B y lam (aSb y) t) =
      fun y ↦ ∑ k : Fin 6, ∑ j : Fin 3, lam k * (B y t k j * (aSb y).ofLp j) := by
    ext y
    rw [secondaryBodyHamiltonian_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec_apply, dotProduct, Finset.mul_sum]
    simp only [Matrix.row_apply]
  have hd := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
    HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      ((hB k j).hasFDerivAt.fun_mul (haSb j).hasFDerivAt).const_mul (lam k)
  rw [costateNegGrad_apply, hfn, hd.fderiv]
  simp only [sum_apply, smul_apply, add_apply, smul_eq_mul]
  have hsum : (∑ k : Fin 6, ∑ j : Fin 3,
      lam k * (B x t k j * fderiv ℝ (fun y ↦ (aSb y).ofLp j) x (Pi.single i 1) +
        (aSb x).ofLp j * fderiv ℝ (fun y ↦ B y t k j) x (Pi.single i 1))) =
      (∑ j : Fin 3, (∑ k : Fin 6,
        lam k * fderiv ℝ (fun y ↦ B y t k j) x (Pi.single i 1)) * (aSb x).ofLp j) +
      ∑ j : Fin 3, (∑ k : Fin 6, lam k * B x t k j) *
        fderiv ℝ (fun y ↦ (aSb y).ofLp j) x (Pi.single i 1) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.sum_mul, mul_add, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]; ring

/-- Cartesian-coordinate power switching function
$S = \frac{\|\bm{\lambda}_{\mathbf{v}}\|}{m} + \frac{\lambda_m}{c}$
with velocity costate vector $\bm{\lambda}_{\mathbf{v}} \in \mathbb{R}^3$. -/
@[expose] def cartesianPowerSwitchingFun (lamV : EuclideanSpace ℝ (Fin 3))
    (m lamM c : ℝ) : ℝ :=
  ‖lamV‖ / m + lamM / c

/-- Definitional unfolding of `cartesianPowerSwitchingFun`. -/
theorem cartesianPowerSwitchingFun_def (lamV : EuclideanSpace ℝ (Fin 3))
    (m lamM c : ℝ) :
    cartesianPowerSwitchingFun lamV m lamM c = ‖lamV‖ / m + lamM / c := rfl

/-- Evaluation formula for `cartesianPowerSwitchingFun`. -/
@[simp, grind =]
theorem cartesianPowerSwitchingFun_apply (lamV : EuclideanSpace ℝ (Fin 3))
    (m lamM c : ℝ) :
    cartesianPowerSwitchingFun lamV m lamM c = ‖lamV‖ / m + lamM / c := rfl

/-- Monotonicity upper bound on `cartesianPowerSwitchingFun` when $\lambda_m \le 0$: for any
$0 < c \le c_{\max}$, $S(c) \le S(c_{\max})$. -/
theorem cartesianPowerSwitchingFun_le_cMax (lamV : EuclideanSpace ℝ (Fin 3)) (m : ℝ)
    {lamM c cMax : ℝ} (hlamM : lamM ≤ 0) (hc : 0 < c) (hcc : c ≤ cMax) :
    cartesianPowerSwitchingFun lamV m lamM c ≤
      cartesianPowerSwitchingFun lamV m lamM cMax := by
  rw [cartesianPowerSwitchingFun_apply, cartesianPowerSwitchingFun_apply]
  have hneg : (-lamM) / cMax ≤ (-lamM) / c :=
    div_le_div_of_nonneg_left (neg_nonneg.mpr hlamM) hc hcc
  have hdiv : lamM / c ≤ lamM / cMax := by
    rw [neg_div, neg_div] at hneg
    linarith
  linarith

/-! ### 3. Complex-Step Derivative (CX) Costate Evaluation with Boxed Controls -/

/-- Complexified VIVT + secondary-body Hamiltonian $H(\tilde{\mathbf{x}}, \boxed{\mathbf{u}})$
separating the 7-component complexified orbital-and-mass state
$\tilde{\mathbf{z}} = (\tilde{\mathbf{x}}, \tilde{m}) \in \mathbb{C}^7$ from the 5-component
boxed (frozen) control vector
$\boxed{\mathbf{u}} = (\boxed{\hat{\bm{\alpha}}}, \boxed{P}, \boxed{c}) \in \mathbb{C}^5$. -/
@[expose] def vivtHamiltonianComplex
    (A : (Fin 6 → ℂ) → ℂ → (Fin 6 → ℂ))
    (B : (Fin 6 → ℂ) → ℂ → Matrix (Fin 6) (Fin 3) ℂ)
    (aSb : (Fin 6 → ℂ) → ℂ → (Fin 3 → ℂ))
    (eta : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ) (t : ℝ)
    (z : Fin 7 → ℂ) (u : Fin 5 → ℂ) : ℂ :=
  let x : Fin 6 → ℂ := fun i ↦ z i.castSucc
  let m : ℂ := z 6
  let alphaHat : Fin 3 → ℂ := fun j ↦ u j.castSucc.castSucc
  let P : ℂ := u 3
  let c : ℂ := u 4
  (∑ i : Fin 6, (lam i : ℂ) *
    (A x (t : ℂ) i + ∑ j : Fin 3, B x (t : ℂ) i j *
      ((2 * (eta : ℂ) * P / (m * c)) * alphaHat j + aSb x (t : ℂ) j))) -
    (lamM : ℂ) * (2 * (eta : ℂ) * P / c ^ 2)

/-- Definitional unfolding of `vivtHamiltonianComplex`. -/
theorem vivtHamiltonianComplex_def
    (A : (Fin 6 → ℂ) → ℂ → (Fin 6 → ℂ))
    (B : (Fin 6 → ℂ) → ℂ → Matrix (Fin 6) (Fin 3) ℂ)
    (aSb : (Fin 6 → ℂ) → ℂ → (Fin 3 → ℂ))
    (eta : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ) (t : ℝ)
    (z : Fin 7 → ℂ) (u : Fin 5 → ℂ) :
    vivtHamiltonianComplex A B aSb eta lam lamM t z u =
      (∑ i : Fin 6, (lam i : ℂ) *
        (A (fun i' ↦ z i'.castSucc) (t : ℂ) i +
          ∑ j : Fin 3, B (fun i' ↦ z i'.castSucc) (t : ℂ) i j *
            ((2 * (eta : ℂ) * u 3 / (z 6 * u 4)) * u j.castSucc.castSucc +
              aSb (fun i' ↦ z i'.castSucc) (t : ℂ) j))) -
        (lamM : ℂ) * (2 * (eta : ℂ) * u 3 / (u 4) ^ 2) := rfl

/-- Evaluation formula for `vivtHamiltonianComplex`. -/
@[simp, grind =]
theorem vivtHamiltonianComplex_apply
    (A : (Fin 6 → ℂ) → ℂ → (Fin 6 → ℂ))
    (B : (Fin 6 → ℂ) → ℂ → Matrix (Fin 6) (Fin 3) ℂ)
    (aSb : (Fin 6 → ℂ) → ℂ → (Fin 3 → ℂ))
    (eta : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ) (t : ℝ)
    (z : Fin 7 → ℂ) (u : Fin 5 → ℂ) :
    vivtHamiltonianComplex A B aSb eta lam lamM t z u =
      (∑ i : Fin 6, (lam i : ℂ) *
        (A (fun i' ↦ z i'.castSucc) (t : ℂ) i +
          ∑ j : Fin 3, B (fun i' ↦ z i'.castSucc) (t : ℂ) i j *
            ((2 * (eta : ℂ) * u 3 / (z 6 * u 4)) * u j.castSucc.castSucc +
              aSb (fun i' ↦ z i'.castSucc) (t : ℂ) j))) -
        (lamM : ℂ) * (2 * (eta : ℂ) * u 3 / (u 4) ^ 2) := rfl

private lemma ofReal_eq_of_im_eq_zero {w : ℂ} (hw : w.im = 0) :
    w = ((w.re : ℝ) : ℂ) :=
  Complex.ext rfl (by simp [hw])

/-- Reality on the real slice: whenever the complexified vector field $\mathbf{A}$, control matrix
$\mathbb{B}$, and secondary-body acceleration $\mathbf{a}_{\mathrm{sb}}$ take real values on real
inputs, `vivtHamiltonianComplex` has zero imaginary part on every real state-and-control pair
$(\mathbf{z}, \mathbf{u}) \in \mathbb{R}^7 \times \mathbb{R}^5$. -/
theorem isRealOnReal_vivtHamiltonianComplex
    (A : (Fin 6 → ℂ) → ℂ → (Fin 6 → ℂ))
    (B : (Fin 6 → ℂ) → ℂ → Matrix (Fin 6) (Fin 3) ℂ)
    (aSb : (Fin 6 → ℂ) → ℂ → (Fin 3 → ℂ))
    (eta : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ) (t : ℝ)
    (hA : ∀ x : Fin 6 → ℝ, ∀ i : Fin 6, (A (Complex.ofReal ∘ x) (t : ℂ) i).im = 0)
    (hB : ∀ x : Fin 6 → ℝ, ∀ i : Fin 6, ∀ j : Fin 3,
      (B (Complex.ofReal ∘ x) (t : ℂ) i j).im = 0)
    (haSb : ∀ x : Fin 6 → ℝ, ∀ j : Fin 3, (aSb (Complex.ofReal ∘ x) (t : ℂ) j).im = 0) :
    ∀ (xState : Fin 7 → ℝ) (uCtrl : Fin 5 → ℝ),
      (vivtHamiltonianComplex A B aSb eta lam lamM t
        (Complex.ofReal ∘ xState) (Complex.ofReal ∘ uCtrl)).im = 0 := by
  intro xState uCtrl
  let xReal : Fin 6 → ℝ := fun i ↦ xState i.castSucc
  have hx : (fun i : Fin 6 ↦ (Complex.ofReal ∘ xState) i.castSucc) = Complex.ofReal ∘ xReal := by
    ext i; simp [xReal]
  rw [vivtHamiltonianComplex_def, hx]
  simp only [Function.comp_apply]
  set xC := Complex.ofReal ∘ xReal
  have hterm :
      ((∑ i : Fin 6, (lam i : ℂ) * (A xC (t : ℂ) i + ∑ j : Fin 3, B xC (t : ℂ) i j *
        ((2 * (eta : ℂ) * (uCtrl 3 : ℂ) / ((xState 6 : ℂ) * (uCtrl 4 : ℂ))) *
          (uCtrl j.castSucc.castSucc : ℂ) + aSb xC (t : ℂ) j))) -
        (lamM : ℂ) * (2 * (eta : ℂ) * (uCtrl 3 : ℂ) / (uCtrl 4 : ℂ) ^ 2)) =
      (((∑ i : Fin 6, lam i * ((A xC (t : ℂ) i).re + ∑ j : Fin 3, (B xC (t : ℂ) i j).re *
        ((2 * eta * uCtrl 3 / (xState 6 * uCtrl 4)) * uCtrl j.castSucc.castSucc +
          (aSb xC (t : ℂ) j).re))) -
        lamM * (2 * eta * uCtrl 3 / (uCtrl 4) ^ 2) : ℝ) : ℂ) := by
    push_cast; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; rw [← ofReal_eq_of_im_eq_zero (hA xReal i)]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← ofReal_eq_of_im_eq_zero (hB xReal i j), ← ofReal_eq_of_im_eq_zero (haSb xReal j)]
  rw [hterm, Complex.ofReal_im]

/-- Real-slice correspondence: evaluating `vivtHamiltonianComplex` on real states
$(\mathbf{x}, m) \in \mathbb{R}^6 \times \mathbb{R}$ and real controls
$(\hat{\bm{\alpha}}, P, c) \in \mathbb{R}^3 \times \mathbb{R} \times \mathbb{R}$ recovers the
sum of `vivtHamiltonian` and `secondaryBodyHamiltonian` whenever the complexified `A`, `B`,
and `aSb` agree with `AReal`, `BReal`, and `aSbReal` on real inputs. -/
theorem vivtHamiltonianComplex_ofRealVec_re
    (A : (Fin 6 → ℂ) → ℂ → (Fin 6 → ℂ))
    (B : (Fin 6 → ℂ) → ℂ → Matrix (Fin 6) (Fin 3) ℂ)
    (aSb : (Fin 6 → ℂ) → ℂ → (Fin 3 → ℂ))
    (AReal : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (BReal : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (aSbReal : EuclideanSpace ℝ (Fin 3))
    (eta : ℝ) (lam : Fin 6 → ℝ) (lamM t : ℝ)
    (xState : Fin 7 → ℝ) (uCtrl : Fin 5 → ℝ)
    (hA : ∀ i : Fin 6,
      A (Complex.ofReal ∘ (fun k : Fin 6 ↦ xState k.castSucc)) (t : ℂ) i =
        (AReal (fun k : Fin 6 ↦ xState k.castSucc) t i : ℂ))
    (hB : ∀ i : Fin 6, ∀ j : Fin 3,
      B (Complex.ofReal ∘ (fun k : Fin 6 ↦ xState k.castSucc)) (t : ℂ) i j =
        (BReal (fun k : Fin 6 ↦ xState k.castSucc) t i j : ℂ))
    (haSb : ∀ j : Fin 3,
      aSb (Complex.ofReal ∘ (fun k : Fin 6 ↦ xState k.castSucc)) (t : ℂ) j =
        (aSbReal.ofLp j : ℂ)) :
    let x : Fin 6 → ℝ := fun k ↦ xState k.castSucc
    let alphaHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun j ↦ uCtrl j.castSucc.castSucc)
    (vivtHamiltonianComplex A B aSb eta lam lamM t
      (Complex.ofReal ∘ xState) (Complex.ofReal ∘ uCtrl)).re =
      vivtHamiltonian AReal BReal eta x (xState 6) lam lamM alphaHat (uCtrl 3) (uCtrl 4) t +
        secondaryBodyHamiltonian BReal x lam aSbReal t := by
  intro x alphaHat
  have hx : (fun i : Fin 6 ↦ (Complex.ofReal ∘ xState) i.castSucc) = Complex.ofReal ∘ x := by
    ext i; simp [x]
  rw [vivtHamiltonianComplex_def, hx]
  simp only [Function.comp_apply]
  have hterm :
      ((∑ i : Fin 6, (lam i : ℂ) *
        (A (Complex.ofReal ∘ x) (t : ℂ) i + ∑ j : Fin 3, B (Complex.ofReal ∘ x) (t : ℂ) i j *
          ((2 * (eta : ℂ) * (uCtrl 3 : ℂ) / ((xState 6 : ℂ) * (uCtrl 4 : ℂ))) *
            (uCtrl j.castSucc.castSucc : ℂ) + aSb (Complex.ofReal ∘ x) (t : ℂ) j))) -
        (lamM : ℂ) * (2 * (eta : ℂ) * (uCtrl 3 : ℂ) / (uCtrl 4 : ℂ) ^ 2)) =
      (((∑ i : Fin 6, lam i * (AReal x t i + ∑ j : Fin 3, BReal x t i j *
        ((2 * eta * uCtrl 3 / (xState 6 * uCtrl 4)) * uCtrl j.castSucc.castSucc +
          aSbReal.ofLp j))) -
        lamM * (2 * eta * uCtrl 3 / (uCtrl 4) ^ 2) : ℝ) : ℂ) := by
    push_cast; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; rw [hA i]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hB i j, haSb j]
  rw [hterm, Complex.ofReal_re, vivtHamiltonian_eq_explicit, secondaryBodyHamiltonian_apply,
    dotProduct, dotProduct]
  simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
    smul_eq_mul, alphaHat]
  have h1 : ∀ i : Fin 6, lam i * (AReal x t i + ∑ j : Fin 3, BReal x t i j *
      ((2 * eta * uCtrl 3 / (xState 6 * uCtrl 4)) * uCtrl j.castSucc.castSucc + aSbReal.ofLp j)) =
      lam i * (AReal x t i + (1 / xState 6 * (2 * eta * uCtrl 3 / uCtrl 4)) *
        ∑ j : Fin 3, BReal x t i j * uCtrl j.castSucc.castSucc) +
      lam i * ∑ j : Fin 3, BReal x t i j * aSbReal.ofLp j := by
    intro i
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [← add_assoc]
    refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) rfl ?_) rfl
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [h1, Finset.sum_add_distrib]; ring

/-- Complex-step (CX) costate time-derivative estimator
$\dot{\lambda}_i = -\frac{\mathrm{Im}[H(\mathbf{x} + i \gamma_c \mathbf{e}_i)]}{\gamma_c}$
for a complexified Hamiltonian $H : \mathbb{C}^\iota \to \mathbb{C}$, real state
$\mathbf{x} \in \mathbb{R}^\iota$, coordinate $i \in \iota$, and imaginary step size
$\gamma_c \in \mathbb{R}$. -/
@[expose] def cxCostateDeriv {ι : Type*} [DecidableEq ι]
    (H : (ι → ℂ) → ℂ) (x : ι → ℝ) (i : ι) (gammaC : ℝ) : ℝ :=
  -NumericalAnalysis.complexStepPartial H x i gammaC

/-- Definitional unfolding of `cxCostateDeriv`. -/
theorem cxCostateDeriv_def {ι : Type*} [DecidableEq ι]
    (H : (ι → ℂ) → ℂ) (x : ι → ℝ) (i : ι) (gammaC : ℝ) :
    cxCostateDeriv H x i gammaC = -NumericalAnalysis.complexStepPartial H x i gammaC := rfl

/-- Evaluation formula for `cxCostateDeriv`. -/
@[simp, grind =]
theorem cxCostateDeriv_apply {ι : Type*} [DecidableEq ι]
    (H : (ι → ℂ) → ℂ) (x : ι → ℝ) (i : ι) (gammaC : ℝ) :
    cxCostateDeriv H x i gammaC = -NumericalAnalysis.complexStepPartial H x i gammaC := rfl

/-- Explicit imaginary-part quotient representation
$\dot{\lambda}_i = -\mathrm{Im}[H(\mathbf{x} + i \gamma_c \mathbf{e}_i)] / \gamma_c$. -/
theorem cxCostateDeriv_eq_neg_div {ι : Type*} [DecidableEq ι]
    (H : (ι → ℂ) → ℂ) (x : ι → ℝ) (i : ι) (gammaC : ℝ) :
    cxCostateDeriv H x i gammaC =
      -(H (Complex.ofReal ∘ x + ((gammaC : ℂ) * Complex.I) • Pi.single i 1)).im / gammaC := by
  rw [cxCostateDeriv_apply, NumericalAnalysis.complexStepPartial_apply, neg_div]
  rfl

/-- Second-order $O(\gamma_c^2)$ asymptotic accuracy of boxed-control complex-step costate
derivatives: for any potentially nonsmooth or discontinuous feedback control law
$\mathbf{u}^* : \mathbb{R}^\iota \to \mathbb{R}^\kappa$, freezing $\mathbf{u}_0 =
\mathbf{u}^*(\mathbf{x})$ while complex-perturbing state coordinate $i$ recovers
$-\partial_{x_i} H(\mathbf{x}, \mathbf{u}^*(\mathbf{x}))$ at $O(\gamma_c^2)$ accuracy as
$\gamma_c \to 0$ ($\gamma_c \neq 0$). -/
theorem cxCostateDeriv_frozen_isBigO {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    {H : (ι → ℂ) × (κ → ℂ) → ℂ} (uStar : (ι → ℝ) → (κ → ℝ))
    (hreal : ∀ (x' : ι → ℝ) (u' : κ → ℝ),
      (H (Complex.ofReal ∘ x', Complex.ofReal ∘ u')).im = 0)
    {x : ι → ℝ}
    (hH : ContDiffAt ℂ 3 H (Complex.ofReal ∘ x, Complex.ofReal ∘ (uStar x)))
    (i : ι) :
    (fun gammaC : ℝ ↦
      cxCostateDeriv (fun z ↦ H (z, Complex.ofReal ∘ (uStar x))) x i gammaC -
        (-(fderiv ℂ H (Complex.ofReal ∘ x, Complex.ofReal ∘ (uStar x))
          (Pi.single i 1, 0)).re))
      =O[𝓝[≠] (0 : ℝ)] (fun gammaC : ℝ ↦ gammaC ^ 2) := by
  have ho := NumericalAnalysis.complexStepPartial_frozen_param_of_joint_contDiffAt uStar hreal hH i
  refine ho.neg_left.congr_left fun gammaC ↦ ?_
  rw [cxCostateDeriv_apply, sub_neg_eq_add, sub_eq_add_neg, neg_add, neg_neg]
  rfl

/-- Quantitative second-order error bound $(M / 6) \gamma_c^2$ for boxed-control complex-step
costate differentiation on `Metric.ball (ofRealVec x, ofRealVec (uStar x)) R` without any
regularity assumptions on `uStar`. -/
theorem abs_cxCostateDeriv_frozen_sub_le {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    {H : (ι → ℂ) × (κ → ℂ) → ℂ} (uStar : (ι → ℝ) → (κ → ℝ))
    (hreal : ∀ (x' : ι → ℝ) (u' : κ → ℝ),
      (H (Complex.ofReal ∘ x', Complex.ofReal ∘ u')).im = 0)
    {x : ι → ℝ} {R M : ℝ} (hR : 0 < R)
    (hH : ContDiffOn ℂ 3 H
      (Metric.ball (Complex.ofReal ∘ x, Complex.ofReal ∘ (uStar x)) R))
    (hM : ∀ p ∈ Metric.ball (Complex.ofReal ∘ x, Complex.ofReal ∘ (uStar x)) R,
      ‖iteratedFDeriv ℂ 3 H p‖ ≤ M)
    (i : ι) {gammaC : ℝ} (h0 : 0 < |gammaC|) (hR' : |gammaC| < R) :
    |cxCostateDeriv (fun z ↦ H (z, Complex.ofReal ∘ (uStar x))) x i gammaC -
        (-(fderiv ℂ H (Complex.ofReal ∘ x, Complex.ofReal ∘ (uStar x))
          (Pi.single i 1, 0)).re)| ≤
      (M / 6) * gammaC ^ 2 := by
  have hle := NumericalAnalysis.abs_complexStepPartial_frozen_param_sub_le
    uStar hreal hR hH hM i h0 hR'
  have habs :
      |cxCostateDeriv (fun z ↦ H (z, Complex.ofReal ∘ (uStar x))) x i gammaC -
          (-(fderiv ℂ H (Complex.ofReal ∘ x, Complex.ofReal ∘ (uStar x))
            (Pi.single i 1, 0)).re)| =
        |NumericalAnalysis.complexStepPartial (fun z ↦ H (z, Complex.ofReal ∘ (uStar x)))
          x i gammaC - (fderiv ℂ H (Complex.ofReal ∘ x, Complex.ofReal ∘ (uStar x))
            (Pi.single i 1, 0)).re| := by
    rw [cxCostateDeriv_apply, ← abs_neg]; congr 1; ring
  rwa [habs]

/-- Joint $C^3$ holomorphicity of `vivtHamiltonianComplex` around
`(ofRealVec xState, ofRealVec uCtrl)` whenever $\mathbf{A}$, $\mathbb{B}$, and
$\mathbf{a}_{\mathrm{sb}}$ are $C^3$ holomorphic at $\mathbf{x}$ and $m \neq 0$, $c \neq 0$. -/
theorem contDiffAt_vivtHamiltonianComplex
    (A : (Fin 6 → ℂ) → ℂ → (Fin 6 → ℂ))
    (B : (Fin 6 → ℂ) → ℂ → Matrix (Fin 6) (Fin 3) ℂ)
    (aSb : (Fin 6 → ℂ) → ℂ → (Fin 3 → ℂ))
    (eta : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ) (t : ℝ)
    {xState : Fin 7 → ℝ} {uCtrl : Fin 5 → ℝ}
    (hm : xState 6 ≠ 0) (hc : uCtrl 4 ≠ 0)
    (hA : ∀ i : Fin 6, ContDiffAt ℂ 3 (fun w ↦ A w (t : ℂ) i)
      (Complex.ofReal ∘ (fun k : Fin 6 ↦ xState k.castSucc)))
    (hB : ∀ i : Fin 6, ∀ j : Fin 3, ContDiffAt ℂ 3 (fun w ↦ B w (t : ℂ) i j)
      (Complex.ofReal ∘ (fun k : Fin 6 ↦ xState k.castSucc)))
    (haSb : ∀ j : Fin 3, ContDiffAt ℂ 3 (fun w ↦ aSb w (t : ℂ) j)
      (Complex.ofReal ∘ (fun k : Fin 6 ↦ xState k.castSucc))) :
    ContDiffAt ℂ 3
      (fun p : (Fin 7 → ℂ) × (Fin 5 → ℂ) ↦
        vivtHamiltonianComplex A B aSb eta lam lamM t p.1 p.2)
      (Complex.ofReal ∘ xState, Complex.ofReal ∘ uCtrl) := by
  let p0 : (Fin 7 → ℂ) × (Fin 5 → ℂ) := (Complex.ofReal ∘ xState, Complex.ofReal ∘ uCtrl)
  let fstC := ContinuousLinearMap.fst ℂ (Fin 7 → ℂ) (Fin 5 → ℂ)
  let sndC := ContinuousLinearMap.snd ℂ (Fin 7 → ℂ) (Fin 5 → ℂ)
  let projX : (Fin 7 → ℂ) × (Fin 5 → ℂ) →L[ℂ] (Fin 6 → ℂ) :=
    (ContinuousLinearMap.pi fun i : Fin 6 ↦
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 7 ↦ ℂ) i.castSucc).comp fstC
  let proj7 (k : Fin 7) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 7 ↦ ℂ) k).comp fstC
  let proj5 (k : Fin 5) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 ↦ ℂ) k).comp sndC
  have hprojX_val : projX p0 = Complex.ofReal ∘ (fun k : Fin 6 ↦ xState k.castSucc) := by
    ext i; simp [projX, fstC, p0]
  have hprojX_cd : ContDiffAt ℂ 3 projX p0 := projX.contDiff.contDiffAt
  have hmc_ne : (p0.1 6) * (p0.2 4) ≠ 0 := by
    simp only [p0, Function.comp_apply]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hm) (Complex.ofReal_ne_zero.mpr hc)
  have hc2_ne : (p0.2 4) ^ 2 ≠ 0 := by
    simp only [p0, Function.comp_apply]
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hc)
  change ContDiffAt ℂ 3
    (fun p : (Fin 7 → ℂ) × (Fin 5 → ℂ) ↦
      (∑ i : Fin 6, (lam i : ℂ) *
        (A (projX p) (t : ℂ) i + ∑ j : Fin 3, B (projX p) (t : ℂ) i j *
          ((2 * (eta : ℂ) * proj5 3 p / (proj7 6 p * proj5 4 p)) * proj5 j.castSucc.castSucc p +
            aSb (projX p) (t : ℂ) j))) -
        (lamM : ℂ) * (2 * (eta : ℂ) * proj5 3 p / (proj5 4 p) ^ 2)) p0
  refine ContDiffAt.sub ?_ ?_
  · refine ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (ContDiffAt.add ?_ ?_)
    · exact (hprojX_val ▸ hA i).comp p0 hprojX_cd
    · refine ContDiffAt.sum fun j _ ↦ ContDiffAt.mul ?_ (ContDiffAt.add ?_ ?_)
      · exact (hprojX_val ▸ hB i j).comp p0 hprojX_cd
      · exact (((contDiffAt_const.mul (proj5 3).contDiff.contDiffAt).div
          ((proj7 6).contDiff.contDiffAt.mul (proj5 4).contDiff.contDiffAt) hmc_ne).mul
          (proj5 j.castSucc.castSucc).contDiff.contDiffAt)
      · exact (hprojX_val ▸ haSb j).comp p0 hprojX_cd
  · exact contDiffAt_const.mul ((contDiffAt_const.mul (proj5 3).contDiff.contDiffAt).div
      ((proj5 4).contDiff.contDiffAt.pow 2) hc2_ne)

/-- Second-order $O(\gamma_c^2)$ accuracy of boxed-control complex-step costate derivatives
applied directly to `vivtHamiltonianComplex` under any nonsmooth feedback control law `uStar`. -/
theorem vivtHamiltonianComplex_frozen_isBigO
    (A : (Fin 6 → ℂ) → ℂ → (Fin 6 → ℂ))
    (B : (Fin 6 → ℂ) → ℂ → Matrix (Fin 6) (Fin 3) ℂ)
    (aSb : (Fin 6 → ℂ) → ℂ → (Fin 3 → ℂ))
    (eta : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ) (t : ℝ)
    (hA_real : ∀ x : Fin 6 → ℝ, ∀ i : Fin 6, (A (Complex.ofReal ∘ x) (t : ℂ) i).im = 0)
    (hB_real : ∀ x : Fin 6 → ℝ, ∀ i : Fin 6, ∀ j : Fin 3,
      (B (Complex.ofReal ∘ x) (t : ℂ) i j).im = 0)
    (haSb_real : ∀ x : Fin 6 → ℝ, ∀ j : Fin 3, (aSb (Complex.ofReal ∘ x) (t : ℂ) j).im = 0)
    (uStar : (Fin 7 → ℝ) → (Fin 5 → ℝ))
    {xState : Fin 7 → ℝ}
    (hm : xState 6 ≠ 0) (hc : (uStar xState) 4 ≠ 0)
    (hA_cd : ∀ i : Fin 6, ContDiffAt ℂ 3 (fun w ↦ A w (t : ℂ) i)
      (Complex.ofReal ∘ (fun k : Fin 6 ↦ xState k.castSucc)))
    (hB_cd : ∀ i : Fin 6, ∀ j : Fin 3, ContDiffAt ℂ 3 (fun w ↦ B w (t : ℂ) i j)
      (Complex.ofReal ∘ (fun k : Fin 6 ↦ xState k.castSucc)))
    (haSb_cd : ∀ j : Fin 3, ContDiffAt ℂ 3 (fun w ↦ aSb w (t : ℂ) j)
      (Complex.ofReal ∘ (fun k : Fin 6 ↦ xState k.castSucc)))
    (i : Fin 7) :
    let H := fun p : (Fin 7 → ℂ) × (Fin 5 → ℂ) ↦
      vivtHamiltonianComplex A B aSb eta lam lamM t p.1 p.2
    (fun gammaC : ℝ ↦
      cxCostateDeriv (fun z ↦ H (z, Complex.ofReal ∘ (uStar xState))) xState i gammaC -
        (-(fderiv ℂ H (Complex.ofReal ∘ xState, Complex.ofReal ∘ (uStar xState))
          (Pi.single i 1, 0)).re))
      =O[𝓝[≠] (0 : ℝ)] (fun gammaC : ℝ ↦ gammaC ^ 2) := by
  intro H
  exact cxCostateDeriv_frozen_isBigO uStar
    (isRealOnReal_vivtHamiltonianComplex A B aSb eta lam lamM t hA_real hB_real haSb_real)
    (contDiffAt_vivtHamiltonianComplex A B aSb eta lam lamM t hm hc hA_cd hB_cd haSb_cd) i

/-- Concrete non-degenerate instantiation of `vivtHamiltonianComplex` on holomorphic MEE
orbital dynamics with a nonzero state-dependent secondary-body perturbation
$\mathbf{a}_{\mathrm{sb}}$ and the nonsmooth VIVT feedback control law
$(\hat{\bm{\alpha}}^*, P^*(S(c^*)), c^*)$ at $m = 4000\ \mathrm{kg}$ and
$I_{\mathrm{sp}} \in [3000, 6000]\ \mathrm{s}$, establishing non-vanishing secondary-body
perturbation, real-valuedness on $\mathbb{R}^7 \times \mathbb{R}^5$, and $O(\gamma_c^2)$
complex-step costate accuracy across all seven state coordinates. -/
theorem exists_vivtHamiltonianComplex_frozen_witness :
    ∃ (A : (Fin 6 → ℂ) → ℂ → (Fin 6 → ℂ))
      (B : (Fin 6 → ℂ) → ℂ → Matrix (Fin 6) (Fin 3) ℂ)
      (aSb : (Fin 6 → ℂ) → ℂ → (Fin 3 → ℂ))
      (eta : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ)
      (uStar : (Fin 7 → ℝ) → (Fin 5 → ℝ)) (xState : Fin 7 → ℝ),
      aSb (Complex.ofReal ∘ (fun k : Fin 6 ↦ xState k.castSucc)) 0 ≠ 0 ∧
      (∀ (x' : Fin 7 → ℝ) (u' : Fin 5 → ℝ),
        (vivtHamiltonianComplex A B aSb eta lam lamM 0
          (Complex.ofReal ∘ x') (Complex.ofReal ∘ u')).im = 0) ∧
      ∀ i : Fin 7,
        let H := fun p : (Fin 7 → ℂ) × (Fin 5 → ℂ) ↦
          vivtHamiltonianComplex A B aSb eta lam lamM 0 p.1 p.2
        (fun gammaC : ℝ ↦
          cxCostateDeriv (fun z ↦ H (z, Complex.ofReal ∘ (uStar xState))) xState i gammaC -
            (-(fderiv ℂ H (Complex.ofReal ∘ xState, Complex.ofReal ∘ (uStar xState))
              (Pi.single i 1, 0)).re))
          =O[𝓝[≠] (0 : ℝ)] (fun gammaC : ℝ ↦ gammaC ^ 2) := by
  let A : (Fin 6 → ℂ) → ℂ → (Fin 6 → ℂ) := fun w _ ↦
    ![0, 0, 0, 0, 0, ((1 + w 1 * Complex.cos (w 5) + w 2 * Complex.sin (w 5)) / w 0) ^ 2]
  let B : (Fin 6 → ℂ) → ℂ → Matrix (Fin 6) (Fin 3) ℂ := fun w _ ↦ Matrix.of
    ![ ![0, 2 * w 0, 0], ![Complex.sin (w 5), 2 * Complex.cos (w 5), 0],
       ![-Complex.cos (w 5), 2 * Complex.sin (w 5), 0], ![0, 0, Complex.cos (w 5) / 2],
       ![0, 0, Complex.sin (w 5) / 2], ![0, 0, 0] ]
  let aSb : (Fin 6 → ℂ) → ℂ → (Fin 3 → ℂ) := fun w _ ↦
    ![((1 + w 1 * Complex.cos (w 5) + w 2 * Complex.sin (w 5)) / w 0) ^ 2,
      Complex.sin (w 5) / w 0 ^ 2, Complex.cos (w 5) / w 0 ^ 2]
  let BReal : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ := fun y _ ↦
    Matrix.of fun i j ↦ (B (Complex.ofReal ∘ y) (0 : ℂ) i j).re
  let g0 : ℝ := 980665 / 100000
  let lam : Fin 6 → ℝ := ![0, 0, -1, 0, 0, 0]
  let lamM : ℝ := -(4500 * g0) / 8000
  let uStar : (Fin 7 → ℝ) → (Fin 5 → ℝ) := fun z ↦
    let x : Fin 6 → ℝ := fun i ↦ z i.castSucc
    let cStar := vivtOptimalC (3000 * g0) (6000 * g0)
      (vivtUnconstrainedCOp BReal x (z 6) lam lamM 0)
    ![optimalPrimerVector BReal x lam 0 0, optimalPrimerVector BReal x lam 0 1,
      optimalPrimerVector BReal x lam 0 2,
      vivtOptimalPower 9600 (powerSwitchingFun BReal x (z 6) lam lamM cStar 0), cStar]
  let xState : Fin 7 → ℝ := ![1, 0, 0, 0, 0, 0, 4000]
  have hA_real : ∀ x : Fin 6 → ℝ, ∀ i : Fin 6, (A (Complex.ofReal ∘ x) (0 : ℂ) i).im = 0 := by
    intro x i; fin_cases i <;> dsimp only [A] <;> try exact Complex.zero_im
    change (((1 + (x 1 : ℂ) * Complex.cos (x 5 : ℂ) + (x 2 : ℂ) * Complex.sin (x 5 : ℂ)) /
      (x 0 : ℂ)) ^ 2).im = 0
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_mul,
      ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_div, ← Complex.ofReal_pow,
      Complex.ofReal_im]
  have hB_real : ∀ x : Fin 6 → ℝ, ∀ i : Fin 6, ∀ j : Fin 3,
      (B (Complex.ofReal ∘ x) (0 : ℂ) i j).im = 0 := fun x i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [B, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have haSb_real : ∀ x : Fin 6 → ℝ, ∀ j : Fin 3,
      (aSb (Complex.ofReal ∘ x) (0 : ℂ) j).im = 0 := by
    intro x j; fin_cases j <;> dsimp only [aSb]
    · change (((1 + (x 1 : ℂ) * Complex.cos (x 5 : ℂ) + (x 2 : ℂ) * Complex.sin (x 5 : ℂ)) /
        (x 0 : ℂ)) ^ 2).im = 0
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_mul,
        ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_div, ← Complex.ofReal_pow,
        Complex.ofReal_im]
    · change (Complex.sin (x 5 : ℂ) / (x 0 : ℂ) ^ 2).im = 0
      simp only [← Complex.ofReal_sin, ← Complex.ofReal_pow, ← Complex.ofReal_div,
        Complex.ofReal_im]
    · change (Complex.cos (x 5 : ℂ) / (x 0 : ℂ) ^ 2).im = 0
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_pow, ← Complex.ofReal_div,
        Complex.ofReal_im]
  have hm : xState 6 ≠ 0 := by norm_num [xState]
  have hc : (uStar xState) 4 ≠ 0 := (lt_of_lt_of_le (by norm_num [g0]) (vivtOptimalC_mem_Icc
    (by norm_num [g0] : (3000 * g0 : ℝ) ≤ 6000 * g0) _).1).ne'
  let x0 : Fin 6 → ℂ := Complex.ofReal ∘ (fun k : Fin 6 ↦ xState k.castSucc)
  have hx0_0 : x0 0 ≠ 0 := by simp [x0, xState]
  have haSb_ne : aSb x0 0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : Fin 3 → ℂ ↦ v 0) h
    simp [aSb, x0, Function.comp_apply, xState] at h0
  have hcoord : ∀ idx : Fin 6, ContDiffAt ℂ 3 (fun w : Fin 6 → ℂ ↦ w idx) x0 := fun idx ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 ↦ ℂ) idx).contDiff.contDiffAt
  have hcos5 := Complex.contDiff_cos.contDiffAt.comp x0 (hcoord 5)
  have hsin5 := Complex.contDiff_sin.contDiffAt.comp x0 (hcoord 5)
  have hA_cd : ∀ i : Fin 6, ContDiffAt ℂ 3 (fun w ↦ A w (0 : ℂ) i) x0 := fun i ↦ by
    fin_cases i <;> dsimp only [A] <;> try exact contDiffAt_const
    exact ((contDiffAt_const.add ((hcoord 1).mul hcos5)).add ((hcoord 2).mul hsin5)).div
      (hcoord 0) hx0_0 |>.pow 2
  have hB_cd : ∀ i : Fin 6, ∀ j : Fin 3, ContDiffAt ℂ 3 (fun w ↦ B w (0 : ℂ) i j) x0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [B, Matrix.of_apply] <;> first
      | exact contDiffAt_const | exact contDiffAt_const.mul (hcoord 0) | exact hsin5
      | exact hcos5.neg | exact contDiffAt_const.mul hcos5 | exact contDiffAt_const.mul hsin5
      | exact hcos5.div_const 2 | exact hsin5.div_const 2
  have haSb_cd : ∀ j : Fin 3, ContDiffAt ℂ 3 (fun w ↦ aSb w (0 : ℂ) j) x0 := fun j ↦ by
    fin_cases j <;> dsimp only [aSb]
    · exact ((contDiffAt_const.add ((hcoord 1).mul hcos5)).add ((hcoord 2).mul hsin5)).div
        (hcoord 0) hx0_0 |>.pow 2
    · exact hsin5.div ((hcoord 0).pow 2) (pow_ne_zero 2 hx0_0)
    · exact hcos5.div ((hcoord 0).pow 2) (pow_ne_zero 2 hx0_0)
  exact ⟨A, B, aSb, 65 / 100, lam, lamM, uStar, xState, haSb_ne,
    isRealOnReal_vivtHamiltonianComplex A B aSb (65 / 100) lam lamM 0
      hA_real hB_real haSb_real,
    fun i ↦ vivtHamiltonianComplex_frozen_isBigO A B aSb (65 / 100) lam lamM 0
      hA_real hB_real haSb_real uStar hm hc hA_cd hB_cd haSb_cd i⟩

/-- Explicit counterexample to the boxed-control Hamiltonian equation (Eq. (37), Section 3.3.2 of
`ProblemFormulation.tex`), where $\boxed{P}$ is omitted in the propulsive term
$\frac{2\eta}{m\,\boxed{c}}\,\boxed{\hat{\bm{\alpha}}}$: on a concrete $1\ \mathrm{AU}$
circular-equatorial VIVT state ($m = 4000\ \mathrm{kg}$, $P = 9600\ \mathrm{W} \neq 1$,
$c = 4500 g_0$, $\eta = 0.65$, $\|\hat{\bm{\alpha}}\| = 1$), the printed formula disagrees strictly
with both `vivtHamiltonian` and the repaired `vivtHamiltonianComplex`, and its negative mass
partial $-\partial H / \partial m$ differs strictly from `vivtCostateMassRHS`. -/
theorem errata_vivtHamiltonianComplex_missing_P_counterexample :
    ∃ (A : (Fin 6 → ℂ) → ℂ → (Fin 6 → ℂ))
      (B : (Fin 6 → ℂ) → ℂ → Matrix (Fin 6) (Fin 3) ℂ)
      (aSb : (Fin 6 → ℂ) → ℂ → (Fin 3 → ℂ))
      (AReal : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
      (BReal : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
      (eta : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ)
      (xState : Fin 7 → ℝ) (uCtrl : Fin 5 → ℝ),
      let x : Fin 6 → ℝ := fun k ↦ xState k.castSucc
      let alphaHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun j ↦ uCtrl j.castSucc.castSucc)
      let printedH : (Fin 7 → ℂ) → (Fin 5 → ℂ) → ℂ := fun z u ↦
        (∑ i : Fin 6, (lam i : ℂ) *
          (A (fun i' ↦ z i'.castSucc) (0 : ℂ) i +
            ∑ j : Fin 3, B (fun i' ↦ z i'.castSucc) (0 : ℂ) i j *
              ((2 * (eta : ℂ) / (z 6 * u 4)) * u j.castSucc.castSucc +
                aSb (fun i' ↦ z i'.castSucc) (0 : ℂ) j))) -
          (lamM : ℂ) * (2 * (eta : ℂ) * u 3 / (u 4) ^ 2)
      0 < eta ∧ 0 < xState 6 ∧ 0 < uCtrl 3 ∧ uCtrl 3 ≠ 1 ∧ 0 < uCtrl 4 ∧ ‖alphaHat‖ = 1 ∧
      (printedH (Complex.ofReal ∘ xState) (Complex.ofReal ∘ uCtrl)).re ≠
        vivtHamiltonian AReal BReal eta x (xState 6) lam lamM alphaHat (uCtrl 3) (uCtrl 4) 0 ∧
      (vivtHamiltonianComplex A B aSb eta lam lamM 0
        (Complex.ofReal ∘ xState) (Complex.ofReal ∘ uCtrl)).re =
        vivtHamiltonian AReal BReal eta x (xState 6) lam lamM alphaHat (uCtrl 3) (uCtrl 4) 0 ∧
      (-(fderiv ℂ (fun z ↦ printedH z (Complex.ofReal ∘ uCtrl))
          (Complex.ofReal ∘ xState) (Pi.single 6 1)).re) ≠
        vivtCostateMassRHS BReal eta x (xState 6) lam (uCtrl 3) (uCtrl 4) 0 ∧
      (-(fderiv ℂ (fun z ↦
          vivtHamiltonianComplex A B aSb eta lam lamM 0 z (Complex.ofReal ∘ uCtrl))
          (Complex.ofReal ∘ xState) (Pi.single 6 1)).re) =
        vivtCostateMassRHS BReal eta x (xState 6) lam (uCtrl 3) (uCtrl 4) 0 := by
  let g0 : ℝ := 980665 / 100000
  let eta : ℝ := 65 / 100
  let lam : Fin 6 → ℝ := ![0, 0, -1, 0, 0, 0]
  let lamM : ℝ := -(4500 * g0) / 8000
  let xState : Fin 7 → ℝ := ![1, 0, 0, 0, 0, 0, 4000]
  let uCtrl : Fin 5 → ℝ := ![-1, 0, 0, 9600, 4500 * g0]
  let A : (Fin 6 → ℂ) → ℂ → (Fin 6 → ℂ) := fun _ _ ↦ 0
  let B : (Fin 6 → ℂ) → ℂ → Matrix (Fin 6) (Fin 3) ℂ := fun _ _ ↦
    Matrix.of
      ![ ![0, 2, 0], ![0, 2, 0], ![-1, 0, 0],
         ![0, 0, 1 / 2], ![0, 0, 0], ![0, 0, 0] ]
  let aSb : (Fin 6 → ℂ) → ℂ → (Fin 3 → ℂ) := fun _ _ ↦ 0
  let AReal : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ) := fun _ _ ↦ 0
  let BReal : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ := fun _ _ ↦
    Matrix.of
      ![ ![0, 2, 0], ![0, 2, 0], ![-1, 0, 0],
         ![0, 0, 1 / 2], ![0, 0, 0], ![0, 0, 0] ]
  let x : Fin 6 → ℝ := fun k ↦ xState k.castSucc
  let alphaHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun j ↦ uCtrl j.castSucc.castSucc)
  let printedH : (Fin 7 → ℂ) → (Fin 5 → ℂ) → ℂ := fun z u ↦
    (∑ i : Fin 6, (lam i : ℂ) *
      (A (fun i' ↦ z i'.castSucc) (0 : ℂ) i +
        ∑ j : Fin 3, B (fun i' ↦ z i'.castSucc) (0 : ℂ) i j *
          ((2 * (eta : ℂ) / (z 6 * u 4)) * u j.castSucc.castSucc +
            aSb (fun i' ↦ z i'.castSucc) (0 : ℂ) j))) -
      (lamM : ℂ) * (2 * (eta : ℂ) * u 3 / (u 4) ^ 2)
  have hB : ∀ i : Fin 6, ∀ j : Fin 3,
      B (Complex.ofReal ∘ x) (0 : ℂ) i j = (BReal x 0 i j : ℂ) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [B, BReal]
  have halpha_norm : ‖alphaHat‖ = 1 := by
    have hsq : ‖alphaHat‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [alphaHat, uCtrl, Fin.sum_univ_three]
    nlinarith [norm_nonneg alphaHat]
  have hre_rep :
      (vivtHamiltonianComplex A B aSb eta lam lamM 0
        (Complex.ofReal ∘ xState) (Complex.ofReal ∘ uCtrl)).re =
      vivtHamiltonian AReal BReal eta x (xState 6) lam lamM alphaHat (uCtrl 3) (uCtrl 4) 0 := by
    have h := vivtHamiltonianComplex_ofRealVec_re A B aSb AReal BReal 0 eta lam lamM 0 xState uCtrl
      (fun _ ↦ rfl) hB (fun _ ↦ rfl)
    simpa [secondaryBodyHamiltonian_apply] using h
  have hvivt_val :
      vivtHamiltonian AReal BReal eta x (xState 6) lam lamM alphaHat (uCtrl 3) (uCtrl 4) 0 =
        (-(2 * eta * 9600 / (4000 * (4500 * g0))) - lamM * (2 * eta * 9600 / (4500 * g0) ^ 2)) := by
    rw [vivtHamiltonian_eq_explicit]
    simp [AReal, BReal, lam, xState, uCtrl, alphaHat, dotProduct, Fin.sum_univ_six,
      Fin.sum_univ_three]
    ring
  have hprinted_val :
      (printedH (Complex.ofReal ∘ xState) (Complex.ofReal ∘ uCtrl)).re =
        (-(2 * eta / (4000 * (4500 * g0))) - lamM * (2 * eta * 9600 / (4500 * g0) ^ 2)) := by
    have hc : printedH (Complex.ofReal ∘ xState) (Complex.ofReal ∘ uCtrl) =
        (((-(2 * eta / (4000 * (4500 * g0))) -
          lamM * (2 * eta * 9600 / (4500 * g0) ^ 2)) : ℝ) : ℂ) := by
      simp [printedH, A, B, aSb, lam, xState, uCtrl, Fin.sum_univ_six, Fin.sum_univ_three]
    rw [hc, Complex.ofReal_re]
  have hne_val :
      (printedH (Complex.ofReal ∘ xState) (Complex.ofReal ∘ uCtrl)).re ≠
        vivtHamiltonian AReal BReal eta x (xState 6) lam lamM alphaHat (uCtrl 3) (uCtrl 4) 0 := by
    rw [hprinted_val, hvivt_val]
    have hdiff : (-(2 * eta / (4000 * (4500 * g0))) - lamM * (2 * eta * 9600 / (4500 * g0) ^ 2)) -
        (-(2 * eta * 9600 / (4000 * (4500 * g0))) - lamM * (2 * eta * 9600 / (4500 * g0) ^ 2)) =
        2 * eta * 9599 / (4000 * (4500 * g0)) := by ring
    intro heq
    have hz : 2 * eta * 9599 / (4000 * (4500 * g0)) = 0 := by rw [← hdiff, heq, sub_self]
    have hpos : 0 < 2 * eta * 9599 / (4000 * (4500 * g0)) := by norm_num [eta, g0]
    linarith
  have hm_ne : (Complex.ofReal ∘ xState) 6 ≠ 0 := by
    simp [xState]
  have hproj :
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 7 ↦ ℂ) 6 (Pi.single 6 1) = 1 := by
    simp
  have hp_val : primerVector BReal x lam 0 = !₂[1, 0, 0] := by
    rw [primerVector_def]; ext j; fin_cases j <;>
      simp [BReal, lam, Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Fin.sum_univ_six]
  have hp_norm : ‖primerVector BReal x lam 0‖ = 1 := by
    rw [hp_val]
    have hsq : ‖(!₂[(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
    nlinarith [norm_nonneg (!₂[(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))]
  have hrhs_val :
      vivtCostateMassRHS BReal eta x (xState 6) lam (uCtrl 3) (uCtrl 4) 0 =
        -(1 / 4000 ^ 2) * (2 * eta * 9600 / (4500 * g0)) := by
    rw [vivtCostateMassRHS_apply, hp_norm]
    simp [xState, uCtrl]
  have hderiv_printed :
      HasFDerivAt (fun z : Fin 7 → ℂ ↦ printedH z (Complex.ofReal ∘ uCtrl))
        ((2 * (eta : ℂ) / (4500 * (g0 : ℂ)) / ((4000 : ℂ) ^ 2)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 7 ↦ ℂ) 6)
        (Complex.ofReal ∘ xState) := by
    have hfn : (fun z : Fin 7 → ℂ ↦ printedH z (Complex.ofReal ∘ uCtrl)) =
        fun z ↦ -(2 * (eta : ℂ) / (4500 * (g0 : ℂ))) * (z 6)⁻¹ -
          (lamM : ℂ) * (2 * (eta : ℂ) * (9600 : ℂ) / (4500 * (g0 : ℂ)) ^ 2) := by
      ext z
      simp [printedH, A, B, aSb, lam, uCtrl, Fin.sum_univ_six, Fin.sum_univ_three]
      ring
    rw [hfn]
    have hinv := (hasDerivAt_inv hm_ne).comp_hasFDerivAt (Complex.ofReal ∘ xState)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 7 ↦ ℂ) 6).hasFDerivAt
    have hscaled := (hinv.const_mul (-(2 * (eta : ℂ) / (4500 * (g0 : ℂ))))).sub_const
      ((lamM : ℂ) * (2 * (eta : ℂ) * (9600 : ℂ) / (4500 * (g0 : ℂ)) ^ 2))
    refine hscaled.congr_fderiv ?_
    ext v; simp [xState]; ring
  have hderiv_repaired :
      HasFDerivAt (fun z : Fin 7 → ℂ ↦
          vivtHamiltonianComplex A B aSb eta lam lamM 0 z (Complex.ofReal ∘ uCtrl))
        ((2 * (eta : ℂ) * 9600 / (4500 * (g0 : ℂ)) / ((4000 : ℂ) ^ 2)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 7 ↦ ℂ) 6)
        (Complex.ofReal ∘ xState) := by
    have hfn : (fun z : Fin 7 → ℂ ↦
          vivtHamiltonianComplex A B aSb eta lam lamM 0 z (Complex.ofReal ∘ uCtrl)) =
        fun z ↦ -(2 * (eta : ℂ) * 9600 / (4500 * (g0 : ℂ))) * (z 6)⁻¹ -
          (lamM : ℂ) * (2 * (eta : ℂ) * (9600 : ℂ) / (4500 * (g0 : ℂ)) ^ 2) := by
      ext z
      simp [A, B, aSb, lam, uCtrl, Fin.sum_univ_six, Fin.sum_univ_three]
      ring
    rw [hfn]
    have hinv := (hasDerivAt_inv hm_ne).comp_hasFDerivAt (Complex.ofReal ∘ xState)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 7 ↦ ℂ) 6).hasFDerivAt
    have hscaled := (hinv.const_mul (-(2 * (eta : ℂ) * 9600 / (4500 * (g0 : ℂ))))).sub_const
      ((lamM : ℂ) * (2 * (eta : ℂ) * (9600 : ℂ) / (4500 * (g0 : ℂ)) ^ 2))
    refine hscaled.congr_fderiv ?_
    ext v; simp [xState]; ring
  have hm_printed :
      (-(fderiv ℂ (fun z ↦ printedH z (Complex.ofReal ∘ uCtrl))
          (Complex.ofReal ∘ xState) (Pi.single 6 1)).re) ≠
        vivtCostateMassRHS BReal eta x (xState 6) lam (uCtrl 3) (uCtrl 4) 0 := by
    rw [hderiv_printed.fderiv, smul_apply, hproj, smul_eq_mul, mul_one]
    have hc : (2 * (eta : ℂ) / (4500 * (g0 : ℂ)) / (4000 : ℂ) ^ 2) =
        (((1 / 4000 ^ 2 * (2 * eta / (4500 * g0)) : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.ofReal_re, hrhs_val]
    intro heq
    have hpos : 0 < (1 / 4000 ^ 2 : ℝ) * (2 * eta * 9599 / (4500 * g0)) := by norm_num [eta, g0]
    have hsub : (-(1 / 4000 ^ 2 : ℝ) * (2 * eta / (4500 * g0))) -
        (-(1 / 4000 ^ 2 : ℝ) * (2 * eta * 9600 / (4500 * g0))) =
        (1 / 4000 ^ 2 : ℝ) * (2 * eta * 9599 / (4500 * g0)) := by ring
    linarith
  have hm_repaired :
      (-(fderiv ℂ (fun z ↦
          vivtHamiltonianComplex A B aSb eta lam lamM 0 z (Complex.ofReal ∘ uCtrl))
          (Complex.ofReal ∘ xState) (Pi.single 6 1)).re) =
        vivtCostateMassRHS BReal eta x (xState 6) lam (uCtrl 3) (uCtrl 4) 0 := by
    rw [hderiv_repaired.fderiv, smul_apply, hproj, smul_eq_mul, mul_one]
    have hc : (2 * (eta : ℂ) * 9600 / (4500 * (g0 : ℂ)) / (4000 : ℂ) ^ 2) =
        (((1 / 4000 ^ 2 * (2 * eta * 9600 / (4500 * g0)) : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.ofReal_re, hrhs_val]; ring
  exact ⟨A, B, aSb, AReal, BReal, eta, lam, lamM, xState, uCtrl,
    by norm_num [eta], by norm_num [xState], by norm_num [uCtrl], by norm_num [uCtrl],
    by norm_num [uCtrl, g0], halpha_norm, hne_val, hre_rep, hm_printed, hm_repaired⟩

end Papers.arxiv_1910_09109
