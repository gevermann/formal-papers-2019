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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_1910_09109.PowerAndPropulsion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Fuel-Optimal Indirect Formulation and Pontryagin Control Optimality for VIVT Engines

Formalization of the indirect fuel-optimal trajectory optimization formulation and Pontryagin
Minimum Principle (PMP) control characterization for variable-$I_{\mathrm{sp}}$, variable-thrust
(VIVT) engines from `arXiv:1910.09109v1` (`ProblemFormulation.tex`, Sections 3.1–3.2).

## Main declarations

1. **Fuel-optimal objective, Pontryagin Hamiltonian, and Lawden primer vector**:
   `fuelOptimalTerminalCost`, `vivtHamiltonian`, `vivtHamiltonian_eq_explicit`,
   `vivtHamiltonian_eq_pontryaginHamiltonian`, `vivtUnforcedHamiltonian`, `primerVector`,
   `optimalPrimerVector`, `norm_optimalPrimerVector`, `isMinOn_vivtHamiltonian_primerVector`,
   `eq_optimalPrimerVector_of_isMinOn`, `powerSwitchingFun`, `powerSwitchingFun_le_cMax`,
   `vivtHamiltonian_at_optimalPrimerVector`, `vivtHamiltonian_at_optimalPrimerVector_eq_thrust`.
2. **Bang-off-bang power, exhaust-velocity optimization, joint optimality, and formalization
   notes**:
   `vivtOptimalPower`, `isMinOn_vivtHamiltonian_power`,
   `hasDerivAt_vivtHamiltonian_exhaustVel`, `vivtUnconstrainedCOp`,
   `hasDerivAt_vivtHamiltonian_exhaustVel_eq_zero_iff`, `vivtOptimalCPiecewise`, `vivtOptimalC`,
   `vivtOptimalCPiecewise_eq`, `vivtOptimalC_eq_projIcc`, `vivtHamiltonian_sub_optimalC`,
   `isMinOn_vivtHamiltonian_exhaustVel`, `eq_vivtOptimalC_of_isMinOn`,
   `sign_powerSwitchingFun_optimalC_iff`, `vivtOptimalPower_optimalC_of_pos_cMax`,
   `vivtOptimalPower_optimalC_of_neg_cMax`, `isMinOn_vivtHamiltonian_joint`,
   `vivtOptimalControl_isAdmissible_and_isMinOn`, `vivtOptimalThrust`,
   `vivtOptimalThrust_mem_Icc`, `vivtOptimalThrust_lt_max`,
   `errata_vivt_thrust_branch_counterexample`, `errata_vivt_thrust_missing_P_counterexample`.

## Source correspondence

From `ProblemFormulation.tex` (Section 3.1, `arXiv:1910.09109v1`):
- Eqs. (16)–(17): `fuelOptimalTerminalCost`, `vivtHamiltonian`, `vivtUnforcedHamiltonian`.
- Eqs. (18)–(21): `primerVector`, `optimalPrimerVector`, `powerSwitchingFun`,
  `powerSwitchingFun_le_cMax`, `vivtOptimalPower`, `vivtOptimalThrust` (with counterexamples on the
  $T^*(S) = T_{\max}$ branch in Eq. (20) when $c^* > c_{\min}$ and on the prose $T = 2\eta / c$
  typo after Eq. (19)).
- Eqs. (22)–(24): `hasDerivAt_vivtHamiltonian_exhaustVel`, `vivtUnconstrainedCOp`,
  `vivtOptimalCPiecewise`, `vivtOptimalC`, `isMinOn_vivtHamiltonian_exhaustVel`,
  `sign_powerSwitchingFun_optimalC_iff`, `isMinOn_vivtHamiltonian_joint`,
  `vivtOptimalControl_isAdmissible_and_isMinOn`.

## Formalization notes

1. In `ProblemFormulation.tex`, Section 3.1, Eq. (20) states that for $S > 0$, optimal power is
   $P^*(S) = P_{\max}$ or optimal thrust is $T^*(S) = T_{\max}$ (where
   $T_{\max} = 2\eta P_{\max} / c_{\min}$). For a constant-$I_{\mathrm{sp}}$ engine this
   equivalence holds, whereas for a VIVT engine $T = 2\eta P / c$ depends on
   $c \in [c_{\min}, c_{\max}]$. When $S > 0$ and
   $c^* = \max\{c_{\min}, \min[c_{\mathrm{op}}, c_{\max}]\} > c_{\min}$, optimal power is
   $P^* = P_{\max}$ and optimal thrust is $T^* = 2\eta P_{\max} / c^* < T_{\max}$ (proved in
   `errata_vivt_thrust_branch_counterexample`).
2. In the Section 3.1 prose immediately following Eq. (19) (`ProblemFormulation.tex`), the text
   writes $T = 2\eta / c$, omitting the power factor $P$ present in Eq. (6) ($T = 2\eta P / c$)
   and in Eq. (19) itself, proved in `errata_vivt_thrust_missing_P_counterexample`.
-/

public section

open Matrix

noncomputable section

namespace Papers.arxiv_1910_09109

/-! ### 1. Fuel-Optimal Objective, Pontryagin Hamiltonian, and Lawden Primer Vector -/

/-- Terminal Mayer cost functional $J = -m(t_f)$ for the fuel-optimal problem (maximizing final
spacecraft mass $m(t_f)$). -/
@[expose] def fuelOptimalTerminalCost (mf : ℝ) : ℝ := -mf

/-- Definitional unfolding of `fuelOptimalTerminalCost`. -/
theorem fuelOptimalTerminalCost_def (mf : ℝ) : fuelOptimalTerminalCost mf = -mf := rfl

/-- Evaluation formula for `fuelOptimalTerminalCost`. -/
@[simp, grind =]
theorem fuelOptimalTerminalCost_apply (mf : ℝ) : fuelOptimalTerminalCost mf = -mf := rfl

/-- Pontryagin control Hamiltonian
$H = \bm{\lambda}^{\top} (\mathbf{A}(\mathbf{x}, t) +
\mathbb{B}(\mathbf{x}, t)\mathbf{u}_{\mathrm{prop}}) + \lambda_m \dot{m}$
for the VIVT fuel-optimal problem. -/
@[expose] def vivtHamiltonian (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (eta : ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ)
    (alphaHat : EuclideanSpace ℝ (Fin 3)) (P c t : ℝ) : ℝ :=
  dotProduct lam (A x t + (B x t *ᵥ (vivtPropulsiveAccel eta P c m alphaHat).ofLp)) +
    lamM * vivtMassRate eta P c

/-- Definitional unfolding of `vivtHamiltonian`. -/
theorem vivtHamiltonian_def (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (eta : ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ)
    (alphaHat : EuclideanSpace ℝ (Fin 3)) (P c t : ℝ) :
    vivtHamiltonian A B eta x m lam lamM alphaHat P c t =
      dotProduct lam (A x t + (B x t *ᵥ (vivtPropulsiveAccel eta P c m alphaHat).ofLp)) +
        lamM * vivtMassRate eta P c := rfl

/-- Evaluation formula for `vivtHamiltonian`. -/
@[simp, grind =]
theorem vivtHamiltonian_apply (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (eta : ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ)
    (alphaHat : EuclideanSpace ℝ (Fin 3)) (P c t : ℝ) :
    vivtHamiltonian A B eta x m lam lamM alphaHat P c t =
      dotProduct lam (A x t + (B x t *ᵥ (vivtPropulsiveAccel eta P c m alphaHat).ofLp)) +
        lamM * vivtMassRate eta P c := rfl

/-- Explicit algebraic expansion of `vivtHamiltonian`:
$H = \bm{\lambda}^{\top}\bigl(\mathbf{A}(\mathbf{x},t) + \frac{1}{m}\frac{2\eta P}{c}
\mathbb{B}(\mathbf{x},t)\hat{\bm{\alpha}}\bigr) - \lambda_m \frac{2\eta P}{c^2}$. -/
theorem vivtHamiltonian_eq_explicit (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (eta : ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ)
    (alphaHat : EuclideanSpace ℝ (Fin 3)) (P c t : ℝ) :
    vivtHamiltonian A B eta x m lam lamM alphaHat P c t =
      dotProduct lam (A x t + ((1 / m) * (2 * eta * P / c)) • (B x t *ᵥ alphaHat.ofLp)) -
        lamM * (2 * eta * P / c ^ 2) := by
  rw [vivtHamiltonian_def, vivtPropulsiveAccel_def, vivtMassRate_def]
  change dotProduct lam (A x t + (B x t *ᵥ (((1 / m) * (2 * eta * P / c)) • alphaHat.ofLp))) +
      lamM * (-(2 * eta * P / c ^ 2)) = _
  rw [Matrix.mulVec_smul]
  ring

/-- Identification of `vivtHamiltonian` with the canonical Hilbert-space Pontryagin Hamiltonian
`H = L + ⟪λ, f⟫` (zero running Lagrangian cost `L = 0`) on the coupled orbital-and-mass state
space `WithLp 2 (EuclideanSpace ℝ (Fin 6) × ℝ)`. -/
theorem vivtHamiltonian_eq_pontryaginHamiltonian
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (eta : ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ)
    (alphaHat : EuclideanSpace ℝ (Fin 3)) (P c t : ℝ) :
    vivtHamiltonian A B eta x m lam lamM alphaHat P c t =
      (0 : ℝ) + inner ℝ (WithLp.toLp 2 (WithLp.toLp 2 lam, lamM))
        (WithLp.toLp 2 (WithLp.toLp 2 (meeStateRHS A B x
            (vivtPropulsiveAccel eta P c m alphaHat) t),
          vivtMassRate eta P c)) := by
  rw [vivtHamiltonian_def, zero_add, WithLp.prod_inner_apply, meeStateRHS_def]
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- Control-independent unforced Hamiltonian term
$H_0 = \bm{\lambda}^{\top}\mathbf{A}(\mathbf{x}, t)$. -/
@[expose] def vivtUnforcedHamiltonian (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (t : ℝ) : ℝ :=
  dotProduct lam (A x t)

/-- Definitional unfolding of `vivtUnforcedHamiltonian`. -/
theorem vivtUnforcedHamiltonian_def (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (t : ℝ) :
    vivtUnforcedHamiltonian A x lam t = dotProduct lam (A x t) := rfl

/-- Evaluation formula for `vivtUnforcedHamiltonian`. -/
@[simp, grind =]
theorem vivtUnforcedHamiltonian_apply (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (t : ℝ) :
    vivtUnforcedHamiltonian A x lam t = dotProduct lam (A x t) := rfl

/-- Lawden's primer vector $\mathbf{p} = \mathbb{B}(\mathbf{x}, t)^{\top}\bm{\lambda}$ in
$\mathbb{R}^3$. -/
@[expose] def primerVector (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((B x t)ᵀ *ᵥ lam)

/-- Definitional unfolding of `primerVector`. -/
theorem primerVector_def (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (t : ℝ) :
    primerVector B x lam t = WithLp.toLp 2 ((B x t)ᵀ *ᵥ lam) := rfl

/-- Coordinate evaluation formula for `primerVector`. -/
@[simp, grind =]
theorem primerVector_apply (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (t : ℝ) (i : Fin 3) :
    primerVector B x lam t i = ((B x t)ᵀ *ᵥ lam) i := rfl

/-- Optimal thrust steering unit vector $\hat{\bm{\alpha}}^* =
-\mathbb{B}^{\top}\bm{\lambda} / \|\mathbb{B}^{\top}\bm{\lambda}\|$. -/
@[expose] def optimalPrimerVector (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  -(‖primerVector B x lam t‖⁻¹) • primerVector B x lam t

/-- Definitional unfolding of `optimalPrimerVector`. -/
theorem optimalPrimerVector_def (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (t : ℝ) :
    optimalPrimerVector B x lam t =
      -(‖primerVector B x lam t‖⁻¹) • primerVector B x lam t := rfl

/-- Coordinate evaluation formula for `optimalPrimerVector`. -/
@[simp, grind =]
theorem optimalPrimerVector_apply (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (t : ℝ) (i : Fin 3) :
    optimalPrimerVector B x lam t i =
      -(‖primerVector B x lam t‖⁻¹) * ((B x t)ᵀ *ᵥ lam) i := rfl

/-- Whenever $\mathbb{B}(\mathbf{x}, t)^{\top}\bm{\lambda} \neq \mathbf{0}$, `optimalPrimerVector`
is a unit vector in $\mathbb{R}^3$. -/
theorem norm_optimalPrimerVector (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (t : ℝ)
    (hp : primerVector B x lam t ≠ 0) :
    ‖optimalPrimerVector B x lam t‖ = 1 := by
  have hnorm : ‖primerVector B x lam t‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  rw [optimalPrimerVector_def, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hnorm]

private lemma inner_primerVector_eq (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (primerVector B x lam t) v = dotProduct lam (B x t *ᵥ v.ofLp) := by
  have h1 : inner ℝ (primerVector B x lam t) v = dotProduct ((B x t)ᵀ *ᵥ lam) v.ofLp := by
    simp [primerVector_def, PiLp.inner_apply, dotProduct, mul_comm]
  rw [h1, ← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]

private lemma inner_primerVector_optimalPrimerVector
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (t : ℝ) :
    inner ℝ (primerVector B x lam t) (optimalPrimerVector B x lam t) =
      -‖primerVector B x lam t‖ := by
  rw [optimalPrimerVector_def, inner_smul_right, real_inner_self_eq_norm_sq]
  set p := primerVector B x lam t
  by_cases hp : ‖p‖ = 0
  · simp [hp]
  · field_simp [hp]

/-- Decomposition of `vivtHamiltonian` exposing the inner product with `primerVector`:
$H(\hat{\bm{\alpha}}, P, c) = H_0 + \frac{1}{m}\frac{2\eta P}{c}
\langle \mathbb{B}^{\top}\bm{\lambda}, \hat{\bm{\alpha}} \rangle - \lambda_m \frac{2\eta P}{c^2}$.
-/
theorem vivtHamiltonian_eq_inner_primerVector
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (eta : ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM : ℝ)
    (alphaHat : EuclideanSpace ℝ (Fin 3)) (P c t : ℝ) :
    vivtHamiltonian A B eta x m lam lamM alphaHat P c t =
      vivtUnforcedHamiltonian A x lam t +
        ((1 / m) * (2 * eta * P / c)) * inner ℝ (primerVector B x lam t) alphaHat -
        lamM * (2 * eta * P / c ^ 2) := by
  rw [vivtHamiltonian_eq_explicit, vivtUnforcedHamiltonian_apply,
    dotProduct_add, dotProduct_smul, inner_primerVector_eq, smul_eq_mul]

/-- Global minimization of `vivtHamiltonian` over unit steering vectors $\{\hat{\bm{\alpha}} :
\|\hat{\bm{\alpha}}\| = 1\}$ is achieved by `optimalPrimerVector` whenever $\eta \ge 0$, $P \ge 0$,
$c > 0$, and $m > 0$. -/
theorem isMinOn_vivtHamiltonian_primerVector
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) {eta m P c : ℝ}
    (heta : 0 ≤ eta) (hm : 0 < m) (hP : 0 ≤ P) (hc : 0 < c)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (lamM t : ℝ) :
    IsMinOn (fun alphaHat ↦ vivtHamiltonian A B eta x m lam lamM alphaHat P c t)
      {alphaHat : EuclideanSpace ℝ (Fin 3) | ‖alphaHat‖ = 1}
      (optimalPrimerVector B x lam t) := by
  rw [isMinOn_iff]; intro alphaHat halpha
  rw [vivtHamiltonian_eq_inner_primerVector, vivtHamiltonian_eq_inner_primerVector]
  set p := primerVector B x lam t
  have hcs : -‖p‖ ≤ inner ℝ p alphaHat := by
    have habs := abs_real_inner_le_norm p alphaHat; rw [halpha, mul_one] at habs
    exact (abs_le.mp habs).1
  have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ (1 / m) * (2 * eta * P / c))
  rw [inner_primerVector_optimalPrimerVector]; linarith

/-- Strict uniqueness of the unit primer vector minimizer: when $\eta > 0$, $P > 0$, $c > 0$,
$m > 0$, and $\mathbb{B}^{\top}\bm{\lambda} \neq \mathbf{0}$, any unit vector $\hat{\bm{\alpha}}$
achieving the minimum of `vivtHamiltonian` equals `optimalPrimerVector`. -/
theorem eq_optimalPrimerVector_of_isMinOn
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) {eta m P c : ℝ}
    (heta : 0 < eta) (hm : 0 < m) (hP : 0 < P) (hc : 0 < c)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (lamM t : ℝ)
    (hp : primerVector B x lam t ≠ 0)
    {alphaHat : EuclideanSpace ℝ (Fin 3)} (halpha : ‖alphaHat‖ = 1)
    (hmin : IsMinOn (fun a ↦ vivtHamiltonian A B eta x m lam lamM a P c t)
      {a : EuclideanSpace ℝ (Fin 3) | ‖a‖ = 1} alphaHat) :
    alphaHat = optimalPrimerVector B x lam t := by
  set p := primerVector B x lam t
  have hnorm_p : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hle := isMinOn_iff.mp hmin _ (norm_optimalPrimerVector B x lam t hp)
  rw [vivtHamiltonian_eq_inner_primerVector, vivtHamiltonian_eq_inner_primerVector,
    inner_primerVector_optimalPrimerVector] at hle
  have hcoeff : 0 < (1 / m) * (2 * eta * P / c) := by positivity
  have hinner_le : inner ℝ p alphaHat ≤ -‖p‖ := by nlinarith
  have hcs : -‖p‖ ≤ inner ℝ p alphaHat := by
    have habs := abs_real_inner_le_norm p alphaHat; rw [halpha, mul_one] at habs
    exact (abs_le.mp habs).1
  have hinner_eq : inner ℝ alphaHat p = -‖p‖ := by
    rw [real_inner_comm]; exact le_antisymm hinner_le hcs
  have hnorm_sum : ‖alphaHat + (‖p‖⁻¹ • p)‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, halpha, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_p.le),
      inv_mul_cancel₀ hnorm_p.ne', inner_smul_right, hinner_eq, mul_neg,
      inv_mul_cancel₀ hnorm_p.ne']
    ring
  rw [optimalPrimerVector_def, neg_smul]
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sum))

/-- VIVT power switching function
$S = \frac{\|\mathbb{B}(\mathbf{x}, t)^{\top}\bm{\lambda}\|}{m} + \frac{\lambda_m}{c}$. -/
@[expose] def powerSwitchingFun (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM c t : ℝ) : ℝ :=
  ‖primerVector B x lam t‖ / m + lamM / c

/-- Definitional unfolding of `powerSwitchingFun`. -/
theorem powerSwitchingFun_def (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM c t : ℝ) :
    powerSwitchingFun B x m lam lamM c t = ‖primerVector B x lam t‖ / m + lamM / c := rfl

/-- Evaluation formula for `powerSwitchingFun`. -/
@[simp, grind =]
theorem powerSwitchingFun_apply (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM c t : ℝ) :
    powerSwitchingFun B x m lam lamM c t = ‖primerVector B x lam t‖ / m + lamM / c := rfl

/-- Monotonicity upper bound on `powerSwitchingFun` when $\lambda_m \le 0$: for any
$0 < c \le c_{\max}$, $S(c) \le S(c_{\max})$, so $c = c_{\max}$ maximizes $S$ across
$[c_{\min}, c_{\max}]$. -/
theorem powerSwitchingFun_le_cMax
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) {lamM c cMax : ℝ}
    (hlamM : lamM ≤ 0) (hc : 0 < c) (hcc : c ≤ cMax) (t : ℝ) :
    powerSwitchingFun B x m lam lamM c t ≤ powerSwitchingFun B x m lam lamM cMax t := by
  rw [powerSwitchingFun_apply, powerSwitchingFun_apply]
  have hneg : (-lamM) / cMax ≤ (-lamM) / c :=
    div_le_div_of_nonneg_left (neg_nonneg.mpr hlamM) hc hcc
  have hdiv : lamM / c ≤ lamM / cMax := by
    rw [neg_div, neg_div] at hneg
    linarith
  linarith

/-- Substitution of `optimalPrimerVector` into `vivtHamiltonian` yields
$H(\hat{\bm{\alpha}}^*, P, c) = H_0 - S \frac{2\eta P}{c}$ whenever $m \neq 0$ and $c \neq 0$. -/
theorem vivtHamiltonian_at_optimalPrimerVector
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (eta : ℝ)
    (x : Fin 6 → ℝ) {m : ℝ} (hm : m ≠ 0) (lam : Fin 6 → ℝ) (lamM P : ℝ)
    {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    vivtHamiltonian A B eta x m lam lamM (optimalPrimerVector B x lam t) P c t =
      vivtUnforcedHamiltonian A x lam t -
        powerSwitchingFun B x m lam lamM c t * (2 * eta * P / c) := by
  rw [vivtHamiltonian_eq_inner_primerVector, powerSwitchingFun_apply,
    inner_primerVector_optimalPrimerVector]
  field_simp [hm, hc]; ring

/-- Thrust-form Hamiltonian identity $H(\hat{\bm{\alpha}}^*, P, c) = H_0 - S \cdot T$ whenever
$m \neq 0$ and $c \neq 0$. -/
theorem vivtHamiltonian_at_optimalPrimerVector_eq_thrust
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (eta : ℝ)
    (x : Fin 6 → ℝ) {m : ℝ} (hm : m ≠ 0) (lam : Fin 6 → ℝ) (lamM P : ℝ)
    {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    vivtHamiltonian A B eta x m lam lamM (optimalPrimerVector B x lam t) P c t =
      vivtUnforcedHamiltonian A x lam t -
        powerSwitchingFun B x m lam lamM c t * vivtThrust eta P c := by
  rw [vivtHamiltonian_at_optimalPrimerVector A B eta x hm lam lamM P hc t, vivtThrust_def]

/-! ### 2. Bang-Off-Bang Power, Exhaust-Velocity Optimization, and Erratum -/

/-- Optimal bang-off-bang thruster input power $P^*(S) = P_{\max}$ if $S > 0$, else $0$. -/
@[expose] def vivtOptimalPower (pMax S : ℝ) : ℝ := if 0 < S then pMax else 0

/-- Definitional unfolding of `vivtOptimalPower`. -/
theorem vivtOptimalPower_def (pMax S : ℝ) :
    vivtOptimalPower pMax S = if 0 < S then pMax else 0 := rfl

/-- Evaluation formula for `vivtOptimalPower`. -/
@[simp, grind =]
theorem vivtOptimalPower_apply (pMax S : ℝ) :
    vivtOptimalPower pMax S = if 0 < S then pMax else 0 := rfl

/-- When $S > 0$, `vivtOptimalPower` selects $P_{\max}$. -/
theorem vivtOptimalPower_of_pos (pMax : ℝ) {S : ℝ} (hS : 0 < S) :
    vivtOptimalPower pMax S = pMax := ite_eq_left hS

/-- When $S \le 0$ (in particular when $S < 0$), `vivtOptimalPower` selects $0$. -/
theorem vivtOptimalPower_of_nonpos (pMax : ℝ) {S : ℝ} (hS : S ≤ 0) :
    vivtOptimalPower pMax S = 0 := ite_eq_right (not_lt.mpr hS)

/-- `vivtOptimalPower pMax S` belongs to $[0, P_{\max}]$ whenever $P_{\max} \ge 0$. -/
theorem vivtOptimalPower_mem_Icc {pMax : ℝ} (hpMax : 0 ≤ pMax) (S : ℝ) :
    vivtOptimalPower pMax S ∈ Set.Icc 0 pMax := by
  rw [vivtOptimalPower_apply]; split_ifs
  · exact Set.right_mem_Icc.mpr hpMax
  · exact Set.left_mem_Icc.mpr hpMax

/-- Global minimization of `vivtHamiltonian` over admissible power $P \in [0, P_{\max}]$ at
$\hat{\bm{\alpha}} = \hat{\bm{\alpha}}^*$ is achieved by `vivtOptimalPower pMax S` whenever
$\eta \ge 0$, $m \neq 0$, and $c > 0$. -/
theorem isMinOn_vivtHamiltonian_power
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) {eta m c : ℝ}
    (heta : 0 ≤ eta) (hm : m ≠ 0) (hc : 0 < c) (pMax : ℝ)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (lamM t : ℝ) :
    let S := powerSwitchingFun B x m lam lamM c t
    IsMinOn (fun P ↦ vivtHamiltonian A B eta x m lam lamM (optimalPrimerVector B x lam t) P c t)
      (Set.Icc 0 pMax) (vivtOptimalPower pMax S) := by
  intro S; rw [isMinOn_iff]; intro P hP
  rw [vivtHamiltonian_at_optimalPrimerVector A B eta x hm lam lamM _ hc.ne' t,
    vivtHamiltonian_at_optimalPrimerVector A B eta x hm lam lamM _ hc.ne' t]
  rcases lt_or_ge 0 S with hS | hS
  · rw [vivtOptimalPower_of_pos pMax hS]
    have hdiff : S * (2 * eta * P / c) ≤ S * (2 * eta * pMax / c) := by
      have hmul : P * (2 * eta / c) ≤ pMax * (2 * eta / c) :=
        mul_le_mul_of_nonneg_right hP.2 (by positivity)
      calc S * (2 * eta * P / c) = S * (P * (2 * eta / c)) := by ring
        _ ≤ S * (pMax * (2 * eta / c)) := mul_le_mul_of_nonneg_left hmul hS.le
        _ = S * (2 * eta * pMax / c) := by ring
    linarith
  · rw [vivtOptimalPower_of_nonpos pMax hS]
    have hnonpos : S * (2 * eta * P / c) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hS (by positivity [hP.1])
    simp only [mul_zero, zero_div, sub_zero]
    linarith

/-- Exact exhaust-velocity partial derivative of `vivtHamiltonian` at optimal primer steering:
$\frac{\partial H}{\partial c}(\hat{\bm{\alpha}}^*, P, c) =
\frac{2\eta P}{c^2} \bigl(\frac{\|\mathbb{B}^{\top}\bm{\lambda}\|}{m} +
\frac{2\lambda_m}{c}\bigr)$ for $m \neq 0$ and $c \neq 0$. -/
theorem hasDerivAt_vivtHamiltonian_exhaustVel
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (eta : ℝ)
    (x : Fin 6 → ℝ) {m : ℝ} (hm : m ≠ 0) (lam : Fin 6 → ℝ) (lamM P : ℝ)
    {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦
        vivtHamiltonian A B eta x m lam lamM (optimalPrimerVector B x lam t) P u t)
      ((2 * eta * P / c ^ 2) * (‖primerVector B x lam t‖ / m + 2 * lamM / c)) c := by
  set p := primerVector B x lam t
  let a : ℝ := -(2 * eta * P * ‖p‖ / m)
  let b : ℝ := -(2 * eta * P * lamM)
  have hfn :
      (fun u : ℝ ↦ vivtHamiltonian A B eta x m lam lamM (optimalPrimerVector B x lam t) P u t) =
      fun u : ℝ ↦ vivtUnforcedHamiltonian A x lam t + a * u⁻¹ + b * (u ^ 2)⁻¹ := by
    ext u
    rw [vivtHamiltonian_eq_inner_primerVector, inner_primerVector_optimalPrimerVector]
    dsimp only [a, b, p]; ring
  rw [hfn]
  have h1 := (hasDerivAt_inv hc).const_mul a
  have h2 := ((hasDerivAt_pow 2 c).inv (pow_ne_zero 2 hc)).const_mul b
  refine ((h1.const_add (vivtUnforcedHamiltonian A x lam t)).add h2).congr_deriv ?_
  dsimp only [a, b, p]; field_simp [hm, hc]; ring

/-- Unconstrained stationary exhaust velocity $c_{\mathrm{op}} =
-\frac{2 m \lambda_m}{\|\mathbb{B}(\mathbf{x}, t)^{\top}\bm{\lambda}\|}$ solving
$\partial H / \partial c = 0$. -/
@[expose] def vivtUnconstrainedCOp (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM t : ℝ) : ℝ :=
  -(2 * m * lamM) / ‖primerVector B x lam t‖

/-- Definitional unfolding of `vivtUnconstrainedCOp`. -/
theorem vivtUnconstrainedCOp_def (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM t : ℝ) :
    vivtUnconstrainedCOp B x m lam lamM t = -(2 * m * lamM) / ‖primerVector B x lam t‖ := rfl

/-- Evaluation formula for `vivtUnconstrainedCOp`. -/
@[simp, grind =]
theorem vivtUnconstrainedCOp_apply (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) (m : ℝ) (lam : Fin 6 → ℝ) (lamM t : ℝ) :
    vivtUnconstrainedCOp B x m lam lamM t = -(2 * m * lamM) / ‖primerVector B x lam t‖ := rfl

/-- Stationarity equivalence: when $\eta \neq 0$, $P \neq 0$, $m \neq 0$, $c \neq 0$, and
$\mathbb{B}^{\top}\bm{\lambda} \neq \mathbf{0}$, the exhaust-velocity partial derivative vanishes
at $c$ if and only if $c = c_{\mathrm{op}}$. -/
theorem hasDerivAt_vivtHamiltonian_exhaustVel_eq_zero_iff
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    {eta m P c : ℝ} (heta : eta ≠ 0) (hm : m ≠ 0) (hP : P ≠ 0) (hc : c ≠ 0)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (t : ℝ)
    (hp : primerVector B x lam t ≠ 0) (lamM : ℝ) :
    (2 * eta * P / c ^ 2) * (‖primerVector B x lam t‖ / m + 2 * lamM / c) = 0 ↔
      c = vivtUnconstrainedCOp B x m lam lamM t := by
  have hnorm : ‖primerVector B x lam t‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hpre : 2 * eta * P / c ^ 2 ≠ 0 := by positivity
  rw [vivtUnconstrainedCOp_apply, mul_eq_zero, or_iff_right hpre]
  constructor <;> intro h
  · field_simp [hm, hc, hnorm] at h ⊢; linarith
  · by_cases hlam : lamM = 0
    · subst hlam; simp only [mul_zero, neg_zero, zero_div] at h; exact absurd h hc
    · rw [h]; field_simp [hm, hnorm, hlam]; ring

/-- Three-branch piecewise optimal exhaust velocity $c^*$ on $[c_{\min}, c_{\max}]$. -/
@[expose] def vivtOptimalCPiecewise (cMin cMax cOp : ℝ) : ℝ :=
  if cMax ≤ cOp then cMax else if cOp ≤ cMin then cMin else cOp

/-- Definitional unfolding of `vivtOptimalCPiecewise`. -/
theorem vivtOptimalCPiecewise_def (cMin cMax cOp : ℝ) :
    vivtOptimalCPiecewise cMin cMax cOp =
      if cMax ≤ cOp then cMax else if cOp ≤ cMin then cMin else cOp := rfl

/-- Evaluation formula for `vivtOptimalCPiecewise`. -/
@[simp, grind =]
theorem vivtOptimalCPiecewise_apply (cMin cMax cOp : ℝ) :
    vivtOptimalCPiecewise cMin cMax cOp =
      if cMax ≤ cOp then cMax else if cOp ≤ cMin then cMin else cOp := rfl

/-- Clamped max-min optimal exhaust velocity $c^* = \max\{c_{\min}, \min[c_{\mathrm{op}},
c_{\max}]\}$. -/
@[expose] def vivtOptimalC (cMin cMax cOp : ℝ) : ℝ := max cMin (min cOp cMax)

/-- Definitional unfolding of `vivtOptimalC`. -/
theorem vivtOptimalC_def (cMin cMax cOp : ℝ) :
    vivtOptimalC cMin cMax cOp = max cMin (min cOp cMax) := rfl

/-- Evaluation formula for `vivtOptimalC`. -/
@[simp, grind =]
theorem vivtOptimalC_apply (cMin cMax cOp : ℝ) :
    vivtOptimalC cMin cMax cOp = max cMin (min cOp cMax) := rfl

/-- Equivalence between the three-branch conditional `vivtOptimalCPiecewise` and the max-min
formula `vivtOptimalC` whenever $c_{\min} \le c_{\max}$. -/
theorem vivtOptimalCPiecewise_eq {cMin cMax : ℝ} (hcc : cMin ≤ cMax) (cOp : ℝ) :
    vivtOptimalCPiecewise cMin cMax cOp = vivtOptimalC cMin cMax cOp := by
  rw [vivtOptimalCPiecewise_apply, vivtOptimalC_apply]
  split_ifs with h1 h2
  · rw [min_eq_right h1, max_eq_right hcc]
  · rw [min_eq_left (le_of_not_ge h1), max_eq_left h2]
  · rw [min_eq_left (le_of_not_ge h1), max_eq_right (le_of_not_ge h2)]

/-- Identification of `vivtOptimalC` with the metric interval projection `Set.projIcc`. -/
theorem vivtOptimalC_eq_projIcc {cMin cMax : ℝ} (hcc : cMin ≤ cMax) (cOp : ℝ) :
    vivtOptimalC cMin cMax cOp = (Set.projIcc cMin cMax hcc cOp : ℝ) := by
  rw [vivtOptimalC_apply]
  rcases le_total cOp cMin with h1 | h1
  · rw [Set.projIcc_of_le_left hcc h1, min_eq_left (h1.trans hcc), max_eq_left h1]
  · rcases le_total cOp cMax with h2 | h2
    · rw [Set.projIcc_of_mem hcc ⟨h1, h2⟩, min_eq_left h2, max_eq_right h1]
    · rw [Set.projIcc_of_right_le hcc h2, min_eq_right h2, max_eq_right hcc]

/-- `vivtOptimalC cMin cMax cOp` always lies in $[c_{\min}, c_{\max}]$ when
$c_{\min} \le c_{\max}$. -/
theorem vivtOptimalC_mem_Icc {cMin cMax : ℝ} (hcc : cMin ≤ cMax) (cOp : ℝ) :
    vivtOptimalC cMin cMax cOp ∈ Set.Icc cMin cMax := by
  rw [vivtOptimalC_eq_projIcc hcc cOp]; exact (Set.projIcc cMin cMax hcc cOp).property

/-- Exact rational factorization of the Hamiltonian difference across two exhaust velocities
$c$ and $c^*$:
$H(\hat{\bm{\alpha}}^*, P, c) - H(\hat{\bm{\alpha}}^*, P, c^*) =
\frac{\eta P \|\mathbf{p}\|}{m c^2 (c^*)^2} (c - c^*)
\bigl(c (c^* - c_{\mathrm{op}}) + c^* (c - c_{\mathrm{op}})\bigr)$
whenever $m \neq 0$, $\mathbf{p} \neq \mathbf{0}$, $c \neq 0$, and $c^* \neq 0$. -/
theorem vivtHamiltonian_sub_optimalC
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (eta : ℝ)
    (x : Fin 6 → ℝ) {m : ℝ} (hm : m ≠ 0) (lam : Fin 6 → ℝ) (lamM P : ℝ)
    {c cStar : ℝ} (hc : c ≠ 0) (hcStar : cStar ≠ 0) (t : ℝ)
    (hp : primerVector B x lam t ≠ 0) :
    let p := primerVector B x lam t
    let cOp := vivtUnconstrainedCOp B x m lam lamM t
    vivtHamiltonian A B eta x m lam lamM (optimalPrimerVector B x lam t) P c t -
        vivtHamiltonian A B eta x m lam lamM (optimalPrimerVector B x lam t) P cStar t =
      (eta * P * ‖p‖ / (m * c ^ 2 * cStar ^ 2)) * (c - cStar) *
        (c * (cStar - cOp) + cStar * (c - cOp)) := by
  intro p cOp
  have hnorm_p : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hlamM : lamM = -(‖p‖ * cOp) / (2 * m) := by
    change lamM = -(‖primerVector B x lam t‖ * vivtUnconstrainedCOp B x m lam lamM t) / (2 * m)
    rw [vivtUnconstrainedCOp_apply]; field_simp [hm, hnorm_p]
  rw [vivtHamiltonian_at_optimalPrimerVector A B eta x hm lam lamM P hc t,
    vivtHamiltonian_at_optimalPrimerVector A B eta x hm lam lamM P hcStar t,
    powerSwitchingFun_apply, powerSwitchingFun_apply]
  change (vivtUnforcedHamiltonian A x lam t - (‖p‖ / m + lamM / c) * (2 * eta * P / c)) -
    (vivtUnforcedHamiltonian A x lam t - (‖p‖ / m + lamM / cStar) * (2 * eta * P / cStar)) = _
  rw [hlamM]; field_simp [hm, hc, hcStar]; ring

private lemma exhaustVel_factor_cases {cMin cMax : ℝ} (cOp : ℝ) {c : ℝ}
    (hcMin : 0 < cMin) (hcc : cMin ≤ cMax) (hc : c ∈ Set.Icc cMin cMax) :
    let cStar := vivtOptimalC cMin cMax cOp
    0 ≤ (c - cStar) * (c * (cStar - cOp) + cStar * (c - cOp)) ∧
      (c ≠ cStar → 0 < (c - cStar) * (c * (cStar - cOp) + cStar * (c - cOp))) := by
  intro cStar
  have hc_pos : 0 < c := lt_of_lt_of_le hcMin hc.1
  rcases le_total cOp cMin with h1 | h1
  · have hcStar_eq : cStar = cMin := by
      dsimp only [cStar]; rw [vivtOptimalC_apply, min_eq_left (h1.trans hcc), max_eq_left h1]
    rw [hcStar_eq]
    refine ⟨mul_nonneg (sub_nonneg.mpr hc.1) (add_nonneg (mul_nonneg hc_pos.le (sub_nonneg.mpr h1))
      (mul_nonneg hcMin.le (sub_nonneg.mpr (h1.trans hc.1)))), fun hne ↦ ?_⟩
    have hlt : cMin < c := lt_of_le_of_ne hc.1 (Ne.symm hne)
    exact mul_pos (sub_pos.mpr hlt) (add_pos_of_nonneg_of_pos
      (mul_nonneg hc_pos.le (sub_nonneg.mpr h1))
      (mul_pos hcMin (sub_pos.mpr (lt_of_le_of_lt h1 hlt))))
  · rcases le_total cOp cMax with h2 | h2
    · have hcStar_eq : cStar = cOp := by
        dsimp only [cStar]; rw [vivtOptimalC_apply, min_eq_left h2, max_eq_right h1]
      rw [hcStar_eq]
      have hid : (c - cOp) * (c * (cOp - cOp) + cOp * (c - cOp)) = cOp * (c - cOp) ^ 2 := by ring
      rw [hid]; have hcOp_pos : 0 < cOp := lt_of_lt_of_le hcMin h1
      exact ⟨mul_nonneg hcOp_pos.le (sq_nonneg _),
        fun hne ↦ mul_pos hcOp_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))⟩
    · have hcStar_eq : cStar = cMax := by
        dsimp only [cStar]; rw [vivtOptimalC_apply, min_eq_right h2, max_eq_right hcc]
      rw [hcStar_eq]; have hcMax_pos : 0 < cMax := lt_of_lt_of_le hcMin hcc
      refine ⟨mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hc.2) (add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hc_pos.le (sub_nonpos.mpr h2))
        (mul_nonpos_of_nonneg_of_nonpos hcMax_pos.le (sub_nonpos.mpr (hc.2.trans h2)))),
        fun hne ↦ ?_⟩
      have hlt : c < cMax := lt_of_le_of_ne hc.2 hne
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (add_neg_of_nonpos_of_neg
        (mul_nonpos_of_nonneg_of_nonpos hc_pos.le (sub_nonpos.mpr h2))
        (mul_neg_of_pos_of_neg hcMax_pos (sub_neg.mpr (lt_of_lt_of_le hlt h2))))

/-- Global minimization of `vivtHamiltonian` over admissible exhaust velocity
$c \in [c_{\min}, c_{\max}]$ at $\hat{\bm{\alpha}} = \hat{\bm{\alpha}}^*$ is achieved by
`vivtOptimalC cMin cMax cOp` whenever $\eta \ge 0$, $m > 0$, $P \ge 0$,
$\mathbb{B}^{\top}\bm{\lambda} \neq \mathbf{0}$, and $0 < c_{\min} \le c_{\max}$. -/
theorem isMinOn_vivtHamiltonian_exhaustVel
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) {eta m P cMin cMax : ℝ}
    (heta : 0 ≤ eta) (hm : 0 < m) (hP : 0 ≤ P)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (lamM t : ℝ)
    (hp : primerVector B x lam t ≠ 0)
    (hcMin : 0 < cMin) (hcc : cMin ≤ cMax) :
    let cStar := vivtOptimalC cMin cMax (vivtUnconstrainedCOp B x m lam lamM t)
    IsMinOn (fun c ↦ vivtHamiltonian A B eta x m lam lamM (optimalPrimerVector B x lam t) P c t)
      (Set.Icc cMin cMax) cStar := by
  intro cStar; rw [isMinOn_iff]; intro c hc
  have hc_pos : 0 < c := lt_of_lt_of_le hcMin hc.1
  have hcStar_pos : 0 < cStar := lt_of_lt_of_le hcMin (vivtOptimalC_mem_Icc hcc _).1
  have hsub := vivtHamiltonian_sub_optimalC A B eta x hm.ne' lam lamM P
    hc_pos.ne' hcStar_pos.ne' t hp
  set p := primerVector B x lam t; set cOp := vivtUnconstrainedCOp B x m lam lamM t
  have hcoeff : 0 ≤ eta * P * ‖p‖ / (m * c ^ 2 * cStar ^ 2) := by positivity
  have hdiff := mul_nonneg hcoeff (exhaustVel_factor_cases cOp hcMin hcc hc).1
  linarith

/-- Strict uniqueness of the optimal exhaust velocity $c^*$ on $[c_{\min}, c_{\max}]$ when
$\eta > 0$, $P > 0$, $m > 0$, $\mathbb{B}^{\top}\bm{\lambda} \neq \mathbf{0}$, and
$0 < c_{\min} \le c_{\max}$. -/
theorem eq_vivtOptimalC_of_isMinOn
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) {eta m P cMin cMax : ℝ}
    (heta : 0 < eta) (hm : 0 < m) (hP : 0 < P)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (lamM t : ℝ)
    (hp : primerVector B x lam t ≠ 0)
    (hcMin : 0 < cMin) (hcc : cMin ≤ cMax)
    {c : ℝ} (hc : c ∈ Set.Icc cMin cMax)
    (hmin : IsMinOn
      (fun u ↦ vivtHamiltonian A B eta x m lam lamM (optimalPrimerVector B x lam t) P u t)
      (Set.Icc cMin cMax) c) :
    c = vivtOptimalC cMin cMax (vivtUnconstrainedCOp B x m lam lamM t) := by
  by_contra hne
  set cStar := vivtOptimalC cMin cMax (vivtUnconstrainedCOp B x m lam lamM t)
  have hc_pos : 0 < c := lt_of_lt_of_le hcMin hc.1
  have hcStar_pos : 0 < cStar := lt_of_lt_of_le hcMin (vivtOptimalC_mem_Icc hcc _).1
  have hsub := vivtHamiltonian_sub_optimalC A B eta x hm.ne' lam lamM P
    hc_pos.ne' hcStar_pos.ne' t hp
  set p := primerVector B x lam t; set cOp := vivtUnconstrainedCOp B x m lam lamM t
  have hnorm_p : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hcoeff : 0 < eta * P * ‖p‖ / (m * c ^ 2 * cStar ^ 2) := by positivity
  have hdiff := mul_pos hcoeff ((exhaustVel_factor_cases cOp hcMin hcc hc).2 hne)
  have hle := isMinOn_iff.mp hmin cStar (vivtOptimalC_mem_Icc hcc _)
  linarith

private lemma powerSwitchingFun_pos_of_half_cOp_lt
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) {m : ℝ} (hm : 0 < m) (lam : Fin 6 → ℝ) {lamM t c : ℝ}
    (hp : 0 < ‖primerVector B x lam t‖) (hc : 0 < c)
    (hhalf : vivtUnconstrainedCOp B x m lam lamM t < 2 * c) :
    0 < powerSwitchingFun B x m lam lamM c t := by
  rw [vivtUnconstrainedCOp_apply] at hhalf; rw [powerSwitchingFun_apply]
  have hnum : 0 < ‖primerVector B x lam t‖ ^ 2 * c + m * lamM * ‖primerVector B x lam t‖ := by
    have hlt : -(2 * m * lamM) < 2 * c * ‖primerVector B x lam t‖ := (div_lt_iff₀ hp).mp hhalf
    nlinarith
  have hid : ‖primerVector B x lam t‖ / m + lamM / c =
      (‖primerVector B x lam t‖ ^ 2 * c + m * lamM * ‖primerVector B x lam t‖) /
        (m * c * ‖primerVector B x lam t‖) := by
    field_simp [hm.ne', hc.ne', hp.ne']
  rw [hid]; positivity

/-- Sign invariance of the power switching function between $c^*$ and $c_{\max}$: for $m > 0$,
$\|\mathbb{B}^{\top}\bm{\lambda}\| > 0$, $\lambda_m < 0$, and $0 < c_{\min} \le c_{\max}$,
$S(c^*) > 0 \iff S(c_{\max}) > 0$ and $S(c^*) < 0 \iff S(c_{\max}) < 0$. -/
theorem sign_powerSwitchingFun_optimalC_iff
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
    (x : Fin 6 → ℝ) {m : ℝ} (hm : 0 < m) (lam : Fin 6 → ℝ) {lamM t cMin cMax : ℝ}
    (hp : 0 < ‖primerVector B x lam t‖) (hlamM : lamM < 0)
    (hcMin : 0 < cMin) (hcc : cMin ≤ cMax) :
    let cStar := vivtOptimalC cMin cMax (vivtUnconstrainedCOp B x m lam lamM t)
    (0 < powerSwitchingFun B x m lam lamM cStar t ↔
      0 < powerSwitchingFun B x m lam lamM cMax t) ∧
    (powerSwitchingFun B x m lam lamM cStar t < 0 ↔
      powerSwitchingFun B x m lam lamM cMax t < 0) := by
  intro cStar
  set cOp := vivtUnconstrainedCOp B x m lam lamM t
  have hcOp_pos : 0 < cOp := by
    dsimp only [cOp, vivtUnconstrainedCOp_apply]; exact div_pos (by nlinarith) hp
  have hcMax_pos : 0 < cMax := lt_of_lt_of_le hcMin hcc
  have hcStar_pos : 0 < cStar := lt_of_lt_of_le hcMin (vivtOptimalC_mem_Icc hcc cOp).1
  rcases le_or_gt cMax cOp with hge | hlt
  · have hcStar_eq : cStar = cMax := by
      dsimp only [cStar]; rw [vivtOptimalC_apply, min_eq_right hge, max_eq_right hcc]
    rw [hcStar_eq]; exact ⟨Iff.rfl, Iff.rfl⟩
  · have hcOp_le_cStar : cOp ≤ cStar := by
      dsimp only [cStar]; rw [vivtOptimalC_apply, min_eq_left hlt.le]; exact le_max_right cMin cOp
    have hS_star := powerSwitchingFun_pos_of_half_cOp_lt B x hm lam hp hcStar_pos (by linarith)
    have hS_max := powerSwitchingFun_pos_of_half_cOp_lt B x hm lam hp hcMax_pos (by linarith)
    exact ⟨⟨fun _ ↦ hS_max, fun _ ↦ hS_star⟩,
      ⟨fun h ↦ absurd h (not_lt.mpr hS_star.le), fun h ↦ absurd h (not_lt.mpr hS_max.le)⟩⟩

/-- When $S(c_{\max}) > 0$ (under $m > 0$, $\|\mathbb{B}^{\top}\bm{\lambda}\| > 0$,
$\lambda_m < 0$, and $0 < c_{\min} \le c_{\max}$), optimal bang-off-bang power at $c^*$ selects
$P_{\max}$. -/
theorem vivtOptimalPower_optimalC_of_pos_cMax
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (pMax : ℝ)
    (x : Fin 6 → ℝ) {m : ℝ} (hm : 0 < m) (lam : Fin 6 → ℝ) {lamM t cMin cMax : ℝ}
    (hp : 0 < ‖primerVector B x lam t‖) (hlamM : lamM < 0)
    (hcMin : 0 < cMin) (hcc : cMin ≤ cMax)
    (hS : 0 < powerSwitchingFun B x m lam lamM cMax t) :
    let cStar := vivtOptimalC cMin cMax (vivtUnconstrainedCOp B x m lam lamM t)
    vivtOptimalPower pMax (powerSwitchingFun B x m lam lamM cStar t) = pMax :=
  vivtOptimalPower_of_pos pMax
    ((sign_powerSwitchingFun_optimalC_iff B x hm lam hp hlamM hcMin hcc).1.mpr hS)

/-- When $S(c_{\max}) < 0$ (under $m > 0$, $\|\mathbb{B}^{\top}\bm{\lambda}\| > 0$,
$\lambda_m < 0$, and $0 < c_{\min} \le c_{\max}$), optimal bang-off-bang power at $c^*$ selects
$0$. -/
theorem vivtOptimalPower_optimalC_of_neg_cMax
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (pMax : ℝ)
    (x : Fin 6 → ℝ) {m : ℝ} (hm : 0 < m) (lam : Fin 6 → ℝ) {lamM t cMin cMax : ℝ}
    (hp : 0 < ‖primerVector B x lam t‖) (hlamM : lamM < 0)
    (hcMin : 0 < cMin) (hcc : cMin ≤ cMax)
    (hS : powerSwitchingFun B x m lam lamM cMax t < 0) :
    let cStar := vivtOptimalC cMin cMax (vivtUnconstrainedCOp B x m lam lamM t)
    vivtOptimalPower pMax (powerSwitchingFun B x m lam lamM cStar t) = 0 :=
  vivtOptimalPower_of_nonpos pMax
    ((sign_powerSwitchingFun_optimalC_iff B x hm lam hp hlamM hcMin hcc).2.mpr hS).le

/-- Joint global minimization of `vivtHamiltonian` over the full 3D admissible control product
$\{\hat{\bm{\alpha}} : \|\hat{\bm{\alpha}}\| = 1\} \times [0, P_{\max}] \times
[c_{\min}, c_{\max}]$ by $(\hat{\bm{\alpha}}^*, P^*(S(c^*)), c^*)$ whenever $\eta \ge 0$,
$m > 0$, $\mathbb{B}^{\top}\bm{\lambda} \neq \mathbf{0}$, and $0 < c_{\min} \le c_{\max}$. -/
theorem isMinOn_vivtHamiltonian_joint
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) {eta m cMin cMax : ℝ}
    (heta : 0 ≤ eta) (hm : 0 < m) (pMax : ℝ)
    (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (lamM t : ℝ)
    (hp : primerVector B x lam t ≠ 0)
    (hcMin : 0 < cMin) (hcc : cMin ≤ cMax) :
    let alphaStar := optimalPrimerVector B x lam t
    let cStar := vivtOptimalC cMin cMax (vivtUnconstrainedCOp B x m lam lamM t)
    let pStar := vivtOptimalPower pMax (powerSwitchingFun B x m lam lamM cStar t)
    IsMinOn (fun u : EuclideanSpace ℝ (Fin 3) × ℝ × ℝ ↦
        vivtHamiltonian A B eta x m lam lamM u.1 u.2.1 u.2.2 t)
      ({alphaHat : EuclideanSpace ℝ (Fin 3) | ‖alphaHat‖ = 1} ×ˢ
        (Set.Icc 0 pMax ×ˢ Set.Icc cMin cMax))
      (alphaStar, pStar, cStar) := by
  intro alphaStar cStar pStar; rw [isMinOn_iff]; rintro ⟨alphaHat, P, c⟩ ⟨halpha, hP, hc⟩
  have hcStar_pos : 0 < cStar := lt_of_lt_of_le hcMin (vivtOptimalC_mem_Icc hcc _).1
  have hc_pos : 0 < c := lt_of_lt_of_le hcMin hc.1
  exact (isMinOn_iff.mp
    (isMinOn_vivtHamiltonian_power A B heta hm.ne' hcStar_pos pMax x lam lamM t) P hP).trans
    ((isMinOn_iff.mp
      (isMinOn_vivtHamiltonian_exhaustVel A B heta hm hP.1 x lam lamM t hp hcMin hcc) c hc).trans
      (isMinOn_iff.mp
        (isMinOn_vivtHamiltonian_primerVector A B heta hm hP.1 hc_pos x lam lamM t)
        alphaHat halpha))

/-- Joint admissibility and global Hamiltonian minimization on a `VivtThruster` with
$P_{\min} = 0$ and $P_{\max} \ge 0$: the feedback triple
$(\hat{\bm{\alpha}}^*, P^*(S(c^*)), c^*)$ satisfies `IsAdmissibleVivtControl` and minimizes
`vivtHamiltonian` over all admissible VIVT controls whenever $\eta \ge 0$, $m > 0$,
$\mathbb{B}^{\top}\bm{\lambda} \neq \mathbf{0}$, and $0 < c_{\min} \le c_{\max}$. -/
theorem vivtOptimalControl_isAdmissible_and_isMinOn
    (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
    (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ) (eng : VivtThruster)
    (heta : 0 ≤ eng.eta) (hpMin : eng.pMin = 0)
    (hpMax : 0 ≤ eng.pMax) (hcMin : 0 < eng.cMin) (hcc : eng.cMin ≤ eng.cMax)
    {m : ℝ} (hm : 0 < m) (x : Fin 6 → ℝ) (lam : Fin 6 → ℝ) (lamM t : ℝ)
    (hp : primerVector B x lam t ≠ 0) :
    let alphaStar := optimalPrimerVector B x lam t
    let cStar := vivtOptimalC eng.cMin eng.cMax (vivtUnconstrainedCOp B x m lam lamM t)
    let pStar := vivtOptimalPower eng.pMax (powerSwitchingFun B x m lam lamM cStar t)
    IsAdmissibleVivtControl eng alphaStar pStar cStar ∧
      IsMinOn (fun u : EuclideanSpace ℝ (Fin 3) × ℝ × ℝ ↦
          vivtHamiltonian A B eng.eta x m lam lamM u.1 u.2.1 u.2.2 t)
        {u : EuclideanSpace ℝ (Fin 3) × ℝ × ℝ |
          IsAdmissibleVivtControl eng u.1 u.2.1 u.2.2}
        (alphaStar, pStar, cStar) := by
  intro alphaStar cStar pStar
  have hpMem := vivtOptimalPower_mem_Icc hpMax (powerSwitchingFun B x m lam lamM cStar t)
  have hcMem := vivtOptimalC_mem_Icc hcc (vivtUnconstrainedCOp B x m lam lamM t)
  refine ⟨⟨norm_optimalPrimerVector B x lam t hp, hpMin.le.trans hpMem.1, hpMem.2,
    hcMem.1, hcMem.2⟩, ?_⟩
  have hmin := isMinOn_iff.mp
    (isMinOn_vivtHamiltonian_joint A B heta hm eng.pMax x lam lamM t hp hcMin hcc)
  rw [isMinOn_iff]
  rintro ⟨alphaHat, P, c⟩ ⟨halpha, hP1, hP2, hc1, hc2⟩
  exact hmin (alphaHat, P, c) ⟨halpha, ⟨hpMin.ge.trans hP1, hP2⟩, ⟨hc1, hc2⟩⟩

/-- Optimal VIVT thrust magnitude $T^* = 2\eta P^*(S) / c^*$ at optimal power $P^*(S)$ and optimal
exhaust velocity $c^*$. -/
@[expose] def vivtOptimalThrust (eta pMax S cStar : ℝ) : ℝ :=
  vivtThrust eta (vivtOptimalPower pMax S) cStar

/-- Definitional unfolding of `vivtOptimalThrust`. -/
theorem vivtOptimalThrust_def (eta pMax S cStar : ℝ) :
    vivtOptimalThrust eta pMax S cStar = vivtThrust eta (vivtOptimalPower pMax S) cStar := rfl

/-- Evaluation formula for `vivtOptimalThrust`. -/
@[simp, grind =]
theorem vivtOptimalThrust_apply (eta pMax S cStar : ℝ) :
    vivtOptimalThrust eta pMax S cStar = vivtThrust eta (vivtOptimalPower pMax S) cStar := rfl

/-- When $S > 0$, optimal VIVT thrust lies in the full-power thrust range
$[2\eta P_{\max} / c_{\max},\, 2\eta P_{\max} / c_{\min}]$. -/
theorem vivtOptimalThrust_mem_Icc {eta pMax S cMin cMax cStar : ℝ}
    (heta : 0 ≤ eta) (hpMax : 0 ≤ pMax) (hcMin : 0 < cMin)
    (hcStar : cStar ∈ Set.Icc cMin cMax) (hS : 0 < S) :
    vivtOptimalThrust eta pMax S cStar ∈
      Set.Icc (vivtThrust eta pMax cMax) (vivtThrust eta pMax cMin) := by
  rw [vivtOptimalThrust_apply, vivtOptimalPower_of_pos pMax hS]
  have hcStar_pos : 0 < cStar := lt_of_lt_of_le hcMin hcStar.1
  simp only [vivtThrust_def, Set.mem_Icc]
  exact ⟨div_le_div_of_nonneg_left (by positivity) hcStar_pos hcStar.2,
    div_le_div_of_nonneg_left (by positivity) hcMin hcStar.1⟩

/-- Strict sub-maximality of optimal VIVT thrust when $S > 0$ and $c^* > c_{\min}$: whenever
$\eta > 0$, $P_{\max} > 0$, $0 < c_{\min} < c^*$, and $S > 0$, optimal thrust is strictly less
than $T_{\max} = 2\eta P_{\max} / c_{\min}$. -/
theorem vivtOptimalThrust_lt_max {eta pMax S cMin cStar : ℝ}
    (heta : 0 < eta) (hpMax : 0 < pMax) (hcMin : 0 < cMin)
    (hc_lt : cMin < cStar) (hS : 0 < S) :
    vivtOptimalThrust eta pMax S cStar < vivtThrust eta pMax cMin := by
  rw [vivtOptimalThrust_apply, vivtOptimalPower_of_pos pMax hS, vivtThrust_def, vivtThrust_def]
  exact div_lt_div_of_pos_left (by positivity) hcMin hc_lt

/-- Explicit counterexample to the $T^*(S) = T_{\max}$ ($S > 0$) branch of the VIVT power-and-thrust
switching display for VIVT
engines: on a concrete `VivtThruster` ($\eta = 0.65$, $P_{\max} = 9600$,
$I_{\mathrm{sp}} \in [3000, 6000]\ \mathrm{s}$) at $1\ \mathrm{AU}$ heliocentric state
($m = 4000\ \mathrm{kg}$) in the intermediate $c_{\mathrm{op}}$ regime, we have $0 < S(c^*)$ and
admissible optimal controls $(\hat{\bm{\alpha}}^*, P_{\max}, c^*)$ minimizing $H$, yet
$T^*(S(c^*), c^*) < T_{\max} = 2\eta P_{\max} / c_{\min}$ (and likewise at $c = c_{\max}$,
$2\eta P_{\max} / c_{\max} < T_{\max}$). -/
theorem errata_vivt_thrust_branch_counterexample :
    ∃ (eng : VivtThruster) (mu : ℝ) (x lam : Fin 6 → ℝ) (m lamM : ℝ),
      0 < eng.eta ∧ eng.pMin = 0 ∧ 0 < eng.pMax ∧ 0 < eng.cMin ∧ eng.cMin < eng.cMax ∧
      lamM < 0 ∧
      let B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ := fun y _ ↦ meeControlMat mu y
      let cOp := vivtUnconstrainedCOp B x m lam lamM 0
      let cStar := vivtOptimalC eng.cMin eng.cMax cOp
      let S := powerSwitchingFun B x m lam lamM cStar 0
      cOp ∈ Set.Ioo eng.cMin eng.cMax ∧ cStar = cOp ∧ 0 < S ∧
      IsAdmissibleVivtControl eng (optimalPrimerVector B x lam 0)
        (vivtOptimalPower eng.pMax S) cStar ∧
      vivtOptimalThrust eng.eta eng.pMax S cStar <
        vivtThrust eng.eta eng.pMax eng.cMin ∧
      vivtThrust eng.eta eng.pMax eng.cMax <
        vivtThrust eng.eta eng.pMax eng.cMin := by
  let g0 : ℝ := 980665 / 100000
  let eng : VivtThruster := ⟨65 / 100, 0, 9600, 3000 * g0, 6000 * g0, g0⟩
  let mu : ℝ := 132712440018
  let x : Fin 6 → ℝ := ![149597870, 0, 0, 0, 0, 0]
  let m : ℝ := 4000
  let m1 : ℝ := Real.sqrt (149597870 / mu)
  let lam : Fin 6 → ℝ := ![0, 0, -1, 0, 0, 0]
  let lamM : ℝ := -(4500 * g0 * m1) / (2 * m)
  let B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ := fun y _ ↦ meeControlMat mu y
  have hm1_pos : 0 < m1 := Real.sqrt_pos.mpr (by norm_num [m1, mu])
  have hp_eq : primerVector B x lam 0 = !₂[m1, 0, 0] := by
    rw [primerVector_def]; ext i
    fin_cases i <;>
      simp [B, meeControlMat_circularEquatorial, x, lam, m1, Matrix.mulVec, dotProduct,
        Fin.sum_univ_six, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 149597870)]
  have hp_norm : ‖primerVector B x lam 0‖ = m1 := by
    rw [hp_eq]
    have hsq : ‖(!₂[m1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = m1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
    nlinarith [norm_nonneg (!₂[m1, 0, 0] : EuclideanSpace ℝ (Fin 3))]
  have hp_ne : primerVector B x lam 0 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hp_norm; linarith
  have hcOp_eq : vivtUnconstrainedCOp B x m lam lamM 0 = 4500 * g0 := by
    rw [vivtUnconstrainedCOp_apply, hp_norm]; dsimp only [lamM]; field_simp [hm1_pos.ne']; ring
  have hcStar_eq :
      vivtOptimalC eng.cMin eng.cMax (vivtUnconstrainedCOp B x m lam lamM 0) = 4500 * g0 := by
    rw [hcOp_eq, vivtOptimalC_apply,
      min_eq_left (by norm_num [eng, g0] : (4500 * g0 : ℝ) ≤ eng.cMax),
      max_eq_right (by norm_num [eng, g0] : eng.cMin ≤ (4500 * g0 : ℝ))]
  have hS_pos : 0 < powerSwitchingFun B x m lam lamM (4500 * g0) 0 := by
    rw [powerSwitchingFun_apply, hp_norm]
    have hcalc : m1 / m + lamM / (4500 * g0) = m1 / (2 * m) := by
      dsimp only [lamM]; field_simp [g0]; ring
    rw [hcalc]; positivity
  refine ⟨eng, mu, x, lam, m, lamM, by norm_num [eng], rfl, by norm_num [eng],
    by norm_num [eng, g0], by norm_num [eng, g0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [lamM]; rw [neg_div]; exact neg_lt_zero.mpr (by positivity)
  · rw [hcOp_eq]; exact ⟨by norm_num [eng, g0], by norm_num [eng, g0]⟩
  · exact hcStar_eq.trans hcOp_eq.symm
  · rwa [hcStar_eq]
  · rw [hcStar_eq, isAdmissibleVivtControl_iff]
    refine ⟨norm_optimalPrimerVector B x lam 0 hp_ne,
      by rw [vivtOptimalPower_of_pos eng.pMax hS_pos]; norm_num [eng],
      by rw [vivtOptimalPower_of_pos eng.pMax hS_pos],
      by norm_num [eng, g0], by norm_num [eng, g0]⟩
  · rw [hcStar_eq]
    exact vivtOptimalThrust_lt_max (by norm_num [eng]) (by norm_num [eng])
      (by norm_num [eng, g0]) (by norm_num [eng, g0]) hS_pos
  · simp only [vivtThrust_def]
    exact div_lt_div_of_pos_left (by norm_num [eng]) (by norm_num [eng, g0]) (by norm_num [eng, g0])

/-- Explicit counterexample to the $T = 2\eta / c$ typo (missing power factor $P$) in the
Section 3.1 prose immediately following the two-form Hamiltonian display
(`ProblemFormulation.tex`): for a concrete `VivtThruster` ($\eta = 0.65$, $P = P_{\max} = 9600\
\mathrm{W}$, $c = 4500 g_0$) at a $1\ \mathrm{AU}$ state ($m = 4000\ \mathrm{kg}$,
$\mathbf{p} \neq \mathbf{0}$, $S(c) > 0$), $2\eta / c$ disagrees with `vivtThrust eng.eta P c`
and falsifies the thrust-form Hamiltonian identity
$H(\hat{\bm{\alpha}}^*, P, c) = H_0 - S \cdot T$, whereas `vivtThrust eng.eta P c` satisfies it. -/
theorem errata_vivt_thrust_missing_P_counterexample :
    ∃ (A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ))
      (B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ)
      (eng : VivtThruster) (x lam : Fin 6 → ℝ) (m lamM P c : ℝ),
      0 < eng.eta ∧ IsAdmissibleVivtControl eng (optimalPrimerVector B x lam 0) P c ∧
      0 < m ∧ 0 < c ∧ 0 < powerSwitchingFun B x m lam lamM c 0 ∧
      2 * eng.eta / c ≠ vivtThrust eng.eta P c ∧
      vivtHamiltonian A B eng.eta x m lam lamM (optimalPrimerVector B x lam 0) P c 0 ≠
        vivtUnforcedHamiltonian A x lam 0 -
          powerSwitchingFun B x m lam lamM c 0 * (2 * eng.eta / c) ∧
      vivtHamiltonian A B eng.eta x m lam lamM (optimalPrimerVector B x lam 0) P c 0 =
        vivtUnforcedHamiltonian A x lam 0 -
          powerSwitchingFun B x m lam lamM c 0 * vivtThrust eng.eta P c := by
  let g0 : ℝ := 980665 / 100000
  let eng : VivtThruster := ⟨65 / 100, 0, 9600, 3000 * g0, 6000 * g0, g0⟩
  let mu : ℝ := 132712440018
  let A : (Fin 6 → ℝ) → ℝ → (Fin 6 → ℝ) := fun y _ ↦ meeDrift mu y
  let B : (Fin 6 → ℝ) → ℝ → Matrix (Fin 6) (Fin 3) ℝ := fun y _ ↦ meeControlMat mu y
  let x : Fin 6 → ℝ := ![149597870, 0, 0, 0, 0, 0]
  let lam : Fin 6 → ℝ := ![0, 0, -1, 0, 0, 0]
  let m : ℝ := 4000
  let m1 : ℝ := Real.sqrt (149597870 / mu)
  let lamM : ℝ := -(4500 * g0 * m1) / (2 * m)
  let P : ℝ := 9600
  let c : ℝ := 4500 * g0
  have hm1_pos : 0 < m1 := Real.sqrt_pos.mpr (by norm_num [m1, mu])
  have hp_eq : primerVector B x lam 0 = !₂[m1, 0, 0] := by
    rw [primerVector_def]; ext i
    fin_cases i <;>
      simp [B, meeControlMat_circularEquatorial, x, lam, m1, Matrix.mulVec, dotProduct,
        Fin.sum_univ_six, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 149597870)]
  have hp_norm : ‖primerVector B x lam 0‖ = m1 := by
    rw [hp_eq]
    have hsq : ‖(!₂[m1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = m1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
    nlinarith [norm_nonneg (!₂[m1, 0, 0] : EuclideanSpace ℝ (Fin 3))]
  have hp_ne : primerVector B x lam 0 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hp_norm; linarith
  have hS_pos : 0 < powerSwitchingFun B x m lam lamM c 0 := by
    rw [powerSwitchingFun_apply, hp_norm]
    have hcalc : m1 / m + lamM / c = m1 / (2 * m) := by
      dsimp only [lamM, c]; field_simp [g0]; ring
    rw [hcalc]; positivity
  have ht_ne : 2 * eng.eta / c ≠ vivtThrust eng.eta P c := by
    rw [vivtThrust_def]
    have hlt : 2 * eng.eta / c < 2 * eng.eta * P / c :=
      div_lt_div_of_pos_right (by norm_num [eng, P]) (by norm_num [c, g0])
    exact hlt.ne
  have hham :
      vivtHamiltonian A B eng.eta x m lam lamM (optimalPrimerVector B x lam 0) P c 0 =
        vivtUnforcedHamiltonian A x lam 0 -
          powerSwitchingFun B x m lam lamM c 0 * vivtThrust eng.eta P c :=
    vivtHamiltonian_at_optimalPrimerVector_eq_thrust A B eng.eta x (by norm_num [m]) lam lamM P
      (by norm_num [c, g0]) 0
  have hham_ne :
      vivtHamiltonian A B eng.eta x m lam lamM (optimalPrimerVector B x lam 0) P c 0 ≠
        vivtUnforcedHamiltonian A x lam 0 -
          powerSwitchingFun B x m lam lamM c 0 * (2 * eng.eta / c) := by
    rw [hham]; intro heq
    have hmul : powerSwitchingFun B x m lam lamM c 0 * vivtThrust eng.eta P c =
        powerSwitchingFun B x m lam lamM c 0 * (2 * eng.eta / c) := by linarith
    exact ht_ne.symm (mul_left_cancel₀ hS_pos.ne' hmul)
  refine ⟨A, B, eng, x, lam, m, lamM, P, c, by norm_num [eng], ?_, by norm_num [m],
    by norm_num [c, g0], hS_pos, ht_ne, hham_ne, hham⟩
  rw [isAdmissibleVivtControl_iff]
  exact ⟨norm_optimalPrimerVector B x lam 0 hp_ne,
    by norm_num [eng, P], by norm_num [eng, P], by norm_num [eng, c, g0], by norm_num [eng, c, g0]⟩

end Papers.arxiv_1910_09109
