module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Westenbroek, David Fridovich-Keil,
   Eric Mazumdar, Shreyas Arora, Valmik Prabhu, S. Shankar Sastry, Claire J. Tomlin, "Feedback
   Linearization for Unknown Systems via Reinforcement Learning", arXiv:1910.13272,
   https://arxiv.org/abs/1910.13272. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import PaperLib.Optimization.Control.ZeroOrderHold
public import Papers.arxiv_1910_13272.Mimo
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1910_13272.ContinuousOpt

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discrete-Time Approximations and Reinforcement Learning

Formalization of Section 3.2 of:
Tyler Westenbroek, David Fridovich-Keil, Eric Mazumdar, Shreyas Arora, Valmik Prabhu,
S. Shankar Sastry, and Claire J. Tomlin,
*Feedback Linearization for Unknown Systems via Reinforcement Learning*, `arXiv:1910.13272`.

## Main declarations

* **Sampling grid and ZOH plant difference equation**:
  `Papers.arxiv_1910_13272.sampleTime`, `sampleTime_def`, `sampleTime_zero`, `sampleTime_succ`,
  `sampleTime_sub_self`, `sampleTime_le_succ`, `zohPlantStepIntegral`,
  `zohPlantStepIntegral_def`, `eq_add_zohPlantStepIntegral_of_hasDerivAt`,
  `eq_add_zohPlantStepIntegral_sampleTime`, `discretePlantRollout`, `discretePlantRollout_def`,
  `discretePlantRollout_zero`, `discretePlantRollout_succ`,
  `eq_discretePlantRollout_of_zohPlantStepIntegral`.
* **Sampled-data MIMO Brunovsky reference model and exact ZOH cancellation**:
  `zohRefA`, `zohRefA_def`, `zohRefA_zero`, `zohRefA_add`, `zohRefB`, `zohRefB_def`, `zohRefB_zero`,
  `zohRefB_eq_integral`, `zohRefStep`, `zohRefStep_def`, `zohRefStep_zero`, `zohOutputResidual`,
  `zohOutputResidual_def`, `zohOutputResidual_zohRefStep`, `discretePointwiseLoss`,
  `discretePointwiseLoss_def`, `discretePointwiseLoss_nonneg`, `discretePointwiseLoss_eq_zero_iff`,
  `mimoNormalOutputCoord_eq_zohRefStep_of_linearized`, `zohOutputResidual_eq_zohRefB_of_linearized`,
  `discretePointwiseLoss_eq_zero_of_linearized`, `discretePointwiseLoss_eq_zero_of_residual_eq`.
* **Gaussian exploration and discrete-time RL objective**:
  `gaussianExplorationMeasure`, `gaussianExplorationMeasure_def`,
  `isProbabilityMeasure_gaussianExplorationMeasure`, `gaussianExplorationMeasure_zero_var`,
  `episodeMeasure`, `episodeMeasure_def`, `isProbabilityMeasure_episodeMeasure`,
  `noisyLearnedControl`, `noisyLearnedControl_def`, `noisyLearnedControl_zero_noise`,
  `closedLoopDiscreteRollout`, `closedLoopDiscreteRollout_def`, `closedLoopDiscreteRollout_zero`,
  `closedLoopDiscreteRollout_succ`, `closedLoopDiscreteRollout_eq_discretePlantRollout_realized`,
  `discreteEpisodeReturn`, `discreteEpisodeReturn_def`, `discreteEpisodeReturn_nonneg`,
  `discreteRLObjective`, `discreteRLObjective_def`, `discreteRLObjective_nonneg`,
  `integrable_discreteEpisodeReturn_of_zero_noise`, `discreteRLObjective_eq_zero_of_exact_zoh`,
  `isMinOn_discreteRLObjective_of_exact_zoh`.
* **Concrete ZOH MIMO witness**:
  `mimoBrunovskyA_witness_sq`, `zohRefA_witness`, `zohRefB_witness`, `zohRefB_witness_one_entries`,
  `witnessZOH_plantIntegral`, `witnessZOH_exact_trajectory`, `witnessZOH_discreteRL_minimizer`.

## Source correspondence

* `main.tex` (Section 3.2, ):
  - Sampling grid and plant difference equation: `sampleTime`, `zohPlantStepIntegral`,
    `eq_add_zohPlantStepIntegral_of_hasDerivAt`, `discretePlantRollout`.
  - Sampled-data Brunovsky reference model (`\eqref{eq:dt_io}`) and pointwise loss
    $\bar{\ell}(x_k, u_k, v_k)$: `zohRefA`, `zohRefB`, `zohRefB_eq_integral`, `zohRefStep`,
    `zohOutputResidual`, `discretePointwiseLoss`, `zohOutputResidual_eq_zohRefB_of_linearized`,
    `discretePointwiseLoss_eq_zero_of_linearized`.
  - Gaussian exploration and finite-horizon discrete-time RL problem:
    `gaussianExplorationMeasure`, `episodeMeasure`, `noisyLearnedControl`,
    `closedLoopDiscreteRollout`, `discreteEpisodeReturn`, `discreteRLObjective`,
    `discreteRLObjective_nonneg`, `discreteRLObjective_eq_zero_of_exact_zoh`,
    `isMinOn_discreteRLObjective_of_exact_zoh`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ContDiff Matrix Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_1910_13272

/-! ### 1. Sampling Grid and Continuous-Time ZOH Plant Difference Equation -/

section SamplingAndPlant

/-- Uniform sampling time $t_k = k \Delta t$ for step size `dt : ℝ` and step index `k : ℕ`. -/
def sampleTime (dt : ℝ) (k : ℕ) : ℝ := (k : ℝ) * dt

/-- Definitional unfolding of `sampleTime`. -/
theorem sampleTime_def (dt : ℝ) (k : ℕ) : sampleTime dt k = (k : ℝ) * dt := rfl

/-- At `k = 0`, `sampleTime dt 0 = 0`. -/
@[simp, grind =]
theorem sampleTime_zero (dt : ℝ) : sampleTime dt 0 = 0 := by simp [sampleTime]

/-- Step-advance identity `sampleTime dt (k + 1) = sampleTime dt k + dt`. -/
@[simp, grind =]
theorem sampleTime_succ (dt : ℝ) (k : ℕ) :
    sampleTime dt (k + 1) = sampleTime dt k + dt := by
  simp [sampleTime, add_mul]

/-- Adjacent sampling step difference `sampleTime dt (k + 1) - sampleTime dt k = dt`. -/
theorem sampleTime_sub_self (dt : ℝ) (k : ℕ) :
    sampleTime dt (k + 1) - sampleTime dt k = dt := by
  simp

/-- Monotonicity of a single sampling step for nonnegative `dt`. -/
theorem sampleTime_le_succ {dt : ℝ} (hdt : 0 ≤ dt) (k : ℕ) :
    sampleTime dt k ≤ sampleTime dt (k + 1) := by
  rw [sampleTime_succ]
  exact le_add_of_nonneg_right hdt

/-- Continuous-time zero-order hold plant state increment
$\int_{t_0}^{t_1} \bigl(f_p(x(\tau)) + \sum_{i=0}^{q-1} u_i g_{p,i}(x(\tau))\bigr)\,d\tau$
under constant control `u : Fin q → ℝ`. -/
noncomputable def zohPlantStepIntegral {n q : ℕ}
    (f_p : (Fin n → ℝ) → (Fin n → ℝ)) (g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ))
    (x : ℝ → Fin n → ℝ) (t₀ t₁ : ℝ) (u : Fin q → ℝ) : Fin n → ℝ :=
  ∫ τ in t₀..t₁, (f_p (x τ) + ∑ i : Fin q, u i • g_p i (x τ))

/-- Definitional unfolding of `zohPlantStepIntegral`. -/
theorem zohPlantStepIntegral_def {n q : ℕ}
    (f_p : (Fin n → ℝ) → (Fin n → ℝ)) (g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ))
    (x : ℝ → Fin n → ℝ) (t₀ t₁ : ℝ) (u : Fin q → ℝ) :
    zohPlantStepIntegral f_p g_p x t₀ t₁ u =
      ∫ τ in t₀..t₁, (f_p (x τ) + ∑ i : Fin q, u i • g_p i (x τ)) := rfl

/-- Fundamental-theorem-of-calculus step equation for a ZOH plant trajectory:
`x t₁ = x t₀ + zohPlantStepIntegral f_p g_p x t₀ t₁ u` on `[t₀, t₁]`. -/
theorem eq_add_zohPlantStepIntegral_of_hasDerivAt {n q : ℕ}
    {f_p : (Fin n → ℝ) → (Fin n → ℝ)} {g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {x : ℝ → Fin n → ℝ} {t₀ t₁ : ℝ} {u : Fin q → ℝ}
    (ht : t₀ ≤ t₁) (hx_cont : ContinuousOn x (Set.Icc t₀ t₁))
    (hx_deriv : ∀ τ ∈ Set.Ioo t₀ t₁,
      HasDerivAt x (f_p (x τ) + ∑ i : Fin q, u i • g_p i (x τ)) τ)
    (hint : IntervalIntegrable
      (fun τ ↦ f_p (x τ) + ∑ i : Fin q, u i • g_p i (x τ)) volume t₀ t₁) :
    x t₁ = x t₀ + zohPlantStepIntegral f_p g_p x t₀ t₁ u := by
  rw [zohPlantStepIntegral_def,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hx_cont hx_deriv hint,
    add_sub_cancel]

/-- Sample-grid specialization of `eq_add_zohPlantStepIntegral_of_hasDerivAt` on
`[sampleTime dt k, sampleTime dt (k + 1)]` for `0 ≤ dt`. -/
theorem eq_add_zohPlantStepIntegral_sampleTime {n q : ℕ}
    {f_p : (Fin n → ℝ) → (Fin n → ℝ)} {g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {x : ℝ → Fin n → ℝ} {dt : ℝ} {u : ℕ → Fin q → ℝ} {k : ℕ}
    (hdt : 0 ≤ dt)
    (hx_cont : ContinuousOn x (Set.Icc (sampleTime dt k) (sampleTime dt (k + 1))))
    (hx_deriv : ∀ τ ∈ Set.Ioo (sampleTime dt k) (sampleTime dt (k + 1)),
      HasDerivAt x (f_p (x τ) + ∑ i : Fin q, u k i • g_p i (x τ)) τ)
    (hint : IntervalIntegrable
      (fun τ ↦ f_p (x τ) + ∑ i : Fin q, u k i • g_p i (x τ))
      volume (sampleTime dt k) (sampleTime dt (k + 1))) :
    x (sampleTime dt (k + 1)) =
      x (sampleTime dt k) +
        zohPlantStepIntegral f_p g_p x (sampleTime dt k) (sampleTime dt (k + 1)) (u k) :=
  eq_add_zohPlantStepIntegral_of_hasDerivAt (sampleTime_le_succ hdt k) hx_cont hx_deriv hint

/-- Discrete-time open-loop plant state rollout $x_{k+1} = x_k + F(x_k, u_k)$ starting at `x₀`,
defined via `Dynamics.stateRollout`. -/
def discretePlantRollout {n q : ℕ}
    (F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin q → ℝ) : ℕ → Fin n → ℝ :=
  Dynamics.stateRollout (fun _ x uk ↦ x + F x uk) x₀ u

/-- Definitional unfolding of `discretePlantRollout`. -/
theorem discretePlantRollout_def {n q : ℕ}
    (F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin q → ℝ) :
    discretePlantRollout F x₀ u =
      Dynamics.stateRollout (fun _ x uk ↦ x + F x uk) x₀ u := rfl

/-- At step `0`, `discretePlantRollout F x₀ u 0` equals the initial state `x₀`. -/
@[simp, grind =]
theorem discretePlantRollout_zero {n q : ℕ}
    (F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin q → ℝ) :
    discretePlantRollout F x₀ u 0 = x₀ := by
  rw [discretePlantRollout_def, Dynamics.stateRollout_zero]

/-- One-step difference equation for `discretePlantRollout`:
`discretePlantRollout F x₀ u (k + 1) = x_k + F x_k (u k)`. -/
@[simp, grind =]
theorem discretePlantRollout_succ {n q : ℕ}
    (F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin q → ℝ) (k : ℕ) :
    discretePlantRollout F x₀ u (k + 1) =
      discretePlantRollout F x₀ u k + F (discretePlantRollout F x₀ u k) (u k) := by
  rw [discretePlantRollout_def, Dynamics.stateRollout_succ]

/-- Multi-step equivalence between a sampled continuous-time ZOH trajectory and
`discretePlantRollout F (x 0) u` whenever `F (x (sampleTime dt k)) (u k)` equals the ZOH plant
step integral on `[sampleTime dt k, sampleTime dt (k + 1)]` for all `k < T`. -/
theorem eq_discretePlantRollout_of_zohPlantStepIntegral {n q : ℕ}
    {f_p : (Fin n → ℝ) → (Fin n → ℝ)} {g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin n → ℝ)}
    {x : ℝ → Fin n → ℝ} {dt : ℝ} {u : ℕ → Fin q → ℝ} {T : ℕ}
    (hdt : 0 ≤ dt)
    (hx_cont : ∀ k < T,
      ContinuousOn x (Set.Icc (sampleTime dt k) (sampleTime dt (k + 1))))
    (hx_deriv : ∀ k < T, ∀ τ ∈ Set.Ioo (sampleTime dt k) (sampleTime dt (k + 1)),
      HasDerivAt x (f_p (x τ) + ∑ i : Fin q, u k i • g_p i (x τ)) τ)
    (hint : ∀ k < T, IntervalIntegrable
      (fun τ ↦ f_p (x τ) + ∑ i : Fin q, u k i • g_p i (x τ))
      volume (sampleTime dt k) (sampleTime dt (k + 1)))
    (hF : ∀ k < T, F (x (sampleTime dt k)) (u k) =
      zohPlantStepIntegral f_p g_p x (sampleTime dt k) (sampleTime dt (k + 1)) (u k)) :
    ∀ k ≤ T, x (sampleTime dt k) = discretePlantRollout F (x 0) u k := by
  have hstep : ∀ k < T,
      x (sampleTime dt (k + 1)) = x (sampleTime dt k) + F (x (sampleTime dt k)) (u k) := by
    intro k hk
    rw [hF k hk]
    exact eq_add_zohPlantStepIntegral_sampleTime hdt (hx_cont k hk) (hx_deriv k hk) (hint k hk)
  have hx0 : x (sampleTime dt 0) = x 0 := by rw [sampleTime_zero]
  intro k hk
  exact Dynamics.eq_stateRollout_of_lt (f := fun _ x uk ↦ x + F x uk)
    (x := fun m ↦ x (sampleTime dt m)) hx0 hstep hk

end SamplingAndPlant

/-! ### 2. Sampled-Data MIMO Brunovsky Reference Model and Exact ZOH Cancellation -/

section SampledReference

/-- Sampled-data MIMO Brunovsky state-transition matrix $\bar{A} = e^{A \Delta t}$. -/
noncomputable def zohRefA {q : ℕ} (γ : Fin q → ℕ) (dt : ℝ) :
    Matrix (Σ j : Fin q, Fin (γ j)) (Σ j : Fin q, Fin (γ j)) ℝ :=
  Dynamics.zohStateMat (mimoBrunovskyA γ) dt

/-- Definitional unfolding of `zohRefA`. -/
theorem zohRefA_def {q : ℕ} (γ : Fin q → ℕ) (dt : ℝ) :
    zohRefA γ dt = Dynamics.zohStateMat (mimoBrunovskyA γ) dt := rfl

/-- At `dt = 0`, `zohRefA γ 0` equals the identity matrix. -/
@[simp, grind =]
theorem zohRefA_zero {q : ℕ} (γ : Fin q → ℕ) : zohRefA γ 0 = 1 :=
  Dynamics.zohStateMat_zero (mimoBrunovskyA γ)

/-- Semigroup property `zohRefA γ (s + t) = zohRefA γ s * zohRefA γ t`. -/
theorem zohRefA_add {q : ℕ} (γ : Fin q → ℕ) (s t : ℝ) :
    zohRefA γ (s + t) = zohRefA γ s * zohRefA γ t :=
  Dynamics.zohStateMat_add (mimoBrunovskyA γ) s t

/-- Sampled-data MIMO Brunovsky input matrix $\bar{B} = \int_0^{\Delta t} e^{t A} B\,dt$. -/
noncomputable def zohRefB {q : ℕ} (γ : Fin q → ℕ) (dt : ℝ) :
    Matrix (Σ j : Fin q, Fin (γ j)) (Fin q) ℝ :=
  Dynamics.zohInputMat (mimoBrunovskyA γ) (mimoBrunovskyB γ) dt

/-- Definitional unfolding of `zohRefB`. -/
theorem zohRefB_def {q : ℕ} (γ : Fin q → ℕ) (dt : ℝ) :
    zohRefB γ dt =
      Dynamics.zohInputMat (mimoBrunovskyA γ) (mimoBrunovskyB γ) dt := rfl

/-- At `dt = 0`, `zohRefB γ 0` vanishes. -/
@[simp, grind =]
theorem zohRefB_zero {q : ℕ} (γ : Fin q → ℕ) : zohRefB γ 0 = 0 :=
  Dynamics.zohInputMat_zero (mimoBrunovskyA γ) (mimoBrunovskyB γ)

/-- Single-integral formula $\bar{B} = \bigl(\int_0^{\Delta t} e^{\tau A}\,d\tau\bigr) B$ for
`zohRefB`. -/
theorem zohRefB_eq_integral {q : ℕ} (γ : Fin q → ℕ) (dt : ℝ) :
    zohRefB γ dt =
      (∫ τ in (0 : ℝ)..dt, NormedSpace.exp (τ • mimoBrunovskyA γ)) *
        mimoBrunovskyB γ :=
  Dynamics.zohInputMat_eq_integral_exp_mul (mimoBrunovskyA γ)
    (mimoBrunovskyB γ) dt

/-- Ideal sampled-data Brunovsky reference transition $\bar{A}\xi + \bar{B}v$. -/
noncomputable def zohRefStep {q : ℕ} (γ : Fin q → ℕ) (dt : ℝ)
    (ξ : (Σ j : Fin q, Fin (γ j)) → ℝ) (v : Fin q → ℝ) :
    (Σ j : Fin q, Fin (γ j)) → ℝ :=
  zohRefA γ dt *ᵥ ξ + zohRefB γ dt *ᵥ v

/-- Definitional unfolding of `zohRefStep`. -/
theorem zohRefStep_def {q : ℕ} (γ : Fin q → ℕ) (dt : ℝ)
    (ξ : (Σ j : Fin q, Fin (γ j)) → ℝ) (v : Fin q → ℝ) :
    zohRefStep γ dt ξ v = zohRefA γ dt *ᵥ ξ + zohRefB γ dt *ᵥ v := rfl

/-- At `dt = 0`, `zohRefStep γ 0 ξ v = ξ`. -/
@[simp, grind =]
theorem zohRefStep_zero {q : ℕ} (γ : Fin q → ℕ)
    (ξ : (Σ j : Fin q, Fin (γ j)) → ℝ) (v : Fin q → ℝ) :
    zohRefStep γ 0 ξ v = ξ := by
  simp [zohRefStep_def]

/-- Sampled-data output-coordinate increment $\xi_1 - \bar{A}\xi_0$, capturing $H(x_k, u_k)$
from the discrete-time input-output relation. -/
noncomputable def zohOutputResidual {q : ℕ} (γ : Fin q → ℕ) (dt : ℝ)
    (ξ₀ ξ₁ : (Σ j : Fin q, Fin (γ j)) → ℝ) : (Σ j : Fin q, Fin (γ j)) → ℝ :=
  ξ₁ - zohRefA γ dt *ᵥ ξ₀

/-- Definitional unfolding of `zohOutputResidual`. -/
theorem zohOutputResidual_def {q : ℕ} (γ : Fin q → ℕ) (dt : ℝ)
    (ξ₀ ξ₁ : (Σ j : Fin q, Fin (γ j)) → ℝ) :
    zohOutputResidual γ dt ξ₀ ξ₁ = ξ₁ - zohRefA γ dt *ᵥ ξ₀ := rfl

/-- Applying `zohOutputResidual` to an ideal reference transition `zohRefStep γ dt ξ₀ v` recovers
`zohRefB γ dt *ᵥ v`. -/
@[simp, grind =]
theorem zohOutputResidual_zohRefStep {q : ℕ} (γ : Fin q → ℕ) (dt : ℝ)
    (ξ₀ : (Σ j : Fin q, Fin (γ j)) → ℝ) (v : Fin q → ℝ) :
    zohOutputResidual γ dt ξ₀ (zohRefStep γ dt ξ₀ v) = zohRefB γ dt *ᵥ v := by
  simp [zohOutputResidual_def, zohRefStep_def]

/-- Discrete-time pointwise squared $\ell_2$ loss
$\bar{\ell}(x_k, u_k, v_k) = \|\bar{B} v_k - H(x_k, u_k)\|_2^2$. -/
noncomputable def discretePointwiseLoss {n q : ℕ} (γ : Fin q → ℕ) (dt : ℝ)
    (H : (Fin n → ℝ) → (Fin q → ℝ) → ((Σ j : Fin q, Fin (γ j)) → ℝ))
    (x_k : Fin n → ℝ) (u_k v_k : Fin q → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (zohRefB γ dt *ᵥ v_k - H x_k u_k)‖ ^ 2

/-- Definitional unfolding of `discretePointwiseLoss`. -/
theorem discretePointwiseLoss_def {n q : ℕ} (γ : Fin q → ℕ) (dt : ℝ)
    (H : (Fin n → ℝ) → (Fin q → ℝ) → ((Σ j : Fin q, Fin (γ j)) → ℝ))
    (x_k : Fin n → ℝ) (u_k v_k : Fin q → ℝ) :
    discretePointwiseLoss γ dt H x_k u_k v_k =
      ‖WithLp.toLp 2 (zohRefB γ dt *ᵥ v_k - H x_k u_k)‖ ^ 2 := rfl

/-- Nonnegativity of `discretePointwiseLoss`. -/
theorem discretePointwiseLoss_nonneg {n q : ℕ} (γ : Fin q → ℕ) (dt : ℝ)
    (H : (Fin n → ℝ) → (Fin q → ℝ) → ((Σ j : Fin q, Fin (γ j)) → ℝ))
    (x_k : Fin n → ℝ) (u_k v_k : Fin q → ℝ) :
    0 ≤ discretePointwiseLoss γ dt H x_k u_k v_k :=
  sq_nonneg _

/-- Characterization of zero `discretePointwiseLoss`: the loss vanishes if and only if
`H x_k u_k = zohRefB γ dt *ᵥ v_k`. -/
theorem discretePointwiseLoss_eq_zero_iff {n q : ℕ} (γ : Fin q → ℕ) (dt : ℝ)
    (H : (Fin n → ℝ) → (Fin q → ℝ) → ((Σ j : Fin q, Fin (γ j)) → ℝ))
    (x_k : Fin n → ℝ) (u_k v_k : Fin q → ℝ) :
    discretePointwiseLoss γ dt H x_k u_k v_k = 0 ↔ H x_k u_k = zohRefB γ dt *ᵥ v_k := by
  rw [discretePointwiseLoss_def, sq_eq_zero_iff, norm_eq_zero]
  constructor
  · intro h
    have h0 : zohRefB γ dt *ᵥ v_k - H x_k u_k = 0 := congrArg WithLp.ofLp h
    exact (sub_eq_zero.mp h0).symm
  · intro h
    rw [h, sub_self]
    rfl

private lemma contDiff_iteratedLieDeriv_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {φ : E → ℝ} (hf : ContDiff ℝ ⊤ f) (hφ : ContDiff ℝ ⊤ φ) (k : ℕ) :
    ContDiff ℝ ⊤ (Dynamics.iteratedLieDeriv f k φ) := by
  rw [← contDiffOn_univ] at hf hφ ⊢
  exact Dynamics.contDiffOn_iteratedLieDeriv isOpen_univ hf hφ k (fun _ ↦ le_top) le_top

private lemma continuous_mimoNormalOutputCoord {n q : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → Fin q → ℝ} {γ : Fin q → ℕ}
    (hf : ContDiff ℝ ⊤ f) (hh : ContDiff ℝ ⊤ h) :
    Continuous (fun x ↦ mimoNormalOutputCoord f h γ x) := by
  refine continuous_pi fun ⟨j, i⟩ ↦ ?_
  have hj : ContDiff ℝ ⊤ (fun y ↦ h y j) := (contDiff_apply ℝ (fun _ : Fin q ↦ ℝ) j).comp hh
  simpa only [mimoNormalOutputCoord_apply, Dynamics.normalOutputCoord_def] using
    (contDiff_iteratedLieDeriv_top hf hj i.1).continuous

private lemma differentiableAt_iteratedLieDeriv_of_top {n q : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → Fin q → ℝ} {γ : Fin q → ℕ}
    (hf : ContDiff ℝ ⊤ f) (hh : ContDiff ℝ ⊤ h) (x : Fin n → ℝ)
    (j : Fin q) (i : Fin (γ j)) :
    DifferentiableAt ℝ (Dynamics.iteratedLieDeriv f i.1 (fun y ↦ h y j)) x := by
  have hj : ContDiff ℝ ⊤ (fun y ↦ h y j) := (contDiff_apply ℝ (fun _ : Fin q ↦ ℝ) j).comp hh
  exact ((contDiff_iteratedLieDeriv_top hf hj i.1).differentiable (by decide)).differentiableAt

/-- **Exact ZOH Brunovsky step identity under feedback linearization**: if `0 ≤ dt`, the plant
`(f_p, g_p, h_p)` has vector relative degree `γ` on `U` with `ContDiff ℝ ⊤` drift and output, and
`x` solves the closed-loop ODE on `(t₀, t₀ + dt)` inside `U` under
`mimoFeedbackLinearizingInput f_p g_p h_p γ (x τ) v_k`, then
`ξ (t₀ + dt) = zohRefA γ dt *ᵥ ξ t₀ + zohRefB γ dt *ᵥ v_k`. -/
theorem mimoNormalOutputCoord_eq_zohRefStep_of_linearized {n q : ℕ}
    {f_p : (Fin n → ℝ) → (Fin n → ℝ)} {g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {h_p : (Fin n → ℝ) → Fin q → ℝ} {U : Set (Fin n → ℝ)} {γ : Fin q → ℕ}
    (hγ : HasVectorRelativeDegreeOn f_p g_p h_p U γ)
    (hf : ContDiff ℝ ⊤ f_p) (hh : ContDiff ℝ ⊤ h_p)
    {x : ℝ → Fin n → ℝ} {t₀ dt : ℝ} {v_k : Fin q → ℝ}
    (hdt : 0 ≤ dt) (hx_cont : ContinuousOn x (Set.Icc t₀ (t₀ + dt)))
    (hxU : ∀ τ ∈ Set.Ioo t₀ (t₀ + dt), x τ ∈ U)
    (hx_deriv : ∀ τ ∈ Set.Ioo t₀ (t₀ + dt),
      HasDerivAt x (f_p (x τ) + ∑ i : Fin q,
        mimoFeedbackLinearizingInput f_p g_p h_p γ (x τ) v_k i • g_p i (x τ)) τ) :
    let ξ : ℝ → (Σ j : Fin q, Fin (γ j)) → ℝ :=
      fun τ ↦ mimoNormalOutputCoord f_p h_p γ (x τ)
    ξ (t₀ + dt) = zohRefA γ dt *ᵥ ξ t₀ + zohRefB γ dt *ᵥ v_k := by
  intro ξ
  have hξ_cont : ContinuousOn ξ (Set.Icc t₀ (t₀ + dt)) :=
    (continuous_mimoNormalOutputCoord hf hh).comp_continuousOn hx_cont
  have hξ_deriv : ∀ τ ∈ Set.Ioo t₀ (t₀ + dt),
      HasDerivAt ξ
        (mimoBrunovskyA γ *ᵥ ξ τ + mimoBrunovskyB γ *ᵥ v_k) τ := by
    intro τ hτ
    exact hasDerivAt_mimoNormalOutputCoord_vec_feedbackLinearizing
      hγ (hxU τ hτ) (hx_deriv τ hτ) fun j i ↦
        differentiableAt_iteratedLieDeriv_of_top hf hh (x τ) j i
  have hmatch := Dynamics.eq_zohStateMat_mulVec_add_zohInputMat_of_hasDerivAt
    (le_add_of_nonneg_right hdt) hξ_cont hξ_deriv
  simpa only [add_sub_cancel_left, zohRefA_def, zohRefB_def] using hmatch

/-- **Exact ZOH residual cancellation under feedback linearization**: under the hypotheses of
`mimoNormalOutputCoord_eq_zohRefStep_of_linearized`,
`zohOutputResidual γ dt (ξ t₀) (ξ (t₀ + dt)) = zohRefB γ dt *ᵥ v_k`. -/
theorem zohOutputResidual_eq_zohRefB_of_linearized {n q : ℕ}
    {f_p : (Fin n → ℝ) → (Fin n → ℝ)} {g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {h_p : (Fin n → ℝ) → Fin q → ℝ} {U : Set (Fin n → ℝ)} {γ : Fin q → ℕ}
    (hγ : HasVectorRelativeDegreeOn f_p g_p h_p U γ)
    (hf : ContDiff ℝ ⊤ f_p) (hh : ContDiff ℝ ⊤ h_p)
    {x : ℝ → Fin n → ℝ} {t₀ dt : ℝ} {v_k : Fin q → ℝ}
    (hdt : 0 ≤ dt) (hx_cont : ContinuousOn x (Set.Icc t₀ (t₀ + dt)))
    (hxU : ∀ τ ∈ Set.Ioo t₀ (t₀ + dt), x τ ∈ U)
    (hx_deriv : ∀ τ ∈ Set.Ioo t₀ (t₀ + dt),
      HasDerivAt x (f_p (x τ) + ∑ i : Fin q,
        mimoFeedbackLinearizingInput f_p g_p h_p γ (x τ) v_k i • g_p i (x τ)) τ) :
    let ξ : ℝ → (Σ j : Fin q, Fin (γ j)) → ℝ :=
      fun τ ↦ mimoNormalOutputCoord f_p h_p γ (x τ)
    zohOutputResidual γ dt (ξ t₀) (ξ (t₀ + dt)) = zohRefB γ dt *ᵥ v_k := by
  intro ξ
  have hstep := mimoNormalOutputCoord_eq_zohRefStep_of_linearized
    hγ hf hh hdt hx_cont hxU hx_deriv
  dsimp only at hstep
  change zohOutputResidual γ dt (ξ t₀) (ξ (t₀ + dt)) = zohRefB γ dt *ᵥ v_k
  rw [zohOutputResidual_def]
  dsimp only [ξ]
  rw [hstep]
  abel

/-- **Exact ZOH pointwise loss vanishing under feedback linearization**: under the hypotheses of
`zohOutputResidual_eq_zohRefB_of_linearized`, the squared $\ell_2$ ZOH output error equals `0`. -/
theorem discretePointwiseLoss_eq_zero_of_linearized {n q : ℕ}
    {f_p : (Fin n → ℝ) → (Fin n → ℝ)} {g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {h_p : (Fin n → ℝ) → Fin q → ℝ} {U : Set (Fin n → ℝ)} {γ : Fin q → ℕ}
    (hγ : HasVectorRelativeDegreeOn f_p g_p h_p U γ)
    (hf : ContDiff ℝ ⊤ f_p) (hh : ContDiff ℝ ⊤ h_p)
    {x : ℝ → Fin n → ℝ} {t₀ dt : ℝ} {v_k : Fin q → ℝ}
    (hdt : 0 ≤ dt) (hx_cont : ContinuousOn x (Set.Icc t₀ (t₀ + dt)))
    (hxU : ∀ τ ∈ Set.Ioo t₀ (t₀ + dt), x τ ∈ U)
    (hx_deriv : ∀ τ ∈ Set.Ioo t₀ (t₀ + dt),
      HasDerivAt x (f_p (x τ) + ∑ i : Fin q,
        mimoFeedbackLinearizingInput f_p g_p h_p γ (x τ) v_k i • g_p i (x τ)) τ) :
    let ξ : ℝ → (Σ j : Fin q, Fin (γ j)) → ℝ :=
      fun τ ↦ mimoNormalOutputCoord f_p h_p γ (x τ)
    ‖WithLp.toLp 2 (zohRefB γ dt *ᵥ v_k - zohOutputResidual γ dt (ξ t₀) (ξ (t₀ + dt)))‖ ^ 2 =
      0 := by
  intro ξ
  have hres := zohOutputResidual_eq_zohRefB_of_linearized hγ hf hh hdt hx_cont hxU hx_deriv
  dsimp only at hres
  rw [hres, sub_self]
  simp

/-- Pointwise loss vanishing for any discrete output-increment map `H` matching
`zohOutputResidual γ dt (ξ t₀) (ξ (t₀ + dt))` along a feedback-linearized trajectory. -/
theorem discretePointwiseLoss_eq_zero_of_residual_eq {n q : ℕ}
    {f_p : (Fin n → ℝ) → (Fin n → ℝ)} {g_p : Fin q → (Fin n → ℝ) → (Fin n → ℝ)}
    {h_p : (Fin n → ℝ) → Fin q → ℝ} {U : Set (Fin n → ℝ)} {γ : Fin q → ℕ}
    (hγ : HasVectorRelativeDegreeOn f_p g_p h_p U γ)
    (hf : ContDiff ℝ ⊤ f_p) (hh : ContDiff ℝ ⊤ h_p)
    {x : ℝ → Fin n → ℝ} {t₀ dt : ℝ} {v_k : Fin q → ℝ}
    (hdt : 0 ≤ dt) (hx_cont : ContinuousOn x (Set.Icc t₀ (t₀ + dt)))
    (hxU : ∀ τ ∈ Set.Ioo t₀ (t₀ + dt), x τ ∈ U)
    (hx_deriv : ∀ τ ∈ Set.Ioo t₀ (t₀ + dt),
      HasDerivAt x (f_p (x τ) + ∑ i : Fin q,
        mimoFeedbackLinearizingInput f_p g_p h_p γ (x τ) v_k i • g_p i (x τ)) τ)
    {H : (Fin n → ℝ) → (Fin q → ℝ) → ((Σ j : Fin q, Fin (γ j)) → ℝ)}
    {x_k : Fin n → ℝ} {u_k : Fin q → ℝ}
    (hH : H x_k u_k = zohOutputResidual γ dt
      (mimoNormalOutputCoord f_p h_p γ (x t₀))
      (mimoNormalOutputCoord f_p h_p γ (x (t₀ + dt)))) :
    discretePointwiseLoss γ dt H x_k u_k v_k = 0 := by
  rw [discretePointwiseLoss_def, hH]
  exact discretePointwiseLoss_eq_zero_of_linearized hγ hf hh hdt hx_cont hxU hx_deriv

end SampledReference

/-! ### 3. Gaussian Exploration and Discrete-Time Reinforcement Learning Problem -/

section DiscreteRLProblem

/-- Isotropic zero-mean Gaussian exploration noise distribution $\mathcal{N}(0, \sigma^2 I_q)$ on
`Fin q → ℝ`. -/
noncomputable def gaussianExplorationMeasure (q : ℕ) (σSq : NNReal) :
    Measure (Fin q → ℝ) :=
  Measure.pi (fun _ : Fin q ↦ ProbabilityTheory.gaussianReal 0 σSq)

/-- Definitional unfolding of `gaussianExplorationMeasure`. -/
theorem gaussianExplorationMeasure_def (q : ℕ) (σSq : NNReal) :
    gaussianExplorationMeasure q σSq =
      Measure.pi (fun _ : Fin q ↦ ProbabilityTheory.gaussianReal 0 σSq) := rfl

/-- `gaussianExplorationMeasure q σSq` is a probability measure for all `q : ℕ` and
`σSq : NNReal`. -/
theorem isProbabilityMeasure_gaussianExplorationMeasure (q : ℕ) (σSq : NNReal) :
    IsProbabilityMeasure (gaussianExplorationMeasure q σSq) := by
  rw [gaussianExplorationMeasure_def]
  infer_instance

private lemma pi_dirac_zero_eq_dirac {ι : Type*} [Fintype ι] {α : Type*}
    [MeasurableSpace α] [Zero α] :
    Measure.pi (fun _ : ι ↦ (Measure.dirac (0 : α))) = Measure.dirac (0 : ι → α) := by
  classical
  refine Measure.pi_eq fun s hs ↦ ?_
  by_cases h0 : ∀ i : ι, (0 : α) ∈ s i
  · have hmem : (0 : ι → α) ∈ Set.pi Set.univ s := fun i _ ↦ h0 i
    rw [Measure.dirac_apply_of_mem hmem]
    refine (Finset.prod_eq_one fun i _ ↦ ?_).symm
    exact Measure.dirac_apply_of_mem (h0 i)
  · push Not at h0
    obtain ⟨i₀, hi₀⟩ := h0
    have hnmem : (0 : ι → α) ∉ Set.pi Set.univ s := fun hmem ↦ hi₀ (hmem i₀ (Set.mem_univ _))
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Set.indicator_of_notMem hnmem]
    refine (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_).symm
    rw [Measure.dirac_apply' _ (hs i₀), Set.indicator_of_notMem hi₀]

/-- At zero variance `σSq = 0`, `gaussianExplorationMeasure q 0` collapses to `Measure.dirac 0`. -/
theorem gaussianExplorationMeasure_zero_var (q : ℕ) :
    gaussianExplorationMeasure q 0 = Measure.dirac 0 := by
  rw [gaussianExplorationMeasure_def]
  simp only [ProbabilityTheory.gaussianReal_zero_var]
  exact pi_dirac_zero_eq_dirac

/-- Joint episode probability measure over initial state `x₀ ∼ X`, horizon `N` virtual inputs
`v ∼ V^N`, and exploration noise `w ∼ N(0, σSq)^N`. -/
noncomputable def episodeMeasure {n : ℕ} (X : Measure (Fin n → ℝ)) (q N : ℕ) (σSq : NNReal) :
    Measure ((Fin n → ℝ) × (Fin N → EuclideanSpace ℝ (Fin q)) × (Fin N → Fin q → ℝ)) :=
  X.prod
    ((Measure.pi (fun _ : Fin N ↦ unitBallMeasure q)).prod
      (Measure.pi (fun _ : Fin N ↦ gaussianExplorationMeasure q σSq)))

/-- Definitional unfolding of `episodeMeasure`. -/
theorem episodeMeasure_def {n : ℕ} (X : Measure (Fin n → ℝ)) (q N : ℕ) (σSq : NNReal) :
    episodeMeasure X q N σSq =
      X.prod
        ((Measure.pi (fun _ : Fin N ↦ unitBallMeasure q)).prod
          (Measure.pi (fun _ : Fin N ↦ gaussianExplorationMeasure q σSq))) := rfl

/-- `episodeMeasure X q N σSq` is a probability measure whenever `X` is a probability measure. -/
theorem isProbabilityMeasure_episodeMeasure {n : ℕ} (X : Measure (Fin n → ℝ))
    [IsProbabilityMeasure X] (q N : ℕ) (σSq : NNReal) :
    IsProbabilityMeasure (episodeMeasure X q N σSq) := by
  have hV : IsProbabilityMeasure (unitBallMeasure q) := isProbabilityMeasure_unitBallMeasure q
  have hW : IsProbabilityMeasure (gaussianExplorationMeasure q σSq) :=
    isProbabilityMeasure_gaussianExplorationMeasure q σSq
  rw [episodeMeasure_def]
  infer_instance

/-- Exploratory noisy learned control $u_k = \hat{u}_\theta(x_k, v_k) + w_k$. -/
def noisyLearnedControl {E P₁ P₂ : Type*} {q : ℕ}
    (β_m : E → Fin q → ℝ) (α_m : E → Matrix (Fin q) (Fin q) ℝ)
    (β_θ₁ : P₁ → E → Fin q → ℝ) (α_θ₂ : P₂ → E → Matrix (Fin q) (Fin q) ℝ)
    (θ : P₁ × P₂) (x : E) (v : EuclideanSpace ℝ (Fin q)) (w : Fin q → ℝ) : Fin q → ℝ :=
  learnedController β_m α_m β_θ₁ α_θ₂ θ x v + w

/-- Definitional unfolding of `noisyLearnedControl`. -/
theorem noisyLearnedControl_def {E P₁ P₂ : Type*} {q : ℕ}
    (β_m : E → Fin q → ℝ) (α_m : E → Matrix (Fin q) (Fin q) ℝ)
    (β_θ₁ : P₁ → E → Fin q → ℝ) (α_θ₂ : P₂ → E → Matrix (Fin q) (Fin q) ℝ)
    (θ : P₁ × P₂) (x : E) (v : EuclideanSpace ℝ (Fin q)) (w : Fin q → ℝ) :
    noisyLearnedControl β_m α_m β_θ₁ α_θ₂ θ x v w =
      learnedController β_m α_m β_θ₁ α_θ₂ θ x v + w := rfl

/-- Zero-noise evaluation of `noisyLearnedControl`. -/
@[simp, grind =]
theorem noisyLearnedControl_zero_noise {E P₁ P₂ : Type*} {q : ℕ}
    (β_m : E → Fin q → ℝ) (α_m : E → Matrix (Fin q) (Fin q) ℝ)
    (β_θ₁ : P₁ → E → Fin q → ℝ) (α_θ₂ : P₂ → E → Matrix (Fin q) (Fin q) ℝ)
    (θ : P₁ × P₂) (x : E) (v : EuclideanSpace ℝ (Fin q)) :
    noisyLearnedControl β_m α_m β_θ₁ α_θ₂ θ x v 0 =
      learnedController β_m α_m β_θ₁ α_θ₂ θ x v := by
  simp [noisyLearnedControl_def]

/-- Closed-loop discrete-time state rollout
$x_{k+1} = x_k + F(x_k, \hat{u}_\theta(x_k, v_k) + w_k)$ starting from `x₀`. -/
def closedLoopDiscreteRollout {P₁ P₂ : Type*} {n q : ℕ}
    (F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin n → ℝ))
    (β_m : (Fin n → ℝ) → Fin q → ℝ) (α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (β_θ₁ : P₁ → (Fin n → ℝ) → Fin q → ℝ) (α_θ₂ : P₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (θ : P₁ × P₂) (x₀ : Fin n → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin q)) (w : ℕ → Fin q → ℝ) : ℕ → Fin n → ℝ :=
  Dynamics.stateRollout
    (fun _ xk vw ↦ xk + F xk (noisyLearnedControl β_m α_m β_θ₁ α_θ₂ θ xk vw.1 vw.2))
    x₀ (fun k ↦ (v k, w k))

/-- Definitional unfolding of `closedLoopDiscreteRollout`. -/
theorem closedLoopDiscreteRollout_def {P₁ P₂ : Type*} {n q : ℕ}
    (F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin n → ℝ))
    (β_m : (Fin n → ℝ) → Fin q → ℝ) (α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (β_θ₁ : P₁ → (Fin n → ℝ) → Fin q → ℝ) (α_θ₂ : P₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (θ : P₁ × P₂) (x₀ : Fin n → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin q)) (w : ℕ → Fin q → ℝ) :
    closedLoopDiscreteRollout F β_m α_m β_θ₁ α_θ₂ θ x₀ v w =
      Dynamics.stateRollout
        (fun _ xk vw ↦ xk + F xk (noisyLearnedControl β_m α_m β_θ₁ α_θ₂ θ xk vw.1 vw.2))
        x₀ (fun k ↦ (v k, w k)) := rfl

/-- At step `0`, `closedLoopDiscreteRollout` equals `x₀`. -/
@[simp, grind =]
theorem closedLoopDiscreteRollout_zero {P₁ P₂ : Type*} {n q : ℕ}
    (F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin n → ℝ))
    (β_m : (Fin n → ℝ) → Fin q → ℝ) (α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (β_θ₁ : P₁ → (Fin n → ℝ) → Fin q → ℝ) (α_θ₂ : P₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (θ : P₁ × P₂) (x₀ : Fin n → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin q)) (w : ℕ → Fin q → ℝ) :
    closedLoopDiscreteRollout F β_m α_m β_θ₁ α_θ₂ θ x₀ v w 0 = x₀ := by
  rw [closedLoopDiscreteRollout_def, Dynamics.stateRollout_zero]

/-- One-step transition identity for `closedLoopDiscreteRollout`. -/
@[simp, grind =]
theorem closedLoopDiscreteRollout_succ {P₁ P₂ : Type*} {n q : ℕ}
    (F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin n → ℝ))
    (β_m : (Fin n → ℝ) → Fin q → ℝ) (α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (β_θ₁ : P₁ → (Fin n → ℝ) → Fin q → ℝ) (α_θ₂ : P₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (θ : P₁ × P₂) (x₀ : Fin n → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin q)) (w : ℕ → Fin q → ℝ) (k : ℕ) :
    closedLoopDiscreteRollout F β_m α_m β_θ₁ α_θ₂ θ x₀ v w (k + 1) =
      let xk := closedLoopDiscreteRollout F β_m α_m β_θ₁ α_θ₂ θ x₀ v w k
      xk + F xk (noisyLearnedControl β_m α_m β_θ₁ α_θ₂ θ xk (v k) (w k)) := by
  rw [closedLoopDiscreteRollout_def, Dynamics.stateRollout_succ]

/-- Realized-input equivalence: `closedLoopDiscreteRollout` equals `discretePlantRollout` under
the realized feedback controls $u_k = \hat{u}_\theta(x_k, v_k) + w_k$. -/
theorem closedLoopDiscreteRollout_eq_discretePlantRollout_realized {P₁ P₂ : Type*} {n q : ℕ}
    (F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin n → ℝ))
    (β_m : (Fin n → ℝ) → Fin q → ℝ) (α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (β_θ₁ : P₁ → (Fin n → ℝ) → Fin q → ℝ) (α_θ₂ : P₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (θ : P₁ × P₂) (x₀ : Fin n → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin q)) (w : ℕ → Fin q → ℝ) :
    let x := closedLoopDiscreteRollout F β_m α_m β_θ₁ α_θ₂ θ x₀ v w
    let u : ℕ → Fin q → ℝ := fun k ↦ noisyLearnedControl β_m α_m β_θ₁ α_θ₂ θ (x k) (v k) (w k)
    x = discretePlantRollout F x₀ u := by
  intro x u
  funext k
  induction k with
  | zero => rw [show x 0 = closedLoopDiscreteRollout F β_m α_m β_θ₁ α_θ₂ θ x₀ v w 0 from rfl,
      closedLoopDiscreteRollout_zero, discretePlantRollout_zero]
  | succ k ih =>
    change closedLoopDiscreteRollout F β_m α_m β_θ₁ α_θ₂ θ x₀ v w (k + 1) =
      discretePlantRollout F x₀ u (k + 1)
    rw [closedLoopDiscreteRollout_succ, discretePlantRollout_succ]
    dsimp only [x] at ih
    rw [← ih]

/-- Finite-horizon episode return $\sum_{k : \mathrm{Fin}\,N} \bar{\ell}(x_k, u_k, v_k)$ along
`closedLoopDiscreteRollout`. -/
noncomputable def discreteEpisodeReturn {P₁ P₂ : Type*} {n q : ℕ}
    (γ : Fin q → ℕ) (dt : ℝ)
    (F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → (Fin q → ℝ) → ((Σ j : Fin q, Fin (γ j)) → ℝ))
    (β_m : (Fin n → ℝ) → Fin q → ℝ) (α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (β_θ₁ : P₁ → (Fin n → ℝ) → Fin q → ℝ) (α_θ₂ : P₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (N : ℕ) (θ : P₁ × P₂) (x₀ : Fin n → ℝ)
    (v : Fin N → EuclideanSpace ℝ (Fin q)) (w : Fin N → Fin q → ℝ) : ℝ :=
  let vNat : ℕ → EuclideanSpace ℝ (Fin q) := fun t ↦ if ht : t < N then v ⟨t, ht⟩ else 0
  let wNat : ℕ → Fin q → ℝ := fun t ↦ if ht : t < N then w ⟨t, ht⟩ else 0
  let x := closedLoopDiscreteRollout F β_m α_m β_θ₁ α_θ₂ θ x₀ vNat wNat
  ∑ k : Fin N,
    discretePointwiseLoss γ dt H (x k.1)
      (noisyLearnedControl β_m α_m β_θ₁ α_θ₂ θ (x k.1) (v k) (w k)) (v k).ofLp

/-- Definitional unfolding of `discreteEpisodeReturn`. -/
theorem discreteEpisodeReturn_def {P₁ P₂ : Type*} {n q : ℕ}
    (γ : Fin q → ℕ) (dt : ℝ)
    (F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → (Fin q → ℝ) → ((Σ j : Fin q, Fin (γ j)) → ℝ))
    (β_m : (Fin n → ℝ) → Fin q → ℝ) (α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (β_θ₁ : P₁ → (Fin n → ℝ) → Fin q → ℝ) (α_θ₂ : P₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (N : ℕ) (θ : P₁ × P₂) (x₀ : Fin n → ℝ)
    (v : Fin N → EuclideanSpace ℝ (Fin q)) (w : Fin N → Fin q → ℝ) :
    discreteEpisodeReturn γ dt F H β_m α_m β_θ₁ α_θ₂ N θ x₀ v w =
      let vNat : ℕ → EuclideanSpace ℝ (Fin q) := fun t ↦ if ht : t < N then v ⟨t, ht⟩ else 0
      let wNat : ℕ → Fin q → ℝ := fun t ↦ if ht : t < N then w ⟨t, ht⟩ else 0
      let x := closedLoopDiscreteRollout F β_m α_m β_θ₁ α_θ₂ θ x₀ vNat wNat
      ∑ k : Fin N,
        discretePointwiseLoss γ dt H (x k.1)
          (noisyLearnedControl β_m α_m β_θ₁ α_θ₂ θ (x k.1) (v k) (w k)) (v k).ofLp := rfl

/-- Nonnegativity of `discreteEpisodeReturn`. -/
theorem discreteEpisodeReturn_nonneg {P₁ P₂ : Type*} {n q : ℕ}
    (γ : Fin q → ℕ) (dt : ℝ)
    (F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → (Fin q → ℝ) → ((Σ j : Fin q, Fin (γ j)) → ℝ))
    (β_m : (Fin n → ℝ) → Fin q → ℝ) (α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (β_θ₁ : P₁ → (Fin n → ℝ) → Fin q → ℝ) (α_θ₂ : P₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (N : ℕ) (θ : P₁ × P₂) (x₀ : Fin n → ℝ)
    (v : Fin N → EuclideanSpace ℝ (Fin q)) (w : Fin N → Fin q → ℝ) :
    0 ≤ discreteEpisodeReturn γ dt F H β_m α_m β_θ₁ α_θ₂ N θ x₀ v w :=
  Finset.sum_nonneg fun _ _ ↦ discretePointwiseLoss_nonneg _ _ _ _ _ _

/-- Expected discrete-time reinforcement learning objective
$\mathbb{E}_{x_0 \sim X,\, v \sim V^N,\, w \sim \mathcal{N}(0, \sigma^2 I_q)^N}[\sum_{k}
\bar{\ell}(x_k, u_k, v_k)]$. -/
noncomputable def discreteRLObjective {P₁ P₂ : Type*} {n q : ℕ}
    (γ : Fin q → ℕ) (dt : ℝ)
    (F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → (Fin q → ℝ) → ((Σ j : Fin q, Fin (γ j)) → ℝ))
    (β_m : (Fin n → ℝ) → Fin q → ℝ) (α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (β_θ₁ : P₁ → (Fin n → ℝ) → Fin q → ℝ) (α_θ₂ : P₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (X : Measure (Fin n → ℝ)) (N : ℕ) (σSq : NNReal) (θ : P₁ × P₂) : ℝ :=
  ∫ p : (Fin n → ℝ) × (Fin N → EuclideanSpace ℝ (Fin q)) × (Fin N → Fin q → ℝ),
    discreteEpisodeReturn γ dt F H β_m α_m β_θ₁ α_θ₂ N θ p.1 p.2.1 p.2.2
    ∂(episodeMeasure X q N σSq)

/-- Definitional unfolding of `discreteRLObjective`. -/
theorem discreteRLObjective_def {P₁ P₂ : Type*} {n q : ℕ}
    (γ : Fin q → ℕ) (dt : ℝ)
    (F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → (Fin q → ℝ) → ((Σ j : Fin q, Fin (γ j)) → ℝ))
    (β_m : (Fin n → ℝ) → Fin q → ℝ) (α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (β_θ₁ : P₁ → (Fin n → ℝ) → Fin q → ℝ) (α_θ₂ : P₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (X : Measure (Fin n → ℝ)) (N : ℕ) (σSq : NNReal) (θ : P₁ × P₂) :
    discreteRLObjective γ dt F H β_m α_m β_θ₁ α_θ₂ X N σSq θ =
      ∫ p : (Fin n → ℝ) × (Fin N → EuclideanSpace ℝ (Fin q)) × (Fin N → Fin q → ℝ),
        discreteEpisodeReturn γ dt F H β_m α_m β_θ₁ α_θ₂ N θ p.1 p.2.1 p.2.2
        ∂(episodeMeasure X q N σSq) := rfl

/-- Nonnegativity of `discreteRLObjective`. -/
theorem discreteRLObjective_nonneg {P₁ P₂ : Type*} {n q : ℕ}
    (γ : Fin q → ℕ) (dt : ℝ)
    (F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin n → ℝ))
    (H : (Fin n → ℝ) → (Fin q → ℝ) → ((Σ j : Fin q, Fin (γ j)) → ℝ))
    (β_m : (Fin n → ℝ) → Fin q → ℝ) (α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (β_θ₁ : P₁ → (Fin n → ℝ) → Fin q → ℝ) (α_θ₂ : P₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (X : Measure (Fin n → ℝ)) (N : ℕ) (σSq : NNReal) (θ : P₁ × P₂) :
    0 ≤ discreteRLObjective γ dt F H β_m α_m β_θ₁ α_θ₂ X N σSq θ :=
  integral_nonneg fun p ↦ discreteEpisodeReturn_nonneg _ _ _ _ _ _ _ _ _ _ p.1 p.2.1 p.2.2

private lemma ae_mem_episodeMeasure_zero_noise {n : ℕ}
    {X : Measure (Fin n → ℝ)} [IsProbabilityMeasure X] {D : Set (Fin n → ℝ)}
    (hsupp : X.support = D) (q N : ℕ) :
    ∀ᵐ p : (Fin n → ℝ) × (Fin N → EuclideanSpace ℝ (Fin q)) × (Fin N → Fin q → ℝ)
      ∂(episodeMeasure X q N 0),
      p.1 ∈ D ∧ (∀ k : Fin N, p.2.1 k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) ∧
        p.2.2 = 0 := by
  have hVprob : IsProbabilityMeasure (unitBallMeasure q) := isProbabilityMeasure_unitBallMeasure q
  have hWprob : IsProbabilityMeasure (gaussianExplorationMeasure q 0) :=
    isProbabilityMeasure_gaussianExplorationMeasure q 0
  have hVpi : IsProbabilityMeasure (Measure.pi (fun _ : Fin N ↦ unitBallMeasure q)) :=
    inferInstance
  have hWpi : IsProbabilityMeasure (Measure.pi (fun _ : Fin N ↦ gaussianExplorationMeasure q 0)) :=
    inferInstance
  have hX : ∀ᵐ x₀ ∂X, x₀ ∈ D := hsupp ▸ Measure.support_mem_ae
  have hV : ∀ᵐ v : Fin N → EuclideanSpace ℝ (Fin q)
      ∂(Measure.pi (fun _ : Fin N ↦ unitBallMeasure q)),
      ∀ k : Fin N, v k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 := by
    rw [Filter.eventually_all]
    intro k
    have hk : ∀ᵐ v₀ ∂(unitBallMeasure q),
        v₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 :=
      support_unitBallMeasure q ▸ Measure.support_mem_ae
    exact (MeasureTheory.measurePreserving_eval _ k).quasiMeasurePreserving.ae hk
  have hW : ∀ᵐ w : Fin N → Fin q → ℝ
      ∂(Measure.pi (fun _ : Fin N ↦ gaussianExplorationMeasure q 0)), w = 0 := by
    have hdir : Measure.pi (fun _ : Fin N ↦ gaussianExplorationMeasure q 0) =
        Measure.dirac (0 : Fin N → Fin q → ℝ) := by
      simp only [gaussianExplorationMeasure_zero_var]
      exact pi_dirac_zero_eq_dirac
    rw [hdir, ae_dirac_eq]
    rfl
  have hVW : ∀ᵐ vw : (Fin N → EuclideanSpace ℝ (Fin q)) × (Fin N → Fin q → ℝ)
      ∂((Measure.pi (fun _ : Fin N ↦ unitBallMeasure q)).prod
        (Measure.pi (fun _ : Fin N ↦ gaussianExplorationMeasure q 0))),
      (∀ k : Fin N, vw.1 k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) ∧ vw.2 = 0 :=
    (MeasureTheory.measurePreserving_fst.quasiMeasurePreserving.ae hV).and
      (MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae hW)
  rw [episodeMeasure_def]
  exact (MeasureTheory.measurePreserving_fst.quasiMeasurePreserving.ae hX).and
    (MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae hVW)

private lemma continuous_learnedController {E P₁ P₂ : Type*} [TopologicalSpace E] {q : ℕ}
    {β_m : E → Fin q → ℝ} {α_m : E → Matrix (Fin q) (Fin q) ℝ}
    {β_θ₁ : P₁ → E → Fin q → ℝ} {α_θ₂ : P₂ → E → Matrix (Fin q) (Fin q) ℝ}
    (hβm : Continuous β_m) (hαm : Continuous α_m)
    (θ : P₁ × P₂) (hβθ : Continuous (β_θ₁ θ.1)) (hαθ : Continuous (α_θ₂ θ.2)) :
    Continuous (fun p : E × EuclideanSpace ℝ (Fin q) ↦
      learnedController β_m α_m β_θ₁ α_θ₂ θ p.1 p.2) := by
  have h1 : Continuous (fun p : E × EuclideanSpace ℝ (Fin q) ↦ β_m p.1 + β_θ₁ θ.1 p.1) :=
    (hβm.add hβθ).comp continuous_fst
  have h2 : Continuous (fun p : E × EuclideanSpace ℝ (Fin q) ↦
      (α_m p.1 + α_θ₂ θ.2 p.1) *ᵥ p.2.ofLp) := by
    refine continuous_pi fun j ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    have hmat : Continuous (fun x : E ↦ (α_m x + α_θ₂ θ.2 x) j i) :=
      ((hαm.add hαθ).matrix_elem j i)
    have hv : Continuous (fun v : EuclideanSpace ℝ (Fin q) ↦ v.ofLp i) :=
      (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin q ↦ ℝ))
    exact (hmat.comp continuous_fst).mul (hv.comp continuous_snd)
  exact h1.add h2

private lemma continuous_closedLoopDiscreteRollout_step {P₁ P₂ : Type*} {n q N : ℕ}
    {F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin n → ℝ)}
    {β_m : (Fin n → ℝ) → Fin q → ℝ} {α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {β_θ₁ : P₁ → (Fin n → ℝ) → Fin q → ℝ} {α_θ₂ : P₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    (hF : Continuous (fun p : (Fin n → ℝ) × (Fin q → ℝ) ↦ F p.1 p.2))
    (hβm : Continuous β_m) (hαm : Continuous α_m)
    (θ : P₁ × P₂) (hβθ : Continuous (β_θ₁ θ.1)) (hαθ : Continuous (α_θ₂ θ.2)) :
    ∀ k : ℕ, Continuous
      (fun p : (Fin n → ℝ) × (Fin N → EuclideanSpace ℝ (Fin q)) × (Fin N → Fin q → ℝ) ↦
        closedLoopDiscreteRollout F β_m α_m β_θ₁ α_θ₂ θ p.1
          (fun t ↦ if ht : t < N then p.2.1 ⟨t, ht⟩ else 0)
          (fun t ↦ if ht : t < N then p.2.2 ⟨t, ht⟩ else 0) k)
  | 0 => continuous_fst
  | k + 1 => by
    have ih := continuous_closedLoopDiscreteRollout_step (N := N) hF hβm hαm θ hβθ hαθ k
    have hctrl_base := continuous_learnedController hβm hαm θ hβθ hαθ
    have hv : Continuous
        (fun p : (Fin n → ℝ) × (Fin N → EuclideanSpace ℝ (Fin q)) × (Fin N → Fin q → ℝ) ↦
          if hk : k < N then p.2.1 ⟨k, hk⟩ else 0) := by
      by_cases hk : k < N
      · rw [show (fun p : (Fin n → ℝ) × (Fin N → EuclideanSpace ℝ (Fin q)) ×
            (Fin N → Fin q → ℝ) ↦ if hk : k < N then p.2.1 ⟨k, hk⟩ else 0) =
            fun p ↦ p.2.1 ⟨k, hk⟩ from funext fun _ ↦ dite_eq_left hk]
        exact (continuous_apply (⟨k, hk⟩ : Fin N)).comp (continuous_fst.comp continuous_snd)
      · simpa only [dite_eq_right hk] using continuous_const
    have hw : Continuous
        (fun p : (Fin n → ℝ) × (Fin N → EuclideanSpace ℝ (Fin q)) × (Fin N → Fin q → ℝ) ↦
          if hk : k < N then p.2.2 ⟨k, hk⟩ else 0) := by
      by_cases hk : k < N
      · rw [show (fun p : (Fin n → ℝ) × (Fin N → EuclideanSpace ℝ (Fin q)) ×
            (Fin N → Fin q → ℝ) ↦ if hk : k < N then p.2.2 ⟨k, hk⟩ else 0) =
            fun p ↦ p.2.2 ⟨k, hk⟩ from funext fun _ ↦ dite_eq_left hk]
        exact (continuous_apply (⟨k, hk⟩ : Fin N)).comp (continuous_snd.comp continuous_snd)
      · simpa only [dite_eq_right hk] using continuous_const
    have hu : Continuous
        (fun p : (Fin n → ℝ) × (Fin N → EuclideanSpace ℝ (Fin q)) × (Fin N → Fin q → ℝ) ↦
          noisyLearnedControl β_m α_m β_θ₁ α_θ₂ θ
            (closedLoopDiscreteRollout F β_m α_m β_θ₁ α_θ₂ θ p.1
              (fun t ↦ if ht : t < N then p.2.1 ⟨t, ht⟩ else 0)
              (fun t ↦ if ht : t < N then p.2.2 ⟨t, ht⟩ else 0) k)
            (if hk : k < N then p.2.1 ⟨k, hk⟩ else 0)
            (if hk : k < N then p.2.2 ⟨k, hk⟩ else 0)) :=
      (hctrl_base.comp (ih.prodMk hv)).add hw
    exact ih.add (hF.comp (ih.prodMk hu))

/-- Integrability of `discreteEpisodeReturn` under `episodeMeasure X q N 0` when `X` has compact
support `D` and the plant, residual, and controller components are continuous. -/
theorem integrable_discreteEpisodeReturn_of_zero_noise {P₁ P₂ : Type*} {n q : ℕ}
    {γ : Fin q → ℕ} {dt : ℝ}
    {F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin n → ℝ)}
    {H : (Fin n → ℝ) → (Fin q → ℝ) → ((Σ j : Fin q, Fin (γ j)) → ℝ)}
    {β_m : (Fin n → ℝ) → Fin q → ℝ} {α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {β_θ₁ : P₁ → (Fin n → ℝ) → Fin q → ℝ} {α_θ₂ : P₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {X : Measure (Fin n → ℝ)} [IsProbabilityMeasure X] {D : Set (Fin n → ℝ)}
    (hsupp : X.support = D) (hD : IsCompact D) (N : ℕ)
    (hF : Continuous (fun p : (Fin n → ℝ) × (Fin q → ℝ) ↦ F p.1 p.2))
    (hH : Continuous (fun p : (Fin n → ℝ) × (Fin q → ℝ) ↦ H p.1 p.2))
    (hβm : Continuous β_m) (hαm : Continuous α_m)
    (θ : P₁ × P₂) (hβθ : Continuous (β_θ₁ θ.1)) (hαθ : Continuous (α_θ₂ θ.2)) :
    Integrable (fun p : (Fin n → ℝ) × (Fin N → EuclideanSpace ℝ (Fin q)) × (Fin N → Fin q → ℝ) ↦
      discreteEpisodeReturn γ dt F H β_m α_m β_θ₁ α_θ₂ N θ p.1 p.2.1 p.2.2)
      (episodeMeasure X q N 0) := by
  classical
  have hprob : IsProbabilityMeasure (episodeMeasure X q N 0) :=
    isProbabilityMeasure_episodeMeasure X q N 0
  have hcont : Continuous
      (fun p : (Fin n → ℝ) × (Fin N → EuclideanSpace ℝ (Fin q)) × (Fin N → Fin q → ℝ) ↦
        discreteEpisodeReturn γ dt F H β_m α_m β_θ₁ α_θ₂ N θ p.1 p.2.1 p.2.2) := by
    simp only [discreteEpisodeReturn_def]
    refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
    have hx := continuous_closedLoopDiscreteRollout_step (N := N) hF hβm hαm θ hβθ hαθ k.1
    have hv : Continuous
        (fun p : (Fin n → ℝ) × (Fin N → EuclideanSpace ℝ (Fin q)) × (Fin N → Fin q → ℝ) ↦
          p.2.1 k) :=
      (continuous_apply k).comp (continuous_fst.comp continuous_snd)
    have hw : Continuous
        (fun p : (Fin n → ℝ) × (Fin N → EuclideanSpace ℝ (Fin q)) × (Fin N → Fin q → ℝ) ↦
          p.2.2 k) :=
      (continuous_apply k).comp (continuous_snd.comp continuous_snd)
    have hu : Continuous
        (fun p : (Fin n → ℝ) × (Fin N → EuclideanSpace ℝ (Fin q)) × (Fin N → Fin q → ℝ) ↦
          noisyLearnedControl β_m α_m β_θ₁ α_θ₂ θ _ (p.2.1 k) (p.2.2 k)) :=
      ((continuous_learnedController hβm hαm θ hβθ hαθ).comp (hx.prodMk hv)).add hw
    have hBv : Continuous
        (fun p : (Fin n → ℝ) × (Fin N → EuclideanSpace ℝ (Fin q)) × (Fin N → Fin q → ℝ) ↦
          zohRefB γ dt *ᵥ (p.2.1 k).ofLp) := by
      refine continuous_pi fun idx ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
      have hj : Continuous
          (fun p : (Fin n → ℝ) × (Fin N → EuclideanSpace ℝ (Fin q)) × (Fin N → Fin q → ℝ) ↦
            (p.2.1 k).ofLp j) :=
        (continuous_apply j).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin q ↦ ℝ)).comp hv)
      exact continuous_const.mul hj
    have hdiff := hBv.sub (hH.comp (hx.prodMk hu))
    exact (((PiLp.continuous_toLp 2 _).comp hdiff).norm).pow 2
  let K : Set ((Fin n → ℝ) × (Fin N → EuclideanSpace ℝ (Fin q)) × (Fin N → Fin q → ℝ)) :=
    D ×ˢ ((Set.pi Set.univ fun _ : Fin N ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) ×ˢ
      ({0} : Set (Fin N → Fin q → ℝ)))
  have hK : IsCompact K :=
    hD.prod ((isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1).prod isCompact_singleton)
  have hint_on : IntegrableOn
      (fun p : (Fin n → ℝ) × (Fin N → EuclideanSpace ℝ (Fin q)) × (Fin N → Fin q → ℝ) ↦
        discreteEpisodeReturn γ dt F H β_m α_m β_θ₁ α_θ₂ N θ p.1 p.2.1 p.2.2)
      K (episodeMeasure X q N 0) :=
    hcont.continuousOn.integrableOn_compact hK
  let ψ : (Fin n → ℝ) × (Fin N → EuclideanSpace ℝ (Fin q)) × (Fin N → Fin q → ℝ) → ℝ :=
    fun p ↦ if p ∈ K then
      discreteEpisodeReturn γ dt F H β_m α_m β_θ₁ α_θ₂ N θ p.1 p.2.1 p.2.2 else 0
  have hψ_on : IntegrableOn ψ K (episodeMeasure X q N 0) :=
    hint_on.congr_fun (fun p hp ↦ by dsimp only [ψ]; split_ifs; rfl) hK.measurableSet
  have hψ : Integrable ψ (episodeMeasure X q N 0) :=
    hψ_on.integrable_of_forall_notMem_eq_zero fun p hp ↦ by dsimp only [ψ]; split_ifs; rfl
  refine hψ.congr ?_
  filter_upwards [ae_mem_episodeMeasure_zero_noise hsupp q N] with p ⟨hpD, hpV, hpW⟩
  have hpK : p ∈ K := ⟨hpD, ⟨fun k _ ↦ hpV k, hpW⟩⟩
  dsimp only [ψ]
  rw [ite_eq_left hpK]

/-- **Zero discrete-time RL objective under exact ZOH cancellation and zero exploration noise**:
when `σSq = 0`, `X.support = D`, `F` leaves `D` invariant under `learnedController ... θstar`,
and `H(x, \hat{u}_{\theta^*}(x, v)) = \bar{B} v` on `D × Metric.closedBall 0 1`, the expected
episode loss `discreteRLObjective` vanishes at `θstar`. -/
theorem discreteRLObjective_eq_zero_of_exact_zoh {P₁ P₂ : Type*} {n q : ℕ}
    {γ : Fin q → ℕ} {dt : ℝ}
    {F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin n → ℝ)}
    {H : (Fin n → ℝ) → (Fin q → ℝ) → ((Σ j : Fin q, Fin (γ j)) → ℝ)}
    {β_m : (Fin n → ℝ) → Fin q → ℝ} {α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {β_θ₁ : P₁ → (Fin n → ℝ) → Fin q → ℝ} {α_θ₂ : P₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {X : Measure (Fin n → ℝ)} [IsProbabilityMeasure X] {D : Set (Fin n → ℝ)}
    (hsupp : X.support = D) (N : ℕ) {θstar : P₁ × P₂}
    (hinv : ∀ x ∈ D, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
      x + F x (learnedController β_m α_m β_θ₁ α_θ₂ θstar x v) ∈ D)
    (heq : ∀ x ∈ D, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
      H x (learnedController β_m α_m β_θ₁ α_θ₂ θstar x v) = zohRefB γ dt *ᵥ v.ofLp) :
    discreteRLObjective γ dt F H β_m α_m β_θ₁ α_θ₂ X N 0 θstar = 0 := by
  have hae : ∀ᵐ p : (Fin n → ℝ) × (Fin N → EuclideanSpace ℝ (Fin q)) × (Fin N → Fin q → ℝ)
      ∂(episodeMeasure X q N 0),
      discreteEpisodeReturn γ dt F H β_m α_m β_θ₁ α_θ₂ N θstar p.1 p.2.1 p.2.2 = 0 := by
    filter_upwards [ae_mem_episodeMeasure_zero_noise hsupp q N] with p ⟨hxD, hvB, hw0⟩
    rw [discreteEpisodeReturn_def]
    let vNat : ℕ → EuclideanSpace ℝ (Fin q) := fun t ↦ if ht : t < N then p.2.1 ⟨t, ht⟩ else 0
    let wNat : ℕ → Fin q → ℝ := fun t ↦ if ht : t < N then p.2.2 ⟨t, ht⟩ else 0
    let x := closedLoopDiscreteRollout F β_m α_m β_θ₁ α_θ₂ θstar p.1 vNat wNat
    have hx_mem : ∀ k : ℕ, k < N → x k ∈ D := by
      intro k
      induction k with
      | zero =>
        intro _
        simpa [x] using hxD
      | succ k ih =>
        intro hk
        have hkN : k < N := Nat.lt_of_succ_lt hk
        have hxk : x k ∈ D := ih hkN
        have hw_k : wNat k = 0 := by
          simp only [wNat, dite_eq_left hkN, hw0, Pi.zero_apply]
        have hv_k : vNat k = p.2.1 ⟨k, hkN⟩ := dite_eq_left hkN
        change x k + F (x k)
          (noisyLearnedControl β_m α_m β_θ₁ α_θ₂ θstar (x k) (vNat k) (wNat k)) ∈ D
        rw [hw_k, noisyLearnedControl_zero_noise, hv_k]
        exact hinv (x k) hxk (p.2.1 ⟨k, hkN⟩) (hvB ⟨k, hkN⟩)
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hxk : x k.1 ∈ D := hx_mem k.1 k.isLt
    have hw_k : p.2.2 k = 0 := by simp [hw0]
    rw [hw_k, noisyLearnedControl_zero_noise, discretePointwiseLoss_eq_zero_iff]
    exact heq (x k.1) hxk (p.2.1 k) (hvB k)
  rw [discreteRLObjective_def, integral_congr_ae hae, integral_zero]

/-- **Global optimality in the zero-noise discrete-time RL problem under exact ZOH
cancellation**: under continuity/compactness guards ensuring integrability for all `θ ∈ Θ`,
`F`-invariance of `D`, and exact cancellation at `θstar ∈ Θ`, `θstar` is a feasible global
minimizer of `discreteRLObjective` over `Θ`. -/
theorem isMinOn_discreteRLObjective_of_exact_zoh {P₁ P₂ : Type*} {n q : ℕ}
    {γ : Fin q → ℕ} {dt : ℝ}
    {F : (Fin n → ℝ) → (Fin q → ℝ) → (Fin n → ℝ)}
    {H : (Fin n → ℝ) → (Fin q → ℝ) → ((Σ j : Fin q, Fin (γ j)) → ℝ)}
    {β_m : (Fin n → ℝ) → Fin q → ℝ} {α_m : (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {β_θ₁ : P₁ → (Fin n → ℝ) → Fin q → ℝ} {α_θ₂ : P₂ → (Fin n → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {X : Measure (Fin n → ℝ)} [IsProbabilityMeasure X] {D : Set (Fin n → ℝ)}
    (hsupp : X.support = D) (hD : IsCompact D) (N : ℕ)
    (hF_cont : Continuous (fun p : (Fin n → ℝ) × (Fin q → ℝ) ↦ F p.1 p.2))
    (hH_cont : Continuous (fun p : (Fin n → ℝ) × (Fin q → ℝ) ↦ H p.1 p.2))
    (hβm_cont : Continuous β_m) (hαm_cont : Continuous α_m)
    {Θ : Set (P₁ × P₂)}
    (hβθ_cont : ∀ θ ∈ Θ, Continuous (β_θ₁ θ.1))
    (hαθ_cont : ∀ θ ∈ Θ, Continuous (α_θ₂ θ.2))
    {θstar : P₁ × P₂} (hθstar : θstar ∈ Θ)
    (hinv : ∀ x ∈ D, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
      x + F x (learnedController β_m α_m β_θ₁ α_θ₂ θstar x v) ∈ D)
    (heq : ∀ x ∈ D, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1,
      H x (learnedController β_m α_m β_θ₁ α_θ₂ θstar x v) = zohRefB γ dt *ᵥ v.ofLp) :
    θstar ∈ Θ ∧ IsMinOn (discreteRLObjective γ dt F H β_m α_m β_θ₁ α_θ₂ X N 0) Θ θstar := by
  refine ⟨hθstar, fun θ hθ ↦ ?_⟩
  have hint := integrable_discreteEpisodeReturn_of_zero_noise (dt := dt) hsupp hD N hF_cont hH_cont
    hβm_cont hαm_cont θ (hβθ_cont θ hθ) (hαθ_cont θ hθ)
  have hzero := discreteRLObjective_eq_zero_of_exact_zoh hsupp N hinv heq
  have hpos : (∫ _, (0 : ℝ) ∂(episodeMeasure X q N 0)) ≤
      discreteRLObjective γ dt F H β_m α_m β_θ₁ α_θ₂ X N 0 θ :=
    integral_mono_ae (integrable_zero _ _ _) hint (ae_of_all _ fun p ↦
      discreteEpisodeReturn_nonneg γ dt F H β_m α_m β_θ₁ α_θ₂ N θ p.1 p.2.1 p.2.2)
  rw [integral_zero] at hpos
  change discreteRLObjective γ dt F H β_m α_m β_θ₁ α_θ₂ X N 0 θstar ≤
    discreteRLObjective γ dt F H β_m α_m β_θ₁ α_θ₂ X N 0 θ
  rw [hzero]
  exact hpos

end DiscreteRLProblem

/-! ### 4. Concrete ZOH MIMO Witness -/

section Witness

/-- Nilpotency of the `(2, 2)` MIMO Brunovsky generator:
`(mimoBrunovskyA ![2, 2]) ^ 2 = 0`. -/
theorem mimoBrunovskyA_witness_sq :
    (mimoBrunovskyA ![2, 2]) ^ 2 = 0 := by
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  rw [sq, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun ⟨j, i⟩ _ ↦ ?_
  simp only [mimoBrunovskyA_apply]
  have hi₂ : i₂.1 < 2 := by fin_cases j₂ <;> exact i₂.2
  by_cases h1 : j₁ = j ∧ i₁.1 + 1 = i.1
  · have h2 : ¬ (j = j₂ ∧ i.1 + 1 = i₂.1) := by omega
    simp [h1, h2]
  · simp [h1]

private lemma exp_smul_of_sq_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M ^ 2 = 0) (t : ℝ) :
    NormedSpace.exp (t • M) = 1 + t • M := by
  rw [NormedSpace.exp_eq_tsum ℚ]
  dsimp only
  have hpow : ∀ k : ℕ, 2 ≤ k → (t • M) ^ k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_add, smul_pow, smul_pow, hM, smul_zero, mul_zero]
  have hsum : (∑' n : ℕ, ((Nat.factorial n : ℚ)⁻¹) • (t • M) ^ n) =
      ∑ n ∈ Finset.range 2, ((Nat.factorial n : ℚ)⁻¹) • (t • M) ^ n := by
    refine tsum_eq_sum fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    rw [hpow n hn, smul_zero]
  rw [hsum, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Closed-form ZOH state-transition matrix for `γ = ![2, 2]`:
`zohRefA ![2, 2] dt = 1 + dt • mimoBrunovskyA ![2, 2]`. -/
theorem zohRefA_witness (dt : ℝ) :
    zohRefA ![2, 2] dt = 1 + dt • mimoBrunovskyA ![2, 2] := by
  rw [zohRefA_def, Dynamics.zohStateMat_def]
  exact exp_smul_of_sq_eq_zero mimoBrunovskyA_witness_sq dt

/-- Closed-form ZOH input matrix for `γ = ![2, 2]`:
`zohRefB ![2, 2] dt = dt • B + (dt ^ 2 / 2) • (A * B)`. -/
theorem zohRefB_witness (dt : ℝ) :
    zohRefB ![2, 2] dt =
      dt • mimoBrunovskyB ![2, 2] +
        (dt ^ 2 / 2) • (mimoBrunovskyA ![2, 2] * mimoBrunovskyB ![2, 2]) := by
  let I₁ : Matrix (Σ j : Fin 2, Fin ((![2, 2] : Fin 2 → ℕ) j))
      (Σ j : Fin 2, Fin ((![2, 2] : Fin 2 → ℕ) j)) ℝ := 1
  let A := mimoBrunovskyA ![2, 2]
  let B := mimoBrunovskyB ![2, 2]
  have hint : IntervalIntegrable (fun τ : ℝ ↦ I₁ + τ • A) volume 0 dt :=
    (continuous_const.add (continuous_id.smul continuous_const)).intervalIntegrable 0 dt
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) dt,
      HasDerivAt (fun s : ℝ ↦ s • I₁ + (s ^ 2 / 2) • A) (I₁ + τ • A) τ := by
    intro τ _
    have h1 : HasDerivAt (fun s : ℝ ↦ s • I₁) I₁ τ := by
      simpa using (hasDerivAt_id τ).smul_const I₁
    have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) • A) (τ • A) τ := by
      have hs : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) τ τ := by
        simpa using ((hasDerivAt_pow 2 τ).div_const 2).congr_deriv (by ring)
      exact hs.smul_const A
    exact h1.add h2
  have hftc : (∫ τ in (0 : ℝ)..dt, NormedSpace.exp (τ • A)) =
      dt • I₁ + (dt ^ 2 / 2) • A := by
    have hcongr : (∫ τ in (0 : ℝ)..dt, NormedSpace.exp (τ • A)) =
        ∫ τ in (0 : ℝ)..dt, (I₁ + τ • A) :=
      intervalIntegral.integral_congr fun τ _ ↦
        exp_smul_of_sq_eq_zero mimoBrunovskyA_witness_sq τ
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp
  rw [zohRefB_eq_integral]
  change (∫ τ in (0 : ℝ)..dt, NormedSpace.exp (τ • A)) * B = _
  rw [hftc, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, show I₁ * B = B from Matrix.one_mul B]

private lemma sum_witness_idx (f : (Σ j : Fin 2, Fin ((![2, 2] : Fin 2 → ℕ) j)) → ℝ) :
    (∑ p, f p) = f ⟨0, ⟨0, by decide⟩⟩ + f ⟨0, ⟨1, by decide⟩⟩ +
      (f ⟨1, ⟨0, by decide⟩⟩ + f ⟨1, ⟨1, by decide⟩⟩) := by
  rw [Fintype.sum_sigma, Fin.sum_univ_two]
  congr 1
  · exact Fin.sum_univ_two _
  · exact Fin.sum_univ_two _

/-- Explicit nonzero entries (`1 / 2` and `1`) and vanishing off-diagonal entries of
`zohRefB ![2, 2] 1`. -/
theorem zohRefB_witness_one_entries :
    zohRefB ![2, 2] 1 ⟨0, ⟨0, by decide⟩⟩ 0 = 1 / 2 ∧
    zohRefB ![2, 2] 1 ⟨0, ⟨1, by decide⟩⟩ 0 = 1 ∧
    zohRefB ![2, 2] 1 ⟨1, ⟨0, by decide⟩⟩ 1 = 1 / 2 ∧
    zohRefB ![2, 2] 1 ⟨1, ⟨1, by decide⟩⟩ 1 = 1 ∧
    zohRefB ![2, 2] 1 ⟨0, ⟨0, by decide⟩⟩ 1 = 0 ∧
    zohRefB ![2, 2] 1 ⟨0, ⟨1, by decide⟩⟩ 1 = 0 ∧
    zohRefB ![2, 2] 1 ⟨1, ⟨0, by decide⟩⟩ 0 = 0 ∧
    zohRefB ![2, 2] 1 ⟨1, ⟨1, by decide⟩⟩ 0 = 0 := by
  rw [zohRefB_witness]
  simp only [one_pow, one_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, sum_witness_idx, mimoBrunovskyA_apply, mimoBrunovskyB_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Verification of `eq_add_zohPlantStepIntegral_of_hasDerivAt` on the nominal MIMO integrator
chain `(witnessNominalDrift, witnessNominalInput)` over `[0, 1]` with constant input
`u = ![1, 2]`. -/
theorem witnessZOH_plantIntegral :
    let u : Fin 2 → ℝ := ![1, 2]
    let x : ℝ → Fin 4 → ℝ := fun t ↦ ![t ^ 2 / 2, t, t ^ 2, 2 * t]
    ContinuousOn x (Set.Icc 0 1) ∧
    (∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt x (witnessNominalDrift (x τ) +
        ∑ i : Fin 2, u i • witnessNominalInput i (x τ)) τ) ∧
    x 1 = x 0 + zohPlantStepIntegral witnessNominalDrift witnessNominalInput x 0 1 u ∧
    x 1 = ![1 / 2, 1, 1, 2] := by
  intro u x
  have hcont : Continuous x := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> fun_prop
  have hderiv : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt x (witnessNominalDrift (x τ) +
        ∑ i : Fin 2, u i • witnessNominalInput i (x τ)) τ := by
    intro τ _
    have h0 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) τ τ := by
      simpa using ((hasDerivAt_pow 2 τ).div_const 2).congr_deriv (by ring)
    have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 τ := hasDerivAt_id τ
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * τ) τ := by
      simpa using hasDerivAt_pow 2 τ
    have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 τ := by
      simpa using (hasDerivAt_id τ).const_mul (2 : ℝ)
    have hpi : HasDerivAt x ![τ, 1, 2 * τ, 2] τ := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa [x] using h0
      · simpa [x] using h1
      · simpa [x] using h2
      · simpa [x] using h3
    refine hpi.congr_deriv ?_
    rw [Fin.sum_univ_two]
    ext k
    fin_cases k <;> simp [u, x, witnessNominalDrift_def, witnessNominalInput_def]
  have hrhs_cont : Continuous
      (fun τ ↦ witnessNominalDrift (x τ) + ∑ i : Fin 2, u i • witnessNominalInput i (x τ)) := by
    have heq :
        (fun τ ↦ witnessNominalDrift (x τ) + ∑ i : Fin 2, u i • witnessNominalInput i (x τ)) =
        fun τ ↦ ![τ, 1, 2 * τ, 2] := by
      ext τ k
      fin_cases k <;>
        simp [u, x, witnessNominalDrift_def, witnessNominalInput_def, Fin.sum_univ_two]
    rw [heq]
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> fun_prop
  have hx1 : x 1 = x 0 + zohPlantStepIntegral witnessNominalDrift witnessNominalInput x 0 1 u :=
    eq_add_zohPlantStepIntegral_of_hasDerivAt zero_le_one hcont.continuousOn hderiv
      (hrhs_cont.intervalIntegrable 0 1)
  have hx1_val : x 1 = ![1 / 2, 1, 1, 2] := by
    ext i
    fin_cases i <;> simp [x]
  exact ⟨hcont.continuousOn, hderiv, hx1, hx1_val⟩

/-- Verification of `mimoNormalOutputCoord_eq_zohRefStep_of_linearized`,
`zohOutputResidual_eq_zohRefB_of_linearized`, and `discretePointwiseLoss_eq_zero_of_linearized` on
the coupled MIMO plant `(witnessMimoDrift, witnessMimoInput,
witnessMimoOutput)` along the exact closed-loop trajectory
`x(t) = ![t, 1 - 4 * t ^ 2, 2 * t, 2 - t ^ 2]` over `[0, 1]`. -/
theorem witnessZOH_exact_trajectory :
    let x : ℝ → Fin 4 → ℝ := fun t ↦ ![t, 1 - 4 * t ^ 2, 2 * t, 2 - t ^ 2]
    let ξ : ℝ → (Σ j : Fin 2, Fin ((![2, 2] : Fin 2 → ℕ) j)) → ℝ :=
      fun τ ↦ mimoNormalOutputCoord
        witnessMimoDrift witnessMimoOutput ![2, 2] (x τ)
    (ξ 1 = zohRefA ![2, 2] 1 *ᵥ ξ 0 + zohRefB ![2, 2] 1 *ᵥ 0) ∧
    (zohOutputResidual ![2, 2] 1 (ξ 0) (ξ 1) = zohRefB ![2, 2] 1 *ᵥ 0) ∧
    (‖WithLp.toLp 2
      (zohRefB ![2, 2] 1 *ᵥ 0 - zohOutputResidual ![2, 2] 1 (ξ 0) (ξ 1))‖ ^ 2 = 0) ∧
    (ξ 0 ⟨0, ⟨0, by decide⟩⟩ = 0 ∧ ξ 0 ⟨0, ⟨1, by decide⟩⟩ = 1 ∧
      ξ 0 ⟨1, ⟨0, by decide⟩⟩ = 0 ∧ ξ 0 ⟨1, ⟨1, by decide⟩⟩ = 2) ∧
    (ξ 1 ⟨0, ⟨0, by decide⟩⟩ = 1 ∧ ξ 1 ⟨0, ⟨1, by decide⟩⟩ = 1 ∧
      ξ 1 ⟨1, ⟨0, by decide⟩⟩ = 2 ∧ ξ 1 ⟨1, ⟨1, by decide⟩⟩ = 2) := by
  intro x ξ
  have hx_cont : Continuous x := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> fun_prop
  have hx_deriv : ∀ τ ∈ Set.Ioo (0 : ℝ) (0 + 1),
      HasDerivAt x (witnessMimoDrift (x τ) + ∑ i : Fin 2,
        mimoFeedbackLinearizingInput witnessMimoDrift
          witnessMimoInput witnessMimoOutput ![2, 2] (x τ) 0 i •
          witnessMimoInput i (x τ)) τ := by
    intro τ _
    have h0 : HasDerivAt (fun s : ℝ ↦ s) 1 τ := hasDerivAt_id τ
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - 4 * s ^ 2) (-8 * τ) τ :=
      (((hasDerivAt_pow 2 τ).const_mul (4 : ℝ)).const_sub 1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 τ := by
      simpa using (hasDerivAt_id τ).const_mul (2 : ℝ)
    have h3 : HasDerivAt (fun s : ℝ ↦ 2 - s ^ 2) (-2 * τ) τ := by
      simpa [mul_comm] using HasDerivAt.const_sub (2 : ℝ) (hasDerivAt_pow 2 τ)
    have hpi : HasDerivAt x ![1, -8 * τ, 2, -2 * τ] τ := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa [x] using h0
      · simpa [x] using h1
      · simpa [x] using h2
      · simpa [x] using h3
    refine hpi.congr_deriv ?_
    rw [Fin.sum_univ_two, witnessMimo_linearizes.2.1]
    ext k
    fin_cases k <;> simp [x, witnessMimoDrift_def, witnessMimoInput_def] <;> ring
  have hstep := mimoNormalOutputCoord_eq_zohRefStep_of_linearized (t₀ := 0) (dt := 1) (v_k := 0)
    witnessMimo_hasVectorRelativeDegreeOn
    witnessMimoDrift_contDiff witnessMimoOutput_contDiff
    zero_le_one hx_cont.continuousOn (fun _ _ ↦ Set.mem_univ _) hx_deriv
  have hres := zohOutputResidual_eq_zohRefB_of_linearized (t₀ := 0) (dt := 1) (v_k := 0)
    witnessMimo_hasVectorRelativeDegreeOn
    witnessMimoDrift_contDiff witnessMimoOutput_contDiff
    zero_le_one hx_cont.continuousOn (fun _ _ ↦ Set.mem_univ _) hx_deriv
  have hloss := discretePointwiseLoss_eq_zero_of_linearized (t₀ := 0) (dt := 1) (v_k := 0)
    witnessMimo_hasVectorRelativeDegreeOn
    witnessMimoDrift_contDiff witnessMimoOutput_contDiff
    zero_le_one hx_cont.continuousOn (fun _ _ ↦ Set.mem_univ _) hx_deriv
  have hnorm0 := witnessMimo_linearizes.1 (x 0)
  have hnorm1 := witnessMimo_linearizes.1 (x 1)
  have hξ0 : ξ 0 ⟨0, ⟨0, by decide⟩⟩ = 0 ∧ ξ 0 ⟨0, ⟨1, by decide⟩⟩ = 1 ∧
      ξ 0 ⟨1, ⟨0, by decide⟩⟩ = 0 ∧ ξ 0 ⟨1, ⟨1, by decide⟩⟩ = 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [ξ, x] using hnorm0.1
    · simpa [ξ, x] using hnorm0.2.1
    · simpa [ξ, x] using hnorm0.2.2.1
    · simpa [ξ, x] using hnorm0.2.2.2
  have hξ1 : ξ 1 ⟨0, ⟨0, by decide⟩⟩ = 1 ∧ ξ 1 ⟨0, ⟨1, by decide⟩⟩ = 1 ∧
      ξ 1 ⟨1, ⟨0, by decide⟩⟩ = 2 ∧ ξ 1 ⟨1, ⟨1, by decide⟩⟩ = 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [ξ, x] using hnorm1.1
    · rw [show ξ 1 ⟨0, ⟨1, by decide⟩⟩ = x 1 1 + x 1 2 ^ 2 from hnorm1.2.1]
      simp [x]
      norm_num
    · simpa [ξ, x] using hnorm1.2.2.1
    · rw [show ξ 1 ⟨1, ⟨1, by decide⟩⟩ = x 1 3 + x 1 0 ^ 2 from hnorm1.2.2.2]
      simp [x]
  simpa only [zero_add] using And.intro hstep (And.intro hres (And.intro hloss (And.intro hξ0 hξ1)))

/-- Joint non-vacuous witness instantiating `discreteRLObjective_eq_zero_of_exact_zoh`,
`isMinOn_discreteRLObjective_of_exact_zoh`, and `integrable_discreteEpisodeReturn_of_zero_noise` on
the coupled MIMO system with `γ = ![2, 2]`, `dt = 1`, `N = 2`, `witnessBoxD`, `witnessStateMeasure`,
contractive step `F x _ = (-1 / 2) • x`, and the affine `zohRefB`-weighted output-derivative map
`H x u = zohRefB ![2, 2] 1 *ᵥ (b_p(x) + A_p(x) u)` (matching the cancellation condition, rather
than the nonlinear ZOH integral of `witnessMimoDrift`). -/
theorem witnessZOH_discreteRL_minimizer :
    let β_m := linearizingBeta witnessNominalDrift witnessNominalInput
      witnessMimoOutput ![2, 2]
    let α_m := linearizingAlpha witnessNominalDrift witnessNominalInput
      witnessMimoOutput ![2, 2]
    let F : (Fin 4 → ℝ) → (Fin 2 → ℝ) → (Fin 4 → ℝ) := fun x _ ↦ (-(1 / 2 : ℝ)) • x
    let H : (Fin 4 → ℝ) → (Fin 2 → ℝ) →
        ((Σ j : Fin 2, Fin ((![2, 2] : Fin 2 → ℕ) j)) → ℝ) :=
      fun x u ↦ zohRefB ![2, 2] 1 *ᵥ
        (mimoNormalDrift witnessMimoDrift witnessMimoOutput ![2, 2] x +
          mimoDecouplingMatrix witnessMimoDrift witnessMimoInput
            witnessMimoOutput ![2, 2] x *ᵥ u)
    let J : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → ℝ :=
      discreteRLObjective ![2, 2] 1 F H β_m α_m
        (linParamBeta witnessBetaBasis) (linParamAlpha witnessAlphaBasis) witnessStateMeasure 2 0
    let θstar : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
      (paramTheta1 witnessThetaStar, paramTheta2 witnessThetaStar)
    J θstar = 0 ∧
    IsMinOn J Set.univ θstar ∧
    ∀ θ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      Integrable (fun p : (Fin 4 → ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → Fin 2 → ℝ) ↦
        discreteEpisodeReturn ![2, 2] 1 F H β_m α_m
          (linParamBeta witnessBetaBasis) (linParamAlpha witnessAlphaBasis) 2 θ p.1 p.2.1 p.2.2)
        (episodeMeasure witnessStateMeasure 2 2 0) := by
  intro β_m α_m F H J θstar
  have hprob : IsProbabilityMeasure witnessStateMeasure := witnessStateMeasure_isProbability
  have hD : IsCompact witnessBoxD := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hinv : ∀ x ∈ witnessBoxD, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      x + F x (learnedController β_m α_m
        (linParamBeta witnessBetaBasis) (linParamAlpha witnessAlphaBasis) θstar x v) ∈
        witnessBoxD := by
    intro x hx v _ i _
    have hxi : x i ∈ Set.Icc (-1 : ℝ) 1 := hx i (Set.mem_univ i)
    have hval : (x + F x (learnedController β_m α_m
        (linParamBeta witnessBetaBasis) (linParamAlpha witnessAlphaBasis) θstar x v)) i =
        (1 / 2 : ℝ) * x i := by
      simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hval]
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  have hβm_zero : β_m = 0 := by
    funext x
    dsimp only [β_m]
    rw [linearizingBeta_def, witnessNominal_normalDrift, neg_zero, Matrix.mulVec_zero]
    rfl
  have hαm_one : α_m = fun _ ↦ 1 := by
    funext x
    dsimp only [α_m]
    rw [linearizingAlpha_def, witnessNominal_decouplingMatrix, inv_one]
  have heq : ∀ x ∈ witnessBoxD, ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      H x (learnedController β_m α_m
        (linParamBeta witnessBetaBasis) (linParamAlpha witnessAlphaBasis) θstar x v) =
        zohRefB ![2, 2] 1 *ᵥ v.ofLp := by
    intro x _ v _
    have hctrl : learnedController β_m α_m
        (linParamBeta witnessBetaBasis) (linParamAlpha witnessAlphaBasis) θstar x v =
        mimoFeedbackLinearizingInput witnessMimoDrift
          witnessMimoInput witnessMimoOutput ![2, 2] x v.ofLp := by
      rw [witnessMimo_linearizes.2.1 x v.ofLp, learnedController_def,
        hβm_zero, hαm_one, linParamBeta_def, linParamAlpha_def]
      ext j
      fin_cases j
      · simp [θstar, witnessThetaStar_def, witnessBetaBasis_def, witnessAlphaBasis_def,
          Matrix.mulVec, dotProduct]
      · simp [θstar, witnessThetaStar_def, witnessBetaBasis_def, witnessAlphaBasis_def,
          Matrix.mulVec, dotProduct]
        ring
    have hdet : (mimoDecouplingMatrix witnessMimoDrift witnessMimoInput
        witnessMimoOutput ![2, 2] x).det ≠ 0 :=
      witnessMimo_hasVectorRelativeDegreeOn.decoupling_det_ne_zero (Set.mem_univ x)
    dsimp only [H]
    rw [hctrl, mimoFeedbackLinearizingInput_identity hdet]
  have hF_cont : Continuous (fun p : (Fin 4 → ℝ) × (Fin 2 → ℝ) ↦ F p.1 p.2) :=
    (continuous_const (y := (-(1 / 2 : ℝ)))).smul continuous_fst
  have hbp_cont : Continuous
      (mimoNormalDrift witnessMimoDrift witnessMimoOutput ![2, 2]) :=
    continuousOn_univ.mp
      (continuousOn_mimoNormalDrift witnessMimoDrift_contDiff
        witnessMimoOutput_contDiff Set.univ ![2, 2])
  have hAp_cont : Continuous (mimoDecouplingMatrix witnessMimoDrift
      witnessMimoInput witnessMimoOutput ![2, 2]) := by
    rw [show mimoDecouplingMatrix witnessMimoDrift
        witnessMimoInput witnessMimoOutput ![2, 2] =
        fun x ↦ !![1, 0; x 0, 1] from funext witnessMimo_decouplingMatrix]
    refine continuous_matrix fun j i ↦ ?_
    fin_cases j <;> fin_cases i <;>
      first | exact continuous_const | exact continuous_apply 0
  have hH_cont : Continuous (fun p : (Fin 4 → ℝ) × (Fin 2 → ℝ) ↦ H p.1 p.2) := by
    dsimp only [H]
    refine continuous_pi fun idx ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul ?_
    have hbp_j : Continuous (fun p : (Fin 4 → ℝ) × (Fin 2 → ℝ) ↦
        mimoNormalDrift witnessMimoDrift witnessMimoOutput ![2, 2]
          p.1 j) :=
      (continuous_apply j).comp (hbp_cont.comp continuous_fst)
    have hAp_j : Continuous (fun p : (Fin 4 → ℝ) × (Fin 2 → ℝ) ↦
        (mimoDecouplingMatrix witnessMimoDrift witnessMimoInput
          witnessMimoOutput ![2, 2] p.1 *ᵥ p.2) j) := by
      simp only [Matrix.mulVec, dotProduct]
      refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
      exact ((hAp_cont.matrix_elem j i).comp continuous_fst).mul
        ((continuous_apply i).comp continuous_snd)
    exact hbp_j.add hAp_j
  have hβm_cont : Continuous β_m := by rw [hβm_zero]; exact continuous_const
  have hαm_cont : Continuous α_m := by rw [hαm_one]; exact continuous_const
  have hβ_cont : ∀ k : Fin 1, Continuous (witnessBetaBasis k) := fun k ↦ by
    refine continuous_pi fun j ↦ ?_
    simp only [witnessBetaBasis_def]
    fin_cases j
    · exact (continuous_const.mul (continuous_apply 2)).mul
        ((continuous_apply 3).add ((continuous_apply 0).pow 2))
    · exact (((continuous_const.mul (continuous_apply 0)).mul (continuous_apply 2)).mul
        ((continuous_apply 3).add ((continuous_apply 0).pow 2))).sub
        ((continuous_const.mul (continuous_apply 0)).mul
          ((continuous_apply 1).add ((continuous_apply 2).pow 2)))
  have hα_cont : ∀ k : Fin 1, Continuous (witnessAlphaBasis k) := fun k ↦ by
    refine continuous_matrix fun j i ↦ ?_
    simp only [witnessAlphaBasis_def]
    fin_cases j <;> fin_cases i <;>
      first | exact continuous_const | exact (continuous_apply 0).neg
  have hβ_lin_cont : ∀ θ₁ : EuclideanSpace ℝ (Fin 1),
      Continuous (linParamBeta witnessBetaBasis θ₁) := fun _ ↦ by
    refine continuous_pi fun j ↦ ?_
    simp only [linParamBeta_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact continuous_finsetSum Finset.univ fun k _ ↦
      continuous_const.mul ((continuous_apply j).comp (hβ_cont k))
  have hα_lin_cont : ∀ θ₂ : EuclideanSpace ℝ (Fin 1),
      Continuous (linParamAlpha witnessAlphaBasis θ₂) := fun _ ↦ by
    refine continuous_matrix fun j i ↦ ?_
    simp only [linParamAlpha_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_finsetSum Finset.univ fun k _ ↦
      continuous_const.mul ((hα_cont k).matrix_elem j i)
  have hzero := discreteRLObjective_eq_zero_of_exact_zoh witnessStateMeasure_support 2 hinv heq
  have hmin := (isMinOn_discreteRLObjective_of_exact_zoh (Θ := Set.univ)
    witnessStateMeasure_support hD 2 hF_cont hH_cont hβm_cont hαm_cont
    (fun θ _ ↦ hβ_lin_cont θ.1) (fun θ _ ↦ hα_lin_cont θ.2) trivial hinv heq).2
  refine ⟨hzero, hmin, fun θ ↦ ?_⟩
  exact integrable_discreteEpisodeReturn_of_zero_noise witnessStateMeasure_support hD 2
    hF_cont hH_cont hβm_cont hαm_cont θ (hβ_lin_cont θ.1) (hα_lin_cont θ.2)

end Witness

end Papers.arxiv_1910_13272
