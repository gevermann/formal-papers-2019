module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rosario Maggistro and Marta Zoppello,
"Optimal motion of a scallop: some case studies", arXiv:1903.00557 (v1),
https://arxiv.org/abs/1903.00557. Original paper copyright (c) 2019 Rosario Maggistro and
Marta Zoppello, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_1903_00557.LinearQuadraticApprox
public import Papers.arxiv_1903_00557.Model

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Thermostatic Hysteresis System and Minimum-Time Optimal Control

Formalization of Section II.B (`\label{control_syst_scallop_hyst}`) and Section III
(`\label{Sec:Minimum_time}`) of Maggistro and Zoppello (`arXiv:1903.00557v1`):

1. **Thermostatic hysteresis switching law (`\label{control_syst_scallop_hyst}`)**: Visintin's
   binary delayed relay `delayedRelay` / `symmetricRelay` coupled to the two-regime scallop
   swimmer velocity `scallopSwitchedVel`, threshold-switching dynamics along continuous valve
   strokes, and the one-switching displacement identity for thermostatic trajectories.
2. **Minimum-time subproblems `(P1)` and `(P2)` (`\label{H1}`–`\label{control2}`)**: Pontryagin
   Hamiltonian minimization for $H(p, u) = 1 + p u$ on $[-\varepsilon, \varepsilon]$, explicit
   bang-bang optimal controls, switching times $t_1 = |\theta_0 - \theta_1| / \varepsilon$,
   $t_2 = |\theta_0 - \theta_1| / \varepsilon$, total minimum horizon
   $t_f = 2 |\theta_0 - \theta_1| / \varepsilon$, and global optimality among $L^1$ controls.
3. **Non-existence of a continuous optimal control (`Proposition 1`, `\label{NoExist}`)**: proof
   that every continuous control with $u(0) = u(t_f) = u_0$ realizing a nontrivial switching
   angle $\theta_1 \ne \theta_0$ has strictly larger duration
   $t_f > 2 |\theta_0 - \theta_1| / \varepsilon$, while the infimum over continuous admissible
   controls equals $2 |\theta_0 - \theta_1| / \varepsilon$ and is therefore not attained.
4. **Continuous piecewise-linear approximation (`\label{u_k}`–`\label{t_k}`, `Proposition 2`
   `\label{convtraiett}`)**: exact Case 1 piecewise-linear formulas, two-phase continuous
   approximations $(u_k, \theta_k)$ satisfying $u_k(0) = u_k(t_{f_k}) = u_0$, $L^1([0, t_f])$
   control convergence, horizon convergence $t_{f_k} \to t_f$, and uniform trajectory convergence
   $\theta_k \to \theta$ in $L^\infty([0, t_f])$.

## Main declarations

* `Papers.arxiv_1903_00557.delayedRelay`, `Papers.arxiv_1903_00557.symmetricRelay`,
  `Papers.arxiv_1903_00557.scallopThermostaticMode`,
  `Papers.«arxiv-1903.00557».scallopThermostaticVel`,
  `Papers.«arxiv-1903.00557».IsScallopThermostaticTrajectory`,
  `Papers.«arxiv-1903.00557».scallopThermostaticMode_eq_true_on_Icc_of_abs_lt`,
  `Papers.«arxiv-1903.00557».scallopThermostaticMode_eq_false_on_Icc_of_hit_neg_eps`,
  `Papers.«arxiv-1903.00557».scallopOneSwitchDisp_eq_of_isScallopThermostaticTrajectory`:
  thermostatic hysteresis dynamics and one-switching displacement reduction.
* `Papers.«arxiv-1903.00557».minTimeHamiltonian`,
  `Papers.«arxiv-1903.00557».isMinOn_minTimeHamiltonian_right`,
  `Papers.«arxiv-1903.00557».isMinOn_minTimeHamiltonian_left`,
  `Papers.«arxiv-1903.00557».IsMinTimeSubproblemAdmissible`,
  `Papers.«arxiv-1903.00557».minTimeControl1`, `Papers.«arxiv-1903.00557».minTimeState1`,
  `Papers.«arxiv-1903.00557».minTimeDuration1`,
  `Papers.«arxiv-1903.00557».minTimeControl2`, `Papers.«arxiv-1903.00557».minTimeState2`,
  `Papers.«arxiv-1903.00557».minTimeDuration2`, `Papers.«arxiv-1903.00557».minTimeTotalDuration`,
  `Papers.«arxiv-1903.00557».minTimeSubproblem1_optimal`,
  `Papers.«arxiv-1903.00557».minTimeSubproblem2_optimal`,
  `Papers.«arxiv-1903.00557».minTimeTwoPhase_optimal`: Pontryagin Hamiltonian minimization and
  global minimum-time optimality for `(P1)`, `(P2)`, and two-phase strokes.
* `Papers.«arxiv-1903.00557».IsContinuousMinTimeAdmissible`,
  `Papers.«arxiv-1903.00557».minTimeTotalDuration_lt_of_isContinuousMinTimeAdmissible`,
  `Papers.«arxiv-1903.00557».no_continuous_minTime_optimal_control`: `Proposition 1`
  (`\label{NoExist}`) proving non-attainment of the continuous minimum-time infimum.
* `Papers.«arxiv-1903.00557».paperMinTimeStep1`, `Papers.«arxiv-1903.00557».paperMinTimeStep2`,
  `Papers.«arxiv-1903.00557».paperMinTimeFinalTime`,
  `Papers.«arxiv-1903.00557».paperMinTimeControl1`, `Papers.«arxiv-1903.00557».paperMinTimeState1`,
  `Papers.«arxiv-1903.00557».minTimeApproxFinalTime`,
  `Papers.«arxiv-1903.00557».minTimeApproxSwitchTime`,
  `Papers.«arxiv-1903.00557».minTimeApproxControl`,
  `Papers.«arxiv-1903.00557».minTimeApproxState`,
  `Papers.«arxiv-1903.00557».minTimeApprox_converges`: explicit piecewise-linear approximations
  and `Proposition 2` (`\label{convtraiett}`) uniform trajectory convergence.

## Source correspondence

* `IEEEletters2.tex` (`arXiv:1903.00557v1`):
  - Section II.B, eq. (4) (`\label{control_syst_scallop_hyst}`, lines 227–235):
    `scallopThermostaticMode`, `scallopThermostaticVel`, `IsScallopThermostaticTrajectory`,
    `scallopOneSwitchDisp_eq_of_isScallopThermostaticTrajectory`.
  - Section III, eq. (5) (`\label{Initial}`, lines 247–259) & `Proposition 1` (`\label{NoExist}`,
    lines 264–272): `IsContinuousMinTimeAdmissible`,
    `minTimeTotalDuration_lt_of_isContinuousMinTimeAdmissible`,
    `no_continuous_minTime_optimal_control`.
  - Section III, eq. (6) (`\label{Initial2}`, lines 277–288), `(P1)` & `(P2)` (lines 296–313),
    eq. (7)–(10) (`\label{H1}`, `\label{PMP}`, `\label{control1}`, `\label{optimalt1}`,
    `\label{control2}`, lines 317–406): `minTimeHamiltonian`, `minTimeControl1`, `minTimeState1`,
    `minTimeDuration1`, `minTimeControl2`, `minTimeState2`, `minTimeDuration2`,
    `minTimeTotalDuration`, `minTimeSubproblem1_optimal`, `minTimeSubproblem2_optimal`,
    `minTimeTwoPhase_optimal`.
  - Section III, eq. (11)–(13) (`\label{u_k}`, `\label{theta_k}`, `\label{t_k}`, lines 421–478) &
    `Proposition 2` (`\label{convtraiett}`, lines 542–562): `paperMinTimeStep1`,
    `paperMinTimeStep2`, `paperMinTimeFinalTime`, `paperMinTimeControl1`, `paperMinTimeState1`,
    `minTimeApproxFinalTime`, `minTimeApproxSwitchTime`, `minTimeApproxControl`,
    `minTimeApproxState`, `minTimeApprox_converges`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_1903_00557

/-! ### 1. Thermostatic hysteresis switching law and controlled scallop ODE -/

section DelayedRelay

open Classical in
/-- Visintin's binary delayed relay operator $h_{\alpha,\beta}[u, w_0](t)$ with lower threshold
`α`, upper threshold `β`, and initial state `w₀ : Bool` (`false` = lower branch, `true` = upper
branch). At time `t`, if `u t ≤ α` it outputs `false`; else if `β ≤ u t` it outputs `true`;
otherwise it inspects the threshold-hitting sets $S_\downarrow(t) = \{s \in [0, t] \mid u(s) \le
\alpha\}$ and $S_\uparrow(t) = \{s \in [0, t] \mid \beta \le u(s)\}$, staying at `w₀` if both are
empty and otherwise selecting the branch with the later supremum hitting time. -/
noncomputable def delayedRelay (α β : ℝ) (w₀ : Bool) (u : ℝ → ℝ) (t : ℝ) : Bool :=
  if u t ≤ α then false
  else if β ≤ u t then true
  else if ({s ∈ Icc 0 t | u s ≤ α}).Nonempty then
    if ({s ∈ Icc 0 t | β ≤ u s}).Nonempty then
      if sSup {s ∈ Icc 0 t | u s ≤ α} < sSup {s ∈ Icc 0 t | β ≤ u s} then true
      else if sSup {s ∈ Icc 0 t | β ≤ u s} < sSup {s ∈ Icc 0 t | u s ≤ α} then false
      else w₀
    else false
  else if ({s ∈ Icc 0 t | β ≤ u s}).Nonempty then true
  else w₀

open Classical in
lemma delayedRelay_def (α β : ℝ) (w₀ : Bool) (u : ℝ → ℝ) :
    delayedRelay α β w₀ u = fun t ↦
      if u t ≤ α then false
      else if β ≤ u t then true
      else if ({s ∈ Icc 0 t | u s ≤ α}).Nonempty then
        if ({s ∈ Icc 0 t | β ≤ u s}).Nonempty then
          if sSup {s ∈ Icc 0 t | u s ≤ α} < sSup {s ∈ Icc 0 t | β ≤ u s} then true
          else if sSup {s ∈ Icc 0 t | β ≤ u s} < sSup {s ∈ Icc 0 t | u s ≤ α} then false
          else w₀
        else false
      else if ({s ∈ Icc 0 t | β ≤ u s}).Nonempty then true
      else w₀ := rfl

/-- Symmetric binary delayed relay $h_\varepsilon[u, w_0](t) = h_{-\varepsilon,\varepsilon}[u,
w_0](t)$ with thresholds $-\varepsilon$ and $+\varepsilon$. -/
noncomputable def symmetricRelay (ε : ℝ) (w₀ : Bool) (u : ℝ → ℝ) (t : ℝ) : Bool :=
  delayedRelay (-ε) ε w₀ u t

lemma symmetricRelay_def (ε : ℝ) (w₀ : Bool) (u : ℝ → ℝ) :
    symmetricRelay ε w₀ u = delayedRelay (-ε) ε w₀ u := rfl

@[simp, grind =]
lemma symmetricRelay_apply (ε : ℝ) (w₀ : Bool) (u : ℝ → ℝ) (t : ℝ) :
    symmetricRelay ε w₀ u t = delayedRelay (-ε) ε w₀ u t := rfl

lemma symmetricRelay_zero_of_abs_lt {ε : ℝ} {w₀ : Bool} {u : ℝ → ℝ}
    (h0 : |u 0| < ε) : symmetricRelay ε w₀ u 0 = w₀ := by
  classical
  have hlt : -ε < u 0 ∧ u 0 < ε := abs_lt.mp h0
  have h1 : ¬ u 0 ≤ -ε := not_le.mpr hlt.1
  have h2 : ¬ ε ≤ u 0 := not_le.mpr hlt.2
  have hlo : ¬ ({s ∈ Icc (0 : ℝ) 0 | u s ≤ -ε}).Nonempty := by
    rintro ⟨s, hs, hle⟩
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    exact h1 (hs0 ▸ hle)
  have hhi : ¬ ({s ∈ Icc (0 : ℝ) 0 | ε ≤ u s}).Nonempty := by
    rintro ⟨s, hs, hle⟩
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    exact h2 (hs0 ▸ hle)
  rw [symmetricRelay_apply, delayedRelay]
  simp only [h1, h2, hlo, hhi, ↓reduceIte]

lemma symmetricRelay_eq_of_abs_lt_on_Ioc {ε t : ℝ} {w₀ : Bool} {u : ℝ → ℝ}
    (ht : 0 ≤ t) (hdead : ∀ s ∈ Ioc 0 t, |u s| < ε) :
    symmetricRelay ε w₀ u t = symmetricRelay ε w₀ u 0 := by
  classical
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  · have ht_abs : |u t| < ε := hdead t ⟨ht_pos, le_rfl⟩
    have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg _) ht_abs
    have ht_lt : -ε < u t ∧ u t < ε := abs_lt.mp ht_abs
    have ht1 : ¬ u t ≤ -ε := not_le.mpr ht_lt.1
    have ht2 : ¬ ε ≤ u t := not_le.mpr ht_lt.2
    have hlo_iff : ({s ∈ Icc 0 t | u s ≤ -ε}).Nonempty ↔ u 0 ≤ -ε := by
      constructor
      · rintro ⟨s, hs, hle⟩
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · exact hle
        · exact False.elim ((not_le.mpr (abs_lt.mp (hdead s ⟨hs_pos, hs.2⟩)).1) hle)
      · intro h0; exact ⟨0, ⟨le_rfl, ht⟩, h0⟩
    have hhi_iff : ({s ∈ Icc 0 t | ε ≤ u s}).Nonempty ↔ ε ≤ u 0 := by
      constructor
      · rintro ⟨s, hs, hle⟩
        rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
        · exact hle
        · exact False.elim ((not_le.mpr (abs_lt.mp (hdead s ⟨hs_pos, hs.2⟩)).2) hle)
      · intro h0; exact ⟨0, ⟨le_rfl, ht⟩, h0⟩
    have hlo0_iff : ({s ∈ Icc (0 : ℝ) 0 | u s ≤ -ε}).Nonempty ↔ u 0 ≤ -ε := by
      constructor
      · rintro ⟨s, hs, hle⟩
        have hs0 : s = 0 := le_antisymm hs.2 hs.1
        exact hs0 ▸ hle
      · intro h0; exact ⟨0, ⟨le_rfl, le_rfl⟩, h0⟩
    have hhi0_iff : ({s ∈ Icc (0 : ℝ) 0 | ε ≤ u s}).Nonempty ↔ ε ≤ u 0 := by
      constructor
      · rintro ⟨s, hs, hle⟩
        have hs0 : s = 0 := le_antisymm hs.2 hs.1
        exact hs0 ▸ hle
      · intro h0; exact ⟨0, ⟨le_rfl, le_rfl⟩, h0⟩
    rw [symmetricRelay_apply, symmetricRelay_apply]
    unfold delayedRelay
    simp only [ht1, ht2, hlo_iff, hhi_iff, hlo0_iff, hhi0_iff, ↓reduceIte]
    by_cases h0lo : u 0 ≤ -ε
    · have h0hi : ¬ ε ≤ u 0 := by linarith
      simp only [h0lo, h0hi, ↓reduceIte]
    · by_cases h0hi : ε ≤ u 0
      · simp only [h0lo, h0hi, ↓reduceIte]
      · simp only [h0lo, h0hi, ↓reduceIte]

end DelayedRelay

section ThermostaticSystem

/-- Active fluid regime $w(t) = h_\varepsilon[u](t) \in \{\mathrm{false}, \mathrm{true}\}$
(`false` = viscous regime $1$, `true` = ideal regime $2$) governed by Visintin's symmetric
delayed relay with threshold $\varepsilon > 0$. -/
noncomputable def scallopThermostaticMode (ε : ℝ) (w₀ : Bool) (u : ℝ → ℝ) (t : ℝ) : Bool :=
  symmetricRelay ε w₀ u t

lemma scallopThermostaticMode_def (ε : ℝ) (w₀ : Bool) (u : ℝ → ℝ) :
    scallopThermostaticMode ε w₀ u = symmetricRelay ε w₀ u := rfl

@[simp, grind =]
lemma scallopThermostaticMode_apply (ε : ℝ) (w₀ : Bool) (u : ℝ → ℝ) (t : ℝ) :
    scallopThermostaticMode ε w₀ u t = symmetricRelay ε w₀ u t := rfl

/-- Velocity profile $V_{w(t)}(\theta)$ along the thermostatic hysteresis mode $w(t) =
h_\varepsilon[u](t)$. -/
noncomputable def scallopThermostaticVel (a ξ η m m₁₁ m₂₂ ε : ℝ) (w₀ : Bool) (u : ℝ → ℝ)
    (t θ : ℝ) : ℝ :=
  scallopSwitchedVel a ξ η m m₁₁ m₂₂ (scallopThermostaticMode ε w₀ u t) θ

lemma scallopThermostaticVel_def (a ξ η m m₁₁ m₂₂ ε : ℝ) (w₀ : Bool) (u : ℝ → ℝ) :
    scallopThermostaticVel a ξ η m m₁₁ m₂₂ ε w₀ u = fun t θ ↦
      scallopSwitchedVel a ξ η m m₁₁ m₂₂ (scallopThermostaticMode ε w₀ u t) θ := rfl

@[simp, grind =]
lemma scallopThermostaticVel_apply (a ξ η m m₁₁ m₂₂ ε : ℝ) (w₀ : Bool) (u : ℝ → ℝ) (t θ : ℝ) :
    scallopThermostaticVel a ξ η m m₁₁ m₂₂ ε w₀ u t θ =
      scallopSwitchedVel a ξ η m m₁₁ m₂₂ (scallopThermostaticMode ε w₀ u t) θ := rfl

/-- Carathéodory trajectory predicate for the thermostatic scallop system
$\dot{x} = V_{w(t)}(\theta) u(t)$, $\dot{\theta} = u(t)$, $w(t) = h_\varepsilon[u](t)$ on $[0, t_f]$
with boundary states $(x_0, \theta_0)$ and $(x_f, \theta_0)$. -/
def IsScallopThermostaticTrajectory (a ξ η m m₁₁ m₂₂ ε x₀ x_f θ₀ : ℝ) (w₀ : Bool) (tf : ℝ)
    (x θ u : ℝ → ℝ) : Prop :=
  0 ≤ tf ∧ IntervalIntegrable u volume 0 tf ∧
    (∀ t ∈ Icc 0 tf, θ t = θ₀ + ∫ s in (0 : ℝ)..t, u s) ∧
    (∀ t ∈ Icc 0 tf, x t =
      x₀ + ∫ s in (0 : ℝ)..t, scallopThermostaticVel a ξ η m m₁₁ m₂₂ ε w₀ u s (θ s) * u s) ∧
    x tf = x_f ∧ θ tf = θ₀

lemma isScallopThermostaticTrajectory_def (a ξ η m m₁₁ m₂₂ ε x₀ x_f θ₀ : ℝ) (w₀ : Bool) (tf : ℝ)
    (x θ u : ℝ → ℝ) :
    IsScallopThermostaticTrajectory a ξ η m m₁₁ m₂₂ ε x₀ x_f θ₀ w₀ tf x θ u =
      (0 ≤ tf ∧ IntervalIntegrable u volume 0 tf ∧
        (∀ t ∈ Icc 0 tf, θ t = θ₀ + ∫ s in (0 : ℝ)..t, u s) ∧
        (∀ t ∈ Icc 0 tf, x t =
          x₀ + ∫ s in (0 : ℝ)..t, scallopThermostaticVel a ξ η m m₁₁ m₂₂ ε w₀ u s (θ s) * u s) ∧
        x tf = x_f ∧ θ tf = θ₀) := rfl

@[simp, grind =]
lemma isScallopThermostaticTrajectory_iff {a ξ η m m₁₁ m₂₂ ε x₀ x_f θ₀ : ℝ} {w₀ : Bool} {tf : ℝ}
    {x θ u : ℝ → ℝ} :
    IsScallopThermostaticTrajectory a ξ η m m₁₁ m₂₂ ε x₀ x_f θ₀ w₀ tf x θ u ↔
      0 ≤ tf ∧ IntervalIntegrable u volume 0 tf ∧
        (∀ t ∈ Icc 0 tf, θ t = θ₀ + ∫ s in (0 : ℝ)..t, u s) ∧
        (∀ t ∈ Icc 0 tf, x t =
          x₀ + ∫ s in (0 : ℝ)..t, scallopThermostaticVel a ξ η m m₁₁ m₂₂ ε w₀ u s (θ s) * u s) ∧
        x tf = x_f ∧ θ tf = θ₀ := Iff.rfl

/-- Starting in the ideal regime (`w₀ = true`) with `u 0 ∈ (-ε, ε)`, as long as `|u s| < ε` on
`(0, t₁]`, the thermostatic relay remains in the ideal regime (`true`) throughout `[0, t₁]`. -/
theorem scallopThermostaticMode_eq_true_on_Icc_of_abs_lt {ε t₁ : ℝ} {u : ℝ → ℝ}
    (hu₀ : u 0 ∈ Ioo (-ε) ε) (hdead : ∀ s ∈ Ioc 0 t₁, |u s| < ε) :
    ∀ t ∈ Icc 0 t₁, scallopThermostaticMode ε true u t = true := by
  have h0 : symmetricRelay ε true u 0 = true :=
    symmetricRelay_zero_of_abs_lt (abs_lt.mpr hu₀)
  intro t ht
  rw [scallopThermostaticMode_apply]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact h0
  · rw [symmetricRelay_eq_of_abs_lt_on_Ioc ht.1 (fun s hs ↦ hdead s ⟨hs.1, hs.2.trans ht.2⟩), h0]

/-- Once the input reaches the lower threshold `u t₁ ≤ -ε` at `t₁ ≥ 0` and stays strictly below
`ε` on `[0, tf]`, the thermostatic relay switches to and remains in the viscous regime (`false`)
for all `t ∈ [t₁, tf]`. -/
theorem scallopThermostaticMode_eq_false_on_Icc_of_hit_neg_eps {ε t₁ tf : ℝ} {u : ℝ → ℝ}
    (hε : 0 < ε) (ht₁ : 0 ≤ t₁) (hhit : u t₁ ≤ -ε)
    (hupper : ∀ s ∈ Icc 0 tf, u s < ε) :
    ∀ t ∈ Icc t₁ tf, scallopThermostaticMode ε true u t = false := by
  have _ := hε
  intro t ht
  rw [scallopThermostaticMode_apply, symmetricRelay_apply, delayedRelay]
  by_cases hut : u t ≤ -ε
  · simp only [hut, ↓reduceIte]
  · have hnot_hi_t : ¬ ε ≤ u t := not_le.mpr (hupper t ⟨ht₁.trans ht.1, ht.2⟩)
    have hlo : ({s ∈ Icc 0 t | u s ≤ -ε}).Nonempty := ⟨t₁, ⟨ht₁, ht.1⟩, hhit⟩
    have hhi : ¬ ({s ∈ Icc 0 t | ε ≤ u s}).Nonempty := by
      rintro ⟨s, hs, hle⟩
      exact (not_le.mpr (hupper s ⟨hs.1, hs.2.trans ht.2⟩)) hle
    simp only [hut, hnot_hi_t, hlo, hhi, ↓reduceIte]

/-- **One-switching displacement identity for the thermostatic scallop system.** If a trajectory
starts in the ideal regime (`w₀ = true`) with `u 0 ∈ (-ε, ε)`, keeps `|u s| < ε` on `(0, t₁)`,
hits the lower switching threshold `u t₁ = -ε` at `t₁ ∈ (0, tf)`, and keeps `u s < ε` on
`(t₁, tf]`, then its net displacement equals $F_2(\theta(t_1)) - F_1(\theta(t_1))$. -/
theorem scallopOneSwitchDisp_eq_of_isScallopThermostaticTrajectory
    {a ξ η m m₁₁ m₂₂ ε x₀ x_f θ₀ t₁ tf : ℝ} {x θ u : ℝ → ℝ}
    (hε : 0 < ε) (hξ : 0 < ξ) (hη : 0 < η) (hm : 0 < m) (hm₁₁ : 0 ≤ m₁₁) (hm₂₂ : 0 ≤ m₂₂)
    (ht₁_pos : 0 < t₁) (ht₁_lt : t₁ < tf)
    (htraj : IsScallopThermostaticTrajectory a ξ η m m₁₁ m₂₂ ε x₀ x_f θ₀ true tf x θ u)
    (hu₀ : u 0 ∈ Ioo (-ε) ε) (hdead : ∀ s ∈ Ioo 0 t₁, |u s| < ε) (hhit : u t₁ = -ε)
    (hafter : ∀ s ∈ Ioc t₁ tf, u s < ε) :
    x_f - x₀ = scallopOneSwitchDisp a ξ η m m₁₁ m₂₂ θ₀ (θ t₁) := by
  obtain ⟨htf, hu_int, hθ_eq, hx_eq, hxf, hθf⟩ := htraj
  have hθ_cont : ContinuousOn θ (Icc 0 tf) := by
    have hprim : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, u s) (Icc 0 tf) := by
      have hint_uIcc : IntegrableOn u (uIcc 0 tf) volume := by
        rw [uIcc_of_le htf]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le htf).mp hu_int
      simpa only [uIcc_of_le htf] using intervalIntegral.continuousOn_primitive_interval hint_uIcc
    exact (continuousOn_const.add hprim).congr fun t ht ↦ hθ_eq t ht
  have hw_after : ∀ t ∈ Icc t₁ tf, scallopThermostaticMode ε true u t = false := by
    refine scallopThermostaticMode_eq_false_on_Icc_of_hit_neg_eps hε ht₁_pos.le hhit.le ?_
    intro s hs
    rcases lt_trichotomy s t₁ with hlt | rfl | hgt
    · rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · exact hu₀.2
      · exact (abs_lt.mp (hdead s ⟨hs_pos, hlt⟩)).2
    · linarith
    · exact hafter s ⟨hgt, hs.2⟩
  have hw_before : ∀ t ∈ Ico 0 t₁, scallopThermostaticMode ε true u t = true := fun t ht ↦
    scallopThermostaticMode_eq_true_on_Icc_of_abs_lt hu₀
      (fun s hs ↦ hdead s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩) t ⟨ht.1, le_rfl⟩
  have hcongr₁ : ∀ᵐ s, s ∈ uIoc 0 t₁ →
      scallopThermostaticVel a ξ η m m₁₁ m₂₂ ε true u s (θ s) * u s =
        scallopIdealVel a m m₁₁ m₂₂ (θ s) * u s := by
    rw [uIoc_of_le ht₁_pos.le]
    have hne : ∀ᵐ s, s ≠ t₁ := ae_iff.mpr (by simp)
    filter_upwards [hne] with s hs_ne hs
    rw [scallopThermostaticVel_apply, hw_before s ⟨hs.1.le, lt_of_le_of_ne hs.2 hs_ne⟩,
      scallopSwitchedVel_true]
  have hcongr₂ : ∀ᵐ s, s ∈ uIoc t₁ tf →
      scallopThermostaticVel a ξ η m m₁₁ m₂₂ ε true u s (θ s) * u s =
        scallopViscousVel a ξ η (θ s) * u s := by
    rw [uIoc_of_le ht₁_lt.le]
    refine Eventually.of_forall fun s hs ↦ ?_
    rw [scallopThermostaticVel_apply, hw_after s ⟨hs.1.le, hs.2⟩, scallopSwitchedVel_false]
  have hu₁ : IntervalIntegrable u volume 0 t₁ :=
    hu_int.mono_set
      (by rw [uIcc_of_le ht₁_pos.le, uIcc_of_le htf]; exact Icc_subset_Icc_right ht₁_lt.le)
  have hu₂ : IntervalIntegrable u volume t₁ tf :=
    hu_int.mono_set
      (by rw [uIcc_of_le ht₁_lt.le, uIcc_of_le htf]; exact Icc_subset_Icc_left ht₁_pos.le)
  have hint_ideal : IntervalIntegrable
      (fun s ↦ scallopIdealVel a m m₁₁ m₂₂ (θ s) * u s) volume 0 t₁ :=
    hu₁.continuousOn_mul ((continuous_scallopIdealVel a hm hm₁₁ hm₂₂).comp_continuousOn
      (hθ_cont.mono (by rw [uIcc_of_le ht₁_pos.le]; exact Icc_subset_Icc_right ht₁_lt.le)))
  have hint_visc : IntervalIntegrable
      (fun s ↦ scallopViscousVel a ξ η (θ s) * u s) volume t₁ tf :=
    hu₂.continuousOn_mul ((continuous_scallopViscousVel a hξ hη).comp_continuousOn
      (hθ_cont.mono (by rw [uIcc_of_le ht₁_lt.le]; exact Icc_subset_Icc_left ht₁_pos.le)))
  have hint₁ : IntervalIntegrable
      (fun s ↦ scallopThermostaticVel a ξ η m m₁₁ m₂₂ ε true u s (θ s) * u s) volume 0 t₁ :=
    hint_ideal.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      (hcongr₁.mono fun _ h hm ↦ (h hm).symm))
  have hint₂ : IntervalIntegrable
      (fun s ↦ scallopThermostaticVel a ξ η m m₁₁ m₂₂ ε true u s (θ s) * u s) volume t₁ tf :=
    hint_visc.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      (hcongr₂.mono fun _ h hm ↦ (h hm).symm))
  have hxf_eq := hx_eq tf ⟨htf, le_rfl⟩
  rw [hxf, ← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂,
    intervalIntegral.integral_congr_ae hcongr₁,
    intervalIntegral.integral_congr_ae hcongr₂] at hxf_eq
  have hdisp := scallopOneSwitchDisp_eq_add_integrals a hξ hη hm hm₁₁ hm₂₂
    ht₁_pos.le ht₁_lt.le hu_int hθ_eq rfl hθf
  linarith

end ThermostaticSystem

/-! ### 2. Pontryagin Hamiltonian and global minimum-time optimality for `(P1)` and `(P2)` -/

section MinimumTimeOptimality

/-- Pontryagin minimum-time Hamiltonian $H(p, u) = 1 + p u$ (`\label{H1}`). -/
def minTimeHamiltonian (p u : ℝ) : ℝ := 1 + p * u

lemma minTimeHamiltonian_def (p : ℝ) : minTimeHamiltonian p = fun u ↦ 1 + p * u := rfl

@[simp, grind =]
lemma minTimeHamiltonian_apply (p u : ℝ) : minTimeHamiltonian p u = 1 + p * u := rfl

/-- For negative adjoint $p < 0$, $u^* = \varepsilon$ uniquely minimizes $H(p, u) = 1 + p u$ over
$u \in [-\varepsilon, \varepsilon]$. -/
theorem isMinOn_minTimeHamiltonian_right {ε p : ℝ} (hp : p < 0) :
    IsMinOn (minTimeHamiltonian p) (Icc (-ε) ε) ε ∧
      ∀ u ∈ Icc (-ε) ε, minTimeHamiltonian p u ≤ minTimeHamiltonian p ε → u = ε := by
  refine ⟨fun u hu ↦ ?_, fun u hu hle ↦ ?_⟩
  · simp only [minTimeHamiltonian_apply, add_le_add_iff_left]
    exact mul_le_mul_of_nonpos_left hu.2 hp.le
  · simp only [minTimeHamiltonian_apply, add_le_add_iff_left] at hle
    exact le_antisymm hu.2 (by nlinarith [hu.2])

/-- For positive adjoint $p > 0$, $u^* = -\varepsilon$ uniquely minimizes $H(p, u) = 1 + p u$ over
$u \in [-\varepsilon, \varepsilon]$. -/
theorem isMinOn_minTimeHamiltonian_left {ε p : ℝ} (hp : 0 < p) :
    IsMinOn (minTimeHamiltonian p) (Icc (-ε) ε) (-ε) ∧
      ∀ u ∈ Icc (-ε) ε, minTimeHamiltonian p u ≤ minTimeHamiltonian p (-ε) → u = -ε := by
  refine ⟨fun u hu ↦ ?_, fun u hu hle ↦ ?_⟩
  · simp only [minTimeHamiltonian_apply, add_le_add_iff_left]
    exact mul_le_mul_of_nonneg_left hu.1 hp.le
  · simp only [minTimeHamiltonian_apply, add_le_add_iff_left] at hle
    exact le_antisymm (by nlinarith [hu.1]) hu.1

/-- Relaxed $L^\infty([0, T])$ Carathéodory admissibility for a minimum-time subproblem steering
$\theta(0) = \theta_{\mathrm{init}}$ to $\theta(T) = \theta_{\mathrm{fin}}$ with
$u(s) \in [-\varepsilon, \varepsilon]$ a.e. -/
def IsMinTimeSubproblemAdmissible (ε θ_init θ_fin T : ℝ) (θ u : ℝ → ℝ) : Prop :=
  0 ≤ T ∧ IntervalIntegrable u volume 0 T ∧
    (∀ᵐ s ∂volume.restrict (Icc 0 T), u s ∈ Icc (-ε) ε) ∧
    (∀ t ∈ Icc 0 T, θ t = θ_init + ∫ s in (0 : ℝ)..t, u s) ∧ θ T = θ_fin

lemma isMinTimeSubproblemAdmissible_def (ε θ_init θ_fin T : ℝ) (θ u : ℝ → ℝ) :
    IsMinTimeSubproblemAdmissible ε θ_init θ_fin T θ u =
      (0 ≤ T ∧ IntervalIntegrable u volume 0 T ∧
        (∀ᵐ s ∂volume.restrict (Icc 0 T), u s ∈ Icc (-ε) ε) ∧
        (∀ t ∈ Icc 0 T, θ t = θ_init + ∫ s in (0 : ℝ)..t, u s) ∧ θ T = θ_fin) := rfl

@[simp, grind =]
lemma isMinTimeSubproblemAdmissible_iff {ε θ_init θ_fin T : ℝ} {θ u : ℝ → ℝ} :
    IsMinTimeSubproblemAdmissible ε θ_init θ_fin T θ u ↔
      0 ≤ T ∧ IntervalIntegrable u volume 0 T ∧
        (∀ᵐ s ∂volume.restrict (Icc 0 T), u s ∈ Icc (-ε) ε) ∧
        (∀ t ∈ Icc 0 T, θ t = θ_init + ∫ s in (0 : ℝ)..t, u s) ∧ θ T = θ_fin := Iff.rfl

/-- Explicit bang-bang optimal control for subproblem `(P1)` (`\label{control1}`): $-\varepsilon$
when $\theta_1 < \theta_0$ and $+\varepsilon$ otherwise. -/
noncomputable def minTimeControl1 (ε θ₀ θ₁ : ℝ) : ℝ → ℝ :=
  fun _ ↦ if θ₁ < θ₀ then -ε else ε

lemma minTimeControl1_def (ε θ₀ θ₁ : ℝ) :
    minTimeControl1 ε θ₀ θ₁ = fun _ ↦ if θ₁ < θ₀ then -ε else ε := rfl

@[simp, grind =]
lemma minTimeControl1_apply (ε θ₀ θ₁ t : ℝ) :
    minTimeControl1 ε θ₀ θ₁ t = if θ₁ < θ₀ then -ε else ε := rfl

/-- Optimal state trajectory $\theta(t)$ for subproblem `(P1)` (`\label{control1}`). -/
noncomputable def minTimeState1 (ε θ₀ θ₁ t : ℝ) : ℝ :=
  θ₀ + (if θ₁ < θ₀ then -ε else ε) * t

lemma minTimeState1_def (ε θ₀ θ₁ : ℝ) :
    minTimeState1 ε θ₀ θ₁ = fun t ↦ θ₀ + (if θ₁ < θ₀ then -ε else ε) * t := rfl

@[simp, grind =]
lemma minTimeState1_apply (ε θ₀ θ₁ t : ℝ) :
    minTimeState1 ε θ₀ θ₁ t = θ₀ + (if θ₁ < θ₀ then -ε else ε) * t := rfl

/-- Optimal duration $t_1 = |\theta_0 - \theta_1| / \varepsilon$ for subproblem `(P1)`
(`\label{optimalt1}`). -/
noncomputable def minTimeDuration1 (ε θ₀ θ₁ : ℝ) : ℝ := |θ₀ - θ₁| / ε

lemma minTimeDuration1_def (ε θ₀ : ℝ) :
    minTimeDuration1 ε θ₀ = fun θ₁ ↦ |θ₀ - θ₁| / ε := rfl

@[simp, grind =]
lemma minTimeDuration1_apply (ε θ₀ θ₁ : ℝ) :
    minTimeDuration1 ε θ₀ θ₁ = |θ₀ - θ₁| / ε := rfl

lemma minTimeDuration1_of_lt {ε θ₀ θ₁ : ℝ} (h : θ₁ < θ₀) :
    minTimeDuration1 ε θ₀ θ₁ = (θ₀ - θ₁) / ε := by
  rw [minTimeDuration1_apply, abs_of_pos (sub_pos.mpr h)]

lemma minTimeDuration1_of_gt {ε θ₀ θ₁ : ℝ} (h : θ₀ < θ₁) :
    minTimeDuration1 ε θ₀ θ₁ = (θ₁ - θ₀) / ε := by
  rw [minTimeDuration1_apply, abs_of_neg (sub_neg.mpr h), neg_sub]

/-- Explicit bang-bang optimal control for subproblem `(P2)` (`\label{control2}`): $+\varepsilon$
when $\theta_1 < \theta_0$ and $-\varepsilon$ otherwise. -/
noncomputable def minTimeControl2 (ε θ₀ θ₁ : ℝ) : ℝ → ℝ :=
  fun _ ↦ if θ₁ < θ₀ then ε else -ε

lemma minTimeControl2_def (ε θ₀ θ₁ : ℝ) :
    minTimeControl2 ε θ₀ θ₁ = fun _ ↦ if θ₁ < θ₀ then ε else -ε := rfl

@[simp, grind =]
lemma minTimeControl2_apply (ε θ₀ θ₁ t : ℝ) :
    minTimeControl2 ε θ₀ θ₁ t = if θ₁ < θ₀ then ε else -ε := rfl

/-- Optimal state trajectory $\theta(t)$ for subproblem `(P2)` (`\label{control2}`). -/
noncomputable def minTimeState2 (ε θ₀ θ₁ t : ℝ) : ℝ :=
  θ₁ + (if θ₁ < θ₀ then ε else -ε) * t

lemma minTimeState2_def (ε θ₀ θ₁ : ℝ) :
    minTimeState2 ε θ₀ θ₁ = fun t ↦ θ₁ + (if θ₁ < θ₀ then ε else -ε) * t := rfl

@[simp, grind =]
lemma minTimeState2_apply (ε θ₀ θ₁ t : ℝ) :
    minTimeState2 ε θ₀ θ₁ t = θ₁ + (if θ₁ < θ₀ then ε else -ε) * t := rfl

/-- Optimal duration $t_2 = |\theta_0 - \theta_1| / \varepsilon$ for subproblem `(P2)`. -/
noncomputable def minTimeDuration2 (ε θ₀ θ₁ : ℝ) : ℝ := |θ₀ - θ₁| / ε

lemma minTimeDuration2_def (ε θ₀ : ℝ) :
    minTimeDuration2 ε θ₀ = fun θ₁ ↦ |θ₀ - θ₁| / ε := rfl

@[simp, grind =]
lemma minTimeDuration2_apply (ε θ₀ θ₁ : ℝ) :
    minTimeDuration2 ε θ₀ θ₁ = |θ₀ - θ₁| / ε := rfl

/-- Total minimum time $t_f = t_1 + t_2 = 2 |\theta_0 - \theta_1| / \varepsilon$ (eq. 10). -/
noncomputable def minTimeTotalDuration (ε θ₀ θ₁ : ℝ) : ℝ := 2 * |θ₀ - θ₁| / ε

lemma minTimeTotalDuration_def (ε θ₀ : ℝ) :
    minTimeTotalDuration ε θ₀ = fun θ₁ ↦ 2 * |θ₀ - θ₁| / ε := rfl

@[simp, grind =]
lemma minTimeTotalDuration_apply (ε θ₀ θ₁ : ℝ) :
    minTimeTotalDuration ε θ₀ θ₁ = 2 * |θ₀ - θ₁| / ε := rfl

lemma minTimeTotalDuration_eq_add (ε θ₀ θ₁ : ℝ) :
    minTimeTotalDuration ε θ₀ θ₁ = minTimeDuration1 ε θ₀ θ₁ + minTimeDuration2 ε θ₀ θ₁ := by
  rw [minTimeTotalDuration_apply, minTimeDuration1_apply, minTimeDuration2_apply]; ring

/-- Lower bound $|\theta_{\mathrm{fin}} - \theta_{\mathrm{init}}| / \varepsilon \le T$ for any
$L^1$ control bounded in $[-\varepsilon, \varepsilon]$, with a.e. bang-bang characterization at
equality. -/
theorem div_abs_le_duration_of_isMinTimeSubproblemAdmissible
    {ε θ_init θ_fin T : ℝ} {θ u : ℝ → ℝ} (hε : 0 < ε)
    (hadm : IsMinTimeSubproblemAdmissible ε θ_init θ_fin T θ u) :
    |θ_fin - θ_init| / ε ≤ T ∧
      (T = |θ_fin - θ_init| / ε →
        ∀ᵐ s ∂volume.restrict (Icc 0 T),
          u s = if θ_fin < θ_init then -ε else ε) := by
  obtain ⟨hT, hu_int, hu_bnd, hθ_eq, hθT⟩ := hadm
  have hdisp : θ_fin - θ_init = ∫ s in (0 : ℝ)..T, u s := by
    have h := hθ_eq T ⟨hT, le_rfl⟩
    rw [hθT] at h
    linarith
  have hae_norm : ∀ᵐ s, s ∈ uIoc 0 T → ‖u s‖ ≤ ε := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_bnd] with s hs hm
    rw [uIoc_of_le hT] at hm
    rw [Real.norm_eq_abs, abs_le]
    exact hs ⟨hm.1.le, hm.2⟩
  have hbound : |θ_fin - θ_init| ≤ ε * T := by
    rw [hdisp]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_norm
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT] at h1
    exact h1
  refine ⟨(div_le_iff₀ hε).mpr (by linarith), fun hTeq ↦ ?_⟩
  rcases eq_or_ne θ_init θ_fin with rfl | hne
  · simp only [sub_self, abs_zero, zero_div] at hTeq
    subst hTeq
    have hzero : volume.restrict (Icc (0 : ℝ) 0) = 0 := by
      rw [Set.Icc_self, Measure.restrict_singleton]; simp
    rw [hzero]; simp
  · set c := if θ_fin < θ_init then -ε else ε
    have hc_sq : c ^ 2 = ε ^ 2 := by dsimp only [c]; split_ifs <;> ring
    have hc_mul : c * (θ_fin - θ_init) = ε * |θ_fin - θ_init| := by
      dsimp only [c]
      rcases hne.lt_or_gt with hlt | hgt
      · have hnot : ¬ θ_fin < θ_init := not_lt.mpr hlt.le
        simp only [hnot, ↓reduceIte, abs_of_pos (sub_pos.mpr hlt)]
      · simp only [hgt, ↓reduceIte, abs_of_neg (sub_neg.mpr hgt)]; ring
    have hae_nonneg : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ c * (c - u s) := by
      filter_upwards [hu_bnd] with s hs
      dsimp only [c]; split_ifs
      · nlinarith [hs.1]
      · nlinarith [hs.2]
    have hint_id : (∫ s in Icc 0 T, c * (c - u s)) = 0 := by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hT]
      have hcongr : (∫ s in (0 : ℝ)..T, c * (c - u s)) =
          (∫ _ in (0 : ℝ)..T, c ^ 2) - (∫ s in (0 : ℝ)..T, c * u s) := by
        rw [← intervalIntegral.integral_sub intervalIntegrable_const (hu_int.const_mul c)]
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
        ring
      rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        intervalIntegral.integral_const_mul, ← hdisp, hc_sq, hc_mul, hTeq]
      field_simp [hε.ne']; ring
    have hint_on : IntegrableOn (fun s ↦ c * (c - u s)) (Icc 0 T) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hT]
      exact (intervalIntegrable_const.sub hu_int).const_mul c
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hint_on).mp hint_id
    filter_upwards [hae_zero] with s hs
    have hc_ne : c ≠ 0 := by dsimp only [c]; split_ifs <;> linarith
    rcases mul_eq_zero.mp hs with h0 | h0
    · exact False.elim (hc_ne h0)
    · exact (sub_eq_zero.mp h0).symm

/-- **Global minimum-time optimality for subproblem `(P1)` (`\label{control1}`,
`\label{optimalt1}`).** The bang-bang control `minTimeControl1` steers $\theta_0$ to $\theta_1$ in
minimum time $t_1 = |\theta_0 - \theta_1| / \varepsilon$, and is the unique a.e. minimizer. -/
theorem minTimeSubproblem1_optimal {ε θ₀ θ₁ : ℝ} (hε : 0 < ε) :
    let t₁ := minTimeDuration1 ε θ₀ θ₁
    IsMinTimeSubproblemAdmissible ε θ₀ θ₁ t₁ (minTimeState1 ε θ₀ θ₁) (minTimeControl1 ε θ₀ θ₁) ∧
      ∀ {T : ℝ} {θ u : ℝ → ℝ}, IsMinTimeSubproblemAdmissible ε θ₀ θ₁ T θ u →
        t₁ ≤ T ∧
          (T = t₁ ↔ ∀ᵐ s ∂volume.restrict (Icc 0 T), u s = minTimeControl1 ε θ₀ θ₁ s) := by
  intro t₁
  have ht₁_nn : 0 ≤ t₁ := by dsimp only [t₁]; rw [minTimeDuration1_apply]; positivity
  have hc_mul : (if θ₁ < θ₀ then -ε else ε) * t₁ = θ₁ - θ₀ := by
    dsimp only [t₁]; rw [minTimeDuration1_apply]
    rcases lt_trichotomy θ₁ θ₀ with hlt | rfl | hgt
    · simp only [hlt, ↓reduceIte, abs_of_pos (sub_pos.mpr hlt)]
      field_simp [hε.ne']; ring
    · simp
    · have hnot : ¬ θ₁ < θ₀ := not_lt.mpr hgt.le
      simp only [hnot, ↓reduceIte, abs_of_neg (sub_neg.mpr hgt)]
      field_simp [hε.ne']; ring
  have hadm_star : IsMinTimeSubproblemAdmissible ε θ₀ θ₁ t₁
      (minTimeState1 ε θ₀ θ₁) (minTimeControl1 ε θ₀ θ₁) := by
    refine ⟨ht₁_nn, intervalIntegrable_const, Eventually.of_forall fun _ ↦ ?_,
      fun t _ ↦ ?_, ?_⟩
    · rw [minTimeControl1_apply]; split_ifs <;> exact ⟨by linarith, by linarith⟩
    · simp only [minTimeState1_apply, minTimeControl1_apply, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, mul_comm]
    · rw [minTimeState1_apply, hc_mul]; ring
  refine ⟨hadm_star, fun {T θ u} hadm ↦ ?_⟩
  obtain ⟨hle, hae_of_eq⟩ := div_abs_le_duration_of_isMinTimeSubproblemAdmissible hε hadm
  rw [abs_sub_comm] at hle
  refine ⟨hle, ⟨fun hTeq ↦ ?_, fun hae ↦ ?_⟩⟩
  · have h := hae_of_eq (by rw [abs_sub_comm]; exact hTeq)
    filter_upwards [h] with s hs
    simpa only [minTimeControl1_apply] using hs
  · have hdisp : θ₁ - θ₀ = ∫ s in (0 : ℝ)..T, u s := by
      have h := hadm.2.2.2.1 T ⟨hadm.1, le_rfl⟩
      rw [hadm.2.2.2.2] at h; linarith
    have hcongr : ∀ᵐ s, s ∈ uIoc 0 T → u s = if θ₁ < θ₀ then -ε else ε := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hm
      rw [uIoc_of_le hadm.1] at hm
      simpa only [minTimeControl1_apply] using hs ⟨hm.1.le, hm.2⟩
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul] at hdisp
    dsimp only [t₁]; rw [minTimeDuration1_apply, eq_div_iff hε.ne']
    rcases lt_trichotomy θ₁ θ₀ with hlt | rfl | hgt
    · simp only [hlt, ↓reduceIte] at hdisp
      rw [abs_of_pos (sub_pos.mpr hlt)]; linarith
    · simp only [lt_irrefl, ↓reduceIte, sub_self, abs_zero] at hdisp ⊢
      linarith
    · have hnot : ¬ θ₁ < θ₀ := not_lt.mpr hgt.le
      simp only [hnot, ↓reduceIte] at hdisp
      rw [abs_of_neg (sub_neg.mpr hgt)]; linarith

/-- **Global minimum-time optimality for subproblem `(P2)` (`\label{control2}`).** -/
theorem minTimeSubproblem2_optimal {ε θ₀ θ₁ : ℝ} (hε : 0 < ε) :
    let t₂ := minTimeDuration2 ε θ₀ θ₁
    IsMinTimeSubproblemAdmissible ε θ₁ θ₀ t₂ (minTimeState2 ε θ₀ θ₁) (minTimeControl2 ε θ₀ θ₁) ∧
      ∀ {T : ℝ} {θ u : ℝ → ℝ}, IsMinTimeSubproblemAdmissible ε θ₁ θ₀ T θ u →
        t₂ ≤ T ∧
          (T = t₂ ↔ ∀ᵐ s ∂volume.restrict (Icc 0 T), u s = minTimeControl2 ε θ₀ θ₁ s) := by
  intro t₂
  have ht₂_nn : 0 ≤ t₂ := by dsimp only [t₂]; rw [minTimeDuration2_apply]; positivity
  have hc_mul : (if θ₁ < θ₀ then ε else -ε) * t₂ = θ₀ - θ₁ := by
    dsimp only [t₂]; rw [minTimeDuration2_apply]
    rcases lt_trichotomy θ₁ θ₀ with hlt | rfl | hgt
    · simp only [hlt, ↓reduceIte, abs_of_pos (sub_pos.mpr hlt)]
      field_simp [hε.ne']
    · simp
    · have hnot : ¬ θ₁ < θ₀ := not_lt.mpr hgt.le
      simp only [hnot, ↓reduceIte, abs_of_neg (sub_neg.mpr hgt)]
      field_simp [hε.ne']
  have hadm_star : IsMinTimeSubproblemAdmissible ε θ₁ θ₀ t₂
      (minTimeState2 ε θ₀ θ₁) (minTimeControl2 ε θ₀ θ₁) := by
    refine ⟨ht₂_nn, intervalIntegrable_const, Eventually.of_forall fun _ ↦ ?_,
      fun t _ ↦ ?_, ?_⟩
    · rw [minTimeControl2_apply]; split_ifs <;> exact ⟨by linarith, by linarith⟩
    · simp only [minTimeState2_apply, minTimeControl2_apply, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, mul_comm]
    · rw [minTimeState2_apply, hc_mul]; ring
  refine ⟨hadm_star, fun {T θ u} hadm ↦ ?_⟩
  obtain ⟨hle, hae_of_eq⟩ := div_abs_le_duration_of_isMinTimeSubproblemAdmissible hε hadm
  refine ⟨hle, ⟨fun hTeq ↦ ?_, fun hae ↦ ?_⟩⟩
  · have h := hae_of_eq hTeq
    rcases eq_or_ne θ₀ θ₁ with rfl | hne
    · simp only [t₂, minTimeDuration2_apply, sub_self, abs_zero, zero_div] at hTeq
      subst hTeq
      rw [Measure.restrict_eq_zero.mpr (by simp)]; simp
    · filter_upwards [h] with s hs
      rw [minTimeControl2_apply]
      rcases hne.lt_or_gt with hlt | hgt
      · have hnot : ¬ θ₁ < θ₀ := not_lt.mpr hlt.le
        simp only [hlt, hnot, ↓reduceIte] at hs ⊢; exact hs
      · have hnot : ¬ θ₀ < θ₁ := not_lt.mpr hgt.le
        simp only [hgt, hnot, ↓reduceIte] at hs ⊢; exact hs
  · have hdisp : θ₀ - θ₁ = ∫ s in (0 : ℝ)..T, u s := by
      have h := hadm.2.2.2.1 T ⟨hadm.1, le_rfl⟩
      rw [hadm.2.2.2.2] at h; linarith
    have hcongr : ∀ᵐ s, s ∈ uIoc 0 T → u s = if θ₁ < θ₀ then ε else -ε := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hm
      rw [uIoc_of_le hadm.1] at hm
      simpa only [minTimeControl2_apply] using hs ⟨hm.1.le, hm.2⟩
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul] at hdisp
    dsimp only [t₂]; rw [minTimeDuration2_apply, eq_div_iff hε.ne']
    rcases lt_trichotomy θ₁ θ₀ with hlt | rfl | hgt
    · simp only [hlt, ↓reduceIte] at hdisp
      rw [abs_of_pos (sub_pos.mpr hlt)]; linarith
    · simp only [lt_irrefl, ↓reduceIte, sub_self, abs_zero] at hdisp ⊢
      linarith
    · have hnot : ¬ θ₁ < θ₀ := not_lt.mpr hgt.le
      simp only [hnot, ↓reduceIte] at hdisp
      rw [abs_of_neg (sub_neg.mpr hgt)]; linarith

/-- **Global minimum-time lower bound for two-phase strokes (eq. 10).** Any $L^1$ control
$u(s) \in [-\varepsilon, \varepsilon]$ steering $\theta(0) = \theta_0 \to \theta(t_1) = \theta_1
\to \theta(t_f) = \theta_0$ requires total duration
$t_f \ge 2 |\theta_0 - \theta_1| / \varepsilon$. -/
theorem minTimeTwoPhase_optimal {ε θ₀ θ₁ t₁ tf : ℝ} {θ u : ℝ → ℝ}
    (hε : 0 < ε) (ht₁ : 0 ≤ t₁) (htf : t₁ ≤ tf) (hu_int : IntervalIntegrable u volume 0 tf)
    (hu_bnd : ∀ᵐ s ∂volume.restrict (Icc 0 tf), u s ∈ Icc (-ε) ε)
    (hθ : ∀ t ∈ Icc 0 tf, θ t = θ₀ + ∫ s in (0 : ℝ)..t, u s)
    (hθ₁ : θ t₁ = θ₁) (hθf : θ tf = θ₀) :
    minTimeDuration1 ε θ₀ θ₁ ≤ t₁ ∧ minTimeDuration2 ε θ₀ θ₁ ≤ tf - t₁ ∧
      minTimeTotalDuration ε θ₀ θ₁ ≤ tf := by
  have h0tf : 0 ≤ tf := ht₁.trans htf
  have hu₁ : IntervalIntegrable u volume 0 t₁ :=
    hu_int.mono_set (by rw [uIcc_of_le ht₁, uIcc_of_le h0tf]; exact Icc_subset_Icc_right htf)
  have hu₂ : IntervalIntegrable u volume t₁ tf :=
    hu_int.mono_set (by rw [uIcc_of_le htf, uIcc_of_le h0tf]; exact Icc_subset_Icc_left ht₁)
  have hadm₁ : IsMinTimeSubproblemAdmissible ε θ₀ θ₁ t₁ θ u :=
    ⟨ht₁, hu₁, ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right htf) hu_bnd,
      fun t ht ↦ hθ t ⟨ht.1, ht.2.trans htf⟩, hθ₁⟩
  have hθ_shift : ∀ s ∈ Icc 0 (tf - t₁),
      θ (t₁ + s) = θ₁ + ∫ r in (0 : ℝ)..s, u (t₁ + r) := fun s hs ↦ by
    have hts : t₁ + s ∈ Icc 0 tf := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hu_t₁s : IntervalIntegrable u volume t₁ (t₁ + s) :=
      hu₂.mono_set (by
        rw [uIcc_of_le (by linarith [hs.1]), uIcc_of_le htf]
        exact Icc_subset_Icc_right (by linarith [hs.2]))
    have hadj := intervalIntegral.integral_add_adjacent_intervals hu₁ hu_t₁s
    rw [hθ (t₁ + s) hts, ← hadj, ← add_assoc, ← hθ t₁ ⟨ht₁, htf⟩, hθ₁,
      intervalIntegral.integral_comp_add_left]
    simp
  have hu_shift : IntervalIntegrable (fun r ↦ u (t₁ + r)) volume 0 (tf - t₁) := by
    have h := hu₂.comp_add_left t₁
    simpa only [sub_self, add_sub_cancel] using h
  have hu_shift_bnd : ∀ᵐ r ∂volume.restrict (Icc 0 (tf - t₁)), u (t₁ + r) ∈ Icc (-ε) ε := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hqmp : MeasurePreserving (fun r : ℝ ↦ t₁ + r) volume volume :=
      measurePreserving_add_left volume t₁
    filter_upwards [hqmp.quasiMeasurePreserving.ae ((ae_restrict_iff' measurableSet_Icc).mp hu_bnd)]
      with r hr hrmem
    exact hr ⟨by linarith [hrmem.1], by linarith [hrmem.2]⟩
  have hadm₂ : IsMinTimeSubproblemAdmissible ε θ₁ θ₀ (tf - t₁)
      (fun s ↦ θ (t₁ + s)) (fun r ↦ u (t₁ + r)) :=
    ⟨sub_nonneg.mpr htf, hu_shift, hu_shift_bnd, hθ_shift, by simp [add_sub_cancel, hθf]⟩
  have h1 := (minTimeSubproblem1_optimal hε).2 hadm₁
  have h2 := (minTimeSubproblem2_optimal hε).2 hadm₂
  rw [minTimeTotalDuration_eq_add]
  exact ⟨h1.1, h2.1, by linarith [h1.1, h2.1]⟩

end MinimumTimeOptimality

/-! ### 3. Continuous piecewise-linear approximations and Proposition 2 (`\label{convtraiett}`) -/

section ContinuousApproximation

/-- Paper's Case 1 ($\theta_1 < \theta_0$) continuous approximation switching time
$\tilde{t}_{1_k} = \frac{u_0 + \varepsilon + 2 k (\theta_0 - \theta_1)}{2 k \varepsilon}$
(line 437). -/
noncomputable def paperMinTimeStep1 (ε u₀ θ₀ θ₁ : ℝ) (k : ℕ) : ℝ :=
  (u₀ + ε + 2 * (k : ℝ) * (θ₀ - θ₁)) / (2 * (k : ℝ) * ε)

lemma paperMinTimeStep1_def (ε u₀ θ₀ θ₁ : ℝ) :
    paperMinTimeStep1 ε u₀ θ₀ θ₁ =
      fun k : ℕ ↦ (u₀ + ε + 2 * (k : ℝ) * (θ₀ - θ₁)) / (2 * (k : ℝ) * ε) := rfl

@[simp, grind =]
lemma paperMinTimeStep1_apply (ε u₀ θ₀ θ₁ : ℝ) (k : ℕ) :
    paperMinTimeStep1 ε u₀ θ₀ θ₁ k =
      (u₀ + ε + 2 * (k : ℝ) * (θ₀ - θ₁)) / (2 * (k : ℝ) * ε) := rfl

/-- Paper's Case 1 second-phase duration $\tilde{t}_{2_k} = \frac{\varepsilon + k (\theta_0 -
\theta_1)}{k \varepsilon}$ (line 473). -/
noncomputable def paperMinTimeStep2 (ε θ₀ θ₁ : ℝ) (k : ℕ) : ℝ :=
  (ε + (k : ℝ) * (θ₀ - θ₁)) / ((k : ℝ) * ε)

lemma paperMinTimeStep2_def (ε θ₀ θ₁ : ℝ) :
    paperMinTimeStep2 ε θ₀ θ₁ = fun k : ℕ ↦ (ε + (k : ℝ) * (θ₀ - θ₁)) / ((k : ℝ) * ε) := rfl

@[simp, grind =]
lemma paperMinTimeStep2_apply (ε θ₀ θ₁ : ℝ) (k : ℕ) :
    paperMinTimeStep2 ε θ₀ θ₁ k = (ε + (k : ℝ) * (θ₀ - θ₁)) / ((k : ℝ) * ε) := rfl

/-- Paper's Case 1 total approximate duration
$t_{f_k} = \tilde{t}_{1_k} + \tilde{t}_{2_k} =
\frac{u_0 + 3 \varepsilon + 4 k (\theta_0 - \theta_1)}{2 k \varepsilon}$
(`\label{t_k}`, line 477). -/
noncomputable def paperMinTimeFinalTime (ε u₀ θ₀ θ₁ : ℝ) (k : ℕ) : ℝ :=
  (u₀ + 3 * ε + 4 * (k : ℝ) * (θ₀ - θ₁)) / (2 * (k : ℝ) * ε)

lemma paperMinTimeFinalTime_def (ε u₀ θ₀ θ₁ : ℝ) :
    paperMinTimeFinalTime ε u₀ θ₀ θ₁ =
      fun k : ℕ ↦ (u₀ + 3 * ε + 4 * (k : ℝ) * (θ₀ - θ₁)) / (2 * (k : ℝ) * ε) := rfl

@[simp, grind =]
lemma paperMinTimeFinalTime_apply (ε u₀ θ₀ θ₁ : ℝ) (k : ℕ) :
    paperMinTimeFinalTime ε u₀ θ₀ θ₁ k =
      (u₀ + 3 * ε + 4 * (k : ℝ) * (θ₀ - θ₁)) / (2 * (k : ℝ) * ε) := rfl

lemma paperMinTimeFinalTime_eq_add {ε : ℝ} (hε : 0 < ε) (u₀ θ₀ θ₁ : ℝ) {k : ℕ} (hk : 0 < k) :
    paperMinTimeFinalTime ε u₀ θ₀ θ₁ k =
      paperMinTimeStep1 ε u₀ θ₀ θ₁ k + paperMinTimeStep2 ε θ₀ θ₁ k := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [paperMinTimeFinalTime_apply, paperMinTimeStep1_apply, paperMinTimeStep2_apply]
  field_simp [hε.ne', hk_ne]; ring

/-- Paper's Case 1 piecewise-linear control $u_k(t)$ on $[0, \tilde{t}_{1_k}]$ (`\label{u_k}`,
line 422). -/
noncomputable def paperMinTimeControl1 (ε u₀ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 1 / (k : ℝ) then -(k : ℝ) * t * (ε + u₀) + u₀ else -ε

lemma paperMinTimeControl1_def (ε u₀ : ℝ) (k : ℕ) :
    paperMinTimeControl1 ε u₀ k =
      fun t ↦ if t ≤ 1 / (k : ℝ) then -(k : ℝ) * t * (ε + u₀) + u₀ else -ε := rfl

@[simp, grind =]
lemma paperMinTimeControl1_apply (ε u₀ : ℝ) (k : ℕ) (t : ℝ) :
    paperMinTimeControl1 ε u₀ k t =
      if t ≤ 1 / (k : ℝ) then -(k : ℝ) * t * (ε + u₀) + u₀ else -ε := rfl

/-- Paper's Case 1 piecewise-quadratic trajectory $\theta_k(t)$ on $[0, \tilde{t}_{1_k}]$
(`\label{theta_k}`, line 429). -/
noncomputable def paperMinTimeState1 (ε u₀ θ₀ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 1 / (k : ℝ) then -(k : ℝ) * t ^ 2 / 2 * (ε + u₀) + u₀ * t + θ₀
  else -ε * (t - 1 / (k : ℝ)) + (u₀ - ε) / (2 * (k : ℝ)) + θ₀

lemma paperMinTimeState1_def (ε u₀ θ₀ : ℝ) (k : ℕ) :
    paperMinTimeState1 ε u₀ θ₀ k = fun t ↦
      if t ≤ 1 / (k : ℝ) then -(k : ℝ) * t ^ 2 / 2 * (ε + u₀) + u₀ * t + θ₀
      else -ε * (t - 1 / (k : ℝ)) + (u₀ - ε) / (2 * (k : ℝ)) + θ₀ := rfl

@[simp, grind =]
lemma paperMinTimeState1_apply (ε u₀ θ₀ : ℝ) (k : ℕ) (t : ℝ) :
    paperMinTimeState1 ε u₀ θ₀ k t =
      if t ≤ 1 / (k : ℝ) then -(k : ℝ) * t ^ 2 / 2 * (ε + u₀) + u₀ * t + θ₀
      else -ε * (t - 1 / (k : ℝ)) + (u₀ - ε) / (2 * (k : ℝ)) + θ₀ := rfl

/-- Exact switching-angle attainment $\theta_k(\tilde{t}_{1_k}) = \theta_1$ and horizon convergence
$t_{f_k} \to 2(\theta_0 - \theta_1) / \varepsilon$ for the paper's Case 1 formulas (lines 437–439,
477). -/
theorem paperMinTimeCase1_properties {ε u₀ θ₀ θ₁ : ℝ}
    (hε : 0 < ε) :
    (∀ k : ℕ, 0 < k → ε - u₀ ≤ 2 * (k : ℝ) * (θ₀ - θ₁) →
      1 / (k : ℝ) ≤ paperMinTimeStep1 ε u₀ θ₀ θ₁ k ∧
        paperMinTimeState1 ε u₀ θ₀ k (paperMinTimeStep1 ε u₀ θ₀ θ₁ k) = θ₁) ∧
      Tendsto (paperMinTimeStep1 ε u₀ θ₀ θ₁) atTop (𝓝 ((θ₀ - θ₁) / ε)) ∧
      Tendsto (paperMinTimeStep2 ε θ₀ θ₁) atTop (𝓝 ((θ₀ - θ₁) / ε)) ∧
      Tendsto (paperMinTimeFinalTime ε u₀ θ₀ θ₁) atTop (𝓝 (2 * (θ₀ - θ₁) / ε)) := by
  refine ⟨fun k hk hk_dom ↦ ?_, ?_, ?_, ?_⟩
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hstep_le : 1 / (k : ℝ) ≤ paperMinTimeStep1 ε u₀ θ₀ θ₁ k := by
      rw [paperMinTimeStep1_apply, div_le_div_iff₀ hk_pos (by positivity)]
      nlinarith
    refine ⟨hstep_le, ?_⟩
    rw [paperMinTimeState1_apply]
    rcases eq_or_lt_of_le hstep_le with heq | hlt
    · rw [← heq]; simp only [le_rfl, ↓reduceIte]; rw [paperMinTimeStep1_apply] at heq
      field_simp [hε.ne', hk_pos.ne'] at heq ⊢; linarith
    · rw [ite_eq_right_iff.mpr fun hle ↦ False.elim (hlt.not_ge hle), paperMinTimeStep1_apply]
      field_simp [hε.ne', hk_pos.ne']; ring
  · have hlim : Tendsto (fun k : ℕ ↦ (θ₀ - θ₁) / ε + ((u₀ + ε) / (2 * ε)) / (k : ℝ))
        atTop (𝓝 ((θ₀ - θ₁) / ε + 0)) := tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hlim
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
    rw [paperMinTimeStep1_apply]; field_simp [hε.ne', hk_ne]; ring
  · have hlim : Tendsto (fun k : ℕ ↦ (θ₀ - θ₁) / ε + (1 : ℝ) / (k : ℝ))
        atTop (𝓝 ((θ₀ - θ₁) / ε + 0)) := tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hlim
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
    rw [paperMinTimeStep2_apply]; field_simp [hε.ne', hk_ne]; ring
  · have hlim : Tendsto (fun k : ℕ ↦ 2 * (θ₀ - θ₁) / ε + ((u₀ + 3 * ε) / (2 * ε)) / (k : ℝ))
        atTop (𝓝 (2 * (θ₀ - θ₁) / ε + 0)) := tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hlim
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
    rw [paperMinTimeFinalTime_apply]; field_simp [hε.ne', hk_ne]; ring

/-- Two-phase discontinuous minimum-time bang-bang control on `[0, t_f]`, switching at
$t_1 = |\theta_0 - \theta_1| / \varepsilon$. -/
noncomputable def minTimeTwoPhaseControl (ε θ₀ θ₁ t : ℝ) : ℝ :=
  if θ₀ < θ₁ then saturatedTwoPhaseLQControl ε θ₀ θ₁ t
  else -saturatedTwoPhaseLQControl ε (-θ₀) (-θ₁) t

lemma minTimeTwoPhaseControl_def (ε θ₀ θ₁ : ℝ) :
    minTimeTwoPhaseControl ε θ₀ θ₁ = fun t ↦
      if θ₀ < θ₁ then saturatedTwoPhaseLQControl ε θ₀ θ₁ t
      else -saturatedTwoPhaseLQControl ε (-θ₀) (-θ₁) t := rfl

@[simp, grind =]
lemma minTimeTwoPhaseControl_apply (ε θ₀ θ₁ t : ℝ) :
    minTimeTwoPhaseControl ε θ₀ θ₁ t =
      if θ₀ < θ₁ then saturatedTwoPhaseLQControl ε θ₀ θ₁ t
      else -saturatedTwoPhaseLQControl ε (-θ₀) (-θ₁) t := rfl

/-- Two-phase discontinuous minimum-time bang-bang state trajectory on `[0, t_f]`. -/
noncomputable def minTimeTwoPhaseState (ε θ₀ θ₁ t : ℝ) : ℝ :=
  if θ₀ < θ₁ then saturatedTwoPhaseLQState ε θ₀ θ₁ t
  else -saturatedTwoPhaseLQState ε (-θ₀) (-θ₁) t

lemma minTimeTwoPhaseState_def (ε θ₀ θ₁ : ℝ) :
    minTimeTwoPhaseState ε θ₀ θ₁ = fun t ↦
      if θ₀ < θ₁ then saturatedTwoPhaseLQState ε θ₀ θ₁ t
      else -saturatedTwoPhaseLQState ε (-θ₀) (-θ₁) t := rfl

@[simp, grind =]
lemma minTimeTwoPhaseState_apply (ε θ₀ θ₁ t : ℝ) :
    minTimeTwoPhaseState ε θ₀ θ₁ t =
      if θ₀ < θ₁ then saturatedTwoPhaseLQState ε θ₀ θ₁ t
      else -saturatedTwoPhaseLQState ε (-θ₀) (-θ₁) t := rfl

/-- Two-phase continuous piecewise-linear approximating final time $t_{f_k}$ for arbitrary
$\theta_0 \ne \theta_1$. -/
noncomputable def minTimeApproxFinalTime (ε θ₀ θ₁ : ℝ) (k : ℕ) : ℝ :=
  if θ₀ < θ₁ then approxSaturatedLQFinalTime ε θ₀ θ₁ k
  else approxSaturatedLQFinalTime ε (-θ₀) (-θ₁) k

lemma minTimeApproxFinalTime_def (ε θ₀ θ₁ : ℝ) :
    minTimeApproxFinalTime ε θ₀ θ₁ = fun k ↦
      if θ₀ < θ₁ then approxSaturatedLQFinalTime ε θ₀ θ₁ k
      else approxSaturatedLQFinalTime ε (-θ₀) (-θ₁) k := rfl

@[simp, grind =]
lemma minTimeApproxFinalTime_apply (ε θ₀ θ₁ : ℝ) (k : ℕ) :
    minTimeApproxFinalTime ε θ₀ θ₁ k =
      if θ₀ < θ₁ then approxSaturatedLQFinalTime ε θ₀ θ₁ k
      else approxSaturatedLQFinalTime ε (-θ₀) (-θ₁) k := rfl

/-- Two-phase continuous piecewise-linear approximating switching instant $t_{1_k}$. -/
noncomputable def minTimeApproxSwitchTime (ε u₀ θ₀ θ₁ : ℝ) (k : ℕ) : ℝ :=
  if θ₀ < θ₁ then approxSaturatedLQSwitchTime ε u₀ θ₀ θ₁ k
  else approxSaturatedLQSwitchTime ε (-u₀) (-θ₀) (-θ₁) k

lemma minTimeApproxSwitchTime_def (ε u₀ θ₀ θ₁ : ℝ) :
    minTimeApproxSwitchTime ε u₀ θ₀ θ₁ = fun k ↦
      if θ₀ < θ₁ then approxSaturatedLQSwitchTime ε u₀ θ₀ θ₁ k
      else approxSaturatedLQSwitchTime ε (-u₀) (-θ₀) (-θ₁) k := rfl

@[simp, grind =]
lemma minTimeApproxSwitchTime_apply (ε u₀ θ₀ θ₁ : ℝ) (k : ℕ) :
    minTimeApproxSwitchTime ε u₀ θ₀ θ₁ k =
      if θ₀ < θ₁ then approxSaturatedLQSwitchTime ε u₀ θ₀ θ₁ k
      else approxSaturatedLQSwitchTime ε (-u₀) (-θ₀) (-θ₁) k := rfl

/-- Two-phase continuous piecewise-linear approximating control $u_k(t)$ satisfying
$u_k(0) = u_k(t_{f_k}) = u_0$ and $u_k(t) \in [-\varepsilon, \varepsilon]$. -/
noncomputable def minTimeApproxControl (ε u₀ θ₀ θ₁ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  if θ₀ < θ₁ then approxSaturatedLQControl ε u₀ θ₀ θ₁ k t
  else -approxSaturatedLQControl ε (-u₀) (-θ₀) (-θ₁) k t

lemma minTimeApproxControl_def (ε u₀ θ₀ θ₁ : ℝ) (k : ℕ) :
    minTimeApproxControl ε u₀ θ₀ θ₁ k = fun t ↦
      if θ₀ < θ₁ then approxSaturatedLQControl ε u₀ θ₀ θ₁ k t
      else -approxSaturatedLQControl ε (-u₀) (-θ₀) (-θ₁) k t := rfl

@[simp, grind =]
lemma minTimeApproxControl_apply (ε u₀ θ₀ θ₁ : ℝ) (k : ℕ) (t : ℝ) :
    minTimeApproxControl ε u₀ θ₀ θ₁ k t =
      if θ₀ < θ₁ then approxSaturatedLQControl ε u₀ θ₀ θ₁ k t
      else -approxSaturatedLQControl ε (-u₀) (-θ₀) (-θ₁) k t := rfl

/-- Two-phase continuous piecewise-linear approximating trajectory $\theta_k(t) = \theta_0 +
\int_0^t u_k(s)\,ds$. -/
noncomputable def minTimeApproxState (ε u₀ θ₀ θ₁ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  if θ₀ < θ₁ then approxSaturatedLQState ε u₀ θ₀ θ₁ k t
  else -approxSaturatedLQState ε (-u₀) (-θ₀) (-θ₁) k t

lemma minTimeApproxState_def (ε u₀ θ₀ θ₁ : ℝ) (k : ℕ) :
    minTimeApproxState ε u₀ θ₀ θ₁ k = fun t ↦
      if θ₀ < θ₁ then approxSaturatedLQState ε u₀ θ₀ θ₁ k t
      else -approxSaturatedLQState ε (-u₀) (-θ₀) (-θ₁) k t := rfl

@[simp, grind =]
lemma minTimeApproxState_apply (ε u₀ θ₀ θ₁ : ℝ) (k : ℕ) (t : ℝ) :
    minTimeApproxState ε u₀ θ₀ θ₁ k t =
      if θ₀ < θ₁ then approxSaturatedLQState ε u₀ θ₀ θ₁ k t
      else -approxSaturatedLQState ε (-u₀) (-θ₀) (-θ₁) k t := rfl

private lemma approxSaturatedLQState_at_switchTime {ε u₀ θ₀ θ₁ : ℝ}
    (hε : 0 < ε) (hu₀ : u₀ ∈ Icc (-ε) ε) (hθ : θ₀ < θ₁) (k : ℕ) :
    let sw := approxSaturatedLQSwitchTime ε u₀ θ₀ θ₁ k
    0 < sw ∧ sw < approxSaturatedLQFinalTime ε θ₀ θ₁ k ∧
      approxSaturatedLQState ε u₀ θ₀ θ₁ k sw = θ₁ := by
  intro sw
  set δ := approxSaturatedLQStep ε θ₀ θ₁ k
  set tfk := approxSaturatedLQFinalTime ε θ₀ θ₁ k
  have hd_pos : 0 < δ := by dsimp only [δ]; rw [approxSaturatedLQStep_apply]; positivity
  have hd_le : δ ≤ ((θ₁ - θ₀) / ε) / 4 := by
    dsimp only [δ]; rw [approxSaturatedLQStep_apply]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_pos k
    calc (θ₁ - θ₀) / (4 * ε * ((k : ℝ) + 1)) ≤ (θ₁ - θ₀) / (4 * ε * 1) :=
          div_le_div_of_nonneg_left (sub_pos.mpr hθ).le (by positivity) (by nlinarith)
      _ = ((θ₁ - θ₀) / ε) / 4 := by ring
  have hc0 : 0 ≤ (ε - u₀) / (2 * ε) := div_nonneg (by linarith [hu₀.2]) (by linarith)
  have hc1 : (ε - u₀) / (2 * ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hu₀.1])
  have hc1_mul : (ε - u₀) / (2 * ε) * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hc1 hd_pos.le
  have hbase : 0 < (θ₁ - θ₀) / ε := div_pos (sub_pos.mpr hθ) hε
  have hδ_lt_sw : δ < sw := by
    dsimp only [sw]; rw [approxSaturatedLQSwitchTime_apply]; nlinarith
  have hsw_lt_tfk : sw < tfk := by
    dsimp only [sw, tfk]
    rw [approxSaturatedLQSwitchTime_apply, approxSaturatedLQFinalTime_apply]
    have h2 : 2 * (θ₁ - θ₀) / ε = 2 * ((θ₁ - θ₀) / ε) := by ring
    linarith
  have hi : ∀ a b, IntervalIntegrable (approxSaturatedLQControl ε u₀ θ₀ θ₁ k) volume a b := by
    obtain ⟨hreg, _⟩ := approxSaturatedLQ_converges hε hu₀ hθ 0 0
    exact fun a b ↦ (hreg k).1.intervalIntegrable a b
  have hc1 : (∫ s in (0 : ℝ)..δ, approxSaturatedLQControl ε u₀ θ₀ θ₁ k s) =
      ∫ s in (0 : ℝ)..δ, (u₀ + (ε - u₀) / δ * s) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le hd_pos.le] at hs
    rw [approxSaturatedLQControl_apply]; dsimp only
    split_ifs <;> first | rfl | linarith [hs.1, hs.2]
  have hc2 : (∫ s in δ..sw, approxSaturatedLQControl ε u₀ θ₀ θ₁ k s) =
      ∫ _ in δ..sw, ε := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le hδ_lt_sw.le] at hs
    rw [approxSaturatedLQControl_apply]; dsimp only
    split_ifs <;> first | rfl | linarith [hs.1, hs.2]
  have hlin : (∫ s in (0 : ℝ)..δ, (u₀ + (ε - u₀) / δ * s)) = (u₀ + ε) / 2 * δ := by
    have hd : ∀ s : ℝ, HasDerivAt (fun r ↦ u₀ * r + ((ε - u₀) / δ) * r ^ 2 / 2)
        (u₀ + (ε - u₀) / δ * s) s := fun s ↦ by
      have h1 := (hasDerivAt_id' s).const_mul u₀
      have h2 := (((hasDerivAt_id' s).pow 2).const_mul ((ε - u₀) / δ)).div_const 2
      exact ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 δ)]
    field_simp [hd_pos.ne']; ring
  refine ⟨hd_pos.trans hδ_lt_sw, hsw_lt_tfk, ?_⟩
  rw [approxSaturatedLQState_apply,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 δ) (hi δ sw),
    hc1, hc2, hlin, intervalIntegral.integral_const, smul_eq_mul]
  dsimp only [sw, δ]
  rw [approxSaturatedLQSwitchTime_apply, approxSaturatedLQStep_apply]
  field_simp [hε.ne']; ring

/-- **Continuous piecewise-linear approximation theorem & Proposition 2 (`\label{convtraiett}`).**
For any $0 < \varepsilon$, $u_0 \in [-\varepsilon, \varepsilon]$, and $\theta_0 \ne \theta_1$, the
continuous piecewise-linear controls $u_k$ satisfy $u_k(0) = u_k(t_{f_k}) = u_0$,
$u_k(t) \in [-\varepsilon, \varepsilon]$, $\theta_k(t_{1_k}) = \theta_1$,
$\theta_k(t_{f_k}) = \theta_0$, $t_{f_k} \to t_f = 2 |\theta_0 - \theta_1| / \varepsilon$,
$u_k \to u$ in $L^1([0, t_f])$, and $\theta_k \to \theta$ uniformly on $[0, t_f]$. -/
theorem minTimeApprox_converges {ε u₀ θ₀ θ₁ : ℝ}
    (hε : 0 < ε) (hu₀ : u₀ ∈ Icc (-ε) ε) (hne : θ₀ ≠ θ₁) :
    let tf := minTimeTotalDuration ε θ₀ θ₁
    let u := minTimeTwoPhaseControl ε θ₀ θ₁
    let θ := minTimeTwoPhaseState ε θ₀ θ₁
    let u_k := minTimeApproxControl ε u₀ θ₀ θ₁
    let θ_k := minTimeApproxState ε u₀ θ₀ θ₁
    let t₁_k := minTimeApproxSwitchTime ε u₀ θ₀ θ₁
    let tf_k := minTimeApproxFinalTime ε θ₀ θ₁
    (∀ k, 0 < t₁_k k ∧ t₁_k k < tf_k k ∧
      Continuous (u_k k) ∧ Continuous (θ_k k) ∧ (∀ t, u_k k t ∈ Icc (-ε) ε) ∧
      u_k k 0 = u₀ ∧ u_k k (tf_k k) = u₀ ∧
      (∀ t ∈ Icc 0 (tf_k k), θ_k k t = θ₀ + ∫ s in (0 : ℝ)..t, u_k k s) ∧
      θ_k k (t₁_k k) = θ₁ ∧ θ_k k (tf_k k) = θ₀) ∧
    Tendsto tf_k atTop (𝓝 tf) ∧
    Tendsto (fun k ↦ ∫ s in (0 : ℝ)..tf, |u_k k s - u s|) atTop (𝓝 0) ∧
    TendstoUniformlyOn θ_k θ atTop (Icc 0 tf) := by
  intro tf u θ u_k θ_k t₁_k tf_k
  rcases hne.lt_or_gt with hlt | hgt
  · have htf_eq : tf = 2 * (θ₁ - θ₀) / ε := by
      dsimp only [tf]; rw [minTimeTotalDuration_apply, abs_of_neg (sub_neg.mpr hlt)]; ring
    obtain ⟨hreg, htf_c, hu2_c, hθ_u, _, _⟩ := approxSaturatedLQ_converges hε hu₀ hlt 0 0
    have hsw := fun k ↦ approxSaturatedLQState_at_switchTime hε hu₀ hlt k
    refine ⟨fun k ↦ ?_, ?_, ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5, _, h7⟩ := hreg k
      obtain ⟨hs1, hs2, hs3⟩ := hsw k
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [t₁_k]; rw [minTimeApproxSwitchTime_apply,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]; exact hs1
      · dsimp only [t₁_k, tf_k]
        rw [minTimeApproxSwitchTime_apply, minTimeApproxFinalTime_apply,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
        exact hs2
      · rw [show u_k k = approxSaturatedLQControl ε u₀ θ₀ θ₁ k from funext fun t ↦ by
          dsimp only [u_k]; rw [minTimeApproxControl_apply,
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]]
        exact h1
      · rw [show θ_k k = approxSaturatedLQState ε u₀ θ₀ θ₁ k from funext fun t ↦ by
          dsimp only [θ_k]; rw [minTimeApproxState_apply,
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]]
        exact h2
      · intro t; dsimp only [u_k]; rw [minTimeApproxControl_apply,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]; exact h3 t
      · dsimp only [u_k]; rw [minTimeApproxControl_apply,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]; exact h4
      · dsimp only [u_k, tf_k]
        rw [minTimeApproxControl_apply, minTimeApproxFinalTime_apply,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
        exact h5
      · intro t _
        dsimp only [θ_k, u_k]
        rw [minTimeApproxState_apply,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt)), approxSaturatedLQState_apply]
        congr 1; refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
        rw [minTimeApproxControl_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
      · dsimp only [θ_k, t₁_k]
        rw [minTimeApproxState_apply, minTimeApproxSwitchTime_apply,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
        exact hs3
      · dsimp only [θ_k, tf_k]
        rw [minTimeApproxState_apply, minTimeApproxFinalTime_apply,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
        exact h7
    · rw [htf_eq, show tf_k = approxSaturatedLQFinalTime ε θ₀ θ₁ from funext fun k ↦ by
        dsimp only [tf_k]; rw [minTimeApproxFinalTime_apply,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]]
      exact htf_c
    · have hfn : (fun k ↦ ∫ s in (0 : ℝ)..tf, |u_k k s - u s|) =
          fun k ↦ ∫ s in (0 : ℝ)..(2 * (θ₁ - θ₀) / ε),
            |approxSaturatedLQControl ε u₀ θ₀ θ₁ k s - saturatedTwoPhaseLQControl ε θ₀ θ₁ s| :=
        funext fun k ↦ by
          rw [htf_eq]; refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
          dsimp only [u_k, u]; rw [minTimeApproxControl_apply, minTimeTwoPhaseControl_apply,
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt)),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
      rw [hfn]
      exact tendsto_integral_abs_sub_of_tendsto_eLpNorm_two
        (div_nonneg (by linarith) hε.le)
        (fun k ↦ memLp_of_bounded
          (Eventually.of_forall fun s ↦ (hreg k).2.2.1 s)
          (hreg k).1.aestronglyMeasurable 2)
        (memLp_of_bounded
          (Eventually.of_forall fun s ↦
            show saturatedTwoPhaseLQControl ε θ₀ θ₁ s ∈ Icc (-ε) ε by
              rw [saturatedTwoPhaseLQControl_apply]
              split_ifs <;> exact ⟨by linarith, by linarith⟩)
          (Measurable.ite measurableSet_Iic measurable_const
            measurable_const).aestronglyMeasurable 2)
        hu2_c
    · rw [htf_eq, show θ = saturatedTwoPhaseLQState ε θ₀ θ₁ from funext fun t ↦ by
        dsimp only [θ]
        rw [minTimeTwoPhaseState_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]]
      exact hθ_u.congr (Eventually.of_forall fun k t _ ↦ by
        dsimp only [θ_k]
        rw [minTimeApproxState_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))])
  · have hnot : ¬ θ₀ < θ₁ := not_lt.mpr hgt.le
    have hneg : -θ₀ < -θ₁ := neg_lt_neg hgt
    have hnu₀ : -u₀ ∈ Icc (-ε) ε := ⟨by linarith [hu₀.2], by linarith [hu₀.1]⟩
    have htf_eq : tf = 2 * (-θ₁ - -θ₀) / ε := by
      dsimp only [tf]; rw [minTimeTotalDuration_apply, abs_of_pos (sub_pos.mpr hgt)]; ring
    obtain ⟨hreg, htf_c, hu2_c, hθ_u, _, _⟩ := approxSaturatedLQ_converges hε hnu₀ hneg 0 0
    have hsw := fun k ↦ approxSaturatedLQState_at_switchTime hε hnu₀ hneg k
    refine ⟨fun k ↦ ?_, ?_, ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5, _, h7⟩ := hreg k
      obtain ⟨hs1, hs2, hs3⟩ := hsw k
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [t₁_k]
        rw [minTimeApproxSwitchTime_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]
        exact hs1
      · dsimp only [t₁_k, tf_k]
        rw [minTimeApproxSwitchTime_apply, minTimeApproxFinalTime_apply,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]
        exact hs2
      · rw [show u_k k = fun t ↦ -approxSaturatedLQControl ε (-u₀) (-θ₀) (-θ₁) k t from
          funext fun t ↦ by
            dsimp only [u_k]
            rw [minTimeApproxControl_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]]
        exact h1.neg
      · rw [show θ_k k = fun t ↦ -approxSaturatedLQState ε (-u₀) (-θ₀) (-θ₁) k t from
          funext fun t ↦ by
            dsimp only [θ_k]
            rw [minTimeApproxState_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]]
        exact h2.neg
      · intro t; dsimp only [u_k]
        rw [minTimeApproxControl_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]
        have hb := h3 t; exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
      · dsimp only [u_k]
        rw [minTimeApproxControl_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
          h4, neg_neg]
      · dsimp only [u_k, tf_k]
        rw [minTimeApproxControl_apply, minTimeApproxFinalTime_apply,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), h5, neg_neg]
      · intro t _
        dsimp only [θ_k, u_k]
        rw [minTimeApproxState_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
          approxSaturatedLQState_apply]
        have hcongr : (∫ s in (0 : ℝ)..t, minTimeApproxControl ε u₀ θ₀ θ₁ k s) =
            -∫ s in (0 : ℝ)..t, approxSaturatedLQControl ε (-u₀) (-θ₀) (-θ₁) k s := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
          rw [minTimeApproxControl_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]
        rw [hcongr]; ring
      · dsimp only [θ_k, t₁_k]
        rw [minTimeApproxState_apply, minTimeApproxSwitchTime_apply,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), hs3, neg_neg]
      · dsimp only [θ_k, tf_k]
        rw [minTimeApproxState_apply, minTimeApproxFinalTime_apply,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), h7, neg_neg]
    · rw [htf_eq, show tf_k = approxSaturatedLQFinalTime ε (-θ₀) (-θ₁) from funext fun k ↦ by
        dsimp only [tf_k]
        rw [minTimeApproxFinalTime_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]]
      exact htf_c
    · have hfn : (fun k ↦ ∫ s in (0 : ℝ)..tf, |u_k k s - u s|) =
          fun k ↦ ∫ s in (0 : ℝ)..(2 * (-θ₁ - -θ₀) / ε),
            |approxSaturatedLQControl ε (-u₀) (-θ₀) (-θ₁) k s -
              saturatedTwoPhaseLQControl ε (-θ₀) (-θ₁) s| :=
        funext fun k ↦ by
          rw [htf_eq]; refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
          dsimp only [u_k, u]
          rw [minTimeApproxControl_apply, minTimeTwoPhaseControl_apply,
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
            show -approxSaturatedLQControl ε (-u₀) (-θ₀) (-θ₁) k s -
              -saturatedTwoPhaseLQControl ε (-θ₀) (-θ₁) s =
              -(approxSaturatedLQControl ε (-u₀) (-θ₀) (-θ₁) k s -
                saturatedTwoPhaseLQControl ε (-θ₀) (-θ₁) s) by ring, abs_neg]
      rw [hfn]
      exact tendsto_integral_abs_sub_of_tendsto_eLpNorm_two
        (div_nonneg (by linarith) hε.le)
        (fun k ↦ memLp_of_bounded
          (Eventually.of_forall fun s ↦ (hreg k).2.2.1 s)
          (hreg k).1.aestronglyMeasurable 2)
        (memLp_of_bounded
          (Eventually.of_forall fun s ↦
            show saturatedTwoPhaseLQControl ε (-θ₀) (-θ₁) s ∈ Icc (-ε) ε by
              rw [saturatedTwoPhaseLQControl_apply]
              split_ifs <;> exact ⟨by linarith, by linarith⟩)
          (Measurable.ite measurableSet_Iic measurable_const
            measurable_const).aestronglyMeasurable 2)
        hu2_c
    · rw [htf_eq, show θ = -saturatedTwoPhaseLQState ε (-θ₀) (-θ₁) from funext fun t ↦ by
        dsimp only [θ]
        rw [minTimeTwoPhaseState_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]
        rfl]
      have hneg_u := hθ_u.neg
      exact hneg_u.congr (Eventually.of_forall fun k t _ ↦ by
        dsimp only [θ_k]
        rw [minTimeApproxState_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))]
        rfl)

end ContinuousApproximation

/-! ### 4. Proposition 1 (`\label{NoExist}`): non-existence of a continuous optimal control -/

section ContinuousNonExistence

/-- Admissibility for the original continuous-control minimum-time problem (`\label{Initial}`):
$u \in C^0([0, t_f])$, $u(0) = u(t_f) = u_0$, $u(t) \in [-\varepsilon, \varepsilon]$, and
$\theta(0) = \theta_0 \to \theta(t_1) = \theta_1 \to \theta(t_f) = \theta_0$. -/
def IsContinuousMinTimeAdmissible (ε u₀ θ₀ θ₁ t₁ tf : ℝ) (θ u : ℝ → ℝ) : Prop :=
  0 ≤ t₁ ∧ t₁ ≤ tf ∧ ContinuousOn u (Icc 0 tf) ∧
    u 0 = u₀ ∧ u tf = u₀ ∧ (∀ t ∈ Icc 0 tf, u t ∈ Icc (-ε) ε) ∧
    (∀ t ∈ Icc 0 tf, θ t = θ₀ + ∫ s in (0 : ℝ)..t, u s) ∧
    θ t₁ = θ₁ ∧ θ tf = θ₀

lemma isContinuousMinTimeAdmissible_def (ε u₀ θ₀ θ₁ t₁ tf : ℝ) (θ u : ℝ → ℝ) :
    IsContinuousMinTimeAdmissible ε u₀ θ₀ θ₁ t₁ tf θ u =
      (0 ≤ t₁ ∧ t₁ ≤ tf ∧ ContinuousOn u (Icc 0 tf) ∧
        u 0 = u₀ ∧ u tf = u₀ ∧ (∀ t ∈ Icc 0 tf, u t ∈ Icc (-ε) ε) ∧
        (∀ t ∈ Icc 0 tf, θ t = θ₀ + ∫ s in (0 : ℝ)..t, u s) ∧
        θ t₁ = θ₁ ∧ θ tf = θ₀) := rfl

@[simp, grind =]
lemma isContinuousMinTimeAdmissible_iff {ε u₀ θ₀ θ₁ t₁ tf : ℝ} {θ u : ℝ → ℝ} :
    IsContinuousMinTimeAdmissible ε u₀ θ₀ θ₁ t₁ tf θ u ↔
      0 ≤ t₁ ∧ t₁ ≤ tf ∧ ContinuousOn u (Icc 0 tf) ∧
        u 0 = u₀ ∧ u tf = u₀ ∧ (∀ t ∈ Icc 0 tf, u t ∈ Icc (-ε) ε) ∧
        (∀ t ∈ Icc 0 tf, θ t = θ₀ + ∫ s in (0 : ℝ)..t, u s) ∧
        θ t₁ = θ₁ ∧ θ tf = θ₀ := Iff.rfl

private lemma eq_const_at_right_of_ae_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hae : ∀ᵐ s ∂volume.restrict (Ioo a b), f s = c) : f b = c := by
  have heq : EqOn f (fun _ ↦ c) (Ioo a b) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hcont.mono Ioo_subset_Icc_self) continuousOn_const
  refine eq_of_forall_dist_le fun η hη ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hcont b ⟨hab.le, le_rfl⟩ η hη
  let s := max ((a + b) / 2) (b - δ / 2)
  have hs_mem : s ∈ Ioo a b := by
    dsimp only [s]
    refine ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) (by linarith)⟩
  have hs_dist : dist s b < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_mem.2)]
    dsimp only [s]
    have hge : b - δ / 2 ≤ max ((a + b) / 2) (b - δ / 2) := le_max_right _ _
    linarith
  have hfs : f s = c := heq hs_mem
  rw [← hfs]
  rw [dist_comm]; exact (hδ s (Ioo_subset_Icc_self hs_mem) hs_dist).le

private lemma eq_const_at_left_of_ae_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hae : ∀ᵐ s ∂volume.restrict (Ioo a b), f s = c) : f a = c := by
  have heq : EqOn f (fun _ ↦ c) (Ioo a b) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hcont.mono Ioo_subset_Icc_self) continuousOn_const
  refine eq_of_forall_dist_le fun η hη ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hcont a ⟨le_rfl, hab.le⟩ η hη
  let s := min ((a + b) / 2) (a + δ / 2)
  have hs_mem : s ∈ Ioo a b := by
    dsimp only [s]
    refine ⟨lt_min (by linarith) (by linarith), min_lt_of_left_lt (by linarith)⟩
  have hs_dist : dist s a < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_mem.1)]
    dsimp only [s]
    have hle : min ((a + b) / 2) (a + δ / 2) ≤ a + δ / 2 := min_le_right _ _
    linarith
  have hfs : f s = c := heq hs_mem
  rw [← hfs]
  rw [dist_comm]; exact (hδ s (Ioo_subset_Icc_self hs_mem) hs_dist).le

/-- Every continuous admissible control realizing a nontrivial switching angle $\theta_1 \ne
\theta_0$ requires strictly more time than the relaxed infimum $2 |\theta_0 - \theta_1| /
\varepsilon$ (since achieving equality forces an essential jump discontinuity at $t_1$). -/
theorem minTimeTotalDuration_lt_of_isContinuousMinTimeAdmissible
    {ε u₀ θ₀ θ₁ t₁ tf : ℝ} {θ u : ℝ → ℝ}
    (hε : 0 < ε) (hne : θ₀ ≠ θ₁)
    (hadm : IsContinuousMinTimeAdmissible ε u₀ θ₀ θ₁ t₁ tf θ u) :
    minTimeTotalDuration ε θ₀ θ₁ < tf := by
  obtain ⟨ht₁, htf, hu_cont, _, _, hu_bnd, hθ_eq, hθ₁, hθf⟩ := hadm
  have h0tf : 0 ≤ tf := ht₁.trans htf
  have hu_int : IntervalIntegrable u volume 0 tf :=
    (hu_cont.mono (by rw [uIcc_of_le h0tf])).intervalIntegrable
  have hu_ae_bnd : ∀ᵐ s ∂volume.restrict (Icc 0 tf), u s ∈ Icc (-ε) ε :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hu_bnd)
  obtain ⟨h1, h2, hle⟩ :=
    minTimeTwoPhase_optimal hε ht₁ htf hu_int hu_ae_bnd hθ_eq hθ₁ hθf
  refine lt_of_le_of_ne hle fun hTeq ↦ ?_
  have ht₁_eq : t₁ = |θ₀ - θ₁| / ε := by
    rw [minTimeTotalDuration_eq_add, minTimeDuration1_apply, minTimeDuration2_apply] at hTeq
    rw [minTimeDuration1_apply] at h1
    rw [minTimeDuration2_apply] at h2
    linarith
  have ht₂_eq : tf - t₁ = |θ₀ - θ₁| / ε := by
    rw [minTimeTotalDuration_eq_add, minTimeDuration1_apply, minTimeDuration2_apply] at hTeq
    linarith
  have ht₁_pos : 0 < t₁ := by
    rw [ht₁_eq]; exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) hε
  have ht₂_pos : 0 < tf - t₁ := by
    rw [ht₂_eq]; exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) hε
  have hu₁ : IntervalIntegrable u volume 0 t₁ :=
    hu_int.mono_set (by rw [uIcc_of_le ht₁, uIcc_of_le h0tf]; exact Icc_subset_Icc_right htf)
  have hu₂ : IntervalIntegrable u volume t₁ tf :=
    hu_int.mono_set (by rw [uIcc_of_le htf, uIcc_of_le h0tf]; exact Icc_subset_Icc_left ht₁)
  have hadm₁ : IsMinTimeSubproblemAdmissible ε θ₀ θ₁ t₁ θ u :=
    ⟨ht₁, hu₁, ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right htf) hu_ae_bnd,
      fun t ht ↦ hθ_eq t ⟨ht.1, ht.2.trans htf⟩, hθ₁⟩
  have hθ_shift : ∀ s ∈ Icc 0 (tf - t₁),
      θ (t₁ + s) = θ₁ + ∫ r in (0 : ℝ)..s, u (t₁ + r) := fun s hs ↦ by
    have hts : t₁ + s ∈ Icc 0 tf := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hu_t₁s : IntervalIntegrable u volume t₁ (t₁ + s) :=
      hu₂.mono_set (by
        rw [uIcc_of_le (by linarith [hs.1]), uIcc_of_le htf]
        exact Icc_subset_Icc_right (by linarith [hs.2]))
    have hadj := intervalIntegral.integral_add_adjacent_intervals hu₁ hu_t₁s
    rw [hθ_eq (t₁ + s) hts, ← hadj, ← add_assoc, ← hθ_eq t₁ ⟨ht₁, htf⟩, hθ₁,
      intervalIntegral.integral_comp_add_left]
    simp
  have hu_shift : IntervalIntegrable (fun r ↦ u (t₁ + r)) volume 0 (tf - t₁) := by
    have h := hu₂.comp_add_left t₁; simpa only [sub_self, add_sub_cancel] using h
  have hu_shift_bnd : ∀ᵐ r ∂volume.restrict (Icc 0 (tf - t₁)), u (t₁ + r) ∈ Icc (-ε) ε :=
    (ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun r hr ↦ hu_bnd (t₁ + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hadm₂ : IsMinTimeSubproblemAdmissible ε θ₁ θ₀ (tf - t₁)
      (fun s ↦ θ (t₁ + s)) (fun r ↦ u (t₁ + r)) :=
    ⟨sub_nonneg.mpr htf, hu_shift, hu_shift_bnd, hθ_shift, by simp [add_sub_cancel, hθf]⟩
  have hae₁ := ((minTimeSubproblem1_optimal hε).2 hadm₁).2.mp
    (by rw [minTimeDuration1_apply]; exact ht₁_eq)
  have hae₂ := ((minTimeSubproblem2_optimal hε).2 hadm₂).2.mp
    (by rw [minTimeDuration2_apply]; exact ht₂_eq)
  have h1_eq : u t₁ = if θ₁ < θ₀ then -ε else ε := by
    refine eq_const_at_right_of_ae_Ioo ht₁_pos
      (hu_cont.mono (Icc_subset_Icc_right htf)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hae₁] with s hs
    simpa only [minTimeControl1_apply] using hs
  have h2_eq : u t₁ = if θ₁ < θ₀ then ε else -ε := by
    have hu_shift_cont : ContinuousOn (fun r ↦ u (t₁ + r)) (Icc 0 (tf - t₁)) :=
      hu_cont.comp (continuous_const.add continuous_id).continuousOn
        fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h0 := eq_const_at_left_of_ae_Ioo ht₂_pos hu_shift_cont (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hae₂] with r hr
      simpa only [minTimeControl2_apply] using hr)
    simpa only [add_zero] using h0
  rw [h1_eq] at h2_eq
  split_ifs at h2_eq <;> linarith

/-- **Proposition 1 (`\label{NoExist}`, lines 264–272): non-existence of continuous optimal
control.** For $0 < \varepsilon$, $u_0 \in [-\varepsilon, \varepsilon]$, $\theta_0 \ne \theta_1$:
1. Every continuous admissible control has duration strictly greater than
   $t_f^* = 2 |\theta_0 - \theta_1| / \varepsilon$.
2. The infimum of admissible durations over continuous controls equals $t_f^*$.
3. Consequently, no continuous control achieves the minimum time. -/
theorem no_continuous_minTime_optimal_control {ε u₀ θ₀ θ₁ : ℝ}
    (hε : 0 < ε) (hu₀ : u₀ ∈ Icc (-ε) ε) (hne : θ₀ ≠ θ₁) :
    let TSet := {tf : ℝ | ∃ t₁ θ u, IsContinuousMinTimeAdmissible ε u₀ θ₀ θ₁ t₁ tf θ u}
    (∀ tf ∈ TSet, minTimeTotalDuration ε θ₀ θ₁ < tf) ∧
      TSet.Nonempty ∧ BddBelow TSet ∧
      sInf TSet = minTimeTotalDuration ε θ₀ θ₁ ∧
      ¬ ∃ tf ∈ TSet, ∀ tf' ∈ TSet, tf ≤ tf' := by
  intro TSet
  obtain ⟨hreg, htf_c, _, _⟩ := minTimeApprox_converges hε hu₀ hne
  have hmem : ∀ k : ℕ, minTimeApproxFinalTime ε θ₀ θ₁ k ∈ TSet := fun k ↦ by
    obtain ⟨h1, h2, h3, _, h5, h6, h7, h8, h9, h10⟩ := hreg k
    exact ⟨minTimeApproxSwitchTime ε u₀ θ₀ θ₁ k, minTimeApproxState ε u₀ θ₀ θ₁ k,
      minTimeApproxControl ε u₀ θ₀ θ₁ k,
      h1.le, h2.le, h3.continuousOn, h6, h7, fun t _ ↦ h5 t, h8, h9, h10⟩
  have hstrict : ∀ tf ∈ TSet, minTimeTotalDuration ε θ₀ θ₁ < tf := fun tf ⟨t₁, θ, u, hadm⟩ ↦
    minTimeTotalDuration_lt_of_isContinuousMinTimeAdmissible hε hne hadm
  have hne_set : TSet.Nonempty := ⟨_, hmem 0⟩
  have hbdd : BddBelow TSet := ⟨minTimeTotalDuration ε θ₀ θ₁, fun tf htf ↦ (hstrict tf htf).le⟩
  have hinf_eq : sInf TSet = minTimeTotalDuration ε θ₀ θ₁ := by
    refine le_antisymm ?_ (le_csInf hne_set fun tf htf ↦ (hstrict tf htf).le)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨k, hk⟩ := ((tendsto_order.mp htf_c).2 (minTimeTotalDuration ε θ₀ θ₁ + δ)
      (by linarith)).exists
    exact (csInf_le hbdd (hmem k)).trans hk.le
  refine ⟨hstrict, hne_set, hbdd, hinf_eq, ?_⟩
  rintro ⟨tf, htf, hmin⟩
  have hle : tf ≤ sInf TSet := le_csInf hne_set hmin
  rw [hinf_eq] at hle
  linarith [hstrict tf htf]

end ContinuousNonExistence

end Papers.arxiv_1903_00557
