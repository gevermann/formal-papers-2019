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

public import PaperLib.Optimization.Control.BoxControl

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Linear-Quadratic Optimal Control Subproblems, Calibration, and Optimal Regimes

Section IV (before continuous `L²` approximation and `B = 0`) of Maggistro and Zoppello
(`arXiv:1903.00557v1`): relaxed `L²` LQ subproblems on `[0, T]` with box `[-ε, ε]`, Pontryagin
Hamiltonian minimization and unconstrained exponential extremals, global free-horizon optimality
via a unified `C¹` calibration potential across the saturated, pure-exponential, and mixed regimes,
plus an exact counterexample and repaired optimal pair for the mixed regime.

## Main declarations

- `Papers.«arxiv-1903.00557».IsLQSubproblemAdmissible`, `Papers.«arxiv-1903.00557».lqRunningCost`,
  `Papers.«arxiv-1903.00557».lqSubproblemCost`,
  `Papers.«arxiv-1903.00557».lqHamiltonian`, `Papers.«arxiv-1903.00557».lqSatThreshold`,
  `Papers.«arxiv-1903.00557».isMinOn_lqHamiltonian`,
  `Papers.«arxiv-1903.00557».isMinOn_lqHamiltonian_iff`,
  `Papers.«arxiv-1903.00557».unconstrainedLQControl1`,
  `Papers.«arxiv-1903.00557».unconstrainedLQControl2`,
  `Papers.«arxiv-1903.00557».unconstrainedLQExtremal1_properties`,
  `Papers.«arxiv-1903.00557».unconstrainedLQExtremal2_properties`,
  `Papers.«arxiv-1903.00557».unconstrainedLQControl1_le_iff`,
  `Papers.«arxiv-1903.00557».gt_eps_unconstrainedLQControl1_of_pos`,
  `Papers.«arxiv-1903.00557».le_unconstrainedLQControl2_iff`.
- `Papers.«arxiv-1903.00557».lqCalibrationPotential`,
  `Papers.«arxiv-1903.00557».contDiff_lqCalibrationPotential`,
  `Papers.«arxiv-1903.00557».lqCalibrationPotential_sub_le_lqSubproblemCost`,
  `Papers.«arxiv-1903.00557».lqCalibrationPotential_sub_le_lqSubproblemCost_symm`,
  `Papers.«arxiv-1903.00557».saturatedLQ1_optimal`,
  `Papers.«arxiv-1903.00557».saturatedLQ2_optimal`, `Papers.«arxiv-1903.00557».pureExpLQ1_optimal`,
  `Papers.«arxiv-1903.00557».pureExpLQ2_optimal`.
- `Papers.«arxiv-1903.00557».paperLQSwitchTime2`, `Papers.«arxiv-1903.00557».paperLQControl2`,
  `Papers.«arxiv-1903.00557».paperLQTime2`,
  `Papers.«arxiv-1903.00557».terminalAngle_paperLQControl2_eq`,
  `Papers.«arxiv-1903.00557».terminalAngle_paperLQControl2_gt`,
  `Papers.«arxiv-1903.00557».not_isLQSubproblemAdmissible_paperLQ2_counterexample`,
  `Papers.«arxiv-1903.00557».repairedLQSwitch2`,
  `Papers.«arxiv-1903.00557».repairedLQTime2`, `Papers.«arxiv-1903.00557».repairedLQControl1`,
  `Papers.«arxiv-1903.00557».repairedLQControl2`,
  `Papers.«arxiv-1903.00557».repairedLQ1_optimal`, `Papers.«arxiv-1903.00557».repairedLQ2_optimal`.

## Source correspondence

`IEEEletters2.tex`, Section IV (lines 580–738):
`\label{quadratic}` and `\label{quadraticfirst}` (lines 582–604); Hamiltonian minimization and
unconstrained extremals (lines 607–622, 697–700); `\label{condizione1}` and
`\label{controllo1caso}` (lines 626–667, 728, 736); mixed-regime switching and horizon formulas
(lines 706–709, 727, 735). See `README.md` (`## Formalization Notes`) for details on the
mixed-regime counterexample and repaired optimal pair.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_1903_00557

open Dynamics

/-! ### 1. Admissible Carathéodory `L²` pairs, LQ cost, and Pontryagin Hamiltonian -/

section CoreDefs

/-- `L²` Carathéodory admissible angle-control pair on `[0, T]` with box `[-ε, ε]`. -/
def IsLQSubproblemAdmissible (ε θ_init θ_fin T : ℝ) (θ u : ℝ → ℝ) : Prop :=
  0 ≤ T ∧ MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (Set.Icc 0 T)) ∧
    (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 T), u t ∈ Set.Icc (-ε) ε) ∧
    (∀ t ∈ Set.Icc 0 T, θ t = θ_init + ∫ s in (0 : ℝ)..t, u s) ∧ θ T = θ_fin

lemma isLQSubproblemAdmissible_def (ε θ_init θ_fin T : ℝ) (θ u : ℝ → ℝ) :
    IsLQSubproblemAdmissible ε θ_init θ_fin T θ u = (0 ≤ T ∧
      MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (Set.Icc 0 T)) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 T), u t ∈ Set.Icc (-ε) ε) ∧
      (∀ t ∈ Set.Icc 0 T, θ t = θ_init + ∫ s in (0 : ℝ)..t, u s) ∧ θ T = θ_fin) := rfl

@[simp, grind =] lemma isLQSubproblemAdmissible_iff {ε θ_init θ_fin T : ℝ} {θ u : ℝ → ℝ} :
    IsLQSubproblemAdmissible ε θ_init θ_fin T θ u ↔ 0 ≤ T ∧
      MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (Set.Icc 0 T)) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 T), u t ∈ Set.Icc (-ε) ε) ∧
      (∀ t ∈ Set.Icc 0 T, θ t = θ_init + ∫ s in (0 : ℝ)..t, u s) ∧ θ T = θ_fin := Iff.rfl

/-- Instantaneous linear-quadratic running cost `A * u ^ 2 + B * θ ^ 2`. -/
def lqRunningCost (A B θ u : ℝ) : ℝ := A * u ^ 2 + B * θ ^ 2
lemma lqRunningCost_def (A B : ℝ) : lqRunningCost A B = fun θ u ↦ A * u ^ 2 + B * θ ^ 2 := rfl
@[simp, grind =] lemma lqRunningCost_apply (A B θ u : ℝ) :
    lqRunningCost A B θ u = A * u ^ 2 + B * θ ^ 2 := rfl

/-- Integrated linear-quadratic cost `∫ s in 0..T, (A * u s ^ 2 + B * θ s ^ 2)` on `[0, T]`. -/
noncomputable def lqSubproblemCost (A B : ℝ) (θ u : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..T, lqRunningCost A B (θ s) (u s)
lemma lqSubproblemCost_def (A B : ℝ) (θ u : ℝ → ℝ) :
    lqSubproblemCost A B θ u = fun T ↦ ∫ s in (0 : ℝ)..T, lqRunningCost A B (θ s) (u s) := rfl
@[simp, grind =] lemma lqSubproblemCost_apply (A B : ℝ) (θ u : ℝ → ℝ) (T : ℝ) :
    lqSubproblemCost A B θ u T = ∫ s in (0 : ℝ)..T, lqRunningCost A B (θ s) (u s) := rfl

/-- Normal-form Pontryagin Hamiltonian `A * u ^ 2 + B * θ ^ 2 + p * u`. -/
def lqHamiltonian (A B θ u p : ℝ) : ℝ := A * u ^ 2 + B * θ ^ 2 + p * u
lemma lqHamiltonian_def (A B : ℝ) :
    lqHamiltonian A B = fun θ u p ↦ A * u ^ 2 + B * θ ^ 2 + p * u := rfl
@[simp, grind =] lemma lqHamiltonian_apply (A B θ u p : ℝ) :
    lqHamiltonian A B θ u p = A * u ^ 2 + B * θ ^ 2 + p * u := rfl

/-- Critical angle threshold `ε * √(A / B)` separating unsaturated and box-saturated extremals. -/
noncomputable def lqSatThreshold (A B ε : ℝ) : ℝ := ε * Real.sqrt (A / B)
lemma lqSatThreshold_def (A B : ℝ) : lqSatThreshold A B = fun ε ↦ ε * Real.sqrt (A / B) := rfl
@[simp, grind =] lemma lqSatThreshold_apply (A B ε : ℝ) :
    lqSatThreshold A B ε = ε * Real.sqrt (A / B) := rfl

end CoreDefs

section AdmissibleBasic

variable {ε θ_init θ_fin T : ℝ} {θ u : ℝ → ℝ}

lemma IsLQSubproblemAdmissible.initial
    (h : IsLQSubproblemAdmissible ε θ_init θ_fin T θ u) : θ 0 = θ_init := by
  simpa only [intervalIntegral.integral_same, add_zero] using h.2.2.2.1 0 ⟨le_rfl, h.1⟩

lemma IsLQSubproblemAdmissible.integral_control_eq
    (h : IsLQSubproblemAdmissible ε θ_init θ_fin T θ u) :
    (∫ s in (0 : ℝ)..T, u s) = θ_fin - θ_init := by
  linarith [h.2.2.2.1 T ⟨h.1, le_rfl⟩, h.2.2.2.2]

lemma IsLQSubproblemAdmissible.integrableOn
    (h : IsLQSubproblemAdmissible ε θ_init θ_fin T θ u) : IntegrableOn u (Icc 0 T) :=
  h.2.1.integrable one_le_two

private lemma IsLQSubproblemAdmissible.ac_and_ae_hasDerivAt
    (h : IsLQSubproblemAdmissible ε θ_init θ_fin T θ u) :
    AbsolutelyContinuousOnInterval θ 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt θ (u t) t := by
  rw [ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    h.1 h.integrableOn]
  intro t ht; rw [h.initial]; exact h.2.2.2.1 t ht

private lemma IsLQSubproblemAdmissible.continuousOn_angle
    (h : IsLQSubproblemAdmissible ε θ_init θ_fin T θ u) : ContinuousOn θ (Icc 0 T) := by
  simpa only [uIcc_of_le h.1] using h.ac_and_ae_hasDerivAt.1.continuousOn

lemma IsLQSubproblemAdmissible.intervalIntegrable_lqRunningCost
    (h : IsLQSubproblemAdmissible ε θ_init θ_fin T θ u) (A B : ℝ) :
    IntervalIntegrable (fun s ↦ lqRunningCost A B (θ s) (u s)) volume 0 T := by
  have hsq := (intervalIntegrable_iff_integrableOn_Icc_of_le h.1).mpr h.2.1.integrable_sq
  have hθ2 : IntervalIntegrable (fun s ↦ B * θ s ^ 2) volume 0 T := ContinuousOn.intervalIntegrable
    (by rw [uIcc_of_le h.1]; exact continuousOn_const.mul (h.continuousOn_angle.pow 2))
  simpa only [lqRunningCost_apply] using (hsq.const_mul A).add hθ2

lemma isLQSubproblemAdmissible_of_hasDerivAt {ε θ_init θ_fin T : ℝ} {θ u : ℝ → ℝ}
    (hT : 0 ≤ T) (hu_cont : ContinuousOn u (Icc 0 T)) (hu_box : ∀ t ∈ Icc 0 T, u t ∈ Icc (-ε) ε)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt θ (u t) t) (h0 : θ 0 = θ_init) (hfin : θ T = θ_fin) :
    IsLQSubproblemAdmissible ε θ_init θ_fin T θ u := by
  have hae : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ Icc (-ε) ε :=
    by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hu_box t ht
  refine ⟨hT, memLp_of_bounded hae (hu_cont.aestronglyMeasurable measurableSet_Icc) 2,
    hae, fun t ht ↦ ?_, hfin⟩
  have hsub : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hderiv s (hsub hs)) (hu_cont.mono hsub).intervalIntegrable]

lemma isLQSubproblemAdmissible_linear (ε θ₀ θ_fin T r : ℝ) (hT : 0 ≤ T)
    (hr : r ∈ Icc (-ε) ε) (hfin : θ₀ + r * T = θ_fin) :
    IsLQSubproblemAdmissible ε θ₀ θ_fin T (fun s ↦ θ₀ + r * s) (fun _ ↦ r) :=
  isLQSubproblemAdmissible_of_hasDerivAt hT continuousOn_const (fun _ _ ↦ hr)
    (fun t _ ↦ (((hasDerivAt_id' t).const_mul r).const_add θ₀).congr_deriv (by ring))
    (by ring) hfin

private lemma hasDerivAt_if_le {f g f' g' : ℝ → ℝ} {c s : ℝ}
    (hf : ∀ x ≤ c, HasDerivAt f (f' x) x) (hg : ∀ x ≥ c, HasDerivAt g (g' x) x)
    (hval : f c = g c) (hder : f' c = g' c) :
    HasDerivAt (fun x ↦ if x ≤ c then f x else g x) (if s ≤ c then f' s else g' s) s := by
  rcases lt_trichotomy s c with hlt | rfl | hgt
  · simp only [hlt.le, ↓reduceIte]; exact (hf s hlt.le).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hlt] with x hx; simp only [hx.le, ↓reduceIte])
  · simp only [le_rfl, ↓reduceIte, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := s)]
    refine ((hf s le_rfl).hasDerivWithinAt.congr
      (fun x (hx : x ≤ s) ↦ by simp only [hx, ↓reduceIte]) (by simp)).union ?_
    rw [hder]
    refine (hg s le_rfl).hasDerivWithinAt.congr (fun x (hx : s ≤ x) ↦ ?_) (by simp [hval])
    rcases hx.eq_or_lt with rfl | hlt
    · simp [hval]
    · simp only [not_le.mpr hlt, ↓reduceIte]
  · simp only [not_le.mpr hgt, ↓reduceIte]; exact (hg s hgt.le).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hgt] with x hx; simp only [not_le.mpr hx, ↓reduceIte])

end AdmissibleBasic

/-! ### 2. Hamiltonian minimization, unconstrained extremals, and saturation threshold -/

section HamiltonianAndExtremals

/-- Bridge expressing `Papers.«arxiv-1903.00557».lqHamiltonian` via `Dynamics.quadControlObjective`.
-/
theorem lqHamiltonian_eq_quadControlObjective (A B θ u p : ℝ) :
    lqHamiltonian A B θ u p = quadControlObjective A (-p) (B * θ ^ 2) u := by
  simp only [lqHamiltonian_apply, quadControlObjective_apply]; ring

/-- Pointwise minimization of `u ↦ lqHamiltonian A B θ u p` over `[-ε, ε]`. -/
theorem isMinOn_lqHamiltonian {A ε : ℝ} (hA : 0 < A) (hε : 0 ≤ ε) (B θ p : ℝ) :
    IsMinOn (fun u ↦ lqHamiltonian A B θ u p) (Icc (-ε) ε)
      (quadControlMinimizer (neg_le_self hε) A (-p)) :=
  (show (fun u ↦ lqHamiltonian A B θ u p) = quadControlObjective A (-p) (B * θ ^ 2) from
    funext fun u ↦ lqHamiltonian_eq_quadControlObjective A B θ u p) ▸
    isMinOn_quadControlObjective (neg_le_self hε) hA (-p) (B * θ ^ 2)

/-- Characterization of the unique box minimizer of `lqHamiltonian A B θ · p` on `[-ε, ε]`. -/
theorem isMinOn_lqHamiltonian_iff {A ε : ℝ} (hA : 0 < A) (hε : 0 ≤ ε) (B θ p : ℝ)
    {u : ℝ} (hu : u ∈ Icc (-ε) ε) :
    IsMinOn (fun v ↦ lqHamiltonian A B θ v p) (Icc (-ε) ε) u ↔
      u = quadControlMinimizer (neg_le_self hε) A (-p) :=
  (show (fun v ↦ lqHamiltonian A B θ v p) = quadControlObjective A (-p) (B * θ ^ 2) from
    funext fun v ↦ lqHamiltonian_eq_quadControlObjective A B θ v p) ▸
    isMinOn_quadControlObjective_iff (neg_le_self hε) hA hu

/-- Unconstrained first-phase extremal control `√(B / A) * θ₀ * exp (√(B / A) * t)`. -/
noncomputable def unconstrainedLQControl1 (A B θ₀ t : ℝ) : ℝ :=
  Real.sqrt (B / A) * θ₀ * Real.exp (Real.sqrt (B / A) * t)
lemma unconstrainedLQControl1_def (A B θ₀ : ℝ) : unconstrainedLQControl1 A B θ₀ =
    fun t ↦ Real.sqrt (B / A) * θ₀ * Real.exp (Real.sqrt (B / A) * t) := rfl
@[simp, grind =] lemma unconstrainedLQControl1_apply (A B θ₀ t : ℝ) :
    unconstrainedLQControl1 A B θ₀ t =
      Real.sqrt (B / A) * θ₀ * Real.exp (Real.sqrt (B / A) * t) := rfl

/-- Unconstrained second-phase extremal control `-√(B / A) * θ₁ * exp (-√(B / A) * t)`. -/
noncomputable def unconstrainedLQControl2 (A B θ₁ t : ℝ) : ℝ :=
  -Real.sqrt (B / A) * θ₁ * Real.exp (-Real.sqrt (B / A) * t)
lemma unconstrainedLQControl2_def (A B θ₁ : ℝ) : unconstrainedLQControl2 A B θ₁ =
    fun t ↦ -Real.sqrt (B / A) * θ₁ * Real.exp (-Real.sqrt (B / A) * t) := rfl
@[simp, grind =] lemma unconstrainedLQControl2_apply (A B θ₁ t : ℝ) :
    unconstrainedLQControl2 A B θ₁ t =
      -Real.sqrt (B / A) * θ₁ * Real.exp (-Real.sqrt (B / A) * t) := rfl

private lemma sqrt_mul_sqrt_div_eq {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    Real.sqrt (A * B) * Real.sqrt (B / A) = B := by
  rw [← Real.sqrt_mul (mul_nonneg hA.le hB),
    show A * B * (B / A) = B ^ 2 by field_simp [hA.ne'], Real.sqrt_sq hB]

private lemma mul_sqrt_div_eq_sqrt_mul {A B : ℝ} (hA : 0 < A) :
    A * Real.sqrt (B / A) = Real.sqrt (A * B) := by
  rcases le_or_gt 0 B with hB | hB
  · calc A * Real.sqrt (B / A) = Real.sqrt (A ^ 2) * Real.sqrt (B / A) := by rw [Real.sqrt_sq hA.le]
      _ = Real.sqrt (A ^ 2 * (B / A)) := (Real.sqrt_mul (sq_nonneg A) _).symm
      _ = Real.sqrt (A * B) := by rw [show A ^ 2 * (B / A) = A * B by field_simp [hA.ne']]
  · rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hB.le hA.le),
      Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hA.le hB.le), mul_zero]

private lemma sqrt_div_mul_sqrt_div {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Real.sqrt (B / A) * Real.sqrt (A / B) = 1 := by
  rw [← Real.sqrt_mul (div_nonneg hB.le hA.le),
    show B / A * (A / B) = 1 by field_simp [hA.ne', hB.ne'], Real.sqrt_one]

private lemma unconstrained_extremal_core {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (sgn θc t : ℝ) (hsgn : sgn ^ 2 = 1) :
    let c := sgn * Real.sqrt (B / A)
    HasDerivAt (fun s ↦ θc * Real.exp (c * s)) (c * θc * Real.exp (c * t)) t ∧
      HasDerivAt (fun s ↦ -2 * sgn * θc * Real.sqrt (A * B) * Real.exp (c * s))
        (-2 * B * (θc * Real.exp (c * t))) t ∧
      2 * A * (c * θc * Real.exp (c * t)) +
        (-2 * sgn * θc * Real.sqrt (A * B) * Real.exp (c * t)) = 0 ∧
      lqHamiltonian A B (θc * Real.exp (c * t)) (c * θc * Real.exp (c * t))
        (-2 * sgn * θc * Real.sqrt (A * B) * Real.exp (c * t)) = 0 := by
  intro c; have hexp : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t :=
    (((hasDerivAt_id' t).const_mul c).exp).congr_deriv (by ring)
  have hsq : A * Real.sqrt (B / A) ^ 2 = B := by
    rw [Real.sq_sqrt (div_nonneg hB hA.le)]; field_simp [hA.ne']
  refine ⟨(hexp.const_mul θc).congr_deriv (by ring),
    (hexp.const_mul (-2 * sgn * θc * Real.sqrt (A * B))).congr_deriv ?_, ?_, ?_⟩
  · dsimp only [c]; rw [show -2 * sgn * θc * Real.sqrt (A * B) *
      (Real.exp (sgn * Real.sqrt (B / A) * t) * (sgn * Real.sqrt (B / A))) =
      -2 * sgn ^ 2 * (Real.sqrt (A * B) * Real.sqrt (B / A)) *
        (θc * Real.exp (sgn * Real.sqrt (B / A) * t)) by ring,
      hsgn, sqrt_mul_sqrt_div_eq hA hB]; ring
  · dsimp only [c]; rw [show 2 * A * (sgn * Real.sqrt (B / A) * θc *
        Real.exp (sgn * Real.sqrt (B / A) * t)) +
      -2 * sgn * θc * Real.sqrt (A * B) * Real.exp (sgn * Real.sqrt (B / A) * t) =
      2 * sgn * θc * (A * Real.sqrt (B / A) - Real.sqrt (A * B)) *
        Real.exp (sgn * Real.sqrt (B / A) * t) by ring,
      mul_sqrt_div_eq_sqrt_mul hA, sub_self, mul_zero, zero_mul]
  · simp only [lqHamiltonian_apply]; dsimp only [c]; set E := Real.exp (sgn * Real.sqrt (B / A) * t)
    rw [show A * (sgn * Real.sqrt (B / A) * θc * E) ^ 2 + B * (θc * E) ^ 2 +
        -2 * sgn * θc * Real.sqrt (A * B) * E * (sgn * Real.sqrt (B / A) * θc * E) =
      (sgn ^ 2 * (A * Real.sqrt (B / A) ^ 2) + B -
        2 * sgn ^ 2 * (Real.sqrt (A * B) * Real.sqrt (B / A))) * (θc * E) ^ 2 by ring,
      hsgn, hsq, sqrt_mul_sqrt_div_eq hA hB]; ring

/-- First-phase unconstrained extremal system (`θ₁(t) = θ₀ * exp(√(B/A)*t)`). -/
theorem unconstrainedLQExtremal1_properties {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (θ₀ t : ℝ) :
    let θ₁_t := fun s ↦ θ₀ * Real.exp (Real.sqrt (B / A) * s)
    let p₁_t := fun s ↦ -2 * θ₀ * Real.sqrt (A * B) * Real.exp (Real.sqrt (B / A) * s)
    HasDerivAt θ₁_t (unconstrainedLQControl1 A B θ₀ t) t ∧ HasDerivAt p₁_t (-2 * B * θ₁_t t) t ∧
      2 * A * unconstrainedLQControl1 A B θ₀ t + p₁_t t = 0 ∧
      lqHamiltonian A B (θ₁_t t) (unconstrainedLQControl1 A B θ₀ t) (p₁_t t) = 0 := by
  simpa only [one_mul, mul_one, unconstrainedLQControl1_apply] using
    unconstrained_extremal_core hA hB 1 θ₀ t (one_pow 2)

/-- Second-phase unconstrained extremal system (`θ₂(t) = θ₁ * exp(-√(B/A)*t)`). -/
theorem unconstrainedLQExtremal2_properties {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (θ₁ t : ℝ) :
    let θ₂_t := fun s ↦ θ₁ * Real.exp (-Real.sqrt (B / A) * s)
    let p₂_t := fun s ↦ 2 * θ₁ * Real.sqrt (A * B) * Real.exp (-Real.sqrt (B / A) * s)
    HasDerivAt θ₂_t (unconstrainedLQControl2 A B θ₁ t) t ∧ HasDerivAt p₂_t (-2 * B * θ₂_t t) t ∧
      2 * A * unconstrainedLQControl2 A B θ₁ t + p₂_t t = 0 ∧
      lqHamiltonian A B (θ₂_t t) (unconstrainedLQControl2 A B θ₁ t) (p₂_t t) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := unconstrained_extremal_core hA hB (-1) θ₁ t (by norm_num)
  have hn1 : ∀ r : ℝ, -1 * Real.sqrt (B / A) * r = -Real.sqrt (B / A) * r := fun _ ↦ by ring
  have hn2 : ∀ r : ℝ, -2 * -1 * θ₁ * Real.sqrt (A * B) * r =
      2 * θ₁ * Real.sqrt (A * B) * r := fun _ ↦ by ring
  simp_rw [hn1, hn2] at h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩

/-- Exact saturation equivalence for the first-phase unconstrained control. -/
theorem unconstrainedLQControl1_le_iff {A B θ₀ ε : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hθ₀ : 0 < θ₀) (hε : 0 < ε) (t : ℝ) :
    unconstrainedLQControl1 A B θ₀ t ≤ ε ↔
      t ≤ Real.sqrt (A / B) * Real.log (Real.sqrt (A / B) * (ε / θ₀)) := by
  have hc : 0 < Real.sqrt (B / A) := Real.sqrt_pos.mpr (div_pos hB hA)
  have hcinv : 0 < Real.sqrt (A / B) := Real.sqrt_pos.mpr (div_pos hA hB)
  have hmul : Real.sqrt (B / A) * Real.sqrt (A / B) = 1 := sqrt_div_mul_sqrt_div hA hB
  have hratio_eq : ε / (Real.sqrt (B / A) * θ₀) = Real.sqrt (A / B) * (ε / θ₀) := by
    rw [div_eq_iff (mul_pos hc hθ₀).ne', show Real.sqrt (A / B) * (ε / θ₀) *
      (Real.sqrt (B / A) * θ₀) = (Real.sqrt (B / A) * Real.sqrt (A / B)) * (ε / θ₀ * θ₀) by ring,
      hmul, one_mul, div_mul_cancel₀ _ hθ₀.ne']
  rw [unconstrainedLQControl1_apply, ← le_div_iff₀' (mul_pos hc hθ₀), hratio_eq,
    ← Real.le_log_iff_exp_le (mul_pos hcinv (div_pos hε hθ₀))]
  exact ⟨fun h ↦ by have h1 := mul_le_mul_of_nonneg_left h hcinv.le; rwa [← mul_assoc,
    mul_comm (Real.sqrt (A / B)) (Real.sqrt (B / A)), hmul, one_mul] at h1,
    fun h ↦ by have h1 := mul_le_mul_of_nonneg_left h hc.le; rwa [← mul_assoc, hmul, one_mul] at h1⟩

/-- Small-`ε` immediate saturation: `lqSatThreshold A B ε ≤ θ₀ → 0 < t → ε < u₁(t)`. -/
theorem gt_eps_unconstrainedLQControl1_of_pos {A B θ₀ ε t : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (hsmall : lqSatThreshold A B ε ≤ θ₀) (ht : 0 < t) :
    ε < unconstrainedLQControl1 A B θ₀ t := by
  have hθ₀ : 0 < θ₀ := lt_of_lt_of_le (mul_pos hε (Real.sqrt_pos.mpr (div_pos hA hB))) hsmall
  by_contra hle; push Not at hle; rw [unconstrainedLQControl1_le_iff hA hB hθ₀ hε] at hle
  have harg_le_one : Real.sqrt (A / B) * (ε / θ₀) ≤ 1 := by
    rw [show Real.sqrt (A / B) * (ε / θ₀) = lqSatThreshold A B ε / θ₀ by
      rw [lqSatThreshold_apply]; ring]; exact (div_le_one hθ₀).mpr hsmall
  linarith [mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg (A / B)) (Real.log_nonpos
    (mul_pos (Real.sqrt_pos.mpr (div_pos hA hB)) (div_pos hε hθ₀)).le harg_le_one)]

/-- Exact saturation equivalence for the second-phase unconstrained control. -/
theorem le_unconstrainedLQControl2_iff {A B θ₁ ε : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hθ₁ : 0 < θ₁) (hε : 0 < ε) (t : ℝ) :
    -ε ≤ unconstrainedLQControl2 A B θ₁ t ↔
      -Real.sqrt (A / B) * Real.log (Real.sqrt (A / B) * (ε / θ₁)) ≤ t := by
  rw [show unconstrainedLQControl2 A B θ₁ t = -unconstrainedLQControl1 A B θ₁ (-t) by
      simp only [unconstrainedLQControl2_apply, unconstrainedLQControl1_apply, mul_neg, neg_mul],
    neg_le_neg_iff, unconstrainedLQControl1_le_iff hA hB hθ₁ hε (-t)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end HamiltonianAndExtremals

/-! ### 3. Unified `C¹` calibration potential and global free-horizon lower bounds -/

section Calibration

/-- Unified `C¹` Hamilton–Jacobi calibration potential on `ℝ`. -/
noncomputable def lqCalibrationPotential (A B ε θ : ℝ) : ℝ :=
  if θ ≤ 0 then 0 else if θ ≤ lqSatThreshold A B ε then Real.sqrt (A * B) * θ ^ 2
  else Real.sqrt (A * B) * lqSatThreshold A B ε ^ 2 + A * ε * (θ - lqSatThreshold A B ε) +
    B * (θ ^ 3 - lqSatThreshold A B ε ^ 3) / (3 * ε)
lemma lqCalibrationPotential_def (A B ε : ℝ) : lqCalibrationPotential A B ε = fun θ ↦
    if θ ≤ 0 then 0 else if θ ≤ lqSatThreshold A B ε then Real.sqrt (A * B) * θ ^ 2
    else Real.sqrt (A * B) * lqSatThreshold A B ε ^ 2 + A * ε * (θ - lqSatThreshold A B ε) +
      B * (θ ^ 3 - lqSatThreshold A B ε ^ 3) / (3 * ε) := rfl
@[simp, grind =] lemma lqCalibrationPotential_apply (A B ε θ : ℝ) :
    lqCalibrationPotential A B ε θ =
      if θ ≤ 0 then 0 else if θ ≤ lqSatThreshold A B ε then Real.sqrt (A * B) * θ ^ 2
      else Real.sqrt (A * B) * lqSatThreshold A B ε ^ 2 + A * ε * (θ - lqSatThreshold A B ε) +
        B * (θ ^ 3 - lqSatThreshold A B ε ^ 3) / (3 * ε) := rfl

private noncomputable def lqCalibrationDeriv (A B ε θ : ℝ) : ℝ :=
  if θ ≤ 0 then 0 else if θ ≤ lqSatThreshold A B ε then 2 * Real.sqrt (A * B) * θ
  else A * ε + B * θ ^ 2 / ε

private lemma lqSatThreshold_pos {A B ε : ℝ} (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) :
    0 < lqSatThreshold A B ε := mul_pos hε (Real.sqrt_pos.mpr (div_pos hA hB))

private lemma sq_lqSatThreshold_mul {A B ε : ℝ} (hA : 0 < A) (hB : 0 < B) :
    B * lqSatThreshold A B ε ^ 2 = A * ε ^ 2 := by
  rw [lqSatThreshold_apply, mul_pow, Real.sq_sqrt (div_nonneg hA.le hB.le)]; field_simp [hB.ne']

private lemma calibration_deriv_match {A B ε : ℝ} (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) :
    2 * Real.sqrt (A * B) * lqSatThreshold A B ε =
      A * ε + B * lqSatThreshold A B ε ^ 2 / ε := by
  have h1 : Real.sqrt (A * B) * lqSatThreshold A B ε = A * ε := by
    rw [lqSatThreshold_apply, show Real.sqrt (A * B) * (ε * Real.sqrt (A / B)) =
      ε * (Real.sqrt (A * B) * Real.sqrt (A / B)) by ring, ← Real.sqrt_mul (mul_nonneg hA.le hB.le),
      show A * B * (A / B) = A ^ 2 by field_simp [hB.ne'], Real.sqrt_sq hA.le, mul_comm]
  rw [sq_lqSatThreshold_mul hA hB, show 2 * Real.sqrt (A * B) * lqSatThreshold A B ε =
    2 * (Real.sqrt (A * B) * lqSatThreshold A B ε) by ring, h1]; field_simp [hε.ne']; ring

private lemma continuous_lqCalibrationDeriv {A B ε : ℝ} (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) :
    Continuous (lqCalibrationDeriv A B ε) := by
  have h0S : (0 : ℝ) ≤ lqSatThreshold A B ε := (lqSatThreshold_pos hA hB hε).le
  refine Continuous.if_le continuous_const (Continuous.if_le (continuous_const.mul continuous_id)
    (continuous_const.add ((continuous_const.mul (continuous_id.pow 2)).div_const ε))
    continuous_id continuous_const fun θ hθ ↦ hθ ▸ calibration_deriv_match hA hB hε)
    continuous_id continuous_const fun θ hθ ↦ by rw [hθ]; simp only [h0S, ↓reduceIte, mul_zero]

private lemma hasDerivAt_lqCalibrationPotential {A B ε : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (θ : ℝ) :
    HasDerivAt (lqCalibrationPotential A B ε) (lqCalibrationDeriv A B ε θ) θ := by
  have h0S : (0 : ℝ) ≤ lqSatThreshold A B ε := (lqSatThreshold_pos hA hB hε).le
  have hquad (x : ℝ) : HasDerivAt (fun r : ℝ ↦ Real.sqrt (A * B) * r ^ 2)
      (2 * Real.sqrt (A * B) * x) x :=
    (((hasDerivAt_id' x).pow 2).const_mul (Real.sqrt (A * B))).congr_deriv (by norm_num; ring)
  have hcubic (x : ℝ) : HasDerivAt (fun r : ℝ ↦
      Real.sqrt (A * B) * lqSatThreshold A B ε ^ 2 + A * ε * (r - lqSatThreshold A B ε) +
        B * (r ^ 3 - lqSatThreshold A B ε ^ 3) / (3 * ε)) (A * ε + B * x ^ 2 / ε) x :=
    (((((hasDerivAt_id' x).sub_const _).const_mul (A * ε)).const_add _).add
      (((((hasDerivAt_id' x).pow 3).sub_const _).const_mul B).div_const (3 * ε))).congr_deriv
      (by field_simp [hε.ne']; norm_num; ring)
  rw [lqCalibrationPotential_def]; unfold lqCalibrationDeriv
  exact hasDerivAt_if_le (f' := fun _ ↦ 0) (g' := fun s ↦ if s ≤ lqSatThreshold A B ε then
      2 * Real.sqrt (A * B) * s else A * ε + B * s ^ 2 / ε) (c := 0) (s := θ)
    (fun x _ ↦ hasDerivAt_const x 0)
    (fun s _ ↦ hasDerivAt_if_le (f' := fun x ↦ 2 * Real.sqrt (A * B) * x)
      (g' := fun x ↦ A * ε + B * x ^ 2 / ε) (fun x _ ↦ hquad x) (fun x _ ↦ hcubic x)
      (by ring) (calibration_deriv_match hA hB hε))
    (by simp only [h0S, ↓reduceIte]; ring) (by simp only [h0S, ↓reduceIte]; ring)

/-- Global `C¹` regularity of `Papers.«arxiv-1903.00557».lqCalibrationPotential A B ε` on `ℝ`. -/
theorem contDiff_lqCalibrationPotential {A B ε : ℝ} (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) :
    ContDiff ℝ 1 (lqCalibrationPotential A B ε) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun θ ↦ (hasDerivAt_lqCalibrationPotential hA hB hε θ).differentiableAt,
    (funext fun θ ↦ (hasDerivAt_lqCalibrationPotential hA hB hε θ).deriv) ▸
      continuous_lqCalibrationDeriv hA hB hε⟩

private lemma abs_lqCalibrationDeriv_mul_le_lqRunningCost {A B ε θ u : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (hu : u ∈ Icc (-ε) ε) :
    |lqCalibrationDeriv A B ε θ * u| ≤ lqRunningCost A B θ u := by
  rw [abs_le, lqRunningCost_apply]; unfold lqCalibrationDeriv; split_ifs with h0 hS
  · rw [zero_mul]
    exact ⟨by nlinarith [sq_nonneg u, sq_nonneg θ], by nlinarith [sq_nonneg u, sq_nonneg θ]⟩
  · have hid (sgn : ℝ) : (Real.sqrt A * u + sgn * Real.sqrt B * θ) ^ 2 =
        A * u ^ 2 + sgn ^ 2 * B * θ ^ 2 + 2 * sgn * Real.sqrt (A * B) * θ * u := by
      rw [show (Real.sqrt A * u + sgn * Real.sqrt B * θ) ^ 2 = Real.sqrt A ^ 2 * u ^ 2 +
        sgn ^ 2 * Real.sqrt B ^ 2 * θ ^ 2 + 2 * sgn * (Real.sqrt A * Real.sqrt B) * θ * u by ring,
        Real.sq_sqrt hA.le, Real.sq_sqrt hB.le, (Real.sqrt_mul hA.le B).symm]
    exact ⟨by linarith [hid 1, sq_nonneg (Real.sqrt A * u + 1 * Real.sqrt B * θ)],
      by linarith [hid (-1), sq_nonneg (Real.sqrt A * u + (-1) * Real.sqrt B * θ)]⟩
  · push Not at h0 hS; have hAε : 0 < A * ε := mul_pos hA hε
    have hBθ2_gt : A * ε ^ 2 < B * θ ^ 2 := by
      rw [← sq_lqSatThreshold_mul hA hB]
      exact mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hS (lqSatThreshold_pos hA hB hε).le two_ne_zero) hB
    have h1 := nonneg_of_mul_nonneg_right (by
      rw [show ε * (A * u ^ 2 + B * θ ^ 2 - (A * ε + B * θ ^ 2 / ε) * u) =
        (ε - u) * (B * θ ^ 2 - A * ε * u) by field_simp [hε.ne']; ring]
      exact mul_nonneg (by linarith [hu.2]) (by nlinarith [hu.2])) hε
    have h2 := nonneg_of_mul_nonneg_right (by
      rw [show ε * (A * u ^ 2 + B * θ ^ 2 + (A * ε + B * θ ^ 2 / ε) * u) =
        (ε + u) * (B * θ ^ 2 + A * ε * u) by field_simp [hε.ne']; ring]
      exact mul_nonneg (by linarith [hu.1]) (by nlinarith [hu.1])) hε
    exact ⟨by linarith, by linarith⟩

private lemma integral_lqCalibrationDeriv_mul_eq_sub {A B ε θ_init θ_fin T : ℝ} {θ u : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε)
    (hadm : IsLQSubproblemAdmissible ε θ_init θ_fin T θ u) :
    (∫ t in (0 : ℝ)..T, lqCalibrationDeriv A B ε (θ t) * u t) =
      lqCalibrationPotential A B ε θ_fin - lqCalibrationPotential A B ε θ_init := by
  obtain ⟨hθ_ac, hθ_deriv⟩ := hadm.ac_and_ae_hasDerivAt
  have hcomp_ac := AbsolutelyContinuousOnInterval.comp_of_contDiffAt hθ_ac
    fun _ _ ↦ (contDiff_lqCalibrationPotential hA hB hε).contDiffAt
  have hcongr : ∀ᵐ t, t ∈ uIoc 0 T →
      lqCalibrationDeriv A B ε (θ t) * u t = deriv (lqCalibrationPotential A B ε ∘ θ) t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hθ_deriv] with t ht hmem
    rw [uIoc_of_le hadm.1] at hmem
    exact ((hasDerivAt_lqCalibrationPotential hA hB hε (θ t)).comp t
      (ht ⟨hmem.1.le, hmem.2⟩)).deriv.symm
  rw [intervalIntegral.integral_congr_ae hcongr, hcomp_ac.integral_deriv_eq_sub]
  simp only [Function.comp_apply, hadm.2.2.2.2, hadm.initial]

private lemma intervalIntegrable_calibrationDeriv_mul {A B ε θ_init θ_fin T : ℝ} {θ u : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε)
    (hadm : IsLQSubproblemAdmissible ε θ_init θ_fin T θ u) :
    IntervalIntegrable (fun t ↦ lqCalibrationDeriv A B ε (θ t) * u t) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hadm.1]
  have hcont : ContinuousOn (fun t ↦ lqCalibrationDeriv A B ε (θ t)) (Icc 0 T) :=
    (continuous_lqCalibrationDeriv hA hB hε).comp_continuousOn hadm.continuousOn_angle
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine (hadm.integrableOn.norm.const_mul (max M 0)).mono'
    ((hcont.aestronglyMeasurable measurableSet_Icc).mul hadm.integrableOn.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _)

/-- **Global free-horizon calibration lower bound (forward sign).** -/
theorem lqCalibrationPotential_sub_le_lqSubproblemCost {A B ε θ_init θ_fin T : ℝ} {θ u : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε)
    (hadm : IsLQSubproblemAdmissible ε θ_init θ_fin T θ u) :
    lqCalibrationPotential A B ε θ_fin - lqCalibrationPotential A B ε θ_init ≤
      lqSubproblemCost A B θ u T := by
  rw [← integral_lqCalibrationDeriv_mul_eq_sub hA hB hε hadm, lqSubproblemCost_apply]
  refine intervalIntegral.integral_mono_ae_restrict hadm.1
    (intervalIntegrable_calibrationDeriv_mul hA hB hε hadm)
    (hadm.intervalIntegrable_lqRunningCost A B) ?_
  filter_upwards [hadm.2.2.1] with t ht
  exact (le_abs_self _).trans (abs_lqCalibrationDeriv_mul_le_lqRunningCost hA hB hε ht)

/-- **Global free-horizon calibration lower bound (reverse sign).** -/
theorem lqCalibrationPotential_sub_le_lqSubproblemCost_symm
    {A B ε θ_init θ_fin T : ℝ} {θ u : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε)
    (hadm : IsLQSubproblemAdmissible ε θ_init θ_fin T θ u) :
    lqCalibrationPotential A B ε θ_init - lqCalibrationPotential A B ε θ_fin ≤
      lqSubproblemCost A B θ u T := by
  rw [show lqCalibrationPotential A B ε θ_init - lqCalibrationPotential A B ε θ_fin =
      ∫ t in (0 : ℝ)..T, -(lqCalibrationDeriv A B ε (θ t) * u t) by
      rw [intervalIntegral.integral_neg, integral_lqCalibrationDeriv_mul_eq_sub hA hB hε hadm]
      ring, lqSubproblemCost_apply]
  refine intervalIntegral.integral_mono_ae_restrict hadm.1
    (intervalIntegrable_calibrationDeriv_mul hA hB hε hadm).neg
    (hadm.intervalIntegrable_lqRunningCost A B) ?_
  filter_upwards [hadm.2.2.1] with t ht
  exact (neg_le_abs _).trans (abs_lqCalibrationDeriv_mul_le_lqRunningCost hA hB hε ht)

end Calibration

/-! ### 4. Global free-horizon optimality across saturated, pure-exponential, and mixed regimes -/

section Regimes

private lemma exp1_eval {A B θ₀ y : ℝ} (hA : 0 < A) (hB : 0 < B) (hθ₀ : 0 < θ₀) (hy : 0 < y) :
    θ₀ * Real.exp (Real.sqrt (B / A) * (Real.sqrt (A / B) * Real.log (y / θ₀))) = y := by
  rw [← mul_assoc, sqrt_div_mul_sqrt_div hA hB, one_mul, Real.exp_log (div_pos hy hθ₀)]
  field_simp [hθ₀.ne']

private lemma exp2_eval {A B θ₁ y : ℝ} (hA : 0 < A) (hB : 0 < B) (hθ₁ : 0 < θ₁) (hy : 0 < y) :
    θ₁ * Real.exp (-Real.sqrt (B / A) * (Real.sqrt (A / B) * Real.log (θ₁ / y))) = y := by
  rw [show -Real.sqrt (B / A) * (Real.sqrt (A / B) * Real.log (θ₁ / y)) =
      -(Real.sqrt (B / A) * Real.sqrt (A / B)) * Real.log (θ₁ / y) by ring,
    sqrt_div_mul_sqrt_div hA hB, neg_one_mul, Real.exp_neg, Real.exp_log (div_pos hθ₁ hy)]
  field_simp [hy.ne', hθ₁.ne']

private lemma lqRunningCost_eq_calibrationDeriv_mul_eps {A B ε θ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (hθ : lqSatThreshold A B ε ≤ θ) :
    lqRunningCost A B θ ε = lqCalibrationDeriv A B ε θ * ε := by
  have hnot0 : ¬ θ ≤ 0 := not_le.mpr (lt_of_lt_of_le (lqSatThreshold_pos hA hB hε) hθ)
  rw [lqRunningCost_apply]; unfold lqCalibrationDeriv; simp only [hnot0, ↓reduceIte]
  rcases hθ.eq_or_lt with hEq | hlt
  · rw [← hEq]; simp only [le_rfl, ↓reduceIte]
    rw [calibration_deriv_match hA hB hε, add_mul, div_mul_cancel₀ _ hε.ne',
      sq_lqSatThreshold_mul hA hB]; ring
  · simp only [not_le.mpr hlt, ↓reduceIte]; field_simp [hε.ne']

private lemma lqRunningCost_exp_eq_calibrationDeriv_mul {A B ε θ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hpos : 0 < θ) (hle : θ ≤ lqSatThreshold A B ε) (sgn : ℝ)
    (hsgn : sgn ^ 2 = 1) :
    lqRunningCost A B θ (sgn * Real.sqrt (B / A) * θ) =
      sgn * (lqCalibrationDeriv A B ε θ * (sgn * Real.sqrt (B / A) * θ)) := by
  have hsq : A * Real.sqrt (B / A) ^ 2 = B := by
    rw [Real.sq_sqrt (div_nonneg hB.le hA.le)]; field_simp [hA.ne']
  rw [lqRunningCost_apply]; unfold lqCalibrationDeriv; simp only [not_le.mpr hpos, hle, ↓reduceIte]
  rw [show A * (sgn * Real.sqrt (B / A) * θ) ^ 2 + B * θ ^ 2 =
      (sgn ^ 2 * (A * Real.sqrt (B / A) ^ 2) + B) * θ ^ 2 by ring,
    hsgn, hsq, show (1 * B + B) * θ ^ 2 =
      2 * sgn ^ 2 * (Real.sqrt (A * B) * Real.sqrt (B / A)) * θ ^ 2 by
      rw [hsgn, sqrt_mul_sqrt_div_eq hA hB.le]; ring]; ring

private lemma unconstrained1_control_mem_Icc {A B ε θ₀ t : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (hθ₀ : 0 < θ₀)
    (hle : θ₀ * Real.exp (Real.sqrt (B / A) * t) ≤ lqSatThreshold A B ε) :
    unconstrainedLQControl1 A B θ₀ t ∈ Icc (-ε) ε := by
  have hc : 0 < Real.sqrt (B / A) := Real.sqrt_pos.mpr (div_pos hB hA)
  have hupos : 0 < unconstrainedLQControl1 A B θ₀ t := mul_pos (mul_pos hc hθ₀) (Real.exp_pos _)
  refine ⟨by linarith, ?_⟩
  calc unconstrainedLQControl1 A B θ₀ t
      = Real.sqrt (B / A) * (θ₀ * Real.exp (Real.sqrt (B / A) * t)) := by
        simp only [unconstrainedLQControl1_apply]; ring
    _ ≤ Real.sqrt (B / A) * lqSatThreshold A B ε := mul_le_mul_of_nonneg_left hle hc.le
    _ = ε := by rw [lqSatThreshold_apply, show Real.sqrt (B / A) * (ε * Real.sqrt (A / B)) =
          ε * (Real.sqrt (B / A) * Real.sqrt (A / B)) by ring,
          sqrt_div_mul_sqrt_div hA hB, mul_one]

private lemma unconstrained1_runningCost_eq {A B ε θ₀ s : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hθ₀ : 0 < θ₀)
    (hle : θ₀ * Real.exp (Real.sqrt (B / A) * s) ≤ lqSatThreshold A B ε) :
    lqRunningCost A B (θ₀ * Real.exp (Real.sqrt (B / A) * s)) (unconstrainedLQControl1 A B θ₀ s) =
      lqCalibrationDeriv A B ε (θ₀ * Real.exp (Real.sqrt (B / A) * s)) *
        unconstrainedLQControl1 A B θ₀ s := by
  have hid := lqRunningCost_exp_eq_calibrationDeriv_mul (ε := ε) hA hB
    (mul_pos hθ₀ (Real.exp_pos _)) hle 1 (one_pow 2)
  rw [show unconstrainedLQControl1 A B θ₀ s =
    1 * Real.sqrt (B / A) * (θ₀ * Real.exp (Real.sqrt (B / A) * s)) by
    simp only [unconstrainedLQControl1_apply]; ring]; exact hid.trans (one_mul _)

private lemma unconstrained2_control_mem_Icc {A B ε θc t : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (hθc : 0 < θc)
    (hle : θc * Real.exp (-Real.sqrt (B / A) * t) ≤ lqSatThreshold A B ε) :
    unconstrainedLQControl2 A B θc t ∈ Icc (-ε) ε := by
  have hc : 0 < Real.sqrt (B / A) := Real.sqrt_pos.mpr (div_pos hB hA)
  have h1 : Real.sqrt (B / A) * (θc * Real.exp (-Real.sqrt (B / A) * t)) ≤ ε := by
    calc Real.sqrt (B / A) * (θc * Real.exp (-Real.sqrt (B / A) * t))
        ≤ Real.sqrt (B / A) * lqSatThreshold A B ε := mul_le_mul_of_nonneg_left hle hc.le
      _ = ε := by rw [lqSatThreshold_apply, show Real.sqrt (B / A) * (ε * Real.sqrt (A / B)) =
            ε * (Real.sqrt (B / A) * Real.sqrt (A / B)) by ring,
            sqrt_div_mul_sqrt_div hA hB, mul_one]
  have hpos : 0 < Real.sqrt (B / A) * (θc * Real.exp (-Real.sqrt (B / A) * t)) :=
    mul_pos hc (mul_pos hθc (Real.exp_pos _))
  rw [show unconstrainedLQControl2 A B θc t =
    -(Real.sqrt (B / A) * (θc * Real.exp (-Real.sqrt (B / A) * t))) by
    simp only [unconstrainedLQControl2_apply]; ring]; exact ⟨by linarith, by linarith⟩

private lemma lqSubproblemCost_optimal_fwd {A B ε θ₀ θ₁ T_star : ℝ} {θ_star u_star : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε)
    (hadm_star : IsLQSubproblemAdmissible ε θ₀ θ₁ T_star θ_star u_star)
    (hmatch : ∀ t ∈ Icc 0 T_star,
      lqRunningCost A B (θ_star t) (u_star t) = lqCalibrationDeriv A B ε (θ_star t) * u_star t) :
    lqSubproblemCost A B θ_star u_star T_star =
        lqCalibrationPotential A B ε θ₁ - lqCalibrationPotential A B ε θ₀ ∧
      ∀ {T : ℝ} {θ u : ℝ → ℝ}, IsLQSubproblemAdmissible ε θ₀ θ₁ T θ u →
        lqSubproblemCost A B θ_star u_star T_star ≤ lqSubproblemCost A B θ u T := by
  have hcost : lqSubproblemCost A B θ_star u_star T_star =
      lqCalibrationPotential A B ε θ₁ - lqCalibrationPotential A B ε θ₀ := by
    rw [lqSubproblemCost_apply, ← integral_lqCalibrationDeriv_mul_eq_sub hA hB hε hadm_star]
    exact intervalIntegral.integral_congr fun t ht ↦ hmatch t (uIcc_of_le hadm_star.1 ▸ ht)
  exact ⟨hcost, fun hadm ↦ hcost ▸ lqCalibrationPotential_sub_le_lqSubproblemCost hA hB hε hadm⟩

private lemma lqSubproblemCost_optimal_rev {A B ε θ₀ θ₁ T_star : ℝ} {θ_star u_star : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε)
    (hadm_star : IsLQSubproblemAdmissible ε θ₁ θ₀ T_star θ_star u_star)
    (hmatch : ∀ t ∈ Icc 0 T_star,
      lqRunningCost A B (θ_star t) (u_star t) =
        -(lqCalibrationDeriv A B ε (θ_star t) * u_star t)) :
    lqSubproblemCost A B θ_star u_star T_star =
        lqCalibrationPotential A B ε θ₁ - lqCalibrationPotential A B ε θ₀ ∧
      ∀ {T : ℝ} {θ u : ℝ → ℝ}, IsLQSubproblemAdmissible ε θ₁ θ₀ T θ u →
        lqSubproblemCost A B θ_star u_star T_star ≤ lqSubproblemCost A B θ u T := by
  have hcost : lqSubproblemCost A B θ_star u_star T_star =
      lqCalibrationPotential A B ε θ₁ - lqCalibrationPotential A B ε θ₀ := by
    rw [lqSubproblemCost_apply,
      show lqCalibrationPotential A B ε θ₁ - lqCalibrationPotential A B ε θ₀ =
        -(lqCalibrationPotential A B ε θ₀ - lqCalibrationPotential A B ε θ₁) by ring,
      ← integral_lqCalibrationDeriv_mul_eq_sub hA hB hε hadm_star, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t ht ↦ hmatch t (uIcc_of_le hadm_star.1 ▸ ht)
  exact ⟨hcost,
    fun hadm ↦ hcost ▸ lqCalibrationPotential_sub_le_lqSubproblemCost_symm hA hB hε hadm⟩

/-- **Global free-horizon optimality in the saturated regime (Subproblem 1: `θ₀ → θ₁`).** -/
theorem saturatedLQ1_optimal {A B ε θ₀ θ₁ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (hS : lqSatThreshold A B ε ≤ θ₀) (hθ : θ₀ ≤ θ₁) :
    IsLQSubproblemAdmissible ε θ₀ θ₁ ((θ₁ - θ₀) / ε) (fun t ↦ θ₀ + ε * t) (fun _ ↦ ε) ∧
      ∀ {T : ℝ} {θ u : ℝ → ℝ}, IsLQSubproblemAdmissible ε θ₀ θ₁ T θ u →
        lqSubproblemCost A B (fun t ↦ θ₀ + ε * t) (fun _ ↦ ε) ((θ₁ - θ₀) / ε) ≤
          lqSubproblemCost A B θ u T := by
  have hadm1 := isLQSubproblemAdmissible_linear ε θ₀ θ₁ ((θ₁ - θ₀) / ε) ε
    (div_nonneg (sub_nonneg.mpr hθ) hε.le) ⟨by linarith, le_rfl⟩ (by field_simp [hε.ne']; ring)
  exact ⟨hadm1, (lqSubproblemCost_optimal_fwd hA hB hε hadm1 fun t ht ↦
    lqRunningCost_eq_calibrationDeriv_mul_eps hA hB hε (by nlinarith [ht.1])).2⟩

/-- **Global free-horizon optimality in the saturated regime (Subproblem 2: `θ₁ → θ₀`).** -/
theorem saturatedLQ2_optimal {A B ε θ₀ θ₁ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (hS : lqSatThreshold A B ε ≤ θ₀) (hθ : θ₀ ≤ θ₁) :
    IsLQSubproblemAdmissible ε θ₁ θ₀ ((θ₁ - θ₀) / ε) (fun t ↦ θ₁ - ε * t) (fun _ ↦ -ε) ∧
      ((θ₁ - θ₀) / ε + (θ₁ - θ₀) / ε = 2 * (θ₁ - θ₀) / ε) ∧
      ∀ {T : ℝ} {θ u : ℝ → ℝ}, IsLQSubproblemAdmissible ε θ₁ θ₀ T θ u →
        lqSubproblemCost A B (fun t ↦ θ₁ - ε * t) (fun _ ↦ -ε) ((θ₁ - θ₀) / ε) ≤
          lqSubproblemCost A B θ u T := by
  have hadm2 : IsLQSubproblemAdmissible ε θ₁ θ₀ ((θ₁ - θ₀) / ε)
      (fun t ↦ θ₁ - ε * t) (fun _ ↦ -ε) := by
    simpa only [sub_eq_add_neg, neg_mul] using
      isLQSubproblemAdmissible_linear ε θ₁ θ₀ ((θ₁ - θ₀) / ε) (-ε)
        (div_nonneg (sub_nonneg.mpr hθ) hε.le) ⟨le_rfl, by linarith⟩ (by field_simp [hε.ne']; ring)
  refine ⟨hadm2, by ring, (lqSubproblemCost_optimal_rev hA hB hε hadm2 fun t ht ↦ ?_).2⟩
  have ht2 : ε * t ≤ θ₁ - θ₀ := by
    have hm := mul_le_mul_of_nonneg_left ht.2 hε.le; rwa [mul_div_cancel₀ _ hε.ne'] at hm
  rw [show lqRunningCost A B (θ₁ - ε * t) (-ε) = lqRunningCost A B (θ₁ - ε * t) ε by
    simp [lqRunningCost_apply], lqRunningCost_eq_calibrationDeriv_mul_eps hA hB hε (by linarith)]
  ring

/-- **Global free-horizon optimality in the pure-exponential regime (Subproblem 1: `θ₀ → θ₁`).** -/
theorem pureExpLQ1_optimal {A B ε θ₀ θ₁ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ₁)
    (hS : θ₁ ≤ lqSatThreshold A B ε) :
    let T_exp := Real.sqrt (A / B) * Real.log (θ₁ / θ₀)
    let θ_exp := fun t ↦ θ₀ * Real.exp (Real.sqrt (B / A) * t)
    IsLQSubproblemAdmissible ε θ₀ θ₁ T_exp θ_exp (unconstrainedLQControl1 A B θ₀) ∧
      lqSubproblemCost A B θ_exp (unconstrainedLQControl1 A B θ₀) T_exp =
        Real.sqrt (A * B) * (θ₁ ^ 2 - θ₀ ^ 2) ∧
      ∀ {T : ℝ} {θ u : ℝ → ℝ}, IsLQSubproblemAdmissible ε θ₀ θ₁ T θ u →
        lqSubproblemCost A B θ_exp (unconstrainedLQControl1 A B θ₀) T_exp ≤
          lqSubproblemCost A B θ u T := by
  intro T_exp θ_exp; have hθ₁ : 0 < θ₁ := lt_of_lt_of_le hθ₀ hθ
  have hfin : θ_exp T_exp = θ₁ := exp1_eval hA hB hθ₀ hθ₁
  have hst_le : ∀ {t : ℝ}, t ≤ T_exp → θ_exp t ≤ lqSatThreshold A B ε := fun ht ↦
    ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _))) hθ₀.le).trans_eq hfin).trans hS
  have hadm1 : IsLQSubproblemAdmissible ε θ₀ θ₁ T_exp θ_exp (unconstrainedLQControl1 A B θ₀) :=
    isLQSubproblemAdmissible_of_hasDerivAt
      (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg ((one_le_div hθ₀).mpr hθ)))
      (by rw [unconstrainedLQControl1_def]; exact (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn)
      (fun _ ht ↦ unconstrained1_control_mem_Icc hA hB hε hθ₀ (hst_le ht.2))
      (fun t _ ↦ (unconstrainedLQExtremal1_properties hA hB.le θ₀ t).1) (by simp [θ_exp]) hfin
  obtain ⟨hcost, hmin⟩ := lqSubproblemCost_optimal_fwd hA hB hε hadm1
    (fun _ ht ↦ unconstrained1_runningCost_eq hA hB hθ₀ (hst_le ht.2))
  exact ⟨hadm1, hcost.trans (by simp only [lqCalibrationPotential_apply, not_le.mpr hθ₁,
    not_le.mpr hθ₀, hS, hθ.trans hS, ↓reduceIte]; ring), hmin⟩

/-- **Global free-horizon optimality in the pure-exponential regime (Subproblem 2: `θ₁ → θ₀`).** -/
theorem pureExpLQ2_optimal {A B ε θ₀ θ₁ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ₁)
    (hS : θ₁ ≤ lqSatThreshold A B ε) :
    let T_exp := Real.sqrt (A / B) * Real.log (θ₁ / θ₀)
    let θ_exp := fun t ↦ θ₁ * Real.exp (-Real.sqrt (B / A) * t)
    IsLQSubproblemAdmissible ε θ₁ θ₀ T_exp θ_exp (unconstrainedLQControl2 A B θ₁) ∧
      lqSubproblemCost A B θ_exp (unconstrainedLQControl2 A B θ₁) T_exp =
        Real.sqrt (A * B) * (θ₁ ^ 2 - θ₀ ^ 2) ∧
      ∀ {T : ℝ} {θ u : ℝ → ℝ}, IsLQSubproblemAdmissible ε θ₁ θ₀ T θ u →
        lqSubproblemCost A B θ_exp (unconstrainedLQControl2 A B θ₁) T_exp ≤
          lqSubproblemCost A B θ u T := by
  intro T_exp θ_exp; have hθ₁ : 0 < θ₁ := lt_of_lt_of_le hθ₀ hθ
  have hc : 0 < Real.sqrt (B / A) := Real.sqrt_pos.mpr (div_pos hB hA)
  have hfin : θ_exp T_exp = θ₀ := exp2_eval hA hB hθ₁ hθ₀
  have hle_t : ∀ {t : ℝ}, 0 ≤ t → θ_exp t ≤ lqSatThreshold A B ε := fun ht ↦
    (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [ht, hc.le]))
      hθ₁.le).trans (by linarith)
  have hadm2 : IsLQSubproblemAdmissible ε θ₁ θ₀ T_exp θ_exp (unconstrainedLQControl2 A B θ₁) :=
    isLQSubproblemAdmissible_of_hasDerivAt
      (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg ((one_le_div hθ₀).mpr hθ)))
      (by rw [unconstrainedLQControl2_def]; exact (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn)
      (fun _ ht ↦ unconstrained2_control_mem_Icc hA hB hε hθ₁ (hle_t ht.1))
      (fun t _ ↦ (unconstrainedLQExtremal2_properties hA hB.le θ₁ t).1) (by simp [θ_exp]) hfin
  obtain ⟨hcost, hmin⟩ := lqSubproblemCost_optimal_rev hA hB hε hadm2 fun t ht ↦ by
    have hid := lqRunningCost_exp_eq_calibrationDeriv_mul (ε := ε) hA hB
      (mul_pos hθ₁ (Real.exp_pos _)) (hle_t ht.1) (-1) (by norm_num)
    rw [show unconstrainedLQControl2 A B θ₁ t = (-1) * Real.sqrt (B / A) * θ_exp t by
      simp only [unconstrainedLQControl2_apply, θ_exp]; ring]; exact hid.trans (neg_one_mul _)
  exact ⟨hadm2, hcost.trans (by simp only [lqCalibrationPotential_apply, not_le.mpr hθ₁,
    not_le.mpr hθ₀, hS, hθ.trans hS, ↓reduceIte]; ring), hmin⟩

/-! #### Mixed regime `0 < θ₀ < θ_* < θ₁`: paper formula vs repaired optimal pair -/

/-- Second-phase switching time `-√(A / B) * log (√(A / B) * (ε / θ₁))` displayed in the source. -/
noncomputable def paperLQSwitchTime2 (A B ε θ₁ : ℝ) : ℝ :=
  -Real.sqrt (A / B) * Real.log (Real.sqrt (A / B) * (ε / θ₁))
lemma paperLQSwitchTime2_def (A B ε : ℝ) : paperLQSwitchTime2 A B ε =
    fun θ₁ ↦ -Real.sqrt (A / B) * Real.log (Real.sqrt (A / B) * (ε / θ₁)) := rfl
@[simp, grind =] lemma paperLQSwitchTime2_apply (A B ε θ₁ : ℝ) : paperLQSwitchTime2 A B ε θ₁ =
    -Real.sqrt (A / B) * Real.log (Real.sqrt (A / B) * (ε / θ₁)) := rfl

/-- Second-phase control displayed in the source. -/
noncomputable def paperLQControl2 (A B ε θ₁ t : ℝ) : ℝ :=
  if t < paperLQSwitchTime2 A B ε θ₁ then -ε else unconstrainedLQControl2 A B θ₁ t
lemma paperLQControl2_def (A B ε θ₁ : ℝ) : paperLQControl2 A B ε θ₁ =
    fun t ↦ if t < paperLQSwitchTime2 A B ε θ₁ then -ε else unconstrainedLQControl2 A B θ₁ t := rfl
@[simp, grind =] lemma paperLQControl2_apply (A B ε θ₁ t : ℝ) : paperLQControl2 A B ε θ₁ t =
    if t < paperLQSwitchTime2 A B ε θ₁ then -ε else unconstrainedLQControl2 A B θ₁ t := rfl

/-- Second-phase horizon `√(A / B) * log (θ₁ / θ₀)` displayed in the source for the mixed regime. -/
noncomputable def paperLQTime2 (A B θ₀ θ₁ : ℝ) : ℝ := Real.sqrt (A / B) * Real.log (θ₁ / θ₀)
lemma paperLQTime2_def (A B θ₀ : ℝ) :
    paperLQTime2 A B θ₀ = fun θ₁ ↦ Real.sqrt (A / B) * Real.log (θ₁ / θ₀) := rfl
@[simp, grind =] lemma paperLQTime2_apply (A B θ₀ θ₁ : ℝ) :
    paperLQTime2 A B θ₀ θ₁ = Real.sqrt (A / B) * Real.log (θ₁ / θ₀) := rfl

/-- Exact terminal angle reached by `Papers.«arxiv-1903.00557».paperLQControl2` at
`Papers.«arxiv-1903.00557».paperLQTime2`. -/
theorem terminalAngle_paperLQControl2_eq {A B ε θ₀ θ₁ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (hθ₀ : 0 < θ₀)
    (hS0 : θ₀ < lqSatThreshold A B ε) (hS1 : lqSatThreshold A B ε < θ₁) :
    θ₁ + (∫ s in (0 : ℝ)..(paperLQTime2 A B θ₀ θ₁), paperLQControl2 A B ε θ₁ s) =
      θ₀ + lqSatThreshold A B ε *
        (θ₁ / lqSatThreshold A B ε - 1 - Real.log (θ₁ / lqSatThreshold A B ε)) := by
  set θstar := lqSatThreshold A B ε; have hθstar : 0 < θstar := lqSatThreshold_pos hA hB hε
  have hθ₁ : 0 < θ₁ := hθstar.trans hS1
  have hcinv : 0 < Real.sqrt (A / B) := Real.sqrt_pos.mpr (div_pos hA hB)
  set sw := paperLQSwitchTime2 A B ε θ₁; set T₂ := paperLQTime2 A B θ₀ θ₁
  have hsw_eq : sw = Real.sqrt (A / B) * Real.log (θ₁ / θstar) := by
    have harg : Real.sqrt (A / B) * (ε / θ₁) = (θ₁ / θstar)⁻¹ := by
      dsimp only [θstar]; rw [lqSatThreshold_apply]; field_simp [hθ₁.ne', hε.ne', hcinv.ne']
    rw [show sw = -Real.sqrt (A / B) * Real.log (Real.sqrt (A / B) * (ε / θ₁)) from rfl,
      harg, Real.log_inv]; ring
  have hsw_pos : 0 < sw := hsw_eq ▸ mul_pos hcinv (Real.log_pos ((one_lt_div hθstar).mpr hS1))
  have hsw_lt : sw < T₂ := hsw_eq ▸ mul_lt_mul_of_pos_left
    (Real.log_lt_log (div_pos hθ₁ hθstar) (div_lt_div_of_pos_left hθ₁ hθ₀ hS0)) hcinv
  have hu2_cont : Continuous (unconstrainedLQControl2 A B θ₁) := by
    rw [unconstrainedLQControl2_def]
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hu2_int : IntervalIntegrable (unconstrainedLQControl2 A B θ₁) volume sw T₂ :=
    hu2_cont.intervalIntegrable sw T₂
  have hae1 : ∀ᵐ s, s ∈ uIoc 0 sw → paperLQControl2 A B ε θ₁ s = -ε := by
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ sw by simp [ae_iff, measure_singleton]] with s hs hmem
    rw [uIoc_of_le hsw_pos.le] at hmem
    simp only [paperLQControl2_apply, sw, lt_of_le_of_ne hmem.2 hs, ↓reduceIte]
  have heq2 : EqOn (paperLQControl2 A B ε θ₁) (unconstrainedLQControl2 A B θ₁) (uIcc sw T₂) := by
    rw [uIcc_of_le hsw_lt.le]; intro s hs
    simp only [paperLQControl2_apply, sw, not_lt.mpr hs.1, ↓reduceIte]
  have hi1 : IntervalIntegrable (paperLQControl2 A B ε θ₁) volume 0 sw :=
    (intervalIntegrable_const (c := -ε)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hae1.mono fun _ h hm ↦ (h hm).symm))
  have hi2 : IntervalIntegrable (paperLQControl2 A B ε θ₁) volume sw T₂ :=
    hu2_int.congr fun s hs ↦ (heq2 (uIoc_subset_uIcc hs)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    show (∫ s in (0 : ℝ)..sw, paperLQControl2 A B ε θ₁ s) = -ε * sw by
      rw [intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, mul_comm],
    show (∫ s in sw..T₂, paperLQControl2 A B ε θ₁ s) = θ₀ - θstar by
      rw [intervalIntegral.integral_congr heq2, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (unconstrainedLQExtremal2_properties hA hB.le θ₁ s).1) hu2_int,
        show T₂ = Real.sqrt (A / B) * Real.log (θ₁ / θ₀) from rfl, hsw_eq,
        exp2_eval hA hB hθ₁ hθ₀, exp2_eval hA hB hθ₁ hθstar], hsw_eq,
    show -ε * (Real.sqrt (A / B) * Real.log (θ₁ / θstar)) = -θstar * Real.log (θ₁ / θstar) by
      dsimp only [θstar]; rw [lqSatThreshold_apply]; ring]
  field_simp [hθstar.ne']; ring

/-- Strict overshoot `θ₁ + ∫ s in 0..(paperLQTime2 A B θ₀ θ₁), paperLQControl2 A B ε θ₁ s > θ₀`. -/
theorem terminalAngle_paperLQControl2_gt {A B ε θ₀ θ₁ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (hθ₀ : 0 < θ₀)
    (hS0 : θ₀ < lqSatThreshold A B ε) (hS1 : lqSatThreshold A B ε < θ₁) :
    θ₀ < θ₁ + ∫ s in (0 : ℝ)..(paperLQTime2 A B θ₀ θ₁), paperLQControl2 A B ε θ₁ s := by
  rw [terminalAngle_paperLQControl2_eq hA hB hε hθ₀ hS0 hS1]
  have hθstar : 0 < lqSatThreshold A B ε := lqSatThreshold_pos hA hB hε
  have hratio_gt : 1 < θ₁ / lqSatThreshold A B ε := (one_lt_div hθstar).mpr hS1
  have hlog := Real.log_lt_sub_one_of_pos (zero_lt_one.trans hratio_gt) hratio_gt.ne'; nlinarith

/-- Concrete mixed-regime counterexample (`A = 1`, `B = 1`, `ε = 1/4`, `θ₀ = 1/6`, `θ₁ = 1/2`). -/
theorem not_isLQSubproblemAdmissible_paperLQ2_counterexample (θ : ℝ → ℝ) :
    ¬ IsLQSubproblemAdmissible (1 / 4) (1 / 2) (1 / 6)
        (paperLQTime2 1 1 (1 / 6) (1 / 2)) θ (paperLQControl2 1 1 (1 / 4) (1 / 2)) := by
  intro hadm; have hthresh : lqSatThreshold 1 1 (1 / 4) = 1 / 4 := by simp [lqSatThreshold_apply]
  have hgt := terminalAngle_paperLQControl2_gt (A := 1) (B := 1) (ε := 1 / 4)
    (θ₀ := 1 / 6) (θ₁ := 1 / 2) zero_lt_one zero_lt_one (by norm_num) (by norm_num)
    (by rw [hthresh]; norm_num) (by rw [hthresh]; norm_num)
  linarith [hadm.2.2.2.1 _ ⟨hadm.1, le_rfl⟩, hadm.2.2.2.2]

/-- Repaired second-phase switching time `(θ₁ - lqSatThreshold A B ε) / ε` in the mixed regime. -/
noncomputable def repairedLQSwitch2 (A B ε θ₁ : ℝ) : ℝ := (θ₁ - lqSatThreshold A B ε) / ε
lemma repairedLQSwitch2_def (A B ε : ℝ) :
    repairedLQSwitch2 A B ε = fun θ₁ ↦ (θ₁ - lqSatThreshold A B ε) / ε := rfl
@[simp, grind =] lemma repairedLQSwitch2_apply (A B ε θ₁ : ℝ) :
    repairedLQSwitch2 A B ε θ₁ = (θ₁ - lqSatThreshold A B ε) / ε := rfl

/-- Repaired optimal mixed-regime duration `(θ₁ - θ_*) / ε + √(A / B) * log (θ_* / θ₀)`. -/
noncomputable def repairedLQTime2 (A B ε θ₀ θ₁ : ℝ) : ℝ :=
  (θ₁ - lqSatThreshold A B ε) / ε + Real.sqrt (A / B) * Real.log (lqSatThreshold A B ε / θ₀)
lemma repairedLQTime2_def (A B ε θ₀ : ℝ) : repairedLQTime2 A B ε θ₀ = fun θ₁ ↦
    (θ₁ - lqSatThreshold A B ε) / ε +
      Real.sqrt (A / B) * Real.log (lqSatThreshold A B ε / θ₀) := rfl
@[simp, grind =] lemma repairedLQTime2_apply (A B ε θ₀ θ₁ : ℝ) : repairedLQTime2 A B ε θ₀ θ₁ =
    (θ₁ - lqSatThreshold A B ε) / ε +
      Real.sqrt (A / B) * Real.log (lqSatThreshold A B ε / θ₀) := rfl

/-- Repaired first-phase mixed-regime control. -/
noncomputable def repairedLQControl1 (A B ε θ₀ s : ℝ) : ℝ :=
  if s ≤ Real.sqrt (A / B) * Real.log (lqSatThreshold A B ε / θ₀) then
    unconstrainedLQControl1 A B θ₀ s else ε
lemma repairedLQControl1_def (A B ε θ₀ : ℝ) : repairedLQControl1 A B ε θ₀ = fun s ↦
    if s ≤ Real.sqrt (A / B) * Real.log (lqSatThreshold A B ε / θ₀) then
      unconstrainedLQControl1 A B θ₀ s else ε := rfl
@[simp, grind =] lemma repairedLQControl1_apply (A B ε θ₀ s : ℝ) :
    repairedLQControl1 A B ε θ₀ s =
      if s ≤ Real.sqrt (A / B) * Real.log (lqSatThreshold A B ε / θ₀) then
        unconstrainedLQControl1 A B θ₀ s else ε := rfl

/-- Repaired second-phase mixed-regime control. -/
noncomputable def repairedLQControl2 (A B ε θ₁ s : ℝ) : ℝ :=
  if s ≤ repairedLQSwitch2 A B ε θ₁ then -ε
  else -ε * Real.exp (-Real.sqrt (B / A) * (s - repairedLQSwitch2 A B ε θ₁))
lemma repairedLQControl2_def (A B ε θ₁ : ℝ) : repairedLQControl2 A B ε θ₁ = fun s ↦
    if s ≤ repairedLQSwitch2 A B ε θ₁ then -ε
    else -ε * Real.exp (-Real.sqrt (B / A) * (s - repairedLQSwitch2 A B ε θ₁)) := rfl
@[simp, grind =] lemma repairedLQControl2_apply (A B ε θ₁ s : ℝ) :
    repairedLQControl2 A B ε θ₁ s = if s ≤ repairedLQSwitch2 A B ε θ₁ then -ε
      else -ε * Real.exp (-Real.sqrt (B / A) * (s - repairedLQSwitch2 A B ε θ₁)) := rfl

/-- **Global free-horizon optimality in the mixed regime (Subproblem 1: `θ₀ → θ₁`).** -/
theorem repairedLQ1_optimal {A B ε θ₀ θ₁ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (hθ₀ : 0 < θ₀)
    (hS0 : θ₀ < lqSatThreshold A B ε) (hS1 : lqSatThreshold A B ε < θ₁) :
    let sw₁ := Real.sqrt (A / B) * Real.log (lqSatThreshold A B ε / θ₀)
    let θ_rep1 := fun s ↦ if s ≤ sw₁ then θ₀ * Real.exp (Real.sqrt (B / A) * s)
      else lqSatThreshold A B ε + ε * (s - sw₁)
    IsLQSubproblemAdmissible ε θ₀ θ₁ (repairedLQTime2 A B ε θ₀ θ₁)
        θ_rep1 (repairedLQControl1 A B ε θ₀) ∧
      ∀ {T : ℝ} {θ u : ℝ → ℝ}, IsLQSubproblemAdmissible ε θ₀ θ₁ T θ u →
        lqSubproblemCost A B θ_rep1 (repairedLQControl1 A B ε θ₀)
          (repairedLQTime2 A B ε θ₀ θ₁) ≤ lqSubproblemCost A B θ u T := by
  intro sw₁ θ_rep1; have hθstar : 0 < lqSatThreshold A B ε := lqSatThreshold_pos hA hB hε
  have hc : 0 < Real.sqrt (B / A) := Real.sqrt_pos.mpr (div_pos hB hA)
  have hmul : Real.sqrt (B / A) * Real.sqrt (A / B) = 1 := sqrt_div_mul_sqrt_div hA hB
  set T₁ := repairedLQTime2 A B ε θ₀ θ₁
  have hst_sw : θ₀ * Real.exp (Real.sqrt (B / A) * sw₁) = lqSatThreshold A B ε :=
    exp1_eval hA hB hθ₀ hθstar
  have hu_sw : unconstrainedLQControl1 A B θ₀ sw₁ = ε := by
    rw [unconstrainedLQControl1_apply, mul_assoc, mul_comm (Real.sqrt (B / A)), hst_sw,
      lqSatThreshold_apply, mul_assoc, mul_comm (Real.sqrt (A / B)), hmul, mul_one]
  have hsw₁_pos : 0 < sw₁ :=
    mul_pos (Real.sqrt_pos.mpr (div_pos hA hB)) (Real.log_pos ((one_lt_div hθ₀).mpr hS0))
  have hsw₁_lt : sw₁ < T₁ := by
    have hpos : 0 < (θ₁ - lqSatThreshold A B ε) / ε := div_pos (sub_pos.mpr hS1) hε
    dsimp only [T₁, sw₁]; rw [repairedLQTime2_apply]; linarith
  have hle_sw : ∀ {s : ℝ}, s ≤ sw₁ → θ₀ * Real.exp (Real.sqrt (B / A) * s) ≤
      lqSatThreshold A B ε := fun hs ↦ hst_sw ▸ mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hc.le)) hθ₀.le
  have hu_cont : Continuous (repairedLQControl1 A B ε θ₀) := by
    rw [repairedLQControl1_def]; exact Continuous.if_le
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      continuous_const continuous_id continuous_const fun s hs ↦ hs ▸ hu_sw
  have hderiv : ∀ s : ℝ, HasDerivAt θ_rep1 (repairedLQControl1 A B ε θ₀ s) s := fun s ↦ by
    rw [repairedLQControl1_apply]; exact hasDerivAt_if_le
      (f := fun x ↦ θ₀ * Real.exp (Real.sqrt (B / A) * x)) (f' := unconstrainedLQControl1 A B θ₀)
      (g' := fun _ ↦ ε) (c := sw₁) (s := s)
      (fun x _ ↦ (unconstrainedLQExtremal1_properties hA hB.le θ₀ x).1)
      (fun x _ ↦ ((((hasDerivAt_id' x).sub_const sw₁).const_mul ε).const_add
        (lqSatThreshold A B ε)).congr_deriv (by ring)) (by rw [hst_sw]; ring) hu_sw
  have hadm1 : IsLQSubproblemAdmissible ε θ₀ θ₁ T₁ θ_rep1 (repairedLQControl1 A B ε θ₀) := by
    refine isLQSubproblemAdmissible_of_hasDerivAt (hsw₁_pos.trans hsw₁_lt).le
      hu_cont.continuousOn (fun s _ ↦ ?_) (fun s _ ↦ hderiv s)
      (by simp [θ_rep1, hsw₁_pos.le]) ?_
    · rw [repairedLQControl1_apply]; split_ifs with hs
      · exact unconstrained1_control_mem_Icc hA hB hε hθ₀ (hle_sw hs)
      · exact ⟨by linarith, le_rfl⟩
    · dsimp only [θ_rep1]; simp only [not_le.mpr hsw₁_lt, ↓reduceIte]
      dsimp only [T₁, sw₁]; rw [repairedLQTime2_apply]; field_simp [hε.ne']; ring
  refine ⟨hadm1, (lqSubproblemCost_optimal_fwd hA hB hε hadm1 fun s _ ↦ ?_).2⟩
  dsimp only [θ_rep1]; rw [repairedLQControl1_apply]
  change lqRunningCost A B _ (if s ≤ sw₁ then _ else _) = _; split_ifs with hle
  · exact unconstrained1_runningCost_eq hA hB hθ₀ (hle_sw hle)
  · push Not at hle
    exact lqRunningCost_eq_calibrationDeriv_mul_eps hA hB hε
      (by linarith [mul_nonneg hε.le (sub_pos.mpr hle).le])

/-- **Global free-horizon optimality in the mixed regime (Subproblem 2: `θ₁ → θ₀`).** -/
theorem repairedLQ2_optimal {A B ε θ₀ θ₁ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (hθ₀ : 0 < θ₀)
    (hS0 : θ₀ < lqSatThreshold A B ε) (hS1 : lqSatThreshold A B ε < θ₁) :
    let sw₂ := repairedLQSwitch2 A B ε θ₁
    let θ_rep2 := fun s ↦ if s ≤ sw₂ then θ₁ - ε * s
      else lqSatThreshold A B ε * Real.exp (-Real.sqrt (B / A) * (s - sw₂))
    IsLQSubproblemAdmissible ε θ₁ θ₀ (repairedLQTime2 A B ε θ₀ θ₁)
        θ_rep2 (repairedLQControl2 A B ε θ₁) ∧
      (repairedLQTime2 A B ε θ₀ θ₁ + repairedLQTime2 A B ε θ₀ θ₁ =
        2 * repairedLQTime2 A B ε θ₀ θ₁) ∧
      ∀ {T : ℝ} {θ u : ℝ → ℝ}, IsLQSubproblemAdmissible ε θ₁ θ₀ T θ u →
        lqSubproblemCost A B θ_rep2 (repairedLQControl2 A B ε θ₁)
          (repairedLQTime2 A B ε θ₀ θ₁) ≤ lqSubproblemCost A B θ u T := by
  intro sw₂ θ_rep2; have hθstar : 0 < lqSatThreshold A B ε := lqSatThreshold_pos hA hB hε
  have hc : 0 < Real.sqrt (B / A) := Real.sqrt_pos.mpr (div_pos hB hA)
  have hmul : Real.sqrt (B / A) * Real.sqrt (A / B) = 1 := sqrt_div_mul_sqrt_div hA hB
  set T₂ := repairedLQTime2 A B ε θ₀ θ₁
  have hsw₂_pos : 0 < sw₂ := div_pos (sub_pos.mpr hS1) hε
  have hsw₂_lt : sw₂ < T₂ := by
    have hlog_pos : 0 < Real.sqrt (A / B) * Real.log (lqSatThreshold A B ε / θ₀) :=
      mul_pos (Real.sqrt_pos.mpr (div_pos hA hB)) (Real.log_pos ((one_lt_div hθ₀).mpr hS0))
    dsimp only [T₂, sw₂]; rw [repairedLQTime2_apply, repairedLQSwitch2_apply]; linarith
  have hst_sw : θ₁ - ε * sw₂ = lqSatThreshold A B ε := by
    dsimp only [sw₂]; rw [repairedLQSwitch2_apply]; field_simp [hε.ne']; ring
  have hu_cont : Continuous (repairedLQControl2 A B ε θ₁) := by
    rw [repairedLQControl2_def]; exact Continuous.if_le continuous_const
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))))
      continuous_id continuous_const fun s hs ↦ by simp [hs]
  have hderiv_exp : ∀ s : ℝ, HasDerivAt
      (fun r : ℝ ↦ lqSatThreshold A B ε * Real.exp (-Real.sqrt (B / A) * (r - sw₂)))
      (-ε * Real.exp (-Real.sqrt (B / A) * (s - sw₂))) s := fun s ↦ by
    refine (((((hasDerivAt_id' s).sub_const sw₂).const_mul
      (-Real.sqrt (B / A))).exp).const_mul (lqSatThreshold A B ε)).congr_deriv ?_
    rw [lqSatThreshold_apply, show ε * Real.sqrt (A / B) *
        (Real.exp (-Real.sqrt (B / A) * (s - sw₂)) * (-Real.sqrt (B / A) * 1)) =
      -ε * (Real.sqrt (B / A) * Real.sqrt (A / B)) * Real.exp (-Real.sqrt (B / A) * (s - sw₂)) by
        ring, hmul, mul_one]
  have hderiv : ∀ s : ℝ, HasDerivAt θ_rep2 (repairedLQControl2 A B ε θ₁ s) s := fun s ↦ by
    rw [repairedLQControl2_apply]; change HasDerivAt θ_rep2 (if s ≤ sw₂ then -ε else _) s
    exact hasDerivAt_if_le (f := fun x ↦ θ₁ - ε * x) (f' := fun _ ↦ -ε)
      (g' := fun x ↦ -ε * Real.exp (-Real.sqrt (B / A) * (x - sw₂))) (c := sw₂) (s := s)
      (fun x _ ↦ (((hasDerivAt_const x θ₁).sub
        ((hasDerivAt_id' x).const_mul ε)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring))
      (fun x _ ↦ hderiv_exp x) (by rw [hst_sw]; simp) (by simp)
  have hadm2 : IsLQSubproblemAdmissible ε θ₁ θ₀ T₂ θ_rep2 (repairedLQControl2 A B ε θ₁) := by
    refine isLQSubproblemAdmissible_of_hasDerivAt (hsw₂_pos.trans hsw₂_lt).le
      hu_cont.continuousOn (fun s _ ↦ ?_) (fun s _ ↦ hderiv s)
      (by simp [θ_rep2, hsw₂_pos.le]) ?_
    · rw [repairedLQControl2_apply]; split_ifs with hs
      · exact ⟨le_rfl, by linarith [hε.le]⟩
      · push Not at hs; have h1 : Real.exp (-Real.sqrt (B / A) * (s - sw₂)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hs.le, hc.le])
        have hposE := Real.exp_pos (-Real.sqrt (B / A) * (s - sw₂))
        exact ⟨by nlinarith, by nlinarith⟩
    · dsimp only [θ_rep2]; simp only [not_le.mpr hsw₂_lt, ↓reduceIte]
      rw [show T₂ - sw₂ = Real.sqrt (A / B) * Real.log (lqSatThreshold A B ε / θ₀) by
        dsimp only [T₂, sw₂]; rw [repairedLQTime2_apply, repairedLQSwitch2_apply]; ring]
      exact exp2_eval hA hB hθstar hθ₀
  refine ⟨hadm2, by ring, (lqSubproblemCost_optimal_rev hA hB hε hadm2 fun s _ ↦ ?_).2⟩
  dsimp only [θ_rep2]; rw [repairedLQControl2_apply]
  change lqRunningCost A B _ (if s ≤ sw₂ then -ε else _) = _; split_ifs with hle
  · have hθ_ge : lqSatThreshold A B ε ≤ θ₁ - ε * s := by
      have hm := mul_le_mul_of_nonneg_left hle hε.le
      rw [show sw₂ = (θ₁ - lqSatThreshold A B ε) / ε from rfl, mul_div_cancel₀ _ hε.ne'] at hm
      linarith
    have hid := lqRunningCost_eq_calibrationDeriv_mul_eps hA hB hε hθ_ge
    rw [show lqRunningCost A B (θ₁ - ε * s) (-ε) = lqRunningCost A B (θ₁ - ε * s) ε by
      simp [lqRunningCost_apply], hid]; ring
  · push Not at hle; set E := Real.exp (-Real.sqrt (B / A) * (s - sw₂))
    have hexp1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hle.le, hc.le])
    have hu_eq : -ε * E = (-1) * Real.sqrt (B / A) * (lqSatThreshold A B ε * E) := by
      rw [lqSatThreshold_apply, show -ε * E = -ε * (Real.sqrt (B / A) * Real.sqrt (A / B)) * E by
        rw [hmul, mul_one]]; ring
    have hle_th : lqSatThreshold A B ε * E ≤ lqSatThreshold A B ε :=
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp1 hθstar.le
    rw [hu_eq, lqRunningCost_exp_eq_calibrationDeriv_mul hA hB (mul_pos hθstar (Real.exp_pos _))
      hle_th (-1) (by norm_num)]; ring

end Regimes

end Papers.arxiv_1903_00557
