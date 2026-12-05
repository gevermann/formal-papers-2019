module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Krug, Volker Mehrmann, Martin
   Schmidt, "Nonlinear Optimization of District Heating Networks", arXiv:1910.06453 (v2),
   https://arxiv.org/abs/1910.06453v2. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Papers.arxiv_1910_06453.NetworkTopology
public import Papers.arxiv_1910_06453.PipePhysics

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Space-Time PDE Discretizations and Trapezoidal Quadrature (`arXiv:1910.06453v2`)

This module formalizes Section 3 (*PDE Discretizations*) of *Nonlinear Optimization of District
Heating Networks* by Richard Krug, Volker Mehrmann, and Martin Schmidt (`arXiv:1910.06453v2`):

1. **Equidistant time and space grids**: uniform time step `timeStep` and grid nodes `timeNode` on
   $[0, t_{\mathrm{end}}]$ with exact bridge to `intervalIntegral.trapezoidalStep` and
   `intervalIntegral.trapezoidalNode`, together with uniform spatial step `spaceStep` and nodes
   `spaceNode` on $[0, L_a]$.
2. **Implicit Euler momentum discretization**: single-step (`IsImplEulerMomentumStep`) and
   horizon-wide (`IsImplEulerMomentumOn`) implicit Euler momentum balance, stationary reduction to
   `IsStationaryMomentum`, and unconditional existence and uniqueness
   (`existsUnique_implEulerMomentumStep`) via strict monotonicity and the Intermediate Value
   Theorem.
3. **Spatial semi-discretization and implicit Euler thermal scheme**: method-of-lines spatial
   semi-discretization (`IsSemiDiscrThermalAt`), fully implicit space-time upwind thermal step
   (`IsImplEulerThermalStep`) and grid scheme (`IsImplEulerThermalOn`), closed-form update
   `implEulerThermalUpdate`, unique cell solvability (`existsUnique_implEulerThermalStep`),
   ambient-temperature equilibrium invariance, and the discrete maximum/minimum principle both
   cell-wise (`implEulerThermal_mem_Icc`) and across the entire space-time grid
   (`implEulerThermalOn_mem_Icc`).
4. **Discretized depot ramp bounds and algebraic nodal mass balance**: finite-difference ramp rate
   bounds (`HasDiscrRampBound`, `HasDiscrDepotRampBounds`), preservation under sampling of smooth
   functions via the Mean Value Theorem (`hasDiscrRampBound_timeNode_of_abs_deriv_le`), and
   time-grid nodal mass conservation (`IsDiscrMassBalanced`).
5. **Central-difference spatial discretization**: interior three-point stencil
   (`IsCentralDiffThermalInteriorStep`), end-of-pipe backward closure
   (`IsCentralDiffThermalLastStep`), full scheme (`IsCentralDiffThermalOn`), exact equivalence with
   `IsImplEulerThermalOn` for $M_a = 1$, ambient-equilibrium invariance, and quadratic exactness of
   central differences (`centralDiffQuotient_quad`) contrasted with the $O(\Delta x)$ linear error
   of backward differences (`backwardDiffQuotient_quad`).
6. **Trapezoidal discretized cost and quadrature convergence**: `discrCost`, exact bridge to
   `intervalIntegral.compositeTrapezoidal`, affine exactness (`discrCost_affine`), the
   $O(\Delta t^2)$ $C^2$ quadrature error bound (`abs_integral_sub_discrCost_le`), asymptotic
   convergence as $N \to \infty$ (`tendsto_discrCost`), and a concrete $2 \times 2$ physical
   instantiation on `samplePipe` and `standardWaterFluid`.

## Main declarations

- `timeStep`, `timeNode`,
  `timeStep_eq_trapezoidalStep`, `timeNode_eq_trapezoidalNode`,
  `spaceStep`, `spaceNode`.
- `IsImplEulerMomentumStep`, `IsImplEulerMomentumOn`,
  `isImplEulerMomentumStep_self_iff`,
  `existsUnique_implEulerMomentumStep`.
- `IsSemiDiscrThermalAt`, `IsImplEulerThermalStep`,
  `IsImplEulerThermalOn`, `implEulerThermalUpdate`,
  `existsUnique_implEulerThermalStep`,
  `implEulerThermal_mem_Icc`, `implEulerThermalOn_mem_Icc`.
- `HasDiscrRampBound`, `HasDiscrDepotRampBounds`,
  `hasDiscrRampBound_timeNode_of_abs_deriv_le`,
  `Network.IsDiscrMassBalanced`.
- `IsCentralDiffThermalInteriorStep`,
  `IsCentralDiffThermalLastStep`, `IsCentralDiffThermalOn`,
  `isCentralDiffThermalOn_one_iff`,
  `centralDiffQuotient_quad`, `backwardDiffQuotient_quad`.
- `discrCost`, `discrCost_eq_compositeTrapezoidal`,
  `discrCost_affine`, `abs_integral_sub_discrCost_le`,
  `tendsto_discrCost`,
  `exists_discr_thermal_solutions_samplePipe`.

## Source correspondence

- `discretizations.tex`:
  - ,  (lines 1–31):
    `timeStep`, `timeNode`, `timeStep_eq_trapezoidalStep`, `timeNode_eq_trapezoidalNode`,
    `spaceStep`, `spaceNode`.
  -  (lines 33–59):
    `IsImplEulerMomentumStep`, `IsImplEulerMomentumOn`, `isImplEulerMomentumStep_self_iff`,
    `isImplEulerMomentumOn_const_iff`, `existsUnique_implEulerMomentumStep`.
  -  (lines 61–78):
    `IsSemiDiscrThermalAt`, `isSemiDiscrThermalAt_soilTemp`.
  -  (lines 85–103):
    `IsImplEulerThermalStep`, `IsImplEulerThermalOn`, `implEulerThermalUpdate`,
    `existsUnique_implEulerThermalStep`, `implEulerThermal_mem_Icc`,
    `implEulerThermalOn_mem_Icc`.
  - Discretized depot ramp constraints and
    (lines 104–127): `HasDiscrRampBound`, `HasDiscrDepotRampBounds`,
    `hasDiscrRampBound_timeNode_of_abs_deriv_le`, `Network.IsDiscrMassBalanced`.
  -  (lines 128–140):
    `discrCost`, `discrCost_eq_compositeTrapezoidal`, `discrCost_affine`,
    `abs_integral_sub_discrCost_le`, `tendsto_discrCost`.
  - , ,
     (lines 143–198):
    `IsCentralDiffThermalInteriorStep`, `IsCentralDiffThermalLastStep`,
    `IsCentralDiffThermalOn`, `isCentralDiffThermalOn_one_iff`,
    `isCentralDiffThermalOn_soilTemp`, `centralDiffQuotient_quad`,
    `backwardDiffQuotient_quad`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_1910_06453

/-! ### 1. Equidistant Time and Space Discretization Grids -/

section Grids

/-- Uniform time step $\Delta t = t_{\mathrm{end}} / N$ partitioning $[0, t_{\mathrm{end}}]$ into
`nSteps` subintervals (totalized to `0` when `nSteps = 0`; positivity and endpoint lemmas guard
`0 < nSteps` explicitly). -/
noncomputable def timeStep (tEnd : ℝ) (nSteps : ℕ) : ℝ := tEnd / nSteps

/-- Definitional unfolding of `timeStep`. -/
lemma timeStep_def (tEnd : ℝ) (nSteps : ℕ) : timeStep tEnd nSteps = tEnd / nSteps := by rfl

@[simp, grind =]
theorem timeStep_zero_right (tEnd : ℝ) : timeStep tEnd 0 = 0 := by simp [timeStep_def]

@[simp, grind =]
theorem timeStep_zero_left (nSteps : ℕ) : timeStep 0 nSteps = 0 := by simp [timeStep_def]

@[simp, grind =]
theorem timeStep_one (tEnd : ℝ) : timeStep tEnd 1 = tEnd := by simp [timeStep_def]

/-- Exact agreement between `timeStep` and `intervalIntegral.trapezoidalStep 0 tEnd nSteps`. -/
theorem timeStep_eq_trapezoidalStep (tEnd : ℝ) (nSteps : ℕ) :
    timeStep tEnd nSteps = intervalIntegral.trapezoidalStep 0 tEnd nSteps := by
  rw [timeStep_def, intervalIntegral.trapezoidalStep_def, sub_zero]

/-- Nonnegativity of `timeStep` when `0 ≤ tEnd`. -/
theorem timeStep_nonneg {tEnd : ℝ} (htEnd : 0 ≤ tEnd) (nSteps : ℕ) :
    0 ≤ timeStep tEnd nSteps := by
  rw [timeStep_eq_trapezoidalStep]
  exact intervalIntegral.trapezoidalStep_nonneg htEnd nSteps

/-- Strict positivity of `timeStep` when `0 < tEnd` and `0 < nSteps`. -/
theorem timeStep_pos {tEnd : ℝ} (htEnd : 0 < tEnd) {nSteps : ℕ} (hn : 0 < nSteps) :
    0 < timeStep tEnd nSteps := by
  rw [timeStep_eq_trapezoidalStep]
  exact intervalIntegral.trapezoidalStep_pos htEnd hn

/-- `timeStep` is nonzero when `0 < tEnd` and `0 < nSteps`. -/
theorem timeStep_ne_zero {tEnd : ℝ} (htEnd : 0 < tEnd) {nSteps : ℕ} (hn : 0 < nSteps) :
    timeStep tEnd nSteps ≠ 0 :=
  (timeStep_pos htEnd hn).ne'

/-- Equidistant time grid node $t_i = i t_{\mathrm{end}} / N$ for $i \in \mathbb{N}$. -/
noncomputable def timeNode (tEnd : ℝ) (nSteps i : ℕ) : ℝ := (i : ℝ) * tEnd / nSteps

/-- Definitional unfolding of `timeNode`. -/
lemma timeNode_def (tEnd : ℝ) (nSteps i : ℕ) :
    timeNode tEnd nSteps i = (i : ℝ) * tEnd / nSteps := by rfl

/-- Expressing `timeNode` as `(i : ℝ) * timeStep tEnd nSteps`. -/
theorem timeNode_eq_mul_timeStep (tEnd : ℝ) (nSteps i : ℕ) :
    timeNode tEnd nSteps i = (i : ℝ) * timeStep tEnd nSteps := by
  rw [timeNode_def, timeStep_def, mul_div_assoc]

/-- Exact agreement between `timeNode` and `intervalIntegral.trapezoidalNode 0 tEnd nSteps i`. -/
theorem timeNode_eq_trapezoidalNode (tEnd : ℝ) (nSteps i : ℕ) :
    timeNode tEnd nSteps i = intervalIntegral.trapezoidalNode 0 tEnd nSteps i := by
  rw [timeNode_eq_mul_timeStep, timeStep_eq_trapezoidalStep,
    intervalIntegral.trapezoidalNode_def, zero_add]

@[simp, grind =]
theorem timeNode_zero (tEnd : ℝ) (nSteps : ℕ) : timeNode tEnd nSteps 0 = 0 := by
  simp [timeNode_def]

/-- The final time grid node $t_N$ equals `tEnd` when `0 < nSteps`. -/
theorem timeNode_self (tEnd : ℝ) {nSteps : ℕ} (hn : 0 < nSteps) :
    timeNode tEnd nSteps nSteps = tEnd := by
  rw [timeNode_eq_trapezoidalNode]
  exact intervalIntegral.trapezoidalNode_self 0 tEnd hn.ne'

/-- Consecutive time grid nodes differ by `timeStep tEnd nSteps` for all `nSteps : ℕ`. -/
theorem timeNode_succ_sub_timeNode (tEnd : ℝ) (nSteps i : ℕ) :
    timeNode tEnd nSteps (i + 1) - timeNode tEnd nSteps i = timeStep tEnd nSteps := by
  rw [timeNode_eq_trapezoidalNode, timeNode_eq_trapezoidalNode, timeStep_eq_trapezoidalStep]
  exact intervalIntegral.trapezoidalNode_succ_sub 0 tEnd nSteps i

/-- Monotonicity of `timeNode` in the index `i` when `0 ≤ tEnd`. -/
theorem timeNode_mono {tEnd : ℝ} (htEnd : 0 ≤ tEnd) (nSteps : ℕ) {i j : ℕ} (hij : i ≤ j) :
    timeNode tEnd nSteps i ≤ timeNode tEnd nSteps j := by
  rw [timeNode_eq_trapezoidalNode, timeNode_eq_trapezoidalNode]
  exact intervalIntegral.trapezoidalNode_mono htEnd nSteps hij

/-- Strict monotonicity of `timeNode` in the index `i` when `0 < tEnd` and `0 < nSteps`. -/
theorem timeNode_strictMono {tEnd : ℝ} (htEnd : 0 < tEnd) {nSteps : ℕ} (hn : 0 < nSteps) :
    StrictMono (timeNode tEnd nSteps) := by
  intro i j hij
  rw [timeNode_eq_mul_timeStep, timeNode_eq_mul_timeStep]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (timeStep_pos htEnd hn)

/-- Every time grid node `timeNode tEnd nSteps i` with `i ≤ nSteps` lies in `[0, tEnd]` when
`0 ≤ tEnd` (including the degenerate case `nSteps = 0`, where `i = 0` gives `0 ∈ [0, tEnd]`). -/
theorem timeNode_mem_Icc {tEnd : ℝ} (htEnd : 0 ≤ tEnd) {nSteps i : ℕ} (hi : i ≤ nSteps) :
    timeNode tEnd nSteps i ∈ Icc 0 tEnd := by
  rcases Nat.eq_zero_or_pos nSteps with rfl | hn
  · obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    simp [htEnd]
  · rw [timeNode_eq_trapezoidalNode]
    exact intervalIntegral.trapezoidalNode_mem_Icc htEnd hn.ne' hi

/-- Uniform spatial step $\Delta x_a = L_a / M_a$ partitioning a pipe of length `L` into `mSteps`
cells (totalized to `0` when `mSteps = 0`; positivity and endpoint lemmas guard `0 < mSteps`). -/
noncomputable def spaceStep (L : ℝ) (mSteps : ℕ) : ℝ := L / mSteps

/-- Definitional unfolding of `spaceStep`. -/
lemma spaceStep_def (L : ℝ) (mSteps : ℕ) : spaceStep L mSteps = L / mSteps := by rfl

@[simp, grind =]
theorem spaceStep_zero_right (L : ℝ) : spaceStep L 0 = 0 := by simp [spaceStep_def]

@[simp, grind =]
theorem spaceStep_zero_left (mSteps : ℕ) : spaceStep 0 mSteps = 0 := by simp [spaceStep_def]

@[simp, grind =]
theorem spaceStep_one (L : ℝ) : spaceStep L 1 = L := by simp [spaceStep_def]

/-- Nonnegativity of `spaceStep` when `0 ≤ L`. -/
theorem spaceStep_nonneg {L : ℝ} (hL : 0 ≤ L) (mSteps : ℕ) : 0 ≤ spaceStep L mSteps :=
  div_nonneg hL (Nat.cast_nonneg mSteps)

/-- Strict positivity of `spaceStep` when `0 < L` and `0 < mSteps`. -/
theorem spaceStep_pos {L : ℝ} (hL : 0 < L) {mSteps : ℕ} (hm : 0 < mSteps) :
    0 < spaceStep L mSteps :=
  div_pos hL (Nat.cast_pos.mpr hm)

/-- `spaceStep` is nonzero when `0 < L` and `0 < mSteps`. -/
theorem spaceStep_ne_zero {L : ℝ} (hL : 0 < L) {mSteps : ℕ} (hm : 0 < mSteps) :
    spaceStep L mSteps ≠ 0 :=
  (spaceStep_pos hL hm).ne'

/-- Strict positivity of `spaceStep P.length mSteps` for any `Pipe` when `0 < mSteps`. -/
theorem Pipe.spaceStep_pos (P : Pipe) {mSteps : ℕ} (hm : 0 < mSteps) :
    0 < spaceStep P.length mSteps :=
  Papers.arxiv_1910_06453.spaceStep_pos P.length_pos hm

/-- Equidistant spatial grid node $x_{a, k} = k L_a / M_a$ along $[0, L_a]$. -/
noncomputable def spaceNode (L : ℝ) (mSteps k : ℕ) : ℝ := (k : ℝ) * L / mSteps

/-- Definitional unfolding of `spaceNode`. -/
lemma spaceNode_def (L : ℝ) (mSteps k : ℕ) : spaceNode L mSteps k = (k : ℝ) * L / mSteps := by rfl

/-- Expressing `spaceNode` as `(k : ℝ) * spaceStep L mSteps`. -/
theorem spaceNode_eq_mul_spaceStep (L : ℝ) (mSteps k : ℕ) :
    spaceNode L mSteps k = (k : ℝ) * spaceStep L mSteps := by
  rw [spaceNode_def, spaceStep_def, mul_div_assoc]

@[simp, grind =]
theorem spaceNode_zero (L : ℝ) (mSteps : ℕ) : spaceNode L mSteps 0 = 0 := by simp [spaceNode_def]

/-- The outlet spatial grid node $x_{a, M_a}$ equals `L` when `0 < mSteps`. -/
theorem spaceNode_self (L : ℝ) {mSteps : ℕ} (hm : 0 < mSteps) :
    spaceNode L mSteps mSteps = L := by
  have hm' : (mSteps : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [spaceNode_def, mul_div_cancel_left₀ L hm']

/-- Consecutive spatial grid nodes differ by `spaceStep L mSteps` for all `mSteps : ℕ`. -/
theorem spaceNode_succ_sub_spaceNode (L : ℝ) (mSteps k : ℕ) :
    spaceNode L mSteps (k + 1) - spaceNode L mSteps k = spaceStep L mSteps := by
  rw [spaceNode_eq_mul_spaceStep, spaceNode_eq_mul_spaceStep, Nat.cast_add, Nat.cast_one]
  ring

/-- Monotonicity of `spaceNode` in the spatial index `k` when `0 ≤ L`. -/
theorem spaceNode_mono {L : ℝ} (hL : 0 ≤ L) (mSteps : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    spaceNode L mSteps j ≤ spaceNode L mSteps k := by
  rw [spaceNode_eq_mul_spaceStep, spaceNode_eq_mul_spaceStep]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) (spaceStep_nonneg hL mSteps)

/-- Strict monotonicity of `spaceNode` in the spatial index `k` when `0 < L` and `0 < mSteps`. -/
theorem spaceNode_strictMono {L : ℝ} (hL : 0 < L) {mSteps : ℕ} (hm : 0 < mSteps) :
    StrictMono (spaceNode L mSteps) := by
  intro j k hjk
  rw [spaceNode_eq_mul_spaceStep, spaceNode_eq_mul_spaceStep]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hjk) (spaceStep_pos hL hm)

/-- Every spatial grid node `spaceNode L mSteps k` with `k ≤ mSteps` lies in `[0, L]` when
`0 ≤ L`. -/
theorem spaceNode_mem_Icc {L : ℝ} (hL : 0 ≤ L) {mSteps k : ℕ} (hk : k ≤ mSteps) :
    spaceNode L mSteps k ∈ Icc 0 L := by
  rcases Nat.eq_zero_or_pos mSteps with rfl | hm
  · obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simp [hL]
  · refine ⟨?_, ?_⟩
    · simpa only [spaceNode_zero] using spaceNode_mono hL mSteps (Nat.zero_le k)
    · simpa only [spaceNode_self L hm] using spaceNode_mono hL mSteps hk

end Grids

/-! ### 2. Implicit Euler Momentum Discretization -/

section ImplEulerMomentum

/-- Single-step implicit Euler discretization of the constant-density 1D pipe momentum equation
over positive time step `0 < dt`, relating current velocity `velCurr` and next-step velocity
`velNext` to next-step endpoint pressures `pStartNext` and `pEndNext`. -/
def IsImplEulerMomentumStep (P : Pipe) (F : Fluid)
    (fric dt velCurr velNext pStartNext pEndNext : ℝ) : Prop :=
  0 < dt ∧ F.density * ((velNext - velCurr) / dt) + (pEndNext - pStartNext) / P.length +
    F.gravity * F.density * P.slope + pipeFrictionTerm fric P.diam F.density velNext = 0

/-- Definitional unfolding of `IsImplEulerMomentumStep`. -/
lemma isImplEulerMomentumStep_def (P : Pipe) (F : Fluid)
    (fric dt velCurr velNext pStartNext pEndNext : ℝ) :
    IsImplEulerMomentumStep P F fric dt velCurr velNext pStartNext pEndNext =
      (0 < dt ∧ F.density * ((velNext - velCurr) / dt) + (pEndNext - pStartNext) / P.length +
        F.gravity * F.density * P.slope + pipeFrictionTerm fric P.diam F.density velNext = 0) := by
  rfl

@[simp, grind =]
theorem isImplEulerMomentumStep_iff {P : Pipe} {F : Fluid}
    {fric dt velCurr velNext pStartNext pEndNext : ℝ} :
    IsImplEulerMomentumStep P F fric dt velCurr velNext pStartNext pEndNext ↔
      0 < dt ∧ F.density * ((velNext - velCurr) / dt) + (pEndNext - pStartNext) / P.length +
        F.gravity * F.density * P.slope + pipeFrictionTerm fric P.diam F.density velNext = 0 := by
  rfl

/-- Horizon-wide implicit Euler momentum discretization across $i \in \{0, \dots, N - 1\}$ on
`0 < tEnd` and `0 < nSteps` with uniform time step `timeStep tEnd nSteps`. -/
def IsImplEulerMomentumOn (P : Pipe) (F : Fluid) (fric tEnd : ℝ) (nSteps : ℕ)
    (vel pStart pEnd : ℕ → ℝ) : Prop :=
  0 < tEnd ∧ 0 < nSteps ∧
    ∀ i < nSteps, IsImplEulerMomentumStep P F fric (timeStep tEnd nSteps)
      (vel i) (vel (i + 1)) (pStart (i + 1)) (pEnd (i + 1))

/-- Definitional unfolding of `IsImplEulerMomentumOn`. -/
lemma isImplEulerMomentumOn_def (P : Pipe) (F : Fluid) (fric tEnd : ℝ) (nSteps : ℕ)
    (vel pStart pEnd : ℕ → ℝ) :
    IsImplEulerMomentumOn P F fric tEnd nSteps vel pStart pEnd =
      (0 < tEnd ∧ 0 < nSteps ∧
        ∀ i < nSteps, IsImplEulerMomentumStep P F fric (timeStep tEnd nSteps)
          (vel i) (vel (i + 1)) (pStart (i + 1)) (pEnd (i + 1))) := by rfl

@[simp, grind =]
theorem isImplEulerMomentumOn_iff {P : Pipe} {F : Fluid} {fric tEnd : ℝ} {nSteps : ℕ}
    {vel pStart pEnd : ℕ → ℝ} :
    IsImplEulerMomentumOn P F fric tEnd nSteps vel pStart pEnd ↔
      0 < tEnd ∧ 0 < nSteps ∧
        ∀ i < nSteps, IsImplEulerMomentumStep P F fric (timeStep tEnd nSteps)
          (vel i) (vel (i + 1)) (pStart (i + 1)) (pEnd (i + 1)) := by rfl

/-- Stationary reduction of the implicit Euler momentum step: for positive `0 < dt`, setting
`velNext = velCurr = v` recovers `IsStationaryMomentum P F fric v pStart pEnd`. -/
theorem isImplEulerMomentumStep_self_iff (P : Pipe) (F : Fluid) (fric : ℝ)
    {dt : ℝ} (hdt : 0 < dt) (v pStart pEnd : ℝ) :
    IsImplEulerMomentumStep P F fric dt v v pStart pEnd ↔
      IsStationaryMomentum P F fric v pStart pEnd := by
  rw [isImplEulerMomentumStep_iff, isStationaryMomentum_iff, sub_self, zero_div, mul_zero, zero_add]
  exact ⟨fun ⟨_, h⟩ ↦ by linarith, fun h ↦ ⟨hdt, by linarith⟩⟩

/-- Constant-in-time trajectories satisfy `IsImplEulerMomentumOn` when `0 < tEnd` and `0 < nSteps`
if and only if they satisfy `IsStationaryMomentum`. -/
theorem isImplEulerMomentumOn_const_iff (P : Pipe) (F : Fluid) (fric : ℝ)
    {tEnd : ℝ} (htEnd : 0 < tEnd) {nSteps : ℕ} (hn : 0 < nSteps) (v pStart pEnd : ℝ) :
    IsImplEulerMomentumOn P F fric tEnd nSteps (fun _ ↦ v) (fun _ ↦ pStart) (fun _ ↦ pEnd) ↔
      IsStationaryMomentum P F fric v pStart pEnd := by
  have hdt : 0 < timeStep tEnd nSteps := timeStep_pos htEnd hn
  exact ⟨fun ⟨_, _, h⟩ ↦ (isImplEulerMomentumStep_self_iff P F fric hdt v pStart pEnd).mp (h 0 hn),
    fun h ↦ ⟨htEnd, hn, fun _ _ ↦
      (isImplEulerMomentumStep_self_iff P F fric hdt v pStart pEnd).mpr h⟩⟩

/-- Monotonicity of `pipeFrictionTerm` in velocity when `0 ≤ fric`, `0 < diam`, and `0 ≤ rho`. -/
private lemma monotone_pipeFrictionTerm {fric diam rho : ℝ}
    (hfric : 0 ≤ fric) (hdiam : 0 < diam) (hrho : 0 ≤ rho) :
    Monotone (pipeFrictionTerm fric diam rho) := by
  intro u v huv
  rcases hfric.eq_or_lt with rfl | hfric_pos
  · simp
  · rcases hrho.eq_or_lt with rfl | hrho_pos
    · simp [pipeFrictionTerm_def]
    · rcases huv.eq_or_lt with rfl | huv_lt
      · exact le_rfl
      · exact (strictMono_pipeFrictionTerm hfric_pos hdiam hrho_pos huv_lt).le

/-- Continuity of `pipeFrictionTerm fric diam rho` as a function of velocity. -/
private lemma continuous_pipeFrictionTerm (fric diam rho : ℝ) :
    Continuous (pipeFrictionTerm fric diam rho) := by
  have h : pipeFrictionTerm fric diam rho =
      fun v ↦ fric * ((|v| * v) * rho) / (2 * diam) := by
    funext v; rw [pipeFrictionTerm_def]
  rw [h]
  exact ((continuous_const.mul ((continuous_abs.mul continuous_id).mul continuous_const)).div_const
    (2 * diam))

/-- **Unconditional existence and uniqueness of the implicit Euler momentum update**: for every
`Pipe`, `Fluid`, nonnegative friction factor `0 ≤ fric`, positive time step `0 < dt`,
previous velocity `velCurr`, and next-step pressures `pStartNext`, `pEndNext`, there exists a
unique `velNext : ℝ` satisfying `IsImplEulerMomentumStep`. -/
theorem existsUnique_implEulerMomentumStep (P : Pipe) (F : Fluid)
    {fric dt : ℝ} (hfric : 0 ≤ fric) (hdt : 0 < dt) (velCurr pStartNext pEndNext : ℝ) :
    ∃! velNext : ℝ,
      IsImplEulerMomentumStep P F fric dt velCurr velNext pStartNext pEndNext := by
  let rhs : ℝ := -((pEndNext - pStartNext) / P.length + F.gravity * F.density * P.slope)
  let g : ℝ → ℝ := fun v ↦
    F.density * ((v - velCurr) / dt) + pipeFrictionTerm fric P.diam F.density v
  have hiff : ∀ v,
      IsImplEulerMomentumStep P F fric dt velCurr v pStartNext pEndNext ↔ g v = rhs := by
    intro v
    rw [isImplEulerMomentumStep_iff]
    dsimp only [g, rhs]
    exact ⟨fun ⟨_, h⟩ ↦ by linarith, fun h ↦ ⟨hdt, by linarith⟩⟩
  have hg_strict : StrictMono g := by
    intro u v huv
    have hlin : F.density * ((u - velCurr) / dt) < F.density * ((v - velCurr) / dt) :=
      mul_lt_mul_of_pos_left ((div_lt_div_iff_of_pos_right hdt).mpr (by linarith)) F.density_pos
    have hfr : pipeFrictionTerm fric P.diam F.density u ≤
        pipeFrictionTerm fric P.diam F.density v :=
      monotone_pipeFrictionTerm hfric P.diam_pos F.density_pos.le huv.le
    dsimp only [g]
    linarith
  have hg_cont : Continuous g :=
    (continuous_const.mul ((continuous_id.sub continuous_const).div_const dt)).add
      (continuous_pipeFrictionTerm fric P.diam F.density)
  let rad : ℝ := |velCurr| + dt / F.density * |rhs - F.density * (-velCurr / dt)|
  have hrad_nonneg : 0 ≤ rad := by
    dsimp only [rad]
    have hrho : 0 < F.density := F.density_pos
    positivity
  let a : ℝ := -rad
  let b : ℝ := rad
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have ha_nonpos : a ≤ 0 := by dsimp only [a]; linarith
  have hb_nonneg : 0 ≤ b := hrad_nonneg
  have hrho_ne : F.density ≠ 0 := F.density_ne_zero
  have hdt_ne : dt ≠ 0 := hdt.ne'
  have ha_le : g a ≤ rhs := by
    have hfr_le : pipeFrictionTerm fric P.diam F.density a ≤ 0 :=
      pipeFrictionTerm_nonpos hfric P.diam_pos.le F.density_pos.le ha_nonpos
    have hlin_eq : F.density * ((a - velCurr) / dt) =
        F.density * (-velCurr / dt) -
          (|velCurr| * F.density / dt + |rhs - F.density * (-velCurr / dt)|) := by
      dsimp only [a, rad]
      field_simp
      ring
    have habs : rhs - F.density * (-velCurr / dt) ≥ -|rhs - F.density * (-velCurr / dt)| :=
      neg_abs_le _
    have hv_nn : 0 ≤ |velCurr| * F.density / dt :=
      div_nonneg (mul_nonneg (abs_nonneg velCurr) F.density_pos.le) hdt.le
    dsimp only [g]
    linarith
  have hb_ge : rhs ≤ g b := by
    have hfr_nn : 0 ≤ pipeFrictionTerm fric P.diam F.density b :=
      pipeFrictionTerm_nonneg hfric P.diam_pos.le F.density_pos.le hb_nonneg
    have hlin_eq : F.density * ((b - velCurr) / dt) =
        F.density * (-velCurr / dt) +
          (|velCurr| * F.density / dt + |rhs - F.density * (-velCurr / dt)|) := by
      dsimp only [b, rad]
      field_simp
      ring
    have habs : rhs - F.density * (-velCurr / dt) ≤ |rhs - F.density * (-velCurr / dt)| :=
      le_abs_self _
    have hv_nn : 0 ≤ |velCurr| * F.density / dt :=
      div_nonneg (mul_nonneg (abs_nonneg velCurr) F.density_pos.le) hdt.le
    dsimp only [g]
    linarith
  obtain ⟨v, _, hv⟩ := intermediate_value_Icc hab hg_cont.continuousOn ⟨ha_le, hb_ge⟩
  refine ⟨v, (hiff v).mpr hv, fun w hw ↦ hg_strict.injective (((hiff w).mp hw).trans hv.symm)⟩

end ImplEulerMomentum

/-! ### 3. Spatial Semi-Discretization and Implicit Euler Space-Time Thermal Scheme -/

section ImplEulerThermal

/-- Method-of-lines spatial implicit Euler semi-discretization of the constant-density 1D thermal
energy equation on `1 ≤ mSteps` at spatial cell `k + 1` ($k < M_a$) and time `t`, bundled with
temporal differentiability of `tempSemi (k + 1)` at `t`. -/
def IsSemiDiscrThermalAt (P : Pipe) (F : Fluid) (mSteps : ℕ)
    (vel : ℝ → ℝ) (tempSemi : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) : Prop :=
  1 ≤ mSteps ∧ DifferentiableAt ℝ (tempSemi (k + 1)) t ∧
    deriv (tempSemi (k + 1)) t +
      vel t * ((tempSemi (k + 1) t - tempSemi k t) / spaceStep P.length mSteps) +
      pipeThermalLossRate P F F.density * (tempSemi (k + 1) t - F.soilTemp) = 0

/-- Definitional unfolding of `IsSemiDiscrThermalAt`. -/
lemma isSemiDiscrThermalAt_def (P : Pipe) (F : Fluid) (mSteps : ℕ)
    (vel : ℝ → ℝ) (tempSemi : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) :
    IsSemiDiscrThermalAt P F mSteps vel tempSemi k t =
      (1 ≤ mSteps ∧ DifferentiableAt ℝ (tempSemi (k + 1)) t ∧
        deriv (tempSemi (k + 1)) t +
          vel t * ((tempSemi (k + 1) t - tempSemi k t) / spaceStep P.length mSteps) +
          pipeThermalLossRate P F F.density * (tempSemi (k + 1) t - F.soilTemp) = 0) := by rfl

@[simp, grind =]
theorem isSemiDiscrThermalAt_iff {P : Pipe} {F : Fluid} {mSteps : ℕ}
    {vel : ℝ → ℝ} {tempSemi : ℕ → ℝ → ℝ} {k : ℕ} {t : ℝ} :
    IsSemiDiscrThermalAt P F mSteps vel tempSemi k t ↔
      1 ≤ mSteps ∧ DifferentiableAt ℝ (tempSemi (k + 1)) t ∧
        deriv (tempSemi (k + 1)) t +
          vel t * ((tempSemi (k + 1) t - tempSemi k t) / spaceStep P.length mSteps) +
          pipeThermalLossRate P F F.density * (tempSemi (k + 1) t - F.soilTemp) = 0 := by rfl

/-- Ambient soil-temperature equilibrium solves `IsSemiDiscrThermalAt` when `1 ≤ mSteps`. -/
theorem isSemiDiscrThermalAt_soilTemp (P : Pipe) (F : Fluid) {mSteps : ℕ} (hm : 1 ≤ mSteps)
    (vel : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    IsSemiDiscrThermalAt P F mSteps vel (fun _ _ ↦ F.soilTemp) k t := by
  refine ⟨hm, differentiableAt_const F.soilTemp, ?_⟩
  rw [deriv_const]
  ring

/-- Single-cell fully implicit Euler space-time thermal balance over positive steps `0 < dt` and
`0 < dx`, relating `tempCurr` ($T_a(x_{a, k+1}, t_{i+1})$) to `tempPrevTime` and `tempPrevSpace`
at velocity `velNext`. -/
def IsImplEulerThermalStep (P : Pipe) (F : Fluid)
    (dt dx velNext tempPrevTime tempPrevSpace tempCurr : ℝ) : Prop :=
  0 < dt ∧ 0 < dx ∧
    (tempCurr - tempPrevTime) / dt + velNext * ((tempCurr - tempPrevSpace) / dx) +
      pipeThermalLossRate P F F.density * (tempCurr - F.soilTemp) = 0

/-- Definitional unfolding of `IsImplEulerThermalStep`. -/
lemma isImplEulerThermalStep_def (P : Pipe) (F : Fluid)
    (dt dx velNext tempPrevTime tempPrevSpace tempCurr : ℝ) :
    IsImplEulerThermalStep P F dt dx velNext tempPrevTime tempPrevSpace tempCurr =
      (0 < dt ∧ 0 < dx ∧
        (tempCurr - tempPrevTime) / dt + velNext * ((tempCurr - tempPrevSpace) / dx) +
          pipeThermalLossRate P F F.density * (tempCurr - F.soilTemp) = 0) := by rfl

@[simp, grind =]
theorem isImplEulerThermalStep_iff {P : Pipe} {F : Fluid}
    {dt dx velNext tempPrevTime tempPrevSpace tempCurr : ℝ} :
    IsImplEulerThermalStep P F dt dx velNext tempPrevTime tempPrevSpace tempCurr ↔
      0 < dt ∧ 0 < dx ∧
        (tempCurr - tempPrevTime) / dt + velNext * ((tempCurr - tempPrevSpace) / dx) +
          pipeThermalLossRate P F F.density * (tempCurr - F.soilTemp) = 0 := by rfl

/-- Space-time grid implicit Euler thermal scheme across $i \in \{0, \dots, N - 1\}$ and
$k \in \{0, \dots, M_a - 1\}$ with `0 < tEnd`, `0 < nSteps`, and `1 ≤ mSteps`. -/
def IsImplEulerThermalOn (P : Pipe) (F : Fluid) (tEnd : ℝ) (nSteps mSteps : ℕ)
    (vel : ℕ → ℝ) (temp : ℕ → ℕ → ℝ) : Prop :=
  0 < tEnd ∧ 0 < nSteps ∧ 1 ≤ mSteps ∧
    ∀ i < nSteps, ∀ k < mSteps,
      IsImplEulerThermalStep P F (timeStep tEnd nSteps) (spaceStep P.length mSteps)
        (vel (i + 1)) (temp (k + 1) i) (temp k (i + 1)) (temp (k + 1) (i + 1))

/-- Definitional unfolding of `IsImplEulerThermalOn`. -/
lemma isImplEulerThermalOn_def (P : Pipe) (F : Fluid) (tEnd : ℝ) (nSteps mSteps : ℕ)
    (vel : ℕ → ℝ) (temp : ℕ → ℕ → ℝ) :
    IsImplEulerThermalOn P F tEnd nSteps mSteps vel temp =
      (0 < tEnd ∧ 0 < nSteps ∧ 1 ≤ mSteps ∧
        ∀ i < nSteps, ∀ k < mSteps,
          IsImplEulerThermalStep P F (timeStep tEnd nSteps) (spaceStep P.length mSteps)
            (vel (i + 1)) (temp (k + 1) i) (temp k (i + 1)) (temp (k + 1) (i + 1))) := by rfl

@[simp, grind =]
theorem isImplEulerThermalOn_iff {P : Pipe} {F : Fluid} {tEnd : ℝ} {nSteps mSteps : ℕ}
    {vel : ℕ → ℝ} {temp : ℕ → ℕ → ℝ} :
    IsImplEulerThermalOn P F tEnd nSteps mSteps vel temp ↔
      0 < tEnd ∧ 0 < nSteps ∧ 1 ≤ mSteps ∧
        ∀ i < nSteps, ∀ k < mSteps,
          IsImplEulerThermalStep P F (timeStep tEnd nSteps) (spaceStep P.length mSteps)
            (vel (i + 1)) (temp (k + 1) i) (temp k (i + 1)) (temp (k + 1) (i + 1)) := by rfl

/-- Ambient soil-temperature equilibrium satisfies `IsImplEulerThermalStep` when `0 < dt` and
`0 < dx`. -/
theorem isImplEulerThermalStep_soilTemp (P : Pipe) (F : Fluid) {dt dx : ℝ}
    (hdt : 0 < dt) (hdx : 0 < dx) (velNext : ℝ) :
    IsImplEulerThermalStep P F dt dx velNext F.soilTemp F.soilTemp F.soilTemp := by
  rw [isImplEulerThermalStep_iff]
  refine ⟨hdt, hdx, ?_⟩
  simp

/-- Ambient soil-temperature equilibrium satisfies `IsImplEulerThermalOn` whenever `0 < tEnd`,
`0 < nSteps`, and `1 ≤ mSteps`. -/
theorem isImplEulerThermalOn_soilTemp (P : Pipe) (F : Fluid) {tEnd : ℝ} (htEnd : 0 < tEnd)
    {nSteps mSteps : ℕ} (hn : 0 < nSteps) (hm : 1 ≤ mSteps) (vel : ℕ → ℝ) :
    IsImplEulerThermalOn P F tEnd nSteps mSteps vel (fun _ _ ↦ F.soilTemp) :=
  ⟨htEnd, hn, hm, fun _ _ _ _ ↦
    isImplEulerThermalStep_soilTemp P F (timeStep_pos htEnd hn) (P.spaceStep_pos hm) _⟩

/-- Closed-form convex-combination update for the implicit Euler thermal step:
`((tempPrevTime / dt) + (velNext / dx) * tempPrevSpace + rate * F.soilTemp) /
  ((1 / dt) + (velNext / dx) + rate)` where `rate = pipeThermalLossRate P F F.density`. -/
noncomputable def implEulerThermalUpdate (P : Pipe) (F : Fluid)
    (dt dx velNext tempPrevTime tempPrevSpace : ℝ) : ℝ :=
  (tempPrevTime / dt + (velNext / dx) * tempPrevSpace +
      pipeThermalLossRate P F F.density * F.soilTemp) /
    (1 / dt + velNext / dx + pipeThermalLossRate P F F.density)

/-- Definitional unfolding of `implEulerThermalUpdate`. -/
lemma implEulerThermalUpdate_def (P : Pipe) (F : Fluid)
    (dt dx velNext tempPrevTime tempPrevSpace : ℝ) :
    implEulerThermalUpdate P F dt dx velNext tempPrevTime tempPrevSpace =
      (tempPrevTime / dt + (velNext / dx) * tempPrevSpace +
          pipeThermalLossRate P F F.density * F.soilTemp) /
        (1 / dt + velNext / dx + pipeThermalLossRate P F F.density) := by rfl

private lemma implEulerThermal_denom_pos (P : Pipe) (F : Fluid)
    {dt dx velNext : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (hvel : 0 ≤ velNext) :
    0 < 1 / dt + velNext / dx + pipeThermalLossRate P F F.density := by
  have h1 : 0 < 1 / dt := one_div_pos.mpr hdt
  have h2 : 0 ≤ velNext / dx := div_nonneg hvel hdx.le
  have h3 : 0 ≤ pipeThermalLossRate P F F.density := pipeThermalLossRate_constDensity_nonneg P F
  linarith

/-- Exact algebraic characterization of `IsImplEulerThermalStep` via `implEulerThermalUpdate`
when `0 < dt`, `0 < dx`, and `0 ≤ velNext`. -/
theorem isImplEulerThermalStep_iff_eq_update (P : Pipe) (F : Fluid)
    {dt dx velNext : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (hvel : 0 ≤ velNext)
    (tempPrevTime tempPrevSpace tempCurr : ℝ) :
    IsImplEulerThermalStep P F dt dx velNext tempPrevTime tempPrevSpace tempCurr ↔
      tempCurr = implEulerThermalUpdate P F dt dx velNext tempPrevTime tempPrevSpace := by
  set rate : ℝ := pipeThermalLossRate P F F.density
  set denom : ℝ := 1 / dt + velNext / dx + rate
  have hdenom_pos : 0 < denom := implEulerThermal_denom_pos P F hdt hdx hvel
  have hdenom_ne : denom ≠ 0 := hdenom_pos.ne'
  have hlin : (tempCurr - tempPrevTime) / dt + velNext * ((tempCurr - tempPrevSpace) / dx) +
      rate * (tempCurr - F.soilTemp) =
        denom * tempCurr -
          (tempPrevTime / dt + (velNext / dx) * tempPrevSpace + rate * F.soilTemp) := by
    dsimp only [denom]
    ring
  rw [isImplEulerThermalStep_iff, implEulerThermalUpdate_def]
  change (0 < dt ∧ 0 < dx ∧
      (tempCurr - tempPrevTime) / dt + velNext * ((tempCurr - tempPrevSpace) / dx) +
        rate * (tempCurr - F.soilTemp) = 0) ↔
    tempCurr = (tempPrevTime / dt + (velNext / dx) * tempPrevSpace + rate * F.soilTemp) / denom
  rw [hlin, sub_eq_zero, eq_div_iff hdenom_ne, mul_comm]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hdt, hdx, h⟩⟩

/-- `implEulerThermalUpdate` satisfies `IsImplEulerThermalStep` whenever `0 < dt`, `0 < dx`, and
`0 ≤ velNext`. -/
theorem isImplEulerThermalStep_update (P : Pipe) (F : Fluid)
    {dt dx velNext : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (hvel : 0 ≤ velNext)
    (tempPrevTime tempPrevSpace : ℝ) :
    IsImplEulerThermalStep P F dt dx velNext tempPrevTime tempPrevSpace
      (implEulerThermalUpdate P F dt dx velNext tempPrevTime tempPrevSpace) :=
  (isImplEulerThermalStep_iff_eq_update P F hdt hdx hvel tempPrevTime tempPrevSpace _).mpr rfl

/-- **Unique cell solvability of the implicit Euler thermal scheme**: for `0 < dt`, `0 < dx`, and
nonnegative flow velocity `0 ≤ velNext`, there exists a unique `tempCurr : ℝ` satisfying
`IsImplEulerThermalStep`, given explicitly by `implEulerThermalUpdate`. -/
theorem existsUnique_implEulerThermalStep (P : Pipe) (F : Fluid)
    {dt dx velNext : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) (hvel : 0 ≤ velNext)
    (tempPrevTime tempPrevSpace : ℝ) :
    ∃! tempCurr : ℝ,
      IsImplEulerThermalStep P F dt dx velNext tempPrevTime tempPrevSpace tempCurr :=
  ⟨implEulerThermalUpdate P F dt dx velNext tempPrevTime tempPrevSpace,
    isImplEulerThermalStep_update P F hdt hdx hvel tempPrevTime tempPrevSpace,
    fun _ h ↦ (isImplEulerThermalStep_iff_eq_update P F hdt hdx hvel
      tempPrevTime tempPrevSpace _).mp h⟩

/-- **Discrete maximum and minimum principle (single cell)** for the implicit Euler upwind thermal
step: if `0 < dt`, `0 < dx`, `0 ≤ velNext`, and `F.soilTemp`, `tempPrevTime`, and `tempPrevSpace`
all lie in `[tLo, tHi]`, then `tempCurr` also lies in `[tLo, tHi]`. -/
theorem implEulerThermal_mem_Icc (P : Pipe) (F : Fluid)
    {dt dx velNext tempPrevTime tempPrevSpace tempCurr tLo tHi : ℝ}
    (hdt : 0 < dt) (hdx : 0 < dx) (hvel : 0 ≤ velNext)
    (hstep : IsImplEulerThermalStep P F dt dx velNext tempPrevTime tempPrevSpace tempCurr)
    (hsoil : F.soilTemp ∈ Icc tLo tHi)
    (hprevT : tempPrevTime ∈ Icc tLo tHi)
    (hprevX : tempPrevSpace ∈ Icc tLo tHi) :
    tempCurr ∈ Icc tLo tHi := by
  rw [(isImplEulerThermalStep_iff_eq_update P F hdt hdx hvel tempPrevTime tempPrevSpace
    tempCurr).mp hstep, implEulerThermalUpdate_def]
  set w1 : ℝ := 1 / dt
  set w2 : ℝ := velNext / dx
  set w3 : ℝ := pipeThermalLossRate P F F.density
  have hw1 : 0 < w1 := one_div_pos.mpr hdt
  have hw2 : 0 ≤ w2 := div_nonneg hvel hdx.le
  have hw3 : 0 ≤ w3 := pipeThermalLossRate_constDensity_nonneg P F
  have hden : 0 < w1 + w2 + w3 := by linarith
  have hnum_eq : tempPrevTime / dt + (velNext / dx) * tempPrevSpace + w3 * F.soilTemp =
      w1 * tempPrevTime + w2 * tempPrevSpace + w3 * F.soilTemp := by
    dsimp only [w1, w2]
    ring
  rw [hnum_eq]
  refine ⟨(le_div_iff₀ hden).mpr ?_, (div_le_iff₀ hden).mpr ?_⟩
  · nlinarith [hprevT.1, hprevX.1, hsoil.1]
  · nlinarith [hprevT.2, hprevX.2, hsoil.2]

/-- **Grid-wide discrete maximum and minimum principle** for `IsImplEulerThermalOn`: under
nonnegative pipe velocities `0 ≤ vel (i + 1)` across `i < nSteps` (`0 < tEnd`, `0 < nSteps`,
`0 < mSteps`), if initial temperatures `temp k 0`, pipe inlet temperatures `temp 0 (i + 1)`, and
`F.soilTemp` all lie in `[tLo, tHi]`, then `temp k i ∈ [tLo, tHi]` for every `k ≤ mSteps` and
`i ≤ nSteps`. -/
theorem implEulerThermalOn_mem_Icc (P : Pipe) (F : Fluid)
    {tEnd tLo tHi : ℝ} {nSteps mSteps : ℕ} {vel : ℕ → ℝ} {temp : ℕ → ℕ → ℝ}
    (htEnd : 0 < tEnd) (hn : 0 < nSteps) (hm : 0 < mSteps)
    (hvel : ∀ i < nSteps, 0 ≤ vel (i + 1))
    (hscheme : IsImplEulerThermalOn P F tEnd nSteps mSteps vel temp)
    (hsoil : F.soilTemp ∈ Icc tLo tHi)
    (hinit : ∀ k ≤ mSteps, temp k 0 ∈ Icc tLo tHi)
    (hinlet : ∀ i < nSteps, temp 0 (i + 1) ∈ Icc tLo tHi) :
    ∀ k ≤ mSteps, ∀ i ≤ nSteps, temp k i ∈ Icc tLo tHi := by
  have hdt : 0 < timeStep tEnd nSteps := timeStep_pos htEnd hn
  have hdx : 0 < spaceStep P.length mSteps := P.spaceStep_pos hm
  have hgrid : ∀ i ≤ nSteps, ∀ k ≤ mSteps, temp k i ∈ Icc tLo tHi := by
    intro i hi
    induction i with
    | zero => exact fun k hk ↦ hinit k hk
    | succ i ih =>
      have hi_lt : i < nSteps := Nat.lt_of_succ_le hi
      intro k hk
      induction k with
      | zero => exact hinlet i hi_lt
      | succ k ihk =>
        have hk_lt : k < mSteps := Nat.lt_of_succ_le hk
        exact implEulerThermal_mem_Icc P F hdt hdx (hvel i hi_lt)
          (hscheme.2.2.2 i hi_lt k hk_lt) hsoil (ih hi_lt.le (k + 1) hk) (ihk hk_lt.le)
  exact fun k hk i hi ↦ hgrid i hi k hk

end ImplEulerThermal

/-! ### 4. Discretized Depot Ramp Bounds and Time-Grid Nodal Mass Balance -/

section RampAndMassBalance

/-- Discrete finite-difference ramp-rate bound $|f_{i+1} - f_i| / \Delta t \le \xi$ across all
subintervals $i \in \{0, \dots, N - 1\}$ on a positive horizon `0 < tEnd` with `0 < nSteps`. -/
def HasDiscrRampBound (tEnd : ℝ) (nSteps : ℕ) (xi : ℝ) (f : ℕ → ℝ) : Prop :=
  0 < tEnd ∧ 0 < nSteps ∧ ∀ i < nSteps, |f (i + 1) - f i| / timeStep tEnd nSteps ≤ xi

/-- Definitional unfolding of `HasDiscrRampBound`. -/
lemma hasDiscrRampBound_def (tEnd : ℝ) (nSteps : ℕ) (xi : ℝ) (f : ℕ → ℝ) :
    HasDiscrRampBound tEnd nSteps xi f =
      (0 < tEnd ∧ 0 < nSteps ∧ ∀ i < nSteps, |f (i + 1) - f i| / timeStep tEnd nSteps ≤ xi) := by
  rfl

@[simp, grind =]
theorem hasDiscrRampBound_iff {tEnd : ℝ} {nSteps : ℕ} {xi : ℝ} {f : ℕ → ℝ} :
    HasDiscrRampBound tEnd nSteps xi f ↔
      0 < tEnd ∧ 0 < nSteps ∧ ∀ i < nSteps, |f (i + 1) - f i| / timeStep tEnd nSteps ≤ xi := by
  rfl

/-- Constant grid sequences satisfy `HasDiscrRampBound` whenever `0 < tEnd`, `0 < nSteps`, and
`0 ≤ xi`. -/
theorem hasDiscrRampBound_const {tEnd : ℝ} (htEnd : 0 < tEnd) {nSteps : ℕ} (hn : 0 < nSteps)
    {xi : ℝ} (hxi : 0 ≤ xi) (c : ℝ) :
    HasDiscrRampBound tEnd nSteps xi (fun _ ↦ c) := by
  refine ⟨htEnd, hn, fun _ _ ↦ ?_⟩
  simp [hxi]

/-- Discretized depot differential ramp constraints bounding both waste-incineration thermal power
`powerWaste` (by `xiP`) and depot outflow temperature `tDepotOut` (by `xiT`). -/
def HasDiscrDepotRampBounds (tEnd : ℝ) (nSteps : ℕ) (xiP xiT : ℝ)
    (powerWaste tDepotOut : ℕ → ℝ) : Prop :=
  HasDiscrRampBound tEnd nSteps xiP powerWaste ∧
    HasDiscrRampBound tEnd nSteps xiT tDepotOut

/-- Definitional unfolding of `HasDiscrDepotRampBounds`. -/
lemma hasDiscrDepotRampBounds_def (tEnd : ℝ) (nSteps : ℕ) (xiP xiT : ℝ)
    (powerWaste tDepotOut : ℕ → ℝ) :
    HasDiscrDepotRampBounds tEnd nSteps xiP xiT powerWaste tDepotOut =
      (HasDiscrRampBound tEnd nSteps xiP powerWaste ∧
        HasDiscrRampBound tEnd nSteps xiT tDepotOut) := by rfl

@[simp, grind =]
theorem hasDiscrDepotRampBounds_iff {tEnd : ℝ} {nSteps : ℕ} {xiP xiT : ℝ}
    {powerWaste tDepotOut : ℕ → ℝ} :
    HasDiscrDepotRampBounds tEnd nSteps xiP xiT powerWaste tDepotOut ↔
      HasDiscrRampBound tEnd nSteps xiP powerWaste ∧
        HasDiscrRampBound tEnd nSteps xiT tDepotOut := by rfl

/-- **Consistency of `HasDiscrRampBound` via the Mean Value Theorem**: if `0 < tEnd`,
`0 < nSteps`, and `g : ℝ → ℝ` is differentiable with `|deriv g t| ≤ xi` on `[0, tEnd]`, then its
grid sampling `i ↦ g (timeNode tEnd nSteps i)` satisfies `HasDiscrRampBound tEnd nSteps xi`. -/
theorem hasDiscrRampBound_timeNode_of_abs_deriv_le {tEnd xi : ℝ} {nSteps : ℕ} {g : ℝ → ℝ}
    (htEnd : 0 < tEnd) (hn : 0 < nSteps)
    (hg : ∀ t ∈ Icc 0 tEnd, DifferentiableAt ℝ g t ∧ |deriv g t| ≤ xi) :
    HasDiscrRampBound tEnd nSteps xi (fun i ↦ g (timeNode tEnd nSteps i)) := by
  refine ⟨htEnd, hn, fun i hi ↦ ?_⟩
  set a := timeNode tEnd nSteps i
  set b := timeNode tEnd nSteps (i + 1)
  have hab : a < b := timeNode_strictMono htEnd hn (Nat.lt_succ_self i)
  have hsub : Icc a b ⊆ Icc 0 tEnd :=
    Icc_subset_Icc (timeNode_mem_Icc htEnd.le hi.le).1 (timeNode_mem_Icc htEnd.le hi).2
  have hcont : ContinuousOn g (Icc a b) :=
    fun t ht ↦ (hg t (hsub ht)).1.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Ioo a b) :=
    fun t ht ↦ (hg t (hsub (Ioo_subset_Icc_self ht))).1.differentiableWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope g hab hcont hdiff
  have hb_sub_a : b - a = timeStep tEnd nSteps := timeNode_succ_sub_timeNode tEnd nSteps i
  have hdt_pos : 0 < timeStep tEnd nSteps := timeStep_pos htEnd hn
  have hquot : |g b - g a| / timeStep tEnd nSteps = |deriv g c| := by
    rw [hc_eq, hb_sub_a, abs_div, abs_of_pos hdt_pos]
  rw [hquot]
  exact (hg c (hsub (Ioo_subset_Icc_self hc_mem))).2

/-- Discretized nodal mass conservation across all network nodes $u \in \mathcal{V}$ and all
discrete time points $i \in \{0, \dots, N\}$. -/
def Network.IsDiscrMassBalanced {V : Type*} (N : Network V) (nSteps : ℕ)
    (q : (V × V) → ℕ → ℝ) : Prop :=
  ∀ i ≤ nSteps, N.IsMassBalanced (fun a ↦ q a i)

/-- Definitional unfolding of `Network.IsDiscrMassBalanced`. -/
lemma Network.isDiscrMassBalanced_def {V : Type*} (N : Network V) (nSteps : ℕ)
    (q : (V × V) → ℕ → ℝ) :
    N.IsDiscrMassBalanced nSteps q = ∀ i ≤ nSteps, N.IsMassBalanced (fun a ↦ q a i) := by rfl

@[simp, grind =]
theorem Network.isDiscrMassBalanced_iff {V : Type*} {N : Network V} {nSteps : ℕ}
    {q : (V × V) → ℕ → ℝ} :
    N.IsDiscrMassBalanced nSteps q ↔ ∀ i ≤ nSteps, N.IsMassBalanced (fun a ↦ q a i) := by rfl

/-- Explicit nodal-sum expansion of `Network.IsDiscrMassBalanced`. -/
theorem Network.isDiscrMassBalanced_iff_forall_nodes {V : Type*} (N : Network V) (nSteps : ℕ)
    (q : (V × V) → ℕ → ℝ) :
    N.IsDiscrMassBalanced nSteps q ↔
      ∀ i ≤ nSteps, ∀ u ∈ N.nodes, ∑ a ∈ N.inEdges u, q a i = ∑ a ∈ N.outEdges u, q a i := by
  simp only [Network.isDiscrMassBalanced_iff, Network.isMassBalanced_iff,
    Network.isMassBalancedAt_iff]

/-- Sampling a continuous-time mass-balanced flow field `q : (V × V) → ℝ → ℝ` on `[0, tEnd]` at
`timeNode tEnd nSteps i` yields `Network.IsDiscrMassBalanced`. -/
theorem Network.isDiscrMassBalanced_timeNode_of_isMassBalanced {V : Type*} (N : Network V)
    {tEnd : ℝ} (htEnd : 0 ≤ tEnd) (nSteps : ℕ) {q : (V × V) → ℝ → ℝ}
    (hq : ∀ t ∈ Icc 0 tEnd, N.IsMassBalanced (fun a ↦ q a t)) :
    N.IsDiscrMassBalanced nSteps (fun a i ↦ q a (timeNode tEnd nSteps i)) :=
  fun _ hi ↦ hq _ (timeNode_mem_Icc htEnd hi)

end RampAndMassBalance

/-! ### 5. Central-Difference Spatial Discretization Scheme -/

section CentralDiff

/-- Interior central-difference thermal step over positive `0 < dt` and `0 < dx` at spatial
node $k \in \{1, \dots, M_a - 1\}$ and time step $i \to i + 1$, approximating $\partial_x T_a$ by
the symmetric quotient `(tempNextSpace - tempPrevSpace) / (2 * dx)`. -/
def IsCentralDiffThermalInteriorStep (P : Pipe) (F : Fluid)
    (dt dx velNext tempPrevTime tempPrevSpace tempCurr tempNextSpace : ℝ) : Prop :=
  0 < dt ∧ 0 < dx ∧
    (tempCurr - tempPrevTime) / dt + velNext * ((tempNextSpace - tempPrevSpace) / (2 * dx)) +
      pipeThermalLossRate P F F.density * (tempCurr - F.soilTemp) = 0

/-- Definitional unfolding of `IsCentralDiffThermalInteriorStep`. -/
lemma isCentralDiffThermalInteriorStep_def (P : Pipe) (F : Fluid)
    (dt dx velNext tempPrevTime tempPrevSpace tempCurr tempNextSpace : ℝ) :
    IsCentralDiffThermalInteriorStep P F dt dx velNext
        tempPrevTime tempPrevSpace tempCurr tempNextSpace =
      (0 < dt ∧ 0 < dx ∧
        (tempCurr - tempPrevTime) / dt + velNext * ((tempNextSpace - tempPrevSpace) / (2 * dx)) +
          pipeThermalLossRate P F F.density * (tempCurr - F.soilTemp) = 0) := by rfl

@[simp, grind =]
theorem isCentralDiffThermalInteriorStep_iff {P : Pipe} {F : Fluid}
    {dt dx velNext tempPrevTime tempPrevSpace tempCurr tempNextSpace : ℝ} :
    IsCentralDiffThermalInteriorStep P F dt dx velNext
        tempPrevTime tempPrevSpace tempCurr tempNextSpace ↔
      0 < dt ∧ 0 < dx ∧
        (tempCurr - tempPrevTime) / dt + velNext * ((tempNextSpace - tempPrevSpace) / (2 * dx)) +
          pipeThermalLossRate P F F.density * (tempCurr - F.soilTemp) = 0 := by rfl

/-- End-of-pipe ($k = M_a$) backward-difference closure equation over positive `0 < dt` and
`0 < dx` supplementing the central-difference interior stencil. -/
def IsCentralDiffThermalLastStep (P : Pipe) (F : Fluid)
    (dt dx velNext tempLastPrevTime tempPenultNextTime tempLastNextTime : ℝ) : Prop :=
  0 < dt ∧ 0 < dx ∧
    (tempLastNextTime - tempLastPrevTime) / dt +
      velNext * ((tempLastNextTime - tempPenultNextTime) / dx) +
      pipeThermalLossRate P F F.density * (tempLastNextTime - F.soilTemp) = 0

/-- Definitional unfolding of `IsCentralDiffThermalLastStep`. -/
lemma isCentralDiffThermalLastStep_def (P : Pipe) (F : Fluid)
    (dt dx velNext tempLastPrevTime tempPenultNextTime tempLastNextTime : ℝ) :
    IsCentralDiffThermalLastStep P F dt dx velNext
        tempLastPrevTime tempPenultNextTime tempLastNextTime =
      (0 < dt ∧ 0 < dx ∧
        (tempLastNextTime - tempLastPrevTime) / dt +
          velNext * ((tempLastNextTime - tempPenultNextTime) / dx) +
          pipeThermalLossRate P F F.density * (tempLastNextTime - F.soilTemp) = 0) := by rfl

@[simp, grind =]
theorem isCentralDiffThermalLastStep_iff {P : Pipe} {F : Fluid}
    {dt dx velNext tempLastPrevTime tempPenultNextTime tempLastNextTime : ℝ} :
    IsCentralDiffThermalLastStep P F dt dx velNext
        tempLastPrevTime tempPenultNextTime tempLastNextTime ↔
      0 < dt ∧ 0 < dx ∧
        (tempLastNextTime - tempLastPrevTime) / dt +
          velNext * ((tempLastNextTime - tempPenultNextTime) / dx) +
          pipeThermalLossRate P F F.density * (tempLastNextTime - F.soilTemp) = 0 := by rfl

/-- Exact agreement between `IsCentralDiffThermalLastStep` and `IsImplEulerThermalStep`. -/
theorem isCentralDiffThermalLastStep_iff_isImplEulerThermalStep (P : Pipe) (F : Fluid)
    (dt dx velNext tempLastPrevTime tempPenultNextTime tempLastNextTime : ℝ) :
    IsCentralDiffThermalLastStep P F dt dx velNext
        tempLastPrevTime tempPenultNextTime tempLastNextTime ↔
      IsImplEulerThermalStep P F dt dx velNext
        tempLastPrevTime tempPenultNextTime tempLastNextTime := by rfl

/-- Space-time central-difference thermal discretization scheme on a pipe with `0 < tEnd`,
`0 < nSteps`, and `1 ≤ mSteps`: interior central differences for $1 \le k < M_a$ together with
the end-of-pipe closure at $k = M_a$ across all time steps $i < N$. -/
def IsCentralDiffThermalOn (P : Pipe) (F : Fluid) (tEnd : ℝ) (nSteps mSteps : ℕ)
    (vel : ℕ → ℝ) (temp : ℕ → ℕ → ℝ) : Prop :=
  0 < tEnd ∧ 0 < nSteps ∧ 1 ≤ mSteps ∧
    (∀ i < nSteps, ∀ k, 1 ≤ k → k < mSteps →
      IsCentralDiffThermalInteriorStep P F (timeStep tEnd nSteps) (spaceStep P.length mSteps)
        (vel (i + 1)) (temp k i) (temp (k - 1) (i + 1)) (temp k (i + 1)) (temp (k + 1) (i + 1))) ∧
    (∀ i < nSteps,
      IsCentralDiffThermalLastStep P F (timeStep tEnd nSteps) (spaceStep P.length mSteps)
        (vel (i + 1)) (temp mSteps i) (temp (mSteps - 1) (i + 1)) (temp mSteps (i + 1)))

/-- Definitional unfolding of `IsCentralDiffThermalOn`. -/
lemma isCentralDiffThermalOn_def (P : Pipe) (F : Fluid) (tEnd : ℝ) (nSteps mSteps : ℕ)
    (vel : ℕ → ℝ) (temp : ℕ → ℕ → ℝ) :
    IsCentralDiffThermalOn P F tEnd nSteps mSteps vel temp =
      (0 < tEnd ∧ 0 < nSteps ∧ 1 ≤ mSteps ∧
        (∀ i < nSteps, ∀ k, 1 ≤ k → k < mSteps →
          IsCentralDiffThermalInteriorStep P F (timeStep tEnd nSteps) (spaceStep P.length mSteps)
            (vel (i + 1)) (temp k i) (temp (k - 1) (i + 1))
            (temp k (i + 1)) (temp (k + 1) (i + 1))) ∧
        (∀ i < nSteps,
          IsCentralDiffThermalLastStep P F (timeStep tEnd nSteps) (spaceStep P.length mSteps)
            (vel (i + 1)) (temp mSteps i) (temp (mSteps - 1) (i + 1))
            (temp mSteps (i + 1)))) := by
  rfl

@[simp, grind =]
theorem isCentralDiffThermalOn_iff {P : Pipe} {F : Fluid} {tEnd : ℝ}
    {nSteps mSteps : ℕ} {vel : ℕ → ℝ} {temp : ℕ → ℕ → ℝ} :
    IsCentralDiffThermalOn P F tEnd nSteps mSteps vel temp ↔
      0 < tEnd ∧ 0 < nSteps ∧ 1 ≤ mSteps ∧
        (∀ i < nSteps, ∀ k, 1 ≤ k → k < mSteps →
          IsCentralDiffThermalInteriorStep P F (timeStep tEnd nSteps) (spaceStep P.length mSteps)
            (vel (i + 1)) (temp k i) (temp (k - 1) (i + 1))
            (temp k (i + 1)) (temp (k + 1) (i + 1))) ∧
        (∀ i < nSteps,
          IsCentralDiffThermalLastStep P F (timeStep tEnd nSteps) (spaceStep P.length mSteps)
            (vel (i + 1)) (temp mSteps i) (temp (mSteps - 1) (i + 1))
            (temp mSteps (i + 1))) := by
  rfl

/-- For a single spatial cell (`mSteps = 1`), `IsCentralDiffThermalOn` has no interior stencil
points and is equivalent to `IsImplEulerThermalOn`. -/
theorem isCentralDiffThermalOn_one_iff (P : Pipe) (F : Fluid) (tEnd : ℝ) (nSteps : ℕ)
    (vel : ℕ → ℝ) (temp : ℕ → ℕ → ℝ) :
    IsCentralDiffThermalOn P F tEnd nSteps 1 vel temp ↔
      IsImplEulerThermalOn P F tEnd nSteps 1 vel temp := by
  rw [isCentralDiffThermalOn_iff, isImplEulerThermalOn_iff]
  refine ⟨fun ⟨ht, hn, _, _, hlast⟩ ↦ ⟨ht, hn, le_rfl, fun i hi k hk ↦ ?_⟩,
    fun ⟨ht, hn, _, himpl⟩ ↦ ⟨ht, hn, le_rfl, ?_, fun i hi ↦ himpl i hi 0 Nat.zero_lt_one⟩⟩
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    exact hlast i hi
  · intro _ _ k hk1 hklt
    omega

/-- Ambient soil-temperature equilibrium `temp k i = F.soilTemp` satisfies `IsCentralDiffThermalOn`
whenever `0 < tEnd`, `0 < nSteps`, and `1 ≤ mSteps`. -/
theorem isCentralDiffThermalOn_soilTemp (P : Pipe) (F : Fluid) {tEnd : ℝ} (htEnd : 0 < tEnd)
    {nSteps mSteps : ℕ} (hn : 0 < nSteps) (hm : 1 ≤ mSteps) (vel : ℕ → ℝ) :
    IsCentralDiffThermalOn P F tEnd nSteps mSteps vel (fun _ _ ↦ F.soilTemp) := by
  have hdt : 0 < timeStep tEnd nSteps := timeStep_pos htEnd hn
  have hdx : 0 < spaceStep P.length mSteps := P.spaceStep_pos hm
  refine ⟨htEnd, hn, hm, fun _ _ _ _ _ ↦ ?_, fun _ _ ↦ ?_⟩
  · rw [isCentralDiffThermalInteriorStep_iff]; exact ⟨hdt, hdx, by simp⟩
  · rw [isCentralDiffThermalLastStep_iff]; exact ⟨hdt, hdx, by simp⟩

/-- Symmetric central-difference spatial quotient `(f (x + dx) - f (x - dx)) / (2 * dx)`. -/
noncomputable def centralDiffQuotient (f : ℝ → ℝ) (x dx : ℝ) : ℝ :=
  (f (x + dx) - f (x - dx)) / (2 * dx)

/-- Definitional unfolding of `centralDiffQuotient`. -/
lemma centralDiffQuotient_def (f : ℝ → ℝ) (x dx : ℝ) :
    centralDiffQuotient f x dx = (f (x + dx) - f (x - dx)) / (2 * dx) := by rfl

/-- First-order one-sided difference quotient `(f (x + dx) - f x) / dx`. -/
noncomputable def backwardDiffQuotient (f : ℝ → ℝ) (x dx : ℝ) : ℝ :=
  (f (x + dx) - f x) / dx

/-- Definitional unfolding of `backwardDiffQuotient`. -/
lemma backwardDiffQuotient_def (f : ℝ → ℝ) (x dx : ℝ) :
    backwardDiffQuotient f x dx = (f (x + dx) - f x) / dx := by rfl

private lemma hasDerivAt_quad (a b c x : ℝ) :
    HasDerivAt (fun z ↦ a * z ^ 2 + b * z + c) (2 * a * x + b) x := by
  have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2) (1 * x + x * 1) x := by
    simpa only [sq] using (hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)
  have h1 : HasDerivAt (fun z ↦ a * z ^ 2) (a * (1 * x + x * 1)) x := hsq.const_mul a
  have h2 : HasDerivAt (fun z ↦ b * z) (b * 1) x := (hasDerivAt_id' x).const_mul b
  convert (h1.add h2).add_const c using 1
  ring

/-- **Quadratic exactness of central differences**: for any quadratic polynomial
`f x = a * x ^ 2 + b * x + c` and nonzero step `dx ≠ 0`, `centralDiffQuotient f x dx` equals the
exact derivative `deriv f x = 2 * a * x + b` with zero truncation error. -/
theorem centralDiffQuotient_quad (a b c x : ℝ) {dx : ℝ} (hdx : dx ≠ 0) :
    centralDiffQuotient (fun z ↦ a * z ^ 2 + b * z + c) x dx =
      deriv (fun z ↦ a * z ^ 2 + b * z + c) x := by
  rw [(hasDerivAt_quad a b c x).deriv, centralDiffQuotient_def]
  have h2dx : 2 * dx ≠ 0 := mul_ne_zero two_ne_zero hdx
  field_simp
  ring

/-- **First-order truncation error of one-sided differences on quadratics**: for
`f x = a * x ^ 2 + b * x + c` and `dx ≠ 0`, `(f (x + dx) - f x) / dx` differs from `deriv f x`
by the non-vanishing linear bias `a * dx`. -/
theorem backwardDiffQuotient_quad (a b c x : ℝ) {dx : ℝ} (hdx : dx ≠ 0) :
    backwardDiffQuotient (fun z ↦ a * z ^ 2 + b * z + c) x dx =
      deriv (fun z ↦ a * z ^ 2 + b * z + c) x + a * dx := by
  rw [(hasDerivAt_quad a b c x).deriv, backwardDiffQuotient_def]
  field_simp
  ring

end CentralDiff

/-! ### 6. Trapezoidal Discretized Cost Function and Quadrature Convergence -/

section TrapezoidalCost

/-- Trapezoidal-rule discretization of the district heating operational cost objective
$\frac{\Delta t}{2} \sum_{i=0}^{N-1} \bigl(\omega_{\mathrm{w}}(P_{\mathrm{w}, i} +
P_{\mathrm{w}, i+1}) + \omega_{\mathrm{g}}(P_{\mathrm{g}, i} + P_{\mathrm{g}, i+1}) +
\omega_{\mathrm{p}}(P_{\mathrm{p}, i} + P_{\mathrm{p}, i+1})\bigr)$. -/
noncomputable def discrCost (tEnd : ℝ) (nSteps : ℕ) (ωw ωg ωp : ℝ) (Pw Pg Pp : ℕ → ℝ) : ℝ :=
  (timeStep tEnd nSteps / 2) * ∑ i ∈ Finset.range nSteps,
    (ωw * (Pw i + Pw (i + 1)) + ωg * (Pg i + Pg (i + 1)) + ωp * (Pp i + Pp (i + 1)))

/-- Definitional unfolding of `discrCost`. -/
lemma discrCost_def (tEnd : ℝ) (nSteps : ℕ) (ωw ωg ωp : ℝ) (Pw Pg Pp : ℕ → ℝ) :
    discrCost tEnd nSteps ωw ωg ωp Pw Pg Pp =
      (timeStep tEnd nSteps / 2) * ∑ i ∈ Finset.range nSteps,
        (ωw * (Pw i + Pw (i + 1)) + ωg * (Pg i + Pg (i + 1)) + ωp * (Pp i + Pp (i + 1))) := by rfl

@[simp, grind =]
theorem discrCost_zero_steps (tEnd ωw ωg ωp : ℝ) (Pw Pg Pp : ℕ → ℝ) :
    discrCost tEnd 0 ωw ωg ωp Pw Pg Pp = 0 := by simp [discrCost_def]

@[simp, grind =]
theorem discrCost_zero_horizon (nSteps : ℕ) (ωw ωg ωp : ℝ) (Pw Pg Pp : ℕ → ℝ) :
    discrCost 0 nSteps ωw ωg ωp Pw Pg Pp = 0 := by simp [discrCost_def]

/-- Nonnegativity of `discrCost` when `0 ≤ tEnd`, cost weights are nonnegative, and sampled power
sequences are nonnegative on `{0, ..., nSteps}`. -/
theorem discrCost_nonneg {tEnd ωw ωg ωp : ℝ} {nSteps : ℕ} {Pw Pg Pp : ℕ → ℝ}
    (htEnd : 0 ≤ tEnd) (hωw : 0 ≤ ωw) (hωg : 0 ≤ ωg) (hωp : 0 ≤ ωp)
    (hPw : ∀ i ≤ nSteps, 0 ≤ Pw i) (hPg : ∀ i ≤ nSteps, 0 ≤ Pg i)
    (hPp : ∀ i ≤ nSteps, 0 ≤ Pp i) :
    0 ≤ discrCost tEnd nSteps ωw ωg ωp Pw Pg Pp := by
  rw [discrCost_def]
  refine mul_nonneg (div_nonneg (timeStep_nonneg htEnd nSteps) zero_le_two)
    (Finset.sum_nonneg fun i hi ↦ ?_)
  have hi_lt : i < nSteps := Finset.mem_range.mp hi
  have h1 : 0 ≤ ωw * (Pw i + Pw (i + 1)) :=
    mul_nonneg hωw (add_nonneg (hPw i hi_lt.le) (hPw (i + 1) hi_lt))
  have h2 : 0 ≤ ωg * (Pg i + Pg (i + 1)) :=
    mul_nonneg hωg (add_nonneg (hPg i hi_lt.le) (hPg (i + 1) hi_lt))
  have h3 : 0 ≤ ωp * (Pp i + Pp (i + 1)) :=
    mul_nonneg hωp (add_nonneg (hPp i hi_lt.le) (hPp (i + 1) hi_lt))
  linarith

/-- **Exact bridge to `intervalIntegral.compositeTrapezoidal`**: when continuous-time power
profiles `Pw`, `Pg`, `Pp` are sampled at `timeNode tEnd nSteps i`, `discrCost` equals the
composite trapezoidal quadrature of `τ ↦ ωw * Pw τ + ωg * Pg τ + ωp * Pp τ` on `[0, tEnd]`
for all `nSteps : ℕ`. -/
theorem discrCost_eq_compositeTrapezoidal (tEnd : ℝ) (nSteps : ℕ)
    (ωw ωg ωp : ℝ) (Pw Pg Pp : ℝ → ℝ) :
    discrCost tEnd nSteps ωw ωg ωp
        (fun i ↦ Pw (timeNode tEnd nSteps i))
        (fun i ↦ Pg (timeNode tEnd nSteps i))
        (fun i ↦ Pp (timeNode tEnd nSteps i)) =
      intervalIntegral.compositeTrapezoidal
        (fun τ ↦ ωw * Pw τ + ωg * Pg τ + ωp * Pp τ) 0 tEnd nSteps := by
  rw [discrCost_def, intervalIntegral.compositeTrapezoidal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalNode_succ_sub,
    ← timeStep_eq_trapezoidalStep, ← timeNode_eq_trapezoidalNode, ← timeNode_eq_trapezoidalNode]
  ring

/-- **Exactness of `discrCost` on affine power profiles**: for `0 < nSteps`, `discrCost` integrates
any affine power profiles `Pw τ = aw * τ + bw`, `Pg τ = ag * τ + bg`, `Pp τ = ap * τ + bp`
exact to zero quadrature error over `[0, tEnd]`. -/
theorem discrCost_affine (tEnd : ℝ) {nSteps : ℕ} (hn : 0 < nSteps)
    (ωw ωg ωp aw bw ag bg ap bp : ℝ) :
    discrCost tEnd nSteps ωw ωg ωp
        (fun i ↦ aw * timeNode tEnd nSteps i + bw)
        (fun i ↦ ag * timeNode tEnd nSteps i + bg)
        (fun i ↦ ap * timeNode tEnd nSteps i + bp) =
      ∫ τ in (0 : ℝ)..tEnd,
        (ωw * (aw * τ + bw) + ωg * (ag * τ + bg) + ωp * (ap * τ + bp)) := by
  rw [discrCost_eq_compositeTrapezoidal tEnd nSteps ωw ωg ωp
    (fun τ ↦ aw * τ + bw) (fun τ ↦ ag * τ + bg) (fun τ ↦ ap * τ + bp)]
  have hlin : (fun τ : ℝ ↦ ωw * (aw * τ + bw) + ωg * (ag * τ + bg) + ωp * (ap * τ + bp)) =
      fun τ ↦ (ωw * aw + ωg * ag + ωp * ap) * τ + (ωw * bw + ωg * bg + ωp * bp) := by
    funext τ; ring
  rw [hlin]
  exact intervalIntegral.compositeTrapezoidal_affine _ _ 0 tEnd hn.ne'

/-- **$O(\Delta t^2)$ $C^2$ quadrature error bound for `discrCost`**: if `0 ≤ tEnd`, `0 < nSteps`,
and `Pw`, `Pg`, `Pp` are twice differentiable on `[0, tEnd]` with interval-integrable second
derivatives and `|ωw * Pw'' τ + ωg * Pg'' τ + ωp * Pp'' τ| ≤ M` on `[0, tEnd]`, then the absolute
quadrature error of `discrCost` is at most `M * tEnd ^ 3 / (12 * nSteps ^ 2)`. -/
theorem abs_integral_sub_discrCost_le {tEnd ωw ωg ωp M : ℝ} {nSteps : ℕ}
    {Pw Pw' Pw'' Pg Pg' Pg'' Pp Pp' Pp'' : ℝ → ℝ}
    (htEnd : 0 ≤ tEnd) (hn : 0 < nSteps)
    (hPw : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pw (Pw' τ) τ)
    (hPw' : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pw' (Pw'' τ) τ)
    (hPw'' : IntervalIntegrable Pw'' volume 0 tEnd)
    (hPg : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pg (Pg' τ) τ)
    (hPg' : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pg' (Pg'' τ) τ)
    (hPg'' : IntervalIntegrable Pg'' volume 0 tEnd)
    (hPp : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pp (Pp' τ) τ)
    (hPp' : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pp' (Pp'' τ) τ)
    (hPp'' : IntervalIntegrable Pp'' volume 0 tEnd)
    (hM : ∀ τ ∈ Icc 0 tEnd, |ωw * Pw'' τ + ωg * Pg'' τ + ωp * Pp'' τ| ≤ M) :
    |(∫ τ in (0 : ℝ)..tEnd, (ωw * Pw τ + ωg * Pg τ + ωp * Pp τ)) -
        discrCost tEnd nSteps ωw ωg ωp
          (fun i ↦ Pw (timeNode tEnd nSteps i))
          (fun i ↦ Pg (timeNode tEnd nSteps i))
          (fun i ↦ Pp (timeNode tEnd nSteps i))| ≤
      M * tEnd ^ 3 / (12 * (nSteps : ℝ) ^ 2) := by
  rw [discrCost_eq_compositeTrapezoidal tEnd nSteps ωw ωg ωp Pw Pg Pp]
  have hf : ∀ τ ∈ Icc 0 tEnd,
      HasDerivAt (fun s ↦ ωw * Pw s + ωg * Pg s + ωp * Pp s)
        (ωw * Pw' τ + ωg * Pg' τ + ωp * Pp' τ) τ :=
    fun τ hτ ↦ (((hPw τ hτ).const_mul ωw).add ((hPg τ hτ).const_mul ωg)).add
      ((hPp τ hτ).const_mul ωp)
  have hf' : ∀ τ ∈ Icc 0 tEnd,
      HasDerivAt (fun s ↦ ωw * Pw' s + ωg * Pg' s + ωp * Pp' s)
        (ωw * Pw'' τ + ωg * Pg'' τ + ωp * Pp'' τ) τ :=
    fun τ hτ ↦ (((hPw' τ hτ).const_mul ωw).add ((hPg' τ hτ).const_mul ωg)).add
      ((hPp' τ hτ).const_mul ωp)
  have hf'' : IntervalIntegrable (fun τ ↦ ωw * Pw'' τ + ωg * Pg'' τ + ωp * Pp'' τ)
      volume 0 tEnd :=
    ((hPw''.const_mul ωw).add (hPg''.const_mul ωg)).add (hPp''.const_mul ωp)
  simpa only [sub_zero] using
    intervalIntegral.abs_integral_sub_compositeTrapezoidal_le htEnd hn hf hf' hf'' hM

/-- **Asymptotic convergence of `discrCost` as $N \to \infty$**: for any $C^2$ power profiles
`Pw`, `Pg`, `Pp` on `[0, tEnd]` (`0 ≤ tEnd`), `discrCost` converges to the continuous cost
integral `∫ τ in 0..tEnd, (ωw * Pw τ + ωg * Pg τ + ωp * Pp τ)`. -/
theorem tendsto_discrCost {tEnd ωw ωg ωp : ℝ}
    {Pw Pw' Pw'' Pg Pg' Pg'' Pp Pp' Pp'' : ℝ → ℝ}
    (htEnd : 0 ≤ tEnd)
    (hPw : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pw (Pw' τ) τ)
    (hPw' : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pw' (Pw'' τ) τ)
    (hPw'' : ContinuousOn Pw'' (Icc 0 tEnd))
    (hPg : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pg (Pg' τ) τ)
    (hPg' : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pg' (Pg'' τ) τ)
    (hPg'' : ContinuousOn Pg'' (Icc 0 tEnd))
    (hPp : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pp (Pp' τ) τ)
    (hPp' : ∀ τ ∈ Icc 0 tEnd, HasDerivAt Pp' (Pp'' τ) τ)
    (hPp'' : ContinuousOn Pp'' (Icc 0 tEnd)) :
    Tendsto (fun nSteps ↦ discrCost tEnd nSteps ωw ωg ωp
        (fun i ↦ Pw (timeNode tEnd nSteps i))
        (fun i ↦ Pg (timeNode tEnd nSteps i))
        (fun i ↦ Pp (timeNode tEnd nSteps i)))
      atTop (nhds (∫ τ in (0 : ℝ)..tEnd, (ωw * Pw τ + ωg * Pg τ + ωp * Pp τ))) := by
  have hf : ∀ τ ∈ Icc 0 tEnd,
      HasDerivAt (fun s ↦ ωw * Pw s + ωg * Pg s + ωp * Pp s)
        (ωw * Pw' τ + ωg * Pg' τ + ωp * Pp' τ) τ :=
    fun τ hτ ↦ (((hPw τ hτ).const_mul ωw).add ((hPg τ hτ).const_mul ωg)).add
      ((hPp τ hτ).const_mul ωp)
  have hf' : ∀ τ ∈ Icc 0 tEnd,
      HasDerivAt (fun s ↦ ωw * Pw' s + ωg * Pg' s + ωp * Pp' s)
        (ωw * Pw'' τ + ωg * Pg'' τ + ωp * Pp'' τ) τ :=
    fun τ hτ ↦ (((hPw' τ hτ).const_mul ωw).add ((hPg' τ hτ).const_mul ωg)).add
      ((hPp' τ hτ).const_mul ωp)
  have hf'' : ContinuousOn (fun τ ↦ ωw * Pw'' τ + ωg * Pg'' τ + ωp * Pp'' τ) (Icc 0 tEnd) :=
    ((continuousOn_const.mul hPw'').add (continuousOn_const.mul hPg'')).add
      (continuousOn_const.mul hPp'')
  exact (intervalIntegral.tendsto_compositeTrapezoidal htEnd hf hf' hf'').congr fun nSteps ↦
    (discrCost_eq_compositeTrapezoidal tEnd nSteps ωw ωg ωp Pw Pg Pp).symm

end TrapezoidalCost

/-! ### 7. Concrete Multi-Cell Physical Verification on `samplePipe` -/

section ConcreteVerification

/-- Concrete non-vacuity witness on `samplePipe` and `standardWaterFluid` for `mSteps = 2` and
`nSteps = 2`: exhibits explicit space-time temperature fields solving `IsImplEulerThermalOn` and
`IsCentralDiffThermalOn` under positive flow velocity (`vel i = 2`) with strict spatial cooling
`F.soilTemp < temp 2 2 < temp 1 2 < temp 0 2`. -/
theorem exists_discr_thermal_solutions_samplePipe :
    ∃ (vel : ℕ → ℝ) (tempEuler tempCentral : ℕ → ℕ → ℝ),
      (∀ i ≤ 2, 0 < vel i) ∧
      IsImplEulerThermalOn samplePipe standardWaterFluid 100 2 2 vel tempEuler ∧
      standardWaterFluid.soilTemp < tempEuler 2 2 ∧
      tempEuler 2 2 < tempEuler 1 2 ∧
      tempEuler 1 2 < tempEuler 0 2 ∧
      IsCentralDiffThermalOn samplePipe standardWaterFluid 100 2 2 vel tempCentral ∧
      standardWaterFluid.soilTemp < tempCentral 2 2 ∧
      tempCentral 2 2 < tempCentral 1 2 ∧
      tempCentral 1 2 < tempCentral 0 2 := by
  let P := samplePipe
  let F := standardWaterFluid
  let vel : ℕ → ℝ := fun _ ↦ 2
  let dx : ℝ := spaceStep P.length 2
  let rate : ℝ := pipeThermalLossRate P F F.density
  have hdx_pos : 0 < dx := P.spaceStep_pos (by decide : 0 < 2)
  have hrate_pos : 0 < rate := samplePipe_thermalLossRate_pos
  -- Stationary upwind decay factor α = (2 / dx) / (2 / dx + rate) ∈ (0, 1)
  let c : ℝ := 2 / dx
  have hc_pos : 0 < c := div_pos zero_lt_two hdx_pos
  let α : ℝ := c / (c + rate)
  have hden_pos : 0 < c + rate := add_pos hc_pos hrate_pos
  have hα_pos : 0 < α := div_pos hc_pos hden_pos
  have hα_lt_one : α < 1 := (div_lt_one hden_pos).mpr (by linarith)
  let tempEuler : ℕ → ℕ → ℝ := fun k _ ↦ F.soilTemp + 80 * α ^ k
  have hdt_pos : 0 < timeStep 100 2 := timeStep_pos (by norm_num) (by decide)
  have hEuler_step : ∀ k, IsImplEulerThermalStep P F (timeStep 100 2) dx 2
      (tempEuler (k + 1) 0) (tempEuler k 0) (tempEuler (k + 1) 0) := by
    intro k
    rw [isImplEulerThermalStep_iff]
    refine ⟨hdt_pos, hdx_pos, ?_⟩
    dsimp only [tempEuler, dx, rate]
    rw [sub_self, zero_div, zero_add]
    have hrel : 2 * ((F.soilTemp + 80 * α ^ (k + 1) - (F.soilTemp + 80 * α ^ k)) / dx) +
        rate * (F.soilTemp + 80 * α ^ (k + 1) - F.soilTemp) =
          80 * α ^ k * ((c + rate) * α - c) := by
      dsimp only [c]
      ring
    rw [hrel, mul_div_cancel₀ c hden_pos.ne', sub_self, mul_zero]
  have hEuler : IsImplEulerThermalOn P F 100 2 2 vel tempEuler :=
    ⟨by norm_num, by decide, by decide, fun _ _ k _ ↦ hEuler_step k⟩
  have hEuler_soil : F.soilTemp < tempEuler 2 2 := by
    dsimp only [tempEuler]
    have hpow : 0 < α ^ 2 := pow_pos hα_pos 2
    linarith
  have hEuler_21 : tempEuler 2 2 < tempEuler 1 2 := by
    dsimp only [tempEuler]
    have hlt : α ^ 2 < α ^ 1 := by
      rw [pow_two, pow_one]
      exact mul_lt_of_lt_one_right hα_pos hα_lt_one
    linarith
  have hEuler_10 : tempEuler 1 2 < tempEuler 0 2 := by
    dsimp only [tempEuler, pow_one, pow_zero]
    linarith
  -- k = 1: c * (T2 - T0) / 2 + rate * (T1 - Tsoil) = 0
  -- k = 2: c * (T2 - T1) + rate * (T2 - Tsoil) = 0, so T2 - Tsoil = α * (T1 - Tsoil)
  -- Substituting into k = 1 with d0 = T0 - Tsoil = 80:
  -- (c / 2) * (α * d1 - 80) + rate * d1 = 0, so (rate + c * α / 2) * d1 = 40 * c
  let d1 : ℝ := (40 * c) / (rate + c * α / 2)
  let d2 : ℝ := α * d1
  have hcden_pos : 0 < rate + c * α / 2 := by positivity
  have hd1_pos : 0 < d1 := div_pos (by positivity) hcden_pos
  have hd1_lt_80 : d1 < 80 := by
    refine (div_lt_iff₀ hcden_pos).mpr ?_
    have h1 : c / 2 < rate + c * α / 2 := by
      have hdiff : rate + c * α / 2 - c / 2 = rate * (2 * rate + c) / (2 * (c + rate)) := by
        dsimp only [α]
        field_simp
        ring
      have hpos : 0 < rate * (2 * rate + c) / (2 * (c + rate)) := by positivity
      linarith
    linarith
  have hd2_pos : 0 < d2 := mul_pos hα_pos hd1_pos
  have hd2_lt_d1 : d2 < d1 := mul_lt_of_lt_one_left hd1_pos hα_lt_one
  let tempCentral : ℕ → ℕ → ℝ := fun k _ ↦
    match k with
    | 0 => F.soilTemp + 80
    | 1 => F.soilTemp + d1
    | _ => F.soilTemp + d2
  have hCentral : IsCentralDiffThermalOn P F 100 2 2 vel tempCentral := by
    refine ⟨by norm_num, by decide, by decide, fun i _ k hk1 hk2 ↦ ?_, fun i _ ↦ ?_⟩
    · obtain rfl : k = 1 := by omega
      rw [isCentralDiffThermalInteriorStep_iff]
      refine ⟨hdt_pos, hdx_pos, ?_⟩
      change (F.soilTemp + d1 - (F.soilTemp + d1)) / timeStep 100 2 +
        2 * ((F.soilTemp + d2 - (F.soilTemp + 80)) / (2 * dx)) +
        rate * (F.soilTemp + d1 - F.soilTemp) = 0
      rw [sub_self, zero_div, zero_add]
      have h1 : 2 * ((F.soilTemp + d2 - (F.soilTemp + 80)) / (2 * dx)) +
          rate * (F.soilTemp + d1 - F.soilTemp) = (rate + c * α / 2) * d1 - 40 * c := by
        dsimp only [d2, c]
        field_simp
        ring
      rw [h1, mul_div_cancel₀ (40 * c) hcden_pos.ne', sub_self]
    · rw [isCentralDiffThermalLastStep_iff]
      refine ⟨hdt_pos, hdx_pos, ?_⟩
      change (F.soilTemp + d2 - (F.soilTemp + d2)) / timeStep 100 2 +
        2 * ((F.soilTemp + d2 - (F.soilTemp + d1)) / dx) +
        rate * (F.soilTemp + d2 - F.soilTemp) = 0
      rw [sub_self, zero_div, zero_add]
      have h2 : 2 * ((F.soilTemp + d2 - (F.soilTemp + d1)) / dx) +
          rate * (F.soilTemp + d2 - F.soilTemp) = d1 * ((c + rate) * α - c) := by
        dsimp only [d2, c]
        ring
      rw [h2, mul_div_cancel₀ c hden_pos.ne', sub_self, mul_zero]
  refine ⟨vel, tempEuler, tempCentral, fun _ _ ↦ zero_lt_two, hEuler, hEuler_soil, hEuler_21,
    hEuler_10, hCentral, ?_, ?_, ?_⟩
  · change F.soilTemp < F.soilTemp + d2; linarith
  · change F.soilTemp + d2 < F.soilTemp + d1; linarith
  · change F.soilTemp + d1 < F.soilTemp + 80; linarith

end ConcreteVerification

end Papers.arxiv_1910_06453
