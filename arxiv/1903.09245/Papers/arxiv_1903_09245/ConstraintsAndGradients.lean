module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soheil Khorram, Melvin G McInnis, Emily
   Mower Provost, "Trainable Time Warping: Aligning Time-Series in the Continuous-Time Domain",
   arXiv:1903.09245, https://arxiv.org/abs/1903.09245. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1903_09245.SincWarping
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# DTW Constraints, Backward Matrix Chain Rule, and Complexity (`arXiv:1903.09245`)

This module formalizes the definitions and proves the theorems of Sections 3.4 and 3.5 of
`arXiv:1903.09245` (`main.tex:241-304`, Equations (11)–(14)) under standard Lean axioms:

* **Section 3.4 (`main.tex:241-261`, Equation (11))**: `IsMonotoneWarp`,
  `SatisfiesBoundaryConditions`, `SatisfiesDTWConstraints`, `dstBasisEntry`,
  `dstBasisMatrix`, `dstWarp`, `dstContCurve`, `enforceMonotonicity`, and
  `enforceMonotonicityClamped`; $C^\infty$ smoothness of `dstContCurve`, exact boundary
  conditions `τ_n[1] = 1` and `τ_n[T] = T` (`T ≥ 2`), adjacent-difference monotonicity
  characterization, strict monotonicity on `∑_k |a_k^n| < 1 / 2`, least-monotone-majorant
  and idempotence properties of `enforceMonotonicity`, exact right-boundary preservation
  characterization, concrete overshoot counterexample, and unconditional upper-clamped
  repair `enforceMonotonicityClamped`.
* **Section 3.5 (`main.tex:263-304`, Equations (12)–(14))**: `TTWParams`,
  `ttwForwardWarps`, `ttwForwardAligned`, `ttwForwardCentroid`, `ttwForwardLoss`,
  `ttwIdealLoss`, `gradLossWrtWarpMatrix`, `ttwBackwardGrad`, `AdamConfig`, `AdamState`,
  `adamUpdateStep`, `ttwStep`, `ttwRunState`, `ttwRunCentroid`, and operation/space
  counters; zero-initialization agreement with sample-by-sample averaging, exact DST
  parameter Jacobian (Equation (14)), multivariable matrix chain-rule factorization
  `∂𝒟 / ∂A = (∂𝒟 / ∂𝒯)_{N × T} × (∂𝒯 / ∂A)_{T × K}` (Equation (12)) for both ideal and
  full forward-clamped windowed TTW, Adam stationarity on synchronized inputs, exact
  `𝒪(I K N T)` time and `𝒪(K N T)` space bounds, and an unconditional joint non-vacuity
  witness on a non-degenerate multi-series instance.
-/

public section

noncomputable section

namespace Papers.arxiv_1903_09245

open Finset Filter Topology
open scoped ContDiff

/-! ### 1. Section 3.4 Definitions: DTW Warping Constraints and DST (`main.tex:241-261`) -/

/-- Monotonicity constraint on a warping function: `τ_n` is monotonically nondecreasing
(`∀ t ∈ {2, ..., T}, Δτ_n[t] ≥ 0`, `main.tex:257`). -/
def IsMonotoneWarp {T : ℕ} (τ : WarpingFunction T) : Prop :=
  Monotone τ

/-- Strict monotonicity `τ_n[1] < τ_n[2] < ... < τ_n[T]` defining the interior regime in
which monotonicity clamping is inactive. -/
def IsStrictMonotoneWarp {T : ℕ} (τ : WarpingFunction T) : Prop :=
  StrictMono τ

/-- Boundary conditions `τ_n[1] = 1` and `τ_n[T] = T` on a nonempty warping function
(`main.tex:260`). -/
def SatisfiesBoundaryConditions {T : ℕ} [NeZero T] (τ : WarpingFunction T) : Prop :=
  τ ⟨0, NeZero.pos T⟩ = 1 ∧
    τ ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩ = (T : ℝ)

/-- Combined monotonicity and endpoint boundary constraints on a warping function
(`main.tex:245-261`). -/
def SatisfiesDTWConstraints {T : ℕ} [NeZero T] (τ : WarpingFunction T) : Prop :=
  IsMonotoneWarp τ ∧ SatisfiesBoundaryConditions τ

/-- `(t, k)`-th Discrete Sine Transform (DST) basis entry `sin(π (k + 1) t / (T - 1))`
for 0-based `t : Fin T` (`sampleCoord t - 1 = t.val`) and 0-based frequency index `k`
(`main.tex:252, 297`, Equations (11) and (14)). -/
def dstBasisEntry (T : ℕ) (t : Fin T) (k : ℕ) : ℝ :=
  Real.sin (Real.pi * ((k : ℝ) + 1) * (t.val : ℝ) / ((T : ℝ) - 1))

/-- The `T × K` Jacobian / DST basis matrix `∂𝒯 / ∂A` with `(t, k)`-entry
`sin(π (k + 1) (t - 1) / (T - 1))` (`main.tex:277, 296-298`, Equations (12) and (14)). -/
def dstBasisMatrix (T K : ℕ) : Matrix (Fin T) (Fin K) ℝ :=
  Matrix.of fun t k ↦ dstBasisEntry T t k.val

/-- Low-frequency Discrete Sine Transform (DST) warping parameterization
`τ_n[t] = t + ∑_{k=1}^K a_k^n sin(π k (t - 1) / (T - 1))` from Equation (11)
(`main.tex:252`). -/
def dstWarp {T K : ℕ} (a : Fin K → ℝ) (t : Fin T) : ℝ :=
  sampleCoord t + ∑ k : Fin K, a k * dstBasisEntry T t k.val

/-- Smooth continuous-time DST warping curve on `ℝ` interpolating `dstWarp` at integer
sample coordinates `s = sampleCoord t` (`main.tex:249-253`). -/
def dstContCurve (T : ℕ) {K : ℕ} (a : Fin K → ℝ) (s : ℝ) : ℝ :=
  s + ∑ k : Fin K, a k * Real.sin (Real.pi * ((k.val : ℝ) + 1) * (s - 1) / ((T : ℝ) - 1))

/-- Auxiliary recursive cumulative-maximum scan on `ℕ` implementing the left-to-right
in-place monotonicity pass of Section 3.4 (`main.tex:257`). -/
def prefixMaxScan {T : ℕ} (τ : WarpingFunction T) : ∀ (i : ℕ), i < T → ℝ
  | 0, h0 => τ ⟨0, h0⟩
  | i + 1, hi => max (prefixMaxScan τ i (Nat.lt_of_succ_lt hi)) (τ ⟨i + 1, hi⟩)

/-- Sequential left-to-right monotonicity enforcement of Section 3.4 (`main.tex:257`):
traversing `t = 2, ..., T`, whenever `τ_n[t] < τ_n[t - 1]`, replace `τ_n[t]` by the
updated `τ_n[t - 1]`. -/
def enforceMonotonicity {T : ℕ} (τ : WarpingFunction T) (t : Fin T) : ℝ :=
  prefixMaxScan τ t.val t.isLt

/-- Upper-bounded monotonicity repair `min T (enforceMonotonicity τ t)` that preserves both
monotonicity and the right endpoint boundary condition `τ_n[T] = T` unconditionally. -/
def enforceMonotonicityClamped {T : ℕ} (τ : WarpingFunction T) (t : Fin T) : ℝ :=
  min (T : ℝ) (enforceMonotonicity τ t)

/-! ### 2. Section 3.5 Definitions: TTW Forward, Backward, Adam,
  and Complexity (`main.tex:263-304`) -/

/-- Learnable DST coefficient matrix `A ∈ ℝ^{N × K}` (`main.tex:266, 275`). -/
abbrev TTWParams (N K : ℕ) : Type :=
  Matrix (Fin N) (Fin K) ℝ

/-- Forward-pass monotonicity-projected warping functions `𝒯(A)` (`main.tex:269`). -/
def ttwForwardWarps {N T K : ℕ} (A : TTWParams N K) (n : Fin N) : WarpingFunction T :=
  enforceMonotonicity (dstWarp (A n))

/-- Forward-pass synchronized signals `X̃(A)` computed via Equation (9) (`main.tex:269`). -/
def ttwForwardAligned {N T K : ℕ} (W : ℕ) (X : Fin N → TimeSeries T)
    (A : TTWParams N K) (n : Fin N) : TimeSeries T :=
  windowedSincWarp W (X n) (ttwForwardWarps A n)

/-- Forward-pass centroid signal `y(A)` (`main.tex:269`). -/
def ttwForwardCentroid {N T K : ℕ} (W : ℕ) (X : Fin N → TimeSeries T)
    (A : TTWParams N K) : TimeSeries T :=
  centroidSignal (ttwForwardAligned W X A)

/-- Forward-pass within-group MSE loss `𝒟(X̃(A))` (`main.tex:269`). -/
def ttwForwardLoss {N T K : ℕ} (W : ℕ) (X : Fin N → TimeSeries T)
    (A : TTWParams N K) : ℝ :=
  withinGroupMSE (ttwForwardAligned W X A)

/-- Smooth ideal-sinc unclamped TTW loss `𝒟(idealSincWarp(dstWarp(A)))` (`main.tex:203, 252`). -/
def ttwIdealLoss {N T K : ℕ} (X : Fin N → TimeSeries T) (A : TTWParams N K) : ℝ :=
  withinGroupMSE (fun n ↦ idealSincWarp (X n) (dstWarp (A n)))

/-- The `N × T` matrix `∂𝒟 / ∂𝒯` with `(n, t)`-entry
`(2 / (N T)) (x̃_n[t] - y[t]) (∂x̃_n[t] / ∂τ_n[t])` (`main.tex:280-291`). -/
def gradLossWrtWarpMatrix {N T : ℕ} (W : ℕ) (X : Fin N → TimeSeries T)
    (𝒯 : Fin N → WarpingFunction T) : Matrix (Fin N) (Fin T) ℝ :=
  let Xtilde : Fin N → TimeSeries T := fun n ↦ windowedSincWarp W (X n) (𝒯 n)
  let y : TimeSeries T := centroidSignal Xtilde
  Matrix.of fun n t ↦
    (2 / ((N : ℝ) * (T : ℝ))) * (Xtilde n t - y t) *
      windowedSincEvalDeriv W (X n) (𝒯 n t)

/-- Smooth ideal-sinc `N × T` warping gradient matrix `∂𝒟 / ∂𝒯`. -/
def gradIdealLossWrtWarpMatrix {N T : ℕ} (X : Fin N → TimeSeries T)
    (𝒯 : Fin N → WarpingFunction T) : Matrix (Fin N) (Fin T) ℝ :=
  let Xtilde : Fin N → TimeSeries T := fun n ↦ idealSincWarp (X n) (𝒯 n)
  let y : TimeSeries T := centroidSignal Xtilde
  Matrix.of fun n t ↦
    (2 / ((N : ℝ) * (T : ℝ))) * (Xtilde n t - y t) *
      idealSincWarpDeriv (X n) (𝒯 n t)

/-- Backward-pass `N × K` parameter gradient matrix `(∂𝒟 / ∂𝒯)_{N × T} × (∂𝒯 / ∂A)_{T × K}`
from Equation (12) (`main.tex:275-278`). -/
def ttwBackwardGrad {N T : ℕ} (W K : ℕ) (X : Fin N → TimeSeries T)
    (𝒯 : Fin N → WarpingFunction T) : Matrix (Fin N) (Fin K) ℝ :=
  gradLossWrtWarpMatrix W X 𝒯 * dstBasisMatrix T K

/-- Smooth ideal-sinc `N × K` parameter gradient matrix `(∂𝒟 / ∂𝒯) × (∂𝒯 / ∂A)`. -/
def ttwIdealBackwardGrad {N T : ℕ} (K : ℕ) (X : Fin N → TimeSeries T)
    (𝒯 : Fin N → WarpingFunction T) : Matrix (Fin N) (Fin K) ℝ :=
  gradIdealLossWrtWarpMatrix X 𝒯 * dstBasisMatrix T K

/-- Hyperparameters of the Adam optimizer used in the TTW update step (`main.tex:301`,
default step size `lr = 0.01`). -/
@[ext]
structure AdamConfig where
  /-- Step size `α` (`0.01` in `main.tex:301`). -/
  lr : ℝ := (1 : ℝ) / 100
  /-- First-moment exponential decay rate `β₁ ∈ [0, 1)`. -/
  beta1 : ℝ := (9 : ℝ) / 10
  /-- Second-moment exponential decay rate `β₂ ∈ [0, 1)`. -/
  beta2 : ℝ := (999 : ℝ) / 1000
  /-- Numerical stability constant `ε > 0`. -/
  eps : ℝ := (1 : ℝ) / 100000000

/-- Optimizer state `(A, m, v, step)` of Adam on `N × K` TTW parameters (`main.tex:266, 301`). -/
@[ext]
structure AdamState (N K : ℕ) where
  /-- Current parameter matrix `A ∈ ℝ^{N × K}`. -/
  params : TTWParams N K
  /-- First-moment moving average `m ∈ ℝ^{N × K}`. -/
  firstMoment : Matrix (Fin N) (Fin K) ℝ
  /-- Second-moment moving average `v ∈ ℝ^{N × K}`. -/
  secondMoment : Matrix (Fin N) (Fin K) ℝ
  /-- Completed iteration count `step : ℕ`. -/
  step : ℕ

/-- Zero-initialized TTW Adam state (`main.tex:266`: `a_k^n` initialized to zero). -/
def initAdamState (N K : ℕ) : AdamState N K where
  params := 0
  firstMoment := 0
  secondMoment := 0
  step := 0

/-- Single Adam parameter-update step consuming an `N × K` gradient matrix `G` (`main.tex:301`). -/
def adamUpdateStep {N K : ℕ} (cfg : AdamConfig) (st : AdamState N K)
    (G : Matrix (Fin N) (Fin K) ℝ) : AdamState N K :=
  let t : ℕ := st.step + 1
  let m' : Matrix (Fin N) (Fin K) ℝ :=
    Matrix.of fun n k ↦ cfg.beta1 * st.firstMoment n k + (1 - cfg.beta1) * G n k
  let v' : Matrix (Fin N) (Fin K) ℝ :=
    Matrix.of fun n k ↦ cfg.beta2 * st.secondMoment n k + (1 - cfg.beta2) * (G n k) ^ 2
  let b1 : ℝ := 1 - cfg.beta1 ^ t
  let b2 : ℝ := 1 - cfg.beta2 ^ t
  let A' : TTWParams N K :=
    Matrix.of fun n k ↦
      st.params n k - cfg.lr * (m' n k / b1) / (Real.sqrt (v' n k / b2) + cfg.eps)
  { params := A', firstMoment := m', secondMoment := v', step := t }

/-- One complete TTW forward–backward–Adam iteration (`main.tex:266-302`). -/
def ttwStep {N T K : ℕ} (W : ℕ) (cfg : AdamConfig) (X : Fin N → TimeSeries T)
    (st : AdamState N K) : AdamState N K :=
  let 𝒯 := ttwForwardWarps st.params
  let G := ttwBackwardGrad W K X 𝒯
  adamUpdateStep cfg st G

/-- `I`-iteration TTW optimization run from `initAdamState N K` (`main.tex:266-304`). -/
def ttwRunState {N T K : ℕ} (W : ℕ) (cfg : AdamConfig) (X : Fin N → TimeSeries T) :
    ℕ → AdamState N K
  | 0 => initAdamState N K
  | i + 1 => ttwStep W cfg X (ttwRunState W cfg X i)

/-- Final TTW centroid signal after `I` iterations (`main.tex:266, 303`). -/
def ttwRunCentroid {N T : ℕ} (W K : ℕ) (cfg : AdamConfig) (X : Fin N → TimeSeries T)
    (I : ℕ) : TimeSeries T :=
  ttwForwardCentroid W X (ttwRunState (K := K) W cfg X I).params

/-- Exact DP tensor cell count `T ^ N` of simultaneous `N`-sequence DTW (`main.tex:68`). -/
def multiSeqDTWCells (N T : ℕ) : ℕ :=
  T ^ N

/-- Per-iteration DP cell count `N * T ^ 2` of pairwise DTW averaging (`main.tex:75`). -/
def pairwiseDTWCells (N T : ℕ) : ℕ :=
  N * T ^ 2

/-- Kernel-tap evaluations `N * T ^ 2` of ideal-sinc warping (Equation (8), `main.tex:211`). -/
def idealSincTapEvals (N T : ℕ) : ℕ :=
  N * T ^ 2

/-- Kernel-tap evaluations `(2 * W + 1) * N * T` of windowed-sinc warping (Equation (9),
`main.tex:215-219`). -/
def windowedSincTapEvals (W N T : ℕ) : ℕ :=
  (2 * W + 1) * N * T

/-- Scalar multiplications `N * K * T` in Equation (12) (`main.tex:275-278, 303`). -/
def backwardMatMulMuls (N T K : ℕ) : ℕ :=
  N * K * T

/-- Scalar parameter entries `N * K` updated per Adam step (`main.tex:301`). -/
def adamParamCount (N K : ℕ) : ℕ :=
  N * K

/-- Total dominant per-iteration arithmetic work of TTW (`main.tex:269-303`). -/
def ttwSingleIterOps (W N T K : ℕ) : ℕ :=
  2 * N * K * T + (4 * W + 3) * N * T + N * K

/-- Total arithmetic work of `I` TTW iterations (`main.tex:303`: `𝒪(I K N T)`). -/
def ttwTotalOps (I W N T K : ℕ) : ℕ :=
  I * ttwSingleIterOps W N T K

/-- Working scalar storage of TTW (`main.tex:303`: `𝒪(K N T)`). -/
def ttwSpaceWords (N T K : ℕ) : ℕ :=
  K * N * T + 3 * N * T + T * K + 3 * N * K

/-! ### 3. Section 3.4 Theorems: DST Smoothness, Boundary Conditions, and Monotonicity -/

/-- The continuous-time DST warping curve `dstContCurve T a` interpolates the discrete DST
warping `dstWarp a` at every 1-based sample coordinate `sampleCoord t` (`main.tex:249-253`). -/
theorem dstContCurve_eval_sampleCoord {T K : ℕ} (a : Fin K → ℝ) (t : Fin T) :
    dstContCurve T a (sampleCoord t) = dstWarp a t := by
  unfold dstContCurve dstWarp dstBasisEntry
  rw [sampleCoord_val]
  simp only [add_sub_cancel_right]

/-- **$C^\infty$ smoothness of the DST warping curve (`main.tex:248-255`)**:
the continuous-time DST parameterization is $C^n$ smooth on `ℝ` for every smoothness order `n`. -/
theorem contDiff_dstContCurve (T : ℕ) {K : ℕ} {n : ℕ∞ω} (a : Fin K → ℝ) :
    ContDiff ℝ n (dstContCurve T a) := by
  unfold dstContCurve
  fun_prop

/-- **Left boundary condition of Equation (11) (`main.tex:252, 260`)**:
`dstWarp a` always evaluates to `1` at the first sample `t = 1` (`⟨0, _⟩`). -/
theorem dstWarp_first {T K : ℕ} [NeZero T] (a : Fin K → ℝ) :
    dstWarp a ⟨0, NeZero.pos T⟩ = 1 := by
  unfold dstWarp dstBasisEntry
  rw [sampleCoord_zero]
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, Finset.sum_const_zero, add_zero]

/-- **Right boundary condition of Equation (11) (`main.tex:252, 260`)**:
for any signal length `T ≥ 2`, `dstWarp a` evaluates to `T` at the final sample `t = T`. -/
theorem dstWarp_last {T K : ℕ} [NeZero T] (hT : 2 ≤ T) (a : Fin K → ℝ) :
    dstWarp a ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩ = (T : ℝ) := by
  unfold dstWarp dstBasisEntry
  rw [sampleCoord_val]
  have hT1 : 1 ≤ T := by omega
  have hcast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
    simpa only [Nat.cast_one] using Nat.cast_sub hT1
  have hne : (T : ℝ) - 1 ≠ 0 := by
    have hgt : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  simp only [hcast, sub_add_cancel]
  have hsum : ∑ k : Fin K,
      a k * Real.sin (Real.pi * ((k.val : ℝ) + 1) * ((T : ℝ) - 1) / ((T : ℝ) - 1)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [mul_div_cancel_right₀ _ hne]
    have harg : Real.pi * ((k.val : ℝ) + 1) = (((k.val : ℤ) + 1 : ℤ) : ℝ) * Real.pi := by
      push_cast
      ring
    rw [harg, Real.sin_int_mul_pi, mul_zero]
  rw [hsum, add_zero]

/-- **Equation (11) satisfies the DTW boundary conditions (`main.tex:260`)**:
for every `T ≥ 2` and every DST coefficient vector `a : Fin K → ℝ`, `dstWarp a` satisfies
`τ[1] = 1` and `τ[T] = T`. -/
theorem satisfiesBoundaryConditions_dstWarp {T K : ℕ} [NeZero T] (hT : 2 ≤ T)
    (a : Fin K → ℝ) :
    SatisfiesBoundaryConditions (dstWarp (T := T) a) :=
  ⟨dstWarp_first a, dstWarp_last hT a⟩

/-- Adjacent-difference characterization of `IsMonotoneWarp` (`main.tex:257`:
`∀ t ∈ {2, ..., T}, Δτ_n[t] ≥ 0`). -/
theorem isMonotoneWarp_iff_adj_nonneg {T : ℕ} (τ : WarpingFunction T) :
    IsMonotoneWarp τ ↔
      ∀ (t : ℕ) (ht : t + 1 < T),
        0 ≤ τ ⟨t + 1, ht⟩ - τ ⟨t, Nat.lt_of_succ_lt ht⟩ := by
  unfold IsMonotoneWarp
  constructor
  · intro hmono t ht
    exact sub_nonneg.mpr (hmono (Fin.le_def.mpr (Nat.le_succ t)))
  · intro hadj i j hij
    rw [Fin.le_def] at hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    have hstep : ∀ k : ℕ, (hk : i.val + k < T) → τ i ≤ τ ⟨i.val + k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro _
        exact le_rfl
      | succ k ih =>
        intro hk
        have hk' : i.val + k < T := Nat.lt_of_succ_lt hk
        exact (ih hk').trans (sub_nonneg.mp (hadj (i.val + k) hk))
    have hj : j = ⟨i.val + d, hd ▸ j.isLt⟩ := Fin.ext hd
    rw [hj]
    exact hstep d (hd ▸ j.isLt)

/-- **Small-coefficient strict monotonicity of Equation (11) (`main.tex:252-261`)**:
whenever `∑_{k=1}^K |a_k^n| < 1 / 2`, `dstWarp a` is strictly monotonically increasing. -/
theorem isStrictMonotoneWarp_dstWarp_of_l1_lt {T K : ℕ} {a : Fin K → ℝ}
    (ha : ∑ k : Fin K, |a k| < (1 / 2 : ℝ)) :
    IsStrictMonotoneWarp (dstWarp (T := T) a) := by
  have hadj : ∀ (t : ℕ) (ht : t + 1 < T),
      dstWarp a ⟨t, Nat.lt_of_succ_lt ht⟩ < dstWarp a ⟨t + 1, ht⟩ := by
    intro t ht
    have hdiff : dstWarp a ⟨t + 1, ht⟩ - dstWarp a ⟨t, Nat.lt_of_succ_lt ht⟩ =
        1 + ∑ k : Fin K, a k *
          (dstBasisEntry T ⟨t + 1, ht⟩ k.val -
            dstBasisEntry T ⟨t, Nat.lt_of_succ_lt ht⟩ k.val) := by
      unfold dstWarp
      rw [sampleCoord_val, sampleCoord_val]
      push_cast
      have hrearr :
          (t : ℝ) + 1 + 1 + (∑ k : Fin K, a k * dstBasisEntry T ⟨t + 1, ht⟩ k.val) -
            ((t : ℝ) + 1 + ∑ k : Fin K, a k * dstBasisEntry T ⟨t, Nat.lt_of_succ_lt ht⟩ k.val) =
          1 + ((∑ k : Fin K, a k * dstBasisEntry T ⟨t + 1, ht⟩ k.val) -
            ∑ k : Fin K, a k * dstBasisEntry T ⟨t, Nat.lt_of_succ_lt ht⟩ k.val) := by
        ring
      rw [hrearr, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have habs : |∑ k : Fin K, a k *
          (dstBasisEntry T ⟨t + 1, ht⟩ k.val -
            dstBasisEntry T ⟨t, Nat.lt_of_succ_lt ht⟩ k.val)| < 1 := by
      calc |∑ k : Fin K, a k *
              (dstBasisEntry T ⟨t + 1, ht⟩ k.val -
                dstBasisEntry T ⟨t, Nat.lt_of_succ_lt ht⟩ k.val)|
          ≤ ∑ k : Fin K, |a k *
              (dstBasisEntry T ⟨t + 1, ht⟩ k.val -
                dstBasisEntry T ⟨t, Nat.lt_of_succ_lt ht⟩ k.val)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin K, |a k| * 2 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            unfold dstBasisEntry
            calc |Real.sin _ - Real.sin _|
                ≤ |Real.sin _| + |Real.sin _| := abs_sub _ _
              _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
              _ = 2 := by norm_num
        _ = 2 * ∑ k : Fin K, |a k| := by
            rw [← Finset.sum_mul, mul_comm]
        _ < 2 * (1 / 2 : ℝ) := by linarith
        _ = 1 := by norm_num
    have hpos : 0 < dstWarp a ⟨t + 1, ht⟩ - dstWarp a ⟨t, Nat.lt_of_succ_lt ht⟩ := by
      rw [hdiff]
      linarith [(abs_lt.mp habs).1]
    linarith
  intro i j hij
  rw [Fin.lt_def] at hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
  have hstep : ∀ k : ℕ, (hk : i.val + 1 + k < T) → dstWarp a i < dstWarp a ⟨i.val + 1 + k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact hadj i.val hk
    | succ k ih =>
      intro hk
      have hk' : i.val + 1 + k < T := Nat.lt_of_succ_lt hk
      exact (ih hk').trans (hadj (i.val + 1 + k) hk)
  have heq : j = ⟨i.val + 1 + d, by omega⟩ := Fin.ext (by omega)
  rw [heq]
  exact hstep d (by omega)

/-- On the open `ℓ₁` ball `∑_k |a_k^n| < 1 / 2` with `T ≥ 2`, `dstWarp a` satisfies all
DTW warping constraints (monotonicity and both boundary conditions) without clamping. -/
theorem satisfiesDTWConstraints_dstWarp_of_l1_lt {T K : ℕ} [NeZero T] (hT : 2 ≤ T)
    {a : Fin K → ℝ} (ha : ∑ k : Fin K, |a k| < (1 / 2 : ℝ)) :
    SatisfiesDTWConstraints (dstWarp (T := T) a) :=
  ⟨(isStrictMonotoneWarp_dstWarp_of_l1_lt ha).monotone,
    satisfiesBoundaryConditions_dstWarp hT a⟩

@[simp]
theorem enforceMonotonicity_zero {T : ℕ} (τ : WarpingFunction T) (h0 : 0 < T) :
    enforceMonotonicity τ ⟨0, h0⟩ = τ ⟨0, h0⟩ := by
  rfl

/-- Exact sequential traversal recurrence of `main.tex:257`: if `Δτ[t + 1] < 0` relative
to the updated previous sample, set `τ[t + 1]` to `τ[t]`; otherwise keep `τ[t + 1]`. -/
theorem enforceMonotonicity_succ_ite {T : ℕ} (τ : WarpingFunction T) {t : ℕ}
    (ht : t + 1 < T) :
    enforceMonotonicity τ ⟨t + 1, ht⟩ =
      if τ ⟨t + 1, ht⟩ - enforceMonotonicity τ ⟨t, Nat.lt_of_succ_lt ht⟩ < 0 then
        enforceMonotonicity τ ⟨t, Nat.lt_of_succ_lt ht⟩
      else
        τ ⟨t + 1, ht⟩ := by
  change max (enforceMonotonicity τ ⟨t, Nat.lt_of_succ_lt ht⟩) (τ ⟨t + 1, ht⟩) = _
  by_cases hlt : τ ⟨t + 1, ht⟩ - enforceMonotonicity τ ⟨t, Nat.lt_of_succ_lt ht⟩ < 0
  · have hle : τ ⟨t + 1, ht⟩ ≤ enforceMonotonicity τ ⟨t, Nat.lt_of_succ_lt ht⟩ := by linarith
    simp only [hlt, ↓reduceIte, max_eq_left hle]
  · have hle : enforceMonotonicity τ ⟨t, Nat.lt_of_succ_lt ht⟩ ≤ τ ⟨t + 1, ht⟩ := by linarith
    simp only [hlt, ↓reduceIte, max_eq_right hle]

/-- `enforceMonotonicity τ` is unconditionally monotonically nondecreasing (`main.tex:257`). -/
theorem isMonotoneWarp_enforceMonotonicity {T : ℕ} (τ : WarpingFunction T) :
    IsMonotoneWarp (enforceMonotonicity τ) := by
  rw [isMonotoneWarp_iff_adj_nonneg]
  intro t ht
  change 0 ≤ max (enforceMonotonicity τ ⟨t, Nat.lt_of_succ_lt ht⟩) (τ ⟨t + 1, ht⟩) -
    enforceMonotonicity τ ⟨t, Nat.lt_of_succ_lt ht⟩
  linarith [le_max_left (enforceMonotonicity τ ⟨t, Nat.lt_of_succ_lt ht⟩) (τ ⟨t + 1, ht⟩)]

/-- `enforceMonotonicity τ` pointwise dominates `τ`. -/
theorem le_enforceMonotonicity {T : ℕ} (τ : WarpingFunction T) (t : Fin T) :
    τ t ≤ enforceMonotonicity τ t := by
  rcases t with ⟨i, hi⟩
  induction i with
  | zero => exact le_rfl
  | succ i _ => exact le_max_right _ _

/-- `enforceMonotonicity τ` is the pointwise least monotone warping function dominating `τ`. -/
theorem enforceMonotonicity_le_of_monotone {T : ℕ} {τ σ : WarpingFunction T}
    (hσ : IsMonotoneWarp σ) (hτσ : ∀ t, τ t ≤ σ t) (t : Fin T) :
    enforceMonotonicity τ t ≤ σ t := by
  rcases t with ⟨i, hi⟩
  induction i with
  | zero => exact hτσ ⟨0, hi⟩
  | succ i ih =>
    change max (prefixMaxScan τ i (Nat.lt_of_succ_lt hi)) (τ ⟨i + 1, hi⟩) ≤ σ ⟨i + 1, hi⟩
    refine max_le ?_ (hτσ ⟨i + 1, hi⟩)
    exact (ih (Nat.lt_of_succ_lt hi)).trans (hσ (Fin.le_def.mpr (Nat.le_succ i)))

/-- `enforceMonotonicity` fixes every already-monotone warping function. -/
theorem enforceMonotonicity_eq_self_of_monotone {T : ℕ} {τ : WarpingFunction T}
    (hτ : IsMonotoneWarp τ) :
    enforceMonotonicity τ = τ := by
  ext t
  exact le_antisymm
    (enforceMonotonicity_le_of_monotone hτ (fun _ ↦ le_rfl) t)
    (le_enforceMonotonicity τ t)

/-- `enforceMonotonicity` is idempotent. -/
@[simp]
theorem enforceMonotonicity_idem {T : ℕ} (τ : WarpingFunction T) :
    enforceMonotonicity (enforceMonotonicity τ) = enforceMonotonicity τ :=
  enforceMonotonicity_eq_self_of_monotone (isMonotoneWarp_enforceMonotonicity τ)

/-- **Necessary and sufficient condition for post-monotonicity boundary preservation
(`main.tex:257-261`)**: when `τ` satisfies `τ[1] = 1` and `τ[T] = T`, the projected
warping `enforceMonotonicity τ` satisfies `SatisfiesBoundaryConditions` if and only if
`τ[s] ≤ T` for every `s : Fin T`. -/
theorem satisfiesBoundaryConditions_enforceMonotonicity_iff {T : ℕ} [NeZero T]
    {τ : WarpingFunction T} (hb : SatisfiesBoundaryConditions τ) :
    SatisfiesBoundaryConditions (enforceMonotonicity τ) ↔ ∀ s : Fin T, τ s ≤ (T : ℝ) := by
  let last : Fin T := ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩
  constructor
  · rintro ⟨_, hlast⟩ s
    have hle_last : s ≤ last := Fin.le_def.mpr (Nat.le_sub_one_of_lt s.isLt)
    calc τ s ≤ enforceMonotonicity τ s := le_enforceMonotonicity τ s
      _ ≤ enforceMonotonicity τ last := isMonotoneWarp_enforceMonotonicity τ hle_last
      _ = (T : ℝ) := hlast
  · intro hub
    refine ⟨hb.1, ?_⟩
    have hconst : IsMonotoneWarp (fun _ : Fin T ↦ (T : ℝ)) := fun _ _ _ ↦ le_rfl
    exact le_antisymm
      (enforceMonotonicity_le_of_monotone hconst hub last)
      (hb.2 ▸ le_enforceMonotonicity τ last)

/-- **Source-note counterexample on post-clamping right boundary (`main.tex:257-261, 269`)**:
for `N = 1, T = 3, K = 1` and DST coefficient `a₁ = 2`, Equation (11) satisfies
`τ[1] = 1` and `τ[3] = 3`, yet `τ[2] = 4 > 3`, so the forward-pass warping
`ttwForwardWarps A 0` has final endpoint `4 ≠ 3` and violates `SatisfiesBoundaryConditions`. -/
theorem ttwForwardWarps_right_boundary_counterexample :
    let A : TTWParams 1 1 := Matrix.of fun _ _ ↦ (2 : ℝ)
    SatisfiesBoundaryConditions (dstWarp (T := 3) (A 0)) ∧
      ttwForwardWarps (T := 3) A 0 ⟨2, by decide⟩ = 4 ∧
      ¬ SatisfiesBoundaryConditions (ttwForwardWarps (T := 3) A 0) := by
  dsimp only
  let A : TTWParams 1 1 := Matrix.of fun _ _ ↦ (2 : ℝ)
  have hb : SatisfiesBoundaryConditions (dstWarp (T := 3) (A 0)) :=
    satisfiesBoundaryConditions_dstWarp (by decide : 2 ≤ 3) (A 0)
  have hmid : dstWarp (T := 3) (A 0) ⟨1, by decide⟩ = 4 := by
    unfold dstWarp dstBasisEntry
    rw [sampleCoord_val, Fin.sum_univ_one]
    have hA00 : A 0 0 = 2 := rfl
    rw [hA00]
    simp only [Fin.val_zero, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
    have harg : Real.pi * ((0 : ℝ) + 1) * (1 : ℝ) / ((3 : ℝ) - 1) = Real.pi / 2 := by ring
    rw [harg, Real.sin_pi_div_two]
    norm_num
  have hlast3 : dstWarp (T := 3) (A 0) ⟨2, by decide⟩ = 3 := hb.2
  have hfw2 : ttwForwardWarps (T := 3) A 0 ⟨2, by decide⟩ = 4 := by
    change max (max (dstWarp (T := 3) (A 0) ⟨0, by decide⟩)
      (dstWarp (T := 3) (A 0) ⟨1, by decide⟩))
      (dstWarp (T := 3) (A 0) ⟨2, by decide⟩) = 4
    rw [hb.1, hmid, hlast3]
    norm_num
  refine ⟨hb, hfw2, ?_⟩
  rintro ⟨_, hright⟩
  have h34 : (4 : ℝ) = 3 := hfw2.symm.trans hright
  norm_num at h34

/-- **Sharp upper-clamped repair (`main.tex:257-261`)**: for any `T ≥ 2` and any DST
parameter vector `a : Fin K → ℝ` (with zero amplitude restriction),
`enforceMonotonicityClamped (dstWarp a)` satisfies both monotonicity and both endpoint
boundary conditions `τ[1] = 1`, `τ[T] = T` unconditionally. -/
theorem satisfiesDTWConstraints_enforceMonotonicityClamped {T K : ℕ} [NeZero T]
    (hT : 2 ≤ T) (a : Fin K → ℝ) :
    SatisfiesDTWConstraints (enforceMonotonicityClamped (dstWarp (T := T) a)) := by
  have hb := satisfiesBoundaryConditions_dstWarp hT a
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    unfold enforceMonotonicityClamped
    exact min_le_min_left (T : ℝ) (isMonotoneWarp_enforceMonotonicity (dstWarp a) hij)
  · unfold enforceMonotonicityClamped
    rw [enforceMonotonicity_zero, hb.1]
    have h1T : (1 : ℝ) ≤ (T : ℝ) := by
      have h1 : 1 ≤ T := by omega
      exact_mod_cast h1
    exact min_eq_right h1T
  · unfold enforceMonotonicityClamped
    have hge : (T : ℝ) ≤ enforceMonotonicity (dstWarp a)
        ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩ :=
      hb.2 ▸ le_enforceMonotonicity (dstWarp a) _
    exact min_eq_left hge

/-! ### 4. Section 3.5 Theorems: Zero Initialization, Backward Chain Rule, and Complexity -/

/-- At initialization `A = 0` (`main.tex:266`), every forward warping function is the
identity `sampleCoord`. -/
@[simp]
theorem ttwForwardWarps_zero {N T K : ℕ} (n : Fin N) :
    ttwForwardWarps (0 : TTWParams N K) (T := T) n = sampleCoord := by
  have hdst : dstWarp ((0 : TTWParams N K) n) = (sampleCoord : WarpingFunction T) := by
    ext t
    unfold dstWarp
    simp
  unfold ttwForwardWarps
  rw [hdst]
  exact enforceMonotonicity_eq_self_of_monotone monotone_sampleCoord

/-- At initialization `A = 0` (`main.tex:266`), `ttwForwardAligned` leaves all input
signals unchanged for every window half-width `W : ℕ`. -/
@[simp]
theorem ttwForwardAligned_zero {N T K : ℕ} (W : ℕ) (X : Fin N → TimeSeries T) :
    ttwForwardAligned W X (0 : TTWParams N K) = X := by
  ext n t
  unfold ttwForwardAligned
  rw [ttwForwardWarps_zero, windowedSincWarp_sampleCoord]

/-- At initialization `A = 0` (`main.tex:266, 343`), the TTW centroid equals the
conventional sample-by-sample average `centroidSignal X` (`AVG`). -/
@[simp]
theorem ttwForwardCentroid_zero {N T K : ℕ} (W : ℕ) (X : Fin N → TimeSeries T) :
    ttwForwardCentroid W X (0 : TTWParams N K) = centroidSignal X := by
  unfold ttwForwardCentroid
  rw [ttwForwardAligned_zero]

/-- **Equation (14) (`main.tex:296-298`)**: the partial derivative of `dstWarp a t` with
respect to coefficient `a_k^n` equals the `(t, k)`-entry of `dstBasisMatrix T K`. -/
theorem hasDerivAt_dstWarp_coeff {T K : ℕ} (a : Fin K → ℝ) (t : Fin T) (k₀ : Fin K) :
    HasDerivAt (fun s : ℝ ↦ dstWarp (Function.update a k₀ s) t)
      (dstBasisMatrix T K t k₀) (a k₀) := by
  classical
  unfold dstWarp dstBasisMatrix
  simp only [Matrix.of_apply]
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ k : Fin K, Function.update a k₀ s k * dstBasisEntry T t k.val)
      (∑ k : Fin K, (if k = k₀ then (1 : ℝ) else 0) * dstBasisEntry T t k.val) (a k₀) := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    by_cases hk : k = k₀
    · subst hk
      simpa only [Function.update_self, ↓reduceIte, id_eq] using
        (hasDerivAt_id (a k)).mul_const (dstBasisEntry T t k.val)
    · have hconst : (fun s : ℝ ↦ Function.update a k₀ s k * dstBasisEntry T t k.val) =
          fun _ ↦ a k * dstBasisEntry T t k.val := by
        ext s
        rw [Function.update_of_ne hk]
      simp only [hconst, hk, ↓reduceIte, zero_mul]
      exact hasDerivAt_const (a k₀) _
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
    hsum.const_add (sampleCoord t)

/-- **Warping-coordinate gradient formula (`main.tex:283-286`)**: at any non-integer
warping value `𝒯 n₀ t₀ ≠ ⌊𝒯 n₀ t₀⌋` (`N > 0`), the partial derivative of within-group MSE
with respect to `τ_{n₀}[t₀]` equals `(gradLossWrtWarpMatrix W X 𝒯) n₀ t₀`. -/
theorem hasDerivAt_withinGroupMSE_wrt_warp {N T : ℕ} (hN : 0 < N) (W : ℕ)
    (X : Fin N → TimeSeries T) (𝒯 : Fin N → WarpingFunction T)
    (n₀ : Fin N) (t₀ : Fin T) (hni : 𝒯 n₀ t₀ ≠ (⌊𝒯 n₀ t₀⌋ : ℝ)) :
    HasDerivAt
      (fun u : ℝ ↦
        withinGroupMSE (fun n ↦
          windowedSincWarp W (X n) (Function.update 𝒯 n₀ (Function.update (𝒯 n₀) t₀ u) n)))
      (gradLossWrtWarpMatrix W X 𝒯 n₀ t₀) (𝒯 n₀ t₀) := by
  classical
  let f : ℝ → Fin N → TimeSeries T := fun u n t ↦
    windowedSincWarp W (X n) (Function.update 𝒯 n₀ (Function.update (𝒯 n₀) t₀ u) n) t
  let f' : Fin N → TimeSeries T := fun n t ↦
    if n = n₀ ∧ t = t₀ then windowedSincEvalDeriv W (X n₀) (𝒯 n₀ t₀) else 0
  have hf : ∀ (n : Fin N) (t : Fin T), HasDerivAt (fun u ↦ f u n t) (f' n t) (𝒯 n₀ t₀) := by
    intro n t
    by_cases hn : n = n₀
    · subst hn
      by_cases ht : t = t₀
      · subst ht
        have heq : (fun u : ℝ ↦ f u n t) = fun u ↦ windowedSincEval W (X n) u := by
          ext u
          dsimp only [f]
          rw [windowedSincWarp_apply, Function.update_self, Function.update_self]
        rw [heq]
        simp only [f', and_self, ↓reduceIte]
        exact hasDerivAt_windowedSincEval_of_ne_floor W (X n) hni
      · have hconst : (fun u : ℝ ↦ f u n t) = fun _ ↦ windowedSincWarp W (X n) (𝒯 n) t := by
          ext u
          dsimp only [f]
          rw [windowedSincWarp_apply, windowedSincWarp_apply, Function.update_self,
            Function.update_of_ne ht]
        rw [hconst]
        simp only [f', ht, and_false, ↓reduceIte]
        exact hasDerivAt_const _ _
    · have hconst : (fun u : ℝ ↦ f u n t) = fun _ ↦ windowedSincWarp W (X n) (𝒯 n) t := by
        ext u
        dsimp only [f]
        rw [Function.update_of_ne hn]
      rw [hconst]
      simp only [f', hn, false_and, ↓reduceIte]
      exact hasDerivAt_const _ _
  have hcomp := hasDerivAt_withinGroupMSE_comp hN hf
  have hf0 : f (𝒯 n₀ t₀) = fun n ↦ windowedSincWarp W (X n) (𝒯 n) := by
    ext n t
    by_cases hn : n = n₀
    · subst hn
      simp [f, Function.update_self]
    · simp [f, Function.update_of_ne hn]
  convert hcomp using 1
  rw [hf0]
  unfold gradLossWrtWarpMatrix
  simp only [Matrix.of_apply, f', mul_ite, mul_zero]
  have hinner : ∀ n : Fin N,
      (∑ t : Fin T, if n = n₀ ∧ t = t₀ then
        2 / ((N : ℝ) * (T : ℝ)) *
          (windowedSincWarp W (X n) (𝒯 n) t -
            centroidSignal (fun m ↦ windowedSincWarp W (X m) (𝒯 m)) t) *
          windowedSincEvalDeriv W (X n₀) (𝒯 n₀ t₀)
      else 0) =
      if n = n₀ then
        2 / ((N : ℝ) * (T : ℝ)) *
          (windowedSincWarp W (X n₀) (𝒯 n₀) t₀ -
            centroidSignal (fun m ↦ windowedSincWarp W (X m) (𝒯 m)) t₀) *
          windowedSincEvalDeriv W (X n₀) (𝒯 n₀ t₀)
      else 0 := by
    intro n
    by_cases hn : n = n₀
    · subst hn
      simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [hn, false_and, ↓reduceIte, Finset.sum_const_zero]
  simp_rw [hinner]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Equation (12) unconditional matrix chain rule for ideal-sinc TTW
(`main.tex:275-299`)**: for every parameter matrix `A : TTWParams N K` (`N > 0`) and every
entry `(n₀, k₀)`, the partial derivative of `ttwIdealLoss X` with respect to `A_{n₀, k₀}`
equals `(ttwIdealBackwardGrad K X (fun n ↦ dstWarp (A n))) n₀ k₀`. -/
theorem hasDerivAt_ttwIdealLoss_param {N T K : ℕ} (hN : 0 < N)
    (X : Fin N → TimeSeries T) (A : TTWParams N K) (n₀ : Fin N) (k₀ : Fin K) :
    HasDerivAt
      (fun s : ℝ ↦ ttwIdealLoss X (Function.update A n₀ (Function.update (A n₀) k₀ s)))
      (ttwIdealBackwardGrad K X (fun n ↦ dstWarp (A n)) n₀ k₀) (A n₀ k₀) := by
  classical
  have hrow_self : ∀ s : ℝ,
      Function.update (A : Fin N → Fin K → ℝ) n₀ (Function.update (A n₀) k₀ s) n₀ =
        Function.update (A n₀) k₀ s :=
    fun s ↦ Function.update_self n₀ (Function.update (A n₀) k₀ s) (A : Fin N → Fin K → ℝ)
  have hrow_ne : ∀ (s : ℝ) {n : Fin N}, n ≠ n₀ →
      Function.update (A : Fin N → Fin K → ℝ) n₀ (Function.update (A n₀) k₀ s) n = A n :=
    fun s _ hn ↦ Function.update_of_ne hn (Function.update (A n₀) k₀ s) (A : Fin N → Fin K → ℝ)
  let f : ℝ → Fin N → TimeSeries T := fun s n ↦
    idealSincWarp (X n)
      (dstWarp (Function.update (A : Fin N → Fin K → ℝ) n₀ (Function.update (A n₀) k₀ s) n))
  let f' : Fin N → TimeSeries T := fun n t ↦
    if n = n₀ then
      idealSincWarpDeriv (X n₀) (dstWarp (A n₀) t) * dstBasisMatrix T K t k₀
    else 0
  have hf : ∀ (n : Fin N) (t : Fin T), HasDerivAt (fun s ↦ f s n t) (f' n t) (A n₀ k₀) := by
    intro n t
    by_cases hn : n = n₀
    · subst hn
      have heq : (fun s : ℝ ↦ f s n t) = fun s ↦
          ∑ m : Fin T, X n m * sincKernel (dstWarp (Function.update (A n) k₀ s) t -
            sampleCoord m) := by
        ext s
        dsimp only [f]
        rw [hrow_self s, idealSincWarp_apply]
      rw [heq]
      simp only [f', ↓reduceIte]
      have hupd0 : Function.update (A n) k₀ (A n k₀) = A n :=
        Function.update_eq_self k₀ (A n)
      have h1 := hasDerivAt_idealSincWarp_eval (X n)
        (dstWarp (Function.update (A n) k₀ (A n k₀)) t)
      have h2 := hasDerivAt_dstWarp_coeff (A n) t k₀
      have h12 := h1.comp (A n k₀) h2
      rwa [hupd0] at h12
    · have hconst : (fun s : ℝ ↦ f s n t) = fun _ ↦ idealSincWarp (X n) (dstWarp (A n)) t := by
        ext s
        dsimp only [f]
        rw [hrow_ne s hn]
      rw [hconst]
      simp only [f', hn, ↓reduceIte]
      exact hasDerivAt_const _ _
  have hcomp := hasDerivAt_withinGroupMSE_comp hN hf
  have hf0 : f (A n₀ k₀) = fun n ↦ idealSincWarp (X n) (dstWarp (A n)) := by
    ext n t
    by_cases hn : n = n₀
    · subst hn
      dsimp only [f]
      rw [hrow_self (A n k₀), Function.update_eq_self k₀ (A n)]
    · dsimp only [f]
      rw [hrow_ne (A n₀ k₀) hn]
  have hgrad_eq : (∑ n : Fin N, ∑ t : Fin T,
      (2 / ((N : ℝ) * (T : ℝ))) * (f (A n₀ k₀) n t - centroidSignal (f (A n₀ k₀)) t) *
        f' n t) =
      ttwIdealBackwardGrad K X (fun n ↦ dstWarp (A n)) n₀ k₀ := by
    rw [hf0, Finset.sum_comm]
    unfold ttwIdealBackwardGrad gradIdealLossWrtWarpMatrix
    simp only [Matrix.mul_apply, Matrix.of_apply, f', mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc]
  rwa [hgrad_eq] at hcomp

/-- **Equation (12) exact matrix chain rule for full TTW forward loss (`main.tex:269-299`)**:
for any parameter matrix `A : TTWParams N K` (`N > 0`) such that `dstWarp (A n₀)` is
strictly monotone and non-integer at every active basis coordinate `t` where
`dstBasisMatrix T K t k₀ ≠ 0`, the partial derivative of `ttwForwardLoss W X` (including
both `enforceMonotonicity` and floor-windowed Equation (9)) equals the `(n₀, k₀)`-entry
of the matrix product `ttwBackwardGrad W K X (ttwForwardWarps A)`. -/
theorem hasDerivAt_ttwForwardLoss_param {N T K : ℕ} (hN : 0 < N) (W : ℕ)
    (X : Fin N → TimeSeries T) (A : TTWParams N K) (n₀ : Fin N) (k₀ : Fin K)
    (hstrict : IsStrictMonotoneWarp (dstWarp (T := T) (A n₀)))
    (hni : ∀ t : Fin T, dstBasisMatrix T K t k₀ ≠ 0 →
      dstWarp (T := T) (A n₀) t ≠ (⌊dstWarp (T := T) (A n₀) t⌋ : ℝ)) :
    HasDerivAt
      (fun s : ℝ ↦ ttwForwardLoss W X (Function.update A n₀ (Function.update (A n₀) k₀ s)))
      (ttwBackwardGrad W K X (ttwForwardWarps A) n₀ k₀) (A n₀ k₀) := by
  classical
  have hrow_self : ∀ s : ℝ,
      Function.update (A : Fin N → Fin K → ℝ) n₀ (Function.update (A n₀) k₀ s) n₀ =
        Function.update (A n₀) k₀ s :=
    fun s ↦ Function.update_self n₀ (Function.update (A n₀) k₀ s) (A : Fin N → Fin K → ℝ)
  have hrow_ne : ∀ (s : ℝ) {n : Fin N}, n ≠ n₀ →
      Function.update (A : Fin N → Fin K → ℝ) n₀ (Function.update (A n₀) k₀ s) n = A n :=
    fun s _ hn ↦ Function.update_of_ne hn (Function.update (A n₀) k₀ s) (A : Fin N → Fin K → ℝ)
  -- Step 1: On a neighborhood `U ∈ 𝓝 (A n₀ k₀)`, `dstWarp` stays strictly monotone,
  -- so `enforceMonotonicity` is locally the identity on row `n₀`.
  let pairs := (Finset.univ : Finset (Fin T × Fin T)).filter fun ij ↦ ij.1 < ij.2
  have hU_mem : (⋂ ij ∈ pairs,
      {s : ℝ | dstWarp (T := T) (Function.update (A n₀) k₀ s) ij.1 <
        dstWarp (T := T) (Function.update (A n₀) k₀ s) ij.2}) ∈ 𝓝 (A n₀ k₀) := by
    rw [Filter.biInter_finset_mem]
    intro ij hij
    rw [Finset.mem_filter] at hij
    have hcont1 : Continuous fun s : ℝ ↦
        dstWarp (T := T) (Function.update (A n₀) k₀ s) ij.1 :=
      continuous_iff_continuousAt.mpr fun s ↦ by
        simpa using (hasDerivAt_dstWarp_coeff (Function.update (A n₀) k₀ s) ij.1 k₀).continuousAt
    have hcont2 : Continuous fun s : ℝ ↦
        dstWarp (T := T) (Function.update (A n₀) k₀ s) ij.2 :=
      continuous_iff_continuousAt.mpr fun s ↦ by
        simpa using (hasDerivAt_dstWarp_coeff (Function.update (A n₀) k₀ s) ij.2 k₀).continuousAt
    exact (isOpen_lt hcont1 hcont2).mem_nhds (by simpa using hstrict hij.2)
  -- Step 2: Differentiate the unclamped windowed loss at `A n₀ k₀`.
  let f : ℝ → Fin N → TimeSeries T := fun s n ↦
    if n = n₀ then
      windowedSincWarp W (X n₀) (dstWarp (Function.update (A n₀) k₀ s))
    else
      ttwForwardAligned W X A n
  let f' : Fin N → TimeSeries T := fun n t ↦
    if n = n₀ then
      windowedSincEvalDeriv W (X n₀) (dstWarp (A n₀) t) * dstBasisMatrix T K t k₀
    else 0
  have hf : ∀ (n : Fin N) (t : Fin T), HasDerivAt (fun s ↦ f s n t) (f' n t) (A n₀ k₀) := by
    intro n t
    by_cases hn : n = n₀
    · subst hn
      have heq_f : (fun s : ℝ ↦ f s n t) = fun s ↦
          windowedSincEval W (X n) (dstWarp (Function.update (A n) k₀ s) t) := by
        ext s
        simp only [f, ↓reduceIte, windowedSincWarp_apply]
      rw [heq_f]
      simp only [f', ↓reduceIte]
      by_cases hbasis : dstBasisMatrix T K t k₀ = 0
      · have hconst : (fun s : ℝ ↦
            windowedSincEval W (X n) (dstWarp (Function.update (A n) k₀ s) t)) =
            fun _ ↦ windowedSincEval W (X n) (dstWarp (A n) t) := by
          ext s
          congr 1
          unfold dstWarp
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : k = k₀
          · subst hk
            have hb0 : dstBasisEntry T t k.val = 0 := by
              simpa only [dstBasisMatrix, Matrix.of_apply] using hbasis
            rw [hb0, mul_zero, mul_zero]
          · rw [Function.update_of_ne hk]
        rw [hconst, hbasis, mul_zero]
        exact hasDerivAt_const _ _
      · have hupd0 : Function.update (A n) k₀ (A n k₀) = A n :=
          Function.update_eq_self k₀ (A n)
        have hni' : dstWarp (T := T) (Function.update (A n) k₀ (A n k₀)) t ≠
            (⌊dstWarp (T := T) (Function.update (A n) k₀ (A n k₀)) t⌋ : ℝ) := by
          rw [hupd0]
          exact hni t hbasis
        have h1 := hasDerivAt_windowedSincEval_of_ne_floor W (X n) hni'
        have h2 := hasDerivAt_dstWarp_coeff (A n) t k₀
        have h12 := h1.comp (A n k₀) h2
        rwa [hupd0] at h12
    · simp only [f, f', hn, ↓reduceIte]
      exact hasDerivAt_const _ _
  have hcomp := hasDerivAt_withinGroupMSE_comp hN hf
  have hfw_n0 : ttwForwardWarps A n₀ = dstWarp (A n₀) :=
    enforceMonotonicity_eq_self_of_monotone hstrict.monotone
  have hf0 : f (A n₀ k₀) = ttwForwardAligned W X A := by
    ext n t
    by_cases hn : n = n₀
    · subst hn
      simp [f, ttwForwardAligned, hfw_n0]
    · simp [f, hn]
  have hgrad_eq : (∑ n : Fin N, ∑ t : Fin T,
      (2 / ((N : ℝ) * (T : ℝ))) * (f (A n₀ k₀) n t - centroidSignal (f (A n₀ k₀)) t) *
        f' n t) =
      ttwBackwardGrad W K X (ttwForwardWarps A) n₀ k₀ := by
    rw [hf0, Finset.sum_comm]
    unfold ttwBackwardGrad gradLossWrtWarpMatrix ttwForwardAligned
    simp only [Matrix.mul_apply, Matrix.of_apply, f', mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hfw_n0, mul_assoc]
  rw [hgrad_eq] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hU_mem] with s hs
  unfold ttwForwardLoss
  congr 1
  ext n t
  by_cases hn : n = n₀
  · subst hn
    have hsm : StrictMono (dstWarp (T := T) (Function.update (A n) k₀ s)) := by
      intro i j hij
      have hmem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      exact (Set.mem_iInter₂.mp hs) (i, j) hmem
    dsimp only [f, ttwForwardAligned, ttwForwardWarps]
    simp only [↓reduceIte]
    change windowedSincWarp W (X n)
      (enforceMonotonicity
        (dstWarp (Function.update (A : Fin N → Fin K → ℝ) n (Function.update (A n) k₀ s) n))) t = _
    rw [hrow_self s, enforceMonotonicity_eq_self_of_monotone hsm.monotone]
  · dsimp only [f, ttwForwardAligned, ttwForwardWarps]
    simp only [hn, ↓reduceIte]
    rw [hrow_ne s hn]

/-- **Stationarity and Adam fixed point on synchronized inputs (`main.tex:266-302`)**:
when all input time-series equal a common signal `x₀`, zero initialization achieves
`ttwForwardLoss = 0`, zero backward gradient `ttwBackwardGrad = 0`, and `ttwStep` keeps
parameters fixed at `0`. -/
theorem ttwStep_fixedPoint_of_synchronized {N T K : ℕ} (hN : 0 < N) (W : ℕ)
    (cfg : AdamConfig) (x₀ : TimeSeries T) :
    let X : Fin N → TimeSeries T := fun _ ↦ x₀
    ttwForwardLoss W X (0 : TTWParams N K) = 0 ∧
      ttwBackwardGrad W K X (ttwForwardWarps (0 : TTWParams N K)) = 0 ∧
      (ttwStep W cfg X (initAdamState N K)).params = 0 := by
  dsimp only
  let X : Fin N → TimeSeries T := fun _ ↦ x₀
  have hcent : centroidSignal X = x₀ := centroidSignal_const hN x₀
  have hloss : ttwForwardLoss W X (0 : TTWParams N K) = 0 := by
    unfold ttwForwardLoss
    rw [ttwForwardAligned_zero]
    exact withinGroupMSE_const hN x₀
  have hgrad : ttwBackwardGrad W K X (ttwForwardWarps (0 : TTWParams N K)) = 0 := by
    have hg0 : gradLossWrtWarpMatrix W X (ttwForwardWarps (0 : TTWParams N K)) = 0 := by
      ext n t
      unfold gradLossWrtWarpMatrix
      have hfw : (fun m : Fin N ↦ windowedSincWarp W (X m)
          (ttwForwardWarps (0 : TTWParams N K) m)) = X :=
        ttwForwardAligned_zero W X
      simp only [Matrix.of_apply, Matrix.zero_apply, hfw, hcent]
      simp [X]
    unfold ttwBackwardGrad
    rw [hg0, Matrix.zero_mul]
  refine ⟨hloss, hgrad, ?_⟩
  unfold ttwStep initAdamState
  dsimp only
  rw [hgrad]
  ext n k
  unfold adamUpdateStep
  simp

/-- **Exponential complexity of exact multi-sequence DTW (`main.tex:40, 68`)**:
for sequence lengths `T ≥ 2`, the `N`-sequence DTW state space `multiSeqDTWCells N T = T ^ N`
is at least `2 ^ N`. -/
theorem two_pow_le_multiSeqDTWCells (N : ℕ) {T : ℕ} (hT : 2 ≤ T) :
    2 ^ N ≤ multiSeqDTWCells N T :=
  Nat.pow_le_pow_left hT N

/-- **Windowed-sinc linear-over-quadratic reduction (`main.tex:211-220`)**:
for `N ≥ 1` and `2 * W + 1 < T` (`T > 21` for `W = 10`), `windowedSincTapEvals W N T`
is strictly smaller than `idealSincTapEvals N T = N * T ^ 2` (and `pairwiseDTWCells N T`). -/
theorem windowedSincTapEvals_lt_idealSincTapEvals {W N T : ℕ} (hN : 0 < N)
    (hWT : 2 * W + 1 < T) :
    windowedSincTapEvals W N T < idealSincTapEvals N T := by
  unfold windowedSincTapEvals idealSincTapEvals
  have hNT : 0 < N * T := Nat.mul_pos hN (Nat.zero_lt_of_lt hWT)
  calc (2 * W + 1) * N * T = (2 * W + 1) * (N * T) := by ring
    _ < T * (N * T) := Nat.mul_lt_mul_of_pos_right hWT hNT
    _ = N * T ^ 2 := by ring

/-- **Linear `𝒪(I K N T)` time and `𝒪(K N T)` space complexity of TTW (`main.tex:70, 303`)**:
`ttwTotalOps` scales linearly with `I` and `N`, is bounded above by
`(4 * W + 6) * (I * K * N * T)` (`46 * I * K * N * T` for `W = 10`), and `ttwSpaceWords`
is sandwiched between `K * N * T` and `8 * (K * N * T)` for `N, T, K ≥ 1`. -/
theorem ttw_time_and_space_complexity_bounds (I W : ℕ) {N T K : ℕ}
    (hN : 1 ≤ N) (hT : 1 ≤ T) (hK : 1 ≤ K) :
    (∀ c : ℕ, ttwTotalOps I W (c * N) T K = c * ttwTotalOps I W N T K) ∧
      ttwTotalOps I W N T K ≤ (4 * W + 6) * (I * K * N * T) ∧
      K * N * T ≤ ttwSpaceWords N T K ∧
      ttwSpaceWords N T K ≤ 8 * (K * N * T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    unfold ttwTotalOps ttwSingleIterOps
    ring
  · unfold ttwTotalOps ttwSingleIterOps
    have h1 : (4 * W + 3) * N * T ≤ (4 * W + 3) * (N * K * T) := by
      have hNT : N * T ≤ N * K * T := by
        calc N * T = N * 1 * T := by ring
          _ ≤ N * K * T := Nat.mul_le_mul_right T (Nat.mul_le_mul_left N hK)
      calc (4 * W + 3) * N * T = (4 * W + 3) * (N * T) := by ring
        _ ≤ (4 * W + 3) * (N * K * T) := Nat.mul_le_mul_left _ hNT
    have h2 : N * K ≤ N * K * T := Nat.le_mul_of_pos_right _ hT
    have hiter : 2 * N * K * T + (4 * W + 3) * N * T + N * K ≤ (4 * W + 6) * (K * N * T) := by
      have hrew : N * K * T = K * N * T := by ring
      linarith
    calc I * (2 * N * K * T + (4 * W + 3) * N * T + N * K)
        ≤ I * ((4 * W + 6) * (K * N * T)) := Nat.mul_le_mul_left I hiter
      _ = (4 * W + 6) * (I * K * N * T) := by ring
  · unfold ttwSpaceWords
    omega
  · unfold ttwSpaceWords
    have hNT : N * T ≤ K * N * T := by
      calc N * T = 1 * N * T := by ring
        _ ≤ K * N * T := Nat.mul_le_mul_right T (Nat.mul_le_mul_right N hK)
    have hTK : T * K ≤ K * N * T := by
      calc T * K = K * 1 * T := by ring
        _ ≤ K * N * T := Nat.mul_le_mul_right T (Nat.mul_le_mul_left K hN)
    have hNK : N * K ≤ K * N * T := by
      calc N * K = K * N * 1 := by ring
        _ ≤ K * N * T := Nat.mul_le_mul_left (K * N) hT
    linarith

/-! ### 5. Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- **Unconditional non-degenerate joint-hypothesis witness**: constructs a concrete
multi-signal dataset (`N = 2, T = 3, K = 1, W = 10`) with distinct non-constant signals
`X 0 ≠ X 1` and nonzero DST parameters `A ≠ 0` simultaneously satisfying all hypotheses of
`hasDerivAt_ttwForwardLoss_param`, `SatisfiesDTWConstraints`, and `ttwForwardLoss > 0`. -/
theorem nonvacuity_ttw_forward_backward_pipeline :
    ∃ (X : Fin 2 → TimeSeries 3) (A : TTWParams 2 1),
      X 0 ≠ X 1 ∧
      A ≠ 0 ∧
      SatisfiesDTWConstraints (dstWarp (T := 3) (A 0)) ∧
      IsStrictMonotoneWarp (dstWarp (T := 3) (A 0)) ∧
      (∀ t : Fin 3, dstBasisMatrix 3 1 t 0 ≠ 0 →
        dstWarp (T := 3) (A 0) t ≠ (⌊dstWarp (T := 3) (A 0) t⌋ : ℝ)) ∧
      0 < ttwForwardLoss ttwWindowRadius X A ∧
      HasDerivAt
        (fun s : ℝ ↦
          ttwForwardLoss ttwWindowRadius X (Function.update A 0 (Function.update (A 0) 0 s)))
        (ttwBackwardGrad ttwWindowRadius 1 X (ttwForwardWarps A) 0 0) (A 0 0) := by
  let X : Fin 2 → TimeSeries 3 := fun n s ↦
    if n = 0 then
      if s.val = 0 then (0 : ℝ) else if s.val = 1 then 2 else 1
    else
      if s.val = 0 then (1 : ℝ) else if s.val = 1 then 0 else 3
  let A : TTWParams 2 1 := Matrix.of fun n _ ↦ if n = 0 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)
  have hXne : X 0 ≠ X 1 := by
    intro h
    have h0 := congrFun h 0
    simp [X] at h0
  have hAne : A ≠ 0 := by
    intro h
    have h00 : A 0 0 = 0 := by rw [h]; rfl
    simp [A] at h00
  have hl1 : ∑ k : Fin 1, |A 0 k| < (1 / 2 : ℝ) := by
    rw [Fin.sum_univ_one]
    simp [A]
    norm_num
  have hstrict : IsStrictMonotoneWarp (dstWarp (T := 3) (A 0)) :=
    isStrictMonotoneWarp_dstWarp_of_l1_lt hl1
  have hdtw : SatisfiesDTWConstraints (dstWarp (T := 3) (A 0)) :=
    satisfiesDTWConstraints_dstWarp_of_l1_lt (by decide : 2 ≤ 3) hl1
  have hni : ∀ t : Fin 3, dstBasisMatrix 3 1 t 0 ≠ 0 →
      dstWarp (T := 3) (A 0) t ≠ (⌊dstWarp (T := 3) (A 0) t⌋ : ℝ) := by
    rintro ⟨_ | _ | _ | k, ht⟩ hbasis
    · exfalso
      apply hbasis
      simp [dstBasisMatrix, dstBasisEntry]
    · have hval : dstWarp (T := 3) (A 0) ⟨1, ht⟩ = (9 / 4 : ℝ) := by
        unfold dstWarp dstBasisEntry
        rw [sampleCoord_val, Fin.sum_univ_one]
        have hA00 : A 0 0 = (1 / 4 : ℝ) := rfl
        rw [hA00]
        simp only [Fin.val_zero, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
        have harg : Real.pi * ((0 : ℝ) + 1) * (1 : ℝ) / ((3 : ℝ) - 1) = Real.pi / 2 := by ring
        rw [harg, Real.sin_pi_div_two]
        norm_num
      rw [hval]
      have hfl : ⌊(9 / 4 : ℝ)⌋ = 2 := by
        rw [Int.floor_eq_iff]
        norm_num
      rw [hfl]
      norm_num
    · exfalso
      apply hbasis
      unfold dstBasisMatrix dstBasisEntry
      simp only [Matrix.of_apply, Fin.val_zero, Nat.cast_zero, Nat.cast_add,
        Nat.cast_one, Nat.cast_ofNat]
      have harg : Real.pi * ((0 : ℝ) + 1) * ((0 : ℝ) + 1 + 1) / ((3 : ℝ) - 1) = Real.pi := by
        ring
      rw [harg, Real.sin_pi]
    · omega
  have hpos_loss : 0 < ttwForwardLoss ttwWindowRadius X A := by
    have hnn_iff := withinGroupMSE_eq_zero_iff (by decide : 0 < 2) (by decide : 0 < 3)
      (ttwForwardAligned ttwWindowRadius X A)
    refine lt_of_le_of_ne hnn_iff.1 (Ne.symm fun hz ↦ ?_)
    have hall := hnn_iff.2.mp hz 0 1
    have h0 := congrFun hall 0
    have hfw0 : ttwForwardWarps (T := 3) A 0 0 = 1 :=
      dstWarp_first (A 0)
    have hfw1 : ttwForwardWarps (T := 3) A 1 0 = 1 :=
      dstWarp_first (A 1)
    unfold ttwForwardAligned at h0
    rw [windowedSincWarp_apply, windowedSincWarp_apply, hfw0, hfw1,
      show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num,
      windowedSincEval_intCast, windowedSincEval_intCast] at h0
    have hs1 : (1 : ℤ) = sampleInt (0 : Fin 3) := (sampleInt_zero (by decide : 0 < 3)).symm
    rw [hs1, extendZero_sampleInt, extendZero_sampleInt] at h0
    simp [X] at h0
  exact ⟨X, A, hXne, hAne, hdtw, hstrict, hni, hpos_loss,
    hasDerivAt_ttwForwardLoss_param (by decide : 0 < 2) ttwWindowRadius X A 0 0 hstrict hni⟩

end Papers.arxiv_1903_09245

end
