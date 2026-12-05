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

public import PaperLib.NumericalAnalysis.Interpolation.SincInterpolation
public import PaperLib.Optimization.DynamicProgramming.DynamicTimeWarping

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.Basic

/-!
# DTW Averaging, Shifted Sinc Kernels, and Nonlinear Sinc Warping (`arXiv:1903.09245`)

This module formalizes the mathematical objects and proves the theorems of Sections 2,
3.1, 3.2, and 3.3 (objective & derivatives) of `arXiv:1903.09245` (`main.tex:94-239,
283-292`, Equations (1)–(10) and (13)) under standard Lean axioms:

* **Section 2 & 3.3 (`main.tex:94-105, 221-239`, Equations (1) and (10))**:
  `TimeSeries`, `dtwDistance`, `dtwAveragingObjective`, `centroidSignal`, and
  `withinGroupMSE`; Bellman path-optimality, symmetry, nonnegativity, and diagonal bounds
  for `dtwDistance`; Fréchet-mean bias–variance optimality of `centroidSignal`; zero-MSE
  characterization; and the variance-cancellation chain-rule lemma
  `hasDerivAt_withinGroupMSE_comp`.
* **Section 3.1 (`main.tex:123-196`, Equations (2)–(7))**: discrete Dirac-delta shift
  convolution (Equation (2)), cardinal interpolation and smoothness of `sincKernel`
  (Equations (3)–(4)), continuous-time shift equivalence (Equation (5)), continuous-time
  Lebesgue sinc-filter convolution (Equation (6), both with the unit-DC-gain `T_s⁻¹`
  normalization and a concrete `T_s = 2` counterexample to the unscaled formula), uniform
  sampling to the discrete shifted-sinc kernel (Equation (7)), and exact collapse of
  Equation (7) to Equation (2) for integer shifts `τ_n ∈ ℤ`.
* **Section 3.2 & Equation (13) (`main.tex:198-220, 289-292`, Equations (8)–(9), (13))**:
  interpolation equivalence `x̃_n[t] = x̄_n(τ_n[t] T_s)` and uniform-shift specialization
  of Equation (8), exact floor-window support equivalence and identity-warp preservation of
  Equation (9), global continuity of `windowedSincEval W` for `W ≥ 1`, quantitative
  `𝒪(1 / W)` truncation error bounds between Equation (8) and Equation (9), right-derivative
  everywhere and two-sided derivative at all non-integer queries for Equation (13), and a
  concrete `W = 10` counterexample to two-sided differentiability at integer `u = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_1903_09245

open PaperLib PaperLib.SincInterpolation PaperLib.DynamicTimeWarping
open Finset Filter MeasureTheory Topology

/-! ### 1. Discrete Time-Series and 1-Based Sample Coordinates (`main.tex:70, 98, 266`) -/

/-- A discrete time-series of length `T`, represented as `Fin T → ℝ` (`main.tex:98, 266`:
`x_n = [x_n[1], ..., x_n[T]] ∈ ℝ^T`). -/
abbrev TimeSeries (T : ℕ) : Type :=
  Fin T → ℝ

/-- 1-based real sample coordinate `t ∈ {1, ..., T}` associated to index `t : Fin T`. -/
def sampleCoord {T : ℕ} (t : Fin T) : ℝ :=
  (t.val : ℝ) + 1

/-- 1-based integer sample index `m ∈ {1, ..., T}` associated to `t : Fin T`. -/
def sampleInt {T : ℕ} (t : Fin T) : ℤ :=
  (t.val : ℤ) + 1

/-- Finite 1-based integer support `{1, ..., T}` of a length-`T` discrete signal. -/
def supportIcc (T : ℕ) : Finset ℤ :=
  Finset.Icc 1 (T : ℤ)

/-- Zero-padded extension of a length-`T` discrete time-series `x : Fin T → ℝ` to all
integer sample indices `m ∈ ℤ`, returning `x[m]` for `1 ≤ m ≤ T` and `0` outside `[1, T]`. -/
def extendZero {T : ℕ} (x : TimeSeries T) (m : ℤ) : ℝ :=
  if h : 1 ≤ m ∧ m ≤ (T : ℤ) then
    x ⟨(m - 1).toNat, by omega⟩
  else
    0

/-- Coordinate evaluation formula `sampleCoord t = t.val + 1`. -/
theorem sampleCoord_val {T : ℕ} (t : Fin T) :
    sampleCoord t = (t.val : ℝ) + 1 := by
  rfl

@[simp]
theorem sampleCoord_zero {T : ℕ} (h0 : 0 < T) :
    sampleCoord (⟨0, h0⟩ : Fin T) = 1 := by
  simp [sampleCoord]

@[simp]
theorem sampleInt_zero {T : ℕ} (h0 : 0 < T) :
    sampleInt (⟨0, h0⟩ : Fin T) = 1 := by
  simp [sampleInt]

/-- Monotonicity of 1-based sample coordinates `sampleCoord : Fin T → ℝ`. -/
theorem monotone_sampleCoord {T : ℕ} : Monotone (sampleCoord : Fin T → ℝ) := by
  intro i j hij
  unfold sampleCoord
  have hle : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast (Fin.le_def.mp hij)
  linarith

@[simp]
theorem sampleCoord_cast_sampleInt {T : ℕ} (t : Fin T) :
    (sampleInt t : ℝ) = sampleCoord t := by
  simp only [sampleInt, sampleCoord, Int.cast_add, Int.cast_natCast, Int.cast_one]

@[simp]
theorem extendZero_sampleInt {T : ℕ} (x : TimeSeries T) (t : Fin T) :
    extendZero x (sampleInt t) = x t := by
  unfold extendZero sampleInt
  split_ifs with h
  · simp only [add_sub_cancel_right, Int.toNat_natCast, Fin.eta]
  · exfalso
    omega

theorem extendZero_of_notMem_supportIcc {T : ℕ} (x : TimeSeries T) {m : ℤ}
    (hm : m ∉ supportIcc T) : extendZero x m = 0 := by
  rw [supportIcc, Finset.mem_Icc] at hm
  simp only [extendZero, hm, ↓reduceDIte]

/-! ### 2. Sections 2 & 3.3: DTW Averaging and Within-Group MSE (`main.tex:94-105, 221-239`) -/

/-- Squared Euclidean sample dissimilarity `(a - b) ^ 2` between scalar signal values. -/
def sqDiffCost (a b : ℝ) : ℝ :=
  (a - b) ^ 2

/-- Pairwise Dynamic Time Warping distance `𝒟_dtw(x, y)` between nonempty time-series of
length `T + 1` (`main.tex:101, 104`), instantiating `PaperLib.DynamicTimeWarping.dtwFin`. -/
def dtwDistance {T : ℕ} (x y : TimeSeries (T + 1)) : ℝ :=
  dtwFin sqDiffCost x y

/-- Multi-sequence DTW averaging objective `∑_{n=1}^N 𝒟_dtw(x_n, y)` from Equation (1)
(`main.tex:101`). -/
def dtwAveragingObjective {N T : ℕ} (X : Fin N → TimeSeries (T + 1))
    (y : TimeSeries (T + 1)) : ℝ :=
  dtwBarycenterCost sqDiffCost X y

/-- Sample-by-sample centroid (average) signal `y[t] = (1 / N) ∑_{n=1}^N x̃_n[t]` of `N`
synchronized time-series (`main.tex:104, 236`, Equation (10)). -/
def centroidSignal {N T : ℕ} (Xtilde : Fin N → TimeSeries T) (t : Fin T) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, Xtilde n t

/-- Within-group mean square error (MSE)
`𝒟(X̃) = (1 / (N T)) ∑_{n=1}^N ∑_{t=1}^T (x̃_n[t] - y[t])^2` from Equation (10)
(`main.tex:231-237`). -/
def withinGroupMSE {N T : ℕ} (Xtilde : Fin N → TimeSeries T) : ℝ :=
  ((N : ℝ) * (T : ℝ))⁻¹ *
    ∑ n : Fin N, ∑ t : Fin T, (Xtilde n t - centroidSignal Xtilde t) ^ 2

/-- **Bellman optimality of pairwise DTW distance (`main.tex:68, 101`)**: `dtwDistance x y`
is the least cumulative squared error over all valid DTW warping paths between `x` and `y`. -/
theorem isLeast_dtwDistance {T : ℕ} (x y : TimeSeries (T + 1)) :
    IsLeast {r : ℝ | ∃ p, IsFinWarpingPath p ∧ finWarpingPathCost sqDiffCost x y p = r}
      (dtwDistance x y) :=
  isLeast_dtwFin sqDiffCost x y

/-- Pairwise DTW distance is symmetric: `𝒟_dtw(x, y) = 𝒟_dtw(y, x)`. -/
theorem dtwDistance_comm {T : ℕ} (x y : TimeSeries (T + 1)) :
    dtwDistance x y = dtwDistance y x :=
  dtwFin_comm (fun a b ↦ by simp only [sqDiffCost]; ring) x y

/-- Pairwise DTW distance is nonnegative: `0 ≤ 𝒟_dtw(x, y)`. -/
theorem dtwDistance_nonneg {T : ℕ} (x y : TimeSeries (T + 1)) :
    0 ≤ dtwDistance x y :=
  dtwFin_nonneg (fun a b ↦ sq_nonneg (a - b)) x y

/-- Pairwise DTW distance vanishes on identical time-series: `𝒟_dtw(x, x) = 0`. -/
@[simp]
theorem dtwDistance_self {T : ℕ} (x : TimeSeries (T + 1)) :
    dtwDistance x x = 0 :=
  dtwFin_self_eq_zero (fun a b ↦ sq_nonneg (a - b))
    (fun a ↦ by ring) x

/-- Pairwise DTW distance is bounded above by the unwarped Euclidean squared distance. -/
theorem dtwDistance_le_sum_sq {T : ℕ} (x y : TimeSeries (T + 1)) :
    dtwDistance x y ≤ ∑ t : Fin (T + 1), (x t - y t) ^ 2 :=
  dtwFin_le_sum_diag sqDiffCost x y

/-- The multi-sequence DTW averaging cost (Equation (1), `main.tex:101`) is nonnegative. -/
theorem dtwAveragingObjective_nonneg {N T : ℕ} (X : Fin N → TimeSeries (T + 1))
    (y : TimeSeries (T + 1)) :
    0 ≤ dtwAveragingObjective X y :=
  dtwBarycenterCost_nonneg (fun a b ↦ sq_nonneg (a - b)) X y

/-- Upper bound connecting Equation (1) (`main.tex:101`) and Equation (10) (`main.tex:231`):
evaluating the DTW averaging objective at the sample centroid `centroidSignal X` is bounded
above by `N * (T + 1) * withinGroupMSE X`. -/
theorem dtwAveragingObjective_centroid_le_withinGroupMSE {N T : ℕ} (hN : 0 < N)
    (X : Fin N → TimeSeries (T + 1)) :
    dtwAveragingObjective X (centroidSignal X) ≤
      (N : ℝ) * ((T + 1 : ℕ) : ℝ) * withinGroupMSE X := by
  have hsum : dtwAveragingObjective X (centroidSignal X) ≤
      ∑ n : Fin N, ∑ t : Fin (T + 1), (X n t - centroidSignal X t) ^ 2 := by
    unfold dtwAveragingObjective
    exact Finset.sum_le_sum fun n _ ↦ dtwDistance_le_sum_sq (X n) (centroidSignal X)
  have hNT : (N : ℝ) * ((T + 1 : ℕ) : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero T))
  unfold withinGroupMSE
  rw [← mul_assoc, mul_inv_cancel₀ hNT, one_mul]
  exact hsum

/-- Sample centroid of `N` copies of a common signal `x₀` (`N > 0`) equals `x₀`. -/
theorem centroidSignal_const {N T : ℕ} (hN : 0 < N) (x₀ : TimeSeries T) :
    centroidSignal (fun _ : Fin N ↦ x₀) = x₀ := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext t
  unfold centroidSignal
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hNne]

/-- Within-group MSE of `N` identical copies of `x₀` (`N > 0`) vanishes. -/
theorem withinGroupMSE_const {N T : ℕ} (hN : 0 < N) (x₀ : TimeSeries T) :
    withinGroupMSE (fun _ : Fin N ↦ x₀) = 0 := by
  unfold withinGroupMSE
  rw [centroidSignal_const hN x₀]
  simp

/-- Zero-sum residual identity: at every sample index `t`, the deviations of synchronized
signals from their sample mean `centroidSignal Xtilde` sum to zero (`main.tex:104, 236`). -/
theorem sum_sub_centroidSignal_eq_zero {N T : ℕ} (hN : 0 < N)
    (Xtilde : Fin N → TimeSeries T) (t : Fin T) :
    ∑ n : Fin N, (Xtilde n t - centroidSignal Xtilde t) = 0 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    centroidSignal, ← mul_assoc, mul_inv_cancel₀ hNne, one_mul, sub_self]

/-- **Bias–variance decomposition of within-group MSE (`main.tex:104, 231-237`)**:
for any candidate centroid sequence `c : TimeSeries T`, the mean squared deviation from `c`
splits into `withinGroupMSE Xtilde` plus the squared distance between `centroidSignal Xtilde`
and `c`. -/
theorem withinGroupMSE_bias_variance_decomp {N T : ℕ} (hN : 0 < N) (hT : 0 < T)
    (Xtilde : Fin N → TimeSeries T) (c : TimeSeries T) :
    ((N : ℝ) * (T : ℝ))⁻¹ * (∑ n : Fin N, ∑ t : Fin T, (Xtilde n t - c t) ^ 2) =
      withinGroupMSE Xtilde +
        (T : ℝ)⁻¹ * ∑ t : Fin T, (centroidSignal Xtilde t - c t) ^ 2 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  let y := centroidSignal Xtilde
  have hcol : ∀ t : Fin T,
      ∑ n : Fin N, (Xtilde n t - c t) ^ 2 =
        (∑ n : Fin N, (Xtilde n t - y t) ^ 2) + (N : ℝ) * (y t - c t) ^ 2 := by
    intro t
    have hsplit : ∀ n : Fin N,
        (Xtilde n t - c t) ^ 2 =
          (Xtilde n t - y t) ^ 2 + 2 * (y t - c t) * (Xtilde n t - y t) + (y t - c t) ^ 2 := by
      intro n
      ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_sub_centroidSignal_eq_zero hN Xtilde t, mul_zero, add_zero,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [hcol]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  congr 1
  · unfold withinGroupMSE
    rw [Finset.sum_comm]
  · dsimp only [y]
    field_simp [hNne, hTne]

/-- **Unique MSE optimality of `centroidSignal` (`main.tex:104, 231-237`)**:
`centroidSignal Xtilde` minimizes mean squared error to the synchronized signals `Xtilde`,
with equality if and only if `c = centroidSignal Xtilde`. -/
theorem withinGroupMSE_le_candidate_iff {N T : ℕ} (hN : 0 < N) (hT : 0 < T)
    (Xtilde : Fin N → TimeSeries T) (c : TimeSeries T) :
    withinGroupMSE Xtilde ≤
        ((N : ℝ) * (T : ℝ))⁻¹ * (∑ n : Fin N, ∑ t : Fin T, (Xtilde n t - c t) ^ 2) ∧
      (((N : ℝ) * (T : ℝ))⁻¹ * (∑ n : Fin N, ∑ t : Fin T, (Xtilde n t - c t) ^ 2) =
        withinGroupMSE Xtilde ↔ c = centroidSignal Xtilde) := by
  rw [withinGroupMSE_bias_variance_decomp hN hT Xtilde c]
  have hTpos : 0 < (T : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hT)
  have hsum_nn : 0 ≤ ∑ t : Fin T, (centroidSignal Xtilde t - c t) ^ 2 :=
    Finset.sum_nonneg fun t _ ↦ sq_nonneg _
  refine ⟨le_add_of_nonneg_right (mul_nonneg hTpos.le hsum_nn), ?_⟩
  constructor
  · intro heq
    have hzero : ∑ t : Fin T, (centroidSignal Xtilde t - c t) ^ 2 = 0 := by
      have hm : (T : ℝ)⁻¹ * ∑ t : Fin T, (centroidSignal Xtilde t - c t) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp hm).resolve_left hTpos.ne'
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ sq_nonneg _)).mp hzero
    ext t
    have ht := sq_eq_zero_iff.mp (hall t (Finset.mem_univ t))
    linarith
  · rintro rfl
    simp

/-- Within-group MSE is nonnegative and vanishes (`𝒟(X̃) = 0`) if and only if all
synchronized signals are identical (`∀ n₁ n₂, X̃ n₁ = X̃ n₂`). -/
theorem withinGroupMSE_eq_zero_iff {N T : ℕ} (hN : 0 < N) (hT : 0 < T)
    (Xtilde : Fin N → TimeSeries T) :
    0 ≤ withinGroupMSE Xtilde ∧
      (withinGroupMSE Xtilde = 0 ↔ ∀ n₁ n₂ : Fin N, Xtilde n₁ = Xtilde n₂) := by
  have hNTpos : 0 < ((N : ℝ) * (T : ℝ))⁻¹ :=
    inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hT))
  have hsum_nn : 0 ≤ ∑ n : Fin N, ∑ t : Fin T, (Xtilde n t - centroidSignal Xtilde t) ^ 2 :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun t _ ↦ sq_nonneg _
  refine ⟨mul_nonneg hNTpos.le hsum_nn, ?_⟩
  unfold withinGroupMSE
  rw [mul_eq_zero]
  simp only [hNTpos.ne', false_or]
  constructor
  · intro hz n₁ n₂
    have hn := (Finset.sum_eq_zero_iff_of_nonneg
      (fun n _ ↦ Finset.sum_nonneg fun t _ ↦ sq_nonneg _)).mp hz
    ext t
    have ht1 := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun t _ ↦ sq_nonneg _)).mp (hn n₁ (Finset.mem_univ _)) t (Finset.mem_univ _))
    have ht2 := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun t _ ↦ sq_nonneg _)).mp (hn n₂ (Finset.mem_univ _)) t (Finset.mem_univ _))
    linarith
  · intro hall
    refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    have heq : centroidSignal Xtilde t = Xtilde n t := by
      unfold centroidSignal
      have hconst : ∑ m : Fin N, Xtilde m t = ∑ _ : Fin N, Xtilde n t :=
        Finset.sum_congr rfl fun m _ ↦ congrFun (hall m n) t
      rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne')]
    rw [heq, sub_self, zero_pow two_ne_zero]

/-- General variance-cancellation chain-rule lemma for `withinGroupMSE`: differentiating
`s ↦ withinGroupMSE (f s)` eliminates the centroid-derivative cross term via
`sum_sub_centroidSignal_eq_zero` (`main.tex:283-286`). -/
theorem hasDerivAt_withinGroupMSE_comp {N T : ℕ} (hN : 0 < N)
    {f : ℝ → Fin N → TimeSeries T} {f' : Fin N → TimeSeries T} {s₀ : ℝ}
    (hf : ∀ (n : Fin N) (t : Fin T), HasDerivAt (fun s ↦ f s n t) (f' n t) s₀) :
    HasDerivAt (fun s ↦ withinGroupMSE (f s))
      (∑ n : Fin N, ∑ t : Fin T,
        (2 / ((N : ℝ) * (T : ℝ))) * (f s₀ n t - centroidSignal (f s₀) t) * f' n t) s₀ := by
  have hy : ∀ t : Fin T,
      HasDerivAt (fun s ↦ centroidSignal (f s) t) ((N : ℝ)⁻¹ * ∑ m : Fin N, f' m t) s₀ := by
    intro t
    unfold centroidSignal
    exact (HasDerivAt.fun_sum fun m _ ↦ hf m t).const_mul (N : ℝ)⁻¹
  have hcol : ∀ t : Fin T,
      HasDerivAt (fun s ↦ ∑ n : Fin N, (f s n t - centroidSignal (f s) t) ^ 2)
        (∑ n : Fin N, 2 * (f s₀ n t - centroidSignal (f s₀) t) * f' n t) s₀ := by
    intro t
    have hraw : HasDerivAt (fun s ↦ ∑ n : Fin N, (f s n t - centroidSignal (f s) t) ^ 2)
        (∑ n : Fin N, 2 * (f s₀ n t - centroidSignal (f s₀) t) *
          (f' n t - (N : ℝ)⁻¹ * ∑ m : Fin N, f' m t)) s₀ := by
      refine HasDerivAt.fun_sum fun n _ ↦ ?_
      have hsub := (hf n t).sub (hy t)
      have hpow := hsub.pow 2
      have hfun_pow : ((fun s ↦ f s n t) - fun s ↦ centroidSignal (f s) t) ^ 2 =
          fun s ↦ (f s n t - centroidSignal (f s) t) ^ 2 := by
        ext s
        rfl
      rw [hfun_pow] at hpow
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_assoc,
        Pi.sub_apply] using hpow
    have hsimp : (∑ n : Fin N, 2 * (f s₀ n t - centroidSignal (f s₀) t) *
          (f' n t - (N : ℝ)⁻¹ * ∑ m : Fin N, f' m t)) =
        ∑ n : Fin N, 2 * (f s₀ n t - centroidSignal (f s₀) t) * f' n t := by
      have hsplit : ∀ n : Fin N,
          2 * (f s₀ n t - centroidSignal (f s₀) t) *
            (f' n t - (N : ℝ)⁻¹ * ∑ m : Fin N, f' m t) =
          2 * (f s₀ n t - centroidSignal (f s₀) t) * f' n t -
            (2 * ((N : ℝ)⁻¹ * ∑ m : Fin N, f' m t)) *
              (f s₀ n t - centroidSignal (f s₀) t) := fun n ↦ by ring
      simp_rw [hsplit]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_sub_centroidSignal_eq_zero hN (f s₀) t, mul_zero, sub_zero]
    rwa [hsimp] at hraw
  have htot : HasDerivAt
      (fun s ↦ ((N : ℝ) * (T : ℝ))⁻¹ *
        ∑ t : Fin T, ∑ n : Fin N, (f s n t - centroidSignal (f s) t) ^ 2)
      (((N : ℝ) * (T : ℝ))⁻¹ *
        ∑ t : Fin T, ∑ n : Fin N, 2 * (f s₀ n t - centroidSignal (f s₀) t) * f' n t) s₀ :=
    (HasDerivAt.fun_sum fun t _ ↦ hcol t).const_mul ((N : ℝ) * (T : ℝ))⁻¹
  have hfun : (fun s ↦ ((N : ℝ) * (T : ℝ))⁻¹ *
        ∑ t : Fin T, ∑ n : Fin N, (f s n t - centroidSignal (f s) t) ^ 2) =
      (fun s ↦ withinGroupMSE (f s)) := by
    ext s
    unfold withinGroupMSE
    rw [Finset.sum_comm]
  rw [hfun] at htot
  convert htot using 1
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-! ### 3. Section 3.1: Shifted Sinc Kernel (`main.tex:123-196`, Equations (2)–(7)) -/

/-- Discrete-time Dirac (Kronecker) delta `δ[k]`, equal to `1` at `k = 0` and `0` otherwise
(`main.tex:126-131`). -/
def discreteDelta (k : ℤ) : ℝ :=
  if k = 0 then 1 else 0

/-- Discrete-time Dirac-delta shift convolution `x_n[t] * δ[t - τ_n]` over the finite signal
support `{1, ..., T}` (Equation (2), `main.tex:129-131`). -/
def diracShiftAlign {T : ℕ} (x : TimeSeries T) (τ t : ℤ) : ℝ :=
  ∑ m ∈ supportIcc T, extendZero x m * discreteDelta (t - m - τ)

/-- Normalized cardinal sinc function `sinc(t) = sin(π t) / (π t)` (`t ≠ 0`), `sinc(0) = 1`
from Equation (4) (`main.tex:151-156`), reusing `PaperLib.SincInterpolation.normalizedSinc`. -/
abbrev sincKernel : ℝ → ℝ :=
  normalizedSinc

/-- Continuous-time sinc interpolation `x̄_n(t) = ∑_{m=1}^T x_n[m] sinc(t / T_s - m)` from
Equation (3) (`main.tex:142-146`). -/
def sincInterpSignal {T : ℕ} (x : TimeSeries T) (Ts t : ℝ) : ℝ :=
  ∑ m : Fin T, x m * sincKernel (t / Ts - sampleCoord m)

/-- Continuous-time shifted signal `x̃_n(t) = x̄_n(t - τ_n T_s)` (Equation (5) left-hand side,
`main.tex:160`). -/
def shiftedContSignal {T : ℕ} (x : TimeSeries T) (Ts τ t : ℝ) : ℝ :=
  sincInterpSignal x Ts (t - τ * Ts)

/-- Expanded shifted sinc series `∑_{m=1}^T x_n[m] sinc(t / T_s - τ_n - m)` (Equation (5)
right-hand side, `main.tex:160-163`). -/
def shiftedContSeries {T : ℕ} (x : TimeSeries T) (Ts τ t : ℝ) : ℝ :=
  ∑ m : Fin T, x m * sincKernel (t / Ts - τ - sampleCoord m)

/-- Unnormalized continuous-time Lebesgue convolution `x̄_n * sinc(· / T_s - τ_n)` corresponding
literally to the unscaled formula in Equation (6) (`main.tex:168-183`). -/
def contSincFilterConvRaw {T : ℕ} (x : TimeSeries T) (Ts τ t : ℝ) : ℝ :=
  MeasureTheory.convolution (sincInterpSignal x Ts)
    (fun r : ℝ ↦ sincKernel (r / Ts - τ))
    (ContinuousLinearMap.mul ℝ ℝ) volume t

/-- Unit-DC-gain continuous-time Lebesgue convolution `x̄_n * (T_s⁻¹ sinc(· / T_s - τ_n))`
with the normalized low-pass sinc filter (`main.tex:168-186`). -/
def contSincFilterConvNormalized {T : ℕ} (x : TimeSeries T) (Ts τ t : ℝ) : ℝ :=
  MeasureTheory.convolution (sincInterpSignal x Ts)
    (unitGainSincKernel Ts τ)
    (ContinuousLinearMap.mul ℝ ℝ) volume t

/-- Discrete-time shifted sinc kernel alignment `x̃_n[t] = ∑_{m=1}^T x_n[m] sinc(t - τ_n - m)`
obtained after uniform sampling `t ↦ t T_s` (Equation (7), `main.tex:191`). -/
def shiftedSincDiscreteAlign {T : ℕ} (x : TimeSeries T) (τ : ℝ) (t : ℤ) : ℝ :=
  ∑ m : Fin T, x m * sincKernel ((t : ℝ) - τ - sampleCoord m)

/-- **Equation (2) (`main.tex:129-131`)**: convolving a finite-length discrete signal `x`
with a shifted discrete Dirac delta `δ[t - τ_n]` produces the integer-shifted zero-padded
signal `extendZero x (t - τ)`. -/
theorem diracShiftAlign_eq_extendZero_sub {T : ℕ} (x : TimeSeries T) (τ t : ℤ) :
    diracShiftAlign x τ t = extendZero x (t - τ) := by
  unfold diracShiftAlign discreteDelta
  have hterm : ∀ m ∈ supportIcc T,
      extendZero x m * (if t - m - τ = 0 then (1 : ℝ) else 0) =
        if m = t - τ then extendZero x m else 0 := by
    intro m _
    by_cases hm : m = t - τ
    · subst hm
      simp
    · have hz : t - m - τ ≠ 0 := by omega
      simp [hm, hz]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : t - τ ∈ supportIcc T
  · simp [hmem]
  · simp [hmem, extendZero_of_notMem_supportIcc x hmem]

/-- **Equation (4) (`main.tex:151-156`)**: `sincKernel` satisfies the exact piecewise formula
`sin(π t) / (π t)` for `t ≠ 0` and `1` for `t = 0`. -/
theorem sincKernel_eq_piecewise (t : ℝ) :
    sincKernel t = if t = 0 then 1 else Real.sin (Real.pi * t) / (Real.pi * t) :=
  normalizedSinc_eq_ite t

/-- **Differentiability of `sincKernel` (`main.tex:195`)**: `sincKernel` is differentiable
everywhere on `ℝ` (including at `t = 0`). -/
theorem differentiable_sincKernel : Differentiable ℝ sincKernel :=
  differentiable_normalizedSinc

/-- Cardinal Kronecker-delta property (`main.tex:193`): at every integer `k ∈ ℤ`,
`sincKernel k = discreteDelta k`. -/
theorem sincKernel_intCast_eq_discreteDelta (k : ℤ) :
    sincKernel (k : ℝ) = discreteDelta k :=
  normalizedSinc_intCast k

/-- Exact identification of `sincInterpSignal` (Equation (3)) with the general finite-support
Whittaker–Shannon interpolant `PaperLib.SincInterpolation.sincInterpolant` over
`supportIcc T = {1, ..., T}`. -/
theorem sincInterpSignal_eq_sincInterpolant {T : ℕ} (x : TimeSeries T) (Ts t : ℝ) :
    sincInterpSignal x Ts t = sincInterpolant (supportIcc T) (extendZero x) Ts t := by
  rw [sincInterpolant_eq_sum]
  unfold sincInterpSignal sincKernel
  refine Finset.sum_bij (fun (m : Fin T) _ ↦ sampleInt m) ?_ ?_ ?_ ?_
  · intro m _
    simp only [supportIcc, Finset.mem_Icc, sampleInt]
    omega
  · intro m₁ _ m₂ _ heq
    simp only [sampleInt] at heq
    exact Fin.ext (by omega)
  · intro k hk
    rw [supportIcc, Finset.mem_Icc] at hk
    refine ⟨⟨(k - 1).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only [sampleInt]
    omega
  · intro m _
    rw [extendZero_sampleInt, sampleCoord_cast_sampleInt]

/-- **Equation (3) sample reproduction (`main.tex:142-146`)**: evaluating `sincInterpSignal`
at `t = sampleCoord m * Ts` (`Ts ≠ 0`) recovers the exact discrete sample `x m`. -/
theorem sincInterpSignal_eval_sample {T : ℕ} (x : TimeSeries T) {Ts : ℝ} (hTs : Ts ≠ 0)
    (m : Fin T) :
    sincInterpSignal x Ts (sampleCoord m * Ts) = x m := by
  rw [sincInterpSignal_eq_sincInterpolant, ← sampleCoord_cast_sampleInt,
    sincInterpolant_eval_int_mul _ _ hTs (sampleInt m)]
  have hmem : sampleInt m ∈ supportIcc T := by
    simp only [supportIcc, Finset.mem_Icc, sampleInt]
    omega
  simp only [hmem, ↓reduceIte, extendZero_sampleInt]

/-- **Equation (5) (`main.tex:160-163`)**: shifting the continuous-time sinc interpolant by
`τ * Ts` seconds (`Ts ≠ 0`) equals `shiftedContSeries x Ts τ t`. -/
theorem shiftedContSignal_eq_shiftedContSeries {T : ℕ} (x : TimeSeries T) {Ts : ℝ}
    (hTs : Ts ≠ 0) (τ t : ℝ) :
    shiftedContSignal x Ts τ t = shiftedContSeries x Ts τ t := by
  unfold shiftedContSignal shiftedContSeries sincInterpSignal
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2
  rw [sub_div, mul_div_cancel_right₀ τ hTs]

/-- **Equation (6) scaled Lebesgue convolution (`main.tex:168-184`)**: for sampling period
`Ts > 0`, unnormalized Lebesgue convolution `x̄_n * sinc(· / Ts - τ_n)` equals
`Ts * shiftedContSignal x Ts τ t`. -/
theorem contSincFilterConvRaw_eq_mul_Ts {T : ℕ} (x : TimeSeries T) {Ts : ℝ} (hTs : 0 < Ts)
    (τ t : ℝ) :
    contSincFilterConvRaw x Ts τ t = Ts * shiftedContSignal x Ts τ t := by
  unfold contSincFilterConvRaw shiftedContSignal
  have hfun : sincInterpSignal x Ts = sincInterpolant (supportIcc T) (extendZero x) Ts :=
    funext (sincInterpSignal_eq_sincInterpolant x Ts)
  rw [hfun]
  exact convolution_sincInterpolant_raw (supportIcc T) (extendZero x) hTs τ t

/-- **Equation (6) unit-gain low-pass sinc convolution (`main.tex:168-186`)**: for `Ts > 0`,
convolving `sincInterpSignal x Ts` with the unit-DC-gain shifted low-pass sinc filter
`Ts⁻¹ * sinc(· / Ts - τ)` equals `shiftedContSignal x Ts τ t` identically. -/
theorem contSincFilterConvNormalized_eq_shiftedContSignal {T : ℕ} (x : TimeSeries T)
    {Ts : ℝ} (hTs : 0 < Ts) (τ t : ℝ) :
    contSincFilterConvNormalized x Ts τ t = shiftedContSignal x Ts τ t := by
  unfold contSincFilterConvNormalized shiftedContSignal
  have hfun : sincInterpSignal x Ts = sincInterpolant (supportIcc T) (extendZero x) Ts :=
    funext (sincInterpSignal_eq_sincInterpolant x Ts)
  rw [hfun]
  exact convolution_sincInterpolant_unitGainSincKernel (supportIcc T) (extendZero x) hTs τ t

/-- At unit sampling period `Ts = 1`, literal unnormalized Equation (6) holds identically. -/
theorem contSincFilterConvRaw_unit_Ts {T : ℕ} (x : TimeSeries T) (τ t : ℝ) :
    contSincFilterConvRaw x 1 τ t = shiftedContSignal x 1 τ t := by
  rw [contSincFilterConvRaw_eq_mul_Ts x zero_lt_one τ t, one_mul]

/-- **Source-note counterexample on unscaled Equation (6) for `Ts ≠ 1` (`main.tex:168-184`)**:
at `T = 1`, `x = ![1]`, `Ts = 2 > 0`, `τ = 0`, and `t = 2`, the shifted signal equals `1`
whereas unnormalized Lebesgue convolution without the `Ts⁻¹` filter factor equals `2 ≠ 1`. -/
theorem contSincFilterConvRaw_ne_shiftedContSignal_at_Ts_two :
    let x : TimeSeries 1 := fun _ ↦ 1
    (0 : ℝ) < 2 ∧
      shiftedContSignal x 2 0 2 = 1 ∧
      contSincFilterConvRaw x 2 0 2 = 2 ∧
      contSincFilterConvRaw x 2 0 2 ≠ shiftedContSignal x 2 0 2 := by
  dsimp only
  have hshift : shiftedContSignal (fun _ : Fin 1 ↦ (1 : ℝ)) 2 0 2 = 1 := by
    unfold shiftedContSignal
    have hcoord : sampleCoord (0 : Fin 1) * 2 = 2 := by
      simp [sampleCoord]
    have heval := sincInterpSignal_eval_sample (fun _ : Fin 1 ↦ (1 : ℝ)) two_ne_zero (0 : Fin 1)
    rw [hcoord] at heval
    rwa [zero_mul, sub_zero]
  have hraw : contSincFilterConvRaw (fun _ : Fin 1 ↦ (1 : ℝ)) 2 0 2 = 2 := by
    rw [contSincFilterConvRaw_eq_mul_Ts _ zero_lt_two 0 2, hshift, mul_one]
  refine ⟨zero_lt_two, hshift, hraw, ?_⟩
  rw [hraw, hshift]
  norm_num

/-- **Equation (7) uniform sampling (`main.tex:189-192`)**: replacing `t` by `t * Ts`
(`Ts ≠ 0`) in the shifted continuous-time signal yields `shiftedSincDiscreteAlign x τ t`. -/
theorem shiftedContSignal_eval_int_mul {T : ℕ} (x : TimeSeries T) {Ts : ℝ} (hTs : Ts ≠ 0)
    (τ : ℝ) (t : ℤ) :
    shiftedContSignal x Ts τ ((t : ℝ) * Ts) = shiftedSincDiscreteAlign x τ t := by
  rw [shiftedContSignal_eq_shiftedContSeries x hTs τ ((t : ℝ) * Ts)]
  unfold shiftedContSeries shiftedSincDiscreteAlign
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_div_cancel_right₀ (t : ℝ) hTs]

/-- Discrete-convolution representation of Equation (7) (`main.tex:191`):
`shiftedSincDiscreteAlign x τ t = ∑_{m ∈ {1, ..., T}} x[m] sinc((t - m) - τ)`. -/
theorem shiftedSincDiscreteAlign_eq_discreteConv {T : ℕ} (x : TimeSeries T) (τ : ℝ) (t : ℤ) :
    shiftedSincDiscreteAlign x τ t =
      ∑ m ∈ supportIcc T, extendZero x m * sincKernel (((t - m : ℤ) : ℝ) - τ) := by
  rw [← shiftedContSignal_eval_int_mul x one_ne_zero τ t]
  unfold shiftedContSignal
  rw [sincInterpSignal_eq_sincInterpolant, sincInterpolant_eq_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2
  push_cast
  ring

/-- **Integer-shift equivalence between Equation (7) and Equation (2) (`main.tex:193-195`)**:
whenever the shift `τ ∈ ℤ` is an integer, convolving with the shifted sinc kernel in
Equation (7) equals convolving with the shifted discrete Dirac delta in Equation (2). -/
theorem shiftedSincDiscreteAlign_intCast_eq_diracShiftAlign {T : ℕ} (x : TimeSeries T)
    (τ t : ℤ) :
    shiftedSincDiscreteAlign x (τ : ℝ) t = diracShiftAlign x τ t := by
  rw [shiftedSincDiscreteAlign_eq_discreteConv]
  unfold diracShiftAlign
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Int.cast_sub, sincKernel_intCast_eq_discreteDelta]

/-! ### 4. Section 3.2 & Equation (13): Nonlinear Sinc Warping (`main.tex:198-220, 289-292`) -/

/-- A discrete-time warping function `τ_n = [τ_n[1], ..., τ_n[T]]` of length `T`
(`main.tex:206-209`). -/
abbrev WarpingFunction (T : ℕ) : Type :=
  Fin T → ℝ

/-- Ideal (untruncated) nonlinear sinc time warping
`x̃_n[t] = ∑_{m=1}^T x_n[m] sinc(τ_n[t] - m)` from Equation (8) (`main.tex:203`). -/
def idealSincWarp {T : ℕ} (x : TimeSeries T) (τ : WarpingFunction T) (t : Fin T) : ℝ :=
  ∑ m : Fin T, x m * sincKernel (τ t - sampleCoord m)

/-- Default rectangular-window half-width `W = 10` (`[-10, 10]`, `21` taps) of TTW
(`main.tex:211, 216`). -/
def ttwWindowRadius : ℕ :=
  10

/-- Pointwise floor-windowed sinc evaluation `∑_{m = ⌊u⌋ - W}^{⌊u⌋ + W} x[m] sinc(u - m)`
at continuous query position `u ∈ ℝ` (`main.tex:215-217`). -/
def windowedSincEval {T : ℕ} (W : ℕ) (x : TimeSeries T) (u : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc (⌊u⌋ - (W : ℤ)) (⌊u⌋ + (W : ℤ)),
    extendZero x m * sincKernel (u - (m : ℝ))

/-- Truncated (floor-windowed) nonlinear sinc time warping
`x̃_n[t] = ∑_{m = ⌊τ_n[t]⌋ - W}^{⌊τ_n[t]⌋ + W} x_n[m] sinc(τ_n[t] - m)` from Equation (9)
(`main.tex:215-217`, where `W = ttwWindowRadius = 10` in the paper). -/
def windowedSincWarp {T : ℕ} (W : ℕ) (x : TimeSeries T) (τ : WarpingFunction T)
    (t : Fin T) : ℝ :=
  windowedSincEval W x (τ t)

/-- Full-support nonlinear warping with the rectangularly truncated kernel
`rectWindowSinc W` (`sinc(u) = 0` for `|u| > W`, `main.tex:211-212`). -/
def rectWindowSincWarp {T : ℕ} (W : ℕ) (x : TimeSeries T) (τ : WarpingFunction T)
    (t : Fin T) : ℝ :=
  ∑ m : Fin T, x m * rectWindowSinc (W : ℝ) (τ t - sampleCoord m)

/-- Windowed sinc derivative expression `∑_{m = ⌊u⌋ - W}^{⌊u⌋ + W} x_n[m] sinc'(u - m)`
from Equation (13) (`main.tex:289-291`). -/
def windowedSincEvalDeriv {T : ℕ} (W : ℕ) (x : TimeSeries T) (u : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc (⌊u⌋ - (W : ℤ)) (⌊u⌋ + (W : ℤ)),
    extendZero x m * deriv sincKernel (u - (m : ℝ))

/-- Ideal sinc derivative `∑_{m=1}^T x_n[m] sinc'(u - m)` corresponding to Equation (8). -/
def idealSincWarpDeriv {T : ℕ} (x : TimeSeries T) (u : ℝ) : ℝ :=
  ∑ m : Fin T, x m * deriv sincKernel (u - sampleCoord m)

/-- Pointwise evaluation of `windowedSincWarp` via `windowedSincEval`. -/
theorem windowedSincWarp_apply {T : ℕ} (W : ℕ) (x : TimeSeries T) (τ : WarpingFunction T)
    (t : Fin T) :
    windowedSincWarp W x τ t = windowedSincEval W x (τ t) := by
  rfl

/-- Explicit sum formula for `idealSincWarp x τ t`. -/
theorem idealSincWarp_apply {T : ℕ} (x : TimeSeries T) (τ : WarpingFunction T) (t : Fin T) :
    idealSincWarp x τ t = ∑ m : Fin T, x m * sincKernel (τ t - sampleCoord m) := by
  rfl

/-- **Equation (8) continuous-time interpolation identity (`main.tex:203-210`)**:
the `t`-th sample of `idealSincWarp x τ` equals the continuous-time sinc interpolation
`sincInterpSignal x Ts` evaluated at `τ[t] * Ts` (and at `τ[t]` for `Ts = 1`). -/
theorem idealSincWarp_eq_sincInterpSignal {T : ℕ} (x : TimeSeries T)
    (τ : WarpingFunction T) {Ts : ℝ} (hTs : Ts ≠ 0) (t : Fin T) :
    idealSincWarp x τ t = sincInterpSignal x Ts (τ t * Ts) := by
  unfold idealSincWarp sincInterpSignal
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_div_cancel_right₀ (τ t) hTs]

/-- Uniform-shift specialization (`main.tex:201-203`): setting `τ_n[t] = t - τ₀` in
Equation (8) recovers the shifted sinc alignment of Equation (7). -/
theorem idealSincWarp_uniformShift {T : ℕ} (x : TimeSeries T) (τ₀ : ℝ) (t : Fin T) :
    idealSincWarp x (fun s ↦ sampleCoord s - τ₀) t =
      shiftedSincDiscreteAlign x τ₀ (sampleInt t) := by
  unfold idealSincWarp shiftedSincDiscreteAlign
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sampleCoord_cast_sampleInt]

/-- Identity warping `τ[t] = t` leaves every signal unchanged under Equation (8). -/
@[simp]
theorem idealSincWarp_sampleCoord {T : ℕ} (x : TimeSeries T) :
    idealSincWarp x sampleCoord = x := by
  ext t
  rw [idealSincWarp_eq_sincInterpSignal x sampleCoord one_ne_zero t,
    sincInterpSignal_eval_sample x one_ne_zero t]

/-- **Exact support-window reduction for rectangularly windowed sinc (`main.tex:211-217`)**:
summing `x_n[m] * rectWindowSinc W (τ_n[t] - m)` over `1 ≤ m ≤ T` equals summing over the
`(2W + 1)`-element floor interval `[⌊τ_n[t]⌋ - W, ⌊τ_n[t]⌋ + W]`. -/
theorem rectWindowSincWarp_eq_Icc_floor {T : ℕ} (W : ℕ) (x : TimeSeries T)
    (τ : WarpingFunction T) (t : Fin T) :
    rectWindowSincWarp W x τ t =
      ∑ m ∈ Finset.Icc (⌊τ t⌋ - (W : ℤ)) (⌊τ t⌋ + (W : ℤ)),
        extendZero x m * rectWindowSinc (W : ℝ) (τ t - (m : ℝ)) := by
  have hbij : rectWindowSincWarp W x τ t =
      ∑ m ∈ supportIcc T, extendZero x m * rectWindowSinc (W : ℝ) (τ t - (m : ℝ)) := by
    unfold rectWindowSincWarp
    refine Finset.sum_bij (fun (m : Fin T) _ ↦ sampleInt m) ?_ ?_ ?_ ?_
    · intro m _
      simp only [supportIcc, Finset.mem_Icc, sampleInt]
      omega
    · intro m₁ _ m₂ _ heq
      simp only [sampleInt] at heq
      exact Fin.ext (by omega)
    · intro k hk
      rw [supportIcc, Finset.mem_Icc] at hk
      refine ⟨⟨(k - 1).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only [sampleInt]
      omega
    · intro m _
      rw [extendZero_sampleInt, sampleCoord_cast_sampleInt]
  rw [hbij]
  exact sum_rectWindowSinc_eq_Icc_floor (fun m hm ↦ extendZero_of_notMem_supportIcc x hm) W (τ t)

/-- At every integer query `k ∈ ℤ`, `windowedSincEval W x k` equals `extendZero x k` for
every window half-width `W : ℕ` (with zero truncation loss). -/
theorem windowedSincEval_intCast {T : ℕ} (W : ℕ) (x : TimeSeries T) (k : ℤ) :
    windowedSincEval W x (k : ℝ) = extendZero x k := by
  unfold windowedSincEval
  rw [Int.floor_intCast]
  have hterm : ∀ m ∈ Finset.Icc (k - (W : ℤ)) (k + (W : ℤ)),
      extendZero x m * sincKernel ((k : ℝ) - (m : ℝ)) =
        if m = k then extendZero x k else 0 := by
    intro m _
    rw [← Int.cast_sub, sincKernel_intCast_eq_discreteDelta]
    unfold discreteDelta
    by_cases hmk : m = k
    · subst hmk
      simp
    · have hsub : k - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmk)
      simp [hmk, hsub]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hk_mem : k ∈ Finset.Icc (k - (W : ℤ)) (k + (W : ℤ)) := by
    rw [Finset.mem_Icc]
    omega
  simp [hk_mem]

/-- Identity warping `τ[t] = t` reproduces `x` **identically** under truncated Equation (9)
for every `W : ℕ` (including `W = ttwWindowRadius = 10`). -/
@[simp]
theorem windowedSincWarp_sampleCoord {T : ℕ} (W : ℕ) (x : TimeSeries T) :
    windowedSincWarp W x sampleCoord = x := by
  ext t
  unfold windowedSincWarp
  rw [← sampleCoord_cast_sampleInt, windowedSincEval_intCast, extendZero_sampleInt]

/-- **Global continuity of floor-windowed Equation (9) (`main.tex:215-217`)**:
for any positive window radius `W ≥ 1` (in particular `W = ttwWindowRadius = 10`),
`u ↦ windowedSincEval W x u` is continuous everywhere on `ℝ` across all floor jumps. -/
theorem continuous_windowedSincEval {T : ℕ} {W : ℕ} (hW : 1 ≤ W) (x : TimeSeries T) :
    Continuous (windowedSincEval W x) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  by_cases hint : u₀ = (⌊u₀⌋ : ℝ)
  · set k : ℤ := ⌊u₀⌋
    have hu₀ : u₀ = (k : ℝ) := hint
    rw [hu₀]
    let FR : ℝ → ℝ := fun u ↦
      ∑ m ∈ Finset.Icc (k - (W : ℤ)) (k + (W : ℤ)),
        extendZero x m * sincKernel (u - (m : ℝ))
    let FL : ℝ → ℝ := fun u ↦
      ∑ m ∈ Finset.Icc (k - 1 - (W : ℤ)) (k - 1 + (W : ℤ)),
        extendZero x m * sincKernel (u - (m : ℝ))
    have hcR : Continuous FR := by dsimp only [FR]; fun_prop
    have hcL : Continuous FL := by dsimp only [FL]; fun_prop
    have hFR_k : FR (k : ℝ) = extendZero x k := by
      have := windowedSincEval_intCast W x k
      unfold windowedSincEval at this
      rwa [Int.floor_intCast] at this
    have hFL_k : FL (k : ℝ) = extendZero x k := by
      dsimp only [FL]
      have hterm : ∀ m ∈ Finset.Icc (k - 1 - (W : ℤ)) (k - 1 + (W : ℤ)),
          extendZero x m * sincKernel ((k : ℝ) - (m : ℝ)) =
            if m = k then extendZero x k else 0 := by
        intro m _
        rw [← Int.cast_sub, sincKernel_intCast_eq_discreteDelta]
        unfold discreteDelta
        by_cases hmk : m = k
        · subst hmk; simp
        · have hsub : k - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hmk)
          simp [hmk, hsub]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have hk_mem : k ∈ Finset.Icc (k - 1 - (W : ℤ)) (k - 1 + (W : ℤ)) := by
        rw [Finset.mem_Icc]
        omega
      simp [hk_mem]
    have hval_k : windowedSincEval W x (k : ℝ) = extendZero x k :=
      windowedSincEval_intCast W x k
    rw [ContinuousAt, hval_k, Metric.tendsto_nhds]
    intro ε hε
    have hRε := Metric.tendsto_nhds.mp (hcR.continuousAt (x := (k : ℝ))) ε hε
    have hLε := Metric.tendsto_nhds.mp (hcL.continuousAt (x := (k : ℝ))) ε hε
    rw [hFR_k] at hRε
    rw [hFL_k] at hLε
    have hnhd : Set.Ioo ((k : ℝ) - 1) ((k : ℝ) + 1) ∈ 𝓝 (k : ℝ) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hnhd, hRε, hLε] with u hu hRu hLu
    by_cases hku : (k : ℝ) ≤ u
    · have hfl : ⌊u⌋ = k := Int.floor_eq_iff.mpr ⟨hku, hu.2⟩
      have heq : windowedSincEval W x u = FR u := by
        unfold windowedSincEval
        rw [hfl]
      rwa [heq]
    · push Not at hku
      have hfl : ⌊u⌋ = k - 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨hu.1.le, by linarith⟩
      have heq : windowedSincEval W x u = FL u := by
        unfold windowedSincEval
        rw [hfl]
      rwa [heq]
  · set k : ℤ := ⌊u₀⌋
    have hlt : (k : ℝ) < u₀ := lt_of_le_of_ne (Int.floor_le u₀) (Ne.symm hint)
    have hhi : u₀ < (k : ℝ) + 1 := Int.lt_floor_add_one u₀
    let F : ℝ → ℝ := fun u ↦
      ∑ m ∈ Finset.Icc (k - (W : ℤ)) (k + (W : ℤ)),
        extendZero x m * sincKernel (u - (m : ℝ))
    have hcF : ContinuousAt F u₀ := by
      have hc : Continuous F := by dsimp only [F]; fun_prop
      exact hc.continuousAt
    refine hcF.congr ?_
    filter_upwards [Ioo_mem_nhds hlt hhi] with u hu
    unfold windowedSincEval
    rw [Int.floor_eq_iff.mpr ⟨hu.1.le, hu.2⟩]

/-- **Quantitative `𝒪(1 / W)` truncation error bound between Equations (8) and (9)
(`main.tex:203, 215`)**: for any `W ≥ 1`, the pointwise discrepancy between ideal sinc
warping and radius-`W` floor-windowed sinc warping is at most `(π * W)⁻¹ * ∑_m |x_n[m]|`. -/
theorem abs_idealSincWarp_sub_windowedSincWarp_le {T : ℕ} {W : ℕ} (hW : 1 ≤ W)
    (x : TimeSeries T) (τ : WarpingFunction T) (t : Fin T) :
    |idealSincWarp x τ t - windowedSincWarp W x τ t| ≤
      (Real.pi * (W : ℝ))⁻¹ * ∑ m : Fin T, |x m| := by
  let S := supportIcc T
  let I := Finset.Icc (⌊τ t⌋ - (W : ℤ)) (⌊τ t⌋ + (W : ℤ))
  have hideal : idealSincWarp x τ t =
      ∑ m ∈ S, extendZero x m * sincKernel (τ t - (m : ℝ)) := by
    rw [idealSincWarp_eq_sincInterpSignal x τ one_ne_zero t, mul_one,
      sincInterpSignal_eq_sincInterpolant, sincInterpolant_eq_sum]
    dsimp only [S, sincKernel]
    simp only [div_one]
  have hdiff : idealSincWarp x τ t - windowedSincWarp W x τ t =
      ∑ m ∈ S \ I, extendZero x m * sincKernel (τ t - (m : ℝ)) := by
    rw [hideal]
    unfold windowedSincWarp windowedSincEval
    change (∑ m ∈ S, extendZero x m * sincKernel (τ t - (m : ℝ))) -
      (∑ m ∈ I, extendZero x m * sincKernel (τ t - (m : ℝ))) = _
    have hS : (∑ m ∈ S, extendZero x m * sincKernel (τ t - (m : ℝ))) =
        ∑ m ∈ S ∪ I, extendZero x m * sincKernel (τ t - (m : ℝ)) := by
      refine Finset.sum_subset Finset.subset_union_left fun m _ hm ↦ ?_
      rw [extendZero_of_notMem_supportIcc x hm, zero_mul]
    rw [hS, ← Finset.sdiff_union_self_eq_union, Finset.sum_union Finset.sdiff_disjoint,
      add_sub_cancel_right]
  rw [hdiff]
  have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hW)
  calc |∑ m ∈ S \ I, extendZero x m * sincKernel (τ t - (m : ℝ))|
      ≤ ∑ m ∈ S \ I, |extendZero x m * sincKernel (τ t - (m : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ S \ I, |extendZero x m| * (Real.pi * (W : ℝ))⁻¹ := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_sdiff] at hm
        have hgt : (W : ℝ) < |τ t - (m : ℝ)| := by
          by_contra hnot
          exact hm.2 (mem_Icc_floor_of_abs_sub_le (not_lt.mp hnot))
        have hne : τ t - (m : ℝ) ≠ 0 := by
          intro hz
          rw [hz, abs_zero] at hgt
          linarith
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (abs_normalizedSinc_le_inv_pi_mul_abs hne).trans ?_
        exact inv_anti₀ (mul_pos Real.pi_pos hWpos)
          (mul_le_mul_of_nonneg_left hgt.le Real.pi_pos.le)
    _ ≤ ∑ m ∈ S, |extendZero x m| * (Real.pi * (W : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset
          (fun m _ _ ↦ mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (mul_pos Real.pi_pos hWpos).le))
    _ = (Real.pi * (W : ℝ))⁻¹ * ∑ m : Fin T, |x m| := by
        rw [← Finset.sum_mul, mul_comm]
        congr 1
        symm
        refine Finset.sum_bij (fun (m : Fin T) _ ↦ sampleInt m) ?_ ?_ ?_ ?_
        · intro m _
          simp only [S, supportIcc, Finset.mem_Icc, sampleInt]
          omega
        · intro m₁ _ m₂ _ heq
          simp only [sampleInt] at heq
          exact Fin.ext (by omega)
        · intro k hk
          simp only [S, supportIcc, Finset.mem_Icc] at hk
          refine ⟨⟨(k - 1).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
          simp only [sampleInt]
          omega
        · intro m _
          rw [extendZero_sampleInt]

/-- Exact derivative of ideal sinc warping (Equation (8)) at every `u₀ ∈ ℝ`. -/
theorem hasDerivAt_idealSincWarp_eval {T : ℕ} (x : TimeSeries T) (u₀ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∑ m : Fin T, x m * sincKernel (u - sampleCoord m))
      (idealSincWarpDeriv x u₀) u₀ := by
  unfold idealSincWarpDeriv
  refine HasDerivAt.fun_sum fun m _ ↦ ?_
  have h1 : HasDerivAt sincKernel (deriv sincKernel (u₀ - sampleCoord m))
      (u₀ - sampleCoord m) :=
    (differentiable_sincKernel (u₀ - sampleCoord m)).hasDerivAt
  have h2 : HasDerivAt (fun u : ℝ ↦ u - sampleCoord m) 1 u₀ := by
    simpa only [id_eq] using (hasDerivAt_id u₀).sub_const (sampleCoord m)
  simpa only [Function.comp_apply, mul_one] using (h1.comp u₀ h2).const_mul (x m)

/-- **Equation (13) right-derivative everywhere (`main.tex:289-291`)**: for every `u₀ ∈ ℝ`
(including integer arguments), `windowedSincEval W x` has right derivative
`windowedSincEvalDeriv W x u₀` on `[u₀, ∞)`. -/
theorem hasDerivWithinAt_Ici_windowedSincEval {T : ℕ} (W : ℕ) (x : TimeSeries T) (u₀ : ℝ) :
    HasDerivWithinAt (windowedSincEval W x) (windowedSincEvalDeriv W x u₀)
      (Set.Ici u₀) u₀ := by
  let I := Finset.Icc (⌊u₀⌋ - (W : ℤ)) (⌊u₀⌋ + (W : ℤ))
  have hfixed : HasDerivAt
      (fun u : ℝ ↦ ∑ m ∈ I, extendZero x m * sincKernel (u - (m : ℝ)))
      (windowedSincEvalDeriv W x u₀) u₀ := by
    unfold windowedSincEvalDeriv
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    have h1 := (differentiable_sincKernel (u₀ - (m : ℝ))).hasDerivAt
    have h2 : HasDerivAt (fun u : ℝ ↦ u - (m : ℝ)) 1 u₀ := by
      simpa only [id_eq] using (hasDerivAt_id u₀).sub_const (m : ℝ)
    simpa only [Function.comp_apply, mul_one] using (h1.comp u₀ h2).const_mul (extendZero x m)
  refine hfixed.hasDerivWithinAt.congr_of_eventuallyEq ?_ rfl
  have hhi : u₀ < (⌊u₀⌋ : ℝ) + 1 := Int.lt_floor_add_one u₀
  have hnhd : Set.Ico u₀ ((⌊u₀⌋ : ℝ) + 1) ∈ 𝓝[≥] u₀ := Ico_mem_nhdsGE hhi
  filter_upwards [hnhd] with u hu
  unfold windowedSincEval
  have hfl : ⌊u⌋ = ⌊u₀⌋ :=
    Int.floor_eq_iff.mpr ⟨(Int.floor_le u₀).trans hu.1, hu.2⟩
  rw [hfl]

/-- **Equation (13) two-sided derivative at all non-integer queries (`main.tex:289-291`)**:
whenever `u₀ ≠ ⌊u₀⌋`, `windowedSincEval W x` is differentiable at `u₀` with derivative
`windowedSincEvalDeriv W x u₀`. -/
theorem hasDerivAt_windowedSincEval_of_ne_floor {T : ℕ} (W : ℕ) (x : TimeSeries T)
    {u₀ : ℝ} (hu₀ : u₀ ≠ (⌊u₀⌋ : ℝ)) :
    HasDerivAt (windowedSincEval W x) (windowedSincEvalDeriv W x u₀) u₀ := by
  let I := Finset.Icc (⌊u₀⌋ - (W : ℤ)) (⌊u₀⌋ + (W : ℤ))
  have hfixed : HasDerivAt
      (fun u : ℝ ↦ ∑ m ∈ I, extendZero x m * sincKernel (u - (m : ℝ)))
      (windowedSincEvalDeriv W x u₀) u₀ := by
    unfold windowedSincEvalDeriv
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    have h1 := (differentiable_sincKernel (u₀ - (m : ℝ))).hasDerivAt
    have h2 : HasDerivAt (fun u : ℝ ↦ u - (m : ℝ)) 1 u₀ := by
      simpa only [id_eq] using (hasDerivAt_id u₀).sub_const (m : ℝ)
    simpa only [Function.comp_apply, mul_one] using (h1.comp u₀ h2).const_mul (extendZero x m)
  have hlo : (⌊u₀⌋ : ℝ) < u₀ := lt_of_le_of_ne (Int.floor_le u₀) (Ne.symm hu₀)
  have hhi : u₀ < (⌊u₀⌋ : ℝ) + 1 := Int.lt_floor_add_one u₀
  refine hfixed.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hlo hhi] with u hu
  unfold windowedSincEval
  rw [Int.floor_eq_iff.mpr ⟨hu.1.le, hu.2⟩]

/-- **Source-note counterexample on two-sided differentiability of Equation (9) at integer
warping values (`main.tex:215-217, 289-291`)**: for `W = ttwWindowRadius = 10`, `T = 10`,
and constant unit signal `x = fun _ ↦ 1`, `windowedSincEval 10 x` has unequal left and
right derivatives at `u₀ = 0` (differing by `sinc'(-10) = -1 / 10 ≠ 0`), hence is not
two-sided differentiable at `0`. -/
theorem not_differentiableAt_windowedSincEval_zero_counterexample :
    let x : TimeSeries 10 := fun _ ↦ 1
    ¬ DifferentiableAt ℝ (windowedSincEval ttwWindowRadius x) 0 := by
  dsimp only
  intro hd
  let x : TimeSeries 10 := fun _ ↦ 1
  have h0not : (0 : ℤ) ∉ supportIcc 10 := by
    simp [supportIcc]
  have hval0 : windowedSincEval ttwWindowRadius x 0 = 0 := by
    have hz := windowedSincEval_intCast ttwWindowRadius x 0
    simp only [Int.cast_zero] at hz
    rw [hz, extendZero_of_notMem_supportIcc x h0not]
  let IL := Finset.Icc (-11 : ℤ) 9
  have hIL0 : ∑ m ∈ IL, extendZero x m * sincKernel (0 - (m : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [zero_sub, ← Int.cast_neg, sincKernel_intCast_eq_discreteDelta]
    unfold discreteDelta
    by_cases hm : m = 0
    · subst hm
      rw [extendZero_of_notMem_supportIcc x h0not, zero_mul]
    · have hneg : -m ≠ 0 := neg_ne_zero.mpr hm
      simp [hneg]
  have hright : HasDerivWithinAt (windowedSincEval ttwWindowRadius x)
      (windowedSincEvalDeriv ttwWindowRadius x 0) (Set.Ici 0) 0 :=
    hasDerivWithinAt_Ici_windowedSincEval ttwWindowRadius x 0
  have hleft_fixed : HasDerivAt
      (fun u : ℝ ↦ ∑ m ∈ IL, extendZero x m * sincKernel (u - (m : ℝ)))
      (∑ m ∈ IL, extendZero x m * deriv sincKernel (0 - (m : ℝ))) 0 := by
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    have h1 := (differentiable_sincKernel (0 - (m : ℝ))).hasDerivAt
    have h2 : HasDerivAt (fun u : ℝ ↦ u - (m : ℝ)) 1 0 := by
      simpa only [id_eq] using (hasDerivAt_id 0).sub_const (m : ℝ)
    simpa only [Function.comp_apply, mul_one] using (h1.comp 0 h2).const_mul (extendZero x m)
  have hleft : HasDerivWithinAt (windowedSincEval ttwWindowRadius x)
      (∑ m ∈ IL, extendZero x m * deriv sincKernel (0 - (m : ℝ))) (Set.Iic 0) 0 := by
    refine hleft_fixed.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hval0.trans hIL0.symm)
    filter_upwards [Ioc_mem_nhdsLE (by norm_num : (-1 : ℝ) < 0)] with u hu
    by_cases hu0 : u = 0
    · subst hu0
      exact hval0.trans hIL0.symm
    · have hult : u < 0 := lt_of_le_of_ne hu.2 hu0
      unfold windowedSincEval ttwWindowRadius
      have hfl : ⌊u⌋ = -1 := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨hu.1.le, by linarith⟩
      rw [hfl]
      rfl
  have hEqR : deriv (windowedSincEval ttwWindowRadius x) 0 =
      windowedSincEvalDeriv ttwWindowRadius x 0 := by
    have h1 := (hd.hasDerivAt.hasDerivWithinAt (s := Set.Ici 0)).derivWithin
      (uniqueDiffWithinAt_Ici 0)
    have h2 := hright.derivWithin (uniqueDiffWithinAt_Ici 0)
    exact h1.symm.trans h2
  have hEqL : deriv (windowedSincEval ttwWindowRadius x) 0 =
      ∑ m ∈ IL, extendZero x m * deriv sincKernel (0 - (m : ℝ)) := by
    have h1 := (hd.hasDerivAt.hasDerivWithinAt (s := Set.Iic 0)).derivWithin
      (uniqueDiffWithinAt_Iic 0)
    have h2 := hleft.derivWithin (uniqueDiffWithinAt_Iic 0)
    exact h1.symm.trans h2
  have hRL : windowedSincEvalDeriv ttwWindowRadius x 0 =
      ∑ m ∈ IL, extendZero x m * deriv sincKernel (0 - (m : ℝ)) :=
    hEqR.symm.trans hEqL
  unfold windowedSincEvalDeriv ttwWindowRadius at hRL
  rw [Int.floor_zero] at hRL
  have hIR_split : Finset.Icc (0 - ((10 : ℕ) : ℤ)) (0 + ((10 : ℕ) : ℤ)) =
      insert (10 : ℤ) (Finset.Icc (-10 : ℤ) 9) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hIL_split : IL = insert (-11 : ℤ) (Finset.Icc (-10 : ℤ) 9) := by
    ext m
    simp only [IL, Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIR_split, Finset.sum_insert (by simp), hIL_split, Finset.sum_insert (by simp)] at hRL
  have hext_neg11 : extendZero x (-11 : ℤ) = 0 := by
    apply extendZero_of_notMem_supportIcc
    simp [supportIcc]
  have hext_10 : extendZero x (10 : ℤ) = 1 := by
    have h10 : (10 : ℤ) = sampleInt (⟨9, by decide⟩ : Fin 10) := by
      simp [sampleInt]
    rw [h10, extendZero_sampleInt]
  rw [hext_neg11, zero_mul, zero_add, hext_10, one_mul] at hRL
  have hd10 : deriv sincKernel (-10 : ℝ) = 0 := by
    have h0 : deriv sincKernel (0 - ((10 : ℤ) : ℝ)) = 0 := by linarith
    simpa [zero_sub] using h0
  have hval10 : deriv sincKernel (-10 : ℝ) = -(1 / 10 : ℝ) := by
    rw [show (-10 : ℝ) = ((-10 : ℤ) : ℝ) by norm_num]
    unfold sincKernel
    rw [deriv_normalizedSinc_intCast_of_ne_zero (by decide : (-10 : ℤ) ≠ 0)]
    norm_num
  linarith

end Papers.arxiv_1903_09245

end
