module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Danumjaya, K. Balaje, "Discontinuous
   Galerkin Finite Element Methods for 1D Rosenau Equation", arXiv:1911.12795v1,
   https://arxiv.org/abs/1911.12795v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.HessianDualityError
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Rosenau 1D Discontinuous Galerkin Formulation, Coercivity, and Continuity

This module defines the problem-specific polynomial flux, quasi-uniform mesh predicate,
global-mesh-scaled IPDG energy norm `‖·‖_ℰ`, and symmetric interior penalty bilinear form
`B(·, ·)` of Danumjaya and Balaje (`arXiv:1911.12795v1`, Sections 1–3), and proves:

1. Differentiability and smoothness of the Rosenau polynomial flux
   `f(u) = ∑_i (c_i / (p_i + 1)) u^{p_i + 1}`.
2. Mesh-scale comparisons on `γ`-quasi-uniform meshes for `β ≥ 3`.
3. Discrete coercivity `(1 / 2) ‖v‖_ℰ² ≤ B(v, v)` and discrete continuity
   `|B(w, v)| ≤ C_cont ‖w‖_ℰ ‖v‖_ℰ` on `BrokenHsPolySpace hx s k` for `β ≥ 3`.

Broken 1D Poincaré, `L^∞` trace, polynomial inverse trace, and mixed-order fourth-order
integration-by-parts consistency bounds live in
`Papers.arxiv_1911_12795.RosenauBounds`.

## Main declarations

* `rosenauNonlin`, `hasDerivAt_rosenauNonlin`, `contDiff_rosenauNonlin`
* `IsQuasiUniform`, `isQuasiUniform_iff`, `meshSize_le_sub`, `sum_cellWidth_eq_sub`
* `rosenauEnergyNormSq`, `rosenauEnergyNorm`, `eq_zero_of_rosenauEnergyNormSq_eq_zero`
* `rosenauBilinear`, `rosenauBilinear_apply`, `rosenauBilinear_symm`
* `exists_rosenauBilinear_coercive`, `exists_rosenauBilinear_cont_on_poly`

## Source correspondence

* `main.tex` (`arXiv:1911.12795v1`):
  - Eq. (1.1)–Eq. (1.3) (lines 71–86): `rosenauNonlin`, `hasDerivAt_rosenauNonlin`.
  - Eq. (2.8) (lines 245–266): `rosenauBilinear`, `rosenauBilinear_apply`,
    `rosenauBilinear_symm`.
  - Section 3.1 (lines 372–383): `rosenauEnergyNormSq`, `rosenauEnergyNorm`,
    `exists_rosenauBilinear_coercive`, `exists_rosenauBilinear_cont_on_poly`.

-/

public section

noncomputable section

namespace Papers.arxiv_1911_12795

open Filter MeasureTheory NumericalAnalysis.DiscontinuousGalerkin Polynomial Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Rosenau Polynomial Flux -/

/-- Polynomial nonlinearity `f(u) = ∑_{i=1}^m (c_i / (p_i + 1)) u^{p_i + 1}` of the 1D Rosenau
equation. -/
def rosenauNonlin {m : ℕ} (c : Fin m → ℝ) (p : Fin m → ℕ) (u : ℝ) : ℝ :=
  ∑ i : Fin m, (c i / ((p i : ℝ) + 1)) * u ^ (p i + 1)

/-- Pointwise evaluation formula for `rosenauNonlin`. -/
@[simp] theorem rosenauNonlin_apply {m : ℕ} (c : Fin m → ℝ) (p : Fin m → ℕ) (u : ℝ) :
    rosenauNonlin c p u = ∑ i : Fin m, (c i / ((p i : ℝ) + 1)) * u ^ (p i + 1) := by
  rw [rosenauNonlin]

/-- Exact derivative `f'(u) = ∑_i c_i u^{p_i}` of `rosenauNonlin`. -/
theorem hasDerivAt_rosenauNonlin {m : ℕ} (c : Fin m → ℝ) (p : Fin m → ℕ) (u : ℝ) :
    HasDerivAt (rosenauNonlin c p) (∑ i : Fin m, c i * u ^ p i) u := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (fun y : ℝ ↦ (c i / ((p i : ℝ) + 1)) * y ^ (p i + 1)) (c i * u ^ p i) u := by
    intro i _
    have hp : (p i : ℝ) + 1 ≠ 0 := by positivity
    have hmul := (hasDerivAt_pow (p i + 1) u).const_mul (c i / ((p i : ℝ) + 1))
    convert hmul using 1
    push_cast
    field_simp [hp]
  have hfun : rosenauNonlin c p = fun y ↦ ∑ i : Fin m, (c i / ((p i : ℝ) + 1)) * y ^ (p i + 1) :=
    funext fun y ↦ rosenauNonlin_apply c p y
  rw [hfun]
  exact HasDerivAt.fun_sum hterm

/-- Smoothness (`C^∞`) of the polynomial flux `rosenauNonlin c p`. -/
theorem contDiff_rosenauNonlin {m : ℕ} (c : Fin m → ℝ) (p : Fin m → ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (rosenauNonlin c p) := by
  have hfun : rosenauNonlin c p = fun y ↦ ∑ i : Fin m, (c i / ((p i : ℝ) + 1)) * y ^ (p i + 1) :=
    funext fun y ↦ rosenauNonlin_apply c p y
  rw [hfun]
  exact ContDiff.sum fun i _ ↦ ContDiff.mul contDiff_const (contDiff_id.pow (p i + 1))

/-! ### 2. Quasi-Uniform Mesh Predicate and Mesh-Scale Comparisons -/

/-- A strict interval subdivision `x` of `(a, b)` is `γ`-quasi-uniform (`γ > 0`) if the maximum
cell width `meshSize hx` is at most `γ` times every individual cell width `cellWidth hx i`. -/
def IsQuasiUniform {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ i : Fin N, meshSize hx ≤ γ * cellWidth hx i

/-- Characterization of `IsQuasiUniform`. -/
@[simp] theorem isQuasiUniform_iff {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (γ : ℝ) :
    IsQuasiUniform hx γ ↔ 0 < γ ∧ ∀ i : Fin N, meshSize hx ≤ γ * cellWidth hx i := Iff.rfl

/-- Positivity of the quasi-uniformity constant `γ`. -/
theorem IsQuasiUniform.pos {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    {hx : Order.IsStrictIntervalSubdivision x a b} {γ : ℝ} (hγ : IsQuasiUniform hx γ) :
    0 < γ := hγ.1

/-- On any strict subdivision of `(a, b)`, `meshSize hx ≤ b - a`. -/
theorem meshSize_le_sub {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) :
    meshSize hx ≤ b - a := by
  rw [meshSize_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  rw [cellWidth_def]
  have h1 : a ≤ x i.castSucc := (hx.isIntervalSubdivision.mem_Icc i.castSucc).1
  have h2 : x i.succ ≤ b := (hx.isIntervalSubdivision.mem_Icc i.succ).2
  linarith

/-- On a `γ`-quasi-uniform mesh, `meshSize hx ≤ γ * nodeLengthScale hx n` at every node `n`. -/
theorem IsQuasiUniform.meshSize_le_mul_nodeLengthScale {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} {hx : Order.IsStrictIntervalSubdivision x a b} {γ : ℝ}
    (hγ : IsQuasiUniform hx γ) (n : Fin (N + 1)) :
    meshSize hx ≤ γ * nodeLengthScale hx n := by
  rw [nodeLengthScale_def]
  split_ifs
  · exact hγ.2 _
  · exact (le_min (hγ.2 _) (hγ.2 _)).trans_eq (mul_min_of_nonneg _ _ hγ.1.le).symm
  · exact hγ.2 _

/-- Every nodal length scale is at most the global mesh size `meshSize hx`. -/
theorem nodeLengthScale_le_meshSize {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (n : Fin (N + 1)) :
    nodeLengthScale hx n ≤ meshSize hx := by
  rw [nodeLengthScale_def]
  split_ifs
  · exact cellWidth_le_meshSize hx _
  · exact (min_le_left _ _).trans (cellWidth_le_meshSize hx _)
  · exact cellWidth_le_meshSize hx _

/-- Telescoping sum of cell widths equals `b - a`. -/
theorem sum_cellWidth_eq_sub {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) :
    ∑ i : Fin N, cellWidth hx i = b - a := by
  have h := Order.sum_sub_apply_of_endpoints (f := id)
    hx.isIntervalSubdivision.apply_zero hx.isIntervalSubdivision.apply_last
  simpa [cellWidth_def] using h

/-- On a `γ`-quasi-uniform mesh, `(N : ℝ) * meshSize hx ≤ γ * (b - a)`. -/
theorem IsQuasiUniform.card_mul_meshSize_le {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    {hx : Order.IsStrictIntervalSubdivision x a b} {γ : ℝ} (hγ : IsQuasiUniform hx γ) :
    (N : ℝ) * meshSize hx ≤ γ * (b - a) := by
  calc (N : ℝ) * meshSize hx = ∑ _i : Fin N, meshSize hx := by simp
    _ ≤ ∑ i : Fin N, γ * cellWidth hx i := Finset.sum_le_sum fun i _ ↦ hγ.2 i
    _ = γ * ∑ i : Fin N, cellWidth hx i := (Finset.mul_sum ..).symm
    _ = γ * (b - a) := by rw [sum_cellWidth_eq_sub hx]

/-! ### 3. Paper Energy Norm `‖·‖_ℰ` and IPDG Bilinear Form `B(·, ·)` -/

/-- Squared paper DG energy norm
`‖v‖_ℰ² = ∑_i ∫_{I_i} (v'')² + ∑_n (σ₀ / h^β) [v(x_n)]² + ∑_n (σ₁ / h) [v'(x_n)]²`,
where `h = meshSize hx` is the global mesh size. -/
def rosenauEnergyNormSq {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ}
    (v : BrokenHs hx s) : ℝ :=
  (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
    (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) ^ 2) +
  ∑ n : Fin (N + 1),
    (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v) ^ 2 +
      σ₁ / meshSize hx * (nodeJump hx 1 n v) ^ 2)

/-- Definitional formula for `rosenauEnergyNormSq`. -/
theorem rosenauEnergyNormSq_def {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ} (v : BrokenHs hx s) :
    rosenauEnergyNormSq hx β σ₀ σ₁ v =
      (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) ^ 2) +
      ∑ n : Fin (N + 1),
        (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v) ^ 2 +
          σ₁ / meshSize hx * (nodeJump hx 1 n v) ^ 2) := by
  rw [rosenauEnergyNormSq]

/-- Nonnegativity of `rosenauEnergyNormSq` for `σ₀, σ₁ ≥ 0`. -/
theorem rosenauEnergyNormSq_nonneg {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β : ℝ) {σ₀ σ₁ : ℝ}
    (hσ₀ : 0 ≤ σ₀) (hσ₁ : 0 ≤ σ₁) {s : ℝ} (v : BrokenHs hx s) :
    0 ≤ rosenauEnergyNormSq hx β σ₀ σ₁ v := by
  rw [rosenauEnergyNormSq_def]
  have hh := meshSize_pos hx
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ ?_)
  have hpow : 0 ≤ (meshSize hx) ^ β := Real.rpow_nonneg hh.le β
  positivity

/-- Vanishing of `rosenauEnergyNormSq` at `0`. -/
@[simp] theorem rosenauEnergyNormSq_zero {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ} :
    rosenauEnergyNormSq hx β σ₀ σ₁ (0 : BrokenHs hx s) = 0 := by
  rw [rosenauEnergyNormSq_def]
  simp only [map_zero, ZeroMemClass.coe_zero, zero_pow two_ne_zero, mul_zero, add_zero,
    Finset.sum_const_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hae : (fun t ↦ (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
      (brokenCell hx i (0 : BrokenHs hx s)).1 t) ^ 2) =ᵐ[
      volume.restrict (Ioo (x i.castSucc) (x i.succ))] fun _ ↦ (0 : ℝ) := by
    rw [map_zero, ZeroMemClass.coe_zero, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (x i.castSucc) (x i.succ)))] with t ht
    rw [ht, Pi.zero_apply]; norm_num
  rw [map_zero, ZeroMemClass.coe_zero, map_zero] at hae
  exact (integral_congr_ae hae).trans (MeasureTheory.integral_zero _ _)

/-- Evenness of `rosenauEnergyNormSq`: `‖-v‖_ℰ² = ‖v‖_ℰ²`. -/
@[simp] theorem rosenauEnergyNormSq_neg {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ} (v : BrokenHs hx s) :
    rosenauEnergyNormSq hx β σ₀ σ₁ (-v) = rosenauEnergyNormSq hx β σ₀ σ₁ v := by
  rw [rosenauEnergyNormSq_def, rosenauEnergyNormSq_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    set dv := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1
    have hae : (fun t ↦ (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
        (brokenCell hx i (-v)).1 t) ^ 2) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
        fun t ↦ (dv t) ^ 2 := by
      rw [map_neg, NegMemClass.coe_neg, map_neg]
      filter_upwards [Lp.coeFn_neg dv] with t ht
      change ((-dv : Lp ℝ 2 _) t) ^ 2 = (dv t) ^ 2
      rw [ht, Pi.neg_apply, neg_sq]
    exact integral_congr_ae hae
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [map_neg, neg_sq]

/-- Quadratic triangle inequality `‖v - w‖_ℰ² ≤ 2 ‖v‖_ℰ² + 2 ‖w‖_ℰ²`. -/
theorem rosenauEnergyNormSq_sub_le {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β : ℝ) {σ₀ σ₁ : ℝ}
    (hσ₀ : 0 ≤ σ₀) (hσ₁ : 0 ≤ σ₁) {s : ℝ} (v w : BrokenHs hx s) :
    rosenauEnergyNormSq hx β σ₀ σ₁ (v - w) ≤
      2 * rosenauEnergyNormSq hx β σ₀ σ₁ v + 2 * rosenauEnergyNormSq hx β σ₀ σ₁ w := by
  rw [rosenauEnergyNormSq_def, rosenauEnergyNormSq_def, rosenauEnergyNormSq_def]
  have hh := meshSize_pos hx
  have hpow : 0 ≤ (meshSize hx) ^ β := Real.rpow_nonneg hh.le β
  have hvol : (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i (v - w)).1 t) ^ 2) ≤
      2 * (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) ^ 2) +
      2 * (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1 t) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    set dv := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1
    set dw := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1
    have hmem_v : Integrable (fun t ↦ (dv t) ^ 2)
        (volume.restrict (Ioo (x i.castSucc) (x i.succ))) := by
      have h := (Lp.memLp dv).integrable_mul (Lp.memLp dv)
      exact h.congr (ae_of_all _ fun t ↦ by simp [sq])
    have hmem_w : Integrable (fun t ↦ (dw t) ^ 2)
        (volume.restrict (Ioo (x i.castSucc) (x i.succ))) := by
      have h := (Lp.memLp dw).integrable_mul (Lp.memLp dw)
      exact h.congr (ae_of_all _ fun t ↦ by simp [sq])
    have hae : (fun t ↦ (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
        (brokenCell hx i (v - w)).1 t) ^ 2) =ᵐ[volume.restrict (Ioo (x i.castSucc) (x i.succ))]
        fun t ↦ (dv t - dw t) ^ 2 := by
      rw [map_sub, AddSubgroupClass.coe_sub, map_sub]
      filter_upwards [Lp.coeFn_sub dv dw] with t ht
      change ((dv - dw : Lp ℝ 2 _) t) ^ 2 = (dv t - dw t) ^ 2
      rw [ht, Pi.sub_apply]
    rw [integral_congr_ae hae, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hmem_v.const_mul 2) (hmem_w.const_mul 2)]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((hmem_v.const_mul 2).add (hmem_w.const_mul 2)) (ae_of_all _ fun t ↦ ?_)
    nlinarith [sq_nonneg (dv t + dw t)]
  have hpen : (∑ n : Fin (N + 1),
      (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n (v - w)) ^ 2 +
        σ₁ / meshSize hx * (nodeJump hx 1 n (v - w)) ^ 2)) ≤
      2 * (∑ n : Fin (N + 1),
        (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v) ^ 2 +
          σ₁ / meshSize hx * (nodeJump hx 1 n v) ^ 2)) +
      2 * (∑ n : Fin (N + 1),
        (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n w) ^ 2 +
          σ₁ / meshSize hx * (nodeJump hx 1 n w) ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [map_sub, map_sub]
    have h0 : 0 ≤ σ₀ / (meshSize hx) ^ β := div_nonneg hσ₀ hpow
    have h1 : 0 ≤ σ₁ / meshSize hx := div_nonneg hσ₁ hh.le
    nlinarith [sq_nonneg (nodeJump hx 0 n v + nodeJump hx 0 n w),
      sq_nonneg (nodeJump hx 1 n v + nodeJump hx 1 n w)]
  linarith

/-- Paper DG energy norm `‖v‖_ℰ = √(rosenauEnergyNormSq hx β σ₀ σ₁ v)`. -/
def rosenauEnergyNorm {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ}
    (v : BrokenHs hx s) : ℝ :=
  Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ v)

/-- Definitional formula for `rosenauEnergyNorm`. -/
theorem rosenauEnergyNorm_def {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ} (v : BrokenHs hx s) :
    rosenauEnergyNorm hx β σ₀ σ₁ v = Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ v) := by
  rw [rosenauEnergyNorm]

/-- Nonnegativity of `rosenauEnergyNorm`. -/
theorem rosenauEnergyNorm_nonneg {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ} (v : BrokenHs hx s) :
    0 ≤ rosenauEnergyNorm hx β σ₀ σ₁ v :=
  Real.sqrt_nonneg _

/-- Positive definiteness of `rosenauEnergyNormSq` on `BrokenHsPolySpace hx s k` for
`σ₀, σ₁ > 0`. -/
theorem eq_zero_of_rosenauEnergyNormSq_eq_zero {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) (β : ℝ)
    {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) {s : ℝ} (hs : 7 / 2 < s) {k : ℕ}
    (v : BrokenHsPolySpace hx s k) (hz : rosenauEnergyNormSq hx β σ₀ σ₁ v.1 = 0) :
    v = 0 := by
  have hh := meshSize_pos hx
  have hpow : 0 < (meshSize hx) ^ β := Real.rpow_pos_of_pos hh β
  rw [rosenauEnergyNormSq_def] at hz
  have hvol_nn : 0 ≤ ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hpen_nn : 0 ≤ ∑ n : Fin (N + 1),
      (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v.1) ^ 2 +
        σ₁ / meshSize hx * (nodeJump hx 1 n v.1) ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hvol0 : ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t) ^ 2 = 0 := by
    linarith
  have hpen0 : ∑ n : Fin (N + 1),
      (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v.1) ^ 2 +
        σ₁ / meshSize hx * (nodeJump hx 1 n v.1) ^ 2) = 0 := by
    linarith
  have hj0 : ∀ n : Fin (N + 1), nodeJump hx 0 n v.1 = 0 := fun n ↦ by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)).mp hpen0 n
      (Finset.mem_univ n)
    have h1 : σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v.1) ^ 2 = 0 := by
      have : 0 ≤ σ₁ / meshSize hx * (nodeJump hx 1 n v.1) ^ 2 := by positivity
      have : 0 ≤ σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v.1) ^ 2 := by positivity
      linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (div_pos hσ₀ hpow).ne')
  have hj1 : ∀ n : Fin (N + 1), nodeJump hx 1 n v.1 = 0 := fun n ↦ by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)).mp hpen0 n
      (Finset.mem_univ n)
    have h1 : σ₁ / meshSize hx * (nodeJump hx 1 n v.1) ^ 2 = 0 := by
      have : 0 ≤ σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v.1) ^ 2 := by positivity
      have : 0 ≤ σ₁ / meshSize hx * (nodeJump hx 1 n v.1) ^ 2 := by positivity
      linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (div_pos hσ₁ hh).ne')
  apply eq_zero_of_dgBiharmonicNormSq_eq_zero hx hσ₀ hσ₁ hs v
  rw [dgBiharmonicNormSq_def, hvol0, zero_add]
  exact Finset.sum_eq_zero fun n _ ↦ by rw [hj0 n, hj1 n]; ring

private noncomputable def nodeJumpRankOne {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (j : ℕ) (w : Fin (N + 1) → ℝ) :
    BrokenHs hx s →ₗ[ℝ] BrokenHs hx s →ₗ[ℝ] ℝ :=
  ∑ n : Fin (N + 1), LinearMap.compl₂ (LinearMap.mul ℝ ℝ ∘ₗ (w n • nodeJump hx j n))
    (nodeJump hx j n)

@[simp] private lemma nodeJumpRankOne_apply {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (j : ℕ) (w : Fin (N + 1) → ℝ)
    (u v : BrokenHs hx s) :
    nodeJumpRankOne hx j w u v = ∑ n : Fin (N + 1), w n * (nodeJump hx j n u * nodeJump hx j n v) :=
  by simp [nodeJumpRankOne, mul_assoc]

/-- Symmetric interior penalty DG bilinear form `B(u, v) = A(u, v) + J^{σ₀}(u, v) + J^{σ₁}(u, v)`
of Danumjaya--Balaje (`Eq:n2.4`), using global mesh size `h = meshSize hx` in the penalty weights
`σ₀ / h^β` and `σ₁ / h`. -/
def rosenauBilinear {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ} :
    BrokenHs hx s →ₗ[ℝ] BrokenHs hx s →ₗ[ℝ] ℝ :=
  biharmonicIPBilinear hx (-1) 0 0 +
    nodeJumpRankOne hx 0 (fun _ ↦ σ₀ / (meshSize hx) ^ β) +
    nodeJumpRankOne hx 1 (fun _ ↦ σ₁ / meshSize hx)

/-- Explicit expanded formula for `rosenauBilinear hx β σ₀ σ₁ w v` matching `Eq:n2.4`. -/
theorem rosenauBilinear_apply {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ}
    (w v : BrokenHs hx s) :
    rosenauBilinear hx β σ₀ σ₁ w v =
      (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1 t *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) +
      (∑ n : Fin (N + 1),
        (nodeAvg hx 3 n w * nodeJump hx 0 n v + nodeAvg hx 3 n v * nodeJump hx 0 n w)) -
      (∑ n : Fin (N + 1),
        (nodeAvg hx 2 n w * nodeJump hx 1 n v + nodeAvg hx 2 n v * nodeJump hx 1 n w)) +
      (∑ n : Fin (N + 1),
        (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n w * nodeJump hx 0 n v) +
          σ₁ / meshSize hx * (nodeJump hx 1 n w * nodeJump hx 1 n v))) := by
  rw [rosenauBilinear]
  simp only [LinearMap.add_apply, biharmonicIPBilinear_apply, nodeJumpRankOne_apply,
    zero_mul, add_zero, Finset.sum_const_zero]
  have h1 : (∑ n : Fin (N + 1),
      (nodeAvg hx 3 n w * nodeJump hx 0 n v - (-1) * (nodeAvg hx 3 n v * nodeJump hx 0 n w))) =
      ∑ n : Fin (N + 1),
        (nodeAvg hx 3 n w * nodeJump hx 0 n v + nodeAvg hx 3 n v * nodeJump hx 0 n w) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ n : Fin (N + 1),
      (nodeAvg hx 2 n w * nodeJump hx 1 n v - (-1) * (nodeAvg hx 2 n v * nodeJump hx 1 n w))) =
      ∑ n : Fin (N + 1),
        (nodeAvg hx 2 n w * nodeJump hx 1 n v + nodeAvg hx 2 n v * nodeJump hx 1 n w) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : (∑ n : Fin (N + 1),
      (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n w * nodeJump hx 0 n v) +
        σ₁ / meshSize hx * (nodeJump hx 1 n w * nodeJump hx 1 n v))) =
      (∑ n : Fin (N + 1), σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n w * nodeJump hx 0 n v)) +
      ∑ n : Fin (N + 1), σ₁ / meshSize hx * (nodeJump hx 1 n w * nodeJump hx 1 n v) :=
    Finset.sum_add_distrib
  rw [h1, h2, h3]
  ring

/-- Symmetry of `rosenauBilinear`: `B(w, v) = B(v, w)`. -/
theorem rosenauBilinear_symm {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (β σ₀ σ₁ : ℝ) {s : ℝ}
    (w v : BrokenHs hx s) :
    rosenauBilinear hx β σ₀ σ₁ w v = rosenauBilinear hx β σ₀ σ₁ v w := by
  rw [rosenauBilinear_apply, rosenauBilinear_apply]
  have hvol : (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1 t *
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t) =
      ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v).1 t *
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w).1 t :=
    Finset.sum_congr rfl fun _ _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hs1 : (∑ n : Fin (N + 1),
      (nodeAvg hx 3 n w * nodeJump hx 0 n v + nodeAvg hx 3 n v * nodeJump hx 0 n w)) =
      ∑ n : Fin (N + 1),
        (nodeAvg hx 3 n v * nodeJump hx 0 n w + nodeAvg hx 3 n w * nodeJump hx 0 n v) :=
    Finset.sum_congr rfl fun _ _ ↦ add_comm _ _
  have hs2 : (∑ n : Fin (N + 1),
      (nodeAvg hx 2 n w * nodeJump hx 1 n v + nodeAvg hx 2 n v * nodeJump hx 1 n w)) =
      ∑ n : Fin (N + 1),
        (nodeAvg hx 2 n v * nodeJump hx 1 n w + nodeAvg hx 2 n w * nodeJump hx 1 n v) :=
    Finset.sum_congr rfl fun _ _ ↦ add_comm _ _
  have hs3 : (∑ n : Fin (N + 1),
      (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n w * nodeJump hx 0 n v) +
        σ₁ / meshSize hx * (nodeJump hx 1 n w * nodeJump hx 1 n v))) =
      ∑ n : Fin (N + 1),
        (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v * nodeJump hx 0 n w) +
          σ₁ / meshSize hx * (nodeJump hx 1 n v * nodeJump hx 1 n w)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hvol, hs1, hs2, hs3]

/-! ### 4. Penalty Weight Comparison, Discrete Coercivity, and Continuity (`β ≥ 3`) -/

private lemma inv_nodeLengthScale_cubed_le_inv_meshSize_rpow {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) {γ β : ℝ}
    (hγ : IsQuasiUniform hx γ) (hβ : 3 ≤ β) (n : Fin (N + 1)) :
    (nodeLengthScale hx n)⁻¹ ^ 3 ≤
      γ ^ 3 * (max (b - a) 1) ^ (β - 3) / (meshSize hx) ^ β := by
  have hh := meshSize_pos hx
  have hhn := nodeLengthScale_pos hx n
  have hγ_pos := hγ.1
  have hscale : meshSize hx ≤ γ * nodeLengthScale hx n := hγ.meshSize_le_mul_nodeLengthScale n
  have hinv : (nodeLengthScale hx n)⁻¹ ≤ γ / meshSize hx := by
    rw [le_div_iff₀ hh, inv_mul_eq_div, div_le_iff₀ hhn]; linarith
  have hpow3 : (nodeLengthScale hx n)⁻¹ ^ 3 ≤ γ ^ 3 / (meshSize hx) ^ 3 := by
    have h := pow_le_pow_left₀ (inv_nonneg.mpr hhn.le) hinv 3
    rwa [div_pow] at h
  have hmax : meshSize hx ≤ max (b - a) 1 := (meshSize_le_sub hx).trans (le_max_left _ _)
  have hmax_pos : 0 < max (b - a) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hrpow : (meshSize hx) ^ (β - 3) ≤ (max (b - a) 1) ^ (β - 3) :=
    Real.rpow_le_rpow hh.le hmax (by linarith)
  have hsplit : (meshSize hx) ^ β = (meshSize hx) ^ (3 : ℝ) * (meshSize hx) ^ (β - 3) := by
    rw [← Real.rpow_add hh]; ring_nf
  have hpow3_eq : (meshSize hx) ^ (3 : ℝ) = (meshSize hx) ^ (3 : ℕ) := by norm_cast
  have hden_pos : 0 < (meshSize hx) ^ β := Real.rpow_pos_of_pos hh β
  calc (nodeLengthScale hx n)⁻¹ ^ 3 ≤ γ ^ 3 / (meshSize hx) ^ 3 := hpow3
    _ = γ ^ 3 * (meshSize hx) ^ (β - 3) / (meshSize hx) ^ β := by
        rw [hsplit, hpow3_eq]
        have h1 : (meshSize hx) ^ (β - 3) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
        have h2 : (meshSize hx) ^ (3 : ℕ) ≠ 0 := (pow_pos hh 3).ne'
        field_simp [h1, h2]
    _ ≤ γ ^ 3 * (max (b - a) 1) ^ (β - 3) / (meshSize hx) ^ β := by gcongr

private lemma inv_nodeLengthScale_le_mul_inv_meshSize {N : ℕ} [NeZero N] {a b : ℝ}
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) {γ : ℝ}
    (hγ : IsQuasiUniform hx γ) (n : Fin (N + 1)) :
    (nodeLengthScale hx n)⁻¹ ≤ γ / meshSize hx := by
  have hh := meshSize_pos hx
  have hhn := nodeLengthScale_pos hx n
  rw [le_div_iff₀ hh, inv_mul_eq_div, div_le_iff₀ hhn]
  linarith [hγ.meshSize_le_mul_nodeLengthScale n]

/-- **Discrete coercivity of `rosenauBilinear` on `BrokenHsPolySpace hx s k`** (Section 3.1):
for any polynomial degree `k`, domain endpoints `a < b`, quasi-uniformity ratio `γ > 0`, and
superpenalty exponent `β ≥ 3`, there exist mesh-independent penalty thresholds `σ₀_min, σ₁_min > 0`
such that for all `σ₀ ≥ σ₀_min`, `σ₁ ≥ σ₁_min`, and `v ∈ BrokenHsPolySpace hx s k` (`s > 7/2`),
`(1 / 2) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤ rosenauBilinear hx β σ₀ σ₁ v.1 v.1`. -/
theorem exists_rosenauBilinear_coercive (k : ℕ) {a b γ β : ℝ} (hγ_pos : 0 < γ) (hβ : 3 ≤ β) :
    ∃ σ₀_min > 0, ∃ σ₁_min > 0,
      ∀ {σ₀ σ₁ : ℝ}, σ₀_min ≤ σ₀ → σ₁_min ≤ σ₁ →
      ∀ {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
        (hx : Order.IsStrictIntervalSubdivision x a b),
        IsQuasiUniform hx γ →
      ∀ {s : ℝ} (_hs : 7 / 2 < s) (v : BrokenHsPolySpace hx s k),
        (1 / 2 : ℝ) * rosenauEnergyNormSq hx β σ₀ σ₁ v.1 ≤
          rosenauBilinear hx β σ₀ σ₁ v.1 v.1 := by
  obtain ⟨C₁, hC₁_pos, havg3⟩ := exists_sum_nodeAvg_sq_le_volume (k := k) (m := 1) le_rfl
  obtain ⟨C₀, hC₀_pos, havg2⟩ := exists_sum_nodeAvg_sq_le_volume (k := k) (m := 0) (Nat.zero_le 1)
  set K₀ := γ ^ 3 * (max (b - a) 1) ^ (β - 3)
  have hmax_pos : 0 < max (b - a) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK₀_pos : 0 < K₀ := by positivity
  refine ⟨1 + 8 * C₁ * K₀, by positivity, 1 + 8 * C₀ * γ, by positivity,
    fun {σ₀ σ₁} hσ₀ hσ₁ {N} _ {x} hx hγ {s} hs v ↦ ?_⟩
  have hh := meshSize_pos hx
  have hpow : 0 < (meshSize hx) ^ β := Real.rpow_pos_of_pos hh β
  rw [rosenauBilinear_apply, rosenauEnergyNormSq_def]
  have hvol_eq : (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t *
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t) =
      ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
        (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦ (sq _).symm)
  rw [hvol_eq]
  set Vol := ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
    (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t) ^ 2
  have hy3 : ∀ n : Fin (N + 1),
      -(1 / (4 * C₁) * ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n v.1) ^ 2) +
        4 * C₁ * ((nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n v.1) ^ 2)) ≤
      nodeAvg hx 3 n v.1 * nodeJump hx 0 n v.1 + nodeAvg hx 3 n v.1 * nodeJump hx 0 n v.1 := by
    intro n
    have hn_pos := nodeLengthScale_pos hx n
    have hsq : 0 ≤ ((nodeLengthScale hx n) ^ 3 * nodeAvg hx 3 n v.1 +
        4 * C₁ * nodeJump hx 0 n v.1) ^ 2 / (4 * C₁ * (nodeLengthScale hx n) ^ 3) := by positivity
    have hid : ((nodeLengthScale hx n) ^ 3 * nodeAvg hx 3 n v.1 +
        4 * C₁ * nodeJump hx 0 n v.1) ^ 2 / (4 * C₁ * (nodeLengthScale hx n) ^ 3) =
        1 / (4 * C₁) * ((nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n v.1) ^ 2) +
          4 * C₁ * ((nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n v.1) ^ 2) +
          (nodeAvg hx 3 n v.1 * nodeJump hx 0 n v.1 +
            nodeAvg hx 3 n v.1 * nodeJump hx 0 n v.1) := by
      field_simp [hC₁_pos.ne', hn_pos.ne']; ring
    linarith
  have hy2 : ∀ n : Fin (N + 1),
      nodeAvg hx 2 n v.1 * nodeJump hx 1 n v.1 + nodeAvg hx 2 n v.1 * nodeJump hx 1 n v.1 ≤
      1 / (4 * C₀) * (nodeLengthScale hx n * (nodeAvg hx 2 n v.1) ^ 2) +
        4 * C₀ * ((nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v.1) ^ 2) := by
    intro n
    have hn_pos := nodeLengthScale_pos hx n
    have hsq : 0 ≤ (nodeLengthScale hx n * nodeAvg hx 2 n v.1 -
        4 * C₀ * nodeJump hx 1 n v.1) ^ 2 / (4 * C₀ * nodeLengthScale hx n) := by positivity
    have hid : (nodeLengthScale hx n * nodeAvg hx 2 n v.1 -
        4 * C₀ * nodeJump hx 1 n v.1) ^ 2 / (4 * C₀ * nodeLengthScale hx n) =
        1 / (4 * C₀) * (nodeLengthScale hx n * (nodeAvg hx 2 n v.1) ^ 2) +
          4 * C₀ * ((nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v.1) ^ 2) -
          (nodeAvg hx 2 n v.1 * nodeJump hx 1 n v.1 +
            nodeAvg hx 2 n v.1 * nodeJump hx 1 n v.1) := by
      field_simp [hC₀_pos.ne', hn_pos.ne']; ring
    linarith
  have hs3 : -(1 / (4 * C₁) * (∑ n : Fin (N + 1), (nodeLengthScale hx n) ^ 3 *
        (nodeAvg hx 3 n v.1) ^ 2) +
      4 * C₁ * (∑ n : Fin (N + 1), (nodeLengthScale hx n)⁻¹ ^ 3 *
        (nodeJump hx 0 n v.1) ^ 2)) ≤
      ∑ n : Fin (N + 1), (nodeAvg hx 3 n v.1 * nodeJump hx 0 n v.1 +
        nodeAvg hx 3 n v.1 * nodeJump hx 0 n v.1) := by
    have h := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ hy3 n
    rwa [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  have hs2 : ∑ n : Fin (N + 1), (nodeAvg hx 2 n v.1 * nodeJump hx 1 n v.1 +
        nodeAvg hx 2 n v.1 * nodeJump hx 1 n v.1) ≤
      1 / (4 * C₀) * (∑ n : Fin (N + 1), nodeLengthScale hx n * (nodeAvg hx 2 n v.1) ^ 2) +
      4 * C₀ * (∑ n : Fin (N + 1), (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v.1) ^ 2) := by
    have h := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ hy2 n
    calc ∑ n : Fin (N + 1), (nodeAvg hx 2 n v.1 * nodeJump hx 1 n v.1 +
            nodeAvg hx 2 n v.1 * nodeJump hx 1 n v.1)
        ≤ ∑ n : Fin (N + 1), (1 / (4 * C₀) * (nodeLengthScale hx n * (nodeAvg hx 2 n v.1) ^ 2) +
            4 * C₀ * ((nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v.1) ^ 2)) := h
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hb3 : 1 / (4 * C₁) * (∑ n : Fin (N + 1), (nodeLengthScale hx n) ^ 3 *
      (nodeAvg hx 3 n v.1) ^ 2) ≤ (1 / 4 : ℝ) * Vol := by
    refine (mul_le_mul_of_nonneg_left (havg3 hx hs v) (by positivity)).trans_eq ?_
    change 1 / (4 * C₁) * (C₁ * Vol) = (1 / 4 : ℝ) * Vol; field_simp [hC₁_pos.ne']
  have hb2 : 1 / (4 * C₀) * (∑ n : Fin (N + 1), nodeLengthScale hx n *
      (nodeAvg hx 2 n v.1) ^ 2) ≤ (1 / 4 : ℝ) * Vol := by
    have havg2' : ∑ n : Fin (N + 1), nodeLengthScale hx n * (nodeAvg hx 2 n v.1) ^ 2 ≤
        C₀ * Vol := by simpa using havg2 hx hs v
    refine (mul_le_mul_of_nonneg_left havg2' (by positivity)).trans_eq ?_
    field_simp [hC₀_pos.ne']
  have hpen_dom : (1 / 2 : ℝ) * (∑ n : Fin (N + 1),
      (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v.1) ^ 2 +
        σ₁ / meshSize hx * (nodeJump hx 1 n v.1) ^ 2)) +
      4 * C₁ * (∑ n : Fin (N + 1),
        (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n v.1) ^ 2) +
      4 * C₀ * (∑ n : Fin (N + 1),
        (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v.1) ^ 2) ≤
      ∑ n : Fin (N + 1),
        (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v.1 * nodeJump hx 0 n v.1) +
          σ₁ / meshSize hx * (nodeJump hx 1 n v.1 * nodeJump hx 1 n v.1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have h3n := inv_nodeLengthScale_cubed_le_inv_meshSize_rpow hx hγ hβ n
    have h1n := inv_nodeLengthScale_le_mul_inv_meshSize hx hγ n
    have hsq0 : nodeJump hx 0 n v.1 * nodeJump hx 0 n v.1 = (nodeJump hx 0 n v.1) ^ 2 := (sq _).symm
    have hsq1 : nodeJump hx 1 n v.1 * nodeJump hx 1 n v.1 = (nodeJump hx 1 n v.1) ^ 2 := (sq _).symm
    rw [hsq0, hsq1]
    have ht0 : 4 * C₁ * ((nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n v.1) ^ 2) ≤
        (4 * C₁ * K₀ / (meshSize hx) ^ β) * (nodeJump hx 0 n v.1) ^ 2 := by
      calc 4 * C₁ * ((nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n v.1) ^ 2)
          ≤ 4 * C₁ * (K₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v.1) ^ 2) := by gcongr
        _ = (4 * C₁ * K₀ / (meshSize hx) ^ β) * (nodeJump hx 0 n v.1) ^ 2 := by ring
    have ht1 : 4 * C₀ * ((nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v.1) ^ 2) ≤
        (4 * C₀ * γ / meshSize hx) * (nodeJump hx 1 n v.1) ^ 2 := by
      calc 4 * C₀ * ((nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n v.1) ^ 2)
          ≤ 4 * C₀ * (γ / meshSize hx * (nodeJump hx 1 n v.1) ^ 2) := by gcongr
        _ = (4 * C₀ * γ / meshSize hx) * (nodeJump hx 1 n v.1) ^ 2 := by ring
    have hcoef0 : (1 / 2 * σ₀ + 4 * C₁ * K₀) / (meshSize hx) ^ β * (nodeJump hx 0 n v.1) ^ 2 ≤
        σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v.1) ^ 2 := by gcongr; linarith
    have hcoef1 : (1 / 2 * σ₁ + 4 * C₀ * γ) / meshSize hx * (nodeJump hx 1 n v.1) ^ 2 ≤
        σ₁ / meshSize hx * (nodeJump hx 1 n v.1) ^ 2 := by gcongr; linarith
    linarith [show (1 / 2 * σ₀ + 4 * C₁ * K₀) / (meshSize hx) ^ β * (nodeJump hx 0 n v.1) ^ 2 =
      1 / 2 * (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v.1) ^ 2) +
        4 * C₁ * K₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v.1) ^ 2 by ring,
      show (1 / 2 * σ₁ + 4 * C₀ * γ) / meshSize hx * (nodeJump hx 1 n v.1) ^ 2 =
      1 / 2 * (σ₁ / meshSize hx * (nodeJump hx 1 n v.1) ^ 2) +
        4 * C₀ * γ / meshSize hx * (nodeJump hx 1 n v.1) ^ 2 by ring]
  linarith

private lemma finset_cs_abs {M : ℕ} (A B : Fin M → ℝ) :
    |∑ i : Fin M, A i * B i| ≤
      Real.sqrt (∑ i : Fin M, (A i) ^ 2) * Real.sqrt (∑ i : Fin M, (B i) ^ 2) := by
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A B
  have h1 : 0 ≤ ∑ i, (A i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul h1]
  exact Real.sqrt_le_sqrt hsq

private lemma rosenauEnergyNormSq_vol_le {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {β σ₀ σ₁ : ℝ} (hσ₀ : 0 ≤ σ₀) (hσ₁ : 0 ≤ σ₁)
    {s : ℝ} (u : BrokenHs hx s) :
    (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i u).1 t) ^ 2) ≤
      rosenauEnergyNormSq hx β σ₀ σ₁ u := by
  have hh := meshSize_pos hx
  have hpow : 0 ≤ (meshSize hx) ^ β := Real.rpow_nonneg hh.le β
  rw [rosenauEnergyNormSq_def]
  linarith [Finset.sum_nonneg fun n (_ : n ∈ Finset.univ) ↦
    show (0 : ℝ) ≤ σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n u) ^ 2 +
      σ₁ / meshSize hx * (nodeJump hx 1 n u) ^ 2 by positivity]

private lemma rosenauEnergyNormSq_jump0_le {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {β σ₀ σ₁ : ℝ} (hσ₁ : 0 ≤ σ₁)
    {s : ℝ} (u : BrokenHs hx s) :
    (∑ n : Fin (N + 1), σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n u) ^ 2) ≤
      rosenauEnergyNormSq hx β σ₀ σ₁ u := by
  have hh := meshSize_pos hx
  rw [rosenauEnergyNormSq_def]
  have h1 : 0 ≤ ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i u).1 t) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : ∑ n : Fin (N + 1), σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n u) ^ 2 ≤
      ∑ n : Fin (N + 1), (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n u) ^ 2 +
        σ₁ / meshSize hx * (nodeJump hx 1 n u) ^ 2) :=
    Finset.sum_le_sum fun n _ ↦ by
      have : 0 ≤ σ₁ / meshSize hx * (nodeJump hx 1 n u) ^ 2 := by positivity
      linarith
  linarith

private lemma rosenauEnergyNormSq_jump1_le {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {β σ₀ σ₁ : ℝ} (hσ₀ : 0 ≤ σ₀)
    {s : ℝ} (u : BrokenHs hx s) :
    (∑ n : Fin (N + 1), σ₁ / meshSize hx * (nodeJump hx 1 n u) ^ 2) ≤
      rosenauEnergyNormSq hx β σ₀ σ₁ u := by
  have hh := meshSize_pos hx
  have hpow : 0 ≤ (meshSize hx) ^ β := Real.rpow_nonneg hh.le β
  rw [rosenauEnergyNormSq_def]
  have h1 : 0 ≤ ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i u).1 t) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : ∑ n : Fin (N + 1), σ₁ / meshSize hx * (nodeJump hx 1 n u) ^ 2 ≤
      ∑ n : Fin (N + 1), (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n u) ^ 2 +
        σ₁ / meshSize hx * (nodeJump hx 1 n u) ^ 2) :=
    Finset.sum_le_sum fun n _ ↦ by
      have : 0 ≤ σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n u) ^ 2 := by positivity
      linarith
  linarith

/-- **Discrete continuity of `rosenauBilinear`** on `BrokenHsPolySpace hx s k`:
for `β ≥ 3`, `σ₀, σ₁ > 0`, and `γ`-quasi-uniform meshes on `(a, b)`, there exists `C_cont > 0`
(independent of `N` and `h`) such that
`|rosenauBilinear hx β σ₀ σ₁ w.1 v.1| ≤ C_cont * rosenauEnergyNorm w.1 * rosenauEnergyNorm v.1`. -/
theorem exists_rosenauBilinear_cont_on_poly (k : ℕ) {a b γ β σ₀ σ₁ : ℝ}
    (hγ_pos : 0 < γ) (hβ : 3 ≤ β) (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) :
    ∃ C_cont > 0, ∀ {N : ℕ} [NeZero N] {x : Fin (N + 1) → ℝ}
      (hx : Order.IsStrictIntervalSubdivision x a b), IsQuasiUniform hx γ →
      ∀ {s : ℝ} (_hs : 7 / 2 < s) (w v : BrokenHsPolySpace hx s k),
        |rosenauBilinear hx β σ₀ σ₁ w.1 v.1| ≤
          C_cont * rosenauEnergyNorm hx β σ₀ σ₁ w.1 * rosenauEnergyNorm hx β σ₀ σ₁ v.1 := by
  obtain ⟨C₁, hC₁_pos, havg3⟩ := exists_sum_nodeAvg_sq_le_volume (k := k) (m := 1) le_rfl
  obtain ⟨C₀, hC₀_pos, havg2⟩ := exists_sum_nodeAvg_sq_le_volume (k := k) (m := 0) (Nat.zero_le 1)
  set K₀ := γ ^ 3 * (max (b - a) 1) ^ (β - 3)
  have hmax_pos : 0 < max (b - a) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK₀_pos : 0 < K₀ := by positivity
  set C_cont := 2 + 2 * Real.sqrt (C₁ * K₀ / σ₀) + 2 * Real.sqrt (C₀ * γ / σ₁)
  refine ⟨C_cont, by positivity, fun {N} _ {x} hx hγ {s} hs w v ↦ ?_⟩
  have hh := meshSize_pos hx
  have hpow : 0 < (meshSize hx) ^ β := Real.rpow_pos_of_pos hh β
  set Ew := rosenauEnergyNormSq hx β σ₀ σ₁ w.1
  set Ev := rosenauEnergyNormSq hx β σ₀ σ₁ v.1
  have hvol_bd : |∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w.1).1 t *
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t| ≤
      Real.sqrt Ew * Real.sqrt Ev := by
    have hcell : ∀ i : Fin N,
        |∫ t in Ioo (x i.castSucc) (x i.succ),
          wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w.1).1 t *
            wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t| ≤
        Real.sqrt (∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w.1).1 t) ^ 2) *
        Real.sqrt (∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t) ^ 2) := by
      intro i
      set dw := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w.1).1
      set dv := wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1
      have hinner : ∫ t in Ioo (x i.castSucc) (x i.succ), dw t * dv t = @inner ℝ _ _ dv dw := by
        rw [L2.inner_def]
        exact integral_congr_ae (ae_of_all _ fun t ↦ by
          dsimp only; rw [RCLike.inner_apply, conj_trivial])
      have hnw : Real.sqrt (∫ t in Ioo (x i.castSucc) (x i.succ), (dw t) ^ 2) = ‖dw‖ := by
        rw [← Real.sqrt_sq (norm_nonneg dw), ← Lp.integral_norm_sq_eq_norm_sq dw]
        congr 1; exact integral_congr_ae (ae_of_all _ fun t ↦ by
          dsimp only; rw [Real.norm_eq_abs, sq_abs])
      have hnv : Real.sqrt (∫ t in Ioo (x i.castSucc) (x i.succ), (dv t) ^ 2) = ‖dv‖ := by
        rw [← Real.sqrt_sq (norm_nonneg dv), ← Lp.integral_norm_sq_eq_norm_sq dv]
        congr 1; exact integral_congr_ae (ae_of_all _ fun t ↦ by
          dsimp only; rw [Real.norm_eq_abs, sq_abs])
      rw [hinner, hnw, hnv, mul_comm]
      exact abs_real_inner_le_norm dv dw
    calc |∑ i : Fin N, _| ≤ ∑ i : Fin N, |∫ t in Ioo (x i.castSucc) (x i.succ), _| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, Real.sqrt (∫ t in Ioo (x i.castSucc) (x i.succ),
            (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w.1).1 t) ^ 2) *
          Real.sqrt (∫ t in Ioo (x i.castSucc) (x i.succ),
            (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hcell i
      _ ≤ Real.sqrt (∑ i : Fin N, (Real.sqrt _) ^ 2) *
          Real.sqrt (∑ i : Fin N, (Real.sqrt _) ^ 2) := (le_abs_self _).trans (finset_cs_abs _ _)
      _ ≤ Real.sqrt Ew * Real.sqrt Ev := by
          have hsw : ∑ i : Fin N, (Real.sqrt (∫ t in Ioo (x i.castSucc) (x i.succ),
              (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
                (brokenCell hx i w.1).1 t) ^ 2)) ^ 2 ≤ Ew :=
            (Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (integral_nonneg fun _ ↦
              sq_nonneg _)).le.trans (rosenauEnergyNormSq_vol_le hx hσ₀.le hσ₁.le w.1)
          have hsv : ∑ i : Fin N, (Real.sqrt (∫ t in Ioo (x i.castSucc) (x i.succ),
              (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2
                (brokenCell hx i v.1).1 t) ^ 2)) ^ 2 ≤ Ev :=
            (Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (integral_nonneg fun _ ↦
              sq_nonneg _)).le.trans (rosenauEnergyNormSq_vol_le hx hσ₀.le hσ₁.le v.1)
          exact mul_le_mul (Real.sqrt_le_sqrt hsw) (Real.sqrt_le_sqrt hsv)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have havg3_bd : ∀ a₁ a₂ : BrokenHsPolySpace hx s k,
      |∑ n : Fin (N + 1), nodeAvg hx 3 n a₁.1 * nodeJump hx 0 n a₂.1| ≤
        Real.sqrt (C₁ * K₀ / σ₀) *
          Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ a₁.1) *
          Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ a₂.1) := by
    intro a₁ a₂
    have heq : ∑ n : Fin (N + 1), nodeAvg hx 3 n a₁.1 * nodeJump hx 0 n a₂.1 =
        ∑ n : Fin (N + 1),
          (Real.sqrt ((nodeLengthScale hx n) ^ 3) * nodeAvg hx 3 n a₁.1) *
          (Real.sqrt ((nodeLengthScale hx n)⁻¹ ^ 3) * nodeJump hx 0 n a₂.1) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hn := nodeLengthScale_pos hx n
      have hmul : Real.sqrt ((nodeLengthScale hx n) ^ 3) *
          Real.sqrt ((nodeLengthScale hx n)⁻¹ ^ 3) = 1 := by
        rw [← Real.sqrt_mul (by positivity), ← mul_pow, mul_inv_cancel₀ hn.ne', one_pow,
          Real.sqrt_one]
      calc nodeAvg hx 3 n a₁.1 * nodeJump hx 0 n a₂.1
          = (Real.sqrt ((nodeLengthScale hx n) ^ 3) * Real.sqrt ((nodeLengthScale hx n)⁻¹ ^ 3)) *
              (nodeAvg hx 3 n a₁.1 * nodeJump hx 0 n a₂.1) := by rw [hmul, one_mul]
        _ = _ := by ring
    rw [heq]
    refine (finset_cs_abs _ _).trans ?_
    have hA : ∑ n : Fin (N + 1),
        (Real.sqrt ((nodeLengthScale hx n) ^ 3) * nodeAvg hx 3 n a₁.1) ^ 2 ≤
        C₁ * rosenauEnergyNormSq hx β σ₀ σ₁ a₁.1 := by
      have hs' : ∑ n : Fin (N + 1),
          (Real.sqrt ((nodeLengthScale hx n) ^ 3) * nodeAvg hx 3 n a₁.1) ^ 2 =
          ∑ n : Fin (N + 1), (nodeLengthScale hx n) ^ 3 * (nodeAvg hx 3 n a₁.1) ^ 2 :=
        Finset.sum_congr rfl fun n _ ↦ by
          have hn := nodeLengthScale_pos hx n; rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [hs']
      exact (havg3 hx hs a₁).trans
        (mul_le_mul_of_nonneg_left (rosenauEnergyNormSq_vol_le hx hσ₀.le hσ₁.le a₁.1) hC₁_pos.le)
    have hB : ∑ n : Fin (N + 1),
        (Real.sqrt ((nodeLengthScale hx n)⁻¹ ^ 3) * nodeJump hx 0 n a₂.1) ^ 2 ≤
        (K₀ / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ a₂.1 := by
      calc ∑ n : Fin (N + 1),
            (Real.sqrt ((nodeLengthScale hx n)⁻¹ ^ 3) * nodeJump hx 0 n a₂.1) ^ 2
          = ∑ n : Fin (N + 1), (nodeLengthScale hx n)⁻¹ ^ 3 * (nodeJump hx 0 n a₂.1) ^ 2 :=
            Finset.sum_congr rfl fun n _ ↦ by
              have hn := nodeLengthScale_pos hx n; rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ ≤ ∑ n : Fin (N + 1),
            (K₀ / σ₀) * (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n a₂.1) ^ 2) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            have h3n := inv_nodeLengthScale_cubed_le_inv_meshSize_rpow hx hγ hβ n
            have hid : (K₀ / σ₀) * (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n a₂.1) ^ 2) =
                (K₀ / (meshSize hx) ^ β) * (nodeJump hx 0 n a₂.1) ^ 2 := by field_simp [hσ₀.ne']
            rw [hid]; exact mul_le_mul_of_nonneg_right h3n (sq_nonneg _)
        _ = (K₀ / σ₀) * ∑ n : Fin (N + 1),
            σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n a₂.1) ^ 2 := (Finset.mul_sum ..).symm
        _ ≤ (K₀ / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ a₂.1 :=
            mul_le_mul_of_nonneg_left (rosenauEnergyNormSq_jump0_le hx hσ₁.le a₂.1)
              (by positivity)
    calc Real.sqrt _ * Real.sqrt _
        ≤ Real.sqrt (C₁ * rosenauEnergyNormSq hx β σ₀ σ₁ a₁.1) *
          Real.sqrt ((K₀ / σ₀) * rosenauEnergyNormSq hx β σ₀ σ₁ a₂.1) :=
          mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (C₁ * K₀ / σ₀) *
          Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ a₁.1) *
          Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ a₂.1) := by
          rw [Real.sqrt_mul hC₁_pos.le, Real.sqrt_mul (by positivity : 0 ≤ K₀ / σ₀),
            show C₁ * K₀ / σ₀ = C₁ * (K₀ / σ₀) by ring, Real.sqrt_mul hC₁_pos.le]; ring
  have havg2_bd : ∀ a₁ a₂ : BrokenHsPolySpace hx s k,
      |∑ n : Fin (N + 1), nodeAvg hx 2 n a₁.1 * nodeJump hx 1 n a₂.1| ≤
        Real.sqrt (C₀ * γ / σ₁) *
          Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ a₁.1) *
          Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ a₂.1) := by
    intro a₁ a₂
    have heq : ∑ n : Fin (N + 1), nodeAvg hx 2 n a₁.1 * nodeJump hx 1 n a₂.1 =
        ∑ n : Fin (N + 1),
          (Real.sqrt (nodeLengthScale hx n) * nodeAvg hx 2 n a₁.1) *
          (Real.sqrt (nodeLengthScale hx n)⁻¹ * nodeJump hx 1 n a₂.1) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hn := nodeLengthScale_pos hx n
      have hmul : Real.sqrt (nodeLengthScale hx n) * Real.sqrt (nodeLengthScale hx n)⁻¹ = 1 := by
        rw [← Real.sqrt_mul hn.le, mul_inv_cancel₀ hn.ne', Real.sqrt_one]
      calc nodeAvg hx 2 n a₁.1 * nodeJump hx 1 n a₂.1
          = (Real.sqrt (nodeLengthScale hx n) * Real.sqrt (nodeLengthScale hx n)⁻¹) *
              (nodeAvg hx 2 n a₁.1 * nodeJump hx 1 n a₂.1) := by rw [hmul, one_mul]
        _ = _ := by ring
    rw [heq]
    refine (finset_cs_abs _ _).trans ?_
    have hA : ∑ n : Fin (N + 1),
        (Real.sqrt (nodeLengthScale hx n) * nodeAvg hx 2 n a₁.1) ^ 2 ≤
        C₀ * rosenauEnergyNormSq hx β σ₀ σ₁ a₁.1 := by
      have hs' : ∑ n : Fin (N + 1),
          (Real.sqrt (nodeLengthScale hx n) * nodeAvg hx 2 n a₁.1) ^ 2 =
          ∑ n : Fin (N + 1), nodeLengthScale hx n * (nodeAvg hx 2 n a₁.1) ^ 2 :=
        Finset.sum_congr rfl fun n _ ↦ by
          have hn := nodeLengthScale_pos hx n; rw [mul_pow, Real.sq_sqrt hn.le]
      rw [hs']
      have havg2' : ∑ n : Fin (N + 1), nodeLengthScale hx n * (nodeAvg hx 2 n a₁.1) ^ 2 ≤
          C₀ * ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
            (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i a₁.1).1 t) ^ 2 := by
        simpa using havg2 hx hs a₁
      exact havg2'.trans
        (mul_le_mul_of_nonneg_left (rosenauEnergyNormSq_vol_le hx hσ₀.le hσ₁.le a₁.1) hC₀_pos.le)
    have hB : ∑ n : Fin (N + 1),
        (Real.sqrt (nodeLengthScale hx n)⁻¹ * nodeJump hx 1 n a₂.1) ^ 2 ≤
        (γ / σ₁) * rosenauEnergyNormSq hx β σ₀ σ₁ a₂.1 := by
      calc ∑ n : Fin (N + 1),
            (Real.sqrt (nodeLengthScale hx n)⁻¹ * nodeJump hx 1 n a₂.1) ^ 2
          = ∑ n : Fin (N + 1), (nodeLengthScale hx n)⁻¹ * (nodeJump hx 1 n a₂.1) ^ 2 :=
            Finset.sum_congr rfl fun n _ ↦ by
              have hn := nodeLengthScale_pos hx n; rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hn.le)]
        _ ≤ ∑ n : Fin (N + 1),
            (γ / σ₁) * (σ₁ / meshSize hx * (nodeJump hx 1 n a₂.1) ^ 2) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            have h1n := inv_nodeLengthScale_le_mul_inv_meshSize hx hγ n
            have hid : (γ / σ₁) * (σ₁ / meshSize hx * (nodeJump hx 1 n a₂.1) ^ 2) =
                (γ / meshSize hx) * (nodeJump hx 1 n a₂.1) ^ 2 := by field_simp [hσ₁.ne']
            rw [hid]; exact mul_le_mul_of_nonneg_right h1n (sq_nonneg _)
        _ = (γ / σ₁) * ∑ n : Fin (N + 1), σ₁ / meshSize hx * (nodeJump hx 1 n a₂.1) ^ 2 :=
            (Finset.mul_sum ..).symm
        _ ≤ (γ / σ₁) * rosenauEnergyNormSq hx β σ₀ σ₁ a₂.1 :=
            mul_le_mul_of_nonneg_left (rosenauEnergyNormSq_jump1_le hx hσ₀.le a₂.1)
              (by positivity)
    calc Real.sqrt _ * Real.sqrt _
        ≤ Real.sqrt (C₀ * rosenauEnergyNormSq hx β σ₀ σ₁ a₁.1) *
          Real.sqrt ((γ / σ₁) * rosenauEnergyNormSq hx β σ₀ σ₁ a₂.1) :=
          mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (C₀ * γ / σ₁) *
          Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ a₁.1) *
          Real.sqrt (rosenauEnergyNormSq hx β σ₀ σ₁ a₂.1) := by
          rw [Real.sqrt_mul hC₀_pos.le, Real.sqrt_mul (by positivity : 0 ≤ γ / σ₁),
            show C₀ * γ / σ₁ = C₀ * (γ / σ₁) by ring, Real.sqrt_mul hC₀_pos.le]; ring
  have hpen_bd : |∑ n : Fin (N + 1),
      (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n w.1 * nodeJump hx 0 n v.1) +
        σ₁ / meshSize hx * (nodeJump hx 1 n w.1 * nodeJump hx 1 n v.1))| ≤
      Real.sqrt Ew * Real.sqrt Ev := by
    have h0 : |∑ n : Fin (N + 1),
        σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n w.1 * nodeJump hx 0 n v.1)| ≤
        Real.sqrt (∑ n, σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n w.1) ^ 2) *
        Real.sqrt (∑ n, σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v.1) ^ 2) := by
      have heq : ∑ n : Fin (N + 1),
          σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n w.1 * nodeJump hx 0 n v.1) =
          ∑ n : Fin (N + 1),
            (Real.sqrt (σ₀ / (meshSize hx) ^ β) * nodeJump hx 0 n w.1) *
            (Real.sqrt (σ₀ / (meshSize hx) ^ β) * nodeJump hx 0 n v.1) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hsq := Real.mul_self_sqrt (show (0 : ℝ) ≤ σ₀ / (meshSize hx) ^ β by positivity)
        calc σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n w.1 * nodeJump hx 0 n v.1)
            = (Real.sqrt (σ₀ / (meshSize hx) ^ β) * Real.sqrt (σ₀ / (meshSize hx) ^ β)) *
                (nodeJump hx 0 n w.1 * nodeJump hx 0 n v.1) := by rw [hsq]
          _ = _ := by ring
      rw [heq]
      refine (finset_cs_abs _ _).trans_eq ?_
      congr 2 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
        rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : |∑ n : Fin (N + 1),
        σ₁ / meshSize hx * (nodeJump hx 1 n w.1 * nodeJump hx 1 n v.1)| ≤
        Real.sqrt (∑ n, σ₁ / meshSize hx * (nodeJump hx 1 n w.1) ^ 2) *
        Real.sqrt (∑ n, σ₁ / meshSize hx * (nodeJump hx 1 n v.1) ^ 2) := by
      have heq : ∑ n : Fin (N + 1),
          σ₁ / meshSize hx * (nodeJump hx 1 n w.1 * nodeJump hx 1 n v.1) =
          ∑ n : Fin (N + 1),
            (Real.sqrt (σ₁ / meshSize hx) * nodeJump hx 1 n w.1) *
            (Real.sqrt (σ₁ / meshSize hx) * nodeJump hx 1 n v.1) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hsq := Real.mul_self_sqrt (show (0 : ℝ) ≤ σ₁ / meshSize hx by positivity)
        calc σ₁ / meshSize hx * (nodeJump hx 1 n w.1 * nodeJump hx 1 n v.1)
            = (Real.sqrt (σ₁ / meshSize hx) * Real.sqrt (σ₁ / meshSize hx)) *
                (nodeJump hx 1 n w.1 * nodeJump hx 1 n v.1) := by rw [hsq]
          _ = _ := by ring
      rw [heq]
      refine (finset_cs_abs _ _).trans_eq ?_
      congr 2 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
        rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [Finset.sum_add_distrib]
    refine (abs_add_le _ _).trans ((add_le_add h0 h1).trans ?_)
    set A0 := ∑ n : Fin (N + 1), σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n w.1) ^ 2
    set B0 := ∑ n : Fin (N + 1), σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v.1) ^ 2
    set A1 := ∑ n : Fin (N + 1), σ₁ / meshSize hx * (nodeJump hx 1 n w.1) ^ 2
    set B1 := ∑ n : Fin (N + 1), σ₁ / meshSize hx * (nodeJump hx 1 n v.1) ^ 2
    have hA0 : 0 ≤ A0 := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hB0 : 0 ≤ B0 := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hA1 : 0 ≤ A1 := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hB1 : 0 ≤ B1 := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hcs2 : Real.sqrt A0 * Real.sqrt B0 + Real.sqrt A1 * Real.sqrt B1 ≤
        Real.sqrt (A0 + A1) * Real.sqrt (B0 + B1) := by
      have hsq : (Real.sqrt A0 * Real.sqrt B0 + Real.sqrt A1 * Real.sqrt B1) ^ 2 ≤
          (Real.sqrt (A0 + A1) * Real.sqrt (B0 + B1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (add_nonneg hA0 hA1), Real.sq_sqrt (add_nonneg hB0 hB1)]
        have h1' : (Real.sqrt A0 * Real.sqrt B0 + Real.sqrt A1 * Real.sqrt B1) ^ 2 =
            A0 * B0 + A1 * B1 +
              2 * (Real.sqrt A0 * Real.sqrt B1) * (Real.sqrt A1 * Real.sqrt B0) := by
          rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hB0,
            Real.sq_sqrt hA1, Real.sq_sqrt hB1]; ring
        have h2' : 2 * (Real.sqrt A0 * Real.sqrt B1) * (Real.sqrt A1 * Real.sqrt B0) ≤
            A0 * B1 + A1 * B0 := by
          nlinarith [sq_nonneg (Real.sqrt A0 * Real.sqrt B1 - Real.sqrt A1 * Real.sqrt B0),
            Real.sq_sqrt hA0, Real.sq_sqrt hB0, Real.sq_sqrt hA1, Real.sq_sqrt hB1]
        linarith
      exact le_of_sq_le_sq hsq (by positivity)
    have hA_le : A0 + A1 ≤ Ew := by
      rw [show A0 + A1 = ∑ n : Fin (N + 1),
        (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n w.1) ^ 2 +
          σ₁ / meshSize hx * (nodeJump hx 1 n w.1) ^ 2) from Finset.sum_add_distrib.symm]
      rw [show Ew = rosenauEnergyNormSq hx β σ₀ σ₁ w.1 from rfl, rosenauEnergyNormSq_def]
      have hvol_nn : 0 ≤ ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w.1).1 t) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ integral_nonneg fun t ↦ sq_nonneg _
      linarith
    have hB_le : B0 + B1 ≤ Ev := by
      rw [show B0 + B1 = ∑ n : Fin (N + 1),
        (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n v.1) ^ 2 +
          σ₁ / meshSize hx * (nodeJump hx 1 n v.1) ^ 2) from Finset.sum_add_distrib.symm]
      rw [show Ev = rosenauEnergyNormSq hx β σ₀ σ₁ v.1 from rfl, rosenauEnergyNormSq_def]
      have hvol_nn : 0 ≤ ∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
          (wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ integral_nonneg fun t ↦ sq_nonneg _
      linarith
    exact hcs2.trans (mul_le_mul (Real.sqrt_le_sqrt hA_le) (Real.sqrt_le_sqrt hB_le)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have htri : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ,
      |a₁ + (a₂ + a₃) - (a₄ + a₅) + a₆| ≤ |a₁| + |a₂| + |a₃| + |a₄| + |a₅| + |a₆| := by
    intro a₁ a₂ a₃ a₄ a₅ a₆
    calc |a₁ + (a₂ + a₃) - (a₄ + a₅) + a₆|
        ≤ |a₁ + (a₂ + a₃) - (a₄ + a₅)| + |a₆| := abs_add_le _ _
      _ ≤ |a₁ + (a₂ + a₃)| + |a₄ + a₅| + |a₆| := by linarith [abs_sub (a₁ + (a₂ + a₃)) (a₄ + a₅)]
      _ ≤ |a₁| + |a₂ + a₃| + (|a₄| + |a₅|) + |a₆| := by
          linarith [abs_add_le a₁ (a₂ + a₃), abs_add_le a₄ a₅]
      _ ≤ |a₁| + |a₂| + |a₃| + |a₄| + |a₅| + |a₆| := by linarith [abs_add_le a₂ a₃]
  have h1 : |∑ n : Fin (N + 1), nodeAvg hx 3 n w.1 * nodeJump hx 0 n v.1| ≤
      Real.sqrt (C₁ * K₀ / σ₀) * Real.sqrt Ew * Real.sqrt Ev := havg3_bd w v
  have h2 : |∑ n : Fin (N + 1), nodeAvg hx 3 n v.1 * nodeJump hx 0 n w.1| ≤
      Real.sqrt (C₁ * K₀ / σ₀) * Real.sqrt Ew * Real.sqrt Ev := by
    have := havg3_bd v w; dsimp only [Ew, Ev] at *; linarith
  have h3 : |∑ n : Fin (N + 1), nodeAvg hx 2 n w.1 * nodeJump hx 1 n v.1| ≤
      Real.sqrt (C₀ * γ / σ₁) * Real.sqrt Ew * Real.sqrt Ev := havg2_bd w v
  have h4 : |∑ n : Fin (N + 1), nodeAvg hx 2 n v.1 * nodeJump hx 1 n w.1| ≤
      Real.sqrt (C₀ * γ / σ₁) * Real.sqrt Ew * Real.sqrt Ev := by
    have := havg2_bd v w; dsimp only [Ew, Ev] at *; linarith
  rw [rosenauBilinear_apply, Finset.sum_add_distrib, Finset.sum_add_distrib,
    rosenauEnergyNorm_def, rosenauEnergyNorm_def]
  have hbound := htri
    (∑ i : Fin N, ∫ t in Ioo (x i.castSucc) (x i.succ),
      wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i w.1).1 t *
        wkpIntervalDeriv (x i.castSucc) (x i.succ) ⌊s⌋₊ 2 (brokenCell hx i v.1).1 t)
    (∑ n : Fin (N + 1), nodeAvg hx 3 n w.1 * nodeJump hx 0 n v.1)
    (∑ n : Fin (N + 1), nodeAvg hx 3 n v.1 * nodeJump hx 0 n w.1)
    (∑ n : Fin (N + 1), nodeAvg hx 2 n w.1 * nodeJump hx 1 n v.1)
    (∑ n : Fin (N + 1), nodeAvg hx 2 n v.1 * nodeJump hx 1 n w.1)
    (∑ n : Fin (N + 1),
      (σ₀ / (meshSize hx) ^ β * (nodeJump hx 0 n w.1 * nodeJump hx 0 n v.1) +
        σ₁ / meshSize hx * (nodeJump hx 1 n w.1 * nodeJump hx 1 n v.1)))
  calc |_| ≤ _ := hbound
    _ ≤ C_cont * Real.sqrt Ew * Real.sqrt Ev := by
        have hsum : Real.sqrt Ew * Real.sqrt Ev +
            Real.sqrt (C₁ * K₀ / σ₀) * Real.sqrt Ew * Real.sqrt Ev +
            Real.sqrt (C₁ * K₀ / σ₀) * Real.sqrt Ew * Real.sqrt Ev +
            Real.sqrt (C₀ * γ / σ₁) * Real.sqrt Ew * Real.sqrt Ev +
            Real.sqrt (C₀ * γ / σ₁) * Real.sqrt Ew * Real.sqrt Ev +
            Real.sqrt Ew * Real.sqrt Ev = C_cont * Real.sqrt Ew * Real.sqrt Ev := by
          dsimp [C_cont]; ring
        linarith [hvol_bd, hpen_bd, h1, h2, h3, h4]

end Papers.arxiv_1911_12795
