/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1909_07079.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Theoretical Convergence Analysis of DPCD (Theorem 1 and Corollary 1)

Formalization of Section 3.4, Theorem 1, and Corollary 1 from Xiong et al.
(*Fast Large-Scale Discrete Optimization Based on Principal Coordinate Descent*,
`arXiv:1909.07079v3`).

We formalize:
1. The quadratic descent inequality on `unitCube n` (`[-1, 1]^n`) proved directly from mean-value
   monotonicity along line segments in `[-1, 1]^n`.
2. Strict per-step objective decrease `f(x^{k+1}) < f(x^k) - 2ε` whenever `x^{k+1} ≠ x^k`
   under `L₁ = L₂ = L₀ + ε` (`ε > 0`, `1 ≤ α₁, α₂` or specifically `α₁ = α₂ = 1`) for **both**
   unconstrained (`r = none`) and fixed-cardinality (`r = some k`) DPCD.
3. **Theorem 1**: finite-step convergence `∃ T : ℕ, (T : ℝ) ≤ (fMax f - fMin f) / (2 * ε)`
   such that `x^{j} = x^{T}` for all `j ≥ T`, proved cleanly from strict descent over a finite
   domain `Ω_r ⊆ {-1, 1}^n` (`dpcdIter_stabilizes_bound`).
4. **Corollary 1**: for any quadratic objective `f(x) = xᵀ A x + cᵀ x + d` on
   `EuclideanSpace ℝ (Fin n)`:
   - exact gradient `∇ f(x) = (A + Aᵀ) x + c`,
   - exact Lipschitz bound on `∇ f` via `frobeniusNorm (A + Aᵀ)`,
   - value sandwich `-‖A‖₁ - ‖c‖₁ + d ≤ f(x) ≤ ‖A‖₁ + ‖c‖₁ + d` on `{-1, 1}^n`, giving
     `fMax f - fMin f ≤ 2 * (‖A‖₁ + ‖c‖₁)` and the convergence bound
     `(‖A‖₁ + ‖c‖₁) / ε` steps at most.

## Main declarations

- `Papers.arxiv_1909_07079.quadObj`: quadratic objective `f(x) = xᵀ A x + cᵀ x + d`.
- `Papers.arxiv_1909_07079.quadratic_descent_on_unitCube`: Eq. `(10)` quadratic upper bound on
  `[-1, 1]^n`.
- `Papers.arxiv_1909_07079.dpcdStep_sub_lt_neg_two_mul_eps`: Eq. `(11)` / Eq. `(12)` strict
  descent `f(x^{k+1}) - f(x^k) < -2ε` whenever `x^{k+1} ≠ x^k`.
- `Papers.arxiv_1909_07079.dpcdIter_converges`: **Theorem 1**.
- `Papers.arxiv_1909_07079.hasGradientAt_quadObj`, `Papers.arxiv_1909_07079.gradient_quadObj`,
  `Papers.arxiv_1909_07079.norm_gradient_quadObj_sub_le`,
  `Papers.arxiv_1909_07079.quadObj_fMax_sub_fMin_le`,
  `Papers.arxiv_1909_07079.dpcdIter_quadObj_converges`: **Corollary 1**.

## Source correspondence

Corresponds to `nips_DPCD.tex` (`arXiv:1909.07079v3`):
- Section 3.4 (Eqs. 10–12, Theorem 1, Corollary 1): `quadratic_descent_on_unitCube`,
  `dpcdStep_sub_lt_neg_two_mul_eps`, `dpcdIter_converges`, `quadObj`, `quadObj_fMax_sub_fMin_le`,
  `dpcdIter_quadObj_converges`.

## Formalization Notes

In Algorithm 1 with `r ∈ ℕ_{\ge 0}` and `α₁, α₂ ∈ [0.1, 10]`, DPCD can oscillate when
`α₁, α₂ < 1`; the paper's convergence proof fixes `α₁ = α₂ = 1` (and in fact any `1 ≤ α₁`,
`1 ≤ α₂` with `L₁ = L₂ = L₀ + ε`, `ε > 0`, `L₀ ≥ 0` also suffices). The main theorem
`dpcdIter_converges` states `α₁ = α₂ = 1` faithfully and `dpcdStep_sub_lt_neg_two_mul_eps` holds
more generally for `1 ≤ α₁, 1 ≤ α₂`. Also note that in the proof of Corollary 1, `f` is `C¹`
with Lipschitz gradient constant `L₀ = frobeniusNorm (A + Aᵀ)`, constructed unconditionally from
`A` and `c`.
-/

public section

noncomputable section

open Finset Function
open scoped Gradient Matrix RealInnerProductSpace

namespace Papers.arxiv_1909_07079

section GeneralConvergence

variable {n : ℕ}

/-- **Eq. (10)**: Quadratic descent inequality on `[-1, 1]^n` for any differentiable `f` whose
gradient is `L₀`-Lipschitz on `[-1, 1]^n`. -/
theorem quadratic_descent_on_unitCube {f : EuclideanSpace ℝ (Fin n) → ℝ} {L₀ : ℝ}
    (_hL₀ : 0 ≤ L₀) (hdiff : Differentiable ℝ f)
    (hlip : ∀ x ∈ unitCube n, ∀ y ∈ unitCube n, ‖∇ f x - ∇ f y‖ ≤ L₀ * ‖x - y‖)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ unitCube n) (hy : y ∈ unitCube n) :
    f y ≤ f x + ⟪∇ f x, y - x⟫ + (L₀ / 2) * ‖y - x‖ ^ 2 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • (y - x)
  let φ : ℝ → ℝ := fun t ↦
    f (γ t) - f x - t * ⟪∇ f x, y - x⟫ - (L₀ / 2) * t ^ 2 * ‖y - x‖ ^ 2
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := by
    intro t
    have h := ((hasDerivAt_id t).smul_const (y - x)).const_add x
    simpa [γ] using h
  have hφ_deriv : ∀ t : ℝ,
      HasDerivAt φ (⟪∇ f (γ t) - ∇ f x, y - x⟫ - L₀ * t * ‖y - x‖ ^ 2) t := by
    intro t
    have hf : HasDerivAt (fun s ↦ f (γ s)) ⟪∇ f (γ t), y - x⟫ t := by
      have hfd := (hdiff (γ t)).hasGradientAt.hasFDerivAt
      have hcomp := HasFDerivAt.comp_hasDerivAt t hfd (hγ_deriv t)
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
    have hlin : HasDerivAt (fun s ↦ f x + s * ⟪∇ f x, y - x⟫) ⟪∇ f x, y - x⟫ t := by
      simpa using ((hasDerivAt_id t).mul_const ⟪∇ f x, y - x⟫).const_add (f x)
    have hquad : HasDerivAt (fun s ↦ (L₀ / 2) * s ^ 2 * ‖y - x‖ ^ 2)
        (L₀ * t * ‖y - x‖ ^ 2) t := by
      have hsq := (((hasDerivAt_pow 2 t).const_mul (L₀ / 2)).mul_const (‖y - x‖ ^ 2))
      convert hsq using 1
      ring
    have hcomb := (hf.sub hlin).sub hquad
    have hφ_eq : φ = fun s ↦ (f (γ s) - (f x + s * ⟪∇ f x, y - x⟫)) -
        (L₀ / 2) * s ^ 2 * ‖y - x‖ ^ 2 := by
      ext s; simp only [φ]; ring
    rw [hφ_eq, inner_sub_left]
    convert hcomb using 1
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ unitCube n := by
    intro t ht
    have hcomb : γ t = (1 - t) • x + t • y := by
      ext i
      change x i + t * (y i - x i) = (1 - t) * x i + t * y i
      ring
    rw [hcomb]
    exact convex_unitCube n hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hcont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
    fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt
  have hdiffOn : DifferentiableOn ℝ φ (interior (Set.Icc (0 : ℝ) 1)) :=
    fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv φ t ≤ 0 := by
    intro t ht
    rw [(hφ_deriv t).deriv]
    have hγt := hγ_mem t ⟨ht.1.le, ht.2.le⟩
    have hsub : γ t - x = t • (y - x) := by simp [γ]
    have hcs : ⟪∇ f (γ t) - ∇ f x, y - x⟫ ≤ ‖∇ f (γ t) - ∇ f x‖ * ‖y - x‖ :=
      real_inner_le_norm _ _
    have hL : ‖∇ f (γ t) - ∇ f x‖ ≤ L₀ * ‖γ t - x‖ := hlip (γ t) hγt x hx
    have hnorm : ‖γ t - x‖ = t * ‖y - x‖ := by
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.1.le]
    have hmul : ⟪∇ f (γ t) - ∇ f x, y - x⟫ ≤ L₀ * t * ‖y - x‖ ^ 2 := by
      calc ⟪∇ f (γ t) - ∇ f x, y - x⟫
          ≤ ‖∇ f (γ t) - ∇ f x‖ * ‖y - x‖ := hcs
        _ ≤ (L₀ * ‖γ t - x‖) * ‖y - x‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
        _ = L₀ * t * ‖y - x‖ ^ 2 := by rw [hnorm]; ring
    linarith
  have hanti : AntitoneOn φ (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont hdiffOn
      (by simpa [interior_Icc] using hnonpos)
  have hle : φ 1 ≤ φ 0 :=
    hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hγ1 : γ 1 = y := by simp [γ]
  have hγ0 : γ 0 = x := by simp [γ]
  simp only [φ, hγ1, hγ0] at hle
  linarith

/-- Single-coordinate strict decrease estimate (**Eq. (11)**): if coordinate `i` is flipped by DPCD
at `x ∈ {-1, 1}^n` with `L₁ = L₂ = L₀ + ε`, `ε > 0`, `1 ≤ α₁`, `1 ≤ α₂`, `0 ≤ L₀`, then
`∇_i f(x) * (x'_i - x_i) + (L₀ / 2) * (x'_i - x_i)^2 < -2 * ε`. -/
theorem coord_descent_lt_neg_two_mul_eps {f : EuclideanSpace ℝ (Fin n) → ℝ} {r : Option ℕ}
    {L₀ ε α₁ α₂ : ℝ} (hL₀ : 0 ≤ L₀) (hε : 0 < ε) (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂)
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hi : i ∈ dpcdFlipSet f r (L₀ + ε) (L₀ + ε) α₁ α₂ x) :
    let x' := dpcdStep f r (L₀ + ε) (L₀ + ε) α₁ α₂ x
    (∇ f x) i * (x' i - x i) + (L₀ / 2) * (x' i - x i) ^ 2 < -2 * ε := by
  intro x'
  have hL_pos : 0 < L₀ + ε := by linarith
  have h1 : 0 ≤ α₁ * (L₀ + ε) := mul_nonneg (by linarith) hL_pos.le
  have h2 : 0 ≤ α₂ * (L₀ + ε) := mul_nonneg (by linarith) hL_pos.le
  have hx' : x' i = -x i := by simp [x', dpcdStep_apply, hi]
  have hx_eq_sgn : x' i = -binarySign ((∇ f x) i) :=
    dpcdStep_eq_neg_binarySign_of_mem_flipSet f r h1 h2 hi
  have h_abs_gt : L₀ + ε < |(∇ f x) i| := by
    rcases Finset.mem_union.mp (dpcdFlipSet_subset f r (L₀ + ε) (L₀ + ε) α₁ α₂ x hi) with
        hpos | hneg
    · obtain ⟨hgrad, _⟩ := mem_posPrincipalSet.mp hpos
      have hle : L₀ + ε ≤ α₁ * (L₀ + ε) := le_mul_of_one_le_left hL_pos.le hα₁
      have hgt : L₀ + ε < (∇ f x) i := lt_of_le_of_lt hle hgrad
      exact lt_of_lt_of_le hgt (le_abs_self _)
    · obtain ⟨hgrad, _⟩ := mem_negPrincipalSet.mp hneg
      have hle : L₀ + ε ≤ α₂ * (L₀ + ε) := le_mul_of_one_le_left hL_pos.le hα₂
      have hlt : (∇ f x) i < -(L₀ + ε) := lt_of_lt_of_le hgrad (neg_le_neg hle)
      have hpos_val : L₀ + ε < -(∇ f x) i := by linarith
      exact lt_of_lt_of_le hpos_val (neg_le_abs _)
  have hdiff_sq : (x' i - x i) ^ 2 = 4 := by
    have habs : |x i| = 1 := by
      rcases Finset.mem_union.mp (dpcdFlipSet_subset f r (L₀ + ε) (L₀ + ε) α₁ α₂ x hi) with
          hpos | hneg
      · rw [(mem_posPrincipalSet.mp hpos).2, abs_one]
      · rw [(mem_negPrincipalSet.mp hneg).2, abs_neg, abs_one]
    rw [hx']
    have hsq : x i ^ 2 = 1 := by nlinarith [sq_abs (x i)]
    calc (-x i - x i) ^ 2 = 4 * x i ^ 2 := by ring
      _ = 4 := by rw [hsq, mul_one]
  have hgrad_prod : (∇ f x) i * (x' i - x i) = -2 * |(∇ f x) i| := by
    have h2x : x' i - x i = 2 * x' i := by rw [hx']; ring
    rw [h2x, hx_eq_sgn]
    calc (∇ f x) i * (2 * -binarySign ((∇ f x) i))
        = -2 * ((∇ f x) i * binarySign ((∇ f x) i)) := by ring
      _ = -2 * |(∇ f x) i| := by rw [mul_binarySign_eq_abs]
  rw [hgrad_prod, hdiff_sq]
  linarith

/-- **Eq. (12)**: Whenever `dpcdStep ... x ≠ x` on `x ∈ Ω_r` (with `0 ≤ L₀`, `ε > 0`,
`1 ≤ α₁`, `1 ≤ α₂`, and `∇ f` `L₀`-Lipschitz on `[-1, 1]^n`), the objective decreases strictly
by more than `2ε`: `f(x^{k+1}) - f(x^k) < -2ε`. -/
theorem dpcdStep_sub_lt_neg_two_mul_eps {f : EuclideanSpace ℝ (Fin n) → ℝ} (r : Option ℕ)
    {L₀ ε α₁ α₂ : ℝ} (hL₀ : 0 ≤ L₀) (hε : 0 < ε) (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂)
    (hdiff : Differentiable ℝ f)
    (hlip : ∀ x ∈ unitCube n, ∀ y ∈ unitCube n, ‖∇ f x - ∇ f y‖ ≤ L₀ * ‖x - y‖)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ omegaSet n r)
    (hne : dpcdStep f r (L₀ + ε) (L₀ + ε) α₁ α₂ x ≠ x) :
    f (dpcdStep f r (L₀ + ε) (L₀ + ε) α₁ α₂ x) - f x < -2 * ε := by
  set x' := dpcdStep f r (L₀ + ε) (L₀ + ε) α₁ α₂ x
  have hxbin : x ∈ binaryCube n := omegaSet_subset_binaryCube n r hx
  have hx_cube : x ∈ unitCube n := binaryCube_subset_unitCube n hxbin
  have hx'_cube : x' ∈ unitCube n :=
    binaryCube_subset_unitCube n (dpcdStep_mem_binaryCube f r (L₀ + ε) (L₀ + ε) α₁ α₂ hxbin)
  have hdesc := quadratic_descent_on_unitCube hL₀ hdiff hlip hx_cube hx'_cube
  have hinner : ⟪∇ f x, x' - x⟫ = ∑ i : Fin n, (∇ f x) i * (x' i - x i) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (x' i - x i) * (∇ f x) i = (∇ f x) i * (x' i - x i)
    exact mul_comm _ _
  have hnorm : ‖x' - x‖ ^ 2 = ∑ i : Fin n, (x' i - x i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  have hsum_eq : ⟪∇ f x, x' - x⟫ + (L₀ / 2) * ‖x' - x‖ ^ 2 =
      ∑ i : Fin n, ((∇ f x) i * (x' i - x i) + (L₀ / 2) * (x' i - x i) ^ 2) := by
    rw [hinner, hnorm, Finset.mul_sum, Finset.sum_add_distrib]
  set F := dpcdFlipSet f r (L₀ + ε) (L₀ + ε) α₁ α₂ x
  have hne_F : F.Nonempty :=
    (dpcdStep_ne_iff_flipSet_nonempty f r (L₀ + ε) (L₀ + ε) α₁ α₂ hxbin).mp hne
  have hsplit : ∑ i : Fin n, ((∇ f x) i * (x' i - x i) + (L₀ / 2) * (x' i - x i) ^ 2) =
      ∑ i ∈ F, ((∇ f x) i * (x' i - x i) + (L₀ / 2) * (x' i - x i) ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun i ↦ i ∈ F)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∈ F),
        ((∇ f x) i * (x' i - x i) + (L₀ / 2) * (x' i - x i) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hni : i ∉ F := (Finset.mem_filter.mp hi).2
      have hstay : x' i = x i := by simp [x', F, dpcdStep_apply, hni]
      simp [hstay]
    have hfilt : Finset.univ.filter (fun i ↦ i ∈ F) = F := by ext i; simp
    rw [hfilt, hzero, add_zero]
  have hneg_each : ∀ i ∈ F, (∇ f x) i * (x' i - x i) + (L₀ / 2) * (x' i - x i) ^ 2 < -2 * ε :=
    fun i hi ↦ coord_descent_lt_neg_two_mul_eps hL₀ hε hα₁ hα₂ hi
  have hsum_lt : ∑ i ∈ F, ((∇ f x) i * (x' i - x i) + (L₀ / 2) * (x' i - x i) ^ 2) <
      F.card • (-2 * ε) := by
    obtain ⟨i₀, hi₀⟩ := hne_F
    calc ∑ i ∈ F, ((∇ f x) i * (x' i - x i) + (L₀ / 2) * (x' i - x i) ^ 2)
        < ∑ _i ∈ F, (-2 * ε) :=
          Finset.sum_lt_sum (fun i hi ↦ (hneg_each i hi).le) ⟨i₀, hi₀, hneg_each i₀ hi₀⟩
      _ = F.card • (-2 * ε) := by simp
  have hcard_pos : (1 : ℝ) ≤ (F.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr hne_F)
  have hbound : (F.card : ℝ) * (-2 * ε) ≤ -2 * ε := by
    nlinarith
  have hcard_smul : F.card • (-2 * ε) = (F.card : ℝ) * (-2 * ε) := by simp [nsmul_eq_mul]
  linarith

/-- Helper: a sequence `x` in `binaryCube n` whose `f`-value decreases by at least `2ε` at every
non-stationary step stabilizes within `(fMax f - fMin f) / (2 * ε)` steps. -/
private theorem dpcdIter_stabilizes_bound {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {r : Option ℕ} {L₁ L₂ α₁ α₂ ε : ℝ} (hε : 0 < ε)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ omegaSet n r)
    (hdec : ∀ x ∈ omegaSet n r, dpcdStep f r L₁ L₂ α₁ α₂ x ≠ x →
      f (dpcdStep f r L₁ L₂ α₁ α₂ x) - f x < -2 * ε) :
    ∃ T : ℕ, (T : ℝ) ≤ (fMax f - fMin f) / (2 * ε) ∧
      ∀ j, T ≤ j → dpcdIter f r L₁ L₂ α₁ α₂ x₀ j = dpcdIter f r L₁ L₂ α₁ α₂ x₀ T := by
  let x : ℕ → EuclideanSpace ℝ (Fin n) := dpcdIter f r L₁ L₂ α₁ α₂ x₀
  have hx_succ : ∀ k, x (k + 1) = dpcdStep f r L₁ L₂ α₁ α₂ (x k) :=
    fun k ↦ dpcdIter_succ f r L₁ L₂ α₁ α₂ x₀ k
  have hmem : ∀ k, x k ∈ omegaSet n r := dpcdIter_mem_omegaSet f r L₁ L₂ α₁ α₂ hx₀
  have hex_fix : ∃ T : ℕ, x (T + 1) = x T := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ k, f (x (k + 1)) ≤ f (x k) - 2 * ε := by
      intro k
      have hk := hdec (x k) (hmem k) (by simpa [hx_succ k] using hno k)
      rw [← hx_succ k] at hk
      linarith
    have htele : ∀ k : ℕ, f (x k) ≤ f (x 0) - 2 * ε * (k : ℝ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          have h1 := hstrict k
          push_cast
          linarith
    obtain ⟨K, hK⟩ := exists_nat_gt ((f (x 0) - fMin f) / (2 * ε))
    have hK_mul : f (x 0) - fMin f < 2 * ε * (K : ℝ) := (div_lt_iff₀' (by linarith)).mp hK
    have hfmin := fMin_le f (omegaSet_subset_binaryCube n r (hmem K))
    linarith [htele K]
  let T := Nat.find hex_fix
  have hT_fix : x (T + 1) = x T := Nat.find_spec hex_fix
  have hT_lt : ∀ k < T, x (k + 1) ≠ x k := fun k hk ↦ Nat.find_min hex_fix hk
  have hT_step : ∀ k < T, f (x (k + 1)) ≤ f (x k) - 2 * ε := by
    intro k hk
    have h := hdec (x k) (hmem k) (by simpa [hx_succ k] using hT_lt k hk)
    rw [← hx_succ k] at h
    linarith
  have hT_tele : f (x T) ≤ f (x 0) - 2 * ε * (T : ℝ) := by
    have hgen : ∀ m ≤ T, f (x m) ≤ f (x 0) - 2 * ε * (m : ℝ) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
          have h1 := hT_step m (Nat.lt_of_succ_le hm)
          have h2 := ih (Nat.le_of_succ_le hm)
          push_cast
          linarith
    exact hgen T le_rfl
  have hfmin := fMin_le f (omegaSet_subset_binaryCube n r (hmem T))
  have hfmax := le_fMax f (omegaSet_subset_binaryCube n r (hmem 0))
  have hT_mul : 2 * ε * (T : ℝ) ≤ fMax f - fMin f := by linarith
  have hT_div : (T : ℝ) ≤ (fMax f - fMin f) / (2 * ε) := (le_div_iff₀' (by linarith)).mpr hT_mul
  refine ⟨T, hT_div, dpcdIter_eq_of_step_eq f r L₁ L₂ α₁ α₂ x₀ hT_fix⟩

/-- **Theorem 1**: Let `f : ℝ^n → ℝ` be differentiable with `∇ f` `L₀`-Lipschitz continuous on
`[-1, 1]^n` (`L₀ ≥ 0`). Setting `L₁ = L₂ = L₀ + ε` (`ε > 0`, `α₁ = α₂ = 1`) and starting from any
`x₀ ∈ Ω_r`, Algorithm 1 (without neighborhood search) converges in at most
`(fMax f - fMin f) / (2 * ε)` steps: there exists `T : ℕ` such that
`(T : ℝ) ≤ (fMax f - fMin f) / (2 * ε)` and `x^j = x^T` for all `j ≥ T`. -/
theorem dpcdIter_converges (r : Option ℕ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {L₀ ε : ℝ} (hL₀ : 0 ≤ L₀) (hε : 0 < ε) (hdiff : Differentiable ℝ f)
    (hlip : ∀ x ∈ unitCube n, ∀ y ∈ unitCube n, ‖∇ f x - ∇ f y‖ ≤ L₀ * ‖x - y‖)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ omegaSet n r) :
    ∃ T : ℕ, (T : ℝ) ≤ (fMax f - fMin f) / (2 * ε) ∧
      ∀ j, T ≤ j → dpcdIter f r (L₀ + ε) (L₀ + ε) 1 1 x₀ j =
        dpcdIter f r (L₀ + ε) (L₀ + ε) 1 1 x₀ T :=
  dpcdIter_stabilizes_bound hε hx₀
    (fun _ hx hne ↦ dpcdStep_sub_lt_neg_two_mul_eps r hL₀ hε le_rfl le_rfl hdiff hlip hx hne)

end GeneralConvergence

/-! ### Quadratic specialization (Corollary 1) -/

section QuadraticCorollary

variable {n : ℕ}

/-- Quadratic objective `f(x) = xᵀ A x + cᵀ x + d` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def quadObj (A : Matrix (Fin n) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) (d : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j) + ⟪c, x⟫ + d

/-- Definitional unfolding of `quadObj`. -/
theorem quadObj_def (A : Matrix (Fin n) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) (d : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadObj A c d x = (∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j) + ⟪c, x⟫ + d := rfl

private lemma hasFDerivAt_coord_self (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma hasFDerivAt_quadTerm (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ A i j * v i * v j)
      ((A i j * x j) • (EuclideanSpace.proj (𝕜 := ℝ) i) +
        (A i j * x i) • (EuclideanSpace.proj (𝕜 := ℝ) j)) x := by
  have hi := hasFDerivAt_coord_self i x
  have hj := hasFDerivAt_coord_self j x
  have hmul := (hi.const_mul (A i j)).mul hj
  convert hmul using 1
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Exact Fréchet derivative / gradient formula for `quadObj A c d`:
`∇ f(x) = (A + Aᵀ) x + c`. -/
theorem hasGradientAt_quadObj (A : Matrix (Fin n) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (d : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadObj A c d)
      (WithLp.toLp 2 (fun i ↦ ∑ j : Fin n, (A i j + A j i) * x j) + c) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let g : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i ↦ ∑ j : Fin n, (A i j + A j i) * x j) + c
  have hinner : ∀ i : Fin n,
      HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, A i j * v i * v j)
        (∑ j : Fin n, ((A i j * x j) • (EuclideanSpace.proj (𝕜 := ℝ) i) +
          (A i j * x i) • (EuclideanSpace.proj (𝕜 := ℝ) j))) x := by
    intro i
    have hsum := HasFDerivAt.sum fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) ↦
      hasFDerivAt_quadTerm A i j x
    convert hsum using 1
    ext v
    simp
  have hquad : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, ∑ j : Fin n, A i j * v i * v j)
      (∑ i : Fin n, ∑ j : Fin n, ((A i j * x j) • (EuclideanSpace.proj (𝕜 := ℝ) i) +
        (A i j * x i) • (EuclideanSpace.proj (𝕜 := ℝ) j))) x := by
    have hsum := HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ hinner i
    convert hsum using 1
    ext v
    simp
  have hlin : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ ⟪c, v⟫)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) c) x := by
    have hclm := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) c).hasFDerivAt (x := x)
    convert hclm using 1
    ext v
    rfl
  have htot := (hquad.add hlin).add_const d
  have hdual : ((∑ i : Fin n, ∑ j : Fin n, ((A i j * x j) • (EuclideanSpace.proj (𝕜 := ℝ) i) +
        (A i j * x i) • (EuclideanSpace.proj (𝕜 := ℝ) j))) +
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) c) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) g := by
    ext v
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply]
    have hg_apply : ∀ i : Fin n, g i = (∑ j : Fin n, (A i j + A j i) * x j) + c i := fun _ ↦ rfl
    have hrhs : ⟪g, v⟫ =
        (∑ i : Fin n, ∑ j : Fin n, (A i j + A j i) * x j * v i) + ⟪c, v⟫ := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      have hterm_eq : ∀ i : Fin n, ⟪g i, v i⟫ =
          (∑ j : Fin n, (A i j + A j i) * x j * v i) + ⟪c i, v i⟫ := by
        intro i
        change v i * g i = (∑ j : Fin n, (A i j + A j i) * x j * v i) + v i * c i
        rw [hg_apply, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hterm_eq, Finset.sum_add_distrib]
    change ∑ i : Fin n, ∑ j : Fin n,
        (A i j * x j * v i + A i j * x i * v j) + ⟪c, v⟫ = ⟪g, v⟫
    rw [hrhs]
    congr 1
    simp only [Finset.sum_add_distrib]
    have hswap : ∑ i : Fin n, ∑ j : Fin n, A i j * x i * v j =
        ∑ i : Fin n, ∑ j : Fin n, A j i * x j * v i := Finset.sum_comm
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdual] at htot
  exact htot

/-- Exact gradient of `quadObj A c d`. -/
@[simp]
theorem gradient_quadObj (A : Matrix (Fin n) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n)) (d : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (quadObj A c d) x =
      WithLp.toLp 2 (fun i ↦ ∑ j : Fin n, (A i j + A j i) * x j) + c :=
  (hasGradientAt_quadObj A c d x).gradient

/-- `quadObj A c d` is globally differentiable. -/
theorem differentiable_quadObj (A : Matrix (Fin n) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (d : ℝ) : Differentiable ℝ (quadObj A c d) :=
  fun x ↦ (hasGradientAt_quadObj A c d x).differentiableAt

/-- The gradient of `quadObj A c d` is globally `frobeniusNorm (A + Aᵀ)`-Lipschitz
(and hence also Lipschitz on `unitCube n`). -/
theorem norm_gradient_quadObj_sub_le (A : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (d : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖∇ (quadObj A c d) x - ∇ (quadObj A c d) y‖ ≤ frobeniusNorm (A + Aᵀ) * ‖x - y‖ := by
  have hdiff : ∀ i : Fin n, (∇ (quadObj A c d) x - ∇ (quadObj A c d) y) i =
      ∑ j : Fin n, (A i j + A j i) * (x j - y j) := by
    intro i
    change ((∇ (quadObj A c d) x) i - (∇ (quadObj A c d) y) i) =
      ∑ j : Fin n, (A i j + A j i) * (x j - y j)
    rw [gradient_quadObj, gradient_quadObj]
    change (∑ j : Fin n, (A i j + A j i) * x j + c i) -
        (∑ j : Fin n, (A i j + A j i) * y j + c i) =
      ∑ j : Fin n, (A i j + A j i) * (x j - y j)
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsq : ‖∇ (quadObj A c d) x - ∇ (quadObj A c d) y‖ ^ 2 ≤
      (frobeniusNorm (A + Aᵀ) * ‖x - y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, sq_frobeniusNorm, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, hdiff]
    calc ∑ i : Fin n, (∑ j : Fin n, (A i j + A j i) * (x j - y j)) ^ 2
        ≤ ∑ i : Fin n, (∑ j : Fin n, (A i j + A j i) ^ 2) * (∑ j : Fin n, (x j - y j) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun j ↦ A i j + A j i) (fun j ↦ x j - y j)
      _ = frobeniusNormSq (A + Aᵀ) * ∑ j : Fin n, (x j - y j) ^ 2 := by
          rw [← Finset.sum_mul]
          rfl
  have hsq' : ‖∇ (quadObj A c d) x - ∇ (quadObj A c d) y‖ *
      ‖∇ (quadObj A c d) x - ∇ (quadObj A c d) y‖ ≤
      (frobeniusNorm (A + Aᵀ) * ‖x - y‖) * (frobeniusNorm (A + Aᵀ) * ‖x - y‖) := by
    simpa only [sq] using hsq
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (frobeniusNorm_nonneg _) (norm_nonneg _)) hsq'

/-- Value sandwich on `{-1, 1}^n` for `quadObj A c d`:
`-‖A‖₁ - ‖c‖₁ + d ≤ f(x) ≤ ‖A‖₁ + ‖c‖₁ + d`. -/
theorem quadObj_bounds_on_binaryCube (A : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (d : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ binaryCube n) :
    -entrywiseL1Norm A - vecL1Norm c + d ≤ quadObj A c d x ∧
      quadObj A c d x ≤ entrywiseL1Norm A + vecL1Norm c + d := by
  have hquad_abs : |∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j| ≤ entrywiseL1Norm A := by
    calc |∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j|
        ≤ ∑ i : Fin n, |∑ j : Fin n, A i j * x i * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j * x i * x j| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = entrywiseL1Norm A := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_mul, abs_eq_one_of_mem_binaryCube hx i,
            abs_eq_one_of_mem_binaryCube hx j, mul_one, mul_one]
  have hlin_abs : |⟪c, x⟫| ≤ vecL1Norm c := by
    rw [PiLp.inner_apply]
    calc |∑ i : Fin n, x i * c i|
        ≤ ∑ i : Fin n, |x i * c i| := Finset.abs_sum_le_sum_abs _ _
      _ = vecL1Norm c := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_eq_one_of_mem_binaryCube hx i, one_mul]
  obtain ⟨hq_low, hq_high⟩ := abs_le.mp hquad_abs
  obtain ⟨hl_low, hl_high⟩ := abs_le.mp hlin_abs
  rw [quadObj_def]
  constructor <;> linarith

/-- Range bound `fMax f - fMin f ≤ 2 * (‖A‖₁ + ‖c‖₁)` for `f(x) = xᵀ A x + cᵀ x + d`. -/
theorem quadObj_fMax_sub_fMin_le (A : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (d : ℝ) :
    fMax (quadObj A c d) - fMin (quadObj A c d) ≤ 2 * (entrywiseL1Norm A + vecL1Norm c) := by
  have hmax : fMax (quadObj A c d) ≤ entrywiseL1Norm A + vecL1Norm c + d :=
    fMax_le_of_forall fun x hx ↦ (quadObj_bounds_on_binaryCube A c d hx).2
  have hmin : -entrywiseL1Norm A - vecL1Norm c + d ≤ fMin (quadObj A c d) :=
    le_fMin_of_forall fun x hx ↦ (quadObj_bounds_on_binaryCube A c d hx).1
  linarith

/-- **Corollary 1**: For `f(x) = xᵀ A x + cᵀ x + d` and any `L₀ ≥ 0` with
`‖∇ f(x) - ∇ f(y)‖ ≤ L₀ ‖x - y‖` on `[-1, 1]^n` (in particular `L₀ = frobeniusNorm (A + Aᵀ)`),
Algorithm 1 with `L₁ = L₂ = L₀ + ε` (`ε > 0`, `α₁ = α₂ = 1`) converges in at most
`(‖A‖₁ + ‖c‖₁) / ε` steps. -/
theorem dpcdIter_quadObj_converges (r : Option ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (d : ℝ) {L₀ ε : ℝ} (hL₀ : 0 ≤ L₀) (hε : 0 < ε)
    (hlip : ∀ x ∈ unitCube n, ∀ y ∈ unitCube n,
      ‖∇ (quadObj A c d) x - ∇ (quadObj A c d) y‖ ≤ L₀ * ‖x - y‖)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ omegaSet n r) :
    ∃ T : ℕ, (T : ℝ) ≤ (entrywiseL1Norm A + vecL1Norm c) / ε ∧
      ∀ j, T ≤ j → dpcdIter (quadObj A c d) r (L₀ + ε) (L₀ + ε) 1 1 x₀ j =
        dpcdIter (quadObj A c d) r (L₀ + ε) (L₀ + ε) 1 1 x₀ T := by
  obtain ⟨T, hT_le, hT_eq⟩ := dpcdIter_converges r hL₀ hε (differentiable_quadObj A c d) hlip hx₀
  have hrange := quadObj_fMax_sub_fMin_le A c d
  have hdiv : (fMax (quadObj A c d) - fMin (quadObj A c d)) / (2 * ε) ≤
      (entrywiseL1Norm A + vecL1Norm c) / ε := by
    rw [div_le_iff₀ (by linarith)]
    calc fMax (quadObj A c d) - fMin (quadObj A c d)
        ≤ 2 * (entrywiseL1Norm A + vecL1Norm c) := hrange
      _ = ((entrywiseL1Norm A + vecL1Norm c) / ε) * (2 * ε) := by
          field_simp [hε.ne']
  exact ⟨T, hT_le.trans hdiv, hT_eq⟩

/-- Canonical `L₀ = frobeniusNorm (A + Aᵀ)` instantiation of Corollary 1 requiring no external
Lipschitz hypothesis. -/
theorem dpcdIter_quadObj_converges_frobenius (r : Option ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (d : ℝ) {ε : ℝ} (hε : 0 < ε)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ omegaSet n r) :
    let L₀ := frobeniusNorm (A + Aᵀ)
    ∃ T : ℕ, (T : ℝ) ≤ (entrywiseL1Norm A + vecL1Norm c) / ε ∧
      ∀ j, T ≤ j → dpcdIter (quadObj A c d) r (L₀ + ε) (L₀ + ε) 1 1 x₀ j =
        dpcdIter (quadObj A c d) r (L₀ + ε) (L₀ + ε) 1 1 x₀ T :=
  dpcdIter_quadObj_converges r A c d (frobeniusNorm_nonneg _) hε
    (fun x _ y _ ↦ norm_gradient_quadObj_sub_le A c d x y) hx₀

end QuadraticCorollary

end Papers.arxiv_1909_07079
