module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samala Rathan, G. Naga Raju, Ashlesha A. Bhise, "Simple smoothness indicator WENO-Z scheme for
hyperbolic conservation laws", arXiv:1909.13023, https://arxiv.org/abs/1909.13023 (DOI:
10.1016/j.apnum.2020.06.006). Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.Weno5

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# WENO-UD5 Scheme: Global Smoothness Indicator, Convergence Analysis, and Cost Comparison

Formalization of Section 3 and the computational cost comparison (Section 3.4) of Samala Rathan,
G. Naga Raju, and Ashlesha A. Bhise, *Simple smoothness indicator WENO-Z scheme for hyperbolic
conservation laws* (`arXiv:1909.13023`, `arXiv:1909.13023v1`).

## Main declarations

* `wenoUD5Zeta`, `wenoUD5Zeta_eq_undividedDiff`, `wenoUD5Zeta_quadratic`,
  `wenoUD5Zeta_isBigO_pow_six`, `wenoUD5Zeta_taylor_isBigO`: sixth-order global indicator `ζ`.
* `wenoUD5Alpha`, `wenoUD5Weight`, `wenoUD5Recon`: WENO-UD5 weights and reconstruction, convexity,
  constant reproduction, shift equivariance, and quadratic linear-weight recovery.
* `wenoUD5Alpha_smooth_p1_taylor`, `sum_wenoUD5Alpha_smooth_p1_taylor`,
  `wenoUD5Weight_smooth_p1_isBigO`, `wenoUD5Weight_smooth_isBigO`, `wenoUD5_smooth_fifth_order`:
  smooth-region (`f'(x) ≠ 0`) asymptotics (`O(h^(4p+1))`) and fifth-order convergence.
* `wenoUD5Weight_crit1_p1_taylor`, `wenoUD5Weight_crit1_p1_not_isBigO_cube`,
  `wenoUD5Weight_crit1_p2_taylor`, `wenoUD5Weight_crit1_p2_isBigO_cube`,
  `wenoUD5_p2_fifth_order_of_deriv_two_ne_zero`, `wenoUD5_crit1_p2_fifth_order`: first-order
  critical-point (`f'(x) = 0`, `f''(x) ≠ 0`) analysis (`p = 1` vs. `p = 2`).
* `erratum_wenoUD5_alpha_smooth_counterexample`, `erratum_wenoUD5_crit1_p1_counterexample`,
  `erratum_wenoUD5_crit1_p2_counterexample`, `erratum_wenoUD5_substencil_cost`: verified errata.
* `OpCost`, `WenoExpr`, `wenoUD5TotalCost_eq_wenoLOCTotalCost_add`: cost comparison vs. WENO-LOC.

## Source correspondence

* Section 3 (`\label{r3g}`, lines 345–402) and
  Section 3.4 (computational cost, lines 804–823).

## Formalization Notes

* Smooth `α_k` (`p = 1`) and critical-point `ω_k` (`p = 1`) omit `|·|` around
  `f'' f^(4) + (f''')²` (`ω₀` in `\label{WUD12}` writes `+752/1125` instead of `-16/375`);
  critical-point `ω_k` (`p = 2`) states `(-681/686, 761/2369, -457/1995)` instead of
  `(-1792/16875, 7168/16875, -1792/5625)`. The substencil `α_k` cost row omits `1×` from `d_k`.
-/

@[expose] public section

namespace Papers.arxiv_1909_13023

open NumericalAnalysis Filter Topology

/-! ### 1. Novel Global Smoothness Indicator ζ and Taylor Expansion -/

section ZetaIndicator

/-- Novel sixth-order global smoothness indicator
`ζ(v) = |(v₀ - 2 v₁ + v₂)² - 2 (v₁ - 2 v₂ + v₃)² + (v₂ - 2 v₃ + v₄)²|` on a 5-point stencil. -/
noncomputable def wenoUD5Zeta (v : Fin 5 → ℝ) : ℝ :=
  |(v 0 - 2 * v 1 + v 2) ^ 2 - 2 * (v 1 - 2 * v 2 + v 3) ^ 2 + (v 2 - 2 * v 3 + v 4) ^ 2|
theorem wenoUD5Zeta_def (v : Fin 5 → ℝ) : wenoUD5Zeta v =
    |(v 0 - 2 * v 1 + v 2) ^ 2 - 2 * (v 1 - 2 * v 2 + v 3) ^ 2 + (v 2 - 2 * v 3 + v 4) ^ 2| := rfl

/-- Nonnegativity of `wenoUD5Zeta`. -/
theorem wenoUD5Zeta_nonneg (v : Fin 5 → ℝ) : 0 ≤ wenoUD5Zeta v := abs_nonneg _
@[simp] theorem wenoUD5Zeta_const (c : ℝ) : wenoUD5Zeta (fun _ ↦ c) = 0 := by
  rw [wenoUD5Zeta_def, show (c - 2 * c + c) ^ 2 - 2 * (c - 2 * c + c) ^ 2 +
    (c - 2 * c + c) ^ 2 = 0 by ring, abs_zero]
@[simp] theorem wenoUD5Zeta_add_const (v : Fin 5 → ℝ) (c : ℝ) :
    wenoUD5Zeta (fun j ↦ v j + c) = wenoUD5Zeta v := by
  rw [wenoUD5Zeta_def, wenoUD5Zeta_def]; congr 1; ring

/-- Equivalence of `wenoUD5Zeta` with second-order `undividedDiff`. -/
theorem wenoUD5Zeta_eq_undividedDiff (f : ℤ → ℝ) (i : ℤ) :
    wenoUD5Zeta ![f (i - 2), f (i - 1), f i, f (i + 1), f (i + 2)] =
      |undividedDiff f (i - 2) 2 ^ 2 - 2 * undividedDiff f (i - 1) 2 ^ 2 +
        undividedDiff f i 2 ^ 2| := by
  rw [wenoUD5Zeta_def]; simp only [undividedDiff_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, show i - 2 + 2 = i by omega, show i - 2 + 1 = i - 1 by omega,
    show i - 1 + 2 = i + 1 by omega, show i - 1 + 1 = i by omega]; congr 1; ring

/-- Exact vanishing of `wenoUD5Zeta` on every quadratic polynomial `y ↦ a y² + b y + c`. -/
theorem wenoUD5Zeta_quadratic (a b c x h : ℝ) :
    wenoUD5Zeta (weno5Stencil (fun y ↦ a * y ^ 2 + b * y + c) x h) = 0 := by
  rw [wenoUD5Zeta_def]; simp only [weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two,
    weno5Stencil_three, weno5Stencil_four]
  rw [show ((a * (x - 2 * h) ^ 2 + b * (x - 2 * h) + c) -
      2 * (a * (x - h) ^ 2 + b * (x - h) + c) + (a * x ^ 2 + b * x + c)) ^ 2 -
      2 * ((a * (x - h) ^ 2 + b * (x - h) + c) - 2 * (a * x ^ 2 + b * x + c) +
      (a * (x + h) ^ 2 + b * (x + h) + c)) ^ 2 +
      ((a * x ^ 2 + b * x + c) - 2 * (a * (x + h) ^ 2 + b * (x + h) + c) +
      (a * (x + 2 * h) ^ 2 + b * (x + 2 * h) + c)) ^ 2 = 0 by ring, abs_zero]

private lemma isBigO_pow_of_le (F : Filter ℝ) (hF : F ≤ 𝓝 0) {a b : ℕ} (hba : b ≤ a) :
    (fun h : ℝ ↦ h ^ a) =O[F] (fun h : ℝ ↦ h ^ b) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
  filter_upwards [hF (Metric.ball_mem_nhds 0 zero_lt_one)] with h hh
  have hlt : |h| < 1 := by simpa [Real.dist_eq] using hh
  simp only [Real.norm_eq_abs, one_mul, abs_pow]; rw [show a = b + (a - b) by omega, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg h) b) (pow_le_one₀ (abs_nonneg h) hlt.le)
private lemma isBigO_of_sub_isBigO {F : Filter ℝ} (hF : F ≤ 𝓝 0) {u : ℝ → ℝ} {c : ℝ}
    {m n : ℕ} (hmn : m ≤ n) (hu : (fun h ↦ u h - c * h ^ m) =O[F] (fun h ↦ h ^ n)) :
    u =O[F] (fun h ↦ h ^ m) :=
  ((hu.trans (isBigO_pow_of_le F hF hmn)).add
    ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ m) F).const_mul_left c)).congr_left fun h ↦ by ring
private lemma sq_sub_sq_isBigO {F : Filter ℝ} (hF : F ≤ 𝓝 0) {u p : ℝ → ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hup : (fun h ↦ u h - p h) =O[F] (fun h ↦ h ^ n)) (hp : p =O[F] (fun h ↦ h ^ m)) :
    (fun h ↦ u h ^ 2 - p h ^ 2) =O[F] (fun h ↦ h ^ (n + m)) :=
  (hup.mul (((hup.trans (isBigO_pow_of_le F hF hmn)).add hp).congr_left (fun h ↦ by ring) |>.add
    hp)).congr (fun h ↦ by ring) (fun h ↦ by rw [pow_add])
private lemma poly_deg5_isBigO_pow_two (a₂ a₃ a₄ a₅ : ℝ) :
    (fun h : ℝ ↦ a₂ * h ^ 2 + a₃ * h ^ 3 + a₄ * h ^ 4 + a₅ * h ^ 5) =O[𝓝 0] (fun h : ℝ ↦ h ^ 2) :=
  ((((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 0)).const_mul_left a₂).add
    ((isBigO_pow_of_le (𝓝 0) le_rfl (by omega : 2 ≤ 3)).const_mul_left a₃)).add
    ((isBigO_pow_of_le (𝓝 0) le_rfl (by omega : 2 ≤ 4)).const_mul_left a₄)).add
    ((isBigO_pow_of_le (𝓝 0) le_rfl (by omega : 2 ≤ 5)).const_mul_left a₅) |>.congr_left
    fun h ↦ by ring
private lemma diff1_taylor_isBigO {f : ℝ → ℝ} {x : ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f x) (c : ℝ) :
    (fun h : ℝ ↦ (f (x + (c + 1) * h) - f (x + c * h)) - ∑ k ∈ Finset.range n,
      (iteratedDeriv k f x / (k.factorial : ℝ)) * (((c + 1) ^ k - c ^ k) * h ^ k))
      =O[𝓝 0] (fun h ↦ h ^ n) := by
  refine ((taylor_shift_isBigO hf (c + 1)).sub (taylor_shift_isBigO hf c)).congr_left fun h ↦ ?_
  rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, mul_pow]; ring
private lemma diff2_taylor_isBigO {f : ℝ → ℝ} {x : ℝ} {n : ℕ} (hf : ContDiffAt ℝ n f x) (c : ℝ) :
    (fun h : ℝ ↦ (f (x + (c - 1) * h) - 2 * f (x + c * h) + f (x + (c + 1) * h)) -
      ∑ k ∈ Finset.range n, (iteratedDeriv k f x / (k.factorial : ℝ)) *
        (((c - 1) ^ k - 2 * c ^ k + (c + 1) ^ k) * h ^ k)) =O[𝓝 0] (fun h ↦ h ^ n) := by
  refine (((taylor_shift_isBigO hf (c - 1)).sub ((taylor_shift_isBigO hf c).const_mul_left 2)).add
    (taylor_shift_isBigO hf (c + 1))).congr_left fun h ↦ ?_
  have hsum :
      (∑ k ∈ Finset.range n, (iteratedDeriv k f x / (k.factorial : ℝ)) * ((c - 1) * h) ^ k) -
        2 * (∑ k ∈ Finset.range n, (iteratedDeriv k f x / (k.factorial : ℝ)) * (c * h) ^ k) +
        (∑ k ∈ Finset.range n, (iteratedDeriv k f x / (k.factorial : ℝ)) * ((c + 1) * h) ^ k) =
      ∑ k ∈ Finset.range n, (iteratedDeriv k f x / (k.factorial : ℝ)) *
        (((c - 1) ^ k - 2 * c ^ k + (c + 1) ^ k) * h ^ k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [mul_pow]; ring
  rw [← hsum]; ring

/-- Universal `O(h⁶)` bound on `wenoUD5Zeta` at any shifted stencil `x + s * h` for `C^4` `f`. -/
theorem wenoUD5Zeta_shift_isBigO_pow_six {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 4 f x) (s : ℝ) :
    (fun h : ℝ ↦ wenoUD5Zeta (weno5Stencil f (x + s * h) h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 6) := by
  let f2 := iteratedDeriv 2 f x; let f3 := iteratedDeriv 3 f x
  let p : ℝ → ℝ → ℝ := fun c h ↦ f2 * h ^ 2 + c * f3 * h ^ 3
  have hd_sq : ∀ c : ℝ, (fun h : ℝ ↦ (f (x + (c - 1) * h) - 2 * f (x + c * h) +
      f (x + (c + 1) * h)) ^ 2 - p c h ^ 2) =O[𝓝 0] (fun h ↦ h ^ 6) := fun c ↦ by
    have hlin : (fun h ↦ f (x + (c - 1) * h) - 2 * f (x + c * h) + f (x + (c + 1) * h) - p c h)
        =O[𝓝 0] (fun h ↦ h ^ 4) := (diff2_taylor_isBigO hf c).congr_left fun h ↦ by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, Nat.cast_mul, Nat.cast_one]; ring
    exact sq_sub_sq_isBigO le_rfl (by omega) hlin
      (poly_deg5_isBigO_pow_two f2 (c * f3) 0 0 |>.congr_left fun h ↦ by simp only [p]; ring)
  have hS : (fun h : ℝ ↦ (weno5Stencil f (x + s * h) h 0 - 2 * weno5Stencil f (x + s * h) h 1 +
      weno5Stencil f (x + s * h) h 2) ^ 2 - 2 * (weno5Stencil f (x + s * h) h 1 -
      2 * weno5Stencil f (x + s * h) h 2 + weno5Stencil f (x + s * h) h 3) ^ 2 +
      (weno5Stencil f (x + s * h) h 2 - 2 * weno5Stencil f (x + s * h) h 3 +
      weno5Stencil f (x + s * h) h 4) ^ 2) =O[𝓝 0] (fun h ↦ h ^ 6) :=
    ((((hd_sq (s - 1)).sub ((hd_sq s).const_mul_left 2)).add (hd_sq (s + 1))).add
      ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 6) (𝓝 0)).const_mul_left
        (2 * f3 ^ 2))).congr_left fun h ↦ by
      simp only [weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two, weno5Stencil_three,
        weno5Stencil_four, p, show x + (s - 1 - 1) * h = x + s * h - 2 * h by ring,
        show x + (s - 1) * h = x + s * h - h by ring, show x + (s - 1 + 1) * h = x + s * h by ring,
        show x + (s + 1 - 1) * h = x + s * h by ring, show x + (s + 1) * h = x + s * h + h by ring,
        show x + (s + 1 + 1) * h = x + s * h + 2 * h by ring]; ring
  exact hS.norm_left.congr_left fun h ↦ by rw [Real.norm_eq_abs, wenoUD5Zeta_def]

/-- Universal `O(h⁶)` bound on `wenoUD5Zeta` at `x` for any `ContDiffAt ℝ 4 f x`. -/
theorem wenoUD5Zeta_isBigO_pow_six {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 4 f x) :
    (fun h : ℝ ↦ wenoUD5Zeta (weno5Stencil f x h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ 6) := by
  simpa using wenoUD5Zeta_shift_isBigO_pow_six hf 0

/-- Exact sixth-order Taylor expansion of `wenoUD5Zeta` for `ContDiffAt ℝ 6 f x`:
`ζ = 2 |f'' f^(4) + (f''')²| h⁶ + O(h⁸)`. -/
theorem wenoUD5Zeta_taylor_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x) :
    (fun h : ℝ ↦ wenoUD5Zeta (weno5Stencil f x h) -
        2 * |iteratedDeriv 2 f x * iteratedDeriv 4 f x + (iteratedDeriv 3 f x) ^ 2| * h ^ 6)
      =O[𝓝 0] (fun h ↦ h ^ 8) := by
  let f2 := iteratedDeriv 2 f x; let f3 := iteratedDeriv 3 f x
  let f4 := iteratedDeriv 4 f x; let f5 := iteratedDeriv 5 f x
  let q : ℝ → ℝ → ℝ := fun c h ↦ f2 * h ^ 2 + c * f3 * h ^ 3 +
    ((6 * c ^ 2 + 1) / 12) * f4 * h ^ 4 + ((2 * c ^ 3 + c) / 12) * f5 * h ^ 5
  have hd_sq : ∀ c : ℝ, (fun h : ℝ ↦ (f (x + (c - 1) * h) - 2 * f (x + c * h) +
      f (x + (c + 1) * h)) ^ 2 - q c h ^ 2) =O[𝓝 0] (fun h ↦ h ^ 8) := fun c ↦ by
    have hlin : (fun h ↦ f (x + (c - 1) * h) - 2 * f (x + c * h) + f (x + (c + 1) * h) - q c h)
        =O[𝓝 0] (fun h ↦ h ^ 6) := (diff2_taylor_isBigO hf c).congr_left fun h ↦ by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, Nat.cast_mul, Nat.cast_one]; ring
    exact sq_sub_sq_isBigO le_rfl (by omega) hlin (poly_deg5_isBigO_pow_two f2 (c * f3)
      (((6 * c ^ 2 + 1) / 12) * f4) (((2 * c ^ 3 + c) / 12) * f5))
  let S : ℝ → ℝ := fun h ↦ (weno5Stencil f x h 0 - 2 * weno5Stencil f x h 1 +
      weno5Stencil f x h 2) ^ 2 - 2 * (weno5Stencil f x h 1 - 2 * weno5Stencil f x h 2 +
      weno5Stencil f x h 3) ^ 2 + (weno5Stencil f x h 2 - 2 * weno5Stencil f x h 3 +
      weno5Stencil f x h 4) ^ 2
  have hS : (fun h : ℝ ↦ S h - 2 * (f2 * f4 + f3 ^ 2) * h ^ 6) =O[𝓝 0] (fun h ↦ h ^ 8) := by
    have hrem := ((hd_sq (-1)).sub ((hd_sq 0).const_mul_left 2)).add (hd_sq 1)
    have h8 := (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 8) (𝓝 0)).const_mul_left
      ((2 / 3 : ℝ) * f4 ^ 2 + f3 * f5)
    have h10 := (isBigO_pow_of_le (𝓝 0) le_rfl (by omega : 8 ≤ 10)).const_mul_left
      ((1 / 8 : ℝ) * f5 ^ 2)
    refine ((hrem.add h8).add h10).congr_left fun h ↦ ?_
    simp only [S, weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two, weno5Stencil_three,
      weno5Stencil_four, q, show x + (-1 - 1 : ℝ) * h = x - 2 * h by ring,
      show x + (-1 : ℝ) * h = x - h by ring, show x + (-1 + 1 : ℝ) * h = x by ring,
      show x + (0 - 1 : ℝ) * h = x - h by ring, show x + (0 : ℝ) * h = x by ring,
      show x + (0 + 1 : ℝ) * h = x + h by ring, show x + (1 - 1 : ℝ) * h = x by ring,
      show x + (1 : ℝ) * h = x + h by ring, show x + (1 + 1 : ℝ) * h = x + 2 * h by ring]; ring
  rw [Asymptotics.isBigO_iff] at hS ⊢; obtain ⟨C, hC⟩ := hS; refine ⟨C, ?_⟩
  filter_upwards [hC] with h hh; simp only [Real.norm_eq_abs] at hh ⊢
  have hp6 : 0 ≤ h ^ 6 := by rw [show h ^ 6 = (h ^ 3) ^ 2 by ring]; exact sq_nonneg _
  rw [wenoUD5Zeta_def, ← show |2 * (f2 * f4 + f3 ^ 2) * h ^ 6| = 2 * |f2 * f4 + f3 ^ 2| * h ^ 6 by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hp6]]
  exact (abs_abs_sub_abs_le_abs_sub (S h) (2 * (f2 * f4 + f3 ^ 2) * h ^ 6)).trans hh

end ZetaIndicator

/-! ### 2. Proposed WENO-UD5 Nonlinear Weights and Reconstruction -/

section NonlinearWeights

/-- Unnormalized WENO-UD5 weight `α_k = d_k (1 + (ζ / (β_k + ε))^p)`. -/
noncomputable def wenoUD5Alpha (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) : ℝ :=
  weno5ZAlpha ε (wenoUD5Zeta v) p (fun j ↦ weno5LocBeta j v) k
/-- Normalized WENO-UD5 weight `ω_k = α_k / ∑_l α_l`. -/
noncomputable def wenoUD5Weight (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) : ℝ :=
  weno5ZWeight ε (wenoUD5Zeta v) p (fun j ↦ weno5LocBeta j v) k
/-- Fifth-order WENO-UD5 interface flux reconstruction `∑_k ω_k q_k(v)`. -/
noncomputable def wenoUD5Recon (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) : ℝ :=
  weno5Recon (wenoUD5Weight ε p v) v

theorem wenoUD5Alpha_def (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    wenoUD5Alpha ε p v k = weno5ZAlpha ε (wenoUD5Zeta v) p (fun j ↦ weno5LocBeta j v) k := rfl
theorem wenoUD5Weight_def (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    wenoUD5Weight ε p v k = weno5ZWeight ε (wenoUD5Zeta v) p (fun j ↦ weno5LocBeta j v) k := rfl
theorem wenoUD5Recon_def (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) :
    wenoUD5Recon ε p v = weno5Recon (wenoUD5Weight ε p v) v := rfl

/-- Expression of `wenoUD5Weight` as `wenoUD5Alpha k / ∑ l, wenoUD5Alpha l`. -/
theorem wenoUD5Weight_eq_div (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    wenoUD5Weight ε p v k = wenoUD5Alpha ε p v k / ∑ l : Fin 3, wenoUD5Alpha ε p v l := by
  rw [wenoUD5Weight_def, weno5ZWeight_def]; rfl
@[simp] theorem wenoUD5Alpha_add_const (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (c : ℝ) (k : Fin 3) :
    wenoUD5Alpha ε p (fun j ↦ v j + c) k = wenoUD5Alpha ε p v k := by
  simp only [wenoUD5Alpha_def, weno5ZAlpha_def, wenoUD5Zeta_add_const, weno5LocBeta_add_const]
@[simp] theorem wenoUD5Weight_add_const (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (c : ℝ) (k : Fin 3) :
    wenoUD5Weight ε p (fun j ↦ v j + c) k = wenoUD5Weight ε p v k := by
  simp only [wenoUD5Weight_eq_div, wenoUD5Alpha_add_const]

private lemma one_le_sum_wenoUD5Alpha_of_add_pos {ε : ℝ} {p : ℕ} {v : Fin 5 → ℝ}
    (hβ : ∀ j : Fin 3, 0 < weno5LocBeta j v + ε) : 1 ≤ ∑ l : Fin 3, wenoUD5Alpha ε p v l :=
  (sum_weno5LinearWeight_eq_one.symm).trans_le <| Finset.sum_le_sum fun l _ ↦ by
    rw [wenoUD5Alpha_def, weno5ZAlpha_def]
    have hr := pow_nonneg (div_nonneg (wenoUD5Zeta_nonneg v) (hβ l).le) p
    nlinarith [weno5LinearWeight_pos l]

/-- Strict positivity of `wenoUD5Weight` whenever all denominators `weno5LocBeta j v + ε > 0`. -/
theorem wenoUD5Weight_pos_of_add_pos {ε : ℝ} {p : ℕ} {v : Fin 5 → ℝ}
    (hβ : ∀ j : Fin 3, 0 < weno5LocBeta j v + ε) (k : Fin 3) : 0 < wenoUD5Weight ε p v k := by
  rw [wenoUD5Weight_eq_div]
  refine div_pos ?_ (lt_of_lt_of_le zero_lt_one (one_le_sum_wenoUD5Alpha_of_add_pos hβ))
  rw [wenoUD5Alpha_def, weno5ZAlpha_def]
  have hr := pow_nonneg (div_nonneg (wenoUD5Zeta_nonneg v) (hβ k).le) p
  exact mul_pos (weno5LinearWeight_pos k) (by linarith)
/-- Partition of unity for `wenoUD5Weight` whenever all `weno5LocBeta j v + ε > 0`. -/
theorem sum_wenoUD5Weight_eq_one_of_add_pos {ε : ℝ} {p : ℕ} {v : Fin 5 → ℝ}
    (hβ : ∀ j : Fin 3, 0 < weno5LocBeta j v + ε) : ∑ k : Fin 3, wenoUD5Weight ε p v k = 1 := by
  simp only [wenoUD5Weight_eq_div, ← Finset.sum_div]
  exact div_self (lt_of_lt_of_le zero_lt_one (one_le_sum_wenoUD5Alpha_of_add_pos hβ)).ne'
/-- Strict upper bound `wenoUD5Weight < 1` whenever all `weno5LocBeta j v + ε > 0`. -/
theorem wenoUD5Weight_lt_one_of_add_pos {ε : ℝ} {p : ℕ} {v : Fin 5 → ℝ}
    (hβ : ∀ j : Fin 3, 0 < weno5LocBeta j v + ε) (k : Fin 3) : wenoUD5Weight ε p v k < 1 := by
  have hsum := sum_wenoUD5Weight_eq_one_of_add_pos (p := p) hβ
  have hpos := fun l ↦ wenoUD5Weight_pos_of_add_pos (p := p) hβ l
  rw [Fin.sum_univ_three] at hsum; fin_cases k <;> dsimp <;> linarith [hpos 0, hpos 1, hpos 2]

/-- Strict positivity of `wenoUD5Weight` for `0 < ε`. -/
theorem wenoUD5Weight_pos {ε : ℝ} {p : ℕ} (hε : 0 < ε) (v : Fin 5 → ℝ) (k : Fin 3) :
    0 < wenoUD5Weight ε p v k :=
  weno5ZWeight_pos hε (wenoUD5Zeta_nonneg v) (fun j ↦ weno5LocBeta_nonneg j v) k
/-- Nonnegativity of `wenoUD5Weight` for `0 < ε`. -/
theorem wenoUD5Weight_nonneg {ε : ℝ} {p : ℕ} (hε : 0 < ε) (v : Fin 5 → ℝ) (k : Fin 3) :
    0 ≤ wenoUD5Weight ε p v k := (wenoUD5Weight_pos hε v k).le
/-- Strict upper bound `wenoUD5Weight < 1` for `0 < ε`. -/
theorem wenoUD5Weight_lt_one {ε : ℝ} {p : ℕ} (hε : 0 < ε) (v : Fin 5 → ℝ) (k : Fin 3) :
    wenoUD5Weight ε p v k < 1 :=
  weno5ZWeight_lt_one hε (wenoUD5Zeta_nonneg v) (fun j ↦ weno5LocBeta_nonneg j v) k
/-- Partition of unity for `wenoUD5Weight` when `0 < ε`. -/
theorem sum_wenoUD5Weight_eq_one {ε : ℝ} {p : ℕ} (hε : 0 < ε) (v : Fin 5 → ℝ) :
    ∑ k : Fin 3, wenoUD5Weight ε p v k = 1 :=
  sum_weno5ZWeight_eq_one hε (wenoUD5Zeta_nonneg v) (fun j ↦ weno5LocBeta_nonneg j v)

/-- Strict positivity of `wenoUD5Weight` at `ε = 0` when all `0 < weno5LocBeta j v`. -/
theorem wenoUD5Weight_zero_pos {p : ℕ} {v : Fin 5 → ℝ} (hβ : ∀ j, 0 < weno5LocBeta j v)
    (k : Fin 3) : 0 < wenoUD5Weight 0 p v k :=
  wenoUD5Weight_pos_of_add_pos (fun j ↦ by simpa using hβ j) k
/-- Strict upper bound `wenoUD5Weight < 1` at `ε = 0` when all `0 < weno5LocBeta j v`. -/
theorem wenoUD5Weight_zero_lt_one {p : ℕ} {v : Fin 5 → ℝ} (hβ : ∀ j, 0 < weno5LocBeta j v)
    (k : Fin 3) : wenoUD5Weight 0 p v k < 1 :=
  wenoUD5Weight_lt_one_of_add_pos (fun j ↦ by simpa using hβ j) k
/-- Partition of unity for `wenoUD5Weight` at `ε = 0` when all `0 < weno5LocBeta j v`. -/
theorem sum_wenoUD5Weight_zero_eq_one {p : ℕ} {v : Fin 5 → ℝ} (hβ : ∀ j, 0 < weno5LocBeta j v) :
    ∑ k : Fin 3, wenoUD5Weight 0 p v k = 1 :=
  sum_wenoUD5Weight_eq_one_of_add_pos (fun j ↦ by simpa using hβ j)

/-- Constant reproduction for `wenoUD5Recon` when `0 < ε`. -/
theorem wenoUD5Recon_const {ε : ℝ} {p : ℕ} (hε : 0 < ε) (c : ℝ) :
    wenoUD5Recon ε p (fun _ ↦ c) = c := by
  rw [wenoUD5Recon_def]; exact weno5Recon_const (sum_wenoUD5Weight_eq_one hε _) c
/-- Shift equivariance for `wenoUD5Recon` when `0 < ε`. -/
theorem wenoUD5Recon_add_const {ε : ℝ} {p : ℕ} (hε : 0 < ε) (v : Fin 5 → ℝ) (c : ℝ) :
    wenoUD5Recon ε p (fun j ↦ v j + c) = wenoUD5Recon ε p v + c := by
  rw [wenoUD5Recon_def, wenoUD5Recon_def, show wenoUD5Weight ε p (fun j ↦ v j + c) =
    wenoUD5Weight ε p v from funext (wenoUD5Weight_add_const ε p v c)]
  exact weno5Recon_add_const (sum_wenoUD5Weight_eq_one hε v) v c
/-- Exact recovery of ideal linear weights on any quadratic polynomial when `1 ≤ p`. -/
theorem wenoUD5Weight_quadratic (ε : ℝ) {p : ℕ} (hp : 1 ≤ p) (a b c x h : ℝ) (k : Fin 3) :
    wenoUD5Weight ε p (weno5Stencil (fun y ↦ a * y ^ 2 + b * y + c) x h) k =
      weno5LinearWeight k := by
  rw [wenoUD5Weight_def, wenoUD5Zeta_quadratic]; exact weno5ZWeight_zero_tau hp _ k

end NonlinearWeights

/-! ### 3. Smooth-Region Convergence Analysis (f'(x) ≠ 0) -/

section SmoothRegion

private lemma weno5LocBeta_eq_diffs (f : ℝ → ℝ) (x s h : ℝ) (k : Fin 3) :
    let c := s + (k : ℝ) - 1
    weno5LocBeta k (weno5Stencil f (x + s * h) h) = (1 / 2) *
      ((f (x + c * h) - f (x + (c - 1) * h)) ^ 2 + (f (x + (c + 1) * h) - f (x + c * h)) ^ 2) +
      (f (x + (c - 1) * h) - 2 * f (x + c * h) + f (x + (c + 1) * h)) ^ 2 := by
  fin_cases k <;> dsimp only <;> rw [weno5LocBeta_def]
  · simp only [Nat.cast_zero, weno5Stencil_zero, weno5Stencil_one, weno5Stencil_two,
      show x + (s + 0 - 1 - 1) * h = x + s * h - 2 * h by ring,
      show x + (s + 0 - 1) * h = x + s * h - h by ring,
      show x + (s + 0 - 1 + 1) * h = x + s * h by ring]; ring
  · simp only [Nat.cast_one, weno5Stencil_one, weno5Stencil_two, weno5Stencil_three,
      show x + (s + 1 - 1 - 1) * h = x + s * h - h by ring,
      show x + (s + 1 - 1) * h = x + s * h by ring,
      show x + (s + 1 - 1 + 1) * h = x + s * h + h by ring]
  · simp only [Nat.cast_ofNat, weno5Stencil_two, weno5Stencil_three, weno5Stencil_four,
      show x + (s + 2 - 1 - 1) * h = x + s * h by ring,
      show x + (s + 2 - 1) * h = x + s * h + h by ring,
      show x + (s + 2 - 1 + 1) * h = x + s * h + 2 * h by ring]; ring
private lemma weno5LocBeta_shift_smooth_isBigO {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (s : ℝ) (k : Fin 3) :
    (fun h : ℝ ↦ weno5LocBeta k (weno5Stencil f (x + s * h) h) - (deriv f x) ^ 2 * h ^ 2)
      =O[𝓝 0] (fun h ↦ h ^ 3) := by
  let c := s + (k : ℝ) - 1
  have h1sq : ∀ d : ℝ, (fun h : ℝ ↦ (f (x + (d + 1) * h) - f (x + d * h)) ^ 2 -
      (deriv f x) ^ 2 * h ^ 2) =O[𝓝 0] (fun h ↦ h ^ 3) := fun d ↦ by
    have hlin : (fun h ↦ f (x + (d + 1) * h) - f (x + d * h) - deriv f x * h) =O[𝓝 0]
        (fun h ↦ h ^ 2) := (diff1_taylor_isBigO hf d).congr_left fun h ↦ by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, Nat.cast_one, iteratedDeriv_one]; ring
    have hp : (fun h : ℝ ↦ deriv f x * h) =O[𝓝 0] (fun h ↦ h ^ 1) := by
      simpa [pow_one] using (Asymptotics.isBigO_refl (fun h : ℝ ↦ h) (𝓝 0)).const_mul_left _
    simpa [mul_pow, show (2 : ℕ) + 1 = 3 by rfl] using sq_sub_sq_isBigO le_rfl (by omega) hlin hp
  have hd2 : (fun h : ℝ ↦ (f (x + (c - 1) * h) - 2 * f (x + c * h) + f (x + (c + 1) * h)) ^ 2)
      =O[𝓝 0] (fun h ↦ h ^ 3) := by
    have hlin : (fun h ↦ f (x + (c - 1) * h) - 2 * f (x + c * h) + f (x + (c + 1) * h))
        =O[𝓝 0] (fun h ↦ h ^ 2) := (diff2_taylor_isBigO hf c).congr_left fun h ↦ by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, Nat.cast_one]; ring
    exact ((hlin.pow 2).congr_right fun h ↦ by rw [← pow_mul]).trans
      (isBigO_pow_of_le (𝓝 0) le_rfl (by omega : 3 ≤ 4))
  refine ((((h1sq (c - 1)).congr_left fun h ↦ by rw [show c - 1 + 1 = c by ring]).add
    (h1sq c)).const_mul_left (1 / 2 : ℝ) |>.add hd2).congr_left fun h ↦ by
      rw [weno5LocBeta_eq_diffs f x s h k]; simp only [c]; ring
private lemma eventually_pos_ge_half_of_taylor {den : ℝ → ℝ} {B : ℝ} {d : ℕ} (hB : 0 < B)
    (hd : ∀ h : ℝ, 0 ≤ h ^ d)
    (hden : (fun h ↦ den h - B * h ^ d) =O[𝓝[≠] 0] (fun h ↦ h ^ (d + 1))) :
    ∀ᶠ h in 𝓝[≠] 0, (B / 2) * h ^ d ≤ den h ∧ 0 < den h := by
  rw [Asymptotics.isBigO_iff] at hden; obtain ⟨C, hC⟩ := hden
  have hball : ∀ᶠ h in 𝓝[≠] 0, |h| < B / (2 * (|C| + 1)) := nhdsWithin_le_nhds (by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self
      (by positivity : 0 < B / (2 * (|C| + 1))))] with h hh; simpa [Real.dist_eq] using hh)
  filter_upwards [hC, hball, self_mem_nhdsWithin] with h hh hlt hne
  simp only [Real.norm_eq_abs, abs_pow] at hh
  have hC_bd : C * |h| ≤ B / 2 := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|C| + 1))] at hlt
    have h1 := mul_le_mul_of_nonneg_right (by linarith [le_abs_self C] : C ≤ |C| + 1) (abs_nonneg h)
    nlinarith
  have hsub : |den h - B * h ^ d| ≤ (B / 2) * h ^ d :=
    calc |den h - B * h ^ d| ≤ C * |h| ^ (d + 1) := hh
      _ = (C * |h|) * |h| ^ d := by ring
      _ ≤ (B / 2) * |h| ^ d := mul_le_mul_of_nonneg_right hC_bd (pow_nonneg (abs_nonneg h) d)
      _ = (B / 2) * h ^ d := by rw [← abs_pow, abs_of_nonneg (hd h)]
  have hge : (B / 2) * h ^ d ≤ den h := by linarith [(abs_le.mp hsub).1]
  exact ⟨hge, lt_of_lt_of_le (mul_pos (half_pos hB)
    (lt_of_le_of_ne (hd h) (pow_ne_zero d hne).symm)) hge⟩
private lemma isBigO_div_of_lower {num den : ℝ → ℝ} {c : ℝ} {a d : ℕ} (hda : d ≤ a) (hc : 0 < c)
    (hd : ∀ h : ℝ, 0 ≤ h ^ d) (hnum : num =O[𝓝[≠] 0] (fun h ↦ h ^ a))
    (hden : ∀ᶠ h in 𝓝[≠] 0, c * h ^ d ≤ den h) :
    (fun h ↦ num h / den h) =O[𝓝[≠] 0] (fun h ↦ h ^ (a - d)) := by
  rw [Asymptotics.isBigO_iff] at hnum ⊢; obtain ⟨C, hC⟩ := hnum; refine ⟨C / c, ?_⟩
  filter_upwards [hC, hden, self_mem_nhdsWithin] with h hh hle hne
  have hden_pos := lt_of_lt_of_le (mul_pos hc (lt_of_le_of_ne (hd h) (pow_ne_zero d hne).symm)) hle
  simp only [Real.norm_eq_abs, abs_pow] at hh ⊢
  rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have hC0 := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hh) (pow_pos (abs_pos.mpr hne) a)
  calc |num h| ≤ C * |h| ^ a := hh
    _ = (C / c) * |h| ^ (a - d) * (c * h ^ d) := by
        rw [show |h| ^ a = |h| ^ (a - d) * |h| ^ d by rw [← pow_add, Nat.sub_add_cancel hda],
          show h ^ d = |h| ^ d by rw [← abs_pow, abs_of_nonneg (hd h)]]; field_simp [hc.ne']
    _ ≤ (C / c) * |h| ^ (a - d) * den h := by gcongr
private lemma div_taylor_isBigO {num den : ℝ → ℝ} {A B : ℝ} {a d : ℕ} (hda : d ≤ a) (hB : 0 < B)
    (hd : ∀ h : ℝ, 0 ≤ h ^ d) (hnum : (fun h ↦ num h - A * h ^ a) =O[𝓝[≠] 0] (fun h ↦ h ^ (a + 1)))
    (hden : (fun h ↦ den h - B * h ^ d) =O[𝓝[≠] 0] (fun h ↦ h ^ (d + 1))) :
    (fun h ↦ num h / den h - (A / B) * h ^ (a - d)) =O[𝓝[≠] 0] (fun h ↦ h ^ (a - d + 1)) := by
  have hlow := eventually_pos_ge_half_of_taylor hB hd hden
  have h2 : (fun h ↦ (A / B) * h ^ (a - d) * (den h - B * h ^ d))
      =O[𝓝[≠] 0] (fun h ↦ h ^ (a + 1)) :=
    (((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ (a - d)) (𝓝[≠] 0)).const_mul_left
      (A / B)).mul hden).congr (fun h ↦ by ring)
      (fun h ↦ by rw [← pow_add, show a - d + (d + 1) = a + 1 by omega])
  have hdiv := isBigO_div_of_lower (by omega : d ≤ a + 1) (half_pos hB) hd (hnum.sub h2)
    (hlow.mono fun h hh ↦ hh.1)
  rw [show a + 1 - d = a - d + 1 by omega] at hdiv
  refine hdiv.congr' ?_ EventuallyEq.rfl; filter_upwards [hlow] with h hl
  rw [show h ^ a = h ^ (a - d) * h ^ d by rw [← pow_add, Nat.sub_add_cancel hda]]
  field_simp [hl.2.ne', hB.ne']; ring
private lemma div_one_add_nonneg_isBigO {F : Filter ℝ} {num S g : ℝ → ℝ}
    (hS : ∀ᶠ h in F, 0 ≤ S h) (hnum : num =O[F] g) : (fun h ↦ num h / (1 + S h)) =O[F] g := by
  rw [Asymptotics.isBigO_iff] at hnum ⊢; obtain ⟨C, hC⟩ := hnum; refine ⟨C, ?_⟩
  filter_upwards [hC, hS] with h hc hs; simp only [Real.norm_eq_abs] at hc ⊢
  rw [abs_div, abs_of_pos (by linarith : 0 < 1 + S h)]
  exact (div_le_div_of_nonneg_left (abs_nonneg (num h)) zero_lt_one
    (by linarith : 1 ≤ 1 + S h)).trans (by simpa [div_one] using hc)
private lemma weno5ZWeight_zero_sub_linear_eq {p : ℕ} {τ : ℝ} {β : Fin 3 → ℝ}
    (hβ : ∀ l : Fin 3, 0 < β l) (hτ : 0 ≤ τ) (k : Fin 3) :
    weno5ZWeight 0 τ p β k - weno5LinearWeight k = weno5LinearWeight k *
      ((τ / β k) ^ p - ∑ l : Fin 3, weno5LinearWeight l * (τ / β l) ^ p) /
      (1 + ∑ l : Fin 3, weno5LinearWeight l * (τ / β l) ^ p) := by
  have hs : 0 ≤ ∑ l : Fin 3, weno5LinearWeight l * (τ / β l) ^ p := Finset.sum_nonneg fun l _ ↦
    mul_nonneg (weno5LinearWeight_nonneg l) (pow_nonneg (div_nonneg hτ (hβ l).le) p)
  rw [weno5ZWeight_def]; simp only [weno5ZAlpha_def, add_zero, mul_add, mul_one,
    Finset.sum_add_distrib, sum_weno5LinearWeight_eq_one]
  field_simp [(by linarith : 0 < 1 + ∑ l : Fin 3, weno5LinearWeight l * (τ / β l) ^ p).ne']; ring
private lemma sum_fin3_const_mul_isBigO {F : Filter ℝ} {f : Fin 3 → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ l : Fin 3, f l =O[F] g) (a : Fin 3 → ℝ) : (fun h ↦ ∑ l : Fin 3, a l * f l h) =O[F] g :=
  ((((hf 0).const_mul_left (a 0)).add ((hf 1).const_mul_left (a 1))).add
    ((hf 2).const_mul_left (a 2))).congr_left fun h ↦ by simp only [Fin.sum_univ_three]
private lemma weno5ZWeight_sub_linear_of_div_diff_isBigO {τ : ℝ → ℝ} {β : Fin 3 → ℝ → ℝ}
    {r₀ g : ℝ → ℝ} {p : ℕ} (hτ : ∀ h, 0 ≤ τ h) (hβ : ∀ l : Fin 3, ∀ᶠ h in 𝓝[≠] 0, 0 < β l h)
    (hr : ∀ l : Fin 3, (fun h ↦ (τ h / β l h) ^ p - r₀ h) =O[𝓝[≠] 0] g) (k : Fin 3) :
    (fun h ↦ weno5ZWeight 0 (τ h) p (fun l ↦ β l h) k - weno5LinearWeight k) =O[𝓝[≠] 0] g := by
  let r : Fin 3 → ℝ → ℝ := fun l h ↦ (τ h / β l h) ^ p
  have hnum := ((hr k).sub (sum_fin3_const_mul_isBigO hr weno5LinearWeight)).const_mul_left
    (weno5LinearWeight k)
  have hS : ∀ᶠ h in 𝓝[≠] 0, 0 ≤ ∑ l : Fin 3, weno5LinearWeight l * r l h := by
    filter_upwards [hβ 0, hβ 1, hβ 2] with h hb0 hb1 hb2
    have hβpos : ∀ l : Fin 3, 0 < β l h := fun l ↦ by fin_cases l <;> assumption
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (weno5LinearWeight_nonneg l)
      (pow_nonneg (div_nonneg (hτ h) (hβpos l).le) p)
  refine (div_one_add_nonneg_isBigO hS hnum).congr' ?_ EventuallyEq.rfl
  filter_upwards [hβ 0, hβ 1, hβ 2] with h hb0 hb1 hb2
  have hβpos : ∀ l : Fin 3, 0 < β l h := fun l ↦ by fin_cases l <;> assumption
  have hsum : ∑ l : Fin 3, weno5LinearWeight l * (r l h - r₀ h) =
      (∑ l : Fin 3, weno5LinearWeight l * r l h) - r₀ h := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_weno5LinearWeight_eq_one,
      one_mul]
  rw [weno5ZWeight_zero_sub_linear_eq hβpos (hτ h) k, hsum]; dsimp only [r]; congr 2; ring
private lemma weno5ZWeight_taylor_isBigO {τ : ℝ → ℝ} {β : Fin 3 → ℝ → ℝ} {c : Fin 3 → ℝ}
    {p m n : ℕ} (hmn : m ≤ n) (hn2m : n ≤ 2 * m) (hτ : ∀ h, 0 ≤ τ h)
    (hβ : ∀ l : Fin 3, ∀ᶠ h in 𝓝[≠] 0, 0 < β l h)
    (hr : ∀ l : Fin 3, (fun h ↦ (τ h / β l h) ^ p - c l * h ^ m) =O[𝓝[≠] 0] (fun h ↦ h ^ n))
    (k : Fin 3) :
    (fun h ↦ weno5ZWeight 0 (τ h) p (fun l ↦ β l h) k - (weno5LinearWeight k +
      weno5LinearWeight k * (c k - ∑ l : Fin 3, weno5LinearWeight l * c l) * h ^ m))
      =O[𝓝[≠] 0] (fun h ↦ h ^ n) := by
  let r : Fin 3 → ℝ → ℝ := fun l h ↦ (τ h / β l h) ^ p
  let S : ℝ → ℝ := fun h ↦ ∑ l : Fin 3, weno5LinearWeight l * r l h
  let cAvg : ℝ := ∑ l : Fin 3, weno5LinearWeight l * c l
  have hS_bd := sum_fin3_const_mul_isBigO
    (fun l ↦ isBigO_of_sub_isBigO nhdsWithin_le_nhds hmn (hr l)) weno5LinearWeight
  have hS_sq : (fun h : ℝ ↦ h ^ m * S h) =O[𝓝[≠] 0] (fun h ↦ h ^ n) :=
    ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ m) (𝓝[≠] 0)).mul hS_bd).congr_right
      (fun h ↦ by rw [← pow_add, show m + m = 2 * m by omega]) |>.trans
      (isBigO_pow_of_le (𝓝[≠] 0) nhdsWithin_le_nhds hn2m)
  have hnum_bd := (((hr k).sub (sum_fin3_const_mul_isBigO hr weno5LinearWeight)).sub
    (hS_sq.const_mul_left (c k - cAvg))).const_mul_left (weno5LinearWeight k)
  have hS_nonneg : ∀ᶠ h in 𝓝[≠] 0, 0 ≤ S h := by
    filter_upwards [hβ 0, hβ 1, hβ 2] with h hb0 hb1 hb2
    have hβpos : ∀ l : Fin 3, 0 < β l h := fun l ↦ by fin_cases l <;> assumption
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (weno5LinearWeight_nonneg l)
      (pow_nonneg (div_nonneg (hτ h) (hβpos l).le) p)
  refine (div_one_add_nonneg_isBigO hS_nonneg hnum_bd).congr' ?_ EventuallyEq.rfl
  filter_upwards [hβ 0, hβ 1, hβ 2, hS_nonneg] with h hb0 hb1 hb2 hs
  have hβpos : ∀ l : Fin 3, 0 < β l h := fun l ↦ by fin_cases l <;> assumption
  have hsum_r : ∑ l : Fin 3, weno5LinearWeight l * (r l h - c l * h ^ m) = S h - cAvg * h ^ m := by
    simp only [S, cAvg, mul_sub, Finset.sum_sub_distrib, ← mul_assoc]; rw [← Finset.sum_mul]
  rw [sub_add_eq_sub_sub, weno5ZWeight_zero_sub_linear_eq hβpos (hτ h) k]
  change _ = weno5LinearWeight k * (r k h - S h) / (1 + S h) -
    weno5LinearWeight k * (c k - cAvg) * h ^ m
  rw [hsum_r]; field_simp [(by linarith : 0 < 1 + S h).ne']; ring
private lemma not_isBigO_pow_succ_of_taylor {g : ℝ → ℝ} {a : ℝ} {m n : ℕ} (hm : m < n) (ha : a ≠ 0)
    (hg : (fun h : ℝ ↦ g h - a * h ^ m) =O[𝓝[≠] 0] (fun h ↦ h ^ n)) :
    ¬ (g =O[𝓝[≠] 0] (fun h ↦ h ^ n)) := by
  intro hgo
  have hlead : (fun h : ℝ ↦ a * h ^ m) =O[𝓝[≠] 0] (fun h ↦ h ^ n) :=
    (hgo.sub hg).congr_left fun h ↦ by ring
  have hconst : (fun _ : ℝ ↦ a) =O[𝓝[≠] 0] (fun h ↦ h ^ (n - m)) := by
    rw [Asymptotics.isBigO_iff] at hlead ⊢; obtain ⟨C, hC⟩ := hlead; refine ⟨C, ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin] with h hh hne
    simp only [Real.norm_eq_abs, abs_mul, abs_pow] at hh ⊢
    rw [show n = (n - m) + m by omega, pow_add, ← mul_assoc] at hh
    exact le_of_mul_le_mul_right hh (pow_pos (abs_pos.mpr hne) m)
  have hp0 : Tendsto (fun h : ℝ ↦ h ^ (n - m)) (𝓝[≠] 0) (𝓝 0) := by
    simpa [zero_pow (by omega : n - m ≠ 0)] using
      ((continuous_pow (n - m)).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  exact ha (tendsto_nhds_unique tendsto_const_nhds (hconst.trans_tendsto hp0))
private lemma poly_quartic_derivs (a₁ a₂ a₄ : ℝ) :
    let f : ℝ → ℝ := fun t ↦ a₁ * t + a₂ * t ^ 2 / 2 + a₄ * t ^ 4 / 24
    ContDiffAt ℝ 6 f 0 ∧ deriv f 0 = a₁ ∧ iteratedDeriv 2 f 0 = a₂ ∧
      iteratedDeriv 3 f 0 = 0 ∧ iteratedDeriv 4 f 0 = a₄ := by
  intro f
  have hcd : ContDiff ℝ ⊤ f := (((contDiff_const.mul contDiff_id).add
    ((contDiff_const.mul (contDiff_id.pow 2)).div_const 2)).add
    ((contDiff_const.mul (contDiff_id.pow 4)).div_const 24))
  have hd1 : deriv f = fun t ↦ a₁ + a₂ * t + a₄ * t ^ 3 / 6 := funext fun t ↦
    ((((hasDerivAt_id t).const_mul a₁).add (((hasDerivAt_pow 2 t).const_mul a₂).div_const 2)).add
      (((hasDerivAt_pow 4 t).const_mul a₄).div_const 24)).deriv.trans (by norm_num; ring)
  have hd2 : iteratedDeriv 2 f = fun t ↦ a₂ + a₄ * t ^ 2 / 2 := funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (((hasDerivAt_const t a₁).add ((hasDerivAt_id t).const_mul a₂)).add
      (((hasDerivAt_pow 3 t).const_mul a₄).div_const 6)).deriv.trans (by norm_num; ring)
  have hd3 : iteratedDeriv 3 f = fun t ↦ a₄ * t := funext fun t ↦ by
    rw [iteratedDeriv_succ, hd2]
    exact ((hasDerivAt_const t a₂).add
      (((hasDerivAt_pow 2 t).const_mul a₄).div_const 2)).deriv.trans (by norm_num; ring)
  have hd4 : iteratedDeriv 4 f 0 = a₄ := by rw [iteratedDeriv_succ, hd3]; simp
  refine ⟨(hcd.of_le (by norm_cast)).contDiffAt, ?_, ?_, ?_, hd4⟩ <;> simp [hd1, hd2, hd3]

/-- Smooth-region Taylor expansion of the unnormalized WENO-UD5 weights for `p = 1` and `ε = 0`:
`α_k = d_k + 2 d_k (|f'' f^(4) + (f''')²| / (f')²) h⁴ + O(h⁵)`. -/
theorem wenoUD5Alpha_smooth_p1_taylor {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 6 f x) (hf1 : deriv f x ≠ 0) (k : Fin 3) :
    (fun h : ℝ ↦ wenoUD5Alpha 0 1 (weno5Stencil f x h) k - (weno5LinearWeight k +
      2 * weno5LinearWeight k * (|iteratedDeriv 2 f x * iteratedDeriv 4 f x +
        (iteratedDeriv 3 f x) ^ 2| / (deriv f x) ^ 2) * h ^ 4)) =O[𝓝[≠] 0] (fun h ↦ h ^ 5) := by
  let Z := 2 * |iteratedDeriv 2 f x * iteratedDeriv 4 f x + (iteratedDeriv 3 f x) ^ 2|
  have hζ : (fun h : ℝ ↦ wenoUD5Zeta (weno5Stencil f x h) - Z * h ^ 6) =O[𝓝[≠] 0] (fun h ↦ h ^ 7) :=
    ((wenoUD5Zeta_taylor_isBigO hf).mono nhdsWithin_le_nhds).trans
      (isBigO_pow_of_le (𝓝[≠] 0) nhdsWithin_le_nhds (by omega : 7 ≤ 8))
  have hβ0 : (fun h : ℝ ↦ weno5LocBeta k (weno5Stencil f x h) - (deriv f x) ^ 2 * h ^ 2)
      =O[𝓝 0] (fun h ↦ h ^ 3) := by
    simpa only [zero_mul, add_zero] using
      weno5LocBeta_shift_smooth_isBigO (hf.of_le (by norm_cast)) 0 k
  refine ((div_taylor_isBigO (by omega : 2 ≤ 6) (sq_pos_of_ne_zero hf1) (fun h ↦ sq_nonneg h) hζ
    (hβ0.mono nhdsWithin_le_nhds)).const_mul_left (weno5LinearWeight k)).congr_left fun h ↦ ?_
  rw [wenoUD5Alpha_def, weno5ZAlpha_def, add_zero, pow_one]
  simp only [Z, show (6 : ℕ) - 2 = 4 by rfl]; ring

/-- Counterexample showing that omitting `|·|` around `f'' f^(4) + (f''')²` in the smooth-region
`α_k` (`p = 1`) formula fails on `f(t) = t + t² / 2 - t⁴ / 24` at `x = 0`. -/
theorem erratum_wenoUD5_alpha_smooth_counterexample :
    let f : ℝ → ℝ := fun t ↦ t + t ^ 2 / 2 - t ^ 4 / 24
    ¬ ((fun h : ℝ ↦ wenoUD5Alpha 0 1 (weno5Stencil f 0 h) 0 - (1 / 10 - (1 / 5 : ℝ) * h ^ 4))
        =O[𝓝[≠] 0] (fun h ↦ h ^ 5)) := by
  intro f; obtain ⟨hf, hf1, hf2, hf3, hf4⟩ := poly_quartic_derivs 1 1 (-1)
  rw [show f = fun t ↦ 1 * t + 1 * t ^ 2 / 2 + (-1) * t ^ 4 / 24 by ext t; simp only [f]; ring]
  have htay := wenoUD5Alpha_smooth_p1_taylor hf (by rw [hf1]; norm_num) 0
  simp only [hf1, hf2, hf3, hf4, ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true,
    add_zero, mul_neg, mul_one, abs_neg, abs_one, one_pow, div_one, weno5LinearWeight_zero] at htay
  exact not_isBigO_pow_succ_of_taylor (a := (1 / 5 : ℝ) + 1 / 5) (by omega : 4 < 5)
    (by norm_num) (htay.congr_left fun h ↦ by ring)

/-- Smooth-region Taylor expansion of `∑_k α_k` for `p = 1` and `ε = 0`:
`∑_k α_k = 1 + 2 (|f'' f^(4) + (f''')²| / (f')²) h⁴ + O(h⁵)`. -/
theorem sum_wenoUD5Alpha_smooth_p1_taylor {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 6 f x) (hf1 : deriv f x ≠ 0) :
    (fun h : ℝ ↦ (∑ k : Fin 3, wenoUD5Alpha 0 1 (weno5Stencil f x h) k) -
        (1 + 2 * (|iteratedDeriv 2 f x * iteratedDeriv 4 f x + (iteratedDeriv 3 f x) ^ 2| /
          (deriv f x) ^ 2) * h ^ 4)) =O[𝓝[≠] 0] (fun h ↦ h ^ 5) :=
  (((wenoUD5Alpha_smooth_p1_taylor hf hf1 0).add (wenoUD5Alpha_smooth_p1_taylor hf hf1 1)).add
    (wenoUD5Alpha_smooth_p1_taylor hf hf1 2)).congr_left fun h ↦ by
      simp only [Fin.sum_univ_three, weno5LinearWeight_zero, weno5LinearWeight_one,
        weno5LinearWeight_two]; ring

/-- Smooth-region `O(h^(4p+1))` weight convergence for `ε = 0` and every `p : ℕ` at any shifted
stencil `x + s * h`. -/
theorem wenoUD5Weight_shift_smooth_isBigO {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 6 f x) (hf1 : deriv f x ≠ 0) (p : ℕ) (s : ℝ) (k : Fin 3) :
    (fun h : ℝ ↦ wenoUD5Weight 0 p (weno5Stencil f (x + s * h) h) k - weno5LinearWeight k)
      =O[𝓝[≠] 0] (fun h ↦ h ^ (4 * p + 1)) := by
  let f1sq : ℝ := (deriv f x) ^ 2; have hf1pos : 0 < f1sq := sq_pos_of_ne_zero hf1
  let L : ℝ → ℝ := fun h ↦ f1sq * h ^ 2
  have hζ : (fun h : ℝ ↦ wenoUD5Zeta (weno5Stencil f (x + s * h) h)) =O[𝓝[≠] 0] (fun h ↦ h ^ 6) :=
    (wenoUD5Zeta_shift_isBigO_pow_six (hf.of_le (by norm_cast)) s).mono nhdsWithin_le_nhds
  have hβ_tay : ∀ l : Fin 3, (fun h : ℝ ↦ weno5LocBeta l (weno5Stencil f (x + s * h) h) - L h)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 3) := fun l ↦
    (weno5LocBeta_shift_smooth_isBigO (hf.of_le (by norm_cast)) s l).mono nhdsWithin_le_nhds
  have hβ_low : ∀ l : Fin 3, ∀ᶠ h in 𝓝[≠] 0,
      (f1sq / 2) * h ^ 2 ≤ weno5LocBeta l (weno5Stencil f (x + s * h) h) ∧
        0 < weno5LocBeta l (weno5Stencil f (x + s * h) h) := fun l ↦
    eventually_pos_ge_half_of_taylor hf1pos (fun h ↦ sq_nonneg h) (hβ_tay l)
  let r₀ : ℝ → ℝ := fun h ↦ (wenoUD5Zeta (weno5Stencil f (x + s * h) h) / L h) ^ p
  have hr₀_bd : r₀ =O[𝓝[≠] 0] (fun h ↦ h ^ (4 * p)) :=
    ((isBigO_div_of_lower (by omega : 2 ≤ 6) hf1pos (fun h ↦ sq_nonneg h) hζ
      (Eventually.of_forall fun _ ↦ le_rfl)).pow p).congr_right fun h ↦ by
        rw [← pow_mul, mul_comm 4 p]
  have hr_diff : ∀ l : Fin 3, (fun h ↦ (wenoUD5Zeta (weno5Stencil f (x + s * h) h) /
        weno5LocBeta l (weno5Stencil f (x + s * h) h)) ^ p - r₀ h)
      =O[𝓝[≠] 0] (fun h ↦ h ^ (4 * p + 1)) := fun l ↦ by
    have hq_sub : (fun h ↦ L h / weno5LocBeta l (weno5Stencil f (x + s * h) h) - 1)
        =O[𝓝[≠] 0] (fun h ↦ h ^ 1) := by
      refine (isBigO_div_of_lower (by omega : 2 ≤ 3) (half_pos hf1pos) (fun h ↦ sq_nonneg h)
        (hβ_tay l).neg_left ((hβ_low l).mono fun h hh ↦ hh.1)).congr' ?_ EventuallyEq.rfl
      filter_upwards [hβ_low l] with h hl; field_simp [hl.2.ne']; ring
    have hq_bd : (fun h ↦ ∑ j ∈ Finset.range p,
          (L h / weno5LocBeta l (weno5Stencil f (x + s * h) h)) ^ j)
        =O[𝓝[≠] 0] (fun _ ↦ (1 : ℝ)) := by
      rw [Asymptotics.isBigO_iff]; refine ⟨∑ j ∈ Finset.range p, (2 : ℝ) ^ j, ?_⟩
      filter_upwards [hβ_low l] with h hl
      have hq0 : 0 ≤ L h / weno5LocBeta l (weno5Stencil f (x + s * h) h) :=
        div_nonneg (mul_nonneg hf1pos.le (sq_nonneg h)) hl.2.le
      have hq2 : L h / weno5LocBeta l (weno5Stencil f (x + s * h) h) ≤ 2 := by
        rw [div_le_iff₀ hl.2]; linarith [hl.1]
      simp only [Real.norm_eq_abs, norm_one, mul_one]
      rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ pow_nonneg hq0 j)]
      exact Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hq0 hq2 j
    have hp_sub : (fun h ↦ (L h / weno5LocBeta l (weno5Stencil f (x + s * h) h)) ^ p - 1)
        =O[𝓝[≠] 0] (fun h ↦ h ^ 1) :=
      (hq_sub.mul hq_bd).congr (fun h ↦ by rw [mul_comm, geom_sum_mul]) (fun h ↦ by ring)
    refine ((hr₀_bd.mul hp_sub).congr' ?_ EventuallyEq.rfl).congr_right
      fun h ↦ (pow_add h (4 * p) 1).symm
    filter_upwards [hβ_low l, self_mem_nhdsWithin] with h hl hne
    have hL_ne : L h ≠ 0 := mul_ne_zero hf1pos.ne' (pow_ne_zero 2 hne)
    simp only [r₀, mul_sub, mul_one, ← mul_pow]; congr 1; field_simp [hL_ne, hl.2.ne']
  simpa only [wenoUD5Weight_def] using weno5ZWeight_sub_linear_of_div_diff_isBigO
    (fun _ ↦ wenoUD5Zeta_nonneg _) (fun l ↦ (hβ_low l).mono fun _ hh ↦ hh.2) hr_diff k

/-- Smooth-region `O(h⁵)` weight convergence (`p = 1`, `ε = 0`) at `x`. -/
theorem wenoUD5Weight_smooth_p1_isBigO {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 6 f x) (hf1 : deriv f x ≠ 0) (k : Fin 3) :
    (fun h : ℝ ↦ wenoUD5Weight 0 1 (weno5Stencil f x h) k - weno5LinearWeight k)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 5) := by
  simpa only [zero_mul, add_zero, mul_one] using wenoUD5Weight_shift_smooth_isBigO hf hf1 1 0 k
/-- General smooth-region `O(h^(4p+1))` weight convergence (`ε = 0`) at `x` for all `p : ℕ`. -/
theorem wenoUD5Weight_smooth_isBigO {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 6 f x) (hf1 : deriv f x ≠ 0) (p : ℕ) (k : Fin 3) :
    (fun h : ℝ ↦ wenoUD5Weight 0 p (weno5Stencil f x h) k - weno5LinearWeight k)
      =O[𝓝[≠] 0] (fun h ↦ h ^ (4 * p + 1)) := by
  simpa only [zero_mul, add_zero] using wenoUD5Weight_shift_smooth_isBigO hf hf1 p 0 k

private lemma wenoUD5_fifth_order_of_cube {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x) (p : ℕ)
    (hβ : ∀ s : ℝ, ∀ l : Fin 3, ∀ᶠ h in 𝓝[≠] 0, 0 < weno5LocBeta l (weno5Stencil f (x + s * h) h))
    (hW : ∀ s : ℝ, ∀ k : Fin 3, (fun h : ℝ ↦ wenoUD5Weight 0 p (weno5Stencil f (x + s * h) h) k -
      weno5LinearWeight k) =O[𝓝[≠] 0] (fun h ↦ h ^ 3)) :
    (fun h : ℝ ↦ (wenoUD5Recon 0 p (weno5Stencil f x h) -
        wenoUD5Recon 0 p (weno5Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 5) := by
  have hsum : ∀ s : ℝ, ∀ᶠ h in 𝓝[≠] 0,
      ∑ k : Fin 3, wenoUD5Weight 0 p (weno5Stencil f (x + s * h) h) k = 1 := fun s ↦ by
    filter_upwards [hβ s 0, hβ s 1, hβ s 2] with h hb0 hb1 hb2
    exact sum_wenoUD5Weight_zero_eq_one fun l ↦ by fin_cases l <;> assumption
  simpa only [wenoUD5Recon_def] using weno5_sufficient_cond_cube hf
    (by simpa only [zero_mul, add_zero] using hsum 0)
    (by simpa only [neg_one_mul, ← sub_eq_add_neg] using hsum (-1))
    (fun k ↦ by simpa only [zero_mul, add_zero] using hW 0 k)
    (fun k ↦ by simpa only [neg_one_mul, ← sub_eq_add_neg] using hW (-1) k)

/-- Fifth-order accuracy of the WENO-UD5 conservative flux difference in smooth regions
(`f'(x) ≠ 0`) for every `1 ≤ p` and `ε = 0`. -/
theorem wenoUD5_smooth_fifth_order {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 6 f x) (hf1 : deriv f x ≠ 0) {p : ℕ} (hp : 1 ≤ p) :
    (fun h : ℝ ↦ (wenoUD5Recon 0 p (weno5Stencil f x h) -
        wenoUD5Recon 0 p (weno5Stencil f (x - h) h)) / h - deriv f x) =O[𝓝[≠] 0] (fun h ↦ h ^ 5) :=
  wenoUD5_fifth_order_of_cube hf p
    (fun s l ↦ (eventually_pos_ge_half_of_taylor (sq_pos_of_ne_zero hf1) (fun h ↦ sq_nonneg h)
      ((weno5LocBeta_shift_smooth_isBigO (hf.of_le (by norm_cast)) s l).mono
        nhdsWithin_le_nhds)).mono fun _ hh ↦ hh.2)
    (fun s k ↦ (wenoUD5Weight_shift_smooth_isBigO hf hf1 p s k).trans
      (isBigO_pow_of_le (𝓝[≠] 0) nhdsWithin_le_nhds (by omega : 3 ≤ 4 * p + 1)))

end SmoothRegion

/-! ### 4. First-Order Critical-Point Analysis (f'(x) = 0, f''(x) ≠ 0) -/

section CriticalPoint

private lemma diff2_sq_crit1_isBigO {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 3 f x) (c : ℝ) :
    (fun h : ℝ ↦ (f (x + (c - 1) * h) - 2 * f (x + c * h) + f (x + (c + 1) * h)) ^ 2 -
        (iteratedDeriv 2 f x) ^ 2 * h ^ 4) =O[𝓝 0] (fun h ↦ h ^ 5) := by
  have hlin : (fun h ↦ f (x + (c - 1) * h) - 2 * f (x + c * h) + f (x + (c + 1) * h) -
      iteratedDeriv 2 f x * h ^ 2) =O[𝓝 0] (fun h ↦ h ^ 3) :=
    (diff2_taylor_isBigO hf c).congr_left fun h ↦ by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, Nat.cast_mul, Nat.cast_one]; ring
  have hp : (fun h : ℝ ↦ iteratedDeriv 2 f x * h ^ 2) =O[𝓝 0] (fun h ↦ h ^ 2) :=
    (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 0)).const_mul_left (iteratedDeriv 2 f x)
  exact (sq_sub_sq_isBigO le_rfl (by omega) hlin hp).congr_left fun h ↦ by ring
private lemma weno5LocBeta_crit1_isBigO {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hf1 : deriv f x = 0) (k : Fin 3) :
    (fun h : ℝ ↦ weno5LocBeta k (weno5Stencil f x h) -
        (match k with | 0 => (9 / 4 : ℝ) | 1 => 5 / 4 | 2 => 9 / 4) *
          (iteratedDeriv 2 f x) ^ 2 * h ^ 4) =O[𝓝 0] (fun h ↦ h ^ 5) := by
  let c : ℝ := (k : ℝ) - 1
  have h1sq : ∀ d : ℝ, (fun h : ℝ ↦ (f (x + (d + 1) * h) - f (x + d * h)) ^ 2 -
      ((2 * d + 1) / 2) ^ 2 * (iteratedDeriv 2 f x) ^ 2 * h ^ 4) =O[𝓝 0] (fun h ↦ h ^ 5) :=
    fun d ↦ by
      have h1 : (fun h ↦ f (x + (d + 1) * h) - f (x + d * h) -
          ((2 * d + 1) / 2) * iteratedDeriv 2 f x * h ^ 2) =O[𝓝 0] (fun h ↦ h ^ 3) :=
        (diff1_taylor_isBigO hf d).congr_left fun h ↦ by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            Nat.factorial, Nat.cast_mul, Nat.cast_one, iteratedDeriv_one, hf1]; ring
      have hp : (fun h : ℝ ↦ ((2 * d + 1) / 2) * iteratedDeriv 2 f x * h ^ 2)
          =O[𝓝 0] (fun h ↦ h ^ 2) :=
        (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝 0)).const_mul_left _
      exact (sq_sub_sq_isBigO le_rfl (by omega) h1 hp).congr_left fun h ↦ by ring
  refine ((((h1sq (c - 1)).congr_left fun h ↦ by rw [show c - 1 + 1 = c by ring]).add
    (h1sq c)).const_mul_left (1 / 2 : ℝ) |>.add (diff2_sq_crit1_isBigO hf c)).congr_left fun h ↦ ?_
  have hloc : weno5LocBeta k (weno5Stencil f x h) = (1 / 2) *
      ((f (x + c * h) - f (x + (c - 1) * h)) ^ 2 + (f (x + (c + 1) * h) - f (x + c * h)) ^ 2) +
      (f (x + (c - 1) * h) - 2 * f (x + c * h) + f (x + (c + 1) * h)) ^ 2 := by
    simpa only [zero_mul, add_zero, zero_add] using weno5LocBeta_eq_diffs f x 0 h k
  rw [hloc]; fin_cases k <;> simp only [c, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;> ring
private lemma weno5LocBeta_shift_lower_of_deriv_two_ne_zero {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hf2 : iteratedDeriv 2 f x ≠ 0) (s : ℝ) (l : Fin 3) :
    ∀ᶠ h in 𝓝[≠] 0,
      ((iteratedDeriv 2 f x) ^ 2 / 2) * h ^ 4 ≤ weno5LocBeta l (weno5Stencil f (x + s * h) h) ∧
        0 < weno5LocBeta l (weno5Stencil f (x + s * h) h) := by
  let c : ℝ := s + (l : ℝ) - 1
  have hpow4 : ∀ h : ℝ, 0 ≤ h ^ 4 := fun h ↦ by
    rw [show h ^ 4 = (h ^ 2) ^ 2 by ring]; exact sq_nonneg _
  filter_upwards [eventually_pos_ge_half_of_taylor (sq_pos_of_ne_zero hf2) hpow4
    ((diff2_sq_crit1_isBigO hf c).mono nhdsWithin_le_nhds)] with h ⟨hle, hpos⟩
  have hge : (f (x + (c - 1) * h) - 2 * f (x + c * h) + f (x + (c + 1) * h)) ^ 2 ≤
      weno5LocBeta l (weno5Stencil f (x + s * h) h) := by
    rw [weno5LocBeta_eq_diffs f x s h l]
    have hsq : 0 ≤ (1 / 2 : ℝ) * ((f (x + c * h) - f (x + (c - 1) * h)) ^ 2 +
        (f (x + (c + 1) * h) - f (x + c * h)) ^ 2) := by positivity
    linarith
  exact ⟨hle.trans hge, lt_of_lt_of_le hpos hge⟩
private lemma crit1_Q_mul_sq {f : ℝ → ℝ} {x : ℝ} (hf2 : iteratedDeriv 2 f x ≠ 0) :
    iteratedDeriv 2 f x * iteratedDeriv 4 f x + (iteratedDeriv 3 f x) ^ 2 =
      (iteratedDeriv 4 f x / iteratedDeriv 2 f x +
        (iteratedDeriv 3 f x / iteratedDeriv 2 f x) ^ 2) * (iteratedDeriv 2 f x) ^ 2 := by
  field_simp [hf2]
private lemma weno5LocBeta_crit1_pos {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 3 f x) (hf2 : iteratedDeriv 2 f x ≠ 0) (l : Fin 3) :
    ∀ᶠ h in 𝓝[≠] 0, 0 < weno5LocBeta l (weno5Stencil f x h) := by
  simpa only [zero_mul, add_zero] using
    (weno5LocBeta_shift_lower_of_deriv_two_ne_zero hf hf2 0 l).mono fun _ hh ↦ hh.2
private noncomputable def crit1Factor (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  |iteratedDeriv 4 f x / iteratedDeriv 2 f x + (iteratedDeriv 3 f x / iteratedDeriv 2 f x) ^ 2|
private lemma ratio_crit1_isBigO {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 6 f x) (hf1 : deriv f x = 0) (hf2 : iteratedDeriv 2 f x ≠ 0) (k : Fin 3) :
    (fun h : ℝ ↦ wenoUD5Zeta (weno5Stencil f x h) / weno5LocBeta k (weno5Stencil f x h) -
        (2 / (match k with | 0 => (9 / 4 : ℝ) | 1 => 5 / 4 | 2 => 9 / 4)) *
          crit1Factor f x * h ^ 2) =O[𝓝[≠] 0] (fun h ↦ h ^ 3) := by
  set Q := crit1Factor f x; set bk : ℝ := match k with | 0 => 9 / 4 | 1 => 5 / 4 | 2 => 9 / 4
  have hbk_pos : 0 < bk := by fin_cases k <;> norm_num [bk]
  have hQ_eq : |iteratedDeriv 2 f x * iteratedDeriv 4 f x + (iteratedDeriv 3 f x) ^ 2| =
      Q * (iteratedDeriv 2 f x) ^ 2 := by rw [crit1_Q_mul_sq hf2, abs_mul, abs_sq]; rfl
  have hζ : (fun h : ℝ ↦ wenoUD5Zeta (weno5Stencil f x h) -
        (2 * Q * (iteratedDeriv 2 f x) ^ 2) * h ^ 6) =O[𝓝[≠] 0] (fun h ↦ h ^ 7) :=
    (((wenoUD5Zeta_taylor_isBigO hf).mono nhdsWithin_le_nhds).trans
      (isBigO_pow_of_le (𝓝[≠] 0) nhdsWithin_le_nhds (by omega : 7 ≤ 8))).congr_left
      fun h ↦ by rw [hQ_eq]; ring
  have hβ : (fun h : ℝ ↦ weno5LocBeta k (weno5Stencil f x h) -
        (bk * (iteratedDeriv 2 f x) ^ 2) * h ^ 4) =O[𝓝[≠] 0] (fun h ↦ h ^ 5) :=
    ((weno5LocBeta_crit1_isBigO (hf.of_le (by norm_cast)) hf1 k).mono
      nhdsWithin_le_nhds).congr_left fun h ↦ by simp only [bk]
  have hrat := div_taylor_isBigO (by omega : 4 ≤ 6) (mul_pos hbk_pos (sq_pos_of_ne_zero hf2))
    (fun h ↦ by rw [show h ^ 4 = (h ^ 2) ^ 2 by ring]; exact sq_nonneg _) hζ hβ
  have hcoef : (2 * Q * (iteratedDeriv 2 f x) ^ 2) / (bk * (iteratedDeriv 2 f x) ^ 2) =
      (2 / bk) * Q := by field_simp [hf2, hbk_pos.ne']
  refine hrat.congr_left fun h ↦ ?_; simp only [show (6 : ℕ) - 4 = 2 by rfl, hcoef]

/-- Exact `O(h²)` leading expansion of `wenoUD5Weight` for `p = 1` and `ε = 0` at a first-order
critical point `f'(x) = 0`, `f''(x) ≠ 0`, with corrected rational coefficients
`(-16/375, 64/375, -16/125)` times `|f^(4)/f'' + (f'''/f'')²|`. -/
theorem wenoUD5Weight_crit1_p1_taylor {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 6 f x) (hf1 : deriv f x = 0) (hf2 : iteratedDeriv 2 f x ≠ 0) (k : Fin 3) :
    (fun h : ℝ ↦ wenoUD5Weight 0 1 (weno5Stencil f x h) k - (weno5LinearWeight k +
      (match k with | 0 => -(16 / 375 : ℝ) | 1 => 64 / 375 | 2 => -(16 / 125)) *
        |iteratedDeriv 4 f x / iteratedDeriv 2 f x +
          (iteratedDeriv 3 f x / iteratedDeriv 2 f x) ^ 2| * h ^ 2))
      =O[𝓝[≠] 0] (fun h ↦ h ^ 3) := by
  let Q := crit1Factor f x
  let c : Fin 3 → ℝ := fun l ↦
    (2 / (match l with | 0 => (9 / 4 : ℝ) | 1 => 5 / 4 | 2 => 9 / 4)) * Q
  have hcoeff : weno5LinearWeight k * (c k - ∑ l : Fin 3, weno5LinearWeight l * c l) =
      (match k with | 0 => -(16 / 375 : ℝ) | 1 => 64 / 375 | 2 => -(16 / 125)) * Q := by
    simp only [Fin.sum_univ_three, c]; fin_cases k <;> simp only [weno5LinearWeight_def] <;>
      norm_num <;> ring
  have hw := weno5ZWeight_taylor_isBigO (p := 1) (by omega : 2 ≤ 3) (by omega : 3 ≤ 2 * 2)
    (fun h ↦ wenoUD5Zeta_nonneg _) (fun l ↦ weno5LocBeta_crit1_pos (hf.of_le (by norm_cast)) hf2 l)
    (fun l ↦ by simpa only [c, Q, pow_one] using ratio_crit1_isBigO hf hf1 hf2 l) k
  rw [hcoeff] at hw; simp only [wenoUD5Weight_def]; exact hw

/-- Exact `O(h⁴)` leading expansion of `wenoUD5Weight` for `p = 2` and `ε = 0` at a first-order
critical point `f'(x) = 0`, `f''(x) ≠ 0`, with corrected rational coefficients
`(-1792/16875, 7168/16875, -1792/5625)` times `(f^(4)/f'' + (f'''/f'')²)²`. -/
theorem wenoUD5Weight_crit1_p2_taylor {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 6 f x) (hf1 : deriv f x = 0) (hf2 : iteratedDeriv 2 f x ≠ 0) (k : Fin 3) :
    (fun h : ℝ ↦ wenoUD5Weight 0 2 (weno5Stencil f x h) k - (weno5LinearWeight k +
      (match k with | 0 => -(1792 / 16875 : ℝ) | 1 => 7168 / 16875 | 2 => -(1792 / 5625)) *
        (iteratedDeriv 4 f x / iteratedDeriv 2 f x +
          (iteratedDeriv 3 f x / iteratedDeriv 2 f x) ^ 2) ^ 2 * h ^ 4))
      =O[𝓝[≠] 0] (fun h ↦ h ^ 5) := by
  let Q := crit1Factor f x
  let c₁ : Fin 3 → ℝ := fun l ↦
    (2 / (match l with | 0 => (9 / 4 : ℝ) | 1 => 5 / 4 | 2 => 9 / 4)) * Q
  let c : Fin 3 → ℝ := fun l ↦ (c₁ l) ^ 2
  have hr_tay : ∀ l : Fin 3, (fun h : ℝ ↦ (wenoUD5Zeta (weno5Stencil f x h) /
      weno5LocBeta l (weno5Stencil f x h)) ^ 2 - c l * h ^ 4) =O[𝓝[≠] 0] (fun h ↦ h ^ 5) :=
    fun l ↦ (sq_sub_sq_isBigO nhdsWithin_le_nhds (by omega : 2 ≤ 3)
      (ratio_crit1_isBigO hf hf1 hf2 l)
      ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 2) (𝓝[≠] 0)).const_mul_left (c₁ l))).congr_left
      fun h ↦ by simp only [c, c₁, Q]; ring
  have hQsq : Q ^ 2 = (iteratedDeriv 4 f x / iteratedDeriv 2 f x +
      (iteratedDeriv 3 f x / iteratedDeriv 2 f x) ^ 2) ^ 2 := sq_abs _
  have hcoeff : weno5LinearWeight k * (c k - ∑ l : Fin 3, weno5LinearWeight l * c l) =
      (match k with | 0 => -(1792 / 16875 : ℝ) | 1 => 7168 / 16875 | 2 => -(1792 / 5625)) *
        (iteratedDeriv 4 f x / iteratedDeriv 2 f x +
          (iteratedDeriv 3 f x / iteratedDeriv 2 f x) ^ 2) ^ 2 := by
    simp only [Fin.sum_univ_three, c, c₁]; rw [← hQsq]
    fin_cases k <;> simp only [weno5LinearWeight_def] <;> norm_num <;> ring
  have hw := weno5ZWeight_taylor_isBigO (p := 2) (by omega : 4 ≤ 5) (by omega : 5 ≤ 2 * 4)
    (fun h ↦ wenoUD5Zeta_nonneg _) (fun l ↦ weno5LocBeta_crit1_pos (hf.of_le (by norm_cast)) hf2 l)
    hr_tay k
  rw [hcoeff] at hw; simp only [wenoUD5Weight_def]; exact hw

/-- Non-convergence at order `O(h³)` for `p = 1` at a non-degenerate first-order critical point
(`f'(x) = 0`, `f''(x) ≠ 0`, `f'' f^(4) + (f''')² ≠ 0`). -/
theorem wenoUD5Weight_crit1_p1_not_isBigO_cube {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 6 f x) (hf1 : deriv f x = 0) (hf2 : iteratedDeriv 2 f x ≠ 0)
    (hQ : iteratedDeriv 2 f x * iteratedDeriv 4 f x + (iteratedDeriv 3 f x) ^ 2 ≠ 0) (k : Fin 3) :
    ¬ ((fun h : ℝ ↦ wenoUD5Weight 0 1 (weno5Stencil f x h) k - weno5LinearWeight k)
        =O[𝓝[≠] 0] (fun h ↦ h ^ 3)) := by
  let Q := crit1Factor f x
  have hQ_pos : 0 < Q := abs_pos.mpr fun h0 ↦ hQ <| by rw [crit1_Q_mul_sq hf2, h0, zero_mul]
  have htay := wenoUD5Weight_crit1_p1_taylor hf hf1 hf2 k
  fin_cases k
  · exact not_isBigO_pow_succ_of_taylor (a := -(16 / 375 : ℝ) * Q) (by omega : 2 < 3)
      (mul_ne_zero (by norm_num) hQ_pos.ne')
      (htay.congr_left fun h ↦ by simp only [Q, crit1Factor]; ring)
  · exact not_isBigO_pow_succ_of_taylor (a := (64 / 375 : ℝ) * Q) (by omega : 2 < 3)
      (mul_ne_zero (by norm_num) hQ_pos.ne')
      (htay.congr_left fun h ↦ by simp only [Q, crit1Factor]; ring)
  · exact not_isBigO_pow_succ_of_taylor (a := -(16 / 125 : ℝ) * Q) (by omega : 2 < 3)
      (mul_ne_zero (by norm_num) hQ_pos.ne')
      (htay.congr_left fun h ↦ by simp only [Q, crit1Factor]; ring)

/-- Counterexample showing that `ω₀` in the manuscript's `p = 1` critical-point expansion
does not have `h²` coefficient `+752 / 1125` (`-16 / 375 ≠ 752 / 1125` on `t² / 2 + t⁴ / 24`). -/
theorem erratum_wenoUD5_crit1_p1_counterexample :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2 + t ^ 4 / 24
    ¬ ((fun h : ℝ ↦ wenoUD5Weight 0 1 (weno5Stencil f 0 h) 0 - (1 / 10 + (752 / 1125) * h ^ 2))
        =O[𝓝[≠] 0] (fun h ↦ h ^ 3)) := by
  intro f; obtain ⟨hf, hf1, hf2, hf3, hf4⟩ := poly_quartic_derivs 0 1 1
  rw [show f = fun t ↦ 0 * t + 1 * t ^ 2 / 2 + 1 * t ^ 4 / 24 by ext t; simp only [f]; ring]
  have htay := wenoUD5Weight_crit1_p1_taylor hf hf1 (by rw [hf2]; norm_num) 0
  simp only [hf2, hf3, hf4, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, div_one, abs_one, mul_one, weno5LinearWeight_zero] at htay
  exact not_isBigO_pow_succ_of_taylor (a := -(16 / 375 : ℝ) - 752 / 1125) (by omega : 2 < 3)
    (by norm_num) (htay.congr_left fun h ↦ by ring)
/-- Counterexample showing that `ω₀` in the manuscript's `p = 2` critical-point expansion
does not have `h⁴` coefficient `-681 / 686` (`-1792 / 16875 ≠ -681 / 686` on `t² / 2 + t⁴ / 24`). -/
theorem erratum_wenoUD5_crit1_p2_counterexample :
    let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2 + t ^ 4 / 24
    ¬ ((fun h : ℝ ↦ wenoUD5Weight 0 2 (weno5Stencil f 0 h) 0 - (1 / 10 - (681 / 686) * h ^ 4))
        =O[𝓝[≠] 0] (fun h ↦ h ^ 5)) := by
  intro f; obtain ⟨hf, hf1, hf2, hf3, hf4⟩ := poly_quartic_derivs 0 1 1
  rw [show f = fun t ↦ 0 * t + 1 * t ^ 2 / 2 + 1 * t ^ 4 / 24 by ext t; simp only [f]; ring]
  have htay := wenoUD5Weight_crit1_p2_taylor hf hf1 (by rw [hf2]; norm_num) 0
  simp only [hf2, hf3, hf4, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, div_one, one_pow, mul_one, weno5LinearWeight_zero] at htay
  exact not_isBigO_pow_succ_of_taylor (a := -(1792 / 16875 : ℝ) + 681 / 686) (by omega : 4 < 5)
    (by norm_num) (htay.congr_left fun h ↦ by ring)

/-- At a first-order critical point (`f'(x) = 0`, `f''(x) ≠ 0`), WENO-UD5 with `p = 2` and
`ε = 0` satisfies the `O(h³)` sufficient condition at `x`. -/
theorem wenoUD5Weight_crit1_p2_isBigO_cube {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 6 f x) (hf1 : deriv f x = 0) (hf2 : iteratedDeriv 2 f x ≠ 0) (k : Fin 3) :
    (fun h : ℝ ↦ wenoUD5Weight 0 2 (weno5Stencil f x h) k - weno5LinearWeight k)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 3) :=
  (isBigO_of_sub_isBigO nhdsWithin_le_nhds (by omega : 4 ≤ 5)
    ((wenoUD5Weight_crit1_p2_taylor hf hf1 hf2 k).congr_left fun h ↦
      sub_add_eq_sub_sub _ _ _)).trans (isBigO_pow_of_le (𝓝[≠] 0) nhdsWithin_le_nhds (by omega))
/-- At any shifted stencil `x + s * h` around `f''(x) ≠ 0`, WENO-UD5 (`p = 2`, `ε = 0`) is
`O(h³)`. -/
theorem wenoUD5Weight_shift_crit_p2_isBigO_cube {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 4 f x) (hf2 : iteratedDeriv 2 f x ≠ 0) (s : ℝ) (k : Fin 3) :
    (fun h : ℝ ↦ wenoUD5Weight 0 2 (weno5Stencil f (x + s * h) h) k - weno5LinearWeight k)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 3) := by
  have hf2sq : 0 < (iteratedDeriv 2 f x) ^ 2 / 2 := half_pos (sq_pos_of_ne_zero hf2)
  have hpow4 : ∀ h : ℝ, 0 ≤ h ^ 4 := fun h ↦ by
    rw [show h ^ 4 = (h ^ 2) ^ 2 by ring]; exact sq_nonneg _
  have hβ := fun l ↦ weno5LocBeta_shift_lower_of_deriv_two_ne_zero (hf.of_le (by norm_cast))
    hf2 s l
  have hr : ∀ l : Fin 3, (fun h : ℝ ↦ (wenoUD5Zeta (weno5Stencil f (x + s * h) h) /
        weno5LocBeta l (weno5Stencil f (x + s * h) h)) ^ 2 - 0) =O[𝓝[≠] 0] (fun h ↦ h ^ 4) :=
    fun l ↦ by
      have hdiv := isBigO_div_of_lower (by omega : 4 ≤ 6) hf2sq hpow4
        ((wenoUD5Zeta_shift_isBigO_pow_six hf s).mono nhdsWithin_le_nhds)
        ((hβ l).mono fun _ hh ↦ hh.1)
      rw [show (6 : ℕ) - 4 = 2 by rfl] at hdiv
      exact (hdiv.pow 2).congr (fun h ↦ by ring) (fun h ↦ by rw [← pow_mul])
  have h4 : (fun h : ℝ ↦ wenoUD5Weight 0 2 (weno5Stencil f (x + s * h) h) k - weno5LinearWeight k)
      =O[𝓝[≠] 0] (fun h ↦ h ^ 4) := by
    simpa only [wenoUD5Weight_def] using weno5ZWeight_sub_linear_of_div_diff_isBigO
      (fun _ ↦ wenoUD5Zeta_nonneg _) (fun l ↦ (hβ l).mono fun _ hh ↦ hh.2) hr k
  exact h4.trans (isBigO_pow_of_le (𝓝[≠] 0) nhdsWithin_le_nhds (by omega))
/-- Fifth-order accuracy of the WENO-UD5 conservative flux difference (`p = 2`, `ε = 0`) at any
point where `f''(x) ≠ 0`. -/
theorem wenoUD5_p2_fifth_order_of_deriv_two_ne_zero {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 6 f x) (hf2 : iteratedDeriv 2 f x ≠ 0) :
    (fun h : ℝ ↦ (wenoUD5Recon 0 2 (weno5Stencil f x h) -
        wenoUD5Recon 0 2 (weno5Stencil f (x - h) h)) / h - deriv f x) =O[𝓝[≠] 0] (fun h ↦ h ^ 5) :=
  wenoUD5_fifth_order_of_cube hf 2
    (fun s l ↦ (weno5LocBeta_shift_lower_of_deriv_two_ne_zero (hf.of_le (by norm_cast))
      hf2 s l).mono fun _ hh ↦ hh.2)
    (fun s k ↦ wenoUD5Weight_shift_crit_p2_isBigO_cube (hf.of_le (by norm_cast)) hf2 s k)
/-- Fifth-order accuracy of the WENO-UD5 conservative flux difference (`p = 2`, `ε = 0`) at any
first-order critical point (`f'(x) = 0`, `f''(x) ≠ 0`). -/
theorem wenoUD5_crit1_p2_fifth_order {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 6 f x) (hf1 : deriv f x = 0) (hf2 : iteratedDeriv 2 f x ≠ 0) :
    (fun h : ℝ ↦ (wenoUD5Recon 0 2 (weno5Stencil f x h) -
        wenoUD5Recon 0 2 (weno5Stencil f (x - h) h)) / h) =O[𝓝[≠] 0] (fun h ↦ h ^ 5) := by
  simpa only [hf1, sub_zero] using wenoUD5_p2_fifth_order_of_deriv_two_ne_zero hf hf2

end CriticalPoint

/-! ### 5. Computational Cost Comparison (WENO-LOC vs. WENO-UD5) -/

section ComputationalCost

/-- Elementary floating-point operation count `(addSub, mul, div)` written `{a±, b×, c÷}`. -/
@[ext] structure OpCost where
  /-- Number of additions and subtractions (`±`). -/
  addSub : ℕ
  /-- Number of multiplications (`×`). -/
  mul : ℕ
  /-- Number of divisions (`÷`). -/
  div : ℕ
/-- Additivity of operation counts under componentwise addition and `ℕ`-scaling. -/
instance instAddCommMonoidOpCost : AddCommMonoid OpCost where
  zero := ⟨0, 0, 0⟩
  add x y := ⟨x.addSub + y.addSub, x.mul + y.mul, x.div + y.div⟩
  nsmul n x := ⟨n * x.addSub, n * x.mul, n * x.div⟩
  add_assoc _ _ _ := by ext <;> exact Nat.add_assoc _ _ _
  zero_add _ := by ext <;> exact Nat.zero_add _
  add_zero _ := by ext <;> exact Nat.add_zero _
  add_comm _ _ := by ext <;> exact Nat.add_comm _ _
  nsmul_zero _ := by ext <;> exact Nat.zero_mul _
  nsmul_succ _ _ := by ext <;> exact Nat.succ_mul _ _
private lemma opCost_zero_addSub : (0 : OpCost).addSub = 0 := rfl
private lemma opCost_zero_mul : (0 : OpCost).mul = 0 := rfl
private lemma opCost_zero_div : (0 : OpCost).div = 0 := rfl
private lemma opCost_add_addSub (x y : OpCost) : (x + y).addSub = x.addSub + y.addSub := rfl
private lemma opCost_add_mul (x y : OpCost) : (x + y).mul = x.mul + y.mul := rfl
private lemma opCost_add_div (x y : OpCost) : (x + y).div = x.div + y.div := rfl
private lemma opCost_nsmul_addSub (n : ℕ) (x : OpCost) : (n • x).addSub = n * x.addSub := rfl
private lemma opCost_nsmul_mul (n : ℕ) (x : OpCost) : (n • x).mul = n * x.mul := rfl
private lemma opCost_nsmul_div (n : ℕ) (x : OpCost) : (n • x).div = n * x.div := rfl

/-- Arithmetic expression tree tracking `{a±, b×, c÷}` operation counts and subexpression costs. -/
inductive WenoExpr where
  | const (val : ℝ) | subexpr (cost : OpCost) (val : ℝ)
  | add (lhs rhs : WenoExpr) | mul (lhs rhs : WenoExpr) | div (lhs rhs : WenoExpr)
  | pow (base : WenoExpr) (p : ℕ) (costPow : OpCost)
/-- Real value denoted by a `WenoExpr`. -/
noncomputable def WenoExpr.eval : WenoExpr → ℝ
  | .const val | .subexpr _ val => val
  | .add l r => l.eval + r.eval | .mul l r => l.eval * r.eval | .div l r => l.eval / r.eval
  | .pow b p _ => b.eval ^ p
/-- Exact operation count `{a±, b×, c÷}` incurred by evaluating a `WenoExpr`. -/
def WenoExpr.opCost : WenoExpr → OpCost
  | .const _ => 0 | .subexpr c _ => c
  | .add l r => l.opCost + r.opCost + ⟨1, 0, 0⟩ | .mul l r => l.opCost + r.opCost + ⟨0, 1, 0⟩
  | .div l r => l.opCost + r.opCost + ⟨0, 0, 1⟩ | .pow b _ c => b.opCost + c

/-- Expression tree for one unnormalized WENO-LOC weight `α_k = d_k / (ε + β_k)^p`. -/
noncomputable def wenoLOCAlphaExpr (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3)
    (cBeta cPow : OpCost) : WenoExpr :=
  .div (.const (weno5LinearWeight k))
    (.pow (.add (.const ε) (.subexpr cBeta (weno5LocBeta k v))) p cPow)
/-- Expression tree for one unnormalized WENO-UD5 weight `α_k = d_k (1 + (ζ / (β_k + ε))^p)`. -/
noncomputable def wenoUD5AlphaExpr (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3)
    (cBeta cPow cZeta : OpCost) : WenoExpr :=
  .mul (.const (weno5LinearWeight k)) (.add (.const 1) (.pow (.div (.subexpr cZeta (wenoUD5Zeta v))
    (.add (.subexpr cBeta (weno5LocBeta k v)) (.const ε))) p cPow))
/-- Evaluation of `wenoLOCAlphaExpr` equals `weno5PowerAlpha`. -/
theorem wenoLOCAlphaExpr_eval (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) (cBeta cPow : OpCost) :
    (wenoLOCAlphaExpr ε p v k cBeta cPow).eval =
      weno5PowerAlpha ε p (fun j ↦ weno5LocBeta j v) k := by
  simp only [wenoLOCAlphaExpr, WenoExpr.eval, weno5PowerAlpha_def]
/-- Evaluation of `wenoUD5AlphaExpr` equals `wenoUD5Alpha`. -/
theorem wenoUD5AlphaExpr_eval (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3)
    (cBeta cPow cZeta : OpCost) :
    (wenoUD5AlphaExpr ε p v k cBeta cPow cZeta).eval = wenoUD5Alpha ε p v k := by
  simp only [wenoUD5AlphaExpr, WenoExpr.eval, wenoUD5Alpha_def, weno5ZAlpha_def]
/-- Substencil cost of WENO-LOC `α_k`: `{1±, 0×, 1÷} + C(β_k) + C(p)`. -/
theorem wenoLOCAlphaExpr_opCost (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) (cBeta cPow : OpCost) :
    (wenoLOCAlphaExpr ε p v k cBeta cPow).opCost = ⟨1, 0, 1⟩ + cBeta + cPow := by
  simp only [wenoLOCAlphaExpr, WenoExpr.opCost]; ext <;>
    simp only [opCost_zero_addSub, opCost_zero_mul, opCost_zero_div, opCost_add_addSub,
      opCost_add_mul, opCost_add_div] <;> omega
/-- Substencil cost of WENO-UD5 `α_k`: `{2±, 1×, 1÷} + C(β_k) + C(p) + C(ζ)`. -/
theorem wenoUD5AlphaExpr_opCost (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3)
    (cBeta cPow cZeta : OpCost) :
    (wenoUD5AlphaExpr ε p v k cBeta cPow cZeta).opCost = ⟨2, 1, 1⟩ + cBeta + cPow + cZeta := by
  simp only [wenoUD5AlphaExpr, WenoExpr.opCost]; ext <;>
    simp only [opCost_zero_addSub, opCost_zero_mul, opCost_zero_div, opCost_add_addSub,
      opCost_add_mul, opCost_add_div] <;> omega
/-- Counterexample showing that the substencil `α_k` cost includes `1×` from `d_k`. -/
theorem erratum_wenoUD5_substencil_cost (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3)
    (cBeta cPow cZeta : OpCost) :
    (wenoUD5AlphaExpr ε p v k cBeta cPow cZeta).opCost ≠ ⟨2, 0, 1⟩ + cBeta + cPow + cZeta := by
  rw [wenoUD5AlphaExpr_opCost]
  intro h; have hm := congrArg OpCost.mul h; simp only [opCost_add_mul] at hm; omega

/-- Normalization stage cost `{2±, 0×, 3÷}` for computing `ω_k = α_k / (α₀ + α₁ + α₂)`. -/
def wenoNormStageCost : OpCost := ⟨2, 0, 3⟩
/-- Expression tree for normalized weight `ω_k = α_k / (α₀ + α₁ + α₂)`. -/
noncomputable def wenoNormExpr (α : Fin 3 → ℝ) (k : Fin 3) : WenoExpr :=
  .div (.subexpr 0 (α k)) (.add (.add (.subexpr 0 (α 0)) (.subexpr 0 (α 1))) (.subexpr 0 (α 2)))
/-- Evaluating `wenoNormExpr (wenoUD5Alpha ε p v) k` recovers `wenoUD5Weight ε p v k`. -/
theorem wenoNormExpr_eval_wenoUD5 (ε : ℝ) (p : ℕ) (v : Fin 5 → ℝ) (k : Fin 3) :
    (wenoNormExpr (wenoUD5Alpha ε p v) k).eval = wenoUD5Weight ε p v k := by
  rw [wenoUD5Weight_eq_div, Fin.sum_univ_three]; simp only [wenoNormExpr, WenoExpr.eval, add_assoc]
/-- Evaluating `wenoNormExpr (weno5PowerAlpha ε p β) k` recovers `weno5PowerWeight ε p β k`. -/
theorem wenoNormExpr_eval_wenoLOC (ε : ℝ) (p : ℕ) (β : Fin 3 → ℝ) (k : Fin 3) :
    (wenoNormExpr (weno5PowerAlpha ε p β) k).eval = weno5PowerWeight ε p β k := by
  rw [weno5PowerWeight_def, Fin.sum_univ_three]; simp only [wenoNormExpr, WenoExpr.eval, add_assoc]
/-- Shared normalization addition count `2±` plus `3` divisions (`{2±, 0×, 3÷}`). -/
theorem wenoNormStageCost_eq : (⟨2, 0, 0⟩ : OpCost) + 3 • ⟨0, 0, 1⟩ = wenoNormStageCost := by
  ext <;> decide

/-- Full 3-substencil cost of WENO-LOC `α`: `{3±, 0×, 3÷} + 3 C(β_k) + 3 C(p)`. -/
def wenoLOCStencilCost (cBeta cPow : OpCost) : OpCost := ⟨3, 0, 3⟩ + 3 • cBeta + 3 • cPow
/-- Full 3-substencil cost of WENO-UD5 `α`: `{6±, 3×, 3÷} + 3 C(β_k) + 3 C(p) + C(ζ)`. -/
def wenoUD5StencilCost (cBeta cPow cZeta : OpCost) : OpCost :=
  ⟨6, 3, 3⟩ + 3 • cBeta + 3 • cPow + cZeta
/-- Total cost of WENO-LOC normalized weights `ω`. -/
def wenoLOCTotalCost (cBeta cPow : OpCost) : OpCost :=
  wenoLOCStencilCost cBeta cPow + wenoNormStageCost
/-- Total cost of WENO-UD5 normalized weights `ω`. -/
def wenoUD5TotalCost (cBeta cPow cZeta : OpCost) : OpCost :=
  wenoUD5StencilCost cBeta cPow cZeta + wenoNormStageCost
/-- Exact decomposition of `wenoUD5StencilCost` into 3 substencils sharing one `ζ`. -/
theorem wenoUD5StencilCost_eq (cBeta cPow cZeta : OpCost) :
    wenoUD5StencilCost cBeta cPow cZeta = 3 • (⟨2, 1, 1⟩ + cBeta + cPow) + cZeta := by
  ext <;> simp only [wenoUD5StencilCost, opCost_add_addSub, opCost_add_mul, opCost_add_div,
    opCost_nsmul_addSub, opCost_nsmul_mul, opCost_nsmul_div] <;> omega
/-- Exact decomposition of `wenoLOCStencilCost` into 3 substencils. -/
theorem wenoLOCStencilCost_eq (cBeta cPow : OpCost) :
    wenoLOCStencilCost cBeta cPow = 3 • (⟨1, 0, 1⟩ + cBeta + cPow) := by
  ext <;> simp only [wenoLOCStencilCost, opCost_add_addSub, opCost_add_mul, opCost_add_div,
    opCost_nsmul_addSub, opCost_nsmul_mul, opCost_nsmul_div] <;> omega
/-- Exact cost comparison between WENO-UD5 and WENO-LOC normalized weights:
`C(ω^{UD5}) = C(ω^{LOC}) + {3±, 3×, 0÷} + C(ζ)`. -/
theorem wenoUD5TotalCost_eq_wenoLOCTotalCost_add (cBeta cPow cZeta : OpCost) :
    wenoUD5TotalCost cBeta cPow cZeta = wenoLOCTotalCost cBeta cPow + ⟨3, 3, 0⟩ + cZeta := by
  ext <;> simp only [wenoUD5TotalCost, wenoLOCTotalCost, wenoUD5StencilCost, wenoLOCStencilCost,
    wenoNormStageCost, opCost_add_addSub, opCost_add_mul, opCost_add_div, opCost_nsmul_addSub,
    opCost_nsmul_mul, opCost_nsmul_div] <;> omega

end ComputationalCost

end Papers.arxiv_1909_13023

end
