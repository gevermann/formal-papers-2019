module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samala Rathan and Biswarup Biswas, "Arc length based WENO scheme for Hamilton-Jacobi Equations",
arXiv:1909.13263, https://arxiv.org/abs/1909.13263 (published DOI 10.1007/s42967-020-00091-5).
Original paper copyright (c) 2019 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1909_13263.Scheme
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Asymptotic Accuracy and Fifth-Order Convergence of the WENO-$\mathcal{L}$ Scheme

This module proves the asymptotic truncation-error and convergence theorems for the fifth-order
arc-length WENO (WENO-$\mathcal{L}$) finite-difference scheme for one- and two-dimensional
Hamilton–Jacobi equations introduced by Rathan and Biswas (`arXiv:1909.13263`), proved under
standard Lean axioms:

1. **Centered grid sampling and mirror-reflection symmetry** (`sampleAt`, `sampleAt2D`):
   Sampling a univariate function $f : \mathbb{R} \to \mathbb{R}$ around $x_0$ on the uniform grid
   $j \mapsto f(x_0 + j\,\Delta x)$ intertwines `mirrorProfile` with the spatial reflection
   $y \mapsto -f(2 x_0 - y)$, whose derivative at $x_0$ equals $f'(x_0)$ and which preserves
   $C^n$ regularity. This transfers every left-biased asymptotic accuracy theorem directly to its
   right-biased counterpart.
2. **Third-order substencil and fifth-order linear stencil accuracy**
   (`hjWeno5SubPolyLeft_eval_sub_deriv_isBigO`, `hjWeno5SubPolyRight_eval_sub_deriv_isBigO`,
   `hjWeno5PolyLeft_eval_sub_deriv_isBigO`, `hjWeno5PolyRight_eval_sub_deriv_isBigO`):
   For $f \in C^4(\mathbb{R})$, each quadratic substencil reconstruction $p_{k,1}^{\pm}(x_0)$
   approximates $f'(x_0)$ to $O(\Delta x^3)$ as $\Delta x \to 0^+$. For $f \in C^6(\mathbb{R})$,
   the full quartic reconstructions $p_1^{\pm}(x_0)$ approximate $f'(x_0)$ to $O(\Delta x^5)$.
3. **Arc-length smoothness indicator asymptotics and second-order nonlinear weight convergence**
   (`wenoLArcLength_sub_ref_isBigO`, `wenoLBeta_sub_ref_isBigO`,
   `wenoLWeightLeft_sub_linear_isBigO`, `wenoLWeightLeft_taylor_orders`,
   `wenoLWeightRight_sub_linear_isBigO`):
   Comparing each quadratic substencil polynomial with the derivative of the degree-$3$ Taylor
   polynomial $P_3$ of $t \mapsto f(x_0 + t)$ at $0$ yields a substencil-independent reference
   arc length $L_*(\Delta x) = \mathcal{L}_{[-\Delta x, 0]}(P_3') \ge \Delta x$ with
   $\mathcal{L}_{[-\Delta x, 0]}(p_{k,1}^-) - L_*(\Delta x) = O(\Delta x^3)$ and
   $\beta_k^{\mathcal{L}} - L_*(\Delta x)^2 = O(\Delta x^4)$. Consequently, for every
   $f \in C^4(\mathbb{R})$, every $x_0 \in \mathbb{R}$ (including critical points where
   $f'(x_0) = 0$ or $f''(x_0) = 0$), and every $\varepsilon \ge 0$ (covering both $\varepsilon = 0$
   and $\varepsilon = 10^{-6}$), the nonlinear weights satisfy
   $\omega_k^- = d_k + O(\Delta x^2)$ and $\omega_k^+ = d_k^+ + O(\Delta x^2)$.
4. **Fifth-order spatial consistency in 1D and 2D and concrete smooth-solution witnesses**
   (`wenoLDerivLeft_sub_deriv_isBigO`, `wenoLDerivRight_sub_deriv_isBigO`,
   `wenoLSemiDiscrete1D_sub_neg_H_isBigO`, `wenoLSemiDiscrete2D_sub_neg_H_isBigO`,
   `wenoL_example1_fifth_order`):
   For $f \in C^6(\mathbb{R})$ and $\varepsilon \ge 0$, both one-sided WENO-$\mathcal{L}$
   derivative reconstructions achieve $O(\Delta x^5)$ accuracy, the 1D and 2D Lax–Friedrichs
   semi-discrete operators approximate $-H(\nabla f)$ to $O(\Delta x^5)$ under Lipschitz
   Hamiltonians, and these bounds are instantiated explicitly on the smooth cosine profile
   $f(x) = -\cos(\pi x)$ with $H = \mathrm{id}$, $\alpha = 1$, and $\varepsilon = 10^{-6}$.

## Main declarations

* `Papers.arxiv_1909_13263.sampleAt`, `sampleAt_def`, `sampleAt_apply`,
  `mirrorProfile_sampleAt`, `sampleAt2D`, `sampleAt2D_def`, `sampleAt2D_apply`.
* `Papers.arxiv_1909_13263.hjWeno5SubPolyLeft_eval_sub_deriv_isBigO`,
  `hjWeno5SubPolyRight_eval_sub_deriv_isBigO`, `hjWeno5PolyLeft_eval_sub_deriv_isBigO`,
  `hjWeno5PolyRight_eval_sub_deriv_isBigO`.
* `Papers.arxiv_1909_13263.wenoLArcLength_sub_ref_isBigO`,
  `wenoLBeta_sub_ref_isBigO`, `wenoLWeightLeft_sub_linear_isBigO`,
  `wenoLWeightLeft_taylor_orders`, `wenoLWeightRight_sub_linear_isBigO`.
* `Papers.arxiv_1909_13263.wenoLDerivLeft_sub_deriv_isBigO`,
  `wenoLDerivRight_sub_deriv_isBigO`, `wenoLSemiDiscrete1D_sub_neg_H_isBigO`,
  `wenoLSemiDiscrete2D_sub_neg_H_isBigO`, `wenoL_example1_fifth_order`.

## Source correspondence

* `document.tex` (`arXiv:1909.13263`), Section 2, Steps 1–5 (lines 95–220):
  * Step 1, Eqs. (6)–(9) (lines 95–116): `hjWeno5PolyLeft_eval_sub_deriv_isBigO`,
    `hjWeno5PolyRight_eval_sub_deriv_isBigO`.
  * Step 2, Eqs. (10)–(12) (lines 117–141): `hjWeno5SubPolyLeft_eval_sub_deriv_isBigO`,
    `hjWeno5SubPolyRight_eval_sub_deriv_isBigO`.
  * Step 4, Eq. (20) (lines 198–206): `wenoLArcLength_sub_ref_isBigO`,
    `wenoLBeta_sub_ref_isBigO`, `wenoLWeightLeft_sub_linear_isBigO`,
    `wenoLWeightLeft_taylor_orders`, `wenoLWeightRight_sub_linear_isBigO`.
  * Step 5, Eq. (21) & 2D note (lines 207–220): `wenoLDerivLeft_sub_deriv_isBigO`,
    `wenoLDerivRight_sub_deriv_isBigO`, `wenoLSemiDiscrete1D_sub_neg_H_isBigO`,
    `wenoLSemiDiscrete2D_sub_neg_H_isBigO`.
* `document.tex` (`arXiv:1909.13263`), Section 3, Example 3.1, Eq. (22) (lines 223–227):
  `wenoL_example1_fifth_order`.

## Formalization notes

Statement discrepancies in Section 2 of `document.tex` (Step 1, Eqs. (7) and (9), and Step 2) are
documented in `Papers.arxiv_1909_13263.Errata` and `README.md` (`## Formalization Notes`); all
asymptotic results here are proved for the canonical cell-average WENO-$\mathcal{L}$
reconstructions.
-/

@[expose] public section

open Filter NumericalAnalysis Topology
open scoped Polynomial

namespace Papers.arxiv_1909_13263

/-! ### 1. Centered Grid Sampling and Mirror Symmetry -/
section GridSampling

/-- Centered 1D uniform grid sampling of `f : ℝ → ℝ` around `x₀` with spacing `dx`:
`j ↦ f (x₀ + j * dx)`. -/
def sampleAt (f : ℝ → ℝ) (x₀ dx : ℝ) (j : ℤ) : ℝ :=
  f (x₀ + uniformGridPoint dx j)

/-- Definitional unfolding of `Papers.arxiv_1909_13263.sampleAt`. -/
theorem sampleAt_def (f : ℝ → ℝ) (x₀ dx : ℝ) (j : ℤ) :
    sampleAt f x₀ dx j = f (x₀ + uniformGridPoint dx j) := rfl

@[simp, grind =]
theorem sampleAt_apply (f : ℝ → ℝ) (x₀ dx : ℝ) (j : ℤ) :
    sampleAt f x₀ dx j = f (x₀ + uniformGridPoint dx j) := rfl

/-- Mirror reflection around node `0` intertwines `sampleAt f x₀ dx` with sampling the
point-reflected function `y ↦ -f (2 * x₀ - y)` at `x₀`. -/
theorem mirrorProfile_sampleAt (f : ℝ → ℝ) (x₀ dx : ℝ) :
    mirrorProfile (sampleAt f x₀ dx) 0 = sampleAt (fun y ↦ -f (2 * x₀ - y)) x₀ dx := by
  ext j
  simp only [mirrorProfile_apply, sampleAt_apply, uniformGridPoint_def, mul_zero, zero_sub,
    Int.cast_neg]
  congr 2
  ring

/-- Centered 2D uniform grid sampling of `f : ℝ × ℝ → ℝ` around `(x₀, y₀)` with spacings
`(dx, dy)`: `(i, j) ↦ f (x₀ + i * dx, y₀ + j * dy)`. -/
def sampleAt2D (f : ℝ × ℝ → ℝ) (x₀ y₀ dx dy : ℝ) (ij : ℤ × ℤ) : ℝ :=
  f (x₀ + uniformGridPoint dx ij.1, y₀ + uniformGridPoint dy ij.2)

/-- Definitional unfolding of `Papers.arxiv_1909_13263.sampleAt2D`. -/
theorem sampleAt2D_def (f : ℝ × ℝ → ℝ) (x₀ y₀ dx dy : ℝ) (ij : ℤ × ℤ) :
    sampleAt2D f x₀ y₀ dx dy ij =
      f (x₀ + uniformGridPoint dx ij.1, y₀ + uniformGridPoint dy ij.2) := rfl

@[simp, grind =]
theorem sampleAt2D_apply (f : ℝ × ℝ → ℝ) (x₀ y₀ dx dy : ℝ) (ij : ℤ × ℤ) :
    sampleAt2D f x₀ y₀ dx dy ij =
      f (x₀ + uniformGridPoint dx ij.1, y₀ + uniformGridPoint dy ij.2) := rfl

private lemma contDiff_reflect {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f) (x₀ : ℝ) :
    ContDiff ℝ n (fun y ↦ -f (2 * x₀ - y)) :=
  (hf.comp (contDiff_const.sub contDiff_id)).neg

private lemma deriv_reflect {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hf : ContDiff ℝ n f) (x₀ : ℝ) :
    deriv (fun y ↦ -f (2 * x₀ - y)) x₀ = deriv f x₀ := by
  have hf_diff : DifferentiableAt ℝ f x₀ :=
    (hf.of_le (by exact_mod_cast hn : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞))).differentiable
      (by norm_num) x₀
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 * x₀ - y) (-1) x₀ :=
    (hasDerivAt_id x₀).const_sub (2 * x₀)
  have h2 : HasDerivAt f (deriv f x₀) (2 * x₀ - x₀) := by
    rw [show 2 * x₀ - x₀ = x₀ by ring]
    exact hf_diff.hasDerivAt
  have h3 : HasDerivAt (fun y : ℝ ↦ -f (2 * x₀ - y)) (-(deriv f x₀ * (-1))) x₀ :=
    (h2.comp x₀ h1).neg
  rw [h3.deriv]
  ring

end GridSampling

/-! ### 2. Taylor Polynomial Decomposition and Remainder Estimates -/
section TaylorEstimates

/-- Shifted degree-`n` Taylor polynomial of `t ↦ f (x₀ + t)` centered at `0`. -/
private noncomputable def taylorPolyAt (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ m ∈ Finset.range (n + 1),
    Polynomial.C ((m.factorial : ℝ)⁻¹ * iteratedDeriv m f x₀) * Polynomial.X ^ m

private lemma taylorPolyAt_natDegree_le (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    (taylorPolyAt f x₀ n).natDegree ≤ n :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hm ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))

private lemma taylorPolyAt_eval (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) (t : ℝ) :
    (taylorPolyAt f x₀ n).eval t = taylorWithinEval f n Set.univ x₀ (x₀ + t) := by
  rw [taylorPolyAt, ← Polynomial.coe_evalRingHom, map_sum, taylor_within_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, iteratedDerivWithin_univ, add_sub_cancel_left,
    smul_eq_mul]
  ring

private lemma taylorPolyAt_derivative_eval_zero (f : ℝ → ℝ) (x₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (taylorPolyAt f x₀ n).derivative.eval 0 = deriv f x₀ := by
  rw [taylorPolyAt, Polynomial.derivative_sum, ← Polynomial.coe_evalRingHom, map_sum]
  have h1 : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single 1]
  · simp [iteratedDeriv_one]
  · intro m _ hm1
    rcases m with _ | m
    · simp
    · have hm0 : m ≠ 0 := by omega
      simp [zero_pow hm0]
  · intro hnot; exact absurd h1 hnot

private lemma taylor_rem_bound_of_contDiff {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1) f) (x₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ →
      |f (x₀ + t) - (taylorPolyAt f x₀ n).eval t| ≤ C * |t| ^ (n + 1) := by
  have hlittle := taylor_isLittleO_univ (x₀ := x₀) (n := n + 1) hf
  have hbig : (fun x ↦ f x - taylorWithinEval f (n + 1) Set.univ x₀ x) =O[𝓝 x₀]
      (fun x ↦ (x - x₀) ^ (n + 1)) := hlittle.isBigO
  obtain ⟨c, hc⟩ := hbig.bound
  rw [Metric.eventually_nhds_iff] at hc
  obtain ⟨δ, hδ_pos, hδ⟩ := hc
  let A : ℝ := |((n + 1).factorial : ℝ)⁻¹ * iteratedDeriv (n + 1) f x₀|
  refine ⟨max c 0 + A, by positivity, δ / 2, by linarith, fun t ht ↦ ?_⟩
  have hdist : dist (x₀ + t) x₀ < δ := by
    rw [Real.dist_eq, add_sub_cancel_left]
    linarith
  have h1 := hδ hdist
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_pow] at h1
  have hstep : taylorWithinEval f (n + 1) Set.univ x₀ (x₀ + t) =
      (taylorPolyAt f x₀ n).eval t +
        (((n + 1).factorial : ℝ)⁻¹ * iteratedDeriv (n + 1) f x₀) * t ^ (n + 1) := by
    rw [taylorWithinEval_succ, taylorPolyAt_eval, iteratedDerivWithin_univ, add_sub_cancel_left,
      smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hsplit : f (x₀ + t) - (taylorPolyAt f x₀ n).eval t =
      (f (x₀ + t) - taylorWithinEval f (n + 1) Set.univ x₀ (x₀ + t)) +
        (((n + 1).factorial : ℝ)⁻¹ * iteratedDeriv (n + 1) f x₀) * t ^ (n + 1) := by
    linarith [hstep]
  have h2 : |(((n + 1).factorial : ℝ)⁻¹ * iteratedDeriv (n + 1) f x₀) * t ^ (n + 1)| =
      A * |t| ^ (n + 1) := by
    rw [abs_mul, abs_pow]
  have hc_le : c * |t| ^ (n + 1) ≤ max c 0 * |t| ^ (n + 1) :=
    mul_le_mul_of_nonneg_right (le_max_left c 0) (by positivity)
  rw [hsplit]
  calc |f (x₀ + t) - taylorWithinEval f (n + 1) Set.univ x₀ (x₀ + t) +
          ((n + 1).factorial : ℝ)⁻¹ * iteratedDeriv (n + 1) f x₀ * t ^ (n + 1)|
      ≤ |f (x₀ + t) - taylorWithinEval f (n + 1) Set.univ x₀ (x₀ + t)| +
          |((n + 1).factorial : ℝ)⁻¹ * iteratedDeriv (n + 1) f x₀ * t ^ (n + 1)| :=
        abs_add_le _ _
    _ ≤ c * |t| ^ (n + 1) + A * |t| ^ (n + 1) := add_le_add h1 (le_of_eq h2)
    _ ≤ max c 0 * |t| ^ (n + 1) + A * |t| ^ (n + 1) := add_le_add hc_le le_rfl
    _ = (max c 0 + A) * |t| ^ (n + 1) := by ring

private lemma fwdDiff_sub (dx : ℝ) (φ ψ : ℤ → ℝ) (j : ℤ) :
    fwdDiff dx (fun m ↦ φ m - ψ m) j = fwdDiff dx φ j - fwdDiff dx ψ j := by
  simp only [fwdDiff_def]
  ring

private lemma abs_fwdDiff_le_of_rem_bound {r : ℤ → ℝ} {dx C : ℝ} {p : ℕ}
    (hdx : 0 < dx) {M : ℝ} {j : ℤ}
    (hj0 : |r j| ≤ C * (M * dx) ^ (p + 1)) (hj1 : |r (j + 1)| ≤ C * (M * dx) ^ (p + 1)) :
    |fwdDiff dx r j| ≤ (2 * C * M ^ (p + 1)) * dx ^ p := by
  rw [fwdDiff_def, abs_div, abs_of_pos hdx]
  have hnum : |r (j + 1) - r j| ≤ 2 * C * (M * dx) ^ (p + 1) := by
    calc |r (j + 1) - r j| ≤ |r (j + 1)| + |r j| := abs_sub _ _
      _ ≤ C * (M * dx) ^ (p + 1) + C * (M * dx) ^ (p + 1) := add_le_add hj1 hj0
      _ = 2 * C * (M * dx) ^ (p + 1) := by ring
  rw [div_le_iff₀ hdx]
  calc |r (j + 1) - r j| ≤ 2 * C * (M * dx) ^ (p + 1) := hnum
    _ = (2 * C * M ^ (p + 1)) * dx ^ p * dx := by rw [mul_pow, pow_succ]; ring

private lemma abs_sample_rem_le {f : ℝ → ℝ} {x₀ dx C δ : ℝ} {n : ℕ}
    (hdx : 0 < dx) (hC : 0 ≤ C) (hdxδ : 3 * dx ≤ δ)
    (hrem : ∀ t : ℝ, |t| ≤ δ → |f (x₀ + t) - (taylorPolyAt f x₀ n).eval t| ≤ C * |t| ^ (n + 1))
    {j : ℤ} (hj : -3 ≤ j ∧ j ≤ 3) :
    |sampleAt f x₀ dx j - (taylorPolyAt f x₀ n).eval (uniformGridPoint dx j)| ≤
      C * (3 * dx) ^ (n + 1) := by
  have hj_abs : |(j : ℝ)| ≤ 3 := by
    rw [abs_le]
    exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
  have ht_abs : |uniformGridPoint dx j| ≤ 3 * dx := by
    rw [uniformGridPoint_def, abs_mul, abs_of_pos hdx]
    exact mul_le_mul_of_nonneg_right hj_abs hdx.le
  rw [sampleAt_apply]
  exact (hrem _ (ht_abs.trans hdxδ)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht_abs _) hC)

private lemma eventually_Ioo_nhdsGT {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ dx : ℝ in 𝓝[>] (0 : ℝ), 0 < dx ∧ 3 * dx ≤ δ := by
  have hmem : Set.Ioo (0 : ℝ) (δ / 3) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by linarith)
  exact Filter.mem_of_superset hmem fun dx ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩

private lemma abs_linComb3_le {a b c x y z M : ℝ}
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hz : |z| ≤ M) :
    |a * x + b * y + c * z| ≤ (|a| + |b| + |c|) * M := by
  have h1 : |a * x| ≤ |a| * M := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg a)
  have h2 : |b * y| ≤ |b| * M := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg b)
  have h3 : |c * z| ≤ |c| * M := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz (abs_nonneg c)
  calc |a * x + b * y + c * z| ≤ |a * x + b * y| + |c * z| := abs_add_le _ _
    _ ≤ |a * x| + |b * y| + |c * z| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (|a| + |b| + |c|) * M := by linarith

private lemma abs_linComb4_le {a b c d x y z w M : ℝ}
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hz : |z| ≤ M) (hw : |w| ≤ M) :
    |a * x + b * y + c * z + d * w| ≤ (|a| + |b| + |c| + |d|) * M := by
  have h3 := abs_linComb3_le (a := a) (b := b) (c := c) hx hy hz
  have h4 : |d * w| ≤ |d| * M := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw (abs_nonneg d)
  calc |a * x + b * y + c * z + d * w| ≤ |a * x + b * y + c * z| + |d * w| := abs_add_le _ _
    _ ≤ (|a| + |b| + |c| + |d|) * M := by linarith

end TaylorEstimates

/-! ### 3. Third-Order Substencil and Fifth-Order Linear Stencil Accuracy (Steps 1–2) -/
section LinearAndSubstencilAccuracy

/-- Third-order accuracy of each left-biased quadratic substencil derivative reconstruction
$p_{k,1}^-(x_0)$: for every $f \in C^4(\mathbb{R})$, $x_0 \in \mathbb{R}$, and $k \in \{0,1,2\}$,
$p_{k,1}^-(x_0) - f'(x_0) = O(\Delta x^3)$ as $\Delta x \to 0^+$. -/
theorem hjWeno5SubPolyLeft_eval_sub_deriv_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (x₀ : ℝ) (k : Fin 3) :
    (fun dx ↦ (hjWeno5SubPolyLeft k dx (sampleAt f x₀ dx) 0).eval (uniformGridPoint dx 0) -
        deriv f x₀) =O[𝓝[>] (0 : ℝ)] (fun dx ↦ dx ^ 3) := by
  obtain ⟨C, hC, δ, hδ, hrem⟩ := taylor_rem_bound_of_contDiff (n := 3) hf x₀
  let P : ℝ[X] := taylorPolyAt f x₀ 3
  have hP_deg : P.natDegree ≤ 3 := taylorPolyAt_natDegree_le f x₀ 3
  refine Asymptotics.IsBigO.of_bound (4 * (2 * C * (3 : ℝ) ^ 4)) ?_
  filter_upwards [eventually_Ioo_nhdsGT hδ] with dx ⟨hdx, hdxδ⟩
  let φ : ℤ → ℝ := sampleAt f x₀ dx
  let ψ : ℤ → ℝ := fun j ↦ P.eval (uniformGridPoint dx j)
  let r : ℤ → ℝ := fun j ↦ φ j - ψ j
  have hP_exact : (hjWeno5SubPolyLeft k dx ψ 0).eval (uniformGridPoint dx 0) = deriv f x₀ := by
    rw [hjWeno5SubPolyLeft_eval_poly_exact hdx.ne' k hP_deg 0, uniformGridPoint_zero]
    exact taylorPolyAt_derivative_eval_zero f x₀ (by omega)
  have hdr : ∀ j : ℤ, -3 ≤ j → j ≤ 2 → |fwdDiff dx r j| ≤ (2 * C * (3 : ℝ) ^ 4) * dx ^ 3 :=
    fun j hj1 hj2 ↦ abs_fwdDiff_le_of_rem_bound (p := 3) hdx
      (abs_sample_rem_le hdx hC hdxδ hrem ⟨hj1, by omega⟩)
      (abs_sample_rem_le hdx hC hdxδ hrem ⟨by omega, by omega⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hdx 3), ← hP_exact]
  fin_cases k
  · change |(hjWeno5SubPolyLeft 0 dx φ 0).eval (uniformGridPoint dx 0) -
        (hjWeno5SubPolyLeft 0 dx ψ 0).eval (uniformGridPoint dx 0)| ≤ _
    rw [show (hjWeno5SubPolyLeft 0 dx φ 0).eval (uniformGridPoint dx 0) -
        (hjWeno5SubPolyLeft 0 dx ψ 0).eval (uniformGridPoint dx 0) =
        (1 / 3) * fwdDiff dx r (-3) + (-(7 / 6)) * fwdDiff dx r (-2) +
          (11 / 6) * fwdDiff dx r (-1) by
      simp only [hjWeno5SubPolyLeft_eval_zero, zero_sub, r, fwdDiff_sub]; ring]
    exact (abs_linComb3_le (hdr (-3) (by omega) (by omega)) (hdr (-2) (by omega) (by omega))
      (hdr (-1) (by omega) (by omega))).trans (by norm_num; nlinarith [pow_nonneg hdx.le 3])
  · change |(hjWeno5SubPolyLeft 1 dx φ 0).eval (uniformGridPoint dx 0) -
        (hjWeno5SubPolyLeft 1 dx ψ 0).eval (uniformGridPoint dx 0)| ≤ _
    rw [show (hjWeno5SubPolyLeft 1 dx φ 0).eval (uniformGridPoint dx 0) -
        (hjWeno5SubPolyLeft 1 dx ψ 0).eval (uniformGridPoint dx 0) =
        (-(1 / 6)) * fwdDiff dx r (-2) + (5 / 6) * fwdDiff dx r (-1) +
          (1 / 3) * fwdDiff dx r 0 by
      simp only [hjWeno5SubPolyLeft_eval_one, zero_sub, r, fwdDiff_sub]; ring]
    exact (abs_linComb3_le (hdr (-2) (by omega) (by omega)) (hdr (-1) (by omega) (by omega))
      (hdr 0 (by omega) (by omega))).trans (by norm_num; nlinarith [pow_nonneg hdx.le 3])
  · change |(hjWeno5SubPolyLeft 2 dx φ 0).eval (uniformGridPoint dx 0) -
        (hjWeno5SubPolyLeft 2 dx ψ 0).eval (uniformGridPoint dx 0)| ≤ _
    rw [show (hjWeno5SubPolyLeft 2 dx φ 0).eval (uniformGridPoint dx 0) -
        (hjWeno5SubPolyLeft 2 dx ψ 0).eval (uniformGridPoint dx 0) =
        (1 / 3) * fwdDiff dx r (-1) + (5 / 6) * fwdDiff dx r 0 +
          (-(1 / 6)) * fwdDiff dx r 1 by
      simp only [hjWeno5SubPolyLeft_eval_two, zero_sub, zero_add, r, fwdDiff_sub]; ring]
    exact (abs_linComb3_le (hdr (-1) (by omega) (by omega)) (hdr 0 (by omega) (by omega))
      (hdr 1 (by omega) (by omega))).trans (by norm_num; nlinarith [pow_nonneg hdx.le 3])

/-- Third-order accuracy of each right-biased quadratic substencil derivative reconstruction
$p_{k,1}^+(x_0)$: for every $f \in C^4(\mathbb{R})$, $x_0 \in \mathbb{R}$, and $k \in \{0,1,2\}$,
$p_{k,1}^+(x_0) - f'(x_0) = O(\Delta x^3)$ as $\Delta x \to 0^+$. -/
theorem hjWeno5SubPolyRight_eval_sub_deriv_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (x₀ : ℝ) (k : Fin 3) :
    (fun dx ↦ (hjWeno5SubPolyRight k dx (sampleAt f x₀ dx) 0).eval (uniformGridPoint dx 0) -
        deriv f x₀) =O[𝓝[>] (0 : ℝ)] (fun dx ↦ dx ^ 3) := by
  have h := hjWeno5SubPolyLeft_eval_sub_deriv_isBigO (contDiff_reflect hf x₀) x₀ k.rev
  rw [deriv_reflect (n := 4) (by omega) hf x₀] at h
  refine h.congr' (Eventually.of_forall fun dx ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [hjWeno5SubPolyRight_eval_mirror, ← mirrorProfile_def, mirrorProfile_sampleAt]

/-- Fifth-order accuracy of the optimal left-biased quartic derivative reconstruction
$p_1^-(x_0)$: for every $f \in C^6(\mathbb{R})$ and $x_0 \in \mathbb{R}$,
$p_1^-(x_0) - f'(x_0) = O(\Delta x^5)$ as $\Delta x \to 0^+$. -/
theorem hjWeno5PolyLeft_eval_sub_deriv_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) (x₀ : ℝ) :
    (fun dx ↦ (hjWeno5PolyLeft dx (sampleAt f x₀ dx) 0).eval (uniformGridPoint dx 0) -
        deriv f x₀) =O[𝓝[>] (0 : ℝ)] (fun dx ↦ dx ^ 5) := by
  obtain ⟨C, hC, δ, hδ, hrem⟩ := taylor_rem_bound_of_contDiff (n := 5) hf x₀
  let P : ℝ[X] := taylorPolyAt f x₀ 5
  have hP_deg : P.natDegree ≤ 5 := taylorPolyAt_natDegree_le f x₀ 5
  refine Asymptotics.IsBigO.of_bound (2 * (2 * C * (3 : ℝ) ^ 6)) ?_
  filter_upwards [eventually_Ioo_nhdsGT hδ] with dx ⟨hdx, hdxδ⟩
  let φ : ℤ → ℝ := sampleAt f x₀ dx
  let ψ : ℤ → ℝ := fun j ↦ P.eval (uniformGridPoint dx j)
  let r : ℤ → ℝ := fun j ↦ φ j - ψ j
  have hP_exact : (hjWeno5PolyLeft dx ψ 0).eval (uniformGridPoint dx 0) = deriv f x₀ := by
    rw [hjWeno5PolyLeft_eval_poly_exact hdx.ne' hP_deg 0, uniformGridPoint_zero]
    exact taylorPolyAt_derivative_eval_zero f x₀ (by omega)
  have hdr : ∀ j : ℤ, -3 ≤ j → j ≤ 2 → |fwdDiff dx r j| ≤ (2 * C * (3 : ℝ) ^ 6) * dx ^ 5 :=
    fun j hj1 hj2 ↦ abs_fwdDiff_le_of_rem_bound (p := 5) hdx
      (abs_sample_rem_le hdx hC hdxδ hrem ⟨hj1, by omega⟩)
      (abs_sample_rem_le hdx hC hdxδ hrem ⟨by omega, by omega⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hdx 5), ← hP_exact,
    show (hjWeno5PolyLeft dx φ 0).eval (uniformGridPoint dx 0) -
        (hjWeno5PolyLeft dx ψ 0).eval (uniformGridPoint dx 0) =
        ((1 / 30) * fwdDiff dx r (-3) + (-(13 / 60)) * fwdDiff dx r (-2) +
          (47 / 60) * fwdDiff dx r (-1) + (9 / 20) * fwdDiff dx r 0) +
          (-(1 / 20)) * fwdDiff dx r 1 by
      simp only [hjWeno5PolyLeft_eval, zero_sub, zero_add, r, fwdDiff_sub]; ring]
  have h14 := abs_linComb4_le (a := 1 / 30) (b := -(13 / 60)) (c := 47 / 60) (d := 9 / 20)
    (hdr (-3) (by omega) (by omega)) (hdr (-2) (by omega) (by omega))
    (hdr (-1) (by omega) (by omega)) (hdr 0 (by omega) (by omega))
  have h5 : |(-(1 / 20)) * fwdDiff dx r 1| ≤ (1 / 20) * ((2 * C * (3 : ℝ) ^ 6) * dx ^ 5) := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / 20)]
    exact mul_le_mul_of_nonneg_left (hdr 1 (by omega) (by omega)) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add h14 h5).trans ?_)
  norm_num; nlinarith [pow_nonneg hdx.le 5]

/-- Fifth-order accuracy of the optimal right-biased quartic derivative reconstruction
$p_1^+(x_0)$: for every $f \in C^6(\mathbb{R})$ and $x_0 \in \mathbb{R}$,
$p_1^+(x_0) - f'(x_0) = O(\Delta x^5)$ as $\Delta x \to 0^+$. -/
theorem hjWeno5PolyRight_eval_sub_deriv_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) (x₀ : ℝ) :
    (fun dx ↦ (hjWeno5PolyRight dx (sampleAt f x₀ dx) 0).eval (uniformGridPoint dx 0) -
        deriv f x₀) =O[𝓝[>] (0 : ℝ)] (fun dx ↦ dx ^ 5) := by
  have h := hjWeno5PolyLeft_eval_sub_deriv_isBigO (contDiff_reflect hf x₀) x₀
  rw [deriv_reflect (n := 6) (by omega) hf x₀] at h
  refine h.congr' (Eventually.of_forall fun dx ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [hjWeno5PolyRight_eval_mirror, ← mirrorProfile_def, mirrorProfile_sampleAt]

end LinearAndSubstencilAccuracy

/-! ### 4. Arc-Length Smoothness Indicator Asymptotics and Nonlinear Weights (Step 4) -/
section SmoothnessIndicatorAsymptotics

private lemma hjWeno5SubPolyLeft_deriv_sub_eq_rem {dx : ℝ} (hdx : dx ≠ 0) (k : Fin 3)
    (φ ψ : ℤ → ℝ) (x : ℝ) :
    (hjWeno5SubPolyLeft k dx φ 0).derivative.eval x -
        (hjWeno5SubPolyLeft k dx ψ 0).derivative.eval x =
      (hjWeno5SubPolyLeft k dx (fun j ↦ φ j - ψ j) 0).derivative.eval x := by
  have hx : x = uniformGridPoint dx 0 + (x / dx) * dx := by
    rw [uniformGridPoint_zero, zero_add, div_mul_cancel₀ x hdx]
  nth_rw 1 [hx]; nth_rw 2 [hx]; nth_rw 3 [hx]
  fin_cases k
  · change (hjWeno5SubPolyLeft 0 dx φ 0).derivative.eval _ -
        (hjWeno5SubPolyLeft 0 dx ψ 0).derivative.eval _ =
      (hjWeno5SubPolyLeft 0 dx (fun j ↦ φ j - ψ j) 0).derivative.eval _
    simp only [hjWeno5SubPolyLeft_deriv_shift_zero hdx]; ring
  · change (hjWeno5SubPolyLeft 1 dx φ 0).derivative.eval _ -
        (hjWeno5SubPolyLeft 1 dx ψ 0).derivative.eval _ =
      (hjWeno5SubPolyLeft 1 dx (fun j ↦ φ j - ψ j) 0).derivative.eval _
    simp only [hjWeno5SubPolyLeft_deriv_shift_one hdx]; ring
  · change (hjWeno5SubPolyLeft 2 dx φ 0).derivative.eval _ -
        (hjWeno5SubPolyLeft 2 dx ψ 0).derivative.eval _ =
      (hjWeno5SubPolyLeft 2 dx (fun j ↦ φ j - ψ j) 0).derivative.eval _
    simp only [hjWeno5SubPolyLeft_deriv_shift_two hdx]; ring

private lemma abs_subPolyLeft_deriv_rem_le {r : ℤ → ℝ} {dx B : ℝ}
    (hdx : 0 < dx) (hB : 0 ≤ B)
    (hr : ∀ j : ℤ, -3 ≤ j → j ≤ 2 → |r j| ≤ B * dx ^ 4)
    (k : Fin 3) {x : ℝ} (hx : x ∈ Set.Icc (-dx) 0) :
    |(hjWeno5SubPolyLeft k dx r 0).derivative.eval x| ≤ (20 * B) * dx ^ 2 := by
  have hs_abs : |x / dx| ≤ 1 := by
    rw [abs_div, abs_of_pos hdx, div_le_one hdx, abs_le]
    exact ⟨hx.1, hx.2.trans hdx.le⟩
  have hx_eq : x = uniformGridPoint dx 0 + (x / dx) * dx := by
    rw [uniformGridPoint_zero, zero_add, div_mul_cancel₀ x hdx.ne']
  rw [hx_eq]
  have h1 := hr (-3) (by omega) (by omega)
  have h2 := hr (-2) (by omega) (by omega)
  have h3 := hr (-1) (by omega) (by omega)
  have h4 := hr 0 (by omega) (by omega)
  have h5 := hr 1 (by omega) (by omega)
  have h6 := hr 2 (by omega) (by omega)
  have hnum_bound : ∀ a b : ℝ, |a| ≤ 12 * B * dx ^ 4 → |b| ≤ 8 * B * dx ^ 4 →
      |(a + (x / dx) * b) / dx ^ 2| ≤ (20 * B) * dx ^ 2 := fun a b ha hb ↦ by
    rw [abs_div, abs_of_pos (pow_pos hdx 2), div_le_iff₀ (pow_pos hdx 2)]
    have hmul : |(x / dx) * b| ≤ 8 * B * dx ^ 4 := by
      rw [abs_mul]
      calc |x / dx| * |b| ≤ 1 * (8 * B * dx ^ 4) :=
            mul_le_mul hs_abs hb (abs_nonneg _) zero_le_one
        _ = 8 * B * dx ^ 4 := one_mul _
    calc |a + (x / dx) * b| ≤ |a| + |(x / dx) * b| := abs_add_le _ _
      _ ≤ 12 * B * dx ^ 4 + 8 * B * dx ^ 4 := add_le_add ha hmul
      _ = (20 * B) * dx ^ 2 * dx ^ 2 := by ring
  fin_cases k
  · change |(hjWeno5SubPolyLeft 0 dx r 0).derivative.eval _| ≤ _
    rw [hjWeno5SubPolyLeft_deriv_shift_zero hdx.ne']
    simp only [zero_sub]
    refine hnum_bound _ _ ?_ ?_
    · rw [show -r (-3) + 4 * r (-2) - 5 * r (-1) + 2 * r 0 =
          (-1) * r (-3) + 4 * r (-2) + (-5) * r (-1) + 2 * r 0 by ring]
      exact (abs_linComb4_le h1 h2 h3 h4).trans (by norm_num; linarith)
    · rw [show -r (-3) + 3 * r (-2) - 3 * r (-1) + r 0 =
          (-1) * r (-3) + 3 * r (-2) + (-3) * r (-1) + 1 * r 0 by ring]
      exact (abs_linComb4_le h1 h2 h3 h4).trans (by norm_num; linarith)
  · change |(hjWeno5SubPolyLeft 1 dx r 0).derivative.eval _| ≤ _
    rw [hjWeno5SubPolyLeft_deriv_shift_one hdx.ne']
    simp only [zero_sub, zero_add]
    refine hnum_bound _ _ ?_ ?_
    · rw [show r (-1) - 2 * r 0 + r 1 = 1 * r (-1) + (-2) * r 0 + 1 * r 1 by ring]
      exact (abs_linComb3_le h3 h4 h5).trans (by norm_num; nlinarith [pow_nonneg hdx.le 4])
    · rw [show -r (-2) + 3 * r (-1) - 3 * r 0 + r 1 =
          (-1) * r (-2) + 3 * r (-1) + (-3) * r 0 + 1 * r 1 by ring]
      exact (abs_linComb4_le h2 h3 h4 h5).trans (by norm_num; linarith)
  · change |(hjWeno5SubPolyLeft 2 dx r 0).derivative.eval _| ≤ _
    rw [hjWeno5SubPolyLeft_deriv_shift_two hdx.ne']
    simp only [zero_sub, zero_add]
    refine hnum_bound _ _ ?_ ?_
    · rw [show r (-1) - 2 * r 0 + r 1 = 1 * r (-1) + (-2) * r 0 + 1 * r 1 by ring]
      exact (abs_linComb3_le h3 h4 h5).trans (by norm_num; nlinarith [pow_nonneg hdx.le 4])
    · rw [show -r (-1) + 3 * r 0 - 3 * r 1 + r 2 =
          (-1) * r (-1) + 3 * r 0 + (-3) * r 1 + 1 * r 2 by ring]
      exact (abs_linComb4_le h3 h4 h5 h6).trans (by norm_num; linarith)

private lemma polyArcLength_le_const_mul {P : ℝ[X]} :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ dx : ℝ, 0 ≤ dx → dx ≤ 1 → polyArcLength (-dx) 0 P ≤ M * dx := by
  let S : Set ℝ := Set.Icc (-1 : ℝ) 0
  have hcomp : IsCompact S := isCompact_Icc
  have hcont : Continuous (fun x : ℝ ↦ Real.sqrt (1 + (P.derivative.eval x) ^ 2)) := by fun_prop
  obtain ⟨x_max, _, hmax⟩ := hcomp.exists_isMaxOn ⟨0, by norm_num, by norm_num⟩ hcont.continuousOn
  let M := Real.sqrt (1 + (P.derivative.eval x_max) ^ 2)
  refine ⟨M, Real.sqrt_nonneg _, fun dx hdx0 hdx1 ↦ ?_⟩
  rw [polyArcLength_def]
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.sqrt (1 + (P.derivative.eval x) ^ 2))
      MeasureTheory.volume (-dx) 0 := hcont.intervalIntegrable (-dx) 0
  calc ∫ x in (-dx)..0, Real.sqrt (1 + (P.derivative.eval x) ^ 2)
      ≤ ∫ _ in (-dx)..0, M := intervalIntegral.integral_mono_on (by linarith) hint
        intervalIntegrable_const fun x hx ↦ hmax ⟨by linarith [hx.1], hx.2⟩
    _ = M * dx := by simp [mul_comm]

private lemma arcLength_and_beta_uniform_bounds {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (x₀ : ℝ) :
    let P₃ : ℝ[X] := taylorPolyAt f x₀ 3
    let Lstar : ℝ → ℝ := fun dx ↦ polyArcLength (-dx) 0 P₃.derivative
    ∃ C₁ C₃ δ₁ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₃ ∧ 0 < δ₁ ∧
      ∀ dx : ℝ, 0 < dx → dx ≤ δ₁ →
        (∀ k : Fin 3, |wenoLArcLength k dx (sampleAt f x₀ dx) 0 - Lstar dx| ≤ C₁ * dx ^ 3) ∧
        (∀ k : Fin 3, |wenoLBeta k dx (sampleAt f x₀ dx) 0 - (Lstar dx) ^ 2| ≤ C₃ * dx ^ 4) := by
  intro P₃ Lstar
  obtain ⟨C, hC, δ, hδ, hrem⟩ := taylor_rem_bound_of_contDiff (n := 3) hf x₀
  obtain ⟨M, hM, hL_upper⟩ := polyArcLength_le_const_mul (P := P₃.derivative)
  let B : ℝ := C * (3 : ℝ) ^ 4
  have hB : 0 ≤ B := by positivity
  let C₁ : ℝ := 20 * B
  let C₃ : ℝ := C₁ * (2 * M + C₁)
  let δ₁ : ℝ := min 1 (δ / 3)
  have hδ₁ : 0 < δ₁ := lt_min zero_lt_one (by linarith)
  refine ⟨C₁, C₃, δ₁, by positivity, by positivity, hδ₁, fun dx hdx hdx_le ↦ ?_⟩
  have hdx1 : dx ≤ 1 := hdx_le.trans (min_le_left _ _)
  have hdxδ : 3 * dx ≤ δ := by linarith [hdx_le.trans (min_le_right _ _)]
  have hgrid_m1 : uniformGridPoint dx (0 - 1) = -dx := by
    rw [uniformGridPoint_def, zero_sub, Int.cast_neg, Int.cast_one]; ring
  have hL : ∀ k : Fin 3, |wenoLArcLength k dx (sampleAt f x₀ dx) 0 - Lstar dx| ≤ C₁ * dx ^ 3 := by
    intro k
    let φ : ℤ → ℝ := sampleAt f x₀ dx
    let ψ : ℤ → ℝ := fun j ↦ P₃.eval (uniformGridPoint dx j)
    let r : ℤ → ℝ := fun j ↦ φ j - ψ j
    have hP₃_eq : hjWeno5SubPolyLeft k dx ψ 0 = P₃.derivative :=
      hjWeno5SubPolyLeft_eq_derivative_of_natDegree_le_three hdx.ne'
        (taylorPolyAt_natDegree_le f x₀ 3) k 0
    have hhr : ∀ j : ℤ, -3 ≤ j → j ≤ 2 → |r j| ≤ B * dx ^ 4 := fun j hj1 hj2 ↦ by
      have := abs_sample_rem_le hdx hC hdxδ hrem ⟨hj1, by omega⟩
      rw [mul_pow] at this
      simpa only [B, mul_assoc] using this
    rw [wenoLArcLength_def, hgrid_m1, uniformGridPoint_zero]
    dsimp only [Lstar]
    rw [← hP₃_eq]
    refine (abs_polyArcLength_sub_le (by linarith) _ _).trans ?_
    have hint : IntervalIntegrable
        (fun x ↦ |(hjWeno5SubPolyLeft k dx φ 0).derivative.eval x -
          (hjWeno5SubPolyLeft k dx ψ 0).derivative.eval x|)
        MeasureTheory.volume (-dx) 0 := (by fun_prop : Continuous _).intervalIntegrable (-dx) 0
    calc ∫ x in (-dx)..0, |(hjWeno5SubPolyLeft k dx φ 0).derivative.eval x -
            (hjWeno5SubPolyLeft k dx ψ 0).derivative.eval x|
        ≤ ∫ _ in (-dx)..0, (C₁ * dx ^ 2) := by
          refine intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const
            fun x hx ↦ ?_
          rw [hjWeno5SubPolyLeft_deriv_sub_eq_rem hdx.ne' k φ ψ x]
          exact abs_subPolyLeft_deriv_rem_le hdx hB hhr k hx
      _ = C₁ * dx ^ 3 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  refine ⟨hL, fun k ↦ ?_⟩
  have hL_k := hL k
  have hLstar_nonneg : 0 ≤ Lstar dx := polyArcLength_nonneg (by linarith) P₃.derivative
  have hLstar_le : Lstar dx ≤ M * dx := hL_upper dx hdx.le hdx1
  have hLk_nonneg : 0 ≤ wenoLArcLength k dx (sampleAt f x₀ dx) 0 :=
    (wenoLArcLength_pos hdx k _ 0).le
  have hLk_le : wenoLArcLength k dx (sampleAt f x₀ dx) 0 ≤ (M + C₁) * dx := by
    have hsub := (abs_sub_le_iff.mp hL_k).1
    have hdx3 : dx ^ 3 ≤ dx := by nlinarith [sq_nonneg dx]
    nlinarith [mul_nonneg (show 0 ≤ C₁ by positivity) hdx.le]
  have hsum_le : |wenoLArcLength k dx (sampleAt f x₀ dx) 0 + Lstar dx| ≤ (2 * M + C₁) * dx := by
    rw [abs_of_nonneg (add_nonneg hLk_nonneg hLstar_nonneg)]
    linarith
  rw [wenoLBeta_def, sq_sub_sq, abs_mul]
  calc |wenoLArcLength k dx (sampleAt f x₀ dx) 0 + Lstar dx| *
        |wenoLArcLength k dx (sampleAt f x₀ dx) 0 - Lstar dx|
      ≤ ((2 * M + C₁) * dx) * (C₁ * dx ^ 3) :=
        mul_le_mul hsum_le hL_k (abs_nonneg _) (by positivity)
    _ = C₃ * dx ^ 4 := by dsimp only [C₃]; ring

/-- Third-order convergence of each substencil arc length `wenoLArcLength` to the common
substencil-independent reference arc length of the degree-$3$ Taylor derivative on
$[-\Delta x, 0]$. -/
theorem wenoLArcLength_sub_ref_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (x₀ : ℝ) :
    ∃ Lstar : ℝ → ℝ,
      (∀ dx : ℝ, 0 ≤ dx → dx ≤ Lstar dx) ∧
      ∀ k : Fin 3,
        (fun dx ↦ wenoLArcLength k dx (sampleAt f x₀ dx) 0 - Lstar dx) =O[𝓝[>] (0 : ℝ)]
          (fun dx ↦ dx ^ 3) := by
  let P₃ : ℝ[X] := taylorPolyAt f x₀ 3
  let Lstar : ℝ → ℝ := fun dx ↦ polyArcLength (-dx) 0 P₃.derivative
  obtain ⟨C₁, _, δ₁, _, _, hδ₁, hbound⟩ := arcLength_and_beta_uniform_bounds hf x₀
  refine ⟨Lstar, fun dx hdx ↦ ?_, fun k ↦ Asymptotics.IsBigO.of_bound C₁ ?_⟩
  · simpa [Lstar] using polyArcLength_ge_sub (a := -dx) (b := 0) (by linarith) P₃.derivative
  · filter_upwards [Ioo_mem_nhdsGT hδ₁] with dx ⟨hdx, hdx_le⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hdx 3)]
    exact (hbound dx hdx hdx_le.le).1 k

/-- Fourth-order convergence of each arc-length smoothness indicator `wenoLBeta` to the squared
common reference arc length $L_*(\Delta x)^2$ ($\ge \Delta x^2$). -/
theorem wenoLBeta_sub_ref_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (x₀ : ℝ) :
    ∃ βstar : ℝ → ℝ,
      (∀ dx : ℝ, 0 ≤ dx → dx ^ 2 ≤ βstar dx) ∧
      ∀ k : Fin 3,
        (fun dx ↦ wenoLBeta k dx (sampleAt f x₀ dx) 0 - βstar dx) =O[𝓝[>] (0 : ℝ)]
          (fun dx ↦ dx ^ 4) := by
  let P₃ : ℝ[X] := taylorPolyAt f x₀ 3
  let Lstar : ℝ → ℝ := fun dx ↦ polyArcLength (-dx) 0 P₃.derivative
  obtain ⟨_, C₃, δ₁, _, _, hδ₁, hbound⟩ := arcLength_and_beta_uniform_bounds hf x₀
  refine ⟨fun dx ↦ (Lstar dx) ^ 2, fun dx hdx ↦ ?_, fun k ↦ Asymptotics.IsBigO.of_bound C₃ ?_⟩
  · have hge : dx ≤ Lstar dx := by
      simpa [Lstar] using polyArcLength_ge_sub (a := -dx) (b := 0) (by linarith) P₃.derivative
    exact pow_le_pow_left₀ hdx hge 2
  · filter_upwards [Ioo_mem_nhdsGT hδ₁] with dx ⟨hdx, hdx_le⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hdx 4)]
    exact (hbound dx hdx hdx_le.le).2 k

/-- Second-order convergence of the left-biased WENO-$\mathcal{L}$ nonlinear weights to the ideal
linear weights: for every $f \in C^4(\mathbb{R})$, every $x_0 \in \mathbb{R}$ (including critical
points where $f'(x_0) = 0$ or $f''(x_0) = 0$), every $\varepsilon \ge 0$, and every
$k \in \{0, 1, 2\}$, $\omega_k^- - d_k = O(\Delta x^2)$ as $\Delta x \to 0^+$. -/
theorem wenoLWeightLeft_sub_linear_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (x₀ : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (k : Fin 3) :
    (fun dx ↦ wenoLWeightLeft ε dx (sampleAt f x₀ dx) 0 k - hjWeno5LinearWeights k)
      =O[𝓝[>] (0 : ℝ)] (fun dx ↦ dx ^ 2) := by
  let P₃ : ℝ[X] := taylorPolyAt f x₀ 3
  let Lstar : ℝ → ℝ := fun dx ↦ polyArcLength (-dx) 0 P₃.derivative
  obtain ⟨_, C₃, δ₁, _, hC₃, hδ₁, hbound⟩ := arcLength_and_beta_uniform_bounds hf x₀
  let δ₂ : ℝ := min δ₁ (Real.sqrt (1 / (2 * (C₃ + 1))))
  have hδ₂ : 0 < δ₂ := lt_min hδ₁ (Real.sqrt_pos.mpr (by positivity))
  refine Asymptotics.IsBigO.of_bound (16 * hjWeno5LinearWeights k * C₃) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₂] with dx ⟨hdx, hdx_lt⟩
  have hdx_le1 : dx ≤ δ₁ := hdx_lt.le.trans (min_le_left _ _)
  have hdx_sq : dx ^ 2 ≤ 1 / (2 * (C₃ + 1)) := by
    have hlt := hdx_lt.le.trans (min_le_right _ _)
    calc dx ^ 2 ≤ (Real.sqrt (1 / (2 * (C₃ + 1)))) ^ 2 := pow_le_pow_left₀ hdx.le hlt 2
      _ = 1 / (2 * (C₃ + 1)) := Real.sq_sqrt (by positivity)
  have hδ_le : C₃ * dx ^ 2 ≤ 1 / 2 := by
    have h1 : C₃ * dx ^ 2 ≤ C₃ * (1 / (2 * (C₃ + 1))) :=
      mul_le_mul_of_nonneg_left hdx_sq hC₃
    have h2 : C₃ * (1 / (2 * (C₃ + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact h1.trans h2
  have hLge : dx ≤ Lstar dx := by
    simpa [Lstar] using polyArcLength_ge_sub (a := -dx) (b := 0) (by linarith) P₃.derivative
  have hB₀_ge : dx ^ 2 ≤ ε + (Lstar dx) ^ 2 := by
    linarith [pow_le_pow_left₀ hdx.le hLge 2]
  have hB₀_pos : 0 < ε + (Lstar dx) ^ 2 := lt_of_lt_of_le (pow_pos hdx 2) hB₀_ge
  have hβ_rel : ∀ l : Fin 3,
      |ε + wenoLBeta l dx (sampleAt f x₀ dx) 0 - (ε + (Lstar dx) ^ 2)| ≤
        (C₃ * dx ^ 2) * (ε + (Lstar dx) ^ 2) := fun l ↦ by
    rw [show ε + wenoLBeta l dx (sampleAt f x₀ dx) 0 - (ε + (Lstar dx) ^ 2) =
        wenoLBeta l dx (sampleAt f x₀ dx) 0 - (Lstar dx) ^ 2 by ring]
    calc |wenoLBeta l dx (sampleAt f x₀ dx) 0 - (Lstar dx) ^ 2|
        ≤ C₃ * dx ^ 4 := (hbound dx hdx hdx_le1).2 l
      _ = (C₃ * dx ^ 2) * dx ^ 2 := by ring
      _ ≤ (C₃ * dx ^ 2) * (ε + (Lstar dx) ^ 2) :=
          mul_le_mul_of_nonneg_left hB₀_ge (by positivity)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hdx 2), wenoLWeightLeft_def]
  have hmain :=
    abs_wenoWeights_sub_linear_le hjWeno5LinearWeights_pos sum_hjWeno5LinearWeights_eq_one
    hB₀_pos (by positivity) hδ_le hβ_rel k
  simpa only [mul_assoc] using hmain

/-- Explicit coordinate-wise nonlinear weight asymptotics (Section 2, Step 4, Eq. (20)):
$\omega_0^- - \frac{1}{10} = O(\Delta x^2)$, $\omega_1^- - \frac{3}{5} = O(\Delta x^2)$, and
$\omega_2^- - \frac{3}{10} = O(\Delta x^2)$ as $\Delta x \to 0^+$ for all $f \in C^4(\mathbb{R})$,
$x_0 \in \mathbb{R}$, and $\varepsilon \ge 0$. -/
theorem wenoLWeightLeft_taylor_orders {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (x₀ : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ((fun dx ↦ wenoLWeightLeft ε dx (sampleAt f x₀ dx) 0 0 - (1 / 10 : ℝ)) =O[𝓝[>] (0 : ℝ)]
        (fun dx ↦ dx ^ 2)) ∧
      ((fun dx ↦ wenoLWeightLeft ε dx (sampleAt f x₀ dx) 0 1 - (3 / 5 : ℝ)) =O[𝓝[>] (0 : ℝ)]
        (fun dx ↦ dx ^ 2)) ∧
      ((fun dx ↦ wenoLWeightLeft ε dx (sampleAt f x₀ dx) 0 2 - (3 / 10 : ℝ)) =O[𝓝[>] (0 : ℝ)]
        (fun dx ↦ dx ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [hjWeno5LinearWeights_zero] using wenoLWeightLeft_sub_linear_isBigO hf x₀ hε 0
  · simpa [hjWeno5LinearWeights_one] using wenoLWeightLeft_sub_linear_isBigO hf x₀ hε 1
  · simpa [hjWeno5LinearWeights_two] using wenoLWeightLeft_sub_linear_isBigO hf x₀ hε 2

/-- Second-order convergence of the right-biased WENO-$\mathcal{L}$ nonlinear weights to
`hjWeno5LinearWeightsRight`: for every $f \in C^4(\mathbb{R})$, $x_0 \in \mathbb{R}$,
$\varepsilon \ge 0$, and $k \in \{0, 1, 2\}$, $\omega_k^+ - d_k^+ = O(\Delta x^2)$. -/
theorem wenoLWeightRight_sub_linear_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (x₀ : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (k : Fin 3) :
    (fun dx ↦ wenoLWeightRight ε dx (sampleAt f x₀ dx) 0 k - hjWeno5LinearWeightsRight k)
      =O[𝓝[>] (0 : ℝ)] (fun dx ↦ dx ^ 2) := by
  have h := wenoLWeightLeft_sub_linear_isBigO (contDiff_reflect hf x₀) x₀ hε k.rev
  refine h.congr' (Eventually.of_forall fun dx ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [wenoLWeightRight_eq_mirror, mirrorProfile_sampleAt, hjWeno5LinearWeightsRight_apply]

end SmoothnessIndicatorAsymptotics

/-! ### 5. Fifth-Order Spatial Convergence of WENO-$\mathcal{L}$ in 1D and 2D (Step 5) -/
section FifthOrderConvergence

/-- Fifth-order accuracy of the left-biased WENO-$\mathcal{L}$ derivative reconstruction:
for every $f \in C^6(\mathbb{R})$, every $x_0 \in \mathbb{R}$, and every $\varepsilon \ge 0$,
$\varphi_{x,0}^- - f'(x_0) = O(\Delta x^5)$ as $\Delta x \to 0^+$. -/
theorem wenoLDerivLeft_sub_deriv_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) (x₀ : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (fun dx ↦ wenoLDerivLeft ε dx (sampleAt f x₀ dx) 0 - deriv f x₀) =O[𝓝[>] (0 : ℝ)]
      (fun dx ↦ dx ^ 5) := by
  have hf4 : ContDiff ℝ 4 f := hf.of_le (by norm_num)
  have hlin : (fun dx ↦ (hjWeno5PolyLeft dx (sampleAt f x₀ dx) 0).eval (uniformGridPoint dx 0) -
      deriv f x₀) =O[𝓝[>] (0 : ℝ)] (fun dx ↦ dx ^ 5) :=
    hjWeno5PolyLeft_eval_sub_deriv_isBigO hf x₀
  have hterm : ∀ k : Fin 3,
      (fun dx ↦ (wenoLWeightLeft ε dx (sampleAt f x₀ dx) 0 k - hjWeno5LinearWeights k) *
        ((hjWeno5SubPolyLeft k dx (sampleAt f x₀ dx) 0).eval (uniformGridPoint dx 0) -
          deriv f x₀)) =O[𝓝[>] (0 : ℝ)] (fun dx ↦ dx ^ 5) := fun k ↦ by
    have hmul := (wenoLWeightLeft_sub_linear_isBigO hf4 x₀ hε k).mul
      (hjWeno5SubPolyLeft_eval_sub_deriv_isBigO hf4 x₀ k)
    exact hmul.congr' EventuallyEq.rfl (Eventually.of_forall fun dx ↦ by ring)
  have hsum : (fun dx ↦ ∑ k : Fin 3,
      (wenoLWeightLeft ε dx (sampleAt f x₀ dx) 0 k - hjWeno5LinearWeights k) *
        ((hjWeno5SubPolyLeft k dx (sampleAt f x₀ dx) 0).eval (uniformGridPoint dx 0) -
          deriv f x₀)) =O[𝓝[>] (0 : ℝ)] (fun dx ↦ dx ^ 5) := by
    have h01 := (hterm 0).add (hterm 1)
    have h012 := h01.add (hterm 2)
    refine h012.congr' (Eventually.of_forall fun dx ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [Fin.sum_univ_three]
  have htot := hsum.add hlin
  refine htot.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : (0 : ℝ) < dx)
  rw [← wenoLDerivLeft_sub_linear hε hdx (sampleAt f x₀ dx) 0 (deriv f x₀)]
  ring

/-- Fifth-order accuracy of the right-biased WENO-$\mathcal{L}$ derivative reconstruction:
for every $f \in C^6(\mathbb{R})$, every $x_0 \in \mathbb{R}$, and every $\varepsilon \ge 0$,
$\varphi_{x,0}^+ - f'(x_0) = O(\Delta x^5)$ as $\Delta x \to 0^+$. -/
theorem wenoLDerivRight_sub_deriv_isBigO {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f) (x₀ : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (fun dx ↦ wenoLDerivRight ε dx (sampleAt f x₀ dx) 0 - deriv f x₀) =O[𝓝[>] (0 : ℝ)]
      (fun dx ↦ dx ^ 5) := by
  have h := wenoLDerivLeft_sub_deriv_isBigO (contDiff_reflect hf x₀) x₀ hε
  rw [deriv_reflect (n := 6) (by omega) hf x₀] at h
  refine h.congr' (Eventually.of_forall fun dx ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [wenoLDerivRight_def, mirrorProfile_sampleAt]

/-- Fifth-order spatial consistency of the 1D semi-discrete Lax–Friedrichs WENO-$\mathcal{L}$
operator: if $H : \mathbb{R} \to \mathbb{R}$ is $\alpha$-Lipschitz, $f \in C^6(\mathbb{R})$, and
$\varepsilon \ge 0$, then $\mathrm{L}(\varphi)_0 - (-H(f'(x_0))) = O(\Delta x^5)$ as
$\Delta x \to 0^+$. -/
theorem wenoLSemiDiscrete1D_sub_neg_H_isBigO {H : ℝ → ℝ} {α : ℝ}
    (hLip : ∀ u v, |H u - H v| ≤ α * |u - v|) {f : ℝ → ℝ} (hf : ContDiff ℝ 6 f)
    (x₀ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (fun dx ↦ wenoLSemiDiscrete1D H α ε dx (sampleAt f x₀ dx) 0 - (-H (deriv f x₀)))
      =O[𝓝[>] (0 : ℝ)] (fun dx ↦ dx ^ 5) := by
  have hsum : (fun dx ↦ |wenoLDerivRight ε dx (sampleAt f x₀ dx) 0 - deriv f x₀| +
      |wenoLDerivLeft ε dx (sampleAt f x₀ dx) 0 - deriv f x₀|) =O[𝓝[>] (0 : ℝ)]
      (fun dx ↦ dx ^ 5) :=
    (wenoLDerivRight_sub_deriv_isBigO hf x₀ hε).norm_left.add
      (wenoLDerivLeft_sub_deriv_isBigO hf x₀ hε).norm_left
  refine (Asymptotics.IsBigO.of_bound ((α + |α|) / 2) (Eventually.of_forall fun dx ↦ ?_)).trans hsum
  have hrhs_nonneg : 0 ≤ |wenoLDerivRight ε dx (sampleAt f x₀ dx) 0 - deriv f x₀| +
      |wenoLDerivLeft ε dx (sampleAt f x₀ dx) 0 - deriv f x₀| :=
    add_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrhs_nonneg, wenoLSemiDiscrete1D_def,
    sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm,
    ← hjLaxFriedrichsHamiltonian_consistent H α (deriv f x₀)]
  exact abs_hjLaxFriedrichsHamiltonian_sub_le hLip _ _ _ _

/-- Fifth-order spatial consistency of the 2D dimension-by-dimension semi-discrete Lax–Friedrichs
WENO-$\mathcal{L}$ operator on a uniform square mesh ($\Delta y = \Delta x$): if
$H : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ satisfies partial Lipschitz bounds $(\alpha_x,
\alpha_y)$, the coordinate slices $x \mapsto f(x, y_0)$ and $y \mapsto f(x_0, y)$ are $C^6$, and
$\varepsilon \ge 0$, then
$\mathrm{L}_{2\mathrm{D}}(\varphi)_{0,0} - (-H(\partial_x f(x_0, y_0), \partial_y f(x_0, y_0)))
= O(\Delta x^5)$ as $\Delta x \to 0^+$. -/
theorem wenoLSemiDiscrete2D_sub_neg_H_isBigO {H : ℝ → ℝ → ℝ} {αx αy : ℝ}
    (hLipx : ∀ u₁ u₂ v, |H u₁ v - H u₂ v| ≤ αx * |u₁ - u₂|)
    (hLipy : ∀ u v₁ v₂, |H u v₁ - H u v₂| ≤ αy * |v₁ - v₂|)
    {f : ℝ × ℝ → ℝ} (x₀ y₀ : ℝ)
    (hfx : ContDiff ℝ 6 (fun x ↦ f (x, y₀))) (hfy : ContDiff ℝ 6 (fun y ↦ f (x₀, y)))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (fun dx ↦ wenoLSemiDiscrete2D H αx αy ε dx dx (sampleAt2D f x₀ y₀ dx dx) (0, 0) -
        (-H (deriv (fun x ↦ f (x, y₀)) x₀) (deriv (fun y ↦ f (x₀, y)) y₀)))
      =O[𝓝[>] (0 : ℝ)] (fun dx ↦ dx ^ 5) := by
  let fx : ℝ → ℝ := fun x ↦ f (x, y₀)
  let fy : ℝ → ℝ := fun y ↦ f (x₀, y)
  have hxsum := (wenoLDerivRight_sub_deriv_isBigO hfx x₀ hε).norm_left.add
    (wenoLDerivLeft_sub_deriv_isBigO hfx x₀ hε).norm_left
  have hysum := (wenoLDerivRight_sub_deriv_isBigO hfy y₀ hε).norm_left.add
    (wenoLDerivLeft_sub_deriv_isBigO hfy y₀ hε).norm_left
  have htot := (hxsum.const_mul_left ((αx + |αx|) / 2)).add (hysum.const_mul_left ((αy + |αy|) / 2))
  have hαx0 : 0 ≤ αx := by
    have h := hLipx 1 0 0; rw [sub_zero, abs_one, mul_one] at h; exact (abs_nonneg _).trans h
  have hαy0 : 0 ≤ αy := by
    have h := hLipy 0 1 0; rw [sub_zero, abs_one, mul_one] at h; exact (abs_nonneg _).trans h
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun dx ↦ ?_)).trans htot
  have hslicex : (fun i' : ℤ ↦ sampleAt2D f x₀ y₀ dx dx (i', 0)) = sampleAt fx x₀ dx := by
    ext i'; simp [sampleAt2D_apply, sampleAt_apply, fx]
  have hslicey : (fun j' : ℤ ↦ sampleAt2D f x₀ y₀ dx dx (0, j')) = sampleAt fy y₀ dx := by
    ext j'; simp [sampleAt2D_apply, sampleAt_apply, fy]
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (mul_nonneg (by positivity) (add_nonneg (norm_nonneg _)
      (norm_nonneg _))) (mul_nonneg (by positivity) (add_nonneg (norm_nonneg _)
      (norm_nonneg _)))),
    wenoLSemiDiscrete2D_def, hslicex, hslicey, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm,
    ← hjLaxFriedrichsHamiltonian2D_consistent H αx αy (deriv fx x₀) (deriv fy y₀)]
  simpa only [Real.norm_eq_abs] using
    abs_hjLaxFriedrichsHamiltonian2D_sub_le hLipx hLipy
      (wenoLDerivRight ε dx (sampleAt fx x₀ dx) 0) (wenoLDerivLeft ε dx (sampleAt fx x₀ dx) 0)
      (wenoLDerivRight ε dx (sampleAt fy y₀ dx) 0) (wenoLDerivLeft ε dx (sampleAt fy y₀ dx) 0)
      (deriv fx x₀) (deriv fx x₀) (deriv fy y₀) (deriv fy y₀)

/-- Concrete non-vacuity witness on Example 3.1's smooth advection profile
$f(x) = -\cos(\pi x)$ with $H = \mathrm{id}$, $\alpha = 1$, and $\varepsilon = 10^{-6}$ at any
point $x_0 \in \mathbb{R}$ (including the critical point $x_0 = 0$, where $f'(0) = 0$):
the exact derivative is $\pi \sin(\pi x_0)$, all three nonlinear weights satisfy
$\omega_k^- = d_k + O(\Delta x^2)$, `wenoLDerivLeft` converges at fifth order to
$\pi \sin(\pi x_0)$, and `wenoLSemiDiscrete1D` converges at fifth order to
$-\pi \sin(\pi x_0)$. -/
theorem wenoL_example1_fifth_order (x₀ : ℝ) :
    let f : ℝ → ℝ := fun x ↦ -Real.cos (Real.pi * x)
    let ε : ℝ := 1 / (10 : ℝ) ^ 6
    deriv f x₀ = Real.pi * Real.sin (Real.pi * x₀) ∧
      ((fun dx ↦ wenoLWeightLeft ε dx (sampleAt f x₀ dx) 0 0 - (1 / 10 : ℝ)) =O[𝓝[>] (0 : ℝ)]
          (fun dx ↦ dx ^ 2)) ∧
      ((fun dx ↦ wenoLWeightLeft ε dx (sampleAt f x₀ dx) 0 1 - (3 / 5 : ℝ)) =O[𝓝[>] (0 : ℝ)]
          (fun dx ↦ dx ^ 2)) ∧
      ((fun dx ↦ wenoLWeightLeft ε dx (sampleAt f x₀ dx) 0 2 - (3 / 10 : ℝ)) =O[𝓝[>] (0 : ℝ)]
          (fun dx ↦ dx ^ 2)) ∧
      ((fun dx ↦ wenoLDerivLeft ε dx (sampleAt f x₀ dx) 0 - Real.pi * Real.sin (Real.pi * x₀))
          =O[𝓝[>] (0 : ℝ)] (fun dx ↦ dx ^ 5)) ∧
      ((fun dx ↦ wenoLSemiDiscrete1D id 1 ε dx (sampleAt f x₀ dx) 0 -
          (-(Real.pi * Real.sin (Real.pi * x₀)))) =O[𝓝[>] (0 : ℝ)] (fun dx ↦ dx ^ 5)) := by
  intro f ε
  have hf_smooth : ContDiff ℝ 6 f :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).neg.of_le le_top
  have hf4 : ContDiff ℝ 4 f := hf_smooth.of_le (by norm_num)
  have hε : 0 ≤ ε := by positivity
  have hderiv : deriv f x₀ = Real.pi * Real.sin (Real.pi * x₀) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi x₀ := by
      simpa using (hasDerivAt_id x₀).const_mul Real.pi
    have h2 : HasDerivAt f (-(-Real.sin (Real.pi * x₀) * Real.pi)) x₀ :=
      ((Real.hasDerivAt_cos (Real.pi * x₀)).comp x₀ h1).neg
    rw [h2.deriv]; ring
  have hw := wenoLWeightLeft_taylor_orders hf4 x₀ hε
  have hL := wenoLDerivLeft_sub_deriv_isBigO hf_smooth x₀ hε
  have hSD := wenoLSemiDiscrete1D_sub_neg_H_isBigO (H := id) (α := 1)
    (fun u v ↦ by simp) hf_smooth x₀ hε
  rw [hderiv] at hL hSD
  exact ⟨hderiv, hw.1, hw.2.1, hw.2.2, hL, hSD⟩

end FifthOrderConvergence

end Papers.arxiv_1909_13263
