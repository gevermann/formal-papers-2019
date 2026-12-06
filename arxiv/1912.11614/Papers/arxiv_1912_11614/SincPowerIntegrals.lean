module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Belardinelli, "Generalized Fourier
   transform applied to fractional derivatives and Quantum Statistics Distributions",
   arXiv:1912.11614 (v1), https://arxiv.org/abs/1912.11614. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1912_11614.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Sinc-Power Integrals on the Half-Line and Real Line

This module formalizes Section V (including Section V.A) and Appendix A of Cyril Belardinelli,
*Generalized Fourier transform applied to fractional derivatives and Quantum Statistics
Distributions* (`arXiv:1912.11614v1`), deriving closed-form evaluations for the half-line and
full-line sinc-power integrals $\int_0^\infty \frac{\sin^n x}{x^m}\,dx$ and
$\int_{\mathbb{R}} \frac{\sin^n x}{x^m}\,dx$ ($1 \le m \le n$) under standard Lean axioms via
the Laplace-damped family $F_{n,m}(k) = \int_0^\infty \frac{\sin^n x}{x^m} e^{-kx}\,dx$ ($k > 0$).

## Main declarations

* `Papers.arxiv_1912_11614.sin_pow_eq_sum_exp`,
  `Papers.arxiv_1912_11614.sum_choose_mul_pow_eq_zero`: binomial exponential expansion of
  $\sin^n x$ and finite-difference polynomial vanishing ($m < n$).
* `Papers.arxiv_1912_11614.laplaceSincPow`, `Papers.arxiv_1912_11614.laplaceSincPow_def`,
  `Papers.arxiv_1912_11614.laplaceSincPow_apply`,
  `Papers.arxiv_1912_11614.iteratedDeriv_laplaceSincPow_eq_integral`,
  `Papers.arxiv_1912_11614.iteratedDeriv_laplaceSincPow_eq_sum`,
  `Papers.arxiv_1912_11614.laplaceSincPow_eq_sum_log`: Laplace-damped integral $F_{n,m}(k)$,
  its $m$-th derivative formula, and its logarithmic sum representation for $k > 0$.
* `Papers.arxiv_1912_11614.integral_Ioi_sin_pow_div_pow_complex`,
  `Papers.arxiv_1912_11614.integral_Ioi_sin_pow_div_pow_even`,
  `Papers.arxiv_1912_11614.integral_Ioi_sin_pow_div_pow_odd`,
  `Papers.arxiv_1912_11614.tendsto_integral_sin_pow_div_self`,
  `Papers.arxiv_1912_11614.tendsto_integral_sin_pow_div_self_even`: half-line evaluations in
  complex and parity-separated real forms (including the improper case $m = 1$, $n$ odd).
* `Papers.arxiv_1912_11614.integral_Ioi_sin_div_self`,
  `Papers.arxiv_1912_11614.integral_Ioi_sin_sq_div_sq`,
  `Papers.arxiv_1912_11614.integral_Ioi_sin_cube_div_sq`,
  `Papers.arxiv_1912_11614.integral_Ioi_sin_four_div_cube`,
  `Papers.arxiv_1912_11614.integral_Ioi_sin_five_div_four`,
  `Papers.arxiv_1912_11614.tendsto_integral_sin_cube_div_self`: concrete half-line values.
* `Papers.arxiv_1912_11614.integral_sin_pow_div_pow_real`,
  `Papers.arxiv_1912_11614.integral_sin_pow_div_pow_real_eq_zero_of_odd_add`,
  `Papers.arxiv_1912_11614.integral_sin_pow_div_pow_self_real`, and concrete cases
  $n \in \{2..6\}$: full-line evaluations.

## Source correspondence

* `Generalized_Fourier_Fresnel.tex` (`arXiv:1912.11614v1`), Section V and Appendix A:
  * Eq. (54): `integral_Ioi_sin_div_self`, `integral_Ioi_sin_sq_div_sq`,
    `integral_sin_sq_div_sq_real`.
  * Eqs. (56)–(59): `sin_pow_eq_sum_exp`, `integral_sin_pow_div_pow_real`,
    `integral_sin_pow_div_pow_real_eq_zero_of_odd_add`, `integral_sin_pow_div_pow_self_real`,
    and concrete cases $n = 3, 4, 5, 6$.
  * Section V.A, Eqs. (60)–(61) and Appendix A, Eqs. (A6)–(A8):
    `integral_Ioi_sin_pow_div_pow_complex`, `integral_Ioi_sin_pow_div_pow_even`,
    `integral_Ioi_sin_pow_div_pow_odd`, `tendsto_integral_sin_pow_div_self_even`, and concrete
    half-line cases.
  * Appendix A, Eqs. (A1)–(A5): `laplaceSincPow`, `iteratedDeriv_laplaceSincPow_eq_integral`,
    `iteratedDeriv_laplaceSincPow_eq_sum`, `sum_choose_mul_pow_eq_zero`,
    `laplaceSincPow_eq_sum_log`.

## Formalization notes

* In Eq. (55), the numerator is printed as $(e^{ix} - e^{ix})^n$ instead of
  $(e^{ix} - e^{-ix})^n$; `sin_pow_eq_sum_exp` formalizes the intended expansion in Eq. (56).
* In Eqs. (57) and (59), Lebesgue integrability on $\mathbb{R}$ holds for $2 \le m \le n$ (for
  $m = 1$, $n$ odd, the integral converges improperly as formalized on $(0, \infty)$ by
  `tendsto_integral_sin_pow_div_self_even`).
* In Eq. (60) and Eq. (A8), convergence on $(0, \infty)$ requires $2 \le m \le n$ or $m = 1$ with
  $n$ odd; when $m = 1$ and $n$ is even, $\sin^n(x)/x$ is non-integrable (divergent).
* In Eq. (61), $\int_0^\infty \frac{\sin^3 x}{x}\,dx$ is printed as $\frac{\pi}{4}\pi$;
  `tendsto_integral_sin_cube_div_self` establishes the exact limit $\pi / 4$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped Real Topology

namespace Papers.arxiv_1912_11614

/-! ### Binomial exponential expansion and finite-difference polynomial vanishing -/

/-- Binomial exponential expansion of `sin^n x` (Eq. (56)). -/
theorem sin_pow_eq_sum_exp (n : ℕ) (x : ℝ) :
    (Complex.sin (x : ℂ)) ^ n = ((2 * Complex.I) ^ n)⁻¹ *
      ∑ l ∈ Finset.range (n + 1), (-1 : ℂ) ^ l * (n.choose l : ℂ) *
        Complex.exp (-Complex.I * ((2 * (l : ℤ) - (n : ℤ) : ℤ) : ℂ) * (x : ℂ)) := by
  rw [Complex.sin, div_pow, div_eq_inv_mul, sub_eq_add_neg, mul_pow _ Complex.I n, add_pow,
    mul_pow (2 : ℂ) Complex.I n, mul_inv]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hI_sq_n : Complex.I ^ n * Complex.I ^ n = (-1 : ℂ) ^ n := by
    rw [← pow_add, ← two_mul, pow_mul, Complex.I_sq]
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - l) = (-1 : ℂ) ^ l := by
    have h1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - l) * (-1 : ℂ) ^ (2 * l) = (-1 : ℂ) ^ (2 * n + l) := by
      rw [← pow_add, ← pow_add, show n + (n - l) + 2 * l = 2 * n + l by omega]
    rw [pow_mul (-1 : ℂ) 2 l, pow_add, pow_mul (-1 : ℂ) 2 n] at h1; norm_num at h1; exact h1
  rw [neg_pow (Complex.exp ((x : ℂ) * Complex.I)) (n - l), ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul]
  have hexp : Complex.exp ((l : ℕ) * (-(x : ℂ) * Complex.I)) *
      Complex.exp (((n - l : ℕ) : ℂ) * ((x : ℂ) * Complex.I)) =
      Complex.exp (-Complex.I * ((2 * (l : ℤ) - (n : ℤ) : ℤ) : ℂ) * (x : ℂ)) := by
    rw [← Complex.exp_add, Nat.cast_sub hln]; congr 1; push_cast; ring
  have hI_ne : Complex.I ^ n ≠ 0 := pow_ne_zero n Complex.I_ne_zero
  calc ((2 : ℂ) ^ n)⁻¹ *
        (Complex.exp ((l : ℕ) * (-(x : ℂ) * Complex.I)) *
          ((-1 : ℂ) ^ (n - l) * Complex.exp (((n - l : ℕ) : ℂ) * ((x : ℂ) * Complex.I))) *
          (n.choose l : ℂ) * Complex.I ^ n)
      = ((2 : ℂ) ^ n)⁻¹ * (Complex.I ^ n)⁻¹ * (Complex.I ^ n * Complex.I ^ n) *
          (-1 : ℂ) ^ (n - l) * (n.choose l : ℂ) *
          (Complex.exp ((l : ℕ) * (-(x : ℂ) * Complex.I)) *
            Complex.exp (((n - l : ℕ) : ℂ) * ((x : ℂ) * Complex.I))) := by field_simp [hI_ne]
    _ = _ := by rw [hI_sq_n, hexp]; simp only [mul_assoc, hsign]

/-- Vanishing of `n`-th alternating binomial differences on degree-`m` polynomials for `m < n`
(used in Appendix A, Eq. (A5)). -/
theorem sum_choose_mul_pow_eq_zero {n m : ℕ} (hmn : m < n) (z w : ℂ) :
    ∑ l ∈ Finset.range (n + 1), (-1 : ℂ) ^ l * (n.choose l : ℂ) * (z + (l : ℂ) * w) ^ m = 0 := by
  induction n generalizing m z with
  | zero => omega
  | succ n ih =>
    rcases m with _ | m
    · simp only [pow_zero, mul_one]
      have hbin : ((-1 : ℂ) + 1) ^ (n + 1) =
          ∑ l ∈ Finset.range (n + 2), (-1 : ℂ) ^ l * ((n + 1).choose l : ℂ) := by
        rw [add_pow]; exact Finset.sum_congr rfl fun l _ ↦ by simp
      rw [← hbin, neg_add_cancel, zero_pow (Nat.succ_ne_zero n)]
    · have hmn' : m < n := Nat.lt_of_succ_lt_succ hmn
      have hsplit : ∑ l ∈ Finset.range (n + 2),
          (-1 : ℂ) ^ l * ((n + 1).choose l : ℂ) * (z + (l : ℂ) * w) ^ (m + 1) =
          ∑ l ∈ Finset.range (n + 1), (-1 : ℂ) ^ l * (n.choose l : ℂ) *
            ((z + (l : ℂ) * w) ^ (m + 1) - (z + ((l + 1 : ℕ) : ℂ) * w) ^ (m + 1)) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.choose_self]
        have hmid : ∑ x ∈ Finset.range n,
            (-1 : ℂ) ^ (x + 1) * ((n + 1).choose (x + 1) : ℂ) *
              (z + ((x + 1 : ℕ) : ℂ) * w) ^ (m + 1) =
            (∑ x ∈ Finset.range n, (-1 : ℂ) ^ (x + 1) * (n.choose (x + 1) : ℂ) *
              (z + ((x + 1 : ℕ) : ℂ) * w) ^ (m + 1)) +
            ∑ x ∈ Finset.range n, (-1 : ℂ) ^ (x + 1) * (n.choose x : ℂ) *
              (z + ((x + 1 : ℕ) : ℂ) * w) ^ (m + 1) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by rw [Nat.choose_succ_succ]; push_cast; ring
        rw [hmid]; simp_rw [mul_sub, Finset.sum_sub_distrib]
        conv_rhs => arg 1; rw [Finset.sum_range_succ']
        conv_rhs => arg 2; rw [Finset.sum_range_succ]
        simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.choose_self]
        have h1 : ∑ x ∈ Finset.range n,
            (-1 : ℂ) ^ (x + 1) * (n.choose (x + 1) : ℂ) * (z + ((x + 1 : ℕ) : ℂ) * w) ^ (m + 1) =
            ∑ x ∈ Finset.range n,
              (-1 : ℂ) ^ (1 + x) * (n.choose (1 + x) : ℂ) * (z + ((1 + x : ℕ) : ℂ) * w) ^ (m + 1) :=
          Finset.sum_congr rfl fun x _ ↦ by simp only [Nat.add_comm x 1]
        have h2 : ∑ x ∈ Finset.range n,
            (-1 : ℂ) ^ (x + 1) * (n.choose x : ℂ) * (z + ((x + 1 : ℕ) : ℂ) * w) ^ (m + 1) =
            -∑ x ∈ Finset.range n,
              (-1 : ℂ) ^ x * (n.choose x : ℂ) * (z + ((x + 1 : ℕ) : ℂ) * w) ^ (m + 1) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by rw [pow_succ]; ring
        rw [h1, h2]; push_cast; ring
      rw [hsplit]; have hdiff : ∀ l : ℕ,
          (z + (l : ℂ) * w) ^ (m + 1) - (z + ((l + 1 : ℕ) : ℂ) * w) ^ (m + 1) =
            -∑ j ∈ Finset.range (m + 1),
              (z + (l : ℂ) * w) ^ j * w ^ (m + 1 - j) * ((m + 1).choose j : ℂ) := by
        intro l; rw [show z + ((l + 1 : ℕ) : ℂ) * w = (z + (l : ℂ) * w) + w by push_cast; ring]
        conv_lhs => arg 2; rw [add_pow, Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one]; ring
      simp_rw [hdiff, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]; rw [Finset.sum_comm]
      refine neg_eq_zero.mpr (Finset.sum_eq_zero fun j hj ↦ ?_)
      have hjn : j < n := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hmn'
      rw [show (∑ l ∈ Finset.range (n + 1), (-1 : ℂ) ^ l * (n.choose l : ℂ) *
            ((z + (l : ℂ) * w) ^ j * w ^ (m + 1 - j) * ((m + 1).choose j : ℂ))) =
          (∑ l ∈ Finset.range (n + 1), (-1 : ℂ) ^ l * (n.choose l : ℂ) * (z + (l : ℂ) * w) ^ j) *
            (w ^ (m + 1 - j) * ((m + 1).choose j : ℂ)) by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring, ih hjn z, zero_mul]
private abbrev binomC (n l : ℕ) : ℂ := (-1 : ℂ) ^ l * (n.choose l : ℂ)
private abbrev freqZ (n l : ℕ) : ℤ := 2 * (l : ℤ) - (n : ℤ)
private abbrev nonZeroFreqs (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun l : ℕ ↦ 2 * (l : ℤ) ≠ (n : ℤ))
private abbrev realTerm (n m l : ℕ) : ℝ :=
  (-1 : ℝ) ^ l * (n.choose l : ℝ) * (((n : ℤ) - 2 * (l : ℤ) : ℤ) : ℝ) ^ (m - 1)
private abbrev laplacePref (n m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m / ((2 * Complex.I) ^ n * (Nat.factorial (m - 1) : ℂ))

/-! ### Laplace-damped sinc-power integral `F_{n,m}(k)` (Appendix A, Eqs. (A1)–(A5)) -/

/-- Laplace-damped sinc-power integral `F_{n,m}(k) = ∫_0^∞ (sin^n x / x^m) e^{-kx} dx`
(Appendix A, Eq. (A1)). -/
@[expose] def laplaceSincPow (n m : ℕ) (k : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), (Real.sin x ^ n / x ^ m) * Real.exp (-k * x)

/-- Definitional unfolding of `laplaceSincPow`. -/
theorem laplaceSincPow_def : laplaceSincPow = fun n m k ↦
    ∫ x in Set.Ioi (0 : ℝ), (Real.sin x ^ n / x ^ m) * Real.exp (-k * x) := rfl

@[simp, grind =] theorem laplaceSincPow_apply (n m : ℕ) (k : ℝ) :
    laplaceSincPow n m k =
      ∫ x in Set.Ioi (0 : ℝ), (Real.sin x ^ n / x ^ m) * Real.exp (-k * x) := rfl
private lemma norm_sin_pow_div_pow_le_one {n m : ℕ} (hmn : m ≤ n) {x : ℝ} (hx : 0 < x) :
    ‖Real.sin x ^ n / x ^ m‖ ≤ 1 := by
  have hsplit : n = m + (n - m) := (Nat.add_sub_of_le hmn).symm
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_pow, abs_of_pos hx, hsplit, pow_add,
    mul_div_right_comm, ← div_pow]
  have h1 : (|Real.sin x| / x) ^ m ≤ 1 ^ m := pow_le_pow_left₀ (by positivity)
    ((div_le_one hx).mpr ((Real.abs_sin_le_abs (x := x)).trans_eq (abs_of_pos hx))) m
  have h2 : |Real.sin x| ^ (n - m) ≤ 1 ^ (n - m) :=
    pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one x) (n - m)
  simpa using mul_le_mul h1 h2 (by positivity) (by positivity)
private lemma aestronglyMeasurable_sin_pow_div_pow_mul_exp (n m : ℕ) (k : ℝ) :
    AEStronglyMeasurable (fun x : ℝ ↦ (Real.sin x ^ n / x ^ m) * Real.exp (-k * x))
      (volume.restrict (Set.Ioi 0)) := ContinuousOn.aestronglyMeasurable
  (fun x hx ↦ by fun_prop (disch := exact pow_ne_zero _ (Set.mem_Ioi.mp hx).ne')) measurableSet_Ioi
private lemma integrableOn_Ioi_sin_pow_div_pow_mul_exp {n m : ℕ} (hmn : m ≤ n) {k : ℝ}
    (hk : 0 < k) :
    IntegrableOn (fun x : ℝ ↦ (Real.sin x ^ n / x ^ m) * Real.exp (-k * x)) (Set.Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) 0).mono'
    (aestronglyMeasurable_sin_pow_div_pow_mul_exp n m k) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (norm_sin_pow_div_pow_le_one hmn hx)
private lemma hasDerivAt_integral_sin_pow_div_pow_mul_exp {n r : ℕ} (hrn : r + 1 ≤ n) {k : ℝ}
    (hk : 0 < k) : HasDerivAt
      (fun u : ℝ ↦ ∫ x in Set.Ioi (0 : ℝ), (Real.sin x ^ n / x ^ (r + 1)) * Real.exp (-u * x))
      (-∫ x in Set.Ioi (0 : ℝ), (Real.sin x ^ n / x ^ r) * Real.exp (-k * x)) k := by
  have hk2 : 0 < k / 2 := half_pos hk
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds k hk2)
    (F := fun u x ↦ (Real.sin x ^ n / x ^ (r + 1)) * Real.exp (-u * x))
    (F' := fun u x ↦ -((Real.sin x ^ n / x ^ r) * Real.exp (-u * x)))
    (bound := fun x ↦ Real.exp (-(k / 2) * x))
    (Eventually.of_forall fun u ↦ aestronglyMeasurable_sin_pow_div_pow_mul_exp n (r + 1) u)
    (integrableOn_Ioi_sin_pow_div_pow_mul_exp hrn hk)
    (aestronglyMeasurable_sin_pow_div_pow_mul_exp n r k).neg
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx u hu
      have hx0 : 0 < x := hx
      have hu_gt : k / 2 < u := by
        have hdist : |u - k| < k / 2 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hu
        linarith [(abs_lt.mp hdist).1]
      rw [norm_neg, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖Real.sin x ^ n / x ^ r‖ * Real.exp (-u * x)
          ≤ 1 * Real.exp (-u * x) := mul_le_mul_of_nonneg_right
            (norm_sin_pow_div_pow_le_one (Nat.le_of_succ_le hrn) hx) (Real.exp_pos _).le
        _ ≤ Real.exp (-(k / 2) * x) := by rw [one_mul]; exact Real.exp_le_exp.mpr (by nlinarith))
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk2) 0)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx u _
      have hx0 : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
      have hd : HasDerivAt (fun w : ℝ ↦ (Real.sin x ^ n / x ^ (r + 1)) * Real.exp (-w * x))
          ((Real.sin x ^ n / x ^ (r + 1)) * (Real.exp (-u * x) * (-1 * x))) u := by
        simpa using
          (((hasDerivAt_id u).neg.mul_const x).exp).const_mul (Real.sin x ^ n / x ^ (r + 1))
      convert hd using 1; rw [pow_succ]; field_simp [hx0])
  rw [← MeasureTheory.integral_neg]; exact hdom.2
private lemma iteratedDeriv_laplaceSincPow_aux {n m : ℕ} (hmn : m ≤ n) :
    ∀ j ≤ m, ∀ k ∈ Set.Ioi (0 : ℝ), iteratedDeriv j (laplaceSincPow n m) k = (-1 : ℝ) ^ j *
      ∫ x in Set.Ioi (0 : ℝ), (Real.sin x ^ n / x ^ (m - j)) * Real.exp (-k * x) := by
  intro j; induction j with
  | zero => intro _ k _; simp [laplaceSincPow]
  | succ j ih =>
    intro hjm k hk; have heq : Set.EqOn (iteratedDeriv j (laplaceSincPow n m))
        (fun u ↦ (-1 : ℝ) ^ j *
          ∫ x in Set.Ioi (0 : ℝ), (Real.sin x ^ n / x ^ (m - j)) * Real.exp (-u * x))
        (Set.Ioi 0) := fun u hu ↦ ih (Nat.le_of_succ_le hjm) u hu
    rw [iteratedDeriv_succ, (heq.eventuallyEq_of_mem (Ioi_mem_nhds hk)).deriv_eq]
    have hsub : m - j = (m - (j + 1)) + 1 := by omega
    have hd := (hasDerivAt_integral_sin_pow_div_pow_mul_exp (n := n) (r := m - (j + 1))
      (by omega) hk).const_mul ((-1 : ℝ) ^ j)
    rw [hsub, hd.deriv, pow_succ]; ring
private lemma hasDerivAt_iteratedDeriv_laplaceSincPow {n m : ℕ} (hmn : m ≤ n) {j : ℕ}
    (hjm : j < m) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (iteratedDeriv j (laplaceSincPow n m))
      (iteratedDeriv (j + 1) (laplaceSincPow n m) k) k := by
  have hsub : m - j = (m - (j + 1)) + 1 := by omega
  have hd := (hasDerivAt_integral_sin_pow_div_pow_mul_exp (n := n) (r := m - (j + 1))
    (by omega) hk).const_mul ((-1 : ℝ) ^ j)
  rw [← hsub] at hd; have heq : (fun u ↦ (-1 : ℝ) ^ j *
      ∫ x in Set.Ioi (0 : ℝ), (Real.sin x ^ n / x ^ (m - j)) * Real.exp (-u * x)) =ᶠ[𝓝 k]
      iteratedDeriv j (laplaceSincPow n m) := by
    filter_upwards [Ioi_mem_nhds hk] with u hu
    exact (iteratedDeriv_laplaceSincPow_aux hmn j (Nat.le_of_lt hjm) u hu).symm
  have hd' := hd.congr_of_eventuallyEq heq.symm; rw [iteratedDeriv_succ, hd'.deriv]; exact hd'

/-- The `m`-th derivative of `laplaceSincPow n m` at `k > 0` (Appendix A, Eq. (A2)). -/
theorem iteratedDeriv_laplaceSincPow_eq_integral {n m : ℕ} (hmn : m ≤ n) {k : ℝ} (hk : 0 < k) :
    iteratedDeriv m (laplaceSincPow n m) k =
      (-1 : ℝ) ^ m * ∫ x in Set.Ioi (0 : ℝ), Real.sin x ^ n * Real.exp (-k * x) := by
  rw [iteratedDeriv_laplaceSincPow_aux hmn m le_rfl k hk, Nat.sub_self]; simp

/-- Closed-form sum for the `m`-th derivative of `laplaceSincPow n m` at `k > 0`
(Appendix A, Eq. (A2)). -/
theorem iteratedDeriv_laplaceSincPow_eq_sum {n m : ℕ} (hmn : m ≤ n) {k : ℝ} (hk : 0 < k) :
    ((iteratedDeriv m (laplaceSincPow n m) k : ℝ) : ℂ) =
      ((-1 : ℂ) ^ m / (2 * Complex.I) ^ n) *
        ∑ l ∈ Finset.range (n + 1), (-1 : ℂ) ^ l * (n.choose l : ℂ) /
          ((k : ℂ) + Complex.I * ((2 * (l : ℤ) - (n : ℤ) : ℤ) : ℂ)) := by
  rw [iteratedDeriv_laplaceSincPow_eq_integral hmn hk]; push_cast; rw [div_eq_mul_inv, mul_assoc]
  congr 1; have hcast : ((∫ x in Set.Ioi (0 : ℝ), Real.sin x ^ n * Real.exp (-k * x) : ℝ) : ℂ) =
      ∫ x in Set.Ioi (0 : ℝ), (Complex.sin (x : ℂ)) ^ n * Complex.exp (-(k : ℂ) * (x : ℂ)) := by
    have hint0 : IntegrableOn (fun x : ℝ ↦ Real.sin x ^ n * Real.exp (-k * x)) (Set.Ioi 0) := by
      simpa using integrableOn_Ioi_sin_pow_div_pow_mul_exp (Nat.zero_le n) hk
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint0]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      simp [Complex.ofRealCLM_apply, Complex.ofReal_sin, Complex.ofReal_exp]
  rw [hcast]
  have hsum : (fun x : ℝ ↦ (Complex.sin (x : ℂ)) ^ n * Complex.exp (-(k : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦ ((2 * Complex.I) ^ n)⁻¹ * ∑ l ∈ Finset.range (n + 1), binomC n l *
        Complex.exp (-((k : ℂ) + Complex.I * (freqZ n l : ℂ)) * (x : ℂ)) := by
    ext x; rw [sin_pow_eq_sum_exp, mul_assoc, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hint_sum :
      IntegrableOn (fun x : ℝ ↦ ∑ l ∈ Finset.range (n + 1),
        binomC n l * Complex.exp (-((k : ℂ) + Complex.I * (freqZ n l : ℂ)) * (x : ℂ)))
        (Set.Ioi 0) ∧
      (∫ x in Set.Ioi (0 : ℝ), ∑ l ∈ Finset.range (n + 1),
        binomC n l * Complex.exp (-((k : ℂ) + Complex.I * (freqZ n l : ℂ)) * (x : ℂ))) =
      ∑ l ∈ Finset.range (n + 1), ∫ x in Set.Ioi (0 : ℝ),
        binomC n l * Complex.exp (-((k : ℂ) + Complex.I * (freqZ n l : ℂ)) * (x : ℂ)) := by
    induction Finset.range (n + 1) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, integrableOn_zero, MeasureTheory.integral_zero, and_self]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]; have ha_int : IntegrableOn (fun x : ℝ ↦
          binomC n a * Complex.exp (-((k : ℂ) + Complex.I * (freqZ n a : ℂ)) * (x : ℂ)))
          (Set.Ioi 0) := (integrableOn_exp_mul_complex_Ioi (by simp [hk]) 0).const_mul _
      exact ⟨ha_int.add ih.1, (MeasureTheory.integral_add ha_int ih.1).trans (by rw [ih.2])⟩
  rw [hsum, MeasureTheory.integral_const_mul, hint_sum.2]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, div_eq_mul_inv]; congr 1
  have hre : (-((k : ℂ) + Complex.I * (freqZ n l : ℂ))).re < 0 := by simp [hk]
  rw [integral_exp_mul_complex_Ioi hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]
  push_cast; ring
private lemma tendsto_finset_sum' {ι : Type} (s : Finset ι) {f : ι → ℝ → ℂ} {L : ι → ℂ}
    {F : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) F (𝓝 (L i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) F (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private def polyLogTerm (r : ℕ) (a : ℤ) (k : ℝ) : ℂ :=
  ((k : ℂ) + Complex.I * (a : ℂ)) ^ r * Complex.log ((k : ℂ) + Complex.I * (a : ℂ))
private lemma hasDerivAt_shift_ofReal (a : ℤ) (k : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (u : ℂ) + Complex.I * (a : ℂ)) 1 k := by
  simpa using (Complex.ofRealCLM.hasDerivAt (x := k)).add_const (Complex.I * (a : ℂ))
private lemma hasDerivAt_shift_pow (s : ℕ) (a : ℤ) (k : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ((u : ℂ) + Complex.I * (a : ℂ)) ^ (s + 1))
      (((s + 1 : ℕ) : ℂ) * ((k : ℂ) + Complex.I * (a : ℂ)) ^ s) k := by
  simpa [Function.comp_def] using
    (hasDerivAt_pow (s + 1) ((k : ℂ) + Complex.I * (a : ℂ))).comp k (hasDerivAt_shift_ofReal a k)
private lemma hasDerivAt_polyLogTerm_zero (a : ℤ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (polyLogTerm 0 a) (((k : ℂ) + Complex.I * (a : ℂ))⁻¹) k := by
  have hslit : (k : ℂ) + Complex.I * (a : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hk]))
  have hd := (hasDerivAt_shift_ofReal a k).clog_real hslit
  rw [one_div] at hd; convert hd using 1; ext u; simp [polyLogTerm]
private lemma hasDerivAt_polyLogTerm_succ (r : ℕ) (a : ℤ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (polyLogTerm (r + 1) a)
      (((r + 1 : ℕ) : ℂ) * polyLogTerm r a k + ((k : ℂ) + Complex.I * (a : ℂ)) ^ r) k := by
  have hslit : (k : ℂ) + Complex.I * (a : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hk]))
  have hne : (k : ℂ) + Complex.I * (a : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hprod := (hasDerivAt_shift_pow r a k).mul ((hasDerivAt_shift_ofReal a k).clog_real hslit)
  rw [one_div] at hprod; exact hprod.congr_deriv (by dsimp [polyLogTerm]; rw [pow_succ]; field_simp)
private lemma contDiffAt_polyLogTerm (n r : ℕ) (a : ℤ) {k : ℝ} (hk : 0 < k) :
    ContDiffAt ℝ n (polyLogTerm r a) k := by
  have h1 : ContDiffAt ℝ n (fun u : ℝ ↦ (u : ℂ) + Complex.I * (a : ℂ)) k :=
    (Complex.ofRealCLM.contDiff.contDiffAt).add contDiffAt_const
  have hslit : (k : ℂ) + Complex.I * (a : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hk]))
  have hlog : ContDiffAt ℝ n Complex.log ((k : ℂ) + Complex.I * (a : ℂ)) := by
    intro m hm; obtain ⟨u, hu, p, hp⟩ := (Complex.contDiffAt_log hslit (n := n)) m hm
    exact ⟨u, hu, fun x ↦ (p x).restrictScalars ℝ, hp.restrictScalars (𝕜 := ℝ)⟩
  have h2 := hlog.comp k h1; exact (h1.pow r).mul h2
private lemma iteratedDeriv_polyLogTerm_eq (r : ℕ) :
    ∀ j ≤ r, ∃ c : ℂ, ∀ (a : ℤ) {k : ℝ}, 0 < k → iteratedDeriv j (polyLogTerm r a) k =
      ((r.descFactorial j : ℂ) * polyLogTerm (r - j) a k) +
        c * ((k : ℂ) + Complex.I * (a : ℂ)) ^ (r - j) := by
  intro j; induction j with
  | zero => intro _; exact ⟨0, fun a k _ ↦ by simp⟩
  | succ j ih =>
    intro hjr; obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hjr)
    have hsub : r - j = (r - (j + 1)) + 1 := by omega
    refine ⟨(r.descFactorial j : ℂ) + c * (((r - j : ℕ) : ℂ)), fun a k hk ↦ ?_⟩
    have heq : Set.EqOn (iteratedDeriv j (polyLogTerm r a))
        (fun u ↦ (r.descFactorial j : ℂ) * polyLogTerm (r - j) a u +
          c * ((u : ℂ) + Complex.I * (a : ℂ)) ^ (r - j)) (Set.Ioi 0) := fun u hu ↦ hc a hu
    rw [iteratedDeriv_succ, (heq.eventuallyEq_of_mem (Ioi_mem_nhds hk)).deriv_eq, hsub]
    have hd1 := (hasDerivAt_polyLogTerm_succ (r - (j + 1)) a hk).const_mul (r.descFactorial j : ℂ)
    have hd2 := (hasDerivAt_shift_pow (r - (j + 1)) a k).const_mul c
    convert (hd1.add hd2).deriv using 1; rw [Nat.descFactorial_succ, hsub]; push_cast; ring
private lemma sum_choose_mul_freq_pow_eq_zero {n r : ℕ} (hrn : r < n) (z : ℂ) :
    ∑ l ∈ Finset.range (n + 1), binomC n l * (z + Complex.I * (freqZ n l : ℂ)) ^ r = 0 := by
  simp_rw [fun l : ℕ ↦ show z + Complex.I * (freqZ n l : ℂ) =
    (z - Complex.I * (n : ℂ)) + (l : ℂ) * (2 * Complex.I) by push_cast; ring]
  exact sum_choose_mul_pow_eq_zero hrn (z - Complex.I * (n : ℂ)) (2 * Complex.I)
private def laplaceClosedForm (n m : ℕ) (k : ℝ) : ℂ :=
  laplacePref n m * ∑ l ∈ Finset.range (n + 1), binomC n l * polyLogTerm (m - 1) (freqZ n l) k
private lemma iteratedDeriv_laplaceClosedForm_lt {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {j : ℕ} (hjm : j ≤ m - 1) {k : ℝ} (hk : 0 < k) :
    iteratedDeriv j (laplaceClosedForm n m) k = laplacePref n m * ((m - 1).descFactorial j : ℂ) *
      ∑ l ∈ Finset.range (n + 1), binomC n l * polyLogTerm (m - 1 - j) (freqZ n l) k := by
  obtain ⟨c, hc⟩ := iteratedDeriv_polyLogTerm_eq (m - 1) j hjm
  let w (l : ℕ) : ℂ := laplacePref n m * binomC n l; have heq : laplaceClosedForm n m =
      ∑ l ∈ Finset.range (n + 1), fun u ↦ w l * polyLogTerm (m - 1) (freqZ n l) u := by
    ext u; dsimp only [laplaceClosedForm, w]
    rw [Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hdiff : ∀ l ∈ Finset.range (n + 1),
      ContDiffAt ℝ j (fun u ↦ w l * polyLogTerm (m - 1) (freqZ n l) u) k :=
    fun l _ ↦ contDiffAt_const.mul (contDiffAt_polyLogTerm j (m - 1) _ hk)
  rw [heq, iteratedDeriv_sum hdiff]
  simp_rw [iteratedDeriv_const_mul (hf := contDiffAt_polyLogTerm j (m - 1) _ hk)]
  have hvan : ∑ l ∈ Finset.range (n + 1),
      w l * (c * ((k : ℂ) + Complex.I * (freqZ n l : ℂ)) ^ (m - 1 - j)) = 0 := by
    have hsum0 := sum_choose_mul_freq_pow_eq_zero (by omega : m - 1 - j < n) (k : ℂ)
    rw [← mul_zero (laplacePref n m * c), ← hsum0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by dsimp [w]; ring
  rw [← add_zero (laplacePref n m * ((m - 1).descFactorial j : ℂ) * _), ← hvan,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hc _ hk, mul_add]; dsimp [w]; ring
private lemma hasDerivAt_iteratedDeriv_laplaceClosedForm {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {j : ℕ} (hjm : j ≤ m - 1) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (iteratedDeriv j (laplaceClosedForm n m))
      (iteratedDeriv (j + 1) (laplaceClosedForm n m) k) k := by
  have heq : (fun u ↦ laplacePref n m * ((m - 1).descFactorial j : ℂ) *
      ∑ l ∈ Finset.range (n + 1), binomC n l * polyLogTerm (m - 1 - j) (freqZ n l) u) =ᶠ[𝓝 k]
      iteratedDeriv j (laplaceClosedForm n m) := by
    filter_upwards [Ioi_mem_nhds hk] with u hu
    exact (iteratedDeriv_laplaceClosedForm_lt hm hmn hjm hu).symm
  rcases eq_or_lt_of_le hjm with rfl | hlt
  · simp only [Nat.sub_self] at heq
    have hd := (HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun l _ ↦
      (hasDerivAt_polyLogTerm_zero (freqZ n l) hk).const_mul (binomC n l)).const_mul
      (laplacePref n m * ((m - 1).descFactorial (m - 1) : ℂ))
    have hd' := hd.congr_of_eventuallyEq heq.symm; rw [iteratedDeriv_succ, hd'.deriv]; exact hd'
  · have hsub : m - 1 - j = (m - 1 - (j + 1)) + 1 := by omega
    have hd_sum : HasDerivAt
        (fun u : ℝ ↦
          ∑ l ∈ Finset.range (n + 1), binomC n l * polyLogTerm (m - 1 - j) (freqZ n l) u)
        (∑ l ∈ Finset.range (n + 1), binomC n l *
          ((((m - 1 - (j + 1) + 1 : ℕ) : ℂ) * polyLogTerm (m - 1 - (j + 1)) (freqZ n l) k) +
            ((k : ℂ) + Complex.I * (freqZ n l : ℂ)) ^ (m - 1 - (j + 1)))) k :=
      HasDerivAt.fun_sum fun l _ ↦ by
        rw [hsub]; exact (hasDerivAt_polyLogTerm_succ (m - 1 - (j + 1)) (freqZ n l) hk).const_mul _
    have hd' := (hd_sum.const_mul _).congr_of_eventuallyEq heq.symm
    rw [iteratedDeriv_succ, hd'.deriv]; exact hd'
private lemma iteratedDeriv_laplaceClosedForm_eq {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {k : ℝ}
    (hk : 0 < k) :
    iteratedDeriv m (laplaceClosedForm n m) k =
      ((iteratedDeriv m (laplaceSincPow n m) k : ℝ) : ℂ) := by
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm; conv_lhs => arg 1; rw [hm_eq]
  have heq : (fun u ↦ laplacePref n m * ((m - 1).descFactorial (m - 1) : ℂ) *
      ∑ l ∈ Finset.range (n + 1), binomC n l * polyLogTerm 0 (freqZ n l) u) =ᶠ[𝓝 k]
      iteratedDeriv (m - 1) (laplaceClosedForm n m) := by
    filter_upwards [Ioi_mem_nhds hk] with u hu
    simpa only [Nat.sub_self] using (iteratedDeriv_laplaceClosedForm_lt hm hmn le_rfl hu).symm
  have hd0 := ((HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun l _ ↦
    (hasDerivAt_polyLogTerm_zero (freqZ n l) hk).const_mul (binomC n l)).const_mul
    (laplacePref n m * ((m - 1).descFactorial (m - 1) : ℂ))).congr_of_eventuallyEq heq.symm
  rw [iteratedDeriv_succ, hd0.deriv, Nat.descFactorial_self,
    iteratedDeriv_laplaceSincPow_eq_sum hmn hk]
  have hfac : (Nat.factorial (m - 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hI2 : (2 * Complex.I) ^ n ≠ 0 :=
    pow_ne_zero n (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  field_simp [hfac, hI2]
private lemma tendsto_sum_polyLogTerm_atTop {n r : ℕ} (hrn : r < n) :
    Tendsto (fun k : ℝ ↦ ∑ l ∈ Finset.range (n + 1),
      binomC n l * polyLogTerm r (freqZ n l) k) atTop (𝓝 0) := by
  let a (l : ℕ) : ℂ := Complex.I * (freqZ n l : ℂ); let M : ℝ := 2 * (n : ℝ) + 1
  have hM : 0 < M := by positivity
  have ha_le : ∀ l ∈ Finset.range (n + 1), ‖a l‖ ≤ M := by
    intro l hl
    have hln : (l : ℝ) ≤ n := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    dsimp only [a, M]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]; push_cast
    rw [abs_le]; constructor <;> linarith
  have hvan_const : ∀ (k : ℝ) (C : ℂ),
      ∑ l ∈ Finset.range (n + 1), binomC n l * (((k : ℂ) + a l) ^ r * C) = 0 := by
    intro k C; rw [← zero_mul C, ← sum_choose_mul_freq_pow_eq_zero hrn (k : ℂ), Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  let cTerm (j q : ℕ) (k : ℝ) : ℂ :=
    (r.choose q : ℂ) * (k : ℂ) ^ (r - q) * (-1 : ℂ) ^ (j + 1) / ((k : ℂ) ^ j * (j : ℂ))
  let remSum (k : ℝ) : ℂ := ∑ l ∈ Finset.range (n + 1), binomC n l * (((k : ℂ) + a l) ^ r *
    (Complex.log (1 + a l / (k : ℂ)) - Complex.logTaylor (r + 1) (a l / (k : ℂ))))
  let tailSum (k : ℝ) : ℂ := ∑ j ∈ Finset.range (r + 1), ∑ q ∈ Finset.range (r + 1),
    if q + j ≤ r then 0 else ∑ l ∈ Finset.range (n + 1), binomC n l * (cTerm j q k * a l ^ (q + j))
  have hdecomp : ∀ᶠ k : ℝ in atTop,
      ∑ l ∈ Finset.range (n + 1), binomC n l * polyLogTerm r (freqZ n l) k =
        remSum k + tailSum k := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    have hlog_split : ∀ l : ℕ,
        Complex.log ((k : ℂ) + a l) = (Real.log k : ℂ) + Complex.log (1 + a l / (k : ℂ)) := by
      intro l; have h1 : 1 + a l / (k : ℂ) ≠ 0 := by
        intro h0; have hre := congrArg Complex.re h0; simp [a] at hre
      rw [← Complex.log_ofReal_mul hk h1]; congr 1; field_simp [hk0]
    have h1 : ∑ l ∈ Finset.range (n + 1), binomC n l * polyLogTerm r (freqZ n l) k =
        ∑ l ∈ Finset.range (n + 1), binomC n l *
          (((k : ℂ) + a l) ^ r * Complex.log (1 + a l / (k : ℂ))) := by
      conv_rhs => rw [← zero_add (∑ l ∈ Finset.range (n + 1), _), ← hvan_const k (Real.log k : ℂ),
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by
        simp only [polyLogTerm]; rw [hlog_split l]; dsimp only [a]; ring
    have h2 : ∑ l ∈ Finset.range (n + 1), binomC n l *
        (((k : ℂ) + a l) ^ r * Complex.logTaylor (r + 1) (a l / (k : ℂ))) = tailSum k := by
      simp only [Complex.logTaylor, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; have hbin : ∀ l : ℕ,
          ((k : ℂ) + a l) ^ r * ((-1 : ℂ) ^ (j + 1) * (a l / (k : ℂ)) ^ j / (j : ℂ)) =
          ∑ q ∈ Finset.range (r + 1), cTerm j q k * a l ^ (q + j) := by
        intro l; rw [add_comm (k : ℂ), add_pow]; simp_rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ ↦ by dsimp only [cTerm]; rw [div_pow, pow_add]; ring
      simp_rw [hbin, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      split_ifs with hqj
      · have hsum0 := sum_choose_mul_freq_pow_eq_zero (Nat.lt_of_le_of_lt hqj hrn) 0
        simp only [zero_add] at hsum0; rw [← mul_zero (cTerm j q k), ← hsum0, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      · rfl
    rw [h1, ← h2]; simp only [remSum, mul_sub, Finset.sum_sub_distrib]; abel
  have hrem_tendsto : Tendsto remSum atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let C₀ : ℝ := (∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ)) *
      ((2 : ℝ) ^ (r + 1) * M ^ (r + 1) / ((r : ℝ) + 1))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using tendsto_inv_atTop_zero.const_mul C₀)
    filter_upwards [eventually_ge_atTop (2 * M)] with k hk
    have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) hk
    refine (norm_sum_le _ _).trans ?_; rw [show C₀ * k⁻¹ = ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℝ) * ((2 : ℝ) ^ (r + 1) * M ^ (r + 1) / ((r : ℝ) + 1)) * k⁻¹ by
      dsimp only [C₀]; rw [← Finset.sum_mul, ← Finset.sum_mul]]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hz_norm : ‖a l / (k : ℂ)‖ ≤ M / k := by
      rw [norm_div, Complex.norm_of_nonneg hk_pos.le]
      exact div_le_div_of_nonneg_right (ha_le l hl) hk_pos.le
    have hhalf : M / k ≤ 1 / 2 := by rw [div_le_div_iff₀ hk_pos two_pos]; linarith
    have hz_lt1 : ‖a l / (k : ℂ)‖ < 1 := lt_of_le_of_lt (hz_norm.trans hhalf) (by norm_num)
    have hinv_le : (1 - ‖a l / (k : ℂ)‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    have hlog_b := (Complex.norm_log_sub_logTaylor_le r hz_lt1).trans
      (by gcongr : ‖a l / (k : ℂ)‖ ^ (r + 1) * (1 - ‖a l / (k : ℂ)‖)⁻¹ / ((r : ℝ) + 1) ≤
        (M / k) ^ (r + 1) * 2 / ((r : ℝ) + 1))
    have hw_b : ‖((k : ℂ) + a l) ^ r‖ ≤ (2 * k) ^ r := by
      rw [norm_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ r; have hka := ha_le l hl
      calc ‖(k : ℂ) + a l‖ ≤ ‖(k : ℂ)‖ + ‖a l‖ := norm_add_le _ _
        _ ≤ 2 * k := by rw [Complex.norm_of_nonneg hk_pos.le]; linarith
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    calc (n.choose l : ℝ) * (‖((k : ℂ) + a l) ^ r‖ *
          ‖Complex.log (1 + a l / (k : ℂ)) - Complex.logTaylor (r + 1) (a l / (k : ℂ))‖)
        ≤ (n.choose l : ℝ) * ((2 * k) ^ r * ((M / k) ^ (r + 1) * 2 / ((r : ℝ) + 1))) := by gcongr
      _ = (n.choose l : ℝ) * ((2 : ℝ) ^ (r + 1) * M ^ (r + 1) / ((r : ℝ) + 1)) * k⁻¹ := by
          rw [mul_pow, div_pow, pow_succ k r]; field_simp [hk_pos.ne']; ring
  have htail_tendsto : Tendsto tailSum atTop (𝓝 0) := by
    have h0 : (0 : ℂ) = ∑ _ ∈ Finset.range (r + 1), ∑ _ ∈ Finset.range (r + 1), (0 : ℂ) := by simp
    rw [h0]; refine tendsto_finset_sum' _ fun j _ ↦ tendsto_finset_sum' _ fun q hq ↦ ?_
    have hqr : q ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    split_ifs with hqj
    · exact tendsto_const_nhds
    · have hgt : r < q + j := Nat.not_le.mp hqj
      have hinv : Tendsto (fun k : ℝ ↦ ((k : ℂ) ^ (q + j - r))⁻¹) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp_rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact ((tendsto_pow_atTop (by omega : q + j - r ≠ 0)).comp
          (tendsto_abs_atTop_atTop.comp tendsto_id)).inv_tendsto_atTop
      have htail_eq : ∀ᶠ k : ℝ in atTop,
          (∑ l ∈ Finset.range (n + 1), binomC n l * (cTerm j q k * a l ^ (q + j))) =
            (∑ l ∈ Finset.range (n + 1),
              binomC n l * ((r.choose q : ℂ) * (-1 : ℂ) ^ (j + 1) / (j : ℂ) * a l ^ (q + j))) *
              ((k : ℂ) ^ (q + j - r))⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
        have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_; dsimp only [cTerm]
        rw [show (k : ℂ) ^ j = (k : ℂ) ^ (r - q) * (k : ℂ) ^ (q + j - r) by
          rw [← pow_add]; congr 1; omega]; field_simp [hk0]
      simpa using (hinv.const_mul _).congr' (htail_eq.mono fun _ h ↦ h.symm)
  refine Tendsto.congr' (by filter_upwards [hdecomp] with k hk using hk.symm) ?_
  simpa using hrem_tendsto.add htail_tendsto
private lemma tendsto_iteratedDeriv_laplaceSincPow_atTop {n m : ℕ} (hmn : m ≤ n) {j : ℕ}
    (hjm : j ≤ m) :
    Tendsto (fun k : ℝ ↦ ((iteratedDeriv j (laplaceSincPow n m) k : ℝ) : ℂ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]; have hbound : ∀ᶠ k : ℝ in atTop,
      ‖((iteratedDeriv j (laplaceSincPow n m) k : ℝ) : ℂ)‖ ≤ k⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk; have hsub_le : m - j ≤ n := by omega
    rw [Complex.norm_real, Real.norm_eq_abs, iteratedDeriv_laplaceSincPow_aux hmn j hjm k hk,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← Real.norm_eq_abs]
    calc ‖∫ x in Set.Ioi (0 : ℝ), (Real.sin x ^ n / x ^ (m - j)) * Real.exp (-k * x)‖
        ≤ ∫ x in Set.Ioi (0 : ℝ), ‖(Real.sin x ^ n / x ^ (m - j)) * Real.exp (-k * x)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-k * x) := by
          refine setIntegral_mono_on (integrableOn_Ioi_sin_pow_div_pow_mul_exp hsub_le hk).norm
            (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) 0) measurableSet_Ioi fun x hx ↦ ?_
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (norm_sin_pow_div_pow_le_one hsub_le hx)
      _ = k⁻¹ := by rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hk) 0]; simp [neg_div, inv_neg]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound tendsto_inv_atTop_zero
private lemma tendsto_iteratedDeriv_laplaceClosedForm_atTop {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {j : ℕ} (hjm : j ≤ m - 1) :
    Tendsto (iteratedDeriv j (laplaceClosedForm n m)) atTop (𝓝 0) := by
  have heq : ∀ᶠ k : ℝ in atTop, iteratedDeriv j (laplaceClosedForm n m) k =
      ((-1 : ℂ) ^ m / ((2 * Complex.I) ^ n * (Nat.factorial (m - 1) : ℂ))) *
        ((m - 1).descFactorial j : ℂ) *
        ∑ l ∈ Finset.range (n + 1), binomC n l * polyLogTerm (m - 1 - j) (freqZ n l) k := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    exact iteratedDeriv_laplaceClosedForm_lt hm hmn hjm hk
  refine Tendsto.congr' (by filter_upwards [heq] with k hk using hk.symm) ?_
  simpa using (tendsto_sum_polyLogTerm_atTop (by omega : m - 1 - j < n)).const_mul _

/-- Closed logarithmic sum representation of `laplaceSincPow n m k` for `k > 0` and `1 ≤ m ≤ n`
(Appendix A, Eqs. (A3)–(A5)). -/
theorem laplaceSincPow_eq_sum_log {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {k : ℝ} (hk : 0 < k) :
    ((laplaceSincPow n m k : ℝ) : ℂ) =
      ((-1 : ℂ) ^ m / ((2 * Complex.I) ^ n * (Nat.factorial (m - 1) : ℂ))) *
        ∑ l ∈ Finset.range (n + 1), (-1 : ℂ) ^ l * (n.choose l : ℂ) *
          ((k : ℂ) + Complex.I * ((2 * (l : ℤ) - (n : ℤ) : ℤ) : ℂ)) ^ (m - 1) *
          Complex.log ((k : ℂ) + Complex.I * ((2 * (l : ℤ) - (n : ℤ) : ℤ) : ℂ)) := by
  let g (j : ℕ) (u : ℝ) : ℂ :=
    ((iteratedDeriv j (laplaceSincPow n m) u : ℝ) : ℂ) - iteratedDeriv j (laplaceClosedForm n m) u
  have hdown : ∀ d ≤ m, ∀ u ∈ Set.Ioi (0 : ℝ), g (m - d) u = 0 := by
    intro d; induction d with
    | zero => intro _ u hu; simp [g, iteratedDeriv_laplaceClosedForm_eq hm hmn hu]
    | succ d ih =>
      intro hdm u hu; have hsucc : m - d = (m - (d + 1)) + 1 := by omega
      have hlt : m - (d + 1) ≤ m - 1 := by omega
      have hderiv_zero : ∀ v ∈ Set.Ioi (0 : ℝ), HasDerivAt (g (m - (d + 1))) 0 v := by
        intro v hv; have hd1 := (hasDerivAt_iteratedDeriv_laplaceSincPow hmn
          (by omega : m - (d + 1) < m) hv).ofReal_comp
        have hd2 := hasDerivAt_iteratedDeriv_laplaceClosedForm hm hmn hlt hv
        have hzero : g ((m - (d + 1)) + 1) v = 0 := by
          rw [← hsucc]; exact ih (Nat.le_of_succ_le hdm) v hv
        convert hd1.sub hd2 using 1; simp [g, hzero]
      have hconst : ∀ v ∈ Set.Ioi (0 : ℝ), g (m - (d + 1)) v = g (m - (d + 1)) u :=
        fun v hv ↦ isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
          (fun w hw ↦ (hderiv_zero w hw).differentiableAt.differentiableWithinAt)
          (fun w hw ↦ (hderiv_zero w hw).deriv) hv hu
      have ht_const : Tendsto (g (m - (d + 1))) atTop (𝓝 (g (m - (d + 1)) u)) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv; exact (hconst v hv).symm)
      have ht_zero : Tendsto (g (m - (d + 1))) atTop (𝓝 0) := by
        have h1 := tendsto_iteratedDeriv_laplaceSincPow_atTop hmn (by omega : m - (d + 1) ≤ m)
        have h2 := tendsto_iteratedDeriv_laplaceClosedForm_atTop hm hmn hlt
        simpa only [g, sub_self] using h1.sub h2
      exact tendsto_nhds_unique ht_const ht_zero
  have h0 := hdown m le_rfl k hk; simp only [g, Nat.sub_self, iteratedDeriv_zero, sub_eq_zero] at h0
  rw [h0]; simp only [laplaceClosedForm, polyLogTerm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-! ### Half-line sinc-power integrals (Eqs. (54), (60)–(61), and Eqs. (A6)–(A8)) -/
private def halfLineComplexLimit (n m : ℕ) : ℂ :=
  (Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) / ((2 : ℂ) ^ n * (Nat.factorial (m - 1) : ℂ))) *
    ∑ l ∈ nonZeroFreqs n,
      (-1 : ℂ) ^ l * (n.choose l : ℂ) * (((n : ℤ) - 2 * (l : ℤ) : ℤ) : ℂ) ^ (m - 1) *
      Complex.log (Complex.I * ((2 * (l : ℤ) - (n : ℤ) : ℤ) : ℂ))
private lemma tendsto_laplaceSincPow_nhdsGT_zero {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hm_odd : 2 ≤ m ∨ Odd n) :
    Tendsto (fun k : ℝ ↦ ((laplaceSincPow n m k : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (halfLineComplexLimit n m)) := by
  have heq : ∀ᶠ k : ℝ in 𝓝[>] 0, ((laplaceSincPow n m k : ℝ) : ℂ) = laplaceClosedForm n m k := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [laplaceSincPow_eq_sum_log hm hmn hk]
    simp only [laplaceClosedForm, polyLogTerm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  refine Tendsto.congr' (by filter_upwards [heq] with k hk using hk.symm) ?_
  have hsplit : ∀ k : ℝ, laplaceClosedForm n m k = laplacePref n m *
      ((∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ ↦ 2 * (l : ℤ) = (n : ℤ)),
          binomC n l * polyLogTerm (m - 1) (freqZ n l) k) +
        ∑ l ∈ nonZeroFreqs n, binomC n l * polyLogTerm (m - 1) (freqZ n l) k) := fun k ↦ by
    dsimp only [laplaceClosedForm, nonZeroFreqs]; rw [Finset.sum_filter_add_sum_filter_not]
  refine Tendsto.congr' (Eventually.of_forall fun k ↦ (hsplit k).symm) ?_
  have hzero_part : Tendsto (fun k : ℝ ↦
      ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ ↦ 2 * (l : ℤ) = (n : ℤ)),
        binomC n l * polyLogTerm (m - 1) (freqZ n l) k) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (0 : ℂ) =
        ∑ _ ∈ (Finset.range (n + 1)).filter (fun l : ℕ ↦ 2 * (l : ℤ) = (n : ℤ)), (0 : ℂ) := by simp
    rw [h0]; refine tendsto_finset_sum' _ fun l hl ↦ ?_
    have h2l : 2 * (l : ℤ) = (n : ℤ) := (Finset.mem_filter.mp hl).2
    have hm2 : 2 ≤ m := by
      rcases hm_odd with hm2 | ⟨r, hr⟩
      · exact hm2
      · omega
    have hterm : ∀ᶠ k : ℝ in 𝓝[>] 0,
        binomC n l * polyLogTerm (m - 1) (freqZ n l) k =
          binomC n l * ((k : ℂ) ^ (m - 2) * (((k * Real.log k : ℝ)) : ℂ)) := by
      filter_upwards [self_mem_nhdsWithin] with k hk
      simp only [polyLogTerm, show freqZ n l = 0 by dsimp only [freqZ]; omega, Int.cast_zero,
        mul_zero, add_zero, show m - 1 = (m - 2) + 1 by omega, pow_succ]
      rw [Complex.ofReal_mul, Complex.ofReal_log (Set.mem_Ioi.mp hk).le]; ring
    refine Tendsto.congr' (by filter_upwards [hterm] with k hk using hk.symm) ?_
    have hmul_log : Tendsto (fun k : ℝ ↦ ((k * Real.log k : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun k : ℝ ↦ k * Real.log k) (𝓝[>] 0) (𝓝 0) := by
        simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h0
    have hpow : Tendsto (fun k : ℝ ↦ (k : ℂ) ^ (m - 2)) (𝓝[>] 0) (𝓝 ((0 : ℂ) ^ (m - 2))) :=
      ((Complex.continuous_ofReal.pow (m - 2)).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (hpow.mul hmul_log).const_mul _
  have hnonzero_part : Tendsto (fun k : ℝ ↦
      ∑ l ∈ nonZeroFreqs n, binomC n l * polyLogTerm (m - 1) (freqZ n l) k) (𝓝[>] 0)
      (𝓝 (∑ l ∈ nonZeroFreqs n, binomC n l *
        ((Complex.I * (freqZ n l : ℂ)) ^ (m - 1) *
          Complex.log (Complex.I * (freqZ n l : ℂ))))) := by
    refine tendsto_finset_sum' _ fun l hl ↦ ?_
    have hne : 2 * (l : ℤ) ≠ (n : ℤ) := (Finset.mem_filter.mp hl).2
    have hslit : Complex.I * (freqZ n l : ℂ) ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
        Complex.intCast_im, zero_mul, one_mul, zero_add]
      exact Int.cast_ne_zero.mpr (by dsimp only [freqZ]; omega)
    have h1 : ContinuousAt (fun u : ℝ ↦ (u : ℂ) + Complex.I * (freqZ n l : ℂ)) 0 :=
      Complex.continuous_ofReal.continuousAt.add continuousAt_const
    have hcont : ContinuousAt (polyLogTerm (m - 1) (freqZ n l)) 0 := (h1.pow (m - 1)).mul
      ((Complex.contDiffAt_log (by simpa using hslit) (n := 0) :
        ContDiffAt ℂ 0 Complex.log _).continuousAt.comp h1)
    simpa [polyLogTerm] using (hcont.tendsto.mono_left nhdsWithin_le_nhds).const_mul (binomC n l)
  have hlim := (hzero_part.add hnonzero_part).const_mul (laplacePref n m)
  rw [zero_add] at hlim; convert hlim using 1; congr 1
  dsimp only [halfLineComplexLimit, laplacePref, binomC, freqZ]; rw [Finset.mul_sum, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun l _ ↦ ?_).symm
  have hneg_pow : (((n : ℤ) - 2 * (l : ℤ) : ℤ) : ℂ) ^ (m - 1) =
      (-1 : ℂ) ^ (m - 1) * (((2 * (l : ℤ) - (n : ℤ) : ℤ) : ℂ)) ^ (m - 1) := by
    rw [show (((n : ℤ) - 2 * (l : ℤ) : ℤ) : ℂ) =
      (-1 : ℂ) * (((2 * (l : ℤ) - (n : ℤ) : ℤ) : ℂ)) by push_cast; ring, mul_pow]
  have hsign_pow : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (m - 1) = Complex.I ^ 2 := by
    rw [← pow_add, show m + (m - 1) = 2 * (m - 1) + 1 by omega, pow_add, pow_mul]
    norm_num [Complex.I_sq]
  have hI_pow : Complex.I ^ 2 * Complex.I ^ (m - 1) / (2 * Complex.I) ^ n =
      Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) / (2 : ℂ) ^ n := by
    rw [mul_pow, ← pow_add, ← zpow_natCast Complex.I (2 + (m - 1)), ← zpow_natCast Complex.I n]
    field_simp [Complex.I_ne_zero]; rw [← zpow_add₀ Complex.I_ne_zero]; congr 1; omega
  have hsq : ((-1 : ℂ) ^ (m - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hfac : (Nat.factorial (m - 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hI2 : (2 * Complex.I) ^ n ≠ 0 :=
    pow_ne_zero n (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  rw [mul_pow Complex.I (((2 * (l : ℤ) - (n : ℤ) : ℤ) : ℂ)) (m - 1), hneg_pow, ← div_div, ← div_div,
    ← hI_pow, ← hsign_pow]; field_simp [hfac, hI2]; rw [hsq, mul_one]
private lemma integrableOn_Ioi_sin_pow_div_pow {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    IntegrableOn (fun x : ℝ ↦ Real.sin x ^ n / x ^ m) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.sin x ^ n / x ^ m)
      (volume.restrict (Set.Ioi 0)) := ContinuousOn.aestronglyMeasurable
    (fun x hx ↦ by fun_prop (disch := exact pow_ne_zero _ (Set.mem_Ioi.mp hx).ne'))
    measurableSet_Ioi
  have h1 : IntegrableOn (fun x : ℝ ↦ Real.sin x ^ n / x ^ m) (Set.Ioc 0 1) := by
    refine (integrableOn_const (hs := by simp) (C := (1 : ℝ))).mono'
      (hmeas.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact norm_sin_pow_div_pow_le_one hmn hx.1
  have h2 : IntegrableOn (fun x : ℝ ↦ Real.sin x ^ n / x ^ m) (Set.Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).mono'
      (hmeas.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx; have hx0 : 0 < x := zero_lt_one.trans hx1
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_pow, abs_of_pos hx0]
    have hnum : |Real.sin x| ^ n ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one x) n
    calc |Real.sin x| ^ n / x ^ m
        ≤ 1 / x ^ m := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 1 / x ^ 2 := div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_right₀ hx1.le hm)
      _ = x ^ (-2 : ℝ) := by rw [Real.rpow_neg hx0.le]; norm_num
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; exact h1.union h2
private lemma tendsto_laplaceSincPow_nhdsGT_zero_of_two_le {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    Tendsto (laplaceSincPow n m) (𝓝[>] 0)
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), Real.sin x ^ n / x ^ m)) := by
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := fun x : ℝ ↦ ‖Real.sin x ^ n / x ^ m‖) ?_ ?_
    (integrableOn_Ioi_sin_pow_div_pow hm hmn).norm ?_
  · filter_upwards [self_mem_nhdsWithin] with k _
    exact aestronglyMeasurable_sin_pow_div_pow_mul_exp n m k
  · filter_upwards [self_mem_nhdsWithin] with k hk
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hk0 : 0 < k := hk; have hx0 : 0 < x := hx
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    simpa using (((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).tendsto 0
      |>.mono_left nhdsWithin_le_nhds).const_mul (Real.sin x ^ n / x ^ m))

/-- Complex closed form for the half-line integral `∫_0^∞ sin^n x / x^m dx` when `2 ≤ m ≤ n`
(Eq. (60) and Appendix A, Eq. (A6)). -/
theorem integral_Ioi_sin_pow_div_pow_complex {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    ((∫ x in Set.Ioi (0 : ℝ), Real.sin x ^ n / x ^ m : ℝ) : ℂ) =
      (Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) / ((2 : ℂ) ^ n * (Nat.factorial (m - 1) : ℂ))) *
        ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ ↦ 2 * (l : ℤ) ≠ (n : ℤ)),
          (-1 : ℂ) ^ l * (n.choose l : ℂ) * (((n : ℤ) - 2 * (l : ℤ) : ℤ) : ℂ) ^ (m - 1) *
          Complex.log (Complex.I * ((2 * (l : ℤ) - (n : ℤ) : ℤ) : ℂ)) :=
  tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp
    (tendsto_laplaceSincPow_nhdsGT_zero_of_two_le hm hmn))
    (tendsto_laplaceSincPow_nhdsGT_zero (Nat.one_le_of_lt hm) hmn (Or.inl hm))
private lemma log_I_mul_intCast {d : ℤ} (hd : d ≠ 0) :
    Complex.log (Complex.I * (d : ℂ)) =
      (Real.log |(d : ℝ)| : ℂ) + Complex.I * ((Real.pi : ℂ) / 2) * (Int.sign d : ℂ) := by
  rcases lt_trichotomy d 0 with hneg | rfl | hpos
  · have hpos' : (0 : ℝ) < ((-d : ℤ) : ℝ) := by exact_mod_cast Int.neg_pos_of_neg hneg
    have hprod : Complex.I * (d : ℂ) = (((-d : ℤ) : ℝ) : ℂ) * (-Complex.I) := by push_cast; ring
    rw [hprod, Complex.log_ofReal_mul hpos' (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log_neg_I,
      Int.sign_eq_neg_one_of_neg hneg,
      show |(d : ℝ)| = ((-d : ℤ) : ℝ) by rw [abs_of_neg (by exact_mod_cast hneg)]; push_cast; ring]
    push_cast; ring
  · exact (hd rfl).elim
  · have hpos' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hpos
    have hprod : Complex.I * (d : ℂ) = ((d : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hprod, Complex.log_ofReal_mul hpos' Complex.I_ne_zero, Complex.log_I,
      Int.sign_eq_one_of_pos hpos, abs_of_pos hpos']; push_cast; ring
private lemma halfLineComplexLimit_split {n m : ℕ} :
    halfLineComplexLimit n m =
      (Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) / ((2 : ℂ) ^ n * (Nat.factorial (m - 1) : ℂ))) *
        (∑ l ∈ nonZeroFreqs n, ((realTerm n m l * Real.log |(2 * (l : ℝ) - (n : ℝ))| : ℝ) : ℂ)) -
      (Complex.I ^ ((m : ℤ) - (n : ℤ)) / ((2 : ℂ) ^ n * (Nat.factorial (m - 1) : ℂ))) *
        ((Real.pi : ℂ) / 2) *
        (∑ l ∈ nonZeroFreqs n, ((realTerm n m l * (Int.sign (freqZ n l) : ℝ) : ℝ) : ℂ)) := by
  dsimp only [halfLineComplexLimit]
  have hlog : ∀ l ∈ nonZeroFreqs n, Complex.log (Complex.I * (freqZ n l : ℂ)) =
      (Real.log |(2 * (l : ℝ) - (n : ℝ))| : ℂ) +
        Complex.I * ((Real.pi : ℂ) / 2) * (Int.sign (freqZ n l) : ℂ) := by
    intro l hl
    have hne : freqZ n l ≠ 0 := by have := (Finset.mem_filter.mp hl).2; dsimp only [freqZ]; omega
    simpa using log_I_mul_intCast hne
  have hsum_split :
      ∑ l ∈ nonZeroFreqs n, (-1 : ℂ) ^ l * (n.choose l : ℂ) *
        (((n : ℤ) - 2 * (l : ℤ) : ℤ) : ℂ) ^ (m - 1) *
        Complex.log (Complex.I * (freqZ n l : ℂ)) =
      (∑ l ∈ nonZeroFreqs n, ((realTerm n m l * Real.log |(2 * (l : ℝ) - (n : ℝ))| : ℝ) : ℂ)) +
      Complex.I * ((Real.pi : ℂ) / 2) *
        ∑ l ∈ nonZeroFreqs n, ((realTerm n m l * (Int.sign (freqZ n l) : ℝ) : ℝ) : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l hl ↦ by rw [hlog l hl]; dsimp only [realTerm]; push_cast; ring
  rw [hsum_split, mul_add]
  have hI_shift :
      Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) * Complex.I = -(Complex.I ^ ((m : ℤ) - (n : ℤ))) := by
    rw [zpow_add₀ Complex.I_ne_zero, zpow_one, mul_assoc, Complex.I_mul_I]; ring
  have hterm2 :
      (Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) / ((2 : ℂ) ^ n * (Nat.factorial (m - 1) : ℂ))) *
        (Complex.I * ((Real.pi : ℂ) / 2) *
          ∑ l ∈ nonZeroFreqs n, ((realTerm n m l * (Int.sign (freqZ n l) : ℝ) : ℝ) : ℂ)) =
      -(Complex.I ^ ((m : ℤ) - (n : ℤ)) / ((2 : ℂ) ^ n * (Nat.factorial (m - 1) : ℂ))) *
        ((Real.pi : ℂ) / 2) *
        ∑ l ∈ nonZeroFreqs n, ((realTerm n m l * (Int.sign (freqZ n l) : ℝ) : ℝ) : ℂ) := by
    rw [div_eq_mul_inv, ← mul_assoc, ← mul_assoc,
      mul_right_comm (Complex.I ^ ((m : ℤ) - (n : ℤ) + 1)) _ Complex.I, hI_shift]; ring
  rw [hterm2]; ring
private lemma zpow_I_neg_even (k : ℕ) : Complex.I ^ (-(2 * (k : ℤ))) = ((-1 : ℝ) ^ k : ℝ) := by
  rw [show -(2 * (k : ℤ)) = -((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    pow_mul, Complex.I_sq]; push_cast; rw [← inv_pow, inv_neg, inv_one]
private lemma zpow_I_neg_odd (k : ℕ) :
    Complex.I ^ (-(2 * (k : ℤ) + 1)) = Complex.I * (((-1 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
  rw [show -(2 * (k : ℤ) + 1) = -(2 * (k : ℤ)) + (-1 : ℤ) by ring,
    zpow_add₀ Complex.I_ne_zero, zpow_I_neg_even, zpow_neg_one, Complex.inv_I]
  push_cast; rw [pow_succ]; ring
private lemma zpow_I_neg_two_mul_sub_one (k : ℕ) :
    Complex.I ^ (-(2 * ((k : ℤ) - 1) + 1)) = Complex.I * (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
  rw [show -(2 * ((k : ℤ) - 1) + 1) = -(2 * (k : ℤ)) + 1 by ring,
    zpow_add₀ Complex.I_ne_zero, zpow_I_neg_even, zpow_one]; push_cast; ring
private lemma halfLineComplexLimit_re_even {n m : ℕ} (hmn : m ≤ n) (heven : Even (n - m)) :
    (halfLineComplexLimit n m).re =
      ((-(-1 : ℝ) ^ ((n - m) / 2) * Real.pi) /
        ((2 : ℝ) ^ (n + 1) * (Nat.factorial (m - 1) : ℝ))) *
        ∑ l ∈ nonZeroFreqs n, realTerm n m l * (Int.sign (freqZ n l) : ℝ) := by
  obtain ⟨k, hk⟩ := heven; have hmn_z : (m : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hmn
  rw [halfLineComplexLimit_split, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    show (m : ℤ) - (n : ℤ) + 1 = -(2 * ((k : ℤ) - 1) + 1) by omega,
    show (m : ℤ) - (n : ℤ) = -(2 * (k : ℤ)) by omega,
    zpow_I_neg_even, zpow_I_neg_two_mul_sub_one, show (n - m) / 2 = k by omega]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_ofNat, Complex.sub_re, Complex.mul_re, Complex.div_ofReal_re,
    Complex.div_ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, zero_div, sub_zero, zero_sub]; ring
private lemma halfLineComplexLimit_re_odd {n m : ℕ} (hmn : m ≤ n) (hodd : Odd (n - m)) :
    (halfLineComplexLimit n m).re =
      ((-1 : ℝ) ^ ((n - m) / 2) / ((2 : ℝ) ^ n * (Nat.factorial (m - 1) : ℝ))) *
        ∑ l ∈ nonZeroFreqs n, realTerm n m l * Real.log |(2 * (l : ℝ) - (n : ℝ))| := by
  obtain ⟨k, hk⟩ := hodd; have hmn_z : (m : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hmn
  rw [halfLineComplexLimit_split, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    show (m : ℤ) - (n : ℤ) + 1 = -(2 * (k : ℤ)) by omega,
    show (m : ℤ) - (n : ℤ) = -(2 * (k : ℤ) + 1) by omega,
    zpow_I_neg_even, zpow_I_neg_odd, show (n - m) / 2 = k by omega]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_ofNat, Complex.sub_re, Complex.mul_re, Complex.div_ofReal_re,
    Complex.div_ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, zero_div, sub_zero, zero_sub]; ring

/-- Real-valued half-line evaluation when `n - m` is even and `2 ≤ m ≤ n` (Eq. (A8)). -/
theorem integral_Ioi_sin_pow_div_pow_even {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (heven : Even (n - m)) :
    ∫ x in Set.Ioi (0 : ℝ), Real.sin x ^ n / x ^ m =
      ((-(-1 : ℝ) ^ ((n - m) / 2) * Real.pi) /
        ((2 : ℝ) ^ (n + 1) * (Nat.factorial (m - 1) : ℝ))) *
        ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ ↦ 2 * (l : ℤ) ≠ (n : ℤ)),
          (-1 : ℝ) ^ l * (n.choose l : ℝ) * (((n : ℤ) - 2 * (l : ℤ) : ℤ) : ℝ) ^ (m - 1) *
          (Int.sign (2 * (l : ℤ) - (n : ℤ)) : ℝ) := by
  have h := congrArg Complex.re (integral_Ioi_sin_pow_div_pow_complex hm hmn)
  rw [Complex.ofReal_re] at h; exact h.trans (halfLineComplexLimit_re_even hmn heven)

/-- Real-valued half-line evaluation when `n - m` is odd and `2 ≤ m ≤ n` (Eq. (A8)). -/
theorem integral_Ioi_sin_pow_div_pow_odd {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (hodd : Odd (n - m)) :
    ∫ x in Set.Ioi (0 : ℝ), Real.sin x ^ n / x ^ m =
      ((-1 : ℝ) ^ ((n - m) / 2) / ((2 : ℝ) ^ n * (Nat.factorial (m - 1) : ℝ))) *
        ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ ↦ 2 * (l : ℤ) ≠ (n : ℤ)),
          (-1 : ℝ) ^ l * (n.choose l : ℝ) * (((n : ℤ) - 2 * (l : ℤ) : ℤ) : ℝ) ^ (m - 1) *
          Real.log |(2 * (l : ℝ) - (n : ℝ))| := by
  have h := congrArg Complex.re (integral_Ioi_sin_pow_div_pow_complex hm hmn)
  rw [Complex.ofReal_re] at h; exact h.trans (halfLineComplexLimit_re_odd hmn hodd)

/-! #### Improper half-line integrals for `m = 1` and `Odd n` -/
private def sinPowAntideriv (n : ℕ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.sin t ^ n
private lemma sinPowAntideriv_periodic_of_odd {n : ℕ} (hn : Odd n) (x : ℝ) :
    sinPowAntideriv n (x + 2 * Real.pi) = sinPowAntideriv n x := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ Real.sin t ^ n) volume a b :=
    fun a b ↦ (Continuous.pow Real.continuous_sin n).intervalIntegrable a b
  have hhalf : ∀ y : ℝ, (∫ t in y..(y + Real.pi), Real.sin t ^ n) =
      -(∫ t in (y + Real.pi)..(y + 2 * Real.pi), Real.sin t ^ n) := by
    intro y; have hcomp := intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ Real.sin t ^ n)
      Real.pi (a := y) (b := y + Real.pi)
    have heq : (fun t : ℝ ↦ Real.sin (t + Real.pi) ^ n) = fun t : ℝ ↦ -(Real.sin t ^ n) := by
      ext t; rw [Real.sin_add_pi, hn.neg_pow]
    rw [heq, intervalIntegral.integral_neg, show y + Real.pi + Real.pi = y + 2 * Real.pi by ring]
      at hcomp; linarith
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 x) (hint x (x + Real.pi))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (x + Real.pi)) (hint (x + Real.pi) (x + 2 * Real.pi))
  dsimp only [sinPowAntideriv]; linarith [hhalf x]
private lemma exists_bound_sinPowAntideriv_of_odd {n : ℕ} (hn : Odd n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |sinPowAntideriv n x| ≤ M := by
  have hcont : Continuous (sinPowAntideriv n) := intervalIntegral.continuous_primitive
    (fun a b ↦ (Continuous.pow Real.continuous_sin n).intervalIntegrable a b) 0
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  have h2pi : 0 < 2 * Real.pi := by positivity
  let q : ℤ := Int.floor (x / (2 * Real.pi))
  have hshift : sinPowAntideriv n (x - (q : ℝ) * (2 * Real.pi)) = sinPowAntideriv n x := by
    convert Function.Periodic.int_mul (sinPowAntideriv_periodic_of_odd hn) (-q) x using 2
    push_cast; ring
  have hmem : x - (q : ℝ) * (2 * Real.pi) ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨by have := (le_div_iff₀ h2pi).mp (Int.floor_le (x / (2 * Real.pi))); linarith,
     by have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (x / (2 * Real.pi))); linarith⟩
  rw [← hshift]; exact (hM₀ _ hmem).trans (le_max_left _ _)
private lemma integrableOn_Ioc_sin_pow_div_self {n : ℕ} (hn1 : 1 ≤ n) :
    IntegrableOn (fun x : ℝ ↦ Real.sin x ^ n / x) (Set.Ioc 0 1) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.sin x ^ n / x)
      (volume.restrict (Set.Ioc 0 1)) := ContinuousOn.aestronglyMeasurable
    (fun x hx ↦ by fun_prop (disch := exact hx.1.ne')) measurableSet_Ioc
  refine (integrableOn_const (hs := by simp) (C := (1 : ℝ))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa using norm_sin_pow_div_pow_le_one hn1 hx.1
private lemma intervalIntegrable_sin_pow_div_self {n : ℕ} (hn1 : 1 ≤ n) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : IntervalIntegrable (fun x : ℝ ↦ Real.sin x ^ n / x) volume a b := by
  suffices h : ∀ R : ℝ, 0 ≤ R → IntervalIntegrable (fun x : ℝ ↦ Real.sin x ^ n / x) volume 0 R from
    (h a ha).symm.trans (h b hb)
  intro R hR; rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  by_cases hR1 : R ≤ 1
  · exact (integrableOn_Ioc_sin_pow_div_self hn1).mono_set (Set.Ioc_subset_Ioc_right hR1)
  · push Not at hR1
    have h2 : IntegrableOn (fun x : ℝ ↦ Real.sin x ^ n / x) (Set.Ioc 1 R) :=
      (ContinuousOn.integrableOn_Icc fun x hx ↦ by
        fun_prop (disch := exact (lt_of_lt_of_le zero_lt_one hx.1).ne')).mono_set
        Set.Ioc_subset_Icc_self
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hR1.le]
    exact (integrableOn_Ioc_sin_pow_div_self hn1).union h2
private lemma integral_sin_pow_div_self_mul_exp_ibp {n : ℕ} {a b k : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, (Real.sin x ^ n / x) * Real.exp (-k * x)) =
      sinPowAntideriv n b * (Real.exp (-k * b) / b) -
        sinPowAntideriv n a * (Real.exp (-k * a) / a) -
        ∫ x in a..b, sinPowAntideriv n x * ((-k * x - 1) / x ^ 2 * Real.exp (-k * x)) := by
  have hu : ∀ x ∈ Set.uIcc a b, HasDerivAt (sinPowAntideriv n) (Real.sin x ^ n) x := fun x _ ↦
    intervalIntegral.integral_hasDerivAt_right
      ((Continuous.pow Real.continuous_sin n).intervalIntegrable 0 x)
      ((Continuous.pow Real.continuous_sin n).stronglyMeasurableAtFilter _ _)
      ((Continuous.pow Real.continuous_sin n).continuousAt)
  have hv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ Real.exp (-k * t) / t)
      ((-k * x - 1) / x ^ 2 * Real.exp (-k * x)) x := by
    intro x hx; rw [Set.uIcc_of_le hab] at hx; have hx0 : x ≠ 0 := (lt_of_lt_of_le ha hx.1).ne'
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-k * t)) (Real.exp (-k * x) * (-k)) x := by
      simpa using ((hasDerivAt_id x).const_mul (-k)).exp
    convert hd1.div (hasDerivAt_id x) hx0 using 1; · ext t; simp
    · simp only [id_eq]; field_simp [hx0]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    ((Continuous.pow Real.continuous_sin n).intervalIntegrable a b)
    (ContinuousOn.intervalIntegrable fun x hx ↦ by
      rw [Set.uIcc_of_le hab] at hx
      fun_prop (disch := exact pow_ne_zero 2 (lt_of_lt_of_le ha hx.1).ne'))
  have hcongr : (∫ x in a..b, Real.sin x ^ n * (Real.exp (-k * x) / x)) =
      ∫ x in a..b, (Real.sin x ^ n / x) * Real.exp (-k * x) :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  linarith [hibp, hcongr]
private lemma exists_tendsto_integral_sin_pow_div_self {n : ℕ} (hn : Odd n) :
    ∃ L : ℝ, Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin x ^ n / x) atTop (𝓝 L) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_sinPowAntideriv_of_odd hn
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  refine ⟨max 1 (3 * M / ε + 1), fun R₁ hR₁ R₂ hR₂ ↦ ?_⟩
  wlog hle : R₁ ≤ R₂ generalizing R₁ R₂
  · rw [dist_comm]; exact this R₂ hR₂ R₁ hR₁ (le_of_not_ge hle)
  have hR₁_pos : 0 < R₁ := zero_lt_one.trans_le ((le_max_left _ _).trans hR₁)
  have hR₂_pos : 0 < R₂ := hR₁_pos.trans_le hle
  have hsub : (∫ x in (0 : ℝ)..R₁, Real.sin x ^ n / x) -
      (∫ x in (0 : ℝ)..R₂, Real.sin x ^ n / x) = -(∫ x in R₁..R₂, Real.sin x ^ n / x) := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sin_pow_div_self hn1 le_rfl hR₁_pos.le)
      (intervalIntegrable_sin_pow_div_self hn1 hR₁_pos.le hR₂_pos.le); linarith
  have hibp := integral_sin_pow_div_self_mul_exp_ibp (n := n) (k := 0) hR₁_pos hle
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, zero_sub] at hibp
  rw [dist_eq_norm, hsub, norm_neg, hibp, ← div_eq_mul_one_div, ← div_eq_mul_one_div]
  have hb1 : ‖sinPowAntideriv n R₂ / R₂‖ ≤ M / R₁ := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hR₂_pos]
    exact (div_le_div_of_nonneg_right (hM R₂) hR₂_pos.le).trans
      (div_le_div_of_nonneg_left hM0 hR₁_pos hle)
  have hb2 : ‖sinPowAntideriv n R₁ / R₁‖ ≤ M / R₁ := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hR₁_pos]
    exact div_le_div_of_nonneg_right (hM R₁) hR₁_pos.le
  have hb3 : ‖∫ x in R₁..R₂, sinPowAntideriv n x * (-1 / x ^ 2)‖ ≤ M / R₁ := by
    calc ‖∫ x in R₁..R₂, sinPowAntideriv n x * (-1 / x ^ 2)‖
        ≤ ∫ x in R₁..R₂, M * x ^ (-2 : ℝ) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hle ?_
            (ContinuousOn.intervalIntegrable fun x hx ↦ by
              rw [Set.uIcc_of_le hle] at hx
              exact (continuousAt_const.mul (continuousAt_id.rpow_const
                (Or.inl (lt_of_lt_of_le hR₁_pos hx.1).ne'))).continuousWithinAt)
          filter_upwards with x hx; have hx0 : 0 < x := hR₁_pos.trans hx.1
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg, abs_one,
            abs_pow, abs_of_pos hx0, Real.rpow_neg hx0.le, one_div]; norm_num
          exact mul_le_mul_of_nonneg_right (hM x) (inv_nonneg.mpr (sq_nonneg x))
      _ = M * ((R₂ ^ (-2 + 1 : ℝ) - R₁ ^ (-2 + 1 : ℝ)) / (-2 + 1)) := by
          rw [intervalIntegral.integral_const_mul,
            integral_rpow (Or.inr ⟨by norm_num, notMem_uIcc_of_lt hR₁_pos hR₂_pos⟩)]
      _ ≤ M / R₁ := by
          norm_num [Real.rpow_neg_one R₁, Real.rpow_neg_one R₂]
          have hinv2 : 0 ≤ R₂⁻¹ := inv_nonneg.mpr hR₂_pos.le; nlinarith [div_eq_mul_inv M R₁]
  have htri : ‖sinPowAntideriv n R₂ / R₂ - sinPowAntideriv n R₁ / R₁ -
      ∫ x in R₁..R₂, sinPowAntideriv n x * (-1 / x ^ 2)‖ ≤ 3 * M / R₁ := by
    have h1 := norm_sub_le (sinPowAntideriv n R₂ / R₂ - sinPowAntideriv n R₁ / R₁)
      (∫ x in R₁..R₂, sinPowAntideriv n x * (-1 / x ^ 2))
    have h2 := norm_sub_le (sinPowAntideriv n R₂ / R₂) (sinPowAntideriv n R₁ / R₁)
    linarith [show M / R₁ + M / R₁ + M / R₁ = 3 * M / R₁ by ring]
  refine htri.trans_lt ?_
  have hgt : 3 * M / ε < R₁ := by linarith [(le_max_right 1 (3 * M / ε + 1)).trans hR₁]
  rw [div_lt_iff₀ hR₁_pos]; have hgt' := (div_lt_iff₀ hε).mp hgt; nlinarith

/-- Improper half-line convergence and complex evaluation for `m = 1` and `Odd n`. -/
theorem tendsto_integral_sin_pow_div_self {n : ℕ} (hn : Odd n) :
    ∃ L : ℝ,
      Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin x ^ n / x) atTop (𝓝 L) ∧
      ((L : ℂ) =
        (Complex.I ^ (2 - (n : ℤ)) / (2 : ℂ) ^ n) *
          ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ ↦ 2 * (l : ℤ) ≠ (n : ℤ)),
            (-1 : ℂ) ^ l * (n.choose l : ℂ) *
            Complex.log (Complex.I * ((2 * (l : ℤ) - (n : ℤ) : ℤ) : ℂ))) := by
  obtain ⟨L, hL⟩ := exists_tendsto_integral_sin_pow_div_self hn; refine ⟨L, hL, ?_⟩
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  let f (x : ℝ) : ℝ := Real.sin x ^ n / x
  let gExt (t : ℝ) : ℝ := Real.sin (max t (1 / 2)) ^ n / max t (1 / 2)
  have hgExt_cont : Continuous gExt := by
    fun_prop (disch := intro t; exact (lt_of_lt_of_le (by norm_num) (le_max_right t _)).ne')
  let c₁ : ℝ := ∫ t in (0 : ℝ)..1, f t; let H (x : ℝ) : ℝ := ∫ t in (1 : ℝ)..x, gExt t
  have hH_eq : ∀ {x : ℝ}, 1 ≤ x → H x = ∫ t in (1 : ℝ)..x, f t := fun hx ↦
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hx] at ht; dsimp only [gExt, f]; rw [max_eq_left (by linarith [ht.1])]
  have hH_cont : Continuous H :=
    intervalIntegral.continuous_primitive (fun a b ↦ hgExt_cont.intervalIntegrable a b) 1
  have hH_deriv : ∀ {x : ℝ}, 1 ≤ x → HasDerivAt H (f x) x := fun {x} hx ↦ by
    have hd := intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable 1 x)
      (hgExt_cont.stronglyMeasurableAtFilter _ _) hgExt_cont.continuousAt
    have hgx : gExt x = f x := by dsimp only [gExt, f]; rw [max_eq_left (by linarith)]
    rwa [hgx] at hd
  have hH_tendsto : Tendsto H atTop (𝓝 (L - c₁)) := by
    refine (hL.sub_const c₁).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR; rw [hH_eq hR]
    have h := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sin_pow_div_self hn1 le_rfl zero_le_one)
      (intervalIntegrable_sin_pow_div_self hn1 zero_le_one (zero_le_one.trans hR))
    dsimp only [c₁, f]; linarith
  obtain ⟨M_H, _, hMH⟩ : ∃ M_H : ℝ, 0 ≤ M_H ∧ ∀ x : ℝ, 1 ≤ x → |H x| ≤ M_H := by
    obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hH_tendsto 1 zero_lt_one
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hH_cont.continuousOn
    refine ⟨max M₀ 0 + |L - c₁| + 1, by positivity, fun x hx ↦ ?_⟩
    by_cases hxB : x ≤ max R₀ 1
    · exact (hM₀ x ⟨hx, hxB⟩).trans (by linarith [le_max_left M₀ 0, abs_nonneg (L - c₁)])
    · push Not at hxB; have hd := hR₀ x ((le_max_left R₀ 1).trans hxB.le); rw [Real.dist_eq] at hd
      have htri : |H x| ≤ |H x - (L - c₁)| + |L - c₁| := by simpa using abs_sub_le (H x) (L - c₁) 0
      linarith [le_max_right M₀ 0]
  have hpiece1 : Tendsto (fun k : ℝ ↦ ∫ x in Set.Ioc (0 : ℝ) 1, f x * Real.exp (-k * x))
      (𝓝[>] 0) (𝓝 c₁) := by
    rw [show c₁ = ∫ x in Set.Ioc (0 : ℝ) 1, f x from intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ : ℝ ↦ (1 : ℝ)) ?_ ?_ (integrableOn_const (hs := by simp)) ?_
    · filter_upwards [self_mem_nhdsWithin] with k _
      simpa [f] using (aestronglyMeasurable_sin_pow_div_pow_mul_exp n 1 k).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)
    · filter_upwards [self_mem_nhdsWithin] with k hk
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hk0 : 0 < k := hk; have hx0 : 0 < x := hx.1
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h1 : ‖f x‖ ≤ 1 := by simpa [f] using norm_sin_pow_div_pow_le_one hn1 hx0
      exact (mul_le_mul h1 (Real.exp_le_one_iff.mpr (by nlinarith))
        (Real.exp_pos _).le zero_le_one).trans_eq (mul_one 1)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
      simpa using (((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).tendsto 0
        |>.mono_left nhdsWithin_le_nhds).const_mul (f x))
  have hpiece2_eq : ∀ {k : ℝ}, 0 < k →
      (∫ x in Set.Ioi (1 : ℝ), f x * Real.exp (-k * x)) =
        ∫ y : ℝ, (Set.Ioi k).indicator (fun y ↦ H (y / k) * Real.exp (-y)) y := by
    intro k hk; have hint1 : IntegrableOn (fun x : ℝ ↦ f x * Real.exp (-k * x)) (Set.Ioi 1) := by
      simpa [f] using (integrableOn_Ioi_sin_pow_div_pow_mul_exp hn1 hk).mono_set
        (Set.Ioi_subset_Ioi zero_le_one)
    have hintH : IntegrableOn (fun x : ℝ ↦ H x * Real.exp (-k * x)) (Set.Ioi 1) := by
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) 1).const_mul M_H).mono'
        ((hH_cont.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (hMH x (Set.mem_Ioi.mp hx).le) (Real.exp_pos _).le
    have hibp_R : ∀ R : ℝ, 1 ≤ R → (∫ x in (1 : ℝ)..R, f x * Real.exp (-k * x)) =
        H R * Real.exp (-k * R) + k * ∫ x in (1 : ℝ)..R, H x * Real.exp (-k * x) := by
      intro R hR; have hu : ∀ x ∈ Set.uIcc 1 R, HasDerivAt H (f x) x := fun x hx ↦ by
        rw [Set.uIcc_of_le hR] at hx; exact hH_deriv hx.1
      have hv : ∀ x ∈ Set.uIcc 1 R,
          HasDerivAt (fun t : ℝ ↦ Real.exp (-k * t)) (-k * Real.exp (-k * x)) x := fun x _ ↦ by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-k)).exp
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
        (intervalIntegrable_sin_pow_div_self hn1 zero_le_one (zero_le_one.trans hR))
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 1 R)
      rw [show H 1 = 0 from intervalIntegral.integral_same, zero_mul, sub_zero] at hibp
      have hsub_eq : (∫ x in (1 : ℝ)..R, H x * (-k * Real.exp (-k * x))) =
          -k * ∫ x in (1 : ℝ)..R, H x * Real.exp (-k * x) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by ring
      linarith [hibp, hsub_eq]
    have hterm1 : Tendsto (fun R : ℝ ↦ H R * Real.exp (-k * R)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hk) tendsto_id)).const_mul M_H)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos (-k * R)).le]
      simpa [neg_mul] using mul_le_mul_of_nonneg_right (hMH R hR) (Real.exp_pos (-k * R)).le
    have ht2' : Tendsto (fun R : ℝ ↦ ∫ x in (1 : ℝ)..R, f x * Real.exp (-k * x))
        atTop (𝓝 (k * ∫ x in Set.Ioi (1 : ℝ), H x * Real.exp (-k * x))) := by
      refine Tendsto.congr' (by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
        simpa [neg_mul] using (hibp_R R hR).symm) ?_
      simpa using
        hterm1.add ((intervalIntegral_tendsto_integral_Ioi 1 hintH tendsto_id).const_mul k)
    rw [tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 1 hint1 tendsto_id) ht2',
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← show (∫ x : ℝ, (Set.Ioi (1 : ℝ)).indicator (fun t ↦ H t * Real.exp (-k * t)) (k⁻¹ * x)) =
        k * ∫ x : ℝ, (Set.Ioi (1 : ℝ)).indicator (fun t ↦ H t * Real.exp (-k * t)) x by
        simpa [inv_inv, abs_of_pos hk, smul_eq_mul] using Measure.integral_comp_mul_left
          (fun x : ℝ ↦ (Set.Ioi (1 : ℝ)).indicator (fun t ↦ H t * Real.exp (-k * t)) x) k⁻¹]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hmem : k⁻¹ * y ∈ Set.Ioi (1 : ℝ) ↔ y ∈ Set.Ioi k := by
      simp only [Set.mem_Ioi, inv_mul_eq_div, one_lt_div hk]
    by_cases hy : y ∈ Set.Ioi k
    · simp [hy, hmem.mpr hy, div_eq_inv_mul, hk.ne']
    · simp [hy, show ¬ (k⁻¹ * y ∈ Set.Ioi (1 : ℝ)) from fun h ↦ hy (hmem.mp h)]
  have hpiece2 : Tendsto (fun k : ℝ ↦ ∫ x in Set.Ioi (1 : ℝ), f x * Real.exp (-k * x))
      (𝓝[>] 0) (𝓝 (L - c₁)) := by
    refine Tendsto.congr' (by
      filter_upwards [self_mem_nhdsWithin] with k hk using (hpiece2_eq hk).symm) ?_
    rw [show L - c₁ = ∫ y : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun y ↦ (L - c₁) * Real.exp (-y)) y by
      rw [MeasureTheory.integral_indicator measurableSet_Ioi, MeasureTheory.integral_const_mul,
        integral_exp_neg_Ioi_zero, mul_one]]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun y : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun y ↦ M_H * Real.exp (-y)) y)
      ?_ ?_ (IntegrableOn.integrable_indicator ((integrableOn_exp_neg_Ioi 0).const_mul M_H)
        measurableSet_Ioi) ?_
    · filter_upwards [self_mem_nhdsWithin] with k _
      exact ((hH_cont.comp (continuous_id.div_const k)).mul
        (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable.indicator measurableSet_Ioi
    · filter_upwards [self_mem_nhdsWithin] with k hk; filter_upwards with y; have hk0 : 0 < k := hk
      by_cases hy : y ∈ Set.Ioi k
      · have hy0 : y ∈ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hk0.le hy
        simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hy0, Real.norm_eq_abs,
          abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (hMH (y / k) ((one_le_div hk0).mpr (Set.mem_Ioi.mp hy).le))
          (Real.exp_pos _).le
      · by_cases hy0 : y ∈ Set.Ioi (0 : ℝ)
        · simp only [Set.indicator_of_notMem hy, Set.indicator_of_mem hy0, norm_zero]; positivity
        · simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy0]
    · filter_upwards with y; by_cases hy0 : y ∈ Set.Ioi (0 : ℝ)
      · have hy_pos : 0 < y := hy0; refine Tendsto.congr' ?_ (by
          rw [Set.indicator_of_mem hy0]; exact (hH_tendsto.comp
            (Tendsto.const_mul_atTop hy_pos tendsto_inv_nhdsGT_zero)).mul_const _)
        filter_upwards [Ioo_mem_nhdsGT hy_pos] with k hk
        exact (Set.indicator_of_mem (show y ∈ Set.Ioi k from hk.2)
          (fun y ↦ H (y / k) * Real.exp (-y))).symm
      · have hy_le : y ≤ 0 := not_lt.mp hy0; rw [Set.indicator_of_notMem hy0]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with k hk; have hk0 : 0 < k := hk
        exact (Set.indicator_of_notMem (by simp; linarith : ¬ y ∈ Set.Ioi k)
          (fun y ↦ H (y / k) * Real.exp (-y))).symm
  have hlap_lim : Tendsto (laplaceSincPow n 1) (𝓝[>] 0) (𝓝 L) := by
    refine Tendsto.congr' ?_ (by simpa [c₁] using hpiece1.add hpiece2)
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [laplaceSincPow_apply, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((integrableOn_Ioi_sin_pow_div_pow_mul_exp hn1 hk).mono_set Set.Ioc_subset_Ioi_self)
        ((integrableOn_Ioi_sin_pow_div_pow_mul_exp hn1 hk).mono_set
          (Set.Ioi_subset_Ioi zero_le_one))]; simp [f]
  rw [tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto L).comp hlap_lim)
    (tendsto_laplaceSincPow_nhdsGT_zero le_rfl hn1 (Or.inr hn))]
  dsimp only [halfLineComplexLimit]; push_cast
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
  rw [show (1 : ℤ) - (n : ℤ) + 1 = 2 - (n : ℤ) by omega]

/-- Real-valued improper half-line evaluation for `m = 1` and `Odd n`. -/
theorem tendsto_integral_sin_pow_div_self_even {n : ℕ} (hn : Odd n) :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin x ^ n / x) atTop
      (𝓝 (((-(-1 : ℝ) ^ ((n - 1) / 2) * Real.pi) / (2 : ℝ) ^ (n + 1)) *
        ∑ l ∈ (Finset.range (n + 1)).filter (fun l : ℕ ↦ 2 * (l : ℤ) ≠ (n : ℤ)),
          (-1 : ℝ) ^ l * (n.choose l : ℝ) * (Int.sign (2 * (l : ℤ) - (n : ℤ)) : ℝ))) := by
  obtain ⟨L, hL, hLC⟩ := tendsto_integral_sin_pow_div_self hn
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  obtain ⟨k, hk⟩ := hn; have hre := congrArg Complex.re hLC; rw [Complex.ofReal_re] at hre
  have hsplit := halfLineComplexLimit_re_even (m := 1) hn1 ⟨k, by omega⟩
  dsimp only [halfLineComplexLimit, nonZeroFreqs, realTerm, freqZ] at hsplit
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one] at hsplit hre
  rw [show (2 : ℤ) - (n : ℤ) = 1 - (n : ℤ) + 1 by omega] at hre
  rw [hre.trans hsplit] at hL; exact hL

/-! #### Concrete half-line evaluations (Eqs. (54) and (61)) -/

/-- Dirichlet integral `∫_0^∞ sin x / x dx = π / 2` (Eq. (54)). -/
theorem integral_Ioi_sin_div_self :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin x / x) atTop (𝓝 (Real.pi / 2)) := by
  convert tendsto_integral_sin_pow_div_self_even (n := 1) odd_one using 2
  · simp
  · rw [Finset.sum_filter]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
/-- Half-line sinc-squared integral `∫_0^∞ sin^2 x / x^2 dx = π / 2` (Eq. (54)). -/
theorem integral_Ioi_sin_sq_div_sq :
    ∫ x in Set.Ioi (0 : ℝ), Real.sin x ^ 2 / x ^ 2 = Real.pi / 2 := by
  rw [integral_Ioi_sin_pow_div_pow_even (n := 2) (m := 2) le_rfl le_rfl (by decide),
    Finset.sum_filter]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Int.sign_eq_one_of_pos (by decide : (0 : ℤ) < 2)]; ring
/-- Half-line integral `∫_0^∞ sin^3 x / x^2 dx = 3/4 * log 3` (Eq. (61)). -/
theorem integral_Ioi_sin_cube_div_sq :
    ∫ x in Set.Ioi (0 : ℝ), Real.sin x ^ 3 / x ^ 2 = 3 / 4 * Real.log 3 := by
  rw [integral_Ioi_sin_pow_div_pow_odd (n := 3) (m := 2) le_rfl (by decide) (by decide),
    Finset.sum_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [abs_of_pos, abs_of_neg]; ring
/-- Half-line integral `∫_0^∞ sin^4 x / x^3 dx = log 2` (Eq. (61)). -/
theorem integral_Ioi_sin_four_div_cube :
    ∫ x in Set.Ioi (0 : ℝ), Real.sin x ^ 4 / x ^ 3 = Real.log 2 := by
  rw [integral_Ioi_sin_pow_div_pow_odd (n := 4) (m := 3) (by decide) (by decide) (by decide),
    Finset.sum_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [abs_of_pos, abs_of_neg]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; ring
/-- Half-line integral `∫_0^∞ sin^5 x / x^4 dx = 125/96 * log 5 - 45/32 * log 3` (Eq. (61)). -/
theorem integral_Ioi_sin_five_div_four :
    ∫ x in Set.Ioi (0 : ℝ), Real.sin x ^ 5 / x ^ 4 =
      125 / 96 * Real.log 5 - 45 / 32 * Real.log 3 := by
  rw [integral_Ioi_sin_pow_div_pow_odd (n := 5) (m := 4) (by decide) (by decide) (by decide),
    Finset.sum_filter]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [abs_of_pos, abs_of_neg]; ring
/-- Improper half-line integral `∫_0^∞ sin^3 x / x dx = π / 4` (Eq. (61), repaired from
`\frac{\pi}{4}\pi`). -/
theorem tendsto_integral_sin_cube_div_self :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin x ^ 3 / x) atTop (𝓝 (Real.pi / 4)) := by
  convert tendsto_integral_sin_pow_div_self_even (n := 3) (by decide) using 2
  rw [Finset.sum_filter]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have hs : Int.sign (1 : ℤ) = 1 ∧ Int.sign (3 : ℤ) = 1 ∧
      Int.sign (-1 : ℤ) = -1 ∧ Int.sign (-3 : ℤ) = -1 := by decide
  norm_num [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]; ring

/-! ### Full-line sinc-power integrals `∫_ℝ sin^n x / x^m dx` (Eqs. (57)–(59)) -/
private lemma sin_neg_pow_div_neg_pow {n m : ℕ} (hmn : m ≤ n) (x : ℝ) :
    Real.sin (-x) ^ n / (-x) ^ m = (-1 : ℝ) ^ (n - m) * (Real.sin x ^ n / x ^ m) := by
  have hm_ne : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hnum : (-Real.sin x) ^ n = (-1 : ℝ) ^ (n - m) * ((-1 : ℝ) ^ m * Real.sin x ^ n) := by
    rw [neg_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hmn]
  rw [Real.sin_neg, hnum, neg_pow x m, mul_div_assoc, mul_div_mul_left _ _ hm_ne]
private lemma integral_sin_pow_div_pow_real_eq_one_add_neg_pow {n m : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ n) :
    ∫ x : ℝ, Real.sin x ^ n / x ^ m =
      (1 + (-1 : ℝ) ^ (n - m)) * ∫ x in Set.Ioi (0 : ℝ), Real.sin x ^ n / x ^ m := by
  have hint_pos := integrableOn_Ioi_sin_pow_div_pow hm hmn
  have hint_neg : IntegrableOn (fun x : ℝ ↦ Real.sin x ^ n / x ^ m) (Set.Iio 0) := by
    have hcomp : IntegrableOn (fun x : ℝ ↦ (-1 : ℝ) ^ (n - m) * (Real.sin (-x) ^ n / (-x) ^ m))
        (Set.Iio 0) := by
      have h0 := hint_pos.comp_neg; rw [Set.neg_Ioi, neg_zero] at h0; exact h0.const_mul _
    refine hcomp.congr_fun (fun x _ ↦ ?_) measurableSet_Iio
    dsimp only; rw [sin_neg_pow_div_neg_pow hmn x, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow, one_mul]
  have hIio : ∫ x in Set.Iio (0 : ℝ), Real.sin x ^ n / x ^ m =
      (-1 : ℝ) ^ (n - m) * ∫ x in Set.Ioi (0 : ℝ), Real.sin x ^ n / x ^ m := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_neg_eq_self
        (fun x : ℝ ↦ (Set.Iio (0 : ℝ)).indicator (fun t ↦ Real.sin t ^ n / t ^ m) x) volume,
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : 0 < x
    · simp only [Set.mem_Iio, Set.mem_Ioi, hx, neg_lt_zero.mpr hx, Set.indicator_of_mem,
        sin_neg_pow_div_neg_pow hmn]
    · simp [Set.mem_Iio, Set.mem_Ioi, hx, show ¬ (-x < 0) by linarith]
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi,
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (by rw [integrableOn_Iic_iff_integrableOn_Iio]; exact hint_neg) hint_pos,
    integral_Iic_eq_integral_Iio, hIio]; ring

/-- Vanishing of the full-line integral `∫_ℝ sin^n x / x^m dx = 0` when `n + m` is odd and
`2 ≤ m ≤ n` (Section V, after Eq. (57)). -/
theorem integral_sin_pow_div_pow_real_eq_zero_of_odd_add {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (hodd : Odd (n + m)) : ∫ x : ℝ, Real.sin x ^ n / x ^ m = 0 := by
  rw [integral_sin_pow_div_pow_real_eq_one_add_neg_pow hm hmn]
  obtain ⟨k, hk⟩ := hodd; have hodd_sub : Odd (n - m) := ⟨k - m, by omega⟩
  rw [hodd_sub.neg_one_pow]; ring

/-- Complex-form closed evaluation of the full-line integral `∫_ℝ sin^n x / x^m dx` for `2 ≤ m ≤ n`
(Eq. (57)). -/
theorem integral_sin_pow_div_pow_real {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    ((∫ x : ℝ, Real.sin x ^ n / x ^ m : ℝ) : ℂ) =
      ((Real.pi : ℂ) / ((2 : ℂ) ^ n * Complex.I ^ (n + m) * (Nat.factorial (m - 1) : ℂ))) *
        ∑ l ∈ Finset.range (n + 1), (-1 : ℂ) ^ l * (n.choose l : ℂ) *
          (((2 * (l : ℤ) - (n : ℤ) : ℤ) : ℂ) ^ (m - 1)) *
          (Int.sign (2 * (l : ℤ) - (n : ℤ)) : ℂ) := by
  let S := (Finset.range (n + 1)).filter (fun l : ℕ ↦ 2 * (l : ℤ) ≠ (n : ℤ))
  let g (l : ℕ) : ℂ := binomC n l * ((freqZ n l : ℂ) ^ (m - 1)) * (Int.sign (freqZ n l) : ℂ)
  have hsum_filter : ∑ l ∈ Finset.range (n + 1), g l = ∑ l ∈ S, g l := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl ↦ ?_
    simp only [S, Finset.mem_filter, not_and, not_not] at hl
    have h2l : 2 * (l : ℤ) = (n : ℤ) := hl (by assumption)
    simp [g, freqZ, show (2 * (l : ℤ) - (n : ℤ) : ℤ) = 0 by omega]
  change _ = _ * ∑ l ∈ Finset.range (n + 1), g l; rw [hsum_filter]
  rcases Nat.even_or_odd (n + m) with heven | hodd
  · obtain ⟨k₀, hk₀⟩ := heven; have heven_sub : Even (n - m) := ⟨k₀ - m, by omega⟩
    have heven_pow : (-1 : ℂ) ^ (n - m) = 1 := by
      simpa using congrArg (Int.cast : ℤ → ℂ) heven_sub.neg_one_pow
    rw [integral_sin_pow_div_pow_real_eq_one_add_neg_pow hm hmn,
      integral_Ioi_sin_pow_div_pow_even hm hmn heven_sub]
    obtain ⟨k, hk⟩ := heven_sub; rw [show (n - m) / 2 = k by omega]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_intCast,
      Complex.ofReal_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hflip : (((n : ℤ) - 2 * (l : ℤ) : ℤ) : ℂ) ^ (m - 1) =
        (-1 : ℂ) ^ (m - 1) * (freqZ n l : ℂ) ^ (m - 1) := by
      rw [show (((n : ℤ) - 2 * (l : ℤ) : ℤ) : ℂ) = (-1 : ℂ) * (freqZ n l : ℂ) by
        dsimp only [freqZ]; push_cast; ring, mul_pow]
    have hI_nm : Complex.I ^ (n + m) = (-1 : ℂ) ^ (m + k) := by
      rw [show n + m = 2 * (m + k) by omega, pow_mul, Complex.I_sq]
    have hsign_match : -((-1 : ℂ) ^ k) * (-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ (m + k) = 1 := by
      have h2 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ (m + k) = -1 := by
        rw [← pow_add, ← pow_add, show k + (m - 1) + (m + k) = 2 * (k + m - 1) + 1 by omega,
          pow_add, pow_mul]; norm_num
      linear_combination -h2
    have hfac : (Nat.factorial (m - 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hpow1 : (-1 : ℂ) ^ (m + k) ≠ 0 := pow_ne_zero _ (by norm_num)
    dsimp only [g, binomC]; rw [hflip, hI_nm, Complex.ofReal_ofNat, pow_succ, heven_pow]
    dsimp only [freqZ]
    calc ((1 + 1 : ℂ) * ((-((-1 : ℂ) ^ k) * (Real.pi : ℂ)) /
          ((2 : ℂ) ^ n * 2 * (Nat.factorial (m - 1) : ℂ)) *
            ((-1 : ℂ) ^ l * (n.choose l : ℂ) * ((-1 : ℂ) ^ (m - 1) * (freqZ n l : ℂ) ^ (m - 1)) *
              (Int.sign (freqZ n l) : ℂ))))
        = ((Real.pi : ℂ) / ((2 : ℂ) ^ n * (-1 : ℂ) ^ (m + k) * (Nat.factorial (m - 1) : ℂ))) *
            ((-1 : ℂ) ^ l * (n.choose l : ℂ) * (freqZ n l : ℂ) ^ (m - 1) *
              (Int.sign (freqZ n l) : ℂ)) *
            (-((-1 : ℂ) ^ k) * (-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ (m + k)) := by
          field_simp [hfac, hpow2, hpow1]; ring
      _ = _ := by rw [hsign_match, mul_one]
  · rw [integral_sin_pow_div_pow_real_eq_zero_of_odd_add hm hmn hodd, Complex.ofReal_zero]
    symm; refine mul_eq_zero_of_right _ ?_
    have hinv : ∀ l ∈ S, n - l ∈ S := fun l hl ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_range] at hl ⊢; exact ⟨by omega, by omega⟩
    have hsym : ∑ l ∈ S, g l = ∑ l ∈ S, g (n - l) := Finset.sum_bij (fun l _ ↦ n - l) hinv
      (fun l₁ hl₁ l₂ hl₂ _ ↦ by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hl₁).1
        have := Finset.mem_range.mp (Finset.mem_filter.mp hl₂).1; omega)
      (fun l hl ↦ ⟨n - l, hinv l hl,
        Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl).1))⟩)
      (fun l hl ↦ by simp [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp
        (Finset.mem_filter.mp hl).1))])
    have hneg_term : ∀ l ∈ S, g (n - l) = -g l := by
      intro l hl; obtain ⟨k, hk⟩ := hodd
      have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl).1)
      have hm1 : 1 ≤ m := by omega
      dsimp only [g, binomC, freqZ]; rw [Nat.choose_symm hln,
        show (2 * ((n - l : ℕ) : ℤ) - (n : ℤ) : ℤ) = -(2 * (l : ℤ) - (n : ℤ)) by omega,
        Int.sign_neg, Int.cast_neg, Int.cast_neg, neg_pow]
      have hsign : (-1 : ℂ) ^ (n - l) * (-1 : ℂ) ^ (m - 1) * (-1 : ℂ) = -((-1 : ℂ) ^ l) := by
        have h1 : (-1 : ℂ) ^ (n - l + (m - 1) + 1 + 2 * l) = (-1 : ℂ) ^ (2 * k + 1 + l) := by
          rw [show n - l + (m - 1) + 1 + 2 * l = 2 * k + 1 + l by omega]
        rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_one,
          pow_mul (-1 : ℂ) 2 l, pow_mul (-1 : ℂ) 2 k] at h1; norm_num at h1; rw [h1]; ring
      linear_combination ((n.choose l : ℂ) * ((2 * (l : ℤ) - (n : ℤ) : ℤ) : ℂ) ^ (m - 1) *
        (Int.sign (2 * (l : ℤ) - (n : ℤ)) : ℂ)) * hsign
    exact add_self_eq_zero.mp (by
      conv_rhs => rw [← sub_self (∑ l ∈ S, g l)]; rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; rw [hsym]; exact Finset.sum_congr rfl hneg_term)

/-- Half-range formula for the full-line self-power integral `∫_ℝ sin^n x / x^n dx` when `2 ≤ n`
(Eq. (59)). -/
theorem integral_sin_pow_div_pow_self_real {n : ℕ} (hn : 2 ≤ n) :
    ∫ x : ℝ, Real.sin x ^ n / x ^ n =
      (Real.pi / ((2 : ℝ) ^ (n - 1) * (Nat.factorial (n - 1) : ℝ))) *
        ∑ l ∈ Finset.range (n / 2 + 1),
          (-1 : ℝ) ^ l * (n.choose l : ℝ) * (((n : ℤ) - 2 * (l : ℤ) : ℤ) : ℝ) ^ (n - 1) := by
  rw [integral_sin_pow_div_pow_real_eq_one_add_neg_pow hn le_rfl,
    integral_Ioi_sin_pow_div_pow_even hn le_rfl (by simp)]
  simp only [Nat.sub_self, pow_zero, Nat.zero_div, neg_one_mul]
  let f (l : ℕ) : ℝ := (-1 : ℝ) ^ l * (n.choose l : ℝ) * (((n : ℤ) - 2 * (l : ℤ) : ℤ) : ℝ) ^ (n - 1)
  let S := (Finset.range (n + 1)).filter (fun l : ℕ ↦ 2 * (l : ℤ) ≠ (n : ℤ))
  let S₁ := (Finset.range (n / 2 + 1)).filter (fun l : ℕ ↦ 2 * (l : ℤ) ≠ (n : ℤ))
  have hS_union : S = S₁ ∪ S₁.image (fun l ↦ n - l) := by
    ext m
    simp only [S, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    exact ⟨fun ⟨hm1, hm2⟩ ↦ if hlt : 2 * m < n then Or.inl ⟨by omega, hm2⟩
      else Or.inr ⟨n - m, ⟨by omega, by omega⟩, by omega⟩,
      fun h ↦ by rcases h with ⟨_, _⟩ | ⟨l, ⟨_, _⟩, rfl⟩ <;> exact ⟨by omega, by omega⟩⟩
  have hS_disj : Disjoint S₁ (S₁.image (fun l ↦ n - l)) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    simp only [S₁, Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hm1 hm2
    obtain ⟨l, ⟨hl1, hl2⟩, rfl⟩ := hm2; omega
  have hf_sym : ∀ l ≤ n, f (n - l) = -f l := by
    intro l hln; dsimp only [f]; rw [Nat.choose_symm hln]
    have hd : (((n : ℤ) - 2 * ((n - l : ℕ) : ℤ) : ℤ) : ℝ) = -(((n : ℤ) - 2 * (l : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (n : ℤ) - 2 * ((n - l : ℕ) : ℤ) = -((n : ℤ) - 2 * (l : ℤ)))
    rw [hd, neg_pow (((n : ℤ) - 2 * (l : ℤ) : ℤ) : ℝ) (n - 1)]
    have hsign : (-1 : ℝ) ^ (n - l) * (-1 : ℝ) ^ (n - 1) = -((-1 : ℝ) ^ l) := by
      have h1 : (-1 : ℝ) ^ (n - l) * (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (2 * l + 1) =
          (-1 : ℝ) ^ (2 * n + l) := by
        rw [← pow_add, ← pow_add, show n - l + (n - 1) + (2 * l + 1) = 2 * n + l by omega]
      rw [pow_add, pow_mul, pow_add, pow_mul] at h1; norm_num at h1; linear_combination -h1
    linear_combination ((n.choose l : ℝ) * (((n : ℤ) - 2 * (l : ℤ) : ℤ) : ℝ) ^ (n - 1)) * hsign
  have hsum_S : (∑ l ∈ S, f l * (Int.sign (2 * (l : ℤ) - (n : ℤ)) : ℝ)) =
      -2 * ∑ l ∈ Finset.range (n / 2 + 1), f l := by
    rw [hS_union, Finset.sum_union hS_disj, Finset.sum_image]
    · have h1 : ∑ l ∈ S₁, f l * (Int.sign (2 * (l : ℤ) - (n : ℤ)) : ℝ) = -∑ l ∈ S₁, f l := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l hl ↦ by
          simp only [S₁, Finset.mem_filter, Finset.mem_range] at hl
          rw [Int.sign_eq_neg_one_of_neg (by omega)]; norm_num
      have h2 : ∑ l ∈ S₁, f (n - l) * (Int.sign (2 * ((n - l : ℕ) : ℤ) - (n : ℤ)) : ℝ) =
          -∑ l ∈ S₁, f l := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l hl ↦ by
          simp only [S₁, Finset.mem_filter, Finset.mem_range] at hl
          rw [Int.sign_eq_one_of_pos (by omega), hf_sym l (by omega)]; norm_num
      have hS₁_eq : ∑ l ∈ S₁, f l = ∑ l ∈ Finset.range (n / 2 + 1), f l := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl ↦ ?_
        simp only [S₁, Finset.mem_filter, not_and, not_not] at hl
        have h2l : 2 * (l : ℤ) = (n : ℤ) := hl (by assumption); dsimp only [f]
        rw [show (((n : ℤ) - 2 * (l : ℤ) : ℤ) : ℝ) = 0 by
          rw [show (n : ℤ) - 2 * (l : ℤ) = 0 by omega, Int.cast_zero],
          zero_pow (by omega : n - 1 ≠ 0)]; ring
      rw [h1, h2, hS₁_eq]; ring
    · intro l₁ hl₁ l₂ hl₂ heq; dsimp only at heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hl₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hl₂).1
      have hn2 := Nat.mul_div_le n 2; omega
  rw [hsum_S, show (2 : ℝ) ^ (n + 1) = 4 * (2 : ℝ) ^ (n - 1) by
    rw [show n + 1 = (n - 1) + 2 by omega, pow_add]; ring]; ring

/-! #### Concrete full-line self-power evaluations (Eqs. (54) and (58)) -/

/-- Full-line sinc-squared integral `∫_ℝ sin^2 x / x^2 dx = π` (Eq. (54)). -/
theorem integral_sin_sq_div_sq_real : ∫ x : ℝ, Real.sin x ^ 2 / x ^ 2 = Real.pi := by
  rw [integral_sin_pow_div_pow_self_real (n := 2) le_rfl]
  simp only [Nat.reduceDiv, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
/-- Full-line sinc-cubed integral `∫_ℝ sin^3 x / x^3 dx = 3/4 * π` (Eq. (58)). -/
theorem integral_sin_cube_div_cube_real : ∫ x : ℝ, Real.sin x ^ 3 / x ^ 3 = 3 / 4 * Real.pi := by
  rw [integral_sin_pow_div_pow_self_real (n := 3) (by decide)]
  simp only [Nat.reduceDiv, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
/-- Full-line sinc-fourth integral `∫_ℝ sin^4 x / x^4 dx = 2/3 * π` (Eq. (58)). -/
theorem integral_sin_four_div_four_real : ∫ x : ℝ, Real.sin x ^ 4 / x ^ 4 = 2 / 3 * Real.pi := by
  rw [integral_sin_pow_div_pow_self_real (n := 4) (by decide)]
  simp only [Nat.reduceDiv, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
/-- Full-line sinc-fifth integral `∫_ℝ sin^5 x / x^5 dx = 115/192 * π` (Eq. (58)). -/
theorem integral_sin_five_div_five_real :
    ∫ x : ℝ, Real.sin x ^ 5 / x ^ 5 = 115 / 192 * Real.pi := by
  rw [integral_sin_pow_div_pow_self_real (n := 5) (by decide)]
  simp only [Nat.reduceDiv, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]; ring
/-- Full-line sinc-sixth integral `∫_ℝ sin^6 x / x^6 dx = 11/20 * π` (Eq. (58)). -/
theorem integral_sin_six_div_six_real : ∫ x : ℝ, Real.sin x ^ 6 / x ^ 6 = 11 / 20 * Real.pi := by
  rw [integral_sin_pow_div_pow_self_real (n := 6) (by decide)]
  simp only [Nat.reduceDiv, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]; ring

end Papers.arxiv_1912_11614
