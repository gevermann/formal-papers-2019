module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samala Rathan and Biswarup Biswas, "Arc length based WENO scheme for Hamilton-Jacobi Equations",
arXiv:1909.13263, https://arxiv.org/abs/1909.13263 (published DOI 10.1007/s42967-020-00091-5).
Original paper copyright (c) 2019 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteDifference.ArcLength
public import PaperLib.NumericalAnalysis.FiniteDifference.HjWeno.CellAverage
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Arc-Length Smoothness Indicators and WENO-$\mathcal{L}$ Scheme for Hamilton–Jacobi Equations

This module formalizes the fifth-order arc-length weighted essentially non-oscillatory
(WENO-$\mathcal{L}$) finite-difference scheme for one- and two-dimensional Hamilton–Jacobi
equations introduced by Rathan and Biswas (`arXiv:1909.13263`), proved under standard Lean axioms:
1. **Arc-length smoothness indicators** (`wenoLArcLength`, `wenoLBeta`):
   For $k \in \{0, 1, 2\}$, $\mathcal{L}_{[x_{i-1}, x_i]}(p_{k,1}^-)$ measures the graph arc length
   of the quadratic derivative polynomial $p_{k,1}^-$ across $[x_{i-1}, x_i]$, and
   $\beta_k^{\mathcal{L}} = \mathcal{L}_{[x_{i-1}, x_i]}(p_{k,1}^-)^2$. Unlike Jiang–Peng's
   $L^2$-derivative smoothness indicators (which vanish on constant and affine profiles),
   $\beta_k^{\mathcal{L}} \ge \Delta x^2 > 0$ holds unconditionally for every profile whenever
   $\Delta x > 0$. We establish closed-form parabolic antiderivative evaluation via
   $\mathcal{I}[b_i^k, c_i^k, x_i] - \mathcal{I}[b_i^k, c_i^k, x_{i-1}]$, exact evaluations on
   constant, affine, and quadratic profiles, cubic substencil invariance, and grid symmetries.
2. **Nonlinear WENO-$\mathcal{L}$ weights and left/right derivative reconstructions**
   (`wenoLWeightLeft`, `wenoLDerivLeft`, `mirrorProfile`, `wenoLDerivRight`,
   `wenoLArcLengthRight`, `wenoLBetaRight`, `wenoLWeightRight`):
   Convex-combination positivity and partition of unity hold for all $\Delta x > 0$ and
   $\varepsilon \ge 0$ (including $\varepsilon = 0$), with exact reduction to $(1/10, 6/10, 3/10)$
   and exact derivative recovery on polynomials of degree at most $3$, mirror-vs-direct right
   equivalence over $[x_i, x_{i+1}]$, centered deviation from the fifth-order linear stencil, and
   strict smooth-substencil weight dominance (`wenoLWeightLeft_kink_smooth_gt`) across a kink.
3. **1D/2D Lax–Friedrichs semi-discrete operators and 3rd-order TVD Runge–Kutta stepping**
   (`wenoLSemiDiscrete1D`, `wenoLSemiDiscrete2D`, `tvdRK3Step`):
   Semi-discrete operators in 1D and 2D (dimension-by-dimension), exact action on constant and
   affine profiles, explicit three-stage Shu–Osher step formulas, third-order Butcher consistency,
   convex-functional strong stability, and exact planar-wave evolution
   $\varphi_j \mapsto a x_j + b - \Delta t\,H(a)$.

## Main declarations

* `Papers.arxiv_1909_13263.wenoLArcLength`, `wenoLBeta`,
  `wenoLArcLength_eq_quadArcLengthPrim_sub`, `wenoLArcLength_zero_eq`, `wenoLArcLength_one_eq`,
  `wenoLArcLength_two_eq`, `dx_le_wenoLArcLength`, `wenoLArcLength_pos`, `sq_dx_le_wenoLBeta`,
  `wenoLBeta_pos`, `wenoLArcLength_const`, `wenoLArcLength_affine`, `wenoLArcLength_quadratic`,
  `wenoLArcLength_poly_deg_le_three`, `wenoLArcLength_shift`, `wenoLArcLength_add_const`.
* `Papers.arxiv_1909_13263.wenoLWeightLeft`, `wenoLDerivLeft`, `mirrorProfile`,
  `wenoLDerivRight`, `wenoLArcLengthRight`, `wenoLBetaRight`, `wenoLWeightRight`,
  `wenoLArcLengthRight_eq_mirror`, `wenoLWeightRight_eq_mirror`, `wenoLDerivRight_eq_sum_right`,
  `wenoLWeightLeft_pos`, `wenoLWeightLeft_lt_one`, `sum_wenoLWeightLeft_eq_one`,
  `wenoLWeightLeft_poly_deg_le_three`, `wenoLDerivLeft_poly_deg_le_three`,
  `wenoLDerivRight_poly_deg_le_three`, `wenoLDerivLeft_sub_linear`,
  `wenoLWeightLeft_kink_smooth_gt`.
* `Papers.arxiv_1909_13263.wenoLSemiDiscrete1D`, `wenoLSemiDiscrete1D_const`,
  `wenoLSemiDiscrete1D_affine`, `wenoLSemiDiscrete2D`, `wenoLSemiDiscrete2D_const`,
  `wenoLSemiDiscrete2D_affine`, `tvdRK3Step`, `tvdRK3Step_eq_stages`, `tvdRK3Step_order_three`,
  `tvdRK3Step_strong_stability`, `tvdRK3Step_wenoLSemiDiscrete1D_const`,
  `tvdRK3Step_wenoLSemiDiscrete1D_affine`.

## Source correspondence

* `document.tex` (`arXiv:1909.13263`, Section 2, Steps 1–5, Eqs. (2)–(21)):
  * Eqs. (2)–(5): `wenoLSemiDiscrete1D`, `wenoLSemiDiscrete1D_const`,
    `wenoLSemiDiscrete1D_affine`, `wenoLSemiDiscrete2D`, `wenoLSemiDiscrete2D_const`,
    `wenoLSemiDiscrete2D_affine` (and Step 5 2D note).
  * Steps 1–3, Eqs. (6)–(14): imported fifth-order and quadratic substencil reconstructions
    connected to `wenoLDerivLeft`, `wenoLDerivRight`, and `wenoLDerivLeft_sub_linear`.
  * Step 4, Eqs. (15)–(19) and explicit $(b_i^k, c_i^k, \mathcal{I}[b_i^k, c_i^k, \cdot])$
    formulas: `wenoLArcLength`, `wenoLBeta`, `wenoLArcLength_eq_quadArcLengthPrim_sub`,
    `wenoLArcLength_zero_eq`, `wenoLArcLength_one_eq`, `wenoLArcLength_two_eq`,
    `wenoLWeightLeft`, `wenoLDerivLeft`, `wenoLDerivRight`, and `wenoLDerivRight_eq_sum_right`.
  * Step 5, Eq. (21) and TVD-RK3 stage equations: `tvdRK3Step`, `tvdRK3Step_eq_stages`,
    `tvdRK3Step_order_three`, `tvdRK3Step_strong_stability`,
    `tvdRK3Step_wenoLSemiDiscrete1D_const`, and `tvdRK3Step_wenoLSemiDiscrete1D_affine`.

## Formalization notes

Statement discrepancies in Section 2 of `document.tex` (sign typos in Eqs. (7) and (9) and the
right-biased substencil endpoint index in Step 2) do not affect the underlying cell-average
polynomial definitions in Eqs. (6), (8), (10), and (11) used here and are documented with
counterexamples and repaired identities in `Papers.arxiv_1909_13263.Errata` and `README.md`
(`## Formalization Notes`).
-/

@[expose] public section

open NumericalAnalysis
open scoped Polynomial

namespace Papers.arxiv_1909_13263

/-! ### 1. Arc-Length Smoothness Indicators and Closed-Form Parabolic Evaluation -/
section ArcLengthIndicators

/-- Graph arc length $\mathcal{L}_{[x_{i-1}, x_i]}(p_{k,1}^-)$ of the $k$-th left-biased quadratic
substencil derivative reconstruction polynomial over $[x_{i-1}, x_i]$. -/
noncomputable def wenoLArcLength (k : Fin 3) (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  polyArcLength (uniformGridPoint dx (i - 1)) (uniformGridPoint dx i) (hjWeno5SubPolyLeft k dx φ i)

theorem wenoLArcLength_def (k : Fin 3) (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    wenoLArcLength k dx φ i = polyArcLength (uniformGridPoint dx (i - 1)) (uniformGridPoint dx i)
      (hjWeno5SubPolyLeft k dx φ i) := rfl

/-- Arc-length smoothness indicator
$\beta_k^{\mathcal{L}} = \mathcal{L}_{[x_{i-1}, x_i]}(p_{k,1}^-)^2$ for the $k$-th left-biased
WENO substencil at grid node $x_i$. -/
noncomputable def wenoLBeta (k : Fin 3) (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  (wenoLArcLength k dx φ i) ^ 2

theorem wenoLBeta_def (k : Fin 3) (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    wenoLBeta k dx φ i = (wenoLArcLength k dx φ i) ^ 2 := rfl

private lemma uniformGridPoint_sub_one_eq (dx : ℝ) (i : ℤ) :
    uniformGridPoint dx i - uniformGridPoint dx (i - 1) = dx := by
  rw [uniformGridPoint_def, uniformGridPoint_def, Int.cast_sub, Int.cast_one]; ring

private lemma uniformGridPoint_sub_one_le {dx : ℝ} (hdx : 0 ≤ dx) (i : ℤ) :
    uniformGridPoint dx (i - 1) ≤ uniformGridPoint dx i := by
  linarith [uniformGridPoint_sub_one_eq dx i]

private lemma natDegree_affine_le_one (a b : ℝ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 :=
  (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_C_mul_le a Polynomial.X).trans (by simp))
    (Polynomial.natDegree_C b ▸ Nat.zero_le 1))

private lemma natDegree_affine_le_three (a b : ℝ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 3 :=
  (natDegree_affine_le_one a b).trans (by omega)

/-- Closed-form evaluation of `wenoLArcLength` via the parabolic arc-length antiderivative
$\mathcal{I}[b_i^k, c_i^k, x_i] - \mathcal{I}[b_i^k, c_i^k, x_{i-1}]$, where $b_i^k$ and $c_i^k$
are the linear and quadratic monomial coefficients of $p_{k,1}^-(X)$. -/
theorem wenoLArcLength_eq_quadArcLengthPrim_sub (k : Fin 3) (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    wenoLArcLength k dx φ i =
      quadArcLengthPrim ((hjWeno5SubPolyLeft k dx φ i).coeff 1)
          ((hjWeno5SubPolyLeft k dx φ i).coeff 2) (uniformGridPoint dx i) -
        quadArcLengthPrim ((hjWeno5SubPolyLeft k dx φ i).coeff 1)
          ((hjWeno5SubPolyLeft k dx φ i).coeff 2) (uniformGridPoint dx (i - 1)) := by
  rw [wenoLArcLength_def]; nth_rw 1 [hjWeno5SubPolyLeft_eq_quadratic k dx φ i]
  exact polyArcLength_quadratic (uniformGridPoint dx (i - 1)) (uniformGridPoint dx i)
    ((hjWeno5SubPolyLeft k dx φ i).coeff 0) ((hjWeno5SubPolyLeft k dx φ i).coeff 1)
    ((hjWeno5SubPolyLeft k dx φ i).coeff 2)

/-- Explicit closed-form formula for `wenoLArcLength 0 dx φ i` in terms of nodal values
$\varphi_{i-3}, \varphi_{i-2}, \varphi_{i-1}, \varphi_i$ via `quadArcLengthPrim`. -/
theorem wenoLArcLength_zero_eq (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    wenoLArcLength 0 dx φ i =
      let b := (-6 * dx * φ (i - 3) + 24 * dx * φ (i - 2) - 30 * dx * φ (i - 1) + 12 * dx * φ i +
        6 * uniformGridPoint dx i * φ (i - 3) - 18 * uniformGridPoint dx i * φ (i - 2) +
        18 * uniformGridPoint dx i * φ (i - 1) - 6 * uniformGridPoint dx i * φ i) / (6 * dx ^ 3)
      let c := (-3 * φ (i - 3) + 9 * φ (i - 2) - 9 * φ (i - 1) + 3 * φ i) / (6 * dx ^ 3)
      quadArcLengthPrim b c (uniformGridPoint dx i) -
        quadArcLengthPrim b c (uniformGridPoint dx (i - 1)) := by
  rw [wenoLArcLength_eq_quadArcLengthPrim_sub, hjWeno5SubPolyLeft_coeff_one_zero,
    hjWeno5SubPolyLeft_coeff_two_zero]

/-- Explicit closed-form formula for `wenoLArcLength 1 dx φ i` in terms of nodal values
$\varphi_{i-2}, \varphi_{i-1}, \varphi_i, \varphi_{i+1}$ via `quadArcLengthPrim`. -/
theorem wenoLArcLength_one_eq (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    wenoLArcLength 1 dx φ i =
      let b := (6 * dx * φ (i - 1) - 12 * dx * φ i + 6 * dx * φ (i + 1) +
        6 * uniformGridPoint dx i * φ (i - 2) - 18 * uniformGridPoint dx i * φ (i - 1) +
        18 * uniformGridPoint dx i * φ i - 6 * uniformGridPoint dx i * φ (i + 1)) / (6 * dx ^ 3)
      let c := (-3 * φ (i - 2) + 9 * φ (i - 1) - 9 * φ i + 3 * φ (i + 1)) / (6 * dx ^ 3)
      quadArcLengthPrim b c (uniformGridPoint dx i) -
        quadArcLengthPrim b c (uniformGridPoint dx (i - 1)) := by
  rw [wenoLArcLength_eq_quadArcLengthPrim_sub, hjWeno5SubPolyLeft_coeff_one_one,
    hjWeno5SubPolyLeft_coeff_two_one]

/-- Explicit closed-form formula for `wenoLArcLength 2 dx φ i` in terms of nodal values
$\varphi_{i-1}, \varphi_i, \varphi_{i+1}, \varphi_{i+2}$ via `quadArcLengthPrim`. -/
theorem wenoLArcLength_two_eq (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    wenoLArcLength 2 dx φ i =
      let b := (6 * dx * φ (i - 1) - 12 * dx * φ i + 6 * dx * φ (i + 1) +
        6 * uniformGridPoint dx i * φ (i - 1) - 18 * uniformGridPoint dx i * φ i +
        18 * uniformGridPoint dx i * φ (i + 1) - 6 * uniformGridPoint dx i * φ (i + 2)) /
        (6 * dx ^ 3)
      let c := (-3 * φ (i - 1) + 9 * φ i - 9 * φ (i + 1) + 3 * φ (i + 2)) / (6 * dx ^ 3)
      quadArcLengthPrim b c (uniformGridPoint dx i) -
        quadArcLengthPrim b c (uniformGridPoint dx (i - 1)) := by
  rw [wenoLArcLength_eq_quadArcLengthPrim_sub, hjWeno5SubPolyLeft_coeff_one_two,
    hjWeno5SubPolyLeft_coeff_two_two]

/-- Chord-length lower bound: for $\Delta x \ge 0$, every substencil arc length is at least
$\Delta x$. -/
theorem dx_le_wenoLArcLength {dx : ℝ} (hdx : 0 ≤ dx) (k : Fin 3) (φ : ℤ → ℝ) (i : ℤ) :
    dx ≤ wenoLArcLength k dx φ i := by
  rw [wenoLArcLength_def]
  exact (uniformGridPoint_sub_one_eq dx i).symm.trans_le
    (polyArcLength_ge_sub (uniformGridPoint_sub_one_le hdx i) (hjWeno5SubPolyLeft k dx φ i))

/-- Strict positivity of `wenoLArcLength` for every positive mesh spacing $\Delta x > 0$. -/
theorem wenoLArcLength_pos {dx : ℝ} (hdx : 0 < dx) (k : Fin 3) (φ : ℤ → ℝ) (i : ℤ) :
    0 < wenoLArcLength k dx φ i :=
  lt_of_lt_of_le hdx (dx_le_wenoLArcLength hdx.le k φ i)

/-- Nondegenerate lower bound $\Delta x^2 \le \beta_k^{\mathcal{L}}$ for $\Delta x \ge 0$:
unlike classical $L^2$-derivative indicators, $\beta_k^{\mathcal{L}}$ is bounded away from zero
uniformly across all nodal profiles when $\Delta x > 0$. -/
theorem sq_dx_le_wenoLBeta {dx : ℝ} (hdx : 0 ≤ dx) (k : Fin 3) (φ : ℤ → ℝ) (i : ℤ) :
    dx ^ 2 ≤ wenoLBeta k dx φ i := by
  rw [wenoLBeta_def]; exact pow_le_pow_left₀ hdx (dx_le_wenoLArcLength hdx k φ i) 2

/-- Strict positivity of `wenoLBeta` for every nodal profile whenever $\Delta x > 0$. -/
theorem wenoLBeta_pos {dx : ℝ} (hdx : 0 < dx) (k : Fin 3) (φ : ℤ → ℝ) (i : ℤ) :
    0 < wenoLBeta k dx φ i := by
  rw [wenoLBeta_def]; exact sq_pos_of_pos (wenoLArcLength_pos hdx k φ i)

/-- On any polynomial nodal profile $j \mapsto f(x_j)$ with $\deg f \le 3$ and $\Delta x \ne 0$,
the $k$-th left substencil polynomial equals $f'$ identically. -/
theorem hjWeno5SubPolyLeft_eq_derivative_of_natDegree_le_three {dx : ℝ} (hdx : dx ≠ 0)
    {f : ℝ[X]} (hf : f.natDegree ≤ 3) (k : Fin 3) (i : ℤ) :
    hjWeno5SubPolyLeft k dx (fun j ↦ f.eval (uniformGridPoint dx j)) i = f.derivative :=
  (hjWeno5SubPolyLeft_unique hdx k (fun j ↦ f.eval (uniformGridPoint dx j)) i
    ((Polynomial.natDegree_derivative_le f).trans (by omega))
    fun j _ ↦ cellAvg_derivative_eq_fwdDiff dx f j).symm

/-- Cubic substencil invariance of `wenoLArcLength`: for $\Delta x \ne 0$ and any polynomial $f$ of
degree at most $3$, all three substencils have identical arc length equal to the graph arc length of
$f'$ on $[x_{i-1}, x_i]$. -/
theorem wenoLArcLength_poly_deg_le_three {dx : ℝ} (hdx : dx ≠ 0) {f : ℝ[X]}
    (hf : f.natDegree ≤ 3) (k : Fin 3) (i : ℤ) :
    wenoLArcLength k dx (fun j ↦ f.eval (uniformGridPoint dx j)) i =
      polyArcLength (uniformGridPoint dx (i - 1)) (uniformGridPoint dx i) f.derivative := by
  rw [wenoLArcLength_def, hjWeno5SubPolyLeft_eq_derivative_of_natDegree_le_three hdx hf k i]

/-- Exact evaluation of `wenoLArcLength` on any constant profile $j \mapsto c$ (for all
$\Delta x \in \mathbb{R}$, including $\Delta x = 0$). -/
@[simp] theorem wenoLArcLength_const (dx c : ℝ) (k : Fin 3) (i : ℤ) :
    wenoLArcLength k dx (fun _ ↦ c) i = dx := by
  rcases eq_or_ne dx 0 with rfl | hdx
  · rw [wenoLArcLength_def, uniformGridPoint_def, uniformGridPoint_def, mul_zero, mul_zero,
      polyArcLength_same]
  · have hdeg : (Polynomial.C c).natDegree ≤ 3 := Polynomial.natDegree_C c ▸ Nat.zero_le 3
    simpa [Polynomial.eval_C, Polynomial.derivative_C, uniformGridPoint_sub_one_eq] using
      wenoLArcLength_poly_deg_le_three hdx hdeg k i

/-- Exact evaluation of `wenoLArcLength` on an affine grid profile $j \mapsto a x_j + b$
($\Delta x \ne 0$). -/
theorem wenoLArcLength_affine {dx : ℝ} (hdx : dx ≠ 0) (a b : ℝ) (k : Fin 3) (i : ℤ) :
    wenoLArcLength k dx (fun j ↦ a * uniformGridPoint dx j + b) i = dx := by
  let f : ℝ[X] := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hf_eval : (fun j ↦ a * uniformGridPoint dx j + b) =
      fun j ↦ f.eval (uniformGridPoint dx j) := by ext j; simp [f]
  rw [hf_eval, wenoLArcLength_poly_deg_le_three hdx (natDegree_affine_le_three a b) k i,
    show f.derivative = Polynomial.C a by simp [f], polyArcLength_C, uniformGridPoint_sub_one_eq]

/-- Exact evaluation of `wenoLArcLength` on a quadratic grid profile
$j \mapsto a_0 + a_1 x_j + a_2 x_j^2$ ($\Delta x \ne 0$). -/
theorem wenoLArcLength_quadratic {dx : ℝ} (hdx : dx ≠ 0) (a₀ a₁ a₂ : ℝ) (k : Fin 3) (i : ℤ) :
    wenoLArcLength k dx
        (fun j ↦ a₀ + a₁ * uniformGridPoint dx j + a₂ * (uniformGridPoint dx j) ^ 2) i =
      Real.sqrt (1 + (2 * a₂) ^ 2) * dx := by
  let f : ℝ[X] :=
    Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂ * Polynomial.X ^ 2
  have hf_deg : f.natDegree ≤ 3 := (Polynomial.natDegree_add_le _ _).trans (max_le
    (by rw [add_comm]; exact natDegree_affine_le_three a₁ a₀)
    ((Polynomial.natDegree_C_mul_X_pow_le a₂ 2).trans (by omega)))
  have hf_eval : (fun j ↦ a₀ + a₁ * uniformGridPoint dx j + a₂ * (uniformGridPoint dx j) ^ 2) =
      fun j ↦ f.eval (uniformGridPoint dx j) := by ext j; simp [f]
  have hf_deriv : f.derivative = Polynomial.C (2 * a₂) * Polynomial.X + Polynomial.C a₁ := by
    simp only [f, Polynomial.derivative_add, Polynomial.derivative_C,
      Polynomial.derivative_C_mul, Polynomial.derivative_X, Polynomial.derivative_X_pow,
      Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_add, mul_one, Polynomial.C_mul]; ring
  rw [hf_eval, wenoLArcLength_poly_deg_le_three hdx hf_deg k i, hf_deriv, polyArcLength_affine,
    uniformGridPoint_sub_one_eq]

/-- Lattice-shift invariance of `wenoLArcLength` for $\Delta x \ne 0$. -/
theorem wenoLArcLength_shift {dx : ℝ} (hdx : dx ≠ 0) (k : Fin 3) (φ : ℤ → ℝ) (i m : ℤ) :
    wenoLArcLength k dx (fun j ↦ φ (j + m)) i = wenoLArcLength k dx φ (i + m) := by
  have hsub : ∀ φ' : ℤ → ℝ, ∀ idx : ℤ,
      polyArcLength (uniformGridPoint dx (idx - 1)) (uniformGridPoint dx idx)
        (hjWeno5SubPolyLeft k dx φ' idx) =
        dx * ∫ s in (-1 : ℝ)..0,
          Real.sqrt (1 + ((hjWeno5SubPolyLeft k dx (fun r ↦ φ' (idx + r)) 0).derivative.eval
            (s * dx)) ^ 2) := fun φ' idx ↦ by
    rw [polyArcLength_def]
    have hlo : dx * (-1 : ℝ) + uniformGridPoint dx idx = uniformGridPoint dx (idx - 1) := by
      rw [uniformGridPoint_def, uniformGridPoint_def, Int.cast_sub, Int.cast_one]; ring
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := (0 : ℝ))
      (f := fun x ↦ Real.sqrt (1 + ((hjWeno5SubPolyLeft k dx φ' idx).derivative.eval x) ^ 2))
      hdx (uniformGridPoint dx idx)
    rw [hlo, show dx * (0 : ℝ) + uniformGridPoint dx idx = uniformGridPoint dx idx by ring,
      smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hdx] at hcomp
    rw [← hcomp]; congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [add_comm (dx * s), mul_comm dx s, hjWeno5SubPolyLeft_deriv_shift hdx k φ' idx s]
  rw [wenoLArcLength_def, wenoLArcLength_def, hsub (fun j ↦ φ (j + m)) i, hsub φ (i + m),
    show (fun r : ℤ ↦ φ (i + r + m)) = fun r : ℤ ↦ φ (i + m + r) by ext r; congr 1; omega]

/-- Vertical-translation invariance of `wenoLArcLength`. -/
theorem wenoLArcLength_add_const (dx : ℝ) (k : Fin 3) (φ : ℤ → ℝ) (c : ℝ) (i : ℤ) :
    wenoLArcLength k dx (fun j ↦ φ j + c) i = wenoLArcLength k dx φ i := by
  have hfd : fwdDiff dx (fun j ↦ φ j + c) = fwdDiff dx φ := by
    ext j; rw [fwdDiff_def, fwdDiff_def]; ring
  rw [wenoLArcLength_def, wenoLArcLength_def, hjWeno5SubPolyLeft_def, hjWeno5SubPolyLeft_def, hfd]

end ArcLengthIndicators

/-! ### 2. WENO-$\mathcal{L}$ Nonlinear Weights and Left/Right Derivative Reconstructions -/
section WenoLWeightsAndReconstructions

/-- Left-biased WENO-$\mathcal{L}$ nonlinear weight $\omega_k^-$. -/
noncomputable def wenoLWeightLeft (ε dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) : ℝ :=
  wenoWeights ε hjWeno5LinearWeights (fun l ↦ wenoLBeta l dx φ i) k

theorem wenoLWeightLeft_def (ε dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    wenoLWeightLeft ε dx φ i k =
      wenoWeights ε hjWeno5LinearWeights (fun l ↦ wenoLBeta l dx φ i) k := rfl

/-- Left-biased fifth-order WENO-$\mathcal{L}$ spatial derivative reconstruction
$\varphi_{x,i}^-$. -/
noncomputable def wenoLDerivLeft (ε dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  wenoRecon ε hjWeno5LinearWeights (fun l ↦ wenoLBeta l dx φ i)
    (fun k ↦ (hjWeno5SubPolyLeft k dx φ i).eval (uniformGridPoint dx i))

theorem wenoLDerivLeft_def (ε dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    wenoLDerivLeft ε dx φ i = ∑ k : Fin 3, wenoLWeightLeft ε dx φ i k *
      (hjWeno5SubPolyLeft k dx φ i).eval (uniformGridPoint dx i) := rfl

/-- Grid-reflected and negated profile $\psi_j = -\varphi_{2i - j}$ around node $i$. -/
def mirrorProfile (φ : ℤ → ℝ) (i : ℤ) : ℤ → ℝ := fun j ↦ -φ (2 * i - j)

theorem mirrorProfile_def (φ : ℤ → ℝ) (i : ℤ) : mirrorProfile φ i = fun j ↦ -φ (2 * i - j) := rfl

@[simp, grind =] theorem mirrorProfile_apply (φ : ℤ → ℝ) (i j : ℤ) :
    mirrorProfile φ i j = -φ (2 * i - j) := rfl

/-- Right-biased fifth-order WENO-$\mathcal{L}$ derivative reconstruction $\varphi_{x,i}^+$ via
mirror symmetry around $x_i$. -/
noncomputable def wenoLDerivRight (ε dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  wenoLDerivLeft ε dx (mirrorProfile φ i) i

theorem wenoLDerivRight_def (ε dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    wenoLDerivRight ε dx φ i = wenoLDerivLeft ε dx (mirrorProfile φ i) i := rfl

/-- Direct right-biased substencil arc length $\mathcal{L}_{[x_i, x_{i+1}]}(p_{k,1}^+)$ over
$[x_i, x_{i+1}]$. -/
noncomputable def wenoLArcLengthRight (k : Fin 3) (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  polyArcLength (uniformGridPoint dx i) (uniformGridPoint dx (i + 1)) (hjWeno5SubPolyRight k dx φ i)

theorem wenoLArcLengthRight_def (k : Fin 3) (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    wenoLArcLengthRight k dx φ i = polyArcLength (uniformGridPoint dx i)
      (uniformGridPoint dx (i + 1)) (hjWeno5SubPolyRight k dx φ i) := rfl

/-- Direct right-biased arc-length smoothness indicator
$\beta_k^{\mathcal{L},+} = \mathcal{L}_{[x_i, x_{i+1}]}(p_{k,1}^+)^2$. -/
noncomputable def wenoLBetaRight (k : Fin 3) (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  (wenoLArcLengthRight k dx φ i) ^ 2

theorem wenoLBetaRight_def (k : Fin 3) (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    wenoLBetaRight k dx φ i = (wenoLArcLengthRight k dx φ i) ^ 2 := rfl

/-- Direct right-biased WENO-$\mathcal{L}$ nonlinear weight built from
`hjWeno5LinearWeightsRight` and `wenoLBetaRight`. -/
noncomputable def wenoLWeightRight (ε dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) : ℝ :=
  wenoWeights ε hjWeno5LinearWeightsRight (fun l ↦ wenoLBetaRight l dx φ i) k

theorem wenoLWeightRight_def (ε dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    wenoLWeightRight ε dx φ i k =
      wenoWeights ε hjWeno5LinearWeightsRight (fun l ↦ wenoLBetaRight l dx φ i) k := rfl

private lemma fwdDiff_mirrorProfile (dx : ℝ) (φ : ℤ → ℝ) (i j : ℤ) :
    fwdDiff dx (mirrorProfile φ i) j = fwdDiff dx φ (2 * i - j - 1) := by
  rw [fwdDiff_def, fwdDiff_def, mirrorProfile_apply, mirrorProfile_apply,
    show 2 * i - (j + 1) = 2 * i - j - 1 by omega,
    show 2 * i - j - 1 + 1 = 2 * i - j by omega]; ring

private lemma sum_fin3_rev (f : Fin 3 → ℝ) : ∑ k : Fin 3, f k.rev = ∑ k : Fin 3, f k := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]; change f 2 + f 1 + f 0 = f 0 + f 1 + f 2; ring

private lemma comp_quad_mirror {s q : ℝ[X]} (hs : s.comp q = -s)
    {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} (h0 : a₀ = b₀) (h1 : -a₁ = b₁) (h2 : a₂ = b₂) :
    (Polynomial.C a₀ + Polynomial.C a₁ * s + Polynomial.C a₂ * s ^ 2).comp q =
      Polynomial.C b₀ + Polynomial.C b₁ * s + Polynomial.C b₂ * s ^ 2 := by
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp, hs]
  rw [mul_neg, ← neg_mul, ← Polynomial.C_neg, neg_sq, h0, h1, h2]

/-- Polynomial mirror identity: reflecting $p_{k,1}^+$ across $x_i$ via $X \mapsto 2 x_i - X$
recovers $p_{2-k,1}^-$ applied to `mirrorProfile φ i`. -/
theorem hjWeno5SubPolyRight_comp_mirror (k : Fin 3) (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (hjWeno5SubPolyRight k dx φ i).comp
        (Polynomial.C (2 * uniformGridPoint dx i) - Polynomial.X) =
      hjWeno5SubPolyLeft k.rev dx (mirrorProfile φ i) i := by
  have hs : (Polynomial.C (1 / dx) * (Polynomial.X - Polynomial.C (uniformGridPoint dx i))).comp
      (Polynomial.C (2 * uniformGridPoint dx i) - Polynomial.X) =
      -(Polynomial.C (1 / dx) * (Polynomial.X - Polynomial.C (uniformGridPoint dx i))) := by
    have hsub : (Polynomial.X - Polynomial.C (uniformGridPoint dx i)).comp
        (Polynomial.C (2 * uniformGridPoint dx i) - Polynomial.X) =
        -(Polynomial.X - Polynomial.C (uniformGridPoint dx i)) := by
      rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
        show (2 : ℝ) * uniformGridPoint dx i =
          uniformGridPoint dx i + uniformGridPoint dx i by ring, Polynomial.C_add]; ring
    rw [Polynomial.mul_comp, Polynomial.C_comp, hsub, mul_neg]
  have hm3 : fwdDiff dx (mirrorProfile φ i) (i - 3) = fwdDiff dx φ (i + 2) := by
    rw [fwdDiff_mirrorProfile]; congr 1; omega
  have hm2 : fwdDiff dx (mirrorProfile φ i) (i - 2) = fwdDiff dx φ (i + 1) := by
    rw [fwdDiff_mirrorProfile]; congr 1; omega
  have hm1 : fwdDiff dx (mirrorProfile φ i) (i - 1) = fwdDiff dx φ i := by
    rw [fwdDiff_mirrorProfile]; congr 1; omega
  have h0 : fwdDiff dx (mirrorProfile φ i) i = fwdDiff dx φ (i - 1) := by
    rw [fwdDiff_mirrorProfile]; congr 1; omega
  have hp1 : fwdDiff dx (mirrorProfile φ i) (i + 1) = fwdDiff dx φ (i - 2) := by
    rw [fwdDiff_mirrorProfile]; congr 1; omega
  fin_cases k
  · change (hjWeno5SubPolyRight 0 dx φ i).comp _ = hjWeno5SubPolyLeft 2 dx (mirrorProfile φ i) i
    rw [hjWeno5SubPolyRight_def]; dsimp only
    rw [hjWeno5SubPolyLeft_def, hjWeno5SubPolyLeft_def]; dsimp only
    exact comp_quad_mirror hs (by rw [hm1, h0, hp1]; ring) (by rw [hm1, h0]; ring)
      (by rw [hm1, h0, hp1]; ring)
  · change (hjWeno5SubPolyRight 1 dx φ i).comp _ = hjWeno5SubPolyLeft 1 dx (mirrorProfile φ i) i
    rw [hjWeno5SubPolyRight_def]; dsimp only
    rw [hjWeno5SubPolyLeft_def, hjWeno5SubPolyLeft_def]; dsimp only
    exact comp_quad_mirror hs (by rw [hm2, hm1, h0]; ring) (by rw [hm1, h0]; ring)
      (by rw [hm2, hm1, h0]; ring)
  · change (hjWeno5SubPolyRight 2 dx φ i).comp _ = hjWeno5SubPolyLeft 0 dx (mirrorProfile φ i) i
    rw [hjWeno5SubPolyRight_def, hjWeno5SubPolyLeft_def]; dsimp only
    exact comp_quad_mirror hs (by rw [hm3, hm2, hm1]; ring) (by rw [hm3, hm2, hm1]; ring)
      (by rw [hm3, hm2, hm1]; ring)

/-- Mirror symmetry of substencil arc lengths: the direct right-biased arc length of $p_{k,1}^+$
on $[x_i, x_{i+1}]$ equals the left-biased arc length of $p_{2-k,1}^-$ on $[x_{i-1}, x_i]$ applied
to `mirrorProfile φ i`. -/
theorem wenoLArcLengthRight_eq_mirror (k : Fin 3) (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    wenoLArcLengthRight k dx φ i = wenoLArcLength k.rev dx (mirrorProfile φ i) i := by
  rw [wenoLArcLength_def, ← hjWeno5SubPolyRight_comp_mirror k dx φ i, wenoLArcLengthRight_def,
    polyArcLength_def, polyArcLength_def]
  have hderiv : ∀ x : ℝ,
      (((hjWeno5SubPolyRight k dx φ i).comp
          (Polynomial.C (2 * uniformGridPoint dx i) - Polynomial.X)).derivative.eval x) ^ 2 =
        ((hjWeno5SubPolyRight k dx φ i).derivative.eval (2 * uniformGridPoint dx i - x)) ^ 2 :=
    fun x ↦ by
      simp only [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_C,
        Polynomial.derivative_X, zero_sub, Polynomial.eval_mul, Polynomial.eval_neg,
        Polynomial.eval_one, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X]; ring
  simp_rw [hderiv]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun y ↦ Real.sqrt (1 + ((hjWeno5SubPolyRight k dx φ i).derivative.eval y) ^ 2))
    (2 * uniformGridPoint dx i) (a := uniformGridPoint dx (i - 1)) (b := uniformGridPoint dx i)
  have ha : 2 * uniformGridPoint dx i - uniformGridPoint dx (i - 1) =
      uniformGridPoint dx (i + 1) := by
    simp only [uniformGridPoint_def, Int.cast_sub, Int.cast_add, Int.cast_one]; ring
  rw [ha, show 2 * uniformGridPoint dx i - uniformGridPoint dx i = uniformGridPoint dx i by ring]
    at hsub
  exact hsub.symm

/-- Mirror symmetry of the right-biased smoothness indicators. -/
theorem wenoLBetaRight_eq_mirror (k : Fin 3) (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    wenoLBetaRight k dx φ i = wenoLBeta k.rev dx (mirrorProfile φ i) i := by
  rw [wenoLBetaRight_def, wenoLBeta_def, wenoLArcLengthRight_eq_mirror]

/-- Mirror symmetry of the right-biased nonlinear weights. -/
theorem wenoLWeightRight_eq_mirror (ε dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    wenoLWeightRight ε dx φ i k = wenoLWeightLeft ε dx (mirrorProfile φ i) i k.rev := by
  have hα : ∀ l : Fin 3,
      wenoRawWeight ε (hjWeno5LinearWeightsRight l) (wenoLBetaRight l dx φ i) =
        wenoRawWeight ε (hjWeno5LinearWeights l.rev)
          (wenoLBeta l.rev dx (mirrorProfile φ i) i) :=
    fun l ↦ by
      rw [wenoRawWeight_def, wenoRawWeight_def, hjWeno5LinearWeightsRight_apply,
        wenoLBetaRight_eq_mirror]
  rw [wenoLWeightRight_def, wenoLWeightLeft_def, wenoWeights_apply, wenoWeights_apply, hα k]
  congr 1; simp_rw [hα]
  exact sum_fin3_rev (fun l ↦ wenoRawWeight ε (hjWeno5LinearWeights l)
    (wenoLBeta l dx (mirrorProfile φ i) i))

/-- Complete consistency between mirror-reflected right reconstruction and direct right-biased
arc-length WENO reconstruction over $[x_i, x_{i+1}]$. -/
theorem wenoLDerivRight_eq_sum_right (ε dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    wenoLDerivRight ε dx φ i = ∑ k : Fin 3, wenoLWeightRight ε dx φ i k *
      (hjWeno5SubPolyRight k dx φ i).eval (uniformGridPoint dx i) := by
  rw [wenoLDerivRight_def, wenoLDerivLeft_def]
  have hterm : ∀ k : Fin 3, wenoLWeightRight ε dx φ i k *
      (hjWeno5SubPolyRight k dx φ i).eval (uniformGridPoint dx i) =
      wenoLWeightLeft ε dx (mirrorProfile φ i) i k.rev *
        (hjWeno5SubPolyLeft k.rev dx (mirrorProfile φ i) i).eval (uniformGridPoint dx i) :=
    fun k ↦ by
      rw [wenoLWeightRight_eq_mirror, hjWeno5SubPolyRight_eval_mirror, ← mirrorProfile_def]
  simp_rw [hterm]; exact (sum_fin3_rev _).symm

private lemma eps_add_wenoLBeta_pos {ε dx : ℝ} (hε : 0 ≤ ε) (hdx : 0 < dx)
    (φ : ℤ → ℝ) (i : ℤ) (l : Fin 3) : 0 < ε + wenoLBeta l dx φ i :=
  add_pos_of_nonneg_of_pos hε (wenoLBeta_pos hdx l φ i)

/-- Strict positivity of `wenoLWeightLeft` for all $\Delta x > 0$ and $\varepsilon \ge 0$. -/
theorem wenoLWeightLeft_pos {ε dx : ℝ} (hε : 0 ≤ ε) (hdx : 0 < dx)
    (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) : 0 < wenoLWeightLeft ε dx φ i k :=
  wenoWeights_pos_of_add_pos hjWeno5LinearWeights_pos (eps_add_wenoLBeta_pos hε hdx φ i) k

/-- Strict upper bound `wenoLWeightLeft ε dx φ i k < 1` for $\Delta x > 0$ and
$\varepsilon \ge 0$. -/
theorem wenoLWeightLeft_lt_one {ε dx : ℝ} (hε : 0 ≤ ε) (hdx : 0 < dx)
    (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) : wenoLWeightLeft ε dx φ i k < 1 :=
  wenoWeights_lt_one_of_add_pos (by decide) hjWeno5LinearWeights_pos
    (eps_add_wenoLBeta_pos hε hdx φ i) k

/-- Partition of unity $\sum_{k=0}^2 \omega_k^- = 1$ for `wenoLWeightLeft` ($\Delta x > 0$,
$\varepsilon \ge 0$). -/
theorem sum_wenoLWeightLeft_eq_one {ε dx : ℝ} (hε : 0 ≤ ε) (hdx : 0 < dx)
    (φ : ℤ → ℝ) (i : ℤ) : ∑ k : Fin 3, wenoLWeightLeft ε dx φ i k = 1 :=
  sum_wenoWeights_eq_one_of_add_pos (by decide) hjWeno5LinearWeights_pos
    (eps_add_wenoLBeta_pos hε hdx φ i)

/-- Exact reduction of `wenoLWeightLeft` to `hjWeno5LinearWeights` on polynomials
of degree $\le 3$. -/
theorem wenoLWeightLeft_poly_deg_le_three {ε dx : ℝ} (hε : 0 ≤ ε) (hdx : 0 < dx)
    {f : ℝ[X]} (hf : f.natDegree ≤ 3) (i : ℤ) (k : Fin 3) :
    wenoLWeightLeft ε dx (fun j ↦ f.eval (uniformGridPoint dx j)) i k =
      hjWeno5LinearWeights k := by
  let β₀ := (polyArcLength (uniformGridPoint dx (i - 1)) (uniformGridPoint dx i) f.derivative) ^ 2
  have hβ : ∀ l : Fin 3, wenoLBeta l dx (fun j ↦ f.eval (uniformGridPoint dx j)) i = β₀ :=
    fun l ↦ by rw [wenoLBeta_def, wenoLArcLength_poly_deg_le_three hdx.ne' hf l i]
  have hβ₀_pos : 0 < ε + β₀ := by
    rw [← hβ 0]; exact add_pos_of_nonneg_of_pos hε (wenoLBeta_pos hdx 0 _ i)
  exact wenoWeights_eq_of_beta_eq sum_hjWeno5LinearWeights_eq_one hβ₀_pos hβ k

/-- Exact derivative recovery of `wenoLDerivLeft` on polynomial profiles of degree $\le 3$. -/
theorem wenoLDerivLeft_poly_deg_le_three {ε dx : ℝ} (hε : 0 ≤ ε) (hdx : 0 < dx)
    {f : ℝ[X]} (hf : f.natDegree ≤ 3) (i : ℤ) :
    wenoLDerivLeft ε dx (fun j ↦ f.eval (uniformGridPoint dx j)) i =
      f.derivative.eval (uniformGridPoint dx i) := by
  rw [wenoLDerivLeft_def]
  simp_rw [wenoLWeightLeft_poly_deg_le_three hε hdx hf i,
    hjWeno5SubPolyLeft_eval_poly_exact hdx.ne' _ hf i, ← Finset.sum_mul,
    sum_hjWeno5LinearWeights_eq_one, one_mul]

/-- Exact derivative recovery of `wenoLDerivRight` on polynomial profiles of degree $\le 3$. -/
theorem wenoLDerivRight_poly_deg_le_three {ε dx : ℝ} (hε : 0 ≤ ε) (hdx : 0 < dx)
    {f : ℝ[X]} (hf : f.natDegree ≤ 3) (i : ℤ) :
    wenoLDerivRight ε dx (fun j ↦ f.eval (uniformGridPoint dx j)) i =
      f.derivative.eval (uniformGridPoint dx i) := by
  let g : ℝ[X] := -(f.comp (Polynomial.C (2 * uniformGridPoint dx i) - Polynomial.X))
  have hg_deg : g.natDegree ≤ 3 := by
    dsimp only [g]; rw [Polynomial.natDegree_neg]
    have hlin : (Polynomial.C (2 * uniformGridPoint dx i) - Polynomial.X).natDegree ≤ 1 := by
      rw [sub_eq_add_neg, add_comm, ← neg_one_mul, ← Polynomial.C_1, ← Polynomial.C_neg]
      exact natDegree_affine_le_one (-1) (2 * uniformGridPoint dx i)
    exact Polynomial.natDegree_comp_le.trans (by nlinarith)
  have hprof : mirrorProfile (fun j ↦ f.eval (uniformGridPoint dx j)) i =
      fun j ↦ g.eval (uniformGridPoint dx j) := by
    ext j
    simp only [mirrorProfile_apply, g, Polynomial.eval_neg, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, uniformGridPoint_def,
      Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    congr 2; ring
  rw [wenoLDerivRight_def, hprof, wenoLDerivLeft_poly_deg_le_three hε hdx hg_deg i]
  simp only [g, Polynomial.derivative_neg, Polynomial.derivative_comp, Polynomial.derivative_sub,
    Polynomial.derivative_C, Polynomial.derivative_X, zero_sub, Polynomial.eval_neg,
    Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X]; ring_nf

/-- On any constant profile $j \mapsto c$, `wenoLDerivLeft` vanishes identically. -/
@[simp] theorem wenoLDerivLeft_const (ε dx c : ℝ) (i : ℤ) :
    wenoLDerivLeft ε dx (fun _ ↦ c) i = 0 := by
  rw [wenoLDerivLeft_def, Fin.sum_univ_three, hjWeno5SubPolyLeft_eval_zero,
    hjWeno5SubPolyLeft_eval_one, hjWeno5SubPolyLeft_eval_two]; simp [fwdDiff_const]

/-- On any constant profile $j \mapsto c$, `wenoLDerivRight` vanishes identically. -/
@[simp] theorem wenoLDerivRight_const (ε dx c : ℝ) (i : ℤ) :
    wenoLDerivRight ε dx (fun _ ↦ c) i = 0 := by
  rw [wenoLDerivRight_def]; exact wenoLDerivLeft_const ε dx (-c) i

/-- Vertical-translation invariance of `wenoLDerivLeft`. -/
theorem wenoLDerivLeft_add_const (ε dx : ℝ) (φ : ℤ → ℝ) (c : ℝ) (i : ℤ) :
    wenoLDerivLeft ε dx (fun j ↦ φ j + c) i = wenoLDerivLeft ε dx φ i := by
  have hβ : (fun l ↦ wenoLBeta l dx (fun j ↦ φ j + c) i) = fun l ↦ wenoLBeta l dx φ i := by
    ext l; rw [wenoLBeta_def, wenoLBeta_def, wenoLArcLength_add_const]
  have hfd : fwdDiff dx (fun j ↦ φ j + c) = fwdDiff dx φ := by
    ext j; rw [fwdDiff_def, fwdDiff_def]; ring
  rw [wenoLDerivLeft_def, wenoLDerivLeft_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [wenoLWeightLeft_def, wenoLWeightLeft_def, hβ, hjWeno5SubPolyLeft_def,
      hjWeno5SubPolyLeft_def, hfd]

/-- Vertical-translation invariance of `wenoLDerivRight`. -/
theorem wenoLDerivRight_add_const (ε dx : ℝ) (φ : ℤ → ℝ) (c : ℝ) (i : ℤ) :
    wenoLDerivRight ε dx (fun j ↦ φ j + c) i = wenoLDerivRight ε dx φ i := by
  have hmir : mirrorProfile (fun j ↦ φ j + c) i = fun j ↦ mirrorProfile φ i j + (-c) := by
    ext j; simp only [mirrorProfile_apply]; ring
  rw [wenoLDerivRight_def, wenoLDerivRight_def, hmir, wenoLDerivLeft_add_const]

/-- Exact centered deviation identity between `wenoLDerivLeft` and the fifth-order linear stencil
around any reference slope $c \in \mathbb{R}$. -/
theorem wenoLDerivLeft_sub_linear {ε dx : ℝ} (hε : 0 ≤ ε) (hdx : 0 < dx)
    (φ : ℤ → ℝ) (i : ℤ) (c : ℝ) :
    wenoLDerivLeft ε dx φ i - (hjWeno5PolyLeft dx φ i).eval (uniformGridPoint dx i) =
      ∑ k : Fin 3, (wenoLWeightLeft ε dx φ i k - hjWeno5LinearWeights k) *
        ((hjWeno5SubPolyLeft k dx φ i).eval (uniformGridPoint dx i) - c) := by
  have hsum_zero :
      ∑ k : Fin 3, (wenoLWeightLeft ε dx φ i k - hjWeno5LinearWeights k) * c = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_wenoLWeightLeft_eq_one hε hdx φ i,
      sum_hjWeno5LinearWeights_eq_one, sub_self, zero_mul]
  rw [wenoLDerivLeft_def, ← sum_hjWeno5LinearWeights_mul_subPolyLeft_eval dx φ i,
    ← Finset.sum_sub_distrib, ← sub_zero (∑ x : Fin 3, _), ← hsum_zero, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma one_lt_arcLength_sq_of_deriv_eval_zero_ne {P : ℝ[X]}
    (hne : P.derivative.eval 0 ≠ 0) : 1 < (polyArcLength (-1) 0 P) ^ 2 := by
  refine one_lt_pow₀ ?_ (by decide)
  rw [polyArcLength_def]
  have hcont : Continuous (fun x : ℝ ↦ Real.sqrt (1 + (P.derivative.eval x) ^ 2) - 1) := by
    fun_prop
  have hnonneg : ∀ x : ℝ, 0 ≤ Real.sqrt (1 + (P.derivative.eval x) ^ 2) - 1 := fun x ↦ by
    have hsq := sq_nonneg (P.derivative.eval x)
    linarith [Real.le_sqrt_of_sq_le (show (1 : ℝ) ^ 2 ≤ 1 + (P.derivative.eval x) ^ 2 by linarith)]
  have hpos0 : 0 < Real.sqrt (1 + (P.derivative.eval 0) ^ 2) - 1 := by
    have hsq : 0 < (P.derivative.eval 0) ^ 2 := sq_pos_of_ne_zero hne
    linarith [Real.lt_sqrt_of_sq_lt (show (1 : ℝ) ^ 2 < 1 + (P.derivative.eval 0) ^ 2 by linarith)]
  have hint_pos : 0 < ∫ x in (-1 : ℝ)..0, (Real.sqrt (1 + (P.derivative.eval x) ^ 2) - 1) :=
    intervalIntegral.integral_pos (by norm_num) hcont.continuousOn
      (fun x _ ↦ hnonneg x) ⟨0, ⟨by norm_num, by norm_num⟩, hpos0⟩
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ Real.sqrt (1 + (P.derivative.eval x) ^ 2))
      MeasureTheory.volume (-1) 0 := (by fun_prop : Continuous _).intervalIntegrable (-1) 0
  rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const] at hint_pos
  linarith [show ∫ _ in (-1 : ℝ)..0, (1 : ℝ) = 1 by simp]

/-- Non-oscillatory kink weight-suppression witness: for $\varphi_j = \max(0, j)$ at $i = 0$,
$\Delta x = 1$, and $\varepsilon = 10^{-6}$, the smooth substencil ($k = 0$, $\beta_0^{\mathcal{L}}
= 1$) satisfies $\beta_0^{\mathcal{L}} < \beta_1^{\mathcal{L}}, \beta_2^{\mathcal{L}}$, is
amplified above $d_0$, and strictly dominates the kinked substencil $k = 2$ ($\omega_2^- <
\omega_0^-$ despite $d_0 = 1/10 < 3/10 = d_2$). -/
theorem wenoLWeightLeft_kink_smooth_gt :
    let φ : ℤ → ℝ := fun j ↦ max 0 (j : ℝ)
    let ε : ℝ := 1 / 1000000
    wenoLBeta 0 1 φ 0 = 1 ∧ 1 < wenoLBeta 1 1 φ 0 ∧ 1 < wenoLBeta 2 1 φ 0 ∧
      hjWeno5LinearWeights 0 < wenoLWeightLeft ε 1 φ 0 0 ∧
      wenoLWeightLeft ε 1 φ 0 2 < wenoLWeightLeft ε 1 φ 0 0 := by
  intro φ ε
  have hgrid_m1 : uniformGridPoint 1 (0 - 1) = -1 := by simp [uniformGridPoint_def]
  have hβ0 : wenoLBeta 0 1 φ 0 = 1 := by
    have hpoly0 : hjWeno5SubPolyLeft 0 1 φ 0 = 0 := by
      rw [hjWeno5SubPolyLeft_def]; dsimp only
      have hd1 : fwdDiff 1 φ (0 - 3) = 0 := by simp [φ, fwdDiff_def]
      have hd2 : fwdDiff 1 φ (0 - 2) = 0 := by simp [φ, fwdDiff_def]
      have hd3 : fwdDiff 1 φ (0 - 1) = 0 := by simp [φ, fwdDiff_def]
      rw [hd1, hd2, hd3]; simp
    rw [wenoLBeta_def, wenoLArcLength_def, hpoly0, polyArcLength_zero, uniformGridPoint_sub_one_eq]
    norm_num
  have hβ1 : 1 < wenoLBeta 1 1 φ 0 := by
    rw [wenoLBeta_def, wenoLArcLength_def, hgrid_m1, uniformGridPoint_zero]
    refine one_lt_arcLength_sq_of_deriv_eval_zero_ne ?_
    have hsh := hjWeno5SubPolyLeft_deriv_shift_one one_ne_zero φ 0 0
    simp only [uniformGridPoint_zero, zero_mul, add_zero, φ] at hsh; rw [hsh]; norm_num
  have hβ2 : 1 < wenoLBeta 2 1 φ 0 := by
    rw [wenoLBeta_def, wenoLArcLength_def, hgrid_m1, uniformGridPoint_zero]
    refine one_lt_arcLength_sq_of_deriv_eval_zero_ne ?_
    have hsh := hjWeno5SubPolyLeft_deriv_shift_two one_ne_zero φ 0 0
    simp only [uniformGridPoint_zero, zero_mul, add_zero, φ] at hsh; rw [hsh]; norm_num
  have hβ2_ge : (289 / 100 : ℝ) ≤ wenoLBeta 2 1 φ 0 := by
    have hL2 : (17 / 10 : ℝ) ≤ wenoLArcLength 2 1 φ 0 := by
      rw [wenoLArcLength_def, hgrid_m1, uniformGridPoint_zero, polyArcLength_def]
      have hderiv2 : ∀ x : ℝ, (hjWeno5SubPolyLeft 2 1 φ 0).derivative.eval x = 1 - x := fun x ↦ by
        have hsh := hjWeno5SubPolyLeft_deriv_shift_two one_ne_zero φ 0 x
        simp only [uniformGridPoint_zero, zero_add, mul_one, one_pow, div_one, φ] at hsh
        rw [hsh]; norm_num; ring
      have hanti : ∀ x ∈ Set.uIcc (-1 : ℝ) 0,
          HasDerivAt (fun t : ℝ ↦ (7 / 5) * t - (3 / 10) * t ^ 2) ((7 - 3 * x) / 5) x :=
        fun x _ ↦ (((hasDerivAt_id x).const_mul (7 / 5 : ℝ)).sub
          ((hasDerivAt_pow 2 x).const_mul (3 / 10 : ℝ))).congr_deriv (by ring)
      have hlin_int : (17 / 10 : ℝ) ≤ ∫ x in (-1 : ℝ)..0, ((7 - 3 * x) / 5 : ℝ) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
          ((by fun_prop : Continuous _).intervalIntegrable (-1) 0)]; norm_num
      refine hlin_int.trans (intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop : Continuous _).intervalIntegrable (-1) 0)
        ((by fun_prop : Continuous _).intervalIntegrable (-1) 0) fun x _ ↦ ?_)
      rw [hderiv2 x]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (4 * x - 1)])
    rw [wenoLBeta_def]
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 17 / 10) hL2 2,
      show (17 / 10 : ℝ) ^ 2 = 289 / 100 by norm_num]
  have hε_pos : 0 < ε := by norm_num [ε]
  let a0 := 1 / (ε + 1) ^ 2
  have hα0 : wenoRawWeight ε (hjWeno5LinearWeights 0) (wenoLBeta 0 1 φ 0) =
      hjWeno5LinearWeights 0 * a0 := by rw [wenoRawWeight_def, hβ0, div_eq_mul_one_div]
  have hα_lt : ∀ k : Fin 3, 1 < wenoLBeta k 1 φ 0 →
      wenoRawWeight ε (hjWeno5LinearWeights k) (wenoLBeta k 1 φ 0) <
        hjWeno5LinearWeights k * a0 :=
    fun k hk ↦ by
      rw [wenoRawWeight_def, div_eq_mul_one_div]
      exact mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt (by positivity)
        (pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)))
        (hjWeno5LinearWeights_pos k)
  have hS_pos :
      0 < ∑ l : Fin 3, wenoRawWeight ε (hjWeno5LinearWeights l) (wenoLBeta l 1 φ 0) :=
    sum_wenoRawWeight_pos_of_add_pos (by decide) hjWeno5LinearWeights_pos
      (eps_add_wenoLBeta_pos hε_pos.le zero_lt_one φ 0)
  have hS_lt :
      (∑ l : Fin 3, wenoRawWeight ε (hjWeno5LinearWeights l) (wenoLBeta l 1 φ 0)) <
        a0 := by
    rw [Fin.sum_univ_three, hα0]
    have hd_sum :
        hjWeno5LinearWeights 0 + hjWeno5LinearWeights 1 + hjWeno5LinearWeights 2 = 1 := by
      simpa [Fin.sum_univ_three] using sum_hjWeno5LinearWeights_eq_one
    linarith [hα_lt 1 hβ1, hα_lt 2 hβ2,
      show hjWeno5LinearWeights 0 * a0 + hjWeno5LinearWeights 1 * a0 +
          hjWeno5LinearWeights 2 * a0 = a0 by
        rw [← add_mul, ← add_mul, hd_sum, one_mul]]
  have hw0_gt : hjWeno5LinearWeights 0 < wenoLWeightLeft ε 1 φ 0 0 := by
    rw [wenoLWeightLeft_def, wenoWeights_apply, lt_div_iff₀ hS_pos, hα0]
    exact mul_lt_mul_of_pos_left hS_lt (hjWeno5LinearWeights_pos 0)
  have hw2_lt_w0 : wenoLWeightLeft ε 1 φ 0 2 < wenoLWeightLeft ε 1 φ 0 0 := by
    rw [wenoLWeightLeft_def, wenoLWeightLeft_def, wenoWeights_apply, wenoWeights_apply]
    refine div_lt_div_of_pos_right ?_ hS_pos
    rw [wenoRawWeight_def, wenoRawWeight_def, hjWeno5LinearWeights_zero,
      hjWeno5LinearWeights_two, hβ0,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [pow_le_pow_left₀ (by positivity) (show ε + 289 / 100 ≤ ε + wenoLBeta 2 1 φ 0 by
      linarith) 2, show (3 / 10 : ℝ) * (ε + 1) ^ 2 < (1 / 10 : ℝ) * (ε + 289 / 100) ^ 2 by
      norm_num [ε]]
  exact ⟨hβ0, hβ1, hβ2, hw0_gt, hw2_lt_w0⟩

end WenoLWeightsAndReconstructions

/-! ### 3. 1D/2D Lax–Friedrichs Semi-Discrete Operators and TVD-RK3 Time Stepping -/
section SemiDiscreteAndRK3

/-- 1D semi-discrete Lax–Friedrichs WENO-$\mathcal{L}$ spatial operator
$\mathrm{L}(\varphi)_i = -\widehat{H}(\varphi_{x,i}^+, \varphi_{x,i}^-)$ for
$\varphi_t + H(\varphi_x) = 0$. -/
noncomputable def wenoLSemiDiscrete1D (H : ℝ → ℝ) (α ε dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ :=
  -hjLaxFriedrichsHamiltonian H α (wenoLDerivRight ε dx φ i) (wenoLDerivLeft ε dx φ i)

theorem wenoLSemiDiscrete1D_def (H : ℝ → ℝ) (α ε dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    wenoLSemiDiscrete1D H α ε dx φ i =
      -hjLaxFriedrichsHamiltonian H α (wenoLDerivRight ε dx φ i) (wenoLDerivLeft ε dx φ i) := rfl

/-- Exact evaluation of `wenoLSemiDiscrete1D` on any constant profile $j \mapsto c$. -/
@[simp] theorem wenoLSemiDiscrete1D_const (H : ℝ → ℝ) (α ε dx c : ℝ) (i : ℤ) :
    wenoLSemiDiscrete1D H α ε dx (fun _ ↦ c) i = -H 0 := by
  rw [wenoLSemiDiscrete1D_def, wenoLDerivRight_const, wenoLDerivLeft_const,
    hjLaxFriedrichsHamiltonian_consistent]

/-- Exact evaluation of `wenoLSemiDiscrete1D` on an affine profile $j \mapsto a x_j + b$. -/
theorem wenoLSemiDiscrete1D_affine {ε dx : ℝ} (hε : 0 ≤ ε) (hdx : 0 < dx)
    (H : ℝ → ℝ) (α a b : ℝ) (i : ℤ) :
    wenoLSemiDiscrete1D H α ε dx (fun j ↦ a * uniformGridPoint dx j + b) i = -H a := by
  let f : ℝ[X] := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hf_eval : (fun j ↦ a * uniformGridPoint dx j + b) =
      fun j ↦ f.eval (uniformGridPoint dx j) := by ext j; simp [f]
  rw [wenoLSemiDiscrete1D_def, hf_eval,
    wenoLDerivRight_poly_deg_le_three hε hdx (natDegree_affine_le_three a b) i,
    wenoLDerivLeft_poly_deg_le_three hε hdx (natDegree_affine_le_three a b) i,
    show f.derivative.eval (uniformGridPoint dx i) = a by simp [f],
    hjLaxFriedrichsHamiltonian_consistent]

/-- 2D dimension-by-dimension semi-discrete Lax–Friedrichs WENO-$\mathcal{L}$ spatial operator
for $\varphi_t + H(\varphi_x, \varphi_y) = 0$. -/
noncomputable def wenoLSemiDiscrete2D (H : ℝ → ℝ → ℝ) (αx αy ε dx dy : ℝ)
    (φ : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  -hjLaxFriedrichsHamiltonian2D H αx αy
    (wenoLDerivRight ε dx (fun i' ↦ φ (i', ij.2)) ij.1)
    (wenoLDerivLeft ε dx (fun i' ↦ φ (i', ij.2)) ij.1)
    (wenoLDerivRight ε dy (fun j' ↦ φ (ij.1, j')) ij.2)
    (wenoLDerivLeft ε dy (fun j' ↦ φ (ij.1, j')) ij.2)

theorem wenoLSemiDiscrete2D_def (H : ℝ → ℝ → ℝ) (αx αy ε dx dy : ℝ)
    (φ : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    wenoLSemiDiscrete2D H αx αy ε dx dy φ ij = -hjLaxFriedrichsHamiltonian2D H αx αy
      (wenoLDerivRight ε dx (fun i' ↦ φ (i', ij.2)) ij.1)
      (wenoLDerivLeft ε dx (fun i' ↦ φ (i', ij.2)) ij.1)
      (wenoLDerivRight ε dy (fun j' ↦ φ (ij.1, j')) ij.2)
      (wenoLDerivLeft ε dy (fun j' ↦ φ (ij.1, j')) ij.2) := rfl

/-- Exact evaluation of `wenoLSemiDiscrete2D` on any constant 2D profile $(i, j) \mapsto c$. -/
@[simp] theorem wenoLSemiDiscrete2D_const (H : ℝ → ℝ → ℝ) (αx αy ε dx dy c : ℝ) (ij : ℤ × ℤ) :
    wenoLSemiDiscrete2D H αx αy ε dx dy (fun _ ↦ c) ij = -H 0 0 := by
  rw [wenoLSemiDiscrete2D_def, wenoLDerivRight_const, wenoLDerivLeft_const,
    wenoLDerivRight_const, wenoLDerivLeft_const, hjLaxFriedrichsHamiltonian2D_consistent]

/-- Exact evaluation of `wenoLSemiDiscrete2D` on any planar 2D profile
$(i, j) \mapsto a x_i + b y_j + c$ ($\Delta x > 0$, $\Delta y > 0$, $\varepsilon \ge 0$). -/
theorem wenoLSemiDiscrete2D_affine {ε dx dy : ℝ} (hε : 0 ≤ ε) (hdx : 0 < dx) (hdy : 0 < dy)
    (H : ℝ → ℝ → ℝ) (αx αy a b c : ℝ) (ij : ℤ × ℤ) :
    wenoLSemiDiscrete2D H αx αy ε dx dy
        (fun pq ↦ a * uniformGridPoint dx pq.1 + b * uniformGridPoint dy pq.2 + c) ij = -H a b := by
  let fx : ℝ[X] := Polynomial.C a * Polynomial.X + Polynomial.C (b * uniformGridPoint dy ij.2 + c)
  let fy : ℝ[X] := Polynomial.C b * Polynomial.X + Polynomial.C (a * uniformGridPoint dx ij.1 + c)
  have hfx_eval : (fun i' ↦ a * uniformGridPoint dx i' + b * uniformGridPoint dy ij.2 + c) =
      fun i' ↦ fx.eval (uniformGridPoint dx i') := by
    ext i'
    simp only [fx, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hfy_eval : (fun j' ↦ a * uniformGridPoint dx ij.1 + b * uniformGridPoint dy j' + c) =
      fun j' ↦ fy.eval (uniformGridPoint dy j') := by
    ext j'
    simp only [fy, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  rw [wenoLSemiDiscrete2D_def, hfx_eval, hfy_eval,
    wenoLDerivRight_poly_deg_le_three hε hdx (natDegree_affine_le_three a _) ij.1,
    wenoLDerivLeft_poly_deg_le_three hε hdx (natDegree_affine_le_three a _) ij.1,
    wenoLDerivRight_poly_deg_le_three hε hdy (natDegree_affine_le_three b _) ij.2,
    wenoLDerivLeft_poly_deg_le_three hε hdy (natDegree_affine_le_three b _) ij.2,
    show fx.derivative.eval (uniformGridPoint dx ij.1) = a by simp [fx],
    show fy.derivative.eval (uniformGridPoint dy ij.2) = b by simp [fy],
    hjLaxFriedrichsHamiltonian2D_consistent]

/-- One step of the optimal 3-stage, 3rd-order TVD (Shu–Osher SSP) Runge–Kutta time integrator on
any real vector space $V$ (applicable both to 1D profiles `ℤ → ℝ` and 2D profiles `ℤ × ℤ → ℝ`). -/
noncomputable def tvdRK3Step {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (dt : ℝ) (φ : V) : V :=
  shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt φ 3

theorem tvdRK3Step_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (dt : ℝ) (φ : V) :
    tvdRK3Step L dt φ = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt φ 3 := rfl

/-- Explicit three-stage Shu–Osher representation of `tvdRK3Step`:
$\varphi_1 = \varphi + \Delta t\,\mathrm{L}(\varphi)$,
$\varphi_2 = \tfrac{3}{4}\varphi + \tfrac{1}{4}(\varphi_1 + \Delta t\,\mathrm{L}(\varphi_1))$,
and $\varphi^{n+1} = \tfrac{1}{3}\varphi + \tfrac{2}{3}(\varphi_2 +
\Delta t\,\mathrm{L}(\varphi_2))$. -/
theorem tvdRK3Step_eq_stages {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (dt : ℝ) (φ : V) :
    let φ₁ := φ + dt • L φ
    let φ₂ := (3 / 4 : ℝ) • φ + (1 / 4 : ℝ) • (φ₁ + dt • L φ₁)
    tvdRK3Step L dt φ = (1 / 3 : ℝ) • φ + (2 / 3 : ℝ) • (φ₂ + dt • L φ₂) := by
  intro φ₁ φ₂
  have hstage := (ButcherTableau.isStageSolution_iff_forall).mp
    (shuOsherRK3Tableau_isStageSolution L dt φ)
  have hs1 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt φ 1 = φ₁ := by
    have h1 := (hstage 1).symm
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      shuOsherRK3Tableau_matrix_one_zero, shuOsherRK3Tableau_matrix_of_le (le_refl (1 : Fin 3)),
      shuOsherRK3Tableau_matrix_of_le (by decide : (1 : Fin 3) ≤ 2),
      one_smul, zero_smul, add_zero, shuOsherStages_zero] at h1
    exact h1
  have hs2 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt φ 2 = φ₂ := by
    have h2 := (hstage 2).symm
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
      shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)),
      zero_smul, add_zero, shuOsherStages_zero, hs1] at h2
    rw [h2]; dsimp only [φ₂, φ₁]; module
  rw [tvdRK3Step_def, shuOsherStages_three_eq_stageOut, ButcherTableau.stageOut_apply,
    Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherRK3Tableau_weights_zero,
    shuOsherRK3Tableau_weights_one, shuOsherRK3Tableau_weights_two, shuOsherStages_zero, hs1, hs2]
  dsimp only [φ₂, φ₁]; module

/-- Third-order classical Butcher consistency and stage readout equivalence for `tvdRK3Step`. -/
theorem tvdRK3Step_order_three {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (dt : ℝ) (φ : V) :
    shuOsherRK3Tableau.IsOrderThree ∧
      shuOsherRK3Tableau.IsStageSolution L dt φ
        (fun i : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt φ i) ∧
      tvdRK3Step L dt φ = shuOsherRK3Tableau.stageOut L dt φ
        (fun i : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt φ i) :=
  ⟨shuOsherRK3Tableau_isOrderThree, shuOsherRK3Tableau_isStageSolution L dt φ,
    shuOsherStages_three_eq_stageOut L dt φ⟩

/-- Strong stability preservation (TVD/SSP property) of `tvdRK3Step` for convex functionals. -/
theorem tvdRK3Step_strong_stability {V : Type*} [AddCommGroup V] [Module ℝ V]
    {J : V → ℝ} {L : V → V} {τ_FE dt : ℝ} (φ : V) (hJ : ConvexOn ℝ Set.univ J)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ u : V, J (forwardEulerStep L τ u) ≤ J u)
    (hdt_nonneg : 0 ≤ dt) (hdt_le : dt ≤ τ_FE) : J (tvdRK3Step L dt φ) ≤ J φ := by
  rw [tvdRK3Step_def]; exact (shuOsherRK3_strong_stability φ hJ hFE hdt_nonneg hdt_le).2

/-- Stationarity of constant states under a full WENO-$\mathcal{L}$ + TVD-RK3 step when
$H(0) = 0$. -/
theorem tvdRK3Step_wenoLSemiDiscrete1D_const {H : ℝ → ℝ} (hH0 : H 0 = 0) (α ε dx dt c : ℝ) :
    tvdRK3Step (wenoLSemiDiscrete1D H α ε dx) dt (fun _ ↦ c) = fun _ ↦ c := by
  have hL0 : wenoLSemiDiscrete1D H α ε dx (fun _ ↦ c) = 0 := by
    ext i; simp [wenoLSemiDiscrete1D_const, hH0]
  have hstages := tvdRK3Step_eq_stages (wenoLSemiDiscrete1D H α ε dx) dt (fun _ ↦ c)
  change tvdRK3Step (wenoLSemiDiscrete1D H α ε dx) dt (fun _ ↦ c) = _ at hstages
  rw [hstages]; simp only [hL0, smul_zero, add_zero]
  have hcomb : (3 / 4 : ℝ) • (fun _ : ℤ ↦ c) + (1 / 4 : ℝ) • (fun _ : ℤ ↦ c) = fun _ ↦ c := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hcomb, hL0, smul_zero, add_zero]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Exact planar-wave propagation under a full WENO-$\mathcal{L}$ + TVD-RK3 time step: for
$\varphi_j = a x_j + b$ ($\Delta x > 0$, $\varepsilon \ge 0$), one TVD-RK3 step produces
$\varphi_j^{n+1} = a x_j + b - \Delta t\,H(a)$ identically. -/
theorem tvdRK3Step_wenoLSemiDiscrete1D_affine {ε dx : ℝ} (hε : 0 ≤ ε) (hdx : 0 < dx)
    (H : ℝ → ℝ) (α dt a b : ℝ) (j : ℤ) :
    tvdRK3Step (wenoLSemiDiscrete1D H α ε dx) dt (fun k ↦ a * uniformGridPoint dx k + b) j =
      a * uniformGridPoint dx j + b - dt * H a := by
  let L := wenoLSemiDiscrete1D H α ε dx
  have haff : ∀ c : ℝ, L (fun k ↦ a * uniformGridPoint dx k + c) = fun _ ↦ -H a := fun c ↦ by
    ext k; exact wenoLSemiDiscrete1D_affine hε hdx H α a c k
  let φ₀ : ℤ → ℝ := fun k ↦ a * uniformGridPoint dx k + b
  have hφ1 : φ₀ + dt • L φ₀ = fun k ↦ a * uniformGridPoint dx k + (b - dt * H a) := by
    rw [haff b]; ext k; simp only [φ₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hL1 : L (φ₀ + dt • L φ₀) = fun _ ↦ -H a := by rw [hφ1]; exact haff (b - dt * H a)
  let φ₂ := (3 / 4 : ℝ) • φ₀ + (1 / 4 : ℝ) • ((φ₀ + dt • L φ₀) + dt • L (φ₀ + dt • L φ₀))
  have hφ2 : φ₂ = fun k ↦ a * uniformGridPoint dx k + (b - (1 / 2) * dt * H a) := by
    dsimp only [φ₂]; rw [hL1, hφ1]; ext k
    simp only [φ₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hL2 : L φ₂ = fun _ ↦ -H a := by rw [hφ2]; exact haff (b - (1 / 2) * dt * H a)
  have hstep := congrFun (tvdRK3Step_eq_stages L dt φ₀) j
  change tvdRK3Step L dt φ₀ j = ((1 / 3 : ℝ) • φ₀ + (2 / 3 : ℝ) • (φ₂ + dt • L φ₂)) j at hstep
  rw [hstep, hL2, hφ2]; simp only [φ₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

end SemiDiscreteAndRK3

end Papers.arxiv_1909_13263
