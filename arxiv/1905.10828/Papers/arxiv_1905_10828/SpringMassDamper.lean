module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The Spring-Mass-Damper System and First-Order Euler Integrators

Formalization of the scalar spring-mass-damper model and the spectral stability analysis of the
explicit, semi-implicit (symplectic), and implicit Euler integration schemes from Section 3 of
Evan M. Drumwright, *An Unconditionally Stable First-Order Constraint Solver for Multibody Systems*
(`arXiv:1905.10828v1`, 2019-05-26, `wafr.tex`).

## Main declarations

- **Continuous spring-mass-damper dynamics**:
  - `Papers.arxiv_1905_10828.springDamperForce` (`springDamperForce_def`,
    `springDamperForce_apply`, `springDamperForce_zero_zero`).
  - `Papers.arxiv_1905_10828.secondOrderODE_iff_firstOrder`,
    `Papers.arxiv_1905_10828.secondOrderODE_iff_forceForm`: equivalence of the second-order ODE
    $m \ddot{x} + b \dot{x} + k x = f$, the canonical first-order system
    $v = \dot{x}$, $\dot{v} = (f - b v - k x)/m$, and the constraint-force form
    $m \dot{v} = \lambda + f$ with $\lambda = -k x - b v$.
- **Exact $2 \times 2$ complex eigenvalues and the Schur–Cohn criterion**:
  - `Papers.arxiv_1905_10828.IsComplexEigenvalue` (`isComplexEigenvalue_def`,
    `isComplexEigenvalue_iff_det_eq_zero`, `isComplexEigenvalue_iff_quadratic`).
  - `Papers.arxiv_1905_10828.schurCohn_lt_one_iff`,
    `Papers.arxiv_1905_10828.exists_root_norm_gt_one_of_det_gt_one`,
    `Papers.arxiv_1905_10828.exists_real_root_lt_neg_one`,
    `Papers.arxiv_1905_10828.exists_real_root_gt_one`.
- **Explicit Euler integrator**:
  - `Papers.arxiv_1905_10828.explicitEulerStep`, `Papers.arxiv_1905_10828.explicitEulerMatrix`,
    `Papers.arxiv_1905_10828.explicitEulerStep_zero_eq_mulVec`,
    `Papers.arxiv_1905_10828.det_explicitEulerMatrix`,
    `Papers.arxiv_1905_10828.trace_explicitEulerMatrix`.
  - `Papers.arxiv_1905_10828.explicitEuler_strictlyStable_iff`,
    `Papers.arxiv_1905_10828.explicitEuler_undamped_unstable`,
    `Papers.arxiv_1905_10828.explicitEuler_fig1_b1_unstable`,
    `Papers.arxiv_1905_10828.explicitEuler_fig1_b10_unitCircle`,
    `Papers.arxiv_1905_10828.explicitEuler_fig1_b2e5_stable`,
    `Papers.arxiv_1905_10828.explicitEuler_fig1_b21e4_unstable`.
- **Semi-implicit (symplectic) Euler integrator**:
  - `Papers.arxiv_1905_10828.semiImplicitEulerStep`,
    `Papers.arxiv_1905_10828.semiImplicitEulerStep_iff`,
    `Papers.arxiv_1905_10828.semiImplicitEulerMatrix`,
    `Papers.arxiv_1905_10828.semiImplicitEulerStep_zero_eq_mulVec`,
    `Papers.arxiv_1905_10828.det_semiImplicitEulerMatrix`,
    `Papers.arxiv_1905_10828.det_semiImplicitEulerMatrix_undamped`,
    `Papers.arxiv_1905_10828.trace_semiImplicitEulerMatrix`.
  - `Papers.arxiv_1905_10828.semiImplicitEuler_strictlyStable_iff`,
    `Papers.arxiv_1905_10828.semiImplicitEuler_undamped_unitCircle`,
    `Papers.arxiv_1905_10828.semiImplicitEuler_unstable_of_gt`,
    `Papers.arxiv_1905_10828.semiImplicitEuler_fig2_k1e6_stable`,
    `Papers.arxiv_1905_10828.semiImplicitEuler_fig2_k1e7_unstable`.
- **Implicit Euler integrator, unconditional stability, and $L$-stability**:
  - `Papers.arxiv_1905_10828.implicitEulerStep`, `Papers.arxiv_1905_10828.implicitEulerStep_iff`,
    `Papers.arxiv_1905_10828.implicitEulerMatrix`,
    `Papers.arxiv_1905_10828.implicitEulerStep_zero_eq_mulVec`,
    `Papers.arxiv_1905_10828.det_implicitEulerMatrix`,
    `Papers.arxiv_1905_10828.trace_implicitEulerMatrix`.
  - `Papers.arxiv_1905_10828.implicitEuler_strictlyStable`,
    `Papers.arxiv_1905_10828.implicitEuler_zero_stiffness_eigenvalues`,
    `Papers.arxiv_1905_10828.implicitEulerStabilityFn`,
    `Papers.arxiv_1905_10828.norm_implicitEulerStabilityFn_lt_one`,
    `Papers.arxiv_1905_10828.tendsto_implicitEulerStabilityFn_zero`,
    `Papers.arxiv_1905_10828.implicitEulerMatrix_tendsto_zero`,
    `Papers.arxiv_1905_10828.implicitEuler_fig3_h1e5_stable`,
    `Papers.arxiv_1905_10828.implicitEuler_fig3_h1e2_stable`.

## Source correspondence

- `wafr.tex` (`arXiv:1905.10828v1`, Section 3 and Section 3.1):
  - Continuous mass-spring-damper dynamics (Eqs. (3)–(6), lines 141, 145, 157–158):
    `springDamperForce`, `secondOrderODE_iff_firstOrder`, `secondOrderODE_iff_forceForm`.
  - Explicit Euler update, iteration matrix, and Figure 1 cases
    (Eqs. (7)–(10), Fig. 1, lines 165–166, 170–178, 179–188):
    `explicitEulerStep`, `explicitEulerMatrix`, `explicitEuler_strictlyStable_iff`,
    `explicitEuler_undamped_unstable`, and the four Figure 1 parameter theorems.
  - Semi-implicit (symplectic) Euler update and Figure 2 cases
    (Eqs. (11)–(12), Fig. 2, lines 193–194, 196–204):
    `semiImplicitEulerStep`, `semiImplicitEulerMatrix`,
    `semiImplicitEuler_strictlyStable_iff`, `semiImplicitEuler_undamped_unitCircle`,
    `semiImplicitEuler_unstable_of_gt`, and the two Figure 2 parameter theorems.
  - Implicit Euler update, unconditional stability, $L$-stability, and Figure 3 cases
    (Eqs. (13)–(14), Fig. 3, lines 209–210, 212–219):
    `implicitEulerStep`, `implicitEulerMatrix`, `implicitEuler_strictlyStable`,
    `implicitEuler_zero_stiffness_eigenvalues`, `implicitEulerStabilityFn`,
    `norm_implicitEulerStabilityFn_lt_one`, `tendsto_implicitEulerStabilityFn_zero`,
    `implicitEulerMatrix_tendsto_zero`, and the two Figure 3 parameter theorems.
-/

@[expose] public section

open scoped Matrix Topology

namespace Papers.arxiv_1905_10828

/-! ### Continuous Spring-Mass-Damper Dynamics -/

/-- The linear spring-damper force $\lambda = -k x - b v$ for stiffness $k$, viscous damping $b$,
position $x$, and velocity $v$. -/
def springDamperForce (b k x v : ℝ) : ℝ := -k * x - b * v

lemma springDamperForce_def (b k x v : ℝ) :
    springDamperForce b k x v = -k * x - b * v := rfl

@[simp, grind =] lemma springDamperForce_apply (b k x v : ℝ) :
    springDamperForce b k x v = -k * x - b * v := rfl

lemma springDamperForce_zero_zero (b k : ℝ) :
    springDamperForce b k 0 0 = 0 := by simp

/-- Equivalence of the second-order spring-mass-damper ODE
$m \ddot{x}(t) + b \dot{x}(t) + k x(t) = f(t)$ and the canonical first-order system
$\dot{x}(t) = v(t)$, $\dot{v}(t) = (f(t) - b v(t) - k x(t)) / m$ for nonzero mass `m ≠ 0`. -/
theorem secondOrderODE_iff_firstOrder {m b k t : ℝ} {x v f : ℝ → ℝ} (hm : m ≠ 0) :
    (∃ a : ℝ, HasDerivAt x (v t) t ∧ HasDerivAt v a t ∧ m * a + b * v t + k * x t = f t) ↔
      (HasDerivAt x (v t) t ∧ HasDerivAt v ((f t - b * v t - k * x t) / m) t) := by
  refine ⟨fun ⟨a, hx, hv, hode⟩ ↦ ?_, fun ⟨hx, hv⟩ ↦ ?_⟩
  · have ha : a = (f t - b * v t - k * x t) / m := (eq_div_iff hm).mpr (by linarith)
    exact ⟨hx, ha ▸ hv⟩
  · refine ⟨(f t - b * v t - k * x t) / m, hx, hv, ?_⟩
    have hmul : m * ((f t - b * v t - k * x t) / m) = f t - b * v t - k * x t :=
      mul_div_cancel₀ _ hm
    linarith

/-- Equivalence of the second-order spring-mass-damper ODE
$m \ddot{x}(t) + b \dot{x}(t) + k x(t) = f(t)$ and the constraint-force first-order form
$\dot{x}(t) = v(t)$, $m \dot{v}(t) = \lambda(t) + f(t)$ with
$\lambda(t) = \mathrm{springDamperForce}\, b\, k\, (x\, t)\, (v\, t)$. -/
theorem secondOrderODE_iff_forceForm {m b k t : ℝ} {x v f : ℝ → ℝ} :
    (∃ a : ℝ, HasDerivAt x (v t) t ∧ HasDerivAt v a t ∧ m * a + b * v t + k * x t = f t) ↔
      (∃ a : ℝ, HasDerivAt x (v t) t ∧ HasDerivAt v a t ∧
        m * a = springDamperForce b k (x t) (v t) + f t) := by
  simp only [springDamperForce_def]
  exact ⟨fun ⟨a, hx, hv, hode⟩ ↦ ⟨a, hx, hv, by linarith⟩,
    fun ⟨a, hx, hv, hode⟩ ↦ ⟨a, hx, hv, by linarith⟩⟩

/-! ### Complex Eigenvalues of Real $2 \times 2$ Matrices and Schur–Cohn Stability -/

/-- `μ : ℂ` is a complex eigenvalue of a real $2 \times 2$ matrix `A` if there exists a nonzero
complex vector `v : Fin 2 → ℂ` with `A.map Complex.ofReal *ᵥ v = μ • v`. -/
def IsComplexEigenvalue (A : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) : Prop :=
  ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ A.map Complex.ofReal *ᵥ v = μ • v

lemma isComplexEigenvalue_def (A : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    IsComplexEigenvalue A μ =
      ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ A.map Complex.ofReal *ᵥ v = μ • v := rfl

/-- `μ : ℂ` is a complex eigenvalue of `A : Matrix (Fin 2) (Fin 2) ℝ` if and only if
`det (A.map Complex.ofReal - μ • 1) = 0`. -/
@[simp, grind =]
theorem isComplexEigenvalue_iff_det_eq_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    IsComplexEigenvalue A μ ↔ (A.map Complex.ofReal - μ • 1).det = 0 := by
  rw [isComplexEigenvalue_def, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun ⟨v, hv, hAv⟩ ↦ ⟨v, hv, ?_⟩, fun ⟨v, hv, hAv⟩ ↦ ⟨v, hv, ?_⟩⟩
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv, sub_self]
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hAv
    exact hAv

/-- `μ : ℂ` is a complex eigenvalue of `A : Matrix (Fin 2) (Fin 2) ℝ` if and only if `μ` satisfies
the characteristic quadratic equation `μ ^ 2 - A.trace * μ + A.det = 0`. -/
theorem isComplexEigenvalue_iff_quadratic (A : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    IsComplexEigenvalue A μ ↔ μ ^ 2 - (A.trace : ℂ) * μ + (A.det : ℂ) = 0 := by
  rw [isComplexEigenvalue_iff_det_eq_zero, Matrix.det_fin_two, Matrix.det_fin_two,
    Matrix.trace_fin_two]
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
    Fin.isValue, smul_eq_mul, ↓reduceIte, mul_one, zero_ne_one, mul_zero, sub_zero,
    one_ne_zero, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  constructor <;> intro h <;> linear_combination h

private lemma norm_sq_eq_of_real_quad_nonreal {T D : ℝ} {μ : ℂ}
    (hquad : μ ^ 2 - (T : ℂ) * μ + (D : ℂ) = 0) (him : μ.im ≠ 0) :
    ‖μ‖ ^ 2 = D ∧ 2 * μ.re = T := by
  have hre := congrArg Complex.re hquad
  have him_eq := congrArg Complex.im hquad
  simp only [Complex.add_re, Complex.sub_re, sq, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre
  simp only [Complex.add_im, Complex.sub_im, sq, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at him_eq
  have h2re : 2 * μ.re = T := by
    rcases mul_eq_zero.mp (show μ.im * (2 * μ.re - T) = 0 by linarith) with h0 | h0
    · exact absurd h0 him
    · linarith
  have hnorm : ‖μ‖ ^ 2 = μ.re * μ.re + μ.im * μ.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  exact ⟨by linear_combination hnorm - hre + μ.re * h2re, h2re⟩

private lemma real_quad_of_im_zero {T D : ℝ} {μ : ℂ}
    (hquad : μ ^ 2 - (T : ℂ) * μ + (D : ℂ) = 0) (him : μ.im = 0) :
    μ.re ^ 2 - T * μ.re + D = 0 ∧ ‖μ‖ = |μ.re| := by
  have hre := congrArg Complex.re hquad
  simp only [Complex.add_re, Complex.sub_re, sq, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero, Complex.zero_re, him, mul_zero] at hre
  have hnorm : ‖μ‖ = |μ.re| := by
    have hμ : μ = (μ.re : ℂ) := by apply Complex.ext <;> simp [him]
    conv_lhs => rw [hμ]
    rw [Complex.norm_real, Real.norm_eq_abs]
  exact ⟨by linear_combination hre, hnorm⟩

private lemma norm_sq_eq_of_disc_neg {T D : ℝ} {μ : ℂ}
    (hquad : μ ^ 2 - (T : ℂ) * μ + (D : ℂ) = 0) (hΔ : T ^ 2 - 4 * D < 0) :
    ‖μ‖ ^ 2 = D := by
  have him : μ.im ≠ 0 := by
    intro him0
    obtain ⟨hr, _⟩ := real_quad_of_im_zero hquad him0
    have hsq : 0 ≤ (2 * μ.re - T) ^ 2 := sq_nonneg _
    linarith
  exact (norm_sq_eq_of_real_quad_nonreal hquad him).1

private lemma real_root_plus_eq {T D : ℝ} (hΔ : 0 ≤ T ^ 2 - 4 * D) :
    let r : ℝ := (T + Real.sqrt (T ^ 2 - 4 * D)) / 2
    (r : ℂ) ^ 2 - (T : ℂ) * (r : ℂ) + (D : ℂ) = 0 := by
  dsimp only
  have hs : Real.sqrt (T ^ 2 - 4 * D) ^ 2 = T ^ 2 - 4 * D := Real.sq_sqrt hΔ
  have hr : ((T + Real.sqrt (T ^ 2 - 4 * D)) / 2) ^ 2 -
      T * ((T + Real.sqrt (T ^ 2 - 4 * D)) / 2) + D = 0 := by
    linear_combination (1 / 4 : ℝ) * hs
  exact_mod_cast hr

private lemma real_root_minus_eq {T D : ℝ} (hΔ : 0 ≤ T ^ 2 - 4 * D) :
    let r : ℝ := (T - Real.sqrt (T ^ 2 - 4 * D)) / 2
    (r : ℂ) ^ 2 - (T : ℂ) * (r : ℂ) + (D : ℂ) = 0 := by
  dsimp only
  have hs : Real.sqrt (T ^ 2 - 4 * D) ^ 2 = T ^ 2 - 4 * D := Real.sq_sqrt hΔ
  have hr : ((T - Real.sqrt (T ^ 2 - 4 * D)) / 2) ^ 2 -
      T * ((T - Real.sqrt (T ^ 2 - 4 * D)) / 2) + D = 0 := by
    linear_combination (1 / 4 : ℝ) * hs
  exact_mod_cast hr

private lemma complex_root_of_disc_neg {T D : ℝ} (hΔ : T ^ 2 - 4 * D < 0) :
    let μ : ℂ := ⟨T / 2, Real.sqrt (4 * D - T ^ 2) / 2⟩
    μ ^ 2 - (T : ℂ) * μ + (D : ℂ) = 0 ∧ ‖μ‖ ^ 2 = D := by
  have hs_pos : 0 < Real.sqrt (4 * D - T ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hs : Real.sqrt (4 * D - T ^ 2) ^ 2 = 4 * D - T ^ 2 := Real.sq_sqrt (by linarith)
  let μ : ℂ := ⟨T / 2, Real.sqrt (4 * D - T ^ 2) / 2⟩
  have hμ : μ ^ 2 - (T : ℂ) * μ + (D : ℂ) = 0 := by
    apply Complex.ext
    · simp only [μ, Complex.add_re, Complex.sub_re, sq, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re]
      rw [← sq T]
      linear_combination -(1 / 4 : ℝ) * hs
    · simp only [μ, Complex.add_im, Complex.sub_im, sq, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im]
      ring
  exact ⟨hμ, norm_sq_eq_of_disc_neg hμ hΔ⟩

private lemma le_sqrt_of_sq_le {a x : ℝ} (hx : 0 ≤ x) (h : a ^ 2 ≤ x) :
    a ≤ Real.sqrt x := by
  by_cases ha : 0 ≤ a
  · nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
  · linarith [Real.sqrt_nonneg x]

private lemma lt_sqrt_of_sq_lt {a x : ℝ} (hx : 0 ≤ x) (h : a ^ 2 < x) :
    a < Real.sqrt x := by
  by_cases ha : 0 ≤ a
  · nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
  · linarith [Real.sqrt_pos.mpr (lt_of_le_of_lt (sq_nonneg a) h)]

/-- **Schur–Cohn criterion for real quadratics**: every complex root `μ` of
`μ ^ 2 - T * μ + D = 0` satisfies `‖μ‖ < 1` if and only if `D < 1` and `|T| < 1 + D`. -/
theorem schurCohn_lt_one_iff (T D : ℝ) :
    (∀ μ : ℂ, μ ^ 2 - (T : ℂ) * μ + (D : ℂ) = 0 → ‖μ‖ < 1) ↔
      D < 1 ∧ |T| < 1 + D := by
  constructor
  · intro hall
    have hD_lt : D < 1 := by
      by_cases hΔ : 0 ≤ T ^ 2 - 4 * D
      · have hs : Real.sqrt (T ^ 2 - 4 * D) ^ 2 = T ^ 2 - 4 * D := Real.sq_sqrt hΔ
        let r₁ : ℝ := (T + Real.sqrt (T ^ 2 - 4 * D)) / 2
        let r₂ : ℝ := (T - Real.sqrt (T ^ 2 - 4 * D)) / 2
        have h1 : |r₁| < 1 := by
          simpa [Complex.norm_real, Real.norm_eq_abs] using hall r₁ (real_root_plus_eq hΔ)
        have h2 : |r₂| < 1 := by
          simpa [Complex.norm_real, Real.norm_eq_abs] using hall r₂ (real_root_minus_eq hΔ)
        have hprod : r₁ * r₂ = D := by
          dsimp only [r₁, r₂]; linear_combination -(1 / 4 : ℝ) * hs
        have habs : |D| < 1 := by
          rw [← hprod, abs_mul]; nlinarith [abs_nonneg r₁, abs_nonneg r₂]
        exact (abs_lt.mp habs).2
      · push Not at hΔ
        obtain ⟨hμ, hsq⟩ := complex_root_of_disc_neg hΔ
        have hnorm := hall _ hμ
        nlinarith [norm_nonneg (⟨T / 2, Real.sqrt (4 * D - T ^ 2) / 2⟩ : ℂ)]
    refine ⟨hD_lt, abs_lt.mpr ⟨?_, ?_⟩⟩
    · by_contra hle
      push Not at hle
      have hΔ : 0 ≤ T ^ 2 - 4 * D := by linarith [sq_nonneg (T + 2)]
      let r : ℝ := (T - Real.sqrt (T ^ 2 - 4 * D)) / 2
      have hnorm : |r| < 1 := by
        simpa [Complex.norm_real, Real.norm_eq_abs] using hall r (real_root_minus_eq hΔ)
      have hs_ge : T + 2 ≤ Real.sqrt (T ^ 2 - 4 * D) := le_sqrt_of_sq_le hΔ (by linarith)
      have hr_le : r ≤ -1 := by dsimp only [r]; linarith
      linarith [abs_of_nonpos (show r ≤ 0 by linarith)]
    · by_contra hle
      push Not at hle
      have hΔ : 0 ≤ T ^ 2 - 4 * D := by linarith [sq_nonneg (T - 2)]
      let r : ℝ := (T + Real.sqrt (T ^ 2 - 4 * D)) / 2
      have hnorm : |r| < 1 := by
        simpa [Complex.norm_real, Real.norm_eq_abs] using hall r (real_root_plus_eq hΔ)
      have hs_ge : 2 - T ≤ Real.sqrt (T ^ 2 - 4 * D) := le_sqrt_of_sq_le hΔ (by linarith)
      have hr_ge : 1 ≤ r := by dsimp only [r]; linarith
      linarith [abs_of_nonneg (show 0 ≤ r by linarith)]
  · rintro ⟨hD, hT⟩ μ hquad
    rw [abs_lt] at hT
    by_cases him : μ.im = 0
    · obtain ⟨hr, hnorm⟩ := real_quad_of_im_zero hquad him
      rw [hnorm, abs_lt]
      constructor
      · by_contra hle
        push Not at hle
        have hval : (μ.re + 1) * (μ.re - (T + 1)) = -(1 + T + D) := by nlinarith
        have hprod : 0 ≤ (μ.re + 1) * (μ.re - (T + 1)) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith) (by nlinarith)
        linarith
      · by_contra hle
        push Not at hle
        have hval : (μ.re - 1) * (μ.re - (T - 1)) = -(1 - T + D) := by nlinarith
        have hprod : 0 ≤ (μ.re - 1) * (μ.re - (T - 1)) :=
          mul_nonneg (by linarith) (by nlinarith)
        linarith
    · have hsq : ‖μ‖ ^ 2 = D := (norm_sq_eq_of_real_quad_nonreal hquad him).1
      nlinarith [norm_nonneg μ]

/-- If `1 < D`, then the real quadratic `μ ^ 2 - T * μ + D = 0` has a complex root with
`1 < ‖μ‖`. -/
theorem exists_root_norm_gt_one_of_det_gt_one {T D : ℝ} (hD : 1 < D) :
    ∃ μ : ℂ, μ ^ 2 - (T : ℂ) * μ + (D : ℂ) = 0 ∧ 1 < ‖μ‖ := by
  by_cases hΔ : 0 ≤ T ^ 2 - 4 * D
  · have hs : Real.sqrt (T ^ 2 - 4 * D) ^ 2 = T ^ 2 - 4 * D := Real.sq_sqrt hΔ
    let r₁ : ℝ := (T + Real.sqrt (T ^ 2 - 4 * D)) / 2
    let r₂ : ℝ := (T - Real.sqrt (T ^ 2 - 4 * D)) / 2
    have hprod : r₁ * r₂ = D := by dsimp only [r₁, r₂]; linear_combination -(1 / 4 : ℝ) * hs
    by_cases h1 : 1 < |r₁|
    · exact ⟨r₁, real_root_plus_eq hΔ, by simpa [Complex.norm_real, Real.norm_eq_abs] using h1⟩
    · refine ⟨r₂, real_root_minus_eq hΔ, ?_⟩
      simp only [Complex.norm_real, Real.norm_eq_abs]
      have hmul : |r₁| * |r₂| = |D| := by rw [← abs_mul, hprod]
      have hDabs : 1 < |D| := by rw [abs_of_pos (by linarith)]; exact hD
      push Not at h1
      nlinarith [abs_nonneg r₁, abs_nonneg r₂]
  · push Not at hΔ
    obtain ⟨hμ, hsq⟩ := complex_root_of_disc_neg hΔ
    exact ⟨⟨T / 2, Real.sqrt (4 * D - T ^ 2) / 2⟩, hμ,
      by nlinarith [norm_nonneg (⟨T / 2, Real.sqrt (4 * D - T ^ 2) / 2⟩ : ℂ)]⟩

/-- If `1 + T + D < 0`, then `μ ^ 2 - T * μ + D = 0` has a real root `r < -1`
(hence `1 < ‖(r : ℂ)‖`). -/
theorem exists_real_root_lt_neg_one {T D : ℝ} (h : 1 + T + D < 0) :
    ∃ r : ℝ, r < -1 ∧ (r : ℂ) ^ 2 - (T : ℂ) * (r : ℂ) + (D : ℂ) = 0 := by
  have hΔ : 0 < T ^ 2 - 4 * D := by linarith [sq_nonneg (T + 2)]
  refine ⟨(T - Real.sqrt (T ^ 2 - 4 * D)) / 2, ?_, real_root_minus_eq hΔ.le⟩
  linarith [lt_sqrt_of_sq_lt hΔ.le (show (T + 2) ^ 2 < T ^ 2 - 4 * D by linarith)]

/-- If `1 - T + D < 0`, then `μ ^ 2 - T * μ + D = 0` has a real root `1 < r`. -/
theorem exists_real_root_gt_one {T D : ℝ} (h : 1 - T + D < 0) :
    ∃ r : ℝ, 1 < r ∧ (r : ℂ) ^ 2 - (T : ℂ) * (r : ℂ) + (D : ℂ) = 0 := by
  have hΔ : 0 < T ^ 2 - 4 * D := by linarith [sq_nonneg (T - 2)]
  refine ⟨(T + Real.sqrt (T ^ 2 - 4 * D)) / 2, ?_, real_root_plus_eq hΔ.le⟩
  linarith [lt_sqrt_of_sq_lt hΔ.le (show (2 - T) ^ 2 < T ^ 2 - 4 * D by linarith)]

/-! ### Explicit Euler Integration -/

/-- One step of the explicit Euler update rule for the spring-mass-damper system:
$x_1 = x_0 + h v_0$, $v_1 = v_0 + \frac{h}{m}(f - b v_0 - k x_0)$. -/
noncomputable def explicitEulerStep (m b k h f x₀ v₀ : ℝ) : ℝ × ℝ :=
  (x₀ + h * v₀, v₀ + (h / m) * (f - b * v₀ - k * x₀))

lemma explicitEulerStep_def (m b k h f x₀ v₀ : ℝ) :
    explicitEulerStep m b k h f x₀ v₀ =
      (x₀ + h * v₀, v₀ + (h / m) * (f - b * v₀ - k * x₀)) := rfl

@[simp, grind =] lemma explicitEulerStep_fst (m b k h f x₀ v₀ : ℝ) :
    (explicitEulerStep m b k h f x₀ v₀).1 = x₀ + h * v₀ := rfl

@[simp, grind =] lemma explicitEulerStep_snd (m b k h f x₀ v₀ : ℝ) :
    (explicitEulerStep m b k h f x₀ v₀).2 = v₀ + (h / m) * (f - b * v₀ - k * x₀) := rfl

/-- The $2 \times 2$ explicit Euler iteration matrix
$A = \begin{bmatrix} 1 & h \\ -hk/m & 1 - hb/m \end{bmatrix}$ for the unforced ($f = 0$)
spring-mass-damper system. -/
noncomputable def explicitEulerMatrix (m b k h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => h
    | 1, 0 => -h * k / m
    | 1, 1 => 1 - h * b / m

lemma explicitEulerMatrix_def (m b k h : ℝ) :
    explicitEulerMatrix m b k h =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => h
        | 1, 0 => -h * k / m
        | 1, 1 => 1 - h * b / m := rfl

@[simp, grind =] lemma explicitEulerMatrix_00 (m b k h : ℝ) :
    explicitEulerMatrix m b k h 0 0 = 1 := rfl

@[simp, grind =] lemma explicitEulerMatrix_01 (m b k h : ℝ) :
    explicitEulerMatrix m b k h 0 1 = h := rfl

@[simp, grind =] lemma explicitEulerMatrix_10 (m b k h : ℝ) :
    explicitEulerMatrix m b k h 1 0 = -h * k / m := rfl

@[simp, grind =] lemma explicitEulerMatrix_11 (m b k h : ℝ) :
    explicitEulerMatrix m b k h 1 1 = 1 - h * b / m := rfl

/-- For zero external force `f = 0`, `explicitEulerStep` coincides with matrix-vector
multiplication by `explicitEulerMatrix m b k h`. -/
theorem explicitEulerStep_zero_eq_mulVec (m b k h x₀ v₀ : ℝ) :
    let y₀ : Fin 2 → ℝ := ![x₀, v₀]
    let y₁ := explicitEulerMatrix m b k h *ᵥ y₀
    explicitEulerStep m b k h 0 x₀ v₀ = (y₁ 0, y₁ 1) := by
  ext
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [explicitEulerStep_snd, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.isValue, explicitEulerMatrix_10, explicitEulerMatrix_11, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- Determinant of the explicit Euler iteration matrix:
$\det A = 1 - \frac{hb}{m} + \frac{h^2 k}{m}$. -/
@[simp, grind =]
theorem det_explicitEulerMatrix (m b k h : ℝ) :
    (explicitEulerMatrix m b k h).det = 1 - h * b / m + h ^ 2 * k / m := by
  rw [Matrix.det_fin_two]
  simp only [Fin.isValue, explicitEulerMatrix_00, explicitEulerMatrix_11,
    explicitEulerMatrix_01, explicitEulerMatrix_10]
  ring

/-- Trace of the explicit Euler iteration matrix: $\mathrm{tr}(A) = 2 - \frac{hb}{m}$. -/
@[simp, grind =]
theorem trace_explicitEulerMatrix (m b k h : ℝ) :
    (explicitEulerMatrix m b k h).trace = 2 - h * b / m := by
  rw [Matrix.trace_fin_two]
  simp only [Fin.isValue, explicitEulerMatrix_00, explicitEulerMatrix_11]
  ring

/-- **Exact spectral stability characterization for explicit Euler**: for `m > 0`, `k > 0`, `h > 0`,
and any real damping `b`, every complex eigenvalue `μ` of `explicitEulerMatrix m b k h` satisfies
`‖μ‖ < 1` if and only if `h * k < b` and `2 * h * b - h ^ 2 * k < 4 * m`. -/
theorem explicitEuler_strictlyStable_iff {m b k h : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hh : 0 < h) :
    (∀ μ : ℂ, IsComplexEigenvalue (explicitEulerMatrix m b k h) μ → ‖μ‖ < 1) ↔
      h * k < b ∧ 2 * h * b - h ^ 2 * k < 4 * m := by
  have hiff :
      (∀ μ : ℂ, IsComplexEigenvalue (explicitEulerMatrix m b k h) μ → ‖μ‖ < 1) ↔
        (explicitEulerMatrix m b k h).det < 1 ∧
          |(explicitEulerMatrix m b k h).trace| < 1 + (explicitEulerMatrix m b k h).det := by
    simp_rw [isComplexEigenvalue_iff_quadratic]; exact schurCohn_lt_one_iff _ _
  rw [hiff, det_explicitEulerMatrix, trace_explicitEulerMatrix, abs_lt]
  have h1 : 1 - h * b / m + h ^ 2 * k / m < 1 ↔ h * k < b := by
    have hmul : (h ^ 2 * k - h * b) / m < 0 ↔ h * k < b := by
      rw [div_lt_iff₀ hm, zero_mul]
      exact ⟨fun hlt ↦ by nlinarith, fun hlt ↦ by nlinarith⟩
    have heq : 1 - h * b / m + h ^ 2 * k / m - 1 = (h ^ 2 * k - h * b) / m := by ring
    exact ⟨fun hlt ↦ hmul.mp (by linarith), fun hlt ↦ by linarith [hmul.mpr hlt]⟩
  have h2 : -(1 + (1 - h * b / m + h ^ 2 * k / m)) < 2 - h * b / m ↔
      2 * h * b - h ^ 2 * k < 4 * m := by
    have heq : (2 - h * b / m) + (1 + (1 - h * b / m + h ^ 2 * k / m)) =
        (4 * m - (2 * h * b - h ^ 2 * k)) / m := by field_simp [hm.ne']; ring
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · have hpos : 0 < (4 * m - (2 * h * b - h ^ 2 * k)) / m := by linarith
      rw [lt_div_iff₀ hm, zero_mul] at hpos; linarith
    · linarith [div_pos (show 0 < 4 * m - (2 * h * b - h ^ 2 * k) by linarith) hm]
  have h3 : 2 - h * b / m < 1 + (1 - h * b / m + h ^ 2 * k / m) := by
    have hpos : 0 < h ^ 2 * k / m := by positivity
    linarith
  exact ⟨fun ⟨hd, ht1, _⟩ ↦ ⟨h1.mp hd, h2.mp ht1⟩,
    fun ⟨hk1, hk2⟩ ↦ ⟨h1.mpr hk1, h2.mpr hk2, h3⟩⟩

/-- **Unconditional instability of undamped explicit Euler**: when `b = 0`, `m > 0`, `k > 0`,
and `h > 0`, every complex eigenvalue `μ` of `explicitEulerMatrix m 0 k h` satisfies
`‖μ‖ ^ 2 = 1 + h ^ 2 * k / m` and hence `1 < ‖μ‖`, for every step size `h > 0`. -/
theorem explicitEuler_undamped_unstable {m k h : ℝ} (hm : 0 < m) (hk : 0 < k) (hh : 0 < h) :
    ∀ μ : ℂ, IsComplexEigenvalue (explicitEulerMatrix m 0 k h) μ →
      ‖μ‖ ^ 2 = 1 + h ^ 2 * k / m ∧ 1 < ‖μ‖ := by
  intro μ hμ
  rw [isComplexEigenvalue_iff_quadratic, det_explicitEulerMatrix,
    trace_explicitEulerMatrix] at hμ
  simp only [mul_zero, zero_div, sub_zero] at hμ
  have hpos : 0 < h ^ 2 * k / m := by positivity
  have hsq : ‖μ‖ ^ 2 = 1 + h ^ 2 * k / m := norm_sq_eq_of_disc_neg hμ (by linarith)
  exact ⟨hsq, by nlinarith [norm_nonneg μ]⟩

/-- Section 3.1 / Figure 1 case (`m = 1, h = 10⁻⁵, k = 10⁶, b = 1`): explicit Euler is unstable. -/
theorem explicitEuler_fig1_b1_unstable :
    ∃ μ : ℂ, IsComplexEigenvalue (explicitEulerMatrix 1 1 (10 ^ 6) (10 ^ (-5 : ℤ))) μ ∧
      1 < ‖μ‖ := by
  obtain ⟨μ, hq, hnorm⟩ := exists_root_norm_gt_one_of_det_gt_one
    (T := (explicitEulerMatrix 1 1 (10 ^ 6) (10 ^ (-5 : ℤ))).trace)
    (D := (explicitEulerMatrix 1 1 (10 ^ 6) (10 ^ (-5 : ℤ))).det)
    (by rw [det_explicitEulerMatrix]; norm_num)
  exact ⟨μ, (isComplexEigenvalue_iff_quadratic _ μ).mpr hq, hnorm⟩

/-- Section 3.1 case (`m = 1, h = 10⁻⁵, k = 10⁶, b = 10`): all complex eigenvalues of explicit
Euler lie marginally on the unit circle (`‖μ‖ = 1`). -/
theorem explicitEuler_fig1_b10_unitCircle :
    ∀ μ : ℂ, IsComplexEigenvalue (explicitEulerMatrix 1 10 (10 ^ 6) (10 ^ (-5 : ℤ))) μ →
      ‖μ‖ = 1 := by
  intro μ hμ
  rw [isComplexEigenvalue_iff_quadratic, det_explicitEulerMatrix,
    trace_explicitEulerMatrix] at hμ
  have hsq : ‖μ‖ ^ 2 = _ := norm_sq_eq_of_disc_neg hμ (by norm_num)
  have hD : (1 - (10 : ℝ) ^ (-5 : ℤ) * 10 / 1 + ((10 : ℝ) ^ (-5 : ℤ)) ^ 2 * (10 ^ 6) / 1) = 1 := by
    norm_num
  rw [hD] at hsq
  nlinarith [norm_nonneg μ]

/-- Section 3.1 / Figure 1 case (`m = 1, h = 10⁻⁵, k = 10⁶, b = 2 × 10⁵`): explicit Euler is
strictly stable. -/
theorem explicitEuler_fig1_b2e5_stable :
    ∀ μ : ℂ, IsComplexEigenvalue (explicitEulerMatrix 1 (2 * 10 ^ 5) (10 ^ 6) (10 ^ (-5 : ℤ))) μ →
      ‖μ‖ < 1 := by
  rw [explicitEuler_strictlyStable_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Section 3.1 / Figure 1 case (`m = 1, h = 10⁻⁵, k = 10⁶, b = 2.1 × 10⁵`): explicit Euler is
unstable. -/
theorem explicitEuler_fig1_b21e4_unstable :
    ∃ μ : ℂ,
      IsComplexEigenvalue (explicitEulerMatrix 1 (21 * 10 ^ 4) (10 ^ 6) (10 ^ (-5 : ℤ))) μ ∧
      1 < ‖μ‖ := by
  obtain ⟨r, hr, hq⟩ := exists_real_root_lt_neg_one
    (T := (explicitEulerMatrix 1 (21 * 10 ^ 4) (10 ^ 6) (10 ^ (-5 : ℤ))).trace)
    (D := (explicitEulerMatrix 1 (21 * 10 ^ 4) (10 ^ 6) (10 ^ (-5 : ℤ))).det)
    (by rw [trace_explicitEulerMatrix, det_explicitEulerMatrix]; norm_num)
  refine ⟨r, (isComplexEigenvalue_iff_quadratic _ r).mpr hq, ?_⟩
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (show r < 0 by linarith)]
  linarith

/-! ### Semi-Implicit (Symplectic) Euler Integration -/

/-- One step of the semi-implicit (symplectic) Euler update rule for the spring-mass-damper
system, solving $v_1 = v_0 + \frac{h}{m}(f - b v_1 - k x_0)$ and $x_1 = x_0 + h v_1$. -/
noncomputable def semiImplicitEulerStep (m b k h f x₀ v₀ : ℝ) : ℝ × ℝ :=
  let v₁ := (m * v₀ + h * (f - k * x₀)) / (m + h * b)
  (x₀ + h * v₁, v₁)

lemma semiImplicitEulerStep_def (m b k h f x₀ v₀ : ℝ) :
    semiImplicitEulerStep m b k h f x₀ v₀ =
      let v₁ := (m * v₀ + h * (f - k * x₀)) / (m + h * b)
      (x₀ + h * v₁, v₁) := rfl

@[simp, grind =] lemma semiImplicitEulerStep_fst (m b k h f x₀ v₀ : ℝ) :
    (semiImplicitEulerStep m b k h f x₀ v₀).1 =
      x₀ + h * ((m * v₀ + h * (f - k * x₀)) / (m + h * b)) := rfl

@[simp, grind =] lemma semiImplicitEulerStep_snd (m b k h f x₀ v₀ : ℝ) :
    (semiImplicitEulerStep m b k h f x₀ v₀).2 =
      (m * v₀ + h * (f - k * x₀)) / (m + h * b) := rfl

/-- When `m ≠ 0` and `m + h * b ≠ 0`, `(x₁, v₁)` satisfies the semi-implicit Euler update
equations $x_1 = x_0 + h v_1$ and $v_1 = v_0 + \frac{h}{m}(f - b v_1 - k x_0)$ if and only if
`(x₁, v₁) = semiImplicitEulerStep m b k h f x₀ v₀`. -/
theorem semiImplicitEulerStep_iff {m b k h f x₀ v₀ x₁ v₁ : ℝ}
    (hm : m ≠ 0) (hd : m + h * b ≠ 0) :
    (x₁ = x₀ + h * v₁ ∧ v₁ = v₀ + (h / m) * (f - b * v₁ - k * x₀)) ↔
      (x₁, v₁) = semiImplicitEulerStep m b k h f x₀ v₀ := by
  rw [Prod.ext_iff, semiImplicitEulerStep_fst, semiImplicitEulerStep_snd]
  dsimp only
  refine ⟨fun ⟨hx, hv⟩ ↦ ?_, fun ⟨hx, hv⟩ ↦ ⟨by rw [hx, hv], ?_⟩⟩
  · have hv₁ : v₁ = (m * v₀ + h * (f - k * x₀)) / (m + h * b) := by
      rw [eq_div_iff hd]
      have hmv := congrArg (m * ·) hv; field_simp [hm] at hmv; linarith
    exact ⟨by rw [hx, hv₁], hv₁⟩
  · rw [hv]; field_simp [hm, hd]; ring

/-- The $2 \times 2$ semi-implicit Euler iteration matrix for the unforced ($f = 0$)
spring-mass-damper system. -/
noncomputable def semiImplicitEulerMatrix (m b k h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 - h ^ 2 * k / (m + h * b)
    | 0, 1 => h * m / (m + h * b)
    | 1, 0 => -h * k / (m + h * b)
    | 1, 1 => m / (m + h * b)

lemma semiImplicitEulerMatrix_def (m b k h : ℝ) :
    semiImplicitEulerMatrix m b k h =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 - h ^ 2 * k / (m + h * b)
        | 0, 1 => h * m / (m + h * b)
        | 1, 0 => -h * k / (m + h * b)
        | 1, 1 => m / (m + h * b) := rfl

@[simp, grind =] lemma semiImplicitEulerMatrix_00 (m b k h : ℝ) :
    semiImplicitEulerMatrix m b k h 0 0 = 1 - h ^ 2 * k / (m + h * b) := rfl

@[simp, grind =] lemma semiImplicitEulerMatrix_01 (m b k h : ℝ) :
    semiImplicitEulerMatrix m b k h 0 1 = h * m / (m + h * b) := rfl

@[simp, grind =] lemma semiImplicitEulerMatrix_10 (m b k h : ℝ) :
    semiImplicitEulerMatrix m b k h 1 0 = -h * k / (m + h * b) := rfl

@[simp, grind =] lemma semiImplicitEulerMatrix_11 (m b k h : ℝ) :
    semiImplicitEulerMatrix m b k h 1 1 = m / (m + h * b) := rfl

/-- For zero external force `f = 0`, `semiImplicitEulerStep` coincides with matrix-vector
multiplication by `semiImplicitEulerMatrix m b k h`. -/
theorem semiImplicitEulerStep_zero_eq_mulVec (m b k h x₀ v₀ : ℝ) :
    let y₀ : Fin 2 → ℝ := ![x₀, v₀]
    let y₁ := semiImplicitEulerMatrix m b k h *ᵥ y₀
    semiImplicitEulerStep m b k h 0 x₀ v₀ = (y₁ 0, y₁ 1) := by
  ext <;>
    simp only [semiImplicitEulerStep_fst, semiImplicitEulerStep_snd, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, semiImplicitEulerMatrix_00, semiImplicitEulerMatrix_01,
      semiImplicitEulerMatrix_10, semiImplicitEulerMatrix_11, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> ring

/-- Determinant of the semi-implicit Euler iteration matrix: $\det A = \frac{m}{m + h b}$. -/
@[simp, grind =]
theorem det_semiImplicitEulerMatrix (m b k h : ℝ) :
    (semiImplicitEulerMatrix m b k h).det = m / (m + h * b) := by
  rw [Matrix.det_fin_two]
  simp only [Fin.isValue, semiImplicitEulerMatrix_00, semiImplicitEulerMatrix_11,
    semiImplicitEulerMatrix_01, semiImplicitEulerMatrix_10]
  ring

/-- In the undamped case (`b = 0`, `m ≠ 0`), the semi-implicit Euler iteration matrix has
unit determinant (area-preserving / symplectic). -/
theorem det_semiImplicitEulerMatrix_undamped {m : ℝ} (hm : m ≠ 0) (k h : ℝ) :
    (semiImplicitEulerMatrix m 0 k h).det = 1 := by
  rw [det_semiImplicitEulerMatrix]; simp [div_self hm]

/-- Trace of the semi-implicit Euler iteration matrix:
$\mathrm{tr}(A) = \frac{2m + h b - h^2 k}{m + h b}$ when `m + h * b ≠ 0`. -/
theorem trace_semiImplicitEulerMatrix {m b k h : ℝ} (hd : m + h * b ≠ 0) :
    (semiImplicitEulerMatrix m b k h).trace = (2 * m + h * b - h ^ 2 * k) / (m + h * b) := by
  rw [Matrix.trace_fin_two]
  simp only [Fin.isValue, semiImplicitEulerMatrix_00, semiImplicitEulerMatrix_11]
  field_simp [hd]; ring

/-- **Exact spectral stability for damped semi-implicit Euler**: for `m > 0`, `h > 0`, `k > 0`,
and `b > 0`, every complex eigenvalue `μ` of `semiImplicitEulerMatrix m b k h` satisfies
`‖μ‖ < 1` if and only if `h ^ 2 * k < 4 * m + 2 * h * b`. -/
theorem semiImplicitEuler_strictlyStable_iff {m b k h : ℝ}
    (hm : 0 < m) (hb : 0 < b) (hk : 0 < k) (hh : 0 < h) :
    (∀ μ : ℂ, IsComplexEigenvalue (semiImplicitEulerMatrix m b k h) μ → ‖μ‖ < 1) ↔
      h ^ 2 * k < 4 * m + 2 * h * b := by
  have hd_pos : 0 < m + h * b := by positivity
  have hiff :
      (∀ μ : ℂ, IsComplexEigenvalue (semiImplicitEulerMatrix m b k h) μ → ‖μ‖ < 1) ↔
        (semiImplicitEulerMatrix m b k h).det < 1 ∧
          |(semiImplicitEulerMatrix m b k h).trace| <
            1 + (semiImplicitEulerMatrix m b k h).det := by
    simp_rw [isComplexEigenvalue_iff_quadratic]; exact schurCohn_lt_one_iff _ _
  rw [hiff, det_semiImplicitEulerMatrix, trace_semiImplicitEulerMatrix hd_pos.ne', abs_lt]
  have hdet : m / (m + h * b) < 1 := (div_lt_one hd_pos).mpr (by nlinarith)
  have ht_upper : (2 * m + h * b - h ^ 2 * k) / (m + h * b) < 1 + m / (m + h * b) := by
    have hdiff : 1 + m / (m + h * b) - (2 * m + h * b - h ^ 2 * k) / (m + h * b) =
        h ^ 2 * k / (m + h * b) := by field_simp [hd_pos.ne']; ring
    have hpos : 0 < h ^ 2 * k / (m + h * b) := by positivity
    linarith
  have ht_lower :
      -(1 + m / (m + h * b)) < (2 * m + h * b - h ^ 2 * k) / (m + h * b) ↔
        h ^ 2 * k < 4 * m + 2 * h * b := by
    have hsum : (2 * m + h * b - h ^ 2 * k) / (m + h * b) + (1 + m / (m + h * b)) =
        (4 * m + 2 * h * b - h ^ 2 * k) / (m + h * b) := by field_simp [hd_pos.ne']; ring
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · have hpos : 0 < (4 * m + 2 * h * b - h ^ 2 * k) / (m + h * b) := by linarith
      rw [lt_div_iff₀ hd_pos, zero_mul] at hpos; linarith
    · linarith [div_pos (show 0 < 4 * m + 2 * h * b - h ^ 2 * k by linarith) hd_pos]
  exact ⟨fun ⟨_, hlo, _⟩ ↦ ht_lower.mp hlo, fun hk_lt ↦ ⟨hdet, ht_lower.mpr hk_lt, ht_upper⟩⟩

/-- **Marginal stability of undamped semi-implicit Euler**: when `b = 0`, `m > 0`, `k > 0`,
`h > 0`, and `h ^ 2 * k < 4 * m`, every complex eigenvalue `μ` of `semiImplicitEulerMatrix m 0 k h`
lies on the unit circle (`‖μ‖ = 1`). -/
theorem semiImplicitEuler_undamped_unitCircle {m k h : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hh : 0 < h) (hstab : h ^ 2 * k < 4 * m) :
    ∀ μ : ℂ, IsComplexEigenvalue (semiImplicitEulerMatrix m 0 k h) μ → ‖μ‖ = 1 := by
  intro μ hμ
  rw [isComplexEigenvalue_iff_quadratic, det_semiImplicitEulerMatrix_undamped hm.ne',
    trace_semiImplicitEulerMatrix (by simp [hm.ne'])] at hμ
  simp only [mul_zero, add_zero] at hμ
  have hT_sq : ((2 * m - h ^ 2 * k) / m) ^ 2 < 4 := by
    have hdiff : 4 - ((2 * m - h ^ 2 * k) / m) ^ 2 =
        h ^ 2 * k * (4 * m - h ^ 2 * k) / m ^ 2 := by field_simp [hm.ne']; ring
    have hpos : 0 < h ^ 2 * k * (4 * m - h ^ 2 * k) / m ^ 2 :=
      div_pos (mul_pos (by positivity) (by linarith)) (by positivity)
    linarith
  have hsq : ‖μ‖ ^ 2 = 1 := norm_sq_eq_of_disc_neg hμ (by linarith)
  nlinarith [norm_nonneg μ]

/-- **Instability of semi-implicit Euler above the stiffness threshold**: for `m > 0`, `h > 0`,
`b ≥ 0`, and `h ^ 2 * k > 4 * m + 2 * h * b`, `semiImplicitEulerMatrix m b k h` has a real
eigenvalue `r < -1` (hence `1 < ‖(r : ℂ)‖`). -/
theorem semiImplicitEuler_unstable_of_gt {m b k h : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hh : 0 < h) (hgt : 4 * m + 2 * h * b < h ^ 2 * k) :
    ∃ r : ℝ, r < -1 ∧ IsComplexEigenvalue (semiImplicitEulerMatrix m b k h) (r : ℂ) := by
  have hd_pos : 0 < m + h * b := by positivity
  have hneg : 1 + (semiImplicitEulerMatrix m b k h).trace +
      (semiImplicitEulerMatrix m b k h).det < 0 := by
    rw [det_semiImplicitEulerMatrix, trace_semiImplicitEulerMatrix hd_pos.ne']
    have heq : 1 + (2 * m + h * b - h ^ 2 * k) / (m + h * b) + m / (m + h * b) =
        (4 * m + 2 * h * b - h ^ 2 * k) / (m + h * b) := by field_simp [hd_pos.ne']; ring
    rw [heq, div_lt_iff₀ hd_pos, zero_mul]; linarith
  obtain ⟨r, hr, hq⟩ := exists_real_root_lt_neg_one hneg
  exact ⟨r, hr, (isComplexEigenvalue_iff_quadratic _ r).mpr hq⟩

/-- Section 3.1 / Figure 2 left (`m = 1, h = 10⁻³, b = 1, k = 10⁶`): semi-implicit Euler is
strictly stable. -/
theorem semiImplicitEuler_fig2_k1e6_stable :
    ∀ μ : ℂ, IsComplexEigenvalue (semiImplicitEulerMatrix 1 1 (10 ^ 6) (10 ^ (-3 : ℤ))) μ →
      ‖μ‖ < 1 := by
  rw [semiImplicitEuler_strictlyStable_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Section 3.1 / Figure 2 right (`m = 1, h = 10⁻³, b = 1, k = 10⁷`): semi-implicit Euler is
unstable. -/
theorem semiImplicitEuler_fig2_k1e7_unstable :
    ∃ μ : ℂ, IsComplexEigenvalue (semiImplicitEulerMatrix 1 1 (10 ^ 7) (10 ^ (-3 : ℤ))) μ ∧
      1 < ‖μ‖ := by
  obtain ⟨r, hr, hμ⟩ := semiImplicitEuler_unstable_of_gt
    (m := 1) (b := 1) (k := 10 ^ 7) (h := 10 ^ (-3 : ℤ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨r, hμ, ?_⟩
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (show r < 0 by linarith)]
  linarith

/-! ### Implicit Euler Integration, Unconditional Stability, and $L$-Stability -/

/-- One step of the implicit Euler update rule for the spring-mass-damper system, solving
$x_1 = x_0 + h v_1$ and $v_1 = v_0 + \frac{h}{m}(f - b v_1 - k x_1)$. -/
noncomputable def implicitEulerStep (m b k h f x₀ v₀ : ℝ) : ℝ × ℝ :=
  let d := m + h * b + h ^ 2 * k
  let v₁ := (m * v₀ + h * f - h * k * x₀) / d
  (x₀ + h * v₁, v₁)

lemma implicitEulerStep_def (m b k h f x₀ v₀ : ℝ) :
    implicitEulerStep m b k h f x₀ v₀ =
      let d := m + h * b + h ^ 2 * k
      let v₁ := (m * v₀ + h * f - h * k * x₀) / d
      (x₀ + h * v₁, v₁) := rfl

@[simp, grind =] lemma implicitEulerStep_fst (m b k h f x₀ v₀ : ℝ) :
    (implicitEulerStep m b k h f x₀ v₀).1 =
      x₀ + h * ((m * v₀ + h * f - h * k * x₀) / (m + h * b + h ^ 2 * k)) := rfl

@[simp, grind =] lemma implicitEulerStep_snd (m b k h f x₀ v₀ : ℝ) :
    (implicitEulerStep m b k h f x₀ v₀).2 =
      (m * v₀ + h * f - h * k * x₀) / (m + h * b + h ^ 2 * k) := rfl

/-- When `m ≠ 0` and `m + h * b + h ^ 2 * k ≠ 0`, `(x₁, v₁)` satisfies the implicit Euler update
equations $x_1 = x_0 + h v_1$ and $v_1 = v_0 + \frac{h}{m}(f - b v_1 - k x_1)$ if and only if
`(x₁, v₁) = implicitEulerStep m b k h f x₀ v₀`. -/
theorem implicitEulerStep_iff {m b k h f x₀ v₀ x₁ v₁ : ℝ}
    (hm : m ≠ 0) (hd : m + h * b + h ^ 2 * k ≠ 0) :
    (x₁ = x₀ + h * v₁ ∧ v₁ = v₀ + (h / m) * (f - b * v₁ - k * x₁)) ↔
      (x₁, v₁) = implicitEulerStep m b k h f x₀ v₀ := by
  rw [Prod.ext_iff, implicitEulerStep_fst, implicitEulerStep_snd]
  dsimp only
  refine ⟨fun ⟨hx, hv⟩ ↦ ?_, fun ⟨hx, hv⟩ ↦ ⟨by rw [hx, hv], ?_⟩⟩
  · have hv₁ : v₁ = (m * v₀ + h * f - h * k * x₀) / (m + h * b + h ^ 2 * k) := by
      rw [eq_div_iff hd]
      have hmv := congrArg (m * ·) hv; field_simp [hm] at hmv; rw [hx] at hmv; linarith
    exact ⟨by rw [hx, hv₁], hv₁⟩
  · rw [hx, hv]; field_simp [hm, hd]; ring

/-- The $2 \times 2$ implicit Euler iteration matrix for the unforced ($f = 0$)
spring-mass-damper system, with denominator $d = m + h b + h^2 k$. -/
noncomputable def implicitEulerMatrix (m b k h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let d := m + h * b + h ^ 2 * k
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (m + h * b) / d
    | 0, 1 => h * m / d
    | 1, 0 => -h * k / d
    | 1, 1 => m / d

lemma implicitEulerMatrix_def (m b k h : ℝ) :
    implicitEulerMatrix m b k h =
      let d := m + h * b + h ^ 2 * k
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => (m + h * b) / d
        | 0, 1 => h * m / d
        | 1, 0 => -h * k / d
        | 1, 1 => m / d := rfl

@[simp, grind =] lemma implicitEulerMatrix_00 (m b k h : ℝ) :
    implicitEulerMatrix m b k h 0 0 = (m + h * b) / (m + h * b + h ^ 2 * k) := rfl

@[simp, grind =] lemma implicitEulerMatrix_01 (m b k h : ℝ) :
    implicitEulerMatrix m b k h 0 1 = h * m / (m + h * b + h ^ 2 * k) := rfl

@[simp, grind =] lemma implicitEulerMatrix_10 (m b k h : ℝ) :
    implicitEulerMatrix m b k h 1 0 = -h * k / (m + h * b + h ^ 2 * k) := rfl

@[simp, grind =] lemma implicitEulerMatrix_11 (m b k h : ℝ) :
    implicitEulerMatrix m b k h 1 1 = m / (m + h * b + h ^ 2 * k) := rfl

/-- For zero external force `f = 0` and `m + h * b + h ^ 2 * k ≠ 0`, `implicitEulerStep`
coincides with matrix-vector multiplication by `implicitEulerMatrix m b k h`. -/
theorem implicitEulerStep_zero_eq_mulVec {m b k h : ℝ} (hd : m + h * b + h ^ 2 * k ≠ 0)
    (x₀ v₀ : ℝ) :
    let y₀ : Fin 2 → ℝ := ![x₀, v₀]
    let y₁ := implicitEulerMatrix m b k h *ᵥ y₀
    implicitEulerStep m b k h 0 x₀ v₀ = (y₁ 0, y₁ 1) := by
  ext
  · simp only [implicitEulerStep_fst, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.isValue, implicitEulerMatrix_00, implicitEulerMatrix_01,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hd]; ring
  · simp only [implicitEulerStep_snd, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.isValue, implicitEulerMatrix_10, implicitEulerMatrix_11,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- Determinant of the implicit Euler iteration matrix:
$\det A = \frac{m}{m + h b + h^2 k}$ when `m + h * b + h ^ 2 * k ≠ 0`. -/
theorem det_implicitEulerMatrix {m b k h : ℝ} (hd : m + h * b + h ^ 2 * k ≠ 0) :
    (implicitEulerMatrix m b k h).det = m / (m + h * b + h ^ 2 * k) := by
  rw [Matrix.det_fin_two]
  simp only [Fin.isValue, implicitEulerMatrix_00, implicitEulerMatrix_11,
    implicitEulerMatrix_01, implicitEulerMatrix_10]
  field_simp [hd]; ring

/-- Trace of the implicit Euler iteration matrix:
$\mathrm{tr}(A) = \frac{2m + h b}{m + h b + h^2 k}$. -/
@[simp, grind =]
theorem trace_implicitEulerMatrix (m b k h : ℝ) :
    (implicitEulerMatrix m b k h).trace = (2 * m + h * b) / (m + h * b + h ^ 2 * k) := by
  rw [Matrix.trace_fin_two]
  simp only [Fin.isValue, implicitEulerMatrix_00, implicitEulerMatrix_11]
  ring

/-- **Unconditional strict stability of implicit Euler**: for every `m > 0`, `h > 0`, `k > 0`,
and `b ≥ 0`, every complex eigenvalue `μ` of `implicitEulerMatrix m b k h` satisfies `‖μ‖ < 1`.
In particular, even for an undamped oscillator (`b = 0, k > 0`), the eigenvalues lie strictly
inside the unit disk, confirming the artificial attenuation noted in Figure 3. -/
theorem implicitEuler_strictlyStable {m b k h : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hk : 0 < k) (hb : 0 ≤ b) :
    ∀ μ : ℂ, IsComplexEigenvalue (implicitEulerMatrix m b k h) μ → ‖μ‖ < 1 := by
  have hd_pos : 0 < m + h * b + h ^ 2 * k := by positivity
  have hiff :
      (∀ μ : ℂ, IsComplexEigenvalue (implicitEulerMatrix m b k h) μ → ‖μ‖ < 1) ↔
        (implicitEulerMatrix m b k h).det < 1 ∧
          |(implicitEulerMatrix m b k h).trace| < 1 + (implicitEulerMatrix m b k h).det := by
    simp_rw [isComplexEigenvalue_iff_quadratic]; exact schurCohn_lt_one_iff _ _
  rw [hiff, det_implicitEulerMatrix hd_pos.ne', trace_implicitEulerMatrix, abs_lt]
  have hdet : m / (m + h * b + h ^ 2 * k) < 1 := by
    rw [div_lt_one hd_pos]
    have h1 : 0 ≤ h * b := by positivity
    have h2 : 0 < h ^ 2 * k := by positivity
    linarith
  have hT_nonneg : 0 ≤ (2 * m + h * b) / (m + h * b + h ^ 2 * k) := by positivity
  have hD_pos : 0 < m / (m + h * b + h ^ 2 * k) := by positivity
  have ht_upper : (2 * m + h * b) / (m + h * b + h ^ 2 * k) <
      1 + m / (m + h * b + h ^ 2 * k) := by
    have hdiff : 1 + m / (m + h * b + h ^ 2 * k) -
        (2 * m + h * b) / (m + h * b + h ^ 2 * k) =
        h ^ 2 * k / (m + h * b + h ^ 2 * k) := by field_simp [hd_pos.ne']; ring
    have hpos : 0 < h ^ 2 * k / (m + h * b + h ^ 2 * k) := by positivity
    linarith
  exact ⟨hdet, by linarith, ht_upper⟩

/-- **Unconditional non-expansiveness of implicit Euler when `k = 0`**: for `m > 0`, `h > 0`, and
`b ≥ 0`, every complex eigenvalue `μ` of `implicitEulerMatrix m b 0 h` is either `1` (the
constant-position mode) or `m / (m + h * b) ∈ (0, 1]`, hence satisfies `‖μ‖ ≤ 1`. -/
theorem implicitEuler_zero_stiffness_eigenvalues {m b h : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hb : 0 ≤ b) :
    ∀ μ : ℂ, IsComplexEigenvalue (implicitEulerMatrix m b 0 h) μ →
      (μ = 1 ∨ μ = ((m / (m + h * b) : ℝ) : ℂ)) ∧ ‖μ‖ ≤ 1 := by
  have hd_pos : 0 < m + h * b := by positivity
  have hd0 : m + h * b + h ^ 2 * 0 ≠ 0 := by simpa using hd_pos.ne'
  intro μ hμ
  rw [isComplexEigenvalue_iff_quadratic, det_implicitEulerMatrix hd0,
    trace_implicitEulerMatrix] at hμ
  simp only [mul_zero, add_zero] at hμ
  have hfac : (μ - 1) * (μ - ((m / (m + h * b) : ℝ) : ℂ)) = 0 := by
    have htr : ((2 * m + h * b) / (m + h * b) : ℝ) = 1 + m / (m + h * b) := by
      field_simp [hd_pos.ne']; ring
    rw [htr, Complex.ofReal_add, Complex.ofReal_one] at hμ
    linear_combination hμ
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hμ1 : μ = 1 := sub_eq_zero.mp h1
    exact ⟨Or.inl hμ1, by simp [hμ1]⟩
  · have hμ2 : μ = ((m / (m + h * b) : ℝ) : ℂ) := sub_eq_zero.mp h2
    refine ⟨Or.inr hμ2, ?_⟩
    rw [hμ2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_le_one hd_pos]
    have hhb : 0 ≤ h * b := by positivity
    linarith

/-- Scalar stability (amplification) function $R(z) = (1 - z)^{-1}$ of the implicit Euler method. -/
noncomputable def implicitEulerStabilityFn (z : ℂ) : ℂ := (1 - z)⁻¹

lemma implicitEulerStabilityFn_def (z : ℂ) :
    implicitEulerStabilityFn z = (1 - z)⁻¹ := rfl

@[simp, grind =] lemma implicitEulerStabilityFn_apply (z : ℂ) :
    implicitEulerStabilityFn z = (1 - z)⁻¹ := rfl

/-- **Strict $A$-stability of implicit Euler**: for every `z : ℂ` with `z.re < 0`,
`‖implicitEulerStabilityFn z‖ < 1`. -/
theorem norm_implicitEulerStabilityFn_lt_one {z : ℂ} (hz : z.re < 0) :
    ‖implicitEulerStabilityFn z‖ < 1 := by
  rw [implicitEulerStabilityFn_def, norm_inv]
  have hre : 1 < (1 - z).re := by simp; linarith
  exact inv_lt_one_of_one_lt₀ (lt_of_lt_of_le hre (Complex.re_le_norm (1 - z)))

/-- **$L$-stability of the scalar implicit Euler amplification function**:
`implicitEulerStabilityFn z → 0` as `‖z‖ → ∞`. -/
theorem tendsto_implicitEulerStabilityFn_zero :
    Filter.Tendsto implicitEulerStabilityFn (Filter.comap norm Filter.atTop) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Filter.Tendsto (fun z : ℂ ↦ ‖1 - z‖) (Filter.comap norm Filter.atTop) Filter.atTop := by
    have hnorm : Filter.Tendsto (fun z : ℂ ↦ ‖z‖)
        (Filter.comap norm Filter.atTop) Filter.atTop := Filter.tendsto_comap
    refine Filter.tendsto_atTop_mono (fun z ↦ ?_)
      (hnorm.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    have htri := norm_sub_norm_le z (1 : ℂ)
    rw [norm_sub_rev] at htri; simp only [norm_one] at htri; linarith
  simpa [Function.comp_def, implicitEulerStabilityFn_def, norm_inv] using
    tendsto_inv_atTop_zero.comp h1

/-- **Direct $2 \times 2$ $L$-stability of implicit Euler**: for `m > 0`, `k > 0`, and `b ≥ 0`,
every entry `(i, j)` of `implicitEulerMatrix m b k h` tends to `0` as `h → +∞`. -/
theorem implicitEulerMatrix_tendsto_zero {m b k : ℝ} (hm : 0 < m) (hk : 0 < k) (hb : 0 ≤ b)
    (i j : Fin 2) :
    Filter.Tendsto (fun h : ℝ ↦ implicitEulerMatrix m b k h i j) Filter.atTop (𝓝 0) := by
  have hdiv : ∀ (c₁ c₀ : ℝ),
      Filter.Tendsto (fun h : ℝ ↦ (c₁ * h + c₀) / (m + h * b + h ^ 2 * k))
        Filter.atTop (𝓝 0) := by
    intro c₁ c₀
    have hrewrite :
        (fun h : ℝ ↦ (c₁ * h + c₀) / (m + h * b + h ^ 2 * k)) =ᶠ[Filter.atTop]
          (fun h : ℝ ↦ (c₁ * h⁻¹ + c₀ * (h⁻¹) ^ 2) / (m * (h⁻¹) ^ 2 + b * h⁻¹ + k)) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with h hh
      have hh0 : h ≠ 0 := hh.ne'
      have hden0 : m + h * b + h ^ 2 * k ≠ 0 := by positivity
      field_simp [hh0, hden0]
    rw [Filter.tendsto_congr' hrewrite]
    have hinv : Filter.Tendsto (fun h : ℝ ↦ h⁻¹) Filter.atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hnum : Filter.Tendsto (fun h : ℝ ↦ c₁ * h⁻¹ + c₀ * (h⁻¹) ^ 2) Filter.atTop (𝓝 0) := by
      simpa using (hinv.const_mul c₁).add ((hinv.pow 2).const_mul c₀)
    have hden : Filter.Tendsto (fun h : ℝ ↦ m * (h⁻¹) ^ 2 + b * h⁻¹ + k) Filter.atTop (𝓝 k) := by
      simpa using (((hinv.pow 2).const_mul m).add (hinv.const_mul b)).add tendsto_const_nhds
    have hq := hnum.div hden hk.ne'
    rw [zero_div] at hq
    exact hq
  fin_cases i <;> fin_cases j
  · simpa [implicitEulerMatrix_00, add_comm, mul_comm] using hdiv b m
  · simpa [implicitEulerMatrix_01, mul_comm] using hdiv m 0
  · simpa [implicitEulerMatrix_10, mul_comm, neg_mul] using hdiv (-k) 0
  · simpa [implicitEulerMatrix_11] using hdiv 0 m

/-- Section 3.1 / Figure 3 (`m = 1, k = 10⁶, b = 0, h = 10⁻⁵`): implicit Euler is strictly
stable despite zero damping. -/
theorem implicitEuler_fig3_h1e5_stable :
    ∀ μ : ℂ, IsComplexEigenvalue (implicitEulerMatrix 1 0 (10 ^ 6) (10 ^ (-5 : ℤ))) μ →
      ‖μ‖ < 1 :=
  implicitEuler_strictlyStable (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Section 3.1 / Figure 3 (`m = 1, k = 10⁶, b = 0, h = 10⁻²`): implicit Euler remains strictly
stable at the large step size $h = 10^{-2}$. -/
theorem implicitEuler_fig3_h1e2_stable :
    ∀ μ : ℂ, IsComplexEigenvalue (implicitEulerMatrix 1 0 (10 ^ 6) (10 ^ (-2 : ℤ))) μ →
      ‖μ‖ < 1 :=
  implicitEuler_strictlyStable (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_1905_10828
