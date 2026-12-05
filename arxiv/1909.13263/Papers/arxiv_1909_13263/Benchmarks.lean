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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Hamilton–Jacobi Benchmark PDEs for the WENO-$\mathcal{L}$ Scheme

This module formalizes the analytical PDEs, Hamiltonians, initial conditions, exact solutions,
convexity/non-convexity witnesses, global and local Lipschitz dissipation constants, and
Lax–Friedrichs monotonicity properties of the one- and two-dimensional Hamilton–Jacobi test
problems in Section 3 (Examples 3.1–3.13, Eqs. (22)–(31)) of Rathan and Biswas (`arXiv:1909.13263`),
proved under standard Lean axioms:

1. **Example 3.1 (`ex1Hamiltonian`, `ex1Initial`, `ex1ExactSol`)**: 1D linear advection
   $\phi_t + \phi_x = 0$ (Eq. (22)) with $\phi(x, 0) = -\cos(\pi x)$ and exact traveling-wave
   solution $\phi(x, t) = -\cos(\pi(x - t))$. We prove initial-condition matching, $2$-periodicity
   in both space and time (explaining why the paper measures accuracy at $t = 2$ on $(-1, 1)$),
   classical PDE satisfaction $\phi_t + \phi_x = 0$, exact reduction of the unit-viscosity
   Lax–Friedrichs Hamiltonian to pure left-upwinding $\widehat{H}(u^+, u^-) = u^-$, exact identity
   `wenoLSemiDiscrete1D ex1Hamiltonian 1 ε dx φ i = -wenoLDerivLeft ε dx φ i`, and CFL time-step
   positivity for $\mathrm{CFL} = 0.6$ (`3 / 5`) with $\alpha = 1$.
2. **Examples 3.2 & 3.7 (`ex2Hamiltonian`)**: 1D non-convex cosine Hamilton–Jacobi equation
   $\phi_t - \cos(\phi_x + 1) = 0$ (Eq. (23)). We prove the global $1$-Lipschitz bound, global
   monotonicity of `hjLaxFriedrichsHamiltonian ex2Hamiltonian 1`, and non-convexity of
   `ex2Hamiltonian`.
3. **Examples 3.3, 3.6 & 3.9 (`ex6Hamiltonian`, `ex3Hamiltonian`, `ex3Initial`)**: 1D and 2D Burgers
   Hamilton–Jacobi equations $\phi_t + (\phi_x + 1)^2 / 2 = 0$ (Eq. (26)) and
   $\phi_t + (\phi_x + \phi_y + 1)^2 / 2 = 0$ (Eq. (24)) with
   $\phi(x, y, 0) = -\cos(\pi(x + y) / 2)$ (Examples 3.3, 3.6, and 3.9). We prove convexity and
   local Lipschitz dissipation bound $|H(u) - H(v)| \le (M + 1)|u - v|$ on $[-M, M]$ for
   `ex6Hamiltonian`, together with the diagonal reduction from 1D to 2D Burgers.
4. **Example 3.4 (`ex4Hamiltonian`)**: 2D non-convex cosine Hamilton–Jacobi equation
   $\phi_t - \cos(\phi_x + \phi_y + 1) = 0$ (Eq. (25)). We prove global partial $1$-Lipschitz
   bounds in both arguments, global monotonicity of
   `hjLaxFriedrichsHamiltonian2D ex4Hamiltonian 1 1` in all four directional derivative arguments,
   and non-convexity.
5. **Example 3.8 (`ex8Hamiltonian`, `ex8Initial`)**: 1D non-convex quartic Hamilton–Jacobi equation
   $\phi_t + \frac{1}{4}(\phi_x^2 - 1)(\phi_x^2 - 4) = 0$ (Eq. (27)) with $\phi(x, 0) = -2|x|$. We
   prove even symmetry, the four roots $\pm 1, \pm 2$, and non-convexity.
6. **Example 3.10 (`ex10Hamiltonian`, `ex10Initial`)**: 2D non-convex sine Hamilton–Jacobi equation
   $\phi_t + \sin(\phi_x + \phi_y) = 0$ (Eq. (28)) with $\phi(x, y, 0) = \pi(|y| - |x|)$. We prove
   global partial $1$-Lipschitz bounds and global four-argument monotonicity of
   `hjLaxFriedrichsHamiltonian2D ex10Hamiltonian 1 1`.
7. **Example 3.12 (`ex12Hamiltonian`, `ex12Initial`)**: 2D Eikonal equation
   $\phi_t + \sqrt{\phi_x^2 + \phi_y^2 + 1} = 0$ (Eq. (30)) with
   $\phi(x, y, 0) = \frac{1}{4}(\cos(2\pi x) - 1)(\cos(2\pi y) - 1) - 1$. We prove strict
   positivity $1 \le \sqrt{p^2 + q^2 + 1}$, convexity on $\mathbb{R} \times \mathbb{R}$, global
   partial $1$-Lipschitz bounds in both arguments, and global four-argument monotonicity of
   `hjLaxFriedrichsHamiltonian2D ex12Hamiltonian 1 1`.
8. **Example 3.5 (`ex5BaseProfile`, `ex5Initial`, `ex5ExactSol`)**: 1D linear advection (Eq. (22))
   with the piecewise smooth/corner/jump profile $\phi(x, 0) = \phi_0(x - 0.5)$. We prove
   initial-time matching and exact evaluation of `ex5BaseProfile` at $x = 0$.
9. **Example 3.11 (`ex11Hamiltonian`, `ex11Initial`)**: 2D optimal control Hamilton–Jacobi equation
   $\phi_t + \sin(y)\phi_x + (\sin(x) + \mathrm{sign}(\phi_y))\phi_y - \frac{1}{2}\sin^2(y) -
   (1 - \cos(x)) = 0$ (Eq. (29)) with $\phi(x, y, 0) = 0$. We prove the absolute-value identity
   $\mathrm{sign}(q) q = |q|$ and evaluation at vanishing spatial gradient.
10. **Example 3.13 (`ex13MeanCurvature`, `ex13Hamiltonian`, `ex13Initial`)**: 2D curvature-dependent
    front propagation $\phi_t - (1 - \epsilon K)\sqrt{\phi_x^2 + \phi_y^2 + 1} = 0$ (Eq. (31)). We
    prove sign-reversal symmetry with Example 3.12's initial surface, purely convective reduction
    at $\epsilon = 0$, and Euclidean Laplacian reduction at $(\phi_x, \phi_y) = (0, 0)$.

## Main declarations

* `Papers.arxiv_1909_13263.ex1Hamiltonian`, `ex1Initial`, `ex1ExactSol`,
  `ex1ExactSol_zero`, `ex1ExactSol_periodic_two`, `ex1Initial_periodic_two`, `ex1ExactSol_pde`,
  `ex1_lf_eq_uNeg`, `ex1_lf_monotone`, `wenoLSemiDiscrete1D_ex1_eq_neg_left`,
  `ex1_cfl_timestep_pos`.
* `Papers.arxiv_1909_13263.ex2Hamiltonian`, `abs_ex2Hamiltonian_sub_le`,
  `ex2_lf_antitone_pos`, `ex2_lf_monotone_neg`, `not_convexOn_ex2Hamiltonian`.
* `Papers.arxiv_1909_13263.ex6Hamiltonian`, `ex3Hamiltonian`, `ex3Initial`,
  `convexOn_ex6Hamiltonian`, `abs_ex6Hamiltonian_sub_le`, `ex3_diagonal_reduction`.
* `Papers.arxiv_1909_13263.ex4Hamiltonian`, `abs_ex4Hamiltonian_sub_left_le`,
  `abs_ex4Hamiltonian_sub_right_le`, `ex4_lf_monotone`, `not_convexOn_ex4Hamiltonian`.
* `Papers.arxiv_1909_13263.ex8Hamiltonian`, `ex8Initial`, `ex8Hamiltonian_roots`,
  `ex8Hamiltonian_neg`, `not_convexOn_ex8Hamiltonian`.
* `Papers.arxiv_1909_13263.ex10Hamiltonian`, `ex10Initial`,
  `abs_ex10Hamiltonian_sub_left_le`, `abs_ex10Hamiltonian_sub_right_le`, `ex10_lf_monotone`.
* `Papers.arxiv_1909_13263.ex12Hamiltonian`, `ex12Initial`, `one_le_ex12Hamiltonian`,
  `abs_ex12Hamiltonian_sub_left_le`, `abs_ex12Hamiltonian_sub_right_le`, `ex12_lf_monotone`,
  `convexOn_ex12Hamiltonian`.
* `Papers.arxiv_1909_13263.ex5BaseProfile`, `ex5Initial`, `ex5ExactSol`,
  `ex5ExactSol_zero`, `ex5BaseProfile_zero`.
* `Papers.arxiv_1909_13263.ex11Hamiltonian`, `ex11Initial`, `ex11Hamiltonian_eq_abs`,
  `ex11Hamiltonian_zero_grad`.
* `Papers.arxiv_1909_13263.ex13MeanCurvature`, `ex13Hamiltonian`, `ex13Initial`,
  `ex13Initial_eq_neg_ex12Initial`, `ex13Hamiltonian_zero_eps`, `ex13MeanCurvature_zero`.

## Source correspondence

* `document.tex` (`arXiv:1909.13263`), Section 3 (Numerical results, Examples 3.1–3.13,
  Eqs. (22)–(31)):
  * Section 3 opening (`CFL = 0.6`): `ex1_cfl_timestep_pos`.
  * Example 3.1, Eq. (22): `ex1Hamiltonian`, `ex1Initial`, `ex1ExactSol`, `ex1ExactSol_zero`,
    `ex1ExactSol_periodic_two`, `ex1Initial_periodic_two`, `ex1ExactSol_pde`, `ex1_lf_eq_uNeg`,
    `ex1_lf_monotone`, `wenoLSemiDiscrete1D_ex1_eq_neg_left`.
  * Examples 3.2 & 3.7, Eq. (23): `ex2Hamiltonian`, `abs_ex2Hamiltonian_sub_le`,
    `ex2_lf_antitone_pos`, `ex2_lf_monotone_neg`, `not_convexOn_ex2Hamiltonian`.
  * Examples 3.3, 3.6 & 3.9, Eqs. (24) & (26): `ex6Hamiltonian`, `ex3Hamiltonian`, `ex3Initial`,
    `convexOn_ex6Hamiltonian`, `abs_ex6Hamiltonian_sub_le`, `ex3_diagonal_reduction`.
  * Example 3.4, Eq. (25): `ex4Hamiltonian`, `abs_ex4Hamiltonian_sub_left_le`,
    `abs_ex4Hamiltonian_sub_right_le`, `ex4_lf_monotone`, `not_convexOn_ex4Hamiltonian`.
  * Example 3.5: `ex5BaseProfile`, `ex5Initial`, `ex5ExactSol`, `ex5ExactSol_zero`,
    `ex5BaseProfile_zero`.
  * Example 3.8, Eq. (27): `ex8Hamiltonian`, `ex8Initial`, `ex8Hamiltonian_roots`,
    `ex8Hamiltonian_neg`, `not_convexOn_ex8Hamiltonian`.
  * Example 3.10, Eq. (28): `ex10Hamiltonian`, `ex10Initial`, `abs_ex10Hamiltonian_sub_left_le`,
    `abs_ex10Hamiltonian_sub_right_le`, `ex10_lf_monotone`.
  * Example 3.11, Eq. (29): `ex11Hamiltonian`, `ex11Initial`, `ex11Hamiltonian_eq_abs`,
    `ex11Hamiltonian_zero_grad`.
  * Example 3.12, Eq. (30): `ex12Hamiltonian`, `ex12Initial`, `one_le_ex12Hamiltonian`,
    `abs_ex12Hamiltonian_sub_left_le`, `abs_ex12Hamiltonian_sub_right_le`, `ex12_lf_monotone`,
    `convexOn_ex12Hamiltonian`.
  * Example 3.13, Eq. (31): `ex13MeanCurvature`, `ex13Hamiltonian`, `ex13Initial`,
    `ex13Initial_eq_neg_ex12Initial`, `ex13Hamiltonian_zero_eps`, `ex13MeanCurvature_zero`.

## Formalization notes

`ex13MeanCurvature` transcribes the printed display in Example 3.13, Eq. (31) (`document.tex`,
line 481) with $(1 + \phi_y)^2$ and $(1 + \phi_x)^2$ verbatim; `ex13MeanCurvature_zero` evaluates
it at $(\phi_x, \phi_y) = (0, 0)$ where it agrees with the standard graph mean curvature
$\phi_{xx} + \phi_{yy}$. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open NumericalAnalysis

namespace Papers.arxiv_1909_13263

/-! ### 1. Example 3.1: 1D Linear Advection -/
section Example1

/-- Hamiltonian $H(p) = p$ for 1D linear advection $\phi_t + \phi_x = 0$. -/
noncomputable def ex1Hamiltonian (p : ℝ) : ℝ := p

theorem ex1Hamiltonian_def (p : ℝ) : ex1Hamiltonian p = p := rfl

/-- Initial data $\phi(x, 0) = -\cos(\pi x)$ for 1D linear advection and 1D nonlinear tests. -/
noncomputable def ex1Initial (x : ℝ) : ℝ := -Real.cos (Real.pi * x)

theorem ex1Initial_def (x : ℝ) : ex1Initial x = -Real.cos (Real.pi * x) := rfl

/-- Exact traveling-wave solution $\phi(x, t) = -\cos(\pi(x - t))$ for $\phi_t + \phi_x = 0$. -/
noncomputable def ex1ExactSol (x t : ℝ) : ℝ := -Real.cos (Real.pi * (x - t))

theorem ex1ExactSol_def (x t : ℝ) : ex1ExactSol x t = -Real.cos (Real.pi * (x - t)) := rfl

/-- Initial-time matching $\phi(x, 0) = \phi_0(x)$ for `ex1ExactSol`. -/
@[simp] theorem ex1ExactSol_zero (x : ℝ) : ex1ExactSol x 0 = ex1Initial x := by
  rw [ex1ExactSol_def, ex1Initial_def, sub_zero]

/-- Temporal $2$-periodicity $\phi(x, 2) = \phi(x, 0)$ of `ex1ExactSol`, matching the accuracy
comparison at final time $t = 2$ on $(-1, 1)$. -/
theorem ex1ExactSol_periodic_two (x : ℝ) : ex1ExactSol x 2 = ex1Initial x := by
  rw [ex1ExactSol_def, ex1Initial_def,
    show Real.pi * (x - 2) = Real.pi * x - 2 * Real.pi by ring, Real.cos_sub_two_pi]

/-- Spatial $2$-periodicity $\phi_0(x + 2) = \phi_0(x)$ of `ex1Initial` on the periodic domain
$(-1, 1)$. -/
theorem ex1Initial_periodic_two (x : ℝ) : ex1Initial (x + 2) = ex1Initial x := by
  rw [ex1Initial_def, ex1Initial_def,
    show Real.pi * (x + 2) = Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- Classical PDE satisfaction for `ex1ExactSol`: exact time and space derivatives
$\phi_t(x, t) = -\pi\sin(\pi(x - t))$ and $\phi_x(x, t) = \pi\sin(\pi(x - t))$, hence
$\phi_t + \phi_x = 0$ identically. -/
theorem ex1ExactSol_pde (x t : ℝ) :
    HasDerivAt (fun τ ↦ ex1ExactSol x τ) (-(Real.pi * Real.sin (Real.pi * (x - t)))) t ∧
      HasDerivAt (fun ξ ↦ ex1ExactSol ξ t) (Real.pi * Real.sin (Real.pi * (x - t))) x := by
  constructor
  · have harg : HasDerivAt (fun τ ↦ Real.pi * (x - τ)) (-Real.pi) t := by
      simpa using ((hasDerivAt_const t x).sub (hasDerivAt_id t)).const_mul Real.pi
    have hcos := (Real.hasDerivAt_cos (Real.pi * (x - t))).comp t harg
    exact hcos.neg.congr_deriv (by ring)
  · have harg : HasDerivAt (fun ξ ↦ Real.pi * (ξ - t)) Real.pi x := by
      simpa using ((hasDerivAt_id x).sub_const t).const_mul Real.pi
    have hcos := (Real.hasDerivAt_cos (Real.pi * (x - t))).comp x harg
    exact hcos.neg.congr_deriv (by ring)

/-- With dissipation $\alpha = 1$, the Lax–Friedrichs numerical Hamiltonian for `ex1Hamiltonian`
reduces identically to pure left-upwinding $\widehat{H}(u^+, u^-) = u^-$. -/
@[simp] theorem ex1_lf_eq_uNeg (uPos uNeg : ℝ) :
    hjLaxFriedrichsHamiltonian ex1Hamiltonian 1 uPos uNeg = uNeg := by
  rw [hjLaxFriedrichsHamiltonian_def, ex1Hamiltonian_def]; ring

/-- Monotonicity and pure-upwind reduction of `hjLaxFriedrichsHamiltonian ex1Hamiltonian 1`:
antitone in `uPos`, monotone in `uNeg`, and identically equal to `uNeg`. -/
theorem ex1_lf_monotone :
    (∀ uNeg, Antitone (fun uPos ↦ hjLaxFriedrichsHamiltonian ex1Hamiltonian 1 uPos uNeg)) ∧
      (∀ uPos, Monotone (fun uNeg ↦ hjLaxFriedrichsHamiltonian ex1Hamiltonian 1 uPos uNeg)) ∧
      (∀ uPos uNeg, hjLaxFriedrichsHamiltonian ex1Hamiltonian 1 uPos uNeg = uNeg) := by
  have hLip : ∀ u v : ℝ, |ex1Hamiltonian u - ex1Hamiltonian v| ≤ 1 * |u - v| := fun u v ↦ by
    rw [ex1Hamiltonian_def, ex1Hamiltonian_def, one_mul]
  exact ⟨fun uNeg ↦ hjLaxFriedrichsHamiltonian_antitone_pos hLip uNeg,
    fun uPos ↦ hjLaxFriedrichsHamiltonian_monotone_neg hLip uPos, ex1_lf_eq_uNeg⟩

/-- On 1D linear advection with $\alpha = 1$, the WENO-$\mathcal{L}$ semi-discrete operator reduces
identically to the negated left-biased derivative reconstruction $-\varphi_{x,i}^-$. -/
theorem wenoLSemiDiscrete1D_ex1_eq_neg_left (ε dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    wenoLSemiDiscrete1D ex1Hamiltonian 1 ε dx φ i = -wenoLDerivLeft ε dx φ i := by
  rw [wenoLSemiDiscrete1D_def, ex1_lf_eq_uNeg]

/-- Concrete CFL time-step positivity on $(-1, 1)$ divided into $N > 0$ uniform cells
($\Delta x = 2 / N$) with $\mathrm{CFL} = 0.6$ (`3 / 5`) and advection speed $\alpha = 1$:
$\Delta t = \mathrm{CFL} \cdot \Delta x / \alpha = 6 / (5 N) > 0$. -/
theorem ex1_cfl_timestep_pos {N : ℕ} (hN : 0 < N) :
    let dx : ℝ := 2 / (N : ℝ)
    let cfl : ℝ := 3 / 5
    let α : ℝ := 1
    let dt : ℝ := cfl * dx / α
    0 < dx ∧ 0 < dt ∧ dt = 6 / (5 * (N : ℝ)) := by
  intro dx cfl α dt
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdx : 0 < dx := div_pos two_pos hNpos
  have hdt : 0 < dt := by dsimp only [dt, cfl, α]; positivity
  refine ⟨hdx, hdt, ?_⟩
  dsimp only [dt, dx, cfl, α]; ring

end Example1

/-! ### 2. Examples 3.2 and 3.7: 1D Non-Convex Cosine Hamilton–Jacobi Equation -/
section Example2And7

/-- Non-convex 1D cosine Hamiltonian $H(p) = -\cos(p + 1)$ for $\phi_t - \cos(\phi_x + 1) = 0$. -/
noncomputable def ex2Hamiltonian (p : ℝ) : ℝ := -Real.cos (p + 1)

theorem ex2Hamiltonian_def (p : ℝ) : ex2Hamiltonian p = -Real.cos (p + 1) := rfl

/-- Global $1$-Lipschitz bound $|H(u) - H(v)| \le 1 \cdot |u - v|$ for `ex2Hamiltonian`. -/
theorem abs_ex2Hamiltonian_sub_le (u v : ℝ) :
    |ex2Hamiltonian u - ex2Hamiltonian v| ≤ 1 * |u - v| := by
  rw [ex2Hamiltonian_def, ex2Hamiltonian_def, one_mul,
    show -Real.cos (u + 1) - -Real.cos (v + 1) = -(Real.cos (u + 1) - Real.cos (v + 1)) by ring,
    abs_neg]
  simpa [add_sub_add_right_eq_sub] using Real.abs_cos_sub_cos_le (u + 1) (v + 1)

/-- Global antitonicity of `hjLaxFriedrichsHamiltonian ex2Hamiltonian 1` in `uPos`. -/
theorem ex2_lf_antitone_pos (uNeg : ℝ) :
    Antitone (fun uPos ↦ hjLaxFriedrichsHamiltonian ex2Hamiltonian 1 uPos uNeg) :=
  hjLaxFriedrichsHamiltonian_antitone_pos abs_ex2Hamiltonian_sub_le uNeg

/-- Global monotonicity of `hjLaxFriedrichsHamiltonian ex2Hamiltonian 1` in `uNeg`. -/
theorem ex2_lf_monotone_neg (uPos : ℝ) :
    Monotone (fun uNeg ↦ hjLaxFriedrichsHamiltonian ex2Hamiltonian 1 uPos uNeg) :=
  hjLaxFriedrichsHamiltonian_monotone_neg abs_ex2Hamiltonian_sub_le uPos

/-- Non-convexity of `ex2Hamiltonian` on $\mathbb{R}$, witnessed at the midpoint of
$p_1 = \pi / 2 - 1$ and $p_2 = 3 \pi / 2 - 1$ where $H(\pi - 1) = 1 > 0 =
\frac{1}{2}(H(p_1) + H(p_2))$. -/
theorem not_convexOn_ex2Hamiltonian : ¬ ConvexOn ℝ Set.univ ex2Hamiltonian := fun hconv ↦ by
  have hmid := hconv.2 (Set.mem_univ (Real.pi / 2 - 1)) (Set.mem_univ (3 * Real.pi / 2 - 1))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, ex2Hamiltonian_def] at hmid
  have harg : (1 / 2 : ℝ) * (Real.pi / 2 - 1) + (1 / 2 : ℝ) * (3 * Real.pi / 2 - 1) + 1 =
      Real.pi := by ring
  have h1 : Real.pi / 2 - 1 + 1 = Real.pi / 2 := by ring
  have h2 : 3 * Real.pi / 2 - 1 + 1 = Real.pi / 2 + Real.pi := by ring
  rw [harg, h1, h2, Real.cos_pi, Real.cos_add_pi, Real.cos_pi_div_two] at hmid
  norm_num at hmid

end Example2And7

/-! ### 3. Examples 3.3, 3.6, and 3.9: 1D and 2D Burgers Hamilton–Jacobi Equations -/
section Example3And6And9

/-- 1D Burgers Hamiltonian $H(p) = (p + 1)^2 / 2$ for $\phi_t + (\phi_x + 1)^2 / 2 = 0$. -/
noncomputable def ex6Hamiltonian (p : ℝ) : ℝ := (p + 1) ^ 2 / 2

theorem ex6Hamiltonian_def (p : ℝ) : ex6Hamiltonian p = (p + 1) ^ 2 / 2 := rfl

/-- 2D Burgers Hamiltonian $H(p, q) = (p + q + 1)^2 / 2$ for
$\phi_t + (\phi_x + \phi_y + 1)^2 / 2 = 0$. -/
noncomputable def ex3Hamiltonian (p q : ℝ) : ℝ := (p + q + 1) ^ 2 / 2

theorem ex3Hamiltonian_def (p q : ℝ) : ex3Hamiltonian p q = (p + q + 1) ^ 2 / 2 := rfl

/-- Initial condition $\phi(x, y, 0) = -\cos(\pi(x + y) / 2)$ for 2D Burgers and 2D cosine
benchmarks. -/
noncomputable def ex3Initial (x y : ℝ) : ℝ := -Real.cos (Real.pi * (x + y) / 2)

theorem ex3Initial_def (x y : ℝ) : ex3Initial x y = -Real.cos (Real.pi * (x + y) / 2) := rfl

/-- Global convexity of the 1D Burgers Hamiltonian `ex6Hamiltonian` on $\mathbb{R}$. -/
theorem convexOn_ex6Hamiltonian : ConvexOn ℝ Set.univ ex6Hamiltonian := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, ex6Hamiltonian_def]
  have hcomb : a * x + b * y + 1 = a * (x + 1) + b * (y + 1) := by
    calc a * x + b * y + 1 = a * x + b * y + (a + b) := by rw [hab]
      _ = a * (x + 1) + b * (y + 1) := by ring
  rw [hcomb]
  have hdiff : a * ((x + 1) ^ 2 / 2) + b * ((y + 1) ^ 2 / 2) -
      (a * (x + 1) + b * (y + 1)) ^ 2 / 2 =
      a * b * ((x + 1) - (y + 1)) ^ 2 / 2 := by
    have ha1 : a * (1 - a) = a * b := by rw [show 1 - a = b by linarith]
    have hb1 : b * (1 - b) = a * b := by rw [show 1 - b = a by linarith]; ring
    nlinarith
  have hnonneg : 0 ≤ a * b * ((x + 1) - (y + 1)) ^ 2 / 2 := by positivity
  linarith

/-- Local Lipschitz bound for `ex6Hamiltonian` on $[-M, M]$: for $|u|, |v| \le M$,
$|H(u) - H(v)| \le (M + 1)|u - v|$, matching the Lax–Friedrichs dissipation bound
$\alpha = \max_{|p| \le M} |H'(p)| = M + 1$. -/
theorem abs_ex6Hamiltonian_sub_le {M u v : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |ex6Hamiltonian u - ex6Hamiltonian v| ≤ (M + 1) * |u - v| := by
  rw [ex6Hamiltonian_def, ex6Hamiltonian_def,
    show (u + 1) ^ 2 / 2 - (v + 1) ^ 2 / 2 = ((u + v) / 2 + 1) * (u - v) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have huv : |(u + v) / 2 + 1| ≤ |u| / 2 + |v| / 2 + 1 := by
    calc |(u + v) / 2 + 1| ≤ |(u + v) / 2| + |1| := abs_add_le _ _
      _ = |u + v| / 2 + 1 := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_one]
      _ ≤ (|u| + |v|) / 2 + 1 := by gcongr; exact abs_add_le u v
      _ = |u| / 2 + |v| / 2 + 1 := by ring
  linarith

/-- Diagonal reduction from 1D Burgers to 2D Burgers: if $u(z, t)$ satisfies the 1D Burgers PDE
$u_t + (u_z + 1)^2 / 2 = 0$ with initial condition $u(z, 0) = -\cos(\pi z)$, then
$\phi(x, y, t) = u((x + y)/2, t)$ satisfies the 2D Burgers PDE
$\phi_t + (\phi_x + \phi_y + 1)^2 / 2 = 0$ with initial condition
$\phi(x, y, 0) = -\cos(\pi(x + y) / 2)$. -/
theorem ex3_diagonal_reduction {u : ℝ → ℝ → ℝ}
    (hinit : ∀ z, u z 0 = ex1Initial z)
    {x y t ut uz : ℝ}
    (hdt : HasDerivAt (fun τ ↦ u ((x + y) / 2) τ) ut t)
    (hdz : HasDerivAt (fun ζ ↦ u ζ t) uz ((x + y) / 2))
    (hpde : ut + ex6Hamiltonian uz = 0) :
    let φ : ℝ → ℝ → ℝ → ℝ := fun ξ η τ ↦ u ((ξ + η) / 2) τ
    φ x y 0 = ex3Initial x y ∧
      HasDerivAt (fun τ ↦ φ x y τ) ut t ∧
      HasDerivAt (fun ξ ↦ φ ξ y t) (uz / 2) x ∧
      HasDerivAt (fun η ↦ φ x η t) (uz / 2) y ∧
      ut + ex3Hamiltonian (uz / 2) (uz / 2) = 0 := by
  intro φ
  refine ⟨?_, hdt, ?_, ?_, ?_⟩
  · dsimp only [φ]
    rw [hinit ((x + y) / 2), ex1Initial_def, ex3Initial_def]
    congr 2; ring
  · have hlin : HasDerivAt (fun ξ ↦ (ξ + y) / 2) (1 / 2) x := by
      simpa using ((hasDerivAt_id x).add_const y).div_const 2
    simpa only [φ, Function.comp_def, mul_one_div] using hdz.comp x hlin
  · have hlin : HasDerivAt (fun η ↦ (x + η) / 2) (1 / 2) y := by
      simpa using ((hasDerivAt_id y).const_add x).div_const 2
    simpa only [φ, Function.comp_def, mul_one_div] using hdz.comp y hlin
  · rw [ex3Hamiltonian_def, show uz / 2 + uz / 2 + 1 = uz + 1 by ring]
    simpa [ex6Hamiltonian_def] using hpde

end Example3And6And9

/-! ### 4. Example 3.4: 2D Non-Convex Cosine Hamilton–Jacobi Equation -/
section Example4

/-- Non-convex 2D cosine Hamiltonian $H(p, q) = -\cos(p + q + 1)$ for
$\phi_t - \cos(\phi_x + \phi_y + 1) = 0$. -/
noncomputable def ex4Hamiltonian (p q : ℝ) : ℝ := -Real.cos (p + q + 1)

theorem ex4Hamiltonian_def (p q : ℝ) : ex4Hamiltonian p q = -Real.cos (p + q + 1) := rfl

/-- Global partial $1$-Lipschitz bound in the first argument for `ex4Hamiltonian`. -/
theorem abs_ex4Hamiltonian_sub_left_le (p₁ p₂ q : ℝ) :
    |ex4Hamiltonian p₁ q - ex4Hamiltonian p₂ q| ≤ 1 * |p₁ - p₂| := by
  rw [ex4Hamiltonian_def, ex4Hamiltonian_def, one_mul,
    show -Real.cos (p₁ + q + 1) - -Real.cos (p₂ + q + 1) =
      -(Real.cos (p₁ + q + 1) - Real.cos (p₂ + q + 1)) by ring, abs_neg]
  simpa [show p₁ + q + 1 - (p₂ + q + 1) = p₁ - p₂ by ring] using
    Real.abs_cos_sub_cos_le (p₁ + q + 1) (p₂ + q + 1)

/-- Global partial $1$-Lipschitz bound in the second argument for `ex4Hamiltonian`. -/
theorem abs_ex4Hamiltonian_sub_right_le (p q₁ q₂ : ℝ) :
    |ex4Hamiltonian p q₁ - ex4Hamiltonian p q₂| ≤ 1 * |q₁ - q₂| := by
  rw [ex4Hamiltonian_def, ex4Hamiltonian_def, one_mul,
    show -Real.cos (p + q₁ + 1) - -Real.cos (p + q₂ + 1) =
      -(Real.cos (p + q₁ + 1) - Real.cos (p + q₂ + 1)) by ring, abs_neg]
  simpa [show p + q₁ + 1 - (p + q₂ + 1) = q₁ - q₂ by ring] using
    Real.abs_cos_sub_cos_le (p + q₁ + 1) (p + q₂ + 1)

/-- Global four-argument monotonicity of `hjLaxFriedrichsHamiltonian2D ex4Hamiltonian 1 1`. -/
theorem ex4_lf_monotone :
    (∀ uxNeg uyPos uyNeg,
      Antitone (fun uxPos ↦ hjLaxFriedrichsHamiltonian2D ex4Hamiltonian 1 1
        uxPos uxNeg uyPos uyNeg)) ∧
    (∀ uxPos uyPos uyNeg,
      Monotone (fun uxNeg ↦ hjLaxFriedrichsHamiltonian2D ex4Hamiltonian 1 1
        uxPos uxNeg uyPos uyNeg)) ∧
    (∀ uxPos uxNeg uyNeg,
      Antitone (fun uyPos ↦ hjLaxFriedrichsHamiltonian2D ex4Hamiltonian 1 1
        uxPos uxNeg uyPos uyNeg)) ∧
    (∀ uxPos uxNeg uyPos,
      Monotone (fun uyNeg ↦ hjLaxFriedrichsHamiltonian2D ex4Hamiltonian 1 1
        uxPos uxNeg uyPos uyNeg)) :=
  ⟨fun uxNeg uyPos uyNeg ↦
      hjLaxFriedrichsHamiltonian2D_antitone_uxPos abs_ex4Hamiltonian_sub_left_le 1 uxNeg uyPos
        uyNeg,
    fun uxPos uyPos uyNeg ↦
      hjLaxFriedrichsHamiltonian2D_monotone_uxNeg abs_ex4Hamiltonian_sub_left_le 1 uxPos uyPos
        uyNeg,
    fun uxPos uxNeg uyNeg ↦
      hjLaxFriedrichsHamiltonian2D_antitone_uyPos abs_ex4Hamiltonian_sub_right_le 1 uxPos uxNeg
        uyNeg,
    fun uxPos uxNeg uyPos ↦
      hjLaxFriedrichsHamiltonian2D_monotone_uyNeg abs_ex4Hamiltonian_sub_right_le 1 uxPos uxNeg
        uyPos⟩

/-- Non-convexity of `ex4Hamiltonian` on $\mathbb{R} \times \mathbb{R}$. -/
theorem not_convexOn_ex4Hamiltonian :
    ¬ ConvexOn ℝ Set.univ (fun pq : ℝ × ℝ ↦ ex4Hamiltonian pq.1 pq.2) := fun hconv ↦ by
  have hmid := hconv.2 (Set.mem_univ (Real.pi / 2 - 1, (0 : ℝ)))
    (Set.mem_univ (3 * Real.pi / 2 - 1, (0 : ℝ)))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero,
    ex4Hamiltonian_def] at hmid
  have harg : (1 / 2 : ℝ) * (Real.pi / 2 - 1) + (1 / 2 : ℝ) * (3 * Real.pi / 2 - 1) + 1 =
      Real.pi := by ring
  have h1 : Real.pi / 2 - 1 + 1 = Real.pi / 2 := by ring
  have h2 : 3 * Real.pi / 2 - 1 + 1 = Real.pi / 2 + Real.pi := by ring
  rw [harg, h1, h2, Real.cos_pi, Real.cos_add_pi, Real.cos_pi_div_two] at hmid
  norm_num at hmid

end Example4

/-! ### 5. Example 3.8: 1D Non-Convex Quartic Hamilton–Jacobi Equation -/
section Example8

/-- Non-convex 1D quartic Hamiltonian $H(p) = \frac{1}{4}(p^2 - 1)(p^2 - 4)$ for
$\phi_t + \frac{1}{4}(\phi_x^2 - 1)(\phi_x^2 - 4) = 0$. -/
noncomputable def ex8Hamiltonian (p : ℝ) : ℝ := (1 / 4) * (p ^ 2 - 1) * (p ^ 2 - 4)

theorem ex8Hamiltonian_def (p : ℝ) :
    ex8Hamiltonian p = (1 / 4) * (p ^ 2 - 1) * (p ^ 2 - 4) := rfl

/-- Initial condition $\phi(x, 0) = -2|x|$ for the 1D non-convex quartic benchmark. -/
noncomputable def ex8Initial (x : ℝ) : ℝ := -2 * |x|

theorem ex8Initial_def (x : ℝ) : ex8Initial x = -2 * |x| := rfl

/-- Exact zeros of `ex8Hamiltonian` at $p = \pm 1$ and $p = \pm 2$. -/
theorem ex8Hamiltonian_roots :
    ex8Hamiltonian 1 = 0 ∧ ex8Hamiltonian (-1) = 0 ∧
      ex8Hamiltonian 2 = 0 ∧ ex8Hamiltonian (-2) = 0 := by
  simp only [ex8Hamiltonian_def]; norm_num

/-- Even symmetry $H(-p) = H(p)$ of `ex8Hamiltonian`. -/
theorem ex8Hamiltonian_neg (p : ℝ) : ex8Hamiltonian (-p) = ex8Hamiltonian p := by
  rw [ex8Hamiltonian_def, ex8Hamiltonian_def, neg_sq]

/-- Non-convexity of `ex8Hamiltonian` on $\mathbb{R}$, witnessed by
$H(0) = 1 > 0 = \frac{1}{2}(H(-1) + H(1))$. -/
theorem not_convexOn_ex8Hamiltonian : ¬ ConvexOn ℝ Set.univ ex8Hamiltonian := fun hconv ↦ by
  have hmid := hconv.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, ex8Hamiltonian_def] at hmid
  norm_num at hmid

end Example8

/-! ### 6. Example 3.10: 2D Non-Convex Sine Hamilton–Jacobi Equation -/
section Example10

/-- Non-convex 2D sine Hamiltonian $H(p, q) = \sin(p + q)$ for
$\phi_t + \sin(\phi_x + \phi_y) = 0$. -/
noncomputable def ex10Hamiltonian (p q : ℝ) : ℝ := Real.sin (p + q)

theorem ex10Hamiltonian_def (p q : ℝ) : ex10Hamiltonian p q = Real.sin (p + q) := rfl

/-- Initial condition $\phi(x, y, 0) = \pi(|y| - |x|)$ for the 2D non-convex sine benchmark. -/
noncomputable def ex10Initial (x y : ℝ) : ℝ := Real.pi * (|y| - |x|)

theorem ex10Initial_def (x y : ℝ) : ex10Initial x y = Real.pi * (|y| - |x|) := rfl

/-- Global partial $1$-Lipschitz bound in the first argument for `ex10Hamiltonian`. -/
theorem abs_ex10Hamiltonian_sub_left_le (p₁ p₂ q : ℝ) :
    |ex10Hamiltonian p₁ q - ex10Hamiltonian p₂ q| ≤ 1 * |p₁ - p₂| := by
  rw [ex10Hamiltonian_def, ex10Hamiltonian_def, one_mul]
  simpa [add_sub_add_right_eq_sub] using Real.abs_sin_sub_sin_le (p₁ + q) (p₂ + q)

/-- Global partial $1$-Lipschitz bound in the second argument for `ex10Hamiltonian`. -/
theorem abs_ex10Hamiltonian_sub_right_le (p q₁ q₂ : ℝ) :
    |ex10Hamiltonian p q₁ - ex10Hamiltonian p q₂| ≤ 1 * |q₁ - q₂| := by
  rw [ex10Hamiltonian_def, ex10Hamiltonian_def, one_mul]
  simpa [add_sub_add_left_eq_sub] using Real.abs_sin_sub_sin_le (p + q₁) (p + q₂)

/-- Global four-argument monotonicity of `hjLaxFriedrichsHamiltonian2D ex10Hamiltonian 1 1`. -/
theorem ex10_lf_monotone :
    (∀ uxNeg uyPos uyNeg,
      Antitone (fun uxPos ↦ hjLaxFriedrichsHamiltonian2D ex10Hamiltonian 1 1
        uxPos uxNeg uyPos uyNeg)) ∧
    (∀ uxPos uyPos uyNeg,
      Monotone (fun uxNeg ↦ hjLaxFriedrichsHamiltonian2D ex10Hamiltonian 1 1
        uxPos uxNeg uyPos uyNeg)) ∧
    (∀ uxPos uxNeg uyNeg,
      Antitone (fun uyPos ↦ hjLaxFriedrichsHamiltonian2D ex10Hamiltonian 1 1
        uxPos uxNeg uyPos uyNeg)) ∧
    (∀ uxPos uxNeg uyPos,
      Monotone (fun uyNeg ↦ hjLaxFriedrichsHamiltonian2D ex10Hamiltonian 1 1
        uxPos uxNeg uyPos uyNeg)) :=
  ⟨fun uxNeg uyPos uyNeg ↦
      hjLaxFriedrichsHamiltonian2D_antitone_uxPos abs_ex10Hamiltonian_sub_left_le 1 uxNeg uyPos
        uyNeg,
    fun uxPos uyPos uyNeg ↦
      hjLaxFriedrichsHamiltonian2D_monotone_uxNeg abs_ex10Hamiltonian_sub_left_le 1 uxPos uyPos
        uyNeg,
    fun uxPos uxNeg uyNeg ↦
      hjLaxFriedrichsHamiltonian2D_antitone_uyPos abs_ex10Hamiltonian_sub_right_le 1 uxPos uxNeg
        uyNeg,
    fun uxPos uxNeg uyPos ↦
      hjLaxFriedrichsHamiltonian2D_monotone_uyNeg abs_ex10Hamiltonian_sub_right_le 1 uxPos uxNeg
        uyPos⟩

end Example10

/-! ### 7. Example 3.12: 2D Eikonal Equation -/
section Example12

/-- 2D Eikonal Hamiltonian $H(p, q) = \sqrt{p^2 + q^2 + 1}$ for
$\phi_t + \sqrt{\phi_x^2 + \phi_y^2 + 1} = 0$. -/
noncomputable def ex12Hamiltonian (p q : ℝ) : ℝ := Real.sqrt (p ^ 2 + q ^ 2 + 1)

theorem ex12Hamiltonian_def (p q : ℝ) :
    ex12Hamiltonian p q = Real.sqrt (p ^ 2 + q ^ 2 + 1) := rfl

/-- Initial condition $\phi(x, y, 0) = \frac{1}{4}(\cos(2\pi x) - 1)(\cos(2\pi y) - 1) - 1$ for
the 2D Eikonal benchmark. -/
noncomputable def ex12Initial (x y : ℝ) : ℝ :=
  (1 / 4) * (Real.cos (2 * Real.pi * x) - 1) * (Real.cos (2 * Real.pi * y) - 1) - 1

theorem ex12Initial_def (x y : ℝ) :
    ex12Initial x y =
      (1 / 4) * (Real.cos (2 * Real.pi * x) - 1) * (Real.cos (2 * Real.pi * y) - 1) - 1 := rfl

/-- Uniform lower bound $1 \le \sqrt{p^2 + q^2 + 1}$ (in particular strict positivity) for
`ex12Hamiltonian`. -/
theorem one_le_ex12Hamiltonian (p q : ℝ) : 1 ≤ ex12Hamiltonian p q := by
  rw [ex12Hamiltonian_def]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg p, sq_nonneg q])

private lemma abs_sqrt_sq_add_const_sub_le {c : ℝ} (hc : 0 ≤ c) (u v : ℝ) :
    |Real.sqrt (u ^ 2 + c) - Real.sqrt (v ^ 2 + c)| ≤ |u - v| := by
  have hcs : u * v + c ≤ Real.sqrt (u ^ 2 + c) * Real.sqrt (v ^ 2 + c) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (u - v), mul_nonneg hc (sq_nonneg (u - v))]
  have hsq : (Real.sqrt (u ^ 2 + c) - Real.sqrt (v ^ 2 + c)) ^ 2 ≤ (u - v) ^ 2 := by
    have hu : Real.sqrt (u ^ 2 + c) ^ 2 = u ^ 2 + c := Real.sq_sqrt (by positivity)
    have hv : Real.sqrt (v ^ 2 + c) ^ 2 = v ^ 2 + c := Real.sq_sqrt (by positivity)
    nlinarith
  exact sq_le_sq.mp hsq

/-- Global partial $1$-Lipschitz bound in the first argument for `ex12Hamiltonian`. -/
theorem abs_ex12Hamiltonian_sub_left_le (p₁ p₂ q : ℝ) :
    |ex12Hamiltonian p₁ q - ex12Hamiltonian p₂ q| ≤ 1 * |p₁ - p₂| := by
  rw [ex12Hamiltonian_def, ex12Hamiltonian_def, one_mul, add_assoc, add_assoc]
  exact abs_sqrt_sq_add_const_sub_le (by positivity : (0 : ℝ) ≤ q ^ 2 + 1) p₁ p₂

/-- Global partial $1$-Lipschitz bound in the second argument for `ex12Hamiltonian`. -/
theorem abs_ex12Hamiltonian_sub_right_le (p q₁ q₂ : ℝ) :
    |ex12Hamiltonian p q₁ - ex12Hamiltonian p q₂| ≤ 1 * |q₁ - q₂| := by
  rw [ex12Hamiltonian_def, ex12Hamiltonian_def, one_mul,
    show p ^ 2 + q₁ ^ 2 + 1 = q₁ ^ 2 + (p ^ 2 + 1) by ring,
    show p ^ 2 + q₂ ^ 2 + 1 = q₂ ^ 2 + (p ^ 2 + 1) by ring]
  exact abs_sqrt_sq_add_const_sub_le (by positivity : (0 : ℝ) ≤ p ^ 2 + 1) q₁ q₂

/-- Global four-argument monotonicity of `hjLaxFriedrichsHamiltonian2D ex12Hamiltonian 1 1`. -/
theorem ex12_lf_monotone :
    (∀ uxNeg uyPos uyNeg,
      Antitone (fun uxPos ↦ hjLaxFriedrichsHamiltonian2D ex12Hamiltonian 1 1
        uxPos uxNeg uyPos uyNeg)) ∧
    (∀ uxPos uyPos uyNeg,
      Monotone (fun uxNeg ↦ hjLaxFriedrichsHamiltonian2D ex12Hamiltonian 1 1
        uxPos uxNeg uyPos uyNeg)) ∧
    (∀ uxPos uxNeg uyNeg,
      Antitone (fun uyPos ↦ hjLaxFriedrichsHamiltonian2D ex12Hamiltonian 1 1
        uxPos uxNeg uyPos uyNeg)) ∧
    (∀ uxPos uxNeg uyPos,
      Monotone (fun uyNeg ↦ hjLaxFriedrichsHamiltonian2D ex12Hamiltonian 1 1
        uxPos uxNeg uyPos uyNeg)) :=
  ⟨fun uxNeg uyPos uyNeg ↦
      hjLaxFriedrichsHamiltonian2D_antitone_uxPos abs_ex12Hamiltonian_sub_left_le 1 uxNeg uyPos
        uyNeg,
    fun uxPos uyPos uyNeg ↦
      hjLaxFriedrichsHamiltonian2D_monotone_uxNeg abs_ex12Hamiltonian_sub_left_le 1 uxPos uyPos
        uyNeg,
    fun uxPos uxNeg uyNeg ↦
      hjLaxFriedrichsHamiltonian2D_antitone_uyPos abs_ex12Hamiltonian_sub_right_le 1 uxPos uxNeg
        uyNeg,
    fun uxPos uxNeg uyPos ↦
      hjLaxFriedrichsHamiltonian2D_monotone_uyNeg abs_ex12Hamiltonian_sub_right_le 1 uxPos uxNeg
        uyPos⟩

/-- Global convexity of the 2D Eikonal Hamiltonian $(p, q) \mapsto \sqrt{p^2 + q^2 + 1}$ on
$\mathbb{R} \times \mathbb{R}$, proved via the 3D Cauchy–Schwarz inequality on
$(p_1, q_1, 1)$ and $(p_2, q_2, 1)$. -/
theorem convexOn_ex12Hamiltonian :
    ConvexOn ℝ Set.univ (fun pq : ℝ × ℝ ↦ ex12Hamiltonian pq.1 pq.2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    ex12Hamiltonian_def]
  have hrhs_nonneg :
      0 ≤ a * Real.sqrt (x.1 ^ 2 + x.2 ^ 2 + 1) + b * Real.sqrt (y.1 ^ 2 + y.2 ^ 2 + 1) := by
    positivity
  refine Real.sqrt_le_iff.mpr ⟨hrhs_nonneg, ?_⟩
  have hcs : x.1 * y.1 + x.2 * y.2 + 1 ≤
      Real.sqrt (x.1 ^ 2 + x.2 ^ 2 + 1) * Real.sqrt (y.1 ^ 2 + y.2 ^ 2 + 1) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (x.1 * y.2 - x.2 * y.1), sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
  have hsqx : Real.sqrt (x.1 ^ 2 + x.2 ^ 2 + 1) ^ 2 = x.1 ^ 2 + x.2 ^ 2 + 1 :=
    Real.sq_sqrt (by positivity)
  have hsqy : Real.sqrt (y.1 ^ 2 + y.2 ^ 2 + 1) ^ 2 = y.1 ^ 2 + y.2 ^ 2 + 1 :=
    Real.sq_sqrt (by positivity)
  have hab_sq : (1 : ℝ) = a ^ 2 + 2 * a * b + b ^ 2 := by nlinarith
  nlinarith [mul_nonneg ha hb]

end Example12

/-! ### 8. Example 3.5: Piecewise Composite Smooth/Corner Linear Advection Profile -/
section Example5

/-- Piecewise composite profile $\phi_0(x)$ from Example 3.5 combining smooth
oscillatory segments with corner and jump discontinuities at $x \in \{-1/3, 0, 1/3\}$. -/
noncomputable def ex5BaseProfile (x : ℝ) : ℝ :=
  -(Real.sqrt 3 / 2 + 9 / 2 + 2 * Real.pi / 3) * (x + 1) +
    if x < -1 / 3 then 2 * Real.cos (3 * Real.pi * x ^ 2 / 2) - Real.sqrt 3
    else if x < 0 then 3 / 2 + 3 * Real.cos (2 * Real.pi * x)
    else if x < 1 / 3 then 5 / 2 - 3 * Real.cos (2 * Real.pi * x)
    else (28 + 4 * Real.pi + Real.cos (3 * Real.pi * x)) / 3 + 6 * Real.pi * x * (x - 1)

theorem ex5BaseProfile_def (x : ℝ) :
    ex5BaseProfile x =
      -(Real.sqrt 3 / 2 + 9 / 2 + 2 * Real.pi / 3) * (x + 1) +
        if x < -1 / 3 then 2 * Real.cos (3 * Real.pi * x ^ 2 / 2) - Real.sqrt 3
        else if x < 0 then 3 / 2 + 3 * Real.cos (2 * Real.pi * x)
        else if x < 1 / 3 then 5 / 2 - 3 * Real.cos (2 * Real.pi * x)
        else (28 + 4 * Real.pi + Real.cos (3 * Real.pi * x)) / 3 + 6 * Real.pi * x * (x - 1) :=
  rfl

/-- Shifted initial state $\phi(x, 0) = \phi_0(x - 0.5)$ for Example 3.5. -/
noncomputable def ex5Initial (x : ℝ) : ℝ := ex5BaseProfile (x - 1 / 2)

theorem ex5Initial_def (x : ℝ) : ex5Initial x = ex5BaseProfile (x - 1 / 2) := rfl

/-- Exact traveling-wave weak solution $\phi(x, t) = \phi_0(x - 0.5 - t)$ for
$\phi_t + \phi_x = 0$ with initial data `ex5Initial`. -/
noncomputable def ex5ExactSol (x t : ℝ) : ℝ := ex5BaseProfile (x - 1 / 2 - t)

theorem ex5ExactSol_def (x t : ℝ) : ex5ExactSol x t = ex5BaseProfile (x - 1 / 2 - t) := rfl

/-- Initial-time matching $\phi(x, 0) = \phi_0(x - 0.5)$ for `ex5ExactSol`. -/
@[simp] theorem ex5ExactSol_zero (x : ℝ) : ex5ExactSol x 0 = ex5Initial x := by
  rw [ex5ExactSol_def, ex5Initial_def, sub_zero]

/-- Exact evaluation of `ex5BaseProfile` at the jump point $x = 0$. -/
theorem ex5BaseProfile_zero :
    ex5BaseProfile 0 = -Real.sqrt 3 / 2 - 2 * Real.pi / 3 - 5 := by
  rw [ex5BaseProfile_def]
  have h1 : ¬ ((0 : ℝ) < -1 / 3) := by norm_num
  have h2 : ¬ ((0 : ℝ) < 0) := lt_irrefl 0
  have h3 : (0 : ℝ) < 1 / 3 := by norm_num
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
  simp only [zero_add, mul_one, mul_zero, Real.cos_zero]
  ring

end Example5

/-! ### 9. Example 3.11: 2D Optimal Control Hamilton–Jacobi Equation -/
section Example11

/-- Spatially dependent 2D optimal control Hamiltonian
$H(x, y, p, q) = \sin(y) p + (\sin(x) + \mathrm{sign}(q)) q - \frac{1}{2}\sin^2(y) -
(1 - \cos(x))$ from Example 3.11 (Eq. (29)). -/
noncomputable def ex11Hamiltonian (x y p q : ℝ) : ℝ :=
  let sgn : ℝ := if 0 < q then 1 else if q < 0 then -1 else 0
  Real.sin y * p + (Real.sin x + sgn) * q -
    (1 / 2) * Real.sin y ^ 2 - (1 - Real.cos x)

theorem ex11Hamiltonian_def (x y p q : ℝ) :
    ex11Hamiltonian x y p q =
      let sgn : ℝ := if 0 < q then 1 else if q < 0 then -1 else 0
      Real.sin y * p + (Real.sin x + sgn) * q -
        (1 / 2) * Real.sin y ^ 2 - (1 - Real.cos x) := rfl

/-- Zero initial value function $\phi(x, y, 0) = 0$ for Example 3.11. -/
def ex11Initial (_x _y : ℝ) : ℝ := 0

/-- Absolute-value identity $\mathrm{sign}(q) q = |q|$ rewriting `ex11Hamiltonian` without
piecewise sign jumps. -/
theorem ex11Hamiltonian_eq_abs (x y p q : ℝ) :
    ex11Hamiltonian x y p q =
      Real.sin y * p + Real.sin x * q + |q| -
        (1 / 2) * Real.sin y ^ 2 - (1 - Real.cos x) := by
  rw [ex11Hamiltonian_def]
  dsimp only
  have hsgn : (if 0 < q then (1 : ℝ) else if q < 0 then -1 else 0) * q = |q| := by
    rcases lt_trichotomy 0 q with hpos | rfl | hneg
    · rw [ite_eq_left hpos, one_mul, abs_of_pos hpos]
    · simp
    · have hnot : ¬ ((0 : ℝ) < q) := not_lt.mpr hneg.le
      rw [ite_eq_right hnot, ite_eq_left hneg, neg_one_mul, abs_of_neg hneg]
  rw [add_mul, hsgn]
  ring

/-- Evaluation of `ex11Hamiltonian` at vanishing spatial gradient $(p, q) = (0, 0)$. -/
theorem ex11Hamiltonian_zero_grad (x y : ℝ) :
    ex11Hamiltonian x y 0 0 = -(1 / 2) * Real.sin y ^ 2 - (1 - Real.cos x) := by
  rw [ex11Hamiltonian_def]; ring

end Example11

/-! ### 10. Example 3.13: 2D Curvature-Dependent Front Propagation -/
section Example13

/-- Mean curvature expression
$K = \frac{\phi_{xx}(1 + \phi_y)^2 - 2\phi_{xy}\phi_x\phi_y + \phi_{yy}(1 + \phi_x)^2}
{(\phi_x^2 + \phi_y^2 + 1)^{3/2}}$ transcribed verbatim from Example 3.13, Eq. (31)
(`document.tex`, line 481). -/
noncomputable def ex13MeanCurvature (px py pxx pxy pyy : ℝ) : ℝ :=
  (pxx * (1 + py) ^ 2 - 2 * pxy * px * py + pyy * (1 + px) ^ 2) /
    (px ^ 2 + py ^ 2 + 1) ^ ((3 : ℝ) / 2)

theorem ex13MeanCurvature_def (px py pxx pxy pyy : ℝ) :
    ex13MeanCurvature px py pxx pxy pyy =
      (pxx * (1 + py) ^ 2 - 2 * pxy * px * py + pyy * (1 + px) ^ 2) /
        (px ^ 2 + py ^ 2 + 1) ^ ((3 : ℝ) / 2) := rfl

/-- Curvature-dependent propagation Hamiltonian
$H_{\epsilon}(p, q, K) = -(1 - \epsilon K)\sqrt{p^2 + q^2 + 1}$ for
$\phi_t - (1 - \epsilon K)\sqrt{\phi_x^2 + \phi_y^2 + 1} = 0$. -/
noncomputable def ex13Hamiltonian (ε px py κ : ℝ) : ℝ :=
  -(1 - ε * κ) * Real.sqrt (px ^ 2 + py ^ 2 + 1)

theorem ex13Hamiltonian_def (ε px py κ : ℝ) :
    ex13Hamiltonian ε px py κ = -(1 - ε * κ) * Real.sqrt (px ^ 2 + py ^ 2 + 1) := rfl

/-- Initial condition $\phi(x, y, 0) = 1 - \frac{1}{4}(\cos(2\pi x) - 1)(\cos(2\pi y) - 1)$
for Example 3.13. -/
noncomputable def ex13Initial (x y : ℝ) : ℝ :=
  1 - (1 / 4) * (Real.cos (2 * Real.pi * x) - 1) * (Real.cos (2 * Real.pi * y) - 1)

theorem ex13Initial_def (x y : ℝ) :
    ex13Initial x y =
      1 - (1 / 4) * (Real.cos (2 * Real.pi * x) - 1) * (Real.cos (2 * Real.pi * y) - 1) := rfl

/-- Sign-reversal relation `ex13Initial x y = -ex12Initial x y` with Example 3.12's initial
surface. -/
theorem ex13Initial_eq_neg_ex12Initial (x y : ℝ) :
    ex13Initial x y = -ex12Initial x y := by
  rw [ex13Initial_def, ex12Initial_def]; ring

/-- Purely convective reduction ($\epsilon = 0$): `ex13Hamiltonian 0 px py κ` equals the negated
2D Eikonal Hamiltonian `-ex12Hamiltonian px py`. -/
@[simp] theorem ex13Hamiltonian_zero_eps (px py κ : ℝ) :
    ex13Hamiltonian 0 px py κ = -ex12Hamiltonian px py := by
  rw [ex13Hamiltonian_def, ex12Hamiltonian_def]; ring

/-- At a critical point $(p_x, p_y) = (0, 0)$, `ex13MeanCurvature` reduces to the Euclidean
Laplacian $\phi_{xx} + \phi_{yy}$. -/
@[simp] theorem ex13MeanCurvature_zero (pxx pxy pyy : ℝ) :
    ex13MeanCurvature 0 0 pxx pxy pyy = pxx + pyy := by
  rw [ex13MeanCurvature_def]; norm_num

end Example13

end Papers.arxiv_1909_13263
