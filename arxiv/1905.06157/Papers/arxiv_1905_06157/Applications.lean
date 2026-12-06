module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shehu Maitama, Weidong Zhao, "New
   Laplace-type integral transform for solving steady heat-transfer problem", arXiv:1905.06157
   (v1), https://arxiv.org/abs/1905.06157, DOI: https://doi.org/10.2298/TSCI180110160M. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_06157.Fractional

import PaperLib.Analysis.LaplaceTransform.Quadrant.Monomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Applications of the NL-TI Transform to Steady Heat-Transfer and Fractional Porous Medium Equations

Formalizes the three boundary-value and initial-value applications solved via the two-parameter
Laplace-type integral transform $\Theta[v](s, u)$ in Maitama and Zhao (`arXiv:1905.06157v1`):
lumped-capacitance convective cooling, the one-dimensional heat equation on $(0, 5)$, and the
time-fractional porous medium equation solved via He's polynomials.

## Main declarations

- `Papers.arxiv_1905_06157.lumpedCoolingSol`,
  `Papers.arxiv_1905_06157.lumpedCooling_transform_eq`,
  `Papers.arxiv_1905_06157.lumpedCoolingSol_nlTransform`,
  `Papers.arxiv_1905_06157.lumpedCoolingSol_spec`,
  `Papers.arxiv_1905_06157.lumpedCoolingSol_unique`: Example 1 (lumped convective cooling ODE
  $-h M v(t) = \rho \Lambda c_p v'(t)$, $v(0) = \beta$).
- `Papers.arxiv_1905_06157.heat1DInit`,
  `Papers.arxiv_1905_06157.heat1DTransformedSol`,
  `Papers.arxiv_1905_06157.heat1DSol`,
  `Papers.arxiv_1905_06157.heat1D_transformed_ode`,
  `Papers.arxiv_1905_06157.heat1D_homogeneous_bc`,
  `Papers.arxiv_1905_06157.heat1DTransformedSol_spec`,
  `Papers.arxiv_1905_06157.heat1DSol_nlTransform`,
  `Papers.arxiv_1905_06157.heat1DSol_spec`: Example 2 (1D heat equation $v_t = 2 v_{xx}$ on
  $(0, 5)$ with homogeneous Dirichlet boundary conditions and sinusoidal initial profile).
- `Papers.arxiv_1905_06157.fractionalPorousMediumApprox`,
  `Papers.arxiv_1905_06157.fractionalPorousMediumSol`,
  `Papers.arxiv_1905_06157.fractionalPorousMedium_hePoly_recurrence`,
  `Papers.arxiv_1905_06157.fractionalPorousMediumSol_nlTransform_eq`,
  `Papers.arxiv_1905_06157.fractionalPorousMediumSol_spec`,
  `Papers.arxiv_1905_06157.fractionalPorousMediumSol_spec_one`: Example 3 (time-fractional
  porous medium equation ${}^{C}D_t^\alpha v = D_x(v D_x v)$, $v(x, 0) = x$, solved via He's
  polynomials and specialized at $\alpha = 1$).

## Source correspondence

In `main.tex` (`arXiv:1905.06157v1`):
- Example 1 (eqs. 41–45, lines 614–645): `lumpedCoolingSol`,
  `lumpedCooling_transform_eq`, `lumpedCoolingSol_nlTransform`, `lumpedCoolingSol_spec`,
  `lumpedCoolingSol_unique`.
- Example 2 (eqs. 46–56, lines 647–711): `heat1DInit`, `heat1DTransformedSol`,
  `heat1DSol`, `heat1D_transformed_ode`, `heat1D_homogeneous_bc`, `heat1DTransformedSol_spec`,
  `heat1DSol_nlTransform`, `heat1DSol_spec`.
- Example 3 (eqs. 57–64, lines 713–783): `fractionalPorousMediumApprox`,
  `fractionalPorousMediumSol`, `fractionalPorousMedium_hePoly_recurrence`,
  `fractionalPorousMediumSol_nlTransform_eq`, `fractionalPorousMediumSol_spec`,
  `fractionalPorousMediumSol_spec_one`.
-/

public section

namespace Papers.arxiv_1905_06157

open MeasureTheory Set Filter
open scoped Topology

/-! ### Example 1: Lumped Convective Cooling Problem -/

/-- Exact solution $v(t) = \beta e^{-\frac{h M}{\rho \Lambda c_p} t}$ of the lumped convective
cooling problem $-h M v(t) = \rho \Lambda c_p v'(t)$, $v(0) = \beta$. -/
noncomputable def lumpedCoolingSol (h M ρ Λ c_p β t : ℝ) : ℝ :=
  β * Real.exp (-(h * M / (ρ * Λ * c_p)) * t)

/-- Unfolding lemma for `lumpedCoolingSol`. -/
lemma lumpedCoolingSol_def (h M ρ Λ c_p β t : ℝ) :
    lumpedCoolingSol h M ρ Λ c_p β t = β * Real.exp (-(h * M / (ρ * Λ * c_p)) * t) := by
  rw [lumpedCoolingSol]

/-- Applying the NL-TI transform to any solution $v$ of $-h M v(t) = \rho \Lambda c_p v'(t)$
with $v(0) = \beta$ yields $V(s, u) = \frac{\beta u}{s + \frac{h M}{\rho \Lambda c_p} u}$. -/
theorem lumpedCooling_transform_eq {h M ρ Λ c_p β s u : ℝ}
    (hcap : ρ * Λ * c_p ≠ 0) (hu : u ≠ 0)
    (hden : s + (h * M / (ρ * Λ * c_p)) * u ≠ 0)
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Ici 0))
    (hv_diff : DifferentiableOn ℝ v (Ioi 0))
    (hv_int : NLTransformIntegrable v s u)
    (hv_ode : ∀ t > 0, -h * M * v t = ρ * Λ * c_p * deriv v t)
    (hv_ic : v 0 = β) :
    nlTransform v s u = β * u / (s + (h * M / (ρ * Λ * c_p)) * u) := by
  set k : ℝ := h * M / (ρ * Λ * c_p)
  have hρ : ρ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hcap)
  have hΛ : Λ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hcap)
  have hcp : c_p ≠ 0 := right_ne_zero_of_mul hcap
  have hderiv_eq : EqOn (deriv v) (fun t ↦ -k * v t) (Ioi 0) := by
    intro t ht
    have h1 := hv_ode t ht
    dsimp [k]
    field_simp [hρ, hΛ, hcp]
    linarith [h1]
  have hv'_int : NLTransformIntegrable (deriv v) s u := by
    have hmul := hv_int.const_mul (-k)
    rw [nlTransformIntegrable_iff] at hmul ⊢
    exact hmul.congr_fun (fun t ht ↦ by rw [hderiv_eq ht]) measurableSet_Ioi
  have htr := nlTransform_deriv hv_cont hv_diff hv_int hv'_int
  have hnl_deriv : nlTransform (deriv v) s u = -k * nlTransform v s u := by
    rw [nlTransform_eq_integral, nlTransform_eq_integral, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hderiv_eq ht]; ring
  rw [hnl_deriv, hv_ic] at htr
  have h1 : (s / u + k) * nlTransform v s u = β := by linarith
  have hlin : (s + k * u) * nlTransform v s u = β * u := by
    calc (s + k * u) * nlTransform v s u
        = u * ((s / u + k) * nlTransform v s u) := by field_simp [hu]
      _ = u * β := by rw [h1]
      _ = β * u := mul_comm u β
  exact eq_div_of_mul_eq hden (by rwa [mul_comm] at hlin)

/-- NL-TI transform of `lumpedCoolingSol`:
$\Theta[v](s, u) = \frac{\beta u}{s + \frac{h M}{\rho \Lambda c_p} u}$
for $u > 0$ and $-\frac{h M}{\rho \Lambda c_p} u < s$. -/
theorem lumpedCoolingSol_nlTransform {h M ρ Λ c_p β s u : ℝ}
    (hu : 0 < u) (hs : -(h * M / (ρ * Λ * c_p)) * u < s) :
    nlTransform (lumpedCoolingSol h M ρ Λ c_p β) s u =
      β * u / (s + (h * M / (ρ * Λ * c_p)) * u) := by
  set k : ℝ := h * M / (ρ * Λ * c_p)
  have hfn : lumpedCoolingSol h M ρ Λ c_p β = fun t : ℝ ↦ Real.exp (-k * t) * β := by
    ext t; dsimp [lumpedCoolingSol, k]; ring
  have hpos : 0 < (s - -k * u) / u := div_pos (sub_pos.mpr hs) hu
  rw [hfn, nlTransform_exp_mul (fun _ ↦ β) (-k) s hu.ne', nlTransform_const β hpos]
  have hden : s + k * u ≠ 0 := by linarith
  field_simp [hu.ne', hden]
  ring

/-- `lumpedCoolingSol` satisfies the steady heat-transfer ODE $-h M v(t) = \rho \Lambda c_p v'(t)$
and initial condition $v(0) = \beta$. -/
theorem lumpedCoolingSol_spec {h M ρ Λ c_p β : ℝ} (hcap : ρ * Λ * c_p ≠ 0) :
    lumpedCoolingSol h M ρ Λ c_p β 0 = β ∧
      ∀ t : ℝ, -h * M * lumpedCoolingSol h M ρ Λ c_p β t =
        ρ * Λ * c_p * deriv (lumpedCoolingSol h M ρ Λ c_p β) t := by
  refine ⟨by simp [lumpedCoolingSol_def], fun t ↦ ?_⟩
  set k : ℝ := h * M / (ρ * Λ * c_p)
  have hd : HasDerivAt (lumpedCoolingSol h M ρ Λ c_p β)
      (β * (Real.exp (-k * t) * (-k * 1))) t :=
    (((hasDerivAt_id t).const_mul (-k)).exp).const_mul β
  rw [hd.deriv, lumpedCoolingSol_def]
  dsimp [k]
  have hρ : ρ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hcap)
  have hΛ : Λ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hcap)
  have hcp : c_p ≠ 0 := right_ne_zero_of_mul hcap
  field_simp [hρ, hΛ, hcp]

/-- Uniqueness of the lumped cooling solution on $[0, \infty)$ via NL-TI transform uniqueness:
any continuous function $v$ of exponential order solving $-h M v(t) = \rho \Lambda c_p v'(t)$
with $v(0) = \beta$ coincides with `lumpedCoolingSol` for all $t \ge 0$. -/
theorem lumpedCoolingSol_unique {h M ρ Λ c_p β C γ : ℝ}
    (hcap : ρ * Λ * c_p ≠ 0)
    {v : ℝ → ℝ} (hv_cont : ContinuousOn v (Ici 0))
    (hv_diff : DifferentiableOn ℝ v (Ioi 0))
    (hv_bound : ∀ t ≥ 0, |v t| ≤ C * Real.exp (γ * t))
    (hv_ode : ∀ t > 0, -h * M * v t = ρ * Λ * c_p * deriv v t)
    (hv_ic : v 0 = β) :
    EqOn v (lumpedCoolingSol h M ρ Λ c_p β) (Ici 0) := by
  set k : ℝ := h * M / (ρ * Λ * c_p)
  set α : ℝ := max γ (-k)
  have hC_nonneg : 0 ≤ C := by
    have h0 := hv_bound 0 le_rfl
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  set K : ℝ := max C |β|
  have hv_b' : ∀ t ≥ 0, |v t| ≤ K * Real.exp (α * t) := by
    intro t ht
    calc |v t| ≤ C * Real.exp (γ * t) := hv_bound t ht
      _ ≤ K * Real.exp (α * t) :=
          mul_le_mul (le_max_left C |β|)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left γ (-k)) ht))
            (Real.exp_pos _).le (le_trans hC_nonneg (le_max_left C |β|))
  have hw_b' : ∀ t ≥ 0, |lumpedCoolingSol h M ρ Λ c_p β t| ≤ K * Real.exp (α * t) := by
    intro t ht
    rw [lumpedCoolingSol_def, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (le_max_right C |β|)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right γ (-k)) ht))
      (Real.exp_pos _).le (le_trans (abs_nonneg β) (le_max_right C |β|))
  refine eqOn_Ici_of_nlTransform_eq hv_cont
    (Continuous.continuousOn (by unfold lumpedCoolingSol; fun_prop))
    zero_lt_one hv_b' hw_b' fun s hs ↦ ?_
  rw [mul_one] at hs
  have hs_gt_γ : γ < s := lt_of_le_of_lt (le_max_left γ (-k)) hs
  have hs_gt_negk : -k < s := lt_of_le_of_lt (le_max_right γ (-k)) hs
  have hv_int : NLTransformIntegrable v s 1 :=
    nlTransformIntegrable_of_integrableOn_expBound le_rfl (by simpa using hs_gt_γ)
      ((hv_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      (by rw [Ioo_self]; exact integrableOn_empty) hv_bound
  have hden : s + k * 1 ≠ 0 := by linarith
  rw [lumpedCooling_transform_eq hcap one_ne_zero hden hv_cont hv_diff hv_int hv_ode hv_ic,
    lumpedCoolingSol_nlTransform zero_lt_one (by simpa [k] using hs_gt_negk)]

/-! ### Example 2: One-Dimensional Steady/Transient Heat Equation on $(0, 5)$ -/

/-- Initial temperature profile $v(x, 0) = 10 \sin(4\pi x) - 5 \sin(6\pi x)$ in Example 2. -/
noncomputable def heat1DInit (x : ℝ) : ℝ :=
  10 * Real.sin (4 * Real.pi * x) - 5 * Real.sin (6 * Real.pi * x)

/-- NL-TI transformed solution
$V(x, s, u) = 10 \sin(4\pi x) \frac{u}{s + 32\pi^2 u} - 5 \sin(6\pi x) \frac{u}{s + 72\pi^2 u}$
in Example 2 (eq. 55). -/
noncomputable def heat1DTransformedSol (x s u : ℝ) : ℝ :=
  10 * Real.sin (4 * Real.pi * x) * (u / (s + 32 * Real.pi ^ 2 * u)) -
    5 * Real.sin (6 * Real.pi * x) * (u / (s + 72 * Real.pi ^ 2 * u))

/-- Exact solution $v(x, t) = 10 e^{-32\pi^2 t} \sin(4\pi x) - 5 e^{-72\pi^2 t} \sin(6\pi x)$
of the 1D heat problem in Example 2 (eq. 56). -/
noncomputable def heat1DSol (x t : ℝ) : ℝ :=
  10 * Real.exp (-32 * Real.pi ^ 2 * t) * Real.sin (4 * Real.pi * x) -
    5 * Real.exp (-72 * Real.pi ^ 2 * t) * Real.sin (6 * Real.pi * x)

/-- Applying the NL-TI transform in $t$ to $v_t(x, t) = 2 v_{xx}(x, t)$ with initial condition
$v(x, 0) = 10 \sin(4\pi x) - 5 \sin(6\pi x)$ yields the transformed spatial ODE
$2 \frac{d^2 V}{dx^2}(x, s, u) - \frac{s}{u} V(x, s, u) = -10 \sin(4\pi x) + 5 \sin(6\pi x)$
(eq. 49). -/
theorem heat1D_transformed_ode {v : ℝ → ℝ → ℝ} {x s u : ℝ}
    (hv_cont : ContinuousOn (v x) (Ici 0))
    (hv_diff : DifferentiableOn ℝ (v x) (Ioi 0))
    (hv_int : NLTransformIntegrable (v x) s u)
    (hvt_int : NLTransformIntegrable (deriv (v x)) s u)
    (hv_ic : v x 0 = heat1DInit x)
    (hv_pde : ∀ t > 0, deriv (v x) t =
      2 * deriv (fun x' ↦ deriv (fun x'' ↦ v x'' t) x') x)
    (hcomm : nlTransform (fun t ↦ deriv (fun x' ↦ deriv (fun x'' ↦ v x'' t) x') x) s u =
      deriv (fun x' ↦ deriv (fun x'' ↦ nlTransform (v x'') s u) x') x) :
    2 * deriv (fun x' ↦ deriv (fun x'' ↦ nlTransform (v x'') s u) x') x -
        (s / u) * nlTransform (v x) s u =
      -10 * Real.sin (4 * Real.pi * x) + 5 * Real.sin (6 * Real.pi * x) := by
  have htr := nlTransform_deriv hv_cont hv_diff hv_int hvt_int
  have hnl_pde : nlTransform (deriv (v x)) s u =
      2 * deriv (fun x' ↦ deriv (fun x'' ↦ nlTransform (v x'') s u) x') x := by
    rw [← hcomm, nlTransform_eq_integral, nlTransform_eq_integral, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [hv_pde t ht]
    ring
  rw [hnl_pde, hv_ic, heat1DInit] at htr
  linarith

/-- Homogeneous boundary-condition resolution in Example 2 (eqs. 51, 53): if
$V_h(x) = \alpha_1 e^{r x} + \alpha_2 e^{-r x}$ ($r > 0$) vanishes at $x = 0$ and $x = 5$,
then $\alpha_1 = 0$, $\alpha_2 = 0$, and $V_h(x) = 0$ for all $x \in \mathbb{R}$. -/
theorem heat1D_homogeneous_bc {α₁ α₂ r : ℝ} (hr : 0 < r)
    (h0 : α₁ * Real.exp (r * 0) + α₂ * Real.exp (-r * 0) = 0)
    (h5 : α₁ * Real.exp (r * 5) + α₂ * Real.exp (-r * 5) = 0) :
    α₁ = 0 ∧ α₂ = 0 ∧ ∀ x : ℝ, α₁ * Real.exp (r * x) + α₂ * Real.exp (-r * x) = 0 := by
  simp only [mul_zero, Real.exp_zero, mul_one] at h0
  have hα₂ : α₂ = -α₁ := by linarith
  rw [hα₂] at h5
  have hne : Real.exp (r * 5) ≠ Real.exp (-r * 5) := by
    intro heq
    have harg := Real.exp_injective heq
    linarith
  have hα₁ : α₁ = 0 := by
    have hfac : α₁ * (Real.exp (r * 5) - Real.exp (-r * 5)) = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hne)
  have hα₂' : α₂ = 0 := by linarith
  refine ⟨hα₁, hα₂', fun x ↦ ?_⟩
  simp [hα₁, hα₂']

/-- `heat1DTransformedSol` solves the transformed spatial boundary value problem (eqs. 49, 55)
on $(0, 5)$ for $s > 0$ and $u > 0$. -/
theorem heat1DTransformedSol_spec {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (x : ℝ) :
    2 * deriv (fun x' ↦ deriv (fun x'' ↦ heat1DTransformedSol x'' s u) x') x -
        (s / u) * heat1DTransformedSol x s u =
      -10 * Real.sin (4 * Real.pi * x) + 5 * Real.sin (6 * Real.pi * x) ∧
      heat1DTransformedSol 0 s u = 0 ∧
      heat1DTransformedSol 5 s u = 0 := by
  set A : ℝ := 10 * (u / (s + 32 * Real.pi ^ 2 * u))
  set B : ℝ := 5 * (u / (s + 72 * Real.pi ^ 2 * u))
  have hfn : (fun x'' : ℝ ↦ heat1DTransformedSol x'' s u) =
      (fun x'' : ℝ ↦ A * Real.sin (4 * Real.pi * x'')) -
        (fun x'' : ℝ ↦ B * Real.sin (6 * Real.pi * x'')) := by
    ext x''; dsimp [heat1DTransformedSol, A, B]; ring
  have hd1 : (fun x' : ℝ ↦ deriv (fun x'' ↦ heat1DTransformedSol x'' s u) x') =
      (fun x' : ℝ ↦ A * (Real.cos (4 * Real.pi * x') * (4 * Real.pi))) -
        (fun x' : ℝ ↦ B * (Real.cos (6 * Real.pi * x') * (6 * Real.pi))) := by
    ext x'
    rw [hfn]
    have h1 := (((hasDerivAt_id x').const_mul (4 * Real.pi)).sin).const_mul A
    have h2 := (((hasDerivAt_id x').const_mul (6 * Real.pi)).sin).const_mul B
    simpa using (h1.sub h2).deriv
  have hd2 : deriv (fun x' ↦ deriv (fun x'' ↦ heat1DTransformedSol x'' s u) x') x =
      A * (-Real.sin (4 * Real.pi * x) * (4 * Real.pi) * (4 * Real.pi)) -
        B * (-Real.sin (6 * Real.pi * x) * (6 * Real.pi) * (6 * Real.pi)) := by
    rw [hd1]
    have h1 :=
      ((((hasDerivAt_id x).const_mul (4 * Real.pi)).cos).mul_const (4 * Real.pi)).const_mul A
    have h2 :=
      ((((hasDerivAt_id x).const_mul (6 * Real.pi)).cos).mul_const (6 * Real.pi)).const_mul B
    simpa using (h1.sub h2).deriv
  have hden1 : s + 32 * Real.pi ^ 2 * u ≠ 0 := by positivity
  have hden2 : s + 72 * Real.pi ^ 2 * u ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hd2]
    dsimp [heat1DTransformedSol, A, B]
    field_simp [hu.ne', hden1, hden2]
    ring
  · simp [heat1DTransformedSol]
  · have hsin1 : Real.sin (4 * Real.pi * 5) = 0 := by
      have : 4 * Real.pi * 5 = (20 : ℕ) * Real.pi := by push_cast; ring
      rw [this, Real.sin_nat_mul_pi]
    have hsin2 : Real.sin (6 * Real.pi * 5) = 0 := by
      have : 6 * Real.pi * 5 = (30 : ℕ) * Real.pi := by push_cast; ring
      rw [this, Real.sin_nat_mul_pi]
    simp [heat1DTransformedSol, hsin1, hsin2]

/-- NL-TI transform of `heat1DSol` in $t$:
$\Theta[v(x, \cdot)](s, u) = V(x, s, u)$ for $s > 0$ and $u > 0$ (eqs. 55–56). -/
theorem heat1DSol_nlTransform {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (x : ℝ) :
    nlTransform (heat1DSol x) s u = heat1DTransformedSol x s u := by
  let f₁ : ℝ → ℝ := fun t ↦ Real.exp (-32 * Real.pi ^ 2 * t)
  let f₂ : ℝ → ℝ := fun t ↦ Real.exp (-72 * Real.pi ^ 2 * t)
  have hf₁_int : NLTransformIntegrable f₁ s u := by
    refine nlTransformIntegrable_of_integrableOn_expBound (C := 1) (β := 0) le_rfl
      (div_pos hs hu) (Continuous.aestronglyMeasurable (by fun_prop))
      (by rw [Ioo_self]; exact integrableOn_empty) fun t ht ↦ ?_
    dsimp [f₁]
    rw [abs_of_pos (Real.exp_pos _), zero_mul, Real.exp_zero, one_mul, Real.exp_le_one_iff]
    nlinarith [sq_nonneg Real.pi]
  have hf₂_int : NLTransformIntegrable f₂ s u := by
    refine nlTransformIntegrable_of_integrableOn_expBound (C := 1) (β := 0) le_rfl
      (div_pos hs hu) (Continuous.aestronglyMeasurable (by fun_prop))
      (by rw [Ioo_self]; exact integrableOn_empty) fun t ht ↦ ?_
    dsimp [f₂]
    rw [abs_of_pos (Real.exp_pos _), zero_mul, Real.exp_zero, one_mul, Real.exp_le_one_iff]
    nlinarith [sq_nonneg Real.pi]
  have hfn : heat1DSol x =
      fun t : ℝ ↦ (10 * Real.sin (4 * Real.pi * x)) * f₁ t +
        (-5 * Real.sin (6 * Real.pi * x)) * f₂ t := by
    ext t; dsimp [heat1DSol, f₁, f₂]; ring
  have hf₁_tr : nlTransform f₁ s u = u / (s + 32 * Real.pi ^ 2 * u) := by
    have h1 : f₁ = fun t : ℝ ↦ Real.exp (-32 * Real.pi ^ 2 * t) * (1 : ℝ) := by
      ext t; dsimp [f₁]; ring
    have hpos : 0 < (s - -32 * Real.pi ^ 2 * u) / u := by
      refine div_pos ?_ hu
      nlinarith [sq_nonneg Real.pi]
    rw [h1, nlTransform_exp_mul (fun _ ↦ (1 : ℝ)) (-32 * Real.pi ^ 2) s hu.ne',
      nlTransform_const 1 hpos]
    ring
  have hf₂_tr : nlTransform f₂ s u = u / (s + 72 * Real.pi ^ 2 * u) := by
    have h1 : f₂ = fun t : ℝ ↦ Real.exp (-72 * Real.pi ^ 2 * t) * (1 : ℝ) := by
      ext t; dsimp [f₂]; ring
    have hpos : 0 < (s - -72 * Real.pi ^ 2 * u) / u := by
      refine div_pos ?_ hu
      nlinarith [sq_nonneg Real.pi]
    rw [h1, nlTransform_exp_mul (fun _ ↦ (1 : ℝ)) (-72 * Real.pi ^ 2) s hu.ne',
      nlTransform_const 1 hpos]
    ring
  rw [hfn, nlTransform_linear _ _ hf₁_int hf₂_int, hf₁_tr, hf₂_tr]
  dsimp [heat1DTransformedSol]
  ring

/-- `heat1DSol` solves the 1D heat PDE $v_t = 2 v_{xx}$ together with the boundary conditions
$v(0, t) = v(5, t) = 0$ and initial condition $v(x, 0) = 10 \sin(4\pi x) - 5 \sin(6\pi x)$
(eqs. 46–47, 56). -/
theorem heat1DSol_spec (x t : ℝ) :
    deriv (heat1DSol x) t = 2 * deriv (fun x' ↦ deriv (fun x'' ↦ heat1DSol x'' t) x') x ∧
      heat1DSol 0 t = 0 ∧
      heat1DSol 5 t = 0 ∧
      heat1DSol x 0 = heat1DInit x := by
  have hdt : deriv (heat1DSol x) t =
      10 * (Real.exp (-32 * Real.pi ^ 2 * t) * (-32 * Real.pi ^ 2)) *
          Real.sin (4 * Real.pi * x) -
        5 * (Real.exp (-72 * Real.pi ^ 2 * t) * (-72 * Real.pi ^ 2)) *
          Real.sin (6 * Real.pi * x) := by
    have hfn_t : heat1DSol x =
        (fun τ : ℝ ↦ 10 * Real.exp (-32 * Real.pi ^ 2 * τ) * Real.sin (4 * Real.pi * x)) -
          (fun τ : ℝ ↦ 5 * Real.exp (-72 * Real.pi ^ 2 * τ) * Real.sin (6 * Real.pi * x)) := rfl
    have h1 :=
      ((((hasDerivAt_id t).const_mul (-32 * Real.pi ^ 2)).exp).const_mul 10).mul_const
        (Real.sin (4 * Real.pi * x))
    have h2 :=
      ((((hasDerivAt_id t).const_mul (-72 * Real.pi ^ 2)).exp).const_mul 5).mul_const
        (Real.sin (6 * Real.pi * x))
    rw [hfn_t]
    simpa using (h1.sub h2).deriv
  have hdx1 : (fun x' : ℝ ↦ deriv (fun x'' ↦ heat1DSol x'' t) x') =
      (fun x' : ℝ ↦ 10 * Real.exp (-32 * Real.pi ^ 2 * t) *
        (Real.cos (4 * Real.pi * x') * (4 * Real.pi))) -
      (fun x' : ℝ ↦ 5 * Real.exp (-72 * Real.pi ^ 2 * t) *
        (Real.cos (6 * Real.pi * x') * (6 * Real.pi))) := by
    ext x'
    have hfn_x : (fun x'' : ℝ ↦ heat1DSol x'' t) =
        (fun x'' : ℝ ↦ 10 * Real.exp (-32 * Real.pi ^ 2 * t) * Real.sin (4 * Real.pi * x'')) -
          (fun x'' : ℝ ↦ 5 * Real.exp (-72 * Real.pi ^ 2 * t) * Real.sin (6 * Real.pi * x'')) := rfl
    have h1 := (((hasDerivAt_id x').const_mul (4 * Real.pi)).sin).const_mul
      (10 * Real.exp (-32 * Real.pi ^ 2 * t))
    have h2 := (((hasDerivAt_id x').const_mul (6 * Real.pi)).sin).const_mul
      (5 * Real.exp (-72 * Real.pi ^ 2 * t))
    rw [hfn_x]
    simpa using (h1.sub h2).deriv
  have hdx2 : deriv (fun x' ↦ deriv (fun x'' ↦ heat1DSol x'' t) x') x =
      10 * Real.exp (-32 * Real.pi ^ 2 * t) *
          (-Real.sin (4 * Real.pi * x) * (4 * Real.pi) * (4 * Real.pi)) -
        5 * Real.exp (-72 * Real.pi ^ 2 * t) *
          (-Real.sin (6 * Real.pi * x) * (6 * Real.pi) * (6 * Real.pi)) := by
    rw [hdx1]
    have h1 := ((((hasDerivAt_id x).const_mul (4 * Real.pi)).cos).mul_const (4 * Real.pi)).const_mul
      (10 * Real.exp (-32 * Real.pi ^ 2 * t))
    have h2 := ((((hasDerivAt_id x).const_mul (6 * Real.pi)).cos).mul_const (6 * Real.pi)).const_mul
      (5 * Real.exp (-72 * Real.pi ^ 2 * t))
    simpa using (h1.sub h2).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdt, hdx2]; ring
  · simp [heat1DSol]
  · have hsin1 : Real.sin (4 * Real.pi * 5) = 0 := by
      have : 4 * Real.pi * 5 = (20 : ℕ) * Real.pi := by push_cast; ring
      rw [this, Real.sin_nat_mul_pi]
    have hsin2 : Real.sin (6 * Real.pi * 5) = 0 := by
      have : 6 * Real.pi * 5 = (30 : ℕ) * Real.pi := by push_cast; ring
      rw [this, Real.sin_nat_mul_pi]
    simp [heat1DSol, hsin1, hsin2]
  · simp [heat1DSol, heat1DInit]

/-! ### Example 3: Fractional Porous Medium Equation via He's Polynomials -/

/-- Homotopy / He's-polynomial iteration sequence $(v_n)_{n \ge 0}$ for Example 3:
$v_0(x, t) = x$, $v_1(x, t) = \frac{t^\alpha}{\Gamma(1 + \alpha)}$, and $v_n(x, t) = 0$ for
$n \ge 2$ (eq. 62). -/
noncomputable def fractionalPorousMediumApprox (α : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => fun x _ ↦ x
  | 1 => fun _ t ↦ t ^ α / Real.Gamma (1 + α)
  | _ + 2 => fun _ _ ↦ 0

/-- Exact solution $v(x, t) = x + \frac{t^\alpha}{\Gamma(1 + \alpha)}$ of the time-fractional
porous medium equation ${}^{C}D_t^\alpha v = D_x(v D_x v)$ with $v(x, 0) = x$ (eq. 63). -/
noncomputable def fractionalPorousMediumSol (α x t : ℝ) : ℝ :=
  x + t ^ α / Real.Gamma (1 + α)

/-- Unfolding lemma for `fractionalPorousMediumSol`. -/
lemma fractionalPorousMediumSol_def (α x t : ℝ) :
    fractionalPorousMediumSol α x t = x + t ^ α / Real.Gamma (1 + α) := by
  rw [fractionalPorousMediumSol]

/-- Homotopy / He's-polynomial recurrence verification in Example 3 (eq. 62):
$H_0(x, t) = x$ with $D_x H_0 = 1$,
$\Theta[v_1(x, \cdot)](s, u) = \frac{u^\alpha}{s^\alpha} \Theta[D_x H_0(x, \cdot)](s, u)$,
and for every $n \ge 1$, $H_n(x, t) = v_n(x, t)$ is independent of $x$ so $D_x H_n = 0$ and
$v_{n+1}(x, t) = 0$. -/
theorem fractionalPorousMedium_hePoly_recurrence {α : ℝ} (hα : 0 < α)
    {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (x t : ℝ) :
    hePoly (fractionalPorousMediumApprox α) 0 x t = x ∧
      deriv (fun ξ ↦ hePoly (fractionalPorousMediumApprox α) 0 ξ t) x = 1 ∧
      nlTransform (fractionalPorousMediumApprox α 1 x) s u =
        (u / s) ^ α *
          nlTransform (fun τ ↦ deriv (fun ξ ↦ hePoly (fractionalPorousMediumApprox α) 0 ξ τ) x)
            s u ∧
      ∀ n ≥ 1,
        hePoly (fractionalPorousMediumApprox α) n x t =
          fractionalPorousMediumApprox α n x t ∧
        deriv (fun ξ ↦ hePoly (fractionalPorousMediumApprox α) n ξ t) x = 0 := by
  have hH0 : ∀ ξ τ : ℝ, hePoly (fractionalPorousMediumApprox α) 0 ξ τ = ξ := by
    intro ξ τ
    rw [hePoly_zero]
    simp [fractionalPorousMediumApprox]
  have hdH0 : ∀ ξ τ : ℝ, deriv (fun η ↦ hePoly (fractionalPorousMediumApprox α) 0 η τ) ξ = 1 := by
    intro ξ τ
    simp [hH0]
  have htr_v1 : nlTransform (fractionalPorousMediumApprox α 1 x) s u =
      (u / s) ^ α *
        nlTransform (fun τ ↦ deriv (fun ξ ↦ hePoly (fractionalPorousMediumApprox α) 0 ξ τ) x)
          s u := by
    have hsu : 0 < s / u := div_pos hs hu
    have hgamma_ne : Real.Gamma (1 + α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have h1 : fractionalPorousMediumApprox α 1 x =
        fun τ : ℝ ↦ (Real.Gamma (1 + α))⁻¹ * (τ ^ α) := by
      ext τ; dsimp [fractionalPorousMediumApprox]; ring
    have hint_rpow : NLTransformIntegrable (fun τ : ℝ ↦ τ ^ α) s u := by
      rw [nlTransformIntegrable_iff]
      simpa [neg_mul] using integrableOn_exp_neg_mul_rpow_Ioi (α := α) (x := s / u)
        (by linarith) hsu
    have hlin := nlTransform_linear (v := fun τ : ℝ ↦ τ ^ α) (w := 0) (Real.Gamma (1 + α))⁻¹ 0
      hint_rpow (nlTransformIntegrable_zero s u)
    simp only [zero_mul, add_zero, Pi.zero_apply] at hlin
    rw [h1, hlin, nlTransform_rpow (by linarith) hsu]
    simp_rw [hdH0 x]
    rw [nlTransform_const 1 hsu]
    have hadd : α + 1 = 1 + α := add_comm α 1
    rw [hadd, Real.rpow_add (div_pos hu hs), Real.rpow_one]
    field_simp [hgamma_ne]
  refine ⟨hH0 x t, hdH0 x t, htr_v1, fun n hn ↦ ?_⟩
  have hconst_x : ∀ k ≥ 1, ∀ τ : ℝ,
      (fun ξ ↦ fractionalPorousMediumApprox α k ξ τ) =
        fun _ ↦ fractionalPorousMediumApprox α k 0 τ := by
    intro k hk τ
    rcases k with _ | _ | k
    · omega
    · rfl
    · rfl
  have hHn : ∀ ξ τ : ℝ,
      hePoly (fractionalPorousMediumApprox α) n ξ τ =
        fractionalPorousMediumApprox α n ξ τ := by
    intro ξ τ
    rw [hePoly_def, Finset.sum_range_succ]
    have hprev : ∑ k ∈ Finset.range n,
        fractionalPorousMediumApprox α k ξ τ *
          deriv (fun η ↦ fractionalPorousMediumApprox α (n - k) η τ) ξ = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hge1 : 1 ≤ n - k := by omega
      rw [hconst_x (n - k) hge1 τ, deriv_const, mul_zero]
    rw [hprev, zero_add, Nat.sub_self]
    simp [fractionalPorousMediumApprox]
  refine ⟨hHn x t, ?_⟩
  have hfn : (fun ξ ↦ hePoly (fractionalPorousMediumApprox α) n ξ t) =
      fun _ ↦ fractionalPorousMediumApprox α n 0 t := by
    ext ξ; rw [hHn ξ t, congrFun (hconst_x n hn t) ξ]
  rw [hfn, deriv_const]

/-- Transformed integral equation (eq. 59) satisfied by `fractionalPorousMediumSol` for
$0 < \alpha < 1$, $s > 0$, and $u > 0$:
$\Theta[v(x, \cdot)](s, u) = \frac{u}{s} x + \frac{u^\alpha}{s^\alpha} \Theta[D_x(v D_x v)](s, u)$.
-/
theorem fractionalPorousMediumSol_nlTransform_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (x : ℝ) :
    nlTransform (fractionalPorousMediumSol α x) s u =
      (u / s) * x +
        (u / s) ^ α *
          nlTransform (fun t ↦ deriv (fun ξ ↦ fractionalPorousMediumSol α ξ t *
            deriv (fun η ↦ fractionalPorousMediumSol α η t) ξ) x) s u := by
  have hsu : 0 < s / u := div_pos hs hu
  have hus : 0 < u / s := div_pos hu hs
  have hgamma_ne : Real.Gamma (1 + α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hint_const : NLTransformIntegrable (fun _ : ℝ ↦ x) s u := by
    rw [nlTransformIntegrable_iff]
    exact IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hsu) 0).const_mul x)
      (fun t _ ↦ by ring) measurableSet_Ioi
  have hint_rpow : NLTransformIntegrable (fun t : ℝ ↦ t ^ α) s u := by
    rw [nlTransformIntegrable_iff]
    simpa [neg_mul] using integrableOn_exp_neg_mul_rpow_Ioi (α := α) (x := s / u)
      (by linarith) hsu
  have hfn : fractionalPorousMediumSol α x =
      fun t : ℝ ↦ (1 : ℝ) * x + (Real.Gamma (1 + α))⁻¹ * (t ^ α) := by
    ext t; dsimp [fractionalPorousMediumSol]; ring
  rw [hfn, nlTransform_linear (1 : ℝ) (Real.Gamma (1 + α))⁻¹ hint_const hint_rpow,
    one_mul, nlTransform_const x hsu, nlTransform_rpow (by linarith) hsu]
  have hdx : ∀ t : ℝ, deriv (fun ξ ↦ fractionalPorousMediumSol α ξ t *
      deriv (fun η ↦ fractionalPorousMediumSol α η t) ξ) x = 1 := by
    intro t
    have hinner : (fun η : ℝ ↦ fractionalPorousMediumSol α η t) =
        fun η : ℝ ↦ η + t ^ α / Real.Gamma (1 + α) := rfl
    have hderiv_inner : ∀ ξ : ℝ, deriv (fun η ↦ fractionalPorousMediumSol α η t) ξ = 1 := by
      intro ξ
      rw [hinner]
      simp
    simp_rw [hderiv_inner, mul_one, hinner]
    simp
  simp_rw [hdx]
  rw [nlTransform_const 1 hsu]
  have hadd : α + 1 = 1 + α := add_comm α 1
  rw [hadd, Real.rpow_add hus, Real.rpow_one]
  field_simp [hgamma_ne]

/-- `fractionalPorousMediumSol` solves the time-fractional porous medium equation
${}^{C}D_t^\alpha v(x, t) = D_x(v(x, t) D_x v(x, t))$ with $v(x, 0) = x$ for $0 < \alpha < 1$
and $t > 0$ (eqs. 57–58, 63). -/
theorem fractionalPorousMediumSol_spec {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    caputoDeriv α 0 (fractionalPorousMediumSol α x) t =
      deriv (fun ξ ↦ fractionalPorousMediumSol α ξ t *
        deriv (fun η ↦ fractionalPorousMediumSol α η t) ξ) x ∧
      fractionalPorousMediumSol α x 0 = x := by
  have hgamma_ne : Real.Gamma (1 + α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hcap : caputoDeriv α 0 (fractionalPorousMediumSol α x) t = 1 := by
    have hdecomp : fractionalPorousMediumSol α x =
        fun τ : ℝ ↦ x + (Real.Gamma (1 + α))⁻¹ * (τ - 0) ^ α := by
      ext τ
      simp [fractionalPorousMediumSol, div_eq_mul_inv, mul_comm]
    have hderiv_pow : EqOn (deriv (fun r : ℝ ↦ (Real.Gamma (1 + α))⁻¹ * (r - 0) ^ α))
        (fun τ : ℝ ↦ ((Real.Gamma (1 + α))⁻¹ * α) * (τ - 0) ^ (α - 1)) (Ioo 0 t) := by
      intro τ hτ
      have hτ_pos : 0 < τ := hτ.1
      have hd : HasDerivAt (fun r : ℝ ↦ (Real.Gamma (1 + α))⁻¹ * (r - 0) ^ α)
          ((Real.Gamma (1 + α))⁻¹ * (α * (τ - 0) ^ (α - 1) * 1)) τ := by
        have h1 := ((hasDerivAt_id τ).sub_const (0 : ℝ)).rpow_const (p := α)
          (Or.inl (sub_ne_zero.mpr hτ_pos.ne'))
        simpa using h1.const_mul (Real.Gamma (1 + α))⁻¹
      rw [hd.deriv]
      ring
    have hderiv_const_add :
        deriv (fun τ : ℝ ↦ x + (Real.Gamma (1 + α))⁻¹ * (τ - 0) ^ α) =
          deriv (fun r : ℝ ↦ (Real.Gamma (1 + α))⁻¹ * (r - 0) ^ α) := by
      ext τ
      exact deriv_const_add x (f := fun r : ℝ ↦ (Real.Gamma (1 + α))⁻¹ * (r - 0) ^ α)
    have hrl_congr :
        riemannLiouvilleIntegral (1 - α) 0
            (deriv (fun r : ℝ ↦ (Real.Gamma (1 + α))⁻¹ * (r - 0) ^ α)) t =
          riemannLiouvilleIntegral (1 - α) 0
            (fun τ : ℝ ↦ ((Real.Gamma (1 + α))⁻¹ * α) * (τ - 0) ^ (α - 1)) t :=
      riemannLiouvilleIntegral_congr hderiv_pow
    rw [hdecomp, caputoDeriv_def, hderiv_const_add, hrl_congr]
    have hsmul_fn : (fun τ : ℝ ↦ ((Real.Gamma (1 + α))⁻¹ * α) * (τ - 0) ^ (α - 1)) =
        ((Real.Gamma (1 + α))⁻¹ * α) • (fun τ : ℝ ↦ (τ - 0) ^ (α - 1)) := by
      ext τ; simp [smul_eq_mul]
    rw [hsmul_fn, riemannLiouvilleIntegral_const_smul,
      riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hα1) (by linarith) ht]
    simp only [sub_zero, smul_eq_mul]
    have hg_num : α - 1 + 1 = α := by ring
    have hg_den : 1 - α + (α - 1) + 1 = 1 := by ring
    have hp0 : 1 - α + (α - 1) = 0 := by ring
    have hg1 : Real.Gamma (1 + α) = α * Real.Gamma α := by
      rw [add_comm, Real.Gamma_add_one hα0.ne']
    rw [hg_num, hg_den, hp0, Real.rpow_zero, Real.Gamma_one, hg1]
    field_simp [hgamma_ne, hα0.ne']
  have hdx : deriv (fun ξ ↦ fractionalPorousMediumSol α ξ t *
      deriv (fun η ↦ fractionalPorousMediumSol α η t) ξ) x = 1 := by
    have hinner : (fun η : ℝ ↦ fractionalPorousMediumSol α η t) =
        fun η : ℝ ↦ η + t ^ α / Real.Gamma (1 + α) := rfl
    have hderiv_inner : ∀ ξ : ℝ, deriv (fun η ↦ fractionalPorousMediumSol α η t) ξ = 1 := by
      intro ξ
      rw [hinner]
      simp
    simp_rw [hderiv_inner, mul_one, hinner]
    simp
  refine ⟨by rw [hcap, hdx], ?_⟩
  dsimp [fractionalPorousMediumSol]
  rw [Real.zero_rpow hα0.ne', zero_div, add_zero]

/-- Classical porous-medium specialization at $\alpha = 1$: $v(x, t) = x + t$ solves
$v_t(x, t) = D_x(v(x, t) D_x v(x, t))$ with $v(x, 0) = x$ (eq. 64). -/
theorem fractionalPorousMediumSol_spec_one (x t : ℝ) :
    fractionalPorousMediumSol 1 x t = x + t ∧
      deriv (fractionalPorousMediumSol 1 x) t =
        deriv (fun ξ ↦ fractionalPorousMediumSol 1 ξ t *
          deriv (fun η ↦ fractionalPorousMediumSol 1 η t) ξ) x ∧
      fractionalPorousMediumSol 1 x 0 = x := by
  have h1 : ∀ ξ τ : ℝ, fractionalPorousMediumSol 1 ξ τ = ξ + τ := by
    intro ξ τ
    have hg : Real.Gamma (1 + 1) = 1 := by
      have h : (1 : ℝ) + 1 = (1 : ℕ) + 1 := by norm_num
      rw [h, Real.Gamma_nat_eq_factorial]
      simp
    simp [fractionalPorousMediumSol, hg]
  have hinner : (fun ξ : ℝ ↦ fractionalPorousMediumSol 1 ξ t) = fun ξ : ℝ ↦ ξ + t := by
    ext ξ; exact h1 ξ t
  have hdt : deriv (fractionalPorousMediumSol 1 x) t = 1 := by
    have hdt_fn : fractionalPorousMediumSol 1 x = fun τ : ℝ ↦ x + τ := by
      ext τ; exact h1 x τ
    rw [hdt_fn]
    simp
  have hdx : deriv (fun ξ ↦ fractionalPorousMediumSol 1 ξ t *
      deriv (fun η ↦ fractionalPorousMediumSol 1 η t) ξ) x = 1 := by
    have hderiv_inner : ∀ ξ : ℝ, deriv (fun η ↦ fractionalPorousMediumSol 1 η t) ξ = 1 := by
      intro ξ
      rw [hinner]
      simp
    simp_rw [hderiv_inner, mul_one]
    rw [hinner]
    simp
  exact ⟨h1 x t, by rw [hdt, hdx], by simp [h1]⟩

end Papers.arxiv_1905_06157
