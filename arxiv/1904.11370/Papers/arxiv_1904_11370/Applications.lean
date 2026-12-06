module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shehu Maitama, Weidong Zhao, "New integral
   transform: Shehu transform a generalization of Sumudu and Laplace transform for solving
   differential equations", arXiv:1904.11370 (v1), https://arxiv.org/abs/1904.11370v1, DOI:
   https://doi.org/10.28924/2291-8639-17-2019-167. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_1904_11370.ElementaryTransforms
public import Papers.arxiv_1904_11370.MainProperties

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Applications of the Shehu Integral Transform to ODEs and PDEs

Formalization of Section 4 (`Template.tex` lines 790–1040) of Maitama and Zhao
(`arXiv:1904.11370v1`) under standard Lean axioms, covering all four ODE applications (Examples
1–4, –) and both PDE applications on $[0, 1] \times [0, \infty)$
(Examples 5–6, –: homogeneous heat and nonhomogeneous wave).

For every example we prove:
1. Forward Shehu-transform deduction of the algebraic image or transformed spatial BVP (via
   `shehuTransform_deriv_one`, `shehuTransform_deriv_two`, `hasDerivAt_shehuTransform_param`,
   linearity, and the elementary transforms).
2. Uniqueness of regular exponential-order solutions via Lerch uniqueness
   (`eq_of_shehuTransform_eq_of_continuousOn_Ici`) and a Dirichlet BVP maximum principle on
   $[0, 1]$ (`eq_zero_of_iteratedDeriv_two_eq_mul_sq`).
3. Direct verification that the closed-form solution satisfies the ODE/PDE, all initial/boundary
   conditions, and the derived Shehu transform formula.

## Main declarations

* Spatial Dirichlet BVP uniqueness: `Papers.arxiv_1904_11370.homogeneous_dirichlet_coeffs_zero`,
  `homogeneous_dirichlet_exp_basis_eq_zero`, `eq_zero_of_iteratedDeriv_two_eq_mul_sq`,
  `eq_of_iteratedDeriv_two_sub_mul_sq_eq`.
* Example 1 (first-order homogeneous ODE): `example1Sol`, `example1Sol_def`,
  `example1_shehuTransform_eq`, `example1_sol_satisfies`, `example1_unique`.
* Example 2 (second-order nonhomogeneous ODE): `example2Sol`, `example2Sol_def`,
  `example2_shehuTransform_eq`, `example2_sol_satisfies`, `example2_unique`.
* Example 3 (second-order exponential-forced ODE): `example3Sol`, `example3Sol_def`,
  `example3_shehuTransform_eq`, `example3_sol_satisfies`, `example3_unique`.
* Example 4 (second-order damped-sine ODE, repaired): `example4Sol`, `example4Sol_def`,
  `example4_shehuTransform_eq`, `example4_sol_satisfies`, `example4_unique`.
* Example 5 (homogeneous heat PDE on $[0, 1] \times [0, \infty)$): `example5Sol`,
  `example5Sol_def`, `example5_particular_satisfies`, `example5_shehuTransform_eq`,
  `example5_sol_satisfies`, `example5_unique`.
* Example 6 (nonhomogeneous wave PDE on $[0, 1] \times [0, \infty)$): `example6Sol`,
  `example6Sol_def`, `example6_particular_satisfies`, `example6_shehuTransform_eq`,
  `example6_sol_satisfies`, `example6_unique`.

## Source correspondence

Formalizes Section 4 (`Template.tex` lines 790–1040) of `arXiv:1904.11370v1`:
* Example 1 (–, L794–817): `example1*`.
* Example 2 (–, L818–841): `example2*`.
* Example 3 (–, L843–867): `example3*`.
* Example 4 (–, L869–891): `example4*`.
* Example 5 & Figure 1 (–, L892–961): `example5*`.
* Example 6 & Figure 2 (–, L962–1040): `example6*`.

## Formalization Notes

In Example 4 (`Template.tex`, line 890), the source writes
$\frac{1}{3} e^{-t}\sin(t) + \frac{2}{3} e^{-t}\sin(2t)$ for the inverse Shehu transform of
$\frac{1}{3}\frac{u^2}{(s+u)^2+u^2} + \frac{2}{3}\frac{u^2}{(s+u)^2+(2u)^2}$, which violates
$v'(0) = 1$; the true coefficient of $e^{-t}\sin(2t)$ is $\frac{1}{3}$. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1904_11370

open Filter MeasureTheory Set Topology

/-! ### Private calculus, integrability, ODE, and spatial Leibniz helpers -/

private lemma shehuIntegrable_congr {v w : ℝ → ℝ} {s u : ℝ}
    (h : ∀ t > 0, v t = w t) (hv : ShehuIntegrable v s u) : ShehuIntegrable w s u :=
  shehuIntegrable_iff.mpr <| (shehuIntegrable_iff.mp hv).congr_fun
    (fun t ht ↦ by dsimp only; rw [h t ht]) measurableSet_Ioi

private lemma shehuIntegrable_const_mul {v : ℝ → ℝ} {s u : ℝ} (c : ℝ)
    (hv : ShehuIntegrable v s u) : ShehuIntegrable (fun t ↦ c * v t) s u := by
  simpa [zero_mul, add_zero] using shehuIntegrable_linear c 0 hv hv

private lemma hasDerivAt_exp_mul (a t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (a * x)) (a * Real.exp (a * t)) t := by
  simpa [mul_comm] using (by simpa using (hasDerivAt_id t).const_mul a :
    HasDerivAt (fun x : ℝ ↦ a * x) a t).exp

private lemma hasDerivAt_sin_mul (a t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sin (a * x)) (a * Real.cos (a * t)) t := by
  simpa [mul_comm] using (by simpa using (hasDerivAt_id t).const_mul a :
    HasDerivAt (fun x : ℝ ↦ a * x) a t).sin

private lemma hasDerivAt_cos_mul (a t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.cos (a * x)) (-(a * Real.sin (a * t))) t := by
  have hc := (by simpa using (hasDerivAt_id t).const_mul a :
    HasDerivAt (fun x : ℝ ↦ a * x) a t).cos
  convert hc using 1; ring

private lemma iteratedDeriv_two_eq {f f' f'' : ℝ → ℝ}
    (h1 : ∀ t, HasDerivAt f (f' t) t) (h2 : ∀ t, HasDerivAt f' (f'' t) t) (t : ℝ) :
    iteratedDeriv 2 f t = f'' t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv f = f' from funext fun x ↦ (h1 x).deriv]
  exact (h2 t).deriv

private lemma shehuTransform_second_order_linear {v g : ℝ → ℝ} {a b s u : ℝ}
    (hcont : ∀ k < 2, ContinuousWithinAt (iteratedDeriv k v) (Ici 0) 0)
    (hdiff : ∀ k < 2, ∀ t > 0, DifferentiableAt ℝ (iteratedDeriv k v) t)
    (hint : ∀ k ≤ 2, ShehuIntegrable (iteratedDeriv k v) s u)
    (htend : ∀ k < 2,
      Tendsto (fun t : ℝ ↦ Real.exp (-s * t / u) * iteratedDeriv k v t) atTop (𝓝 0))
    (hode : ∀ t > 0, iteratedDeriv 2 v t + a * deriv v t + b * v t = g t) :
    (s ^ 2 / u ^ 2 + a * (s / u) + b) * shehuTransform v s u -
      (s / u + a) * v 0 - deriv v 0 = shehuTransform g s u := by
  have hi0 : ShehuIntegrable v s u := by simpa only [iteratedDeriv_zero] using hint 0 (by decide)
  have hi1 : ShehuIntegrable (deriv v) s u := by
    simpa only [iteratedDeriv_one] using hint 1 (by decide)
  have hil : ShehuIntegrable (fun t ↦ 1 * iteratedDeriv 2 v t + a * deriv v t) s u :=
    shehuIntegrable_linear 1 a (hint 2 le_rfl) hi1
  have hcomb : shehuTransform (fun t ↦ (1 * iteratedDeriv 2 v t + a * deriv v t) + b * v t) s u =
      shehuTransform g s u := shehuTransform_congr fun t ht ↦ by linarith [hode t ht]
  rw [shehuTransform_add hil (shehuIntegrable_const_mul b hi0),
    shehuTransform_linear 1 a (hint 2 le_rfl) hi1, shehuTransform_const_mul,
    shehuTransform_deriv_two hcont hdiff hint htend,
    shehuTransform_deriv_one (by simpa only [iteratedDeriv_zero] using hcont 0 (by decide))
      (fun t ht ↦ by simpa only [iteratedDeriv_zero] using hdiff 0 (by decide) t ht)
      hi0 hi1 (by simpa only [iteratedDeriv_zero] using htend 0 (by decide))] at hcomb
  linarith

private lemma second_order_ode_shehu_prep {v g : ℝ → ℝ} {α β a b s₀ : ℝ}
    (hv_cont : ContinuousOn v (Ici 0)) (hv'_cont : ContinuousOn (deriv v) (Ici 0))
    (hβ : 0 ≤ β) (hexp : ∀ k < 2, IsExpOrderOn (iteratedDeriv k v) α β)
    (hs₀ : α < s₀) (hg : ∀ s ≥ s₀, ShehuIntegrable g s 1)
    (hode : ∀ t > 0, iteratedDeriv 2 v t + a * deriv v t + b * v t = g t) :
    ShehuIntegrable v s₀ 1 ∧
    (∀ k < 2, ContinuousWithinAt (iteratedDeriv k v) (Ici 0) 0) ∧
    (∀ s ≥ s₀, (∀ k ≤ 2, ShehuIntegrable (iteratedDeriv k v) s 1) ∧
      ∀ k < 2, Tendsto (fun t : ℝ ↦ Real.exp (-s * t / 1) * iteratedDeriv k v t)
        atTop (𝓝 0)) := by
  have hsα : ∀ s ≥ s₀, α * 1 < s := fun s hs ↦ by linarith
  have hi0 : ∀ s ≥ s₀, ShehuIntegrable v s 1 := fun s hs ↦
    (shehuIntegrable_of_isPiecewiseContinuousOnIci_isExpOrderOn
      (isPiecewiseContinuousOnIci_of_continuousOn hv_cont) hβ
      (by simpa only [iteratedDeriv_zero] using hexp 0 (by decide)) zero_lt_one (hsα s hs)).1
  have hi1 : ∀ s ≥ s₀, ShehuIntegrable (deriv v) s 1 := fun s hs ↦
    (shehuIntegrable_of_isPiecewiseContinuousOnIci_isExpOrderOn
      (isPiecewiseContinuousOnIci_of_continuousOn hv'_cont) hβ
      (by simpa only [iteratedDeriv_one] using hexp 1 (by decide)) zero_lt_one (hsα s hs)).1
  refine ⟨hi0 s₀ le_rfl, fun k hk ↦ ?_, fun s hs ↦ ⟨fun k hk ↦ ?_,
      fun k hk ↦ tendsto_exp_neg_mul_of_isExpOrderOn (hexp k hk) zero_lt_one (hsα s hs)⟩⟩
  · match k with
    | 0 => simpa only [iteratedDeriv_zero] using hv_cont 0 self_mem_Ici
    | 1 => simpa only [iteratedDeriv_one] using hv'_cont 0 self_mem_Ici
  · match k with
    | 0 => simpa only [iteratedDeriv_zero] using hi0 s hs
    | 1 => simpa only [iteratedDeriv_one] using hi1 s hs
    | 2 =>
      have heq : ∀ t > 0, (1 : ℝ) * ((-a) * deriv v t + (-b) * v t) + 1 * g t =
          iteratedDeriv 2 v t := fun t ht ↦ by linarith [hode t ht]
      exact shehuIntegrable_congr heq
        (shehuIntegrable_linear 1 1 (shehuIntegrable_linear (-a) (-b) (hi1 s hs) (hi0 s hs))
          (hg s hs))

private lemma exp_mul_bound_le {N α s t z : ℝ} (hz : |z| ≤ N * Real.exp (α * t)) :
    |Real.exp (-s * t / 1) * z| ≤ N * Real.exp (-(s - α) * t) := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-s * t / 1) * |z|
      ≤ Real.exp (-s * t / 1) * (N * Real.exp (α * t)) :=
        mul_le_mul_of_nonneg_left hz (Real.exp_nonneg _)
    _ = N * (Real.exp (-s * t / 1) * Real.exp (α * t)) := by ring
    _ = N * Real.exp (-(s - α) * t) := by rw [← Real.exp_add]; congr 2; ring

private lemma spatial_shehuTransform_leibniz {v : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} {s u : ℝ}
    (hx_cont : ∀ t > 0, ContinuousOn (fun x ↦ v x t) (Icc 0 1))
    (hx_meas0 : ∀ y ∈ Icc (0 : ℝ) 1, AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-s * t / u) * v y t) (volume.restrict (Ioi (0 : ℝ))))
    (hx_meas : ∀ k ≤ 2, ∀ y ∈ Ioo (0 : ℝ) 1, AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-s * t / u) * iteratedDeriv k (fun x ↦ v x t) y)
      (volume.restrict (Ioi (0 : ℝ))))
    (hbound_int : IntegrableOn bound (Ioi (0 : ℝ)))
    (hx_bound0 : ∀ t > 0, ∀ y ∈ Icc (0 : ℝ) 1, |Real.exp (-s * t / u) * v y t| ≤ bound t)
    (hx_bound : ∀ k < 2, ∀ t > 0, ∀ y ∈ Ioo (0 : ℝ) 1,
      |Real.exp (-s * t / u) * iteratedDeriv (k + 1) (fun x ↦ v x t) y| ≤ bound t)
    (hx_diff : ∀ k < 2, ∀ t > 0, ∀ y ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (iteratedDeriv k (fun x ↦ v x t)) y) :
    ContinuousOn (fun x ↦ shehuTransform (v x) s u) (Icc 0 1) ∧
    (∀ y ∈ Icc (0 : ℝ) 1, ShehuIntegrable (v y) s u) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun y ↦ shehuTransform (v y) s u)
        (deriv (fun y ↦ shehuTransform (v y) s u) x) x ∧
      HasDerivAt (deriv (fun y ↦ shehuTransform (v y) s u))
        (shehuTransform (fun t ↦ iteratedDeriv 2 (fun ξ ↦ v ξ t) x) s u) x ∧
      ShehuIntegrable (fun t ↦ iteratedDeriv 2 (fun ξ ↦ v ξ t) x) s u) := by
  have hint0 : ∀ y ∈ Icc (0 : ℝ) 1, ShehuIntegrable (v y) s u := fun y hy ↦
    shehuIntegrable_iff.mpr <| hbound_int.mono' (hx_meas0 y hy) <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs]; exact hx_bound0 t ht y hy
  have hcontV : ContinuousOn (fun x ↦ shehuTransform (v x) s u) (Icc 0 1) := by
    rw [show (fun x ↦ shehuTransform (v x) s u) =
        (fun x ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-s * t / u) * v x t) from
      funext fun x ↦ shehuTransform_eq_integral (v x) s u]
    refine MeasureTheory.continuousOn_of_dominated hx_meas0 (fun y hy ↦ ?_) hbound_int ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs]; exact hx_bound0 t ht y hy
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact continuousOn_const.mul (hx_cont t ht)
  have h1 : ∀ y ∈ Ioo (0 : ℝ) 1,
      ShehuIntegrable (fun t ↦ deriv (fun ξ ↦ v ξ t) y) s u ∧
      HasDerivAt (fun z ↦ shehuTransform (v z) s u)
        (shehuTransform (fun t ↦ deriv (fun ξ ↦ v ξ t) y) s u) y := by
    intro y hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo y hy
    exact hasDerivAt_shehuTransform_param (v := v)
      (v' := fun z t ↦ deriv (fun ξ ↦ v ξ t) z) (bound := bound) hε
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun z hz ↦
        hx_meas0 z (Ioo_subset_Icc_self hz))
      (hint0 y (Ioo_subset_Icc_self hy))
      (by simpa only [iteratedDeriv_one] using hx_meas 1 (by decide) y hy) hbound_int
      (fun t ht z hz ↦ by
        have hd := hx_diff 0 (by decide) t ht z (hball hz)
        rw [iteratedDeriv_zero] at hd; exact hd.hasDerivAt)
      (fun t ht z hz ↦ by
        have hb := hx_bound 0 (by decide) t ht z (hball hz)
        simpa only [zero_add, iteratedDeriv_one] using hb)
  refine ⟨hcontV, hint0, fun x hx ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo x hx
  have h2 := hasDerivAt_shehuTransform_param
    (v := fun z t ↦ deriv (fun ξ ↦ v ξ t) z)
    (v' := fun z t ↦ iteratedDeriv 2 (fun ξ ↦ v ξ t) z) (bound := bound) hε
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun z hz ↦ by
      simpa only [iteratedDeriv_one] using hx_meas 1 (by decide) z hz)
    (h1 x hx).1 (hx_meas 2 le_rfl x hx) hbound_int
    (fun t ht z hz ↦ by
      have hd := hx_diff 1 (by decide) t ht z (hball hz)
      rw [iteratedDeriv_one] at hd
      convert hd.hasDerivAt using 1
      rw [iteratedDeriv_succ, iteratedDeriv_one])
    (fun t ht z hz ↦ hx_bound 1 (by decide) t ht z (hball hz))
  have hev : deriv (fun y ↦ shehuTransform (v y) s u) =ᶠ[𝓝 x]
      (fun z ↦ shehuTransform (fun t ↦ deriv (fun ξ ↦ v ξ t) z) s u) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun z hz ↦ (h1 z hz).2.deriv
  have hdx := (h1 x hx).2
  exact ⟨by rwa [← hdx.deriv] at hdx, h2.2.congr_of_eventuallyEq hev, h2.1⟩

private lemma sin_mul_bvp {A ω c B : ℝ}
    (hω : Real.sin ω = 0) (halg : -(ω ^ 2) * A = c * A + B) :
    let Vp : ℝ → ℝ := fun x ↦ A * Real.sin (ω * x)
    (∀ x : ℝ, HasDerivAt Vp (deriv Vp x) x) ∧
    (∀ x : ℝ, HasDerivAt (deriv Vp) (c * Vp x + B * Real.sin (ω * x)) x) ∧
    (∀ x : ℝ, iteratedDeriv 2 Vp x - c * Vp x = B * Real.sin (ω * x)) ∧
    Vp 0 = 0 ∧ Vp 1 = 0 := by
  intro Vp
  have hd1 : ∀ x : ℝ, HasDerivAt Vp (A * (ω * Real.cos (ω * x))) x :=
    fun x ↦ (hasDerivAt_sin_mul ω x).const_mul A
  have hd2 : ∀ x : ℝ, HasDerivAt (fun y ↦ A * (ω * Real.cos (ω * y)))
      (-(ω ^ 2) * A * Real.sin (ω * x)) x := fun x ↦ by
    have hc := ((hasDerivAt_cos_mul ω x).const_mul ω).const_mul A
    convert hc using 1; ring
  have hderiv_eq : deriv Vp = fun y ↦ A * (ω * Real.cos (ω * y)) := funext fun y ↦ (hd1 y).deriv
  have heq (x : ℝ) : -(ω ^ 2) * A * Real.sin (ω * x) = c * Vp x + B * Real.sin (ω * x) := by
    dsimp only [Vp]; linear_combination Real.sin (ω * x) * halg
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, by simp [Vp], by simp [Vp, hω]⟩
  · have h := hd1 x; rwa [← h.deriv] at h
  · rw [hderiv_eq, ← heq x]; exact hd2 x
  · rw [iteratedDeriv_two_eq hd1 hd2 x, heq x]; ring

/-! ### Spatial Dirichlet boundary-value uniqueness on $[0, 1]$ -/

/-- If $c > 0$ and $\alpha_1 e^{cx} + \alpha_2 e^{-cx}$ vanishes at $x = 0$ and $x = 1$, then
$\alpha_1 = \alpha_2 = 0$. -/
theorem homogeneous_dirichlet_coeffs_zero {c α₁ α₂ : ℝ} (hc : 0 < c)
    (h0 : α₁ + α₂ = 0) (h1 : α₁ * Real.exp c + α₂ * Real.exp (-c) = 0) :
    α₁ = 0 ∧ α₂ = 0 := by
  have hα₂ : α₂ = -α₁ := by linarith
  rw [hα₂] at h1
  have hfac : α₁ * (Real.exp c - Real.exp (-c)) = 0 := by linarith
  have hne : Real.exp c - Real.exp (-c) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by linarith)).ne'
  have hα₁ : α₁ = 0 := (mul_eq_zero.mp hfac).resolve_right hne
  exact ⟨hα₁, by linarith⟩

/-- Any exponential solution $\alpha_1 e^{cx} + \alpha_2 e^{-cx}$ ($c > 0$) vanishing at $x = 0$
and $x = 1$ vanishes identically. -/
theorem homogeneous_dirichlet_exp_basis_eq_zero {c α₁ α₂ : ℝ} (hc : 0 < c)
    (h0 : α₁ + α₂ = 0) (h1 : α₁ * Real.exp c + α₂ * Real.exp (-c) = 0) (x : ℝ) :
    α₁ * Real.exp (c * x) + α₂ * Real.exp (-c * x) = 0 := by
  obtain ⟨rfl, rfl⟩ := homogeneous_dirichlet_coeffs_zero hc h0 h1
  ring

private lemma le_zero_of_hasDerivAt_deriv_eq_mul_sq {c : ℝ} {w : ℝ → ℝ} (hc : 0 < c)
    (hw_cont : ContinuousOn w (Icc 0 1))
    (hderiv1 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt w (deriv w x) x)
    (hderiv2 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv w) (c ^ 2 * w x) x)
    (h0 : w 0 ≤ 0) (h1 : w 1 ≤ 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, w x ≤ 0 := by
  by_contra h
  push Not at h
  obtain ⟨x₁, hx₁_mem, hx₁_pos⟩ := h
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hw_cont
  have hx₀_pos : 0 < w x₀ := hx₁_pos.trans_le (hx₀_max hx₁_mem)
  have hx₀_Ioo : x₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hx₀_mem.1 (fun heq ↦ by rw [← heq] at hx₀_pos; linarith),
     lt_of_le_of_ne hx₀_mem.2 (fun heq ↦ by rw [heq] at hx₀_pos; linarith)⟩
  have hloc : IsLocalMax w x₀ :=
    hx₀_max.isLocalMax (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx₀_Ioo) Ioo_subset_Icc_self)
  have hdw0 : deriv w x₀ = 0 := hloc.deriv_eq_zero
  have hslope : Tendsto (slope (deriv w) x₀) (𝓝[>] x₀) (𝓝 (c ^ 2 * w x₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hderiv2 x₀ hx₀_Ioo)).mono_left
      (nhdsWithin_mono x₀ fun _ hx ↦ ne_of_gt hx)
  have hev_pos : ∀ᶠ x in 𝓝[>] x₀, 0 < deriv w x := by
    filter_upwards [hslope.eventually (Ioi_mem_nhds (mul_pos (sq_pos_of_pos hc) hx₀_pos)),
      self_mem_nhdsWithin] with x hpos hgt
    rwa [slope_def_field, hdw0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hgt)] at hpos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
  obtain ⟨δ, hδ, hδ_prop⟩ := hev_pos
  set ε : ℝ := min (δ / 2) ((1 - x₀) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hx₀_Ioo.2))
  have hx₀ε_lt1 : x₀ + ε < 1 := by linarith [min_le_right (δ / 2) ((1 - x₀) / 2), hx₀_Ioo.2]
  have hdiff_on : DifferentiableOn ℝ w (Ioo x₀ (x₀ + ε)) := fun y hy ↦
    (hderiv1 y ⟨hx₀_Ioo.1.trans hy.1, hy.2.trans hx₀ε_lt1⟩).differentiableAt
      |>.differentiableWithinAt
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope w (lt_add_of_pos_right x₀ hε_pos)
    (hw_cont.mono fun y hy ↦ ⟨hx₀_mem.1.trans hy.1, hy.2.trans hx₀ε_lt1.le⟩) hdiff_on
  have hξ_dist : dist ξ x₀ < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
    linarith [min_le_left (δ / 2) ((1 - x₀) / 2), hξ.2]
  have hξ_pos : 0 < deriv w ξ := hδ_prop hξ_dist hξ.1
  rw [hξ_eq, div_pos_iff_of_pos_right (by linarith)] at hξ_pos
  have hle : w (x₀ + ε) ≤ w x₀ := hx₀_max ⟨by linarith [hx₀_mem.1], hx₀ε_lt1.le⟩
  linarith

/-- Maximum-principle uniqueness for $w''(x) = c^2 w(x)$ on $(0, 1)$ ($c > 0$) with
$w(0) = w(1) = 0$. -/
theorem eq_zero_of_iteratedDeriv_two_eq_mul_sq {c : ℝ} {w : ℝ → ℝ} (hc : 0 < c)
    (hw_cont : ContinuousOn w (Icc 0 1))
    (hderiv1 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt w (deriv w x) x)
    (hderiv2 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv w) (c ^ 2 * w x) x)
    (h0 : w 0 = 0) (h1 : w 1 = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, w x = 0 := by
  have hle := le_zero_of_hasDerivAt_deriv_eq_mul_sq hc hw_cont hderiv1 hderiv2 h0.le h1.le
  have hge : ∀ x ∈ Icc (0 : ℝ) 1, -w x ≤ 0 := by
    refine le_zero_of_hasDerivAt_deriv_eq_mul_sq hc hw_cont.neg (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      (by linarith) (by linarith)
    · have hd := (hderiv1 x hx).neg; rwa [← hd.deriv] at hd
    · rw [show deriv (fun y ↦ -w y) = fun y ↦ -deriv w y from funext fun _ ↦ deriv.neg]
      have hd := (hderiv2 x hx).neg
      convert hd using 1; ring
  exact fun x hx ↦ by linarith [hle x hx, hge x hx]

/-- Uniqueness for $V''(x) - c^2 V(x) = f(x)$ on $(0, 1)$ ($c > 0$) with $V(0) = V(1) = 0$. -/
theorem eq_of_iteratedDeriv_two_sub_mul_sq_eq {c : ℝ} {V Vp f : ℝ → ℝ} (hc : 0 < c)
    (hV_cont : ContinuousOn V (Icc 0 1)) (hVp_cont : ContinuousOn Vp (Icc 0 1))
    (hV1 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt V (deriv V x) x)
    (hVp1 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt Vp (deriv Vp x) x)
    (hV2 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv V) (c ^ 2 * V x + f x) x)
    (hVp2 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv Vp) (c ^ 2 * Vp x + f x) x)
    (hV0 : V 0 = 0) (hV1_end : V 1 = 0) (hVp0 : Vp 0 = 0) (hVp1_end : Vp 1 = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, V x = Vp x := by
  have hzero : ∀ x ∈ Icc (0 : ℝ) 1, V x - Vp x = 0 := by
    refine eq_zero_of_iteratedDeriv_two_eq_mul_sq hc (hV_cont.sub hVp_cont)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) (by linarith) (by linarith)
    · have hd := (hV1 x hx).sub (hVp1 x hx); rwa [← hd.deriv] at hd
    · have hev : deriv (fun y ↦ V y - Vp y) =ᶠ[𝓝 x] fun y ↦ deriv V y - deriv Vp y :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦
          ((hV1 y hy).sub (hVp1 y hy)).deriv
      convert ((hV2 x hx).sub (hVp2 x hx)).congr_of_eventuallyEq hev using 1; ring
  exact fun x hx ↦ sub_eq_zero.mp (hzero x hx)

/-! ### Example 1: First-order ODE $v'(t) + v(t) = 0$, $v(0) = 1$ -/

/-- Closed-form solution $v(t) = e^{-t}$ to $v'(t) + v(t) = 0$, $v(0) = 1$. -/
noncomputable def example1Sol (t : ℝ) : ℝ := Real.exp (-t)

/-- Definitional unfolding lemma for `example1Sol`. -/
theorem example1Sol_def (t : ℝ) : example1Sol t = Real.exp (-t) := by rfl

/-- Forward Shehu-transform deduction for $v'(t) + v(t) = 0$, $v(0) = 1$. -/
theorem example1_shehuTransform_eq {v : ℝ → ℝ} {s u : ℝ} (hu : 0 < u) (hsu : -u < s)
    (hcont : ContinuousWithinAt v (Ici 0) 0) (hdiff : ∀ t > 0, DifferentiableAt ℝ v t)
    (hv : ShehuIntegrable v s u) (hv' : ShehuIntegrable (deriv v) s u)
    (htend : Tendsto (fun t : ℝ ↦ Real.exp (-s * t / u) * v t) atTop (𝓝 0))
    (hode : ∀ t > 0, deriv v t + v t = 0) (hv0 : v 0 = 1) :
    shehuTransform v s u = u / (s + u) := by
  have hsum : shehuTransform (fun t ↦ deriv v t + v t) s u = 0 := by
    rw [shehuTransform_congr hode, shehuTransform_zero]
  rw [shehuTransform_add hv' hv, shehuTransform_deriv_one hcont hdiff hv hv' htend, hv0] at hsum
  have hpos : 0 < s + u := by linarith
  have hcoeff : (s / u + 1) ≠ 0 := by
    rw [show s / u + 1 = (s + u) / u by field_simp]; positivity
  apply mul_left_cancel₀ hcoeff
  have hlhs : (s / u + 1) * shehuTransform v s u = 1 := by linarith
  rw [hlhs]; field_simp

/-- Direct verification that `example1Sol` satisfies the ODE, initial condition, and Shehu
transform formula $u / (s + u)$. -/
theorem example1_sol_satisfies :
    (∀ t : ℝ, deriv example1Sol t + example1Sol t = 0) ∧
    example1Sol 0 = 1 ∧
    (∀ s u : ℝ, 0 < u → -u < s → shehuTransform example1Sol s u = u / (s + u)) := by
  have hfn : example1Sol = fun t : ℝ ↦ Real.exp ((-1) * t) := funext fun t ↦ by
    simp [example1Sol_def]
  refine ⟨fun t ↦ ?_, by simp [example1Sol_def], fun s u hu hsu ↦ ?_⟩
  · rw [hfn, (hasDerivAt_exp_mul (-1) t).deriv]; ring
  · rw [hfn, shehuTransform_exp hu (α := -1) (by linarith)]; congr 1; ring

/-- Uniqueness for $v'(t) + v(t) = 0$, $v(0) = 1$ among continuous exponential-order solutions. -/
theorem example1_unique {v : ℝ → ℝ} {α β : ℝ} (hv_cont : ContinuousOn v (Ici 0))
    (hdiff : ∀ t > 0, DifferentiableAt ℝ v t) (hβ : 0 ≤ β) (hexp : IsExpOrderOn v α β)
    (hode : ∀ t > 0, deriv v t + v t = 0) (hv0 : v 0 = 1) :
    ∀ t ≥ 0, v t = example1Sol t := by
  set s₀ : ℝ := max α 0 + 1
  have hsα : ∀ s ≥ s₀, α * 1 < s := fun s hs ↦ by linarith [le_max_left α 0]
  have hspos : ∀ s ≥ s₀, (0 : ℝ) < s := fun s hs ↦ by linarith [le_max_right α 0]
  have hv_int : ∀ s ≥ s₀, ShehuIntegrable v s 1 := fun s hs ↦
    (shehuIntegrable_of_isPiecewiseContinuousOnIci_isExpOrderOn
      (isPiecewiseContinuousOnIci_of_continuousOn hv_cont) hβ hexp zero_lt_one (hsα s hs)).1
  have hsol_int : ShehuIntegrable example1Sol s₀ 1 :=
    shehuIntegrable_congr (fun t _ ↦ by simp [example1Sol_def])
      (shehuIntegrable_exp zero_lt_one (α := -1) (by linarith [hspos s₀ le_rfl]))
  refine eq_of_shehuTransform_eq_of_continuousOn_Ici hv_cont
    (by rw [show example1Sol = fun t ↦ Real.exp (-t) from funext example1Sol_def]; fun_prop)
    zero_lt_one (hv_int s₀ le_rfl) hsol_int fun s hs ↦ ?_
  have hv'_int : ShehuIntegrable (deriv v) s 1 :=
    shehuIntegrable_congr (fun t ht ↦ show (-1) * v t = deriv v t by linarith [hode t ht])
      (shehuIntegrable_const_mul (-1) (hv_int s hs))
  rw [example1_shehuTransform_eq zero_lt_one (by linarith [hspos s hs])
      (hv_cont 0 self_mem_Ici) hdiff (hv_int s hs) hv'_int
      (tendsto_exp_neg_mul_of_isExpOrderOn hexp zero_lt_one (hsα s hs)) hode hv0,
    example1_sol_satisfies.2.2 s 1 zero_lt_one (by linarith [hspos s hs])]

/-! ### Example 2: Second-order ODE $v''(t) + v'(t) = 1$, $v(0) = v'(0) = 0$ -/

/-- Closed-form solution $v(t) = -1 + t + e^{-t}$ to $v''(t) + v'(t) = 1$,
$v(0) = v'(0) = 0$. -/
noncomputable def example2Sol (t : ℝ) : ℝ := -1 + t + Real.exp (-t)

/-- Definitional unfolding lemma for `example2Sol`. -/
theorem example2Sol_def (t : ℝ) : example2Sol t = -1 + t + Real.exp (-t) := by rfl

/-- Forward Shehu-transform deduction for $v''(t) + v'(t) = 1$, $v(0) = v'(0) = 0$. -/
theorem example2_shehuTransform_eq {v : ℝ → ℝ} {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (hcont : ∀ k < 2, ContinuousWithinAt (iteratedDeriv k v) (Ici 0) 0)
    (hdiff : ∀ k < 2, ∀ t > 0, DifferentiableAt ℝ (iteratedDeriv k v) t)
    (hint : ∀ k ≤ 2, ShehuIntegrable (iteratedDeriv k v) s u)
    (htend : ∀ k < 2,
      Tendsto (fun t : ℝ ↦ Real.exp (-s * t / u) * iteratedDeriv k v t) atTop (𝓝 0))
    (hode : ∀ t > 0, iteratedDeriv 2 v t + deriv v t = 1)
    (hv0 : v 0 = 0) (hv'0 : deriv v 0 = 0) :
    shehuTransform v s u = -(u / s) + u ^ 2 / s ^ 2 + u / (s + u) := by
  have heq := shehuTransform_second_order_linear (a := 1) (b := 0) (g := fun _ ↦ 1)
    hcont hdiff hint htend (fun t ht ↦ by linarith [hode t ht])
  rw [hv0, hv'0, shehuTransform_one hs hu] at heq
  have hsu : 0 < s + u := by linarith
  have hcoeff : (s ^ 2 / u ^ 2 + s / u) ≠ 0 := by positivity
  apply mul_left_cancel₀ hcoeff
  have hlhs : (s ^ 2 / u ^ 2 + s / u) * shehuTransform v s u = u / s := by linarith
  rw [hlhs]; field_simp; ring

/-- Direct verification that `example2Sol` satisfies the ODE, initial conditions, and Shehu
transform formula. -/
theorem example2_sol_satisfies :
    (∀ t : ℝ, iteratedDeriv 2 example2Sol t + deriv example2Sol t = 1) ∧
    example2Sol 0 = 0 ∧
    deriv example2Sol 0 = 0 ∧
    (∀ s u : ℝ, 0 < s → 0 < u →
      shehuTransform example2Sol s u = -(u / s) + u ^ 2 / s ^ 2 + u / (s + u)) := by
  have hd1 : ∀ t : ℝ, HasDerivAt example2Sol (1 - Real.exp (-t)) t := fun t ↦ by
    have h1 := ((hasDerivAt_const t (-1 : ℝ)).add (hasDerivAt_id t)).add
      (by simpa [neg_mul] using hasDerivAt_exp_mul (-1) t)
    convert h1 using 1
    · ext x; simp [example2Sol_def]
    · ring
  have hd2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-t)) t := fun t ↦ by
    have h1 := (hasDerivAt_const t (1 : ℝ)).sub
      (by simpa [neg_mul] using hasDerivAt_exp_mul (-1) t)
    convert h1 using 1; ring
  refine ⟨fun t ↦ ?_, by simp [example2Sol_def], by simp [(hd1 0).deriv], fun s u hs hu ↦ ?_⟩
  · rw [iteratedDeriv_two_eq hd1 hd2 t, (hd1 t).deriv]; ring
  · have hcongr : shehuTransform example2Sol s u =
        shehuTransform (fun t ↦ ((-1 : ℝ) * 1 + 1 * t) + Real.exp ((-1) * t)) s u :=
      shehuTransform_congr fun t _ ↦ by simp [example2Sol_def]
    have hi_id : ShehuIntegrable (fun t : ℝ ↦ t) s u := by
      simpa using shehuIntegrable_pow hs hu 1
    rw [hcongr,
      shehuTransform_add (shehuIntegrable_linear (-1) 1 (shehuIntegrable_one hs hu) hi_id)
        (shehuIntegrable_exp hu (α := -1) (by linarith)),
      shehuTransform_linear (-1) 1 (shehuIntegrable_one hs hu) hi_id,
      shehuTransform_one hs hu, shehuTransform_id hs hu,
      shehuTransform_exp hu (α := -1) (by linarith), show s - -1 * u = s + u by ring]
    have hsu : s + u ≠ 0 := by linarith
    field_simp

/-- Uniqueness for $v''(t) + v'(t) = 1$, $v(0) = v'(0) = 0$ among $C^1$ exponential-order
solutions. -/
theorem example2_unique {v : ℝ → ℝ} {α β : ℝ}
    (hv_cont : ContinuousOn v (Ici 0)) (hv'_cont : ContinuousOn (deriv v) (Ici 0))
    (hdiff : ∀ k < 2, ∀ t > 0, DifferentiableAt ℝ (iteratedDeriv k v) t)
    (hβ : 0 ≤ β) (hexp : ∀ k < 2, IsExpOrderOn (iteratedDeriv k v) α β)
    (hode : ∀ t > 0, iteratedDeriv 2 v t + deriv v t = 1)
    (hv0 : v 0 = 0) (hv'0 : deriv v 0 = 0) :
    ∀ t ≥ 0, v t = example2Sol t := by
  set s₀ : ℝ := max α 0 + 1
  have hspos : ∀ s ≥ s₀, (0 : ℝ) < s := fun s hs ↦ by linarith [le_max_right α 0]
  obtain ⟨hv_int, hcont_all, hprep⟩ := second_order_ode_shehu_prep (a := 1) (b := 0)
    (g := fun _ ↦ 1) hv_cont hv'_cont hβ hexp (by linarith [le_max_left α 0])
    (fun s hs ↦ shehuIntegrable_one (hspos s hs) zero_lt_one) (fun t ht ↦ by linarith [hode t ht])
  have hi_id : ShehuIntegrable (fun t : ℝ ↦ t) s₀ 1 := by
    simpa using shehuIntegrable_pow (hspos s₀ le_rfl) zero_lt_one 1
  have hsol_int : ShehuIntegrable example2Sol s₀ 1 :=
    shehuIntegrable_congr (fun t _ ↦ show (1 : ℝ) * ((-1) * 1 + 1 * t) +
        1 * Real.exp ((-1) * t) = example2Sol t by simp [example2Sol_def]) <|
      shehuIntegrable_linear 1 1
        (shehuIntegrable_linear (-1) 1 (shehuIntegrable_one (hspos s₀ le_rfl) zero_lt_one) hi_id)
        (shehuIntegrable_exp zero_lt_one (α := -1) (by linarith [hspos s₀ le_rfl]))
  refine eq_of_shehuTransform_eq_of_continuousOn_Ici hv_cont
    (by rw [show example2Sol = fun t ↦ -1 + t + Real.exp (-t) from funext example2Sol_def]
        fun_prop)
    zero_lt_one hv_int hsol_int fun s hs ↦ ?_
  rw [example2_shehuTransform_eq (hspos s hs) zero_lt_one hcont_all hdiff
      (hprep s hs).1 (hprep s hs).2 hode hv0 hv'0,
    example2_sol_satisfies.2.2.2 s 1 (hspos s hs) zero_lt_one]

/-! ### Example 3: Second-order ODE $v''(t) - 3v'(t) + 2v(t) = e^{3t}$, $v(0) = 1$, $v'(0) = 0$ -/

/-- Closed-form solution $v(t) = \frac{5}{2}e^t - 2e^{2t} + \frac{1}{2}e^{3t}$ to
$v''(t) - 3v'(t) + 2v(t) = e^{3t}$, $v(0) = 1$, $v'(0) = 0$. -/
noncomputable def example3Sol (t : ℝ) : ℝ :=
  (5 / 2) * Real.exp t - 2 * Real.exp (2 * t) + (1 / 2) * Real.exp (3 * t)

/-- Definitional unfolding lemma for `example3Sol`. -/
theorem example3Sol_def (t : ℝ) :
    example3Sol t = (5 / 2) * Real.exp t - 2 * Real.exp (2 * t) + (1 / 2) * Real.exp (3 * t) := by
  rfl

/-- Forward Shehu-transform deduction for $v''(t) - 3v'(t) + 2v(t) = e^{3t}$, $v(0) = 1$,
$v'(0) = 0$. -/
theorem example3_shehuTransform_eq {v : ℝ → ℝ} {s u : ℝ} (hu : 0 < u) (hsu : 3 * u < s)
    (hcont : ∀ k < 2, ContinuousWithinAt (iteratedDeriv k v) (Ici 0) 0)
    (hdiff : ∀ k < 2, ∀ t > 0, DifferentiableAt ℝ (iteratedDeriv k v) t)
    (hint : ∀ k ≤ 2, ShehuIntegrable (iteratedDeriv k v) s u)
    (htend : ∀ k < 2,
      Tendsto (fun t : ℝ ↦ Real.exp (-s * t / u) * iteratedDeriv k v t) atTop (𝓝 0))
    (hode : ∀ t > 0, iteratedDeriv 2 v t - 3 * deriv v t + 2 * v t = Real.exp (3 * t))
    (hv0 : v 0 = 1) (hv'0 : deriv v 0 = 0) :
    shehuTransform v s u =
      (5 / 2) * (u / (s - u)) - 2 * (u / (s - 2 * u)) + (1 / 2) * (u / (s - 3 * u)) := by
  have heq := shehuTransform_second_order_linear (a := -3) (b := 2)
    (g := fun t ↦ Real.exp (3 * t)) hcont hdiff hint htend (fun t ht ↦ by linarith [hode t ht])
  rw [hv0, hv'0, shehuTransform_exp hu (α := 3) hsu] at heq
  set a : ℝ := s - u
  set b : ℝ := s - 2 * u
  set c : ℝ := s - 3 * u
  have ha : a ≠ 0 := by linarith
  have hb : b ≠ 0 := by linarith
  have hc : c ≠ 0 := by linarith
  have hcoeff : (s ^ 2 / u ^ 2 - 3 * (s / u) + 2) ≠ 0 := by
    rw [show s ^ 2 / u ^ 2 - 3 * (s / u) + 2 = a * b / u ^ 2 by
      dsimp only [a, b]; field_simp; ring]
    exact div_ne_zero (mul_ne_zero ha hb) (pow_ne_zero 2 hu.ne')
  apply mul_left_cancel₀ hcoeff
  have hlhs : (s ^ 2 / u ^ 2 - 3 * (s / u) + 2) * shehuTransform v s u =
      u / c + s / u - 3 := by linarith
  rw [hlhs]; field_simp; dsimp only [a, b, c]; ring

/-- Direct verification that `example3Sol` satisfies the ODE, initial conditions, and Shehu
transform formula. -/
theorem example3_sol_satisfies :
    (∀ t : ℝ, iteratedDeriv 2 example3Sol t - 3 * deriv example3Sol t + 2 * example3Sol t =
      Real.exp (3 * t)) ∧
    example3Sol 0 = 1 ∧
    deriv example3Sol 0 = 0 ∧
    (∀ s u : ℝ, 0 < u → 3 * u < s →
      shehuTransform example3Sol s u =
        (5 / 2) * (u / (s - u)) - 2 * (u / (s - 2 * u)) + (1 / 2) * (u / (s - 3 * u))) := by
  have hd1 : ∀ t : ℝ, HasDerivAt example3Sol
      ((5 / 2) * Real.exp t - 4 * Real.exp (2 * t) + (3 / 2) * Real.exp (3 * t)) t := fun t ↦ by
    have h1 := (((Real.hasDerivAt_exp t).const_mul (5 / 2 : ℝ)).sub
      ((hasDerivAt_exp_mul 2 t).const_mul (2 : ℝ))).add
      ((hasDerivAt_exp_mul 3 t).const_mul (1 / 2 : ℝ))
    convert h1 using 1
    · ext x; simp [example3Sol_def]
    · ring
  have hd2 : ∀ t : ℝ, HasDerivAt
      (fun x : ℝ ↦ (5 / 2) * Real.exp x - 4 * Real.exp (2 * x) + (3 / 2) * Real.exp (3 * x))
      ((5 / 2) * Real.exp t - 8 * Real.exp (2 * t) + (9 / 2) * Real.exp (3 * t)) t := fun t ↦ by
    have h1 := (((Real.hasDerivAt_exp t).const_mul (5 / 2 : ℝ)).sub
      ((hasDerivAt_exp_mul 2 t).const_mul (4 : ℝ))).add
      ((hasDerivAt_exp_mul 3 t).const_mul (3 / 2 : ℝ))
    convert h1 using 1; ring
  refine ⟨fun t ↦ ?_, by simp [example3Sol_def]; norm_num,
      by simp [(hd1 0).deriv]; norm_num, fun s u hu hsu ↦ ?_⟩
  · rw [iteratedDeriv_two_eq hd1 hd2 t, (hd1 t).deriv, example3Sol_def]; ring
  · have hcongr : shehuTransform example3Sol s u =
        shehuTransform (fun t ↦
          ((5 / 2 : ℝ) * Real.exp (1 * t) + (-2 : ℝ) * Real.exp (2 * t)) +
            (1 / 2 : ℝ) * Real.exp (3 * t)) s u :=
      shehuTransform_congr fun t _ ↦ by simp [example3Sol_def]; ring
    have hi1 := shehuIntegrable_exp (s := s) hu (α := 1) (by linarith)
    have hi2 := shehuIntegrable_exp (s := s) hu (α := 2) (by linarith)
    have hi3 := shehuIntegrable_exp (s := s) hu (α := 3) hsu
    rw [hcongr, shehuTransform_add (shehuIntegrable_linear (5 / 2) (-2) hi1 hi2)
        (shehuIntegrable_const_mul (1 / 2) hi3),
      shehuTransform_linear (5 / 2) (-2) hi1 hi2, shehuTransform_const_mul,
      shehuTransform_exp hu (α := 1) (by linarith),
      shehuTransform_exp hu (α := 2) (by linarith),
      shehuTransform_exp hu (α := 3) hsu]
    simp only [one_mul]; ring

/-- Uniqueness for $v''(t) - 3v'(t) + 2v(t) = e^{3t}$, $v(0) = 1$, $v'(0) = 0$ among $C^1$
exponential-order solutions. -/
theorem example3_unique {v : ℝ → ℝ} {α β : ℝ}
    (hv_cont : ContinuousOn v (Ici 0)) (hv'_cont : ContinuousOn (deriv v) (Ici 0))
    (hdiff : ∀ k < 2, ∀ t > 0, DifferentiableAt ℝ (iteratedDeriv k v) t)
    (hβ : 0 ≤ β) (hexp : ∀ k < 2, IsExpOrderOn (iteratedDeriv k v) α β)
    (hode : ∀ t > 0, iteratedDeriv 2 v t - 3 * deriv v t + 2 * v t = Real.exp (3 * t))
    (hv0 : v 0 = 1) (hv'0 : deriv v 0 = 0) :
    ∀ t ≥ 0, v t = example3Sol t := by
  set s₀ : ℝ := max α 3 + 1
  have hs3 : ∀ s ≥ s₀, 3 * (1 : ℝ) < s := fun s hs ↦ by linarith [le_max_right α 3]
  obtain ⟨hv_int, hcont_all, hprep⟩ := second_order_ode_shehu_prep (a := -3) (b := 2)
    (g := fun t ↦ Real.exp (3 * t)) hv_cont hv'_cont hβ hexp (by linarith [le_max_left α 3])
    (fun s hs ↦ shehuIntegrable_exp zero_lt_one (α := 3) (hs3 s hs))
    (fun t ht ↦ by linarith [hode t ht])
  have hsol_int : ShehuIntegrable example3Sol s₀ 1 :=
    shehuIntegrable_congr (fun t _ ↦ show (1 : ℝ) * ((5 / 2 : ℝ) * Real.exp (1 * t) +
        (-2 : ℝ) * Real.exp (2 * t)) + (1 / 2 : ℝ) * Real.exp (3 * t) = example3Sol t by
          simp [example3Sol_def]; ring) <|
      shehuIntegrable_linear 1 (1 / 2)
        (shehuIntegrable_linear (5 / 2) (-2)
          (shehuIntegrable_exp zero_lt_one (α := 1) (by linarith [hs3 s₀ le_rfl]))
          (shehuIntegrable_exp zero_lt_one (α := 2) (by linarith [hs3 s₀ le_rfl])))
        (shehuIntegrable_exp zero_lt_one (α := 3) (hs3 s₀ le_rfl))
  refine eq_of_shehuTransform_eq_of_continuousOn_Ici hv_cont
    (by rw [show example3Sol = fun t ↦ (5 / 2) * Real.exp t - 2 * Real.exp (2 * t) +
        (1 / 2) * Real.exp (3 * t) from funext example3Sol_def]; fun_prop)
    zero_lt_one hv_int hsol_int fun s hs ↦ ?_
  rw [example3_shehuTransform_eq zero_lt_one (hs3 s hs) hcont_all hdiff
      (hprep s hs).1 (hprep s hs).2 hode hv0 hv'0,
    example3_sol_satisfies.2.2.2 s 1 zero_lt_one (hs3 s hs)]

/-! ### Example 4: Second-order ODE $v''(t) + 2v'(t) + 5v(t) = e^{-t}\sin t$ (repaired) -/

/-- Repaired closed-form solution
$v(t) = \frac{1}{3} e^{-t}\sin(t) + \frac{1}{3} e^{-t}\sin(2t)$ to
$v''(t) + 2v'(t) + 5v(t) = e^{-t}\sin(t)$, $v(0) = 0$, $v'(0) = 1$. -/
noncomputable def example4Sol (t : ℝ) : ℝ :=
  (1 / 3) * Real.exp (-t) * Real.sin t + (1 / 3) * Real.exp (-t) * Real.sin (2 * t)

/-- Definitional unfolding lemma for `example4Sol`. -/
theorem example4Sol_def (t : ℝ) :
    example4Sol t =
      (1 / 3) * Real.exp (-t) * Real.sin t + (1 / 3) * Real.exp (-t) * Real.sin (2 * t) := by
  rfl

/-- Forward Shehu-transform deduction for $v''(t) + 2v'(t) + 5v(t) = e^{-t}\sin(t)$,
$v(0) = 0$, $v'(0) = 1$. -/
theorem example4_shehuTransform_eq {v : ℝ → ℝ} {s u : ℝ} (hu : 0 < u) (hsu : -u < s)
    (hcont : ∀ k < 2, ContinuousWithinAt (iteratedDeriv k v) (Ici 0) 0)
    (hdiff : ∀ k < 2, ∀ t > 0, DifferentiableAt ℝ (iteratedDeriv k v) t)
    (hint : ∀ k ≤ 2, ShehuIntegrable (iteratedDeriv k v) s u)
    (htend : ∀ k < 2,
      Tendsto (fun t : ℝ ↦ Real.exp (-s * t / u) * iteratedDeriv k v t) atTop (𝓝 0))
    (hode : ∀ t > 0, iteratedDeriv 2 v t + 2 * deriv v t + 5 * v t = Real.exp (-t) * Real.sin t)
    (hv0 : v 0 = 0) (hv'0 : deriv v 0 = 1) :
    shehuTransform v s u =
      (1 / 3) * (u ^ 2 / ((s + u) ^ 2 + u ^ 2)) +
        (2 / 3) * (u ^ 2 / ((s + u) ^ 2 + (2 * u) ^ 2)) := by
  have hrhs : shehuTransform (fun t ↦ Real.exp (-t) * Real.sin t) s u =
      u ^ 2 / ((s + u) ^ 2 + u ^ 2) := by
    rw [shehuTransform_congr (w := fun t ↦ Real.exp ((-1) * t) * Real.sin (1 * t))
        (fun t _ ↦ by simp),
      shehuTransform_exp_mul_sin hu (β := -1) (by linarith) 1]
    congr 1 <;> ring
  have heq := shehuTransform_second_order_linear (a := 2) (b := 5)
    (g := fun t ↦ Real.exp (-t) * Real.sin t) hcont hdiff hint htend hode
  rw [hv0, hv'0, hrhs] at heq
  have hcoeff : (s ^ 2 / u ^ 2 + 2 * (s / u) + 5) ≠ 0 := by
    rw [show s ^ 2 / u ^ 2 + 2 * (s / u) + 5 = ((s + u) ^ 2 + (2 * u) ^ 2) / u ^ 2 by
      field_simp; ring]
    positivity
  apply mul_left_cancel₀ hcoeff
  have hlhs : (s ^ 2 / u ^ 2 + 2 * (s / u) + 5) * shehuTransform v s u =
      u ^ 2 / ((s + u) ^ 2 + u ^ 2) + 1 := by linarith
  rw [hlhs]; field_simp; ring

/-- Direct verification that the repaired `example4Sol` satisfies the ODE, initial conditions
$v(0) = 0$ and $v'(0) = 1$, and Shehu transform formula. -/
theorem example4_sol_satisfies :
    (∀ t : ℝ, iteratedDeriv 2 example4Sol t + 2 * deriv example4Sol t + 5 * example4Sol t =
      Real.exp (-t) * Real.sin t) ∧
    example4Sol 0 = 0 ∧
    deriv example4Sol 0 = 1 ∧
    (∀ s u : ℝ, 0 < u → -u < s →
      shehuTransform example4Sol s u =
        (1 / 3) * (u ^ 2 / ((s + u) ^ 2 + u ^ 2)) +
          (2 / 3) * (u ^ 2 / ((s + u) ^ 2 + (2 * u) ^ 2))) := by
  have hde (t : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
    simpa [neg_mul] using hasDerivAt_exp_mul (-1) t
  have hd_es (a t : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) * Real.sin (a * x))
      (Real.exp (-t) * (a * Real.cos (a * t) - Real.sin (a * t))) t := by
    convert (hde t).mul (hasDerivAt_sin_mul a t) using 1; ring
  have hd_ec (a t : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) * Real.cos (a * x))
      (Real.exp (-t) * (-Real.cos (a * t) - a * Real.sin (a * t))) t := by
    convert (hde t).mul (hasDerivAt_cos_mul a t) using 1; ring
  have hd1 : ∀ t : ℝ, HasDerivAt example4Sol
      ((1 / 3) * (Real.exp (-t) * (Real.cos t - Real.sin t)) +
        (1 / 3) * (Real.exp (-t) * (2 * Real.cos (2 * t) - Real.sin (2 * t)))) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) * Real.sin x)
        (Real.exp (-t) * (Real.cos t - Real.sin t)) t := by simpa only [one_mul] using hd_es 1 t
    convert (h1.const_mul (1 / 3 : ℝ)).add ((hd_es 2 t).const_mul (1 / 3 : ℝ)) using 1
    ext x; simp [example4Sol_def]; ring
  have hd2 : ∀ t : ℝ, HasDerivAt
      (fun x : ℝ ↦ (1 / 3) * (Real.exp (-x) * (Real.cos x - Real.sin x)) +
        (1 / 3) * (Real.exp (-x) * (2 * Real.cos (2 * x) - Real.sin (2 * x))))
      ((1 / 3) * (-2 * Real.exp (-t) * Real.cos t) +
        (1 / 3) * (-3 * Real.exp (-t) * Real.sin (2 * t) -
          4 * Real.exp (-t) * Real.cos (2 * t))) t := fun t ↦ by
    have h1a : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) * Real.cos x)
        (Real.exp (-t) * (-Real.cos t - Real.sin t)) t := by simpa only [one_mul] using hd_ec 1 t
    have h1b : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) * Real.sin x)
        (Real.exp (-t) * (Real.cos t - Real.sin t)) t := by simpa only [one_mul] using hd_es 1 t
    have hA : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) * (Real.cos x - Real.sin x))
        (-2 * Real.exp (-t) * Real.cos t) t := by
      convert h1a.sub h1b using 1
      · ext x; simp only [Pi.sub_apply]; ring
      · ring
    have hB : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) * (2 * Real.cos (2 * x) - Real.sin (2 * x)))
        (-3 * Real.exp (-t) * Real.sin (2 * t) - 4 * Real.exp (-t) * Real.cos (2 * t)) t := by
      convert ((hd_ec 2 t).const_mul (2 : ℝ)).sub (hd_es 2 t) using 1
      · ext x; simp only [Pi.sub_apply]; ring
      · ring
    exact (hA.const_mul (1 / 3 : ℝ)).add (hB.const_mul (1 / 3 : ℝ))
  refine ⟨fun t ↦ ?_, by simp [example4Sol_def],
      by simp [(hd1 0).deriv]; norm_num, fun s u hu hsu ↦ ?_⟩
  · rw [iteratedDeriv_two_eq hd1 hd2 t, (hd1 t).deriv, example4Sol_def]; ring
  · have hcongr : shehuTransform example4Sol s u =
        shehuTransform (fun t ↦ (1 / 3 : ℝ) * (Real.exp ((-1) * t) * Real.sin (1 * t)) +
          (1 / 3 : ℝ) * (Real.exp ((-1) * t) * Real.sin (2 * t))) s u :=
      shehuTransform_congr fun t _ ↦ by simp [example4Sol_def]; ring
    have hi1 := shehuIntegrable_exp_mul_sin (s := s) hu (β := -1) (by linarith) 1
    have hi2 := shehuIntegrable_exp_mul_sin (s := s) hu (β := -1) (by linarith) 2
    rw [hcongr, shehuTransform_linear (1 / 3) (1 / 3) hi1 hi2,
      shehuTransform_exp_mul_sin hu (β := -1) (by linarith) 1,
      shehuTransform_exp_mul_sin hu (β := -1) (by linarith) 2,
      show (s - -1 * u) ^ 2 + 1 ^ 2 * u ^ 2 = (s + u) ^ 2 + u ^ 2 by ring,
      show (s - -1 * u) ^ 2 + 2 ^ 2 * u ^ 2 = (s + u) ^ 2 + (2 * u) ^ 2 by ring]
    field_simp

/-- Uniqueness for $v''(t) + 2v'(t) + 5v(t) = e^{-t}\sin(t)$, $v(0) = 0$, $v'(0) = 1$ among
$C^1$ exponential-order solutions. -/
theorem example4_unique {v : ℝ → ℝ} {α β : ℝ}
    (hv_cont : ContinuousOn v (Ici 0)) (hv'_cont : ContinuousOn (deriv v) (Ici 0))
    (hdiff : ∀ k < 2, ∀ t > 0, DifferentiableAt ℝ (iteratedDeriv k v) t)
    (hβ : 0 ≤ β) (hexp : ∀ k < 2, IsExpOrderOn (iteratedDeriv k v) α β)
    (hode : ∀ t > 0, iteratedDeriv 2 v t + 2 * deriv v t + 5 * v t = Real.exp (-t) * Real.sin t)
    (hv0 : v 0 = 0) (hv'0 : deriv v 0 = 1) :
    ∀ t ≥ 0, v t = example4Sol t := by
  set s₀ : ℝ := max α 0 + 1
  have hspos : ∀ s ≥ s₀, (0 : ℝ) < s := fun s hs ↦ by linarith [le_max_right α 0]
  obtain ⟨hv_int, hcont_all, hprep⟩ := second_order_ode_shehu_prep (a := 2) (b := 5) (s₀ := s₀)
    (g := fun t ↦ Real.exp (-t) * Real.sin t) hv_cont hv'_cont hβ hexp
    (by linarith [le_max_left α 0])
    (fun s hs ↦ shehuIntegrable_congr (fun t _ ↦ show Real.exp ((-1) * t) * Real.sin (1 * t) =
      Real.exp (-t) * Real.sin t by simp)
      (shehuIntegrable_exp_mul_sin (s := s) zero_lt_one (β := -1) (by linarith [hspos s hs]) 1))
    hode
  have hsol_int : ShehuIntegrable example4Sol s₀ 1 :=
    shehuIntegrable_congr (fun t _ ↦ show (1 / 3 : ℝ) * (Real.exp ((-1) * t) * Real.sin (1 * t)) +
        (1 / 3 : ℝ) * (Real.exp ((-1) * t) * Real.sin (2 * t)) = example4Sol t by
          simp [example4Sol_def]; ring) <|
      shehuIntegrable_linear (1 / 3) (1 / 3)
        (shehuIntegrable_exp_mul_sin zero_lt_one (β := -1) (by linarith [hspos s₀ le_rfl]) 1)
        (shehuIntegrable_exp_mul_sin zero_lt_one (β := -1) (by linarith [hspos s₀ le_rfl]) 2)
  refine eq_of_shehuTransform_eq_of_continuousOn_Ici hv_cont
    (by rw [show example4Sol = fun t ↦ (1 / 3) * Real.exp (-t) * Real.sin t +
        (1 / 3) * Real.exp (-t) * Real.sin (2 * t) from funext example4Sol_def]; fun_prop)
    zero_lt_one hv_int hsol_int fun s hs ↦ ?_
  rw [example4_shehuTransform_eq zero_lt_one (by linarith [hspos s hs]) hcont_all hdiff
      (hprep s hs).1 (hprep s hs).2 hode hv0 hv'0,
    example4_sol_satisfies.2.2.2 s 1 zero_lt_one (by linarith [hspos s hs])]

/-! ### Example 5: Homogeneous heat PDE $v_t = v_{xx}$ on $[0, 1] \times [0, \infty)$ -/

/-- Closed-form solution $v(x, t) = 3 e^{-4\pi^2 t}\sin(2\pi x)$ to the homogeneous heat
initial-boundary value problem. -/
noncomputable def example5Sol (x t : ℝ) : ℝ :=
  3 * Real.exp (-4 * Real.pi ^ 2 * t) * Real.sin (2 * Real.pi * x)

/-- Definitional unfolding lemma for `example5Sol`. -/
theorem example5Sol_def (x t : ℝ) :
    example5Sol x t = 3 * Real.exp (-4 * Real.pi ^ 2 * t) * Real.sin (2 * Real.pi * x) := by
  rfl

/-- Verification of the particular solution
$V_p(x, s, u) = \frac{3u}{s + 4\pi^2 u}\sin(2\pi x)$ to $V''(x) - (s/u) V(x) = -3\sin(2\pi x)$,
$V(0) = V(1) = 0$. -/
theorem example5_particular_satisfies {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    let Vp : ℝ → ℝ := fun x ↦ (3 * u / (s + 4 * Real.pi ^ 2 * u)) * Real.sin (2 * Real.pi * x)
    (∀ x : ℝ, HasDerivAt Vp (deriv Vp x) x) ∧
    (∀ x : ℝ, HasDerivAt (deriv Vp) ((s / u) * Vp x + (-3 * Real.sin (2 * Real.pi * x))) x) ∧
    (∀ x : ℝ, iteratedDeriv 2 Vp x - (s / u) * Vp x = -3 * Real.sin (2 * Real.pi * x)) ∧
    Vp 0 = 0 ∧ Vp 1 = 0 := by
  have hden : 0 < s + 4 * Real.pi ^ 2 * u := by positivity
  simpa only [neg_mul] using
    sin_mul_bvp (A := 3 * u / (s + 4 * Real.pi ^ 2 * u)) (ω := 2 * Real.pi)
      (c := s / u) (B := -3) (by simp) (by field_simp; ring)

/-- Forward Shehu-transform deduction for the homogeneous heat PDE $v_t = v_{xx}$ on
$[0, 1] \times [0, \infty)$. -/
theorem example5_shehuTransform_eq {v : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} {s u : ℝ}
    (hs : 0 < s) (hu : 0 < u)
    (ht_cont : ∀ x ∈ Ioo (0 : ℝ) 1, ContinuousWithinAt (v x) (Ici 0) 0)
    (ht_diff : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t > 0, DifferentiableAt ℝ (v x) t)
    (ht_tend : ∀ x ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun t : ℝ ↦ Real.exp (-s * t / u) * v x t) atTop (𝓝 0))
    (hx_cont : ∀ t > 0, ContinuousOn (fun x ↦ v x t) (Icc 0 1))
    (hx_meas0 : ∀ y ∈ Icc (0 : ℝ) 1, AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-s * t / u) * v y t) (volume.restrict (Ioi (0 : ℝ))))
    (hx_meas : ∀ k ≤ 2, ∀ y ∈ Ioo (0 : ℝ) 1, AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-s * t / u) * iteratedDeriv k (fun x ↦ v x t) y)
      (volume.restrict (Ioi (0 : ℝ))))
    (hbound_int : IntegrableOn bound (Ioi (0 : ℝ)))
    (hx_bound0 : ∀ t > 0, ∀ y ∈ Icc (0 : ℝ) 1, |Real.exp (-s * t / u) * v y t| ≤ bound t)
    (hx_bound : ∀ k < 2, ∀ t > 0, ∀ y ∈ Ioo (0 : ℝ) 1,
      |Real.exp (-s * t / u) * iteratedDeriv (k + 1) (fun x ↦ v x t) y| ≤ bound t)
    (hx_diff : ∀ k < 2, ∀ t > 0, ∀ y ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (iteratedDeriv k (fun x ↦ v x t)) y)
    (hpde : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t > 0, deriv (v x) t = iteratedDeriv 2 (fun ξ ↦ v ξ t) x)
    (hbc0 : ∀ t > 0, v 0 t = 0) (hbc1 : ∀ t > 0, v 1 t = 0)
    (hic : ∀ x ∈ Ioo (0 : ℝ) 1, v x 0 = 3 * Real.sin (2 * Real.pi * x)) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      shehuTransform (v x) s u =
        (3 * u / (s + 4 * Real.pi ^ 2 * u)) * Real.sin (2 * Real.pi * x) := by
  obtain ⟨hcontV, hint0, hleib⟩ :=
    spatial_shehuTransform_leibniz hx_cont hx_meas0 hx_meas hbound_int hx_bound0 hx_bound hx_diff
  obtain ⟨hVp1, hVp2, _, hVp0, hVp1_end⟩ := example5_particular_satisfies hs hu
  set c : ℝ := Real.sqrt (s / u)
  have hc_sq : c ^ 2 = s / u := Real.sq_sqrt (div_pos hs hu).le
  refine eq_of_iteratedDeriv_two_sub_mul_sq_eq (f := fun x ↦ -3 * Real.sin (2 * Real.pi * x))
    (Real.sqrt_pos.mpr (div_pos hs hu)) hcontV (by fun_prop) (fun x hx ↦ (hleib x hx).1)
    (fun x _ ↦ hVp1 x) (fun x hx ↦ ?_) (fun x _ ↦ by rw [hc_sq]; exact hVp2 x)
    (by rw [shehuTransform_congr hbc0, shehuTransform_zero])
    (by rw [shehuTransform_congr hbc1, shehuTransform_zero]) hVp0 hVp1_end
  have hint_dt : ShehuIntegrable (deriv (v x)) s u :=
    shehuIntegrable_congr (fun t ht ↦ (hpde x hx t ht).symm) (hleib x hx).2.2
  have hst : shehuTransform (fun t ↦ iteratedDeriv 2 (fun ξ ↦ v ξ t) x) s u =
      c ^ 2 * shehuTransform (v x) s u + (-3 * Real.sin (2 * Real.pi * x)) := by
    rw [← shehuTransform_congr (fun t ht ↦ hpde x hx t ht),
      shehuTransform_deriv_one (ht_cont x hx) (ht_diff x hx)
        (hint0 x (Ioo_subset_Icc_self hx)) hint_dt (ht_tend x hx), hic x hx, hc_sq]; ring
  rw [← hst]; exact (hleib x hx).2.1

/-- Direct verification that `example5Sol` satisfies the heat PDE, boundary and initial
conditions, and its Shehu transform formula. -/
theorem example5_sol_satisfies :
    (∀ x t : ℝ, deriv (example5Sol x) t = iteratedDeriv 2 (fun ξ ↦ example5Sol ξ t) x) ∧
    (∀ t : ℝ, example5Sol 0 t = 0) ∧
    (∀ t : ℝ, example5Sol 1 t = 0) ∧
    (∀ x : ℝ, example5Sol x 0 = 3 * Real.sin (2 * Real.pi * x)) ∧
    (∀ x s u : ℝ, 0 < u → -4 * Real.pi ^ 2 * u < s →
      shehuTransform (example5Sol x) s u =
        (3 * u / (s + 4 * Real.pi ^ 2 * u)) * Real.sin (2 * Real.pi * x)) := by
  refine ⟨fun x t ↦ ?_, fun t ↦ by simp [example5Sol_def], fun t ↦ by simp [example5Sol_def],
      fun x ↦ by simp [example5Sol_def], fun x s u hu hsu ↦ ?_⟩
  · have hdt : HasDerivAt (example5Sol x)
        (3 * ((-4 * Real.pi ^ 2) * Real.exp (-4 * Real.pi ^ 2 * t)) *
          Real.sin (2 * Real.pi * x)) t := by
      convert ((hasDerivAt_exp_mul (-4 * Real.pi ^ 2) t).const_mul (3 : ℝ)).mul_const
        (Real.sin (2 * Real.pi * x)) using 1
      ext τ; simp [example5Sol_def]
    have hdx1 (y : ℝ) : HasDerivAt (fun ξ ↦ example5Sol ξ t)
        (3 * Real.exp (-4 * Real.pi ^ 2 * t) * (2 * Real.pi * Real.cos (2 * Real.pi * y))) y :=
      (hasDerivAt_sin_mul (2 * Real.pi) y).const_mul (3 * Real.exp (-4 * Real.pi ^ 2 * t))
    have hdx2 (y : ℝ) : HasDerivAt
        (fun ξ ↦ 3 * Real.exp (-4 * Real.pi ^ 2 * t) * (2 * Real.pi * Real.cos (2 * Real.pi * ξ)))
        (3 * Real.exp (-4 * Real.pi ^ 2 * t) *
          (-(4 * Real.pi ^ 2) * Real.sin (2 * Real.pi * y))) y := by
      convert ((hasDerivAt_cos_mul (2 * Real.pi) y).const_mul (2 * Real.pi)).const_mul
        (3 * Real.exp (-4 * Real.pi ^ 2 * t)) using 1; ring
    rw [hdt.deriv, iteratedDeriv_two_eq hdx1 hdx2 x]; ring
  · rw [shehuTransform_congr (w := fun t ↦
        (3 * Real.sin (2 * Real.pi * x)) * Real.exp ((-4 * Real.pi ^ 2) * t))
        (fun t _ ↦ by simp [example5Sol_def]; ring),
      shehuTransform_const_mul, shehuTransform_exp hu (α := -4 * Real.pi ^ 2) (by linarith),
      show s - -4 * Real.pi ^ 2 * u = s + 4 * Real.pi ^ 2 * u by ring]
    have hden : 0 < s + 4 * Real.pi ^ 2 * u := by linarith
    field_simp

/-- Uniqueness for the homogeneous heat PDE $v_t = v_{xx}$ on $[0, 1] \times [0, \infty)$. -/
theorem example5_unique {v : ℝ → ℝ → ℝ} {α N : ℝ} (hN : 0 < N)
    (ht_cont : ∀ x ∈ Icc (0 : ℝ) 1, ContinuousOn (v x) (Ici 0))
    (ht_diff : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t > 0, DifferentiableAt ℝ (v x) t)
    (hx_cont : ∀ t > 0, ContinuousOn (fun x ↦ v x t) (Icc 0 1))
    (hx_meas : ∀ k ≤ 2, ∀ y ∈ Ioo (0 : ℝ) 1, AEStronglyMeasurable
      (fun t : ℝ ↦ iteratedDeriv k (fun x ↦ v x t) y) (volume.restrict (Ioi (0 : ℝ))))
    (hx_diff : ∀ k < 2, ∀ t > 0, ∀ y ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (iteratedDeriv k (fun x ↦ v x t)) y)
    (hbound0 : ∀ t > 0, ∀ y ∈ Icc (0 : ℝ) 1, |v y t| ≤ N * Real.exp (α * t))
    (hbound : ∀ k < 2, ∀ t > 0, ∀ y ∈ Ioo (0 : ℝ) 1,
      |iteratedDeriv (k + 1) (fun x ↦ v x t) y| ≤ N * Real.exp (α * t))
    (hpde : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t > 0, deriv (v x) t = iteratedDeriv 2 (fun ξ ↦ v ξ t) x)
    (hbc0 : ∀ t > 0, v 0 t = 0) (hbc1 : ∀ t > 0, v 1 t = 0)
    (hic : ∀ x ∈ Ioo (0 : ℝ) 1, v x 0 = 3 * Real.sin (2 * Real.pi * x)) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, v x t = example5Sol x t := by
  set s₀ : ℝ := max α 0 + 1
  have hsα : ∀ s ≥ s₀, α * 1 < s := fun s hs ↦ by linarith [le_max_left α 0]
  have hspos : ∀ s ≥ s₀, (0 : ℝ) < s := fun s hs ↦ by linarith [le_max_right α 0]
  intro x hx
  have hv_int : ShehuIntegrable (v x) s₀ 1 :=
    (shehuIntegrable_of_isPiecewiseContinuousOnIci_isExpOrderOn
      (isPiecewiseContinuousOnIci_of_continuousOn (ht_cont x hx)) le_rfl
      (isExpOrderOn_iff.mpr ⟨N, hN, fun t ht ↦ hbound0 t ht x hx⟩)
      zero_lt_one (hsα s₀ le_rfl)).1
  have hsol_int : ShehuIntegrable (example5Sol x) s₀ 1 :=
    shehuIntegrable_congr (fun t _ ↦ show (3 * Real.sin (2 * Real.pi * x)) *
        Real.exp ((-4 * Real.pi ^ 2) * t) = example5Sol x t by simp [example5Sol_def]; ring) <|
      shehuIntegrable_const_mul (3 * Real.sin (2 * Real.pi * x))
        (shehuIntegrable_exp zero_lt_one (α := -4 * Real.pi ^ 2)
          (by nlinarith [hspos s₀ le_rfl, Real.pi_pos]))
  refine eq_of_shehuTransform_eq_of_continuousOn_Ici (ht_cont x hx)
    (by rw [show example5Sol x = fun t ↦ 3 * Real.exp (-4 * Real.pi ^ 2 * t) *
        Real.sin (2 * Real.pi * x) from funext (example5Sol_def x)]; fun_prop)
    zero_lt_one hv_int hsol_int fun s hs ↦ ?_
  have hcont_exp : Continuous (fun t : ℝ ↦ Real.exp (-s * t / 1)) := by fun_prop
  rw [example5_shehuTransform_eq (bound := fun t ↦ N * Real.exp (-(s - α) * t))
      (hspos s hs) zero_lt_one (fun y hy ↦ ht_cont y (Ioo_subset_Icc_self hy) 0 self_mem_Ici)
      ht_diff
      (fun y hy ↦ tendsto_exp_neg_mul_of_isExpOrderOn
        (isExpOrderOn_iff.mpr ⟨N, hN, fun t ht ↦ hbound0 t ht y (Ioo_subset_Icc_self hy)⟩)
        zero_lt_one (hsα s hs))
      hx_cont
      (fun y hy ↦ hcont_exp.aestronglyMeasurable.mul
        ((ht_cont y hy).mono Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi))
      (fun k hk y hy ↦ hcont_exp.aestronglyMeasurable.mul (hx_meas k hk y hy))
      ((integrableOn_exp_mul_Ioi (by linarith [hsα s hs]) 0).const_mul N)
      (fun t ht y hy ↦ exp_mul_bound_le (hbound0 t ht y hy))
      (fun k hk t ht y hy ↦ exp_mul_bound_le (hbound k hk t ht y hy))
      hx_diff hpde hbc0 hbc1 hic x hx,
    example5_sol_satisfies.2.2.2.2 x s 1 zero_lt_one (by nlinarith [hspos s hs, Real.pi_pos])]

/-! ### Example 6: Nonhomogeneous wave PDE $v_{tt} = v_{xx} + \sin(\pi x)$ -/

/-- Closed-form solution $v(x, t) = \frac{1}{\pi^2}(1 - \cos(\pi t))\sin(\pi x)$ to the
nonhomogeneous wave initial-boundary value problem. -/
noncomputable def example6Sol (x t : ℝ) : ℝ :=
  (1 / Real.pi ^ 2) * (1 - Real.cos (Real.pi * t)) * Real.sin (Real.pi * x)

/-- Definitional unfolding lemma for `example6Sol`. -/
theorem example6Sol_def (x t : ℝ) :
    example6Sol x t =
      (1 / Real.pi ^ 2) * (1 - Real.cos (Real.pi * t)) * Real.sin (Real.pi * x) := by
  rfl

/-- Verification of the particular solution
$V_p(x, s, u) = \frac{1}{\pi^2}(\frac{u}{s} - \frac{us}{s^2 + u^2\pi^2})\sin(\pi x)$ to
$V''(x) - (s/u)^2 V(x) = -(u/s)\sin(\pi x)$, $V(0) = V(1) = 0$. -/
theorem example6_particular_satisfies {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    let Vp : ℝ → ℝ := fun x ↦
      (1 / Real.pi ^ 2) * (u / s - u * s / (s ^ 2 + u ^ 2 * Real.pi ^ 2)) * Real.sin (Real.pi * x)
    (∀ x : ℝ, HasDerivAt Vp (deriv Vp x) x) ∧
    (∀ x : ℝ, HasDerivAt (deriv Vp)
      ((s / u) ^ 2 * Vp x + (-(u / s) * Real.sin (Real.pi * x))) x) ∧
    (∀ x : ℝ, iteratedDeriv 2 Vp x - (s / u) ^ 2 * Vp x = -(u / s) * Real.sin (Real.pi * x)) ∧
    Vp 0 = 0 ∧ Vp 1 = 0 := by
  have hden : 0 < s ^ 2 + u ^ 2 * Real.pi ^ 2 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simpa only [neg_mul] using
    sin_mul_bvp (A := (1 / Real.pi ^ 2) * (u / s - u * s / (s ^ 2 + u ^ 2 * Real.pi ^ 2)))
      (ω := Real.pi) (c := (s / u) ^ 2) (B := -(u / s)) Real.sin_pi (by field_simp; ring)

/-- Forward Shehu-transform deduction for the nonhomogeneous wave PDE
$v_{tt} = v_{xx} + \sin(\pi x)$ on $[0, 1] \times [0, \infty)$. -/
theorem example6_shehuTransform_eq {v : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} {s u : ℝ}
    (hs : 0 < s) (hu : 0 < u)
    (ht_cont : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ k < 2, ContinuousWithinAt (iteratedDeriv k (v x)) (Ici 0) 0)
    (ht_diff : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ k < 2, ∀ t > 0,
      DifferentiableAt ℝ (iteratedDeriv k (v x)) t)
    (ht_int1 : ∀ x ∈ Ioo (0 : ℝ) 1, ShehuIntegrable (deriv (v x)) s u)
    (ht_tend : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ k < 2,
      Tendsto (fun t : ℝ ↦ Real.exp (-s * t / u) * iteratedDeriv k (v x) t) atTop (𝓝 0))
    (hx_cont : ∀ t > 0, ContinuousOn (fun x ↦ v x t) (Icc 0 1))
    (hx_meas0 : ∀ y ∈ Icc (0 : ℝ) 1, AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-s * t / u) * v y t) (volume.restrict (Ioi (0 : ℝ))))
    (hx_meas : ∀ k ≤ 2, ∀ y ∈ Ioo (0 : ℝ) 1, AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-s * t / u) * iteratedDeriv k (fun x ↦ v x t) y)
      (volume.restrict (Ioi (0 : ℝ))))
    (hbound_int : IntegrableOn bound (Ioi (0 : ℝ)))
    (hx_bound0 : ∀ t > 0, ∀ y ∈ Icc (0 : ℝ) 1, |Real.exp (-s * t / u) * v y t| ≤ bound t)
    (hx_bound : ∀ k < 2, ∀ t > 0, ∀ y ∈ Ioo (0 : ℝ) 1,
      |Real.exp (-s * t / u) * iteratedDeriv (k + 1) (fun x ↦ v x t) y| ≤ bound t)
    (hx_diff : ∀ k < 2, ∀ t > 0, ∀ y ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (iteratedDeriv k (fun x ↦ v x t)) y)
    (hpde : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t > 0,
      iteratedDeriv 2 (v x) t = iteratedDeriv 2 (fun ξ ↦ v ξ t) x + Real.sin (Real.pi * x))
    (hbc0 : ∀ t > 0, v 0 t = 0) (hbc1 : ∀ t > 0, v 1 t = 0)
    (hic0 : ∀ x ∈ Ioo (0 : ℝ) 1, v x 0 = 0)
    (hic1 : ∀ x ∈ Ioo (0 : ℝ) 1, deriv (v x) 0 = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      shehuTransform (v x) s u =
        (1 / Real.pi ^ 2) * (u / s - u * s / (s ^ 2 + u ^ 2 * Real.pi ^ 2)) *
          Real.sin (Real.pi * x) := by
  obtain ⟨hcontV, hint0, hleib⟩ :=
    spatial_shehuTransform_leibniz hx_cont hx_meas0 hx_meas hbound_int hx_bound0 hx_bound hx_diff
  obtain ⟨hVp1, hVp2, _, hVp0, hVp1_end⟩ := example6_particular_satisfies hs hu
  refine eq_of_iteratedDeriv_two_sub_mul_sq_eq (f := fun x ↦ -(u / s) * Real.sin (Real.pi * x))
    (div_pos hs hu) hcontV (by fun_prop) (fun x hx ↦ (hleib x hx).1) (fun x _ ↦ hVp1 x)
    (fun x hx ↦ ?_) (fun x _ ↦ hVp2 x)
    (by rw [shehuTransform_congr hbc0, shehuTransform_zero])
    (by rw [shehuTransform_congr hbc1, shehuTransform_zero]) hVp0 hVp1_end
  have hint_sin : ShehuIntegrable (fun _ : ℝ ↦ Real.sin (Real.pi * x)) s u := by
    simpa only [mul_one] using shehuIntegrable_const_mul (Real.sin (Real.pi * x))
      (shehuIntegrable_one hs hu)
  have hint_t : ∀ k ≤ 2, ShehuIntegrable (iteratedDeriv k (v x)) s u := fun k hk ↦ by
    match k with
    | 0 => simpa only [iteratedDeriv_zero] using hint0 x (Ioo_subset_Icc_self hx)
    | 1 => simpa only [iteratedDeriv_one] using ht_int1 x hx
    | 2 =>
      exact shehuIntegrable_congr (fun t ht ↦ (hpde x hx t ht).symm)
        (by simpa only [one_mul] using shehuIntegrable_linear 1 1 (hleib x hx).2.2 hint_sin)
  have hst_sin : shehuTransform (fun _ : ℝ ↦ Real.sin (Real.pi * x)) s u =
      (u / s) * Real.sin (Real.pi * x) := by
    rw [shehuTransform_congr (w := fun _ ↦ Real.sin (Real.pi * x) * 1) (fun _ _ ↦ by ring),
      shehuTransform_const_mul, shehuTransform_one hs hu]; ring
  have hst : shehuTransform (fun t ↦ iteratedDeriv 2 (fun ξ ↦ v ξ t) x) s u =
      (s / u) ^ 2 * shehuTransform (v x) s u + (-(u / s) * Real.sin (Real.pi * x)) := by
    have h1 := shehuTransform_deriv_two (ht_cont x hx) (ht_diff x hx) hint_t (ht_tend x hx)
    rw [hic0 x hx, hic1 x hx, shehuTransform_congr (fun t ht ↦ hpde x hx t ht),
      shehuTransform_add (hleib x hx).2.2 hint_sin, hst_sin] at h1
    rw [div_pow]; linarith
  rw [← hst]; exact (hleib x hx).2.1

/-- Direct verification that `example6Sol` satisfies the nonhomogeneous wave PDE, boundary and
initial conditions, and its Shehu transform formula. -/
theorem example6_sol_satisfies :
    (∀ x t : ℝ, iteratedDeriv 2 (example6Sol x) t =
      iteratedDeriv 2 (fun ξ ↦ example6Sol ξ t) x + Real.sin (Real.pi * x)) ∧
    (∀ t : ℝ, example6Sol 0 t = 0) ∧
    (∀ t : ℝ, example6Sol 1 t = 0) ∧
    (∀ x : ℝ, example6Sol x 0 = 0) ∧
    (∀ x : ℝ, deriv (example6Sol x) 0 = 0) ∧
    (∀ x s u : ℝ, 0 < s → 0 < u →
      shehuTransform (example6Sol x) s u =
        (1 / Real.pi ^ 2) * (u / s - u * s / (s ^ 2 + u ^ 2 * Real.pi ^ 2)) *
          Real.sin (Real.pi * x)) := by
  have hdt1 (x t : ℝ) : HasDerivAt (example6Sol x)
      ((1 / Real.pi) * Real.sin (Real.pi * t) * Real.sin (Real.pi * x)) t := by
    have h1 := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_cos_mul Real.pi t)).const_mul
      (1 / Real.pi ^ 2)).mul_const (Real.sin (Real.pi * x))
    convert h1 using 1
    · ext τ; simp [example6Sol_def]
    · field_simp [Real.pi_ne_zero]; ring
  have hdt2 (x t : ℝ) : HasDerivAt
      (fun τ ↦ (1 / Real.pi) * Real.sin (Real.pi * τ) * Real.sin (Real.pi * x))
      (Real.cos (Real.pi * t) * Real.sin (Real.pi * x)) t := by
    convert ((hasDerivAt_sin_mul Real.pi t).const_mul (1 / Real.pi)).mul_const
      (Real.sin (Real.pi * x)) using 1
    field_simp [Real.pi_ne_zero]
  refine ⟨fun x t ↦ ?_, fun t ↦ by simp [example6Sol_def], fun t ↦ by simp [example6Sol_def],
      fun x ↦ by simp [example6Sol_def], fun x ↦ by simp [(hdt1 x 0).deriv],
      fun x s u hs hu ↦ ?_⟩
  · have hdx1 (y : ℝ) : HasDerivAt (fun ξ ↦ example6Sol ξ t)
        ((1 / Real.pi ^ 2) * (1 - Real.cos (Real.pi * t)) *
          (Real.pi * Real.cos (Real.pi * y))) y :=
      (hasDerivAt_sin_mul Real.pi y).const_mul ((1 / Real.pi ^ 2) * (1 - Real.cos (Real.pi * t)))
    have hdx2 (y : ℝ) : HasDerivAt
        (fun ξ ↦ (1 / Real.pi ^ 2) * (1 - Real.cos (Real.pi * t)) *
          (Real.pi * Real.cos (Real.pi * ξ)))
        (-(1 - Real.cos (Real.pi * t)) * Real.sin (Real.pi * y)) y := by
      convert ((hasDerivAt_cos_mul Real.pi y).const_mul Real.pi).const_mul
        ((1 / Real.pi ^ 2) * (1 - Real.cos (Real.pi * t))) using 1
      field_simp [Real.pi_ne_zero]
    rw [iteratedDeriv_two_eq (hdt1 x) (hdt2 x) t, iteratedDeriv_two_eq hdx1 hdx2 x]; ring
  · rw [shehuTransform_congr (w := fun t ↦
        ((1 / Real.pi ^ 2) * Real.sin (Real.pi * x)) * (1 - Real.cos (Real.pi * t)))
        (fun t _ ↦ by simp [example6Sol_def]; ring),
      shehuTransform_const_mul,
      shehuTransform_sub (shehuIntegrable_one hs hu) (shehuIntegrable_cos hs hu Real.pi),
      shehuTransform_one hs hu, shehuTransform_cos hs hu Real.pi,
      mul_comm (Real.pi ^ 2) (u ^ 2)]
    ring

/-- Uniqueness for the nonhomogeneous wave PDE $v_{tt} = v_{xx} + \sin(\pi x)$ on
$[0, 1] \times [0, \infty)$. -/
theorem example6_unique {v : ℝ → ℝ → ℝ} {α N : ℝ} (hN : 0 < N)
    (ht_cont : ∀ x ∈ Icc (0 : ℝ) 1, ContinuousOn (v x) (Ici 0))
    (ht_cont1 : ∀ x ∈ Ioo (0 : ℝ) 1, ContinuousOn (deriv (v x)) (Ici 0))
    (ht_diff : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ k < 2, ∀ t > 0,
      DifferentiableAt ℝ (iteratedDeriv k (v x)) t)
    (hx_cont : ∀ t > 0, ContinuousOn (fun x ↦ v x t) (Icc 0 1))
    (hx_meas : ∀ k ≤ 2, ∀ y ∈ Ioo (0 : ℝ) 1, AEStronglyMeasurable
      (fun t : ℝ ↦ iteratedDeriv k (fun x ↦ v x t) y) (volume.restrict (Ioi (0 : ℝ))))
    (hx_diff : ∀ k < 2, ∀ t > 0, ∀ y ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (iteratedDeriv k (fun x ↦ v x t)) y)
    (hbound0 : ∀ t > 0, ∀ y ∈ Icc (0 : ℝ) 1, |v y t| ≤ N * Real.exp (α * t))
    (hbound_dt : ∀ x ∈ Ioo (0 : ℝ) 1, IsExpOrderOn (deriv (v x)) α 0)
    (hbound : ∀ k < 2, ∀ t > 0, ∀ y ∈ Ioo (0 : ℝ) 1,
      |iteratedDeriv (k + 1) (fun x ↦ v x t) y| ≤ N * Real.exp (α * t))
    (hpde : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t > 0,
      iteratedDeriv 2 (v x) t = iteratedDeriv 2 (fun ξ ↦ v ξ t) x + Real.sin (Real.pi * x))
    (hbc0 : ∀ t > 0, v 0 t = 0) (hbc1 : ∀ t > 0, v 1 t = 0)
    (hic0 : ∀ x ∈ Ioo (0 : ℝ) 1, v x 0 = 0)
    (hic1 : ∀ x ∈ Ioo (0 : ℝ) 1, deriv (v x) 0 = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, v x t = example6Sol x t := by
  set s₀ : ℝ := max α 0 + 1
  have hsα : ∀ s ≥ s₀, α * 1 < s := fun s hs ↦ by linarith [le_max_left α 0]
  have hspos : ∀ s ≥ s₀, (0 : ℝ) < s := fun s hs ↦ by linarith [le_max_right α 0]
  intro x hx
  have hv_int : ShehuIntegrable (v x) s₀ 1 :=
    (shehuIntegrable_of_isPiecewiseContinuousOnIci_isExpOrderOn
      (isPiecewiseContinuousOnIci_of_continuousOn (ht_cont x hx)) le_rfl
      (isExpOrderOn_iff.mpr ⟨N, hN, fun t ht ↦ hbound0 t ht x hx⟩)
      zero_lt_one (hsα s₀ le_rfl)).1
  have hsol_int : ShehuIntegrable (example6Sol x) s₀ 1 :=
    shehuIntegrable_congr (fun t _ ↦ show ((1 / Real.pi ^ 2) * Real.sin (Real.pi * x)) *
        ((1 : ℝ) * 1 + (-1 : ℝ) * Real.cos (Real.pi * t)) = example6Sol x t by
          simp [example6Sol_def]; ring) <|
      shehuIntegrable_const_mul ((1 / Real.pi ^ 2) * Real.sin (Real.pi * x)) <|
        shehuIntegrable_linear 1 (-1) (shehuIntegrable_one (hspos s₀ le_rfl) zero_lt_one)
          (shehuIntegrable_cos (hspos s₀ le_rfl) zero_lt_one Real.pi)
  refine eq_of_shehuTransform_eq_of_continuousOn_Ici (ht_cont x hx)
    (by rw [show example6Sol x = fun t ↦ (1 / Real.pi ^ 2) * (1 - Real.cos (Real.pi * t)) *
        Real.sin (Real.pi * x) from funext (example6Sol_def x)]; fun_prop)
    zero_lt_one hv_int hsol_int fun s hs ↦ ?_
  have hcont_exp : Continuous (fun t : ℝ ↦ Real.exp (-s * t / 1)) := by fun_prop
  rw [example6_shehuTransform_eq (bound := fun t ↦ N * Real.exp (-(s - α) * t))
      (hspos s hs) zero_lt_one
      (fun y hy k hk ↦ by
        match k with
        | 0 =>
          simpa only [iteratedDeriv_zero] using ht_cont y (Ioo_subset_Icc_self hy) 0 self_mem_Ici
        | 1 => simpa only [iteratedDeriv_one] using ht_cont1 y hy 0 self_mem_Ici)
      ht_diff
      (fun y hy ↦ (shehuIntegrable_of_isPiecewiseContinuousOnIci_isExpOrderOn
        (isPiecewiseContinuousOnIci_of_continuousOn (ht_cont1 y hy)) le_rfl
        (hbound_dt y hy) zero_lt_one (hsα s hs)).1)
      (fun y hy k hk ↦ by
        match k with
        | 0 =>
          simpa only [iteratedDeriv_zero] using tendsto_exp_neg_mul_of_isExpOrderOn
            (isExpOrderOn_iff.mpr ⟨N, hN, fun t ht ↦ hbound0 t ht y (Ioo_subset_Icc_self hy)⟩)
            zero_lt_one (hsα s hs)
        | 1 =>
          simpa only [iteratedDeriv_one] using tendsto_exp_neg_mul_of_isExpOrderOn
            (hbound_dt y hy) zero_lt_one (hsα s hs))
      hx_cont
      (fun y hy ↦ hcont_exp.aestronglyMeasurable.mul
        ((ht_cont y hy).mono Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi))
      (fun k hk y hy ↦ hcont_exp.aestronglyMeasurable.mul (hx_meas k hk y hy))
      ((integrableOn_exp_mul_Ioi (by linarith [hsα s hs]) 0).const_mul N)
      (fun t ht y hy ↦ exp_mul_bound_le (hbound0 t ht y hy))
      (fun k hk t ht y hy ↦ exp_mul_bound_le (hbound k hk t ht y hy))
      hx_diff hpde hbc0 hbc1 hic0 hic1 x hx,
    example6_sol_satisfies.2.2.2.2.2 x s 1 (hspos s hs) zero_lt_one]

end Papers.arxiv_1904_11370

end
