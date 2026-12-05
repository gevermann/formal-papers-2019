module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanan A. Wahash, Mohammed S. Abdo, Satish
   K. Panchal, Sandeep P. Bhairat, "Existence of solution for Hilfer fractional differential
   problem with nonlocal boundary condition", arXiv:1909.13679 (v1),
   https://arxiv.org/abs/1909.13679v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HilferFractional.HilferDerivative

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Compiling Counterexamples for Discrepancies in `arXiv:1909.13679v1`

This module formalizes concrete, machine-checked counterexamples on canonical fractional-calculus
carriers (`MeasureTheory.riemannLiouvilleIntegral`, `MeasureTheory.riemannLiouvilleDeriv`,
`MeasureTheory.MemWeightedContinuousOn`, `MeasureTheory.hilferParam`, and `Real.Gamma`) to four
mathematical discrepancies in Hanan A. Wahash, Mohammed S. Abdo, Satish K. Panchal, and Sandeep P.
Bhairat, *Existence of solution for Hilfer fractional differential problem with nonlocal boundary
condition*, `arXiv:1909.13679v1` (2019), verified strictly under standard Lean axioms:

1. **Lemma 2.6 (, line 290) — left-inverse identity with unequal orders**:
   `counterexample_lemma_2_6_unequal_orders` exhibits $a = 0$, $b = 1$, $\mu = 1/2 > 0$,
   $\nu = 1 > 0$, $g(t) = 1 \in C_0([0, 1]; \mathbb{R})$, and $t = 1/2 \in (0, 1)$ for which
   $(D_{0^+}^{1/2} I_{0^+}^1 g)(1/2) = \frac{2}{\Gamma(1/2)} (1/2)^{1/2} = \sqrt{2/\pi} \neq 1 =
   g(1/2)$, demonstrating that $(D_{a^+}^\mu I_{a^+}^\nu g)(t) = g(t)$ requires $\mu = \nu$.
2. **Lemma 2.10 (, line 338) — boundary limit at the endpoint $\mu = \gamma$**:
   `counterexample_lemma_2_10_endpoint` exhibits $a = 0$, $b = 1$, $\gamma = 1/2 \in [0, 1)$,
   $\mu = 1/2 \in (0, \gamma]$, and $g(t) = t^{-1/2} \in C_{1/2}([0, 1]; \mathbb{R})$ for which
   $(I_{0^+}^{1/2} g)(t) = \Gamma(1/2)$ identically for every $t > 0$, so
   $\lim_{t \to 0^+} (I_{0^+}^{1/2} g)(t) = \Gamma(1/2) \neq 0$.
3. **Hypothesis (H3) and Theorem 3.3 (, lines 612–630, 706–720, 869–899)**:
   - `counterexample_holder_exponent_shift` shows that changing variables $s = a + u(t - a)$ inside
     the $L^q$ Beta integral on $[0, 1/4]$ with $\mu = 1/2$, $\gamma = 3/4$, $p = 4$, $q = 4/3$
     produces the scaling exponent $\gamma + \mu - 1 - 1/p = 0$ rather than $\gamma + \mu - 1 =
     1/4$, strictly exceeding the claimed bound $(1/4)^{1/4}$.
   - `counterexample_gamma_sub_order` shows that for $\mu = 1/3$ and $\nu = 1/4$ (so
     $\gamma = 1/2$), the factor $\Gamma(-\gamma + \mu) = \Gamma(-1/6) = -6\Gamma(5/6) < 0$ in
     $L^*$ is negative (and singular at $\nu = 0$, where $-\gamma + \mu = 0$), whereas
     $\Gamma(1 - \gamma + \mu) = \Gamma(5/6) > 0$.
4. **Section 4 Example (, lines 939–943) — non-conjugate exponents**:
   `counterexample_example_exponents` verifies that the example parameters $\mu = 1/3$, $p = 1/2$,
   $q = 1/2$ violate both the integrability bound $p > 1/\mu = 3$ and the Hölder conjugate
   relation $1/p + 1/q = 1$.
-/

public section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_1909_13679

/-! ### Counterexample 1: Lemma 2.6 Left-Inverse Identity with Unequal Orders -/

private lemma riemannLiouvilleIntegral_one_const_one {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleIntegral 1 0 (fun _ : ℝ ↦ (1 : ℝ)) x = x := by
  rw [riemannLiouvilleIntegral_const zero_lt_one hx.le (1 : ℝ), sub_zero, Real.rpow_one,
    smul_eq_mul, mul_one, show (1 : ℝ) + 1 = 2 by norm_num,
    show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
    Real.Gamma_one, mul_one, div_one]

private lemma gamma_five_halves :
    Real.Gamma ((5 : ℝ) / 2) = (3 / 4) * Real.Gamma (1 / 2) := by
  have h52 : (5 : ℝ) / 2 = 3 / 2 + 1 := by norm_num
  have h32 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
  rw [h52, Real.Gamma_add_one (by norm_num), h32, Real.Gamma_add_one (by norm_num)]
  ring

private lemma riemannLiouvilleIntegral_half_id {x : ℝ} (hx : 0 < x) :
    riemannLiouvilleIntegral (1 / 2) 0 (fun s : ℝ ↦ s) x =
      (4 / 3) / Real.Gamma (1 / 2) * x ^ ((3 : ℝ) / 2) := by
  have hfn : (fun s : ℝ ↦ s) = fun s : ℝ ↦ (s - 0) ^ (1 : ℝ) := by
    ext s; rw [sub_zero, Real.rpow_one]
  rw [hfn, riemannLiouvilleIntegral_sub_rpow (by norm_num) (by norm_num) hx, sub_zero,
    Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one,
    show (1 : ℝ) / 2 + 1 + 1 = 5 / 2 by norm_num,
    show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num, gamma_five_halves]
  have hG : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp [hG]

private lemma riemannLiouvilleDeriv_half_integral_one_const_one :
    riemannLiouvilleDeriv (1 / 2) 0
      (riemannLiouvilleIntegral 1 0 (fun _ : ℝ ↦ (1 : ℝ))) (1 / 2) =
      2 / Real.Gamma (1 / 2) * ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) := by
  rw [riemannLiouvilleDeriv_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hev : riemannLiouvilleIntegral (1 / 2) 0
      (riemannLiouvilleIntegral 1 0 (fun _ : ℝ ↦ (1 : ℝ))) =ᶠ[𝓝 ((1 : ℝ) / 2)]
      fun x : ℝ ↦ (4 / 3) / Real.Gamma (1 / 2) * x ^ ((3 : ℝ) / 2) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    calc riemannLiouvilleIntegral (1 / 2) 0
          (riemannLiouvilleIntegral 1 0 (fun _ : ℝ ↦ (1 : ℝ))) x
        = riemannLiouvilleIntegral (1 / 2) 0 (fun s : ℝ ↦ s) x :=
          riemannLiouvilleIntegral_congr fun s hs ↦ riemannLiouvilleIntegral_one_const_one hs.1
      _ = (4 / 3) / Real.Gamma (1 / 2) * x ^ ((3 : ℝ) / 2) :=
          riemannLiouvilleIntegral_half_id hx
  have hd : HasDerivAt (fun x : ℝ ↦ (4 / 3) / Real.Gamma (1 / 2) * x ^ ((3 : ℝ) / 2))
      ((4 / 3) / Real.Gamma (1 / 2) * (1 * ((3 : ℝ) / 2) * ((1 : ℝ) / 2) ^ ((3 : ℝ) / 2 - 1)))
      (1 / 2) :=
    (((hasDerivAt_id' ((1 : ℝ) / 2)).rpow_const
      (p := (3 : ℝ) / 2) (Or.inl (by norm_num))).const_mul ((4 / 3) / Real.Gamma (1 / 2)))
  rw [hev.deriv_eq, hd.deriv, show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num]
  ring

private lemma two_div_gamma_half_mul_rpow_ne_one :
    2 / Real.Gamma (1 / 2) * ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) ≠ 1 := by
  intro h
  rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow] at h
  have hsq : (2 / √Real.pi * √((1 : ℝ) / 2)) ^ 2 = (1 : ℝ) ^ 2 := congrArg (fun u ↦ u ^ 2) h
  rw [mul_pow, div_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by norm_num), one_pow] at hsq
  have hpi : Real.pi = 2 := by
    have hne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hne] at hsq
    linarith
  linarith [Real.pi_gt_three]

/-- **Counterexample to Lemma 2.6 (, line 290)**: for $a = 0$, $b = 1$,
$\mu = 1/2 > 0$, $\nu = 1 > 0$, the constant function $g(t) = 1 \in C_0([0, 1]; \mathbb{R})$, and
$t = 1/2 \in (0, 1)$, we have $(D_{0^+}^{1/2} I_{0^+}^1 g)(1/2) = \sqrt{2/\pi} \neq 1 = g(1/2)$. -/
theorem counterexample_lemma_2_6_unequal_orders :
    let a : ℝ := 0
    let b : ℝ := 1
    let μ : ℝ := 1 / 2
    let ν : ℝ := 1
    let g : ℝ → ℝ := fun _ ↦ 1
    let t : ℝ := 1 / 2
    0 < μ ∧ 0 < ν ∧ t ∈ Ioo a b ∧ MemWeightedContinuousOn 0 a b g ∧
      riemannLiouvilleDeriv μ a (riemannLiouvilleIntegral ν a g) t ≠ g t := by
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    MemWeightedContinuousOn.const le_rfl (1 : ℝ), ?_⟩
  dsimp only
  rw [riemannLiouvilleDeriv_half_integral_one_const_one]
  exact two_div_gamma_half_mul_rpow_ne_one

/-! ### Counterexample 2: Lemma 2.10 Boundary Limit at the Endpoint $\mu = \gamma$ -/

/-- **Counterexample to Lemma 2.10 (, line 338)**: for $a = 0$, $b = 1$,
$\gamma = 1/2 \in [0, 1)$, $\mu = 1/2 \in (0, \gamma]$, and $g(t) = t^{-1/2} \in
C_{1/2}([0, 1]; \mathbb{R})$, we have $(I_{0^+}^{1/2} g)(t) = \Gamma(1/2)$ for every $t > 0$,
so $\lim_{t \to 0^+} (I_{0^+}^{1/2} g)(t) = \Gamma(1/2) \neq 0$. -/
theorem counterexample_lemma_2_10_endpoint :
    let a : ℝ := 0
    let b : ℝ := 1
    let γ : ℝ := 1 / 2
    let μ : ℝ := 1 / 2
    let g : ℝ → ℝ := fun t ↦ t ^ (-(1 / 2 : ℝ))
    0 ≤ γ ∧ γ < 1 ∧ 0 < μ ∧ μ ≤ γ ∧ MemWeightedContinuousOn γ a b g ∧
      (∀ t : ℝ, 0 < t → riemannLiouvilleIntegral μ a g t = Real.Gamma (1 / 2)) ∧
      Tendsto (riemannLiouvilleIntegral μ a g) (𝓝[>] a) (𝓝 (Real.Gamma (1 / 2))) ∧
      Real.Gamma (1 / 2) ≠ 0 ∧
      ¬ Tendsto (riemannLiouvilleIntegral μ a g) (𝓝[>] a) (𝓝 0) := by
  have hmem : MemWeightedContinuousOn (1 / 2) 0 1 (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) := by
    have h0 := memWeightedContinuousOn_sub_rpow_smul (μ := (1 : ℝ) / 2)
      (δ := (1 : ℝ) / 2) (a := 0) (b := 1) (by norm_num) (1 : ℝ)
    exact h0.congr fun t _ ↦ by
      dsimp only
      rw [sub_zero, smul_eq_mul, mul_one, show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num]
  have hval : ∀ t : ℝ, 0 < t →
      riemannLiouvilleIntegral (1 / 2) 0 (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) t =
        Real.Gamma (1 / 2) := by
    intro t ht
    have hfn : (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) = fun s : ℝ ↦ (s - 0) ^ (-(1 / 2 : ℝ)) := by
      ext s; rw [sub_zero]
    rw [hfn, riemannLiouvilleIntegral_sub_rpow (by norm_num) (by norm_num) ht, sub_zero,
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      show (1 : ℝ) / 2 + -(1 / 2 : ℝ) + 1 = 1 by norm_num,
      show (1 : ℝ) / 2 + -(1 / 2 : ℝ) = 0 by norm_num,
      Real.Gamma_one, div_one, Real.rpow_zero, mul_one]
  have hlim : Tendsto (riemannLiouvilleIntegral (1 / 2) 0 (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))))
      (𝓝[>] 0) (𝓝 (Real.Gamma (1 / 2))) :=
    tendsto_const_nhds.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ (hval t ht).symm)
  have hne : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hmem, hval, hlim, hne, fun h0 ↦ ?_⟩
  exact hne (tendsto_nhds_unique hlim h0)

/-! ### Counterexamples 3a and 3b: Hypothesis (H3) and Theorem 3.3 Bounds -/

private lemma beta_integral_quarter_eval :
    (∫ s in (0 : ℝ)..(1 / 4 : ℝ),
        ((1 / 4 : ℝ) - s) ^ (((1 / 2 : ℝ) - 1) * (4 / 3)) *
          (s - 0) ^ (((3 / 4 : ℝ) - 1) * (4 / 3))) =
      (Real.Gamma ((4 / 3 : ℝ) * (1 / 2 - 1) + 1) * Real.Gamma ((4 / 3 : ℝ) * (3 / 4 - 1) + 1) /
        Real.Gamma ((4 / 3 : ℝ) * (1 / 2 + 3 / 4 - 2) + 2)) *
        ((1 / 4 : ℝ) - 0) ^ ((4 / 3 : ℝ) * (1 / 2 + 3 / 4 - 2) + 1) := by
  set α' : ℝ := (4 / 3 : ℝ) * (1 / 2 - 1) + 1
  set β' : ℝ := (4 / 3 : ℝ) * (3 / 4 - 1)
  have hα' : 0 < α' := by dsimp [α']; norm_num
  have hβ' : -1 < β' := by dsimp [β']; norm_num
  have hGα' : Real.Gamma α' ≠ 0 := (Real.Gamma_pos_of_pos hα').ne'
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  have hp : (∫ u in Ioo (0 : ℝ) (1 / 4 : ℝ),
      ((1 / 4 : ℝ) - u) ^ (((1 / 2 : ℝ) - 1) * (4 / 3)) *
        (u - 0) ^ (((3 / 4 : ℝ) - 1) * (4 / 3))) =
      Real.Gamma α' * riemannLiouvilleIntegral α' 0 (fun s : ℝ ↦ (s - 0) ^ β') (1 / 4 : ℝ) := by
    rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hGα',
      show α' - 1 = ((1 / 2 : ℝ) - 1) * (4 / 3) by dsimp [α']; norm_num,
      show β' = ((3 / 4 : ℝ) - 1) * (4 / 3) by dsimp [β']; norm_num]
  rw [hp, riemannLiouvilleIntegral_sub_rpow hα' hβ' (by norm_num : (0 : ℝ) < 1 / 4),
    show α' + β' + 1 = (4 / 3 : ℝ) * (1 / 2 + 3 / 4 - 2) + 2 by dsimp [α', β']; norm_num,
    show α' + β' = (4 / 3 : ℝ) * (1 / 2 + 3 / 4 - 2) + 1 by dsimp [α', β']; norm_num,
    ← mul_assoc, ← mul_div_assoc]

/-- **Counterexample 3a — missing $-1/p$ scaling exponent in eq. (3.13) (line 719)**: for
$a = 0$, $t = 1/4$, $\mu = 1/2$, $\gamma = 3/4$, $p = 4$, and $q = 4/3$, the $L^q$ Beta integral
evaluates to $\Lambda_{q,\mu,\gamma}^{1/q} (1/4)^{\gamma + \mu - 1 - 1/p} =
\Lambda_{q,\mu,\gamma}^{1/q} (1/4)^0$, which strictly exceeds the paper's bound
$\Lambda_{q,\mu,\gamma}^{1/q} (1/4)^{\gamma + \mu - 1} = \Lambda_{q,\mu,\gamma}^{1/q}
(1/4)^{1/4}$. -/
theorem counterexample_holder_exponent_shift :
    let a : ℝ := 0
    let t : ℝ := 1 / 4
    let μ : ℝ := 1 / 2
    let γ : ℝ := 3 / 4
    let p : ℝ := 4
    let q : ℝ := 4 / 3
    let Λ : ℝ :=
      Real.Gamma (q * (μ - 1) + 1) * Real.Gamma (q * (γ - 1) + 1) /
        Real.Gamma (q * (μ + γ - 2) + 2)
    1 / p + 1 / q = 1 ∧ 1 / μ < p ∧ 1 / γ < p ∧
      (∫ s in a..t, (t - s) ^ ((μ - 1) * q) * (s - a) ^ ((γ - 1) * q)) ^ (1 / q) =
        Λ ^ (1 / q) * (t - a) ^ (γ + μ - 1 - 1 / p) ∧
      Λ ^ (1 / q) * (t - a) ^ (γ + μ - 1) <
        (∫ s in a..t, (t - s) ^ ((μ - 1) * q) * (s - a) ^ ((γ - 1) * q)) ^ (1 / q) := by
  dsimp only
  set Λ : ℝ :=
    Real.Gamma ((4 / 3 : ℝ) * (1 / 2 - 1) + 1) * Real.Gamma ((4 / 3 : ℝ) * (3 / 4 - 1) + 1) /
      Real.Gamma ((4 / 3 : ℝ) * (1 / 2 + 3 / 4 - 2) + 2)
  have hΛ : 0 < Λ := by
    dsimp only [Λ]
    refine div_pos (mul_pos (Real.Gamma_pos_of_pos (by norm_num))
      (Real.Gamma_pos_of_pos (by norm_num))) (Real.Gamma_pos_of_pos (by norm_num))
  have heq :
      (∫ s in (0 : ℝ)..(1 / 4 : ℝ),
        ((1 / 4 : ℝ) - s) ^ (((1 / 2 : ℝ) - 1) * (4 / 3)) *
          (s - 0) ^ (((3 / 4 : ℝ) - 1) * (4 / 3))) ^ (1 / (4 / 3 : ℝ)) =
        Λ ^ (1 / (4 / 3 : ℝ)) * ((1 / 4 : ℝ) - 0) ^ ((3 / 4 : ℝ) + 1 / 2 - 1 - 1 / 4) := by
    rw [beta_integral_quarter_eval, sub_zero,
      Real.mul_rpow hΛ.le (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    congr 2
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, heq, ?_⟩
  rw [heq, sub_zero]
  refine mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos hΛ _)
  rw [show (3 / 4 : ℝ) + 1 / 2 - 1 = 1 / 4 by norm_num, sub_self]
  exact Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num)

/-- **Counterexample 3b — negative / singular denominator $\Gamma(-\gamma + \mu)$ in $L^*$
(lines 628 and 897)**: for $\mu = 1/3$ and $\nu = 1/4$ ($\gamma = 1/2$), we have
$-\gamma + \mu = -1/6$ and $\Gamma(-\gamma + \mu) = -6\Gamma(5/6) < 0$ (and $-\gamma + \mu = 0$
at $\nu = 0$, the pole of $\Gamma$), whereas $\Gamma(1 - \gamma + \mu) = \Gamma(5/6) > 0$. -/
theorem counterexample_gamma_sub_order :
    let μ : ℝ := 1 / 3
    let ν : ℝ := 1 / 4
    let γ : ℝ := hilferParam μ ν
    γ = 1 / 2 ∧ -γ + μ = -(1 / 6 : ℝ) ∧ Real.Gamma (-γ + μ) < 0 ∧
      0 < Real.Gamma (1 - γ + μ) ∧ -hilferParam μ 0 + μ = 0 := by
  dsimp only
  have hγ : hilferParam (1 / 3) (1 / 4) = 1 / 2 := by rw [hilferParam_def]; norm_num
  have hsub : -hilferParam (1 / 3) (1 / 4) + 1 / 3 = -(1 / 6 : ℝ) := by rw [hγ]; norm_num
  have hrec := Real.Gamma_add_one (s := -(1 / 6 : ℝ)) (by norm_num)
  have hG56 : 0 < Real.Gamma ((5 : ℝ) / 6) := Real.Gamma_pos_of_pos (by norm_num)
  have hGneg : Real.Gamma (-(1 / 6 : ℝ)) < 0 := by
    rw [show -(1 / 6 : ℝ) + 1 = 5 / 6 by norm_num] at hrec
    linarith
  refine ⟨hγ, hsub, hsub ▸ hGneg, ?_, by simp [hilferParam_zero_right]⟩
  rw [hγ]
  exact Real.Gamma_pos_of_pos (by norm_num)

/-! ### Counterexample 4: Section 4 Example Non-Conjugate Exponents -/

/-- **Counterexample to Section 4 Example (, lines 939–943)**: for $\mu = 1/3$, the
example's choice $p = 1/2$ and $q = 1/2$ violates both $p > 1/\mu = 3$ and the Hölder conjugate
relation $1/p + 1/q = 1$. -/
theorem counterexample_example_exponents :
    let μ : ℝ := 1 / 3
    let p : ℝ := 1 / 2
    let q : ℝ := 1 / 2
    ¬ (1 / μ < p) ∧ (1 : ℝ) / p + 1 / q ≠ 1 := by
  norm_num

end Papers.arxiv_1909_13679
