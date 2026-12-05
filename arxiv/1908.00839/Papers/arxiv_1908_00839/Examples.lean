module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaldo Mandel, "Large finite products of
   small fractions", arXiv:1908.00839v2, https://arxiv.org/abs/1908.00839. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_1908_00839.Asymptotics
public import Papers.arxiv_1908_00839.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Motivating Product, Standard Examples, and Section-End Exercise

Concrete instantiations, motivating trigonometric asymptotics, closure witnesses, and joint
non-vacuity checks for Arnaldo Mandel's "Large finite products of small fractions"
(`arXiv:1908.00839v2`, `products.tex`), formalized in Lean with standard axioms.

## Main declarations

* Motivating sine product (`products.tex` lines 191--197, 275--279):
  `sin_isSFunction`, `quotRatio_sin_eq_sinc`, `sinc_analyticOnNhd`, `sinc_deriv_eq`,
  `sinc_deriv2_le_zero`, `sin_quotRatio_pos_Icc_pi_div_two`, `motivatingProd_isEquivalent`,
  `motivatingProd_isEquivalent_sqrt`, and the strict-inequality product `motivatingProdStrict`
  with `motivatingProdStrict_eq_of_not_dvd`, `motivatingProdStrict_mul_boundary_eq_of_dvd`,
  `motivatingProdStrict_isEquivalent_prodD`, `motivatingProdStrict_isEquivalent`, and
  `motivatingProdStrict_isEquivalent_sqrt`.
* Standard S-functions (`products.tex` lines 470--471): `sin_isSFunction`,
  `arctan_isSFunction`, `tanh_isSFunction`, `arsinh_isSFunction`, `erf_isSFunction`.
* Standard C-functions (`products.tex` lines 472--473): `cos_isCFunction`, `sech_isCFunction`,
  `exp_neg_sq_isCFunction`, `inv_one_add_sq_isCFunction`, `exp_neg_pow_isCFunction`.
* Discrepancy witnesses for `arccot`: `arccot_pi_div_two_not_isCFunction` and
  `arccot_inv_not_isCFunction`.
* Semiring, semimodule, and differential closure examples (`products.tex` lines 474--477):
  `sin_add_tanh_isSFunction`, `cos_mul_sech_isCFunction`, `cos_mul_sin_isSFunction`,
  `deriv_sin_isCFunction`.
* Section-end exercise (`products.tex` lines 485--490): `section_end_exercise`.
* Joint intended-domain non-vacuity checks: `motivating_example_joint_nonvacuity`,
  `lemma5_repaired_joint_nonvacuity`, and `lemma5_repaired_joint_nonvacuity_eps_one`.

## Source correspondence

* Motivating product (`products.tex` lines 191--197, 275--279): `motivatingProd_isEquivalent`,
  `motivatingProdStrict_isEquivalent_sqrt`.
* Example list and closure (`products.tex` lines 470--477): S-function, C-function, and closure
  declarations.
* Section-end exercise (`products.tex` lines 485--490): `section_end_exercise`.

## Formalization notes

* `products.tex` line 472 lists `\cot^{(-1)}` (`\mathrm{arccot}`) among C-functions. Neither
  standard branch satisfies the C-function conditions at `0`: `x ↦ π / 2 - arctan x` has
  derivative `-1 ≠ 0` at `0` (`arccot_pi_div_two_not_isCFunction`), while
  `x ↦ arctan (x⁻¹)` has distinct one-sided limits `± π / 2` at `0` and is not continuous at `0`
  (`arccot_inv_not_isCFunction`).
-/

public section

open Filter Asymptotics
open scoped Topology Real

namespace Papers.arxiv_1908_00839

/-! ### Helper for C-functions with strictly negative second derivative at `0` -/

private lemma isCFunction_of_deriv2_neg {H : ℝ → ℝ} (hHa : AnalyticAt ℝ H 0)
    (hH0 : 0 < H 0) (hH1 : deriv H 0 = 0) (hH2 : deriv (deriv H) 0 < 0) :
    IsCFunction H := by
  rw [isCFunction_iff_deriv]
  refine ⟨hHa, ?_, hH0, hH1, ?_⟩
  · intro hconst
    obtain ⟨c, hc⟩ := hconst.eventuallyEq_const
    have h2 : iteratedDeriv 2 H 0 = iteratedDeriv 2 (fun _ : ℝ ↦ c) 0 := hc.iteratedDeriv_eq 2
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
    simp [iteratedDeriv_const] at h2
    linarith
  · have ht : Tendsto (deriv (deriv H)) (𝓝 0) (𝓝 (deriv (deriv H) 0)) :=
      hHa.deriv.deriv.continuousAt.tendsto
    filter_upwards [nhdsWithin_le_nhds (ht.eventually (gt_mem_nhds hH2))] with x hx
    exact hx.le

/-! ### Motivating example: `sin`, `sinc`, and the motivating product -/

/-- `Real.sin` is an S-function. -/
theorem sin_isSFunction : IsSFunction Real.sin := by
  rw [isSFunction_iff_deriv]
  refine ⟨Real.analyticAt_sin, Real.sin_zero, ?_, ?_, ?_⟩
  · rw [Real.deriv_sin, Real.cos_zero]
    norm_num
  · rw [Real.deriv_sin, Real.deriv_cos']
    simp
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with x hx
    rw [Real.deriv_sin, Real.deriv_cos']
    exact neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).le

/-- The quotient ratio `quotRatio Real.sin` is `Real.sinc`. -/
theorem quotRatio_sin_eq_sinc : quotRatio Real.sin = Real.sinc := by
  rw [quotRatio_def, Real.sinc_eq_dslope]

/-- `Real.sinc` is real analytic on all of `ℝ`. -/
theorem sinc_analyticOnNhd : AnalyticOnNhd ℝ Real.sinc Set.univ := by
  rw [← quotRatio_sin_eq_sinc, quotRatio_def]
  exact Real.analyticOnNhd_sin.dslope 0

/-- `Real.sinc` is `C^2` on `[0, π / 2]`. -/
lemma sinc_contDiffOn : ContDiffOn ℝ 2 Real.sinc (Set.Icc 0 (π / 2)) :=
  (sinc_analyticOnNhd.mono (Set.subset_univ _)).contDiffOn_of_completeSpace

/-- On `x ≠ 0`, `deriv Real.sinc x = (x * Real.cos x - Real.sin x) / x ^ 2`. -/
theorem sinc_deriv_eq {x : ℝ} (hx : x ≠ 0) :
    deriv Real.sinc x = (x * Real.cos x - Real.sin x) / x ^ 2 := by
  have heq : Real.sinc =ᶠ[𝓝 x] fun y ↦ Real.sin y / y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact Real.sinc_of_ne_zero hy
  have hd : HasDerivAt (fun y : ℝ ↦ Real.sin y / y)
      ((Real.cos x * x - Real.sin x * 1) / x ^ 2) x :=
    (Real.hasDerivAt_sin x).div (hasDerivAt_id' x) hx
  rw [heq.deriv_eq, hd.deriv]
  ring

/-- On `(0, π / 2)`, the second derivative of `Real.sinc` is nonpositive. -/
theorem sinc_deriv2_le_zero {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    deriv (deriv Real.sinc) x ≤ 0 := by
  have heq : deriv Real.sinc =ᶠ[𝓝 x] fun y ↦ (y * Real.cos y - Real.sin y) / y ^ 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds hx.1] with y hy
    exact sinc_deriv_eq (ne_of_gt hy)
  have hnum : HasDerivAt (fun y : ℝ ↦ y * Real.cos y - Real.sin y) (-x * Real.sin x) x := by
    have hm := (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cos x)
    convert hm.fun_sub (Real.hasDerivAt_sin x) using 1
    ring
  have hden : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hd : HasDerivAt (fun y : ℝ ↦ (y * Real.cos y - Real.sin y) / y ^ 2)
      (((-x * Real.sin x) * x ^ 2 - (x * Real.cos x - Real.sin x) * (2 * x)) / (x ^ 2) ^ 2) x :=
    hnum.div hden (pow_ne_zero 2 hx.1.ne')
  have hd_simp :
      ((-x * Real.sin x) * x ^ 2 - (x * Real.cos x - Real.sin x) * (2 * x)) / (x ^ 2) ^ 2 =
        ((2 - x ^ 2) * Real.sin x - 2 * x * Real.cos x) / x ^ 3 := by
    field_simp [hx.1.ne']
    ring
  let g : ℝ → ℝ := fun t ↦ (2 - t ^ 2) * Real.sin t - 2 * t * Real.cos t
  have hg_cont : ContinuousOn g (Set.Icc 0 (π / 2)) := by
    have hc : Continuous g := by fun_prop
    exact hc.continuousOn
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-t ^ 2 * Real.cos t) t := fun t ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ (2 - y ^ 2) * Real.sin y)
        ((-2 * t) * Real.sin t + (2 - t ^ 2) * Real.cos t) t := by
      have hp : HasDerivAt (fun y : ℝ ↦ 2 - y ^ 2) (-2 * t) t := by
        simpa using (hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_pow 2 t)
      exact hp.fun_mul (Real.hasDerivAt_sin t)
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y * Real.cos y)
        (2 * Real.cos t + 2 * t * (-Real.sin t)) t := by
      have hl : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul 2
      simpa using hl.fun_mul (Real.hasDerivAt_cos t)
    convert h1.fun_sub h2 using 1
    ring
  have hg_nonpos : ∀ t ∈ interior (Set.Icc 0 (π / 2)), deriv g t ≤ 0 := fun t ht ↦ by
    rw [interior_Icc] at ht
    rw [(hg_deriv t).deriv]
    have hcos : 0 ≤ Real.cos t :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩).le
    have hsq : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith
  have hg_anti : AntitoneOn g (Set.Icc 0 (π / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (π / 2)) hg_cont
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) hg_nonpos
  have hg0 : g 0 = 0 := by simp [g]
  have hgx : g x ≤ 0 := by
    have h0mem : (0 : ℝ) ∈ Set.Icc 0 (π / 2) := Set.left_mem_Icc.2 (half_pos Real.pi_pos).le
    have hle := hg_anti h0mem (Set.Ioo_subset_Icc_self hx) hx.1.le
    linarith [hg0]
  rw [heq.deriv_eq, hd.deriv, hd_simp]
  exact div_nonpos_of_nonpos_of_nonneg hgx (pow_pos hx.1 3).le

/-- `quotRatio Real.sin` is strictly positive on `[0, π / 2]`. -/
theorem sin_quotRatio_pos_Icc_pi_div_two :
    ∀ x ∈ Set.Icc 0 (π / 2), 0 < quotRatio Real.sin x := by
  intro x hx
  rw [quotRatio_sin_eq_sinc]
  exact Real.sinc_pos
    (abs_lt.mpr ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩)

private lemma motivatingConst_pos :
    0 < ((2 / π) ^ (1 / 2 : ℝ)) * (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) *
      (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by
  positivity

private lemma motivatingConst_eq :
    ((quotRatio Real.sin (π / 2) / deriv Real.sin 0) ^ ((5 - 3 : ℝ) / 4) *
        ((Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) *
          ((π / 2) / (4 * (π / 2))) ^ ((5 - 3 : ℝ) / 4))) =
      ((2 / π) ^ (1 / 2 : ℝ)) * (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) *
        (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hq : quotRatio Real.sin (π / 2) = 2 / π := by
    rw [quotRatio_sin_eq_sinc, Real.sinc_of_ne_zero (half_pos Real.pi_pos).ne', Real.sin_pi_div_two]
    field_simp [hpi]
  have hd : deriv Real.sin 0 = 1 := by rw [Real.deriv_sin, Real.cos_zero]
  have hr : ((π / 2) / (4 * (π / 2))) = (1 / 4 : ℝ) := by field_simp [hpi]
  have hexp : ((5 - 3 : ℝ) / 4) = (1 / 2 : ℝ) := by norm_num
  rw [hq, hd, div_one, hr, hexp]
  ring

/-- Weak `≤ π / 2` motivating sine product asymptotic:
`prodD 5 3 4 (π / 2) (π / 2) Real.sin n ~ C * n ^ ((5 - 3) / 4)`. -/
theorem motivatingProd_isEquivalent :
    (prodD 5 3 4 (π / 2) (π / 2) Real.sin) ~[atTop] fun n : ℕ ↦
      (((2 / π) ^ (1 / 2 : ℝ)) * (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) *
        (1 / 4 : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ ((5 - 3 : ℝ) / 4) := by
  have hc : ContDiffOn ℝ 2 (quotRatio Real.sin) (Set.Icc 0 (π / 2)) := by
    rw [quotRatio_sin_eq_sinc]; exact sinc_contDiffOn
  have h2 : ∀ x ∈ Set.Ioo 0 (π / 2), iteratedDeriv 2 (quotRatio Real.sin) x ≤ 0 := by
    intro x hx
    rw [quotRatio_sin_eq_sinc, iteratedDeriv_succ, iteratedDeriv_one]
    exact sinc_deriv2_le_zero hx
  have h := prodD_sFunction_isEquivalent_of_contDiffOn (a := 5) (b := 3) (c := 4)
    (d := π / 2) (ε := π / 2) (by norm_num) (by norm_num) (by norm_num)
    (half_pos Real.pi_pos) (half_pos Real.pi_pos) sin_isSFunction
    sin_quotRatio_pos_Icc_pi_div_two hc h2
  simpa only [motivatingConst_eq] using h

/-- Weak `≤ π / 2` motivating sine product asymptotic in square-root form:
`prodD 5 3 4 (π / 2) (π / 2) Real.sin n ~ C * √n`. -/
theorem motivatingProd_isEquivalent_sqrt :
    (prodD 5 3 4 (π / 2) (π / 2) Real.sin) ~[atTop] fun n : ℕ ↦
      (((2 / π) ^ (1 / 2 : ℝ)) * (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) *
        (1 / 4 : ℝ) ^ (1 / 2 : ℝ)) * Real.sqrt (n : ℝ) := by
  refine motivatingProd_isEquivalent.trans_eventuallyEq ?_
  filter_upwards with n
  rw [Real.sqrt_eq_rpow]
  norm_num

/-- Strict `< π / 2` motivating finite product from the introduction of `arXiv:1908.00839v2`. -/
noncomputable def motivatingProdStrict (n : ℕ) : ℝ :=
  ∏ j ∈ (Finset.range (termCount 5 3 4 (π / 2) (π / 2) n)).filter
      (fun j : ℕ ↦ (4 * (j : ℝ) + 5) * (π / 2) / (n : ℝ) < π / 2),
    Real.sin ((4 * (j : ℝ) + 5) * (π / 2) / (n : ℝ)) /
      Real.sin ((4 * (j : ℝ) + 3) * (π / 2) / (n : ℝ))

lemma motivatingProdStrict_def (n : ℕ) :
    motivatingProdStrict n =
      ∏ j ∈ (Finset.range (termCount 5 3 4 (π / 2) (π / 2) n)).filter
          (fun j : ℕ ↦ (4 * (j : ℝ) + 5) * (π / 2) / (n : ℝ) < π / 2),
        Real.sin ((4 * (j : ℝ) + 5) * (π / 2) / (n : ℝ)) /
          Real.sin ((4 * (j : ℝ) + 3) * (π / 2) / (n : ℝ)) := by
  rw [motivatingProdStrict]

private lemma termCount_motivating_lt_iff {n : ℕ} (hn : n ≠ 0) (j : ℕ) :
    j < termCount 5 3 4 (π / 2) (π / 2) n ↔ 4 * j + 5 ≤ n := by
  rw [lt_termCount_iff (by norm_num) (half_pos Real.pi_pos) hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hpi : 0 < π / 2 := half_pos Real.pi_pos
  have h1 : (4 * (j : ℝ) + 5) * (π / 2) / (n : ℝ) ≤ π / 2 ↔ 4 * j + 5 ≤ n := by
    rw [div_le_iff₀ hn_pos, mul_comm (π / 2) (n : ℝ), mul_le_mul_iff_left₀ hpi]
    exact_mod_cast Iff.rfl
  have h2 : (4 * (j : ℝ) + 3) * (π / 2) / (n : ℝ) ≤ π / 2 ↔ 4 * j + 3 ≤ n := by
    rw [div_le_iff₀ hn_pos, mul_comm (π / 2) (n : ℝ), mul_le_mul_iff_left₀ hpi]
    exact_mod_cast Iff.rfl
  rw [h1, h2]
  omega

/-- When `¬ (4 ∣ n - 1)`, no argument attains `π / 2`, so `motivatingProdStrict n` equals
`prodD 5 3 4 (π / 2) (π / 2) Real.sin n`. -/
theorem motivatingProdStrict_eq_of_not_dvd {n : ℕ} (hndvd : ¬ 4 ∣ n - 1) :
    motivatingProdStrict n = prodD 5 3 4 (π / 2) (π / 2) Real.sin n := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact hndvd (by decide)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hpi : 0 < π / 2 := half_pos Real.pi_pos
  rw [motivatingProdStrict_def, prodD_def]
  congr 1
  rw [Finset.filter_eq_self]
  intro j hj
  rw [Finset.mem_range, termCount_motivating_lt_iff hn] at hj
  have hne : 4 * j + 5 ≠ n := by
    intro heq
    apply hndvd
    refine ⟨j + 1, ?_⟩
    omega
  have hlt_nat : 4 * j + 5 < n := lt_of_le_of_ne hj hne
  have hlt_real : (4 * (j : ℝ) + 5) < (n : ℝ) := by exact_mod_cast hlt_nat
  rw [div_lt_iff₀ hn_pos, mul_comm (π / 2) (n : ℝ)]
  exact mul_lt_mul_of_pos_right hlt_real hpi

/-- When `4 ≤ n` and `4 ∣ n - 1`, multiplying `motivatingProdStrict n` by the single boundary
factor `1 / sin ((n - 2) * (π / 2) / n)` recovers `prodD 5 3 4 (π / 2) (π / 2) Real.sin n`. -/
theorem motivatingProdStrict_mul_boundary_eq_of_dvd {n : ℕ} (hn4 : 4 ≤ n) (hdvd : 4 ∣ n - 1) :
    motivatingProdStrict n * (1 / Real.sin (((n : ℝ) - 2) * (π / 2) / (n : ℝ))) =
      prodD 5 3 4 (π / 2) (π / 2) Real.sin n := by
  obtain ⟨q, hq⟩ := hdvd
  have hq1 : 1 ≤ q := by omega
  set m : ℕ := q - 1
  have hn_eq : n = 4 * m + 5 := by omega
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hpi : 0 < π / 2 := half_pos Real.pi_pos
  have htc : termCount 5 3 4 (π / 2) (π / 2) n = m + 1 := by
    have h1 : m < termCount 5 3 4 (π / 2) (π / 2) n := by
      rw [termCount_motivating_lt_iff hn0, hn_eq]
    have h2 : ¬ (m + 1 < termCount 5 3 4 (π / 2) (π / 2) n) := by
      rw [termCount_motivating_lt_iff hn0, hn_eq]; omega
    omega
  have hfilt : (Finset.range (termCount 5 3 4 (π / 2) (π / 2) n)).filter
      (fun j : ℕ ↦ (4 * (j : ℝ) + 5) * (π / 2) / (n : ℝ) < π / 2) = Finset.range m := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, htc]
    constructor
    · rintro ⟨_, hlt⟩
      rw [div_lt_iff₀ hn_pos, mul_comm (π / 2) (n : ℝ), mul_lt_mul_iff_left₀ hpi] at hlt
      have hlt' : 4 * j + 5 < n := by exact_mod_cast hlt
      omega
    · intro hj
      refine ⟨by omega, ?_⟩
      have hlt_nat : 4 * j + 5 < n := by omega
      have hlt_real : (4 * (j : ℝ) + 5) < (n : ℝ) := by exact_mod_cast hlt_nat
      rw [div_lt_iff₀ hn_pos, mul_comm (π / 2) (n : ℝ)]
      exact mul_lt_mul_of_pos_right hlt_real hpi
  rw [motivatingProdStrict_def, hfilt, prodD_def, htc, Finset.prod_range_succ]
  congr 1
  have hnum : (4 * (m : ℝ) + 5) * (π / 2) / (n : ℝ) = π / 2 := by
    have hmn : (4 * (m : ℝ) + 5) = (n : ℝ) := by exact_mod_cast hn_eq.symm
    rw [hmn]
    field_simp [hn_pos.ne']
  have hden : (4 * (m : ℝ) + 3) * (π / 2) / (n : ℝ) = ((n : ℝ) - 2) * (π / 2) / (n : ℝ) := by
    have hmn : (4 * (m : ℝ) + 3) = (n : ℝ) - 2 := by
      have : (n : ℝ) = 4 * (m : ℝ) + 5 := by exact_mod_cast hn_eq
      linarith
    rw [hmn]
  rw [hnum, hden, Real.sin_pi_div_two]

private lemma motivatingProd_pos {n : ℕ} :
    0 < prodD 5 3 4 (π / 2) (π / 2) Real.sin n := by
  rcases eq_or_ne n 0 with rfl | hn
  · have htc : termCount 5 3 4 (π / 2) (π / 2) 0 = 0 := by
      rw [termCount_def]
      norm_num
    rw [prodD_def, htc, Finset.range_zero, Finset.prod_empty]
    exact one_pos
  · rw [prodD_def]
    refine Finset.prod_pos fun j hj ↦ ?_
    have hle := (termCount_motivating_lt_iff hn j).mp (Finset.mem_range.mp hj)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hlt_a : (4 * (j : ℝ) + 5) * (π / 2) / (n : ℝ) < π := by
      have h1 : (4 * (j : ℝ) + 5) ≤ (n : ℝ) := by exact_mod_cast hle
      have h2 : (4 * (j : ℝ) + 5) * (π / 2) / (n : ℝ) ≤ π / 2 := by
        rw [div_le_iff₀ hn_pos, mul_comm (π / 2) (n : ℝ)]
        exact mul_le_mul_of_nonneg_right h1 (half_pos Real.pi_pos).le
      linarith [Real.pi_pos]
    have hlt_b : (4 * (j : ℝ) + 3) * (π / 2) / (n : ℝ) < π := by
      have h1 : (4 * (j : ℝ) + 3) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * j + 3 ≤ n)
      have h2 : (4 * (j : ℝ) + 3) * (π / 2) / (n : ℝ) ≤ π / 2 := by
        rw [div_le_iff₀ hn_pos, mul_comm (π / 2) (n : ℝ)]
        exact mul_le_mul_of_nonneg_right h1 (half_pos Real.pi_pos).le
      linarith [Real.pi_pos]
    have hpos_a : 0 < (4 * (j : ℝ) + 5) * (π / 2) / (n : ℝ) := by positivity
    have hpos_b : 0 < (4 * (j : ℝ) + 3) * (π / 2) / (n : ℝ) := by positivity
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpos_a hlt_a)
      (Real.sin_pos_of_pos_of_lt_pi hpos_b hlt_b)

/-- The strict `< π / 2` motivating product is asymptotically equivalent to the weak `≤ π / 2`
product `prodD 5 3 4 (π / 2) (π / 2) Real.sin`. -/
theorem motivatingProdStrict_isEquivalent_prodD :
    motivatingProdStrict ~[atTop] prodD 5 3 4 (π / 2) (π / 2) Real.sin := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have harg : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 2) * (π / 2) / (n : ℝ)) atTop (𝓝 (π / 2)) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 - 2 / (n : ℝ)) * (π / 2)) atTop (𝓝 ((1 - 0) * (π / 2))) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).mul
        tendsto_const_nhds
    rw [sub_zero, one_mul] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn_ne]
  have hsin : Tendsto (fun n : ℕ ↦ Real.sin (((n : ℝ) - 2) * (π / 2) / (n : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.sin_pi_div_two] using
      Real.continuous_sin.continuousAt.tendsto.comp harg
  have hle : ∀ᶠ n : ℕ in atTop,
      Real.sin (((n : ℝ) - 2) * (π / 2) / (n : ℝ)) ≤
        motivatingProdStrict n / prodD 5 3 4 (π / 2) (π / 2) Real.sin n ∧
      motivatingProdStrict n / prodD 5 3 4 (π / 2) (π / 2) Real.sin n ≤ 1 := by
    filter_upwards [eventually_ge_atTop 4] with n hn4
    have hD_pos : 0 < prodD 5 3 4 (π / 2) (π / 2) Real.sin n := motivatingProd_pos
    by_cases hdvd : 4 ∣ n - 1
    · have hmul := motivatingProdStrict_mul_boundary_eq_of_dvd hn4 hdvd
      have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have harg_pos : 0 < ((n : ℝ) - 2) * (π / 2) / (n : ℝ) :=
        div_pos (mul_pos (by linarith) (half_pos Real.pi_pos)) (by linarith)
      have harg_lt : ((n : ℝ) - 2) * (π / 2) / (n : ℝ) < π := by
        have h1 : ((n : ℝ) - 2) * (π / 2) / (n : ℝ) < π / 2 := by
          rw [div_lt_iff₀ (by linarith), mul_comm (π / 2) (n : ℝ)]
          exact mul_lt_mul_of_pos_right (by linarith) (half_pos Real.pi_pos)
        linarith [Real.pi_pos]
      have hsin_pos : 0 < Real.sin (((n : ℝ) - 2) * (π / 2) / (n : ℝ)) :=
        Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
      have hm_pos : 0 < motivatingProdStrict n := by
        by_contra! hle0
        have hmul_le :
            motivatingProdStrict n * (1 / Real.sin (((n : ℝ) - 2) * (π / 2) / (n : ℝ))) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle0 (one_div_pos.mpr hsin_pos).le
        linarith
      have hratio : motivatingProdStrict n / prodD 5 3 4 (π / 2) (π / 2) Real.sin n =
          Real.sin (((n : ℝ) - 2) * (π / 2) / (n : ℝ)) := by
        rw [← hmul]
        field_simp [hsin_pos.ne', hD_pos.ne', hm_pos.ne']
      rw [hratio]
      exact ⟨le_rfl, Real.sin_le_one _⟩
    · have heq := motivatingProdStrict_eq_of_not_dvd hdvd
      rw [heq, div_self hD_pos.ne']
      exact ⟨Real.sin_le_one _, le_rfl⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hsin tendsto_const_nhds
    (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)

/-- Strict `< π / 2` motivating sine product asymptotic with power `n ^ ((5 - 3) / 4)`. -/
theorem motivatingProdStrict_isEquivalent :
    motivatingProdStrict ~[atTop] fun n : ℕ ↦
      (((2 / π) ^ (1 / 2 : ℝ)) * (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) *
        (1 / 4 : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ ((5 - 3 : ℝ) / 4) :=
  motivatingProdStrict_isEquivalent_prodD.trans motivatingProd_isEquivalent

/-- Strict `< π / 2` motivating sine product asymptotic in square-root form `C * √n`. -/
theorem motivatingProdStrict_isEquivalent_sqrt :
    motivatingProdStrict ~[atTop] fun n : ℕ ↦
      (((2 / π) ^ (1 / 2 : ℝ)) * (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) *
        (1 / 4 : ℝ) ^ (1 / 2 : ℝ)) * Real.sqrt (n : ℝ) :=
  motivatingProdStrict_isEquivalent_prodD.trans motivatingProd_isEquivalent_sqrt

/-! ### Standard S-functions (`sin`, `arctan`, `tanh`, `arsinh`, `erf`) -/

private lemma analyticAt_tan_zero : AnalyticAt ℝ Real.tan 0 := by
  have heq : Real.tan = fun x ↦ Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
  rw [heq]
  exact Real.analyticAt_sin.div Real.analyticAt_cos (by simp)

/-- `Real.arctan` is an S-function, with analyticity at `0` proved via
`AnalyticAt.analyticAt_localInverse` on `Real.tan`. -/
theorem arctan_isSFunction : IsSFunction Real.arctan := by
  have htan : AnalyticAt ℝ Real.tan 0 := analyticAt_tan_zero
  have htan' : deriv Real.tan 0 ≠ 0 := by simp
  let g : ℝ → ℝ := htan.hasStrictDerivAt.localInverse _ _ _ htan'
  have hga : AnalyticAt ℝ g (Real.tan 0) := htan.analyticAt_localInverse htan'
  rw [Real.tan_zero] at hga
  have hg_cont : ContinuousAt g 0 := hga.continuousAt
  have hg0 : g 0 = 0 := by
    have h : g (Real.tan 0) = 0 :=
      HasStrictFDerivAt.localInverse_apply_image
        (htan.hasStrictDerivAt.hasStrictFDerivAt_equiv htan')
    rwa [Real.tan_zero] at h
  have hg_mem : ∀ᶠ y in 𝓝 (0 : ℝ), g y ∈ Set.Ioo (-(π / 2)) (π / 2) := by
    refine hg_cont.tendsto.eventually (isOpen_Ioo.mem_nhds ?_)
    rw [hg0]
    exact ⟨neg_lt_zero.mpr (half_pos Real.pi_pos), half_pos Real.pi_pos⟩
  have hg_right : ∀ᶠ y in 𝓝 (0 : ℝ), Real.tan (g y) = y := by
    have h : ∀ᶠ y in 𝓝 (Real.tan 0), Real.tan (g y) = y :=
      htan.hasStrictDerivAt.eventually_right_inverse htan'
    rwa [Real.tan_zero] at h
  have harctan_eq : g =ᶠ[𝓝 (0 : ℝ)] Real.arctan := by
    filter_upwards [hg_mem, hg_right] with y hy_mem hy_tan
    have h := Real.arctan_tan hy_mem.1 hy_mem.2
    rw [hy_tan] at h
    exact h.symm
  have harctan_an : AnalyticAt ℝ Real.arctan 0 := hga.congr harctan_eq
  rw [isSFunction_iff_deriv]
  refine ⟨harctan_an, Real.arctan_zero, ?_, ?_, ?_⟩
  · rw [Real.deriv_arctan]
    norm_num
  · have hd2 : HasDerivAt (fun x : ℝ ↦ 1 / (1 + x ^ 2)) 0 0 := by
      have hden : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) 0 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_pow 2 (0 : ℝ))
      convert hden.inv (by norm_num) using 1
      · ext x; simp [one_div]
      · simp
    rw [Real.deriv_arctan, hd2.deriv]
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
    have hd2 : HasDerivAt (fun y : ℝ ↦ 1 / (1 + y ^ 2)) (-(2 * x) / (1 + x ^ 2) ^ 2) x := by
      have hden : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_pow 2 x)
      convert (hasDerivAt_const x (1 : ℝ)).fun_div hden (by positivity) using 1
      ring
    rw [Real.deriv_arctan, hd2.deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) (by positivity)

/-- `Real.tanh` is an S-function. -/
theorem tanh_isSFunction : IsSFunction Real.tanh := by
  have h_an : AnalyticAt ℝ Real.tanh 0 := by
    have heq : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [heq]
    exact Real.analyticAt_sinh.div Real.analyticAt_cosh (by simp)
  rw [isSFunction_iff_deriv]
  have hd_eq : deriv Real.tanh = fun x ↦ 1 / Real.cosh x ^ 2 := funext Real.deriv_tanh
  have hd2 : ∀ x : ℝ, HasDerivAt (fun y ↦ 1 / Real.cosh y ^ 2)
      (-(2 * Real.cosh x * Real.sinh x) / (Real.cosh x ^ 2) ^ 2) x := fun x ↦ by
    have hden : HasDerivAt (fun y : ℝ ↦ Real.cosh y ^ 2) (2 * Real.cosh x * Real.sinh x) x := by
      have hp := (Real.hasDerivAt_cosh x).fun_mul (Real.hasDerivAt_cosh x)
      convert hp using 1
      · ext y; rw [sq]
      · ring
    convert (hasDerivAt_const x (1 : ℝ)).fun_div hden (pow_ne_zero 2 (Real.cosh_pos x).ne') using 1
    ring
  refine ⟨h_an, Real.tanh_zero, ?_, ?_, ?_⟩
  · simp
  · rw [hd_eq, (hd2 0).deriv, Real.sinh_zero]
    simp
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Set.mem_Ioi] at hx
    rw [hd_eq, (hd2 x).deriv]
    have hs : 0 ≤ Real.sinh x := (Real.sinh_pos_iff.mpr hx).le
    have hc : 0 < Real.cosh x := Real.cosh_pos x
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)

/-- `Real.arsinh` is an S-function. -/
theorem arsinh_isSFunction : IsSFunction Real.arsinh := by
  rw [isSFunction_iff_deriv]
  have hd_eq : deriv Real.arsinh = fun x ↦ (√(1 + x ^ 2))⁻¹ :=
    funext fun x ↦ (Real.hasDerivAt_arsinh x).deriv
  have heq_rpow : (fun y : ℝ ↦ (√(1 + y ^ 2))⁻¹) = fun y ↦ (1 + y ^ 2) ^ (-1 / 2 : ℝ) := by
    ext y
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    norm_num
  have hd2 : ∀ x : ℝ, HasDerivAt (fun y ↦ (√(1 + y ^ 2))⁻¹)
      (-x * (1 + x ^ 2) ^ (-3 / 2 : ℝ)) x := fun x ↦ by
    rw [heq_rpow]
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hpoly : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_pow 2 x)
    have hder : HasDerivAt (fun y : ℝ ↦ (1 + y ^ 2) ^ (-1 / 2 : ℝ))
        (2 * x * (-1 / 2 : ℝ) * (1 + x ^ 2) ^ ((-1 / 2 : ℝ) - 1)) x :=
      hpoly.rpow_const (Or.inl hpos.ne')
    convert hder using 1
    rw [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num]
    ring
  refine ⟨Real.analyticAt_arsinh, Real.arsinh_zero, ?_, ?_, ?_⟩
  · rw [hd_eq]
    norm_num
  · rw [hd_eq, (hd2 0).deriv]
    simp
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Set.mem_Ioi] at hx
    rw [hd_eq, (hd2 x).deriv]
    have hp : 0 ≤ (1 + x ^ 2) ^ (-3 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hp

/-- `TauCeti.Real.erf` is an S-function, with analyticity at `0` proved via
`AnalyticAt.intervalIntegral_comp`. -/
theorem erf_isSFunction : IsSFunction TauCeti.Real.erf := by
  let L : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ t • ContinuousLinearMap.id ℝ ℝ
  have hL_cont : Continuous L := continuous_id.smul continuous_const
  have hL1 : ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) 1 → ‖L t‖ ≤ 1 := by
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at ht
    simpa [L, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] using ht.2
  have hf_an : AnalyticAt ℝ (fun u : ℝ ↦ Real.exp (-u ^ 2)) 0 := by fun_prop
  have hF_an : AnalyticAt ℝ (fun z : ℝ ↦ ∫ t in (0 : ℝ)..1, Real.exp (-(t * z) ^ 2)) 0 := by
    simpa [L, zero_add, sub_zero, ContinuousLinearMap.id_apply, smul_eq_mul] using
      hf_an.intervalIntegral_comp hL_cont.aestronglyMeasurable hL1
  have herf_eq : TauCeti.Real.erf =
      fun x ↦ (2 / √π) * (x * ∫ t in (0 : ℝ)..1, Real.exp (-(t * x) ^ 2)) := by
    ext x
    rw [TauCeti.Real.erf_def]
    congr 1
    simpa [smul_eq_mul, zero_mul, one_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (fun u : ℝ ↦ Real.exp (-u ^ 2))
        (a := 0) (b := 1) x).symm
  have herf_an : AnalyticAt ℝ TauCeti.Real.erf 0 := by
    rw [herf_eq]
    exact analyticAt_const.mul (analyticAt_id.mul hF_an)
  rw [isSFunction_iff_deriv]
  have hd2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 2 / √π * Real.exp (-y ^ 2))
      (2 / √π * (-2 * x * Real.exp (-x ^ 2))) x := fun x ↦ by
    have hp : HasDerivAt (fun y : ℝ ↦ -y ^ 2) (-2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).fun_neg
    convert (hp.exp).const_mul (2 / √π) using 1
    ring
  refine ⟨herf_an, TauCeti.Real.erf_zero, ?_, ?_, ?_⟩
  · rw [TauCeti.Real.deriv_erf]
    have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  · rw [TauCeti.Real.deriv_erf, (hd2 0).deriv]
    simp
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Set.mem_Ioi] at hx
    rw [TauCeti.Real.deriv_erf, (hd2 x).deriv]
    have hpi : 0 < 2 / √π := div_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos)
    have hexp : 0 < Real.exp (-x ^ 2) := Real.exp_pos _
    exact mul_nonpos_of_nonneg_of_nonpos hpi.le
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hexp.le)

/-! ### Standard C-functions (`cos`, `sech`, `exp(-x^2)`, `(1+x^2)^{-1}`, `exp(-x^k)`) -/

/-- `Real.cos` is a C-function. -/
theorem cos_isCFunction : IsCFunction Real.cos := by
  refine isCFunction_of_deriv2_neg Real.analyticAt_cos (by simp) (by simp) ?_
  simp [Real.deriv_cos', deriv.fun_neg']

/-- `x ↦ (Real.cosh x)⁻¹` (`sech`) is a C-function. -/
theorem sech_isCFunction : IsCFunction (fun x : ℝ ↦ (Real.cosh x)⁻¹) := by
  have h_an : AnalyticAt ℝ (fun x : ℝ ↦ (Real.cosh x)⁻¹) 0 :=
    Real.analyticAt_cosh.inv (by simp)
  have hd_eq : deriv (fun x : ℝ ↦ (Real.cosh x)⁻¹) = fun x ↦ -Real.tanh x * (Real.cosh x)⁻¹ :=
    funext fun x ↦ (Real.hasDerivAt_inv_cosh x).deriv
  have hd2 : HasDerivAt (fun x : ℝ ↦ -Real.tanh x * (Real.cosh x)⁻¹) (-1) 0 := by
    have ht : HasDerivAt (fun x : ℝ ↦ -Real.tanh x) (-1) 0 := by
      simpa [Real.cosh_zero] using (Real.hasDerivAt_tanh 0).fun_neg
    have hs : HasDerivAt (fun x : ℝ ↦ (Real.cosh x)⁻¹) 0 0 := by
      simpa using Real.hasDerivAt_inv_cosh 0
    convert ht.fun_mul hs using 1
    simp
  refine isCFunction_of_deriv2_neg h_an (by simp) ?_ ?_
  · rw [hd_eq]; simp
  · rw [hd_eq, hd2.deriv]; norm_num

/-- `x ↦ Real.exp (-x ^ 2)` is a C-function. -/
theorem exp_neg_sq_isCFunction : IsCFunction (fun x : ℝ ↦ Real.exp (-x ^ 2)) := by
  have h_an : AnalyticAt ℝ (fun x : ℝ ↦ Real.exp (-x ^ 2)) 0 := by fun_prop
  have hd_eq : deriv (fun x : ℝ ↦ Real.exp (-x ^ 2)) = fun x ↦ -2 * x * Real.exp (-x ^ 2) := by
    ext x
    have hp : HasDerivAt (fun y : ℝ ↦ -y ^ 2) (-2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).fun_neg
    simp [hp.exp.deriv, mul_comm, mul_assoc]
  have hd2 : HasDerivAt (fun x : ℝ ↦ -2 * x * Real.exp (-x ^ 2)) (-2) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (-2)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2)) 0 0 := by
      have hp : HasDerivAt (fun y : ℝ ↦ -y ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).fun_neg
      simpa using hp.exp
    convert h1.fun_mul h2 using 1
    simp
  refine isCFunction_of_deriv2_neg h_an (by simp) ?_ ?_
  · rw [hd_eq]; simp
  · rw [hd_eq, hd2.deriv]; norm_num

/-- `x ↦ (1 + x ^ 2)⁻¹` is a C-function. -/
theorem inv_one_add_sq_isCFunction : IsCFunction (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) := by
  have h_an : AnalyticAt ℝ (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) 0 :=
    (analyticAt_const.add (analyticAt_id.pow 2)).inv (by norm_num)
  have hd_eq : deriv (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) = fun x ↦ -(2 * x) / (1 + x ^ 2) ^ 2 := by
    ext x
    have hden : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_pow 2 x)
    exact (hden.inv (by positivity)).deriv
  have hd2 : HasDerivAt (fun x : ℝ ↦ -(2 * x) / (1 + x ^ 2) ^ 2) (-2) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(2 * x)) (-2) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).fun_neg
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ 2) 0 0 := by
      have hb : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) 0 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_pow 2 (0 : ℝ))
      simpa using hb.fun_pow' 2
    convert h1.fun_div h2 (by norm_num) using 1
    simp
  refine isCFunction_of_deriv2_neg h_an (by norm_num) ?_ ?_
  · rw [hd_eq]; simp
  · rw [hd_eq, hd2.deriv]; norm_num

private lemma exp_neg_pow_deriv_eq (k : ℕ) :
    deriv (fun x : ℝ ↦ Real.exp (-x ^ k)) =
      fun x ↦ -((k : ℝ) * x ^ (k - 1)) * Real.exp (-x ^ k) := by
  ext x
  have hp : HasDerivAt (fun y : ℝ ↦ -y ^ k) (-((k : ℝ) * x ^ (k - 1))) x :=
    (hasDerivAt_pow k x).fun_neg
  rw [hp.exp.deriv]
  ring

private lemma exp_neg_pow_deriv2_eq {k : ℕ} (hk : 2 ≤ k) (x : ℝ) :
    deriv (deriv (fun y : ℝ ↦ Real.exp (-y ^ k))) x =
      -(k : ℝ) * x ^ (k - 2) * ((k : ℝ) - 1 - (k : ℝ) * x ^ k) * Real.exp (-x ^ k) := by
  rw [exp_neg_pow_deriv_eq k]
  have h1 : HasDerivAt (fun y : ℝ ↦ -((k : ℝ) * y ^ (k - 1)))
      (-((k : ℝ) * ((k - 1 : ℕ) : ℝ) * x ^ (k - 2))) x := by
    have hp := (hasDerivAt_pow (k - 1) x).const_mul (k : ℝ)
    convert hp.fun_neg using 1
    rw [show (k - 1) - 1 = k - 2 by omega]
    ring
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ k))
      (Real.exp (-x ^ k) * (-((k : ℝ) * x ^ (k - 1)))) x :=
    ((hasDerivAt_pow k x).fun_neg).exp
  rw [(h1.fun_mul h2).deriv]
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hpow : x ^ (k - 1) * x ^ (k - 1) = x ^ (k - 2) * x ^ k := by
    rw [← pow_add, ← pow_add, show (k - 1) + (k - 1) = (k - 2) + k by omega]
  calc -((k : ℝ) * ((k - 1 : ℕ) : ℝ) * x ^ (k - 2)) * Real.exp (-x ^ k) +
        -((k : ℝ) * x ^ (k - 1)) * (Real.exp (-x ^ k) * -((k : ℝ) * x ^ (k - 1)))
      = -(k : ℝ) * ((k : ℝ) - 1) * x ^ (k - 2) * Real.exp (-x ^ k) +
          (k : ℝ) ^ 2 * (x ^ (k - 1) * x ^ (k - 1)) * Real.exp (-x ^ k) := by
        rw [hcast]; ring
    _ = -(k : ℝ) * ((k : ℝ) - 1) * x ^ (k - 2) * Real.exp (-x ^ k) +
          (k : ℝ) ^ 2 * (x ^ (k - 2) * x ^ k) * Real.exp (-x ^ k) := by rw [hpow]
    _ = -(k : ℝ) * x ^ (k - 2) * ((k : ℝ) - 1 - (k : ℝ) * x ^ k) * Real.exp (-x ^ k) := by ring

/-- For every integer `k ≥ 2`, `x ↦ Real.exp (-x ^ k)` is a C-function. -/
theorem exp_neg_pow_isCFunction {k : ℕ} (hk : 2 ≤ k) :
    IsCFunction (fun x : ℝ ↦ Real.exp (-x ^ k)) := by
  have h_an_all : AnalyticOnNhd ℝ (fun x : ℝ ↦ Real.exp (-x ^ k)) Set.univ := by
    intro x _
    fun_prop
  have h_nc : ¬ EventuallyConst (fun x : ℝ ↦ Real.exp (-x ^ k)) (𝓝 0) := by
    refine not_eventuallyConst_zero_of_analyticOnNhd h_an_all ⟨0, 1, ?_⟩
    simp [zero_pow (by omega : k ≠ 0), (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne']
  rw [isCFunction_iff_deriv]
  refine ⟨by fun_prop, h_nc, ?_, ?_, ?_⟩
  · simp [zero_pow (by omega : k ≠ 0)]
  · rw [exp_neg_pow_deriv_eq k]
    simp [zero_pow (by omega : k - 1 ≠ 0)]
  · have hpos_k : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ), (k : ℝ) * x ^ k ≤ (k : ℝ) - 1 := by
      have hc : ContinuousAt (fun x : ℝ ↦ (k : ℝ) * x ^ k) 0 := by fun_prop
      have hlim : Tendsto (fun x : ℝ ↦ (k : ℝ) * x ^ k) (𝓝 0) (𝓝 0) := by
        simpa [zero_pow (by omega : k ≠ 0)] using hc.tendsto
      filter_upwards [hlim.eventually (gt_mem_nhds hpos_k)] with x hx
      exact hx.le
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with x hx_le hx0
    rw [Set.mem_Ioi] at hx0
    rw [exp_neg_pow_deriv2_eq hk x]
    have h1 : 0 ≤ (k : ℝ) * x ^ (k - 2) := by positivity
    have h2 : 0 ≤ (k : ℝ) - 1 - (k : ℝ) * x ^ k := sub_nonneg.mpr hx_le
    have h3 : 0 ≤ Real.exp (-x ^ k) := (Real.exp_pos _).le
    have hprod : 0 ≤ (k : ℝ) * x ^ (k - 2) * ((k : ℝ) - 1 - (k : ℝ) * x ^ k) * Real.exp (-x ^ k) :=
      mul_nonneg (mul_nonneg h1 h2) h3
    linarith

/-! ### `arccot` discrepancy witnesses -/

/-- The smooth branch `x ↦ π / 2 - Real.arctan x` of `arccot` is not a C-function because its
derivative at `0` is `-1 ≠ 0`. -/
theorem arccot_pi_div_two_not_isCFunction :
    ¬ IsCFunction (fun x : ℝ ↦ π / 2 - Real.arctan x) := by
  intro hc
  have hd0 := hc.deriv_zero
  have hd : HasDerivAt (fun x : ℝ ↦ π / 2 - Real.arctan x) (-1) 0 := by
    have h := (Real.hasDerivAt_arctan 0).const_sub (π / 2)
    simpa using h
  rw [hd.deriv] at hd0
  norm_num at hd0

/-- The reciprocal branch `x ↦ Real.arctan (x⁻¹)` of `arccot` is not a C-function because it
has distinct left and right limits `∓ π / 2` at `0`, hence is not continuous (nor analytic) at
`0`. -/
theorem arccot_inv_not_isCFunction :
    ¬ IsCFunction (fun x : ℝ ↦ Real.arctan (x⁻¹)) := by
  intro hc
  have hcont : ContinuousAt (fun x : ℝ ↦ Real.arctan (x⁻¹)) 0 := hc.analyticAt.continuousAt
  have hR : Tendsto (fun x : ℝ ↦ Real.arctan (x⁻¹)) (𝓝[>] 0) (𝓝 (π / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_inv_nhdsGT_zero
  have hL : Tendsto (fun x : ℝ ↦ Real.arctan (x⁻¹)) (𝓝[<] 0) (𝓝 (-(π / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp tendsto_inv_nhdsLT_zero
  have hR0 : Tendsto (fun x : ℝ ↦ Real.arctan (x⁻¹)) (𝓝[>] 0)
      (𝓝 (Real.arctan ((0 : ℝ)⁻¹))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hL0 : Tendsto (fun x : ℝ ↦ Real.arctan (x⁻¹)) (𝓝[<] 0)
      (𝓝 (Real.arctan ((0 : ℝ)⁻¹))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heqR : π / 2 = Real.arctan ((0 : ℝ)⁻¹) := tendsto_nhds_unique hR hR0
  have heqL : -(π / 2) = Real.arctan ((0 : ℝ)⁻¹) := tendsto_nhds_unique hL hL0
  linarith [Real.pi_pos]

/-! ### Algebraic and differential closure witnesses -/

/-- Sum of two S-functions: `Real.sin + Real.tanh` is an S-function. -/
theorem sin_add_tanh_isSFunction : IsSFunction (Real.sin + Real.tanh) :=
  sin_isSFunction.add tanh_isSFunction

/-- Product of two C-functions: `Real.cos * (fun x ↦ (Real.cosh x)⁻¹)` is a C-function. -/
theorem cos_mul_sech_isCFunction : IsCFunction (Real.cos * fun x : ℝ ↦ (Real.cosh x)⁻¹) :=
  cos_isCFunction.mul sech_isCFunction

/-- Product of a C-function and an S-function: `Real.cos * Real.sin` is an S-function. -/
theorem cos_mul_sin_isSFunction : IsSFunction (Real.cos * Real.sin) :=
  sin_isSFunction.cMul cos_isCFunction

/-- Derivative of a nonlinear S-function: `deriv Real.sin` is a C-function. -/
theorem deriv_sin_isCFunction : IsCFunction (deriv Real.sin) := by
  refine sin_isSFunction.deriv_isCFunction ?_
  rw [quotRatio_sin_eq_sinc]
  refine not_eventuallyConst_zero_of_analyticOnNhd sinc_analyticOnNhd ⟨0, π / 2, ?_⟩
  rw [Real.sinc_zero, Real.sinc_of_ne_zero (half_pos Real.pi_pos).ne', Real.sin_pi_div_two]
  have hpi : 2 < π := by linarith [Real.pi_gt_three]
  intro h
  have hmul : π / 2 = 1 := by
    have := congrArg (fun t ↦ (π / 2) * t) h
    have hpi_ne : π / 2 ≠ 0 := (half_pos Real.pi_pos).ne'
    field_simp [hpi_ne] at this ⊢
    linarith
  linarith

/-! ### Section-end exercise (`products.tex` lines 485--490) -/

/-- Section-end exercise: for `a, b, c, d > 0`, integer `k ≥ 2`, and
`ε = ((k - 1) / k) ^ (1 / k)`, `prodD a b c d ε (fun x ↦ Real.exp (-x ^ k)) n` converges to
`Real.exp (-((k - 1) / k) * ((a - b) / c))` as `n → ∞`, directly from `prodD_cFunction_tendsto`
without requiring parameter compatibility. -/
theorem section_end_exercise {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (prodD a b c d ((((k : ℝ) - 1) / (k : ℝ)) ^ (1 / (k : ℝ)))
      (fun x : ℝ ↦ Real.exp (-x ^ k))) atTop
      (𝓝 (Real.exp (-(((k : ℝ) - 1) / (k : ℝ)) * ((a - b) / c)))) := by
  let H : ℝ → ℝ := fun x ↦ Real.exp (-x ^ k)
  let ε : ℝ := (((k : ℝ) - 1) / (k : ℝ)) ^ (1 / (k : ℝ))
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hbase_pos : 0 < ((k : ℝ) - 1) / (k : ℝ) := div_pos (by linarith) hk_pos
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hbase_pos _
  have hε_pow : ε ^ k = ((k : ℝ) - 1) / (k : ℝ) := by
    dsimp [ε]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le,
      one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  have hH_pos : ∀ x ∈ Set.Icc 0 ε, 0 < H x := fun x _ ↦ Real.exp_pos _
  have hH_cont : ContinuousOn H (Set.Icc 0 ε) :=
    (by fun_prop : Continuous H).continuousOn
  have hH_diff : DifferentiableOn ℝ H (Set.Ioo 0 ε) :=
    (by fun_prop : Differentiable ℝ H).differentiableOn
  have hH'_diff : DifferentiableOn ℝ (deriv H) (Set.Ioo 0 ε) := by
    rw [show deriv H = fun x ↦ -((k : ℝ) * x ^ (k - 1)) * Real.exp (-x ^ k)
      from exp_neg_pow_deriv_eq k]
    exact (by fun_prop : Differentiable ℝ (fun x : ℝ ↦ -((k : ℝ) * x ^ (k - 1)) *
      Real.exp (-x ^ k))).differentiableOn
  have hH'' : ∀ x ∈ Set.Ioo 0 ε, deriv (deriv H) x ≤ 0 := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1.le
    rw [exp_neg_pow_deriv2_eq hk x]
    have hx_pow : x ^ k ≤ ε ^ k := pow_le_pow_left₀ hx0 hx.2.le k
    have hkx : (k : ℝ) * x ^ k ≤ (k : ℝ) - 1 := by
      calc (k : ℝ) * x ^ k ≤ (k : ℝ) * (((k : ℝ) - 1) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (hx_pow.trans_eq hε_pow) hk_pos.le
        _ = (k : ℝ) - 1 := by field_simp [hk_pos.ne']
    have hfac1 : 0 ≤ (k : ℝ) * x ^ (k - 2) := by positivity
    have hfac2 : 0 ≤ (k : ℝ) - 1 - (k : ℝ) * x ^ k := sub_nonneg.mpr hkx
    have hfac3 : 0 ≤ Real.exp (-x ^ k) := (Real.exp_pos _).le
    have hprod : 0 ≤ (k : ℝ) * x ^ (k - 2) * ((k : ℝ) - 1 - (k : ℝ) * x ^ k) * Real.exp (-x ^ k) :=
      mul_nonneg (mul_nonneg hfac1 hfac2) hfac3
    linarith
  have ht := prodD_cFunction_tendsto ha hb hc hd hε_pos (exp_neg_pow_isCFunction hk)
    hH_pos hH_cont hH_diff hH'_diff hH''
  have hlim : (H ε / H 0) ^ ((a - b) / c) =
      Real.exp (-(((k : ℝ) - 1) / (k : ℝ)) * ((a - b) / c)) := by
    have hH0 : H 0 = 1 := by simp [H, zero_pow (by omega : k ≠ 0)]
    have hHε : H ε = Real.exp (-(((k : ℝ) - 1) / (k : ℝ))) := by simp [H, hε_pow]
    rw [hH0, div_one, hHε, ← Real.exp_mul]
  rwa [hlim] at ht

/-! ### Joint intended-domain non-vacuity checks -/

/-- Joint intended-domain non-vacuity check for the motivating product: `Real.sin` and
`quotRatio Real.sin` satisfy all hypotheses of `IsCompatible`, `prodD_sFunction_isEquivalent`,
`asymp_sFunction`, `prodD_sFunction_omega`, and `prop4_const_le_gamma_bound` simultaneously,
yielding the concrete asymptotic, positive lower bound, and Gamma upper bound. -/
theorem motivating_example_joint_nonvacuity :
    let C : ℝ :=
      ((2 / π) ^ (1 / 2 : ℝ)) * (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) *
        (1 / 4 : ℝ) ^ (1 / 2 : ℝ)
    IsCompatible 4 (π / 2) (π / 2) ∧
      IsSFunction Real.sin ∧
      (∀ x ∈ Set.Icc 0 (π / 2), 0 < quotRatio Real.sin x) ∧
      ContinuousOn (quotRatio Real.sin) (Set.Icc 0 (π / 2)) ∧
      DifferentiableOn ℝ (quotRatio Real.sin) (Set.Ioo 0 (π / 2)) ∧
      DifferentiableOn ℝ (deriv (quotRatio Real.sin)) (Set.Ioo 0 (π / 2)) ∧
      (∀ x ∈ Set.Ioo 0 (π / 2), deriv (deriv (quotRatio Real.sin)) x ≤ 0) ∧
      0 < C ∧
      ((prodD 5 3 4 (π / 2) (π / 2) Real.sin) ~[atTop]
        fun n : ℕ ↦ C * (n : ℝ) ^ ((5 - 3 : ℝ) / 4)) ∧
      (∃ C₀ > 0, ∀ᶠ n : ℕ in atTop,
        C₀ * (n : ℝ) ^ ((5 - 3 : ℝ) / 4) ≤ prodD 5 3 4 (π / 2) (π / 2) Real.sin n) ∧
      C ≤ (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) *
        ((π / 2) / (4 * (π / 2))) ^ ((5 - 3 : ℝ) / 4) := by
  intro C
  have hcomp : IsCompatible 4 (π / 2) (π / 2) :=
    IsCompatible.of_lt (by linarith [Real.pi_pos])
  have hcont : ContinuousOn (quotRatio Real.sin) (Set.Icc 0 (π / 2)) := by
    rw [quotRatio_sin_eq_sinc]; exact sinc_contDiffOn.continuousOn
  have hdiff : DifferentiableOn ℝ (quotRatio Real.sin) (Set.Ioo 0 (π / 2)) := by
    rw [quotRatio_sin_eq_sinc]
    exact (sinc_contDiffOn.mono Set.Ioo_subset_Icc_self).differentiableOn (by norm_num)
  have hdiff' : DifferentiableOn ℝ (deriv (quotRatio Real.sin)) (Set.Ioo 0 (π / 2)) := by
    rw [quotRatio_sin_eq_sinc]
    have h1 : ContDiffOn ℝ 1 (deriv Real.sinc) (Set.Ioo 0 (π / 2)) :=
      (sinc_contDiffOn.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_num)
    exact h1.differentiableOn (by norm_num)
  have h2 : ∀ x ∈ Set.Ioo 0 (π / 2), deriv (deriv (quotRatio Real.sin)) x ≤ 0 := by
    intro x hx
    rw [quotRatio_sin_eq_sinc]
    exact sinc_deriv2_le_zero hx
  have hasymp := prodD_sFunction_isEquivalent (a := 5) (b := 3) (c := 4)
    (d := π / 2) (ε := π / 2) (by norm_num) (by norm_num) (by norm_num)
    (half_pos Real.pi_pos) (half_pos Real.pi_pos) sin_isSFunction
    sin_quotRatio_pos_Icc_pi_div_two hcont hdiff hdiff' h2
  have homega := prodD_sFunction_omega (a := 5) (b := 3) (c := 4)
    (d := π / 2) (ε := π / 2) (by norm_num) (by norm_num) (by norm_num)
    (half_pos Real.pi_pos) (half_pos Real.pi_pos) sin_isSFunction
    sin_quotRatio_pos_Icc_pi_div_two hcont hdiff hdiff' h2
  have hbound := prop4_const_le_gamma_bound (a := 5) (b := 3) (c := 4)
    (d := π / 2) (ε := π / 2) (by norm_num) (by norm_num) (by norm_num)
    (half_pos Real.pi_pos) (half_pos Real.pi_pos) sin_isSFunction
    sin_quotRatio_pos_Icc_pi_div_two hcont hdiff hdiff' h2
  rw [motivatingConst_eq] at hasymp hbound
  exact ⟨hcomp, sin_isSFunction, sin_quotRatio_pos_Icc_pi_div_two, hcont, hdiff, hdiff', h2,
    motivatingConst_pos, hasymp, homega, hbound⟩

private lemma cos_lemma5_hypotheses {ε : ℝ} (hε1 : ε ≤ 1) :
    ε < 2 * 1 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) ε, 0 < Real.cos x) ∧
      ContinuousOn Real.cos (Set.Icc 0 ε) ∧
      DifferentiableOn ℝ Real.cos (Set.Ioo 0 ε) ∧
      DifferentiableOn ℝ (deriv Real.cos) (Set.Ioo 0 ε) ∧
      (∀ x ∈ Set.Ioo 0 ε,
        (2 * 1 - x) * deriv (deriv (Real.log ∘ Real.cos)) x -
          deriv (Real.log ∘ Real.cos) x ≤ 0) := by
  have hpi : 1 < π / 2 := by linarith [Real.pi_gt_three]
  have hpos : ∀ x ∈ Set.Icc (0 : ℝ) ε, 0 < Real.cos x := fun x hx ↦
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hx.1, Real.pi_pos], hx.2.trans_lt (hε1.trans_lt hpi)⟩
  have hcont : ContinuousOn Real.cos (Set.Icc 0 ε) := Real.continuous_cos.continuousOn
  have hdiff : DifferentiableOn ℝ Real.cos (Set.Ioo 0 ε) :=
    Real.differentiable_cos.differentiableOn
  have hdiff' : DifferentiableOn ℝ (deriv Real.cos) (Set.Ioo 0 ε) := by
    rw [Real.deriv_cos']
    exact (Real.differentiable_sin.neg).differentiableOn
  have hcond : ∀ x ∈ Set.Ioo 0 ε,
      (2 * 1 - x) * deriv (deriv (Real.log ∘ Real.cos)) x -
        deriv (Real.log ∘ Real.cos) x ≤ 0 := by
    intro x hx
    have hcos_pos : 0 < Real.cos x := hpos x (Set.Ioo_subset_Icc_self hx)
    have heq : deriv (Real.log ∘ Real.cos) =ᶠ[𝓝 x] fun y ↦ -Real.sin y / Real.cos y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      have hy_pos : 0 < Real.cos y := hpos y (Set.Ioo_subset_Icc_self hy)
      have hd : HasDerivAt (Real.log ∘ Real.cos) (-Real.sin y / Real.cos y) y :=
        (Real.hasDerivAt_cos y).log hy_pos.ne'
      exact hd.deriv
    have hd1 : deriv (Real.log ∘ Real.cos) x = -Real.sin x / Real.cos x := heq.eq_of_nhds
    have hd2_val : HasDerivAt (fun y : ℝ ↦ -Real.sin y / Real.cos y) (-1 / Real.cos x ^ 2) x := by
      have hnum : HasDerivAt (fun y : ℝ ↦ -Real.sin y) (-Real.cos x) x :=
        (Real.hasDerivAt_sin x).fun_neg
      have hden := Real.hasDerivAt_cos x
      convert hnum.fun_div hden hcos_pos.ne' using 1
      have hid := Real.sin_sq_add_cos_sq x
      field_simp [hcos_pos.ne']
      linarith
    have hd2 : deriv (deriv (Real.log ∘ Real.cos)) x = -1 / Real.cos x ^ 2 := by
      rw [heq.deriv_eq, hd2_val.deriv]
    rw [hd1, hd2]
    have hnum_le : Real.sin x * Real.cos x - (2 * 1 - x) ≤ 0 := by
      have h1 : Real.sin x ≤ 1 := Real.sin_le_one x
      have h2 : Real.cos x ≤ 1 := Real.cos_le_one x
      have hprod : Real.sin x * Real.cos x ≤ 1 :=
        (mul_le_mul_of_nonneg_right h1 hcos_pos.le).trans (by linarith)
      linarith [hx.2]
    have hrewrite :
        (2 * 1 - x) * (-1 / Real.cos x ^ 2) - -Real.sin x / Real.cos x =
          (Real.sin x * Real.cos x - (2 * 1 - x)) / Real.cos x ^ 2 := by
      field_simp [hcos_pos.ne']
      ring
    rw [hrewrite]
    exact div_nonpos_of_nonpos_of_nonneg hnum_le (pow_pos hcos_pos 2).le
  exact ⟨by linarith, hpos, hcont, hdiff, hdiff', hcond⟩

/-- Joint intended-domain non-vacuity check for `lemma5_decrease_repaired` on `Real.cos` at
`a = 2, b = 1, c = 2, d = 1, ε = 1 / 2, n = 7, j = 0` (note that at `n = 4, j = 0`, the
endpoint `(2 * 1 + 2) * 1 / 5 = 4 / 5 > 1 / 2`, so `n = 7` is the smallest `n` satisfying
`h_end` at `ε = 1 / 2, j = 0`). -/
theorem lemma5_repaired_joint_nonvacuity :
    let ε : ℝ := 1 / 2
    ε < 2 * 1 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) ε, 0 < Real.cos x) ∧
      ContinuousOn Real.cos (Set.Icc 0 ε) ∧
      DifferentiableOn ℝ Real.cos (Set.Ioo 0 ε) ∧
      DifferentiableOn ℝ (deriv Real.cos) (Set.Ioo 0 ε) ∧
      (∀ x ∈ Set.Ioo 0 ε,
        (2 * 1 - x) * deriv (deriv (Real.log ∘ Real.cos)) x - deriv (Real.log ∘ Real.cos) x ≤ 0) ∧
      (2 * ((0 + 1 : ℕ) : ℝ) + 2) * 1 / ((7 + 1 : ℕ) : ℝ) ≤ ε ∧
      Real.cos ((2 * ((0 + 1 : ℕ) : ℝ) + 2) * 1 / ((7 + 1 : ℕ) : ℝ)) /
        Real.cos ((2 * ((0 + 1 : ℕ) : ℝ) + 1) * 1 / ((7 + 1 : ℕ) : ℝ)) ≤
      Real.cos ((2 * (0 : ℝ) + 2) * 1 / (7 : ℝ)) /
        Real.cos ((2 * (0 : ℝ) + 1) * 1 / (7 : ℝ)) := by
  intro ε
  obtain ⟨hε_lt, hpos, hcont, hdiff, hdiff', hcond⟩ :=
    cos_lemma5_hypotheses (ε := 1 / 2) (by norm_num)
  have h_end : (2 * ((0 + 1 : ℕ) : ℝ) + 2) * 1 / ((7 + 1 : ℕ) : ℝ) ≤ ε := by norm_num [ε]
  have hdec := lemma5_decrease_repaired (a := 2) (b := 1) (c := 2) (d := 1) (ε := ε)
    one_pos one_lt_two two_pos one_pos hε_lt hpos hcont hdiff hdiff' hcond
    (n := 7) (j := 0) (by omega) h_end
  have hdec' :
      Real.cos ((2 * ((0 + 1 : ℕ) : ℝ) + 2) * 1 / ((7 + 1 : ℕ) : ℝ)) /
        Real.cos ((2 * ((0 + 1 : ℕ) : ℝ) + 1) * 1 / ((7 + 1 : ℕ) : ℝ)) ≤
      Real.cos ((2 * (0 : ℝ) + 2) * 1 / (7 : ℝ)) /
        Real.cos ((2 * (0 : ℝ) + 1) * 1 / (7 : ℝ)) := by
    simpa only [Nat.cast_zero, Nat.cast_ofNat] using hdec
  exact ⟨hε_lt, hpos, hcont, hdiff, hdiff', hcond, h_end, hdec'⟩

/-- Companion joint intended-domain non-vacuity check for `lemma5_decrease_repaired` at
`n = 4, j = 0` with `ε = 1` (so `(2 * 1 + 2) * 1 / 5 = 4 / 5 ≤ 1`). -/
theorem lemma5_repaired_joint_nonvacuity_eps_one :
    let ε : ℝ := 1
    ε < 2 * 1 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) ε, 0 < Real.cos x) ∧
      ContinuousOn Real.cos (Set.Icc 0 ε) ∧
      DifferentiableOn ℝ Real.cos (Set.Ioo 0 ε) ∧
      DifferentiableOn ℝ (deriv Real.cos) (Set.Ioo 0 ε) ∧
      (∀ x ∈ Set.Ioo 0 ε,
        (2 * 1 - x) * deriv (deriv (Real.log ∘ Real.cos)) x - deriv (Real.log ∘ Real.cos) x ≤ 0) ∧
      (2 * ((0 + 1 : ℕ) : ℝ) + 2) * 1 / ((4 + 1 : ℕ) : ℝ) ≤ ε ∧
      Real.cos ((2 * ((0 + 1 : ℕ) : ℝ) + 2) * 1 / ((4 + 1 : ℕ) : ℝ)) /
        Real.cos ((2 * ((0 + 1 : ℕ) : ℝ) + 1) * 1 / ((4 + 1 : ℕ) : ℝ)) ≤
      Real.cos ((2 * (0 : ℝ) + 2) * 1 / (4 : ℝ)) /
        Real.cos ((2 * (0 : ℝ) + 1) * 1 / (4 : ℝ)) := by
  intro ε
  obtain ⟨hε_lt, hpos, hcont, hdiff, hdiff', hcond⟩ :=
    cos_lemma5_hypotheses (ε := 1) le_rfl
  have h_end : (2 * ((0 + 1 : ℕ) : ℝ) + 2) * 1 / ((4 + 1 : ℕ) : ℝ) ≤ ε := by norm_num [ε]
  have hdec := lemma5_decrease_repaired (a := 2) (b := 1) (c := 2) (d := 1) (ε := ε)
    one_pos one_lt_two two_pos one_pos hε_lt hpos hcont hdiff hdiff' hcond
    (n := 4) (j := 0) (by omega) h_end
  have hdec' :
      Real.cos ((2 * ((0 + 1 : ℕ) : ℝ) + 2) * 1 / ((4 + 1 : ℕ) : ℝ)) /
        Real.cos ((2 * ((0 + 1 : ℕ) : ℝ) + 1) * 1 / ((4 + 1 : ℕ) : ℝ)) ≤
      Real.cos ((2 * (0 : ℝ) + 2) * 1 / (4 : ℝ)) /
        Real.cos ((2 * (0 : ℝ) + 1) * 1 / (4 : ℝ)) := by
    simpa only [Nat.cast_zero, Nat.cast_ofNat] using hdec
  exact ⟨hε_lt, hpos, hcont, hdiff, hdiff', hcond, h_end, hdec'⟩

end Papers.arxiv_1908_00839
