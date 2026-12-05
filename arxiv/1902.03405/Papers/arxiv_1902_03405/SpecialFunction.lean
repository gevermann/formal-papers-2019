module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayvant Patade, Sachin Bhalekar, "A new
   class of special functions arising from the solution of differential equations involving
   multiple proportional delays", arXiv:1902.03405, https://arxiv.org/abs/1902.03405. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.ODE.Gronwall

/-!
# Linear Multiple-Delay Special Function

This module formalizes the exact series solution $\mathcal{R}(\bar a; \bar q; x)$ of the linear
multiple-proportional-delay differential equation and its analytic, differential, addition,
polar, and comparison properties.

## Main declarations

* `Papers.arxiv_1902_03405.rCoeff`: the generalized coefficient product
  $(\bar a; \bar q)_m = \prod_{j=0}^{m-1} \sum_{i=0}^n a_i q_i^j$.
* `Papers.arxiv_1902_03405.specialR`, `Papers.arxiv_1902_03405.specialRReal`: the complex and
  real special functions $\mathcal{R}(\bar a; \bar q; z)$ and $\mathcal{R}(\bar a; \bar q; x)$.
* `Papers.arxiv_1902_03405.picardLinearSeq`, `Papers.arxiv_1902_03405.picardLinearSeq_eq`,
  `Papers.arxiv_1902_03405.hasSum_picardLinearSeq`: successive-approximation iterates and their
  convergence to $\mathcal{R}(\bar a; \bar q; x)$.
* `Papers.arxiv_1902_03405.hasDerivAt_specialRReal`,
  `Papers.arxiv_1902_03405.specialRReal_unique_on_Icc`,
  `Papers.arxiv_1902_03405.specialRReal_unique`: verification that $\mathcal{R}$ solves the
  linear multiple-delay IVP and is unique via Grönwall's inequality.
* `Papers.arxiv_1902_03405.specialRPowerSeries_radius_eq_top`,
  `Papers.arxiv_1902_03405.hasFPowerSeriesOnBall_specialR`,
  `Papers.arxiv_1902_03405.analyticOnNhd_specialR`,
  `Papers.arxiv_1902_03405.tendstoUniformlyOn_specialRReal`: infinite convergence radius,
  entire analyticity, and uniform convergence on compact intervals.
* `Papers.arxiv_1902_03405.hasSum_iteratedDeriv_specialR`,
  `Papers.arxiv_1902_03405.hasSum_iteratedDeriv_specialRReal`: termwise series for all higher
  derivatives.
* `Papers.arxiv_1902_03405.hasSum_specialR_add`,
  `Papers.arxiv_1902_03405.hasSum_specialRReal_add`: addition theorems on `ℂ` and `ℝ`.
* `Papers.arxiv_1902_03405.not_note_addition_neg_I_formula`,
  `Papers.arxiv_1902_03405.hasSum_specialR_re_add_im_mul_I`,
  `Papers.arxiv_1902_03405.not_thm_6_4_missing_mul_m`,
  `Papers.arxiv_1902_03405.hasSum_specialR_polar_re`,
  `Papers.arxiv_1902_03405.hasSum_specialR_polar_im`,
  `Papers.arxiv_1902_03405.specialR_polar_eq`: counterexamples and sharp repairs for the complex
  addition note and the polar decomposition.
* `Papers.arxiv_1902_03405.specialRReal_bounds`: exponential sandwich inequality for nonnegative
  coefficients and contracting delays.

## Source correspondence

Formalizes Sections 5 and 6 of `main.tex`:
* Section 5 (`main.tex:228-275`, Eqs. `6.3.1`–`6.3.4`): `rCoeff`, `specialR`, `specialRReal`,
  `picardLinearSeq`, `hasDerivAt_specialRReal`, `specialRReal_unique`.
* Theorem 6.1 & Corollary 6.1 (`main.tex:279-304`, Eq. `6.5.0`): `specialRPowerSeries`,
  `specialRPowerSeries_radius_eq_top`, `tendstoUniformlyOn_specialRReal`.
* Theorem 6.2 (`main.tex:307-312`, ): `hasSum_iteratedDeriv_specialR`,
  `hasSum_iteratedDeriv_specialRReal`.
* Theorem 6.3 (`main.tex:314-329`): `hasSum_specialR_add`, `hasSum_specialRReal_add`.
* Note (`main.tex:331-335`) & Theorem 6.4 (`main.tex:338-348`): counterexamples and repairs.
* Theorem 6.5 (`main.tex:352-376`, Eqs. `6.5.1`–`6.5.2`): `specialRReal_bounds` and `n = 1`
  witness.

## Formalization Notes

* Section 6 Note (`main.tex:331-335`) writes `(-ix)^r` in the Taylor expansion of
  $\mathcal{R}(\bar a; \bar q; x + iy)$ about $iy$, which sums to $\mathcal{R}(\bar a; \bar q;
  -ix + iy)$ rather than $\mathcal{R}(\bar a; \bar q; x + iy)$.
* Section 6 Theorem 6.4 (`main.tex:338-348`) omits the index factor $m$ inside $\cos(m\theta)$
  and $\sin(m\theta)$ when decomposing $\mathcal{R}(\bar a; \bar q; r e^{i\theta})$ for real
  parameters $\bar a, \bar q$.
-/

@[expose] public section

namespace Papers.arxiv_1902_03405

open Complex Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Nat Topology

section Coefficients

/-- Generalized Pochhammer-like coefficient product
`(\bar a; \bar q)_m = \prod_{j=0}^{m-1} \sum_{i=0}^n a_i q_i^j`. -/
def rCoeff {n : ℕ} {K : Type*} [CommSemiring K] (a q : Fin (n + 1) → K) (m : ℕ) : K :=
  ∏ j ∈ Finset.range m, ∑ i : Fin (n + 1), a i * q i ^ j

/-- Definitional unfolding of `rCoeff`. -/
theorem rCoeff_def {n : ℕ} {K : Type*} [CommSemiring K] (a q : Fin (n + 1) → K) (m : ℕ) :
    rCoeff a q m = ∏ j ∈ Finset.range m, ∑ i : Fin (n + 1), a i * q i ^ j := rfl

/-- Base coefficient product `(\bar a; \bar q)_0 = 1`. -/
@[simp]
theorem rCoeff_zero {n : ℕ} {K : Type*} [CommSemiring K] (a q : Fin (n + 1) → K) :
    rCoeff a q 0 = 1 := by
  simp [rCoeff]

/-- Step recurrence `(\bar a; \bar q)_{m+1} = (\bar a; \bar q)_m \sum_{i=0}^n a_i q_i^m`. -/
theorem rCoeff_succ {n : ℕ} {K : Type*} [CommSemiring K] (a q : Fin (n + 1) → K) (m : ℕ) :
    rCoeff a q (m + 1) = rCoeff a q m * ∑ i : Fin (n + 1), a i * q i ^ m := by
  simp [rCoeff, Finset.prod_range_succ]

/-- Degree-`1` coefficient product `(\bar a; \bar q)_1 = \sum_{i=0}^n a_i`. -/
theorem rCoeff_one {n : ℕ} {K : Type*} [CommSemiring K] (a q : Fin (n + 1) → K) :
    rCoeff a q 1 = ∑ i : Fin (n + 1), a i := by
  simp [rCoeff]

/-- Sign inversion `(\bar {-a}; \bar q)_m = (-1)^m (\bar a; \bar q)_m`. -/
theorem rCoeff_neg {n : ℕ} {K : Type*} [CommRing K] (a q : Fin (n + 1) → K) (m : ℕ) :
    rCoeff (-a) q m = (-1) ^ m * rCoeff a q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [rCoeff_succ, rCoeff_succ, ih]
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, pow_succ]
    ring

/-- Coercion of real `rCoeff` values into `ℂ`. -/
theorem ofReal_rCoeff {n : ℕ} (a q : Fin (n + 1) → ℝ) (m : ℕ) :
    ((rCoeff a q m : ℝ) : ℂ) = rCoeff (Complex.ofReal ∘ a) (Complex.ofReal ∘ q) m := by
  simp only [rCoeff, Complex.ofReal_prod, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow, Function.comp_apply]

/-- Coefficient product growth bound under contracting delays `‖q_i‖ ≤ 1`. -/
theorem norm_rCoeff_le {n : ℕ} {K : Type*} [NormedCommRing K] [NormOneClass K]
    {a q : Fin (n + 1) → K} (hq : ∀ i, ‖q i‖ ≤ 1) (m : ℕ) :
    ‖rCoeff a q m‖ ≤ (∑ i : Fin (n + 1), ‖a i‖) ^ m := by
  rw [rCoeff]
  refine le_trans (Finset.norm_prod_le (Finset.range m) _) ?_
  calc ∏ j ∈ Finset.range m, ‖∑ i : Fin (n + 1), a i * q i ^ j‖
      ≤ ∏ _j ∈ Finset.range m, ∑ i : Fin (n + 1), ‖a i‖ := by
        apply Finset.prod_le_prod₀
        · intro j _
          exact norm_nonneg _
        · intro j _
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (norm_mul_le _ _).trans ?_
          have hqj : ‖q i ^ j‖ ≤ 1 :=
            (norm_pow_le (q i) j).trans (pow_le_one₀ (norm_nonneg _) (hq i))
          simpa using mul_le_of_le_one_right (norm_nonneg (a i)) hqj
    _ = (∑ i : Fin (n + 1), ‖a i‖) ^ m := by simp

/-- Nonnegativity of `rCoeff` when `0 ≤ a_i` and `0 ≤ q_i`. -/
theorem rCoeff_nonneg {n : ℕ} {a q : Fin (n + 1) → ℝ} (ha : ∀ i, 0 ≤ a i) (hq : ∀ i, 0 ≤ q i)
    (m : ℕ) : 0 ≤ rCoeff a q m := by
  rw [rCoeff]
  exact Finset.prod_nonneg fun j _ ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (pow_nonneg (hq i) j)

/-- Upper bound `(\bar a; \bar q)_m ≤ (\sum_{i=0}^n a_i)^m` for `0 ≤ a_i` and `0 ≤ q_i ≤ 1`. -/
theorem rCoeff_le_sum_pow {n : ℕ} {a q : Fin (n + 1) → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (m : ℕ) :
    rCoeff a q m ≤ (∑ i : Fin (n + 1), a i) ^ m := by
  rw [rCoeff]
  calc ∏ j ∈ Finset.range m, ∑ i : Fin (n + 1), a i * q i ^ j
      ≤ ∏ _j ∈ Finset.range m, ∑ i : Fin (n + 1), a i := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ Finset.sum_nonneg fun i _ ↦
          mul_nonneg (ha i) (pow_nonneg (hq i).1 j)) fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_of_le_one_right (ha i) (pow_le_one₀ (hq i).1 (hq i).2)
    _ = (∑ i : Fin (n + 1), a i) ^ m := by simp

/-- Lower bound `a_0^m ≤ (\bar a; \bar q)_m` for `0 ≤ a_i`, `0 ≤ q_i`, and `q_0 = 1`. -/
theorem pow_le_rCoeff {n : ℕ} {a q : Fin (n + 1) → ℝ} (ha : ∀ i, 0 ≤ a i) (hq0 : q 0 = 1)
    (hq : ∀ i, 0 ≤ q i) (m : ℕ) : a 0 ^ m ≤ rCoeff a q m := by
  rw [rCoeff]
  calc a 0 ^ m = ∏ _j ∈ Finset.range m, a 0 := by simp
    _ ≤ ∏ j ∈ Finset.range m, ∑ i : Fin (n + 1), a i * q i ^ j := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ ha 0) fun j _ ↦ ?_
        calc a 0 = a 0 * q 0 ^ j := by simp [hq0]
          _ ≤ ∑ i : Fin (n + 1), a i * q i ^ j :=
              Finset.single_le_sum (fun i _ ↦ mul_nonneg (ha i) (pow_nonneg (hq i) j))
                (Finset.mem_univ 0)

private lemma abs_le_one_of_zero_le_le_one {n : ℕ} {q : Fin (n + 1) → ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : ∀ i, |q i| ≤ 1 :=
  fun i ↦ abs_le.mpr ⟨by linarith [(hq i).1], (hq i).2⟩

end Coefficients

section SpecialFunctionDef

/-- Complex multiple-proportional-delay special function
`\mathcal{R}(\bar a; \bar q; z) = \sum_{m=0}^\infty (\bar a; \bar q)_m z^m / m!`. -/
noncomputable def specialR {n : ℕ} (a q : Fin (n + 1) → ℂ) (z : ℂ) : ℂ :=
  ∑' m : ℕ, rCoeff a q m / (m ! : ℂ) * z ^ m

/-- Real multiple-proportional-delay special function
`\mathcal{R}(\bar a; \bar q; x) = \sum_{m=0}^\infty (\bar a; \bar q)_m x^m / m!`. -/
noncomputable def specialRReal {n : ℕ} (a q : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑' m : ℕ, rCoeff a q m / (m ! : ℝ) * x ^ m

/-- Definitional unfolding of `specialR`. -/
theorem specialR_def {n : ℕ} (a q : Fin (n + 1) → ℂ) (z : ℂ) :
    specialR a q z = ∑' m : ℕ, rCoeff a q m / (m ! : ℂ) * z ^ m := rfl

/-- Definitional unfolding of `specialRReal`. -/
theorem specialRReal_def {n : ℕ} (a q : Fin (n + 1) → ℝ) (x : ℝ) :
    specialRReal a q x = ∑' m : ℕ, rCoeff a q m / (m ! : ℝ) * x ^ m := rfl

/-- Coercion of `specialRReal` into `ℂ` equals `specialR` at real-embedded parameters. -/
theorem ofReal_specialRReal {n : ℕ} (a q : Fin (n + 1) → ℝ) (x : ℝ) :
    (specialRReal a q x : ℂ) = specialR (Complex.ofReal ∘ a) (Complex.ofReal ∘ q) x := by
  rw [specialRReal_def, specialR_def, Complex.ofReal_tsum]
  refine tsum_congr fun m ↦ ?_
  simp [ofReal_rCoeff]

/-- Origin evaluation `\mathcal{R}(\bar a; \bar q; 0) = 1` over `ℂ`. -/
@[simp]
theorem specialR_zero {n : ℕ} (a q : Fin (n + 1) → ℂ) : specialR a q 0 = 1 := by
  rw [specialR_def, tsum_eq_single 0]
  · simp
  · intro m hm
    simp [zero_pow hm]

/-- Origin evaluation `\mathcal{R}(\bar a; \bar q; 0) = 1` over `ℝ`. -/
@[simp]
theorem specialRReal_zero {n : ℕ} (a q : Fin (n + 1) → ℝ) : specialRReal a q 0 = 1 := by
  rw [specialRReal_def, tsum_eq_single 0]
  · simp
  · intro m hm
    simp [zero_pow hm]

/-- Coefficient sign flip `\mathcal{R}(-\bar a; \bar q; x) = \mathcal{R}(\bar a; \bar q; -x)`. -/
theorem specialRReal_neg {n : ℕ} (a q : Fin (n + 1) → ℝ) (x : ℝ) :
    specialRReal (-a) q x = specialRReal a q (-x) := by
  refine tsum_congr fun m ↦ ?_
  rw [rCoeff_neg, neg_pow x m]
  ring

/-- Exponential specialization `\mathcal{R}(![1]; ![1]; z) = e^z` over `ℂ`. -/
theorem specialR_ones (z : ℂ) :
    specialR (![1] : Fin 1 → ℂ) ![1] z = Complex.exp z := by
  have hrc : ∀ m : ℕ, rCoeff (![1] : Fin 1 → ℂ) ![1] m = 1 := fun m ↦ by simp [rCoeff]
  rw [specialR_def, Complex.exp_eq_exp_ℂ]
  have hsum := NormedSpace.expSeries_div_hasSum_exp z
  rw [← hsum.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [hrc m, one_div, inv_mul_eq_div]

/-- Exponential specialization `\mathcal{R}(![1]; ![1]; x) = e^x` over `ℝ`. -/
theorem specialRReal_ones (x : ℝ) :
    specialRReal (![1] : Fin 1 → ℝ) ![1] x = Real.exp x := by
  have hrc : ∀ m : ℕ, rCoeff (![1] : Fin 1 → ℝ) ![1] m = 1 := fun m ↦ by simp [rCoeff]
  rw [specialRReal_def, Real.exp_eq_exp_ℝ]
  have hsum := NormedSpace.expSeries_div_hasSum_exp x
  rw [← hsum.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [hrc m, one_div, inv_mul_eq_div]

end SpecialFunctionDef

section ConvergenceAndAnalyticity

/-- Formal multilinear series over `ℂ` representing `\mathcal{R}(\bar a; \bar q; z)`. -/
noncomputable def specialRPowerSeries {n : ℕ} (a q : Fin (n + 1) → ℂ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun m ↦ rCoeff a q m / (m ! : ℂ)

/-- Formal multilinear series over `ℝ` representing `\mathcal{R}(\bar a; \bar q; x)`. -/
noncomputable def specialRRealPowerSeries {n : ℕ} (a q : Fin (n + 1) → ℝ) :
    FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ fun m ↦ rCoeff a q m / (m ! : ℝ)

/-- Norm summability of the complex `\mathcal{R}` series for all `z : ℂ` when `‖q_i‖ ≤ 1`. -/
theorem summable_norm_specialR_term {n : ℕ} {a q : Fin (n + 1) → ℂ} (hq : ∀ i, ‖q i‖ ≤ 1)
    (z : ℂ) : Summable fun m : ℕ ↦ ‖rCoeff a q m / (m ! : ℂ) * z ^ m‖ := by
  set C : ℝ := ∑ i : Fin (n + 1), ‖a i‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (Real.summable_pow_div_factorial (C * ‖z‖))
  rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow, mul_pow, mul_div_right_comm]
  gcongr
  exact norm_rCoeff_le hq m

/-- Norm summability of the real `\mathcal{R}` series for all `x : ℝ` when `|q_i| ≤ 1`. -/
theorem summable_norm_specialRReal_term {n : ℕ} {a q : Fin (n + 1) → ℝ} (hq : ∀ i, |q i| ≤ 1)
    (x : ℝ) : Summable fun m : ℕ ↦ ‖rCoeff a q m / (m ! : ℝ) * x ^ m‖ := by
  set C : ℝ := ∑ i : Fin (n + 1), |a i|
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (Real.summable_pow_div_factorial (C * |x|))
  rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast, abs_pow, mul_pow, mul_div_right_comm]
  gcongr
  simpa [Real.norm_eq_abs] using norm_rCoeff_le (K := ℝ) (fun i ↦ by simpa using hq i) m

/-- Global `HasSum` representation of `\mathcal{R}(\bar a; \bar q; z)` over `ℂ`. -/
theorem hasSum_specialR {n : ℕ} {a q : Fin (n + 1) → ℂ} (hq : ∀ i, ‖q i‖ ≤ 1) (z : ℂ) :
    HasSum (fun m : ℕ ↦ rCoeff a q m / (m ! : ℂ) * z ^ m) (specialR a q z) :=
  (summable_norm_specialR_term hq z).of_norm.hasSum

/-- Global `HasSum` representation of `\mathcal{R}(\bar a; \bar q; x)` over `ℝ`. -/
theorem hasSum_specialRReal {n : ℕ} {a q : Fin (n + 1) → ℝ} (hq : ∀ i, |q i| ≤ 1) (x : ℝ) :
    HasSum (fun m : ℕ ↦ rCoeff a q m / (m ! : ℝ) * x ^ m) (specialRReal a q x) :=
  (summable_norm_specialRReal_term hq x).of_norm.hasSum

/-- Infinite radius of convergence of `\mathcal{R}(\bar a; \bar q; z)` under `‖q_i‖ ≤ 1`. -/
theorem specialRPowerSeries_radius_eq_top {n : ℕ} {a q : Fin (n + 1) → ℂ}
    (hq : ∀ i, ‖q i‖ ≤ 1) : (specialRPowerSeries a q).radius = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
  set C : ℝ := ∑ i : Fin (n + 1), ‖a i‖
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg m)) (fun m ↦ ?_)
    (Real.summable_pow_div_factorial (C * (r : ℝ)))
  rw [specialRPowerSeries, FormalMultilinearSeries.ofScalars_norm, norm_div, Complex.norm_natCast,
    mul_pow, div_mul_eq_mul_div]
  gcongr
  exact norm_rCoeff_le hq m

/-- Infinite radius of convergence of `\mathcal{R}(\bar a; \bar q; x)` over `ℝ`. -/
theorem specialRRealPowerSeries_radius_eq_top {n : ℕ} {a q : Fin (n + 1) → ℝ}
    (hq : ∀ i, |q i| ≤ 1) : (specialRRealPowerSeries a q).radius = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
  set C : ℝ := ∑ i : Fin (n + 1), |a i|
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg m)) (fun m ↦ ?_)
    (Real.summable_pow_div_factorial (C * (r : ℝ)))
  rw [specialRRealPowerSeries, FormalMultilinearSeries.ofScalars_norm, norm_div, Real.norm_natCast,
    mul_pow, div_mul_eq_mul_div]
  gcongr
  simpa [Real.norm_eq_abs] using norm_rCoeff_le (K := ℝ) (fun i ↦ by simpa using hq i) m

private theorem specialRPowerSeries_sum_eq {n : ℕ} (a q : Fin (n + 1) → ℂ) :
    (specialRPowerSeries a q).sum = specialR a q := by
  ext z
  rw [specialRPowerSeries, FormalMultilinearSeries.sum, specialR_def]
  refine tsum_congr fun m ↦ ?_
  simp
  ring

private theorem specialRRealPowerSeries_sum_eq {n : ℕ} (a q : Fin (n + 1) → ℝ) :
    (specialRRealPowerSeries a q).sum = specialRReal a q := by
  ext x
  rw [specialRRealPowerSeries, FormalMultilinearSeries.sum, specialRReal_def]
  refine tsum_congr fun m ↦ ?_
  simp
  ring

/-- Global power-series representation of `specialR a q` on `ℂ`. -/
theorem hasFPowerSeriesOnBall_specialR {n : ℕ} {a q : Fin (n + 1) → ℂ} (hq : ∀ i, ‖q i‖ ≤ 1) :
    HasFPowerSeriesOnBall (specialR a q) (specialRPowerSeries a q) 0 ⊤ := by
  have hrad := specialRPowerSeries_radius_eq_top (a := a) hq
  rw [← specialRPowerSeries_sum_eq a q, ← hrad]
  exact (specialRPowerSeries a q).hasFPowerSeriesOnBall (hrad ▸ ENNReal.zero_lt_top)

/-- Global power-series representation of `specialRReal a q` on `ℝ`. -/
theorem hasFPowerSeriesOnBall_specialRReal {n : ℕ} {a q : Fin (n + 1) → ℝ}
    (hq : ∀ i, |q i| ≤ 1) :
    HasFPowerSeriesOnBall (specialRReal a q) (specialRRealPowerSeries a q) 0 ⊤ := by
  have hrad := specialRRealPowerSeries_radius_eq_top (a := a) hq
  rw [← specialRRealPowerSeries_sum_eq a q, ← hrad]
  exact (specialRRealPowerSeries a q).hasFPowerSeriesOnBall (hrad ▸ ENNReal.zero_lt_top)

/-- Entire complex analyticity of `\mathcal{R}(\bar a; \bar q; \cdot)` under `‖q_i‖ ≤ 1`. -/
theorem analyticOnNhd_specialR {n : ℕ} {a q : Fin (n + 1) → ℂ} (hq : ∀ i, ‖q i‖ ≤ 1) :
    AnalyticOnNhd ℂ (specialR a q) Set.univ :=
  fun z _ ↦
    (hasFPowerSeriesOnBall_specialR hq).analyticAt_of_mem (Metric.mem_eball.mpr (edist_lt_top z 0))

/-- Entire real analyticity of `\mathcal{R}(\bar a; \bar q; \cdot)` under `|q_i| ≤ 1`. -/
theorem analyticOnNhd_specialRReal {n : ℕ} {a q : Fin (n + 1) → ℝ} (hq : ∀ i, |q i| ≤ 1) :
    AnalyticOnNhd ℝ (specialRReal a q) Set.univ :=
  fun x _ ↦
    (hasFPowerSeriesOnBall_specialRReal hq).analyticAt_of_mem
      (Metric.mem_eball.mpr (edist_lt_top x 0))

/-- Uniform convergence of the partial sums of `\mathcal{R}(\bar a; \bar q; x)` on any compact
subset `K ⊆ ℝ`. -/
theorem tendstoUniformlyOn_specialRReal {n : ℕ} {a q : Fin (n + 1) → ℝ} (hq : ∀ i, |q i| ≤ 1)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun N x ↦ ∑ m ∈ Finset.range N, rCoeff a q m / (m ! : ℝ) * x ^ m)
      (specialRReal a q) atTop K := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
  set R' : ℝ := max R 0
  set C : ℝ := ∑ i : Fin (n + 1), |a i|
  have hu : Summable fun m : ℕ ↦ (C * R') ^ m / (m ! : ℝ) :=
    Real.summable_pow_div_factorial (C * R')
  have hbound :
      ∀ m (x : ℝ), x ∈ K → ‖rCoeff a q m / (m ! : ℝ) * x ^ m‖ ≤ (C * R') ^ m / (m ! : ℝ) := by
    intro m x hx
    have hxR : |x| ≤ R' := by
      have hxb := mem_closedBall_zero_iff.mp (hKR hx)
      rw [Real.norm_eq_abs] at hxb
      exact hxb.trans (le_max_left R 0)
    rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast, abs_pow, mul_pow, mul_div_right_comm]
    gcongr
    simpa [Real.norm_eq_abs] using norm_rCoeff_le (K := ℝ) (fun i ↦ by simpa using hq i) m
  have h := tendstoUniformlyOn_tsum_nat hu hbound
  have heq : (fun x : ℝ ↦ ∑' m : ℕ, rCoeff a q m / (m ! : ℝ) * x ^ m) = specialRReal a q :=
    funext fun x ↦ (specialRReal_def a q x).symm
  rwa [heq] at h

/-- Uniform convergence of the partial sums of `\mathcal{R}(\bar a; \bar q; x)` on any
closed interval `[c, d]`. -/
theorem tendstoUniformlyOn_specialRReal_Icc {n : ℕ} {a q : Fin (n + 1) → ℝ}
    (hq : ∀ i, |q i| ≤ 1) (c d : ℝ) :
    TendstoUniformlyOn
      (fun N x ↦ ∑ m ∈ Finset.range N, rCoeff a q m / (m ! : ℝ) * x ^ m)
      (specialRReal a q) atTop (Set.Icc c d) :=
  tendstoUniformlyOn_specialRReal hq isCompact_Icc

/-- Negative witness showing the series diverges at `x = 1` when `q = ![2]` exceeds `1`. -/
theorem not_summable_specialRReal_term_two :
    ¬ Summable fun m : ℕ ↦ rCoeff (![1] : Fin 1 → ℝ) ![2] m / (m ! : ℝ) * (1 : ℝ) ^ m := by
  set t : ℕ → ℝ := fun m ↦ rCoeff (![1] : Fin 1 → ℝ) ![2] m / (m ! : ℝ) * (1 : ℝ) ^ m
  have hle : ∀ m : ℕ, 1 ≤ t m := by
    intro m
    induction m with
    | zero => simp [t]
    | succ m ih =>
      have hm_le : (m + 1 : ℝ) ≤ (2 : ℝ) ^ m := by
        clear ih
        induction m with
        | zero => norm_num
        | succ k ihk =>
          have hk : (k + 1 + 1 : ℝ) ≤ 2 * (k + 1 : ℝ) := by
            have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            linarith
          calc (↑(k + 1) + 1 : ℝ) = k + 1 + 1 := by push_cast; ring
            _ ≤ 2 * (k + 1 : ℝ) := hk
            _ ≤ 2 * (2 : ℝ) ^ k := by gcongr
            _ = (2 : ℝ) ^ (k + 1) := by ring
      have hsucc : t (m + 1) = (2 : ℝ) ^ m / (m + 1 : ℝ) * t m := by
        simp only [t, one_pow, mul_one, rCoeff_succ, Nat.factorial_succ, Nat.cast_mul,
          Nat.cast_add, Nat.cast_one]
        rw [Fin.sum_univ_one]
        simp only [Fin.isValue, Matrix.cons_val_zero, one_mul]
        field_simp
      rw [hsucc]
      have hdiv : 1 ≤ (2 : ℝ) ^ m / (m + 1 : ℝ) :=
        (one_le_div (by positivity : (0 : ℝ) < m + 1)).mpr hm_le
      nlinarith
  intro hs
  have hlim : Tendsto t atTop (𝓝 0) := hs.tendsto_atTop_zero
  have hge : 1 ≤ (0 : ℝ) := ge_of_tendsto hlim (Eventually.of_forall hle)
  linarith

end ConvergenceAndAnalyticity

section IteratedDerivAndAddition

private lemma descFactorial_div_factorial {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂] (k r : ℕ) :
    ((k + r).descFactorial r : 𝕂) / ((k + r)! : 𝕂) = 1 / (k ! : 𝕂) := by
  have hnat : k ! * (k + r).descFactorial r = (k + r)! := by
    simpa [Nat.add_sub_cancel_right] using
      Nat.factorial_mul_descFactorial (n := k + r) (k := r) (Nat.le_add_left r k)
  have hcast : (k ! : 𝕂) * ((k + r).descFactorial r : 𝕂) = ((k + r)! : 𝕂) := by
    exact_mod_cast hnat
  have hk0 : (k ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hkr0 : ((k + r)! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + r))
  rw [div_eq_div_iff hkr0 hk0, one_mul, mul_comm, hcast]

private theorem hasSum_iteratedDeriv_of_normedField {𝕂 : Type*} [RCLike 𝕂]
    {n : ℕ} {a q : Fin (n + 1) → 𝕂} (hq : ∀ i, ‖q i‖ ≤ 1)
    {f : 𝕂 → 𝕂}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars 𝕂
      fun m ↦ rCoeff a q m / (m ! : 𝕂)) 0 ⊤)
    (r : ℕ) (y : 𝕂) :
    HasSum (fun k : ℕ ↦ rCoeff a q (k + r) / (k ! : 𝕂) * y ^ k) (iteratedDeriv r f y) := by
  have hderiv := hf.iteratedDeriv_eq_tsum_descFactorial_mul_pow (y := y) (by simp) r
  set C : ℝ := ∑ i : Fin (n + 1), ‖a i‖
  have hsum : Summable fun k : ℕ ↦ rCoeff a q (k + r) / (k ! : 𝕂) * y ^ k := by
    refine Summable.of_norm_bounded (g := fun k ↦ C ^ r * ((C * ‖y‖) ^ k / (k ! : ℝ)))
      ((Real.summable_pow_div_factorial (C * ‖y‖)).mul_left (C ^ r)) fun k ↦ ?_
    rw [norm_mul, norm_div, RCLike.norm_natCast, norm_pow, mul_pow]
    have hrc : ‖rCoeff a q (k + r)‖ ≤ C ^ (k + r) := norm_rCoeff_le hq (k + r)
    rw [pow_add] at hrc
    calc ‖rCoeff a q (k + r)‖ / (k ! : ℝ) * ‖y‖ ^ k
        ≤ C ^ k * C ^ r / (k ! : ℝ) * ‖y‖ ^ k := by gcongr
      _ = C ^ r * (C ^ k * ‖y‖ ^ k / (k ! : ℝ)) := by ring
  have hreidx :
      HasSum (fun m : ℕ ↦ (m.descFactorial r : 𝕂) * (rCoeff a q m / (m ! : 𝕂)) * y ^ (m - r))
        (∑' k : ℕ, rCoeff a q (k + r) / (k ! : 𝕂) * y ^ k) := by
    refine ((add_left_injective r).hasSum_iff fun m hm ↦ ?_).mp ?_
    · have hlt : m < r := by
        by_contra hge
        exact hm ⟨m - r, Nat.sub_add_cancel (not_lt.mp hge)⟩
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    · refine hsum.hasSum.congr_fun fun k ↦ ?_
      simp only [Function.comp_apply, Nat.add_sub_cancel]
      have hfac := descFactorial_div_factorial (𝕂 := 𝕂) k r
      calc ((k + r).descFactorial r : 𝕂) * (rCoeff a q (k + r) / ((k + r)! : 𝕂)) * y ^ k
          = ((k + r).descFactorial r : 𝕂) / ((k + r)! : 𝕂) * rCoeff a q (k + r) * y ^ k := by
              ring
        _ = (1 / (k ! : 𝕂)) * rCoeff a q (k + r) * y ^ k := by rw [hfac]
        _ = rCoeff a q (k + r) / (k ! : 𝕂) * y ^ k := by ring
  rw [hderiv, hreidx.tsum_eq]
  exact hsum.hasSum

/-- Termwise series representation for the `r`-th derivative of `\mathcal{R}` on `ℂ`. -/
theorem hasSum_iteratedDeriv_specialR {n : ℕ} {a q : Fin (n + 1) → ℂ} (hq : ∀ i, ‖q i‖ ≤ 1)
    (r : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ rCoeff a q (k + r) / (k ! : ℂ) * z ^ k)
      (iteratedDeriv r (specialR a q) z) :=
  hasSum_iteratedDeriv_of_normedField hq (hasFPowerSeriesOnBall_specialR hq) r z

/-- Termwise series representation for the `r`-th derivative of `\mathcal{R}` on `ℝ`. -/
theorem hasSum_iteratedDeriv_specialRReal {n : ℕ} {a q : Fin (n + 1) → ℝ} (hq : ∀ i, |q i| ≤ 1)
    (r : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ rCoeff a q (k + r) / (k ! : ℝ) * x ^ k)
      (iteratedDeriv r (specialRReal a q) x) :=
  hasSum_iteratedDeriv_of_normedField (fun i ↦ by simpa using hq i)
    (hasFPowerSeriesOnBall_specialRReal hq) r x

private theorem hasSum_add_of_hasFPowerSeriesOnBall_top {𝕂 : Type*} [NontriviallyNormedField 𝕂]
    [CompleteSpace 𝕂] [CharZero 𝕂] {f : 𝕂 → 𝕂} {p : FormalMultilinearSeries 𝕂 𝕂 𝕂}
    (hf : HasFPowerSeriesOnBall f p 0 ⊤) (x y : 𝕂) :
    HasSum (fun r : ℕ ↦ x ^ r / (r ! : 𝕂) * iteratedDeriv r f y) (f (x + y)) := by
  have hy : ‖y‖ₑ < ⊤ := eNorm_lt_top
  have hc := hf.changeOrigin hy
  have hsum := hc.hasSum (y := x) (Metric.mem_eball.mpr (by simp))
  simp only [zero_add, add_comm y x] at hsum
  refine hsum.congr_fun fun r ↦ ?_
  have hconst : (fun _ : Fin r ↦ x) = fun _ ↦ x • (1 : 𝕂) := by ext; simp
  have hsmul : p.changeOrigin y r (fun _ ↦ x) = x ^ r * p.changeOrigin y r (fun _ ↦ 1) := by
    rw [hconst, ContinuousMultilinearMap.map_smul_univ]
    simp [smul_eq_mul]
  have hfact : iteratedDeriv r f y = (r ! : 𝕂) * p.changeOrigin y r (fun _ ↦ 1) := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    simpa only [zero_add, nsmul_eq_mul] using (hc.factorial_smul 1 r).symm
  have hr0 : (r ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [hsmul, hfact]
  field_simp

/-- Complex addition theorem for `\mathcal{R}`. -/
theorem hasSum_specialR_add {n : ℕ} {a q : Fin (n + 1) → ℂ} (hq : ∀ i, ‖q i‖ ≤ 1) (z w : ℂ) :
    HasSum (fun r : ℕ ↦ z ^ r / (r ! : ℂ) * iteratedDeriv r (specialR a q) w)
      (specialR a q (z + w)) :=
  hasSum_add_of_hasFPowerSeriesOnBall_top (hasFPowerSeriesOnBall_specialR hq) z w

/-- Real addition theorem for `\mathcal{R}`. -/
theorem hasSum_specialRReal_add {n : ℕ} {a q : Fin (n + 1) → ℝ} (hq : ∀ i, |q i| ≤ 1) (x y : ℝ) :
    HasSum (fun r : ℕ ↦ x ^ r / (r ! : ℝ) * iteratedDeriv r (specialRReal a q) y)
      (specialRReal a q (x + y)) :=
  hasSum_add_of_hasFPowerSeriesOnBall_top (hasFPowerSeriesOnBall_specialRReal hq) x y

end IteratedDerivAndAddition

section LinearDDEAndSuccessiveApprox

/-- Picard successive-approximation sequence for the linear multiple-proportional-delay IVP. -/
noncomputable def picardLinearSeq {n : ℕ} (a q : Fin (n + 1) → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | m + 1 => fun x ↦ ∫ t in (0 : ℝ)..x, ∑ i : Fin (n + 1), a i * picardLinearSeq a q m (q i * t)

/-- Zeroth Picard iterate `y_0(x) = 1`. -/
@[simp]
theorem picardLinearSeq_zero {n : ℕ} (a q : Fin (n + 1) → ℝ) (x : ℝ) :
    picardLinearSeq a q 0 x = 1 := rfl

/-- Inductive step defining the `(m + 1)`-st Picard iterate from `y_m`. -/
theorem picardLinearSeq_succ {n : ℕ} (a q : Fin (n + 1) → ℝ) (m : ℕ) (x : ℝ) :
    picardLinearSeq a q (m + 1) x =
      ∫ t in (0 : ℝ)..x, ∑ i : Fin (n + 1), a i * picardLinearSeq a q m (q i * t) := rfl

/-- Closed form of the `m`-th Picard iterate in terms of `rCoeff`. -/
theorem picardLinearSeq_eq {n : ℕ} (a q : Fin (n + 1) → ℝ) (m : ℕ) (x : ℝ) :
    picardLinearSeq a q m x = x ^ m / (m ! : ℝ) * rCoeff a q m := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [picardLinearSeq_succ]
    have hfun : (fun t : ℝ ↦ ∑ i : Fin (n + 1), a i * picardLinearSeq a q m (q i * t)) =
        fun t : ℝ ↦ (rCoeff a q (m + 1) / (m ! : ℝ)) * t ^ m := by
      ext t
      simp_rw [ih]
      have hfactor :
          (∑ i : Fin (n + 1), a i * ((q i * t) ^ m / (m ! : ℝ) * rCoeff a q m)) =
            (rCoeff a q m * ∑ i : Fin (n + 1), a i * q i ^ m) / (m ! : ℝ) * t ^ m := by
        simp_rw [mul_pow]
        rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hfactor, rCoeff_succ]
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero m), sub_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp

/-- Summability of the Picard successive-approximation series to
`\mathcal{R}(\bar a; \bar q; x)`. -/
theorem hasSum_picardLinearSeq {n : ℕ} {a q : Fin (n + 1) → ℝ} (hq : ∀ i, |q i| ≤ 1) (x : ℝ) :
    HasSum (fun m : ℕ ↦ picardLinearSeq a q m x) (specialRReal a q x) := by
  refine (hasSum_specialRReal (a := a) hq x).congr_fun fun m ↦ ?_
  rw [picardLinearSeq_eq]
  ring

/-- `\mathcal{R}(\bar a; \bar q; z)` solves the complex linear multiple-proportional-delay DDE
`y'(z) = \sum_{i=0}^n a_i y(q_i z)` on `ℂ`. -/
theorem hasDerivAt_specialR {n : ℕ} {a q : Fin (n + 1) → ℂ} (hq : ∀ i, ‖q i‖ ≤ 1) (z : ℂ) :
    HasDerivAt (specialR a q) (∑ i : Fin (n + 1), a i * specialR a q (q i * z)) z := by
  have hdiff : DifferentiableAt ℂ (specialR a q) z :=
    (analyticOnNhd_specialR hq z (mem_univ z)).differentiableAt
  have h1 := hasSum_iteratedDeriv_specialR (a := a) hq 1 z
  rw [iteratedDeriv_one] at h1
  have h2 : HasSum (fun k : ℕ ↦ rCoeff a q (k + 1) / (k ! : ℂ) * z ^ k)
      (∑ i : Fin (n + 1), a i * specialR a q (q i * z)) := by
    have hsum_i : ∀ i : Fin (n + 1),
        HasSum (fun k : ℕ ↦ a i * (rCoeff a q k / (k ! : ℂ) * (q i * z) ^ k))
          (a i * specialR a q (q i * z)) :=
      fun i ↦ (hasSum_specialR (a := a) hq (q i * z)).mul_left (a i)
    refine (hasSum_sum fun i _ ↦ hsum_i i).congr_fun fun k ↦ ?_
    rw [rCoeff_succ]
    simp_rw [mul_pow]
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [← h1.unique h2]
  exact hdiff.hasDerivAt

/-- `\mathcal{R}(\bar a; \bar q; x)` solves the linear multiple-proportional-delay DDE
`y'(x) = \sum_{i=0}^n a_i y(q_i x)` on `ℝ`. -/
theorem hasDerivAt_specialRReal {n : ℕ} {a q : Fin (n + 1) → ℝ} (hq : ∀ i, |q i| ≤ 1) (x : ℝ) :
    HasDerivAt (specialRReal a q) (∑ i : Fin (n + 1), a i * specialRReal a q (q i * x)) x := by
  have hdiff : DifferentiableAt ℝ (specialRReal a q) x :=
    (analyticOnNhd_specialRReal hq x (mem_univ x)).differentiableAt
  have h1 := hasSum_iteratedDeriv_specialRReal (a := a) hq 1 x
  rw [iteratedDeriv_one] at h1
  have h2 : HasSum (fun k : ℕ ↦ rCoeff a q (k + 1) / (k ! : ℝ) * x ^ k)
      (∑ i : Fin (n + 1), a i * specialRReal a q (q i * x)) := by
    have hsum_i : ∀ i : Fin (n + 1),
        HasSum (fun k : ℕ ↦ a i * (rCoeff a q k / (k ! : ℝ) * (q i * x) ^ k))
          (a i * specialRReal a q (q i * x)) :=
      fun i ↦ (hasSum_specialRReal (a := a) hq (q i * x)).mul_left (a i)
    refine (hasSum_sum fun i _ ↦ hsum_i i).congr_fun fun k ↦ ?_
    rw [rCoeff_succ]
    simp_rw [mul_pow]
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [← h1.unique h2]
  exact hdiff.hasDerivAt

/-- Uniqueness of solutions to the linear multiple-proportional-delay IVP on `[0, b]` via
Grönwall's inequality. -/
theorem specialRReal_unique_on_Icc {n : ℕ} {a q : Fin (n + 1) → ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) {b : ℝ} {y : ℝ → ℝ} (hy0 : y 0 = 1)
    (hy : ∀ x ∈ Set.Icc 0 b,
      HasDerivWithinAt y (∑ i : Fin (n + 1), a i * y (q i * x)) (Set.Icc 0 b) x) :
    ∀ x ∈ Set.Icc 0 b, y x = specialRReal a q x := by
  have hqabs : ∀ i, |q i| ≤ 1 := abs_le_one_of_zero_le_le_one hq
  set d : ℝ → ℝ := fun x ↦ y x - specialRReal a q x
  set phi : ℝ → ℝ := fun x ↦ |d x|
  have hy_cont : ContinuousOn y (Set.Icc 0 b) := fun x hx ↦ (hy x hx).continuousWithinAt
  have hR_cont : ContinuousOn (specialRReal a q) (Set.Icc 0 b) :=
    (analyticOnNhd_specialRReal hqabs).continuousOn.mono (subset_univ _)
  have hd_cont : ContinuousOn d (Set.Icc 0 b) := hy_cont.sub hR_cont
  have hphi_cont : ContinuousOn phi (Set.Icc 0 b) := hd_cont.abs
  have hd0 : d 0 = 0 := by simp [d, hy0]
  set K : ℝ := ∑ i : Fin (n + 1), if q i = 0 then 0 else |a i| / q i
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ by
    split_ifs
    · exact le_rfl
    · exact div_nonneg (abs_nonneg _) (hq i).1
  have hgron : ∀ t ∈ Set.Icc 0 b, phi t ≤ 0 + K * ∫ s in (0 : ℝ)..t, phi s := by
    intro t ht
    have hd'_cont :
        ContinuousOn (fun s ↦ ∑ i : Fin (n + 1), a i * d (q i * s)) (Set.Icc 0 t) := by
      refine continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.mul ?_
      refine hd_cont.comp (continuous_const.mul continuous_id).continuousOn fun s hs ↦ ?_
      exact ⟨mul_nonneg (hq i).1 hs.1,
        (mul_le_of_le_one_left hs.1 (hq i).2).trans (hs.2.trans ht.2)⟩
    have hd_deriv : ∀ x ∈ Set.Ioo 0 t,
        HasDerivWithinAt d (∑ i : Fin (n + 1), a i * d (q i * x)) (Set.Ioi x) x := by
      intro x hx
      have hxb : x ∈ Set.Ioo 0 b := ⟨hx.1, hx.2.trans_le ht.2⟩
      have hy_at : HasDerivAt y (∑ i : Fin (n + 1), a i * y (q i * x)) x :=
        (hy x (Ioo_subset_Icc_self hxb)).hasDerivAt (Icc_mem_nhds hxb.1 hxb.2)
      have hR_at := hasDerivAt_specialRReal (a := a) hqabs x
      have hsub := hy_at.sub hR_at
      have heq : (∑ i : Fin (n + 1), a i * y (q i * x)) -
          ∑ i : Fin (n + 1), a i * specialRReal a q (q i * x) =
          ∑ i : Fin (n + 1), a i * d (q i * x) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [d, mul_sub]
      rw [heq] at hsub
      exact hsub.hasDerivWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      (hd_cont.mono (Icc_subset_Icc_right ht.2)) hd_deriv
      (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le ht.1]))
    rw [hd0, sub_zero] at hftc
    have hint_phi : IntervalIntegrable phi volume 0 t :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ht.1]
        exact hphi_cont.mono (Icc_subset_Icc_right ht.2))
    have hint_i : ∀ i : Fin (n + 1),
        IntervalIntegrable (fun s ↦ a i * d (q i * s)) volume 0 t := fun i ↦ by
      refine (continuousOn_const.mul (hd_cont.comp (continuous_const.mul continuous_id).continuousOn
        fun s hs ↦ ?_)).intervalIntegrable
      rw [uIcc_of_le ht.1] at hs
      exact ⟨mul_nonneg (hq i).1 hs.1,
        (mul_le_of_le_one_left hs.1 (hq i).2).trans (hs.2.trans ht.2)⟩
    have hsum_int :
        (∫ s in (0 : ℝ)..t, ∑ i : Fin (n + 1), a i * d (q i * s)) =
          ∑ i : Fin (n + 1), ∫ s in (0 : ℝ)..t, a i * d (q i * s) :=
      intervalIntegral.integral_finsetSum fun i _ ↦ hint_i i
    have hbound_i : ∀ i : Fin (n + 1),
        |∫ s in (0 : ℝ)..t, a i * d (q i * s)| ≤
          (if q i = 0 then 0 else |a i| / q i) * ∫ s in (0 : ℝ)..t, phi s := by
      intro i
      split_ifs with hqi
      · simp [hqi, hd0]
      · have hstep1 : |∫ s in (0 : ℝ)..t, a i * d (q i * s)| ≤
            |a i| * ∫ s in (0 : ℝ)..t, phi (q i * s) := by
          calc |∫ s in (0 : ℝ)..t, a i * d (q i * s)|
              = ‖∫ s in (0 : ℝ)..t, a i * d (q i * s)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ s in (0 : ℝ)..t, ‖a i * d (q i * s)‖ :=
                intervalIntegral.norm_integral_le_integral_norm ht.1
            _ = ∫ s in (0 : ℝ)..t, |a i| * phi (q i * s) := by
                refine intervalIntegral.integral_congr fun s _ ↦ ?_
                simp [phi, Real.norm_eq_abs]
            _ = |a i| * ∫ s in (0 : ℝ)..t, phi (q i * s) :=
                intervalIntegral.integral_const_mul _ _
        have hsub_int : ∫ s in (0 : ℝ)..t, phi (q i * s) =
            (q i)⁻¹ * ∫ u in (0 : ℝ)..(q i * t), phi u := by
          have := intervalIntegral.integral_comp_mul_left (a := 0) (b := t) phi hqi
          simpa only [mul_zero, smul_eq_mul] using this
        have hmono : ∫ u in (0 : ℝ)..(q i * t), phi u ≤ ∫ u in (0 : ℝ)..t, phi u := by
          have hqt0 : 0 ≤ q i * t := mul_nonneg (hq i).1 ht.1
          have hqt_le : q i * t ≤ t := mul_le_of_le_one_left ht.1 (hq i).2
          have hint_qt : IntervalIntegrable phi volume 0 (q i * t) :=
            hint_phi.mono_set
              (by rw [uIcc_of_le hqt0, uIcc_of_le ht.1]; exact Icc_subset_Icc_right hqt_le)
          have hint_tail : IntervalIntegrable phi volume (q i * t) t :=
            hint_phi.mono_set
              (by rw [uIcc_of_le hqt_le, uIcc_of_le ht.1]; exact Icc_subset_Icc_left hqt0)
          have hnonneg : 0 ≤ ∫ u in (q i * t)..t, phi u :=
            intervalIntegral.integral_nonneg hqt_le fun _ _ ↦ abs_nonneg _
          linarith [intervalIntegral.integral_add_adjacent_intervals hint_qt hint_tail]
        calc |∫ s in (0 : ℝ)..t, a i * d (q i * s)|
            ≤ |a i| * ((q i)⁻¹ * ∫ u in (0 : ℝ)..(q i * t), phi u) := by
              rw [← hsub_int]; exact hstep1
          _ ≤ |a i| * ((q i)⁻¹ * ∫ u in (0 : ℝ)..t, phi u) := by
              gcongr
              exact inv_nonneg.mpr (hq i).1
          _ = (|a i| / q i) * ∫ u in (0 : ℝ)..t, phi u := by
              rw [div_eq_mul_inv]; ring
    calc phi t = |∑ i : Fin (n + 1), ∫ s in (0 : ℝ)..t, a i * d (q i * s)| := by
          dsimp only [phi]
          rw [← hftc, hsum_int]
      _ ≤ ∑ i : Fin (n + 1), |∫ s in (0 : ℝ)..t, a i * d (q i * s)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (n + 1), (if q i = 0 then 0 else |a i| / q i) * ∫ s in (0 : ℝ)..t, phi s :=
          Finset.sum_le_sum fun i _ ↦ hbound_i i
      _ = 0 + K * ∫ s in (0 : ℝ)..t, phi s := by
          rw [← Finset.sum_mul, zero_add]
  have hle := TauCeti.le_mul_exp_of_le_add_mul_integral hphi_cont hK hgron
  intro x hx
  have hzero : |y x - specialRReal a q x| ≤ 0 := by simpa [phi, d] using hle x hx
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

/-- Global uniqueness on `ℝ` of solutions to the linear multiple-proportional-delay IVP. -/
theorem specialRReal_unique {n : ℕ} {a q : Fin (n + 1) → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    {y : ℝ → ℝ} (hy0 : y 0 = 1)
    (hy : ∀ x : ℝ, HasDerivAt y (∑ i : Fin (n + 1), a i * y (q i * x)) x) :
    ∀ x : ℝ, y x = specialRReal a q x := by
  intro x
  rcases le_total 0 x with hx | hx
  · exact specialRReal_unique_on_Icc hq hy0
      (fun t _ ↦ (hy t).hasDerivWithinAt) x ⟨hx, le_rfl⟩
  · set z : ℝ → ℝ := fun t ↦ y (-t)
    have hz0 : z 0 = 1 := by simp [z, hy0]
    have hz : ∀ t ∈ Set.Icc 0 (-x),
        HasDerivWithinAt z (∑ i : Fin (n + 1), (-a i) * z (q i * t)) (Set.Icc 0 (-x)) t := by
      intro t _
      have hcomp := (hy (-t)).comp t (hasDerivAt_neg t)
      have heq : (∑ i : Fin (n + 1), a i * y (q i * -t)) * (-1) =
          ∑ i : Fin (n + 1), (-a i) * z (q i * t) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [z, mul_neg]
        ring
      rw [heq] at hcomp
      exact hcomp.hasDerivWithinAt
    have hzx := specialRReal_unique_on_Icc (a := -a) hq hz0 hz (-x) ⟨neg_nonneg.mpr hx, le_rfl⟩
    simpa [z, specialRReal_neg] using hzx

end LinearDDEAndSuccessiveApprox

section ErrataAndPolar

private lemma specialR_n1_imag_re_bounds {s : ℝ} (hs : s ^ 2 = 1 / 4) :
    55 / 96 ≤ (specialR (Complex.ofReal ∘ (![1, 1] : Fin 2 → ℝ))
      (Complex.ofReal ∘ (![1, 1 / 2] : Fin 2 → ℝ)) ((s : ℂ) * I)).re ∧
    (specialR (Complex.ofReal ∘ (![1, 1] : Fin 2 → ℝ))
      (Complex.ofReal ∘ (![1, 1 / 2] : Fin 2 → ℝ)) ((s : ℂ) * I)).re ≤ 65 / 96 := by
  let a₀ : Fin 2 → ℝ := ![1, 1]
  let q₀ : Fin 2 → ℝ := ![1, 1 / 2]
  have hq01 : ∀ i : Fin 2, 0 ≤ q₀ i ∧ q₀ i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [q₀]
  have ha0 : ∀ i : Fin 2, 0 ≤ a₀ i := fun i ↦ by fin_cases i <;> norm_num [a₀]
  have hqC : ∀ i : Fin 2, ‖(Complex.ofReal ∘ q₀) i‖ ≤ 1 := fun i ↦ by
    fin_cases i <;> norm_num [q₀]
  have hsum_a : ∑ i : Fin 2, a₀ i = 2 := by norm_num [Fin.sum_univ_two, a₀]
  have hs_abs : |s| = 1 / 2 := by
    have hmul : (s - 1 / 2) * (s + 1 / 2) = 0 := by linear_combination hs
    rcases mul_eq_zero.mp hmul with h | h <;>
      [rw [sub_eq_zero.mp h]; rw [add_eq_zero_iff_eq_neg.mp h]] <;> norm_num
  let t : ℕ → ℂ := fun m ↦
    rCoeff (Complex.ofReal ∘ a₀) (Complex.ofReal ∘ q₀) m / (m ! : ℂ) * ((s : ℂ) * I) ^ m
  have hre : HasSum (fun m ↦ (t m).re)
      (specialR (Complex.ofReal ∘ a₀) (Complex.ofReal ∘ q₀) ((s : ℂ) * I)).re :=
    Complex.reCLM.hasSum (hasSum_specialR (a := Complex.ofReal ∘ a₀) hqC ((s : ℂ) * I))
  have hsplit := hre.summable.sum_add_tsum_nat_add 4
  rw [hre.tsum_eq] at hsplit
  have hhead : (∑ m ∈ Finset.range 4, (t m).re) = 5 / 8 := by
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    have hI3 : I ^ 3 = -I := by simp [pow_succ]
    have ht0 : (t 0).re = 1 := by simp [t]
    have ht1 : (t 1).re = 0 := by
      simp [t, rCoeff_one, Fin.sum_univ_two, a₀]
    have ht2 : (t 2).re = -3 / 8 := by
      have hrc2 : rCoeff (Complex.ofReal ∘ a₀) (Complex.ofReal ∘ q₀) 2 = (3 : ℂ) := by
        simp [rCoeff, Finset.prod_range_succ, Fin.sum_univ_two, a₀, q₀]
        norm_num
      have ht2_eq : t 2 = (((-3 / 2 * s ^ 2 : ℝ) : ℂ)) := by
        simp only [t, hrc2, mul_pow, hI2]
        push_cast
        ring
      rw [ht2_eq, Complex.ofReal_re, hs]
      norm_num
    have ht3 : (t 3).re = 0 := by
      have hrc3 : rCoeff (Complex.ofReal ∘ a₀) (Complex.ofReal ∘ q₀) 3 = ((15 / 4 : ℝ) : ℂ) := by
        simp [rCoeff, Finset.prod_range_succ, Fin.sum_univ_two, a₀, q₀]
        norm_num
      have ht3_eq : t 3 = (((-5 / 8 * s ^ 3 : ℝ) : ℂ)) * I := by
        simp only [t, hrc3, mul_pow, hI3]
        push_cast
        ring
      simp only [ht3_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [ht0, ht1, ht2, ht3]
    norm_num
  have hexp1 : HasSum (fun m : ℕ ↦ (1 : ℝ) ^ m / (m ! : ℝ)) (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp 1
  have htail_exp : ∑' k : ℕ, (1 : ℝ) / ((k + 4)! : ℝ) ≤ 5 / 96 := by
    have hsp := hexp1.summable.sum_add_tsum_nat_add 4
    rw [hexp1.tsum_eq] at hsp
    have hbd := Real.exp_bound' (x := 1) zero_le_one le_rfl (by norm_num : 0 < 4)
    have hsum4 : (∑ m ∈ Finset.range 4, (1 : ℝ) ^ m / (m ! : ℝ)) = 8 / 3 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    have hrem : (1 : ℝ) ^ 4 * ((4 : ℕ) + 1) / (((4 : ℕ)!) * (4 : ℕ)) = 5 / 96 := by
      norm_num [Nat.factorial]
    have hcongr : (∑' k : ℕ, (1 : ℝ) / ((k + 4)! : ℝ)) =
        ∑' k : ℕ, (1 : ℝ) ^ (k + 4) / ((k + 4)! : ℝ) := by
      refine tsum_congr fun k ↦ by simp
    rw [hcongr]
    linarith
  have htail_bound : ∀ k : ℕ, |(t (k + 4)).re| ≤ (1 : ℝ) / ((k + 4)! : ℝ) := by
    intro k
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [show t (k + 4) =
        ((rCoeff a₀ q₀ (k + 4) : ℝ) : ℂ) / ((k + 4)! : ℂ) * ((s : ℂ) * I) ^ (k + 4) by
      simp [t, ← ofReal_rCoeff]]
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_natCast, norm_pow, norm_mul,
      Complex.norm_real, Complex.norm_I, mul_one]
    simp only [Real.norm_eq_abs, hs_abs,
      abs_of_nonneg (rCoeff_nonneg ha0 (fun i ↦ (hq01 i).1) (k + 4))]
    have hrc_le : rCoeff a₀ q₀ (k + 4) ≤ 2 ^ (k + 4) := by
      simpa [hsum_a] using rCoeff_le_sum_pow ha0 hq01 (k + 4)
    calc rCoeff a₀ q₀ (k + 4) / ((k + 4)! : ℝ) * (1 / 2 : ℝ) ^ (k + 4)
        ≤ 2 ^ (k + 4) / ((k + 4)! : ℝ) * (1 / 2 : ℝ) ^ (k + 4) := by gcongr
      _ = (1 : ℝ) / ((k + 4)! : ℝ) := by
          rw [div_mul_eq_mul_div, ← mul_pow]; norm_num
  have hsum_t_tail : Summable fun k : ℕ ↦ (t (k + 4)).re :=
    (summable_nat_add_iff 4).mpr hre.summable
  have hsum_inv_tail : Summable fun k : ℕ ↦ (1 : ℝ) / ((k + 4)! : ℝ) := by
    simpa using (summable_nat_add_iff 4).mpr hexp1.summable
  have hupper : ∑' k : ℕ, (t (k + 4)).re ≤ 5 / 96 :=
    (hsum_t_tail.tsum_le_tsum (fun k ↦ (abs_le.mp (htail_bound k)).2) hsum_inv_tail).trans
      htail_exp
  have hlower : -(5 / 96) ≤ ∑' k : ℕ, (t (k + 4)).re := by
    have hneg := hsum_inv_tail.neg.tsum_le_tsum (fun k ↦ (abs_le.mp (htail_bound k)).1) hsum_t_tail
    rw [tsum_neg] at hneg
    linarith
  rw [hhead] at hsplit
  constructor <;> linarith

/-- Delayed (`n = 1`) counterexample showing the `(-ix)^r` Taylor expansion around `iy` fails for
`\mathcal{R}`. -/
theorem not_note_addition_neg_I_formula :
    specialR (![1, 1] : Fin 2 → ℂ) ![1, (1 / 2 : ℂ)] ((1 / 2 : ℝ) + I * (0 : ℝ)) ≠
      ∑' r : ℕ, ((-I * (1 / 2 : ℝ)) ^ r / (r ! : ℂ)) *
        iteratedDeriv r (specialR (![1, 1] : Fin 2 → ℂ) ![1, (1 / 2 : ℂ)]) (I * (0 : ℝ)) := by
  let a₀ : Fin 2 → ℝ := ![1, 1]
  let q₀ : Fin 2 → ℝ := ![1, 1 / 2]
  have haC : Complex.ofReal ∘ a₀ = (![1, 1] : Fin 2 → ℂ) := by
    ext i; fin_cases i <;> simp [a₀]
  have hqC : Complex.ofReal ∘ q₀ = (![1, (1 / 2 : ℂ)] : Fin 2 → ℂ) := by
    ext i; fin_cases i <;> simp [q₀]
  have hq : ∀ i : Fin 2, ‖(![1, (1 / 2 : ℂ)] : Fin 2 → ℂ) i‖ ≤ 1 := fun i ↦ by
    fin_cases i <;> norm_num
  have hq_abs : ∀ i : Fin 2, |q₀ i| ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [q₀]
  have hq01 : ∀ i : Fin 2, 0 ≤ q₀ i ∧ q₀ i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [q₀]
  have ha0 : ∀ i : Fin 2, 0 ≤ a₀ i := fun i ↦ by fin_cases i <;> norm_num [a₀]
  have hrhs_eq :
      (∑' r : ℕ, ((-I * (1 / 2 : ℝ)) ^ r / (r ! : ℂ)) *
        iteratedDeriv r (specialR (![1, 1] : Fin 2 → ℂ) ![1, (1 / 2 : ℂ)]) (I * (0 : ℝ))) =
      specialR (Complex.ofReal ∘ a₀) (Complex.ofReal ∘ q₀) (((-1 / 2 : ℝ) : ℂ) * I) := by
    have hadd := (hasSum_specialR_add (a := ![1, 1]) hq (-I * (1 / 2 : ℝ)) (I * (0 : ℝ))).tsum_eq
    rw [hadd, haC, hqC]
    congr 1
    push_cast
    ring
  have hrhs_le :
      (∑' r : ℕ, ((-I * (1 / 2 : ℝ)) ^ r / (r ! : ℂ)) *
        iteratedDeriv r (specialR (![1, 1] : Fin 2 → ℂ) ![1, (1 / 2 : ℂ)]) (I * (0 : ℝ))).re ≤
      65 / 96 := by
    rw [hrhs_eq]
    exact (specialR_n1_imag_re_bounds (s := -1 / 2) (by norm_num)).2
  have hlhs_eq :
      (specialR (![1, 1] : Fin 2 → ℂ) ![1, (1 / 2 : ℂ)] ((1 / 2 : ℝ) + I * (0 : ℝ))).re =
      specialRReal a₀ q₀ (1 / 2) := by
    rw [← haC, ← hqC, show ((1 / 2 : ℝ) + I * (0 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp,
      ← ofReal_specialRReal a₀ q₀ (1 / 2), Complex.ofReal_re]
  have hlhs_ge :
      2 ≤ (specialR (![1, 1] : Fin 2 → ℂ) ![1, (1 / 2 : ℂ)] ((1 / 2 : ℝ) + I * (0 : ℝ))).re := by
    rw [hlhs_eq, specialRReal_def]
    have hsumR := (hasSum_specialRReal (a := a₀) hq_abs (1 / 2)).summable
    have hle := hsumR.sum_le_tsum (Finset.range 2) fun m _ ↦
      mul_nonneg (div_nonneg (rCoeff_nonneg ha0 (fun i ↦ (hq01 i).1) m) (Nat.cast_nonneg _))
        (pow_nonneg (by norm_num) m)
    have h2 : (∑ m ∈ Finset.range 2, rCoeff a₀ q₀ m / (m ! : ℝ) * (1 / 2 : ℝ) ^ m) = 2 := by
      simp [Finset.sum_range_succ, rCoeff, Fin.sum_univ_two, a₀, q₀]
      norm_num
    linarith
  intro heq
  have hre := congrArg Complex.re heq
  linarith

/-- Repaired complex addition theorem for `z = x + I * y`. -/
theorem hasSum_specialR_re_add_im_mul_I {n : ℕ} {a q : Fin (n + 1) → ℂ} (hq : ∀ i, ‖q i‖ ≤ 1)
    (x y : ℝ) :
    HasSum (fun r : ℕ ↦ (x : ℂ) ^ r / (r ! : ℂ) * iteratedDeriv r (specialR a q) (I * y))
      (specialR a q (x + I * y)) :=
  hasSum_specialR_add hq (x : ℂ) (I * y)

/-- Delayed (`n = 1`) counterexample showing the polar real-part expansion without factor `m` fails
for `\mathcal{R}`. -/
theorem not_thm_6_4_missing_mul_m :
    (specialR (Complex.ofReal ∘ (![1, 1] : Fin 2 → ℝ))
      (Complex.ofReal ∘ (![1, 1 / 2] : Fin 2 → ℝ))
      ((1 / 2 : ℝ) * Complex.exp (I * ((Real.pi / 2 : ℝ) : ℂ)))).re ≠
      ∑' m : ℕ, (1 / 2 : ℝ) ^ m * Real.cos (Real.pi / 2) / (m ! : ℝ) *
        rCoeff (![1, 1] : Fin 2 → ℝ) ![1, 1 / 2] m := by
  have hrhs : (∑' m : ℕ, (1 / 2 : ℝ) ^ m * Real.cos (Real.pi / 2) / (m ! : ℝ) *
      rCoeff (![1, 1] : Fin 2 → ℝ) ![1, 1 / 2] m) = 0 := by
    simp [Real.cos_pi_div_two]
  have harg : ((1 / 2 : ℝ) : ℂ) * Complex.exp (I * ((Real.pi / 2 : ℝ) : ℂ)) =
      ((1 / 2 : ℝ) : ℂ) * I := by
    rw [mul_comm I, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hge :
      55 / 96 ≤ (specialR (Complex.ofReal ∘ (![1, 1] : Fin 2 → ℝ))
        (Complex.ofReal ∘ (![1, 1 / 2] : Fin 2 → ℝ))
        ((1 / 2 : ℝ) * Complex.exp (I * ((Real.pi / 2 : ℝ) : ℂ)))).re := by
    rw [harg]
    exact (specialR_n1_imag_re_bounds (s := 1 / 2) (by norm_num)).1
  rw [hrhs]
  linarith

private theorem specialR_polar_term_eq {n : ℕ} (a q : Fin (n + 1) → ℝ) (r θ : ℝ) (m : ℕ) :
    rCoeff (Complex.ofReal ∘ a) (Complex.ofReal ∘ q) m / (m ! : ℂ) *
        ((r : ℂ) * Complex.exp (I * (θ : ℂ))) ^ m =
      ((r ^ m * Real.cos (m * θ) / (m ! : ℝ) * rCoeff a q m : ℝ) : ℂ) +
        ((r ^ m * Real.sin (m * θ) / (m ! : ℝ) * rCoeff a q m : ℝ) : ℂ) * I := by
  rw [← ofReal_rCoeff, mul_pow, ← Complex.exp_nat_mul]
  have hexp : Complex.exp ((m : ℂ) * (I * (θ : ℂ))) =
      (Real.cos (m * θ) : ℂ) + (Real.sin (m * θ) : ℂ) * I := by
    rw [show (m : ℂ) * (I * (θ : ℂ)) = ((m * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp]
  push_cast
  ring

/-- Repaired real part of the polar expansion for real parameters `a, q`. -/
theorem hasSum_specialR_polar_re {n : ℕ} {a q : Fin (n + 1) → ℝ} (hq : ∀ i, |q i| ≤ 1)
    (r θ : ℝ) :
    HasSum (fun m : ℕ ↦ r ^ m * Real.cos (m * θ) / (m ! : ℝ) * rCoeff a q m)
      (specialR (Complex.ofReal ∘ a) (Complex.ofReal ∘ q)
        ((r : ℂ) * Complex.exp (I * (θ : ℂ)))).re := by
  have hqC : ∀ i, ‖(Complex.ofReal ∘ q) i‖ ≤ 1 := fun i ↦ by simpa using hq i
  have hsum := Complex.reCLM.hasSum
    (hasSum_specialR (a := Complex.ofReal ∘ a) hqC ((r : ℂ) * Complex.exp (I * (θ : ℂ))))
  refine hsum.congr_fun fun m ↦ ?_
  rw [specialR_polar_term_eq, Complex.reCLM_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

/-- Repaired imaginary part of the polar expansion for real parameters `a, q`. -/
theorem hasSum_specialR_polar_im {n : ℕ} {a q : Fin (n + 1) → ℝ} (hq : ∀ i, |q i| ≤ 1)
    (r θ : ℝ) :
    HasSum (fun m : ℕ ↦ r ^ m * Real.sin (m * θ) / (m ! : ℝ) * rCoeff a q m)
      (specialR (Complex.ofReal ∘ a) (Complex.ofReal ∘ q)
        ((r : ℂ) * Complex.exp (I * (θ : ℂ)))).im := by
  have hqC : ∀ i, ‖(Complex.ofReal ∘ q) i‖ ≤ 1 := fun i ↦ by simpa using hq i
  have hsum := Complex.imCLM.hasSum
    (hasSum_specialR (a := Complex.ofReal ∘ a) hqC ((r : ℂ) * Complex.exp (I * (θ : ℂ))))
  refine hsum.congr_fun fun m ↦ ?_
  rw [specialR_polar_term_eq, Complex.imCLM_apply]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

/-- Repaired polar decomposition `R(a; q; r e^{iθ}) = R_c + i R_s` for real parameters `a, q`. -/
theorem specialR_polar_eq {n : ℕ} {a q : Fin (n + 1) → ℝ} (hq : ∀ i, |q i| ≤ 1) (r θ : ℝ) :
    specialR (Complex.ofReal ∘ a) (Complex.ofReal ∘ q) ((r : ℂ) * Complex.exp (I * (θ : ℂ))) =
      ((∑' m : ℕ, r ^ m * Real.cos (m * θ) / (m ! : ℝ) * rCoeff a q m : ℝ) : ℂ) +
        I * ((∑' m : ℕ, r ^ m * Real.sin (m * θ) / (m ! : ℝ) * rCoeff a q m : ℝ) : ℂ) := by
  rw [(hasSum_specialR_polar_re (a := a) hq r θ).tsum_eq,
    (hasSum_specialR_polar_im (a := a) hq r θ).tsum_eq]
  calc specialR (Complex.ofReal ∘ a) (Complex.ofReal ∘ q) ((r : ℂ) * Complex.exp (I * (θ : ℂ)))
      = ((specialR (Complex.ofReal ∘ a) (Complex.ofReal ∘ q)
          ((r : ℂ) * Complex.exp (I * (θ : ℂ)))).re : ℂ) +
        ((specialR (Complex.ofReal ∘ a) (Complex.ofReal ∘ q)
          ((r : ℂ) * Complex.exp (I * (θ : ℂ)))).im : ℂ) * I := (Complex.re_add_im _).symm
    _ = _ := by ring

end ErrataAndPolar

section SandwichBoundsAndWitness

/-- Exponential sandwich inequality for `\mathcal{R}(\bar a; \bar q; x)` under nonnegative
coefficients `0 ≤ a_i`, delays `0 ≤ q_i ≤ 1` with `q_0 = 1`, and `0 ≤ x`. -/
theorem specialRReal_bounds {n : ℕ} {a q : Fin (n + 1) → ℝ} (hq0 : q 0 = 1)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (ha : ∀ i, 0 ≤ a i) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (a 0 * x) ≤ specialRReal a q x ∧
      specialRReal a q x ≤ Real.exp ((∑ i : Fin (n + 1), a i) * x) := by
  have hqabs : ∀ i, |q i| ≤ 1 := abs_le_one_of_zero_le_le_one hq
  have hsum_R := (hasSum_specialRReal (a := a) hqabs x).summable
  have hsum_lo : HasSum (fun m : ℕ ↦ (a 0 * x) ^ m / (m ! : ℝ)) (Real.exp (a 0 * x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (a 0 * x)
  have hsum_hi :
      HasSum (fun m : ℕ ↦ ((∑ i : Fin (n + 1), a i) * x) ^ m / (m ! : ℝ))
        (Real.exp ((∑ i : Fin (n + 1), a i) * x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ((∑ i : Fin (n + 1), a i) * x)
  refine ⟨?_, ?_⟩
  · rw [← hsum_lo.tsum_eq, specialRReal_def]
    refine hsum_lo.summable.tsum_le_tsum (fun m ↦ ?_) hsum_R
    have hxpow : 0 ≤ x ^ m / (m ! : ℝ) := div_nonneg (pow_nonneg hx m) (Nat.cast_nonneg _)
    calc (a 0 * x) ^ m / (m ! : ℝ)
        = a 0 ^ m * (x ^ m / (m ! : ℝ)) := by rw [mul_pow]; ring
      _ ≤ rCoeff a q m * (x ^ m / (m ! : ℝ)) :=
          mul_le_mul_of_nonneg_right (pow_le_rCoeff ha hq0 (fun i ↦ (hq i).1) m) hxpow
      _ = rCoeff a q m / (m ! : ℝ) * x ^ m := by ring
  · rw [← hsum_hi.tsum_eq, specialRReal_def]
    refine hsum_R.tsum_le_tsum (fun m ↦ ?_) hsum_hi.summable
    have hxpow : 0 ≤ x ^ m / (m ! : ℝ) := div_nonneg (pow_nonneg hx m) (Nat.cast_nonneg _)
    calc rCoeff a q m / (m ! : ℝ) * x ^ m
        = rCoeff a q m * (x ^ m / (m ! : ℝ)) := by ring
      _ ≤ (∑ i : Fin (n + 1), a i) ^ m * (x ^ m / (m ! : ℝ)) :=
          mul_le_mul_of_nonneg_right (rCoeff_le_sum_pow ha hq m) hxpow
      _ = ((∑ i : Fin (n + 1), a i) * x) ^ m / (m ! : ℝ) := by rw [mul_pow]; ring

/-- Concrete `n = 1` witness with `a = ![1, 1]` and `q = ![1, 1/2]`: solves
`y'(x) = y(x) + y(x/2)` with `y(0) = 1` and strictly lies inside the exponential sandwich at
`x = 1`. -/
theorem witness_n1_dde_and_bounds :
    let a : Fin 2 → ℝ := ![1, 1]
    let q : Fin 2 → ℝ := ![1, 1 / 2]
    let y : ℝ → ℝ := specialRReal a q
    y 0 = 1 ∧
      (∀ x : ℝ, HasDerivAt y (y x + y (x / 2)) x) ∧
      (∀ x : ℝ, 0 ≤ x → Real.exp x ≤ y x ∧ y x ≤ Real.exp (2 * x)) ∧
      Real.exp 1 < y 1 ∧ y 1 < Real.exp 2 := by
  intro a q y
  have hq0 : q 0 = 1 := rfl
  have hq : ∀ i : Fin 2, 0 ≤ q i ∧ q i ≤ 1 := by
    intro i
    fin_cases i <;> norm_num [q]
  have hqabs : ∀ i : Fin 2, |q i| ≤ 1 := abs_le_one_of_zero_le_le_one hq
  have ha : ∀ i : Fin 2, 0 ≤ a i := by
    intro i
    fin_cases i <;> norm_num [a]
  have hsum_a : ∑ i : Fin 2, a i = 2 := by norm_num [Fin.sum_univ_two, a]
  have hsum_y : Summable fun m : ℕ ↦ rCoeff a q m / (m ! : ℝ) * (1 : ℝ) ^ m :=
    (hasSum_specialRReal (a := a) hqabs 1).summable
  have hsum_lo : HasSum (fun m : ℕ ↦ (1 : ℝ) ^ m / (m ! : ℝ)) (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp 1
  have hsum_hi : HasSum (fun m : ℕ ↦ (2 : ℝ) ^ m / (m ! : ℝ)) (Real.exp 2) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp 2
  refine ⟨specialRReal_zero a q, fun x ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩
  · simpa [y, a, q, Fin.sum_univ_two, div_eq_inv_mul] using
      hasDerivAt_specialRReal (a := a) hqabs x
  · simpa [y, a, hsum_a] using specialRReal_bounds hq0 hq ha hx
  · rw [← hsum_lo.tsum_eq, show y 1 = ∑' m : ℕ, rCoeff a q m / (m ! : ℝ) * (1 : ℝ) ^ m from rfl]
    refine hsum_lo.summable.tsum_lt_tsum (i := 1) (fun m ↦ ?_) ?_ hsum_y
    · simpa [a, one_pow, mul_one] using
        div_le_div_of_nonneg_right (pow_le_rCoeff ha hq0 (fun i ↦ (hq i).1) m) (by positivity)
    · simp [a, q, rCoeff, Fin.sum_univ_two]
  · rw [← hsum_hi.tsum_eq, show y 1 = ∑' m : ℕ, rCoeff a q m / (m ! : ℝ) * (1 : ℝ) ^ m from rfl]
    refine hsum_y.tsum_lt_tsum (i := 2) (fun m ↦ ?_) ?_ hsum_hi.summable
    · simpa [hsum_a, one_pow, mul_one] using
        div_le_div_of_nonneg_right (rCoeff_le_sum_pow ha hq m) (by positivity)
    · simp [a, q, rCoeff, Finset.prod_range_succ, Fin.sum_univ_two]
      norm_num

end SandwichBoundsAndWitness

end Papers.arxiv_1902_03405
