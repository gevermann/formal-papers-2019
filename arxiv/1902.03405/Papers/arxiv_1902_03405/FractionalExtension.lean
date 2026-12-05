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

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_1902_03405.Preliminaries
public import Papers.arxiv_1902_03405.SpecialFunction

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Fractional Multiple-Delay Special Function and Mittag--Leffler Bounds

Formalizes the fractional-order generalization of the multiple-proportional-delay special
function $\mathcal{R}_\alpha(\bar a; \bar q; x)$, its global convergence and uniform convergence
on compact intervals, its membership in $C_{-1}^1$, exact verification that it solves the Caputo
fractional multiple-proportional-delay differential equation on $(0, \infty)$ with initial value
$1$ and satisfies the corresponding Caputo--Volterra integral identity, its Mittag--Leffler
sandwich inequality, and an explicit $n = 1, \alpha = 1/2$ witness.

## Main declarations

* `Papers.arxiv_1902_03405.rFracCoeff`: fractional generalized coefficient product
  $(\bar a; \bar q)_{\alpha, m} = \prod_{j=0}^{m-1} \sum_{i=0}^n a_i q_i^{\alpha j}$, with
  unfolding, recurrence, order-1 reduction to `rCoeff`, nonnegativity, and upper/lower bounds.
* `Papers.arxiv_1902_03405.specialRFrac`: fractional multiple-proportional-delay special
  function $\mathcal{R}_\alpha(\bar a; \bar q; x)$, with origin evaluation, order-1 reduction to
  `specialRReal`, and one-term Mittag--Leffler reduction.
* `Papers.arxiv_1902_03405.summable_norm_specialRFrac_term`,
  `Papers.arxiv_1902_03405.hasSum_specialRFrac`,
  `Papers.arxiv_1902_03405.tendstoUniformlyOn_specialRFrac`,
  `Papers.arxiv_1902_03405.tendstoUniformlyOn_specialRFrac_Icc`: global absolute convergence on
  $\mathbb{R}$ and uniform convergence on compact intervals.
* `Papers.arxiv_1902_03405.specialRFracAux`,
  `Papers.arxiv_1902_03405.hasFPowerSeriesOnBall_specialRFracAux`,
  `Papers.arxiv_1902_03405.specialRFrac_eq_aux_rpow`,
  `Papers.arxiv_1902_03405.continuousOn_specialRFrac_Ici`,
  `Papers.arxiv_1902_03405.differentiableOn_specialRFrac_Ioi`,
  `Papers.arxiv_1902_03405.memWeightedSpaceDeriv_specialRFrac`: entire power-series profile,
  regularity on $[0, \infty)$ and $(0, \infty)$, and $C_{-1}^1$ membership.
* `Papers.arxiv_1902_03405.caputoFracDeriv_specialRFrac_eq`,
  `Papers.arxiv_1902_03405.rlIntegral_caputoFracDeriv_specialRFrac`,
  `Papers.arxiv_1902_03405.specialRFrac_eq_one_add_rlIntegral`: exact Caputo fractional DDE
  solution verification and Caputo--Volterra inversion on $[0, \infty)$.
* `Papers.arxiv_1902_03405.specialRFrac_bounds`,
  `Papers.arxiv_1902_03405.witness_n1_half_fractional_dde_and_bounds`: Mittag--Leffler sandwich
  inequality and non-degenerate $n = 1, \alpha = 1/2$ witness.

## Source correspondence

Formalizes Section 7 (, `main.tex:380-405`) of
`main.tex` (under standard Lean axioms):
* Eq. `7.1.3` (`main.tex:387-392`): `rFracCoeff`, `specialRFrac`.
* Theorem 7.1 (`main.tex:393-395`): `summable_norm_specialRFrac_term`, `hasSum_specialRFrac`,
  `tendstoUniformlyOn_specialRFrac`, `tendstoUniformlyOn_specialRFrac_Icc`.
* Eq. `7.1.1` (`main.tex:381-387`): `specialRFracAux`, `memWeightedSpaceDeriv_specialRFrac`,
  `caputoFracDeriv_specialRFrac_eq`, `rlIntegral_caputoFracDeriv_specialRFrac`.
* Theorem 7.2 (`main.tex:397-404`): `specialRFrac_bounds`,
  `witness_n1_half_fractional_dde_and_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1902_03405

open Filter Finset MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Nat Topology

/-! ### Section 1: Fractional Generalized Coefficients -/

section FractionalCoefficients

/-- Fractional generalized coefficient product
$(\bar a; \bar q)_{\alpha, m} = \prod_{j=0}^{m-1} \sum_{i=0}^n a_i q_i^{\alpha j}$. -/
noncomputable def rFracCoeff {n : ℕ} (a q : Fin (n + 1) → ℝ) (α : ℝ) (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range m, ∑ i : Fin (n + 1), a i * (q i) ^ (α * j)

/-- Definitional unfolding of `rFracCoeff`. -/
theorem rFracCoeff_def {n : ℕ} (a q : Fin (n + 1) → ℝ) (α : ℝ) (m : ℕ) :
    rFracCoeff a q α m = ∏ j ∈ Finset.range m, ∑ i : Fin (n + 1), a i * (q i) ^ (α * j) :=
  rfl

/-- Base coefficient $(\bar a; \bar q)_{\alpha, 0} = 1$. -/
@[simp]
theorem rFracCoeff_zero {n : ℕ} (a q : Fin (n + 1) → ℝ) (α : ℝ) : rFracCoeff a q α 0 = 1 := by
  simp [rFracCoeff]

/-- Step recurrence for `rFracCoeff`:
$(\bar a; \bar q)_{\alpha, m + 1} =
(\bar a; \bar q)_{\alpha, m} \sum_{i=0}^n a_i q_i^{\alpha m}$. -/
theorem rFracCoeff_succ {n : ℕ} (a q : Fin (n + 1) → ℝ) (α : ℝ) (m : ℕ) :
    rFracCoeff a q α (m + 1) =
      rFracCoeff a q α m * ∑ i : Fin (n + 1), a i * (q i) ^ (α * m) := by
  simp [rFracCoeff, Finset.prod_range_succ]

/-- Degree-$1$ evaluation $(\bar a; \bar q)_{\alpha, 1} = \sum_{i=0}^n a_i$. -/
theorem rFracCoeff_one {n : ℕ} (a q : Fin (n + 1) → ℝ) (α : ℝ) :
    rFracCoeff a q α 1 = ∑ i : Fin (n + 1), a i := by
  simp [rFracCoeff]

/-- At order $\alpha = 1$, `rFracCoeff` reduces to `rCoeff`. -/
theorem rFracCoeff_one_order {n : ℕ} (a q : Fin (n + 1) → ℝ) (m : ℕ) :
    rFracCoeff a q 1 m = rCoeff a q m := by
  simp [rFracCoeff_def, rCoeff_def, Real.rpow_natCast]

/-- Sign inversion identity $(\bar {-a}; \bar q)_{\alpha, m} = (-1)^m (\bar a; \bar q)_{\alpha, m}$.
-/
theorem rFracCoeff_neg {n : ℕ} (a q : Fin (n + 1) → ℝ) (α : ℝ) (m : ℕ) :
    rFracCoeff (-a) q α m = (-1) ^ m * rFracCoeff a q α m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [rFracCoeff_succ, rFracCoeff_succ, ih]
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, pow_succ]
    ring

/-- Nonnegativity of `rFracCoeff` under nonnegative parameters `a` and `q`. -/
theorem rFracCoeff_nonneg {n : ℕ} {a q : Fin (n + 1) → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hq : ∀ i, 0 ≤ q i) (α : ℝ) (m : ℕ) : 0 ≤ rFracCoeff a q α m :=
  Finset.prod_nonneg fun _j _ ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (Real.rpow_nonneg (hq i) _)

/-- Upper bound $(\bar a; \bar q)_{\alpha, m} \le (\sum_{i=0}^n a_i)^m$ when $a_i \ge 0$,
$0 \le q_i \le 1$, and $\alpha \ge 0$. -/
theorem rFracCoeff_le_sum_pow {n : ℕ} {a q : Fin (n + 1) → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) {α : ℝ} (hα : 0 ≤ α) (m : ℕ) :
    rFracCoeff a q α m ≤ (∑ i : Fin (n + 1), a i) ^ m := by
  rw [rFracCoeff_def]
  calc ∏ j ∈ Finset.range m, ∑ i : Fin (n + 1), a i * (q i) ^ (α * j)
      ≤ ∏ _j ∈ Finset.range m, ∑ i : Fin (n + 1), a i := by
        refine Finset.prod_le_prod₀ (fun _j _ ↦ Finset.sum_nonneg fun i _ ↦
          mul_nonneg (ha i) (Real.rpow_nonneg (hq i).1 _)) fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_of_le_one_right (ha i)
          (Real.rpow_le_one (hq i).1 (hq i).2 (mul_nonneg hα (Nat.cast_nonneg j)))
    _ = (∑ i : Fin (n + 1), a i) ^ m := by simp

/-- Lower bound $a_0^m \le (\bar a; \bar q)_{\alpha, m}$ when $a_i \ge 0$, $q_0 = 1$, and
$q_i \ge 0$. -/
theorem pow_le_rFracCoeff {n : ℕ} {a q : Fin (n + 1) → ℝ} (ha : ∀ i, 0 ≤ a i) (hq0 : q 0 = 1)
    (hq : ∀ i, 0 ≤ q i) (α : ℝ) (m : ℕ) : a 0 ^ m ≤ rFracCoeff a q α m := by
  rw [rFracCoeff_def]
  calc a 0 ^ m = ∏ _j ∈ Finset.range m, a 0 := by simp
    _ ≤ ∏ j ∈ Finset.range m, ∑ i : Fin (n + 1), a i * (q i) ^ (α * j) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ ha 0) fun j _ ↦ ?_
        calc a 0 = a 0 * (q 0) ^ (α * j) := by simp [hq0]
          _ ≤ ∑ i : Fin (n + 1), a i * (q i) ^ (α * j) :=
              Finset.single_le_sum (fun i _ ↦ mul_nonneg (ha i) (Real.rpow_nonneg (hq i) _))
                (Finset.mem_univ 0)

/-- Absolute growth bound $|(\bar a; \bar q)_{\alpha, m}| \le (\sum_{i=0}^n |a_i|)^m$ under
$|q_i| \le 1$ and $\alpha \ge 0$. -/
theorem abs_rFracCoeff_le {n : ℕ} {a q : Fin (n + 1) → ℝ} (hq : ∀ i, |q i| ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (m : ℕ) :
    |rFracCoeff a q α m| ≤ (∑ i : Fin (n + 1), |a i|) ^ m := by
  rw [rFracCoeff_def, Finset.abs_prod]
  calc ∏ j ∈ Finset.range m, |∑ i : Fin (n + 1), a i * (q i) ^ (α * j)|
      ≤ ∏ _j ∈ Finset.range m, ∑ i : Fin (n + 1), |a i| := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul]
        have hqj : |(q i) ^ (α * j)| ≤ 1 :=
          (Real.abs_rpow_le_abs_rpow _ _).trans
            (Real.rpow_le_one (abs_nonneg _) (hq i) (mul_nonneg hα (Nat.cast_nonneg j)))
        exact mul_le_of_le_one_right (abs_nonneg (a i)) hqj
    _ = (∑ i : Fin (n + 1), |a i|) ^ m := by simp

end FractionalCoefficients

/-! ### Section 2: Fractional Special Function and Global Convergence -/

section FractionalSpecialFunction

/-- Fractional multiple-proportional-delay special function
$\mathcal{R}_\alpha(\bar a; \bar q; x) =
\sum_{m=0}^\infty \frac{x^{\alpha m}}{\Gamma(\alpha m + 1)} (\bar a; \bar q)_{\alpha, m}$. -/
noncomputable def specialRFrac {n : ℕ} (a q : Fin (n + 1) → ℝ) (α x : ℝ) : ℝ :=
  ∑' m : ℕ, x ^ (α * m) / Real.Gamma (α * m + 1) * rFracCoeff a q α m

/-- Definitional unfolding of `specialRFrac`. -/
theorem specialRFrac_def {n : ℕ} (a q : Fin (n + 1) → ℝ) (α x : ℝ) :
    specialRFrac a q α x = ∑' m : ℕ, x ^ (α * m) / Real.Gamma (α * m + 1) * rFracCoeff a q α m :=
  rfl

/-- Origin value $\mathcal{R}_\alpha(\bar a; \bar q; 0) = 1$ for $\alpha \neq 0$. -/
@[simp]
theorem specialRFrac_zero_right {n : ℕ} (a q : Fin (n + 1) → ℝ) {α : ℝ} (hα : α ≠ 0) :
    specialRFrac a q α 0 = 1 := by
  rw [specialRFrac_def, tsum_eq_single 0]
  · simp
  · intro m hm
    rw [Real.zero_rpow (mul_ne_zero hα (Nat.cast_ne_zero.mpr hm)), zero_div, zero_mul]

/-- At order $\alpha = 1$, `specialRFrac a q 1 x` agrees with `specialRReal a q x` on all of
$\mathbb{R}$. -/
theorem specialRFrac_one_order {n : ℕ} (a q : Fin (n + 1) → ℝ) (x : ℝ) :
    specialRFrac a q 1 x = specialRReal a q x := by
  rw [specialRFrac_def, specialRReal_def]
  refine tsum_congr fun m ↦ ?_
  rw [one_mul, Real.rpow_natCast, show (m : ℝ) + 1 = ((m : ℕ) : ℝ) + 1 by rfl,
    Real.Gamma_nat_eq_factorial, rFracCoeff_one_order]
  ring

private lemma abs_rpow_mul_natCast {α : ℝ} (hα : 0 < α) (x : ℝ) (m : ℕ) :
    |x| ^ (α * (m : ℝ)) = (|x| ^ α) ^ m := by
  rcases eq_or_lt_of_le (abs_nonneg x) with hx0 | hx_pos
  · rw [← hx0]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [Real.zero_rpow (mul_ne_zero hα.ne' (Nat.cast_ne_zero.mpr hm)), Real.zero_rpow hα.ne',
        zero_pow hm]
  · rw [Real.rpow_mul hx_pos.le, Real.rpow_natCast]

private lemma rpow_mul_natCast_of_nonneg {x : ℝ} (hx : 0 ≤ x) (α : ℝ) (m : ℕ) :
    x ^ (α * (m : ℝ)) = (x ^ α) ^ m := by
  rw [Real.rpow_mul hx, Real.rpow_natCast]

private lemma abs_le_one_of_zero_le_le_one {n : ℕ} {q : Fin (n + 1) → ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : ∀ i, |q i| ≤ 1 :=
  fun i ↦ abs_le.mpr ⟨by linarith [(hq i).1], (hq i).2⟩

private lemma zero_le_le_one_of_standing {n : ℕ} {q : Fin (n + 1) → ℝ} (hq0 : q 0 = 1)
    (hq : ∀ i ≠ 0, 0 < q i ∧ q i < 1) : ∀ i, 0 ≤ q i ∧ q i ≤ 1 := by
  intro i
  rcases eq_or_ne i 0 with rfl | hi
  · simp [hq0]
  · exact ⟨(hq i hi).1.le, (hq i hi).2.le⟩

/-- For a single delay-free term ($n = 0$, $q = ![1]$), $\mathcal{R}_\alpha$ reduces to the
Mittag--Leffler function $E_\alpha(a_0 x^\alpha)$ for $\alpha > 0$ and $x \ge 0$. -/
theorem specialRFrac_single_one (a : Fin 1 → ℝ) {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    specialRFrac a ![1] α x = Real.mittagLefflerOne α (a 0 * x ^ α) := by
  have hrc : ∀ m : ℕ, rFracCoeff a ![1] α m = a 0 ^ m := fun m ↦ by simp [rFracCoeff]
  rw [specialRFrac_def, ← (mittagLefflerOne_hasSum_paper hα (a 0 * x ^ α)).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [hrc m, rpow_mul_natCast_of_nonneg hx, mul_pow]
  ring

/-- Global norm-summability of the series defining $\mathcal{R}_\alpha(\bar a; \bar q; x)$ for
all $x \in \mathbb{R}$, when $\alpha > 0$ and $0 \le q_i \le 1$. -/
theorem summable_norm_specialRFrac_term {n : ℕ} {a q : Fin (n + 1) → ℝ} {α : ℝ} (hα : 0 < α)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (x : ℝ) :
    Summable fun m : ℕ ↦ ‖x ^ (α * m) / Real.Gamma (α * m + 1) * rFracCoeff a q α m‖ := by
  set C : ℝ := ∑ i : Fin (n + 1), |a i|
  have hqabs : ∀ i, |q i| ≤ 1 := abs_le_one_of_zero_le_le_one hq
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (mittagLefflerOne_hasSum_paper hα (C * |x| ^ α)).summable
  have hG : 0 < Real.Gamma (α * (m : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hG]
  have hx_le : |x ^ (α * (m : ℝ))| ≤ (|x| ^ α) ^ m := by
    rw [← abs_rpow_mul_natCast hα x m]
    exact Real.abs_rpow_le_abs_rpow _ _
  have hrc : |rFracCoeff a q α m| ≤ C ^ m := abs_rFracCoeff_le hqabs hα.le m
  calc |x ^ (α * (m : ℝ))| / Real.Gamma (α * m + 1) * |rFracCoeff a q α m|
      ≤ (|x| ^ α) ^ m / Real.Gamma (α * m + 1) * C ^ m := by gcongr
    _ = (C * |x| ^ α) ^ m / Real.Gamma (α * m + 1) := by rw [mul_pow]; ring

/-- Global convergence of the series defining $\mathcal{R}_\alpha(\bar a; \bar q; x)$ for all
$x \in \mathbb{R}$, when $\alpha > 0$ and $0 \le q_i \le 1$. -/
theorem hasSum_specialRFrac {n : ℕ} {a q : Fin (n + 1) → ℝ} {α : ℝ} (hα : 0 < α)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (x : ℝ) :
    HasSum (fun m : ℕ ↦ x ^ (α * m) / Real.Gamma (α * m + 1) * rFracCoeff a q α m)
      (specialRFrac a q α x) :=
  (summable_norm_specialRFrac_term hα hq x).of_norm.hasSum

/-- Standing-assumption specialization of `hasSum_specialRFrac` under $q_0 = 1$ and
$0 < q_i < 1$ ($i \neq 0$). -/
theorem hasSum_specialRFrac_of_standing {n : ℕ} {a q : Fin (n + 1) → ℝ} {α : ℝ} (hα : 0 < α)
    (hq0 : q 0 = 1) (hq : ∀ i ≠ 0, 0 < q i ∧ q i < 1) (x : ℝ) :
    HasSum (fun m : ℕ ↦ x ^ (α * m) / Real.Gamma (α * m + 1) * rFracCoeff a q α m)
      (specialRFrac a q α x) :=
  hasSum_specialRFrac hα (zero_le_le_one_of_standing hq0 hq) x

/-- Uniform convergence of the partial sums of $\mathcal{R}_\alpha(\bar a; \bar q; x)$ on any
compact subset $K \subseteq \mathbb{R}$, when $\alpha > 0$ and $0 \le q_i \le 1$. -/
theorem tendstoUniformlyOn_specialRFrac {n : ℕ} {a q : Fin (n + 1) → ℝ} {α : ℝ} (hα : 0 < α)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun N x ↦ ∑ m ∈ Finset.range N,
        x ^ (α * m) / Real.Gamma (α * m + 1) * rFracCoeff a q α m)
      (specialRFrac a q α) atTop K := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
  set R' : ℝ := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  set C : ℝ := ∑ i : Fin (n + 1), |a i|
  have hqabs : ∀ i, |q i| ≤ 1 := abs_le_one_of_zero_le_le_one hq
  have hu : Summable fun m : ℕ ↦ (C * R' ^ α) ^ m / Real.Gamma (α * m + 1) :=
    (mittagLefflerOne_hasSum_paper hα (C * R' ^ α)).summable
  have hbound : ∀ (m : ℕ) (x : ℝ), x ∈ K →
      ‖x ^ (α * m) / Real.Gamma (α * m + 1) * rFracCoeff a q α m‖ ≤
        (C * R' ^ α) ^ m / Real.Gamma (α * m + 1) := by
    intro m x hx
    have hxR : |x| ≤ R' := by
      have hxb := mem_closedBall_zero_iff.mp (hKR hx)
      rw [Real.norm_eq_abs] at hxb
      exact hxb.trans (le_max_left R 0)
    have hx_le : |x ^ (α * (m : ℝ))| ≤ (R' ^ α) ^ m := by
      have hpow : |x| ^ (α * (m : ℝ)) ≤ R' ^ (α * (m : ℝ)) :=
        Real.rpow_le_rpow (abs_nonneg x) hxR (mul_nonneg hα.le (Nat.cast_nonneg m))
      calc |x ^ (α * (m : ℝ))| ≤ |x| ^ (α * (m : ℝ)) := Real.abs_rpow_le_abs_rpow _ _
        _ ≤ R' ^ (α * (m : ℝ)) := hpow
        _ = (R' ^ α) ^ m := rpow_mul_natCast_of_nonneg hR' α m
    have hG : 0 < Real.Gamma (α * (m : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hrc : |rFracCoeff a q α m| ≤ C ^ m := abs_rFracCoeff_le hqabs hα.le m
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hG]
    calc |x ^ (α * (m : ℝ))| / Real.Gamma (α * m + 1) * |rFracCoeff a q α m|
        ≤ (R' ^ α) ^ m / Real.Gamma (α * m + 1) * C ^ m := by gcongr
      _ = (C * R' ^ α) ^ m / Real.Gamma (α * m + 1) := by rw [mul_pow]; ring
  have h := tendstoUniformlyOn_tsum_nat hu hbound
  have heq : (fun x : ℝ ↦ ∑' m : ℕ, x ^ (α * m) / Real.Gamma (α * m + 1) * rFracCoeff a q α m) =
      specialRFrac a q α :=
    funext fun x ↦ (specialRFrac_def a q α x).symm
  rwa [heq] at h

/-- Uniform convergence of the partial sums of $\mathcal{R}_\alpha(\bar a; \bar q; x)$ on
$[0, b]$ ($b \ge 0$), when $\alpha > 0$ and $0 \le q_i \le 1$. -/
theorem tendstoUniformlyOn_specialRFrac_Icc {n : ℕ} {a q : Fin (n + 1) → ℝ} {α : ℝ} (hα : 0 < α)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) {b : ℝ} (hb : 0 ≤ b) :
    TendstoUniformlyOn
      (fun N x ↦ ∑ m ∈ Finset.range N,
        x ^ (α * m) / Real.Gamma (α * m + 1) * rFracCoeff a q α m)
      (specialRFrac a q α) atTop (Set.Icc 0 b) := by
  set C : ℝ := ∑ i : Fin (n + 1), |a i|
  have hqabs : ∀ i, |q i| ≤ 1 := abs_le_one_of_zero_le_le_one hq
  have hu : Summable fun m : ℕ ↦ (C * b ^ α) ^ m / Real.Gamma (α * m + 1) :=
    (mittagLefflerOne_hasSum_paper hα (C * b ^ α)).summable
  have hbound : ∀ (m : ℕ) (x : ℝ), x ∈ Set.Icc 0 b →
      ‖x ^ (α * m) / Real.Gamma (α * m + 1) * rFracCoeff a q α m‖ ≤
        (C * b ^ α) ^ m / Real.Gamma (α * m + 1) := by
    intro m x hx
    have hx_le : |x ^ (α * (m : ℝ))| ≤ (b ^ α) ^ m := by
      rw [abs_of_nonneg (Real.rpow_nonneg hx.1 _), ← rpow_mul_natCast_of_nonneg hb α m]
      exact Real.rpow_le_rpow hx.1 hx.2 (mul_nonneg hα.le (Nat.cast_nonneg m))
    have hG : 0 < Real.Gamma (α * (m : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hrc : |rFracCoeff a q α m| ≤ C ^ m := abs_rFracCoeff_le hqabs hα.le m
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hG]
    calc |x ^ (α * (m : ℝ))| / Real.Gamma (α * m + 1) * |rFracCoeff a q α m|
        ≤ (b ^ α) ^ m / Real.Gamma (α * m + 1) * C ^ m := by gcongr
      _ = (C * b ^ α) ^ m / Real.Gamma (α * m + 1) := by rw [mul_pow]; ring
  have h := tendstoUniformlyOn_tsum_nat hu hbound
  have heq : (fun x : ℝ ↦ ∑' m : ℕ, x ^ (α * m) / Real.Gamma (α * m + 1) * rFracCoeff a q α m) =
      specialRFrac a q α :=
    funext fun x ↦ (specialRFrac_def a q α x).symm
  rwa [heq] at h

/-- Standing-assumption specialization of `tendstoUniformlyOn_specialRFrac_Icc` under $q_0 = 1$
and $0 < q_i < 1$ ($i \neq 0$). -/
theorem tendstoUniformlyOn_specialRFrac_Icc_of_standing {n : ℕ} {a q : Fin (n + 1) → ℝ} {α : ℝ}
    (hα : 0 < α) (hq0 : q 0 = 1) (hq : ∀ i ≠ 0, 0 < q i ∧ q i < 1) {b : ℝ} (hb : 0 ≤ b) :
    TendstoUniformlyOn
      (fun N x ↦ ∑ m ∈ Finset.range N,
        x ^ (α * m) / Real.Gamma (α * m + 1) * rFracCoeff a q α m)
      (specialRFrac a q α) atTop (Set.Icc 0 b) :=
  tendstoUniformlyOn_specialRFrac_Icc hα (zero_le_le_one_of_standing hq0 hq) hb

end FractionalSpecialFunction

/-! ### Section 3: Analytic Power-Series Profile and $C_{-1}^1$ Regularity -/

section AnalyticProfileAndRegularity

/-- Auxiliary real-analytic power series
$w \mapsto \sum_{m=0}^\infty \frac{(\bar a; \bar q)_{\alpha, m}}{\Gamma(\alpha m + 1)} w^m$,
so that $\mathcal{R}_\alpha(\bar a; \bar q; x) = \mathrm{specialRFracAux}(\bar a; \bar q;
\alpha; x^\alpha)$ for $x \ge 0$. -/
noncomputable def specialRFracAux {n : ℕ} (a q : Fin (n + 1) → ℝ) (α w : ℝ) : ℝ :=
  ∑' m : ℕ, rFracCoeff a q α m / Real.Gamma (α * m + 1) * w ^ m

/-- Definitional unfolding of `specialRFracAux`. -/
theorem specialRFracAux_def {n : ℕ} (a q : Fin (n + 1) → ℝ) (α w : ℝ) :
    specialRFracAux a q α w =
      ∑' m : ℕ, rFracCoeff a q α m / Real.Gamma (α * m + 1) * w ^ m :=
  rfl

/-- Origin evaluation of `specialRFracAux`. -/
@[simp]
theorem specialRFracAux_zero {n : ℕ} (a q : Fin (n + 1) → ℝ) (α : ℝ) :
    specialRFracAux a q α 0 = 1 := by
  rw [specialRFracAux_def, tsum_eq_single 0]
  · simp
  · intro m hm
    simp [zero_pow hm]

/-- Formal multilinear power series representing `specialRFracAux a q α`. -/
noncomputable def specialRFracPowerSeries {n : ℕ} (a q : Fin (n + 1) → ℝ) (α : ℝ) :
    FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ fun m ↦ rFracCoeff a q α m / Real.Gamma (α * m + 1)

/-- Infinite radius of convergence of `specialRFracPowerSeries` when $\alpha > 0$ and
$0 \le q_i \le 1$. -/
theorem specialRFracPowerSeries_radius_eq_top {n : ℕ} {a q : Fin (n + 1) → ℝ} {α : ℝ} (hα : 0 < α)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : (specialRFracPowerSeries a q α).radius = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
  set C : ℝ := ∑ i : Fin (n + 1), |a i|
  have hqabs : ∀ i, |q i| ≤ 1 := abs_le_one_of_zero_le_le_one hq
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg m)) (fun m ↦ ?_)
    (mittagLefflerOne_hasSum_paper hα (C * (r : ℝ))).summable
  have hG : 0 < Real.Gamma (α * (m : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [specialRFracPowerSeries, FormalMultilinearSeries.ofScalars_norm, norm_div]
  simp only [Real.norm_eq_abs]
  rw [abs_of_pos hG, mul_pow, div_mul_eq_mul_div]
  gcongr
  exact abs_rFracCoeff_le hqabs hα.le m

private theorem specialRFracPowerSeries_sum_eq {n : ℕ} (a q : Fin (n + 1) → ℝ) (α : ℝ) :
    (specialRFracPowerSeries a q α).sum = specialRFracAux a q α := by
  ext w
  rw [specialRFracPowerSeries, FormalMultilinearSeries.sum, specialRFracAux_def]
  refine tsum_congr fun m ↦ ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- `specialRFracAux a q α` is represented globally by `specialRFracPowerSeries a q α` on the
ball of radius `⊤` around `0`. -/
theorem hasFPowerSeriesOnBall_specialRFracAux {n : ℕ} {a q : Fin (n + 1) → ℝ} {α : ℝ}
    (hα : 0 < α) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    HasFPowerSeriesOnBall (specialRFracAux a q α) (specialRFracPowerSeries a q α) 0 ⊤ := by
  have hrad := specialRFracPowerSeries_radius_eq_top (a := a) hα hq
  rw [← specialRFracPowerSeries_sum_eq a q α, ← hrad]
  exact (specialRFracPowerSeries a q α).hasFPowerSeriesOnBall (hrad ▸ ENNReal.zero_lt_top)

/-- `specialRFracAux a q α` is entire real-analytic on $\mathbb{R}$. -/
theorem analyticOnNhd_specialRFracAux {n : ℕ} {a q : Fin (n + 1) → ℝ} {α : ℝ} (hα : 0 < α)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : AnalyticOnNhd ℝ (specialRFracAux a q α) Set.univ :=
  fun w _ ↦
    (hasFPowerSeriesOnBall_specialRFracAux hα hq).analyticAt_of_mem
      (Metric.mem_eball.mpr (edist_lt_top w 0))

/-- For $x \ge 0$, $\mathcal{R}_\alpha(\bar a; \bar q; x)$ equals
$\mathrm{specialRFracAux}(\bar a; \bar q; \alpha; x^\alpha)$. -/
theorem specialRFrac_eq_aux_rpow {n : ℕ} (a q : Fin (n + 1) → ℝ) (α : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    specialRFrac a q α x = specialRFracAux a q α (x ^ α) := by
  rw [specialRFrac_def, specialRFracAux_def]
  refine tsum_congr fun m ↦ ?_
  rw [rpow_mul_natCast_of_nonneg hx]
  ring

/-- Continuity of $\mathcal{R}_\alpha(\bar a; \bar q; \cdot)$ on $[0, \infty)$ when $\alpha > 0$
and $0 \le q_i \le 1$. -/
theorem continuousOn_specialRFrac_Ici {n : ℕ} {a q : Fin (n + 1) → ℝ} {α : ℝ} (hα : 0 < α)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : ContinuousOn (specialRFrac a q α) (Set.Ici 0) := by
  have hcomp : Continuous fun x : ℝ ↦ specialRFracAux a q α (x ^ α) :=
    (analyticOnNhd_specialRFracAux hα hq).continuous.comp (Real.continuous_rpow_const hα.le)
  exact hcomp.continuousOn.congr fun x hx ↦ specialRFrac_eq_aux_rpow a q α hx

/-- Smoothness of $\mathcal{R}_\alpha(\bar a; \bar q; \cdot)$ on $(0, \infty)$ when $\alpha > 0$
and $0 \le q_i \le 1$. -/
theorem contDiffOn_specialRFrac_Ioi {n : ℕ} {a q : Fin (n + 1) → ℝ} {α : ℝ} (hα : 0 < α)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : ContDiffOn ℝ ∞ (specialRFrac a q α) (Set.Ioi 0) := by
  have hcomp : ContDiffOn ℝ ∞ (fun x : ℝ ↦ specialRFracAux a q α (x ^ α)) (Set.Ioi 0) := by
    intro x hx
    have haux := ((analyticOnNhd_specialRFracAux hα hq (x ^ α) (Set.mem_univ _)).contDiffAt :
      ContDiffAt ℝ ∞ (specialRFracAux a q α) (x ^ α))
    have hrpow : ContDiffAt ℝ ∞ (fun y : ℝ ↦ y ^ α) x :=
      Real.contDiffAt_rpow_const_of_ne hx.ne'
    exact (haux.comp x hrpow).contDiffWithinAt
  exact hcomp.congr fun x hx ↦ specialRFrac_eq_aux_rpow a q α (Set.mem_Ioi.mp hx).le

/-- Differentiability of $\mathcal{R}_\alpha(\bar a; \bar q; \cdot)$ on $(0, \infty)$ when
$\alpha > 0$ and $0 \le q_i \le 1$. -/
theorem differentiableOn_specialRFrac_Ioi {n : ℕ} {a q : Fin (n + 1) → ℝ} {α : ℝ} (hα : 0 < α)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : DifferentiableOn ℝ (specialRFrac a q α) (Set.Ioi 0) :=
  (contDiffOn_specialRFrac_Ioi hα hq).differentiableOn (by simp)

/-- Termwise derivative series for `specialRFracAux a q α` on $\mathbb{R}$. -/
theorem hasSum_deriv_specialRFracAux {n : ℕ} {a q : Fin (n + 1) → ℝ} {α : ℝ} (hα : 0 < α)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (w : ℝ) :
    HasSum
      (fun k : ℕ ↦ rFracCoeff a q α (k + 1) / (α * Real.Gamma (α * (k + 1 : ℕ))) * w ^ k)
      (deriv (specialRFracAux a q α) w) := by
  have hf := hasFPowerSeriesOnBall_specialRFracAux (a := a) hα hq
  have hderiv := hf.iteratedDeriv_eq_tsum_descFactorial_mul_pow (y := w) (by simp) 1
  rw [iteratedDeriv_one] at hderiv
  let g : ℕ → ℝ := fun m ↦
    (m.descFactorial 1 : ℝ) * (rFracCoeff a q α m / Real.Gamma (α * m + 1)) * w ^ (m - 1)
  have hterm : ∀ k : ℕ,
      g (k + 1) = rFracCoeff a q α (k + 1) / (α * Real.Gamma (α * (k + 1 : ℕ))) * w ^ k := by
    intro k
    dsimp only [g]
    have hpos : 0 < α * ((k + 1 : ℕ) : ℝ) := by positivity
    have hG_pos : 0 < Real.Gamma (α * ((k + 1 : ℕ) : ℝ)) := Real.Gamma_pos_of_pos hpos
    have hk1 : (k + 1 : ℝ) ≠ 0 := Nat.cast_add_one_ne_zero k
    rw [Nat.descFactorial_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      show α * ((k : ℝ) + 1) + 1 = α * ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_add_one hpos.ne']
    push_cast
    field_simp [hα.ne', hk1, hG_pos.ne']
  set C : ℝ := ∑ i : Fin (n + 1), |a i|
  have hqabs : ∀ i, |q i| ≤ 1 := abs_le_one_of_zero_le_le_one hq
  have hs_shift : Summable fun k : ℕ ↦ g (k + 1) := by
    simp_rw [hterm]
    refine Summable.of_norm_bounded
      (g := fun k ↦ (C / α) * ((C * |w|) ^ k / Real.Gamma (α * k + α)))
      ((Real.hasSum_mittagLeffler hα α (C * |w|)).summable.mul_left (C / α)) fun k ↦ ?_
    have hpos : 0 < α * ((k + 1 : ℕ) : ℝ) := by positivity
    have hG_pos : 0 < Real.Gamma (α * ((k + 1 : ℕ) : ℝ)) := Real.Gamma_pos_of_pos hpos
    have hrc : |rFracCoeff a q α (k + 1)| ≤ C ^ (k + 1) := abs_rFracCoeff_le hqabs hα.le (k + 1)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (mul_pos hα hG_pos), abs_pow,
      show α * ((k + 1 : ℕ) : ℝ) = α * k + α by push_cast; ring]
    calc |rFracCoeff a q α (k + 1)| / (α * Real.Gamma (α * k + α)) * |w| ^ k
        ≤ C ^ (k + 1) / (α * Real.Gamma (α * k + α)) * |w| ^ k := by gcongr
      _ = (C / α) * ((C * |w|) ^ k / Real.Gamma (α * k + α)) := by
          rw [pow_succ', mul_pow]; ring
  have hs_g : Summable g := (summable_nat_add_iff 1).mp hs_shift
  have hsum_eq : ∑' m : ℕ, g m = ∑' k : ℕ, g (k + 1) := by
    rw [hs_g.tsum_eq_zero_add]
    simp [g]
  have heq : (∑' k : ℕ, rFracCoeff a q α (k + 1) / (α * Real.Gamma (α * (k + 1 : ℕ))) * w ^ k) =
      deriv (specialRFracAux a q α) w := by
    rw [hderiv]
    change ∑' k : ℕ, rFracCoeff a q α (k + 1) / (α * Real.Gamma (α * (k + 1 : ℕ))) * w ^ k =
      ∑' m : ℕ, g m
    rw [hsum_eq]
    exact tsum_congr fun k ↦ (hterm k).symm
  rw [← heq]
  simp_rw [← hterm]
  exact hs_shift.hasSum

/-- Derivative of $\mathcal{R}_\alpha(\bar a; \bar q; \cdot)$ at $x > 0$ via the chain rule on
`specialRFracAux`. -/
theorem hasDerivAt_specialRFrac {n : ℕ} {a q : Fin (n + 1) → ℝ} {α x : ℝ} (hα : 0 < α)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hx : 0 < x) :
    HasDerivAt (specialRFrac a q α)
      (deriv (specialRFracAux a q α) (x ^ α) * (α * x ^ (α - 1))) x := by
  have hev : specialRFrac a q α =ᶠ[𝓝 x] (specialRFracAux a q α ∘ fun y : ℝ ↦ y ^ α) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact specialRFrac_eq_aux_rpow a q α hy.le
  have hd_aux : HasDerivAt (specialRFracAux a q α) (deriv (specialRFracAux a q α) (x ^ α))
      (x ^ α) :=
    (analyticOnNhd_specialRFracAux hα hq (x ^ α) (Set.mem_univ _)).differentiableAt.hasDerivAt
  have hd_pow : HasDerivAt (fun y : ℝ ↦ y ^ α) (α * x ^ (α - 1)) x := by
    simpa [one_mul, mul_comm] using Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne')
  exact (hd_aux.comp x hd_pow).congr_of_eventuallyEq hev

/-- Termwise series representation for the derivative of $\mathcal{R}_\alpha(\bar a; \bar q;
\cdot)$ at $x > 0$. -/
theorem hasSum_deriv_specialRFrac {n : ℕ} {a q : Fin (n + 1) → ℝ} {α x : ℝ} (hα : 0 < α)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hx : 0 < x) :
    HasSum
      (fun k : ℕ ↦ rFracCoeff a q α (k + 1) / Real.Gamma (α * (k + 1 : ℕ)) *
        x ^ (α * (k + 1 : ℕ) - 1))
      (deriv (specialRFrac a q α) x) := by
  have hmul := (hasSum_deriv_specialRFracAux (a := a) hα hq (x ^ α)).mul_right (α * x ^ (α - 1))
  rw [← (hasDerivAt_specialRFrac (a := a) hα hq hx).deriv] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  have hpow : (x ^ α) ^ k * x ^ (α - 1) = x ^ (α * ((k + 1 : ℕ) : ℝ) - 1) := by
    rw [← rpow_mul_natCast_of_nonneg hx.le α k, ← Real.rpow_add hx]
    congr 1
    push_cast
    ring
  calc rFracCoeff a q α (k + 1) / Real.Gamma (α * (k + 1 : ℕ)) *
        x ^ (α * (k + 1 : ℕ) - 1)
      = rFracCoeff a q α (k + 1) / Real.Gamma (α * (k + 1 : ℕ)) *
          ((x ^ α) ^ k * x ^ (α - 1)) := by rw [hpow]
    _ = rFracCoeff a q α (k + 1) / (α * Real.Gamma (α * (k + 1 : ℕ))) * (x ^ α) ^ k *
          (α * x ^ (α - 1)) := by field_simp [hα.ne']

/-- Membership of $\mathcal{R}_\alpha(\bar a; \bar q; \cdot)$ in the weighted space $C_{-1}^1$
whenever $\alpha > 0$ and $0 \le q_i \le 1$. -/
theorem memWeightedSpaceDeriv_specialRFrac {n : ℕ} {a q : Fin (n + 1) → ℝ} {α : ℝ} (hα : 0 < α)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : MemWeightedSpaceDeriv (-1) 1 (specialRFrac a q α) := by
  refine ⟨(contDiffOn_specialRFrac_Ioi hα hq).of_le (by simp), ?_⟩
  let f₁ : ℝ → ℝ := fun x ↦ α * deriv (specialRFracAux a q α) (x ^ α)
  have hf₁_cont : ContinuousOn f₁ (Set.Ici 0) := by
    have hd_cont : Continuous (deriv (specialRFracAux a q α)) :=
      ((analyticOnNhd_specialRFracAux hα hq).contDiff.continuous_deriv le_top)
    exact (continuous_const.mul (hd_cont.comp (Real.continuous_rpow_const hα.le))).continuousOn
  refine ⟨α - 1, by linarith, f₁, hf₁_cont, fun x hx ↦ ?_⟩
  rw [iteratedDeriv_one, (hasDerivAt_specialRFrac hα hq hx).deriv]
  dsimp only [f₁]
  ring

end AnalyticProfileAndRegularity

/-! ### Section 4: Exact Solution of the Fractional Multiple-Delay DDE -/

section FractionalDDE

private lemma caputoFracDeriv_specialRFrac_eq_of_lt {n : ℕ} {a q : Fin (n + 1) → ℝ} {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hx : 0 < x) :
    caputoFracDeriv α (specialRFrac a q α) x =
      ∑ i : Fin (n + 1), a i * specialRFrac a q α (q i * x) := by
  have hcap_eq : caputoFracDeriv α (specialRFrac a q α) x =
      MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (deriv (specialRFrac a q α)) x := by
    rw [caputoFracDeriv_of_lt (m := 1) le_rfl (by simpa using hα0) (by simpa using hα1),
      MeasureTheory.caputoDerivOrder_one, MeasureTheory.caputoDeriv_def]
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 x)
  let F : ℕ → ℝ → ℝ := fun k t ↦
    ((x - t) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
      (rFracCoeff a q α (k + 1) / Real.Gamma (α * (k + 1 : ℕ)) * t ^ (α * (k + 1 : ℕ) - 1))
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := by
    intro k
    have hpos : 0 < α * ((k + 1 : ℕ) : ℝ) := by positivity
    have hmem : MemWeightedSpace (-1) (fun t : ℝ ↦ t ^ (α * (k + 1 : ℕ) - 1)) :=
      MemWeightedSpace.rpow_mem (by linarith)
    have hint := (MeasureTheory.riemannLiouvilleIntegrable_iff).mp
      (hmem.riemannLiouvilleIntegrable le_rfl h1α hx.le)
    have hconst := hint.smul (rFracCoeff a q α (k + 1) / Real.Gamma (α * (k + 1 : ℕ)))
    refine hconst.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [F, Pi.smul_apply]
    rw [smul_eq_mul, smul_eq_mul]
    ring
  have hF_eval : ∀ k : ℕ,
      ∫ t, F k t ∂μ = rFracCoeff a q α (k + 1) / Real.Gamma (α * k + 1) * x ^ (α * k) := by
    intro k
    have hpos : 0 < α * ((k + 1 : ℕ) : ℝ) := by positivity
    have hG_pos : 0 < Real.Gamma (α * ((k + 1 : ℕ) : ℝ)) := Real.Gamma_pos_of_pos hpos
    have hpull : ∫ t, F k t ∂μ = (rFracCoeff a q α (k + 1) / Real.Gamma (α * (k + 1 : ℕ))) *
        MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
          (fun t : ℝ ↦ t ^ (α * (k + 1 : ℕ) - 1)) x := by
      rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      dsimp only [F]
      rw [smul_eq_mul]
      ring
    rw [hpull, rlIntegral_rpow_eq h1α (by linarith) hx,
      show α * ((k + 1 : ℕ) : ℝ) - 1 + 1 = α * ((k + 1 : ℕ) : ℝ) by ring,
      show α * ((k + 1 : ℕ) : ℝ) - 1 + (1 - α) + 1 = α * (k : ℝ) + 1 by push_cast; ring,
      show α * ((k + 1 : ℕ) : ℝ) - 1 + (1 - α) = α * (k : ℝ) by push_cast; ring]
    field_simp [hG_pos.ne']
  have hF_norm : ∀ k : ℕ,
      ∫ t, ‖F k t‖ ∂μ = |rFracCoeff a q α (k + 1)| / Real.Gamma (α * k + 1) * x ^ (α * k) := by
    intro k
    have hpos : 0 < α * ((k + 1 : ℕ) : ℝ) := by positivity
    have hG_pos : 0 < Real.Gamma (α * ((k + 1 : ℕ) : ℝ)) := Real.Gamma_pos_of_pos hpos
    have hpull : ∫ t, ‖F k t‖ ∂μ = (|rFracCoeff a q α (k + 1)| / Real.Gamma (α * (k + 1 : ℕ))) *
        MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
          (fun t : ℝ ↦ t ^ (α * (k + 1 : ℕ) - 1)) x := by
      rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hxt : 0 < x - t := sub_pos.mpr ht.2
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hxt _), abs_of_pos hG1α, abs_of_pos hG_pos,
        abs_of_pos (Real.rpow_pos_of_pos ht.1 _), smul_eq_mul]
      ring
    rw [hpull, rlIntegral_rpow_eq h1α (by linarith) hx,
      show α * ((k + 1 : ℕ) : ℝ) - 1 + 1 = α * ((k + 1 : ℕ) : ℝ) by ring,
      show α * ((k + 1 : ℕ) : ℝ) - 1 + (1 - α) + 1 = α * (k : ℝ) + 1 by push_cast; ring,
      show α * ((k + 1 : ℕ) : ℝ) - 1 + (1 - α) = α * (k : ℝ) by push_cast; ring]
    field_simp [hG_pos.ne']
  set C : ℝ := ∑ i : Fin (n + 1), |a i|
  have hqabs : ∀ i, |q i| ≤ 1 := abs_le_one_of_zero_le_le_one hq
  have hF_sum : Summable fun k : ℕ ↦ ∫ t, ‖F k t‖ ∂μ := by
    simp_rw [hF_norm]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((mittagLefflerOne_hasSum_paper hα0 (C * x ^ α)).summable.mul_left C)
    have hG_pos : 0 < Real.Gamma (α * (k : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hrc : |rFracCoeff a q α (k + 1)| ≤ C ^ (k + 1) := abs_rFracCoeff_le hqabs hα0.le (k + 1)
    rw [rpow_mul_natCast_of_nonneg hx.le α k]
    calc |rFracCoeff a q α (k + 1)| / Real.Gamma (α * k + 1) * (x ^ α) ^ k
        ≤ C ^ (k + 1) / Real.Gamma (α * k + 1) * (x ^ α) ^ k := by gcongr
      _ = C * ((C * x ^ α) ^ k / Real.Gamma (α * k + 1)) := by
          rw [pow_succ', mul_pow]; ring
  have hswap := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hpoint : ∫ t, (∑' k : ℕ, F k t) ∂μ = caputoFracDeriv α (specialRFrac a q α) x := by
    rw [hcap_eq, MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have htsum := ((hasSum_deriv_specialRFrac (a := a) hα0 hq ht.1).mul_left
      ((x - t) ^ ((1 - α) - 1) / Real.Gamma (1 - α))).tsum_eq
    simpa only [F, smul_eq_mul] using htsum
  have hrhs : HasSum (fun k : ℕ ↦ ∫ t, F k t ∂μ)
      (∑ i : Fin (n + 1), a i * specialRFrac a q α (q i * x)) := by
    have hsum_i : ∀ i : Fin (n + 1),
        HasSum (fun k : ℕ ↦ a i * ((q i * x) ^ (α * k) / Real.Gamma (α * k + 1) *
          rFracCoeff a q α k)) (a i * specialRFrac a q α (q i * x)) :=
      fun i ↦ (hasSum_specialRFrac hα0 hq (q i * x)).mul_left (a i)
    refine (hasSum_sum fun i _ ↦ hsum_i i).congr_fun fun k ↦ ?_
    rw [hF_eval]
    have hfac : (∑ i : Fin (n + 1), a i * ((q i * x) ^ (α * k) / Real.Gamma (α * k + 1) *
        rFracCoeff a q α k)) =
        (rFracCoeff a q α k * ∑ i : Fin (n + 1), a i * (q i) ^ (α * k)) /
          Real.Gamma (α * k + 1) * x ^ (α * k) := by
      rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.mul_rpow (hq i).1 hx.le]
      ring
    rw [hfac, ← rFracCoeff_succ]
  rw [hpoint] at hswap
  exact hswap.unique hrhs

/-- **Exact Fractional DDE Solution**: for $0 < \alpha \le 1$, delays $0 \le q_i \le 1$, and
$x > 0$, $\mathcal{R}_\alpha(\bar a; \bar q; x)$ satisfies the Caputo fractional
multiple-proportional-delay differential equation
$$D_0^\alpha y(x) = \sum_{i=0}^n a_i y(q_i x), \quad y(0) = 1.$$ -/
theorem caputoFracDeriv_specialRFrac_eq {n : ℕ} {a q : Fin (n + 1) → ℝ} {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hx : 0 < x) :
    caputoFracDeriv α (specialRFrac a q α) x =
      ∑ i : Fin (n + 1), a i * specialRFrac a q α (q i * x) := by
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt
  · have hfun : specialRFrac a q 1 = specialRReal a q := funext (specialRFrac_one_order a q)
    rw [← Nat.cast_one, caputoFracDeriv_nat, iteratedDeriv_one, Nat.cast_one, hfun,
      (hasDerivAt_specialRReal (abs_le_one_of_zero_le_le_one hq) x).deriv]
  · exact caputoFracDeriv_specialRFrac_eq_of_lt hα0 hα_lt hq hx

/-- Standing-assumption specialization of the exact fractional DDE solution (`y(0) = 1` and
$D_0^\alpha y(x) = \sum_{i=0}^n a_i y(q_i x)$ for $x > 0$) under $0 < \alpha \le 1$, $q_0 = 1$,
and $0 < q_i < 1$ ($i \neq 0$). -/
theorem caputoFracDeriv_specialRFrac_eq_of_standing {n : ℕ} {a q : Fin (n + 1) → ℝ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hq0 : q 0 = 1) (hq : ∀ i ≠ 0, 0 < q i ∧ q i < 1) :
    specialRFrac a q α 0 = 1 ∧
      ∀ x : ℝ, 0 < x →
        caputoFracDeriv α (specialRFrac a q α) x =
          ∑ i : Fin (n + 1), a i * specialRFrac a q α (q i * x) :=
  ⟨specialRFrac_zero_right a q hα0.ne', fun _ hx ↦
    caputoFracDeriv_specialRFrac_eq hα0 hα1 (zero_le_le_one_of_standing hq0 hq) hx⟩

/-- Caputo--Volterra inversion for $\mathcal{R}_\alpha(\bar a; \bar q; \cdot)$: for
$0 < \alpha \le 1$, $0 \le q_i \le 1$, and $x \ge 0$,
$(I_{0^+}^\alpha D_0^\alpha \mathcal{R}_\alpha)(\bar a; \bar q; x) =
\mathcal{R}_\alpha(\bar a; \bar q; x) - 1$. -/
theorem rlIntegral_caputoFracDeriv_specialRFrac {n : ℕ} {a q : Fin (n + 1) → ℝ} {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hx : 0 ≤ x) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (caputoFracDeriv α (specialRFrac a q α)) x =
      specialRFrac a q α x - 1 := by
  have hinv := rlIntegral_caputoFracDeriv_of_memWeightedSpaceDeriv_one hα0 hα1 hx
    ((continuousOn_specialRFrac_Ici (a := a) hα0 hq).mono Set.Icc_subset_Ici_self)
    (memWeightedSpaceDeriv_specialRFrac (a := a) hα0 hq)
  rwa [specialRFrac_zero_right a q hα0.ne'] at hinv

/-- Equivalent Volterra fractional integral equation satisfied by $\mathcal{R}_\alpha$ on
$[0, \infty)$ for $0 < \alpha \le 1$ and $0 \le q_i \le 1$. -/
theorem specialRFrac_eq_one_add_rlIntegral {n : ℕ} {a q : Fin (n + 1) → ℝ} {α x : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hx : 0 ≤ x) :
    specialRFrac a q α x =
      1 + MeasureTheory.riemannLiouvilleIntegral α 0
        (fun t : ℝ ↦ ∑ i : Fin (n + 1), a i * specialRFrac a q α (q i * t)) x := by
  have hcongr :
      MeasureTheory.riemannLiouvilleIntegral α 0 (caputoFracDeriv α (specialRFrac a q α)) x =
        MeasureTheory.riemannLiouvilleIntegral α 0
          (fun t : ℝ ↦ ∑ i : Fin (n + 1), a i * specialRFrac a q α (q i * t)) x :=
    MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦
      caputoFracDeriv_specialRFrac_eq hα0 hα1 hq ht.1
  linarith [rlIntegral_caputoFracDeriv_specialRFrac (a := a) hα0 hα1 hq hx]

end FractionalDDE

/-! ### Section 5: Mittag--Leffler Sandwich Inequality and Witness -/

section SandwichBoundsAndWitness

/-- **Mittag--Leffler sandwich inequality**: for $\alpha > 0$, $q_0 = 1$, $0 \le q_i \le 1$,
$a_i \ge 0$, and $x \ge 0$,
$$E_\alpha(a_0 x^\alpha) \le \mathcal{R}_\alpha(\bar a; \bar q; x) \le
E_\alpha\Bigl(\bigl(\sum_{i=0}^n a_i\bigr) x^\alpha\Bigr).$$ -/
theorem specialRFrac_bounds {n : ℕ} {a q : Fin (n + 1) → ℝ} {α : ℝ} (hα : 0 < α) (hq0 : q 0 = 1)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (ha : ∀ i, 0 ≤ a i) {x : ℝ} (hx : 0 ≤ x) :
    Real.mittagLefflerOne α (a 0 * x ^ α) ≤ specialRFrac a q α x ∧
      specialRFrac a q α x ≤ Real.mittagLefflerOne α ((∑ i : Fin (n + 1), a i) * x ^ α) := by
  have hsum_R := (hasSum_specialRFrac (a := a) hα hq x).summable
  have hsum_lo := mittagLefflerOne_hasSum_paper hα (a 0 * x ^ α)
  have hsum_hi := mittagLefflerOne_hasSum_paper hα ((∑ i : Fin (n + 1), a i) * x ^ α)
  refine ⟨?_, ?_⟩
  · rw [← hsum_lo.tsum_eq, specialRFrac_def]
    refine hsum_lo.summable.tsum_le_tsum (fun m ↦ ?_) hsum_R
    have hG_nn : 0 ≤ Real.Gamma (α * (m : ℝ) + 1) :=
      (Real.Gamma_pos_of_pos (by positivity)).le
    have hcoeff : 0 ≤ x ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1) :=
      div_nonneg (Real.rpow_nonneg hx _) hG_nn
    calc (a 0 * x ^ α) ^ m / Real.Gamma (α * m + 1)
        = a 0 ^ m * (x ^ (α * m) / Real.Gamma (α * m + 1)) := by
          rw [mul_pow, ← rpow_mul_natCast_of_nonneg hx α m]; ring
      _ ≤ rFracCoeff a q α m * (x ^ (α * m) / Real.Gamma (α * m + 1)) :=
          mul_le_mul_of_nonneg_right (pow_le_rFracCoeff ha hq0 (fun i ↦ (hq i).1) α m) hcoeff
      _ = x ^ (α * m) / Real.Gamma (α * m + 1) * rFracCoeff a q α m := by ring
  · rw [← hsum_hi.tsum_eq, specialRFrac_def]
    refine hsum_R.tsum_le_tsum (fun m ↦ ?_) hsum_hi.summable
    have hG_nn : 0 ≤ Real.Gamma (α * (m : ℝ) + 1) :=
      (Real.Gamma_pos_of_pos (by positivity)).le
    have hcoeff : 0 ≤ x ^ (α * (m : ℝ)) / Real.Gamma (α * (m : ℝ) + 1) :=
      div_nonneg (Real.rpow_nonneg hx _) hG_nn
    calc x ^ (α * m) / Real.Gamma (α * m + 1) * rFracCoeff a q α m
        = rFracCoeff a q α m * (x ^ (α * m) / Real.Gamma (α * m + 1)) := by ring
      _ ≤ (∑ i : Fin (n + 1), a i) ^ m * (x ^ (α * m) / Real.Gamma (α * m + 1)) :=
          mul_le_mul_of_nonneg_right (rFracCoeff_le_sum_pow ha hq hα.le m) hcoeff
      _ = ((∑ i : Fin (n + 1), a i) * x ^ α) ^ m / Real.Gamma (α * m + 1) := by
          rw [mul_pow, ← rpow_mul_natCast_of_nonneg hx α m]; ring

/-- Standing-assumption specialization of the Mittag--Leffler sandwich inequality under
$\alpha > 0$, $q_0 = 1$, $0 < q_i < 1$ ($i \neq 0$), $a_i \ge 0$, and $x \ge 0$. -/
theorem specialRFrac_bounds_of_standing {n : ℕ} {a q : Fin (n + 1) → ℝ} {α : ℝ} (hα : 0 < α)
    (hq0 : q 0 = 1) (hq : ∀ i ≠ 0, 0 < q i ∧ q i < 1) (ha : ∀ i, 0 ≤ a i) {x : ℝ} (hx : 0 ≤ x) :
    Real.mittagLefflerOne α (a 0 * x ^ α) ≤ specialRFrac a q α x ∧
      specialRFrac a q α x ≤ Real.mittagLefflerOne α ((∑ i : Fin (n + 1), a i) * x ^ α) :=
  specialRFrac_bounds hα hq0 (zero_le_le_one_of_standing hq0 hq) ha hx

/-- Strict positivity of $\mathcal{R}_\alpha(\bar a; \bar q; x)$ for $\alpha > 0$,
$q_0 = 1$, $0 \le q_i \le 1$, $a_i \ge 0$, and $x \ge 0$. -/
theorem specialRFrac_pos_of_nonneg {n : ℕ} {a q : Fin (n + 1) → ℝ} {α : ℝ} (hα : 0 < α)
    (hq0 : q 0 = 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (ha : ∀ i, 0 ≤ a i) {x : ℝ} (hx : 0 ≤ x) :
    0 < specialRFrac a q α x :=
  (Real.mittagLefflerOne_pos hα (mul_nonneg (ha 0) (Real.rpow_nonneg hx _))).trans_le
    (specialRFrac_bounds hα hq0 hq ha hx).1

/-- Non-degenerate $n = 1, \alpha = 1 / 2$ witness with $a = ![1, 1]$ and $q = ![1, 1 / 4]$:
solves $D_0^{1/2} y(x) = y(x) + y(x/4)$ on $(0, \infty)$ with $y(0) = 1$, satisfies the
Caputo--Volterra inversion formula, and strictly lies inside the Mittag--Leffler sandwich
$E_{1/2}(1) < y(1) < E_{1/2}(2)$ at $x = 1$. -/
theorem witness_n1_half_fractional_dde_and_bounds :
    let a : Fin 2 → ℝ := ![1, 1]
    let q : Fin 2 → ℝ := ![1, 1 / 4]
    let y : ℝ → ℝ := specialRFrac a q (1 / 2)
    y 0 = 1 ∧
      (∀ x : ℝ, 0 < x → caputoFracDeriv (1 / 2) y x = y x + y (x / 4)) ∧
      caputoFracDeriv (1 / 2) y 1 = y 1 + y (1 / 4) ∧
      (∀ x : ℝ, 0 ≤ x →
        MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (caputoFracDeriv (1 / 2) y) x =
          y x - 1) ∧
      (∀ x : ℝ, 0 ≤ x →
        Real.mittagLefflerOne (1 / 2) (x ^ (1 / 2 : ℝ)) ≤ y x ∧
          y x ≤ Real.mittagLefflerOne (1 / 2) (2 * x ^ (1 / 2 : ℝ))) ∧
      Real.mittagLefflerOne (1 / 2) 1 < y 1 ∧ y 1 < Real.mittagLefflerOne (1 / 2) 2 := by
  intro a q y
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hq0 : q 0 = 1 := rfl
  have hq : ∀ i : Fin 2, 0 ≤ q i ∧ q i ≤ 1 := by
    intro i
    fin_cases i <;> norm_num [q]
  have ha : ∀ i : Fin 2, 0 ≤ a i := by
    intro i
    fin_cases i <;> norm_num [a]
  have hsum_a : ∑ i : Fin 2, a i = 2 := by norm_num [Fin.sum_univ_two, a]
  have hdde : ∀ x : ℝ, 0 < x → caputoFracDeriv (1 / 2) y x = y x + y (x / 4) := by
    intro x hx
    simpa [y, a, q, Fin.sum_univ_two, div_eq_inv_mul, mul_comm] using
      caputoFracDeriv_specialRFrac_eq (a := a) hα0 hα1 hq hx
  have hinv : ∀ x : ℝ, 0 ≤ x →
      MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (caputoFracDeriv (1 / 2) y) x =
        y x - 1 := fun _ hx ↦ rlIntegral_caputoFracDeriv_specialRFrac (a := a) hα0 hα1 hq hx
  have hbounds : ∀ x : ℝ, 0 ≤ x →
      Real.mittagLefflerOne (1 / 2) (x ^ (1 / 2 : ℝ)) ≤ y x ∧
        y x ≤ Real.mittagLefflerOne (1 / 2) (2 * x ^ (1 / 2 : ℝ)) := by
    intro x hx
    simpa [y, a, hsum_a] using specialRFrac_bounds hα0 hq0 hq ha hx
  have hsum_y : Summable fun m : ℕ ↦ (1 : ℝ) ^ (1 / 2 * (m : ℝ)) /
      Real.Gamma (1 / 2 * (m : ℝ) + 1) * rFracCoeff a q (1 / 2) m :=
    (hasSum_specialRFrac (a := a) hα0 hq 1).summable
  have hsum_lo := mittagLefflerOne_hasSum_paper hα0 1
  have hsum_hi := mittagLefflerOne_hasSum_paper hα0 2
  have hlt_lo : Real.mittagLefflerOne (1 / 2) 1 < y 1 := by
    rw [← hsum_lo.tsum_eq, show y 1 = ∑' m : ℕ, (1 : ℝ) ^ (1 / 2 * (m : ℝ)) /
        Real.Gamma (1 / 2 * (m : ℝ) + 1) * rFracCoeff a q (1 / 2) m from rfl]
    refine hsum_lo.summable.tsum_lt_tsum (i := 1) (fun m ↦ ?_) ?_ hsum_y
    · have hrc : (1 : ℝ) ^ m ≤ rFracCoeff a q (1 / 2) m := by
        simpa [a] using pow_le_rFracCoeff ha hq0 (fun i ↦ (hq i).1) (1 / 2) m
      have hG : 0 < Real.Gamma (1 / 2 * (m : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
      calc (1 : ℝ) ^ m / Real.Gamma (1 / 2 * (m : ℝ) + 1)
          ≤ rFracCoeff a q (1 / 2) m / Real.Gamma (1 / 2 * (m : ℝ) + 1) :=
            div_le_div_of_nonneg_right hrc hG.le
        _ = (1 : ℝ) ^ (1 / 2 * (m : ℝ)) / Real.Gamma (1 / 2 * (m : ℝ) + 1) *
              rFracCoeff a q (1 / 2) m := by
            rw [Real.one_rpow]
            ring
    · have hG : 0 < Real.Gamma (1 / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
      have hrc1 : rFracCoeff a q (1 / 2) 1 = 2 := by
        rw [rFracCoeff_one, Fin.sum_univ_two]
        norm_num [a]
      rw [Nat.cast_one, mul_one, one_pow, Real.one_rpow, hrc1]
      calc (1 : ℝ) / Real.Gamma (1 / 2 + 1)
          < 2 / Real.Gamma (1 / 2 + 1) := div_lt_div_of_pos_right (by norm_num) hG
        _ = 1 / Real.Gamma (1 / 2 + 1) * 2 := by ring
  have hlt_hi : y 1 < Real.mittagLefflerOne (1 / 2) 2 := by
    rw [← hsum_hi.tsum_eq, show y 1 = ∑' m : ℕ, (1 : ℝ) ^ (1 / 2 * (m : ℝ)) /
        Real.Gamma (1 / 2 * (m : ℝ) + 1) * rFracCoeff a q (1 / 2) m from rfl]
    refine hsum_y.tsum_lt_tsum (i := 2) (fun m ↦ ?_) ?_ hsum_hi.summable
    · have hrc : rFracCoeff a q (1 / 2) m ≤ 2 ^ m := by
        simpa [hsum_a] using rFracCoeff_le_sum_pow ha hq hα0.le m
      have hG : 0 < Real.Gamma (1 / 2 * (m : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
      calc (1 : ℝ) ^ (1 / 2 * (m : ℝ)) / Real.Gamma (1 / 2 * (m : ℝ) + 1) *
            rFracCoeff a q (1 / 2) m
          = rFracCoeff a q (1 / 2) m / Real.Gamma (1 / 2 * (m : ℝ) + 1) := by
            rw [Real.one_rpow, one_div, inv_mul_eq_div]
        _ ≤ 2 ^ m / Real.Gamma (1 / 2 * (m : ℝ) + 1) :=
            div_le_div_of_nonneg_right hrc hG.le
    · have hsqrt : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
        rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have hrc2 : rFracCoeff a q (1 / 2) 2 = 3 := by
        rw [rFracCoeff_succ, rFracCoeff_one, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [a, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Nat.cast_one, mul_one, Real.one_rpow, hsqrt]
        norm_num
      have hG2 : Real.Gamma (1 / 2 * ((2 : ℕ) : ℝ) + 1) = 1 := by
        norm_num [Real.Gamma_two]
      rw [hrc2, hG2, show (1 : ℝ) ^ (1 / 2 * ((2 : ℕ) : ℝ)) = 1 by rw [Real.one_rpow]]
      norm_num
  exact ⟨specialRFrac_zero_right a q hα0.ne', hdde, hdde 1 one_pos, hinv, hbounds, hlt_lo, hlt_hi⟩

end SandwichBoundsAndWitness

end Papers.arxiv_1902_03405
