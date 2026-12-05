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

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.SpecialFunctions.CaputoLimit
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSpecial
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Preliminaries for Multiple Proportional Delay Differential Equations

Formalization of Section 2 (Preliminaries, Definitions 2.1--2.8, and Subsection 2.1 on the
Daftardar--Gejji and Jafari Method) of J. Patade and S. Bhalekar, *"A new class of special
functions arising from the solution of differential equations involving multiple proportional
delays"* (`arXiv:1902.03405`, under standard Lean axioms).

## Main declarations

* Incomplete gamma: `upperIncompleteGamma_integral`, `lowerIncompleteGamma_integral`,
  `incompleteGamma_sum_eq_gamma`, `incompleteGamma_one_one`.
* Kummer functions: `kummerM_series`, `kummerU`, `kummerU_def`, `analyticAt_kummerU`,
  `differentiableAt_kummerU`, `kummerU_ode`, `kummerU_half_three_halves`, `kummerU_witness`.
* Generalized Laguerre polynomials: `genLaguerre_eval_eq_sum`,
  `genLaguerre_eval_eq_choose_mul_kummerM`, `genLaguerre_two_kummerM_witness`.
* Weighted spaces: `MemWeightedSpace`, `memWeightedSpace_def`, `memWeightedSpace_iff`,
  `MemWeightedSpaceDeriv`, `memWeightedSpaceDeriv_def`, `memWeightedSpaceDeriv_iff`,
  `MemWeightedSpace.mono`, `MemWeightedSpace.congr_Ioi`, `MemWeightedSpace.zero`,
  `MemWeightedSpace.add`, `MemWeightedSpace.smul`, `MemWeightedSpace.const`,
  `MemWeightedSpace.rpow_mem`, `MemWeightedSpace.mul`, `MemWeightedSpace.continuousOn_Ioi`,
  `MemWeightedSpace.riemannLiouvilleIntegrable`, `MemWeightedSpaceDeriv.mono`,
  `MemWeightedSpaceDeriv.zero`, `MemWeightedSpaceDeriv.add`, `MemWeightedSpaceDeriv.smul`,
  `MemWeightedSpaceDeriv.memWeightedSpace_of_zero`, `MemWeightedSpaceDeriv.rpow_mem`,
  `rpow_neg_half_memWeightedSpace`, `rpow_neg_one_not_memWeightedSpace`.
* Fractional calculus: `caputoFracDeriv`, `caputoFracDeriv_def`, `caputoFracDeriv_nat`,
  `caputoFracDeriv_of_lt`, `caputoFracDeriv_const`, `rlIntegral_sub_rpow_eq`,
  `rlIntegral_rpow_eq`, `caputoFracDeriv_rpow`, `caputoFracDeriv_rpow_order_one`,
  `caputoFracDeriv_pow_eq_zero`, `MemWeightedSpace.rlIntegral_memWeightedSpace`,
  `MemWeightedSpace.rlIntegral_semigroup`, `rlIntegral_caputoFracDeriv_of_contDiffOn_within`,
  `rlIntegral_caputoFracDeriv_of_contDiffOn`, `rlIntegral_caputoFracDeriv_of_contDiffOn_one`,
  `rlIntegral_caputoFracDeriv_of_memWeightedSpaceDeriv_one`.
* Mittag--Leffler: `mittagLefflerOne_hasSum_paper`, `mittagLefflerOne_one_eq_exp`,
  `mittagLefflerOne_pos_of_nonneg`.
* DJM: `djmPartialSum`, `djmNonlin`, `djmNonlin_zero`, `djmNonlin_succ`, `djmTerm`,
  `djmTerm_zero`, `djmTerm_succ`, `sum_djmNonlin_eq`, `sum_djmTerm_eq`,
  `sum_djmTerm_eq_add_nonlin`, `djm_fixedPoint_of_hasSum`, `djm_geometric_witness`.

## Source correspondence

* `main.tex` (`\section{Preliminaries}`):
  Def. 2.1 (`main.tex:43--51`), Def. 2.2 (`53--64`), Def. 2.3 (`66--72`, ),
  Defs. 2.4--2.5 (`75--81`), Defs. 2.6--2.7 (`82--100`), Def. 2.8 (`102--107`),
  Subsec. 2.1 (`109--123`, Eqs. `1.1.1`--`1.1.6`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Interval Nat Topology

namespace Papers.arxiv_1902_03405

/-! ### Section 1: Incomplete Gamma Functions -/

section IncompleteGamma

/-- Integral representation of the upper incomplete gamma function $\Gamma(n, x)$ ($x \ge 0$). -/
theorem upperIncompleteGamma_integral {n x : ℝ} (hx : 0 ≤ x) :
    Real.upperIncompleteGamma n x = ∫ t in Ioi x, t ^ (n - 1) * Real.exp (-t) :=
  Real.upperIncompleteGamma_eq_integral hx

/-- Integral representation of the lower incomplete gamma function $\gamma(n, x)$ ($x \ge 0$). -/
theorem lowerIncompleteGamma_integral {n x : ℝ} (hx : 0 ≤ x) :
    TauCeti.lowerIncompleteGamma n x = ∫ t in (0 : ℝ)..x, t ^ (n - 1) * Real.exp (-t) :=
  TauCeti.lowerIncompleteGamma_eq_integral hx

/-- Complement identity $\gamma(n, x) + \Gamma(n, x) = \Gamma(n)$ for $n > 0$. -/
theorem incompleteGamma_sum_eq_gamma {n : ℝ} (hn : 0 < n) (x : ℝ) :
    TauCeti.lowerIncompleteGamma n x + Real.upperIncompleteGamma n x = Real.Gamma n :=
  Real.lowerIncompleteGamma_add_upperIncompleteGamma hn x

/-- Concrete evaluation witness for both incomplete gamma functions at $(1, 1)$. -/
theorem incompleteGamma_one_one :
    TauCeti.lowerIncompleteGamma 1 1 = 1 - Real.exp (-1) ∧
      Real.upperIncompleteGamma 1 1 = Real.exp (-1) ∧
      TauCeti.lowerIncompleteGamma 1 1 + Real.upperIncompleteGamma 1 1 = Real.Gamma 1 :=
  ⟨TauCeti.lowerIncompleteGamma_one zero_le_one,
    Real.upperIncompleteGamma_one_left zero_le_one,
    incompleteGamma_sum_eq_gamma zero_lt_one 1⟩

end IncompleteGamma

/-! ### Section 2: Kummer's Confluent Hypergeometric Functions -/

section Kummer

/-- Series expansion of Kummer's confluent hypergeometric function ${}_1F_1(a; c; z)$ whenever
$c \notin -\mathbb{N}$. -/
theorem kummerM_series (a : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c ≠ -(n : ℂ)) (z : ℂ) :
    HasSum
      (fun n : ℕ ↦
        (ascPochhammer ℂ n).eval a / ((ascPochhammer ℂ n).eval c * (n ! : ℂ)) * z ^ n)
      (Complex.kummerM a c z) :=
  Complex.hasSum_kummerM a (fun n h ↦ hc n (by linear_combination h)) z

/-- Tricomi's confluent hypergeometric function $U(a; c; z)$ defined on the principal branch
$-\pi < \arg(z) \le \pi$ for non-integer $c$. -/
def kummerU (a c z : ℂ) : ℂ :=
  Real.pi / Complex.sin (Real.pi * c) *
    (Complex.kummerM a c z / (Complex.Gamma c * Complex.Gamma (1 + a - c)) -
      z ^ (1 - c) * Complex.kummerM (1 + a - c) (2 - c) z /
        (Complex.Gamma a * Complex.Gamma (2 - c)))

/-- Definitional unfolding of `kummerU`. -/
theorem kummerU_def (a c z : ℂ) :
    kummerU a c z =
      Real.pi / Complex.sin (Real.pi * c) *
        (Complex.kummerM a c z / (Complex.Gamma c * Complex.Gamma (1 + a - c)) -
          z ^ (1 - c) * Complex.kummerM (1 + a - c) (2 - c) z /
            (Complex.Gamma a * Complex.Gamma (2 - c))) :=
  rfl

private lemma add_nat_ne_zero_of_ne_int {c : ℂ} (hc : ∀ k : ℤ, c ≠ k) (n : ℕ) : c + n ≠ 0 :=
  fun h ↦ hc (-n) (by push_cast; linear_combination h)

private lemma two_sub_add_nat_ne_zero_of_ne_int {c : ℂ} (hc : ∀ k : ℤ, c ≠ k) (n : ℕ) :
    (2 - c) + n ≠ 0 :=
  fun h ↦ hc ((n : ℤ) + 2) (by push_cast; linear_combination -h)

/-- Analyticity of `kummerU a c` at every point of `Complex.slitPlane` for non-integer `c`. -/
theorem analyticAt_kummerU (a : ℂ) {c : ℂ} (hc : ∀ k : ℤ, c ≠ k) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) : AnalyticAt ℂ (kummerU a c) z := by
  have hm1 := Complex.analyticOnNhd_kummerM a (add_nat_ne_zero_of_ne_int hc) z (Set.mem_univ z)
  have hm2 := Complex.analyticOnNhd_kummerM (1 + a - c) (two_sub_add_nat_ne_zero_of_ne_int hc)
    z (Set.mem_univ z)
  have hfun : kummerU a c = fun w ↦ (Real.pi / Complex.sin (Real.pi * c)) *
      (Complex.kummerM a c w * (Complex.Gamma c * Complex.Gamma (1 + a - c))⁻¹ -
        (w ^ (1 - c) * Complex.kummerM (1 + a - c) (2 - c) w) *
          (Complex.Gamma a * Complex.Gamma (2 - c))⁻¹) := by
    ext w; simp only [kummerU_def, div_eq_mul_inv]
  rw [hfun]
  exact analyticAt_const.mul
    ((hm1.mul analyticAt_const).sub
      (((analyticAt_id.cpow analyticAt_const hz).mul hm2).mul analyticAt_const))

/-- Complex differentiability of `kummerU a c` on `Complex.slitPlane` for non-integer `c`. -/
theorem differentiableAt_kummerU (a : ℂ) {c : ℂ} (hc : ∀ k : ℤ, c ≠ k) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) : DifferentiableAt ℂ (kummerU a c) z :=
  (analyticAt_kummerU a hc hz).differentiableAt

private lemma hasDerivAt_cpow_one_sub {c z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fun w : ℂ ↦ w ^ (1 - c)) (z ^ (1 - c) * ((1 - c) / z)) z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  refine ((hasDerivAt_id' z).cpow_const hz).congr_deriv ?_
  rw [show (1 - c) - 1 = (1 - c) + (-1 : ℂ) by ring, Complex.cpow_add _ _ hz0,
    Complex.cpow_neg_one]
  ring

private lemma cpow_mul_kummerM_ode (a : ℂ) {c : ℂ} (hc : ∀ k : ℤ, c ≠ k) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    let f₂ : ℂ → ℂ := fun w ↦ w ^ (1 - c) * Complex.kummerM (1 + a - c) (2 - c) w
    z * deriv (deriv f₂) z + (c - z) * deriv f₂ z - a * f₂ z = 0 := by
  intro f₂
  let g := Complex.kummerM (1 + a - c) (2 - c)
  have hc2 := two_sub_add_nat_ne_zero_of_ne_int hc
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hg_an : AnalyticOnNhd ℂ g Set.univ := Complex.analyticOnNhd_kummerM (1 + a - c) hc2
  have hf₂' : ∀ w ∈ Complex.slitPlane,
      deriv f₂ w = w ^ (1 - c) * ((1 - c) / w * g w + deriv g w) := fun w hw ↦ by
    have hg := (hg_an w (Set.mem_univ w)).differentiableAt.hasDerivAt
    exact (((hasDerivAt_cpow_one_sub hw).mul hg).congr_deriv (by ring)).deriv
  let rhs : ℂ → ℂ := fun w ↦ w ^ (1 - c) * ((1 - c) / w * g w + deriv g w)
  have hrhs_deriv : HasDerivAt rhs
      (z ^ (1 - c) * ((1 - c) * ((1 - c) - 1) / z ^ 2 * g z +
        2 * (1 - c) / z * deriv g z + deriv (deriv g) z)) z := by
    have hinv : HasDerivAt (fun w : ℂ ↦ (1 - c) / w) (-(1 - c) / z ^ 2) z :=
      ((hasDerivAt_const z (1 - c)).div (hasDerivAt_id' z) hz0).congr_deriv (by ring)
    have hg1 := (hg_an z (Set.mem_univ z)).differentiableAt.hasDerivAt
    have hg2 := (hg_an.deriv z (Set.mem_univ z)).differentiableAt.hasDerivAt
    refine ((hasDerivAt_cpow_one_sub hz).mul ((hinv.mul hg1).add hg2)).congr_deriv ?_
    dsimp only [Pi.add_apply, Pi.mul_apply]; field_simp [hz0]; ring
  have hf₂'' : deriv (deriv f₂) z = deriv rhs z :=
    Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (Complex.isOpen_slitPlane.mem_nhds hz) hf₂')
  rw [hf₂'', hrhs_deriv.deriv, hf₂' z hz]
  dsimp only [f₂]
  have heq :
      z * (z ^ (1 - c) * ((1 - c) * ((1 - c) - 1) / z ^ 2 * g z +
        2 * (1 - c) / z * deriv g z + deriv (deriv g) z)) +
        (c - z) * (z ^ (1 - c) * ((1 - c) / z * g z + deriv g z)) -
        a * (z ^ (1 - c) * g z) =
      z ^ (1 - c) *
        (z * deriv (deriv g) z + ((2 - c) - z) * deriv g z - (1 + a - c) * g z) := by
    field_simp [hz0]; ring
  rw [heq]
  exact mul_eq_zero_of_right _ (Complex.kummerM_ode (1 + a - c) hc2 z)

/-- **Kummer's differential equation** for `kummerU a c`: for non-integer `c` and
`z ∈ Complex.slitPlane`, $z U''(a; c; z) + (c - z) U'(a; c; z) - a U(a; c; z) = 0$. -/
theorem kummerU_ode (a : ℂ) {c : ℂ} (hc : ∀ k : ℤ, c ≠ k) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    z * deriv (deriv (kummerU a c)) z + (c - z) * deriv (kummerU a c) z -
      a * kummerU a c z = 0 := by
  have hc1 := add_nat_ne_zero_of_ne_int hc
  have hc2 := two_sub_add_nat_ne_zero_of_ne_int hc
  let k₁ := Real.pi / Complex.sin (Real.pi * c) / (Complex.Gamma c * Complex.Gamma (1 + a - c))
  let k₂ := Real.pi / Complex.sin (Real.pi * c) / (Complex.Gamma a * Complex.Gamma (2 - c))
  let f₁ := Complex.kummerM a c
  let f₂ : ℂ → ℂ := fun w ↦ w ^ (1 - c) * Complex.kummerM (1 + a - c) (2 - c) w
  have hf₁_an : AnalyticOnNhd ℂ f₁ Set.univ := Complex.analyticOnNhd_kummerM a hc1
  have hf₂_an : ∀ w ∈ Complex.slitPlane, AnalyticAt ℂ f₂ w := fun w hw ↦
    (analyticAt_id.cpow analyticAt_const hw).mul
      (Complex.analyticOnNhd_kummerM (1 + a - c) hc2 w (Set.mem_univ w))
  have hfun : kummerU a c = fun w ↦ k₁ * f₁ w - k₂ * f₂ w := by
    ext w; rw [kummerU_def]; dsimp only [k₁, k₂, f₁, f₂]; ring
  have hd1 : ∀ w ∈ Complex.slitPlane, deriv (kummerU a c) w = k₁ * deriv f₁ w - k₂ * deriv f₂ w :=
    fun w hw ↦ by
      have hd₁ := (hf₁_an w (Set.mem_univ w)).differentiableAt
      have hd₂ := (hf₂_an w hw).differentiableAt
      rw [hfun, deriv_fun_sub (hd₁.const_mul k₁) (hd₂.const_mul k₂), deriv_const_mul k₁ hd₁,
        deriv_const_mul k₂ hd₂]
  have hd2 : deriv (deriv (kummerU a c)) z = k₁ * deriv (deriv f₁) z - k₂ * deriv (deriv f₂) z := by
    have hev : deriv (kummerU a c) =ᶠ[𝓝 z] fun w ↦ k₁ * deriv f₁ w - k₂ * deriv f₂ w :=
      Filter.eventually_of_mem (Complex.isOpen_slitPlane.mem_nhds hz) hd1
    have hd₁' := (hf₁_an.deriv z (Set.mem_univ z)).differentiableAt
    have hd₂' := (hf₂_an z hz).deriv.differentiableAt
    rw [hev.deriv_eq, deriv_fun_sub (hd₁'.const_mul k₁) (hd₂'.const_mul k₂),
      deriv_const_mul k₁ hd₁', deriv_const_mul k₂ hd₂']
  rw [hd2, hd1 z hz, hfun]
  linear_combination k₁ * Complex.kummerM_ode a hc1 z - k₂ * cpow_mul_kummerM_ode a hc hz

/-- Exact specialization $U(1/2; 3/2; z) = z^{-1/2}$ on $\mathbb{C}$. -/
theorem kummerU_half_three_halves (z : ℂ) :
    kummerU (1 / 2) (3 / 2) z = z ^ (-(1 / 2 : ℂ)) := by
  rw [kummerU_def]
  have hsin : Complex.sin (Real.pi * (3 / 2 : ℂ)) = -1 := by
    rw [show (Real.pi : ℂ) * (3 / 2 : ℂ) = ((Real.pi + Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
    push_cast; ring
  have hGhalf : Complex.Gamma (1 / 2 : ℂ) * Complex.Gamma (1 / 2 : ℂ) = (Real.pi : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq, ← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  rw [show (1 : ℂ) + 1 / 2 - 3 / 2 = 0 by norm_num, show (2 : ℂ) - 3 / 2 = 1 / 2 by norm_num,
    Complex.kummerM_zero_left, Complex.Gamma_zero, mul_zero, div_zero, zero_sub,
    hGhalf, hsin, mul_one, show (1 : ℂ) - 3 / 2 = -(1 / 2 : ℂ) by norm_num]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- Concrete evaluation and differential-equation witness for `kummerU` at $(1/2, 3/2, 1)$. -/
theorem kummerU_witness :
    kummerU (1 / 2) (3 / 2) 1 = 1 ∧
      (1 : ℂ) * deriv (deriv (kummerU (1 / 2) (3 / 2))) 1 +
        ((3 / 2 : ℂ) - 1) * deriv (kummerU (1 / 2) (3 / 2)) 1 -
        (1 / 2 : ℂ) * kummerU (1 / 2) (3 / 2) 1 = 0 := by
  refine ⟨by rw [kummerU_half_three_halves, Complex.one_cpow], ?_⟩
  refine kummerU_ode (1 / 2) (fun k hk ↦ ?_) Complex.one_mem_slitPlane
  have hre := congrArg Complex.re hk
  norm_num at hre
  have h2 : (2 * k : ℤ) = 3 := by exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) = 3)
  omega

end Kummer

/-! ### Section 3: Generalized Laguerre Polynomials -/

section GenLaguerre

/-- Explicit polynomial sum formula for the generalized Laguerre polynomial $L_n^{(\alpha)}(z)$.
-/
theorem genLaguerre_eval_eq_sum {K : Type*} [Field K] [CharZero K]
    (α : K) (n : ℕ) (z : K) :
    (Polynomial.genLaguerre K α n).eval z =
      ∑ m ∈ Finset.range (n + 1),
        (-1 : K) ^ m * Ring.choose (α + n) (n - m) * (z ^ m / (m ! : K)) := by
  rw [Polynomial.genLaguerre_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring

/-- Hypergeometric representation of generalized Laguerre polynomials:
$L_n^{(\alpha)}(z) = \binom{n + \alpha}{n} {}_1F_1(-n; \alpha + 1; z)$ whenever
$\alpha + 1 + k \neq 0$ for all $k < n$. -/
theorem genLaguerre_eval_eq_choose_mul_kummerM (n : ℕ) {α : ℂ}
    (hα : ∀ k < n, α + 1 + k ≠ 0) (z : ℂ) :
    (Polynomial.genLaguerre ℂ α n).eval z =
      Ring.choose (α + n) n * Complex.kummerM (-(n : ℂ)) (α + 1) z := by
  rw [Polynomial.genLaguerre_eval_eq_mul_kummerM n hα z]
  have h1 : (n ! : ℂ) * Ring.multichoose (α + 1) n = (ascPochhammer ℕ n).smeval (α + 1) := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (α + 1) n
  rw [Ring.multichoose_eq, Polynomial.ascPochhammer_smeval_eq_eval,
    show α + 1 + n - 1 = α + n by ring] at h1
  rw [← h1, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

/-- Concrete degree-2 generalized Laguerre evaluation and Kummer bridge witness at
$(\alpha, z) = (1, 2)$. -/
theorem genLaguerre_two_kummerM_witness :
    (Polynomial.genLaguerre ℂ 1 2).eval 2 = -1 ∧
      Ring.choose ((1 : ℂ) + 2) 2 * Complex.kummerM (-2) ((1 : ℂ) + 1) 2 = -1 := by
  have heval : (Polynomial.genLaguerre ℂ 1 2).eval 2 = -1 := by
    rw [Polynomial.eval_genLaguerre_two]; norm_num
  have hbr := genLaguerre_eval_eq_choose_mul_kummerM 2 (α := (1 : ℂ)) (fun k _ h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]) 2
  exact ⟨heval, hbr.symm.trans heval⟩

end GenLaguerre

/-! ### Section 4: Weighted Spaces `C_\alpha` and `C_\alpha^m` -/

section WeightedSpaces

/-- The Dimovski--Luchko weighted space $C_\alpha$ of functions $f : \mathbb{R} \to \mathbb{R}$
admitting a representation $f(x) = x^p f_1(x)$ on $(0, \infty)$ for some $p > \alpha$ and
$f_1 \in C[0, \infty)$. -/
def MemWeightedSpace (α : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ p : ℝ, α < p ∧ ∃ f₁ : ℝ → ℝ, ContinuousOn f₁ (Ici 0) ∧ ∀ x : ℝ, 0 < x → f x = x ^ p * f₁ x

/-- Unfolding lemma for `MemWeightedSpace`. -/
theorem memWeightedSpace_def (α : ℝ) (f : ℝ → ℝ) :
    MemWeightedSpace α f ↔
      ∃ p : ℝ, α < p ∧ ∃ f₁ : ℝ → ℝ, ContinuousOn f₁ (Ici 0) ∧
        ∀ x : ℝ, 0 < x → f x = x ^ p * f₁ x :=
  Iff.rfl

/-- Characterization equivalence for `MemWeightedSpace`. -/
theorem memWeightedSpace_iff {α : ℝ} {f : ℝ → ℝ} :
    MemWeightedSpace α f ↔
      ∃ p : ℝ, α < p ∧ ∃ f₁ : ℝ → ℝ, ContinuousOn f₁ (Ici 0) ∧
        ∀ x : ℝ, 0 < x → f x = x ^ p * f₁ x :=
  Iff.rfl

/-- The higher-order weighted space $C_\alpha^m$ of functions $m$-times continuously
differentiable on $(0, \infty)$ whose $m$-th derivative belongs to $C_\alpha$. -/
def MemWeightedSpaceDeriv (α : ℝ) (m : ℕ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ m f (Ioi 0) ∧ MemWeightedSpace α (iteratedDeriv m f)

/-- Unfolding lemma for `MemWeightedSpaceDeriv`. -/
theorem memWeightedSpaceDeriv_def (α : ℝ) (m : ℕ) (f : ℝ → ℝ) :
    MemWeightedSpaceDeriv α m f ↔
      ContDiffOn ℝ m f (Ioi 0) ∧ MemWeightedSpace α (iteratedDeriv m f) :=
  Iff.rfl

/-- Characterization equivalence for `MemWeightedSpaceDeriv`. -/
theorem memWeightedSpaceDeriv_iff {α : ℝ} {m : ℕ} {f : ℝ → ℝ} :
    MemWeightedSpaceDeriv α m f ↔
      ContDiffOn ℝ m f (Ioi 0) ∧ MemWeightedSpace α (iteratedDeriv m f) :=
  Iff.rfl

/-- Anti-monotonicity in the weight index: if $\alpha \le \beta$, then $C_\beta \subseteq C_\alpha$.
-/
theorem MemWeightedSpace.mono {α β : ℝ} {f : ℝ → ℝ} (hαβ : α ≤ β)
    (hf : MemWeightedSpace β f) : MemWeightedSpace α f :=
  let ⟨p, hp, f₁, hf₁, heq⟩ := hf; ⟨p, lt_of_le_of_lt hαβ hp, f₁, hf₁, heq⟩

/-- Invariance of `MemWeightedSpace` under agreement on $(0, \infty)$. -/
theorem MemWeightedSpace.congr_Ioi {α : ℝ} {f g : ℝ → ℝ}
    (hf : MemWeightedSpace α f) (hfg : ∀ x : ℝ, 0 < x → f x = g x) :
    MemWeightedSpace α g :=
  let ⟨p, hp, f₁, hf₁, heq⟩ := hf; ⟨p, hp, f₁, hf₁, fun x hx ↦ (hfg x hx).symm.trans (heq x hx)⟩

/-- The zero function belongs to $C_\alpha$ for every $\alpha \in \mathbb{R}$. -/
theorem MemWeightedSpace.zero (α : ℝ) : MemWeightedSpace α (0 : ℝ → ℝ) :=
  ⟨α + 1, lt_add_one α, 0, continuousOn_const, fun _ _ ↦ by simp⟩

/-- Closure of $C_\alpha$ under pointwise addition. -/
theorem MemWeightedSpace.add {α : ℝ} {f g : ℝ → ℝ}
    (hf : MemWeightedSpace α f) (hg : MemWeightedSpace α g) :
    MemWeightedSpace α (f + g) := by
  obtain ⟨p, hp, f₁, hf₁, hfeq⟩ := hf
  obtain ⟨q, hq, g₁, hg₁, hgeq⟩ := hg
  let r := min p q
  refine ⟨r, lt_min hp hq, fun x ↦ x ^ (p - r) * f₁ x + x ^ (q - r) * g₁ x,
    ((Real.continuous_rpow_const (sub_nonneg.mpr (min_le_left p q))).continuousOn.mul hf₁).add
      ((Real.continuous_rpow_const (sub_nonneg.mpr (min_le_right p q))).continuousOn.mul hg₁),
    fun x hx ↦ ?_⟩
  dsimp only [Pi.add_apply]
  rw [hfeq x hx, hgeq x hx, mul_add, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hx,
    ← Real.rpow_add hx, add_sub_cancel, add_sub_cancel]

/-- Closure of $C_\alpha$ under scalar multiplication. -/
theorem MemWeightedSpace.smul {α : ℝ} (c : ℝ) {f : ℝ → ℝ} (hf : MemWeightedSpace α f) :
    MemWeightedSpace α (c • f) :=
  let ⟨p, hp, f₁, hf₁, heq⟩ := hf
  ⟨p, hp, fun x ↦ c * f₁ x, continuousOn_const.mul hf₁, fun x hx ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul]; rw [heq x hx]; ring⟩

/-- Every constant function belongs to $C_\alpha$ whenever $\alpha < 0$. -/
theorem MemWeightedSpace.const {α : ℝ} (hα : α < 0) (c : ℝ) :
    MemWeightedSpace α (fun _ : ℝ ↦ c) :=
  ⟨0, hα, fun _ ↦ c, continuousOn_const, fun _ _ ↦ by simp⟩

/-- Power functions $x \mapsto x^p$ belong to $C_\alpha$ whenever $\alpha < p$. -/
theorem MemWeightedSpace.rpow_mem {α p : ℝ} (hp : α < p) :
    MemWeightedSpace α (fun x : ℝ ↦ x ^ p) :=
  ⟨p, hp, fun _ ↦ 1, continuousOn_const, fun _ _ ↦ by simp⟩

/-- Product closure: if $f \in C_\alpha$ and $g \in C_\beta$, then $f g \in C_{\alpha + \beta}$.
-/
theorem MemWeightedSpace.mul {α β : ℝ} {f g : ℝ → ℝ}
    (hf : MemWeightedSpace α f) (hg : MemWeightedSpace β g) :
    MemWeightedSpace (α + β) (f * g) :=
  let ⟨p, hp, f₁, hf₁, hfeq⟩ := hf
  let ⟨q, hq, g₁, hg₁, hgeq⟩ := hg
  ⟨p + q, add_lt_add hp hq, f₁ * g₁, hf₁.mul hg₁, fun x hx ↦ by
    dsimp only [Pi.mul_apply]; rw [hfeq x hx, hgeq x hx, Real.rpow_add hx]; ring⟩

/-- Every function in $C_\alpha$ is continuous on $(0, \infty)$. -/
theorem MemWeightedSpace.continuousOn_Ioi {α : ℝ} {f : ℝ → ℝ} (hf : MemWeightedSpace α f) :
    ContinuousOn f (Ioi 0) := by
  obtain ⟨p, _, f₁, hf₁, heq⟩ := hf
  exact ((ContinuousOn.rpow_const (p := p) continuousOn_id fun _ hx ↦ Or.inl (ne_of_gt hx)).mul
    (hf₁.mono Ioi_subset_Ici_self) : ContinuousOn (fun x : ℝ ↦ x ^ p * f₁ x) (Ioi 0)).congr
    fun x hx ↦ heq x hx

private lemma integrableOn_rpow_mul_sub_rpow_Ioo {α β b : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hb : 0 ≤ b) : IntegrableOn (fun t : ℝ ↦ t ^ α * (b - t) ^ β) (Ioo 0 b) := by
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mp
    (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := 0) (q := b) hα hβ)
  refine h.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [sub_zero, abs_of_pos ht.1, abs_of_neg (sub_neg.mpr ht.2), neg_sub]

/-- Every $f \in C_\alpha$ ($\alpha \ge -1$) is Riemann--Liouville integrable of order $\mu > 0$ at
every $x \ge 0$. -/
theorem MemWeightedSpace.riemannLiouvilleIntegrable {α μ x : ℝ} {f : ℝ → ℝ}
    (hf : MemWeightedSpace α f) (hα : -1 ≤ α) (hμ : 0 < μ) (hx : 0 ≤ x) :
    MeasureTheory.RiemannLiouvilleIntegrable μ 0 f x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact MeasureTheory.riemannLiouvilleIntegrable_of_le le_rfl f
  · have hf_cont := hf.continuousOn_Ioi
    obtain ⟨p, hp, f₁, hf₁, heq⟩ := hf
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf₁.mono (Icc_subset_Ici_self : Icc 0 x ⊆ Ici 0))
    have hG : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
    have hdom : IntegrableOn (fun t : ℝ ↦ (M / Real.Gamma μ) * (t ^ p * (x - t) ^ (μ - 1)))
        (Ioo 0 x) :=
      (integrableOn_rpow_mul_sub_rpow_Ioo (lt_of_le_of_lt hα hp) (by linarith) hx).const_mul _
    have hmeas : AEStronglyMeasurable (fun t ↦ ((x - t) ^ (μ - 1) / Real.Gamma μ) • f t)
        (volume.restrict (Ioo 0 x)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      exact ((((continuousOn_const (s := Ioo 0 x)).sub continuousOn_id).rpow_const
        fun _ ht ↦ Or.inl (sub_ne_zero.mpr ht.2.ne')).div_const _).smul
        (hf_cont.mono fun _ ht ↦ ht.1)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hxt : 0 < x - t := sub_pos.mpr ht.2
    rw [heq t ht.1, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hxt _), abs_of_pos hG,
      abs_of_pos (Real.rpow_pos_of_pos ht.1 _), ← Real.norm_eq_abs (f₁ t)]
    have hle := mul_le_mul_of_nonneg_left (hM t ⟨ht.1.le, ht.2.le⟩) (Real.rpow_nonneg ht.1.le p)
    calc (x - t) ^ (μ - 1) / Real.Gamma μ * (t ^ p * ‖f₁ t‖)
        ≤ (x - t) ^ (μ - 1) / Real.Gamma μ * (t ^ p * M) :=
          mul_le_mul_of_nonneg_left hle (div_nonneg (Real.rpow_nonneg hxt.le _) hG.le)
      _ = M / Real.Gamma μ * (t ^ p * (x - t) ^ (μ - 1)) := by ring

/-- Anti-monotonicity of $C_\alpha^m$ in the weight index $\alpha$. -/
theorem MemWeightedSpaceDeriv.mono {α β : ℝ} {m : ℕ} {f : ℝ → ℝ} (hαβ : α ≤ β)
    (hf : MemWeightedSpaceDeriv β m f) : MemWeightedSpaceDeriv α m f :=
  ⟨hf.1, hf.2.mono hαβ⟩

/-- The zero function belongs to $C_\alpha^m$ for all $\alpha$ and $m$. -/
theorem MemWeightedSpaceDeriv.zero (α : ℝ) (m : ℕ) : MemWeightedSpaceDeriv α m (0 : ℝ → ℝ) :=
  ⟨contDiffOn_const, by have h0 : iteratedDeriv m (0 : ℝ → ℝ) = 0 := by ext x; simp
                        rw [h0]; exact MemWeightedSpace.zero α⟩

/-- Closure of $C_\alpha^m$ under addition. -/
theorem MemWeightedSpaceDeriv.add {α : ℝ} {m : ℕ} {f g : ℝ → ℝ}
    (hf : MemWeightedSpaceDeriv α m f) (hg : MemWeightedSpaceDeriv α m g) :
    MemWeightedSpaceDeriv α m (f + g) :=
  ⟨hf.1.add hg.1, (hf.2.add hg.2).congr_Ioi fun x hx ↦ (iteratedDeriv_add
    ((hf.1 x hx).contDiffAt (isOpen_Ioi.mem_nhds hx))
    ((hg.1 x hx).contDiffAt (isOpen_Ioi.mem_nhds hx))).symm⟩

/-- Closure of $C_\alpha^m$ under scalar multiplication. -/
theorem MemWeightedSpaceDeriv.smul {α : ℝ} {m : ℕ} (c : ℝ) {f : ℝ → ℝ}
    (hf : MemWeightedSpaceDeriv α m f) : MemWeightedSpaceDeriv α m (c • f) :=
  ⟨hf.1.const_smul c, (hf.2.smul c).congr_Ioi fun _ _ ↦ (iteratedDeriv_const_smul_field c f).symm⟩

/-- At order $m = 0$, membership in $C_\alpha^0$ implies membership in $C_\alpha$. -/
theorem MemWeightedSpaceDeriv.memWeightedSpace_of_zero {α : ℝ} {f : ℝ → ℝ}
    (hf : MemWeightedSpaceDeriv α 0 f) : MemWeightedSpace α f := by
  simpa only [MemWeightedSpaceDeriv, iteratedDeriv_zero] using hf.2

/-- Every positive power $x \mapsto x^\beta$ ($\beta > 0$) belongs to $C_{-1}^1$. -/
theorem MemWeightedSpaceDeriv.rpow_mem {β : ℝ} (hβ : 0 < β) :
    MemWeightedSpaceDeriv (-1) 1 (fun x : ℝ ↦ x ^ β) := by
  refine ⟨fun x hx ↦ (Real.contDiffAt_rpow_const_of_ne hx.ne').contDiffWithinAt, ?_⟩
  exact ((MemWeightedSpace.rpow_mem (by linarith : (-1 : ℝ) < β - 1)).smul β).congr_Ioi
    fun x hx ↦ by
      rw [iteratedDeriv_one]
      exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).deriv.symm

/-- Positive non-vacuity witness: $x \mapsto x^{-1/2}$ belongs to $C_{-1}$. -/
theorem rpow_neg_half_memWeightedSpace :
    MemWeightedSpace (-1) (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) :=
  MemWeightedSpace.rpow_mem (by norm_num)

/-- Sharpness witness: $x \mapsto x^{-1}$ does not belong to $C_{-1}$. -/
theorem rpow_neg_one_not_memWeightedSpace :
    ¬ MemWeightedSpace (-1) (fun x : ℝ ↦ x ^ (-1 : ℝ)) := by
  rintro ⟨p, hp, f₁, hf₁, heq⟩
  have hprod : ∀ x : ℝ, 0 < x → x ^ (p + 1) * f₁ x = 1 := fun x hx ↦ by
    calc x ^ (p + 1) * f₁ x = x * (x ^ p * f₁ x) := by rw [Real.rpow_add hx, Real.rpow_one]; ring
      _ = x * x ^ (-1 : ℝ) := by rw [← heq x hx]
      _ = 1 := by rw [Real.rpow_neg_one, mul_inv_cancel₀ hx.ne']
  have hlim1 : Tendsto (fun x : ℝ ↦ x ^ (p + 1) * f₁ x) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with x hx; exact (hprod x hx).symm)
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (p + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 := (Real.continuous_rpow_const (by linarith : 0 ≤ p + 1)).tendsto 0
    rw [Real.zero_rpow (by linarith : p + 1 ≠ 0)] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hf1_lim : Tendsto f₁ (𝓝[>] (0 : ℝ)) (𝓝 (f₁ 0)) :=
    (hf₁ 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  exact one_ne_zero (tendsto_nhds_unique hlim1
    (by simpa only [zero_mul] using hpow.mul hf1_lim))

end WeightedSpaces

/-! ### Section 5: Riemann--Liouville Integral and Caputo Fractional Derivative -/

section FractionalCalculus

/-- Left-sided Caputo fractional derivative $D^\mu f(t)$ anchored at $0$: equal to
$f^{(m)}(t)$ when $\mu = m \in \mathbb{N}$ and $I^{m - \mu} f^{(m)}(t)$ when
$m - 1 < \mu < m$. -/
def caputoFracDeriv (μ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  let m := Nat.ceil (max μ 0)
  if μ = (m : ℝ) then iteratedDeriv m f t else MeasureTheory.caputoDerivOrder m μ 0 f t

/-- Definitional unfolding of `caputoFracDeriv`. -/
theorem caputoFracDeriv_def (μ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    caputoFracDeriv μ f t =
      let m := Nat.ceil (max μ 0)
      if μ = (m : ℝ) then iteratedDeriv m f t else MeasureTheory.caputoDerivOrder m μ 0 f t :=
  rfl

/-- At an integer order $m \in \mathbb{N}$, `caputoFracDeriv (m : ℝ) f t` reduces to
`iteratedDeriv m f t`. -/
@[simp, grind =]
theorem caputoFracDeriv_nat (m : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    caputoFracDeriv (m : ℝ) f t = iteratedDeriv m f t := by
  rw [caputoFracDeriv_def]
  have hm : Nat.ceil (max (m : ℝ) 0) = m := by
    rw [max_eq_left (Nat.cast_nonneg m), Nat.ceil_natCast]
  dsimp only; rw [hm, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- At a non-integer order $m - 1 < \mu < m$ ($m \ge 1$), `caputoFracDeriv μ f t` reduces to
`MeasureTheory.caputoDerivOrder m μ 0 f t`. -/
theorem caputoFracDeriv_of_lt {m : ℕ} (hm : 1 ≤ m) {μ : ℝ} (h1 : (m : ℝ) - 1 < μ)
    (h2 : μ < m) (f : ℝ → ℝ) (t : ℝ) :
    caputoFracDeriv μ f t = MeasureTheory.caputoDerivOrder m μ 0 f t := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hμ0 : 0 ≤ μ := by linarith
  have hceil : Nat.ceil (max μ 0) = m := by
    rw [max_eq_left hμ0, Nat.ceil_eq_iff (Nat.pos_of_ne_zero (by omega)).ne', Nat.cast_pred hm]
    exact ⟨h1, h2.le⟩
  rw [caputoFracDeriv_def]; dsimp only; rw [hceil, ite_eq_right_iff]
  exact fun heq ↦ absurd heq h2.ne

/-- For $\mu > 0$, the Caputo fractional derivative of any constant function vanishes. -/
@[simp]
theorem caputoFracDeriv_const {μ : ℝ} (hμ : 0 < μ) (c t : ℝ) :
    caputoFracDeriv μ (fun _ ↦ c) t = 0 := by
  rw [caputoFracDeriv_def]; dsimp only
  have hm : 1 ≤ Nat.ceil (max μ 0) := Nat.ceil_pos.mpr (lt_of_lt_of_le hμ (le_max_left μ 0))
  split_ifs
  · rw [iteratedDeriv_const, ite_eq_right_iff.mpr (by omega)]
  · exact MeasureTheory.caputoDerivOrder_const hm μ 0 c t

/-- Power rule for the Riemann--Liouville fractional integral anchored at $b$: for $\alpha > 0$,
$\beta > -1$, and $b < x$,
$I_{b^+}^\alpha (t \mapsto (t - b)^\beta)(x) =
\frac{\Gamma(\beta + 1)}{\Gamma(\beta + \alpha + 1)} (x - b)^{\beta + \alpha}$. -/
theorem rlIntegral_sub_rpow_eq {α β b x : ℝ} (hα : 0 < α) (hβ : -1 < β) (hbx : b < x) :
    MeasureTheory.riemannLiouvilleIntegral α b (fun t : ℝ ↦ (t - b) ^ β) x =
      Real.Gamma (β + 1) / Real.Gamma (β + α + 1) * (x - b) ^ (β + α) := by
  rw [MeasureTheory.riemannLiouvilleIntegral_sub_rpow hα hβ hbx, add_comm α β]

/-- Power rule for the Riemann--Liouville fractional integral anchored at $0$: for $\alpha > 0$,
$\beta > -1$, and $0 < x$,
$I_{0^+}^\alpha (t \mapsto t^\beta)(x) =
\frac{\Gamma(\beta + 1)}{\Gamma(\beta + \alpha + 1)} x^{\beta + \alpha}$. -/
theorem rlIntegral_rpow_eq {α β x : ℝ} (hα : 0 < α) (hβ : -1 < β) (hx : 0 < x) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (fun t : ℝ ↦ t ^ β) x =
      Real.Gamma (β + 1) / Real.Gamma (β + α + 1) * x ^ (β + α) := by
  simpa using rlIntegral_sub_rpow_eq hα hβ hx

private lemma iteratedDeriv_rpow_on_Ioi (m : ℕ) (β : ℝ) :
    ∀ x : ℝ, 0 < x →
      iteratedDeriv m (fun s : ℝ ↦ s ^ β) x = (∏ j ∈ Finset.range m, (β - j)) * x ^ (β - m) := by
  induction m with
  | zero => intro x _; simp
  | succ m ih =>
    intro x hx; rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun s : ℝ ↦ s ^ β) =ᶠ[𝓝 x]
        fun s : ℝ ↦ (∏ j ∈ Finset.range m, (β - j)) * s ^ (β - m) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 0, isOpen_Ioi.mem_nhds hx, fun s hs ↦ ih s hs⟩
    have hd := (Real.hasDerivAt_rpow_const (p := β - m) (Or.inl hx.ne')).const_mul
      (∏ j ∈ Finset.range m, (β - j))
    rw [hev.deriv_eq, hd.deriv, Finset.prod_range_succ, Nat.cast_succ,
      show β - ((m : ℝ) + 1) = β - m - 1 by ring]
    ring

private lemma gamma_add_one_eq_prod_mul_gamma (m : ℕ) {β : ℝ} (hβ : (m : ℝ) - 1 < β) :
    Real.Gamma (β + 1) = (∏ j ∈ Finset.range m, (β - j)) * Real.Gamma (β - m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : (m : ℝ) - 1 < β := by push_cast at hβ; linarith
    have hpos : 0 < β - m := by push_cast at hβ; linarith
    rw [ih hm', Finset.prod_range_succ, mul_assoc, Nat.cast_succ,
      show β - ((m : ℝ) + 1) + 1 = β - m by ring, Real.Gamma_add_one hpos.ne']

/-- Power rule for the Caputo fractional derivative: for $m \ge 1$, $m - 1 < \mu \le m$,
$\beta > m - 1$, and $t > 0$,
$D^\mu (s \mapsto s^\beta)(t) =
\frac{\Gamma(\beta + 1)}{\Gamma(\beta + 1 - \mu)} t^{\beta - \mu}$. -/
theorem caputoFracDeriv_rpow {m : ℕ} (hm : 1 ≤ m) {μ β t : ℝ} (h1 : (m : ℝ) - 1 < μ)
    (h2 : μ ≤ m) (hβ : (m : ℝ) - 1 < β) (ht : 0 < t) :
    caputoFracDeriv μ (fun s : ℝ ↦ s ^ β) t =
      Real.Gamma (β + 1) / Real.Gamma (β + 1 - μ) * t ^ (β - μ) := by
  have hGprod := gamma_add_one_eq_prod_mul_gamma m hβ
  have hGβm : Real.Gamma (β - m + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · rw [caputoFracDeriv_nat, iteratedDeriv_rpow_on_Ioi m β t ht, hGprod,
      show β + 1 - (m : ℝ) = β - m + 1 by ring]
    field_simp [hGβm]
  · rw [caputoFracDeriv_of_lt hm h1 hlt, MeasureTheory.caputoDerivOrder_def]
    have hcongr : MeasureTheory.riemannLiouvilleIntegral (m - μ) 0
          (iteratedDeriv m (fun s : ℝ ↦ s ^ β)) t =
        MeasureTheory.riemannLiouvilleIntegral (m - μ) 0
          ((∏ j ∈ Finset.range m, (β - j)) • fun s : ℝ ↦ s ^ (β - m)) t :=
      MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ iteratedDeriv_rpow_on_Ioi m β s hs.1
    rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      rlIntegral_rpow_eq (by linarith) (by linarith) ht,
      show β - m + (m - μ) + 1 = β + 1 - μ by ring,
      show β - m + (m - μ) = β - μ by ring, hGprod]
    field_simp [hGβm]

/-- Order-$1$ power rule for the Caputo fractional derivative: for $0 < \mu \le 1$, $\beta > 0$,
and $t > 0$,
$D^\mu (s \mapsto s^\beta)(t) =
\frac{\Gamma(\beta + 1)}{\Gamma(\beta + 1 - \mu)} t^{\beta - \mu}$. -/
theorem caputoFracDeriv_rpow_order_one {μ β t : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hβ : 0 < β) (ht : 0 < t) :
    caputoFracDeriv μ (fun s : ℝ ↦ s ^ β) t =
      Real.Gamma (β + 1) / Real.Gamma (β + 1 - μ) * t ^ (β - μ) :=
  caputoFracDeriv_rpow (m := 1) le_rfl (by simpa using hμ0) (by simpa using hμ1)
    (by simpa using hβ) ht

/-- Annihilation of low-degree monomials by the Caputo fractional derivative: for $m \ge 1$,
$m - 1 < \mu \le m$, and $k < m$, $D^\mu (s \mapsto s^k)(t) = 0$. -/
theorem caputoFracDeriv_pow_eq_zero {m k : ℕ} (hm : 1 ≤ m) (hk : k < m) {μ : ℝ}
    (h1 : (m : ℝ) - 1 < μ) (h2 : μ ≤ m) (t : ℝ) :
    caputoFracDeriv μ (fun s : ℝ ↦ s ^ k) t = 0 := by
  have hiter : iteratedDeriv m (fun s : ℝ ↦ s ^ k) = 0 := by
    ext s; rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hk, Nat.cast_zero, zero_mul,
      Pi.zero_apply]
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · rw [caputoFracDeriv_nat, hiter, Pi.zero_apply]
  · rw [caputoFracDeriv_of_lt hm h1 hlt, MeasureTheory.caputoDerivOrder_def, hiter,
      MeasureTheory.riemannLiouvilleIntegral_zero]

private lemma clamp_continuous_on_Icc {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ EqOn g f (Icc a b) ∧ ∃ M ≥ 0, ∀ t, ‖g t‖ ≤ M := by
  let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
  have hmem : ∀ t, clamp t ∈ Icc a b := fun t ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨fun t ↦ f (clamp t),
    hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem,
    fun t ht ↦ by simp [clamp, min_eq_right ht.2, max_eq_right ht.1], M,
    (norm_nonneg (f a)).trans (hM a ⟨le_rfl, hab⟩), fun t ↦ hM (clamp t) (hmem t)⟩

/-- Mapping property on weighted spaces: if $f \in C_\alpha$ with $\alpha \ge -1$ and $\mu > 0$,
then $I_{0^+}^\mu f \in C_{\alpha + \mu}$. -/
theorem MemWeightedSpace.rlIntegral_memWeightedSpace {α μ : ℝ} {f : ℝ → ℝ}
    (hf : MemWeightedSpace α f) (hα : -1 ≤ α) (hμ : 0 < μ) :
    MemWeightedSpace (α + μ) (fun t : ℝ ↦ MeasureTheory.riemannLiouvilleIntegral μ 0 f t) := by
  have hf_orig := hf
  obtain ⟨p, hp, f₁, hf₁, heq⟩ := hf
  let w : ℝ → ℝ := fun u ↦ u ^ p * (1 - u) ^ (μ - 1)
  have hw_int : IntegrableOn w (Ioo 0 1) :=
    integrableOn_rpow_mul_sub_rpow_Ioo (lt_of_le_of_lt hα hp) (by linarith) zero_le_one
  let g₁ : ℝ → ℝ := fun t ↦ (Real.Gamma μ)⁻¹ * ∫ u in Ioo (0 : ℝ) 1, w u * f₁ (t * u)
  have hg₁_cont : ContinuousOn g₁ (Ici 0) := by
    intro t₀ ht₀
    have ht₀' : 0 ≤ t₀ := ht₀
    obtain ⟨fext, hfext_cont, hfext_eq, M, _, hfext_le⟩ := clamp_continuous_on_Icc
      (by linarith : (0 : ℝ) ≤ t₀ + 1) (hf₁.mono (Icc_subset_Ici_self : Icc 0 (t₀ + 1) ⊆ Ici 0))
    let ν : Measure ℝ := volume.restrict (Ioo 0 1)
    have hcont_ext : Continuous fun t ↦ (Real.Gamma μ)⁻¹ * ∫ u, w u * fext (t * u) ∂ν := by
      refine continuous_const.mul (continuous_iff_continuousAt.mpr fun t ↦ ?_)
      refine continuousAt_of_dominated
        (Eventually.of_forall fun _ ↦ hw_int.1.mul
          (hfext_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun _ ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          have hw_nn : 0 ≤ w u := mul_nonneg (Real.rpow_nonneg hu.1.le _)
            (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn, mul_comm (w u), ← Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hfext_le _) hw_nn)
        (hw_int.const_mul M) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
      exact continuousAt_const.mul
        (hfext_cont.continuousAt.comp (continuousAt_id.mul continuousAt_const))
    have hev : (fun t ↦ (Real.Gamma μ)⁻¹ * ∫ u, w u * fext (t * u) ∂ν) =ᶠ[𝓝[Ici 0] t₀] g₁ := by
      have hmem : Ico 0 (t₀ + 1) ∈ 𝓝[Ici 0] t₀ := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Iio (t₀ + 1), Iio_mem_nhds (by linarith), fun y hy ↦ ⟨hy.2, hy.1⟩⟩
      filter_upwards [hmem] with t ht
      refine congrArg ((Real.Gamma μ)⁻¹ * ·) (setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_)
      rw [hfext_eq ⟨mul_nonneg ht.1 hu.1.le, (mul_le_of_le_one_right ht.1 hu.2.le).trans ht.2.le⟩]
    exact (hcont_ext.continuousAt.continuousWithinAt).congr_of_eventuallyEq hev.symm
      (hev.eq_of_nhdsWithin ht₀).symm
  refine ⟨p + μ, by linarith, g₁, hg₁_cont, fun t ht ↦ ?_⟩
  dsimp only
  have h1 : MeasureTheory.riemannLiouvilleIntegral μ 0 f t =
      (Real.Gamma μ)⁻¹ * ∫ τ in (0 : ℝ)..t, (t - τ) ^ (μ - 1) * (τ ^ p * f₁ τ) := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
    rw [uIoc_of_le ht.le] at hτ; rw [smul_eq_mul, heq τ hτ.1]; ring
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun τ : ℝ ↦ (t - τ) ^ (μ - 1) * (τ ^ p * f₁ τ)) ht.ne' (a := (0 : ℝ)) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  have h2 : (∫ τ in (0 : ℝ)..t, (t - τ) ^ (μ - 1) * (τ ^ p * f₁ τ)) =
      t * ∫ u in (0 : ℝ)..1, (t - t * u) ^ (μ - 1) * ((t * u) ^ p * f₁ (t * u)) := by
    rw [hsub]; field_simp [ht.ne']
  have h3 : t * ∫ u in (0 : ℝ)..1, (t - t * u) ^ (μ - 1) * ((t * u) ^ p * f₁ (t * u)) =
      t ^ (p + μ) * ∫ u in Ioo (0 : ℝ) 1, w u * f₁ (t * u) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [show t - t * u = t * (1 - u) by ring, Real.mul_rpow ht.le (sub_pos.mpr hu.2).le,
      Real.mul_rpow ht.le hu.1.le]
    have htpow : t * t ^ (μ - 1) * t ^ p = t ^ (p + μ) := by
      nth_rw 1 [← Real.rpow_one t]
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
    dsimp only [w]; linear_combination f₁ (t * u) * u ^ p * (1 - u) ^ (μ - 1) * htpow
  rw [h1, h2, h3]; dsimp only [g₁]; ring

/-- Fractional semigroup property on weighted spaces: if $f \in C_\alpha$ ($\alpha \ge -1$),
$\mu > 0$, $\nu > 0$, and $t \ge 0$, then
$(I_{0^+}^\mu I_{0^+}^\nu f)(t) = (I_{0^+}^{\mu + \nu} f)(t)$. -/
theorem MemWeightedSpace.rlIntegral_semigroup {α μ ν t : ℝ} {f : ℝ → ℝ}
    (hf : MemWeightedSpace α f) (hα : -1 ≤ α) (hμ : 0 < μ) (hν : 0 < ν) (ht : 0 ≤ t) :
    MeasureTheory.riemannLiouvilleIntegral μ 0
        (MeasureTheory.riemannLiouvilleIntegral ν 0 f) t =
      MeasureTheory.riemannLiouvilleIntegral (μ + ν) 0 f t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hf_orig := hf
    obtain ⟨p, hp, f₁, hf₁, heq⟩ := hf
    have hp1 : -1 < p := lt_of_le_of_lt hα hp
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf₁.mono (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0))
    have hGμ := Real.Gamma_pos_of_pos hμ
    have hGν := Real.Gamma_pos_of_pos hν
    let μm : Measure ℝ := volume.restrict (Ioo 0 t)
    let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < q.1}
    have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
    let K : ℝ × ℝ → ℝ := S.indicator fun q ↦
      ((t - q.1) ^ (μ - 1) / Real.Gamma μ) * (((q.1 - q.2) ^ (ν - 1) / Real.Gamma ν) * f q.2)
    have hf_meas : AEStronglyMeasurable f μm :=
      (hf_orig.continuousOn_Ioi.mono (Ioo_subset_Ioi_self : Ioo 0 t ⊆ Ioi 0)).aestronglyMeasurable
        measurableSet_Ioo
    have hK_meas : AEStronglyMeasurable K (μm.prod μm) :=
      AEStronglyMeasurable.indicator
        ((((measurable_const.sub measurable_fst).pow_const _).div_const _).aestronglyMeasurable.mul
          ((((measurable_fst.sub measurable_snd).pow_const _).div_const _).aestronglyMeasurable.mul
            (hf_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))) hS
    have hK_slice_x : ∀ x ∈ Ioo 0 t, ∀ s ∈ Ioo 0 t, K (x, s) = (Ioo 0 x).indicator
        (fun s ↦ ((t - x) ^ (μ - 1) / Real.Gamma μ) *
          (((x - s) ^ (ν - 1) / Real.Gamma ν) * f s)) s := fun x _ s hs ↦ by
      by_cases hsx : s < x
      · have hmem : s ∈ Ioo 0 x := ⟨hs.1, hsx⟩; simp [K, S, hsx, indicator_of_mem hmem]
      · simp [K, S, hsx]
    have hK_int : IntegrableOn K (Ioo 0 t ×ˢ Ioo 0 t) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict, integrable_prod_iff hK_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hint_x : Integrable ((Ioo 0 x).indicator fun s ↦
            ((t - x) ^ (μ - 1) / Real.Gamma μ) *
              (((x - s) ^ (ν - 1) / Real.Gamma ν) * f s)) μm := by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
            Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hx.2.le)]
          simpa [smul_eq_mul] using ((MeasureTheory.riemannLiouvilleIntegrable_iff).mp
            (hf_orig.riemannLiouvilleIntegrable hα hν hx.1.le)).const_mul _
        refine hint_x.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact (hK_slice_x x hx s hs).symm
      · let C : ℝ := M * Real.Gamma (p + 1) / (Real.Gamma μ * Real.Gamma (p + ν + 1))
        refine ((integrableOn_rpow_mul_sub_rpow_Ioo (α := p + ν) (β := μ - 1)
            (by linarith) (by linarith) ht_pos.le).const_mul C).mono'
          hK_meas.norm.integral_prod_right' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have heq_norm : ∫ s, ‖K (x, s)‖ ∂μm = ((t - x) ^ (μ - 1) / Real.Gamma μ) *
            ∫ s in Ioo 0 x, ((x - s) ^ (ν - 1) / Real.Gamma ν) * ‖f s‖ := by
          calc ∫ s, ‖K (x, s)‖ ∂μm
              = ∫ s, (Ioo 0 x).indicator (fun s ↦ ((t - x) ^ (μ - 1) / Real.Gamma μ) *
                  (((x - s) ^ (ν - 1) / Real.Gamma ν) * ‖f s‖)) s ∂μm := by
                refine integral_congr_ae ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                rw [hK_slice_x x hx s hs, norm_indicator_eq_indicator_norm]
                by_cases hsx : s ∈ Ioo 0 x
                · rw [indicator_of_mem hsx, indicator_of_mem hsx, Real.norm_eq_abs, abs_mul,
                    abs_mul, abs_div, abs_div,
                    abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _), abs_of_pos hGμ,
                    abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hsx.2) _), abs_of_pos hGν,
                    Real.norm_eq_abs]
                · simp [indicator_of_notMem hsx]
            _ = _ := by
              rw [integral_indicator measurableSet_Ioo,
                Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hx.2.le),
                integral_const_mul]
        have hf_norm_int : IntegrableOn (fun s ↦ ((x - s) ^ (ν - 1) / Real.Gamma ν) * ‖f s‖)
            (Ioo 0 x) := by
          refine ((MeasureTheory.riemannLiouvilleIntegrable_iff).mp
            (hf_orig.riemannLiouvilleIntegrable hα hν hx.1.le)).norm.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
            abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hGν,
            Real.norm_eq_abs]
        have hdom_s : IntegrableOn (fun s : ℝ ↦ (M / Real.Gamma ν) * (s ^ p * (x - s) ^ (ν - 1)))
            (Ioo 0 x) :=
          (integrableOn_rpow_mul_sub_rpow_Ioo hp1 (by linarith) hx.1.le).const_mul _
        have hinner : ∫ s in Ioo 0 x, ((x - s) ^ (ν - 1) / Real.Gamma ν) * ‖f s‖ ≤
            (M * Real.Gamma (p + 1) / Real.Gamma (p + ν + 1)) * x ^ (p + ν) := by
          have h1 := setIntegral_mono_on hf_norm_int hdom_s measurableSet_Ioo fun s hs ↦ by
            have hxs : 0 < x - s := sub_pos.mpr hs.2
            rw [heq s hs.1, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _),
              ← Real.norm_eq_abs (f₁ s)]
            have hle := mul_le_mul_of_nonneg_left (hM s ⟨hs.1.le, hs.2.le.trans hx.2.le⟩)
              (Real.rpow_nonneg hs.1.le p)
            calc (x - s) ^ (ν - 1) / Real.Gamma ν * (s ^ p * ‖f₁ s‖)
                ≤ (x - s) ^ (ν - 1) / Real.Gamma ν * (s ^ p * M) :=
                  mul_le_mul_of_nonneg_left hle (div_nonneg (Real.rpow_nonneg hxs.le _) hGν.le)
              _ = M / Real.Gamma ν * (s ^ p * (x - s) ^ (ν - 1)) := by ring
          have h2 : ∫ s in Ioo 0 x, (M / Real.Gamma ν) * (s ^ p * (x - s) ^ (ν - 1)) =
              M * MeasureTheory.riemannLiouvilleIntegral ν 0 (fun s : ℝ ↦ s ^ p) x := by
            rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_eq_mul]; ring
          exact h1.trans_eq (by rw [h2, rlIntegral_rpow_eq hν hp1 hx.1]; ring)
        have htx : 0 < t - x := sub_pos.mpr hx.2
        rw [heq_norm]
        calc (t - x) ^ (μ - 1) / Real.Gamma μ *
              ∫ s in Ioo 0 x, ((x - s) ^ (ν - 1) / Real.Gamma ν) * ‖f s‖
            ≤ (t - x) ^ (μ - 1) / Real.Gamma μ *
                ((M * Real.Gamma (p + 1) / Real.Gamma (p + ν + 1)) * x ^ (p + ν)) :=
              mul_le_mul_of_nonneg_left hinner (div_nonneg (Real.rpow_nonneg htx.le _) hGμ.le)
          _ = C * (x ^ (p + ν) * (t - x) ^ (μ - 1)) := by dsimp only [C]; ring
    have hlhs : MeasureTheory.riemannLiouvilleIntegral μ 0
          (MeasureTheory.riemannLiouvilleIntegral ν 0 f) t =
        ∫ x in Ioo 0 t, ∫ s in Ioo 0 t, K (x, s) := by
      rw [MeasureTheory.riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [setIntegral_congr_fun measurableSet_Ioo (hK_slice_x x hx),
        integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hx.2.le),
        integral_const_mul, MeasureTheory.riemannLiouvilleIntegral_def]
      exact congrArg (((t - x) ^ (μ - 1) / Real.Gamma μ) * ·)
        (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_eq_mul])
    have hrhs : ∫ s in Ioo 0 t, ∫ x in Ioo 0 t, K (x, s) =
        MeasureTheory.riemannLiouvilleIntegral (μ + ν) 0 f t := by
      rw [MeasureTheory.riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hslice : ∫ x in Ioo 0 t, K (x, s) = ∫ x in Ioo 0 t, (Ioo s t).indicator
          (fun x ↦ (((t - x) ^ (μ - 1) / Real.Gamma μ) *
            ((x - s) ^ (ν - 1) / Real.Gamma ν)) * f s) x := by
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
        by_cases hsx : s < x
        · have hmem : x ∈ Ioo s t := ⟨hsx, hx.2⟩; simp [K, S, hsx, indicator_of_mem hmem, mul_assoc]
        · simp [K, S, hsx]
      rw [hslice, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le),
        integral_mul_const, smul_eq_mul]
      have hpull : ∫ x in Ioo s t,
            ((t - x) ^ (μ - 1) / Real.Gamma μ) * ((x - s) ^ (ν - 1) / Real.Gamma ν) =
          (Real.Gamma ν)⁻¹ *
            MeasureTheory.riemannLiouvilleIntegral μ s (fun x ↦ (x - s) ^ (ν - 1)) t := by
        rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_eq_mul]; ring
      rw [hpull, rlIntegral_sub_rpow_eq hμ (by linarith) hs.2,
        show ν - 1 + 1 = ν by ring, show ν - 1 + μ + 1 = μ + ν by ring,
        show ν - 1 + μ = μ + ν - 1 by ring]
      field_simp [hGν.ne']
    rw [hlhs, ← setIntegral_prod K hK_int, ← setIntegral_prod_swap,
      setIntegral_prod (fun q : ℝ × ℝ ↦ K q.swap) hK_int.swap]
    exact hrhs

private lemma rlIntegral_one_iteratedDerivWithin_Icc {m k : ℕ} {t y : ℝ} {f : ℝ → ℝ}
    (ht : 0 < t) (hk : k < m) (hf : ContDiffOn ℝ m f (Icc 0 t)) (hy : y ∈ Icc 0 t) :
    MeasureTheory.riemannLiouvilleIntegral 1 0
        (iteratedDerivWithin (k + 1) f (Icc 0 t)) y =
      iteratedDerivWithin k f (Icc 0 t) y - iteratedDerivWithin k f (Icc 0 t) 0 := by
  have hs := uniqueDiffOn_Icc ht
  have hiff := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs (n := m) (f := f)).mp hf
  have hcd1 : ContDiffOn ℝ 1 (iteratedDerivWithin k f (Icc 0 t)) (Icc 0 t) := by
    rw [contDiffOn_one_iff_derivWithin hs]
    exact ⟨hiff.2 k hk, by rw [← iteratedDerivWithin_succ]; exact hiff.1 (k + 1) hk⟩
  rw [MeasureTheory.riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hy.1]
  have hcongr : ∫ τ in (0 : ℝ)..y, iteratedDerivWithin (k + 1) f (Icc 0 t) τ =
      ∫ τ in (0 : ℝ)..y, deriv (iteratedDerivWithin k f (Icc 0 t)) τ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (show volume {τ : ℝ | ¬ τ ≠ y} = 0 by simp)] with τ hτne hτ
    rw [uIoc_of_le hy.1] at hτ
    rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds
      (Icc_mem_nhds hτ.1 ((lt_of_le_of_ne hτ.2 hτne).trans_le hy.2))]
  rw [hcongr]
  exact intervalIntegral.integral_deriv_of_contDiffOn_Icc
    (hcd1.mono (Icc_subset_Icc_right hy.2)) hy.1

private lemma rlIntegral_nat_iteratedDerivWithin_Icc {m r : ℕ} {t y : ℝ} {f : ℝ → ℝ}
    (ht : 0 < t) (hr1 : 1 ≤ r) (hrm : r ≤ m) (hf : ContDiffOn ℝ m f (Icc 0 t))
    (hy : y ∈ Icc 0 t) :
    MeasureTheory.riemannLiouvilleIntegral (r : ℝ) 0
        (iteratedDerivWithin m f (Icc 0 t)) y =
      iteratedDerivWithin (m - r) f (Icc 0 t) y -
        ∑ j ∈ Finset.range r,
          iteratedDerivWithin (m - r + j) f (Icc 0 t) 0 * y ^ j / (j.factorial : ℝ) := by
  induction r generalizing y with
  | zero => omega
  | succ r ih =>
    rcases eq_or_lt_of_le hr1 with h1 | hr1_lt
    · obtain rfl : r = 0 := by omega
      simp only [zero_add, Nat.cast_one, Finset.range_one, Finset.sum_singleton, pow_zero,
        mul_one, Nat.factorial_zero, div_one, add_zero]
      have hm1 : 1 ≤ m := hrm
      nth_rw 1 [← Nat.sub_add_cancel hm1]
      exact rlIntegral_one_iteratedDerivWithin_Icc ht (Nat.sub_lt hm1 zero_lt_one) hf hy
    · have hiff := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv
        (uniqueDiffOn_Icc ht) (n := m) (f := f)).mp hf
      have hsemi := MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral
        one_pos (Nat.cast_pos.mpr (by omega : 1 ≤ r)) (hiff.1 m le_rfl) hy
      rw [show (1 : ℝ) + (r : ℝ) = ((r + 1 : ℕ) : ℝ) by push_cast; ring] at hsemi
      have hcongr : MeasureTheory.riemannLiouvilleIntegral 1 0
            (MeasureTheory.riemannLiouvilleIntegral (r : ℝ) 0
              (iteratedDerivWithin m f (Icc 0 t))) y =
          MeasureTheory.riemannLiouvilleIntegral 1 0
            (iteratedDerivWithin (m - r) f (Icc 0 t) - fun z : ℝ ↦
              ∑ j ∈ Finset.range r,
                iteratedDerivWithin (m - r + j) f (Icc 0 t) 0 * z ^ j / (j.factorial : ℝ)) y :=
        MeasureTheory.riemannLiouvilleIntegral_congr fun z hz ↦
          ih (by omega) (by omega) ⟨hz.1.le, hz.2.le.trans hy.2⟩
      have hfirst : MeasureTheory.riemannLiouvilleIntegral 1 0
            (iteratedDerivWithin (m - r) f (Icc 0 t)) y =
          iteratedDerivWithin (m - (r + 1)) f (Icc 0 t) y -
            iteratedDerivWithin (m - (r + 1)) f (Icc 0 t) 0 := by
        rw [show m - r = m - (r + 1) + 1 by omega]
        exact rlIntegral_one_iteratedDerivWithin_Icc ht (by omega) hf hy
      have hsecond : MeasureTheory.riemannLiouvilleIntegral 1 0
            (fun z : ℝ ↦ ∑ j ∈ Finset.range r,
              iteratedDerivWithin (m - r + j) f (Icc 0 t) 0 * z ^ j / (j.factorial : ℝ)) y =
          ∑ j ∈ Finset.range r,
            iteratedDerivWithin (m - (r + 1) + (j + 1)) f (Icc 0 t) 0 *
              y ^ (j + 1) / ((j + 1).factorial : ℝ) := by
        rw [MeasureTheory.riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hy.1, intervalIntegral.integral_finsetSum
            fun j _ ↦ (by fun_prop : Continuous fun z : ℝ ↦ _).intervalIntegrable 0 y]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hterm : ∫ z in (0 : ℝ)..y,
              iteratedDerivWithin (m - r + j) f (Icc 0 t) 0 * z ^ j / (j.factorial : ℝ) =
            (iteratedDerivWithin (m - r + j) f (Icc 0 t) 0 / (j.factorial : ℝ)) *
              (y ^ (j + 1) / ((j : ℝ) + 1)) := by
          rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow,
            zero_pow (Nat.succ_ne_zero j), sub_zero]
          ring
        rw [hterm, show m - (r + 1) + (j + 1) = m - r + j by omega, Nat.factorial_succ]
        push_cast
        field_simp [(by positivity : (j : ℝ) + 1 ≠ 0), Nat.cast_ne_zero.mpr j.factorial_ne_zero]
      rw [← hsemi, hcongr, MeasureTheory.riemannLiouvilleIntegral_sub
          (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable one_pos
            ((hiff.1 (m - r) (by omega)).mono (Icc_subset_Icc_right hy.2)))
          (MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable one_pos
            (Continuous.continuousOn (by fun_prop))),
        hfirst, hsecond, Finset.sum_range_succ']
      simp only [add_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]; ring

/-- Caputo--Volterra inversion formula on $[0, t]$ for $C^m[0, t]$ functions ($m \ge 1$,
$m - 1 < \alpha \le m$) using right-hand derivatives at $0$:
$(I_{0^+}^\alpha D^\alpha f)(t) = f(t) - \sum_{k=0}^{m-1} f_{[0, t]}^{(k)}(0) \frac{t^k}{k!}$. -/
theorem rlIntegral_caputoFracDeriv_of_contDiffOn_within {m : ℕ} {α t : ℝ} {f : ℝ → ℝ}
    (hm : 1 ≤ m) (hα1 : (m : ℝ) - 1 < α) (hα2 : α ≤ m) (ht : 0 ≤ t)
    (hf : ContDiffOn ℝ m f (Icc 0 t)) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (caputoFracDeriv α f) t =
      f t - ∑ k ∈ Finset.range m,
        iteratedDerivWithin k f (Icc 0 t) 0 * t ^ k / (k.factorial : ℝ) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [MeasureTheory.riemannLiouvilleIntegral_same]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Finset.sum_range_succ']; simp [iteratedDerivWithin_zero]
  · have hgm_cont : ContinuousOn (iteratedDerivWithin m f (Icc 0 t)) (Icc 0 t) :=
      ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (uniqueDiffOn_Icc ht_pos)).mp hf).1
        m le_rfl
    have hopen : ∀ τ ∈ Ioo 0 t, iteratedDeriv m f τ = iteratedDerivWithin m f (Icc 0 t) τ :=
      fun τ hτ ↦ (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht_pos)
        ((hf τ (Ioo_subset_Icc_self hτ)).contDiffAt (Icc_mem_nhds hτ.1 hτ.2))
        (Ioo_subset_Icc_self hτ)).symm
    have hm_int : MeasureTheory.riemannLiouvilleIntegral (m : ℝ) 0
          (iteratedDerivWithin m f (Icc 0 t)) t =
        f t - ∑ k ∈ Finset.range m,
          iteratedDerivWithin k f (Icc 0 t) 0 * t ^ k / (k.factorial : ℝ) := by
      simpa only [Nat.sub_self, iteratedDerivWithin_zero, zero_add, Pi.zero_apply] using
        rlIntegral_nat_iteratedDerivWithin_Icc ht_pos hm le_rfl hf ⟨ht_pos.le, le_rfl⟩
    rcases eq_or_lt_of_le hα2 with rfl | hα_lt
    · rw [MeasureTheory.riemannLiouvilleIntegral_congr
          (fun τ hτ ↦ by rw [caputoFracDeriv_nat, hopen τ hτ]), hm_int]
    · have hcongr : MeasureTheory.riemannLiouvilleIntegral α 0 (caputoFracDeriv α f) t =
          MeasureTheory.riemannLiouvilleIntegral α 0
            (MeasureTheory.riemannLiouvilleIntegral ((m : ℝ) - α) 0
              (iteratedDerivWithin m f (Icc 0 t))) t := by
        refine MeasureTheory.riemannLiouvilleIntegral_congr fun τ hτ ↦ ?_
        rw [caputoFracDeriv_of_lt hm hα1 hα_lt, MeasureTheory.caputoDerivOrder_def]
        exact MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦
          hopen s ⟨hs.1, hs.2.trans hτ.2⟩
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hα_pos : 0 < α := by linarith
      rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral hα_pos
          (sub_pos.mpr hα_lt) hgm_cont ⟨ht_pos.le, le_rfl⟩, add_sub_cancel, hm_int]

private lemma eqOn_iteratedDerivWithin_Ico_of_differentiableAt {m k : ℕ} {t : ℝ} {f : ℝ → ℝ}
    (ht : 0 < t) (hk : k < m) (hf : ContDiffOn ℝ m f (Icc 0 t))
    (hf0 : ∀ j < m - 1, DifferentiableAt ℝ (iteratedDeriv j f) 0) :
    EqOn (iteratedDerivWithin k f (Icc 0 t)) (iteratedDeriv k f) (Ico 0 t) := by
  induction k with
  | zero => intro x _; simp [iteratedDerivWithin_zero, iteratedDeriv_zero]
  | succ k ih =>
    have hih := ih (by omega)
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · have hdw : HasDerivWithinAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f 0) (Ico 0 t) 0 := by
        rw [iteratedDeriv_succ]; exact (hf0 k (by omega)).hasDerivAt.hasDerivWithinAt
      have hdw_icc : HasDerivWithinAt (iteratedDerivWithin k f (Icc 0 t))
          (iteratedDeriv (k + 1) f 0) (Icc 0 t) 0 := by
        refine (hdw.congr (fun y hy ↦ hih hy) (hih ⟨le_rfl, ht⟩)).mono_of_mem_nhdsWithin ?_
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Iio t, Iio_mem_nhds ht, fun y hy ↦ ⟨hy.2.1, hy.1⟩⟩
      rw [iteratedDerivWithin_succ]
      exact hdw_icc.derivWithin (uniqueDiffOn_Icc ht 0 ⟨le_rfl, ht.le⟩)
    · have hcd_at : ContDiffAt ℝ (k + 1) f x :=
        ((hf x ⟨hx_pos.le, hx.2.le⟩).contDiffAt (Icc_mem_nhds hx_pos hx.2)).of_le
          (by exact_mod_cast hk.le)
      exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht) hcd_at ⟨hx_pos.le, hx.2.le⟩

/-- Caputo--Volterra inversion formula for $C^m[0, t]$ functions ($m \ge 1$, $m - 1 < \alpha \le m$)
whose derivatives of order $< m - 1$ are differentiable at $0$:
$(I_{0^+}^\alpha D^\alpha f)(t) = f(t) - \sum_{k=0}^{m-1} f^{(k)}(0) \frac{t^k}{k!}$. -/
theorem rlIntegral_caputoFracDeriv_of_contDiffOn {m : ℕ} {α t : ℝ} {f : ℝ → ℝ}
    (hm : 1 ≤ m) (hα1 : (m : ℝ) - 1 < α) (hα2 : α ≤ m) (ht : 0 ≤ t)
    (hf : ContDiffOn ℝ m f (Icc 0 t))
    (hf0 : ∀ k < m - 1, DifferentiableAt ℝ (iteratedDeriv k f) 0) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (caputoFracDeriv α f) t =
      f t - ∑ k ∈ Finset.range m, iteratedDeriv k f 0 * t ^ k / (k.factorial : ℝ) := by
  rw [rlIntegral_caputoFracDeriv_of_contDiffOn_within hm hα1 hα2 ht hf]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp [iteratedDerivWithin_zero, iteratedDeriv_zero]
  · congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [eqOn_iteratedDerivWithin_Ico_of_differentiableAt ht_pos (Finset.mem_range.mp hk) hf hf0
      ⟨le_rfl, ht_pos⟩]

/-- Order-$1$ Caputo--Volterra inversion formula on $[0, t]$: for $0 < \alpha \le 1$, $t \ge 0$, and
$f \in C^1[0, t]$, $(I_{0^+}^\alpha D^\alpha f)(t) = f(t) - f(0)$. -/
theorem rlIntegral_caputoFracDeriv_of_contDiffOn_one {α t : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 ≤ t) (hf : ContDiffOn ℝ 1 f (Icc 0 t)) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (caputoFracDeriv α f) t = f t - f 0 := by
  simpa using rlIntegral_caputoFracDeriv_of_contDiffOn (m := 1) le_rfl (by simpa using hα0)
    (by simpa using hα1) ht hf (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))

private lemma rlIntegral_one_deriv_of_memWeightedSpaceDeriv_one {t : ℝ} {f : ℝ → ℝ}
    (ht : 0 < t) (hf_cont : ContinuousOn f (Icc 0 t)) (hf_mem : MemWeightedSpaceDeriv (-1) 1 f) :
    MeasureTheory.riemannLiouvilleIntegral 1 0 (deriv f) t = f t - f 0 := by
  have hf_int_uIcc : IntegrableOn (deriv f) (uIcc 0 t) := by
    rw [uIcc_of_le ht.le, integrableOn_Icc_iff_integrableOn_Ioo]
    have hm : MemWeightedSpace (-1) (deriv f) := by simpa only [iteratedDeriv_one] using hf_mem.2
    exact ((MeasureTheory.riemannLiouvilleIntegrable_iff).mp
      (hm.riemannLiouvilleIntegrable le_rfl one_pos ht.le)).congr_fun
      (fun _ _ ↦ by simp [smul_eq_mul]) measurableSet_Ioo
  have hle_icc : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 t] 0 := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT ht]; exact nhdsWithin_mono 0 Ioo_subset_Icc_self
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ f t - f ε) (𝓝[>] 0) (𝓝 (f t - f 0)) :=
    tendsto_const_nhds.sub ((hf_cont 0 ⟨le_rfl, ht.le⟩).tendsto.mono_left hle_icc)
  have hlim_lhs : Tendsto (fun ε : ℝ ↦ ∫ τ in ε..t, deriv f τ) (𝓝[>] 0)
      (𝓝 (∫ τ in (0 : ℝ)..t, deriv f τ)) :=
    ((intervalIntegral.continuousOn_primitive_interval_left hf_int_uIcc 0
      left_mem_uIcc).tendsto).mono_left (by rw [uIcc_of_le ht.le]; exact hle_icc)
  have heq_ev : (fun ε : ℝ ↦ ∫ τ in ε..t, deriv f τ) =ᶠ[𝓝[>] 0] fun ε : ℝ ↦ f t - f ε := by
    filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
    exact intervalIntegral.integral_deriv_of_contDiffOn_Icc
      (hf_mem.1.mono fun _ hτ ↦ lt_of_lt_of_le hε.1 hτ.1) hε.2.le
  rw [MeasureTheory.riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.le]
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' heq_ev.symm)

/-- Order-$1$ Caputo--Volterra inversion formula on weighted spaces $C_{-1}^1$: for
$0 < \alpha \le 1$, $t \ge 0$, $f$ continuous on $[0, t]$, and $f \in C_{-1}^1$,
$(I_{0^+}^\alpha D^\alpha f)(t) = f(t) - f(0)$. -/
theorem rlIntegral_caputoFracDeriv_of_memWeightedSpaceDeriv_one {α t : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 ≤ t) (hf_cont : ContinuousOn f (Icc 0 t))
    (hf_mem : MemWeightedSpaceDeriv (-1) 1 f) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (caputoFracDeriv α f) t = f t - f 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hderiv_mem : MemWeightedSpace (-1) (deriv f) := by
      simpa only [iteratedDeriv_one] using hf_mem.2
    have h1 := rlIntegral_one_deriv_of_memWeightedSpaceDeriv_one ht_pos hf_cont hf_mem
    rcases eq_or_lt_of_le hα1 with rfl | hα_lt
    · rw [MeasureTheory.riemannLiouvilleIntegral_congr fun _ _ ↦ by
        rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, caputoFracDeriv_nat, iteratedDeriv_one], h1]
    · have hcongr : MeasureTheory.riemannLiouvilleIntegral α 0 (caputoFracDeriv α f) t =
          MeasureTheory.riemannLiouvilleIntegral α 0
            (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (deriv f)) t :=
        MeasureTheory.riemannLiouvilleIntegral_congr fun _ _ ↦ by
          rw [caputoFracDeriv_of_lt (m := 1) le_rfl (by simpa using hα0)
              (by simpa using hα_lt),
            MeasureTheory.caputoDerivOrder_one, MeasureTheory.caputoDeriv_def]
      rw [hcongr, hderiv_mem.rlIntegral_semigroup le_rfl hα0 (sub_pos.mpr hα_lt) ht,
        add_sub_cancel, h1]

end FractionalCalculus

/-! ### Section 6: Mittag--Leffler Function -/

section MittagLeffler

/-- Series representation of the one-parameter Mittag--Leffler function $E_\alpha(x)$ for
$\alpha > 0$. -/
theorem mittagLefflerOne_hasSum_paper {α : ℝ} (hα : 0 < α) (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / Real.Gamma (α * n + 1)) (Real.mittagLefflerOne α x) :=
  Real.hasSum_mittagLeffler hα 1 x

/-- Exponential specialization $E_1(x) = e^x$. -/
theorem mittagLefflerOne_one_eq_exp (x : ℝ) : Real.mittagLefflerOne 1 x = Real.exp x :=
  Real.mittagLefflerOne_one x

/-- Strict positivity of $E_\alpha(x)$ on $[0, \infty)$ for $\alpha > 0$. -/
theorem mittagLefflerOne_pos_of_nonneg {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    0 < Real.mittagLefflerOne α x :=
  Real.mittagLefflerOne_pos hα hx

end MittagLeffler

/-! ### Section 7: Daftardar--Gejji and Jafari Method (DJM) -/

section DJM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $m$-th partial sum $\sum_{j=0}^m u_j$ in the Daftardar--Gejji and Jafari method for
$u = f + L(u) + N(u)$. -/
def djmPartialSum (L : E →L[ℝ] E) (N : E → E) (f : E) : ℕ → E
  | 0 => f
  | m + 1 => f + L (djmPartialSum L N f m) + N (djmPartialSum L N f m)

/-- The $i$-th nonlinear decomposition term $G_i$ in the Daftardar--Gejji and Jafari method for
$u = f + L(u) + N(u)$. -/
def djmNonlin (L : E →L[ℝ] E) (N : E → E) (f : E) : ℕ → E
  | 0 => N (djmPartialSum L N f 0)
  | m + 1 => N (djmPartialSum L N f (m + 1)) - N (djmPartialSum L N f m)

/-- The $m$-th series term $u_m$ generated by the Daftardar--Gejji and Jafari method for
$u = f + L(u) + N(u)$. -/
def djmTerm (L : E →L[ℝ] E) (N : E → E) (f : E) : ℕ → E
  | 0 => f
  | m + 1 => L (djmTerm L N f m) + djmNonlin L N f m

/-- Base term $u_0 = f$. -/
@[simp, grind =]
theorem djmTerm_zero (L : E →L[ℝ] E) (N : E → E) (f : E) : djmTerm L N f 0 = f := rfl

/-- Recurrence $u_{m + 1} = L(u_m) + G_m$. -/
@[simp, grind =]
theorem djmTerm_succ (L : E →L[ℝ] E) (N : E → E) (f : E) (m : ℕ) :
    djmTerm L N f (m + 1) = L (djmTerm L N f m) + djmNonlin L N f m := rfl

/-- Base nonlinear decomposition term $G_0 = N(u_0)$. -/
@[simp, grind =]
theorem djmNonlin_zero (L : E →L[ℝ] E) (N : E → E) (f : E) :
    djmNonlin L N f 0 = N (djmTerm L N f 0) := rfl

private lemma sum_djmNonlin_eq_partial (L : E →L[ℝ] E) (N : E → E) (f : E) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), djmNonlin L N f i = N (djmPartialSum L N f m) := by
  induction m with
  | zero => simp [djmNonlin]
  | succ m ih => rw [Finset.sum_range_succ, ih, djmNonlin]; abel

private lemma sum_djmTerm_eq_partial (L : E →L[ℝ] E) (N : E → E) (f : E) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), djmTerm L N f j = djmPartialSum L N f m := by
  induction m with
  | zero => simp [djmPartialSum]
  | succ m ih =>
    rw [Finset.sum_range_succ', djmTerm_zero]
    simp_rw [djmTerm_succ, Finset.sum_add_distrib, ← map_sum]
    rw [ih, sum_djmNonlin_eq_partial, djmPartialSum]; abel

/-- Successive nonlinear decomposition term
$G_{m+1} = N(\sum_{j=0}^{m+1} u_j) - N(\sum_{j=0}^{m} u_j)$. -/
theorem djmNonlin_succ (L : E →L[ℝ] E) (N : E → E) (f : E) (m : ℕ) :
    djmNonlin L N f (m + 1) =
      N (∑ j ∈ Finset.range (m + 2), djmTerm L N f j) -
        N (∑ j ∈ Finset.range (m + 1), djmTerm L N f j) := by
  rw [sum_djmTerm_eq_partial L N f (m + 1), sum_djmTerm_eq_partial L N f m, djmNonlin]

/-- Exact finite telescoping identity $\sum_{i=0}^{m} G_i = N(\sum_{j=0}^{m} u_j)$. -/
theorem sum_djmNonlin_eq (L : E →L[ℝ] E) (N : E → E) (f : E) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), djmNonlin L N f i =
      N (∑ j ∈ Finset.range (m + 1), djmTerm L N f j) := by
  rw [sum_djmNonlin_eq_partial, sum_djmTerm_eq_partial]

/-- Exact finite partial-sum recurrence $\sum_{j=0}^{m+1} u_j = f + L(\sum_{j=0}^m u_j) +
\sum_{i=0}^m G_i$. -/
theorem sum_djmTerm_eq_add_nonlin (L : E →L[ℝ] E) (N : E → E) (f : E) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 2), djmTerm L N f j =
      f + L (∑ j ∈ Finset.range (m + 1), djmTerm L N f j) +
        ∑ i ∈ Finset.range (m + 1), djmNonlin L N f i := by
  rw [sum_djmTerm_eq_partial L N f (m + 1), sum_djmTerm_eq_partial L N f m,
    sum_djmNonlin_eq_partial, djmPartialSum]

/-- Exact finite partial-sum fixed-point recurrence
$\sum_{j=0}^{m+1} u_j = f + L(\sum_{j=0}^m u_j) + N(\sum_{j=0}^m u_j)$. -/
theorem sum_djmTerm_eq (L : E →L[ℝ] E) (N : E → E) (f : E) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 2), djmTerm L N f j =
      f + L (∑ j ∈ Finset.range (m + 1), djmTerm L N f j) +
        N (∑ j ∈ Finset.range (m + 1), djmTerm L N f j) := by
  rw [sum_djmTerm_eq_add_nonlin, sum_djmNonlin_eq]

/-- Fixed-point theorem for the Daftardar--Gejji and Jafari method: if $\sum_{m=0}^\infty u_m$
converges to $u$ and $N$ is continuous at $u$, then $u = f + L(u) + N(u)$. -/
theorem djm_fixedPoint_of_hasSum (L : E →L[ℝ] E) (N : E → E) (f u : E)
    (hu : HasSum (djmTerm L N f) u) (hN : ContinuousAt N u) : u = f + L u + N u := by
  let S : ℕ → E := fun m ↦ ∑ j ∈ Finset.range (m + 1), djmTerm L N f j
  have hS : Tendsto S atTop (𝓝 u) := hu.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hS_shift : Tendsto (fun m ↦ S (m + 1)) atTop (𝓝 u) := hS.comp (tendsto_add_atTop_nat 1)
  have hR : Tendsto (fun m ↦ f + L (S m) + N (S m)) atTop (𝓝 (f + L u + N u)) :=
    (tendsto_const_nhds.add (L.continuous.continuousAt.tendsto.comp hS)).add (hN.tendsto.comp hS)
  rw [show (fun m ↦ S (m + 1)) = fun m ↦ f + L (S m) + N (S m) from
    funext (sum_djmTerm_eq L N f)] at hS_shift
  exact tendsto_nhds_unique hS_shift hR

/-- Non-vacuity witness for the Daftardar--Gejji and Jafari method on $E = \mathbb{R}$ with
$L = 0$, $N(x) = \frac{1}{2} x$, and $f = 1$, giving $u_m = 2^{-m}$ and fixed point $u = 2$. -/
theorem djm_geometric_witness :
    (∀ m : ℕ, djmTerm (0 : ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ (1 / 2 : ℝ) * x) 1 m = (1 / 2 : ℝ) ^ m) ∧
      (HasSum (djmTerm (0 : ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ (1 / 2 : ℝ) * x) 1) 2 ∧
        (2 : ℝ) = 1 + (0 : ℝ →L[ℝ] ℝ) 2 + (1 / 2 : ℝ) * 2) := by
  let N : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x
  have hterm : ∀ m : ℕ, djmTerm (0 : ℝ →L[ℝ] ℝ) N 1 m = (1 / 2 : ℝ) ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => simp
      | succ m =>
        rw [djmTerm_succ, zero_apply, zero_add]
        cases m with
        | zero => simp [N]
        | succ k =>
          rw [djmNonlin_succ, show k + 1 + 1 = (k + 1) + 1 by rfl, Finset.sum_range_succ]
          dsimp only [N]
          rw [mul_add, add_sub_cancel_left, ih (k + 1) (by omega)]
          ring
  have hhas : HasSum (djmTerm (0 : ℝ →L[ℝ] ℝ) N 1) 2 := by
    have hgeom := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hgeom
    exact hgeom.congr_fun hterm
  exact ⟨hterm, hhas,
    djm_fixedPoint_of_hasSum 0 N 1 2 hhas (continuous_const.mul continuous_id).continuousAt⟩

end DJM

end Papers.arxiv_1902_03405
