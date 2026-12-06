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

public import Papers.arxiv_1904_11370.ComparisonTransforms
public import Papers.arxiv_1904_11370.ElementaryTransforms
public import Papers.arxiv_1904_11370.MainProperties
public import Papers.arxiv_1904_11370.SpecialTransforms
public import Papers.arxiv_1904_11370.TableElementary

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_1904_11370.TableComparison

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses

Machine-checked counterexamples on genuine carriers (satisfying every standing and local
assumption of `arXiv:1904.11370v1`) for the discrepancies recorded in
`README.md#formalization-notes`, together with intended-domain non-vacuity checks for the
main existence, derivative, Bromwich inversion, Lerch uniqueness, and Leibniz theorems.

## Main declarations

* `Papers.arxiv_1904_11370.erratum_sec1_fourier_to_laplace`: counterexample to the Section 1
  Fourier-to-Laplace substitution claim (`Template.tex:89–96, 1395`).
* `Papers.arxiv_1904_11370.erratum_sec2_linearity_example`: counterexample to the Section 2
  linearity display (`Template.tex:334`).
* `Papers.arxiv_1904_11370.erratum_property2_scale_factor`,
  `Papers.arxiv_1904_11370.erratum_property2_negative_scale`: counterexamples to Property 2
  and Table 2 Row 4 (`Template.tex:343, 1384`).
* `Papers.arxiv_1904_11370.erratum_property16_numerator`: counterexample to Property 16
  (`Template.tex:697`).
* `Papers.arxiv_1904_11370.erratum_property17_lhs`: counterexample to Property 17
  (`Template.tex:729`).
* `Papers.arxiv_1904_11370.erratum_example4_solution`: counterexample to the printed solution
  of Example 4 (`Template.tex:890`).
* `Papers.arxiv_1904_11370.erratum_table1_row6`, `erratum_table1_row9_laplace`,
  `erratum_table1_row11_columns`, `erratum_table1_row13_columns`,
  `erratum_table1_row15_sumudu`, `erratum_table1_row16_squared`,
  `erratum_table1_row20_sumudu`, `erratum_table1_row22_sumudu`,
  `erratum_table1_row23_shehu`, `erratum_table1_row24_sumudu`,
  `erratum_table1_row28_columns`, `erratum_table1_row30_factor`,
  `erratum_table1_row34_shehu`, `erratum_table2_row5_deriv`: counterexamples to Appendix
  Table 1 and Table 2 discrepancies (`Template.tex:1339–1385`).
* `Papers.arxiv_1904_11370.nonvacuity_theorem1_and_theorem2`,
  `Papers.arxiv_1904_11370.nonvacuity_bromwich_inversion`,
  `Papers.arxiv_1904_11370.nonvacuity_lerch_uniqueness`,
  `Papers.arxiv_1904_11370.nonvacuity_spatial_leibniz`: intended-domain non-vacuity checks.
-/

public section

namespace Papers.arxiv_1904_11370

open Filter MeasureTheory Set Topology

/-! ### Section 1 Fourier/Laplace comparison counterexample -/

/-- Counterexample to the Section 1 claim (`Template.tex:93–96`) that replacing $i\omega$ with
$s$ in Eq. (1.1) turns the Fourier transform $\mathcal{F}[f](\omega) =
\frac{1}{\sqrt{2\pi}} \int_{-\infty}^{\infty} e^{-i\omega t} f(t)\,dt$ directly into Eq. (1.2)
$\pounds[f](s) = \int_{-\infty}^{\infty} e^{-st} f(t)\,dt$ (omitting the normalization factor
$(2\pi)^{-1/2}$), and showing that the two-sided Eq. (1.2) differs from the one-sided Laplace
transform in Table 3 Row 1 (`Template.tex:1395`): on the integrable Gaussian $f(t) = e^{-t^2}$
at $\omega = 0$ ($s = 0$), $\mathcal{F}[f](0) = 1/\sqrt{2} \neq \sqrt{\pi} =
\pounds_{\mathrm{bilat}}[f](0)$ and $\pounds_{\mathrm{bilat}}[f](0) = \sqrt{\pi} \neq
\sqrt{\pi}/2 = \mathcal{L}[f](0)$. -/
theorem erratum_sec1_fourier_to_laplace :
    let f : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2)
    Integrable f ∧
      fourierTransform (fun t ↦ (f t : ℂ)) 0 ≠
        twoSidedLaplaceTransform (fun t ↦ (f t : ℂ)) (Complex.I * (0 : ℝ)) ∧
      (twoSidedLaplaceTransform (fun t ↦ (f t : ℂ)) 0).re ≠
        LaplaceTransform.realLaplaceTransform f 0 := by
  intro f
  have hf_int : Integrable f := by
    simpa [f] using integrable_exp_neg_mul_sq (one_pos : (0 : ℝ) < 1)
  have htwo : twoSidedLaplaceTransform (fun t ↦ (f t : ℂ)) 0 = (Real.sqrt Real.pi : ℂ) := by
    rw [twoSidedLaplaceTransform_def]
    have hcongr : (fun t : ℝ ↦ Complex.exp (-0 * (t : ℂ)) * (f t : ℂ)) =
        fun t : ℝ ↦ ((f t : ℝ) : ℂ) := by
      ext t; simp
    rw [hcongr, integral_complex_ofReal, Complex.ofReal_inj]
    simpa [f, div_one] using integral_gaussian 1
  have htwo_zero : twoSidedLaplaceTransform (fun t ↦ (f t : ℂ)) (Complex.I * (0 : ℝ)) =
      (Real.sqrt Real.pi : ℂ) := by
    simpa using htwo
  have hfour : fourierTransform (fun t ↦ (f t : ℂ)) 0 =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * (Real.sqrt Real.pi : ℂ) := by
    rw [fourierTransform_eq_inv_sqrt_two_pi_mul_twoSidedLaplace, htwo_zero]
  have hlap : LaplaceTransform.realLaplaceTransform f 0 = Real.sqrt Real.pi / 2 := by
    rw [LaplaceTransform.realLaplaceTransform_def]
    have hcongr : (fun t : ℝ ↦ Real.exp (-0 * t) * f t) = f := by
      ext t; simp
    rw [hcongr]
    simpa [f, div_one] using integral_gaussian_Ioi 1
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_pi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pi_pos.ne'
  refine ⟨hf_int, ?_, ?_⟩
  · rw [hfour, htwo_zero]
    intro heq
    have hinv : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ = 1 := by
      have hmul : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * (Real.sqrt Real.pi : ℂ) =
          1 * (Real.sqrt Real.pi : ℂ) := by simpa using heq
      exact mul_right_cancel₀ hsqrt_pi_ne hmul
    have hsq : Real.sqrt (2 * Real.pi) = 1 := by
      rw [← Complex.ofReal_inj, Complex.ofReal_one]
      exact inv_eq_one.mp hinv
    have h2pi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    have h1lt : (1 : ℝ) < Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one h2pi
    linarith
  · rw [htwo, Complex.ofReal_re, hlap]
    linarith

/-! ### Section 2 and Section 3 counterexamples -/

/-- Counterexample to the Section 2 linearity display (`Template.tex:334`), which prints
$5u^2 / (s^2 + (2u)^2)$ instead of $10u^2 / (s^2 + (2u)^2)$: for $v(t) = 3\cos(t) + 5\sin(2t)$
(which lies in `ExpOrderSet` and is continuous on $\mathbb{R}$) at $(s, u) = (1, 1)$, the true
Shehu transform is $7/2$ while the printed formula evaluates to $5/2$. -/
theorem erratum_sec2_linearity_example :
    let v : ℝ → ℝ := fun t ↦ 3 * Real.cos t + 5 * Real.sin (2 * t)
    v ∈ ExpOrderSet ∧ Continuous v ∧
      shehuTransform v 1 1 ≠
        3 * 1 * 1 / ((1 : ℝ) ^ 2 + 1 ^ 2) + 5 * 1 ^ 2 / ((1 : ℝ) ^ 2 + (2 * 1) ^ 2) := by
  refine ⟨?_, by fun_prop, ?_⟩
  · have hcos : (fun t : ℝ ↦ 3 * Real.cos t) ∈ ExpOrderSet := by
      simpa only [one_mul] using mem_expOrderSet_const_mul 3 (mem_expOrderSet_cos 1)
    exact mem_expOrderSet_linear hcos (mem_expOrderSet_const_mul 5 (mem_expOrderSet_sin 2))
  · rw [shehuTransform_three_cos_add_five_sin_two one_pos one_pos]
    norm_num

/-- Counterexample to Property 2 and Table 2 Row 4 (`Template.tex:343, 1384`), which print
$\mathbb{S}[v(\beta t)](s, u) = (u / \beta) V(s / \beta, u)$ instead of
$\beta^{-1} V(s / \beta, u)$: for $v(t) = 1 \in A$, $\beta = 1 > 0$, $s = 1 > 0$, $u = 2 > 0$,
the true transform is $2$ while the printed right-hand side is $4$. -/
theorem erratum_property2_scale_factor :
    let v : ℝ → ℝ := fun _ ↦ 1
    v ∈ ExpOrderSet ∧ (fun t ↦ v (1 * t)) ∈ ExpOrderSet ∧
      shehuTransform (fun t ↦ v (1 * t)) 1 2 ≠
        ((2 : ℝ) / 1) * shehuTransform v (1 / 1) 2 := by
  refine ⟨mem_expOrderSet_one, mem_expOrderSet_comp_mul one_pos mem_expOrderSet_one, ?_⟩
  simp only [div_one, shehuTransform_one one_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Counterexample showing that Property 2 (`Template.tex:340–343`) requires $\beta > 0$, even
with the corrected factor $\beta^{-1}$: for $v(t) = e^{-2t^2} \in A$ and $\beta = -1$, both
$v((-1)t)$ at $(1, 1)$ and $v$ at $(-1, 1)$ are Shehu integrable, yet
$\mathbb{S}[v(-t)](1, 1) > 0 > (-1)^{-1} \mathbb{S}[v](-1, 1)$. -/
theorem erratum_property2_negative_scale :
    let v : ℝ → ℝ := fun t ↦ Real.exp (-2 * t ^ 2)
    v ∈ ExpOrderSet ∧ (fun t ↦ v ((-1) * t)) ∈ ExpOrderSet ∧
      ShehuIntegrable (fun t ↦ v ((-1) * t)) 1 1 ∧ ShehuIntegrable v (-1) 1 ∧
      shehuTransform (fun t ↦ v ((-1) * t)) 1 1 ≠
        ((-1 : ℝ)⁻¹) * shehuTransform v (1 / (-1)) 1 := by
  intro v
  have hv_mem : v ∈ ExpOrderSet := by
    rw [mem_expOrderSet_iff]
    refine ⟨2, 1, 1, by norm_num, one_pos, one_pos, ?_, ?_⟩ <;>
    · intro t _
      have hle : Real.exp (-2 * t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      rw [abs_of_pos (Real.exp_pos _), div_one]
      linarith [Real.one_le_exp (abs_nonneg t)]
  have hv_neg_eq : (fun t : ℝ ↦ v ((-1) * t)) = v := by
    ext t; dsimp only [v]; ring_nf
  have hquad : ∀ t : ℝ, t + -2 * t ^ 2 ≤ 1 + (-1) * t := fun t ↦ by
    nlinarith [sq_nonneg (t - 1 / 2)]
  have hint_pos : ShehuIntegrable v 1 1 := by
    rw [shehuIntegrable_iff]
    refine (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    dsimp only [v]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    have hle : Real.exp (-2 * t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    simpa [div_one] using mul_le_mul_of_nonneg_left hle (Real.exp_pos (-1 * t)).le
  have hint_neg : ShehuIntegrable v (-1) 1 := by
    rw [shehuIntegrable_iff]
    refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (Real.exp 1)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    dsimp only [v]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    simpa [div_one] using hquad t
  have hpos_int : ∀ s : ℝ, ShehuIntegrable v s 1 → 0 < shehuTransform v s 1 := by
    intro s hs
    rw [shehuTransform_eq_integral]
    have hsub : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t / 1) * v t) (Ioo 0 1) :=
      (shehuIntegrable_iff.mp hs).mono_set Ioo_subset_Ioi_self
    have hge : (∫ t in Ioo (0 : ℝ) 1, Real.exp (-s * t / 1) * v t) ≤
        ∫ t in Ioi (0 : ℝ), Real.exp (-s * t / 1) * v t :=
      setIntegral_mono_set (shehuIntegrable_iff.mp hs)
        (ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (Ioo_subset_Ioi_self.eventuallySubset)
    have hstrict : 0 < ∫ t in Ioo (0 : ℝ) 1, Real.exp (-s * t / 1) * v t := by
      refine setIntegral_pos_iff_support_of_nonneg_ae ?_ hsub |>.mpr ?_
      · exact ae_of_all _ fun t ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      · have hsup : Function.support (fun t : ℝ ↦ Real.exp (-s * t / 1) * v t) = Set.univ := by
          ext t; simp [v, (Real.exp_pos _).ne']
        rw [hsup, Set.univ_inter, Real.volume_Ioo]
        norm_num
    exact hstrict.trans_le hge
  refine ⟨hv_mem, by rwa [hv_neg_eq], by rwa [hv_neg_eq], hint_neg, ?_⟩
  rw [hv_neg_eq, show (1 : ℝ) / (-1) = -1 by norm_num]
  have h1 := hpos_int 1 hint_pos
  have h2 := hpos_int (-1) hint_neg
  linarith

/-- Counterexample to Property 16 (`Template.tex:697`), which prints numerator $u(s - \alpha u)$
instead of $u(s - \beta u)$: for $\alpha = 1$, $\beta = 2$, $s = 3$, $u = 1$ ($\beta u < s$),
the true Shehu transform of $e^{2t}\cos(t)$ is $1/2$ while the printed formula gives $1$. -/
theorem erratum_property16_numerator :
    (fun t : ℝ ↦ Real.exp (2 * t) * Real.cos (1 * t)) ∈ ExpOrderSet ∧
      shehuTransform (fun t : ℝ ↦ Real.exp (2 * t) * Real.cos (1 * t)) 3 1 ≠
        1 * (3 - 1 * 1) / ((3 - 2 * 1) ^ 2 + 1 ^ 2 * 1 ^ 2) := by
  refine ⟨mem_expOrderSet_exp_mul_cos 2 1, ?_⟩
  rw [shehuTransform_exp_mul_cos one_pos (by norm_num : (2 : ℝ) * 1 < 3) 1]
  norm_num

/-- Counterexample to Property 17 display (`Template.tex:729`), where the left-hand side omits
$\exp(\beta t) -$ and prints $\mathbb{S}[\exp(\alpha t)/(\beta - \alpha)]$: for $\alpha = 1$,
$\beta = 2$, $s = 4$, $u = 1$, the left-hand side equals $1/3$ while the right-hand side equals
$1/6$. -/
theorem erratum_property17_lhs :
    (fun t : ℝ ↦ Real.exp (1 * t) / (2 - 1)) ∈ ExpOrderSet ∧
      shehuTransform (fun t : ℝ ↦ Real.exp (1 * t) / (2 - 1)) 4 1 ≠
        (1 : ℝ) ^ 2 / ((4 - 1 * 1) * (4 - 2 * 1)) := by
  have heq : (fun t : ℝ ↦ Real.exp (1 * t) / (2 - 1)) = fun t ↦ Real.exp (1 * t) := by
    ext t; norm_num
  refine ⟨by rw [heq]; exact mem_expOrderSet_exp 1, ?_⟩
  rw [heq, shehuTransform_exp one_pos (by norm_num : (1 : ℝ) * 1 < 4)]
  norm_num

/-! ### Section 4 Example 4 counterexample -/

/-- Counterexample to the printed solution of Example 4 (`Template.tex:890`),
$v_{\mathrm{paper}}(t) = \frac{1}{3} e^{-t} \sin(t) + \frac{2}{3} e^{-t} \sin(2t)$: it violates
the initial condition $v'(0) = 1$ (giving $v_{\mathrm{paper}}'(0) = 5/3 \neq 1$) and its Shehu
transform at $(s, u) = (1, 1)$ equals $7/30 \neq 3/20$, disagreeing with `eq4.19`. -/
theorem erratum_example4_solution :
    let v : ℝ → ℝ := fun t ↦
      (1 / 3 : ℝ) * Real.exp (-t) * Real.sin t + (2 / 3 : ℝ) * Real.exp (-t) * Real.sin (2 * t)
    v ∈ ExpOrderSet ∧ deriv v 0 = 5 / 3 ∧ deriv v 0 ≠ 1 ∧
      shehuTransform v 1 1 ≠
        (1 / 3 : ℝ) * (1 ^ 2 / ((1 + 1) ^ 2 + 1 ^ 2)) +
          (2 / 3 : ℝ) * (1 ^ 2 / ((1 + 1) ^ 2 + (2 * 1) ^ 2)) := by
  intro v
  have hmem : v ∈ ExpOrderSet := by
    have h1 : (fun t : ℝ ↦ (1 / 3 : ℝ) * (Real.exp ((-1) * t) * Real.sin (1 * t))) ∈
        ExpOrderSet := mem_expOrderSet_const_mul (1 / 3) (mem_expOrderSet_exp_mul_sin (-1) 1)
    have h2 : (fun t : ℝ ↦ (2 / 3 : ℝ) * (Real.exp ((-1) * t) * Real.sin (2 * t))) ∈
        ExpOrderSet := mem_expOrderSet_const_mul (2 / 3) (mem_expOrderSet_exp_mul_sin (-1) 2)
    have heq : v = fun t ↦ (1 / 3 : ℝ) * (Real.exp ((-1) * t) * Real.sin (1 * t)) +
        (2 / 3 : ℝ) * (Real.exp ((-1) * t) * Real.sin (2 * t)) := by
      ext t; dsimp only [v]; simp only [neg_one_mul, one_mul]; ring
    rw [heq]; exact mem_expOrderSet_add h1 h2
  have hderiv0 : HasDerivAt v (5 / 3) 0 := by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
    have hsin1 : HasDerivAt (fun t : ℝ ↦ Real.sin t) 1 0 := by
      simpa using Real.hasDerivAt_sin (0 : ℝ)
    have hsin2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) 2 0 := by
      have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
      simpa using h2t.sin
    have ht1 : HasDerivAt (fun t : ℝ ↦ (1 / 3 : ℝ) * Real.exp (-t) * Real.sin t) (1 / 3) 0 := by
      have h := ((hexp.const_mul (1 / 3 : ℝ)).mul hsin1)
      convert h using 1; norm_num
    have ht2 : HasDerivAt (fun t : ℝ ↦ (2 / 3 : ℝ) * Real.exp (-t) * Real.sin (2 * t))
        (4 / 3) 0 := by
      have h := ((hexp.const_mul (2 / 3 : ℝ)).mul hsin2)
      convert h using 1; norm_num
    convert ht1.add ht2 using 1; norm_num
  have htr : shehuTransform v 1 1 = 7 / 30 := by
    have hlin := shehuTransform_linear (1 / 3 : ℝ) (2 / 3 : ℝ)
      (shehuIntegrable_exp_mul_sin one_pos (by norm_num : (-1 : ℝ) * 1 < 1) 1)
      (shehuIntegrable_exp_mul_sin one_pos (by norm_num : (-1 : ℝ) * 1 < 1) 2)
    have hcongr : shehuTransform v 1 1 =
        shehuTransform (fun t : ℝ ↦ (1 / 3 : ℝ) * (Real.exp ((-1) * t) * Real.sin (1 * t)) +
          (2 / 3 : ℝ) * (Real.exp ((-1) * t) * Real.sin (2 * t))) 1 1 :=
      shehuTransform_congr fun t _ ↦ by dsimp only [v]; simp only [neg_one_mul, one_mul]; ring
    rw [hcongr, hlin,
      shehuTransform_exp_mul_sin one_pos (by norm_num : (-1 : ℝ) * 1 < 1) 1,
      shehuTransform_exp_mul_sin one_pos (by norm_num : (-1 : ℝ) * 1 < 1) 2]
    norm_num
  refine ⟨hmem, hderiv0.deriv, ?_, ?_⟩
  · rw [hderiv0.deriv]; norm_num
  · rw [htr]; norm_num

/-! ### Appendix Table 1 and Table 2 counterexamples -/

/-- Table 1 Row 6 (`Template.tex:1339`): all four columns drop $\alpha^2$ from the transform of
$\cosh(\alpha t)$. Checked at $\alpha = 2$, $s = 3$, $u = 1$ (Shehu/Natural/Laplace:
$3/5 \neq 3/8$) and $\alpha = 2$, $u = 1/3$ (Sumudu: $9/5 \neq 9/8$). -/
theorem erratum_table1_row6 :
    shehuTransform (fun t : ℝ ↦ Real.cosh (2 * t)) 3 1 ≠
        1 * 3 / ((3 : ℝ) ^ 2 - 1 ^ 2) ∧
      naturalTransform (fun t : ℝ ↦ Real.cosh (2 * t)) 3 1 ≠
        3 / ((3 : ℝ) ^ 2 - 1 ^ 2) ∧
      sumuduTransform (fun t : ℝ ↦ Real.cosh (2 * t)) (1 / 3) ≠
        1 / (1 - (1 / 3 : ℝ) ^ 2) ∧
      LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.cosh (2 * t)) 3 ≠
        3 / ((3 : ℝ) ^ 2 - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [shehuTransform_cosh one_pos (by norm_num : |(2 : ℝ)| * 1 < 3)]; norm_num
  · rw [naturalTransform_cosh one_pos (by norm_num : |(2 : ℝ)| * 1 < 3)]; norm_num
  · rw [sumuduTransform_cosh (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : |(2 : ℝ)| * (1 / 3) < 1)]; norm_num
  · rw [realLaplaceTransform_cosh (by norm_num : |(2 : ℝ)| < 3)]; norm_num

/-- Table 1 Row 9 (`Template.tex:1342`), Laplace column: prints $1 / (s^2 + 1)$ instead of
$s / (s^2 + 1)$ for $\cos(t)$. At $s = 2$, $\mathcal{L}[\cos](2) = 2/5 \neq 1/5$. -/
theorem erratum_table1_row9_laplace :
    LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.cos t) 2 ≠
      1 / ((2 : ℝ) ^ 2 + 1) := by
  rw [← shehuTransform_u_one, shehuTransform_cos_one (by norm_num) one_pos]
  norm_num

/-- Table 1 Row 11 (`Template.tex:1344`), Natural, Sumudu, and Laplace columns: all three
include an extraneous factor $\alpha$ (and Sumudu an extraneous $u$) for $\sinh(\alpha t)/\alpha$.
Checked at $\alpha = 2$, $s = 3$, $u = 1$ (Natural/Laplace) and $\alpha = 2$, $u = 1/3$
(Sumudu). -/
theorem erratum_table1_row11_columns :
    naturalTransform (fun t : ℝ ↦ Real.sinh (2 * t) / 2) 3 1 ≠
        2 * 1 / ((3 : ℝ) ^ 2 - 2 ^ 2 * 1 ^ 2) ∧
      sumuduTransform (fun t : ℝ ↦ Real.sinh (2 * t) / 2) (1 / 3) ≠
        2 * (1 / 3 : ℝ) ^ 2 / (1 - 2 ^ 2 * (1 / 3 : ℝ) ^ 2) ∧
      LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.sinh (2 * t) / 2) 3 ≠
        2 / ((3 : ℝ) ^ 2 - 2 ^ 2) := by
  have hnat : naturalTransform (fun t : ℝ ↦ Real.sinh (2 * t) / 2) 3 1 = 1 / 5 := by
    rw [naturalTransform_eq_inv_mul_shehuTransform,
      shehuTransform_sinh_div one_pos (by norm_num : |(2 : ℝ)| * 1 < 3) (by norm_num)]
    norm_num
  have hsum : sumuduTransform (fun t : ℝ ↦ Real.sinh (2 * t) / 2) (1 / 3) = 3 / 5 := by
    rw [sumuduTransform_eq_inv_mul_shehuTransform,
      shehuTransform_sinh_div (by norm_num : (0 : ℝ) < 1 / 3)
        (by norm_num : |(2 : ℝ)| * (1 / 3) < 1) (by norm_num)]
    norm_num
  have hlap : LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.sinh (2 * t) / 2) 3 =
      1 / 5 := by
    rw [← shehuTransform_u_one,
      shehuTransform_sinh_div one_pos (by norm_num : |(2 : ℝ)| * 1 < 3) (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [hnat]; norm_num
  · rw [hsum]; norm_num
  · rw [hlap]; norm_num

/-- Table 1 Row 13 (`Template.tex:1346`), Sumudu and Laplace columns: Sumudu retains an
unsubstituted $s$ in the denominator and Laplace retains an unsubstituted $u$. -/
theorem erratum_table1_row13_columns :
    sumuduTransform (fun t : ℝ ↦ Real.exp (1 * t) * Real.cosh (1 * t)) (1 / 3) ≠
        (1 - 1 * (1 / 3 : ℝ)) / ((4 - 1 * (1 / 3 : ℝ)) ^ 2 - 1 ^ 2 * (1 / 3 : ℝ) ^ 2) ∧
      LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ Real.exp (1 * t) * Real.cosh (1 * t)) 4 ≠
        (4 - 1 : ℝ) / ((4 - 1 * 2) ^ 2 - 1 ^ 2) := by
  have hsum : sumuduTransform (fun t : ℝ ↦ Real.exp (1 * t) * Real.cosh (1 * t)) (1 / 3) = 2 := by
    rw [sumuduTransform_eq_inv_mul_shehuTransform,
      shehuTransform_exp_mul_cosh (by norm_num : (0 : ℝ) < 1 / 3)
        (by norm_num : (1 + |(1 : ℝ)|) * (1 / 3) < 1)]
    norm_num
  have hlap : LaplaceTransform.realLaplaceTransform
      (fun t : ℝ ↦ Real.exp (1 * t) * Real.cosh (1 * t)) 4 = 3 / 8 := by
    rw [← shehuTransform_u_one,
      shehuTransform_exp_mul_cosh one_pos (by norm_num : (1 + |(1 : ℝ)|) * 1 < 4)]
    norm_num
  exact ⟨by rw [hsum]; norm_num, by rw [hlap]; norm_num⟩

/-- Table 1 Row 15 (`Template.tex:1348`), Sumudu column: prints $u^3 / (1 + \alpha^2 u^2)^2$
instead of $u^2 / (1 + \alpha^2 u^2)^2$ for $t \sin(\alpha t) / (2\alpha)$. At $\alpha = 1$,
$u = 2$, the true Sumudu transform is $4/25 \neq 8/25$. -/
theorem erratum_table1_row15_sumudu :
    sumuduTransform (fun t : ℝ ↦ t * Real.sin (1 * t) / (2 * 1)) 2 ≠
      (2 : ℝ) ^ 3 / (1 + 1 ^ 2 * 2 ^ 2) ^ 2 := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform,
    shehuTransform_mul_sin_div one_pos (by norm_num : (0 : ℝ) < 2) one_ne_zero]
  norm_num

/-- Table 1 Row 16 (`Template.tex:1349`): all four columns erroneously square
$(s^2 - \alpha^2 u^2)$ (resp. $1 - \alpha^2 u^2$ and $s^2 - \alpha^2$) in the numerator for
$t \cos(\alpha t)$. Checked at $\alpha = 1$, $s = 2$, $u = 1$ (Shehu/Natural/Laplace:
$3/25 \neq 9/25$) and $\alpha = 1$, $u = 2$ (Sumudu: $-6/25 \neq 18/25$). -/
theorem erratum_table1_row16_squared :
    shehuTransform (fun t : ℝ ↦ t * Real.cos (1 * t)) 2 1 ≠
        1 ^ 2 * ((2 : ℝ) ^ 2 - 1 ^ 2 * 1 ^ 2) ^ 2 / ((2 : ℝ) ^ 2 + 1 ^ 2 * 1 ^ 2) ^ 2 ∧
      naturalTransform (fun t : ℝ ↦ t * Real.cos (1 * t)) 2 1 ≠
        1 * ((2 : ℝ) ^ 2 - 1 ^ 2 * 1 ^ 2) ^ 2 / ((2 : ℝ) ^ 2 + 1 ^ 2 * 1 ^ 2) ^ 2 ∧
      sumuduTransform (fun t : ℝ ↦ t * Real.cos (1 * t)) 2 ≠
        2 * (1 - 1 ^ 2 * (2 : ℝ) ^ 2) ^ 2 / (1 + 1 ^ 2 * 2 ^ 2) ^ 2 ∧
      LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ t * Real.cos (1 * t)) 2 ≠
        ((2 : ℝ) ^ 2 - 1 ^ 2) ^ 2 / ((2 : ℝ) ^ 2 + 1 ^ 2) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [shehuTransform_mul_cos (by norm_num) one_pos 1]; norm_num
  · rw [naturalTransform_mul_cos (by norm_num) one_pos 1]; norm_num
  · rw [sumuduTransform_mul_cos (by norm_num : (0 : ℝ) < 2) 1]; norm_num
  · rw [realLaplaceTransform_mul_cos (by norm_num) 1]; norm_num

/-- Table 1 Row 20 (`Template.tex:1353`), Sumudu column: prints $u^2 / (1 - \alpha u)^2$ instead
of $u / (1 - \alpha u)^2$ for $t\sinh(\alpha t) + t\cosh(\alpha t)$. At $\alpha = 1$, $u = 1/2$,
the true Sumudu transform is $2 \neq 1$. -/
theorem erratum_table1_row20_sumudu :
    sumuduTransform (fun t : ℝ ↦ t * Real.sinh (1 * t) + t * Real.cosh (1 * t)) (1 / 2) ≠
      (1 / 2 : ℝ) ^ 2 / (1 - 1 * (1 / 2 : ℝ)) ^ 2 := by
  rw [sumuduTransform_eq_inv_mul_shehuTransform,
    shehuTransform_mul_sinh_add_cosh (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 : ℝ) * (1 / 2) < 1)]
  norm_num

/-- Table 1 Row 22 (`Template.tex:1355`), Sumudu column: prints $\arctan(u\sqrt{\alpha^2})$,
which drops the sign of $\alpha$ when $\alpha < 0$. At $\alpha = -1$, $u = 1$, the true Sumudu
transform is $\arctan(-1) < 0 < \arctan(1\sqrt{(-1)^2})$. -/
theorem erratum_table1_row22_sumudu :
    sumuduTransform (fun t : ℝ ↦ Real.sineIntegral ((-1) * t)) 1 ≠
      Real.arctan (1 * √((-1 : ℝ) ^ 2)) := by
  rw [sumuduTransform_sineIntegral one_pos, show (-1 : ℝ) * 1 = -1 by norm_num]
  have h1 : Real.arctan (-1 : ℝ) < 0 := by
    rw [Real.arctan_neg]; exact neg_lt_zero.mpr (Real.arctan_pos.mpr one_pos)
  have h2 : 0 < Real.arctan (1 * √((-1 : ℝ) ^ 2)) := by
    have : (1 : ℝ) * √((-1 : ℝ) ^ 2) = 1 := by norm_num
    rw [this]; exact Real.arctan_pos.mpr one_pos
  linarith

/-- Table 1 Row 23 (`Template.tex:1356`), Shehu column: prints
$-\frac{u}{2s}\log((s^2 + \alpha^2)/\alpha^2)$, omitting the factor $u^2$ inside the logarithm.
At $\alpha = 1$, $s = 1$, $u = 2$, the true value is $-\log(5/4) \neq -\log(2)$. -/
theorem erratum_table1_row23_shehu :
    shehuTransform (fun t : ℝ ↦ Real.cosineIntegral (1 * t)) 1 2 ≠
      -(2 / (2 * 1 : ℝ)) * Real.log (((1 : ℝ) ^ 2 + 1 ^ 2) / 1 ^ 2) := by
  rw [shehuTransform_cosineIntegral one_pos (by norm_num : (0 : ℝ) < 2) one_ne_zero]
  intro heq
  have hlog : Real.log (5 / 4 : ℝ) = Real.log 2 := by
    have h1 : (2 / (2 * 1) : ℝ) = 1 := by norm_num
    have h2 : ((1 : ℝ) ^ 2 + 1 ^ 2 * 2 ^ 2) / (1 ^ 2 * 2 ^ 2) = 5 / 4 := by norm_num
    have h3 : ((1 : ℝ) ^ 2 + 1 ^ 2) / 1 ^ 2 = 2 := by norm_num
    rw [h1, h2, h3] at heq
    linarith
  have := Real.log_injOn_pos (by norm_num : (5 / 4 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) hlog
  norm_num at this

/-- Table 1 Row 24 (`Template.tex:1357`), Sumudu column: omits the leading minus sign for
$\mathrm{Ei}(\alpha t)$, printing $\log((\alpha u - 1)/(\alpha u))$ instead of
$-\log((\alpha u - 1)/(\alpha u))$. At $\alpha = -1$, $u = 1$, the true value is $-\log 2 < 0 <
\log 2$. -/
theorem erratum_table1_row24_sumudu :
    sumuduTransform (fun t : ℝ ↦ Real.cauchyExpIntegral ((-1) * t)) 1 ≠
      Real.log (((-1 : ℝ) * 1 - 1) / ((-1 : ℝ) * 1)) := by
  rw [sumuduTransform_cauchyExpIntegral_neg one_pos (by norm_num : (-1 : ℝ) < 0)]
  have harg : ((-1 : ℝ) * 1 - 1) / ((-1 : ℝ) * 1) = 2 := by norm_num
  rw [harg]
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- Table 1 Row 28 (`Template.tex:1361`), Natural and Sumudu columns: the Natural column prints
$u^3$ instead of $u^2$ inside $(3s^2 - \alpha^2 u^2)$, and the Sumudu column negates the
numerator to $(-3 + \alpha^2 u^2)$. -/
theorem erratum_table1_row28_columns :
    naturalTransform (fun t : ℝ ↦ t ^ 2 * Real.sin (1 * t) / (2 * 1)) 1 2 ≠
        (2 : ℝ) ^ 3 * (3 * 1 ^ 2 - 1 ^ 2 * 2 ^ 3) / ((1 : ℝ) ^ 2 + 1 ^ 2 * 2 ^ 2) ^ 3 ∧
      sumuduTransform (fun t : ℝ ↦ t ^ 2 * Real.sin (1 * t) / (2 * 1)) 1 ≠
        (1 : ℝ) ^ 3 * (-3 + 1 ^ 2 * 1 ^ 2) / (1 + 1 ^ 2 * 1 ^ 2) ^ 3 := by
  refine ⟨?_, ?_⟩
  · rw [naturalTransform_eq_inv_mul_shehuTransform,
      shehuTransform_sq_mul_sin_div one_pos (by norm_num : (0 : ℝ) < 2) one_ne_zero]
    norm_num
  · rw [sumuduTransform_eq_inv_mul_shehuTransform,
      shehuTransform_sq_mul_sin_div one_pos one_pos one_ne_zero]
    norm_num

/-- Table 1 Row 30 (`Template.tex:1363`): all four columns print $(s - \alpha u)^2$ (resp.
$(1 - \alpha u)^2$ and $(s - \alpha)^2$) instead of $s^2 - \alpha^2 u^2$ (resp.
$1 - \alpha^2 u^2$ and $s^2 - \alpha^2$) for $t^3 \sin(\alpha t) / (24\alpha)$. Checked at
$\alpha = 1$, $s = 2$, $u = 1$ (Shehu/Natural/Laplace: $6/625 \neq 2/625$) and $\alpha = 1$,
$u = 2$ (Sumudu: $-48/625 \neq 16/625$). -/
theorem erratum_table1_row30_factor :
    shehuTransform (fun t : ℝ ↦ t ^ 3 * Real.sin (1 * t) / (24 * 1)) 2 1 ≠
        2 * 1 ^ 5 * ((2 : ℝ) - 1 * 1) ^ 2 / ((2 : ℝ) ^ 2 + 1 ^ 2 * 1 ^ 2) ^ 4 ∧
      naturalTransform (fun t : ℝ ↦ t ^ 3 * Real.sin (1 * t) / (24 * 1)) 2 1 ≠
        2 * 1 ^ 4 * ((2 : ℝ) - 1 * 1) ^ 2 / ((2 : ℝ) ^ 2 + 1 ^ 2 * 1 ^ 2) ^ 4 ∧
      sumuduTransform (fun t : ℝ ↦ t ^ 3 * Real.sin (1 * t) / (24 * 1)) 2 ≠
        (2 : ℝ) ^ 4 * (1 - 1 * 2) ^ 2 / (1 + 1 ^ 2 * 2 ^ 2) ^ 4 ∧
      LaplaceTransform.realLaplaceTransform (fun t : ℝ ↦ t ^ 3 * Real.sin (1 * t) / (24 * 1)) 2 ≠
        2 * ((2 : ℝ) - 1) ^ 2 / ((2 : ℝ) ^ 2 + 1 ^ 2) ^ 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [shehuTransform_cube_mul_sin_div (by norm_num) one_pos one_ne_zero]; norm_num
  · rw [naturalTransform_cube_mul_sin_div (by norm_num) one_pos one_ne_zero]; norm_num
  · rw [sumuduTransform_cube_mul_sin_div (by norm_num : (0 : ℝ) < 2) one_ne_zero]; norm_num
  · rw [realLaplaceTransform_cube_mul_sin_div (by norm_num) one_ne_zero]; norm_num

/-- Table 1 Row 34 (`Template.tex:1367`), Shehu column: prints $u \exp(-\alpha s / u)$ with a
spurious leading factor $u$ for $\delta(t - \alpha)$. At $\alpha = 1$, $s = 1$, $u = 2$, the
true distributional transform is $e^{-1/2} \neq 2 e^{-1/2}$. -/
theorem erratum_table1_row34_shehu :
    shehuTransformMeasure (Measure.dirac (1 : ℝ)) 1 2 ≠
      2 * Real.exp (-(1 : ℝ) * 1 / 2) := by
  rw [shehuTransformMeasure_dirac zero_le_one]
  have hpos : 0 < Real.exp (-(1 : ℝ) * 1 / 2) := Real.exp_pos _
  linarith

/-- Table 2 Row 5 (`Template.tex:1385`): the general $n$-th derivative formula omits the factor
$v^{(k)}(0)$ inside the sum $\sum_{k=0}^{n-1} (s/u)^{n-(k+1)}$. For the constant function
$v(t) = 2$, $n = 1$, $s = 1$, $u = 1$, $\mathbb{S}[v'](1, 1) = 0 \neq (1/1)\cdot 2 - 1 = 1$. -/
theorem erratum_table2_row5_deriv :
    let v : ℝ → ℝ := fun _ ↦ 2
    v ∈ ExpOrderSet ∧
      shehuTransform (iteratedDeriv 1 v) 1 1 ≠
        (1 / 1 : ℝ) ^ 1 * shehuTransform v 1 1 -
          ∑ k ∈ Finset.range 1, (1 / 1 : ℝ) ^ (1 - (k + 1)) := by
  intro v
  refine ⟨by simpa [v] using mem_expOrderSet_const_mul 2 mem_expOrderSet_one, ?_⟩
  have hderiv : iteratedDeriv 1 v = fun _ ↦ (0 : ℝ) := by
    ext t; simp [v, iteratedDeriv_one]
  have hv : shehuTransform v 1 1 = 2 := by
    have : v = fun t ↦ 2 * ((fun _ : ℝ ↦ (1 : ℝ)) t) := by ext t; simp [v]
    rw [this, shehuTransform_const_mul, shehuTransform_one one_pos one_pos]; norm_num
  rw [hderiv, shehuTransform_zero, hv]
  norm_num

/-! ### Intended-domain non-vacuity checks -/

/-- Joint intended-domain non-vacuity check for Theorem 1
(`shehuIntegrable_of_isPiecewiseContinuousOnIci_isExpOrderOn`) and Theorem 2
(`shehuTransform_iteratedDeriv_of_contDiff`) on the non-degenerate smooth function
$v(t) = e^{2t}$ at $(s, u) = (5, 2)$ ($2 \cdot 2 < 5$) and order $n = 2$. -/
theorem nonvacuity_theorem1_and_theorem2 :
    let v : ℝ → ℝ := fun t ↦ Real.exp (2 * t)
    IsPiecewiseContinuousOnIci v ∧ IsExpOrderOn v 2 0 ∧
      ShehuIntegrable v 5 2 ∧
      shehuTransform (iteratedDeriv 2 v) 5 2 =
        (5 / 2 : ℝ) ^ 2 * shehuTransform v 5 2 -
          ∑ k ∈ Finset.range 2, (5 / 2 : ℝ) ^ (2 - (k + 1)) * iteratedDeriv k v 0 := by
  intro v
  have hpc : IsPiecewiseContinuousOnIci v :=
    isPiecewiseContinuousOnIci_of_continuous (by fun_prop)
  have hexp0 : IsExpOrderOn v 2 0 := isExpOrderOn_iff.mpr
    ⟨1, one_pos, fun t _ ↦ by dsimp only [v]; rw [abs_of_pos (Real.exp_pos _), one_mul]⟩
  have hcont : ContDiff ℝ 2 v := by
    dsimp only [v]; fun_prop
  have hd1 : iteratedDeriv 1 v = fun t ↦ 2 * Real.exp (2 * t) := by
    ext t
    rw [iteratedDeriv_one]
    have h : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x)) (2 * Real.exp (2 * t)) t := by
      have h2t : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      simpa [mul_comm] using h2t.exp
    exact h.deriv
  have hd2 : iteratedDeriv 2 v = fun t ↦ 4 * Real.exp (2 * t) := by
    ext t
    rw [iteratedDeriv_succ, hd1]
    have h : HasDerivAt (fun x : ℝ ↦ 2 * Real.exp (2 * x)) (4 * Real.exp (2 * t)) t := by
      have h2t : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      convert (h2t.exp.const_mul 2) using 1; ring
    exact h.deriv
  have hexpk : ∀ k ≤ 2, IsExpOrderOn (iteratedDeriv k v) 2 0 := by
    intro k hk
    interval_cases k
    · simpa [iteratedDeriv_zero] using hexp0
    · rw [hd1]
      exact isExpOrderOn_iff.mpr ⟨2, by norm_num, fun t _ ↦ by
        rw [abs_of_pos (by positivity)]⟩
    · rw [hd2]
      exact isExpOrderOn_iff.mpr ⟨4, by norm_num, fun t _ ↦ by
        rw [abs_of_pos (by positivity)]⟩
  refine ⟨hpc, hexp0,
    (shehuIntegrable_of_isPiecewiseContinuousOnIci_isExpOrderOn hpc le_rfl hexp0
      (by norm_num) (by norm_num)).1,
    shehuTransform_iteratedDeriv_of_contDiff 2 hcont le_rfl hexpk (by norm_num) (by norm_num)⟩

/-- Intended-domain non-vacuity check for Bromwich right- and left-inversion
(`shehuTransform_shehuInverseReal` and `shehuInverseReal_shehuTransform_eq`) on the
non-degenerate function $v(t) = t e^{-t}$ at $u = 2$, $\alpha = 2$, $s = 2$, $\sigma_0 = -1/2$,
where $\mathbb{S}_{\mathbb{C}}[v](2z, 2) = 1 / (z + 1)^2$ satisfies `HasHalfPlaneDecay (-1/2) 0`. -/
theorem nonvacuity_bromwich_inversion :
    let v : ℝ → ℝ := fun t ↦ t * Real.exp (-t)
    HasHalfPlaneDecay (-1 / 2 : ℝ) 0 (fun z : ℂ ↦ shehuTransformComplex v (z * (2 : ℂ)) 2) ∧
      ShehuIntegrable (shehuInverseReal 2 2 (shehuTransformComplex v)) 2 2 ∧
      shehuTransform (shehuInverseReal 2 2 (shehuTransformComplex v)) 2 2 =
        (shehuTransformComplex v (2 : ℂ) 2).re ∧
      ∀ t > 0, shehuInverseReal 2 2 (shehuTransformComplex v) t = v t := by
  intro v
  have hformula : ∀ z : ℂ, (-1 : ℝ) < z.re →
      shehuTransformComplex v (z * (2 : ℂ)) 2 = (1 : ℂ) / (z + 1) ^ 2 := by
    intro z hz
    rw [shehuTransformComplex_def]
    have hdiv : z * (2 : ℂ) / ((2 : ℝ) : ℂ) = z := by
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      norm_cast
      exact mul_div_cancel_right₀ z h2
    rw [hdiv, LaplaceTransform.laplaceTransform_def]
    have hint_real : IntegrableOn (fun t : ℝ ↦ Real.exp (-z.re * t / 1) * v t) (Ioi 0) := by
      have h1 := shehuIntegrable_iff.mp
        (shehuIntegrable_pow_mul_exp (s := z.re) (u := 1) (α := -1) one_pos (by linarith) 1)
      refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only [v]; simp only [pow_one, neg_one_mul]
    have hintC : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (v t : ℂ)) (Ioi 0) := by
      refine hint_real.mono' (Continuous.aestronglyMeasurable (by dsimp only [v]; fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (le_of_lt ht) (Real.exp_pos _).le)]
      have hre : (-z * (t : ℂ)).re = -z.re * t / 1 := by simp [Complex.mul_re]
      rw [hre]
    have hcexp (t : ℝ) : Complex.exp (-z * (t : ℂ)) * (v t : ℂ) =
        ((Real.exp (-z.re * t / 1) * (t ^ 1 * Real.exp ((-1) * t) * Real.cos ((-z.im) * t)) : ℝ) :
          ℂ) +
        Complex.I *
          ((Real.exp (-z.re * t / 1) * (t ^ 1 * Real.exp ((-1) * t) * Real.sin ((-z.im) * t)) :
            ℝ) : ℂ) := by
      have harg : -z * (t : ℂ) =
          ((-z.re * t : ℝ) : ℂ) + ((-z.im * t : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
      rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
      dsimp only [v]
      rw [show (-1 : ℝ) * t = -t by ring, show (-z.re * t / 1 : ℝ) = -z.re * t by ring,
        show (-z.im * t : ℝ) = (-z.im) * t by ring]
      push_cast
      ring
    have hz_eq : ((((z.re - (-1 : ℝ) * 1) / 1 : ℝ) : ℂ) - Complex.I * ((-z.im : ℝ) : ℂ)) =
        z + 1 := by
      apply Complex.ext <;> simp
    have hcomm_re :
        (∫ t in Ioi (0 : ℝ), (Complex.exp (-z * (t : ℂ)) * (v t : ℂ)).re) =
          (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (v t : ℂ)).re :=
      Complex.reCLM.integral_comp_comm hintC
    have hcomm_im :
        (∫ t in Ioi (0 : ℝ), (Complex.exp (-z * (t : ℂ)) * (v t : ℂ)).im) =
          (∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (v t : ℂ)).im :=
      Complex.imCLM.integral_comp_comm hintC
    apply Complex.ext
    · rw [← hcomm_re]
      have hre := shehuTransform_pow_mul_exp_cos_re (s := z.re) (u := 1) (β := -1) one_pos
        (by linarith) (-z.im) 1
      rw [hz_eq, Nat.factorial_one, Nat.cast_one, shehuTransform_eq_integral] at hre
      rw [← hre]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [hcexp t]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero,
        add_zero]
    · rw [← hcomm_im]
      have him := shehuTransform_pow_mul_exp_sin_im (s := z.re) (u := 1) (β := -1) one_pos
        (by linarith) (-z.im) 1
      rw [hz_eq, Nat.factorial_one, Nat.cast_one, shehuTransform_eq_integral] at him
      rw [← him]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [hcexp t]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add]
  have hdecay : HasHalfPlaneDecay (-1 / 2 : ℝ) 0
      (fun z : ℂ ↦ shehuTransformComplex v (z * (2 : ℂ)) 2) := by
    rw [hasHalfPlaneDecay_iff]
    refine ⟨?_, ?_⟩
    · have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 : ℂ) / (z + 1) ^ 2)
          {z : ℂ | (-1 / 2 : ℝ) < z.re} := by
        intro z hz
        have hne : z + 1 ≠ 0 := by
          intro h0
          have hre := congr_arg Complex.re h0
          simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
          linarith [Set.mem_ofPred.mp hz]
        have hd : DifferentiableAt ℂ (fun w : ℂ ↦ (1 : ℂ) / (w + 1) ^ 2) z := by
          fun_prop (disch := exact pow_ne_zero 2 hne)
        exact hd.differentiableWithinAt
      exact hdiff.congr fun z hz ↦ hformula z (by linarith [Set.mem_ofPred.mp hz])
    · intro σ₁ hσ₁
      set δ : ℝ := σ₁ + 1
      have hδ : 0 < δ := by linarith
      refine ⟨(1 + 2 / δ) ^ 2, by positivity, fun z hz ↦ ?_⟩
      rw [hformula z (by linarith), norm_div, norm_one, norm_pow]
      have hre_ge : δ ≤ (z + 1).re := by simp [δ]; linarith
      have hnorm_ge : δ ≤ ‖z + 1‖ := hre_ge.trans (Complex.re_le_norm (z + 1))
      have hnorm_pos : 0 < ‖z + 1‖ := hδ.trans_le hnorm_ge
      have htri : ‖z‖ ≤ ‖z + 1‖ + 1 := by
        have := norm_sub_le (z + 1) (1 : ℂ)
        simpa using this
      have h1le : 1 ≤ (1 / δ) * ‖z + 1‖ := by
        rw [one_div_mul_eq_div, le_div_iff₀ hδ]; linarith
      have hbound : 1 + ‖z‖ ≤ (1 + 2 / δ) * ‖z + 1‖ := by
        have h2 : (1 + 2 / δ) * ‖z + 1‖ = ‖z + 1‖ + 2 * ((1 / δ) * ‖z + 1‖) := by ring
        linarith
      have hsq : (1 + ‖z‖) ^ 2 ≤ (1 + 2 / δ) ^ 2 * ‖z + 1‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hbound 2
      rw [zero_add, div_le_div_iff₀ (pow_pos hnorm_pos 2) (by positivity)]
      linarith
  have hright := shehuTransform_shehuInverseReal (u := 2) (α := 2) (s := 2) (σ₀ := -1 / 2)
    (by norm_num) hdecay (by norm_num) (by norm_num)
  have hv_int0 : ShehuIntegrable v 0 2 := by
    have h1 := shehuIntegrable_pow_mul_exp (s := 0) (u := 2) (α := -1) (by norm_num) (by norm_num) 1
    rw [shehuIntegrable_iff] at h1 ⊢
    exact h1.congr_fun (fun t _ ↦ by dsimp only [v]; simp only [pow_one, neg_one_mul])
      measurableSet_Ioi
  have hleft := shehuInverseReal_shehuTransform_eq (v := v) (α := 2) (u := 2) (s₀ := 0)
    (σ₀ := -1 / 2) (by dsimp only [v]; fun_prop) (by norm_num) hv_int0 hdecay (by norm_num)
  exact ⟨hdecay, hright.1, hright.2, hleft⟩

/-- Intended-domain non-vacuity check for Lerch uniqueness
(`eq_of_shehuTransform_eq_of_continuousOn_Ici`) on $v(t) = e^{2t}$ and
$w(t) = \cosh(2t) + \sinh(2t)$ at $u = 1$, $s_0 = 3$. -/
theorem nonvacuity_lerch_uniqueness :
    ∀ t ≥ (0 : ℝ), Real.exp (2 * t) = Real.cosh (2 * t) + Real.sinh (2 * t) := by
  have hint_w : ShehuIntegrable (fun t : ℝ ↦ Real.cosh (2 * t) + Real.sinh (2 * t)) 3 1 := by
    simpa [one_mul] using shehuIntegrable_linear 1 1
      (shehuIntegrable_cosh one_pos (by norm_num : |(2 : ℝ)| * 1 < 3))
      (shehuIntegrable_sinh one_pos (by norm_num : |(2 : ℝ)| * 1 < 3))
  refine eq_of_shehuTransform_eq_of_continuousOn_Ici
    (by fun_prop) (by fun_prop) one_pos
    (shehuIntegrable_exp one_pos (by norm_num : (2 : ℝ) * 1 < 3)) hint_w ?_
  intro s hs
  have h2s : |(2 : ℝ)| * 1 < s := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  rw [shehuTransform_exp one_pos (by linarith : (2 : ℝ) * 1 < s),
    shehuTransform_add (shehuIntegrable_cosh one_pos h2s) (shehuIntegrable_sinh one_pos h2s),
    shehuTransform_cosh one_pos h2s, shehuTransform_sinh one_pos h2s]
  have h1 : s - 2 ≠ 0 := by linarith
  have h2 : s ^ 2 - 4 ≠ 0 := by nlinarith
  rw [show s - 2 * 1 = s - 2 by ring, show s ^ 2 - 2 ^ 2 * 1 ^ 2 = s ^ 2 - 4 by ring]
  field_simp [h1, h2]
  ring

/-- Intended-domain non-vacuity check for the second-order spatial Leibniz rule
(`iteratedDeriv_two_shehuTransform_param`) on the heat-equation mode
$v(x, t) = 3 e^{-4\pi^2 t} \sin(2\pi x)$ at $x_0 = 1/8$, $s = 1$, $u = 1$. -/
theorem nonvacuity_spatial_leibniz :
    let v : ℝ → ℝ → ℝ := fun x t ↦ 3 * Real.exp (-4 * Real.pi ^ 2 * t) * Real.sin (2 * Real.pi * x)
    iteratedDeriv 2 (fun x ↦ shehuTransform (v x) 1 1) (1 / 8) =
      shehuTransform (fun t ↦ iteratedDeriv 2 (fun x ↦ v x t) (1 / 8)) 1 1 := by
  intro v
  have hd1 : ∀ t : ℝ, iteratedDeriv 1 (fun x ↦ v x t) =
      fun x ↦ 6 * Real.pi * Real.exp (-4 * Real.pi ^ 2 * t) * Real.cos (2 * Real.pi * x) := by
    intro t; ext x; rw [iteratedDeriv_one]
    have h2π : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    have h := h2π.sin.const_mul (3 * Real.exp (-4 * Real.pi ^ 2 * t))
    rw [h.deriv]; ring
  have hd2 : ∀ t : ℝ, iteratedDeriv 2 (fun x ↦ v x t) =
      fun x ↦ -(12 * Real.pi ^ 2) * Real.exp (-4 * Real.pi ^ 2 * t) *
        Real.sin (2 * Real.pi * x) := by
    intro t; ext x; rw [iteratedDeriv_succ, hd1 t]
    have h2π : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    have h := h2π.cos.const_mul (6 * Real.pi * Real.exp (-4 * Real.pi ^ 2 * t))
    rw [h.deriv]; ring
  let b : ℕ → ℝ → ℝ := fun _ t ↦ (12 * Real.pi ^ 2 + 6 * Real.pi) * Real.exp (-1 * t)
  refine iteratedDeriv_two_shehuTransform_param (bound := b) (U := Set.univ) isOpen_univ
    (Set.mem_univ _) ?_ ?_ ?_ ?_ ?_
  · intro k hk y _
    interval_cases k
    · simpa [iteratedDeriv_zero] using
        (Continuous.aestronglyMeasurable (by dsimp only [v]; fun_prop))
    · have heq : (fun t : ℝ ↦ Real.exp (-1 * t / 1) * iteratedDeriv 1 (fun x ↦ v x t) y) =
          fun t ↦ Real.exp (-1 * t / 1) *
            (6 * Real.pi * Real.exp (-4 * Real.pi ^ 2 * t) * Real.cos (2 * Real.pi * y)) := by
        ext t; rw [hd1 t]
      rw [heq]; exact Continuous.aestronglyMeasurable (by fun_prop)
    · have heq : (fun t : ℝ ↦ Real.exp (-1 * t / 1) * iteratedDeriv 2 (fun x ↦ v x t) y) =
          fun t ↦ Real.exp (-1 * t / 1) *
            (-(12 * Real.pi ^ 2) * Real.exp (-4 * Real.pi ^ 2 * t) *
              Real.sin (2 * Real.pi * y)) := by
        ext t; rw [hd2 t]
      rw [heq]; exact Continuous.aestronglyMeasurable (by fun_prop)
  · intro y _
    have hlt : (-4 * Real.pi ^ 2) * 1 < 1 := by nlinarith [Real.pi_pos]
    have heq : v y = fun t ↦
        (3 * Real.sin (2 * Real.pi * y)) * Real.exp ((-4 * Real.pi ^ 2) * t) := by
      ext t; dsimp only [v]; ring
    rw [heq]
    simpa [zero_mul, add_zero] using shehuIntegrable_linear (3 * Real.sin (2 * Real.pi * y)) 0
      (shehuIntegrable_exp one_pos hlt) (shehuIntegrable_exp one_pos hlt)
  · intro k _
    exact (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul _
  · intro k hk t _ y _
    interval_cases k
    · rw [iteratedDeriv_zero]; dsimp only [v]; fun_prop
    · rw [hd1 t]; fun_prop
  · intro k hk t ht y _
    have hexp_le : Real.exp (-4 * Real.pi ^ 2 * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, ht])
    have hpi : 0 < Real.pi := Real.pi_pos
    interval_cases k
    · rw [hd1 t, div_one, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < 6 * Real.pi), abs_of_pos (Real.exp_pos _)]
      have h1 : 6 * Real.pi * Real.exp (-4 * Real.pi ^ 2 * t) * |Real.cos (2 * Real.pi * y)| ≤
          12 * Real.pi ^ 2 + 6 * Real.pi := by
        calc 6 * Real.pi * Real.exp (-4 * Real.pi ^ 2 * t) * |Real.cos (2 * Real.pi * y)|
            ≤ 6 * Real.pi * 1 * 1 := by
              gcongr
              exact Real.abs_cos_le_one _
          _ ≤ 12 * Real.pi ^ 2 + 6 * Real.pi := by nlinarith
      dsimp only [b]
      nlinarith [Real.exp_pos (-1 * t)]
    · rw [hd2 t, div_one, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < 12 * Real.pi ^ 2), abs_of_pos (Real.exp_pos _)]
      have h1 : 12 * Real.pi ^ 2 * Real.exp (-4 * Real.pi ^ 2 * t) *
          |Real.sin (2 * Real.pi * y)| ≤ 12 * Real.pi ^ 2 + 6 * Real.pi := by
        calc 12 * Real.pi ^ 2 * Real.exp (-4 * Real.pi ^ 2 * t) * |Real.sin (2 * Real.pi * y)|
            ≤ 12 * Real.pi ^ 2 * 1 * 1 := by
              gcongr
              exact Real.abs_sin_le_one _
          _ ≤ 12 * Real.pi ^ 2 + 6 * Real.pi := by nlinarith
      dsimp only [b]
      nlinarith [Real.exp_pos (-1 * t)]

end Papers.arxiv_1904_11370

end
