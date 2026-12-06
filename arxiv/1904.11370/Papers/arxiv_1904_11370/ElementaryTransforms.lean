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

public import Papers.arxiv_1904_11370.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Elementary Shehu Transforms

Closed-form Shehu integral transforms for polynomial, exponential, trigonometric, hyperbolic,
and damped/weighted elementary functions, together with membership in the exponential-order set
$A$ and integrability lemmas.

## Main declarations

* `Papers.arxiv_1904_11370.mem_expOrderSet_one`, `mem_expOrderSet_pow`, `mem_expOrderSet_exp`,
  `mem_expOrderSet_pow_mul_exp`, `mem_expOrderSet_sin`, `mem_expOrderSet_cos`,
  `mem_expOrderSet_sinh`, `mem_expOrderSet_cosh`, `mem_expOrderSet_exp_mul_sin`,
  `mem_expOrderSet_exp_mul_cos`: membership in the exponential-order class $A$.
* `Papers.arxiv_1904_11370.shehuIntegrable_one`, `shehuIntegrable_pow`,
  `shehuIntegrable_exp`, `shehuIntegrable_pow_mul_exp`, `shehuIntegrable_sin`,
  `shehuIntegrable_cos`, `shehuIntegrable_sinh`, `shehuIntegrable_cosh`,
  `shehuIntegrable_exp_mul_sin`, `shehuIntegrable_exp_mul_cos`, `shehuIntegrable_pow_mul_sin`,
  `shehuIntegrable_pow_mul_cos`: integrability lemmas.
* `Papers.arxiv_1904_11370.shehuTransform_pow_mul_exp_cos_re`,
  `shehuTransform_pow_mul_exp_sin_im`: complex master integral representations for damped
  polynomial-trigonometric products.
* `Papers.arxiv_1904_11370.shehuTransform_one`, `shehuTransform_id`, `shehuTransform_pow`,
  `shehuTransform_pow_div_factorial`, `shehuTransform_pow_div_gamma`, `shehuTransform_exp`,
  `shehuTransform_mul_exp`, `shehuTransform_pow_mul_exp`,
  `shehuTransform_pow_mul_exp_div_factorial`, `shehuTransform_pow_mul_exp_div_gamma`,
  `shehuTransform_sin`, `shehuTransform_sin_div`, `shehuTransform_cos`,
  `shehuTransform_three_cos_add_five_sin_two`, `shehuTransform_sinh`, `shehuTransform_sinh_div`,
  `shehuTransform_cosh`, `shehuTransform_exp_mul_sin`, `shehuTransform_exp_mul_sin_div`,
  `shehuTransform_exp_mul_cos`, `shehuTransform_exp_sub_exp_div`,
  `shehuTransform_weighted_exp_sub_div`: Section 3 Properties 3–18 and Section 2 linearity
  example.

## Source correspondence

Formalizes the Section 2 linearity example (`Template.tex` lines 327–336), Section 3 Properties
3–18 (`Template.tex` lines 435–785), and the corresponding Appendix Table 1 entries (Rows 1–8,
11–12, 31–32) of `arXiv:1904.11370v1`. Remaining elementary rows of Table 1 appear in
`Papers/arxiv_1904_11370/TableElementary.lean`.

## Formalization Notes

Repairs discrepancies in `arXiv:1904.11370v1` (with compiling counterexamples in
`Papers/arxiv_1904_11370/Errata.lean` and notes in `README.md#formalization-notes`):
the Section 2 linearity example (`Template.tex:334`), Property 16 numerator (`Template.tex:697`),
Property 17 left-hand side (`Template.tex:729`), and Table 1 Row 6 (`Template.tex:1339`).
-/

public section

namespace Papers.arxiv_1904_11370

open Filter MeasureTheory Set Topology

/-! ### Private complex master integral and algebra helpers -/

private lemma pow_le_factorial_mul_exp (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ n ≤ (n.factorial : ℝ) * Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx (n + 1)
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hle : x ^ n / (n.factorial : ℝ) ≤ ∑ i ∈ Finset.range (n + 1), x ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _)) hmem
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  exact ((div_le_iff₀ hpos).mp (hle.trans h)).trans_eq (mul_comm _ _)

private lemma integrableOn_pow_mul_exp_neg_Ioi {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-a * t)) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ n * Real.exp (-a * t))
      (volume.restrict (Ioi 0)) := (Continuous.aestronglyMeasurable (by fun_prop))
  have hbase : IntegrableOn (fun t : ℝ ↦ Real.exp (-(a / 2) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hdom := hbase.const_mul ((2 / a) ^ n * (n.factorial : ℝ))
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0 n) (Real.exp_pos _).le)]
  have h1 := pow_le_factorial_mul_exp n (show 0 ≤ (a / 2) * t by positivity)
  have h2 : t ^ n = (2 / a) ^ n * ((a / 2) * t) ^ n := by
    rw [← mul_pow]; congr 1; field_simp [ha.ne']
  calc t ^ n * Real.exp (-a * t)
      = (2 / a) ^ n * (((a / 2) * t) ^ n * Real.exp (-a * t)) := by rw [h2, mul_assoc]
    _ ≤ (2 / a) ^ n * (((n.factorial : ℝ) * Real.exp ((a / 2) * t)) * Real.exp (-a * t)) := by
        gcongr
    _ = (2 / a) ^ n * (n.factorial : ℝ) * Real.exp (-(a / 2) * t) := by
        rw [mul_assoc (n.factorial : ℝ), ← Real.exp_add, ← mul_assoc]
        congr 2
        ring

private lemma norm_cexp_neg_mul_ofReal (z : ℂ) (t : ℝ) :
    ‖Complex.exp (-z * (t : ℂ))‖ = Real.exp (-z.re * t) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

private lemma integrableOn_pow_mul_cexp_neg_mul_Ioi {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * Complex.exp (-z * (t : ℂ))) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ n * Complex.exp (-z * (t : ℂ))) (volume.restrict (Ioi 0)) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  refine (integrableOn_pow_mul_exp_neg_Ioi hz n).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht),
    norm_cexp_neg_mul_ofReal]

private lemma tendsto_pow_mul_cexp_neg_mul_atTop {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    Tendsto (fun t : ℝ ↦ (t : ℂ) ^ n * Complex.exp (-z * (t : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hreal : Tendsto (fun t : ℝ ↦ t ^ n * Real.exp (-(z.re * t))) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
    have h2 : Tendsto (fun t : ℝ ↦ (z.re * t) ^ n * Real.exp (-(z.re * t))) atTop (𝓝 0) :=
      h1.comp (tendsto_id.const_mul_atTop hz)
    have h3 := h2.const_mul (z.re ^ n)⁻¹
    rw [mul_zero] at h3
    refine h3.congr fun t ↦ ?_
    rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hz.ne'), one_mul]
  refine hreal.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht, norm_cexp_neg_mul_ofReal,
    neg_mul]

private lemma hasDerivAt_cexp_neg_mul (z : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))) (Complex.exp (-z * (t : ℂ)) * (-z)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -z * (x : ℂ)) (-z) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
  exact (Complex.hasDerivAt_exp (-z * (t : ℂ))).comp t h1

private lemma integral_pow_mul_cexp_neg_mul_Ioi {z : ℂ} (hz : 0 < z.re) :
    ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * Complex.exp (-z * (t : ℂ)) =
      (n.factorial : ℂ) / z ^ (n + 1) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  intro n
  induction n with
  | zero =>
    have hderiv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ -z⁻¹ * Complex.exp (-z * (x : ℂ)))
          ((t : ℂ) ^ 0 * Complex.exp (-z * (t : ℂ))) t := by
      intro t _
      have h3 := (hasDerivAt_cexp_neg_mul z t).const_mul (-z⁻¹)
      have heq : -z⁻¹ * (Complex.exp (-z * (t : ℂ)) * (-z)) =
          (t : ℂ) ^ 0 * Complex.exp (-z * (t : ℂ)) := by
        simp only [pow_zero, one_mul]
        field_simp [hz0]
      rwa [heq] at h3
    have hlim : Tendsto (fun t : ℝ ↦ -z⁻¹ * Complex.exp (-z * (t : ℂ))) atTop (𝓝 0) := by
      simpa using (tendsto_pow_mul_cexp_neg_mul_atTop hz 0).const_mul (-z⁻¹)
    have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (integrableOn_pow_mul_cexp_neg_mul_Ioi hz 0) hlim
    rw [hint]
    simp [div_eq_mul_inv]
  | succ n ih =>
    let g : ℝ → ℂ := fun t ↦ -z⁻¹ * ((t : ℂ) ^ (n + 1) * Complex.exp (-z * (t : ℂ)))
    let g' : ℝ → ℂ := fun t ↦
      (t : ℂ) ^ (n + 1) * Complex.exp (-z * (t : ℂ)) -
        ((n + 1 : ℂ) / z) * ((t : ℂ) ^ n * Complex.exp (-z * (t : ℂ)))
    have hpow_aux : ∀ (m : ℕ) (t : ℝ),
        HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (m + 1)) (((m + 1 : ℕ) : ℂ) * (t : ℂ) ^ m) t := by
      intro m
      induction m with
      | zero =>
        intro t
        have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        convert h1 using 1
        · ext x; simp
        · simp
      | succ k ihk =>
        intro t
        have h0 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have h1 := (ihk t).mul h0
        convert h1 using 1
        · ext x; change (x : ℂ) ^ (k + 2) = (x : ℂ) ^ (k + 1) * (x : ℂ); ring
        · push_cast; ring
    have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (g' t) t := by
      intro t _
      have hprod := ((hpow_aux n t).mul (hasDerivAt_cexp_neg_mul z t)).const_mul (-z⁻¹)
      have heq : -z⁻¹ * (((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ n * Complex.exp (-z * (t : ℂ)) +
          (t : ℂ) ^ (n + 1) * (Complex.exp (-z * (t : ℂ)) * (-z))) = g' t := by
        dsimp only [g']
        push_cast
        field_simp [hz0]
        ring
      rwa [heq] at hprod
    have hint1 := integrableOn_pow_mul_cexp_neg_mul_Ioi hz (n + 1)
    have hint2 := (integrableOn_pow_mul_cexp_neg_mul_Ioi hz n).const_mul ((n + 1 : ℂ) / z)
    have hintg' : IntegrableOn g' (Ioi 0) := hint1.sub hint2
    have hlim : Tendsto g atTop (𝓝 0) := by
      simpa [g] using (tendsto_pow_mul_cexp_neg_mul_atTop hz (n + 1)).const_mul (-z⁻¹)
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hintg' hlim
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero] at hftc
    have hsplit : ∫ t in Ioi (0 : ℝ), g' t =
        (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (n + 1) * Complex.exp (-z * (t : ℂ))) -
        ((n + 1 : ℂ) / z) * (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n * Complex.exp (-z * (t : ℂ))) := by
      dsimp only [g']
      rw [integral_sub hint1 hint2, integral_const_mul]
    rw [hsplit, ih] at hftc
    have hres : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (n + 1) * Complex.exp (-z * (t : ℂ)) =
        ((n + 1 : ℂ) / z) * ((n.factorial : ℂ) / z ^ (n + 1)) :=
      sub_eq_zero.mp hftc
    rw [hres, Nat.factorial_succ]
    push_cast
    field_simp [hz0]
    ring

private lemma cexp_neg_sub_mul_I (p α t : ℝ) :
    Complex.exp (-((p : ℂ) - Complex.I * (α : ℂ)) * (t : ℂ)) =
      (Real.exp (-p * t) * Real.cos (α * t) : ℝ) +
        Complex.I * (Real.exp (-p * t) * Real.sin (α * t) : ℝ) := by
  have hexp : -((p : ℂ) - Complex.I * (α : ℂ)) * (t : ℂ) =
      ((-p * t : ℝ) : ℂ) + ((α * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
  push_cast; ring

private lemma integrableOn_pow_mul_exp_cos_Ioi {p : ℝ} (hp : 0 < p) (α : ℝ) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * (t ^ n * Real.cos (α * t))) (Ioi 0) := by
  have hc := integrableOn_pow_mul_cexp_neg_mul_Ioi (z := (p : ℂ) - Complex.I * (α : ℂ))
    (by simp [hp]) n
  have hre : IntegrableOn
      (fun t : ℝ ↦ ((t : ℂ) ^ n * Complex.exp (-((p : ℂ) - Complex.I * (α : ℂ)) * (t : ℂ))).re)
      (Ioi 0) := Complex.reCLM.integrable_comp hc
  refine hre.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [cexp_neg_sub_mul_I]
  norm_cast
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  ring

private lemma integrableOn_pow_mul_exp_sin_Ioi {p : ℝ} (hp : 0 < p) (α : ℝ) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t) * (t ^ n * Real.sin (α * t))) (Ioi 0) := by
  have hc := integrableOn_pow_mul_cexp_neg_mul_Ioi (z := (p : ℂ) - Complex.I * (α : ℂ))
    (by simp [hp]) n
  have him : IntegrableOn
      (fun t : ℝ ↦ ((t : ℂ) ^ n * Complex.exp (-((p : ℂ) - Complex.I * (α : ℂ)) * (t : ℂ))).im)
      (Ioi 0) := Complex.imCLM.integrable_comp hc
  refine him.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [cexp_neg_sub_mul_I]
  norm_cast
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, one_mul, zero_add,
    add_zero]
  ring

/-- Complex master formula for the Shehu transform of
$t \mapsto t^n e^{\beta t} \cos(\alpha t)$ as the real part of
$n! / ((s - \beta u)/u - i\alpha)^{n+1}$ for $u > 0$ and $\beta u < s$. -/
theorem shehuTransform_pow_mul_exp_cos_re {s u β : ℝ} (hu : 0 < u) (hsu : β * u < s)
    (α : ℝ) (n : ℕ) :
    shehuTransform (fun t : ℝ ↦ t ^ n * Real.exp (β * t) * Real.cos (α * t)) s u =
      ((n.factorial : ℂ) /
        ((((s - β * u) / u : ℝ) : ℂ) - Complex.I * (α : ℂ)) ^ (n + 1)).re := by
  set p : ℝ := (s - β * u) / u
  have hp : 0 < p := div_pos (sub_pos.mpr hsu) hu
  have hc := integrableOn_pow_mul_cexp_neg_mul_Ioi (z := (p : ℂ) - Complex.I * (α : ℂ))
    (by simp [hp]) n
  have hval := integral_pow_mul_cexp_neg_mul_Ioi (z := (p : ℂ) - Complex.I * (α : ℂ))
    (by simp [hp]) n
  have hcomm : (∫ t in Ioi (0 : ℝ),
        ((t : ℂ) ^ n * Complex.exp (-((p : ℂ) - Complex.I * (α : ℂ)) * (t : ℂ))).re) =
      (∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ n * Complex.exp (-((p : ℂ) - Complex.I * (α : ℂ)) * (t : ℂ))).re :=
    Complex.reCLM.integral_comp_comm hc
  rw [shehuTransform_eq_integral, ← hval, ← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [cexp_neg_sub_mul_I]
  norm_cast
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hexp : Real.exp (-p * t) = Real.exp (-s * t / u) * Real.exp (β * t) := by
    rw [← Real.exp_add]; congr 1; dsimp only [p]; field_simp [hu.ne']; ring
  rw [hexp]; ring

/-- Complex master formula for the Shehu transform of
$t \mapsto t^n e^{\beta t} \sin(\alpha t)$ as the imaginary part of
$n! / ((s - \beta u)/u - i\alpha)^{n+1}$ for $u > 0$ and $\beta u < s$. -/
theorem shehuTransform_pow_mul_exp_sin_im {s u β : ℝ} (hu : 0 < u) (hsu : β * u < s)
    (α : ℝ) (n : ℕ) :
    shehuTransform (fun t : ℝ ↦ t ^ n * Real.exp (β * t) * Real.sin (α * t)) s u =
      ((n.factorial : ℂ) /
        ((((s - β * u) / u : ℝ) : ℂ) - Complex.I * (α : ℂ)) ^ (n + 1)).im := by
  set p : ℝ := (s - β * u) / u
  have hp : 0 < p := div_pos (sub_pos.mpr hsu) hu
  have hc := integrableOn_pow_mul_cexp_neg_mul_Ioi (z := (p : ℂ) - Complex.I * (α : ℂ))
    (by simp [hp]) n
  have hval := integral_pow_mul_cexp_neg_mul_Ioi (z := (p : ℂ) - Complex.I * (α : ℂ))
    (by simp [hp]) n
  have hcomm : (∫ t in Ioi (0 : ℝ),
        ((t : ℂ) ^ n * Complex.exp (-((p : ℂ) - Complex.I * (α : ℂ)) * (t : ℂ))).im) =
      (∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ n * Complex.exp (-((p : ℂ) - Complex.I * (α : ℂ)) * (t : ℂ))).im :=
    Complex.imCLM.integral_comp_comm hc
  rw [shehuTransform_eq_integral, ← hval, ← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [cexp_neg_sub_mul_I]
  norm_cast
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, one_mul, zero_add,
    add_zero]
  have hexp : Real.exp (-p * t) = Real.exp (-s * t / u) * Real.exp (β * t) := by
    rw [← Real.exp_add]; congr 1; dsimp only [p]; field_simp [hu.ne']; ring
  rw [hexp]; ring

private lemma shehuTransform_div_const_aux (v : ℝ → ℝ) (c s u : ℝ) :
    shehuTransform (fun t : ℝ ↦ v t / c) s u = shehuTransform v s u / c := by
  rw [shehuTransform_eq_integral, shehuTransform_eq_integral, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

private lemma shehuTransform_linear_two {v w : ℝ → ℝ} {a b s u : ℝ}
    (hv : ShehuIntegrable v s u) (hw : ShehuIntegrable w s u) :
    shehuTransform (fun t : ℝ ↦ a * v t + b * w t) s u =
      a * shehuTransform v s u + b * shehuTransform w s u := by
  have hiv := (shehuIntegrable_iff.mp hv).const_mul a
  have hiw := (shehuIntegrable_iff.mp hw).const_mul b
  rw [shehuTransform_eq_integral, shehuTransform_eq_integral, shehuTransform_eq_integral,
    ← integral_const_mul, ← integral_const_mul, ← integral_add hiv hiw]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

private lemma mem_expOrderSet_of_symm {v : ℝ → ℝ} {N c : ℝ} (hN : 0 < N) (hc : 0 < c)
    (hbound : ∀ t : ℝ, |v t| < N * Real.exp (|t| * c)) : v ∈ ExpOrderSet := by
  rw [mem_expOrderSet_iff]
  refine ⟨N, c⁻¹, c⁻¹, hN, inv_pos.mpr hc, inv_pos.mpr hc, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · rw [div_inv_eq_mul]; exact hbound t
  · rw [div_inv_eq_mul]; exact hbound t

private lemma exp_mul_le_exp_abs_mul (α t : ℝ) :
    Real.exp (α * t) ≤ Real.exp (|t| * (|α| + 1)) :=
  Real.exp_le_exp.mpr <| by
    calc α * t ≤ |α * t| := le_abs_self _
      _ = |α| * |t| := abs_mul α t
      _ ≤ (|α| + 1) * |t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)
      _ = |t| * (|α| + 1) := mul_comm _ _

/-! ### Membership in the exponential-order set $A$ -/

/-- The constant function $v(t) = 1$ belongs to `ExpOrderSet`. -/
theorem mem_expOrderSet_one : (fun _ : ℝ ↦ (1 : ℝ)) ∈ ExpOrderSet :=
  mem_expOrderSet_of_symm (N := 2) (c := 1) (by positivity) (by positivity) fun t ↦ by
    rw [abs_one, mul_one]
    linarith [Real.one_le_exp (abs_nonneg t)]

/-- Every monomial $t \mapsto t^n$ belongs to `ExpOrderSet`. -/
theorem mem_expOrderSet_pow (n : ℕ) : (fun t : ℝ ↦ t ^ n) ∈ ExpOrderSet :=
  mem_expOrderSet_of_symm (N := (n.factorial : ℝ) + 1) (c := 1) (by positivity) (by positivity)
    fun t ↦ by
      rw [abs_pow, mul_one]
      linarith [pow_le_factorial_mul_exp n (abs_nonneg t), Real.exp_pos |t|]

/-- Every exponential function $t \mapsto e^{\alpha t}$ belongs to `ExpOrderSet`. -/
theorem mem_expOrderSet_exp (α : ℝ) : (fun t : ℝ ↦ Real.exp (α * t)) ∈ ExpOrderSet :=
  mem_expOrderSet_of_symm (N := 2) (c := |α| + 1) (by positivity) (by positivity) fun t ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    linarith [exp_mul_le_exp_abs_mul α t, Real.exp_pos (|t| * (|α| + 1))]

/-- Every polynomial-exponential product $t \mapsto t^n e^{\alpha t}$ belongs to `ExpOrderSet`. -/
theorem mem_expOrderSet_pow_mul_exp (n : ℕ) (α : ℝ) :
    (fun t : ℝ ↦ t ^ n * Real.exp (α * t)) ∈ ExpOrderSet :=
  mem_expOrderSet_of_symm (N := (n.factorial : ℝ) + 1) (c := |α| + 1) (by positivity)
    (by positivity) fun t ↦ by
      rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      have h1 := pow_le_factorial_mul_exp n (abs_nonneg t)
      have h2 : Real.exp (α * t) ≤ Real.exp (|α| * |t|) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (abs_mul α t))
      have h3 : |t| ^ n * Real.exp (α * t) ≤
          (n.factorial : ℝ) * Real.exp (|t| * (|α| + 1)) := by
        calc |t| ^ n * Real.exp (α * t)
            ≤ ((n.factorial : ℝ) * Real.exp |t|) * Real.exp (|α| * |t|) :=
              mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
          _ = (n.factorial : ℝ) * (Real.exp |t| * Real.exp (|α| * |t|)) := mul_assoc _ _ _
          _ = (n.factorial : ℝ) * Real.exp (|t| * (|α| + 1)) := by
              rw [← Real.exp_add]; congr 2; ring
      linarith [Real.exp_pos (|t| * (|α| + 1))]

/-- The sine function $t \mapsto \sin(\alpha t)$ belongs to `ExpOrderSet`. -/
theorem mem_expOrderSet_sin (α : ℝ) : (fun t : ℝ ↦ Real.sin (α * t)) ∈ ExpOrderSet :=
  mem_expOrderSet_of_symm (N := 2) (c := 1) (by positivity) (by positivity) fun t ↦ by
    rw [mul_one]
    linarith [Real.abs_sin_le_one (α * t), Real.one_le_exp (abs_nonneg t)]

/-- The cosine function $t \mapsto \cos(\alpha t)$ belongs to `ExpOrderSet`. -/
theorem mem_expOrderSet_cos (α : ℝ) : (fun t : ℝ ↦ Real.cos (α * t)) ∈ ExpOrderSet :=
  mem_expOrderSet_of_symm (N := 2) (c := 1) (by positivity) (by positivity) fun t ↦ by
    rw [mul_one]
    linarith [Real.abs_cos_le_one (α * t), Real.one_le_exp (abs_nonneg t)]

/-- The hyperbolic sine function $t \mapsto \sinh(\alpha t)$ belongs to `ExpOrderSet`. -/
theorem mem_expOrderSet_sinh (α : ℝ) : (fun t : ℝ ↦ Real.sinh (α * t)) ∈ ExpOrderSet :=
  mem_expOrderSet_of_symm (N := 2) (c := |α| + 1) (by positivity) (by positivity) fun t ↦ by
    rw [Real.sinh_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    have ha := exp_mul_le_exp_abs_mul α t
    have hb : Real.exp (-(α * t)) ≤ Real.exp (|t| * (|α| + 1)) := by
      simpa [neg_mul, abs_neg] using exp_mul_le_exp_abs_mul (-α) t
    have hab : |Real.exp (α * t) - Real.exp (-(α * t))| ≤
        Real.exp (α * t) + Real.exp (-(α * t)) := by
      rw [abs_le]
      constructor <;> linarith [Real.exp_pos (α * t), Real.exp_pos (-(α * t))]
    linarith [Real.exp_pos (|t| * (|α| + 1))]

/-- The hyperbolic cosine function $t \mapsto \cosh(\alpha t)$ belongs to `ExpOrderSet`. -/
theorem mem_expOrderSet_cosh (α : ℝ) : (fun t : ℝ ↦ Real.cosh (α * t)) ∈ ExpOrderSet :=
  mem_expOrderSet_of_symm (N := 2) (c := |α| + 1) (by positivity) (by positivity) fun t ↦ by
    rw [abs_of_pos (Real.cosh_pos _), Real.cosh_eq]
    have ha := exp_mul_le_exp_abs_mul α t
    have hb : Real.exp (-(α * t)) ≤ Real.exp (|t| * (|α| + 1)) := by
      simpa [neg_mul, abs_neg] using exp_mul_le_exp_abs_mul (-α) t
    linarith [Real.exp_pos (|t| * (|α| + 1))]

/-- The damped sine function $t \mapsto e^{\beta t} \sin(\alpha t)$ belongs to `ExpOrderSet`. -/
theorem mem_expOrderSet_exp_mul_sin (β α : ℝ) :
    (fun t : ℝ ↦ Real.exp (β * t) * Real.sin (α * t)) ∈ ExpOrderSet :=
  mem_expOrderSet_of_symm (N := 2) (c := |β| + 1) (by positivity) (by positivity) fun t ↦ by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (β * t) * |Real.sin (α * t)| ≤ Real.exp (β * t) := by
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (α * t)) (Real.exp_pos _).le
    linarith [exp_mul_le_exp_abs_mul β t, Real.exp_pos (|t| * (|β| + 1))]

/-- The damped cosine function $t \mapsto e^{\beta t} \cos(\alpha t)$ belongs to `ExpOrderSet`. -/
theorem mem_expOrderSet_exp_mul_cos (β α : ℝ) :
    (fun t : ℝ ↦ Real.exp (β * t) * Real.cos (α * t)) ∈ ExpOrderSet :=
  mem_expOrderSet_of_symm (N := 2) (c := |β| + 1) (by positivity) (by positivity) fun t ↦ by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (β * t) * |Real.cos (α * t)| ≤ Real.exp (β * t) := by
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (α * t)) (Real.exp_pos _).le
    linarith [exp_mul_le_exp_abs_mul β t, Real.exp_pos (|t| * (|β| + 1))]

/-! ### `ShehuIntegrable` lemmas for elementary families -/

/-- Integrability of $t \mapsto t^n e^{\alpha t}$ under the Shehu kernel for $u > 0$,
$\alpha u < s$. -/
theorem shehuIntegrable_pow_mul_exp {s u : ℝ} (hu : 0 < u) {α : ℝ} (hsu : α * u < s) (n : ℕ) :
    ShehuIntegrable (fun t : ℝ ↦ t ^ n * Real.exp (α * t)) s u := by
  rw [shehuIntegrable_iff]
  have hp : 0 < (s - α * u) / u := div_pos (sub_pos.mpr hsu) hu
  refine (integrableOn_pow_mul_exp_neg_Ioi hp n).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  have hexp : Real.exp (-((s - α * u) / u) * t) = Real.exp (-s * t / u) * Real.exp (α * t) := by
    rw [← Real.exp_add]; congr 1; field_simp [hu.ne']; ring
  rw [hexp]; ring

/-- Integrability of $t \mapsto e^{\alpha t}$ under the Shehu kernel for $u > 0$,
$\alpha u < s$. -/
theorem shehuIntegrable_exp {s u : ℝ} (hu : 0 < u) {α : ℝ} (hsu : α * u < s) :
    ShehuIntegrable (fun t : ℝ ↦ Real.exp (α * t)) s u := by
  simpa using shehuIntegrable_pow_mul_exp hu hsu 0

/-- Integrability of $t \mapsto t^n$ under the Shehu kernel for $s > 0$, $u > 0$. -/
theorem shehuIntegrable_pow {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (n : ℕ) :
    ShehuIntegrable (fun t : ℝ ↦ t ^ n) s u := by
  simpa using shehuIntegrable_pow_mul_exp hu (α := 0) (by simpa using hs) n

/-- Integrability of the constant function $1$ under the Shehu kernel for $s > 0$, $u > 0$. -/
theorem shehuIntegrable_one {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    ShehuIntegrable (fun _ : ℝ ↦ (1 : ℝ)) s u := by
  simpa using shehuIntegrable_pow hs hu 0

/-- Integrability of $t \mapsto e^{\beta t} \sin(\alpha t)$ under the Shehu kernel for $u > 0$,
$\beta u < s$. -/
theorem shehuIntegrable_exp_mul_sin {s u β : ℝ} (hu : 0 < u) (hsu : β * u < s) (α : ℝ) :
    ShehuIntegrable (fun t : ℝ ↦ Real.exp (β * t) * Real.sin (α * t)) s u := by
  rw [shehuIntegrable_iff]
  have hp : 0 < (s - β * u) / u := div_pos (sub_pos.mpr hsu) hu
  refine (integrableOn_pow_mul_exp_sin_Ioi hp α 0).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  simp only [pow_zero, one_mul]
  have hexp : Real.exp (-((s - β * u) / u) * t) = Real.exp (-s * t / u) * Real.exp (β * t) := by
    rw [← Real.exp_add]; congr 1; field_simp [hu.ne']; ring
  rw [hexp]; ring

/-- Integrability of $t \mapsto e^{\beta t} \cos(\alpha t)$ under the Shehu kernel for $u > 0$,
$\beta u < s$. -/
theorem shehuIntegrable_exp_mul_cos {s u β : ℝ} (hu : 0 < u) (hsu : β * u < s) (α : ℝ) :
    ShehuIntegrable (fun t : ℝ ↦ Real.exp (β * t) * Real.cos (α * t)) s u := by
  rw [shehuIntegrable_iff]
  have hp : 0 < (s - β * u) / u := div_pos (sub_pos.mpr hsu) hu
  refine (integrableOn_pow_mul_exp_cos_Ioi hp α 0).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  simp only [pow_zero, one_mul]
  have hexp : Real.exp (-((s - β * u) / u) * t) = Real.exp (-s * t / u) * Real.exp (β * t) := by
    rw [← Real.exp_add]; congr 1; field_simp [hu.ne']; ring
  rw [hexp]; ring

/-- Integrability of $t \mapsto \sin(\alpha t)$ under the Shehu kernel for $s > 0$, $u > 0$. -/
theorem shehuIntegrable_sin {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) :
    ShehuIntegrable (fun t : ℝ ↦ Real.sin (α * t)) s u := by
  simpa using shehuIntegrable_exp_mul_sin hu (β := 0) (by simpa using hs) α

/-- Integrability of $t \mapsto \cos(\alpha t)$ under the Shehu kernel for $s > 0$, $u > 0$. -/
theorem shehuIntegrable_cos {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) :
    ShehuIntegrable (fun t : ℝ ↦ Real.cos (α * t)) s u := by
  simpa using shehuIntegrable_exp_mul_cos hu (β := 0) (by simpa using hs) α

/-- Integrability of $t \mapsto \sinh(\alpha t)$ under the Shehu kernel for $u > 0$,
$|\alpha| u < s$. -/
theorem shehuIntegrable_sinh {s u α : ℝ} (hu : 0 < u) (hsu : |α| * u < s) :
    ShehuIntegrable (fun t : ℝ ↦ Real.sinh (α * t)) s u := by
  have h1 : α * u < s := (mul_le_mul_of_nonneg_right (le_abs_self α) hu.le).trans_lt hsu
  have h2 : (-α) * u < s := (mul_le_mul_of_nonneg_right (neg_le_abs α) hu.le).trans_lt hsu
  have hi : IntegrableOn
      (fun t : ℝ ↦ (Real.exp (-s * t / u) * Real.exp (α * t) -
        Real.exp (-s * t / u) * Real.exp ((-α) * t)) / 2) (Ioi 0) :=
    ((shehuIntegrable_iff.mp (shehuIntegrable_exp hu h1)).sub
      (shehuIntegrable_iff.mp (shehuIntegrable_exp hu h2))).div_const 2
  rw [shehuIntegrable_iff]
  refine hi.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.sinh_eq]; simp only [neg_mul]; ring

/-- Integrability of $t \mapsto \cosh(\alpha t)$ under the Shehu kernel for $u > 0$,
$|\alpha| u < s$. -/
theorem shehuIntegrable_cosh {s u α : ℝ} (hu : 0 < u) (hsu : |α| * u < s) :
    ShehuIntegrable (fun t : ℝ ↦ Real.cosh (α * t)) s u := by
  have h1 : α * u < s := (mul_le_mul_of_nonneg_right (le_abs_self α) hu.le).trans_lt hsu
  have h2 : (-α) * u < s := (mul_le_mul_of_nonneg_right (neg_le_abs α) hu.le).trans_lt hsu
  have hi : IntegrableOn
      (fun t : ℝ ↦ (Real.exp (-s * t / u) * Real.exp (α * t) +
        Real.exp (-s * t / u) * Real.exp ((-α) * t)) / 2) (Ioi 0) :=
    ((shehuIntegrable_iff.mp (shehuIntegrable_exp hu h1)).add
      (shehuIntegrable_iff.mp (shehuIntegrable_exp hu h2))).div_const 2
  rw [shehuIntegrable_iff]
  refine hi.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.cosh_eq]; simp only [neg_mul]; ring

/-- Integrability of $t \mapsto t^n \sin(\alpha t)$ under the Shehu kernel for $s > 0$,
$u > 0$. -/
theorem shehuIntegrable_pow_mul_sin {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) (n : ℕ) :
    ShehuIntegrable (fun t : ℝ ↦ t ^ n * Real.sin (α * t)) s u := by
  rw [shehuIntegrable_iff]
  refine (integrableOn_pow_mul_exp_sin_Ioi (div_pos hs hu) α n).congr_fun
    (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only; congr 2; ring

/-- Integrability of $t \mapsto t^n \cos(\alpha t)$ under the Shehu kernel for $s > 0$,
$u > 0$. -/
theorem shehuIntegrable_pow_mul_cos {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) (n : ℕ) :
    ShehuIntegrable (fun t : ℝ ↦ t ^ n * Real.cos (α * t)) s u := by
  rw [shehuIntegrable_iff]
  refine (integrableOn_pow_mul_exp_cos_Ioi (div_pos hs hu) α n).congr_fun
    (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only; congr 2; ring

/-! ### Section 3: Explicit Shehu transforms (Properties 3–18) -/

/-- Shehu transform of $t \mapsto t^n e^{\alpha t}$ for $u > 0$, $\alpha u < s$:
$\mathbb{S}[t^n e^{\alpha t}](s, u) = n!\, u^{n+1} / (s - \alpha u)^{n+1}$. -/
theorem shehuTransform_pow_mul_exp {s u α : ℝ} (hu : 0 < u) (hsu : α * u < s) (n : ℕ) :
    shehuTransform (fun t : ℝ ↦ t ^ n * Real.exp (α * t)) s u =
      (n.factorial : ℝ) * u ^ (n + 1) / (s - α * u) ^ (n + 1) := by
  have h := shehuTransform_pow_mul_exp_cos_re hu hsu 0 n
  simp only [zero_mul, Real.cos_zero, mul_one, Complex.ofReal_zero, mul_zero, sub_zero] at h
  rw [h]
  norm_cast
  rw [div_pow, div_div_eq_mul_div]

/-- Shehu transform of $t \mapsto t^n e^{\alpha t} / n!$ for $u > 0$, $\alpha u < s$:
$\mathbb{S}[t^n e^{\alpha t} / n!](s, u) = u^{n+1} / (s - \alpha u)^{n+1}$. -/
theorem shehuTransform_pow_mul_exp_div_factorial {s u α : ℝ} (hu : 0 < u) (hsu : α * u < s)
    (n : ℕ) :
    shehuTransform (fun t : ℝ ↦ t ^ n * Real.exp (α * t) / (n.factorial : ℝ)) s u =
      u ^ (n + 1) / (s - α * u) ^ (n + 1) := by
  rw [shehuTransform_div_const_aux, shehuTransform_pow_mul_exp hu hsu n]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac]

/-- Shehu transform of $t \mapsto t^n e^{\alpha t} / \Gamma(n + 1)$ for $u > 0$, $\alpha u < s$:
$\mathbb{S}[t^n e^{\alpha t} / \Gamma(n + 1)](s, u) = u^{n+1} / (s - \alpha u)^{n+1}$. -/
theorem shehuTransform_pow_mul_exp_div_gamma {s u α : ℝ} (hu : 0 < u) (hsu : α * u < s) (n : ℕ) :
    shehuTransform (fun t : ℝ ↦ t ^ n / Real.Gamma ((n : ℝ) + 1) * Real.exp (α * t)) s u =
      u ^ (n + 1) / (s - α * u) ^ (n + 1) := by
  rw [← shehuTransform_pow_mul_exp_div_factorial hu hsu n]
  refine shehuTransform_congr fun t _ ↦ ?_
  rw [Real.Gamma_nat_eq_factorial]; ring

/-- Shehu transform of $t \mapsto e^{\alpha t}$ for $u > 0$, $\alpha u < s$:
$\mathbb{S}[e^{\alpha t}](s, u) = u / (s - \alpha u)$. -/
theorem shehuTransform_exp {s u α : ℝ} (hu : 0 < u) (hsu : α * u < s) :
    shehuTransform (fun t : ℝ ↦ Real.exp (α * t)) s u = u / (s - α * u) := by
  simpa using shehuTransform_pow_mul_exp hu hsu 0

/-- Shehu transform of $t \mapsto t e^{\alpha t}$ for $u > 0$, $\alpha u < s$:
$\mathbb{S}[t e^{\alpha t}](s, u) = u^2 / (s - \alpha u)^2$. -/
theorem shehuTransform_mul_exp {s u α : ℝ} (hu : 0 < u) (hsu : α * u < s) :
    shehuTransform (fun t : ℝ ↦ t * Real.exp (α * t)) s u = u ^ 2 / (s - α * u) ^ 2 := by
  simpa using shehuTransform_pow_mul_exp hu hsu 1

/-- Shehu transform of $t \mapsto t^n$ for $s > 0$, $u > 0$:
$\mathbb{S}[t^n](s, u) = n!\, (u / s)^{n+1}$. -/
theorem shehuTransform_pow {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (n : ℕ) :
    shehuTransform (fun t : ℝ ↦ t ^ n) s u = (n.factorial : ℝ) * (u / s) ^ (n + 1) := by
  have h := shehuTransform_pow_mul_exp hu (α := 0) (by simpa using hs) n
  simp only [zero_mul, Real.exp_zero, mul_one, sub_zero] at h
  rw [h, div_pow, mul_div_assoc]

/-- Shehu transform of $t \mapsto t^n / n!$ for $s > 0$, $u > 0$:
$\mathbb{S}[t^n / n!](s, u) = (u / s)^{n+1}$. -/
theorem shehuTransform_pow_div_factorial {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (n : ℕ) :
    shehuTransform (fun t : ℝ ↦ t ^ n / (n.factorial : ℝ)) s u = (u / s) ^ (n + 1) := by
  have h := shehuTransform_pow_mul_exp_div_factorial hu (α := 0) (by simpa using hs) n
  simp only [zero_mul, Real.exp_zero, mul_one, sub_zero] at h
  rw [h, div_pow]

/-- Shehu transform of $t \mapsto t^n / \Gamma(n + 1)$ for $s > 0$, $u > 0$:
$\mathbb{S}[t^n / \Gamma(n + 1)](s, u) = (u / s)^{n+1}$. -/
theorem shehuTransform_pow_div_gamma {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (n : ℕ) :
    shehuTransform (fun t : ℝ ↦ t ^ n / Real.Gamma ((n : ℝ) + 1)) s u = (u / s) ^ (n + 1) := by
  rw [← shehuTransform_pow_div_factorial hs hu n]
  refine shehuTransform_congr fun t _ ↦ ?_
  rw [Real.Gamma_nat_eq_factorial]

/-- Shehu transform of $v(t) = 1$ for $s > 0$, $u > 0$: $\mathbb{S}[1](s, u) = u / s$. -/
theorem shehuTransform_one {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    shehuTransform (fun _ : ℝ ↦ (1 : ℝ)) s u = u / s := by
  simpa using shehuTransform_pow hs hu 0

/-- Shehu transform of $v(t) = t$ for $s > 0$, $u > 0$: $\mathbb{S}[t](s, u) = u^2 / s^2$. -/
theorem shehuTransform_id {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    shehuTransform (fun t : ℝ ↦ t) s u = u ^ 2 / s ^ 2 := by
  have h := shehuTransform_pow hs hu 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul, div_pow] at h
  exact h

private lemma complex_inv_parts {p : ℝ} (hp : 0 < p) (α : ℝ) :
    ((1 : ℂ) / ((p : ℂ) - Complex.I * (α : ℂ))).re = p / (p ^ 2 + α ^ 2) ∧
    ((1 : ℂ) / ((p : ℂ) - Complex.I * (α : ℂ))).im = α / (p ^ 2 + α ^ 2) := by
  have hden : p ^ 2 + α ^ 2 ≠ 0 := by positivity
  have hz : (p : ℂ) - Complex.I * (α : ℂ) ≠ 0 := by
    intro hc; have hre := congr_arg Complex.re hc; simp at hre; linarith
  have hrat : (1 : ℂ) / ((p : ℂ) - Complex.I * (α : ℂ)) =
      ((p : ℂ) + Complex.I * (α : ℂ)) / ((p ^ 2 + α ^ 2 : ℝ) : ℂ) := by
    have hdenC : ((p ^ 2 + α ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden
    field_simp [hz, hdenC]
    push_cast
    ring_nf
    simp [Complex.I_sq]
  rw [hrat]
  exact ⟨by rw [Complex.div_ofReal_re]; simp, by rw [Complex.div_ofReal_im]; simp⟩

/-- Shehu transform of $t \mapsto e^{\beta t} \sin(\alpha t)$ for $u > 0$, $\beta u < s$:
$\mathbb{S}[e^{\beta t} \sin(\alpha t)](s, u) = \alpha u^2 / ((s - \beta u)^2 + \alpha^2 u^2)$. -/
theorem shehuTransform_exp_mul_sin {s u β : ℝ} (hu : 0 < u) (hsu : β * u < s) (α : ℝ) :
    shehuTransform (fun t : ℝ ↦ Real.exp (β * t) * Real.sin (α * t)) s u =
      α * u ^ 2 / ((s - β * u) ^ 2 + α ^ 2 * u ^ 2) := by
  have h := shehuTransform_pow_mul_exp_sin_im hu hsu α 0
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at h
  rw [h, (complex_inv_parts (div_pos (sub_pos.mpr hsu) hu) α).2]
  have hsbu : 0 < s - β * u := sub_pos.mpr hsu
  have hden2 : (s - β * u) ^ 2 + α ^ 2 * u ^ 2 ≠ 0 := by positivity
  field_simp [hu.ne', hden2]

/-- Shehu transform of $t \mapsto e^{\beta t} \sin(\alpha t) / \alpha$ for $u > 0$,
$\beta u < s$, $\alpha \neq 0$:
$\mathbb{S}[e^{\beta t} \sin(\alpha t) / \alpha](s, u) =
u^2 / ((s - \beta u)^2 + \alpha^2 u^2)$. -/
theorem shehuTransform_exp_mul_sin_div {s u β α : ℝ} (hu : 0 < u) (hsu : β * u < s) (hα : α ≠ 0) :
    shehuTransform (fun t : ℝ ↦ Real.exp (β * t) * Real.sin (α * t) / α) s u =
      u ^ 2 / ((s - β * u) ^ 2 + α ^ 2 * u ^ 2) := by
  rw [shehuTransform_div_const_aux, shehuTransform_exp_mul_sin hu hsu α]
  field_simp [hα]

/-- Shehu transform of $t \mapsto e^{\beta t} \cos(\alpha t)$ for $u > 0$, $\beta u < s$
(repaired Property 16: the numerator is $u(s - \beta u)$, not $u(s - \alpha u)$):
$\mathbb{S}[e^{\beta t} \cos(\alpha t)](s, u) =
u(s - \beta u) / ((s - \beta u)^2 + \alpha^2 u^2)$. -/
theorem shehuTransform_exp_mul_cos {s u β : ℝ} (hu : 0 < u) (hsu : β * u < s) (α : ℝ) :
    shehuTransform (fun t : ℝ ↦ Real.exp (β * t) * Real.cos (α * t)) s u =
      u * (s - β * u) / ((s - β * u) ^ 2 + α ^ 2 * u ^ 2) := by
  have h := shehuTransform_pow_mul_exp_cos_re hu hsu α 0
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at h
  rw [h, (complex_inv_parts (div_pos (sub_pos.mpr hsu) hu) α).1]
  have hsbu : 0 < s - β * u := sub_pos.mpr hsu
  have hden2 : (s - β * u) ^ 2 + α ^ 2 * u ^ 2 ≠ 0 := by positivity
  field_simp [hu.ne', hden2]

/-- Shehu transform of $t \mapsto \sin(\alpha t)$ for $s > 0$, $u > 0$:
$\mathbb{S}[\sin(\alpha t)](s, u) = \alpha u^2 / (s^2 + \alpha^2 u^2)$. -/
theorem shehuTransform_sin {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) :
    shehuTransform (fun t : ℝ ↦ Real.sin (α * t)) s u = α * u ^ 2 / (s ^ 2 + α ^ 2 * u ^ 2) := by
  simpa using shehuTransform_exp_mul_sin hu (β := 0) (by simpa using hs) α

/-- Shehu transform of $t \mapsto \sin(\alpha t) / \alpha$ for $s > 0$, $u > 0$, $\alpha \neq 0$:
$\mathbb{S}[\sin(\alpha t) / \alpha](s, u) = u^2 / (s^2 + \alpha^2 u^2)$. -/
theorem shehuTransform_sin_div {s u α : ℝ} (hs : 0 < s) (hu : 0 < u) (hα : α ≠ 0) :
    shehuTransform (fun t : ℝ ↦ Real.sin (α * t) / α) s u =
      u ^ 2 / (s ^ 2 + α ^ 2 * u ^ 2) := by
  simpa using shehuTransform_exp_mul_sin_div hu (β := 0) (by simpa using hs) hα

/-- Shehu transform of $t \mapsto \cos(\alpha t)$ for $s > 0$, $u > 0$:
$\mathbb{S}[\cos(\alpha t)](s, u) = u s / (s^2 + \alpha^2 u^2)$. -/
theorem shehuTransform_cos {s u : ℝ} (hs : 0 < s) (hu : 0 < u) (α : ℝ) :
    shehuTransform (fun t : ℝ ↦ Real.cos (α * t)) s u = u * s / (s ^ 2 + α ^ 2 * u ^ 2) := by
  simpa using shehuTransform_exp_mul_cos hu (β := 0) (by simpa using hs) α

/-- Repaired Section 2 linearity example for $v(t) = 3\cos(t) + 5\sin(2t)$:
$\mathbb{S}[3\cos(t) + 5\sin(2t)](s, u) = \frac{3us}{s^2 + u^2} + \frac{10u^2}{s^2 + (2u)^2}$. -/
theorem shehuTransform_three_cos_add_five_sin_two {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    shehuTransform (fun t : ℝ ↦ 3 * Real.cos t + 5 * Real.sin (2 * t)) s u =
      3 * u * s / (s ^ 2 + u ^ 2) + 10 * u ^ 2 / (s ^ 2 + (2 * u) ^ 2) := by
  have hlin := shehuTransform_linear_two (a := 3) (b := 5)
    (shehuIntegrable_cos hs hu 1) (shehuIntegrable_sin hs hu 2)
  have hcongr : shehuTransform (fun t : ℝ ↦ 3 * Real.cos t + 5 * Real.sin (2 * t)) s u =
      shehuTransform (fun t : ℝ ↦ 3 * Real.cos (1 * t) + 5 * Real.sin (2 * t)) s u :=
    shehuTransform_congr fun t _ ↦ by simp only [one_mul]
  rw [hcongr, hlin, shehuTransform_cos hs hu 1, shehuTransform_sin hs hu 2]
  ring

private lemma shehuTransform_two_exp {s u α β a b : ℝ} (hu : 0 < u) (hα : α * u < s)
    (hβ : β * u < s) :
    shehuTransform (fun t : ℝ ↦ a * Real.exp (β * t) + b * Real.exp (α * t)) s u =
      u * (a * (s - α * u) + b * (s - β * u)) / ((s - α * u) * (s - β * u)) := by
  rw [shehuTransform_linear_two (shehuIntegrable_exp hu hβ) (shehuIntegrable_exp hu hα),
    shehuTransform_exp hu hβ, shehuTransform_exp hu hα]
  have hd1 : s - α * u ≠ 0 := sub_ne_zero.mpr hα.ne'
  have hd2 : s - β * u ≠ 0 := sub_ne_zero.mpr hβ.ne'
  rw [eq_div_iff (mul_ne_zero hd1 hd2)]
  have ha : u / (s - β * u) * ((s - α * u) * (s - β * u)) = u * (s - α * u) := by
    rw [mul_comm (s - α * u), ← mul_assoc, div_mul_cancel₀ _ hd2]
  have hb : u / (s - α * u) * ((s - α * u) * (s - β * u)) = u * (s - β * u) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hd1]
  linear_combination a * ha + b * hb

/-- Shehu transform of $t \mapsto \sinh(\alpha t)$ for $u > 0$, $|\alpha| u < s$:
$\mathbb{S}[\sinh(\alpha t)](s, u) = \alpha u^2 / (s^2 - \alpha^2 u^2)$. -/
theorem shehuTransform_sinh {s u α : ℝ} (hu : 0 < u) (hsu : |α| * u < s) :
    shehuTransform (fun t : ℝ ↦ Real.sinh (α * t)) s u =
      α * u ^ 2 / (s ^ 2 - α ^ 2 * u ^ 2) := by
  have h1 : α * u < s := (mul_le_mul_of_nonneg_right (le_abs_self α) hu.le).trans_lt hsu
  have h2 : (-α) * u < s := (mul_le_mul_of_nonneg_right (neg_le_abs α) hu.le).trans_lt hsu
  have hcongr : shehuTransform (fun t : ℝ ↦ Real.sinh (α * t)) s u =
      shehuTransform (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (α * t) +
        (-(1 / 2 : ℝ)) * Real.exp ((-α) * t)) s u :=
    shehuTransform_congr fun t _ ↦ by rw [Real.sinh_eq]; simp only [neg_mul]; ring
  rw [hcongr, shehuTransform_two_exp hu h2 h1]
  congr 1 <;> ring

/-- Shehu transform of $t \mapsto \sinh(\alpha t) / \alpha$ for $u > 0$, $|\alpha| u < s$,
$\alpha \neq 0$:
$\mathbb{S}[\sinh(\alpha t) / \alpha](s, u) = u^2 / (s^2 - \alpha^2 u^2)$. -/
theorem shehuTransform_sinh_div {s u α : ℝ} (hu : 0 < u) (hsu : |α| * u < s) (hα : α ≠ 0) :
    shehuTransform (fun t : ℝ ↦ Real.sinh (α * t) / α) s u =
      u ^ 2 / (s ^ 2 - α ^ 2 * u ^ 2) := by
  rw [shehuTransform_div_const_aux, shehuTransform_sinh hu hsu]
  field_simp [hα]

/-- Shehu transform of $t \mapsto \cosh(\alpha t)$ for $u > 0$, $|\alpha| u < s$:
$\mathbb{S}[\cosh(\alpha t)](s, u) = u s / (s^2 - \alpha^2 u^2)$. -/
theorem shehuTransform_cosh {s u α : ℝ} (hu : 0 < u) (hsu : |α| * u < s) :
    shehuTransform (fun t : ℝ ↦ Real.cosh (α * t)) s u =
      u * s / (s ^ 2 - α ^ 2 * u ^ 2) := by
  have h1 : α * u < s := (mul_le_mul_of_nonneg_right (le_abs_self α) hu.le).trans_lt hsu
  have h2 : (-α) * u < s := (mul_le_mul_of_nonneg_right (neg_le_abs α) hu.le).trans_lt hsu
  have hcongr : shehuTransform (fun t : ℝ ↦ Real.cosh (α * t)) s u =
      shehuTransform (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (α * t) +
        (1 / 2 : ℝ) * Real.exp ((-α) * t)) s u :=
    shehuTransform_congr fun t _ ↦ by rw [Real.cosh_eq]; simp only [neg_mul]; ring
  rw [hcongr, shehuTransform_two_exp hu h2 h1]
  congr 1 <;> ring

/-- Shehu transform of $t \mapsto (e^{\beta t} - e^{\alpha t}) / (\beta - \alpha)$ for $u > 0$,
$\alpha u < s$, $\beta u < s$, $\beta \neq \alpha$ (repaired Property 17 and Table 1 Row 31):
$\mathbb{S}[(e^{\beta t} - e^{\alpha t}) / (\beta - \alpha)](s, u) =
u^2 / ((s - \alpha u)(s - \beta u))$. -/
theorem shehuTransform_exp_sub_exp_div {s u α β : ℝ} (hu : 0 < u) (hα : α * u < s)
    (hβ : β * u < s) (hne : β ≠ α) :
    shehuTransform (fun t : ℝ ↦ (Real.exp (β * t) - Real.exp (α * t)) / (β - α)) s u =
      u ^ 2 / ((s - α * u) * (s - β * u)) := by
  rw [shehuTransform_div_const_aux]
  have hcongr : shehuTransform (fun t : ℝ ↦ Real.exp (β * t) - Real.exp (α * t)) s u =
      shehuTransform (fun t : ℝ ↦ 1 * Real.exp (β * t) + (-1) * Real.exp (α * t)) s u :=
    shehuTransform_congr fun t _ ↦ by ring
  rw [hcongr, shehuTransform_two_exp hu hα hβ, div_div]
  have hba : β - α ≠ 0 := sub_ne_zero.mpr hne
  have hden : (s - α * u) * (s - β * u) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hα.ne') (sub_ne_zero.mpr hβ.ne')
  rw [div_eq_div_iff (mul_ne_zero hden hba) hden]
  ring

/-- Shehu transform of $t \mapsto (\beta e^{\beta t} - \alpha e^{\alpha t}) / (\beta - \alpha)$
for $u > 0$, $\alpha u < s$, $\beta u < s$, $\beta \neq \alpha$ (Property 18 and Table 1 Row 32):
$\mathbb{S}[(\beta e^{\beta t} - \alpha e^{\alpha t}) / (\beta - \alpha)](s, u) =
u s / ((s - \alpha u)(s - \beta u))$. -/
theorem shehuTransform_weighted_exp_sub_div {s u α β : ℝ} (hu : 0 < u) (hα : α * u < s)
    (hβ : β * u < s) (hne : β ≠ α) :
    shehuTransform (fun t : ℝ ↦ (β * Real.exp (β * t) - α * Real.exp (α * t)) / (β - α)) s u =
      u * s / ((s - α * u) * (s - β * u)) := by
  rw [shehuTransform_div_const_aux]
  have hcongr : shehuTransform (fun t : ℝ ↦ β * Real.exp (β * t) - α * Real.exp (α * t)) s u =
      shehuTransform (fun t : ℝ ↦ β * Real.exp (β * t) + (-α) * Real.exp (α * t)) s u :=
    shehuTransform_congr fun t _ ↦ by ring
  rw [hcongr, shehuTransform_two_exp hu hα hβ, div_div]
  have hba : β - α ≠ 0 := sub_ne_zero.mpr hne
  have hden : (s - α * u) * (s - β * u) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hα.ne') (sub_ne_zero.mpr hβ.ne')
  rw [div_eq_div_iff (mul_ne_zero hden hba) hden]
  ring

end Papers.arxiv_1904_11370

end
