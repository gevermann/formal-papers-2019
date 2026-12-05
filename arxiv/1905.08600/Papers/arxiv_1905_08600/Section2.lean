module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hesam Mahzoon, "Coefficient and
   Fekete-Szeg\"o problem estimates for certain subclass of analytic and bi-univalent
   functions", arXiv:1905.08600, https://arxiv.org/abs/1905.08600v1. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SchlichtSubclasses.RootTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1905_08600.Section1

import PaperLib.Analysis.UnivalentFunctions.Convexity
import PaperLib.Analysis.UnivalentFunctions.Starlike
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Section 2: Fekete–Szegö Problem for the Class $\mathcal{M}(\alpha)$

Formalizes Section 2 of H. Mahzoon, *"Coefficient and Fekete-Szeg\"o problem estimates for certain
subclass of analytic and bi-univalent functions"* (`arXiv:1905.08600` / `arXiv:1905.08600v1`,
submitted 2019-05-21) under standard Lean axioms:

- Taylor coefficient representations for `f ∈ IsClassM α` (`a₂ = p₁ / 2` and
  `a₃ = (p₂ - (cos α / 2) * p₁²) / 4` via a normalized Carathéodory transform `p`) and rotational
  invariance of `IsClassM α`.
- Explicit repaired extremal functions `extremalOne α` and `extremalTwo α` in `IsClassM α`
  constructed from holomorphic primitives on `Metric.ball (0 : ℂ) 1`, together with their Taylor
  coefficients.
- The sharp Fekete–Szegö problem for the $k$-th root transform `rootTransformDisc k f` of
  `f ∈ IsClassM α` (`Theorem 2.1`), its specialization `k = 1` (`Corollary 2.1`), its
  specialization `α = π / 2` (`Corollary 2.2`), the starlike-of-order-`1/2` extension
  (`Corollary 2.3`), and the sharp bounds `|a₂| ≤ 1`, `|a₃| ≤ (1 - cos α) / 2` (`Corollary 2.4`),
  with both real-parameter piecewise bounds and general complex-parameter modulus bounds.
- Compiling disproof lemmas documenting the complex-parameter middle-branch counterexample and
  the extremal integral and leading-power errata in the source text.

## Main declarations

- `Papers.arxiv_1905_08600.IsClassM.comp_mul`,
  `Papers.arxiv_1905_08600.taylorCoeffZero_logDerivNormalized_one_two`,
  `Papers.arxiv_1905_08600.IsClassM.exists_isNormalizedCaratheodory_coeff_two_three`.
- `Papers.arxiv_1905_08600.extremalOne`, `Papers.arxiv_1905_08600.isClassM_extremalOne`,
  `Papers.arxiv_1905_08600.extremalTwo`, `Papers.arxiv_1905_08600.isClassM_extremalTwo`.
- `Papers.arxiv_1905_08600.norm_rootTransformDisc_taylorCoeffZero_sub_mul_le`,
  `Papers.arxiv_1905_08600.norm_rootTransformDisc_taylorCoeffZero_sub_mul_sharp`,
  `Papers.arxiv_1905_08600.norm_rootTransformDisc_taylorCoeffZero_sub_mul_le_complex`,
  `Papers.arxiv_1905_08600.norm_rootTransformDisc_taylorCoeffZero_sub_mul_complex_sharp`.
- `Papers.arxiv_1905_08600.isClassM_feketeSzego_le`,
  `Papers.arxiv_1905_08600.isClassM_feketeSzego_sharp`,
  `Papers.arxiv_1905_08600.isClassM_feketeSzego_le_complex`,
  `Papers.arxiv_1905_08600.isClassM_feketeSzego_complex_sharp`,
  `Papers.arxiv_1905_08600.isClassM_pi_div_two_iff`,
  `Papers.arxiv_1905_08600.abs_re_logDeriv_sub_one_lt_pi_div_four_feketeSzego_le`,
  `Papers.arxiv_1905_08600.abs_re_logDeriv_sub_one_lt_pi_div_four_feketeSzego_sharp`,
  `Papers.arxiv_1905_08600.abs_re_logDeriv_sub_one_lt_pi_div_four_feketeSzego_le_complex`,
  `Papers.arxiv_1905_08600.abs_re_logDeriv_sub_one_lt_pi_div_four_feketeSzego_complex_sharp`.
- `Papers.arxiv_1905_08600.isStarlikeOfOrder_half_feketeSzego_le`,
  `Papers.arxiv_1905_08600.isStarlikeOfOrder_half_feketeSzego_sharp`,
  `Papers.arxiv_1905_08600.isStarlikeOfOrder_half_feketeSzego_le_complex`,
  `Papers.arxiv_1905_08600.isStarlikeOfOrder_half_feketeSzego_complex_sharp`,
  `Papers.arxiv_1905_08600.isClassM_norm_taylorCoeffZero_two_three_le`,
  `Papers.arxiv_1905_08600.isClassM_norm_taylorCoeffZero_two_three_sharp`.
- `Papers.arxiv_1905_08600.erratum_complex_mu_exceeds_middle_branch`,
  `Papers.arxiv_1905_08600.erratum_mathcalB_sub_one_div_not_integrable`,
  `Papers.arxiv_1905_08600.erratum_mathcalB_sq_sub_one_div_not_integrable`,
  `Papers.arxiv_1905_08600.erratum_z_sq_mul_cexp_deriv_zero`.

## Source correspondence

In `main.tex` (`arXiv:1905.08600v1`):

-  and :
  `IsClassM.exists_isNormalizedCaratheodory_coeff_two_three`,
  `taylorCoeffZero_two_three_of_eqOn_mathcalB_comp`.
- :
  `IsClassM.taylorCoeffZero_rootTransformDisc_add_one`,
  `IsClassM.taylorCoeffZero_rootTransformDisc_two_mul_add_one`.
-  (Theorem 2.1):
  `norm_rootTransformDisc_taylorCoeffZero_sub_mul_le`,
  `norm_rootTransformDisc_taylorCoeffZero_sub_mul_sharp`,
  `norm_rootTransformDisc_taylorCoeffZero_sub_mul_le_complex`,
  `norm_rootTransformDisc_taylorCoeffZero_sub_mul_complex_sharp`.
-  (Corollary 2.1): `isClassM_feketeSzego_le`, `isClassM_feketeSzego_sharp`,
  `isClassM_feketeSzego_le_complex`, `isClassM_feketeSzego_complex_sharp`.
-  (Corollary 2.2): `isClassM_pi_div_two_iff`,
  `abs_re_logDeriv_sub_one_lt_pi_div_four_feketeSzego_le`,
  `abs_re_logDeriv_sub_one_lt_pi_div_four_feketeSzego_sharp`,
  `abs_re_logDeriv_sub_one_lt_pi_div_four_feketeSzego_le_complex`,
  `abs_re_logDeriv_sub_one_lt_pi_div_four_feketeSzego_complex_sharp`.
- Unlabelled Corollary (starlike of order `1/2`, lines 396–407):
  `isStarlikeOfOrder_half_feketeSzego_le`, `isStarlikeOfOrder_half_feketeSzego_sharp`,
  `isStarlikeOfOrder_half_feketeSzego_le_complex`,
  `isStarlikeOfOrder_half_feketeSzego_complex_sharp`.
- Unlabelled Corollary (`|a₂| ≤ 1`, `|a₃| ≤ (1 - cos α) / 2`, lines 410–415):
  `isClassM_norm_taylorCoeffZero_two_three_le`, `isClassM_norm_taylorCoeffZero_two_three_sharp`.

## Formalization Notes

- Piecewise parameter type in Theorem 2.1, Corollaries 2.1–2.3: the source states "for any
  complex number $\mu$" while placing $\mu$ in real order inequalities (disproved for non-real
  $\mu$ with $\mathrm{Re}\,\mu \in [\delta_1, \delta_2]$ by
  `erratum_complex_mu_exceeds_middle_branch`); the piecewise three-case inequalities are
  formalized for `μ : ℝ` alongside exact general `μ : ℂ` modulus bounds and sharpness.
- Extremal formulas $f_1$ and $f_2$: the printed integrands
  $(\mathcal{B}_\alpha(\xi) - 1)/\xi$ and $(\mathcal{B}_\alpha(\xi^2) - 1)/\xi$ have a
  non-integrable $1/\xi$ singularity at $0$ (disproved by
  `erratum_mathcalB_sub_one_div_not_integrable` and
  `erratum_mathcalB_sq_sub_one_div_not_integrable`), and the leading factor $z^2$ in $f_2$
  forces $f_2'(0) = 0 \ne 1$ (disproved by `erratum_z_sq_mul_cexp_deriv_zero`);
  `extremalOne` and `extremalTwo` formalize the corrected primitives of
  $\mathcal{B}_\alpha(\xi)/\xi$ and $\mathcal{B}_\alpha(\xi^2)/\xi$ with leading factor $z$.
-/

public section

open Complex PaperLib.Complex Real Metric Set Filter Topology

namespace Papers.arxiv_1905_08600

/-! ### Private Taylor coefficient and trigonometric helpers -/

section Helpers

private lemma sin_pos_of_mem_Ico {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi) :
    0 < Real.sin α :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) hα.2

private lemma cos_nonpos_of_mem_Ico {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi) :
    Real.cos α ≤ 0 := by
  have hpi : Real.pi - α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hα.2, Real.pi_pos], by linarith [hα.1]⟩
  have hnn : 0 ≤ Real.cos (Real.pi - α) := Real.cos_nonneg_of_mem_Icc hpi
  rw [Real.cos_pi_sub] at hnn
  linarith

private lemma analyticAt_zero_of_ball {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) : AnalyticAt ℂ F 0 :=
  hF.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))

private lemma taylorCoeffZero_congr_nhds {f₁ f₂ : ℂ → ℂ} (h : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂) (n : ℕ) :
    taylorCoeffZero f₁ n = taylorCoeffZero f₂ n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, h.iteratedDeriv_eq n]

private lemma taylorCoeffZero_const (c : ℂ) (n : ℕ) :
    taylorCoeffZero (fun _ ↦ c) n = if n = 0 then c else 0 := by
  cases n with
  | zero => simp
  | succ _ => simp [taylorCoeffZero_def, iteratedDeriv_const]

private lemma taylorCoeffZero_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (fun z ↦ c * f z) n = c * taylorCoeffZero f n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_const_mul_field, mul_div_assoc]

private lemma taylorCoeffZero_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z + g z) n = taylorCoeffZero f n + taylorCoeffZero g n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, taylorCoeffZero_def,
    show (fun z ↦ f z + g z) = f + g from rfl,
    iteratedDeriv_add (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top), add_div]

private lemma taylorCoeffZero_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z - g z) n = taylorCoeffZero f n - taylorCoeffZero g n := by
  rw [show (fun z ↦ f z - g z) = fun z ↦ f z + (-1 : ℂ) * g z from funext fun _ ↦ by ring,
    taylorCoeffZero_add hf (analyticAt_const.fun_mul hg) n, taylorCoeffZero_const_mul]
  ring

private lemma taylorCoeffZero_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z * g z) n =
      ∑ i ∈ Finset.range (n + 1), taylorCoeffZero f i * taylorCoeffZero g (n - i) := by
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [taylorCoeffZero_def,
    iteratedDeriv_fun_mul (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Finset.mem_range_succ_iff.mp hi
  have hfi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hfs : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  have hchoose : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  rw [taylorCoeffZero_def, taylorCoeffZero_def]
  field_simp [hfn, hfi, hfs]
  linear_combination iteratedDeriv i f 0 * iteratedDeriv (n - i) g 0 * hchoose

private lemma taylorCoeffZero_deriv (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (deriv f) n = ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul]
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn1, hfac]

private lemma taylorCoeffZero_dslope_succ {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (n : ℕ) :
    taylorCoeffZero (dslope f 0) n = taylorCoeffZero f (n + 1) := by
  let a : ℕ → ℂ := fun m ↦ match m with | 0 => 0 | k + 1 => taylorCoeffZero (dslope f 0) k
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ a m * z ^ m) (f z) := by
    intro z hz
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    simp only [a, pow_zero, mul_one]
    have hs := (hasSum_taylorCoeffZero_mul_pow hf.differentiableOn_dslope hz).mul_left z
    rw [← hf.eq_mul_dslope z] at hs
    simpa only [sub_zero] using hs.congr_fun fun k ↦ by rw [pow_succ]; ring
  exact (taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 1)).symm

private lemma mapsTo_sq_ball : MapsTo (fun z : ℂ ↦ z ^ 2) (Metric.ball 0 1) (Metric.ball 0 1) :=
  fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)

private lemma exists_primitive_dslope_mathcalB {α : ℝ} (hsin : Real.sin α ≠ 0) :
    ∃ P : ℂ → ℂ, P 0 = 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt P (dslope (mathcalB α) 0 z) z := by
  have hd := (isConvexAnalytic_mathcalB hsin).isNormalizedAnalytic.differentiableOn_dslope
  exact hd.isExactOn_ball.with_val_at 0 0

private lemma exists_primitive_sq_dslope_mathcalB {α : ℝ} (hsin : Real.sin α ≠ 0) :
    ∃ Q : ℂ → ℂ, Q 0 = 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt Q (z * dslope (mathcalB α) 0 (z ^ 2)) z := by
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ z * dslope (mathcalB α) 0 (z ^ 2))
      (Metric.ball 0 1) :=
    differentiableOn_id.mul
      ((isConvexAnalytic_mathcalB hsin).isNormalizedAnalytic.differentiableOn_dslope.comp
        (differentiableOn_id.pow 2) mapsTo_sq_ball)
  exact hd.isExactOn_ball.with_val_at 0 0

end Helpers

/-! ### Logarithmic derivative coefficient identities and rotational invariance -/

section LogDerivAndRotation

/-- First and second Taylor coefficients at `0` of `Complex.logDerivNormalized f` for any
`f ∈ Complex.IsNormalizedAnalytic` with nonvanishing `dslope f 0` on `Metric.ball (0 : ℂ) 1`:
`L₁ = a₂` and `L₂ = 2 * a₃ - a₂ ^ 2`. -/
theorem taylorCoeffZero_logDerivNormalized_one_two {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) :
    taylorCoeffZero (logDerivNormalized f) 1 = taylorCoeffZero f 2 ∧
      taylorCoeffZero (logDerivNormalized f) 2 =
        2 * taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2 := by
  let L : ℂ → ℂ := logDerivNormalized f
  let q : ℂ → ℂ := dslope f 0
  have hL_diff : DifferentiableOn ℂ L (Metric.ball 0 1) :=
    differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
      hf.differentiableOn hne
  have hL_an : AnalyticAt ℂ L 0 := analyticAt_zero_of_ball hL_diff
  have hq_an : AnalyticAt ℂ q 0 := analyticAt_zero_of_ball hf.differentiableOn_dslope
  have hrel : (fun z ↦ L z * q z) =ᶠ[𝓝 (0 : ℂ)] deriv f := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    rw [show L z = deriv f z / q z from
      hf.logDerivNormalized_eq_deriv_div_dslope hz (hne z hz)]
    exact div_mul_cancel₀ _ (hne z hz)
  have hL0 : taylorCoeffZero L 0 = 1 := by
    rw [taylorCoeffZero_zero]; exact logDerivNormalized_zero f
  have hq0 : taylorCoeffZero q 0 = 1 := by
    rw [taylorCoeffZero_zero]; exact hf.dslope_zero
  have hq1 : taylorCoeffZero q 1 = taylorCoeffZero f 2 := taylorCoeffZero_dslope_succ hf 1
  have hq2 : taylorCoeffZero q 2 = taylorCoeffZero f 3 := taylorCoeffZero_dslope_succ hf 2
  have heq1 := taylorCoeffZero_congr_nhds hrel 1
  rw [taylorCoeffZero_mul hL_an hq_an 1, taylorCoeffZero_deriv f 1, Finset.sum_range_succ,
    Finset.sum_range_one, hL0, hq0, hq1] at heq1
  simp only [one_mul, mul_one] at heq1
  have hL1 : taylorCoeffZero L 1 = taylorCoeffZero f 2 := by linear_combination heq1
  have heq2 := taylorCoeffZero_congr_nhds hrel 2
  rw [taylorCoeffZero_mul hL_an hq_an 2, taylorCoeffZero_deriv f 2, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, hL0, hq0, hq1, hq2, hL1] at heq2
  simp only [one_mul, mul_one] at heq2
  refine ⟨hL1, ?_⟩
  linear_combination heq2

/-- Taylor coefficient representation for `a₂` and `a₃` when `logDerivNormalized f - 1` agrees
on `Metric.ball (0 : ℂ) 1` with `mathcalB α ∘ ω` for a Schwarz map `ω`. -/
theorem taylorCoeffZero_two_three_of_eqOn_mathcalB_comp {α : ℝ} (hsin : Real.sin α ≠ 0)
    {f ω : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) (hω : IsSchwarzMap ω)
    (heq : Set.EqOn (fun z ↦ logDerivNormalized f z - 1) (mathcalB α ∘ ω) (Metric.ball 0 1)) :
    let p : ℂ → ℂ := fun z ↦ (1 + ω z) / (1 - ω z)
    IsNormalizedCaratheodory p ∧
      taylorCoeffZero f 2 = (1 / 2 : ℂ) * deriv p 0 ∧
      taylorCoeffZero f 3 = (1 / 4 : ℂ) *
        (iteratedDeriv 2 p 0 / 2 - (1 / 2 : ℂ) * (Real.cos α : ℂ) * (deriv p 0) ^ 2) := by
  intro p
  have hp : IsNormalizedCaratheodory p :=
    isNormalizedCaratheodory_iff_exists_schwarz.mpr
      ⟨ω, hω.differentiableOn, hω.map_zero, fun _ hz ↦ hω.norm_le_norm hz, fun _ _ ↦ rfl⟩
  have hcay : Set.EqOn (cayleySchwarzMap p) ω (Metric.ball 0 1) := fun z hz ↦ by
    have hlt : ‖ω z‖ < 1 := (hω.norm_le_norm hz).trans_lt (mem_ball_zero_iff.mp hz)
    have h1m : 1 - ω z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
    rw [cayleySchwarzMap_apply]
    change ((1 + ω z) / (1 - ω z) - 1) / ((1 + ω z) / (1 - ω z) + 1) = ω z
    field_simp [h1m]
    ring
  have hω1 : taylorCoeffZero ω 1 = (1 / 2 : ℂ) * deriv p 0 := by
    rw [taylorCoeffZero_congr_ball hcay.symm 1,
      PaperLib.Complex.IsNormalizedCaratheodory.cayleySchwarzMap_taylorCoeffZero_one hp,
      taylorCoeffZero_one]
  have hω2 : taylorCoeffZero ω 2 =
      (1 / 2 : ℂ) * (iteratedDeriv 2 p 0 / 2 - (1 / 2 : ℂ) * (deriv p 0) ^ 2) := by
    rw [taylorCoeffZero_congr_ball hcay.symm 2,
      PaperLib.Complex.IsNormalizedCaratheodory.cayleySchwarzMap_taylorCoeffZero_two hp,
      taylorCoeffZero_one, taylorCoeffZero_two]
  have hB_diff : DifferentiableOn ℂ (mathcalB α) (Metric.ball 0 1) :=
    (isConvexAnalytic_mathcalB hsin).isNormalizedAnalytic.differentiableOn
  have hcomp := taylorCoeffZero_comp_zero_one_two hB_diff hω
  have hB12 := taylorCoeffZero_mathcalB_one_two hsin
  have hL12 := taylorCoeffZero_logDerivNormalized_one_two hf hne
  have hL_diff : DifferentiableOn ℂ (logDerivNormalized f) (Metric.ball 0 1) :=
    differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
      hf.differentiableOn hne
  have hL_an : AnalyticAt ℂ (logDerivNormalized f) 0 := analyticAt_zero_of_ball hL_diff
  have hsub1 : taylorCoeffZero (fun z ↦ logDerivNormalized f z - 1) 1 = taylorCoeffZero f 2 := by
    rw [taylorCoeffZero_sub hL_an analyticAt_const 1, taylorCoeffZero_const,
      ite_eq_right one_ne_zero, sub_zero, hL12.1]
  have hsub2 : taylorCoeffZero (fun z ↦ logDerivNormalized f z - 1) 2 =
      2 * taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2 := by
    rw [taylorCoeffZero_sub hL_an analyticAt_const 2, taylorCoeffZero_const,
      ite_eq_right (by decide), sub_zero, hL12.2]
  have ha2 : taylorCoeffZero f 2 = (1 / 2 : ℂ) * deriv p 0 := by
    rw [← hsub1, taylorCoeffZero_congr_ball heq 1, hcomp.2.1, hB12.1, one_mul, hω1]
  have ha3 : taylorCoeffZero f 3 =
      (1 / 4 : ℂ) *
        (iteratedDeriv 2 p 0 / 2 - (1 / 2 : ℂ) * (Real.cos α : ℂ) * (deriv p 0) ^ 2) := by
    have heq2 := (taylorCoeffZero_congr_ball heq 2).symm.trans hsub2
    rw [hcomp.2.2, hB12.1, hB12.2, one_mul, hω1, hω2, ha2] at heq2
    linear_combination -heq2 / 2
  exact ⟨hp, ha2, ha3⟩

/-- Coefficient parameterization for `f ∈ IsClassM α` (`α ∈ [π/2, π)`): there exists a
normalized Carathéodory function `p` such that `a₂ = (1 / 2) * p₁` and
`a₃ = (1 / 4) * (p₂ - (1 / 2) * cos α * p₁²)`. -/
theorem IsClassM.exists_isNormalizedCaratheodory_coeff_two_three
    {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi) {f : ℂ → ℂ} (hf : IsClassM α f) :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      taylorCoeffZero f 2 = (1 / 2 : ℂ) * deriv p 0 ∧
      taylorCoeffZero f 3 =
        (1 / 4 : ℂ) *
          (iteratedDeriv 2 p 0 / 2 - (1 / 2 : ℂ) * (Real.cos α : ℂ) * (deriv p 0) ^ 2) := by
  have hsub := (isClassM_iff_isSubordinate hα hf.isNormalizedAnalytic).mp hf
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp hsub
  have hres := taylorCoeffZero_two_three_of_eqOn_mathcalB_comp (sin_pos_of_mem_Ico hα).ne'
    hf.isNormalizedAnalytic (fun _ hz ↦ (hf.isSchlicht hα).dslope_ne_zero hz) hω heq
  exact ⟨fun z ↦ (1 + ω z) / (1 - ω z), hres⟩

/-- Rotational invariance of `IsClassM α`: for `‖u‖ = 1` and `f ∈ IsClassM α`, the rotated
function `z ↦ u⁻¹ * f (u * z)` also belongs to `IsClassM α`. -/
theorem IsClassM.comp_mul {α : ℝ} {f : ℂ → ℂ} (hf : IsClassM α f) {u : ℂ} (hu : ‖u‖ = 1) :
    IsClassM α (fun z : ℂ ↦ u⁻¹ * f (u * z)) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hmaps : MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hlin : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ u * w) u z := fun z ↦ by
    simpa using (hasDerivAt_id' z).const_mul u
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w : ℂ ↦ u⁻¹ * f (u * w)) (deriv f (u * z)) z := fun z hz ↦ by
    have hfd : HasDerivAt f (deriv f (u * z)) (u * z) :=
      (hf.isNormalizedAnalytic.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (hmaps hz))).hasDerivAt
    refine ((hfd.comp z (hlin z)).const_mul u⁻¹).congr_deriv ?_
    rw [← mul_assoc, mul_comm u⁻¹ (deriv f (u * z)), mul_assoc, inv_mul_cancel₀ hu0, mul_one]
  refine ⟨isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt,
        by simp [hf.isNormalizedAnalytic.map_zero],
        by simpa [hf.isNormalizedAnalytic.deriv_zero] using (hd 0 (mem_ball_self one_pos)).deriv⟩,
    fun z hz hz0 hgz ↦ ?_⟩
  have huz0 : u * z ≠ 0 := mul_ne_zero hu0 hz0
  have hfuz0 : f (u * z) ≠ 0 := fun h0 ↦ hgz (by simp [h0])
  have hlog : z * deriv (fun w : ℂ ↦ u⁻¹ * f (u * w)) z / (u⁻¹ * f (u * z)) =
      (u * z) * deriv f (u * z) / f (u * z) := by
    rw [(hd z hz).deriv]
    field_simp [hu0]
  rw [hlog]
  exact hf.2 (u * z) (hmaps hz) huz0 hfuz0

end LogDerivAndRotation

/-! ### Corrected extremal functions $f_1$ and $f_2$ in $\mathcal{M}(\alpha)$ -/

section Extremals

/-- First extremal function `f₁(z) = z * exp(∫₀ᶻ B_α(ξ) / ξ dξ)` in `IsClassM α`, constructed via a
holomorphic primitive of `dslope (mathcalB α) 0` on `Metric.ball (0 : ℂ) 1` whenever
`Real.sin α ≠ 0`. -/
noncomputable def extremalOne (α : ℝ) (z : ℂ) : ℂ := by
  classical
  exact if h : Real.sin α ≠ 0 then
    z * Complex.exp (Classical.choose (exists_primitive_dslope_mathcalB h) z)
  else z

/-- `extremalOne α` vanishes at the origin. -/
@[simp]
theorem extremalOne_zero (α : ℝ) : extremalOne α 0 = 0 := by
  classical
  rw [extremalOne]
  split_ifs <;> simp

/-- Primitive representation of `extremalOne α` when `Real.sin α ≠ 0`: there exists `P` with
`P 0 = 0`, `HasDerivAt P (dslope (mathcalB α) 0 z) z` on `Metric.ball (0 : ℂ) 1`, and
`extremalOne α z = z * Complex.exp (P z)`. -/
theorem exists_extremalOne_primitive {α : ℝ} (hsin : Real.sin α ≠ 0) :
    ∃ P : ℂ → ℂ, P 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt P (dslope (mathcalB α) 0 z) z) ∧
      ∀ z : ℂ, extremalOne α z = z * Complex.exp (P z) := by
  classical
  have hex := exists_primitive_dslope_mathcalB hsin
  refine ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2,
    fun z ↦ ?_⟩
  rw [extremalOne, dite_eq_left hsin]

/-- For `Real.sin α ≠ 0`, `extremalOne α` belongs to `Complex.IsNormalizedAnalytic`, has
nonvanishing `dslope` on `Metric.ball (0 : ℂ) 1`, and satisfies
`logDerivNormalized (extremalOne α) z = 1 + mathcalB α z` on `Metric.ball (0 : ℂ) 1`. -/
theorem extremalOne_logDerivNormalized_spec {α : ℝ} (hsin : Real.sin α ≠ 0) :
    IsNormalizedAnalytic (extremalOne α) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (extremalOne α) 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized (extremalOne α) z = 1 + mathcalB α z := by
  obtain ⟨P, hP0, hPd, hPeq⟩ := exists_extremalOne_primitive hsin
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (extremalOne α)
        (Complex.exp (P z) * (1 + z * dslope (mathcalB α) 0 z)) z := fun z hz ↦ by
    have hmul := (hasDerivAt_id' z).fun_mul (hPd z hz).cexp
    rw [show (fun w : ℂ ↦ w * Complex.exp (P w)) = extremalOne α from funext fun w ↦ (hPeq w).symm]
      at hmul
    exact hmul.congr_deriv (by ring)
  have hnorm : IsNormalizedAnalytic (extremalOne α) :=
    isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt, extremalOne_zero α,
        by simpa [hP0] using (hd 0 (mem_ball_self one_pos)).deriv⟩
  have hds_eq : Set.EqOn (dslope (extremalOne α) 0) (fun z ↦ Complex.exp (P z))
      (Metric.ball 0 1) := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; dsimp only; rw [dslope_same, hnorm.deriv_zero, hP0, Complex.exp_zero]
    · dsimp only; rw [hnorm.dslope_eq_div hz0, hPeq z, mul_div_cancel_left₀ _ hz0]
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (extremalOne α) 0 z ≠ 0 := fun z hz ↦ by
    rw [hds_eq hz]; exact Complex.exp_ne_zero _
  refine ⟨hnorm, hne, fun z hz ↦ ?_⟩
  have hds_deriv : deriv (dslope (extremalOne α) 0) z =
      Complex.exp (P z) * dslope (mathcalB α) 0 z := by
    rw [(hds_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq, (hPd z hz).cexp.deriv]
  rw [logDerivNormalized_def, hds_deriv, hds_eq hz]
  dsimp only
  rw [mul_div_assoc, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have hsl := sub_smul_dslope (mathcalB α) 0 z
  rw [sub_zero, smul_eq_mul, mathcalB_zero α, sub_zero] at hsl
  rw [← hsl]

/-- For `α ∈ [π/2, π)`, `extremalOne α` belongs to `IsClassM α`. -/
theorem isClassM_extremalOne {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi) :
    IsClassM α (extremalOne α) := by
  obtain ⟨hnorm, _, hlog⟩ := extremalOne_logDerivNormalized_spec (sin_pos_of_mem_Ico hα).ne'
  refine (isClassM_iff_isSubordinate hα hnorm).mpr ?_
  refine (IsSubordinate.refl (mathcalB α)).congr_left fun z hz ↦ ?_
  rw [hlog z hz, add_sub_cancel_left]

/-- Second and third Taylor coefficients of `extremalOne α` at `0` whenever `Real.sin α ≠ 0`:
`a₂ = 1` and `a₃ = (1 - Real.cos α) / 2`. -/
theorem taylorCoeffZero_extremalOne_two_three {α : ℝ} (hsin : Real.sin α ≠ 0) :
    taylorCoeffZero (extremalOne α) 2 = 1 ∧
      taylorCoeffZero (extremalOne α) 3 = (((1 - Real.cos α) / 2 : ℝ) : ℂ) := by
  obtain ⟨hnorm, hne, hlog⟩ := extremalOne_logDerivNormalized_spec hsin
  have heq : Set.EqOn (fun z ↦ logDerivNormalized (extremalOne α) z - 1) (mathcalB α ∘ id)
      (Metric.ball 0 1) := fun z hz ↦ by
    simp only [Function.comp_apply, id_eq, hlog z hz, add_sub_cancel_left]
  obtain ⟨_, ha2, ha3⟩ :=
    taylorCoeffZero_two_three_of_eqOn_mathcalB_comp hsin hnorm hne isSchwarzMap_id heq
  have hp_eq : (fun z : ℂ ↦ (1 + id z) / (1 - id z)) = cayleyCaratheodoryKernel := by
    ext z; simp [cayleyCaratheodoryKernel_apply]
  rw [hp_eq] at ha2 ha3
  have hp1 : deriv cayleyCaratheodoryKernel 0 = 2 := by
    simpa [iteratedDeriv_one] using iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 1) le_rfl
  have hp2 : iteratedDeriv 2 cayleyCaratheodoryKernel 0 / 2 = 2 := by
    simpa [Nat.factorial] using iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 2) (by decide)
  rw [hp1] at ha2
  rw [hp1, hp2] at ha3
  refine ⟨by rw [ha2]; norm_num, ?_⟩
  rw [ha3]
  push_cast
  ring

/-- Second Taylor coefficient of `extremalOne α` at `0` equals `1`. -/
theorem taylorCoeffZero_extremalOne_two {α : ℝ} (hsin : Real.sin α ≠ 0) :
    taylorCoeffZero (extremalOne α) 2 = 1 :=
  (taylorCoeffZero_extremalOne_two_three hsin).1

/-- Third Taylor coefficient of `extremalOne α` at `0` equals `(1 - Real.cos α) / 2`. -/
theorem taylorCoeffZero_extremalOne_three {α : ℝ} (hsin : Real.sin α ≠ 0) :
    taylorCoeffZero (extremalOne α) 3 = (((1 - Real.cos α) / 2 : ℝ) : ℂ) :=
  (taylorCoeffZero_extremalOne_two_three hsin).2

/-- Second extremal function `f₂(z) = z * exp(∫₀ᶻ B_α(ξ²) / ξ dξ)` in `IsClassM α`, constructed
via a holomorphic primitive of `z ↦ z * dslope (mathcalB α) 0 (z ^ 2)` on `Metric.ball (0 : ℂ) 1`
whenever `Real.sin α ≠ 0`. -/
noncomputable def extremalTwo (α : ℝ) (z : ℂ) : ℂ := by
  classical
  exact if h : Real.sin α ≠ 0 then
    z * Complex.exp (Classical.choose (exists_primitive_sq_dslope_mathcalB h) z)
  else z

/-- `extremalTwo α` vanishes at the origin. -/
@[simp]
theorem extremalTwo_zero (α : ℝ) : extremalTwo α 0 = 0 := by
  classical
  rw [extremalTwo]
  split_ifs <;> simp

/-- Primitive representation of `extremalTwo α` when `Real.sin α ≠ 0`: there exists `Q` with
`Q 0 = 0`, `HasDerivAt Q (z * dslope (mathcalB α) 0 (z ^ 2)) z` on `Metric.ball (0 : ℂ) 1`, and
`extremalTwo α z = z * Complex.exp (Q z)`. -/
theorem exists_extremalTwo_primitive {α : ℝ} (hsin : Real.sin α ≠ 0) :
    ∃ Q : ℂ → ℂ, Q 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt Q (z * dslope (mathcalB α) 0 (z ^ 2)) z) ∧
      ∀ z : ℂ, extremalTwo α z = z * Complex.exp (Q z) := by
  classical
  have hex := exists_primitive_sq_dslope_mathcalB hsin
  refine ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2,
    fun z ↦ ?_⟩
  rw [extremalTwo, dite_eq_left hsin]

/-- For `Real.sin α ≠ 0`, `extremalTwo α` belongs to `Complex.IsNormalizedAnalytic`, has
nonvanishing `dslope` on `Metric.ball (0 : ℂ) 1`, and satisfies
`logDerivNormalized (extremalTwo α) z = 1 + mathcalB α (z ^ 2)` on `Metric.ball (0 : ℂ) 1`. -/
theorem extremalTwo_logDerivNormalized_spec {α : ℝ} (hsin : Real.sin α ≠ 0) :
    IsNormalizedAnalytic (extremalTwo α) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (extremalTwo α) 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        logDerivNormalized (extremalTwo α) z = 1 + mathcalB α (z ^ 2) := by
  obtain ⟨Q, hQ0, hQd, hQeq⟩ := exists_extremalTwo_primitive hsin
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (extremalTwo α)
        (Complex.exp (Q z) * (1 + z ^ 2 * dslope (mathcalB α) 0 (z ^ 2))) z := fun z hz ↦ by
    have hmul := (hasDerivAt_id' z).fun_mul (hQd z hz).cexp
    rw [show (fun w : ℂ ↦ w * Complex.exp (Q w)) = extremalTwo α from funext fun w ↦ (hQeq w).symm]
      at hmul
    exact hmul.congr_deriv (by ring)
  have hnorm : IsNormalizedAnalytic (extremalTwo α) :=
    isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt, extremalTwo_zero α,
        by simpa [hQ0] using (hd 0 (mem_ball_self one_pos)).deriv⟩
  have hds_eq : Set.EqOn (dslope (extremalTwo α) 0) (fun z ↦ Complex.exp (Q z))
      (Metric.ball 0 1) := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; dsimp only; rw [dslope_same, hnorm.deriv_zero, hQ0, Complex.exp_zero]
    · dsimp only; rw [hnorm.dslope_eq_div hz0, hQeq z, mul_div_cancel_left₀ _ hz0]
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (extremalTwo α) 0 z ≠ 0 := fun z hz ↦ by
    rw [hds_eq hz]; exact Complex.exp_ne_zero _
  refine ⟨hnorm, hne, fun z hz ↦ ?_⟩
  have hds_deriv : deriv (dslope (extremalTwo α) 0) z =
      Complex.exp (Q z) * (z * dslope (mathcalB α) 0 (z ^ 2)) := by
    rw [(hds_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq, (hQd z hz).cexp.deriv]
  rw [logDerivNormalized_def, hds_deriv, hds_eq hz]
  dsimp only
  rw [mul_div_assoc, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have hsl := sub_smul_dslope (mathcalB α) 0 (z ^ 2)
  rw [sub_zero, smul_eq_mul, mathcalB_zero α, sub_zero] at hsl
  rw [← mul_assoc, ← pow_two, ← hsl]

/-- For `α ∈ [π/2, π)`, `extremalTwo α` belongs to `IsClassM α`. -/
theorem isClassM_extremalTwo {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi) :
    IsClassM α (extremalTwo α) := by
  obtain ⟨hnorm, _, hlog⟩ := extremalTwo_logDerivNormalized_spec (sin_pos_of_mem_Ico hα).ne'
  refine (isClassM_iff_isSubordinate hα hnorm).mpr ?_
  refine isSubordinate_iff.mpr ⟨fun z : ℂ ↦ z ^ 2, isSchwarzMap_iff.mpr
    ⟨differentiableOn_id.pow 2, mapsTo_sq_ball, by simp⟩, fun z hz ↦ ?_⟩
  simp only [Function.comp_apply, hlog z hz, add_sub_cancel_left]

/-- Second and third Taylor coefficients of `extremalTwo α` at `0` whenever `Real.sin α ≠ 0`:
`a₂ = 0` and `a₃ = 1 / 2`. -/
theorem taylorCoeffZero_extremalTwo_two_three {α : ℝ} (hsin : Real.sin α ≠ 0) :
    taylorCoeffZero (extremalTwo α) 2 = 0 ∧ taylorCoeffZero (extremalTwo α) 3 = 1 / 2 := by
  obtain ⟨hnorm, hne, hlog⟩ := extremalTwo_logDerivNormalized_spec hsin
  have hω : IsSchwarzMap (fun z : ℂ ↦ z ^ 2) :=
    isSchwarzMap_iff.mpr ⟨differentiableOn_id.pow 2, mapsTo_sq_ball, by simp⟩
  have heq : Set.EqOn (fun z ↦ logDerivNormalized (extremalTwo α) z - 1)
      (mathcalB α ∘ fun z : ℂ ↦ z ^ 2) (Metric.ball 0 1) := fun z hz ↦ by
    simp only [Function.comp_apply, hlog z hz, add_sub_cancel_left]
  obtain ⟨_, ha2, ha3⟩ := taylorCoeffZero_two_three_of_eqOn_mathcalB_comp hsin hnorm hne hω heq
  have hp_eq : (fun z : ℂ ↦ (1 + z ^ 2) / (1 - z ^ 2)) = caratheodoryExtremalTwo 0 1 := by
    ext z
    simp [caratheodoryExtremalTwo_apply, sub_eq_add_neg]
  rw [hp_eq, deriv_caratheodoryExtremalTwo_zero] at ha2
  rw [hp_eq, deriv_caratheodoryExtremalTwo_zero,
    iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two] at ha3
  refine ⟨by rw [ha2]; norm_num, ?_⟩
  rw [ha3]
  norm_num

/-- Second Taylor coefficient of `extremalTwo α` at `0` equals `0`. -/
theorem taylorCoeffZero_extremalTwo_two {α : ℝ} (hsin : Real.sin α ≠ 0) :
    taylorCoeffZero (extremalTwo α) 2 = 0 :=
  (taylorCoeffZero_extremalTwo_two_three hsin).1

/-- Third Taylor coefficient of `extremalTwo α` at `0` equals `1 / 2`. -/
theorem taylorCoeffZero_extremalTwo_three {α : ℝ} (hsin : Real.sin α ≠ 0) :
    taylorCoeffZero (extremalTwo α) 3 = 1 / 2 :=
  (taylorCoeffZero_extremalTwo_two_three hsin).2

end Extremals

/-! ### Theorem 2.1: $k$-th root transform Fekete–Szegö problem for $\mathcal{M}(\alpha)$ -/

section RootTransformFeketeSzego

/-- Formula `b_{k+1} = a₂ / k` for the `(k + 1)`-th Taylor coefficient of the `k`-th root
transform of `f ∈ IsClassM α` (`α ∈ [π/2, π)`, `1 ≤ k`). -/
theorem IsClassM.taylorCoeffZero_rootTransformDisc_add_one
    {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi) {f : ℂ → ℂ} (hf : IsClassM α f)
    {k : ℕ} (hk : 1 ≤ k) :
    taylorCoeffZero (rootTransformDisc k f) (k + 1) = (1 / (k : ℂ)) * taylorCoeffZero f 2 :=
  PaperLib.Complex.taylorCoeffZero_rootTransformDisc_add_one hk hf.isNormalizedAnalytic
    fun _ hz ↦ (hf.isSchlicht hα).dslope_ne_zero hz

/-- Formula `b_{2k+1} = a₃ / k - ((k - 1) / (2 k²)) * a₂²` for the `(2k + 1)`-th Taylor
coefficient of the `k`-th root transform of `f ∈ IsClassM α` (`α ∈ [π/2, π)`, `1 ≤ k`). -/
theorem IsClassM.taylorCoeffZero_rootTransformDisc_two_mul_add_one
    {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi) {f : ℂ → ℂ} (hf : IsClassM α f)
    {k : ℕ} (hk : 1 ≤ k) :
    taylorCoeffZero (rootTransformDisc k f) (2 * k + 1) =
      (1 / (k : ℂ)) * taylorCoeffZero f 3 -
        (1 / 2 : ℂ) * (((k : ℂ) - 1) / (k : ℂ) ^ 2) * (taylorCoeffZero f 2) ^ 2 :=
  PaperLib.Complex.taylorCoeffZero_rootTransformDisc_two_mul_add_one hk hf.isNormalizedAnalytic
    fun _ hz ↦ (hf.isSchlicht hα).dslope_ne_zero hz

private lemma rootTransformDisc_extremalOne_eval {α : ℝ} (hsin : Real.sin α ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) (μ : ℂ) :
    taylorCoeffZero (rootTransformDisc k (extremalOne α)) (2 * k + 1) -
        μ * (taylorCoeffZero (rootTransformDisc k (extremalOne α)) (k + 1)) ^ 2 =
      -(1 / (2 * (k : ℂ))) * ((Real.cos α : ℂ) + (2 * μ + (k : ℂ) - 1) / (k : ℂ) - 1) := by
  obtain ⟨hnorm, hne, _⟩ := extremalOne_logDerivNormalized_spec hsin
  have h12 := taylorCoeffZero_extremalOne_two_three hsin
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [taylorCoeffZero_rootTransformDisc_add_one hk hnorm hne,
    taylorCoeffZero_rootTransformDisc_two_mul_add_one hk hnorm hne, h12.1, h12.2]
  push_cast
  field_simp [hk_ne]
  ring

private lemma rootTransformDisc_extremalTwo_eval {α : ℝ} (hsin : Real.sin α ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) (μ : ℂ) :
    taylorCoeffZero (rootTransformDisc k (extremalTwo α)) (2 * k + 1) -
        μ * (taylorCoeffZero (rootTransformDisc k (extremalTwo α)) (k + 1)) ^ 2 =
      1 / (2 * (k : ℂ)) := by
  obtain ⟨hnorm, hne, _⟩ := extremalTwo_logDerivNormalized_spec hsin
  have h12 := taylorCoeffZero_extremalTwo_two_three hsin
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [taylorCoeffZero_rootTransformDisc_add_one hk hnorm hne,
    taylorCoeffZero_rootTransformDisc_two_mul_add_one hk hnorm hne, h12.1, h12.2]
  field_simp [hk_ne]
  ring

/-- General complex-parameter Fekete–Szegö estimate for the `k`-th root transform of any
`f ∈ IsClassM α` (`α ∈ [π/2, π)`, `1 ≤ k`, `μ : ℂ`). -/
theorem norm_rootTransformDisc_taylorCoeffZero_sub_mul_le_complex
    {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi) {f : ℂ → ℂ} (hf : IsClassM α f)
    {k : ℕ} (hk : 1 ≤ k) (μ : ℂ) :
    ‖taylorCoeffZero (rootTransformDisc k f) (2 * k + 1) -
        μ * (taylorCoeffZero (rootTransformDisc k f) (k + 1)) ^ 2‖ ≤
      (1 / (2 * (k : ℝ))) *
        max 1 ‖(Real.cos α : ℂ) + (2 * μ + (k : ℂ) - 1) / (k : ℂ) - 1‖ := by
  obtain ⟨p, hp, ha2, ha3⟩ := hf.exists_isNormalizedCaratheodory_coeff_two_three hα
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun _ hz ↦
    (hf.isSchlicht hα).dslope_ne_zero hz
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ν : ℂ := (1 / 2 : ℂ) * ((Real.cos α : ℂ) + (2 * μ + (k : ℂ) - 1) / (k : ℂ))
  have hid : taylorCoeffZero (rootTransformDisc k f) (2 * k + 1) -
      μ * (taylorCoeffZero (rootTransformDisc k f) (k + 1)) ^ 2 =
      (1 / (4 * (k : ℂ))) * (iteratedDeriv 2 p 0 / 2 - ν * (deriv p 0) ^ 2) := by
    rw [taylorCoeffZero_rootTransformDisc_add_one hk hf.isNormalizedAnalytic hne,
      taylorCoeffZero_rootTransformDisc_two_mul_add_one hk hf.isNormalizedAnalytic hne, ha2, ha3]
    dsimp only [ν]
    field_simp [hk_ne]
    ring
  have hfs := hp.norm_feketeSzego_le ν
  have h2ν : 2 * ν - 1 = (Real.cos α : ℂ) + (2 * μ + (k : ℂ) - 1) / (k : ℂ) - 1 := by
    dsimp only [ν]; ring
  rw [h2ν] at hfs
  rw [hid, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
  calc (1 / (4 * (k : ℝ))) * ‖iteratedDeriv 2 p 0 / 2 - ν * (deriv p 0) ^ 2‖
      ≤ (1 / (4 * (k : ℝ))) *
          (2 * max 1 ‖(Real.cos α : ℂ) + (2 * μ + (k : ℂ) - 1) / (k : ℂ) - 1‖) := by
          gcongr
    _ = (1 / (2 * (k : ℝ))) * max 1 ‖(Real.cos α : ℂ) + (2 * μ + (k : ℂ) - 1) / (k : ℂ) - 1‖ := by
          ring

/-- Sharpness of the general complex-parameter Fekete–Szegö estimate for the `k`-th root
transform of functions in `IsClassM α`. -/
theorem norm_rootTransformDisc_taylorCoeffZero_sub_mul_complex_sharp
    {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi) {k : ℕ} (hk : 1 ≤ k) (μ : ℂ) :
    ∃ f : ℂ → ℂ, IsClassM α f ∧
      ‖taylorCoeffZero (rootTransformDisc k f) (2 * k + 1) -
          μ * (taylorCoeffZero (rootTransformDisc k f) (k + 1)) ^ 2‖ =
        (1 / (2 * (k : ℝ))) *
          max 1 ‖(Real.cos α : ℂ) + (2 * μ + (k : ℂ) - 1) / (k : ℂ) - 1‖ := by
  have hsin := (sin_pos_of_mem_Ico hα).ne'
  by_cases hle : 1 ≤ ‖(Real.cos α : ℂ) + (2 * μ + (k : ℂ) - 1) / (k : ℂ) - 1‖
  · refine ⟨extremalOne α, isClassM_extremalOne hα, ?_⟩
    rw [rootTransformDisc_extremalOne_eval hsin hk μ, norm_mul, norm_neg, norm_div, norm_one,
      norm_mul, Complex.norm_ofNat, Complex.norm_natCast, max_eq_right hle]
  · refine ⟨extremalTwo α, isClassM_extremalTwo hα, ?_⟩
    rw [rootTransformDisc_extremalTwo_eval hsin hk μ, norm_div, norm_one, norm_mul,
      Complex.norm_ofNat, Complex.norm_natCast, max_eq_left (le_of_not_ge hle), mul_one]

/-- Sharp piecewise real-parameter Fekete–Szegö estimate for the `k`-th root transform of any
`f ∈ IsClassM α` (`α ∈ [π/2, π)`, `1 ≤ k`, `μ : ℝ`). -/
theorem norm_rootTransformDisc_taylorCoeffZero_sub_mul_le
    {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi) {f : ℂ → ℂ} (hf : IsClassM α f)
    {k : ℕ} (hk : 1 ≤ k) (μ : ℝ) :
    (μ ≤ (1 - (k : ℝ) * (1 + Real.cos α)) / 2 →
      ‖taylorCoeffZero (rootTransformDisc k f) (2 * k + 1) -
          (μ : ℂ) * (taylorCoeffZero (rootTransformDisc k f) (k + 1)) ^ 2‖ ≤
        (1 / (2 * (k : ℝ))) * (1 - Real.cos α - (2 * μ + (k : ℝ) - 1) / (k : ℝ))) ∧
    ((1 - (k : ℝ) * (1 + Real.cos α)) / 2 ≤ μ ∧
        μ ≤ (1 + (k : ℝ) * (1 - Real.cos α)) / 2 →
      ‖taylorCoeffZero (rootTransformDisc k f) (2 * k + 1) -
          (μ : ℂ) * (taylorCoeffZero (rootTransformDisc k f) (k + 1)) ^ 2‖ ≤
        1 / (2 * (k : ℝ))) ∧
    ((1 + (k : ℝ) * (1 - Real.cos α)) / 2 ≤ μ →
      ‖taylorCoeffZero (rootTransformDisc k f) (2 * k + 1) -
          (μ : ℂ) * (taylorCoeffZero (rootTransformDisc k f) (k + 1)) ^ 2‖ ≤
        (1 / (2 * (k : ℝ))) * (Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) - 1)) := by
  have hmain := norm_rootTransformDisc_taylorCoeffZero_sub_mul_le_complex hα hf hk (μ : ℂ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm : ‖(Real.cos α : ℂ) + (2 * (μ : ℂ) + (k : ℂ) - 1) / (k : ℂ) - 1‖ =
      |Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) - 1| := by
    have hcast : (Real.cos α : ℂ) + (2 * (μ : ℂ) + (k : ℂ) - 1) / (k : ℂ) - 1 =
        (((Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) - 1 : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm] at hmain
  refine ⟨fun h1 ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun h2 ↦ ?_⟩
  · have hle : Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) - 1 ≤ -1 := by
      have hk1 : (k : ℝ) * Real.cos α + 2 * μ + (k : ℝ) - 1 ≤ 0 := by linarith
      have hdiv : Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) ≤ 0 := by
        rw [show Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) =
            ((k : ℝ) * Real.cos α + 2 * μ + (k : ℝ) - 1) / (k : ℝ) by
          field_simp [hk_pos.ne']; ring]
        exact div_nonpos_of_nonpos_of_nonneg hk1 hk_pos.le
      linarith
    have hmax : max 1 |Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) - 1| =
        1 - Real.cos α - (2 * μ + (k : ℝ) - 1) / (k : ℝ) := by
      rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
    rwa [hmax] at hmain
  · have hlo : -1 ≤ Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) - 1 := by
      have hk1 : 0 ≤ (k : ℝ) * Real.cos α + 2 * μ + (k : ℝ) - 1 := by linarith
      have hdiv : 0 ≤ Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) := by
        rw [show Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) =
            ((k : ℝ) * Real.cos α + 2 * μ + (k : ℝ) - 1) / (k : ℝ) by
          field_simp [hk_pos.ne']; ring]
        exact div_nonneg hk1 hk_pos.le
      linarith
    have hhi : Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) - 1 ≤ 1 := by
      have hk2 : (k : ℝ) * Real.cos α + 2 * μ + (k : ℝ) - 1 ≤ 2 * (k : ℝ) := by linarith
      have hdiv : Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) ≤ 2 := by
        calc Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ)
            = ((k : ℝ) * Real.cos α + 2 * μ + (k : ℝ) - 1) / (k : ℝ) := by
                field_simp [hk_pos.ne']; ring
          _ ≤ (2 * (k : ℝ)) / (k : ℝ) := by gcongr
          _ = 2 := by field_simp [hk_pos.ne']
      linarith
    have hmax : max 1 |Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) - 1| = 1 :=
      max_eq_left (abs_le.mpr ⟨hlo, hhi⟩)
    rw [hmax, mul_one] at hmain
    exact hmain
  · have hge : 1 ≤ Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) - 1 := by
      have hk2 : 2 * (k : ℝ) ≤ (k : ℝ) * Real.cos α + 2 * μ + (k : ℝ) - 1 := by linarith
      have hdiv : 2 ≤ Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) := by
        calc (2 : ℝ) = (2 * (k : ℝ)) / (k : ℝ) := by field_simp [hk_pos.ne']
          _ ≤ ((k : ℝ) * Real.cos α + 2 * μ + (k : ℝ) - 1) / (k : ℝ) := by gcongr
          _ = Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) := by
                field_simp [hk_pos.ne']; ring
      linarith
    have hmax : max 1 |Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) - 1| =
        Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) - 1 := by
      rw [abs_of_nonneg (by linarith), max_eq_right hge]
    rwa [hmax] at hmain

/-- Sharpness of the piecewise real-parameter Fekete–Szegö estimate for the `k`-th root
transform of functions in `IsClassM α`, realized explicitly by `extremalOne α` and
`extremalTwo α`. -/
theorem norm_rootTransformDisc_taylorCoeffZero_sub_mul_sharp
    {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi) {k : ℕ} (hk : 1 ≤ k) (μ : ℝ) :
    (μ ≤ (1 - (k : ℝ) * (1 + Real.cos α)) / 2 →
      ∃ f : ℂ → ℂ, IsClassM α f ∧
        ‖taylorCoeffZero (rootTransformDisc k f) (2 * k + 1) -
            (μ : ℂ) * (taylorCoeffZero (rootTransformDisc k f) (k + 1)) ^ 2‖ =
          (1 / (2 * (k : ℝ))) * (1 - Real.cos α - (2 * μ + (k : ℝ) - 1) / (k : ℝ))) ∧
    ((1 - (k : ℝ) * (1 + Real.cos α)) / 2 ≤ μ ∧
        μ ≤ (1 + (k : ℝ) * (1 - Real.cos α)) / 2 →
      ∃ f : ℂ → ℂ, IsClassM α f ∧
        ‖taylorCoeffZero (rootTransformDisc k f) (2 * k + 1) -
            (μ : ℂ) * (taylorCoeffZero (rootTransformDisc k f) (k + 1)) ^ 2‖ =
          1 / (2 * (k : ℝ))) ∧
    ((1 + (k : ℝ) * (1 - Real.cos α)) / 2 ≤ μ →
      ∃ f : ℂ → ℂ, IsClassM α f ∧
        ‖taylorCoeffZero (rootTransformDisc k f) (2 * k + 1) -
            (μ : ℂ) * (taylorCoeffZero (rootTransformDisc k f) (k + 1)) ^ 2‖ =
          (1 / (2 * (k : ℝ))) * (Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) - 1)) := by
  have hsin := (sin_pos_of_mem_Ico hα).ne'
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm1 : ‖taylorCoeffZero (rootTransformDisc k (extremalOne α)) (2 * k + 1) -
      (μ : ℂ) * (taylorCoeffZero (rootTransformDisc k (extremalOne α)) (k + 1)) ^ 2‖ =
      (1 / (2 * (k : ℝ))) * |Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) - 1| := by
    rw [rootTransformDisc_extremalOne_eval hsin hk (μ : ℂ), norm_mul, norm_neg, norm_div, norm_one,
      norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    have hcast : (Real.cos α : ℂ) + (2 * (μ : ℂ) + (k : ℂ) - 1) / (k : ℂ) - 1 =
        (((Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) - 1 : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨fun h1 ↦ ⟨extremalOne α, isClassM_extremalOne hα, ?_⟩,
    fun ⟨_, _⟩ ↦ ⟨extremalTwo α, isClassM_extremalTwo hα, ?_⟩,
    fun h2 ↦ ⟨extremalOne α, isClassM_extremalOne hα, ?_⟩⟩
  · have hle : Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) - 1 ≤ 0 := by
      have hk1 : (k : ℝ) * Real.cos α + 2 * μ + (k : ℝ) - 1 ≤ 0 := by linarith
      have hdiv : Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) ≤ 0 := by
        rw [show Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) =
            ((k : ℝ) * Real.cos α + 2 * μ + (k : ℝ) - 1) / (k : ℝ) by
          field_simp [hk_pos.ne']; ring]
        exact div_nonpos_of_nonpos_of_nonneg hk1 hk_pos.le
      linarith
    rw [hnorm1, abs_of_nonpos hle]
    ring
  · rw [rootTransformDisc_extremalTwo_eval hsin hk (μ : ℂ), norm_div, norm_one, norm_mul,
      Complex.norm_ofNat, Complex.norm_natCast]
  · have hge : 0 ≤ Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) - 1 := by
      have hk2 : 2 * (k : ℝ) ≤ (k : ℝ) * Real.cos α + 2 * μ + (k : ℝ) - 1 := by linarith
      have hdiv : 2 ≤ Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) := by
        calc (2 : ℝ) = (2 * (k : ℝ)) / (k : ℝ) := by field_simp [hk_pos.ne']
          _ ≤ ((k : ℝ) * Real.cos α + 2 * μ + (k : ℝ) - 1) / (k : ℝ) := by gcongr
          _ = Real.cos α + (2 * μ + (k : ℝ) - 1) / (k : ℝ) := by
                field_simp [hk_pos.ne']; ring
      linarith
    rw [hnorm1, abs_of_nonneg hge]

end RootTransformFeketeSzego

/-! ### Corollaries 2.1–2.4: Fekete–Szegö problem and coefficient bounds -/

section Corollaries

private lemma rootTransformDisc_one_coeffs {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi)
    {f : ℂ → ℂ} (hf : IsClassM α f) :
    taylorCoeffZero (rootTransformDisc 1 f) 2 = taylorCoeffZero f 2 ∧
      taylorCoeffZero (rootTransformDisc 1 f) 3 = taylorCoeffZero f 3 := by
  have heq := rootTransformDisc_one_eqOn hf.isNormalizedAnalytic
    fun _ hz ↦ (hf.isSchlicht hα).dslope_ne_zero hz
  exact ⟨taylorCoeffZero_congr_ball heq 2, taylorCoeffZero_congr_ball heq 3⟩

/-- General complex-parameter Fekete–Szegö inequality on `IsClassM α` (`α ∈ [π/2, π)`, `μ : ℂ`).
-/
theorem isClassM_feketeSzego_le_complex {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi)
    {f : ℂ → ℂ} (hf : IsClassM α f) (μ : ℂ) :
    ‖taylorCoeffZero f 3 - μ * (taylorCoeffZero f 2) ^ 2‖ ≤
      (1 / 2 : ℝ) * max 1 ‖(Real.cos α : ℂ) + 2 * μ - 1‖ := by
  have hc := rootTransformDisc_one_coeffs hα hf
  have hmain := norm_rootTransformDisc_taylorCoeffZero_sub_mul_le_complex hα hf (k := 1) le_rfl μ
  simp only [Nat.cast_one, mul_one, add_sub_cancel_right, div_one] at hmain
  rwa [show (2 * 1 + 1 : ℕ) = 3 by decide, show (1 + 1 : ℕ) = 2 by decide, hc.1, hc.2] at hmain

/-- Sharpness of the complex-parameter Fekete–Szegö inequality on `IsClassM α` (`α ∈ [π/2, π)`). -/
theorem isClassM_feketeSzego_complex_sharp {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi) (μ : ℂ) :
    ∃ f : ℂ → ℂ, IsClassM α f ∧
      ‖taylorCoeffZero f 3 - μ * (taylorCoeffZero f 2) ^ 2‖ =
        (1 / 2 : ℝ) * max 1 ‖(Real.cos α : ℂ) + 2 * μ - 1‖ := by
  obtain ⟨f, hf, heq⟩ := norm_rootTransformDisc_taylorCoeffZero_sub_mul_complex_sharp hα
    (k := 1) le_rfl μ
  have hc := rootTransformDisc_one_coeffs hα hf
  simp only [Nat.cast_one, mul_one, add_sub_cancel_right, div_one] at heq
  rw [show (2 * 1 + 1 : ℕ) = 3 by decide, show (1 + 1 : ℕ) = 2 by decide, hc.1, hc.2] at heq
  exact ⟨f, hf, heq⟩

/-- Sharp Fekete–Szegö inequality on `IsClassM α` (`α ∈ [π/2, π)`), obtained from the `k = 1`
case of the root-transform bound. -/
theorem isClassM_feketeSzego_le {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi)
    {f : ℂ → ℂ} (hf : IsClassM α f) (μ : ℝ) :
    (μ ≤ -(1 / 2) * Real.cos α →
      ‖taylorCoeffZero f 3 - (μ : ℂ) * (taylorCoeffZero f 2) ^ 2‖ ≤
        (1 - Real.cos α) / 2 - μ) ∧
    (-(1 / 2) * Real.cos α ≤ μ ∧ μ ≤ 1 - (1 / 2) * Real.cos α →
      ‖taylorCoeffZero f 3 - (μ : ℂ) * (taylorCoeffZero f 2) ^ 2‖ ≤ 1 / 2) ∧
    (1 - (1 / 2) * Real.cos α ≤ μ →
      ‖taylorCoeffZero f 3 - (μ : ℂ) * (taylorCoeffZero f 2) ^ 2‖ ≤
        (Real.cos α - 1) / 2 + μ) := by
  have hc := rootTransformDisc_one_coeffs hα hf
  have hmain := norm_rootTransformDisc_taylorCoeffZero_sub_mul_le hα hf (k := 1) le_rfl μ
  simp only [Nat.cast_one, one_mul, add_sub_cancel_right, div_one] at hmain
  rw [show (2 * 1 + 1 : ℕ) = 3 by decide, show (1 + 1 : ℕ) = 2 by decide, hc.1, hc.2] at hmain
  refine ⟨fun h1 ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun h2 ↦ ?_⟩
  · have hle := hmain.1 (by linarith)
    linarith
  · exact (hmain.2.1 ⟨by linarith, by linarith⟩).trans (by norm_num)
  · have hle := hmain.2.2 (by linarith)
    linarith

/-- Sharpness of the Fekete–Szegö inequality on `IsClassM α` (`α ∈ [π/2, π)`). -/
theorem isClassM_feketeSzego_sharp {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi) (μ : ℝ) :
    (μ ≤ -(1 / 2) * Real.cos α →
      ∃ f : ℂ → ℂ, IsClassM α f ∧
        ‖taylorCoeffZero f 3 - (μ : ℂ) * (taylorCoeffZero f 2) ^ 2‖ =
          (1 - Real.cos α) / 2 - μ) ∧
    (-(1 / 2) * Real.cos α ≤ μ ∧ μ ≤ 1 - (1 / 2) * Real.cos α →
      ∃ f : ℂ → ℂ, IsClassM α f ∧
        ‖taylorCoeffZero f 3 - (μ : ℂ) * (taylorCoeffZero f 2) ^ 2‖ = 1 / 2) ∧
    (1 - (1 / 2) * Real.cos α ≤ μ →
      ∃ f : ℂ → ℂ, IsClassM α f ∧
        ‖taylorCoeffZero f 3 - (μ : ℂ) * (taylorCoeffZero f 2) ^ 2‖ =
          (Real.cos α - 1) / 2 + μ) := by
  have hsh := norm_rootTransformDisc_taylorCoeffZero_sub_mul_sharp hα (k := 1) le_rfl μ
  simp only [Nat.cast_one, one_mul, add_sub_cancel_right, div_one] at hsh
  rw [show (2 * 1 + 1 : ℕ) = 3 by decide, show (1 + 1 : ℕ) = 2 by decide] at hsh
  refine ⟨fun h1 ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun h2 ↦ ?_⟩
  · obtain ⟨f, hf, heq⟩ := hsh.1 (by linarith)
    have hc := rootTransformDisc_one_coeffs hα hf
    refine ⟨f, hf, ?_⟩
    rw [← hc.1, ← hc.2, heq]
    ring
  · obtain ⟨f, hf, heq⟩ := hsh.2.1 ⟨by linarith, by linarith⟩
    have hc := rootTransformDisc_one_coeffs hα hf
    refine ⟨f, hf, ?_⟩
    rw [← hc.1, ← hc.2, heq]
    norm_num
  · obtain ⟨f, hf, heq⟩ := hsh.2.2 (by linarith)
    have hc := rootTransformDisc_one_coeffs hα hf
    refine ⟨f, hf, ?_⟩
    rw [← hc.1, ← hc.2, heq]
    ring

/-- Equivalence for the symmetric strip condition `|(z * deriv f z / f z).re - 1| < π / 4` on
normalized analytic functions and membership in `IsClassM (Real.pi / 2)`. -/
theorem isClassM_pi_div_two_iff {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 →
      |(z * deriv f z / f z).re - 1| < Real.pi / 4) ↔
      IsClassM (Real.pi / 2) f := by
  rw [isClassM_iff]
  refine ⟨fun h ↦ ⟨hf, fun z hz hz0 hfz ↦ ?_⟩, fun ⟨_, h⟩ z hz hz0 hfz ↦ ?_⟩
  · have habs := abs_lt.mp (h z hz hz0 hfz)
    rw [Real.sin_pi_div_two]
    constructor <;> linarith
  · have hmem := h z hz hz0 hfz
    rw [Real.sin_pi_div_two] at hmem
    exact abs_lt.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Sharp Fekete–Szegö inequality for normalized analytic functions satisfying
`|(z * deriv f z / f z).re - 1| < π / 4` on `Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem abs_re_logDeriv_sub_one_lt_pi_div_four_feketeSzego_le {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f)
    (hstrip : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 →
      |(z * deriv f z / f z).re - 1| < Real.pi / 4) (μ : ℝ) :
    (μ ≤ 0 →
      ‖taylorCoeffZero f 3 - (μ : ℂ) * (taylorCoeffZero f 2) ^ 2‖ ≤ 1 / 2 - μ) ∧
    (0 ≤ μ ∧ μ ≤ 1 →
      ‖taylorCoeffZero f 3 - (μ : ℂ) * (taylorCoeffZero f 2) ^ 2‖ ≤ 1 / 2) ∧
    (1 ≤ μ →
      ‖taylorCoeffZero f 3 - (μ : ℂ) * (taylorCoeffZero f 2) ^ 2‖ ≤ μ - 1 / 2) := by
  have hfM : IsClassM (Real.pi / 2) f := (isClassM_pi_div_two_iff hf).mp hstrip
  have hpi : Real.pi / 2 ∈ Ico (Real.pi / 2) Real.pi := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hmain := isClassM_feketeSzego_le hpi hfM μ
  rw [Real.cos_pi_div_two] at hmain
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := hmain.1 (by linarith)
    linarith
  · have h2 := hmain.2.1 ⟨by linarith, by linarith⟩
    linarith
  · have h3 := hmain.2.2 (by linarith)
    linarith

/-- Sharpness of the Fekete–Szegö inequality for the symmetric strip class
`|(z * deriv f z / f z).re - 1| < π / 4`. -/
theorem abs_re_logDeriv_sub_one_lt_pi_div_four_feketeSzego_sharp (μ : ℝ) :
    (μ ≤ 0 →
      ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 →
          |(z * deriv f z / f z).re - 1| < Real.pi / 4) ∧
        ‖taylorCoeffZero f 3 - (μ : ℂ) * (taylorCoeffZero f 2) ^ 2‖ = 1 / 2 - μ) ∧
    (0 ≤ μ ∧ μ ≤ 1 →
      ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 →
          |(z * deriv f z / f z).re - 1| < Real.pi / 4) ∧
        ‖taylorCoeffZero f 3 - (μ : ℂ) * (taylorCoeffZero f 2) ^ 2‖ = 1 / 2) ∧
    (1 ≤ μ →
      ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 →
          |(z * deriv f z / f z).re - 1| < Real.pi / 4) ∧
        ‖taylorCoeffZero f 3 - (μ : ℂ) * (taylorCoeffZero f 2) ^ 2‖ = μ - 1 / 2) := by
  have hpi : Real.pi / 2 ∈ Ico (Real.pi / 2) Real.pi := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hsh := isClassM_feketeSzego_sharp hpi μ
  rw [Real.cos_pi_div_two] at hsh
  simp only [mul_zero, sub_zero, zero_sub] at hsh
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨f, hf, heq⟩ := hsh.1 h
    exact ⟨f, hf.isNormalizedAnalytic, (isClassM_pi_div_two_iff hf.isNormalizedAnalytic).mpr hf,
      by linarith⟩
  · obtain ⟨f, hf, heq⟩ := hsh.2.1 h
    exact ⟨f, hf.isNormalizedAnalytic, (isClassM_pi_div_two_iff hf.isNormalizedAnalytic).mpr hf,
      by linarith⟩
  · obtain ⟨f, hf, heq⟩ := hsh.2.2 h
    exact ⟨f, hf.isNormalizedAnalytic, (isClassM_pi_div_two_iff hf.isNormalizedAnalytic).mpr hf,
      by linarith⟩

/-- General complex-parameter Fekete–Szegö inequality for normalized analytic functions satisfying
`|(z * deriv f z / f z).re - 1| < π / 4` on `Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem abs_re_logDeriv_sub_one_lt_pi_div_four_feketeSzego_le_complex {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f)
    (hstrip : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 →
      |(z * deriv f z / f z).re - 1| < Real.pi / 4) (μ : ℂ) :
    ‖taylorCoeffZero f 3 - μ * (taylorCoeffZero f 2) ^ 2‖ ≤
      (1 / 2 : ℝ) * max 1 ‖2 * μ - 1‖ := by
  have hfM : IsClassM (Real.pi / 2) f := (isClassM_pi_div_two_iff hf).mp hstrip
  have hpi : Real.pi / 2 ∈ Ico (Real.pi / 2) Real.pi := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hmain := isClassM_feketeSzego_le_complex hpi hfM μ
  rwa [Real.cos_pi_div_two, ofReal_zero, zero_add] at hmain

/-- Sharpness of the complex-parameter Fekete–Szegö inequality for the symmetric strip class
`|(z * deriv f z / f z).re - 1| < π / 4`. -/
theorem abs_re_logDeriv_sub_one_lt_pi_div_four_feketeSzego_complex_sharp (μ : ℂ) :
    ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 →
        |(z * deriv f z / f z).re - 1| < Real.pi / 4) ∧
      ‖taylorCoeffZero f 3 - μ * (taylorCoeffZero f 2) ^ 2‖ =
        (1 / 2 : ℝ) * max 1 ‖2 * μ - 1‖ := by
  have hpi : Real.pi / 2 ∈ Ico (Real.pi / 2) Real.pi := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  obtain ⟨f, hf, heq⟩ := norm_rootTransformDisc_taylorCoeffZero_sub_mul_complex_sharp hpi
    (k := 1) le_rfl μ
  have hc := rootTransformDisc_one_coeffs hpi hf
  simp only [Nat.cast_one, mul_one, add_sub_cancel_right, div_one, Real.cos_pi_div_two,
    ofReal_zero, zero_add] at heq
  rw [show (2 * 1 + 1 : ℕ) = 3 by decide, show (1 + 1 : ℕ) = 2 by decide, hc.1, hc.2] at heq
  exact ⟨f, hf.isNormalizedAnalytic, (isClassM_pi_div_two_iff hf.isNormalizedAnalytic).mpr hf, heq⟩

private lemma starlikeHalf_coeff_bridge {f : ℂ → ℂ} (hf : IsStarlikeOfOrder (1 / 2) f) :
    let p : ℂ → ℂ := fun z ↦ (logDerivNormalized f z - ((1 / 2 : ℝ) : ℂ)) /
      ((1 - (1 / 2 : ℝ) : ℝ) : ℂ)
    IsNormalizedCaratheodory p ∧
      taylorCoeffZero f 2 = (1 / 2 : ℂ) * deriv p 0 ∧
      taylorCoeffZero f 3 =
        (1 / 4 : ℂ) * (iteratedDeriv 2 p 0 / 2 + (1 / 2 : ℂ) * (deriv p 0) ^ 2) := by
  intro p
  have hp : IsNormalizedCaratheodory p := hf.isNormalizedCaratheodory
  have hfA : IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hf.1
  have hL12 := taylorCoeffZero_logDerivNormalized_one_two hfA hf.2.1
  have hL_diff : DifferentiableOn ℂ (logDerivNormalized f) (Metric.ball 0 1) :=
    differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
      hfA.differentiableOn hf.2.1
  have hL_an : AnalyticAt ℂ (logDerivNormalized f) 0 := analyticAt_zero_of_ball hL_diff
  have hp_eq : p = fun z ↦ 2 * logDerivNormalized f z - 1 := by
    ext z
    dsimp only [p]
    norm_num
    ring
  have hp1 : deriv p 0 = 2 * taylorCoeffZero f 2 := by
    rw [hp_eq, ← taylorCoeffZero_one,
      taylorCoeffZero_sub (analyticAt_const.fun_mul hL_an) analyticAt_const 1,
      taylorCoeffZero_const, ite_eq_right one_ne_zero, sub_zero,
      taylorCoeffZero_const_mul, hL12.1]
  have hp2 : iteratedDeriv 2 p 0 / 2 = 2 * (2 * taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2) := by
    rw [hp_eq, ← taylorCoeffZero_two,
      taylorCoeffZero_sub (analyticAt_const.fun_mul hL_an) analyticAt_const 2,
      taylorCoeffZero_const, ite_eq_right (by decide), sub_zero,
      taylorCoeffZero_const_mul, hL12.2]
  have ha2 : taylorCoeffZero f 2 = (1 / 2 : ℂ) * deriv p 0 := by linear_combination -hp1 / 2
  refine ⟨hp, ha2, ?_⟩
  rw [ha2] at hp2
  linear_combination -hp2 / 4

/-- The odd function `z ↦ z * (1 - z ^ 2) ^ (-(1 / 2 : ℂ))` is starlike of order `1 / 2`, with
`a₂ = 0` and `a₃ = 1 / 2`. -/
theorem isStarlikeOfOrder_half_extremalTwo :
    let g : ℂ → ℂ := fun z ↦ z * (1 - z ^ 2) ^ (-(1 / 2 : ℂ))
    IsStarlikeOfOrder (1 / 2) g ∧ taylorCoeffZero g 2 = 0 ∧ taylorCoeffZero g 3 = 1 / 2 := by
  intro g
  have h1z2 : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ^ 2 ∈ slitPlane := fun z hz ↦ by
    rw [mem_slitPlane_iff]
    left
    have hlt : ‖z ^ 2‖ < 1 := mem_ball_zero_iff.mp (mapsTo_sq_ball hz)
    have hre : (z ^ 2).re ≤ ‖z ^ 2‖ := Complex.re_le_norm _
    rw [sub_re, one_re]
    linarith
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ^ 2 ≠ 0 := fun z hz h0 ↦ by
    have hs := h1z2 z hz
    rw [h0] at hs
    simp [mem_slitPlane_iff] at hs
  have hpow_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - z ^ 2) ^ (-(1 / 2 : ℂ)) ≠ 0 := fun z hz ↦
    Complex.cpow_ne_zero_iff.mpr (Or.inl (hne z hz))
  have hpow_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w : ℂ ↦ (1 - w ^ 2) ^ (-(1 / 2 : ℂ)))
        ((1 - z ^ 2) ^ (-(1 / 2 : ℂ)) * z / (1 - z ^ 2)) z := fun z hz ↦ by
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-(2 * z)) z := by
      simpa using ((hasDerivAt_pow 2 z).const_sub (1 : ℂ))
    have hcp := hsub.cpow_const (c := -(1 / 2 : ℂ)) (h1z2 z hz)
    refine hcp.congr_deriv ?_
    rw [show -(1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) + (-1 : ℂ) by ring,
      Complex.cpow_add _ _ (hne z hz), Complex.cpow_neg_one]
    field_simp [hne z hz]
  have hg_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt g ((1 - z ^ 2) ^ (-(1 / 2 : ℂ)) +
        z * ((1 - z ^ 2) ^ (-(1 / 2 : ℂ)) * z / (1 - z ^ 2))) z := fun z hz ↦
    ((hasDerivAt_id' z).fun_mul (hpow_deriv z hz)).congr_deriv (by ring)
  have hg_norm : IsNormalizedAnalytic g :=
    isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt,
        by simp [g], by simpa using (hg_deriv 0 (mem_ball_self one_pos)).deriv⟩
  have hds_eq : Set.EqOn (dslope g 0) (fun z : ℂ ↦ (1 - z ^ 2) ^ (-(1 / 2 : ℂ)))
      (Metric.ball 0 1) := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same, hg_norm.deriv_zero]; simp
    · rw [hg_norm.dslope_eq_div hz0]; dsimp only [g]; rw [mul_div_cancel_left₀ _ hz0]
  have hds_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope g 0 z ≠ 0 := fun z hz ↦ by
    rw [hds_eq hz]; exact hpow_ne z hz
  have hlog_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized g z = (1 - z ^ 2)⁻¹ :=
    fun z hz ↦ by
      have hds_d : deriv (dslope g 0) z = (1 - z ^ 2) ^ (-(1 / 2 : ℂ)) * z / (1 - z ^ 2) := by
        rw [(hds_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq,
          (hpow_deriv z hz).deriv]
      rw [logDerivNormalized_def, hds_d, hds_eq hz]
      have hpow0 := hpow_ne z hz
      have hne0 := hne z hz
      field_simp [hpow0, hne0]
      ring
  have hg_star : IsStarlikeOfOrder (1 / 2) g :=
    isStarlikeOfOrder_iff.mpr ⟨isNormalizedHolomorphicOn_ball_iff.mpr hg_norm, hds_ne,
      fun z hz ↦ by
        rw [hlog_eq z hz]
        exact Complex.one_half_lt_re_inv_one_sub (mapsTo_sq_ball hz)⟩
  obtain ⟨_, ha2, ha3⟩ := starlikeHalf_coeff_bridge hg_star
  have hp_eq : Set.EqOn (fun z ↦ (logDerivNormalized g z - ((1 / 2 : ℝ) : ℂ)) /
      ((1 - (1 / 2 : ℝ) : ℝ) : ℂ)) (caratheodoryExtremalTwo 0 1) (Metric.ball 0 1) :=
    fun z hz ↦ by
      dsimp only
      rw [hlog_eq z hz, caratheodoryExtremalTwo_apply]
      have hne0 := hne z hz
      simp only [map_zero, zero_mul, add_zero, sub_zero, one_mul]
      push_cast
      field_simp [hne0]
      ring
  have hev := hp_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hp1 : deriv (fun z ↦ (logDerivNormalized g z - ((1 / 2 : ℝ) : ℂ)) /
      ((1 - (1 / 2 : ℝ) : ℝ) : ℂ)) 0 = 0 := by
    rw [hev.deriv_eq, deriv_caratheodoryExtremalTwo_zero]; simp
  have hp2 : iteratedDeriv 2 (fun z ↦ (logDerivNormalized g z - ((1 / 2 : ℝ) : ℂ)) /
      ((1 - (1 / 2 : ℝ) : ℝ) : ℂ)) 0 / 2 = 2 := by
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two]
    norm_num
  rw [hp1] at ha2
  rw [hp1, hp2] at ha3
  exact ⟨hg_star, by rw [ha2]; norm_num, by rw [ha3]; norm_num⟩

/-- Sharp Fekete–Szegö inequality for all functions `f` starlike of order `1 / 2`
(`Complex.IsStarlikeOfOrder (1 / 2) f`). -/
theorem isStarlikeOfOrder_half_feketeSzego_le {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder (1 / 2) f) (μ : ℝ) :
    (μ ≤ 1 / 2 →
      ‖taylorCoeffZero f 3 - (μ : ℂ) * (taylorCoeffZero f 2) ^ 2‖ ≤ 1 - μ) ∧
    (1 / 2 ≤ μ ∧ μ ≤ 3 / 2 →
      ‖taylorCoeffZero f 3 - (μ : ℂ) * (taylorCoeffZero f 2) ^ 2‖ ≤ 1 / 2) ∧
    (3 / 2 ≤ μ →
      ‖taylorCoeffZero f 3 - (μ : ℂ) * (taylorCoeffZero f 2) ^ 2‖ ≤ μ - 1) := by
  let p : ℂ → ℂ := fun z ↦
    (logDerivNormalized f z - ((1 / 2 : ℝ) : ℂ)) / ((1 - (1 / 2 : ℝ) : ℝ) : ℂ)
  obtain ⟨hp, ha2, ha3⟩ := starlikeHalf_coeff_bridge hf
  change IsNormalizedCaratheodory p at hp
  change taylorCoeffZero f 2 = (1 / 2 : ℂ) * deriv p 0 at ha2
  change taylorCoeffZero f 3 =
    (1 / 4 : ℂ) * (iteratedDeriv 2 p 0 / 2 + (1 / 2 : ℂ) * (deriv p 0) ^ 2) at ha3
  have hid : taylorCoeffZero f 3 - (μ : ℂ) * (taylorCoeffZero f 2) ^ 2 =
      (1 / 4 : ℂ) * (iteratedDeriv 2 p 0 / 2 - ((μ - 1 / 2 : ℝ) : ℂ) * (deriv p 0) ^ 2) := by
    rw [ha2, ha3]
    push_cast
    ring
  have hfs := caratheodory_feketeSzego_le hp (μ - 1 / 2)
  have hnorm : ‖taylorCoeffZero f 3 - (μ : ℂ) * (taylorCoeffZero f 2) ^ 2‖ =
      (1 / 4 : ℝ) * ‖iteratedDeriv 2 p 0 / 2 - ((μ - 1 / 2 : ℝ) : ℂ) * (deriv p 0) ^ 2‖ := by
    rw [hid, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  rw [hnorm]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hle := hfs.1 (by linarith)
    linarith
  · have hle := hfs.2.1 ⟨by linarith, by linarith⟩
    linarith
  · have hle := hfs.2.2 (by linarith)
    linarith

/-- Sharpness of the Fekete–Szegö inequality on `Complex.IsStarlikeOfOrder (1 / 2)`, realized
by `Complex.ruscheweyhKernel 1` and `z ↦ z * (1 - z ^ 2) ^ (-(1 / 2 : ℂ))`. -/
theorem isStarlikeOfOrder_half_feketeSzego_sharp (μ : ℝ) :
    (μ ≤ 1 / 2 →
      ∃ f : ℂ → ℂ, IsStarlikeOfOrder (1 / 2) f ∧
        ‖taylorCoeffZero f 3 - (μ : ℂ) * (taylorCoeffZero f 2) ^ 2‖ = 1 - μ) ∧
    (1 / 2 ≤ μ ∧ μ ≤ 3 / 2 →
      ∃ f : ℂ → ℂ, IsStarlikeOfOrder (1 / 2) f ∧
        ‖taylorCoeffZero f 3 - (μ : ℂ) * (taylorCoeffZero f 2) ^ 2‖ = 1 / 2) ∧
    (3 / 2 ≤ μ →
      ∃ f : ℂ → ℂ, IsStarlikeOfOrder (1 / 2) f ∧
        ‖taylorCoeffZero f 3 - (μ : ℂ) * (taylorCoeffZero f 2) ^ 2‖ = μ - 1) := by
  have hk1 : IsStarlikeOfOrder (1 / 2) (ruscheweyhKernel 1) := by
    have h := isStarlikeOfOrder_ruscheweyhKernel (α := (1 / 2 : ℝ)) (by norm_num)
    rwa [show (2 * (1 - (1 / 2 : ℝ)) : ℝ) = 1 by norm_num] at h
  have hk1_a2 : taylorCoeffZero (ruscheweyhKernel 1) 2 = 1 := by
    simp [taylorCoeffZero_ruscheweyhKernel_succ 1 1]
  have hk1_a3 : taylorCoeffZero (ruscheweyhKernel 1) 3 = 1 := by
    simp [taylorCoeffZero_ruscheweyhKernel_succ 1 2]
  have hk1_eval : ‖taylorCoeffZero (ruscheweyhKernel 1) 3 -
      (μ : ℂ) * (taylorCoeffZero (ruscheweyhKernel 1) 2) ^ 2‖ = |1 - μ| := by
    rw [hk1_a2, hk1_a3, one_pow, mul_one,
      show (1 : ℂ) - (μ : ℂ) = ((1 - μ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨h2star, h2a2, h2a3⟩ := isStarlikeOfOrder_half_extremalTwo
  refine ⟨fun h ↦ ⟨ruscheweyhKernel 1, hk1, ?_⟩,
    fun _ ↦ ⟨fun z ↦ z * (1 - z ^ 2) ^ (-(1 / 2 : ℂ)), h2star, ?_⟩,
    fun h ↦ ⟨ruscheweyhKernel 1, hk1, ?_⟩⟩
  · rw [hk1_eval, abs_of_nonneg (by linarith)]
  · rw [h2a2, h2a3]
    norm_num
  · rw [hk1_eval, abs_of_nonpos (by linarith)]
    ring

/-- General complex-parameter Fekete–Szegö inequality for functions `f` starlike of order `1 / 2`
(`Complex.IsStarlikeOfOrder (1 / 2) f`, `μ : ℂ`). -/
theorem isStarlikeOfOrder_half_feketeSzego_le_complex {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder (1 / 2) f) (μ : ℂ) :
    ‖taylorCoeffZero f 3 - μ * (taylorCoeffZero f 2) ^ 2‖ ≤ max (1 / 2) ‖μ - 1‖ := by
  let p : ℂ → ℂ := fun z ↦
    (logDerivNormalized f z - ((1 / 2 : ℝ) : ℂ)) / ((1 - (1 / 2 : ℝ) : ℝ) : ℂ)
  obtain ⟨hp, ha2, ha3⟩ := starlikeHalf_coeff_bridge hf
  change IsNormalizedCaratheodory p at hp
  change taylorCoeffZero f 2 = (1 / 2 : ℂ) * deriv p 0 at ha2
  change taylorCoeffZero f 3 =
    (1 / 4 : ℂ) * (iteratedDeriv 2 p 0 / 2 + (1 / 2 : ℂ) * (deriv p 0) ^ 2) at ha3
  have hid : taylorCoeffZero f 3 - μ * (taylorCoeffZero f 2) ^ 2 =
      (1 / 4 : ℂ) * (iteratedDeriv 2 p 0 / 2 - (μ - 1 / 2) * (deriv p 0) ^ 2) := by
    rw [ha2, ha3]; ring
  have hfs := hp.norm_feketeSzego_le (μ - 1 / 2)
  have h2 : ‖2 * (μ - 1 / 2) - 1‖ = 2 * ‖μ - 1‖ := by
    rw [show 2 * (μ - (1 / 2 : ℂ)) - 1 = (2 : ℂ) * (μ - 1) by ring, norm_mul, Complex.norm_ofNat]
  rw [h2] at hfs
  rw [hid, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  calc (1 / 4 : ℝ) * ‖iteratedDeriv 2 p 0 / 2 - (μ - 1 / 2) * (deriv p 0) ^ 2‖
      ≤ (1 / 4 : ℝ) * (2 * max 1 (2 * ‖μ - 1‖)) := by gcongr
    _ = (1 / 2 : ℝ) * max 1 (2 * ‖μ - 1‖) := by ring
    _ = max (1 / 2) ‖μ - 1‖ := by
        rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        congr 1 <;> ring

/-- Sharpness of the complex-parameter Fekete–Szegö inequality on
`Complex.IsStarlikeOfOrder (1 / 2)`. -/
theorem isStarlikeOfOrder_half_feketeSzego_complex_sharp (μ : ℂ) :
    ∃ f : ℂ → ℂ, IsStarlikeOfOrder (1 / 2) f ∧
      ‖taylorCoeffZero f 3 - μ * (taylorCoeffZero f 2) ^ 2‖ = max (1 / 2) ‖μ - 1‖ := by
  by_cases hle : 1 / 2 ≤ ‖μ - 1‖
  · have hk1 : IsStarlikeOfOrder (1 / 2) (ruscheweyhKernel 1) := by
      have h := isStarlikeOfOrder_ruscheweyhKernel (α := (1 / 2 : ℝ)) (by norm_num)
      rwa [show (2 * (1 - (1 / 2 : ℝ)) : ℝ) = 1 by norm_num] at h
    refine ⟨ruscheweyhKernel 1, hk1, ?_⟩
    have ha2 : taylorCoeffZero (ruscheweyhKernel 1) 2 = 1 := by
      simp [taylorCoeffZero_ruscheweyhKernel_succ 1 1]
    have ha3 : taylorCoeffZero (ruscheweyhKernel 1) 3 = 1 := by
      simp [taylorCoeffZero_ruscheweyhKernel_succ 1 2]
    rw [ha2, ha3, one_pow, mul_one, norm_sub_rev, max_eq_right hle]
  · obtain ⟨h2star, h2a2, h2a3⟩ := isStarlikeOfOrder_half_extremalTwo
    refine ⟨fun z ↦ z * (1 - z ^ 2) ^ (-(1 / 2 : ℂ)), h2star, ?_⟩
    rw [h2a2, h2a3, max_eq_left (le_of_not_ge hle)]
    norm_num

/-- Sharp bounds `|a₂| ≤ 1` and `|a₃| ≤ (1 - cos α) / 2` for `f ∈ IsClassM α` (`α ∈ [π/2, π)`).
-/
theorem isClassM_norm_taylorCoeffZero_two_three_le
    {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi) {f : ℂ → ℂ} (hf : IsClassM α f) :
    ‖taylorCoeffZero f 2‖ ≤ 1 ∧ ‖taylorCoeffZero f 3‖ ≤ (1 - Real.cos α) / 2 := by
  obtain ⟨p, hp, ha2, _⟩ := hf.exists_isNormalizedCaratheodory_coeff_two_three hα
  have hp1_le : ‖deriv p 0‖ ≤ 2 := by
    simpa [iteratedDeriv_one] using hp.norm_iteratedDeriv_zero_div_factorial_le (n := 1) le_rfl
  have ha2_le : ‖taylorCoeffZero f 2‖ ≤ 1 := by
    rw [ha2, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
    linarith
  have h0_le : (0 : ℝ) ≤ -(1 / 2) * Real.cos α := by
    nlinarith [cos_nonpos_of_mem_Ico hα]
  have ha3_le : ‖taylorCoeffZero f 3‖ ≤ (1 - Real.cos α) / 2 := by
    have hfs := (isClassM_feketeSzego_le hα hf 0).1 h0_le
    simpa using hfs
  exact ⟨ha2_le, ha3_le⟩

/-- Simultaneous sharpness of `|a₂| ≤ 1` and `|a₃| ≤ (1 - cos α) / 2` on `IsClassM α`,
attained by `extremalOne α`. -/
theorem isClassM_norm_taylorCoeffZero_two_three_sharp
    {α : ℝ} (hα : α ∈ Ico (Real.pi / 2) Real.pi) :
    ∃ f : ℂ → ℂ, IsClassM α f ∧
      ‖taylorCoeffZero f 2‖ = 1 ∧ ‖taylorCoeffZero f 3‖ = (1 - Real.cos α) / 2 := by
  have hsin := (sin_pos_of_mem_Ico hα).ne'
  refine ⟨extremalOne α, isClassM_extremalOne hα, ?_, ?_⟩
  · rw [taylorCoeffZero_extremalOne_two hsin, norm_one]
  · rw [taylorCoeffZero_extremalOne_three hsin, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [cos_nonpos_of_mem_Ico hα])]

end Corollaries

/-! ### Source discrepancy disproofs for Section 2 -/

section Errata

/-- Disproof of extending the constant middle-branch Fekete–Szegö bounds `2` (for normalized
Carathéodory functions) and `1 / 2` (for `IsClassM (Real.pi / 2)`) to non-real `μ : ℂ` whose real
part lies in `[0, 1]`: at `μ = 1 / 2 + I`, `cayleyCaratheodoryKernel` satisfies
`‖p₂ - μ p₁²‖ = 4 > 2` and `extremalOne (Real.pi / 2)` satisfies `‖a₃ - μ a₂²‖ = 1 > 1 / 2`. -/
theorem erratum_complex_mu_exceeds_middle_branch :
    let μ : ℂ := (1 / 2 : ℂ) + I
    μ.re ∈ Icc (0 : ℝ) 1 ∧ μ.im ≠ 0 ∧
      (∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
        (2 : ℝ) < ‖iteratedDeriv 2 p 0 / 2 - μ * (deriv p 0) ^ 2‖) ∧
      (∃ f : ℂ → ℂ, IsClassM (Real.pi / 2) f ∧
        (1 / 2 : ℝ) < ‖taylorCoeffZero f 3 - μ * (taylorCoeffZero f 2) ^ 2‖) := by
  intro μ
  have hre : μ.re ∈ Icc (0 : ℝ) 1 := by
    simp only [μ, add_re, div_ofNat_re, one_re, I_re, add_zero]
    exact ⟨by norm_num, by norm_num⟩
  have him : μ.im ≠ 0 := by
    simp [μ]
  have hp1 : deriv cayleyCaratheodoryKernel 0 = 2 := by
    simpa [iteratedDeriv_one] using iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 1) le_rfl
  have hp2 : iteratedDeriv 2 cayleyCaratheodoryKernel 0 / 2 = 2 := by
    simpa [Nat.factorial] using iteratedDeriv_cayleyCaratheodoryKernel_zero (n := 2) (by decide)
  have hp_gt : (2 : ℝ) <
      ‖iteratedDeriv 2 cayleyCaratheodoryKernel 0 / 2 -
        μ * (deriv cayleyCaratheodoryKernel 0) ^ 2‖ := by
    rw [hp1, hp2, show (2 : ℂ) - μ * 2 ^ 2 = (-4 : ℂ) * I by dsimp [μ]; ring,
      norm_mul, norm_I, mul_one, norm_neg, Complex.norm_ofNat]
    norm_num
  have hpi : Real.pi / 2 ∈ Ico (Real.pi / 2) Real.pi := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hsin : Real.sin (Real.pi / 2) ≠ 0 := by rw [Real.sin_pi_div_two]; exact one_ne_zero
  have hf_gt : (1 / 2 : ℝ) <
      ‖taylorCoeffZero (extremalOne (Real.pi / 2)) 3 -
        μ * (taylorCoeffZero (extremalOne (Real.pi / 2)) 2) ^ 2‖ := by
    rw [taylorCoeffZero_extremalOne_two hsin, taylorCoeffZero_extremalOne_three hsin,
      Real.cos_pi_div_two,
      show (((1 - 0) / 2 : ℝ) : ℂ) - μ * 1 ^ 2 = -I by dsimp [μ]; push_cast; ring,
      norm_neg, norm_I]
    norm_num
  exact ⟨hre, him, ⟨cayleyCaratheodoryKernel, isNormalizedCaratheodory_cayleyCaratheodoryKernel,
    hp_gt⟩, ⟨extremalOne (Real.pi / 2), isClassM_extremalOne hpi, hf_gt⟩⟩

/-- Disproof of the printed integrand `(mathcalB α ξ - 1) / ξ` in the first extremal formula:
whenever `Real.sin α ≠ 0`, `mathcalB α 0 = 0`, so `(mathcalB α (ξ : ℂ) - 1) / (ξ : ℂ)` has a
non-integrable `1 / ξ` singularity at `0` and is not `IntervalIntegrable` on `[0, 1 / 2]`. -/
theorem erratum_mathcalB_sub_one_div_not_integrable {α : ℝ} (hsin : Real.sin α ≠ 0) :
    ¬ IntervalIntegrable (fun ξ : ℝ ↦ (mathcalB α (ξ : ℂ) - 1) / (ξ : ℂ))
      MeasureTheory.volume 0 (1 / 2) := by
  have hcont : ContinuousAt (fun ξ : ℝ ↦ mathcalB α (ξ : ℂ) - 1) 0 := by
    have hB0 : ContinuousAt (mathcalB α) ((0 : ℝ) : ℂ) := by
      rw [ofReal_zero]
      exact (hasDerivAt_mathcalB hsin (mem_ball_self one_pos)).continuousAt
    exact (hB0.comp (continuous_ofReal.continuousAt (x := (0 : ℝ)))).sub continuousAt_const
  have htend : Tendsto (fun ξ : ℝ ↦ ‖mathcalB α (ξ : ℂ) - 1‖) (𝓝 (0 : ℝ)) (𝓝 1) := by
    have hlim := hcont.norm.tendsto
    simpa [mathcalB_zero α] using hlim
  have hev : ∀ᶠ ξ : ℝ in 𝓝[≠] (0 : ℝ),
      ‖(ξ - (0 : ℝ))⁻¹‖ ≤ 2 * ‖(mathcalB α (ξ : ℂ) - 1) / (ξ : ℂ)‖ := by
    have hhalf : ∀ᶠ ξ : ℝ in 𝓝 (0 : ℝ), (1 / 2 : ℝ) ≤ ‖mathcalB α (ξ : ℂ) - 1‖ :=
      htend.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hhalf, self_mem_nhdsWithin]
      with ξ hξ _
    rw [sub_zero, norm_inv, norm_div, Complex.norm_real]
    have hξ_pos : 0 ≤ ‖ξ‖⁻¹ := inv_nonneg.mpr (norm_nonneg ξ)
    calc ‖ξ‖⁻¹
        = (2 * (1 / 2 : ℝ)) * ‖ξ‖⁻¹ := by ring
      _ ≤ (2 * ‖mathcalB α (ξ : ℂ) - 1‖) * ‖ξ‖⁻¹ := by gcongr
      _ = 2 * (‖mathcalB α (ξ : ℂ) - 1‖ / ‖ξ‖) := by rw [div_eq_mul_inv]; ring
  exact not_intervalIntegrable_of_sub_inv_isBigO_punctured
    (Asymptotics.isBigO_iff.mpr ⟨2, hev⟩) (by norm_num) (Set.left_mem_uIcc)

/-- Disproof of the printed integrand `(mathcalB α (ξ ^ 2) - 1) / ξ` in the second extremal
formula: whenever `Real.sin α ≠ 0`, the function is not `IntervalIntegrable` on `[0, 1 / 2]`. -/
theorem erratum_mathcalB_sq_sub_one_div_not_integrable {α : ℝ} (hsin : Real.sin α ≠ 0) :
    ¬ IntervalIntegrable (fun ξ : ℝ ↦ (mathcalB α ((ξ : ℂ) ^ 2) - 1) / (ξ : ℂ))
      MeasureTheory.volume 0 (1 / 2) := by
  have hcont : ContinuousAt (fun ξ : ℝ ↦ mathcalB α ((ξ : ℂ) ^ 2) - 1) 0 := by
    have hB0 : ContinuousAt (mathcalB α) (((0 : ℝ) : ℂ) ^ 2) := by
      rw [ofReal_zero, zero_pow (by decide)]
      exact (hasDerivAt_mathcalB hsin (mem_ball_self one_pos)).continuousAt
    have hsq : ContinuousAt (fun ξ : ℝ ↦ (ξ : ℂ) ^ 2) 0 :=
      (continuous_ofReal.pow 2).continuousAt
    have hcomp : ContinuousAt (fun ξ : ℝ ↦ mathcalB α ((ξ : ℂ) ^ 2)) 0 :=
      hB0.comp (f := fun ξ : ℝ ↦ (ξ : ℂ) ^ 2) hsq
    exact hcomp.sub continuousAt_const
  have htend : Tendsto (fun ξ : ℝ ↦ ‖mathcalB α ((ξ : ℂ) ^ 2) - 1‖) (𝓝 (0 : ℝ)) (𝓝 1) := by
    have hlim := hcont.norm.tendsto
    simpa [mathcalB_zero α] using hlim
  have hev : ∀ᶠ ξ : ℝ in 𝓝[≠] (0 : ℝ),
      ‖(ξ - (0 : ℝ))⁻¹‖ ≤ 2 * ‖(mathcalB α ((ξ : ℂ) ^ 2) - 1) / (ξ : ℂ)‖ := by
    have hhalf : ∀ᶠ ξ : ℝ in 𝓝 (0 : ℝ), (1 / 2 : ℝ) ≤ ‖mathcalB α ((ξ : ℂ) ^ 2) - 1‖ :=
      htend.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hhalf, self_mem_nhdsWithin]
      with ξ hξ _
    rw [sub_zero, norm_inv, norm_div, Complex.norm_real]
    have hξ_pos : 0 ≤ ‖ξ‖⁻¹ := inv_nonneg.mpr (norm_nonneg ξ)
    calc ‖ξ‖⁻¹
        = (2 * (1 / 2 : ℝ)) * ‖ξ‖⁻¹ := by ring
      _ ≤ (2 * ‖mathcalB α ((ξ : ℂ) ^ 2) - 1‖) * ‖ξ‖⁻¹ := by gcongr
      _ = 2 * (‖mathcalB α ((ξ : ℂ) ^ 2) - 1‖ / ‖ξ‖) := by rw [div_eq_mul_inv]; ring
  exact not_intervalIntegrable_of_sub_inv_isBigO_punctured
    (Asymptotics.isBigO_iff.mpr ⟨2, hev⟩) (by norm_num) (Set.left_mem_uIcc)

/-- Disproof of the leading factor `z ^ 2` in the second extremal formula: for any `Q : ℂ → ℂ`
differentiable at `0`, `z ↦ z ^ 2 * Complex.exp (Q z)` has vanishing derivative at `0`, so it
cannot belong to `Complex.IsNormalizedAnalytic`. -/
theorem erratum_z_sq_mul_cexp_deriv_zero {Q : ℂ → ℂ} (hQ : DifferentiableAt ℂ Q 0) :
    deriv (fun z : ℂ ↦ z ^ 2 * Complex.exp (Q z)) 0 = 0 := by
  have hd := (hasDerivAt_pow 2 (0 : ℂ)).fun_mul hQ.hasDerivAt.cexp
  simpa using hd.deriv

/-- Consequence of `erratum_z_sq_mul_cexp_deriv_zero`: for any `Q : ℂ → ℂ` differentiable at
`0`, `z ↦ z ^ 2 * Complex.exp (Q z)` is not in `Complex.IsNormalizedAnalytic`. -/
theorem erratum_z_sq_mul_cexp_not_isNormalizedAnalytic {Q : ℂ → ℂ}
    (hQ : DifferentiableAt ℂ Q 0) :
    ¬ IsNormalizedAnalytic (fun z : ℂ ↦ z ^ 2 * Complex.exp (Q z)) := fun hf ↦
  one_ne_zero (hf.deriv_zero.symm.trans (erratum_z_sq_mul_cexp_deriv_zero hQ))

end Errata

end Papers.arxiv_1905_08600
