module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: James Shaw and Georges Kesserwani,
"Stochastic Galerkin finite volume shallow flow model: well-balanced treatment over uncertain
topography", arXiv:1907.06421v1 (staged preprint dated 2019-07-15),
https://arxiv.org/abs/1907.06421. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_1907_06421.PolynomialChaos

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Uncertain Topographic Hump, Taylor Variance Expansion, and Gaussian Chaos Coefficients

Uncertain bed representations, asymptotic Taylor moment expansions, exact Polynomial Chaos bed
coefficients, Gaussian central moment identities, and composite lake-at-rest test bed configurations
from Shaw and Kesserwani (`arXiv:1907.06421`):

1. **Hyperbolic secant and smooth uncertain hump profile**: real hyperbolic secant `sech`, smooth
   hump bed `humpBed`, affine Gaussian amplitude `gaussianAmplitude`, exact mean topography
   (`humpBed_mean_eq`), and variance decomposition (`humpBed_variance_eq_sub`).
2. **Taylor series moment and variance expansions**: general `C³` asymptotic expansions as
   `σr → 0` for the ensemble mean (`ensembleAvg_taylor_isBigO`) and variance
   (`pcMoment_two_taylor_isBigO`), vanishing second- and higher-order amplitude derivatives of
   `humpBed` (`iteratedDeriv_humpBed_r_of_two_le`), and exact continuous topographic variance
   (`humpBed_variance_eq_deriv_sq`, `humpBed_variance_eq_sech_four`).
3. **Topography chaos coefficients and Gaussian central moments**: standard-deviation profile
   `bedStdDev`, first-order chaos coefficients `humpBedPcCoeff`, exact pointwise and Galerkin
   projection recovery (`pcEval_humpBedPcCoeff`, `galerkinProj_humpBed_eq_humpBedPcCoeff`), odd and
   even central moments of affine Wiener–Hermite expansions (`pcMoment_odd_of_affine`,
   `pcMoment_even_of_affine`, `pcMoment_four_of_affine`, `excessKurtosis_of_affine`), and explicit
   positivity of the fourth central moment on the Test 1/2 parameters
   (`counterexample_humpBed_fourth_moment_pos`).
4. **Composite Test 1 obstacle bed and initial lake-at-rest depth modes**: deterministic rectangular
   obstacle `rectBump`, composite Test 1 bed `test1Bed` and chaos coefficients `test1BedPcCoeff`
   with variance invariance and Lebesgue density (`hasPDF_test1BedPcCoeff`), and initial
   lake-at-rest depth coefficients `detSurfacePcCoeff` and `initLakeDepthPcCoeff`.

## Main declarations

* Smooth hump & Gaussian amplitude: `Papers.arxiv_1907_06421.sech`,
  `Papers.arxiv_1907_06421.differentiable_sech`, `Papers.arxiv_1907_06421.humpBed`,
  `Papers.arxiv_1907_06421.differentiable_humpBed_x`,
  `Papers.arxiv_1907_06421.gaussianAmplitude`,
  `Papers.arxiv_1907_06421.ensembleAvg_gaussianAmplitude`,
  `Papers.arxiv_1907_06421.pcMoment_two_gaussianAmplitude`,
  `Papers.arxiv_1907_06421.humpBed_mean_eq`,
  `Papers.arxiv_1907_06421.humpBed_variance_eq_sub`.
* Taylor moment & variance expansions: `Papers.arxiv_1907_06421.ensembleAvg_taylor_isBigO`,
  `Papers.arxiv_1907_06421.pcMoment_two_taylor_isBigO`,
  `Papers.arxiv_1907_06421.deriv_humpBed_r`,
  `Papers.arxiv_1907_06421.iteratedDeriv_humpBed_r_of_two_le`,
  `Papers.arxiv_1907_06421.humpBed_variance_eq_deriv_sq`,
  `Papers.arxiv_1907_06421.humpBed_variance_eq_sech_four`.
* Chaos coefficients & central moments: `Papers.arxiv_1907_06421.bedStdDev`,
  `Papers.arxiv_1907_06421.bedStdDev_sq`, `Papers.arxiv_1907_06421.humpBedPcCoeff`,
  `Papers.arxiv_1907_06421.pcEval_humpBedPcCoeff`,
  `Papers.arxiv_1907_06421.galerkinProj_humpBed_eq_humpBedPcCoeff`,
  `Papers.arxiv_1907_06421.pcMoment_one_humpBedPcCoeff`,
  `Papers.arxiv_1907_06421.pcMoment_two_humpBedPcCoeff`,
  `Papers.arxiv_1907_06421.pcMoment_odd_of_affine`,
  `Papers.arxiv_1907_06421.pcMoment_even_of_affine`,
  `Papers.arxiv_1907_06421.pcMoment_four_of_affine`,
  `Papers.arxiv_1907_06421.excessKurtosis_of_affine`,
  `Papers.arxiv_1907_06421.counterexample_humpBed_fourth_moment_pos`.
* Test 1 obstacle bed & initial depth modes: `Papers.arxiv_1907_06421.rectBump`,
  `Papers.arxiv_1907_06421.test1Bed`, `Papers.arxiv_1907_06421.test1BedPcCoeff`,
  `Papers.arxiv_1907_06421.pcEval_test1BedPcCoeff`,
  `Papers.arxiv_1907_06421.pcMoment_one_test1BedPcCoeff`,
  `Papers.arxiv_1907_06421.pcMoment_two_test1BedPcCoeff`,
  `Papers.arxiv_1907_06421.hasPDF_test1BedPcCoeff`,
  `Papers.arxiv_1907_06421.detSurfacePcCoeff`,
  `Papers.arxiv_1907_06421.initLakeDepthPcCoeff`,
  `Papers.arxiv_1907_06421.pcEval_initLakeDepthPcCoeff`.

## Source correspondence

* `experiments.tex`, lines 17–35: `\eqref{eqn:bed}`, `\eqref{eqn:bed-mean}`,
  `\eqref{eqn:bed-variance}`.
* `experiments.tex`, lines 36–66: `\eqref{eqn:mean-taylor}`, `\eqref{eqn:z-taylor}`,
  `\eqref{eqn:z-variance-continuous}`.
* `experiments.tex`, lines 67–83: `\eqref{eqn:z-pc-coeffs}` and initial water depth expansion via
  `\eqref{eqn:h-eta-z}`; see `README.md` (`## Formalization Notes`) for the distinction between
  central moments and cumulants in `experiments.tex`, line 68.
* `lakeAtRest.tex`, lines 7–19: composite hump-plus-rectangle bed elevation for Test 1.
-/

@[expose] public section

namespace Papers.arxiv_1907_06421

open Asymptotics Finset Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped Nat Topology

/-! ### 1. Hyperbolic Secant and Smooth Uncertain Hump Profile -/

/-- Real hyperbolic secant $\mathrm{sech}(u) = (\cosh u)^{-1}$. -/
noncomputable def sech (u : ℝ) : ℝ := (Real.cosh u)⁻¹

/-- Definitional characterization of `sech`. -/
theorem sech_def (u : ℝ) : sech u = (Real.cosh u)⁻¹ := rfl

@[simp] theorem sech_zero : sech 0 = 1 := by simp [sech_def]

@[simp] theorem sech_neg (u : ℝ) : sech (-u) = sech u := by simp [sech_def]

/-- Strict positivity of the hyperbolic secant: $0 < \mathrm{sech}(u)$ on $\mathbb{R}$. -/
theorem sech_pos (u : ℝ) : 0 < sech u := inv_pos.mpr (Real.cosh_pos u)

/-- Upper bound $\mathrm{sech}(u) \le 1$ for all $u \in \mathbb{R}$. -/
theorem sech_le_one (u : ℝ) : sech u ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh u)

/-- Global differentiability of `sech` on $\mathbb{R}$. -/
theorem differentiable_sech : Differentiable ℝ sech :=
  Real.differentiable_cosh.inv fun u ↦ (Real.cosh_pos u).ne'

/-- Smooth topographic hump profile $z(x, r) = r\,\mathrm{sech}^2(\pi x / \lambda)$ from
`\eqref{eqn:bed}`. -/
noncomputable def humpBed (lam x r : ℝ) : ℝ := r * sech (Real.pi * x / lam) ^ 2

/-- Definitional characterization of `humpBed`. -/
theorem humpBed_def (lam x r : ℝ) : humpBed lam x r = r * sech (Real.pi * x / lam) ^ 2 := rfl

@[simp] theorem humpBed_zero_x (lam r : ℝ) : humpBed lam 0 r = r := by simp [humpBed_def]

@[simp] theorem humpBed_zero_r (lam x : ℝ) : humpBed lam x 0 = 0 := by simp [humpBed_def]

/-- Nonnegativity of `humpBed lam x r` when the amplitude satisfies $0 \le r$. -/
theorem humpBed_nonneg {lam x r : ℝ} (hr : 0 ≤ r) : 0 ≤ humpBed lam x r :=
  mul_nonneg hr (sq_nonneg _)

/-- Crest bound $z(x, r) \le r$ for nonnegative hump amplitude $0 \le r$. -/
theorem humpBed_le_of_nonneg {lam x r : ℝ} (hr : 0 ≤ r) : humpBed lam x r ≤ r := by
  rw [humpBed_def]
  have h0 : 0 ≤ sech (Real.pi * x / lam) := (sech_pos _).le
  have h1 : sech (Real.pi * x / lam) ≤ 1 := sech_le_one _
  have hsq : sech (Real.pi * x / lam) ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- Spatial differentiability of `x ↦ humpBed lam x r` on $\mathbb{R}$ for every amplitude `r`. -/
theorem differentiable_humpBed_x {lam : ℝ} (r : ℝ) :
    Differentiable ℝ (fun x ↦ humpBed lam x r) := by
  have harg : Differentiable ℝ (fun x : ℝ ↦ Real.pi * x / lam) :=
    (differentiable_id.const_mul Real.pi).div_const lam
  exact ((differentiable_sech.comp harg).pow 2).const_mul r

/-- Affine Gaussian random hump amplitude $r(\xi) = \bar{r} + \sigma_r \xi$. -/
def gaussianAmplitude (rMean σr ξ : ℝ) : ℝ := rMean + σr * ξ

/-- Definitional characterization of `gaussianAmplitude`. -/
theorem gaussianAmplitude_def (rMean σr ξ : ℝ) :
    gaussianAmplitude rMean σr ξ = rMean + σr * ξ := rfl

@[simp] theorem gaussianAmplitude_zero_std (rMean ξ : ℝ) :
    gaussianAmplitude rMean 0 ξ = rMean := by simp [gaussianAmplitude_def]

@[simp] theorem gaussianAmplitude_zero_xi (rMean σr : ℝ) :
    gaussianAmplitude rMean σr 0 = rMean := by simp [gaussianAmplitude_def]

private lemma integrable_pow_std_gaussian (n : ℕ) :
    Integrable (fun ξ : ℝ ↦ ξ ^ n) (gaussianReal 0 1) :=
  TauCeti.integrable_pow_gaussianReal 0 1 n

private lemma integrable_id_std_gaussian : Integrable (fun ξ : ℝ ↦ ξ) (gaussianReal 0 1) := by
  simpa using integrable_pow_std_gaussian 1

private lemma integrable_abs_pow_std_gaussian (n : ℕ) :
    Integrable (fun ξ : ℝ ↦ |ξ| ^ n) (gaussianReal 0 1) := by
  simpa only [Real.norm_eq_abs, abs_pow] using (integrable_pow_std_gaussian n).norm

private lemma ensembleAvg_id_eq_zero : ensembleAvg (fun ξ ↦ ξ) = 0 := by
  simpa only [eval_pcBasis_one] using ensembleAvg_pcBasis_of_pos Nat.one_pos

private lemma ensembleAvg_sq_eq_one : ensembleAvg (fun ξ ↦ ξ ^ 2) = 1 := by
  have h := pcNormSq_eq_factorial 1
  rw [pcNormSq_def] at h
  simpa only [eval_pcBasis_one, Nat.factorial_one, Nat.cast_one] using h

private lemma ensembleAvg_cube_eq_zero : ensembleAvg (fun ξ ↦ ξ ^ 3) = 0 := by
  have h3 := ensembleAvg_pcBasis_of_pos (by decide : 0 < 3)
  rw [funext eval_pcBasis_three,
    ensembleAvg_sub (integrable_pow_std_gaussian 3) (integrable_id_std_gaussian.const_mul 3),
    ensembleAvg_const_mul, ensembleAvg_id_eq_zero] at h3
  linarith

private lemma pcMoment_two_eq_sub_of_integrable {α : ℝ → ℝ}
    (hα : Integrable α (gaussianReal 0 1)) (hα2 : Integrable (fun ξ ↦ α ξ ^ 2) (gaussianReal 0 1)) :
    pcMoment 2 α = ensembleAvg (fun ξ ↦ α ξ ^ 2) - ensembleAvg α ^ 2 := by
  rw [pcMoment_of_ne_one (by decide : (2 : ℕ) ≠ 1)]
  set μ := ensembleAvg α
  have hint_lin : Integrable (fun ξ ↦ 2 * μ * α ξ) (gaussianReal 0 1) := hα.const_mul (2 * μ)
  rw [show (fun ξ ↦ (α ξ - μ) ^ 2) = fun ξ ↦ (α ξ ^ 2 - 2 * μ * α ξ) + μ ^ 2 from
      funext fun ξ ↦ by ring,
    ensembleAvg_add (α := fun ξ ↦ α ξ ^ 2 - 2 * μ * α ξ) (β := fun _ ↦ μ ^ 2)
      (hα2.sub hint_lin) (integrable_const _),
    ensembleAvg_sub hα2 hint_lin, ensembleAvg_const_mul, ensembleAvg_const]
  ring

@[simp] theorem ensembleAvg_gaussianAmplitude (rMean σr : ℝ) :
    ensembleAvg (gaussianAmplitude rMean σr) = rMean := by
  rw [show gaussianAmplitude rMean σr = fun ξ ↦ rMean + σr * ξ from rfl,
    ensembleAvg_add (integrable_const rMean) (integrable_id_std_gaussian.const_mul σr),
    ensembleAvg_const, ensembleAvg_const_mul, ensembleAvg_id_eq_zero, mul_zero, add_zero]

/-- Variance of the affine Gaussian amplitude $r(\xi) = \bar{r} + \sigma_r \xi$ equals
$\sigma_r^2$. -/
theorem pcMoment_two_gaussianAmplitude (rMean σr : ℝ) :
    pcMoment 2 (gaussianAmplitude rMean σr) = σr ^ 2 := by
  rw [pcMoment_of_ne_one (by decide : (2 : ℕ) ≠ 1), ensembleAvg_gaussianAmplitude,
    show (fun ξ ↦ (gaussianAmplitude rMean σr ξ - rMean) ^ 2) = fun ξ ↦ σr ^ 2 * ξ ^ 2 from
      funext fun ξ ↦ by rw [gaussianAmplitude_def]; ring,
    ensembleAvg_const_mul, ensembleAvg_sq_eq_one, mul_one]

/-- Mean topography identity `\eqref{eqn:bed-mean}`:
$\mathbb{E}[z(x, r)] = z(x, \bar{r})$. -/
theorem humpBed_mean_eq (lam x rMean σr : ℝ) :
    ensembleAvg (fun ξ ↦ humpBed lam x (gaussianAmplitude rMean σr ξ)) = humpBed lam x rMean := by
  simp only [humpBed_def, ensembleAvg_mul_const, ensembleAvg_gaussianAmplitude]

/-- Topographic variance decomposition `\eqref{eqn:bed-variance}`:
$\sigma_z^2(x) = \mathbb{E}[z^2(x, r)] - \mathbb{E}[z(x, r)]^2$. -/
theorem humpBed_variance_eq_sub (lam x rMean σr : ℝ) :
    pcMoment 2 (fun ξ ↦ humpBed lam x (gaussianAmplitude rMean σr ξ)) =
      ensembleAvg (fun ξ ↦ humpBed lam x (gaussianAmplitude rMean σr ξ) ^ 2) -
        ensembleAvg (fun ξ ↦ humpBed lam x (gaussianAmplitude rMean σr ξ)) ^ 2 := by
  set c := sech (Real.pi * x / lam) ^ 2
  let q : Polynomial ℝ := Polynomial.C (rMean * c) + Polynomial.C (σr * c) * Polynomial.X
  have hq : ∀ ξ, q.eval ξ = humpBed lam x (gaussianAmplitude rMean σr ξ) := fun ξ ↦ by
    simp only [q, eval_add, eval_mul, eval_C, eval_X, humpBed_def, gaussianAmplitude_def]; ring
  exact pcMoment_two_eq_sub_of_integrable
    ((integrable_eval_gaussianReal q).congr (Eventually.of_forall hq))
    ((integrable_eval_gaussianReal (q ^ 2)).congr
      (Eventually.of_forall fun ξ ↦ by dsimp only; rw [eval_pow, hq]))

/-! ### 2. Taylor Series Moment and Variance Expansions -/

private lemma taylor_quad_remainder_bound {f : ℝ → ℝ} {M : ℝ} (hf : ContDiff ℝ 3 f)
    (hM : ∀ r, |iteratedDeriv 3 f r| ≤ M) (rMean δ : ℝ) :
    |f (rMean + δ) - (f rMean + deriv f rMean * δ + (1 / 2) * iteratedDeriv 2 f rMean * δ ^ 2)| ≤
      M / 6 * |δ| ^ 3 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM rMean)
  by_cases hδ : δ = 0
  · subst hδ; simp
  · have hne : rMean ≠ rMean + δ := fun hEq ↦ hδ (by linarith)
    set s := uIcc rMean (rMean + δ)
    have hs : UniqueDiffOn ℝ s := uniqueDiffOn_uIcc hne
    have hmem : rMean ∈ s := left_mem_uIcc
    have hd1 : iteratedDerivWithin 1 f s rMean = deriv f rMean := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hs (hf.of_le (by norm_num)).contDiffAt hmem,
        iteratedDeriv_one]
    have hd2 : iteratedDerivWithin 2 f s rMean = iteratedDeriv 2 f rMean :=
      iteratedDerivWithin_eq_iteratedDeriv hs (hf.of_le (by norm_num)).contDiffAt hmem
    have htaylor : taylorWithinEval f 2 s rMean (rMean + δ) =
        f rMean + deriv f rMean * δ + (1 / 2) * iteratedDeriv 2 f rMean * δ ^ 2 := by
      rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, hd1, hd2]
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, smul_eq_mul,
        add_sub_cancel_left]
      ring
    obtain ⟨x', -, hx'⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne hf.contDiffOn
    rw [htaylor, add_sub_cancel_left] at hx'
    rw [hx', show ((2 + 1)! : ℝ) = 6 by norm_num, abs_div, abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith [mul_le_mul_of_nonneg_right (hM x') (pow_nonneg (abs_nonneg δ) 3)]

private lemma taylor_quad_remainder_mul_bound {f : ℝ → ℝ} {M : ℝ} (hf : ContDiff ℝ 3 f)
    (hM : ∀ r, |iteratedDeriv 3 f r| ≤ M) (rMean σr ξ : ℝ) :
    |f (gaussianAmplitude rMean σr ξ) - (f rMean + deriv f rMean * (σr * ξ) +
        (1 / 2) * iteratedDeriv 2 f rMean * (σr * ξ) ^ 2)| ≤
      M / 6 * |σr| ^ 3 * |ξ| ^ 3 := by
  rw [gaussianAmplitude_def]
  refine (taylor_quad_remainder_bound hf hM rMean (σr * ξ)).trans_eq ?_
  rw [abs_mul]; ring

private lemma abs_comp_gaussianAmplitude_le {f : ℝ → ℝ} {M : ℝ} (hf : ContDiff ℝ 3 f)
    (hM : ∀ r, |iteratedDeriv 3 f r| ≤ M) (rMean σr ξ : ℝ) :
    |f (gaussianAmplitude rMean σr ξ)| ≤
      |f rMean| + |deriv f rMean| * |σr| * |ξ| +
        (1 / 2) * |iteratedDeriv 2 f rMean| * |σr| ^ 2 * |ξ| ^ 2 +
        M / 6 * |σr| ^ 3 * |ξ| ^ 3 := by
  set Q := f rMean + deriv f rMean * (σr * ξ) + (1 / 2) * iteratedDeriv 2 f rMean * (σr * ξ) ^ 2
  have hrem : |f (gaussianAmplitude rMean σr ξ) - Q| ≤ M / 6 * |σr| ^ 3 * |ξ| ^ 3 :=
    taylor_quad_remainder_mul_bound hf hM rMean σr ξ
  have htri1 : |f (gaussianAmplitude rMean σr ξ)| ≤ |Q| + |f (gaussianAmplitude rMean σr ξ) - Q| :=
    by simpa only [add_sub_cancel] using abs_add_le Q (f (gaussianAmplitude rMean σr ξ) - Q)
  have h1 := abs_add_le (f rMean + deriv f rMean * (σr * ξ))
    ((1 / 2) * iteratedDeriv 2 f rMean * (σr * ξ) ^ 2)
  have h2 := abs_add_le (f rMean) (deriv f rMean * (σr * ξ))
  have term1 : |deriv f rMean * (σr * ξ)| = |deriv f rMean| * |σr| * |ξ| := by
    rw [abs_mul, abs_mul, mul_assoc]
  have term2 : |(1 / 2) * iteratedDeriv 2 f rMean * (σr * ξ) ^ 2| =
      (1 / 2) * |iteratedDeriv 2 f rMean| * |σr| ^ 2 * |ξ| ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow, abs_mul, mul_pow]
    ring
  linarith

private lemma integrable_comp_gaussianAmplitude_and_sq {f : ℝ → ℝ} {M : ℝ} (hf : ContDiff ℝ 3 f)
    (hM : ∀ r, |iteratedDeriv 3 f r| ≤ M) (rMean σr : ℝ) :
    Integrable (fun ξ ↦ f (gaussianAmplitude rMean σr ξ)) (gaussianReal 0 1) ∧
      Integrable (fun ξ ↦ f (gaussianAmplitude rMean σr ξ) ^ 2) (gaussianReal 0 1) := by
  let B : ℝ → ℝ := fun ξ ↦
    |f rMean| + |deriv f rMean| * |σr| * |ξ| +
      (1 / 2) * |iteratedDeriv 2 f rMean| * |σr| ^ 2 * |ξ| ^ 2 +
      M / 6 * |σr| ^ 3 * |ξ| ^ 3
  have hB_int : Integrable B (gaussianReal 0 1) := by
    refine (((integrable_const |f rMean|).add ?_).add ?_).add ?_
    · exact ((integrable_abs_pow_std_gaussian 1).const_mul (|deriv f rMean| * |σr|)).congr
        (Eventually.of_forall fun ξ ↦ by simp [mul_assoc])
    · exact ((integrable_abs_pow_std_gaussian 2).const_mul
        ((1 / 2) * |iteratedDeriv 2 f rMean| * |σr| ^ 2)).congr
        (Eventually.of_forall fun ξ ↦ by ring)
    · exact ((integrable_abs_pow_std_gaussian 3).const_mul (M / 6 * |σr| ^ 3)).congr
        (Eventually.of_forall fun ξ ↦ by ring)
  have hB2_int : Integrable (fun ξ ↦ B ξ ^ 2) (gaussianReal 0 1) := by
    have hexpand : (fun ξ ↦ B ξ ^ 2) = fun ξ ↦
        |f rMean| ^ 2 * |ξ| ^ 0 +
        (2 * |f rMean| * |deriv f rMean| * |σr|) * |ξ| ^ 1 +
        (|deriv f rMean| ^ 2 * |σr| ^ 2 +
          |f rMean| * |iteratedDeriv 2 f rMean| * |σr| ^ 2) * |ξ| ^ 2 +
        (|deriv f rMean| * |iteratedDeriv 2 f rMean| * |σr| ^ 3 +
          (1 / 3) * |f rMean| * M * |σr| ^ 3) * |ξ| ^ 3 +
        ((1 / 4) * |iteratedDeriv 2 f rMean| ^ 2 * |σr| ^ 4 +
          (1 / 3) * |deriv f rMean| * M * |σr| ^ 4) * |ξ| ^ 4 +
        ((1 / 6) * |iteratedDeriv 2 f rMean| * M * |σr| ^ 5) * |ξ| ^ 5 +
        (M ^ 2 / 36 * |σr| ^ 6) * |ξ| ^ 6 := funext fun ξ ↦ by dsimp only [B]; ring
    rw [hexpand]
    exact (((((((integrable_abs_pow_std_gaussian 0).const_mul _).add
      ((integrable_abs_pow_std_gaussian 1).const_mul _)).add
      ((integrable_abs_pow_std_gaussian 2).const_mul _)).add
      ((integrable_abs_pow_std_gaussian 3).const_mul _)).add
      ((integrable_abs_pow_std_gaussian 4).const_mul _)).add
      ((integrable_abs_pow_std_gaussian 5).const_mul _)).add
      ((integrable_abs_pow_std_gaussian 6).const_mul _)
  have hcont : Continuous (fun ξ ↦ f (gaussianAmplitude rMean σr ξ)) :=
    hf.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))
  refine ⟨hB_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_),
    hB2_int.mono' (hcont.pow 2).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)⟩
  · rw [Real.norm_eq_abs]; exact abs_comp_gaussianAmplitude_le hf hM rMean σr ξ
  · rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_comp_gaussianAmplitude_le hf hM rMean σr ξ) 2

/-- Second-order Taylor asymptotic expansion of the ensemble mean `\eqref{eqn:mean-taylor}` as
$\sigma_r \to 0$: for $f \in C^3(\mathbb{R})$ with uniformly bounded third derivative,
$\mathbb{E}[f(\bar{r} + \sigma_r \xi)] = f(\bar{r}) + \frac{1}{2} f''(\bar{r}) \sigma_r^2 +
\mathcal{O}(\sigma_r^3)$. -/
theorem ensembleAvg_taylor_isBigO {f : ℝ → ℝ} {M : ℝ} (hf : ContDiff ℝ 3 f)
    (hM : ∀ r, |iteratedDeriv 3 f r| ≤ M) (rMean : ℝ) :
    (fun σr ↦ ensembleAvg (fun ξ ↦ f (gaussianAmplitude rMean σr ξ)) -
        (f rMean + (1 / 2) * iteratedDeriv 2 f rMean * σr ^ 2))
      =O[nhds 0] (fun σr ↦ σr ^ 3) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM rMean)
  let c₃ := ∫ ξ : ℝ, |ξ| ^ 3 ∂(gaussianReal 0 1)
  refine IsBigO.of_bound (M / 6 * c₃) (Eventually.of_forall fun σr ↦ ?_)
  let Q : ℝ → ℝ := fun ξ ↦ f rMean + deriv f rMean * (σr * ξ) +
    (1 / 2) * iteratedDeriv 2 f rMean * (σr * ξ) ^ 2
  let R : ℝ → ℝ := fun ξ ↦ f (gaussianAmplitude rMean σr ξ) - Q ξ
  have hf_int := (integrable_comp_gaussianAmplitude_and_sq hf hM rMean σr).1
  have hQ_poly : ∀ ξ, (Polynomial.C (f rMean) +
      Polynomial.C (deriv f rMean * σr) * Polynomial.X +
      Polynomial.C ((1 / 2) * iteratedDeriv 2 f rMean * σr ^ 2) * Polynomial.X ^ 2).eval ξ =
      Q ξ := fun ξ ↦ by simp only [Q, eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
  have hQ_int : Integrable Q (gaussianReal 0 1) :=
    (integrable_eval_gaussianReal _).congr (Eventually.of_forall hQ_poly)
  have hQ_avg : ensembleAvg Q = f rMean + (1 / 2) * iteratedDeriv 2 f rMean * σr ^ 2 := by
    have h1 := integrable_id_std_gaussian.const_mul (deriv f rMean * σr)
    have h2 :=
      (integrable_pow_std_gaussian 2).const_mul ((1 / 2) * iteratedDeriv 2 f rMean * σr ^ 2)
    have hQ_eq : Q = fun ξ ↦ (f rMean + (deriv f rMean * σr) * ξ) +
        ((1 / 2) * iteratedDeriv 2 f rMean * σr ^ 2) * ξ ^ 2 := funext fun ξ ↦ by dsimp [Q]; ring
    rw [hQ_eq, ensembleAvg_add (α := fun ξ ↦ f rMean + (deriv f rMean * σr) * ξ)
        (β := fun ξ ↦ ((1 / 2) * iteratedDeriv 2 f rMean * σr ^ 2) * ξ ^ 2)
        ((integrable_const _).add h1) h2,
      ensembleAvg_add (integrable_const _) h1, ensembleAvg_const, ensembleAvg_const_mul,
      ensembleAvg_const_mul, ensembleAvg_id_eq_zero, ensembleAvg_sq_eq_one]
    ring
  rw [← hQ_avg, ← ensembleAvg_sub hf_int hQ_int, ensembleAvg_def]
  calc
    ‖∫ ξ, R ξ ∂(gaussianReal 0 1)‖ ≤ ∫ ξ, ‖R ξ‖ ∂(gaussianReal 0 1) :=
      norm_integral_le_integral_norm R
    _ ≤ ∫ ξ, (M / 6 * |σr| ^ 3) * |ξ| ^ 3 ∂(gaussianReal 0 1) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((integrable_abs_pow_std_gaussian 3).const_mul _) (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [R, Q]; rw [Real.norm_eq_abs, mul_assoc]
      simpa only [mul_assoc] using taylor_quad_remainder_mul_bound hf hM rMean σr ξ
    _ = M / 6 * c₃ * ‖σr ^ 3‖ := by rw [integral_const_mul, Real.norm_eq_abs, abs_pow]; ring

private lemma ensembleAvg_sq_taylor_isBigO {f : ℝ → ℝ} {M : ℝ} (hf : ContDiff ℝ 3 f)
    (hM : ∀ r, |iteratedDeriv 3 f r| ≤ M) (rMean : ℝ) :
    (fun σr ↦ ensembleAvg (fun ξ ↦ f (gaussianAmplitude rMean σr ξ) ^ 2) -
        (f rMean ^ 2 + (deriv f rMean ^ 2 + f rMean * iteratedDeriv 2 f rMean) * σr ^ 2))
      =O[nhds 0] (fun σr ↦ σr ^ 3) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM rMean)
  let z₀ := f rMean; let z₁ := deriv f rMean; let z₂ := iteratedDeriv 2 f rMean
  let G : ℝ → ℝ := fun ξ ↦
    (M / 3 * |z₀|) * |ξ| ^ 3 + (M / 3 * |z₁|) * |ξ| ^ 4 +
      (M / 6 * |z₂|) * |ξ| ^ 5 + (M ^ 2 / 36) * |ξ| ^ 6
  have hG_int : Integrable G (gaussianReal 0 1) :=
    (((((integrable_abs_pow_std_gaussian 3).const_mul _).add
      ((integrable_abs_pow_std_gaussian 4).const_mul _)).add
      ((integrable_abs_pow_std_gaussian 5).const_mul _)).add
      ((integrable_abs_pow_std_gaussian 6).const_mul _))
  let c₄ := ∫ ξ : ℝ, |ξ| ^ 4 ∂(gaussianReal 0 1)
  let cG := ∫ ξ : ℝ, G ξ ∂(gaussianReal 0 1)
  refine IsBigO.of_bound ((1 / 4) * z₂ ^ 2 * c₄ + cG) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with σr hσr
  have hσ_le : |σr| ≤ 1 := by simpa [dist_zero_right] using (Metric.mem_ball.mp hσr).le
  let Q : ℝ → ℝ := fun ξ ↦ z₀ + z₁ * (σr * ξ) + (1 / 2) * z₂ * (σr * ξ) ^ 2
  let R : ℝ → ℝ := fun ξ ↦ f (gaussianAmplitude rMean σr ξ) - Q ξ
  have hf2_int := (integrable_comp_gaussianAmplitude_and_sq hf hM rMean σr).2
  let pQ : Polynomial ℝ :=
    Polynomial.C z₀ + Polynomial.C (z₁ * σr) * Polynomial.X +
      Polynomial.C ((1 / 2) * z₂ * σr ^ 2) * Polynomial.X ^ 2
  have hpQ : ∀ ξ, pQ.eval ξ = Q ξ := fun ξ ↦ by
    simp only [pQ, Q, eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
  have hQ2_int : Integrable (fun ξ ↦ Q ξ ^ 2) (gaussianReal 0 1) :=
    (integrable_eval_gaussianReal (pQ ^ 2)).congr
      (Eventually.of_forall fun ξ ↦ by dsimp only; rw [eval_pow, hpQ])
  have hQ2_avg : ensembleAvg (fun ξ ↦ Q ξ ^ 2) - (z₀ ^ 2 + (z₁ ^ 2 + z₀ * z₂) * σr ^ 2) =
      (1 / 4) * z₂ ^ 2 * σr ^ 4 * ensembleAvg (fun ξ ↦ ξ ^ 4) := by
    have hexp : (fun ξ ↦ Q ξ ^ 2) = fun ξ ↦
        (((z₀ ^ 2 + (2 * z₀ * z₁ * σr) * ξ) + ((z₁ ^ 2 + z₀ * z₂) * σr ^ 2) * ξ ^ 2) +
          (z₁ * z₂ * σr ^ 3) * ξ ^ 3) + ((1 / 4) * z₂ ^ 2 * σr ^ 4) * ξ ^ 4 :=
      funext fun ξ ↦ by dsimp only [Q]; ring
    have hi1 := integrable_id_std_gaussian.const_mul (2 * z₀ * z₁ * σr)
    have hi2 := (integrable_pow_std_gaussian 2).const_mul ((z₁ ^ 2 + z₀ * z₂) * σr ^ 2)
    have hi3 := (integrable_pow_std_gaussian 3).const_mul (z₁ * z₂ * σr ^ 3)
    have hi4 := (integrable_pow_std_gaussian 4).const_mul ((1 / 4) * z₂ ^ 2 * σr ^ 4)
    rw [hexp,
      ensembleAvg_add (α := fun ξ ↦ ((z₀ ^ 2 + (2 * z₀ * z₁ * σr) * ξ) +
        ((z₁ ^ 2 + z₀ * z₂) * σr ^ 2) * ξ ^ 2) + (z₁ * z₂ * σr ^ 3) * ξ ^ 3)
        ((((integrable_const _).add hi1).add hi2).add hi3) hi4,
      ensembleAvg_add (α := fun ξ ↦ (z₀ ^ 2 + (2 * z₀ * z₁ * σr) * ξ) +
        ((z₁ ^ 2 + z₀ * z₂) * σr ^ 2) * ξ ^ 2)
        (((integrable_const _).add hi1).add hi2) hi3,
      ensembleAvg_add (α := fun ξ ↦ z₀ ^ 2 + (2 * z₀ * z₁ * σr) * ξ)
        ((integrable_const _).add hi1) hi2,
      ensembleAvg_add (integrable_const _) hi1, ensembleAvg_const,
      ensembleAvg_const_mul, ensembleAvg_const_mul, ensembleAvg_const_mul, ensembleAvg_const_mul,
      ensembleAvg_id_eq_zero, ensembleAvg_sq_eq_one, ensembleAvg_cube_eq_zero]
    ring
  have hdiff_eq : ensembleAvg (fun ξ ↦ f (gaussianAmplitude rMean σr ξ) ^ 2) -
        (z₀ ^ 2 + (z₁ ^ 2 + z₀ * z₂) * σr ^ 2) =
      (ensembleAvg (fun ξ ↦ f (gaussianAmplitude rMean σr ξ) ^ 2 - Q ξ ^ 2)) +
        (ensembleAvg (fun ξ ↦ Q ξ ^ 2) - (z₀ ^ 2 + (z₁ ^ 2 + z₀ * z₂) * σr ^ 2)) := by
    rw [ensembleAvg_sub hf2_int hQ2_int]; ring
  have hrem_bound : ‖ensembleAvg (fun ξ ↦ f (gaussianAmplitude rMean σr ξ) ^ 2 - Q ξ ^ 2)‖ ≤
      cG * |σr| ^ 3 := by
    rw [ensembleAvg_def]
    calc
      ‖∫ ξ, (f (gaussianAmplitude rMean σr ξ) ^ 2 - Q ξ ^ 2) ∂(gaussianReal 0 1)‖
          ≤ ∫ ξ, ‖f (gaussianAmplitude rMean σr ξ) ^ 2 - Q ξ ^ 2‖ ∂(gaussianReal 0 1) :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ ξ, |σr| ^ 3 * G ξ ∂(gaussianReal 0 1) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hG_int.const_mul _) (Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, show f (gaussianAmplitude rMean σr ξ) ^ 2 - Q ξ ^ 2 =
            2 * Q ξ * R ξ + R ξ ^ 2 by dsimp only [R]; ring]
        have hR : |R ξ| ≤ M / 6 * |σr| ^ 3 * |ξ| ^ 3 :=
          taylor_quad_remainder_mul_bound hf hM rMean σr ξ
        have hQ_abs : |Q ξ| ≤ |z₀| + |z₁| * |ξ| + (1 / 2) * |z₂| * |ξ| ^ 2 := by
          have ha1 := abs_add_le (z₀ + z₁ * (σr * ξ)) ((1 / 2) * z₂ * (σr * ξ) ^ 2)
          have ha2 := abs_add_le z₀ (z₁ * (σr * ξ))
          have ht1 : |z₁ * (σr * ξ)| ≤ |z₁| * |ξ| := by
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg ξ) hσ_le)
              (abs_nonneg z₁)
          have ht2 : |(1 / 2) * z₂ * (σr * ξ) ^ 2| ≤ (1 / 2) * |z₂| * |ξ| ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow, abs_mul,
              mul_pow]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_left (sq_nonneg |ξ|) (pow_le_one₀ (abs_nonneg σr) hσ_le))
              (by positivity)
          linarith
        have hσ6 : |σr| ^ 6 ≤ |σr| ^ 3 := by
          have hσ3 : |σr| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg σr) hσ_le
          calc |σr| ^ 6 = |σr| ^ 3 * |σr| ^ 3 := by ring
            _ ≤ |σr| ^ 3 * 1 := mul_le_mul_of_nonneg_left hσ3 (pow_nonneg (abs_nonneg σr) 3)
            _ = |σr| ^ 3 := mul_one _
        have h2QR : |2 * Q ξ * R ξ| ≤ |σr| ^ 3 *
            ((M / 3 * |z₀|) * |ξ| ^ 3 + (M / 3 * |z₁|) * |ξ| ^ 4 +
              (M / 6 * |z₂|) * |ξ| ^ 5) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [mul_le_mul hQ_abs hR (abs_nonneg _) (by positivity)]
        have hR2 : |R ξ ^ 2| ≤ |σr| ^ 3 * ((M ^ 2 / 36) * |ξ| ^ 6) := by
          rw [abs_pow]
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hR 2
          rw [show (M / 6 * |σr| ^ 3 * |ξ| ^ 3) ^ 2 = |σr| ^ 6 * ((M ^ 2 / 36) * |ξ| ^ 6) by
            ring] at hsq
          exact hsq.trans (mul_le_mul_of_nonneg_right hσ6 (by positivity))
        dsimp only [G]; linarith [abs_add_le (2 * Q ξ * R ξ) (R ξ ^ 2)]
      _ = cG * |σr| ^ 3 := by rw [integral_const_mul]; ring
  have hquart_bound : ‖ensembleAvg (fun ξ ↦ Q ξ ^ 2) - (z₀ ^ 2 + (z₁ ^ 2 + z₀ * z₂) * σr ^ 2)‖ ≤
      (1 / 4) * z₂ ^ 2 * c₄ * |σr| ^ 3 := by
    rw [hQ2_avg, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_pow, sq_abs, abs_pow]
    have hc4 : |ensembleAvg (fun ξ ↦ ξ ^ 4)| ≤ c₄ := by
      rw [ensembleAvg_def, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      congr 1; ext ξ; rw [Real.norm_eq_abs, abs_pow]
    have hσ4 : |σr| ^ 4 ≤ |σr| ^ 3 := by
      calc |σr| ^ 4 = |σr| ^ 3 * |σr| := by ring
        _ ≤ |σr| ^ 3 * 1 := mul_le_mul_of_nonneg_left hσ_le (pow_nonneg (abs_nonneg σr) 3)
        _ = |σr| ^ 3 := mul_one _
    have h1 := mul_le_mul hσ4 hc4 (abs_nonneg _) (pow_nonneg (abs_nonneg σr) 3)
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / 4 * z₂ ^ 2)]
  rw [hdiff_eq, Real.norm_eq_abs (σr ^ 3), abs_pow]
  linarith [norm_add_le (ensembleAvg (fun ξ ↦ f (gaussianAmplitude rMean σr ξ) ^ 2 - Q ξ ^ 2))
    (ensembleAvg (fun ξ ↦ Q ξ ^ 2) - (z₀ ^ 2 + (z₁ ^ 2 + z₀ * z₂) * σr ^ 2))]

/-- Second-order Taylor asymptotic expansion of the variance `\eqref{eqn:z-taylor}` as
$\sigma_r \to 0$: for $f \in C^3(\mathbb{R})$ with uniformly bounded third derivative,
$\mu_2[f(\bar{r} + \sigma_r \xi)] = f(\bar{r})^2 + (f'(\bar{r})^2 + f(\bar{r}) f''(\bar{r}))
\sigma_r^2 - (f(\bar{r}) + \frac{1}{2} f''(\bar{r}) \sigma_r^2)^2 + \mathcal{O}(\sigma_r^3)$. -/
theorem pcMoment_two_taylor_isBigO {f : ℝ → ℝ} {M : ℝ} (hf : ContDiff ℝ 3 f)
    (hM : ∀ r, |iteratedDeriv 3 f r| ≤ M) (rMean : ℝ) :
    (fun σr ↦ pcMoment 2 (fun ξ ↦ f (gaussianAmplitude rMean σr ξ)) -
        (f rMean ^ 2 +
          (deriv f rMean ^ 2 + f rMean * iteratedDeriv 2 f rMean) * σr ^ 2 -
          (f rMean + (1 / 2) * iteratedDeriv 2 f rMean * σr ^ 2) ^ 2))
      =O[nhds 0] (fun σr ↦ σr ^ 3) := by
  have hmean := ensembleAvg_taylor_isBigO hf hM rMean
  have hsq := ensembleAvg_sq_taylor_isBigO hf hM rMean
  let B : ℝ → ℝ := fun σr ↦ ensembleAvg (fun ξ ↦ f (gaussianAmplitude rMean σr ξ))
  let B₀ : ℝ → ℝ := fun σr ↦ f rMean + (1 / 2) * iteratedDeriv 2 f rMean * σr ^ 2
  have hcube_one : (fun σr : ℝ ↦ σr ^ 3) =O[nhds 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with σr hσr
    have hle : |σr| ≤ 1 := by simpa [dist_zero_right] using (Metric.mem_ball.mp hσr).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_one, mul_one]
    exact pow_le_one₀ (abs_nonneg σr) hle
  have hB0_one : B₀ =O[nhds 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound (|f rMean| + (1 / 2) * |iteratedDeriv 2 f rMean|) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with σr hσr
    have hle : |σr| ≤ 1 := by simpa [dist_zero_right] using (Metric.mem_ball.mp hσr).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
    have ha := abs_add_le (f rMean) ((1 / 2) * iteratedDeriv 2 f rMean * σr ^ 2)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow] at ha
    have hσ2 : |σr| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg σr) hle
    nlinarith [abs_nonneg (iteratedDeriv 2 f rMean)]
  have hsum_one : (fun σr ↦ (B σr - B₀ σr) + 2 * B₀ σr) =O[nhds 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (hmean.trans hcube_one).add (hB0_one.const_mul_left 2)
  have hprod : (fun σr ↦ (B σr - B₀ σr) * ((B σr - B₀ σr) + 2 * B₀ σr))
      =O[nhds 0] (fun σr ↦ σr ^ 3) := by simpa only [mul_one] using hmean.mul hsum_one
  refine (hsq.sub hprod).congr_left fun σr ↦ ?_
  have hint := integrable_comp_gaussianAmplitude_and_sq hf hM rMean σr
  rw [pcMoment_two_eq_sub_of_integrable hint.1 hint.2]; dsimp only [B, B₀]; ring

/-- First partial derivative of `humpBed` with respect to the amplitude $r$:
$\frac{\partial z}{\partial r}(x, r_0) = \mathrm{sech}^2(\pi x / \lambda)$. -/
theorem deriv_humpBed_r (lam x r₀ : ℝ) :
    deriv (fun r ↦ humpBed lam x r) r₀ = sech (Real.pi * x / lam) ^ 2 := by
  simpa only [humpBed_def, one_mul] using
    ((hasDerivAt_id' r₀).mul_const (sech (Real.pi * x / lam) ^ 2)).deriv

/-- Vanishing higher amplitude derivatives (`experiments.tex`, line 62):
$\frac{\partial^m z}{\partial r^m}(x, r_0) = 0$ for all $m \ge 2$. -/
theorem iteratedDeriv_humpBed_r_of_two_le {m : ℕ} (hm : 2 ≤ m) (lam x r₀ : ℝ) :
    iteratedDeriv m (fun r ↦ humpBed lam x r) r₀ = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hc : ∀ c : ℝ, deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 := fun c ↦ funext fun r ↦ deriv_const r c
  have hzero : ∀ n, iteratedDeriv n (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ j ih => rw [iteratedDeriv_succ', hc 0, ih]
  rw [show k + 2 = (k + 1) + 1 by omega, iteratedDeriv_succ', funext (deriv_humpBed_r lam x),
    iteratedDeriv_succ', hc, hzero k]

/-- Exact continuous topographic variance `\eqref{eqn:z-variance-continuous}`:
$\sigma_z^2(x) = \left(\frac{\partial z(x, \bar{r})}{\partial r}\,\sigma_r\right)^2$. -/
theorem humpBed_variance_eq_deriv_sq (lam x rMean σr : ℝ) :
    pcMoment 2 (fun ξ ↦ humpBed lam x (gaussianAmplitude rMean σr ξ)) =
      (deriv (fun r ↦ humpBed lam x r) rMean * σr) ^ 2 := by
  rw [pcMoment_of_ne_one (by decide : (2 : ℕ) ≠ 1), humpBed_mean_eq, deriv_humpBed_r]
  have hfun : (fun ξ ↦ (humpBed lam x (gaussianAmplitude rMean σr ξ) - humpBed lam x rMean) ^ 2) =
      fun ξ ↦ (sech (Real.pi * x / lam) ^ 2 * σr) ^ 2 * ξ ^ 2 :=
    funext fun ξ ↦ by rw [humpBed_def, humpBed_def, gaussianAmplitude_def]; ring
  rw [hfun, ensembleAvg_const_mul, ensembleAvg_sq_eq_one, mul_one]

/-- Explicit $\mathrm{sech}^4$ formula for the continuous topographic variance:
$\sigma_z^2(x) = \sigma_r^2\,\mathrm{sech}^4(\pi x / \lambda)$. -/
theorem humpBed_variance_eq_sech_four (lam x rMean σr : ℝ) :
    pcMoment 2 (fun ξ ↦ humpBed lam x (gaussianAmplitude rMean σr ξ)) =
      σr ^ 2 * sech (Real.pi * x / lam) ^ 4 := by
  rw [humpBed_variance_eq_deriv_sq, deriv_humpBed_r]; ring

/-! ### 3. Topography Chaos Coefficients and Gaussian Central Moments -/

/-- Topographic standard deviation $\sigma_z(x) = |\sigma_r|\,\mathrm{sech}^2(\pi x / \lambda)$. -/
noncomputable def bedStdDev (lam σr x : ℝ) : ℝ := |σr| * sech (Real.pi * x / lam) ^ 2

/-- Definitional characterization of `bedStdDev`. -/
theorem bedStdDev_def (lam σr x : ℝ) : bedStdDev lam σr x = |σr| * sech (Real.pi * x / lam) ^ 2 :=
  rfl

@[simp] theorem bedStdDev_zero_std (lam x : ℝ) : bedStdDev lam 0 x = 0 := by simp [bedStdDev_def]

@[simp] theorem bedStdDev_zero_x (lam σr : ℝ) : bedStdDev lam σr 0 = |σr| := by simp [bedStdDev_def]

/-- Nonnegativity of the topographic standard deviation $\sigma_z(x) \ge 0$. -/
theorem bedStdDev_nonneg (lam σr x : ℝ) : 0 ≤ bedStdDev lam σr x :=
  mul_nonneg (abs_nonneg σr) (sq_nonneg _)

/-- Simplification of `bedStdDev` for nonnegative amplitude standard deviation $\sigma_r \ge 0$. -/
theorem bedStdDev_of_nonneg {σr : ℝ} (hσ : 0 ≤ σr) (lam x : ℝ) :
    bedStdDev lam σr x = σr * sech (Real.pi * x / lam) ^ 2 := by
  rw [bedStdDev_def, abs_of_nonneg hσ]

/-- Strict positivity of $\sigma_z(x) > 0$ at every $x \in \mathbb{R}$ whenever $\sigma_r \ne 0$. -/
theorem bedStdDev_pos {σr : ℝ} (hσ : σr ≠ 0) (lam x : ℝ) : 0 < bedStdDev lam σr x :=
  mul_pos (abs_pos.mpr hσ) (sq_pos_of_pos (sech_pos _))

/-- Consistency between `bedStdDev` and topographic variance: $\sigma_z(x)^2 = \mu_2[z(x, r)]$. -/
theorem bedStdDev_sq (lam rMean σr x : ℝ) :
    bedStdDev lam σr x ^ 2 = pcMoment 2 (fun ξ ↦ humpBed lam x (gaussianAmplitude rMean σr ξ)) := by
  rw [bedStdDev_def, mul_pow, sq_abs, ← pow_mul, humpBed_variance_eq_sech_four]

/-- Polynomial Chaos expansion coefficients $z_{i,p}$ of the smooth uncertain hump from
`\eqref{eqn:z-pc-coeffs}`: $\bar{z}(x)$ for $p = 0$, $\sigma_z(x)$ for $p = 1$, and $0$ for
$p \ge 2$. -/
noncomputable def humpBedPcCoeff (lam rMean σr x : ℝ) (p : ℕ) : ℝ :=
  if p = 0 then humpBed lam x rMean else if p = 1 then bedStdDev lam σr x else 0

/-- Definitional characterization of `humpBedPcCoeff`. -/
theorem humpBedPcCoeff_def (lam rMean σr x : ℝ) (p : ℕ) :
    humpBedPcCoeff lam rMean σr x p =
      if p = 0 then humpBed lam x rMean else if p = 1 then bedStdDev lam σr x else 0 := rfl

@[simp] theorem humpBedPcCoeff_zero (lam rMean σr x : ℝ) :
    humpBedPcCoeff lam rMean σr x 0 = humpBed lam x rMean := rfl

@[simp] theorem humpBedPcCoeff_one (lam rMean σr x : ℝ) :
    humpBedPcCoeff lam rMean σr x 1 = bedStdDev lam σr x := rfl

@[simp] theorem humpBedPcCoeff_of_two_le {p : ℕ} (hp : 2 ≤ p) (lam rMean σr x : ℝ) :
    humpBedPcCoeff lam rMean σr x p = 0 := by
  rw [humpBedPcCoeff_def, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma pcEval_of_affine {P : ℕ} (hP : 1 ≤ P) {A : ℕ → ℝ}
    (hA : ∀ p, 2 ≤ p → p ≤ P → A p = 0) (ξ : ℝ) : pcEval P A ξ = A 0 + A 1 * ξ := by
  rw [pcEval_def]
  have hsplit : Finset.range (P + 1) = insert 0 (insert 1 (Finset.Icc 2 P)) := by
    ext p; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    eval_pcBasis_zero, eval_pcBasis_one, mul_one,
    Finset.sum_eq_zero (fun p hp ↦ by rw [Finset.mem_Icc] at hp; rw [hA p hp.1 hp.2, zero_mul]),
    add_zero]

/-- Pointwise Wiener–Hermite representation of `humpBed` for $P \ge 1$ and $\sigma_r \ge 0$. -/
theorem pcEval_humpBedPcCoeff {P : ℕ} (hP : 1 ≤ P) {σr : ℝ} (hσ : 0 ≤ σr) (lam rMean x ξ : ℝ) :
    pcEval P (humpBedPcCoeff lam rMean σr x) ξ = humpBed lam x (gaussianAmplitude rMean σr ξ) := by
  rw [pcEval_of_affine hP (fun p hp _ ↦ humpBedPcCoeff_of_two_le hp lam rMean σr x),
    humpBedPcCoeff_zero, humpBedPcCoeff_one, bedStdDev_of_nonneg hσ, humpBed_def, humpBed_def,
    gaussianAmplitude_def]; ring

/-- Exact recovery of `humpBedPcCoeff` via stochastic Galerkin projection at every mode
$p \in \mathbb{N}$ when $\sigma_r \ge 0$. -/
theorem galerkinProj_humpBed_eq_humpBedPcCoeff {σr : ℝ} (hσ : 0 ≤ σr) (lam rMean x : ℝ) (p : ℕ) :
    galerkinProj (fun ξ ↦ humpBed lam x (gaussianAmplitude rMean σr ξ)) p =
      humpBedPcCoeff lam rMean σr x p := by
  rw [show (fun ξ ↦ humpBed lam x (gaussianAmplitude rMean σr ξ)) =
      pcEval (max p 1) (humpBedPcCoeff lam rMean σr x) from
        funext (fun ξ ↦ (pcEval_humpBedPcCoeff (le_max_right p 1) hσ lam rMean x ξ).symm),
    galerkinProj_pcEval (le_max_left p 1)]

/-- First moment of the chaos expansion `humpBedPcCoeff` equals the mean hump profile. -/
theorem pcMoment_one_humpBedPcCoeff (P : ℕ) (lam rMean σr x : ℝ) :
    pcMoment 1 (pcEval P (humpBedPcCoeff lam rMean σr x)) = humpBed lam x rMean := by simp

private lemma pcMoment_two_of_affine {P : ℕ} (hP : 1 ≤ P) {A : ℕ → ℝ}
    (hA : ∀ p, 2 ≤ p → p ≤ P → A p = 0) : pcMoment 2 (pcEval P A) = A 1 ^ 2 := by
  rw [pcMoment_two_pcEval]
  have hsplit : Finset.Icc 1 P = insert 1 (Finset.Icc 2 P) := by
    ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), pcNormSq_eq_factorial 1, Nat.factorial_one, Nat.cast_one,
    mul_one, Finset.sum_eq_zero (fun p hp ↦ by
      rw [Finset.mem_Icc] at hp; rw [hA p hp.1 hp.2, sq, zero_mul, zero_mul]), add_zero]

/-- Second central moment (variance) of `humpBedPcCoeff` equals $\sigma_z(x)^2$ for $P \ge 1$. -/
theorem pcMoment_two_humpBedPcCoeff {P : ℕ} (hP : 1 ≤ P) (lam rMean σr x : ℝ) :
    pcMoment 2 (pcEval P (humpBedPcCoeff lam rMean σr x)) = bedStdDev lam σr x ^ 2 := by
  rw [pcMoment_two_of_affine hP (fun p hp _ ↦ humpBedPcCoeff_of_two_le hp lam rMean σr x),
    humpBedPcCoeff_one]

/-- Every odd central moment of order $2k + 3 \ge 3$ vanishes for an affine Wiener–Hermite
expansion ($A_p = 0$ for $2 \le p \le P$). -/
theorem pcMoment_odd_of_affine {P : ℕ} (hP : 1 ≤ P) {A : ℕ → ℝ}
    (hA : ∀ p, 2 ≤ p → p ≤ P → A p = 0) (k : ℕ) : pcMoment (2 * k + 3) (pcEval P A) = 0 := by
  rw [pcMoment_of_ne_one (by omega : 2 * k + 3 ≠ 1), ensembleAvg_pcEval]
  have hfun : (fun ξ ↦ (pcEval P A ξ - A 0) ^ (2 * k + 3)) =
      fun ξ ↦ A 1 ^ (2 * k + 3) * ξ ^ (2 * (k + 1) + 1) := funext fun ξ ↦ by
    rw [pcEval_of_affine hP hA ξ, add_sub_cancel_left, mul_pow,
      show 2 * k + 3 = 2 * (k + 1) + 1 by omega]
  have hodd := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 (k + 1)
  simp only [ProbabilityTheory.centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq,
    ProbabilityTheory.integral_id_gaussianReal, sub_zero] at hodd
  rw [hfun, ensembleAvg_const_mul, ensembleAvg_def, hodd, mul_zero]

/-- Closed-form double-factorial formula for every even central moment $2(k + 1) \ge 2$ of an
affine Wiener–Hermite expansion: $\mu_{2(k+1)}[A] = (2k + 1)!!\,A_1^{2(k+1)}$. -/
theorem pcMoment_even_of_affine {P : ℕ} (hP : 1 ≤ P) {A : ℕ → ℝ}
    (hA : ∀ p, 2 ≤ p → p ≤ P → A p = 0) (k : ℕ) :
    pcMoment (2 * (k + 1)) (pcEval P A) = ((2 * k + 1)‼ : ℝ) * A 1 ^ (2 * (k + 1)) := by
  rw [pcMoment_of_ne_one (by omega : 2 * (k + 1) ≠ 1), ensembleAvg_pcEval]
  have hfun : (fun ξ ↦ (pcEval P A ξ - A 0) ^ (2 * (k + 1))) =
      fun ξ ↦ A 1 ^ (2 * (k + 1)) * (ξ - 0) ^ (2 * (k + 1)) := funext fun ξ ↦ by
    rw [pcEval_of_affine hP hA ξ, add_sub_cancel_left, sub_zero, mul_pow]
  rw [hfun, ensembleAvg_const_mul, ensembleAvg_def,
    TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 (k + 1)]
  simp only [NNReal.coe_one, one_pow, one_mul, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; ring

/-- Fourth central moment of an affine Wiener–Hermite expansion: $\mu_4[A] = 3 A_1^4$. -/
theorem pcMoment_four_of_affine {P : ℕ} (hP : 1 ≤ P) {A : ℕ → ℝ}
    (hA : ∀ p, 2 ≤ p → p ≤ P → A p = 0) : pcMoment 4 (pcEval P A) = 3 * A 1 ^ 4 := by
  have h := pcMoment_even_of_affine hP hA 1
  have hdf : ((2 * 1 + 1)‼ : ℝ) = 3 := by norm_num [Nat.doubleFactorial]
  simpa only [Nat.reduceAdd, Nat.reduceMul, hdf] using h

/-- Vanishing fourth cumulant (unnormalized excess kurtosis $\mu_4[A] - 3 \mu_2[A]^2 = 0$) of an
affine Wiener–Hermite expansion. -/
theorem excessKurtosis_of_affine {P : ℕ} (hP : 1 ≤ P) {A : ℕ → ℝ}
    (hA : ∀ p, 2 ≤ p → p ≤ P → A p = 0) :
    pcMoment 4 (pcEval P A) - 3 * pcMoment 2 (pcEval P A) ^ 2 = 0 := by
  rw [pcMoment_four_of_affine hP hA, pcMoment_two_of_affine hP hA]; ring

/-- On the Test 1/2 parameters ($\lambda = 10$, $\bar{r} = 3/5$, $\sigma_r = 3/10$, $P \ge 1$), the
fourth central moment of `humpBedPcCoeff` equals $3 \sigma_z(x)^4$ and is strictly positive at
every $x \in \mathbb{R}$, showing that $\mu_4[z(x)] \ne 0$ (`experiments.tex`, line 68). -/
theorem counterexample_humpBed_fourth_moment_pos {P : ℕ} (hP : 1 ≤ P) (x : ℝ) :
    pcMoment 4 (pcEval P (humpBedPcCoeff 10 (3 / 5) (3 / 10) x)) =
        3 * bedStdDev 10 (3 / 10) x ^ 4 ∧
      0 < pcMoment 4 (pcEval P (humpBedPcCoeff 10 (3 / 5) (3 / 10) x)) := by
  have h4 : pcMoment 4 (pcEval P (humpBedPcCoeff 10 (3 / 5) (3 / 10) x)) =
      3 * bedStdDev 10 (3 / 10) x ^ 4 := by
    rw [pcMoment_four_of_affine hP (fun p hp _ ↦ humpBedPcCoeff_of_two_le hp 10 (3 / 5) (3 / 10) x),
      humpBedPcCoeff_one]
  have hpos := bedStdDev_pos (by norm_num : (3 / 10 : ℝ) ≠ 0) 10 x
  exact ⟨h4, h4 ▸ by positivity⟩

/-- Explicit crest value at $x = 0$ on the Test 1/2 parameters:
$\mu_4[z(0)] = 243 / 10000 \ne 0$ for every $P \ge 1$. -/
theorem counterexample_humpBed_fourth_moment_at_zero {P : ℕ} (hP : 1 ≤ P) :
    pcMoment 4 (pcEval P (humpBedPcCoeff 10 (3 / 5) (3 / 10) 0)) = 243 / 10000 := by
  rw [(counterexample_humpBed_fourth_moment_pos hP 0).1, bedStdDev_zero_x]; norm_num

/-! ### 4. Composite Test 1 Bed with Rectangular Obstacle and Initial Lake-at-Rest Depth Modes -/

/-- Deterministic rectangular obstacle $\breve{z}(x)$ from `lakeAtRest.tex` (lines 14–17), equal to
$\bar{r}$ on $(30, 40]$ and $0$ elsewhere. -/
noncomputable def rectBump (rMean x : ℝ) : ℝ := if 30 < x ∧ x ≤ 40 then rMean else 0

/-- Definitional characterization of `rectBump`. -/
theorem rectBump_def (rMean x : ℝ) : rectBump rMean x = if 30 < x ∧ x ≤ 40 then rMean else 0 := rfl

/-- Evaluation of `rectBump` inside the obstacle interval $(30, 40]$. -/
theorem rectBump_of_mem (rMean : ℝ) {x : ℝ} (hx : 30 < x ∧ x ≤ 40) : rectBump rMean x = rMean :=
  ite_eq_left hx

/-- Evaluation of `rectBump` outside the obstacle interval $(30, 40]$. -/
theorem rectBump_of_not_mem (rMean : ℝ) {x : ℝ} (hx : ¬(30 < x ∧ x ≤ 40)) : rectBump rMean x = 0 :=
  ite_eq_right hx

@[simp] theorem rectBump_zero_rMean (x : ℝ) : rectBump 0 x = 0 := by simp [rectBump_def]

@[simp] theorem rectBump_zero_x (rMean : ℝ) : rectBump rMean 0 = 0 :=
  rectBump_of_not_mem rMean (by norm_num)

/-- Nonnegativity of `rectBump rMean x` when $0 \le \bar{r}$. -/
theorem rectBump_nonneg {rMean : ℝ} (hr : 0 ≤ rMean) (x : ℝ) : 0 ≤ rectBump rMean x := by
  rw [rectBump_def]; split_ifs <;> linarith

/-- Composite Test 1 bed profile $z(x, r) = r\,\mathrm{sech}^2(\pi x / \lambda) + \breve{z}(x)$ from
`lakeAtRest.tex` (line 10). -/
noncomputable def test1Bed (lam rMean x r : ℝ) : ℝ := humpBed lam x r + rectBump rMean x

/-- Definitional characterization of `test1Bed`. -/
theorem test1Bed_def (lam rMean x r : ℝ) :
    test1Bed lam rMean x r = humpBed lam x r + rectBump rMean x := rfl

@[simp] theorem test1Bed_zero_x (lam rMean r : ℝ) : test1Bed lam rMean 0 r = r := by
  simp [test1Bed_def]

/-- Nonnegativity of `test1Bed` when both $\bar{r} \ge 0$ and $r \ge 0$. -/
theorem test1Bed_nonneg {lam rMean x r : ℝ} (hrMean : 0 ≤ rMean) (hr : 0 ≤ r) :
    0 ≤ test1Bed lam rMean x r :=
  add_nonneg (humpBed_nonneg hr) (rectBump_nonneg hrMean x)

/-- Polynomial Chaos expansion coefficients of the composite Test 1 bed profile. -/
noncomputable def test1BedPcCoeff (lam rMean σr x : ℝ) (p : ℕ) : ℝ :=
  if p = 0 then humpBed lam x rMean + rectBump rMean x else if p = 1 then bedStdDev lam σr x else 0

/-- Definitional characterization of `test1BedPcCoeff`. -/
theorem test1BedPcCoeff_def (lam rMean σr x : ℝ) (p : ℕ) :
    test1BedPcCoeff lam rMean σr x p =
      if p = 0 then humpBed lam x rMean + rectBump rMean x
      else if p = 1 then bedStdDev lam σr x else 0 := rfl

@[simp] theorem test1BedPcCoeff_zero (lam rMean σr x : ℝ) :
    test1BedPcCoeff lam rMean σr x 0 = humpBed lam x rMean + rectBump rMean x := rfl

@[simp] theorem test1BedPcCoeff_one (lam rMean σr x : ℝ) :
    test1BedPcCoeff lam rMean σr x 1 = bedStdDev lam σr x := rfl

@[simp] theorem test1BedPcCoeff_of_two_le {p : ℕ} (hp : 2 ≤ p) (lam rMean σr x : ℝ) :
    test1BedPcCoeff lam rMean σr x p = 0 := by
  rw [test1BedPcCoeff_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Pointwise Wiener–Hermite representation of `test1Bed` for $P \ge 1$ and $\sigma_r \ge 0$. -/
theorem pcEval_test1BedPcCoeff {P : ℕ} (hP : 1 ≤ P) {σr : ℝ} (hσ : 0 ≤ σr) (lam rMean x ξ : ℝ) :
    pcEval P (test1BedPcCoeff lam rMean σr x) ξ =
      test1Bed lam rMean x (gaussianAmplitude rMean σr ξ) := by
  rw [pcEval_of_affine hP (fun p hp _ ↦ test1BedPcCoeff_of_two_le hp lam rMean σr x),
    test1BedPcCoeff_zero, test1BedPcCoeff_one, bedStdDev_of_nonneg hσ, test1Bed_def, humpBed_def,
    humpBed_def, gaussianAmplitude_def]; ring

/-- First moment of `test1BedPcCoeff` equals the mean composite bed $\bar{z}(x) + \breve{z}(x)$. -/
theorem pcMoment_one_test1BedPcCoeff (P : ℕ) (lam rMean σr x : ℝ) :
    pcMoment 1 (pcEval P (test1BedPcCoeff lam rMean σr x)) =
      humpBed lam x rMean + rectBump rMean x := by simp

/-- Second central moment of `test1BedPcCoeff` equals $\sigma_z(x)^2$ for $P \ge 1$, confirming
that the deterministic obstacle `rectBump` leaves topographic variance unchanged. -/
theorem pcMoment_two_test1BedPcCoeff {P : ℕ} (hP : 1 ≤ P) (lam rMean σr x : ℝ) :
    pcMoment 2 (pcEval P (test1BedPcCoeff lam rMean σr x)) = bedStdDev lam σr x ^ 2 := by
  rw [pcMoment_two_of_affine hP (fun p hp _ ↦ test1BedPcCoeff_of_two_le hp lam rMean σr x),
    test1BedPcCoeff_one]

/-- For $\sigma_r \ne 0$ and $P \ge 1$, the composite Test 1 bed expansion admits a probability
density function with respect to Lebesgue measure at every spatial point $x \in \mathbb{R}$. -/
theorem hasPDF_test1BedPcCoeff {P : ℕ} (hP : 1 ≤ P) {σr : ℝ} (hσ : σr ≠ 0) (lam rMean x : ℝ) :
    HasPDF (pcEval P (test1BedPcCoeff lam rMean σr x)) (gaussianReal 0 1) volume :=
  hasPDF_pcEval ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hP⟩, by
    rw [test1BedPcCoeff_one]; exact (bedStdDev_pos hσ lam x).ne'⟩

/-- Polynomial Chaos coefficients of a deterministic spatially uniform free-surface elevation
$\eta_0$ (`experiments.tex`, lines 81–83). -/
def detSurfacePcCoeff (η₀ : ℝ) (p : ℕ) : ℝ := if p = 0 then η₀ else 0

/-- Definitional characterization of `detSurfacePcCoeff`. -/
theorem detSurfacePcCoeff_def (η₀ : ℝ) (p : ℕ) : detSurfacePcCoeff η₀ p = if p = 0 then η₀ else 0 :=
  rfl

@[simp] theorem detSurfacePcCoeff_zero (η₀ : ℝ) : detSurfacePcCoeff η₀ 0 = η₀ := rfl

@[simp] theorem detSurfacePcCoeff_of_pos {p : ℕ} (hp : 0 < p) (η₀ : ℝ) :
    detSurfacePcCoeff η₀ p = 0 := ite_eq_right hp.ne'

@[simp] theorem pcEval_detSurfacePcCoeff (P : ℕ) (η₀ ξ : ℝ) :
    pcEval P (detSurfacePcCoeff η₀) ξ = η₀ := by
  rw [pcEval_def, Finset.sum_eq_single 0
    (fun p _ hp0 ↦ by rw [detSurfacePcCoeff_of_pos (Nat.pos_of_ne_zero hp0), zero_mul])
    (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos P)) hnot),
    detSurfacePcCoeff_zero, eval_pcBasis_zero, mul_one]

/-- Initial lake-at-rest water depth chaos coefficients $h_{i,p}^{(0)} = \eta_{i,p}^{(0)} - z_{i,p}$
from `\eqref{eqn:h-eta-z}` (`experiments.tex`, lines 81–83). -/
def initLakeDepthPcCoeff (η₀ : ℝ) (zCoeff : ℕ → ℝ) (p : ℕ) : ℝ := detSurfacePcCoeff η₀ p - zCoeff p

/-- Definitional characterization of `initLakeDepthPcCoeff`. -/
theorem initLakeDepthPcCoeff_def (η₀ : ℝ) (zCoeff : ℕ → ℝ) (p : ℕ) :
    initLakeDepthPcCoeff η₀ zCoeff p = detSurfacePcCoeff η₀ p - zCoeff p := rfl

@[simp] theorem initLakeDepthPcCoeff_zero (η₀ : ℝ) (zCoeff : ℕ → ℝ) :
    initLakeDepthPcCoeff η₀ zCoeff 0 = η₀ - zCoeff 0 := rfl

@[simp] theorem initLakeDepthPcCoeff_of_pos {p : ℕ} (hp : 0 < p) (η₀ : ℝ) (zCoeff : ℕ → ℝ) :
    initLakeDepthPcCoeff η₀ zCoeff p = -zCoeff p := by
  rw [initLakeDepthPcCoeff_def, detSurfacePcCoeff_of_pos hp, zero_sub]

/-- Pointwise evaluation of `initLakeDepthPcCoeff` recovers the exact lake-at-rest depth relation
$h(\xi) = \eta_0 - z(\xi)$. -/
theorem pcEval_initLakeDepthPcCoeff (P : ℕ) (η₀ : ℝ) (zCoeff : ℕ → ℝ) (ξ : ℝ) :
    pcEval P (initLakeDepthPcCoeff η₀ zCoeff) ξ = η₀ - pcEval P zCoeff ξ := by
  rw [show initLakeDepthPcCoeff η₀ zCoeff = fun p ↦ detSurfacePcCoeff η₀ p - zCoeff p from rfl,
    pcEval_sub, pcEval_detSurfacePcCoeff]

end Papers.arxiv_1907_06421
