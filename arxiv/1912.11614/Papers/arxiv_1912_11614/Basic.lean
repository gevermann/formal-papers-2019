module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Belardinelli, "Generalized Fourier
   transform applied to fractional derivatives and Quantum Statistics Distributions",
   arXiv:1912.11614 (v1), https://arxiv.org/abs/1912.11614. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.Lizorkin
public import PaperLib.Analysis.Distribution.OneDimDistribution

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Foundations for One-Dimensional Generalized Fourier Transforms

This module establishes the foundational one-dimensional tempered distribution calculus used
throughout our formalization of Cyril Belardinelli, *Generalized Fourier transform applied to
fractional derivatives and Quantum Statistics Distributions* (`arXiv:1912.11614v1`), building
directly on `TemperedDistribution ℝ ℂ`, `TemperedDistribution.fourierPhysCLM ℝ ℂ`,
`TemperedDistribution.fourierPhysInvCLM ℝ ℂ`, `TemperedDistribution.heavisideReal`, and
`TemperedDistribution.delta`.

## Main declarations

* `Papers.arxiv_1912_11614.reflectSchwartzCLM`,
  `Papers.arxiv_1912_11614.reflectTemperedCLM`: reflection $x \mapsto -x$ on
  $\mathcal{S}(\mathbb{R}, \mathbb{C})$ and $\mathcal{S}'(\mathbb{R}, \mathbb{C})$, and
  Fourier-reflection commutation.
* `Papers.arxiv_1912_11614.fourierPhysCLM_derivCLM`,
  `Papers.arxiv_1912_11614.fourierPhysCLM_iterated_derivCLM`,
  `Papers.arxiv_1912_11614.fourierPhysCLM_smul_coord`,
  `Papers.arxiv_1912_11614.fourierPhysCLM_smul_coord_pow`: physics-normalized 1D Fourier
  differentiation and polynomial multiplication rules.
* `Papers.arxiv_1912_11614.heavisideNegReal`, `Papers.arxiv_1912_11614.sgnDist`,
  `Papers.arxiv_1912_11614.heavisideReal_add_heavisideNegReal`,
  `Papers.arxiv_1912_11614.heavisideReal_eq_half_add_half_sgnDist`: reflected Heaviside
  distribution $\Theta(-x)$ and signum tempered distribution $\mathrm{sgn}(x)$.
* `Papers.arxiv_1912_11614.pvOddTempered`, `Papers.arxiv_1912_11614.pvInvReal`,
  `Papers.arxiv_1912_11614.smul_coord_pvInvReal`: Cauchy principal value tempered distributions
  for odd functions with a simple pole at the origin, including $\mathrm{pv}(1/x)$, plus
  temperate-growth helpers `hasTemperateGrowth_coord_complex` and `hasTemperateGrowth_coord_pow`.

## Source correspondence

* `Generalized_Fourier_Fresnel.tex` (`arXiv:1912.11614v1`):
  * Eq. (1): physics-normalized Fourier transform `TemperedDistribution.fourierPhysCLM ℝ ℂ`.
  * Eq. (2): Heaviside unit step function `TemperedDistribution.heavisideReal`.
  * Eq. (4): `fourierPhysCLM_smul_coord_pow`.
  * Section II.A (unnumbered identity $\Theta(x) + \Theta(-x) = 1$):
    `heavisideReal_add_heavisideNegReal`.
  * Eq. (10): `heavisideReal_eq_half_add_half_sgnDist`.
  * Eqs. (6), (9), (11), (12), (27), (28), (29): `pvOddTempered` and `pvInvReal`.

## Formalization notes

* In Eqs. (4) and (5), the $n$-th derivative operator is typeset as $\frac{d^k}{dk^n}$ rather than
  $\frac{d^n}{dk^n}$; `fourierPhysCLM_smul_coord_pow` formalizes the intended $n$-th derivative
  `(derivCLM ℂ)^[n]`.
-/

public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff NNReal Real RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_1912_11614

/-! ### Helper properties of coordinate functions -/

lemma hasTemperateGrowth_coord_complex :
    (fun x : ℝ ↦ (x : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp
    (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth

lemma hasTemperateGrowth_coord_pow (n : ℕ) :
    (fun x : ℝ ↦ (x : ℂ) ^ n).HasTemperateGrowth :=
  hasTemperateGrowth_coord_complex.pow n

/-! ### Reflection on `𝓢(ℝ, ℂ)` and `𝓢'(ℝ, ℂ)` -/

/-- Continuous `ℂ`-linear reflection `(reflectSchwartzCLM φ) x = φ (-x)` on `𝓢(ℝ, ℂ)`. -/
def reflectSchwartzCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)

/-- Definitional unfolding of `reflectSchwartzCLM`. -/
theorem reflectSchwartzCLM_def :
    reflectSchwartzCLM =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) := by rfl

@[simp, grind =]
theorem reflectSchwartzCLM_apply (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    reflectSchwartzCLM φ x = φ (-x) := by rfl

@[simp]
theorem reflectSchwartzCLM_reflectSchwartzCLM (φ : 𝓢(ℝ, ℂ)) :
    reflectSchwartzCLM (reflectSchwartzCLM φ) = φ := by
  ext x; simp

/-- `SchwartzMap.fourierPhysCLM` commutes with reflection `reflectSchwartzCLM`. -/
theorem fourierPhysCLM_reflectSchwartzCLM (φ : 𝓢(ℝ, ℂ)) :
    SchwartzMap.fourierPhysCLM ℝ ℂ (reflectSchwartzCLM φ) =
      reflectSchwartzCLM (SchwartzMap.fourierPhysCLM ℝ ℂ φ) := by
  ext k
  rw [SchwartzMap.fourierPhysCLM_apply_eq_integral, reflectSchwartzCLM_apply,
    SchwartzMap.fourierPhysCLM_apply_eq_integral]
  simp only [reflectSchwartzCLM_apply]
  rw [← integral_neg_eq_self (fun x : ℝ ↦ Complex.exp (-Complex.I * ⟪x, k⟫) • φ (-x)) volume]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

/-- `SchwartzMap.derivCLM` anticommutes with `reflectSchwartzCLM`. -/
theorem derivCLM_reflectSchwartzCLM (φ : 𝓢(ℝ, ℂ)) :
    SchwartzMap.derivCLM ℂ ℂ (reflectSchwartzCLM φ) =
      -reflectSchwartzCLM (SchwartzMap.derivCLM ℂ ℂ φ) := by
  ext x
  have h1 : (SchwartzMap.derivCLM ℂ ℂ (reflectSchwartzCLM φ) : ℝ → ℂ) =
      deriv ((φ : ℝ → ℂ) ∘ fun t : ℝ ↦ -t) := rfl
  have h2 : (SchwartzMap.derivCLM ℂ ℂ φ : ℝ → ℂ) = deriv (φ : ℝ → ℂ) := rfl
  rw [h1, neg_apply, reflectSchwartzCLM_apply, h2]
  have hd := (φ.hasDerivAt (-x)).scomp x (hasDerivAt_neg x)
  simpa using hd.deriv

/-- Continuous `ℂ`-linear reflection `u ↦ (φ ↦ u (reflectSchwartzCLM φ))` on `𝓢'(ℝ, ℂ)`. -/
def reflectTemperedCLM : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ reflectSchwartzCLM

/-- Definitional unfolding of `reflectTemperedCLM`. -/
theorem reflectTemperedCLM_def :
    reflectTemperedCLM = PointwiseConvergenceCLM.precomp ℂ reflectSchwartzCLM := by rfl

@[simp, grind =]
theorem reflectTemperedCLM_apply (u : 𝓢'(ℝ, ℂ)) (φ : 𝓢(ℝ, ℂ)) :
    reflectTemperedCLM u φ = u (reflectSchwartzCLM φ) := by rfl

@[simp]
theorem reflectTemperedCLM_reflectTemperedCLM (u : 𝓢'(ℝ, ℂ)) :
    reflectTemperedCLM (reflectTemperedCLM u) = u := by
  ext φ; simp

/-- `TemperedDistribution.fourierPhysCLM` commutes with reflection `reflectTemperedCLM`. -/
theorem fourierPhysCLM_reflectTemperedCLM (u : 𝓢'(ℝ, ℂ)) :
    TemperedDistribution.fourierPhysCLM ℝ ℂ (reflectTemperedCLM u) =
      reflectTemperedCLM (TemperedDistribution.fourierPhysCLM ℝ ℂ u) := by
  ext φ
  rw [TemperedDistribution.fourierPhysCLM_apply, reflectTemperedCLM_apply,
    reflectTemperedCLM_apply, TemperedDistribution.fourierPhysCLM_apply,
    fourierPhysCLM_reflectSchwartzCLM]

/-- Applying `TemperedDistribution.fourierPhysCLM ℝ ℂ` twice yields `2π` times reflection. -/
theorem fourierPhysCLM_fourierPhysCLM (u : 𝓢'(ℝ, ℂ)) :
    TemperedDistribution.fourierPhysCLM ℝ ℂ (TemperedDistribution.fourierPhysCLM ℝ ℂ u) =
      (2 * Real.pi : ℂ) • reflectTemperedCLM u := by
  ext φ
  rw [TemperedDistribution.fourierPhysCLM_apply, TemperedDistribution.fourierPhysCLM_apply,
    smul_apply, reflectTemperedCLM_apply, smul_eq_mul]
  have h := SchwartzMap.fourierPhysCLM_fourierPhysCLM_apply ℝ ℂ φ
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have hfun : SchwartzMap.fourierPhysCLM ℝ ℂ (SchwartzMap.fourierPhysCLM ℝ ℂ φ) =
      (2 * Real.pi : ℂ) • reflectSchwartzCLM φ := by
    ext x
    rw [h x, hfin, pow_one, smul_apply, reflectSchwartzCLM_apply, Complex.real_smul,
      smul_eq_mul]
    push_cast; ring
  rw [hfun, map_smul, smul_eq_mul]

/-- `TemperedDistribution.derivCLM` anticommutes with `reflectTemperedCLM`. -/
theorem derivCLM_reflectTemperedCLM (u : 𝓢'(ℝ, ℂ)) :
    TemperedDistribution.derivCLM ℂ (reflectTemperedCLM u) =
      -reflectTemperedCLM (TemperedDistribution.derivCLM ℂ u) := by
  ext φ
  rw [TemperedDistribution.derivCLM_apply_apply, reflectTemperedCLM_apply,
    neg_apply, reflectTemperedCLM_apply, TemperedDistribution.derivCLM_apply_apply,
    derivCLM_reflectSchwartzCLM, map_neg, map_neg, neg_neg]

/-! ### Physics-normalized 1D Fourier calculus for derivatives and monomials -/

private lemma schwartz_derivCLM_eq_lineDerivOp (φ : 𝓢(ℝ, ℂ)) :
    SchwartzMap.derivCLM ℂ ℂ φ = ∂_{(1 : ℝ)} φ := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]; rfl

/-- Derivative of `SchwartzMap.fourierPhysCLM`:
`(fourierPhysCLM ℝ ℂ φ)'(k) = fourierPhysCLM ℝ ℂ (x ↦ -I * x * φ x) k`. -/
theorem derivCLM_schwartz_fourierPhysCLM (φ : 𝓢(ℝ, ℂ)) :
    SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.fourierPhysCLM ℝ ℂ φ) =
      SchwartzMap.fourierPhysCLM ℝ ℂ
        (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ -Complex.I * (x : ℂ)) φ) := by
  have htg : (fun x : ℝ ↦ -Complex.I * (x : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (-Complex.I)).mul hasTemperateGrowth_coord_complex
  ext k
  have hd1 : HasDerivAt (FourierTransform.fourier φ : ℝ → ℂ)
      ((∂_{(1 : ℝ)} (FourierTransform.fourier φ)) ((2 * Real.pi)⁻¹ • k))
      ((2 * Real.pi)⁻¹ • k) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
    exact (FourierTransform.fourier φ).hasDerivAt _
  have hd2 : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi)⁻¹ • t) (2 * Real.pi)⁻¹ k := by
    simpa [smul_eq_mul] using (hasDerivAt_id k).const_mul (2 * Real.pi)⁻¹
  have hlhs : (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.fourierPhysCLM ℝ ℂ φ) : ℝ → ℂ) k =
      ((∂_{(1 : ℝ)} (FourierTransform.fourier φ)) ((2 * Real.pi)⁻¹ • k)) *
        ((2 * Real.pi)⁻¹ : ℂ) := by
    change deriv ((FourierTransform.fourier φ : ℝ → ℂ) ∘ fun t : ℝ ↦ (2 * Real.pi)⁻¹ • t) k = _
    have hcomp := (hd1.scomp k hd2).deriv
    exact hcomp.trans (by rw [Complex.real_smul, mul_comm]; push_cast; rfl)
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hscalar : (-(2 * ↑Real.pi * Complex.I)) * (2 * (Real.pi : ℂ))⁻¹ = -Complex.I := by
    field_simp [hpi]
  rw [hlhs, SchwartzMap.lineDerivOp_fourier_eq, SchwartzMap.fourierPhysCLM_apply,
    FourierTransform.fourier_smul, smul_apply, smul_eq_mul,
    mul_right_comm _ _ (2 * (Real.pi : ℂ))⁻¹, hscalar, ← smul_eq_mul,
    ← smul_apply, ← FourierTransform.fourier_smul]
  congr 2
  ext x
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),
    SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [Complex.real_smul]
  push_cast
  ring

/-- Fourier transform of derivative on `𝓢(ℝ, ℂ)`:
`fourierPhysCLM ℝ ℂ (φ') k = I * k * fourierPhysCLM ℝ ℂ φ k`. -/
theorem schwartz_fourierPhysCLM_derivCLM (φ : 𝓢(ℝ, ℂ)) :
    SchwartzMap.fourierPhysCLM ℝ ℂ (SchwartzMap.derivCLM ℂ ℂ φ) =
      SchwartzMap.smulLeftCLM ℂ (fun k : ℝ ↦ Complex.I * (k : ℂ))
        (SchwartzMap.fourierPhysCLM ℝ ℂ φ) := by
  have htg : (fun k : ℝ ↦ Complex.I * (k : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const Complex.I).mul hasTemperateGrowth_coord_complex
  ext k
  rw [schwartz_derivCLM_eq_lineDerivOp, SchwartzMap.fourierPhysCLM_apply,
    SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),
    SchwartzMap.smulLeftCLM_apply_apply htg, SchwartzMap.fourierPhysCLM_apply,
    Complex.real_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  field_simp [hpi]

/-- Physics-normalized Fourier transform of the distributional derivative:
`fourierPhysCLM ℝ ℂ (derivCLM ℂ u) = smulLeftCLM ℂ (fun k ↦ I * k) (fourierPhysCLM ℝ ℂ u)`. -/
theorem fourierPhysCLM_derivCLM (u : 𝓢'(ℝ, ℂ)) :
    TemperedDistribution.fourierPhysCLM ℝ ℂ (TemperedDistribution.derivCLM ℂ u) =
      TemperedDistribution.smulLeftCLM ℂ (fun k : ℝ ↦ Complex.I * (k : ℂ))
        (TemperedDistribution.fourierPhysCLM ℝ ℂ u) := by
  have htg : (fun k : ℝ ↦ Complex.I * (k : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const Complex.I).mul hasTemperateGrowth_coord_complex
  have htg' : (fun x : ℝ ↦ -Complex.I * (x : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (-Complex.I)).mul hasTemperateGrowth_coord_complex
  ext φ
  rw [TemperedDistribution.fourierPhysCLM_apply, TemperedDistribution.derivCLM_apply_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.fourierPhysCLM_apply,
    derivCLM_schwartz_fourierPhysCLM]
  congr 1
  ext y
  change (-(SchwartzMap.fourierPhysCLM ℝ ℂ
      (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ -Complex.I * (x : ℂ)) φ))) y = _
  rw [← map_neg]
  congr 2
  ext z
  rw [neg_apply, SchwartzMap.smulLeftCLM_apply_apply htg',
    SchwartzMap.smulLeftCLM_apply_apply htg]
  ring

/-- Physics-normalized Fourier transform of the `n`-th distributional derivative:
`fourierPhysCLM ℝ ℂ ((derivCLM ℂ)^[n] u) =
  smulLeftCLM ℂ (fun k ↦ (I * k) ^ n) (fourierPhysCLM ℝ ℂ u)`. -/
theorem fourierPhysCLM_iterated_derivCLM (n : ℕ) (u : 𝓢'(ℝ, ℂ)) :
    TemperedDistribution.fourierPhysCLM ℝ ℂ ((TemperedDistribution.derivCLM ℂ)^[n] u) =
      TemperedDistribution.smulLeftCLM ℂ (fun k : ℝ ↦ (Complex.I * (k : ℂ)) ^ n)
        (TemperedDistribution.fourierPhysCLM ℝ ℂ u) := by
  induction n generalizing u with
  | zero =>
    have h1 : (fun k : ℝ ↦ (Complex.I * (k : ℂ)) ^ 0) = fun _ ↦ (1 : ℂ) :=
      funext fun _ ↦ pow_zero _
    rw [Function.iterate_zero_apply, h1, TemperedDistribution.smulLeftCLM_const (F := ℂ) (1 : ℂ),
      one_smul]
  | succ n ih =>
    rw [Function.iterate_succ_apply', fourierPhysCLM_derivCLM, ih]
    have htg1 : (fun k : ℝ ↦ Complex.I * (k : ℂ)).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const Complex.I).mul hasTemperateGrowth_coord_complex
    have htg2 : (fun k : ℝ ↦ (Complex.I * (k : ℂ)) ^ n).HasTemperateGrowth := htg1.pow n
    rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply htg2 htg1]
    congr 1

/-- Coordinate multiplication under the physics-normalized Fourier transform:
`fourierPhysCLM ℝ ℂ (x • u) = I • derivCLM ℂ (fourierPhysCLM ℝ ℂ u)`. -/
theorem fourierPhysCLM_smul_coord (u : 𝓢'(ℝ, ℂ)) :
    TemperedDistribution.fourierPhysCLM ℝ ℂ
        (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) u) =
      Complex.I • TemperedDistribution.derivCLM ℂ (TemperedDistribution.fourierPhysCLM ℝ ℂ u) := by
  have htg : (fun k : ℝ ↦ Complex.I * (k : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const Complex.I).mul hasTemperateGrowth_coord_complex
  ext φ
  rw [TemperedDistribution.fourierPhysCLM_apply, TemperedDistribution.smulLeftCLM_apply_apply,
    smul_apply, TemperedDistribution.derivCLM_apply_apply,
    TemperedDistribution.fourierPhysCLM_apply, map_neg, schwartz_fourierPhysCLM_derivCLM,
    smul_eq_mul, map_neg, mul_neg, ← neg_mul, ← smul_eq_mul, ← map_smul]
  congr 1
  ext x
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg,
    SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_coord_complex, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  calc (x : ℂ) * (SchwartzMap.fourierPhysCLM ℝ ℂ φ) x
      = -(Complex.I * Complex.I) * (x : ℂ) * (SchwartzMap.fourierPhysCLM ℝ ℂ φ) x := by
          rw [Complex.I_mul_I]; ring
    _ = -Complex.I * (Complex.I * (x : ℂ) * (SchwartzMap.fourierPhysCLM ℝ ℂ φ) x) := by ring

/-- Monomial multiplication under the physics-normalized Fourier transform (Eq. (4)):
`fourierPhysCLM ℝ ℂ (x ^ n • u) = I ^ n • ((derivCLM ℂ)^[n] (fourierPhysCLM ℝ ℂ u))`. -/
theorem fourierPhysCLM_smul_coord_pow (n : ℕ) (u : 𝓢'(ℝ, ℂ)) :
    TemperedDistribution.fourierPhysCLM ℝ ℂ
        (TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ n) u) =
      Complex.I ^ n •
        ((TemperedDistribution.derivCLM ℂ)^[n] (TemperedDistribution.fourierPhysCLM ℝ ℂ u)) := by
  induction n generalizing u with
  | zero =>
    have h1 : (fun x : ℝ ↦ (x : ℂ) ^ 0) = fun _ ↦ (1 : ℂ) := funext fun _ ↦ pow_zero _
    rw [h1, TemperedDistribution.smulLeftCLM_const (F := ℂ) (1 : ℂ), one_smul, pow_zero,
      one_smul, Function.iterate_zero_apply]
  | succ n ih =>
    have hpow : (fun x : ℝ ↦ (x : ℂ) ^ (n + 1)) =
        (fun x : ℝ ↦ (x : ℂ)) * (fun x : ℝ ↦ (x : ℂ) ^ n) :=
      funext fun x ↦ pow_succ' (x : ℂ) n
    rw [hpow, ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
      hasTemperateGrowth_coord_complex (hasTemperateGrowth_coord_pow n),
      ih, fourierPhysCLM_smul_coord]
    have hiter : ∀ k : ℕ, ((TemperedDistribution.derivCLM ℂ)^[k])
        (Complex.I • TemperedDistribution.derivCLM ℂ (TemperedDistribution.fourierPhysCLM ℝ ℂ u)) =
        Complex.I • ((TemperedDistribution.derivCLM ℂ)^[k])
          (TemperedDistribution.derivCLM ℂ (TemperedDistribution.fourierPhysCLM ℝ ℂ u)) := by
      intro k
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm, map_smul]
    rw [hiter n, smul_smul, ← pow_succ, Function.iterate_succ_apply]

/-- Physics-normalized Fourier transform of the constant distribution `1`:
`fourierPhysCLM ℝ ℂ volume.toTemperedDistribution = (2 * π) • delta 0`. -/
theorem fourierPhysCLM_volume :
    TemperedDistribution.fourierPhysCLM ℝ ℂ MeasureTheory.volume.toTemperedDistribution =
      (2 * Real.pi : ℂ) • TemperedDistribution.delta (0 : ℝ) := by
  have h := congrArg (TemperedDistribution.fourierPhysCLM ℝ ℂ)
    (TemperedDistribution.fourierPhysCLM_delta_zero ℝ)
  rw [fourierPhysCLM_fourierPhysCLM] at h
  have hrefl : reflectTemperedCLM (TemperedDistribution.delta (0 : ℝ)) =
      TemperedDistribution.delta (0 : ℝ) := by
    ext φ; simp
  rw [hrefl] at h
  exact h.symm

/-- Physics-normalized Fourier transform of `delta a`:
`fourierPhysCLM ℝ ℂ (delta a) φ = ∫ k, exp (-I * a * k) * φ k`. -/
theorem fourierPhysCLM_delta_apply (a : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    TemperedDistribution.fourierPhysCLM ℝ ℂ (TemperedDistribution.delta a) φ =
      ∫ k : ℝ, Complex.exp (-Complex.I * (a : ℂ) * (k : ℂ)) * φ k := by
  rw [TemperedDistribution.fourierPhysCLM_apply, TemperedDistribution.delta_apply,
    SchwartzMap.fourierPhysCLM_apply_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
  simp [smul_eq_mul, mul_assoc]

/-- Physics-normalized inverse Fourier transform of `delta a`:
`fourierPhysInvCLM ℝ ℂ (delta a) φ = (2 * π)⁻¹ * ∫ x, exp (I * a * x) * φ x`. -/
theorem fourierPhysInvCLM_delta_apply (a : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    TemperedDistribution.fourierPhysInvCLM ℝ ℂ (TemperedDistribution.delta a) φ =
      (2 * Real.pi : ℂ)⁻¹ * ∫ x : ℝ, Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) * φ x := by
  rw [TemperedDistribution.fourierPhysInvCLM_apply, TemperedDistribution.delta_apply,
    SchwartzMap.fourierPhysInvCLM_apply_eq_integral, Module.finrank_self, pow_one,
    Complex.real_smul]
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  push_cast
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm, mul_left_comm]

/-! ### Reflected Heaviside distribution `Θ(-x)` and signum distribution `sgn(x)` -/

/-- The reflected Heaviside tempered distribution `Θ(-x)` on `ℝ`, acting by
`φ ↦ ∫ t in Set.Iio 0, φ t`. -/
def heavisideNegReal : 𝓢'(ℝ, ℂ) :=
  reflectTemperedCLM TemperedDistribution.heavisideReal

/-- Definitional unfolding of `heavisideNegReal`. -/
theorem heavisideNegReal_def :
    heavisideNegReal = reflectTemperedCLM TemperedDistribution.heavisideReal := by rfl

@[simp, grind =]
theorem heavisideNegReal_apply (φ : 𝓢(ℝ, ℂ)) :
    heavisideNegReal φ = ∫ t in Set.Iio (0 : ℝ), φ t := by
  rw [heavisideNegReal_def, reflectTemperedCLM_apply, TemperedDistribution.heavisideReal_apply,
    ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio,
    ← integral_neg_eq_self (fun t : ℝ ↦ (Set.Iio (0 : ℝ)).indicator (φ : ℝ → ℂ) t) volume]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : 0 < t
  · have ht' : -t < 0 := neg_lt_zero.mpr ht
    simp [ht, ht']
  · have ht' : ¬ (-t < 0) := by linarith
    simp [ht, ht']

/-- Decomposition `Θ(x) + Θ(-x) = 1` in `𝓢'(ℝ, ℂ)` (Section II.A). -/
theorem heavisideReal_add_heavisideNegReal :
    TemperedDistribution.heavisideReal + heavisideNegReal =
      MeasureTheory.volume.toTemperedDistribution := by
  ext φ
  rw [add_apply, TemperedDistribution.heavisideReal_apply, heavisideNegReal_apply,
    Measure.toTemperedDistribution_apply (volume : Measure ℝ) φ]
  have h1 : ∫ t in Set.Iic (0 : ℝ), φ t = ∫ t in Set.Iio (0 : ℝ), φ t :=
    integral_Iic_eq_integral_Iio
  rw [← h1, add_comm]
  exact (setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
    φ.integrable.integrableOn φ.integrable.integrableOn).symm.trans
    (by rw [Set.Iic_union_Ioi, setIntegral_univ])

/-- The signum tempered distribution `sgn(x) = 2 Θ(x) - 1` on `ℝ`. -/
def sgnDist : 𝓢'(ℝ, ℂ) :=
  (2 : ℂ) • TemperedDistribution.heavisideReal - MeasureTheory.volume.toTemperedDistribution

/-- Definitional unfolding of `sgnDist`. -/
theorem sgnDist_def :
    sgnDist =
      (2 : ℂ) • TemperedDistribution.heavisideReal -
        MeasureTheory.volume.toTemperedDistribution := by rfl

@[simp, grind =]
theorem sgnDist_apply (φ : 𝓢(ℝ, ℂ)) :
    sgnDist φ = (∫ t in Set.Ioi (0 : ℝ), φ t) - ∫ t in Set.Iio (0 : ℝ), φ t := by
  rw [sgnDist_def, sub_apply, smul_apply, TemperedDistribution.heavisideReal_apply,
    ← heavisideReal_add_heavisideNegReal, add_apply, TemperedDistribution.heavisideReal_apply,
    heavisideNegReal_apply, smul_eq_mul]
  ring

/-- Identity `Θ(x) = 1/2 + 1/2 sgn(x)` in `𝓢'(ℝ, ℂ)` (Eq. (10)). -/
theorem heavisideReal_eq_half_add_half_sgnDist :
    TemperedDistribution.heavisideReal =
      ((1 / 2 : ℂ)) • MeasureTheory.volume.toTemperedDistribution +
        ((1 / 2 : ℂ)) • sgnDist := by
  rw [sgnDist_def]
  ext φ
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

/-- `sgnDist` is odd under reflection: `reflectTemperedCLM sgnDist = -sgnDist`. -/
theorem reflectTemperedCLM_sgnDist :
    reflectTemperedCLM sgnDist = -sgnDist := by
  rw [sgnDist_def, map_sub, map_smul]
  have hrefl_vol : reflectTemperedCLM MeasureTheory.volume.toTemperedDistribution =
      MeasureTheory.volume.toTemperedDistribution := by
    ext φ
    rw [reflectTemperedCLM_apply,
      Measure.toTemperedDistribution_apply (volume : Measure ℝ) (reflectSchwartzCLM φ),
      Measure.toTemperedDistribution_apply (volume : Measure ℝ) φ]
    simpa only [reflectSchwartzCLM_apply] using integral_neg_eq_self (φ : ℝ → ℂ) volume
  rw [hrefl_vol, ← heavisideNegReal_def]
  have hneg : heavisideNegReal =
      MeasureTheory.volume.toTemperedDistribution - TemperedDistribution.heavisideReal :=
    eq_sub_of_add_eq' heavisideReal_add_heavisideNegReal
  rw [hneg]
  ext φ
  simp only [neg_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

/-! ### Cauchy principal value tempered distributions for odd functions -/

private lemma abs_sub_neg_le_two_mul_seminorm (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ‖φ x - φ (-x)‖ ≤ 2 * |x| * SchwartzMap.seminorm ℝ 0 1 φ := by
  have hdiff : ∀ t : ℝ, HasDerivAt (φ : ℝ → ℂ) (fderiv ℝ (φ : ℝ → ℂ) t 1) t :=
    fun t ↦ (φ.differentiableAt (x := t)).hasDerivAt
  have hbound : ∀ t : ℝ, ‖fderiv ℝ (φ : ℝ → ℂ) t 1‖ ≤ SchwartzMap.seminorm ℝ 0 1 φ := fun t ↦ by
    have h1 := φ.le_seminorm ℝ 0 1 t
    rw [pow_zero, one_mul, norm_iteratedFDeriv_one] at h1
    calc ‖fderiv ℝ (φ : ℝ → ℂ) t 1‖
        ≤ ‖fderiv ℝ (φ : ℝ → ℂ) t‖ * ‖(1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ SchwartzMap.seminorm ℝ 0 1 φ * 1 := by
          rw [Real.norm_of_nonneg zero_le_one]
          exact mul_le_mul_of_nonneg_right h1 zero_le_one
      _ = SchwartzMap.seminorm ℝ 0 1 φ := mul_one _
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := (φ : ℝ → ℂ)) (f' := fun t ↦ fderiv ℝ (φ : ℝ → ℂ) t 1)
    (fun t _ ↦ (hdiff t).hasDerivWithinAt) (fun t _ ↦ hbound t) convex_univ
    (x := -x) (y := x) trivial trivial
  have hdist : ‖x - -x‖ = 2 * |x| := by
    rw [sub_neg_eq_add, ← two_mul, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]
  rwa [hdist, mul_comm] at hmvt

private lemma integrableOn_Ioc_odd_pv {g : ℝ → ℂ} {c M : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_small : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ‖g x‖ ≤ c / x + M) (φ : 𝓢(ℝ, ℂ)) :
    IntegrableOn (fun x : ℝ ↦ g x * (φ x - φ (-x))) (Set.Ioc 0 1) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ g x * (φ x - φ (-x)))
      (volume.restrict (Set.Ioc 0 1)) :=
    (hg_meas.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)).mul
      ((φ.continuous.sub (φ.continuous.comp continuous_neg)).aestronglyMeasurable)
  refine Integrable.mono'
    (integrableOn_const (hs := by simp) (C := 2 * (c + M) * SchwartzMap.seminorm ℝ 0 1 φ))
    hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have h1 := abs_sub_neg_le_two_mul_seminorm φ x
  rw [abs_of_pos hx0] at h1
  calc ‖g x * (φ x - φ (-x))‖
      = ‖g x‖ * ‖φ x - φ (-x)‖ := norm_mul _ _
    _ ≤ (c / x + M) * (2 * x * SchwartzMap.seminorm ℝ 0 1 φ) :=
        mul_le_mul (hg_small x hx) h1 (norm_nonneg _) (by positivity)
    _ = 2 * (c + M * x) * SchwartzMap.seminorm ℝ 0 1 φ := by field_simp [hx0.ne']
    _ ≤ 2 * (c + M) * SchwartzMap.seminorm ℝ 0 1 φ := by
        have : M * x ≤ M * 1 := mul_le_mul_of_nonneg_left hx1 hM
        nlinarith [apply_nonneg (SchwartzMap.seminorm ℝ 0 1) φ]

private lemma integrableOn_Ioi_odd_pv {g : ℝ → ℂ} {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_large : ∀ x ∈ Set.Ioi (1 : ℝ), ‖g x‖ ≤ C * (1 + x) ^ N) (φ : 𝓢(ℝ, ℂ)) :
    IntegrableOn (fun x : ℝ ↦ g x * (φ x - φ (-x))) (Set.Ioi 1) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ g x * (φ x - φ (-x)))
      (volume.restrict (Set.Ioi 1)) :=
    (hg_meas.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi zero_le_one) le_rfl)).mul
      ((φ.continuous.sub (φ.continuous.comp continuous_neg)).aestronglyMeasurable)
  have hdom : IntegrableOn
      (fun x : ℝ ↦ 2 ^ (N + 1) * C * SchwartzMap.seminorm ℝ (N + 2) 0 φ * x ^ (-2 : ℝ))
      (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
  refine Integrable.mono' hdom hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 < x := hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have h1x : 1 + x ≤ 2 * x := by linarith
  have hφ_pos : ‖φ x‖ ≤ SchwartzMap.seminorm ℝ (N + 2) 0 φ * x ^ (-(N + 2 : ℝ)) := by
    have hsem := φ.le_seminorm ℝ (N + 2) 0 x
    rw [Real.norm_of_nonneg hx0.le, iteratedFDeriv_zero_eq_comp] at hsem
    simp only [Function.comp_apply, LinearIsometryEquiv.norm_map] at hsem
    have hpow_pos : (0 : ℝ) < x ^ (N + 2) := pow_pos hx0 _
    calc ‖φ x‖
        = (x ^ (N + 2) * ‖φ x‖) * (x ^ (N + 2))⁻¹ := by field_simp [hpow_pos.ne']
      _ ≤ SchwartzMap.seminorm ℝ (N + 2) 0 φ * (x ^ (N + 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hsem (inv_nonneg.mpr hpow_pos.le)
      _ = SchwartzMap.seminorm ℝ (N + 2) 0 φ * x ^ (-(N + 2 : ℝ)) := by
          rw [Real.rpow_neg hx0.le]; norm_cast
  have hφ_neg : ‖φ (-x)‖ ≤ SchwartzMap.seminorm ℝ (N + 2) 0 φ * x ^ (-(N + 2 : ℝ)) := by
    have hsem := φ.le_seminorm ℝ (N + 2) 0 (-x)
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos hx0, iteratedFDeriv_zero_eq_comp] at hsem
    simp only [Function.comp_apply, LinearIsometryEquiv.norm_map] at hsem
    have hpow_pos : (0 : ℝ) < x ^ (N + 2) := pow_pos hx0 _
    calc ‖φ (-x)‖
        = (x ^ (N + 2) * ‖φ (-x)‖) * (x ^ (N + 2))⁻¹ := by field_simp [hpow_pos.ne']
      _ ≤ SchwartzMap.seminorm ℝ (N + 2) 0 φ * (x ^ (N + 2))⁻¹ :=
          mul_le_mul_of_nonneg_right hsem (inv_nonneg.mpr hpow_pos.le)
      _ = SchwartzMap.seminorm ℝ (N + 2) 0 φ * x ^ (-(N + 2 : ℝ)) := by
          rw [Real.rpow_neg hx0.le]; norm_cast
  have hsub : ‖φ x - φ (-x)‖ ≤ 2 * SchwartzMap.seminorm ℝ (N + 2) 0 φ * x ^ (-(N + 2 : ℝ)) :=
    (norm_sub_le _ _).trans (by linarith)
  have hg_b : ‖g x‖ ≤ C * (2 ^ N * x ^ (N : ℝ)) := by
    calc ‖g x‖
        ≤ C * (1 + x) ^ N := hg_large x hx1
      _ ≤ C * (2 * x) ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1x N) hC
      _ = C * (2 ^ N * x ^ (N : ℝ)) := by rw [mul_pow, Real.rpow_natCast]
  calc ‖g x * (φ x - φ (-x))‖
      = ‖g x‖ * ‖φ x - φ (-x)‖ := norm_mul _ _
    _ ≤ (C * (2 ^ N * x ^ (N : ℝ))) *
          (2 * SchwartzMap.seminorm ℝ (N + 2) 0 φ * x ^ (-(N + 2 : ℝ))) :=
        mul_le_mul hg_b hsub (norm_nonneg _) (by positivity)
    _ = (2 ^ (N + 1) * C * SchwartzMap.seminorm ℝ (N + 2) 0 φ) *
          (x ^ (N : ℝ) * x ^ (-(N + 2 : ℝ))) := by
        rw [pow_succ]; ring
    _ = (2 ^ (N + 1) * C * SchwartzMap.seminorm ℝ (N + 2) 0 φ) * x ^ (-2 : ℝ) := by
        rw [← Real.rpow_add hx0]; congr 2; ring

/-- Cauchy principal value tempered distribution `φ ↦ ∫ x in Set.Ioi 0, g x * (φ x - φ (-x))`
for a measurable function `g : ℝ → ℂ` satisfying `‖g x‖ ≤ c / x + M` on `(0, 1]` and
`‖g x‖ ≤ C * (1 + x) ^ N` on `(1, ∞)`. -/
def pvOddTempered (g : ℝ → ℂ) {c M C : ℝ} {N : ℕ}
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_small : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ‖g x‖ ≤ c / x + M)
    (hg_large : ∀ x ∈ Set.Ioi (1 : ℝ), ‖g x‖ ≤ C * (1 + x) ^ N) : 𝓢'(ℝ, ℂ) :=
  let L : 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ : 𝓢(ℝ, ℂ) ↦ ∫ x in Set.Ioi (0 : ℝ), g x * (φ x - φ (-x))
      map_add' := fun φ ψ ↦ by
        have hφ : IntegrableOn (fun x : ℝ ↦ g x * (φ x - φ (-x))) (Set.Ioi 0) := by
          rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
          exact (integrableOn_Ioc_odd_pv hc hM hg_meas hg_small φ).union
            (integrableOn_Ioi_odd_pv hC hg_meas hg_large φ)
        have hψ : IntegrableOn (fun x : ℝ ↦ g x * (ψ x - ψ (-x))) (Set.Ioi 0) := by
          rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
          exact (integrableOn_Ioc_odd_pv hc hM hg_meas hg_small ψ).union
            (integrableOn_Ioi_odd_pv hC hg_meas hg_large ψ)
        have hfun : (fun x : ℝ ↦ g x * ((φ + ψ) x - (φ + ψ) (-x))) =
            (fun x : ℝ ↦ g x * (φ x - φ (-x)) + g x * (ψ x - ψ (-x))) := funext fun x ↦ by
          simp only [add_apply]; ring
        rw [hfun, integral_add hφ hψ]
      map_smul' := fun a φ ↦ by
        have hfun : (fun x : ℝ ↦ g x * ((a • φ) x - (a • φ) (-x))) =
            (fun x : ℝ ↦ a * (g x * (φ x - φ (-x)))) := funext fun x ↦ by
          simp only [smul_apply, smul_eq_mul]; ring
        rw [hfun, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  { toLinearMap := L
    cont := by
      let K : ℝ := 2 * (c + M) + 2 ^ (N + 1) * C
      have hK : 0 ≤ K := by positivity
      refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℝ ℝ ℂ)
        (norm_withSeminorms ℝ ℂ) (L.restrictScalars ℝ) fun _ ↦
        ⟨{(0, 1), (N + 2, 0)}, ⟨K, hK⟩, fun φ ↦ ?_⟩
      have hφ_ioc := integrableOn_Ioc_odd_pv hc hM hg_meas hg_small φ
      have hφ_ioi := integrableOn_Ioi_odd_pv hC hg_meas hg_large φ
      change ‖∫ x in Set.Ioi (0 : ℝ), g x * (φ x - φ (-x))‖ ≤
        K * ({(0, 1), (N + 2, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℝ ℝ ℂ) φ
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
        setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hφ_ioc hφ_ioi]
      have h1 : ‖∫ x in Set.Ioc (0 : ℝ) 1, g x * (φ x - φ (-x))‖ ≤
          2 * (c + M) * SchwartzMap.seminorm ℝ 0 1 φ := by
        calc ‖∫ x in Set.Ioc (0 : ℝ) 1, g x * (φ x - φ (-x))‖
            ≤ ∫ x in Set.Ioc (0 : ℝ) 1, ‖g x * (φ x - φ (-x))‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, 2 * (c + M) * SchwartzMap.seminorm ℝ 0 1 φ := by
              refine setIntegral_mono_on hφ_ioc.norm (integrableOn_const (hs := by simp))
                measurableSet_Ioc fun x hx ↦ ?_
              have hx0 : 0 < x := hx.1
              have h1 := abs_sub_neg_le_two_mul_seminorm φ x
              rw [abs_of_pos hx0] at h1
              calc ‖g x * (φ x - φ (-x))‖
                  = ‖g x‖ * ‖φ x - φ (-x)‖ := norm_mul _ _
                _ ≤ (c / x + M) * (2 * x * SchwartzMap.seminorm ℝ 0 1 φ) :=
                    mul_le_mul (hg_small x hx) h1 (norm_nonneg _) (by positivity)
                _ = 2 * (c + M * x) * SchwartzMap.seminorm ℝ 0 1 φ := by
                    field_simp [hx0.ne']
                _ ≤ 2 * (c + M) * SchwartzMap.seminorm ℝ 0 1 φ := by
                    have : M * x ≤ M * 1 := mul_le_mul_of_nonneg_left hx.2 hM
                    nlinarith [apply_nonneg (SchwartzMap.seminorm ℝ 0 1) φ]
          _ = 2 * (c + M) * SchwartzMap.seminorm ℝ 0 1 φ := by
              simp [Measure.real, Real.volume_Ioc]
      have h2 : ‖∫ x in Set.Ioi (1 : ℝ), g x * (φ x - φ (-x))‖ ≤
          2 ^ (N + 1) * C * SchwartzMap.seminorm ℝ (N + 2) 0 φ := by
        have hdom_int : ∫ x in Set.Ioi (1 : ℝ),
            (2 ^ (N + 1) * C * SchwartzMap.seminorm ℝ (N + 2) 0 φ) * x ^ (-2 : ℝ) =
            2 ^ (N + 1) * C * SchwartzMap.seminorm ℝ (N + 2) 0 φ := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
          norm_num
        calc ‖∫ x in Set.Ioi (1 : ℝ), g x * (φ x - φ (-x))‖
            ≤ ∫ x in Set.Ioi (1 : ℝ), ‖g x * (φ x - φ (-x))‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ x in Set.Ioi (1 : ℝ),
                (2 ^ (N + 1) * C * SchwartzMap.seminorm ℝ (N + 2) 0 φ) * x ^ (-2 : ℝ) := by
              refine setIntegral_mono_on hφ_ioi.norm
                ((integrableOn_Ioi_rpow_of_lt
                  (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _)
                measurableSet_Ioi fun x hx ↦ ?_
              have hx1 : 1 < x := hx
              have hx0 : 0 < x := zero_lt_one.trans hx1
              have h1x : 1 + x ≤ 2 * x := by linarith
              have hφ_pos : ‖φ x‖ ≤ SchwartzMap.seminorm ℝ (N + 2) 0 φ * x ^ (-(N + 2 : ℝ)) := by
                have hsem := φ.le_seminorm ℝ (N + 2) 0 x
                rw [Real.norm_of_nonneg hx0.le, iteratedFDeriv_zero_eq_comp] at hsem
                simp only [Function.comp_apply, LinearIsometryEquiv.norm_map] at hsem
                have hpow_pos : (0 : ℝ) < x ^ (N + 2) := pow_pos hx0 _
                calc ‖φ x‖
                    = (x ^ (N + 2) * ‖φ x‖) * (x ^ (N + 2))⁻¹ := by field_simp [hpow_pos.ne']
                  _ ≤ SchwartzMap.seminorm ℝ (N + 2) 0 φ * (x ^ (N + 2))⁻¹ :=
                      mul_le_mul_of_nonneg_right hsem (inv_nonneg.mpr hpow_pos.le)
                  _ = SchwartzMap.seminorm ℝ (N + 2) 0 φ * x ^ (-(N + 2 : ℝ)) := by
                      rw [Real.rpow_neg hx0.le]; norm_cast
              have hφ_neg : ‖φ (-x)‖ ≤ SchwartzMap.seminorm ℝ (N + 2) 0 φ * x ^ (-(N + 2 : ℝ)) := by
                have hsem := φ.le_seminorm ℝ (N + 2) 0 (-x)
                rw [Real.norm_eq_abs, abs_neg, abs_of_pos hx0, iteratedFDeriv_zero_eq_comp] at hsem
                simp only [Function.comp_apply, LinearIsometryEquiv.norm_map] at hsem
                have hpow_pos : (0 : ℝ) < x ^ (N + 2) := pow_pos hx0 _
                calc ‖φ (-x)‖
                    = (x ^ (N + 2) * ‖φ (-x)‖) * (x ^ (N + 2))⁻¹ := by field_simp [hpow_pos.ne']
                  _ ≤ SchwartzMap.seminorm ℝ (N + 2) 0 φ * (x ^ (N + 2))⁻¹ :=
                      mul_le_mul_of_nonneg_right hsem (inv_nonneg.mpr hpow_pos.le)
                  _ = SchwartzMap.seminorm ℝ (N + 2) 0 φ * x ^ (-(N + 2 : ℝ)) := by
                      rw [Real.rpow_neg hx0.le]; norm_cast
              have hsub : ‖φ x - φ (-x)‖ ≤
                  2 * SchwartzMap.seminorm ℝ (N + 2) 0 φ * x ^ (-(N + 2 : ℝ)) :=
                (norm_sub_le _ _).trans (by linarith)
              have hg_b : ‖g x‖ ≤ C * (2 ^ N * x ^ (N : ℝ)) := by
                calc ‖g x‖
                    ≤ C * (1 + x) ^ N := hg_large x hx1
                  _ ≤ C * (2 * x) ^ N :=
                      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1x N) hC
                  _ = C * (2 ^ N * x ^ (N : ℝ)) := by rw [mul_pow, Real.rpow_natCast]
              calc ‖g x * (φ x - φ (-x))‖
                  = ‖g x‖ * ‖φ x - φ (-x)‖ := norm_mul _ _
                _ ≤ (C * (2 ^ N * x ^ (N : ℝ))) *
                      (2 * SchwartzMap.seminorm ℝ (N + 2) 0 φ * x ^ (-(N + 2 : ℝ))) :=
                    mul_le_mul hg_b hsub (norm_nonneg _) (by positivity)
                _ = (2 ^ (N + 1) * C * SchwartzMap.seminorm ℝ (N + 2) 0 φ) *
                      (x ^ (N : ℝ) * x ^ (-(N + 2 : ℝ))) := by rw [pow_succ]; ring
                _ = (2 ^ (N + 1) * C * SchwartzMap.seminorm ℝ (N + 2) 0 φ) * x ^ (-2 : ℝ) := by
                    rw [← Real.rpow_add hx0]; congr 2; ring
          _ = 2 ^ (N + 1) * C * SchwartzMap.seminorm ℝ (N + 2) 0 φ := hdom_int
      have hs1 : SchwartzMap.seminorm ℝ 0 1 φ ≤
          ({(0, 1), (N + 2, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℝ ℝ ℂ) φ :=
        Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℝ ℝ ℂ)
          (Finset.mem_insert_self (0, 1) _)) φ
      have hs2 : SchwartzMap.seminorm ℝ (N + 2) 0 φ ≤
          ({(0, 1), (N + 2, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℝ ℝ ℂ) φ :=
        Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℝ ℝ ℂ)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self (N + 2, 0)))) φ
      calc ‖(∫ x in Set.Ioc (0 : ℝ) 1, g x * (φ x - φ (-x))) +
              ∫ x in Set.Ioi (1 : ℝ), g x * (φ x - φ (-x))‖
          ≤ ‖∫ x in Set.Ioc (0 : ℝ) 1, g x * (φ x - φ (-x))‖ +
              ‖∫ x in Set.Ioi (1 : ℝ), g x * (φ x - φ (-x))‖ := norm_add_le _ _
        _ ≤ 2 * (c + M) * SchwartzMap.seminorm ℝ 0 1 φ +
              2 ^ (N + 1) * C * SchwartzMap.seminorm ℝ (N + 2) 0 φ := add_le_add h1 h2
        _ ≤ 2 * (c + M) *
              ({(0, 1), (N + 2, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℝ ℝ ℂ) φ +
              2 ^ (N + 1) * C *
              ({(0, 1), (N + 2, 0)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℝ ℝ ℂ) φ := by
            gcongr
        _ = K * ({(0, 1), (N + 2, 0)} : Finset (ℕ × ℕ)).sup
              (schwartzSeminormFamily ℝ ℝ ℂ) φ := by
            dsimp only [K]; ring }

@[simp, grind =]
theorem pvOddTempered_apply (g : ℝ → ℂ) {c M C : ℝ} {N : ℕ}
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_small : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ‖g x‖ ≤ c / x + M)
    (hg_large : ∀ x ∈ Set.Ioi (1 : ℝ), ‖g x‖ ≤ C * (1 + x) ^ N)
    (φ : 𝓢(ℝ, ℂ)) :
    pvOddTempered g hc hM hC hg_meas hg_small hg_large φ =
      ∫ x in Set.Ioi (0 : ℝ), g x * (φ x - φ (-x)) := by rfl

/-- When `g` is odd, `pvOddTempered g` is an odd tempered distribution. -/
theorem reflectTemperedCLM_pvOddTempered {g : ℝ → ℂ} {c M C : ℝ} {N : ℕ}
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_small : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ‖g x‖ ≤ c / x + M)
    (hg_large : ∀ x ∈ Set.Ioi (1 : ℝ), ‖g x‖ ≤ C * (1 + x) ^ N) :
    reflectTemperedCLM (pvOddTempered g hc hM hC hg_meas hg_small hg_large) =
      -pvOddTempered g hc hM hC hg_meas hg_small hg_large := by
  ext φ
  rw [reflectTemperedCLM_apply, neg_apply, pvOddTempered_apply, pvOddTempered_apply,
    ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp only [reflectSchwartzCLM_apply, neg_neg]
  ring

/-- Symmetric truncation limit characterization of `pvOddTempered`:
`lim_{ε → 0⁺} ∫_{Ioi ε} g(x) (φ(x) - φ(-x)) dx = pvOddTempered g φ`. -/
theorem tendsto_pvOddTempered_Ioi (g : ℝ → ℂ) {c M C : ℝ} {N : ℕ}
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hg_small : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ‖g x‖ ≤ c / x + M)
    (hg_large : ∀ x ∈ Set.Ioi (1 : ℝ), ‖g x‖ ≤ C * (1 + x) ^ N)
    (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ x in Set.Ioi ε, g x * (φ x - φ (-x))) (𝓝[>] 0)
      (𝓝 (pvOddTempered g hc hM hC hg_meas hg_small hg_large φ)) := by
  have hint : IntegrableOn (fun x : ℝ ↦ g x * (φ x - φ (-x))) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact (integrableOn_Ioc_odd_pv hc hM hg_meas hg_small φ).union
      (integrableOn_Ioi_odd_pv hC hg_meas hg_large φ)
  rw [pvOddTempered_apply, Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  let B : ℝ := 2 * (c + M) * SchwartzMap.seminorm ℝ 0 1 φ + 1
  have hB : 0 < B := by positivity
  refine ⟨min 1 (δ / B), lt_min zero_lt_one (div_pos hδ hB), fun ε hε0 hεlt ↦ ?_⟩
  have hε_pos : 0 < ε := Set.mem_Ioi.mp hε0
  rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hεlt
  have hε1 : ε < 1 := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hεδ : ε < δ / B := lt_of_lt_of_le hεlt (min_le_right _ _)
  have hsub : ∫ x in Set.Ioi ε, g x * (φ x - φ (-x)) =
      (∫ x in Set.Ioi (0 : ℝ), g x * (φ x - φ (-x))) -
        ∫ x in Set.Ioc (0 : ℝ) ε, g x * (φ x - φ (-x)) := by
    have hun := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hε_pos.le))
    rw [Set.Ioc_union_Ioi_eq_Ioi hε_pos.le] at hun
    exact eq_sub_of_add_eq' hun.symm
  rw [dist_eq_norm, hsub, sub_sub_cancel_left, norm_neg]
  calc ‖∫ x in Set.Ioc (0 : ℝ) ε, g x * (φ x - φ (-x))‖
      ≤ ∫ x in Set.Ioc (0 : ℝ) ε, ‖g x * (φ x - φ (-x))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Set.Ioc (0 : ℝ) ε, B := by
        refine setIntegral_mono_on (hint.mono_set Set.Ioc_subset_Ioi_self).norm
          (integrableOn_const (hs := by simp)) measurableSet_Ioc fun x hx ↦ ?_
        have hx0 : 0 < x := hx.1
        have hx1 : x ≤ 1 := hx.2.trans hε1.le
        have h1 := abs_sub_neg_le_two_mul_seminorm φ x
        rw [abs_of_pos hx0] at h1
        calc ‖g x * (φ x - φ (-x))‖
            = ‖g x‖ * ‖φ x - φ (-x)‖ := norm_mul _ _
          _ ≤ (c / x + M) * (2 * x * SchwartzMap.seminorm ℝ 0 1 φ) :=
              mul_le_mul (hg_small x ⟨hx0, hx1⟩) h1 (norm_nonneg _) (by positivity)
          _ = 2 * (c + M * x) * SchwartzMap.seminorm ℝ 0 1 φ := by field_simp [hx0.ne']
          _ ≤ 2 * (c + M) * SchwartzMap.seminorm ℝ 0 1 φ := by
              have : M * x ≤ M * 1 := mul_le_mul_of_nonneg_left hx1 hM
              nlinarith [apply_nonneg (SchwartzMap.seminorm ℝ 0 1) φ]
          _ ≤ B := by dsimp only [B]; linarith
    _ = ε * B := by
        simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hε_pos.le]
    _ < δ := (lt_div_iff₀ hB).mp hεδ

/-- The Cauchy principal value tempered distribution `pv(1/x)` on `ℝ`, acting by
`φ ↦ ∫ x in Set.Ioi 0, (φ x - φ (-x)) / x`. -/
def pvInvReal : 𝓢'(ℝ, ℂ) :=
  pvOddTempered (fun x : ℝ ↦ ((x : ℂ))⁻¹) zero_le_one le_rfl zero_le_one (N := 0)
    (by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact fun x hx ↦ (Complex.continuous_ofReal.continuousAt.inv₀
        (Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hx).ne')).continuousWithinAt)
    (fun x hx ↦ by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1, add_zero, one_div])
    (fun x hx ↦ by
      have hx0 : 0 < x := zero_lt_one.trans hx
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0, pow_zero, mul_one]
      exact inv_le_one_of_one_le₀ hx.le)

/-- Definitional unfolding of `pvInvReal`. -/
theorem pvInvReal_def :
    pvInvReal =
      pvOddTempered (fun x : ℝ ↦ ((x : ℂ))⁻¹) zero_le_one le_rfl zero_le_one (N := 0)
        (by
          refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
          exact fun x hx ↦ (Complex.continuous_ofReal.continuousAt.inv₀
            (Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hx).ne')).continuousWithinAt)
        (fun x hx ↦ by
          rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1, add_zero, one_div])
        (fun x hx ↦ by
          have hx0 : 0 < x := zero_lt_one.trans hx
          rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0, pow_zero, mul_one]
          exact inv_le_one_of_one_le₀ hx.le) := by rfl

@[simp, grind =]
theorem pvInvReal_apply (φ : 𝓢(ℝ, ℂ)) :
    pvInvReal φ = ∫ x in Set.Ioi (0 : ℝ), ((x : ℂ))⁻¹ * (φ x - φ (-x)) := by rfl

/-- `pvInvReal` is an odd tempered distribution: `reflectTemperedCLM pvInvReal = -pvInvReal`. -/
theorem reflectTemperedCLM_pvInvReal :
    reflectTemperedCLM pvInvReal = -pvInvReal :=
  reflectTemperedCLM_pvOddTempered zero_le_one le_rfl zero_le_one _ _ _

/-- Fundamental identity `x * pv(1/x) = 1` in `𝓢'(ℝ, ℂ)`. -/
theorem smul_coord_pvInvReal :
    TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) pvInvReal =
      MeasureTheory.volume.toTemperedDistribution := by
  ext φ
  rw [TemperedDistribution.smulLeftCLM_apply_apply, pvInvReal_apply,
    Measure.toTemperedDistribution_apply (volume : Measure ℝ) φ]
  have hfun : ∀ x ∈ Set.Ioi (0 : ℝ),
      ((x : ℂ))⁻¹ * (SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ)) φ x -
        SchwartzMap.smulLeftCLM ℂ (fun y : ℝ ↦ (y : ℂ)) φ (-x)) =
      φ x + φ (-x) := fun x hx ↦ by
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hx).ne'
    simp only [SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_coord_complex,
      Complex.ofReal_neg]
    field_simp [hx0]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hfun,
    integral_add φ.integrable.integrableOn (φ.integrable.comp_neg).integrableOn]
  have hneg : ∫ x in Set.Ioi (0 : ℝ), φ (-x) = ∫ x in Set.Iio (0 : ℝ), φ x := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio,
      ← integral_neg_eq_self (fun t : ℝ ↦ (Set.Iio (0 : ℝ)).indicator (φ : ℝ → ℂ) t) volume]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : 0 < x
    · have hx' : -x < 0 := neg_lt_zero.mpr hx
      simp [hx, hx']
    · have hx' : ¬ (-x < 0) := by linarith
      simp [hx, hx']
  rw [hneg, ← integral_Iic_eq_integral_Iio (μ := volume) (f := (φ : ℝ → ℂ)) (x := 0),
    add_comm, ← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      φ.integrable.integrableOn φ.integrable.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]

end Papers.arxiv_1912_11614
