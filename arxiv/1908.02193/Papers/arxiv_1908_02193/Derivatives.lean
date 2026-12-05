module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabaneet Das, Subir K. Bhandari, "Bound on
   FWER for correlated normal distribution", arXiv:1908.02193v2, https://arxiv.org/abs/1908.02193,
   DOI: https://doi.org/10.1016/j.spl.2020.108943. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_1908_02193.Model

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Derivatives of the Equicorrelated Acceptance Probability

This module formalizes the differential calculus of the simultaneous acceptance probability
$H_n(\rho, c)$ and family-wise error rate $\mathrm{FWER}_n(\rho, c)$ with respect to the
equicorrelation parameter $\rho \in (0, 1)$ from Nabaneet Das and Subir K. Bhandari, *Bound on FWER
for correlated normal distribution* (`main.tex`, `arXiv:1908.02193v2`). It defines the
threshold-shift derivative $G(\rho, c, z) = \partial d / \partial \rho$ and the repaired
second-derivative coefficients $a_n(d), b(\rho, d), c(\rho, c, d)$ together with the three integral
pieces of $H_n''(\rho, c)$, proves first and second parametric-integral derivative formulas on
$(0, 1)$, and establishes the Stein–Plackett first-derivative identity and strict monotonicity of
$H_n(\cdot, c)$ and $\mathrm{FWER}_n(\cdot, c)$ on $[0, 1]$ for $n \ge 2$.

## Main declarations

- `Papers.arxiv_1908_02193.equicorrelatedShiftDeriv`,
  `Papers.arxiv_1908_02193.equicorrelatedShiftDeriv_eq_rpow`,
  `Papers.arxiv_1908_02193.equicorrelatedShiftDeriv_eq_shift_add`,
  `Papers.arxiv_1908_02193.hasDerivAt_equicorrelatedThresholdShift`,
  `Papers.arxiv_1908_02193.hasDerivAt_equicorrelatedShiftDeriv`: the partial derivative
  $G(\rho, c, z) = \partial d / \partial \rho$, its fractional-power and affine-decomposition
  representations, and its first derivative in $\rho$ on $(0, 1)$.
- `Papers.arxiv_1908_02193.equicorrelatedSecondCoeffA`,
  `Papers.arxiv_1908_02193.equicorrelatedSecondCoeffA_sub_approx`,
  `Papers.arxiv_1908_02193.equicorrelatedSecondCoeffB`,
  `Papers.arxiv_1908_02193.equicorrelatedSecondCoeffB_one_fourth`,
  `Papers.arxiv_1908_02193.equicorrelatedSecondCoeffC`,
  `Papers.arxiv_1908_02193.equicorrelatedSecondTerm1`,
  `Papers.arxiv_1908_02193.equicorrelatedSecondTerm2`,
  `Papers.arxiv_1908_02193.equicorrelatedSecondTerm3`:
  the second-derivative coefficients and the three Lebesgue-density integral pieces of
  $H_n''(\rho, c)$.
- `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb_one_dim`,
  `Papers.arxiv_1908_02193.equicorrelatedFWER_one_dim`,
  `Papers.arxiv_1908_02193.hasDerivAt_equicorrelatedAcceptanceProb`,
  `Papers.arxiv_1908_02193.deriv_equicorrelatedAcceptanceProb`,
  `Papers.arxiv_1908_02193.deriv_equicorrelatedAcceptanceProb_eq_integral_pdf`,
  `Papers.arxiv_1908_02193.differentiableOn_equicorrelatedAcceptanceProb`,
  `Papers.arxiv_1908_02193.hasDerivAt_deriv_equicorrelatedAcceptanceProb`,
  `Papers.arxiv_1908_02193.deriv2_equicorrelatedAcceptanceProb`,
  `Papers.arxiv_1908_02193.deriv2_equicorrelatedAcceptanceProb_eq_add_terms`,
  `Papers.arxiv_1908_02193.deriv2_equicorrelatedAcceptanceProb_eq_gaussianReal`,
  `Papers.arxiv_1908_02193.deriv2_equicorrelatedAcceptanceProb_eq_one_sub_gaussianQ`,
  `Papers.arxiv_1908_02193.differentiableOn_deriv_equicorrelatedAcceptanceProb`: exact $n = 1$
  constancy
  on $[0, 1]$ and parametric differentiation of $H_n(\cdot, c)$ to first and second order on
  $(0, 1)$.
- `Papers.arxiv_1908_02193.deriv_equicorrelatedAcceptanceProb_eq_plackett`,
  `Papers.arxiv_1908_02193.deriv_equicorrelatedAcceptanceProb_pos`,
  `Papers.arxiv_1908_02193.strictMonoOn_equicorrelatedAcceptanceProb`,
  `Papers.arxiv_1908_02193.strictAntiOn_equicorrelatedFWER`: Gaussian integration-by-parts
  reduction of
  $H_n'(\rho, c)$ to a manifestly positive integral for $n \ge 2$ and strict monotonicity of
  $H_n(\cdot, c)$ and $\mathrm{FWER}_n(\cdot, c)$ on $[0, 1]$.

## Source correspondence

`main.tex` (`arXiv:1908.02193v2`):
- Section 3.1 (`lines 119–141`), Section 4.1 (`lines 204, 210`), and Appendix (`line 326`):
  `Papers.arxiv_1908_02193.equicorrelatedShiftDeriv`,
  `Papers.arxiv_1908_02193.equicorrelatedShiftDeriv_def`,
  `Papers.arxiv_1908_02193.equicorrelatedShiftDeriv_eq_rpow`,
  `Papers.arxiv_1908_02193.equicorrelatedShiftDeriv_eq_shift_add`,
  `Papers.arxiv_1908_02193.hasDerivAt_equicorrelatedThresholdShift`,
  `Papers.arxiv_1908_02193.hasDerivAt_equicorrelatedShiftDeriv`,
  `Papers.arxiv_1908_02193.equicorrelatedSecondCoeffA`,
  `Papers.arxiv_1908_02193.equicorrelatedSecondCoeffA_def`,
  `Papers.arxiv_1908_02193.equicorrelatedSecondCoeffA_sub_approx`,
  `Papers.arxiv_1908_02193.equicorrelatedSecondCoeffB`,
  `Papers.arxiv_1908_02193.equicorrelatedSecondCoeffB_def`,
  `Papers.arxiv_1908_02193.equicorrelatedSecondCoeffB_one_fourth`,
  `Papers.arxiv_1908_02193.equicorrelatedSecondCoeffC`,
  `Papers.arxiv_1908_02193.equicorrelatedSecondCoeffC_def`,
  `Papers.arxiv_1908_02193.equicorrelatedSecondTerm1`,
  `Papers.arxiv_1908_02193.equicorrelatedSecondTerm1_def`,
  `Papers.arxiv_1908_02193.equicorrelatedSecondTerm2`,
  `Papers.arxiv_1908_02193.equicorrelatedSecondTerm2_def`,
  `Papers.arxiv_1908_02193.equicorrelatedSecondTerm3`,
  `Papers.arxiv_1908_02193.equicorrelatedSecondTerm3_def`,
  `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb_one_dim`,
  `Papers.arxiv_1908_02193.equicorrelatedFWER_one_dim`,
  `Papers.arxiv_1908_02193.hasDerivAt_equicorrelatedAcceptanceProb`,
  `Papers.arxiv_1908_02193.deriv_equicorrelatedAcceptanceProb`,
  `Papers.arxiv_1908_02193.deriv_equicorrelatedAcceptanceProb_eq_integral_pdf`,
  `Papers.arxiv_1908_02193.differentiableOn_equicorrelatedAcceptanceProb`,
  `Papers.arxiv_1908_02193.integrable_equicorrelatedSecondTerm1`,
  `Papers.arxiv_1908_02193.integrable_equicorrelatedSecondTerm2`,
  `Papers.arxiv_1908_02193.integrable_equicorrelatedSecondTerm3`,
  `Papers.arxiv_1908_02193.hasDerivAt_deriv_equicorrelatedAcceptanceProb`,
  `Papers.arxiv_1908_02193.deriv2_equicorrelatedAcceptanceProb`,
  `Papers.arxiv_1908_02193.deriv2_equicorrelatedAcceptanceProb_eq_add_terms`,
  `Papers.arxiv_1908_02193.deriv2_equicorrelatedAcceptanceProb_eq_gaussianReal`,
  `Papers.arxiv_1908_02193.deriv2_equicorrelatedAcceptanceProb_eq_one_sub_gaussianQ`,
  `Papers.arxiv_1908_02193.differentiableOn_deriv_equicorrelatedAcceptanceProb`,
  `Papers.arxiv_1908_02193.deriv_equicorrelatedAcceptanceProb_eq_plackett`,
  `Papers.arxiv_1908_02193.deriv_equicorrelatedAcceptanceProb_pos`,
  `Papers.arxiv_1908_02193.strictMonoOn_equicorrelatedAcceptanceProb`,
  `Papers.arxiv_1908_02193.strictAntiOn_equicorrelatedFWER`.

## Formalization notes

- **Second-derivative prefactor and sign in $a_n(d)$ (`lines 128, 131, 138, 140`)**: In Section
  3.1, the displayed expressions for $H''(\rho)$ write an overall factor $\frac{n}{2}$ in place of
  $n$, and `line 131` writes $a = (n - 1)\phi(d) - d\Phi(-d)$ in place of
  $a = (n - 1)\phi(d) - d\Phi(d)$ (since $\frac{\mathrm{d}}{\mathrm{d}d}[\Phi(d)^{n-1}\phi(d)] =
  \Phi(d)^{n-2}\phi(d)((n - 1)\phi(d) - d\Phi(d))$). Section 4.1 (`line 204`) subsequently writes
  $a = (n - 1)\phi(d) - d\Phi(d)$, `line 210` omits the $\frac{1}{2}$ factor, and the Appendix
  (`line 326`) uses $a - d(n\alpha_1 - 1) = (n - 1)(\phi(d) - d\Phi(-d))$ with
  $\alpha_1 = \Phi(-d) = 1 - \Phi(d)$, which holds specifically for $a = (n - 1)\phi(d) - d\Phi(d)$
  (`Papers.arxiv_1908_02193.equicorrelatedSecondCoeffA_sub_approx`). The definitions and theorems
  here
  use the exact differentiated prefactor $n$ and coefficient $a_n(d) = (n - 1)\phi(d) - d\Phi(d)$.
-/

public section

noncomputable section

open ProbabilityTheory MeasureTheory Filter Set Real
open scoped Topology NNReal ContDiff

namespace Papers.arxiv_1908_02193

/-! ### Threshold-shift derivatives and second-derivative coefficients -/

/-- The partial derivative $G(\rho, c, z) = \partial d / \partial \rho =
(c + z / \sqrt{\rho}) / (2 (1 - \rho) \sqrt{1 - \rho})$ of the shifted threshold
`Papers.arxiv_1908_02193.equicorrelatedThresholdShift` with respect to the equicorrelation $\rho$.
-/
def equicorrelatedShiftDeriv (ρ c z : ℝ) : ℝ :=
  (c + z / √ρ) / (2 * ((1 - ρ) * √(1 - ρ)))

/-- Defining formula for `Papers.arxiv_1908_02193.equicorrelatedShiftDeriv`. -/
theorem equicorrelatedShiftDeriv_def (ρ c z : ℝ) :
    equicorrelatedShiftDeriv ρ c z = (c + z / √ρ) / (2 * ((1 - ρ) * √(1 - ρ))) := by rfl

/-- Fractional-power representation
$G(\rho, c, z) = (c + z / \sqrt{\rho}) / (2 (1 - \rho)^{3/2})$ for $\rho \le 1$. -/
theorem equicorrelatedShiftDeriv_eq_rpow {ρ : ℝ} (hρ : ρ ≤ 1) (c z : ℝ) :
    equicorrelatedShiftDeriv ρ c z = (c + z / √ρ) / (2 * (1 - ρ) ^ ((3 : ℝ) / 2)) := by
  rw [equicorrelatedShiftDeriv_def]
  congr 2
  rcases eq_or_lt_of_le hρ with rfl | hlt
  · rw [sub_self, zero_mul, Real.zero_rpow (by norm_num)]
  · rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add (sub_pos.mpr hlt),
      Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- Decomposition of `Papers.arxiv_1908_02193.equicorrelatedShiftDeriv` on $\rho \in (0, 1)$ into
a
multiple of `Papers.arxiv_1908_02193.equicorrelatedThresholdShift` plus a linear term in $z$:
$G(\rho, c, z) = d(\rho, c, z) / (2 (1 - \rho)) + z / (2 \sqrt{\rho} \sqrt{1 - \rho})$. -/
theorem equicorrelatedShiftDeriv_eq_shift_add {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (c z : ℝ) :
    equicorrelatedShiftDeriv ρ c z =
      equicorrelatedThresholdShift ρ c z / (2 * (1 - ρ)) + z / (2 * √ρ * √(1 - ρ)) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hsρ : √ρ ≠ 0 := (Real.sqrt_pos.mpr hρ.1).ne'
  have hs1ρ : √(1 - ρ) ≠ 0 := (Real.sqrt_pos.mpr h1ρ).ne'
  have h1ρ_ne : 1 - ρ ≠ 0 := h1ρ.ne'
  rw [equicorrelatedShiftDeriv_def, equicorrelatedThresholdShift_def]
  field_simp
  linear_combination -z * Real.mul_self_sqrt hρ.1.le

/-- For $\rho \in (0, 1)$, the threshold shift `equicorrelatedThresholdShift · c z` has derivative
`equicorrelatedShiftDeriv ρ c z` at $\rho$. -/
theorem hasDerivAt_equicorrelatedThresholdShift {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (c z : ℝ) :
    HasDerivAt (fun r ↦ equicorrelatedThresholdShift r c z)
      (equicorrelatedShiftDeriv ρ c z) ρ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hsρ : √ρ ≠ 0 := (Real.sqrt_pos.mpr hρ.1).ne'
  have hs1ρ : √(1 - ρ) ≠ 0 := (Real.sqrt_pos.mpr h1ρ).ne'
  have h1ρ_ne : 1 - ρ ≠ 0 := h1ρ.ne'
  rw [funext fun r ↦ equicorrelatedThresholdShift_def r c z, equicorrelatedShiftDeriv_def]
  have hu : HasDerivAt (fun r : ℝ ↦ c + √r * z) (1 / (2 * √ρ) * z) ρ :=
    (((hasDerivAt_id ρ).sqrt hρ.1.ne').mul_const z).const_add c
  have hv : HasDerivAt (fun r : ℝ ↦ √(1 - r)) (-1 / (2 * √(1 - ρ))) ρ :=
    ((hasDerivAt_id ρ).const_sub 1).sqrt h1ρ.ne'
  refine (hu.div hv hs1ρ).congr_deriv ?_
  field_simp
  rw [Real.sq_sqrt h1ρ.le]
  linear_combination (1 - ρ) * z * Real.mul_self_sqrt hρ.1.le

/-- For $\rho \in (0, 1)$, `equicorrelatedShiftDeriv · c z` has derivative
$\frac{4\rho - 1}{2\rho(1 - \rho)} G(\rho, c, z) + \frac{c}{4\rho (1 - \rho)\sqrt{1 - \rho}}$ at
$\rho$. -/
theorem hasDerivAt_equicorrelatedShiftDeriv {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (c z : ℝ) :
    HasDerivAt (fun r ↦ equicorrelatedShiftDeriv r c z)
      ((4 * ρ - 1) / (2 * ρ * (1 - ρ)) * equicorrelatedShiftDeriv ρ c z +
        c / (4 * ρ * ((1 - ρ) * √(1 - ρ)))) ρ := by
  have hρ0 : 0 < ρ := hρ.1
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hsρ : √ρ ≠ 0 := (Real.sqrt_pos.mpr hρ0).ne'
  have hs1ρ : √(1 - ρ) ≠ 0 := (Real.sqrt_pos.mpr h1ρ).ne'
  have hρ_ne : ρ ≠ 0 := hρ0.ne'
  have h1ρ_ne : 1 - ρ ≠ 0 := h1ρ.ne'
  rw [funext fun r ↦ equicorrelatedShiftDeriv_def r c z, equicorrelatedShiftDeriv_def]
  have hu : HasDerivAt (fun r : ℝ ↦ c + z / √r)
      ((0 * √ρ - z * (1 / (2 * √ρ))) / √ρ ^ 2) ρ :=
    ((hasDerivAt_const ρ z).div ((hasDerivAt_id ρ).sqrt hρ0.ne') hsρ).const_add c
  have hv : HasDerivAt (fun r : ℝ ↦ 2 * ((1 - r) * √(1 - r)))
      (2 * ((-1) * √(1 - ρ) + (1 - ρ) * (-1 / (2 * √(1 - ρ))))) ρ := by
    have hsub : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) ρ := (hasDerivAt_id ρ).const_sub 1
    exact (hsub.mul (hsub.sqrt h1ρ.ne')).const_mul 2
  refine (hu.div hv (by positivity)).congr_deriv ?_
  field_simp
  simp only [Real.sq_sqrt hρ0.le, Real.sq_sqrt h1ρ.le]
  ring

/-- The quadratic shift-derivative coefficient $a_n(d) = (n - 1)\,\phi(d) - d\,\Phi(d)$ in the
second derivative of the simultaneous acceptance probability with respect to $\rho$. -/
def equicorrelatedSecondCoeffA (n : ℕ) (d : ℝ) : ℝ :=
  (n - 1 : ℝ) * gaussianPDFReal 0 1 d - d * cdf (gaussianReal 0 1) d

/-- Defining formula for `Papers.arxiv_1908_02193.equicorrelatedSecondCoeffA`. -/
theorem equicorrelatedSecondCoeffA_def (n : ℕ) (d : ℝ) :
    equicorrelatedSecondCoeffA n d =
      (n - 1 : ℝ) * gaussianPDFReal 0 1 d - d * cdf (gaussianReal 0 1) d := by rfl

/-- Exact remainder identity comparing `Papers.arxiv_1908_02193.equicorrelatedSecondCoeffA` with
its
Gaussian-tail asymptotic surrogate $d\,(n\,Q(d) - 1)$:
$a_n(d) - d\,(n\,Q(d) - 1) = (n - 1)\,(\phi(d) - d\,Q(d))$. -/
theorem equicorrelatedSecondCoeffA_sub_approx (n : ℕ) (d : ℝ) :
    equicorrelatedSecondCoeffA n d - d * ((n : ℝ) * gaussianQ d - 1) =
      ((n : ℝ) - 1) * (gaussianPDFReal 0 1 d - d * gaussianQ d) := by
  rw [equicorrelatedSecondCoeffA_def, show cdf (gaussianReal 0 1) d = 1 - gaussianQ d by
    linarith [gaussianQ_eq_one_sub_cdf d]]
  ring

/-- The linear shift-derivative coefficient
$b(\rho, d) = (4\rho - 1)\,\Phi(d) / (2\rho(1 - \rho))$ in the second derivative of the simultaneous
acceptance probability with respect to $\rho$. -/
def equicorrelatedSecondCoeffB (ρ d : ℝ) : ℝ :=
  (4 * ρ - 1) * cdf (gaussianReal 0 1) d / (2 * ρ * (1 - ρ))

/-- Defining formula for `Papers.arxiv_1908_02193.equicorrelatedSecondCoeffB`. -/
theorem equicorrelatedSecondCoeffB_def (ρ d : ℝ) :
    equicorrelatedSecondCoeffB ρ d =
      (4 * ρ - 1) * cdf (gaussianReal 0 1) d / (2 * ρ * (1 - ρ)) := by rfl

/-- At $\rho = 1 / 4$, the coefficient `Papers.arxiv_1908_02193.equicorrelatedSecondCoeffB`
vanishes
identically. -/
theorem equicorrelatedSecondCoeffB_one_fourth (d : ℝ) :
    equicorrelatedSecondCoeffB (1 / 4) d = 0 := by
  rw [equicorrelatedSecondCoeffB_def]; norm_num

/-- The threshold-proportional coefficient
$c\,\Phi(d) / (4\rho\,(1 - \rho)\sqrt{1 - \rho})$ in the second derivative of the simultaneous
acceptance probability with respect to $\rho$. -/
def equicorrelatedSecondCoeffC (ρ c d : ℝ) : ℝ :=
  c * cdf (gaussianReal 0 1) d / (4 * ρ * ((1 - ρ) * √(1 - ρ)))

/-- Defining formula for `Papers.arxiv_1908_02193.equicorrelatedSecondCoeffC`. -/
theorem equicorrelatedSecondCoeffC_def (ρ c d : ℝ) :
    equicorrelatedSecondCoeffC ρ c d =
      c * cdf (gaussianReal 0 1) d / (4 * ρ * ((1 - ρ) * √(1 - ρ))) := by rfl

/-- First Lebesgue-density integral piece of $H_n''(\rho, c)$, carrying the quadratic
shift-derivative term $a_n(d)\,G(\rho, c, z)^2$. -/
def equicorrelatedSecondTerm1 (n : ℕ) (ρ c : ℝ) : ℝ :=
  ∫ z, (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
    gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
    (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ c z) *
      equicorrelatedShiftDeriv ρ c z ^ 2) * gaussianPDFReal 0 1 z

/-- Defining formula for `Papers.arxiv_1908_02193.equicorrelatedSecondTerm1`. -/
theorem equicorrelatedSecondTerm1_def (n : ℕ) (ρ c : ℝ) :
    equicorrelatedSecondTerm1 n ρ c =
      ∫ z, (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ c z) *
          equicorrelatedShiftDeriv ρ c z ^ 2) * gaussianPDFReal 0 1 z := by rfl

/-- Second Lebesgue-density integral piece of $H_n''(\rho, c)$, carrying the linear
shift-derivative term $b(\rho, d)\,G(\rho, c, z)$. -/
def equicorrelatedSecondTerm2 (n : ℕ) (ρ c : ℝ) : ℝ :=
  ∫ z, (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
    gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
    (equicorrelatedSecondCoeffB ρ (equicorrelatedThresholdShift ρ c z) *
      equicorrelatedShiftDeriv ρ c z) * gaussianPDFReal 0 1 z

/-- Defining formula for `Papers.arxiv_1908_02193.equicorrelatedSecondTerm2`. -/
theorem equicorrelatedSecondTerm2_def (n : ℕ) (ρ c : ℝ) :
    equicorrelatedSecondTerm2 n ρ c =
      ∫ z, (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        (equicorrelatedSecondCoeffB ρ (equicorrelatedThresholdShift ρ c z) *
          equicorrelatedShiftDeriv ρ c z) * gaussianPDFReal 0 1 z := by rfl

/-- Third Lebesgue-density integral piece of $H_n''(\rho, c)$, carrying the coefficient
`Papers.arxiv_1908_02193.equicorrelatedSecondCoeffC`. -/
def equicorrelatedSecondTerm3 (n : ℕ) (ρ c : ℝ) : ℝ :=
  ∫ z, (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
    gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
    equicorrelatedSecondCoeffC ρ c (equicorrelatedThresholdShift ρ c z) * gaussianPDFReal 0 1 z

/-- Defining formula for `Papers.arxiv_1908_02193.equicorrelatedSecondTerm3`. -/
theorem equicorrelatedSecondTerm3_def (n : ℕ) (ρ c : ℝ) :
    equicorrelatedSecondTerm3 n ρ c =
      ∫ z, (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        equicorrelatedSecondCoeffC ρ c (equicorrelatedThresholdShift ρ c z) *
        gaussianPDFReal 0 1 z := by rfl

/-! ### First and second derivatives of the simultaneous acceptance probability on $(0, 1)$ -/

private lemma mul_le_one_of_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_of_le_one_right ha0 hb1).trans ha1

private lemma gaussianPDFReal_zero_one_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  exact mul_le_one_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])))
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))

private lemma abs_gaussianPDFReal_zero_one_le_one (x : ℝ) : |gaussianPDFReal 0 1 x| ≤ 1 := by
  rw [abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]; exact gaussianPDFReal_zero_one_le_one x

private lemma abs_mul_gaussianPDFReal_zero_one_le_one (x : ℝ) :
    |x * gaussianPDFReal 0 1 x| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x),
    TauCeti.Probability.gaussianPDFReal_zero_one,
    show |x| * ((√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) =
      (√(2 * Real.pi))⁻¹ * (|x| * Real.exp (-(x ^ 2 / 2))) by ring]
  have habs_le : |x| ≤ Real.exp (x ^ 2 / 2) :=
    (by nlinarith [sq_nonneg (|x| - 1), sq_abs x] : |x| ≤ x ^ 2 / 2 + 1).trans
      (by linarith [Real.add_one_le_exp (x ^ 2 / 2)])
  exact mul_le_one_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi])))
    ((mul_le_mul_of_nonneg_right habs_le (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]))

private lemma abs_cdf_gaussianReal_zero_one_pow_le_one (x : ℝ) (k : ℕ) :
    |cdf (gaussianReal 0 1) x ^ k| ≤ 1 := by
  rw [abs_of_nonneg (pow_nonneg (cdf_nonneg (gaussianReal 0 1) x) k)]
  exact pow_le_one₀ (cdf_nonneg (gaussianReal 0 1) x) (cdf_le_one (gaussianReal 0 1) x)

private lemma abs_nat_mul_cdf_pow_mul_pdf_le (n k : ℕ) (x : ℝ) :
    |(n : ℝ) * cdf (gaussianReal 0 1) x ^ k * gaussianPDFReal 0 1 x| ≤ (n : ℝ) := by
  rw [mul_assoc, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), abs_mul]
  exact mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n)
    (mul_le_one_of_nonneg (abs_nonneg _) (abs_cdf_gaussianReal_zero_one_pow_le_one x k)
      (abs_gaussianPDFReal_zero_one_le_one x))

private lemma abs_pdf_mul_secondCoeffA_le (n : ℕ) (d : ℝ) :
    |gaussianPDFReal 0 1 d * equicorrelatedSecondCoeffA n d| ≤ |(n : ℝ) - 1| + 1 := by
  rw [equicorrelatedSecondCoeffA_def, show gaussianPDFReal 0 1 d *
      ((n - 1 : ℝ) * gaussianPDFReal 0 1 d - d * cdf (gaussianReal 0 1) d) =
      ((n : ℝ) - 1) * gaussianPDFReal 0 1 d ^ 2 -
      (d * gaussianPDFReal 0 1 d) * cdf (gaussianReal 0 1) d by ring]
  have hφ2 : |((n : ℝ) - 1) * gaussianPDFReal 0 1 d ^ 2| ≤ |(n : ℝ) - 1| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (gaussianPDFReal 0 1 d))]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (gaussianPDFReal_nonneg 0 1 d) (gaussianPDFReal_zero_one_le_one d))
  have hdφ : |(d * gaussianPDFReal 0 1 d) * cdf (gaussianReal 0 1) d| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one_of_nonneg (abs_nonneg _) (abs_mul_gaussianPDFReal_zero_one_le_one d)
      (by simpa using abs_cdf_gaussianReal_zero_one_pow_le_one d 1)
  exact (abs_sub _ _).trans (add_le_add hφ2 hdφ)

private lemma hasDerivAt_cdf_pow_mul_pdf {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    HasDerivAt (fun y ↦ cdf (gaussianReal 0 1) y ^ (n - 1) * gaussianPDFReal 0 1 y)
      (cdf (gaussianReal 0 1) x ^ (n - 2) * gaussianPDFReal 0 1 x *
        equicorrelatedSecondCoeffA n x) x := by
  have h1 : HasDerivAt (fun y ↦ cdf (gaussianReal 0 1) y ^ (n - 1))
      (((n - 1 : ℕ) : ℝ) * cdf (gaussianReal 0 1) x ^ (n - 2) * gaussianPDFReal 0 1 x) x := by
    have hp := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).pow (n - 1)
    rwa [show n - 1 - 1 = n - 2 by omega] at hp
  have h2 : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x :=
    (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).congr_deriv (by simp)
  refine (h1.fun_mul h2).congr_deriv ?_
  have hpow_split : cdf (gaussianReal 0 1) x ^ (n - 1) =
      cdf (gaussianReal 0 1) x ^ (n - 2) * cdf (gaussianReal 0 1) x := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  simp only [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, hpow_split,
    equicorrelatedSecondCoeffA_def]
  ring

@[fun_prop]
private lemma continuous_cdf_gaussianReal_zero_one : Continuous (cdf (gaussianReal 0 1)) :=
  (TauCeti.Probability.contDiff_cdf_gaussianReal (n := 1) 0 one_ne_zero).continuous

@[fun_prop]
private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) :=
  (TauCeti.Probability.contDiff_gaussianPDFReal (n := (1 : WithTop ℕ∞)) 0 1).continuous

@[fun_prop]
private lemma continuous_equicorrelatedThresholdShift_right (ρ c : ℝ) :
    Continuous (equicorrelatedThresholdShift ρ c) := by
  rw [funext (equicorrelatedThresholdShift_def ρ c)]; fun_prop

@[fun_prop]
private lemma continuous_equicorrelatedShiftDeriv_right (ρ c : ℝ) :
    Continuous (equicorrelatedShiftDeriv ρ c) := by
  rw [funext (equicorrelatedShiftDeriv_def ρ c)]; fun_prop

@[fun_prop]
private lemma continuous_equicorrelatedSecondCoeffA (n : ℕ) :
    Continuous (equicorrelatedSecondCoeffA n) := by
  rw [funext (equicorrelatedSecondCoeffA_def n)]; fun_prop

@[fun_prop]
private lemma continuous_equicorrelatedSecondCoeffB_right (ρ : ℝ) :
    Continuous (equicorrelatedSecondCoeffB ρ) := by
  rw [funext (equicorrelatedSecondCoeffB_def ρ)]; fun_prop

@[fun_prop]
private lemma continuous_equicorrelatedSecondCoeffC_right (ρ c : ℝ) :
    Continuous (equicorrelatedSecondCoeffC ρ c) := by
  rw [funext (equicorrelatedSecondCoeffC_def ρ c)]; fun_prop

private lemma integrable_lin_abs_gaussianReal (u v : ℝ) :
    Integrable (fun z : ℝ ↦ u + v * |z|) (gaussianReal 0 1) :=
  (integrable_const u).add ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul v)

private lemma integrable_sq_lin_abs_gaussianReal (u v : ℝ) :
    Integrable (fun z : ℝ ↦ (u + v * |z|) ^ 2) (gaussianReal 0 1) := by
  have heq : (fun z : ℝ ↦ (u + v * |z|) ^ 2) =
      fun z ↦ (u ^ 2 + (2 * u * v) * |z|) + v ^ 2 * z ^ 2 :=
    funext fun z ↦ by linear_combination v ^ 2 * sq_abs z
  rw [heq]
  exact (integrable_lin_abs_gaussianReal (u ^ 2) (2 * u * v)).add
    (((memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) 2 ENNReal.ofNat_ne_top).integrable_sq
      ).const_mul (v ^ 2))

private lemma integrable_mul_pdf_of_gaussianReal {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun z ↦ f z * gaussianPDFReal 0 1 z) :=
  ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    one_ne_zero).mp hf).congr (ae_of_all _ fun z ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

private lemma hasDerivAt_integral_gaussianReal_on_Ioo {F F' : ℝ → ℝ → ℝ}
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1)
    (hF_cont : ∀ r, Continuous (F r)) (hF'_cont : Continuous (F' ρ))
    (hF_int : Integrable (F ρ) (gaussianReal 0 1))
    {bound : ℝ → ℝ} (hbound_int : Integrable bound (gaussianReal 0 1))
    (h_bound : ∀ z r, r ∈ Set.Icc (ρ / 2) ((ρ + 1) / 2) → |F' r z| ≤ bound z)
    (h_diff : ∀ z r, r ∈ Set.Ioo 0 1 → HasDerivAt (F · z) (F' r z) r) :
    HasDerivAt (fun r ↦ ∫ z, F r z ∂gaussianReal 0 1)
      (∫ z, F' ρ z ∂gaussianReal 0 1) ρ := by
  have hs_nhds : Set.Icc (ρ / 2) ((ρ + 1) / 2) ∈ 𝓝 ρ :=
    Icc_mem_nhds (by linarith [hρ.1]) (by linarith [hρ.2])
  have hs_sub : Set.Icc (ρ / 2) ((ρ + 1) / 2) ⊆ Set.Ioo 0 1 := fun r hr ↦
    ⟨by linarith [hρ.1, hr.1], by linarith [hρ.2, hr.2]⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (Eventually.of_forall fun r ↦ (hF_cont r).aestronglyMeasurable) hF_int
    hF'_cont.aestronglyMeasurable
    (ae_of_all _ fun z r hr ↦ (Real.norm_eq_abs _).trans_le (h_bound z r hr))
    hbound_int (ae_of_all _ fun z r hr ↦ h_diff z r (hs_sub hr))).2

private lemma abs_equicorrelatedShiftDeriv_le_on_Icc {a b r : ℝ} (ha : 0 < a) (hb : b < 1)
    (hr : r ∈ Set.Icc a b) (c z : ℝ) :
    |equicorrelatedShiftDeriv r c z| ≤
      |c| / (2 * ((1 - b) * √(1 - b))) + (1 / √a / (2 * ((1 - b) * √(1 - b)))) * |z| := by
  have hr0 : 0 < r := ha.trans_le hr.1
  have h1b : 0 < 1 - b := sub_pos.mpr hb
  have h1r : 1 - b ≤ 1 - r := sub_le_sub_left hr.2 1
  have h1r_pos : 0 < 1 - r := h1b.trans_le h1r
  have hden_le : 2 * ((1 - b) * √(1 - b)) ≤ 2 * ((1 - r) * √(1 - r)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul h1r (Real.sqrt_le_sqrt h1r) (Real.sqrt_nonneg _) h1r_pos.le) zero_le_two
  have hnum_le : |c + z / √r| ≤ |c| + |z| / √a := by
    calc
      |c + z / √r| ≤ |c| + |z / √r| := abs_add_le c (z / √r)
      _ = |c| + |z| / √r := by rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hr0)]
      _ ≤ |c| + |z| / √a := add_le_add_right
        (div_le_div_of_nonneg_left (abs_nonneg z) (Real.sqrt_pos.mpr ha)
          (Real.sqrt_le_sqrt hr.1)) |c|
  rw [equicorrelatedShiftDeriv_def, abs_div,
    abs_of_pos (by positivity : 0 < 2 * ((1 - r) * √(1 - r)))]
  exact (div_le_div₀ (by positivity) hnum_le (by positivity) hden_le).trans_eq (by ring)

/-- For a single hypothesis ($n = 1$) and $\rho \in [0, 1]$, the simultaneous acceptance probability
equals the marginal acceptance probability $1 - Q(c)$ independently of $\rho$. -/
theorem equicorrelatedAcceptanceProb_one_dim {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (c : ℝ) :
    equicorrelatedAcceptanceProb 1 ρ c = 1 - gaussianQ c := by
  have hevent : {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ≤ c} =
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' Set.Iic c := by
    ext x; simp [Fin.forall_fin_one]
  have hmp := measurePreserving_eval_equicorrelatedGaussian hρ (0 : Fin 1)
  rw [equicorrelatedAcceptanceProb_def, hevent,
    ← map_measureReal_apply hmp.measurable measurableSet_Iic, hmp.map_eq, ← cdf_eq_real]
  linarith [gaussianQ_eq_one_sub_cdf c]

/-- For a single hypothesis ($n = 1$) and $\rho \in [0, 1]$, the family-wise error rate equals the
per-hypothesis test size $Q(c)$ independently of $\rho$. -/
theorem equicorrelatedFWER_one_dim {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (c : ℝ) :
    equicorrelatedFWER 1 ρ c = gaussianQ c := by
  rw [equicorrelatedFWER_eq_one_sub_acceptanceProb, equicorrelatedAcceptanceProb_one_dim hρ c]; ring

/-- Parametric first derivative `HasDerivAt` of
`Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb`
on $\rho \in (0, 1)$ for $n \ge 1$. -/
theorem hasDerivAt_equicorrelatedAcceptanceProb {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (c : ℝ) :
    HasDerivAt (fun r ↦ equicorrelatedAcceptanceProb n r c)
      (∫ z, (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 1) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        equicorrelatedShiftDeriv ρ c z ∂gaussianReal 0 1) ρ := by
  let a : ℝ := ρ / 2
  let b : ℝ := (ρ + 1) / 2
  let D : ℝ := 2 * ((1 - b) * √(1 - b))
  have ha_pos : 0 < a := by dsimp only [a]; linarith [hρ.1]
  have hb_lt : b < 1 := by dsimp only [b]; linarith [hρ.2]
  have hparam := hasDerivAt_integral_gaussianReal_on_Ioo
    (F := fun r z ↦ cdf (gaussianReal 0 1) (equicorrelatedThresholdShift r c z) ^ n)
    (F' := fun r z ↦
      (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift r c z) ^ (n - 1) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift r c z) *
        equicorrelatedShiftDeriv r c z)
    hρ (fun r ↦ by fun_prop) (by fun_prop)
    ((integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le
        (abs_cdf_gaussianReal_zero_one_pow_le_one _ n)))
    ((integrable_lin_abs_gaussianReal (|c| / D) (1 / √a / D)).const_mul (n : ℝ))
    (fun z r hr ↦ by
      rw [abs_mul]
      exact mul_le_mul (abs_nat_mul_cdf_pow_mul_pdf_le n (n - 1) _)
        (abs_equicorrelatedShiftDeriv_le_on_Icc ha_pos hb_lt hr c z) (abs_nonneg _)
        (Nat.cast_nonneg (α := ℝ) n))
    (fun z r hr ↦ by
      have hcdf_d : HasDerivAt
          (fun s ↦ cdf (gaussianReal 0 1) (equicorrelatedThresholdShift s c z))
          (gaussianPDFReal 0 1 (equicorrelatedThresholdShift r c z) *
            equicorrelatedShiftDeriv r c z) r :=
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp r
          (hasDerivAt_equicorrelatedThresholdShift hr c z)
      have hpow : HasDerivAt
          (fun s ↦ cdf (gaussianReal 0 1) (equicorrelatedThresholdShift s c z) ^ (n - 1 + 1))
          (((n - 1 + 1 : ℕ) : ℝ) *
            cdf (gaussianReal 0 1) (equicorrelatedThresholdShift r c z) ^ (n - 1) *
            (gaussianPDFReal 0 1 (equicorrelatedThresholdShift r c z) *
              equicorrelatedShiftDeriv r c z)) r := hcdf_d.pow (n - 1 + 1)
      rw [Nat.sub_add_cancel hn] at hpow
      exact hpow.congr_deriv (by ring))
  refine hparam.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hρ] with r hr
  exact equicorrelatedAcceptanceProb_eq_integral_gaussianReal ⟨hr.1.le, hr.2⟩ c

/-- Pointwise first derivative of `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb` on
$\rho \in (0, 1)$ for $n \ge 1$ in Gaussian expectation form. -/
theorem deriv_equicorrelatedAcceptanceProb {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (c : ℝ) :
    deriv (fun r ↦ equicorrelatedAcceptanceProb n r c) ρ =
      ∫ z, (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 1) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        equicorrelatedShiftDeriv ρ c z ∂gaussianReal 0 1 :=
  (hasDerivAt_equicorrelatedAcceptanceProb hn hρ c).deriv

/-- Lebesgue-density integral representation of the first derivative of
`Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb` on $\rho \in (0, 1)$ for $n \ge 1$. -/
theorem deriv_equicorrelatedAcceptanceProb_eq_integral_pdf {n : ℕ} (hn : 1 ≤ n)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (c : ℝ) :
    deriv (fun r ↦ equicorrelatedAcceptanceProb n r c) ρ =
      ∫ z, (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 1) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        equicorrelatedShiftDeriv ρ c z * gaussianPDFReal 0 1 z := by
  rw [deriv_equicorrelatedAcceptanceProb hn hρ c,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

/-- For every $n \in \mathbb{N}$ and $c \in \mathbb{R}$, the simultaneous acceptance probability
$\rho \mapsto H_n(\rho, c)$ is differentiable on $(0, 1)$. -/
theorem differentiableOn_equicorrelatedAcceptanceProb (n : ℕ) (c : ℝ) :
    DifferentiableOn ℝ (fun r ↦ equicorrelatedAcceptanceProb n r c) (Set.Ioo 0 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [equicorrelatedAcceptanceProb_zero_dim]; exact differentiableOn_const 1
  · exact fun ρ hρ ↦
      (hasDerivAt_equicorrelatedAcceptanceProb hn hρ c).differentiableAt.differentiableWithinAt

private lemma hasDerivAt_firstDerivIntegrand {n : ℕ} (hn : 2 ≤ n)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (c z : ℝ) :
    HasDerivAt
      (fun s ↦ (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift s c z) ^ (n - 1) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift s c z) *
        equicorrelatedShiftDeriv s c z)
      ((n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift r c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift r c z) *
        (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift r c z) *
          equicorrelatedShiftDeriv r c z ^ 2 +
        equicorrelatedSecondCoeffB r (equicorrelatedThresholdShift r c z) *
          equicorrelatedShiftDeriv r c z +
        equicorrelatedSecondCoeffC r c (equicorrelatedThresholdShift r c z))) r := by
  set d : ℝ := equicorrelatedThresholdShift r c z
  set G : ℝ := equicorrelatedShiftDeriv r c z
  have hψd := (hasDerivAt_cdf_pow_mul_pdf hn d).comp r
    (hasDerivAt_equicorrelatedThresholdShift hr c z)
  have hprod : HasDerivAt
      (fun s ↦ (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift s c z) ^ (n - 1) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift s c z) *
        equicorrelatedShiftDeriv s c z) _ r :=
    ((hψd.fun_mul (hasDerivAt_equicorrelatedShiftDeriv hr c z)).const_mul
      (n : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only [Function.comp_def]; ring)
  refine hprod.congr_deriv ?_
  have hpow_split : cdf (gaussianReal 0 1) d ^ (n - 1) =
      cdf (gaussianReal 0 1) d ^ (n - 2) * cdf (gaussianReal 0 1) d := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  dsimp only [Function.comp_def]
  rw [hpow_split, equicorrelatedSecondCoeffB_def, equicorrelatedSecondCoeffC_def]
  ring

private lemma abs_secondPiece1_le_on_Icc (n : ℕ) {a b r : ℝ} (ha : 0 < a) (hb : b < 1)
    (hr : r ∈ Set.Icc a b) (c z : ℝ) :
    |(n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift r c z) ^ (n - 2) *
      gaussianPDFReal 0 1 (equicorrelatedThresholdShift r c z) *
      (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift r c z) *
        equicorrelatedShiftDeriv r c z ^ 2)| ≤
      (n : ℝ) * (|(n : ℝ) - 1| + 1) *
        (|c| / (2 * ((1 - b) * √(1 - b))) + (1 / √a / (2 * ((1 - b) * √(1 - b)))) * |z|) ^ 2 := by
  set d : ℝ := equicorrelatedThresholdShift r c z
  have hG2 : equicorrelatedShiftDeriv r c z ^ 2 ≤
      (|c| / (2 * ((1 - b) * √(1 - b))) + (1 / √a / (2 * ((1 - b) * √(1 - b)))) * |z|) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_equicorrelatedShiftDeriv_le_on_Icc ha hb hr c z) 2
  rw [show (n : ℝ) * cdf (gaussianReal 0 1) d ^ (n - 2) * gaussianPDFReal 0 1 d *
      (equicorrelatedSecondCoeffA n d * equicorrelatedShiftDeriv r c z ^ 2) =
      cdf (gaussianReal 0 1) d ^ (n - 2) *
        ((n : ℝ) * (gaussianPDFReal 0 1 d * equicorrelatedSecondCoeffA n d) *
          equicorrelatedShiftDeriv r c z ^ 2) by ring,
    abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
    abs_of_nonneg (sq_nonneg (equicorrelatedShiftDeriv r c z))]
  exact (mul_le_of_le_one_left (by positivity)
    (abs_cdf_gaussianReal_zero_one_pow_le_one d (n - 2))).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (abs_pdf_mul_secondCoeffA_le n d)
      (Nat.cast_nonneg (α := ℝ) n)) hG2 (sq_nonneg _) (by positivity))

private lemma abs_secondPiece2_le_on_Icc (n : ℕ) {a b r : ℝ} (ha : 0 < a) (hb : b < 1)
    (hr : r ∈ Set.Icc a b) (c z : ℝ) :
    |(n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift r c z) ^ (n - 2) *
      gaussianPDFReal 0 1 (equicorrelatedThresholdShift r c z) *
      (equicorrelatedSecondCoeffB r (equicorrelatedThresholdShift r c z) *
        equicorrelatedShiftDeriv r c z)| ≤
      (n : ℝ) * (3 / (2 * a * (1 - b))) *
        (|c| / (2 * ((1 - b) * √(1 - b))) + (1 / √a / (2 * ((1 - b) * √(1 - b)))) * |z|) := by
  have hr0 : 0 < r := ha.trans_le hr.1
  have hr1 : r < 1 := hr.2.trans_lt hb
  have h1b : 0 < 1 - b := sub_pos.mpr hb
  have h1r : 1 - b ≤ 1 - r := sub_le_sub_left hr.2 1
  have h1r_pos : 0 < 1 - r := h1b.trans_le h1r
  set d : ℝ := equicorrelatedThresholdShift r c z
  have hB : |equicorrelatedSecondCoeffB r d| ≤ 3 / (2 * a * (1 - b)) := by
    rw [equicorrelatedSecondCoeffB_def, abs_div, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * r * (1 - r))]
    exact div_le_div₀ zero_le_three
      ((mul_le_of_le_one_right (abs_nonneg _)
        (by simpa using abs_cdf_gaussianReal_zero_one_pow_le_one d 1)).trans
        (abs_le.mpr ⟨by linarith, by linarith⟩))
      (by positivity) (mul_le_mul (by linarith [hr.1]) h1r h1b.le (by positivity))
  rw [abs_mul, abs_mul (equicorrelatedSecondCoeffB r d)]
  exact (mul_le_mul (abs_nat_mul_cdf_pow_mul_pdf_le n (n - 2) d)
    (mul_le_mul hB (abs_equicorrelatedShiftDeriv_le_on_Icc ha hb hr c z) (abs_nonneg _)
      (by positivity)) (by positivity) (Nat.cast_nonneg (α := ℝ) n)).trans_eq (by ring)

private lemma abs_secondPiece3_le_on_Icc (n : ℕ) {a b r : ℝ} (ha : 0 < a) (hb : b < 1)
    (hr : r ∈ Set.Icc a b) (c z : ℝ) :
    |(n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift r c z) ^ (n - 2) *
      gaussianPDFReal 0 1 (equicorrelatedThresholdShift r c z) *
      equicorrelatedSecondCoeffC r c (equicorrelatedThresholdShift r c z)| ≤
      (n : ℝ) * (|c| / (4 * a * ((1 - b) * √(1 - b)))) := by
  have hr0 : 0 < r := ha.trans_le hr.1
  have h1b : 0 < 1 - b := sub_pos.mpr hb
  have h1r : 1 - b ≤ 1 - r := sub_le_sub_left hr.2 1
  have h1r_pos : 0 < 1 - r := h1b.trans_le h1r
  set d : ℝ := equicorrelatedThresholdShift r c z
  have hC : |equicorrelatedSecondCoeffC r c d| ≤ |c| / (4 * a * ((1 - b) * √(1 - b))) := by
    rw [equicorrelatedSecondCoeffC_def, abs_div, abs_mul,
      abs_of_pos (by positivity : 0 < 4 * r * ((1 - r) * √(1 - r)))]
    exact div_le_div₀ (abs_nonneg c)
      (mul_le_of_le_one_right (abs_nonneg c)
        (by simpa using abs_cdf_gaussianReal_zero_one_pow_le_one d 1))
      (by positivity)
      (mul_le_mul (by linarith [hr.1])
        (mul_le_mul h1r (Real.sqrt_le_sqrt h1r) (Real.sqrt_nonneg _) h1r_pos.le)
        (by positivity) (by positivity))
  rw [abs_mul]
  exact mul_le_mul (abs_nat_mul_cdf_pow_mul_pdf_le n (n - 2) d) hC (abs_nonneg _)
    (Nat.cast_nonneg (α := ℝ) n)

/-- Lebesgue integrability of the integrand of `Papers.arxiv_1908_02193.equicorrelatedSecondTerm1`
for
$\rho \in (0, 1)$. -/
theorem integrable_equicorrelatedSecondTerm1 (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (c : ℝ) :
    Integrable (fun z ↦
      (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ c z) *
          equicorrelatedShiftDeriv ρ c z ^ 2) * gaussianPDFReal 0 1 z) :=
  integrable_mul_pdf_of_gaussianReal ((integrable_sq_lin_abs_gaussianReal
    (|c| / (2 * ((1 - ρ) * √(1 - ρ)))) (1 / √ρ / (2 * ((1 - ρ) * √(1 - ρ))))).const_mul
    ((n : ℝ) * (|(n : ℝ) - 1| + 1)) |>.mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z ↦
      (Real.norm_eq_abs _).trans_le (abs_secondPiece1_le_on_Icc n hρ.1 hρ.2 ⟨le_rfl, le_rfl⟩ c z)))

/-- Lebesgue integrability of the integrand of `Papers.arxiv_1908_02193.equicorrelatedSecondTerm2`
for
$\rho \in (0, 1)$. -/
theorem integrable_equicorrelatedSecondTerm2 (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (c : ℝ) :
    Integrable (fun z ↦
      (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        (equicorrelatedSecondCoeffB ρ (equicorrelatedThresholdShift ρ c z) *
          equicorrelatedShiftDeriv ρ c z) * gaussianPDFReal 0 1 z) :=
  integrable_mul_pdf_of_gaussianReal ((integrable_lin_abs_gaussianReal
    (|c| / (2 * ((1 - ρ) * √(1 - ρ)))) (1 / √ρ / (2 * ((1 - ρ) * √(1 - ρ))))).const_mul
    ((n : ℝ) * (3 / (2 * ρ * (1 - ρ)))) |>.mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z ↦
      (Real.norm_eq_abs _).trans_le (abs_secondPiece2_le_on_Icc n hρ.1 hρ.2 ⟨le_rfl, le_rfl⟩ c z)))

/-- Lebesgue integrability of the integrand of `Papers.arxiv_1908_02193.equicorrelatedSecondTerm3`
for
$\rho \in (0, 1)$. -/
theorem integrable_equicorrelatedSecondTerm3 (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (c : ℝ) :
    Integrable (fun z ↦
      (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        equicorrelatedSecondCoeffC ρ c (equicorrelatedThresholdShift ρ c z) *
        gaussianPDFReal 0 1 z) :=
  integrable_mul_pdf_of_gaussianReal ((integrable_const
    ((n : ℝ) * (|c| / (4 * ρ * ((1 - ρ) * √(1 - ρ)))))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z ↦
      (Real.norm_eq_abs _).trans_le (abs_secondPiece3_le_on_Icc n hρ.1 hρ.2 ⟨le_rfl, le_rfl⟩ c z)))

/-- Parametric second derivative (`HasDerivAt` of `deriv`) of
`Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb` on $\rho \in (0, 1)$ for $n \ge 2$. -/
theorem hasDerivAt_deriv_equicorrelatedAcceptanceProb {n : ℕ} (hn : 2 ≤ n)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (c : ℝ) :
    HasDerivAt (deriv (fun r ↦ equicorrelatedAcceptanceProb n r c))
      (∫ z, (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ c z) *
          equicorrelatedShiftDeriv ρ c z ^ 2 +
        equicorrelatedSecondCoeffB ρ (equicorrelatedThresholdShift ρ c z) *
          equicorrelatedShiftDeriv ρ c z +
        equicorrelatedSecondCoeffC ρ c (equicorrelatedThresholdShift ρ c z)) *
        gaussianPDFReal 0 1 z) ρ := by
  let a : ℝ := ρ / 2
  let b : ℝ := (ρ + 1) / 2
  let u : ℝ := |c| / (2 * ((1 - b) * √(1 - b)))
  let v : ℝ := 1 / √a / (2 * ((1 - b) * √(1 - b)))
  have ha_pos : 0 < a := by dsimp only [a]; linarith [hρ.1]
  have hb_lt : b < 1 := by dsimp only [b]; linarith [hρ.2]
  have hρ_mem : ρ ∈ Set.Icc a b :=
    ⟨by dsimp only [a]; linarith [hρ.1], by dsimp only [b]; linarith [hρ.2]⟩
  let F₂ : ℝ → ℝ → ℝ := fun r z ↦
    (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift r c z) ^ (n - 2) *
      gaussianPDFReal 0 1 (equicorrelatedThresholdShift r c z) *
      (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift r c z) *
        equicorrelatedShiftDeriv r c z ^ 2 +
      equicorrelatedSecondCoeffB r (equicorrelatedThresholdShift r c z) *
        equicorrelatedShiftDeriv r c z +
      equicorrelatedSecondCoeffC r c (equicorrelatedThresholdShift r c z))
  have hparam := hasDerivAt_integral_gaussianReal_on_Ioo
    (F := fun r z ↦
      (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift r c z) ^ (n - 1) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift r c z) *
        equicorrelatedShiftDeriv r c z)
    (F' := F₂) hρ (fun r ↦ by fun_prop) (by dsimp only [F₂]; fun_prop)
    (((integrable_lin_abs_gaussianReal u v).const_mul (n : ℝ)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]; dsimp only [u, v]; rw [abs_mul]
        exact mul_le_mul (abs_nat_mul_cdf_pow_mul_pdf_le n (n - 1) _)
          (abs_equicorrelatedShiftDeriv_le_on_Icc ha_pos hb_lt hρ_mem c z) (abs_nonneg _)
          (Nat.cast_nonneg (α := ℝ) n)))
    ((((integrable_sq_lin_abs_gaussianReal u v).const_mul
      ((n : ℝ) * (|(n : ℝ) - 1| + 1))).add
      ((integrable_lin_abs_gaussianReal u v).const_mul
        ((n : ℝ) * (3 / (2 * a * (1 - b)))))).add
      (integrable_const ((n : ℝ) * (|c| / (4 * a * ((1 - b) * √(1 - b)))))))
    (fun z r hr ↦ by
      dsimp only [F₂, u, v]; rw [mul_add, mul_add]
      exact (abs_add_three _ _ _).trans (add_le_add_three
        (abs_secondPiece1_le_on_Icc n ha_pos hb_lt hr c z)
        (abs_secondPiece2_le_on_Icc n ha_pos hb_lt hr c z)
        (abs_secondPiece3_le_on_Icc n ha_pos hb_lt hr c z)))
    (fun z r hr ↦ hasDerivAt_firstDerivIntegrand hn hr c z)
  have hderiv_val : ∫ z, F₂ ρ z ∂gaussianReal 0 1 = ∫ z, F₂ ρ z * gaussianPDFReal 0 1 z := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  rw [hderiv_val] at hparam
  refine hparam.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hρ] with r hr
  exact deriv_equicorrelatedAcceptanceProb (by omega : 1 ≤ n) hr c

/-- Pointwise second derivative of `Papers.arxiv_1908_02193.equicorrelatedAcceptanceProb` on
$\rho \in (0, 1)$ for $n \ge 2$ in Lebesgue-density integral form. -/
theorem deriv2_equicorrelatedAcceptanceProb {n : ℕ} (hn : 2 ≤ n)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (c : ℝ) :
    deriv^[2] (fun r ↦ equicorrelatedAcceptanceProb n r c) ρ =
      ∫ z, (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ c z) *
          equicorrelatedShiftDeriv ρ c z ^ 2 +
        equicorrelatedSecondCoeffB ρ (equicorrelatedThresholdShift ρ c z) *
          equicorrelatedShiftDeriv ρ c z +
        equicorrelatedSecondCoeffC ρ c (equicorrelatedThresholdShift ρ c z)) *
        gaussianPDFReal 0 1 z := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (hasDerivAt_deriv_equicorrelatedAcceptanceProb hn hρ c).deriv

/-- Decomposition of the second derivative $H_n''(\rho, c)$ on $\rho \in (0, 1)$ for $n \ge 2$ into
its three Lebesgue-density integral pieces. -/
theorem deriv2_equicorrelatedAcceptanceProb_eq_add_terms {n : ℕ} (hn : 2 ≤ n)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (c : ℝ) :
    deriv^[2] (fun r ↦ equicorrelatedAcceptanceProb n r c) ρ =
      equicorrelatedSecondTerm1 n ρ c + equicorrelatedSecondTerm2 n ρ c +
        equicorrelatedSecondTerm3 n ρ c := by
  have h1 := integrable_equicorrelatedSecondTerm1 n hρ c
  have h2 := integrable_equicorrelatedSecondTerm2 n hρ c
  have h3 := integrable_equicorrelatedSecondTerm3 n hρ c
  have h12 : Integrable (fun z ↦
      (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
          (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ c z) *
            equicorrelatedShiftDeriv ρ c z ^ 2) * gaussianPDFReal 0 1 z +
        (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
          (equicorrelatedSecondCoeffB ρ (equicorrelatedThresholdShift ρ c z) *
            equicorrelatedShiftDeriv ρ c z) * gaussianPDFReal 0 1 z) := h1.add h2
  rw [deriv2_equicorrelatedAcceptanceProb hn hρ c, equicorrelatedSecondTerm1_def,
    equicorrelatedSecondTerm2_def, equicorrelatedSecondTerm3_def,
    ← integral_add h1 h2, ← integral_add h12 h3]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; ring)

/-- Standard normal expectation representation of the second derivative $H_n''(\rho, c)$ on
$\rho \in (0, 1)$ for $n \ge 2$. -/
theorem deriv2_equicorrelatedAcceptanceProb_eq_gaussianReal {n : ℕ} (hn : 2 ≤ n)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (c : ℝ) :
    deriv^[2] (fun r ↦ equicorrelatedAcceptanceProb n r c) ρ =
      ∫ z, (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ c z) *
          equicorrelatedShiftDeriv ρ c z ^ 2 +
        equicorrelatedSecondCoeffB ρ (equicorrelatedThresholdShift ρ c z) *
          equicorrelatedShiftDeriv ρ c z +
        equicorrelatedSecondCoeffC ρ c (equicorrelatedThresholdShift ρ c z))
        ∂gaussianReal 0 1 := by
  rw [deriv2_equicorrelatedAcceptanceProb hn hρ c,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

/-- Tail-probability representation of the second derivative $H_n''(\rho, c)$ on $\rho \in (0, 1)$
for $n \ge 2$ in terms of $1 - Q(d)$. -/
theorem deriv2_equicorrelatedAcceptanceProb_eq_one_sub_gaussianQ {n : ℕ} (hn : 2 ≤ n)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (c : ℝ) :
    deriv^[2] (fun r ↦ equicorrelatedAcceptanceProb n r c) ρ =
      ∫ z, (n : ℝ) * (1 - gaussianQ (equicorrelatedThresholdShift ρ c z)) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
        (equicorrelatedSecondCoeffA n (equicorrelatedThresholdShift ρ c z) *
          equicorrelatedShiftDeriv ρ c z ^ 2 +
        equicorrelatedSecondCoeffB ρ (equicorrelatedThresholdShift ρ c z) *
          equicorrelatedShiftDeriv ρ c z +
        equicorrelatedSecondCoeffC ρ c (equicorrelatedThresholdShift ρ c z)) *
        gaussianPDFReal 0 1 z := by
  rw [deriv2_equicorrelatedAcceptanceProb hn hρ c]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [show cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) =
    1 - gaussianQ (equicorrelatedThresholdShift ρ c z) by
      linarith [gaussianQ_eq_one_sub_cdf (equicorrelatedThresholdShift ρ c z)]]

/-- For every $n \in \mathbb{N}$ and $c \in \mathbb{R}$, the first derivative
$\rho \mapsto H_n'(\rho, c)$ is differentiable on $(0, 1)$. -/
theorem differentiableOn_deriv_equicorrelatedAcceptanceProb (n : ℕ) (c : ℝ) :
    DifferentiableOn ℝ (deriv (fun r ↦ equicorrelatedAcceptanceProb n r c)) (Set.Ioo 0 1) := by
  rcases n with _ | _ | m
  · simp only [equicorrelatedAcceptanceProb_zero_dim, deriv_const']; exact differentiableOn_const 0
  · refine (differentiableOn_const (0 : ℝ)).congr fun ρ hρ ↦ ?_
    have heq : (fun r ↦ equicorrelatedAcceptanceProb 1 r c) =ᶠ[𝓝 ρ] fun _ ↦ 1 - gaussianQ c := by
      filter_upwards [isOpen_Ioo.mem_nhds hρ] with r hr
      exact equicorrelatedAcceptanceProb_one_dim ⟨hr.1.le, hr.2.le⟩ c
    rw [heq.deriv_eq, deriv_const]
  · exact fun ρ hρ ↦ (hasDerivAt_deriv_equicorrelatedAcceptanceProb (by omega : 2 ≤ m + 2) hρ c
      |>.differentiableAt.differentiableWithinAt)

/-! ### Stein–Plackett identity, strict monotonicity, and boundary blow-up as $\rho \to 1^-$ -/

/-- **Stein–Plackett first-derivative identity** for the simultaneous acceptance probability: for
$n \ge 2$ and $\rho \in (0, 1)$,
$H_n'(\rho, c) = \frac{n(n - 1)}{2(1 - \rho)} \int_{\mathbb{R}} \Phi(d)^{n-2} \phi(d)^2 \phi(z)\,
\mathrm{d}z$. -/
theorem deriv_equicorrelatedAcceptanceProb_eq_plackett {n : ℕ} (hn : 2 ≤ n)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (c : ℝ) :
    deriv (fun r ↦ equicorrelatedAcceptanceProb n r c) ρ =
      ((n : ℝ) * (n - 1) / (2 * (1 - ρ))) *
        ∫ z, cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) ^ 2 *
          gaussianPDFReal 0 1 z := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hsρ : √ρ ≠ 0 := (Real.sqrt_pos.mpr hρ.1).ne'
  have hs1ρ : √(1 - ρ) ≠ 0 := (Real.sqrt_pos.mpr h1ρ).ne'
  let ψ : ℝ → ℝ := fun x ↦ cdf (gaussianReal 0 1) x ^ (n - 1) * gaussianPDFReal 0 1 x
  have hψ_smooth : ContDiff ℝ 1 ψ :=
    ((TauCeti.Probability.contDiff_cdf_gaussianReal (n := 1) 0 one_ne_zero).pow (n - 1)).mul
      (TauCeti.Probability.contDiff_gaussianPDFReal (n := (1 : WithTop ℕ∞)) 0 1)
  have hψ_deriv (x : ℝ) : deriv ψ x =
      ((n : ℝ) - 1) * cdf (gaussianReal 0 1) x ^ (n - 2) * gaussianPDFReal 0 1 x ^ 2 -
        x * ψ x := by
    refine (hasDerivAt_cdf_pow_mul_pdf hn x).deriv.trans ?_
    have hpow_split : cdf (gaussianReal 0 1) x ^ (n - 1) =
        cdf (gaussianReal 0 1) x ^ (n - 2) * cdf (gaussianReal 0 1) x := by
      rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    dsimp only [ψ]
    rw [equicorrelatedSecondCoeffA_def, hpow_split]; ring
  have hψ_abs (x : ℝ) : |ψ x| ≤ 1 := by
    dsimp only [ψ]; rw [abs_mul]
    exact mul_le_one_of_nonneg (abs_nonneg _) (abs_cdf_gaussianReal_zero_one_pow_le_one x (n - 1))
      (abs_gaussianPDFReal_zero_one_le_one x)
  have hxψ_abs (x : ℝ) : |x * ψ x| ≤ 1 := by
    dsimp only [ψ]
    rw [show x * (cdf (gaussianReal 0 1) x ^ (n - 1) * gaussianPDFReal 0 1 x) =
      cdf (gaussianReal 0 1) x ^ (n - 1) * (x * gaussianPDFReal 0 1 x) by ring, abs_mul]
    exact mul_le_one_of_nonneg (abs_nonneg _) (abs_cdf_gaussianReal_zero_one_pow_le_one x (n - 1))
      (abs_mul_gaussianPDFReal_zero_one_le_one x)
  have hψ'_abs (x : ℝ) : |deriv ψ x| ≤ (n : ℝ) := by
    rw [hψ_deriv x]
    have hn1_nonneg : 0 ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      linarith
    have hterm1 : |((n : ℝ) - 1) * cdf (gaussianReal 0 1) x ^ (n - 2) *
        gaussianPDFReal 0 1 x ^ 2| ≤ (n : ℝ) - 1 := by
      rw [mul_assoc, abs_mul, abs_of_nonneg hn1_nonneg, abs_mul,
        abs_of_nonneg (sq_nonneg (gaussianPDFReal 0 1 x))]
      exact mul_le_of_le_one_right hn1_nonneg
        (mul_le_one_of_nonneg (abs_nonneg _) (abs_cdf_gaussianReal_zero_one_pow_le_one x (n - 2))
          (pow_le_one₀ (gaussianPDFReal_nonneg 0 1 x) (gaussianPDFReal_zero_one_le_one x)))
    exact (abs_sub _ _).trans ((add_le_add hterm1 (hxψ_abs x)).trans_eq (sub_add_cancel _ _))
  set a : ℝ := c / √(1 - ρ)
  set s : ℝ := √ρ / √(1 - ρ)
  have hshift_eq (z : ℝ) : equicorrelatedThresholdShift ρ c z = a + s * z := by
    rw [equicorrelatedThresholdShift_def]; dsimp only [a, s]; ring
  have hibp := TauCeti.Probability.integral_mul_comp_affine_gaussianReal
    hψ_smooth hψ_abs hψ'_abs a s
  have haff_cont : Continuous (fun z : ℝ ↦ a + s * z) := by fun_prop
  have hint1 : Integrable (fun z ↦ (a + s * z) * ψ (a + s * z)) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).mono'
      (haff_cont.mul (hψ_smooth.continuous.comp haff_cont)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (hxψ_abs (a + s * z)))
  have hint2 : Integrable (fun z ↦ z * ψ (a + s * z)) (gaussianReal 0 1) :=
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono'
      (continuous_id.mul (hψ_smooth.continuous.comp haff_cont)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg z) (hψ_abs (a + s * z)))
  have hint_deriv : Integrable (fun z ↦ deriv ψ (a + s * z)) (gaussianReal 0 1) :=
    (integrable_const (n : ℝ)).mono'
      ((hψ_smooth.continuous_deriv le_rfl).comp haff_cont).aestronglyMeasurable
      (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (hψ'_abs (a + s * z)))
  rw [deriv_equicorrelatedAcceptanceProb (by omega : 1 ≤ n) hρ c]
  have hsplit_int :
      (∫ z, (n : ℝ) * cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 1) *
          gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) *
          equicorrelatedShiftDeriv ρ c z ∂gaussianReal 0 1) =
        ((n : ℝ) / (2 * (1 - ρ))) * (∫ z, (a + s * z) * ψ (a + s * z) ∂gaussianReal 0 1) +
        ((n : ℝ) / (2 * √ρ * √(1 - ρ))) * (∫ z, z * ψ (a + s * z) ∂gaussianReal 0 1) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint1.const_mul _) (hint2.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [ψ]; rw [equicorrelatedShiftDeriv_eq_shift_add hρ c z, hshift_eq z]; ring
  have hs_mul : ((n : ℝ) / (2 * √ρ * √(1 - ρ))) * s = (n : ℝ) / (2 * (1 - ρ)) := by
    have h1ρ_ne : 1 - ρ ≠ 0 := h1ρ.ne'
    dsimp only [s]; field_simp; rw [Real.sq_sqrt h1ρ.le]
  rw [hsplit_int, hibp, ← mul_assoc, hs_mul, ← mul_add, ← integral_add hint1 hint_deriv]
  have hcancel : (∫ z, ((a + s * z) * ψ (a + s * z) + deriv ψ (a + s * z)) ∂gaussianReal 0 1) =
      ((n : ℝ) - 1) * ∫ z, cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) ^ 2 *
        gaussianPDFReal 0 1 z := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [smul_eq_mul, hψ_deriv (a + s * z), ← hshift_eq z]; ring
  rw [hcancel]; ring

private lemma integrable_plackett_integrand (n : ℕ) (ρ c : ℝ) :
    Integrable (fun z ↦
      cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
        gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) ^ 2 *
        gaussianPDFReal 0 1 z) :=
  integrable_mul_pdf_of_gaussianReal ((integrable_const (1 : ℝ)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (gaussianPDFReal 0 1 _))]
      exact mul_le_one_of_nonneg (abs_nonneg _)
        (abs_cdf_gaussianReal_zero_one_pow_le_one _ (n - 2))
        (pow_le_one₀ (gaussianPDFReal_nonneg 0 1 _) (gaussianPDFReal_zero_one_le_one _))))

/-- For $n \ge 2$ and $\rho \in (0, 1)$, the derivative $H_n'(\rho, c)$ is strictly positive for
every threshold $c \in \mathbb{R}$. -/
theorem deriv_equicorrelatedAcceptanceProb_pos {n : ℕ} (hn : 2 ≤ n)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) (c : ℝ) :
    0 < deriv (fun r ↦ equicorrelatedAcceptanceProb n r c) ρ := by
  rw [deriv_equicorrelatedAcceptanceProb_eq_plackett hn hρ c]
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hn_pos : 0 < (n : ℝ) * ((n : ℝ) - 1) / (2 * (1 - ρ)) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hnum : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
    positivity
  refine mul_pos hn_pos ?_
  let g : ℝ → ℝ := fun z ↦
    cdf (gaussianReal 0 1) (equicorrelatedThresholdShift ρ c z) ^ (n - 2) *
      gaussianPDFReal 0 1 (equicorrelatedThresholdShift ρ c z) ^ 2 * gaussianPDFReal 0 1 z
  have hg_pos (z : ℝ) : 0 < g z := by
    dsimp only [g]
    have hcdf := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero
      (equicorrelatedThresholdShift ρ c z)
    have hφ1 := gaussianPDFReal_pos 0 1 (equicorrelatedThresholdShift ρ c z) one_ne_zero
    have hφ2 := gaussianPDFReal_pos 0 1 z one_ne_zero
    positivity
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z ↦ (hg_pos z).le)
    (integrable_plackett_integrand n ρ c),
    (Set.eq_univ_iff_forall.mpr fun z ↦ (hg_pos z).ne' : Function.support g = Set.univ),
    Real.volume_univ]
  exact ENNReal.zero_lt_top

/-- For $n \ge 2$ and every threshold $c \in \mathbb{R}$, the simultaneous acceptance probability
$\rho \mapsto H_n(\rho, c)$ is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn_equicorrelatedAcceptanceProb {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    StrictMonoOn (fun ρ ↦ equicorrelatedAcceptanceProb n ρ c) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (continuousOn_equicorrelatedAcceptanceProb (by omega : 0 < n) c) fun ρ hρ ↦ ?_
  rw [interior_Icc] at hρ
  exact deriv_equicorrelatedAcceptanceProb_pos hn hρ c

/-- For $n \ge 2$ and every threshold $c \in \mathbb{R}$, the family-wise error rate
$\rho \mapsto \mathrm{FWER}_n(\rho, c)$ is strictly decreasing on $[0, 1]$. -/
theorem strictAntiOn_equicorrelatedFWER {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    StrictAntiOn (fun ρ ↦ equicorrelatedFWER n ρ c) (Set.Icc 0 1) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  dsimp only
  rw [equicorrelatedFWER_eq_one_sub_acceptanceProb, equicorrelatedFWER_eq_one_sub_acceptanceProb]
  linarith [strictMonoOn_equicorrelatedAcceptanceProb hn c hρ₁ hρ₂ hlt]

end Papers.arxiv_1908_02193
