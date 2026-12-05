module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Madhuri Patil, Sachin Bhalekar, "Analysis of solution trajectories of linear fractional order
systems", arXiv:1904.08715v1, https://arxiv.org/abs/1904.08715v1 (Pramana 94.1 (2020): 1-14,
DOI: 10.1007/s12043-020-01951-8). Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_1904_08715.MittagLefflerMatrix

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rotation Angle, Parameter Continuity, and Section 6 Bifurcation Configurations

Formalizes the rotation angle $\theta = \cos^{-1}(\mathrm{Re}(E_\alpha((a + i b) t_1^\alpha)) /
\lvert E_\alpha((a + i b) t_1^\alpha)\rvert)$ from the polar factorization in Theorem 4.2
(`\label{Thm 3,4.2}`) and the parameter-variation and bifurcation configurations of Section 6 of
Madhuri Patil and Sachin Bhalekar, *Analysis of solution trajectories of linear fractional order
systems* (`arXiv:1904.08715`, `1.tex`).

## Main declarations

- **Rotation angle and polar matrix reconstruction** (`Matrix`):
  - `rotationAngle`, `rotationAngle_def`, `rotationAngle_eq_arccos_cpow`:
    definition of the rotation angle and agreement with complex exponentiation for $t_1 \ge 0$.
  - `rotationAngle_nonneg`, `rotationAngle_le_pi`, `cos_rotationAngle`,
    `sin_rotationAngle`: range bounds $[0, \pi]$ and trigonometric evaluations.
  - `rotScaleMat2_cos_sin_rotationAngle`, `rotScaleMat2_cos_sin_neg_rotationAngle`,
    `rotScaleMat3_cos_sin_rotationAngle`, `rotScaleMat3_cos_sin_neg_rotationAngle`,
    `rotScaleMat2_rotationAngle_mem_orthogonalGroup`,
    `rotScaleMat3_rotationAngle_mem_orthogonalGroup`,
    `mittagLefflerOne_smul_rotScaleMat2_eq_mul_of_im_nonneg`,
    `mittagLefflerOne_smul_rotScaleMat2_eq_mul_of_im_nonpos`,
    `mittagLefflerOne_smul_rotScaleMat3_eq_mul_of_im_nonneg`,
    `mittagLefflerOne_smul_rotScaleMat3_eq_mul_of_im_nonpos`:
    2D and 3D orthogonal rotation-matrix reconstruction and polar factorization of
    $E_\alpha(t_1^\alpha A)$.
- **Parameter continuity in the fractional order $\alpha$ and classical limit** (`Matrix`):
  - `continuousOn_mittagLefflerOne_order`,
    `continuousOn_mittagLefflerOne_order_Ioi`,
    `continuousAt_mittagLefflerOne_order`, `continuousOn_rotationAngle`:
    uniform-series continuity of $\alpha \mapsto E_\alpha((a + i b) t_1^\alpha)$ on compact
    subintervals $[\alpha_0, \alpha_1] \subset (0, \infty)$ and on $(0, \infty)$, and continuity
    of $\alpha \mapsto \theta(\alpha)$ away from zeros of $E_\alpha((a + i b) t_1^\alpha)$.
  - `rotationAngle_one`, `rotationAngle_one_of_mem_Icc`,
    `tendsto_rotationAngle_one`: classical evaluation at $\alpha = 1$ and limit
    $\lim_{\alpha \to 1} \theta(\alpha) = \cos^{-1}(\cos(b t_1))$.
- **Section 6 bifurcation configurations** (`Matrix`):
  - `bifurcationSampleA`, `bifurcationSampleB`,
    `bifurcationApproxPeakAlpha`: numerical slice parameters from Section 6 `(i)`.
  - `bifurcationMaxAngleApproxLine`: empirical regression line `(3.33)` from Section 6
    `(ii)`.

## Source correspondence

- `1.tex`:
  - Proof of `\label{Thm 3,4.2}` (eq. line 592, lines 564–594) and `\label{Lem 3,4.2}` (lines
    355–384): `rotationAngle`, `cos_rotationAngle`, `sin_rotationAngle`,
    `rotScaleMat2_cos_sin_rotationAngle`, `rotScaleMat2_cos_sin_neg_rotationAngle`,
    `rotScaleMat3_cos_sin_rotationAngle`, `rotScaleMat3_cos_sin_neg_rotationAngle`,
    `mittagLefflerOne_smul_rotScaleMat3_eq_mul_of_im_nonneg`,
    `mittagLefflerOne_smul_rotScaleMat3_eq_mul_of_im_nonpos`.
  - Section 6 (`\section{Bifurcation Analysis}`, lines 807–839):
    - Parameter dependence of $\theta$ on $\alpha \in (0, 1)$ and classical limit $\alpha = 1$:
      `continuousOn_mittagLefflerOne_order`, `continuousOn_rotationAngle`,
      `rotationAngle_one`, `tendsto_rotationAngle_one`.
    - Part `(i)` (lines 812–820, Fig. 6.1): `bifurcationSampleA`,
      `bifurcationSampleB`, `bifurcationApproxPeakAlpha`,
      `rotationAngle_one_bifurcationSample`.
    - Part `(ii)` (lines 821–838, eq. `(3.33)`): `bifurcationMaxAngleApproxLine`,
      `bifurcationMaxAngleApproxLine_strictMono`,
      `bifurcationMaxAngleApproxLine_pos_iff`.

## Scope notes

- In Theorem `\label{Thm 3,4.2}` (`1.tex` line 592), the angle is stated as
  $\theta = \cos^{-1}(\mathrm{Re}(w) / \lvert w\rvert)$ with $w = E_\alpha((a + i b) t_1^\alpha)$.
  Because $\cos^{-1}$ takes values in $[0, \pi]$, $\sin\theta =
  \lvert \mathrm{Im}(w)\rvert / \lvert w\rvert \ge 0$; thus the orthogonal block $V$ equals the
  counterclockwise rotation by $+\theta$ when $\mathrm{Im}(w) \ge 0$ and by $-\theta$ when
  $\mathrm{Im}(w) \le 0$.
- In Section 6 (`1.tex` lines 820 and 838), the local-maximum location $\alpha \approx 0.06144$ and
  the straight-line fit `(3.33)` $b = -0.0066 + 2.9128\,\alpha$ are empirical numerical
  observations from Figs. 6.1–6.3; they are formalized here as exact rational parameter
  configurations without claiming an analytic proof of the numerical optimization fit.
-/

@[expose] public section

open Filter Set
open scoped Real Topology

namespace Papers.arxiv_1904_08715

open Matrix

/-! ### Rotation Angle Definition and Trigonometric Properties -/

section RotationAngle

/-- Rotation angle
$\theta = \cos^{-1}\!\left(\frac{\mathrm{Re}(E_\alpha((a + i b) t_1^\alpha))}
{\lvert E_\alpha((a + i b) t_1^\alpha)\rvert}\right)$
associated to the canonical $2 \times 2$ or $3 \times 3$ Mittag-Leffler transition matrix
$E_\alpha(t_1^\alpha A)$ with complex-conjugate eigenvalues $a \pm i b$. -/
noncomputable def rotationAngle (α a b t₁ : ℝ) : ℝ :=
  Real.arccos
    ((Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))).re /
      ‖Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖)

/-- Definitional unfolding of `rotationAngle`. -/
lemma rotationAngle_def (α a b t₁ : ℝ) :
    rotationAngle α a b t₁ =
      Real.arccos
        ((Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))).re /
          ‖Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖) :=
  rfl

/-- For $t_1 \ge 0$, `rotationAngle` agrees with using complex exponentiation
`(t₁ : ℂ) ^ (α : ℂ)` inside `Complex.mittagLefflerOne`. -/
theorem rotationAngle_eq_arccos_cpow (α a b : ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    rotationAngle α a b t₁ =
      Real.arccos
        ((Complex.mittagLefflerOne α ((a + b * Complex.I) * (t₁ : ℂ) ^ (α : ℂ))).re /
          ‖Complex.mittagLefflerOne α ((a + b * Complex.I) * (t₁ : ℂ) ^ (α : ℂ))‖) := by
  rw [rotationAngle_def, Complex.ofReal_cpow ht₁ α]

/-- The rotation angle `rotationAngle α a b t₁` is always nonnegative. -/
theorem rotationAngle_nonneg (α a b t₁ : ℝ) : 0 ≤ rotationAngle α a b t₁ :=
  Real.arccos_nonneg _

/-- The rotation angle `rotationAngle α a b t₁` is always at most $\pi$. -/
theorem rotationAngle_le_pi (α a b t₁ : ℝ) : rotationAngle α a b t₁ ≤ π :=
  Real.arccos_le_pi _

/-- When $w = E_\alpha((a + i b) t_1^\alpha) \neq 0$,
$\cos(\mathrm{rotationAngle}\,\alpha\,a\,b\,t_1) = \mathrm{Re}(w) / \lVert w\rVert$. -/
theorem cos_rotationAngle {α a b t₁ : ℝ}
    (hw : Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ≠ 0) :
    Real.cos (rotationAngle α a b t₁) =
      (Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))).re /
        ‖Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖ := by
  let w : ℂ := Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have habs : |w.re / ‖w‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hnorm_pos, div_le_one hnorm_pos]
    exact Complex.abs_re_le_norm w
  rw [rotationAngle_def]
  exact Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2

/-- When $w = E_\alpha((a + i b) t_1^\alpha) \neq 0$,
$\sin(\mathrm{rotationAngle}\,\alpha\,a\,b\,t_1) = \lvert \mathrm{Im}(w)\rvert / \lVert w\rVert$. -/
theorem sin_rotationAngle {α a b t₁ : ℝ}
    (hw : Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ≠ 0) :
    Real.sin (rotationAngle α a b t₁) =
      |(Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))).im| /
        ‖Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖ := by
  let w : ℂ := Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hsq : 1 - (w.re / ‖w‖) ^ 2 = (|w.im| / ‖w‖) ^ 2 := by
    rw [div_pow, div_pow, sq_abs, one_sub_div (pow_ne_zero 2 hnorm_pos.ne'),
      Complex.sq_norm_sub_sq_re w]
  rw [rotationAngle_def, Real.sin_arccos]
  change Real.sqrt (1 - (w.re / ‖w‖) ^ 2) = |w.im| / ‖w‖
  rw [hsq, Real.sqrt_sq (div_nonneg (abs_nonneg w.im) hnorm_pos.le)]

end RotationAngle

/-! ### 2D and 3D Rotation-Matrix Reconstruction and Polar Factorization -/

section PolarReconstruction

/-- Reconstruction of the normalized $2 \times 2$ rotation block from
`rotationAngle` when $\mathrm{Im}(E_\alpha((a + i b) t_1^\alpha)) \ge 0$. -/
theorem rotScaleMat2_cos_sin_rotationAngle {α a b t₁ : ℝ}
    (hw : Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ≠ 0)
    (him : 0 ≤ (Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))).im) :
    rotScaleMat2 (Real.cos (rotationAngle α a b t₁)) (Real.sin (rotationAngle α a b t₁)) =
      rotScaleMat2
        ((Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))).re /
          ‖Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖)
        ((Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))).im /
          ‖Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖) := by
  rw [cos_rotationAngle hw, sin_rotationAngle hw, abs_of_nonneg him]

/-- Reconstruction of the normalized $2 \times 2$ rotation block from
`-rotationAngle` when $\mathrm{Im}(E_\alpha((a + i b) t_1^\alpha)) \le 0$. -/
theorem rotScaleMat2_cos_sin_neg_rotationAngle {α a b t₁ : ℝ}
    (hw : Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ≠ 0)
    (him : (Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))).im ≤ 0) :
    rotScaleMat2 (Real.cos (-rotationAngle α a b t₁)) (Real.sin (-rotationAngle α a b t₁)) =
      rotScaleMat2
        ((Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))).re /
          ‖Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖)
        ((Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))).im /
          ‖Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖) := by
  rw [Real.cos_neg, Real.sin_neg, cos_rotationAngle hw, sin_rotationAngle hw,
    abs_of_nonpos him, neg_div, neg_neg]

/-- Reconstruction of the normalized $3 \times 3$ rotation block about the third coordinate axis
from `rotationAngle` when $\mathrm{Im}(E_\alpha((a + i b) t_1^\alpha)) \ge 0$. -/
theorem rotScaleMat3_cos_sin_rotationAngle {α a b t₁ : ℝ}
    (hw : Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ≠ 0)
    (him : 0 ≤ (Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))).im) :
    rotScaleMat3 (Real.cos (rotationAngle α a b t₁)) (Real.sin (rotationAngle α a b t₁)) 1 =
      rotScaleMat3
        ((Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))).re /
          ‖Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖)
        ((Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))).im /
          ‖Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖)
        1 := by
  rw [cos_rotationAngle hw, sin_rotationAngle hw, abs_of_nonneg him]

/-- Reconstruction of the normalized $3 \times 3$ rotation block about the third coordinate axis
from `-rotationAngle` when $\mathrm{Im}(E_\alpha((a + i b) t_1^\alpha)) \le 0$. -/
theorem rotScaleMat3_cos_sin_neg_rotationAngle {α a b t₁ : ℝ}
    (hw : Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ≠ 0)
    (him : (Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))).im ≤ 0) :
    rotScaleMat3 (Real.cos (-rotationAngle α a b t₁)) (Real.sin (-rotationAngle α a b t₁)) 1 =
      rotScaleMat3
        ((Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))).re /
          ‖Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖)
        ((Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))).im /
          ‖Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖)
        1 := by
  rw [Real.cos_neg, Real.sin_neg, cos_rotationAngle hw, sin_rotationAngle hw,
    abs_of_nonpos him, neg_div, neg_neg]

/-- The $2 \times 2$ rotation matrix built from `rotationAngle` lies in $O(2)$. -/
theorem rotScaleMat2_rotationAngle_mem_orthogonalGroup (α a b t₁ : ℝ) :
    rotScaleMat2 (Real.cos (rotationAngle α a b t₁)) (Real.sin (rotationAngle α a b t₁)) ∈
      orthogonalGroup (Fin 2) ℝ :=
  rotScaleMat2_mem_orthogonalGroup (Real.cos_sq_add_sin_sq (rotationAngle α a b t₁))

/-- The $3 \times 3$ $Z$-axis rotation matrix built from `rotationAngle` lies in
$O(3)$. -/
theorem rotScaleMat3_rotationAngle_mem_orthogonalGroup (α a b t₁ : ℝ) :
    rotScaleMat3 (Real.cos (rotationAngle α a b t₁)) (Real.sin (rotationAngle α a b t₁)) 1 ∈
      orthogonalGroup (Fin 3) ℝ :=
  rotScaleMat3_mem_orthogonalGroup (Real.cos_sq_add_sin_sq (rotationAngle α a b t₁))

private lemma ofReal_rpow_mul_add_mul_I (a b t₁ α : ℝ) :
    (((t₁ ^ α * a : ℝ) : ℂ) + ((t₁ ^ α * b : ℝ) : ℂ) * Complex.I) =
      (a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ) := by
  push_cast
  ring

private lemma rotScaleMat2_norm_mul_div (w : ℂ) (hw : w ≠ 0) :
    rotScaleMat2 ‖w‖ 0 * rotScaleMat2 (w.re / ‖w‖) (w.im / ‖w‖) = rotScaleMat2 w.re w.im := by
  have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  rw [rotScaleMat2_mul, zero_mul, zero_mul, sub_zero, add_zero,
    mul_div_cancel₀ _ hnorm, mul_div_cancel₀ _ hnorm]

private lemma rotScaleMat3_norm_mul_div (w : ℂ) (hw : w ≠ 0) (r : ℝ) :
    rotScaleMat3 ‖w‖ 0 r * rotScaleMat3 (w.re / ‖w‖) (w.im / ‖w‖) 1 =
      rotScaleMat3 w.re w.im r := by
  have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  rw [rotScaleMat3_mul, zero_mul, zero_mul, sub_zero, add_zero, mul_one,
    mul_div_cancel₀ _ hnorm, mul_div_cancel₀ _ hnorm]

/-- Polar scaling-rotation factorization of $E_\alpha(t_1^\alpha \mathrm{rotScaleMat2}(a, b))$
when $\alpha > 0$, $w \neq 0$, and $\mathrm{Im}(w) \ge 0$. -/
theorem mittagLefflerOne_smul_rotScaleMat2_eq_mul_of_im_nonneg {α : ℝ} (hα : 0 < α)
    (a b t₁ : ℝ)
    (hw : Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ≠ 0)
    (him : 0 ≤ (Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))).im) :
    mittagLefflerOne α ((t₁ ^ α) • rotScaleMat2 a b) =
      rotScaleMat2
          ‖Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖ 0 *
        rotScaleMat2 (Real.cos (rotationAngle α a b t₁))
          (Real.sin (rotationAngle α a b t₁)) := by
  rw [smul_rotScaleMat2, mittagLefflerOne_rotScaleMat2 hα, ofReal_rpow_mul_add_mul_I,
    rotScaleMat2_cos_sin_rotationAngle hw him, rotScaleMat2_norm_mul_div _ hw]

/-- Polar scaling-rotation factorization of $E_\alpha(t_1^\alpha \mathrm{rotScaleMat2}(a, b))$
when $\alpha > 0$, $w \neq 0$, and $\mathrm{Im}(w) \le 0$. -/
theorem mittagLefflerOne_smul_rotScaleMat2_eq_mul_of_im_nonpos {α : ℝ} (hα : 0 < α)
    (a b t₁ : ℝ)
    (hw : Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ≠ 0)
    (him : (Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))).im ≤ 0) :
    mittagLefflerOne α ((t₁ ^ α) • rotScaleMat2 a b) =
      rotScaleMat2
          ‖Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖ 0 *
        rotScaleMat2 (Real.cos (-rotationAngle α a b t₁))
          (Real.sin (-rotationAngle α a b t₁)) := by
  rw [smul_rotScaleMat2, mittagLefflerOne_rotScaleMat2 hα, ofReal_rpow_mul_add_mul_I,
    rotScaleMat2_cos_sin_neg_rotationAngle hw him, rotScaleMat2_norm_mul_div _ hw]

/-- Polar scaling-rotation factorization of
$E_\alpha(t_1^\alpha \mathrm{rotScaleMat3}(a, b, \lambda))$
when $\alpha > 0$, $w \neq 0$, and $\mathrm{Im}(w) \ge 0$. -/
theorem mittagLefflerOne_smul_rotScaleMat3_eq_mul_of_im_nonneg {α : ℝ} (hα : 0 < α)
    (a b lam t₁ : ℝ)
    (hw : Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ≠ 0)
    (him : 0 ≤ (Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))).im) :
    mittagLefflerOne α ((t₁ ^ α) • rotScaleMat3 a b lam) =
      rotScaleMat3
          ‖Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖ 0
          (Real.mittagLefflerOne α (lam * t₁ ^ α)) *
        rotScaleMat3 (Real.cos (rotationAngle α a b t₁))
          (Real.sin (rotationAngle α a b t₁)) 1 := by
  rw [smul_rotScaleMat3, mittagLefflerOne_rotScaleMat3 hα, ofReal_rpow_mul_add_mul_I,
    rotScaleMat3_cos_sin_rotationAngle hw him, mul_comm (t₁ ^ α) lam,
    rotScaleMat3_norm_mul_div _ hw]

/-- Polar scaling-rotation factorization of
$E_\alpha(t_1^\alpha \mathrm{rotScaleMat3}(a, b, \lambda))$
when $\alpha > 0$, $w \neq 0$, and $\mathrm{Im}(w) \le 0$. -/
theorem mittagLefflerOne_smul_rotScaleMat3_eq_mul_of_im_nonpos {α : ℝ} (hα : 0 < α)
    (a b lam t₁ : ℝ)
    (hw : Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ≠ 0)
    (him : (Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))).im ≤ 0) :
    mittagLefflerOne α ((t₁ ^ α) • rotScaleMat3 a b lam) =
      rotScaleMat3
          ‖Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖ 0
          (Real.mittagLefflerOne α (lam * t₁ ^ α)) *
        rotScaleMat3 (Real.cos (-rotationAngle α a b t₁))
          (Real.sin (-rotationAngle α a b t₁)) 1 := by
  rw [smul_rotScaleMat3, mittagLefflerOne_rotScaleMat3 hα, ofReal_rpow_mul_add_mul_I,
    rotScaleMat3_cos_sin_neg_rotationAngle hw him, mul_comm (t₁ ^ α) lam,
    rotScaleMat3_norm_mul_div _ hw]

end PolarReconstruction

/-! ### Continuity in the Fractional Order $\alpha$ and Classical Limit $\alpha \to 1$ -/

section ContinuityAndClassicalLimit

private lemma complex_gamma_order_mul_nat (α : ℝ) (k : ℕ) :
    Complex.Gamma ((α : ℂ) * k + 1) = (Real.Gamma (α * (k : ℝ) + 1) : ℂ) := by
  rw [← Complex.Gamma_ofReal]
  push_cast
  rfl

/-- For any $\alpha_0 > 0$, $t_1 > 0$, and $a, b \in \mathbb{R}$, the order-parametrized map
$\alpha \mapsto E_\alpha((a + i b) t_1^\alpha)$ is continuous on the compact interval
$[\alpha_0, \alpha_1]$. -/
theorem continuousOn_mittagLefflerOne_order {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (a b : ℝ)
    {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ContinuousOn
      (fun α : ℝ ↦ Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)))
      (Set.Icc α₀ α₁) := by
  let f : ℕ → ℝ → ℂ := fun k α ↦
    ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ^ k / Complex.Gamma ((α : ℂ) * k + 1)
  have hf_cont : ∀ k : ℕ, ContinuousOn (f k) (Set.Icc α₀ α₁) := by
    intro k
    have hnum : ContinuousOn
        (fun α : ℝ ↦ ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ^ k) (Set.Icc α₀ α₁) :=
      Continuous.continuousOn <|
        (continuous_const.mul
          (Complex.continuous_ofReal.comp (Real.continuous_const_rpow ht₁.ne'))).pow k
    have hden_arg : ContinuousOn (fun α : ℝ ↦ α * (k : ℝ) + 1) (Set.Icc α₀ α₁) :=
      ((continuous_id.mul continuous_const).add continuous_const).continuousOn
    have hden_maps : MapsTo (fun α : ℝ ↦ α * (k : ℝ) + 1) (Set.Icc α₀ α₁) (Ioi 0) := by
      intro α hα
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (hα₀.le.trans hα.1) (Nat.cast_nonneg k)) zero_lt_one
    have hden : ContinuousOn (fun α : ℝ ↦ Complex.Gamma ((α : ℂ) * k + 1)) (Set.Icc α₀ α₁) := by
      have hgamma : ContinuousOn
          (fun α : ℝ ↦ (Real.Gamma (α * (k : ℝ) + 1) : ℂ)) (Set.Icc α₀ α₁) :=
        Complex.continuous_ofReal.comp_continuousOn
          (Real.differentiableOn_Gamma_Ioi.continuousOn.comp hden_arg hden_maps)
      exact hgamma.congr fun α _ ↦ complex_gamma_order_mul_nat α k
    refine hnum.div hden fun α hα ↦ ?_
    rw [complex_gamma_order_mul_nat]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (hden_maps hα)).ne'
  let M : ℝ := ‖a + b * Complex.I‖ * max (t₁ ^ α₀) (t₁ ^ α₁)
  let u : ℕ → ℝ := fun k ↦ M ^ k / ‖Complex.Gamma ((α₀ : ℂ) * k + 1)‖
  have hu : Summable u :=
    Complex.summable_pow_div_norm_Gamma (α := (α₀ : ℂ)) (by simpa using hα₀) 1
      (mul_nonneg (norm_nonneg _) (le_max_of_le_left (Real.rpow_nonneg ht₁.le α₀)))
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / α₀)
  have hfu : ∀ᶠ k : ℕ in cofinite, ∀ α ∈ Set.Icc α₀ α₁, ‖f k α‖ ≤ u k := by
    rw [Nat.cofinite_eq_atTop, eventually_atTop]
    refine ⟨N, fun k hk α hα ↦ ?_⟩
    have hk_ge : 1 ≤ α₀ * (k : ℝ) := by
      calc (1 : ℝ) = α₀ * (1 / α₀) := (mul_div_cancel₀ 1 hα₀.ne').symm
        _ ≤ α₀ * (N : ℝ) := mul_le_mul_of_nonneg_left hN hα₀.le
        _ ≤ α₀ * (k : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hα₀.le
    have ht_le : t₁ ^ α ≤ max (t₁ ^ α₀) (t₁ ^ α₁) := by
      rcases le_or_gt 1 t₁ with ht_ge | ht_lt
      · exact (Real.rpow_le_rpow_of_exponent_le ht_ge hα.2).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge ht₁ ht_lt.le hα.1).trans (le_max_left _ _)
    have hnum_le : ‖((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ^ k‖ ≤ M ^ k := by
      rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht₁.le α)]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left ht_le (norm_nonneg _)) k
    have hG_α₀_pos : 0 < Real.Gamma (α₀ * (k : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hG_α_pos : 0 < Real.Gamma (α * (k : ℝ) + 1) := by
      have hα_pos : 0 < α := hα₀.trans_le hα.1
      exact Real.Gamma_pos_of_pos (by positivity)
    have hG_mono : Real.Gamma (α₀ * (k : ℝ) + 1) ≤ Real.Gamma (α * (k : ℝ) + 1) := by
      refine Real.Gamma_strictMonoOn_Ici.monotoneOn ?_ ?_ ?_
      · exact mem_Ici.mpr (by linarith)
      · exact mem_Ici.mpr (by
          have h1 : α₀ * (k : ℝ) ≤ α * (k : ℝ) :=
            mul_le_mul_of_nonneg_right hα.1 (Nat.cast_nonneg k)
          linarith)
      · gcongr
        exact hα.1
    have hden_α : ‖Complex.Gamma ((α : ℂ) * k + 1)‖ = Real.Gamma (α * (k : ℝ) + 1) := by
      rw [complex_gamma_order_mul_nat, Complex.norm_real, Real.norm_of_nonneg hG_α_pos.le]
    have hden_α₀ : ‖Complex.Gamma ((α₀ : ℂ) * k + 1)‖ = Real.Gamma (α₀ * (k : ℝ) + 1) := by
      rw [complex_gamma_order_mul_nat, Complex.norm_real, Real.norm_of_nonneg hG_α₀_pos.le]
    dsimp only [f, u]
    rw [norm_div, hden_α, hden_α₀]
    exact div_le_div₀ (by positivity) hnum_le hG_α₀_pos hG_mono
  have htend := tendstoUniformlyOn_tsum_of_cofinite_eventually hu hfu
  have hcont := htend.continuousOn
    (Frequently.of_forall fun t ↦ continuousOn_finsetSum _ fun k _ ↦ hf_cont k)
  refine hcont.congr fun α _ ↦ ?_
  rw [Complex.mittagLefflerOne_def, Complex.mittagLeffler_def]

/-- For any $t_1 > 0$ and $a, b \in \mathbb{R}$, the order-parametrized map
$\alpha \mapsto E_\alpha((a + i b) t_1^\alpha)$ is continuous at every $\alpha > 0$. -/
theorem continuousAt_mittagLefflerOne_order {α : ℝ} (hα : 0 < α) (a b : ℝ)
    {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ContinuousAt
      (fun r : ℝ ↦ Complex.mittagLefflerOne r ((a + b * Complex.I) * ((t₁ ^ r : ℝ) : ℂ))) α := by
  have hcont := continuousOn_mittagLefflerOne_order (α₁ := α + 1) (half_pos hα) a b ht₁
  have hmem : Set.Icc (α / 2) (α + 1) ∈ 𝓝 α := Icc_mem_nhds (half_lt_self hα) (lt_add_one α)
  exact hcont.continuousAt hmem

/-- For any $t_1 > 0$ and $a, b \in \mathbb{R}$, the order-parametrized map
$\alpha \mapsto E_\alpha((a + i b) t_1^\alpha)$ is continuous on $(0, \infty)$. -/
theorem continuousOn_mittagLefflerOne_order_Ioi (a b : ℝ) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    ContinuousOn
      (fun α : ℝ ↦ Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)))
      (Set.Ioi 0) :=
  fun _ hα ↦ (continuousAt_mittagLefflerOne_order hα a b ht₁).continuousWithinAt

/-- On any subset $s \subseteq (0, \infty)$ (such as a compact interval $[\alpha_0, \alpha_1]$ or
open subinterval) on which $E_\alpha((a + i b) t_1^\alpha) \neq 0$, the rotation angle
$\alpha \mapsto \mathrm{rotationAngle}\,\alpha\,a\,b\,t_1$ is continuous on $s$. -/
theorem continuousOn_rotationAngle {s : Set ℝ} (hs : s ⊆ Set.Ioi 0) (a b : ℝ)
    {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hw : ∀ α ∈ s,
      Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ)) ≠ 0) :
    ContinuousOn (fun α : ℝ ↦ rotationAngle α a b t₁) s := by
  have hml : ContinuousOn
      (fun α : ℝ ↦ Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))) s :=
    (continuousOn_mittagLefflerOne_order_Ioi a b ht₁).mono hs
  have hquot : ContinuousOn
      (fun α : ℝ ↦
        (Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))).re /
          ‖Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))‖) s :=
    (Complex.continuous_re.comp_continuousOn hml).div hml.norm fun α hα ↦
      norm_ne_zero_iff.mpr (hw α hα)
  exact (Real.continuous_arccos.comp_continuousOn hquot).congr fun α _ ↦ (rotationAngle_def _ _ _ _)

/-- Classical evaluation at $\alpha = 1$:
$\mathrm{rotationAngle}\,1\,a\,b\,t_1 = \cos^{-1}(\cos(b t_1))$. -/
theorem rotationAngle_one (a b t₁ : ℝ) :
    rotationAngle 1 a b t₁ = Real.arccos (Real.cos (b * t₁)) := by
  have hz : (a + b * Complex.I) * ((t₁ ^ (1 : ℝ) : ℝ) : ℂ) =
      ((a * t₁ : ℝ) : ℂ) + ((b * t₁ : ℝ) : ℂ) * Complex.I := by
    rw [Real.rpow_one]
    push_cast
    ring
  rw [rotationAngle_def, hz, Complex.ofReal_one, Complex.mittagLefflerOne_one]
  have hre : (Complex.exp (((a * t₁ : ℝ) : ℂ) + ((b * t₁ : ℝ) : ℂ) * Complex.I)).re =
      Real.exp (a * t₁) * Real.cos (b * t₁) := by
    rw [Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_mul]
  have hnorm : ‖Complex.exp (((a * t₁ : ℝ) : ℂ) + ((b * t₁ : ℝ) : ℂ) * Complex.I)‖ =
      Real.exp (a * t₁) := by
    rw [Complex.norm_exp]
    simp
  rw [hre, hnorm, mul_div_cancel_left₀ _ (Real.exp_pos (a * t₁)).ne']

/-- When $0 \le b t_1 \le \pi$, the classical rotation angle at $\alpha = 1$ simplifies directly to
$b t_1$. -/
theorem rotationAngle_one_of_mem_Icc (a b t₁ : ℝ) (h0 : 0 ≤ b * t₁) (hpi : b * t₁ ≤ π) :
    rotationAngle 1 a b t₁ = b * t₁ := by
  rw [rotationAngle_one, Real.arccos_cos h0 hpi]

/-- Classical limit as $\alpha \to 1$: for every $t_1 > 0$ and $a, b \in \mathbb{R}$,
$\lim_{\alpha \to 1} \mathrm{rotationAngle}\,\alpha\,a\,b\,t_1 = \cos^{-1}(\cos(b t_1))$. -/
theorem tendsto_rotationAngle_one (a b : ℝ) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    Tendsto (fun α : ℝ ↦ rotationAngle α a b t₁) (𝓝 1)
      (𝓝 (Real.arccos (Real.cos (b * t₁)))) := by
  let w : ℝ → ℂ := fun α ↦ Complex.mittagLefflerOne α ((a + b * Complex.I) * ((t₁ ^ α : ℝ) : ℂ))
  have hw_cont : ContinuousAt w 1 := continuousAt_mittagLefflerOne_order zero_lt_one a b ht₁
  have hw1_ne : w 1 ≠ 0 := by
    dsimp only [w]
    rw [Complex.ofReal_one, Complex.mittagLefflerOne_one]
    exact Complex.exp_ne_zero _
  have hquot : Tendsto (fun α : ℝ ↦ (w α).re / ‖w α‖) (𝓝 1) (𝓝 ((w 1).re / ‖w 1‖)) :=
    (Complex.continuous_re.continuousAt.comp hw_cont).tendsto.div
      (hw_cont.norm.tendsto) (norm_ne_zero_iff.mpr hw1_ne)
  have hlim : Tendsto (fun α : ℝ ↦ rotationAngle α a b t₁) (𝓝 1) (𝓝 (rotationAngle 1 a b t₁)) :=
    (hquot.arccos).congr fun α ↦ (rotationAngle_def α a b t₁).symm
  rwa [rotationAngle_one] at hlim

end ContinuityAndClassicalLimit

/-! ### Section 6 Numerical and Empirical Bifurcation Configurations -/

section SectionSixConfigurations

/-- Sample real eigenvalue part $a = 0.983469$ for the one-parameter numerical bifurcation
plot of $\theta$ versus $\alpha$ at $t_1 = 1$. -/
noncomputable def bifurcationSampleA : ℝ := 983469 / 1000000

/-- Definitional unfolding of `bifurcationSampleA`. -/
lemma bifurcationSampleA_def : bifurcationSampleA = 983469 / 1000000 := rfl

/-- Sample imaginary eigenvalue part $b = 0.181075$ for the one-parameter numerical bifurcation
plot of $\theta$ versus $\alpha$ at $t_1 = 1$. -/
noncomputable def bifurcationSampleB : ℝ := 181075 / 1000000

/-- Definitional unfolding of `bifurcationSampleB`. -/
lemma bifurcationSampleB_def : bifurcationSampleB = 181075 / 1000000 := rfl

/-- Approximate fractional order $\alpha = 0.06144$ at which a local maximum of $\theta(\alpha)$
is numerically observed for $t_1 = 1$, $a = 0.983469$, and $b = 0.181075$. -/
noncomputable def bifurcationApproxPeakAlpha : ℝ := 6144 / 100000

/-- Definitional unfolding of `bifurcationApproxPeakAlpha`. -/
lemma bifurcationApproxPeakAlpha_def : bifurcationApproxPeakAlpha = 6144 / 100000 := rfl

/-- Empirical straight-line approximation $b = -0.0066 + 2.9128\,\alpha$ fitting the curve of
maxima of the rotation angle $\theta$ across $(\alpha, b)$ at $a = 1$. -/
noncomputable def bifurcationMaxAngleApproxLine (α : ℝ) : ℝ := -66 / 10000 + 29128 / 10000 * α

/-- Definitional unfolding of `bifurcationMaxAngleApproxLine`. -/
lemma bifurcationMaxAngleApproxLine_def (α : ℝ) :
    bifurcationMaxAngleApproxLine α = -66 / 10000 + 29128 / 10000 * α := rfl

/-- The numerical peak order $\alpha = 0.06144$ lies strictly inside $(0, 1)$. -/
theorem bifurcationApproxPeakAlpha_mem_Ioo : bifurcationApproxPeakAlpha ∈ Ioo (0 : ℝ) 1 := by
  rw [bifurcationApproxPeakAlpha_def]
  constructor <;> norm_num

/-- The sample parameter $(a, b) = (0.983469, 0.181075)$ lies strictly inside the open unit
disk: $a^2 + b^2 < 1$. -/
theorem bifurcationSampleA_sq_add_bifurcationSampleB_sq_lt_one :
    bifurcationSampleA ^ 2 + bifurcationSampleB ^ 2 < 1 := by
  rw [bifurcationSampleA_def, bifurcationSampleB_def]
  norm_num

/-- At the classical limit $\alpha = 1$ with $t_1 = 1$, the sample rotation angle equals
$b = 0.181075$. -/
theorem rotationAngle_one_bifurcationSample :
    rotationAngle 1 bifurcationSampleA bifurcationSampleB 1 = bifurcationSampleB := by
  have h0 : 0 ≤ bifurcationSampleB * 1 := by
    rw [bifurcationSampleB_def]
    norm_num
  have hpi : bifurcationSampleB * 1 ≤ π := by
    rw [bifurcationSampleB_def]
    linarith [Real.two_le_pi]
  rw [rotationAngle_one_of_mem_Icc _ _ _ h0 hpi, mul_one]

/-- The empirical regression line `bifurcationMaxAngleApproxLine` is strictly increasing
in $\alpha$. -/
theorem bifurcationMaxAngleApproxLine_strictMono :
    StrictMono bifurcationMaxAngleApproxLine := by
  intro α₁ α₂ hlt
  rw [bifurcationMaxAngleApproxLine_def, bifurcationMaxAngleApproxLine_def]
  linarith

/-- Sign threshold for `bifurcationMaxAngleApproxLine`:
$-0.0066 + 2.9128\,\alpha > 0 \iff 33 / 14564 < \alpha$. -/
theorem bifurcationMaxAngleApproxLine_pos_iff (α : ℝ) :
    0 < bifurcationMaxAngleApproxLine α ↔ (33 : ℝ) / 14564 < α := by
  rw [bifurcationMaxAngleApproxLine_def]
  constructor <;> intro h <;> linarith

end SectionSixConfigurations

end Papers.arxiv_1904_08715
