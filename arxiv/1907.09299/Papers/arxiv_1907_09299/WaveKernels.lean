module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomonori Fukushima, Ryo Ikehata, Hironori
   Michihisa, "Thresholds for low regularity solutions to wave equations with structural
   damping", arXiv:1907.09299, https://arxiv.org/abs/1907.09299, DOI:
   https://doi.org/10.1016/j.jmaa.2020.124669. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Characteristic Roots and Wave Fourier Evolution Kernels

Fourier-side characteristic discriminant, characteristic roots $\lambda_1, \lambda_2$, fundamental
solution kernels $E_0(t, \xi)$ and $E_1(t, \xi)$, and the Fourier-transformed mild-solution
evolution operator `Papers.arxiv_1907_09299.waveFourierSol` for the structurally damped wave
equation $u_{tt} - \Delta u + \Delta^2 u_t = 0$ on $\mathbb{R}^n$.

## Main declarations

* `dampedCharDiscr`, `dampedCharRoot₁`, `dampedCharRoot₂`, `dampedCharRoot₁_def`,
  `dampedCharRoot₂_def`, `dampedCharRoot₂_le_dampedCharRoot₁`,
  `dampedCharRoot₁_add_dampedCharRoot₂`, `dampedCharRoot₁_sub_dampedCharRoot₂`,
  `dampedCharRoot₂_le_neg_half_mul_pow_four`,
  `dampedCharRoot₂_nonpos`: characteristic discriminant $|\xi|^8 - 4|\xi|^2$ and roots
  $\lambda_1, \lambda_2$ with root sum, difference, product, characteristic equations, and
  high-frequency decay bounds.
* `waveKernel₀`, `waveKernel₀_def`, `waveKernel₀_of_le`, `waveKernel₀_of_gt`,
  `waveKernel₀_nonneg_of_le`, `waveKernel₁`, `waveKernel₁_def`, `waveKernel₁_of_lt`,
  `waveKernel₁_of_gt`, `waveKernel₁_of_eq`: fundamental solution kernels $E_0(t, \xi)$ and
  $E_1(t, \xi)$, with branch formulas, `Real.sinc`/exponential-root representations, joint
  continuity on $\mathbb{R} \times \mathbb{R}^n$, first/second time derivatives,
  intermediate-frequency decay on $1 \le |\xi| \le \sqrt{2}$, and global uniform $L^\infty$ bounds
  for $t \ge 0$.
* `waveFourierSol`: Fourier-space evolution
  $E_0(t, \xi)\widehat{u_0}(\xi) + E_1(t, \xi)((|\xi|^4/2)\widehat{u_0}(\xi) + \widehat{u_1}(\xi))$,
  initial condition at $t = 0$, and first/second time ODE identities.

## Source correspondence

* `main.tex` (`arXiv:1907.09299v1`):
  * Section 3 (Eq. (3.1), characteristic equation and kernels $E_0, E_1$):
    `dampedCharDiscr`, `dampedCharRoot₁`, `dampedCharRoot₂`, `waveKernel₀`, `waveKernel₁`,
    `waveFourierSol`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Topology
open scoped ContDiff Real

namespace Papers.arxiv_1907_09299

/-! ### Characteristic roots and wave Fourier kernels -/

section WaveKernels

/-- Characteristic discriminant $r^8 - 4 r^2$ of $\lambda^2 + |\xi|^4 \lambda + |\xi|^2 = 0$. -/
def dampedCharDiscr (r : ℝ) : ℝ := r ^ 8 - 4 * r ^ 2

/-- Unfolding identity for `dampedCharDiscr`. -/
theorem dampedCharDiscr_def (r : ℝ) : dampedCharDiscr r = r ^ 8 - 4 * r ^ 2 := by rfl

/-- Factorization `dampedCharDiscr r = r ^ 2 * (r ^ 6 - 4)`. -/
theorem dampedCharDiscr_eq_mul_sq (r : ℝ) : dampedCharDiscr r = r ^ 2 * (r ^ 6 - 4) := by
  rw [dampedCharDiscr_def]; ring

/-- Nonnegativity of `dampedCharDiscr r` when `4 * r ^ 2 ≤ r ^ 8`. -/
theorem dampedCharDiscr_nonneg_of_le {r : ℝ} (hr : 4 * r ^ 2 ≤ r ^ 8) :
    0 ≤ dampedCharDiscr r := by rw [dampedCharDiscr_def]; linarith

/-- Strict positivity of `dampedCharDiscr r` for `Real.sqrt 2 ≤ r`. -/
theorem dampedCharDiscr_pos_of_sqrt_two_le {r : ℝ} (hr : Real.sqrt 2 ≤ r) :
    0 < dampedCharDiscr r := by
  have hr0 : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.mpr zero_lt_two) hr
  have hr2 : 2 ≤ r ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hr 2; rwa [Real.sq_sqrt zero_le_two] at h
  have hr6 : 8 ≤ r ^ 6 := by
    nlinarith [sq_nonneg (r ^ 2), show (r ^ 2) ^ 3 = r ^ 6 by ring,
      pow_le_pow_left₀ zero_le_two hr2 3]
  rw [dampedCharDiscr_eq_mul_sq]; exact mul_pos (sq_pos_of_pos hr0) (by linarith)

/-- Nonpositivity of `dampedCharDiscr r` for `0 ≤ r ≤ 1`. -/
theorem dampedCharDiscr_nonpos_of_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    dampedCharDiscr r ≤ 0 := by
  rw [dampedCharDiscr_eq_mul_sq]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (by linarith [pow_le_one₀ hr0 hr1 (n := 6)])

variable {n : ℕ}

/-- Larger characteristic root $\lambda_1 = (-|\xi|^4 + \sqrt{|\xi|^8 - 4|\xi|^2})/2$. -/
def dampedCharRoot₁ (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (-(‖ξ‖ ^ 4) + Real.sqrt (dampedCharDiscr ‖ξ‖)) / 2

/-- Smaller characteristic root $\lambda_2 = (-|\xi|^4 - \sqrt{|\xi|^8 - 4|\xi|^2})/2$. -/
def dampedCharRoot₂ (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (-(‖ξ‖ ^ 4) - Real.sqrt (dampedCharDiscr ‖ξ‖)) / 2

/-- Unfolding identity for `dampedCharRoot₁`. -/
theorem dampedCharRoot₁_def (ξ : EuclideanSpace ℝ (Fin n)) :
    dampedCharRoot₁ ξ = (-(‖ξ‖ ^ 4) + Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2)) / 2 := by rfl

/-- Unfolding identity for `dampedCharRoot₂`. -/
theorem dampedCharRoot₂_def (ξ : EuclideanSpace ℝ (Fin n)) :
    dampedCharRoot₂ ξ = (-(‖ξ‖ ^ 4) - Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2)) / 2 := by rfl

/-- Ordering `dampedCharRoot₂ ξ ≤ dampedCharRoot₁ ξ`. -/
theorem dampedCharRoot₂_le_dampedCharRoot₁ (ξ : EuclideanSpace ℝ (Fin n)) :
    dampedCharRoot₂ ξ ≤ dampedCharRoot₁ ξ := by
  rw [dampedCharRoot₁_def, dampedCharRoot₂_def]; linarith [Real.sqrt_nonneg (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2)]

/-- Sum of the characteristic roots equals `-‖ξ‖ ^ 4`. -/
theorem dampedCharRoot₁_add_dampedCharRoot₂ (ξ : EuclideanSpace ℝ (Fin n)) :
    dampedCharRoot₁ ξ + dampedCharRoot₂ ξ = -(‖ξ‖ ^ 4) := by
  rw [dampedCharRoot₁_def, dampedCharRoot₂_def]; ring

/-- Difference of the characteristic roots equals `Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2)`. -/
theorem dampedCharRoot₁_sub_dampedCharRoot₂ (ξ : EuclideanSpace ℝ (Fin n)) :
    dampedCharRoot₁ ξ - dampedCharRoot₂ ξ = Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) := by
  rw [dampedCharRoot₁_def, dampedCharRoot₂_def]; ring

/-- Product of the characteristic roots equals `‖ξ‖ ^ 2` when `4 * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 8`. -/
theorem dampedCharRoot₁_mul_dampedCharRoot₂ {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : 4 * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 8) : dampedCharRoot₁ ξ * dampedCharRoot₂ ξ = ‖ξ‖ ^ 2 := by
  rw [dampedCharRoot₁_def, dampedCharRoot₂_def]
  have hsq : Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) ^ 2 = ‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2 :=
    Real.sq_sqrt (by linarith)
  nlinarith [show (-(‖ξ‖ ^ 4) + Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2)) / 2 *
      ((-(‖ξ‖ ^ 4) - Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2)) / 2) =
    (‖ξ‖ ^ 8 - Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) ^ 2) / 4 by ring]

/-- `dampedCharRoot₁ ξ` solves `λ ^ 2 + ‖ξ‖ ^ 4 * λ + ‖ξ‖ ^ 2 = 0` when `4 * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 8`. -/
theorem dampedCharRoot₁_charEq {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : 4 * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 8) :
    dampedCharRoot₁ ξ ^ 2 + ‖ξ‖ ^ 4 * dampedCharRoot₁ ξ + ‖ξ‖ ^ 2 = 0 := by
  have hadd := dampedCharRoot₁_add_dampedCharRoot₂ ξ
  have hmul := dampedCharRoot₁_mul_dampedCharRoot₂ hξ
  rw [show dampedCharRoot₁ ξ ^ 2 + ‖ξ‖ ^ 4 * dampedCharRoot₁ ξ + ‖ξ‖ ^ 2 =
    dampedCharRoot₁ ξ * (dampedCharRoot₁ ξ + dampedCharRoot₂ ξ + ‖ξ‖ ^ 4) +
      (‖ξ‖ ^ 2 - dampedCharRoot₁ ξ * dampedCharRoot₂ ξ) by ring, hadd, hmul]
  ring

/-- `dampedCharRoot₂ ξ` solves `λ ^ 2 + ‖ξ‖ ^ 4 * λ + ‖ξ‖ ^ 2 = 0` when `4 * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 8`. -/
theorem dampedCharRoot₂_charEq {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : 4 * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 8) :
    dampedCharRoot₂ ξ ^ 2 + ‖ξ‖ ^ 4 * dampedCharRoot₂ ξ + ‖ξ‖ ^ 2 = 0 := by
  have hadd := dampedCharRoot₁_add_dampedCharRoot₂ ξ
  have hmul := dampedCharRoot₁_mul_dampedCharRoot₂ hξ
  rw [show dampedCharRoot₂ ξ ^ 2 + ‖ξ‖ ^ 4 * dampedCharRoot₂ ξ + ‖ξ‖ ^ 2 =
    dampedCharRoot₂ ξ * (dampedCharRoot₁ ξ + dampedCharRoot₂ ξ + ‖ξ‖ ^ 4) +
      (‖ξ‖ ^ 2 - dampedCharRoot₁ ξ * dampedCharRoot₂ ξ) by ring, hadd, hmul]
  ring

/-- `dampedCharRoot₂ ξ ≤ -(1 / 2) * ‖ξ‖ ^ 4`. -/
theorem dampedCharRoot₂_le_neg_half_mul_pow_four (ξ : EuclideanSpace ℝ (Fin n)) :
    dampedCharRoot₂ ξ ≤ -(1 / 2) * ‖ξ‖ ^ 4 := by
  rw [dampedCharRoot₂_def]; linarith [Real.sqrt_nonneg (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2)]

/-- `dampedCharRoot₂ ξ ≤ 0`. -/
theorem dampedCharRoot₂_nonpos (ξ : EuclideanSpace ℝ (Fin n)) : dampedCharRoot₂ ξ ≤ 0 := by
  linarith [dampedCharRoot₂_le_neg_half_mul_pow_four ξ, pow_nonneg (norm_nonneg ξ) 4]

/-- Nonpositivity `dampedCharRoot₁ ξ ≤ 0` of the larger characteristic root. -/
theorem dampedCharRoot₁_nonpos (ξ : EuclideanSpace ℝ (Fin n)) : dampedCharRoot₁ ξ ≤ 0 := by
  rw [dampedCharRoot₁_def]
  have h : Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) ≤ ‖ξ‖ ^ 4 :=
    Real.sqrt_le_iff.mpr ⟨pow_nonneg (norm_nonneg ξ) 4,
      by nlinarith [show (‖ξ‖ ^ 4) ^ 2 = ‖ξ‖ ^ 8 by ring, sq_nonneg ‖ξ‖]⟩
  linarith

/-- For `ξ ≠ 0` and `4 * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 8`, `dampedCharRoot₁ ξ ≤ -(‖ξ‖ ^ 2)⁻¹`. -/
theorem dampedCharRoot₁_le_neg_inv_sq {ξ : EuclideanSpace ℝ (Fin n)} (hξ0 : ξ ≠ 0)
    (hξ : 4 * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 8) : dampedCharRoot₁ ξ ≤ -(‖ξ‖ ^ 2)⁻¹ := by
  have hr2 : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ0)
  have hr6 : 4 ≤ ‖ξ‖ ^ 6 := by nlinarith [show ‖ξ‖ ^ 8 = ‖ξ‖ ^ 2 * ‖ξ‖ ^ 6 by ring]
  have hsqrt : ‖ξ‖ ^ 2 * Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) ≤ ‖ξ‖ ^ 6 - 2 := by
    calc ‖ξ‖ ^ 2 * Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2)
        = Real.sqrt ((‖ξ‖ ^ 2) ^ 2) * Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) := by
            rw [Real.sqrt_sq hr2.le]
      _ = Real.sqrt ((‖ξ‖ ^ 2) ^ 2 * (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2)) :=
            (Real.sqrt_mul (sq_nonneg _) _).symm
      _ ≤ ‖ξ‖ ^ 6 - 2 := Real.sqrt_le_iff.mpr ⟨by linarith, by
            nlinarith [show (‖ξ‖ ^ 6 - 2) ^ 2 - (‖ξ‖ ^ 2) ^ 2 * (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) = 4 by
              ring]⟩
  rw [dampedCharRoot₁_def, show -(‖ξ‖ ^ 2)⁻¹ = (-1 : ℝ) / ‖ξ‖ ^ 2 by rw [inv_eq_one_div, neg_div],
    div_le_div_iff₀ zero_lt_two hr2]; linarith

/-- Fundamental solution kernel $E_0(t, \xi)$ in Fourier space for the initial displacement. -/
def waveKernel₀ (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖ξ‖ ^ 8 ≤ 4 * ‖ξ‖ ^ 2 then
    Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cos (t * Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) / 2)
  else
    Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cosh (t * Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) / 2)

/-- Fundamental solution kernel $E_1(t, \xi)$ in Fourier space for the initial velocity. -/
def waveKernel₁ (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖ξ‖ ^ 8 < 4 * ‖ξ‖ ^ 2 then Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
    (Real.sin (t * (Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) / 2)) /
      (Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) / 2))
  else if 4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8 then Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
    (Real.sinh (t * (Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) / 2)) /
      (Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) / 2))
  else t * Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4)

/-- Unfolding identity for `waveKernel₀`. -/
theorem waveKernel₀_def (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    waveKernel₀ t ξ = if ‖ξ‖ ^ 8 ≤ 4 * ‖ξ‖ ^ 2 then
      Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cos (t * Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) / 2)
    else
      Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * Real.cosh (t * Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) / 2) :=
  by rfl

/-- Unfolding identity for `waveKernel₁`. -/
theorem waveKernel₁_def (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    waveKernel₁ t ξ = if ‖ξ‖ ^ 8 < 4 * ‖ξ‖ ^ 2 then Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
      (Real.sin (t * (Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) / 2)) /
        (Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) / 2))
    else if 4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8 then Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
      (Real.sinh (t * (Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) / 2)) /
        (Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) / 2))
    else t * Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) := by rfl

/-- Value of `waveKernel₀` at `t = 0`. -/
@[simp] theorem waveKernel₀_zero_time (ξ : EuclideanSpace ℝ (Fin n)) : waveKernel₀ 0 ξ = 1 := by
  rw [waveKernel₀_def]; split_ifs <;> simp

/-- Value of `waveKernel₁` at `t = 0`. -/
@[simp] theorem waveKernel₁_zero_time (ξ : EuclideanSpace ℝ (Fin n)) : waveKernel₁ 0 ξ = 0 := by
  rw [waveKernel₁_def]; split_ifs <;> simp

/-- Value of `waveKernel₀` at `ξ = 0`. -/
@[simp] theorem waveKernel₀_zero_freq (t : ℝ) :
    waveKernel₀ t (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
  rw [waveKernel₀_def]; simp

/-- Value of `waveKernel₁` at `ξ = 0`. -/
@[simp] theorem waveKernel₁_zero_freq (t : ℝ) :
    waveKernel₁ t (0 : EuclideanSpace ℝ (Fin n)) = t := by
  rw [waveKernel₁_def]; simp

/-- Branch formula for `waveKernel₀` when `‖ξ‖ ^ 8 ≤ 4 * ‖ξ‖ ^ 2`. -/
theorem waveKernel₀_of_le (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ ^ 8 ≤ 4 * ‖ξ‖ ^ 2) :
    waveKernel₀ t ξ = Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
      Real.cos (t * Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) / 2) := by
  rw [waveKernel₀_def]; split_ifs; rfl

/-- Branch formula for `waveKernel₀` when `4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8`. -/
theorem waveKernel₀_of_gt (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : 4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8) :
    waveKernel₀ t ξ = Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
      Real.cosh (t * Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) / 2) := by
  rw [waveKernel₀_def]; split_ifs <;> first | rfl | linarith

/-- Branch formula for `waveKernel₁` when `‖ξ‖ ^ 8 < 4 * ‖ξ‖ ^ 2`. -/
theorem waveKernel₁_of_lt (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ ^ 8 < 4 * ‖ξ‖ ^ 2) :
    waveKernel₁ t ξ = Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
      (Real.sin (t * (Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) / 2)) /
        (Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) / 2)) := by
  rw [waveKernel₁_def]; split_ifs; rfl

/-- Branch formula for `waveKernel₁` when `4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8`. -/
theorem waveKernel₁_of_gt (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : 4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8) :
    waveKernel₁ t ξ = Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
      (Real.sinh (t * (Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) / 2)) /
        (Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) / 2)) := by
  rw [waveKernel₁_def]; split_ifs <;> first | rfl | linarith

/-- Branch formula for `waveKernel₁` when `‖ξ‖ ^ 8 = 4 * ‖ξ‖ ^ 2`. -/
theorem waveKernel₁_of_eq (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ‖ ^ 8 = 4 * ‖ξ‖ ^ 2) :
    waveKernel₁ t ξ = t * Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) := by
  rw [waveKernel₁_def]; split_ifs <;> first | rfl | linarith

/-- Unified `Real.sinc` representation of `waveKernel₁` on `‖ξ‖ ^ 8 ≤ 4 * ‖ξ‖ ^ 2`. -/
theorem waveKernel₁_eq_exp_mul_t_mul_sinc (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ^ 8 ≤ 4 * ‖ξ‖ ^ 2) : waveKernel₁ t ξ = Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) *
      (t * Real.sinc (t * (Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) / 2))) := by
  rcases eq_or_lt_of_le hξ with hEq | hLt
  · rw [waveKernel₁_of_eq t hEq, hEq, sub_self, Real.sqrt_zero, zero_div, mul_zero,
      Real.sinc_zero, mul_one, mul_comm]
  · rw [waveKernel₁_of_lt t hLt]
    have hω : 0 < Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) / 2 :=
      div_pos (Real.sqrt_pos.mpr (by linarith)) zero_lt_two
    by_cases ht : t = 0
    · simp [ht]
    · rw [Real.sinc_of_ne_zero (mul_ne_zero ht hω.ne')]; congr 1; field_simp [ht, hω.ne']

/-- Exponential root representation of `waveKernel₀` when `4 * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 8`. -/
theorem waveKernel₀_eq_exp_roots (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : 4 * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 8) :
    waveKernel₀ t ξ =
      (Real.exp (dampedCharRoot₁ ξ * t) + Real.exp (dampedCharRoot₂ ξ * t)) / 2 := by
  rcases eq_or_lt_of_le hξ with hEq | hGt
  · rw [waveKernel₀_of_le t hEq.symm.le, ← hEq, sub_self, Real.sqrt_zero, mul_zero, zero_div,
      Real.cos_zero, mul_one, dampedCharRoot₁_def, dampedCharRoot₂_def, ← hEq, sub_self,
      Real.sqrt_zero, add_zero, sub_zero]; ring_nf
  · rw [waveKernel₀_of_gt t hGt, Real.cosh_eq, dampedCharRoot₁_def, dampedCharRoot₂_def]
    rw [mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add,
      show -(1 / 2) * t * ‖ξ‖ ^ 4 + t * Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) / 2 =
        (-(‖ξ‖ ^ 4) + Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2)) / 2 * t by ring,
      show -(1 / 2) * t * ‖ξ‖ ^ 4 + -(t * Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) / 2) =
        (-(‖ξ‖ ^ 4) - Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2)) / 2 * t by ring]

/-- Exponential root representation of `waveKernel₁` when `4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8`. -/
theorem waveKernel₁_eq_exp_roots (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : 4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8) :
    waveKernel₁ t ξ = (Real.exp (dampedCharRoot₁ ξ * t) - Real.exp (dampedCharRoot₂ ξ * t)) /
        Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) := by
  rw [waveKernel₁_of_gt t hξ, Real.sinh_eq, dampedCharRoot₁_def, dampedCharRoot₂_def,
    mul_div_assoc', mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add,
    show -(1 / 2) * t * ‖ξ‖ ^ 4 + t * (Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) / 2) =
      (-(‖ξ‖ ^ 4) + Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2)) / 2 * t by ring,
    show -(1 / 2) * t * ‖ξ‖ ^ 4 + -(t * (Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) / 2)) =
      (-(‖ξ‖ ^ 4) - Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2)) / 2 * t by ring]
  field_simp [(Real.sqrt_pos.mpr (sub_pos.mpr hξ)).ne']

/-- Joint continuity of `waveKernel₀` on `ℝ × EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_waveKernel₀ :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ waveKernel₀ p.1 p.2) := by
  have hnorm : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ‖p.2‖) :=
    continuous_norm.comp continuous_snd
  have hexp : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-(1 / 2) * p.1 * ‖p.2‖ ^ 4)) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_fst).mul (hnorm.pow 4))
  have hcos : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-(1 / 2) * p.1 * ‖p.2‖ ^ 4) *
        Real.cos (p.1 * Real.sqrt (4 * ‖p.2‖ ^ 2 - ‖p.2‖ ^ 8) / 2)) :=
    hexp.mul (Real.continuous_cos.comp ((continuous_fst.mul
      (((continuous_const.mul (hnorm.pow 2)).sub (hnorm.pow 8)).sqrt)).div_const 2))
  have hcosh : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-(1 / 2) * p.1 * ‖p.2‖ ^ 4) *
        Real.cosh (p.1 * Real.sqrt (‖p.2‖ ^ 8 - 4 * ‖p.2‖ ^ 2) / 2)) :=
    hexp.mul (Real.continuous_cosh.comp ((continuous_fst.mul
      (((hnorm.pow 8).sub (continuous_const.mul (hnorm.pow 2))).sqrt)).div_const 2))
  exact (continuous_if_le (hnorm.pow 8) (continuous_const.mul (hnorm.pow 2)) hcos.continuousOn
    hcosh.continuousOn fun p hp ↦ by
      change ‖p.2‖ ^ 8 = 4 * ‖p.2‖ ^ 2 at hp
      simp [show 4 * ‖p.2‖ ^ 2 - ‖p.2‖ ^ 8 = 0 by linarith,
        show ‖p.2‖ ^ 8 - 4 * ‖p.2‖ ^ 2 = 0 by linarith]).congr fun _ ↦ rfl

/-- Joint continuity of `waveKernel₁` on `ℝ × EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_waveKernel₁ :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ waveKernel₁ p.1 p.2) := by
  let sinhc : ℝ → ℝ := dslope Real.sinh 0
  have hsinhc : Continuous sinhc := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hx : x = 0
    · rw [hx, continuousAt_dslope_same]; exact (Real.hasDerivAt_sinh 0).differentiableAt
    · rw [continuousAt_dslope_of_ne hx]; exact Real.continuous_sinh.continuousAt
  have hsinhc0 : sinhc 0 = 1 := by
    simp [sinhc, dslope_same, (Real.hasDerivAt_sinh 0).deriv]
  have hnorm : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ‖p.2‖) :=
    continuous_norm.comp continuous_snd
  have hexp : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-(1 / 2) * p.1 * ‖p.2‖ ^ 4)) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_fst).mul (hnorm.pow 4))
  let f₁ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ Real.exp (-(1 / 2) * p.1 * ‖p.2‖ ^ 4) *
    (p.1 * Real.sinc (p.1 * (Real.sqrt (4 * ‖p.2‖ ^ 2 - ‖p.2‖ ^ 8) / 2)))
  let f₂ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ Real.exp (-(1 / 2) * p.1 * ‖p.2‖ ^ 4) *
    (p.1 * sinhc (p.1 * (Real.sqrt (‖p.2‖ ^ 8 - 4 * ‖p.2‖ ^ 2) / 2)))
  have hf₁ : Continuous f₁ := hexp.mul (continuous_fst.mul (Real.continuous_sinc.comp
    (continuous_fst.mul ((((continuous_const.mul (hnorm.pow 2)).sub (hnorm.pow 8)).sqrt).div_const
      2))))
  have hf₂ : Continuous f₂ := hexp.mul (continuous_fst.mul (hsinhc.comp
    (continuous_fst.mul ((((hnorm.pow 8).sub (continuous_const.mul (hnorm.pow 2))).sqrt).div_const
      2))))
  refine (continuous_if_le (hnorm.pow 8) (continuous_const.mul (hnorm.pow 2)) hf₁.continuousOn
    hf₂.continuousOn fun p hp ↦ by
      change ‖p.2‖ ^ 8 = 4 * ‖p.2‖ ^ 2 at hp
      dsimp only [f₁, f₂]
      rw [show 4 * ‖p.2‖ ^ 2 - ‖p.2‖ ^ 8 = 0 by linarith, Real.sqrt_zero, zero_div, mul_zero,
        Real.sinc_zero, show ‖p.2‖ ^ 8 - 4 * ‖p.2‖ ^ 2 = 0 by linarith, Real.sqrt_zero, zero_div,
        mul_zero, hsinhc0]).congr fun p ↦ ?_
  split_ifs with hp
  · exact (waveKernel₁_eq_exp_mul_t_mul_sinc p.1 hp).symm
  · have hgt : 4 * ‖p.2‖ ^ 2 < ‖p.2‖ ^ 8 := lt_of_not_ge hp
    rw [waveKernel₁_of_gt p.1 hgt]; dsimp only [f₂, sinhc]
    by_cases ht : p.1 = 0
    · simp [ht]
    · have hμ : 0 < Real.sqrt (‖p.2‖ ^ 8 - 4 * ‖p.2‖ ^ 2) / 2 :=
        div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hgt)) zero_lt_two
      rw [dslope_of_ne _ (mul_ne_zero ht hμ.ne'), slope_def_field]
      simp only [Real.sinh_zero, sub_zero]; congr 1; field_simp [ht, hμ.ne']

private lemma hasDerivAt_exp_half (r4 s : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (-(1 / 2) * x * r4))
      (-(r4 / 2) * Real.exp (-(1 / 2) * s * r4)) s := by
  have h : HasDerivAt (fun x : ℝ ↦ -(1 / 2) * x * r4) (-(1 / 2) * 1 * r4) s :=
    ((hasDerivAt_id s).const_mul (-(1 / 2 : ℝ))).mul_const r4
  convert h.exp using 1; ring

/-- Time derivative of `waveKernel₁`. -/
theorem hasDerivAt_waveKernel₁ (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ waveKernel₁ s ξ)
      (waveKernel₀ t ξ - (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ) t := by
  rcases lt_trichotomy (‖ξ‖ ^ 8) (4 * ‖ξ‖ ^ 2) with hlt | heq | hgt
  · set ω₀ := Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) / 2
    rw [show (fun s ↦ waveKernel₁ s ξ) = fun s ↦ Real.exp (-(1 / 2) * s * ‖ξ‖ ^ 4) *
        (Real.sin (s * ω₀) / ω₀) from funext fun s ↦ waveKernel₁_of_lt s hlt,
      waveKernel₀_of_le t hlt.le, waveKernel₁_of_lt t hlt]
    have hω₀ : ω₀ ≠ 0 := (div_pos (Real.sqrt_pos.mpr (by linarith)) zero_lt_two).ne'
    have h1 : HasDerivAt (fun s ↦ s * ω₀) ω₀ t := by simpa using (hasDerivAt_id t).mul_const ω₀
    have hsin : HasDerivAt (fun s ↦ Real.sin (s * ω₀) / ω₀) (Real.cos (t * ω₀)) t := by
      convert (h1.sin).div_const ω₀ using 1; field_simp [hω₀]
    convert (hasDerivAt_exp_half (‖ξ‖ ^ 4) t).fun_mul hsin using 1
    dsimp only [ω₀]; rw [mul_div_assoc]; ring
  · rw [show (fun s ↦ waveKernel₁ s ξ) = fun s ↦ s * Real.exp (-(1 / 2) * s * ‖ξ‖ ^ 4) from
        funext fun s ↦ waveKernel₁_of_eq s heq,
      waveKernel₀_of_le t heq.le, waveKernel₁_of_eq t heq, heq, sub_self, Real.sqrt_zero,
      mul_zero, zero_div, Real.cos_zero, mul_one]
    have hd : HasDerivAt (fun s : ℝ ↦ s * Real.exp (-(1 / 2) * s * ‖ξ‖ ^ 4))
        (1 * Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) +
          t * (-(‖ξ‖ ^ 4 / 2) * Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4))) t := by
      simpa only [id_eq] using (hasDerivAt_id t).fun_mul (hasDerivAt_exp_half (‖ξ‖ ^ 4) t)
    convert hd using 1; ring
  · set μ₀ := Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) / 2
    rw [show (fun s ↦ waveKernel₁ s ξ) = fun s ↦ Real.exp (-(1 / 2) * s * ‖ξ‖ ^ 4) *
        (Real.sinh (s * μ₀) / μ₀) from funext fun s ↦ waveKernel₁_of_gt s hgt,
      waveKernel₀_of_gt t hgt, waveKernel₁_of_gt t hgt]
    have hμ₀ : μ₀ ≠ 0 := (div_pos (Real.sqrt_pos.mpr (by linarith)) zero_lt_two).ne'
    have h1 : HasDerivAt (fun s ↦ s * μ₀) μ₀ t := by simpa using (hasDerivAt_id t).mul_const μ₀
    have hsinh : HasDerivAt (fun s ↦ Real.sinh (s * μ₀) / μ₀) (Real.cosh (t * μ₀)) t := by
      have hs : HasDerivAt (fun s ↦ Real.sinh (s * μ₀)) (Real.cosh (t * μ₀) * μ₀) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sinh (t * μ₀)).comp t h1
      convert hs.div_const μ₀ using 1; field_simp [hμ₀]
    convert (hasDerivAt_exp_half (‖ξ‖ ^ 4) t).fun_mul hsinh using 1
    dsimp only [μ₀]; rw [mul_div_assoc]; ring

/-- Time derivative of `E₀ + (‖ξ‖ ^ 4 / 2) * E₁`. -/
theorem hasDerivAt_waveKernel₀_add (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ waveKernel₀ s ξ + (‖ξ‖ ^ 4 / 2) * waveKernel₁ s ξ)
      (-(‖ξ‖ ^ 2) * waveKernel₁ t ξ) t := by
  rcases lt_trichotomy (‖ξ‖ ^ 8) (4 * ‖ξ‖ ^ 2) with hlt | heq | hgt
  · let ω₀ : ℝ := Real.sqrt (4 * ‖ξ‖ ^ 2 - ‖ξ‖ ^ 8) / 2
    have hωsq : ω₀ ^ 2 = ‖ξ‖ ^ 2 - (‖ξ‖ ^ 4 / 2) ^ 2 := by
      dsimp only [ω₀]; rw [div_pow, Real.sq_sqrt (by linarith)]; ring
    rw [show (fun s ↦ waveKernel₀ s ξ + (‖ξ‖ ^ 4 / 2) * waveKernel₁ s ξ) =
        fun s ↦ Real.exp (-(1 / 2) * s * ‖ξ‖ ^ 4) *
          (Real.cos (s * ω₀) + (‖ξ‖ ^ 4 / 2) * (Real.sin (s * ω₀) / ω₀)) from by
        ext s; rw [waveKernel₀_of_le s hlt.le, waveKernel₁_of_lt s hlt]
        dsimp only [ω₀]; rw [mul_div_assoc]; ring,
      waveKernel₁_of_lt t hlt]
    have hω₀ : ω₀ ≠ 0 := (div_pos (Real.sqrt_pos.mpr (by linarith)) zero_lt_two).ne'
    have h1 : HasDerivAt (fun s ↦ s * ω₀) ω₀ t := by simpa using (hasDerivAt_id t).mul_const ω₀
    have hosc : HasDerivAt (fun s ↦ Real.cos (s * ω₀) + (‖ξ‖ ^ 4 / 2) * (Real.sin (s * ω₀) / ω₀))
        (-ω₀ * Real.sin (t * ω₀) + (‖ξ‖ ^ 4 / 2) * Real.cos (t * ω₀)) t := by
      convert (h1.cos).fun_add (((h1.sin).div_const ω₀).const_mul (‖ξ‖ ^ 4 / 2)) using 1
      field_simp [hω₀]
    convert (hasDerivAt_exp_half (‖ξ‖ ^ 4) t).fun_mul hosc using 1
    change -(‖ξ‖ ^ 2) * (Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sin (t * ω₀) / ω₀)) = _
    rw [show -(‖ξ‖ ^ 2) = -((‖ξ‖ ^ 4 / 2) ^ 2 + ω₀ ^ 2) by linarith [hωsq]]
    field_simp [hω₀]; ring
  · rw [show (fun s ↦ waveKernel₀ s ξ + (‖ξ‖ ^ 4 / 2) * waveKernel₁ s ξ) =
        fun s ↦ Real.exp (-(1 / 2) * s * ‖ξ‖ ^ 4) * (1 + (‖ξ‖ ^ 4 / 2) * s) from by
        ext s; rw [waveKernel₀_of_le s heq.le, waveKernel₁_of_eq s heq, heq, sub_self,
          Real.sqrt_zero, mul_zero, zero_div, Real.cos_zero, mul_one]; ring,
      waveKernel₁_of_eq t heq]
    have hlin : HasDerivAt (fun s ↦ 1 + (‖ξ‖ ^ 4 / 2) * s) (‖ξ‖ ^ 4 / 2) t := by
      simpa using ((hasDerivAt_id t).const_mul (‖ξ‖ ^ 4 / 2)).const_add 1
    convert (hasDerivAt_exp_half (‖ξ‖ ^ 4) t).fun_mul hlin using 1
    rw [← show (‖ξ‖ ^ 4 / 2) ^ 2 = ‖ξ‖ ^ 2 by linarith]; ring
  · let μ₀ : ℝ := Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) / 2
    have hμsq : μ₀ ^ 2 = (‖ξ‖ ^ 4 / 2) ^ 2 - ‖ξ‖ ^ 2 := by
      dsimp only [μ₀]; rw [div_pow, Real.sq_sqrt (by linarith)]; ring
    rw [show (fun s ↦ waveKernel₀ s ξ + (‖ξ‖ ^ 4 / 2) * waveKernel₁ s ξ) =
        fun s ↦ Real.exp (-(1 / 2) * s * ‖ξ‖ ^ 4) *
          (Real.cosh (s * μ₀) + (‖ξ‖ ^ 4 / 2) * (Real.sinh (s * μ₀) / μ₀)) from by
        ext s; rw [waveKernel₀_of_gt s hgt, waveKernel₁_of_gt s hgt]
        dsimp only [μ₀]; rw [mul_div_assoc]; ring,
      waveKernel₁_of_gt t hgt]
    have hμ₀ : μ₀ ≠ 0 := (div_pos (Real.sqrt_pos.mpr (by linarith)) zero_lt_two).ne'
    have h1 : HasDerivAt (fun s ↦ s * μ₀) μ₀ t := by simpa using (hasDerivAt_id t).mul_const μ₀
    have hc : HasDerivAt (fun s ↦ Real.cosh (s * μ₀)) (Real.sinh (t * μ₀) * μ₀) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cosh (t * μ₀)).comp t h1
    have hs : HasDerivAt (fun s ↦ (‖ξ‖ ^ 4 / 2) * (Real.sinh (s * μ₀) / μ₀))
        ((‖ξ‖ ^ 4 / 2) * Real.cosh (t * μ₀)) t := by
      have hs0 : HasDerivAt (fun s ↦ Real.sinh (s * μ₀)) (Real.cosh (t * μ₀) * μ₀) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sinh (t * μ₀)).comp t h1
      convert (hs0.div_const μ₀).const_mul (‖ξ‖ ^ 4 / 2) using 1; field_simp [hμ₀]
    convert (hasDerivAt_exp_half (‖ξ‖ ^ 4) t).fun_mul (hc.fun_add hs) using 1
    change -(‖ξ‖ ^ 2) * (Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (Real.sinh (t * μ₀) / μ₀)) = _
    rw [show -(‖ξ‖ ^ 2) = -((‖ξ‖ ^ 4 / 2) ^ 2 - μ₀ ^ 2) by linarith [hμsq]]
    field_simp [hμ₀]; ring

/-- Time derivative of `waveKernel₀`. -/
theorem hasDerivAt_waveKernel₀ (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ waveKernel₀ s ξ) (-(‖ξ‖ ^ 2) * waveKernel₁ t ξ -
      (‖ξ‖ ^ 4 / 2) * (waveKernel₀ t ξ - (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ)) t := by
  rw [show (fun s ↦ waveKernel₀ s ξ) = fun s ↦
      (waveKernel₀ s ξ + (‖ξ‖ ^ 4 / 2) * waveKernel₁ s ξ) - (‖ξ‖ ^ 4 / 2) * waveKernel₁ s ξ
    from funext fun s ↦ by ring]
  exact (hasDerivAt_waveKernel₀_add t ξ).sub ((hasDerivAt_waveKernel₁ t ξ).const_mul (‖ξ‖ ^ 4 / 2))

/-- On `‖ξ‖ ^ 8 ≤ 4 * ‖ξ‖ ^ 2`, `|waveKernel₀ t ξ| ≤ Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4)`. -/
theorem abs_waveKernel₀_le_exp_of_le (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ^ 8 ≤ 4 * ‖ξ‖ ^ 2) : |waveKernel₀ t ξ| ≤ Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) := by
  rw [waveKernel₀_of_le t hξ, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- On `‖ξ‖ ^ 8 ≤ 4 * ‖ξ‖ ^ 2` and `t ≥ 0`, `|waveKernel₀ t ξ| ≤ 1`. -/
theorem abs_waveKernel₀_le_one_of_le {t : ℝ} (ht : 0 ≤ t) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ^ 8 ≤ 4 * ‖ξ‖ ^ 2) : |waveKernel₀ t ξ| ≤ 1 :=
  (abs_waveKernel₀_le_exp_of_le t hξ).trans
    (Real.exp_le_one_iff.mpr (by nlinarith [pow_nonneg (norm_nonneg ξ) 4]))

/-- On `‖ξ‖ ^ 8 ≤ 4 * ‖ξ‖ ^ 2` and `t ≥ 0`,
`|waveKernel₁ t ξ| ≤ t * Real.exp (-t * ‖ξ‖ ^ 4 / 2)`. -/
theorem abs_waveKernel₁_le_t_mul_exp_of_le {t : ℝ} (ht : 0 ≤ t) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ‖ξ‖ ^ 8 ≤ 4 * ‖ξ‖ ^ 2) :
    |waveKernel₁ t ξ| ≤ t * Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) := by
  rw [waveKernel₁_eq_exp_mul_t_mul_sinc t hξ, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg ht]
  calc Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (t * |Real.sinc _|)
      ≤ Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) * (t * 1) := by gcongr; exact Real.abs_sinc_le_one _
    _ = t * Real.exp (-(1 / 2) * t * ‖ξ‖ ^ 4) := by ring

/-- When `4 * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 8`, `0 ≤ waveKernel₀ t ξ`. -/
theorem waveKernel₀_nonneg_of_le (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : 4 * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 8) : 0 ≤ waveKernel₀ t ξ := by
  rw [waveKernel₀_eq_exp_roots t hξ]; positivity

/-- When `4 * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 8` and `t ≥ 0`,
`waveKernel₀ t ξ ≤ Real.exp (dampedCharRoot₁ ξ * t)`. -/
theorem waveKernel₀_le_exp_root₁_of_le {t : ℝ} (ht : 0 ≤ t) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : 4 * ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 8) : waveKernel₀ t ξ ≤ Real.exp (dampedCharRoot₁ ξ * t) := by
  rw [waveKernel₀_eq_exp_roots t hξ]
  have hle := mul_le_mul_of_nonneg_right (dampedCharRoot₂_le_dampedCharRoot₁ ξ) ht
  linarith [Real.exp_le_exp.mpr hle]

/-- When `4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8` and `t ≥ 0`, `0 ≤ waveKernel₁ t ξ`. -/
theorem waveKernel₁_nonneg_of_gt {t : ℝ} (ht : 0 ≤ t) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : 4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8) : 0 ≤ waveKernel₁ t ξ := by
  rw [waveKernel₁_eq_exp_roots t hξ]
  refine div_nonneg ?_ (Real.sqrt_nonneg _)
  have hle := mul_le_mul_of_nonneg_right (dampedCharRoot₂_le_dampedCharRoot₁ ξ) ht
  linarith [Real.exp_le_exp.mpr hle]

/-- When `4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8`, `waveKernel₁ t ξ ≤ t * Real.exp (dampedCharRoot₁ ξ * t)`. -/
theorem waveKernel₁_le_t_mul_exp_root₁_of_gt (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : 4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8) : waveKernel₁ t ξ ≤ t * Real.exp (dampedCharRoot₁ ξ * t) := by
  rw [waveKernel₁_eq_exp_roots t hξ]
  set d := Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2)
  have hd : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have hdiff : dampedCharRoot₁ ξ * t - dampedCharRoot₂ ξ * t = d * t := by
    rw [← sub_mul, dampedCharRoot₁_sub_dampedCharRoot₂]
  have hnum : Real.exp (dampedCharRoot₁ ξ * t) - Real.exp (dampedCharRoot₂ ξ * t) =
      Real.exp (dampedCharRoot₁ ξ * t) * (1 - Real.exp (-(d * t))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; linarith
  rw [hnum, div_le_iff₀ hd]
  calc Real.exp (dampedCharRoot₁ ξ * t) * (1 - Real.exp (-(d * t)))
      ≤ Real.exp (dampedCharRoot₁ ξ * t) * (d * t) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(d * t))]) (Real.exp_pos _).le
    _ = t * Real.exp (dampedCharRoot₁ ξ * t) * d := by ring

/-- When `4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8`, `waveKernel₁ t ξ ≤ exp (λ₁ t) / √(‖ξ‖⁸ - 4‖ξ‖²)`. -/
theorem waveKernel₁_le_exp_root₁_div_sqrt_of_gt (t : ℝ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : 4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8) :
    waveKernel₁ t ξ ≤ Real.exp (dampedCharRoot₁ ξ * t) / Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) := by
  rw [waveKernel₁_eq_exp_roots t hξ]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (dampedCharRoot₂ ξ * t)])
    (Real.sqrt_nonneg _)

private lemma dampedCharRoot₁_le_neg_half_of_mid {ξ : EuclideanSpace ℝ (Fin n)}
    (h1 : 1 ≤ ‖ξ‖) (h2 : ‖ξ‖ ≤ Real.sqrt 2) (hgt : 4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8) :
    dampedCharRoot₁ ξ ≤ -(1 / 2 : ℝ) := by
  have hroot := dampedCharRoot₁_le_neg_inv_sq (norm_ne_zero_iff.mp (by linarith)) hgt.le
  have hsq : ‖ξ‖ ^ 2 ≤ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg ξ) h2 2; rwa [Real.sq_sqrt zero_le_two] at h
  linarith [show (1 / 2 : ℝ) ≤ (‖ξ‖ ^ 2)⁻¹ by rw [one_div]; exact inv_anti₀ (by positivity) hsq]

/-- Intermediate-frequency exponential decay of `waveKernel₀` on `1 ≤ ‖ξ‖ ≤ Real.sqrt 2`. -/
theorem abs_waveKernel₀_le_exp_mid {t : ℝ} (ht : 0 ≤ t) {ξ : EuclideanSpace ℝ (Fin n)}
    (h1 : 1 ≤ ‖ξ‖) (h2 : ‖ξ‖ ≤ Real.sqrt 2) : |waveKernel₀ t ξ| ≤ Real.exp (-t / 2) := by
  by_cases hle : ‖ξ‖ ^ 8 ≤ 4 * ‖ξ‖ ^ 2
  · exact (abs_waveKernel₀_le_exp_of_le t hle).trans
      (Real.exp_le_exp.mpr (by nlinarith [one_le_pow₀ h1 (n := 4)]))
  · have hgt : 4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8 := lt_of_not_ge hle
    rw [abs_of_nonneg (waveKernel₀_nonneg_of_le t hgt.le)]
    exact (waveKernel₀_le_exp_root₁_of_le ht hgt.le).trans
      (Real.exp_le_exp.mpr (by nlinarith [dampedCharRoot₁_le_neg_half_of_mid h1 h2 hgt]))

/-- Intermediate-frequency exponential decay of `waveKernel₁` on `1 ≤ ‖ξ‖ ≤ Real.sqrt 2`. -/
theorem abs_waveKernel₁_le_exp_mid {t : ℝ} (ht : 0 ≤ t) {ξ : EuclideanSpace ℝ (Fin n)}
    (h1 : 1 ≤ ‖ξ‖) (h2 : ‖ξ‖ ≤ Real.sqrt 2) : |waveKernel₁ t ξ| ≤ t * Real.exp (-t / 2) := by
  by_cases hle : ‖ξ‖ ^ 8 ≤ 4 * ‖ξ‖ ^ 2
  · refine (abs_waveKernel₁_le_t_mul_exp_of_le ht hle).trans ?_
    gcongr; nlinarith [one_le_pow₀ h1 (n := 4)]
  · have hgt : 4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8 := lt_of_not_ge hle
    rw [abs_of_nonneg (waveKernel₁_nonneg_of_gt ht hgt)]
    refine (waveKernel₁_le_t_mul_exp_root₁_of_gt t hgt).trans ?_
    gcongr; nlinarith [dampedCharRoot₁_le_neg_half_of_mid h1 h2 hgt]

private lemma waveKernel₁_bound_cases {t : ℝ} (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin n)) :
    (|waveKernel₁ t ξ| ≤ t ∧ ‖ξ‖ ^ 2 ≤ 2 ∧ ‖ξ‖ ≤ 2) ∨
      (1 < ‖ξ‖ ∧ ξ ≠ 0 ∧ 0 ≤ waveKernel₁ t ξ ∧ waveKernel₁ t ξ ≤ Real.sqrt 2 / ‖ξ‖ ^ 4) := by
  by_cases h8 : ‖ξ‖ ^ 8 ≤ 8 * ‖ξ‖ ^ 2
  · have hr2 : ‖ξ‖ ^ 2 ≤ 2 := by
      by_contra hlt; push Not at hlt
      have h6 : 8 < ‖ξ‖ ^ 6 := by
        nlinarith [sq_nonneg (‖ξ‖ ^ 2), show (‖ξ‖ ^ 2) ^ 3 = ‖ξ‖ ^ 6 by ring,
          pow_lt_pow_left₀ hlt zero_le_two (by norm_num : 3 ≠ 0)]
      nlinarith [show ‖ξ‖ ^ 8 = ‖ξ‖ ^ 2 * ‖ξ‖ ^ 6 by ring]
    refine Or.inl ⟨?_, hr2, by nlinarith⟩
    by_cases h4 : ‖ξ‖ ^ 8 ≤ 4 * ‖ξ‖ ^ 2
    · exact (abs_waveKernel₁_le_t_mul_exp_of_le ht h4).trans (mul_le_of_le_one_right ht
        (Real.exp_le_one_iff.mpr (by nlinarith [pow_nonneg (norm_nonneg ξ) 4])))
    · have hgt : 4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8 := lt_of_not_ge h4
      rw [abs_of_nonneg (waveKernel₁_nonneg_of_gt ht hgt)]
      exact (waveKernel₁_le_t_mul_exp_root₁_of_gt t hgt).trans (mul_le_of_le_one_right ht
        (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (dampedCharRoot₁_nonpos ξ) ht)))
  · have hgt8 : 8 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8 := lt_of_not_ge h8
    have hr1 : 1 < ‖ξ‖ := by
      by_contra hle1; push Not at hle1
      have h6 : ‖ξ‖ ^ 6 ≤ 1 := pow_le_one₀ (norm_nonneg ξ) hle1
      nlinarith [sq_nonneg ‖ξ‖, show ‖ξ‖ ^ 8 = ‖ξ‖ ^ 2 * ‖ξ‖ ^ 6 by ring]
    have hξ0 : ξ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hgt4 : 4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8 := by linarith [sq_pos_of_pos (by linarith : 0 < ‖ξ‖)]
    refine Or.inr ⟨hr1, hξ0, waveKernel₁_nonneg_of_gt ht hgt4, ?_⟩
    have hsqrt_lo : ‖ξ‖ ^ 4 / Real.sqrt 2 ≤ Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two),
        ← Real.sqrt_sq (pow_nonneg (norm_nonneg ξ) 4), ← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_sqrt (by nlinarith [show (‖ξ‖ ^ 4) ^ 2 = ‖ξ‖ ^ 8 by ring])
    have hexp1 : Real.exp (dampedCharRoot₁ ξ * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (dampedCharRoot₁_nonpos ξ) ht)
    refine (waveKernel₁_le_exp_root₁_div_sqrt_of_gt t hgt4).trans ?_
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (pow_pos (by linarith : 0 < ‖ξ‖) 4)]
    calc Real.exp (dampedCharRoot₁ ξ * t) * ‖ξ‖ ^ 4 ≤ 1 * ‖ξ‖ ^ 4 := by gcongr
      _ = Real.sqrt 2 * (‖ξ‖ ^ 4 / Real.sqrt 2) := by
          field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
      _ ≤ Real.sqrt 2 * Real.sqrt (‖ξ‖ ^ 8 - 4 * ‖ξ‖ ^ 2) := by gcongr

private lemma abs_waveKernel₀_pm_global {t : ℝ} (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin n)) :
    |waveKernel₀ t ξ| + (‖ξ‖ ^ 4 / 2) * |waveKernel₁ t ξ| ≤ 2 * (1 + t) := by
  have h0 : |waveKernel₀ t ξ| ≤ 1 := by
    by_cases hle : ‖ξ‖ ^ 8 ≤ 4 * ‖ξ‖ ^ 2
    · exact abs_waveKernel₀_le_one_of_le ht hle
    · have hgt : 4 * ‖ξ‖ ^ 2 < ‖ξ‖ ^ 8 := lt_of_not_ge hle
      rw [abs_of_nonneg (waveKernel₀_nonneg_of_le t hgt.le)]
      exact (waveKernel₀_le_exp_root₁_of_le ht hgt.le).trans (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (dampedCharRoot₁_nonpos ξ) ht))
  have h1 : (‖ξ‖ ^ 4 / 2) * |waveKernel₁ t ξ| ≤ max (2 * t) 1 := by
    rcases waveKernel₁_bound_cases ht ξ with ⟨he1, hr2, _⟩ | ⟨_, hξ0, hpos, he1⟩
    · have hr4 : ‖ξ‖ ^ 4 ≤ 4 := by nlinarith [sq_nonneg (‖ξ‖ ^ 2)]
      calc (‖ξ‖ ^ 4 / 2) * |waveKernel₁ t ξ| ≤ (4 / 2) * t := by gcongr
        _ = 2 * t := by ring
        _ ≤ max (2 * t) 1 := le_max_left _ _
    · rw [abs_of_nonneg hpos]
      calc (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ ≤ (‖ξ‖ ^ 4 / 2) * (Real.sqrt 2 / ‖ξ‖ ^ 4) := by gcongr
        _ = Real.sqrt 2 / 2 := by field_simp [norm_ne_zero_iff.mpr hξ0]
        _ ≤ 1 := by
            rw [div_le_one zero_lt_two]
            exact Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
        _ ≤ max (2 * t) 1 := le_max_right _ _
  linarith [max_le (by linarith : 2 * t ≤ 1 + 2 * t) (by linarith : (1 : ℝ) ≤ 1 + 2 * t)]

/-- Global uniform bound for `waveKernel₀ t ξ + (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ` when `t ≥ 0`. -/
theorem abs_waveKernel₀_add_global {t : ℝ} (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin n)) :
    |waveKernel₀ t ξ + (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ| ≤ 2 * (1 + t) :=
  (abs_add_le _ _).trans (by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ ‖ξ‖ ^ 4 / 2 by positivity)]
    exact abs_waveKernel₀_pm_global ht ξ)

/-- Global uniform bound for `waveKernel₀ t ξ - (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ` when `t ≥ 0`. -/
theorem abs_waveKernel₀_sub_global {t : ℝ} (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin n)) :
    |waveKernel₀ t ξ - (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ| ≤ 2 * (1 + t) :=
  (abs_sub _ _).trans (by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ ‖ξ‖ ^ 4 / 2 by positivity)]
    exact abs_waveKernel₀_pm_global ht ξ)

/-- Global uniform bound `(1 + ‖ξ‖) * |waveKernel₁ t ξ| ≤ 3 * (1 + t)` when `t ≥ 0`. -/
theorem one_add_norm_mul_abs_waveKernel₁_global {t : ℝ} (ht : 0 ≤ t)
    (ξ : EuclideanSpace ℝ (Fin n)) : (1 + ‖ξ‖) * |waveKernel₁ t ξ| ≤ 3 * (1 + t) := by
  rcases waveKernel₁_bound_cases ht ξ with ⟨he1, _, hr⟩ | ⟨hr1, hξ0, hpos, he1⟩
  · calc (1 + ‖ξ‖) * |waveKernel₁ t ξ| ≤ 3 * t :=
          mul_le_mul (by linarith) he1 (abs_nonneg _) (by norm_num)
      _ ≤ 3 * (1 + t) := by linarith
  · rw [abs_of_nonneg hpos]
    have hr3 : 1 ≤ ‖ξ‖ ^ 3 := one_le_pow₀ hr1.le
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc (1 + ‖ξ‖) * waveKernel₁ t ξ ≤ (2 * ‖ξ‖) * (Real.sqrt 2 / ‖ξ‖ ^ 4) :=
          mul_le_mul (by linarith) he1 hpos (by positivity)
      _ = 2 * Real.sqrt 2 / ‖ξ‖ ^ 3 := by field_simp [norm_ne_zero_iff.mpr hξ0]
      _ ≤ 2 * (3 / 2) / 1 := by gcongr
      _ ≤ 3 * (1 + t) := by norm_num; linarith

/-- Global uniform bound `‖ξ‖ ^ 2 * |waveKernel₁ t ξ| ≤ 2 * (1 + t)` when `t ≥ 0`. -/
theorem norm_sq_mul_abs_waveKernel₁_global {t : ℝ} (ht : 0 ≤ t)
    (ξ : EuclideanSpace ℝ (Fin n)) : ‖ξ‖ ^ 2 * |waveKernel₁ t ξ| ≤ 2 * (1 + t) := by
  rcases waveKernel₁_bound_cases ht ξ with ⟨he1, hr2, _⟩ | ⟨hr1, hξ0, hpos, he1⟩
  · exact (mul_le_mul hr2 he1 (abs_nonneg _) (by positivity)).trans (by linarith)
  · rw [abs_of_nonneg hpos]
    have hr2 : 1 ≤ ‖ξ‖ ^ 2 := one_le_pow₀ hr1.le
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc ‖ξ‖ ^ 2 * waveKernel₁ t ξ ≤ ‖ξ‖ ^ 2 * (Real.sqrt 2 / ‖ξ‖ ^ 4) := by gcongr
      _ = Real.sqrt 2 / ‖ξ‖ ^ 2 := by field_simp [norm_ne_zero_iff.mpr hξ0]
      _ ≤ 2 / 1 := by gcongr
      _ ≤ 2 * (1 + t) := by linarith

/-- Fourier-space solution $\hat{u}(t, \xi)$. -/
def waveFourierSol (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (waveKernel₀ t ξ : ℂ) * u₀hat ξ +
    (waveKernel₁ t ξ : ℂ) * (((‖ξ‖ ^ 4 / 2 : ℝ) : ℂ) * u₀hat ξ + u₁hat ξ)

/-- Unfolding identity for `waveFourierSol`. -/
theorem waveFourierSol_def (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : waveFourierSol u₀hat u₁hat t ξ =
      (waveKernel₀ t ξ : ℂ) * u₀hat ξ +
        (waveKernel₁ t ξ : ℂ) * (((‖ξ‖ ^ 4 / 2 : ℝ) : ℂ) * u₀hat ξ + u₁hat ξ) := by rfl

/-- Initial condition at `t = 0`: `waveFourierSol u₀hat u₁hat 0 ξ = u₀hat ξ`. -/
@[simp] theorem waveFourierSol_zero (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) : waveFourierSol u₀hat u₁hat 0 ξ = u₀hat ξ := by
  simp [waveFourierSol_def]

/-- Separation of initial data in `waveFourierSol`. -/
theorem waveFourierSol_eq_add (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : waveFourierSol u₀hat u₁hat t ξ =
      ((waveKernel₀ t ξ + (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ : ℝ) : ℂ) * u₀hat ξ +
        (waveKernel₁ t ξ : ℂ) * u₁hat ξ := by rw [waveFourierSol_def]; push_cast; ring

/-- First time derivative of `waveFourierSol` at `(t, ξ)`. -/
theorem hasDerivAt_waveFourierSol (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ waveFourierSol u₀hat u₁hat s ξ)
      (((-(‖ξ‖ ^ 2) * waveKernel₁ t ξ : ℝ) : ℂ) * u₀hat ξ +
        ((waveKernel₀ t ξ - (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ : ℝ) : ℂ) * u₁hat ξ) t := by
  rw [show (fun s ↦ waveFourierSol u₀hat u₁hat s ξ) = fun s ↦
      ((waveKernel₀ s ξ + (‖ξ‖ ^ 4 / 2) * waveKernel₁ s ξ : ℝ) : ℂ) * u₀hat ξ +
        (waveKernel₁ s ξ : ℂ) * u₁hat ξ from funext fun s ↦ waveFourierSol_eq_add u₀hat u₁hat s ξ]
  exact (((hasDerivAt_waveKernel₀_add t ξ).ofReal_comp).mul_const (u₀hat ξ)).add
    (((hasDerivAt_waveKernel₁ t ξ).ofReal_comp).mul_const (u₁hat ξ))

/-- Second-order ODE in Fourier space for `waveFourierSol`. -/
theorem hasDerivAt_waveFourierSol_deriv (u₀hat u₁hat : EuclideanSpace ℝ (Fin n) → ℂ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ (((-(‖ξ‖ ^ 2) * waveKernel₁ s ξ : ℝ) : ℂ) * u₀hat ξ +
        ((waveKernel₀ s ξ - (‖ξ‖ ^ 4 / 2) * waveKernel₁ s ξ : ℝ) : ℂ) * u₁hat ξ))
      (-(((‖ξ‖ ^ 2 : ℝ) : ℂ) * waveFourierSol u₀hat u₁hat t ξ) - ((‖ξ‖ ^ 4 : ℝ) : ℂ) *
        ((((-(‖ξ‖ ^ 2) * waveKernel₁ t ξ : ℝ) : ℂ) * u₀hat ξ +
          ((waveKernel₀ t ξ - (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ : ℝ) : ℂ) * u₁hat ξ))) t := by
  have h0 := (((hasDerivAt_waveKernel₁ t ξ).const_mul (-(‖ξ‖ ^ 2))).ofReal_comp).mul_const (u₀hat ξ)
  have hdiff : HasDerivAt (fun s ↦ waveKernel₀ s ξ - (‖ξ‖ ^ 4 / 2) * waveKernel₁ s ξ)
      (-(‖ξ‖ ^ 2) * waveKernel₁ t ξ -
        ‖ξ‖ ^ 4 * (waveKernel₀ t ξ - (‖ξ‖ ^ 4 / 2) * waveKernel₁ t ξ)) t := by
    convert (hasDerivAt_waveKernel₀ t ξ).sub
      ((hasDerivAt_waveKernel₁ t ξ).const_mul (‖ξ‖ ^ 4 / 2)) using 1; ring
  convert h0.add ((hdiff.ofReal_comp).mul_const (u₁hat ξ)) using 1
  rw [waveFourierSol_eq_add]; push_cast; ring

end WaveKernels
end Papers.arxiv_1907_09299
