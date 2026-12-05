module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Madhuri Patil, Sachin Bhalekar, "Analysis of solution trajectories of linear fractional order
systems", arXiv:1904.08715v1, https://arxiv.org/abs/1904.08715v1 (Pramana 94.1 (2020): 1-14,
DOI: 10.1007/s12043-020-01951-8). Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1904_08715.MittagLefflerMatrix
public import Papers.arxiv_1904_08715.Preliminaries

import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 3 Observations (3)–(5): Fractional Linear Trajectories

Formalizes Section 3 (Observations (3), (4), and (5), equations `(3.13)`–`(3.14)`) of Madhuri
Patil and Sachin Bhalekar, *Analysis of solution trajectories of linear fractional order systems*
(`arXiv:1904.08715`, `1.tex`).

## Main declarations

- **Observation `(3)` (`(3.13)`, `α = 7 / 10`)** (`EuclideanGeometry`):
  - `obs3Mat`, `obs3Mat_def`, `obs3Mat_eq_of`,
    `obs3Sol`, `obs3Sol_def`, `obs3Sol_zero`,
    `obs3Sol_closedForm`, `norm_obs3Sol`,
    `caputoDeriv_obs3Sol`, `caputoDerivAt_obs3Sol`.
  - `obs3Sol_tendsto_zero`: asymptotic decay `obs3Sol x₀ t → 0` as `t → ∞` via
    sectorial decay of `Complex.mittagLeffler`.
  - `obs3Sol_shifted_ne`: non-semigroup trajectory divergence
    `obs3Sol (WithLp.ofLp (obs3Sol x₀ t₁)) ≠ fun t ↦ obs3Sol x₀ (t + t₁)` for any `t₁ > 0` with
    `obs3Sol x₀ t₁ ≠ 0`, proved by comparing `t^(7 / 10)` and `O(t)` growth as `t → 0⁺`.
  - `obs3Sol_exists_different_paths`: for every `x₀ ≠ 0`, there exists `t₁ > 0`
    such that the second trajectory omits `obs3Sol x₀ 0` and has a strictly different forward
    image on `[0, ∞)`.
- **Observations `(4)` and `(5)` (`(3.14)`, `α = 1 / 10`)** (`EuclideanGeometry`):
  - `obs4Alpha`, `obs4Alpha_def`,
    `obs4Mat`, `obs4Mat_def`, `obs4Mat_eq_of`,
    `obs4Sol`, `obs4Sol_def`, `obs4Sol_zero`,
    `obs4Sol_closedForm`, `norm_obs4Sol`,
    `caputoDeriv_obs4Sol`, `caputoDerivAt_obs4Sol`.
  - `obs4Sol_at_50`: exact evaluation of `obs4Sol ![1, 1] 50` in terms of
    `Complex.mittagLefflerOne (1 / 10) ((983469 / 1000000 + 181075 / 1000000 * I) * 50^(1/10))`.
  - `obs4Sol_linear_relation`,
    `obs4Sol_linear_relation_rotScaleMat2`: exact linear transformation
    `Y t = E_{1/10}(t₁^{1/10} A) X(t)` between the restarted and original trajectories.
  - `obs4Sol_self_intersection_forward`,
    `obs4Sol_self_intersection_iff`,
    `obs5_loop_traversal_time_Ioo`: preservation of self-intersection points,
    loop interval `(12.35, 34)`, and loop traversal times `s₂ - s₁`.
  - `obs5_speed_scaling`,
    `obs5_scaled_orthogonal_decomposition`: exact speed scaling law
    `curveSpeed Y t = ‖w₁‖ * curveSpeed (obs4Sol x₀) t` and rotation-dilation decomposition.

## Source correspondence

- `1.tex`:
  - Observation `(3)`, eq. `(3.13)` (lines 156–172): `obs3Mat`,
    `obs3Sol`, `caputoDeriv_obs3Sol`,
    `obs3Sol_closedForm`, `obs3Sol_tendsto_zero`,
    `obs3Sol_shifted_ne`, `obs3Sol_exists_different_paths`.
  - Observation `(4)`, eq. `(3.14)` (lines 174–192): `obs4Alpha`,
    `obs4Mat`, `obs4Sol`,
    `caputoDeriv_obs4Sol`, `obs4Sol_at_50`,
    `obs4Sol_linear_relation`,
    `obs4Sol_self_intersection_forward`,
    `obs4Sol_self_intersection_iff`.
  - Observation `(5)` (lines 194–203): `obs5_loop_traversal_time_Ioo`,
    `obs5_speed_scaling`,
    `obs5_scaled_orthogonal_decomposition`.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Matrix Real Topology

namespace Papers.arxiv_1904_08715

open EuclideanGeometry

section RotScaleHelpers

private lemma toLp_rotScaleMat2_mulVec (u v : ℝ) (x : Fin 2 → ℝ) :
    WithLp.toLp 2 ((rotScaleMat2 u v).mulVec x) =
      WithLp.toLp 2 ![u * x 0 + v * x 1, -v * x 0 + u * x 1] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotScaleMat2_zero_zero,
      rotScaleMat2_zero_one, rotScaleMat2_one_zero, rotScaleMat2_one_one]

private lemma norm_toLp_rotScaleMat2_mulVec (u v : ℝ) (x : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 ((rotScaleMat2 u v).mulVec x)‖ =
      ‖(u : ℂ) + (v : ℂ) * Complex.I‖ * ‖WithLp.toLp 2 x‖ := by
  have hsq : ‖WithLp.toLp 2 ((rotScaleMat2 u v).mulVec x)‖ ^ 2 =
      (‖(u : ℂ) + (v : ℂ) * Complex.I‖ * ‖WithLp.toLp 2 x‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.normSq_apply,
      ← real_inner_self_eq_norm_sq (WithLp.toLp 2 ((rotScaleMat2 u v).mulVec x)),
      ← real_inner_self_eq_norm_sq (WithLp.toLp 2 x),
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      rotScaleMat2_zero_zero, rotScaleMat2_zero_one,
      rotScaleMat2_one_zero, rotScaleMat2_one_one,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hrhs : 0 ≤ ‖(u : ℂ) + (v : ℂ) * Complex.I‖ * ‖WithLp.toLp 2 x‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 ((rotScaleMat2 u v).mulVec x))]

private lemma norm_toLp_rotScaleMat2_complex_mulVec (z : ℂ) (x : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 ((rotScaleMat2 z.re z.im).mulVec x)‖ = ‖z‖ * ‖WithLp.toLp 2 x‖ := by
  simpa [Complex.re_add_im] using norm_toLp_rotScaleMat2_mulVec z.re z.im x

private lemma rotScaleMat2_mulVec_injective {u v : ℝ} (h : (u : ℂ) + (v : ℂ) * Complex.I ≠ 0) :
    Function.Injective (rotScaleMat2 u v).mulVec := by
  intro x y hxy
  have hsub : (rotScaleMat2 u v).mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hnorm : ‖(u : ℂ) + (v : ℂ) * Complex.I‖ * ‖WithLp.toLp 2 (x - y)‖ = 0 := by
    rw [← norm_toLp_rotScaleMat2_mulVec, hsub]
    simp
  have hzero : WithLp.toLp 2 (x - y) = 0 :=
    norm_eq_zero.mp ((mul_eq_zero.mp hnorm).resolve_left (norm_ne_zero_iff.mpr h))
  ext i
  exact sub_eq_zero.mp (by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) hzero)

private lemma mittagLefflerOne_smul_rotScaleMat2 {α : ℝ} (hα : 0 < α) (a b : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    mittagLefflerOne α ((t ^ α) • rotScaleMat2 a b) =
      rotScaleMat2
        (Complex.mittagLefflerOne α
          (((a : ℂ) + (b : ℂ) * Complex.I) * (t : ℂ) ^ (α : ℂ))).re
        (Complex.mittagLefflerOne α
          (((a : ℂ) + (b : ℂ) * Complex.I) * (t : ℂ) ^ (α : ℂ))).im := by
  rw [smul_rotScaleMat2, mittagLefflerOne_rotScaleMat2 hα]
  have harg : (((t ^ α * a : ℝ) : ℂ) + ((t ^ α * b : ℝ) : ℂ) * Complex.I) =
      ((a : ℂ) + (b : ℂ) * Complex.I) * (t : ℂ) ^ (α : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cpow ht α]
    ring
  rw [harg]

private lemma toLp_linearFDESol_rotScaleMat2 {α : ℝ} (hα : 0 < α) (a b : ℝ) (x₀ : Fin 2 → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    WithLp.toLp 2 (linearFDESol α (rotScaleMat2 a b) x₀ t) =
      WithLp.toLp 2
        ((rotScaleMat2
            (Complex.mittagLefflerOne α
              (((a : ℂ) + (b : ℂ) * Complex.I) * (t : ℂ) ^ (α : ℂ))).re
            (Complex.mittagLefflerOne α
              (((a : ℂ) + (b : ℂ) * Complex.I) * (t : ℂ) ^ (α : ℂ))).im).mulVec x₀) := by
  rw [linearFDESol_def, mittagLefflerOne_smul_rotScaleMat2 hα a b ht]

private lemma norm_toLp_linearFDESol_rotScaleMat2 {α : ℝ} (hα : 0 < α) (a b : ℝ)
    (x₀ : Fin 2 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖WithLp.toLp 2 (linearFDESol α (rotScaleMat2 a b) x₀ t)‖ =
      ‖Complex.mittagLefflerOne α
          (((a : ℂ) + (b : ℂ) * Complex.I) * (t : ℂ) ^ (α : ℂ))‖ *
        ‖WithLp.toLp 2 x₀‖ := by
  rw [toLp_linearFDESol_rotScaleMat2 hα a b x₀ ht, norm_toLp_rotScaleMat2_complex_mulVec]

private lemma norm_toLp_linearFDESol_rotScaleMat2_sub_zero {α : ℝ} (hα : 0 < α) (a b : ℝ)
    (x₀ : Fin 2 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖WithLp.toLp 2 (linearFDESol α (rotScaleMat2 a b) x₀ t) -
        WithLp.toLp 2 x₀‖ =
      ‖Complex.mittagLefflerOne α
          (((a : ℂ) + (b : ℂ) * Complex.I) * (t : ℂ) ^ (α : ℂ)) - 1‖ *
        ‖WithLp.toLp 2 x₀‖ := by
  set w : ℂ := Complex.mittagLefflerOne α (((a : ℂ) + (b : ℂ) * Complex.I) * (t : ℂ) ^ (α : ℂ))
  have hsub : WithLp.toLp 2 (linearFDESol α (rotScaleMat2 a b) x₀ t) -
        WithLp.toLp 2 x₀ =
      WithLp.toLp 2 ((rotScaleMat2 (w - 1).re (w - 1).im).mulVec x₀) := by
    rw [toLp_linearFDESol_rotScaleMat2 hα a b x₀ ht]
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotScaleMat2_zero_zero,
        rotScaleMat2_zero_one, rotScaleMat2_one_zero,
        rotScaleMat2_one_one] <;> ring
  rw [hsub, norm_toLp_rotScaleMat2_complex_mulVec]

end RotScaleHelpers

/-! ### Observation `(3)`: System `(3.13)` (`α = 7 / 10`) -/

section Observation3

/-- Coefficient matrix $\begin{bmatrix} -1 & 3 \\ -3 & -1 \end{bmatrix}$ of the fractional linear
planar system `(3.13)` in Observation `(3)`. -/
def obs3Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  rotScaleMat2 (-1) 3

/-- Definitional unfolding of `obs3Mat`. -/
theorem obs3Mat_def : obs3Mat = rotScaleMat2 (-1) 3 := rfl

/-- Matrix-literal representation of `obs3Mat`. -/
theorem obs3Mat_eq_of : obs3Mat = Matrix.of ![![-1, 3], ![-3, -1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [obs3Mat_def]

@[simp] theorem obs3Mat_zero_zero : obs3Mat 0 0 = -1 := rfl
@[simp] theorem obs3Mat_zero_one : obs3Mat 0 1 = 3 := rfl
@[simp] theorem obs3Mat_one_zero : obs3Mat 1 0 = -3 := rfl
@[simp] theorem obs3Mat_one_one : obs3Mat 1 1 = -1 := rfl

/-- Analytic solution $X(t) = E_{7/10}(t^{7/10}\,\mathrm{obs3Mat})\, x_0$ of system `(3.13)`
with initial condition $X(0) = x_0$ in $\mathbb{R}^2$. -/
noncomputable def obs3Sol (x₀ : Fin 2 → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (linearFDESol (7 / 10) obs3Mat x₀ t)

/-- Definitional unfolding of `obs3Sol`. -/
theorem obs3Sol_def (x₀ : Fin 2 → ℝ) (t : ℝ) :
    obs3Sol x₀ t = WithLp.toLp 2 (linearFDESol (7 / 10) obs3Mat x₀ t) := rfl

/-- Initial value $X(0) = x_0$ for `obs3Sol`. -/
@[simp]
theorem obs3Sol_zero (x₀ : Fin 2 → ℝ) : obs3Sol x₀ 0 = WithLp.toLp 2 x₀ := by
  rw [obs3Sol_def, linearFDESol_zero (by norm_num)]

/-- `obs3Sol x₀` satisfies the Caputo fractional differential system
${}_0^C\mathrm{D}_t^{7/10} X(t) = \mathrm{obs3Mat}\, X(t)$ for every $t > 0$. -/
theorem caputoDeriv_obs3Sol (x₀ : Fin 2 → ℝ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.caputoDeriv (7 / 10) 0 (obs3Sol x₀) t =
      WithLp.toLp 2 (obs3Mat.mulVec (WithLp.ofLp (obs3Sol x₀ t))) := by
  have hfun : obs3Sol x₀ = fun s ↦
      (WithLp.toLp 2 (linearFDESol (7 / 10) obs3Mat x₀ s) : EuclideanSpace ℝ (Fin 2)) :=
    funext (obs3Sol_def x₀)
  rw [hfun]
  exact caputoDeriv_toLp_linearFDESol (by norm_num : (0 : ℝ) < 7 / 10)
    (by norm_num : (7 / 10 : ℝ) < 1) obs3Mat x₀ ht

/-- Piecewise Caputo derivative verification for `obs3Sol x₀` at order $7 / 10$ for every
$t > 0$. -/
theorem caputoDerivAt_obs3Sol (x₀ : Fin 2 → ℝ) {t : ℝ} (ht : 0 < t) :
    caputoDerivAt (7 / 10) (obs3Sol x₀) t =
      WithLp.toLp 2 (obs3Mat.mulVec (WithLp.ofLp (obs3Sol x₀ t))) := by
  rw [caputoDerivAt_of_mem_Ioo (by norm_num) (by norm_num),
    caputoDeriv_obs3Sol x₀ ht]

/-- Closed-form coordinate representation of `obs3Sol x₀ t` for $t \ge 0$ via
`mittagLefflerOne_rotScaleMat2`. -/
theorem obs3Sol_closedForm (x₀ : Fin 2 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let w : ℂ := Complex.mittagLefflerOne (7 / 10)
      ((-1 + 3 * Complex.I) * (t : ℂ) ^ (7 / 10 : ℂ))
    obs3Sol x₀ t =
      WithLp.toLp 2 ![w.re * x₀ 0 + w.im * x₀ 1, -w.im * x₀ 0 + w.re * x₀ 1] := by
  dsimp only
  rw [obs3Sol_def, obs3Mat_def]
  have h1 := toLp_linearFDESol_rotScaleMat2 (by norm_num : (0 : ℝ) < 7 / 10) (-1) 3 x₀ ht
  push_cast at h1
  rw [h1, toLp_rotScaleMat2_mulVec]

/-- First coordinate of `obs3Sol x₀ t` for $t \ge 0$. -/
theorem obs3Sol_apply_zero (x₀ : Fin 2 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let w : ℂ := Complex.mittagLefflerOne (7 / 10)
      ((-1 + 3 * Complex.I) * (t : ℂ) ^ (7 / 10 : ℂ))
    obs3Sol x₀ t 0 = w.re * x₀ 0 + w.im * x₀ 1 := by
  dsimp only
  rw [obs3Sol_closedForm x₀ ht]
  simp

/-- Second coordinate of `obs3Sol x₀ t` for $t \ge 0$. -/
theorem obs3Sol_apply_one (x₀ : Fin 2 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let w : ℂ := Complex.mittagLefflerOne (7 / 10)
      ((-1 + 3 * Complex.I) * (t : ℂ) ^ (7 / 10 : ℂ))
    obs3Sol x₀ t 1 = -w.im * x₀ 0 + w.re * x₀ 1 := by
  dsimp only
  rw [obs3Sol_closedForm x₀ ht]
  simp

/-- Euclidean norm of `obs3Sol x₀ t` for $t \ge 0$. -/
theorem norm_obs3Sol (x₀ : Fin 2 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖obs3Sol x₀ t‖ =
      ‖Complex.mittagLefflerOne (7 / 10)
          ((-1 + 3 * Complex.I) * (t : ℂ) ^ (7 / 10 : ℂ))‖ *
        ‖WithLp.toLp 2 x₀‖ := by
  rw [obs3Sol_def, obs3Mat_def]
  have h1 := norm_toLp_linearFDESol_rotScaleMat2 (by norm_num : (0 : ℝ) < 7 / 10) (-1) 3 x₀ ht
  push_cast at h1
  exact h1

private lemma pi_div_two_lt_abs_arg_of_re_neg {z : ℂ} (hz : z.re < 0) :
    π / 2 < |Complex.arg z| := by
  have hcos : Real.cos |Complex.arg z| < 0 := by
    rw [Real.cos_abs]
    have hmul : ‖z‖ * Real.cos (Complex.arg z) < 0 := by
      simpa [Complex.norm_mul_cos_arg] using hz
    nlinarith [norm_nonneg z]
  by_contra hle
  push Not at hle
  have hnn : 0 ≤ Real.cos |Complex.arg z| :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, abs_nonneg z.arg], hle⟩
  linarith

private lemma exists_norm_mittagLefflerOne_obs3_le :
    ∃ C > 0, ∀ t : ℝ, 0 < t →
      ‖Complex.mittagLefflerOne (7 / 10)
          ((-1 + 3 * Complex.I) * (t : ℂ) ^ (7 / 10 : ℂ))‖ ≤
        C / (1 + ‖(-1 : ℂ) + 3 * Complex.I‖ * t ^ (7 / 10 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := Complex.exists_norm_mittagLeffler_le_div_one_add_norm
    (α := 7 / 10) (by norm_num) (1 : ℂ) (r := π / 2)
    (by nlinarith [Real.pi_pos]) (lt_min (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  let z : ℂ := (-1 + 3 * Complex.I) * (t : ℂ) ^ (7 / 10 : ℂ)
  have hre : z.re < 0 := by
    have hz_eq : z = (-1 + 3 * Complex.I) * ((t ^ (7 / 10 : ℝ) : ℝ) : ℂ) := by
      dsimp only [z]
      rw [Complex.ofReal_cpow ht.le (7 / 10)]
      push_cast
      rfl
    have hre_eq : ((-1 + 3 * Complex.I) * ((t ^ (7 / 10 : ℝ) : ℝ) : ℂ)).re =
        -(t ^ (7 / 10 : ℝ)) := by
      simp [Complex.mul_re]
    rw [hz_eq, hre_eq]
    linarith [Real.rpow_pos_of_pos ht (7 / 10 : ℝ)]
  have harg : π / 2 ≤ |Complex.arg z| := (pi_div_two_lt_abs_arg_of_re_neg hre).le
  have hml := hbd z harg
  have hnorm_z : ‖z‖ = ‖(-1 : ℂ) + 3 * Complex.I‖ * t ^ (7 / 10 : ℝ) := by
    dsimp only [z]
    rw [norm_mul, show (7 / 10 : ℂ) = ((7 / 10 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.ofReal_re]
  rw [hnorm_z] at hml
  dsimp only [z] at hml
  rw [Complex.mittagLefflerOne_def]
  push_cast at hml
  exact hml

/-- Every solution trajectory `obs3Sol x₀` of `(3.13)` converges to `0` as $t \to \infty$. -/
theorem obs3Sol_tendsto_zero (x₀ : Fin 2 → ℝ) :
    Tendsto (obs3Sol x₀) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_norm_mittagLefflerOne_obs3_le
  let κ : ℝ := ‖(-1 : ℂ) + 3 * Complex.I‖
  have hκ : 0 < κ := norm_pos_iff.mpr (by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre)
  have hden : Tendsto (fun t : ℝ ↦ 1 + κ * t ^ (7 / 10 : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 10)).const_mul_atTop hκ)
  have hupper : Tendsto (fun t : ℝ ↦ (C * ‖WithLp.toLp 2 x₀‖) / (1 + κ * t ^ (7 / 10 : ℝ)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [norm_obs3Sol x₀ ht.le]
  calc ‖Complex.mittagLefflerOne (7 / 10)
          ((-1 + 3 * Complex.I) * (t : ℂ) ^ (7 / 10 : ℂ))‖ * ‖WithLp.toLp 2 x₀‖
      ≤ (C / (1 + κ * t ^ (7 / 10 : ℝ))) * ‖WithLp.toLp 2 x₀‖ :=
        mul_le_mul_of_nonneg_right (hC t ht) (norm_nonneg _)
    _ = (C * ‖WithLp.toLp 2 x₀‖) / (1 + κ * t ^ (7 / 10 : ℝ)) :=
        div_mul_eq_mul_div _ _ _

/-- Observation `(3)`: for any `t₁ > 0` with `obs3Sol x₀ t₁ ≠ 0`, the restarted trajectory
`obs3Sol (WithLp.ofLp (obs3Sol x₀ t₁))` does not coincide with the time-shifted trajectory
`fun t ↦ obs3Sol x₀ (t + t₁)`, because the restarted solution has exact $t^{7/10}$ growth at
$0^+$ whereas `fun t ↦ obs3Sol x₀ (t + t₁)` is differentiable at $0$ and thus $O(t)$. -/
theorem obs3Sol_shifted_ne {x₀ : Fin 2 → ℝ} {t₁ : ℝ} (ht₁ : 0 < t₁)
    (hne : obs3Sol x₀ t₁ ≠ 0) :
    obs3Sol (WithLp.ofLp (obs3Sol x₀ t₁)) ≠ fun t ↦ obs3Sol x₀ (t + t₁) := by
  intro hEq
  let y₀ : Fin 2 → ℝ := WithLp.ofLp (obs3Sol x₀ t₁)
  have hy₀_norm : 0 < ‖WithLp.toLp 2 y₀‖ := by
    simpa [y₀] using norm_pos_iff.mpr hne
  let c : ℂ := -1 + 3 * Complex.I
  have hc_ne : c ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num [c] at hre
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  have hG_pos : 0 < Real.Gamma (17 / 10 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hL_pos : 0 < ‖c‖ * (Real.Gamma (17 / 10 : ℝ))⁻¹ * ‖WithLp.toLp 2 y₀‖ := by
    positivity
  let z : ℝ → ℂ := fun t ↦ c * (t : ℂ) ^ (7 / 10 : ℂ)
  have hz_lim : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hrpow : Tendsto (fun t : ℝ ↦ (t ^ (7 / 10 : ℝ) : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (by norm_num)
    have hcast : Tendsto (fun t : ℝ ↦ ((t ^ (7 / 10 : ℝ) : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [show (fun t : ℝ ↦ ((t ^ (7 / 10 : ℝ) : ℝ) : ℂ)) =
          Complex.ofReal ∘ fun t : ℝ ↦ t ^ (7 / 10 : ℝ) from rfl]
      simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp hrpow
    have hmul : Tendsto (fun t : ℝ ↦ c * ((t ^ (7 / 10 : ℝ) : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := c)).mul hcast
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [z]
    rw [Complex.ofReal_cpow ht.le (7 / 10)]
    push_cast
    rfl
  have hml_cont : ContinuousAt
      (Complex.mittagLeffler (7 / 10 : ℂ) ((7 / 10 : ℂ) + 1)) 0 :=
    (Complex.differentiable_mittagLeffler (α := (7 / 10 : ℂ)) (by norm_num) _ 0).continuousAt
  have hml0 : Complex.mittagLeffler (7 / 10 : ℂ) ((7 / 10 : ℂ) + 1) 0 =
      ((Real.Gamma (17 / 10 : ℝ))⁻¹ : ℂ) := by
    rw [Complex.mittagLeffler_zero, show (7 / 10 : ℂ) + 1 = ((17 / 10 : ℝ) : ℂ) by
      push_cast; norm_num, Complex.Gamma_ofReal, ← Complex.ofReal_inv]
  have hLHS : Tendsto (fun t : ℝ ↦ ‖obs3Sol y₀ t - obs3Sol y₀ 0‖ / t ^ (7 / 10 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (‖c‖ * (Real.Gamma (17 / 10 : ℝ))⁻¹ * ‖WithLp.toLp 2 y₀‖)) := by
    have hnorm_ml : Tendsto
        (fun t : ℝ ↦
          ‖c‖ * ‖Complex.mittagLeffler (7 / 10 : ℂ) ((7 / 10 : ℂ) + 1) (z t)‖ *
            ‖WithLp.toLp 2 y₀‖)
        (𝓝[>] (0 : ℝ)) (𝓝 (‖c‖ * (Real.Gamma (17 / 10 : ℝ))⁻¹ * ‖WithLp.toLp 2 y₀‖)) := by
      have h1 := ((hml_cont.tendsto.comp hz_lim).norm.const_mul ‖c‖).mul_const ‖WithLp.toLp 2 y₀‖
      rw [Function.comp_def, hml0, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hG_pos.le] at h1
      exact h1
    refine hnorm_ml.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hpow_pos : 0 < t ^ (7 / 10 : ℝ) := Real.rpow_pos_of_pos ht _
    rw [obs3Sol_zero, obs3Sol_def, obs3Mat_def]
    have hsub := norm_toLp_linearFDESol_rotScaleMat2_sub_zero
      (by norm_num : (0 : ℝ) < 7 / 10) (-1) 3 y₀ ht.le
    push_cast at hsub
    have hml_sub : Complex.mittagLefflerOne (7 / 10 : ℂ) (z t) - 1 =
        z t * Complex.mittagLeffler (7 / 10 : ℂ) ((7 / 10 : ℂ) + 1) (z t) := by
      rw [Complex.mittagLefflerOne_def]
      simpa [Complex.Gamma_one] using
        Complex.mittagLeffler_sub_inv_Gamma (α := (7 / 10 : ℂ)) (by norm_num) 1 (z t)
    rw [hsub]
    change ‖c‖ * ‖Complex.mittagLeffler (7 / 10 : ℂ) ((7 / 10 : ℂ) + 1) (z t)‖ *
        ‖WithLp.toLp 2 y₀‖ =
      ‖Complex.mittagLefflerOne (7 / 10 : ℂ) (z t) - 1‖ * ‖WithLp.toLp 2 y₀‖ / t ^ (7 / 10 : ℝ)
    rw [hml_sub]
    have hzt : ‖z t‖ = ‖c‖ * t ^ (7 / 10 : ℝ) := by
      dsimp only [z]
      rw [norm_mul, show (7 / 10 : ℂ) = ((7 / 10 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.ofReal_re]
    rw [norm_mul, hzt]
    field_simp [hpow_pos.ne']
  have hv := hasDerivAt_toLp_linearFDESol (by norm_num : (0 : ℝ) < 7 / 10) obs3Mat x₀ ht₁
  have hslope : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (obs3Sol x₀ (t + t₁) - obs3Sol x₀ t₁)‖)
      (𝓝[>] (0 : ℝ))
      (𝓝 ‖WithLp.toLp 2
        ((((t₁ ^ (7 / 10 - 1 : ℝ)) •
          (obs3Mat * mittagLeffler (7 / 10) (7 / 10)
            ((t₁ ^ (7 / 10 : ℝ)) • obs3Mat))).mulVec x₀))‖) := by
    have hs := (hv.tendsto_slope_zero_right).norm
    refine hs.congr fun t ↦ ?_
    rw [add_comm]
    rfl
  have hrpow3 : Tendsto (fun t : ℝ ↦ t ^ (3 / 10 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (by norm_num)
  have hRHS : Tendsto (fun t : ℝ ↦ ‖obs3Sol x₀ (t + t₁) - obs3Sol x₀ t₁‖ / t ^ (7 / 10 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hprod : Tendsto
        (fun t : ℝ ↦ ‖t⁻¹ • (obs3Sol x₀ (t + t₁) - obs3Sol x₀ t₁)‖ * t ^ (3 / 10 : ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hslope.mul hrpow3
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, inv_mul_eq_div, div_mul_eq_mul_div,
      div_eq_div_iff ht.ne' (Real.rpow_pos_of_pos ht _).ne']
    have hpow_mul : t ^ (3 / 10 : ℝ) * t ^ (7 / 10 : ℝ) = t := by
      rw [← Real.rpow_add ht, show (3 / 10 : ℝ) + 7 / 10 = 1 by norm_num, Real.rpow_one]
    rw [mul_assoc, hpow_mul]
  have hEq_fun : (fun t : ℝ ↦ ‖obs3Sol y₀ t - obs3Sol y₀ 0‖ / t ^ (7 / 10 : ℝ)) =
      fun t : ℝ ↦ ‖obs3Sol x₀ (t + t₁) - obs3Sol x₀ t₁‖ / t ^ (7 / 10 : ℝ) := by
    ext t
    have hy : obs3Sol y₀ t = obs3Sol x₀ (t + t₁) := congrFun hEq t
    have hy0 : obs3Sol y₀ 0 = obs3Sol x₀ t₁ := by
      rw [← zero_add t₁]
      exact congrFun hEq 0
    rw [hy, hy0]
  rw [hEq_fun] at hLHS
  exact hL_pos.ne' (tendsto_nhds_unique hLHS hRHS)

/-- Existence of distinct forward trajectory paths for `(3.13)`: for every nonzero initial value
$x_0 \neq 0$, there exists $t_1 > 0$ such that the restarted trajectory starting at $X(t_1)$ never
revisits $X(0)$ and therefore traces a strictly different image on $[0, \infty)$. -/
theorem obs3Sol_exists_different_paths {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ≠ 0) :
    ∃ t₁ > 0, obs3Sol x₀ 0 ∉ obs3Sol (WithLp.ofLp (obs3Sol x₀ t₁)) '' Ici 0 ∧
      obs3Sol (WithLp.ofLp (obs3Sol x₀ t₁)) '' Ici 0 ≠ obs3Sol x₀ '' Ici 0 := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_mittagLefflerOne_obs3_le
  let M : ℝ := max 1 C
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound : ∀ (y₀ : Fin 2 → ℝ) (t : ℝ), 0 ≤ t →
      ‖obs3Sol y₀ t‖ ≤ M * ‖WithLp.toLp 2 y₀‖ := by
    intro y₀ t ht
    rw [norm_obs3Sol y₀ ht]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rcases eq_or_lt_of_le ht with rfl | hpos
    · rw [Complex.ofReal_zero, Complex.zero_cpow (by norm_num : (7 / 10 : ℂ) ≠ 0), mul_zero,
        Complex.mittagLefflerOne_zero, norm_one]
      exact le_max_left (1 : ℝ) C
    · have h1 := hbd t hpos
      have hden : 1 ≤ 1 + ‖(-1 : ℂ) + 3 * Complex.I‖ * t ^ (7 / 10 : ℝ) := by
        linarith [mul_nonneg (norm_nonneg ((-1 : ℂ) + 3 * Complex.I))
          (Real.rpow_nonneg hpos.le (7 / 10 : ℝ))]
      exact (h1.trans (div_le_self hC.le hden)).trans (le_max_right _ _)
  have hx0_pos : 0 < ‖obs3Sol x₀ 0‖ := by
    rw [obs3Sol_zero]
    exact norm_pos_iff.mpr fun h ↦ hx₀ <| funext fun i ↦ by
      simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) h
  have hev : ∀ᶠ t₁ in atTop, ‖obs3Sol x₀ t₁‖ < ‖obs3Sol x₀ 0‖ / M := by
    have hnorm_lim := (obs3Sol_tendsto_zero x₀).norm
    rw [norm_zero] at hnorm_lim
    exact hnorm_lim.eventually (Iio_mem_nhds (div_pos hx0_pos hM))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  let t₁ : ℝ := max T 1
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ht₁_small : ‖obs3Sol x₀ t₁‖ < ‖obs3Sol x₀ 0‖ / M := hT t₁ (le_max_left _ _)
  refine ⟨t₁, ht₁_pos, ?_, ?_⟩
  · rintro ⟨t, ht, hmem⟩
    have hle := hbound (WithLp.ofLp (obs3Sol x₀ t₁)) t (mem_Ici.mp ht)
    rw [WithLp.toLp_ofLp, hmem] at hle
    have hlt : M * ‖obs3Sol x₀ t₁‖ < ‖obs3Sol x₀ 0‖ := (lt_div_iff₀' hM).mp ht₁_small
    linarith
  · intro hImg
    have hmem : obs3Sol x₀ 0 ∈ obs3Sol (WithLp.ofLp (obs3Sol x₀ t₁)) '' Ici 0 := by
      rw [hImg]
      exact ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩
    rcases hmem with ⟨t, ht, hmem⟩
    have hle := hbound (WithLp.ofLp (obs3Sol x₀ t₁)) t (mem_Ici.mp ht)
    rw [WithLp.toLp_ofLp, hmem] at hle
    have hlt : M * ‖obs3Sol x₀ t₁‖ < ‖obs3Sol x₀ 0‖ := (lt_div_iff₀' hM).mp ht₁_small
    linarith

end Observation3

/-! ### Observations `(4)` and `(5)`: System `(3.14)` (`α = 1 / 10`) -/

section Observations4And5

/-- Fractional order $\alpha = 0.1 = 1 / 10$ of system `(3.14)` in Observations `(4)` and `(5)`. -/
noncomputable def obs4Alpha : ℝ := 1 / 10

/-- Definitional unfolding of `obs4Alpha`. -/
theorem obs4Alpha_def : obs4Alpha = 1 / 10 := rfl

/-- Coefficient matrix $\begin{bmatrix} 0.983469 & 0.181075 \\ -0.181075 & 0.983469
\end{bmatrix}$ of the fractional linear planar system `(3.14)` in Observations `(4)` and `(5)`. -/
noncomputable def obs4Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  rotScaleMat2 (983469 / 1000000) (181075 / 1000000)

/-- Definitional unfolding of `obs4Mat`. -/
theorem obs4Mat_def :
    obs4Mat = rotScaleMat2 (983469 / 1000000) (181075 / 1000000) := rfl

/-- Matrix-literal representation of `obs4Mat`. -/
theorem obs4Mat_eq_of :
    obs4Mat = Matrix.of ![![983469 / 1000000, 181075 / 1000000],
      ![-(181075 / 1000000), 983469 / 1000000]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [obs4Mat_def]

@[simp] theorem obs4Mat_zero_zero : obs4Mat 0 0 = 983469 / 1000000 := rfl
@[simp] theorem obs4Mat_zero_one : obs4Mat 0 1 = 181075 / 1000000 := rfl
@[simp] theorem obs4Mat_one_zero : obs4Mat 1 0 = -(181075 / 1000000) := rfl
@[simp] theorem obs4Mat_one_one : obs4Mat 1 1 = 983469 / 1000000 := rfl

/-- Analytic solution $X(t) = E_{1/10}(t^{1/10}\,\mathrm{obs4Mat})\, x_0$ of system `(3.14)`
with initial condition $X(0) = x_0$ in $\mathbb{R}^2$. -/
noncomputable def obs4Sol (x₀ : Fin 2 → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (linearFDESol obs4Alpha obs4Mat x₀ t)

/-- Definitional unfolding of `obs4Sol`. -/
theorem obs4Sol_def (x₀ : Fin 2 → ℝ) (t : ℝ) :
    obs4Sol x₀ t = WithLp.toLp 2 (linearFDESol obs4Alpha obs4Mat x₀ t) := rfl

/-- Initial value $X(0) = x_0$ for `obs4Sol`. -/
@[simp]
theorem obs4Sol_zero (x₀ : Fin 2 → ℝ) : obs4Sol x₀ 0 = WithLp.toLp 2 x₀ := by
  rw [obs4Sol_def, linearFDESol_zero (by rw [obs4Alpha_def]; norm_num)]

/-- `obs4Sol x₀` satisfies the Caputo fractional differential system
${}_0^C\mathrm{D}_t^{1/10} X(t) = \mathrm{obs4Mat}\, X(t)$ for every $t > 0$. -/
theorem caputoDeriv_obs4Sol (x₀ : Fin 2 → ℝ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.caputoDeriv obs4Alpha 0 (obs4Sol x₀) t =
      WithLp.toLp 2 (obs4Mat.mulVec (WithLp.ofLp (obs4Sol x₀ t))) := by
  have hfun : obs4Sol x₀ = fun s ↦
      (WithLp.toLp 2 (linearFDESol obs4Alpha obs4Mat x₀ s) : EuclideanSpace ℝ (Fin 2)) :=
    funext (obs4Sol_def x₀)
  rw [hfun]
  exact caputoDeriv_toLp_linearFDESol (by rw [obs4Alpha_def]; norm_num : 0 < obs4Alpha)
    (by rw [obs4Alpha_def]; norm_num : obs4Alpha < 1) obs4Mat x₀ ht

/-- Piecewise Caputo derivative verification for `obs4Sol x₀` at order `obs4Alpha` for every
$t > 0$. -/
theorem caputoDerivAt_obs4Sol (x₀ : Fin 2 → ℝ) {t : ℝ} (ht : 0 < t) :
    caputoDerivAt obs4Alpha (obs4Sol x₀) t =
      WithLp.toLp 2 (obs4Mat.mulVec (WithLp.ofLp (obs4Sol x₀ t))) := by
  rw [caputoDerivAt_of_mem_Ioo (by rw [obs4Alpha_def]; norm_num)
    (by rw [obs4Alpha_def]; norm_num), caputoDeriv_obs4Sol x₀ ht]

/-- Closed-form coordinate representation of `obs4Sol x₀ t` for $t \ge 0$ via
`mittagLefflerOne_rotScaleMat2`. -/
theorem obs4Sol_closedForm (x₀ : Fin 2 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let w : ℂ := Complex.mittagLefflerOne obs4Alpha
      ((983469 / 1000000 + 181075 / 1000000 * Complex.I) * (t : ℂ) ^ (obs4Alpha : ℂ))
    obs4Sol x₀ t =
      WithLp.toLp 2 ![w.re * x₀ 0 + w.im * x₀ 1, -w.im * x₀ 0 + w.re * x₀ 1] := by
  dsimp only
  rw [obs4Sol_def, obs4Mat_def]
  have h1 := toLp_linearFDESol_rotScaleMat2 (by rw [obs4Alpha_def]; norm_num : 0 < obs4Alpha)
    (983469 / 1000000) (181075 / 1000000) x₀ ht
  push_cast at h1
  rw [h1, toLp_rotScaleMat2_mulVec]

/-- Euclidean norm of `obs4Sol x₀ t` for $t \ge 0$. -/
theorem norm_obs4Sol (x₀ : Fin 2 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖obs4Sol x₀ t‖ =
      ‖Complex.mittagLefflerOne obs4Alpha
          ((983469 / 1000000 + 181075 / 1000000 * Complex.I) * (t : ℂ) ^ (obs4Alpha : ℂ))‖ *
        ‖WithLp.toLp 2 x₀‖ := by
  rw [obs4Sol_def, obs4Mat_def]
  have h1 := norm_toLp_linearFDESol_rotScaleMat2 (by rw [obs4Alpha_def]; norm_num : 0 < obs4Alpha)
    (983469 / 1000000) (181075 / 1000000) x₀ ht
  push_cast at h1
  exact h1

/-- Exact value of the `(3.14)` trajectory with $X(0) = [1, 1]^T$ at $t = 50$:
$X(50) = [\mathrm{Re}(w) + \mathrm{Im}(w),\, -\mathrm{Im}(w) + \mathrm{Re}(w)]^T$, where
$w = E_{0.1}((0.983469 + 0.181075 i) 50^{0.1})$. -/
theorem obs4Sol_at_50 :
    let w : ℂ := Complex.mittagLefflerOne (1 / 10)
      ((983469 / 1000000 + 181075 / 1000000 * Complex.I) * ((50 : ℂ) ^ (1 / 10 : ℂ)))
    obs4Sol ![1, 1] 50 = WithLp.toLp 2 ![w.re + w.im, -w.im + w.re] := by
  dsimp only
  have h := obs4Sol_closedForm ![1, 1] (by norm_num : (0 : ℝ) ≤ 50)
  rw [obs4Alpha_def] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h
  push_cast at h
  exact h

/-- Observation `(4)` linear transformation law: the restarted solution
$Y(t) = \mathrm{obs4Sol}(X(t_1), t)$ satisfies
$Y(t) = E_{1/10}(t_1^{1/10}\,\mathrm{obs4Mat})\, X(t)$ for all $x_0, t_1, t$. -/
theorem obs4Sol_linear_relation (x₀ : Fin 2 → ℝ) (t₁ t : ℝ) :
    obs4Sol (WithLp.ofLp (obs4Sol x₀ t₁)) t =
      WithLp.toLp 2
        ((mittagLefflerOne obs4Alpha ((t₁ ^ obs4Alpha) • obs4Mat)).mulVec
          (WithLp.ofLp (obs4Sol x₀ t))) := by
  rw [obs4Sol_def, obs4Sol_def, obs4Sol_def, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    linearFDESol_def, linearFDESol_def, linearFDESol_def,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    mittagLefflerOne_smul_commute]

/-- Canonical rotation-scaling matrix form of `obs4Sol_linear_relation` for $t_1 \ge 0$. -/
theorem obs4Sol_linear_relation_rotScaleMat2 (x₀ : Fin 2 → ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (t : ℝ) :
    let w : ℂ := Complex.mittagLefflerOne obs4Alpha
      ((983469 / 1000000 + 181075 / 1000000 * Complex.I) * (t₁ : ℂ) ^ (obs4Alpha : ℂ))
    obs4Sol (WithLp.ofLp (obs4Sol x₀ t₁)) t =
      WithLp.toLp 2 ((rotScaleMat2 w.re w.im).mulVec (WithLp.ofLp (obs4Sol x₀ t))) := by
  dsimp only
  rw [obs4Sol_linear_relation, obs4Mat_def]
  have hm := mittagLefflerOne_smul_rotScaleMat2
    (by rw [obs4Alpha_def]; norm_num : 0 < obs4Alpha) (983469 / 1000000) (181075 / 1000000) ht₁
  push_cast at hm
  rw [hm]

/-- Forward preservation of self-intersections: every time pair $(s_1, s_2)$ where the original
trajectory `obs4Sol x₀` self-intersects is also a self-intersection time pair of the restarted
trajectory `obs4Sol (WithLp.ofLp (obs4Sol x₀ t₁))`. -/
theorem obs4Sol_self_intersection_forward (x₀ : Fin 2 → ℝ) (t₁ s₁ s₂ : ℝ)
    (h : obs4Sol x₀ s₁ = obs4Sol x₀ s₂) :
    obs4Sol (WithLp.ofLp (obs4Sol x₀ t₁)) s₁ = obs4Sol (WithLp.ofLp (obs4Sol x₀ t₁)) s₂ := by
  rw [obs4Sol_linear_relation, obs4Sol_linear_relation, h]

/-- Exact equivalence of self-intersections: when $t_1 \ge 0$ and the complex Mittag-Leffler
multiplier $w = E_{1/10}((0.983469 + 0.181075 i)\, t_1^{1/10})$ is nonzero, the restarted
trajectory and the original trajectory have the exact same self-intersection parameter pairs
$(s_1, s_2)$. -/
theorem obs4Sol_self_intersection_iff (x₀ : Fin 2 → ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hw : Complex.mittagLefflerOne obs4Alpha
        ((983469 / 1000000 + 181075 / 1000000 * Complex.I) *
          (t₁ : ℂ) ^ (obs4Alpha : ℂ)) ≠ 0)
    (s₁ s₂ : ℝ) :
    obs4Sol x₀ s₁ = obs4Sol x₀ s₂ ↔
      obs4Sol (WithLp.ofLp (obs4Sol x₀ t₁)) s₁ = obs4Sol (WithLp.ofLp (obs4Sol x₀ t₁)) s₂ := by
  refine ⟨obs4Sol_self_intersection_forward x₀ t₁ s₁ s₂, fun hY ↦ ?_⟩
  rw [obs4Sol_linear_relation_rotScaleMat2 x₀ ht₁ s₁,
    obs4Sol_linear_relation_rotScaleMat2 x₀ ht₁ s₂] at hY
  set w : ℂ := Complex.mittagLefflerOne obs4Alpha
    ((983469 / 1000000 + 181075 / 1000000 * Complex.I) * (t₁ : ℂ) ^ (obs4Alpha : ℂ))
  have hmul : (rotScaleMat2 w.re w.im).mulVec (WithLp.ofLp (obs4Sol x₀ s₁)) =
      (rotScaleMat2 w.re w.im).mulVec (WithLp.ofLp (obs4Sol x₀ s₂)) := by
    ext i
    exact congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) hY
  have hinj := rotScaleMat2_mulVec_injective (u := w.re) (v := w.im) (by
    simpa [Complex.re_add_im] using hw)
  have hof : WithLp.ofLp (obs4Sol x₀ s₁) = WithLp.ofLp (obs4Sol x₀ s₂) := hinj hmul
  ext i
  exact congrFun hof i

/-- Observation `(5)` loop interval and traversal-time invariance: when $t_1 \ge 0$ and the
complex multiplier $w$ is nonzero, the restarted trajectory forms self-intersection nodes on the
exact same interval $(12.35, 34)$ with the exact same loop traversal times $s_2 - s_1$ as
`obs4Sol x₀`. -/
theorem obs5_loop_traversal_time_Ioo (x₀ : Fin 2 → ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hw : Complex.mittagLefflerOne obs4Alpha
        ((983469 / 1000000 + 181075 / 1000000 * Complex.I) *
          (t₁ : ℂ) ^ (obs4Alpha : ℂ)) ≠ 0) :
    {d : ℝ | ∃ s₁ ∈ Ioo (1235 / 100 : ℝ) 34, ∃ s₂ ∈ Ioo (1235 / 100 : ℝ) 34,
        s₁ < s₂ ∧
        obs4Sol (WithLp.ofLp (obs4Sol x₀ t₁)) s₁ =
          obs4Sol (WithLp.ofLp (obs4Sol x₀ t₁)) s₂ ∧
        d = s₂ - s₁} =
      {d : ℝ | ∃ s₁ ∈ Ioo (1235 / 100 : ℝ) 34, ∃ s₂ ∈ Ioo (1235 / 100 : ℝ) 34,
        s₁ < s₂ ∧ obs4Sol x₀ s₁ = obs4Sol x₀ s₂ ∧ d = s₂ - s₁} := by
  ext d
  simp only [Set.mem_ofPred_eq, obs4Sol_self_intersection_iff x₀ ht₁ hw]

/-- Observation `(5)` speed-scaling law: for any $x_0$, $t_1 \ge 0$, and $t > 0$, the speed of the
restarted trajectory $Y = \mathrm{obs4Sol}(X(t_1))$ at time $t$ equals
$\|E_{1/10}((0.983469 + 0.181075 i)\, t_1^{1/10})\|$ times the speed of `obs4Sol x₀` at $t$. -/
theorem obs5_speed_scaling (x₀ : Fin 2 → ℝ) {t₁ t : ℝ} (ht₁ : 0 ≤ t₁) (ht : 0 < t) :
    curveSpeed (obs4Sol (WithLp.ofLp (obs4Sol x₀ t₁))) t =
      ‖Complex.mittagLefflerOne obs4Alpha
          ((983469 / 1000000 + 181075 / 1000000 * Complex.I) *
            (t₁ : ℂ) ^ (obs4Alpha : ℂ))‖ *
        curveSpeed (obs4Sol x₀) t := by
  set w : ℂ := Complex.mittagLefflerOne obs4Alpha
    ((983469 / 1000000 + 181075 / 1000000 * Complex.I) * (t₁ : ℂ) ^ (obs4Alpha : ℂ))
  have hY : obs4Sol (WithLp.ofLp (obs4Sol x₀ t₁)) =
      fun s ↦ WithLp.toLp 2 ((rotScaleMat2 w.re w.im).mulVec (WithLp.ofLp (obs4Sol x₀ s))) :=
    funext fun s ↦ obs4Sol_linear_relation_rotScaleMat2 x₀ ht₁ s
  have hdiff : DifferentiableAt ℝ (obs4Sol x₀) t := by
    have hfun : obs4Sol x₀ = fun s ↦
        (WithLp.toLp 2 (linearFDESol obs4Alpha obs4Mat x₀ s) : EuclideanSpace ℝ (Fin 2)) :=
      funext (obs4Sol_def x₀)
    rw [hfun]
    exact (hasDerivAt_toLp_linearFDESol
      (by rw [obs4Alpha_def]; norm_num : 0 < obs4Alpha) obs4Mat x₀ ht).differentiableAt
  rw [curveSpeed_def, curveSpeed_def, hY, deriv_mulVec_curve (rotScaleMat2 w.re w.im) hdiff,
    norm_toLp_rotScaleMat2_complex_mulVec, WithLp.toLp_ofLp]

/-- Observation `(5)` rotation-and-scaling decomposition: when $t_1 \ge 0$ and the complex
multiplier $w$ is nonzero, the restarted trajectory equals $\|w\|$ times an orthogonal rotation
(in $O(2)$) of the original trajectory `obs4Sol x₀`, making the rotated image congruent to
`obs4Sol x₀` on $[0, \infty)$. -/
theorem obs5_scaled_orthogonal_decomposition (x₀ : Fin 2 → ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hw : Complex.mittagLefflerOne obs4Alpha
        ((983469 / 1000000 + 181075 / 1000000 * Complex.I) *
          (t₁ : ℂ) ^ (obs4Alpha : ℂ)) ≠ 0) :
    let w : ℂ := Complex.mittagLefflerOne obs4Alpha
      ((983469 / 1000000 + 181075 / 1000000 * Complex.I) * (t₁ : ℂ) ^ (obs4Alpha : ℂ))
    let Q : Matrix (Fin 2) (Fin 2) ℝ := rotScaleMat2 (w.re / ‖w‖) (w.im / ‖w‖)
    Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      (∀ t : ℝ, obs4Sol (WithLp.ofLp (obs4Sol x₀ t₁)) t =
        ‖w‖ • WithLp.toLp 2 (Q.mulVec (WithLp.ofLp (obs4Sol x₀ t)))) ∧
      CurvesCongruentOn (Ici 0) (obs4Sol x₀)
        (fun t ↦ WithLp.toLp 2 (Q.mulVec (WithLp.ofLp (obs4Sol x₀ t)))) := by
  dsimp only
  set w : ℂ := Complex.mittagLefflerOne obs4Alpha
    ((983469 / 1000000 + 181075 / 1000000 * Complex.I) * (t₁ : ℂ) ^ (obs4Alpha : ℂ))
  set Q : Matrix (Fin 2) (Fin 2) ℝ := rotScaleMat2 (w.re / ‖w‖) (w.im / ‖w‖)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hcs : (w.re / ‖w‖) ^ 2 + (w.im / ‖w‖) ^ 2 = 1 := by
    have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [div_pow, div_pow, ← add_div, hsq, div_self (pow_ne_zero 2 hw_pos.ne')]
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := rotScaleMat2_mem_orthogonalGroup hcs
  refine ⟨hQ, fun t ↦ ?_, curvesCongruentOn_comp_orthogonal (Ici 0) (obs4Sol x₀) hQ⟩
  rw [obs4Sol_linear_relation_rotScaleMat2 x₀ ht₁ t]
  have hsmul : ‖w‖ • Q = rotScaleMat2 w.re w.im := by
    dsimp only [Q]
    rw [smul_rotScaleMat2, mul_div_cancel₀ _ hw_pos.ne', mul_div_cancel₀ _ hw_pos.ne']
  rw [← hsmul, Matrix.smul_mulVec]
  rfl

end Observations4And5

end Papers.arxiv_1904_08715
