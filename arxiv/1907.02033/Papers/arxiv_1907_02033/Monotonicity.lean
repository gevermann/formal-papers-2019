module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hohmann, "Large Deviations of the
   Estimated Cumulative Hazard Rate", arXiv:1907.02033 (v1), https://arxiv.org/abs/1907.02033v1.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_02033.RateFunctions

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Monotonicity of the Centered Cumulative-Hazard Rate Function in $p$

First and second derivatives, strict convexity, and strict monotonicity of the centered
cumulative-hazard rate function $J_p(z)$ with respect to the tail probability $p$ for fixed
$z \neq 0$, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1907_02033.derivCenteredCumHazardP`: first partial derivative
  $\frac{d}{dp} J_p(z)$ for $p < \min(1, e^z)$.
- `Papers.arxiv_1907_02033.secondDerivCenteredCumHazardP`: second partial derivative
  $\frac{d^2}{dp^2} J_p(z)$ for $p < \min(1, e^z)$.
- `Papers.arxiv_1907_02033.hasDerivAt_centeredCumHazardRateFun_p`,
  `Papers.arxiv_1907_02033.hasDerivAt_derivCenteredCumHazardP_p`: exact `HasDerivAt`
  identifications on $(-\infty, \min(1, e^z))$.
- `Papers.arxiv_1907_02033.strictConvexOn_centeredCumHazardRateFun_p`: strict convexity of
  $p \mapsto J_p(z)$ on $(-\infty, \min(1, e^z))$ for $z \neq 0$.
- `Papers.arxiv_1907_02033.derivCenteredCumHazardP_zero_pos`: positivity of the gradient
  $\left.\frac{d}{dp} J_p(z)\right|_{p=0} = e^{-z}(-z - 1) + 1 > 0$ for $z \neq 0$.
- `Papers.arxiv_1907_02033.strictMonoOn_centeredCumHazardRateFun_p`,
  `Papers.arxiv_1907_02033.centeredCumHazardRateFun_lt_of_lt`,
  `Papers.arxiv_1907_02033.centeredCumHazardRateFun_lt_of_le`: strict monotonicity of
  $p \mapsto J_p(z)$ on $[0, \min(1, e^z))$ and across $0 < p_1 < p_2 < 1$ with $\ln p_2 \le z$
  and $z \neq 0$.

## Source correspondence

Formalizes Section 4.1 (, Equations (11)–(13)) of Niklas Hohmann,
"Large Deviations of the Estimated Cumulative Hazard Rate", `arXiv:1907.02033v1`:
- Equation (11) (first derivative $\frac{d}{dp} J_p(z)$): `derivCenteredCumHazardP` and
  `hasDerivAt_centeredCumHazardRateFun_p`.
- Equation (12) (, second derivative $\frac{d^2}{dp^2} J_p(z)$ and positivity):
  `secondDerivCenteredCumHazardP`, `hasDerivAt_derivCenteredCumHazardP_p`,
  `secondDerivCenteredCumHazardP_pos`, and `strictConvexOn_centeredCumHazardRateFun_p`.
- Equation (13) (gradient at $p = 0$ and strict monotonicity in $p$):
  `derivCenteredCumHazardP_zero_eq`, `derivCenteredCumHazardP_zero_pos`,
  `strictMonoOn_centeredCumHazardRateFun_p`, and `centeredCumHazardRateFun_lt_of_lt`.

## Formalization Notes

None.
-/

public section

open Filter Real Set Topology

namespace Papers.arxiv_1907_02033

/-! ### First and second derivatives of $J_p(z)$ with respect to $p$ -/

/-- First partial derivative of `centeredCumHazardRateFun p z` with respect to $p$:
$\frac{d}{dp} J_p(z) = -z e^{-z} + \frac{1 - e^{-z}}{1 - p} -
e^{-z} \ln\left(\frac{1 - p e^{-z}}{1 - p}\right)$. -/
noncomputable def derivCenteredCumHazardP (p z : ℝ) : ℝ :=
  -z * Real.exp (-z) + (1 - Real.exp (-z)) / (1 - p) -
    Real.exp (-z) * Real.log ((1 - p * Real.exp (-z)) / (1 - p))

/-- Definitional unfolding of `derivCenteredCumHazardP`. -/
theorem derivCenteredCumHazardP_def (p z : ℝ) :
    derivCenteredCumHazardP p z =
      -z * Real.exp (-z) + (1 - Real.exp (-z)) / (1 - p) -
        Real.exp (-z) * Real.log ((1 - p * Real.exp (-z)) / (1 - p)) := by
  unfold derivCenteredCumHazardP; rfl

/-- Second partial derivative of `centeredCumHazardRateFun p z` with respect to $p$:
$\frac{d^2}{dp^2} J_p(z) = \frac{e^{-z}(e^z - 1)^2}{(1 - p)^2(e^z - p)}$. -/
noncomputable def secondDerivCenteredCumHazardP (p z : ℝ) : ℝ :=
  Real.exp (-z) * (Real.exp z - 1) ^ 2 / ((1 - p) ^ 2 * (Real.exp z - p))

/-- Definitional unfolding of `secondDerivCenteredCumHazardP`. -/
theorem secondDerivCenteredCumHazardP_def (p z : ℝ) :
    secondDerivCenteredCumHazardP p z =
      Real.exp (-z) * (Real.exp z - 1) ^ 2 / ((1 - p) ^ 2 * (Real.exp z - p)) := by
  unfold secondDerivCenteredCumHazardP; rfl

private lemma one_sub_pos_of_lt_min {p z : ℝ} (hp : p < min 1 (Real.exp z)) : 0 < 1 - p :=
  sub_pos.mpr (lt_of_lt_of_le hp (min_le_left _ _))

private lemma exp_sub_pos_of_lt_min {p z : ℝ} (hp : p < min 1 (Real.exp z)) :
    0 < Real.exp z - p :=
  sub_pos.mpr (lt_of_lt_of_le hp (min_le_right _ _))

private lemma one_sub_mul_exp_neg_pos_of_lt_min {p z : ℝ} (hp : p < min 1 (Real.exp z)) :
    0 < 1 - p * Real.exp (-z) := by
  have hpz : p < Real.exp z := lt_of_lt_of_le hp (min_le_right _ _)
  have hmul : p * Real.exp (-z) < Real.exp z * Real.exp (-z) :=
    mul_lt_mul_of_pos_right hpz (Real.exp_pos (-z))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  exact sub_pos.mpr hmul

private lemma hasDerivAt_ratio_p {p z : ℝ} (hp : p < min 1 (Real.exp z)) :
    HasDerivAt (fun q ↦ (1 - q * Real.exp (-z)) / (1 - q))
      ((1 - Real.exp (-z)) / (1 - p) ^ 2) p := by
  have h1p : 1 - p ≠ 0 := (one_sub_pos_of_lt_min hp).ne'
  have hu : HasDerivAt (fun q ↦ 1 - q * Real.exp (-z)) (-Real.exp (-z)) p := by
    simpa using ((hasDerivAt_id p).mul_const (Real.exp (-z))).const_sub (1 : ℝ)
  have hv : HasDerivAt (fun q ↦ 1 - q) (-1) p := by
    simpa using (hasDerivAt_id p).const_sub (1 : ℝ)
  convert hu.div hv h1p using 1
  ring

private lemma hasDerivAt_log_ratio_p {p z : ℝ} (hp : p < min 1 (Real.exp z)) :
    HasDerivAt (fun q ↦ Real.log ((1 - q * Real.exp (-z)) / (1 - q)))
      ((1 - Real.exp (-z)) / ((1 - p) * (1 - p * Real.exp (-z)))) p := by
  have h1p : 1 - p ≠ 0 := (one_sub_pos_of_lt_min hp).ne'
  have hu : 1 - p * Real.exp (-z) ≠ 0 := (one_sub_mul_exp_neg_pos_of_lt_min hp).ne'
  have hratio : (1 - p * Real.exp (-z)) / (1 - p) ≠ 0 := div_ne_zero hu h1p
  convert (hasDerivAt_ratio_p hp).log hratio using 1
  field_simp [h1p, hu]

/-- First derivative of `fun q ↦ centeredCumHazardRateFun q z` at `p < min 1 (Real.exp z)`. -/
theorem hasDerivAt_centeredCumHazardRateFun_p {p z : ℝ} (hp : p < min 1 (Real.exp z)) :
    HasDerivAt (fun q ↦ centeredCumHazardRateFun q z) (derivCenteredCumHazardP p z) p := by
  have h1p : 1 - p ≠ 0 := (one_sub_pos_of_lt_min hp).ne'
  have hu : 1 - p * Real.exp (-z) ≠ 0 := (one_sub_mul_exp_neg_pos_of_lt_min hp).ne'
  have hlin : HasDerivAt (fun q ↦ -z * q * Real.exp (-z)) (-z * Real.exp (-z)) p := by
    simpa [mul_assoc] using ((hasDerivAt_id p).const_mul (-z)).mul_const (Real.exp (-z))
  have hfactor : HasDerivAt (fun q ↦ 1 - q * Real.exp (-z)) (-Real.exp (-z)) p := by
    simpa using ((hasDerivAt_id p).mul_const (Real.exp (-z))).const_sub (1 : ℝ)
  have hprod :
      HasDerivAt (fun q ↦ (1 - q * Real.exp (-z)) * Real.log ((1 - q * Real.exp (-z)) / (1 - q)))
        (-Real.exp (-z) * Real.log ((1 - p * Real.exp (-z)) / (1 - p)) +
          (1 - Real.exp (-z)) / (1 - p)) p := by
    convert hfactor.mul (hasDerivAt_log_ratio_p hp) using 1
    have hcancel :
        (1 - p * Real.exp (-z)) * ((1 - Real.exp (-z)) / ((1 - p) * (1 - p * Real.exp (-z)))) =
          (1 - Real.exp (-z)) / (1 - p) := by
      have hu' : 1 - Real.exp (-z) * p ≠ 0 := by simpa [mul_comm] using hu
      field_simp [h1p, hu, hu']
    rw [hcancel]
  have hsum := hlin.add hprod
  have hfun : (fun q ↦ centeredCumHazardRateFun q z) =
      fun q ↦ -z * q * Real.exp (-z) +
        (1 - q * Real.exp (-z)) * Real.log ((1 - q * Real.exp (-z)) / (1 - q)) :=
    funext fun q ↦ centeredCumHazardRateFun_def q z
  rw [hfun, derivCenteredCumHazardP_def]
  convert hsum using 1
  ring

/-- Second derivative of `centeredCumHazardRateFun` in `p` (derivative of
`fun q ↦ derivCenteredCumHazardP q z` at `p < min 1 (Real.exp z)`). -/
theorem hasDerivAt_derivCenteredCumHazardP_p {p z : ℝ} (hp : p < min 1 (Real.exp z)) :
    HasDerivAt (fun q ↦ derivCenteredCumHazardP q z) (secondDerivCenteredCumHazardP p z) p := by
  have h1p : 1 - p ≠ 0 := (one_sub_pos_of_lt_min hp).ne'
  have hu : 1 - p * Real.exp (-z) ≠ 0 := (one_sub_mul_exp_neg_pos_of_lt_min hp).ne'
  have hterm1 : HasDerivAt (fun _ : ℝ ↦ -z * Real.exp (-z)) 0 p := hasDerivAt_const p _
  have hden : HasDerivAt (fun q ↦ 1 - q) (-1) p := by
    simpa using (hasDerivAt_id p).const_sub (1 : ℝ)
  have hterm2 :
      HasDerivAt (fun q ↦ (1 - Real.exp (-z)) / (1 - q)) ((1 - Real.exp (-z)) / (1 - p) ^ 2) p := by
    convert (hasDerivAt_const p (1 - Real.exp (-z))).div hden h1p using 1
    ring
  have hterm3 :
      HasDerivAt (fun q ↦ Real.exp (-z) * Real.log ((1 - q * Real.exp (-z)) / (1 - q)))
        (Real.exp (-z) * ((1 - Real.exp (-z)) / ((1 - p) * (1 - p * Real.exp (-z))))) p :=
    (hasDerivAt_log_ratio_p hp).const_mul (Real.exp (-z))
  have hcomb := (hterm1.add hterm2).sub hterm3
  have hfun : (fun q ↦ derivCenteredCumHazardP q z) =
      fun q ↦ -z * Real.exp (-z) + (1 - Real.exp (-z)) / (1 - q) -
        Real.exp (-z) * Real.log ((1 - q * Real.exp (-z)) / (1 - q)) :=
    funext fun q ↦ derivCenteredCumHazardP_def q z
  rw [hfun, secondDerivCenteredCumHazardP_def]
  convert hcomb using 1
  have hu' : 1 - Real.exp (-z) * p ≠ 0 := by simpa [mul_comm] using hu
  have h1 : 0 + (1 - Real.exp (-z)) / (1 - p) ^ 2 -
      Real.exp (-z) * ((1 - Real.exp (-z)) / ((1 - p) * (1 - p * Real.exp (-z)))) =
      (1 - Real.exp (-z)) ^ 2 / ((1 - p) ^ 2 * (1 - p * Real.exp (-z))) := by
    field_simp [h1p, hu, hu']
    ring
  have hexp : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hnum : (1 - Real.exp (-z)) ^ 2 * Real.exp z = Real.exp (-z) * (Real.exp z - 1) ^ 2 := by
    linear_combination (Real.exp (-z) - Real.exp z) * hexp
  have hden_eq : (1 - p) ^ 2 * (1 - p * Real.exp (-z)) * Real.exp z =
      (1 - p) ^ 2 * (Real.exp z - p) := by
    linear_combination -p * (1 - p) ^ 2 * hexp
  calc Real.exp (-z) * (Real.exp z - 1) ^ 2 / ((1 - p) ^ 2 * (Real.exp z - p))
      = ((1 - Real.exp (-z)) ^ 2 * Real.exp z) /
          (((1 - p) ^ 2 * (1 - p * Real.exp (-z))) * Real.exp z) := by
        rw [hnum, hden_eq]
    _ = (1 - Real.exp (-z)) ^ 2 / ((1 - p) ^ 2 * (1 - p * Real.exp (-z))) :=
        mul_div_mul_right _ _ (Real.exp_pos z).ne'
    _ = 0 + (1 - Real.exp (-z)) / (1 - p) ^ 2 -
          Real.exp (-z) * ((1 - Real.exp (-z)) / ((1 - p) * (1 - p * Real.exp (-z)))) := h1.symm

/-! ### Positivity of the second derivative and strict convexity in $p$ -/

/-- Nonnegativity of `secondDerivCenteredCumHazardP p z` for `p < min 1 (Real.exp z)`. -/
theorem secondDerivCenteredCumHazardP_nonneg {p z : ℝ} (hp : p < min 1 (Real.exp z)) :
    0 ≤ secondDerivCenteredCumHazardP p z := by
  rw [secondDerivCenteredCumHazardP_def]
  exact div_nonneg (mul_nonneg (Real.exp_pos (-z)).le (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (exp_sub_pos_of_lt_min hp).le)

/-- Strict positivity of `secondDerivCenteredCumHazardP p z` for `p < min 1 (Real.exp z)` and
`z ≠ 0`. -/
theorem secondDerivCenteredCumHazardP_pos {p z : ℝ} (hp : p < min 1 (Real.exp z)) (hz : z ≠ 0) :
    0 < secondDerivCenteredCumHazardP p z := by
  rw [secondDerivCenteredCumHazardP_def]
  have hne : Real.exp z - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hz (Real.exp_injective (h.trans Real.exp_zero.symm)))
  exact div_pos (mul_pos (Real.exp_pos (-z)) (sq_pos_of_ne_zero hne))
    (mul_pos (sq_pos_of_ne_zero (one_sub_pos_of_lt_min hp).ne') (exp_sub_pos_of_lt_min hp))

/-- Strict convexity of `fun p ↦ centeredCumHazardRateFun p z` on `Set.Iio (min 1 (Real.exp z))`
for `z ≠ 0`. -/
theorem strictConvexOn_centeredCumHazardRateFun_p {z : ℝ} (hz : z ≠ 0) :
    StrictConvexOn ℝ (Set.Iio (min 1 (Real.exp z))) (fun p ↦ centeredCumHazardRateFun p z) := by
  have hcont : ContinuousOn (fun p ↦ centeredCumHazardRateFun p z) (Set.Iio (min 1 (Real.exp z))) :=
    fun p hp ↦
      (hasDerivAt_centeredCumHazardRateFun_p hp).differentiableAt.continuousAt.continuousWithinAt
  have heq : EqOn (deriv (fun p ↦ centeredCumHazardRateFun p z))
      (fun p ↦ derivCenteredCumHazardP p z) (Set.Iio (min 1 (Real.exp z))) :=
    fun p hp ↦ (hasDerivAt_centeredCumHazardRateFun_p hp).deriv
  refine strictConvexOn_of_deriv2_pos (convex_Iio _) hcont fun p hp ↦ ?_
  rw [interior_Iio] at hp
  have hev : deriv (fun q ↦ centeredCumHazardRateFun q z) =ᶠ[𝓝 p]
      fun q ↦ derivCenteredCumHazardP q z :=
    Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hp) heq
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hev.deriv_eq,
    (hasDerivAt_derivCenteredCumHazardP_p hp).deriv]
  exact secondDerivCenteredCumHazardP_pos hp hz

/-! ### Gradient at $p = 0$ and strict monotonicity in $p$ -/

/-- Evaluation of `derivCenteredCumHazardP` at `p = 0`. -/
theorem derivCenteredCumHazardP_zero_eq (z : ℝ) :
    derivCenteredCumHazardP 0 z = Real.exp (-z) * (-z - 1) + 1 := by
  simp only [derivCenteredCumHazardP_def, sub_zero, div_one, zero_mul, Real.log_one, mul_zero]
  ring

/-- Strict positivity of `derivCenteredCumHazardP 0 z` for `z ≠ 0`. -/
theorem derivCenteredCumHazardP_zero_pos {z : ℝ} (hz : z ≠ 0) :
    0 < derivCenteredCumHazardP 0 z := by
  rw [derivCenteredCumHazardP_zero_eq]
  have hlt : (z + 1) * Real.exp (-z) < Real.exp z * Real.exp (-z) :=
    mul_lt_mul_of_pos_right (Real.add_one_lt_exp hz) (Real.exp_pos (-z))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hlt
  linarith

/-- Strict positivity of the first `p`-derivative of `centeredCumHazardRateFun` on
`Set.Ico 0 (min 1 (Real.exp z))` for `z ≠ 0`. -/
theorem deriv_centeredCumHazardRateFun_p_pos {p z : ℝ} (hp0 : 0 ≤ p)
    (hp : p < min 1 (Real.exp z)) (hz : z ≠ 0) :
    0 < deriv (fun q ↦ centeredCumHazardRateFun q z) p := by
  rw [(hasDerivAt_centeredCumHazardRateFun_p hp).deriv]
  rcases hp0.eq_or_lt with rfl | hp_pos
  · exact derivCenteredCumHazardP_zero_pos hz
  · have hIcc_sub : Set.Icc (0 : ℝ) p ⊆ Set.Iio (min 1 (Real.exp z)) :=
      fun q hq ↦ lt_of_le_of_lt hq.2 hp
    have hcont' : ContinuousOn (fun q ↦ derivCenteredCumHazardP q z) (Set.Icc 0 p) :=
      fun q hq ↦ (hasDerivAt_derivCenteredCumHazardP_p
        (hIcc_sub hq)).differentiableAt.continuousAt.continuousWithinAt
    have hmono' : StrictMonoOn (fun q ↦ derivCenteredCumHazardP q z) (Set.Icc 0 p) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont' fun q hq ↦ ?_
      rw [interior_Icc] at hq
      have hq_lt : q < min 1 (Real.exp z) := lt_trans hq.2 hp
      rw [(hasDerivAt_derivCenteredCumHazardP_p hq_lt).deriv]
      exact secondDerivCenteredCumHazardP_pos hq_lt hz
    exact lt_trans (derivCenteredCumHazardP_zero_pos hz)
      (hmono' ⟨le_rfl, hp_pos.le⟩ ⟨hp_pos.le, le_rfl⟩ hp_pos)

/-- Strict monotonicity of `fun p ↦ centeredCumHazardRateFun p z` on
`Set.Ico 0 (min 1 (Real.exp z))` for `z ≠ 0`. -/
theorem strictMonoOn_centeredCumHazardRateFun_p {z : ℝ} (hz : z ≠ 0) :
    StrictMonoOn (fun p ↦ centeredCumHazardRateFun p z) (Set.Ico 0 (min 1 (Real.exp z))) := by
  have hsub : Set.Ico (0 : ℝ) (min 1 (Real.exp z)) ⊆ Set.Iio (min 1 (Real.exp z)) :=
    Set.Ico_subset_Iio_self
  have hcont : ContinuousOn (fun p ↦ centeredCumHazardRateFun p z)
      (Set.Ico 0 (min 1 (Real.exp z))) :=
    fun p hp ↦ (hasDerivAt_centeredCumHazardRateFun_p
      (hsub hp)).differentiableAt.continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) hcont fun p hp ↦ ?_
  rw [interior_Ico] at hp
  exact deriv_centeredCumHazardRateFun_p_pos hp.1.le hp.2 hz

private lemma centeredCumHazardRateFun_eq_sub_log {q z : ℝ} (hq1 : q < 1) (hqz : q ≤ Real.exp z) :
    centeredCumHazardRateFun q z =
      -z * q * Real.exp (-z) +
        (1 - q * Real.exp (-z)) * Real.log (1 - q * Real.exp (-z)) -
        (1 - q * Real.exp (-z)) * Real.log (1 - q) := by
  rw [centeredCumHazardRateFun_def]
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  rcases hqz.eq_or_lt with rfl | hlt
  · have hzero : 1 - Real.exp z * Real.exp (-z) = 0 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, sub_self]
    simp [hzero]
  · have hu : 1 - q * Real.exp (-z) ≠ 0 := by
      have hmul : q * Real.exp (-z) < Real.exp z * Real.exp (-z) :=
        mul_lt_mul_of_pos_right hlt (Real.exp_pos (-z))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      exact (sub_pos.mpr hmul).ne'
    rw [Real.log_div hu h1q]
    ring

private lemma continuousOn_centeredCumHazardRateFun_Icc {p₂ z : ℝ} (hp₂ : p₂ < 1)
    (hzp₂ : p₂ ≤ Real.exp z) :
    ContinuousOn (fun q ↦ centeredCumHazardRateFun q z) (Set.Icc 0 p₂) := by
  have hcongr : EqOn (fun q ↦ centeredCumHazardRateFun q z)
      (fun q ↦ -z * q * Real.exp (-z) +
        (1 - q * Real.exp (-z)) * Real.log (1 - q * Real.exp (-z)) -
        (1 - q * Real.exp (-z)) * Real.log (1 - q)) (Set.Icc 0 p₂) :=
    fun q hq ↦ centeredCumHazardRateFun_eq_sub_log (lt_of_le_of_lt hq.2 hp₂) (hq.2.trans hzp₂)
  refine ContinuousOn.congr ?_ hcongr
  have hlin : Continuous (fun q : ℝ ↦ -z * q * Real.exp (-z)) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hu : Continuous (fun q : ℝ ↦ 1 - q * Real.exp (-z)) :=
    continuous_const.sub (continuous_id.mul continuous_const)
  have hmul_log : Continuous (fun q : ℝ ↦
      (1 - q * Real.exp (-z)) * Real.log (1 - q * Real.exp (-z))) :=
    Real.continuous_mul_log.comp hu
  have hlog : ContinuousOn (fun q : ℝ ↦ Real.log (1 - q)) (Set.Icc 0 p₂) :=
    Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
      fun q hq ↦ (sub_pos.mpr (lt_of_le_of_lt hq.2 hp₂)).ne'
  exact ((hlin.add hmul_log).continuousOn).sub (hu.continuousOn.mul hlog)

/-- Strict monotonicity of `centeredCumHazardRateFun · z` across `0 < p₁ < p₂ < 1` for all
`Real.log p₂ ≤ z` (including the left boundary `z = Real.log p₂`) when `z ≠ 0`. -/
theorem centeredCumHazardRateFun_lt_of_le {p₁ p₂ z : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂)
    (hp₂ : p₂ < 1) (hzp : Real.log p₂ ≤ z) (hz : z ≠ 0) :
    centeredCumHazardRateFun p₁ z < centeredCumHazardRateFun p₂ z := by
  have hzp₂ : p₂ ≤ Real.exp z := by
    calc p₂ = Real.exp (Real.log p₂) := (Real.exp_log (lt_trans hp₁ hp₁₂)).symm
      _ ≤ Real.exp z := Real.exp_le_exp.mpr hzp
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 p₂)
    (continuousOn_centeredCumHazardRateFun_Icc hp₂ hzp₂) ?_
    ⟨hp₁.le, hp₁₂.le⟩ ⟨(lt_trans hp₁ hp₁₂).le, le_rfl⟩ hp₁₂
  intro q hq
  rw [interior_Icc] at hq
  exact deriv_centeredCumHazardRateFun_p_pos hq.1.le
    (lt_min (lt_trans hq.2 hp₂) (lt_of_lt_of_le hq.2 hzp₂)) hz

/-- Strict monotonicity of `centeredCumHazardRateFun · z` across `0 < p₁ < p₂ < 1` for
`Real.log p₂ < z` and `z ≠ 0`. -/
theorem centeredCumHazardRateFun_lt_of_lt {p₁ p₂ z : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂)
    (hp₂ : p₂ < 1) (hzp : Real.log p₂ < z) (hz : z ≠ 0) :
    centeredCumHazardRateFun p₁ z < centeredCumHazardRateFun p₂ z :=
  centeredCumHazardRateFun_lt_of_le hp₁ hp₁₂ hp₂ hzp.le hz

end Papers.arxiv_1907_02033
