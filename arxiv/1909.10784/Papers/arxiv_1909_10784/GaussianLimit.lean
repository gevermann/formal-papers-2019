module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Ribault, "The non-rational limit of
   D-series minimal models", arXiv:1909.10784 (v4), https://arxiv.org/abs/1909.10784, DOI:
   https://doi.org/10.21468/SciPostPhysCore.3.1.002. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_1909_10784.DiophantineTrig
public import Papers.arxiv_1909_10784.Spectrum

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic

/-!
# Gaussian Contour Integral and Half-Plane Convergence

Formalizes the Gaussian contour integral estimate (Eq. (4.18), Section 4.2) and super-exponential
series convergence across the central-charge half-plane $\{\Re c < 13\}$ (Section 6, "Dependence on
the central charge") of Sylvain Ribault, *"The non-rational limit of D-series minimal models"*
(`arXiv:1909.10784v4`, `SciPost Phys. Core 3, 002 (2020)`).

## Main declarations

* `Papers.arxiv_1909_10784.integrable_gaussian_contour_cos`: integrability of the shifted
  Gaussian-cosine integrand
  $\exp(\log(|q|^2)(P + i\varepsilon)^2) \cos(2\pi n \beta (P + i\varepsilon))$ for $0 < |q| < 1$.
* `Papers.arxiv_1909_10784.gaussian_contour_cos_integral`: exact evaluation of the Gaussian
  contour integral (Eq. (4.18)).
* `Papers.arxiv_1909_10784.summable_gaussian_contour_cos`: absolute convergence of the
  numerator-weighted Gaussian contour series on $\{\Re c < 13\}$.
* `Papers.arxiv_1909_10784.summable_sym_gaussian_halfPlane`: absolute convergence of the full
  symmetrized $s$-channel Gaussian model series (Eqs. (4.16) and (4.18); Section 6)
  for both off-axis complex $\beta^2$ (`(β^2).im ≠ 0`) and real non-Liouville $\beta^2$.

## Source correspondence

* Section 4.2 ("Numerical checks of crossing symmetry"), Eqs. (4.17)–(4.18): Gaussian model
  integrand, contour integral, and convergence analysis.
* Section 6 ("Dependence on the central charge"): half-plane convergence on $\{\Re c < 13\}$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1909_10784

open Filter MeasureTheory
open scoped Topology

private lemma log_sq_neg {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : Real.log (r ^ 2) < 0 := by
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hr2_lt1 : r ^ 2 < 1 := by nlinarith
  exact Real.log_neg hr2_pos hr2_lt1

/-- Integrability of the shifted Gaussian-cosine contour integrand (Eq. (4.18))
for `0 < r < 1`. -/
theorem integrable_gaussian_contour_cos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (β : ℂ) (ε : ℝ)
    (n : ℤ) :
    Integrable fun P : ℝ ↦
      Complex.exp ((Real.log (r ^ 2) : ℂ) * ((P : ℂ) + (ε : ℂ) * Complex.I) ^ 2) *
        Complex.cos (2 * Real.pi * (n : ℂ) * β * ((P : ℂ) + (ε : ℂ) * Complex.I)) := by
  let a : ℂ := (Real.log (r ^ 2) : ℂ)
  let ν : ℂ := 2 * Real.pi * (n : ℂ) * β
  have ha_re : a.re < 0 := by simpa [a] using log_sq_neg hr0 hr1
  have hquad (w : ℂ) :
      Integrable fun P : ℝ ↦
        Complex.exp (a * ((P : ℂ) + (ε : ℂ) * Complex.I) ^ 2 +
          w * ((P : ℂ) + (ε : ℂ) * Complex.I)) := by
    have heq : (fun P : ℝ ↦
          Complex.exp (a * ((P : ℂ) + (ε : ℂ) * Complex.I) ^ 2 +
            w * ((P : ℂ) + (ε : ℂ) * Complex.I))) =
        fun P : ℝ ↦
          Complex.exp (a * (P : ℂ) ^ 2 + (2 * a * (ε : ℂ) * Complex.I + w) * (P : ℂ) +
            (a * ((ε : ℂ) * Complex.I) ^ 2 + w * ((ε : ℂ) * Complex.I))) :=
      funext fun P ↦ by congr 1; ring
    rw [heq]
    exact _root_.integrable_cexp_quadratic' ha_re _ _
  have hsplit :
      (fun P : ℝ ↦
          Complex.exp (a * ((P : ℂ) + (ε : ℂ) * Complex.I) ^ 2) *
            Complex.cos (ν * ((P : ℂ) + (ε : ℂ) * Complex.I))) =
        fun P : ℝ ↦
          ((Complex.exp (a * ((P : ℂ) + (ε : ℂ) * Complex.I) ^ 2 +
              (ν * Complex.I) * ((P : ℂ) + (ε : ℂ) * Complex.I)) +
            Complex.exp (a * ((P : ℂ) + (ε : ℂ) * Complex.I) ^ 2 +
              (-(ν * Complex.I)) * ((P : ℂ) + (ε : ℂ) * Complex.I))) / 2) :=
    funext fun P ↦ by
      rw [Complex.cos, mul_div_assoc', mul_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 2 <;> congr 1 <;> ring
  rw [hsplit]
  exact ((hquad (ν * Complex.I)).add (hquad (-(ν * Complex.I)))).div_const 2

/-- **Exact Gaussian contour integral** (Eq. (4.18)):
for `0 < r < 1` (`r = |q|`), any `β : ℂ`, `ε : ℝ`, and `n : ℤ`,
`∫ P : ℝ, exp(log(r^2) * (P + iε)^2) * cos(2πnβ (P + iε)) =
  (π / -log(r^2))^(1/2) * exp(π^2 β^2 n^2 / log(r^2))`. -/
theorem gaussian_contour_cos_integral {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (β : ℂ) (ε : ℝ)
    (n : ℤ) :
    ∫ P : ℝ, Complex.exp ((Real.log (r ^ 2) : ℂ) * ((P : ℂ) + (ε : ℂ) * Complex.I) ^ 2) *
        Complex.cos (2 * Real.pi * (n : ℂ) * β * ((P : ℂ) + (ε : ℂ) * Complex.I)) =
      ((Real.pi : ℂ) / -(Real.log (r ^ 2) : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp ((Real.pi : ℂ) ^ 2 * β ^ 2 * (n : ℂ) ^ 2 / (Real.log (r ^ 2) : ℂ)) := by
  let a : ℂ := (Real.log (r ^ 2) : ℂ)
  let ν : ℂ := 2 * Real.pi * (n : ℂ) * β
  have ha_re : a.re < 0 := by simpa [a] using log_sq_neg hr0 hr1
  have ha_ne : a ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at ha_re; exact lt_irrefl _ ha_re
  have heval (w : ℂ) (hw : w ^ 2 = -(ν ^ 2)) :
      (∫ P : ℝ, Complex.exp (a * ((P : ℂ) + (ε : ℂ) * Complex.I) ^ 2 +
          w * ((P : ℂ) + (ε : ℂ) * Complex.I))) =
        ((Real.pi : ℂ) / -a) ^ (1 / 2 : ℂ) *
          Complex.exp ((Real.pi : ℂ) ^ 2 * β ^ 2 * (n : ℂ) ^ 2 / a) := by
    have heq : (fun P : ℝ ↦
          Complex.exp (a * ((P : ℂ) + (ε : ℂ) * Complex.I) ^ 2 +
            w * ((P : ℂ) + (ε : ℂ) * Complex.I))) =
        fun P : ℝ ↦
          Complex.exp (a * (P : ℂ) ^ 2 + (2 * a * (ε : ℂ) * Complex.I + w) * (P : ℂ) +
            (a * ((ε : ℂ) * Complex.I) ^ 2 + w * ((ε : ℂ) * Complex.I))) :=
      funext fun P ↦ by congr 1; ring
    rw [heq, _root_.integral_cexp_quadratic ha_re]
    congr 2
    have h4 : a * ((ε : ℂ) * Complex.I) ^ 2 + w * ((ε : ℂ) * Complex.I) -
        (2 * a * (ε : ℂ) * Complex.I + w) ^ 2 / (4 * a) = -(w ^ 2) / (4 * a) := by
      field_simp [ha_ne]; ring
    rw [h4, hw, neg_neg]
    dsimp only [ν]; field_simp [ha_ne]; ring
  have hquad_int (w : ℂ) :
      Integrable fun P : ℝ ↦
        Complex.exp (a * ((P : ℂ) + (ε : ℂ) * Complex.I) ^ 2 +
          w * ((P : ℂ) + (ε : ℂ) * Complex.I)) := by
    have heq : (fun P : ℝ ↦
          Complex.exp (a * ((P : ℂ) + (ε : ℂ) * Complex.I) ^ 2 +
            w * ((P : ℂ) + (ε : ℂ) * Complex.I))) =
        fun P : ℝ ↦
          Complex.exp (a * (P : ℂ) ^ 2 + (2 * a * (ε : ℂ) * Complex.I + w) * (P : ℂ) +
            (a * ((ε : ℂ) * Complex.I) ^ 2 + w * ((ε : ℂ) * Complex.I))) :=
      funext fun P ↦ by congr 1; ring
    rw [heq]
    exact _root_.integrable_cexp_quadratic' ha_re _ _
  have hsplit :
      (fun P : ℝ ↦
          Complex.exp (a * ((P : ℂ) + (ε : ℂ) * Complex.I) ^ 2) *
            Complex.cos (ν * ((P : ℂ) + (ε : ℂ) * Complex.I))) =
        fun P : ℝ ↦
          ((Complex.exp (a * ((P : ℂ) + (ε : ℂ) * Complex.I) ^ 2 +
              (ν * Complex.I) * ((P : ℂ) + (ε : ℂ) * Complex.I)) +
            Complex.exp (a * ((P : ℂ) + (ε : ℂ) * Complex.I) ^ 2 +
              (-(ν * Complex.I)) * ((P : ℂ) + (ε : ℂ) * Complex.I))) / 2) :=
    funext fun P ↦ by
      rw [Complex.cos, mul_div_assoc', mul_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 2 <;> congr 1 <;> ring
  have hw1 : (ν * Complex.I) ^ 2 = -(ν ^ 2) := by
    rw [mul_pow, Complex.I_sq]; ring
  have hw2 : (-(ν * Complex.I)) ^ 2 = -(ν ^ 2) := by
    rw [neg_sq, hw1]
  rw [hsplit, integral_div, integral_add (hquad_int _) (hquad_int _),
    heval _ hw1, heval _ hw2]
  ring

private lemma summable_exp_neg_sq_mul_poly {κ A : ℝ} (hκ : 0 < κ) (m : ℕ) :
    Summable fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ m * Real.exp (A * |(n : ℝ)| - κ * (n : ℝ) ^ 2) := by
  have hlim : Tendsto (fun x : ℝ ↦ (1 + x) ^ m * Real.exp ((A + 1 / 2) * x - κ * x ^ 2))
      atTop (𝓝 0) := by
    have hmul : Tendsto (fun x : ℝ ↦ (1 + x) ^ m * Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
        ((tendsto_atTop_add_const_left atTop 1 tendsto_id).const_mul_atTop
          (by norm_num : (0 : ℝ) < 1 / 2))
      have hsc := h1.const_mul (((1 / 2 : ℝ) ^ m)⁻¹ * Real.exp (1 / 2))
      rw [mul_zero] at hsc
      refine hsc.congr fun x ↦ ?_
      dsimp only [Function.comp_apply, id_eq]
      rw [mul_pow, show -(1 / 2 * (1 + x)) = -(1 / 2) + -(1 / 2 * x) by ring, Real.exp_add]
      have : ((1 / 2 : ℝ) ^ m)⁻¹ * (1 / 2 : ℝ) ^ m = 1 := by norm_num
      calc ((1 / 2 : ℝ) ^ m)⁻¹ * Real.exp (1 / 2) *
            ((1 / 2 : ℝ) ^ m * (1 + x) ^ m * (Real.exp (-(1 / 2)) * Real.exp (-(1 / 2 * x))))
          = (((1 / 2 : ℝ) ^ m)⁻¹ * (1 / 2 : ℝ) ^ m) * (Real.exp (1 / 2) * Real.exp (-(1 / 2))) *
              ((1 + x) ^ m * Real.exp (-(1 / 2 * x))) := by ring
        _ = (1 + x) ^ m * Real.exp (-(1 / 2 : ℝ) * x) := by
            rw [this, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul]; ring_nf
    let R₀ : ℝ := max 0 ((A + 1) / κ)
    refine squeeze_zero' ?_ ?_ hmul
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      positivity
    · filter_upwards [eventually_ge_atTop R₀] with x hx
      have hx0 : 0 ≤ x := (le_max_left _ _).trans hx
      have hxκ : A + 1 ≤ κ * x := by
        rw [mul_comm, ← div_le_iff₀ hκ]
        exact (le_max_right _ _).trans hx
      have hexp : (A + 1 / 2) * x - κ * x ^ 2 ≤ -(1 / 2 : ℝ) * x := by
        have : (A + 1) * x ≤ κ * x ^ 2 := by
          rw [sq]; nlinarith
        linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 one_pos))
  let M : ℝ := max 1 ((1 + max R 0) ^ m * Real.exp (max ((A + 1 / 2) * max R 0) 0))
  have hgeom : Summable fun n : ℤ ↦ Real.exp (-(1 / 2 : ℝ) * |(n : ℝ)|) := by
    have hnat : Summable fun k : ℕ ↦ (Real.exp (-(1 / 2 : ℝ))) ^ k :=
      summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by norm_num))
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hnat.congr fun k ↦ by
        rw [← Real.exp_nat_mul, Int.cast_natCast, Nat.abs_cast]; congr 1; ring,
      hnat.congr fun k ↦ by
        rw [← Real.exp_nat_mul, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
        congr 1; ring⟩
  refine (hgeom.mul_left M).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  rw [show Real.exp (A * |(n : ℝ)| - κ * (n : ℝ) ^ 2) =
      Real.exp ((A + 1 / 2) * |(n : ℝ)| - κ * (n : ℝ) ^ 2) *
        Real.exp (-(1 / 2 : ℝ) * |(n : ℝ)|) by rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  by_cases hn : R ≤ |(n : ℝ)|
  · have h1 := hR |(n : ℝ)| hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have hle1 :
        (1 + |(n : ℝ)|) ^ m * Real.exp ((A + 1 / 2) * |(n : ℝ)| - κ * (n : ℝ) ^ 2) ≤ 1 := by
      rw [← sq_abs (n : ℝ)]; exact h1.le
    exact hle1.trans (le_max_left _ _)
  · push Not at hn
    have h1 : (1 + |(n : ℝ)|) ^ m ≤ (1 + max R 0) ^ m := by
      gcongr; exact hn.le.trans (le_max_left _ _)
    have h2 : (A + 1 / 2) * |(n : ℝ)| - κ * (n : ℝ) ^ 2 ≤ max ((A + 1 / 2) * max R 0) 0 := by
      have hκ_le : 0 ≤ κ * (n : ℝ) ^ 2 := by positivity
      by_cases hA : 0 ≤ A + 1 / 2
      · have h3 : (A + 1 / 2) * |(n : ℝ)| ≤ (A + 1 / 2) * max R 0 :=
          mul_le_mul_of_nonneg_left (hn.le.trans (le_max_left _ _)) hA
        linarith [le_max_left ((A + 1 / 2) * max R 0) 0]
      · push Not at hA
        have h3 : (A + 1 / 2) * |(n : ℝ)| ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hA.le (abs_nonneg _)
        linarith [le_max_right ((A + 1 / 2) * max R 0) 0]
    exact (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by positivity)).trans
      (le_max_right _ _)

/-- Convergence of the numerator-weighted Gaussian contour series (Eq. (4.18)) on
the central-charge half-plane `(centralCharge β).re < 13` (`0 < (β^2).re`). -/
theorem summable_gaussian_contour_cos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {β : ℂ} (hβ : β ≠ 0)
    (hc : (centralCharge β).re < 13) (P₁ P₂ : ℂ) (ε : ℝ) :
    Summable fun n : ℤ ↦
      Complex.cos (2 * Real.pi * (n : ℂ) * β * P₁) *
        Complex.cos (2 * Real.pi * (n : ℂ) * β * P₂) *
        ∫ P : ℝ, Complex.exp ((Real.log (r ^ 2) : ℂ) * ((P : ℂ) + (ε : ℂ) * Complex.I) ^ 2) *
          Complex.cos (2 * Real.pi * (n : ℂ) * β * ((P : ℂ) + (ε : ℂ) * Complex.I)) := by
  have hβ2_re : 0 < (β ^ 2).re := (re_centralCharge_lt_13_iff hβ).mp hc
  have hlog_neg : Real.log (r ^ 2) < 0 := log_sq_neg hr0 hr1
  let κ : ℝ := Real.pi ^ 2 * (β ^ 2).re / (-Real.log (r ^ 2))
  have hκ : 0 < κ := div_pos (mul_pos (sq_pos_of_pos Real.pi_pos) hβ2_re) (neg_pos.mpr hlog_neg)
  let A : ℝ := 2 * Real.pi * |(β * P₁).im| + 2 * Real.pi * |(β * P₂).im|
  let C₀ : ℝ := ‖((Real.pi : ℂ) / -(Real.log (r ^ 2) : ℂ)) ^ (1 / 2 : ℂ)‖
  refine ((summable_exp_neg_sq_mul_poly (A := A) hκ 0).mul_left C₀).of_norm_bounded fun n ↦ ?_
  rw [gaussian_contour_cos_integral hr0 hr1 β ε n, norm_mul, norm_mul, norm_mul]
  have hc1 : ‖Complex.cos (2 * Real.pi * (n : ℂ) * β * P₁)‖ ≤
      Real.exp (2 * Real.pi * |(β * P₁).im| * |(n : ℝ)|) := by
    refine (norm_complex_cos_le _).trans (Real.exp_le_exp.mpr ?_)
    have heq : (2 * (Real.pi : ℂ) * (n : ℂ) * β * P₁).im =
        2 * Real.pi * (n : ℝ) * (β * P₁).im := by simp [mul_assoc]
    rw [heq, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
    exact le_of_eq (by ring)
  have hc2 : ‖Complex.cos (2 * Real.pi * (n : ℂ) * β * P₂)‖ ≤
      Real.exp (2 * Real.pi * |(β * P₂).im| * |(n : ℝ)|) := by
    refine (norm_complex_cos_le _).trans (Real.exp_le_exp.mpr ?_)
    have heq : (2 * (Real.pi : ℂ) * (n : ℂ) * β * P₂).im =
        2 * Real.pi * (n : ℝ) * (β * P₂).im := by simp [mul_assoc]
    rw [heq, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
    exact le_of_eq (by ring)
  have hexp : ‖Complex.exp ((Real.pi : ℂ) ^ 2 * β ^ 2 * (n : ℂ) ^ 2 / (Real.log (r ^ 2) : ℂ))‖ =
      Real.exp (-κ * (n : ℝ) ^ 2) := by
    rw [Complex.norm_exp]
    have hre : ((Real.pi : ℂ) ^ 2 * β ^ 2 * (n : ℂ) ^ 2 / (Real.log (r ^ 2) : ℂ)).re =
        -κ * (n : ℝ) ^ 2 := by
      have hsplit : (Real.pi : ℂ) ^ 2 * β ^ 2 * (n : ℂ) ^ 2 / (Real.log (r ^ 2) : ℂ) =
          (((Real.pi ^ 2 * (n : ℝ) ^ 2 / Real.log (r ^ 2) : ℝ) : ℂ) * β ^ 2) := by
        push_cast; ring
      rw [hsplit, Complex.re_ofReal_mul]
      dsimp only [κ]; ring
    rw [hre]
  rw [hexp]
  calc ‖Complex.cos (2 * Real.pi * (n : ℂ) * β * P₁)‖ *
        ‖Complex.cos (2 * Real.pi * (n : ℂ) * β * P₂)‖ *
        (C₀ * Real.exp (-κ * (n : ℝ) ^ 2))
      ≤ Real.exp (2 * Real.pi * |(β * P₁).im| * |(n : ℝ)|) *
          Real.exp (2 * Real.pi * |(β * P₂).im| * |(n : ℝ)|) *
          (C₀ * Real.exp (-κ * (n : ℝ) ^ 2)) := by gcongr
    _ = C₀ * ((1 + |(n : ℝ)|) ^ 0 * Real.exp (A * |(n : ℝ)| - κ * (n : ℝ) ^ 2)) := by
        rw [pow_zero, one_mul,
          show Real.exp (2 * Real.pi * |(β * P₁).im| * |(n : ℝ)|) *
              Real.exp (2 * Real.pi * |(β * P₂).im| * |(n : ℝ)|) *
              (C₀ * Real.exp (-κ * (n : ℝ) ^ 2)) =
            C₀ * (Real.exp (2 * Real.pi * |(β * P₁).im| * |(n : ℝ)|) *
              Real.exp (2 * Real.pi * |(β * P₂).im| * |(n : ℝ)|) *
              Real.exp (-κ * (n : ℝ) ^ 2)) by ring,
          ← Real.exp_add, ← Real.exp_add]
        dsimp only [A]; congr 2; ring

/-- **Half-plane convergence of the symmetrized `s`-channel Gaussian model series** (Eqs. (4.16)
and (4.18), Section 6): for `0 < r < 1`, `(centralCharge β).re < 13`, and
either `(β^2).im ≠ 0` (off-axis complex central charge) or `IsNonLiouville (β^2).re` (generic real
parameter), the full symmetrized `s`-channel series with `(-1)^n cos(2πnβP₁) cos(2πnβP₂) /
cos(πnβ^2)` converges absolutely. -/
theorem summable_sym_gaussian_halfPlane {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {β : ℂ} (hβ : β ≠ 0)
    (hc : (centralCharge β).re < 13)
    (hdom : (β ^ 2).im ≠ 0 ∨ IsNonLiouville (β ^ 2).re) (P₁ P₂ : ℂ) (ε : ℝ) :
    Summable fun n : ℤ ↦
      (-1 : ℂ) ^ n *
        (Complex.cos (2 * Real.pi * (n : ℂ) * β * P₁) *
          Complex.cos (2 * Real.pi * (n : ℂ) * β * P₂) /
          Complex.cos (Real.pi * (n : ℂ) * β ^ 2)) *
        ∫ P : ℝ, Complex.exp ((Real.log (r ^ 2) : ℂ) * ((P : ℂ) + (ε : ℂ) * Complex.I) ^ 2) *
          Complex.cos (2 * Real.pi * (n : ℂ) * β * ((P : ℂ) + (ε : ℂ) * Complex.I)) := by
  have hβ2_re : 0 < (β ^ 2).re := (re_centralCharge_lt_13_iff hβ).mp hc
  have hlog_neg : Real.log (r ^ 2) < 0 := log_sq_neg hr0 hr1
  let κ : ℝ := Real.pi ^ 2 * (β ^ 2).re / (-Real.log (r ^ 2))
  have hκ : 0 < κ := div_pos (mul_pos (sq_pos_of_pos Real.pi_pos) hβ2_re) (neg_pos.mpr hlog_neg)
  let A : ℝ := 2 * Real.pi * |(β * P₁).im| + 2 * Real.pi * |(β * P₂).im|
  let C₀ : ℝ := ‖((Real.pi : ℂ) / -(Real.log (r ^ 2) : ℂ)) ^ (1 / 2 : ℂ)‖
  have hden_poly : ∃ (D : ℝ) (m : ℕ), 0 < D ∧ ∀ n : ℤ,
      ‖Complex.cos (Real.pi * (n : ℂ) * β ^ 2)‖⁻¹ ≤ D * (1 + |(n : ℝ)|) ^ m := by
    by_cases him0 : (β ^ 2).im = 0
    · obtain ⟨D, m, hD, hbd⟩ := inv_abs_cos_pi_mul_le (hdom.resolve_left (not_not.mpr him0))
      refine ⟨D, m, hD, fun n ↦ ?_⟩
      have hreal : β ^ 2 = ((β ^ 2).re : ℂ) := Complex.ext rfl (by simp [him0])
      rw [hreal, show Real.pi * (n : ℂ) * ((β ^ 2).re : ℂ) =
          ((Real.pi * (n : ℝ) * (β ^ 2).re : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
      exact hbd n
    · let c : ℝ := Real.pi * |(β ^ 2).im|
      have hc_pos : 0 < c := mul_pos Real.pi_pos (abs_pos.mpr him0)
      let g : ℝ := (Real.exp c - Real.exp (-c)) / 2
      have hg_pos : 0 < g := by
        have hlt : Real.exp (-c) < Real.exp c := Real.exp_lt_exp.mpr (by linarith)
        dsimp only [g]; linarith
      refine ⟨max 1 g⁻¹, 0, by positivity, fun n ↦ ?_⟩
      rw [pow_zero, mul_one]
      by_cases hn : n = 0
      · subst hn; simp
      · have hna : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
        have him_arg : |(Real.pi * (n : ℂ) * β ^ 2).im| ≥ c := by
          have heq : (Real.pi * (n : ℂ) * β ^ 2).im = Real.pi * (n : ℝ) * (β ^ 2).im := by
            simp [mul_assoc]
          rw [heq, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
          calc c = Real.pi * |(β ^ 2).im| * 1 := by dsimp only [c]; ring
            _ ≤ Real.pi * |(β ^ 2).im| * |(n : ℝ)| :=
              mul_le_mul_of_nonneg_left hna (by positivity)
            _ = Real.pi * |(n : ℝ)| * |(β ^ 2).im| := by ring
        have hcos_lb : g ≤ ‖Complex.cos (Real.pi * (n : ℂ) * β ^ 2)‖ := by
          let z : ℂ := Real.pi * (n : ℂ) * β ^ 2
          have htri : |‖Complex.exp (z * Complex.I)‖ - ‖Complex.exp (-z * Complex.I)‖| ≤
              ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ := by
            simpa only [sub_neg_eq_add, norm_neg] using
              abs_norm_sub_norm_le (Complex.exp (z * Complex.I)) (-Complex.exp (-z * Complex.I))
          have hcos2 : |Real.exp (-z.im) - Real.exp z.im| / 2 ≤ ‖Complex.cos z‖ := by
            rw [Complex.norm_exp, Complex.norm_exp,
              show (z * Complex.I).re = -z.im by simp,
              show (-z * Complex.I).re = z.im by simp] at htri
            calc |Real.exp (-z.im) - Real.exp z.im| / 2
                ≤ ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ / 2 :=
                  div_le_div_of_nonneg_right htri two_pos.le
              _ = ‖Complex.cos z‖ := by rw [Complex.cos, norm_div, Complex.norm_ofNat]
          have hsinh : g ≤ |Real.exp (-z.im) - Real.exp z.im| / 2 := by
            have hcmp : Real.exp c - Real.exp (-c) ≤ |Real.exp (-z.im) - Real.exp z.im| := by
              rcases abs_cases z.im with ⟨habs, _⟩ | ⟨habs, _⟩
              · rw [habs] at him_arg
                have h1 : Real.exp c ≤ Real.exp z.im := Real.exp_le_exp.mpr him_arg
                have h2 : Real.exp (-z.im) ≤ Real.exp (-c) := Real.exp_le_exp.mpr (by linarith)
                have hsub : Real.exp c - Real.exp (-c) ≤ Real.exp z.im - Real.exp (-z.im) := by
                  linarith
                exact hsub.trans (by rw [abs_sub_comm]; exact le_abs_self _)
              · rw [habs] at him_arg
                have h1 : Real.exp c ≤ Real.exp (-z.im) := Real.exp_le_exp.mpr him_arg
                have h2 : Real.exp z.im ≤ Real.exp (-c) := Real.exp_le_exp.mpr (by linarith)
                have hsub : Real.exp c - Real.exp (-c) ≤ Real.exp (-z.im) - Real.exp z.im := by
                  linarith
                exact hsub.trans (le_abs_self _)
            dsimp only [g]; linarith
          exact hsinh.trans hcos2
        exact (inv_anti₀ hg_pos hcos_lb).trans (le_max_right _ _)
  obtain ⟨D, m, _, hden_bd⟩ := hden_poly
  refine ((summable_exp_neg_sq_mul_poly (A := A) hκ m).mul_left (D * C₀)).of_norm_bounded fun n ↦ ?_
  rw [gaussian_contour_cos_integral hr0 hr1 β ε n, norm_mul, norm_mul, norm_zpow, norm_neg,
    norm_one, one_zpow, one_mul, norm_div, div_eq_mul_inv, norm_mul, norm_mul,
    mul_comm (‖Complex.cos (2 * Real.pi * (n : ℂ) * β * P₁)‖ * _) _]
  have hc1 : ‖Complex.cos (2 * Real.pi * (n : ℂ) * β * P₁)‖ ≤
      Real.exp (2 * Real.pi * |(β * P₁).im| * |(n : ℝ)|) := by
    refine (norm_complex_cos_le _).trans (Real.exp_le_exp.mpr ?_)
    have heq : (2 * (Real.pi : ℂ) * (n : ℂ) * β * P₁).im =
        2 * Real.pi * (n : ℝ) * (β * P₁).im := by simp [mul_assoc]
    rw [heq, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
    exact le_of_eq (by ring)
  have hc2 : ‖Complex.cos (2 * Real.pi * (n : ℂ) * β * P₂)‖ ≤
      Real.exp (2 * Real.pi * |(β * P₂).im| * |(n : ℝ)|) := by
    refine (norm_complex_cos_le _).trans (Real.exp_le_exp.mpr ?_)
    have heq : (2 * (Real.pi : ℂ) * (n : ℂ) * β * P₂).im =
        2 * Real.pi * (n : ℝ) * (β * P₂).im := by simp [mul_assoc]
    rw [heq, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
    exact le_of_eq (by ring)
  have hexp : ‖Complex.exp ((Real.pi : ℂ) ^ 2 * β ^ 2 * (n : ℂ) ^ 2 / (Real.log (r ^ 2) : ℂ))‖ =
      Real.exp (-κ * (n : ℝ) ^ 2) := by
    rw [Complex.norm_exp]
    have hre : ((Real.pi : ℂ) ^ 2 * β ^ 2 * (n : ℂ) ^ 2 / (Real.log (r ^ 2) : ℂ)).re =
        -κ * (n : ℝ) ^ 2 := by
      have hsplit : (Real.pi : ℂ) ^ 2 * β ^ 2 * (n : ℂ) ^ 2 / (Real.log (r ^ 2) : ℂ) =
          (((Real.pi ^ 2 * (n : ℝ) ^ 2 / Real.log (r ^ 2) : ℝ) : ℂ) * β ^ 2) := by
        push_cast; ring
      rw [hsplit, Complex.re_ofReal_mul]
      dsimp only [κ]; ring
    rw [hre]
  rw [hexp]
  calc ‖Complex.cos (Real.pi * (n : ℂ) * β ^ 2)‖⁻¹ *
        (‖Complex.cos (2 * Real.pi * (n : ℂ) * β * P₁)‖ *
          ‖Complex.cos (2 * Real.pi * (n : ℂ) * β * P₂)‖) *
        (C₀ * Real.exp (-κ * (n : ℝ) ^ 2))
      ≤ (D * (1 + |(n : ℝ)|) ^ m) *
          (Real.exp (2 * Real.pi * |(β * P₁).im| * |(n : ℝ)|) *
            Real.exp (2 * Real.pi * |(β * P₂).im| * |(n : ℝ)|)) *
          (C₀ * Real.exp (-κ * (n : ℝ) ^ 2)) := by
        gcongr; exact hden_bd n
    _ = D * C₀ * ((1 + |(n : ℝ)|) ^ m * Real.exp (A * |(n : ℝ)| - κ * (n : ℝ) ^ 2)) := by
        rw [show (D * (1 + |(n : ℝ)|) ^ m) *
              (Real.exp (2 * Real.pi * |(β * P₁).im| * |(n : ℝ)|) *
                Real.exp (2 * Real.pi * |(β * P₂).im| * |(n : ℝ)|)) *
              (C₀ * Real.exp (-κ * (n : ℝ) ^ 2)) =
            D * C₀ * ((1 + |(n : ℝ)|) ^ m *
              (Real.exp (2 * Real.pi * |(β * P₁).im| * |(n : ℝ)|) *
                Real.exp (2 * Real.pi * |(β * P₂).im| * |(n : ℝ)|) *
                Real.exp (-κ * (n : ℝ) ^ 2))) by ring,
          ← Real.exp_add, ← Real.exp_add]
        dsimp only [A]; congr 3; ring

/-- Non-vacuity witness for `summable_sym_gaussian_halfPlane` at an off-axis complex parameter
`β = 2 + i` (`(β^2).re = 3 > 0`, `(centralCharge β).re < 13`, `(β^2).im = 4 ≠ 0`) and
`r = 1 / 2`. -/
theorem summable_sym_gaussian_halfPlane_witness (P₁ P₂ : ℂ) (ε : ℝ) :
    let β : ℂ := 2 + Complex.I
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧ β ≠ 0 ∧ (centralCharge β).re < 13 ∧
      ((β ^ 2).im ≠ 0 ∨ IsNonLiouville (β ^ 2).re) ∧
      Summable fun n : ℤ ↦
        (-1 : ℂ) ^ n *
          (Complex.cos (2 * Real.pi * (n : ℂ) * β * P₁) *
            Complex.cos (2 * Real.pi * (n : ℂ) * β * P₂) /
            Complex.cos (Real.pi * (n : ℂ) * β ^ 2)) *
          ∫ P : ℝ,
            Complex.exp ((Real.log ((1 / 2 : ℝ) ^ 2) : ℂ) *
                ((P : ℂ) + (ε : ℂ) * Complex.I) ^ 2) *
              Complex.cos (2 * Real.pi * (n : ℂ) * β * ((P : ℂ) + (ε : ℂ) * Complex.I)) := by
  intro β
  have hβ : β ≠ 0 := by intro h; have := congrArg Complex.im h; simp [β] at this
  have hre : 0 < (β ^ 2).re := by
    norm_num [β, sq, Complex.mul_re]
  have hc : (centralCharge β).re < 13 := (re_centralCharge_lt_13_iff hβ).mpr hre
  have him : (β ^ 2).im ≠ 0 := by
    norm_num [β, sq, Complex.mul_im]
  exact ⟨⟨by norm_num, by norm_num⟩, hβ, hc, Or.inl him,
    summable_sym_gaussian_halfPlane (by norm_num) (by norm_num) hβ hc (Or.inl him) P₁ P₂ ε⟩

end Papers.arxiv_1909_10784
