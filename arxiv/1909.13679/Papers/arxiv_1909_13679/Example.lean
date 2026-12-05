module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanan A. Wahash, Mohammed S. Abdo, Satish
   K. Panchal, Sandeep P. Bhairat, "Existence of solution for Hilfer fractional differential
   problem with nonlocal boundary condition", arXiv:1909.13679 (v1),
   https://arxiv.org/abs/1909.13679v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1909_13679.Existence

import Papers.arxiv_1909_13679.MarchaudDerivative
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Nonlocal Hilfer Boundary Value Example (Section 4)

Formalizes Section 4 (, eq. (4.1) , lines 914–977) of Hanan A. Wahash,
Mohammed S. Abdo, Satish K. Panchal, and Sandeep P. Bhairat, *Existence of solution for Hilfer
fractional differential problem with nonlocal boundary condition*, `arXiv:1909.13679v1` (2019),
on the real Banach space $E = \mathbb{R}$ (the preprint writes $E = \mathbb{R}^+$ on line 928,
which is not a vector space, while $f(t, x) = \frac{1}{16} t \sin |x|$ extends naturally to
$\mathbb{R}$) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1909_13679

open MeasureTheory Dynamics Filter Set
open scoped Topology Interval

/-! ### 1. Section 4 Example Parameters and Nonlinearity -/

/-- Fractional order $\mu = 1 / 3$ in Section 4 (, eq. (4.1)). -/
noncomputable def exampleOrder : ℝ := 1 / 3

/-- Definitional unfolding of `exampleOrder`. -/
lemma exampleOrder_def : exampleOrder = 1 / 3 := by rw [exampleOrder]

/-- Hilfer type $\nu = 1 / 4$ in Section 4 (, eq. (4.1)). -/
noncomputable def exampleType : ℝ := 1 / 4

/-- Definitional unfolding of `exampleType`. -/
lemma exampleType_def : exampleType = 1 / 4 := by rw [exampleType]

/-- Composite Hilfer order parameter $\gamma = \mu + \nu(1 - \mu)$ for the Section 4 example. -/
noncomputable def exampleParam : ℝ := hilferOrderParam exampleOrder exampleType

/-- Definitional unfolding of `exampleParam`. -/
lemma exampleParam_def : exampleParam = hilferOrderParam exampleOrder exampleType := by
  rw [exampleParam]

/-- Exact evaluation $\gamma = 1 / 2$ for $\mu = 1 / 3$ and $\nu = 1 / 4$. -/
theorem exampleParam_eq : exampleParam = 1 / 2 := by
  rw [exampleParam_def, hilferOrderParam_def, exampleOrder_def, exampleType_def]
  norm_num

/-- Nonlinear right-hand side $f(t, x) = \frac{1}{16} t \sin |x|$ in Section 4 (eq. (4.1)). -/
noncomputable def exampleNonlinearity (t x : ℝ) : ℝ :=
  (1 / 16 : ℝ) * t * Real.sin |x|

/-- Definitional unfolding of `exampleNonlinearity`. -/
lemma exampleNonlinearity_def (t x : ℝ) :
    exampleNonlinearity t x = (1 / 16 : ℝ) * t * Real.sin |x| := by
  rw [exampleNonlinearity]

/-- Pointwise evaluation of `exampleNonlinearity`. -/
@[simp]
theorem exampleNonlinearity_apply (t x : ℝ) :
    exampleNonlinearity t x = (1 / 16 : ℝ) * t * Real.sin |x| := by
  rw [exampleNonlinearity]

/-- Growth weight $\rho(t) = \frac{1}{16} t$ in Section 4 (, line 938). -/
noncomputable def exampleWeight (t : ℝ) : ℝ := (1 / 16 : ℝ) * t

/-- Definitional unfolding of `exampleWeight`. -/
lemma exampleWeight_def (t : ℝ) : exampleWeight t = (1 / 16 : ℝ) * t := by
  rw [exampleWeight]

/-- Pointwise evaluation of `exampleWeight`. -/
@[simp]
theorem exampleWeight_apply (t : ℝ) : exampleWeight t = (1 / 16 : ℝ) * t := by
  rw [exampleWeight]

/-! ### 2. Elementary Euler Gamma Bounds -/

private lemma gamma_le_one_div_add_half {x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ 1) :
    Real.Gamma x ≤ 1 / x + 1 / 2 := by
  rw [Real.Gamma_eq_integral hx₀, ← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
  have hint := Real.GammaIntegral_convergent hx₀
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)] at hint
  rw [MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    hint.left_of_union hint.right_of_union]
  have h1 : (∫ t in Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (x - 1)) ≤ 1 / x := by
    have hrpow : (∫ t in Ioc (0 : ℝ) 1, t ^ (x - 1)) = 1 / x := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow,
        Real.zero_rpow hx₀.ne', sub_zero]
    rw [← hrpow]
    refine setIntegral_mono_on hint.left_of_union
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))) measurableSet_Ioc fun t ht ↦ ?_
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht.1.le _)
      (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
  have h2 : (∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (x - 1)) ≤ 1 / 2 := by
    have hexp : (∫ t in Ioi (1 : ℝ), Real.exp (-t)) ≤ 1 / 2 := by
      rw [integral_exp_neg_Ioi 1, Real.exp_neg]
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact inv_le_of_inv_le₀ (by norm_num) (by simpa using he2)
    refine (setIntegral_mono_on hint.right_of_union (integrableOn_exp_neg_Ioi 1)
      measurableSet_Ioi fun t ht ↦ ?_).trans hexp
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.rpow_le_one_of_one_le_of_nonpos ht.le (by linarith))
  linarith

private lemma integral_rpow_mul_quintic_zero_five {x : ℝ} (hx : 0 < x) :
    (∫ t in (0 : ℝ)..5, (1 - t / 5) ^ 5 * t ^ x) =
      600 * (5 : ℝ) ^ x / ((x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) * (x + 6)) := by
  have hi : ∀ k : ℕ, IntervalIntegrable (fun t : ℝ ↦ t ^ (x + (k : ℝ))) volume 0 5 := fun k ↦
    intervalIntegral.intervalIntegrable_rpow' (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hev : (∫ t in (0 : ℝ)..5, (1 - t / 5) ^ 5 * t ^ x) =
      ∫ t in (0 : ℝ)..5,
        (t ^ (x + (0 : ℕ)) - t ^ (x + (1 : ℕ)) + (2 / 5 : ℝ) * t ^ (x + (2 : ℕ)) -
          (2 / 25 : ℝ) * t ^ (x + (3 : ℕ)) + (1 / 125 : ℝ) * t ^ (x + (4 : ℕ)) -
          (1 / 3125 : ℝ) * t ^ (x + (5 : ℕ))) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : t ≠ 0 := ht.1.ne'
    simp_rw [Real.rpow_add_natCast ht0]
    simp only [pow_zero, pow_one, mul_one]
    ring
  have hs1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (x + (0 : ℕ)) - t ^ (x + (1 : ℕ))) volume 0 5 :=
    (hi 0).sub (hi 1)
  have hs2 : IntervalIntegrable (fun t : ℝ ↦
      t ^ (x + (0 : ℕ)) - t ^ (x + (1 : ℕ)) + (2 / 5 : ℝ) * t ^ (x + (2 : ℕ))) volume 0 5 :=
    hs1.add ((hi 2).const_mul _)
  have hs3 : IntervalIntegrable (fun t : ℝ ↦
      t ^ (x + (0 : ℕ)) - t ^ (x + (1 : ℕ)) + (2 / 5 : ℝ) * t ^ (x + (2 : ℕ)) -
        (2 / 25 : ℝ) * t ^ (x + (3 : ℕ))) volume 0 5 :=
    hs2.sub ((hi 3).const_mul _)
  have hs4 : IntervalIntegrable (fun t : ℝ ↦
      t ^ (x + (0 : ℕ)) - t ^ (x + (1 : ℕ)) + (2 / 5 : ℝ) * t ^ (x + (2 : ℕ)) -
        (2 / 25 : ℝ) * t ^ (x + (3 : ℕ)) + (1 / 125 : ℝ) * t ^ (x + (4 : ℕ))) volume 0 5 :=
    hs3.add ((hi 4).const_mul _)
  rw [hev, intervalIntegral.integral_sub hs4 ((hi 5).const_mul _),
    intervalIntegral.integral_add hs3 ((hi 4).const_mul _),
    intervalIntegral.integral_sub hs2 ((hi 3).const_mul _),
    intervalIntegral.integral_add hs1 ((hi 2).const_mul _),
    intervalIntegral.integral_sub (hi 0) (hi 1)]
  simp only [intervalIntegral.integral_const_mul]
  have heval : ∀ k : ℕ, (∫ t in (0 : ℝ)..5, t ^ (x + (k : ℕ))) =
      (5 : ℝ) ^ x * (5 : ℝ) ^ (k + 1) / (x + (k + 1 : ℕ)) := fun k ↦ by
    rw [integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) k])),
      Real.zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]), sub_zero,
      show x + (k : ℕ) + 1 = x + ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add_natCast (by norm_num : (5 : ℝ) ≠ 0)]
  simp_rw [heval]
  push_cast
  have h1 : x + 1 ≠ 0 := by linarith
  have h2 : x + 2 ≠ 0 := by linarith
  have h3 : x + 3 ≠ 0 := by linarith
  have h4 : x + 4 ≠ 0 := by linarith
  have h5 : x + 5 ≠ 0 := by linarith
  have h6 : x + 6 ≠ 0 := by linarith
  field_simp [h1, h2, h3, h4, h5, h6]
  ring

private lemma gamma_add_one_ge_quintic_poly {x : ℝ} (hx : 0 < x) :
    600 * (5 : ℝ) ^ x / ((x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) * (x + 6)) ≤
      Real.Gamma (x + 1) := by
  have hx1 : 0 < x + 1 := by linarith
  have hconv : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ x) (Ioi 0) := by
    simpa [add_sub_cancel_right] using Real.GammaIntegral_convergent hx1
  rw [Real.Gamma_eq_integral hx1, add_sub_cancel_right]
  have hint_full : (∫ t in Ioc (0 : ℝ) 5, Real.exp (-t) * t ^ x) ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ x := by
    refine setIntegral_mono_set hconv ?_ (Eventually.of_forall Set.Ioc_subset_Ioi_self)
    change ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ Real.exp (-t) * t ^ x
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun t (ht : 0 < t) ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _)
  have hint_poly : (∫ t in (0 : ℝ)..5, (1 - t / 5) ^ 5 * t ^ x) ≤
      ∫ t in Ioc (0 : ℝ) 5, Real.exp (-t) * t ^ x := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t / 5) ^ 5 * t ^ x) (Icc 0 5) :=
      ((continuousOn_const.sub (continuousOn_id.div_const 5)).pow 5).mul
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hx.le)
    refine setIntegral_mono_on (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hconv.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht.1.le _)
    have h1 : 0 ≤ 1 - t / 5 := by linarith [ht.2]
    have h2 : 1 - t / 5 ≤ Real.exp (-t / 5) := by linarith [Real.add_one_le_exp (-t / 5)]
    calc (1 - t / 5) ^ 5 ≤ Real.exp (-t / 5) ^ 5 := pow_le_pow_left₀ h1 h2 5
      _ = Real.exp ((5 : ℕ) * (-t / 5)) := (Real.exp_nat_mul (-t / 5) 5).symm
      _ = Real.exp (-t) := by congr 1; push_cast; ring
  exact (integral_rpow_mul_quintic_zero_five hx).symm.trans_le (hint_poly.trans hint_full)

private lemma gamma_ge_of_rpow_five_ge {x b : ℝ} (hx : 0 < x) (hb : b ≤ (5 : ℝ) ^ x) :
    600 * b / (x * (x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) * (x + 6)) ≤
      Real.Gamma x := by
  have hrec := Real.Gamma_add_one hx.ne'
  have hpoly := gamma_add_one_ge_quintic_poly hx
  have hden : 0 < (x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) * (x + 6) := by positivity
  have hnum : 600 * b / ((x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) * (x + 6)) ≤
      x * Real.Gamma x := by
    rw [← hrec]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hden.le).trans
      hpoly
  rw [div_le_iff₀ (by positivity)]
  calc 600 * b
      ≤ (x * Real.Gamma x) * ((x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) * (x + 6)) :=
        (div_le_iff₀ hden).mp hnum
    _ = Real.Gamma x * (x * (x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) * (x + 6)) := by ring

private lemma gamma_one_ninth_bounds :
    11 / 2 ≤ Real.Gamma ((1 : ℝ) / 9) ∧ Real.Gamma ((1 : ℝ) / 9) ≤ 19 / 2 := by
  refine ⟨?_, (gamma_le_one_div_add_half (by norm_num) (by norm_num)).trans (by norm_num)⟩
  have h5 : (1 : ℝ) ≤ (5 : ℝ) ^ ((1 : ℝ) / 9) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  exact (by norm_num : (11 : ℝ) / 2 ≤ 600 * 1 /
      ((1 / 9 : ℝ) * (1 / 9 + 1) * (1 / 9 + 2) * (1 / 9 + 3) * (1 / 9 + 4) *
        (1 / 9 + 5) * (1 / 9 + 6))).trans (gamma_ge_of_rpow_five_ge (by norm_num) h5)

private lemma gamma_one_third_bounds :
    19 / 10 ≤ Real.Gamma ((1 : ℝ) / 3) ∧ Real.Gamma ((1 : ℝ) / 3) ≤ 7 / 2 := by
  refine ⟨?_, (gamma_le_one_div_add_half (by norm_num) (by norm_num)).trans (by norm_num)⟩
  have h5 : (5 : ℝ) / 3 ≤ (5 : ℝ) ^ ((1 : ℝ) / 3) := by
    refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Real.rpow_nonneg (by norm_num) _) ?_
    rw [← Real.rpow_natCast ((5 : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (by norm_num : (19 : ℝ) / 10 ≤ 600 * (5 / 3) /
      ((1 / 3 : ℝ) * (1 / 3 + 1) * (1 / 3 + 2) * (1 / 3 + 3) * (1 / 3 + 4) *
        (1 / 3 + 5) * (1 / 3 + 6))).trans (gamma_ge_of_rpow_five_ge (by norm_num) h5)

private lemma gamma_four_ninths_ge : 7 / 5 ≤ Real.Gamma ((4 : ℝ) / 9) := by
  have h5 : (2 : ℝ) ≤ (5 : ℝ) ^ ((4 : ℝ) / 9) := by
    refine le_of_pow_le_pow_left₀ (by decide : 9 ≠ 0) (Real.rpow_nonneg (by norm_num) _) ?_
    rw [← Real.rpow_natCast ((5 : ℝ) ^ ((4 : ℝ) / 9)) 9, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (by norm_num : (7 : ℝ) / 5 ≤ 600 * 2 /
      ((4 / 9 : ℝ) * (4 / 9 + 1) * (4 / 9 + 2) * (4 / 9 + 3) * (4 / 9 + 4) *
        (4 / 9 + 5) * (4 / 9 + 6))).trans (gamma_ge_of_rpow_five_ge (by norm_num) h5)

private lemma gamma_seven_ninths_le : Real.Gamma ((7 : ℝ) / 9) ≤ 2 :=
  (gamma_le_one_div_add_half (by norm_num) (by norm_num)).trans (by norm_num)

private lemma gamma_five_sixths_ge : 13 / 20 ≤ Real.Gamma ((5 : ℝ) / 6) := by
  have h5 : (7 : ℝ) / 2 ≤ (5 : ℝ) ^ ((5 : ℝ) / 6) := by
    refine le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (Real.rpow_nonneg (by norm_num) _) ?_
    rw [← Real.rpow_natCast ((5 : ℝ) ^ ((5 : ℝ) / 6)) 6, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (by norm_num : (13 : ℝ) / 20 ≤ 600 * (7 / 2) /
      ((5 / 6 : ℝ) * (5 / 6 + 1) * (5 / 6 + 2) * (5 / 6 + 3) * (5 / 6 + 4) *
        (5 / 6 + 5) * (5 / 6 + 6))).trans (gamma_ge_of_rpow_five_ge (by norm_num) h5)

private lemma gamma_two_thirds_ge : 3 / 4 ≤ Real.Gamma ((2 : ℝ) / 3) := by
  have h5 : (5 : ℝ) / 2 ≤ (5 : ℝ) ^ ((2 : ℝ) / 3) := by
    refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Real.rpow_nonneg (by norm_num) _) ?_
    rw [← Real.rpow_natCast ((5 : ℝ) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact (by norm_num : (3 : ℝ) / 4 ≤ 600 * (5 / 2) /
      ((2 / 3 : ℝ) * (2 / 3 + 1) * (2 / 3 + 2) * (2 / 3 + 3) * (2 / 3 + 4) *
        (2 / 3 + 5) * (2 / 3 + 6))).trans (gamma_ge_of_rpow_five_ge (by norm_num) h5)

private lemma gamma_one_half_gt : 3 / 2 < Real.Gamma ((1 : ℝ) / 2) := by
  rw [Real.Gamma_one_half_eq]
  refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt Real.pi_pos.le]
  linarith [Real.pi_gt_three]

/-! ### 3. Contraction Bound and Hypothesis Estimates for Section 4 -/

private lemma example_boundaryConst_bounds :
    0 < nonlocalBoundaryConst exampleOrder exampleType 0
        (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) (fun _ : Fin 1 ↦ (2 / 5 : ℝ)) ∧
      nonlocalBoundaryConst exampleOrder exampleType 0
        (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) (fun _ : Fin 1 ↦ (2 / 5 : ℝ)) < 2 / 5 := by
  rw [nonlocalBoundaryConst_def, Fin.sum_univ_one]
  have hγ : hilferOrderParam exampleOrder exampleType = 1 / 2 := exampleParam_eq
  rw [hγ, sub_zero, show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num]
  have hG : 0 < Real.Gamma ((1 : ℝ) / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hlt : ((2 : ℝ) / 3) ^ (-(1 / 2 : ℝ)) < Real.Gamma ((1 : ℝ) / 2) := by
    rw [Real.Gamma_one_half_eq]
    refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt Real.pi_pos.le, ← Real.rpow_natCast (((2 : ℝ) / 3) ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul (by norm_num)]
    norm_num
    linarith [Real.pi_gt_three]
  refine ⟨by positivity, ?_⟩
  have hdiv : ((2 : ℝ) / 3) ^ (-(1 / 2 : ℝ)) / Real.Gamma ((1 : ℝ) / 2) < 1 :=
    (div_lt_one hG).mpr hlt
  linarith

private lemma example_weight_Lp_le :
    (∫ s in (0 : ℝ)..1, exampleWeight s ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) ≤ 3 / 64 := by
  have hint : (∫ s in (0 : ℝ)..1, exampleWeight s ^ (4 : ℝ)) =
      ((1 / 16 : ℝ) ^ (4 : ℝ)) * (1 / 5) := by
    have hcongr : (∫ s in (0 : ℝ)..1, exampleWeight s ^ (4 : ℝ)) =
        ∫ s in (0 : ℝ)..1, ((1 / 16 : ℝ) ^ (4 : ℝ)) * s ^ (4 : ℝ) := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [exampleWeight_apply, Real.mul_rpow (by norm_num) hs.1.le]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
      Real.one_rpow, Real.zero_rpow (by norm_num), sub_zero]
    norm_num
  rw [hint, Real.mul_rpow (by positivity) (by norm_num)]
  have h16 : (((1 / 16 : ℝ) ^ (4 : ℝ)) ^ (1 / (4 : ℝ))) = 1 / 16 := by
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  have h5 : (1 / 5 : ℝ) ^ (1 / (4 : ℝ)) ≤ 3 / 4 := by
    refine le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num) ?_
    rw [← Real.rpow_natCast ((1 / 5 : ℝ) ^ (1 / (4 : ℝ))) 4, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h16]
  linarith

private lemma example_betaLambda_expr_rpow_le :
    (Real.Gamma ((4 / 3 : ℝ) * (1 / 3 - 1) + 1) * Real.Gamma ((4 / 3 : ℝ) * (1 / 2 - 1) + 1) /
      Real.Gamma ((4 / 3 : ℝ) * (1 / 3 + 1 / 2 - 2) + 2)) ^ (1 / (4 / 3 : ℝ)) ≤ 11 := by
  have h1 : (4 / 3 : ℝ) * (1 / 3 - 1) + 1 = 1 / 9 := by norm_num
  have h2 : (4 / 3 : ℝ) * (1 / 2 - 1) + 1 = 1 / 3 := by norm_num
  have h3 : (4 / 3 : ℝ) * (1 / 3 + 1 / 2 - 2) + 2 = 4 / 9 := by norm_num
  rw [h1, h2, h3]
  have hratio : Real.Gamma ((1 : ℝ) / 9) * Real.Gamma ((1 : ℝ) / 3) /
      Real.Gamma ((4 : ℝ) / 9) ≤ 95 / 4 := by
    have hnum : Real.Gamma ((1 : ℝ) / 9) * Real.Gamma ((1 : ℝ) / 3) ≤ (19 / 2) * (7 / 2) :=
      mul_le_mul gamma_one_ninth_bounds.2 gamma_one_third_bounds.2
        (Real.Gamma_pos_of_pos (by norm_num)).le (by norm_num)
    rw [div_le_iff₀ (Real.Gamma_pos_of_pos (by norm_num))]
    nlinarith [gamma_four_ninths_ge]
  refine (Real.rpow_le_rpow (by positivity) hratio (by norm_num)).trans ?_
  refine le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num) ?_
  rw [← Real.rpow_natCast ((95 / 4 : ℝ) ^ (1 / (4 / 3 : ℝ))) 4, ← Real.rpow_mul (by norm_num),
    show 1 / (4 / 3 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

private lemma example_betaDelta_expr_rpow_le :
    (Real.Gamma ((4 / 3 : ℝ) * (1 / 3 - 1 / 2) + 1) * Real.Gamma ((4 / 3 : ℝ) * (1 / 2 - 1) + 1) /
      Real.Gamma ((4 / 3 : ℝ) * (1 / 3 - 1) + 2)) ^ (1 / (4 / 3 : ℝ)) ≤ 7 := by
  have h1 : (4 / 3 : ℝ) * (1 / 3 - 1 / 2) + 1 = 7 / 9 := by norm_num
  have h2 : (4 / 3 : ℝ) * (1 / 2 - 1) + 1 = 1 / 3 := by norm_num
  have h3 : (4 / 3 : ℝ) * (1 / 3 - 1) + 2 = 1 / 9 + 1 := by norm_num
  rw [h1, h2, h3, Real.Gamma_add_one (by norm_num : (1 : ℝ) / 9 ≠ 0)]
  have hratio : Real.Gamma ((7 : ℝ) / 9) * Real.Gamma ((1 : ℝ) / 3) /
      ((1 / 9 : ℝ) * Real.Gamma ((1 : ℝ) / 9)) ≤ 126 / 11 := by
    have hnum : Real.Gamma ((7 : ℝ) / 9) * Real.Gamma ((1 : ℝ) / 3) ≤ 2 * (7 / 2) :=
      mul_le_mul gamma_seven_ninths_le gamma_one_third_bounds.2
        (Real.Gamma_pos_of_pos (by norm_num)).le (by norm_num)
    have hden : 0 < (1 / 9 : ℝ) * Real.Gamma ((1 : ℝ) / 9) :=
      mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by norm_num))
    rw [div_le_iff₀ hden]
    nlinarith [gamma_one_ninth_bounds.1]
  refine (Real.rpow_le_rpow (by positivity) hratio (by norm_num)).trans ?_
  refine le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num) ?_
  rw [← Real.rpow_natCast ((126 / 11 : ℝ) ^ (1 / (4 / 3 : ℝ))) 4, ← Real.rpow_mul (by norm_num),
    show 1 / (4 / 3 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

private lemma example_tau_rpow_le :
    ((2 / 3 : ℝ) - 0) ^ ((1 / 2 : ℝ) + 1 / 3 - 1 - 1 / 4) ≤ 3 / 2 := by
  rw [sub_zero, show (1 / 2 : ℝ) + 1 / 3 - 1 - 1 / 4 = -(5 / 12 : ℝ) by norm_num,
    Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), inv_div]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (5 : ℝ) / 12 ≤ 1)).trans_eq
    (Real.rpow_one _)

private lemma exampleNonlinearity_memWeightedContinuousOn_Icc_zero_one
    (w : C(Icc (0 : ℝ) 1, ℝ)) :
    MemWeightedContinuousOn (1 - exampleParam) 0 1
      (fun s ↦ exampleNonlinearity s (weightedLift exampleParam 0 1 w s)) := by
  rw [exampleParam_eq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  let g : ℝ → ℝ := fun s ↦
    if hs : s ∈ Ioc (0 : ℝ) 1 then
      (1 / 16 : ℝ) * s ^ ((3 : ℝ) / 2) * Real.sin |weightedLift (1 / 2) 0 1 w s|
    else 0
  have hg_Ioc : ContinuousOn g (Ioc (0 : ℝ) 1) := by
    have hbase : ContinuousOn
        (fun s : ℝ ↦ (1 / 16 : ℝ) * s ^ ((3 : ℝ) / 2) *
          Real.sin |weightedLift (1 / 2) 0 1 w s|) (Ioc (0 : ℝ) 1) :=
      ((continuousOn_const.mul
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num))).mul
        (Real.continuous_sin.comp_continuousOn
          ((memWeightedContinuousOn_weightedLift (1 / 2) 0 1 w).continuousOn_Ioc.abs)))
    exact hbase.congr fun s hs ↦ dite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot
  have hg_zero : ContinuousWithinAt g (Icc (0 : ℝ) 1) 0 := by
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hg0 : g 0 = 0 := dite_eq_right_iff.mpr fun h ↦ absurd h (by simp)
    rw [hg0]
    refine squeeze_zero' ?_ ?_ (by
      have hlim : Tendsto (fun s : ℝ ↦ (1 / 16 : ℝ) * s ^ ((3 : ℝ) / 2)) (𝓝 0)
          (𝓝 ((1 / 16 : ℝ) * (0 : ℝ) ^ ((3 : ℝ) / 2))) :=
        tendsto_const_nhds.mul ((Real.continuous_rpow_const (by norm_num)).continuousAt.tendsto)
      rw [Real.zero_rpow (by norm_num), mul_zero] at hlim
      exact hlim.mono_left nhdsWithin_le_nhds)
    · exact Eventually.of_forall fun _ ↦ norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with s (hs0 : s ∈ Icc (0 : ℝ) 1)
      by_cases hs : s ∈ Ioc (0 : ℝ) 1
      · simp only [sub_zero, Real.norm_eq_abs, g, hs, ↓reduceDIte]
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16),
          abs_of_nonneg (Real.rpow_nonneg hs0.1 _)]
        exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (Real.rpow_nonneg hs0.1 _))
          (Real.abs_sin_le_one _)
      · simp only [sub_zero, Real.norm_eq_abs, g, hs, ↓reduceDIte, abs_zero]
        exact mul_nonneg (by norm_num) (Real.rpow_nonneg hs0.1 _)
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · exact hg_zero
    · have hnhds : Ioc (0 : ℝ) 1 ∈ 𝓝[Icc (0 : ℝ) 1] s :=
        mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hs_pos, fun x hx ↦ ⟨hx.1, hx.2.2⟩⟩
      exact (hg_Ioc.continuousWithinAt ⟨hs_pos, hs.2⟩).mono_of_mem_nhdsWithin hnhds
  refine ⟨g, hg_cont, fun s hs ↦ ?_⟩
  simp only [g, hs, ↓reduceDIte, sub_zero, smul_eq_mul, exampleNonlinearity_apply]
  have hrpow : s ^ ((1 : ℝ) / 2) * s = s ^ ((3 : ℝ) / 2) := by
    conv_lhs => rhs; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs.1, show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num]
  calc (1 / 16 : ℝ) * s ^ ((3 : ℝ) / 2) * Real.sin |weightedLift (1 / 2) 0 1 w s|
      = (1 / 16 : ℝ) * (s ^ ((1 : ℝ) / 2) * s) * Real.sin |weightedLift (1 / 2) 0 1 w s| := by
        rw [hrpow]
    _ = s ^ ((1 : ℝ) / 2) * ((1 / 16 : ℝ) * s * Real.sin |weightedLift (1 / 2) 0 1 w s|) := by
        ring

private lemma exampleNonlinearity_mnc_bound
    (Bstar : Set ℝ) (hBstar : Bornology.IsBounded Bstar)
    (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0,
      Bornology.IsBounded
        {y | ∃ u ∈ Ioc (0 : ℝ) 1 ∩ Metric.closedBall s r, ∃ x ∈ Bstar,
          exampleNonlinearity u x = y} ∧
      kuratowskiMeasure
        {y | ∃ u ∈ Ioc (0 : ℝ) 1 ∩ Metric.closedBall s r, ∃ x ∈ Bstar,
          exampleNonlinearity u x = y} ≤
          exampleWeight s * kuratowskiMeasure Bstar + ε := by
  have hbdd : Bornology.IsBounded
      {y | ∃ u ∈ Ioc (0 : ℝ) 1 ∩ Metric.closedBall s 1, ∃ x ∈ Bstar,
        exampleNonlinearity u x = y} := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1 / 16, ?_⟩
    rintro _ ⟨u, hu, x, _, rfl⟩
    rw [Real.norm_eq_abs, exampleNonlinearity_apply, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16), abs_of_pos hu.1.1]
    calc (1 / 16 : ℝ) * u * |Real.sin (|x|)|
        ≤ (1 / 16 : ℝ) * 1 * 1 := mul_le_mul
          (mul_le_mul_of_nonneg_left hu.1.2 (by norm_num))
          (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
      _ = 1 / 16 := by ring
  refine ⟨1, zero_lt_one, hbdd, ?_⟩
  rw [kuratowskiMeasure_eq_zero_of_properSpace hbdd]
  have hw_nn : 0 ≤ exampleWeight s := by rw [exampleWeight_apply]; linarith [hs.1]
  have hkm_nn : 0 ≤ kuratowskiMeasure Bstar := kuratowskiMeasure_nonneg hBstar
  nlinarith


/-! ### 4. Extension to $[0, 2]$, Contraction Bound $\mathcal{G} < 1$, and Hypotheses -/

private lemma exampleNonlinearity_continuousOn_zero_two (w : C(Icc (0 : ℝ) 1, ℝ)) :
    ContinuousOn (fun s ↦ exampleNonlinearity s (weightedLift exampleParam 0 1 w s))
      (Icc (0 : ℝ) 2) := by
  rw [exampleParam_eq]
  intro s hs
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    simp only [exampleNonlinearity_apply, mul_zero, zero_mul, sub_zero, Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ (by
      have hlim : Tendsto (fun t : ℝ ↦ (1 / 16 : ℝ) * t) (𝓝 0) (𝓝 ((1 / 16 : ℝ) * 0)) :=
        tendsto_const_nhds.mul continuous_id.continuousAt.tendsto
      rw [mul_zero] at hlim
      exact hlim.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ Icc (0 : ℝ) 2)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16), abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (mul_nonneg (by norm_num) ht.1) (Real.abs_sin_le_one _)
  · have hwl_Ioi : ContinuousOn (weightedLift (1 / 2) 0 1 w) (Ioi (0 : ℝ)) := by
      have hbase : ContinuousOn
          (fun t : ℝ ↦ (t - 0) ^ ((1 : ℝ) / 2 - 1) * w (clampIcc zero_le_one t)) (Ioi (0 : ℝ)) :=
        ((continuousOn_id.sub continuousOn_const).rpow_const fun t (ht : t ∈ Ioi (0 : ℝ)) ↦
          Or.inl (sub_pos.mpr ht).ne').mul
          (w.continuous.comp (Continuous.subtype_mk
            (continuous_const.max (continuous_const.min continuous_id)) _)).continuousOn
      refine hbase.congr fun t (ht : 0 < t) ↦ ?_
      have hcond : (0 : ℝ) < t ∧ (0 : ℝ) ≤ 1 := ⟨ht, zero_le_one⟩
      have hcl : clampIcc zero_le_one t =
          ⟨min 1 t, le_min hcond.2 hcond.1.le, min_le_left _ _⟩ :=
        Subtype.ext (max_eq_right (le_min zero_le_one ht.le))
      rw [weightedLift_def]
      simp only [hcond, and_self, ↓reduceDIte, smul_eq_mul, hcl]
    have hwl_at : ContinuousAt (weightedLift (1 / 2) 0 1 w) s :=
      hwl_Ioi.continuousAt (Ioi_mem_nhds hs_pos)
    have hf_at : ContinuousAt
        (fun t ↦ exampleNonlinearity t (weightedLift (1 / 2) 0 1 w t)) s := by
      simp only [exampleNonlinearity_apply]
      exact (continuousAt_const.mul continuousAt_id).mul
        (Real.continuous_sin.continuousAt.comp (continuous_abs.continuousAt.comp hwl_at))
    exact hf_at.continuousWithinAt

private lemma exampleNonlinearity_memWeightedContinuousOn_Icc_zero_two
    (w : C(Icc (0 : ℝ) 1, ℝ)) :
    MemWeightedContinuousOn (1 - exampleParam) 0 2
      (fun s ↦ exampleNonlinearity s (weightedLift exampleParam 0 1 w s)) :=
  MemWeightedContinuousOn.of_continuousOn
    (by rw [exampleParam_eq]; norm_num)
    (exampleNonlinearity_continuousOn_zero_two w)

private lemma example_nonlocalContractionBound_lt_one :
    nonlocalContractionBound exampleOrder exampleType 0 1 (1 / 4) (3 / 4) 4 (4 / 3)
      (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) (fun _ : Fin 1 ↦ (2 / 5 : ℝ))
      ((∫ s in (0 : ℝ)..1, exampleWeight s ^ (4 : ℝ)) ^ (1 / (4 : ℝ))) < 1 := by
  rw [nonlocalContractionBound_def]
  dsimp only
  have hγ : hilferOrderParam exampleOrder exampleType = 1 / 2 := exampleParam_eq
  rw [Fin.sum_univ_one, hγ, exampleOrder_def, exampleType_def]
  set A := nonlocalBoundaryConst (1 / 3) (1 / 4) 0
    (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) (fun _ : Fin 1 ↦ (2 / 5 : ℝ))
  have hA_bnds : 0 < A ∧ A < 2 / 5 := by
    simpa [A, exampleOrder_def, exampleType_def] using example_boundaryConst_bounds
  have hBL : betaLambda (4 / 3) (1 / 3) (1 / 2) ^ (1 / (4 / 3 : ℝ)) ≤ 11 := by
    rw [betaLambda_def]
    exact example_betaLambda_expr_rpow_le
  have hBD : betaDelta (4 / 3) (1 / 3) (1 / 2) ^ (1 / (4 / 3 : ℝ)) ≤ 7 := by
    rw [betaDelta_def]
    exact example_betaDelta_expr_rpow_le
  have hG13 : 19 / 10 ≤ Real.Gamma ((1 : ℝ) / 3) := gamma_one_third_bounds.1
  have hG12 : 3 / 2 < Real.Gamma ((1 : ℝ) / 2) := gamma_one_half_gt
  have hG56 : 13 / 20 ≤ Real.Gamma ((5 : ℝ) / 6) := gamma_five_sixths_ge
  have h1γμ : (1 : ℝ) - 1 / 2 + 1 / 3 = 5 / 6 := by norm_num
  have h10 : (1 : ℝ) - 0 = 1 := sub_zero 1
  rw [h1γμ, h10, Real.one_rpow, mul_one, mul_one]
  have htau : ((2 : ℝ) / 3 - 0) ^ ((1 / 2 : ℝ) + 1 / 3 - 1 - 1 / 4) ≤ 3 / 2 :=
    example_tau_rpow_le
  have hlam : |(2 : ℝ) / 5| / Real.Gamma ((1 : ℝ) / 3) *
      ((2 / 3 : ℝ) - 0) ^ ((1 / 2 : ℝ) + 1 / 3 - 1 - 1 / 4) ≤ 6 / 19 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
    have hdiv : (2 / 5 : ℝ) / Real.Gamma ((1 : ℝ) / 3) ≤ 4 / 19 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have htau_nn : 0 ≤ ((2 : ℝ) / 3 - 0) ^ ((1 / 2 : ℝ) + 1 / 3 - 1 - 1 / 4) :=
      Real.rpow_nonneg (by norm_num) _
    nlinarith
  have habs_cdA : 3 / 5 ≤ |1 / 4 + 3 / 4 - A| := by
    rw [abs_of_pos (by linarith [hA_bnds.2])]
    linarith [hA_bnds.2]
  have hterm1 : betaLambda (4 / 3) (1 / 3) (1 / 2) ^ (1 / (4 / 3 : ℝ)) /
      (Real.Gamma ((1 : ℝ) / 2) * |1 / 4 + 3 / 4 - A|) *
      (|(2 : ℝ) / 5| / Real.Gamma ((1 : ℝ) / 3) *
        ((2 / 3 : ℝ) - 0) ^ ((1 / 2 : ℝ) + 1 / 3 - 1 - 1 / 4)) ≤ 4 := by
    have hden : 9 / 10 ≤ Real.Gamma ((1 : ℝ) / 2) * |1 / 4 + 3 / 4 - A| := by nlinarith
    have hquot : betaLambda (4 / 3) (1 / 3) (1 / 2) ^ (1 / (4 / 3 : ℝ)) /
        (Real.Gamma ((1 : ℝ) / 2) * |1 / 4 + 3 / 4 - A|) ≤ 110 / 9 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hlam_nn : 0 ≤ |(2 : ℝ) / 5| / Real.Gamma ((1 : ℝ) / 3) *
        ((2 / 3 : ℝ) - 0) ^ ((1 / 2 : ℝ) + 1 / 3 - 1 - 1 / 4) :=
      mul_nonneg (div_nonneg (abs_nonneg _) (by linarith)) (Real.rpow_nonneg (by norm_num) _)
    nlinarith
  have hterm2 : |(3 : ℝ) / 4| * betaDelta (4 / 3) (1 / 3) (1 / 2) ^ (1 / (4 / 3 : ℝ)) /
      (Real.Gamma ((1 : ℝ) / 2) * |1 / 4 + 3 / 4 - A| * Real.Gamma ((5 : ℝ) / 6)) ≤ 9 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    have h12 : 9 / 10 ≤ Real.Gamma ((1 : ℝ) / 2) * |1 / 4 + 3 / 4 - A| := by nlinarith
    have hden : 117 / 200 ≤
        Real.Gamma ((1 : ℝ) / 2) * |1 / 4 + 3 / 4 - A| * Real.Gamma ((5 : ℝ) / 6) := by
      nlinarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hterm3 : betaLambda (4 / 3) (1 / 3) (1 / 2) ^ (1 / (4 / 3 : ℝ)) /
      Real.Gamma ((1 : ℝ) / 3) ≤ 6 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hLp_nn : 0 ≤ (∫ s in (0 : ℝ)..1, exampleWeight s ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) :=
    Real.rpow_nonneg (intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
      Real.rpow_nonneg (by rw [exampleWeight_apply]; linarith [hs.1]) 4) _
  have hLp_le : (∫ s in (0 : ℝ)..1, exampleWeight s ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) ≤ 3 / 64 :=
    example_weight_Lp_le
  nlinarith

private lemma example_contractionHypotheses :
    HilferNonlocalContractionHypotheses exampleOrder exampleType 0 1 (1 / 4) (3 / 4) 4 (4 / 3)
      (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) (fun _ : Fin 1 ↦ (2 / 5 : ℝ))
      exampleNonlinearity exampleWeight where
  hμ₀ := by rw [exampleOrder_def]; norm_num
  hμ₁ := by rw [exampleOrder_def]; norm_num
  hν₀ := by rw [exampleType_def]; norm_num
  hν₁ := by rw [exampleType_def]; norm_num
  hab := zero_lt_one
  hτ k := by fin_cases k; exact ⟨by norm_num, by norm_num⟩
  hA := by
    have h := example_boundaryConst_bounds.2
    linarith
  hp := by rw [exampleOrder_def]; norm_num
  hq := by norm_num
  hpq := by norm_num
  hf_meas x := by
    simp only [exampleNonlinearity_apply]
    exact ((continuous_const.mul continuous_id).mul continuous_const).stronglyMeasurable
  hf_cont t _ := by
    simp only [exampleNonlinearity_apply]
    exact continuous_const.mul (Real.continuous_sin.comp continuous_abs)
  hf_ext w := ⟨2, by norm_num, exampleNonlinearity_memWeightedContinuousOn_Icc_zero_two w⟩
  hρ_nonneg s hs := by rw [exampleWeight_apply]; linarith [hs.1]
  hρ_int := by
    have hw_cont : ContinuousOn (fun s : ℝ ↦ exampleWeight s) (Icc 0 1) := by
      simp only [exampleWeight_apply]
      exact continuousOn_const.mul continuousOn_id
    exact (hw_cont.rpow_const fun _ _ ↦ Or.inr (by norm_num)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  hf_bound t ht x := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, exampleNonlinearity_apply, exampleWeight_apply,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16), abs_of_pos ht.1]
    have hsin : |Real.sin (|x|)| ≤ |x| := by
      have h := Real.abs_sin_le_abs (x := |x|)
      rwa [abs_abs] at h
    exact mul_le_mul_of_nonneg_left hsin (mul_nonneg (by norm_num) ht.1.le)
  hf_mnc := exampleNonlinearity_mnc_bound
  hG_lt := example_nonlocalContractionBound_lt_one

/-! ### 5. Hölder Regularity of Fixed-Point Profile and Theorem 4.1 Solution -/

private lemma isHolderOn_fixedPoint_profile {w : C(Icc (0 : ℝ) 1, ℝ)}
    (hw_fp : nonlocalProfileMap exampleOrder exampleType 0 1 (1 / 4) (3 / 4)
      (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) (fun _ : Fin 1 ↦ (2 / 5 : ℝ))
      exampleNonlinearity w = w) :
    ∃ Cw : ℝ, IsHolderOn (1 / 3) Cw 0 1 (fun t ↦ w (clampIcc zero_le_one t)) := by
  let φ : ℝ → ℝ := fun s ↦ exampleNonlinearity s (weightedLift exampleParam 0 1 w s)
  let c₀ : ℝ := hilferNonlocalInitVal exampleOrder exampleType 0 1 (1 / 4) (3 / 4)
    (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) (fun _ : Fin 1 ↦ (2 / 5 : ℝ))
    exampleNonlinearity (weightedLift exampleParam 0 1 w) / Real.Gamma ((1 : ℝ) / 2)
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    (exampleNonlinearity_continuousOn_zero_two w).mono (Icc_subset_Icc_right (by norm_num))
  have hφ_bdd : ∀ s ∈ Icc (0 : ℝ) 1, |φ s| ≤ 1 / 16 := fun s hs ↦ by
    dsimp only [φ]
    rw [exampleNonlinearity_apply, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16), abs_of_nonneg hs.1]
    calc (1 / 16 : ℝ) * s * |Real.sin (|weightedLift exampleParam 0 1 w s|)|
        ≤ (1 / 16 : ℝ) * 1 * 1 := mul_le_mul
          (mul_le_mul_of_nonneg_left hs.2 (by norm_num))
          (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
      _ = 1 / 16 := by ring
  have hIoc_eq : ∀ t ∈ Ioc (0 : ℝ) 1,
      w (clampIcc zero_le_one t) =
        c₀ + t ^ ((1 : ℝ) / 2) * riemannLiouvilleIntegral ((1 : ℝ) / 3) 0 φ t := by
    intro t ht
    have hfz : MemWeightedContinuousOn (1 - exampleParam) 0 1
        (fun s ↦ exampleNonlinearity s (weightedLift exampleParam 0 1 w s)) := by
      rw [exampleParam_def]
      exact memWeightedContinuousOn_f_weightedLift example_contractionHypotheses w
    have hT_mem : MemWeightedContinuousOn (1 - exampleParam) 0 1
        (hilferNonlocalOperator exampleOrder exampleType 0 1 (1 / 4) (3 / 4)
          (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) (fun _ : Fin 1 ↦ (2 / 5 : ℝ))
          exampleNonlinearity (weightedLift exampleParam 0 1 w)) := by
      rw [exampleParam_def]
      rw [exampleParam_def] at hfz
      exact memWeightedContinuousOn_hilferNonlocalOperator
        example_contractionHypotheses.hμ₀ example_contractionHypotheses.hμ₁
        example_contractionHypotheses.hν₀ hfz
    have hwp := weightedProfile_apply_Ioc hT_mem ht
    have hfp_t : weightedProfile exampleParam 0 1
        (hilferNonlocalOperator exampleOrder exampleType 0 1 (1 / 4) (3 / 4)
          (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) (fun _ : Fin 1 ↦ (2 / 5 : ℝ))
          exampleNonlinearity (weightedLift exampleParam 0 1 w))
        ⟨t, Ioc_subset_Icc_self ht⟩ = w ⟨t, Ioc_subset_Icc_self ht⟩ :=
      congrArg (fun u : C(Icc (0 : ℝ) 1, ℝ) ↦ u ⟨t, Ioc_subset_Icc_self ht⟩) hw_fp
    have hγ : hilferOrderParam exampleOrder exampleType = 1 / 2 := exampleParam_eq
    rw [clampIcc_of_mem_Ioc zero_le_one ht, ← hfp_t, hwp, hilferNonlocalOperator_def]
    dsimp only [c₀, φ]
    simp_rw [smul_eq_mul]
    rw [exampleParam_eq, hγ, exampleOrder_def, sub_zero,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num,
      mul_add]
    have hcancel : t ^ ((1 : ℝ) / 2) * t ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add ht.1, show (1 : ℝ) / 2 + -(1 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero]
    set init := hilferNonlocalInitVal (1 / 3) exampleType 0 1 (1 / 4) (3 / 4)
      (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) (fun _ : Fin 1 ↦ (2 / 5 : ℝ))
      exampleNonlinearity (weightedLift (1 / 2) 0 1 w)
    calc t ^ ((1 : ℝ) / 2) * (t ^ (-(1 / 2 : ℝ)) / Real.Gamma ((1 : ℝ) / 2) * init) +
          t ^ ((1 : ℝ) / 2) * riemannLiouvilleIntegral ((1 : ℝ) / 3) 0
            (fun s ↦ exampleNonlinearity s (weightedLift (1 / 2) 0 1 w s)) t
        = (t ^ ((1 : ℝ) / 2) * t ^ (-(1 / 2 : ℝ))) * (init / Real.Gamma ((1 : ℝ) / 2)) +
          t ^ ((1 : ℝ) / 2) * riemannLiouvilleIntegral ((1 : ℝ) / 3) 0
            (fun s ↦ exampleNonlinearity s (weightedLift (1 / 2) 0 1 w s)) t := by ring
      _ = init / Real.Gamma ((1 : ℝ) / 2) +
          t ^ ((1 : ℝ) / 2) * riemannLiouvilleIntegral ((1 : ℝ) / 3) 0
            (fun s ↦ exampleNonlinearity s (weightedLift (1 / 2) 0 1 w s)) t := by
          rw [hcancel, one_mul]
  have hIcc_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      w (clampIcc zero_le_one t) =
        c₀ + t ^ ((1 : ℝ) / 2) * riemannLiouvilleIntegral ((1 : ℝ) / 3) 0 φ t := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · have hlhs : Tendsto (fun s : ℝ ↦ w (clampIcc zero_le_one s)) (𝓝[>] 0)
          (𝓝 (w (clampIcc zero_le_one 0))) := by
        have hwc : Continuous (fun s : ℝ ↦ w (clampIcc zero_le_one s)) :=
          w.continuous.comp
            (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)
        exact hwc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hrhs_cont : ContinuousOn
          (fun s : ℝ ↦ c₀ + s ^ ((1 : ℝ) / 2) * riemannLiouvilleIntegral ((1 : ℝ) / 3) 0 φ s)
          (Icc 0 1) :=
        continuousOn_const.add
          ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)).mul
            (continuousOn_of_isHolderOn (by norm_num)
              (isHolderOn_riemannLiouvilleIntegral_one_third (by norm_num) hφ_cont hφ_bdd)))
      have hmem_Icc : Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
        mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, zero_lt_one, fun x hx ↦ ⟨hx.2.le, hx.1.le⟩⟩
      have hrhs : Tendsto
          (fun s : ℝ ↦ c₀ + s ^ ((1 : ℝ) / 2) * riemannLiouvilleIntegral ((1 : ℝ) / 3) 0 φ s)
          (𝓝[>] 0)
          (𝓝 (c₀ + (0 : ℝ) ^ ((1 : ℝ) / 2) * riemannLiouvilleIntegral ((1 : ℝ) / 3) 0 φ 0)) :=
        (hrhs_cont.continuousWithinAt ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin hmem_Icc
      have hev : (fun s : ℝ ↦ w (clampIcc zero_le_one s)) =ᶠ[𝓝[>] 0]
          fun s : ℝ ↦ c₀ + s ^ ((1 : ℝ) / 2) * riemannLiouvilleIntegral ((1 : ℝ) / 3) 0 φ s := by
        filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
        exact hIoc_eq s hs
      exact tendsto_nhds_unique hlhs (hrhs.congr' hev.symm)
    · exact hIoc_eq t ⟨ht_pos, ht.2⟩
  have hrl_hold := isHolderOn_riemannLiouvilleIntegral_one_third (by norm_num) hφ_cont hφ_bdd
  set C_rl := 6 * ((1 : ℝ) / 16) / Real.Gamma ((1 : ℝ) / 3)
  set M_rl := |riemannLiouvilleIntegral ((1 : ℝ) / 3) 0 φ 0| + C_rl
  have hM_rl_nn : 0 ≤ M_rl := add_nonneg (abs_nonneg _) hrl_hold.1
  have hrl_bdd : ∀ t ∈ Icc (0 : ℝ) 1, |riemannLiouvilleIntegral ((1 : ℝ) / 3) 0 φ t| ≤ M_rl := by
    intro t ht
    have hdiff := hrl_hold.2 0 ⟨le_rfl, zero_le_one⟩ t ht
    rw [sub_zero, abs_of_nonneg ht.1] at hdiff
    have ht13 : t ^ ((1 : ℝ) / 3) ≤ 1 :=
      (Real.rpow_le_rpow ht.1 ht.2 (by norm_num)).trans_eq (Real.one_rpow _)
    have htri := abs_add_le (riemannLiouvilleIntegral ((1 : ℝ) / 3) 0 φ 0)
      (riemannLiouvilleIntegral ((1 : ℝ) / 3) 0 φ t -
        riemannLiouvilleIntegral ((1 : ℝ) / 3) 0 φ 0)
    rw [add_sub_cancel] at htri
    calc |riemannLiouvilleIntegral ((1 : ℝ) / 3) 0 φ t|
        ≤ |riemannLiouvilleIntegral ((1 : ℝ) / 3) 0 φ 0| +
            |riemannLiouvilleIntegral ((1 : ℝ) / 3) 0 φ t -
              riemannLiouvilleIntegral ((1 : ℝ) / 3) 0 φ 0| := htri
      _ ≤ |riemannLiouvilleIntegral ((1 : ℝ) / 3) 0 φ 0| + C_rl * 1 := by
          nlinarith [hrl_hold.1]
      _ = M_rl := by ring
  have hprod := isHolderOn_mul isHolderOn_rpow_half hrl_hold zero_le_one
    (fun t ht ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg ht.1 _)]
      exact (Real.rpow_le_rpow ht.1 ht.2 (by norm_num)).trans_eq (Real.one_rpow _))
    hM_rl_nn hrl_bdd
  have hsum := isHolderOn_add (isHolderOn_const (1 / 3) 0 1 c₀) hprod
  refine ⟨0 + (1 * C_rl + M_rl * 1), hsum.1, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  dsimp only
  rw [hIcc_eq t₁ ht₁, hIcc_eq t₂ ht₂]
  exact hsum.2 t₁ ht₁ t₂ ht₂

private lemma isHolderOn_exampleNonlinearity_zero_two {w : C(Icc (0 : ℝ) 1, ℝ)} {Cw : ℝ}
    (hw_hold : IsHolderOn (1 / 3) Cw 0 1 (fun t ↦ w (clampIcc zero_le_one t))) :
    ∃ Cψ : ℝ, IsHolderOn (1 / 3) Cψ 0 2
      (fun s ↦ exampleNonlinearity s (weightedLift exampleParam 0 1 w s)) := by
  let wExt : ℝ → ℝ := fun t ↦ w (clampIcc zero_le_one t)
  have hwExt_hold2 : IsHolderOn (1 / 3) Cw 0 2 wExt := by
    refine ⟨hw_hold.1, fun t₁ _ t₂ _ ↦ ?_⟩
    have h1 := hw_hold.2 (clampIcc zero_le_one t₁ : ℝ)
      (clampIcc zero_le_one t₁).2 (clampIcc zero_le_one t₂ : ℝ) (clampIcc zero_le_one t₂).2
    have hcl_eq : ∀ t : ℝ, wExt (clampIcc zero_le_one t : ℝ) = wExt t := fun t ↦ by
      dsimp only [wExt]
      rw [clampIcc_of_mem_Icc zero_le_one (clampIcc zero_le_one t).2]
    change |wExt (clampIcc zero_le_one t₂ : ℝ) - wExt (clampIcc zero_le_one t₁ : ℝ)| ≤
        Cw * |(clampIcc zero_le_one t₂ : ℝ) - (clampIcc zero_le_one t₁ : ℝ)| ^ (1 / 3 : ℝ) at h1
    rw [hcl_eq t₁, hcl_eq t₂] at h1
    have hdist : |(clampIcc zero_le_one t₂ : ℝ) - (clampIcc zero_le_one t₁ : ℝ)| ≤ |t₂ - t₁| := by
      simp only [coe_clampIcc]
      rw [abs_le]
      constructor <;>
        cases le_total 1 t₁ <;> cases le_total 1 t₂ <;>
        cases le_total 0 (min 1 t₁) <;> cases le_total 0 (min 1 t₂) <;>
        simp_all <;>
        linarith [abs_nonneg (t₂ - t₁), le_abs_self (t₂ - t₁), neg_le_abs (t₂ - t₁)]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hdist (by norm_num)) hw_hold.1)
  have hwExt_bdd : ∀ t : ℝ, |wExt t| ≤ ‖w‖ := fun t ↦ w.norm_coe_le_norm (clampIcc zero_le_one t)
  have hhalf2 : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 2 →
      v ^ ((1 : ℝ) / 2) - u ^ ((1 : ℝ) / 2) ≤ 2 * (v - u) ^ ((1 : ℝ) / 3) := by
    intro u v hu huv hv
    have hsub := rpow_half_sub_le_rpow_one_third (by linarith : 0 ≤ u / 2)
      (by linarith : u / 2 ≤ v / 2) (by linarith : v / 2 ≤ 1)
    have hscale : ∀ x : ℝ, 0 ≤ x →
        (x / 2) ^ ((1 : ℝ) / 2) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ ((1 : ℝ) / 2) := by
      intro x hx
      rw [div_eq_mul_inv, Real.mul_rpow hx (by norm_num),
        ← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num)]
      ring_nf
    rw [hscale v (hu.trans huv), hscale u hu, ← mul_sub] at hsub
    rw [show v / 2 - u / 2 = (v - u) * 2⁻¹ by ring,
      Real.mul_rpow (sub_nonneg.mpr huv) (by norm_num),
      ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num),
      show (-1 : ℝ) * ((1 : ℝ) / 3) = -(1 / 3 : ℝ) by norm_num] at hsub
    have h2pos : 0 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have h2le : (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
        _ ≤ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
            have hinv : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [Real.rpow_neg (by norm_num), inv_eq_one_div]
              exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by norm_num) _)
                ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans_eq (Real.rpow_one 2))
            linarith
    have hrpow_nn : 0 ≤ (v - u) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (sub_nonneg.mpr huv) _
    have hdiff_nn : 0 ≤ v ^ ((1 : ℝ) / 2) - u ^ ((1 : ℝ) / 2) :=
      sub_nonneg.mpr (Real.rpow_le_rpow hu huv (by norm_num))
    nlinarith
  let ψ : ℝ → ℝ := fun s ↦ exampleNonlinearity s (weightedLift exampleParam 0 1 w s)
  have hψ_mono : ∀ s₁ s₂ : ℝ, s₁ ∈ Icc (0 : ℝ) 2 → s₂ ∈ Icc (0 : ℝ) 2 → s₁ ≤ s₂ →
      |ψ s₂ - ψ s₁| ≤ (1 / 8 + (1 / 8) * Cw + (1 / 8) * ‖w‖) * (s₂ - s₁) ^ ((1 : ℝ) / 3) := by
    intro s₁ s₂ hs₁ hs₂ hs12
    rcases hs12.eq_or_lt with rfl | hs_lt
    · simp
    rcases hs₁.1.eq_or_lt with rfl | hs₁_pos
    · have hψ0 : ψ 0 = 0 := by simp [ψ, exampleNonlinearity_apply]
      rw [hψ0, sub_zero, sub_zero]
      dsimp only [ψ]
      rw [exampleNonlinearity_apply, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16), abs_of_pos hs_lt]
      have hs₂_le : s₂ ≤ 2 * s₂ ^ ((1 : ℝ) / 3) := by
        calc s₂ = s₂ ^ ((2 : ℝ) / 3) * s₂ ^ ((1 : ℝ) / 3) := by
              rw [← Real.rpow_add hs_lt, show (2 : ℝ) / 3 + 1 / 3 = 1 by norm_num, Real.rpow_one]
          _ ≤ 2 * s₂ ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow hs_lt.le hs₂.2 (by norm_num)).trans
                ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (by norm_num : (2 : ℝ) / 3 ≤ 1)).trans_eq (Real.rpow_one 2)))
              (Real.rpow_nonneg hs_lt.le _)
      have hrpow_nn : 0 ≤ s₂ ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hs_lt.le _
      have hw_nn : 0 ≤ ‖w‖ := norm_nonneg w
      calc (1 / 16 : ℝ) * s₂ * |Real.sin (|weightedLift exampleParam 0 1 w s₂|)|
          ≤ (1 / 16 : ℝ) * s₂ * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        _ ≤ (1 / 8) * s₂ ^ ((1 : ℝ) / 3) := by linarith
        _ ≤ (1 / 8 + (1 / 8) * Cw + (1 / 8) * ‖w‖) * s₂ ^ ((1 : ℝ) / 3) := by
            nlinarith [hwExt_hold2.1]
    · have hs₂_pos : 0 < s₂ := hs₁_pos.trans hs_lt
      have hwl_eq : ∀ s : ℝ, 0 < s →
          weightedLift exampleParam 0 1 w s = s ^ (-(1 / 2 : ℝ)) * wExt s := by
        intro s hs
        have hcond : (0 : ℝ) < s ∧ (0 : ℝ) ≤ 1 := ⟨hs, zero_le_one⟩
        have hcl : clampIcc zero_le_one s =
            ⟨min 1 s, le_min hcond.2 hcond.1.le, min_le_left _ _⟩ :=
          Subtype.ext (max_eq_right (le_min zero_le_one hs.le))
        rw [weightedLift_def, exampleParam_eq]
        simp only [hcond, and_self, ↓reduceDIte, smul_eq_mul, sub_zero,
          show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num, hcl, wExt]
      dsimp only [ψ]
      rw [hwl_eq s₂ hs₂_pos, hwl_eq s₁ hs₁_pos,
        exampleNonlinearity_apply, exampleNonlinearity_apply]
      set u₂ := s₂ ^ (-(1 / 2 : ℝ)) * wExt s₂
      set u₁ := s₁ ^ (-(1 / 2 : ℝ)) * wExt s₁
      have hid : (1 / 16 : ℝ) * s₂ * Real.sin |u₂| - (1 / 16 : ℝ) * s₁ * Real.sin |u₁| =
          (1 / 16 : ℝ) * (s₂ - s₁) * Real.sin |u₂| +
            (1 / 16 : ℝ) * s₁ * (Real.sin |u₂| - Real.sin |u₁|) := by ring
      have ht1 : |(1 / 16 : ℝ) * (s₂ - s₁) * Real.sin (|u₂|)| ≤
          (1 / 8 : ℝ) * (s₂ - s₁) ^ ((1 : ℝ) / 3) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16),
          abs_of_pos (sub_pos.mpr hs_lt)]
        have hsub_le : s₂ - s₁ ≤ 2 * (s₂ - s₁) ^ ((1 : ℝ) / 3) := by
          calc s₂ - s₁ = (s₂ - s₁) ^ ((2 : ℝ) / 3) * (s₂ - s₁) ^ ((1 : ℝ) / 3) := by
                rw [← Real.rpow_add (sub_pos.mpr hs_lt),
                  show (2 : ℝ) / 3 + 1 / 3 = 1 by norm_num, Real.rpow_one]
            _ ≤ 2 * (s₂ - s₁) ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right
                ((Real.rpow_le_rpow (sub_nonneg.mpr hs_lt.le) (by linarith [hs₁.1, hs₂.2])
                  (by norm_num)).trans
                  ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
                    (by norm_num : (2 : ℝ) / 3 ≤ 1)).trans_eq (Real.rpow_one 2)))
                (Real.rpow_nonneg (sub_nonneg.mpr hs_lt.le) _)
        calc (1 / 16 : ℝ) * (s₂ - s₁) * |Real.sin (|u₂|)|
            ≤ (1 / 16 : ℝ) * (s₂ - s₁) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
          _ ≤ (1 / 8 : ℝ) * (s₂ - s₁) ^ ((1 : ℝ) / 3) := by linarith
      have hu_diff : |u₂ - u₁| ≤
          s₂ ^ (-(1 / 2 : ℝ)) * (Cw * (s₂ - s₁) ^ ((1 : ℝ) / 3)) +
            (s₁ ^ (-(1 / 2 : ℝ)) - s₂ ^ (-(1 / 2 : ℝ))) * ‖w‖ := by
        have hsplit : u₂ - u₁ =
            s₂ ^ (-(1 / 2 : ℝ)) * (wExt s₂ - wExt s₁) -
              (s₁ ^ (-(1 / 2 : ℝ)) - s₂ ^ (-(1 / 2 : ℝ))) * wExt s₁ := by
          dsimp only [u₂, u₁]; ring
        have hp_le : s₂ ^ (-(1 / 2 : ℝ)) ≤ s₁ ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hs₁_pos hs_lt.le (by norm_num)
        calc |u₂ - u₁|
            ≤ |s₂ ^ (-(1 / 2 : ℝ)) * (wExt s₂ - wExt s₁)| +
                |(s₁ ^ (-(1 / 2 : ℝ)) - s₂ ^ (-(1 / 2 : ℝ))) * wExt s₁| :=
              hsplit ▸ abs_sub _ _
          _ = s₂ ^ (-(1 / 2 : ℝ)) * |wExt s₂ - wExt s₁| +
                (s₁ ^ (-(1 / 2 : ℝ)) - s₂ ^ (-(1 / 2 : ℝ))) * |wExt s₁| := by
              rw [abs_mul, abs_mul,
                abs_of_nonneg (Real.rpow_nonneg hs₂_pos.le _),
                abs_of_nonneg (sub_nonneg.mpr hp_le)]
          _ ≤ s₂ ^ (-(1 / 2 : ℝ)) * (Cw * (s₂ - s₁) ^ ((1 : ℝ) / 3)) +
                (s₁ ^ (-(1 / 2 : ℝ)) - s₂ ^ (-(1 / 2 : ℝ))) * ‖w‖ := by
              have hwh := hwExt_hold2.2 s₁ hs₁ s₂ hs₂
              rw [abs_of_pos (sub_pos.mpr hs_lt)] at hwh
              exact add_le_add
                (mul_le_mul_of_nonneg_left hwh (Real.rpow_nonneg hs₂_pos.le _))
                (mul_le_mul_of_nonneg_left (hwExt_bdd s₁) (sub_nonneg.mpr hp_le))
      have ht2a : (1 / 16 : ℝ) * s₁ * (s₂ ^ (-(1 / 2 : ℝ)) * (Cw * (s₂ - s₁) ^ ((1 : ℝ) / 3))) ≤
          (1 / 8 : ℝ) * Cw * (s₂ - s₁) ^ ((1 : ℝ) / 3) := by
        have hs12_pow : s₁ * s₂ ^ (-(1 / 2 : ℝ)) ≤ 2 := by
          calc s₁ * s₂ ^ (-(1 / 2 : ℝ)) ≤ s₂ * s₂ ^ (-(1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right hs_lt.le (Real.rpow_nonneg hs₂_pos.le _)
            _ = s₂ ^ ((1 : ℝ) / 2) := by
                conv_lhs => lhs; rw [← Real.rpow_one s₂]
                rw [← Real.rpow_add hs₂_pos, show (1 : ℝ) + -(1 / 2 : ℝ) = 1 / 2 by norm_num]
            _ ≤ 2 := (Real.rpow_le_rpow hs₂_pos.le hs₂.2 (by norm_num)).trans
                ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans_eq (Real.rpow_one 2))
        have hfac_nn : 0 ≤ Cw * (s₂ - s₁) ^ ((1 : ℝ) / 3) :=
          mul_nonneg hwExt_hold2.1 (Real.rpow_nonneg (sub_nonneg.mpr hs_lt.le) _)
        calc (1 / 16 : ℝ) * s₁ * (s₂ ^ (-(1 / 2 : ℝ)) * (Cw * (s₂ - s₁) ^ ((1 : ℝ) / 3)))
            = (1 / 16 : ℝ) * (s₁ * s₂ ^ (-(1 / 2 : ℝ))) * (Cw * (s₂ - s₁) ^ ((1 : ℝ) / 3)) := by
              ring
          _ ≤ (1 / 16 : ℝ) * 2 * (Cw * (s₂ - s₁) ^ ((1 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs12_pow (by norm_num)) hfac_nn
          _ = (1 / 8 : ℝ) * Cw * (s₂ - s₁) ^ ((1 : ℝ) / 3) := by ring
      have ht2b : (1 / 16 : ℝ) * s₁ * ((s₁ ^ (-(1 / 2 : ℝ)) - s₂ ^ (-(1 / 2 : ℝ))) * ‖w‖) ≤
          (1 / 8 : ℝ) * ‖w‖ * (s₂ - s₁) ^ ((1 : ℝ) / 3) := by
        have hs1_sq : s₁ = s₁ ^ ((1 : ℝ) / 2) * s₁ ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add hs₁_pos, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
        have hs1_inv : s₁ ^ ((1 : ℝ) / 2) * s₁ ^ (-(1 / 2 : ℝ)) = 1 := by
          rw [← Real.rpow_add hs₁_pos, add_neg_cancel, Real.rpow_zero]
        have hs2_inv : s₂ ^ ((1 : ℝ) / 2) * s₂ ^ (-(1 / 2 : ℝ)) = 1 := by
          rw [← Real.rpow_add hs₂_pos, add_neg_cancel, Real.rpow_zero]
        have halg : s₁ * (s₁ ^ (-(1 / 2 : ℝ)) - s₂ ^ (-(1 / 2 : ℝ))) =
            (s₁ ^ ((1 : ℝ) / 2) * s₂ ^ (-(1 / 2 : ℝ))) *
              (s₂ ^ ((1 : ℝ) / 2) - s₁ ^ ((1 : ℝ) / 2)) := by
          calc s₁ * (s₁ ^ (-(1 / 2 : ℝ)) - s₂ ^ (-(1 / 2 : ℝ)))
              = s₁ ^ ((1 : ℝ) / 2) * (s₁ ^ ((1 : ℝ) / 2) * s₁ ^ (-(1 / 2 : ℝ))) -
                  s₁ ^ ((1 : ℝ) / 2) * s₁ ^ ((1 : ℝ) / 2) * s₂ ^ (-(1 / 2 : ℝ)) := by
                conv_lhs => lhs; rw [hs1_sq]
                ring
            _ = s₁ ^ ((1 : ℝ) / 2) * (s₂ ^ ((1 : ℝ) / 2) * s₂ ^ (-(1 / 2 : ℝ))) -
                  s₁ ^ ((1 : ℝ) / 2) * s₁ ^ ((1 : ℝ) / 2) * s₂ ^ (-(1 / 2 : ℝ)) := by
                rw [hs1_inv, hs2_inv]
            _ = (s₁ ^ ((1 : ℝ) / 2) * s₂ ^ (-(1 / 2 : ℝ))) *
                  (s₂ ^ ((1 : ℝ) / 2) - s₁ ^ ((1 : ℝ) / 2)) := by ring
        have hratio_le : s₁ ^ ((1 : ℝ) / 2) * s₂ ^ (-(1 / 2 : ℝ)) ≤ 1 := by
          calc s₁ ^ ((1 : ℝ) / 2) * s₂ ^ (-(1 / 2 : ℝ))
              ≤ s₂ ^ ((1 : ℝ) / 2) * s₂ ^ (-(1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hs₁_pos.le hs_lt.le (by norm_num))
                  (Real.rpow_nonneg hs₂_pos.le _)
            _ = 1 := hs2_inv
        have hdiff_half := hhalf2 s₁ s₂ hs₁_pos.le hs_lt.le hs₂.2
        have hdiff_nn : 0 ≤ s₂ ^ ((1 : ℝ) / 2) - s₁ ^ ((1 : ℝ) / 2) :=
          sub_nonneg.mpr (Real.rpow_le_rpow hs₁_pos.le hs_lt.le (by norm_num))
        calc (1 / 16 : ℝ) * s₁ * ((s₁ ^ (-(1 / 2 : ℝ)) - s₂ ^ (-(1 / 2 : ℝ))) * ‖w‖)
            = (1 / 16 : ℝ) * (s₁ ^ ((1 : ℝ) / 2) * s₂ ^ (-(1 / 2 : ℝ))) *
                (s₂ ^ ((1 : ℝ) / 2) - s₁ ^ ((1 : ℝ) / 2)) * ‖w‖ := by
              rw [mul_assoc (1 / 16 : ℝ) s₁ _, ← mul_assoc s₁ _ ‖w‖, halg]; ring
          _ ≤ (1 / 16 : ℝ) * 1 * (2 * (s₂ - s₁) ^ ((1 : ℝ) / 3)) * ‖w‖ := by
              have h1 : (1 / 16 : ℝ) * (s₁ ^ ((1 : ℝ) / 2) * s₂ ^ (-(1 / 2 : ℝ))) *
                  (s₂ ^ ((1 : ℝ) / 2) - s₁ ^ ((1 : ℝ) / 2)) ≤
                  (1 / 16 : ℝ) * 1 * (2 * (s₂ - s₁) ^ ((1 : ℝ) / 3)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hratio_le (by norm_num))
                  hdiff_half hdiff_nn (by norm_num)
              exact mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
          _ = (1 / 8 : ℝ) * ‖w‖ * (s₂ - s₁) ^ ((1 : ℝ) / 3) := by ring
      have ht2 : |(1 / 16 : ℝ) * s₁ * (Real.sin (|u₂|) - Real.sin (|u₁|))| ≤
          ((1 / 8) * Cw + (1 / 8) * ‖w‖) * (s₂ - s₁) ^ ((1 : ℝ) / 3) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16), abs_of_pos hs₁_pos]
        have hsin_lip : |Real.sin (|u₂|) - Real.sin (|u₁|)| ≤ |u₂ - u₁| :=
          (Real.abs_sin_sub_sin_le |u₂| |u₁|).trans (abs_abs_sub_abs_le_abs_sub u₂ u₁)
        calc (1 / 16 : ℝ) * s₁ * |Real.sin (|u₂|) - Real.sin (|u₁|)|
            ≤ (1 / 16 : ℝ) * s₁ * |u₂ - u₁| :=
              mul_le_mul_of_nonneg_left hsin_lip (by positivity)
          _ ≤ (1 / 16 : ℝ) * s₁ *
                (s₂ ^ (-(1 / 2 : ℝ)) * (Cw * (s₂ - s₁) ^ ((1 : ℝ) / 3)) +
                  (s₁ ^ (-(1 / 2 : ℝ)) - s₂ ^ (-(1 / 2 : ℝ))) * ‖w‖) :=
              mul_le_mul_of_nonneg_left hu_diff (by positivity)
          _ = (1 / 16 : ℝ) * s₁ * (s₂ ^ (-(1 / 2 : ℝ)) * (Cw * (s₂ - s₁) ^ ((1 : ℝ) / 3))) +
                (1 / 16 : ℝ) * s₁ * ((s₁ ^ (-(1 / 2 : ℝ)) - s₂ ^ (-(1 / 2 : ℝ))) * ‖w‖) := by
              ring
          _ ≤ (1 / 8 : ℝ) * Cw * (s₂ - s₁) ^ ((1 : ℝ) / 3) +
                (1 / 8 : ℝ) * ‖w‖ * (s₂ - s₁) ^ ((1 : ℝ) / 3) := add_le_add ht2a ht2b
          _ = ((1 / 8) * Cw + (1 / 8) * ‖w‖) * (s₂ - s₁) ^ ((1 : ℝ) / 3) := by ring
      calc |(1 / 16 : ℝ) * s₂ * Real.sin (|u₂|) - (1 / 16 : ℝ) * s₁ * Real.sin (|u₁|)|
          ≤ |(1 / 16 : ℝ) * (s₂ - s₁) * Real.sin (|u₂|)| +
              |(1 / 16 : ℝ) * s₁ * (Real.sin (|u₂|) - Real.sin (|u₁|))| :=
            hid ▸ abs_add_le _ _
        _ ≤ (1 / 8 : ℝ) * (s₂ - s₁) ^ ((1 : ℝ) / 3) +
              ((1 / 8) * Cw + (1 / 8) * ‖w‖) * (s₂ - s₁) ^ ((1 : ℝ) / 3) :=
            add_le_add ht1 ht2
        _ = (1 / 8 + (1 / 8) * Cw + (1 / 8) * ‖w‖) * (s₂ - s₁) ^ ((1 : ℝ) / 3) := by ring
  refine ⟨1 / 8 + (1 / 8) * Cw + (1 / 8) * ‖w‖,
    by have := hwExt_hold2.1; have := norm_nonneg w; positivity, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  rcases le_total t₁ t₂ with h12 | h21
  · rw [abs_of_nonneg (sub_nonneg.mpr h12)]
    exact hψ_mono t₁ t₂ ht₁ ht₂ h12
  · rw [abs_sub_comm, abs_sub_comm t₂ t₁, abs_of_nonneg (sub_nonneg.mpr h21)]
    exact hψ_mono t₂ t₁ ht₂ ht₁ h21

/-- **Theorem 4.1 (, eq. (4.1))**: The nonlocal Hilfer fractional differential
problem with $\mu = 1 / 3$, $\nu = 1 / 4$, $a = 0$, $b = 1$, $c = 1 / 4$, $d = 3 / 4$, $m = 1$,
$\tau_1 = 2 / 3$, $\lambda_1 = 2 / 5$, and $f(t, x) = \frac{1}{16} t \sin |x|$ admits at least one
solution $z \in C_{1/2}^{1/2}([0, 1]; \mathbb{R}) \subseteq C_{1/2}^{1/3, 1/4}([0, 1]; \mathbb{R})$
under standard Lean axioms. -/
theorem exists_example_solution :
    ∃ z : ℝ → ℝ,
      IsHilferNonlocalSolution exampleOrder exampleType 0 1 (1 / 4) (3 / 4)
        (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) (fun _ : Fin 1 ↦ (2 / 5 : ℝ))
        exampleNonlinearity z ∧
      MemWeightedRiemannLiouvilleSpace exampleOrder exampleType 0 1 z ∧
      MemWeightedHilferSpace exampleOrder exampleType 0 1 z := by
  obtain ⟨w, hw_fp⟩ := exists_hilferNonlocalFixedPoint example_contractionHypotheses
  obtain ⟨Cw, hw_hold⟩ := isHolderOn_fixedPoint_profile hw_fp
  obtain ⟨Cψ, hψ_hold⟩ := isHolderOn_exampleNonlinearity_zero_two hw_hold
  have hψ0 : exampleNonlinearity 0 (weightedLift exampleParam 0 1 w 0) = 0 := by
    simp [exampleNonlinearity_apply]
  have hf_ext : ∃ b' > (1 : ℝ),
      MemWeightedContinuousOn (1 - exampleParam) 0 b'
        (fun s ↦ exampleNonlinearity s (weightedLift exampleParam 0 1 w s)) :=
    ⟨2, by norm_num, exampleNonlinearity_memWeightedContinuousOn_Icc_zero_two w⟩
  have hf_diff : ∀ t ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ
        (unitalRiemannLiouvilleIntegral (1 - exampleType * (1 - exampleOrder)) 0
          (fun s ↦ exampleNonlinearity s (weightedLift exampleParam 0 1 w s))) t := by
    intro t ht
    have hα : (1 : ℝ) - exampleType * (1 - exampleOrder) = 5 / 6 := by
      rw [exampleOrder_def, exampleType_def]; norm_num
    have heq :
        unitalRiemannLiouvilleIntegral (1 - exampleType * (1 - exampleOrder)) 0
          (fun s ↦ exampleNonlinearity s (weightedLift exampleParam 0 1 w s)) =
        riemannLiouvilleIntegral (5 / 6) 0
          (fun s ↦ exampleNonlinearity s (weightedLift exampleParam 0 1 w s)) := by
      ext x
      rw [hα, unitalRiemannLiouvilleIntegral_of_pos (by norm_num)]
    rw [heq]
    exact (hasDerivAt_riemannLiouvilleIntegral_five_sixths hψ_hold
      ⟨ht.1, ht.2.trans (by norm_num)⟩).differentiableAt
  have hf_deriv_mem :
      MemWeightedContinuousOn (1 - exampleParam) 0 1
        (riemannLiouvilleDerivGeneral (exampleType * (1 - exampleOrder)) 0
          (fun s ↦ exampleNonlinearity s (weightedLift exampleParam 0 1 w s))) := by
    rw [exampleParam_eq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show exampleType * (1 - exampleOrder) = 1 / 6 by
        rw [exampleOrder_def, exampleType_def]; norm_num]
    rw [exampleParam_eq] at hψ_hold hψ0
    exact memWeightedContinuousOn_riemannLiouvilleDeriv_one_sixth hψ_hold hψ0
  exact exists_hilferNonlocalSolution_of_fixedPoint
    example_contractionHypotheses hw_fp hf_ext hf_diff hf_deriv_mem

/-! ### 6. Joint-Inhabitation Witness for `HilferNonlocalHypotheses` -/

private lemma example_zero_type_contractionBound_lt_one :
    nonlocalContractionBound (1 / 2) 0 0 1 (1 / 4) (3 / 4) 4 (4 / 3)
      (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) (fun _ : Fin 1 ↦ (2 / 5 : ℝ))
      ((∫ s in (0 : ℝ)..1, exampleWeight s ^ (4 : ℝ)) ^ (1 / (4 : ℝ))) < 1 := by
  rw [nonlocalContractionBound_def]
  dsimp only
  have hγ : hilferOrderParam (1 / 2) 0 = 1 / 2 := by rw [hilferOrderParam_def]; norm_num
  rw [Fin.sum_univ_one, hγ]
  set A := nonlocalBoundaryConst (1 / 2) 0 0
    (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) (fun _ : Fin 1 ↦ (2 / 5 : ℝ))
  have hA_eq : A = nonlocalBoundaryConst exampleOrder exampleType 0
      (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) (fun _ : Fin 1 ↦ (2 / 5 : ℝ)) := by
    simp only [A, nonlocalBoundaryConst_def, hγ, ← exampleParam_def, exampleParam_eq]
  have hA_bnds : 0 < A ∧ A < 2 / 5 := hA_eq ▸ example_boundaryConst_bounds
  have hBL : betaLambda (4 / 3) (1 / 2) (1 / 2) ^ (1 / (4 / 3 : ℝ)) ≤ 9 := by
    rw [betaLambda_def, show (4 / 3 : ℝ) * (1 / 2 - 1) + 1 = 1 / 3 by norm_num,
      show (4 / 3 : ℝ) * (1 / 2 + 1 / 2 - 2) + 2 = 2 / 3 by norm_num]
    have hnum : Real.Gamma ((1 : ℝ) / 3) * Real.Gamma ((1 : ℝ) / 3) ≤ (7 / 2) * (7 / 2) :=
      mul_le_mul gamma_one_third_bounds.2 gamma_one_third_bounds.2
        (Real.Gamma_pos_of_pos (by norm_num)).le (by norm_num)
    have hratio : Real.Gamma ((1 : ℝ) / 3) * Real.Gamma ((1 : ℝ) / 3) /
        Real.Gamma ((2 : ℝ) / 3) ≤ 49 / 3 := by
      rw [div_le_iff₀ (Real.Gamma_pos_of_pos (by norm_num))]
      nlinarith [gamma_two_thirds_ge]
    refine (Real.rpow_le_rpow (by positivity) hratio (by norm_num)).trans ?_
    refine le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num) ?_
    rw [← Real.rpow_natCast ((49 / 3 : ℝ) ^ (1 / (4 / 3 : ℝ))) 4, ← Real.rpow_mul (by norm_num),
      show 1 / (4 / 3 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hBD : betaDelta (4 / 3) (1 / 2) (1 / 2) ^ (1 / (4 / 3 : ℝ)) ≤ 3 := by
    have hG13 : Real.Gamma ((1 : ℝ) / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hbd_eq : betaDelta (4 / 3) (1 / 2) (1 / 2) = 3 := by
      rw [betaDelta_def, show (4 / 3 : ℝ) * (1 / 2 - 1 / 2) + 1 = 1 by norm_num,
        show (4 / 3 : ℝ) * (1 / 2 - 1) + 1 = 1 / 3 by norm_num,
        show (4 / 3 : ℝ) * (1 / 2 - 1) + 2 = 1 / 3 + 1 by norm_num, Real.Gamma_one, one_mul,
        Real.Gamma_add_one (by norm_num : (1 : ℝ) / 3 ≠ 0), div_eq_mul_inv, mul_inv_rev,
        ← mul_assoc, mul_inv_cancel₀ hG13, one_mul]
      norm_num
    rw [hbd_eq]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (by norm_num : 1 / (4 / 3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 3)
  have hG12 : 3 / 2 < Real.Gamma ((1 : ℝ) / 2) := gamma_one_half_gt
  have h1γμ : (1 : ℝ) - 1 / 2 + 1 / 2 = 1 := by norm_num
  have h10 : (1 : ℝ) - 0 = 1 := sub_zero 1
  rw [h1γμ, h10, Real.Gamma_one, Real.one_rpow, mul_one, mul_one, mul_one]
  have htau : ((2 / 3 : ℝ) - 0) ^ ((1 / 2 : ℝ) + 1 / 2 - 1 - 1 / 4) ≤ 3 / 2 := by
    rw [sub_zero, show (1 / 2 : ℝ) + 1 / 2 - 1 - 1 / 4 = -(1 / 4 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), inv_div]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by norm_num : (1 : ℝ) / 4 ≤ 1)).trans_eq (Real.rpow_one _)
  have hlam : |(2 : ℝ) / 5| / Real.Gamma ((1 : ℝ) / 2) *
      ((2 / 3 : ℝ) - 0) ^ ((1 / 2 : ℝ) + 1 / 2 - 1 - 1 / 4) ≤ 2 / 5 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
    have hdiv : (2 / 5 : ℝ) / Real.Gamma ((1 : ℝ) / 2) ≤ 4 / 15 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have htau_nn : 0 ≤ ((2 / 3 : ℝ) - 0) ^ ((1 / 2 : ℝ) + 1 / 2 - 1 - 1 / 4) :=
      Real.rpow_nonneg (by norm_num) _
    nlinarith
  have habs_cdA : 3 / 5 ≤ |1 / 4 + 3 / 4 - A| := by
    rw [abs_of_pos (by linarith [hA_bnds.2])]
    linarith [hA_bnds.2]
  have hden : 9 / 10 ≤ Real.Gamma ((1 : ℝ) / 2) * |1 / 4 + 3 / 4 - A| := by nlinarith
  have hterm1 : betaLambda (4 / 3) (1 / 2) (1 / 2) ^ (1 / (4 / 3 : ℝ)) /
      (Real.Gamma ((1 : ℝ) / 2) * |1 / 4 + 3 / 4 - A|) *
      (|(2 : ℝ) / 5| / Real.Gamma ((1 : ℝ) / 2) *
        ((2 / 3 : ℝ) - 0) ^ ((1 / 2 : ℝ) + 1 / 2 - 1 - 1 / 4)) ≤ 4 := by
    have hquot : betaLambda (4 / 3) (1 / 2) (1 / 2) ^ (1 / (4 / 3 : ℝ)) /
        (Real.Gamma ((1 : ℝ) / 2) * |1 / 4 + 3 / 4 - A|) ≤ 10 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hlam_nn : 0 ≤ |(2 : ℝ) / 5| / Real.Gamma ((1 : ℝ) / 2) *
        ((2 / 3 : ℝ) - 0) ^ ((1 / 2 : ℝ) + 1 / 2 - 1 - 1 / 4) :=
      mul_nonneg (div_nonneg (abs_nonneg _) (by linarith)) (Real.rpow_nonneg (by norm_num) _)
    nlinarith
  have hterm2 : |(3 : ℝ) / 4| * betaDelta (4 / 3) (1 / 2) (1 / 2) ^ (1 / (4 / 3 : ℝ)) /
      (Real.Gamma ((1 : ℝ) / 2) * |1 / 4 + 3 / 4 - A|) ≤ 5 / 2 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hterm3 : betaLambda (4 / 3) (1 / 2) (1 / 2) ^ (1 / (4 / 3 : ℝ)) /
      Real.Gamma ((1 : ℝ) / 2) ≤ 6 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hLp_nn : 0 ≤ (∫ s in (0 : ℝ)..1, exampleWeight s ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) :=
    Real.rpow_nonneg (intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
      Real.rpow_nonneg (by rw [exampleWeight_apply]; linarith [hs.1]) 4) _
  have hLp_le : (∫ s in (0 : ℝ)..1, exampleWeight s ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) ≤ 3 / 64 :=
    example_weight_Lp_le
  nlinarith

/-- Joint-inhabitation witness for `HilferNonlocalHypotheses`: at $\mu = 1 / 2$, $\nu = 0$
($\gamma = 1 / 2$) on $E = \mathbb{R}$, the nontrivial nonlinearity
`exampleNonlinearity` ($\neq 0$) satisfies all hypotheses `(H1)`–`(H3)` simultaneously. -/
theorem example_hilferNonlocalHypotheses_zero_type :
    HilferNonlocalHypotheses (1 / 2) 0 0 1 (1 / 4) (3 / 4) 4 (4 / 3)
      (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) (fun _ : Fin 1 ↦ (2 / 5 : ℝ))
      exampleNonlinearity exampleWeight := by
  have hγ : hilferOrderParam (1 / 2) 0 = exampleParam := by
    rw [exampleParam_eq, hilferOrderParam_def]; norm_num
  have hA_eq : nonlocalBoundaryConst (1 / 2) 0 0
      (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) (fun _ : Fin 1 ↦ (2 / 5 : ℝ)) =
      nonlocalBoundaryConst exampleOrder exampleType 0
        (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) (fun _ : Fin 1 ↦ (2 / 5 : ℝ)) := by
    simp only [nonlocalBoundaryConst_def, hγ, ← exampleParam_def, exampleParam_eq]
  have hhasDeriv : ∀ w : C(Icc (0 : ℝ) 1, ℝ), ∀ t ∈ Ioc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s,
        exampleNonlinearity u (weightedLift exampleParam 0 1 w u))
        (exampleNonlinearity t (weightedLift exampleParam 0 1 w t)) t := by
    intro w t ht
    have hcont := exampleNonlinearity_continuousOn_zero_two w
    have ht_ab : t ∈ Ioo (0 : ℝ) 2 := ⟨ht.1, ht.2.trans_lt (by norm_num)⟩
    have hii : IntervalIntegrable
        (fun u ↦ exampleNonlinearity u (weightedLift exampleParam 0 1 w u)) volume 0 t :=
      (hcont.mono (by
        rw [uIcc_of_le ht.1.le]
        exact Icc_subset_Icc le_rfl (ht.2.trans (by norm_num)))).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hii
      ((hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht_ab)
      ((hcont.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds ht_ab))
  exact
    { hμ₀ := by norm_num
      hμ₁ := by norm_num
      hν₀ := le_rfl
      hν₁ := zero_le_one
      hab := zero_lt_one
      hτ := fun k ↦ by fin_cases k; exact ⟨by norm_num, by norm_num⟩
      hA := by have h := hA_eq ▸ example_boundaryConst_bounds.2; linarith
      hp := by norm_num
      hq := by norm_num
      hpq := by norm_num
      hf_meas := example_contractionHypotheses.hf_meas
      hf_cont := example_contractionHypotheses.hf_cont
      hf_ext := fun w ↦ by
        rw [hγ]
        exact example_contractionHypotheses.hf_ext w
      hρ_nonneg := example_contractionHypotheses.hρ_nonneg
      hρ_int := example_contractionHypotheses.hρ_int
      hf_bound := example_contractionHypotheses.hf_bound
      hf_mnc := exampleNonlinearity_mnc_bound
      hG_lt := example_zero_type_contractionBound_lt_one
      hf_diff := fun w t ht ↦ by
        rw [hγ, show (1 : ℝ) - 0 * (1 - 1 / 2) = 1 by norm_num]
        have hev : unitalRiemannLiouvilleIntegral 1 0
            (fun s ↦ exampleNonlinearity s (weightedLift exampleParam 0 1 w s)) =ᶠ[𝓝 t]
            fun s ↦ ∫ u in (0 : ℝ)..s,
              exampleNonlinearity u (weightedLift exampleParam 0 1 w u) := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
          rw [unitalRiemannLiouvilleIntegral_of_pos zero_lt_one, riemannLiouvilleIntegral_one,
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.1.le]
        rw [hev.differentiableAt_iff]
        exact (hhasDeriv w t (Ioo_subset_Ioc_self ht)).differentiableAt
      hf_deriv_mem := fun w ↦ by
        rw [hγ, show (0 : ℝ) * (1 - 1 / 2) = 0 by norm_num]
        refine (exampleNonlinearity_memWeightedContinuousOn_Icc_zero_one w).congr fun t ht ↦ ?_
        have hev : riemannLiouvilleIntegral 1 0
            (fun s ↦ exampleNonlinearity s (weightedLift exampleParam 0 1 w s)) =ᶠ[𝓝 t]
            fun s ↦ ∫ u in (0 : ℝ)..s,
              exampleNonlinearity u (weightedLift exampleParam 0 1 w u) := by
          filter_upwards [isOpen_Ioi.mem_nhds ht.1] with s hs
          rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hs.le]
        rw [riemannLiouvilleDerivGeneral_of_nonneg_of_lt_one (α := (0 : ℝ)) le_rfl zero_lt_one,
          riemannLiouvilleDeriv_def, sub_zero, hev.deriv_eq, (hhasDeriv w t ht).deriv] }

/-- Non-vacuity witness showing `exampleNonlinearity ≠ 0` and Theorem 3.3 produces a solution at
the joint-inhabitation witness `example_hilferNonlocalHypotheses_zero_type`. -/
theorem exists_example_zero_type_solution :
    exampleNonlinearity ≠ 0 ∧
      ∃ z : ℝ → ℝ,
        IsHilferNonlocalSolution (1 / 2) 0 0 1 (1 / 4) (3 / 4)
          (fun _ : Fin 1 ↦ (2 / 3 : ℝ)) (fun _ : Fin 1 ↦ (2 / 5 : ℝ))
          exampleNonlinearity z ∧
        MemWeightedRiemannLiouvilleSpace (1 / 2) 0 0 1 z ∧
        MemWeightedHilferSpace (1 / 2) 0 0 1 z := by
  refine ⟨fun h0 ↦ ?_, exists_hilferNonlocalSolution example_hilferNonlocalHypotheses_zero_type⟩
  have hv := congrFun (congrFun h0 1) 1
  simp only [exampleNonlinearity_apply, mul_one, abs_one, Pi.zero_apply] at hv
  have hsin : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  linarith

end Papers.arxiv_1909_13679
