module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alaa H. El-Qadeem, Mohamed A. Mamon, "Upper
   bound of second Hankel determinant of subclass of bi-univalent functions defined by
   subordination", arXiv:1908.07350v1, https://arxiv.org/abs/1908.07350. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.BiUnivalent
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel

import PaperLib.Analysis.UnivalentFunctions.BoundedTurning
import PaperLib.Analysis.UnivalentFunctions.FeketeSzego
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Definitions, Special Subclasses, and Nontrivial Witnesses for `arXiv:1908.07350v1`

This module defines the standing target-symbol class `IsSymmetricCaratheodorySymbol`, the
differential-difference subordination operator `biSubordTransform`, the bi-univalent subordination
class `IsBiUnivalentSubord` ($\mathcal{H}_\Sigma(\tau, \lambda, \delta; \varphi)$), the
special subclasses listed in Remark 1 and Section 3 of El-Qadeem and Mamon (`arXiv:1908.07350v1`),
exact Taylor-coefficient formulas for `biSubordTransform`, and a concrete nontrivial family of
bi-univalent functions `negLogScaled` with nonvanishing second Hankel determinant.

## Main declarations

- `IsSymmetricCaratheodorySymbol`: normalized Carathéodory symbols symmetric about the real axis
  with `0 < (deriv φ 0).re`, implying all origin Taylor coefficients are real.
- `biSubordTransform`: the differential-difference subordination transform
  $1 + \tau^{-1}((1 - \lambda)\Delta_0 f(z) + \lambda f'(z) + \delta z f''(z) - 1)$.
- `IsBiUnivalentSubord`: the subclass $\mathcal{H}_\Sigma(\tau, \lambda, \delta; \varphi)$.
- `cayleyPowSymbol`, `janowskiSymbol`, `IsClassSigma`, `IsClassRSigma`, `IsClassBSigmaPower`,
  `IsClassBSigmaOrder`, `IsClassHSigmaPower`, `IsClassHSigmaOrder`, `IsClassNSigmaPower`,
  `IsClassNSigmaOrder`, `IsClassNSigmaThree`, `IsClassRSigmaJanowski`: special subclasses from
  Remark 1 and Section 3.
- `negLogScaled`: concrete bi-univalent family $-c^{-1} \log(1 - c z)$ ($0 < c \le 1/2$) with
  `taylorHankelDet (negLogScaled c) 2 2 = c ^ 4 / 72 ≠ 0`, inhabiting `IsClassNSigmaOrder 0`
  and `IsClassNSigmaPower α` for `0 < α ≤ 1`.

## Source correspondence

- `main.tex` lines 174–203 (Equation `(1.3)`, Definition 1.1 / equations `(1.4)`–`(1.5)`,
  and Remark 1).

## Formalization notes

No statement adjustments in this module; see `README.md` (`## Formalization Notes`) for Lemma 1.2,
Corollary 3.7, and the standard Janowski parameter convention `-1 ≤ B < A ≤ 1`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_1908_07350

/-! ### Standing target symbols and power/Janowski kernels -/

/-- Standing class of target symbols $\varphi$ in `arXiv:1908.07350v1`: normalized Carathéodory
functions on `Metric.ball (0 : ℂ) 1`, symmetric under complex conjugation, with
`0 < (deriv φ 0).re`. -/
def IsSymmetricCaratheodorySymbol (φ : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedCaratheodory φ ∧ 0 < (deriv φ 0).re ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, φ (starRingEnd ℂ z) = starRingEnd ℂ (φ z)

/-- Definitional expansion of `IsSymmetricCaratheodorySymbol`. -/
theorem isSymmetricCaratheodorySymbol_def {φ : ℂ → ℂ} :
    IsSymmetricCaratheodorySymbol φ ↔
      Complex.IsNormalizedCaratheodory φ ∧ 0 < (deriv φ 0).re ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, φ (starRingEnd ℂ z) = starRingEnd ℂ (φ z) := by
  rw [IsSymmetricCaratheodorySymbol]

/-- Simp/grind characterization of `IsSymmetricCaratheodorySymbol`. -/
@[simp, grind =]
theorem isSymmetricCaratheodorySymbol_iff {φ : ℂ → ℂ} :
    IsSymmetricCaratheodorySymbol φ ↔
      Complex.IsNormalizedCaratheodory φ ∧ 0 < (deriv φ 0).re ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, φ (starRingEnd ℂ z) = starRingEnd ℂ (φ z) := by
  rw [IsSymmetricCaratheodorySymbol]

/-- Every `IsSymmetricCaratheodorySymbol` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSymmetricCaratheodorySymbol.differentiableOn {φ : ℂ → ℂ}
    (hφ : IsSymmetricCaratheodorySymbol φ) : DifferentiableOn ℂ φ (Metric.ball 0 1) :=
  (Complex.isCaratheodoryOnDisc_iff.mp (Complex.isNormalizedCaratheodory_iff.mp hφ.1).1).1

/-- Every `IsSymmetricCaratheodorySymbol` satisfies `φ 0 = 1`. -/
theorem IsSymmetricCaratheodorySymbol.map_zero {φ : ℂ → ℂ}
    (hφ : IsSymmetricCaratheodorySymbol φ) : φ 0 = 1 :=
  (Complex.isNormalizedCaratheodory_iff.mp hφ.1).2

/-- All origin Taylor coefficients of an `IsSymmetricCaratheodorySymbol` are real. -/
theorem IsSymmetricCaratheodorySymbol.taylorCoeffZero_im_eq_zero {φ : ℂ → ℂ}
    (hφ : IsSymmetricCaratheodorySymbol φ) (n : ℕ) :
    (Complex.taylorCoeffZero φ n).im = 0 := by
  have hdiff := hφ.differentiableOn
  have hsum_conj : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ starRingEnd ℂ (Complex.taylorCoeffZero φ k) * z ^ k) (φ z) := by
    intro z hz
    have hmem : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hz
    have hs := (Complex.hasSum_taylorCoeffZero_mul_pow hdiff hmem).map (starRingEnd ℂ)
      Complex.continuous_conj
    have hlim : starRingEnd ℂ (φ (starRingEnd ℂ z)) = φ z := by
      rw [hφ.2.2 z hz, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [hlim] at hs
    refine hs.congr_fun fun k ↦ ?_
    simp [map_mul, map_pow]
  have heq : Complex.taylorCoeffZero φ n = starRingEnd ℂ (Complex.taylorCoeffZero φ n) :=
    Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum_conj n
  have him := congrArg Complex.im heq
  simp only [Complex.conj_im] at him
  linarith

/-- First derivative of an `IsSymmetricCaratheodorySymbol` at `0` is real and strictly positive. -/
theorem IsSymmetricCaratheodorySymbol.deriv_zero_eq_re {φ : ℂ → ℂ}
    (hφ : IsSymmetricCaratheodorySymbol φ) :
    deriv φ 0 = ((deriv φ 0).re : ℂ) ∧ 0 < (deriv φ 0).re := by
  have him := hφ.taylorCoeffZero_im_eq_zero 1
  rw [Complex.taylorCoeffZero_one] at him
  exact ⟨Complex.ext rfl him, hφ.2.1⟩

/-- The power Carathéodory symbol $\varphi_\alpha(z) = ((1 + z)/(1 - z))^\alpha$. -/
noncomputable def cayleyPowSymbol (α : ℝ) (z : ℂ) : ℂ :=
  Complex.cayleyCaratheodoryKernel z ^ (α : ℂ)

/-- Definitional formula for `cayleyPowSymbol`. -/
theorem cayleyPowSymbol_def (α : ℝ) :
    cayleyPowSymbol α = fun z ↦ Complex.cayleyCaratheodoryKernel z ^ (α : ℂ) := by
  ext z
  rw [cayleyPowSymbol]

/-- Pointwise evaluation formula for `cayleyPowSymbol`. -/
@[simp, grind =]
theorem cayleyPowSymbol_apply (α : ℝ) (z : ℂ) :
    cayleyPowSymbol α z = Complex.cayleyCaratheodoryKernel z ^ (α : ℂ) := by
  rw [cayleyPowSymbol]

/-- At `α = 1`, `cayleyPowSymbol 1` equals `Complex.cayleyCaratheodoryKernel`. -/
theorem cayleyPowSymbol_one (z : ℂ) :
    cayleyPowSymbol 1 z = Complex.cayleyCaratheodoryKernel z := by
  simp [cayleyPowSymbol_apply]

/-- The Janowski symbol $(1 + A z)/(1 + B z)$. -/
noncomputable def janowskiSymbol (A B : ℝ) (z : ℂ) : ℂ :=
  (1 + (A : ℂ) * z) / (1 + (B : ℂ) * z)

/-- Definitional formula for `janowskiSymbol`. -/
theorem janowskiSymbol_def (A B : ℝ) :
    janowskiSymbol A B = fun z ↦ (1 + (A : ℂ) * z) / (1 + (B : ℂ) * z) := by
  ext z
  rw [janowskiSymbol]

/-- Pointwise evaluation formula for `janowskiSymbol`. -/
@[simp, grind =]
theorem janowskiSymbol_apply (A B : ℝ) (z : ℂ) :
    janowskiSymbol A B z = (1 + (A : ℂ) * z) / (1 + (B : ℂ) * z) := by
  rw [janowskiSymbol]

/-! ### The differential-difference subordination transform and class $\mathcal{H}_\Sigma$ -/

/-- The differential-difference transform appearing in equations `(1.4)` and `(1.5)`, using
`dslope f 0 z` so the removable quotient $f(z)/z$ is smooth and equal to `1` at `z = 0`:
$T_{\tau,\lambda,\delta}(f)(z) = 1 + \tau^{-1}((1 - \lambda)\Delta_0 f(z) + \lambda f'(z) +
\delta z f''(z) - 1)$. -/
noncomputable def biSubordTransform (τ : ℂ) (lam δ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  1 + τ⁻¹ * ((1 - (lam : ℂ)) * dslope f 0 z + (lam : ℂ) * deriv f z +
    (δ : ℂ) * z * deriv (deriv f) z - 1)

/-- Definitional expansion of `biSubordTransform`. -/
theorem biSubordTransform_def (τ : ℂ) (lam δ : ℝ) (f : ℂ → ℂ) :
    biSubordTransform τ lam δ f = fun z ↦
      1 + τ⁻¹ * ((1 - (lam : ℂ)) * dslope f 0 z + (lam : ℂ) * deriv f z +
        (δ : ℂ) * z * deriv (deriv f) z - 1) := by
  ext z
  rw [biSubordTransform]

/-- Pointwise evaluation formula for `biSubordTransform`. -/
@[simp, grind =]
theorem biSubordTransform_apply (τ : ℂ) (lam δ : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    biSubordTransform τ lam δ f z =
      1 + τ⁻¹ * ((1 - (lam : ℂ)) * dslope f 0 z + (lam : ℂ) * deriv f z +
        (δ : ℂ) * z * deriv (deriv f) z - 1) := by
  rw [biSubordTransform]

/-- Away from `0`, when `f 0 = 0`, `biSubordTransform` agrees with the literal quotient formula
$1 + \tau^{-1}((1 - \lambda) f(z)/z + \lambda f'(z) + \delta z f''(z) - 1)$. -/
theorem biSubordTransform_of_ne_zero (τ : ℂ) (lam δ : ℝ) {f : ℂ → ℂ} (hf0 : f 0 = 0)
    {z : ℂ} (hz : z ≠ 0) :
    biSubordTransform τ lam δ f z =
      1 + τ⁻¹ * ((1 - (lam : ℂ)) * (f z / z) + (lam : ℂ) * deriv f z +
        (δ : ℂ) * z * deriv (deriv f) z - 1) := by
  rw [biSubordTransform_apply, dslope_of_ne _ hz, slope_def_field, hf0, sub_zero, sub_zero]

/-- At `z = 0`, `biSubordTransform τ lam δ f 0 = 1` for every `f ∈ IsNormalizedAnalytic`. -/
theorem biSubordTransform_zero (τ : ℂ) (lam δ : ℝ) {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) :
    biSubordTransform τ lam δ f 0 = 1 := by
  rw [biSubordTransform_apply, hf.dslope_zero, hf.deriv_zero]
  ring

/-- On `Metric.ball (0 : ℂ) 1`, `biSubordTransform τ lam δ f` is complex differentiable for
every `f ∈ IsNormalizedAnalytic`. -/
theorem differentiableOn_biSubordTransform (τ : ℂ) (lam δ : ℝ) {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) :
    DifferentiableOn ℂ (biSubordTransform τ lam δ f) (Metric.ball 0 1) := by
  have hd1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  have hd2 : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 1) := hd1.deriv isOpen_ball
  have hds : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) := hf.differentiableOn_dslope
  rw [biSubordTransform_def]
  exact (differentiableOn_const 1).add ((differentiableOn_const τ⁻¹).mul
    (((((differentiableOn_const (1 - (lam : ℂ))).mul hds).add
      ((differentiableOn_const (lam : ℂ)).mul hd1)).add
      (((differentiableOn_const (δ : ℂ)).mul differentiableOn_id).mul hd2)).sub
      (differentiableOn_const 1)))

/-- Exact Taylor coefficients of `biSubordTransform τ lam δ f` at `0` for `n ≥ 1` (`k + 1`):
`taylorCoeffZero (biSubordTransform τ lam δ f) (k + 1) =
  (1 + (k + 1) * (lam + (k + 2) * δ)) / τ * taylorCoeffZero f (k + 2)`. -/
theorem taylorCoeffZero_biSubordTransform_succ (τ : ℂ) (lam δ : ℝ) {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) (k : ℕ) :
    Complex.taylorCoeffZero (biSubordTransform τ lam δ f) (k + 1) =
      ((1 + ((k + 1 : ℕ) : ℂ) * ((lam : ℂ) + ((k + 2 : ℕ) : ℂ) * (δ : ℂ))) / τ) *
        Complex.taylorCoeffZero f (k + 2) := by
  have hd1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  have hd2 : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 1) := hd1.deriv isOpen_ball
  have hds : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) := hf.differentiableOn_dslope
  have ha_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦
        (if m = 0 then (1 : ℂ)
        else ((1 + (m : ℂ) * ((lam : ℂ) + ((m + 1 : ℕ) : ℂ) * (δ : ℂ))) / τ) *
          Complex.taylorCoeffZero f (m + 1)) * z ^ m)
        (biSubordTransform τ lam δ f z) := by
    intro z hz
    have hs_ds := Complex.hasSum_taylorCoeffZero_mul_pow hds hz
    have hs_d1 := Complex.hasSum_taylorCoeffZero_mul_pow hd1 hz
    have hs_d2 := Complex.hasSum_taylorCoeffZero_mul_pow hd2 hz
    have hs_z_d2 : HasSum (fun m : ℕ ↦ (if m = 0 then (0 : ℂ)
        else Complex.taylorCoeffZero (deriv (deriv f)) (m - 1)) * z ^ m)
        (z * deriv (deriv f) z) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, pow_zero, mul_one, ↓reduceIte, sub_zero]
      refine (hs_d2.mul_left z).congr_fun fun m ↦ ?_
      simp [pow_succ']
      ring
    have hs_lin := ((hs_ds.mul_left (1 - (lam : ℂ))).add (hs_d1.mul_left (lam : ℂ))).add
      (hs_z_d2.mul_left (δ : ℂ))
    have hconst : HasSum (fun m : ℕ ↦ if m = 0 then (-1 : ℂ) else 0) (-1) := by
      simpa using hasSum_single (0 : ℕ) fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hm
    have hs_inner := (hs_lin.add hconst).mul_left τ⁻¹
    have hs_outer := (hasSum_single (0 : ℕ) (fun m hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hm) :
      HasSum (fun m : ℕ ↦ if m = 0 then (1 : ℂ) else 0) 1).add hs_inner
    have hlim : (1 : ℂ) + τ⁻¹ * (((1 - (lam : ℂ)) * dslope f 0 z + (lam : ℂ) * deriv f z +
        (δ : ℂ) * (z * deriv (deriv f) z)) + (-1 : ℂ)) =
        biSubordTransform τ lam δ f z := by
      rw [biSubordTransform_apply]
      ring
    simp only [↓reduceIte] at hs_outer
    rw [hlim] at hs_outer
    refine hs_outer.congr_fun fun m ↦ ?_
    rcases m with _ | m
    · have hd2_0 : Complex.taylorCoeffZero (dslope f 0) 0 = 1 := by
        rw [hf.taylorCoeffZero_dslope, Complex.taylorCoeffZero_one, hf.deriv_zero]
      have hd1_0 : Complex.taylorCoeffZero (deriv f) 0 = 1 := by
        rw [Complex.taylorCoeffZero_zero, hf.deriv_zero]
      simp only [↓reduceIte, pow_zero, mul_one, hd2_0, hd1_0]
      ring
    · have hds_m : Complex.taylorCoeffZero (dslope f 0) (m + 1) =
          Complex.taylorCoeffZero f (m + 2) := hf.taylorCoeffZero_dslope (m + 1)
      have hd1_m : Complex.taylorCoeffZero (deriv f) (m + 1) =
          ((m + 2 : ℕ) : ℂ) * Complex.taylorCoeffZero f (m + 2) := by
        have h := Complex.taylorCoeffZero_succ_eq_deriv f (m + 1)
        have hne : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        rw [h]
        field_simp [hne]
      have hd2_m : Complex.taylorCoeffZero (deriv (deriv f)) m =
          ((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * Complex.taylorCoeffZero f (m + 2) := by
        have h1 := Complex.taylorCoeffZero_succ_eq_deriv (deriv f) m
        have hne1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        rw [hd1_m] at h1
        field_simp [hne1] at h1
        linear_combination -h1
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hds_m, hd1_m, hd2_m, zero_add]
      push_cast
      ring
  have hres := Complex.taylorCoeffZero_eq_of_hasSum_on_ball ha_sum (k + 1)
  simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] using hres

/-- Exact 1st Taylor coefficient of `biSubordTransform τ lam δ f`. -/
theorem taylorCoeffZero_biSubordTransform_one {τ : ℂ} (lam δ : ℝ) {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) :
    Complex.taylorCoeffZero (biSubordTransform τ lam δ f) 1 =
      ((1 + (lam : ℂ) + 2 * (δ : ℂ)) / τ) * Complex.taylorCoeffZero f 2 := by
  simpa using (taylorCoeffZero_biSubordTransform_succ τ lam δ hf 0).trans (by ring_nf)

/-- Exact 2nd Taylor coefficient of `biSubordTransform τ lam δ f`. -/
theorem taylorCoeffZero_biSubordTransform_two {τ : ℂ} (lam δ : ℝ) {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) :
    Complex.taylorCoeffZero (biSubordTransform τ lam δ f) 2 =
      ((1 + 2 * (lam : ℂ) + 6 * (δ : ℂ)) / τ) * Complex.taylorCoeffZero f 3 := by
  simpa using (taylorCoeffZero_biSubordTransform_succ τ lam δ hf 1).trans (by ring_nf)

/-- Exact 3rd Taylor coefficient of `biSubordTransform τ lam δ f`. -/
theorem taylorCoeffZero_biSubordTransform_three {τ : ℂ} (lam δ : ℝ) {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) :
    Complex.taylorCoeffZero (biSubordTransform τ lam δ f) 3 =
      ((1 + 3 * (lam : ℂ) + 12 * (δ : ℂ)) / τ) * Complex.taylorCoeffZero f 4 := by
  simpa using (taylorCoeffZero_biSubordTransform_succ τ lam δ hf 2).trans (by ring_nf)

/-- The bi-univalent subordination class $\mathcal{H}_\Sigma(\tau, \lambda, \delta; \varphi)$
of Definition 1.1 (`main.tex:179-189`, equations `(1.4)`–`(1.5)`). Guarded with `τ ≠ 0`, `1 ≤ lam`,
`0 ≤ δ`, `δ ≤ 1` to exclude totalized division-by-zero artifacts. -/
def IsBiUnivalentSubord (τ : ℂ) (lam δ : ℝ) (φ f : ℂ → ℂ) : Prop :=
  τ ≠ 0 ∧ 1 ≤ lam ∧ 0 ≤ δ ∧ δ ≤ 1 ∧ Complex.IsBiUnivalent f ∧
    Complex.IsSubordinate (biSubordTransform τ lam δ f) φ ∧
    Complex.IsSubordinate (biSubordTransform τ lam δ (Complex.biUnivalentInv f)) φ

/-- Definitional expansion of `IsBiUnivalentSubord`. -/
theorem isBiUnivalentSubord_def {τ : ℂ} {lam δ : ℝ} {φ f : ℂ → ℂ} :
    IsBiUnivalentSubord τ lam δ φ f ↔
      τ ≠ 0 ∧ 1 ≤ lam ∧ 0 ≤ δ ∧ δ ≤ 1 ∧ Complex.IsBiUnivalent f ∧
        Complex.IsSubordinate (biSubordTransform τ lam δ f) φ ∧
        Complex.IsSubordinate (biSubordTransform τ lam δ (Complex.biUnivalentInv f)) φ := by
  rw [IsBiUnivalentSubord]

/-- Simp/grind characterization of `IsBiUnivalentSubord`. -/
@[simp, grind =]
theorem isBiUnivalentSubord_iff {τ : ℂ} {lam δ : ℝ} {φ f : ℂ → ℂ} :
    IsBiUnivalentSubord τ lam δ φ f ↔
      τ ≠ 0 ∧ 1 ≤ lam ∧ 0 ≤ δ ∧ δ ≤ 1 ∧ Complex.IsBiUnivalent f ∧
        Complex.IsSubordinate (biSubordTransform τ lam δ f) φ ∧
        Complex.IsSubordinate (biSubordTransform τ lam δ (Complex.biUnivalentInv f)) φ := by
  rw [IsBiUnivalentSubord]

/-- `IsBiUnivalentSubord` yields `Complex.IsBiUnivalent f`. -/
theorem IsBiUnivalentSubord.isBiUnivalent {τ : ℂ} {lam δ : ℝ} {φ f : ℂ → ℂ}
    (hf : IsBiUnivalentSubord τ lam δ φ f) : Complex.IsBiUnivalent f :=
  hf.2.2.2.2.1

/-- Condition `(1.5)` holds for *any* analytic local inverse `g` of `f` on
`Metric.ball (0 : ℂ) 1`,
  independent of the `Classical.choose` witness `Complex.biUnivalentInv f`. -/
theorem IsBiUnivalentSubord.isSubordinate_of_isLocalInverseAtZero {τ : ℂ} {lam δ : ℝ}
    {φ f g : ℂ → ℂ} (hf : IsBiUnivalentSubord τ lam δ φ f)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hinv : Complex.IsLocalInverseAtZero f g) :
    Complex.IsSubordinate (biSubordTransform τ lam δ g) φ := by
  have hbi : Complex.IsBiUnivalent f := hf.isBiUnivalent
  have heq : Set.EqOn (Complex.biUnivalentInv f) g (Metric.ball 0 1) :=
    (hbi.eqOn_biUnivalentInv hg hinv).symm
  refine hf.2.2.2.2.2.2.congr_left fun z hz ↦ ?_
  have hd1 : deriv (Complex.biUnivalentInv f) z = deriv g z :=
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  have hd2 : deriv (deriv (Complex.biUnivalentInv f)) z = deriv (deriv g) z := by
    have h1 : Set.EqOn (deriv (Complex.biUnivalentInv f)) (deriv g) (Metric.ball 0 1) :=
      fun w hw ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).deriv_eq
    exact (h1.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  have hds : dslope (Complex.biUnivalentInv f) 0 z = dslope g 0 z := by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, dslope_same,
        (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq]
    · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field,
        heq hz, heq (mem_ball_self one_pos)]
  rw [biSubordTransform_apply, biSubordTransform_apply, hds, hd1, hd2]

/-- The identity map belongs to `IsBiUnivalentSubord τ lam δ φ` whenever `τ ≠ 0`, `1 ≤ lam`,
`0 ≤ δ ≤ 1`, and `φ 0 = 1`. -/
theorem isBiUnivalentSubord_id {τ : ℂ} (hτ : τ ≠ 0) {lam δ : ℝ} (hlam : 1 ≤ lam)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {φ : ℂ → ℂ} (hφ0 : φ 0 = 1) :
    IsBiUnivalentSubord τ lam δ φ id := by
  have hsub : Complex.IsSubordinate (biSubordTransform τ lam δ id) φ := by
    refine Complex.isSubordinate_iff.mpr ⟨fun _ ↦ 0, Complex.isSchwarzMap_zero, fun z _ ↦ ?_⟩
    rw [Function.comp_apply, hφ0, biSubordTransform_apply]
    have hds : dslope (id : ℂ → ℂ) 0 z = 1 := by
      by_cases hz0 : z = 0
      · subst hz0; simp [dslope_same]
      · simp [dslope_of_ne _ hz0, slope_def_field, hz0]
    have hd1 : deriv (id : ℂ → ℂ) z = 1 := deriv_id z
    have hd2 : deriv (deriv (id : ℂ → ℂ)) z = 0 := by
      rw [show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from funext deriv_id, deriv_const]
    rw [hds, hd1, hd2]
    ring
  have hinv_eq : Set.EqOn (Complex.biUnivalentInv id) id (Metric.ball 0 1) := by
    have hbi := Complex.isBiUnivalent_id
    have heq := hbi.eqOn_biUnivalentInv differentiableOn_id
      (Complex.isLocalInverseAtZero_iff.mpr ⟨differentiableAt_id, rfl, EventuallyEq.rfl⟩)
    exact heq.symm
  have hsub_inv : Complex.IsSubordinate (biSubordTransform τ lam δ (Complex.biUnivalentInv id))
      φ := by
    refine hsub.congr_left fun z hz ↦ ?_
    have hd1 : deriv (Complex.biUnivalentInv id) z = deriv (id : ℂ → ℂ) z :=
      (hinv_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
    have hd2 : deriv (deriv (Complex.biUnivalentInv id)) z =
        deriv (deriv (id : ℂ → ℂ)) z := by
      have h1 : Set.EqOn (deriv (Complex.biUnivalentInv id)) (deriv (id : ℂ → ℂ))
          (Metric.ball 0 1) := fun w hw ↦
        (hinv_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).deriv_eq
      exact (h1.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
    have hds : dslope (Complex.biUnivalentInv id) 0 z = dslope (id : ℂ → ℂ) 0 z := by
      by_cases hz0 : z = 0
      · subst hz0
        rw [dslope_same, dslope_same,
          (hinv_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).deriv_eq]
      · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field,
          hinv_eq hz, hinv_eq (mem_ball_self one_pos)]
    rw [biSubordTransform_apply, biSubordTransform_apply, hds, hd1, hd2]
  exact ⟨hτ, hlam, hδ0, hδ1, Complex.isBiUnivalent_id, hsub, hsub_inv⟩

/-! ### Special subclasses from Remark 1 and Section 3 -/

/-- The class $\Sigma(\tau, \gamma, \varphi) = \mathcal{H}_\Sigma(\tau, 1, \gamma; \varphi)$. -/
def IsClassSigma (τ : ℂ) (γ : ℝ) (φ f : ℂ → ℂ) : Prop :=
  IsBiUnivalentSubord τ 1 γ φ f

/-- Definitional expansion of `IsClassSigma`. -/
theorem isClassSigma_def {τ : ℂ} {γ : ℝ} {φ f : ℂ → ℂ} :
    IsClassSigma τ γ φ f ↔ IsBiUnivalentSubord τ 1 γ φ f := by
  rw [IsClassSigma]

/-- Simp/grind characterization of `IsClassSigma`. -/
@[simp, grind =]
theorem isClassSigma_iff {τ : ℂ} {γ : ℝ} {φ f : ℂ → ℂ} :
    IsClassSigma τ γ φ f ↔ IsBiUnivalentSubord τ 1 γ φ f := by
  rw [IsClassSigma]

/-- The class $\mathcal{R}_\sigma(\lambda, \varphi) = \mathcal{H}_\Sigma(1, \lambda, 0; \varphi)$
of Corollary 3.1. -/
def IsClassRSigma (lam : ℝ) (φ f : ℂ → ℂ) : Prop :=
  IsBiUnivalentSubord 1 lam 0 φ f

/-- Definitional expansion of `IsClassRSigma`. -/
theorem isClassRSigma_def {lam : ℝ} {φ f : ℂ → ℂ} :
    IsClassRSigma lam φ f ↔ IsBiUnivalentSubord 1 lam 0 φ f := by
  rw [IsClassRSigma]

/-- Simp/grind characterization of `IsClassRSigma`. -/
@[simp, grind =]
theorem isClassRSigma_iff {lam : ℝ} {φ f : ℂ → ℂ} :
    IsClassRSigma lam φ f ↔ IsBiUnivalentSubord 1 lam 0 φ f := by
  rw [IsClassRSigma]

/-- The class $\mathcal{B}_\Sigma(\alpha, \lambda) =
\mathcal{H}_\Sigma(1, \lambda, 0; ((1+z)/(1-z))^\alpha)$ of Corollary 3.2. -/
def IsClassBSigmaPower (α lam : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ IsBiUnivalentSubord 1 lam 0 (cayleyPowSymbol α) f

/-- Definitional expansion of `IsClassBSigmaPower`. -/
theorem isClassBSigmaPower_def {α lam : ℝ} {f : ℂ → ℂ} :
    IsClassBSigmaPower α lam f ↔
      0 < α ∧ α ≤ 1 ∧ IsBiUnivalentSubord 1 lam 0 (cayleyPowSymbol α) f := by
  rw [IsClassBSigmaPower]

/-- Simp/grind characterization of `IsClassBSigmaPower`. -/
@[simp, grind =]
theorem isClassBSigmaPower_iff {α lam : ℝ} {f : ℂ → ℂ} :
    IsClassBSigmaPower α lam f ↔
      0 < α ∧ α ≤ 1 ∧ IsBiUnivalentSubord 1 lam 0 (cayleyPowSymbol α) f := by
  rw [IsClassBSigmaPower]

/-- The class $\mathcal{B}_\Sigma(\beta, \lambda) =
\mathcal{H}_\Sigma(1 - \beta, \lambda, 0; (1+z)/(1-z))$ of Remark 1(3). -/
def IsClassBSigmaOrder (β lam : ℝ) (f : ℂ → ℂ) : Prop :=
  0 ≤ β ∧ β < 1 ∧ IsBiUnivalentSubord (1 - (β : ℂ)) lam 0 Complex.cayleyCaratheodoryKernel f

/-- Definitional expansion of `IsClassBSigmaOrder`. -/
theorem isClassBSigmaOrder_def {β lam : ℝ} {f : ℂ → ℂ} :
    IsClassBSigmaOrder β lam f ↔
      0 ≤ β ∧ β < 1 ∧
        IsBiUnivalentSubord (1 - (β : ℂ)) lam 0 Complex.cayleyCaratheodoryKernel f := by
  rw [IsClassBSigmaOrder]

/-- Simp/grind characterization of `IsClassBSigmaOrder`. -/
@[simp, grind =]
theorem isClassBSigmaOrder_iff {β lam : ℝ} {f : ℂ → ℂ} :
    IsClassBSigmaOrder β lam f ↔
      0 ≤ β ∧ β < 1 ∧
        IsBiUnivalentSubord (1 - (β : ℂ)) lam 0 Complex.cayleyCaratheodoryKernel f := by
  rw [IsClassBSigmaOrder]

/-- The class $\mathcal{H}_\Sigma(\alpha, \beta) =
\mathcal{H}_\Sigma(1, 1, \beta; ((1+z)/(1-z))^\alpha)$ of Corollary 3.3. -/
def IsClassHSigmaPower (α β : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ IsBiUnivalentSubord 1 1 β (cayleyPowSymbol α) f

/-- Definitional expansion of `IsClassHSigmaPower`. -/
theorem isClassHSigmaPower_def {α β : ℝ} {f : ℂ → ℂ} :
    IsClassHSigmaPower α β f ↔
      0 < α ∧ α ≤ 1 ∧ IsBiUnivalentSubord 1 1 β (cayleyPowSymbol α) f := by
  rw [IsClassHSigmaPower]

/-- Simp/grind characterization of `IsClassHSigmaPower`. -/
@[simp, grind =]
theorem isClassHSigmaPower_iff {α β : ℝ} {f : ℂ → ℂ} :
    IsClassHSigmaPower α β f ↔
      0 < α ∧ α ≤ 1 ∧ IsBiUnivalentSubord 1 1 β (cayleyPowSymbol α) f := by
  rw [IsClassHSigmaPower]

/-- The class $\mathcal{H}_\Sigma(\alpha, \delta) =
\mathcal{H}_\Sigma(1 - \alpha, 1, \delta; (1+z)/(1-z))$ of Corollary 3.6. -/
def IsClassHSigmaOrder (α δ : ℝ) (f : ℂ → ℂ) : Prop :=
  0 ≤ α ∧ α < 1 ∧ IsBiUnivalentSubord (1 - (α : ℂ)) 1 δ Complex.cayleyCaratheodoryKernel f

/-- Definitional expansion of `IsClassHSigmaOrder`. -/
theorem isClassHSigmaOrder_def {α δ : ℝ} {f : ℂ → ℂ} :
    IsClassHSigmaOrder α δ f ↔
      0 ≤ α ∧ α < 1 ∧
        IsBiUnivalentSubord (1 - (α : ℂ)) 1 δ Complex.cayleyCaratheodoryKernel f := by
  rw [IsClassHSigmaOrder]

/-- Simp/grind characterization of `IsClassHSigmaOrder`. -/
@[simp, grind =]
theorem isClassHSigmaOrder_iff {α δ : ℝ} {f : ℂ → ℂ} :
    IsClassHSigmaOrder α δ f ↔
      0 ≤ α ∧ α < 1 ∧
        IsBiUnivalentSubord (1 - (α : ℂ)) 1 δ Complex.cayleyCaratheodoryKernel f := by
  rw [IsClassHSigmaOrder]

/-- The class $\mathcal{N}_\sigma^\alpha = \mathcal{H}_\Sigma^\alpha =
\mathcal{H}_\Sigma(1, 1, 0; ((1+z)/(1-z))^\alpha)$ of Corollary 3.4. -/
def IsClassNSigmaPower (α : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ IsBiUnivalentSubord 1 1 0 (cayleyPowSymbol α) f

/-- Definitional expansion of `IsClassNSigmaPower`. -/
theorem isClassNSigmaPower_def {α : ℝ} {f : ℂ → ℂ} :
    IsClassNSigmaPower α f ↔
      0 < α ∧ α ≤ 1 ∧ IsBiUnivalentSubord 1 1 0 (cayleyPowSymbol α) f := by
  rw [IsClassNSigmaPower]

/-- Simp/grind characterization of `IsClassNSigmaPower`. -/
@[simp, grind =]
theorem isClassNSigmaPower_iff {α : ℝ} {f : ℂ → ℂ} :
    IsClassNSigmaPower α f ↔
      0 < α ∧ α ≤ 1 ∧ IsBiUnivalentSubord 1 1 0 (cayleyPowSymbol α) f := by
  rw [IsClassNSigmaPower]

/-- The class $\mathcal{N}_\sigma(\beta) = \mathcal{H}_\Sigma(\beta) =
\mathcal{H}_\Sigma(1 - \beta, 1, 0; (1+z)/(1-z))$ of Corollary 3.7. -/
def IsClassNSigmaOrder (β : ℝ) (f : ℂ → ℂ) : Prop :=
  0 ≤ β ∧ β < 1 ∧ IsBiUnivalentSubord (1 - (β : ℂ)) 1 0 Complex.cayleyCaratheodoryKernel f

/-- Definitional expansion of `IsClassNSigmaOrder`. -/
theorem isClassNSigmaOrder_def {β : ℝ} {f : ℂ → ℂ} :
    IsClassNSigmaOrder β f ↔
      0 ≤ β ∧ β < 1 ∧
        IsBiUnivalentSubord (1 - (β : ℂ)) 1 0 Complex.cayleyCaratheodoryKernel f := by
  rw [IsClassNSigmaOrder]

/-- Simp/grind characterization of `IsClassNSigmaOrder`. -/
@[simp, grind =]
theorem isClassNSigmaOrder_iff {β : ℝ} {f : ℂ → ℂ} :
    IsClassNSigmaOrder β f ↔
      0 ≤ β ∧ β < 1 ∧
        IsBiUnivalentSubord (1 - (β : ℂ)) 1 0 Complex.cayleyCaratheodoryKernel f := by
  rw [IsClassNSigmaOrder]

/-- The class $\mathcal{N}_\Sigma(\alpha, \lambda, \delta) =
\mathcal{H}_\Sigma(1 - \alpha, \lambda, \delta; (1+z)/(1-z))$ of Corollary 3.5. -/
def IsClassNSigmaThree (α lam δ : ℝ) (f : ℂ → ℂ) : Prop :=
  0 ≤ α ∧ α < 1 ∧
    IsBiUnivalentSubord (1 - (α : ℂ)) lam δ Complex.cayleyCaratheodoryKernel f

/-- Definitional expansion of `IsClassNSigmaThree`. -/
theorem isClassNSigmaThree_def {α lam δ : ℝ} {f : ℂ → ℂ} :
    IsClassNSigmaThree α lam δ f ↔
      0 ≤ α ∧ α < 1 ∧
        IsBiUnivalentSubord (1 - (α : ℂ)) lam δ Complex.cayleyCaratheodoryKernel f := by
  rw [IsClassNSigmaThree]

/-- Simp/grind characterization of `IsClassNSigmaThree`. -/
@[simp, grind =]
theorem isClassNSigmaThree_iff {α lam δ : ℝ} {f : ℂ → ℂ} :
    IsClassNSigmaThree α lam δ f ↔
      0 ≤ α ∧ α < 1 ∧
        IsBiUnivalentSubord (1 - (α : ℂ)) lam δ Complex.cayleyCaratheodoryKernel f := by
  rw [IsClassNSigmaThree]

/-- The class $\mathcal{R}_{\gamma,\sigma}^\tau(A, B) =
\mathcal{H}_\Sigma(\tau, 1, \gamma; (1+Az)/(1+Bz))$ of Remark 1(7). -/
def IsClassRSigmaJanowski (τ : ℂ) (γ A B : ℝ) (f : ℂ → ℂ) : Prop :=
  -1 ≤ B ∧ B < A ∧ A ≤ 1 ∧ IsBiUnivalentSubord τ 1 γ (janowskiSymbol A B) f

/-- Definitional expansion of `IsClassRSigmaJanowski`. -/
theorem isClassRSigmaJanowski_def {τ : ℂ} {γ A B : ℝ} {f : ℂ → ℂ} :
    IsClassRSigmaJanowski τ γ A B f ↔
      -1 ≤ B ∧ B < A ∧ A ≤ 1 ∧ IsBiUnivalentSubord τ 1 γ (janowskiSymbol A B) f := by
  rw [IsClassRSigmaJanowski]

/-- Simp/grind characterization of `IsClassRSigmaJanowski`. -/
@[simp, grind =]
theorem isClassRSigmaJanowski_iff {τ : ℂ} {γ A B : ℝ} {f : ℂ → ℂ} :
    IsClassRSigmaJanowski τ γ A B f ↔
      -1 ≤ B ∧ B < A ∧ A ≤ 1 ∧ IsBiUnivalentSubord τ 1 γ (janowskiSymbol A B) f := by
  rw [IsClassRSigmaJanowski]

/-! ### Nontrivial bi-univalent witness family `negLogScaled` -/

/-- Scaled bi-univalent logarithmic function $f_c(z) = -c^{-1} \log(1 - c z)$, whose second
Hankel determinant at $n = 2$ equals $c^4 / 72 \ne 0$ for $0 < c \le 1/2$. -/
noncomputable def negLogScaled (c : ℝ) (z : ℂ) : ℂ :=
  -((c : ℂ)⁻¹) * Complex.log (1 - (c : ℂ) * z)

/-- Explicit analytic inverse $g_c(w) = c^{-1}(1 - e^{-c w})$ of `negLogScaled c`. -/
noncomputable def invNegLogScaled (c : ℝ) (w : ℂ) : ℂ :=
  (c : ℂ)⁻¹ * (1 - Complex.exp (-(c : ℂ) * w))

/-- Definitional formula for `negLogScaled`. -/
theorem negLogScaled_def (c : ℝ) :
    negLogScaled c = fun z ↦ -((c : ℂ)⁻¹) * Complex.log (1 - (c : ℂ) * z) := by
  ext z
  rw [negLogScaled]

/-- Pointwise evaluation formula for `negLogScaled`. -/
@[simp, grind =]
theorem negLogScaled_apply (c : ℝ) (z : ℂ) :
    negLogScaled c z = -((c : ℂ)⁻¹) * Complex.log (1 - (c : ℂ) * z) := by
  rw [negLogScaled]

/-- Definitional formula for `invNegLogScaled`. -/
theorem invNegLogScaled_def (c : ℝ) :
    invNegLogScaled c = fun w ↦ (c : ℂ)⁻¹ * (1 - Complex.exp (-(c : ℂ) * w)) := by
  ext w
  rw [invNegLogScaled]

/-- Pointwise evaluation formula for `invNegLogScaled`. -/
@[simp, grind =]
theorem invNegLogScaled_apply (c : ℝ) (w : ℂ) :
    invNegLogScaled c w = (c : ℂ)⁻¹ * (1 - Complex.exp (-(c : ℂ) * w)) := by
  rw [invNegLogScaled]

private lemma one_sub_mul_mem_slitPlane {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - (c : ℂ) * z ∈ Complex.slitPlane ∧ 1 / 2 < (1 - (c : ℂ) * z).re := by
  have hcz : ‖(c : ℂ) * z‖ < 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    calc c * ‖z‖ ≤ (1 / 2) * ‖z‖ := mul_le_mul_of_nonneg_right hc1 (norm_nonneg z)
      _ < (1 / 2) * 1 := by gcongr
      _ = 1 / 2 := mul_one _
  have hre : 1 / 2 < (1 - (c : ℂ) * z).re := by
    have hre_le : ((c : ℂ) * z).re ≤ ‖(c : ℂ) * z‖ := Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  exact ⟨Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith)), hre⟩

private lemma hasDerivAt_negLogScaled {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (negLogScaled c) ((1 - (c : ℂ) * z)⁻¹) z := by
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
  have hsp := (one_sub_mul_mem_slitPlane hc0 hc1 hz).1
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 - (c : ℂ) * w) (-(c : ℂ)) z := by
    simpa using ((hasDerivAt_id' z).const_mul (c : ℂ)).const_sub 1
  have h2 := h1.clog hsp
  have h3 := h2.const_mul (-((c : ℂ)⁻¹))
  refine h3.congr_deriv ?_
  have hne : 1 - (c : ℂ) * z ≠ 0 := Complex.slitPlane_ne_zero hsp
  field_simp [hc_ne, hne]

private lemma hasDerivAt_invNegLogScaled {c : ℝ} (hc0 : 0 < c) (w : ℂ) :
    HasDerivAt (invNegLogScaled c) (Complex.exp (-(c : ℂ) * w)) w := by
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
  have h1 : HasDerivAt (fun u : ℂ ↦ -(c : ℂ) * u) (-(c : ℂ)) w := by
    simpa using (hasDerivAt_id' w).const_mul (-(c : ℂ))
  have h2 := ((hasDerivAt_const w 1).sub h1.cexp).const_mul ((c : ℂ)⁻¹)
  refine h2.congr_deriv ?_
  field_simp [hc_ne]
  ring

/-- `negLogScaled c` belongs to `Complex.IsNormalizedCaratheodory` after taking `deriv`, and
hence is Noshiro–Warschawski (`IsNoshiroWarschawski`) for `0 < c ≤ 1 / 2`. -/
theorem isNoshiroWarschawski_negLogScaled {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) :
    Complex.IsNoshiroWarschawski (negLogScaled c) := by
  rw [Complex.isNoshiroWarschawski_iff_deriv_re_pos]
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (negLogScaled c) z = (1 - (c : ℂ) * z)⁻¹ :=
    fun z hz ↦ (hasDerivAt_negLogScaled hc0 hc1 hz).deriv
  have hA : Complex.IsNormalizedAnalytic (negLogScaled c) :=
    Complex.isNormalizedAnalytic_iff.mpr
      ⟨fun z hz ↦ (hasDerivAt_negLogScaled hc0 hc1 hz).differentiableAt.differentiableWithinAt,
       by simp [negLogScaled_apply], by simp [hd 0 (mem_ball_self one_pos)]⟩
  refine ⟨hA, fun z hz ↦ ?_⟩
  rw [hd z hz, Complex.inv_re]
  have hre : 0 < (1 - (c : ℂ) * z).re := by linarith [(one_sub_mul_mem_slitPlane hc0 hc1 hz).2]
  have hns : 0 < Complex.normSq (1 - (c : ℂ) * z) :=
    Complex.normSq_pos.mpr (Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hc0 hc1 hz).1)
  exact div_pos hre hns

/-- `invNegLogScaled c` is Noshiro–Warschawski for `0 < c ≤ 1 / 2`. -/
theorem isNoshiroWarschawski_invNegLogScaled {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) :
    Complex.IsNoshiroWarschawski (invNegLogScaled c) := by
  rw [Complex.isNoshiroWarschawski_iff_deriv_re_pos]
  have hd : ∀ w : ℂ, deriv (invNegLogScaled c) w = Complex.exp (-(c : ℂ) * w) :=
    fun w ↦ (hasDerivAt_invNegLogScaled hc0 w).deriv
  have hA : Complex.IsNormalizedAnalytic (invNegLogScaled c) :=
    Complex.isNormalizedAnalytic_iff.mpr
      ⟨fun w _ ↦ (hasDerivAt_invNegLogScaled hc0 w).differentiableAt.differentiableWithinAt,
       by simp [invNegLogScaled_apply], by simp [hd 0]⟩
  refine ⟨hA, fun w hw ↦ ?_⟩
  rw [hd w, Complex.exp_re]
  have him_abs : |(-(c : ℂ) * w).im| < Real.pi / 2 := by
    have hnorm : ‖-(c : ℂ) * w‖ < 1 / 2 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc0.le]
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      calc c * ‖w‖ ≤ (1 / 2) * ‖w‖ := mul_le_mul_of_nonneg_right hc1 (norm_nonneg w)
        _ < (1 / 2) * 1 := by gcongr
        _ = 1 / 2 := mul_one _
    have him_le : |(-(c : ℂ) * w).im| ≤ ‖-(c : ℂ) * w‖ := Complex.abs_im_le_norm _
    linarith [Real.two_le_pi]
  have hcos : 0 < Real.cos (-(c : ℂ) * w).im :=
    Real.cos_pos_of_mem_Ioo (abs_lt.mp him_abs)
  exact mul_pos (Real.exp_pos _) hcos

/-- `negLogScaled c` is bi-univalent (`Complex.IsBiUnivalent`) with inverse `invNegLogScaled c`
for `0 < c ≤ 1 / 2`. -/
theorem isBiUnivalent_negLogScaled {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) :
    Complex.IsBiUnivalent (negLogScaled c) ∧
      Complex.IsLocalInverseAtZero (negLogScaled c) (invNegLogScaled c) := by
  have hf_sch := (isNoshiroWarschawski_negLogScaled hc0 hc1).isSchlicht
  have hg_sch := (isNoshiroWarschawski_invNegLogScaled hc0 hc1).isSchlicht
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
  have hcomp : ∀ w ∈ Metric.ball (0 : ℂ) 1, negLogScaled c (invNegLogScaled c w) = w := by
    intro w hw
    have him : |(-(c : ℂ) * w).im| < Real.pi := by
      have hnorm : ‖-(c : ℂ) * w‖ < 1 / 2 := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc0.le]
        have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        calc c * ‖w‖ ≤ (1 / 2) * ‖w‖ := mul_le_mul_of_nonneg_right hc1 (norm_nonneg w)
          _ < (1 / 2) * 1 := by gcongr
          _ = 1 / 2 := mul_one _
      linarith [Complex.abs_im_le_norm (-(c : ℂ) * w), Real.two_le_pi]
    rw [negLogScaled_apply, invNegLogScaled_apply]
    have harg : 1 - (c : ℂ) * ((c : ℂ)⁻¹ * (1 - Complex.exp (-(c : ℂ) * w))) =
        Complex.exp (-(c : ℂ) * w) := by
      field_simp [hc_ne]
      ring
    rw [harg, Complex.log_exp (abs_lt.mp him).1 (abs_lt.mp him).2.le]
    field_simp [hc_ne]
  have hinv : Complex.IsLocalInverseAtZero (negLogScaled c) (invNegLogScaled c) := by
    refine Complex.isLocalInverseAtZero_iff.mpr
      ⟨(hasDerivAt_invNegLogScaled hc0 0).differentiableAt, by simp, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw
    exact hcomp w hw
  exact ⟨Complex.isBiUnivalent_iff.mpr ⟨hf_sch, invNegLogScaled c, hg_sch, hinv⟩, hinv⟩

/-- Exact origin Taylor coefficients of `negLogScaled c` for `n ≥ 1`:
`taylorCoeffZero (negLogScaled c) (n + 1) = c ^ n / (n + 1)`. -/
theorem taylorCoeffZero_negLogScaled_succ {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (n : ℕ) :
    Complex.taylorCoeffZero (negLogScaled c) (n + 1) = (c : ℂ) ^ n / ((n + 1 : ℕ) : ℂ) := by
  have hsum_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ (c : ℂ) ^ m * z ^ m) (deriv (negLogScaled c) z) := by
    intro z hz
    rw [(hasDerivAt_negLogScaled hc0 hc1 hz).deriv]
    have hnorm : ‖(c : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      calc c * ‖z‖ ≤ (1 / 2) * ‖z‖ := mul_le_mul_of_nonneg_right hc1 (norm_nonneg z)
        _ < (1 / 2) * 1 := by gcongr
        _ < 1 := by norm_num
    simpa [mul_pow] using hasSum_geometric_of_norm_lt_one hnorm
  have hc_deriv := Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum_deriv n
  rw [Complex.taylorCoeffZero_succ_eq_deriv, hc_deriv]

/-- The second Hankel determinant of `negLogScaled c` at `n = 2` equals `c ^ 4 / 72 ≠ 0`. -/
theorem taylorHankelDet_negLogScaled_two_two {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) :
    Complex.taylorHankelDet (negLogScaled c) 2 2 = (c : ℂ) ^ 4 / 72 := by
  rw [Complex.taylorHankelDet_def, Complex.coeffHankelDet_two,
    taylorCoeffZero_negLogScaled_succ hc0 hc1 1,
    taylorCoeffZero_negLogScaled_succ hc0 hc1 3,
    taylorCoeffZero_negLogScaled_succ hc0 hc1 2]
  norm_num
  ring

private lemma isSubordinate_cayleyCaratheodoryKernel_of_re_pos {h : ℂ → ℂ}
    (hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1)) (hh0 : h 0 = 1)
    (hh_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (h z).re) :
    Complex.IsSubordinate h Complex.cayleyCaratheodoryKernel := by
  have hc : Complex.IsNormalizedCaratheodory h :=
    Complex.isNormalizedCaratheodory_iff.mpr
      ⟨Complex.isCaratheodoryOnDisc_iff.mpr ⟨hh_diff, fun z hz ↦ (hh_re z hz).le⟩, hh0⟩
  obtain ⟨ω, hω_diff, hω0, hω_norm, heq⟩ :=
    Complex.isNormalizedCaratheodory_iff_exists_schwarz.mp hc
  refine Complex.isSubordinate_iff.mpr
    ⟨ω, Complex.isSchwarzMap_iff.mpr ⟨hω_diff, fun z hz ↦ ?_, hω0⟩, fun z hz ↦ ?_⟩
  · exact mem_ball_zero_iff.mpr ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz))
  · exact (heq z hz).trans (Complex.cayleyCaratheodoryKernel_apply (ω z)).symm

/-- `negLogScaled (1 / 2)` belongs to `IsClassNSigmaOrder 0` (`\mathcal{N}_\sigma(0)`) with
nonzero second Hankel determinant `‖taylorHankelDet (negLogScaled (1 / 2)) 2 2‖ = 1 / 1152`. -/
theorem negLogScaled_half_mem_isClassNSigmaOrder_zero :
    IsClassNSigmaOrder 0 (negLogScaled (1 / 2)) ∧
      ‖Complex.taylorHankelDet (negLogScaled (1 / 2)) 2 2‖ = 1 / 1152 := by
  have hc0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hc1 : (1 / 2 : ℝ) ≤ 1 / 2 := le_rfl
  obtain ⟨hbi, hinv⟩ := isBiUnivalent_negLogScaled hc0 hc1
  have hnw_f := isNoshiroWarschawski_negLogScaled hc0 hc1
  have hnw_g := isNoshiroWarschawski_invNegLogScaled hc0 hc1
  have hnw_f_n := (Complex.isNoshiroWarschawski_iff.mp hnw_f).1
  have hnw_g_n := (Complex.isNoshiroWarschawski_iff.mp hnw_g).1
  have hsub_f : Complex.IsSubordinate
      (biSubordTransform (1 - (0 : ℂ)) 1 0 (negLogScaled (1 / 2)))
      Complex.cayleyCaratheodoryKernel := by
    have heq : Set.EqOn (biSubordTransform (1 - (0 : ℂ)) 1 0 (negLogScaled (1 / 2)))
        (deriv (negLogScaled (1 / 2))) (Metric.ball 0 1) := fun z _ ↦ by
      simp [biSubordTransform_apply]
    refine (isSubordinate_cayleyCaratheodoryKernel_of_re_pos
      (hnw_f_n.differentiableOn.deriv isOpen_ball) hnw_f_n.deriv_zero
      (Complex.isNoshiroWarschawski_iff_deriv_re_pos.mp hnw_f).2).congr_left heq.symm
  have hinv_eq : Set.EqOn (Complex.biUnivalentInv (negLogScaled (1 / 2)))
      (invNegLogScaled (1 / 2)) (Metric.ball 0 1) :=
    (hbi.eqOn_biUnivalentInv hnw_g_n.differentiableOn hinv).symm
  have hsub_g : Complex.IsSubordinate
      (biSubordTransform (1 - (0 : ℂ)) 1 0 (Complex.biUnivalentInv (negLogScaled (1 / 2))))
      Complex.cayleyCaratheodoryKernel := by
    have heq : Set.EqOn
        (biSubordTransform (1 - (0 : ℂ)) 1 0 (Complex.biUnivalentInv (negLogScaled (1 / 2))))
        (deriv (invNegLogScaled (1 / 2))) (Metric.ball 0 1) := fun z hz ↦ by
      have hd := (hinv_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
      rw [biSubordTransform_apply, hd]
      simp
    refine (isSubordinate_cayleyCaratheodoryKernel_of_re_pos
      (hnw_g_n.differentiableOn.deriv isOpen_ball) hnw_g_n.deriv_zero
      (Complex.isNoshiroWarschawski_iff_deriv_re_pos.mp hnw_g).2).congr_left heq.symm
  have hnorm : ‖Complex.taylorHankelDet (negLogScaled (1 / 2)) 2 2‖ = 1 / 1152 := by
    rw [taylorHankelDet_negLogScaled_two_two hc0 hc1]
    norm_num
  have hτ0 : (1 - (0 : ℂ)) ≠ 0 := by norm_num
  exact ⟨⟨le_rfl, zero_lt_one, hτ0, le_rfl, le_rfl, zero_le_one, hbi, hsub_f, hsub_g⟩, hnorm⟩

end Papers.arxiv_1908_07350
