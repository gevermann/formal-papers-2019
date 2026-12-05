module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vishesh Jain, "Quantitative invertibility of random matrices: a combinatorial perspective",
arXiv:1908.11255v3 (2021-09-03), https://arxiv.org/abs/1908.11255, published in Discrete Analysis
2021:10 (doi:10.19086/da.27994, published 2021-09-06). Original paper copyright (c) 2019-2021
Vishesh Jain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1908_11255.FourierAntiConc

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Probability.ConditionalProbability

/-!
# Refined Diophantine Bound for Complex Lévy Concentration

Proves Proposition 2.8 of Vishesh Jain,
*Quantitative invertibility of random matrices: a combinatorial perspective* (`arXiv:1908.11255v3`):
if a vector `v ∈ ℂ^n` has no multiple `η • v` with `f ≤ ‖η‖ ≤ g` within Gaussian-integer
lattice distance `< α`, then `lawLevyConc v μ r` satisfies a quantitative Fourier decay bound
depending only on `Cξ` for any `Cξ`-good law `μ`.

## Main declarations

* `integral_comp_complex_mul`: 2D Lebesgue change of variables `z ↦ z * y`
  on `ℂ` with Jacobian `‖y‖⁻¹ ^ 2`.
* `volume_closedBall_complex_le`: elementary upper bound
  `(volume (Metric.closedBall (0 : ℂ) f)).toReal ≤ 4 * f ^ 2`.
* `refined_diophantine_bound`: Proposition 2.8.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1908.11255v3`):
- Proposition 2.8: `refined_diophantine_bound`.

## Formalization notes

The Jacobian `dz / y` in the proof display Equation (3) of the source is replaced by the exact 2D
real Jacobian `‖y‖⁻¹ ^ 2`, which cancels `‖y‖ ^ 2` in the Gaussian integral and leaves the stated
proposition unchanged.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1908_11255

open ProbabilityTheory

/-! ### 1. Complex Lebesgue change of variables and ball-volume bound -/

section ComplexChangeOfVariables

private def mulUnitLIE (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun := fun z ↦ u * z
  invFun := fun z ↦ u⁻¹ * z
  map_add' := fun x y ↦ mul_add u x y
  map_smul' := fun r x ↦ by
    simp only [Complex.real_smul, RingHom.id_apply]
    ring
  left_inv := fun x ↦ by
    dsimp only
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    rw [← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul]
  right_inv := fun x ↦ by
    dsimp only
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
  norm_map' := fun x ↦ by change ‖u * x‖ = ‖x‖; rw [norm_mul, hu, one_mul]

/-- Change of variables `z ↦ z * y` for Lebesgue integrals on `ℂ`:
`∫ z : ℂ, f (z * y) = (‖y‖ ^ 2)⁻¹ * ∫ w : ℂ, f w`. -/
theorem integral_comp_complex_mul {y : ℂ} (hy : y ≠ 0) (f : ℂ → ℝ) :
    ∫ z : ℂ, f (z * y) = (‖y‖ ^ 2)⁻¹ * ∫ w : ℂ, f w := by
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let u : ℂ := (‖y‖⁻¹ : ℝ) • y
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hyn.le, inv_mul_cancel₀ hyn.ne']
  have hmul : ∀ z : ℂ, z * y = ‖y‖ • mulUnitLIE u hu z := fun z ↦ by
    change z * y = ‖y‖ • (u * z)
    rw [Complex.real_smul]
    dsimp [u]
    push_cast
    have hyn_c : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hyn.ne'
    field_simp [hyn_c]
  simp_rw [hmul]
  rw [MeasureTheory.integral_comp (mulUnitLIE u hu) (fun z' : ℂ ↦ f (‖y‖ • z')),
    Measure.integral_comp_smul (volume : Measure ℂ) f ‖y‖, Complex.finrank_real_complex,
    smul_eq_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖y‖))]

/-- Elementary square-covering upper bound on the Lebesgue area of a closed complex disk:
`(volume (Metric.closedBall (0 : ℂ) f)).toReal ≤ 4 * f ^ 2` for `0 ≤ f`. -/
theorem volume_closedBall_complex_le {f : ℝ} (hf : 0 ≤ f) :
    (volume (Metric.closedBall (0 : ℂ) f)).toReal ≤ 4 * f ^ 2 := by
  have hsub : Metric.closedBall (0 : ℂ) f ⊆
      Complex.measurableEquivRealProd ⁻¹' (Set.Icc (-f) f ×ˢ Set.Icc (-f) f) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    refine ⟨abs_le.mp ((Complex.abs_re_le_norm z).trans hz),
      abs_le.mp ((Complex.abs_im_le_norm z).trans hz)⟩
  have hbox_meas : MeasurableSet (Set.Icc (-f) f ×ˢ Set.Icc (-f) f) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hvol_box : (volume : Measure (ℝ × ℝ)) (Set.Icc (-f) f ×ˢ Set.Icc (-f) f) =
      ENNReal.ofReal (4 * f ^ 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  have hle : volume (Metric.closedBall (0 : ℂ) f) ≤ ENNReal.ofReal (4 * f ^ 2) := by
    calc volume (Metric.closedBall (0 : ℂ) f)
        ≤ volume (Complex.measurableEquivRealProd ⁻¹'
            (Set.Icc (-f) f ×ˢ Set.Icc (-f) f)) := measure_mono hsub
      _ = (volume : Measure (ℝ × ℝ)) (Set.Icc (-f) f ×ˢ Set.Icc (-f) f) :=
          Complex.volume_preserving_equiv_real_prod.measure_preimage hbox_meas.nullMeasurableSet
      _ = ENNReal.ofReal (4 * f ^ 2) := hvol_box
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end ComplexChangeOfVariables

/-! ### 2. Gaussian integrals and Fourier kernel reduction -/

section RefinedDiophantine

private lemma integral_exp_neg_mul_norm_sq_complex {b : ℝ} (hb : 0 < b) :
    ∫ z : ℂ, Real.exp (-b * ‖z‖ ^ 2) = Real.pi / b := by
  have hb_re : 0 < (b : ℂ).re := by simpa using hb
  have hint := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℂ) hb_re 0 0
  rw [Complex.finrank_real_complex] at hint
  simp only [Nat.cast_ofNat, div_self (two_ne_zero : (2 : ℂ) ≠ 0), Complex.cpow_one,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
    norm_zero, Complex.ofReal_zero, zero_div, Complex.exp_zero, mul_one] at hint
  have hint_c : Integrable (fun z : ℂ ↦ Complex.exp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2)) := by
    simpa only [zero_mul, add_zero] using
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) hb_re 0 0
  have hre : (∫ z : ℂ, Complex.exp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2)).re =
      ∫ z : ℂ, Real.exp (-b * ‖z‖ ^ 2) := by
    have hcomm := (Complex.reCLM.integral_comp_comm hint_c).symm
    change (∫ z : ℂ, Complex.exp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2)).re =
      ∫ z : ℂ, (Complex.exp (-(b : ℂ) * (‖z‖ : ℂ) ^ 2)).re at hcomm
    rw [hcomm]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [show -(b : ℂ) * (‖z‖ : ℂ) ^ 2 = ((-b * ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [← hre, hint]
  rw [show (Real.pi : ℂ) / (b : ℂ) = ((Real.pi / b : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

private lemma integrable_exp_neg_mul_norm_sq_complex {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : ℂ ↦ Real.exp (-b * ‖z‖ ^ 2)) := by
  have hb_re : 0 < (b : ℂ).re := by simpa using hb
  have hint := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) hb_re 0 0
  convert hint.norm using 1
  ext z
  rw [zero_mul, add_zero, show -(b : ℂ) * (‖z‖ : ℂ) ^ 2 = ((-b * ‖z‖ ^ 2 : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_exp_ofReal]

private lemma sum_xiNormSq_add_I_smul_eq_integral {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {n : ℕ} (v : Fin n → ℂ) (z : ℂ) :
    (∑ i : Fin n, (xiNormSq μ (v i * star z) + xiNormSq μ (Complex.I * (v i * star z)))) =
      ∫ p : ℂ × ℂ, gaussianIntDist ((star z * (p.1 - p.2)) • v) ^ 2 ∂(μ.prod μ) := by
  have hcont_re : ∀ w : ℂ, Continuous fun p : ℂ × ℂ ↦ torusDist (w * (p.1 - p.2)).re ^ 2 := fun w ↦
    (continuous_torusDist.comp (Complex.continuous_re.comp
      (continuous_const.mul (continuous_fst.sub continuous_snd)))).pow 2
  have hint_term : ∀ w : ℂ,
      Integrable (fun p : ℂ × ℂ ↦ torusDist (w * (p.1 - p.2)).re ^ 2) (μ.prod μ) := fun w ↦
    Integrable.of_bound (hcont_re w).aestronglyMeasurable (1 / 4) (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hhalf : torusDist (w * (p.1 - p.2)).re ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (torusDist_nonneg _) (torusDist_le_half _) 2
      linarith)
  have hI_re_eq : ∀ (i : Fin n) (p : ℂ × ℂ),
      ((Complex.I * (v i * star z)) * (p.1 - p.2)).re =
        -((v i * star z) * (p.1 - p.2)).im := fun i p ↦ by
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.mul_im]
    ring
  have hint_im : ∀ i : Fin n,
      Integrable (fun p : ℂ × ℂ ↦ torusDist ((v i * star z) * (p.1 - p.2)).im ^ 2)
        (μ.prod μ) := fun i ↦ by
    have hcongr : (fun p : ℂ × ℂ ↦ torusDist ((v i * star z) * (p.1 - p.2)).im ^ 2) =
        fun p : ℂ × ℂ ↦ torusDist ((Complex.I * (v i * star z)) * (p.1 - p.2)).re ^ 2 := by
      ext p; rw [hI_re_eq i p, torusDist_neg]
    rw [hcongr]
    exact hint_term (Complex.I * (v i * star z))
  have hI_eq : ∀ i : Fin n,
      xiNormSq μ (Complex.I * (v i * star z)) =
        ∫ p : ℂ × ℂ, torusDist ((v i * star z) * (p.1 - p.2)).im ^ 2 ∂(μ.prod μ) := fun i ↦ by
    rw [xiNormSq_def]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [hI_re_eq i p, torusDist_neg]
  have hint_pair : ∀ i : Fin n,
      xiNormSq μ (v i * star z) + xiNormSq μ (Complex.I * (v i * star z)) =
        ∫ p : ℂ × ℂ,
          (torusDist ((v i * star z) * (p.1 - p.2)).re ^ 2 +
            torusDist ((v i * star z) * (p.1 - p.2)).im ^ 2) ∂(μ.prod μ) := fun i ↦ by
    rw [xiNormSq_def, hI_eq i, ← integral_add (hint_term (v i * star z)) (hint_im i)]
  have hsum_step :
      (∑ i : Fin n, (xiNormSq μ (v i * star z) + xiNormSq μ (Complex.I * (v i * star z)))) =
        ∑ i : Fin n, ∫ p : ℂ × ℂ,
          (torusDist ((v i * star z) * (p.1 - p.2)).re ^ 2 +
            torusDist ((v i * star z) * (p.1 - p.2)).im ^ 2) ∂(μ.prod μ) :=
    Finset.sum_congr rfl fun i _ ↦ hint_pair i
  let g : Fin n → ℂ × ℂ → ℝ := fun i p ↦
    torusDist ((v i * star z) * (p.1 - p.2)).re ^ 2 +
      torusDist ((v i * star z) * (p.1 - p.2)).im ^ 2
  have hsum_int :
      (∑ i : Fin n, ∫ p : ℂ × ℂ, g i p ∂(μ.prod μ)) =
        ∫ p : ℂ × ℂ, ∑ i : Fin n, g i p ∂(μ.prod μ) :=
    (integral_finsetSum (Finset.univ : Finset (Fin n))
      (f := g) fun i _ ↦ (hint_term (v i * star z)).add (hint_im i)).symm
  have hint_eq :
      (∫ p : ℂ × ℂ, ∑ i : Fin n, g i p ∂(μ.prod μ)) =
        ∫ p : ℂ × ℂ, gaussianIntDist ((star z * (p.1 - p.2)) • v) ^ 2 ∂(μ.prod μ) := by
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only [g]
    rw [gaussianIntDist_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : ((star z * (p.1 - p.2)) • v) i = (v i * star z) * (p.1 - p.2) := by
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hmul]
  exact hsum_step.trans (hsum_int.trans hint_eq)

private lemma integrable_gaussianIntDist_sq {n : ℕ} (v : Fin n → ℂ) (z : ℂ)
    (ν : Measure (ℂ × ℂ)) [IsFiniteMeasure ν] :
    Integrable (fun p : ℂ × ℂ ↦ gaussianIntDist ((star z * (p.1 - p.2)) • v) ^ 2) ν := by
  have hcont_g : Continuous fun p : ℂ × ℂ ↦ gaussianIntDist ((star z * (p.1 - p.2)) • v) ^ 2 := by
    have hcont_d : Continuous (gaussianIntDist (n := n)) := continuous_gaussianIntDist
    have hcont_map : Continuous fun p : ℂ × ℂ ↦ (star z * (p.1 - p.2)) • v := by
      refine continuous_pi fun i ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      fun_prop
    exact (hcont_d.comp hcont_map).pow 2
  refine Integrable.of_bound hcont_g.aestronglyMeasurable ((n : ℝ) / 2)
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), gaussianIntDist_sq]
  calc ∑ i : Fin n,
        (torusDist (((star z * (p.1 - p.2)) • v) i).re ^ 2 +
          torusDist (((star z * (p.1 - p.2)) • v) i).im ^ 2)
      ≤ ∑ _i : Fin n, ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ add_le_add ?_ ?_
        · exact pow_le_pow_left₀ (torusDist_nonneg _) (torusDist_le_half _) 2
        · exact pow_le_pow_left₀ (torusDist_nonneg _) (torusDist_le_half _) 2
    _ = (n : ℝ) / 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma integral_bound_for_good_diff {Cξ f g α : ℝ} (hCξ : 1 ≤ Cξ) (hf : 0 ≤ f)
    (hg : 0 ≤ g) (hα : 0 ≤ α) {n : ℕ} (v : Fin n → ℂ)
    (hdist : ∀ η : ℂ, f ≤ ‖η‖ → ‖η‖ ≤ g → α ≤ gaussianIntDist (η • v))
    {y : ℂ} (hy1 : Cξ⁻¹ ≤ ‖y‖) (hy2 : ‖y‖ ≤ Cξ) :
    ∫ z : ℂ,
        Real.exp (-Cξ⁻¹ * gaussianIntDist ((star z * y) • v) ^ 2 / 2 - Real.pi * ‖z‖ ^ 2) ≤
      Real.exp (-Cξ⁻¹ * α ^ 2 / 2) + 4 * Cξ ^ 2 * f ^ 2 +
        2 * Real.exp (-Real.pi * g ^ 2 / (2 * Cξ ^ 2)) := by
  have hCξ_pos : 0 < Cξ := zero_lt_one.trans_le hCξ
  have hy_pos : 0 < ‖y‖ := (inv_pos.mpr hCξ_pos).trans_le hy1
  have hy_ne : y ≠ 0 := norm_pos_iff.mp hy_pos
  have hconj :
      ∫ z : ℂ, Real.exp
          (-Cξ⁻¹ * gaussianIntDist ((star z * y) • v) ^ 2 / 2 - Real.pi * ‖z‖ ^ 2) =
        ∫ z : ℂ, Real.exp
          (-Cξ⁻¹ * gaussianIntDist ((z * y) • v) ^ 2 / 2 - Real.pi * ‖z‖ ^ 2) := by
    calc ∫ z : ℂ, Real.exp
            (-Cξ⁻¹ * gaussianIntDist ((star z * y) • v) ^ 2 / 2 - Real.pi * ‖z‖ ^ 2)
        = ∫ z : ℂ, Real.exp
            (-Cξ⁻¹ * gaussianIntDist ((Complex.conjLIE z * y) • v) ^ 2 / 2 -
              Real.pi * ‖Complex.conjLIE z‖ ^ 2) := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          simp only [Complex.conjLIE_apply, Complex.norm_conj, Complex.star_def]
      _ = ∫ z : ℂ, Real.exp
            (-Cξ⁻¹ * gaussianIntDist ((z * y) • v) ^ 2 / 2 - Real.pi * ‖z‖ ^ 2) :=
          MeasureTheory.integral_comp Complex.conjLIE (fun z : ℂ ↦
            Real.exp (-Cξ⁻¹ * gaussianIntDist ((z * y) • v) ^ 2 / 2 - Real.pi * ‖z‖ ^ 2))
  have hnorm_div : ∀ z : ℂ, ‖z‖ = ‖z * y‖ / ‖y‖ := fun z ↦ by
    rw [norm_mul, mul_div_cancel_right₀ _ hy_pos.ne']
  have hce :
      (fun z : ℂ ↦ Real.exp
          (-Cξ⁻¹ * gaussianIntDist ((z * y) • v) ^ 2 / 2 - Real.pi * ‖z‖ ^ 2)) =
        fun z : ℂ ↦ Real.exp
          (-Cξ⁻¹ * gaussianIntDist ((z * y) • v) ^ 2 / 2 - Real.pi * (‖z * y‖ / ‖y‖) ^ 2) := by
    ext z; rw [hnorm_div z]
  rw [hconj, hce, integral_comp_complex_mul hy_ne (fun w : ℂ ↦
    Real.exp (-Cξ⁻¹ * gaussianIntDist (w • v) ^ 2 / 2 - Real.pi * (‖w‖ / ‖y‖) ^ 2))]
  let F : ℂ → ℝ := fun w ↦
    Real.exp (-Cξ⁻¹ * gaussianIntDist (w • v) ^ 2 / 2 - Real.pi * (‖w‖ / ‖y‖) ^ 2)
  let h₁ : ℂ → ℝ := fun w ↦
    Real.exp (-Cξ⁻¹ * α ^ 2 / 2) * Real.exp (-Real.pi * (‖w‖ / ‖y‖) ^ 2)
  let h₂ : ℂ → ℝ := (Metric.closedBall (0 : ℂ) f).indicator fun _ ↦ (1 : ℝ)
  let h₃ : ℂ → ℝ := fun w ↦
    Real.exp (-Real.pi * g ^ 2 / (2 * Cξ ^ 2)) * Real.exp (-(Real.pi / 2) * (‖w‖ / ‖y‖) ^ 2)
  have hb₁_pos : 0 < Real.pi / ‖y‖ ^ 2 := by positivity
  have hb₂_pos : 0 < Real.pi / (2 * ‖y‖ ^ 2) := by positivity
  have hpi_y : ∀ w : ℂ, Real.pi * (‖w‖ / ‖y‖) ^ 2 = (Real.pi / ‖y‖ ^ 2) * ‖w‖ ^ 2 := by
    intro w; rw [div_pow]; ring
  have hneg_pi_y : ∀ w : ℂ, -Real.pi * (‖w‖ / ‖y‖) ^ 2 = -(Real.pi / ‖y‖ ^ 2) * ‖w‖ ^ 2 := by
    intro w; rw [div_pow]; ring
  have hneg_pi_y2 : ∀ w : ℂ, -(Real.pi / 2) * (‖w‖ / ‖y‖) ^ 2 =
      -(Real.pi / (2 * ‖y‖ ^ 2)) * ‖w‖ ^ 2 := by
    intro w; rw [div_pow]; ring
  have hh₁_eq : h₁ = fun w : ℂ ↦
      Real.exp (-Cξ⁻¹ * α ^ 2 / 2) * Real.exp (-(Real.pi / ‖y‖ ^ 2) * ‖w‖ ^ 2) :=
    funext fun w ↦ by dsimp only [h₁]; rw [hneg_pi_y w]
  have hh₃_eq : h₃ = fun w : ℂ ↦
      Real.exp (-Real.pi * g ^ 2 / (2 * Cξ ^ 2)) *
        Real.exp (-(Real.pi / (2 * ‖y‖ ^ 2)) * ‖w‖ ^ 2) :=
    funext fun w ↦ by dsimp only [h₃]; rw [hneg_pi_y2 w]
  have hh₁_int : Integrable h₁ := by
    rw [hh₁_eq]
    exact (integrable_exp_neg_mul_norm_sq_complex hb₁_pos).const_mul _
  have hh₂_int : Integrable h₂ := by
    refine (integrableOn_const (hs := ?_)).integrable_indicator measurableSet_closedBall
    have hlt : volume (Metric.closedBall (0 : ℂ) f) < ⊤ := calc
      volume (Metric.closedBall (0 : ℂ) f)
        ≤ ENNReal.ofReal (4 * f ^ 2) := by
          have hsub : Metric.closedBall (0 : ℂ) f ⊆
              Complex.measurableEquivRealProd ⁻¹' (Set.Icc (-f) f ×ˢ Set.Icc (-f) f) := by
            intro z hz
            rw [Metric.mem_closedBall, dist_zero_right] at hz
            exact ⟨abs_le.mp ((Complex.abs_re_le_norm z).trans hz),
              abs_le.mp ((Complex.abs_im_le_norm z).trans hz)⟩
          refine (measure_mono hsub).trans ?_
          rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
              (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
            Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
          exact le_of_eq (by rw [← ENNReal.ofReal_mul (by linarith)]; congr 1; ring)
      _ < ⊤ := ENNReal.ofReal_lt_top
    exact hlt.ne
  have hh₃_int : Integrable h₃ := by
    rw [hh₃_eq]
    exact (integrable_exp_neg_mul_norm_sq_complex hb₂_pos).const_mul _
  have hF_meas : AEStronglyMeasurable F := by
    have hcont_d : Continuous (gaussianIntDist (n := n)) := continuous_gaussianIntDist
    have hcont_smul : Continuous fun w : ℂ ↦ w • v :=
      continuous_pi fun i ↦ (continuous_id.mul continuous_const)
    have hcont_F : Continuous F := by
      have h1 : Continuous fun w : ℂ ↦ gaussianIntDist (w • v) := hcont_d.comp hcont_smul
      dsimp [F]
      fun_prop
    exact hcont_F.aestronglyMeasurable
  have hF_dom : ∀ w : ℂ, ‖F w‖ ≤ Real.exp (-(Real.pi / ‖y‖ ^ 2) * ‖w‖ ^ 2) := fun w ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    rw [← hneg_pi_y]
    have hnn : 0 ≤ Cξ⁻¹ * gaussianIntDist (w • v) ^ 2 / 2 := by positivity
    linarith
  have hF_int : Integrable F :=
    (integrable_exp_neg_mul_norm_sq_complex hb₁_pos).mono' hF_meas (Eventually.of_forall hF_dom)
  have hpt : ∀ w : ℂ, F w ≤ h₁ w + h₂ w + h₃ w := fun w ↦ by
    have hh1_nn : 0 ≤ h₁ w := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hh2_nn : 0 ≤ h₂ w := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w
    have hh3_nn : 0 ≤ h₃ w := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    by_cases hA1 : α ≤ gaussianIntDist (w • v)
    · have hsq : α ^ 2 ≤ gaussianIntDist (w • v) ^ 2 := pow_le_pow_left₀ hα hA1 2
      have hle1 : F w ≤ h₁ w := by
        dsimp [F, h₁]
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hmul : -Cξ⁻¹ * gaussianIntDist (w • v) ^ 2 / 2 ≤ -Cξ⁻¹ * α ^ 2 / 2 := by
          have := mul_le_mul_of_nonneg_left hsq (inv_pos.mpr hCξ_pos).le
          linarith
        linarith
      linarith
    · push Not at hA1
      by_cases hwg : ‖w‖ ≤ g
      · have hw_lt_f : ‖w‖ < f := by
          by_contra hge
          push Not at hge
          exact absurd (hdist w hge hwg) hA1.not_ge
        have hmem : w ∈ Metric.closedBall (0 : ℂ) f := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hw_lt_f.le
        have hle2 : F w ≤ h₂ w := by
          dsimp [F, h₂]
          rw [Set.indicator_of_mem hmem, Real.exp_le_one_iff]
          have h1 : 0 ≤ Cξ⁻¹ * gaussianIntDist (w • v) ^ 2 / 2 := by positivity
          have h2 : 0 ≤ Real.pi * (‖w‖ / ‖y‖) ^ 2 := by positivity
          linarith
        linarith
      · push Not at hwg
        have hle3 : F w ≤ h₃ w := by
          dsimp [F, h₃]
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 : 0 ≤ Cξ⁻¹ * gaussianIntDist (w • v) ^ 2 / 2 := by positivity
          have hg_div : g / Cξ ≤ ‖w‖ / ‖y‖ :=
            div_le_div₀ (norm_nonneg w) hwg.le hy_pos hy2
          have hg_sq : g ^ 2 / Cξ ^ 2 ≤ (‖w‖ / ‖y‖) ^ 2 := by
            rw [← div_pow]
            exact pow_le_pow_left₀ (by positivity) hg_div 2
          have hpi_sq : Real.pi * g ^ 2 / (2 * Cξ ^ 2) ≤ (Real.pi / 2) * (‖w‖ / ‖y‖) ^ 2 :=
            calc Real.pi * g ^ 2 / (2 * Cξ ^ 2)
                = (Real.pi / 2) * (g ^ 2 / Cξ ^ 2) := by ring
              _ ≤ (Real.pi / 2) * (‖w‖ / ‖y‖) ^ 2 :=
                  mul_le_mul_of_nonneg_left hg_sq (by positivity)
          have hneg_g : -Real.pi * g ^ 2 / (2 * Cξ ^ 2) = -(Real.pi * g ^ 2 / (2 * Cξ ^ 2)) := by
            ring
          have hneg_pi : -Real.pi * (‖w‖ / ‖y‖) ^ 2 =
              -(Real.pi / 2) * (‖w‖ / ‖y‖) ^ 2 - (Real.pi / 2) * (‖w‖ / ‖y‖) ^ 2 := by
            ring
          linarith
        linarith
  have hint_le : ∫ w : ℂ, F w ≤ (∫ w : ℂ, h₁ w) + (∫ w : ℂ, h₂ w) + (∫ w : ℂ, h₃ w) := by
    calc ∫ w : ℂ, F w
        ≤ ∫ w : ℂ, (h₁ w + h₂ w + h₃ w) :=
          integral_mono hF_int ((hh₁_int.add hh₂_int).add hh₃_int) hpt
      _ = (∫ w : ℂ, (h₁ w + h₂ w)) + ∫ w : ℂ, h₃ w :=
          integral_add (hh₁_int.add hh₂_int) hh₃_int
      _ = (∫ w : ℂ, h₁ w) + (∫ w : ℂ, h₂ w) + (∫ w : ℂ, h₃ w) := by
          rw [integral_add hh₁_int hh₂_int]
  have hint₁ : (‖y‖ ^ 2)⁻¹ * ∫ w : ℂ, h₁ w = Real.exp (-Cξ⁻¹ * α ^ 2 / 2) := by
    have heq : (∫ w : ℂ, h₁ w) =
        Real.exp (-Cξ⁻¹ * α ^ 2 / 2) * ∫ w : ℂ, Real.exp (-(Real.pi / ‖y‖ ^ 2) * ‖w‖ ^ 2) := by
      rw [hh₁_eq, integral_const_mul]
    rw [heq, integral_exp_neg_mul_norm_sq_complex hb₁_pos]
    have hdiv : Real.pi / (Real.pi / ‖y‖ ^ 2) = ‖y‖ ^ 2 := by
      field_simp [Real.pi_pos.ne', hy_pos.ne']
    rw [hdiv]
    field_simp [hy_pos.ne']
  have hint₂ : (‖y‖ ^ 2)⁻¹ * ∫ w : ℂ, h₂ w ≤ 4 * Cξ ^ 2 * f ^ 2 := by
    have heq : ∫ w : ℂ, h₂ w = (volume (Metric.closedBall (0 : ℂ) f)).toReal := by
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def]
    rw [heq]
    have hy_inv_sq : (‖y‖ ^ 2)⁻¹ ≤ Cξ ^ 2 := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by positivity)
        ((inv_anti₀ (inv_pos.mpr hCξ_pos) hy1).trans_eq (inv_inv Cξ)) 2
    calc (‖y‖ ^ 2)⁻¹ * (volume (Metric.closedBall (0 : ℂ) f)).toReal
        ≤ Cξ ^ 2 * (4 * f ^ 2) :=
          mul_le_mul hy_inv_sq (volume_closedBall_complex_le hf) ENNReal.toReal_nonneg
            (sq_nonneg Cξ)
      _ = 4 * Cξ ^ 2 * f ^ 2 := by ring
  have hint₃ : (‖y‖ ^ 2)⁻¹ * ∫ w : ℂ, h₃ w = 2 * Real.exp (-Real.pi * g ^ 2 / (2 * Cξ ^ 2)) := by
    have heq : (∫ w : ℂ, h₃ w) = Real.exp (-Real.pi * g ^ 2 / (2 * Cξ ^ 2)) *
        ∫ w : ℂ, Real.exp (-(Real.pi / (2 * ‖y‖ ^ 2)) * ‖w‖ ^ 2) := by
      rw [hh₃_eq, integral_const_mul]
    rw [heq, integral_exp_neg_mul_norm_sq_complex hb₂_pos]
    have hdiv : Real.pi / (Real.pi / (2 * ‖y‖ ^ 2)) = 2 * ‖y‖ ^ 2 := by
      field_simp [Real.pi_pos.ne', hy_pos.ne']
    rw [hdiv]
    field_simp [hy_pos.ne']
  calc (‖y‖ ^ 2)⁻¹ * ∫ w : ℂ, F w
      ≤ (‖y‖ ^ 2)⁻¹ * ((∫ w : ℂ, h₁ w) + (∫ w : ℂ, h₂ w) + (∫ w : ℂ, h₃ w)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (‖y‖ ^ 2)⁻¹ * (∫ w : ℂ, h₁ w) + (‖y‖ ^ 2)⁻¹ * (∫ w : ℂ, h₂ w) +
          (‖y‖ ^ 2)⁻¹ * (∫ w : ℂ, h₃ w) := by ring
    _ ≤ Real.exp (-Cξ⁻¹ * α ^ 2 / 2) + 4 * Cξ ^ 2 * f ^ 2 +
          2 * Real.exp (-Real.pi * g ^ 2 / (2 * Cξ ^ 2)) := by
        linarith [hint₁, hint₂, hint₃]

private lemma refined_diophantine_sqrt_bound {Cξ f g α r B : ℝ} (hCξ : 1 ≤ Cξ)
    (hf : 0 ≤ f) {n : ℕ} {v : Fin n → ℂ} {μ : Measure ℂ}
    (hB : B = Real.exp (-Cξ⁻¹ * α ^ 2 / 2) + 4 * Cξ ^ 2 * f ^ 2 +
      2 * Real.exp (-Real.pi * g ^ 2 / (2 * Cξ ^ 2)))
    (hsq_bound : lawLevyConc v μ r ^ 2 ≤ Real.exp (2 * Real.pi * r ^ 2) * B) :
    lawLevyConc v μ r ≤
      2 * Cξ * Real.exp (Real.pi * r ^ 2) *
        (Real.exp (-(Cξ⁻¹ ^ 2 / 4) * g ^ 2) + Real.exp (-(Cξ⁻¹ ^ 2 / 4) * α ^ 2) + f) := by
  have hCξ_pos : 0 < Cξ := zero_lt_one.trans_le hCξ
  have hsqrt_le := Real.sqrt_le_sqrt hsq_bound
  rw [Real.sqrt_sq (lawLevyConc_nonneg v μ r), Real.sqrt_mul (Real.exp_pos _).le] at hsqrt_le
  have hexp_sqrt : Real.sqrt (Real.exp (2 * Real.pi * r ^ 2)) = Real.exp (Real.pi * r ^ 2) := by
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le,
      pow_two (Real.exp _), ← Real.exp_add]
    congr 1; ring
  have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
    fun a b ha hb ↦ by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
      linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  have hB_sqrt : Real.sqrt B ≤
      Real.exp (-Cξ⁻¹ * α ^ 2 / 4) + 2 * Cξ * f +
        Real.sqrt 2 * Real.exp (-Real.pi * g ^ 2 / (4 * Cξ ^ 2)) := by
    rw [hB]
    have hsplit1 :
        Real.sqrt (Real.exp (-Cξ⁻¹ * α ^ 2 / 2) + 4 * Cξ ^ 2 * f ^ 2 +
            2 * Real.exp (-Real.pi * g ^ 2 / (2 * Cξ ^ 2))) ≤
          Real.sqrt (Real.exp (-Cξ⁻¹ * α ^ 2 / 2) + 4 * Cξ ^ 2 * f ^ 2) +
            Real.sqrt (2 * Real.exp (-Real.pi * g ^ 2 / (2 * Cξ ^ 2))) :=
      hsqrt_add _ _ (by positivity) (by positivity)
    have hsplit2 : Real.sqrt (Real.exp (-Cξ⁻¹ * α ^ 2 / 2) + 4 * Cξ ^ 2 * f ^ 2) ≤
        Real.sqrt (Real.exp (-Cξ⁻¹ * α ^ 2 / 2)) + Real.sqrt (4 * Cξ ^ 2 * f ^ 2) :=
      hsqrt_add _ _ (by positivity) (by positivity)
    have hs1 : Real.sqrt (Real.exp (-Cξ⁻¹ * α ^ 2 / 2)) = Real.exp (-Cξ⁻¹ * α ^ 2 / 4) := by
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le,
        pow_two (Real.exp _), ← Real.exp_add]
      congr 1; ring
    have hs2 : Real.sqrt (4 * Cξ ^ 2 * f ^ 2) = 2 * Cξ * f := by
      rw [show 4 * Cξ ^ 2 * f ^ 2 = (2 * Cξ * f) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hs3 : Real.sqrt (2 * Real.exp (-Real.pi * g ^ 2 / (2 * Cξ ^ 2))) =
        Real.sqrt 2 * Real.exp (-Real.pi * g ^ 2 / (4 * Cξ ^ 2)) := by
      rw [Real.sqrt_mul zero_le_two]
      congr 1
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le,
        pow_two (Real.exp _), ← Real.exp_add]
      congr 1; ring
    linarith
  have hterm_g : Real.sqrt 2 * Real.exp (-Real.pi * g ^ 2 / (4 * Cξ ^ 2)) ≤
      2 * Cξ * Real.exp (-(Cξ⁻¹ ^ 2 / 4) * g ^ 2) := by
    have hsqrt2 : Real.sqrt 2 ≤ 2 * Cξ := by
      have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
      linarith
    have hexp_g : Real.exp (-Real.pi * g ^ 2 / (4 * Cξ ^ 2)) ≤
        Real.exp (-(Cξ⁻¹ ^ 2 / 4) * g ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
      rw [show -(Cξ⁻¹ ^ 2 / 4) * g ^ 2 = -(1 * g ^ 2 / (4 * Cξ ^ 2)) by
        field_simp [hCξ_pos.ne']]
      rw [show -Real.pi * g ^ 2 / (4 * Cξ ^ 2) = -(Real.pi * g ^ 2 / (4 * Cξ ^ 2)) by ring,
        neg_le_neg_iff]
      gcongr
    exact mul_le_mul hsqrt2 hexp_g (Real.exp_pos _).le (by positivity)
  have hterm_α : Real.exp (-Cξ⁻¹ * α ^ 2 / 4) ≤
      2 * Cξ * Real.exp (-(Cξ⁻¹ ^ 2 / 4) * α ^ 2) := by
    have hinv_le : Cξ⁻¹ ^ 2 ≤ Cξ⁻¹ := by
      rw [sq]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hCξ_pos.le) (inv_le_one_of_one_le₀ hCξ)
    have hexp_α : Real.exp (-Cξ⁻¹ * α ^ 2 / 4) ≤ Real.exp (-(Cξ⁻¹ ^ 2 / 4) * α ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul : Cξ⁻¹ ^ 2 * α ^ 2 ≤ Cξ⁻¹ * α ^ 2 :=
        mul_le_mul_of_nonneg_right hinv_le (sq_nonneg α)
      linarith
    calc Real.exp (-Cξ⁻¹ * α ^ 2 / 4)
        ≤ Real.exp (-(Cξ⁻¹ ^ 2 / 4) * α ^ 2) := hexp_α
      _ = 1 * Real.exp (-(Cξ⁻¹ ^ 2 / 4) * α ^ 2) := (one_mul _).symm
      _ ≤ 2 * Cξ * Real.exp (-(Cξ⁻¹ ^ 2 / 4) * α ^ 2) := by gcongr; linarith
  have hfinal_sum : Real.sqrt B ≤
      2 * Cξ * (Real.exp (-(Cξ⁻¹ ^ 2 / 4) * g ^ 2) +
        Real.exp (-(Cξ⁻¹ ^ 2 / 4) * α ^ 2) + f) := by
    linarith [hB_sqrt, hterm_g, hterm_α]
  rw [hexp_sqrt] at hsqrt_le
  calc lawLevyConc v μ r
      ≤ Real.exp (Real.pi * r ^ 2) * Real.sqrt B := hsqrt_le
    _ ≤ Real.exp (Real.pi * r ^ 2) * (2 * Cξ * (Real.exp (-(Cξ⁻¹ ^ 2 / 4) * g ^ 2) +
          Real.exp (-(Cξ⁻¹ ^ 2 / 4) * α ^ 2) + f)) :=
        mul_le_mul_of_nonneg_left hfinal_sum (Real.exp_pos _).le
    _ = 2 * Cξ * Real.exp (Real.pi * r ^ 2) *
          (Real.exp (-(Cξ⁻¹ ^ 2 / 4) * g ^ 2) + Real.exp (-(Cξ⁻¹ ^ 2 / 4) * α ^ 2) + f) := by
        ring

/-- **Refined Diophantine small-ball bound**: for `1 ≤ Cξ`, there exist constants
`C ≥ 1` and `c > 0` depending only on `Cξ` such that for any `Cξ`-good complex probability law
`μ`, any vector `v : Fin n → ℂ`, and any `f, g, α ≥ 0` such that
`α ≤ gaussianIntDist (η • v)` whenever `f ≤ ‖η‖ ≤ g`, we have for every `r : ℝ`:
`lawLevyConc v μ r ≤ C * exp (π * r ^ 2) * (exp (-c * g ^ 2) + exp (-c * α ^ 2) + f)`. -/
theorem refined_diophantine_bound {Cξ : ℝ} (hCξ : 1 ≤ Cξ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {μ : Measure ℂ} [IsProbabilityMeasure μ], IsGoodComplexLaw μ Cξ →
        ∀ {n : ℕ} (v : Fin n → ℂ) {f g α : ℝ}, 0 ≤ f → 0 ≤ g → 0 ≤ α →
          (∀ η : ℂ, f ≤ ‖η‖ → ‖η‖ ≤ g → α ≤ gaussianIntDist (η • v)) →
          ∀ r : ℝ,
            lawLevyConc v μ r ≤
              C * Real.exp (Real.pi * r ^ 2) *
                (Real.exp (-c * g ^ 2) + Real.exp (-c * α ^ 2) + f) := by
  have hCξ_pos : 0 < Cξ := zero_lt_one.trans_le hCξ
  refine ⟨2 * Cξ, by linarith, Cξ⁻¹ ^ 2 / 4, by positivity, ?_⟩
  intro μ _ hμ n v f g α hf hg hα hdist r
  let w : Fin (n + n) → ℂ := Fin.append v (Complex.I • v)
  have hdouble : lawLevyConc v μ r ^ 2 ≤
      Real.exp (2 * Real.pi * r ^ 2) * fourierEnergy w μ := by
    have h1 := lawLevyConc_le_exp_mul_fourierEnergy v μ r
    have h2 : lawLevyConc v μ r ≤ Real.exp (Real.pi * r ^ 2) * fourierEnergy (Complex.I • v) μ := by
      rw [← lawLevyConc_I_smul v μ r]
      exact lawLevyConc_le_exp_mul_fourierEnergy (Complex.I • v) μ r
    have hnn := lawLevyConc_nonneg v μ r
    have hmul := mul_le_mul h1 h2 hnn (mul_nonneg (Real.exp_pos _).le (fourierEnergy_nonneg _ _))
    have happ := fourierEnergy_mul_le_append v (Complex.I • v) μ
    calc lawLevyConc v μ r ^ 2
        = lawLevyConc v μ r * lawLevyConc v μ r := sq _
      _ ≤ (Real.exp (Real.pi * r ^ 2) * fourierEnergy v μ) *
            (Real.exp (Real.pi * r ^ 2) * fourierEnergy (Complex.I • v) μ) := hmul
      _ = (Real.exp (Real.pi * r ^ 2) * Real.exp (Real.pi * r ^ 2)) *
            (fourierEnergy v μ * fourierEnergy (Complex.I • v) μ) := by ring
      _ ≤ Real.exp (2 * Real.pi * r ^ 2) * fourierEnergy w μ := by
          rw [← Real.exp_add, show Real.pi * r ^ 2 + Real.pi * r ^ 2 = 2 * Real.pi * r ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left happ (Real.exp_pos _).le
  have hfour := fourierEnergy_le_integral_xiNormSq w μ
  let W : Set (ℂ × ℂ) := {p : ℂ × ℂ | Cξ⁻¹ ≤ ‖p.1 - p.2‖ ∧ ‖p.1 - p.2‖ ≤ Cξ}
  have hW_meas : MeasurableSet W :=
    (measurableSet_le measurable_const (continuous_norm.measurable.comp
      (measurable_fst.sub measurable_snd))).inter
      (measurableSet_le (continuous_norm.measurable.comp
        (measurable_fst.sub measurable_snd)) measurable_const)
  have hW_ge : Cξ⁻¹ ≤ (μ.prod μ).real W := (isGoodComplexLaw_iff.mp hμ).2
  have hW_ne0 : (μ.prod μ) W ≠ 0 := by
    intro h0
    have h0r : (μ.prod μ).real W = 0 := by simp [measureReal_def, h0]
    linarith [inv_pos.mpr hCξ_pos]
  let ν : Measure (ℂ × ℂ) := (μ.prod μ)[|W]
  have hν_prob : IsProbabilityMeasure ν := cond_isProbabilityMeasure hW_ne0
  let distW : ℂ → ℂ × ℂ → ℝ := fun z p ↦ gaussianIntDist ((star z * (p.1 - p.2)) • v) ^ 2
  have hsum_w : ∀ z : ℂ, (∑ k : Fin (n + n), xiNormSq μ (w k * star z)) =
      ∫ p : ℂ × ℂ, distW z p ∂(μ.prod μ) := fun z ↦ by
    have hsplit : (∑ k : Fin (n + n), xiNormSq μ (w k * star z)) =
        ∑ i : Fin n, (xiNormSq μ (v i * star z) + xiNormSq μ (Complex.I * (v i * star z))) := by
      dsimp [w]
      rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change xiNormSq μ (Fin.append v (Complex.I • v) (Fin.castAdd n i) * star z) +
          xiNormSq μ (Fin.append v (Complex.I • v) (Fin.natAdd n i) * star z) = _
      rw [Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rfl
    rw [hsplit, sum_xiNormSq_add_I_smul_eq_integral v z]
  have hcond_ge : ∀ z : ℂ, Cξ⁻¹ * ∫ p : ℂ × ℂ, distW z p ∂ν ≤
      ∑ k : Fin (n + n), xiNormSq μ (w k * star z) := fun z ↦ by
    rw [hsum_w z]
    have hint_prod : Integrable (distW z) (μ.prod μ) :=
      integrable_gaussianIntDist_sq v z (μ.prod μ)
    have hres_le : ∫ p in W, distW z p ∂(μ.prod μ) ≤ ∫ p : ℂ × ℂ, distW z p ∂(μ.prod μ) :=
      setIntegral_le_integral hint_prod (Eventually.of_forall fun p ↦ sq_nonneg _)
    have hcond_eq : ∫ p : ℂ × ℂ, distW z p ∂ν =
        ((μ.prod μ).real W)⁻¹ * ∫ p in W, distW z p ∂(μ.prod μ) := by
      dsimp [ν, ProbabilityTheory.cond]
      rw [integral_smul_measure, smul_eq_mul, measureReal_def,
        ENNReal.toReal_inv]
    have hW_pos : 0 < (μ.prod μ).real W := (inv_pos.mpr hCξ_pos).trans_le hW_ge
    have hmul_eq : (μ.prod μ).real W * ∫ p : ℂ × ℂ, distW z p ∂ν =
        ∫ p in W, distW z p ∂(μ.prod μ) := by
      rw [hcond_eq, ← mul_assoc, mul_inv_cancel₀ hW_pos.ne', one_mul]
    have hint_nu_nn : 0 ≤ ∫ p : ℂ × ℂ, distW z p ∂ν :=
      integral_nonneg fun _ ↦ sq_nonneg _
    calc Cξ⁻¹ * ∫ p : ℂ × ℂ, distW z p ∂ν
        ≤ (μ.prod μ).real W * ∫ p : ℂ × ℂ, distW z p ∂ν :=
          mul_le_mul_of_nonneg_right hW_ge hint_nu_nn
      _ = ∫ p in W, distW z p ∂(μ.prod μ) := hmul_eq
      _ ≤ ∫ p : ℂ × ℂ, distW z p ∂(μ.prod μ) := hres_le
  let Φ : ℂ × ℂ → ℂ → ℝ := fun p z ↦
    Real.exp (-Cξ⁻¹ * distW z p / 2 - Real.pi * ‖z‖ ^ 2)
  have hjensen : ∀ z : ℂ,
      Real.exp (-(∑ k : Fin (n + n), xiNormSq μ (w k * star z)) / 2 - Real.pi * ‖z‖ ^ 2) ≤
        ∫ p : ℂ × ℂ, Φ p z ∂ν := fun z ↦ by
    have hexp_mono :
        Real.exp (-(∑ k : Fin (n + n), xiNormSq μ (w k * star z)) / 2 - Real.pi * ‖z‖ ^ 2) ≤
          Real.exp (-Cξ⁻¹ * (∫ p : ℂ × ℂ, distW z p ∂ν) / 2 - Real.pi * ‖z‖ ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      linarith [hcond_ge z]
    let g : ℝ → ℝ := fun u ↦ Real.exp (-Cξ⁻¹ * u / 2 - Real.pi * ‖z‖ ^ 2)
    have hg_conv : ConvexOn ℝ Set.univ g := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      dsimp [g]
      have harg : -Cξ⁻¹ * (a * x + b * y) / 2 - Real.pi * ‖z‖ ^ 2 =
          a * (-Cξ⁻¹ * x / 2 - Real.pi * ‖z‖ ^ 2) +
            b * (-Cξ⁻¹ * y / 2 - Real.pi * ‖z‖ ^ 2) := by
        calc -Cξ⁻¹ * (a * x + b * y) / 2 - Real.pi * ‖z‖ ^ 2
            = -Cξ⁻¹ * (a * x + b * y) / 2 - (a + b) * (Real.pi * ‖z‖ ^ 2) := by rw [hab, one_mul]
          _ = a * (-Cξ⁻¹ * x / 2 - Real.pi * ‖z‖ ^ 2) +
                b * (-Cξ⁻¹ * y / 2 - Real.pi * ‖z‖ ^ 2) := by ring
      rw [harg]
      exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    have hg_cont : Continuous g := by dsimp [g]; fun_prop
    have hint_dist : Integrable (distW z) ν := integrable_gaussianIntDist_sq v z ν
    have hint_comp : Integrable (g ∘ distW z) ν := by
      have hmeas_c : Continuous fun p : ℂ × ℂ ↦ g (distW z p) := by
        have hcont_d : Continuous (gaussianIntDist (n := n)) := continuous_gaussianIntDist
        have hcont_map : Continuous fun p : ℂ × ℂ ↦ (star z * (p.1 - p.2)) • v := by
          refine continuous_pi fun i ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul]; fun_prop
        have hcont_dw : Continuous (distW z) := (hcont_d.comp hcont_map).pow 2
        exact hg_cont.comp hcont_dw
      exact Integrable.of_bound hmeas_c.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ by
        change ‖g (distW z p)‖ ≤ 1
        dsimp only [g]
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have h1 : 0 ≤ Cξ⁻¹ * distW z p / 2 := by
          dsimp [distW]; positivity
        have h2 : 0 ≤ Real.pi * ‖z‖ ^ 2 := by positivity
        linarith)
    have hj := hg_conv.map_integral_le hg_cont.continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ Set.mem_univ _) hint_dist hint_comp
    exact hexp_mono.trans hj
  have hint_lhs : Integrable (fun z : ℂ ↦
      Real.exp (-(∑ k : Fin (n + n), xiNormSq μ (w k * star z)) / 2 - Real.pi * ‖z‖ ^ 2)) := by
    have hmeas_xi : ∀ k : Fin (n + n), Measurable fun z : ℂ ↦ xiNormSq μ (w k * star z) :=
      fun k ↦ by
        simp_rw [xiNormSq_def]
        refine StronglyMeasurable.measurable ?_
        refine StronglyMeasurable.integral_prod_left (Continuous.stronglyMeasurable ?_)
        have : Continuous torusDist := continuous_torusDist
        fun_prop
    have hmeas_sum : Measurable fun z : ℂ ↦
        -(∑ k : Fin (n + n), xiNormSq μ (w k * star z)) / 2 - Real.pi * ‖z‖ ^ 2 :=
      ((Finset.measurable_sum _ fun k _ ↦ hmeas_xi k).neg.div_const 2).sub (by fun_prop)
    refine (integrable_exp_neg_mul_norm_sq_complex Real.pi_pos).mono'
      (Real.continuous_exp.measurable.comp hmeas_sum).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have hnn : 0 ≤ ∑ k : Fin (n + n), xiNormSq μ (w k * star z) :=
      Finset.sum_nonneg fun _ _ ↦ xiNormSq_nonneg μ _
    linarith
  have hint_prod : Integrable (Function.uncurry Φ) (ν.prod (volume : Measure ℂ)) := by
    have hdom : Integrable (fun q : (ℂ × ℂ) × ℂ ↦ Real.exp (-Real.pi * ‖q.2‖ ^ 2))
        (ν.prod (volume : Measure ℂ)) :=
      (integrable_exp_neg_mul_norm_sq_complex Real.pi_pos).comp_snd ν
    have hcont_unc : Continuous (Function.uncurry Φ) := by
      have hcont_d : Continuous (gaussianIntDist (n := n)) := continuous_gaussianIntDist
      have hcont_map : Continuous fun q : (ℂ × ℂ) × ℂ ↦
          (star q.2 * (q.1.1 - q.1.2)) • v := by
        refine continuous_pi fun i ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]; fun_prop
      have hcont_dw : Continuous fun q : (ℂ × ℂ) × ℂ ↦ distW q.2 q.1 :=
        (hcont_d.comp hcont_map).pow 2
      change Continuous fun q : (ℂ × ℂ) × ℂ ↦
        Real.exp (-Cξ⁻¹ * distW q.2 q.1 / 2 - Real.pi * ‖q.2‖ ^ 2)
      fun_prop
    refine hdom.mono' hcont_unc.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
    change ‖Φ q.1 q.2‖ ≤ Real.exp (-Real.pi * ‖q.2‖ ^ 2)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have hnn : 0 ≤ Cξ⁻¹ * distW q.2 q.1 / 2 := by dsimp [distW]; positivity
    linarith
  have hint_rhs : Integrable (fun z : ℂ ↦ ∫ p : ℂ × ℂ, Φ p z ∂ν) :=
    hint_prod.integral_prod_right
  have hfubini :
      (∫ z : ℂ, ∫ p : ℂ × ℂ, Φ p z ∂ν) = ∫ p : ℂ × ℂ, (∫ z : ℂ, Φ p z) ∂ν :=
    (integral_integral_swap hint_prod).symm
  let B : ℝ := Real.exp (-Cξ⁻¹ * α ^ 2 / 2) + 4 * Cξ ^ 2 * f ^ 2 +
      2 * Real.exp (-Real.pi * g ^ 2 / (2 * Cξ ^ 2))
  have hpt_W : ∀ᵐ p ∂ν, ∫ z : ℂ, Φ p z ≤ B := by
    refine ae_cond_of_forall_mem hW_meas fun p hp ↦ ?_
    exact integral_bound_for_good_diff hCξ hf hg hα v hdist hp.1 hp.2
  have hint_nu_le : ∫ p : ℂ × ℂ, (∫ z : ℂ, Φ p z) ∂ν ≤ B := by
    calc ∫ p : ℂ × ℂ, (∫ z : ℂ, Φ p z) ∂ν
        ≤ ∫ _p : ℂ × ℂ, B ∂ν :=
          integral_mono_ae hint_prod.integral_prod_left (integrable_const B) hpt_W
      _ = B := by simp
  have hsq_bound : lawLevyConc v μ r ^ 2 ≤ Real.exp (2 * Real.pi * r ^ 2) * B := by
    have hint_cmp :
        ∫ z : ℂ, Real.exp
            (-(∑ k : Fin (n + n), xiNormSq μ (w k * star z)) / 2 - Real.pi * ‖z‖ ^ 2) ≤
          ∫ z : ℂ, ∫ p : ℂ × ℂ, Φ p z ∂ν :=
      integral_mono hint_lhs hint_rhs hjensen
    have hle_B : fourierEnergy w μ ≤ B := hfour.trans (hint_cmp.trans (hfubini.le.trans hint_nu_le))
    exact hdouble.trans (mul_le_mul_of_nonneg_left hle_B (Real.exp_pos _).le)
  exact refined_diophantine_sqrt_bound hCξ hf rfl hsq_bound

end RefinedDiophantine

end Papers.arxiv_1908_11255

end
