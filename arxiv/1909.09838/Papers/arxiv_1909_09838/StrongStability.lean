module

public import PaperLib.Analysis.Semigroups.NonUniformStability
public import Papers.arxiv_1909_09838.ImaginaryInjectivity

import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Coupled Wave System with Localized Kelvin–Voigt Damping: Strong Stability

Proves `i ℝ ⊆ resolventSet A` and strong stability of the coupled 1D wave semigroup on `(-1, 1)`
with localized Kelvin–Voigt damping `a = d · 1_{[0, 1]}` (`d > 0`, `c > 0`) from Fathi Hassine and
Nadia Souayeh, *Stability for coupled waves with locally disturbed Kelvin-Voigt damping*
(`arXiv:1909.09838v1`, `main.tex`, Section 3, Theorem 3.1):

* `imag_mem_resolventSet_coupledWaveOp`: `i ℝ ⊆ resolventSet A` for all `c > 0` and `d > 0`,
  via compactness of `W^{1,2}(-1, 1; ℂ) ↪ L²(-1, 1; ℂ)`
  (`W12Complex.isCompactOperator_valueL_interval`), the Fredholm alternative
  (`IsCompactOperator.hasEigenvalue_or_mem_resolventSet`), and `coupledWaveOp_sub_imag_injective`.
* `coupledWaveSemigroup_isStronglyStable`: strong stability of `coupledWaveSemigroup hc hd.le` in
  `CoupledWaveSpace c hc` for all `c > 0` and `d > 0` via the Arendt–Batty–Lyubich–Vũ theorem
  (`TauCeti.Semigroups.StronglyContinuousSemigroup.isStronglyStable_of_imag_subset_resolventSet`).

## Source correspondence

* `arXiv:1909.09838v1` (`main.tex`):
  - Section 3, Theorem 3.1, Step 2 & conclusion (`main.tex:436–547`):
    `imag_mem_resolventSet_coupledWaveOp`, `coupledWaveSemigroup_isStronglyStable`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1909_09838

open Filter _root_.MeasureTheory Set TopologicalSpace intervalIntegral TauCeti Sobolev
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### 1. Weighted inversion helpers and compact Fredholm reduction -/

section ImaginaryResolvent

private def invOnePlusID (μ d : ℝ) : ℂ :=
  (1 + Complex.I * (μ : ℂ) * (d : ℂ))⁻¹

private lemma one_add_i_mul_ne_zero (μ d : ℝ) :
    (1 : ℂ) + Complex.I * (μ : ℂ) * (d : ℂ) ≠ 0 := by
  intro h; have hre := congrArg Complex.re h; simp at hre

private lemma two_add_i_mul_ne_zero (μ d : ℝ) :
    (2 : ℂ) + Complex.I * (μ : ℂ) * (d : ℂ) ≠ 0 := by
  intro h; have hre := congrArg Complex.re h; simp at hre

private def weightMu (μ d : ℝ) (x : ℝ) : ℂ :=
  if x ∈ Icc (0 : ℝ) 1 then invOnePlusID μ d else 1

private lemma norm_invOnePlusID_le_one (μ d : ℝ) : ‖invOnePlusID μ d‖ ≤ 1 := by
  dsimp only [invOnePlusID]
  rw [norm_inv]
  have h1 : (1 : ℝ) ≤ ‖(1 : ℂ) + Complex.I * (μ : ℂ) * (d : ℂ)‖ := by
    have hre : ((1 : ℂ) + Complex.I * (μ : ℂ) * (d : ℂ)).re = 1 := by simp
    rw [← hre]
    exact Complex.re_le_norm _
  exact inv_le_one_of_one_le₀ h1

private lemma norm_weightMu_le_one (μ d x : ℝ) : ‖weightMu μ d x‖ ≤ 1 := by
  dsimp only [weightMu]
  split_ifs
  · exact norm_invOnePlusID_le_one μ d
  · norm_num

private lemma weightMu_measurable (μ d : ℝ) : Measurable (weightMu μ d) :=
  Measurable.ite measurableSet_Icc measurable_const measurable_const

private lemma weightMu_mul_one_add_damping (μ d x : ℝ) :
    weightMu μ d x * (1 + Complex.I * (μ : ℂ) * (dampingCoeff d x : ℂ)) = 1 := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · simp [weightMu, invOnePlusID, hx, inv_mul_cancel₀ (one_add_i_mul_ne_zero μ d)]
  · simp [weightMu, hx]

private lemma intervalIntegrable_weightMu (μ d a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (weightMu μ d) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
    ((weightMu_measurable μ d).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
    (Eventually.of_forall fun x ↦ norm_weightMu_le_one μ d x)

private lemma integral_weightMu_ne_zero (μ d : ℝ) :
    ∫ x in (-1 : ℝ)..1, weightMu μ d x ≠ 0 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_weightMu μ d (-1) 0 (by norm_num))
    (intervalIntegrable_weightMu μ d 0 1 zero_le_one)]
  have hL : ∫ x in (-1 : ℝ)..0, weightMu μ d x = 1 := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ x in Ioo (-1 : ℝ) 0, weightMu μ d x = ∫ _x in Ioo (-1 : ℝ) 0, (1 : ℂ) := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards with x hx
      have hnot : x ∉ Icc (0 : ℝ) 1 := fun hm ↦ not_le_of_gt hx.2 hm.1
      simp [weightMu, hnot]
    rw [hcongr, setIntegral_const]
    simp [Measure.real, Real.volume_Ioo]
  have hR : ∫ x in (0 : ℝ)..1, weightMu μ d x = invOnePlusID μ d := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hcongr : ∫ x in Ioc (0 : ℝ) 1, weightMu μ d x =
        ∫ _x in Ioc (0 : ℝ) 1, invOnePlusID μ d := by
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards with x hx
      simp [weightMu, Ioc_subset_Icc_self hx]
    rw [hcongr, setIntegral_const]
    simp [Measure.real, Real.volume_Ioc]
  rw [hL, hR]
  have hsum : (1 : ℂ) + invOnePlusID μ d =
      ((2 : ℂ) + Complex.I * (μ : ℂ) * (d : ℂ)) * invOnePlusID μ d := by
    dsimp only [invOnePlusID]
    have hne := one_add_i_mul_ne_zero μ d
    field_simp [hne]; ring
  rw [hsum]
  exact mul_ne_zero (two_add_i_mul_ne_zero μ d) (inv_ne_zero (one_add_i_mul_ne_zero μ d))

private lemma memLp_weightMu_mul (μ d : ℝ)
    (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    MemLp (fun x ↦ weightMu μ d x * f x) 2 (volume.restrict (omegaFull : Set ℝ)) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ weightMu μ d x * f x)
      (volume.restrict (omegaFull : Set ℝ)) :=
    ((weightMu_measurable μ d).aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
      (Lp.memLp f).aestronglyMeasurable
  refine (Lp.memLp f).norm.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_weightMu_le_one μ d x) (norm_nonneg _)).trans_eq
    (one_mul _)

private def weightMuL (μ d : ℝ) :
    Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)) →L[ℂ]
      Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_weightMu_mul μ d f).toLp (fun x ↦ weightMu μ d x * f x)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_weightMu_mul μ d (f + g)),
          Lp.coeFn_add ((memLp_weightMu_mul μ d f).toLp _) ((memLp_weightMu_mul μ d g).toLp _),
          MemLp.coeFn_toLp (memLp_weightMu_mul μ d f),
          MemLp.coeFn_toLp (memLp_weightMu_mul μ d g),
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun z f ↦ by
        rw [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_weightMu_mul μ d (z • f)),
          Lp.coeFn_smul z ((memLp_weightMu_mul μ d f).toLp _),
          MemLp.coeFn_toLp (memLp_weightMu_mul μ d f),
          Lp.coeFn_smul z f] with x h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
    1
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_weightMu_mul μ d f)] with x hx
      rw [hx]
      calc ‖weightMu μ d x * f x‖ = ‖weightMu μ d x‖ * ‖f x‖ := norm_mul _ _
        _ ≤ 1 * ‖f x‖ := mul_le_mul_of_nonneg_right (norm_weightMu_le_one μ d x) (norm_nonneg _)
        _ = ‖f x‖ := one_mul _

private lemma weightMuL_apply_ae (μ d : ℝ)
    (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    (weightMuL μ d f : ℝ → ℂ) =ᵐ[volume.restrict (omegaFull : Set ℝ)]
      fun x ↦ weightMu μ d x * f x :=
  MemLp.coeFn_toLp (memLp_weightMu_mul μ d f)

private lemma norm_weightMuL_apply_le (μ d : ℝ)
    (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    ‖weightMuL μ d f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [weightMuL_apply_ae μ d f] with x hx
  rw [hx, norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_weightMu_le_one μ d x) (norm_nonneg _)).trans_eq
    (one_mul _)

private lemma lp_integrableOn_omegaFull'
    (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    IntegrableOn (f : ℝ → ℂ) (Ioo (-1 : ℝ) 1) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) := ⟨by simp⟩
  exact (Lp.memLp f).integrable one_le_two

private lemma lp_intervalIntegrable_omegaFull'
    (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    IntervalIntegrable (f : ℝ → ℂ) volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
    (lp_integrableOn_omegaFull' f)

private lemma isInH1Interval_primitive_omegaFull'
    (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    IsInH1Interval (-1) 1 (fun t ↦ ∫ r in (-1 : ℝ)..t, (f : ℝ → ℂ) r) := by
  have hcont : ContinuousOn (fun t ↦ ∫ r in (-1 : ℝ)..t, (f : ℝ → ℂ) r) (Icc (-1 : ℝ) 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (lp_intervalIntegrable_omegaFull' f) (show (-1 : ℝ) ∈ uIcc (-1 : ℝ) 1 by simp)
    simpa only [uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)] using h
  exact isInH1Interval_of_integral_eq_sub hcont (Lp.memLp f) fun t _ ↦ by
    simp [intervalIntegral.integral_same]

private lemma lp_integral_norm_sq_eq_omegaFull'
    (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    ∫ x in Ioo (-1 : ℝ) 1, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex,
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Complex.reCLM_apply, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]

private lemma lp_integral_norm_le_sqrt_two_mul_norm'
    (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    ∫ r in Ioo (-1 : ℝ) 1, ‖f r‖ ≤ Real.sqrt 2 * ‖f‖ := by
  set c0 : ℝ := ‖f‖ / Real.sqrt 2
  have hnonneg : 0 ≤ ∫ r in Ioo (-1 : ℝ) 1, (‖f r‖ - c0) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hint_sq : IntegrableOn (fun r ↦ ‖f r‖ ^ 2) (Ioo (-1 : ℝ) 1) volume :=
    (Lp.memLp f).norm.integrable_sq
  have hint_lin : IntegrableOn (fun r ↦ 2 * c0 * ‖f r‖) (Ioo (-1 : ℝ) 1) volume :=
    (lp_integrableOn_omegaFull' f).norm.const_mul (2 * c0)
  have hint_c : IntegrableOn (fun _ : ℝ ↦ c0 ^ 2) (Ioo (-1 : ℝ) 1) volume :=
    integrableOn_const measure_Ioo_lt_top.ne
  have hexp : ∫ r in Ioo (-1 : ℝ) 1, (‖f r‖ - c0) ^ 2 =
      (∫ r in Ioo (-1 : ℝ) 1, ‖f r‖ ^ 2) - (∫ r in Ioo (-1 : ℝ) 1, 2 * c0 * ‖f r‖) +
        (∫ _r in Ioo (-1 : ℝ) 1, c0 ^ 2) := by
    have h1 : ∀ r, (‖f r‖ - c0) ^ 2 = (‖f r‖ ^ 2 - 2 * c0 * ‖f r‖) + c0 ^ 2 := fun r ↦ by ring
    simp_rw [h1]
    exact (MeasureTheory.integral_add (hint_sq.sub hint_lin) hint_c).trans
      (congrArg (· + ∫ _r in Ioo (-1 : ℝ) 1, c0 ^ 2) (MeasureTheory.integral_sub hint_sq hint_lin))
  rw [hexp, lp_integral_norm_sq_eq_omegaFull' f, MeasureTheory.integral_const_mul,
    setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
    show (1 : ℝ) - (-1) = 2 by norm_num, ENNReal.toReal_ofReal (by norm_num)] at hnonneg
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hc0_sq : 2 * c0 ^ 2 = ‖f‖ ^ 2 := by
    dsimp only [c0]; rw [div_pow, Real.sq_sqrt (by norm_num)]; field_simp
  have hmul : 2 * c0 * (∫ r in Ioo (-1 : ℝ) 1, ‖f r‖) ≤ 2 * ‖f‖ ^ 2 := by linarith
  have hmul2 : (2 / Real.sqrt 2) * (‖f‖ * ∫ r in Ioo (-1 : ℝ) 1, ‖f r‖) ≤
      (2 / Real.sqrt 2) * (‖f‖ * (Real.sqrt 2 * ‖f‖)) := by
    have hlhs : (2 / Real.sqrt 2) * (‖f‖ * ∫ r in Ioo (-1 : ℝ) 1, ‖f r‖) =
        2 * c0 * (∫ r in Ioo (-1 : ℝ) 1, ‖f r‖) := by dsimp only [c0]; ring
    have hrhs : (2 / Real.sqrt 2) * (‖f‖ * (Real.sqrt 2 * ‖f‖)) = 2 * ‖f‖ ^ 2 := by
      field_simp [hsq2]
    linarith
  have hpos2 : 0 < 2 / Real.sqrt 2 := by positivity
  have hprod := le_of_mul_le_mul_left hmul2 hpos2
  by_cases hf0 : ‖f‖ = 0
  · have hf_eq : f = 0 := norm_eq_zero.mp hf0
    have hae : (f : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] (0 : ℝ → ℂ) := by
      rw [hf_eq]; exact Lp.coeFn_zero ℂ 2 _
    have hae0 : (fun r ↦ ‖(f : ℝ → ℂ) r‖) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        (fun _ : ℝ ↦ (0 : ℝ)) := hae.mono fun a ha ↦ by simp [ha]
    rw [MeasureTheory.integral_congr_ae hae0]
    simp
  · exact le_of_mul_le_mul_left hprod (lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0))

private lemma lp_norm_intervalIntegral_le'
    (f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ‖∫ r in (-1 : ℝ)..t, (f : ℝ → ℂ) r‖ ≤ Real.sqrt 2 * ‖f‖ := by
  have hint_norm := lp_integral_norm_le_sqrt_two_mul_norm' f
  have h1 : ‖∫ r in (-1 : ℝ)..t, (f : ℝ → ℂ) r‖ ≤ ∫ r in (-1 : ℝ)..t, ‖f r‖ :=
    intervalIntegral.norm_integral_le_integral_norm ht.1
  have h2 : ∫ r in (-1 : ℝ)..t, ‖f r‖ ≤ ∫ r in Ioo (-1 : ℝ) 1, ‖f r‖ := by
    rw [intervalIntegral.integral_of_le ht.1, ← integral_Ioc_eq_integral_Ioo]
    have hfull : IntegrableOn (fun r ↦ ‖f r‖) (Ioc (-1 : ℝ) 1) volume := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]; exact (lp_integrableOn_omegaFull' f).norm
    exact setIntegral_mono_set hfull (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ hx ↦ ⟨hx.1, hx.2.trans ht.2⟩)
  exact (h1.trans h2).trans hint_norm

private lemma lp_norm_le_of_ae_bound_omegaFull'
    {f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1), ‖f t‖ ≤ M) :
    ‖f‖ ≤ Real.sqrt 2 * M := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hsq : ∫ t in Ioo (-1 : ℝ) 1, ‖f t‖ ^ 2 = ‖f‖ ^ 2 := lp_integral_norm_sq_eq_omegaFull' f
  have hconst : ∫ _t in Ioo (-1 : ℝ) 1, M ^ 2 = (Real.sqrt 2 * M) ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      show (1 : ℝ) - (-1) = 2 by norm_num, ENNReal.toReal_ofReal (by norm_num),
      mul_pow, Real.sq_sqrt (by norm_num)]
  rw [← hsq, ← hconst]
  refine setIntegral_mono_ae_restrict ((Lp.memLp f).norm.integrable_sq)
    (integrableOn_const measure_Ioo_lt_top.ne) ?_
  filter_upwards [hf] with t ht
  exact pow_le_pow_left₀ (norm_nonneg _) ht 2

private lemma norm_w12ZeroSubmodule_le_three_mul_grad
    (u : w12ZeroSubmodule volume omegaFull) :
    ‖u‖ ≤ 3 * ‖W12Complex.grad u.1‖ := by
  have hp := W12Complex.norm_value_le_mul_norm_grad_of_mem_w12ZeroSubmodule
    (a := -1) (b := 1) (by norm_num) u.2
  rw [show (1 : ℝ) - (-1) = 2 by norm_num] at hp
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  change ‖u.1‖ ^ 2 ≤ (3 * ‖W12Complex.grad u.1‖) ^ 2
  rw [W12Complex.norm_sq_eq_value_add_grad]
  nlinarith [norm_nonneg (W12Complex.value u.1), norm_nonneg (W12Complex.grad u.1)]

private lemma exists_u1_step_imag (μ d : ℝ)
    (rhs_u rhs_f1 : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    ∃ (u1 : w12ZeroSubmodule volume omegaFull) (stressSum : W12Complex volume omegaFull),
      W12Complex.value stressSum =
          W12Complex.grad u1.1 + dampingMulL d ((Complex.I * (μ : ℂ)) • W12Complex.grad u1.1) -
            dampingMulL d rhs_f1 ∧
        W12Complex.grad stressSum = rhs_u ∧
        ‖u1‖ ≤ 3 * ((4 * Real.sqrt 2 / ‖∫ x in (-1 : ℝ)..1, weightMu μ d x‖ + 2 * Real.sqrt 2) *
          ‖rhs_u‖ + (2 / ‖∫ x in (-1 : ℝ)..1, weightMu μ d x‖ + 1) * |d| * ‖rhs_f1‖) := by
  let S₀ : ℝ → ℂ := fun t ↦ ∫ r in (-1 : ℝ)..t, (rhs_u : ℝ → ℂ) r
  have hS₀_h1 : IsInH1Interval (-1) 1 S₀ := isInH1Interval_primitive_omegaFull' rhs_u
  have hS₀_int : IntervalIntegrable S₀ volume (-1) 1 :=
    (hS₀_h1.continuousOn.mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
  have hint_w : IntervalIntegrable (weightMu μ d) volume (-1) 1 :=
    intervalIntegrable_weightMu μ d (-1) 1 (by norm_num)
  let dm_f : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)) := dampingMulL d rhs_f1
  have hint_wS : IntervalIntegrable (fun r ↦ weightMu μ d r * (S₀ r + (dm_f : ℝ → ℂ) r))
      volume (-1) 1 := by
    have hsum_int : IntervalIntegrable (fun r ↦ S₀ r + (dm_f : ℝ → ℂ) r) volume (-1) 1 :=
      hS₀_int.add (lp_intervalIntegrable_omegaFull' dm_f)
    have hmeas : AEStronglyMeasurable (fun r ↦ weightMu μ d r * (S₀ r + (dm_f : ℝ → ℂ) r))
        (volume.restrict (Ioc (-1 : ℝ) 1)) :=
      ((weightMu_measurable μ d).aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 hsum_int).1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 hsum_int).norm).mono'
      hmeas (Eventually.of_forall fun r ↦ ?_)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (norm_weightMu_le_one μ d r) (norm_nonneg _)).trans_eq
      (one_mul _)
  set Wint : ℂ := ∫ r in (-1 : ℝ)..1, weightMu μ d r
  have hWint_ne : Wint ≠ 0 := integral_weightMu_ne_zero μ d
  let k : ℂ := -(∫ r in (-1 : ℝ)..1, weightMu μ d r * (S₀ r + (dm_f : ℝ → ℂ) r)) / Wint
  let S₁ : ℝ → ℂ := fun t ↦ S₀ t + k
  have hS₁_h1 : IsInH1Interval (-1) 1 S₁ := hS₀_h1.add (isInH1Interval_const (-1) 1 k)
  obtain ⟨s, hs_val, hs_grad, _⟩ :=
    W12Complex.exists_of_isInH1Interval (a := -1) (b := 1) (by norm_num) hS₁_h1
  have hs_grad_eq : W12Complex.grad s = rhs_u := by
    have hweak := (hasWeakLineDerivOn_intervalIntegral_left (lp_integrableOn_omegaFull' rhs_u)).add
      (hasWeakLineDerivOn_const (μ := volume) (Ω := omegaFull) (v := 1) k)
    exact Lp.ext (hs_grad.trans (hS₁_h1.ae_eq_deriv
      (hweak.congr_ae_deriv (EventuallyEq.of_eq (add_zero _)))).symm)
  let p : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)) :=
    weightMuL μ d (W12Complex.value s + dm_f)
  have hp_ae : (p : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun r ↦ weightMu μ d r * (S₀ r + (dm_f : ℝ → ℂ) r) + k * weightMu μ d r := by
    filter_upwards [weightMuL_apply_ae μ d (W12Complex.value s + dm_f),
      Lp.coeFn_add (W12Complex.value s) dm_f, hs_val] with r h1 h2 h3
    rw [h1, h2, Pi.add_apply, h3]; dsimp only [S₁]; ring
  have hp_int_zero : ∫ r in (-1 : ℝ)..1, (p : ℝ → ℂ) r = 0 := by
    have h1 : ∫ r in (-1 : ℝ)..1, (p : ℝ → ℂ) r =
        ∫ r in (-1 : ℝ)..1, (weightMu μ d r * (S₀ r + (dm_f : ℝ → ℂ) r) + k * weightMu μ d r) := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae hp_ae
    rw [h1, intervalIntegral.integral_add hint_wS (hint_w.const_mul k),
      intervalIntegral.integral_const_mul]
    change (∫ r in (-1 : ℝ)..1, weightMu μ d r * (S₀ r + (dm_f : ℝ → ℂ) r)) + k * Wint = 0
    dsimp only [k]; rw [div_mul_cancel₀ _ hWint_ne]; ring
  let U₁ : ℝ → ℂ := fun t ↦ ∫ r in (-1 : ℝ)..t, (p : ℝ → ℂ) r
  have hU₁_h1z : IsInH1ZeroInterval (-1) 1 U₁ :=
    isInH1ZeroInterval_iff.mpr ⟨isInH1Interval_primitive_omegaFull' p, by simp [U₁], hp_int_zero⟩
  obtain ⟨u1_w, hu1_val, hu1_grad, _⟩ :=
    W12Complex.exists_of_isInH1Interval (a := -1) (b := 1) (by norm_num) hU₁_h1z.isInH1Interval
  have hu1_mem : u1_w ∈ w12ZeroSubmodule volume omegaFull :=
    W12Complex.mem_w12ZeroSubmodule_of_exists_isInH1ZeroInterval (by norm_num) hU₁_h1z hu1_val
  have hu1_grad_eq : W12Complex.grad u1_w = p := Lp.ext <| hu1_grad.trans <|
    (hU₁_h1z.isInH1Interval.ae_eq_deriv
      (hasWeakLineDerivOn_intervalIntegral_left (lp_integrableOn_omegaFull' p))).symm
  have hstress : W12Complex.value s =
      W12Complex.grad u1_w + dampingMulL d ((Complex.I * (μ : ℂ)) • W12Complex.grad u1_w) -
        dampingMulL d rhs_f1 := by
    apply Lp.ext
    filter_upwards [weightMuL_apply_ae μ d (W12Complex.value s + dm_f),
      Lp.coeFn_add (W12Complex.value s) dm_f,
      Lp.coeFn_sub (W12Complex.grad u1_w +
        dampingMulL d ((Complex.I * (μ : ℂ)) • W12Complex.grad u1_w)) dm_f,
      Lp.coeFn_add (W12Complex.grad u1_w)
        (dampingMulL d ((Complex.I * (μ : ℂ)) • W12Complex.grad u1_w)),
      dampingMulL_apply_ae d ((Complex.I * (μ : ℂ)) • W12Complex.grad u1_w),
      Lp.coeFn_smul (Complex.I * (μ : ℂ)) (W12Complex.grad u1_w)]
      with x h1 h2 h3 h4 h5 h6
    have hu1x : W12Complex.grad u1_w x =
        weightMu μ d x * (W12Complex.value s x + dm_f x) := by
      rw [hu1_grad_eq]
      change p x = _
      rw [h1, h2, Pi.add_apply]
    rw [h3, Pi.sub_apply, h4, Pi.add_apply, h5, h6, Pi.smul_apply, smul_eq_mul, hu1x]
    have hmul : weightMu μ d x * (W12Complex.value s x + dm_f x) +
        (dampingCoeff d x : ℂ) * (Complex.I * (μ : ℂ) *
          (weightMu μ d x * (W12Complex.value s x + dm_f x))) - dm_f x =
        (weightMu μ d x * (1 + Complex.I * (μ : ℂ) * (dampingCoeff d x : ℂ))) *
          (W12Complex.value s x + dm_f x) - dm_f x := by ring
    rw [hmul, weightMu_mul_one_add_damping, one_mul, add_sub_cancel_right]
  have hS₀_bd : ∀ t ∈ Icc (-1 : ℝ) 1, ‖S₀ t‖ ≤ Real.sqrt 2 * ‖rhs_u‖ := fun _ ht ↦
    lp_norm_intervalIntegral_le' rhs_u ht
  have hdm_bd : ‖dm_f‖ ≤ |d| * ‖rhs_f1‖ := norm_dampingMulL_apply_le d rhs_f1
  have hnum_bd : ‖∫ r in (-1 : ℝ)..1, weightMu μ d r * (S₀ r + (dm_f : ℝ → ℂ) r)‖ ≤
      2 * Real.sqrt 2 * ‖rhs_u‖ + Real.sqrt 2 * ‖dm_f‖ := by
    have hcongr : (fun r ↦ weightMu μ d r * (S₀ r + (dm_f : ℝ → ℂ) r)) =
        fun r ↦ weightMu μ d r * S₀ r + weightMu μ d r * (dm_f : ℝ → ℂ) r := by
      ext r; ring
    have hi1 : IntervalIntegrable (fun r ↦ weightMu μ d r * S₀ r) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 hS₀_int).norm).mono'
        (((weightMu_measurable μ d).aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 hS₀_int).1)
        (Eventually.of_forall fun r ↦ by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (norm_weightMu_le_one μ d r) (norm_nonneg _)).trans_eq
            (one_mul _))
    have hi2 : IntervalIntegrable (fun r ↦ weightMu μ d r * (dm_f : ℝ → ℂ) r) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1
          (lp_intervalIntegrable_omegaFull' dm_f)).norm).mono'
        (((weightMu_measurable μ d).aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1
            (lp_intervalIntegrable_omegaFull' dm_f)).1)
        (Eventually.of_forall fun r ↦ by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (norm_weightMu_le_one μ d r) (norm_nonneg _)).trans_eq
            (one_mul _))
    rw [hcongr, intervalIntegral.integral_add hi1 hi2]
    have h1 : ‖∫ r in (-1 : ℝ)..1, weightMu μ d r * S₀ r‖ ≤ 2 * Real.sqrt 2 * ‖rhs_u‖ := by
      calc ‖∫ r in (-1 : ℝ)..1, weightMu μ d r * S₀ r‖
          ≤ ∫ r in (-1 : ℝ)..1, ‖weightMu μ d r * S₀ r‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by norm_num)
        _ ≤ ∫ _r in (-1 : ℝ)..1, (Real.sqrt 2 * ‖rhs_u‖) := by
            rw [intervalIntegral.integral_of_le (by norm_num),
              intervalIntegral.integral_of_le (by norm_num),
              integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
            refine setIntegral_mono_ae_restrict
              ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1 hi1.norm)
              (integrableOn_const measure_Ioo_lt_top.ne) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
            rw [norm_mul]
            exact ((mul_le_mul_of_nonneg_right (norm_weightMu_le_one μ d r)
              (norm_nonneg _)).trans_eq (one_mul _)).trans (hS₀_bd r (Ioo_subset_Icc_self hr))
        _ = 2 * Real.sqrt 2 * ‖rhs_u‖ := by
            rw [intervalIntegral.integral_const, show (1 : ℝ) - (-1) = 2 by norm_num, smul_eq_mul]
            ring
    have h2 : ‖∫ r in (-1 : ℝ)..1, weightMu μ d r * (dm_f : ℝ → ℂ) r‖ ≤ Real.sqrt 2 * ‖dm_f‖ := by
      calc ‖∫ r in (-1 : ℝ)..1, weightMu μ d r * (dm_f : ℝ → ℂ) r‖
          ≤ ∫ r in (-1 : ℝ)..1, ‖weightMu μ d r * (dm_f : ℝ → ℂ) r‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by norm_num)
        _ ≤ ∫ r in (-1 : ℝ)..1, ‖(dm_f : ℝ → ℂ) r‖ := by
            rw [intervalIntegral.integral_of_le (by norm_num),
              intervalIntegral.integral_of_le (by norm_num),
              integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
            refine setIntegral_mono_ae_restrict
              ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1 hi2.norm)
              (lp_integrableOn_omegaFull' dm_f).norm ?_
            filter_upwards with r
            rw [norm_mul]
            exact (mul_le_mul_of_nonneg_right (norm_weightMu_le_one μ d r)
              (norm_nonneg _)).trans_eq (one_mul _)
        _ ≤ Real.sqrt 2 * ‖dm_f‖ := by
            rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
            exact lp_integral_norm_le_sqrt_two_mul_norm' dm_f
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hk_bd : ‖k‖ ≤ (2 * Real.sqrt 2 * ‖rhs_u‖ + Real.sqrt 2 * ‖dm_f‖) / ‖Wint‖ := by
    dsimp only [k]; rw [norm_div, norm_neg]
    exact div_le_div_of_nonneg_right hnum_bd (norm_nonneg _)
  have hs_val_bd : ‖W12Complex.value s‖ ≤ 2 * ‖rhs_u‖ + Real.sqrt 2 * ‖k‖ := by
    have h1 : ‖W12Complex.value s‖ ≤ Real.sqrt 2 * (Real.sqrt 2 * ‖rhs_u‖ + ‖k‖) := by
      refine lp_norm_le_of_ae_bound_omegaFull' (by positivity) ?_
      filter_upwards [hs_val, ae_restrict_mem measurableSet_Ioo] with r hr hrI
      rw [hr]; dsimp only [S₁]
      exact (norm_add_le _ _).trans (add_le_add (hS₀_bd r (Ioo_subset_Icc_self hrI)) le_rfl)
    calc ‖W12Complex.value s‖ ≤ Real.sqrt 2 * (Real.sqrt 2 * ‖rhs_u‖ + ‖k‖) := h1
      _ = (Real.sqrt 2 * Real.sqrt 2) * ‖rhs_u‖ + Real.sqrt 2 * ‖k‖ := by ring
      _ = 2 * ‖rhs_u‖ + Real.sqrt 2 * ‖k‖ := by rw [Real.mul_self_sqrt (by norm_num)]
  have hp_bd : ‖p‖ ≤ ‖W12Complex.value s‖ + ‖dm_f‖ :=
    (norm_weightMuL_apply_le μ d (W12Complex.value s + dm_f)).trans (norm_add_le _ _)
  have hu1_grad_bd : ‖W12Complex.grad u1_w‖ ≤
      (4 * Real.sqrt 2 / ‖Wint‖ + 2 * Real.sqrt 2) * ‖rhs_u‖ +
        (2 / ‖Wint‖ + 1) * |d| * ‖rhs_f1‖ := by
    rw [hu1_grad_eq]
    have hW_pos : 0 < ‖Wint‖ := norm_pos_iff.mpr hWint_ne
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h1 : ‖p‖ ≤ (2 + 2 * (Real.sqrt 2 * Real.sqrt 2) / ‖Wint‖) * ‖rhs_u‖ +
        (1 + Real.sqrt 2 * Real.sqrt 2 / ‖Wint‖) * ‖dm_f‖ := by
      calc ‖p‖ ≤ ‖W12Complex.value s‖ + ‖dm_f‖ := hp_bd
        _ ≤ (2 * ‖rhs_u‖ + Real.sqrt 2 * ‖k‖) + ‖dm_f‖ := add_le_add hs_val_bd le_rfl
        _ ≤ (2 * ‖rhs_u‖ + Real.sqrt 2 *
              ((2 * Real.sqrt 2 * ‖rhs_u‖ + Real.sqrt 2 * ‖dm_f‖) / ‖Wint‖)) + ‖dm_f‖ := by
            gcongr
        _ = (2 + 2 * (Real.sqrt 2 * Real.sqrt 2) / ‖Wint‖) * ‖rhs_u‖ +
              (1 + Real.sqrt 2 * Real.sqrt 2 / ‖Wint‖) * ‖dm_f‖ := by ring
    rw [hsq2] at h1
    have h2 : 2 ≤ 2 * Real.sqrt 2 := by
      have : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      linarith
    have h4 : (2 + 2 * 2 / ‖Wint‖) * ‖rhs_u‖ ≤
        (4 * Real.sqrt 2 / ‖Wint‖ + 2 * Real.sqrt 2) * ‖rhs_u‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [add_comm (4 * Real.sqrt 2 / ‖Wint‖)]
      have hdiv : 2 * 2 / ‖Wint‖ ≤ 4 * Real.sqrt 2 / ‖Wint‖ :=
        div_le_div_of_nonneg_right (by linarith) hW_pos.le
      linarith
    have h5 : (1 + 2 / ‖Wint‖) * ‖dm_f‖ ≤ (2 / ‖Wint‖ + 1) * (|d| * ‖rhs_f1‖) := by
      rw [add_comm (2 / ‖Wint‖)]
      exact mul_le_mul_of_nonneg_left hdm_bd (by positivity)
    calc ‖p‖ ≤ (2 + 2 * 2 / ‖Wint‖) * ‖rhs_u‖ + (1 + 2 / ‖Wint‖) * ‖dm_f‖ := h1
      _ ≤ (4 * Real.sqrt 2 / ‖Wint‖ + 2 * Real.sqrt 2) * ‖rhs_u‖ +
            (2 / ‖Wint‖ + 1) * (|d| * ‖rhs_f1‖) := add_le_add h4 h5
      _ = (4 * Real.sqrt 2 / ‖Wint‖ + 2 * Real.sqrt 2) * ‖rhs_u‖ +
            (2 / ‖Wint‖ + 1) * |d| * ‖rhs_f1‖ := by ring
  refine ⟨⟨u1_w, hu1_mem⟩, s, hstress, hs_grad_eq, ?_⟩
  exact (norm_w12ZeroSubmodule_le_three_mul_grad ⟨u1_w, hu1_mem⟩).trans
    (mul_le_mul_of_nonneg_left hu1_grad_bd (by norm_num))

private lemma exists_v1_step_imag {c : ℝ} (hc : 0 < c)
    (rhs_v : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    ∃ (v1W : W22Complex volume omegaFull)
      (hv1 : W22Complex.lowerOrder v1W ∈ w12ZeroSubmodule volume omegaFull),
      (c : ℂ) • W22Complex.secondDeriv v1W = rhs_v ∧
        ‖(⟨W22Complex.lowerOrder v1W, hv1⟩ : w12ZeroSubmodule volume omegaFull)‖ ≤
          (6 / c) * ‖rhs_v‖ := by
  let g_v : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)) := (1 / (c : ℂ)) • rhs_v
  obtain ⟨v1W, hv1_mem, hv1_sec⟩ :=
    W22Complex.exists_lowerOrder_mem_w12ZeroSubmodule_and_secondDeriv_eq (a := -1) (b := 1)
      (by norm_num) g_v
  have hsec_eq : (c : ℂ) • W22Complex.secondDeriv v1W = rhs_v := by
    rw [hv1_sec, smul_smul, one_div, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'), one_smul]
  have hgv_norm : ‖g_v‖ = (1 / c) * ‖rhs_v‖ := by
    dsimp only [g_v]
    rw [norm_smul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hgrad_le : ‖W12Complex.grad (W22Complex.lowerOrder v1W)‖ ≤ 2 * ‖g_v‖ := by
    have hibp := inner_secondDeriv_value_eq_neg_of_right_zero (a := -1) (b := 1) (by norm_num)
      v1W hv1_mem
    have hre_sq : ‖W12Complex.grad (W22Complex.lowerOrder v1W)‖ ^ 2 =
        -(⟪W22Complex.secondDeriv v1W,
          W12Complex.value (W22Complex.lowerOrder v1W)⟫_ℂ).re := by
      rw [hibp, Complex.neg_re, neg_neg, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
    have hcs : -(⟪W22Complex.secondDeriv v1W,
          W12Complex.value (W22Complex.lowerOrder v1W)⟫_ℂ).re ≤
        ‖g_v‖ * (2 * ‖W12Complex.grad (W22Complex.lowerOrder v1W)‖) := by
      have h1 : -(⟪W22Complex.secondDeriv v1W,
            W12Complex.value (W22Complex.lowerOrder v1W)⟫_ℂ).re ≤
          ‖W22Complex.secondDeriv v1W‖ * ‖W12Complex.value (W22Complex.lowerOrder v1W)‖ := by
        rw [← Complex.neg_re]
        exact ((Complex.re_le_norm _).trans (by rw [norm_neg])).trans (norm_inner_le_norm _ _)
      have h2 := W12Complex.norm_value_le_mul_norm_grad_of_mem_w12ZeroSubmodule
        (a := -1) (b := 1) (by norm_num) hv1_mem
      rw [show (1 : ℝ) - (-1) = 2 by norm_num] at h2
      rw [← hv1_sec]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    by_cases h0 : ‖W12Complex.grad (W22Complex.lowerOrder v1W)‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖W12Complex.grad (W22Complex.lowerOrder v1W)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  refine ⟨v1W, hv1_mem, hsec_eq, ?_⟩
  exact (norm_w12ZeroSubmodule_le_three_mul_grad ⟨W22Complex.lowerOrder v1W, hv1_mem⟩).trans
    (by calc 3 * ‖W12Complex.grad (W22Complex.lowerOrder v1W)‖
        ≤ 3 * (2 * ((1 / c) * ‖rhs_v‖)) :=
          mul_le_mul_of_nonneg_left (hgrad_le.trans_eq (by rw [hgv_norm])) (by norm_num)
      _ = (6 / c) * ‖rhs_v‖ := by ring)

private lemma u1_step_imag_unique {μ d : ℝ}
    {u1 : w12ZeroSubmodule volume omegaFull} {s : W12Complex volume omegaFull}
    (hs_grad : W12Complex.grad s = 0)
    (hs_val : W12Complex.value s =
      W12Complex.grad u1.1 + dampingMulL d ((Complex.I * (μ : ℂ)) • W12Complex.grad u1.1)) :
    u1 = 0 := by
  have hibp := inner_grad_value_eq_neg_of_right_zero (a := -1) (b := 1) (by norm_num) s u1.2
  rw [hs_grad, inner_zero_left, zero_eq_neg] at hibp
  rw [hs_val, inner_add_left, inner_dampingMulL_left, map_smul, inner_smul_left] at hibp
  have hre := congrArg Complex.re hibp
  have hre1 : (⟪W12Complex.grad u1.1, W12Complex.grad u1.1⟫_ℂ).re =
      ‖W12Complex.grad u1.1‖ ^ 2 := by
    rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [Complex.add_re, Complex.zero_re, hre1] at hre
  have him : ((d : ℂ) * (starRingEnd ℂ (Complex.I * (μ : ℂ)) *
      ⟪lpRestrictRightL (W12Complex.grad u1.1),
        lpRestrictRightL (W12Complex.grad u1.1)⟫_ℂ)).re = 0 := by
    have him0 : (⟪lpRestrictRightL (W12Complex.grad u1.1),
        lpRestrictRightL (W12Complex.grad u1.1)⟫_ℂ).im = 0 := by
      simpa using inner_self_im (𝕜 := ℂ) (lpRestrictRightL (W12Complex.grad u1.1))
    rw [Complex.mul_re, Complex.mul_re, him0]
    simp [Complex.conj_I]
  rw [him, add_zero] at hre
  have hg0 : W12Complex.grad u1.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hre)
  have hp := W12Complex.norm_value_le_mul_norm_grad_of_mem_w12ZeroSubmodule
    (a := -1) (b := 1) (by norm_num) u1.2
  rw [hg0, norm_zero, mul_zero, norm_le_zero_iff] at hp
  exact Subtype.ext (W12Complex.ext_value (by simpa [← W12Complex.valueL_apply] using hp))

private lemma v1_step_imag_unique {c : ℝ} (hc : 0 < c)
    {v1W : W22Complex volume omegaFull}
    (hv1_mem : W22Complex.lowerOrder v1W ∈ w12ZeroSubmodule volume omegaFull)
    (hv1_sec : (c : ℂ) • W22Complex.secondDeriv v1W = 0) :
    (⟨W22Complex.lowerOrder v1W, hv1_mem⟩ : w12ZeroSubmodule volume omegaFull) = 0 := by
  have hsec0 : W22Complex.secondDeriv v1W = 0 :=
    (smul_eq_zero.mp hv1_sec).resolve_left (Complex.ofReal_ne_zero.mpr hc.ne')
  have hibp := inner_secondDeriv_value_eq_neg_of_right_zero (a := -1) (b := 1) (by norm_num)
    v1W hv1_mem
  rw [hsec0, inner_zero_left, zero_eq_neg] at hibp
  have hre := congrArg Complex.re hibp
  rw [Complex.zero_re, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ)] at hre
  have hg0 : W12Complex.grad (W22Complex.lowerOrder v1W) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hre)
  have hp := W12Complex.norm_value_le_mul_norm_grad_of_mem_w12ZeroSubmodule
    (a := -1) (b := 1) (by norm_num) hv1_mem
  rw [hg0, norm_zero, mul_zero, norm_le_zero_iff] at hp
  exact Subtype.ext (W12Complex.ext_value (by simpa [← W12Complex.valueL_apply] using hp))

private abbrev W12Pair := w12ZeroSubmodule volume omegaFull × w12ZeroSubmodule volume omegaFull
private abbrev L2Pair :=
  Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)) × Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))

private def uStepImagFun (μ d : ℝ)
    (rhs : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) : w12ZeroSubmodule volume omegaFull :=
  (exists_u1_step_imag μ d rhs 0).choose

private def uStepImagStress (μ d : ℝ)
    (rhs : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) : W12Complex volume omegaFull :=
  (exists_u1_step_imag μ d rhs 0).choose_spec.choose

private lemma uStepImag_val (μ d : ℝ)
    (rhs : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    W12Complex.value (uStepImagStress μ d rhs) =
      W12Complex.grad (uStepImagFun μ d rhs).1 +
        dampingMulL d ((Complex.I * (μ : ℂ)) • W12Complex.grad (uStepImagFun μ d rhs).1) := by
  have h := (exists_u1_step_imag μ d rhs 0).choose_spec.choose_spec.1
  simpa [uStepImagStress, uStepImagFun] using h

private lemma uStepImag_grad (μ d : ℝ)
    (rhs : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    W12Complex.grad (uStepImagStress μ d rhs) = rhs :=
  (exists_u1_step_imag μ d rhs 0).choose_spec.choose_spec.2.1

private lemma norm_uStepImagFun_le (μ d : ℝ)
    (rhs : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    ‖uStepImagFun μ d rhs‖ ≤
      3 * (4 * Real.sqrt 2 / ‖∫ x in (-1 : ℝ)..1, weightMu μ d x‖ + 2 * Real.sqrt 2) * ‖rhs‖ := by
  have h : ‖uStepImagFun μ d rhs‖ ≤
      3 * ((4 * Real.sqrt 2 / ‖∫ x in (-1 : ℝ)..1, weightMu μ d x‖ + 2 * Real.sqrt 2) * ‖rhs‖ +
        (2 / ‖∫ x in (-1 : ℝ)..1, weightMu μ d x‖ + 1) * |d| * ‖(0 : Lp ℂ 2 _)‖) :=
    (exists_u1_step_imag μ d rhs 0).choose_spec.choose_spec.2.2
  simp only [norm_zero, mul_zero, add_zero] at h
  exact h.trans_eq (mul_assoc _ _ _).symm

private lemma uStepImagFun_add (μ d : ℝ)
    (r₁ r₂ : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    uStepImagFun μ d (r₁ + r₂) = uStepImagFun μ d r₁ + uStepImagFun μ d r₂ := by
  rw [← sub_eq_zero]
  refine u1_step_imag_unique (μ := μ) (d := d)
    (s := uStepImagStress μ d (r₁ + r₂) - (uStepImagStress μ d r₁ + uStepImagStress μ d r₂)) ?_ ?_
  · rw [← W12Complex.gradL_apply, map_sub, map_add, W12Complex.gradL_apply,
      W12Complex.gradL_apply, W12Complex.gradL_apply,
      uStepImag_grad, uStepImag_grad, uStepImag_grad]
    abel
  · rw [← W12Complex.valueL_apply, map_sub, map_add, W12Complex.valueL_apply,
      W12Complex.valueL_apply, W12Complex.valueL_apply,
      uStepImag_val, uStepImag_val, uStepImag_val]
    simp only [Submodule.coe_sub, Submodule.coe_add, ← W12Complex.gradL_apply,
      map_sub, map_add, smul_sub, smul_add]
    abel

private lemma uStepImagFun_smul (μ d : ℝ) (z : ℂ)
    (r : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    uStepImagFun μ d (z • r) = z • uStepImagFun μ d r := by
  rw [← sub_eq_zero]
  refine u1_step_imag_unique (μ := μ) (d := d)
    (s := uStepImagStress μ d (z • r) - z • uStepImagStress μ d r) ?_ ?_
  · rw [← W12Complex.gradL_apply, map_sub, map_smul, W12Complex.gradL_apply,
      W12Complex.gradL_apply, uStepImag_grad, uStepImag_grad]
    abel
  · rw [← W12Complex.valueL_apply, map_sub, map_smul, W12Complex.valueL_apply,
      W12Complex.valueL_apply, uStepImag_val, uStepImag_val]
    simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, ← W12Complex.gradL_apply,
      map_sub, map_smul, smul_sub, smul_add, smul_comm (Complex.I * (μ : ℂ)) z]
    abel

private def vStepImagW22 {c : ℝ} (hc : 0 < c)
    (rhs : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) : W22Complex volume omegaFull :=
  (exists_v1_step_imag hc rhs).choose

private lemma vStepImag_mem {c : ℝ} (hc : 0 < c)
    (rhs : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    W22Complex.lowerOrder (vStepImagW22 hc rhs) ∈ w12ZeroSubmodule volume omegaFull :=
  (exists_v1_step_imag hc rhs).choose_spec.choose

private def vStepImagFun {c : ℝ} (hc : 0 < c)
    (rhs : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) : w12ZeroSubmodule volume omegaFull :=
  ⟨W22Complex.lowerOrder (vStepImagW22 hc rhs), vStepImag_mem hc rhs⟩

private lemma vStepImag_sec {c : ℝ} (hc : 0 < c)
    (rhs : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    (c : ℂ) • W22Complex.secondDeriv (vStepImagW22 hc rhs) = rhs :=
  (exists_v1_step_imag hc rhs).choose_spec.choose_spec.1

private lemma norm_vStepImagFun_le {c : ℝ} (hc : 0 < c)
    (rhs : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    ‖vStepImagFun hc rhs‖ ≤ (6 / c) * ‖rhs‖ :=
  (exists_v1_step_imag hc rhs).choose_spec.choose_spec.2

private lemma vStepImagFun_add {c : ℝ} (hc : 0 < c)
    (r₁ r₂ : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    vStepImagFun hc (r₁ + r₂) = vStepImagFun hc r₁ + vStepImagFun hc r₂ := by
  rw [← sub_eq_zero]
  have hmem : W22Complex.lowerOrder
      (vStepImagW22 hc (r₁ + r₂) - (vStepImagW22 hc r₁ + vStepImagW22 hc r₂)) ∈
      w12ZeroSubmodule volume omegaFull := by
    rw [← W22Complex.lowerOrderL_apply, map_sub, map_add, W22Complex.lowerOrderL_apply,
      W22Complex.lowerOrderL_apply, W22Complex.lowerOrderL_apply]
    exact (w12ZeroSubmodule volume omegaFull).sub_mem (vStepImag_mem hc (r₁ + r₂))
      ((w12ZeroSubmodule volume omegaFull).add_mem (vStepImag_mem hc r₁) (vStepImag_mem hc r₂))
  have hsub : vStepImagFun hc (r₁ + r₂) - (vStepImagFun hc r₁ + vStepImagFun hc r₂) =
      ⟨W22Complex.lowerOrder
        (vStepImagW22 hc (r₁ + r₂) - (vStepImagW22 hc r₁ + vStepImagW22 hc r₂)), hmem⟩ := by
    apply Subtype.ext
    change W22Complex.lowerOrder (vStepImagW22 hc (r₁ + r₂)) -
        (W22Complex.lowerOrder (vStepImagW22 hc r₁) + W22Complex.lowerOrder (vStepImagW22 hc r₂)) =
      W22Complex.lowerOrder (vStepImagW22 hc (r₁ + r₂) - (vStepImagW22 hc r₁ + vStepImagW22 hc r₂))
    rw [← W22Complex.lowerOrderL_apply (u := vStepImagW22 hc (r₁ + r₂) - _), map_sub, map_add,
      W22Complex.lowerOrderL_apply, W22Complex.lowerOrderL_apply, W22Complex.lowerOrderL_apply]
  rw [hsub]
  refine v1_step_imag_unique hc hmem ?_
  rw [← W22Complex.secondDerivL_apply, map_sub, map_add, W22Complex.secondDerivL_apply,
    W22Complex.secondDerivL_apply, W22Complex.secondDerivL_apply, smul_sub, smul_add,
    vStepImag_sec, vStepImag_sec, vStepImag_sec]
  abel

private lemma vStepImagFun_smul {c : ℝ} (hc : 0 < c) (z : ℂ)
    (r : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ))) :
    vStepImagFun hc (z • r) = z • vStepImagFun hc r := by
  rw [← sub_eq_zero]
  have hmem : W22Complex.lowerOrder (vStepImagW22 hc (z • r) - z • vStepImagW22 hc r) ∈
      w12ZeroSubmodule volume omegaFull := by
    rw [← W22Complex.lowerOrderL_apply, map_sub, map_smul, W22Complex.lowerOrderL_apply,
      W22Complex.lowerOrderL_apply]
    exact (w12ZeroSubmodule volume omegaFull).sub_mem (vStepImag_mem hc (z • r))
      ((w12ZeroSubmodule volume omegaFull).smul_mem z (vStepImag_mem hc r))
  have hsub : vStepImagFun hc (z • r) - z • vStepImagFun hc r =
      ⟨W22Complex.lowerOrder (vStepImagW22 hc (z • r) - z • vStepImagW22 hc r), hmem⟩ := by
    apply Subtype.ext
    change W22Complex.lowerOrder (vStepImagW22 hc (z • r)) -
        z • W22Complex.lowerOrder (vStepImagW22 hc r) =
      W22Complex.lowerOrder (vStepImagW22 hc (z • r) - z • vStepImagW22 hc r)
    rw [← W22Complex.lowerOrderL_apply (u := vStepImagW22 hc (z • r) - _), map_sub, map_smul,
      W22Complex.lowerOrderL_apply, W22Complex.lowerOrderL_apply]
  rw [hsub]
  refine v1_step_imag_unique hc hmem ?_
  rw [← W22Complex.secondDerivL_apply, map_sub, map_smul, W22Complex.secondDerivL_apply,
    W22Complex.secondDerivL_apply, smul_sub, smul_comm (c : ℂ) z,
    vStepImag_sec, vStepImag_sec]
  abel

private def solveFromL2Data (c : ℝ) (hc : 0 < c) (μ d : ℝ) : L2Pair →L[ℂ] W12Pair :=
  let lam : ℂ := Complex.I * (μ : ℂ)
  let Cu : ℝ := 3 * (4 * Real.sqrt 2 / ‖∫ x in (-1 : ℝ)..1, weightMu μ d x‖ + 2 * Real.sqrt 2)
  let Cv : ℝ := 6 / c
  let Ctot : ℝ := (Cu + Cv) * (‖lam ^ 2‖ + ‖lam‖)
  LinearMap.mkContinuous
    { toFun := fun p ↦
        (uStepImagFun μ d (lam ^ 2 • p.1 + lam • p.2),
          vStepImagFun hc (lam ^ 2 • p.2 - lam • p.1))
      map_add' := fun p q ↦ by
        apply Prod.ext
        · change uStepImagFun μ d (lam ^ 2 • (p + q).1 + lam • (p + q).2) =
            uStepImagFun μ d (lam ^ 2 • p.1 + lam • p.2) +
              uStepImagFun μ d (lam ^ 2 • q.1 + lam • q.2)
          have h1 : lam ^ 2 • (p + q).1 + lam • (p + q).2 =
              (lam ^ 2 • p.1 + lam • p.2) + (lam ^ 2 • q.1 + lam • q.2) := by
            simp only [Prod.fst_add, Prod.snd_add, smul_add]; abel
          rw [h1, uStepImagFun_add]
        · change vStepImagFun hc (lam ^ 2 • (p + q).2 - lam • (p + q).1) =
            vStepImagFun hc (lam ^ 2 • p.2 - lam • p.1) +
              vStepImagFun hc (lam ^ 2 • q.2 - lam • q.1)
          have h2 : lam ^ 2 • (p + q).2 - lam • (p + q).1 =
              (lam ^ 2 • p.2 - lam • p.1) + (lam ^ 2 • q.2 - lam • q.1) := by
            simp only [Prod.fst_add, Prod.snd_add, smul_add]; abel
          rw [h2, vStepImagFun_add]
      map_smul' := fun z p ↦ by
        rw [RingHom.id_apply]
        apply Prod.ext
        · change uStepImagFun μ d (lam ^ 2 • (z • p).1 + lam • (z • p).2) =
            z • uStepImagFun μ d (lam ^ 2 • p.1 + lam • p.2)
          have h1 : lam ^ 2 • (z • p).1 + lam • (z • p).2 =
              z • (lam ^ 2 • p.1 + lam • p.2) := by
            simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_comm z]
          rw [h1, uStepImagFun_smul]
        · change vStepImagFun hc (lam ^ 2 • (z • p).2 - lam • (z • p).1) =
            z • vStepImagFun hc (lam ^ 2 • p.2 - lam • p.1)
          have h2 : lam ^ 2 • (z • p).2 - lam • (z • p).1 =
              z • (lam ^ 2 • p.2 - lam • p.1) := by
            simp only [Prod.smul_fst, Prod.smul_snd, smul_sub, smul_comm z]
          rw [h2, vStepImagFun_smul] }
    Ctot
    fun p ↦ by
      have hCu_nn : 0 ≤ Cu := by dsimp only [Cu]; positivity
      have hCv_nn : 0 ≤ Cv := by dsimp only [Cv]; positivity
      have hrhs1 : ‖lam ^ 2 • p.1 + lam • p.2‖ ≤ (‖lam ^ 2‖ + ‖lam‖) * ‖p‖ := by
        calc ‖lam ^ 2 • p.1 + lam • p.2‖
            ≤ ‖lam ^ 2‖ * ‖p.1‖ + ‖lam‖ * ‖p.2‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_smul _ _).le (norm_smul _ _).le)
          _ ≤ ‖lam ^ 2‖ * ‖p‖ + ‖lam‖ * ‖p‖ :=
              add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg _))
          _ = (‖lam ^ 2‖ + ‖lam‖) * ‖p‖ := by ring
      have hrhs2 : ‖lam ^ 2 • p.2 - lam • p.1‖ ≤ (‖lam ^ 2‖ + ‖lam‖) * ‖p‖ := by
        calc ‖lam ^ 2 • p.2 - lam • p.1‖
            ≤ ‖lam ^ 2‖ * ‖p.2‖ + ‖lam‖ * ‖p.1‖ :=
              (norm_sub_le _ _).trans (add_le_add (norm_smul _ _).le (norm_smul _ _).le)
          _ ≤ ‖lam ^ 2‖ * ‖p‖ + ‖lam‖ * ‖p‖ :=
              add_le_add (mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _))
          _ = (‖lam ^ 2‖ + ‖lam‖) * ‖p‖ := by ring
      have h1 : ‖uStepImagFun μ d (lam ^ 2 • p.1 + lam • p.2)‖ ≤
          Cu * (‖lam ^ 2‖ + ‖lam‖) * ‖p‖ :=
        (norm_uStepImagFun_le μ d _).trans
          ((mul_le_mul_of_nonneg_left hrhs1 hCu_nn).trans_eq (by ring))
      have h2 : ‖vStepImagFun hc (lam ^ 2 • p.2 - lam • p.1)‖ ≤
          Cv * (‖lam ^ 2‖ + ‖lam‖) * ‖p‖ :=
        (norm_vStepImagFun_le hc _).trans
          ((mul_le_mul_of_nonneg_left hrhs2 hCv_nn).trans_eq (by ring))
      rw [Prod.norm_def, max_le_iff]
      refine ⟨h1.trans ?_, h2.trans ?_⟩
      · dsimp only [Ctot]; rw [add_mul, add_mul]
        exact le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg hCv_nn (by positivity)) (norm_nonneg p))
      · dsimp only [Ctot]; rw [add_mul, add_mul]
        exact le_add_of_nonneg_left
          (mul_nonneg (mul_nonneg hCu_nn (by positivity)) (norm_nonneg p))

private def w12PairToL2PairL : W12Pair →L[ℂ] L2Pair :=
  ((W12Complex.valueL (mu := volume) (Omega := omegaFull)).comp
    ((w12ZeroSubmodule volume omegaFull).subtypeL.comp
      (ContinuousLinearMap.fst ℂ (w12ZeroSubmodule volume omegaFull)
        (w12ZeroSubmodule volume omegaFull)))).prod
  ((W12Complex.valueL (mu := volume) (Omega := omegaFull)).comp
    ((w12ZeroSubmodule volume omegaFull).subtypeL.comp
      (ContinuousLinearMap.snd ℂ (w12ZeroSubmodule volume omegaFull)
        (w12ZeroSubmodule volume omegaFull))))

private lemma isCompactOperator_w12PairToL2PairL : IsCompactOperator w12PairToL2PairL := by
  obtain ⟨K, hK, hKf⟩ :=
    W12Complex.isCompactOperator_valueL_interval (a := -1) (b := 1) (by norm_num)
  have h1 : (fun x : W12Pair ↦ x.1.1) ⁻¹' (W12Complex.valueL ⁻¹' K) ∈
      𝓝 (0 : W12Pair) :=
    ((continuous_subtype_val.comp continuous_fst).continuousAt
      (x := (0 : W12Pair))).preimage_mem_nhds hKf
  have h2 : (fun x : W12Pair ↦ x.2.1) ⁻¹' (W12Complex.valueL ⁻¹' K) ∈
      𝓝 (0 : W12Pair) :=
    ((continuous_subtype_val.comp continuous_snd).continuousAt
      (x := (0 : W12Pair))).preimage_mem_nhds hKf
  exact ⟨K ×ˢ K, hK.prod hK,
    Filter.mem_of_superset (Filter.inter_mem h1 h2) fun x hx ↦ ⟨hx.1, hx.2⟩⟩

private def compactL2StepL {c : ℝ} (hc : 0 < c) (μ d : ℝ) : L2Pair →L[ℂ] L2Pair :=
  w12PairToL2PairL.comp (solveFromL2Data c hc μ d)

private lemma isCompactOperator_compactL2StepL {c : ℝ} (hc : 0 < c) (μ d : ℝ) :
    IsCompactOperator (compactL2StepL hc μ d) :=
  isCompactOperator_w12PairToL2PairL.comp_clm _

private lemma value_smul_w12 (z : ℂ) (u : w12ZeroSubmodule volume omegaFull) :
    W12Complex.value (z • u).1 = z • W12Complex.value u.1 := by
  rw [Submodule.coe_smul_of_tower, ← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply]

private lemma value_sub_w12 (u v : w12ZeroSubmodule volume omegaFull) :
    W12Complex.value (u - v).1 = W12Complex.value u.1 - W12Complex.value v.1 := by
  rw [Submodule.coe_sub, ← W12Complex.valueL_apply, map_sub, W12Complex.valueL_apply,
    W12Complex.valueL_apply]

private lemma grad_smul_w12 (z : ℂ) (u : w12ZeroSubmodule volume omegaFull) :
    W12Complex.grad (z • u).1 = z • W12Complex.grad u.1 := by
  rw [Submodule.coe_smul_of_tower, ← W12Complex.gradL_apply, map_smul, W12Complex.gradL_apply]

private lemma grad_sub_w12 (u v : w12ZeroSubmodule volume omegaFull) :
    W12Complex.grad (u - v).1 = W12Complex.grad u.1 - W12Complex.grad v.1 := by
  rw [Submodule.coe_sub, ← W12Complex.gradL_apply, map_sub, W12Complex.gradL_apply,
    W12Complex.gradL_apply]

private lemma grad_add_w12 (u v : w12ZeroSubmodule volume omegaFull) :
    W12Complex.grad (u + v).1 = W12Complex.grad u.1 + W12Complex.grad v.1 := by
  rw [Submodule.coe_add, ← W12Complex.gradL_apply, map_add, W12Complex.gradL_apply,
    W12Complex.gradL_apply]

private lemma not_hasEigenvalue_one_compactL2StepL
    {c : ℝ} (hc : 0 < c) {d : ℝ} (hd : 0 < d) (μ : ℝ) :
    ¬ Module.End.HasEigenvalue (compactL2StepL hc μ d : Module.End ℂ L2Pair) (1 : ℂ) := by
  intro hev
  obtain ⟨p, hp_eig⟩ := hev.exists_hasEigenvector
  have hp_fix : compactL2StepL hc μ d p = p := by
    simpa [Module.End.mem_genEigenspace_one] using hp_eig.1
  have hp_ne : p ≠ 0 := hp_eig.2
  set lam : ℂ := Complex.I * (μ : ℂ)
  let uv : W12Pair := solveFromL2Data c hc μ d p
  have huv_p : w12PairToL2PairL uv = p := hp_fix
  have huv_ne : uv ≠ 0 := fun h0 ↦ hp_ne (by rw [← huv_p, h0, map_zero])
  let rhs_u := lam ^ 2 • p.1 + lam • p.2
  let rhs_v := lam ^ 2 • p.2 - lam • p.1
  have huv1 : uv.1 = uStepImagFun μ d rhs_u := rfl
  have hstress : W12Complex.value (uStepImagStress μ d rhs_u) =
      W12Complex.grad uv.1.1 + dampingMulL d (W12Complex.grad (lam • uv.1).1) := by
    rw [huv1, uStepImag_val μ d rhs_u, grad_smul_w12]
  let U : (coupledWaveOp c hc d).domain :=
    mkMemDomain c hc d uv.1 (vStepImagW22 hc rhs_v) (vStepImag_mem hc rhs_v)
      (lam • uv.1) (lam • uv.2) (uStepImagStress μ d rhs_u) hstress
  have hAU : lam • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U = 0 := by
    dsimp only [U]
    rw [coupledWaveOp_mkMemDomain]
    apply CoupledWaveSpace.ext
    · simp [coe_u1_mkMemDomain, u1_sub, u1_smul]
    · apply Subtype.ext
      change lam • W22Complex.lowerOrder (vStepImagW22 hc rhs_v) - (lam • uv.2).1 = 0
      rw [Submodule.coe_smul_of_tower]
      exact sub_self _
    · change lam • W12Complex.value (lam • uv.1).1 -
        (W12Complex.grad (uStepImagStress μ d rhs_u) - W12Complex.value (lam • uv.2).1) = 0
      rw [uStepImag_grad]
      have hp1 : W12Complex.value uv.1.1 = p.1 := congrArg Prod.fst huv_p
      have hp2 : W12Complex.value uv.2.1 = p.2 := congrArg Prod.snd huv_p
      rw [value_smul_w12, value_smul_w12, hp1, hp2]; dsimp only [rhs_u]; rw [smul_smul, ← sq]; abel
    · change lam • W12Complex.value (lam • uv.2).1 -
        ((c : ℂ) • W22Complex.secondDeriv (vStepImagW22 hc rhs_v) +
          W12Complex.value (lam • uv.1).1) = 0
      rw [vStepImag_sec]
      have hp1 : W12Complex.value uv.1.1 = p.1 := congrArg Prod.fst huv_p
      have hp2 : W12Complex.value uv.2.1 = p.2 := congrArg Prod.snd huv_p
      rw [value_smul_w12, value_smul_w12, hp1, hp2]; dsimp only [rhs_v]; rw [smul_smul, ← sq]; abel
  have hU_zero : U = 0 :=
    coupledWaveOp_sub_imag_injective hc hd μ (hAU.trans (by simp))
  apply huv_ne
  apply Prod.ext
  · exact Subtype.ext
      (congrArg Subtype.val (congrArg CoupledWaveSpace.u1 (congrArg Subtype.val hU_zero)))
  · exact Subtype.ext
      (congrArg Subtype.val (congrArg CoupledWaveSpace.v1 (congrArg Subtype.val hU_zero)))

private lemma coupledWaveOp_sub_imag_eq_of_data
    {c : ℝ} (hc : 0 < c) {d : ℝ} (μ : ℝ)
    (G : CoupledWaveSpace c hc) (p : L2Pair) (uv : W12Pair)
    (u0 : w12ZeroSubmodule volume omegaFull) (s0 : W12Complex volume omegaFull)
    (v0W : W22Complex volume omegaFull)
    (hv0_mem : W22Complex.lowerOrder v0W ∈ w12ZeroSubmodule volume omegaFull)
    (rhs_uh rhs_vh : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)))
    (hrhs_uh : rhs_uh = (Complex.I * (μ : ℂ)) ^ 2 • p.1 + (Complex.I * (μ : ℂ)) • p.2)
    (hrhs_vh : rhs_vh = (Complex.I * (μ : ℂ)) ^ 2 • p.2 - (Complex.I * (μ : ℂ)) • p.1)
    (hp_fix : w12PairToL2PairL uv = p)
    (hu1_decomp : uv.1 = uStepImagFun μ d rhs_uh + u0)
    (hv1_decomp : uv.2 = vStepImagFun hc rhs_vh + ⟨W22Complex.lowerOrder v0W, hv0_mem⟩)
    (hs0_val : W12Complex.value s0 =
      W12Complex.grad u0.1 +
        dampingMulL d ((Complex.I * (μ : ℂ)) • W12Complex.grad u0.1) -
        dampingMulL d (W12Complex.grad G.u1.1))
    (hs0_grad : W12Complex.grad s0 =
      -G.u2 - (Complex.I * (μ : ℂ)) • W12Complex.value G.u1.1 - W12Complex.value G.v1.1)
    (hv0_sec : (c : ℂ) • W22Complex.secondDeriv v0W =
      -G.v2 - (Complex.I * (μ : ℂ)) • W12Complex.value G.v1.1 + W12Complex.value G.u1.1) :
    ∃ UG : (coupledWaveOp c hc d).domain,
      (Complex.I * (μ : ℂ)) • (UG : CoupledWaveSpace c hc) - coupledWaveOp c hc d UG = G ∧
        (UG : CoupledWaveSpace c hc).u1 = uv.1 ∧
        (UG : CoupledWaveSpace c hc).v1 = uv.2 ∧
        (UG : CoupledWaveSpace c hc).u2 =
          W12Complex.value ((Complex.I * (μ : ℂ)) • uv.1 - G.u1).1 ∧
        (UG : CoupledWaveSpace c hc).v2 =
          W12Complex.value ((Complex.I * (μ : ℂ)) • uv.2 - G.v1).1 := by
  set lam : ℂ := Complex.I * (μ : ℂ)
  let v1W : W22Complex volume omegaFull := vStepImagW22 hc rhs_vh + v0W
  have hv1W_mem : W22Complex.lowerOrder v1W = uv.2.1 := by
    rw [← W22Complex.lowerOrderL_apply, map_add, W22Complex.lowerOrderL_apply,
      W22Complex.lowerOrderL_apply]
    exact (congrArg Subtype.val hv1_decomp).symm
  have hv1W_sub : W22Complex.lowerOrder v1W ∈ w12ZeroSubmodule volume omegaFull := by
    rw [hv1W_mem]; exact uv.2.2
  let sSum : W12Complex volume omegaFull := uStepImagStress μ d rhs_uh + s0
  let u2W : w12ZeroSubmodule volume omegaFull := lam • uv.1 - G.u1
  let v2W : w12ZeroSubmodule volume omegaFull := lam • uv.2 - G.v1
  have hstress : W12Complex.value sSum =
      W12Complex.grad uv.1.1 + dampingMulL d (W12Complex.grad u2W.1) := by
    have hval_add : W12Complex.value sSum =
        W12Complex.value (uStepImagStress μ d rhs_uh) + W12Complex.value s0 := by
      dsimp only [sSum]
      rw [← W12Complex.valueL_apply, map_add, W12Complex.valueL_apply, W12Complex.valueL_apply]
    have hgrad_u2 : W12Complex.grad u2W.1 =
        lam • W12Complex.grad uv.1.1 - W12Complex.grad G.u1.1 := by
      dsimp only [u2W]
      exact (grad_sub_w12 _ _).trans (congrArg (· - W12Complex.grad G.u1.1) (grad_smul_w12 _ _))
    have hgrad_uv1 : W12Complex.grad uv.1.1 =
        W12Complex.grad (uStepImagFun μ d rhs_uh).1 + W12Complex.grad u0.1 := by
      rw [hu1_decomp]; exact grad_add_w12 _ _
    calc W12Complex.value sSum
        = W12Complex.value (uStepImagStress μ d rhs_uh) + W12Complex.value s0 := hval_add
      _ = (W12Complex.grad (uStepImagFun μ d rhs_uh).1 +
            dampingMulL d (lam • W12Complex.grad (uStepImagFun μ d rhs_uh).1)) +
          (W12Complex.grad u0.1 + dampingMulL d (lam • W12Complex.grad u0.1) -
            dampingMulL d (W12Complex.grad G.u1.1)) := by rw [uStepImag_val, hs0_val]
      _ = W12Complex.grad uv.1.1 +
          dampingMulL d (lam • W12Complex.grad uv.1.1 - W12Complex.grad G.u1.1) := by
          rw [hgrad_uv1, smul_add, map_sub, map_add]; abel
      _ = W12Complex.grad uv.1.1 + dampingMulL d (W12Complex.grad u2W.1) := by rw [hgrad_u2]
  let UG : (coupledWaveOp c hc d).domain :=
    mkMemDomain c hc d uv.1 v1W hv1W_sub u2W v2W sSum hstress
  have hAUG : lam • (UG : CoupledWaveSpace c hc) - coupledWaveOp c hc d UG = G := by
    dsimp only [UG]
    rw [coupledWaveOp_mkMemDomain]
    have hp1 : W12Complex.value uv.1.1 = p.1 := congrArg Prod.fst hp_fix
    have hp2 : W12Complex.value uv.2.1 = p.2 := congrArg Prod.snd hp_fix
    have hvu2 : W12Complex.value u2W.1 = lam • p.1 - W12Complex.value G.u1.1 := by
      dsimp only [u2W]
      exact (value_sub_w12 _ _).trans
        (congrArg (· - W12Complex.value G.u1.1) ((value_smul_w12 _ _).trans (by rw [hp1])))
    have hvv2 : W12Complex.value v2W.1 = lam • p.2 - W12Complex.value G.v1.1 := by
      dsimp only [v2W]
      exact (value_sub_w12 _ _).trans
        (congrArg (· - W12Complex.value G.v1.1) ((value_smul_w12 _ _).trans (by rw [hp2])))
    apply CoupledWaveSpace.ext
    · simp [coe_u1_mkMemDomain, u2W, u1_sub, u1_smul]
    · apply Subtype.ext
      change (lam • (⟨W22Complex.lowerOrder v1W, hv1W_sub⟩ :
        w12ZeroSubmodule volume omegaFull) - v2W).1 = G.v1.1
      congr 1
      have hcoe : (⟨W22Complex.lowerOrder v1W, hv1W_sub⟩ :
          w12ZeroSubmodule volume omegaFull) = uv.2 := Subtype.ext hv1W_mem
      exact (congrArg (fun x ↦ lam • x - v2W) hcoe).trans (sub_sub_cancel (lam • uv.2) G.v1)
    · change lam • W12Complex.value u2W.1 -
        (W12Complex.grad sSum - W12Complex.value v2W.1) = G.u2
      have hgs : W12Complex.grad sSum =
          W12Complex.grad (uStepImagStress μ d rhs_uh) + W12Complex.grad s0 := by
        dsimp only [sSum]
        rw [← W12Complex.gradL_apply, map_add, W12Complex.gradL_apply, W12Complex.gradL_apply]
      calc lam • W12Complex.value u2W.1 - (W12Complex.grad sSum - W12Complex.value v2W.1)
          = lam • (lam • p.1 - W12Complex.value G.u1.1) -
              ((rhs_uh + (-G.u2 - lam • W12Complex.value G.u1.1 - W12Complex.value G.v1.1)) -
                (lam • p.2 - W12Complex.value G.v1.1)) := by
              rw [hvu2, hvv2, hgs, uStepImag_grad, hs0_grad]
        _ = G.u2 := by rw [hrhs_uh, smul_sub, smul_smul, ← sq]; abel
    · change lam • W12Complex.value v2W.1 -
        ((c : ℂ) • W22Complex.secondDeriv v1W + W12Complex.value u2W.1) = G.v2
      have hsv : (c : ℂ) • W22Complex.secondDeriv v1W =
          (c : ℂ) • W22Complex.secondDeriv (vStepImagW22 hc rhs_vh) +
            (c : ℂ) • W22Complex.secondDeriv v0W := by
        dsimp only [v1W]
        rw [← W22Complex.secondDerivL_apply, map_add, W22Complex.secondDerivL_apply,
          W22Complex.secondDerivL_apply, smul_add]
      calc lam • W12Complex.value v2W.1 -
            ((c : ℂ) • W22Complex.secondDeriv v1W + W12Complex.value u2W.1)
          = lam • (lam • p.2 - W12Complex.value G.v1.1) -
              ((rhs_vh + (-G.v2 - lam • W12Complex.value G.v1.1 + W12Complex.value G.u1.1)) +
                (lam • p.1 - W12Complex.value G.u1.1)) := by
              rw [hvv2, hvu2, hsv, vStepImag_sec, hv0_sec]
        _ = G.v2 := by rw [hrhs_vh, smul_sub, smul_smul, ← sq]; abel
  exact ⟨UG, hAUG, rfl, Subtype.ext hv1W_mem, rfl, rfl⟩

private lemma solve_sub_imag_step
    {c : ℝ} (hc : 0 < c) {d : ℝ} (μ : ℝ)
    (uT : (L2Pair →L[ℂ] L2Pair)ˣ)
    (huT : (uT : L2Pair →L[ℂ] L2Pair) = 1 - compactL2StepL hc μ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ G : CoupledWaveSpace c hc,
      ∃ UG : (coupledWaveOp c hc d).domain,
        (Complex.I * (μ : ℂ)) • (UG : CoupledWaveSpace c hc) - coupledWaveOp c hc d UG = G ∧
          ‖(UG : CoupledWaveSpace c hc)‖ ≤ C * ‖G‖ := by
  let R_T : L2Pair →L[ℂ] L2Pair := ↑uT⁻¹
  have hRT_right : ∀ y : L2Pair, (1 - compactL2StepL hc μ d) (R_T y) = y := by
    intro y
    have h := congrArg (fun f : L2Pair →L[ℂ] L2Pair ↦ f y) uT.mul_inv
    simpa [R_T, huT] using h
  set lam : ℂ := Complex.I * (μ : ℂ)
  let S_L : L2Pair →L[ℂ] W12Pair := solveFromL2Data c hc μ d
  let C_uv : ℝ := ‖S_L‖ * ‖R_T‖ * ‖w12PairToL2PairL‖ + 1
  let Cu : ℝ := 3 * (4 * Real.sqrt 2 / ‖∫ x in (-1 : ℝ)..1, weightMu μ d x‖ + 2 * Real.sqrt 2)
  let Cd : ℝ := 3 * ((2 / ‖∫ x in (-1 : ℝ)..1, weightMu μ d x‖ + 1) * |d|)
  let Cv : ℝ := 6 / c
  let C_rhs : ℝ :=
    max (Cu * (‖lam‖ * 2 + 2 / Real.sqrt c + 1) + Cd)
        (Cv * (‖lam‖ * (2 / Real.sqrt c) + 2 + 1))
  let C_tot : ℝ :=
    (1 + Real.sqrt c + ‖lam‖ * 4) * (C_uv * C_rhs) + (2 + 2 / Real.sqrt c)
  have hsolve (G : CoupledWaveSpace c hc) :
      ∃ UG : (coupledWaveOp c hc d).domain,
        lam • (UG : CoupledWaveSpace c hc) - coupledWaveOp c hc d UG = G ∧
          ‖(UG : CoupledWaveSpace c hc)‖ ≤ C_tot * ‖G‖ := by
    let rhs_u0 : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)) :=
      -G.u2 - lam • W12Complex.value G.u1.1 - W12Complex.value G.v1.1
    let rhs_v0 : Lp ℂ 2 (volume.restrict (omegaFull : Set ℝ)) :=
      -G.v2 - lam • W12Complex.value G.v1.1 + W12Complex.value G.u1.1
    obtain ⟨u0, s0, hs0_val, hs0_grad, hu0_bd⟩ :=
      exists_u1_step_imag μ d rhs_u0 (W12Complex.grad G.u1.1)
    obtain ⟨v0W, hv0_mem, hv0_sec, hv0_bd⟩ := exists_v1_step_imag hc rhs_v0
    let bG : W12Pair := (u0, ⟨W22Complex.lowerOrder v0W, hv0_mem⟩)
    let p : L2Pair := R_T (w12PairToL2PairL bG)
    let uv : W12Pair := S_L p + bG
    have hp_fix : w12PairToL2PairL uv = p := by
      have h1 : p - compactL2StepL hc μ d p = w12PairToL2PairL bG := by
        simpa using hRT_right (w12PairToL2PairL bG)
      dsimp only [uv]
      rw [map_add]
      change compactL2StepL hc μ d p + w12PairToL2PairL bG = p
      rw [add_comm]
      exact (eq_add_of_sub_eq h1).symm
    obtain ⟨UG, hAUG, hUG_u1, hUG_v1, hUG_u2, hUG_v2⟩ :=
      coupledWaveOp_sub_imag_eq_of_data hc μ G p uv u0 s0 v0W hv0_mem
        (lam ^ 2 • p.1 + lam • p.2) (lam ^ 2 • p.2 - lam • p.1) rfl rfl
        hp_fix rfl rfl hs0_val hs0_grad hv0_sec
    have hbG_bd : ‖bG‖ ≤ C_rhs * ‖G‖ := by
      have hp_u1 : ‖W12Complex.value G.u1.1‖ ≤ 2 * ‖G‖ := by
        have h1 := W12Complex.norm_value_le_mul_norm_grad_of_mem_w12ZeroSubmodule
          (a := -1) (b := 1) (by norm_num) G.u1.2
        rw [show (1 : ℝ) - (-1) = 2 by norm_num] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (norm_grad_u1_le G) (by norm_num))
      have hp_v1 : ‖W12Complex.value G.v1.1‖ ≤ (2 / Real.sqrt c) * ‖G‖ := by
        have h1 := W12Complex.norm_value_le_mul_norm_grad_of_mem_w12ZeroSubmodule
          (a := -1) (b := 1) (by norm_num) G.v1.2
        rw [show (1 : ℝ) - (-1) = 2 by norm_num] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left (norm_grad_v1_le G) (by norm_num)).trans_eq
          (by ring))
      have hrhs_u_bd : ‖rhs_u0‖ ≤ (‖lam‖ * 2 + 2 / Real.sqrt c + 1) * ‖G‖ := by
        dsimp only [rhs_u0]
        calc ‖-G.u2 - lam • W12Complex.value G.u1.1 - W12Complex.value G.v1.1‖
            ≤ ‖G.u2‖ + ‖lam‖ * ‖W12Complex.value G.u1.1‖ + ‖W12Complex.value G.v1.1‖ := by
              calc _ ≤ ‖-G.u2 - lam • W12Complex.value G.u1.1‖ + ‖W12Complex.value G.v1.1‖ :=
                    norm_sub_le _ _
                _ ≤ ‖-G.u2‖ + ‖lam • W12Complex.value G.u1.1‖ + ‖W12Complex.value G.v1.1‖ :=
                    add_le_add (norm_sub_le _ _) le_rfl
                _ = _ := by rw [norm_neg, norm_smul]
          _ ≤ ‖G‖ + ‖lam‖ * (2 * ‖G‖) + (2 / Real.sqrt c) * ‖G‖ := by
              gcongr; exact norm_u2_le G
          _ = (‖lam‖ * 2 + 2 / Real.sqrt c + 1) * ‖G‖ := by ring
      have hrhs_v_bd : ‖rhs_v0‖ ≤ (‖lam‖ * (2 / Real.sqrt c) + 2 + 1) * ‖G‖ := by
        dsimp only [rhs_v0]
        calc ‖-G.v2 - lam • W12Complex.value G.v1.1 + W12Complex.value G.u1.1‖
            ≤ ‖G.v2‖ + ‖lam‖ * ‖W12Complex.value G.v1.1‖ + ‖W12Complex.value G.u1.1‖ := by
              calc _ ≤ ‖-G.v2 - lam • W12Complex.value G.v1.1‖ + ‖W12Complex.value G.u1.1‖ :=
                    norm_add_le _ _
                _ ≤ ‖-G.v2‖ + ‖lam • W12Complex.value G.v1.1‖ + ‖W12Complex.value G.u1.1‖ :=
                    add_le_add (norm_sub_le _ _) le_rfl
                _ = _ := by rw [norm_neg, norm_smul]
          _ ≤ ‖G‖ + ‖lam‖ * ((2 / Real.sqrt c) * ‖G‖) + 2 * ‖G‖ := by
              gcongr; exact norm_v2_le G
          _ = (‖lam‖ * (2 / Real.sqrt c) + 2 + 1) * ‖G‖ := by ring
      have hCu_nn : 0 ≤ Cu := by dsimp only [Cu]; positivity
      have hCd_nn : 0 ≤ Cd := by dsimp only [Cd]; positivity
      have hCv_nn : 0 ≤ Cv := by dsimp only [Cv]; positivity
      have h1 : ‖u0‖ ≤ C_rhs * ‖G‖ := by
        calc ‖u0‖
            ≤ Cu * ‖rhs_u0‖ + Cd * ‖W12Complex.grad G.u1.1‖ :=
              hu0_bd.trans_eq (by dsimp only [Cu, Cd]; ring)
          _ ≤ Cu * ((‖lam‖ * 2 + 2 / Real.sqrt c + 1) * ‖G‖) + Cd * ‖G‖ := by
              gcongr; exact norm_grad_u1_le G
          _ = (Cu * (‖lam‖ * 2 + 2 / Real.sqrt c + 1) + Cd) * ‖G‖ := by ring
          _ ≤ C_rhs * ‖G‖ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg G)
      have h2 : ‖(⟨W22Complex.lowerOrder v0W, hv0_mem⟩ :
            w12ZeroSubmodule volume omegaFull)‖ ≤ C_rhs * ‖G‖ := by
        calc _ ≤ Cv * ‖rhs_v0‖ := hv0_bd
          _ ≤ Cv * ((‖lam‖ * (2 / Real.sqrt c) + 2 + 1) * ‖G‖) :=
              mul_le_mul_of_nonneg_left hrhs_v_bd hCv_nn
          _ = (Cv * (‖lam‖ * (2 / Real.sqrt c) + 2 + 1)) * ‖G‖ := by ring
          _ ≤ C_rhs * ‖G‖ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg G)
      rw [Prod.norm_def, max_le_iff]
      exact ⟨h1, h2⟩
    have huv_bd : ‖uv‖ ≤ (C_uv * C_rhs) * ‖G‖ := by
      have hp_bd : ‖p‖ ≤ ‖R_T‖ * (‖w12PairToL2PairL‖ * ‖bG‖) :=
        (R_T.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (w12PairToL2PairL.le_opNorm bG) (norm_nonneg R_T))
      calc ‖uv‖ ≤ ‖S_L p‖ + ‖bG‖ := norm_add_le _ _
        _ ≤ ‖S_L‖ * ‖p‖ + ‖bG‖ := add_le_add (S_L.le_opNorm p) le_rfl
        _ ≤ ‖S_L‖ * (‖R_T‖ * (‖w12PairToL2PairL‖ * ‖bG‖)) + ‖bG‖ := by gcongr
        _ = C_uv * ‖bG‖ := by dsimp only [C_uv]; ring
        _ ≤ C_uv * (C_rhs * ‖G‖) :=
            mul_le_mul_of_nonneg_left hbG_bd (by dsimp only [C_uv]; positivity)
        _ = (C_uv * C_rhs) * ‖G‖ := by ring
    have hu1_bd : ‖W12Complex.grad uv.1.1‖ ≤ (C_uv * C_rhs) * ‖G‖ :=
      (W12Complex.norm_grad_le uv.1.1).trans ((norm_fst_le uv).trans huv_bd)
    have hv1_bd : ‖W12Complex.grad uv.2.1‖ ≤ (C_uv * C_rhs) * ‖G‖ :=
      (W12Complex.norm_grad_le uv.2.1).trans ((norm_snd_le uv).trans huv_bd)
    have hu2_bd : ‖(UG : CoupledWaveSpace c hc).u2‖ ≤
        (‖lam‖ * 2 * (C_uv * C_rhs) + 2) * ‖G‖ := by
      have hp1 : ‖W12Complex.value uv.1.1‖ ≤ 2 * ‖W12Complex.grad uv.1.1‖ := by
        have h1 := W12Complex.norm_value_le_mul_norm_grad_of_mem_w12ZeroSubmodule
          (a := -1) (b := 1) (by norm_num) uv.1.2
        rwa [show (1 : ℝ) - (-1) = 2 by norm_num] at h1
      have hpG : ‖W12Complex.value G.u1.1‖ ≤ 2 * ‖G‖ := by
        have h1 := W12Complex.norm_value_le_mul_norm_grad_of_mem_w12ZeroSubmodule
          (a := -1) (b := 1) (by norm_num) G.u1.2
        rw [show (1 : ℝ) - (-1) = 2 by norm_num] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (norm_grad_u1_le G) (by norm_num))
      rw [hUG_u2, Submodule.coe_sub, Submodule.coe_smul_of_tower, ← W12Complex.valueL_apply,
        map_sub, map_smul, W12Complex.valueL_apply, W12Complex.valueL_apply]
      calc ‖lam • W12Complex.value uv.1.1 - W12Complex.value G.u1.1‖
          ≤ ‖lam‖ * ‖W12Complex.value uv.1.1‖ + ‖W12Complex.value G.u1.1‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_smul _ _).le le_rfl)
        _ ≤ ‖lam‖ * (2 * ((C_uv * C_rhs) * ‖G‖)) + 2 * ‖G‖ := by
            gcongr; exact hp1.trans (mul_le_mul_of_nonneg_left hu1_bd (by norm_num))
        _ = (‖lam‖ * 2 * (C_uv * C_rhs) + 2) * ‖G‖ := by ring
    have hv2_bd : ‖(UG : CoupledWaveSpace c hc).v2‖ ≤
        (‖lam‖ * 2 * (C_uv * C_rhs) + 2 / Real.sqrt c) * ‖G‖ := by
      have hp2 : ‖W12Complex.value uv.2.1‖ ≤ 2 * ‖W12Complex.grad uv.2.1‖ := by
        have h1 := W12Complex.norm_value_le_mul_norm_grad_of_mem_w12ZeroSubmodule
          (a := -1) (b := 1) (by norm_num) uv.2.2
        rwa [show (1 : ℝ) - (-1) = 2 by norm_num] at h1
      have hpG : ‖W12Complex.value G.v1.1‖ ≤ (2 / Real.sqrt c) * ‖G‖ := by
        have h1 := W12Complex.norm_value_le_mul_norm_grad_of_mem_w12ZeroSubmodule
          (a := -1) (b := 1) (by norm_num) G.v1.2
        rw [show (1 : ℝ) - (-1) = 2 by norm_num] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left (norm_grad_v1_le G) (by norm_num)).trans_eq
          (by ring))
      rw [hUG_v2, Submodule.coe_sub, Submodule.coe_smul_of_tower, ← W12Complex.valueL_apply,
        map_sub, map_smul, W12Complex.valueL_apply, W12Complex.valueL_apply]
      calc ‖lam • W12Complex.value uv.2.1 - W12Complex.value G.v1.1‖
          ≤ ‖lam‖ * ‖W12Complex.value uv.2.1‖ + ‖W12Complex.value G.v1.1‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_smul _ _).le le_rfl)
        _ ≤ ‖lam‖ * (2 * ((C_uv * C_rhs) * ‖G‖)) + (2 / Real.sqrt c) * ‖G‖ := by
            gcongr; exact hp2.trans (mul_le_mul_of_nonneg_left hv1_bd (by norm_num))
        _ = (‖lam‖ * 2 * (C_uv * C_rhs) + 2 / Real.sqrt c) * ‖G‖ := by ring
    have hC_rhs_nn : 0 ≤ C_rhs := by
      have hCv0 : 0 ≤ Cv := by dsimp only [Cv]; positivity
      dsimp only [C_rhs]
      exact le_max_of_le_right (mul_nonneg hCv0 (by positivity))
    have hC_uv_nn : 0 ≤ C_uv := by dsimp only [C_uv]; positivity
    have hC_tot_nn : 0 ≤ C_tot := by
      dsimp only [C_tot]
      exact add_nonneg (mul_nonneg (by positivity) (mul_nonneg hC_uv_nn hC_rhs_nn)) (by positivity)
    have hUG_bd : ‖(UG : CoupledWaveSpace c hc)‖ ≤ C_tot * ‖G‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC_tot_nn (norm_nonneg G)) ?_
      rw [norm_sq_eq, hUG_u1, hUG_v1]
      have hq1 : ‖W12Complex.grad uv.1.1‖ ^ 2 ≤
          ((C_uv * C_rhs) * ‖G‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu1_bd 2
      have hq2 : c * ‖W12Complex.grad uv.2.1‖ ^ 2 ≤
          (Real.sqrt c * (C_uv * C_rhs) * ‖G‖) ^ 2 := by
        rw [show c * ‖W12Complex.grad uv.2.1‖ ^ 2 =
          (Real.sqrt c * ‖W12Complex.grad uv.2.1‖) ^ 2 by
          rw [mul_pow, Real.sq_sqrt hc.le]]
        exact pow_le_pow_left₀ (by positivity)
          ((mul_le_mul_of_nonneg_left hv1_bd (Real.sqrt_nonneg c)).trans_eq (by ring)) 2
      have hq3 : ‖(UG : CoupledWaveSpace c hc).u2‖ ^ 2 ≤
          ((‖lam‖ * 2 * (C_uv * C_rhs) + 2) * ‖G‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hu2_bd 2
      have hq4 : ‖(UG : CoupledWaveSpace c hc).v2‖ ^ 2 ≤
          ((‖lam‖ * 2 * (C_uv * C_rhs) + 2 / Real.sqrt c) * ‖G‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hv2_bd 2
      let A1 : ℝ := (C_uv * C_rhs) * ‖G‖
      let A2 : ℝ := Real.sqrt c * (C_uv * C_rhs) * ‖G‖
      let A3 : ℝ := (‖lam‖ * 2 * (C_uv * C_rhs) + 2) * ‖G‖
      let A4 : ℝ := (‖lam‖ * 2 * (C_uv * C_rhs) + 2 / Real.sqrt c) * ‖G‖
      have hA1 : 0 ≤ A1 := mul_nonneg (mul_nonneg hC_uv_nn hC_rhs_nn) (norm_nonneg G)
      have hA2 : 0 ≤ A2 :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg c) (mul_nonneg hC_uv_nn hC_rhs_nn)) (norm_nonneg G)
      have hA3 : 0 ≤ A3 := by
        dsimp only [A3]
        exact mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (norm_nonneg lam) (by norm_num))
          (mul_nonneg hC_uv_nn hC_rhs_nn)) (by norm_num)) (norm_nonneg G)
      have hA4 : 0 ≤ A4 := by
        dsimp only [A4]
        exact mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (norm_nonneg lam) (by norm_num))
          (mul_nonneg hC_uv_nn hC_rhs_nn))
          (div_nonneg (by norm_num) (Real.sqrt_nonneg c))) (norm_nonneg G)
      have hsum_le : A1 ^ 2 + A2 ^ 2 + A3 ^ 2 + A4 ^ 2 ≤ (A1 + A2 + A3 + A4) ^ 2 := by
        have hsq : (A1 + A2 + A3 + A4) ^ 2 =
            (A1 ^ 2 + A2 ^ 2 + A3 ^ 2 + A4 ^ 2) +
              2 * (A1 * A2 + A1 * A3 + A1 * A4 + A2 * A3 + A2 * A4 + A3 * A4) := by ring
        rw [hsq]
        have hcross : 0 ≤ A1 * A2 + A1 * A3 + A1 * A4 + A2 * A3 + A2 * A4 + A3 * A4 :=
          add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
            (mul_nonneg hA1 hA2) (mul_nonneg hA1 hA3)) (mul_nonneg hA1 hA4))
            (mul_nonneg hA2 hA3)) (mul_nonneg hA2 hA4)) (mul_nonneg hA3 hA4)
        exact le_add_of_nonneg_right (mul_nonneg (by norm_num) hcross)
      have htot_le : A1 + A2 + A3 + A4 ≤ C_tot * ‖G‖ := by
        have h1 : A1 + A2 + A3 + A4 =
            ((1 + Real.sqrt c + ‖lam‖ * 4) * (C_uv * C_rhs) + (2 + 2 / Real.sqrt c)) * ‖G‖ := by
          dsimp only [A1, A2, A3, A4]; ring
        rw [h1]
      exact (add_le_add (add_le_add (add_le_add hq1 hq2) hq3) hq4).trans
        (hsum_le.trans (pow_le_pow_left₀
          (add_nonneg (add_nonneg (add_nonneg hA1 hA2) hA3) hA4) htot_le 2))
    exact ⟨UG, hAUG, hUG_bd⟩
  exact ⟨max C_tot 0, le_max_right _ _, fun G ↦ by
    obtain ⟨UG, hAUG, hUG_bd⟩ := hsolve G
    exact ⟨UG, hAUG, hUG_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg G))⟩⟩

private lemma exists_sol_sub_imag_coupledWaveOp
    {c : ℝ} (hc : 0 < c) {d : ℝ} (hd : 0 < d) (μ : ℝ) (F : CoupledWaveSpace c hc) :
    ∃ U : (coupledWaveOp c hc d).domain,
      (Complex.I * (μ : ℂ)) • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U = F ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ G : CoupledWaveSpace c hc,
          ∃ UG : (coupledWaveOp c hc d).domain,
            (Complex.I * (μ : ℂ)) • (UG : CoupledWaveSpace c hc) - coupledWaveOp c hc d UG = G ∧
              ‖(UG : CoupledWaveSpace c hc)‖ ≤ C * ‖G‖ := by
  have hres1 : (1 : ℂ) ∈ resolventSet ℂ (compactL2StepL hc μ d) :=
    (isCompactOperator_compactL2StepL hc μ d).hasEigenvalue_or_mem_resolventSet
      one_ne_zero |>.resolve_left (not_hasEigenvalue_one_compactL2StepL hc hd μ)
  rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one, one_smul] at hres1
  obtain ⟨uT, huT⟩ := hres1
  obtain ⟨C, hC_nn, hsol⟩ := solve_sub_imag_step hc μ uT huT
  obtain ⟨U, hAU, _⟩ := hsol F
  exact ⟨U, hAU, C, hC_nn, hsol⟩

/-- **Imaginary axis in the resolvent set** (`Section 3, Step 2`): for `c > 0`, `d > 0`, and
every `μ : ℝ`, `i μ ∈ resolventSet (coupledWaveOp c hc d)`. -/
theorem imag_mem_resolventSet_coupledWaveOp {c : ℝ} (hc : 0 < c) {d : ℝ} (hd : 0 < d) (μ : ℝ) :
    (Complex.I * (μ : ℂ)) ∈ LinearPMap.resolventSet (coupledWaveOp c hc d) := by
  rw [LinearPMap.mem_resolventSet_iff]
  set lam : ℂ := Complex.I * (μ : ℂ)
  obtain ⟨_, _, C, hC_nn, hsol⟩ := exists_sol_sub_imag_coupledWaveOp hc hd μ 0
  let Rfun : CoupledWaveSpace c hc → CoupledWaveSpace c hc := fun F ↦ ((hsol F).choose : _)
  have hR_mem : ∀ F, Rfun F ∈ (coupledWaveOp c hc d).domain := fun F ↦ (hsol F).choose.2
  have hR_apply : ∀ F,
      lam • Rfun F - coupledWaveOp c hc d ⟨Rfun F, hR_mem F⟩ = F :=
    fun F ↦ (hsol F).choose_spec.1
  have hR_bd : ∀ F, ‖Rfun F‖ ≤ C * ‖F‖ := fun F ↦ (hsol F).choose_spec.2
  let R : CoupledWaveSpace c hc →L[ℂ] CoupledWaveSpace c hc :=
    LinearMap.mkContinuous
      { toFun := Rfun
        map_add' := fun F₁ F₂ ↦ by
          have hmem : Rfun F₁ + Rfun F₂ ∈ (coupledWaveOp c hc d).domain :=
            (coupledWaveOp c hc d).domain.add_mem (hR_mem F₁) (hR_mem F₂)
          have heq :
              lam • ((⟨Rfun (F₁ + F₂), hR_mem (F₁ + F₂)⟩ : (coupledWaveOp c hc d).domain) :
                CoupledWaveSpace c hc) -
                coupledWaveOp c hc d ⟨Rfun (F₁ + F₂), hR_mem (F₁ + F₂)⟩ =
              lam • ((⟨Rfun F₁ + Rfun F₂, hmem⟩ : (coupledWaveOp c hc d).domain) :
                CoupledWaveSpace c hc) -
                coupledWaveOp c hc d ⟨Rfun F₁ + Rfun F₂, hmem⟩ := by
            have hsum : (⟨Rfun F₁ + Rfun F₂, hmem⟩ : (coupledWaveOp c hc d).domain) =
                ⟨Rfun F₁, hR_mem F₁⟩ + ⟨Rfun F₂, hR_mem F₂⟩ := rfl
            have hF12 : F₁ + F₂ =
                (lam • Rfun F₁ - coupledWaveOp c hc d ⟨Rfun F₁, hR_mem F₁⟩) +
                (lam • Rfun F₂ - coupledWaveOp c hc d ⟨Rfun F₂, hR_mem F₂⟩) := by
              rw [hR_apply F₁, hR_apply F₂]
            rw [hR_apply (F₁ + F₂), hF12, hsum, Submodule.coe_add, smul_add,
              (coupledWaveOp c hc d).map_add]
            abel
          exact congrArg Subtype.val (coupledWaveOp_sub_imag_injective hc hd μ heq)
        map_smul' := fun z F ↦ by
          have hmem : z • Rfun F ∈ (coupledWaveOp c hc d).domain :=
            (coupledWaveOp c hc d).domain.smul_mem z (hR_mem F)
          have heq :
              lam • ((⟨Rfun (z • F), hR_mem (z • F)⟩ : (coupledWaveOp c hc d).domain) :
                CoupledWaveSpace c hc) -
                coupledWaveOp c hc d ⟨Rfun (z • F), hR_mem (z • F)⟩ =
              lam • ((⟨z • Rfun F, hmem⟩ : (coupledWaveOp c hc d).domain) :
                CoupledWaveSpace c hc) -
                coupledWaveOp c hc d ⟨z • Rfun F, hmem⟩ := by
            have hsm : (⟨z • Rfun F, hmem⟩ : (coupledWaveOp c hc d).domain) =
                z • ⟨Rfun F, hR_mem F⟩ := rfl
            rw [hR_apply (z • F), hsm, SetLike.val_smul, smul_comm,
              (coupledWaveOp c hc d).map_smul, ← smul_sub, hR_apply F]
          exact congrArg Subtype.val (coupledWaveOp_sub_imag_injective hc hd μ heq) }
      C
      hR_bd
  refine ⟨R, ⟨fun F ↦ hR_mem F, fun F ↦ hR_apply F, fun U ↦ ?_⟩⟩
  have hmem : R (lam • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U) ∈
      (coupledWaveOp c hc d).domain :=
    hR_mem _
  have heq :
      lam • ((⟨R (lam • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U), hmem⟩ :
        (coupledWaveOp c hc d).domain) : CoupledWaveSpace c hc) -
        coupledWaveOp c hc d ⟨R (lam • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U),
          hmem⟩ =
      lam • (U : CoupledWaveSpace c hc) - coupledWaveOp c hc d U :=
    hR_apply _
  exact congrArg Subtype.val (coupledWaveOp_sub_imag_injective hc hd μ heq)

end ImaginaryResolvent

/-! ### 2. Strong stability (Theorem 3.1) -/

section StrongStabilityMain

/-- **Theorem 3.1**: for every `c > 0` and every `d > 0`, the contraction
semigroup generated by `coupledWaveOp c hc d` is strongly stable in `CoupledWaveSpace c hc`, i.e.,
`‖S(t) U₀‖ → 0` as `t → +∞` for every `U₀ ∈ CoupledWaveSpace c hc`. -/
theorem coupledWaveSemigroup_isStronglyStable {c : ℝ} (hc : 0 < c) {d : ℝ} (hd : 0 < d) :
    (coupledWaveSemigroup hc hd.le).toStronglyContinuousSemigroup.IsStronglyStable := by
  have hS := coupledWaveSemigroup_isComplexLinear hc hd.le
  have hb := (coupledWaveSemigroup hc hd.le).hasGrowthBound
  refine TauCeti.Semigroups.StronglyContinuousSemigroup.isStronglyStable_of_imag_subset_resolventSet
    hS hb fun μ ↦ ?_
  rw [coupledWaveSemigroup_complexGenerator hc hd.le, mul_comm]
  exact imag_mem_resolventSet_coupledWaveOp hc hd μ

end StrongStabilityMain

end Papers.arxiv_1909_09838

end
