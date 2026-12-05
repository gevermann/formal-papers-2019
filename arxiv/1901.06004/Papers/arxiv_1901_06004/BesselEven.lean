module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifu Zheng, "Generalized Watson Transforms
   II: The Complementary Series of GL(2, R)", arXiv:1901.06004 (v1),
   https://arxiv.org/abs/1901.06004. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_1901_06004.DiagAndLaplace

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Even Bessel-Potential Kernel $\phi_s$ and Gamma--Bessel Representations

This module constructs the even Bessel-potential kernel $(1 + y^2)^{-(s + 1)/2}$, proves its
invariance under $\pi_s(p)$ for real $s$, establishes the Gamma--Gaussian and modified-Bessel
integral representations of its angular Fourier transform $\phi_s$, proves uniform exponential
decay $\|\phi_s(x)\| \le M e^{-|x|/2}$ for $\mathrm{Re}(s) > 0$, constructs the class
$\phi_s \in H_{\mathrm{Re}(s)}^+$, and proves realness of its diagonal matrix coefficients
$\langle \phi_s, R(\gamma)\phi_s \rangle_{H_s}$ from Section 5 of Qifu Zheng, *"Generalized
Watson Transforms II: The Complementary Series of $\mathrm{GL}(2, \mathbb{R})$"*
(`arXiv:1901.06004v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1901_06004.phiPreimageFun`, `Papers.arxiv_1901_06004.phiPreimageVec`,
  `Papers.arxiv_1901_06004.piCompRep_weylElement_phiPreimageVec`: the preimage kernel
  $(1 + y^2)^{-(s + 1)/2} \in V_{\mathrm{Re}(s)}$ and its Weyl reflection invariance.
* `Papers.arxiv_1901_06004.phiFunc`, `Papers.arxiv_1901_06004.phiFunc_eq_gamma_integral`,
  `Papers.arxiv_1901_06004.phiFunc_eq_bessel_integral`,
  `Papers.arxiv_1901_06004.exists_norm_phiFunc_le_exp`: the angular Fourier transform $\phi_s$,
  its Gamma--Gaussian and Bessel integral representations, and exponential decay.
* `Papers.arxiv_1901_06004.phiVec`, `Papers.arxiv_1901_06004.phiEvenVec`,
  `Papers.arxiv_1901_06004.im_inner_phiEvenVec_diagRepEven_eq_zero`: membership of $\phi_s$ in
  $H_{\mathrm{Re}(s)}^+$ and realness of its $D$-orbit diagonal matrix coefficients.

## Source correspondence

* `main.tex`, Section 5, Lemma 5.3 (Eqs. (5.2)–(5.3), lines 263--298, 381): `phiPreimageFun`,
  `phiPreimageVec`, `piCompRep_weylElement_phiPreimageVec`, `phiFunc`,
  `phiFunc_eq_gamma_integral`, `phiFunc_eq_bessel_integral`, `exists_norm_phiFunc_le_exp`,
  `memLp_phiFunc`, `phiVec`, `phiEvenVec`, `im_phiFunc_ofReal`,
  `im_inner_phiVec_diagRep_eq_zero`, `im_inner_phiEvenVec_diagRepEven_eq_zero`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal InnerProductSpace Real Topology ComplexConjugate

namespace Papers.arxiv_1901_06004

/-! ### 3. Even Bessel-Potential Cyclic Vector $\phi_s$ and Gamma--Bessel Formulas -/

private lemma ae_comp_neg_one_div {p : ℝ → Prop} (hp : ∀ᵐ u : ℝ, p u) :
    ∀ᵐ x : ℝ, p (-1 / x) := by
  let M : Set ℝ := toMeasurable volume {u : ℝ | ¬p u}
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM_zero : volume M = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hp
  have h_inv_null : ∀ S : Set ℝ, MeasurableSet S → volume S = 0 →
      ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x⁻¹ ∉ S := by
    intro S hS_meas hS_zero
    let f : ℝ → ℝ := S.indicator fun _ ↦ 1
    have hf_ae : f =ᵐ[volume] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun u hu ↦ ?_) hS_zero
      by_contra hnot; simp [f, hnot] at hu
    have hf_int : IntegrableOn f (Ioi 0) volume :=
      (integrableOn_zero (μ := volume) (s := Ioi 0)).congr_fun_ae (ae_restrict_of_ae hf_ae.symm)
    have hf_int_sub := (integrableOn_Ioi_comp_rpow_iff f (p := -1) (by norm_num)).mpr hf_int
    have hf_val : ∫ x in Ioi (0 : ℝ), (|-1| * x ^ (-1 - 1 : ℝ)) • f (x ^ (-1 : ℝ)) = 0 := by
      rw [integral_comp_rpow_Ioi f (p := -1) (by norm_num)]
      exact integral_eq_zero_of_ae (ae_restrict_of_ae hf_ae)
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun x : ℝ ↦ (|-1| * x ^ (-1 - 1 : ℝ)) • f (x ^ (-1 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      simp only [abs_neg, abs_one, one_mul, smul_eq_mul]
      exact mul_nonneg (Real.rpow_nonneg hx.le _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hf_int_sub).mp hf_val
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae0] with x (hx : 0 < x) hx0 hxS
    simp only [abs_neg, abs_one, one_mul, smul_eq_mul, Real.rpow_neg_one, f,
      Set.indicator_of_mem hxS, mul_one] at hx0
    exact (Real.rpow_pos_of_pos hx (-1 - 1)).ne' hx0
  have hnegM_meas : MeasurableSet (Neg.neg ⁻¹' M) := measurable_neg hM_meas
  have hnegM_zero : volume (Neg.neg ⁻¹' M) = 0 := by
    rw [← Measure.map_apply measurable_neg hM_meas, Measure.map_neg_eq_self, hM_zero]
  have hpos : ∀ᵐ x : ℝ, 0 < x → -1 / x ∉ M := by
    filter_upwards [ae_imp_of_ae_restrict (h_inv_null _ hnegM_meas hnegM_zero)] with x hx hxp
    have h := hx hxp
    simpa [mem_preimage, neg_div, one_div] using h
  have hneg : ∀ᵐ x : ℝ, x < 0 → -1 / x ∉ M := by
    have hpos_M : ∀ᵐ y : ℝ, 0 < y → y⁻¹ ∉ M := ae_imp_of_ae_restrict (h_inv_null M hM_meas hM_zero)
    have hpos_null : volume {y : ℝ | 0 < y ∧ y⁻¹ ∈ M} = 0 := by
      rw [ae_iff] at hpos_M
      simpa [not_imp] using hpos_M
    have hpos_meas : MeasurableSet {y : ℝ | 0 < y ∧ y⁻¹ ∈ M} :=
      measurableSet_Ioi.inter (measurable_inv hM_meas)
    have hpre_eq : (Neg.neg : ℝ → ℝ) ⁻¹' {y : ℝ | 0 < y ∧ y⁻¹ ∈ M} =
        {x : ℝ | x < 0 ∧ -1 / x ∈ M} := by
      ext x
      simp [inv_neg, neg_div, one_div]
    have hneg_null : volume {x : ℝ | x < 0 ∧ -1 / x ∈ M} = 0 := by
      rw [← hpre_eq, (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
        hpos_meas.nullMeasurableSet]
      exact hpos_null
    have hae_not : ∀ᵐ x : ℝ, ¬(x < 0 ∧ -1 / x ∈ M) := by
      rw [ae_iff]
      simpa using hneg_null
    filter_upwards [hae_not] with x hx hxn hmem
    exact hx ⟨hxn, hmem⟩
  have hne0 : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hpos, hneg, hne0] with x h1 h2 hx0
  have hnotM : -1 / x ∉ M := by
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · exact h2 hlt
    · exact h1 hgt
  exact Classical.not_not.mp fun hnp ↦ hnotM (subset_toMeasurable _ _ hnp)

/-- The Bessel-potential preimage function $y \mapsto (1 + y^2)^{-(s + 1)/2}$ on $\mathbb{R}$. -/
def phiPreimageFun (s : ℂ) (y : ℝ) : ℂ :=
  ((1 + y ^ 2 : ℝ) : ℂ) ^ (-(s + 1) / 2)

theorem phiPreimageFun_def (s : ℂ) (y : ℝ) :
    phiPreimageFun s y = ((1 + y ^ 2 : ℝ) : ℂ) ^ (-(s + 1) / 2) := rfl

/-- The even Bessel-potential function
$\phi_s(x) = \int_{-\infty}^\infty e^{-i x y} (1 + y^2)^{-(s + 1)/2}\,dy$. -/
def phiFunc (s : ℂ) (x : ℝ) : ℂ :=
  angularFourierIntegral (phiPreimageFun s) x

theorem phiFunc_def (s : ℂ) (x : ℝ) :
    phiFunc s x = angularFourierIntegral (phiPreimageFun s) x := rfl

theorem phiFunc_eq_integral (s : ℂ) (x : ℝ) :
    phiFunc s x =
      ∫ y : ℝ, Complex.exp (-Complex.I * x * y) * ((1 + y ^ 2 : ℝ) : ℂ) ^ (-(s + 1) / 2) := by
  rw [phiFunc_def, angularFourierIntegral_def]
  simp_rw [phiPreimageFun_def]

private lemma continuous_one_add_sq_cpow (z : ℂ) :
    Continuous fun y : ℝ ↦ ((1 + y ^ 2 : ℝ) : ℂ) ^ z := by
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  have hslit : ((1 + y ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr (by positivity)
  exact ContinuousAt.comp (g := fun w : ℂ ↦ w ^ z)
    (f := fun w : ℝ ↦ ((1 + w ^ 2 : ℝ) : ℂ)) (continuousAt_cpow_const hslit) (by fun_prop)

private lemma norm_one_add_sq_cpow (z : ℂ) (y : ℝ) :
    ‖((1 + y ^ 2 : ℝ) : ℂ) ^ z‖ = (1 + y ^ 2) ^ z.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos (by positivity) z

theorem continuous_phiPreimageFun (s : ℂ) : Continuous (phiPreimageFun s) :=
  continuous_one_add_sq_cpow (-(s + 1) / 2)

/-- For $\mathrm{Re}(s) > 0$, the Bessel-potential preimage $(1 + y^2)^{-(s + 1)/2}$ is Lebesgue
integrable on $\mathbb{R}$. -/
theorem integrable_phiPreimageFun {s : ℂ} (hs0 : 0 < s.re) :
    Integrable (phiPreimageFun s) volume := by
  have hr : (Module.finrank ℝ ℝ : ℝ) < s.re + 1 := by simp [hs0]
  have hdom := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) hr
  refine hdom.mono' (continuous_phiPreimageFun s).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [phiPreimageFun_def, norm_one_add_sq_cpow]
  have hre : (-(s + 1) / 2).re = -(s.re + 1) / 2 := by simp [neg_div, add_div]
  rw [hre, Real.norm_eq_abs, sq_abs]

/-- For $\mathrm{Re}(s) > 0$, `phiPreimageFun s` belongs to unweighted $L^2(\mathbb{R})$. -/
theorem memLp_phiPreimageFun_volume {s : ℂ} (hs0 : 0 < s.re) :
    MemLp (phiPreimageFun s) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_phiPreimageFun s).aestronglyMeasurable]
  have hr : (Module.finrank ℝ ℝ : ℝ) < 2 * (s.re + 1) := by simp; linarith
  have hdom := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) hr
  refine hdom.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs, phiPreimageFun_def, norm_one_add_sq_cpow,
    ← Real.rpow_natCast ((1 + y ^ 2) ^ _) 2, ← Real.rpow_mul (by positivity)]
  congr 1
  have hre : (-(s + 1) / 2).re = -(s.re + 1) / 2 := by simp [neg_div, add_div]
  rw [hre]; ring

/-- For every $s \in \mathbb{C}$, `phiPreimageFun s` belongs to the weighted Hilbert space
$V_{\mathrm{Re}(s)} = L^2(\mathbb{R}, (1 + y^2)^{\mathrm{Re}(s)}\,dy)$. -/
theorem memLp_phiPreimageFun_measureV (s : ℂ) :
    MemLp (phiPreimageFun s) 2 (measureV s.re) := by
  have hmeas : AEStronglyMeasurable (phiPreimageFun s) (measureV s.re) :=
    (continuous_phiPreimageFun s).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hint : Integrable (fun y : ℝ ↦ ((1 + y ^ 2) ^ s.re) * ‖phiPreimageFun s y‖ ^ 2) volume := by
    refine integrable_inv_one_add_sq.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hre : (-(s + 1) / 2).re = -(s.re + 1) / 2 := by simp [neg_div, add_div]
    rw [phiPreimageFun_def, norm_one_add_sq_cpow, hre,
      ← Real.rpow_natCast ((1 + y ^ 2) ^ _) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity : 0 < 1 + y ^ 2)]
    have hexp : s.re + -(s.re + 1) / 2 * (2 : ℕ) = -1 := by push_cast; ring
    rw [hexp, Real.rpow_neg_one]
  rw [measureV_def, integrable_withDensity_iff_integrable_smul₀'
    (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact hint.congr (ae_of_all _ fun y ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul])

/-- The vector $(1 + y^2)^{-(s + 1)/2}$ in the weighted Hilbert space $V_s$ for real $s$. -/
def phiPreimageVec (s : ℝ) : weightedL2V s :=
  (memLp_phiPreimageFun_measureV (s : ℂ)).toLp (phiPreimageFun (s : ℂ))

theorem coeFn_phiPreimageVec (s : ℝ) :
    ⇑(phiPreimageVec s) =ᵐ[volume] phiPreimageFun (s : ℂ) :=
  (ae_eq_measureV_iff s).mp (memLp_phiPreimageFun_measureV (s : ℂ)).coeFn_toLp

theorem coeFn_phiPreimageVec_measureV (s : ℝ) :
    ⇑(phiPreimageVec s) =ᵐ[measureV s] phiPreimageFun (s : ℂ) :=
  (memLp_phiPreimageFun_measureV (s : ℂ)).coeFn_toLp

/-- The squared $V_s$ norm of `phiPreimageVec s` equals $\pi$. -/
theorem norm_sq_phiPreimageVec (s : ℝ) : ‖phiPreimageVec s‖ ^ 2 = Real.pi := by
  rw [norm_sq_weightedL2V_eq_integral]
  have hae : (fun x : ℝ ↦ ‖phiPreimageVec s x‖ ^ 2 * (1 + x ^ 2) ^ s) =ᵐ[volume]
      fun x : ℝ ↦ (1 + x ^ 2)⁻¹ := by
    filter_upwards [coeFn_phiPreimageVec s] with x hx
    rw [hx, phiPreimageFun_def, norm_one_add_sq_cpow]
    have hre : (-((s : ℂ) + 1) / 2).re = -(s + 1) / 2 := by simp [neg_div, add_div]
    rw [hre, ← Real.rpow_natCast ((1 + x ^ 2) ^ _) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity : 0 < 1 + x ^ 2)]
    have hexp : -(s + 1) / 2 * (2 : ℕ) + s = -1 := by push_cast; ring
    rw [hexp, Real.rpow_neg_one]
  rw [integral_congr_ae hae, integral_univ_inv_one_add_sq]

/-- For real $s$, `phiPreimageVec s` is fixed by the Weyl reflection $p$ under `piCompRep s`. -/
theorem piCompRep_weylElement_phiPreimageVec (s : ℝ) :
    piCompRep s weylElement (phiPreimageVec s) = phiPreimageVec s := by
  apply Lp.ext
  rw [ae_eq_measureV_iff]
  have hne0 : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [(ae_eq_measureV_iff s).mp (coeFn_piCompRep_weylElement s (phiPreimageVec s)),
    coeFn_phiPreimageVec s, ae_comp_neg_one_div (coeFn_phiPreimageVec s), hne0]
    with x hx_weyl hx_self hx_inv hx0
  rw [hx_weyl, hx_inv, hx_self, phiPreimageFun_def, phiPreimageFun_def]
  have hx_pos : 0 < |x| := abs_pos.mpr hx0
  have hexp_cast : (-((s : ℂ) + 1) / 2 : ℂ) = ((-(s + 1) / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hexp_cast, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow (by positivity),
    ← Complex.ofReal_mul]
  congr 1
  have hquad : 1 + (-1 / x) ^ 2 = (1 + x ^ 2) * (|x| ^ (-2 : ℝ)) := by
    have hsq : |x| ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le,
        Real.rpow_natCast, sq_abs]
    rw [hsq]; field_simp [hx0]; ring
  rw [hquad, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx_pos.le,
    ← mul_assoc, mul_comm (|x| ^ (-(s + 1))), mul_assoc, ← Real.rpow_add hx_pos]
  have hexp0 : -(s + 1) + -2 * (-(s + 1) / 2) = 0 := by ring
  rw [hexp0, Real.rpow_zero, mul_one]

private lemma gamma_half_one_add_ne_zero {s : ℂ} (hs0 : 0 < s.re) :
    Complex.Gamma ((1 + s) / 2) ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos (by
    simp only [add_div, Complex.add_re, Complex.div_ofNat_re, Complex.one_re]; linarith)

/-- **Gamma--Gaussian integral formula for $\phi_s$**: for $\mathrm{Re}(s) > 0$ and all
$x \in \mathbb{R}$,
$$\phi_s(x) = \frac{\sqrt{\pi}}{\Gamma((1 + s)/2)} \int_0^\infty \xi^{s/2 - 1} e^{-\xi}
  e^{-x^2 / (4 \xi)}\,d\xi.$$ -/
theorem phiFunc_eq_gamma_integral {s : ℂ} (hs0 : 0 < s.re) (x : ℝ) :
    phiFunc s x =
      (Real.sqrt Real.pi : ℂ) / Complex.Gamma ((1 + s) / 2) *
        ∫ ξ in Set.Ioi (0 : ℝ),
          (ξ : ℂ) ^ (s / 2 - 1) * Complex.exp (-ξ) *
            Complex.exp (-((x ^ 2 : ℝ) : ℂ) / (4 * ξ)) := by
  have hΓ_ne : Complex.Gamma ((1 + s) / 2) ≠ 0 := gamma_half_one_add_ne_zero hs0
  have ha_re : 0 < ((1 + s) / 2).re := by
    simp only [add_div, Complex.add_re, Complex.div_ofNat_re, Complex.one_re]; linarith
  let ν₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let Ψ : ℝ → ℝ → ℂ := fun y ξ ↦
    Complex.exp (-Complex.I * x * y) *
      ((ξ : ℂ) ^ ((s - 1) / 2) * Complex.exp (-(((1 + y ^ 2) * ξ : ℝ) : ℂ)))
  have hpt_y : ∀ y : ℝ,
      Complex.exp (-Complex.I * x * y) * phiPreimageFun s y =
        (Complex.Gamma ((1 + s) / 2))⁻¹ * ∫ ξ, Ψ y ξ ∂ν₀ := by
    intro y
    have hr_pos : 0 < 1 + y ^ 2 := by positivity
    have heuler := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (1 + s) / 2) ha_re hr_pos
    have ha_sub : (1 + s) / 2 - 1 = (s - 1) / 2 := by ring
    have hinv_pow : (1 / ((1 + y ^ 2 : ℝ) : ℂ)) ^ ((1 + s) / 2) = phiPreimageFun s y := by
      rw [one_div, Complex.inv_cpow_ofReal_nonneg hr_pos.le, ← Complex.cpow_neg,
        phiPreimageFun_def]
      congr 1; ring
    rw [ha_sub, hinv_pow] at heuler
    have hphi_eq : phiPreimageFun s y =
        (Complex.Gamma ((1 + s) / 2))⁻¹ *
          ∫ ξ, (ξ : ℂ) ^ ((s - 1) / 2) * Complex.exp (-(((1 + y ^ 2) * ξ : ℝ) : ℂ)) ∂ν₀ := by
      change phiPreimageFun s y = (Complex.Gamma ((1 + s) / 2))⁻¹ * ∫ ξ in Ioi 0, _
      have hcast_exp : ∀ ξ : ℝ, Complex.exp (-(((1 + y ^ 2) * ξ : ℝ) : ℂ)) =
          Complex.exp (-(((1 + y ^ 2 : ℝ) : ℂ) * (ξ : ℂ))) := fun ξ ↦ by push_cast; rfl
      simp_rw [hcast_exp]
      rw [heuler]
      field_simp [hΓ_ne]
    rw [hphi_eq, ← mul_assoc, mul_comm (Complex.exp _) (Complex.Gamma _ )⁻¹, mul_assoc,
      ← integral_const_mul]
  have hΨ_meas : AEStronglyMeasurable (Function.uncurry Ψ) (volume.prod ν₀) := by
    have hprod_eq : volume.prod ν₀ =
        ((volume : Measure ℝ).prod volume).restrict ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) := by
      rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
      simp only [Measure.restrict_univ]
    rw [hprod_eq]
    refine ContinuousOn.aestronglyMeasurable (fun p hp ↦ ?_)
      (MeasurableSet.univ.prod measurableSet_Ioi)
    have hξ_pos : 0 < p.2 := hp.2
    have hslit : (p.2 : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hξ_pos
    refine ContinuousWithinAt.mul (Continuous.continuousWithinAt (by fun_prop))
      (ContinuousWithinAt.mul ?_ (Continuous.continuousWithinAt (by fun_prop)))
    exact (ContinuousAt.comp (g := fun w : ℂ ↦ w ^ ((s - 1) / 2))
      (f := fun q : ℝ × ℝ ↦ (q.2 : ℂ)) (continuousAt_cpow_const hslit)
      (by fun_prop)).continuousWithinAt
  have hΨ_int : Integrable (Function.uncurry Ψ) (volume.prod ν₀) := by
    rw [integrable_prod_iff hΨ_meas]
    have hre_exp : ((s - 1) / 2).re = (1 + s.re) / 2 - 1 := by simp [sub_div]; ring
    constructor
    · refine ae_of_all _ fun y ↦ ?_
      have hr_pos : 0 < 1 + y ^ 2 := by positivity
      have hdom := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (1 + s.re) / 2)
        (by linarith) hr_pos
      have hm' : AEStronglyMeasurable (Ψ y) ν₀ := by
        refine ContinuousOn.aestronglyMeasurable (fun ξ (hξ : 0 < ξ) ↦ ?_) measurableSet_Ioi
        have hslit : (ξ : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hξ
        refine ContinuousWithinAt.mul continuousWithinAt_const
          (ContinuousWithinAt.mul ?_ (Continuous.continuousWithinAt (by fun_prop)))
        exact ((continuousAt_cpow_const hslit).comp
          Complex.continuous_ofReal.continuousAt).continuousWithinAt
      refine hdom.mono' hm' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
      change ‖Ψ y ξ‖ ≤ _
      dsimp only [Ψ]
      have hexp1 : -Complex.I * (x : ℂ) * (y : ℂ) = (-(x * y) : ℝ) * Complex.I := by
        push_cast; ring
      have hexp2 : -(((1 + y ^ 2) * ξ : ℝ) : ℂ) = ((-( (1 + y ^ 2) * ξ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [norm_mul, hexp1, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hξ, hre_exp, hexp2, Complex.norm_exp,
        Complex.ofReal_re]
    · have hr_fin : (Module.finrank ℝ ℝ : ℝ) < s.re + 1 := by simp [hs0]
      have hdom_y := (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) hr_fin).mul_const
        (Real.Gamma ((1 + s.re) / 2))
      refine hdom_y.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only [Function.uncurry_apply_pair]
      have hr_pos : 0 < 1 + y ^ 2 := by positivity
      have heq_ξ : (fun ξ : ℝ ↦ ‖Ψ y ξ‖) =ᵐ[ν₀]
          fun ξ : ℝ ↦ ξ ^ ((1 + s.re) / 2 - 1) * Real.exp (-((1 + y ^ 2) * ξ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
        dsimp only [Ψ]
        have hexp1 : -Complex.I * (x : ℂ) * (y : ℂ) = (-(x * y) : ℝ) * Complex.I := by
          push_cast; ring
        have hexp2 : -(((1 + y ^ 2) * ξ : ℝ) : ℂ) = ((-((1 + y ^ 2) * ξ) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [norm_mul, hexp1, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos hξ, hre_exp, hexp2, Complex.norm_exp,
          Complex.ofReal_re]
      change (1 + ‖y‖ ^ 2) ^ (-(s.re + 1) / 2) * Real.Gamma ((1 + s.re) / 2) = ∫ ξ, ‖Ψ y ξ‖ ∂ν₀
      rw [integral_congr_ae heq_ξ,
        show (∫ ξ, ξ ^ ((1 + s.re) / 2 - 1) * Real.exp (-((1 + y ^ 2) * ξ)) ∂ν₀) =
          ∫ ξ in Ioi 0, ξ ^ ((1 + s.re) / 2 - 1) * Real.exp (-((1 + y ^ 2) * ξ)) from rfl,
        Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hr_pos,
        Real.norm_eq_abs, sq_abs, one_div, Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le]
      congr 2; ring
  have hinner_y : ∀ ξ > 0,
      ∫ y : ℝ, Ψ y ξ =
        (Real.sqrt Real.pi : ℂ) * ((ξ : ℂ) ^ (s / 2 - 1) * Complex.exp (-ξ) *
          Complex.exp (-((x ^ 2 : ℝ) : ℂ) / (4 * ξ))) := by
    intro ξ hξ
    have hpull : (fun y : ℝ ↦ Ψ y ξ) = fun y : ℝ ↦
        ((ξ : ℂ) ^ ((s - 1) / 2) * Complex.exp (-ξ)) *
          (Complex.exp (Complex.I * (-(x : ℂ)) * (y : ℂ)) *
            Complex.exp (-(ξ : ℂ) * (y : ℂ) ^ 2)) := by
      ext y; dsimp only [Ψ]
      have hexp_split : Complex.exp (-(((1 + y ^ 2) * ξ : ℝ) : ℂ)) =
          Complex.exp (-ξ) * Complex.exp (-(ξ : ℂ) * (y : ℂ) ^ 2) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hexp_ix : Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) =
          Complex.exp (Complex.I * (-(x : ℂ)) * (y : ℂ)) := by
        congr 1; ring
      rw [hexp_split, hexp_ix]; ring
    rw [hpull, integral_const_mul,
      fourierIntegral_gaussian (by simpa using hξ : 0 < (ξ : ℂ).re) (-(x : ℂ))]
    have hpi_xi : ((Real.pi : ℂ) / (ξ : ℂ)) ^ (1 / 2 : ℂ) =
        (Real.sqrt Real.pi : ℂ) * (ξ : ℂ) ^ (-(1 / 2 : ℂ)) := by
      have hc1 : ((Real.pi : ℂ) / (ξ : ℂ)) = ((Real.pi * ξ⁻¹ : ℝ) : ℂ) := by
        push_cast; rw [div_eq_mul_inv]
      have hc2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hc1, hc2, ← Complex.ofReal_cpow (by positivity),
        Real.mul_rpow Real.pi_pos.le (inv_nonneg.mpr hξ.le), ← Real.sqrt_eq_rpow,
        Real.inv_rpow hξ.le, ← Real.rpow_neg hξ.le, Complex.ofReal_mul,
        Complex.ofReal_cpow hξ.le]
      congr 2; push_cast; rfl
    have hxi_comb : (ξ : ℂ) ^ ((s - 1) / 2) * (ξ : ℂ) ^ (-(1 / 2 : ℂ)) = (ξ : ℂ) ^ (s / 2 - 1) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hξ.ne')]
      congr 1; ring
    have hsq_neg : -(-(x : ℂ)) ^ 2 / (4 * (ξ : ℂ)) = -((x ^ 2 : ℝ) : ℂ) / (4 * (ξ : ℂ)) := by
      push_cast; ring
    rw [hpi_xi, hsq_neg]
    calc
      ((ξ : ℂ) ^ ((s - 1) / 2) * Complex.exp (-ξ)) *
          ((Real.sqrt Real.pi : ℂ) * (ξ : ℂ) ^ (-(1 / 2 : ℂ)) *
            Complex.exp (-((x ^ 2 : ℝ) : ℂ) / (4 * (ξ : ℂ))))
        = (Real.sqrt Real.pi : ℂ) *
            (((ξ : ℂ) ^ ((s - 1) / 2) * (ξ : ℂ) ^ (-(1 / 2 : ℂ))) * Complex.exp (-ξ) *
              Complex.exp (-((x ^ 2 : ℝ) : ℂ) / (4 * (ξ : ℂ)))) := by ring
      _ = _ := by rw [hxi_comb]
  rw [phiFunc_def, angularFourierIntegral_def, integral_congr_ae (ae_of_all _ hpt_y),
    integral_const_mul, integral_integral_swap hΨ_int]
  have hcongr_ξ : (fun ξ : ℝ ↦ ∫ y : ℝ, Ψ y ξ) =ᵐ[ν₀] fun ξ : ℝ ↦
      (Real.sqrt Real.pi : ℂ) * ((ξ : ℂ) ^ (s / 2 - 1) * Complex.exp (-ξ) *
        Complex.exp (-((x ^ 2 : ℝ) : ℂ) / (4 * ξ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    exact hinner_y ξ hξ
  rw [integral_congr_ae hcongr_ξ, integral_const_mul]
  change (Complex.Gamma ((1 + s) / 2))⁻¹ * ((Real.sqrt Real.pi : ℂ) * ∫ ξ in Ioi 0, _) = _
  rw [← mul_assoc, inv_mul_eq_div]

/-- **Modified-Bessel integral formula for $\phi_s$**: for $\mathrm{Re}(s) > 0$ and $x \neq 0$,
$$\phi_s(x) = \frac{\sqrt{\pi}}{\Gamma((1 + s)/2)} \left|\frac{x}{2}\right|^{s/2}
  \int_0^\infty \xi^{s/2 - 1} \exp\!\bigl(-|x| (\xi + \xi^{-1}) / 2\bigr)\,d\xi.$$ -/
theorem phiFunc_eq_bessel_integral {s : ℂ} (hs0 : 0 < s.re) {x : ℝ} (hx : x ≠ 0) :
    phiFunc s x =
      (Real.sqrt Real.pi : ℂ) / Complex.Gamma ((1 + s) / 2) *
        ((|x| / 2 : ℝ) : ℂ) ^ (s / 2) *
        ∫ ξ in Set.Ioi (0 : ℝ),
          (ξ : ℂ) ^ (s / 2 - 1) *
            Complex.exp (-((|x| * (ξ + ξ⁻¹) / 2 : ℝ) : ℂ)) := by
  rw [phiFunc_eq_gamma_integral hs0 x]
  let b : ℝ := |x| / 2
  have hb : 0 < b := div_pos (abs_pos.mpr hx) two_pos
  have hb_c_ne : ((b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  let G : ℝ → ℂ := fun ξ ↦
    (ξ : ℂ) ^ (s / 2 - 1) * Complex.exp (-ξ) * Complex.exp (-((x ^ 2 : ℝ) : ℂ) / (4 * ξ))
  have hcov : ∫ ξ in Ioi (0 : ℝ), G ξ = b • ∫ u in Ioi (0 : ℝ), G (b * u) := by
    simpa only [mul_zero] using (integral_comp_mul_left_Ioi' G 0 hb).symm
  change _ * ∫ ξ in Ioi (0 : ℝ), G ξ = _
  rw [hcov, Complex.real_smul, ← integral_const_mul]
  have hcongr : ∫ u in Ioi (0 : ℝ), (b : ℂ) * G (b * u) =
      ∫ u in Ioi (0 : ℝ), ((b : ℂ) ^ (s / 2)) *
        ((u : ℂ) ^ (s / 2 - 1) * Complex.exp (-((|x| * (u + u⁻¹) / 2 : ℝ) : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    dsimp only [G]
    have hpow : (b : ℂ) * ((b * u : ℝ) : ℂ) ^ (s / 2 - 1) =
        (b : ℂ) ^ (s / 2) * (u : ℂ) ^ (s / 2 - 1) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hb.le hu.le, ← mul_assoc]
      congr 1
      nth_rw 1 [← Complex.cpow_one (b : ℂ)]
      rw [← Complex.cpow_add _ _ hb_c_ne]
      congr 1; ring
    have hexp : Complex.exp (-((b * u : ℝ) : ℂ)) *
        Complex.exp (-((x ^ 2 : ℝ) : ℂ) / (4 * ((b * u : ℝ) : ℂ))) =
        Complex.exp (-((|x| * (u + u⁻¹) / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      have hsq : x ^ 2 = 4 * b ^ 2 := by
        dsimp only [b]; rw [div_pow, sq_abs]; ring
      have hreal : -(b * u) + -(x ^ 2 / (4 * (b * u))) = -(|x| * (u + u⁻¹) / 2) := by
        rw [hsq]; dsimp only [b] at hb ⊢
        field_simp [hb.ne', hu.ne']; ring
      have hcast : -((b * u : ℝ) : ℂ) + -((x ^ 2 : ℝ) : ℂ) / (4 * ((b * u : ℝ) : ℂ)) =
          ((-(b * u) + -(x ^ 2 / (4 * (b * u))) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, hreal, Complex.ofReal_neg]
    calc
      (b : ℂ) * (((b * u : ℝ) : ℂ) ^ (s / 2 - 1) * Complex.exp (-((b * u : ℝ) : ℂ)) *
          Complex.exp (-((x ^ 2 : ℝ) : ℂ) / (4 * ((b * u : ℝ) : ℂ))))
        = ((b : ℂ) * ((b * u : ℝ) : ℂ) ^ (s / 2 - 1)) *
            (Complex.exp (-((b * u : ℝ) : ℂ)) *
              Complex.exp (-((x ^ 2 : ℝ) : ℂ) / (4 * ((b * u : ℝ) : ℂ)))) := by ring
      _ = _ := by rw [hpow, hexp, mul_assoc]
  rw [hcongr, integral_const_mul, ← mul_assoc]

/-- **Uniform exponential decay of $\phi_s$**: for $\mathrm{Re}(s) > 0$, there exists $M > 0$ such
that $\|\phi_s(x)\| \le M e^{-|x| / 2}$ for all $x \in \mathbb{R}$. -/
theorem exists_norm_phiFunc_le_exp {s : ℂ} (hs0 : 0 < s.re) :
    ∃ M > 0, ∀ x : ℝ, ‖phiFunc s x‖ ≤ M * Real.exp (-|x| / 2) := by
  have hΓ1_ne : Complex.Gamma ((1 + s) / 2) ≠ 0 := gamma_half_one_add_ne_zero hs0
  have hΓ2_pos : 0 < Real.Gamma (s.re / 2) := Real.Gamma_pos_of_pos (half_pos hs0)
  let c₀ : ℝ := ‖(Real.sqrt Real.pi : ℂ) / Complex.Gamma ((1 + s) / 2)‖
  have hc₀_pos : 0 < c₀ :=
    norm_pos_iff.mpr (div_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr Real.pi_pos).ne') hΓ1_ne)
  let M : ℝ := c₀ * ((1 / (2⁻¹ : ℝ)) ^ (s.re / 2) * Real.Gamma (s.re / 2))
  have hM_pos : 0 < M := by unfold M; positivity
  refine ⟨M, hM_pos, fun x ↦ ?_⟩
  rw [phiFunc_eq_gamma_integral hs0 x, norm_mul]
  have hdom := (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := s.re / 2) (half_pos hs0)
    (by positivity : (0 : ℝ) < 2⁻¹)).const_mul (Real.exp (-|x| / 2))
  have hval : ∫ ξ in Ioi (0 : ℝ),
      Real.exp (-|x| / 2) * (ξ ^ (s.re / 2 - 1) * Real.exp (-(2⁻¹ * ξ))) =
      ((1 / (2⁻¹ : ℝ)) ^ (s.re / 2) * Real.Gamma (s.re / 2)) * Real.exp (-|x| / 2) := by
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (half_pos hs0)
      (by positivity : (0 : ℝ) < 2⁻¹), mul_comm]
  have h_ae_bound : (fun ξ : ℝ ↦
      ‖(ξ : ℂ) ^ (s / 2 - 1) * Complex.exp (-ξ) * Complex.exp (-((x ^ 2 : ℝ) : ℂ) / (4 * ξ))‖) ≤ᵐ[
        volume.restrict (Ioi (0 : ℝ))] fun ξ : ℝ ↦
      Real.exp (-|x| / 2) * (ξ ^ (s.re / 2 - 1) * Real.exp (-(2⁻¹ * ξ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
    have hre : (s / 2 - 1).re = s.re / 2 - 1 := by simp
    have he1 : -(ξ : ℂ) = ((-ξ : ℝ) : ℂ) := by push_cast; rfl
    have he2 : -((x ^ 2 : ℝ) : ℂ) / (4 * (ξ : ℂ)) = ((-(x ^ 2 / (4 * ξ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hξ, hre, he1, he2,
      Complex.norm_exp, Complex.norm_exp, Complex.ofReal_re, Complex.ofReal_re,
      mul_assoc, ← Real.exp_add, mul_left_comm (Real.exp (-|x| / 2)), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hξ.le _)
    have hamgm : 2 * |x| * ξ ≤ 2 * ξ ^ 2 + x ^ 2 := by
      nlinarith [sq_nonneg ξ, sq_nonneg (ξ - |x|), sq_abs x]
    have hdiv : |x| / 2 ≤ ξ / 2 + x ^ 2 / (4 * ξ) := by
      rw [div_add_div _ _ two_ne_zero (by positivity), div_le_div_iff₀ two_pos (by positivity)]
      linarith
    linarith
  have h_meas : AEStronglyMeasurable (fun ξ : ℝ ↦
      ‖(ξ : ℂ) ^ (s / 2 - 1) * Complex.exp (-ξ) *
        Complex.exp (-((x ^ 2 : ℝ) : ℂ) / (4 * ξ))‖) (volume.restrict (Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable (fun ξ (hξ : 0 < ξ) ↦ ?_) measurableSet_Ioi
    have hslit : (ξ : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hξ
    refine ContinuousWithinAt.norm (ContinuousWithinAt.mul (ContinuousWithinAt.mul ?_
      (Continuous.continuousWithinAt (by fun_prop))) (ContinuousWithinAt.cexp ?_))
    · exact ((continuousAt_cpow_const hslit).comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
    · exact continuousWithinAt_const.div (continuousWithinAt_const.mul
        Complex.continuous_ofReal.continuousWithinAt)
        (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hξ.ne'))
  have h_int : IntegrableOn (fun ξ : ℝ ↦
      ‖(ξ : ℂ) ^ (s / 2 - 1) * Complex.exp (-ξ) *
        Complex.exp (-((x ^ 2 : ℝ) : ℂ) / (4 * ξ))‖) (Ioi 0) volume :=
    hdom.mono' h_meas (h_ae_bound.mono fun ξ hle ↦ by
      rwa [Real.norm_of_nonneg (norm_nonneg _)])
  have hint_norm : ‖∫ ξ in Ioi (0 : ℝ),
      (ξ : ℂ) ^ (s / 2 - 1) * Complex.exp (-ξ) * Complex.exp (-((x ^ 2 : ℝ) : ℂ) / (4 * ξ))‖ ≤
      ((1 / (2⁻¹ : ℝ)) ^ (s.re / 2) * Real.Gamma (s.re / 2)) * Real.exp (-|x| / 2) := by
    rw [← hval]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (μ := volume.restrict (Ioi (0 : ℝ))) h_int hdom h_ae_bound)
  calc
    c₀ * ‖∫ ξ in Ioi (0 : ℝ),
        (ξ : ℂ) ^ (s / 2 - 1) * Complex.exp (-ξ) * Complex.exp (-((x ^ 2 : ℝ) : ℂ) / (4 * ξ))‖
      ≤ c₀ * (((1 / (2⁻¹ : ℝ)) ^ (s.re / 2) * Real.Gamma (s.re / 2)) * Real.exp (-|x| / 2)) :=
        mul_le_mul_of_nonneg_left hint_norm hc₀_pos.le
    _ = M * Real.exp (-|x| / 2) := by dsimp only [M]; ring

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ Real.exp (-c * |x|)) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · exact (integrableOn_exp_mul_Iic hc 0).congr_fun
      (fun x (hx : x ≤ 0) ↦ by rw [abs_of_nonpos hx]; ring_nf) measurableSet_Iic
  · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun x (hx : 0 < x) ↦ by rw [abs_of_pos hx]) measurableSet_Ioi

private lemma integrable_of_continuous_of_exp_decay {g : ℝ → ℂ} (hcont : Continuous g)
    {M c : ℝ} (hc : 0 < c) (hbound : ∀ x : ℝ, ‖g x‖ ≤ M * Real.exp (-c * |x|)) :
    Integrable g volume := by
  refine ((integrable_exp_neg_mul_abs hc).const_mul M).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  exact hbound x

private lemma memLp_two_volume_of_continuous_of_exp_decay {g : ℝ → ℂ} (hcont : Continuous g)
    {M c : ℝ} (_hM : 0 ≤ M) (hc : 0 < c) (hbound : ∀ x : ℝ, ‖g x‖ ≤ M * Real.exp (-c * |x|)) :
    MemLp g 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  refine ((integrable_exp_neg_mul_abs (mul_pos two_pos hc)).const_mul (M ^ 2)).mono'
    (hcont.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    ‖g x‖ ^ 2 ≤ (M * Real.exp (-c * |x|)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2
    _ = M ^ 2 * Real.exp (-(2 * c) * |x|) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

private lemma memLp_two_measureH_of_continuous_of_exp_decay {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {g : ℝ → ℂ} (hcont : Continuous g) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hbound : ∀ x : ℝ, ‖g x‖ ≤ M * Real.exp (-c * |x|)) :
    MemLp g 2 (measureH σ) := by
  rw [memLp_two_measureH_iff]
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [← integrableOn_univ]
  have huniv : (univ : Set ℝ) = Iic (-1) ∪ Icc (-1) 1 ∪ Ioi 1 := by
    ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ioi, true_iff]
    rcases le_or_gt x (-1) with h1 | h1; · exact Or.inl (Or.inl h1)
    rcases le_or_gt x 1 with h2 | h2
    · exact Or.inl (Or.inr ⟨h1.le, h2⟩)
    · exact Or.inr h2
  rw [huniv]
  have hmeas_sq : AEStronglyMeasurable (fun x : ℝ ↦ ‖g x‖ ^ 2 * |x| ^ (-σ)) volume :=
    (hcont.norm.pow 2).aestronglyMeasurable.mul (Measurable.aestronglyMeasurable (by fun_prop))
  have hexp_int := (integrable_exp_neg_mul_abs (mul_pos two_pos hc)).const_mul (M ^ 2)
  have h_outer : ∀ S : Set ℝ, MeasurableSet S → (∀ x ∈ S, 1 ≤ |x|) →
      IntegrableOn (fun x : ℝ ↦ ‖g x‖ ^ 2 * |x| ^ (-σ)) S volume := by
    intro S hS h1
    refine hexp_int.integrableOn.mono' hmeas_sq.restrict ?_
    filter_upwards [ae_restrict_mem hS] with x hxS
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg x) _))]
    have hrpow_le : |x| ^ (-σ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (h1 x hxS) (neg_nonpos.mpr hσ0.le)
    calc
      ‖g x‖ ^ 2 * |x| ^ (-σ) ≤ (M * Real.exp (-c * |x|)) ^ 2 * 1 :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2) hrpow_le
          (Real.rpow_nonneg (abs_nonneg x) _) (sq_nonneg _)
      _ = M ^ 2 * Real.exp (-(2 * c) * |x|) := by
        rw [mul_one, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hIcc_rpow : IntegrableOn (fun x : ℝ ↦ |x| ^ (-σ)) (Icc (-1) 1) volume := by
    have hpos : IntegrableOn (fun x : ℝ ↦ |x| ^ (-σ)) (Ioc 0 1) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -σ))).congr_fun
        (fun x hx ↦ by rw [abs_of_pos hx.1]) measurableSet_Ioc
    have hIcc0 : IntegrableOn (fun x : ℝ ↦ |x| ^ (-σ)) (Icc 0 1) volume := by
      have hu : Icc (0 : ℝ) 1 = {0} ∪ Ioc 0 1 := by
        ext x; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.eq_or_lt.imp Eq.symm fun hlt ↦ ⟨hlt, h2⟩,
          fun h ↦ h.elim (fun h0 ↦ ⟨h0.ge, h0 ▸ zero_le_one⟩) fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
      rw [hu, integrableOn_union]; exact ⟨integrableOn_singleton (hx := by simp), hpos⟩
    have hIcc_neg : IntegrableOn (fun x : ℝ ↦ |x| ^ (-σ)) (Icc (-1) 0) volume := by
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Icc 0 1 = Icc (-1) 0 := by
        ext x; simp only [mem_preimage, mem_Icc]
        constructor <;> (rintro ⟨h1, h2⟩; constructor <;> linarith)
      have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun x : ℝ ↦ |x| ^ (-σ)) (s := Icc 0 1)
      rw [hpre] at hcomp
      exact (hcomp.mpr hIcc0).congr_fun (fun x _ ↦ by simp [abs_neg]) measurableSet_Icc
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one, integrableOn_union]
    exact ⟨hIcc_neg, hIcc0⟩
  have hIcc : IntegrableOn (fun x : ℝ ↦ ‖g x‖ ^ 2 * |x| ^ (-σ)) (Icc (-1) 1) volume := by
    refine (hIcc_rpow.const_mul (M ^ 2)).mono' hmeas_sq.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg x) _))]
    have hg_le : ‖g x‖ ≤ M := by
      refine (hbound x).trans (mul_le_of_le_one_right hM ?_)
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (abs_nonneg x))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hg_le 2)
      (Real.rpow_nonneg (abs_nonneg x) _)
  exact ((h_outer (Iic (-1)) measurableSet_Iic fun x (hx : x ≤ -1) ↦ by
    rw [abs_of_nonpos (by linarith : x ≤ 0)]; linarith).union hIcc).union
    (h_outer (Ioi 1) measurableSet_Ioi fun x (hx : 1 < x) ↦ by
      rw [abs_of_pos (zero_lt_one.trans hx)]; exact hx.le)

theorem continuous_phiFunc {s : ℂ} (hs0 : 0 < s.re) : Continuous (phiFunc s) :=
  continuous_angularFourierIntegral (integrable_phiPreimageFun hs0)

/-- For $\mathrm{Re}(s) > 0$, `phiFunc s` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_phiFunc {s : ℂ} (hs0 : 0 < s.re) : Integrable (phiFunc s) volume := by
  obtain ⟨M, hM, hbound⟩ := exists_norm_phiFunc_le_exp hs0
  refine integrable_of_continuous_of_exp_decay (M := M) (continuous_phiFunc hs0)
    (by positivity : (0 : ℝ) < 2⁻¹) fun x ↦ ?_
  simpa [div_eq_inv_mul, neg_mul] using hbound x

/-- For $\mathrm{Re}(s) > 0$, `phiFunc s` belongs to unweighted $L^2(\mathbb{R})$. -/
theorem memLp_phiFunc_volume {s : ℂ} (hs0 : 0 < s.re) : MemLp (phiFunc s) 2 volume := by
  obtain ⟨M, hM, hbound⟩ := exists_norm_phiFunc_le_exp hs0
  refine memLp_two_volume_of_continuous_of_exp_decay (continuous_phiFunc hs0) hM.le
    (by positivity : (0 : ℝ) < 2⁻¹) fun x ↦ ?_
  simpa [div_eq_inv_mul, neg_mul] using hbound x

/-- For $0 < \mathrm{Re}(s) < 1$, `phiFunc s` belongs to the weighted Hilbert space
$H_{\mathrm{Re}(s)} = L^2(\mathbb{R}, |x|^{-\mathrm{Re}(s)}\,dx)$. -/
theorem memLp_phiFunc {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    MemLp (phiFunc s) 2 (measureH s.re) := by
  obtain ⟨M, hM, hbound⟩ := exists_norm_phiFunc_le_exp hs0
  refine memLp_two_measureH_of_continuous_of_exp_decay hs0 hs1 (continuous_phiFunc hs0) hM.le
    (by positivity : (0 : ℝ) < 2⁻¹) fun x ↦ ?_
  simpa [div_eq_inv_mul, neg_mul] using hbound x

/-- The $L^2$ class of $\phi_s$ in $H_{\mathrm{Re}(s)}$ for $0 < \mathrm{Re}(s) < 1$. -/
def phiVec {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) : weightedL2H s.re :=
  (memLp_phiFunc hs0 hs1).toLp (phiFunc s)

theorem coeFn_phiVec {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ⇑(phiVec hs0 hs1) =ᵐ[volume] phiFunc s :=
  ae_eq_measureH_iff.mp (memLp_phiFunc hs0 hs1).coeFn_toLp

theorem coeFn_phiVec_measureH {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ⇑(phiVec hs0 hs1) =ᵐ[measureH s.re] phiFunc s :=
  (memLp_phiFunc hs0 hs1).coeFn_toLp

/-- The Bessel-potential Fourier transform $\phi_s$ is an even function on $\mathbb{R}$. -/
theorem phiFunc_neg (s : ℂ) (x : ℝ) : phiFunc s (-x) = phiFunc s x := by
  rw [phiFunc_eq_integral, phiFunc_eq_integral,
    ← (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun y : ℝ ↦
        Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * ((1 + y ^ 2 : ℝ) : ℂ) ^ (-(s + 1) / 2))]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [neg_sq]
  congr 2; push_cast; ring

/-- For $0 < \mathrm{Re}(s) < 1$, `phiVec hs0 hs1` lies in the closed even subspace
$H_{\mathrm{Re}(s)}^+$. -/
theorem phiVec_mem_evenSubspace {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    phiVec hs0 hs1 ∈ evenSubspace s.re := by
  rw [mem_evenSubspace_iff_ae]
  have hqn := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [coeFn_phiVec hs0 hs1, hqn.ae_eq_comp (coeFn_phiVec hs0 hs1)] with x hx1 hx2
  simp only [Function.comp_apply] at hx2
  rw [hx1, hx2, phiFunc_neg]

/-- The even Bessel-potential cyclic vector $\phi_s$ packaged as an element of
$H_{\mathrm{Re}(s)}^+$. -/
def phiEvenVec {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) : evenSubspace s.re :=
  ⟨phiVec hs0 hs1, phiVec_mem_evenSubspace hs0 hs1⟩

@[simp, grind =]
theorem coe_phiEvenVec {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ((phiEvenVec hs0 hs1 : evenSubspace s.re) : weightedL2H s.re) = phiVec hs0 hs1 := rfl

/-- For real parameter $s \in \mathbb{R}$, $\phi_s(x)$ is real-valued at every $x \in \mathbb{R}$.
-/
theorem im_phiFunc_ofReal (s : ℝ) (x : ℝ) : (phiFunc (s : ℂ) x).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [phiFunc_eq_integral, ← integral_conj]
  have hexp_cast : (-((s : ℂ) + 1) / 2 : ℂ) = ((-(s + 1) / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hcongr : ∀ y : ℝ, conj (Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) *
        ((1 + y ^ 2 : ℝ) : ℂ) ^ (-((s : ℂ) + 1) / 2)) =
      Complex.exp (-Complex.I * (x : ℂ) * ((-y : ℝ) : ℂ)) *
        ((1 + (-y) ^ 2 : ℝ) : ℂ) ^ (-((s : ℂ) + 1) / 2) := by
    intro y
    rw [map_mul, ← Complex.exp_conj, hexp_cast, ← Complex.ofReal_cpow (by positivity),
      Complex.conj_ofReal, Complex.ofReal_cpow (by positivity), neg_sq]
    congr 2; simp
  rw [integral_congr_ae (ae_of_all _ hcongr),
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun y : ℝ ↦
        Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) *
          ((1 + y ^ 2 : ℝ) : ℂ) ^ (-((s : ℂ) + 1) / 2)),
    ← phiFunc_eq_integral]

/-- For real $s \in (0, 1)$ and every $\gamma \in D$, the matrix coefficient
$\langle \phi_s, R(\gamma) \phi_s \rangle_{H_s}$ has zero imaginary part. -/
theorem im_inner_phiVec_diagRep_eq_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (γ : diagonalSubgroup) :
    (⟪phiVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1),
      diagRep (s : ℂ) γ
        (phiVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1))⟫_ℂ).im = 0 := by
  have hs0' : 0 < ((s : ℂ)).re := by simpa using hs0
  have hs1' : ((s : ℂ)).re < 1 := by simpa using hs1
  let v := phiVec hs0' hs1'
  change (inner ℂ v (diagRep (s : ℂ) γ v)).im = 0
  have hint := integrable_inner_mul_rpow_of_weightedL2H ((s : ℂ)).re v (diagRep (s : ℂ) γ v)
  rw [inner_weightedL2H_eq_integral, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
  refine integral_eq_zero_of_ae ?_
  obtain ⟨a, d, hγ⟩ := forall_mem_diagonalSubgroup γ.2
  have ha : (γ : GL (Fin 2) ℝ) 0 0 ≠ 0 := by simp [hγ]
  have hd : (γ : GL (Fin 2) ℝ) 1 1 ≠ 0 := by simp [hγ]
  let r := ((γ : GL (Fin 2) ℝ) 1 1)⁻¹ * (γ : GL (Fin 2) ℝ) 0 0
  have hr : r ≠ 0 := mul_ne_zero (inv_ne_zero hd) ha
  have hqr := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hr
  filter_upwards [coeFn_phiVec hs0' hs1', coeFn_diagRep_apply (s : ℂ) γ v,
    hqr.ae_eq_comp (coeFn_phiVec hs0' hs1')] with x hx1 hx2 hx3
  simp only [Function.comp_apply, smul_eq_mul] at hx3
  have hr_arg : r * x = ((γ : GL (Fin 2) ℝ) 1 1)⁻¹ * x * (γ : GL (Fin 2) ℝ) 0 0 := by
    dsimp only [r]; ring
  rw [hr_arg] at hx3
  dsimp only [Function.comp_apply, Complex.imCLM_apply]
  rw [hx1, hx2, hx3]
  have he1 : ((1 - (s : ℂ)) / 2 : ℂ) = (((1 - s) / 2 : ℝ) : ℂ) := by push_cast; rfl
  have he2 : (((s : ℂ) - 1) / 2 : ℂ) = (((s - 1) / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [he1, he2, ← Complex.ofReal_cpow (abs_nonneg _), ← Complex.ofReal_cpow (abs_nonneg _)]
  have him1 := im_phiFunc_ofReal s x
  have him2 := im_phiFunc_ofReal s (((γ : GL (Fin 2) ℝ) 1 1)⁻¹ * x * (γ : GL (Fin 2) ℝ) 0 0)
  rw [RCLike.inner_apply]
  simp [Complex.mul_im, him1, him2]

/-- For real $s \in (0, 1)$ and every $\gamma \in D$, the $H_s^+$ matrix coefficient
$\langle \phi_s, R^+(\gamma) \phi_s \rangle_{H_s^+}$ is real. -/
theorem im_inner_phiEvenVec_diagRepEven_eq_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (γ : diagonalSubgroup) :
    (⟪phiEvenVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1),
      diagRepEven (s : ℂ) γ
        (phiEvenVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1))⟫_ℂ).im = 0 := by
  change (⟪((phiEvenVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1) :
    evenSubspace ((s : ℂ)).re) : weightedL2H ((s : ℂ)).re),
    ((diagRepEven (s : ℂ) γ
      (phiEvenVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1)) :
      evenSubspace ((s : ℂ)).re) : weightedL2H ((s : ℂ)).re)⟫_ℂ).im = 0
  rw [coe_phiEvenVec, coe_diagRepEven_apply, coe_phiEvenVec]
  exact im_inner_phiVec_diagRep_eq_zero hs0 hs1 γ


end Papers.arxiv_1901_06004
