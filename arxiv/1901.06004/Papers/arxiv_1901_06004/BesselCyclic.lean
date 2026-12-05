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

public import Papers.arxiv_1901_06004.BesselEven

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Cyclic $D$-Orbits of Even and Odd Bessel-Potential Vectors in $H_s^\pm$

This module formalizes the cyclic density of the $D$-orbit of $\phi_s$ in $H_{\mathrm{Re}(s)}^+$
(Lemma 5.3) and constructs the repaired odd Bessel-potential vector $\tilde{\psi}_s \in
H_{\mathrm{Re}(s)}^-$ together with the cyclic density of its $D$-orbit in $H_{\mathrm{Re}(s)}^-$
(repaired Lemma 5.4) from Section 5 of Qifu Zheng, *"Generalized Watson Transforms II: The
Complementary Series of $\mathrm{GL}(2, \mathbb{R})$"* (`arXiv:1901.06004v1`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_1901_06004.dense_span_diagRepEven_phi`: the $D$-orbit of $\phi_s$ spans a dense
  subspace of $H_{\mathrm{Re}(s)}^+$ for $0 < \mathrm{Re}(s) < 1$.
* `Papers.arxiv_1901_06004.psiRepairedPreimageFun`,
  `Papers.arxiv_1901_06004.psiRepairedPreimageVec`,
  `Papers.arxiv_1901_06004.psiRepairedFunc`, `Papers.arxiv_1901_06004.psiRepairedVec`,
  `Papers.arxiv_1901_06004.psiRepairedOddVec`: the repaired odd Bessel-potential kernel
  $y (1 + y^2)^{-(s + 3)/2}$ and its angular Fourier transform $\tilde{\psi}_s$.
* `Papers.arxiv_1901_06004.dense_span_diagRepOdd_psiRepaired`: the $D$-orbit of
  $\tilde{\psi}_s$ spans a dense subspace of $H_{\mathrm{Re}(s)}^-$ for $0 < \mathrm{Re}(s) < 1$.

## Source correspondence

* `main.tex`, Section 5, Lemma 5.3 (lines 299--348): `dense_span_diagRepEven_phi`.
* `main.tex`, Section 5, repaired Lemma 5.4 (Eq. (5.4), lines 350--360, 384):
  `psiRepairedPreimageFun`, `psiRepairedPreimageVec`,
  `piCompRep_weylElement_psiRepairedPreimageVec`, `psiRepairedFunc`,
  `psiRepairedFunc_eq_mul_phiFunc`, `memLp_psiRepairedFunc`, `psiRepairedVec`,
  `psiRepairedOddVec`, `re_psiRepairedFunc_ofReal`, `im_inner_psiRepairedVec_diagRep_eq_zero`,
  `im_inner_psiRepairedOddVec_diagRepOdd_eq_zero`, `dense_span_diagRepOdd_psiRepaired`.

## Formalization notes

* Repairs the exponent in Lemma 5.4 (Eq. (5.4), `arXiv:1901.06004v1`, line 354) from
  $-(s + 1)/2$ to $-(s + 3)/2$: for $0 < \mathrm{Re}(s) < 1$, the integrand
  $y (1 + y^2)^{-(s + 1)/2}$ does not lie in $L^1(\mathbb{R})$ or $V_{\mathrm{Re}(s)}$ and is not a
  $-1$-eigenvector of $\pi_s(p)$, whereas $y (1 + y^2)^{-(s + 3)/2}$ belongs to
  $L^1(\mathbb{R}) \cap V_{\mathrm{Re}(s)}$, satisfies $\pi_s(p) g = -g$ for real $s$, and has
  angular Fourier transform $\tilde{\psi}_s(x) = -\frac{i x}{s + 1} \phi_s(x) \in
  H_{\mathrm{Re}(s)}^-$ with dense $D$-orbit span. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal InnerProductSpace Real Topology ComplexConjugate

namespace Papers.arxiv_1901_06004

/-! ### 1. Gamma--Laplace--Gaussian Density Core and Cyclic $D$-Orbit in $H_{\mathrm{Re}(s)}^+$ -/

private lemma integrable_abs_rpow_mul_exp_neg_half_sq {p : ℝ} (hp : -1 < p) :
    Integrable (fun x : ℝ ↦ |x| ^ p * Real.exp (-x ^ 2 / 2)) volume := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ p * Real.exp (-x ^ 2 / 2)) (Ioi 0) volume := by
    have hg : IntegrableOn (fun u : ℝ ↦ u ^ ((p + 1) / 2 - 1) * Real.exp (-(2⁻¹ * u)))
        (Ioi 0) volume :=
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (p + 1) / 2)
        (by linarith) (by positivity : (0 : ℝ) < 2⁻¹)
    have hcomp : Integrable
        (fun x : ℝ ↦ (2⁻¹ : ℝ) * ((|2| * x ^ ((2 : ℝ) - 1)) •
          ((x ^ (2 : ℝ)) ^ ((p + 1) / 2 - 1) * Real.exp (-(2⁻¹ * x ^ (2 : ℝ))))))
        (volume.restrict (Ioi 0)) :=
      ((integrableOn_Ioi_comp_rpow_iff
        (fun u : ℝ ↦ u ^ ((p + 1) / 2 - 1) * Real.exp (-(2⁻¹ * u))) two_ne_zero).mpr hg).const_mul
        (2⁻¹ : ℝ)
    refine IntegrableOn.congr_fun hcomp (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos two_pos, smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_mul hx.le, Real.rpow_two]
    have hpow : x * x ^ (2 * ((p + 1) / 2 - 1)) = x ^ p := by
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx]
      congr 1; ring
    have hexp : Real.exp (-(2⁻¹ * x ^ 2)) = Real.exp (-x ^ 2 / 2) := by
      congr 1; ring
    rw [hexp]
    calc
      2⁻¹ * (2 * x * (x ^ (2 * ((p + 1) / 2 - 1)) * Real.exp (-x ^ 2 / 2))) =
        (x * x ^ (2 * ((p + 1) / 2 - 1))) * Real.exp (-x ^ 2 / 2) := by ring
      _ = x ^ p * Real.exp (-x ^ 2 / 2) := by rw [hpow]
  have hIoi_abs : IntegrableOn (fun x : ℝ ↦ |x| ^ p * Real.exp (-x ^ 2 / 2)) (Ioi 0) volume :=
    hIoi.congr_fun (fun x (hx : 0 < x) ↦ by rw [abs_of_pos hx]) measurableSet_Ioi
  have hIic_abs : IntegrableOn (fun x : ℝ ↦ |x| ^ p * Real.exp (-x ^ 2 / 2)) (Iic 0) volume := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi 0 = Iio 0 := by ext x; simp
    have hIio : IntegrableOn (fun x : ℝ ↦ |x| ^ p * Real.exp (-x ^ 2 / 2)) (Iio 0) volume := by
      have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (f := fun x : ℝ ↦ |x| ^ p * Real.exp (-x ^ 2 / 2)) (s := Ioi 0)
      rw [hpre] at hcomp
      exact (hcomp.mpr hIoi_abs).congr_fun (fun x _ ↦ by simp [abs_neg]) measurableSet_Iio
    have hu : Iic (0 : ℝ) = {0} ∪ Iio 0 := by
      ext x; simp only [mem_Iic, mem_union, mem_singleton_iff, mem_Iio]
      exact ⟨fun h ↦ h.lt_or_eq.symm, fun h ↦ h.elim (fun h0 ↦ h0.le) le_of_lt⟩
    rw [hu, integrableOn_union]
    exact ⟨integrableOn_singleton (hx := by simp), hIio⟩
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hIic_abs, hIoi_abs⟩

private lemma integrable_rpow_gaussian_sq_weight {σ : ℝ} (hσ1 : σ < 1) (k : ℕ) {u : ℝ}
    (hu : 0 < u) :
    Integrable (fun x : ℝ ↦ (|x| ^ k * Real.exp (-x ^ 2 / (4 * u))) ^ 2 * |x| ^ (-σ)) volume := by
  let c : ℝ := Real.sqrt u
  have hc : 0 < c := Real.sqrt_pos.mpr hu
  have hc_sq : c ^ 2 = u := Real.sq_sqrt hu.le
  have hbase := integrable_abs_rpow_mul_exp_neg_half_sq (p := (2 * k : ℝ) - σ) (by linarith)
  have hcomp := hbase.comp_mul_left' (inv_ne_zero hc.ne')
  have hne0 : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
  refine (hcomp.const_mul (c ^ ((2 * k : ℝ) - σ))).congr ?_
  filter_upwards [hne0] with x hx0
  have hx_pos : 0 < |x| := abs_pos.mpr hx0
  have hnorm : (|x| ^ k * Real.exp (-x ^ 2 / (4 * u))) ^ 2 =
      |x| ^ (2 * k : ℝ) * Real.exp (-x ^ 2 / (2 * u)) := by
    rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul, ← Real.rpow_natCast |x| (k * 2)]
    congr 2 <;> (push_cast; ring)
  have hscale : c ^ ((2 * k : ℝ) - σ) *
      (|c⁻¹ * x| ^ ((2 * k : ℝ) - σ) * Real.exp (-(c⁻¹ * x) ^ 2 / 2)) =
      |x| ^ ((2 * k : ℝ) - σ) * Real.exp (-x ^ 2 / (2 * u)) := by
    rw [abs_mul, abs_inv, abs_of_pos hc,
      Real.mul_rpow (inv_nonneg.mpr hc.le) (abs_nonneg x),
      Real.inv_rpow hc.le, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hc _).ne', one_mul]
    congr 2
    rw [mul_pow, inv_pow, hc_sq]
    field_simp [hu.ne']
  rw [hnorm, hscale, mul_right_comm, ← Real.rpow_add hx_pos, sub_eq_add_neg]

private lemma memLp_real_rpow_gaussian_measureH {σ : ℝ} (hσ1 : σ < 1) (k : ℕ) {u : ℝ}
    (hu : 0 < u) :
    MemLp (fun x : ℝ ↦ |x| ^ k * Real.exp (-x ^ 2 / (4 * u))) 2 (measureH σ) := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ |x| ^ k * Real.exp (-x ^ 2 / (4 * u))) (measureH σ) :=
    (by fun_prop : Continuous fun x : ℝ ↦
      |x| ^ k * Real.exp (-x ^ 2 / (4 * u))).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas, integrable_measureH_iff]
  refine (integrable_rpow_gaussian_sq_weight hσ1 k hu).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, sq_abs, smul_eq_mul, mul_comm]

private lemma memLp_complex_rpow_gaussian_measureH {σ : ℝ} (hσ1 : σ < 1) (k : ℕ) {u : ℝ}
    (hu : 0 < u) :
    MemLp (fun x : ℝ ↦ ((x ^ k * Real.exp (-x ^ 2 / (4 * u)) : ℝ) : ℂ)) 2 (measureH σ) := by
  rw [memLp_two_measureH_iff]
  refine ⟨(by fun_prop : Continuous fun x : ℝ ↦
    ((x ^ k * Real.exp (-x ^ 2 / (4 * u)) : ℝ) : ℂ)).aestronglyMeasurable, ?_⟩
  refine (integrable_rpow_gaussian_sq_weight hσ1 k hu).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, ← abs_pow, sq_abs]

private lemma exists_rpow_gaussian_inner_bound {σ : ℝ} (hσ1 : σ < 1) (k : ℕ)
    (v : weightedL2H σ) :
    ∃ C ≥ 0, ∀ u > 0,
      ∫ x : ℝ, |x| ^ k * ‖v x‖ * Real.exp (-x ^ 2 / (4 * u)) * |x| ^ (-σ) ≤
        C * u ^ ((2 * (k : ℝ) + 1 - σ) / 4) := by
  let C₀ : ℝ := ∫ y : ℝ, |y| ^ ((2 * k : ℝ) - σ) * Real.exp (-y ^ 2 / 2)
  have hC₀_nonneg : 0 ≤ C₀ :=
    integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg y) _) (Real.exp_nonneg _)
  let vAbs : Lp ℝ 2 (measureH σ) := (Lp.memLp v).norm.toLp (fun x : ℝ ↦ ‖v x‖)
  have hvAbs_norm : ‖vAbs‖ = ‖v‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.memLp v).norm.coeFn_toLp,
      eLpNorm_norm]
    exact Lp.aestronglyMeasurable v
  refine ⟨‖v‖ * Real.sqrt C₀, by positivity, fun u hu ↦ ?_⟩
  let gMem := memLp_real_rpow_gaussian_measureH hσ1 k hu
  let g : Lp ℝ 2 (measureH σ) := gMem.toLp (fun x : ℝ ↦ |x| ^ k * Real.exp (-x ^ 2 / (4 * u)))
  have hcs : inner ℝ vAbs g ≤ ‖v‖ * ‖g‖ := by
    rw [← hvAbs_norm]
    exact real_inner_le_norm vAbs g
  have hinner_eq : inner ℝ vAbs g =
      ∫ x : ℝ, |x| ^ k * ‖v x‖ * Real.exp (-x ^ 2 / (4 * u)) * |x| ^ (-σ) := by
    rw [L2.inner_def, integral_measureH]
    refine integral_congr_ae ?_
    filter_upwards [(ae_eq_measureH_iff).mp (Lp.memLp v).norm.coeFn_toLp,
      (ae_eq_measureH_iff).mp gMem.coeFn_toLp] with x hxv hxg
    rw [hxv, hxg, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    ring
  have hg_sq : ‖g‖ ^ 2 = C₀ * u ^ ((2 * (k : ℝ) + 1 - σ) / 2) := by
    have hre : ‖g‖ ^ 2 = inner ℝ g g := by rw [real_inner_self_eq_norm_sq]
    rw [hre, L2.inner_def, integral_measureH]
    have hne0 : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
    have hae : (fun x : ℝ ↦ (|x| ^ (-σ)) • inner ℝ (g x) (g x)) =ᵐ[volume]
        fun x : ℝ ↦ |x| ^ ((2 * k : ℝ) - σ) * Real.exp (-x ^ 2 / (2 * u)) := by
      filter_upwards [(ae_eq_measureH_iff).mp gMem.coeFn_toLp, hne0] with x hxg hx0
      have hx_pos : 0 < |x| := abs_pos.mpr hx0
      rw [hxg, RCLike.inner_apply, conj_trivial, smul_eq_mul, ← sq, mul_pow, ← pow_mul,
        ← Real.exp_nat_mul, ← Real.rpow_natCast |x| (k * 2), mul_left_comm, ← mul_assoc,
        ← Real.rpow_add hx_pos]
      congr 2 <;> (push_cast; ring)
    rw [integral_congr_ae hae]
    let c : ℝ := Real.sqrt u
    have hc : 0 < c := Real.sqrt_pos.mpr hu
    have hc_sq : c ^ 2 = u := Real.sq_sqrt hu.le
    have hsub : (fun x : ℝ ↦ |x| ^ ((2 * k : ℝ) - σ) * Real.exp (-x ^ 2 / (2 * u))) =
        fun x : ℝ ↦ (c ^ ((2 * k : ℝ) - σ)) *
          (|c⁻¹ * x| ^ ((2 * k : ℝ) - σ) * Real.exp (-(c⁻¹ * x) ^ 2 / 2)) := by
      ext x
      rw [abs_mul, abs_inv, abs_of_pos hc,
        Real.mul_rpow (inv_nonneg.mpr hc.le) (abs_nonneg x),
        Real.inv_rpow hc.le, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hc _).ne', one_mul]
      congr 2
      rw [mul_pow, inv_pow, hc_sq]
      field_simp [hu.ne']
    rw [hsub, integral_const_mul,
      Measure.integral_comp_mul_left
        (g := fun y : ℝ ↦ |y| ^ ((2 * k : ℝ) - σ) * Real.exp (-y ^ 2 / 2)) c⁻¹]
    simp only [inv_inv, abs_of_pos hc, smul_eq_mul]
    have hc_pow : c ^ ((2 * k : ℝ) - σ) * c = u ^ ((2 * (k : ℝ) + 1 - σ) / 2) := by
      nth_rw 2 [← Real.rpow_one c]
      rw [← Real.rpow_add hc]
      dsimp only [c]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le]
      congr 1; ring
    calc
      c ^ ((2 * k : ℝ) - σ) * (c * C₀) = (c ^ ((2 * k : ℝ) - σ) * c) * C₀ := by ring
      _ = C₀ * u ^ ((2 * (k : ℝ) + 1 - σ) / 2) := by rw [hc_pow, mul_comm]
  have hg_norm : ‖g‖ = Real.sqrt C₀ * u ^ ((2 * (k : ℝ) + 1 - σ) / 4) := by
    have hsqrt := congrArg Real.sqrt hg_sq
    rw [Real.sqrt_sq (norm_nonneg g), Real.sqrt_mul hC₀_nonneg,
      Real.sqrt_eq_rpow (u ^ ((2 * (k : ℝ) + 1 - σ) / 2)), ← Real.rpow_mul hu.le] at hsqrt
    convert hsqrt using 3
    ring
  rw [← hinner_eq]
  calc
    inner ℝ vAbs g ≤ ‖v‖ * ‖g‖ := hcs
    _ = (‖v‖ * Real.sqrt C₀) * u ^ ((2 * (k : ℝ) + 1 - σ) / 4) := by rw [hg_norm]; ring

private lemma eq_zero_of_forall_pos_integral_phiFunc_mul_eq_zero {s : ℂ} (hs0 : 0 < s.re)
    (hs1 : s.re < 1) (k : ℕ) (v : weightedL2H s.re)
    (hw_even : ∀ᵐ x : ℝ,
      ((-x : ℝ) : ℂ) ^ k * conj (v (-x)) * ((|-x| ^ (-s.re) : ℝ) : ℂ) =
        (x : ℂ) ^ k * conj (v x) * ((|x| ^ (-s.re) : ℝ) : ℂ))
    (horth : ∀ a > 0,
      ∫ x : ℝ, phiFunc s (x * a) * ((x : ℂ) ^ k * conj (v x) * ((|x| ^ (-s.re) : ℝ) : ℂ)) = 0) :
    v = 0 := by
  let w : ℝ → ℂ := fun x ↦ (x : ℂ) ^ k * conj (v x) * ((|x| ^ (-s.re) : ℝ) : ℂ)
  let ν₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  obtain ⟨C, _, hC_bound⟩ := exists_rpow_gaussian_inner_bound hs1 k v
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hw_gauss_int : ∀ u > 0,
      Integrable (fun x : ℝ ↦ w x * (Real.exp (-x ^ 2 / (4 * u)) : ℂ)) volume := by
    intro u hu
    have hmem := memLp_complex_rpow_gaussian_measureH hs1 k hu
    let gC : weightedL2H s.re := hmem.toLp _
    have hint := integrable_inner_mul_rpow_of_weightedL2H s.re v gC
    refine hint.congr ?_
    filter_upwards [ae_eq_measureH_iff.mp hmem.coeFn_toLp] with x hxg
    dsimp only [w]
    rw [hxg, RCLike.inner_apply]
    push_cast
    ring
  have hFubini : ∀ l > 0,
      IntegrableOn (fun u : ℝ ↦
        ((u : ℂ) ^ (s / 2 - 1) * ∫ x : ℝ, w x * (Real.exp (-x ^ 2 / (4 * u)) : ℂ)) *
          (Real.exp (-l * u) : ℂ)) (Ioi 0) volume ∧
      ∫ u in Ioi (0 : ℝ),
        ((u : ℂ) ^ (s / 2 - 1) * ∫ x : ℝ, w x * (Real.exp (-x ^ 2 / (4 * u)) : ℂ)) *
          (Real.exp (-l * u) : ℂ) = 0 := by
    intro l hl
    let Φ : ℝ → ℝ → ℂ := fun u x ↦
      w x * ((u : ℂ) ^ (s / 2 - 1) * (Real.exp (-l * u) : ℂ) * (Real.exp (-x ^ 2 / (4 * u)) : ℂ))
    have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ) (ν₀.prod volume) := by
      have hw_meas : AEStronglyMeasurable w volume := by
        refine ((hw_gauss_int 1 one_pos).aestronglyMeasurable.mul
          (Measurable.aestronglyMeasurable (by fun_prop : Measurable fun x : ℝ ↦
            (Real.exp (x ^ 2 / 4) : ℂ)))).congr ?_
        filter_upwards with x
        rw [Pi.mul_apply, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
        have hexp : -x ^ 2 / (4 * 1) + x ^ 2 / 4 = 0 := by ring
        rw [hexp]; simp
      have hprod_eq : ν₀.prod volume =
          ((volume : Measure ℝ).prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
        rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
        simp only [Measure.restrict_univ]
      rw [hprod_eq]
      refine AEStronglyMeasurable.mul (hw_meas.comp_snd.mono_measure Measure.restrict_le_self) ?_
      refine ContinuousOn.aestronglyMeasurable (fun p hp ↦ ?_)
        (measurableSet_Ioi.prod MeasurableSet.univ)
      have hu_pos : 0 < p.1 := hp.1
      have hslit : (p.1 : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hu_pos
      refine ContinuousWithinAt.mul (ContinuousWithinAt.mul ?_
        (Continuous.continuousWithinAt (by fun_prop)))
        ((Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt.comp
          ?_).continuousWithinAt
      · exact ((continuousAt_cpow_const hslit).comp (f := fun q : ℝ × ℝ ↦ (q.1 : ℂ))
          (Complex.continuous_ofReal.comp continuous_fst).continuousAt).continuousWithinAt
      · exact (continuousAt_snd.pow 2).neg.div (continuousAt_const.mul continuousAt_fst)
          (mul_ne_zero (by norm_num) hu_pos.ne')
    have hΦ_int : Integrable (Function.uncurry Φ) (ν₀.prod volume) := by
      rw [integrable_prod_iff hΦ_meas]
      constructor
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        dsimp only [Function.uncurry]
        have hpull : Φ u = fun x : ℝ ↦
            ((u : ℂ) ^ (s / 2 - 1) * (Real.exp (-l * u) : ℂ)) *
              (w x * (Real.exp (-x ^ 2 / (4 * u)) : ℂ)) := by
          ext x; dsimp only [Φ]; ring
        rw [hpull]
        exact (hw_gauss_int u hu).const_mul _
      · have hdom_u := (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
          (a := (s.re + 2 * (k : ℝ) + 1) / 4) (by linarith) hl).const_mul C
        have hm_u : AEStronglyMeasurable (fun u : ℝ ↦ ∫ x : ℝ, ‖Φ u x‖) ν₀ :=
          hΦ_meas.norm.integral_prod_right'
        refine hdom_u.mono' hm_u ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        dsimp only [Function.uncurry]
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hpull : (fun x : ℝ ↦ ‖Φ u x‖) = fun x : ℝ ↦
            (u ^ (s.re / 2 - 1) * Real.exp (-l * u)) *
              (|x| ^ k * ‖v x‖ * Real.exp (-x ^ 2 / (4 * u)) * |x| ^ (-s.re)) := by
          ext x; dsimp only [Φ, w]
          have hre : (s / 2 - 1).re = s.re / 2 - 1 := by simp
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
            Real.norm_eq_abs, RCLike.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
            Complex.norm_cpow_eq_rpow_re_of_pos hu, hre, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)]
          ring
        rw [hpull, integral_const_mul]
        calc
          (u ^ (s.re / 2 - 1) * Real.exp (-l * u)) *
              ∫ x : ℝ, |x| ^ k * ‖v x‖ * Real.exp (-x ^ 2 / (4 * u)) * |x| ^ (-s.re)
            ≤ (u ^ (s.re / 2 - 1) * Real.exp (-l * u)) *
                (C * u ^ ((2 * (k : ℝ) + 1 - s.re) / 4)) :=
              mul_le_mul_of_nonneg_left (hC_bound u hu) (by positivity)
          _ = C * (u ^ ((s.re + 2 * (k : ℝ) + 1) / 4 - 1) * Real.exp (-(l * u))) := by
              have hupow : u ^ (s.re / 2 - 1) * u ^ ((2 * (k : ℝ) + 1 - s.re) / 4) =
                  u ^ ((s.re + 2 * (k : ℝ) + 1) / 4 - 1) := by
                rw [← Real.rpow_add hu]; congr 1; ring
              calc
                u ^ (s.re / 2 - 1) * Real.exp (-l * u) * (C * u ^ ((2 * (k : ℝ) + 1 - s.re) / 4))
                  = C * ((u ^ (s.re / 2 - 1) * u ^ ((2 * (k : ℝ) + 1 - s.re) / 4)) *
                      Real.exp (-l * u)) := by ring
                _ = _ := by rw [hupow, neg_mul]
    have hinner_u : ∀ u > 0,
        ∫ x : ℝ, Φ u x =
          ((u : ℂ) ^ (s / 2 - 1) * ∫ x : ℝ, w x * (Real.exp (-x ^ 2 / (4 * u)) : ℂ)) *
            (Real.exp (-l * u) : ℂ) := by
      intro u _
      have hpull : (fun x : ℝ ↦ Φ u x) = fun x : ℝ ↦
          ((u : ℂ) ^ (s / 2 - 1) * (Real.exp (-l * u) : ℂ)) *
            (w x * (Real.exp (-x ^ 2 / (4 * u)) : ℂ)) := by
        ext x; dsimp only [Φ]; ring
      rw [hpull, integral_const_mul]
      ring
    have hcongr_u : (fun u : ℝ ↦ ∫ x : ℝ, Φ u x) =ᵐ[ν₀] fun u : ℝ ↦
        ((u : ℂ) ^ (s / 2 - 1) * ∫ x : ℝ, w x * (Real.exp (-x ^ 2 / (4 * u)) : ℂ)) *
          (Real.exp (-l * u) : ℂ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hinner_u u hu
    have hinner_x : ∀ x : ℝ,
        ∫ u, Φ u x ∂ν₀ =
          (Complex.Gamma ((1 + s) / 2) / (Real.sqrt Real.pi : ℂ) *
            ((l : ℂ) ^ (-(s / 2)))) *
            (phiFunc s (x * Real.sqrt l) * w x) := by
      intro x
      let a : ℝ := Real.sqrt l
      have ha : 0 < a := Real.sqrt_pos.mpr hl
      have ha_sq : a ^ 2 = l := Real.sq_sqrt hl.le
      have hΓ_ne : Complex.Gamma ((1 + s) / 2) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by
          simp only [add_div, Complex.add_re, Complex.div_ofNat_re, Complex.one_re]; linarith)
      have hpi_ne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hl_ne : ((l : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
      let G : ℝ → ℂ := fun ξ ↦
        (ξ : ℂ) ^ (s / 2 - 1) * Complex.exp (-ξ) *
          Complex.exp (-(((x * a) ^ 2 : ℝ) : ℂ) / (4 * ξ))
      have hcov : ∫ ξ in Ioi (0 : ℝ), G ξ = (l : ℂ) * ∫ u in Ioi (0 : ℝ), G (l * u) := by
        have h := (integral_comp_mul_left_Ioi' G 0 hl).symm
        simpa only [mul_zero, Complex.real_smul, integral_const_mul] using h
      have hG_eq : ∫ u in Ioi (0 : ℝ), (l : ℂ) * G (l * u) =
          (l : ℂ) ^ (s / 2) *
            ∫ u in Ioi (0 : ℝ),
              (u : ℂ) ^ (s / 2 - 1) * (Real.exp (-l * u) : ℂ) *
                (Real.exp (-x ^ 2 / (4 * u)) : ℂ) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
        dsimp only [G]
        have hpow : (l : ℂ) * ((l * u : ℝ) : ℂ) ^ (s / 2 - 1) =
            (l : ℂ) ^ (s / 2) * (u : ℂ) ^ (s / 2 - 1) := by
          rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hl.le hu.le, ← mul_assoc]
          congr 1
          nth_rw 1 [← Complex.cpow_one (l : ℂ)]
          rw [← Complex.cpow_add _ _ hl_ne]
          congr 1; ring
        have hexp : Complex.exp (-((l * u : ℝ) : ℂ)) *
            Complex.exp (-(((x * a) ^ 2 : ℝ) : ℂ) / (4 * ((l * u : ℝ) : ℂ))) =
            (Real.exp (-l * u) : ℂ) * (Real.exp (-x ^ 2 / (4 * u)) : ℂ) := by
          have he1 : Complex.exp (-((l * u : ℝ) : ℂ)) = (Real.exp (-l * u) : ℂ) := by
            rw [Complex.ofReal_exp]; congr 1; push_cast; ring
          have he2 : Complex.exp (-(((x * a) ^ 2 : ℝ) : ℂ) / (4 * ((l * u : ℝ) : ℂ))) =
              (Real.exp (-x ^ 2 / (4 * u)) : ℂ) := by
            rw [Complex.ofReal_exp]; congr 1
            have hxa : (x * a) ^ 2 = x ^ 2 * l := by rw [mul_pow, ha_sq]
            rw [hxa]; push_cast
            field_simp [hl_ne, Complex.ofReal_ne_zero.mpr hu.ne']
          rw [he1, he2]
        calc
          (l : ℂ) * (((l * u : ℝ) : ℂ) ^ (s / 2 - 1) * Complex.exp (-((l * u : ℝ) : ℂ)) *
              Complex.exp (-(((x * a) ^ 2 : ℝ) : ℂ) / (4 * ((l * u : ℝ) : ℂ))))
            = ((l : ℂ) * ((l * u : ℝ) : ℂ) ^ (s / 2 - 1)) *
                (Complex.exp (-((l * u : ℝ) : ℂ)) *
                  Complex.exp (-(((x * a) ^ 2 : ℝ) : ℂ) / (4 * ((l * u : ℝ) : ℂ)))) := by ring
          _ = (l : ℂ) ^ (s / 2) *
                ((u : ℂ) ^ (s / 2 - 1) * (Real.exp (-l * u) : ℂ) *
                  (Real.exp (-x ^ 2 / (4 * u)) : ℂ)) := by rw [hpow, hexp]; ring
      have hphi_xa : phiFunc s (x * a) =
          ((Real.sqrt Real.pi : ℂ) / Complex.Gamma ((1 + s) / 2) * (l : ℂ) ^ (s / 2)) *
            ∫ u in Ioi (0 : ℝ),
              (u : ℂ) ^ (s / 2 - 1) * (Real.exp (-l * u) : ℂ) *
                (Real.exp (-x ^ 2 / (4 * u)) : ℂ) := by
        rw [phiFunc_eq_gamma_integral hs0 (x * a)]
        change (Real.sqrt Real.pi : ℂ) / Complex.Gamma ((1 + s) / 2) *
            ∫ ξ in Ioi (0 : ℝ), G ξ = _
        rw [hcov, ← integral_const_mul, hG_eq, ← mul_assoc]
      have hpull_u : ∫ u, Φ u x ∂ν₀ =
          w x * ∫ u in Ioi (0 : ℝ),
            (u : ℂ) ^ (s / 2 - 1) * (Real.exp (-l * u) : ℂ) *
              (Real.exp (-x ^ 2 / (4 * u)) : ℂ) := by
        have hdef : (fun u : ℝ ↦ Φ u x) = fun u : ℝ ↦
            w x * ((u : ℂ) ^ (s / 2 - 1) * (Real.exp (-l * u) : ℂ) *
              (Real.exp (-x ^ 2 / (4 * u)) : ℂ)) := rfl
        rw [hdef, integral_const_mul]
      rw [hpull_u, hphi_xa]
      have hl_inv : (l : ℂ) ^ (-(s / 2)) * (l : ℂ) ^ (s / 2) = 1 := by
        rw [← Complex.cpow_add _ _ hl_ne, neg_add_cancel, Complex.cpow_zero]
      have hcancel :
          (Complex.Gamma ((1 + s) / 2) / (Real.sqrt Real.pi : ℂ) * (l : ℂ) ^ (-(s / 2))) *
            ((Real.sqrt Real.pi : ℂ) / Complex.Gamma ((1 + s) / 2) * (l : ℂ) ^ (s / 2)) = 1 := by
        calc
          (Complex.Gamma ((1 + s) / 2) / (Real.sqrt Real.pi : ℂ) * (l : ℂ) ^ (-(s / 2))) *
              ((Real.sqrt Real.pi : ℂ) / Complex.Gamma ((1 + s) / 2) * (l : ℂ) ^ (s / 2))
            = (Complex.Gamma ((1 + s) / 2) / (Real.sqrt Real.pi : ℂ) *
                ((Real.sqrt Real.pi : ℂ) / Complex.Gamma ((1 + s) / 2))) *
                ((l : ℂ) ^ (-(s / 2)) * (l : ℂ) ^ (s / 2)) := by ring
          _ = 1 * 1 := by rw [div_mul_div_cancel₀ hpi_ne, div_self hΓ_ne, hl_inv]
          _ = 1 := mul_one 1
      let I₀ : ℂ := ∫ u in Ioi (0 : ℝ),
        (u : ℂ) ^ (s / 2 - 1) * (Real.exp (-l * u) : ℂ) * (Real.exp (-x ^ 2 / (4 * u)) : ℂ)
      change w x * I₀ =
        (Complex.Gamma ((1 + s) / 2) / (Real.sqrt Real.pi : ℂ) * (l : ℂ) ^ (-(s / 2))) *
          (((Real.sqrt Real.pi : ℂ) / Complex.Gamma ((1 + s) / 2) * (l : ℂ) ^ (s / 2)) * I₀ * w x)
      calc
        w x * I₀ = 1 * I₀ * w x := by ring
        _ = ((Complex.Gamma ((1 + s) / 2) / (Real.sqrt Real.pi : ℂ) * (l : ℂ) ^ (-(s / 2))) *
              ((Real.sqrt Real.pi : ℂ) / Complex.Gamma ((1 + s) / 2) * (l : ℂ) ^ (s / 2))) *
              I₀ * w x := by rw [hcancel]
        _ = _ := by ring
    refine ⟨hΦ_int.integral_prod_left.congr hcongr_u, ?_⟩
    change ∫ u, ((u : ℂ) ^ (s / 2 - 1) * ∫ x : ℝ, w x * (Real.exp (-x ^ 2 / (4 * u)) : ℂ)) *
      (Real.exp (-l * u) : ℂ) ∂ν₀ = 0
    rw [← integral_congr_ae hcongr_u, integral_integral_swap hΦ_int]
    simp_rw [hinner_x]
    rw [integral_const_mul, horth (Real.sqrt l) (Real.sqrt_pos.mpr hl), mul_zero]
  have hlap_zero : (fun u : ℝ ↦
      (u : ℂ) ^ (s / 2 - 1) * ∫ x : ℝ, w x * (Real.exp (-x ^ 2 / (4 * u)) : ℂ)) =ᵐ[ν₀] 0 :=
    ae_eq_zero_of_laplace_eq_zero_Ioi (fun l hl ↦ (hFubini l hl).1) <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
      exact (hFubini l hl).2
  have hgauss_zero : ∀ᵐ u ∂ν₀, ∫ x : ℝ, w x * (Real.exp (-x ^ 2 / (4 * u)) : ℂ) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hlap_zero] with u (hu : 0 < u) hu0
    have hupow_ne : (u : ℂ) ^ (s / 2 - 1) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))
    exact (mul_eq_zero.mp hu0).resolve_left hupow_ne
  have hw_zero : w =ᵐ[volume] 0 :=
    ae_eq_zero_of_even_gaussian_integral_eq_zero hw_even hw_gauss_int hgauss_zero
  apply Lp.ext
  rw [ae_eq_measureH_iff]
  have hne0 : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hw_zero, hne0, ae_eq_measureH_iff.mp (Lp.coeFn_zero ℂ 2 (measureH s.re))]
    with x hwx hx0 hxzero
  dsimp only [w] at hwx
  have hxk_ne : (x : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hx0)
  have hrpow_ne : ((|x| ^ (-s.re) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hx0) (-s.re)).ne'
  have hconj0 : conj (v x) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hwx).resolve_right hrpow_ne)).resolve_left hxk_ne
  rw [hxzero]
  simpa using congrArg conj hconj0

/-- **Cyclic $D$-orbit density of $\phi_s$ in $H_{\mathrm{Re}(s)}^+$**: for
$0 < \mathrm{Re}(s) < 1$, the linear span of $\{R^+(\gamma)\phi_s : \gamma \in D\}$ is dense in
$H_{\mathrm{Re}(s)}^+$. -/
theorem dense_span_diagRepEven_phi {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Dense (Submodule.span ℂ
      (Set.range fun γ : diagonalSubgroup ↦ diagRepEven s γ (phiEvenVec hs0 hs1)) :
      Set (evenSubspace s.re)) := by
  let K : Submodule ℂ (evenSubspace s.re) :=
    Submodule.span ℂ (Set.range fun γ : diagonalSubgroup ↦ diagRepEven s γ (phiEvenVec hs0 hs1))
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  change (K.topologicalClosure : Set (evenSubspace s.re)) =
    ((⊤ : Submodule ℂ (evenSubspace s.re)) : Set (evenSubspace s.re))
  rw [SetLike.coe_set_eq, Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  have horth_all : ∀ γ : diagonalSubgroup,
      inner ℂ (diagRep s γ (phiVec hs0 hs1)) (v : weightedL2H s.re) = 0 := by
    intro γ
    have hmem : diagRepEven s γ (phiEvenVec hs0 hs1) ∈ K :=
      Submodule.subset_span ⟨γ, rfl⟩
    have h0 := K.inner_right_of_mem_orthogonal (𝕜 := ℂ) hmem hv
    simpa [coe_diagRepEven_apply, coe_phiEvenVec] using h0
  have horth_a : ∀ a > 0,
      ∫ x : ℝ, phiFunc s (x * a) *
        ((x : ℂ) ^ (0 : ℕ) * conj ((v : weightedL2H s.re) x) * ((|x| ^ (-s.re) : ℝ) : ℂ)) = 0 := by
    intro a ha
    let ua : ℝˣ := Units.mk0 a ha.ne'
    let γ : diagonalSubgroup := ⟨gammaMatrix ua 1, gammaMatrix_mem_diagonalSubgroup ua 1⟩
    have h0 := congrArg conj (horth_all γ)
    rw [map_zero, inner_weightedL2H_eq_integral, ← integral_conj] at h0
    have hqr := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ha.ne'
    have ha_ne : ((a : ℝ) : ℂ) ^ ((1 - s) / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr ha.ne'))
    have hcongr : (fun x : ℝ ↦
        conj (inner ℂ ((diagRep s γ (phiVec hs0 hs1)) x) ((v : weightedL2H s.re) x) *
          ((|x| ^ (-s.re) : ℝ) : ℂ))) =ᵐ[volume]
        fun x : ℝ ↦ ((a : ℂ) ^ ((1 - s) / 2)) *
          (phiFunc s (x * a) *
            ((x : ℂ) ^ (0 : ℕ) * conj ((v : weightedL2H s.re) x) * ((|x| ^ (-s.re) : ℝ) : ℂ))) := by
      filter_upwards [coeFn_diagRep_gammaMatrix s ua 1 (phiVec hs0 hs1),
        hqr.ae_eq_comp (coeFn_phiVec hs0 hs1)] with x hx1 hx2
      simp only [Function.comp_apply, smul_eq_mul] at hx2
      have harg : a * x = (1 : ℝˣ).val⁻¹ * x * ua.val := by simp [ua, mul_comm]
      rw [harg] at hx2
      change conj (inner ℂ ((diagRep s ⟨gammaMatrix ua 1, gammaMatrix_mem_diagonalSubgroup ua 1⟩
        (phiVec hs0 hs1)) x) ((v : weightedL2H s.re) x) * ((|x| ^ (-s.re) : ℝ) : ℂ)) = _
      rw [hx1, hx2, RCLike.inner_apply, map_mul, map_mul, starRingEnd_self_apply]
      simp only [ua, Units.val_mk0, abs_of_pos ha, Units.val_one, inv_one, one_mul, abs_one,
        Complex.ofReal_one, Complex.one_cpow, mul_one, pow_zero, Complex.conj_ofReal]
      ring
    rw [integral_congr_ae hcongr, integral_const_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left ha_ne
  have hv_even : ∀ᵐ x : ℝ,
      ((-x : ℝ) : ℂ) ^ (0 : ℕ) * conj ((v : weightedL2H s.re) (-x)) *
        ((|-x| ^ (-s.re) : ℝ) : ℂ) =
      (x : ℂ) ^ (0 : ℕ) * conj ((v : weightedL2H s.re) x) * ((|x| ^ (-s.re) : ℝ) : ℂ) := by
    filter_upwards [(mem_evenSubspace_iff_ae s.re v).mp v.2] with x hx
    simp [hx, abs_neg]
  have hv0 := eq_zero_of_forall_pos_integral_phiFunc_mul_eq_zero hs0 hs1 0
    (v : weightedL2H s.re) hv_even horth_a
  exact Subtype.ext hv0

/-! ### 2. Repaired Odd Bessel-Potential Kernel $\tilde{\psi}_s$ and Cyclic $D$-Orbit in
$H_{\mathrm{Re}(s)}^-$ -/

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
    simpa [mem_preimage, neg_div, one_div] using hx hxp
  have hneg : ∀ᵐ x : ℝ, x < 0 → -1 / x ∉ M := by
    have hpos_M : ∀ᵐ y : ℝ, 0 < y → y⁻¹ ∉ M := ae_imp_of_ae_restrict (h_inv_null M hM_meas hM_zero)
    have hpos_null : volume {y : ℝ | 0 < y ∧ y⁻¹ ∈ M} = 0 := by
      rw [ae_iff] at hpos_M; simpa [not_imp] using hpos_M
    have hpos_meas : MeasurableSet {y : ℝ | 0 < y ∧ y⁻¹ ∈ M} :=
      measurableSet_Ioi.inter (measurable_inv hM_meas)
    have hpre_eq : (Neg.neg : ℝ → ℝ) ⁻¹' {y : ℝ | 0 < y ∧ y⁻¹ ∈ M} =
        {x : ℝ | x < 0 ∧ -1 / x ∈ M} := by
      ext x; simp [inv_neg, neg_div, one_div]
    have hneg_null : volume {x : ℝ | x < 0 ∧ -1 / x ∈ M} = 0 := by
      rw [← hpre_eq, (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
        hpos_meas.nullMeasurableSet]
      exact hpos_null
    have hae_not : ∀ᵐ x : ℝ, ¬(x < 0 ∧ -1 / x ∈ M) := by rw [ae_iff]; simpa using hneg_null
    filter_upwards [hae_not] with x hx hxn hmem
    exact hx ⟨hxn, hmem⟩
  have hne0 : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hpos, hneg, hne0] with x h1 h2 hx0
  have hnotM : -1 / x ∉ M := by
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · exact h2 hlt
    · exact h1 hgt
  exact Classical.not_not.mp fun hnp ↦ hnotM (subset_toMeasurable _ _ hnp)

/-- The repaired odd Bessel-potential preimage function $y \mapsto y (1 + y^2)^{-(s + 3)/2}$ on
$\mathbb{R}$. -/
def psiRepairedPreimageFun (s : ℂ) (y : ℝ) : ℂ :=
  (y : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ) ^ (-(s + 3) / 2)

theorem psiRepairedPreimageFun_def (s : ℂ) (y : ℝ) :
    psiRepairedPreimageFun s y = (y : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ) ^ (-(s + 3) / 2) := rfl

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

theorem continuous_psiRepairedPreimageFun (s : ℂ) :
    Continuous (psiRepairedPreimageFun s) :=
  Complex.continuous_ofReal.mul (continuous_one_add_sq_cpow (-(s + 3) / 2))

private lemma norm_psiRepairedPreimageFun_le (s : ℂ) (y : ℝ) :
    ‖psiRepairedPreimageFun s y‖ ≤ (1 + y ^ 2) ^ (-(s.re + 2) / 2) := by
  rw [psiRepairedPreimageFun_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_one_add_sq_cpow]
  have habs_le : |y| ≤ (1 + y ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.abs_le_sqrt (by linarith [sq_nonneg y])
  calc
    |y| * (1 + y ^ 2) ^ (-(s + 3) / 2).re
      ≤ (1 + y ^ 2) ^ (1 / 2 : ℝ) * (1 + y ^ 2) ^ (-(s + 3) / 2).re :=
        mul_le_mul_of_nonneg_right habs_le (Real.rpow_nonneg (by positivity) _)
    _ = (1 + y ^ 2) ^ (-(s.re + 2) / 2) := by
        rw [← Real.rpow_add (by positivity : 0 < 1 + y ^ 2)]
        congr 1
        have hre : (-(s + 3) / 2).re = -(s.re + 3) / 2 := by simp [neg_div, add_div]
        rw [hre]; ring

/-- For $\mathrm{Re}(s) > 0$, `psiRepairedPreimageFun s` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_psiRepairedPreimageFun {s : ℂ} (hs0 : 0 < s.re) :
    Integrable (psiRepairedPreimageFun s) volume := by
  have hr : (Module.finrank ℝ ℝ : ℝ) < s.re + 2 := by simp; linarith
  have hdom := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) hr
  refine hdom.mono' (continuous_psiRepairedPreimageFun s).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, sq_abs]
  exact norm_psiRepairedPreimageFun_le s y

/-- For $\mathrm{Re}(s) > -1$, `psiRepairedPreimageFun s` belongs to unweighted $L^2(\mathbb{R})$.
-/
theorem memLp_psiRepairedPreimageFun_volume {s : ℂ} (hs : -1 < s.re) :
    MemLp (psiRepairedPreimageFun s) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_psiRepairedPreimageFun s).aestronglyMeasurable]
  have hr : (Module.finrank ℝ ℝ : ℝ) < 2 * (s.re + 2) := by simp; linarith
  have hdom := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) hr
  refine hdom.mono' ((continuous_psiRepairedPreimageFun s).norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
  calc
    ‖psiRepairedPreimageFun s y‖ ^ 2 ≤ ((1 + y ^ 2) ^ (-(s.re + 2) / 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_psiRepairedPreimageFun_le s y) 2
    _ = (1 + y ^ 2) ^ (-(2 * (s.re + 2)) / 2) := by
      rw [← Real.rpow_natCast ((1 + y ^ 2) ^ _) 2, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring

/-- For every $s \in \mathbb{C}$, `psiRepairedPreimageFun s` belongs to the weighted Hilbert space
$V_{\mathrm{Re}(s)} = L^2(\mathbb{R}, (1 + y^2)^{\mathrm{Re}(s)}\,dy)$. -/
theorem memLp_psiRepairedPreimageFun_measureV (s : ℂ) :
    MemLp (psiRepairedPreimageFun s) 2 (measureV s.re) := by
  have hmeas : AEStronglyMeasurable (psiRepairedPreimageFun s) (measureV s.re) :=
    (continuous_psiRepairedPreimageFun s).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hsq_meas : AEStronglyMeasurable
      (fun y : ℝ ↦ ((1 + y ^ 2) ^ s.re) * ‖psiRepairedPreimageFun s y‖ ^ 2) volume :=
    (Measurable.aestronglyMeasurable (by fun_prop)).mul
      ((continuous_psiRepairedPreimageFun s).norm.pow 2).aestronglyMeasurable
  have hint : Integrable
      (fun y : ℝ ↦ ((1 + y ^ 2) ^ s.re) * ‖psiRepairedPreimageFun s y‖ ^ 2) volume := by
    refine integrable_inv_one_add_sq.mono' hsq_meas (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))]
    calc
      (1 + y ^ 2) ^ s.re * ‖psiRepairedPreimageFun s y‖ ^ 2
        ≤ (1 + y ^ 2) ^ s.re * ((1 + y ^ 2) ^ (-(s.re + 2) / 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (norm_psiRepairedPreimageFun_le s y) 2)
            (Real.rpow_nonneg (by positivity) _)
      _ = (1 + y ^ 2) ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast ((1 + y ^ 2) ^ _) 2, ← Real.rpow_mul (by positivity),
            ← Real.rpow_add (by positivity : 0 < 1 + y ^ 2)]
          congr 1; push_cast; ring
      _ ≤ (1 + y ^ 2)⁻¹ := by
          rw [← Real.rpow_neg_one (1 + y ^ 2)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg y]) (by norm_num)
  rw [measureV_def, integrable_withDensity_iff_integrable_smul₀'
    (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact hint.congr (ae_of_all _ fun y ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul])

/-- The repaired odd preimage vector $y (1 + y^2)^{-(s + 3)/2}$ in the weighted Hilbert space
$V_s$ for real $s < 2$. -/
def psiRepairedPreimageVec {s : ℝ} (_hs2 : s < 2) : weightedL2V s :=
  (memLp_psiRepairedPreimageFun_measureV (s : ℂ)).toLp (psiRepairedPreimageFun (s : ℂ))

theorem coeFn_psiRepairedPreimageVec {s : ℝ} (hs2 : s < 2) :
    ⇑(psiRepairedPreimageVec hs2) =ᵐ[volume] psiRepairedPreimageFun (s : ℂ) :=
  (ae_eq_measureV_iff s).mp (memLp_psiRepairedPreimageFun_measureV (s : ℂ)).coeFn_toLp

theorem coeFn_psiRepairedPreimageVec_measureV {s : ℝ} (hs2 : s < 2) :
    ⇑(psiRepairedPreimageVec hs2) =ᵐ[measureV s] psiRepairedPreimageFun (s : ℂ) :=
  (memLp_psiRepairedPreimageFun_measureV (s : ℂ)).coeFn_toLp

/-- For real $s < 2$, `psiRepairedPreimageVec hs2` is a $-1$-eigenvector of the Weyl reflection
$p$ under `piCompRep s`. -/
theorem piCompRep_weylElement_psiRepairedPreimageVec {s : ℝ} (hs2 : s < 2) :
    piCompRep s weylElement (psiRepairedPreimageVec hs2) = -psiRepairedPreimageVec hs2 := by
  apply Lp.ext
  rw [ae_eq_measureV_iff]
  have hne0 : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [(ae_eq_measureV_iff s).mp
      (coeFn_piCompRep_weylElement s (psiRepairedPreimageVec hs2)),
    (ae_eq_measureV_iff s).mp (Lp.coeFn_neg (psiRepairedPreimageVec hs2)),
    coeFn_psiRepairedPreimageVec hs2,
    ae_comp_neg_one_div (coeFn_psiRepairedPreimageVec hs2), hne0]
    with x hx_weyl hx_neg hx_self hx_inv hx0
  rw [hx_weyl, hx_neg, Pi.neg_apply, hx_inv, hx_self,
    psiRepairedPreimageFun_def, psiRepairedPreimageFun_def]
  have hx_pos : 0 < |x| := abs_pos.mpr hx0
  have hexp_cast : (-((s : ℂ) + 3) / 2 : ℂ) = ((-(s + 3) / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hexp_cast, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow (by positivity),
    ← Complex.ofReal_mul]
  conv_rhs => rw [← Complex.ofReal_mul, ← Complex.ofReal_neg]
  have hquad : 1 + (-1 / x) ^ 2 = (1 + x ^ 2) * (|x| ^ (-2 : ℝ)) := by
    have hsq : |x| ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le,
        Real.rpow_natCast, sq_abs]
    rw [hsq]; field_simp [hx0]; ring
  have hpow_comb : |x| ^ (-(s + 1)) * (-1 / x) * (|x| ^ (-2 : ℝ)) ^ (-(s + 3) / 2) = -x := by
    rw [← Real.rpow_mul hx_pos.le, mul_right_comm, ← Real.rpow_add hx_pos]
    have hexp2 : -(s + 1) + -2 * (-(s + 3) / 2) = (2 : ℕ) := by push_cast; ring
    rw [hexp2, Real.rpow_natCast, sq_abs]
    field_simp [hx0]
  rw [hquad, Real.mul_rpow (by positivity) (by positivity), ← Complex.ofReal_mul]
  congr 1
  calc
    |x| ^ (-(s + 1)) * (-1 / x * ((1 + x ^ 2) ^ (-(s + 3) / 2) *
        (|x| ^ (-2 : ℝ)) ^ (-(s + 3) / 2))) =
      (|x| ^ (-(s + 1)) * (-1 / x) * (|x| ^ (-2 : ℝ)) ^ (-(s + 3) / 2)) *
        (1 + x ^ 2) ^ (-(s + 3) / 2) := by ring
    _ = -(x * (1 + x ^ 2) ^ (-(s + 3) / 2)) := by rw [hpow_comb]; ring

/-- The repaired odd Bessel-potential function
$\tilde{\psi}_s(x) = \int_{-\infty}^\infty y e^{-i x y} (1 + y^2)^{-(s + 3)/2}\,dy$. -/
def psiRepairedFunc (s : ℂ) (x : ℝ) : ℂ :=
  angularFourierIntegral (psiRepairedPreimageFun s) x

theorem psiRepairedFunc_def (s : ℂ) (x : ℝ) :
    psiRepairedFunc s x = angularFourierIntegral (psiRepairedPreimageFun s) x := rfl

theorem psiRepairedFunc_eq_integral (s : ℂ) (x : ℝ) :
    psiRepairedFunc s x =
      ∫ y : ℝ, Complex.exp (-Complex.I * x * y) *
        ((y : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ) ^ (-(s + 3) / 2)) := by
  rw [psiRepairedFunc_def, angularFourierIntegral_def]
  simp_rw [psiRepairedPreimageFun_def]

/-- **Integration-by-parts identity for $\tilde{\psi}_s$**: for $\mathrm{Re}(s) > 0$ and all
$x \in \mathbb{R}$,
$$\tilde{\psi}_s(x) = -\frac{i x}{s + 1} \phi_s(x).$$ -/
theorem psiRepairedFunc_eq_mul_phiFunc {s : ℂ} (hs0 : 0 < s.re) (x : ℝ) :
    psiRepairedFunc s x = -Complex.I * (x : ℂ) / (s + 1) * phiFunc s x := by
  let F : ℝ → ℂ := fun y ↦
    Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * ((1 + y ^ 2 : ℝ) : ℂ) ^ (-(s + 1) / 2)
  let G : ℝ → ℂ := fun y ↦
    Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) *
      ((y : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ) ^ (-(s + 3) / 2))
  let F' : ℝ → ℂ := fun y ↦ (-Complex.I * (x : ℂ)) * F y - (s + 1) * G y
  have hderiv : ∀ y : ℝ, HasDerivAt F (F' y) y := by
    intro y
    have hd1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ)))
        (Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * (-Complex.I * (x : ℂ))) y := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (-Complex.I * (x : ℂ)) * (t : ℂ))
          (-Complex.I * (x : ℂ)) y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-Complex.I * (x : ℂ))
      simpa [mul_assoc] using hlin.cexp
    have hd2 : HasDerivAt (fun t : ℝ ↦ ((1 + t ^ 2 : ℝ) : ℂ) ^ (-(s + 1) / 2))
        ((-(s + 1) / 2) * ((1 + y ^ 2 : ℝ) : ℂ) ^ (-(s + 1) / 2 - 1) *
          ((2 * y : ℝ) : ℂ)) y := by
      have hquad_r : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * y) y := by
        simpa using ((hasDerivAt_pow 2 y).const_add 1)
      have hne0_r : 1 + y ^ 2 ≠ 0 := by positivity
      have hne0 : ((1 + y ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne0_r
      have hlog_r : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t ^ 2)) ((2 * y) / (1 + y ^ 2)) y :=
        hquad_r.log hne0_r
      have hlog_c : HasDerivAt (fun t : ℝ ↦ ((Real.log (1 + t ^ 2) : ℝ) : ℂ))
          (((2 * y) / (1 + y ^ 2) : ℝ) : ℂ) y :=
        hlog_r.ofReal_comp
      have hexp_d : HasDerivAt
          (fun t : ℝ ↦ Complex.exp ((-(s + 1) / 2) * ((Real.log (1 + t ^ 2) : ℝ) : ℂ)))
          (Complex.exp ((-(s + 1) / 2) * ((Real.log (1 + y ^ 2) : ℝ) : ℂ)) *
            ((-(s + 1) / 2) * (((2 * y) / (1 + y ^ 2) : ℝ) : ℂ))) y :=
        (hlog_c.const_mul (-(s + 1) / 2)).cexp
      have hfun_eq : (fun t : ℝ ↦ ((1 + t ^ 2 : ℝ) : ℂ) ^ (-(s + 1) / 2)) =
          fun t : ℝ ↦ Complex.exp ((-(s + 1) / 2) * ((Real.log (1 + t ^ 2) : ℝ) : ℂ)) := by
        ext t
        have ht_pos : (0 : ℝ) < 1 + t ^ 2 := by positivity
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
          ← Complex.ofReal_log ht_pos.le, mul_comm]
      rw [hfun_eq]
      refine hexp_d.congr_deriv ?_
      have hL : Complex.log ((1 + y ^ 2 : ℝ) : ℂ) = ((Real.log (1 + y ^ 2) : ℝ) : ℂ) :=
        (Complex.ofReal_log (by positivity)).symm
      have hexp_split :
          Complex.exp ((-(s + 1) / 2) * ((Real.log (1 + y ^ 2) : ℝ) : ℂ)) =
            ((1 + y ^ 2 : ℝ) : ℂ) ^ (-(s + 1) / 2 - 1) * ((1 + y ^ 2 : ℝ) : ℂ) := by
        rw [← hL, Complex.cpow_def_of_ne_zero hne0,
          show Complex.log ((1 + y ^ 2 : ℝ) : ℂ) * (-(s + 1) / 2 - 1) =
            (-(s + 1) / 2) * Complex.log ((1 + y ^ 2 : ℝ) : ℂ) +
              (-Complex.log ((1 + y ^ 2 : ℝ) : ℂ)) by ring,
          Complex.exp_add, Complex.exp_neg, Complex.exp_log hne0, inv_mul_cancel_right₀ hne0]
      rw [hexp_split, Complex.ofReal_div]
      field_simp [hne0]
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp only [F', F, G]
    have hexp_sub : -(s + 1) / 2 - 1 = -(s + 3) / 2 := by ring
    rw [hexp_sub]
    push_cast
    ring
  have hF_cont : Continuous F := by
    dsimp only [F]
    exact (by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ))).mul
      (continuous_one_add_sq_cpow (-(s + 1) / 2))
  have hG_cont : Continuous G := by
    dsimp only [G]
    exact (by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ))).mul
      (continuous_psiRepairedPreimageFun s)
  have hF'_cont : Continuous F' :=
    (continuous_const.mul hF_cont).sub (continuous_const.mul hG_cont)
  have hF_int : Integrable F volume := by
    refine (integrable_phiPreimageFun hs0).norm.mono' hF_cont.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    dsimp only [F]
    have hexp : -Complex.I * (x : ℂ) * (y : ℂ) = (-(x * y) : ℝ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
    rfl
  have hG_int : Integrable G volume := by
    refine (integrable_psiRepairedPreimageFun hs0).norm.mono' hG_cont.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    dsimp only [G]
    have hexp : -Complex.I * (x : ℂ) * (y : ℂ) = (-(x * y) : ℝ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
    rfl
  have hlim_rhs : Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, F' y) atTop
      (𝓝 ((-Complex.I * (x : ℂ)) * phiFunc s x - (s + 1) * psiRepairedFunc s x)) := by
    rw [phiFunc_eq_integral, psiRepairedFunc_eq_integral]
    have h1 :=
      (intervalIntegral_tendsto_integral hF_int tendsto_neg_atTop_atBot tendsto_id).const_mul
        (-Complex.I * (x : ℂ))
    have h2 :=
      (intervalIntegral_tendsto_integral hG_int tendsto_neg_atTop_atBot tendsto_id).const_mul
        (s + 1)
    refine (h1.sub h2).congr fun R ↦ ?_
    dsimp only [F', id]
    rw [intervalIntegral.integral_sub ((hF_cont.const_mul _).intervalIntegrable (-R) R)
        ((hG_cont.const_mul _).intervalIntegrable (-R) R),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hlim_lhs : Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, F' y) atTop (𝓝 0) := by
    have hftc : ∀ R : ℝ, ∫ y in (-R)..R, F' y = F R - F (-R) := fun R ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y)
        (hF'_cont.intervalIntegrable (-R) R)
    simp_rw [hftc]
    have hF_tendsto_zero : Tendsto (fun R : ℝ ↦ ‖F R‖) atTop (𝓝 0) := by
      have hre_neg : (-(s + 1) / 2).re < 0 := by
        simp only [neg_div, add_div, Complex.neg_re, Complex.add_re, Complex.div_ofNat_re,
          Complex.one_re]
        linarith
      have hbase : Tendsto (fun R : ℝ ↦ (1 + R ^ 2) ^ (-(s + 1) / 2).re) atTop (𝓝 0) := by
        have hsq : Tendsto (fun R : ℝ ↦ 1 + R ^ 2) atTop atTop :=
          tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num))
        exact (tendsto_rpow_neg_atTop (neg_pos.mpr hre_neg)).comp hsq |>.congr fun R ↦ by
          dsimp only [Function.comp_apply]; rw [neg_neg]
      refine hbase.congr fun R ↦ ?_
      dsimp only [F]
      have hexp : -Complex.I * (x : ℂ) * (R : ℂ) = (-(x * R) : ℝ) * Complex.I := by
        push_cast; ring
      rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, norm_one_add_sq_cpow]
    have hF_pos : Tendsto F atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hF_tendsto_zero
    have hF_neg : Tendsto (fun R : ℝ ↦ F (-R)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (hF_tendsto_zero.congr fun R ↦ ?_)
      dsimp only [F]
      have hexp1 : -Complex.I * (x : ℂ) * ((-R : ℝ) : ℂ) = (x * R : ℝ) * Complex.I := by
        push_cast; ring
      have hexp2 : -Complex.I * (x : ℂ) * (R : ℂ) = (-(x * R) : ℝ) * Complex.I := by
        push_cast; ring
      rw [norm_mul, norm_mul, hexp1, hexp2, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_exp_ofReal_mul_I, neg_sq]
    simpa using hF_pos.sub hF_neg
  have hrel : (-Complex.I * (x : ℂ)) * phiFunc s x - (s + 1) * psiRepairedFunc s x = 0 :=
    tendsto_nhds_unique hlim_rhs hlim_lhs
  have hs1_ne : s + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have heq : (s + 1) * psiRepairedFunc s x = (-Complex.I * (x : ℂ)) * phiFunc s x :=
    (sub_eq_zero.mp hrel).symm
  calc
    psiRepairedFunc s x = ((s + 1) * psiRepairedFunc s x) / (s + 1) := by
      field_simp [hs1_ne]
    _ = ((-Complex.I * (x : ℂ)) * phiFunc s x) / (s + 1) := by rw [heq]
    _ = -Complex.I * (x : ℂ) / (s + 1) * phiFunc s x := by ring

/-- **Uniform exponential decay of $\tilde{\psi}_s$**: for $\mathrm{Re}(s) > 0$, there exists
$M > 0$ such that $\|\tilde{\psi}_s(x)\| \le M e^{-|x| / 4}$ for all $x \in \mathbb{R}$. -/
theorem exists_norm_psiRepairedFunc_le_exp {s : ℂ} (hs0 : 0 < s.re) :
    ∃ M > 0, ∀ x : ℝ, ‖psiRepairedFunc s x‖ ≤ M * Real.exp (-|x| / 4) := by
  obtain ⟨M₀, hM₀, hbound⟩ := exists_norm_phiFunc_le_exp hs0
  have hs1_ne : s + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  let M : ℝ := 4 * M₀ / ‖s + 1‖
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M, hM, fun x ↦ ?_⟩
  rw [psiRepairedFunc_eq_mul_phiFunc hs0 x, norm_mul, norm_div, norm_mul, norm_neg,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have habs_exp : |x| * Real.exp (-|x| / 2) ≤ 4 * Real.exp (-|x| / 4) := by
    have hlin : |x| / 4 + 1 ≤ Real.exp (|x| / 4) := Real.add_one_le_exp (|x| / 4)
    have h4 : |x| ≤ 4 * Real.exp (|x| / 4) := by linarith
    calc
      |x| * Real.exp (-|x| / 2) ≤ (4 * Real.exp (|x| / 4)) * Real.exp (-|x| / 2) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
      _ = 4 * Real.exp (-|x| / 4) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  calc
    |x| / ‖s + 1‖ * ‖phiFunc s x‖
      ≤ |x| / ‖s + 1‖ * (M₀ * Real.exp (-|x| / 2)) :=
        mul_le_mul_of_nonneg_left (hbound x) (by positivity)
    _ = (M₀ / ‖s + 1‖) * (|x| * Real.exp (-|x| / 2)) := by ring
    _ ≤ (M₀ / ‖s + 1‖) * (4 * Real.exp (-|x| / 4)) :=
        mul_le_mul_of_nonneg_left habs_exp (by positivity)
    _ = M * Real.exp (-|x| / 4) := by dsimp only [M]; ring

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ ↦ Real.exp (-c * |x|)) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · exact (integrableOn_exp_mul_Iic hc 0).congr_fun
      (fun x (hx : x ≤ 0) ↦ by rw [abs_of_nonpos hx]; ring_nf) measurableSet_Iic
  · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun x (hx : 0 < x) ↦ by rw [abs_of_pos hx]) measurableSet_Ioi

theorem continuous_psiRepairedFunc {s : ℂ} (hs0 : 0 < s.re) : Continuous (psiRepairedFunc s) :=
  continuous_angularFourierIntegral (integrable_psiRepairedPreimageFun hs0)

/-- For $\mathrm{Re}(s) > 0$, `psiRepairedFunc s` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_psiRepairedFunc {s : ℂ} (hs0 : 0 < s.re) :
    Integrable (psiRepairedFunc s) volume := by
  obtain ⟨M, _, hbound⟩ := exists_norm_psiRepairedFunc_le_exp hs0
  refine ((integrable_exp_neg_mul_abs (by positivity : (0 : ℝ) < 4⁻¹)).const_mul M).mono'
    (continuous_psiRepairedFunc hs0).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  simpa [div_eq_inv_mul, neg_mul] using hbound x

/-- For $\mathrm{Re}(s) > 0$, `psiRepairedFunc s` belongs to unweighted $L^2(\mathbb{R})$. -/
theorem memLp_psiRepairedFunc_volume {s : ℂ} (hs0 : 0 < s.re) :
    MemLp (psiRepairedFunc s) 2 volume := by
  obtain ⟨M, _, hbound⟩ := exists_norm_psiRepairedFunc_le_exp hs0
  rw [memLp_two_iff_integrable_sq_norm (continuous_psiRepairedFunc hs0).aestronglyMeasurable]
  refine ((integrable_exp_neg_mul_abs (by positivity : (0 : ℝ) < 2⁻¹)).const_mul (M ^ 2)).mono'
    ((continuous_psiRepairedFunc hs0).norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    ‖psiRepairedFunc s x‖ ^ 2 ≤ (M * Real.exp (-|x| / 4)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2
    _ = M ^ 2 * Real.exp (-2⁻¹ * |x|) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- For $0 < \mathrm{Re}(s) < 1$, `psiRepairedFunc s` belongs to the weighted Hilbert space
$H_{\mathrm{Re}(s)} = L^2(\mathbb{R}, |x|^{-\mathrm{Re}(s)}\,dx)$. -/
theorem memLp_psiRepairedFunc {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    MemLp (psiRepairedFunc s) 2 (measureH s.re) := by
  obtain ⟨M, hM, hbound⟩ := exists_norm_psiRepairedFunc_le_exp hs0
  rw [memLp_two_measureH_iff]
  refine ⟨(continuous_psiRepairedFunc hs0).aestronglyMeasurable, ?_⟩
  rw [← integrableOn_univ]
  have huniv : (univ : Set ℝ) = Iic (-1) ∪ Icc (-1) 1 ∪ Ioi 1 := by
    ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ioi, true_iff]
    rcases le_or_gt x (-1) with h1 | h1; · exact Or.inl (Or.inl h1)
    rcases le_or_gt x 1 with h2 | h2
    · exact Or.inl (Or.inr ⟨h1.le, h2⟩)
    · exact Or.inr h2
  rw [huniv]
  have hmeas_sq : AEStronglyMeasurable
      (fun x : ℝ ↦ ‖psiRepairedFunc s x‖ ^ 2 * |x| ^ (-s.re)) volume :=
    ((continuous_psiRepairedFunc hs0).norm.pow 2).aestronglyMeasurable.mul
      (Measurable.aestronglyMeasurable (by fun_prop))
  have hexp_int :=
    (integrable_exp_neg_mul_abs (by positivity : (0 : ℝ) < 2⁻¹)).const_mul (M ^ 2)
  have h_outer : ∀ S : Set ℝ, MeasurableSet S → (∀ x ∈ S, 1 ≤ |x|) →
      IntegrableOn (fun x : ℝ ↦ ‖psiRepairedFunc s x‖ ^ 2 * |x| ^ (-s.re)) S volume := by
    intro S hS h1
    refine hexp_int.integrableOn.mono' hmeas_sq.restrict ?_
    filter_upwards [ae_restrict_mem hS] with x hxS
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg x) _))]
    have hrpow_le : |x| ^ (-s.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (h1 x hxS) (neg_nonpos.mpr hs0.le)
    calc
      ‖psiRepairedFunc s x‖ ^ 2 * |x| ^ (-s.re)
        ≤ (M * Real.exp (-|x| / 4)) ^ 2 * 1 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2) hrpow_le
            (Real.rpow_nonneg (abs_nonneg x) _) (sq_nonneg _)
      _ = M ^ 2 * Real.exp (-2⁻¹ * |x|) := by
          rw [mul_one, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hIcc_rpow : IntegrableOn (fun x : ℝ ↦ |x| ^ (-s.re)) (Icc (-1) 1) volume := by
    have hpos : IntegrableOn (fun x : ℝ ↦ |x| ^ (-s.re)) (Ioc 0 1) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -s.re))).congr_fun
        (fun x hx ↦ by rw [abs_of_pos hx.1]) measurableSet_Ioc
    have hIcc0 : IntegrableOn (fun x : ℝ ↦ |x| ^ (-s.re)) (Icc 0 1) volume := by
      have hu : Icc (0 : ℝ) 1 = {0} ∪ Ioc 0 1 := by
        ext x; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.eq_or_lt.imp Eq.symm fun hlt ↦ ⟨hlt, h2⟩,
          fun h ↦ h.elim (fun h0 ↦ ⟨h0.ge, h0 ▸ zero_le_one⟩) fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
      rw [hu, integrableOn_union]; exact ⟨integrableOn_singleton (hx := by simp), hpos⟩
    have hIcc_neg : IntegrableOn (fun x : ℝ ↦ |x| ^ (-s.re)) (Icc (-1) 0) volume := by
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Icc 0 1 = Icc (-1) 0 := by
        ext x; simp only [mem_preimage, mem_Icc]
        constructor <;> (rintro ⟨h1, h2⟩; constructor <;> linarith)
      have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (f := fun x : ℝ ↦ |x| ^ (-s.re)) (s := Icc 0 1)
      rw [hpre] at hcomp
      exact (hcomp.mpr hIcc0).congr_fun (fun x _ ↦ by simp [abs_neg]) measurableSet_Icc
    rw [← Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one, integrableOn_union]
    exact ⟨hIcc_neg, hIcc0⟩
  have hIcc : IntegrableOn
      (fun x : ℝ ↦ ‖psiRepairedFunc s x‖ ^ 2 * |x| ^ (-s.re)) (Icc (-1) 1) volume := by
    refine (hIcc_rpow.const_mul (M ^ 2)).mono' hmeas_sq.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg x) _))]
    have hg_le : ‖psiRepairedFunc s x‖ ≤ M := by
      refine (hbound x).trans (mul_le_of_le_one_right hM.le ?_)
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (abs_nonneg x)) (by positivity))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hg_le 2)
      (Real.rpow_nonneg (abs_nonneg x) _)
  exact ((h_outer (Iic (-1)) measurableSet_Iic fun x (hx : x ≤ -1) ↦ by
    rw [abs_of_nonpos (by linarith : x ≤ 0)]; linarith).union hIcc).union
    (h_outer (Ioi 1) measurableSet_Ioi fun x (hx : 1 < x) ↦ by
      rw [abs_of_pos (zero_lt_one.trans hx)]; exact hx.le)

/-- The $L^2$ class of $\tilde{\psi}_s$ in $H_{\mathrm{Re}(s)}$ for $0 < \mathrm{Re}(s) < 1$. -/
def psiRepairedVec {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) : weightedL2H s.re :=
  (memLp_psiRepairedFunc hs0 hs1).toLp (psiRepairedFunc s)

theorem coeFn_psiRepairedVec {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ⇑(psiRepairedVec hs0 hs1) =ᵐ[volume] psiRepairedFunc s :=
  ae_eq_measureH_iff.mp (memLp_psiRepairedFunc hs0 hs1).coeFn_toLp

theorem coeFn_psiRepairedVec_measureH {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ⇑(psiRepairedVec hs0 hs1) =ᵐ[measureH s.re] psiRepairedFunc s :=
  (memLp_psiRepairedFunc hs0 hs1).coeFn_toLp

/-- The repaired odd Bessel-potential Fourier transform $\tilde{\psi}_s$ is an odd function on
$\mathbb{R}$. -/
theorem psiRepairedFunc_neg (s : ℂ) (x : ℝ) : psiRepairedFunc s (-x) = -psiRepairedFunc s x := by
  rw [psiRepairedFunc_eq_integral s (-x), psiRepairedFunc_eq_integral s x, ← integral_neg,
    ← (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun y : ℝ ↦ -(Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) *
        ((y : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ) ^ (-(s + 3) / 2))))]
  congr 1; ext y
  have harg : -Complex.I * ((-x : ℝ) : ℂ) * (y : ℂ) =
      -Complex.I * (x : ℂ) * ((-y : ℝ) : ℂ) := by
    simp only [Complex.ofReal_neg]; ring
  rw [neg_sq, harg]
  simp only [Complex.ofReal_neg]
  ring

/-- For $0 < \mathrm{Re}(s) < 1$, `psiRepairedVec hs0 hs1` lies in the closed odd subspace
$H_{\mathrm{Re}(s)}^-$. -/
theorem psiRepairedVec_mem_oddSubspace {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    psiRepairedVec hs0 hs1 ∈ oddSubspace s.re := by
  rw [mem_oddSubspace_iff_ae]
  have hqn := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [coeFn_psiRepairedVec hs0 hs1,
    hqn.ae_eq_comp (coeFn_psiRepairedVec hs0 hs1)] with x hx1 hx2
  simp only [Function.comp_apply] at hx2
  rw [hx1, hx2, psiRepairedFunc_neg]

/-- The repaired odd Bessel-potential cyclic vector $\tilde{\psi}_s$ packaged as an element of
$H_{\mathrm{Re}(s)}^-$. -/
def psiRepairedOddVec {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) : oddSubspace s.re :=
  ⟨psiRepairedVec hs0 hs1, psiRepairedVec_mem_oddSubspace hs0 hs1⟩

@[simp, grind =]
theorem coe_psiRepairedOddVec {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    ((psiRepairedOddVec hs0 hs1 : oddSubspace s.re) : weightedL2H s.re) =
      psiRepairedVec hs0 hs1 := rfl

/-- For real parameter $s \in \mathbb{R}$, $\tilde{\psi}_s(x)$ is purely imaginary at every
$x \in \mathbb{R}$. -/
theorem re_psiRepairedFunc_ofReal (s : ℝ) (x : ℝ) : (psiRepairedFunc (s : ℂ) x).re = 0 := by
  have hconj : conj (psiRepairedFunc (s : ℂ) x) = -psiRepairedFunc (s : ℂ) x := by
    rw [psiRepairedFunc_eq_integral (s : ℂ) x, ← integral_conj, ← integral_neg]
    have hexp_cast : (-((s : ℂ) + 3) / 2 : ℂ) = ((-(s + 3) / 2 : ℝ) : ℂ) := by push_cast; rfl
    have hcongr : ∀ y : ℝ, conj (Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) *
          ((y : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ) ^ (-((s : ℂ) + 3) / 2))) =
        -(Complex.exp (-Complex.I * (x : ℂ) * ((-y : ℝ) : ℂ)) *
          (((-y : ℝ) : ℂ) * ((1 + (-y) ^ 2 : ℝ) : ℂ) ^ (-((s : ℂ) + 3) / 2))) := by
      intro y
      rw [map_mul, map_mul, ← Complex.exp_conj, hexp_cast, ← Complex.ofReal_cpow (by positivity),
        Complex.conj_ofReal, Complex.conj_ofReal, Complex.ofReal_cpow (by positivity), neg_sq]
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg,
        Complex.ofReal_neg, neg_mul, mul_neg]
    rw [integral_congr_ae (ae_of_all _ hcongr),
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun y : ℝ ↦ -(Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) *
          ((y : ℂ) * ((1 + y ^ 2 : ℝ) : ℂ) ^ (-((s : ℂ) + 3) / 2))))]
  have hre := congrArg Complex.re hconj
  simp only [Complex.conj_re, Complex.neg_re] at hre
  linarith

/-- For real $s \in (0, 1)$ and every $\gamma \in D$, the matrix coefficient
$\langle \tilde{\psi}_s, R(\gamma) \tilde{\psi}_s \rangle_{H_s}$ has zero imaginary part. -/
theorem im_inner_psiRepairedVec_diagRep_eq_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (γ : diagonalSubgroup) :
    (⟪psiRepairedVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1),
      diagRep (s : ℂ) γ
        (psiRepairedVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1))⟫_ℂ).im = 0 := by
  have hs0' : 0 < ((s : ℂ)).re := by simpa using hs0
  have hs1' : ((s : ℂ)).re < 1 := by simpa using hs1
  let v := psiRepairedVec hs0' hs1'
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
  filter_upwards [coeFn_psiRepairedVec hs0' hs1', coeFn_diagRep_apply (s : ℂ) γ v,
    hqr.ae_eq_comp (coeFn_psiRepairedVec hs0' hs1')] with x hx1 hx2 hx3
  simp only [Function.comp_apply, smul_eq_mul] at hx3
  have hr_arg : r * x = ((γ : GL (Fin 2) ℝ) 1 1)⁻¹ * x * (γ : GL (Fin 2) ℝ) 0 0 := by
    dsimp only [r]; ring
  rw [hr_arg] at hx3
  dsimp only [Function.comp_apply, Complex.imCLM_apply]
  rw [hx1, hx2, hx3]
  have he1 : ((1 - (s : ℂ)) / 2 : ℂ) = (((1 - s) / 2 : ℝ) : ℂ) := by push_cast; rfl
  have he2 : (((s : ℂ) - 1) / 2 : ℂ) = (((s - 1) / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [he1, he2, ← Complex.ofReal_cpow (abs_nonneg _), ← Complex.ofReal_cpow (abs_nonneg _)]
  have hre1 := re_psiRepairedFunc_ofReal s x
  have hre2 := re_psiRepairedFunc_ofReal s
    (((γ : GL (Fin 2) ℝ) 1 1)⁻¹ * x * (γ : GL (Fin 2) ℝ) 0 0)
  rw [RCLike.inner_apply]
  simp [Complex.mul_im, hre1, hre2]

/-- For real $s \in (0, 1)$ and every $\gamma \in D$, the $H_s^-$ matrix coefficient
$\langle \tilde{\psi}_s, R^-(\gamma) \tilde{\psi}_s \rangle_{H_s^-}$ is real. -/
theorem im_inner_psiRepairedOddVec_diagRepOdd_eq_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (γ : diagonalSubgroup) :
    (⟪psiRepairedOddVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1),
      diagRepOdd (s : ℂ) γ
        (psiRepairedOddVec (s := (s : ℂ)) (by simpa using hs0)
          (by simpa using hs1))⟫_ℂ).im = 0 := by
  change (⟪((psiRepairedOddVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1) :
    oddSubspace ((s : ℂ)).re) : weightedL2H ((s : ℂ)).re),
    ((diagRepOdd (s : ℂ) γ
      (psiRepairedOddVec (s := (s : ℂ)) (by simpa using hs0) (by simpa using hs1)) :
      oddSubspace ((s : ℂ)).re) : weightedL2H ((s : ℂ)).re)⟫_ℂ).im = 0
  rw [coe_psiRepairedOddVec, coe_diagRepOdd_apply, coe_psiRepairedOddVec]
  exact im_inner_psiRepairedVec_diagRep_eq_zero hs0 hs1 γ

/-- **Cyclic $D$-orbit density of $\tilde{\psi}_s$ in $H_{\mathrm{Re}(s)}^-$**: for
$0 < \mathrm{Re}(s) < 1$, the linear span of $\{R^-(\gamma)\tilde{\psi}_s : \gamma \in D\}$ is
dense in $H_{\mathrm{Re}(s)}^-$. -/
theorem dense_span_diagRepOdd_psiRepaired {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Dense (Submodule.span ℂ
      (Set.range fun γ : diagonalSubgroup ↦ diagRepOdd s γ (psiRepairedOddVec hs0 hs1)) :
      Set (oddSubspace s.re)) := by
  let K : Submodule ℂ (oddSubspace s.re) :=
    Submodule.span ℂ
      (Set.range fun γ : diagonalSubgroup ↦ diagRepOdd s γ (psiRepairedOddVec hs0 hs1))
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  change (K.topologicalClosure : Set (oddSubspace s.re)) =
    ((⊤ : Submodule ℂ (oddSubspace s.re)) : Set (oddSubspace s.re))
  rw [SetLike.coe_set_eq, Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  have hs1_ne : s + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have horth_all : ∀ γ : diagonalSubgroup,
      inner ℂ (diagRep s γ (psiRepairedVec hs0 hs1)) (v : weightedL2H s.re) = 0 := by
    intro γ
    have hmem : diagRepOdd s γ (psiRepairedOddVec hs0 hs1) ∈ K :=
      Submodule.subset_span ⟨γ, rfl⟩
    have h0 := K.inner_right_of_mem_orthogonal (𝕜 := ℂ) hmem hv
    simpa [coe_diagRepOdd_apply, coe_psiRepairedOddVec] using h0
  have horth_a : ∀ a > 0,
      ∫ x : ℝ, phiFunc s (x * a) *
        ((x : ℂ) ^ (1 : ℕ) * conj ((v : weightedL2H s.re) x) *
          ((|x| ^ (-s.re) : ℝ) : ℂ)) = 0 := by
    intro a ha
    let ua : ℝˣ := Units.mk0 a ha.ne'
    let γ : diagonalSubgroup := ⟨gammaMatrix ua 1, gammaMatrix_mem_diagonalSubgroup ua 1⟩
    have h0 := congrArg conj (horth_all γ)
    rw [map_zero, inner_weightedL2H_eq_integral, ← integral_conj] at h0
    have hqr := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ha.ne'
    let c₀ : ℂ := ((a : ℝ) : ℂ) ^ ((1 - s) / 2) * (-Complex.I * (a : ℂ) / (s + 1))
    have hc₀_ne : c₀ ≠ 0 := by
      dsimp only [c₀]
      refine mul_ne_zero
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr ha.ne'))) ?_
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr ha.ne')) hs1_ne
    have hcongr : (fun x : ℝ ↦
        conj (inner ℂ ((diagRep s γ (psiRepairedVec hs0 hs1)) x) ((v : weightedL2H s.re) x) *
          ((|x| ^ (-s.re) : ℝ) : ℂ))) =ᵐ[volume]
        fun x : ℝ ↦ c₀ *
          (phiFunc s (x * a) *
            ((x : ℂ) ^ (1 : ℕ) * conj ((v : weightedL2H s.re) x) *
              ((|x| ^ (-s.re) : ℝ) : ℂ))) := by
      filter_upwards [coeFn_diagRep_gammaMatrix s ua 1 (psiRepairedVec hs0 hs1),
        hqr.ae_eq_comp (coeFn_psiRepairedVec hs0 hs1)] with x hx1 hx2
      simp only [Function.comp_apply, smul_eq_mul] at hx2
      have harg : a * x = (1 : ℝˣ).val⁻¹ * x * ua.val := by simp [ua, mul_comm]
      rw [harg] at hx2
      change conj (inner ℂ ((diagRep s ⟨gammaMatrix ua 1, gammaMatrix_mem_diagonalSubgroup ua 1⟩
        (psiRepairedVec hs0 hs1)) x) ((v : weightedL2H s.re) x) * ((|x| ^ (-s.re) : ℝ) : ℂ)) = _
      rw [hx1, hx2, psiRepairedFunc_eq_mul_phiFunc hs0 ((1 : ℝˣ).val⁻¹ * x * ua.val),
        RCLike.inner_apply, map_mul, map_mul, starRingEnd_self_apply]
      dsimp only [c₀, ua]
      simp only [Units.val_mk0, abs_of_pos ha, Units.val_one, inv_one, one_mul, abs_one,
        Complex.ofReal_one, Complex.one_cpow, mul_one, pow_one, Complex.conj_ofReal]
      push_cast
      ring
    rw [integral_congr_ae hcongr, integral_const_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hc₀_ne
  have hv_even : ∀ᵐ x : ℝ,
      ((-x : ℝ) : ℂ) ^ (1 : ℕ) * conj ((v : weightedL2H s.re) (-x)) *
        ((|-x| ^ (-s.re) : ℝ) : ℂ) =
      (x : ℂ) ^ (1 : ℕ) * conj ((v : weightedL2H s.re) x) * ((|x| ^ (-s.re) : ℝ) : ℂ) := by
    filter_upwards [(mem_oddSubspace_iff_ae s.re v).mp v.2] with x hx
    rw [hx]
    push_cast
    simp only [pow_one, map_neg, abs_neg]
    ring
  have hv0 := eq_zero_of_forall_pos_integral_phiFunc_mul_eq_zero hs0 hs1 1
    (v : weightedL2H s.re) hv_even horth_a
  exact Subtype.ext hv0

end Papers.arxiv_1901_06004
