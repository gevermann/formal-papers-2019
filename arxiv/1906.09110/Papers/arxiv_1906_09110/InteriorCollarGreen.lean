module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Cañulef-Aguilar, Duvan Henao,
   "Hölder estimates for the Neumann problem in a domain with holes and a relation formula
   between the Dirichlet and Neumann problems", arXiv:1906.09110 (v1),
   https://arxiv.org/abs/1906.09110. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1906_09110.CircularBoundaryGreen
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Interior Collar Neumann Green Boundary Estimates via Kelvin Inversion

This module formalizes Proposition 5.11 (`prop16`, lines 1080–1086 of `holder1906.tex`) of
Cañulef-Aguilar and Henao (`arXiv:1906.09110`), proving sharp rescaled `C^{2,α}` estimates on the
interior collar `B(0, r₀) \ \overline{B(0, r₀ - d / 3)}` (`0 < d ≤ r₀`) for the outer circular
Neumann Green layer potential with boundary data `g ∈ C^{1,α}(∂B_{r₀})`. Using the Kelvin symmetry
`G_N(x^*, y) = G_N(x, y)` from `CircularBoundaryGreen`, the interior potential is expressed as the
composition of the unit-exterior Neumann Green potential with unit Kelvin inversion
`z ↦ (conj z)⁻¹` on `{1 / 2 < ‖z‖ < 1}` followed by dilation by `r₀`. All results are proved
unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1906_09110.circle_neumann_green_bounds_interior`: rescaled `C^{2,α}` bounds on
  the interior collar `B(0, r₀) \ \overline{B(0, r₀ - d / 3)}` (`0 < d ≤ r₀`) for the outer
  circular Neumann Green layer potential (Proposition 5.11, `prop16`).

## Source correspondence

* Section 5.4, Proposition 5.11 (`prop16`, lines 1080–1086).
-/

public section

noncomputable section

namespace Papers.arxiv_1906_09110

open Complex Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped Gradient Interval NNReal Topology

/-! ### Proposition 5.11 (`prop16`): Interior Collar Estimates via Unit Kelvin Inversion -/

private def interiorUnitAnnulus : Set ℂ := {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 1}

private lemma isOpen_interiorUnitAnnulus : IsOpen interiorUnitAnnulus :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private def complexInvConj (z : ℂ) : ℂ := (starRingEnd ℂ z)⁻¹

private lemma complexInvConj_eq_plane_inversion (x : EuclideanSpace ℝ (Fin 2)) :
    planeToComplex (sphereInversion 1 x) = complexInvConj (planeToComplex x) := by
  by_cases hx : x = 0
  · simp [hx, sphereInversion_def, complexInvConj]
  · set z : ℂ := planeToComplex x with hz_def
    have hz_ne : z ≠ 0 := by simpa [z] using hx
    have hconj_ne : starRingEnd ℂ z ≠ 0 := star_ne_zero.mpr hz_ne
    rw [sphereInversion_def, one_pow, LinearIsometryEquiv.map_smul, ← LinearIsometryEquiv.norm_map
      planeToComplex x, ← hz_def, Complex.real_smul, one_div, complexInvConj]
    apply mul_right_cancel₀ hconj_ne
    rw [inv_mul_cancel₀ hconj_ne, mul_assoc, Complex.mul_conj, ← Complex.sq_norm]
    push_cast
    exact inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne)))

private lemma sphereInversion_scale {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin 2)) :
    ((R⁻¹ : ℝ) : ℂ) * planeToComplex (sphereInversion R x) =
      complexInvConj (((R⁻¹ : ℝ) : ℂ) * planeToComplex x) := by
  have h1 : sphereInversion R x = R • sphereInversion 1 (R⁻¹ • x) := by
    rw [sphereInversion_def, sphereInversion_def, one_pow, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hR, smul_smul, smul_smul]
    congr 1; field_simp [hR.ne']
  rw [h1, LinearIsometryEquiv.map_smul, Complex.real_smul, ← mul_assoc, Complex.ofReal_inv,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne'), one_mul,
    complexInvConj_eq_plane_inversion, LinearIsometryEquiv.map_smul, Complex.real_smul,
    ← Complex.ofReal_inv]

private lemma complexInvConj_mem_exterior {z : ℂ} (hz : z ∈ interiorUnitAnnulus) :
    complexInvConj z ∈ exteriorUnitAnnulus := by
  have hz_pos : 0 < ‖z‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans hz.1
  rw [mem_exteriorUnitAnnulus_iff, complexInvConj, norm_inv, RCLike.norm_conj]
  refine ⟨(one_lt_inv₀ hz_pos).mpr hz.2, ?_⟩
  rw [inv_lt_comm₀ hz_pos (by norm_num)]
  exact (by norm_num : (2 : ℝ)⁻¹ = 1 / 2).trans_lt hz.1

private lemma complexInvConj_lipschitz {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ interiorUnitAnnulus) (hz₂ : z₂ ∈ interiorUnitAnnulus) :
    dist (complexInvConj z₁) (complexInvConj z₂) ≤ 4 * dist z₁ z₂ := by
  have h1 : 0 < ‖z₁‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans hz₁.1
  have h2 : 0 < ‖z₂‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans hz₂.1
  have hc1 : starRingEnd ℂ z₁ ≠ 0 := star_ne_zero.mpr (norm_ne_zero_iff.mp h1.ne')
  have hc2 : starRingEnd ℂ z₂ ≠ 0 := star_ne_zero.mpr (norm_ne_zero_iff.mp h2.ne')
  rw [Complex.dist_eq, Complex.dist_eq, complexInvConj, complexInvConj,
    inv_sub_inv' hc1 hc2, norm_mul, norm_mul, norm_inv, norm_inv,
    RCLike.norm_conj, RCLike.norm_conj, ← map_sub, RCLike.norm_conj, norm_sub_rev z₂ z₁]
  have hi1 : ‖z₁‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ h1 (by norm_num)]; exact (by norm_num : (2 : ℝ)⁻¹ = 1 / 2).trans_le hz₁.1.le
  have hi2 : ‖z₂‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ h2 (by norm_num)]; exact (by norm_num : (2 : ℝ)⁻¹ = 1 / 2).trans_le hz₂.1.le
  calc ‖z₁‖⁻¹ * ‖z₁ - z₂‖ * ‖z₂‖⁻¹
      = (‖z₁‖⁻¹ * ‖z₂‖⁻¹) * ‖z₁ - z₂‖ := by ring
    _ ≤ (2 * 2) * ‖z₁ - z₂‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hi1 hi2 (by positivity) (by norm_num))
          (norm_nonneg _)
    _ = 4 * ‖z₁ - z₂‖ := by ring

private def invDerivCLM (z : ℂ) : ℂ →L[ℝ] ℂ :=
  -((ContinuousLinearMap.mul ℝ ℂ (complexInvConj z ^ 2)).comp
    Complex.conjCLE.toContinuousLinearMap)

private lemma hasFDerivAt_complexInvConj {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt complexInvConj (invDerivCLM z) z := by
  let J : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hJz : J z ≠ 0 := by simpa [J] using star_ne_zero.mpr hz
  have hd_inv : HasFDerivAt (fun w : ℂ ↦ w⁻¹)
      (-((ContinuousLinearMap.mul ℝ ℂ ((J z)⁻¹ ^ 2)))) (J z) := by
    have hc : HasDerivAt (fun w : ℂ ↦ w⁻¹) (-((J z ^ 2)⁻¹)) (J z) := hasDerivAt_inv hJz
    have hf := hc.hasFDerivAt.restrictScalars ℝ
    have heq : ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ (-(J z ^ 2)⁻¹)) =
        -((ContinuousLinearMap.mul ℝ ℂ ((J z)⁻¹ ^ 2))) := by
      ext h; simp [inv_pow, mul_comm]
    rwa [heq] at hf
  have hcomp := hd_inv.comp z J.hasFDerivAt
  have heq2 : (-(ContinuousLinearMap.mul ℝ ℂ ((J z)⁻¹ ^ 2))).comp J = invDerivCLM z := by
    ext h; simp [invDerivCLM, complexInvConj, J]
  rwa [heq2] at hcomp

private lemma invDerivCLM_norm_le {z : ℂ} (hz : z ∈ interiorUnitAnnulus) :
    ‖invDerivCLM z‖ ≤ 4 := by
  have hz_pos : 0 < ‖z‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans hz.1
  have hi : ‖z‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hz_pos (by norm_num)]; exact (by norm_num : (2 : ℝ)⁻¹ = 1 / 2).trans_le hz.1.le
  have hsq : ‖z‖⁻¹ ^ 2 ≤ 4 := by
    calc ‖z‖⁻¹ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hz_pos.le) hi 2
      _ = 4 := by norm_num
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h ↦ ?_
  change ‖-(complexInvConj z ^ 2 * starRingEnd ℂ h)‖ ≤ 4 * ‖h‖
  rw [norm_neg, norm_mul, norm_pow, complexInvConj, norm_inv, RCLike.norm_conj, RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_right hsq (norm_nonneg h)

private lemma invDerivCLM_lipschitz {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ interiorUnitAnnulus) (hz₂ : z₂ ∈ interiorUnitAnnulus) :
    ‖invDerivCLM z₁ - invDerivCLM z₂‖ ≤ 16 * dist z₁ z₂ := by
  have hlip := complexInvConj_lipschitz hz₁ hz₂
  have hn1 : ‖complexInvConj z₁‖ ≤ 2 := (complexInvConj_mem_exterior hz₁).2.le
  have hn2 : ‖complexInvConj z₂‖ ≤ 2 := (complexInvConj_mem_exterior hz₂).2.le
  have hsq_diff : ‖complexInvConj z₁ ^ 2 - complexInvConj z₂ ^ 2‖ ≤ 16 * dist z₁ z₂ := by
    rw [show complexInvConj z₁ ^ 2 - complexInvConj z₂ ^ 2 =
        (complexInvConj z₁ + complexInvConj z₂) * (complexInvConj z₁ - complexInvConj z₂) by ring,
      norm_mul, ← Complex.dist_eq]
    have hsum : ‖complexInvConj z₁ + complexInvConj z₂‖ ≤ 4 :=
      (norm_add_le _ _).trans (by linarith)
    calc ‖complexInvConj z₁ + complexInvConj z₂‖ * dist (complexInvConj z₁) (complexInvConj z₂)
        ≤ 4 * (4 * dist z₁ z₂) :=
          mul_le_mul hsum hlip dist_nonneg (by norm_num)
      _ = 16 * dist z₁ z₂ := by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  change ‖-(complexInvConj z₁ ^ 2 * starRingEnd ℂ h) -
      -(complexInvConj z₂ ^ 2 * starRingEnd ℂ h)‖ ≤ 16 * dist z₁ z₂ * ‖h‖
  rw [show -(complexInvConj z₁ ^ 2 * starRingEnd ℂ h) -
      -(complexInvConj z₂ ^ 2 * starRingEnd ℂ h) =
      -(complexInvConj z₁ ^ 2 - complexInvConj z₂ ^ 2) * starRingEnd ℂ h by ring,
    norm_mul, norm_neg, RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_right hsq_diff (norm_nonneg h)

private def invSecondCLM (z : ℂ) : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  ((2 : ℝ) • ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip Complex.conjCLE.toContinuousLinearMap)).comp
    (((ContinuousLinearMap.mul ℝ ℂ).comp
      (ContinuousLinearMap.mul ℝ ℂ (complexInvConj z ^ 3))).comp
      Complex.conjCLE.toContinuousLinearMap)

private lemma hasFDerivAt_invDerivCLM {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt invDerivCLM (invSecondCLM z) z := by
  let J : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  let T : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) :=
    -((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip J).comp (ContinuousLinearMap.mul ℝ ℂ)
  have hsq : HasFDerivAt (fun w : ℂ ↦ complexInvConj w ^ 2)
      ((2 : ℝ) • ((ContinuousLinearMap.mul ℝ ℂ (complexInvConj z)).comp (invDerivCLM z))) z := by
    have h1 : HasFDerivAt (fun w : ℂ ↦ complexInvConj w * complexInvConj w)
        (complexInvConj z • invDerivCLM z + complexInvConj z • invDerivCLM z) z :=
      (hasFDerivAt_complexInvConj hz).mul (hasFDerivAt_complexInvConj hz)
    have h2 := h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ sq (complexInvConj w))
    convert h2 using 1
    ext h; simp [two_smul]
  have hmain : HasFDerivAt (fun w : ℂ ↦ T (complexInvConj w ^ 2))
      (T.comp ((2 : ℝ) • ((ContinuousLinearMap.mul ℝ ℂ (complexInvConj z)).comp
        (invDerivCLM z)))) z :=
    T.hasFDerivAt.comp z hsq
  have hmain' : HasFDerivAt invDerivCLM
      (T.comp ((2 : ℝ) • ((ContinuousLinearMap.mul ℝ ℂ (complexInvConj z)).comp
        (invDerivCLM z)))) z :=
    hmain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
      ext h; simp [T, invDerivCLM, J])
  convert hmain' using 1
  ext u v
  simp only [T, invSecondCLM, invDerivCLM, J, ContinuousLinearMap.comp_apply,
    neg_apply, smul_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.mul_apply', Complex.real_smul]
  ring

private lemma invSecondCLM_norm_le {z : ℂ} (hz : z ∈ interiorUnitAnnulus) :
    ‖invSecondCLM z‖ ≤ 16 := by
  have hn : ‖complexInvConj z‖ ≤ 2 := (complexInvConj_mem_exterior hz).2.le
  have h3 : ‖complexInvConj z‖ ^ 3 ≤ 8 := by
    calc ‖complexInvConj z‖ ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hn 3
      _ = 8 := by norm_num
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change ‖(2 : ℝ) • (complexInvConj z ^ 3 * starRingEnd ℂ u * starRingEnd ℂ v)‖ ≤ 16 * ‖u‖ * ‖v‖
  rw [norm_smul, Real.norm_of_nonneg zero_le_two, norm_mul, norm_mul, norm_pow,
    RCLike.norm_conj, RCLike.norm_conj]
  calc 2 * (‖complexInvConj z‖ ^ 3 * ‖u‖ * ‖v‖)
      = (2 * ‖complexInvConj z‖ ^ 3) * ‖u‖ * ‖v‖ := by ring
    _ ≤ 16 * ‖u‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u)) (norm_nonneg v)

private lemma invSecondCLM_lipschitz {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ interiorUnitAnnulus) (hz₂ : z₂ ∈ interiorUnitAnnulus) :
    ‖invSecondCLM z₁ - invSecondCLM z₂‖ ≤ 96 * dist z₁ z₂ := by
  have hlip := complexInvConj_lipschitz hz₁ hz₂
  have hn1 : ‖complexInvConj z₁‖ ≤ 2 := (complexInvConj_mem_exterior hz₁).2.le
  have hn2 : ‖complexInvConj z₂‖ ≤ 2 := (complexInvConj_mem_exterior hz₂).2.le
  have hcube : ‖complexInvConj z₁ ^ 3 - complexInvConj z₂ ^ 3‖ ≤ 48 * dist z₁ z₂ := by
    rw [show complexInvConj z₁ ^ 3 - complexInvConj z₂ ^ 3 =
        (complexInvConj z₁ ^ 2 + complexInvConj z₁ * complexInvConj z₂ +
          complexInvConj z₂ ^ 2) * (complexInvConj z₁ - complexInvConj z₂) by ring,
      norm_mul, ← Complex.dist_eq]
    have hquad : ‖complexInvConj z₁ ^ 2 + complexInvConj z₁ * complexInvConj z₂ +
        complexInvConj z₂ ^ 2‖ ≤ 12 := by
      have htri := (norm_add_le
        (complexInvConj z₁ ^ 2 + complexInvConj z₁ * complexInvConj z₂)
        (complexInvConj z₂ ^ 2)).trans (add_le_add
        (norm_add_le (complexInvConj z₁ ^ 2) (complexInvConj z₁ * complexInvConj z₂)) le_rfl)
      rw [norm_pow, norm_mul, norm_pow] at htri
      have hs1 : ‖complexInvConj z₁‖ ^ 2 ≤ 4 := by
        calc ‖complexInvConj z₁‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn1 2
          _ = 4 := by norm_num
      have hs2 : ‖complexInvConj z₂‖ ^ 2 ≤ 4 := by
        calc ‖complexInvConj z₂‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn2 2
          _ = 4 := by norm_num
      have hp12 : ‖complexInvConj z₁‖ * ‖complexInvConj z₂‖ ≤ 4 :=
        (mul_le_mul hn1 hn2 (norm_nonneg _) zero_le_two).trans_eq (by norm_num)
      linarith
    calc _ ≤ 12 * (4 * dist z₁ z₂) := mul_le_mul hquad hlip dist_nonneg (by norm_num)
      _ = 48 * dist z₁ z₂ := by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change ‖(2 : ℝ) • (complexInvConj z₁ ^ 3 * starRingEnd ℂ u * starRingEnd ℂ v) -
      (2 : ℝ) • (complexInvConj z₂ ^ 3 * starRingEnd ℂ u * starRingEnd ℂ v)‖ ≤
      (96 * dist z₁ z₂ * ‖u‖) * ‖v‖
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg zero_le_two,
    show complexInvConj z₁ ^ 3 * starRingEnd ℂ u * starRingEnd ℂ v -
      complexInvConj z₂ ^ 3 * starRingEnd ℂ u * starRingEnd ℂ v =
      (complexInvConj z₁ ^ 3 - complexInvConj z₂ ^ 3) * starRingEnd ℂ u * starRingEnd ℂ v by ring,
    norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
  calc 2 * (‖complexInvConj z₁ ^ 3 - complexInvConj z₂ ^ 3‖ * ‖u‖ * ‖v‖)
      ≤ 2 * ((48 * dist z₁ z₂) * ‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcube (norm_nonneg u))
            (norm_nonneg v))
          zero_le_two
    _ = (96 * dist z₁ z₂ * ‖u‖) * ‖v‖ := by ring

private lemma norm_le_two_rpow_interior {α : ℝ≥0} (hα1 : (α : ℝ) < 1)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ interiorUnitAnnulus) (hz₂ : z₂ ∈ interiorUnitAnnulus) :
    dist z₁ z₂ ≤ 2 ^ (1 - (α : ℝ)) * dist z₁ z₂ ^ (α : ℝ) := by
  have hd_le2 : dist z₁ z₂ ≤ 2 := by
    rw [Complex.dist_eq]; linarith [norm_sub_le z₁ z₂, hz₁.2, hz₂.2]
  rcases eq_or_lt_of_le (dist_nonneg (x := z₁) (y := z₂)) with hd0 | hdpos
  · rw [← hd0]; positivity
  · conv_lhs => rw [← Real.rpow_one (dist z₁ z₂), show (1 : ℝ) = (1 - (α : ℝ)) + (α : ℝ) by ring,
      Real.rpow_add hdpos]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow dist_nonneg hd_le2 (by linarith)) (Real.rpow_nonneg dist_nonneg _)

private lemma comp_complexInvConj_c2_bounds {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {M₁ H₁ M₂ H₂ : ℝ} (hM₁ : 0 ≤ M₁) (hH₁ : 0 ≤ H₁) (hM₂ : 0 ≤ M₂) (hH₂ : 0 ≤ H₂)
    {v : ℂ → ℝ}
    (hv_d1 : ∀ w ∈ exteriorUnitAnnulus, DifferentiableAt ℝ v w)
    (hv_d2 : ∀ w ∈ exteriorUnitAnnulus, DifferentiableAt ℝ (fderiv ℝ v) w)
    (hv1_sup : ∀ w ∈ exteriorUnitAnnulus, ‖fderiv ℝ v w‖ ≤ M₁)
    (hv1_hol : ∀ w₁ ∈ exteriorUnitAnnulus, ∀ w₂ ∈ exteriorUnitAnnulus,
      dist (fderiv ℝ v w₁) (fderiv ℝ v w₂) ≤ H₁ * dist w₁ w₂ ^ (α : ℝ))
    (hv2_sup : ∀ w ∈ exteriorUnitAnnulus, ‖iteratedFDeriv ℝ 2 v w‖ ≤ M₂)
    (hv2_hol : ∀ w₁ ∈ exteriorUnitAnnulus, ∀ w₂ ∈ exteriorUnitAnnulus,
      dist (iteratedFDeriv ℝ 2 v w₁) (iteratedFDeriv ℝ 2 v w₂) ≤ H₂ * dist w₁ w₂ ^ (α : ℝ)) :
    let v_in : ℂ → ℝ := fun z ↦ v (complexInvConj z)
    let K_α : ℝ := 4 ^ (α : ℝ)
    let P_α : ℝ := 2 ^ (1 - (α : ℝ))
    (∀ z ∈ interiorUnitAnnulus, DifferentiableAt ℝ v_in z) ∧
    (∀ z ∈ interiorUnitAnnulus, DifferentiableAt ℝ (fderiv ℝ v_in) z) ∧
    (∀ z ∈ interiorUnitAnnulus, ‖fderiv ℝ v_in z‖ ≤ 4 * M₁) ∧
    (∀ z₁ ∈ interiorUnitAnnulus, ∀ z₂ ∈ interiorUnitAnnulus,
      dist (fderiv ℝ v_in z₁) (fderiv ℝ v_in z₂) ≤
        (4 * K_α * H₁ + 16 * P_α * M₁) * dist z₁ z₂ ^ (α : ℝ)) ∧
    (∀ z ∈ interiorUnitAnnulus, ‖iteratedFDeriv ℝ 2 v_in z‖ ≤ 16 * M₂ + 16 * M₁) ∧
    (∀ z₁ ∈ interiorUnitAnnulus, ∀ z₂ ∈ interiorUnitAnnulus,
      dist (iteratedFDeriv ℝ 2 v_in z₁) (iteratedFDeriv ℝ 2 v_in z₂) ≤
        (16 * K_α * H₂ + 128 * P_α * M₂ + 16 * K_α * H₁ + 96 * P_α * M₁) *
          dist z₁ z₂ ^ (α : ℝ)) := by
  let v_in : ℂ → ℝ := fun z ↦ v (complexInvConj z)
  have hne0 : ∀ z ∈ interiorUnitAnnulus, z ≠ 0 := fun z hz ↦
    norm_ne_zero_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans hz.1).ne'
  have hhd1 : ∀ z ∈ interiorUnitAnnulus,
      HasFDerivAt v_in ((fderiv ℝ v (complexInvConj z)).comp (invDerivCLM z)) z := fun z hz ↦
    (hv_d1 _ (complexInvConj_mem_exterior hz)).hasFDerivAt.comp z
      (hasFDerivAt_complexInvConj (hne0 z hz))
  have hfd1 : ∀ z ∈ interiorUnitAnnulus,
      fderiv ℝ v_in z = (fderiv ℝ v (complexInvConj z)).comp (invDerivCLM z) :=
    fun z hz ↦ (hhd1 z hz).fderiv
  have hhd2 : ∀ z ∈ interiorUnitAnnulus, DifferentiableAt ℝ (fderiv ℝ v_in) z ∧
      ∀ m : Fin 2 → ℂ, iteratedFDeriv ℝ 2 v_in z m =
        iteratedFDeriv ℝ 2 v (complexInvConj z) ![invDerivCLM z (m 0), invDerivCLM z (m 1)] +
        fderiv ℝ v (complexInvConj z) ((invSecondCLM z (m 0)) (m 1)) := fun z hz ↦ by
    have hd_A : HasFDerivAt (fun w ↦ fderiv ℝ v (complexInvConj w))
        ((fderiv ℝ (fderiv ℝ v) (complexInvConj z)).comp (invDerivCLM z)) z :=
      (hv_d2 _ (complexInvConj_mem_exterior hz)).hasFDerivAt.comp z
        (hasFDerivAt_complexInvConj (hne0 z hz))
    have hd_B : HasFDerivAt invDerivCLM (invSecondCLM z) z :=
      hasFDerivAt_invDerivCLM (hne0 z hz)
    have hraw := ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).hasFDerivAt.comp z hd_A).clm_apply hd_B
    have hfd_comp := hraw.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_interiorUnitAnnulus.mem_nhds hz) fun w hw ↦ hfd1 w hw)
    refine ⟨hfd_comp.differentiableAt, fun m ↦ ?_⟩
    rw [iteratedFDeriv_two_apply, hfd_comp.fderiv]
    simp [ContinuousLinearMap.compL_apply, iteratedFDeriv_two_apply]
    ring
  set K_α : ℝ := 4 ^ (α : ℝ)
  set P_α : ℝ := 2 ^ (1 - (α : ℝ))
  have hv_in_hol : ∀ z₁ ∈ interiorUnitAnnulus, ∀ z₂ ∈ interiorUnitAnnulus,
      ‖fderiv ℝ v (complexInvConj z₁) - fderiv ℝ v (complexInvConj z₂)‖ ≤
        K_α * H₁ * dist z₁ z₂ ^ (α : ℝ) := fun z₁ hz₁ z₂ hz₂ ↦ by
    rw [← dist_eq_norm]
    exact (hv1_hol _ (complexInvConj_mem_exterior hz₁) _ (complexInvConj_mem_exterior hz₂)).trans
      ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (complexInvConj_lipschitz hz₁ hz₂) hα0.le) hH₁).trans_eq
        (by rw [Real.mul_rpow (by norm_num) dist_nonneg]; dsimp [K_α]; ring))
  have hv2_in_hol : ∀ z₁ ∈ interiorUnitAnnulus, ∀ z₂ ∈ interiorUnitAnnulus,
      ‖iteratedFDeriv ℝ 2 v (complexInvConj z₁) - iteratedFDeriv ℝ 2 v (complexInvConj z₂)‖ ≤
        K_α * H₂ * dist z₁ z₂ ^ (α : ℝ) := fun z₁ hz₁ z₂ hz₂ ↦ by
    rw [← dist_eq_norm]
    exact (hv2_hol _ (complexInvConj_mem_exterior hz₁) _ (complexInvConj_mem_exterior hz₂)).trans
      ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (complexInvConj_lipschitz hz₁ hz₂) hα0.le) hH₂).trans_eq
        (by rw [Real.mul_rpow (by norm_num) dist_nonneg]; dsimp [K_α]; ring))
  refine ⟨fun z hz ↦ (hhd1 z hz).differentiableAt, fun z hz ↦ (hhd2 z hz).1,
    fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ ↦ ?_, fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  · rw [hfd1 z hz]
    exact ((fderiv ℝ v (complexInvConj z)).opNorm_comp_le _).trans
      ((mul_le_mul (hv1_sup _ (complexInvConj_mem_exterior hz)) (invDerivCLM_norm_le hz)
        (norm_nonneg _) hM₁).trans_eq (by ring))
  · rw [dist_eq_norm, hfd1 z₁ hz₁, hfd1 z₂ hz₂,
      show (fderiv ℝ v (complexInvConj z₁)).comp (invDerivCLM z₁) -
        (fderiv ℝ v (complexInvConj z₂)).comp (invDerivCLM z₂) =
        (fderiv ℝ v (complexInvConj z₁) - fderiv ℝ v (complexInvConj z₂)).comp (invDerivCLM z₁) +
        (fderiv ℝ v (complexInvConj z₂)).comp (invDerivCLM z₁ - invDerivCLM z₂) by
          ext h; simp]
    have ht1 : ‖(fderiv ℝ v (complexInvConj z₁) - fderiv ℝ v (complexInvConj z₂)).comp
        (invDerivCLM z₁)‖ ≤ 4 * K_α * H₁ * dist z₁ z₂ ^ (α : ℝ) :=
      ((fderiv ℝ v (complexInvConj z₁) - fderiv ℝ v (complexInvConj z₂)).opNorm_comp_le _).trans
        ((mul_le_mul (hv_in_hol z₁ hz₁ z₂ hz₂) (invDerivCLM_norm_le hz₁) (norm_nonneg _)
          (by positivity)).trans_eq (by ring))
    have ht2 : ‖(fderiv ℝ v (complexInvConj z₂)).comp (invDerivCLM z₁ - invDerivCLM z₂)‖ ≤
        16 * P_α * M₁ * dist z₁ z₂ ^ (α : ℝ) := by
      have hd_lip := (invDerivCLM_lipschitz hz₁ hz₂).trans
        (mul_le_mul_of_nonneg_left (norm_le_two_rpow_interior hα1 hz₁ hz₂) (by norm_num))
      exact ((fderiv ℝ v (complexInvConj z₂)).opNorm_comp_le _).trans
        ((mul_le_mul (hv1_sup _ (complexInvConj_mem_exterior hz₂)) hd_lip (norm_nonneg _)
          hM₁).trans_eq (by dsimp [P_α]; ring))
    exact (norm_add_le _ _).trans (by linarith)
  · refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
    rw [(hhd2 z hz).2 m, Real.norm_eq_abs, Fin.prod_univ_two]
    have hb1 : |iteratedFDeriv ℝ 2 v (complexInvConj z)
        ![invDerivCLM z (m 0), invDerivCLM z (m 1)]| ≤ 16 * M₂ * (‖m 0‖ * ‖m 1‖) := by
      have h1 := (iteratedFDeriv ℝ 2 v (complexInvConj z)).le_opNorm
        ![invDerivCLM z (m 0), invDerivCLM z (m 1)]
      rw [Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      have hm0 : ‖invDerivCLM z (m 0)‖ ≤ 4 * ‖m 0‖ :=
        ((invDerivCLM z).le_opNorm (m 0)).trans
          (mul_le_mul_of_nonneg_right (invDerivCLM_norm_le hz) (norm_nonneg _))
      have hm1 : ‖invDerivCLM z (m 1)‖ ≤ 4 * ‖m 1‖ :=
        ((invDerivCLM z).le_opNorm (m 1)).trans
          (mul_le_mul_of_nonneg_right (invDerivCLM_norm_le hz) (norm_nonneg _))
      exact h1.trans ((mul_le_mul (hv2_sup _ (complexInvConj_mem_exterior hz))
        (mul_le_mul hm0 hm1 (norm_nonneg _) (by positivity))
        (by positivity) hM₂).trans_eq (by ring))
    have hb2 : |fderiv ℝ v (complexInvConj z) ((invSecondCLM z (m 0)) (m 1))| ≤
        16 * M₁ * (‖m 0‖ * ‖m 1‖) := by
      have h1 := (fderiv ℝ v (complexInvConj z)).le_opNorm ((invSecondCLM z (m 0)) (m 1))
      rw [Real.norm_eq_abs] at h1
      have hs : ‖(invSecondCLM z (m 0)) (m 1)‖ ≤ 16 * ‖m 0‖ * ‖m 1‖ :=
        ((invSecondCLM z (m 0)).le_opNorm (m 1)).trans
          (mul_le_mul_of_nonneg_right
            (((invSecondCLM z).le_opNorm (m 0)).trans
              (mul_le_mul_of_nonneg_right (invSecondCLM_norm_le hz) (norm_nonneg _)))
            (norm_nonneg _))
      exact h1.trans ((mul_le_mul (hv1_sup _ (complexInvConj_mem_exterior hz)) hs
        (norm_nonneg _) hM₁).trans_eq (by ring))
    exact (abs_add_le _ _).trans (by linarith)
  · rw [dist_eq_norm]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
    rw [sub_apply, (hhd2 z₁ hz₁).2 m, (hhd2 z₂ hz₂).2 m, Real.norm_eq_abs, Fin.prod_univ_two]
    set A₁ := iteratedFDeriv ℝ 2 v (complexInvConj z₁)
    set A₂ := iteratedFDeriv ℝ 2 v (complexInvConj z₂)
    set B₁ := invDerivCLM z₁; set B₂ := invDerivCLM z₂
    set L₁ := fderiv ℝ v (complexInvConj z₁); set L₂ := fderiv ℝ v (complexInvConj z₂)
    set S₁ := invSecondCLM z₁; set S₂ := invSecondCLM z₂
    have hB1_m0 : ‖B₁ (m 0)‖ ≤ 4 * ‖m 0‖ :=
      (B₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right (invDerivCLM_norm_le hz₁) (norm_nonneg _))
    have hB1_m1 : ‖B₁ (m 1)‖ ≤ 4 * ‖m 1‖ :=
      (B₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right (invDerivCLM_norm_le hz₁) (norm_nonneg _))
    have hB2_m0 : ‖B₂ (m 0)‖ ≤ 4 * ‖m 0‖ :=
      (B₂.le_opNorm _).trans (mul_le_mul_of_nonneg_right (invDerivCLM_norm_le hz₂) (norm_nonneg _))
    have hB2_m1 : ‖B₂ (m 1)‖ ≤ 4 * ‖m 1‖ :=
      (B₂.le_opNorm _).trans (mul_le_mul_of_nonneg_right (invDerivCLM_norm_le hz₂) (norm_nonneg _))
    have hB_diff_norm : ‖B₁ - B₂‖ ≤ 16 * P_α * dist z₁ z₂ ^ (α : ℝ) :=
      (invDerivCLM_lipschitz hz₁ hz₂).trans
        ((mul_le_mul_of_nonneg_left (norm_le_two_rpow_interior hα1 hz₁ hz₂)
          (by norm_num)).trans_eq (by dsimp [P_α]; ring))
    have hS_diff_norm : ‖S₁ - S₂‖ ≤ 96 * P_α * dist z₁ z₂ ^ (α : ℝ) :=
      (invSecondCLM_lipschitz hz₁ hz₂).trans
        ((mul_le_mul_of_nonneg_left (norm_le_two_rpow_interior hα1 hz₁ hz₂)
          (by norm_num)).trans_eq (by dsimp [P_α]; ring))
    have hterm_hess :
        |A₁ ![B₁ (m 0), B₁ (m 1)] - A₂ ![B₂ (m 0), B₂ (m 1)]| ≤
          (16 * K_α * H₂ + 128 * P_α * M₂) * dist z₁ z₂ ^ (α : ℝ) * (‖m 0‖ * ‖m 1‖) := by
      have hid : A₁ ![B₁ (m 0), B₁ (m 1)] - A₂ ![B₂ (m 0), B₂ (m 1)] =
          (A₁ - A₂) ![B₁ (m 0), B₁ (m 1)] +
          A₂ ![(B₁ - B₂) (m 0), B₁ (m 1)] +
          A₂ ![B₂ (m 0), (B₁ - B₂) (m 1)] := by
        have hlin0 : A₂ ![B₁ (m 0), B₁ (m 1)] - A₂ ![B₂ (m 0), B₁ (m 1)] =
            A₂ ![(B₁ - B₂) (m 0), B₁ (m 1)] := by
          have h := A₂.map_update_sub ![B₁ (m 0), B₁ (m 1)] 0 (B₁ (m 0)) (B₂ (m 0))
          have hu1 : Function.update ![B₁ (m 0), B₁ (m 1)] 0 (B₁ (m 0) - B₂ (m 0)) =
              ![(B₁ - B₂) (m 0), B₁ (m 1)] := by ext i; fin_cases i <;> rfl
          have hu2 : Function.update ![B₁ (m 0), B₁ (m 1)] 0 (B₁ (m 0)) =
              ![B₁ (m 0), B₁ (m 1)] := by ext i; fin_cases i <;> rfl
          have hu3 : Function.update ![B₁ (m 0), B₁ (m 1)] 0 (B₂ (m 0)) =
              ![B₂ (m 0), B₁ (m 1)] := by ext i; fin_cases i <;> rfl
          rw [hu1, hu2, hu3] at h
          exact h.symm
        have hlin1 : A₂ ![B₂ (m 0), B₁ (m 1)] - A₂ ![B₂ (m 0), B₂ (m 1)] =
            A₂ ![B₂ (m 0), (B₁ - B₂) (m 1)] := by
          have h := A₂.map_update_sub ![B₂ (m 0), B₁ (m 1)] 1 (B₁ (m 1)) (B₂ (m 1))
          have hu1 : Function.update ![B₂ (m 0), B₁ (m 1)] 1 (B₁ (m 1) - B₂ (m 1)) =
              ![B₂ (m 0), (B₁ - B₂) (m 1)] := by ext i; fin_cases i <;> rfl
          have hu2 : Function.update ![B₂ (m 0), B₁ (m 1)] 1 (B₁ (m 1)) =
              ![B₂ (m 0), B₁ (m 1)] := by ext i; fin_cases i <;> rfl
          have hu3 : Function.update ![B₂ (m 0), B₁ (m 1)] 1 (B₂ (m 1)) =
              ![B₂ (m 0), B₂ (m 1)] := by ext i; fin_cases i <;> rfl
          rw [hu1, hu2, hu3] at h
          exact h.symm
        simp only [sub_apply] at hlin0 hlin1 ⊢
        linarith
      rw [hid]
      have hp1 : |(A₁ - A₂) ![B₁ (m 0), B₁ (m 1)]| ≤
          16 * K_α * H₂ * dist z₁ z₂ ^ (α : ℝ) * (‖m 0‖ * ‖m 1‖) := by
        have h := (A₁ - A₂).le_opNorm ![B₁ (m 0), B₁ (m 1)]
        rw [Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
        exact h.trans ((mul_le_mul (hv2_in_hol z₁ hz₁ z₂ hz₂)
          (mul_le_mul hB1_m0 hB1_m1 (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)).trans_eq (by ring))
      have hp2 : |A₂ ![(B₁ - B₂) (m 0), B₁ (m 1)]| ≤
          64 * P_α * M₂ * dist z₁ z₂ ^ (α : ℝ) * (‖m 0‖ * ‖m 1‖) := by
        have h := A₂.le_opNorm ![(B₁ - B₂) (m 0), B₁ (m 1)]
        rw [Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
        have hd0 : ‖(B₁ - B₂) (m 0)‖ ≤ 16 * P_α * dist z₁ z₂ ^ (α : ℝ) * ‖m 0‖ :=
          ((B₁ - B₂).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hB_diff_norm (norm_nonneg _))
        exact h.trans ((mul_le_mul (hv2_sup _ (complexInvConj_mem_exterior hz₂))
          (mul_le_mul hd0 hB1_m1 (norm_nonneg _) (by positivity))
          (by positivity) hM₂).trans_eq (by ring))
      have hp3 : |A₂ ![B₂ (m 0), (B₁ - B₂) (m 1)]| ≤
          64 * P_α * M₂ * dist z₁ z₂ ^ (α : ℝ) * (‖m 0‖ * ‖m 1‖) := by
        have h := A₂.le_opNorm ![B₂ (m 0), (B₁ - B₂) (m 1)]
        rw [Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
        have hd1 : ‖(B₁ - B₂) (m 1)‖ ≤ 16 * P_α * dist z₁ z₂ ^ (α : ℝ) * ‖m 1‖ :=
          ((B₁ - B₂).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hB_diff_norm (norm_nonneg _))
        exact h.trans ((mul_le_mul (hv2_sup _ (complexInvConj_mem_exterior hz₂))
          (mul_le_mul hB2_m0 hd1 (norm_nonneg _) (by positivity))
          (by positivity) hM₂).trans_eq (by ring))
      exact (abs_add_three _ _ _).trans (by linarith)
    have hterm_sec :
        |L₁ ((S₁ (m 0)) (m 1)) - L₂ ((S₂ (m 0)) (m 1))| ≤
          (16 * K_α * H₁ + 96 * P_α * M₁) * dist z₁ z₂ ^ (α : ℝ) * (‖m 0‖ * ‖m 1‖) := by
      have hid : L₁ ((S₁ (m 0)) (m 1)) - L₂ ((S₂ (m 0)) (m 1)) =
          (L₁ - L₂) ((S₁ (m 0)) (m 1)) + L₂ (((S₁ - S₂) (m 0)) (m 1)) := by
        simp only [sub_apply, map_sub]; ring
      rw [hid]
      have hS1_m : ‖(S₁ (m 0)) (m 1)‖ ≤ 16 * ‖m 0‖ * ‖m 1‖ :=
        ((S₁ (m 0)).le_opNorm (m 1)).trans
          (mul_le_mul_of_nonneg_right
            ((S₁.le_opNorm (m 0)).trans
              (mul_le_mul_of_nonneg_right (invSecondCLM_norm_le hz₁) (norm_nonneg _)))
            (norm_nonneg _))
      have hSd_m : ‖((S₁ - S₂) (m 0)) (m 1)‖ ≤
          96 * P_α * dist z₁ z₂ ^ (α : ℝ) * ‖m 0‖ * ‖m 1‖ :=
        (((S₁ - S₂) (m 0)).le_opNorm (m 1)).trans
          (mul_le_mul_of_nonneg_right
            (((S₁ - S₂).le_opNorm (m 0)).trans
              (mul_le_mul_of_nonneg_right hS_diff_norm (norm_nonneg _)))
            (norm_nonneg _))
      have hq1 : |(L₁ - L₂) ((S₁ (m 0)) (m 1))| ≤
          16 * K_α * H₁ * dist z₁ z₂ ^ (α : ℝ) * (‖m 0‖ * ‖m 1‖) := by
        have h := (L₁ - L₂).le_opNorm ((S₁ (m 0)) (m 1))
        rw [Real.norm_eq_abs] at h
        exact h.trans ((mul_le_mul (hv_in_hol z₁ hz₁ z₂ hz₂) hS1_m (norm_nonneg _)
          (by positivity)).trans_eq (by ring))
      have hq2 : |L₂ (((S₁ - S₂) (m 0)) (m 1))| ≤
          96 * P_α * M₁ * dist z₁ z₂ ^ (α : ℝ) * (‖m 0‖ * ‖m 1‖) := by
        have h := L₂.le_opNorm (((S₁ - S₂) (m 0)) (m 1))
        rw [Real.norm_eq_abs] at h
        exact h.trans ((mul_le_mul (hv1_sup _ (complexInvConj_mem_exterior hz₂)) hSd_m
          (norm_nonneg _) hM₁).trans_eq (by ring))
      exact (abs_add_le _ _).trans (by linarith)
    rw [show (A₁ ![B₁ (m 0), B₁ (m 1)] + L₁ ((S₁ (m 0)) (m 1))) -
        (A₂ ![B₂ (m 0), B₂ (m 1)] + L₂ ((S₂ (m 0)) (m 1))) =
        (A₁ ![B₁ (m 0), B₁ (m 1)] - A₂ ![B₂ (m 0), B₂ (m 1)]) +
        (L₁ ((S₁ (m 0)) (m 1)) - L₂ ((S₂ (m 0)) (m 1))) by ring]
    exact (abs_add_le _ _).trans (by linarith)

private lemma circle_neumann_green_interior_aux {α : ℝ≥0} (hα0 : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) :
    ∃ C > 0, ∀ {r₀ d : ℝ}, 0 < d → d ≤ r₀ →
      ∀ {g : EuclideanSpace ℝ (Fin 2) → ℝ}, IsCircleC1Holder α 0 r₀ g →
        let u_G : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
          r₀ * ∫ τ in (-Real.pi)..Real.pi,
            g (circleParam 0 r₀ τ) * neumannGreenKernel r₀ x (circleParam 0 r₀ τ)
        let Ω_in : Set (EuclideanSpace ℝ (Fin 2)) := annulusSet 0 (r₀ - d / 3) r₀
        let S_r₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 r₀
        ((∀ x ∈ Ω_in, DifferentiableAt ℝ u_G x) ∧
         (∀ x ∈ Ω_in, DifferentiableAt ℝ (fderiv ℝ u_G) x) ∧
         MemHolder α (Ω_in.domRestrict (fderiv ℝ u_G)) ∧
         MemHolder α (Ω_in.domRestrict (iteratedFDeriv ℝ 2 u_G))) ∧
        (supNormOn (fderiv ℝ u_G) Ω_in ≤
          C * (supNormOn g S_r₀ + r₀ ^ (α : ℝ) * holderSeminormOn α g S_r₀) ∧
        c1HolderSeminormOn α u_G Ω_in ≤
          C * (r₀ ^ (-(α : ℝ)) * supNormOn g S_r₀ + holderSeminormOn α g S_r₀) ∧
        supNormOn (iteratedFDeriv ℝ 2 u_G) Ω_in ≤
          C * (r₀⁻¹ * supNormOn g S_r₀ + r₀ ^ ((α : ℝ) - 1) * holderSeminormOn α g S_r₀ +
               supNormOn (circleArcDeriv 0 r₀ g) S_r₀ +
               r₀ ^ (α : ℝ) * holderSeminormOn α (circleArcDeriv 0 r₀ g) S_r₀) ∧
        c2HolderSeminormOn α u_G Ω_in ≤
          C * (r₀ ^ (-1 - (α : ℝ)) * supNormOn g S_r₀ + r₀⁻¹ * holderSeminormOn α g S_r₀ +
               r₀ ^ (-(α : ℝ)) * supNormOn (circleArcDeriv 0 r₀ g) S_r₀ +
               holderSeminormOn α (circleArcDeriv 0 r₀ g) S_r₀)) := by
  obtain ⟨C_ext, hC_ext, hpt⟩ := circle_neumann_green_pointwise_periodic hα0 hα1
  set K_α : ℝ := 4 ^ (α : ℝ)
  set P_α : ℝ := 2 ^ (1 - (α : ℝ))
  set C_in : ℝ := (16 * K_α + 128 * P_α + 16 * K_α + 96 * P_α + 32) * C_ext
  refine ⟨C_in, by dsimp [C_in, K_α, P_α]; positivity, fun {r₀ d} hd hdr₀ {g} hg ↦ ?_⟩
  dsimp only
  have hr₀ : 0 < r₀ := hd.trans_le hdr₀
  obtain ⟨hp, hc, hh⟩ := hg.periodic_profile hα0 hr₀
  obtain ⟨hv_d1_p, hv_d2_p, hf1_p, hf2_p, hf3_p, hf4_p⟩ :=
    hpt zero_lt_one le_rfl hp hc hh
  let v_unit : ℂ → ℝ := fun z ↦
    1 * ∫ τ in (-Real.pi)..Real.pi,
      g (circleParam 0 r₀ τ) * neumannGreenKernel 1 (planeToComplex.symm z) (circleParam 0 1 τ)
  have hmem_p : ∀ z ∈ exteriorUnitAnnulus, planeToComplex.symm z ∈ annulusSet 0 1 (1 + 1) :=
    fun z hz ↦ by
      rw [mem_annulusSet_iff, dist_zero_right, LinearIsometryEquiv.norm_map]
      exact ⟨hz.1, hz.2.trans_eq (by norm_num)⟩
  let P_inv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    planeToComplex.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let u1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    1 * ∫ τ in (-Real.pi)..Real.pi,
      g (circleParam 0 r₀ τ) * neumannGreenKernel 1 y (circleParam 0 1 τ)
  have hv_eq : v_unit = u1 ∘ P_inv := rfl
  have hper_d := periodic_deriv_of_periodic hp (hc.differentiable (by decide))
  set g₀ : ℝ → ℝ := fun τ ↦ g (circleParam 0 r₀ τ)
  set N₁ : ℝ := periodicSupNorm g₀ + periodicHolderSeminorm α g₀
  set N₂ : ℝ := N₁ + periodicSupNorm (deriv g₀) + periodicHolderSeminorm α (deriv g₀)
  have hN1 : 0 ≤ N₁ := add_nonneg (periodicSupNorm_nonneg hp hc.continuous)
    (periodicHolderSeminorm_nonneg α g₀)
  have hN2 : 0 ≤ N₂ := add_nonneg (add_nonneg hN1
    (periodicSupNorm_nonneg hper_d (hc.continuous_deriv le_rfl)))
    (periodicHolderSeminorm_nonneg α (deriv g₀))
  have hN1_le_N2 : N₁ ≤ N₂ := by
    dsimp [N₂]
    linarith [periodicSupNorm_nonneg hper_d (hc.continuous_deriv le_rfl),
      periodicHolderSeminorm_nonneg α (deriv g₀)]
  have hv_d1 : ∀ z ∈ exteriorUnitAnnulus, DifferentiableAt ℝ v_unit z := fun z hz ↦
    (hv_d1_p _ (hmem_p z hz)).comp z P_inv.differentiableAt
  have hv_fd1 : ∀ z ∈ exteriorUnitAnnulus,
      fderiv ℝ v_unit z = (fderiv ℝ u1 (P_inv z)).comp P_inv := fun z hz ↦
    ((hv_d1_p _ (hmem_p z hz)).hasFDerivAt.comp z P_inv.hasFDerivAt).fderiv
  have hv_d2 : ∀ z ∈ exteriorUnitAnnulus, DifferentiableAt ℝ (fderiv ℝ v_unit) z := fun z hz ↦ by
    have hd := (((ContinuousLinearMap.compL ℝ ℂ (EuclideanSpace ℝ (Fin 2)) ℝ).flip
      P_inv).differentiableAt.comp z
      ((hv_d2_p _ (hmem_p z hz)).comp z P_inv.differentiableAt))
    exact hd.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_exteriorUnitAnnulus.mem_nhds hz) hv_fd1)
  have hv_ifd2 : ∀ z ∈ exteriorUnitAnnulus, ∀ m : Fin 2 → ℂ,
      iteratedFDeriv ℝ 2 v_unit z m =
        iteratedFDeriv ℝ 2 u1 (P_inv z) ![P_inv (m 0), P_inv (m 1)] := fun z hz m ↦ by
    have hraw := (((ContinuousLinearMap.compL ℝ ℂ (EuclideanSpace ℝ (Fin 2)) ℝ).flip
      P_inv).hasFDerivAt.comp z ((hv_d2_p _ (hmem_p z hz)).hasFDerivAt.comp z P_inv.hasFDerivAt))
    have hd := hraw.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_exteriorUnitAnnulus.mem_nhds hz) hv_fd1)
    rw [iteratedFDeriv_two_apply, hd.fderiv]
    simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
      iteratedFDeriv_two_apply, ContinuousLinearMap.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rfl
  have hv1_sup : ∀ z ∈ exteriorUnitAnnulus, ‖fderiv ℝ v_unit z‖ ≤ C_ext * N₁ := fun z hz ↦ by
    rw [hv_fd1 z hz]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    exact ((fderiv ℝ u1 (P_inv z)).le_opNorm (P_inv w)).trans (by
      have hnorm : ‖P_inv w‖ = ‖w‖ := LinearIsometryEquiv.norm_map planeToComplex.symm w
      rw [hnorm]
      exact mul_le_mul_of_nonneg_right (hf1_p _ (hmem_p z hz)) (norm_nonneg w))
  have hv1_hol : ∀ z₁ ∈ exteriorUnitAnnulus, ∀ z₂ ∈ exteriorUnitAnnulus,
      dist (fderiv ℝ v_unit z₁) (fderiv ℝ v_unit z₂) ≤
        C_ext * N₁ * dist z₁ z₂ ^ (α : ℝ) := fun z₁ hz₁ z₂ hz₂ ↦ by
    rw [dist_eq_norm, hv_fd1 z₁ hz₁, hv_fd1 z₂ hz₂]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply]
    have h1 := hf2_p _ (hmem_p z₁ hz₁) _ (hmem_p z₂ hz₂)
    rw [Real.one_rpow, mul_one, dist_eq_norm, dist_eq_norm, ← map_sub,
      LinearIsometryEquiv.norm_map, ← Complex.dist_eq] at h1
    exact ((fderiv ℝ u1 (P_inv z₁) - fderiv ℝ u1 (P_inv z₂)).le_opNorm (P_inv w)).trans (by
      have hnorm : ‖P_inv w‖ = ‖w‖ := LinearIsometryEquiv.norm_map planeToComplex.symm w
      rw [hnorm]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg w))
  have hv2_sup : ∀ z ∈ exteriorUnitAnnulus, ‖iteratedFDeriv ℝ 2 v_unit z‖ ≤ C_ext * N₂ :=
    fun z hz ↦ by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
      rw [hv_ifd2 z hz m]
      have h1 := (iteratedFDeriv ℝ 2 u1 (P_inv z)).le_opNorm ![P_inv (m 0), P_inv (m 1)]
      have hp : (∏ i : Fin 2, ‖![P_inv (m 0), P_inv (m 1)] i‖) = ∏ i : Fin 2, ‖m i‖ := by
        simp [Fin.prod_univ_two, P_inv]
      rw [hp] at h1
      have h2 := hf3_p _ (hmem_p z hz); rw [inv_one, mul_one] at h2
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg fun i _ ↦ norm_nonneg _))
  have hv2_hol : ∀ z₁ ∈ exteriorUnitAnnulus, ∀ z₂ ∈ exteriorUnitAnnulus,
      dist (iteratedFDeriv ℝ 2 v_unit z₁) (iteratedFDeriv ℝ 2 v_unit z₂) ≤
        C_ext * N₂ * dist z₁ z₂ ^ (α : ℝ) := fun z₁ hz₁ z₂ hz₂ ↦ by
    rw [dist_eq_norm]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
    rw [sub_apply, hv_ifd2 z₁ hz₁ m, hv_ifd2 z₂ hz₂ m, ← sub_apply]
    have h1 := (iteratedFDeriv ℝ 2 u1 (P_inv z₁) -
      iteratedFDeriv ℝ 2 u1 (P_inv z₂)).le_opNorm ![P_inv (m 0), P_inv (m 1)]
    have hp : (∏ i : Fin 2, ‖![P_inv (m 0), P_inv (m 1)] i‖) = ∏ i : Fin 2, ‖m i‖ := by
      simp [Fin.prod_univ_two, P_inv]
    rw [hp] at h1
    have h2 := hf4_p _ (hmem_p z₁ hz₁) _ (hmem_p z₂ hz₂)
    rw [Real.one_rpow, mul_one, dist_eq_norm, dist_eq_norm, ← map_sub,
      LinearIsometryEquiv.norm_map, ← Complex.dist_eq] at h2
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg fun i _ ↦ norm_nonneg _))
  obtain ⟨hvin_d1, hvin_d2, hvin_1s, hvin_1h, hvin_2s, hvin_2h⟩ :=
    comp_complexInvConj_c2_bounds hα0 hα1 (by positivity) (by positivity)
      (by positivity) (by positivity) hv_d1 hv_d2 hv1_sup hv1_hol hv2_sup hv2_hol
  let Ω_in : Set (EuclideanSpace ℝ (Fin 2)) := annulusSet 0 (r₀ - d / 3) r₀
  have hmem_in : ∀ x ∈ Ω_in, (((r₀⁻¹ : ℝ) : ℂ) * planeToComplex x) ∈ interiorUnitAnnulus :=
    fun x hx ↦ by
      rw [mem_annulusSet_iff, dist_zero_right] at hx
      change 1 / 2 < ‖((r₀⁻¹ : ℝ) : ℂ) * planeToComplex x‖ ∧
        ‖((r₀⁻¹ : ℝ) : ℂ) * planeToComplex x‖ < 1
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le), LinearIsometryEquiv.norm_map]
      refine ⟨?_, ?_⟩
      · have hgt : r₀ / 2 < ‖x‖ := by linarith [hdr₀, hx.1]
        calc (1 / 2 : ℝ) = r₀⁻¹ * (r₀ / 2) := by field_simp [hr₀.ne']
          _ < r₀⁻¹ * ‖x‖ := mul_lt_mul_of_pos_left hgt (inv_pos.mpr hr₀)
      · calc r₀⁻¹ * ‖x‖ < r₀⁻¹ * r₀ := mul_lt_mul_of_pos_left hx.2 (inv_pos.mpr hr₀)
          _ = 1 := inv_mul_cancel₀ hr₀.ne'
  let c_const : ℝ := -(r₀ * Real.pi⁻¹ * Real.log r₀ * ∫ τ in (-Real.pi)..Real.pi, g₀ τ)
  obtain ⟨hd_V_in, hd2_V_in, hb1, hb2, hb3, hb4⟩ := rescaled_annulus_bounds
    (r₁ := 1 / 2) (r₂ := 1) (c₀ := c_const)
    hα0 hr₀ (by norm_num) (by positivity) (by positivity) (by positivity) (by positivity)
    (isOpen_annulusSet_plane 0 (r₀ - d / 3) r₀) hmem_in
    hvin_d1 hvin_d2 hvin_1s hvin_1h hvin_2s hvin_2h
  let u_G : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    r₀ * ∫ τ in (-Real.pi)..Real.pi,
      g₀ τ * neumannGreenKernel r₀ x (circleParam 0 r₀ τ)
  let V_in : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    c_const + r₀ * v_unit (complexInvConj (((r₀⁻¹ : ℝ) : ℂ) * planeToComplex x))
  have hkernel_scale : ∀ x ∈ Ω_in, ∀ τ : ℝ,
      neumannGreenKernel r₀ x (circleParam 0 r₀ τ) =
        -(Real.pi⁻¹ * Real.log r₀) +
        neumannGreenKernel 1
          (P_inv (complexInvConj (((r₀⁻¹ : ℝ) : ℂ) * planeToComplex x)))
          (circleParam 0 1 τ) := fun x hx τ ↦ by
    rw [mem_annulusSet_iff, dist_zero_right] at hx
    have hx_pos : 0 < ‖x‖ := by linarith [hdr₀, hd, hx.1]
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp hx_pos.ne'
    have hinv_eq : P_inv (complexInvConj (((r₀⁻¹ : ℝ) : ℂ) * planeToComplex x)) =
        r₀⁻¹ • sphereInversion r₀ x := by
      rw [← sphereInversion_scale hr₀ x]
      change planeToComplex.symm (((r₀⁻¹ : ℝ) : ℂ) * planeToComplex (sphereInversion r₀ x)) =
        r₀⁻¹ • sphereInversion r₀ x
      rw [← Complex.real_smul, LinearIsometryEquiv.map_smul, LinearIsometryEquiv.symm_apply_apply]
    rw [hinv_eq, ← neumannGreenKernel_sphereInversion_left hr₀.ne' hx_ne]
    set w := sphereInversion r₀ x with hw_def
    have hw_ne : w ≠ 0 := by
      intro hw0; have := sphereInversion_involutive hr₀.ne' hx_ne
      rw [← hw_def, hw0, sphereInversion_def, smul_zero] at this; exact hx_ne this.symm
    have hsw_ne : r₀⁻¹ • w ≠ 0 := smul_ne_zero (inv_ne_zero hr₀.ne') hw_ne
    have hy1 : ‖circleParam 0 1 τ‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (circleParam_mem_sphere 0 zero_le_one τ)
    have hyr : ‖circleParam 0 r₀ τ‖ = r₀ :=
      mem_sphere_zero_iff_norm.mp (circleParam_mem_sphere 0 hr₀.le τ)
    have hw_norm : ‖w‖ = r₀ ^ 2 / ‖x‖ := by
      rw [hw_def, sphereInversion_def, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp [hx_pos.ne']
    have hw_gt : r₀ < ‖w‖ := by
      rw [hw_norm, lt_div_iff₀ hx_pos]; nlinarith [hx.2]
    have hne_r : circleParam 0 r₀ τ ≠ w := fun h ↦ by rw [h] at hyr; linarith
    have hne_1 : circleParam 0 1 τ ≠ r₀⁻¹ • w := fun h ↦ by
      have hn := congrArg norm h
      rw [hy1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le)] at hn
      have : ‖w‖ = r₀ := by field_simp [hr₀.ne'] at hn; linarith
      linarith
    have hscale_cp : circleParam 0 r₀ τ - w = r₀ • (circleParam 0 1 τ - r₀⁻¹ • w) := by
      rw [smul_sub, smul_inv_smul₀ hr₀.ne']
      congr 1
      simp only [circleParam_def, zero_add, ← LinearIsometryEquiv.map_smul, Complex.real_smul]
      push_cast; ring_nf
    have hdiff1_ne : circleParam 0 1 τ - r₀⁻¹ • w ≠ 0 := sub_ne_zero.mpr hne_1
    rw [neumannGreenKernel_on_sphere hr₀ hw_ne hyr hne_r,
      neumannGreenKernel_on_sphere zero_lt_one hsw_ne hy1 hne_1,
      hscale_cp, norm_smul, norm_smul, Real.norm_of_nonneg hr₀.le,
      Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le),
      Real.log_mul hr₀.ne' (norm_ne_zero_iff.mpr hdiff1_ne),
      Real.log_mul (inv_pos.mpr hr₀).ne' (norm_ne_zero_iff.mpr hw_ne),
      Real.log_inv, Real.log_one]
    ring
  have hev : ∀ x ∈ Ω_in, u_G =ᶠ[𝓝 x] V_in := fun x hx ↦
    Filter.eventuallyEq_of_mem ((isOpen_annulusSet_plane 0 (r₀ - d / 3) r₀).mem_nhds hx)
      fun y hy ↦ by
        let q_y : EuclideanSpace ℝ (Fin 2) :=
          P_inv (complexInvConj (((r₀⁻¹ : ℝ) : ℂ) * planeToComplex y))
        have hqy_mem : complexInvConj (((r₀⁻¹ : ℝ) : ℂ) * planeToComplex y) ∈
            exteriorUnitAnnulus :=
          complexInvConj_mem_exterior (hmem_in y hy)
        have hqy_gt1 : 1 < ‖q_y‖ := by
          change 1 < ‖planeToComplex.symm (complexInvConj (((r₀⁻¹ : ℝ) : ℂ) * planeToComplex y))‖
          rw [LinearIsometryEquiv.norm_map]
          exact hqy_mem.1
        have hqy_ne0 : q_y ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hqy_gt1).ne'
        have hcp1_cont : Continuous (circleParam 0 1) := by
          rw [funext (circleParam_def 0 1)]; fun_prop
        have hk_cont : Continuous (fun τ : ℝ ↦ neumannGreenKernel 1 q_y (circleParam 0 1 τ)) := by
          have heq_k : (fun τ : ℝ ↦ neumannGreenKernel 1 q_y (circleParam 0 1 τ)) =
              fun τ : ℝ ↦ -(Real.pi⁻¹) * Real.log ‖circleParam 0 1 τ - q_y‖ +
                (2 * Real.pi)⁻¹ * Real.log ‖q_y‖ +
                (-(2 * Real.pi)⁻¹ * Real.log 1 + (4 * Real.pi)⁻¹) := funext fun τ ↦ by
            have hy1 : ‖circleParam 0 1 τ‖ = 1 :=
              mem_sphere_zero_iff_norm.mp (circleParam_mem_sphere 0 zero_le_one τ)
            have hne1 : circleParam 0 1 τ ≠ q_y := fun h ↦ by rw [h] at hy1; linarith
            exact neumannGreenKernel_on_sphere zero_lt_one hqy_ne0 hy1 hne1
          rw [heq_k]
          refine ((continuous_const.mul (Continuous.log (hcp1_cont.sub continuous_const).norm
            fun τ ↦ ?_)).add continuous_const).add continuous_const
          have hy1 : ‖circleParam 0 1 τ‖ = 1 :=
            mem_sphere_zero_iff_norm.mp (circleParam_mem_sphere 0 zero_le_one τ)
          have h := norm_sub_norm_le q_y (circleParam 0 1 τ)
          rw [hy1, ← norm_sub_rev] at h
          dsimp only [Pi.sub_apply]
          exact ne_of_gt (by linarith)
        have hsplit : ∀ τ : ℝ, g₀ τ * neumannGreenKernel r₀ y (circleParam 0 r₀ τ) =
            g₀ τ * (-(Real.pi⁻¹ * Real.log r₀)) +
              g₀ τ * neumannGreenKernel 1 q_y (circleParam 0 1 τ) := fun τ ↦ by
          rw [hkernel_scale y hy τ, mul_add]
        change r₀ * (∫ τ in (-Real.pi)..Real.pi,
            g₀ τ * neumannGreenKernel r₀ y (circleParam 0 r₀ τ)) =
          c_const + r₀ * (1 * ∫ τ in (-Real.pi)..Real.pi,
            g₀ τ * neumannGreenKernel 1 q_y (circleParam 0 1 τ))
        rw [one_mul]
        have hint1 : IntervalIntegrable (fun τ ↦ g₀ τ * -(Real.pi⁻¹ * Real.log r₀))
            volume (-Real.pi) Real.pi :=
          (hc.continuous.mul_const _).intervalIntegrable _ _
        have hint2 : IntervalIntegrable
            (fun τ ↦ g₀ τ * neumannGreenKernel 1 q_y (circleParam 0 1 τ))
            volume (-Real.pi) Real.pi :=
          (Continuous.mul hc.continuous hk_cont).intervalIntegrable _ _
        simp_rw [hsplit]
        rw [intervalIntegral.integral_add hint1 hint2,
          intervalIntegral.integral_mul_const]
        dsimp only [c_const]
        ring
  have hfd1_eq : ∀ x ∈ Ω_in, fderiv ℝ u_G x = fderiv ℝ V_in x := fun x hx ↦ (hev x hx).fderiv_eq
  have hfd2_eq : ∀ x ∈ Ω_in, iteratedFDeriv ℝ 2 u_G x = iteratedFDeriv ℝ 2 V_in x :=
    fun x hx ↦ by
      have hev1 : fderiv ℝ u_G =ᶠ[𝓝 x] fderiv ℝ V_in :=
        Filter.eventuallyEq_of_mem ((isOpen_annulusSet_plane 0 (r₀ - d / 3) r₀).mem_nhds hx)
          fun y hy ↦ (hev y hy).fderiv_eq
      ext m; rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hev1.fderiv_eq]
  have hK_pos : 0 ≤ K_α := by dsimp [K_α]; positivity
  have hP_pos : 0 ≤ P_α := by dsimp [P_α]; positivity
  have hc1 : 4 * (C_ext * N₁) ≤ C_in * N₁ := by
    have : (4 : ℝ) ≤ 16 * K_α + 128 * P_α + 16 * K_α + 96 * P_α + 32 := by linarith
    calc 4 * (C_ext * N₁) = 4 * C_ext * N₁ := by ring
      _ ≤ C_in * N₁ := by dsimp [C_in]; gcongr
  have hc2 : 4 * K_α * (C_ext * N₁) + 16 * P_α * (C_ext * N₁) ≤ C_in * N₁ := by
    have : 4 * K_α + 16 * P_α ≤ 16 * K_α + 128 * P_α + 16 * K_α + 96 * P_α + 32 := by linarith
    calc 4 * K_α * (C_ext * N₁) + 16 * P_α * (C_ext * N₁)
        = (4 * K_α + 16 * P_α) * C_ext * N₁ := by ring
      _ ≤ C_in * N₁ := by dsimp [C_in]; gcongr
  have hc3 : 16 * (C_ext * N₂) + 16 * (C_ext * N₁) ≤ C_in * N₂ := by
    have h1 : 16 * (C_ext * N₁) ≤ 16 * (C_ext * N₂) := by gcongr
    have h2 : (32 : ℝ) ≤ 16 * K_α + 128 * P_α + 16 * K_α + 96 * P_α + 32 := by linarith
    calc 16 * (C_ext * N₂) + 16 * (C_ext * N₁) ≤ 32 * C_ext * N₂ := by linarith
      _ ≤ C_in * N₂ := by dsimp [C_in]; gcongr
  have hc4 : 16 * K_α * (C_ext * N₂) + 128 * P_α * (C_ext * N₂) +
      16 * K_α * (C_ext * N₁) + 96 * P_α * (C_ext * N₁) ≤ C_in * N₂ := by
    have h1 : 16 * K_α * (C_ext * N₁) ≤ 16 * K_α * (C_ext * N₂) := by gcongr
    have h2 : 96 * P_α * (C_ext * N₁) ≤ 96 * P_α * (C_ext * N₂) := by gcongr
    have h3 : 16 * K_α + 128 * P_α + 16 * K_α + 96 * P_α ≤
        16 * K_α + 128 * P_α + 16 * K_α + 96 * P_α + 32 := by linarith
    calc 16 * K_α * (C_ext * N₂) + 128 * P_α * (C_ext * N₂) +
            16 * K_α * (C_ext * N₁) + 96 * P_α * (C_ext * N₁)
        ≤ (16 * K_α + 128 * P_α + 16 * K_α + 96 * P_α) * C_ext * N₂ := by linarith
      _ ≤ C_in * N₂ := by dsimp [C_in]; gcongr
  have hΩ_ne : Ω_in.Nonempty :=
    nonempty_annulusSet_plane (by linarith [hdr₀, hd]) (by linarith)
  have hd1_inc : ∀ x ∈ Ω_in, ∀ y ∈ Ω_in,
      dist (fderiv ℝ u_G x) (fderiv ℝ u_G y) ≤
        C_in * r₀ ^ (-(α : ℝ)) * N₁ * dist x y ^ (α : ℝ) := fun x hx y hy ↦ by
    rw [hfd1_eq x hx, hfd1_eq y hy]
    exact (hb2 x hx y hy).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hc2 (Real.rpow_nonneg hr₀.le _)).trans_eq (by ring))
      (Real.rpow_nonneg dist_nonneg _))
  have hd2_inc : ∀ x ∈ Ω_in, ∀ y ∈ Ω_in,
      dist (iteratedFDeriv ℝ 2 u_G x) (iteratedFDeriv ℝ 2 u_G y) ≤
        C_in * r₀ ^ (-1 - (α : ℝ)) * N₂ * dist x y ^ (α : ℝ) := fun x hx y hy ↦ by
    rw [hfd2_eq x hx, hfd2_eq y hy]
    exact (hb4 x hx y hy).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hc4 (Real.rpow_nonneg hr₀.le _)).trans_eq (by ring))
      (Real.rpow_nonneg dist_nonneg _))
  have hd1_sup : ∀ x ∈ Ω_in, ‖fderiv ℝ u_G x‖ ≤ C_in * N₁ := fun x hx ↦ by
    rw [hfd1_eq x hx]; exact (hb1 x hx).trans hc1
  have hd2_sup : ∀ x ∈ Ω_in, ‖iteratedFDeriv ℝ 2 u_G x‖ ≤ C_in * r₀⁻¹ * N₂ := fun x hx ↦ by
    rw [hfd2_eq x hx]
    exact (hb3 x hx).trans
      ((mul_le_mul_of_nonneg_left hc3 (inv_nonneg.mpr hr₀.le)).trans_eq (by ring))
  have hper_bnds := c2_bounds_of_pointwise hΩ_ne (by positivity) (by positivity)
    hd1_sup hd1_inc hd2_sup hd2_inc
  refine ⟨⟨fun x hx ↦ (hev x hx).differentiableAt_iff.mpr (hd_V_in x hx),
    fun x hx ↦ (Filter.eventuallyEq_of_mem ((isOpen_annulusSet_plane 0 (r₀ - d / 3) r₀).mem_nhds hx)
      hfd1_eq).differentiableAt_iff.mpr (hd2_V_in x hx),
    ⟨_, holderWith_of_dist_bound (M := C_in * r₀ ^ (-(α : ℝ)) * N₁) (by positivity) fun x y ↦ by
      simpa [Subtype.dist_eq] using hd1_inc x.1 x.2 y.1 y.2⟩,
    ⟨_, holderWith_of_dist_bound (M := C_in * r₀ ^ (-1 - (α : ℝ)) * N₂) (by positivity)
      fun x y ↦ by simpa [Subtype.dist_eq] using hd2_inc x.1 x.2 y.1 y.2⟩⟩,
    spherical_c2_bounds_of_periodic hα0 hα1 hr₀ (by dsimp [C_in, K_α, P_α]; positivity) hg
      fun _ _ _ ↦ hper_bnds⟩

/-- **Proposition 5.11** (`prop16`, lines 1080–1086 of `holder1906.tex`): rescaled `C^{2,α}`
bounds on the interior collar `B(0, r₀) \ \overline{B(0, r₀ - d / 3)}` (`0 < d ≤ r₀`) for the
outer-circle Neumann Green layer potential
`u_G(x) = r₀ ∫_{-π}^{π} g(r₀ e^{iτ}) G_N(x, r₀ e^{iτ}) dτ`. -/
theorem circle_neumann_green_bounds_interior {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ C > 0, ∀ {r₀ d : ℝ}, 0 < d → d ≤ r₀ →
      ∀ {g : EuclideanSpace ℝ (Fin 2) → ℝ}, IsCircleC1Holder α 0 r₀ g →
        let u_G : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
          r₀ * ∫ τ in (-Real.pi)..Real.pi,
            g (circleParam 0 r₀ τ) * neumannGreenKernel r₀ x (circleParam 0 r₀ τ)
        let Ω_in : Set (EuclideanSpace ℝ (Fin 2)) := annulusSet 0 (r₀ - d / 3) r₀
        let S_r₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 r₀
        supNormOn (fderiv ℝ u_G) Ω_in ≤
          C * (supNormOn g S_r₀ + r₀ ^ (α : ℝ) * holderSeminormOn α g S_r₀) ∧
        c1HolderSeminormOn α u_G Ω_in ≤
          C * (r₀ ^ (-(α : ℝ)) * supNormOn g S_r₀ + holderSeminormOn α g S_r₀) ∧
        supNormOn (iteratedFDeriv ℝ 2 u_G) Ω_in ≤
          C * (r₀⁻¹ * supNormOn g S_r₀ + r₀ ^ ((α : ℝ) - 1) * holderSeminormOn α g S_r₀ +
               supNormOn (circleArcDeriv 0 r₀ g) S_r₀ +
               r₀ ^ (α : ℝ) * holderSeminormOn α (circleArcDeriv 0 r₀ g) S_r₀) ∧
        c2HolderSeminormOn α u_G Ω_in ≤
          C * (r₀ ^ (-1 - (α : ℝ)) * supNormOn g S_r₀ + r₀⁻¹ * holderSeminormOn α g S_r₀ +
               r₀ ^ (-(α : ℝ)) * supNormOn (circleArcDeriv 0 r₀ g) S_r₀ +
               holderSeminormOn α (circleArcDeriv 0 r₀ g) S_r₀) := by
  obtain ⟨C, hC, haux⟩ := circle_neumann_green_interior_aux hα0 hα1
  exact ⟨C, hC, fun {_ _} hd hdr₀ {_} hg ↦ (haux hd hdr₀ hg).2⟩

/-- Differentiability and `α`-Hölder membership on `Ω_in = annulusSet 0 (r₀ - d / 3) r₀` for the
outer-circle Neumann Green layer potential of Proposition 5.11 (`prop16`). -/
theorem regular_circle_neumann_green_interior {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {r₀ d : ℝ} (hd : 0 < d) (hdr₀ : d ≤ r₀)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : IsCircleC1Holder α 0 r₀ g) :
    let u_G : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      r₀ * ∫ τ in (-Real.pi)..Real.pi,
        g (circleParam 0 r₀ τ) * neumannGreenKernel r₀ x (circleParam 0 r₀ τ)
    let Ω_in : Set (EuclideanSpace ℝ (Fin 2)) := annulusSet 0 (r₀ - d / 3) r₀
    (∀ x ∈ Ω_in, DifferentiableAt ℝ u_G x) ∧
    (∀ x ∈ Ω_in, DifferentiableAt ℝ (fderiv ℝ u_G) x) ∧
    MemHolder α (Ω_in.domRestrict (fderiv ℝ u_G)) ∧
    MemHolder α (Ω_in.domRestrict (iteratedFDeriv ℝ 2 u_G)) := by
  obtain ⟨_, _, haux⟩ := circle_neumann_green_interior_aux hα0 hα1
  exact (haux hd hdr₀ hg).1

end Papers.arxiv_1906_09110
