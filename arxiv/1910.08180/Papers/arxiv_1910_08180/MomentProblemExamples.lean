module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sama Arjika, Manuel Calixto, Julio
   Guerrero, "Quantum statistical properties of multiphoton hypergeometric coherent states and
   the discrete circle representation", arXiv:1910.08180 (v1), https://arxiv.org/abs/1910.08180,
   DOI: https://doi.org/10.1063/1.5099683. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_1910_08180.NonlinearOscillator

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Planar Lebesgue Resolution of the Identity and the Moment Problem

This module formalizes the general planar resolution-of-the-identity framework from Section II.A
(Eqs. 9--10) of Arjika--Calixto--Guerrero (`arXiv:1910.08180v1`) under standard Lean axioms.
Explicit moment-weight realizations (canonical, Perelomov $SU(1,1)$, Barut--Girardello $SU(1,1)$,
confluent), sharpness counterexamples, Section II.A specializations, and Appendix A circle states
are in companion modules (`MomentWeightExamples`, etc.).

## Main declarations

* `Papers.arxiv_1910_08180.planarMomentDomain`: radial planar domain
  $D_I = \{z \in \mathbb{C} \mid |z|^2 \in I\}$.
* `Papers.arxiv_1910_08180.integrableOn_planar_angular_moment`,
  `Papers.arxiv_1910_08180.integral_planar_angular_moment`: polar-coordinate integrability and
  angular-mode orthogonality $\int_{D_I} w(|z|^2) \bar{z}^m z^k\,d^2 z = \pi\delta_{mk}\int_I
  w(x) x^m\,dx$.
* `Papers.arxiv_1910_08180.inner_resolutionOfIdentity_of_moment_eq`: **Forward Klauder--Penson
  resolution theorem** deriving the Hilbert-space resolution of the identity on
  `BosonicFockSpace` from a nonnegative Lebesgue moment weight $\int_I w(x) x^n\,dx =
  {}_p\rho_q(n)$.
* `Papers.arxiv_1910_08180.moment_eq_of_inner_resolutionOfIdentity`: **Converse Klauder--Penson
  resolution theorem** recovering the moment equations from the resolution of the identity on
  number kets $|n\rangle$.

## Source correspondence

* Section II.A, Eqs. (9)--(10) (`arXiv:1910.08180v1`): `planarMomentDomain`,
  `integrableOn_planar_angular_moment`, `integral_planar_angular_moment`,
  `inner_resolutionOfIdentity_of_moment_eq`, `moment_eq_of_inner_resolutionOfIdentity`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_1910_08180

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate BigOperators InnerProductSpace Real ENNReal

/-! ### 1. Planar Lebesgue Resolution of the Identity and the Moment Problem -/

/-- Canonical radial planar domain in $\mathbb{C}$ associated with $I \subseteq (0, \infty)$:
$D_I = \{z \in \mathbb{C} \mid |z|^2 \in I\}$. -/
def planarMomentDomain (I : Set ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ ^ 2 ∈ I}

/-- Unfolding characterization of `planarMomentDomain`. -/
theorem planarMomentDomain_def (I : Set ℝ) :
    planarMomentDomain I = {z : ℂ | ‖z‖ ^ 2 ∈ I} := rfl

/-- Membership in `planarMomentDomain I` is determined by `‖z‖ ^ 2 ∈ I`. -/
@[simp, grind =]
theorem mem_planarMomentDomain_iff (I : Set ℝ) (z : ℂ) :
    z ∈ planarMomentDomain I ↔ ‖z‖ ^ 2 ∈ I := Iff.rfl

/-- Measurability of `planarMomentDomain I` for a measurable radial set `I`. -/
theorem measurableSet_planarMomentDomain {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet (planarMomentDomain I) :=
  hI.preimage (continuous_norm.pow 2).measurable

/-- Planar phase rotation `z ↦ z * exp(i θ)` preserves membership in `planarMomentDomain I`. -/
theorem mem_planarMomentDomain_mul_exp_I_iff (I : Set ℝ) (z : ℂ) (θ : ℝ) :
    z * Complex.exp (Complex.I * θ) ∈ planarMomentDomain I ↔ z ∈ planarMomentDomain I := by
  have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I θ
  simp [mem_planarMomentDomain_iff, hexp]

/-- Planar phase rotation `z ↦ z * exp(i θ)` preserves Lebesgue `volume` on $\mathbb{C}$. -/
theorem measurePreserving_mul_exp_I (θ : ℝ) :
    MeasurePreserving (fun z : ℂ ↦ z * Complex.exp (Complex.I * θ)) volume volume := by
  have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I θ
  let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z ↦ z * Complex.exp (Complex.I * θ)
      invFun := fun z ↦ z * Complex.exp (-(Complex.I * θ))
      map_add' := fun x y ↦ add_mul x y _
      map_smul' := fun c x ↦ by simp [Complex.real_smul, mul_assoc]
      left_inv := fun z ↦ by
        dsimp only
        rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      right_inv := fun z ↦ by
        dsimp only
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      norm_map' := fun z ↦ by
        change ‖z * Complex.exp (Complex.I * ↑θ)‖ = ‖z‖
        rw [norm_mul, hexp, mul_one] }
  exact rot.measurePreserving

private lemma polarCoord_symm_eq_exp (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * Complex.exp (Complex.I * p.2) := by
  rw [Complex.polarCoord_symm_apply, mul_comm Complex.I (p.2 : ℂ), Complex.exp_mul_I]
  push_cast
  rfl

private lemma integrable_comp_polarCoord_symm_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℂ → E} :
    Integrable f ↔
      IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • f (Complex.polarCoord.symm p))
        polarCoord.target := by
  let g : ℝ × ℝ → E := f ∘ Complex.measurableEquivRealProd.symm
  have h1 : Integrable f ↔ Integrable g :=
    ((Complex.volume_preserving_equiv_real_prod.symm).integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).symm
  rw [h1, ← integrableOn_univ]
  rw [integrableOn_congr_set_ae polarCoord_source_ae_eq_univ.symm,
    ← polarCoord.symm_image_target_eq_source,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      polarCoord.open_target.measurableSet
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      polarCoord.symm.injOn g]
  refine integrableOn_congr_fun (fun p hp ↦ ?_) polarCoord.open_target.measurableSet
  rw [det_fderivPolarCoordSymm, abs_of_pos hp.1]
  rfl

private lemma integrableOn_planarMomentDomain_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Set ℝ} (hI : MeasurableSet I) {f : ℂ → E} :
    IntegrableOn f (planarMomentDomain I) ↔
      IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • f (Complex.polarCoord.symm p))
        ({r : ℝ | 0 < r ∧ r ^ 2 ∈ I} ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hS := measurableSet_planarMomentDomain hI
  set E_rad : Set ℝ := {r : ℝ | 0 < r ∧ r ^ 2 ∈ I}
  have hE_meas : MeasurableSet E_rad :=
    measurableSet_Ioi.inter (hI.preimage (continuous_pow 2).measurable)
  rw [← integrable_indicator_iff hS, integrable_comp_polarCoord_symm_iff,
    ← integrable_indicator_iff polarCoord.open_target.measurableSet,
    ← integrable_indicator_iff (hE_meas.prod measurableSet_Ioo)]
  refine integrable_congr (Eventually.of_forall fun p ↦ ?_)
  by_cases hp : p ∈ polarCoord.target
  · have hmem : Complex.polarCoord.symm p ∈ planarMomentDomain I ↔
        p ∈ E_rad ×ˢ Ioo (-Real.pi) Real.pi := by
      simp only [mem_planarMomentDomain_iff, Complex.norm_polarCoord_symm, sq_abs, mem_prod,
        E_rad, Set.mem_ofPred_eq]
      rw [polarCoord_target] at hp
      exact ⟨fun h ↦ ⟨⟨hp.1, h⟩, hp.2⟩, fun h ↦ h.1.2⟩
    by_cases hpE : p ∈ E_rad ×ˢ Ioo (-Real.pi) Real.pi
    · have hc := hmem.mpr hpE
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hpE, Set.indicator_of_mem hc]
    · have hnot : Complex.polarCoord.symm p ∉ planarMomentDomain I := fun hc ↦ hpE (hmem.mp hc)
      rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hpE, Set.indicator_of_notMem hnot,
        smul_zero]
  · have hpE : p ∉ E_rad ×ˢ Ioo (-Real.pi) Real.pi := by
      intro hc
      apply hp
      rw [polarCoord_target]
      exact ⟨hc.1.1, hc.2⟩
    rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hpE]

private lemma setIntegral_planarMomentDomain_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Set ℝ} (hI : MeasurableSet I) (f : ℂ → E) :
    ∫ z in planarMomentDomain I, f z =
      ∫ p in {r : ℝ | 0 < r ∧ r ^ 2 ∈ I} ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 • f (Complex.polarCoord.symm p) := by
  have hS := measurableSet_planarMomentDomain hI
  set E_rad : Set ℝ := {r : ℝ | 0 < r ∧ r ^ 2 ∈ I}
  have hE_meas : MeasurableSet E_rad :=
    measurableSet_Ioi.inter (hI.preimage (continuous_pow 2).measurable)
  rw [← integral_indicator hS, ← Complex.integral_comp_polarCoord_symm,
    ← integral_indicator polarCoord.open_target.measurableSet,
    ← integral_indicator (hE_meas.prod measurableSet_Ioo)]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  by_cases hp : p ∈ polarCoord.target
  · have hmem : Complex.polarCoord.symm p ∈ planarMomentDomain I ↔
        p ∈ E_rad ×ˢ Ioo (-Real.pi) Real.pi := by
      simp only [mem_planarMomentDomain_iff, Complex.norm_polarCoord_symm, sq_abs, mem_prod,
        E_rad, Set.mem_ofPred_eq]
      rw [polarCoord_target] at hp
      exact ⟨fun h ↦ ⟨⟨hp.1, h⟩, hp.2⟩, fun h ↦ h.1.2⟩
    by_cases hpE : p ∈ E_rad ×ˢ Ioo (-Real.pi) Real.pi
    · have hc := hmem.mpr hpE
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hpE, Set.indicator_of_mem hc]
    · have hnot : Complex.polarCoord.symm p ∉ planarMomentDomain I := fun hc ↦ hpE (hmem.mp hc)
      rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hpE, Set.indicator_of_notMem hnot,
        smul_zero]
  · have hpE : p ∉ E_rad ×ˢ Ioo (-Real.pi) Real.pi := by
      intro hc
      apply hp
      rw [polarCoord_target]
      exact ⟨hc.1.1, hc.2⟩
    rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hpE]

private lemma setLIntegral_planarMomentDomain_eq {I : Set ℝ} (hI : MeasurableSet I)
    (f : ℂ → ℝ≥0∞) :
    ∫⁻ z in planarMomentDomain I, f z =
      ∫⁻ p in {r : ℝ | 0 < r ∧ r ^ 2 ∈ I} ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * f (Complex.polarCoord.symm p) := by
  have hS := measurableSet_planarMomentDomain hI
  set E_rad : Set ℝ := {r : ℝ | 0 < r ∧ r ^ 2 ∈ I}
  have hE_meas : MeasurableSet E_rad :=
    measurableSet_Ioi.inter (hI.preimage (continuous_pow 2).measurable)
  rw [← lintegral_indicator hS, ← Complex.lintegral_comp_polarCoord_symm,
    ← lintegral_indicator polarCoord.open_target.measurableSet,
    ← lintegral_indicator (hE_meas.prod measurableSet_Ioo)]
  refine lintegral_congr fun p ↦ ?_
  by_cases hp : p ∈ polarCoord.target
  · have hmem : Complex.polarCoord.symm p ∈ planarMomentDomain I ↔
        p ∈ E_rad ×ˢ Ioo (-Real.pi) Real.pi := by
      simp only [mem_planarMomentDomain_iff, Complex.norm_polarCoord_symm, sq_abs, mem_prod,
        E_rad, mem_ofPred_eq]
      rw [polarCoord_target] at hp
      exact ⟨fun h ↦ ⟨⟨hp.1, h⟩, hp.2⟩, fun h ↦ h.1.2⟩
    by_cases hpE : p ∈ E_rad ×ˢ Ioo (-Real.pi) Real.pi
    · have hc := hmem.mpr hpE
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hpE, Set.indicator_of_mem hc, smul_eq_mul]
    · have hnot : Complex.polarCoord.symm p ∉ planarMomentDomain I := fun hc ↦ hpE (hmem.mp hc)
      rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hpE, Set.indicator_of_notMem hnot,
        smul_zero]
  · have hpE : p ∉ E_rad ×ˢ Ioo (-Real.pi) Real.pi := by
      intro hc
      apply hp
      rw [polarCoord_target]
      exact ⟨hc.1.1, hc.2⟩
    rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hpE]

private lemma sq_image_radialSet {I : Set ℝ} (hI_pos : I ⊆ Ioi 0) :
    (fun r : ℝ ↦ r ^ 2) '' {r : ℝ | 0 < r ∧ r ^ 2 ∈ I} = I := by
  ext x
  simp only [mem_image, mem_ofPred_eq]
  refine ⟨fun ⟨r, ⟨_, hrI⟩, hr⟩ ↦ hr ▸ hrI, fun hxI ↦ ?_⟩
  have hxpos : 0 < x := hI_pos hxI
  refine ⟨Real.sqrt x, ⟨Real.sqrt_pos.mpr hxpos, ?_⟩, Real.sq_sqrt hxpos.le⟩
  rwa [Real.sq_sqrt hxpos.le]

private lemma monotoneOn_sq_radialSet (I : Set ℝ) :
    MonotoneOn (fun r : ℝ ↦ r ^ 2) {r : ℝ | 0 < r ∧ r ^ 2 ∈ I} :=
  fun _ ha _ _ hab ↦ pow_le_pow_left₀ ha.1.le hab 2

private lemma hasDerivWithinAt_sq_radialSet (I : Set ℝ) :
    ∀ r ∈ {r : ℝ | 0 < r ∧ r ^ 2 ∈ I},
      HasDerivWithinAt (fun u : ℝ ↦ u ^ 2) (2 * r) {r : ℝ | 0 < r ∧ r ^ 2 ∈ I} r :=
  fun r _ ↦ ((hasDerivAt_pow 2 r).congr_deriv (by ring)).hasDerivWithinAt

private lemma integral_Ioo_exp_int_mul_I (n : ℤ) :
    ∫ θ in Ioo (-Real.pi) Real.pi, Complex.exp (Complex.I * (n : ℂ) * θ) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hn
  · subst hn
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero]
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), Complex.real_smul, mul_one]
    push_cast
    ring
  · rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    have hc : Complex.I * (n : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    let F : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (n : ℂ) * θ) / (Complex.I * (n : ℂ))
    have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (n : ℂ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun u : ℝ ↦ Complex.I * (n : ℂ) * (u : ℂ))
          (Complex.I * (n : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (n : ℂ))
      exact (h1.cexp.div_const (Complex.I * (n : ℂ))).congr_deriv (mul_div_cancel_right₀ _ hc)
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * θ))
        volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (Complex.I * (n : ℂ) * θ)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    have hper : Complex.exp (Complex.I * (n : ℂ) * Real.pi) =
        Complex.exp (Complex.I * (n : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨n, ?_⟩
      push_cast
      ring
    rw [hper, sub_self]

private lemma integrableOn_planar_polar_prod {I : Set ℝ} (hI : MeasurableSet I)
    (hI_pos : I ⊆ Ioi 0) {g : ℝ → ℂ} (hg_meas : AEStronglyMeasurable g (volume.restrict I))
    {m k : ℕ} (hg_int : IntegrableOn (fun x : ℝ ↦ ‖g x‖ * x ^ (((m + k : ℕ) : ℝ) / 2)) I) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ (p.1 • (g (p.1 ^ 2) * (p.1 : ℂ) ^ (m + k))) *
        Complex.exp (Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * p.2))
      ({r : ℝ | 0 < r ∧ r ^ 2 ∈ I} ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hg_cpx : IntegrableOn
      (fun x : ℝ ↦ g x * ((x ^ (((m + k : ℕ) : ℝ) / 2) : ℝ) : ℂ)) I := by
    refine ⟨hg_meas.mul ?_, ?_⟩
    · exact (Complex.continuous_ofReal.measurable.comp
        (measurable_id.pow_const _)).aestronglyMeasurable
    · rw [← hasFiniteIntegral_norm_iff]
      refine hg_int.2.congr ?_
      filter_upwards [ae_restrict_mem hI] with x hx
      have hxpos : 0 < x := hI_pos hx
      symm
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)]
  set E_rad : Set ℝ := {r : ℝ | 0 < r ∧ r ^ 2 ∈ I}
  have hE_meas : MeasurableSet E_rad :=
    measurableSet_Ioi.inter (hI.preimage (continuous_pow 2).measurable)
  rw [← sq_image_radialSet hI_pos,
    integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn hE_meas
      (hasDerivWithinAt_sq_radialSet I) (monotoneOn_sq_radialSet I)] at hg_cpx
  have hrad_int : IntegrableOn (fun r : ℝ ↦ r • (g (r ^ 2) * (r : ℂ) ^ (m + k))) E_rad := by
    have hhalf : IntegrableOn (fun r : ℝ ↦
        (1 / 2 : ℝ) • ((2 * r) • (g (r ^ 2) * (((r ^ 2 : ℝ) ^ (((m + k : ℕ) : ℝ) / 2) : ℝ) : ℂ))))
        E_rad := hg_cpx.smul (1 / 2 : ℝ)
    refine hhalf.congr_fun (fun r hr ↦ ?_) hE_meas
    have hr_pow : ((r ^ 2 : ℝ) ^ (((m + k : ℕ) : ℝ) / 2) : ℝ) = r ^ (m + k) := by
      have hexp : ((2 : ℕ) : ℝ) * (((m + k : ℕ) : ℝ) / 2) = ((m + k : ℕ) : ℝ) := by
        push_cast; ring
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.1.le, hexp, Real.rpow_natCast]
    dsimp only
    rw [smul_smul, hr_pow, Complex.ofReal_pow]
    congr 1
    ring
  have hang_int : IntegrableOn
      (fun θ : ℝ ↦ Complex.exp (Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * θ))
      (Ioo (-Real.pi) Real.pi) := by
    refine ContinuousOn.integrableOn_Icc (by fun_prop) |>.mono_set Ioo_subset_Icc_self
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hrad_int.smul_prod hang_int

/-- Polar-coordinate integrability for angular-mode integrands
`z ↦ g (‖z‖ ^ 2) * (starRingEnd ℂ z) ^ m * z ^ k` over `planarMomentDomain I`. -/
theorem integrableOn_planar_angular_moment {I : Set ℝ} (hI : MeasurableSet I)
    (hI_pos : I ⊆ Ioi 0) {g : ℝ → ℂ} (hg_meas : AEStronglyMeasurable g (volume.restrict I))
    {m k : ℕ} (hg_int : IntegrableOn (fun x : ℝ ↦ ‖g x‖ * x ^ (((m + k : ℕ) : ℝ) / 2)) I) :
    IntegrableOn (fun z : ℂ ↦ g (‖z‖ ^ 2) * (starRingEnd ℂ z) ^ m * z ^ k)
      (planarMomentDomain I) := by
  set E_rad : Set ℝ := {r : ℝ | 0 < r ∧ r ^ 2 ∈ I}
  have hE_meas : MeasurableSet E_rad :=
    measurableSet_Ioi.inter (hI.preimage (continuous_pow 2).measurable)
  have hprod := integrableOn_planar_polar_prod hI hI_pos hg_meas hg_int
  rw [integrableOn_planarMomentDomain_iff hI]
  refine hprod.congr_fun (fun p hp ↦ ?_) (hE_meas.prod measurableSet_Ioo)
  dsimp only
  rw [polarCoord_symm_eq_exp, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.1.1.le]
  have hexp_norm : ‖Complex.exp (Complex.I * (p.2 : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I p.2
  rw [hexp_norm, mul_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal, mul_pow, mul_pow, Complex.real_smul, Complex.real_smul,
    pow_add, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hexp_eq : Complex.exp ((m : ℂ) * (-Complex.I * (p.2 : ℂ))) *
      Complex.exp ((k : ℂ) * (Complex.I * (p.2 : ℂ))) =
      Complex.exp (Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (p.2 : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  linear_combination (p.1 : ℂ) * g (p.1 ^ 2) * (p.1 : ℂ) ^ m * (p.1 : ℂ) ^ k * hexp_eq.symm

/-- Angular-mode moment integral over `planarMomentDomain I`:
$\frac{1}{\pi}\int_{D_I} g(|z|^2)\,\bar{z}^m z^k\,d^2z$ equals $\int_I g(x) x^m\,dx$ when $m = k$
and vanishes when $m \ne k$. -/
theorem integral_planar_angular_moment {I : Set ℝ} (hI : MeasurableSet I)
    (hI_pos : I ⊆ Ioi 0) {g : ℝ → ℂ} (hg_meas : AEStronglyMeasurable g (volume.restrict I))
    {m k : ℕ} (hg_int : IntegrableOn (fun x : ℝ ↦ ‖g x‖ * x ^ (((m + k : ℕ) : ℝ) / 2)) I) :
    (1 / Real.pi : ℂ) *
        ∫ z in planarMomentDomain I, g (‖z‖ ^ 2) * (starRingEnd ℂ z) ^ m * z ^ k =
      if m = k then ∫ x in I, g x * (x : ℂ) ^ m else 0 := by
  set E_rad : Set ℝ := {r : ℝ | 0 < r ∧ r ^ 2 ∈ I}
  have hE_meas : MeasurableSet E_rad :=
    measurableSet_Ioi.inter (hI.preimage (continuous_pow 2).measurable)
  rw [setIntegral_planarMomentDomain_eq hI]
  have hcongr : ∫ p in E_rad ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 • (g (‖Complex.polarCoord.symm p‖ ^ 2) *
        (starRingEnd ℂ (Complex.polarCoord.symm p)) ^ m * (Complex.polarCoord.symm p) ^ k) =
      ∫ p in E_rad ×ˢ Ioo (-Real.pi) Real.pi,
        (p.1 • (g (p.1 ^ 2) * (p.1 : ℂ) ^ (m + k))) *
          Complex.exp (Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * p.2) := by
    refine setIntegral_congr_fun (hE_meas.prod measurableSet_Ioo) fun p _ ↦ ?_
    rw [Complex.norm_polarCoord_symm, sq_abs, polarCoord_symm_eq_exp, map_mul,
      Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      mul_pow, mul_pow, Complex.real_smul, Complex.real_smul, pow_add,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hexp_eq : Complex.exp ((m : ℂ) * (-Complex.I * (p.2 : ℂ))) *
        Complex.exp ((k : ℂ) * (Complex.I * (p.2 : ℂ))) =
        Complex.exp (Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (p.2 : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    linear_combination (p.1 : ℂ) * g (p.1 ^ 2) * (p.1 : ℂ) ^ m * (p.1 : ℂ) ^ k * hexp_eq
  rw [hcongr]
  have hprod : ∫ p in E_rad ×ˢ Ioo (-Real.pi) Real.pi,
      (p.1 • (g (p.1 ^ 2) * (p.1 : ℂ) ^ (m + k))) *
        Complex.exp (Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * p.2) =
      (∫ r in E_rad, r • (g (r ^ 2) * (r : ℂ) ^ (m + k))) *
        ∫ θ in Ioo (-Real.pi) Real.pi,
          Complex.exp (Complex.I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * θ) := by
    have h_int_prod := integrableOn_planar_polar_prod hI hI_pos hg_meas hg_int
    rw [Measure.volume_eq_prod] at h_int_prod ⊢
    rw [setIntegral_prod _ h_int_prod]
    simp_rw [integral_const_mul]
    exact integral_mul_const _ _
  rw [hprod, integral_Ioo_exp_int_mul_I]
  split_ifs with hsub hmk hmk'
  · subst hmk
    have hchg := integral_image_eq_integral_deriv_smul_of_monotoneOn hE_meas
      (hasDerivWithinAt_sq_radialSet I) (monotoneOn_sq_radialSet I)
      (fun x : ℝ ↦ g x * (x : ℂ) ^ m)
    rw [sq_image_radialSet hI_pos] at hchg
    have hrad : ∫ x in I, g x * (x : ℂ) ^ m =
        (2 : ℂ) * ∫ r in E_rad, r • (g (r ^ 2) * (r : ℂ) ^ (m + m)) := by
      rw [hchg, ← integral_const_mul]
      refine setIntegral_congr_fun hE_meas fun r _ ↦ ?_
      rw [Complex.real_smul, Complex.real_smul]
      push_cast
      rw [← pow_mul, show 2 * m = m + m by omega]
      ring
    rw [hrad]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  · exfalso; apply hmk; omega
  · exfalso; apply hsub; subst hmk'; ring
  · simp

private lemma summable_norm_coherent_fourier {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) {r : ℝ} (hr_pos : 0 < r)
    (hr_sum : Summable (fun n : ℕ ↦ (r ^ 2) ^ n / hypergeomRho α β n))
    (ψ : BosonicFockSpace) :
    Summable (fun n : ℕ ↦
      (Real.sqrt (genHypergeomReal α β (r ^ 2)))⁻¹ *
        (‖ψ n‖ * r ^ n / Real.sqrt (hypergeomRho α β n))) := by
  have hψ_sum : Summable (fun n : ℕ ↦ ‖ψ n‖ ^ 2) := by
    simpa using (lp.memℓp ψ).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  refine (Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) (hψ_sum.add hr_sum)).mul_left _
  · exact div_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr_pos.le n))
      (Real.sqrt_nonneg (hypergeomRho α β n))
  · have hrho : 0 < hypergeomRho α β n := hypergeomRho_pos hα hβ n
    have hb_sq : (r ^ n / Real.sqrt (hypergeomRho α β n)) ^ 2 =
        (r ^ 2) ^ n / hypergeomRho α β n := by
      rw [div_pow, Real.sq_sqrt hrho.le, ← pow_mul, mul_comm n 2, pow_mul]
    have hsqrt_nn : 0 ≤ Real.sqrt (hypergeomRho α β n) := Real.sqrt_nonneg (hypergeomRho α β n)
    have hdiv_nn : 0 ≤ r ^ n / Real.sqrt (hypergeomRho α β n) :=
      div_nonneg (pow_nonneg hr_pos.le n) hsqrt_nn
    have hamgm : ‖ψ n‖ * (r ^ n / Real.sqrt (hypergeomRho α β n)) ≤
        ‖ψ n‖ ^ 2 + (r ^ n / Real.sqrt (hypergeomRho α β n)) ^ 2 := by
      nlinarith [sq_nonneg (‖ψ n‖ - r ^ n / Real.sqrt (hypergeomRho α β n)),
        norm_nonneg (ψ n), hdiv_nn]
    rw [mul_div_assoc]
    exact hamgm.trans_eq (by rw [hb_sq])

private lemma angular_parseval_hypergeomCoherentState {p q : ℕ} {α : Fin p → ℝ} {β : Fin q → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) {r : ℝ} (hr_pos : 0 < r)
    (hr_conv : p < q + 1 ∨ (p = q + 1 ∧ r ^ 2 < 1)) (ψ : BosonicFockSpace) :
    ∫ θ in Ioo (-Real.pi) Real.pi,
        ‖⟪hypergeomCoherentState α β ((r : ℂ) * Complex.exp (Complex.I * θ)), ψ⟫_ℂ‖ ^ 2 =
      2 * Real.pi * (genHypergeomReal α β (r ^ 2))⁻¹ *
        ∑' n : ℕ, ‖ψ n‖ ^ 2 * (r ^ 2) ^ n / hypergeomRho α β n := by
  have hr_sum : Summable (fun n : ℕ ↦ (r ^ 2) ^ n / hypergeomRho α β n) := by
    have hw : p < q + 1 ∨ (p = q + 1 ∧ ‖((r ^ 2 : ℝ) : ℂ)‖ < 1) := by
      rcases hr_conv with h | ⟨hpq, hlt⟩
      · exact Or.inl h
      · refine Or.inr ⟨hpq, ?_⟩
        rwa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r)]
    simpa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r)] using
      summable_norm_pow_div_hypergeomRho hα hβ hw
  let c : ℕ → ℂ := fun n ↦
    ((Real.sqrt (genHypergeomReal α β (r ^ 2)))⁻¹ : ℂ) *
      (ψ n * (r : ℂ) ^ n / (Real.sqrt (hypergeomRho α β n) : ℂ))
  have hc_norm : ∀ n : ℕ, ‖c n‖ =
      (Real.sqrt (genHypergeomReal α β (r ^ 2)))⁻¹ *
        (‖ψ n‖ * r ^ n / Real.sqrt (hypergeomRho α β n)) := by
    intro n
    simp only [c, norm_mul, norm_inv, Complex.norm_real, norm_div, norm_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hr_pos.le]
  have hc_sum : Summable (fun n : ℕ ↦ ‖c n‖) := by
    simp_rw [hc_norm]
    exact summable_norm_coherent_fourier hα hβ hr_pos hr_sum ψ
  have hF_pos : 0 < genHypergeomReal α β (r ^ 2) :=
    genHypergeomReal_pos (sq_nonneg r) hα hβ hr_sum
  have hc_sq_eq : ∀ n : ℕ, ‖c n‖ ^ 2 =
      (genHypergeomReal α β (r ^ 2))⁻¹ * (‖ψ n‖ ^ 2 * (r ^ 2) ^ n / hypergeomRho α β n) := by
    intro n
    rw [hc_norm, mul_pow, inv_pow, Real.sq_sqrt hF_pos.le, div_pow, mul_pow,
      Real.sq_sqrt (hypergeomRho_pos hα hβ n).le, ← pow_mul, mul_comm n 2, pow_mul]
  have h_inner_hasSum : ∀ θ : ℝ,
      HasSum (fun n : ℕ ↦ c n * Complex.exp (-Complex.I * (n : ℂ) * θ))
        ⟪hypergeomCoherentState α β ((r : ℂ) * Complex.exp (Complex.I * θ)), ψ⟫_ℂ := by
    intro θ
    have hz_norm : ‖(r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2 = r ^ 2 := by
      have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
      rw [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hz_sum : Summable (fun n : ℕ ↦
        (‖(r : ℂ) * Complex.exp (Complex.I * θ)‖ ^ 2) ^ n / hypergeomRho α β n) := by
      rwa [hz_norm]
    rw [lp.inner_eq_tsum]
    have hsum_terms : Summable (fun n : ℕ ↦ c n * Complex.exp (-Complex.I * (n : ℂ) * θ)) := by
      refine Summable.of_norm ?_
      convert hc_sum using 1
      ext n
      have hexp : ‖Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
        have h : -Complex.I * (n : ℂ) * (θ : ℂ) = (((-(n * θ : ℝ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h]; exact Complex.norm_exp_ofReal_mul_I (-(n * θ : ℝ))
      rw [norm_mul, hexp, mul_one]
    have hterm_eq : ∀ n : ℕ, c n * Complex.exp (-Complex.I * (n : ℂ) * θ) =
        ⟪hypergeomCoherentState α β ((r : ℂ) * Complex.exp (Complex.I * θ)) n, ψ n⟫_ℂ := by
      intro n
      rw [hypergeomCoherentState_apply hα hβ hz_sum n, hz_norm, RCLike.inner_apply, map_mul,
        map_inv₀, Complex.conj_ofReal, map_div₀, Complex.conj_ofReal, map_pow, map_mul,
        Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        mul_pow]
      have hexp_pow : (Complex.exp (-Complex.I * (θ : ℂ))) ^ n =
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_nat_mul]
        congr 1; ring
      rw [hexp_pow]
      dsimp only [c]
      ring
    simp_rw [hterm_eq]
    exact (lp.summable_inner (hypergeomCoherentState α β ((r : ℂ) * Complex.exp (Complex.I * θ)))
      ψ).hasSum
  let S : ℕ → ℝ → ℂ := fun N θ ↦ ∑ n ∈ Finset.range N, c n * Complex.exp (-Complex.I * (n : ℂ) * θ)
  let M : ℝ := ∑' n : ℕ, ‖c n‖
  have hS_bound : ∀ (N : ℕ) (θ : ℝ), ‖S N θ‖ ^ 2 ≤ M ^ 2 := by
    intro N θ
    have hle : ‖S N θ‖ ≤ M := by
      calc
        ‖S N θ‖ ≤ ∑ n ∈ Finset.range N, ‖c n * Complex.exp (-Complex.I * (n : ℂ) * θ)‖ :=
          norm_sum_le _ _
        _ = ∑ n ∈ Finset.range N, ‖c n‖ := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have hexp : ‖Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
            have h : -Complex.I * (n : ℂ) * (θ : ℂ) = (((-(n * θ : ℝ)) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [h]; exact Complex.norm_exp_ofReal_mul_I (-(n * θ : ℝ))
          rw [norm_mul, hexp, mul_one]
        _ ≤ M := hc_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hlim_int : Tendsto (fun N : ℕ ↦ ∫ θ in Ioo (-Real.pi) Real.pi, ‖S N θ‖ ^ 2) atTop
      (𝓝 (∫ θ in Ioo (-Real.pi) Real.pi,
        ‖⟪hypergeomCoherentState α β ((r : ℂ) * Complex.exp (Complex.I * θ)), ψ⟫_ℂ‖ ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2) ?_ ?_ ?_ ?_
    · intro N
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
    · intro N
      filter_upwards with θ
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hS_bound N θ
    · filter_upwards with θ
      exact ((h_inner_hasSum θ).tendsto_sum_nat.norm.pow 2)
  have hS_int_eq : ∀ N : ℕ,
      ∫ θ in Ioo (-Real.pi) Real.pi, ‖S N θ‖ ^ 2 =
        2 * Real.pi * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 := by
    intro N
    have hre : ∫ θ in Ioo (-Real.pi) Real.pi, ‖S N θ‖ ^ 2 =
        (∫ θ in Ioo (-Real.pi) Real.pi, starRingEnd ℂ (S N θ) * S N θ).re := by
      have hint : IntegrableOn (fun θ : ℝ ↦ starRingEnd ℂ (S N θ) * S N θ)
          (Ioo (-Real.pi) Real.pi) :=
        ContinuousOn.integrableOn_Icc (by fun_prop) |>.mono_set Ioo_subset_Icc_self
      rw [← RCLike.re_to_complex, ← integral_re hint]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      rw [Complex.conj_mul']
      simp only [RCLike.re_to_complex, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre]
    have hexpand : ∀ θ : ℝ, starRingEnd ℂ (S N θ) * S N θ =
        ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (starRingEnd ℂ (c m) * c k) *
            Complex.exp (Complex.I * (((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * θ) := by
      intro θ
      dsimp only [S]
      simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hconj : starRingEnd ℂ (Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) =
          Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_conj, map_mul, map_mul, map_neg, Complex.conj_I,
          Complex.conj_natCast, Complex.conj_ofReal, neg_neg]
      rw [map_mul, hconj]
      have hexp : Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) *
          Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ)) =
          Complex.exp (Complex.I * (((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      linear_combination starRingEnd ℂ (c m) * c k * hexp
    simp_rw [hexpand]
    rw [integral_finsetSum (Finset.range N) fun m _ ↦
        integrable_finsetSum (Finset.range N) fun k _ ↦
          ContinuousOn.integrableOn_Icc (by fun_prop) |>.mono_set Ioo_subset_Icc_self]
    have hinner_sum : ∀ m ∈ Finset.range N,
        ∫ θ in Ioo (-Real.pi) Real.pi, ∑ k ∈ Finset.range N,
          (starRingEnd ℂ (c m) * c k) *
            Complex.exp (Complex.I * (((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * θ) =
        (starRingEnd ℂ (c m) * c m) * (2 * Real.pi : ℂ) := by
      intro m hm
      rw [integral_finsetSum (Finset.range N) fun k _ ↦
        ContinuousOn.integrableOn_Icc (by fun_prop) |>.mono_set Ioo_subset_Icc_self]
      have hterm : ∀ k ∈ Finset.range N,
          ∫ θ in Ioo (-Real.pi) Real.pi,
            (starRingEnd ℂ (c m) * c k) *
              Complex.exp (Complex.I * (((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * θ) =
          if k = m then (starRingEnd ℂ (c m) * c m) * (2 * Real.pi : ℂ) else 0 := by
        intro k _
        rw [integral_const_mul, integral_Ioo_exp_int_mul_I]
        split_ifs with h1 h2 h3
        · subst h2; rfl
        · exfalso; apply h2; omega
        · exfalso; apply h1; subst h3; ring
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range N) m]
      exact ite_eq_left_iff.mpr fun hnm ↦ absurd hm hnm
    rw [Finset.sum_congr rfl hinner_sum, ← Finset.sum_mul]
    have hreal_sum : (∑ m ∈ Finset.range N, starRingEnd ℂ (c m) * c m) * (2 * Real.pi : ℂ) =
        ((2 * Real.pi * ∑ m ∈ Finset.range N, ‖c m‖ ^ 2 : ℝ) : ℂ) := by
      have hterm_sq : ∀ m : ℕ, starRingEnd ℂ (c m) * c m = ((‖c m‖ ^ 2 : ℝ) : ℂ) := fun m ↦ by
        rw [Complex.conj_mul', ← Complex.ofReal_pow]
      simp_rw [hterm_sq, ← Complex.ofReal_sum]
      push_cast
      ring
    rw [hreal_sum, Complex.ofReal_re]
  have hc_sq_sum : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2) := by
    have hψ_sum : Summable (fun n : ℕ ↦ ‖ψ n‖ ^ 2) := by
      simpa using (lp.memℓp ψ).summable (by norm_num : 0 < (2 : ENNReal).toReal)
    have hterm_sum : Summable (fun n : ℕ ↦ ‖ψ n‖ ^ 2 * ((r ^ 2) ^ n / hypergeomRho α β n)) :=
      Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (sq_nonneg _)
          (div_nonneg (pow_nonneg (sq_nonneg r) n) (hypergeomRho_pos hα hβ n).le))
        (fun n ↦ mul_le_mul_of_nonneg_left
          (hr_sum.le_tsum n fun k _ ↦
            div_nonneg (pow_nonneg (sq_nonneg r) k) (hypergeomRho_pos hα hβ k).le)
          (sq_nonneg _))
        (hψ_sum.mul_right _)
    simp_rw [hc_sq_eq, mul_div_assoc]
    exact hterm_sum.mul_left _
  have hlim_rhs : Tendsto (fun N : ℕ ↦ 2 * Real.pi * ∑ n ∈ Finset.range N, ‖c n‖ ^ 2) atTop
      (𝓝 (2 * Real.pi * ∑' n : ℕ, ‖c n‖ ^ 2)) :=
    hc_sq_sum.hasSum.tendsto_sum_nat.const_mul (2 * Real.pi)
  have heq := tendsto_nhds_unique hlim_int (hlim_rhs.congr fun N ↦ (hS_int_eq N).symm)
  rw [heq]
  simp_rw [hc_sq_eq, tsum_mul_left]
  ring

private lemma inner_resolutionOfIdentity_diag_of_moment_eq {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    {I : Set ℝ} (hI_meas : MeasurableSet I) (hI_pos : I ⊆ Ioi 0)
    (hconv : ∀ x ∈ I, p < q + 1 ∨ (p = q + 1 ∧ x < 1))
    {w : ℝ → ℝ} (hw_nonneg : ∀ x ∈ I, 0 ≤ w x)
    (hw_int : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦ w x * x ^ n) I)
    (hw_mom : ∀ n : ℕ, ∫ x in I, w x * x ^ n = hypergeomRho α β n)
    (ψ : BosonicFockSpace) :
    IntegrableOn (fun z : ℂ ↦
        (w (‖z‖ ^ 2) * genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
          ⟪ψ, hypergeomCoherentState α β z⟫_ℂ * ⟪hypergeomCoherentState α β z, ψ⟫_ℂ)
      (planarMomentDomain I) ∧
    (1 / Real.pi : ℂ) * ∫ z in planarMomentDomain I,
        (w (‖z‖ ^ 2) * genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
          ⟪ψ, hypergeomCoherentState α β z⟫_ℂ * ⟪hypergeomCoherentState α β z, ψ⟫_ℂ =
      (‖ψ‖ ^ 2 : ℂ) := by
  set E_rad : Set ℝ := {r : ℝ | 0 < r ∧ r ^ 2 ∈ I}
  have hE_meas : MeasurableSet E_rad :=
    measurableSet_Ioi.inter (hI_meas.preimage (continuous_pow 2).measurable)
  let D : ℂ → ℝ := fun z ↦
    w (‖z‖ ^ 2) * genHypergeomReal α β (‖z‖ ^ 2) * ‖⟪hypergeomCoherentState α β z, ψ⟫_ℂ‖ ^ 2
  have hD_cpx : ∀ z : ℂ, (D z : ℂ) =
      (w (‖z‖ ^ 2) * genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
        ⟪ψ, hypergeomCoherentState α β z⟫_ℂ * ⟪hypergeomCoherentState α β z, ψ⟫_ℂ := by
    intro z
    dsimp only [D]
    have hsq_cpx : (‖⟪hypergeomCoherentState α β z, ψ⟫_ℂ‖ : ℂ) ^ 2 =
        ⟪ψ, hypergeomCoherentState α β z⟫_ℂ * ⟪hypergeomCoherentState α β z, ψ⟫_ℂ := by
      rw [← inner_conj_symm ψ (hypergeomCoherentState α β z), Complex.conj_mul']
    push_cast
    rw [hsq_cpx]
    ring
  have hD_nonneg : ∀ z ∈ planarMomentDomain I, 0 ≤ D z := by
    intro z hz
    have hsum : Summable (fun n : ℕ ↦ (‖z‖ ^ 2) ^ n / hypergeomRho α β n) := by
      have hw : p < q + 1 ∨ (p = q + 1 ∧ ‖((‖z‖ ^ 2 : ℝ) : ℂ)‖ < 1) := by
        rcases hconv (‖z‖ ^ 2) hz with h | ⟨hpq, hlt⟩
        · exact Or.inl h
        · refine Or.inr ⟨hpq, ?_⟩
          rwa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      simpa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] using
        summable_norm_pow_div_hypergeomRho hα hβ hw
    exact mul_nonneg
      (mul_nonneg (hw_nonneg (‖z‖ ^ 2) hz) (genHypergeomReal_pos (sq_nonneg _) hα hβ hsum).le)
      (sq_nonneg _)
  have hw_E_meas : AEStronglyMeasurable (fun r : ℝ ↦ w (r ^ 2)) (volume.restrict E_rad) := by
    have hw0 := hw_int 0
    simp only [pow_zero, mul_one] at hw0
    rw [← sq_image_radialSet hI_pos,
      integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn hE_meas
        (hasDerivWithinAt_sq_radialSet I) (monotoneOn_sq_radialSet I)] at hw0
    have hcont : ContinuousOn (fun r : ℝ ↦ (2 * r)⁻¹) E_rad :=
      ContinuousOn.inv₀ (continuousOn_const.mul continuousOn_id) fun r hr ↦
        (mul_pos zero_lt_two hr.1).ne'
    refine (hcont.aestronglyMeasurable hE_meas |>.mul hw0.1).congr ?_
    filter_upwards [ae_restrict_mem hE_meas] with r hr
    change (2 * r)⁻¹ * ((2 * r) • w (r ^ 2)) = w (r ^ 2)
    rw [smul_eq_mul, inv_mul_cancel_left₀ (mul_pos zero_lt_two hr.1).ne']
  have hpolar_meas : AEStronglyMeasurable
      (fun u : ℝ × ℝ ↦ u.1 * D (Complex.polarCoord.symm u))
      (volume.restrict (E_rad ×ˢ Ioo (-Real.pi) Real.pi)) := by
    have hw_prod : AEStronglyMeasurable (fun u : ℝ × ℝ ↦ w (u.1 ^ 2))
        (volume.restrict (E_rad ×ˢ Ioo (-Real.pi) Real.pi)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hw_E_meas.comp_fst
    have hcont_rest : ContinuousOn
        (fun u : ℝ × ℝ ↦ u.1 * genHypergeomReal α β (u.1 ^ 2) *
          ‖⟪hypergeomCoherentState α β (Complex.polarCoord.symm u), ψ⟫_ℂ‖ ^ 2)
        (E_rad ×ˢ Ioo (-Real.pi) Real.pi) := by
      have hmaps : MapsTo Complex.polarCoord.symm (E_rad ×ˢ Ioo (-Real.pi) Real.pi)
          {z : ℂ | p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1)} := by
        intro x hx
        rcases hconv (x.1 ^ 2) hx.1.2 with h | ⟨hpq, hlt⟩
        · exact Or.inl h
        · refine Or.inr ⟨hpq, ?_⟩
          rw [Complex.norm_polarCoord_symm, abs_of_pos hx.1.1]
          nlinarith [hx.1.1]
      have hpolar_cont : Continuous Complex.polarCoord.symm := by
        have heq : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
            fun u : ℝ × ℝ ↦ (u.1 : ℂ) * (Real.cos u.2 + Real.sin u.2 * Complex.I) := by
          ext u
          rw [Complex.polarCoord_symm_apply]
        rw [heq]
        fun_prop
      have hcs : ContinuousOn (fun u : ℝ × ℝ ↦
          hypergeomCoherentState α β (Complex.polarCoord.symm u))
          (E_rad ×ˢ Ioo (-Real.pi) Real.pi) :=
        (continuousOn_hypergeomCoherentState hα hβ).comp hpolar_cont.continuousOn hmaps
      have hinner : ContinuousOn (fun u : ℝ × ℝ ↦
          ‖⟪hypergeomCoherentState α β (Complex.polarCoord.symm u), ψ⟫_ℂ‖ ^ 2)
          (E_rad ×ˢ Ioo (-Real.pi) Real.pi) :=
        (hcs.inner continuousOn_const).norm.pow 2
      have hF : ContinuousOn (fun u : ℝ × ℝ ↦ genHypergeomReal α β (u.1 ^ 2))
          (E_rad ×ˢ Ioo (-Real.pi) Real.pi) := by
        intro x hx
        have hx_mem : ((x.1 ^ 2 : ℝ) : ℂ) ∈ {w : ℂ | p < q + 1 ∨ (p = q + 1 ∧ ‖w‖ < 1)} := by
          rcases hconv (x.1 ^ 2) hx.1.2 with h | ⟨hpq, hlt⟩
          · exact Or.inl h
          · refine Or.inr ⟨hpq, ?_⟩
            rwa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        have hF_eq : (fun u : ℝ × ℝ ↦ genHypergeomReal α β (u.1 ^ 2)) =
            fun u : ℝ × ℝ ↦ (genHypergeomSeries α β ((u.1 ^ 2 : ℝ) : ℂ)).re := by
          ext u; rw [genHypergeomSeries_ofReal, Complex.ofReal_re]
        rw [hF_eq]
        have hser_cont : ContinuousAt (genHypergeomSeries α β) ((x.1 ^ 2 : ℝ) : ℂ) := by
          have hfun : genHypergeomSeries α β = fun z ↦
              (∏ j : Fin q, Complex.Gamma (β j)) *
                Complex.regularizedHGFun
                  (Finset.univ.val.map fun i ↦ (α i : ℂ))
                  (Finset.univ.val.map fun j ↦ (β j : ℂ)) z :=
            funext (genHypergeomSeries_eq_prod_gamma_mul_regularizedHGFun hβ)
          rw [hfun]
          refine continuousAt_const.mul ?_
          rcases hx_mem with hpq | ⟨hpq, hlt⟩
          · exact (Complex.analyticAt_regularizedHGFun_of_card_le (by simp; omega) _).continuousAt
          · exact (Complex.analyticAt_regularizedHGFun_of_card_eq_add_one
              (by simp [hpq]) hlt).continuousAt
        have hcomp_cont : Continuous fun u : ℝ × ℝ ↦ ((u.1 ^ 2 : ℝ) : ℂ) := by fun_prop
        have hc_at : ContinuousAt
            (fun u : ℝ × ℝ ↦ (genHypergeomSeries α β ((u.1 ^ 2 : ℝ) : ℂ)).re) x :=
          ContinuousAt.comp (f := fun u : ℝ × ℝ ↦ ((u.1 ^ 2 : ℝ) : ℂ))
            (g := fun z : ℂ ↦ (genHypergeomSeries α β z).re)
            (Complex.continuous_re.continuousAt.comp hser_cont) hcomp_cont.continuousAt
        exact hc_at.continuousWithinAt
      exact (continuousOn_fst.mul hF).mul hinner
    refine (hw_prod.mul (hcont_rest.aestronglyMeasurable
      (hE_meas.prod measurableSet_Ioo))).congr ?_
    filter_upwards [ae_restrict_mem (hE_meas.prod measurableSet_Ioo)] with u _
    dsimp only [D, Pi.mul_apply]
    rw [Complex.norm_polarCoord_symm, sq_abs]
    ring
  have hlintegral :
      ∫⁻ z in planarMomentDomain I, ENNReal.ofReal (D z) =
        ENNReal.ofReal (Real.pi * ‖ψ‖ ^ 2) := by
    rw [setLIntegral_planarMomentDomain_eq hI_meas]
    have hprod_eq : ∫⁻ u in E_rad ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal u.1 * ENNReal.ofReal (D (Complex.polarCoord.symm u)) =
        ∫⁻ r in E_rad, ENNReal.ofReal (r * w (r ^ 2) * genHypergeomReal α β (r ^ 2)) *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal
              (‖⟪hypergeomCoherentState α β ((r : ℂ) *
                Complex.exp (Complex.I * θ)), ψ⟫_ℂ‖ ^ 2) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      have hmeas_inner : AEMeasurable
          (fun u : ℝ × ℝ ↦ ENNReal.ofReal (u.1 * w (u.1 ^ 2) * genHypergeomReal α β (u.1 ^ 2)) *
            ENNReal.ofReal
              (‖⟪hypergeomCoherentState α β (Complex.polarCoord.symm u), ψ⟫_ℂ‖ ^ 2))
          ((volume.restrict E_rad).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        refine (ENNReal.measurable_ofReal.comp_aemeasurable hpolar_meas.aemeasurable).congr ?_
        filter_upwards [ae_restrict_mem (hE_meas.prod measurableSet_Ioo)] with u hu
        dsimp only [D, Function.comp_apply]
        have hu_sum : Summable (fun n : ℕ ↦ (u.1 ^ 2) ^ n / hypergeomRho α β n) := by
          have hw : p < q + 1 ∨ (p = q + 1 ∧ ‖((u.1 ^ 2 : ℝ) : ℂ)‖ < 1) := by
            rcases hconv (u.1 ^ 2) hu.1.2 with h | ⟨hpq, hlt⟩
            · exact Or.inl h
            · refine Or.inr ⟨hpq, ?_⟩
              rwa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          simpa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] using
            summable_norm_pow_div_hypergeomRho hα hβ hw
        have hF_nonneg : 0 ≤ u.1 * w (u.1 ^ 2) * genHypergeomReal α β (u.1 ^ 2) :=
          mul_nonneg (mul_nonneg hu.1.1.le (hw_nonneg (u.1 ^ 2) hu.1.2))
            (genHypergeomReal_pos (sq_nonneg _) hα hβ hu_sum).le
        rw [Complex.norm_polarCoord_symm, sq_abs, ← ENNReal.ofReal_mul hF_nonneg]
        congr 1
        ring
      have hcongr_prod : ∫⁻ u, ENNReal.ofReal u.1 * ENNReal.ofReal (D (Complex.polarCoord.symm u))
          ∂(volume.restrict E_rad).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) =
          ∫⁻ u, ENNReal.ofReal (u.1 * w (u.1 ^ 2) * genHypergeomReal α β (u.1 ^ 2)) *
            ENNReal.ofReal
              (‖⟪hypergeomCoherentState α β (Complex.polarCoord.symm u), ψ⟫_ℂ‖ ^ 2)
          ∂(volume.restrict E_rad).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        refine setLIntegral_congr_fun (hE_meas.prod measurableSet_Ioo) fun u hu ↦ ?_
        dsimp only [D]
        have hu_sum : Summable (fun n : ℕ ↦ (u.1 ^ 2) ^ n / hypergeomRho α β n) := by
          have hw : p < q + 1 ∨ (p = q + 1 ∧ ‖((u.1 ^ 2 : ℝ) : ℂ)‖ < 1) := by
            rcases hconv (u.1 ^ 2) hu.1.2 with h | ⟨hpq, hlt⟩
            · exact Or.inl h
            · refine Or.inr ⟨hpq, ?_⟩
              rwa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          simpa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] using
            summable_norm_pow_div_hypergeomRho hα hβ hw
        have hF_nonneg : 0 ≤ u.1 * w (u.1 ^ 2) * genHypergeomReal α β (u.1 ^ 2) :=
          mul_nonneg (mul_nonneg hu.1.1.le (hw_nonneg (u.1 ^ 2) hu.1.2))
            (genHypergeomReal_pos (sq_nonneg _) hα hβ hu_sum).le
        rw [Complex.norm_polarCoord_symm, sq_abs, ← ENNReal.ofReal_mul hu.1.1.le,
          ← ENNReal.ofReal_mul hF_nonneg]
        congr 1
        ring
      rw [hcongr_prod, lintegral_prod _ hmeas_inner]
      refine setLIntegral_congr_fun hE_meas fun r _ ↦ ?_
      dsimp only
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      rw [polarCoord_symm_eq_exp]
    rw [hprod_eq]
    have hrad_eval : ∀ r ∈ E_rad,
        ENNReal.ofReal (r * w (r ^ 2) * genHypergeomReal α β (r ^ 2)) *
          (∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal
              (‖⟪hypergeomCoherentState α β ((r : ℂ) * Complex.exp (Complex.I * θ)), ψ⟫_ℂ‖ ^ 2)) =
        ∑' n : ℕ, ENNReal.ofReal (Real.pi * ‖ψ n‖ ^ 2 / hypergeomRho α β n) *
          (ENNReal.ofReal (2 * r) * ENNReal.ofReal (w (r ^ 2) * (r ^ 2) ^ n)) := by
      intro r hr
      have hcont_θ : Continuous (fun θ : ℝ ↦
          ‖⟪hypergeomCoherentState α β ((r : ℂ) * Complex.exp (Complex.I * θ)), ψ⟫_ℂ‖ ^ 2) := by
        have hr_abs : p < q + 1 ∨ (p = q + 1 ∧ |r| < 1) := by
          rcases hconv (r ^ 2) hr.2 with h | ⟨hpq, hlt⟩
          · exact Or.inl h
          · refine Or.inr ⟨hpq, ?_⟩
            rw [abs_of_pos hr.1]
            nlinarith [hr.1]
        exact ((Continuous.inner (continuous_hypergeomCoherentState_circle hα hβ hr_abs)
          continuous_const).norm.pow 2)
      have hint_θ : IntegrableOn (fun θ : ℝ ↦
          ‖⟪hypergeomCoherentState α β ((r : ℂ) * Complex.exp (Complex.I * θ)), ψ⟫_ℂ‖ ^ 2)
          (Ioo (-Real.pi) Real.pi) :=
        hcont_θ.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_θ (Eventually.of_forall fun _ ↦ sq_nonneg _),
        angular_parseval_hypergeomCoherentState hα hβ hr.1 (hconv (r ^ 2) hr.2) ψ]
      have hr_sum : Summable (fun n : ℕ ↦ (r ^ 2) ^ n / hypergeomRho α β n) := by
        have hw : p < q + 1 ∨ (p = q + 1 ∧ ‖((r ^ 2 : ℝ) : ℂ)‖ < 1) := by
          rcases hconv (r ^ 2) hr.2 with h | ⟨hpq, hlt⟩
          · exact Or.inl h
          · refine Or.inr ⟨hpq, ?_⟩
            rwa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        simpa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] using
          summable_norm_pow_div_hypergeomRho hα hβ hw
      have hF_pos : 0 < genHypergeomReal α β (r ^ 2) :=
        genHypergeomReal_pos (sq_nonneg r) hα hβ hr_sum
      have hψ_sum : Summable (fun n : ℕ ↦ ‖ψ n‖ ^ 2) := by
        simpa using (lp.memℓp ψ).summable (by norm_num : 0 < (2 : ENNReal).toReal)
      have hser_sum : Summable (fun n : ℕ ↦ ‖ψ n‖ ^ 2 * (r ^ 2) ^ n / hypergeomRho α β n) := by
        simp_rw [mul_div_assoc]
        exact Summable.of_nonneg_of_le
          (fun n ↦ mul_nonneg (sq_nonneg _)
            (div_nonneg (pow_nonneg (sq_nonneg r) n) (hypergeomRho_pos hα hβ n).le))
          (fun n ↦ mul_le_mul_of_nonneg_left
            (hr_sum.le_tsum n fun k _ ↦
              div_nonneg (pow_nonneg (sq_nonneg r) k) (hypergeomRho_pos hα hβ k).le)
            (sq_nonneg _))
          (hψ_sum.mul_right _)
      have hnonneg_F : 0 ≤ r * w (r ^ 2) * genHypergeomReal α β (r ^ 2) :=
        mul_nonneg (mul_nonneg hr.1.le (hw_nonneg (r ^ 2) hr.2)) hF_pos.le
      rw [← ENNReal.ofReal_mul hnonneg_F]
      have hcancel : (r * w (r ^ 2) * genHypergeomReal α β (r ^ 2)) *
          (2 * Real.pi * (genHypergeomReal α β (r ^ 2))⁻¹ *
            ∑' n : ℕ, ‖ψ n‖ ^ 2 * (r ^ 2) ^ n / hypergeomRho α β n) =
          ∑' n : ℕ, (Real.pi * ‖ψ n‖ ^ 2 / hypergeomRho α β n) *
            ((2 * r) * (w (r ^ 2) * (r ^ 2) ^ n)) := by
        have h1 : (r * w (r ^ 2) * genHypergeomReal α β (r ^ 2)) *
            (2 * Real.pi * (genHypergeomReal α β (r ^ 2))⁻¹ *
              ∑' n : ℕ, ‖ψ n‖ ^ 2 * (r ^ 2) ^ n / hypergeomRho α β n) =
            (2 * Real.pi * r * w (r ^ 2)) *
              ∑' n : ℕ, ‖ψ n‖ ^ 2 * (r ^ 2) ^ n / hypergeomRho α β n := by
          field_simp [hF_pos.ne']
        rw [h1, ← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        ring
      rw [hcancel, ENNReal.ofReal_tsum_of_nonneg]
      · refine tsum_congr fun n ↦ ?_
        have hrho : 0 < hypergeomRho α β n := hypergeomRho_pos hα hβ n
        rw [ENNReal.ofReal_mul (div_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg _)) hrho.le),
          ENNReal.ofReal_mul (mul_pos zero_lt_two hr.1).le]
      · intro n
        have hrho : 0 < hypergeomRho α β n := hypergeomRho_pos hα hβ n
        exact mul_nonneg (div_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg _)) hrho.le)
          (mul_nonneg (mul_pos zero_lt_two hr.1).le
            (mul_nonneg (hw_nonneg (r ^ 2) hr.2) (pow_nonneg (sq_nonneg r) n)))
      · convert hser_sum.mul_left (2 * Real.pi * r * w (r ^ 2)) using 1
        ext n
        ring
    rw [setLIntegral_congr_fun hE_meas hrad_eval, lintegral_tsum]
    · have hterm_int : ∀ n : ℕ,
          ∫⁻ r in E_rad, ENNReal.ofReal (Real.pi * ‖ψ n‖ ^ 2 / hypergeomRho α β n) *
              (ENNReal.ofReal (2 * r) * ENNReal.ofReal (w (r ^ 2) * (r ^ 2) ^ n)) =
            ENNReal.ofReal (Real.pi * ‖ψ n‖ ^ 2) := by
        intro n
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hchg := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hE_meas
          (hasDerivWithinAt_sq_radialSet I) (monotoneOn_sq_radialSet I)
          (fun x : ℝ ↦ ENNReal.ofReal (w x * x ^ n))
        rw [sq_image_radialSet hI_pos] at hchg
        rw [← hchg, ← ofReal_integral_eq_lintegral_ofReal (hw_int n), hw_mom n]
        · have hrho : 0 < hypergeomRho α β n := hypergeomRho_pos hα hβ n
          rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg _)) hrho.le),
            div_mul_cancel₀ _ hrho.ne']
        · filter_upwards [ae_restrict_mem hI_meas] with x hx
          exact mul_nonneg (hw_nonneg x hx) (pow_nonneg (hI_pos hx).le n)
      simp_rw [hterm_int]
      have hψ_sum : Summable (fun n : ℕ ↦ ‖ψ n‖ ^ 2) := by
        simpa using (lp.memℓp ψ).summable (by norm_num : 0 < (2 : ENNReal).toReal)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg Real.pi_pos.le (sq_nonneg _))
        (hψ_sum.mul_left Real.pi), tsum_mul_left]
      have hnorm_sq : ∑' n : ℕ, ‖ψ n‖ ^ 2 = ‖ψ‖ ^ 2 := by
        have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) ψ
        simpa using h.symm
      rw [hnorm_sq]
    · intro n
      refine AEMeasurable.const_mul ?_ _
      refine AEMeasurable.mul (ENNReal.measurable_ofReal.comp_aemeasurable
        (continuous_const.mul continuous_id).measurable.aemeasurable) ?_
      exact ENNReal.measurable_ofReal.comp_aemeasurable
        (hw_E_meas.aemeasurable.mul ((measurable_id.pow_const 2).pow_const n).aemeasurable)
  have hD_int_real : IntegrableOn D (planarMomentDomain I) := by
    rw [integrableOn_planarMomentDomain_iff hI_meas]
    refine ⟨hpolar_meas, ?_⟩
    have hcongr_norm : ∫⁻ u in E_rad ×ˢ Ioo (-Real.pi) Real.pi,
        ‖u.1 • D (Complex.polarCoord.symm u)‖ₑ =
        ∫⁻ z in planarMomentDomain I, ENNReal.ofReal (D z) := by
      rw [setLIntegral_planarMomentDomain_eq hI_meas]
      refine setLIntegral_congr_fun (hE_meas.prod measurableSet_Ioo) fun u hu ↦ ?_
      have hmem : Complex.polarCoord.symm u ∈ planarMomentDomain I := by
        rw [mem_planarMomentDomain_iff, Complex.norm_polarCoord_symm, sq_abs]
        exact hu.1.2
      rw [smul_eq_mul, Real.eNorm_eq_ofReal (mul_nonneg hu.1.1.le (hD_nonneg _ hmem)),
        ENNReal.ofReal_mul hu.1.1.le]
    have hfin : ∫⁻ u in E_rad ×ˢ Ioo (-Real.pi) Real.pi,
        ‖u.1 • D (Complex.polarCoord.symm u)‖ₑ < ⊤ := by
      rw [hcongr_norm, hlintegral]
      exact ENNReal.ofReal_lt_top
    exact hfin
  have hD_int_val : ∫ z in planarMomentDomain I, D z = Real.pi * ‖ψ‖ ^ 2 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hD_int_real
      ((ae_restrict_iff' (measurableSet_planarMomentDomain hI_meas)).mpr
        (Eventually.of_forall hD_nonneg))
    rw [hlintegral] at h1
    exact ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg (measurableSet_planarMomentDomain hI_meas) hD_nonneg)
      (mul_nonneg Real.pi_pos.le (sq_nonneg _)) |>.mp h1
  refine ⟨?_, ?_⟩
  · have hcpx_int : IntegrableOn (fun z : ℂ ↦ (D z : ℂ)) (planarMomentDomain I) :=
      Complex.ofRealCLM.integrable_comp hD_int_real
    exact hcpx_int.congr_fun (fun z _ ↦ hD_cpx z) (measurableSet_planarMomentDomain hI_meas)
  · have hcpx : ∫ z in planarMomentDomain I,
        (w (‖z‖ ^ 2) * genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
          ⟪ψ, hypergeomCoherentState α β z⟫_ℂ * ⟪hypergeomCoherentState α β z, ψ⟫_ℂ =
        ((∫ z in planarMomentDomain I, D z : ℝ) : ℂ) := by
      have hcoe : (∫ z in planarMomentDomain I, (D z : ℂ)) =
          ((∫ z in planarMomentDomain I, D z : ℝ) : ℂ) :=
        integral_ofReal
      rw [← hcoe]
      exact setIntegral_congr_fun (measurableSet_planarMomentDomain hI_meas)
        fun z _ ↦ (hD_cpx z).symm
    rw [hcpx, hD_int_val]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp

/-- **Forward Klauder--Penson resolution theorem**: if a nonnegative weight `w` on `I ⊆ (0, ∞)`
solves the moment problem $\int_I w(x) x^n\,dx = {}_p\rho_q(n)$ for all $n \in \mathbb{N}$, then
for all $\psi, \varphi \in \mathrm{BosonicFockSpace}$ the planar resolution integral converges on
`planarMomentDomain I` and equals $\langle \psi, \varphi\rangle$. -/
theorem inner_resolutionOfIdentity_of_moment_eq {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    {I : Set ℝ} (hI_meas : MeasurableSet I) (hI_pos : I ⊆ Ioi 0)
    (hconv : ∀ x ∈ I, p < q + 1 ∨ (p = q + 1 ∧ x < 1))
    {w : ℝ → ℝ} (hw_nonneg : ∀ x ∈ I, 0 ≤ w x)
    (hw_int : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦ w x * x ^ n) I)
    (hw_mom : ∀ n : ℕ, ∫ x in I, w x * x ^ n = hypergeomRho α β n)
    (ψ φ : BosonicFockSpace) :
    IntegrableOn (fun z : ℂ ↦
        (w (‖z‖ ^ 2) * genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
          ⟪ψ, hypergeomCoherentState α β z⟫_ℂ * ⟪hypergeomCoherentState α β z, φ⟫_ℂ)
      (planarMomentDomain I) ∧
    (1 / Real.pi : ℂ) * ∫ z in planarMomentDomain I,
        (w (‖z‖ ^ 2) * genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
          ⟪ψ, hypergeomCoherentState α β z⟫_ℂ * ⟪hypergeomCoherentState α β z, φ⟫_ℂ =
      ⟪ψ, φ⟫_ℂ := by
  let Q : BosonicFockSpace → BosonicFockSpace → ℂ → ℂ := fun u v z ↦
    (w (‖z‖ ^ 2) * genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
      ⟪u, hypergeomCoherentState α β z⟫_ℂ * ⟪hypergeomCoherentState α β z, v⟫_ℂ
  have hpol : ∀ z : ℂ, Q ψ φ z = (1 / 4 : ℂ) *
      (Q (ψ + φ) (ψ + φ) z - Q (ψ - φ) (ψ - φ) z -
        Complex.I * Q (ψ + Complex.I • φ) (ψ + Complex.I • φ) z +
        Complex.I * Q (ψ - Complex.I • φ) (ψ - Complex.I • φ) z) := by
    intro z
    dsimp only [Q]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_I]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      (w (‖z‖ ^ 2) * genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
          ⟪ψ, hypergeomCoherentState α β z⟫_ℂ * ⟪hypergeomCoherentState α β z, φ⟫_ℂ =
        (w (‖z‖ ^ 2) * genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
          ((1 / 2 : ℂ) * (⟪ψ, hypergeomCoherentState α β z⟫_ℂ *
              ⟪hypergeomCoherentState α β z, φ⟫_ℂ +
            ⟪φ, hypergeomCoherentState α β z⟫_ℂ * ⟪hypergeomCoherentState α β z, ψ⟫_ℂ) -
          (1 / 2 : ℂ) * Complex.I ^ 2 *
            (⟪ψ, hypergeomCoherentState α β z⟫_ℂ * ⟪hypergeomCoherentState α β z, φ⟫_ℂ -
            ⟪φ, hypergeomCoherentState α β z⟫_ℂ * ⟪hypergeomCoherentState α β z, ψ⟫_ℂ)) := by
        rw [hI2]; ring
      _ = (1 / 4 : ℂ) *
          ((w (‖z‖ ^ 2) * genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
            (⟪ψ, hypergeomCoherentState α β z⟫_ℂ + ⟪φ, hypergeomCoherentState α β z⟫_ℂ) *
            (⟪hypergeomCoherentState α β z, ψ⟫_ℂ + ⟪hypergeomCoherentState α β z, φ⟫_ℂ) -
          (w (‖z‖ ^ 2) * genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
            (⟪ψ, hypergeomCoherentState α β z⟫_ℂ - ⟪φ, hypergeomCoherentState α β z⟫_ℂ) *
            (⟪hypergeomCoherentState α β z, ψ⟫_ℂ - ⟪hypergeomCoherentState α β z, φ⟫_ℂ) -
          Complex.I * ((w (‖z‖ ^ 2) * genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
            (⟪ψ, hypergeomCoherentState α β z⟫_ℂ +
              (-Complex.I) * ⟪φ, hypergeomCoherentState α β z⟫_ℂ) *
            (⟪hypergeomCoherentState α β z, ψ⟫_ℂ +
              Complex.I * ⟪hypergeomCoherentState α β z, φ⟫_ℂ)) +
          Complex.I * ((w (‖z‖ ^ 2) * genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
            (⟪ψ, hypergeomCoherentState α β z⟫_ℂ -
              (-Complex.I) * ⟪φ, hypergeomCoherentState α β z⟫_ℂ) *
            (⟪hypergeomCoherentState α β z, ψ⟫_ℂ -
              Complex.I * ⟪hypergeomCoherentState α β z, φ⟫_ℂ))) := by
        ring
  have hd1 := inner_resolutionOfIdentity_diag_of_moment_eq hα hβ hI_meas hI_pos hconv
    hw_nonneg hw_int hw_mom (ψ + φ)
  have hd2 := inner_resolutionOfIdentity_diag_of_moment_eq hα hβ hI_meas hI_pos hconv
    hw_nonneg hw_int hw_mom (ψ - φ)
  have hd3 := inner_resolutionOfIdentity_diag_of_moment_eq hα hβ hI_meas hI_pos hconv
    hw_nonneg hw_int hw_mom (ψ + Complex.I • φ)
  have hd4 := inner_resolutionOfIdentity_diag_of_moment_eq hα hβ hI_meas hI_pos hconv
    hw_nonneg hw_int hw_mom (ψ - Complex.I • φ)
  have hint_Q : IntegrableOn (Q ψ φ) (planarMomentDomain I) := by
    have hint_lin : IntegrableOn (fun z : ℂ ↦ (1 / 4 : ℂ) *
        (Q (ψ + φ) (ψ + φ) z - Q (ψ - φ) (ψ - φ) z -
          Complex.I * Q (ψ + Complex.I • φ) (ψ + Complex.I • φ) z +
          Complex.I * Q (ψ - Complex.I • φ) (ψ - Complex.I • φ) z)) (planarMomentDomain I) :=
      (((hd1.1.sub hd2.1).sub (hd3.1.const_mul Complex.I)).add
        (hd4.1.const_mul Complex.I)).const_mul (1 / 4 : ℂ)
    exact hint_lin.congr_fun (fun z _ ↦ (hpol z).symm) (measurableSet_planarMomentDomain hI_meas)
  refine ⟨hint_Q, ?_⟩
  have hint_eq : (1 / Real.pi : ℂ) * ∫ z in planarMomentDomain I, Q ψ φ z =
      (1 / 4 : ℂ) * (((1 / Real.pi : ℂ) * ∫ z in planarMomentDomain I, Q (ψ + φ) (ψ + φ) z) -
        ((1 / Real.pi : ℂ) * ∫ z in planarMomentDomain I, Q (ψ - φ) (ψ - φ) z) -
        Complex.I * ((1 / Real.pi : ℂ) *
          ∫ z in planarMomentDomain I, Q (ψ + Complex.I • φ) (ψ + Complex.I • φ) z) +
        Complex.I * ((1 / Real.pi : ℂ) *
          ∫ z in planarMomentDomain I, Q (ψ - Complex.I • φ) (ψ - Complex.I • φ) z)) := by
    have hfun : Q ψ φ = fun z ↦ (1 / 4 : ℂ) *
        (Q (ψ + φ) (ψ + φ) z - Q (ψ - φ) (ψ - φ) z -
          Complex.I * Q (ψ + Complex.I • φ) (ψ + Complex.I • φ) z +
          Complex.I * Q (ψ - Complex.I • φ) (ψ - Complex.I • φ) z) := funext hpol
    have hd3m := hd3.1.const_mul Complex.I
    have hd4m := hd4.1.const_mul Complex.I
    have h12 := hd1.1.sub hd2.1
    have h123 := h12.sub hd3m
    have ha := integral_add h123 hd4m
    have hs1 := integral_sub h12 hd3m
    have hs2 := integral_sub hd1.1 hd2.1
    simp only [Pi.sub_apply] at ha hs1 hs2
    rw [hfun, integral_const_mul, ha, hs1, hs2, integral_const_mul, integral_const_mul]
    ring
  change (1 / Real.pi : ℂ) * ∫ z in planarMomentDomain I, Q ψ φ z = ⟪ψ, φ⟫_ℂ
  rw [hint_eq, hd1.2, hd2.2, hd3.2, hd4.2]
  have hnorm_inner : ∀ u : BosonicFockSpace, (‖u‖ ^ 2 : ℂ) = ⟪u, u⟫_ℂ :=
    fun u ↦ (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u).symm
  rw [hnorm_inner, hnorm_inner, hnorm_inner, hnorm_inner]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_I]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    (1 / 4 : ℂ) * (⟪ψ, ψ⟫_ℂ + ⟪φ, ψ⟫_ℂ + (⟪ψ, φ⟫_ℂ + ⟪φ, φ⟫_ℂ) -
        (⟪ψ, ψ⟫_ℂ - ⟪φ, ψ⟫_ℂ - (⟪ψ, φ⟫_ℂ - ⟪φ, φ⟫_ℂ)) -
        Complex.I * (⟪ψ, ψ⟫_ℂ + -Complex.I * ⟪φ, ψ⟫_ℂ +
          Complex.I * (⟪ψ, φ⟫_ℂ + -Complex.I * ⟪φ, φ⟫_ℂ)) +
        Complex.I * (⟪ψ, ψ⟫_ℂ - -Complex.I * ⟪φ, ψ⟫_ℂ -
          Complex.I * (⟪ψ, φ⟫_ℂ - -Complex.I * ⟪φ, φ⟫_ℂ))) =
      (1 / 2 : ℂ) * (⟪ψ, φ⟫_ℂ + ⟪φ, ψ⟫_ℂ) -
        (1 / 2 : ℂ) * Complex.I ^ 2 * (⟪ψ, φ⟫_ℂ - ⟪φ, ψ⟫_ℂ) := by ring
    _ = ⟪ψ, φ⟫_ℂ := by rw [hI2]; ring

/-- **Converse Klauder--Penson resolution theorem**: if the planar resolution integral reproduces
unit norm on every photon-number ket $|n\rangle$, then `w` solves the moment problem
$\int_I w(x) x^n\,dx = {}_p\rho_q(n)$ for all $n \in \mathbb{N}$. -/
theorem moment_eq_of_inner_resolutionOfIdentity {p q : ℕ}
    {α : Fin p → ℝ} {β : Fin q → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    {I : Set ℝ} (hI_meas : MeasurableSet I) (hI_pos : I ⊆ Ioi 0)
    (hconv : ∀ x ∈ I, p < q + 1 ∨ (p = q + 1 ∧ x < 1))
    {w : ℝ → ℝ} (hw_int : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦ w x * x ^ n) I)
    (hres : ∀ n : ℕ,
      (1 / Real.pi : ℂ) * ∫ z in planarMomentDomain I,
        (w (‖z‖ ^ 2) * genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
          ⟪fockKet n, hypergeomCoherentState α β z⟫_ℂ *
          ⟪hypergeomCoherentState α β z, fockKet n⟫_ℂ = 1) :
    ∀ n : ℕ, ∫ x in I, w x * x ^ n = hypergeomRho α β n := by
  intro n
  have hw0 : AEStronglyMeasurable (fun x : ℝ ↦ (w x : ℂ)) (volume.restrict I) := by
    have h0 := hw_int 0
    simp only [pow_zero, mul_one] at h0
    exact (Complex.continuous_ofReal.measurable.comp_aemeasurable
      h0.1.aemeasurable).aestronglyMeasurable
  have hnorm_int : IntegrableOn
      (fun x : ℝ ↦ ‖(w x : ℂ)‖ * x ^ (((n + n : ℕ) : ℝ) / 2)) I := by
    have hwn : IntegrableOn (fun x : ℝ ↦ ‖w x * x ^ n‖) I := (hw_int n).norm
    refine hwn.congr_fun (fun x hx ↦ ?_) hI_meas
    have hxpos : 0 < x := hI_pos hx
    dsimp only
    rw [norm_mul, Complex.norm_real,
      show ((n + n : ℕ) : ℝ) / 2 = (n : ℝ) by push_cast; ring, Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg hxpos.le n)]
  have hang := integral_planar_angular_moment hI_meas hI_pos hw0 (m := n) (k := n) hnorm_int
  have hite : (if n = n then ∫ x in I, (w x : ℂ) * (x : ℂ) ^ n else 0) =
      ∫ x in I, (w x : ℂ) * (x : ℂ) ^ n := ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne
  rw [hite] at hang
  have hcongr : ∫ z in planarMomentDomain I,
      (w (‖z‖ ^ 2) * genHypergeomReal α β (‖z‖ ^ 2) : ℂ) *
        ⟪fockKet n, hypergeomCoherentState α β z⟫_ℂ *
        ⟪hypergeomCoherentState α β z, fockKet n⟫_ℂ =
      (hypergeomRho α β n : ℂ)⁻¹ *
        ∫ z in planarMomentDomain I, (w (‖z‖ ^ 2) : ℂ) * (starRingEnd ℂ z) ^ n * z ^ n := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_planarMomentDomain hI_meas) fun z hz ↦ ?_
    have hz_conv : p < q + 1 ∨ (p = q + 1 ∧ ‖z‖ < 1) := by
      rcases hconv (‖z‖ ^ 2) hz with h | ⟨hpq, hlt⟩
      · exact Or.inl h
      · exact Or.inr ⟨hpq, (sq_lt_one_iff₀ (norm_nonneg z)).mp hlt⟩
    have hz_sum : Summable (fun m : ℕ ↦ (‖z‖ ^ 2) ^ m / hypergeomRho α β m) := by
      have hw : p < q + 1 ∨ (p = q + 1 ∧ ‖((‖z‖ ^ 2 : ℝ) : ℂ)‖ < 1) := by
        rcases hconv (‖z‖ ^ 2) hz with h | ⟨hpq, hlt⟩
        · exact Or.inl h
        · refine Or.inr ⟨hpq, ?_⟩
          rwa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      simpa [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] using
        summable_norm_pow_div_hypergeomRho hα hβ hw
    have hF_pos : 0 < genHypergeomReal α β (‖z‖ ^ 2) :=
      genHypergeomReal_pos (sq_nonneg _) hα hβ hz_sum
    have hrho_pos : 0 < hypergeomRho α β n := hypergeomRho_pos hα hβ n
    rw [inner_fockKet_left, inner_fockKet_right,
      hypergeomCoherentState_apply_of_mem hα hβ hz_conv n, map_mul, map_inv₀,
      Complex.conj_ofReal, map_div₀, map_pow, Complex.conj_ofReal]
    have hF_sq : (Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2)) : ℂ) *
        (Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2)) : ℂ) =
        (genHypergeomReal α β (‖z‖ ^ 2) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hF_pos.le]
    have hrho_sq : (Real.sqrt (hypergeomRho α β n) : ℂ) *
        (Real.sqrt (hypergeomRho α β n) : ℂ) = (hypergeomRho α β n : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hrho_pos.le]
    have hF_ne : (Real.sqrt (genHypergeomReal α β (‖z‖ ^ 2)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hF_pos).ne'
    have hrho_ne : (Real.sqrt (hypergeomRho α β n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hrho_pos).ne'
    rw [← hF_sq, ← hrho_sq]
    field_simp
  have hn := hres n
  rw [hcongr, ← mul_assoc, mul_comm (1 / Real.pi : ℂ), mul_assoc, hang] at hn
  have hreal_int : ∫ x in I, (w x : ℂ) * (x : ℂ) ^ n = ((∫ x in I, w x * x ^ n : ℝ) : ℂ) := by
    have hcoe : (∫ x in I, ((w x * x ^ n : ℝ) : ℂ)) = ((∫ x in I, w x * x ^ n : ℝ) : ℂ) :=
      integral_ofReal
    rw [← hcoe]
    refine setIntegral_congr_fun hI_meas fun x _ ↦ ?_
    push_cast; rfl
  rw [hreal_int] at hn
  have hrho_ne : hypergeomRho α β n ≠ 0 := hypergeomRho_ne_zero hα hβ n
  have hn_re := congrArg Complex.re hn
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.one_re] at hn_re
  exact ((inv_mul_eq_one₀ hrho_ne).mp hn_re).symm


end Papers.arxiv_1910_08180
end
