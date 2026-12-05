module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjali Jaiswal, D. Bahuguna, "Study of
   fractional evolution equations involving Hilfer fractional derivative of order $1<\gamma<2$
   and type $0 \leq \delta \leq 1$", arXiv:1907.11470, https://arxiv.org/abs/1907.11470.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_11470.WeightedCauchySpace

import Papers.arxiv_1907_11470.LinearCauchy
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Inhomogeneous Duhamel Integral and Strong Solution Theorems

Inhomogeneous Duhamel propagator convolution
$\int_0^t P_{\gamma, \delta}(t - s)\eta(s)\,\mathrm{d}s$, its continuity, domain invariance,
generator commutation, and companion-integral identities, and the inhomogeneous linear
strong-solution theorems (in both Carathéodory $L^1$ and classical $C^2$ forms) for Section 5 of
`arXiv:1907.11470` (Anjali Jaiswal and D. Bahuguna, *Study of fractional evolution equations
involving Hilfer fractional derivative of order $1 < \gamma < 2$ and type $0 \leq \delta \leq 1$*),
proved under standard Lean axioms.

## Main declarations

- `inhomogeneousDuhamel`, `inhomogeneousLinearSol`, `continuousOn_Icc_inhomogeneousDuhamel`,
  `inhomogeneousDuhamel_mem_domain`, `hilferCompanionIntegral_inhomogeneousDuhamel`,
  `hasDerivAt_hilferCompanionIntegral_inhomogeneousDuhamel`: Duhamel convolution and regularity.
- `isInhomogeneousCaratheodorySolution_inhomogeneousLinearSol_zero_type`,
  `isInhomogeneousCaratheodorySolution_inhomogeneousLinearSol`,
  `isInhomogeneousStrongSolution_inhomogeneousLinearSol_zero_type`,
  `isInhomogeneousStrongSolution_inhomogeneousLinearSol`: Carathéodory and classical strong
  solution theorems for the linear inhomogeneous Hilfer Cauchy problem (Theorem 4).

## Source correspondence

`main.tex` (`arXiv:1907.11470`, Section 5, lines 565–597): Theorem 4 and its Duhamel
fractional-integral identities.
-/

@[expose] public section

namespace Papers.arxiv_1907_11470
open Filter Function MeasureTheory Set
open scoped Topology

/-! ### Inhomogeneous Duhamel Integral and Strong Solution Theorems -/

section InhomogeneousStrongSolutions
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Inhomogeneous Duhamel integral $\int_0^t P_{\gamma, \delta}(t - s) \eta(s)\,\mathrm{d}s$ for
$t > 0$ (extended by $0$ for $t \le 0$). -/
noncomputable def inhomogeneousDuhamel (γ δ : ℝ) (C : ℝ → (X →L[ℝ] X)) (η : ℝ → X) (t : ℝ) : X :=
  if 0 < t then ∫ s in (0 : ℝ)..t, propagatorPCLM γ δ C (t - s) (η s) else 0
/-- Full inhomogeneous linear trajectory $C(t)x + S_{\gamma, \delta}(t)y +
\int_0^t P_{\gamma, \delta}(t - s) \eta(s)\,\mathrm{d}s$. -/
noncomputable def inhomogeneousLinearSol (γ δ : ℝ) (C : ℝ → (X →L[ℝ] X)) (x y : X)
    (η : ℝ → X) (t : ℝ) : X := C t x + associatedSineCLM C t y + inhomogeneousDuhamel γ δ C η t
lemma inhomogeneousDuhamel_def (γ δ : ℝ) (C : ℝ → (X →L[ℝ] X)) (η : ℝ → X) (t : ℝ) :
    inhomogeneousDuhamel γ δ C η t =
      if 0 < t then ∫ s in (0 : ℝ)..t, propagatorPCLM γ δ C (t - s) (η s) else 0 := rfl
lemma inhomogeneousLinearSol_def (γ δ : ℝ) (C : ℝ → (X →L[ℝ] X)) (x y : X) (η : ℝ → X) (t : ℝ) :
    inhomogeneousLinearSol γ δ C x y η t =
      C t x + associatedSineCLM C t y + inhomogeneousDuhamel γ δ C η t := rfl
@[simp, grind =] theorem inhomogeneousDuhamel_of_pos (γ δ : ℝ) (C : ℝ → (X →L[ℝ] X))
    (η : ℝ → X) {t : ℝ} (ht : 0 < t) :
    inhomogeneousDuhamel γ δ C η t = ∫ s in (0 : ℝ)..t, propagatorPCLM γ δ C (t - s) (η s) :=
  ite_eq_left_iff.mpr fun h ↦ (h ht).elim
@[simp, grind =] theorem inhomogeneousDuhamel_of_nonpos (γ δ : ℝ) (C : ℝ → (X →L[ℝ] X))
    (η : ℝ → X) {t : ℝ} (ht : t ≤ 0) : inhomogeneousDuhamel γ δ C η t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (ht.not_gt h).elim
@[grind =] theorem inhomogeneousDuhamel_zero (γ δ : ℝ) (C : ℝ → (X →L[ℝ] X)) (η : ℝ → X) :
    inhomogeneousDuhamel γ δ C η 0 = 0 := inhomogeneousDuhamel_of_nonpos γ δ C η le_rfl
private lemma c2_of_deriv {U : Set ℝ} (hU : IsOpen U) {f f' f'' : ℝ → X}
    (hd1 : ∀ t ∈ U, HasDerivAt f (f' t) t) (hd2 : ∀ t ∈ U, HasDerivAt f' (f'' t) t)
    (hc : ContinuousOn f'' U) : ContDiffOn ℝ 2 f U := by
  have hc1 : ContDiffOn ℝ 1 f' U := (contDiffOn_one_iff_derivWithin hU.uniqueDiffOn).mpr
    ⟨fun t ht ↦ (hd2 t ht).differentiableAt.differentiableWithinAt,
      hc.congr fun t ht ↦ by rw [derivWithin_of_isOpen hU ht, (hd2 t ht).deriv]⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_derivWithin
    hU.uniqueDiffOn]
  exact ⟨fun t ht ↦ (hd1 t ht).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h,
    hc1.congr fun t ht ↦ by rw [derivWithin_of_isOpen hU ht, (hd1 t ht).deriv]⟩
private lemma rlInt_of_cont {α T : ℝ} (hα : 0 < α) {g : ℝ → X} (hg_int : IntegrableOn g (Ioc 0 T))
    (hg_cont : ContinuousOn g (Ioo 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    RiemannLiouvilleIntegrable α 0 g t := by
  let m : ℝ := t / 2; have hm0 : 0 < m := half_pos ht.1; have hmt : m < t := half_lt_self ht.1
  have hleft := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hm0.le).mpr
    (hg_int.mono_set (Ioc_subset_Ioc_right (hmt.trans ht.2).le))).continuousOn_smul
    (f := fun s ↦ (t - s) ^ (α - 1) / Real.Gamma α) (by
      rw [uIcc_of_le hm0.le]; exact (((continuousOn_const (s := Icc 0 m)).sub
        continuousOn_id).rpow_const fun _ hs ↦ Or.inl (by dsimp; linarith [hs.2])).div_const _)
  have hrpow : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (α - 1) / Real.Gamma α) volume m t := by
    simpa [sub_self] using (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - m)
      (by linarith : -1 < α - 1)).div_const (Real.Gamma α)).comp_sub_left t).symm
  refine riemannLiouvilleIntegrable_iff.mpr ((intervalIntegrable_iff_integrableOn_Ioo_of_le
    ht.1.le).mp (hleft.trans (hrpow.smul_continuousOn ?_)))
  rw [uIcc_of_le hmt.le]; exact hg_cont.mono fun _ hs ↦ ⟨hm0.trans_le hs.1, hs.2.trans_lt ht.2⟩
private lemma diffAt_deriv_c2 {U : Set ℝ} (hU : IsOpen U) {f : ℝ → X} (hc2 : ContDiffOn ℝ 2 f U)
    {t : ℝ} (ht : t ∈ U) : DifferentiableAt ℝ (deriv f) t :=
  ((hc2.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hU.uniqueDiffOn).congr
    fun _ hs ↦ by rw [iteratedDerivWithin_of_isOpen hU hs, iteratedDeriv_one]).differentiableAt
    (hU.mem_nhds ht)
private lemma cont_prim {T : ℝ} (hT : 0 ≤ T) {g : ℝ → X} (hg : IntegrableOn g (Ioc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (Icc 0 T) := by
  simpa [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hg)
    (by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)
private lemma conv_slice_int {T K p : ℝ} {P : ℝ → (X →L[ℝ] X)} {g : ℝ → X} (hp : 0 ≤ p)
    (hK : 0 ≤ K) (hP_cont : ∀ x : X, ContinuousOn (fun s ↦ P s x) (Ioi 0))
    (hP_bd : ∀ s ∈ Ioc 0 T, ‖P s‖ ≤ K * s ^ p) (hg : IntegrableOn g (Ioc 0 T))
    {t : ℝ} (ht : t ∈ Ioc 0 T) : IntegrableOn (fun s ↦ P (t - s) (g s)) (Ioc 0 t) := by
  have hg_t := hg.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2))
  refine IntegrableOn.congr_set_ae ((hg_t.norm.const_mul (K * t ^ p)).mono'
    (aestronglyMeasurable_clm_apply (fun x ↦ ((hP_cont x).comp
      ((continuousOn_const (s := Ioo 0 t)).sub continuousOn_id)
      fun _ hs ↦ sub_pos.mpr hs.2).aestronglyMeasurable measurableSet_Ioo)
      hg_t.aestronglyMeasurable) ?_) Ioo_ae_eq_Ioc.symm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact ((P (t - s)).le_opNorm (g s)).trans (mul_le_mul_of_nonneg_right
    ((hP_bd _ ⟨sub_pos.mpr hs.2, (sub_lt_self t hs.1).le.trans ht.2⟩).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_pos.mpr hs.2).le
        (sub_lt_self t hs.1).le hp) hK)) (norm_nonneg _)) |>.trans_eq (by ring)
private lemma conv_cont {T K p : ℝ} {P : ℝ → (X →L[ℝ] X)} {g : ℝ → X} (hp : 0 < p) (hT : 0 < T)
    (hK : 0 ≤ K) (hP_np : ∀ u ≤ 0, P u = 0)
    (hP_cont : ∀ x : X, ContinuousOn (fun s ↦ P s x) (Ici 0))
    (hP_bd : ∀ s ∈ Ioc 0 T, ‖P s‖ ≤ K * s ^ p) (hg : IntegrableOn g (Ioc 0 T)) :
    ContinuousOn (fun t ↦ if 0 < t then ∫ s in (0 : ℝ)..t, P (t - s) (g s) else 0) (Icc 0 T) := by
  have hP_all : ∀ x : X, Continuous (fun u ↦ P u x) := fun x ↦ by
    rw [continuous_iff_continuousAt]; intro u; rcases lt_trichotomy u 0 with hu | rfl | hu
    · exact (continuousAt_const (y := (0 : X))).congr (eventuallyEq_of_mem (Iio_mem_nhds hu)
        fun v (hv : v < 0) ↦ by simp [hP_np v hv.le])
    · have hc0 : ContinuousWithinAt (fun _ : ℝ ↦ (0 : X)) (Iic 0) 0 := continuousWithinAt_const
      exact continuousAt_iff_continuous_left_right.mpr
        ⟨hc0.congr (fun v hv ↦ by simp [hP_np v (mem_Iic.mp hv)]) (by simp [hP_np 0 le_rfl]),
          (hP_cont x 0 le_rfl).congr (fun _ _ ↦ rfl) rfl⟩
    · exact (hP_cont x).continuousAt (Ici_mem_nhds hu)
  have hg_oo := hg.mono_set Ioo_subset_Ioc_self
  refine (continuousOn_of_dominated (bound := fun s ↦ (K * T ^ p) * ‖g s‖)
    (μ := volume.restrict (Ioo 0 T)) (F := fun t s ↦ P (t - s) (g s))
    (fun t _ ↦ aestronglyMeasurable_clm_apply
      (fun x ↦ ((hP_all x).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      hg_oo.aestronglyMeasurable)
    (fun t ht ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rcases le_or_gt (t - s) 0 with hnp | hpos
      · simp only [hP_np _ hnp, zero_apply, norm_zero]
        exact mul_nonneg (mul_nonneg hK (Real.rpow_nonneg hT.le _)) (norm_nonneg _)
      · exact (P (t - s)).le_opNorm (g s) |>.trans (mul_le_mul_of_nonneg_right
          ((hP_bd _ ⟨hpos, by linarith [hs.1, ht.2]⟩).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hpos.le (by linarith [hs.1, ht.2]) hp.le) hK)) (norm_nonneg _)))
    (hg_oo.norm.const_mul _)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _ t _
        exact ((hP_all (g s)).comp (continuous_id.sub continuous_const)).continuousWithinAt)).congr
    fun t ht ↦ ?_
  dsimp only; rcases ht.1.eq_or_lt with rfl | ht0
  · simp only [lt_self_iff_false, ↓reduceIte]; symm
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      rw [hP_np (0 - s) (sub_nonpos.mpr hs.1.le), zero_apply]
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ht0).elim, intervalIntegral.integral_of_le ht0.le,
      integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo,
      ← integral_indicator measurableSet_Ioo]; congr 1; ext s; by_cases hs : s ∈ Ioo 0 T
    · by_cases hst : s < t; · simp [hs, hs.1, hst]
      rw [indicator_of_notMem (fun (h : s ∈ Ioo 0 t) ↦ hst h.2), indicator_of_mem hs,
        hP_np _ (sub_nonpos.mpr (not_lt.mp hst)), zero_apply]
    · rw [indicator_of_notMem (fun h ↦ hs (Ioo_subset_Ioo_right ht.2 h)), indicator_of_notMem hs]

variable [CompleteSpace X]

/-- Continuity of `inhomogeneousDuhamel γ δ C η` on $[0, T]$ when $\eta \in L^1((0, T]; X)$. -/
theorem continuousOn_Icc_inhomogeneousDuhamel {γ δ T : ℝ} {C : ℝ → (X →L[ℝ] X)} {η : ℝ → X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) (hT : 0 < T) (hη : IntegrableOn η (Ioc 0 T)) :
    ContinuousOn (inhomogeneousDuhamel γ δ C η) (Icc 0 T) := by
  have h1α : 0 < 1 - δ * (2 - γ) := one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁
  obtain ⟨K, hK, hbd₀⟩ := exists_norm_opRLIntegralCLM_cosine_le hγ₁ hγ₂ hδ₀ hC h1α hT
  have hbd : ∀ s ∈ Ioc 0 T, ‖propagatorPCLM γ δ C s‖ ≤ K * s ^ (γ - 1) := fun s hs ↦ by
    have hclm : propagatorPCLM γ δ C s = opRLIntegralCLM (1 - δ * (2 - γ)) C s := by
      ext x; rw [propagatorPCLM_apply_of_isFractionalCosineFamily hγ₁ hγ₂ hδ₀ hδ₁ hC hs.1 x,
        opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC h1α s x, propagatorPVal_def]
    rw [hclm]; simpa [show 1 - δ * (2 - γ) + γ + δ * (2 - γ) - 2 = γ - 1 by ring] using hbd₀ s hs
  have hlt : (1 - δ) * (2 - γ) < 1 - δ * (2 - γ) := by
    linarith [hilferCompExp_lt_one hγ₁ hγ₂ hδ₀, hilferCompExp_def γ δ]
  exact (conv_cont (sub_pos.mpr hγ₁) hT hK (fun _ hu ↦ propagatorPCLM_of_nonpos γ δ C hu)
    (fun x ↦ (continuousOn_Ici_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC h1α hlt x).congr fun s hs ↦ by
      rcases (mem_Ici.mp hs).eq_or_lt with rfl | hs0
      · simp [opRLIntegralVal_def, riemannLiouvilleIntegral_same]
      · exact propagatorPCLM_apply_of_isFractionalCosineFamily hγ₁ hγ₂ hδ₀ hδ₁ hC hs0 x)
    hbd hη).congr fun _ _ ↦ rfl
/-- Right-hand limit $\lim_{t \to 0^+} \int_0^t P_{\gamma, \delta}(t - s)\eta(s)\,\mathrm{d}s = 0$
for $\eta \in L^1((0, T]; X)$. -/
theorem tendsto_inhomogeneousDuhamel_zero {γ δ T : ℝ} {C : ℝ → (X →L[ℝ] X)} {η : ℝ → X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) (hT : 0 < T) (hη : IntegrableOn η (Ioc 0 T)) :
    Tendsto (inhomogeneousDuhamel γ δ C η) (𝓝[>] 0) (𝓝 0) := by
  simpa [inhomogeneousDuhamel_zero] using
    ((continuousOn_Icc_inhomogeneousDuhamel hγ₁ hγ₂ hδ₀ hδ₁ hC hT hη) 0 ⟨le_rfl, hT.le⟩).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hT) Ioc_subset_Icc_self))
private lemma duhamel_opRL {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hC : IsFractionalCosineFamily γ δ C) (g : ℝ → X) (ht : 0 < t) :
    inhomogeneousDuhamel γ δ C g t =
      ∫ s in (0 : ℝ)..t, opRLIntegralVal (1 - δ * (2 - γ)) C (t - s) (g s) := by
  rw [inhomogeneousDuhamel_of_pos γ δ C g ht]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.le] at hs; rcases (sub_nonneg.mpr hs.2).eq_or_lt with h0 | hts
  · simp [← h0, opRLIntegralVal_def, riemannLiouvilleIntegral_same]
  · rw [propagatorPCLM_apply_of_isFractionalCosineFamily hγ₁ hγ₂ hδ₀ hδ₁ hC hts, propagatorPVal_def]
private lemma opRL_one_eq_sine_conv {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C) (g : ℝ → X) (ht : 0 < t) :
    ∫ s in (0 : ℝ)..t, opRLIntegralVal 1 C (t - s) (g s) =
      ∫ s in (0 : ℝ)..t, associatedSineCLM C (t - s) (g s) :=
  intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le ht.le] at hs
    exact (associatedSineCLM_apply_eq_opRLIntegralVal_one hγ₁ hγ₂ hδ₀ hC
      (sub_nonneg.mpr hs.2) _).symm
/-- Convolution associativity $(P_{\gamma, \delta} * \widetilde{I}_{0^+}^{\delta(2 - \gamma)}
\varphi)(t) = (S_{\gamma, \delta} * \varphi)(t)$ on $(0, T]$ for $\varphi \in L^1((0, T]; X)$. -/
theorem inhomogeneousDuhamel_unitalRL_eq_sine_conv {γ δ T : ℝ} {C : ℝ → (X →L[ℝ] X)} {φ : ℝ → X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) (hT : 0 < T) (hφ : IntegrableOn φ (Ioc 0 T))
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    inhomogeneousDuhamel γ δ C (unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0 φ) t =
      ∫ s in (0 : ℝ)..t, associatedSineCLM C (t - s) (φ s) := by
  rw [duhamel_opRL hγ₁ hγ₂ hδ₀ hδ₁ hC _ ht.1]
  have h1α : 0 < 1 - δ * (2 - γ) := one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁
  rcases hδ₀.eq_or_lt with rfl | hδ_pos
  · simpa only [zero_mul, unitalRiemannLiouvilleIntegral_zero_order_fun, sub_zero] using
      opRL_one_eq_sine_conv hγ₁ hγ₂ le_rfl hC φ ht.1
  · have hα : 0 < δ * (2 - γ) := mul_pos hδ_pos (sub_pos.mpr hγ₂)
    rw [show (∫ s in (0 : ℝ)..t, opRLIntegralVal (1 - δ * (2 - γ)) C (t - s)
        (unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0 φ s)) =
        ∫ s in (0 : ℝ)..t, opRLIntegralCLM (1 - δ * (2 - γ)) C (t - s)
          (riemannLiouvilleIntegral (δ * (2 - γ)) 0 φ s) from
        intervalIntegral.integral_congr fun s _ ↦ by
          rw [unitalRiemannLiouvilleIntegral_of_pos hα,
            opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ_pos.le hC h1α],
      integral_opRLIntegralCLM_riemannLiouvilleIntegral_cosine hγ₁ hγ₂ hδ_pos.le hC hα h1α hT hφ
        (by linarith) ht,
      show δ * (2 - γ) + (1 - δ * (2 - γ)) = 1 by ring,
      opRL_one_eq_sine_conv hγ₁ hγ₂ hδ_pos.le hC φ ht.1]
/-- Domain membership and generator commutation for the inhomogeneous Duhamel term on $(0, T]$. -/
theorem inhomogeneousDuhamel_mem_domain {γ δ T : ℝ} {C : ℝ → (X →L[ℝ] X)} {φ A_φ η : ℝ → X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hC : IsFractionalCosineFamily γ δ C)
    (hT : 0 < T) (hφ : IntegrableOn φ (Ioc 0 T)) (hAφ : IntegrableOn A_φ (Ioc 0 T))
    (hmem : ∀ t ∈ Ioc 0 T, ∃ hm : φ t ∈ (fractionalCosineGenerator γ δ C).domain,
      fractionalCosineGenerator γ δ C ⟨φ t, hm⟩ = A_φ t)
    (hη : η = unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0 φ) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ∃ hm : inhomogeneousDuhamel γ δ C η t ∈ (fractionalCosineGenerator γ δ C).domain,
      fractionalCosineGenerator γ δ C ⟨inhomogeneousDuhamel γ δ C η t, hm⟩ =
        inhomogeneousDuhamel γ δ C (unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0 A_φ) t := by
  let A := fractionalCosineGenerator γ δ C
  obtain ⟨K, hK, hbd₀⟩ := exists_norm_opRLIntegralCLM_cosine_le hγ₁ hγ₂ hδ₀ hC zero_lt_one hT
  have hS_bd : ∀ s ∈ Ioc 0 T, ‖associatedSineCLM C s‖ ≤ K * s ^ (γ + δ * (2 - γ) - 1) :=
    fun s hs ↦ by
      have hclm : associatedSineCLM C s = opRLIntegralCLM 1 C s := by
        ext x; rw [associatedSineCLM_apply_eq_opRLIntegralVal_one hγ₁ hγ₂ hδ₀ hC hs.1.le x,
          opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC zero_lt_one s x]
      rw [hclm]; simpa [show 1 + γ + δ * (2 - γ) - 2 = γ + δ * (2 - γ) - 1 by ring] using hbd₀ s hs
  have hsin : 0 ≤ γ + δ * (2 - γ) - 1 := (hilferSinExp_pos hγ₁ hγ₂ hδ₀).le
  have hS_cont := continuousOn_associatedSineCLM_of_isFractionalCosineFamily hγ₁ hγ₂ hδ₀ hC
  obtain ⟨hm, hEq⟩ := setIntegral_mem_and_apply_of_isClosed
    (isClosed_fractionalCosineGenerator hγ₁ hγ₂ hδ₀ hC) measurableSet_Ioc
    (fun s hs ↦ by
      obtain ⟨hφs, hAφs⟩ := hmem s ⟨hs.1, hs.2.trans ht.2⟩
      rcases (sub_nonneg.mpr hs.2).eq_or_lt with h0 | hts
      · simp only [← h0, associatedSineCLM_zero, zero_apply]; exact ⟨A.domain.zero_mem, A.map_zero⟩
      · exact ⟨associatedSineCLM_mem_domain_generator hγ₁ hγ₂ hδ₀ hC hts hφs,
          (fractionalCosineGenerator_associatedSineCLM_eq hγ₁ hγ₂ hδ₀ hC hts hφs).trans
            (congrArg _ hAφs)⟩)
    (conv_slice_int hsin hK hS_cont hS_bd hφ ht) (conv_slice_int hsin hK hS_cont hS_bd hAφ ht)
  have h_lhs : inhomogeneousDuhamel γ δ C η t = ∫ s in Ioc 0 t, associatedSineCLM C (t - s) (φ s) :=
    by rw [hη, inhomogeneousDuhamel_unitalRL_eq_sine_conv hγ₁ hγ₂ hδ₀ hδ₁ hC hT hφ ht,
        intervalIntegral.integral_of_le ht.1.le]
  refine ⟨h_lhs ▸ hm, ?_⟩
  rw [show (⟨inhomogeneousDuhamel γ δ C η t, h_lhs ▸ hm⟩ : A.domain) = ⟨_, hm⟩ by ext; exact h_lhs,
    hEq, inhomogeneousDuhamel_unitalRL_eq_sine_conv hγ₁ hγ₂ hδ₀ hδ₁ hC hT hAφ ht,
    intervalIntegral.integral_of_le ht.1.le]
/-- Companion fractional integral identity for the inhomogeneous Duhamel term on $(0, T]$. -/
theorem hilferCompanionIntegral_inhomogeneousDuhamel {γ δ T : ℝ} {C : ℝ → (X →L[ℝ] X)}
    {φ A_φ η : ℝ → X} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) (hT : 0 < T) (hφ : IntegrableOn φ (Ioc 0 T))
    (hAφ : IntegrableOn A_φ (Ioc 0 T))
    (hmem : ∀ t ∈ Ioc 0 T, ∃ hm : φ t ∈ (fractionalCosineGenerator γ δ C).domain,
      fractionalCosineGenerator γ δ C ⟨φ t, hm⟩ = A_φ t)
    (hη : η = unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0 φ) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    hilferCompanionIntegral γ δ (inhomogeneousDuhamel γ δ C η) t = riemannLiouvilleIntegral 2 0 φ t
      + ∫ s in (0 : ℝ)..t, opRLIntegralVal (3 - δ * (2 - γ)) C (t - s) (A_φ s) := by
  have h_eq : EqOn (inhomogeneousDuhamel γ δ C η)
      (fun τ ↦ ∫ s in (0 : ℝ)..τ, associatedSineCLM C (τ - s) (φ s)) (Ioc 0 T) := fun _ hτ ↦ by
    rw [hη]; exact inhomogeneousDuhamel_unitalRL_eq_sine_conv hγ₁ hγ₂ hδ₀ hδ₁ hC hT hφ hτ
  let ν := γ + δ * (2 - γ); have hν_ge : 1 ≤ ν := (hilferParamTwo_gt_one hγ₁ hγ₂ hδ₀).le
  have hγ1 : 0 < γ + 1 := by linarith
  have hGν : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos (zero_lt_one.trans_le hν_ge)
  obtain ⟨K₁, hK₁, hbd₁⟩ := exists_norm_opRLIntegralCLM_cosine_le hγ₁ hγ₂ hδ₀ hC hγ1 hT
  have hP1 : ∀ x : X, ContinuousOn (fun s ↦ opRLIntegralCLM (γ + 1) C s x) (Ioi 0) :=
    fun x ↦ (continuousOn_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC hγ1 x).congr
      fun s _ ↦ opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC hγ1 s x
  have h_split : ∀ τ ∈ Ioc 0 T, (∫ s in (0 : ℝ)..τ, associatedSineCLM C (τ - s) (φ s)) =
      riemannLiouvilleIntegral ν 0 φ τ +
        ∫ s in (0 : ℝ)..τ, opRLIntegralVal (γ + 1) C (τ - s) (A_φ s) := fun τ hτ ↦ by
    have hφ_τ := hφ.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hτ.2))
    have hk_int : IntegrableOn (fun s ↦ rlKernel ν (τ - s) • φ s) (Ioo 0 τ) := by
      refine (hφ_τ.norm.const_mul (τ ^ (ν - 1) / Real.Gamma ν)).mono'
        (((((continuousOn_const (s := Ioo 0 τ)).sub continuousOn_id).rpow_const
          fun _ hs ↦ Or.inl (sub_pos.mpr hs.2).ne').div_const _).aestronglyMeasurable
          measurableSet_Ioo |>.smul hφ_τ.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [norm_smul, rlKernel_def, Real.norm_of_nonneg (div_nonneg
        (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hGν.le)]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Real.rpow_le_rpow
        (sub_pos.mpr hs.2).le (sub_lt_self τ hs.1).le (sub_nonneg.mpr hν_ge)) hGν.le)
        (norm_nonneg _)
    have hop_int : IntegrableOn (fun s ↦ opRLIntegralVal (γ + 1) C (τ - s) (A_φ s)) (Ioo 0 τ) :=
      ((conv_slice_int (by linarith [hilferSinExp_pos hγ₁ hγ₂ hδ₀]) hK₁ hP1 hbd₁ hAφ hτ).mono_set
        Ioo_subset_Ioc_self).congr_fun (fun _ _ ↦ opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC
          hγ1 _ _) measurableSet_Ioo
    rw [intervalIntegral.integral_of_le hτ.1.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        obtain ⟨hφs, hAφs⟩ := hmem s ⟨hs.1, hs.2.le.trans hτ.2⟩
        rw [associatedSineCLM_eq_rlKernel_add_opRLIntegral_generator hγ₁ hγ₂ hδ₀ hC
          (sub_pos.mpr hs.2) hφs, hAφs],
      integral_add hk_int hop_int, riemannLiouvilleIntegral_def,
      intervalIntegral.integral_of_le hτ.1.le, integral_Ioc_eq_integral_Ioo]; rfl
  rcases hδ₁.eq_or_lt with rfl | hδ_lt
  · rw [hilferCompanionIntegral_one_right, h_eq ht]; dsimp only
    rw [h_split t ht, show ν = 2 by dsimp [ν]; ring, show 3 - 1 * (2 - γ) = γ + 1 by ring]
  · let μ := (1 - δ) * (2 - γ); have hμ : 0 < μ := mul_pos (sub_pos.mpr hδ_lt) (sub_pos.mpr hγ₂)
    obtain ⟨hrl_int, hrl_eq⟩ := riemannLiouvilleIntegral_comp_of_one_le hμ hν_ge hφ ht
    obtain ⟨hop_int, hop_swap⟩ := riemannLiouvilleIntegral_opRLIntegralVal_conv_cosine
      hγ₁ hγ₂ hδ₀ hC hμ hγ1 hT hAφ (by linarith [hilferSinExp_pos hγ₁ hγ₂ hδ₀]) ht
    rw [hilferCompanionIntegral_of_lt_one hγ₂ hδ_lt]
    change riemannLiouvilleIntegral μ 0 (inhomogeneousDuhamel γ δ C η) t = _
    rw [riemannLiouvilleIntegral_congr (g := riemannLiouvilleIntegral ν 0 φ +
        fun τ ↦ ∫ s in (0 : ℝ)..τ, opRLIntegralVal (γ + 1) C (τ - s) (A_φ s))
        fun τ hτ ↦ (h_eq ⟨hτ.1, hτ.2.le.trans ht.2⟩).trans (h_split τ ⟨hτ.1, hτ.2.le.trans ht.2⟩),
      riemannLiouvilleIntegral_add hrl_int hop_int, hrl_eq, hop_swap,
      show μ + ν = 2 by dsimp [μ, ν]; ring, show μ + (γ + 1) = 3 - δ * (2 - γ) by dsimp [μ]; ring]
private lemma duhamel_prim {γ δ T : ℝ} {C : ℝ → (X →L[ℝ] X)} {φ A_φ η : ℝ → X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hC : IsFractionalCosineFamily γ δ C)
    (hT : 0 < T) (hφ : IntegrableOn φ (Ioc 0 T)) (hAφ : IntegrableOn A_φ (Ioc 0 T))
    (hmem : ∀ t ∈ Ioc 0 T, ∃ hm : φ t ∈ (fractionalCosineGenerator γ δ C).domain,
      fractionalCosineGenerator γ δ C ⟨φ t, hm⟩ = A_φ t)
    (hη : η = unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0 φ) {τ : ℝ} (hτ : τ ∈ Ioc 0 T) :
    hilferCompanionIntegral γ δ (inhomogeneousDuhamel γ δ C η) τ =
      (∫ r in (0 : ℝ)..τ, ∫ s in (0 : ℝ)..r, φ s) +
        ∫ r in (0 : ℝ)..τ, ∫ s in (0 : ℝ)..r, inhomogeneousDuhamel γ δ C A_φ s := by
  have h1α : 0 < 1 - δ * (2 - γ) := one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁
  have hD_int : IntegrableOn (inhomogeneousDuhamel γ δ C A_φ) (Ioc 0 T) :=
    (continuousOn_Icc_inhomogeneousDuhamel hγ₁ hγ₂ hδ₀ hδ₁ hC hT hAφ).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hop := (riemannLiouvilleIntegral_opRLIntegralVal_conv_cosine
    hγ₁ hγ₂ hδ₀ hC zero_lt_two h1α hT hAφ (by linarith) hτ).2
  rw [show 2 + (1 - δ * (2 - γ)) = 3 - δ * (2 - γ) by ring, riemannLiouvilleIntegral_congr
    fun _ hu ↦ (duhamel_opRL hγ₁ hγ₂ hδ₀ hδ₁ hC A_φ hu.1).symm] at hop
  rw [hilferCompanionIntegral_inhomogeneousDuhamel hγ₁ hγ₂ hδ₀ hδ₁ hC hT hφ hAφ hmem hη hτ,
    ← hop, riemannLiouvilleIntegral_two_eq_iterated_primitive hφ hτ,
    riemannLiouvilleIntegral_two_eq_iterated_primitive hD_int hτ]
private lemma deriv_prim {T t : ℝ} {g : ℝ → X} (hg : ContinuousOn g (Icc 0 T)) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, g s) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hg.continuousAt (Icc_mem_nhds ht.1 ht.2))
/-- First derivative of the companion integral of the inhomogeneous Duhamel term on $(0, T)$. -/
theorem hasDerivAt_hilferCompanionIntegral_inhomogeneousDuhamel {γ δ T : ℝ}
    {C : ℝ → (X →L[ℝ] X)} {φ A_φ η : ℝ → X} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hC : IsFractionalCosineFamily γ δ C) (hT : 0 < T)
    (hφ : IntegrableOn φ (Ioc 0 T)) (hAφ : IntegrableOn A_φ (Ioc 0 T))
    (hmem : ∀ t ∈ Ioc 0 T, ∃ hm : φ t ∈ (fractionalCosineGenerator γ δ C).domain,
      fractionalCosineGenerator γ δ C ⟨φ t, hm⟩ = A_φ t)
    (hη : η = unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0 φ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (hilferCompanionIntegral γ δ (inhomogeneousDuhamel γ δ C η))
      ((∫ s in (0 : ℝ)..t, φ s) +
        ∫ s in (0 : ℝ)..t, opRLIntegralVal (2 - δ * (2 - γ)) C (t - s) (A_φ s)) t := by
  have hD_cont := continuousOn_Icc_inhomogeneousDuhamel hγ₁ hγ₂ hδ₀ hδ₁ hC hT hAφ
  have h1 := (riemannLiouvilleIntegral_opRLIntegralVal_conv_cosine hγ₁ hγ₂ hδ₀ hC zero_lt_one
    (one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁) hT hAφ (by linarith) (Ioo_subset_Ioc_self ht)).2
  rw [show 1 + (1 - δ * (2 - γ)) = 2 - δ * (2 - γ) by ring, riemannLiouvilleIntegral_one] at h1
  refine (((deriv_prim (cont_prim hT.le hφ) ht).add (deriv_prim (cont_prim hT.le
    (hD_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)) ht)).congr_deriv ?_)
    |>.congr_of_eventuallyEq (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hτ ↦
      duhamel_prim hγ₁ hγ₂ hδ₀ hδ₁ hC hT hφ hAφ hmem hη (Ioo_subset_Ioc_self hτ))
  congr 1; rw [← h1, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hu ↦ duhamel_opRL hγ₁ hγ₂ hδ₀ hδ₁ hC A_φ hu.1
private lemma sol_comp_eq {γ δ T : ℝ} {C : ℝ → (X →L[ℝ] X)} {x y : X} {η : ℝ → X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hC : IsFractionalCosineFamily γ δ C)
    (hT : 0 < T) (hη : IntegrableOn η (Ioc 0 T)) :
    EqOn (hilferCompanionIntegral γ δ (inhomogeneousLinearSol γ δ C x y η))
      (fun t ↦ (hilferCompanionIntegral γ δ (fun s ↦ C s x) t +
        hilferCompanionIntegral γ δ (fun s ↦ associatedSineCLM C s y) t) +
        hilferCompanionIntegral γ δ (inhomogeneousDuhamel γ δ C η) t) (Ioc 0 T) := fun t ht ↦ by
  rcases hδ₁.eq_or_lt with rfl | hδ_lt
  · simp [hilferCompanionIntegral_one_right, inhomogeneousLinearSol_def]
  · have hμ : 0 < (1 - δ) * (2 - γ) := mul_pos (sub_pos.mpr hδ_lt) (sub_pos.mpr hγ₂)
    have hC_rl := riemannLiouvilleIntegrable_of_memWeightedContinuousOn hμ
      (hilferCompExp_lt_one hγ₁ hγ₂ hδ₀) (memWeightedContinuousOn_cosine hC t x) ⟨ht.1.le, le_rfl⟩
    have hS_rl := ((continuousOn_Ici_associatedSineCLM_of_isFractionalCosineFamily hγ₁ hγ₂ hδ₀
      hC y).mono Icc_subset_Ici_self).riemannLiouvilleIntegrable hμ (x := t)
    have hD_rl := ((continuousOn_Icc_inhomogeneousDuhamel hγ₁ hγ₂ hδ₀ hδ₁ hC hT hη).mono
      (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hμ (x := t)
    dsimp only
    rw [hilferCompanionIntegral_of_lt_one hγ₂ hδ_lt, hilferCompanionIntegral_of_lt_one hγ₂ hδ_lt,
      hilferCompanionIntegral_of_lt_one hγ₂ hδ_lt, hilferCompanionIntegral_of_lt_one hγ₂ hδ_lt,
      show inhomogeneousLinearSol γ δ C x y η =
        (fun s ↦ C s x) + (fun s ↦ associatedSineCLM C s y) + inhomogeneousDuhamel γ δ C η from rfl,
      riemannLiouvilleIntegral_add (hC_rl.add hS_rl) hD_rl,
      riemannLiouvilleIntegral_add hC_rl hS_rl]
private lemma sol_core {γ δ T : ℝ} {C : ℝ → (X →L[ℝ] X)} {x y : X} {φ η : ℝ → X} (A_φ : ℝ → X)
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hC : IsFractionalCosineFamily γ δ C)
    (hT : 0 < T) (hx : x ∈ (fractionalCosineGenerator γ δ C).domain)
    (hy : y ∈ (fractionalCosineGenerator γ δ C).domain)
    (hφ : IntegrableOn φ (Ioc 0 T)) (hAφ : IntegrableOn A_φ (Ioc 0 T))
    (hmem : ∀ t ∈ Ioc 0 T, ∃ hm : φ t ∈ (fractionalCosineGenerator γ δ C).domain,
      fractionalCosineGenerator γ δ C ⟨φ t, hm⟩ = A_φ t)
    (hη : η = unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0 φ)
    (hHom : IsHomogeneousStrongSolution γ δ (fractionalCosineGenerator γ δ C) x (fun s ↦ C s x))
    (hC_rl : 0 < δ → ∀ t > 0, RiemannLiouvilleIntegrable (δ * (2 - γ)) 0
      (iteratedDeriv 2 (hilferCompanionIntegral γ δ (fun s ↦ C s x))) t) :
    IsInhomogeneousCaratheodorySolution γ δ T (fractionalCosineGenerator γ δ C) x y η
        (inhomogeneousLinearSol γ δ C x y η) ∧
      (ContinuousOn φ (Ioo 0 T) →
        IsInhomogeneousStrongSolution γ δ T (fractionalCosineGenerator γ δ C) x y η
          (inhomogeneousLinearSol γ δ C x y η)) := by
  let A := fractionalCosineGenerator γ δ C; let ω := inhomogeneousLinearSol γ δ C x y η
  let u_C := hilferCompanionIntegral γ δ (fun s ↦ C s x)
  let u_S := hilferCompanionIntegral γ δ (fun s ↦ associatedSineCLM C s y)
  let u_D := hilferCompanionIntegral γ δ (inhomogeneousDuhamel γ δ C η)
  have hη_int := hη ▸ (integrableOn_unitalRiemannLiouvilleIntegral_and_ae
    (mul_nonneg hδ₀ (sub_pos.mpr hγ₂).le) hT hφ).1
  have hD_cont := continuousOn_Icc_inhomogeneousDuhamel hγ₁ hγ₂ hδ₀ hδ₁ hC hT hAφ
  have hD_int : IntegrableOn (inhomogeneousDuhamel γ δ C A_φ) (Ioc 0 T) :=
    hD_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hω_cont : ContinuousOn ω (Ioc 0 T) := (((hC.strongCont x).mono Ioc_subset_Ioi_self).add
    ((continuousOn_associatedSineCLM_of_isFractionalCosineFamily hγ₁ hγ₂ hδ₀ hC y).mono
      Ioc_subset_Ioi_self)).add ((continuousOn_Icc_inhomogeneousDuhamel hγ₁ hγ₂ hδ₀ hδ₁ hC hT
        hη_int).mono Ioc_subset_Icc_self)
  have hcomp_eq := sol_comp_eq (x := x) (y := y) hγ₁ hγ₂ hδ₀ hδ₁ hC hT hη_int
  have hc2_S := contDiffOn_two_hilferCompanionIntegral_associatedSineCLM hγ₁ hγ₂ hδ₀ hδ₁ hC hy
  have hc2_hom : ContDiffOn ℝ 2 (u_C + u_S) (Ioi 0) := hHom.2.1.add hc2_S
  let F_D : ℝ → X := fun t ↦ (∫ s in (0 : ℝ)..t, φ s) +
    ∫ s in (0 : ℝ)..t, inhomogeneousDuhamel γ δ C A_φ s
  have hFD_cont : ContinuousOn F_D (Icc 0 T) := (cont_prim hT.le hφ).add (cont_prim hT.le hD_int)
  let p₁ : ℝ → X := fun τ ↦ ∫ r in (0 : ℝ)..τ, ∫ s in (0 : ℝ)..r, φ s
  let p₂ : ℝ → X := fun τ ↦ ∫ r in (0 : ℝ)..τ, ∫ s in (0 : ℝ)..r, inhomogeneousDuhamel γ δ C A_φ s
  have huD_eq : EqOn u_D (p₁ + p₂) (Ioc 0 T) := fun _ hτ ↦
    duhamel_prim hγ₁ hγ₂ hδ₀ hδ₁ hC hT hφ hAφ hmem hη hτ
  have hd_D : ∀ t ∈ Ioo 0 T, HasDerivAt u_D (F_D t) t := fun t ht ↦
    (((deriv_prim (cont_prim hT.le hφ) ht).add (deriv_prim (cont_prim hT.le hD_int)
      ht)).congr_of_eventuallyEq (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)
        fun _ hτ ↦ huD_eq (Ioo_subset_Ioc_self hτ)))
  have hc1_D : ContDiffOn ℝ 1 u_D (Ioo 0 T) :=
    (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
      ⟨fun t ht ↦ (hd_D t ht).differentiableAt.differentiableWithinAt,
        (hFD_cont.mono Ioo_subset_Icc_self).congr fun t ht ↦ by
          rw [derivWithin_of_isOpen isOpen_Ioo ht, (hd_D t ht).deriv]⟩
  have hc1_comp : ContDiffOn ℝ 1 (hilferCompanionIntegral γ δ ω) (Ioo 0 T) :=
    (((hc2_hom.mono Ioo_subset_Ioi_self).of_le (by norm_num)).add hc1_D).congr fun _ ht ↦
      hcomp_eq (Ioo_subset_Ioc_self ht)
  have hD₀ : Tendsto u_D (𝓝[>] 0) (𝓝 0) := by
    have hp_cont : ContinuousOn (p₁ + p₂) (Icc 0 T) :=
      (cont_prim hT.le ((cont_prim hT.le hφ).integrableOn_Icc.mono_set Ioc_subset_Icc_self)).add
        (cont_prim hT.le ((cont_prim hT.le hD_int).integrableOn_Icc.mono_set Ioc_subset_Icc_self))
    have h0 : Tendsto (p₁ + p₂) (𝓝[>] 0) (𝓝 0) := by
      simpa [p₁, p₂] using (hp_cont 0 ⟨le_rfl, hT.le⟩).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hT) Ioc_subset_Icc_self))
    exact h0.congr' (eventuallyEq_of_mem (Ioc_mem_nhdsGT hT) fun _ hτ ↦ (huD_eq hτ).symm)
  have hlim₀ : Tendsto (hilferCompanionIntegral γ δ ω) (𝓝[>] 0) (𝓝 x) := by
    have hsum₀ : Tendsto (fun t ↦ (u_C t + u_S t) + u_D t) (𝓝[>] 0) (𝓝 x) := by
      simpa using (hHom.2.2.2.2.1.add
        (tendsto_hilferCompanionIntegral_associatedSineCLM hγ₁ hγ₂ hδ₀ hδ₁ hC hy)).add hD₀
    exact hsum₀.congr' (eventuallyEq_of_mem (Ioc_mem_nhdsGT hT) fun _ ht ↦ (hcomp_eq ht).symm)
  have hd_hom : ∀ s > 0, HasDerivAt (u_C + u_S) (deriv u_C s + deriv u_S s) s := fun s hs ↦
    ((hHom.2.1.differentiableOn (by norm_num) s hs).differentiableAt (Ioi_mem_nhds hs)).hasDerivAt
      |>.add ((hc2_S.differentiableOn (by norm_num) s hs).differentiableAt
        (Ioi_mem_nhds hs)).hasDerivAt
  have hd_comp : ∀ s ∈ Ioo 0 T, HasDerivAt (hilferCompanionIntegral γ δ ω)
      ((deriv u_C s + deriv u_S s) + F_D s) s := fun s hs ↦
    ((hd_hom s hs.1).add (hd_D s hs)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun _ hu ↦ hcomp_eq (Ioo_subset_Ioc_self hu))
  have hlim₁ : Tendsto (deriv (hilferCompanionIntegral γ δ ω)) (𝓝[>] 0) (𝓝 y) := by
    have hFD₀ : Tendsto F_D (𝓝[>] 0) (𝓝 0) := by
      simpa [F_D] using (hFD_cont 0 ⟨le_rfl, hT.le⟩).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hT) Ioc_subset_Icc_self))
    have hsum₁ : Tendsto (fun s ↦ (deriv u_C s + deriv u_S s) + F_D s) (𝓝[>] 0) (𝓝 y) := by
      simpa using (hHom.2.2.2.2.2.add
        (tendsto_deriv_hilferCompanionIntegral_associatedSineCLM hγ₁ hγ₂ hδ₀ hδ₁ hC hy)).add hFD₀
    exact hsum₁.congr'
      (eventuallyEq_of_mem (Ioo_mem_nhdsGT hT) fun s hs ↦ (hd_comp s hs).deriv.symm)
  let G₂ : ℝ → X := fun s ↦ (iteratedDeriv 2 u_C s + propagatorPCLM γ δ C s (A ⟨y, hy⟩)) +
    (φ s + inhomogeneousDuhamel γ δ C A_φ s)
  have hd2_mk : ∀ s ∈ Ioo 0 T, HasDerivAt (fun u ↦ ∫ r in (0 : ℝ)..u, φ r) (φ s) s →
      HasDerivAt (deriv (hilferCompanionIntegral γ δ ω)) (G₂ s) s := fun s hs hdφ ↦ by
    have hdC : HasDerivAt (deriv u_C) (iteratedDeriv 2 u_C s) s :=
      ((diffAt_deriv_c2 isOpen_Ioi hHom.2.1 hs.1).hasDerivAt).congr_deriv
        (by rw [iteratedDeriv_succ, iteratedDeriv_one])
    have hd_rhs : HasDerivAt (fun u ↦ (deriv u_C u + deriv u_S u) + F_D u) (G₂ s) s :=
      (hdC.add (hasDerivAt_deriv_hilferCompanionIntegral_associatedSineCLM hγ₁ hγ₂ hδ₀ hδ₁ hC
        hy hs.1)).add (hdφ.add (deriv_prim hD_cont hs))
    exact hd_rhs.congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun u hu ↦ (hd_comp u hu).deriv)
  have hdeq : ∀ t ∈ Ioo 0 T, (0 < δ → RiemannLiouvilleIntegrable (δ * (2 - γ)) 0 φ t) →
      (δ = 0 → iteratedDeriv 2 (hilferCompanionIntegral γ δ ω) t = G₂ t) →
      (0 < δ → ∀ᵐ s ∂(volume.restrict (Ioo 0 t)),
        iteratedDeriv 2 (hilferCompanionIntegral γ δ ω) s = G₂ s) →
      ∃ hm : ω t ∈ A.domain, hilferDerivTwo γ δ ω t = A ⟨ω t, hm⟩ + η t :=
    fun t ht hrl_t h0_eq hpos_ae ↦ by
      have hmC := cosine_mem_domain_generator hC ht.1 hx
      have hmS := associatedSineCLM_mem_domain_generator hγ₁ hγ₂ hδ₀ hC ht.1 hy
      obtain ⟨hmD, hAD⟩ := inhomogeneousDuhamel_mem_domain hγ₁ hγ₂ hδ₀ hδ₁ hC hT hφ hAφ hmem hη
        (Ioo_subset_Ioc_self ht)
      have hmω : ω t ∈ A.domain := A.domain.add_mem (A.domain.add_mem hmC hmS) hmD
      have hAω : A ⟨ω t, hmω⟩ = C t (A ⟨x, hx⟩) + associatedSineCLM C t (A ⟨y, hy⟩) +
          inhomogeneousDuhamel γ δ C (unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0 A_φ) t := by
        rw [show (⟨ω t, hmω⟩ : A.domain) = ⟨_, A.domain.add_mem hmC hmS⟩ + ⟨_, hmD⟩ from rfl,
          A.map_add, show (⟨C t x + associatedSineCLM C t y, A.domain.add_mem hmC hmS⟩ :
            A.domain) = ⟨_, hmC⟩ + ⟨_, hmS⟩ from rfl, A.map_add,
          fractionalCosineGenerator_cosine_eq hC ht.1 hx,
          fractionalCosineGenerator_associatedSineCLM_eq hγ₁ hγ₂ hδ₀ hC ht.1 hy, hAD]
      have hHom_eq : hilferDerivTwo γ δ (fun s ↦ C s x) t = C t (A ⟨x, hx⟩) := by
        obtain ⟨hm', heq'⟩ := hHom.2.2.2.1 t ht.1
        exact heq'.trans ((show (⟨C t x, hm'⟩ : A.domain) = ⟨C t x, hmC⟩ from rfl) ▸
          fractionalCosineGenerator_cosine_eq hC ht.1 hx)
      refine ⟨hmω, ?_⟩; rcases hδ₀.eq_or_lt with rfl | hδ_pos
      · rw [hilferDerivTwo_apply, zero_mul, unitalRiemannLiouvilleIntegral_zero_order, h0_eq rfl,
          hAω]; dsimp only [G₂]
        have hC0 : iteratedDeriv 2 u_C t = C t (A ⟨x, hx⟩) := by
          simpa [hilferDerivTwo_apply, u_C, unitalRiemannLiouvilleIntegral_zero_order] using hHom_eq
        have hS0 : propagatorPCLM γ 0 C t (A ⟨y, hy⟩) = associatedSineCLM C t (A ⟨y, hy⟩) := by
          rw [propagatorPCLM_apply_of_isFractionalCosineFamily hγ₁ hγ₂ le_rfl hδ₁ hC ht.1,
            propagatorPVal_def, zero_mul, sub_zero,
            associatedSineCLM_apply_eq_opRLIntegralVal_one hγ₁ hγ₂ le_rfl hC ht.1.le]
        have hη0 : φ t = η t := by
          simpa [unitalRiemannLiouvilleIntegral_zero_order] using (congrFun hη t).symm
        rw [hC0, hS0, hη0, zero_mul, unitalRiemannLiouvilleIntegral_zero_order_fun]; abel
      · have hα : 0 < δ * (2 - γ) := mul_pos hδ_pos (sub_pos.mpr hγ₂)
        have h1α : 0 < 1 - δ * (2 - γ) := one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁
        have hcongr : riemannLiouvilleIntegral (δ * (2 - γ)) 0
            (iteratedDeriv 2 (hilferCompanionIntegral γ δ ω)) t =
            riemannLiouvilleIntegral (δ * (2 - γ)) 0 G₂ t := by
          rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
          exact integral_congr_ae ((hpos_ae hδ_pos).mono fun _ hs ↦ by dsimp only; rw [hs])
        have hS_rl : RiemannLiouvilleIntegrable (δ * (2 - γ)) 0
            (fun s ↦ propagatorPCLM γ δ C s (A ⟨y, hy⟩)) t :=
          riemannLiouvilleIntegrable_congr_oo (riemannLiouvilleIntegrable_of_memWeightedContinuousOn
            hα (hilferCompExp_lt_one hγ₁ hγ₂ hδ_pos.le)
            (memWeightedContinuousOn_opRLIntegralVal_cosine hγ₁ hγ₂ hδ_pos.le hC h1α t (A ⟨y, hy⟩))
            ⟨ht.1.le, le_rfl⟩) fun _ hs ↦
            (propagatorPCLM_apply_of_isFractionalCosineFamily hγ₁ hγ₂ hδ_pos.le hδ₁ hC hs.1 _).symm
        have hD_rl := (hD_cont.mono (Icc_subset_Icc_right ht.2.le)).riemannLiouvilleIntegrable
          hα (x := t)
        have hD_eq : riemannLiouvilleIntegral (δ * (2 - γ)) 0 (inhomogeneousDuhamel γ δ C A_φ) t =
            inhomogeneousDuhamel γ δ C (unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0 A_φ) t := by
          rw [riemannLiouvilleIntegral_congr (fun _ hτ ↦
              duhamel_opRL hγ₁ hγ₂ hδ_pos.le hδ₁ hC A_φ hτ.1),
            (riemannLiouvilleIntegral_opRLIntegralVal_conv_cosine hγ₁ hγ₂ hδ_pos.le hC hα h1α hT
              hAφ (by linarith) (Ioo_subset_Ioc_self ht)).2,
            show δ * (2 - γ) + (1 - δ * (2 - γ)) = 1 by ring,
            inhomogeneousDuhamel_unitalRL_eq_sine_conv hγ₁ hγ₂ hδ_pos.le hδ₁ hC hT hAφ
              (Ioo_subset_Ioc_self ht), opRL_one_eq_sine_conv hγ₁ hγ₂ hδ_pos.le hC A_φ ht.1]
        rw [hilferDerivTwo_apply, unitalRiemannLiouvilleIntegral_of_pos hα, hcongr,
          show G₂ = (iteratedDeriv 2 u_C + fun s ↦ propagatorPCLM γ δ C s (A ⟨y, hy⟩)) +
            (φ + inhomogeneousDuhamel γ δ C A_φ) from rfl,
          riemannLiouvilleIntegral_add ((hC_rl hδ_pos t ht.1).add hS_rl) ((hrl_t hδ_pos).add hD_rl),
          riemannLiouvilleIntegral_add (hC_rl hδ_pos t ht.1) hS_rl,
          riemannLiouvilleIntegral_add (hrl_t hδ_pos) hD_rl,
          show riemannLiouvilleIntegral (δ * (2 - γ)) 0 (iteratedDeriv 2 u_C) t = C t (A ⟨x, hx⟩)
            by rwa [hilferDerivTwo_apply, unitalRiemannLiouvilleIntegral_of_pos hα] at hHom_eq,
          riemannLiouvilleIntegral_congr (g := fun s ↦ opRLIntegralVal (1 - δ * (2 - γ)) C s
            (A ⟨y, hy⟩)) (fun _ hs ↦ propagatorPCLM_apply_of_isFractionalCosineFamily hγ₁ hγ₂
              hδ_pos.le hδ₁ hC hs.1 _),
          riemannLiouvilleIntegral_opRLIntegralVal_cosine hγ₁ hγ₂ hδ_pos.le hC hα h1α t _,
          add_sub_cancel, ← associatedSineCLM_apply_eq_opRLIntegralVal_one hγ₁ hγ₂ hδ_pos.le hC
            ht.1.le, ← unitalRiemannLiouvilleIntegral_of_pos hα 0 φ t, ← hη, hD_eq, hAω]; abel
  refine ⟨⟨hω_cont, hc1_comp, ?_, hlim₀, hlim₁⟩, fun hφ_cont ↦ ?_⟩
  · have hae_d2 : ∀ᵐ s ∂(volume.restrict (Ioo 0 T)),
        HasDerivAt (deriv (hilferCompanionIntegral γ δ ω)) (G₂ s) s := by
      filter_upwards [ae_restrict_of_ae (s := Ioo 0 T)
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hφ).ae_hasDerivAt_integral),
        ae_restrict_mem measurableSet_Ioo] with s hs hs_oo
      exact hd2_mk s hs_oo (hs (uIcc_of_le hT.le ▸ Ioo_subset_Icc_self hs_oo) 0 left_mem_uIcc)
    have hae_rl : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        0 < δ → RiemannLiouvilleIntegrable (δ * (2 - γ)) 0 φ t := by
      rcases hδ₀.eq_or_lt with rfl | hδ_pos
      · exact Eventually.of_forall fun _ h ↦ False.elim (lt_irrefl 0 h)
      · have h1 := (integrableOn_unitalRiemannLiouvilleIntegral_and_ae
          (mul_pos hδ_pos (sub_pos.mpr hγ₂)).le hT hφ).2 (mul_pos hδ_pos (sub_pos.mpr hγ₂)).ne'
        exact (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self h1).mono fun _ h _ ↦ h
    filter_upwards [hae_d2, hae_rl, ae_restrict_mem measurableSet_Ioo] with t ht_d2 ht_rl ht
    exact ⟨ht_d2.differentiableAt, hdeq t ht ht_rl
      (fun _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, ht_d2.deriv]) fun _ ↦
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le) hae_d2).mono
          fun s hs ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, hs.deriv]⟩
  · have hdφ_all : ∀ s ∈ Ioo 0 T, HasDerivAt (fun u ↦ ∫ r in (0 : ℝ)..u, φ r) (φ s) s :=
      fun s hs ↦ intervalIntegral.integral_hasDerivAt_right
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1.le).mpr
          (hφ.mono_set (Ioc_subset_Ioc_right hs.2.le)))
        (hφ_cont.stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hφ_cont.continuousAt (isOpen_Ioo.mem_nhds hs))
    have hc2_D : ContDiffOn ℝ 2 u_D (Ioo 0 T) := c2_of_deriv isOpen_Ioo hd_D
      (fun s hs ↦ (hdφ_all s hs).add (deriv_prim hD_cont hs))
      (hφ_cont.add (hD_cont.mono Ioo_subset_Icc_self))
    have hd2_all : ∀ s ∈ Ioo 0 T, HasDerivAt (deriv (hilferCompanionIntegral γ δ ω)) (G₂ s) s :=
      fun s hs ↦ hd2_mk s hs (hdφ_all s hs)
    exact ⟨hω_cont, ((hc2_hom.mono Ioo_subset_Ioi_self).add hc2_D).congr
      (fun _ ht ↦ hcomp_eq (Ioo_subset_Ioc_self ht)), fun t ht ↦ hdeq t ht
      (fun hδ_pos ↦ rlInt_of_cont (mul_pos hδ_pos (sub_pos.mpr hγ₂)) hφ hφ_cont ht)
      (fun _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, (hd2_all t ht).deriv])
      (fun _ ↦ (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one, (hd2_all s ⟨hs.1, hs.2.trans ht.2⟩).deriv]),
      hlim₀, hlim₁⟩
/-- **Type-$\delta = 0$ Carathéodory inhomogeneous strong solution theorem** on $D(\mathcal{A})$. -/
theorem isInhomogeneousCaratheodorySolution_inhomogeneousLinearSol_zero_type {γ T : ℝ}
    {C : ℝ → (X →L[ℝ] X)} {x y : X} {η A_η : ℝ → X} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hC : IsFractionalCosineFamily γ 0 C) (hT : 0 < T)
    (hx : x ∈ (fractionalCosineGenerator γ 0 C).domain)
    (hy : y ∈ (fractionalCosineGenerator γ 0 C).domain)
    (hη : IntegrableOn η (Ioc 0 T)) (hAη : IntegrableOn A_η (Ioc 0 T))
    (hmem : ∀ t ∈ Ioc 0 T, ∃ hm : η t ∈ (fractionalCosineGenerator γ 0 C).domain,
      fractionalCosineGenerator γ 0 C ⟨η t, hm⟩ = A_η t) :
    IsInhomogeneousCaratheodorySolution γ 0 T (fractionalCosineGenerator γ 0 C) x y η
      (inhomogeneousLinearSol γ 0 C x y η) :=
  (sol_core A_η hγ₁ hγ₂ le_rfl zero_le_one hC hT hx hy hη hAη hmem (by simp)
    (isHomogeneousStrongSolution_cosine_zero_type hγ₁ hγ₂ hC hx)
    fun h ↦ False.elim (lt_irrefl 0 h)).1
/-- **General-type Carathéodory inhomogeneous strong solution theorem** for $x \in D(\mathcal{A}^2)$
and $y \in D(\mathcal{A})$. -/
theorem isInhomogeneousCaratheodorySolution_inhomogeneousLinearSol {γ δ T : ℝ}
    {C : ℝ → (X →L[ℝ] X)} {x y : X} {φ A_φ η : ℝ → X} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hC : IsFractionalCosineFamily γ δ C) (hT : 0 < T)
    (hx : x ∈ (fractionalCosineGenerator γ δ C).domain)
    (hAx : fractionalCosineGenerator γ δ C ⟨x, hx⟩ ∈ (fractionalCosineGenerator γ δ C).domain)
    (hy : y ∈ (fractionalCosineGenerator γ δ C).domain)
    (hφ : IntegrableOn φ (Ioc 0 T)) (hAφ : IntegrableOn A_φ (Ioc 0 T))
    (hmem : ∀ t ∈ Ioc 0 T, ∃ hm : φ t ∈ (fractionalCosineGenerator γ δ C).domain,
      fractionalCosineGenerator γ δ C ⟨φ t, hm⟩ = A_φ t)
    (hη : η = unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0 φ) :
    IsInhomogeneousCaratheodorySolution γ δ T (fractionalCosineGenerator γ δ C) x y η
      (inhomogeneousLinearSol γ δ C x y η) :=
  (sol_core A_φ hγ₁ hγ₂ hδ₀ hδ₁ hC hT hx hy hφ hAφ hmem hη
    (isHomogeneousStrongSolution_cosine_of_mem_domain_sq hγ₁ hγ₂ hδ₀ hδ₁ hC hx hAx)
    fun hδ_pos _ ht ↦
      riemannLiouvilleIntegrable_iteratedDeriv_two_cosine hγ₁ hγ₂ hδ_pos hδ₁ hC hx hAx ht).1
/-- **Type-$\delta = 0$ classical inhomogeneous strong solution theorem** when $\eta$ is continuous
on $(0, T)$. -/
theorem isInhomogeneousStrongSolution_inhomogeneousLinearSol_zero_type {γ T : ℝ}
    {C : ℝ → (X →L[ℝ] X)} {x y : X} {η A_η : ℝ → X} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hC : IsFractionalCosineFamily γ 0 C) (hT : 0 < T)
    (hx : x ∈ (fractionalCosineGenerator γ 0 C).domain)
    (hy : y ∈ (fractionalCosineGenerator γ 0 C).domain)
    (hη : IntegrableOn η (Ioc 0 T)) (hAη : IntegrableOn A_η (Ioc 0 T))
    (hη_cont : ContinuousOn η (Ioo 0 T))
    (hmem : ∀ t ∈ Ioc 0 T, ∃ hm : η t ∈ (fractionalCosineGenerator γ 0 C).domain,
      fractionalCosineGenerator γ 0 C ⟨η t, hm⟩ = A_η t) :
    IsInhomogeneousStrongSolution γ 0 T (fractionalCosineGenerator γ 0 C) x y η
      (inhomogeneousLinearSol γ 0 C x y η) :=
  (sol_core A_η hγ₁ hγ₂ le_rfl zero_le_one hC hT hx hy hη hAη hmem (by simp)
    (isHomogeneousStrongSolution_cosine_zero_type hγ₁ hγ₂ hC hx)
    fun h ↦ False.elim (lt_irrefl 0 h)).2 hη_cont
/-- **General-type classical inhomogeneous strong solution theorem** when $\varphi$ is continuous
on $(0, T)$. -/
theorem isInhomogeneousStrongSolution_inhomogeneousLinearSol {γ δ T : ℝ}
    {C : ℝ → (X →L[ℝ] X)} {x y : X} {φ A_φ η : ℝ → X} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hC : IsFractionalCosineFamily γ δ C) (hT : 0 < T)
    (hx : x ∈ (fractionalCosineGenerator γ δ C).domain)
    (hAx : fractionalCosineGenerator γ δ C ⟨x, hx⟩ ∈ (fractionalCosineGenerator γ δ C).domain)
    (hy : y ∈ (fractionalCosineGenerator γ δ C).domain)
    (hφ : IntegrableOn φ (Ioc 0 T)) (hAφ : IntegrableOn A_φ (Ioc 0 T))
    (hφ_cont : ContinuousOn φ (Ioo 0 T))
    (hmem : ∀ t ∈ Ioc 0 T, ∃ hm : φ t ∈ (fractionalCosineGenerator γ δ C).domain,
      fractionalCosineGenerator γ δ C ⟨φ t, hm⟩ = A_φ t)
    (hη : η = unitalRiemannLiouvilleIntegral (δ * (2 - γ)) 0 φ) :
    IsInhomogeneousStrongSolution γ δ T (fractionalCosineGenerator γ δ C) x y η
      (inhomogeneousLinearSol γ δ C x y η) :=
  (sol_core A_φ hγ₁ hγ₂ hδ₀ hδ₁ hC hT hx hy hφ hAφ hmem hη
    (isHomogeneousStrongSolution_cosine_of_mem_domain_sq hγ₁ hγ₂ hδ₀ hδ₁ hC hx hAx)
    fun hδ_pos _ ht ↦
      riemannLiouvilleIntegrable_iteratedDeriv_two_cosine hγ₁ hγ₂ hδ_pos hδ₁ hC hx hAx ht).2 hφ_cont
end InhomogeneousStrongSolutions

end Papers.arxiv_1907_11470
