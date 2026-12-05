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

public import Papers.arxiv_1907_11470.CosineOperator
public import Papers.arxiv_1907_11470.PropagatorBounds

import Papers.arxiv_1907_11470.LinearCauchy
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted Cauchy Space Isometry, Sine Trajectory Regularity, and Operator Convolutions

Weighted Banach space $Y = C_{(1 - \delta)(2 - \gamma)}([0, T]; X)$ isometric equivalence with
$C([0, T]; X)$, companion-integral and $C^2$ regularity of the associated sine trajectory
$S_{\gamma, \delta}(t)y$ on $D(\mathcal{A})$ and cosine trajectory on $D(\mathcal{A}^2)$, together
with Bochner fractional-integral and operator-convolution identities on $L^1((0, T]; X)$ for
Section 5 of `arXiv:1907.11470` (Anjali Jaiswal and D. Bahuguna, *Study of fractional evolution
equations involving Hilfer fractional derivative of order $1 < \gamma < 2$ and type
$0 \leq \delta \leq 1$*), proved under standard Lean axioms.

## Main declarations

- `toContinuousIcc`, `fromContinuousIcc_toContinuousIcc`, `toContinuousIcc_fromContinuousIcc`,
  `memHilferWeightedSpace_iff_exists_continuousIcc`, `norm_toContinuousIcc`,
  `mem_hilferWeightedBall_fromContinuousIcc_iff`: isometric equivalence $Y \cong C([0, T], X)$.
- `associatedSineCLM_mem_domain_generator`, `fractionalCosineGenerator_associatedSineCLM_eq`,
  `hilferCompanionIntegral_associatedSineCLM_eq`,
  `contDiffOn_two_hilferCompanionIntegral_associatedSineCLM`,
  `hilferDerivTwo_associatedSineCLM_eq`, `riemannLiouvilleIntegrable_iteratedDeriv_two_cosine`,
  `riemannLiouvilleIntegral_opRLIntegralVal_conv_cosine`: sine trajectory strong regularity and
  fractional operator convolutions.

## Source correspondence

`main.tex` (`arXiv:1907.11470`, Section 5, lines 560–597): weighted space $Y$ and closed balls
$B_r(I)$, $B_r^Y(I')$ (lines 560–564), together with the homogeneous sine and convolution
identities underlying Theorem 4 (lines 565–597).
-/

@[expose] public section

namespace Papers.arxiv_1907_11470
open Filter Function MeasureTheory Set
open scoped Topology

/-! ### Weighted Space $Y$ Equivalence and Isometry -/

section WeightedSpaceEquiv
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Continuous rescaling map from $Y = C_{(1 - \delta)(2 - \gamma)}([0, T]; X)$ to
$C([0, T], X)$. -/
noncomputable def toContinuousIcc (γ δ T : ℝ) (ω : ℝ → X) : C(Icc 0 T, X) := by
  classical exact if h : 0 < T ∧ MemHilferWeightedSpace γ δ T ω then
    ⟨fun t ↦ h.2.choose (t : ℝ),
      h.2.choose_spec.1.comp_continuous continuous_subtype_val fun t ↦ t.2⟩ else 0
lemma toContinuousIcc_def (γ δ T : ℝ) (ω : ℝ → X) : toContinuousIcc γ δ T ω = by
    classical exact if h : 0 < T ∧ MemHilferWeightedSpace γ δ T ω then
      ⟨fun t ↦ h.2.choose (t : ℝ),
        h.2.choose_spec.1.comp_continuous continuous_subtype_val fun t ↦ t.2⟩ else 0 := rfl
@[simp, grind =] theorem toContinuousIcc_apply_pos {γ δ T : ℝ} {ω : ℝ → X} (hT : 0 < T)
    (hω : MemHilferWeightedSpace γ δ T ω) {t : Icc 0 T} (ht : 0 < (t : ℝ)) :
    toContinuousIcc γ δ T ω t = (t : ℝ) ^ ((1 - δ) * (2 - γ)) • ω t := by
  classical have h : 0 < T ∧ MemHilferWeightedSpace γ δ T ω := ⟨hT, hω⟩
  rw [toContinuousIcc_def, dite_eq_left_of_eq_true (eq_true h)]
  exact (h.2.choose_spec.2 t.1 ⟨ht, t.2.2⟩).trans (by rw [sub_zero])
/-- Right-hand limit of $t^{(1 - \delta)(2 - \gamma)} \omega(t)$ at $0^+$. -/
theorem tendsto_toContinuousIcc_zero {γ δ T : ℝ} {ω : ℝ → X} (hT : 0 < T)
    (hω : MemHilferWeightedSpace γ δ T ω) :
    Tendsto (fun t : ℝ ↦ t ^ ((1 - δ) * (2 - γ)) • ω t) (𝓝[>] 0)
      (𝓝 (toContinuousIcc γ δ T ω ⟨0, ⟨le_rfl, hT.le⟩⟩)) := by
  classical have h : 0 < T ∧ MemHilferWeightedSpace γ δ T ω := ⟨hT, hω⟩
  have h0 : toContinuousIcc γ δ T ω ⟨0, ⟨le_rfl, hT.le⟩⟩ = h.2.choose 0 := by
    rw [toContinuousIcc_def, dite_eq_left_of_eq_true (eq_true h)]; rfl
  rw [h0]; exact ((h.2.choose_spec.1 0 ⟨le_rfl, hT.le⟩).mono_left (nhdsWithin_le_iff.mpr
    (mem_of_superset (Ioc_mem_nhdsGT hT) Ioc_subset_Icc_self))).congr' (eventuallyEq_of_mem
      (Ioc_mem_nhdsGT hT) fun t ht ↦ by rw [h.2.choose_spec.2 t ht, sub_zero])
/-- Right-inverse identity on $(0, T]$ for `fromContinuousIcc` and `toContinuousIcc`. -/
theorem fromContinuousIcc_toContinuousIcc {γ δ T : ℝ} {ω : ℝ → X} (hT : 0 < T)
    (hω : MemHilferWeightedSpace γ δ T ω) :
    EqOn (fromContinuousIcc γ δ T (toContinuousIcc γ δ T ω)) ω (Ioc 0 T) := fun _ ht ↦ by
  rw [fromContinuousIcc_of_mem _ ht, toContinuousIcc_apply_pos hT hω ht.1, smul_smul,
    ← Real.rpow_add ht.1, show γ + δ * (2 - γ) - 2 + (1 - δ) * (2 - γ) = 0 by ring,
    Real.rpow_zero, one_smul]
/-- Left-inverse identity on $C([0, T], X)$ for `toContinuousIcc` and `fromContinuousIcc`. -/
theorem toContinuousIcc_fromContinuousIcc {γ δ T : ℝ} (hT : 0 < T) (y : C(Icc 0 T, X)) :
    toContinuousIcc γ δ T (fromContinuousIcc γ δ T y) = y := by
  have hmem := memHilferWeightedSpace_fromContinuousIcc γ δ T y
  have hpos : ∀ s : ℝ, (hs : s ∈ Ioc 0 T) →
      s ^ ((1 - δ) * (2 - γ)) • fromContinuousIcc γ δ T y s = y ⟨s, Ioc_subset_Icc_self hs⟩ :=
    fun s hs ↦ by rw [fromContinuousIcc_of_mem y hs, smul_smul, ← Real.rpow_add hs.1,
      show (1 - δ) * (2 - γ) + (γ + δ * (2 - γ) - 2) = 0 by ring, Real.rpow_zero, one_smul]
  ext ⟨t, ht⟩; rcases ht.1.eq_or_lt with rfl | ht_pos
  · have hlim : Tendsto (IccExtend hT.le y) (𝓝[>] 0) (𝓝 (y ⟨0, ht⟩)) := by
      simpa [IccExtend_left hT.le y] using
        (y.continuous.Icc_extend'.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (tendsto_toContinuousIcc_zero hT hmem) (hlim.congr'
      (eventuallyEq_of_mem (Ioc_mem_nhdsGT hT) fun s hs ↦ by
        rw [IccExtend_of_mem hT.le y (Ioc_subset_Icc_self hs), hpos s hs]))
  · rw [toContinuousIcc_apply_pos hT hmem ht_pos, hpos t ⟨ht_pos, ht.2⟩]
/-- Characterization of $Y$ via rescaled elements of $C([0, T], X)$. -/
theorem memHilferWeightedSpace_iff_exists_continuousIcc {γ δ T : ℝ} {ω : ℝ → X} (hT : 0 < T) :
    MemHilferWeightedSpace γ δ T ω ↔
      ∃ y : C(Icc 0 T, X), EqOn ω (fromContinuousIcc γ δ T y) (Ioc 0 T) :=
  ⟨fun hω ↦ ⟨toContinuousIcc γ δ T ω, (fromContinuousIcc_toContinuousIcc hT hω).symm⟩,
    fun ⟨y, hy⟩ ↦ (memHilferWeightedSpace_fromContinuousIcc γ δ T y).congr hy.symm⟩
/-- Isometric norm identity $\|\mathrm{toContinuousIcc}\,\gamma\,\delta\,T\,\omega\| = \|\omega\|_Y$
for $\omega \in Y$ and $0 < T$. -/
theorem norm_toContinuousIcc {γ δ T : ℝ} {ω : ℝ → X} (hT : 0 < T)
    (hω : MemHilferWeightedSpace γ δ T ω) :
    ‖toContinuousIcc γ δ T ω‖ = hilferWeightedNorm γ δ T ω := by
  rw [← hilferWeightedNorm_fromContinuousIcc (γ := γ) (δ := δ) hT (toContinuousIcc γ δ T ω),
    hilferWeightedNorm_def, hilferWeightedNorm_def]
  exact weightedContinuousNorm_congr (fromContinuousIcc_toContinuousIcc hT hω)
/-- Closed-ball correspondence between $C([0, T], X)$ and $Y$ for $0 < T$. -/
theorem mem_hilferWeightedBall_fromContinuousIcc_iff {γ δ T r : ℝ} (hT : 0 < T)
    (y : C(Icc 0 T, X)) : fromContinuousIcc γ δ T y ∈ hilferWeightedBall γ δ T r ↔
      y ∈ Metric.closedBall (0 : C(Icc 0 T, X)) r := by
  rw [mem_hilferWeightedBall_iff, Metric.mem_closedBall, dist_zero_right,
    hilferWeightedNorm_fromContinuousIcc hT,
    and_iff_right (memHilferWeightedSpace_fromContinuousIcc γ δ T y)]
end WeightedSpaceEquiv

/-! ### Associated Sine Trajectory Regularity on $D(\mathcal{A})$ -/

section SineTrajectoryRegularity
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma gamma_two : Real.Gamma (2 : ℝ) = 1 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
private lemma wt_rlKernel {ν T : ℝ} (x : X) :
    MemWeightedContinuousOn (1 - ν) 0 T (fun s ↦ rlKernel ν s • x) :=
  (memWeightedContinuousOn_sub_rpow_div_gamma_smul ν 0 T x).congr fun _ _ ↦ by simp [rlKernel_def]
private lemma tendsto_opRL_zero {γ δ α : ℝ} {C : ℝ → (X →L[ℝ] X)} (hγ₁ : 1 < γ) (hγ₂ : γ < 2)
    (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C) (hα : 0 < α) (hlt : (1 - δ) * (2 - γ) < α)
    (y : X) : Tendsto (fun t ↦ opRLIntegralVal α C t y) (𝓝[>] 0) (𝓝 0) := by
  simpa [opRLIntegralVal_def, riemannLiouvilleIntegral_same] using
    ((continuousOn_Icc_riemannLiouvilleIntegral_of_lt hα (hilferCompExp_lt_one hγ₁ hγ₂ hδ₀) hlt
      (memWeightedContinuousOn_cosine hC 1 y)) 0 ⟨le_rfl, zero_le_one⟩).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self))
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

variable [CompleteSpace X]

private lemma rl_kernel_smul {α ν t : ℝ} (hα : 0 < α) (hν : 0 < ν) (ht : 0 < t) (x : X) :
    riemannLiouvilleIntegral α 0 (fun s ↦ rlKernel ν s • x) t = rlKernel (α + ν) t • x := by
  rw [riemannLiouvilleIntegral_def, setIntegral_congr_fun measurableSet_Ioo (fun s _ ↦
    show ((t - s) ^ (α - 1) / Real.Gamma α) • (rlKernel ν s • x) =
        (((t - s) ^ (α - 1) / Real.Gamma α) * (s - 0) ^ (ν - 1)) • ((Real.Gamma ν)⁻¹ • x) by
      rw [rlKernel_def, sub_zero, smul_smul, smul_smul, div_eq_mul_inv (s ^ _)]; ring_nf),
    integral_smul_const]
  have hb := riemannLiouvilleIntegral_sub_rpow hα (by linarith : -1 < ν - 1) ht
  rw [riemannLiouvilleIntegral_def, sub_zero, sub_add_cancel] at hb
  rw [show (∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) * (s - 0) ^ (ν - 1)) =
      Real.Gamma ν / Real.Gamma (α + ν) * t ^ (α + ν - 1) by
    simpa [smul_eq_mul, show α + (ν - 1) = α + ν - 1 by ring,
      show α + (ν - 1) + 1 = α + ν by ring] using hb, smul_smul, rlKernel_def]
  congr 1; field_simp [(Real.Gamma_pos_of_pos hν).ne']
private lemma rl_kernel_add_opRL {γ δ α ν β t : ℝ} {C : ℝ → (X →L[ℝ] X)} {f : ℝ → X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (hα : 0 < α) (hν : 0 < ν) (hβ : 0 < β) (hwt : 1 - ν ≤ (1 - δ) * (2 - γ)) (ht : 0 < t)
    (x z : X) (hf : EqOn f (fun s ↦ rlKernel ν s • x + opRLIntegralVal β C s z) (Ioo 0 t)) :
    riemannLiouvilleIntegral α 0 f t = rlKernel (α + ν) t • x + opRLIntegralVal (α + β) C t z := by
  have hμ_lt := hilferCompExp_lt_one hγ₁ hγ₂ hδ₀
  have hk : MemWeightedContinuousOn ((1 - δ) * (2 - γ)) 0 t (fun s ↦ rlKernel ν s • x) :=
    (wt_rlKernel x).mono_weight hwt
  rw [riemannLiouvilleIntegral_congr (g := (fun s ↦ rlKernel ν s • x) +
      fun s ↦ opRLIntegralVal β C s z) hf,
    riemannLiouvilleIntegral_add
      (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hα hμ_lt hk ⟨ht.le, le_rfl⟩)
      (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hα hμ_lt
        (memWeightedContinuousOn_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC hβ t z) ⟨ht.le, le_rfl⟩),
    rl_kernel_smul hα hν ht x, riemannLiouvilleIntegral_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC
      hα hβ t z]
/-- Identification $S_{\gamma, \delta}(t) x = (J_t^1 C)(x)$ for $t \ge 0$. -/
theorem associatedSineCLM_apply_eq_opRLIntegralVal_one {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    {t : ℝ} (ht : 0 ≤ t) (x : X) : associatedSineCLM C t x = opRLIntegralVal 1 C t x := by
  rcases ht.eq_or_lt with rfl | ht_pos; · simp [opRLIntegralVal_def, riemannLiouvilleIntegral_same]
  rw [associatedSineCLM_apply_of_isFractionalCosineFamily hγ₁ hγ₂ hδ₀ hC ht_pos x,
    associatedSineFamilyVal_def, opRLIntegralVal_def, riemannLiouvilleIntegral_one,
    integral_Ioc_eq_integral_Ioo]
private lemma sine_mem_apply {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)} {y : X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (ht : 0 < t) (hy : y ∈ (fractionalCosineGenerator γ δ C).domain) :
    ∃ hm : associatedSineCLM C t y ∈ (fractionalCosineGenerator γ δ C).domain,
      fractionalCosineGenerator γ δ C ⟨associatedSineCLM C t y, hm⟩ =
        associatedSineCLM C t (fractionalCosineGenerator γ δ C ⟨y, hy⟩) := by
  obtain ⟨hm, hEq⟩ := opRLIntegralVal_mem_and_apply_of_isClosed (α := 1) (t := t)
    (isClosed_fractionalCosineGenerator hγ₁ hγ₂ hδ₀ hC) hy
    (fun s hs ↦ ⟨cosine_mem_domain_generator hC hs.1 hy,
      fractionalCosineGenerator_cosine_eq hC hs.1 hy⟩)
    (riemannLiouvilleIntegrable_cosine hγ₁ hγ₂ hδ₀ hC zero_lt_one t y)
    (riemannLiouvilleIntegrable_cosine hγ₁ hγ₂ hδ₀ hC zero_lt_one t _)
  have hS := associatedSineCLM_apply_eq_opRLIntegralVal_one hγ₁ hγ₂ hδ₀ hC ht.le y
  refine ⟨hS.symm ▸ hm, ?_⟩
  rw [show (⟨associatedSineCLM C t y, hS.symm ▸ hm⟩ :
    (fractionalCosineGenerator γ δ C).domain) = ⟨_, hm⟩ by ext; exact hS, hEq,
    ← associatedSineCLM_apply_eq_opRLIntegralVal_one hγ₁ hγ₂ hδ₀ hC ht.le]
/-- Domain invariance $S_{\gamma, \delta}(t)y \in D(\mathcal{A})$ for $t > 0$,
$y \in D(\mathcal{A})$. -/
theorem associatedSineCLM_mem_domain_generator {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)} {y : X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (ht : 0 < t) (hy : y ∈ (fractionalCosineGenerator γ δ C).domain) :
    associatedSineCLM C t y ∈ (fractionalCosineGenerator γ δ C).domain :=
  (sine_mem_apply hγ₁ hγ₂ hδ₀ hC ht hy).1
/-- Generator commutation $\mathcal{A} (S_{\gamma, \delta}(t)y) = S_{\gamma, \delta}(t)
(\mathcal{A}y)$ for $t > 0$ and $y \in D(\mathcal{A})$. -/
theorem fractionalCosineGenerator_associatedSineCLM_eq {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)} {y : X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (ht : 0 < t) (hy : y ∈ (fractionalCosineGenerator γ δ C).domain) :
    fractionalCosineGenerator γ δ C
        ⟨associatedSineCLM C t y, associatedSineCLM_mem_domain_generator hγ₁ hγ₂ hδ₀ hC ht hy⟩ =
      associatedSineCLM C t (fractionalCosineGenerator γ δ C ⟨y, hy⟩) :=
  (sine_mem_apply hγ₁ hγ₂ hδ₀ hC ht hy).2
/-- Volterra generator identity $S_{\gamma, \delta}(t)y = g_{\gamma + \delta(2 - \gamma)}(t)\,y +
(J_t^{\gamma + 1} C)(\mathcal{A}y)$ for $t > 0$ and $y \in D(\mathcal{A})$. -/
theorem associatedSineCLM_eq_rlKernel_add_opRLIntegral_generator {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)}
    {y : X} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (ht : 0 < t) (hy : y ∈ (fractionalCosineGenerator γ δ C).domain) :
    associatedSineCLM C t y = rlKernel (γ + δ * (2 - γ)) t • y +
      opRLIntegralVal (γ + 1) C t (fractionalCosineGenerator γ δ C ⟨y, hy⟩) := by
  rw [associatedSineCLM_apply_eq_opRLIntegralVal_one hγ₁ hγ₂ hδ₀ hC ht.le y, opRLIntegralVal_def,
    rl_kernel_add_opRL (ν := γ + δ * (2 - γ) - 1) hγ₁ hγ₂ hδ₀ hC zero_lt_one
      (hilferSinExp_pos hγ₁ hγ₂ hδ₀) (zero_lt_one.trans hγ₁) (by linarith) ht y _ fun _ hs ↦
        cosine_eq_rlKernel_add_opRLIntegral_generator hγ₁ hγ₂ hδ₀ hC hs.1 hy,
    show 1 + (γ + δ * (2 - γ) - 1) = γ + δ * (2 - γ) by ring, add_comm 1 γ]
/-- Companion fractional integral of $S_{\gamma, \delta}(\cdot)y$ for $y \in D(\mathcal{A})$ and
$t > 0$. -/
theorem hilferCompanionIntegral_associatedSineCLM_eq {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)} {y : X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hC : IsFractionalCosineFamily γ δ C)
    (hy : y ∈ (fractionalCosineGenerator γ δ C).domain) (ht : 0 < t) :
    hilferCompanionIntegral γ δ (fun s ↦ associatedSineCLM C s y) t =
      t • y + opRLIntegralVal (3 - δ * (2 - γ)) C t (fractionalCosineGenerator γ δ C ⟨y, hy⟩) := by
  rcases hδ₁.eq_or_lt with rfl | hδ_lt
  · rw [hilferCompanionIntegral_one_right,
      associatedSineCLM_eq_rlKernel_add_opRLIntegral_generator hγ₁ hγ₂ hδ₀ hC ht hy,
      show γ + 1 * (2 - γ) = 2 by ring, rlKernel_def, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one, gamma_two, div_one]; congr 2; ring
  · rw [hilferCompanionIntegral_of_lt_one hγ₂ hδ_lt,
      rl_kernel_add_opRL (ν := γ + δ * (2 - γ)) hγ₁ hγ₂ hδ₀ hC
        (mul_pos (sub_pos.mpr hδ_lt) (sub_pos.mpr hγ₂))
        (zero_lt_one.trans (hilferParamTwo_gt_one hγ₁ hγ₂ hδ₀)) (by linarith : 0 < γ + 1)
        (by linarith) ht y _ fun _ hs ↦
          associatedSineCLM_eq_rlKernel_add_opRLIntegral_generator hγ₁ hγ₂ hδ₀ hC hs.1 hy,
      show (1 - δ) * (2 - γ) + (γ + δ * (2 - γ)) = 2 by ring, rlKernel_def,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, gamma_two, div_one,
      show (1 - δ) * (2 - γ) + (γ + 1) = 3 - δ * (2 - γ) by ring]
/-- First derivative of the companion integral of $S_{\gamma, \delta}(\cdot)y$ at $t > 0$. -/
theorem hasDerivAt_hilferCompanionIntegral_associatedSineCLM {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)}
    {y : X} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) (hy : y ∈ (fractionalCosineGenerator γ δ C).domain)
    (ht : 0 < t) : HasDerivAt (hilferCompanionIntegral γ δ (fun s ↦ associatedSineCLM C s y))
      (y + opRLIntegralVal (2 - δ * (2 - γ)) C t (fractionalCosineGenerator γ δ C ⟨y, hy⟩)) t := by
  have hd_lin : HasDerivAt (fun s : ℝ ↦ s • y) y t := by
    simpa only [id, one_smul] using (hasDerivAt_id t).smul_const y
  have hd_op := hasDerivAt_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC
    (by linarith [one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁] : 1 < 3 - δ * (2 - γ)) ht
    (fractionalCosineGenerator γ δ C ⟨y, hy⟩)
  rw [show 3 - δ * (2 - γ) - 1 = 2 - δ * (2 - γ) by ring] at hd_op
  exact (hd_lin.add hd_op).congr_of_eventuallyEq (eventuallyEq_of_mem (Ioi_mem_nhds ht)
    fun _ hs ↦ hilferCompanionIntegral_associatedSineCLM_eq hγ₁ hγ₂ hδ₀ hδ₁ hC hy hs)
/-- Second derivative of the companion integral of $S_{\gamma, \delta}(\cdot)y$ at $t > 0$. -/
theorem hasDerivAt_deriv_hilferCompanionIntegral_associatedSineCLM {γ δ t : ℝ}
    {C : ℝ → (X →L[ℝ] X)} {y : X} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) (hy : y ∈ (fractionalCosineGenerator γ δ C).domain)
    (ht : 0 < t) :
    HasDerivAt (deriv (hilferCompanionIntegral γ δ (fun s ↦ associatedSineCLM C s y)))
      (propagatorPCLM γ δ C t (fractionalCosineGenerator γ δ C ⟨y, hy⟩)) t := by
  let z := fractionalCosineGenerator γ δ C ⟨y, hy⟩
  have hd := (hasDerivAt_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC
    (by linarith [one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁] : 1 < 2 - δ * (2 - γ)) ht z).const_add y
  rw [show 2 - δ * (2 - γ) - 1 = 1 - δ * (2 - γ) by ring, ← propagatorPVal_def,
    ← propagatorPCLM_apply_of_isFractionalCosineFamily hγ₁ hγ₂ hδ₀ hδ₁ hC ht z] at hd
  exact hd.congr_of_eventuallyEq (eventuallyEq_of_mem (Ioi_mem_nhds ht) fun _ hs ↦
    (hasDerivAt_hilferCompanionIntegral_associatedSineCLM hγ₁ hγ₂ hδ₀ hδ₁ hC hy hs).deriv)
/-- $C^2((0, \infty); X)$ regularity of the companion integral of $S_{\gamma, \delta}(\cdot)y$. -/
theorem contDiffOn_two_hilferCompanionIntegral_associatedSineCLM {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    {y : X} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) (hy : y ∈ (fractionalCosineGenerator γ δ C).domain) :
    ContDiffOn ℝ 2 (hilferCompanionIntegral γ δ (fun s ↦ associatedSineCLM C s y)) (Ioi 0) :=
  c2_of_deriv isOpen_Ioi
    (fun _ ht ↦ hasDerivAt_hilferCompanionIntegral_associatedSineCLM hγ₁ hγ₂ hδ₀ hδ₁ hC hy ht)
    (fun t (ht : 0 < t) ↦ (hasDerivAt_deriv_hilferCompanionIntegral_associatedSineCLM
      hγ₁ hγ₂ hδ₀ hδ₁ hC hy ht).congr_of_eventuallyEq (eventuallyEq_of_mem (Ioi_mem_nhds ht)
        fun _ hs ↦ (hasDerivAt_hilferCompanionIntegral_associatedSineCLM
          hγ₁ hγ₂ hδ₀ hδ₁ hC hy hs).deriv.symm))
    (continuousOn_propagatorPCLM_of_isFractionalCosineFamily hγ₁ hγ₂ hδ₀ hδ₁ hC _)
/-- First initial-value limit $\widetilde{I}_{0^+}^{(1 - \delta)(2 - \gamma)}
(S_{\gamma, \delta}(\cdot)y)(t) \to 0$ as $t \to 0^+$. -/
theorem tendsto_hilferCompanionIntegral_associatedSineCLM {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)} {y : X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) (hy : y ∈ (fractionalCosineGenerator γ δ C).domain) :
    Tendsto (hilferCompanionIntegral γ δ (fun s ↦ associatedSineCLM C s y)) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ ↦ t • y) (𝓝[>] 0) (𝓝 (0 : X)) := by
    simpa only [id, zero_smul] using (((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds).smul (tendsto_const_nhds (x := y)))
  have hlim : Tendsto (fun t ↦ t • y + opRLIntegralVal (3 - δ * (2 - γ)) C t
      (fractionalCosineGenerator γ δ C ⟨y, hy⟩)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero] using h0.add (tendsto_opRL_zero hγ₁ hγ₂ hδ₀ hC
      (by linarith [one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁])
      (by linarith [hilferCompExp_lt_one hγ₁ hγ₂ hδ₀, hilferCompExp_def γ δ]) _)
  exact hlim.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun _ ht ↦
    (hilferCompanionIntegral_associatedSineCLM_eq hγ₁ hγ₂ hδ₀ hδ₁ hC hy ht).symm)
/-- Second initial-value limit $\frac{\mathrm{d}}{\mathrm{d}t}
\widetilde{I}_{0^+}^{(1 - \delta)(2 - \gamma)} (S_{\gamma, \delta}(\cdot)y)(t) \to y$ at $0^+$. -/
theorem tendsto_deriv_hilferCompanionIntegral_associatedSineCLM {γ δ : ℝ} {C : ℝ → (X →L[ℝ] X)}
    {y : X} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) (hy : y ∈ (fractionalCosineGenerator γ δ C).domain) :
    Tendsto (deriv (hilferCompanionIntegral γ δ (fun s ↦ associatedSineCLM C s y)))
      (𝓝[>] 0) (𝓝 y) := by
  have hlim : Tendsto (fun t ↦ y + opRLIntegralVal (2 - δ * (2 - γ)) C t
      (fractionalCosineGenerator γ δ C ⟨y, hy⟩)) (𝓝[>] 0) (𝓝 y) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := y)).add
      (tendsto_opRL_zero hγ₁ hγ₂ hδ₀ hC (by linarith [one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁])
        (by linarith [hilferCompExp_lt_one hγ₁ hγ₂ hδ₀, hilferCompExp_def γ δ]) _)
  exact hlim.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun _ ht ↦
    (hasDerivAt_hilferCompanionIntegral_associatedSineCLM hγ₁ hγ₂ hδ₀ hδ₁ hC hy ht).deriv.symm)
/-- Homogeneous Hilfer differential equation $D_0^{\gamma, \delta} (S_{\gamma, \delta}(\cdot)y)(t) =
\mathcal{A} (S_{\gamma, \delta}(t)y)$ for $y \in D(\mathcal{A})$ and $t > 0$. -/
theorem hilferDerivTwo_associatedSineCLM_eq {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)} {y : X}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) (hy : y ∈ (fractionalCosineGenerator γ δ C).domain)
    (ht : 0 < t) :
    hilferDerivTwo γ δ (fun s ↦ associatedSineCLM C s y) t = fractionalCosineGenerator γ δ C
      ⟨associatedSineCLM C t y, associatedSineCLM_mem_domain_generator hγ₁ hγ₂ hδ₀ hC ht hy⟩ := by
  let z := fractionalCosineGenerator γ δ C ⟨y, hy⟩
  rw [fractionalCosineGenerator_associatedSineCLM_eq hγ₁ hγ₂ hδ₀ hC ht hy]
  have hiter2 : EqOn (iteratedDeriv 2 (hilferCompanionIntegral γ δ
      (fun s ↦ associatedSineCLM C s y))) (fun s ↦ propagatorPCLM γ δ C s z) (Ioi 0) :=
    fun s (hs : 0 < s) ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hasDerivAt_deriv_hilferCompanionIntegral_associatedSineCLM
        hγ₁ hγ₂ hδ₀ hδ₁ hC hy hs).deriv
  rcases hδ₀.eq_or_lt with rfl | hδ_pos
  · rw [hilferDerivTwo_apply, zero_mul, unitalRiemannLiouvilleIntegral_zero_order, hiter2 ht]
    dsimp only; rw [propagatorPCLM_apply_of_isFractionalCosineFamily hγ₁ hγ₂ le_rfl hδ₁ hC ht z,
      propagatorPVal_def, zero_mul, sub_zero,
      associatedSineCLM_apply_eq_opRLIntegralVal_one hγ₁ hγ₂ le_rfl hC ht.le z]
  · have hα : 0 < δ * (2 - γ) := mul_pos hδ_pos (sub_pos.mpr hγ₂)
    have h1α : 0 < 1 - δ * (2 - γ) := one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁
    rw [hilferDerivTwo_apply, unitalRiemannLiouvilleIntegral_of_pos hα,
      riemannLiouvilleIntegral_congr fun _ hs ↦ hiter2 hs.1,
      riemannLiouvilleIntegral_congr (g := fun s ↦ opRLIntegralVal (1 - δ * (2 - γ)) C s z)
        fun s hs ↦ by dsimp only; rw [propagatorPCLM_apply_of_isFractionalCosineFamily
          hγ₁ hγ₂ hδ_pos.le hδ₁ hC hs.1 z, propagatorPVal_def],
      riemannLiouvilleIntegral_opRLIntegralVal_cosine hγ₁ hγ₂ hδ_pos.le hC hα h1α t z,
      add_sub_cancel, associatedSineCLM_apply_eq_opRLIntegralVal_one hγ₁ hγ₂ hδ_pos.le hC ht.le z]
/-- Riemann–Liouville integrability of order $\delta(2 - \gamma)$ at $t > 0$ for the second
derivative of the companion integral of $s \mapsto C(s)x$ when $x \in D(\mathcal{A}^2)$ and
$0 < \delta \leq 1$. -/
theorem riemannLiouvilleIntegrable_iteratedDeriv_two_cosine {γ δ t : ℝ} {C : ℝ → (X →L[ℝ] X)}
    {x : X} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hC : IsFractionalCosineFamily γ δ C) (hx : x ∈ (fractionalCosineGenerator γ δ C).domain)
    (hAx : fractionalCosineGenerator γ δ C ⟨x, hx⟩ ∈ (fractionalCosineGenerator γ δ C).domain)
    (ht : 0 < t) : RiemannLiouvilleIntegrable (δ * (2 - γ)) 0
      (iteratedDeriv 2 (hilferCompanionIntegral γ δ (fun s ↦ C s x))) t := by
  let z := fractionalCosineGenerator γ δ C ⟨x, hx⟩
  let w := fractionalCosineGenerator γ δ C ⟨z, hAx⟩; let p : ℝ := 1 - δ * (2 - γ)
  have hp : 0 < p := one_sub_mul_two_sub_pos hγ₁ hγ₂ hδ₁; have hpγ : 1 < p + γ := by linarith
  have hsplit : ∀ s > 0, opRLIntegralVal p C s z =
      rlKernel γ s • z + opRLIntegralVal (p + γ) C s w := fun s hs ↦ by
    rw [opRLIntegralVal_def, rl_kernel_add_opRL (ν := γ + δ * (2 - γ) - 1) hγ₁ hγ₂ hδ₀.le hC hp
      (hilferSinExp_pos hγ₁ hγ₂ hδ₀.le) (zero_lt_one.trans hγ₁) (by linarith) hs z w fun _ hu ↦
        cosine_eq_rlKernel_add_opRLIntegral_generator hγ₁ hγ₂ hδ₀.le hC hu.1 hAx,
      show p + (γ + δ * (2 - γ) - 1) = γ by dsimp [p]; ring]
  have hd_z : ∀ s > 0, HasDerivAt (fun u ↦ opRLIntegralVal p C u z)
      (rlKernel (γ - 1) s • z + opRLIntegralVal (p + γ - 1) C s w) s := fun s hs ↦ by
    have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ₁
    have hk : HasDerivAt (fun u : ℝ ↦ rlKernel γ u • z) (rlKernel (γ - 1) s • z) s :=
      ((((Real.hasDerivAt_rpow_const (x := s) (p := γ - 1) (Or.inl hs.ne')).div_const
        (Real.Gamma γ)).smul_const z).congr_deriv (by
          dsimp only [rlKernel_def]; congr 1
          rw [show γ = (γ - 1) + 1 by ring, Real.Gamma_add_one hγ1.ne', add_sub_cancel_right]
          field_simp [hγ1.ne', (Real.Gamma_pos_of_pos hγ1).ne']))
    exact (hk.add (hasDerivAt_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀.le hC hpγ hs w))
      |>.congr_of_eventuallyEq (eventuallyEq_of_mem (Ioi_mem_nhds hs) fun _ hu ↦ hsplit _ hu)
  have hwt₁ : MemWeightedContinuousOn (2 - γ) 0 t (fun s ↦ rlKernel (γ - 1) s • z) :=
    (wt_rlKernel z).mono_weight (by linarith)
  have hwt₂ : MemWeightedContinuousOn (2 - γ) 0 t (fun s ↦ opRLIntegralVal (p + γ - 1) C s w) :=
    (memWeightedContinuousOn_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀.le hC (sub_pos.mpr hpγ) t w)
      |>.mono_weight (by nlinarith)
  exact riemannLiouvilleIntegrable_of_memWeightedContinuousOn (mul_pos hδ₀ (sub_pos.mpr hγ₂))
    (by linarith) ((hwt₁.add hwt₂).congr fun s hs ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, ((eventuallyEq_of_mem (Ioi_mem_nhds hs.1)
        fun _ hu ↦ (hasDerivAt_hilferCompanionIntegral_cosine hγ₁ hγ₂ hδ₀.le hδ₁ hC hx
          hu).deriv).deriv_eq), (hd_z s hs.1).deriv]) ⟨ht.le, le_rfl⟩
end SineTrajectoryRegularity

/-! ### Operator-Valued Fractional Integrals and Convolutions on $L^1((0, T]; X)$ -/

section FractionalOperatorConvolution
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Congruence of `RiemannLiouvilleIntegrable` under equality on $(a, x)$. -/
theorem riemannLiouvilleIntegrable_congr_oo {α a x : ℝ} {f g : ℝ → X}
    (hf : RiemannLiouvilleIntegrable α a f x) (h : EqOn f g (Ioo a x)) :
    RiemannLiouvilleIntegrable α a g x :=
  riemannLiouvilleIntegrable_iff.mpr ((riemannLiouvilleIntegrable_iff.mp hf).congr_fun
    (fun _ hs ↦ by dsimp only; rw [h hs]) measurableSet_Ioo)

/-- Continuity on $[0, \infty)$ of $t \mapsto (J_t^{\alpha'} C)(x)$ when
$(1 - \delta)(2 - \gamma) < \alpha'$. -/
theorem continuousOn_Ici_opRLIntegralVal_cosine {γ δ α' : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (hα₀ : 0 < α') (hα' : (1 - δ) * (2 - γ) < α') (x : X) :
    ContinuousOn (fun t ↦ opRLIntegralVal α' C t x) (Ici 0) := fun t₀ ht₀ ↦ by
  rcases ht₀.eq_or_lt with rfl | ht₀_pos
  · rw [show Ici (0 : ℝ) = insert 0 (Ioi 0) from insert_Ioi.symm, continuousWithinAt_insert_self,
      ContinuousWithinAt, opRLIntegralVal_def, riemannLiouvilleIntegral_same]
    exact tendsto_opRL_zero hγ₁ hγ₂ hδ₀ hC hα₀ hα' x
  · exact ((continuousOn_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC hα₀ x) t₀ ht₀_pos).mono_left
      (nhdsWithin_le_iff.mpr (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht₀_pos)))

/-- Strong measurability of pointwise continuous linear operator evaluation $a \mapsto L(a)(f(a))$
under strong measurability of each orbit $a \mapsto L(a)x$ and of $f$. -/
theorem aestronglyMeasurable_clm_apply {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {L : α → (X →L[ℝ] X)} {f : α → X} (hL : ∀ x : X, AEStronglyMeasurable (fun a ↦ L a x) ν)
    (hf : AEStronglyMeasurable f ν) : AEStronglyMeasurable (fun a ↦ L a (f a)) ν := by
  obtain ⟨f', ⟨fs, hfs⟩, hff'⟩ := hf
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n a ↦
    ∑ x ∈ (fs n).range, indicator ((fs n) ⁻¹' {x}) (fun b ↦ L b x) a)
    (fun n ↦ (Finset.aestronglyMeasurable_sum (fs n).range fun x _ ↦
      (hL x).indicator ((fs n).measurableSet_fiber x)).congr
      (.of_forall fun _ ↦ by simp only [Finset.sum_apply])) ?_
  filter_upwards [hff'] with a ha; rw [ha]
  refine (((L a).continuous.tendsto (f' a)).comp (hfs a)).congr' (.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_def]; rw [Finset.sum_eq_single (fs n a)]
  · rw [indicator_of_mem (mem_preimage.mpr rfl)]
  · exact fun x _ hx ↦ by rw [indicator_of_notMem
      (show a ∉ (fs n) ⁻¹' {x} from fun h ↦ hx (mem_singleton_iff.mp h).symm)]
  · exact fun hm ↦ False.elim (hm ((fs n).mem_range_self a))

private lemma ind_rpow_int {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    Integrable ((Ioo 0 T).indicator fun u ↦ u ^ (α - 1) / Real.Gamma α) volume :=
  (integrable_indicator_iff measurableSet_Ioo).mpr ((intervalIntegrable_iff_integrableOn_Ioo_of_le
    hT.le).mp ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T)
      (by linarith : -1 < α - 1)).div_const _))

/-- Bochner integrability on $(0, T]$ and almost-everywhere Riemann–Liouville integrability of
$\widetilde{I}_{0^+}^\alpha \varphi$ for $\alpha \ge 0$ and $\varphi \in L^1((0, T]; X)$. -/
theorem integrableOn_unitalRiemannLiouvilleIntegral_and_ae {α T : ℝ} (hα : 0 ≤ α) (hT : 0 < T)
    {φ : ℝ → X} (hφ : IntegrableOn φ (Ioc 0 T)) :
    IntegrableOn (unitalRiemannLiouvilleIntegral α 0 φ) (Ioc 0 T) ∧
      (α ≠ 0 → ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), RiemannLiouvilleIntegrable α 0 φ t) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · exact ⟨by simpa only [unitalRiemannLiouvilleIntegral_zero_order_fun] using hφ,
      fun h ↦ False.elim (h rfl)⟩
  · let k : ℝ → ℝ := (Ioo 0 T).indicator fun u ↦ u ^ (α - 1) / Real.Gamma α
    let f₀ : ℝ → X := (Ioo 0 T).indicator φ
    have hf₀ : Integrable f₀ volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr (hφ.mono_set Ioo_subset_Ioc_self)
    have hprod : Integrable (fun p : ℝ × ℝ ↦ k (p.1 - p.2) • f₀ p.2) (volume.prod volume) :=
      (Integrable.convolution_integrand (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip) hf₀
        (ind_rpow_int hα_pos hT)).congr (.of_forall fun _ ↦ rfl)
    have hrl_eq : ∀ t ∈ Ioo 0 T, unitalRiemannLiouvilleIntegral α 0 φ t = ∫ s, k (t - s) • f₀ s :=
      fun t ht ↦ by
        rw [unitalRiemannLiouvilleIntegral_of_pos hα_pos, riemannLiouvilleIntegral_def,
          ← integral_indicator measurableSet_Ioo]; congr 1; ext s; by_cases hs : s ∈ Ioo 0 t
        · simp [k, f₀, hs, show s ∈ Ioo 0 T from ⟨hs.1, hs.2.trans ht.2⟩,
            show t - s ∈ Ioo 0 T from ⟨sub_pos.mpr hs.2, (sub_lt_self t hs.1).trans ht.2⟩]
        · rw [indicator_of_notMem hs]; by_cases hsT : s ∈ Ioo 0 T
          · simp [k, indicator_of_notMem (fun (h : t - s ∈ Ioo 0 T) ↦ hs ⟨hsT.1, sub_pos.mp h.1⟩)]
          · simp [f₀, indicator_of_notMem hsT]
    refine ⟨((hprod.integral_prod_left.integrableOn).congr_fun (fun t ht ↦ (hrl_eq t ht).symm)
      measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm, fun _ ↦ ?_⟩
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_of_ae (s := Ioo 0 T) hprod.prod_right_ae,
      ae_restrict_mem measurableSet_Ioo] with t ht_int ht
    exact riemannLiouvilleIntegrable_iff.mpr (ht_int.integrableOn.congr_fun (fun s hs ↦ by
      simp [k, f₀, show s ∈ Ioo 0 T from ⟨hs.1, hs.2.trans ht.2⟩,
        show t - s ∈ Ioo 0 T from ⟨sub_pos.mpr hs.2, (sub_lt_self t hs.1).trans ht.2⟩])
      measurableSet_Ioo)

private lemma tri_fubini {t : ℝ} {L : ℝ × ℝ → (X →L[ℝ] X)} {φ : ℝ → X} {B : ℝ × ℝ → ℝ}
    (hL : ∀ x : X, ContinuousOn (fun p ↦ L p x) {p : ℝ × ℝ | p.2 ∈ Ioo 0 t ∧ p.1 ∈ Ioo p.2 t})
    (hφ : IntegrableOn φ (Ioo 0 t)) (hB : Integrable B (volume.prod volume))
    (hbd : ∀ p : ℝ × ℝ, p.2 ∈ Ioo 0 t ∧ p.1 ∈ Ioo p.2 t → ‖L p (φ p.2)‖ ≤ B p) :
    IntegrableOn (fun τ ↦ ∫ r in Ioo 0 τ, L (τ, r) (φ r)) (Ioo 0 t) ∧
      (∫ τ in Ioo 0 t, ∫ r in Ioo 0 τ, L (τ, r) (φ r)) =
        ∫ r in Ioo 0 t, ∫ τ in Ioo r t, L (τ, r) (φ r) := by
  let Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Ioo 0 t ∧ p.1 ∈ Ioo p.2 t}
  have hΔ : MeasurableSet Δ := (measurableSet_Ioo.preimage measurable_snd).inter
    ((measurableSet_lt measurable_snd measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const))
  have hle : (volume.prod volume).restrict Δ ≤ volume.prod (volume.restrict (Ioo 0 t)) := by
    rw [show volume.prod (volume.restrict (Ioo 0 t)) =
      (volume.prod volume).restrict (univ ×ˢ Ioo 0 t) by
        rw [← Measure.prod_restrict, Measure.restrict_univ]]
    exact Measure.restrict_mono_set _ fun _ h ↦ ⟨mem_univ _, h.1⟩
  let F : ℝ × ℝ → X := fun p ↦ L p (φ p.2)
  have hF_meas : AEStronglyMeasurable (Δ.indicator F) (volume.prod volume) :=
    (aestronglyMeasurable_indicator_iff hΔ).mpr (aestronglyMeasurable_clm_apply (L := L)
      (fun x ↦ (hL x).aestronglyMeasurable hΔ)
      ((hφ.aestronglyMeasurable.comp_snd).mono_measure hle))
  have hF_int : Integrable (Δ.indicator F) (volume.prod volume) :=
    hB.norm.mono' hF_meas (.of_forall fun p ↦ by
      by_cases hp : p ∈ Δ
      · rw [indicator_of_mem hp]; exact (hbd p hp).trans (le_abs_self _)
      · rw [indicator_of_notMem hp, norm_zero]; exact norm_nonneg _)
  have hl : ∀ τ, (∫ s, Δ.indicator F (τ, s)) =
      (Ioo 0 t).indicator (fun τ ↦ ∫ s in Ioo 0 τ, F (τ, s)) τ := fun τ ↦ by
    by_cases hτ : τ ∈ Ioo 0 t
    · rw [indicator_of_mem hτ, ← integral_indicator measurableSet_Ioo]; congr 1; ext s
      by_cases hs : s ∈ Ioo 0 τ
      · rw [indicator_of_mem (show (τ, s) ∈ Δ from ⟨⟨hs.1, hs.2.trans hτ.2⟩, hs.2, hτ.2⟩),
          indicator_of_mem hs]
      · rw [indicator_of_notMem (fun (h : (τ, s) ∈ Δ) ↦ hs ⟨h.1.1, h.2.1⟩), indicator_of_notMem hs]
    · rw [indicator_of_notMem hτ]
      simp [show ∀ s, (τ, s) ∉ Δ from fun _ h ↦ hτ ⟨h.1.1.trans h.2.1, h.2.2⟩]
  have hr : ∀ s, (∫ τ, Δ.indicator F (τ, s)) =
      (Ioo 0 t).indicator (fun s ↦ ∫ τ in Ioo s t, F (τ, s)) s := fun s ↦ by
    by_cases hs : s ∈ Ioo 0 t
    · rw [indicator_of_mem hs, ← integral_indicator measurableSet_Ioo]; congr 1; ext τ
      by_cases hτ : τ ∈ Ioo s t
      · rw [indicator_of_mem (show (τ, s) ∈ Δ from ⟨hs, hτ⟩), indicator_of_mem hτ]
      · rw [indicator_of_notMem (fun (h : (τ, s) ∈ Δ) ↦ hτ h.2), indicator_of_notMem hτ]
    · rw [indicator_of_notMem hs]; simp [show ∀ τ, (τ, s) ∉ Δ from fun _ h ↦ hs h.1]
  refine ⟨(integrable_indicator_iff measurableSet_Ioo).mp
    (hF_int.integral_prod_left.congr (.of_forall hl)), ?_⟩
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
    ← integral_congr_ae (.of_forall hl), ← integral_congr_ae (.of_forall hr)]
  exact integral_integral_swap (f := curry (Δ.indicator F)) hF_int

private lemma rl_conv_clm {α q K T : ℝ} {P : ℝ → (X →L[ℝ] X)} {φ : ℝ → X}
    (hα : 0 < α) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (hP_cont : ∀ x : X, ContinuousOn (fun s ↦ P s x) (Ioi 0))
    (hP_bd : ∀ s ∈ Ioc 0 T, ‖P s‖ ≤ K * s ^ q) (hφ : IntegrableOn φ (Ioc 0 T))
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    RiemannLiouvilleIntegrable α 0 (fun τ ↦ ∫ s in (0 : ℝ)..τ, P (τ - s) (φ s)) t ∧
      riemannLiouvilleIntegral α 0 (fun τ ↦ ∫ s in (0 : ℝ)..τ, P (τ - s) (φ s)) t =
        ∫ r in Ioo 0 t, riemannLiouvilleIntegral α 0 (fun u ↦ P u (φ r)) (t - r) := by
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hφ_t := hφ.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2))
  let Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Ioo 0 t ∧ p.1 ∈ Ioo p.2 t}
  let b₁ := (Ioo 0 t).indicator fun u ↦ K * t ^ q * ((t - u) ^ (α - 1) / Real.Gamma α)
  let b₂ := (Ioo 0 t).indicator fun r ↦ ‖φ r‖
  have hb₁ : Integrable b₁ volume := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ (t - u) ^ (α - 1)) volume 0 t := by
      simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
        (by linarith : -1 < α - 1)).comp_sub_left t).symm
    exact (integrable_indicator_iff measurableSet_Ioo).mpr
      ((((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp h0).div_const _).const_mul _)
  have hb₂ : Integrable b₂ volume := (integrable_indicator_iff measurableSet_Ioo).mpr hφ_t.norm
  let L : ℝ × ℝ → (X →L[ℝ] X) := fun p ↦ ((t - p.1) ^ (α - 1) / Real.Gamma α) • P (p.1 - p.2)
  have hL : ∀ x : X, ContinuousOn (fun p ↦ L p x) Δ := fun x ↦
    ((((continuousOn_const (s := Δ)).sub continuousOn_fst).rpow_const
      fun _ hr ↦ Or.inl (sub_pos.mpr hr.2.2).ne').div_const _).smul
      ((hP_cont x).comp (continuousOn_fst.sub continuousOn_snd) fun _ hr ↦ sub_pos.mpr hr.2.1)
  obtain ⟨hint_out, hswap_tri⟩ := tri_fubini hL hφ_t (hb₁.mul_prod hb₂) fun p hp ↦ by
    have hd1 : 0 ≤ (t - p.1) ^ (α - 1) / Real.Gamma α :=
      div_nonneg (Real.rpow_nonneg (sub_pos.mpr hp.2.2).le _) hGα.le
    simp only [L, b₁, b₂, indicator_of_mem (show p.1 ∈ Ioo 0 t from ⟨hp.1.1.trans hp.2.1, hp.2.2⟩),
      indicator_of_mem hp.1, smul_apply, norm_smul, Real.norm_of_nonneg hd1]
    exact (mul_le_mul_of_nonneg_left ((P (p.1 - p.2)).le_opNorm (φ p.2) |>.trans
      (mul_le_mul_of_nonneg_right ((hP_bd _ ⟨sub_pos.mpr hp.2.1,
        (sub_lt_self p.1 hp.1.1).le.trans (hp.2.2.le.trans ht.2)⟩).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_pos.mpr hp.2.1).le
            ((sub_lt_self p.1 hp.1.1).le.trans hp.2.2.le) hq) hK)) (norm_nonneg _)))
      hd1).trans_eq (by ring)
  have hs_τ : ∀ τ ∈ Ioo 0 t, (∫ s in Ioo 0 τ, L (τ, s) (φ s)) =
      ((t - τ) ^ (α - 1) / Real.Gamma α) • ∫ s in (0 : ℝ)..τ, P (τ - s) (φ s) := fun τ hτ ↦ by
    simp only [L, smul_apply, integral_smul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hτ.1.le]
  have hs_r : ∀ r ∈ Ioo 0 t, (∫ τ in Ioo r t, L (τ, r) (φ r)) =
      riemannLiouvilleIntegral α 0 (fun u ↦ P u (φ r)) (t - r) := fun r hr ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.2.le]
    have h1 := intervalIntegral.integral_comp_sub_right
      (fun u ↦ ((t - r - u) ^ (α - 1) / Real.Gamma α) • P u (φ r)) r (a := r) (b := t)
    simp only [sub_self] at h1
    rw [show (∫ τ in r..t, L (τ, r) (φ r)) =
      ∫ u in (0 : ℝ)..(t - r), ((t - r - u) ^ (α - 1) / Real.Gamma α) • P u (φ r) by
        rw [← h1]; exact intervalIntegral.integral_congr fun τ _ ↦ by
          simp only [L, smul_apply, show t - r - (τ - r) = t - τ by ring],
      intervalIntegral.integral_of_le (sub_pos.mpr hr.2).le, integral_Ioc_eq_integral_Ioo,
      riemannLiouvilleIntegral_def]
  refine ⟨riemannLiouvilleIntegrable_iff.mpr (hint_out.congr_fun hs_τ measurableSet_Ioo), ?_⟩
  rw [riemannLiouvilleIntegral_def, ← setIntegral_congr_fun measurableSet_Ioo hs_τ, hswap_tri,
    setIntegral_congr_fun measurableSet_Ioo hs_r]

variable [CompleteSpace X]

/-- Singular power operator-norm bound on $(0, T]$ for `opRLIntegralCLM α C`. -/
theorem exists_norm_opRLIntegralCLM_cosine_le {γ δ α T : ℝ} {C : ℝ → (X →L[ℝ] X)}
    (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ) (hC : IsFractionalCosineFamily γ δ C)
    (hα : 0 < α) (hT : 0 < T) :
    ∃ K ≥ 0, ∀ s ∈ Ioc 0 T, ‖opRLIntegralCLM α C s‖ ≤ K * s ^ (α + γ + δ * (2 - γ) - 2) := by
  obtain ⟨M, hM_pos, hM⟩ := hC.exists_norm_le_on_Ioc hT
  have hα_sin : 0 < γ + δ * (2 - γ) - 1 + α := by
    linarith [hilferSinExp_pos hγ₁ hγ₂ hδ₀, hilferSinExp_def γ δ]
  exact ⟨M * Real.Gamma (γ + δ * (2 - γ) - 1) / Real.Gamma (γ + δ * (2 - γ) - 1 + α),
    div_nonneg (mul_nonneg hM_pos.le (Gamma_hilferSinExp_pos hγ₁ hγ₂ hδ₀).le)
      (Real.Gamma_pos_of_pos hα_sin).le, fun s hs ↦
    norm_opRLIntegralCLM_cosine_le_of_norm_le hγ₁ hγ₂ hδ₀ hC hα hs.1 hM_pos.le
      fun u hu ↦ hM u ⟨hu.1, hu.2.trans hs.2⟩⟩

/-- Fractional integral of the operator-valued convolution
$\tau \mapsto \int_0^\tau (J_{\tau - s}^\beta C)(\varphi(s))\,\mathrm{d}s$ on $(0, T]$ for
$\varphi \in L^1((0, T]; X)$. -/
theorem riemannLiouvilleIntegral_opRLIntegralVal_conv_cosine {α β γ δ T : ℝ}
    {C : ℝ → (X →L[ℝ] X)} {φ : ℝ → X} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hC : IsFractionalCosineFamily γ δ C) (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T)
    (hφ : IntegrableOn φ (Ioc 0 T)) (hβ_bd : 0 ≤ β + γ + δ * (2 - γ) - 2)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    RiemannLiouvilleIntegrable α 0
        (fun τ ↦ ∫ s in (0 : ℝ)..τ, opRLIntegralVal β C (τ - s) (φ s)) t ∧
      riemannLiouvilleIntegral α 0
        (fun τ ↦ ∫ s in (0 : ℝ)..τ, opRLIntegralVal β C (τ - s) (φ s)) t =
      ∫ r in (0 : ℝ)..t, opRLIntegralVal (α + β) C (t - r) (φ r) := by
  obtain ⟨K, hK, hbd⟩ := exists_norm_opRLIntegralCLM_cosine_le hγ₁ hγ₂ hδ₀ hC hβ hT
  obtain ⟨hint, heq⟩ := rl_conv_clm hα hβ_bd hK
    (fun x ↦ (continuousOn_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC hβ x).congr fun s _ ↦
      opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC hβ s x) hbd hφ ht
  have hfn : EqOn (fun τ ↦ ∫ s in (0 : ℝ)..τ, opRLIntegralCLM β C (τ - s) (φ s))
      (fun τ ↦ ∫ s in (0 : ℝ)..τ, opRLIntegralVal β C (τ - s) (φ s)) (Ioo 0 t) := fun _ _ ↦
    intervalIntegral.integral_congr fun _ _ ↦ opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC hβ _ _
  refine ⟨riemannLiouvilleIntegrable_congr_oo hint hfn,
    (riemannLiouvilleIntegral_congr hfn.symm).trans (heq.trans ?_)⟩
  rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
    rw [← opRLIntegralVal_def, opRLIntegralVal_opRLIntegralCLM_cosine hγ₁ hγ₂ hδ₀ hC hα hβ]

/-- Semigroup identity $I_{0^+}^\alpha (I_{0^+}^\nu \varphi)(t) = I_{0^+}^{\alpha + \nu}\varphi(t)$
on $(0, T]$ for $\alpha > 0$, $\nu \ge 1$, and $\varphi \in L^1((0, T]; X)$. -/
theorem riemannLiouvilleIntegral_comp_of_one_le {α ν T : ℝ} {φ : ℝ → X} (hα : 0 < α)
    (hν : 1 ≤ ν) (hφ : IntegrableOn φ (Ioc 0 T)) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    RiemannLiouvilleIntegrable α 0 (riemannLiouvilleIntegral ν 0 φ) t ∧
      riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral ν 0 φ) t =
        riemannLiouvilleIntegral (α + ν) 0 φ t := by
  have hν0 : 0 < ν := zero_lt_one.trans_le hν
  have hGν : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν0
  let P : ℝ → (X →L[ℝ] X) := fun s ↦ rlKernel ν s • ContinuousLinearMap.id ℝ X
  obtain ⟨hint, heq⟩ := rl_conv_clm (P := P) hα (sub_nonneg.mpr hν) (inv_nonneg.mpr hGν.le)
    (fun _ ↦ (((continuousOn_id (s := Ioi 0)).rpow_const fun _ h ↦
      Or.inl (mem_Ioi.mp h).ne').div_const _).smul continuousOn_const)
    (fun s hs ↦ by
      rw [norm_smul, Real.norm_of_nonneg (rlKernel_pos hν0 hs.1).le, rlKernel_def, div_eq_inv_mul]
      exact mul_le_of_le_one_right (mul_nonneg (inv_nonneg.mpr hGν.le)
        (Real.rpow_nonneg hs.1.le _)) ContinuousLinearMap.norm_id_le) hφ ht
  have hfn : EqOn (fun τ ↦ ∫ s in (0 : ℝ)..τ, P (τ - s) (φ s))
      (riemannLiouvilleIntegral ν 0 φ) (Ioo 0 t) := fun τ hτ ↦ by
    dsimp only [P]; rw [intervalIntegral.integral_of_le hτ.1.le, integral_Ioc_eq_integral_Ioo,
      riemannLiouvilleIntegral_def]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp [rlKernel_def]
  refine ⟨riemannLiouvilleIntegrable_congr_oo hint hfn,
    (riemannLiouvilleIntegral_congr hfn.symm).trans (heq.trans ?_)⟩
  rw [riemannLiouvilleIntegral_def]
  exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
    simpa [P, rlKernel_def] using rl_kernel_smul hα hν0 (sub_pos.mpr hr.2) (φ r)

/-- Iterated primitive representation $I_{0^+}^2 g(\tau) = \int_0^\tau \int_0^r g(s)\,\mathrm{d}s\,
\mathrm{d}r$ on $(0, T]$ for $g \in L^1((0, T]; X)$. -/
theorem riemannLiouvilleIntegral_two_eq_iterated_primitive {T : ℝ} {g : ℝ → X}
    (hg : IntegrableOn g (Ioc 0 T)) {τ : ℝ} (hτ : τ ∈ Ioc 0 T) :
    riemannLiouvilleIntegral 2 0 g τ = ∫ r in (0 : ℝ)..τ, ∫ s in (0 : ℝ)..r, g s := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num,
    ← (riemannLiouvilleIntegral_comp_of_one_le zero_lt_one le_rfl hg hτ).2,
    riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hτ.1.le,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
    rw [riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hr.1.le,
      integral_Ioc_eq_integral_Ioo]

/-- Convolution associativity $\int_0^t (J_{t - s}^\beta C)(I_{0^+}^\alpha \varphi(s))\,\mathrm{d}s
= \int_0^t (J_{t - r}^{\alpha + \beta} C)(\varphi(r))\,\mathrm{d}r$ on $(0, T]$ for
$\varphi \in L^1((0, T]; X)$. -/
theorem integral_opRLIntegralCLM_riemannLiouvilleIntegral_cosine {α β γ δ T : ℝ}
    {C : ℝ → (X →L[ℝ] X)} {φ : ℝ → X} (hγ₁ : 1 < γ) (hγ₂ : γ < 2) (hδ₀ : 0 ≤ δ)
    (hC : IsFractionalCosineFamily γ δ C) (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T)
    (hφ : IntegrableOn φ (Ioc 0 T)) (hβ_bd : 0 ≤ β + γ + δ * (2 - γ) - 2)
    {t : ℝ} (ht : t ∈ Ioc 0 T) :
    ∫ s in (0 : ℝ)..t, opRLIntegralCLM β C (t - s) (riemannLiouvilleIntegral α 0 φ s) =
      ∫ r in (0 : ℝ)..t, opRLIntegralVal (α + β) C (t - r) (φ r) := by
  obtain ⟨K, hK, hbd⟩ := exists_norm_opRLIntegralCLM_cosine_le hγ₁ hγ₂ hδ₀ hC hβ hT
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  let q : ℝ := β + γ + δ * (2 - γ) - 2
  let Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Ioo 0 t ∧ p.1 ∈ Ioo p.2 t}
  have hφ_t := hφ.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht.2))
  let b₁ : ℝ → ℝ := (Ioo 0 T).indicator fun u ↦ K * t ^ q * (u ^ (α - 1) / Real.Gamma α)
  let b₂ : ℝ → ℝ := (Ioo 0 T).indicator fun r ↦ ‖φ r‖
  have hb₁ : Integrable b₁ volume := ((ind_rpow_int hα hT).const_mul (K * t ^ q)).congr
    (.of_forall fun u ↦ by by_cases hu : u ∈ Ioo 0 T <;> simp [b₁, hu])
  have hb₂ : Integrable b₂ volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr ((hφ.mono_set Ioo_subset_Ioc_self).norm)
  have hB : Integrable (fun p : ℝ × ℝ ↦ b₁ (p.1 - p.2) * b₂ p.2) (volume.prod volume) :=
    (Integrable.convolution_integrand (L := (ContinuousLinearMap.mul ℝ ℝ).flip) hb₂ hb₁).congr
      (.of_forall fun _ ↦ rfl)
  let L : ℝ × ℝ → (X →L[ℝ] X) := fun p ↦
    ((p.1 - p.2) ^ (α - 1) / Real.Gamma α) • opRLIntegralCLM β C (t - p.1)
  have hL : ∀ x : X, ContinuousOn (fun p ↦ L p x) Δ := fun x ↦
    ((((continuousOn_fst (s := Δ)).sub continuousOn_snd).rpow_const
      fun _ hr ↦ Or.inl (sub_pos.mpr hr.2.1).ne').div_const _).smul
      (((continuousOn_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC hβ x).comp
        ((continuousOn_const (s := Δ)).sub continuousOn_fst) fun _ hr ↦ sub_pos.mpr hr.2.2).congr
        fun r _ ↦ opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC hβ (t - r.1) x)
  obtain ⟨_, hswap⟩ := tri_fubini hL hφ_t hB fun p hp ↦ by
    have hd1 : 0 ≤ (p.1 - p.2) ^ (α - 1) / Real.Gamma α :=
      div_nonneg (Real.rpow_nonneg (sub_pos.mpr hp.2.1).le _) hGα.le
    simp only [L, b₁, b₂, indicator_of_mem (show p.1 - p.2 ∈ Ioo 0 T from
        ⟨sub_pos.mpr hp.2.1, (sub_lt_self p.1 hp.1.1).trans (hp.2.2.trans_le ht.2)⟩),
      indicator_of_mem (show p.2 ∈ Ioo 0 T from ⟨hp.1.1, hp.1.2.trans_le ht.2⟩),
      smul_apply, norm_smul, Real.norm_of_nonneg hd1]
    exact (mul_le_mul_of_nonneg_left ((opRLIntegralCLM β C (t - p.1)).le_opNorm (φ p.2) |>.trans
      (mul_le_mul_of_nonneg_right ((hbd _ ⟨sub_pos.mpr hp.2.2,
        (sub_lt_self t (hp.1.1.trans hp.2.1)).le.trans ht.2⟩).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_pos.mpr hp.2.2).le (sub_lt_self t (hp.1.1.trans hp.2.1)).le
            hβ_bd) hK)) (norm_nonneg _))) hd1).trans_eq (by ring)
  have hs_s : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), (∫ r in Ioo 0 s, L (s, r) (φ r)) =
      opRLIntegralCLM β C (t - s) (riemannLiouvilleIntegral α 0 φ s) := by
    have hrl_ae := (integrableOn_unitalRiemannLiouvilleIntegral_and_ae hα.le hT hφ).2 hα.ne'
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hrl_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hrl_ae]
      with s hrl_s
    rw [riemannLiouvilleIntegral_def, ← (opRLIntegralCLM β C (t - s)).integral_comp_comm hrl_s]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ (map_smul _ _ _).symm
  have hs_r : ∀ r ∈ Ioo 0 t, (∫ s in Ioo r t, L (s, r) (φ r)) =
      opRLIntegralVal (α + β) C (t - r) (φ r) := fun r hr ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.2.le]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ ((t - r - u) ^ (α - 1) / Real.Gamma α) • opRLIntegralVal β C u (φ r)) t
      (a := r) (b := t)
    simp only [sub_self] at hcomp
    rw [show (∫ s in r..t, L (s, r) (φ r)) = ∫ u in (0 : ℝ)..(t - r),
      ((t - r - u) ^ (α - 1) / Real.Gamma α) • opRLIntegralVal β C u (φ r) by
        rw [← hcomp]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp only [L, smul_apply, show t - r - (t - s) = s - r by ring,
          opRLIntegralCLM_cosine_apply hγ₁ hγ₂ hδ₀ hC hβ (t - s) (φ r)],
      intervalIntegral.integral_of_le (sub_pos.mpr hr.2).le, integral_Ioc_eq_integral_Ioo,
      ← riemannLiouvilleIntegral_def,
      riemannLiouvilleIntegral_opRLIntegralVal_cosine hγ₁ hγ₂ hδ₀ hC hα hβ (t - r) (φ r)]
  rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  exact (integral_congr_ae hs_s).symm.trans (hswap.trans (setIntegral_congr_fun measurableSet_Ioo
    hs_r))

end FractionalOperatorConvolution

end Papers.arxiv_1907_11470
